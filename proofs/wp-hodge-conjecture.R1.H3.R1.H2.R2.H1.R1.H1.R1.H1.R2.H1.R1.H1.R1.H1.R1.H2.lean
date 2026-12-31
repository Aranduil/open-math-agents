import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-
Finite rank of simultaneous evaluations of closed rational cochains on singular cycles
of every smooth complex projective variety `X ⊆ HSpace n` (`SmoothProj n d X`), resolving
`wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H2`:
1. Square-zero boundary `∂ ∘ ∂ = 0` and iterated affine barycentric subdivision of
   singular cycles relative to finite open covers (Hatcher, Algebraic Topology, §2.1,
   Proposition 2.21).
2. Acyclicity of convex sets in positive degrees via cone operators and 1-dimensionality
   of `H_0` via linear segments, combined with Mayer-Vietoris finite-dimensionality
   for finite open convex unions.
3. Compactness of every projective algebraic set `ProjAlg n X`, self-contained metric
   Tietze extension on compact subsets via Lipschitz inf-convolution and clamped
   telescoping series, local holomorphic-chart retractions, piecewise-linear bump
   globalization to an open neighborhood retraction `R : W → X`, and finite open-ball
   covering `X ⊆ ⋃ B_i ⊆ W`, yielding `Module.Finite ℚ (Homology X j)`.
4. Factoring the simultaneous evaluation map `a ↦ (t ↦ L t a)` through `Homology X j`
   shows every cycle-evaluation vector lies in the `ℂ`-span of the images of a finite
   `ℚ`-basis of `Homology X j`, establishing `FiniteDimensional ℂ` of their `ℂ`-span.

Author: Xavier Butler (with AI research assistance).
-/

namespace HodgeBarycentricSub2

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators Classical

/- Section 1: Simplicial face identities and `∂ ∘ ∂ = 0` -/

private lemma boundary_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 1) E) (q : ℚ) :
    boundary k (Finsupp.single s q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
  simp [boundary]

private lemma succAbove_succ_comp {k : ℕ} {i j : Fin (k + 2)} (hij : i ≤ j) (x : Fin (k + 1)) :
    j.succ.succAbove (i.succAbove x) = i.castSucc.succAbove (j.succAbove x) := by
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

private lemma simplexFace_simplexFace {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 2) E) (i j : Fin (k + 2)) (hij : i ≤ j) :
    simplexFace (simplexFace s j.succ) i = simplexFace (simplexFace s i.castSucc) j := by
  ext t
  simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  congr 1
  rw [_root_.stdSimplex.map_comp_apply, _root_.stdSimplex.map_comp_apply]
  congr 1
  funext x
  exact succAbove_succ_comp hij x

private lemma boundary_boundary_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 2) E) :
    boundary k (boundary (k + 1) (Finsupp.single s 1)) = 0 := by
  rw [boundary_single, one_smul, map_sum]
  have hterm : ∀ l : Fin (k + 3),
      boundary k (Finsupp.single (simplexFace s l) ((-1 : ℚ) ^ l.val)) =
        ∑ i : Fin (k + 2),
          Finsupp.single (simplexFace (simplexFace s l) i) ((-1 : ℚ) ^ (l.val + i.val)) := by
    intro l
    rw [boundary_single, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, pow_add]
  simp_rw [hterm]
  rw [← Finset.sum_product']
  let S_le : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter (fun p => p.1.val ≤ p.2.val)
  let S_gt : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter (fun p => p.2.val < p.1.val)
  have hdisj : Disjoint S_le S_gt := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    omega
  have hunion : S_le ∪ S_gt = Finset.univ := by
    ext p
    simp only [S_le, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [Finset.univ_product_univ, ← hunion, Finset.sum_union hdisj]
  -- Bijection S_le → S_gt: (i.castSucc, j) ↦ (j.succ, i)
  have hneg : (∑ p ∈ S_gt,
      Finsupp.single (simplexFace (simplexFace s p.1) p.2) ((-1 : ℚ) ^ (p.1.val + p.2.val))) =
      -(∑ p ∈ S_le,
        Finsupp.single (simplexFace (simplexFace s p.1) p.2) ((-1 : ℚ) ^ (p.1.val + p.2.val))) := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_bij
      (fun (p : Fin (k + 3) × Fin (k + 2)) (hp : p ∈ S_le) =>
        (p.2.succ, (⟨p.1.val, by
          have h := (Finset.mem_filter.mp hp).2
          omega⟩ : Fin (k + 2))))
      ?_ ?_ ?_ ?_).symm
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      exact Prod.ext
        (Fin.ext (congr_arg (fun z : Fin (k + 2) => z.val) (congr_arg Prod.snd heq)))
        (Fin.succ_injective _ (congr_arg Prod.fst heq))
    · intro q hq
      have h := (Finset.mem_filter.mp hq).2
      have hq1_pos : 0 < q.1.val := by omega
      let i0 : Fin (k + 2) := q.2
      let j0 : Fin (k + 2) := ⟨q.1.val - 1, by omega⟩
      refine ⟨(i0.castSucc, j0), ?_, ?_⟩
      · simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, i0, j0]
        omega
      · ext
        · simp [j0]; omega
        · rfl
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      let i0 : Fin (k + 2) := ⟨p.1.val, by omega⟩
      have hp1 : p.1 = i0.castSucc := by ext; rfl
      have hij : i0 ≤ p.2 := h
      have hface : simplexFace (simplexFace s p.2.succ) i0 =
          simplexFace (simplexFace s p.1) p.2 := by
        rw [hp1]
        exact simplexFace_simplexFace s i0 p.2 hij
      rw [hface, ← Finsupp.single_neg]
      congr 1
      have hval : (p.2.succ : ℕ) + i0.val = (p.1.val + p.2.val) + 1 := by
        simp [i0, Fin.val_succ]; omega
      rw [hval, pow_succ]
      ring
  rw [hneg, add_neg_cancel]

private lemma boundary_boundary {k : ℕ} {E : Type*} [TopologicalSpace E]
    (w : Chain (k + 2) E) :
    boundary k (boundary (k + 1) w) = 0 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    have h1 : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, boundary_boundary_single, smul_zero]

private lemma isCycle_boundary {j : ℕ} {E : Type*} [TopologicalSpace E]
    (w : Chain (j + 1) E) : IsCycle (boundary j w) := by
  cases j with
  | zero => trivial
  | succ j' => exact boundary_boundary w

/- Section 2: Functorial pushforward on singular chains and `ChainIn` lemmas -/

private noncomputable def chainMap {k : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (f : C(E, F)) :
    Chain k E →ₗ[ℚ] Chain k F :=
  Finsupp.linearCombination ℚ (fun s => Finsupp.single (f.comp s) 1)

private lemma chainMap_single {k : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (f : C(E, F)) (s : Simplex k E) (q : ℚ) :
    chainMap f (Finsupp.single s q) = Finsupp.single (f.comp s) q := by
  simp [chainMap]

private lemma chainMap_id {k : ℕ} {E : Type*} [TopologicalSpace E] (c : Chain k E) :
    chainMap (ContinuousMap.id E) c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q => simp [chainMap_single]

private lemma chainMap_comp {k : ℕ} {E F G : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    (g : C(F, G)) (f : C(E, F)) (c : Chain k E) :
    chainMap (g.comp f) c = chainMap g (chainMap f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [chainMap_single, chainMap_single, chainMap_single]
    rfl

private lemma boundary_chainMap {k : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (f : C(E, F)) (c : Chain (k + 1) E) :
    boundary k (chainMap f c) = chainMap f (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [chainMap_single, boundary_single, boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [chainMap_single]
    rfl

private lemma chainIn_zero {k : ℕ} {E : Type*} [TopologicalSpace E] (X : Set E) :
    ChainIn X (0 : Chain k E) := by
  intro s hs
  exact absurd rfl hs

private lemma chainIn_add {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {a b : Chain k E} (ha : ChainIn X a) (hb : ChainIn X b) :
    ChainIn X (a + b) := by
  intro s hs t
  by_cases h1 : a s ≠ 0
  · exact ha s h1 t
  · push Not at h1
    have h2 : b s ≠ 0 := by
      intro hb0
      apply hs
      simp [h1, hb0]
    exact hb s h2 t

private lemma chainIn_neg {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {a : Chain k E} (ha : ChainIn X a) :
    ChainIn X (-a) := by
  intro s hs t
  apply ha s
  simpa using hs

private lemma chainIn_smul {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    (q : ℚ) {a : Chain k E} (ha : ChainIn X a) :
    ChainIn X (q • a) := by
  intro s hs t
  apply ha s
  intro h0
  apply hs
  simp [h0]

private lemma chainIn_sum {ι : Type*} {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    (S : Finset ι) (F : ι → Chain k E) (hF : ∀ i ∈ S, ChainIn X (F i)) :
    ChainIn X (∑ i ∈ S, F i) := by
  induction S using Finset.induction_on with
  | empty => simpa using chainIn_zero X
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact chainIn_add (hF i (Finset.mem_insert_self i t))
      (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)))

private lemma chainIn_chainMap_single {k : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] {Y : Set F}
    (f : C(E, F)) (hf : ∀ x, f x ∈ Y) (c : Chain k E) :
    ChainIn Y (chainMap f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simpa using chainIn_zero Y
  | add x y hx hy =>
    rw [map_add]
    exact chainIn_add hx hy
  | single s q =>
    rw [chainMap_single]
    intro σ hσ t
    have hEq : σ = f.comp s := by
      by_contra hne
      exact hσ (Finsupp.single_eq_of_ne hne)
    subst hEq
    exact hf (s t)

/- Section 3: Affine chains, cone operator, barycentric subdivision, and homotopy -/

private abbrev AffChain (k m : ℕ) := (Fin (k + 1) → BarySimplex m) →₀ ℚ

private noncomputable def affSimplex {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) :
    Simplex k (BarySimplex m) :=
  ⟨fun t =>
    ⟨fun r => ∑ a : Fin (k + 1), t.val a * (v a).val r,
      ⟨fun r => Finset.sum_nonneg fun a _ => mul_nonneg (t.property.1 a) ((v a).property.1 r),
       by
        rw [Finset.sum_comm]
        calc (∑ a : Fin (k + 1), ∑ r : Fin (m + 1), t.val a * (v a).val r)
            = ∑ a : Fin (k + 1), t.val a * (∑ r : Fin (m + 1), (v a).val r) :=
              Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
          _ = ∑ a : Fin (k + 1), t.val a :=
              Finset.sum_congr rfl fun a _ => by rw [(v a).property.2, mul_one]
          _ = 1 := t.property.2⟩⟩,
    Continuous.subtype_mk
      (continuous_pi fun r => continuous_finsetSum _ fun a _ =>
        ((continuous_apply a).comp continuous_subtype_val).mul continuous_const) _⟩

private lemma affSimplex_apply {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (t : BarySimplex k) (r : Fin (m + 1)) :
    affSimplex v t r = ∑ a : Fin (k + 1), t a * (v a) r := rfl

private noncomputable def idVert (m : ℕ) : Fin (m + 1) → BarySimplex m :=
  fun a => _root_.stdSimplex.vertex a

private lemma affSimplex_idVert (m : ℕ) :
    affSimplex (idVert m) = ContinuousMap.id (BarySimplex m) := by
  ext t r
  simp [affSimplex_apply, idVert, _root_.stdSimplex.vertex_coe, Pi.single_apply]

private lemma sum_stdSimplex_map {k m : ℕ} (f : Fin (k + 1) → Fin (m + 1))
    (t : BarySimplex k) (g : Fin (m + 1) → ℝ) :
    (∑ b : Fin (m + 1), _root_.stdSimplex.map f t b * g b) =
      ∑ a : Fin (k + 1), t a * g (f a) := by
  have ht : (⇑t : Fin (k + 1) → ℝ) = ∑ a : Fin (k + 1), t a • Pi.single a (1 : ℝ) := by
    ext x
    simp [Finset.sum_apply, Pi.single_apply]
  have hmap : (⇑(_root_.stdSimplex.map f t) : Fin (m + 1) → ℝ) =
      ∑ a : Fin (k + 1), t a • Pi.single (f a) (1 : ℝ) := by
    conv_lhs => rw [_root_.stdSimplex.map_coe, ht, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hvt : FunOnFinite.linearMap ℝ ℝ f (Pi.single a (1 : ℝ)) = Pi.single (f a) (1 : ℝ) :=
      congr_arg DFunLike.coe (_root_.stdSimplex.map_vertex (S := ℝ) f a)
    rw [map_smul, hvt]
  rw [hmap]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Pi.single_apply]

private lemma simplexFace_affSimplex {k m : ℕ} (v : Fin (k + 2) → BarySimplex m)
    (i : Fin (k + 2)) :
    simplexFace (affSimplex v) i = affSimplex (v ∘ i.succAbove) := by
  ext t r
  simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk, affSimplex_apply,
    Function.comp_apply]
  exact sum_stdSimplex_map i.succAbove t (fun b => (v b) r)

private lemma affSimplex_comp_map {k m r : ℕ} (f : Fin (m + 1) → Fin (r + 1))
    (v : Fin (k + 1) → BarySimplex m) :
    affSimplex (_root_.stdSimplex.map f ∘ v) =
      (⟨_root_.stdSimplex.map f, _root_.stdSimplex.continuous_map f⟩ :
        C(BarySimplex m, BarySimplex r)).comp (affSimplex v) := by
  ext t b
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, affSimplex_apply, Function.comp_apply]
  have hlin : _root_.stdSimplex.map f (affSimplex v t) b =
      (FunOnFinite.linearMap ℝ ℝ f (∑ a : Fin (k + 1), t a • (⇑(v a) : Fin (m + 1) → ℝ))) b := by
    rw [_root_.stdSimplex.map_coe]
    have harg : (⇑(affSimplex v t) : Fin (m + 1) → ℝ) =
        ∑ a : Fin (k + 1), t a • (⇑(v a) : Fin (m + 1) → ℝ) := by
      ext x
      simp [affSimplex_apply, Finset.sum_apply]
    rw [harg]
  rw [hlin, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, _root_.stdSimplex.map_coe]

private noncomputable def evalAff {k m : ℕ} : AffChain k m →ₗ[ℚ] Chain k (BarySimplex m) :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (affSimplex v) 1)

private lemma evalAff_single {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    evalAff (Finsupp.single v q) = Finsupp.single (affSimplex v) q := by
  simp [evalAff]

private noncomputable def affBoundary (k : ℕ) {m : ℕ} :
    AffChain (k + 1) m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ (fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val))

private lemma affBoundary_single {k m : ℕ} (v : Fin (k + 2) → BarySimplex m) (q : ℚ) :
    affBoundary k (Finsupp.single v q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
  simp [affBoundary]

private lemma evalAff_affBoundary {k m : ℕ} (α : AffChain (k + 1) m) :
    evalAff (affBoundary k α) = boundary k (evalAff α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [affBoundary_single, evalAff_single, boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalAff_single, simplexFace_affSimplex]

private lemma affBoundary_affBoundary_single {k m : ℕ} (v : Fin (k + 3) → BarySimplex m) :
    affBoundary k (affBoundary (k + 1) (Finsupp.single v 1)) = 0 := by
  rw [affBoundary_single, one_smul, map_sum]
  have hterm : ∀ l : Fin (k + 3),
      affBoundary k (Finsupp.single (v ∘ l.succAbove) ((-1 : ℚ) ^ l.val)) =
        ∑ i : Fin (k + 2),
          Finsupp.single ((v ∘ l.succAbove) ∘ i.succAbove) ((-1 : ℚ) ^ (l.val + i.val)) := by
    intro l
    rw [affBoundary_single, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, pow_add]
  simp_rw [hterm]
  rw [← Finset.sum_product']
  let S_le : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter (fun p => p.1.val ≤ p.2.val)
  let S_gt : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter (fun p => p.2.val < p.1.val)
  have hdisj : Disjoint S_le S_gt := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2; omega
  have hunion : S_le ∪ S_gt = Finset.univ := by
    ext p
    simp only [S_le, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [Finset.univ_product_univ, ← hunion, Finset.sum_union hdisj]
  have hneg : (∑ p ∈ S_gt,
      Finsupp.single ((v ∘ p.1.succAbove) ∘ p.2.succAbove) ((-1 : ℚ) ^ (p.1.val + p.2.val))) =
      -(∑ p ∈ S_le,
        Finsupp.single ((v ∘ p.1.succAbove) ∘ p.2.succAbove) ((-1 : ℚ) ^ (p.1.val + p.2.val))) := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_bij
      (fun (p : Fin (k + 3) × Fin (k + 2)) (hp : p ∈ S_le) =>
        (p.2.succ, (⟨p.1.val, by have h := (Finset.mem_filter.mp hp).2; omega⟩ : Fin (k + 2))))
      ?_ ?_ ?_ ?_).symm
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
    · intro p₁ hp₁ p₂ hp₂ heq
      exact Prod.ext
        (Fin.ext (congr_arg (fun z : Fin (k + 2) => z.val) (congr_arg Prod.snd heq)))
        (Fin.succ_injective _ (congr_arg Prod.fst heq))
    · intro q hq
      have h := (Finset.mem_filter.mp hq).2
      let i0 : Fin (k + 2) := q.2
      let j0 : Fin (k + 2) := ⟨q.1.val - 1, by omega⟩
      refine ⟨(i0.castSucc, j0), ?_, ?_⟩
      · simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, i0, j0]; omega
      · ext
        · simp [j0]; omega
        · rfl
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      let i0 : Fin (k + 2) := ⟨p.1.val, by omega⟩
      have hp1 : p.1 = i0.castSucc := by ext; rfl
      have hcomp : (v ∘ p.2.succ.succAbove) ∘ i0.succAbove =
          (v ∘ p.1.succAbove) ∘ p.2.succAbove := by
        rw [hp1]
        funext x
        simp only [Function.comp_apply]
        rw [succAbove_succ_comp h x]
      rw [hcomp, ← Finsupp.single_neg]
      congr 1
      have hval : (p.2.succ : ℕ) + i0.val = (p.1.val + p.2.val) + 1 := by
        simp [i0, Fin.val_succ]; omega
      rw [hval, pow_succ]; ring
  rw [hneg, add_neg_cancel]

private lemma affBoundary_affBoundary {k m : ℕ} (α : AffChain (k + 2) m) :
    affBoundary k (affBoundary (k + 1) α) = 0 := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    have h1 : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, affBoundary_affBoundary_single, smul_zero]

private noncomputable def affCone {k m : ℕ} (b : BarySimplex m) :
    AffChain k m →ₗ[ℚ] AffChain (k + 1) m :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (Fin.cons b v) 1)

private lemma affCone_single {k m : ℕ} (b : BarySimplex m)
    (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    affCone b (Finsupp.single v q) = Finsupp.single (Fin.cons b v) q := by
  simp [affCone]

private noncomputable def affAug {m : ℕ} : AffChain 0 m →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

private lemma affAug_affBoundary_zero {m : ℕ} (α : AffChain 1 m) :
    affAug (affBoundary 0 α) = 0 := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [affBoundary_single, map_smul, map_sum, Fin.sum_univ_two]
    simp [affAug]

private lemma affBoundary_zero_affCone {m : ℕ} (b : BarySimplex m) (α : AffChain 0 m) :
    affBoundary 0 (affCone b α) = α - affAug α • Finsupp.single (fun _ => b) 1 := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, add_smul]
    abel
  | single v q =>
    rw [affCone_single, affBoundary_single, Fin.sum_univ_two]
    have h0 : Fin.cons b v ∘ (0 : Fin 2).succAbove = v := by
      funext x
      fin_cases x
      rfl
    have h1 : Fin.cons b v ∘ (1 : Fin 2).succAbove = (fun _ : Fin 1 => b) := by
      funext x
      fin_cases x
      rfl
    rw [h0, h1]
    simp [affAug, Finsupp.smul_single, sub_eq_add_neg]

private lemma affBoundary_succ_affCone {k m : ℕ} (b : BarySimplex m) (α : AffChain (k + 1) m) :
    affBoundary (k + 1) (affCone b α) = α - affCone b (affBoundary k α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single v q =>
    rw [affCone_single, affBoundary_single, affBoundary_single, map_smul, map_sum]
    rw [Fin.sum_univ_succ]
    have h0 : Fin.cons b v ∘ (0 : Fin (k + 3)).succAbove = v := by
      funext x
      simp [Fin.succAbove_zero]
    have hsucc : ∀ i : Fin (k + 2),
        Fin.cons b v ∘ i.succ.succAbove = Fin.cons b (v ∘ i.succAbove) := by
      intro i
      funext x
      refine Fin.cases ?_ ?_ x
      · have h0' : i.succ.succAbove (0 : Fin (k + 2)) = 0 := by
          ext
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.val_castSucc]
          rw [if_pos (Nat.succ_pos _)]
          rfl
        simp [h0']
      · intro y
        have hs' : i.succ.succAbove y.succ = (i.succAbove y).succ := by
          ext
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
          split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
        simp [hs']
    rw [h0, Fin.val_zero, pow_zero, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one,
        sub_eq_add_neg, ← smul_neg, ← Finset.sum_neg_distrib]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsucc i, affCone_single, ← Finsupp.single_neg]
    congr 1
    rw [Fin.val_succ, pow_succ]
    ring

private noncomputable def bary {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) : BarySimplex m :=
  ⟨fun r => ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (k + 1), (v a).val r,
    ⟨fun r => mul_nonneg (inv_nonneg.mpr (by positivity))
        (Finset.sum_nonneg fun a _ => (v a).property.1 r),
     by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hsum : (∑ a : Fin (k + 1), ∑ r : Fin (m + 1), (v a).val r) = ((k + 1 : ℕ) : ℝ) := by
        calc (∑ a : Fin (k + 1), ∑ r : Fin (m + 1), (v a).val r)
            = ∑ _a : Fin (k + 1), (1 : ℝ) := Finset.sum_congr rfl fun a _ => (v a).property.2
          _ = ((k + 1 : ℕ) : ℝ) := by simp
      rw [hsum]
      exact inv_mul_cancel₀ (by positivity)⟩⟩

private noncomputable def affSd : (k : ℕ) → {m : ℕ} → AffChain k m →ₗ[ℚ] AffChain k m
  | 0, _ => LinearMap.id
  | k + 1, _ =>
    Finsupp.linearCombination ℚ (fun v =>
      affCone (bary v) (affSd k (affBoundary k (Finsupp.single v 1))))

private lemma affSd_zero {m : ℕ} (α : AffChain 0 m) : affSd 0 α = α := rfl

private lemma affSd_succ_single {k m : ℕ} (v : Fin (k + 2) → BarySimplex m) (q : ℚ) :
    affSd (k + 1) (Finsupp.single v q) =
      q • affCone (bary v) (affSd k (affBoundary k (Finsupp.single v 1))) := by
  simp [affSd]

private lemma affBoundary_affSd : ∀ (k : ℕ) {m : ℕ} (α : AffChain (k + 1) m),
    affBoundary k (affSd (k + 1) α) = affSd k (affBoundary k α)
  | 0, _, α => by
    induction α using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v q =>
      rw [affSd_succ_single, map_smul, affBoundary_zero_affCone, affSd_zero,
          affAug_affBoundary_zero, zero_smul, sub_zero]
      have h1 : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1, map_smul, affSd_zero]
  | k + 1, _, α => by
    induction α using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v q =>
      rw [affSd_succ_single, map_smul, affBoundary_succ_affCone,
          affBoundary_affSd k, affBoundary_affBoundary, map_zero, map_zero, sub_zero]
      have h1 : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1, map_smul, map_smul]

private noncomputable def affH : (k : ℕ) → {m : ℕ} → AffChain k m →ₗ[ℚ] AffChain (k + 1) m
  | 0, _ => 0
  | k + 1, _ =>
    Finsupp.linearCombination ℚ (fun v =>
      affCone (bary v)
        (affSd (k + 1) (Finsupp.single v 1) - Finsupp.single v 1 -
          affH k (affBoundary k (Finsupp.single v 1))))

private lemma affH_succ_single {k m : ℕ} (v : Fin (k + 2) → BarySimplex m) (q : ℚ) :
    affH (k + 1) (Finsupp.single v q) =
      q • affCone (bary v)
        (affSd (k + 1) (Finsupp.single v 1) - Finsupp.single v 1 -
          affH k (affBoundary k (Finsupp.single v 1))) := by
  simp [affH]

private lemma affBoundary_affH_succ : ∀ (k : ℕ) {m : ℕ} (α : AffChain (k + 1) m),
    affBoundary (k + 1) (affH (k + 1) α) + affH k (affBoundary k α) =
      affSd (k + 1) α - α
  | 0, _, α => by
    induction α using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add]
      calc affBoundary 1 (affH 1 x) + affBoundary 1 (affH 1 y) +
            (affH 0 (affBoundary 0 x) + affH 0 (affBoundary 0 y))
          = (affBoundary 1 (affH 1 x) + affH 0 (affBoundary 0 x)) +
            (affBoundary 1 (affH 1 y) + affH 0 (affBoundary 0 y)) := by abel
        _ = (affSd 1 x - x) + (affSd 1 y - y) := by rw [hx, hy]
        _ = (affSd 1 x + affSd 1 y) - (x + y) := by abel
    | single v q =>
      have h1 : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [affH_succ_single, map_smul, affBoundary_succ_affCone]
      have h0 : affH 0 (affBoundary 0 (Finsupp.single v 1)) = 0 := rfl
      have h0q : affH 0 (affBoundary 0 (Finsupp.single v q)) = 0 := rfl
      rw [h0, sub_zero, h0q, add_zero, map_sub, affBoundary_affSd 0, affSd_zero,
          sub_self, map_zero, sub_zero]
      rw [h1, map_smul, smul_sub]
  | k + 1, _, α => by
    induction α using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add]
      calc affBoundary (k + 2) (affH (k + 2) x) + affBoundary (k + 2) (affH (k + 2) y) +
            (affH (k + 1) (affBoundary (k + 1) x) + affH (k + 1) (affBoundary (k + 1) y))
          = (affBoundary (k + 2) (affH (k + 2) x) + affH (k + 1) (affBoundary (k + 1) x)) +
            (affBoundary (k + 2) (affH (k + 2) y) + affH (k + 1) (affBoundary (k + 1) y)) := by abel
        _ = (affSd (k + 2) x - x) + (affSd (k + 2) y - y) := by rw [hx, hy]
        _ = (affSd (k + 2) x + affSd (k + 2) y) - (x + y) := by abel
    | single v q =>
      have h1 : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [affH_succ_single, map_smul, affBoundary_succ_affCone]
      have hinner : affBoundary (k + 1)
          (affSd (k + 2) (Finsupp.single v 1) - Finsupp.single v 1 -
            affH (k + 1) (affBoundary (k + 1) (Finsupp.single v 1))) = 0 := by
        rw [map_sub, map_sub, affBoundary_affSd (k + 1)]
        have hih := affBoundary_affH_succ k (affBoundary (k + 1) (Finsupp.single v 1))
        rw [affBoundary_affBoundary, map_zero, add_zero] at hih
        rw [hih, sub_self]
      rw [hinner, map_zero, sub_zero, h1, map_smul, map_smul, map_smul, smul_sub, smul_sub]
      abel

/- Section 4: Naturality of `affSd` and `affH` under `stdSimplex.map f` -/

private noncomputable def affMap {k m r : ℕ} (f : Fin (m + 1) → Fin (r + 1)) :
    AffChain k m →ₗ[ℚ] AffChain k r :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (_root_.stdSimplex.map f ∘ v) 1)

private lemma affMap_single {k m r : ℕ} (f : Fin (m + 1) → Fin (r + 1))
    (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    affMap f (Finsupp.single v q) = Finsupp.single (_root_.stdSimplex.map f ∘ v) q := by
  simp [affMap]

private lemma bary_apply {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (r : Fin (m + 1)) :
    bary v r = ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (k + 1), (v a) r := rfl

private lemma bary_map {k m r : ℕ} (f : Fin (m + 1) → Fin (r + 1))
    (v : Fin (k + 1) → BarySimplex m) :
    _root_.stdSimplex.map f (bary v) = bary (_root_.stdSimplex.map f ∘ v) := by
  ext b
  have h1 : (⇑(bary v) : Fin (m + 1) → ℝ) =
      ((k + 1 : ℕ) : ℝ)⁻¹ • ∑ a : Fin (k + 1), (⇑(v a) : Fin (m + 1) → ℝ) := by
    ext x
    simp [bary_apply, Finset.sum_apply]
  rw [_root_.stdSimplex.map_coe, h1, map_smul, map_sum]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, bary_apply, Function.comp_apply]
  rfl

private lemma affMap_affBoundary {k m r : ℕ} (f : Fin (m + 1) → Fin (r + 1))
    (α : AffChain (k + 1) m) :
    affMap f (affBoundary k α) = affBoundary k (affMap f α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [affBoundary_single, affMap_single, affBoundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [affMap_single]
    rfl

private lemma affMap_affCone {k m r : ℕ} (f : Fin (m + 1) → Fin (r + 1))
    (b : BarySimplex m) (α : AffChain k m) :
    affMap f (affCone b α) = affCone (_root_.stdSimplex.map f b) (affMap f α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [affCone_single, affMap_single, affMap_single, affCone_single]
    congr 1
    funext x
    refine Fin.cases rfl (fun _ => rfl) x

private lemma affMap_affSd : ∀ (k : ℕ) {m r : ℕ} (f : Fin (m + 1) → Fin (r + 1))
    (α : AffChain k m),
    affMap f (affSd k α) = affSd k (affMap f α)
  | 0, _, _, _, _ => rfl
  | k + 1, _, _, f, α => by
    induction α using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v q =>
      rw [affSd_succ_single, affMap_single, affSd_succ_single, map_smul,
          affMap_affCone, bary_map, affMap_affSd k, affMap_affBoundary, affMap_single]

private lemma affMap_affH : ∀ (k : ℕ) {m r : ℕ} (f : Fin (m + 1) → Fin (r + 1))
    (α : AffChain k m),
    affMap f (affH k α) = affH k (affMap f α)
  | 0, _, _, _, _ => by simp [affH]
  | k + 1, _, _, f, α => by
    induction α using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v q =>
      rw [affH_succ_single, affMap_single, affH_succ_single, map_smul,
          affMap_affCone, bary_map]
      congr 2
      rw [map_sub, map_sub, affMap_affSd (k + 1), affMap_affH k, affMap_affBoundary, affMap_single]

private lemma evalAff_affMap {k m r : ℕ} (f : Fin (m + 1) → Fin (r + 1))
    (α : AffChain k m) :
    evalAff (affMap f α) =
      chainMap ⟨_root_.stdSimplex.map f, _root_.stdSimplex.continuous_map f⟩ (evalAff α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [affMap_single, evalAff_single, evalAff_single, chainMap_single, affSimplex_comp_map]

/- Section 5: Singular barycentric subdivision `sd` and homotopy `homH` -/

private noncomputable def sd (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E =>
    chainMap s (evalAff (affSd k (Finsupp.single (idVert k) 1))))

private lemma sd_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex k E) (q : ℚ) :
    sd k (Finsupp.single s q) =
      q • chainMap s (evalAff (affSd k (Finsupp.single (idVert k) 1))) := by
  simp [sd]

private noncomputable def homH (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain (k + 1) E :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E =>
    chainMap s (evalAff (affH k (Finsupp.single (idVert k) 1))))

private lemma homH_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex k E) (q : ℚ) :
    homH k (Finsupp.single s q) =
      q • chainMap s (evalAff (affH k (Finsupp.single (idVert k) 1))) := by
  simp [homH]

private lemma idVert_comp_succAbove {k : ℕ} (i : Fin (k + 2)) :
    idVert (k + 1) ∘ i.succAbove = _root_.stdSimplex.map i.succAbove ∘ idVert k := by
  funext a
  simp [idVert, _root_.stdSimplex.map_vertex]

private lemma boundary_sd {k : ℕ} {E : Type*} [TopologicalSpace E]
    (c : Chain (k + 1) E) :
    boundary k (sd (k + 1) c) = sd k (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [sd_single, map_smul, boundary_chainMap, ← evalAff_affBoundary, affBoundary_affSd,
        affBoundary_single, one_smul, map_sum, map_sum, map_sum,
        boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sd_single, idVert_comp_succAbove, ← affMap_single, ← affMap_affSd, evalAff_affMap,
        ← chainMap_comp]
    have h1 : Finsupp.single (idVert k) ((-1 : ℚ) ^ i.val) =
        ((-1 : ℚ) ^ i.val) • Finsupp.single (idVert k) 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, map_smul]
    rfl

private lemma boundary_homH_succ {k : ℕ} {E : Type*} [TopologicalSpace E]
    (c : Chain (k + 1) E) :
    boundary (k + 1) (homH (k + 1) c) + homH k (boundary k c) = sd (k + 1) c - c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    calc boundary (k + 1) (homH (k + 1) x) + boundary (k + 1) (homH (k + 1) y) +
          (homH k (boundary k x) + homH k (boundary k y))
        = (boundary (k + 1) (homH (k + 1) x) + homH k (boundary k x)) +
          (boundary (k + 1) (homH (k + 1) y) + homH k (boundary k y)) := by abel
      _ = (sd (k + 1) x - x) + (sd (k + 1) y - y) := by rw [hx, hy]
      _ = (sd (k + 1) x + sd (k + 1) y) - (x + y) := by abel
  | single s q =>
    rw [homH_single, map_smul, boundary_chainMap, ← evalAff_affBoundary]
    have hhom := affBoundary_affH_succ k (Finsupp.single (idVert (k + 1)) (1 : ℚ))
    have hbd : affBoundary (k + 1) (affH (k + 1) (Finsupp.single (idVert (k + 1)) 1)) =
        affSd (k + 1) (Finsupp.single (idVert (k + 1)) 1) -
          Finsupp.single (idVert (k + 1)) 1 -
          affH k (affBoundary k (Finsupp.single (idVert (k + 1)) 1)) :=
      eq_sub_of_add_eq hhom
    rw [hbd, map_sub, map_sub, map_sub, map_sub, evalAff_single, affSimplex_idVert,
        chainMap_single, ContinuousMap.comp_id]
    have hhom_bd :
        q • chainMap s (evalAff (affH k (affBoundary k (Finsupp.single (idVert (k + 1)) 1)))) =
        homH k (boundary k (Finsupp.single s q)) := by
      rw [affBoundary_single, one_smul, map_sum, map_sum, map_sum,
          boundary_single, map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [homH_single, idVert_comp_succAbove, ← affMap_single, ← affMap_affH, evalAff_affMap,
          ← chainMap_comp]
      have h1 : Finsupp.single (idVert k) ((-1 : ℚ) ^ i.val) =
          ((-1 : ℚ) ^ i.val) • Finsupp.single (idVert k) 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1, map_smul, map_smul, map_smul]
      rfl
    rw [smul_sub, smul_sub, hhom_bd, sub_add_cancel, sd_single, Finsupp.smul_single,
        smul_eq_mul, mul_one]

private lemma affSimplex_comp_affSimplex {r k m : ℕ}
    (v : Fin (k + 1) → BarySimplex m) (u : Fin (r + 1) → BarySimplex k) :
    affSimplex (affSimplex v ∘ u) = (affSimplex v).comp (affSimplex u) := by
  ext t b
  simp only [ContinuousMap.comp_apply, affSimplex_apply, Function.comp_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  ring

private lemma affSimplex_idVert_comp {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) :
    affSimplex v ∘ idVert k = v := by
  funext a
  ext r
  simp [affSimplex_apply, idVert, _root_.stdSimplex.vertex_coe, Pi.single_apply]

private lemma bary_affSimplex {r k m : ℕ}
    (v : Fin (k + 1) → BarySimplex m) (u : Fin (r + 1) → BarySimplex k) :
    affSimplex v (bary u) = bary (affSimplex v ∘ u) := by
  ext b
  simp only [affSimplex_apply, bary_apply, Function.comp_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  ring

private noncomputable def affPush {r k m : ℕ} (v : Fin (k + 1) → BarySimplex m) :
    AffChain r k →ₗ[ℚ] AffChain r m :=
  Finsupp.linearCombination ℚ (fun u => Finsupp.single (affSimplex v ∘ u) 1)

private lemma affPush_single {r k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (u : Fin (r + 1) → BarySimplex k) (q : ℚ) :
    affPush v (Finsupp.single u q) = Finsupp.single (affSimplex v ∘ u) q := by
  simp [affPush]

private lemma affPush_affBoundary {r k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (α : AffChain (r + 1) k) :
    affPush v (affBoundary r α) = affBoundary r (affPush v α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single u q =>
    rw [affBoundary_single, affPush_single, affBoundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [affPush_single]
    rfl

private lemma affPush_affCone {r k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (b : BarySimplex k) (α : AffChain r k) :
    affPush v (affCone b α) = affCone (affSimplex v b) (affPush v α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single u q =>
    rw [affCone_single, affPush_single, affPush_single, affCone_single]
    congr 1
    funext x
    refine Fin.cases rfl (fun _ => rfl) x

private lemma affPush_affSd : ∀ (r : ℕ) {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (α : AffChain r k),
    affPush v (affSd r α) = affSd r (affPush v α)
  | 0, _, _, _, _ => rfl
  | r + 1, _, _, v, α => by
    induction α using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single u q =>
      rw [affSd_succ_single, affPush_single, affSd_succ_single, map_smul,
          affPush_affCone, bary_affSimplex, affPush_affSd r, affPush_affBoundary, affPush_single]

private lemma evalAff_affPush {r k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (α : AffChain r k) :
    evalAff (affPush v α) = chainMap (affSimplex v) (evalAff α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single u q =>
    rw [affPush_single, evalAff_single, evalAff_single, chainMap_single,
        affSimplex_comp_affSimplex]

private lemma chainIn_sd {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain k E} (hc : ChainIn X c) : ChainIn X (sd k c) := by
  have hsum : c = ∑ s ∈ c.support, Finsupp.single s (c s) := (Finsupp.sum_single c).symm
  rw [hsum, map_sum]
  refine chainIn_sum c.support _ fun s hs => ?_
  rw [sd_single]
  exact chainIn_smul _ (chainIn_chainMap_single s (hc s (Finsupp.mem_support_iff.mp hs)) _)

private lemma chainIn_homH {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain k E} (hc : ChainIn X c) : ChainIn X (homH k c) := by
  have hsum : c = ∑ s ∈ c.support, Finsupp.single s (c s) := (Finsupp.sum_single c).symm
  rw [hsum, map_sum]
  refine chainIn_sum c.support _ fun s hs => ?_
  rw [homH_single]
  exact chainIn_smul _ (chainIn_chainMap_single s (hc s (Finsupp.mem_support_iff.mp hs)) _)

private lemma sd_chainMap {k : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (f : C(E, F)) (c : Chain k E) :
    sd k (chainMap f c) = chainMap f (sd k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [chainMap_single, sd_single, sd_single, map_smul, chainMap_comp]

private lemma sd_evalAff {k m : ℕ} (α : AffChain k m) :
    sd k (evalAff α) = evalAff (affSd k α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [evalAff_single, sd_single]
    have hq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hq, map_smul, map_smul]
    congr 1
    rw [← evalAff_affPush, affPush_affSd, affPush_single, affSimplex_idVert_comp]

/- Section 6: Mesh shrinking under affine barycentric subdivision -/

private noncomputable def mesh {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) : ℝ :=
  Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩ (fun p : Fin (k + 1) × Fin (k + 1) => dist (v p.1) (v p.2))

private lemma dist_le_mesh {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (a b : Fin (k + 1)) : dist (v a) (v b) ≤ mesh v :=
  Finset.le_sup' (fun p : Fin (k + 1) × Fin (k + 1) => dist (v p.1) (v p.2))
    (Finset.mem_univ (a, b))

private lemma mesh_nonneg {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) : 0 ≤ mesh v :=
  le_trans dist_nonneg (dist_le_mesh v 0 0)

private lemma mesh_le_iff {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) {M : ℝ} :
    mesh v ≤ M ↔ ∀ a b : Fin (k + 1), dist (v a) (v b) ≤ M :=
  ⟨fun h a b => le_trans (dist_le_mesh v a b) h,
   fun h => Finset.sup'_le _ _ fun p _ => h p.1 p.2⟩

private lemma simplex_nonneg {k : ℕ} (t : BarySimplex k) (a : Fin (k + 1)) : 0 ≤ t a :=
  t.property.1 a

private lemma simplex_sum_one {k : ℕ} (t : BarySimplex k) : ∑ a : Fin (k + 1), t a = 1 :=
  t.property.2

private lemma abs_sub_le_dist_simplex {m : ℕ} (x y : BarySimplex m) (r : Fin (m + 1)) :
    |x r - y r| ≤ dist x y := by
  rw [← Real.dist_eq, Subtype.dist_eq]
  exact dist_le_pi_dist x.val y.val r

private lemma dist_simplex_le_iff {m : ℕ} {x y : BarySimplex m} {M : ℝ} (hM : 0 ≤ M) :
    dist x y ≤ M ↔ ∀ r : Fin (m + 1), |x r - y r| ≤ M := by
  rw [Subtype.dist_eq, dist_pi_le_iff hM]
  simp only [Real.dist_eq]
  rfl

private lemma dist_bary_vertex_le {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (a : Fin (k + 1)) :
    dist (bary v) (v a) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) * mesh v := by
  rw [dist_simplex_le_iff (mul_nonneg (by positivity) (mesh_nonneg v))]
  intro r
  have hdiff : (bary v) r - (v a) r =
      ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ b ∈ Finset.univ.erase a, ((v b) r - (v a) r) := by
    change ((k + 1 : ℕ) : ℝ)⁻¹ * (∑ b : Fin (k + 1), (v b) r) - (v a) r = _
    have hsum1 : (∑ _b : Fin (k + 1), (v a) r) = ((k + 1 : ℕ) : ℝ) * (v a) r := by simp
    have hpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have herase : ∑ b : Fin (k + 1), ((v b) r - (v a) r) =
        ∑ b ∈ Finset.univ.erase a, ((v b) r - (v a) r) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), sub_self, zero_add]
    rw [← herase, Finset.sum_sub_distrib, hsum1, mul_sub, inv_mul_cancel_left₀ hpos]
  rw [hdiff, abs_mul, abs_inv, abs_of_nonneg (by positivity)]
  have htri : |∑ b ∈ Finset.univ.erase a, ((v b) r - (v a) r)| ≤
      ∑ _b ∈ Finset.univ.erase a, mesh v := by
    calc |∑ b ∈ Finset.univ.erase a, ((v b) r - (v a) r)|
        ≤ ∑ b ∈ Finset.univ.erase a, |(v b) r - (v a) r| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ Finset.univ.erase a, dist (v b) (v a) :=
          Finset.sum_le_sum fun b _ => abs_sub_le_dist_simplex (v b) (v a) r
      _ ≤ ∑ _b ∈ Finset.univ.erase a, mesh v :=
          Finset.sum_le_sum fun b _ => dist_le_mesh v b a
  have hcard : (Finset.univ.erase a : Finset (Fin (k + 1))).card = k := by simp
  calc ((k + 1 : ℕ) : ℝ)⁻¹ * |∑ b ∈ Finset.univ.erase a, ((v b) r - (v a) r)|
      ≤ ((k + 1 : ℕ) : ℝ)⁻¹ * (∑ _b ∈ Finset.univ.erase a, mesh v) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = ((k + 1 : ℕ) : ℝ)⁻¹ * ((k : ℝ) * mesh v) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ = (k : ℝ) / ((k + 1 : ℕ) : ℝ) * mesh v := by ring

private lemma dist_affSimplex_le_mesh {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (x y : BarySimplex k) :
    dist (affSimplex v x) (affSimplex v y) ≤ mesh v := by
  have hpoint : ∀ (z : BarySimplex k) (b : Fin (k + 1)),
      dist (affSimplex v z) (v b) ≤ mesh v := by
    intro z b
    rw [dist_simplex_le_iff (mesh_nonneg v)]
    intro r
    have hdiff : affSimplex v z r - (v b) r =
        ∑ a : Fin (k + 1), z a * ((v a) r - (v b) r) := by
      simp only [affSimplex_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        simplex_sum_one z, one_mul]
    rw [hdiff]
    calc |∑ a : Fin (k + 1), z a * ((v a) r - (v b) r)|
        ≤ ∑ a : Fin (k + 1), |z a * ((v a) r - (v b) r)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin (k + 1), z a * mesh v := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_of_nonneg (simplex_nonneg z a)]
          exact mul_le_mul_of_nonneg_left
            (le_trans (abs_sub_le_dist_simplex (v a) (v b) r) (dist_le_mesh v a b))
            (simplex_nonneg z a)
      _ = (∑ a : Fin (k + 1), z a) * mesh v := (Finset.sum_mul ..).symm
      _ = mesh v := by rw [simplex_sum_one z, one_mul]
  rw [dist_simplex_le_iff (mesh_nonneg v)]
  intro r
  have hdiff : affSimplex v x r - affSimplex v y r =
      ∑ a : Fin (k + 1), x a * ((v a) r - affSimplex v y r) := by
    simp only [affSimplex_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      simplex_sum_one x, one_mul]
  rw [hdiff]
  calc |∑ a : Fin (k + 1), x a * ((v a) r - affSimplex v y r)|
      ≤ ∑ a : Fin (k + 1), |x a * ((v a) r - affSimplex v y r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin (k + 1), x a * mesh v := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (simplex_nonneg x a)]
        apply mul_le_mul_of_nonneg_left _ (simplex_nonneg x a)
        rw [abs_sub_comm]
        exact le_trans (abs_sub_le_dist_simplex (affSimplex v y) (v a) r) (hpoint y a)
    _ = (∑ a : Fin (k + 1), x a) * mesh v := (Finset.sum_mul ..).symm
    _ = mesh v := by rw [simplex_sum_one x, one_mul]

private lemma dist_bary_affSimplex_le {k m : ℕ} (v : Fin (k + 2) → BarySimplex m)
    (s : BarySimplex (k + 1)) :
    dist (bary v) (affSimplex v s) ≤ ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) * mesh v := by
  rw [dist_simplex_le_iff (mul_nonneg (by positivity) (mesh_nonneg v))]
  intro r
  have hdiff : (bary v) r - affSimplex v s r =
      ∑ c : Fin (k + 2), s c * ((bary v) r - (v c) r) := by
    simp only [affSimplex_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      simplex_sum_one s, one_mul]
  rw [hdiff]
  calc |∑ c : Fin (k + 2), s c * ((bary v) r - (v c) r)|
      ≤ ∑ c : Fin (k + 2), |s c * ((bary v) r - (v c) r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : Fin (k + 2), s c * (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) * mesh v) := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [abs_mul, abs_of_nonneg (simplex_nonneg s c)]
        exact mul_le_mul_of_nonneg_left
          (le_trans (abs_sub_le_dist_simplex (bary v) (v c) r) (dist_bary_vertex_le v c))
          (simplex_nonneg s c)
    _ = (∑ c : Fin (k + 2), s c) * (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) * mesh v) :=
        (Finset.sum_mul ..).symm
    _ = ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) * mesh v := by rw [simplex_sum_one s, one_mul]

private lemma affSd_support_in_conv : ∀ (k : ℕ) {m : ℕ}
    (v : Fin (k + 1) → BarySimplex m) (w : Fin (k + 1) → BarySimplex m),
    affSd k (Finsupp.single v 1) w ≠ 0 →
    (∀ a, ∃ t : BarySimplex k, w a = affSimplex v t) ∧
    mesh w ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) * mesh v
  | 0, _, v, w, hw => by
    rw [affSd_zero] at hw
    have heq : w = v := by
      by_contra hne
      exact hw (Finsupp.single_eq_of_ne hne)
    subst heq
    refine ⟨fun a => ⟨_root_.stdSimplex.vertex a, ?_⟩, ?_⟩
    · ext r
      fin_cases a
      simp [affSimplex_apply]
    · rw [mesh_le_iff]
      intro a b
      fin_cases a; fin_cases b
      simp
  | k + 1, _, v, w, hw => by
    rw [affSd_succ_single, one_smul, affBoundary_single, one_smul, map_sum, map_sum] at hw
    have hex : ∃ i : Fin (k + 2),
        affCone (bary v) (affSd k (Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val))) w ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hw
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun i _ => hall i
    obtain ⟨i, hi⟩ := hex
    have hq : Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) =
        ((-1 : ℚ) ^ i.val) • Finsupp.single (v ∘ i.succAbove) 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hq, map_smul, map_smul, Finsupp.smul_apply] at hi
    have hi' : affCone (bary v) (affSd k (Finsupp.single (v ∘ i.succAbove) 1)) w ≠ 0 := by
      intro h0
      exact hi (by simp [h0])
    set α := affSd k (Finsupp.single (v ∘ i.succAbove) 1)
    have hα_sum : α = ∑ u ∈ α.support, Finsupp.single u (α u) := (Finsupp.sum_single α).symm
    rw [hα_sum, map_sum] at hi'
    have hexu : ∃ u ∈ α.support, affCone (bary v) (Finsupp.single u (α u)) w ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hi'
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun u hu => hall u hu
    obtain ⟨u, hu_mem, hu_ne⟩ := hexu
    rw [affCone_single] at hu_ne
    have hw_eq : w = Fin.cons (bary v) u := by
      by_contra hne
      exact hu_ne (Finsupp.single_eq_of_ne hne)
    have hih := affSd_support_in_conv k (v ∘ i.succAbove) u (Finsupp.mem_support_iff.mp hu_mem)
    rw [hw_eq]
    constructor
    · intro a
      refine Fin.cases ?_ ?_ a
      · refine ⟨bary (idVert (k + 1)), ?_⟩
        ext r
        simp only [Fin.cons_zero, affSimplex_apply]
        change ((k + 2 : ℕ) : ℝ)⁻¹ * (∑ a : Fin (k + 2), (v a) r) =
          ∑ a : Fin (k + 2), (((k + 2 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (k + 2), (idVert (k + 1) c) a) * (v a) r
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h1 : (∑ c : Fin (k + 2), (idVert (k + 1) c) a) = 1 := by
          simp [idVert, _root_.stdSimplex.vertex_coe, Pi.single_apply]
        rw [h1, mul_one]
      · intro a'
        obtain ⟨t, ht⟩ := hih.1 a'
        refine ⟨_root_.stdSimplex.map i.succAbove t, ?_⟩
        rw [Fin.cons_succ, ht]
        have hface := congr_arg (fun g : Simplex k (BarySimplex _) => g t) (simplexFace_affSimplex v i)
        simpa [simplexFace] using hface.symm
    · rw [mesh_le_iff]
      have hface_mesh : mesh (v ∘ i.succAbove) ≤ mesh v := by
        rw [mesh_le_iff]
        intro a b
        exact dist_le_mesh v (i.succAbove a) (i.succAbove b)
      have hratio : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      intro a b
      refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
      · simp only [Fin.cons_zero, dist_self]
        exact mul_nonneg (by positivity) (mesh_nonneg v)
      · intro b'
        simp only [Fin.cons_zero, Fin.cons_succ]
        obtain ⟨t, ht⟩ := hih.1 b'
        rw [ht]
        have hface := congr_arg (fun g : Simplex k (BarySimplex _) => g t) (simplexFace_affSimplex v i)
        have hpt : affSimplex (v ∘ i.succAbove) t = affSimplex v (_root_.stdSimplex.map i.succAbove t) :=
          hface.symm
        rw [hpt]
        exact dist_bary_affSimplex_le v (_root_.stdSimplex.map i.succAbove t)
      · intro a'
        rw [dist_comm]
        simp only [Fin.cons_zero, Fin.cons_succ]
        obtain ⟨t, ht⟩ := hih.1 a'
        rw [ht]
        have hface := congr_arg (fun g : Simplex k (BarySimplex _) => g t) (simplexFace_affSimplex v i)
        have hpt : affSimplex (v ∘ i.succAbove) t = affSimplex v (_root_.stdSimplex.map i.succAbove t) :=
          hface.symm
        rw [hpt]
        exact dist_bary_affSimplex_le v (_root_.stdSimplex.map i.succAbove t)
      · intro a' b'
        simp only [Fin.cons_succ]
        calc dist (u b') (u a')
            ≤ mesh u := dist_le_mesh u b' a'
          _ ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) * mesh (v ∘ i.succAbove) := hih.2
          _ ≤ ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) * mesh v :=
              mul_le_mul hratio hface_mesh (mesh_nonneg _) (by positivity)

/- Section 7: Iterated subdivision, Lebesgue number lemma, and open-cover splitting -/

private lemma affSd_iter_mesh (k m : ℕ) : ∀ (n : ℕ) (α : AffChain k m) (M : ℝ),
    (∀ v, α v ≠ 0 → mesh v ≤ M) →
    ∀ w, (affSd k)^[n] α w ≠ 0 → mesh w ≤ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ n * M
  | 0, α, M, hM, w, hw => by
    simpa using hM w hw
  | n + 1, α, M, hM, w, hw => by
    rw [Function.iterate_succ_apply'] at hw
    set β := (affSd k)^[n] α
    have hβ_sum : β = ∑ v ∈ β.support, Finsupp.single v (β v) := (Finsupp.sum_single β).symm
    rw [hβ_sum, map_sum] at hw
    have hex : ∃ v ∈ β.support, affSd k (Finsupp.single v (β v)) w ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hw
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun v hv => hall v hv
    obtain ⟨v, hv_mem, hv_ne⟩ := hex
    have hq : Finsupp.single v (β v) = (β v) • Finsupp.single v 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hq, map_smul, Finsupp.smul_apply] at hv_ne
    have hv_ne1 : affSd k (Finsupp.single v 1) w ≠ 0 := fun h0 => hv_ne (by simp [h0])
    have hw_le : mesh w ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) * mesh v :=
      (affSd_support_in_conv k v w hv_ne1).2
    have hv_le : mesh v ≤ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ n * M :=
      affSd_iter_mesh k m n α M hM v (Finsupp.mem_support_iff.mp hv_mem)
    calc mesh w
        ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) * mesh v := hw_le
      _ ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) * (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ n * M) :=
          mul_le_mul_of_nonneg_left hv_le (by positivity)
      _ = ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (n + 1) * M := by rw [pow_succ']; ring

private lemma sd_iter_single {k : ℕ} {E : Type*} [TopologicalSpace E] :
    ∀ (n : ℕ) (s : Simplex k E) (q : ℚ),
      (sd k)^[n] (Finsupp.single s q) =
        q • chainMap s (evalAff ((affSd k)^[n] (Finsupp.single (idVert k) 1)))
  | 0, s, q => by
    simp [evalAff_single, affSimplex_idVert, chainMap_single, ContinuousMap.comp_id,
      Finsupp.smul_single]
  | n + 1, s, q => by
    rw [Function.iterate_succ_apply', sd_iter_single n s q, map_smul,
        sd_chainMap, sd_evalAff, Function.iterate_succ_apply']

private lemma sd_iter_cycle {j : ℕ} {E : Type*} [TopologicalSpace E] :
    ∀ (n : ℕ) (c : Chain (j + 1) E), IsCycle c → IsCycle ((sd (j + 1))^[n] c)
  | 0, _, hc => hc
  | n + 1, c, hc => by
    rw [Function.iterate_succ_apply']
    change boundary j (sd (j + 1) ((sd (j + 1))^[n] c)) = 0
    rw [boundary_sd]
    have hprev : boundary j ((sd (j + 1))^[n] c) = 0 := sd_iter_cycle n c hc
    rw [hprev, map_zero]

private lemma chainIn_sd_iter {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} :
    ∀ (n : ℕ) {c : Chain k E}, ChainIn X c → ChainIn X ((sd k)^[n] c)
  | 0, _, hc => hc
  | n + 1, _, hc => by
    rw [Function.iterate_succ_apply']
    exact chainIn_sd (chainIn_sd_iter n hc)

private lemma sd_iter_homologous {j : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} :
    ∀ (n : ℕ) (c : Chain (j + 1) E), ChainIn X c → IsCycle c →
      ∃ u : Chain (j + 2) E, ChainIn X u ∧ boundary (j + 1) u = c - (sd (j + 1))^[n] c
  | 0, c, _, _ => ⟨0, chainIn_zero X, by simp⟩
  | n + 1, c, hcX, hcCyc => by
    obtain ⟨u₁, hu₁X, hu₁bd⟩ := sd_iter_homologous n c hcX hcCyc
    set cₙ := (sd (j + 1))^[n] c
    have hcₙX : ChainIn X cₙ := chainIn_sd_iter n hcX
    have hcₙCyc : boundary j cₙ = 0 := sd_iter_cycle n c hcCyc
    have hstep := boundary_homH_succ cₙ
    rw [hcₙCyc, map_zero, add_zero] at hstep
    refine ⟨u₁ - homH (j + 1) cₙ,
      by rw [sub_eq_add_neg]; exact chainIn_add hu₁X (chainIn_neg (chainIn_homH hcₙX)), ?_⟩
    rw [map_sub, hu₁bd, hstep, Function.iterate_succ_apply']
    abel

private lemma subdivide_cycle_open_cover (E : Type) [TopologicalSpace E] (j : ℕ)
    (A : Type) [Fintype A] (X : Set E) (U : A → Set E)
    (hUopen : ∀ i, IsOpen (U i)) (hUcov : ∀ x ∈ X, ∃ i, x ∈ U i)
    (c : Chain (j + 1) E) (hcX : ChainIn X c) (hcCyc : IsCycle c) :
    ∃ w : A → Chain (j + 1) E, (∀ i, ChainIn (X ∩ U i) (w i)) ∧
      IsCycle (∑ i, w i) ∧ ∃ u, ChainIn X u ∧ boundary (j + 1) u = c - ∑ i, w i := by
  -- Compactness of BarySimplex (j + 1)
  have hcomp : IsCompact (Set.univ : Set (BarySimplex (j + 1))) := by
    have : CompactSpace (BarySimplex (j + 1)) :=
      isCompact_iff_compactSpace.mp (isCompact_stdSimplex (𝕜 := ℝ) (ι := Fin (j + 2)))
    exact isCompact_univ
  -- For each simplex s ∈ c.support, get a Lebesgue number δ_s > 0
  have hleb : ∀ s ∈ c.support, ∃ δ > 0,
      ∀ x : BarySimplex (j + 1), ∃ i : A, Metric.ball x δ ⊆ s ⁻¹' U i := by
    intro s hs
    have hsX : ∀ t, s t ∈ X := hcX s (Finsupp.mem_support_iff.mp hs)
    have hopen : ∀ i : A, IsOpen (s ⁻¹' U i) := fun i => (hUopen i).preimage s.continuous
    have hcov : (Set.univ : Set (BarySimplex (j + 1))) ⊆ ⋃ i : A, s ⁻¹' U i := by
      intro x _
      obtain ⟨i, hi⟩ := hUcov (s x) (hsX x)
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric hcomp hopen hcov
    exact ⟨δ, hδ_pos, fun x => hδ x (Set.mem_univ x)⟩
  -- Pick a common δ > 0 across all s ∈ c.support
  choose δFun hδFun_pos hδFun using fun s : ↥c.support => hleb s.val s.property
  let δ : ℝ :=
    if hne : c.support.Nonempty then
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne.coe_sort) δFun
    else 1
  have hδ_pos : 0 < δ := by
    by_cases hne : c.support.Nonempty
    · have hδ_eq : δ = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne.coe_sort) δFun :=
        dif_pos hne
      rw [hδ_eq]
      obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_inf'
        (Finset.univ_nonempty_iff.mpr hne.coe_sort) δFun
      rw [hs]
      exact hδFun_pos s
    · rw [show δ = 1 from dif_neg hne]
      exact one_pos
  have hδ_le : ∀ (s : Simplex (j + 1) E) (hs : s ∈ c.support), δ ≤ δFun ⟨s, hs⟩ := by
    intro s hs
    have hne : c.support.Nonempty := ⟨s, hs⟩
    dsimp [δ]
    rw [dif_pos hne]
    exact Finset.inf'_le δFun (Finset.mem_univ ⟨s, hs⟩)
  -- Choose N so that ((j + 1) / (j + 2)) ^ N * mesh (idVert (j + 1)) < δ
  let r : ℝ := ((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := by
    dsimp [r]
    rw [div_lt_one (by positivity)]
    push_cast
    linarith
  let M₀ : ℝ := mesh (idVert (j + 1)) + 1
  have hM₀_pos : 0 < M₀ := by
    have := mesh_nonneg (idVert (j + 1))
    linarith
  have htend : Filter.Tendsto (fun n : ℕ => r ^ n * M₀) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one).mul_const M₀
  have hev : ∀ᶠ n : ℕ in Filter.atTop, r ^ n * M₀ < δ :=
    htend.eventually (gt_mem_nhds hδ_pos)
  obtain ⟨N, hN⟩ := hev.exists
  set c' := (sd (j + 1))^[N] c
  -- Every simplex σ in c'.support lies in X ∩ U i for some i : A
  have hsmall : ∀ σ ∈ c'.support, ∃ i : A, ∀ t, σ t ∈ X ∩ U i := by
    intro σ hσ
    have hσ_ne : c' σ ≠ 0 := Finsupp.mem_support_iff.mp hσ
    have hsum_c : c = ∑ s ∈ c.support, Finsupp.single s (c s) := (Finsupp.sum_single c).symm
    have hsd_sum : c' = ∑ s ∈ c.support, (sd (j + 1))^[N] (Finsupp.single s (c s)) := by
      have hlin : ∀ m (a b : Chain (j + 1) E),
          (sd (j + 1))^[m] (a + b) = (sd (j + 1))^[m] a + (sd (j + 1))^[m] b := by
        intro m
        induction m with
        | zero => intro _ _; rfl
        | succ m ih =>
          intro a b
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              Function.iterate_succ_apply', ih, map_add]
      have hlin0 : ∀ m, (sd (j + 1))^[m] (0 : Chain (j + 1) E) = 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
      have hlin_fin : ∀ (S : Finset (Simplex (j + 1) E)) (f : Simplex (j + 1) E → Chain (j + 1) E),
          (sd (j + 1))^[N] (∑ s ∈ S, f s) = ∑ s ∈ S, (sd (j + 1))^[N] (f s) := by
        intro S f
        induction S using Finset.induction_on with
        | empty => simp [hlin0 N]
        | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin, ih]
      change (sd (j + 1))^[N] c = _
      conv_lhs => rw [hsum_c]
      exact hlin_fin c.support _
    rw [hsd_sum] at hσ_ne
    have hex_s : ∃ s ∈ c.support, (sd (j + 1))^[N] (Finsupp.single s (c s)) σ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hσ_ne
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun s hs => hall s hs
    obtain ⟨s, hs_mem, hs_ne⟩ := hex_s
    rw [sd_iter_single, Finsupp.smul_apply] at hs_ne
    have hs_ne' : chainMap s (evalAff ((affSd (j + 1))^[N] (Finsupp.single (idVert (j + 1)) 1))) σ ≠ 0 :=
      fun h0 => hs_ne (by simp [h0])
    set β := (affSd (j + 1))^[N] (Finsupp.single (idVert (j + 1)) 1)
    have hβ_sum : β = ∑ v ∈ β.support, Finsupp.single v (β v) := (Finsupp.sum_single β).symm
    rw [hβ_sum, map_sum, map_sum] at hs_ne'
    have hex_v : ∃ v ∈ β.support, chainMap s (evalAff (Finsupp.single v (β v))) σ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hs_ne'
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun v hv => hall v hv
    obtain ⟨v, hv_mem, hv_ne⟩ := hex_v
    rw [evalAff_single, chainMap_single] at hv_ne
    have hσ_eq : σ = s.comp (affSimplex v) := by
      by_contra hne
      exact hv_ne (Finsupp.single_eq_of_ne hne)
    have hv_mesh : mesh v ≤ r ^ N * mesh (idVert (j + 1)) := by
      have := affSd_iter_mesh (j + 1) (j + 1) N (Finsupp.single (idVert (j + 1)) 1)
        (mesh (idVert (j + 1))) (by
          intro u hu
          have hu_eq : u = idVert (j + 1) := by
            by_contra hne
            exact hu (Finsupp.single_eq_of_ne hne)
          subst hu_eq
          exact le_rfl) v (Finsupp.mem_support_iff.mp hv_mem)
      exact this
    have hv_lt : mesh v < δFun ⟨s, hs_mem⟩ := by
      have h1 : r ^ N * mesh (idVert (j + 1)) ≤ r ^ N * M₀ := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr_nonneg N)
        dsimp [M₀]; linarith
      exact lt_of_le_of_lt hv_mesh (lt_of_le_of_lt h1 (lt_of_lt_of_le hN (hδ_le s hs_mem)))
    let x₀ : BarySimplex (j + 1) := affSimplex v (_root_.stdSimplex.vertex 0)
    obtain ⟨i, hi⟩ := hδFun ⟨s, hs_mem⟩ x₀
    refine ⟨i, fun t => ⟨?_, ?_⟩⟩
    · rw [hσ_eq]
      exact hcX s (Finsupp.mem_support_iff.mp hs_mem) (affSimplex v t)
    · rw [hσ_eq]
      apply hi
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt (dist_affSimplex_le_mesh v t (_root_.stdSimplex.vertex 0)) hv_lt
  -- Clean partition using dependent filter without needing Nonempty A
  let w : A → Chain (j + 1) E := fun i =>
    ∑ σ ∈ c'.support,
      if h : σ ∈ c'.support then
        if Classical.choose (hsmall σ h) = i then Finsupp.single σ (c' σ) else 0
      else 0
  have hw_in : ∀ i : A, ChainIn (X ∩ U i) (w i) := by
    intro i
    refine chainIn_sum c'.support _ fun σ hσ => ?_
    rw [dif_pos hσ]
    split_ifs with heq
    · intro τ hτ t
      have hτ_eq : τ = σ := by
        by_contra hne
        exact hτ (Finsupp.single_eq_of_ne hne)
      subst hτ_eq
      rw [← heq]
      exact Classical.choose_spec (hsmall τ hσ) t
    · exact chainIn_zero (X ∩ U i)
  have hw_sum : ∑ i : A, w i = c' := by
    dsimp [w]
    rw [Finset.sum_comm]
    calc (∑ σ ∈ c'.support, ∑ i : A,
            if h : σ ∈ c'.support then
              if Classical.choose (hsmall σ h) = i then Finsupp.single σ (c' σ) else 0
            else 0)
        = ∑ σ ∈ c'.support, Finsupp.single σ (c' σ) := by
          refine Finset.sum_congr rfl fun σ hσ => ?_
          simp only [dif_pos hσ, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = c' := Finsupp.sum_single c'
  obtain ⟨u, huX, hubd⟩ := sd_iter_homologous N c hcX hcCyc
  refine ⟨w, hw_in, ?_, u, huX, ?_⟩
  · rw [hw_sum]
    exact sd_iter_cycle N c hcCyc
  · rw [hw_sum]
    exact hubd

end HodgeBarycentricSub2

namespace OMA.HodgeCountablePart2

open Module OMA.S_wp_hodge_conjecture Set
open scoped BigOperators Classical

/- Section A: Chain, Cycle, Boundary submodules and Rational Singular Homology -/

private lemma chainIn_zero {k : ℕ} {E : Type*} [TopologicalSpace E] (S : Set E) :
    ChainIn (k := k) S 0 := by
  intro s hs
  exact absurd rfl hs

private lemma chainIn_add {k : ℕ} {E : Type*} [TopologicalSpace E] {S : Set E}
    {a b : Chain k E} (ha : ChainIn S a) (hb : ChainIn S b) :
    ChainIn S (a + b) := by
  intro s hs t
  by_cases hsa : a s = 0
  · apply hb s
    intro hsb
    exact hs (by simp [hsa, hsb])
  · exact ha s hsa t

private lemma chainIn_smul {k : ℕ} {E : Type*} [TopologicalSpace E] {S : Set E}
    (q : ℚ) {a : Chain k E} (ha : ChainIn S a) :
    ChainIn S (q • a) := by
  intro s hs t
  apply ha s
  intro hsa
  exact hs (by simp [hsa])

private lemma chainIn_neg {k : ℕ} {E : Type*} [TopologicalSpace E] {S : Set E}
    {a : Chain k E} (ha : ChainIn S a) :
    ChainIn S (-a) := by
  simpa using chainIn_smul (-1 : ℚ) ha

private lemma chainIn_sub {k : ℕ} {E : Type*} [TopologicalSpace E] {S : Set E}
    {a b : Chain k E} (ha : ChainIn S a) (hb : ChainIn S b) :
    ChainIn S (a - b) := by
  rw [sub_eq_add_neg]
  exact chainIn_add ha (chainIn_neg hb)

private lemma chainIn_mono {k : ℕ} {E : Type*} [TopologicalSpace E] {S T : Set E}
    (hST : S ⊆ T) {a : Chain k E} (ha : ChainIn S a) : ChainIn T a :=
  fun s hs t => hST (ha s hs t)

private lemma chainIn_single {k : ℕ} {E : Type*} [TopologicalSpace E] {S : Set E}
    (s : Simplex k E) (q : ℚ) (hs : ∀ t, s t ∈ S) :
    ChainIn S (Finsupp.single s q) := by
  intro σ hσ t
  have heq : σ = s := by
    by_contra hne
    exact hσ (Finsupp.single_eq_of_ne hne)
  subst heq
  exact hs t

private lemma chainIn_sum {ι : Type*} {k : ℕ} {E : Type*} [TopologicalSpace E] {S : Set E}
    (I : Finset ι) (f : ι → Chain k E) (hf : ∀ i ∈ I, ChainIn S (f i)) :
    ChainIn S (∑ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty => simpa using chainIn_zero S
  | insert a I ha ih =>
    rw [Finset.sum_insert ha]
    exact chainIn_add (hf a (Finset.mem_insert_self a I))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma chainIn_boundary {k : ℕ} {E : Type*} [TopologicalSpace E] {S : Set E}
    {c : Chain (k + 1) E} (hc : ChainIn S c) :
    ChainIn S (boundary k c) := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hsingle : boundary k (Finsupp.single s (c s)) =
      c s • ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
    simp [boundary]
  rw [hsingle]
  refine chainIn_smul (c s) (chainIn_sum Finset.univ _ fun i _ => ?_)
  exact chainIn_single (simplexFace s i) _ fun t =>
    hc s (Finsupp.mem_support_iff.mp hs) _

private noncomputable def chainSub {E : Type*} [TopologicalSpace E] (S : Set E) (k : ℕ) :
    Submodule ℚ (Chain k E) where
  carrier := {c | ChainIn S c}
  add_mem' := chainIn_add
  zero_mem' := chainIn_zero S
  smul_mem' := chainIn_smul

private lemma isCycle_zero {E : Type*} [TopologicalSpace E] (k : ℕ) :
    IsCycle (0 : Chain k E) := by
  cases k with
  | zero => trivial
  | succ j => exact map_zero (boundary j)

private lemma isCycle_add {E : Type*} [TopologicalSpace E] {k : ℕ} {a b : Chain k E}
    (ha : IsCycle a) (hb : IsCycle b) : IsCycle (a + b) := by
  cases k with
  | zero => trivial
  | succ j =>
    change boundary j (a + b) = 0
    rw [map_add, ha, hb, add_zero]

private lemma isCycle_smul {E : Type*} [TopologicalSpace E] {k : ℕ} (q : ℚ) {a : Chain k E}
    (ha : IsCycle a) : IsCycle (q • a) := by
  cases k with
  | zero => trivial
  | succ j =>
    change boundary j (q • a) = 0
    rw [map_smul, ha, smul_zero]

private noncomputable def cycleSub {E : Type*} [TopologicalSpace E] (S : Set E) (k : ℕ) :
    Submodule ℚ (Chain k E) where
  carrier := {c | ChainIn S c ∧ IsCycle c}
  add_mem' ha hb := ⟨chainIn_add ha.1 hb.1, isCycle_add ha.2 hb.2⟩
  zero_mem' := ⟨chainIn_zero S, isCycle_zero k⟩
  smul_mem' q _ ha := ⟨chainIn_smul q ha.1, isCycle_smul q ha.2⟩

private noncomputable def bdSub {E : Type*} [TopologicalSpace E] (S : Set E) (k : ℕ) :
    Submodule ℚ (Chain k E) :=
  Submodule.map (boundary k) (chainSub S (k + 1))

private noncomputable def bdInCycle {E : Type*} [TopologicalSpace E] (S : Set E) (k : ℕ) :
    Submodule ℚ (cycleSub S k) :=
  (bdSub S k).comap (cycleSub S k).subtype

private abbrev Homology {E : Type*} [TopologicalSpace E] (S : Set E) (k : ℕ) : Type _ :=
  cycleSub S k ⧸ bdInCycle S k

private noncomputable def pushChain {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E, F)) (k : ℕ) : Chain k E →ₗ[ℚ] Chain k F :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E => Finsupp.single (f.comp s) (1 : ℚ))

private lemma pushChain_single {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E, F)) (k : ℕ) (s : Simplex k E) (q : ℚ) :
    pushChain f k (Finsupp.single s q) = Finsupp.single (f.comp s) q := by
  simp [pushChain]

private lemma pushChain_chainIn {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E, F)) {S : Set E} {T : Set F} (hf : MapsTo f S T) {k : ℕ}
    {c : Chain k E} (hc : ChainIn S c) : ChainIn T (pushChain f k c) := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine chainIn_sum c.support _ fun s hs => ?_
  rw [pushChain_single]
  exact chainIn_single (f.comp s) _ fun t => hf (hc s (Finsupp.mem_support_iff.mp hs) t)

private lemma pushChain_boundary {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E, F)) (k : ℕ) (c : Chain (k + 1) E) :
    boundary k (pushChain f (k + 1) c) = pushChain f k (boundary k c) := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [pushChain_single]
  have h1 : boundary k (Finsupp.single (f.comp s) (c s)) =
      c s • ∑ i : Fin (k + 2), Finsupp.single (simplexFace (f.comp s) i) ((-1 : ℚ) ^ i.val) := by
    simp [boundary]
  have h2 : boundary k (Finsupp.single s (c s)) =
      c s • ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
    simp [boundary]
  rw [h1, h2, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pushChain_single]
  rfl

private lemma pushChain_isCycle {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E, F)) {k : ℕ} {c : Chain k E} (hc : IsCycle c) :
    IsCycle (pushChain f k c) := by
  cases k with
  | zero => trivial
  | succ j =>
    change boundary j (pushChain f (j + 1) c) = 0
    rw [pushChain_boundary, hc, map_zero]

private lemma pushChain_eq_self {E : Type*} [TopologicalSpace E] (f : C(E, E))
    {S : Set E} (hfix : ∀ x ∈ S, f x = x) {k : ℕ} {c : Chain k E} (hc : ChainIn S c) :
    pushChain f k c = c := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [pushChain_single]
  congr 1
  ext t
  exact hfix (s t) (hc s (Finsupp.mem_support_iff.mp hs) t)

private noncomputable def pushHomology {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E, F)) {S : Set E} {T : Set F} (hf : MapsTo f S T) (k : ℕ) :
    Homology S k →ₗ[ℚ] Homology T k :=
  let fCyc : cycleSub S k →ₗ[ℚ] cycleSub T k :=
    { toFun := fun c => ⟨pushChain f k c.val, pushChain_chainIn f hf c.property.1,
        pushChain_isCycle f c.property.2⟩
      map_add' := fun a b => Subtype.ext (map_add (pushChain f k) a.val b.val)
      map_smul' := fun q a => Subtype.ext (map_smul (pushChain f k) q a.val) }
  Submodule.liftQ (bdInCycle S k) ((Submodule.mkQ (bdInCycle T k)).comp fCyc)
    (by
      intro c hc
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      obtain ⟨b, hbS, hbc⟩ := hc
      change boundary k b = c.val at hbc
      refine ⟨pushChain f (k + 1) b, pushChain_chainIn f hf hbS, ?_⟩
      change boundary k (pushChain f (k + 1) b) = pushChain f k c.val
      rw [pushChain_boundary, hbc])

private lemma finite_homology_of_retract {E : Type*} [TopologicalSpace E]
    {X U : Set E} (hXU : X ⊆ U) (r : C(E, E))
    (hr_maps : MapsTo r U X) (hr_fix : ∀ x ∈ X, r x = x)
    (k : ℕ) [Module.Finite ℚ (Homology U k)] :
    Module.Finite ℚ (Homology X k) := by
  refine Module.Finite.of_surjective (pushHomology r hr_maps k) ?_
  intro q
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (bdInCycle X k) q
  rcases c with ⟨c, hcX, hcCyc⟩
  let cU : cycleSub U k := ⟨c, chainIn_mono hXU hcX, hcCyc⟩
  refine ⟨Submodule.Quotient.mk cU, ?_⟩
  let cX : cycleSub X k := ⟨pushChain r k c, pushChain_chainIn r hr_maps cU.property.1,
    pushChain_isCycle r hcCyc⟩
  change Submodule.Quotient.mk cX = Submodule.Quotient.mk (⟨c, hcX, hcCyc⟩ : cycleSub X k)
  congr 1
  exact Subtype.ext (pushChain_eq_self r hr_fix hcX)

/- Section B: Convex sets have finite-dimensional rational singular homology -/

private lemma module_finite_of_subsingleton {M : Type*} [AddCommGroup M] [Module ℚ M]
    [Subsingleton M] : Module.Finite ℚ M :=
  Module.Finite.of_surjective (0 : ℚ →ₗ[ℚ] M) (fun _ => ⟨0, Subsingleton.elim _ _⟩)

private lemma finite_homology_empty {E : Type*} [TopologicalSpace E] (k : ℕ) :
    Module.Finite ℚ (Homology (∅ : Set E) k) := by
  have hsub : Subsingleton (cycleSub (∅ : Set E) k) := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    ext s
    have h0 : ∀ c : cycleSub (∅ : Set E) k, c.val s = 0 := by
      intro c
      by_contra hne
      exact c.property.1 s hne (_root_.stdSimplex.vertex 0)
    rw [h0 a, h0 b]
  have _ : Subsingleton (Homology (∅ : Set E) k) :=
    (Submodule.Quotient.mk_surjective (p := bdInCycle (∅ : Set E) k)).subsingleton
  exact module_finite_of_subsingleton

private lemma stdSimplex_map_apply_succAbove {k : ℕ} (i : Fin (k + 2)) (u : BarySimplex k)
    (j : Fin (k + 2)) :
    (_root_.stdSimplex.map i.succAbove u).val j =
      if h1 : j.val < i.val then u.val ⟨j.val, by omega⟩
      else if _ : j.val = i.val then 0
      else u.val ⟨j.val - 1, by omega⟩ := by
  have hu : (⇑u : Fin (k + 1) → ℝ) = ∑ a : Fin (k + 1), u.val a • Pi.single a (1 : ℝ) := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rfl
  have hmap : (⇑(_root_.stdSimplex.map i.succAbove u) : Fin (k + 2) → ℝ) =
      ∑ a : Fin (k + 1), u.val a • Pi.single (i.succAbove a) (1 : ℝ) := by
    conv_lhs => rw [_root_.stdSimplex.map_coe, hu, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul]
    have hvt : FunOnFinite.linearMap ℝ ℝ i.succAbove (Pi.single a (1 : ℝ)) =
        Pi.single (i.succAbove a) (1 : ℝ) :=
      congr_arg DFunLike.coe (_root_.stdSimplex.map_vertex (S := ℝ) i.succAbove a)
    rw [hvt]
  have hval : (_root_.stdSimplex.map i.succAbove u).val j =
      ∑ a : Fin (k + 1), if j = i.succAbove a then u.val a else 0 := by
    have h1 : (_root_.stdSimplex.map i.succAbove u).val j =
        (∑ a : Fin (k + 1), u.val a • Pi.single (i.succAbove a) (1 : ℝ)) j :=
      congr_fun hmap j
    rw [h1]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero]
  rw [hval]
  by_cases h1 : j.val < i.val
  · rw [dif_pos h1]
    let x₀ : Fin (k + 1) := ⟨j.val, by omega⟩
    have hx₀ : j = i.succAbove x₀ := by
      ext
      simp [Fin.succAbove, Fin.lt_def, x₀, h1]
    rw [Finset.sum_eq_single x₀]
    · rw [if_pos hx₀]
    · intro x _ hne
      rw [if_neg]
      intro hEq
      exact hne (i.succAbove_right_injective (hEq.symm.trans hx₀))
    · intro hnot
      exact absurd (Finset.mem_univ x₀) hnot
  · rw [dif_neg h1]
    by_cases h2 : j.val = i.val
    · rw [dif_pos h2]
      have hji : j = i := Fin.ext h2
      subst hji
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg (Ne.symm (Fin.succAbove_ne _ x))]
    · rw [dif_neg h2]
      let x₀ : Fin (k + 1) := ⟨j.val - 1, by omega⟩
      have hx₀ : j = i.succAbove x₀ := by
        ext
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, x₀]
        rw [if_neg (by omega)]
        simp only [Fin.val_succ]
        omega
      rw [Finset.sum_eq_single x₀]
      · rw [if_pos hx₀]
      · intro x _ hne
        rw [if_neg]
        intro hEq
        exact hne (i.succAbove_right_injective (hEq.symm.trans hx₀))
      · intro hnot
        exact absurd (Finset.mem_univ x₀) hnot

private noncomputable def segSimplex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p₀ : E) (s : Simplex 0 E) : Simplex 1 E :=
  ⟨fun t => t.val 0 • s (_root_.stdSimplex.vertex 0) + t.val 1 • p₀, by
    have h0 : Continuous (fun t : BarySimplex 1 => t.val 0) :=
      (continuous_apply 0).comp continuous_subtype_val
    have h1 : Continuous (fun t : BarySimplex 1 => t.val 1) :=
      (continuous_apply 1).comp continuous_subtype_val
    exact (h0.smul continuous_const).add (h1.smul continuous_const)⟩

private lemma segSimplex_face0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p₀ : E) (s : Simplex 0 E) :
    simplexFace (segSimplex p₀ s) 0 = ContinuousMap.const (BarySimplex 0) p₀ := by
  ext t
  change (_root_.stdSimplex.map (0 : Fin 2).succAbove t).val 0 • s (_root_.stdSimplex.vertex 0) +
      (_root_.stdSimplex.map (0 : Fin 2).succAbove t).val 1 • p₀ = p₀
  have ht0 : t.val 0 = 1 := by
    have h := t.property.2
    simpa [Fin.sum_univ_one] using h
  have hmap0 : (_root_.stdSimplex.map (0 : Fin 2).succAbove t).val 0 = 0 := by
    rw [stdSimplex_map_apply_succAbove]
    simp
  have hmap1 : (_root_.stdSimplex.map (0 : Fin 2).succAbove t).val 1 = 1 := by
    rw [stdSimplex_map_apply_succAbove]
    simpa using ht0
  rw [hmap0, hmap1, zero_smul, one_smul, zero_add]

private lemma segSimplex_face1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p₀ : E) (s : Simplex 0 E) :
    simplexFace (segSimplex p₀ s) 1 = s := by
  ext t
  change (_root_.stdSimplex.map (1 : Fin 2).succAbove t).val 0 • s (_root_.stdSimplex.vertex 0) +
      (_root_.stdSimplex.map (1 : Fin 2).succAbove t).val 1 • p₀ = s t
  have ht0 : t.val 0 = 1 := by
    have h := t.property.2
    simpa [Fin.sum_univ_one] using h
  have hmap0 : (_root_.stdSimplex.map (1 : Fin 2).succAbove t).val 0 = 1 := by
    rw [stdSimplex_map_apply_succAbove]
    simpa using ht0
  have hmap1 : (_root_.stdSimplex.map (1 : Fin 2).succAbove t).val 1 = 0 := by
    rw [stdSimplex_map_apply_succAbove]
    simp
  have ht_eq : t = _root_.stdSimplex.vertex 0 := by
    ext i
    fin_cases i
    change t.val 0 = (_root_.stdSimplex.vertex 0).val 0
    rw [ht0]
    simp
  rw [hmap0, hmap1, one_smul, zero_smul, add_zero, ht_eq]

private lemma finite_homology_convex_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set E} (hB : Convex ℝ B) {p₀ : E} (hp₀ : p₀ ∈ B) :
    Module.Finite ℚ (Homology B 0) := by
  let c₀ : cycleSub B 0 :=
    ⟨Finsupp.single (ContinuousMap.const (BarySimplex 0) p₀) 1,
      chainIn_single _ _ (fun _ => hp₀), trivial⟩
  let f : ℚ →ₗ[ℚ] Homology B 0 :=
    LinearMap.toSpanSingleton ℚ (Homology B 0) (Submodule.Quotient.mk c₀)
  refine Module.Finite.of_surjective f ?_
  intro q
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (bdInCycle B 0) q
  rcases c with ⟨c, hcB, _⟩
  refine ⟨∑ s ∈ c.support, c s, ?_⟩
  change (∑ s ∈ c.support, c s) • Submodule.Quotient.mk (p := bdInCycle B 0) c₀ =
    Submodule.Quotient.mk (p := bdInCycle B 0) (⟨c, hcB, trivial⟩ : cycleSub B 0)
  rw [← Submodule.Quotient.mk_smul (p := bdInCycle B 0), Submodule.Quotient.eq]
  let b : Chain 1 E := ∑ s ∈ c.support, Finsupp.single (segSimplex p₀ s) (c s)
  refine ⟨b, ?_, ?_⟩
  · refine chainIn_sum c.support _ fun s hs => ?_
    refine chainIn_single _ _ fun t => ?_
    have hsum : t.val 0 + t.val 1 = 1 := by
      have h := t.property.2
      simpa [Fin.sum_univ_two] using h
    exact hB (hcB s (Finsupp.mem_support_iff.mp hs) (_root_.stdSimplex.vertex 0)) hp₀
      (t.property.1 0) (t.property.1 1) hsum
  · change boundary 0 b = (∑ s ∈ c.support, c s) • c₀.val - c
    have hb : boundary 0 b =
        ∑ s ∈ c.support, c s • (Finsupp.single (ContinuousMap.const (BarySimplex 0) p₀) 1 -
          Finsupp.single s 1) := by
      dsimp [b]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hsing : boundary 0 (Finsupp.single (segSimplex p₀ s) (c s)) =
          c s • ∑ i : Fin 2, Finsupp.single (simplexFace (segSimplex p₀ s) i) ((-1 : ℚ) ^ i.val) := by
        simp [boundary]
      rw [hsing, Fin.sum_univ_two, segSimplex_face0, segSimplex_face1]
      simp [sub_eq_add_neg]
    rw [hb]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    congr 1
    conv_rhs => rw [← Finsupp.sum_single c, Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Finsupp.smul_single]

private lemma bary_coord_le_one {k : ℕ} (t : BarySimplex k) (i : Fin (k + 1)) :
    t.val i ≤ 1 := by
  have hle := Finset.single_le_sum (f := fun j => t.val j)
    (fun j _ => t.property.1 j) (Finset.mem_univ i)
  linarith [t.property.2]

private lemma bary_sum_succ {k : ℕ} (t : BarySimplex (k + 1)) :
    ∑ i : Fin (k + 1), t.val i.succ = 1 - t.val 0 := by
  have h := t.property.2
  rw [Fin.sum_univ_succ] at h
  linarith

private noncomputable def projFace {k : ℕ} (t : BarySimplex (k + 1)) : BarySimplex k :=
  if h : t.val 0 = 1 then _root_.stdSimplex.vertex 0
  else
    ⟨fun i => t.val i.succ / (1 - t.val 0), by
      have hpos : 0 < 1 - t.val 0 := sub_pos.mpr (lt_of_le_of_ne (bary_coord_le_one t 0) h)
      refine ⟨fun i => div_nonneg (t.property.1 i.succ) hpos.le, ?_⟩
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, bary_sum_succ, mul_inv_cancel₀ hpos.ne']⟩

private noncomputable def coneFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (p₀ : E) (s : Simplex k E) (t : BarySimplex (k + 1)) : E :=
  if t.val 0 = 1 then p₀ else t.val 0 • p₀ + (1 - t.val 0) • s (projFace t)

private lemma continuous_coneFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (p₀ : E) (s : Simplex k E) :
    Continuous (coneFun p₀ s) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t.val 0 = 1
  · have hcomp : IsCompact (Set.univ : Set (BarySimplex k)) :=
      isCompact_iff_isCompact_univ.mp (isCompact_stdSimplex ℝ (Fin (k + 1)))
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
      (s.continuous.sub (continuous_const (y := p₀))).continuousOn
    have hM0 : 0 ≤ max M 0 := le_max_right M 0
    have hbound : ∀ u : BarySimplex (k + 1), ‖coneFun p₀ s u - p₀‖ ≤ (1 - u.val 0) * max M 0 := by
      intro u
      by_cases hu : u.val 0 = 1
      · simp [coneFun, hu]
      · have hpos : 0 < 1 - u.val 0 := sub_pos.mpr (lt_of_le_of_ne (bary_coord_le_one u 0) hu)
        have hdiff : coneFun p₀ s u - p₀ = (1 - u.val 0) • (s (projFace u) - p₀) := by
          simp only [coneFun, if_neg hu]
          rw [smul_sub, sub_smul, one_smul, sub_smul, one_smul]
          abel
        rw [hdiff, norm_smul, Real.norm_of_nonneg hpos.le]
        exact mul_le_mul_of_nonneg_left
          (le_trans (hM (projFace u) trivial) (le_max_left M 0)) hpos.le
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hcont0 : ContinuousAt (fun u : BarySimplex (k + 1) => (1 - u.val 0) * (max M 0 + 1)) t := by
      have hc : Continuous (fun u : BarySimplex (k + 1) => (1 - u.val 0) * (max M 0 + 1)) :=
        (continuous_const.sub ((continuous_apply 0).comp continuous_subtype_val)).mul continuous_const
      exact hc.continuousAt
    rw [Metric.continuousAt_iff] at hcont0
    obtain ⟨δ, hδ, hclose⟩ := hcont0 ε hε
    refine ⟨δ, hδ, fun u hu => ?_⟩
    have hval0 : coneFun p₀ s t = p₀ := by simp [coneFun, ht]
    rw [dist_eq_norm, hval0]
    have hlt := hclose hu
    rw [ht, sub_self, zero_mul, Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (bary_coord_le_one u 0)) (by linarith))] at hlt
    have hle1 : (1 - u.val 0) * max M 0 ≤ (1 - u.val 0) * (max M 0 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr (bary_coord_le_one u 0))
    exact lt_of_le_of_lt (le_trans (hbound u) hle1) hlt
  · let U : Set (BarySimplex (k + 1)) := {u | u.val 0 ≠ 1}
    have hUopen : IsOpen U := isOpen_ne.preimage ((continuous_apply 0).comp continuous_subtype_val)
    have hUmem : U ∈ nhds t := hUopen.mem_nhds ht
    have hproj_cont : ContinuousOn projFace U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hcoord : ∀ i : Fin (k + 1),
          Continuous (fun u : U => (U.domRestrict projFace u).val i) := by
        intro i
        have hfun : (fun u : U => (U.domRestrict projFace u).val i) =
            (fun u : U => u.val.val i.succ / (1 - u.val.val 0)) := by
          funext u
          change (projFace u.val).val i = _
          simp only [projFace, dif_neg u.property]
        rw [hfun]
        have hnum : Continuous (fun u : U => u.val.val i.succ) :=
          (continuous_apply i.succ).comp (continuous_subtype_val.comp continuous_subtype_val)
        have hden : Continuous (fun u : U => 1 - u.val.val 0) :=
          continuous_const.sub ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val))
        exact hnum.div hden fun u => sub_ne_zero.mpr (Ne.symm u.property)
      exact (continuous_pi hcoord).subtype_mk _
    have hcontU : ContinuousOn (fun u => u.val 0 • p₀ + (1 - u.val 0) • s (projFace u)) U := by
      have h0 : ContinuousOn (fun u : BarySimplex (k + 1) => u.val 0) U :=
        ((continuous_apply 0).comp continuous_subtype_val).continuousOn
      exact (h0.smul continuousOn_const).add
        ((continuousOn_const.sub h0).smul (s.continuous.comp_continuousOn hproj_cont))
    have heq : coneFun p₀ s =ᶠ[nhds t] (fun u => u.val 0 • p₀ + (1 - u.val 0) • s (projFace u)) := by
      filter_upwards [hUmem] with u hu
      simp only [coneFun, if_neg hu]
    exact (hcontU.continuousAt hUmem).congr heq.symm

private noncomputable def coneSimplex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (p₀ : E) (s : Simplex k E) : Simplex (k + 1) E :=
  ⟨coneFun p₀ s, continuous_coneFun p₀ s⟩

private lemma coneSimplex_face0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (p₀ : E) (s : Simplex k E) :
    simplexFace (coneSimplex p₀ s) 0 = s := by
  ext u
  change coneFun p₀ s (_root_.stdSimplex.map (0 : Fin (k + 2)).succAbove u) = s u
  have h0 : (_root_.stdSimplex.map (0 : Fin (k + 2)).succAbove u).val 0 = 0 := by
    rw [stdSimplex_map_apply_succAbove]
    simp
  have hne : (_root_.stdSimplex.map (0 : Fin (k + 2)).succAbove u).val 0 ≠ 1 := by
    rw [h0]; norm_num
  have hproj : projFace (_root_.stdSimplex.map (0 : Fin (k + 2)).succAbove u) = u := by
    ext i
    simp only [projFace, dif_neg hne]
    change (_root_.stdSimplex.map (0 : Fin (k + 2)).succAbove u).val i.succ /
      (1 - (_root_.stdSimplex.map (0 : Fin (k + 2)).succAbove u).val 0) = u.val i
    rw [h0, sub_zero, div_one, stdSimplex_map_apply_succAbove]
    have hlt : ¬ (i.succ.val < (0 : Fin (k + 2)).val) := by simp
    have hne0 : i.succ.val ≠ (0 : Fin (k + 2)).val := by simp
    rw [dif_neg hlt, dif_neg hne0]
    congr 1
  simp only [coneFun, if_neg hne]
  rw [h0, zero_smul, sub_zero, one_smul, zero_add, hproj]

private lemma coneSimplex_face_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (p₀ : E) (s : Simplex (m + 1) E) (r : Fin (m + 2)) :
    simplexFace (coneSimplex p₀ s) r.succ = coneSimplex p₀ (simplexFace s r) := by
  ext u
  change coneFun p₀ s (_root_.stdSimplex.map r.succ.succAbove u) =
    coneFun p₀ (simplexFace s r) u
  have h0 : (_root_.stdSimplex.map r.succ.succAbove u).val 0 = u.val 0 := by
    rw [stdSimplex_map_apply_succAbove]
    have hlt : (0 : Fin (m + 3)).val < r.succ.val := by simp
    rw [dif_pos hlt]
    rfl
  by_cases hu : u.val 0 = 1
  · simp only [coneFun, h0, if_pos hu]
  · have hne : (_root_.stdSimplex.map r.succ.succAbove u).val 0 ≠ 1 := by rw [h0]; exact hu
    have hproj : projFace (_root_.stdSimplex.map r.succ.succAbove u) =
        _root_.stdSimplex.map r.succAbove (projFace u) := by
      ext i
      simp only [projFace, dif_neg hne]
      change (_root_.stdSimplex.map r.succ.succAbove u).val i.succ /
        (1 - (_root_.stdSimplex.map r.succ.succAbove u).val 0) =
        (_root_.stdSimplex.map r.succAbove (projFace u)).val i
      rw [h0, stdSimplex_map_apply_succAbove, stdSimplex_map_apply_succAbove]
      by_cases h1 : i.val < r.val
      · have h1' : i.succ.val < r.succ.val := by simp [Fin.val_succ]; omega
        rw [dif_pos h1', dif_pos h1]
        simp only [projFace, dif_neg hu]
        rfl
      · have h1' : ¬ (i.succ.val < r.succ.val) := by simp [Fin.val_succ]; omega
        rw [dif_neg h1', dif_neg h1]
        by_cases h2 : i.val = r.val
        · have h2' : i.succ.val = r.succ.val := by simp [Fin.val_succ, h2]
          rw [dif_pos h2', dif_pos h2, zero_div]
        · have h2' : i.succ.val ≠ r.succ.val := by simp [Fin.val_succ, h2]
          rw [dif_neg h2', dif_neg h2]
          simp only [projFace, dif_neg hu]
          apply congr_arg (fun a : Fin (m + 2) => u.val a / (1 - u.val 0))
          ext
          simp only [Fin.val_succ]
          omega
    simp only [coneFun, if_neg hne, if_neg hu]
    rw [h0, hproj]
    rfl

private noncomputable def coneChain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (p₀ : E) : Chain k E →ₗ[ℚ] Chain (k + 1) E :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E => Finsupp.single (coneSimplex p₀ s) (1 : ℚ))

private lemma coneChain_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (p₀ : E) (s : Simplex k E) (q : ℚ) :
    coneChain p₀ (Finsupp.single s q) = Finsupp.single (coneSimplex p₀ s) q := by
  simp [coneChain]

private lemma coneChain_chainIn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set E} (hB : Convex ℝ B) {p₀ : E} (hp₀ : p₀ ∈ B) {k : ℕ}
    {c : Chain k E} (hc : ChainIn B c) :
    ChainIn B (coneChain p₀ c) := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine chainIn_sum c.support _ fun s hs => ?_
  rw [coneChain_single]
  refine chainIn_single _ _ fun t => ?_
  change coneFun p₀ s t ∈ B
  by_cases ht : t.val 0 = 1
  · simp [coneFun, ht, hp₀]
  · simp only [coneFun, if_neg ht]
    have h0 : 0 ≤ t.val 0 := t.property.1 0
    have h1 : 0 ≤ 1 - t.val 0 := sub_nonneg.mpr (bary_coord_le_one t 0)
    have hsB : s (projFace t) ∈ B := hc s (Finsupp.mem_support_iff.mp hs) (projFace t)
    exact hB hp₀ hsB h0 h1 (by ring)

private lemma coneChain_boundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (p₀ : E) (c : Chain (m + 1) E) :
    boundary (m + 1) (coneChain p₀ c) = c - coneChain p₀ (boundary m c) := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum, map_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coneChain_single]
  have hL : boundary (m + 1) (Finsupp.single (coneSimplex p₀ s) (c s)) =
      c s • ∑ i : Fin (m + 3),
        Finsupp.single (simplexFace (coneSimplex p₀ s) i) ((-1 : ℚ) ^ i.val) := by
    simp [boundary]
  have hR : boundary m (Finsupp.single s (c s)) =
      c s • ∑ r : Fin (m + 2), Finsupp.single (simplexFace s r) ((-1 : ℚ) ^ r.val) := by
    simp [boundary]
  rw [hL, hR, Fin.sum_univ_succ, coneSimplex_face0, map_smul, map_sum, smul_add]
  have hterm : Finsupp.single s (c s) = c s • Finsupp.single s ((-1 : ℚ) ^ (0 : Fin (m + 3)).val) := by
    simp [Finsupp.smul_single]
  rw [← hterm, sub_eq_add_neg, ← smul_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coneSimplex_face_succ, coneChain_single, ← Finsupp.single_neg]
  congr 1
  simp [pow_succ]

private lemma finite_homology_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set E} (hB : Convex ℝ B) (k : ℕ) :
    Module.Finite ℚ (Homology B k) := by
  by_cases hne : B.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    cases k with
    | zero => exact finite_homology_convex_zero hB hp₀
    | succ m =>
      have _ : Subsingleton (Homology B (m + 1)) := by
        refine ⟨fun q₁ q₂ => ?_⟩
        obtain ⟨c₁, rfl⟩ := Submodule.Quotient.mk_surjective (bdInCycle B (m + 1)) q₁
        obtain ⟨c₂, rfl⟩ := Submodule.Quotient.mk_surjective (bdInCycle B (m + 1)) q₂
        rcases c₁ with ⟨c₁, hc₁B, hc₁C⟩
        rcases c₂ with ⟨c₂, hc₂B, hc₂C⟩
        rw [Submodule.Quotient.eq]
        refine ⟨coneChain p₀ (c₁ - c₂), coneChain_chainIn hB hp₀ (chainIn_sub hc₁B hc₂B), ?_⟩
        rw [coneChain_boundary]
        have hcyc : boundary m (c₁ - c₂) = 0 := by
          rw [map_sub, hc₁C, hc₂C, sub_self]
        rw [hcyc, map_zero, sub_zero]
        rfl
      exact module_finite_of_subsingleton
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact finite_homology_empty k

/- Section C: Mayer-Vietoris Finite-Dimensionality for Open Unions -/

private lemma finite_homology_union_zero {E : Type*} [TopologicalSpace E]
    {A B : Set E} [Module.Finite ℚ (Homology A 0)] [Module.Finite ℚ (Homology B 0)] :
    Module.Finite ℚ (Homology (A ∪ B) 0) := by
  let iA : Homology A 0 →ₗ[ℚ] Homology (A ∪ B) 0 :=
    pushHomology (ContinuousMap.id E) Set.subset_union_left 0
  let iB : Homology B 0 →ₗ[ℚ] Homology (A ∪ B) 0 :=
    pushHomology (ContinuousMap.id E) Set.subset_union_right 0
  let φ : Homology A 0 × Homology B 0 →ₗ[ℚ] Homology (A ∪ B) 0 :=
    iA.coprod iB
  refine Module.Finite.of_surjective φ ?_
  intro q
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (bdInCycle (A ∪ B) 0) q
  rcases c with ⟨c, hcAB, _⟩
  let cA : Chain 0 E :=
    ∑ s ∈ c.support, if s (_root_.stdSimplex.vertex 0) ∈ A then Finsupp.single s (c s) else 0
  let cB : Chain 0 E :=
    ∑ s ∈ c.support, if s (_root_.stdSimplex.vertex 0) ∈ A then 0 else Finsupp.single s (c s)
  have hcA : ChainIn A cA := by
    refine chainIn_sum c.support _ fun s hs => ?_
    split_ifs with hA
    · refine chainIn_single _ _ fun t => ?_
      have ht : t = _root_.stdSimplex.vertex 0 := by
        ext i; fin_cases i
        have h1 : t.val 0 = 1 := by simpa using t.property.2
        change t.val 0 = (_root_.stdSimplex.vertex 0).val 0
        rw [h1]; simp
      rw [ht]; exact hA
    · exact chainIn_zero A
  have hcB : ChainIn B cB := by
    refine chainIn_sum c.support _ fun s hs => ?_
    split_ifs with hA
    · exact chainIn_zero B
    · refine chainIn_single _ _ fun t => ?_
      have ht : t = _root_.stdSimplex.vertex 0 := by
        ext i; fin_cases i
        have h1 : t.val 0 = 1 := by simpa using t.property.2
        change t.val 0 = (_root_.stdSimplex.vertex 0).val 0
        rw [h1]; simp
      rw [ht]
      exact (hcAB s (Finsupp.mem_support_iff.mp hs) (_root_.stdSimplex.vertex 0)).resolve_left hA
  have hsum : cA + cB = c := by
    dsimp [cA, cB]
    rw [← Finset.sum_add_distrib]
    conv_rhs => rw [← Finsupp.sum_single c, Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  let a0 : cycleSub A 0 := ⟨cA, hcA, trivial⟩
  let b0 : cycleSub B 0 := ⟨cB, hcB, trivial⟩
  refine ⟨(Submodule.Quotient.mk a0, Submodule.Quotient.mk b0), ?_⟩
  have hpushA : pushChain (ContinuousMap.id E) 0 cA = cA :=
    pushChain_eq_self (ContinuousMap.id E) (fun _ _ => rfl) hcA
  have hpushB : pushChain (ContinuousMap.id E) 0 cB = cB :=
    pushChain_eq_self (ContinuousMap.id E) (fun _ _ => rfl) hcB
  let aAB : cycleSub (A ∪ B) 0 := ⟨pushChain (ContinuousMap.id E) 0 cA,
    pushChain_chainIn (ContinuousMap.id E) Set.subset_union_left hcA, trivial⟩
  let bAB : cycleSub (A ∪ B) 0 := ⟨pushChain (ContinuousMap.id E) 0 cB,
    pushChain_chainIn (ContinuousMap.id E) Set.subset_union_right hcB, trivial⟩
  change Submodule.Quotient.mk (p := bdInCycle (A ∪ B) 0) aAB +
      Submodule.Quotient.mk (p := bdInCycle (A ∪ B) 0) bAB =
    Submodule.Quotient.mk (p := bdInCycle (A ∪ B) 0) (⟨c, hcAB, trivial⟩ : cycleSub (A ∪ B) 0)
  rw [← Submodule.Quotient.mk_add (p := bdInCycle (A ∪ B) 0)]
  congr 1
  apply Subtype.ext
  change pushChain (ContinuousMap.id E) 0 cA + pushChain (ContinuousMap.id E) 0 cB = c
  rw [hpushA, hpushB, hsum]

private lemma finite_homology_union_succ {E : Type*} [TopologicalSpace E]
    (h_bd2 : ∀ (j : ℕ) (c : Chain (j + 2) E), IsCycle (boundary (j + 1) c))
    (h_subdiv : ∀ (j : ℕ) (X : Set E) (U : Bool → Set E),
      (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
      ∀ c : Chain (j + 1) E, ChainIn X c → IsCycle c →
      ∃ (w : Bool → Chain (j + 1) E),
        (∀ i, ChainIn (X ∩ U i) (w i)) ∧ IsCycle (∑ i, w i) ∧
        ∃ u : Chain (j + 2) E, ChainIn X u ∧ boundary (j + 1) u = c - ∑ i, w i)
    {A B : Set E} (hA : IsOpen A) (hB : IsOpen B) (m : ℕ)
    [Module.Finite ℚ (Homology A (m + 1))]
    [Module.Finite ℚ (Homology B (m + 1))]
    [Module.Finite ℚ (Homology (A ∩ B) m)] :
    Module.Finite ℚ (Homology (A ∪ B) (m + 1)) := by
  let P := chainSub A (m + 1) × chainSub B (m + 1)
  let sumMap : P →ₗ[ℚ] Chain (m + 1) E :=
    (chainSub A (m + 1)).subtype.coprod (chainSub B (m + 1)).subtype
  let KZ : Submodule ℚ P := LinearMap.ker ((boundary m).comp sumMap)
  have hKZ_bd : ∀ p : KZ, boundary m (p.val.1.val + p.val.2.val) = 0 := by
    rintro ⟨⟨a, b⟩, hp⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.coprod_apply] at hp
    exact hp
  have hdA_mem : ∀ p : KZ, ChainIn (A ∩ B) (boundary m p.val.1.val) ∧ IsCycle (boundary m p.val.1.val) := by
    intro p
    have hsum0 : boundary m p.val.1.val + boundary m p.val.2.val = 0 := by
      rw [← map_add]
      exact hKZ_bd p
    have hneg : boundary m p.val.1.val = -(boundary m p.val.2.val) :=
      eq_neg_of_add_eq_zero_left hsum0
    refine ⟨fun s hs t => ⟨chainIn_boundary p.val.1.property s hs t, ?_⟩, ?_⟩
    · rw [hneg] at hs
      exact chainIn_neg (chainIn_boundary p.val.2.property) s hs t
    · cases m with
      | zero => trivial
      | succ m' => exact h_bd2 m' p.val.1.val
  let dA : KZ →ₗ[ℚ] Homology (A ∩ B) m :=
    { toFun := fun p => Submodule.Quotient.mk (⟨boundary m p.val.1.val, hdA_mem p⟩ : cycleSub (A ∩ B) m)
      map_add' := fun p q => by
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; exact map_add (boundary m) p.val.1.val q.val.1.val
      map_smul' := fun r p => by
        change _ = r • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; exact map_smul (boundary m) r p.val.1.val }
  have hψ_mem : ∀ p : KZ, ChainIn (A ∪ B) (p.val.1.val + p.val.2.val) ∧
      IsCycle (p.val.1.val + p.val.2.val) :=
    fun p => ⟨chainIn_add (chainIn_mono Set.subset_union_left p.val.1.property)
      (chainIn_mono Set.subset_union_right p.val.2.property), hKZ_bd p⟩
  let ψ : KZ →ₗ[ℚ] Homology (A ∪ B) (m + 1) :=
    { toFun := fun p => Submodule.Quotient.mk (⟨p.val.1.val + p.val.2.val, hψ_mem p⟩ : cycleSub (A ∪ B) (m + 1))
      map_add' := fun p q => by
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext
        change (p.val.1.val + q.val.1.val) + (p.val.2.val + q.val.2.val) =
          (p.val.1.val + p.val.2.val) + (q.val.1.val + q.val.2.val)
        abel
      map_smul' := fun r p => by
        change _ = r • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext
        exact (smul_add r p.val.1.val p.val.2.val).symm }
  have hψ_surj : Function.Surjective ψ := by
    intro q
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (bdInCycle (A ∪ B) (m + 1)) q
    rcases c with ⟨c, hcAB, hcCyc⟩
    let U : Bool → Set E := fun b => if b then A else B
    have hUopen : ∀ i, IsOpen (U i) := fun i => by cases i <;> assumption
    have hUcov : A ∪ B ⊆ ⋃ i, U i := by
      intro x hx
      rw [Set.mem_iUnion]
      rcases hx with hxA | hxB
      · exact ⟨true, hxA⟩
      · exact ⟨false, hxB⟩
    obtain ⟨w, hw, hwCyc, u, hu, hubd⟩ := h_subdiv m (A ∪ B) U hUopen hUcov c hcAB hcCyc
    have hwA : ChainIn A (w true) := chainIn_mono Set.inter_subset_right (hw true)
    have hwB : ChainIn B (w false) := chainIn_mono Set.inter_subset_right (hw false)
    have hwsum : ∑ i : Bool, w i = w true + w false := by simp
    rw [hwsum] at hwCyc hubd
    let p : KZ := ⟨(⟨w true, hwA⟩, ⟨w false, hwB⟩), by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.coprod_apply]
      exact hwCyc⟩
    refine ⟨p, ?_⟩
    change Submodule.Quotient.mk (p := bdInCycle (A ∪ B) (m + 1)) (⟨w true + w false, hψ_mem p⟩ : cycleSub (A ∪ B) (m + 1)) =
      Submodule.Quotient.mk (p := bdInCycle (A ∪ B) (m + 1)) (⟨c, hcAB, hcCyc⟩ : cycleSub (A ∪ B) (m + 1))
    rw [Submodule.Quotient.eq]
    refine ⟨-u, chainIn_neg hu, ?_⟩
    change boundary (m + 1) (-u) = (w true + w false) - c
    rw [map_neg, hubd, neg_sub]
  let N : Submodule ℚ (Homology (A ∪ B) (m + 1)) := Submodule.map ψ (LinearMap.ker dA)
  let iA : Homology A (m + 1) →ₗ[ℚ] Homology (A ∪ B) (m + 1) :=
    pushHomology (ContinuousMap.id E) Set.subset_union_left (m + 1)
  let iB : Homology B (m + 1) →ₗ[ℚ] Homology (A ∪ B) (m + 1) :=
    pushHomology (ContinuousMap.id E) Set.subset_union_right (m + 1)
  have hN_le : N ≤ LinearMap.range (iA.coprod iB) := by
    rintro _ ⟨p, hp, rfl⟩
    change dA p = 0 at hp
    change Submodule.Quotient.mk (p := bdInCycle (A ∩ B) m) _ = 0 at hp
    rw [Submodule.Quotient.mk_eq_zero] at hp
    obtain ⟨c, hcAB, hbc⟩ := hp
    change boundary m c = boundary m p.val.1.val at hbc
    have ha1_in : ChainIn A (p.val.1.val - c) :=
      chainIn_sub p.val.1.property (chainIn_mono Set.inter_subset_left hcAB)
    have ha1_cyc : IsCycle (p.val.1.val - c) := by
      change boundary m (p.val.1.val - c) = 0
      rw [map_sub, hbc, sub_self]
    have hb1_in : ChainIn B (p.val.2.val + c) :=
      chainIn_add p.val.2.property (chainIn_mono Set.inter_subset_right hcAB)
    have hb1_cyc : IsCycle (p.val.2.val + c) := by
      change boundary m (p.val.2.val + c) = 0
      have hsum0 : boundary m p.val.1.val + boundary m p.val.2.val = 0 := by
        rw [← map_add]
        exact hKZ_bd p
      rw [map_add, hbc, add_comm, hsum0]
    let a1 : cycleSub A (m + 1) := ⟨p.val.1.val - c, ha1_in, ha1_cyc⟩
    let b1 : cycleSub B (m + 1) := ⟨p.val.2.val + c, hb1_in, hb1_cyc⟩
    refine ⟨(Submodule.Quotient.mk a1, Submodule.Quotient.mk b1), ?_⟩
    have hpushA : pushChain (ContinuousMap.id E) (m + 1) (p.val.1.val - c) = p.val.1.val - c :=
      pushChain_eq_self (ContinuousMap.id E) (fun _ _ => rfl) ha1_in
    have hpushB : pushChain (ContinuousMap.id E) (m + 1) (p.val.2.val + c) = p.val.2.val + c :=
      pushChain_eq_self (ContinuousMap.id E) (fun _ _ => rfl) hb1_in
    let a1' : cycleSub (A ∪ B) (m + 1) := ⟨pushChain (ContinuousMap.id E) (m + 1) (p.val.1.val - c),
      pushChain_chainIn (ContinuousMap.id E) Set.subset_union_left ha1_in,
      pushChain_isCycle (ContinuousMap.id E) ha1_cyc⟩
    let b1' : cycleSub (A ∪ B) (m + 1) := ⟨pushChain (ContinuousMap.id E) (m + 1) (p.val.2.val + c),
      pushChain_chainIn (ContinuousMap.id E) Set.subset_union_right hb1_in,
      pushChain_isCycle (ContinuousMap.id E) hb1_cyc⟩
    change Submodule.Quotient.mk (p := bdInCycle (A ∪ B) (m + 1)) a1' +
        Submodule.Quotient.mk (p := bdInCycle (A ∪ B) (m + 1)) b1' = ψ p
    rw [← Submodule.Quotient.mk_add (p := bdInCycle (A ∪ B) (m + 1))]
    congr 1
    apply Subtype.ext
    change pushChain (ContinuousMap.id E) (m + 1) (p.val.1.val - c) +
        pushChain (ContinuousMap.id E) (m + 1) (p.val.2.val + c) = p.val.1.val + p.val.2.val
    rw [hpushA, hpushB]
    abel
  have _ : Module.Finite ℚ (LinearMap.range (iA.coprod iB)) :=
    Module.Finite.range (iA.coprod iB)
  have _ : Module.Finite ℚ N :=
    Module.Finite.of_injective (Submodule.inclusion hN_le) (Submodule.inclusion_injective hN_le)
  have _ : Module.Finite ℚ (LinearMap.range dA) :=
    Module.Finite.of_injective (LinearMap.range dA).subtype Subtype.val_injective
  let bR := Module.finBasis ℚ (LinearMap.range dA)
  let r := Module.finrank ℚ (LinearMap.range dA)
  have hlift : ∀ i : Fin r, ∃ p : KZ, dA p = (bR i).val :=
    fun i => (bR i).property
  choose plift hplift using hlift
  let qψ : KZ →ₗ[ℚ] Homology (A ∪ B) (m + 1) ⧸ N := (Submodule.mkQ N).comp ψ
  let surjMap : (Fin r → ℚ) →ₗ[ℚ] Homology (A ∪ B) (m + 1) ⧸ N :=
    { toFun := fun v => ∑ i : Fin r, v i • qψ (plift i)
      map_add' := fun v w => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, ← Finset.smul_sum] }
  have _ : Module.Finite ℚ (Homology (A ∪ B) (m + 1) ⧸ N) := by
    refine Module.Finite.of_surjective surjMap ?_
    intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N y
    obtain ⟨p, rfl⟩ := hψ_surj x
    let v : Fin r → ℚ := bR.repr ⟨dA p, ⟨p, rfl⟩⟩
    refine ⟨v, ?_⟩
    have hv : ∑ i : Fin r, v i • bR i = ⟨dA p, ⟨p, rfl⟩⟩ := bR.sum_repr ⟨dA p, ⟨p, rfl⟩⟩
    have hval : ∑ i : Fin r, v i • (bR i).val = dA p := by
      have h1 := congr_arg Subtype.val hv
      simpa using h1
    let s : KZ := ∑ i : Fin r, v i • plift i
    have hdA_s : dA s = dA p := by
      dsimp [s]
      rw [map_sum]
      simp_rw [map_smul, hplift]
      exact hval
    have hps : p - s + s = p := Subtype.ext (sub_add_cancel p.val s.val)
    have hker : p - s ∈ LinearMap.ker dA := by
      rw [LinearMap.mem_ker]
      have hadd : dA (p - s) + dA s = dA p := by
        rw [← dA.map_add, hps]
      rw [hdA_s] at hadd
      exact add_right_cancel (hadd.trans (zero_add (dA p)).symm)
    have hq0 : qψ (p - s) = 0 := by
      change Submodule.Quotient.mk (p := N) (ψ (p - s)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨p - s, hker, rfl⟩
    have hq_eq : qψ s = qψ p := by
      have hadd : qψ (p - s) + qψ s = qψ p := by
        rw [← qψ.map_add, hps]
      rw [hq0, zero_add] at hadd
      exact hadd
    change ∑ i : Fin r, v i • qψ (plift i) = qψ p
    rw [← hq_eq]
    dsimp [s]
    rw [map_sum]
    simp_rw [map_smul]
  exact Module.Finite.of_submodule_quotient N

private lemma finite_homology_list_convex_len {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h_bd2 : ∀ (j : ℕ) (c : Chain (j + 2) E), IsCycle (boundary (j + 1) c))
    (h_subdiv : ∀ (j : ℕ) (X : Set E) (U : Bool → Set E),
      (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
      ∀ c : Chain (j + 1) E, ChainIn X c → IsCycle c →
      ∃ (w : Bool → Chain (j + 1) E),
        (∀ i, ChainIn (X ∩ U i) (w i)) ∧ IsCycle (∑ i, w i) ∧
        ∃ u : Chain (j + 2) E, ChainIn X u ∧ boundary (j + 1) u = c - ∑ i, w i) :
    ∀ (len : ℕ) (L : List (Set E)), L.length = len →
      (∀ B ∈ L, IsOpen B ∧ Convex ℝ B) →
      ∀ k : ℕ, Module.Finite ℚ (Homology (⋃ B ∈ L, B) k) := by
  intro len
  induction len with
  | zero =>
    intro L hlen _ k
    rw [List.length_eq_zero_iff.mp hlen]
    have hempty : (⋃ B ∈ ([] : List (Set E)), B) = ∅ := by simp
    rw [hempty]
    exact finite_homology_empty k
  | succ len ih =>
    intro L hlen hL k
    cases L with
    | nil => simp at hlen
    | cons B L' =>
      have hlen' : L'.length = len := by simpa using hlen
      have hB : IsOpen B ∧ Convex ℝ B := hL B List.mem_cons_self
      have hL' : ∀ C ∈ L', IsOpen C ∧ Convex ℝ C :=
        fun C hC => hL C (List.mem_cons_of_mem B hC)
      have hopenL' : IsOpen (⋃ C ∈ L', C) :=
        isOpen_biUnion fun C hC => (hL' C hC).1
      have hunion : (⋃ C ∈ B :: L', C) = B ∪ (⋃ C ∈ L', C) := by
        ext x; simp
      rw [hunion]
      have _ : Module.Finite ℚ (Homology B k) := finite_homology_convex hB.2 k
      have _ : Module.Finite ℚ (Homology (⋃ C ∈ L', C) k) := ih L' hlen' hL' k
      cases k with
      | zero => exact finite_homology_union_zero
      | succ m =>
        have hinter : B ∩ (⋃ C ∈ L', C) = ⋃ D ∈ L'.map (fun C => B ∩ C), D := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_iUnion, List.mem_map, exists_prop]
          constructor
          · rintro ⟨hxB, C, hC, hxC⟩
            exact ⟨B ∩ C, ⟨C, hC, rfl⟩, hxB, hxC⟩
          · rintro ⟨_, ⟨C, hC, rfl⟩, hxB, hxC⟩
            exact ⟨hxB, C, hC, hxC⟩
        have hmap : ∀ D ∈ L'.map (fun C => B ∩ C), IsOpen D ∧ Convex ℝ D := by
          intro D hD
          obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hD
          exact ⟨hB.1.inter (hL' C hC).1, hB.2.inter (hL' C hC).2⟩
        have hfin_inter : Module.Finite ℚ (Homology (B ∩ ⋃ C ∈ L', C) m) := by
          rw [hinter]
          exact ih (L'.map (fun C => B ∩ C)) (by simp [hlen']) hmap m
        exact finite_homology_union_succ h_bd2 h_subdiv hB.1 hopenL' m

private lemma finite_homology_list_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h_bd2 : ∀ (j : ℕ) (c : Chain (j + 2) E), IsCycle (boundary (j + 1) c))
    (h_subdiv : ∀ (j : ℕ) (X : Set E) (U : Bool → Set E),
      (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
      ∀ c : Chain (j + 1) E, ChainIn X c → IsCycle c →
      ∃ (w : Bool → Chain (j + 1) E),
        (∀ i, ChainIn (X ∩ U i) (w i)) ∧ IsCycle (∑ i, w i) ∧
        ∃ u : Chain (j + 2) E, ChainIn X u ∧ boundary (j + 1) u = c - ∑ i, w i)
    (L : List (Set E)) (hL : ∀ B ∈ L, IsOpen B ∧ Convex ℝ B) :
    ∀ k : ℕ, Module.Finite ℚ (Homology (⋃ B ∈ L, B) k) :=
  finite_homology_list_convex_len h_bd2 h_subdiv L.length L rfl hL

/- Section D: Compactness, Tietze Local Retraction, Global Open Retraction for SmoothProj -/

private lemma projPt_denom_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  have hsum : (∑ j : Fin (n + 1), z j * star (z j)) =
      ((∑ j : Fin (n + 1), Complex.normSq (z j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
  rw [hsum]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.mp hz
    exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (z j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩))

private lemma projPt_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (n + 1) → ℂ) :
    projPt (c • z) = projPt z := by
  ext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hcs : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  have hnum : c * z ij.1 * (star c * star (z ij.2)) = (c * star c) * (z ij.1 * star (z ij.2)) := by
    ring
  have hden : (∑ j : Fin (n + 1), c * z j * (star c * star (z j))) =
      (c * star c) * (∑ j : Fin (n + 1), z j * star (z j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hcs]

private lemma continuousOn_projPt {n : ℕ} :
    ContinuousOn (projPt (n := n)) {z | z ≠ 0} := by
  rw [continuousOn_pi]
  intro ij
  have hnum : ContinuousOn (fun z : Fin (n + 1) → ℂ => z ij.1 * star (z ij.2)) {z | z ≠ 0} :=
    ((continuous_apply ij.1).mul (continuous_star.comp (continuous_apply ij.2))).continuousOn
  have hden : ContinuousOn (fun z : Fin (n + 1) → ℂ => ∑ j, z j * star (z j)) {z | z ≠ 0} :=
    (continuous_finsetSum Finset.univ fun j _ =>
      (continuous_apply j).mul (continuous_star.comp (continuous_apply j))).continuousOn
  exact hnum.div hden fun z hz => projPt_denom_ne_zero hz

private lemma continuous_mvPolynomial_eval {σ : Type*} (f : MvPolynomial σ ℂ) :
    Continuous (fun z : σ → ℂ => MvPolynomial.eval z f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (continuous_apply i)

private lemma mvPolynomial_eval_smul_of_isHomogeneous {n e : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℂ} (hf : MvPolynomial.IsHomogeneous f e)
    (c : ℂ) (z : Fin (n + 1) → ℂ) :
    MvPolynomial.eval (c • z) f = c ^ e * MvPolynomial.eval z f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin (n + 1), d i = e := by
    have h := hf (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
    simpa using h
  have hprod : (∏ i : Fin (n + 1), (c • z) i ^ d i) =
      c ^ (∑ i : Fin (n + 1), d i) * ∏ i : Fin (n + 1), z i ^ d i := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [hprod, hdeg]
  ring

private lemma isCompact_of_projAlg {n : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨eqs, hhom, hmem⟩ := hX
  let S : Set (Fin (n + 1) → ℂ) :=
    Metric.sphere 0 1 ∩ ⋂ f ∈ eqs, {z | MvPolynomial.eval z f = 0}
  have hS_closed : IsClosed (⋂ f ∈ eqs, {z : Fin (n + 1) → ℂ | MvPolynomial.eval z f = 0}) :=
    isClosed_biInter fun f _ =>
      isClosed_eq (continuous_mvPolynomial_eval f) continuous_const
  have hS_compact : IsCompact S := (isCompact_sphere (0 : Fin (n + 1) → ℂ) 1).inter_right hS_closed
  have hS_ne0 : S ⊆ {z | z ≠ 0} := by
    intro z hz h0
    have h1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz.1
    simp [h0] at h1
  have himg : projPt '' S = X := by
    ext x
    rw [hmem x]
    constructor
    · rintro ⟨z, hzS, rfl⟩
      refine ⟨z, hS_ne0 hzS, rfl, fun f hf => ?_⟩
      exact Set.mem_iInter₂.mp hzS.2 f hf
    · rintro ⟨z, hz0, rfl, heval⟩
      have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      let c : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ)
      have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hnorm)
      refine ⟨c • z, ⟨?_, ?_⟩, projPt_smul hc z⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), inv_mul_cancel₀ hnorm]
      · refine Set.mem_iInter₂.mpr fun f hf => ?_
        obtain ⟨e, he⟩ := hhom f hf
        change MvPolynomial.eval (c • z) f = 0
        rw [mvPolynomial_eval_smul_of_isHomogeneous he c z, heval f hf, mul_zero]
  rw [← himg]
  exact hS_compact.image_of_continuousOn (continuousOn_projPt.mono hS_ne0)

private lemma exists_lip_approx_on_compact {E : Type*} [PseudoMetricSpace E]
    {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty)
    (f : E → ℝ) (hf : ContinuousOn f K) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : C(E, ℝ), ∀ x ∈ K, |f x - g x| ≤ ε := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hf_bound : ∀ y ∈ K, |f y| ≤ max M 0 := fun y hy =>
    le_trans (by simpa [Real.norm_eq_abs] using hM y hy) (le_max_left M 0)
  have hunif : UniformContinuousOn f K := hK.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδpos, hδ⟩ := hunif ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * max M 0 / δ)
  let gfun : E → ℝ := fun x => sInf ((fun y => f y + (k : ℝ) * dist x y) '' K)
  have hbdd : ∀ x : E, BddBelow ((fun y => f y + (k : ℝ) * dist x y) '' K) := by
    intro x
    refine ⟨-(max M 0), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have h1 : -(max M 0) ≤ f y := neg_le_of_abs_le (hf_bound y hy)
    have h2 : 0 ≤ (k : ℝ) * dist x y := mul_nonneg (Nat.cast_nonneg k) dist_nonneg
    linarith
  have hne_img : ∀ x : E, ((fun y => f y + (k : ℝ) * dist x y) '' K).Nonempty :=
    fun x => hKne.image _
  have hlip : ∀ x₁ x₂ : E, |gfun x₁ - gfun x₂| ≤ (k : ℝ) * dist x₁ x₂ := by
    have hle : ∀ a b : E, gfun a - gfun b ≤ (k : ℝ) * dist a b := by
      intro a b
      rw [sub_le_iff_le_add]
      have hsub : ∀ y ∈ K, gfun a - (k : ℝ) * dist a b ≤ f y + (k : ℝ) * dist b y := by
        intro y hy
        have h1 : gfun a ≤ f y + (k : ℝ) * dist a y :=
          csInf_le (hbdd a) ⟨y, hy, rfl⟩
        have h2 : dist a y ≤ dist a b + dist b y := dist_triangle a b y
        have h3 : (k : ℝ) * dist a y ≤ (k : ℝ) * (dist a b + dist b y) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
        linarith
      have hinf : gfun a - (k : ℝ) * dist a b ≤ gfun b :=
        le_csInf (hne_img b) (by rintro _ ⟨y, hy, rfl⟩; exact hsub y hy)
      linarith
    intro x₁ x₂
    rw [abs_le]
    refine ⟨?_, hle x₁ x₂⟩
    have h2 := hle x₂ x₁
    rw [dist_comm] at h2
    linarith
  have hgcont : Continuous gfun := by
    rw [Metric.continuous_iff]
    intro x eps heps
    refine ⟨eps / ((k : ℝ) + 1), div_pos heps (by positivity), fun y hy => ?_⟩
    rw [Real.dist_eq]
    have h1 := hlip y x
    by_cases hk0 : k = 0
    · simp only [hk0, Nat.cast_zero, zero_mul] at h1
      linarith
    · have h2 : (k : ℝ) * dist y x < (k : ℝ) * (eps / ((k : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left hy (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0))
      have h3 : (k : ℝ) * (eps / ((k : ℝ) + 1)) ≤ eps := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  refine ⟨⟨gfun, hgcont⟩, fun x hx => ?_⟩
  have hupper : gfun x ≤ f x := by
    have h1 : gfun x ≤ f x + (k : ℝ) * dist x x := csInf_le (hbdd x) ⟨x, hx, rfl⟩
    simpa [dist_self] using h1
  have hlower : f x - ε ≤ gfun x := by
    apply le_csInf (hne_img x)
    rintro _ ⟨y, hy, rfl⟩
    by_cases hxy : dist x y < δ
    · have hdiff : |f x - f y| < ε := by
        simpa [Real.dist_eq] using hδ x hx y hy hxy
      have h1 : f x - f y ≤ ε := le_trans (le_abs_self _) hdiff.le
      have h2 : 0 ≤ (k : ℝ) * dist x y := mul_nonneg (Nat.cast_nonneg k) dist_nonneg
      linarith
    · have hge : δ ≤ dist x y := not_lt.mp hxy
      have hk_mul : 2 * max M 0 ≤ (k : ℝ) * δ := by
        have h1 := (div_lt_iff₀ hδpos).mp hk
        linarith
      have hkd : 2 * max M 0 ≤ (k : ℝ) * dist x y :=
        le_trans hk_mul (mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg k))
      have hfx : f x ≤ max M 0 := le_trans (le_abs_self _) (hf_bound x hx)
      have hfy : -(max M 0) ≤ f y := neg_le_of_abs_le (hf_bound y hy)
      linarith
  rw [abs_le]
  change -ε ≤ f x - gfun x ∧ f x - gfun x ≤ ε
  exact ⟨by linarith [hε, hupper], by linarith [hlower]⟩

private noncomputable def tietzeSeq {E : Type*} [TopologicalSpace E]
    (g : ℕ → C(E, ℝ)) : ℕ → E → ℝ
  | 0 => fun x => g 0 x
  | n + 1 => fun x =>
      tietzeSeq g n x +
        max (-((1 / 2 : ℝ) ^ (n + 1))) (min ((1 / 2 : ℝ) ^ (n + 1)) (g (n + 1) x - tietzeSeq g n x))

private lemma continuous_tietzeSeq {E : Type*} [TopologicalSpace E]
    (g : ℕ → C(E, ℝ)) (n : ℕ) : Continuous (tietzeSeq g n) := by
  induction n with
  | zero => exact (g 0).continuous
  | succ n ih =>
    exact ih.add (continuous_const.max (continuous_const.min ((g (n + 1)).continuous.sub ih)))

private lemma tietze_step_norm_le {E : Type*} [TopologicalSpace E]
    (g : ℕ → C(E, ℝ)) (n : ℕ) (x : E) :
    ‖tietzeSeq g (n + 1) x - tietzeSeq g n x‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  have hΔeq : tietzeSeq g (n + 1) x - tietzeSeq g n x = max (-((1 / 2 : ℝ) ^ (n + 1)))
      (min ((1 / 2 : ℝ) ^ (n + 1)) (g (n + 1) x - tietzeSeq g n x)) := by
    change tietzeSeq g n x + max (-((1 / 2 : ℝ) ^ (n + 1)))
      (min ((1 / 2 : ℝ) ^ (n + 1)) (g (n + 1) x - tietzeSeq g n x)) - tietzeSeq g n x = _
    ring
  rw [hΔeq, Real.norm_eq_abs, abs_le]
  refine ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
  linarith

private lemma tietze_telesc {E : Type*} [TopologicalSpace E]
    (g : ℕ → C(E, ℝ)) (y : E) (N : ℕ) :
    tietzeSeq g 0 y + ∑ n ∈ Finset.range N, (tietzeSeq g (n + 1) y - tietzeSeq g n y) =
      tietzeSeq g N y := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    ring

private lemma tietze_summable_geom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) :=
  (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma hasSum_half_pow_shift (N : ℕ) :
    HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + N + 1)) ((1 / 2 : ℝ) ^ N) := by
  have h0 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    have h := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    rwa [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at h
  have h1 := h0.mul_left ((1 / 2 : ℝ) ^ (N + 1))
  have hfun : (fun n : ℕ => (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ n) =
      (fun n : ℕ => (1 / 2 : ℝ) ^ (n + N + 1)) := by
    funext n
    rw [← pow_add]
    congr 1
    omega
  have hrhs : (1 / 2 : ℝ) ^ (N + 1) * 2 = (1 / 2 : ℝ) ^ N := by
    rw [pow_succ]
    ring
  rwa [hfun, hrhs] at h1

private lemma tsum_nat_add_abs_le (Δ : ℕ → ℝ) (hΔ : ∀ n, ‖Δ n‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) (N : ℕ) :
    |∑' n : ℕ, Δ (n + N)| ≤ (1 / 2 : ℝ) ^ N := by
  have hhas_geom : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + N + 1)) ((1 / 2 : ℝ) ^ N) :=
    hasSum_half_pow_shift N
  have hsum_Δshift : Summable (fun n : ℕ => ‖Δ (n + N)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hΔ (n + N)) hhas_geom.summable
  rw [← Real.norm_eq_abs]
  have hle1 : ‖∑' n : ℕ, Δ (n + N)‖ ≤ ∑' n : ℕ, ‖Δ (n + N)‖ :=
    norm_tsum_le_tsum_norm hsum_Δshift
  have hle2 : (∑' n : ℕ, ‖Δ (n + N)‖) ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + N + 1) :=
    hsum_Δshift.tsum_le_tsum (fun n => hΔ (n + N)) hhas_geom.summable
  rw [hhas_geom.tsum_eq] at hle2
  exact le_trans hle1 hle2

private lemma tietze_tail_bound {E : Type*} [TopologicalSpace E]
    (g : ℕ → C(E, ℝ)) (y : E) (N : ℕ) :
    |(tietzeSeq g 0 y + ∑' n : ℕ, (tietzeSeq g (n + 1) y - tietzeSeq g n y)) - tietzeSeq g N y| ≤
      (1 / 2 : ℝ) ^ N := by
  have hsum_y : Summable (fun n => tietzeSeq g (n + 1) y - tietzeSeq g n y) :=
    Summable.of_norm_bounded tietze_summable_geom (fun n => tietze_step_norm_le g n y)
  have hsplit := (hsum_y.sum_add_tsum_nat_add N).symm
  have htel := tietze_telesc g y N
  have hsub : (tietzeSeq g 0 y + ∑' n : ℕ, (tietzeSeq g (n + 1) y - tietzeSeq g n y)) - tietzeSeq g N y =
      ∑' n : ℕ, (tietzeSeq g (n + N + 1) y - tietzeSeq g (n + N) y) := by
    rw [hsplit, ← add_assoc, htel]
    ring
  rw [hsub]
  exact tsum_nat_add_abs_le (fun n => tietzeSeq g (n + 1) y - tietzeSeq g n y)
    (fun n => tietze_step_norm_le g n y) N

private lemma continuous_tietze_limit {E : Type*} [PseudoMetricSpace E]
    (g : ℕ → C(E, ℝ)) :
    Continuous (fun x => tietzeSeq g 0 x + ∑' n : ℕ, (tietzeSeq g (n + 1) x - tietzeSeq g n x)) := by
  let F : E → ℝ := fun x => tietzeSeq g 0 x + ∑' n : ℕ, (tietzeSeq g (n + 1) x - tietzeSeq g n x)
  rw [Metric.continuous_iff]
  intro x ε hε
  have hgeom : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at hgeom
  obtain ⟨N, hN⟩ := hgeom (ε / 3) (by positivity)
  have hNlt : (1 / 2 : ℝ) ^ N < ε / 3 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuous_iff.mp (continuous_tietzeSeq g N) x (ε / 3) (by positivity)
  refine ⟨δ, hδpos, fun y hy => ?_⟩
  rw [Real.dist_eq]
  have h1 : |F y - tietzeSeq g N y| ≤ (1 / 2 : ℝ) ^ N := tietze_tail_bound g y N
  have h2 : |F x - tietzeSeq g N x| ≤ (1 / 2 : ℝ) ^ N := tietze_tail_bound g x N
  have h3 : |tietzeSeq g N y - tietzeSeq g N x| < ε / 3 := by simpa [Real.dist_eq] using hδ y hy
  have hdecomp : F y - F x =
      ((F y - tietzeSeq g N y) + (tietzeSeq g N y - tietzeSeq g N x)) - (F x - tietzeSeq g N x) := by
    ring
  change |F y - F x| < ε
  rw [hdecomp]
  have htri1 := abs_sub ((F y - tietzeSeq g N y) + (tietzeSeq g N y - tietzeSeq g N x))
    (F x - tietzeSeq g N x)
  have htri2 := abs_add_le (F y - tietzeSeq g N y) (tietzeSeq g N y - tietzeSeq g N x)
  linarith

private lemma exists_tietze_real_of_compact {E : Type*} [PseudoMetricSpace E]
    {K : Set E} (hK : IsCompact K) (f : E → ℝ) (hf : ContinuousOn f K) :
    ∃ g : C(E, ℝ), ∀ x ∈ K, g x = f x := by
  by_cases hKne : K.Nonempty
  · have happrox : ∀ n : ℕ, ∃ g : C(E, ℝ), ∀ x ∈ K, |f x - g x| ≤ (1 / 2 : ℝ) ^ (n + 2) :=
      fun n => exists_lip_approx_on_compact hK hKne f hf _ (by positivity)
    choose g hg using happrox
    have hS_on_K : ∀ n : ℕ, ∀ x ∈ K, tietzeSeq g n x = g n x := by
      intro n
      induction n with
      | zero => intro x _; rfl
      | succ n ih =>
        intro x hx
        have hprev : tietzeSeq g n x = g n x := ih x hx
        have h1 : |f x - g n x| ≤ (1 / 2 : ℝ) ^ (n + 2) := hg n x hx
        have h2 : |f x - g (n + 1) x| ≤ (1 / 2 : ℝ) ^ (n + 3) := hg (n + 1) x hx
        have hdiff : |g (n + 1) x - g n x| ≤ (1 / 2 : ℝ) ^ (n + 1) := by
          have htri : |g (n + 1) x - g n x| ≤ |f x - g (n + 1) x| + |f x - g n x| := by
            have hle := abs_sub_le (g (n + 1) x) (f x) (g n x)
            rw [abs_sub_comm (g (n + 1) x) (f x)] at hle
            exact hle
          have hpow : (1 / 2 : ℝ) ^ (n + 3) + (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
            have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
            have hmul : (1 / 2 : ℝ) ^ (n + 3) + (1 / 2 : ℝ) ^ (n + 2) =
                (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
              rw [show n + 3 = (n + 2) + 1 by omega, pow_succ,
                show n + 2 = (n + 1) + 1 by omega, pow_succ]
              ring
            linarith
          linarith
        have hmin : min ((1 / 2 : ℝ) ^ (n + 1)) (g (n + 1) x - tietzeSeq g n x) =
            g (n + 1) x - tietzeSeq g n x := by
          rw [hprev]
          exact min_eq_right (le_trans (le_abs_self _) hdiff)
        have hmax : max (-((1 / 2 : ℝ) ^ (n + 1))) (g (n + 1) x - tietzeSeq g n x) =
            g (n + 1) x - tietzeSeq g n x := by
          rw [hprev]
          exact max_eq_right (neg_le_of_abs_le hdiff)
        change tietzeSeq g n x + max (-((1 / 2 : ℝ) ^ (n + 1)))
          (min ((1 / 2 : ℝ) ^ (n + 1)) (g (n + 1) x - tietzeSeq g n x)) = g (n + 1) x
        rw [hmin, hmax]
        ring
    refine ⟨⟨fun x => tietzeSeq g 0 x + ∑' n : ℕ, (tietzeSeq g (n + 1) x - tietzeSeq g n x),
      continuous_tietze_limit g⟩, fun x hx => ?_⟩
    have hsum_x : Summable (fun n => tietzeSeq g (n + 1) x - tietzeSeq g n x) :=
      Summable.of_norm_bounded tietze_summable_geom (fun n => tietze_step_norm_le g n x)
    have htend1 : Filter.Tendsto
        (fun N => tietzeSeq g 0 x + ∑ n ∈ Finset.range N, (tietzeSeq g (n + 1) x - tietzeSeq g n x))
        Filter.atTop (nhds (tietzeSeq g 0 x + ∑' n : ℕ, (tietzeSeq g (n + 1) x - tietzeSeq g n x))) :=
      tendsto_const_nhds.add hsum_x.hasSum.tendsto_sum_nat
    have htend2 : Filter.Tendsto (fun N => tietzeSeq g N x) Filter.atTop (nhds (f x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hgeom : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ (N + 2)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (Filter.tendsto_add_atTop_nat 2)
      rw [Metric.tendsto_atTop] at hgeom
      obtain ⟨N₀, hN₀⟩ := hgeom ε hε
      refine ⟨N₀, fun N hN => ?_⟩
      rw [hS_on_K N x hx, Real.dist_eq, abs_sub_comm]
      have hlt := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      exact lt_of_le_of_lt (hg N x hx) hlt
    have htend1' : Filter.Tendsto (fun N => tietzeSeq g N x) Filter.atTop
        (nhds (tietzeSeq g 0 x + ∑' n : ℕ, (tietzeSeq g (n + 1) x - tietzeSeq g n x))) := by
      simp_rw [tietze_telesc g x] at htend1
      exact htend1
    exact tendsto_nhds_unique htend1' htend2
  · refine ⟨ContinuousMap.const E 0, fun x hx => absurd ⟨x, hx⟩ hKne⟩

private lemma exists_tietze_extension_chart {n d : ℕ} {K : Set (HSpace n)}
    (hK : IsCompact K) (h : HSpace n → HChartSpace d) (hh : ContinuousOn h K) :
    ∃ H : C(HSpace n, HChartSpace d), ∀ y ∈ K, H y = h y := by
  have hre : ∀ i : Fin d, ∃ g : C(HSpace n, ℝ), ∀ y ∈ K, g y = (h y i).re := by
    intro i
    exact exists_tietze_real_of_compact hK (fun y => (h y i).re)
      (Complex.continuous_re.comp_continuousOn ((continuous_apply i).comp_continuousOn hh))
  have him : ∀ i : Fin d, ∃ g : C(HSpace n, ℝ), ∀ y ∈ K, g y = (h y i).im := by
    intro i
    exact exists_tietze_real_of_compact hK (fun y => (h y i).im)
      (Complex.continuous_im.comp_continuousOn ((continuous_apply i).comp_continuousOn hh))
  choose gre hgre using hre
  choose gim hgim using him
  refine ⟨⟨fun y i => ⟨gre i y, gim i y⟩, continuous_pi fun i =>
    ((Complex.continuous_ofReal.comp (gre i).continuous).add
      ((Complex.continuous_ofReal.comp (gim i).continuous).mul
        (continuous_const (y := Complex.I)))).congr fun y => by
        apply Complex.ext <;> simp⟩, fun y hy => ?_⟩
  funext i
  apply Complex.ext
  · exact hgre i y hy
  · exact hgim i y hy

private lemma exists_local_retraction {n d : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {x : HSpace n} (hx : x ∈ X) :
    ∃ (Ω : Set (HSpace n)) (r : HSpace n → HSpace n),
      IsOpen Ω ∧ x ∈ Ω ∧ ContinuousOn r Ω ∧
      (∀ y ∈ Ω, r y ∈ X) ∧ (∀ y ∈ X ∩ Ω, r y = y) := by
  obtain ⟨_, _, hcharts⟩ := hX
  obtain ⟨U, V, g, h, ⟨hUopen, hgdiff, hg_ok⟩, hVopen, hxV, himg, hhcont, hleft, _⟩ :=
    hcharts x hx
  let φ : HChartSpace d → HSpace n := fun u => projPt (g u)
  have hφ_cont : ContinuousOn φ U :=
    continuousOn_projPt.comp hgdiff.continuousOn (fun u hu => (hg_ok u hu).1)
  have hxXV : x ∈ X ∩ V := ⟨hx, hxV⟩
  rw [← himg] at hxXV
  obtain ⟨u₀, hu₀U, hφu₀⟩ := hxXV
  have hhu₀ : h x = u₀ := by rw [← hφu₀]; exact hleft u₀ hu₀U
  obtain ⟨ρ, hρpos, hballU⟩ := Metric.isOpen_iff.mp hUopen u₀ hu₀U
  let r₀ := ρ / 2
  have hr₀pos : 0 < r₀ := half_pos hρpos
  have hcbU : Metric.closedBall u₀ r₀ ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp [r₀]; linarith)).trans hballU
  let K : Set (HSpace n) := φ '' Metric.closedBall u₀ r₀
  have hK_compact : IsCompact K :=
    (isCompact_closedBall u₀ r₀).image_of_continuousOn (hφ_cont.mono hcbU)
  have hK_sub : K ⊆ X ∩ V := by
    rw [← himg]
    exact Set.image_mono hcbU
  obtain ⟨H, hH⟩ := exists_tietze_extension_chart hK_compact h (hhcont.mono hK_sub)
  have hS_open_in : IsOpen {y : ↥(X ∩ V) | h y.val ∈ Metric.ball u₀ r₀} :=
    Metric.isOpen_ball.preimage (continuousOn_iff_continuous_domRestrict.mp hhcont)
  rw [isOpen_induced_iff] at hS_open_in
  obtain ⟨O₀, hO₀open, hO₀eq⟩ := hS_open_in
  let O := O₀ ∩ V
  have hOopen : IsOpen O := hO₀open.inter hVopen
  have hOX_sub_K : X ∩ O ⊆ K := by
    rintro y ⟨hyX, hyO₀, hyV⟩
    have hyMem : (⟨y, ⟨hyX, hyV⟩⟩ : ↥(X ∩ V)) ∈ Subtype.val ⁻¹' O₀ := hyO₀
    rw [hO₀eq] at hyMem
    have hyBall : h y ∈ Metric.ball u₀ r₀ := hyMem
    have hyXV : y ∈ X ∩ V := ⟨hyX, hyV⟩
    rw [← himg] at hyXV
    obtain ⟨u, huU, rfl⟩ := hyXV
    rw [hleft u huU] at hyBall
    exact ⟨u, Metric.ball_subset_closedBall hyBall, rfl⟩
  have hxO : x ∈ O := by
    refine ⟨?_, hxV⟩
    have hxMem : (⟨x, ⟨hx, hxV⟩⟩ : ↥(X ∩ V)) ∈ {y : ↥(X ∩ V) | h y.val ∈ Metric.ball u₀ r₀} := by
      change h x ∈ Metric.ball u₀ r₀
      rw [hhu₀]
      exact Metric.mem_ball_self hr₀pos
    rw [← hO₀eq] at hxMem
    exact hxMem
  let Ω := O ∩ H ⁻¹' U
  refine ⟨Ω, fun y => φ (H y), hOopen.inter (hUopen.preimage H.continuous), ?_, ?_, ?_, ?_⟩
  · refine ⟨hxO, ?_⟩
    have hxK : x ∈ K := ⟨u₀, Metric.mem_closedBall_self hr₀pos.le, hφu₀⟩
    change H x ∈ U
    rw [hH x hxK, hhu₀]
    exact hu₀U
  · exact hφ_cont.comp H.continuous.continuousOn (fun y hy => hy.2)
  · intro y hy
    exact (hg_ok (H y) hy.2).2
  · rintro y ⟨hyX, hyO, _⟩
    dsimp only
    have hyK : y ∈ K := hOX_sub_K ⟨hyX, hyO⟩
    rw [hH y hyK]
    have hyXV : y ∈ X ∩ V := ⟨hyX, hyO.2⟩
    rw [← himg] at hyXV
    obtain ⟨u, huU, rfl⟩ := hyXV
    rw [hleft u huU]

private lemma exists_global_bump_step {n : ℕ} {X Ω : Set (HSpace n)} {r : HSpace n → HSpace n}
    (hΩopen : IsOpen Ω) (hrcont : ContinuousOn r Ω)
    (hrX : ∀ y ∈ Ω, r y ∈ X) (hrfix : ∀ y ∈ X ∩ Ω, r y = y)
    {x : HSpace n} (hx : x ∈ Ω) :
    ∃ (ε : ℝ) (R : C(HSpace n, HSpace n)),
      0 < ε ∧ (∀ y ∈ X, R y = y) ∧ (∀ y ∈ Metric.ball x ε, R y ∈ X) := by
  obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp hΩopen x hx
  let ε := δ / 3
  have hεpos : 0 < ε := by positivity
  have hcb_sub : Metric.closedBall x (2 * ε) ⊆ Ω :=
    (Metric.closedBall_subset_ball (by dsimp [ε]; linarith)).trans hδsub
  let χ : HSpace n → ℝ := fun y => max 0 (min 1 (2 - dist y x / ε))
  have hχcont : Continuous χ := by
    refine continuous_const.max (continuous_const.min (continuous_const.sub ?_))
    exact (continuous_id.dist continuous_const).div_const ε
  let Rfun : HSpace n → HSpace n :=
    fun y => if y ∈ Ω then (1 - χ y) • y + χ y • r y else y
  have hχ0 : ∀ y, y ∉ Metric.closedBall x (2 * ε) → χ y = 0 := by
    intro y hy
    rw [Metric.mem_closedBall, not_le] at hy
    have hge : 2 ≤ dist y x / ε := by
      rw [le_div_iff₀ hεpos]
      linarith
    have hmin : min 1 (2 - dist y x / ε) ≤ 0 := le_trans (min_le_right _ _) (by linarith)
    exact max_eq_left hmin
  have hχ1 : ∀ y ∈ Metric.ball x ε, χ y = 1 := by
    intro y hy
    rw [Metric.mem_ball] at hy
    have hlt : dist y x / ε < 1 := (div_lt_one hεpos).mpr hy
    have hmin : min 1 (2 - dist y x / ε) = 1 := min_eq_left (by linarith)
    rw [show χ y = max 0 (min 1 (2 - dist y x / ε)) from rfl, hmin]
    norm_num
  have hRcont : Continuous Rfun := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ Ω
    · have hcontOn : ContinuousOn (fun z => (1 - χ z) • z + χ z • r z) Ω :=
        ((continuousOn_const.sub hχcont.continuousOn).smul continuousOn_id).add
          (hχcont.continuousOn.smul hrcont)
      have heq : Rfun =ᶠ[nhds y] (fun z => (1 - χ z) • z + χ z • r z) := by
        filter_upwards [hΩopen.mem_nhds hy] with z hz
        simp [Rfun, hz]
      exact (hcontOn.continuousAt (hΩopen.mem_nhds hy)).congr heq.symm
    · have hyOut : y ∈ (Metric.closedBall x (2 * ε))ᶜ := fun h => hy (hcb_sub h)
      have heq : Rfun =ᶠ[nhds y] id := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hyOut] with z hz
        have hz0 : χ z = 0 := hχ0 z hz
        by_cases hzΩ : z ∈ Ω
        · simp [Rfun, hzΩ, hz0]
        · simp [Rfun, hzΩ]
      exact continuous_id.continuousAt.congr heq.symm
  refine ⟨ε, ⟨Rfun, hRcont⟩, hεpos, ?_, ?_⟩
  · intro y hyX
    change Rfun y = y
    by_cases hyΩ : y ∈ Ω
    · simp only [Rfun, if_pos hyΩ, hrfix y ⟨hyX, hyΩ⟩]
      rw [sub_smul, one_smul, sub_add_cancel]
    · simp [Rfun, hyΩ]
  · intro y hyB
    change Rfun y ∈ X
    have hyΩ : y ∈ Ω := hcb_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hyB))
    simp only [Rfun, if_pos hyΩ, hχ1 y hyB, sub_self, zero_smul, one_smul, zero_add]
    exact hrX y hyΩ

private lemma exists_open_retraction {n d : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) :
    ∃ (W : Set (HSpace n)) (R : C(HSpace n, HSpace n)),
      IsOpen W ∧ X ⊆ W ∧ (∀ x ∈ X, R x = x) ∧ MapsTo R W X := by
  have hcomp : IsCompact X := isCompact_of_projAlg hX.1
  have hloc : ∀ x ∈ X, ∃ (ε : ℝ) (R : C(HSpace n, HSpace n)),
      0 < ε ∧ (∀ y ∈ X, R y = y) ∧ (∀ y ∈ Metric.ball x ε, R y ∈ X) := by
    intro x hx
    obtain ⟨Ω, r, hΩo, hxΩ, hrcont, hrX, hrfix⟩ := exists_local_retraction hX hx
    exact exists_global_bump_step hΩo hrcont hrX hrfix hxΩ
  choose εf Rf hεf hRfix hRball using fun x : X => hloc x.val x.property
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun x : X => Metric.ball x.val (εf x))
    (fun _ => Metric.isOpen_ball) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hεf ⟨x, hx⟩)⟩)
  -- Compose Rf over the list t.toList
  let steps : List (Set (HSpace n) × C(HSpace n, HSpace n)) :=
    t.toList.map fun x => (Metric.ball x.val (εf x), Rf x)
  have hsteps_ok : ∀ p ∈ steps, IsOpen p.1 ∧ (∀ y ∈ X, p.2 y = y) ∧ MapsTo p.2 p.1 X := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨Metric.isOpen_ball, hRfix x, hRball x⟩
  have hcov : X ⊆ ⋃ p ∈ steps, p.1 := by
    intro y hy
    have hy' := ht hy
    rw [Set.mem_iUnion₂] at hy'
    obtain ⟨x, hx, hyB⟩ := hy'
    exact Set.mem_iUnion₂.mpr ⟨(Metric.ball x.val (εf x), Rf x),
      List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩, hyB⟩
  -- Induction on any list of (V_i, R_i) to build (W, R) with W ⊇ ⋃ V_i ∩ X!
  suffices hbuild : ∀ L : List (Set (HSpace n) × C(HSpace n, HSpace n)),
      (∀ p ∈ L, IsOpen p.1 ∧ (∀ y ∈ X, p.2 y = y) ∧ MapsTo p.2 p.1 X) →
      ∃ (W : Set (HSpace n)) (R : C(HSpace n, HSpace n)),
        IsOpen W ∧ (X ∩ ⋃ p ∈ L, p.1) ⊆ W ∧ (∀ x ∈ X, R x = x) ∧ MapsTo R W X by
    obtain ⟨W, R, hWo, hsub, hfix, hmaps⟩ := hbuild steps hsteps_ok
    exact ⟨W, R, hWo, fun x hx => hsub ⟨hx, hcov hx⟩, hfix, hmaps⟩
  intro L
  induction L with
  | nil =>
    intro _
    refine ⟨∅, ContinuousMap.id _, isOpen_empty, by simp, fun _ _ => rfl, by simp [MapsTo]⟩
  | cons p L' ih =>
    intro hL
    obtain ⟨hpo, hpfix, hpmaps⟩ := hL p List.mem_cons_self
    obtain ⟨W', R', hW'o, hW'sub, hR'fix, hR'maps⟩ :=
      ih (fun q hq => hL q (List.mem_cons_of_mem p hq))
    let W := p.1 ∪ p.2 ⁻¹' W'
    let R := R'.comp p.2
    refine ⟨W, R, hpo.union (hW'o.preimage p.2.continuous), ?_, ?_, ?_⟩
    · rintro x ⟨hxX, hxU⟩
      simp only [List.mem_cons, Set.mem_iUnion, exists_prop] at hxU
      rcases hxU with ⟨q, rfl | hq, hxq⟩
      · exact Or.inl hxq
      · right
        change p.2 x ∈ W'
        rw [hpfix x hxX]
        exact hW'sub ⟨hxX, Set.mem_iUnion₂.mpr ⟨q, hq, hxq⟩⟩
    · intro x hxX
      change R' (p.2 x) = x
      rw [hpfix x hxX, hR'fix x hxX]
    · intro y hy
      rcases hy with hyp | hyW'
      · change R' (p.2 y) ∈ X
        have hpy : p.2 y ∈ X := hpmaps hyp
        rw [hR'fix (p.2 y) hpy]
        exact hpy
      · exact hR'maps hyW'

/- Section E: Finite-Dimensionality of Homology X and Countable Cohomology Representatives -/

private lemma finite_homology_smoothProj {n d : ℕ} {X : Set (HSpace n)}
    (h_bd2 : ∀ (j : ℕ) (c : Chain (j + 2) (HSpace n)), IsCycle (boundary (j + 1) c))
    (h_subdiv : ∀ (j : ℕ) (Y : Set (HSpace n)) (U : Bool → Set (HSpace n)),
      (∀ i, IsOpen (U i)) → (Y ⊆ ⋃ i, U i) →
      ∀ c : Chain (j + 1) (HSpace n), ChainIn Y c → IsCycle c →
      ∃ (w : Bool → Chain (j + 1) (HSpace n)),
        (∀ i, ChainIn (Y ∩ U i) (w i)) ∧ IsCycle (∑ i, w i) ∧
        ∃ u : Chain (j + 2) (HSpace n), ChainIn Y u ∧ boundary (j + 1) u = c - ∑ i, w i)
    (hX : SmoothProj n d X) (k : ℕ) :
    Module.Finite ℚ (Homology X k) := by
  obtain ⟨W, R, hWo, hXW, hRfix, hRmaps⟩ := exists_open_retraction hX
  have hcomp : IsCompact X := isCompact_of_projAlg hX.1
  have hball : ∀ x : X, ∃ r : ℝ, 0 < r ∧ Metric.ball x.val r ⊆ W :=
    fun x => Metric.isOpen_iff.mp hWo x.val (hXW x.property)
  choose rf hrfpos hrfsub using hball
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun x : X => Metric.ball x.val (rf x))
    (fun _ => Metric.isOpen_ball) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrfpos ⟨x, hx⟩)⟩)
  let L : List (Set (HSpace n)) := t.toList.map fun x => Metric.ball x.val (rf x)
  have hL : ∀ B ∈ L, IsOpen B ∧ Convex ℝ B := by
    intro B hB
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hB
    exact ⟨Metric.isOpen_ball, convex_ball x.val (rf x)⟩
  have hXU : X ⊆ ⋃ B ∈ L, B := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact Set.mem_iUnion₂.mpr ⟨Metric.ball y.val (rf y),
      List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hy, rfl⟩, hxy⟩
  have hUW : (⋃ B ∈ L, B) ⊆ W := by
    intro y hy
    obtain ⟨B, hB, hyB⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hB
    exact hrfsub x hyB
  have _ : Module.Finite ℚ (Homology (⋃ B ∈ L, B) k) :=
    finite_homology_list_convex h_bd2 h_subdiv L hL k
  exact finite_homology_of_retract hXU R (hRmaps.mono_left hUW) hRfix k

private lemma finiteDimensional_cycle_evals {n : ℕ} {X : Set (HSpace n)}
    (j : ℕ) [Module.Finite ℚ (Homology X j)]
    (T : Type) (L : T → Chain j (HSpace n) →ₗ[ℚ] ℂ)
    (hL : ∀ t b, ChainIn X b → L t (boundary j b) = 0) :
    FiniteDimensional ℂ (Submodule.span ℂ
      {v : T → ℂ | ∃ a : Chain j (HSpace n), ChainIn X a ∧
        IsCycle a ∧ ∀ t, v t = L t a}) := by
  let evCycle : cycleSub X j →ₗ[ℚ] (T → ℂ) :=
    { toFun := fun c t => L t c.val
      map_add' := fun c₁ c₂ => by
        funext t
        exact (L t).map_add c₁.val c₂.val
      map_smul' := fun q c => by
        funext t
        exact (L t).map_smul q c.val }
  let evHom : Homology X j →ₗ[ℚ] (T → ℂ) :=
    Submodule.liftQ (bdInCycle X j) evCycle (by
      intro c hc
      rw [LinearMap.mem_ker]
      funext t
      obtain ⟨b, hbX, hbc⟩ := hc
      change boundary j b = c.val at hbc
      change L t c.val = 0
      rw [← hbc]
      exact hL t b hbX)
  let b := Module.finBasis ℚ (Homology X j)
  let S : Set (T → ℂ) := Set.range fun i => evHom (b i)
  have hSfin : FiniteDimensional ℂ (Submodule.span ℂ S) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hsub : Submodule.span ℂ
      {v : T → ℂ | ∃ a : Chain j (HSpace n), ChainIn X a ∧
        IsCycle a ∧ ∀ t, v t = L t a} ≤ Submodule.span ℂ S := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨a, haX, haCyc, hv⟩
    let u : Homology X j := Submodule.Quotient.mk ⟨a, haX, haCyc⟩
    have hv_eq : v = evHom u := by
      funext t
      exact hv t
    have hu_eq : u = ∑ i, b.repr u i • b i := (b.sum_repr u).symm
    have hsum : evHom u = ∑ i, ((b.repr u i : ℚ) : ℂ) • evHom (b i) := by
      conv_lhs => rw [hu_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      funext t
      exact Rat.smul_def (b.repr u i) (evHom (b i) t)
    rw [hv_eq, hsum]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact Submodule.finiteDimensional_of_le hsub

end OMA.HodgeCountablePart2

theorem OMA.solution :
    OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro n d X hX j T L hL
  have _ : Module.Finite ℚ (OMA.HodgeCountablePart2.Homology X j) :=
    OMA.HodgeCountablePart2.finite_homology_smoothProj
      (fun k c => HodgeBarycentricSub2.isCycle_boundary c)
      (fun k Y U hUo hUc c hcY hcCyc =>
        HodgeBarycentricSub2.subdivide_cycle_open_cover (OMA.S_wp_hodge_conjecture.HSpace n) k
          Bool Y U hUo (fun x hx => Set.mem_iUnion.mp (hUc hx)) c hcY hcCyc)
      hX j
  exact OMA.HodgeCountablePart2.finiteDimensional_cycle_evals j T L hL
