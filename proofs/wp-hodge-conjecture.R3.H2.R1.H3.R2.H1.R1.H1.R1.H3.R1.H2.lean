import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1_H3_R1
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-
Square-zero boundary identity `∂ ∘ ∂ = 0` and barycentric subdivision of singular
cycles relative to a finite open cover of a carrier `X ⊆ E` (Hatcher, Algebraic
Topology, §2.1, Proposition 2.21): for every topological space `E`, degree `j`,
finite open cover `{U i}` of `X`, and singular `(j + 1)`-cycle `c` supported in `X`,
iterated affine barycentric subdivision `sd^N` shrinks simplex diameters below a
Lebesgue number on the compact standard simplex `Δ^{j+1}`, producing chains `w i`
supported in `X ∩ U i` whose sum is a cycle homologous to `c` inside `X`.
This resolves `wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H1.R1.H3.R1.H2`.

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

theorem OMA.solution :
    OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1_H3_R1.H2 := by
  intro E _ j
  exact ⟨HodgeBarycentricSub2.isCycle_boundary,
    HodgeBarycentricSub2.subdivide_cycle_open_cover E j⟩
