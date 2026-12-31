import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R2_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-
# Reduction Erdos128.erdos_128.R3.H1.R1.H2.R1.H1.R2.H1.R1.H1.R1

Strengthens the balanced sub-Petersen 3-colorable core
(`Erdos128.erdos_128.R3.H1.R1.H2.R1.H1.R2.H1.R1.H1`, where `n/4 ≤ |C₂| ≤ |C₁| ≤ |C₀| ≤ 3n/8`
and `3n^2/25 < e(G) ≤ 3n^2/20`) by proving three unconditional all-finite-n theorems directly
in Lean 4:

1. **Self-weighted bipartite degree-square upper bound (`bipartite_deg_sq_upper`)**:
   For any disjoint independent sets `A, X` with `2 ∣ n`, `2|A| < n`, `n ≤ 2(|A| + |X|)`,
   letting `m = e(A, X)`, `D₂ = ∑ y ∈ X, d_A(y)^2`, `r₁ = n/2 - |A|`, `r₂ = |X| - r₁`:
   - `m ≤ r₂ * |A| → n^2 * (|A| * |X| - m) + 50 * r₁ * D₂ < 50 * r₁ * |A| * m`,
   - `r₂ * |A| ≤ m → n^2 * m + 50 * r₂ * D₂ < 50 * m^2`.
   In normalized variables this caps every directed bipartite degree variance:
   `Var(A, X) < (|A|/n - m/(n|X|)) * (m/n^2 - |X| / (25 * (n - 2|A|)))`.

2. **Full 3-class `S₂` neighborhood bounds and 6-direction bipartite variance bounds**
   transferred to all three color classes `C₀, C₁, C₂` and all six ordered pairs `(Cᵢ, Cⱼ)`.

3. **Unconditional zero-regularity stability refutation of `3n^2/25 < e(G) ≤ 6001 n^2 / 50000`
   (`density_lower_bound_6001_50000`)**:
   Strictly breaks the `3n^2/25` bipartite-completion barrier on the balanced sub-Petersen
   core, proving `6001 * n^2 < 50000 * G.edgeSet.ncard` for every finite graph `G` in
   `R2.H1.R1.H1` without any regularity assumptions. The proof combines the 6-direction
   `bipartite_deg_sq_upper` variance bounds, a pure-`ℚ` weighted Cauchy-Schwarz bound on
   `Var(S_X)`, a unified 4-regime second-order Taylor envelope for `S₂(v)` eliminating all
   `O(√ε)` terms, and linear elimination of the degree covariance summed across `C₀, C₁, C₂`.

Splits the remaining density window `(6001 n^2 / 50000, 3 n^2 / 20]` at `8 * e(G) ≤ n^2`:
- H1: Lower balanced sub-Petersen band (`6001 * n^2 < 50000 * e(G)` and `8 * e(G) ≤ n^2`),
  equipped with `S₂` on all 3 classes and `bipartite_deg_sq_upper` in all 6 directions.
- H2: Upper balanced sub-Petersen band (`n^2 < 8 * e(G)` and `20 * e(G) ≤ 3 * n^2`),
  equipped with `S₂` on all 3 classes and `bipartite_deg_sq_upper` in all 6 directions.
-/

-- Reduction Erdos128.erdos_128.R3.H1.R1.H2.R1.H1.R2.H1.R1.H1.R1 of step Erdos128.erdos_128.R3.H1.R1.H2.R1.H1.R2.H1.R1.H1

namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R2_H1_R1

/-- Lower balanced sub-Petersen core (`6001 * n^2 < 50000 * e(G)` and `8 * e(G) ≤ n^2`),
    with full 3-class `S₂` bounds and 6-direction `bipartite_deg_sq_upper` bounds. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  let n := Fintype.card V; let N := G.neighborSet; let e := G.edgeSet.ncard
  let d := fun (A : Finset V) u => (A.filter (G.Adj u)).card
  let cn := fun u v => (univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card
  G.CliqueFree 3 → 4 ∣ n →
  (¬∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u+1=φ v ∨ φ v+1=φ u) →
  (¬∃ φ : V → Fin 8, ∀ u v, G.Adj u v → φ v-φ u=3 ∨ φ v-φ u=4 ∨ φ v-φ u=5) →
  6001*n^2 < 50000*e → 8*e ≤ n^2 →
  (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*n) →
  (∃ C₀ C₁ C₂ : Finset V,
    Disjoint C₀ C₁ ∧ Disjoint C₀ C₂ ∧ Disjoint C₁ C₂ ∧ C₀ ∪ C₁ ∪ C₂ = univ ∧
    G.IsIndepSet (C₀ : Set V) ∧ G.IsIndepSet (C₁ : Set V) ∧ G.IsIndepSet (C₂ : Set V) ∧
    let Q := fun A B C => ∑ x ∈ A, d B x * d C x
    let P := fun (A B C : Finset V) =>
      let eBC := ∑ u ∈ B, d C u; let r := n/2-A.card
      A.card*n^4 < 625*(n-2*B.card)*(n-2*C.card)*Q A B C ∧
      Q B A C + Q C A B ≤ A.card*eBC ∧
      4*(Q A B C)^2 ≤ (B.card*C.card-eBC)*(∑ v ∈ A, ∑ x ∈ A, cn v x^2) ∧
      (∀ v ∈ A, let dv := d univ v; let sx := ∑ x ∈ A, cn v x; let sx2 := ∑ x ∈ A, cn v x^2
        let r1 := A.card+dv-n/2; let r2 := n/2-dv
        n ≤ 2*(A.card+dv) → (r1*dv ≤ sx → n^2*sx+50*r1*sx2 < 50*sx^2) ∧
          (sx ≤ r1*dv → n^2*(A.card*dv-sx)+50*r2*sx2 < 50*r2*dv*sx)) ∧
      (∀ X, (X = B ∨ X = C) → let m := ∑ y ∈ X, d A y; let D := ∑ y ∈ X, d A y^2; let r2 := X.card-r
        X.card*n^2 < 25*(n-2*A.card)*m ∧
        (m ≤ r2*A.card → n^2*(A.card*X.card-m)+50*r*D < 50*r*A.card*m) ∧
        (r2*A.card ≤ m → n^2*m+50*r2*D < 50*m^2))
    C₂.card ≤ C₁.card ∧ C₁.card ≤ C₀.card ∧ 8*C₀.card ≤ 3*n ∧ n ≤ 4*C₂.card ∧
    P C₀ C₁ C₂ ∧ P C₁ C₀ C₂ ∧ P C₂ C₀ C₁) →
  (∃ x y : V, x ≠ y ∧ n ≤ 2*(N x ∪ N y).ncard ∧ 8*n^2 < 25*(n - 2*(N x ∩ N y).ncard)^2) →
  ∃ S : Set V, 2*S.ncard + 1 ≥ n ∧ 50*(G.induce S).edgeSet.ncard ≤ n^2

/-- Upper balanced sub-Petersen core (`n^2 < 8 * e(G)` and `20 * e(G) ≤ 3 * n^2`),
    with full 3-class `S₂` bounds and 6-direction `bipartite_deg_sq_upper` bounds. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  let n := Fintype.card V; let N := G.neighborSet; let e := G.edgeSet.ncard
  let d := fun (A : Finset V) u => (A.filter (G.Adj u)).card
  let cn := fun u v => (univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card
  G.CliqueFree 3 → 4 ∣ n →
  (¬∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u+1=φ v ∨ φ v+1=φ u) →
  (¬∃ φ : V → Fin 8, ∀ u v, G.Adj u v → φ v-φ u=3 ∨ φ v-φ u=4 ∨ φ v-φ u=5) →
  n^2 < 8*e → 20*e ≤ 3*n^2 →
  (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*n) →
  (∃ C₀ C₁ C₂ : Finset V,
    Disjoint C₀ C₁ ∧ Disjoint C₀ C₂ ∧ Disjoint C₁ C₂ ∧ C₀ ∪ C₁ ∪ C₂ = univ ∧
    G.IsIndepSet (C₀ : Set V) ∧ G.IsIndepSet (C₁ : Set V) ∧ G.IsIndepSet (C₂ : Set V) ∧
    let Q := fun A B C => ∑ x ∈ A, d B x * d C x
    let P := fun (A B C : Finset V) =>
      let eBC := ∑ u ∈ B, d C u; let r := n/2-A.card
      A.card*n^4 < 625*(n-2*B.card)*(n-2*C.card)*Q A B C ∧
      Q B A C + Q C A B ≤ A.card*eBC ∧
      4*(Q A B C)^2 ≤ (B.card*C.card-eBC)*(∑ v ∈ A, ∑ x ∈ A, cn v x^2) ∧
      (∀ v ∈ A, let dv := d univ v; let sx := ∑ x ∈ A, cn v x; let sx2 := ∑ x ∈ A, cn v x^2
        let r1 := A.card+dv-n/2; let r2 := n/2-dv
        n ≤ 2*(A.card+dv) → (r1*dv ≤ sx → n^2*sx+50*r1*sx2 < 50*sx^2) ∧
          (sx ≤ r1*dv → n^2*(A.card*dv-sx)+50*r2*sx2 < 50*r2*dv*sx)) ∧
      (∀ X, (X = B ∨ X = C) → let m := ∑ y ∈ X, d A y; let D := ∑ y ∈ X, d A y^2; let r2 := X.card-r
        X.card*n^2 < 25*(n-2*A.card)*m ∧
        (m ≤ r2*A.card → n^2*(A.card*X.card-m)+50*r*D < 50*r*A.card*m) ∧
        (r2*A.card ≤ m → n^2*m+50*r2*D < 50*m^2))
    C₂.card ≤ C₁.card ∧ C₁.card ≤ C₀.card ∧ 8*C₀.card ≤ 3*n ∧ n ≤ 4*C₂.card ∧
    P C₀ C₁ C₂ ∧ P C₁ C₀ C₂ ∧ P C₂ C₀ C₁) →
  (∃ x y : V, x ≠ y ∧ n ≤ 2*(N x ∪ N y).ncard ∧ 8*n^2 < 25*(n - 2*(N x ∩ N y).ncard)^2) →
  ∃ S : Set V, 2*S.ncard + 1 ≥ n ∧ 50*(G.induce S).edgeSet.ncard ≤ n^2

section Helpers

/-- Triangle-freeness excludes three mutually adjacent vertices. -/
lemma not_adj_of_cf3 {V : Type} {G : SimpleGraph V} (hTF : G.CliqueFree 3)
    {u v w : V} (h1 : G.Adj u v) (h2 : G.Adj v w) (h3 : G.Adj u w) : False := by
  have hcl : G.IsNClique 3 ({u, v, w} : Finset V) := by
    refine ⟨?_, ?_⟩
    · simp only [SimpleGraph.isClique_iff, Set.Pairwise, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hab
      · exact absurd rfl hab
      · exact h1
      · exact h3
      · exact h1.symm
      · exact absurd rfl hab
      · exact h2
      · exact h3.symm
      · exact h2.symm
      · exact absurd rfl hab
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [G.ne_of_adj h2]
      · simp [G.ne_of_adj h1, G.ne_of_adj h3]
  exact hTF {u, v, w} hcl

/-- Symmetry of bipartite edge counts between two finite vertex sets. -/
lemma sum_deg_symm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    ∑ u ∈ A, (B.filter (G.Adj u)).card = ∑ v ∈ B, (A.filter (G.Adj v)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : G.Adj u v
  · simp [h, (G.adj_comm _ _).mp h]
  · have h' : ¬ G.Adj v u := fun hv => h ((G.adj_comm _ _).mp hv)
    simp [h, h']

/-- In a 3-partition into independent sets `C₀, C₁, C₂`, total edges equal `e₀₁ + e₀₂ + e₁₂`. -/
lemma edgeSet_ncard_eq_sum_three {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₀ C₁ C₂ : Finset V}
    (hd01 : Disjoint C₀ C₁) (hd02 : Disjoint C₀ C₂) (hd12 : Disjoint C₁ C₂)
    (huniv : C₀ ∪ C₁ ∪ C₂ = Finset.univ)
    (hI0 : ∀ x ∈ C₀, ∀ y ∈ C₀, ¬ G.Adj x y)
    (hI1 : ∀ x ∈ C₁, ∀ y ∈ C₁, ¬ G.Adj x y)
    (hI2 : ∀ x ∈ C₂, ∀ y ∈ C₂, ¬ G.Adj x y) :
    G.edgeSet.ncard =
      (∑ u ∈ C₀, (C₁.filter (G.Adj u)).card) +
      (∑ u ∈ C₀, (C₂.filter (G.Adj u)).card) +
      (∑ u ∈ C₁, (C₂.filter (G.Adj u)).card) := by
  have h2e : ∑ v : V, G.degree v = 2 * G.edgeSet.ncard := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    have h2 : G.edgeFinset.card = G.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    omega
  have hdeg_eq : ∀ v : V, G.degree v = (Finset.univ.filter (G.Adj v)).card := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have hsplit : ∀ v : V, (Finset.univ.filter (G.Adj v)).card =
      (C₀.filter (G.Adj v)).card + (C₁.filter (G.Adj v)).card + (C₂.filter (G.Adj v)).card := by
    intro v
    have h1 : Disjoint (C₀.filter (G.Adj v)) (C₁.filter (G.Adj v)) :=
      hd01.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have h2 : Disjoint ((C₀ ∪ C₁).filter (G.Adj v)) (C₂.filter (G.Adj v)) :=
      (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← huniv, Finset.filter_union, Finset.card_union_of_disjoint h2,
      Finset.filter_union, Finset.card_union_of_disjoint h1]
  have hzero : ∀ (A : Finset V), (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) →
      ∑ u ∈ A, (A.filter (G.Adj u)).card = 0 := by
    intro A hIA
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun w hw => hIA u hu w hw
  have hsum_univ : ∑ v : V, G.degree v =
      (∑ u ∈ C₀, G.degree u) + (∑ u ∈ C₁, G.degree u) + (∑ u ∈ C₂, G.degree u) := by
    rw [← huniv, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      Finset.sum_union hd01]
  have hC0 : ∑ u ∈ C₀, G.degree u =
      (∑ u ∈ C₀, (C₁.filter (G.Adj u)).card) + (∑ u ∈ C₀, (C₂.filter (G.Adj u)).card) := by
    simp_rw [hdeg_eq, hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hzero C₀ hI0, zero_add]
  have hC1 : ∑ u ∈ C₁, G.degree u =
      (∑ u ∈ C₁, (C₀.filter (G.Adj u)).card) + (∑ u ∈ C₁, (C₂.filter (G.Adj u)).card) := by
    simp_rw [hdeg_eq, hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hzero C₁ hI1, add_zero]
  have hC2 : ∑ u ∈ C₂, G.degree u =
      (∑ u ∈ C₂, (C₀.filter (G.Adj u)).card) + (∑ u ∈ C₂, (C₁.filter (G.Adj u)).card) := by
    simp_rw [hdeg_eq, hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hzero C₂ hI2, add_zero]
  have hs10 := sum_deg_symm G C₀ C₁
  have hs20 := sum_deg_symm G C₀ C₂
  have hs21 := sum_deg_symm G C₁ C₂
  omega

/-- Self-weighted bipartite completion bound: for disjoint independent sets `A, X` with
    `2 ∣ n`, `2 * |A| < n`, and `n ≤ 2 * (|A| + |X|)` in a sparse-half counterexample,
    both the uniform bipartite lower bound and the two-branch degree-square upper bounds hold. -/
lemma bipartite_deg_sq_upper {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : 2 ∣ Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    {A X : Finset V} (hdisj : Disjoint A X)
    (hIA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hIX : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y)
    (h2A : 2 * A.card < Fintype.card V)
    (hcov : Fintype.card V ≤ 2 * (A.card + X.card)) :
    let n := Fintype.card V
    let m := ∑ y ∈ X, (A.filter (G.Adj y)).card
    let D2 := ∑ y ∈ X, (A.filter (G.Adj y)).card ^ 2
    let r1 := n / 2 - A.card
    let r2 := X.card - r1
    X.card * n ^ 2 < 25 * (n - 2 * A.card) * m ∧
    (m ≤ r2 * A.card → n ^ 2 * (A.card * X.card - m) + 50 * r1 * D2 < 50 * r1 * A.card * m) ∧
    (r2 * A.card ≤ m → n ^ 2 * m + 50 * r2 * D2 < 50 * m ^ 2) := by
  set n := Fintype.card V
  let f : V → ℕ := fun y => (A.filter (G.Adj y)).card
  set m := ∑ y ∈ X, f y
  set D2 := ∑ y ∈ X, f y ^ 2
  set r1 := n / 2 - A.card
  set r2 := X.card - r1
  have hr1_pos : 0 < r1 := by omega
  have hr1_le : r1 ≤ X.card := by omega
  have hr12 : r1 + r2 = X.card := by omega
  have hf_le : ∀ y ∈ X, f y ≤ A.card := fun y _ => Finset.card_le_card (Finset.filter_subset _ _)
  have hT_edge : ∀ T ⊆ X, T.card = r1 → n ^ 2 < 50 * ∑ y ∈ T, f y := by
    intro T hTX hTcard
    have hdT : Disjoint A T := hdisj.mono_right hTX
    have hIT : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y := fun x hx y hy => hIX x (hTX hx) y (hTX hy)
    have hcard : 2 * ((A ∪ T : Finset V) : Set V).ncard + 1 ≥ n := by
      rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdT, hTcard]
      omega
    have hlt := hH ((A ∪ T : Finset V) : Set V) hcard
    rw [induce_edgeSet_ncard_bipartite G hdT hIA hIT] at hlt
    exact hlt
  have hunif : X.card * n ^ 2 < 25 * (n - 2 * A.card) * m := by
    obtain ⟨T, hTX, hTcard, hle⟩ := box_weighted_subset_le X f (fun _ => r1) hr1_pos hr1_le
      (fun _ _ => hr1_le) (by rw [Finset.sum_const, smul_eq_mul]; ring)
    have hlt := hT_edge T hTX hTcard
    have hsum : ∑ y ∈ X, r1 * f y = r1 * m := by rw [← Finset.mul_sum]
    have h2r1 : 2 * r1 = n - 2 * A.card := by omega
    rw [hsum] at hle
    have hXpos : 0 < X.card := by omega
    nlinarith
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this, mul_zero] at hunif
    omega
  have hm_le : m ≤ A.card * X.card := by
    calc m = ∑ y ∈ X, f y := rfl
      _ ≤ ∑ _y ∈ X, A.card := Finset.sum_le_sum hf_le
      _ = A.card * X.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  refine ⟨hunif, ?_, ?_⟩
  · intro hcase1
    have hcase1' : m ≤ r2 * A.card := hcase1
    let c : V → ℕ := fun y => r1 * (A.card - f y)
    set D := A.card * X.card - m
    have hc_le : ∀ y ∈ X, c y ≤ D := by
      intro y hy
      dsimp only [c]
      have hfy : f y ≤ A.card := hf_le y hy
      have h1 : r1 * (A.card - f y) ≤ r1 * A.card := Nat.mul_le_mul_left r1 (Nat.sub_le _ _)
      have h2 : r1 * A.card + m ≤ A.card * X.card := by
        have : r1 * A.card + r2 * A.card = A.card * X.card := by
          rw [← add_mul, hr12, mul_comm]
        omega
      omega
    have hc_sum : ∑ y ∈ X, c y = r1 * D := by
      have h1 : ∑ y ∈ X, (A.card - f y) = D := by
        have hadd : ∑ y ∈ X, (A.card - f y) + m = A.card * X.card := by
          calc ∑ y ∈ X, (A.card - f y) + ∑ y ∈ X, f y
              = ∑ y ∈ X, (A.card - f y + f y) := (Finset.sum_add_distrib).symm
            _ = ∑ _y ∈ X, A.card := Finset.sum_congr rfl (fun y hy => Nat.sub_add_cancel (hf_le y hy))
            _ = A.card * X.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        omega
      simp only [c, ← Finset.mul_sum, h1]
    obtain ⟨T, hTX, hTcard, hle⟩ := box_weighted_subset_le X f c hr1_pos hr1_le hc_le hc_sum
    have hlt := hT_edge T hTX hTcard
    have hDpos : 0 < D := by
      have hApos : 0 < A.card := by
        by_contra hA0
        have : A.card = 0 := by omega
        rw [this, zero_mul] at hm_le
        omega
      have : r1 * A.card ≤ D := by
        have h1 : r1 * A.card + r2 * A.card = A.card * X.card := by
          rw [← add_mul, hr12, mul_comm]
        dsimp only [D]
        omega
      nlinarith
    have hrhs : ∑ y ∈ X, c y * f y + r1 * D2 = r1 * A.card * m := by
      have hpt : ∀ y ∈ X, c y * f y + r1 * f y ^ 2 = r1 * A.card * f y := by
        intro y hy
        have hfy : f y ≤ A.card := hf_le y hy
        dsimp only [c]
        zify [hfy]
        ring
      calc ∑ y ∈ X, c y * f y + r1 * D2
          = ∑ y ∈ X, c y * f y + ∑ y ∈ X, r1 * f y ^ 2 := by rw [← Finset.mul_sum]
        _ = ∑ y ∈ X, (c y * f y + r1 * f y ^ 2) := (Finset.sum_add_distrib).symm
        _ = ∑ y ∈ X, r1 * A.card * f y := Finset.sum_congr rfl hpt
        _ = r1 * A.card * m := by rw [← Finset.mul_sum]
    have hmul : n ^ 2 * D < 50 * (D * ∑ y ∈ T, f y) := by
      have := Nat.mul_lt_mul_of_pos_right hlt hDpos
      linarith
    nlinarith
  · intro hcase2
    let c : V → ℕ := fun y => m - r2 * f y
    have hrf_le : ∀ y ∈ X, r2 * f y ≤ m := fun y hy =>
      le_trans (Nat.mul_le_mul_left r2 (hf_le y hy)) hcase2
    have hc_le : ∀ y ∈ X, c y ≤ m := fun _ _ => Nat.sub_le _ _
    have hc_sum : ∑ y ∈ X, c y = r1 * m := by
      have hadd : ∑ y ∈ X, c y + r2 * m = X.card * m := by
        calc ∑ y ∈ X, (m - r2 * f y) + r2 * ∑ y ∈ X, f y
            = ∑ y ∈ X, (m - r2 * f y) + ∑ y ∈ X, r2 * f y := by rw [Finset.mul_sum]
          _ = ∑ y ∈ X, (m - r2 * f y + r2 * f y) := (Finset.sum_add_distrib).symm
          _ = ∑ _y ∈ X, m := Finset.sum_congr rfl (fun y hy => Nat.sub_add_cancel (hrf_le y hy))
          _ = X.card * m := by rw [Finset.sum_const, smul_eq_mul]
      have hsplit : r1 * m + r2 * m = X.card * m := by rw [← add_mul, hr12]
      omega
    obtain ⟨T, hTX, hTcard, hle⟩ := box_weighted_subset_le X f c hr1_pos hr1_le hc_le hc_sum
    have hlt := hT_edge T hTX hTcard
    have hrhs : ∑ y ∈ X, c y * f y + r2 * D2 = m ^ 2 := by
      have hpt : ∀ y ∈ X, c y * f y + r2 * f y ^ 2 = m * f y := by
        intro y hy
        have h1 : r2 * f y ≤ m := hrf_le y hy
        dsimp only [c]
        zify [h1]
        ring
      calc ∑ y ∈ X, c y * f y + r2 * D2
          = ∑ y ∈ X, c y * f y + ∑ y ∈ X, r2 * f y ^ 2 := by rw [← Finset.mul_sum]
        _ = ∑ y ∈ X, (c y * f y + r2 * f y ^ 2) := (Finset.sum_add_distrib).symm
        _ = ∑ y ∈ X, m * f y := Finset.sum_congr rfl hpt
        _ = m ^ 2 := by rw [← Finset.mul_sum, sq]
    have hmul : n ^ 2 * m < 50 * (m * ∑ y ∈ T, f y) := by
      have := Nat.mul_lt_mul_of_pos_right hlt hm_pos
      linarith
    nlinarith

/-- Step 1 (Part-size and edge-density pinching in `ℚ`): when `e ≤ 6001/50000`, all three
    normalized part sizes lie in `[3331/10000, 33345/100000]`, all three normalized bipartite
    edge counts lie in `[39958/1000000, 40062/1000000]`, and the sum of all six directed
    bipartite excesses is at most `822/10000000`. -/
lemma part_edge_box_bounds {a b c e01 e02 e12 : ℚ}
    (hsum : a + b + c = 1) (hcb : c ≤ b) (hba : b ≤ a)
    (ha_hi : a ≤ 3 / 8) (_hc_lo : 1 / 4 ≤ c)
    (he01 : b < 25 * (1 - 2 * a) * e01)
    (he02 : c < 25 * (1 - 2 * a) * e02)
    (he12 : c < 25 * (1 - 2 * b) * e12)
    (he_le : e01 + e02 + e12 ≤ 6001 / 50000) :
    (3331 / 10000 : ℚ) ≤ c ∧ a ≤ 33345 / 100000 ∧
    (39958 / 1000000 : ℚ) ≤ e01 ∧ e01 ≤ 40062 / 1000000 ∧
    (39958 / 1000000 : ℚ) ≤ e02 ∧ e02 ≤ 40062 / 1000000 ∧
    (39958 / 1000000 : ℚ) ≤ e12 ∧ e12 ≤ 40062 / 1000000 ∧
    (e01 - b / (25 * (1 - 2 * a))) + (e02 - c / (25 * (1 - 2 * a))) +
    (e12 - c / (25 * (1 - 2 * b))) + (e01 - a / (25 * (1 - 2 * b))) +
    (e02 - a / (25 * (1 - 2 * c))) + (e12 - b / (25 * (1 - 2 * c))) ≤ 822 / 10000000 := by
  set x : ℚ := a - 1 / 3
  set y : ℚ := b - 1 / 3
  have hx_def : x = a - 1 / 3 := rfl
  have hy_def : y = b - 1 / 3 := rfl
  have h12a : (1 / 4 : ℚ) ≤ 1 - 2 * a := by linarith only [ha_hi]
  have h12b : (1 / 4 : ℚ) ≤ 1 - 2 * b := by linarith only [hba, ha_hi]
  have h12c : (1 / 3 : ℚ) ≤ 1 - 2 * c := by linarith only [hsum, hcb, hba]
  have hx_nn : 0 ≤ x := by linarith only [hx_def, hsum, hcb, hba]
  have hy_lo : -(x / 2) ≤ y := by linarith only [hx_def, hy_def, hsum, hcb]
  have hy_hi : y ≤ x := by linarith only [hx_def, hy_def, hba]
  have hd01 : b / (25 * (1 - 2 * a)) < e01 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hd02 : c / (25 * (1 - 2 * a)) < e02 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hd12 : c / (25 * (1 - 2 * b)) < e12 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  -- Lower bound on (b+c)/(25(1-2a)) + c/(25(1-2b)) - 3/25
  have hgap_id : (b + c) / (25 * (1 - 2 * a)) + c / (25 * (1 - 2 * b)) - 3 / 25 =
      (3 * x / (1 - 2 * a) - (x - y) / (1 - 2 * b)) / 25 := by
    have h1 : 1 - 2 * a ≠ 0 := by linarith only [h12a]
    have h2 : 1 - 2 * b ≠ 0 := by linarith only [h12b]
    have hden : 25 * (1 - 2 * a) * (1 - 2 * b) ≠ 0 := by
      have : 0 < 25 * (1 - 2 * a) * (1 - 2 * b) := by nlinarith only [h12a, h12b]
      exact ne_of_gt this
    refine mul_left_cancel₀ hden ?_
    have hlhs : 25 * (1 - 2 * a) * (1 - 2 * b) *
        ((b + c) / (25 * (1 - 2 * a)) + c / (25 * (1 - 2 * b)) - 3 / 25) =
        (b + c) * (1 - 2 * b) + c * (1 - 2 * a) - 3 * (1 - 2 * a) * (1 - 2 * b) := by
      have ha25 : 25 * (1 - 2 * a) ≠ 0 := by linarith only [h12a]
      have hb25 : 25 * (1 - 2 * b) ≠ 0 := by linarith only [h12b]
      have t1 : 25 * (1 - 2 * a) * (1 - 2 * b) * ((b + c) / (25 * (1 - 2 * a))) =
          (b + c) * (1 - 2 * b) := by
        calc 25 * (1 - 2 * a) * (1 - 2 * b) * ((b + c) / (25 * (1 - 2 * a)))
            = (1 - 2 * b) * (25 * (1 - 2 * a) * ((b + c) / (25 * (1 - 2 * a)))) := by ring
          _ = (1 - 2 * b) * (b + c) := by rw [mul_div_cancel₀ _ ha25]
          _ = (b + c) * (1 - 2 * b) := by ring
      have t2 : 25 * (1 - 2 * a) * (1 - 2 * b) * (c / (25 * (1 - 2 * b))) =
          c * (1 - 2 * a) := by
        calc 25 * (1 - 2 * a) * (1 - 2 * b) * (c / (25 * (1 - 2 * b)))
            = (1 - 2 * a) * (25 * (1 - 2 * b) * (c / (25 * (1 - 2 * b)))) := by ring
          _ = (1 - 2 * a) * c := by rw [mul_div_cancel₀ _ hb25]
          _ = c * (1 - 2 * a) := by ring
      have t3 : 25 * (1 - 2 * a) * (1 - 2 * b) * (3 / 25) =
          3 * (1 - 2 * a) * (1 - 2 * b) := by ring
      rw [mul_sub, mul_add, t1, t2, t3]
    have hrhs : 25 * (1 - 2 * a) * (1 - 2 * b) *
        ((3 * x / (1 - 2 * a) - (x - y) / (1 - 2 * b)) / 25) =
        3 * x * (1 - 2 * b) - (x - y) * (1 - 2 * a) := by
      have t1 : (1 - 2 * a) * (1 - 2 * b) * (3 * x / (1 - 2 * a)) = 3 * x * (1 - 2 * b) := by
        calc (1 - 2 * a) * (1 - 2 * b) * (3 * x / (1 - 2 * a))
            = (1 - 2 * b) * ((1 - 2 * a) * (3 * x / (1 - 2 * a))) := by ring
          _ = (1 - 2 * b) * (3 * x) := by rw [mul_div_cancel₀ _ h1]
          _ = 3 * x * (1 - 2 * b) := by ring
      have t2 : (1 - 2 * a) * (1 - 2 * b) * ((x - y) / (1 - 2 * b)) = (x - y) * (1 - 2 * a) := by
        calc (1 - 2 * a) * (1 - 2 * b) * ((x - y) / (1 - 2 * b))
            = (1 - 2 * a) * ((1 - 2 * b) * ((x - y) / (1 - 2 * b))) := by ring
          _ = (1 - 2 * a) * (x - y) := by rw [mul_div_cancel₀ _ h2]
          _ = (x - y) * (1 - 2 * a) := by ring
      calc 25 * (1 - 2 * a) * (1 - 2 * b) * ((3 * x / (1 - 2 * a) - (x - y) / (1 - 2 * b)) / 25)
          = (1 - 2 * a) * (1 - 2 * b) * (3 * x / (1 - 2 * a) - (x - y) / (1 - 2 * b)) := by ring
        _ = (1 - 2 * a) * (1 - 2 * b) * (3 * x / (1 - 2 * a)) -
            (1 - 2 * a) * (1 - 2 * b) * ((x - y) / (1 - 2 * b)) := by rw [mul_sub]
        _ = 3 * x * (1 - 2 * b) - (x - y) * (1 - 2 * a) := by rw [t1, t2]
    rw [hlhs, hrhs]
    dsimp only [x, y]
    rw [show c = 1 - a - b by linarith only [hsum]]
    ring
  have hgap_ge1 : (2 * x + y) / (25 * (1 - 2 * b)) ≤
      (b + c) / (25 * (1 - 2 * a)) + c / (25 * (1 - 2 * b)) - 3 / 25 := by
    rw [hgap_id]
    have hle : 3 * x / (1 - 2 * b) ≤ 3 * x / (1 - 2 * a) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hsub : (2 * x + y) / (25 * (1 - 2 * b)) =
        (3 * x / (1 - 2 * b) - (x - y) / (1 - 2 * b)) / 25 := by
      have h2 : 1 - 2 * b ≠ 0 := by linarith
      field_simp; ring
    linarith
  have hgap_4 : 4 / 25 * x ≤ (b + c) / (25 * (1 - 2 * a)) + c / (25 * (1 - 2 * b)) - 3 / 25 := by
    have h1 : 1 - 2 * b ≤ 3 / 8 := by linarith only [hsum, hcb, hba, ha_hi]
    have h2 : 4 / 25 * x ≤ (2 * x + y) / (25 * (1 - 2 * b)) := by
      rw [le_div_iff₀ (by linarith only [h12b])]
      nlinarith only [h1, hx_nn, hy_lo]
    linarith only [h2, hgap_ge1]
  have hx_coarse : x ≤ 1 / 8000 := by
    have h1 : (b + c) / (25 * (1 - 2 * a)) + c / (25 * (1 - 2 * b)) < e01 + e02 + e12 := by
      have h2 : (b + c) / (25 * (1 - 2 * a)) = b / (25 * (1 - 2 * a)) + c / (25 * (1 - 2 * a)) := by
        ring
      linarith only [h2, hd01, hd02, hd12]
    linarith only [hgap_4, h1, he_le]
  -- Sharper bound: since x ≤ 1/8000, 1 - 2b ≤ 1/3 + x ≤ 1/3 + 1/8000, so gap ≥ (22/125) * x
  have hgap_22 : 22 / 125 * x ≤ (b + c) / (25 * (1 - 2 * a)) + c / (25 * (1 - 2 * b)) - 3 / 25 := by
    have h1 : 1 - 2 * b ≤ 1 / 3 + x := by linarith only [hy_lo, hy_def]
    have h2 : 22 / 125 * x ≤ (2 * x + y) / (25 * (1 - 2 * b)) := by
      rw [le_div_iff₀ (by linarith only [h12b])]
      nlinarith only [h1, hx_nn, hx_coarse, hy_lo]
    linarith only [h2, hgap_ge1]
  have hf_sum : (e01 - b / (25 * (1 - 2 * a))) + (e02 - c / (25 * (1 - 2 * a))) +
      (e12 - c / (25 * (1 - 2 * b))) + 22 / 125 * x ≤ 1 / 50000 := by
    have h1 : b / (25 * (1 - 2 * a)) + c / (25 * (1 - 2 * a)) = (b + c) / (25 * (1 - 2 * a)) := by
      ring
    linarith only [h1, hgap_22, he_le]
  have hx_tight : x ≤ 1 / 8800 := by linarith only [hf_sum, hd01, hd02, hd12]
  have hc_bound : (3331 / 10000 : ℚ) ≤ c := by linarith only [hsum, hba, hx_tight, hx_def]
  have ha_bound : a ≤ 33345 / 100000 := by linarith only [hx_tight, hx_def]
  have he01_lo : (39958 / 1000000 : ℚ) ≤ e01 := by
    have h1 : (39958 / 1000000 : ℚ) * (25 * (1 - 2 * a)) ≤ b := by
      linarith only [hc_bound, hcb, hx_nn, hx_def]
    have h2 : (39958 / 1000000 : ℚ) ≤ b / (25 * (1 - 2 * a)) := by
      rw [le_div_iff₀ (by linarith only [h12a])]; exact h1
    linarith only [h2, hd01]
  have he02_lo : (39958 / 1000000 : ℚ) ≤ e02 := by
    have h1 : (39958 / 1000000 : ℚ) * (25 * (1 - 2 * a)) ≤ c := by
      linarith only [hc_bound, hx_nn, hx_def]
    have h2 : (39958 / 1000000 : ℚ) ≤ c / (25 * (1 - 2 * a)) := by
      rw [le_div_iff₀ (by linarith only [h12a])]; exact h1
    linarith only [h2, hd02]
  have he12_lo : (39958 / 1000000 : ℚ) ≤ e12 := by
    have h1 : (39958 / 1000000 : ℚ) * (25 * (1 - 2 * b)) ≤ c := by
      linarith only [hc_bound, hy_lo, hy_def, hx_tight]
    have h2 : (39958 / 1000000 : ℚ) ≤ c / (25 * (1 - 2 * b)) := by
      rw [le_div_iff₀ (by linarith only [h12b])]; exact h1
    linarith only [h2, hd12]
  have he01_hi : e01 ≤ 40062 / 1000000 := by
    have h1 : b / (25 * (1 - 2 * a)) ≤ 40042 / 1000000 := by
      rw [div_le_iff₀ (by linarith only [h12a])]; linarith only [hba, hx_tight, hx_def]
    linarith only [h1, hf_sum, hd02, hd12, hx_nn]
  have he02_hi : e02 ≤ 40062 / 1000000 := by
    have h1 : c / (25 * (1 - 2 * a)) ≤ 40042 / 1000000 := by
      rw [div_le_iff₀ (by linarith only [h12a])]; linarith only [hcb, hba, hx_tight, hx_def]
    linarith only [h1, hf_sum, hd01, hd12, hx_nn]
  have he12_hi : e12 ≤ 40062 / 1000000 := by
    have h1 : c / (25 * (1 - 2 * b)) ≤ 40042 / 1000000 := by
      rw [div_le_iff₀ (by linarith only [h12b])]; linarith only [hcb, hba, hx_tight, hx_def]
    linarith only [h1, hf_sum, hd01, hd02, hx_nn]
  -- Backward excess differences: b/(25p) - a/(25q) etc.
  have hdiff_ab : b / (25 * (1 - 2 * a)) - a / (25 * (1 - 2 * b)) ≤
      (a - b) * (1 - 2 * c) / (25 * (1 / 3 - 2 / 8800) ^ 2) := by
    have h1 : b / (25 * (1 - 2 * a)) - a / (25 * (1 - 2 * b)) =
        (a - b) * (1 - 2 * c) / (25 * (1 - 2 * a) * (1 - 2 * b)) := by
      have hden : 25 * (1 - 2 * a) * (1 - 2 * b) ≠ 0 := by
        have : 0 < 25 * (1 - 2 * a) * (1 - 2 * b) := by nlinarith only [h12a, h12b]
        exact ne_of_gt this
      have ha' : 25 * (1 - 2 * a) ≠ 0 := by linarith only [h12a]
      have hb' : 25 * (1 - 2 * b) ≠ 0 := by linarith only [h12b]
      rw [div_sub_div _ _ ha' hb', div_eq_div_iff (mul_ne_zero ha' hb') hden]
      have hc : c = 1 - a - b := by linarith only [hsum]
      rw [hc]; ring
    rw [h1]
    rw [div_le_div_iff₀ (by nlinarith only [h12a, h12b]) (by norm_num)]
    have h1a : 1 / 3 - 2 / 8800 ≤ 1 - 2 * a := by linarith only [hx_tight, hx_def]
    have h1b : 1 / 3 - 2 / 8800 ≤ 1 - 2 * b := by linarith only [hx_tight, hx_def, hba]
    have hden : 25 * (1 / 3 - 2 / 8800 : ℚ) ^ 2 ≤ 25 * (1 - 2 * a) * (1 - 2 * b) := by
      nlinarith only [h1a, h1b]
    exact mul_le_mul_of_nonneg_left hden (by nlinarith only [hba, h12c])
  have hdiff_ac : c / (25 * (1 - 2 * a)) - a / (25 * (1 - 2 * c)) ≤
      (a - c) * (1 - 2 * c) / (25 * (1 / 3 - 2 / 8800) ^ 2) := by
    have h1 : c / (25 * (1 - 2 * a)) - a / (25 * (1 - 2 * c)) =
        (a - c) * (1 - 2 * b) / (25 * (1 - 2 * a) * (1 - 2 * c)) := by
      have hden : 25 * (1 - 2 * a) * (1 - 2 * c) ≠ 0 := by
        have : 0 < 25 * (1 - 2 * a) * (1 - 2 * c) := by nlinarith only [h12a, h12c]
        exact ne_of_gt this
      have ha' : 25 * (1 - 2 * a) ≠ 0 := by linarith only [h12a]
      have hc' : 25 * (1 - 2 * c) ≠ 0 := by linarith only [h12c]
      rw [div_sub_div _ _ ha' hc', div_eq_div_iff (mul_ne_zero ha' hc') hden]
      have hb : b = 1 - a - c := by linarith only [hsum]
      rw [hb]; ring
    rw [h1]
    rw [div_le_div_iff₀ (by nlinarith only [h12a, h12c]) (by norm_num)]
    have hnum : (a - c) * (1 - 2 * b) ≤ (a - c) * (1 - 2 * c) := by nlinarith only [hcb, hba]
    have h1a : 1 / 3 - 2 / 8800 ≤ 1 - 2 * a := by linarith only [hx_tight, hx_def]
    have hden : 25 * (1 / 3 - 2 / 8800 : ℚ) ^ 2 ≤ 25 * (1 - 2 * a) * (1 - 2 * c) := by
      nlinarith only [h1a, h12c]
    exact le_trans (mul_le_mul_of_nonneg_right hnum (by norm_num))
      (mul_le_mul_of_nonneg_left hden (by nlinarith only [hcb, hba, h12c]))
  have hdiff_bc : c / (25 * (1 - 2 * b)) - b / (25 * (1 - 2 * c)) ≤
      (b - c) * (1 - 2 * c) / (25 * (1 / 3 - 2 / 8800) ^ 2) := by
    have h1 : c / (25 * (1 - 2 * b)) - b / (25 * (1 - 2 * c)) =
        (b - c) * (1 - 2 * a) / (25 * (1 - 2 * b) * (1 - 2 * c)) := by
      have hden : 25 * (1 - 2 * b) * (1 - 2 * c) ≠ 0 := by
        have : 0 < 25 * (1 - 2 * b) * (1 - 2 * c) := by nlinarith only [h12b, h12c]
        exact ne_of_gt this
      have hb' : 25 * (1 - 2 * b) ≠ 0 := by linarith only [h12b]
      have hc' : 25 * (1 - 2 * c) ≠ 0 := by linarith only [h12c]
      rw [div_sub_div _ _ hb' hc', div_eq_div_iff (mul_ne_zero hb' hc') hden]
      have ha : a = 1 - b - c := by linarith only [hsum]
      rw [ha]; ring
    rw [h1]
    rw [div_le_div_iff₀ (by nlinarith only [h12b, h12c]) (by norm_num)]
    have hnum : (b - c) * (1 - 2 * a) ≤ (b - c) * (1 - 2 * c) := by nlinarith only [hcb, hba]
    have h1b : 1 / 3 - 2 / 8800 ≤ 1 - 2 * b := by linarith only [hx_tight, hx_def, hba]
    have hden : 25 * (1 / 3 - 2 / 8800 : ℚ) ^ 2 ≤ 25 * (1 - 2 * b) * (1 - 2 * c) := by
      nlinarith only [h1b, h12c]
    exact le_trans (mul_le_mul_of_nonneg_right hnum (by norm_num))
      (mul_le_mul_of_nonneg_left hden (by nlinarith only [hcb, h12c]))
  have hback_sum : (b / (25 * (1 - 2 * a)) - a / (25 * (1 - 2 * b))) +
      (c / (25 * (1 - 2 * a)) - a / (25 * (1 - 2 * c))) +
      (c / (25 * (1 - 2 * b)) - b / (25 * (1 - 2 * c))) ≤ 723 / 1000 * x := by
    have hsum_diffs : ((a - b) * (1 - 2 * c) + (a - c) * (1 - 2 * c) + (b - c) * (1 - 2 * c)) =
        2 * (a - c) * (1 - 2 * c) := by ring
    have hac : a - c ≤ 3 * x := by linarith only [hsum, hba, hx_def]
    have h12c_hi : 1 - 2 * c ≤ 1 / 3 + 4 / 8800 := by linarith only [hsum, hba, hx_tight, hx_def]
    have hnum_le : 2 * (a - c) * (1 - 2 * c) ≤ 6 * (1 / 3 + 4 / 8800) * x := by
      nlinarith only [hac, h12c_hi, h12c, hx_nn, hcb, hba]
    have hcomb : (a - b) * (1 - 2 * c) / (25 * (1 / 3 - 2 / 8800) ^ 2) +
        (a - c) * (1 - 2 * c) / (25 * (1 / 3 - 2 / 8800) ^ 2) +
        (b - c) * (1 - 2 * c) / (25 * (1 / 3 - 2 / 8800) ^ 2) =
        2 * (a - c) * (1 - 2 * c) / (25 * (1 / 3 - 2 / 8800) ^ 2) := by
      rw [← add_div, ← add_div, hsum_diffs]
    have hfin : 6 * (1 / 3 + 4 / 8800 : ℚ) * x / (25 * (1 / 3 - 2 / 8800) ^ 2) ≤
        723 / 1000 * x := by
      rw [div_le_iff₀ (by norm_num)]; linarith only [hx_nn]
    have hmid : 2 * (a - c) * (1 - 2 * c) / (25 * (1 / 3 - 2 / 8800) ^ 2) ≤
        6 * (1 / 3 + 4 / 8800 : ℚ) * x / (25 * (1 / 3 - 2 / 8800) ^ 2) :=
      div_le_div_of_nonneg_right hnum_le (by norm_num)
    linarith only [hdiff_ab, hdiff_ac, hdiff_bc, hcomb, hmid, hfin]
  refine ⟨hc_bound, ha_bound, he01_lo, he01_hi, he02_lo, he02_hi, he12_lo, he12_hi, ?_⟩
  linarith only [hf_sum, hback_sum, hx_tight]

/-- Step 2 (Normalized `ℚ` bipartite variance bound from Case 1 of `bipartite_deg_sq_upper`). -/
lemma bipartite_var_bound_rat {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : 2 ∣ Fintype.card V)
    {A X : Finset V}
    (hW_A_lo : (3331 / 10000 : ℚ) ≤ (A.card : ℚ) / Fintype.card V)
    (hW_A_hi : (A.card : ℚ) / Fintype.card V ≤ 33345 / 100000)
    (hW_X_lo : (3331 / 10000 : ℚ) ≤ (X.card : ℚ) / Fintype.card V)
    (hW_X_hi : (X.card : ℚ) / Fintype.card V ≤ 33345 / 100000)
    (he_lo : (39958 / 1000000 : ℚ) ≤
      ((∑ y ∈ X, (A.filter (G.Adj y)).card : ℕ) : ℚ) / (Fintype.card V : ℚ) ^ 2)
    (he_hi : ((∑ y ∈ X, (A.filter (G.Adj y)).card : ℕ) : ℚ) / (Fintype.card V : ℚ) ^ 2 ≤
      40062 / 1000000)
    (hn_pos : 0 < Fintype.card V)
    (hB : let n := Fintype.card V; let m := ∑ y ∈ X, (A.filter (G.Adj y)).card
      let D2 := ∑ y ∈ X, (A.filter (G.Adj y)).card ^ 2
      let r1 := n / 2 - A.card; let r2 := X.card - r1
      m ≤ r2 * A.card → n ^ 2 * (A.card * X.card - m) + 50 * r1 * D2 < 50 * r1 * A.card * m) :
    let n : ℚ := Fintype.card V
    let wA : ℚ := A.card / n
    let wX : ℚ := X.card / n
    let eAX : ℚ := (∑ y ∈ X, (A.filter (G.Adj y)).card : ℕ) / n ^ 2
    (1 / n) * ∑ y ∈ X, ((A.filter (G.Adj y)).card / n - eAX / wX) ^ 2 ≤
      (2137 / 10000) * (eAX - wX / (25 * (1 - 2 * wA))) := by
  dsimp only
  set nN := Fintype.card V
  set n : ℚ := (nN : ℚ)
  have hn0 : (0 : ℚ) < n := Nat.cast_pos.mpr hn_pos
  set wA : ℚ := (A.card : ℚ) / n
  set wX : ℚ := (X.card : ℚ) / n
  set mN := ∑ y ∈ X, (A.filter (G.Adj y)).card
  set D2N := ∑ y ∈ X, (A.filter (G.Adj y)).card ^ 2
  set eAX : ℚ := (mN : ℚ) / n ^ 2
  set D2q : ℚ := (D2N : ℚ) / n ^ 3
  have hW_A_lo' : 3331 / 10000 ≤ wA := hW_A_lo
  have hW_A_hi' : wA ≤ 33345 / 100000 := hW_A_hi
  have hW_X_lo' : 3331 / 10000 ≤ wX := hW_X_lo
  have hW_X_hi' : wX ≤ 33345 / 100000 := hW_X_hi
  have he_lo' : 39958 / 1000000 ≤ eAX := he_lo
  have he_hi' : eAX ≤ 40062 / 1000000 := he_hi
  have hwA_pos : 0 < wA := by linarith only [hW_A_lo']
  have hwX_pos : 0 < wX := by linarith only [hW_X_lo']
  have h12wA : (0 : ℚ) < 1 - 2 * wA := by linarith only [hW_A_hi']
  -- Verify Case 1 condition mN ≤ (X.card - (nN/2 - A.card)) * A.card
  have h2A : 2 * A.card < nN := by
    have h1 : (A.card : ℚ) < n / 2 := by
      have h2 : wA < 1 / 2 := by linarith only [hW_A_hi']
      dsimp only [wA] at h2
      rw [div_lt_iff₀ hn0] at h2; linarith only [h2]
    have h3 : (2 * A.card : ℚ) < (nN : ℚ) := by dsimp only [n] at h1; linarith only [h1]
    exact_mod_cast h3
  have hcov : nN ≤ 2 * (A.card + X.card) := by
    have h1 : (1 / 2 : ℚ) ≤ wA + wX := by linarith only [hW_A_lo', hW_X_lo']
    dsimp only [wA, wX] at h1
    have h2 : (nN : ℚ) ≤ 2 * ((A.card : ℚ) + (X.card : ℚ)) := by
      rw [← add_div, le_div_iff₀ hn0] at h1; dsimp only [n] at h1; linarith only [h1]
    exact_mod_cast h2
  set r1N := nN / 2 - A.card
  set r2N := X.card - r1N
  have hr1_eq : (r1N : ℚ) = (1 - 2 * wA) * n / 2 := by
    have h1 : 2 * r1N + 2 * A.card = nN := by omega
    have h2 : 2 * (r1N : ℚ) + 2 * (A.card : ℚ) = n := by dsimp only [n]; exact_mod_cast h1
    dsimp only [wA]; field_simp; linarith only [h2]
  have hr2_eq : (r2N : ℚ) = (wA + wX - 1 / 2) * n := by
    have h1 : r1N + r2N = X.card := by omega
    have h2 : (r1N : ℚ) + (r2N : ℚ) = (X.card : ℚ) := by exact_mod_cast h1
    have hA : wA * n = (A.card : ℚ) := by dsimp only [wA]; exact div_mul_cancel₀ _ (ne_of_gt hn0)
    have hX : wX * n = (X.card : ℚ) := by dsimp only [wX]; exact div_mul_cancel₀ _ (ne_of_gt hn0)
    linarith only [h2, hr1_eq, hA, hX]
  have hcase1 : mN ≤ r2N * A.card := by
    have hq : (mN : ℚ) ≤ (r2N : ℚ) * (A.card : ℚ) := by
      have h1 : eAX ≤ (wA + wX - 1 / 2) * wA := by nlinarith only [he_hi', hW_A_lo', hW_X_lo']
      have h2 : (mN : ℚ) = eAX * n ^ 2 := by
        dsimp only [eAX]; exact (div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hn0))).symm
      have h3 : (r2N : ℚ) * (A.card : ℚ) = (wA + wX - 1 / 2) * wA * n ^ 2 := by
        have hA : wA * n = (A.card : ℚ) := by dsimp only [wA]; exact div_mul_cancel₀ _ (ne_of_gt hn0)
        rw [hr2_eq, ← hA]; ring
      rw [h2, h3]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg n)
    exact_mod_cast hq
  have hltN := hB hcase1
  have hm_le : mN ≤ A.card * X.card := by
    have : r2N ≤ X.card := Nat.sub_le _ _
    nlinarith
  have hltQ : n ^ 2 * ((A.card : ℚ) * (X.card : ℚ) - (mN : ℚ)) + 50 * (r1N : ℚ) * (D2N : ℚ) <
      50 * (r1N : ℚ) * (A.card : ℚ) * (mN : ℚ) := by
    have hq : ((nN ^ 2 * (A.card * X.card - mN) + 50 * r1N * D2N : ℕ) : ℚ) <
        ((50 * r1N * A.card * mN : ℕ) : ℚ) := by exact_mod_cast hltN
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hm_le, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hq
    norm_num at hq; dsimp only [n]; exact hq
  -- Divide hltQ by n^4 to obtain normalized inequality
  have hnorm : (wA * wX - eAX) + 25 * (1 - 2 * wA) * D2q < 25 * (1 - 2 * wA) * wA * eAX := by
    have hn4 : (0 : ℚ) < n ^ 4 := by positivity
    have hlhs : n ^ 4 * ((wA * wX - eAX) + 25 * (1 - 2 * wA) * D2q) =
        n ^ 2 * ((A.card : ℚ) * (X.card : ℚ) - (mN : ℚ)) + 50 * (r1N : ℚ) * (D2N : ℚ) := by
      rw [hr1_eq]; dsimp only [wA, wX, eAX, D2q]; field_simp; ring
    have hrhs : n ^ 4 * (25 * (1 - 2 * wA) * wA * eAX) =
        50 * (r1N : ℚ) * (A.card : ℚ) * (mN : ℚ) := by
      rw [hr1_eq]; dsimp only [wA, eAX]; field_simp; ring
    nlinarith only [hltQ, hlhs, hrhs, hn4]
  -- Variance identity: (1/n) * ∑ (d/n - eAX/wX)^2 = D2q - eAX^2 / wX
  have hvar_id : (1 / n) * ∑ y ∈ X, (((A.filter (G.Adj y)).card : ℚ) / n - eAX / wX) ^ 2 =
      D2q - eAX ^ 2 / wX := by
    have hsum_d : ∑ y ∈ X, ((A.filter (G.Adj y)).card : ℚ) = (mN : ℚ) := by
      dsimp only [mN]; rw [Nat.cast_sum]
    have hsum_d2 : ∑ y ∈ X, ((A.filter (G.Adj y)).card : ℚ) ^ 2 = (D2N : ℚ) := by
      dsimp only [D2N]; rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro _ _; rw [Nat.cast_pow]
    have hexp : ∑ y ∈ X, (((A.filter (G.Adj y)).card : ℚ) / n - eAX / wX) ^ 2 =
        (∑ y ∈ X, ((A.filter (G.Adj y)).card : ℚ) ^ 2) / n ^ 2 -
        2 * (eAX / wX) * ((∑ y ∈ X, ((A.filter (G.Adj y)).card : ℚ)) / n) +
        (X.card : ℚ) * (eAX / wX) ^ 2 := by
      have hpt : ∀ y ∈ X, (((A.filter (G.Adj y)).card : ℚ) / n - eAX / wX) ^ 2 =
          ((A.filter (G.Adj y)).card : ℚ) ^ 2 / n ^ 2 -
          2 * (eAX / wX) * (((A.filter (G.Adj y)).card : ℚ) / n) + (eAX / wX) ^ 2 :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
    rw [hexp, hsum_d, hsum_d2]
    have hX0 : (X.card : ℚ) ≠ 0 := by
      intro h0; have : wX = 0 := by dsimp only [wX]; rw [h0, zero_div]
      linarith only [hwX_pos, this]
    dsimp only [wX, eAX, D2q]
    field_simp
    ring
  rw [hvar_id]
  have hexact : D2q - eAX ^ 2 / wX < (wA - eAX / wX) * (eAX - wX / (25 * (1 - 2 * wA))) := by
    have hpos : (0 : ℚ) < 25 * (1 - 2 * wA) * wX := by positivity
    have hlhs : 25 * (1 - 2 * wA) * wX * (D2q - eAX ^ 2 / wX) =
        25 * (1 - 2 * wA) * wX * D2q - 25 * (1 - 2 * wA) * eAX ^ 2 := by field_simp
    have hrhs : 25 * (1 - 2 * wA) * wX * ((wA - eAX / wX) * (eAX - wX / (25 * (1 - 2 * wA)))) =
        (wA * wX - eAX) * (25 * (1 - 2 * wA) * eAX - wX) := by field_simp
    have hfac : (wA * wX - eAX) * (25 * (1 - 2 * wA) * eAX - wX) -
        (25 * (1 - 2 * wA) * wX * D2q - 25 * (1 - 2 * wA) * eAX ^ 2) =
        wX * (25 * (1 - 2 * wA) * wA * eAX - ((wA * wX - eAX) + 25 * (1 - 2 * wA) * D2q)) := by ring
    have hgt : 25 * (1 - 2 * wA) * wX * (D2q - eAX ^ 2 / wX) <
        25 * (1 - 2 * wA) * wX * ((wA - eAX / wX) * (eAX - wX / (25 * (1 - 2 * wA)))) := by
      nlinarith only [hlhs, hrhs, hfac, hnorm, hwX_pos]
    exact lt_of_mul_lt_mul_left hgt (le_of_lt hpos)
  have hex_pos : 0 ≤ eAX - wX / (25 * (1 - 2 * wA)) := by
    have hnn : 0 ≤ D2q - eAX ^ 2 / wX := by
      rw [← hvar_id]
      exact mul_nonneg (div_nonneg zero_le_one (le_of_lt hn0))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hfac_pos : 0 < wA - eAX / wX := by
      have h1 : eAX / wX ≤ (40062 / 1000000 : ℚ) / (3331 / 10000) := by
        rw [div_le_div_iff₀ hwX_pos (by norm_num)]; nlinarith only [he_hi', hW_X_lo']
      linarith only [h1, hW_A_lo']
    nlinarith only [hnn, hexact, hfac_pos]
  have hfac_le : wA - eAX / wX ≤ 2137 / 10000 := by
    have h1 : (39958 / 1000000 : ℚ) / (33345 / 100000) ≤ eAX / wX := by
      rw [div_le_div_iff₀ (by norm_num) hwX_pos]; nlinarith only [he_lo', hW_X_hi']
    linarith only [h1, hW_A_hi']
  nlinarith only [hexact, hex_pos, hfac_le]

/-- Weighted Cauchy-Schwarz for 4 terms with weights `(3/16, 3/16, 5/16, 5/16)`. -/
lemma sq_add_four_le (x1 x2 x3 x4 : ℚ) :
    (x1 + x2 + x3 + x4) ^ 2 ≤
      (16 / 3) * x1 ^ 2 + (16 / 3) * x2 ^ 2 + (16 / 5) * x3 ^ 2 + (16 / 5) * x4 ^ 2 := by
  have h : (16 / 3) * x1 ^ 2 + (16 / 3) * x2 ^ 2 + (16 / 5) * x3 ^ 2 + (16 / 5) * x4 ^ 2 -
      (x1 + x2 + x3 + x4) ^ 2 =
      (8 / 3) * (x1 - x2) ^ 2 + (8 / 5) * (x3 - x4) ^ 2 +
      (1 / 15) * (5 * (x1 + x2) - 3 * (x3 + x4)) ^ 2 := by ring
  nlinarith only [h, sq_nonneg (x1 - x2), sq_nonneg (x3 - x4),
    sq_nonneg (5 * (x1 + x2) - 3 * (x3 + x4))]

/-- Operator-norm bound on neighborhood-summed centered degrees:
    `(1/n) ∑ v ∈ A, ((1/n) ∑ y ∈ N_B(v), (d_A(y)/n - eAB/B))^2 ≤ eAB * Var(A, B)`. -/
lemma neighbor_centered_sq_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn_pos : 0 < Fintype.card V) (A B : Finset V) (μ : ℚ) :
    let n : ℚ := Fintype.card V
    let eAB : ℚ := ((∑ u ∈ A, (B.filter (G.Adj u)).card : ℕ) : ℚ) / n ^ 2
    (1 / n) * ∑ v ∈ A,
      ((1 / n) * ∑ y ∈ B.filter (G.Adj v), (((A.filter (G.Adj y)).card : ℚ) / n - μ)) ^ 2 ≤
      eAB * ((1 / n) * ∑ y ∈ B, (((A.filter (G.Adj y)).card : ℚ) / n - μ) ^ 2) := by
  dsimp only
  set n : ℚ := (Fintype.card V : ℚ)
  have hn0 : (0 : ℚ) < n := Nat.cast_pos.mpr hn_pos
  let g : V → ℚ := fun y => ((A.filter (G.Adj y)).card : ℚ) / n - μ
  -- Pointwise Cauchy-Schwarz on B.filter (G.Adj v)
  have hpt : ∀ v ∈ A,
      ((1 / n) * ∑ y ∈ B.filter (G.Adj v), g y) ^ 2 ≤
      (((B.filter (G.Adj v)).card : ℚ) / n ^ 2) * ∑ y ∈ B.filter (G.Adj v), g y ^ 2 := by
    intro v _
    have hcs : (∑ y ∈ B.filter (G.Adj v), (1 : ℚ) * g y) ^ 2 ≤
        (∑ _y ∈ B.filter (G.Adj v), (1 : ℚ) ^ 2) * ∑ y ∈ B.filter (G.Adj v), g y ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have h1 : ((1 / n) * ∑ y ∈ B.filter (G.Adj v), g y) ^ 2 =
        (1 / n ^ 2) * (∑ y ∈ B.filter (G.Adj v), g y) ^ 2 := by ring
    rw [h1]
    have h2 : (((B.filter (G.Adj v)).card : ℚ) / n ^ 2) * ∑ y ∈ B.filter (G.Adj v), g y ^ 2 =
        (1 / n ^ 2) * (((B.filter (G.Adj v)).card : ℚ) * ∑ y ∈ B.filter (G.Adj v), g y ^ 2) := by
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left hcs (by positivity)
  have hsum1 : ∑ v ∈ A, ((1 / n) * ∑ y ∈ B.filter (G.Adj v), g y) ^ 2 ≤
      (1 / n ^ 2) * ∑ v ∈ A,
        ((B.filter (G.Adj v)).card : ℚ) * ∑ y ∈ B.filter (G.Adj v), g y ^ 2 := by
    calc ∑ v ∈ A, ((1 / n) * ∑ y ∈ B.filter (G.Adj v), g y) ^ 2
        ≤ ∑ v ∈ A, (((B.filter (G.Adj v)).card : ℚ) / n ^ 2) *
            ∑ y ∈ B.filter (G.Adj v), g y ^ 2 := Finset.sum_le_sum hpt
      _ = (1 / n ^ 2) * ∑ v ∈ A,
            ((B.filter (G.Adj v)).card : ℚ) * ∑ y ∈ B.filter (G.Adj v), g y ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro v _; ring
  -- Swap sum order and bound ∑_{v ∈ A, G.Adj v y} d_B(v) ≤ ∑_{v ∈ A} d_B(v)
  have hswap : ∑ v ∈ A, ((B.filter (G.Adj v)).card : ℚ) * ∑ y ∈ B.filter (G.Adj v), g y ^ 2 ≤
      ((∑ u ∈ A, (B.filter (G.Adj u)).card : ℕ) : ℚ) * ∑ y ∈ B, g y ^ 2 := by
    have heq : ∑ v ∈ A, ((B.filter (G.Adj v)).card : ℚ) * ∑ y ∈ B.filter (G.Adj v), g y ^ 2 =
        ∑ y ∈ B, g y ^ 2 *
          ∑ v ∈ A, if G.Adj v y then ((B.filter (G.Adj v)).card : ℚ) else 0 := by
      trans ∑ v ∈ A, ∑ y ∈ B,
          if G.Adj v y then ((B.filter (G.Adj v)).card : ℚ) * g y ^ 2 else 0
      · apply Finset.sum_congr rfl; intro v _
        rw [Finset.mul_sum, Finset.sum_filter]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    rw [heq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    have hle : ∑ v ∈ A, (if G.Adj v y then ((B.filter (G.Adj v)).card : ℚ) else 0) ≤
        ((∑ u ∈ A, (B.filter (G.Adj u)).card : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_le_sum
      intro v _
      by_cases hadj : G.Adj v y
      · simp [hadj]
      · simp [hadj]
    have := mul_le_mul_of_nonneg_left hle (sq_nonneg (g y))
    linarith
  have hfinal := mul_le_mul_of_nonneg_left (le_trans hsum1 (mul_le_mul_of_nonneg_left hswap (by positivity)))
    (show (0 : ℚ) ≤ 1 / n by positivity)
  have hrhs : (1 / n) * ((1 / n ^ 2) *
      (((∑ u ∈ A, (B.filter (G.Adj u)).card : ℕ) : ℚ) * ∑ y ∈ B, g y ^ 2)) =
      (((∑ u ∈ A, (B.filter (G.Adj u)).card : ℕ) : ℚ) / n ^ 2) *
      ((1 / n) * ∑ y ∈ B, g y ^ 2) := by ring
  linarith

/-- Regime 4 discriminant lemma for `sx2_pointwise_rat`: for `dv ∈ (272/1000, 2/5)`,
    Case 2 of `S₂` implies `r1_0 * sx2 ≤ sx * (sx - 1/50)`. -/
lemma sx2_regime4_bound {wA r1_0 dv sx sx2 : ℚ}
    (hwA_lo : 3331 / 10000 ≤ wA) (hr1_lo : 727 / 10000 ≤ r1_0) (hr1_hi : r1_0 ≤ 741 / 10000)
    (hdv_gt : 272 / 1000 < dv) (hdv_hi : dv < 2 / 5)
    (hlt2 : (wA * dv - sx) / 50 + (1 / 2 - dv) * sx2 < (1 / 2 - dv) * dv * sx) :
    r1_0 * sx2 ≤ sx * (sx - 1 / 50) := by
  set r2 : ℚ := 1 / 2 - dv
  have hr1_pos : 0 < r1_0 := by linarith only [hr1_lo]
  have hr2_pos : 0 < r2 := by dsimp only [r2]; linarith only [hdv_hi]
  have hmul : r1_0 * ((wA * dv - sx) / 50 + r2 * sx2) ≤ r1_0 * (r2 * dv * sx) :=
    mul_le_mul_of_nonneg_left (le_of_lt hlt2) (le_of_lt hr1_pos)
  have hr2_id : 50 * r2 * (sx * (sx - 1 / 50) - r1_0 * sx2) =
      50 * (r1_0 * (r2 * dv * sx) - r1_0 * ((wA * dv - sx) / 50 + r2 * sx2)) +
      (50 * r2 * sx ^ 2 - (50 * r1_0 * r2 * dv + r1_0 + r2) * sx + r1_0 * wA * dv) := by ring
  have hdisc : (50 * r1_0 * r2 * dv + r1_0 + r2) ^ 2 ≤ 200 * wA * r1_0 * r2 * dv := by
    have hr2_def : r2 = 1 / 2 - dv := rfl
    have hr2dv_le : r2 * dv ≤ 1 / 16 := by
      rw [hr2_def]
      nlinarith only [sq_nonneg (dv - 1 / 4)]
    have hr2dv_ge : 1 / 25 + (17 / 100) * (2 / 5 - dv) ≤ r2 * dv := by
      have hfac : r2 * dv - (1 / 25 + (17 / 100) * (2 / 5 - dv)) =
          (2 / 5 - dv) * (dv - 27 / 100) := by rw [hr2_def]; ring
      nlinarith only [hfac, hdv_gt, hdv_hi]
    have hlin_ub : 50 * r1_0 * r2 * dv + r1_0 + r2 ≤
        50 * (741 / 10000) * (1 / 16) + (741 / 10000) + (1 / 2 - dv) := by
      have h1 : 50 * r1_0 * (r2 * dv) ≤ 50 * (741 / 10000) * (1 / 16) := by
        nlinarith only [hr1_pos, hr1_hi, hr2dv_le]
      linarith only [h1, hr1_hi, hr2_def, show 50 * r1_0 * r2 * dv = 50 * r1_0 * (r2 * dv) by ring]
    have hdv_pos : 0 < dv := by linarith only [hdv_gt]
    have hlin_nn : 0 ≤ 50 * r1_0 * r2 * dv + r1_0 + r2 := by positivity
    have hsq_le : (50 * r1_0 * r2 * dv + r1_0 + r2) ^ 2 ≤
        (50 * (741 / 10000) * (1 / 16) + (741 / 10000) + (1 / 2 - dv)) ^ 2 := by
      nlinarith only [hlin_ub, hlin_nn]
    have hquad_le : (50 * (741 / 10000) * (1 / 16) + (741 / 10000) + (1 / 2 - dv)) ^ 2 ≤
        200 * (3331 / 10000) * (727 / 10000) * (1 / 25 + (17 / 100) * (2 / 5 - dv)) := by
      nlinarith only [hdv_gt, hdv_hi, mul_nonneg (show 0 ≤ dv - 272 / 1000 by linarith only [hdv_gt])
        (show 0 ≤ 2 / 5 - dv by linarith only [hdv_hi])]
    have hrhs_ge : 200 * (3331 / 10000) * (727 / 10000) * (1 / 25 + (17 / 100) * (2 / 5 - dv)) ≤
        200 * wA * r1_0 * r2 * dv := by
      have h1 : 200 * (3331 / 10000 : ℚ) * (727 / 10000) ≤ 200 * wA * r1_0 := by
        nlinarith only [hwA_lo, hr1_lo]
      have h2 : (0 : ℚ) ≤ 1 / 25 + (17 / 100) * (2 / 5 - dv) := by linarith only [hdv_hi]
      have h3 := mul_le_mul h1 hr2dv_ge h2 (by nlinarith only [hwA_lo, hr1_lo])
      linarith only [h3, show 200 * wA * r1_0 * (r2 * dv) = 200 * wA * r1_0 * r2 * dv by ring]
    linarith only [hsq_le, hquad_le, hrhs_ge]
  have hquad_nn : 0 ≤ 50 * r2 * sx ^ 2 - (50 * r1_0 * r2 * dv + r1_0 + r2) * sx + r1_0 * wA * dv := by
    have hcomp : 4 * (50 * r2) *
        (50 * r2 * sx ^ 2 - (50 * r1_0 * r2 * dv + r1_0 + r2) * sx + r1_0 * wA * dv) =
        (100 * r2 * sx - (50 * r1_0 * r2 * dv + r1_0 + r2)) ^ 2 +
        (200 * wA * r1_0 * r2 * dv - (50 * r1_0 * r2 * dv + r1_0 + r2) ^ 2) := by ring
    nlinarith only [hcomp, hdisc, hr2_pos, sq_nonneg (100 * r2 * sx - (50 * r1_0 * r2 * dv + r1_0 + r2))]
  nlinarith only [hr2_id, hmul, hquad_nn, hr2_pos]

/-- Step 3 (Unified 4-regime pointwise upper bound on `sx2(v)` in normalized `ℚ`):
    for every `v ∈ A` (regardless of `dv(v)` and regardless of Case 1 vs Case 2 of `S₂`),
    `sx2 ≤ Q(sx)/r1_0 + Q_0 * u / r1_0^2 + (1081/300) * u^2 + (283/10) * t^2`. -/
lemma sx2_pointwise_rat
    {wA mu_dv mu_sx dv sx sx2 : ℚ}
    (hwA_lo : 3331 / 10000 ≤ wA) (hwA_hi : wA ≤ 33345 / 100000)
    (hmdv_lo : 2396 / 10000 ≤ mu_dv) (hmdv_hi : mu_dv ≤ 2406 / 10000)
    (hmsx_lo : 2871 / 100000 ≤ mu_sx) (hmsx_hi : mu_sx ≤ 2893 / 100000)
    (hdv_nn : 0 ≤ dv) (hdv_hi : dv < 2 / 5)
    (_hsx_nn : 0 ≤ sx) (hsx2_nn : 0 ≤ sx2) (hsx2_le : sx2 ≤ dv * sx)
    (hS2 : 1 / 2 ≤ wA + dv →
      ((wA + dv - 1 / 2) * dv ≤ sx →
        sx / 50 + (wA + dv - 1 / 2) * sx2 < sx ^ 2) ∧
      (sx ≤ (wA + dv - 1 / 2) * dv →
        (wA * dv - sx) / 50 + (1 / 2 - dv) * sx2 < (1 / 2 - dv) * dv * sx)) :
    let r1_0 := wA + mu_dv - 1 / 2
    let Q0 := mu_sx * (mu_sx - 1 / 50)
    let Qv := sx * (sx - 1 / 50)
    let u := mu_dv - dv
    let t := sx - mu_sx
    sx2 ≤ Qv / r1_0 + Q0 * u / r1_0 ^ 2 + (1081 / 300) * u ^ 2 + (283 / 10) * t ^ 2 := by
  dsimp only
  set r1_0 : ℚ := wA + mu_dv - 1 / 2
  set Q0 : ℚ := mu_sx * (mu_sx - 1 / 50)
  set Qv : ℚ := sx * (sx - 1 / 50)
  set u : ℚ := mu_dv - dv
  set t : ℚ := sx - mu_sx
  have hr1_lo : 727 / 10000 ≤ r1_0 := by dsimp only [r1_0]; linarith only [hwA_lo, hmdv_lo]
  have hr1_hi : r1_0 ≤ 741 / 10000 := by dsimp only [r1_0]; linarith only [hwA_hi, hmdv_hi]
  have hr1_pos : 0 < r1_0 := by linarith only [hr1_lo]
  have hQ0_lo : 2500 / 10000000 ≤ Q0 := by dsimp only [Q0]; nlinarith only [hmsx_lo]
  have hQ0_hi : Q0 ≤ 2584 / 10000000 := by dsimp only [Q0]; nlinarith only [hmsx_lo, hmsx_hi]
  -- Helper: from r1 * sx2 < Qv and r1 = r1_0 - u ≥ r1_cut > 0, prove the bound
  have hfrom_S1 : ∀ (r1 : ℚ), r1 = r1_0 - u → 427 / 10000 ≤ r1 →
      u ≤ 3 / 100 → r1 * sx2 ≤ Qv →
      sx2 ≤ Qv / r1_0 + Q0 * u / r1_0 ^ 2 + (1081 / 300) * u ^ 2 + (283 / 10) * t ^ 2 := by
    intro r1 hr1_def hr1_cut hu_le hlt1
    have hr1p : 0 < r1 := by linarith only [hr1_cut]
    -- Clear denominator r1_0^2 * r1 > 0
    have hden : 0 < r1_0 ^ 2 * r1 := by positivity
    have hdiff_id : r1_0 ^ 2 * r1 * (Qv / r1 - Qv / r1_0 - Q0 * u / r1_0 ^ 2) =
        r1_0 * (2 * mu_sx - 1 / 50) * t * u + r1_0 * t ^ 2 * u + Q0 * u ^ 2 := by
      have h1 : r1_0 ≠ 0 := ne_of_gt hr1_pos
      have h2 : r1 ≠ 0 := ne_of_gt hr1p
      field_simp
      have hQv_def : Qv = sx * (sx - 1 / 50) := rfl
      have hQ0_def : Q0 = mu_sx * (mu_sx - 1 / 50) := rfl
      have ht_def : t = sx - mu_sx := rfl
      rw [hr1_def, hQv_def, hQ0_def, ht_def]
      ring
    -- Step A: Q0 * u^2 / (r1_0^2 * r1) ≤ (157/100) * u^2
    have hA : Q0 * u ^ 2 ≤ (157 / 100) * (r1_0 ^ 2 * r1) * u ^ 2 := by
      have hr12 : (727 / 10000 : ℚ) ^ 2 ≤ r1_0 ^ 2 := by nlinarith only [hr1_lo]
      have hr13 : (727 / 10000 : ℚ) ^ 2 * (427 / 10000) ≤ r1_0 ^ 2 * r1 := by
        nlinarith only [hr12, hr1_cut]
      have hc : Q0 ≤ (157 / 100) * (r1_0 ^ 2 * r1) := by linarith only [hQ0_hi, hr13]
      exact mul_le_mul_of_nonneg_right hc (sq_nonneg u)
    -- Step B: r1_0 * t^2 * u ≤ 10 * (r1_0^2 * r1) * t^2
    have hB : r1_0 * t ^ 2 * u ≤ 10 * (r1_0 ^ 2 * r1) * t ^ 2 := by
      have hc0 : u ≤ 10 * (r1_0 * r1) := by nlinarith only [hu_le, hr1_lo, hr1_cut]
      have hc : r1_0 * u ≤ 10 * (r1_0 ^ 2 * r1) := by
        have h := mul_le_mul_of_nonneg_left hc0 (le_of_lt hr1_pos)
        linarith only [h, show r1_0 * (10 * (r1_0 * r1)) = 10 * (r1_0 ^ 2 * r1) by ring]
      have h := mul_le_mul_of_nonneg_right hc (sq_nonneg t)
      linarith only [h, show r1_0 * u * t ^ 2 = r1_0 * t ^ 2 * u by ring]
    -- Step C: r1_0 * (2*mu_sx - 1/50) * t * u ≤ ((61/30)*u^2 + (183/10)*t^2) * (r1_0^2 * r1)
    have hC : r1_0 * (2 * mu_sx - 1 / 50) * t * u ≤
        ((61 / 30) * u ^ 2 + (183 / 10) * t ^ 2) * (r1_0 ^ 2 * r1) := by
      have hcoeff0 : 2 * mu_sx - 1 / 50 ≤ (122 / 10) * (r1_0 * r1) := by
        nlinarith only [hmsx_hi, hr1_lo, hr1_cut]
      have hcoeff : r1_0 * (2 * mu_sx - 1 / 50) ≤ (122 / 10) * (r1_0 ^ 2 * r1) := by
        have h := mul_le_mul_of_nonneg_left hcoeff0 (le_of_lt hr1_pos)
        linarith only [h, show r1_0 * ((122 / 10) * (r1_0 * r1)) = (122 / 10) * (r1_0 ^ 2 * r1) by ring]
      have hcoeff_nn : 0 ≤ r1_0 * (2 * mu_sx - 1 / 50) := by nlinarith only [hr1_pos, hmsx_lo]
      have hrew_l : r1_0 * (2 * mu_sx - 1 / 50) * t * u = r1_0 * (2 * mu_sx - 1 / 50) * (t * u) := by ring
      rw [hrew_l]
      by_cases htu : 0 ≤ t * u
      · have h1 : r1_0 * (2 * mu_sx - 1 / 50) * (t * u) ≤ (122 / 10) * (r1_0 ^ 2 * r1) * (t * u) :=
          mul_le_mul_of_nonneg_right hcoeff htu
        have h2 : t * u ≤ (1 / 6) * u ^ 2 + (3 / 2) * t ^ 2 := by
          nlinarith only [sq_nonneg (u / 3 - t)]
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (122 / 10) * (r1_0 ^ 2 * r1) by positivity)
        have h4 : (122 / 10) * (r1_0 ^ 2 * r1) * ((1 / 6) * u ^ 2 + (3 / 2) * t ^ 2) =
            ((61 / 30) * u ^ 2 + (183 / 10) * t ^ 2) * (r1_0 ^ 2 * r1) := by ring
        linarith only [h1, h3, h4]
      · have htu' : t * u ≤ 0 := le_of_not_ge htu
        have h1 : r1_0 * (2 * mu_sx - 1 / 50) * (t * u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcoeff_nn htu'
        have h2 : 0 ≤ ((61 / 30) * u ^ 2 + (183 / 10) * t ^ 2) * (r1_0 ^ 2 * r1) := by positivity
        linarith only [h1, h2]
    have hcomb : Qv / r1 - Qv / r1_0 - Q0 * u / r1_0 ^ 2 ≤
        (1081 / 300) * u ^ 2 + (283 / 10) * t ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hden
      rw [hdiff_id]
      have hrhs : r1_0 ^ 2 * r1 * ((1081 / 300) * u ^ 2 + (283 / 10) * t ^ 2) =
          (157 / 100) * (r1_0 ^ 2 * r1) * u ^ 2 + 10 * (r1_0 ^ 2 * r1) * t ^ 2 +
          ((61 / 30) * u ^ 2 + (183 / 10) * t ^ 2) * (r1_0 ^ 2 * r1) := by ring
      linarith only [hA, hB, hC, hrhs]
    have hsx2_q : sx2 ≤ Qv / r1 := by rw [le_div_iff₀ hr1p, mul_comm]; exact hlt1
    linarith only [hcomb, hsx2_q]
  -- Now split cleanly into the 4 regimes of dv!
  by_cases hreg1 : dv < mu_dv - 3 / 100
  · -- Regime 1 (Tail: u > 3/100)
    have hu_def : u = mu_dv - dv := rfl
    have hu_gt : 3 / 100 < u := by linarith only [hu_def, hreg1]
    have hQ_exp : Qv / r1_0 = Q0 / r1_0 + ((2 * mu_sx - 1 / 50) / r1_0) * t + t ^ 2 / r1_0 := by
      dsimp only [Qv, Q0, t]; field_simp; ring
    have hdv_sx : dv * sx = (mu_dv - u) * (mu_sx + t) := by dsimp only [u, t]; ring
    -- Bracket term: (mu_dv * mu_sx - Q0/r1_0) - (mu_sx + Q0/r1_0^2)*u ≤ (157/100) * u^2
    have hbr : (mu_dv * mu_sx - Q0 / r1_0) - (mu_sx + Q0 / r1_0 ^ 2) * u ≤ (157 / 100) * u ^ 2 := by
      have hQ0_r1 : 2500 / 10000000 / (741 / 10000) ≤ Q0 / r1_0 :=
        div_le_div₀ (by linarith only [hQ0_lo]) hQ0_lo hr1_pos hr1_hi
      have hQ0_r12 : 2500 / 10000000 / (741 / 10000) ^ 2 ≤ Q0 / r1_0 ^ 2 :=
        div_le_div₀ (by linarith only [hQ0_lo]) hQ0_lo (by positivity) (by nlinarith only [hr1_pos, hr1_hi])
      have h1 : mu_dv * mu_sx - Q0 / r1_0 - (mu_sx + Q0 / r1_0 ^ 2) * (3 / 100) ≤
          (157 / 100) * (3 / 100) ^ 2 := by
        nlinarith only [hmdv_lo, hmdv_hi, hmsx_lo, hmsx_hi, hQ0_r1, hQ0_r12]
      have h2 : 0 < mu_sx + Q0 / r1_0 ^ 2 := by linarith only [hmsx_lo, hQ0_r12]
      nlinarith only [h1, h2, hu_gt]
    -- Linear-in-t term: (dv - (2*mu_sx - 1/50)/r1_0) * t ≤ (61/30) * u^2 + (183/10) * t^2
    have hlin : (dv - (2 * mu_sx - 1 / 50) / r1_0) * t ≤ (61 / 30) * u ^ 2 + (183 / 10) * t ^ 2 := by
      set B := (2 * mu_sx - 1 / 50) / r1_0 - dv
      have hB_def : B = (2 * mu_sx - 1 / 50) / r1_0 - dv := rfl
      have hB_pos : 0 ≤ B := by
        have h1 : (2 * (2871 / 100000 : ℚ) - 1 / 50) / (741 / 10000) ≤ (2 * mu_sx - 1 / 50) / r1_0 :=
          div_le_div₀ (by linarith only [hmsx_lo]) (by linarith only [hmsx_lo]) hr1_pos hr1_hi
        linarith only [hB_def, h1, hdv_hi]
      have hB_le : B ≤ (122 / 10) * u := by
        have h1 : (2 * mu_sx - 1 / 50) / r1_0 ≤ (2 * (2893 / 100000 : ℚ) - 1 / 50) / (727 / 10000) :=
          div_le_div₀ (by norm_num) (by linarith only [hmsx_hi]) (by norm_num) hr1_lo
        linarith only [hB_def, h1, hu_def, hu_gt, hmdv_lo]
      have hrew : (dv - (2 * mu_sx - 1 / 50) / r1_0) * t = -B * t := by rw [hB_def]; ring
      rw [hrew]
      by_cases ht : 0 ≤ t
      · have h1 : -B * t ≤ 0 := by nlinarith only [hB_pos, ht]
        have h2 : 0 ≤ (61 / 30) * u ^ 2 + (183 / 10) * t ^ 2 := by positivity
        linarith only [h1, h2]
      · have ht' : t < 0 := lt_of_not_ge ht
        have h1 : -B * t ≤ (122 / 10) * u * (-t) := by nlinarith only [hB_le, ht']
        nlinarith only [h1, sq_nonneg (u / 3 + t)]
    have htsq : 0 ≤ t ^ 2 / r1_0 := by positivity
    have hcomb : dv * sx - Qv / r1_0 - Q0 * u / r1_0 ^ 2 =
        ((mu_dv * mu_sx - Q0 / r1_0) - (mu_sx + Q0 / r1_0 ^ 2) * u) +
        (dv - (2 * mu_sx - 1 / 50) / r1_0) * t - t ^ 2 / r1_0 := by
      rw [hQ_exp, hdv_sx]; dsimp only [u]; ring
    linarith only [hsx2_le, hcomb, hbr, hlin, htsq, sq_nonneg t]
  · -- Now dv ≥ mu_dv - 3/100, so r1 = wA + dv - 1/2 ≥ 427/10000 > 0
    have hdv_ge : mu_dv - 3 / 100 ≤ dv := not_lt.mp hreg1
    set r1 : ℚ := wA + dv - 1 / 2
    have hr1_def : r1 = r1_0 - u := by dsimp only [r1, r1_0, u]; ring
    have hr1_cut : 427 / 10000 ≤ r1 := by dsimp only [r1]; linarith only [hwA_lo, hmdv_lo, hdv_ge]
    have hcov : 1 / 2 ≤ wA + dv := by linarith only [hwA_lo, hmdv_lo, hdv_ge]
    obtain ⟨hC1, hC2⟩ := hS2 hcov
    by_cases hcase : r1 * dv ≤ sx
    · -- S2 Case 1 works directly across Regimes 2, 3, 4!
      have hlt1 := hC1 hcase
      exact hfrom_S1 r1 hr1_def hr1_cut (by dsimp only [u]; linarith only [hdv_ge])
        (by dsimp only [Qv]; linarith only [hlt1])
    · -- S2 Case 2 (sx ≤ r1 * dv)
      have hsx_le_r1dv : sx ≤ r1 * dv := le_of_not_ge hcase
      have hlt2 := hC2 hsx_le_r1dv
      set r2 : ℚ := 1 / 2 - dv
      have hr2_pos : 0 < r2 := by dsimp only [r2]; linarith only [hdv_hi]
      have hr12 : r1 + r2 = wA := by dsimp only [r1, r2]; ring
      -- Subcase 2a: dv < mu_dv is IMPOSSIBLE because r1 * dv ≤ 1/50!
      by_cases hreg2 : dv < mu_dv
      · exfalso
        have hr1_ub : r1 ≤ 33345 / 100000 + 2406 / 10000 - 1 / 2 := by
          dsimp only [r1]; linarith only [hwA_hi, hmdv_hi, hreg2]
        have hr1dv_le : r1 * dv ≤ 1 / 50 := by nlinarith only [hr1_cut, hr1_ub, hdv_nn, hreg2, hmdv_hi]
        have h1 : (r2 * dv) / 50 ≤ (wA * dv - sx) / 50 := by
          nlinarith only [hsx_le_r1dv, hr12, hdv_nn]
        have h2 : r2 * dv * sx ≤ r2 * dv * (r1 * dv) := by
          have hr2dv_nn : 0 ≤ r2 * dv := mul_nonneg (le_of_lt hr2_pos) hdv_nn
          exact mul_le_mul_of_nonneg_left hsx_le_r1dv hr2dv_nn
        have h3 : r2 * dv * (r1 * dv) ≤ (r2 * dv) / 50 := by
          have hr2dv_nn : 0 ≤ r2 * dv := mul_nonneg (le_of_lt hr2_pos) hdv_nn
          nlinarith only [hr1dv_le, hr2dv_nn]
        have h4 : 0 ≤ r2 * sx2 := mul_nonneg (le_of_lt hr2_pos) hsx2_nn
        linarith only [hlt2, h1, h2, h3, h4]
      · -- Now mu_dv ≤ dv < 2/5 (so u ≤ 0)
        have hdv_ge_mu : mu_dv ≤ dv := not_lt.mp hreg2
        by_cases hreg3 : dv ≤ 272 / 1000
        · -- Regime 3: dv ∈ [mu_dv, 272/1000], 50*r1*r2*dv ≤ wA => r1*sx2 < Qv!
          have h50 : r2 * (r1 * dv) ≤ wA / 50 := by
            have hr2_def : r2 = 1 / 2 - dv := rfl
            have hr2dv : r2 * dv ≤ 1 / 16 := by
              rw [hr2_def]
              nlinarith only [sq_nonneg (dv - 1 / 4)]
            have hr1_ub : r1 ≤ 33345 / 100000 + 272 / 1000 - 1 / 2 := by
              dsimp only [r1]; linarith only [hwA_hi, hreg3]
            have hmul : r1 * (r2 * dv) ≤ wA / 50 := by
              nlinarith only [hr2dv, hr1_ub, hr1_cut, hwA_lo]
            linarith only [hmul, show r2 * (r1 * dv) = r1 * (r2 * dv) by ring]
          have hS1_from_S2 : r1 * sx2 ≤ Qv := by
            have hmul1 : r1 * ((wA * dv - sx) / 50 + r2 * sx2) ≤ r1 * (r2 * dv * sx) :=
              mul_le_mul_of_nonneg_left (le_of_lt hlt2) (by linarith only [hr1_cut])
            have hdiff : r2 * (Qv - r1 * sx2) =
                (r1 * (r2 * dv * sx) - r1 * ((wA * dv - sx) / 50 + r2 * sx2)) +
                (r1 * dv - sx) * (wA / 50 - r2 * sx) := by
              dsimp only [Qv]; rw [← hr12]; ring
            have hr2sx_le : r2 * sx ≤ r2 * (r1 * dv) :=
              mul_le_mul_of_nonneg_left hsx_le_r1dv (le_of_lt hr2_pos)
            have hfac2 : 0 ≤ wA / 50 - r2 * sx := by linarith only [h50, hr2sx_le]
            have hprod : 0 ≤ (r1 * dv - sx) * (wA / 50 - r2 * sx) :=
              mul_nonneg (by linarith only [hsx_le_r1dv]) hfac2
            have hr2_nn : 0 ≤ r2 * (Qv - r1 * sx2) := by linarith only [hdiff, hmul1, hprod]
            nlinarith only [hr2_nn, hr2_pos]
          exact hfrom_S1 r1 hr1_def hr1_cut (by dsimp only [u]; linarith only [hdv_ge]) hS1_from_S2
        · -- Regime 4: dv ∈ (272/1000, 2/5), discriminant proves r1_0 * sx2 ≤ Qv!
          have hdv_gt : 272 / 1000 < dv := not_le.mp hreg3
          have hQ_ge_g2 : r1_0 * sx2 ≤ Qv :=
            sx2_regime4_bound hwA_lo hr1_lo hr1_hi hdv_gt hdv_hi hlt2
          -- Now sx2 ≤ Qv/r1_0, and -Q0*u/r1_0^2 = Q0*(-u)/r1_0^2 ≤ (157/100)*u^2!
          have hsx2_div : sx2 ≤ Qv / r1_0 := by rw [le_div_iff₀ hr1_pos, mul_comm]; exact hQ_ge_g2
          have hu_neg : 272 / 1000 - 2406 / 10000 ≤ -u := by dsimp only [u]; linarith only [hdv_gt, hmdv_hi]
          have hQ0_term : -Q0 * u / r1_0 ^ 2 ≤ (157 / 100) * u ^ 2 := by
            rw [div_le_iff₀ (by positivity)]
            have h1 : Q0 ≤ (157 / 100) * r1_0 ^ 2 * (272 / 1000 - 2406 / 10000) := by
              nlinarith only [hQ0_hi, hr1_lo]
            have h2 : (272 / 1000 - 2406 / 10000) * (-u) ≤ u ^ 2 := by nlinarith only [hu_neg]
            have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (157 / 100) * r1_0 ^ 2 by positivity)
            have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ -u by linarith only [hu_neg])
            calc -Q0 * u = Q0 * (-u) := by ring
              _ ≤ (157 / 100) * r1_0 ^ 2 * (272 / 1000 - 2406 / 10000) * (-u) := h4
              _ = (157 / 100) * r1_0 ^ 2 * ((272 / 1000 - 2406 / 10000) * (-u)) := by ring
              _ ≤ (157 / 100) * r1_0 ^ 2 * u ^ 2 := h3
              _ = (157 / 100) * u ^ 2 * r1_0 ^ 2 := by ring
          have hnn : 0 ≤ (1081 / 300 - 157 / 100) * u ^ 2 + (283 / 10) * t ^ 2 := by positivity
          have hrew : -Q0 * u / r1_0 ^ 2 = -(Q0 * u / r1_0 ^ 2) := by ring
          linarith only [hsx2_div, hQ0_term, hnn, hrew]

/-- Pure-`ℚ` algebraic combination for Step 4: eliminates `cov`, `var_sx`, and `s2A`
    from the upper and lower bounds on a single color class. -/
lemma class_gap_combine
    {wA wB wC eAB eAC eBC mu_dv mu_sx QA s2A cov var_BA var_CA var_AB var_AC var_sx : ℚ}
    (hWA_lo : 3331 / 10000 ≤ wA) (hWA_hi : wA ≤ 33345 / 100000)
    (hWB_lo : 3331 / 10000 ≤ wB) (hWB_hi : wB ≤ 33345 / 100000)
    (hWC_lo : 3331 / 10000 ≤ wC) (hWC_hi : wC ≤ 33345 / 100000)
    (heAB_lo : 39958 / 1000000 ≤ eAB) (heAB_hi : eAB ≤ 40062 / 1000000)
    (heAC_lo : 39958 / 1000000 ≤ eAC) (heAC_hi : eAC ≤ 40062 / 1000000)
    (heBC_lo : 39958 / 1000000 ≤ eBC) (heBC_hi : eBC ≤ 40062 / 1000000)
    (hmdv_lo : 2396 / 10000 ≤ mu_dv) (_hmdv_hi : mu_dv ≤ 2406 / 10000)
    (hmsx_lo : 2871 / 100000 ≤ mu_sx) (hmsx_hi : mu_sx ≤ 2893 / 100000)
    (hvar_BA_nn : 0 ≤ var_BA) (hvar_CA_nn : 0 ≤ var_CA)
    (hvar_AB_nn : 0 ≤ var_AB) (hvar_AC_nn : 0 ≤ var_AC) (hvar_sx_nn : 0 ≤ var_sx)
    (hcov_id : QA = eAB * eAC / wA + cov)
    (hcov_le : 2 * cov ≤ var_BA + var_CA)
    (hvar_sx_le : var_sx ≤
      (16 / 3) * (40062 / 1000000 / (3331 / 10000)) ^ 2 * (var_BA + var_CA) +
      (16 / 5) * (40062 / 1000000) * (var_AB + var_AC))
    (hs2_ub : s2A ≤
      (wA * (mu_sx * (mu_sx - 1 / 50)) + (2 * mu_sx - 1 / 50) * (var_AB + var_AC) + var_sx) /
        (wA + mu_dv - 1 / 2) +
      (1081 / 300) * (var_BA + var_CA + 2 * cov) + (283 / 10) * var_sx)
    (h4Q_rat : 4 * QA ^ 2 ≤ (wB * wC - eBC) * s2A) :
    (102 / 1000000 : ℚ) ≤ (51 / 5) * (var_BA + var_CA) + 6 * (var_AB + var_AC) := by
  set r1_0 : ℚ := wA + mu_dv - 1 / 2
  set Q0 : ℚ := mu_sx * (mu_sx - 1 / 50)
  set mQ : ℚ := eAB * eAC / wA
  have hwA_pos : 0 < wA := by linarith only [hWA_lo]
  have hr1_lo : 727 / 10000 ≤ r1_0 := by dsimp only [r1_0]; linarith only [hWA_lo, hmdv_lo]
  have hr1_pos : 0 < r1_0 := by linarith only [hr1_lo]
  have hQ0_hi : Q0 ≤ 2584 / 10000000 := by dsimp only [Q0]; nlinarith only [hmsx_lo, hmsx_hi]
  have hdenom_pos : 0 < wB * wC - eBC := by nlinarith only [hWB_lo, hWC_lo, heBC_hi]
  have hmQ_lo : (39958 / 1000000 : ℚ) ^ 2 / (33345 / 100000) ≤ mQ := by
    dsimp only [mQ]; rw [div_le_div_iff₀ (by norm_num) hwA_pos]
    nlinarith only [hWA_lo, hWA_hi, heAB_lo, heAC_lo]
  have hmQ_hi : mQ ≤ (40062 / 1000000) ^ 2 / (3331 / 10000) := by
    dsimp only [mQ]; rw [div_le_iff₀ hwA_pos]
    nlinarith only [hWA_lo, heAB_lo, heAB_hi, heAC_lo, heAC_hi]
  have hden_hi : wB * wC - eBC ≤ (33345 / 100000) ^ 2 - 39958 / 1000000 := by
    nlinarith only [hWB_lo, hWB_hi, hWC_lo, hWC_hi, heBC_lo]
  have hden_lo : (3331 / 10000 : ℚ) ^ 2 - 40062 / 1000000 ≤ wB * wC - eBC := by
    nlinarith only [hWB_lo, hWC_lo, heBC_hi]
  have hlb_lin : 4 * mQ ^ 2 / (wB * wC - eBC) + (8 * mQ / (wB * wC - eBC)) * cov ≤ s2A := by
    rw [← mul_le_mul_iff_right₀ hdenom_pos]
    have hlhs : (wB * wC - eBC) * (4 * mQ ^ 2 / (wB * wC - eBC) + (8 * mQ / (wB * wC - eBC)) * cov) =
        4 * mQ ^ 2 + 8 * mQ * cov := by field_simp
    rw [hlhs]
    have hsq : 4 * mQ ^ 2 + 8 * mQ * cov ≤ 4 * QA ^ 2 := by
      rw [hcov_id]; nlinarith only [sq_nonneg cov]
    linarith only [hsq, h4Q_rat]
  have hL0_lo : (128749 / 100000000 : ℚ) ≤ 4 * mQ ^ 2 / (wB * wC - eBC) := by
    rw [le_div_iff₀ hdenom_pos]
    have hmQ2 : ((39958 / 1000000 : ℚ) ^ 2 / (33345 / 100000)) ^ 2 ≤ mQ ^ 2 := by
      nlinarith only [hmQ_lo]
    nlinarith only [hmQ2, hden_hi]
  have hL1_lo : (537 / 1000 : ℚ) ≤ 8 * mQ / (wB * wC - eBC) := by
    rw [le_div_iff₀ hdenom_pos]; linarith only [hmQ_lo, hden_hi]
  have hL1_hi : 8 * mQ / (wB * wC - eBC) ≤ 2 * (1081 / 300) := by
    rw [div_le_iff₀ hdenom_pos]; linarith only [hmQ_hi, hden_lo]
  have hU0_hi : wA * Q0 / r1_0 ≤ 118520 / 100000000 := by
    rw [div_le_iff₀ hr1_pos]
    have hQ0_nn : 0 ≤ Q0 := by dsimp only [Q0]; nlinarith only [hmsx_lo]
    nlinarith only [hWA_lo, hWA_hi, hQ0_nn, hQ0_hi, hr1_lo]
  have hinv_r1 : 1 / r1_0 ≤ 10000 / 727 := by
    rw [div_le_iff₀ hr1_pos]; linarith only [hr1_lo]
  have h2mu_r1 : (2 * mu_sx - 1 / 50) / r1_0 ≤ 521 / 1000 := by
    rw [div_le_iff₀ hr1_pos]; linarith only [hmsx_hi, hr1_lo]
  have hcov_elim : (2 * (1081 / 300) - 8 * mQ / (wB * wC - eBC)) * cov ≤
      (2 * (1081 / 300) - 537 / 1000) * ((var_BA + var_CA) / 2) := by
    have hpos_coeff : 0 ≤ 2 * (1081 / 300) - 8 * mQ / (wB * wC - eBC) := by linarith only [hL1_hi]
    have h1 : (2 * (1081 / 300) - 8 * mQ / (wB * wC - eBC)) * cov ≤
        (2 * (1081 / 300) - 8 * mQ / (wB * wC - eBC)) * ((var_BA + var_CA) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hcov_le]) hpos_coeff
    have h2 : (2 * (1081 / 300) - 8 * mQ / (wB * wC - eBC)) * ((var_BA + var_CA) / 2) ≤
        (2 * (1081 / 300) - 537 / 1000) * ((var_BA + var_CA) / 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hL1_lo]) (by linarith only [hvar_BA_nn, hvar_CA_nn])
    linarith only [h1, h2]
  have hq1 : (wA * Q0 + (2 * mu_sx - 1 / 50) * (var_AB + var_AC) + var_sx) / r1_0 =
      wA * Q0 / r1_0 + ((2 * mu_sx - 1 / 50) / r1_0) * (var_AB + var_AC) + (1 / r1_0) * var_sx := by
    ring
  have hs2_ub' : s2A ≤ wA * Q0 / r1_0 + ((2 * mu_sx - 1 / 50) / r1_0) * (var_AB + var_AC) +
      (1 / r1_0) * var_sx + (1081 / 300) * (var_BA + var_CA + 2 * cov) + (283 / 10) * var_sx := by
    rw [← hq1]; exact hs2_ub
  have hstep1 : ((2 * mu_sx - 1 / 50) / r1_0) * (var_AB + var_AC) ≤ (521 / 1000) * (var_AB + var_AC) :=
    mul_le_mul_of_nonneg_right h2mu_r1 (by linarith only [hvar_AB_nn, hvar_AC_nn])
  have hstep2 : (1 / r1_0) * var_sx ≤ (10000 / 727) * var_sx :=
    mul_le_mul_of_nonneg_right hinv_r1 hvar_sx_nn
  linarith only [hlb_lin, hs2_ub', hL0_lo, hU0_hi, hstep1, hstep2, hcov_elim, hvar_sx_le,
    hvar_BA_nn, hvar_CA_nn, hvar_AB_nn, hvar_AC_nn]

/-- Casts an integer bipartite lower bound `b * n^2 < 25 * (n - 2 * a) * e` to normalized `ℚ`. -/
lemma bipartite_lb_rat {nN aN bN eN : ℕ} (hn_pos : 0 < nN) (h2a : 2 * aN ≤ nN)
    (hlt : bN * nN ^ 2 < 25 * (nN - 2 * aN) * eN) :
    (bN : ℚ) / (nN : ℚ) < 25 * (1 - 2 * ((aN : ℚ) / (nN : ℚ))) * ((eN : ℚ) / (nN : ℚ) ^ 2) := by
  have hn0 : (0 : ℚ) < (nN : ℚ) := Nat.cast_pos.mpr hn_pos
  have hq : ((bN * nN ^ 2 : ℕ) : ℚ) < ((25 * (nN - 2 * aN) * eN : ℕ) : ℚ) := by exact_mod_cast hlt
  push_cast [Nat.cast_sub h2a] at hq
  have hn3 : (0 : ℚ) < (nN : ℚ) ^ 3 := by positivity
  rw [← mul_lt_mul_iff_left₀ hn3]
  have hlhs : (nN : ℚ) ^ 3 * ((bN : ℚ) / (nN : ℚ)) = (bN : ℚ) * (nN : ℚ) ^ 2 := by field_simp
  have hrhs : (nN : ℚ) ^ 3 * (25 * (1 - 2 * ((aN : ℚ) / (nN : ℚ))) * ((eN : ℚ) / (nN : ℚ) ^ 2)) =
      25 * ((nN : ℚ) - 2 * (aN : ℚ)) * (eN : ℚ) := by field_simp
  linarith

/-- Decomposes `sx(v)` into sums of `A`-degrees over `N_B(v)` and `N_C(v)`. -/
lemma sx_decomp_rat {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V}
    (hdAB : Disjoint A B) (hdAC : Disjoint A C) (hdBC : Disjoint B C)
    (huniv : A ∪ B ∪ C = Finset.univ)
    (hIA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    {v : V} (hv : v ∈ A) :
    let n : ℚ := Fintype.card V
    ((∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card : ℕ) : ℚ) / n ^ 2 =
      (1 / n) * ∑ y ∈ B.filter (G.Adj v), ((A.filter (G.Adj y)).card : ℚ) / n +
      (1 / n) * ∑ z ∈ C.filter (G.Adj v), ((A.filter (G.Adj z)).card : ℚ) / n := by
  dsimp only
  set n : ℚ := (Fintype.card V : ℚ)
  have hN_eq : ∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card =
      (∑ y ∈ B.filter (G.Adj v), (A.filter (G.Adj y)).card) +
      (∑ z ∈ C.filter (G.Adj v), (A.filter (G.Adj z)).card) := by
    have h1 : ∀ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card =
        (B.filter (fun w => G.Adj v w ∧ G.Adj x w)).card +
        (C.filter (fun w => G.Adj v w ∧ G.Adj x w)).card := by
      intro x _
      have hA0 : (A.filter (fun w => G.Adj v w ∧ G.Adj x w)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun w hw h => hIA v hv w hw h.1
      have hd1 := hdAB.mono (Finset.filter_subset (fun w => G.Adj v w ∧ G.Adj x w) A)
        (Finset.filter_subset (fun w => G.Adj v w ∧ G.Adj x w) B)
      have hd2 := (Finset.disjoint_union_left.mpr ⟨hdAC, hdBC⟩).mono
        (Finset.filter_subset (fun w => G.Adj v w ∧ G.Adj x w) (A ∪ B))
        (Finset.filter_subset (fun w => G.Adj v w ∧ G.Adj x w) C)
      rw [← huniv, Finset.filter_union, Finset.card_union_of_disjoint hd2,
        Finset.filter_union, Finset.card_union_of_disjoint hd1, hA0, zero_add]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.card_filter]
      rw [Finset.sum_comm, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro y _
      by_cases hvy : G.Adj v y
      · simp only [hvy, ↓reduceIte, true_and]
        apply Finset.sum_congr rfl; intro x _
        by_cases hxy : G.Adj x y
        · simp [hxy, (G.adj_comm _ _).mp hxy]
        · have h' : ¬ G.Adj y x := fun h => hxy ((G.adj_comm _ _).mp h)
          simp [hxy, h']
      · simp [hvy]
    · simp_rw [Finset.card_filter]
      rw [Finset.sum_comm, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro z _
      by_cases hvz : G.Adj v z
      · simp only [hvz, ↓reduceIte, true_and]
        apply Finset.sum_congr rfl; intro x _
        by_cases hxz : G.Adj x z
        · simp [hxz, (G.adj_comm _ _).mp hxz]
        · have h' : ¬ G.Adj z x := fun h => hxz ((G.adj_comm _ _).mp h)
          simp [hxz, h']
      · simp [hvz]
  rw [hN_eq]
  push_cast
  rw [← Finset.sum_div, ← Finset.sum_div]
  ring

/-- Exact second-moment / variance identity for directed bipartite degrees in normalized `ℚ`. -/
lemma bipartite_D2_var_id {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn_pos : 0 < Fintype.card V) (A X : Finset V) (hX_pos : 0 < X.card) :
    let n : ℚ := Fintype.card V
    let wX : ℚ := X.card / n
    let eAX : ℚ := ((∑ u ∈ A, (X.filter (G.Adj u)).card : ℕ) : ℚ) / n ^ 2
    (1 / n) * ∑ v ∈ A, ((1 / n) * ∑ y ∈ X.filter (G.Adj v), ((A.filter (G.Adj y)).card : ℚ) / n) =
      eAX ^ 2 / wX + (1 / n) * ∑ y ∈ X, (((A.filter (G.Adj y)).card : ℚ) / n - eAX / wX) ^ 2 := by
  dsimp only
  set n : ℚ := (Fintype.card V : ℚ)
  have hn0 : (0 : ℚ) < n := Nat.cast_pos.mpr hn_pos
  have hX0 : (X.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hX_pos)
  set wX : ℚ := (X.card : ℚ) / n
  set eAX : ℚ := ((∑ u ∈ A, (X.filter (G.Adj u)).card : ℕ) : ℚ) / n ^ 2
  have hswap : ∑ v ∈ A, ∑ y ∈ X.filter (G.Adj v), ((A.filter (G.Adj y)).card : ℚ) =
      ∑ y ∈ X, ((A.filter (G.Adj y)).card : ℚ) ^ 2 := by
    trans ∑ v ∈ A, ∑ y ∈ X, if G.Adj v y then ((A.filter (G.Adj y)).card : ℚ) else 0
    · apply Finset.sum_congr rfl; intro v _; rw [Finset.sum_filter]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      have h2 : ∑ v ∈ A, (if G.Adj v y then ((A.filter (G.Adj y)).card : ℚ) else 0) =
          ((A.filter (G.Adj y)).card : ℚ) * (A.filter (G.Adj y)).card := by
        have h3 : ∀ v ∈ A, (if G.Adj v y then ((A.filter (G.Adj y)).card : ℚ) else 0) =
            (if G.Adj y v then ((A.filter (G.Adj y)).card : ℚ) else 0) := by
          intro v _
          by_cases h : G.Adj v y
          · simp [h, (G.adj_comm _ _).mp h]
          · have h' : ¬ G.Adj y v := fun hv => h ((G.adj_comm _ _).mp hv); simp [h, h']
        rw [Finset.sum_congr rfl h3, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [h2, sq]
  have hsum_d : ∑ y ∈ X, ((A.filter (G.Adj y)).card : ℚ) = eAX * n ^ 2 := by
    have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hn0)
    dsimp only [eAX]
    rw [sum_deg_symm G A X, Nat.cast_sum, div_mul_cancel₀ _ hn2]
  have hexp : ∑ y ∈ X, (((A.filter (G.Adj y)).card : ℚ) / n - eAX / wX) ^ 2 =
      (∑ y ∈ X, ((A.filter (G.Adj y)).card : ℚ) ^ 2) / n ^ 2 -
      2 * (eAX / wX) * ((∑ y ∈ X, ((A.filter (G.Adj y)).card : ℚ)) / n) +
      (X.card : ℚ) * (eAX / wX) ^ 2 := by
    have hpt : ∀ y ∈ X, (((A.filter (G.Adj y)).card : ℚ) / n - eAX / wX) ^ 2 =
        ((A.filter (G.Adj y)).card : ℚ) ^ 2 / n ^ 2 -
        2 * (eAX / wX) * (((A.filter (G.Adj y)).card : ℚ) / n) + (eAX / wX) ^ 2 :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
  have hlhs : (1 / n) * ∑ v ∈ A, ((1 / n) * ∑ y ∈ X.filter (G.Adj v), ((A.filter (G.Adj y)).card : ℚ) / n) =
      (1 / n ^ 3) * ∑ y ∈ X, ((A.filter (G.Adj y)).card : ℚ) ^ 2 := by
    rw [← hswap]
    have h1 : ∀ v ∈ A, (1 / n) * ∑ y ∈ X.filter (G.Adj v), ((A.filter (G.Adj y)).card : ℚ) / n =
        (1 / n ^ 2) * ∑ y ∈ X.filter (G.Adj v), ((A.filter (G.Adj y)).card : ℚ) := by
      intro v _; rw [← Finset.sum_div]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]; ring
  rw [hlhs, hexp, hsum_d]
  dsimp only [wX]
  field_simp; ring

/-- Normalized `ℚ` translation of `neighborhood_bot_weighted` for a single vertex `v ∈ A`. -/
lemma neighborhood_bot_weighted_rat {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (heven : 2 ∣ Fintype.card V)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hn_pos : 0 < Fintype.card V)
    {A : Finset V} (hIA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (h2A : 2 * A.card < Fintype.card V)
    {v : V} (hv : v ∈ A) :
    let n : ℚ := Fintype.card V
    let wA : ℚ := A.card / n
    let dv : ℚ := (Finset.univ.filter (G.Adj v)).card / n
    let sx : ℚ := ((∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card : ℕ) : ℚ) / n ^ 2
    let sx2 : ℚ := ((∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card ^ 2 : ℕ) : ℚ) / n ^ 3
    dv < 2 / 5 ∧ sx2 ≤ dv * sx ∧
    (1 / 2 ≤ wA + dv →
      ((wA + dv - 1 / 2) * dv ≤ sx → sx / 50 + (wA + dv - 1 / 2) * sx2 < sx ^ 2) ∧
      (sx ≤ (wA + dv - 1 / 2) * dv →
        (wA * dv - sx) / 50 + (1 / 2 - dv) * sx2 < (1 / 2 - dv) * dv * sx)) := by
  dsimp only
  set nN := Fintype.card V
  set n : ℚ := (nN : ℚ)
  have hn0 : (0 : ℚ) < n := Nat.cast_pos.mpr hn_pos
  set dvN := (Finset.univ.filter (G.Adj v)).card
  set sxN := ∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card
  set sx2N := ∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card ^ 2
  set wA : ℚ := (A.card : ℚ) / n
  set dv : ℚ := (dvN : ℚ) / n
  set sx : ℚ := (sxN : ℚ) / n ^ 2
  set sx2 : ℚ := (sx2N : ℚ) / n ^ 3
  have hdv_lt_N : 5 * dvN < 2 * nN := by
    have hind : G.IsIndepSet ((Finset.univ.filter (G.Adj v) : Finset V) : Set V) := by
      intro x hx y hy _ hxy
      exact not_adj_of_cf3 hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2
    have hlt := hα _ hind
    rwa [Set.ncard_coe_finset] at hlt
  have hdv_lt : dv < 2 / 5 := by
    dsimp only [dv]; rw [div_lt_iff₀ hn0]
    have hq : (5 * dvN : ℚ) < (2 * nN : ℚ) := by exact_mod_cast hdv_lt_N
    dsimp only [n]; linarith only [hq]
  have hsx2_le_v : sx2 ≤ dv * sx := by
    have hN : sx2N ≤ dvN * sxN := by
      dsimp only [sx2N, dvN, sxN]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro x _
      rw [sq]
      apply Nat.mul_le_mul_right
      exact Finset.card_le_card (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩)
    have hQ : (sx2N : ℚ) ≤ (dvN : ℚ) * (sxN : ℚ) := by exact_mod_cast hN
    dsimp only [sx2, dv, sx]
    have hrhs : ((dvN : ℚ) / n) * ((sxN : ℚ) / n ^ 2) = ((dvN : ℚ) * (sxN : ℚ)) / n ^ 3 := by ring
    rw [hrhs]
    exact div_le_div_of_nonneg_right hQ (by positivity)
  refine ⟨hdv_lt, hsx2_le_v, ?_⟩
  intro hcov_q
  have hcov_N : nN ≤ 2 * (A.card + dvN) := by
    have h1 : n ≤ 2 * ((A.card : ℚ) + (dvN : ℚ)) := by
      dsimp only [wA, dv] at hcov_q
      rw [← add_div, le_div_iff₀ hn0] at hcov_q; linarith only [hcov_q]
    dsimp only [n] at h1
    exact_mod_cast h1
  have h2dv_N : 2 * dvN < nN := by omega
  obtain ⟨_, hN1, hN2⟩ := neighborhood_bot_weighted G hTF heven hH hIA h2A hv h2dv_N hcov_N
  set r1N := A.card + dvN - nN / 2
  set r2N := nN / 2 - dvN
  have hr1N_q : (r1N : ℚ) = (wA + dv - 1 / 2) * n := by
    have h1 : 2 * r1N + nN = 2 * (A.card + dvN) := by omega
    have h2 : 2 * (r1N : ℚ) + n = 2 * ((A.card : ℚ) + (dvN : ℚ)) := by
      dsimp only [n]; exact_mod_cast h1
    dsimp only [wA, dv]; field_simp; linarith only [h2]
  have hr2N_q : (r2N : ℚ) = (1 / 2 - dv) * n := by
    have h1 : 2 * r2N + 2 * dvN = nN := by omega
    have h2 : 2 * (r2N : ℚ) + 2 * (dvN : ℚ) = n := by
      dsimp only [n]; exact_mod_cast h1
    dsimp only [dv]; field_simp; linarith only [h2]
  constructor
  · intro hc1_q
    have hc1_N : r1N * dvN ≤ sxN := by
      have hq : (r1N : ℚ) * (dvN : ℚ) ≤ (sxN : ℚ) := by
        have h1 : (r1N : ℚ) * (dvN : ℚ) = (wA + dv - 1 / 2) * dv * n ^ 2 := by
          rw [hr1N_q]; dsimp only [dv]; field_simp
        have h2 : (sxN : ℚ) = sx * n ^ 2 := by dsimp only [sx]; field_simp
        rw [h1, h2]; exact mul_le_mul_of_nonneg_right hc1_q (by positivity)
      exact_mod_cast hq
    have hltN := hN1 hc1_N
    have hltQ : n ^ 2 * (sxN : ℚ) + 50 * (r1N : ℚ) * (sx2N : ℚ) < 50 * (sxN : ℚ) ^ 2 := by
      dsimp only [n]; exact_mod_cast hltN
    have hn4 : (0 : ℚ) < 50 * n ^ 4 := by positivity
    rw [← mul_lt_mul_iff_left₀ hn4]
    have hlhs : 50 * n ^ 4 * (sx / 50 + (wA + dv - 1 / 2) * sx2) =
        n ^ 2 * (sxN : ℚ) + 50 * (r1N : ℚ) * (sx2N : ℚ) := by
      rw [hr1N_q]; dsimp only [sx, sx2]; field_simp
    have hrhs : 50 * n ^ 4 * sx ^ 2 = 50 * (sxN : ℚ) ^ 2 := by dsimp only [sx]; field_simp
    linarith only [hltQ, hlhs, hrhs]
  · intro hc2_q
    have hc2_N : sxN ≤ r1N * dvN := by
      have hq : (sxN : ℚ) ≤ (r1N : ℚ) * (dvN : ℚ) := by
        have h1 : (r1N : ℚ) * (dvN : ℚ) = (wA + dv - 1 / 2) * dv * n ^ 2 := by
          rw [hr1N_q]; dsimp only [dv]; field_simp
        have h2 : (sxN : ℚ) = sx * n ^ 2 := by dsimp only [sx]; field_simp
        rw [h1, h2]; exact mul_le_mul_of_nonneg_right hc2_q (by positivity)
      exact_mod_cast hq
    have hltN := hN2 hc2_N
    have hsx_le_Ad : sxN ≤ A.card * dvN := by
      have : r1N ≤ A.card := by omega
      nlinarith
    have hltQ : n ^ 2 * ((A.card : ℚ) * (dvN : ℚ) - (sxN : ℚ)) + 50 * (r2N : ℚ) * (sx2N : ℚ) <
        50 * (r2N : ℚ) * (dvN : ℚ) * (sxN : ℚ) := by
      have hq : ((nN ^ 2 * (A.card * dvN - sxN) + 50 * r2N * sx2N : ℕ) : ℚ) <
          ((50 * r2N * dvN * sxN : ℕ) : ℚ) := by exact_mod_cast hltN
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hsx_le_Ad, Nat.cast_mul,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hq
      norm_num at hq; dsimp only [n]; exact hq
    have hn4 : (0 : ℚ) < 50 * n ^ 4 := by positivity
    rw [← mul_lt_mul_iff_left₀ hn4]
    have hlhs : 50 * n ^ 4 * ((wA * dv - sx) / 50 + (1 / 2 - dv) * sx2) =
        n ^ 2 * ((A.card : ℚ) * (dvN : ℚ) - (sxN : ℚ)) + 50 * (r2N : ℚ) * (sx2N : ℚ) := by
      rw [hr2N_q]; dsimp only [wA, dv, sx, sx2]; field_simp
    have hrhs : 50 * n ^ 4 * ((1 / 2 - dv) * dv * sx) =
        50 * (r2N : ℚ) * (dvN : ℚ) * (sxN : ℚ) := by
      rw [hr2N_q]; dsimp only [dv, sx]; field_simp
    linarith only [hltQ, hlhs, hrhs]

/-- Casts the integer `C₄` bound `4 * Q^2 ≤ (B * C - eBC) * s2` into normalized `ℚ`. -/
lemma h4Q_cast_rat {nN QN BN CN eBCN s2N : ℕ} (hn_pos : 0 < nN) (heBC_le : eBCN ≤ BN * CN)
    (h4Q : 4 * QN ^ 2 ≤ (BN * CN - eBCN) * s2N) :
    let n : ℚ := (nN : ℚ)
    4 * ((QN : ℚ) / n ^ 3) ^ 2 ≤
      (((BN : ℚ) / n) * ((CN : ℚ) / n) - (eBCN : ℚ) / n ^ 2) * ((s2N : ℚ) / n ^ 4) := by
  dsimp only
  have hn0 : (0 : ℚ) < (nN : ℚ) := Nat.cast_pos.mpr hn_pos
  have h1 : (4 : ℚ) * (QN : ℚ) ^ 2 ≤ ((BN : ℚ) * (CN : ℚ) - (eBCN : ℚ)) * (s2N : ℚ) := by
    have hq : ((4 * QN ^ 2 : ℕ) : ℚ) ≤ (((BN * CN - eBCN) * s2N : ℕ) : ℚ) := by exact_mod_cast h4Q
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_sub heBC_le, Nat.cast_mul] at hq
    norm_num at hq; exact hq
  have hn6 : (0 : ℚ) < (nN : ℚ) ^ 6 := by positivity
  rw [← mul_le_mul_iff_left₀ hn6]
  have hlhs : (nN : ℚ) ^ 6 * (4 * ((QN : ℚ) / (nN : ℚ) ^ 3) ^ 2) = 4 * (QN : ℚ) ^ 2 := by field_simp
  have hrhs : (nN : ℚ) ^ 6 * ((((BN : ℚ) / (nN : ℚ)) * ((CN : ℚ) / (nN : ℚ)) -
      (eBCN : ℚ) / (nN : ℚ) ^ 2) * ((s2N : ℚ) / (nN : ℚ) ^ 4)) =
      ((BN : ℚ) * (CN : ℚ) - (eBCN : ℚ)) * (s2N : ℚ) := by field_simp
  linarith only [h1, hlhs, hrhs]

/-- Step 4 (Single-class normalized `ℚ` gap inequality):
    for any permutation `(A, B, C)` of `(C₀, C₁, C₂)` in the `e ≤ 6001/50000` box,
    `102/1000000 ≤ (51/5) * (var_BA + var_CA) + 6 * (var_AB + var_AC)`. -/
lemma class_gap_rat {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (heven : 2 ∣ Fintype.card V)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hn_pos : 0 < Fintype.card V)
    {A B C : Finset V}
    (hdAB : Disjoint A B) (hdAC : Disjoint A C) (hdBC : Disjoint B C)
    (huniv : A ∪ B ∪ C = Finset.univ)
    (hIA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hWA_lo : (3331 / 10000 : ℚ) ≤ (A.card : ℚ) / Fintype.card V)
    (hWA_hi : (A.card : ℚ) / Fintype.card V ≤ 33345 / 100000)
    (hWB_lo : (3331 / 10000 : ℚ) ≤ (B.card : ℚ) / Fintype.card V)
    (hWB_hi : (B.card : ℚ) / Fintype.card V ≤ 33345 / 100000)
    (hWC_lo : (3331 / 10000 : ℚ) ≤ (C.card : ℚ) / Fintype.card V)
    (hWC_hi : (C.card : ℚ) / Fintype.card V ≤ 33345 / 100000)
    (heAB_lo : (39958 / 1000000 : ℚ) ≤
      ((∑ u ∈ A, (B.filter (G.Adj u)).card : ℕ) : ℚ) / (Fintype.card V : ℚ) ^ 2)
    (heAB_hi : ((∑ u ∈ A, (B.filter (G.Adj u)).card : ℕ) : ℚ) / (Fintype.card V : ℚ) ^ 2 ≤
      40062 / 1000000)
    (heAC_lo : (39958 / 1000000 : ℚ) ≤
      ((∑ u ∈ A, (C.filter (G.Adj u)).card : ℕ) : ℚ) / (Fintype.card V : ℚ) ^ 2)
    (heAC_hi : ((∑ u ∈ A, (C.filter (G.Adj u)).card : ℕ) : ℚ) / (Fintype.card V : ℚ) ^ 2 ≤
      40062 / 1000000)
    (heBC_lo : (39958 / 1000000 : ℚ) ≤
      ((∑ u ∈ B, (C.filter (G.Adj u)).card : ℕ) : ℚ) / (Fintype.card V : ℚ) ^ 2)
    (heBC_hi : ((∑ u ∈ B, (C.filter (G.Adj u)).card : ℕ) : ℚ) / (Fintype.card V : ℚ) ^ 2 ≤
      40062 / 1000000)
    (h4Q : 4 * (∑ x ∈ A, (B.filter (G.Adj x)).card * (C.filter (G.Adj x)).card) ^ 2 ≤
      (B.card * C.card - ∑ u ∈ B, (C.filter (G.Adj u)).card) *
        ∑ v ∈ A, ∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card ^ 2) :
    let n : ℚ := Fintype.card V
    let wA : ℚ := A.card / n; let wB : ℚ := B.card / n; let wC : ℚ := C.card / n
    let eAB : ℚ := ((∑ u ∈ A, (B.filter (G.Adj u)).card : ℕ) : ℚ) / n ^ 2
    let eAC : ℚ := ((∑ u ∈ A, (C.filter (G.Adj u)).card : ℕ) : ℚ) / n ^ 2
    let var_BA := (1 / n) * ∑ v ∈ A, ((B.filter (G.Adj v)).card / n - eAB / wA) ^ 2
    let var_CA := (1 / n) * ∑ v ∈ A, ((C.filter (G.Adj v)).card / n - eAC / wA) ^ 2
    let var_AB := (1 / n) * ∑ y ∈ B, ((A.filter (G.Adj y)).card / n - eAB / wB) ^ 2
    let var_AC := (1 / n) * ∑ z ∈ C, ((A.filter (G.Adj z)).card / n - eAC / wC) ^ 2
    (102 / 1000000 : ℚ) ≤ (51 / 5) * (var_BA + var_CA) + 6 * (var_AB + var_AC) := by
  dsimp only
  set nN := Fintype.card V
  set n : ℚ := (nN : ℚ)
  have hn0 : (0 : ℚ) < n := Nat.cast_pos.mpr hn_pos
  set wA : ℚ := (A.card : ℚ) / n
  set wB : ℚ := (B.card : ℚ) / n
  set wC : ℚ := (C.card : ℚ) / n
  set eAB : ℚ := ((∑ u ∈ A, (B.filter (G.Adj u)).card : ℕ) : ℚ) / n ^ 2
  set eAC : ℚ := ((∑ u ∈ A, (C.filter (G.Adj u)).card : ℕ) : ℚ) / n ^ 2
  set eBC : ℚ := ((∑ u ∈ B, (C.filter (G.Adj u)).card : ℕ) : ℚ) / n ^ 2
  have hWA_lo' : 3331 / 10000 ≤ wA := hWA_lo
  have hWA_hi' : wA ≤ 33345 / 100000 := hWA_hi
  have hWB_lo' : 3331 / 10000 ≤ wB := hWB_lo
  have hWB_hi' : wB ≤ 33345 / 100000 := hWB_hi
  have hWC_lo' : 3331 / 10000 ≤ wC := hWC_lo
  have hWC_hi' : wC ≤ 33345 / 100000 := hWC_hi
  have heAB_lo' : 39958 / 1000000 ≤ eAB := heAB_lo
  have heAB_hi' : eAB ≤ 40062 / 1000000 := heAB_hi
  have heAC_lo' : 39958 / 1000000 ≤ eAC := heAC_lo
  have heAC_hi' : eAC ≤ 40062 / 1000000 := heAC_hi
  have heBC_lo' : 39958 / 1000000 ≤ eBC := heBC_lo
  have heBC_hi' : eBC ≤ 40062 / 1000000 := heBC_hi
  have hwA_pos : 0 < wA := by linarith only [hWA_lo']
  have hwB_pos : 0 < wB := by linarith only [hWB_lo']
  have hwC_pos : 0 < wC := by linarith only [hWC_lo']
  have hA0 : (A.card : ℚ) ≠ 0 := by
    intro h0; have : wA = 0 := by dsimp only [wA]; rw [h0, zero_div]
    linarith only [hwA_pos, this]
  have h2A : 2 * A.card < nN := by
    have h1 : (2 * A.card : ℚ) < (nN : ℚ) := by
      have h2 : wA < 1 / 2 := by linarith only [hWA_hi']
      dsimp only [wA] at h2; rw [div_lt_iff₀ hn0] at h2
      dsimp only [n] at h2; linarith only [h2]
    exact_mod_cast h1
  set mu_dv : ℚ := (eAB + eAC) / wA
  set r1_0 : ℚ := wA + mu_dv - 1 / 2
  set mu_sx : ℚ := eAB ^ 2 / (wA * wB) + eAC ^ 2 / (wA * wC)
  set Q0 : ℚ := mu_sx * (mu_sx - 1 / 50)
  have hmdv_lo : 2396 / 10000 ≤ mu_dv := by
    dsimp only [mu_dv]; rw [le_div_iff₀ hwA_pos]; nlinarith only [hWA_hi', heAB_lo', heAC_lo']
  have hmdv_hi : mu_dv ≤ 2406 / 10000 := by
    dsimp only [mu_dv]; rw [div_le_iff₀ hwA_pos]; nlinarith only [hWA_lo', heAB_hi', heAC_hi']
  have hmsx_lo : 2871 / 100000 ≤ mu_sx := by
    have h1 : (39958 / 1000000 : ℚ) ^ 2 / (33345 / 100000) ^ 2 ≤ eAB ^ 2 / (wA * wB) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [hWA_lo', hWA_hi', hWB_lo', hWB_hi', heAB_lo']
    have h2 : (39958 / 1000000 : ℚ) ^ 2 / (33345 / 100000) ^ 2 ≤ eAC ^ 2 / (wA * wC) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [hWA_lo', hWA_hi', hWC_lo', hWC_hi', heAC_lo']
    dsimp only [mu_sx]; linarith only [h1, h2]
  have hmsx_hi : mu_sx ≤ 2893 / 100000 := by
    have h1 : eAB ^ 2 / (wA * wB) ≤ (40062 / 1000000 : ℚ) ^ 2 / (3331 / 10000) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hWA_lo', hWB_lo', heAB_lo', heAB_hi']
    have h2 : eAC ^ 2 / (wA * wC) ≤ (40062 / 1000000 : ℚ) ^ 2 / (3331 / 10000) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hWA_lo', hWC_lo', heAC_lo', heAC_hi']
    dsimp only [mu_sx]; linarith only [h1, h2]
  let dB : V → ℚ := fun v => ((B.filter (G.Adj v)).card : ℚ) / n
  let dC : V → ℚ := fun v => ((C.filter (G.Adj v)).card : ℚ) / n
  let dv : V → ℚ := fun v => ((Finset.univ.filter (G.Adj v)).card : ℚ) / n
  let sx : V → ℚ := fun v =>
    ((∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card : ℕ) : ℚ) / n ^ 2
  let sx2 : V → ℚ := fun v =>
    ((∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card ^ 2 : ℕ) : ℚ) / n ^ 3
  set var_BA : ℚ := (1 / n) * ∑ v ∈ A, (dB v - eAB / wA) ^ 2
  set var_CA : ℚ := (1 / n) * ∑ v ∈ A, (dC v - eAC / wA) ^ 2
  set var_AB : ℚ := (1 / n) * ∑ y ∈ B, (((A.filter (G.Adj y)).card : ℚ) / n - eAB / wB) ^ 2
  set var_AC : ℚ := (1 / n) * ∑ z ∈ C, (((A.filter (G.Adj z)).card : ℚ) / n - eAC / wC) ^ 2
  set QA : ℚ := (1 / n) * ∑ v ∈ A, dB v * dC v
  set s2A : ℚ := (1 / n) * ∑ v ∈ A, sx2 v
  set cov : ℚ := (1 / n) * ∑ v ∈ A, (dB v - eAB / wA) * (dC v - eAC / wA)
  set var_sx : ℚ := (1 / n) * ∑ v ∈ A, (sx v - mu_sx) ^ 2
  have hvar_BA_nn : 0 ≤ var_BA := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hvar_CA_nn : 0 ≤ var_CA := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hvar_AB_nn : 0 ≤ var_AB := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hvar_AC_nn : 0 ≤ var_AC := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hvar_sx_nn : 0 ≤ var_sx := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Basic vertex identities for v ∈ A
  have hdv_eq : ∀ v ∈ A, dv v = dB v + dC v := by
    intro v hv
    have hA0 : (A.filter (G.Adj v)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun w hw => hIA v hv w hw
    have hd1 : Disjoint (A.filter (G.Adj v)) (B.filter (G.Adj v)) :=
      hdAB.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hd2 : Disjoint ((A ∪ B).filter (G.Adj v)) (C.filter (G.Adj v)) :=
      (Finset.disjoint_union_left.mpr ⟨hdAC, hdBC⟩).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard : (Finset.univ.filter (G.Adj v)).card =
        (B.filter (G.Adj v)).card + (C.filter (G.Adj v)).card := by
      rw [← huniv, Finset.filter_union, Finset.card_union_of_disjoint hd2,
        Finset.filter_union, Finset.card_union_of_disjoint hd1, hA0, zero_add]
    dsimp only [dv, dB, dC]
    rw [hcard]; push_cast; ring
  have hsx_decomp : ∀ v ∈ A,
      sx v = (1 / n) * ∑ y ∈ B.filter (G.Adj v), ((A.filter (G.Adj y)).card : ℚ) / n +
             (1 / n) * ∑ z ∈ C.filter (G.Adj v), ((A.filter (G.Adj z)).card : ℚ) / n :=
    fun _ hv => sx_decomp_rat G hdAB hdAC hdBC huniv hIA hv
  -- Sums of dB, dC, dv, sx over A
  have hsum_dB : (1 / n) * ∑ v ∈ A, dB v = eAB := by
    dsimp only [dB, eAB]; rw [← Finset.sum_div]; push_cast; ring
  have hsum_dC : (1 / n) * ∑ v ∈ A, dC v = eAC := by
    dsimp only [dC, eAC]; rw [← Finset.sum_div]; push_cast; ring
  have hsum_u : (1 / n) * ∑ v ∈ A, (mu_dv - dv v) = 0 := by
    have h1 : ∑ v ∈ A, (mu_dv - dv v) = ∑ v ∈ A, (mu_dv - dB v - dC v) :=
      Finset.sum_congr rfl fun v hv => by rw [hdv_eq v hv]; ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_sub, mul_sub]
    have hA : (1 / n) * ((A.card : ℚ) * mu_dv) = eAB + eAC := by
      dsimp only [mu_dv, wA]; field_simp
    linarith only [hA, hsum_dB, hsum_dC]
  have hcov_id : QA = eAB * eAC / wA + cov := by
    have h1 : ∑ v ∈ A, (dB v - eAB / wA) * (dC v - eAC / wA) =
        ∑ v ∈ A, dB v * dC v - (eAC / wA) * ∑ v ∈ A, dB v -
        (eAB / wA) * ∑ v ∈ A, dC v + (A.card : ℚ) * (eAB / wA) * (eAC / wA) := by
      have hpt : ∀ v ∈ A, (dB v - eAB / wA) * (dC v - eAC / wA) =
          dB v * dC v - (eAC / wA) * dB v - (eAB / wA) * dC v + (eAB / wA) * (eAC / wA) :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    dsimp only [cov, QA]
    rw [h1, mul_add, mul_sub, mul_sub]
    have hA : (1 / n) * ((A.card : ℚ) * (eAB / wA) * (eAC / wA)) = eAB * eAC / wA := by
      dsimp only [wA]; field_simp
    have h2 : (1 / n) * ((eAC / wA) * ∑ v ∈ A, dB v) = eAB * eAC / wA := by
      rw [mul_left_comm, hsum_dB]; ring
    have h3 : (1 / n) * ((eAB / wA) * ∑ v ∈ A, dC v) = eAB * eAC / wA := by
      rw [mul_left_comm, hsum_dC]; ring
    linarith only [hA, h2, h3]
  have hcov_le : 2 * cov ≤ var_BA + var_CA := by
    have hnn : 0 ≤ (1 / n) * ∑ v ∈ A, ((dB v - eAB / wA) - (dC v - eAC / wA)) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hexp : ∑ v ∈ A, ((dB v - eAB / wA) - (dC v - eAC / wA)) ^ 2 =
        ∑ v ∈ A, (dB v - eAB / wA) ^ 2 - 2 * ∑ v ∈ A, (dB v - eAB / wA) * (dC v - eAC / wA) +
        ∑ v ∈ A, (dC v - eAC / wA) ^ 2 := by
      have hpt : ∀ v ∈ A, ((dB v - eAB / wA) - (dC v - eAC / wA)) ^ 2 =
          (dB v - eAB / wA) ^ 2 - 2 * ((dB v - eAB / wA) * (dC v - eAC / wA)) +
          (dC v - eAC / wA) ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, mul_add, mul_sub] at hnn
    have h2c : (1 / n) * (2 * ∑ v ∈ A, (dB v - eAB / wA) * (dC v - eAC / wA)) = 2 * cov := by
      dsimp only [cov]; ring
    linarith only [hnn, h2c]
  have hvar_dv_id : (1 / n) * ∑ v ∈ A, (mu_dv - dv v) ^ 2 = var_BA + var_CA + 2 * cov := by
    have h1 : ∑ v ∈ A, (mu_dv - dv v) ^ 2 =
        ∑ v ∈ A, ((dB v - eAB / wA) + (dC v - eAC / wA)) ^ 2 := by
      apply Finset.sum_congr rfl; intro v hv
      rw [hdv_eq v hv]; dsimp only [mu_dv]; ring
    rw [h1]
    have hexp : ∑ v ∈ A, ((dB v - eAB / wA) + (dC v - eAC / wA)) ^ 2 =
        ∑ v ∈ A, (dB v - eAB / wA) ^ 2 + 2 * ∑ v ∈ A, (dB v - eAB / wA) * (dC v - eAC / wA) +
        ∑ v ∈ A, (dC v - eAC / wA) ^ 2 := by
      have hpt : ∀ v ∈ A, ((dB v - eAB / wA) + (dC v - eAC / wA)) ^ 2 =
          (dB v - eAB / wA) ^ 2 + 2 * ((dB v - eAB / wA) * (dC v - eAC / wA)) +
          (dC v - eAC / wA) ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [var_BA, var_CA, cov]
    rw [hexp]; ring
  -- Exact sum of sx over A: (1/n) * ∑ sx = wA * mu_sx + var_AB + var_AC
  have hsum_sx : (1 / n) * ∑ v ∈ A, sx v = wA * mu_sx + var_AB + var_AC := by
    have hB_pos : 0 < B.card := by
      have h1 : (0 : ℚ) < (B.card : ℚ) := by
        have : 0 < (B.card : ℚ) / n := hwB_pos
        rwa [div_pos_iff_of_pos_right hn0] at this
      exact_mod_cast h1
    have hC_pos : 0 < C.card := by
      have h1 : (0 : ℚ) < (C.card : ℚ) := by
        have : 0 < (C.card : ℚ) / n := hwC_pos
        rwa [div_pos_iff_of_pos_right hn0] at this
      exact_mod_cast h1
    have hB_id := bipartite_D2_var_id G hn_pos A B hB_pos
    have hC_id := bipartite_D2_var_id G hn_pos A C hC_pos
    dsimp only at hB_id hC_id
    have hsum_split : (1 / n) * ∑ v ∈ A, sx v =
        (1 / n) * ∑ v ∈ A, ((1 / n) * ∑ y ∈ B.filter (G.Adj v), ((A.filter (G.Adj y)).card : ℚ) / n) +
        (1 / n) * ∑ v ∈ A, ((1 / n) * ∑ z ∈ C.filter (G.Adj v), ((A.filter (G.Adj z)).card : ℚ) / n) := by
      rw [Finset.sum_congr rfl hsx_decomp, Finset.sum_add_distrib, mul_add]
    have hmu : wA * mu_sx = eAB ^ 2 / wB + eAC ^ 2 / wC := by
      dsimp only [mu_sx]; field_simp
    have hB_id' : (1 / n) * ∑ v ∈ A, ((1 / n) * ∑ y ∈ B.filter (G.Adj v), ((A.filter (G.Adj y)).card : ℚ) / n) =
        eAB ^ 2 / wB + var_AB := hB_id
    have hC_id' : (1 / n) * ∑ v ∈ A, ((1 / n) * ∑ z ∈ C.filter (G.Adj v), ((A.filter (G.Adj z)).card : ℚ) / n) =
        eAC ^ 2 / wC + var_AC := hC_id
    linarith only [hsum_split, hB_id', hC_id', hmu]
  -- Pure-ℚ bound on var_sx
  have hvar_sx_le : var_sx ≤
      (16 / 3) * (40062 / 1000000 / (3331 / 10000)) ^ 2 * (var_BA + var_CA) +
      (16 / 5) * (40062 / 1000000) * (var_AB + var_AC) := by
    let E_B : V → ℚ := fun v => (1 / n) * ∑ y ∈ B.filter (G.Adj v), (((A.filter (G.Adj y)).card : ℚ) / n - eAB / wB)
    let E_C : V → ℚ := fun v => (1 / n) * ∑ z ∈ C.filter (G.Adj v), (((A.filter (G.Adj z)).card : ℚ) / n - eAC / wC)
    have hpt : ∀ v ∈ A, (sx v - mu_sx) ^ 2 ≤
        (16 / 3) * ((eAB / wB) * (dB v - eAB / wA)) ^ 2 +
        (16 / 3) * ((eAC / wC) * (dC v - eAC / wA)) ^ 2 +
        (16 / 5) * (E_B v) ^ 2 + (16 / 5) * (E_C v) ^ 2 := by
      intro v hv
      have hdecomp : sx v - mu_sx =
          (eAB / wB) * (dB v - eAB / wA) + (eAC / wC) * (dC v - eAC / wA) + E_B v + E_C v := by
        have hEB : E_B v = (1 / n) * ∑ y ∈ B.filter (G.Adj v), ((A.filter (G.Adj y)).card : ℚ) / n -
            (eAB / wB) * dB v := by
          dsimp only [E_B, dB]
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
        have hEC : E_C v = (1 / n) * ∑ z ∈ C.filter (G.Adj v), ((A.filter (G.Adj z)).card : ℚ) / n -
            (eAC / wC) * dC v := by
          dsimp only [E_C, dC]
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
        rw [hsx_decomp v hv, hEB, hEC]
        dsimp only [mu_sx]; ring
      rw [hdecomp]
      exact sq_add_four_le _ _ _ _
    have hsum_le := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (show (0 : ℚ) ≤ 1 / n by positivity)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      mul_add, mul_add, mul_add] at hsum_le
    have hEB_le := neighbor_centered_sq_le G hn_pos A B (eAB / wB)
    have hEC_le := neighbor_centered_sq_le G hn_pos A C (eAC / wC)
    have h1 : (1 / n) * ∑ v ∈ A, (16 / 3) * ((eAB / wB) * (dB v - eAB / wA)) ^ 2 =
        (16 / 3) * (eAB / wB) ^ 2 * var_BA := by
      have : ∀ v ∈ A, (16 / 3) * ((eAB / wB) * (dB v - eAB / wA)) ^ 2 =
          ((16 / 3) * (eAB / wB) ^ 2) * (dB v - eAB / wA) ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum]; dsimp only [var_BA]; ring
    have h2 : (1 / n) * ∑ v ∈ A, (16 / 3) * ((eAC / wC) * (dC v - eAC / wA)) ^ 2 =
        (16 / 3) * (eAC / wC) ^ 2 * var_CA := by
      have : ∀ v ∈ A, (16 / 3) * ((eAC / wC) * (dC v - eAC / wA)) ^ 2 =
          ((16 / 3) * (eAC / wC) ^ 2) * (dC v - eAC / wA) ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum]; dsimp only [var_CA]; ring
    have h3 : (1 / n) * ∑ v ∈ A, (16 / 5) * (E_B v) ^ 2 ≤ (16 / 5) * eAB * var_AB := by
      rw [← Finset.mul_sum, mul_left_comm]
      have h3' := mul_le_mul_of_nonneg_left hEB_le (show (0 : ℚ) ≤ 16 / 5 by norm_num)
      dsimp only [E_B, var_AB, eAB] at h3' ⊢
      linarith
    have h4 : (1 / n) * ∑ v ∈ A, (16 / 5) * (E_C v) ^ 2 ≤ (16 / 5) * eAC * var_AC := by
      rw [← Finset.mul_sum, mul_left_comm]
      have h4' := mul_le_mul_of_nonneg_left hEC_le (show (0 : ℚ) ≤ 16 / 5 by norm_num)
      dsimp only [E_C, var_AC, eAC] at h4' ⊢
      linarith
    have heAB_wB : eAB / wB ≤ 40062 / 1000000 / (3331 / 10000) := by
      rw [div_le_div_iff₀ hwB_pos (by norm_num)]; nlinarith only [hWB_lo', heAB_hi']
    have heAC_wC : eAC / wC ≤ 40062 / 1000000 / (3331 / 10000) := by
      rw [div_le_div_iff₀ hwC_pos (by norm_num)]; nlinarith only [hWC_lo', heAC_hi']
    have hsqB : (eAB / wB) ^ 2 ≤ (40062 / 1000000 / (3331 / 10000)) ^ 2 := by
      nlinarith only [heAB_wB, div_nonneg (show 0 ≤ eAB by linarith only [heAB_lo']) (le_of_lt hwB_pos)]
    have hsqC : (eAC / wC) ^ 2 ≤ (40062 / 1000000 / (3331 / 10000)) ^ 2 := by
      nlinarith only [heAC_wC, div_nonneg (show 0 ≤ eAC by linarith only [heAC_lo']) (le_of_lt hwC_pos)]
    have h1' : (16 / 3) * (eAB / wB) ^ 2 * var_BA ≤
        (16 / 3) * (40062 / 1000000 / (3331 / 10000)) ^ 2 * var_BA := by
      nlinarith only [hsqB, hvar_BA_nn]
    have h2' : (16 / 3) * (eAC / wC) ^ 2 * var_CA ≤
        (16 / 3) * (40062 / 1000000 / (3331 / 10000)) ^ 2 * var_CA := by
      nlinarith only [hsqC, hvar_CA_nn]
    have h3' : (16 / 5) * eAB * var_AB ≤ (16 / 5) * (40062 / 1000000) * var_AB := by
      nlinarith only [heAB_hi', hvar_AB_nn]
    have h4' : (16 / 5) * eAC * var_AC ≤ (16 / 5) * (40062 / 1000000) * var_AC := by
      nlinarith only [heAC_hi', hvar_AC_nn]
    dsimp only [var_sx]
    linarith only [hsum_le, h1, h2, h3, h4, h1', h2', h3', h4']
  -- Sum the pointwise sx2 upper bound over v ∈ A!
  have hs2_ub : s2A ≤ (wA * Q0 + (2 * mu_sx - 1 / 50) * (var_AB + var_AC) + var_sx) / r1_0 +
      (1081 / 300) * (var_BA + var_CA + 2 * cov) + (283 / 10) * var_sx := by
    have hpt : ∀ v ∈ A, sx2 v ≤
        (sx v * (sx v - 1 / 50)) / r1_0 + Q0 * (mu_dv - dv v) / r1_0 ^ 2 +
        (1081 / 300) * (mu_dv - dv v) ^ 2 + (283 / 10) * (sx v - mu_sx) ^ 2 := by
      intro v hv
      obtain ⟨hdv_lt, hsx2_le_v, hS2_v⟩ :=
        neighborhood_bot_weighted_rat G hTF heven hα hH hn_pos hIA h2A hv
      exact sx2_pointwise_rat hWA_lo' hWA_hi' hmdv_lo hmdv_hi hmsx_lo hmsx_hi
        (div_nonneg (Nat.cast_nonneg _) (le_of_lt hn0)) hdv_lt
        (div_nonneg (Nat.cast_nonneg _) (sq_nonneg n))
        (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hn0) 3)) hsx2_le_v hS2_v
    have hsum_le := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt)
      (div_nonneg zero_le_one (le_of_lt hn0))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      mul_add, mul_add, mul_add] at hsum_le
    -- Evaluate each of the 4 summed terms
    have hT1 : (1 / n) * ∑ v ∈ A, sx v * (sx v - 1 / 50) / r1_0 =
        (wA * Q0 + (2 * mu_sx - 1 / 50) * (var_AB + var_AC) + var_sx) / r1_0 := by
      have h1 : ∀ v ∈ A, sx v * (sx v - 1 / 50) =
          Q0 + (2 * mu_sx - 1 / 50) * (sx v - mu_sx) + (sx v - mu_sx) ^ 2 := fun v _ => by
        dsimp only [Q0]; ring
      rw [← Finset.sum_div, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have hsub : (1 / n) * ∑ v ∈ A, (sx v - mu_sx) = var_AB + var_AC := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
        have hA : (1 / n) * ((A.card : ℚ) * mu_sx) = wA * mu_sx := by dsimp only [wA]; ring
        linarith only [hA, hsum_sx]
      have hA0 : (1 / n) * ((A.card : ℚ) * Q0) = wA * Q0 := by dsimp only [wA]; ring
      dsimp only [var_sx]
      have hrew : (1 / n) * (((A.card : ℚ) * Q0 + (2 * mu_sx - 1 / 50) * ∑ v ∈ A, (sx v - mu_sx) +
          ∑ v ∈ A, (sx v - mu_sx) ^ 2) / r1_0) =
          ((1 / n) * ((A.card : ℚ) * Q0) + (2 * mu_sx - 1 / 50) * ((1 / n) * ∑ v ∈ A, (sx v - mu_sx)) +
          (1 / n) * ∑ v ∈ A, (sx v - mu_sx) ^ 2) / r1_0 := by ring
      rw [hrew, hA0, hsub]
    have hT2 : (1 / n) * ∑ v ∈ A, Q0 * (mu_dv - dv v) / r1_0 ^ 2 = 0 := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
      have : (1 / n) * (Q0 * (∑ v ∈ A, (mu_dv - dv v)) / r1_0 ^ 2) =
          (Q0 / r1_0 ^ 2) * ((1 / n) * ∑ v ∈ A, (mu_dv - dv v)) := by ring
      rw [this, hsum_u, mul_zero]
    have hT3 : (1 / n) * ∑ v ∈ A, (1081 / 300) * (mu_dv - dv v) ^ 2 =
        (1081 / 300) * (var_BA + var_CA + 2 * cov) := by
      rw [← Finset.mul_sum, ← hvar_dv_id]; ring
    have hT4 : (1 / n) * ∑ v ∈ A, (283 / 10) * (sx v - mu_sx) ^ 2 = (283 / 10) * var_sx := by
      rw [← Finset.mul_sum]; dsimp only [var_sx]; ring
    dsimp only [s2A]
    linarith only [hsum_le, hT1, hT2, hT3, hT4]
  -- Lower bound on s2A from 4 * QA^2 ≤ (wB * wC - eBC) * s2A
  have h4Q_rat : 4 * QA ^ 2 ≤ (wB * wC - eBC) * s2A := by
    have hQ_eq : QA = ((∑ x ∈ A, (B.filter (G.Adj x)).card * (C.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 3 := by
      dsimp only [QA, dB, dC]
      have : ∀ x ∈ A, (((B.filter (G.Adj x)).card : ℚ) / n) * (((C.filter (G.Adj x)).card : ℚ) / n) =
          (((B.filter (G.Adj x)).card * (C.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2 := by
        intro x _; rw [Nat.cast_mul]; ring
      rw [Finset.sum_congr rfl this, ← Finset.sum_div, Nat.cast_sum]; ring
    have hs2_eq : s2A = ((∑ v ∈ A, ∑ x ∈ A,
        (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card ^ 2 : ℕ) : ℚ) / n ^ 4 := by
      dsimp only [s2A, sx2]; rw [← Finset.sum_div, Nat.cast_sum]; ring
    have heBC_le : ∑ u ∈ B, (C.filter (G.Adj u)).card ≤ B.card * C.card := by
      calc ∑ u ∈ B, (C.filter (G.Adj u)).card ≤ ∑ _u ∈ B, C.card :=
            Finset.sum_le_sum fun u _ => Finset.card_le_card (Finset.filter_subset _ _)
        _ = B.card * C.card := by rw [Finset.sum_const, smul_eq_mul]
    rw [hQ_eq, hs2_eq]
    exact h4Q_cast_rat hn_pos heBC_le h4Q
  exact class_gap_combine hWA_lo' hWA_hi' hWB_lo' hWB_hi' hWC_lo' hWC_hi'
    heAB_lo' heAB_hi' heAC_lo' heAC_hi' heBC_lo' heBC_hi'
    hmdv_lo hmdv_hi hmsx_lo hmsx_hi
    hvar_BA_nn hvar_CA_nn hvar_AB_nn hvar_AC_nn hvar_sx_nn
    hcov_id hcov_le hvar_sx_le hs2_ub h4Q_rat

/-- Step 5 (Main unconditional density lower bound on `R2.H1.R1.H1`):
    every balanced sub-Petersen 3-colorable counterexample satisfies `6001 * n^2 < 50000 * e(G)`. -/
lemma density_lower_bound_6001_50000 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (h4 : 4 ∣ Fintype.card V)
    (he_lo : 3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    {C₀ C₁ C₂ : Finset V}
    (hd01 : Disjoint C₀ C₁) (hd02 : Disjoint C₀ C₂) (hd12 : Disjoint C₁ C₂)
    (huniv : C₀ ∪ C₁ ∪ C₂ = Finset.univ)
    (hI0 : ∀ x ∈ C₀, ∀ y ∈ C₀, ¬ G.Adj x y)
    (hI1 : ∀ x ∈ C₁, ∀ y ∈ C₁, ¬ G.Adj x y)
    (hI2 : ∀ x ∈ C₂, ∀ y ∈ C₂, ¬ G.Adj x y)
    (hcb : C₂.card ≤ C₁.card) (hba : C₁.card ≤ C₀.card)
    (h8a : 8 * C₀.card ≤ 3 * Fintype.card V) (h4c : Fintype.card V ≤ 4 * C₂.card)
    (he01_lb : C₁.card * Fintype.card V ^ 2 <
      25 * (Fintype.card V - 2 * C₀.card) * ∑ u ∈ C₀, (C₁.filter (G.Adj u)).card)
    (he02_lb : C₂.card * Fintype.card V ^ 2 <
      25 * (Fintype.card V - 2 * C₀.card) * ∑ u ∈ C₀, (C₂.filter (G.Adj u)).card)
    (he12_lb : C₂.card * Fintype.card V ^ 2 <
      25 * (Fintype.card V - 2 * C₁.card) * ∑ u ∈ C₁, (C₂.filter (G.Adj u)).card)
    (h4Q0 : 4 * (∑ x ∈ C₀, (C₁.filter (G.Adj x)).card * (C₂.filter (G.Adj x)).card) ^ 2 ≤
      (C₁.card * C₂.card - ∑ u ∈ C₁, (C₂.filter (G.Adj u)).card) *
        ∑ v ∈ C₀, ∑ x ∈ C₀, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card ^ 2)
    (h4Q1 : 4 * (∑ x ∈ C₁, (C₀.filter (G.Adj x)).card * (C₂.filter (G.Adj x)).card) ^ 2 ≤
      (C₀.card * C₂.card - ∑ u ∈ C₀, (C₂.filter (G.Adj u)).card) *
        ∑ v ∈ C₁, ∑ x ∈ C₁, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card ^ 2)
    (h4Q2 : 4 * (∑ x ∈ C₂, (C₀.filter (G.Adj x)).card * (C₁.filter (G.Adj x)).card) ^ 2 ≤
      (C₀.card * C₁.card - ∑ u ∈ C₀, (C₁.filter (G.Adj u)).card) *
        ∑ v ∈ C₂, ∑ x ∈ C₂, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card ^ 2) :
    6001 * Fintype.card V ^ 2 < 50000 * G.edgeSet.ncard := by
  by_contra hle
  push Not at hle
  set nN := Fintype.card V
  have hn_pos : 0 < nN := by
    by_contra h0
    have hn0 : nN = 0 := by omega
    have hcard : Fintype.card V = 0 := hn0
    have hne : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    have he0 : G.edgeSet.ncard = 0 := by
      have : G.edgeSet = ∅ := Set.eq_empty_of_forall_notMem fun e he => by
        rcases e with ⟨u, v⟩; exact hne.false u
      rw [this, Set.ncard_empty]
    omega
  have heven : 2 ∣ nN := dvd_trans ⟨2, by norm_num⟩ h4
  set n : ℚ := (nN : ℚ)
  have hn0 : (0 : ℚ) < n := Nat.cast_pos.mpr hn_pos
  have hsum_cardN : C₀.card + C₁.card + C₂.card = nN := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩)
    rw [Finset.card_union_of_disjoint hd01, huniv, Finset.card_univ] at h1
    omega
  have he_eq := edgeSet_ncard_eq_sum_three G hd01 hd02 hd12 huniv hI0 hI1 hI2
  set a : ℚ := (C₀.card : ℚ) / n
  set b : ℚ := (C₁.card : ℚ) / n
  set c : ℚ := (C₂.card : ℚ) / n
  set e01 : ℚ := ((∑ u ∈ C₀, (C₁.filter (G.Adj u)).card : ℕ) : ℚ) / n ^ 2
  set e02 : ℚ := ((∑ u ∈ C₀, (C₂.filter (G.Adj u)).card : ℕ) : ℚ) / n ^ 2
  set e12 : ℚ := ((∑ u ∈ C₁, (C₂.filter (G.Adj u)).card : ℕ) : ℚ) / n ^ 2
  have hsum_q : a + b + c = 1 := by
    dsimp only [a, b, c]; rw [← add_div, ← add_div, div_eq_one_iff_eq (ne_of_gt hn0)]
    dsimp only [n]; exact_mod_cast hsum_cardN
  have hcb_q : c ≤ b := div_le_div_of_nonneg_right (Nat.cast_le.mpr hcb) (le_of_lt hn0)
  have hba_q : b ≤ a := div_le_div_of_nonneg_right (Nat.cast_le.mpr hba) (le_of_lt hn0)
  have ha_hi_q : a ≤ 3 / 8 := by
    dsimp only [a]; rw [div_le_iff₀ hn0]
    have h1 : (8 * C₀.card : ℚ) ≤ (3 * nN : ℚ) := by exact_mod_cast h8a
    dsimp only [n]; linarith only [h1]
  have hc_lo_q : 1 / 4 ≤ c := by
    dsimp only [c]; rw [le_div_iff₀ hn0]
    have h1 : (nN : ℚ) ≤ (4 * C₂.card : ℚ) := by exact_mod_cast h4c
    dsimp only [n]; linarith only [h1]
  have h2a_N : 2 * C₀.card ≤ nN := by omega
  have h2b_N : 2 * C₁.card ≤ nN := by omega
  have he01_q : b < 25 * (1 - 2 * a) * e01 := bipartite_lb_rat hn_pos h2a_N he01_lb
  have he02_q : c < 25 * (1 - 2 * a) * e02 := bipartite_lb_rat hn_pos h2a_N he02_lb
  have he12_q : c < 25 * (1 - 2 * b) * e12 := bipartite_lb_rat hn_pos h2b_N he12_lb
  have he_le_q : e01 + e02 + e12 ≤ 6001 / 50000 := by
    have hq : (50000 : ℚ) * ((G.edgeSet.ncard : ℕ) : ℚ) ≤ (6001 : ℚ) * n ^ 2 := by
      dsimp only [n]; exact_mod_cast hle
    rw [he_eq, Nat.cast_add, Nat.cast_add] at hq
    dsimp only [e01, e02, e12]
    rw [← add_div, ← add_div, div_le_iff₀ (by positivity)]
    linarith only [hq]
  -- Apply Step 1 (box bounds + 6-excess sum bound)
  obtain ⟨hc_lo, ha_hi, he01_lo, he01_hi, he02_lo, he02_hi, he12_lo, he12_hi, hex6⟩ :=
    part_edge_box_bounds hsum_q hcb_q hba_q ha_hi_q hc_lo_q he01_q he02_q he12_q he_le_q
  have ha_lo : (3331 / 10000 : ℚ) ≤ a := by linarith only [hc_lo, hcb_q, hba_q]
  have hb_lo : (3331 / 10000 : ℚ) ≤ b := by linarith only [hc_lo, hcb_q]
  have hb_hi : b ≤ 33345 / 100000 := by linarith only [ha_hi, hba_q]
  have hc_hi : c ≤ 33345 / 100000 := by linarith only [ha_hi, hba_q, hcb_q]
  -- Edge symmetry for reversed pairs (works uniformly on both n and Fintype.card V)
  have hs01N : ∑ u ∈ C₁, (C₀.filter (G.Adj u)).card = ∑ u ∈ C₀, (C₁.filter (G.Adj u)).card :=
    (sum_deg_symm G C₀ C₁).symm
  have hs02N : ∑ u ∈ C₂, (C₀.filter (G.Adj u)).card = ∑ u ∈ C₀, (C₂.filter (G.Adj u)).card :=
    (sum_deg_symm G C₀ C₂).symm
  have hs12N : ∑ u ∈ C₂, (C₁.filter (G.Adj u)).card = ∑ u ∈ C₁, (C₂.filter (G.Adj u)).card :=
    (sum_deg_symm G C₁ C₂).symm
  -- Apply bipartite_deg_sq_upper + bipartite_var_bound_rat in all 6 directions!
  have h2a : 2 * C₀.card < nN := by omega
  have h2b : 2 * C₁.card < nN := by omega
  have h2c : 2 * C₂.card < nN := by omega
  have hcov01 : nN ≤ 2 * (C₀.card + C₁.card) := by omega
  have hcov02 : nN ≤ 2 * (C₀.card + C₂.card) := by omega
  have hcov12 : nN ≤ 2 * (C₁.card + C₂.card) := by omega
  have hB01 := (bipartite_deg_sq_upper G heven hH hd01 hI0 hI1 h2a hcov01).2.1
  have hB10 := (bipartite_deg_sq_upper G heven hH hd01.symm hI1 hI0 h2b (by omega)).2.1
  have hB02 := (bipartite_deg_sq_upper G heven hH hd02 hI0 hI2 h2a hcov02).2.1
  have hB20 := (bipartite_deg_sq_upper G heven hH hd02.symm hI2 hI0 h2c (by omega)).2.1
  have hB12 := (bipartite_deg_sq_upper G heven hH hd12 hI1 hI2 h2b hcov12).2.1
  have hB21 := (bipartite_deg_sq_upper G heven hH hd12.symm hI2 hI1 h2c (by omega)).2.1
  have hv01 := bipartite_var_bound_rat G heven ha_lo ha_hi hb_lo hb_hi
    (by rw [hs01N]; exact he01_lo) (by rw [hs01N]; exact he01_hi) hn_pos hB01
  have hv10 := bipartite_var_bound_rat G heven hb_lo hb_hi ha_lo ha_hi
    he01_lo he01_hi hn_pos hB10
  have hv02 := bipartite_var_bound_rat G heven ha_lo ha_hi hc_lo hc_hi
    (by rw [hs02N]; exact he02_lo) (by rw [hs02N]; exact he02_hi) hn_pos hB02
  have hv20 := bipartite_var_bound_rat G heven hc_lo hc_hi ha_lo ha_hi
    he02_lo he02_hi hn_pos hB20
  have hv12 := bipartite_var_bound_rat G heven hb_lo hb_hi hc_lo hc_hi
    (by rw [hs12N]; exact he12_lo) (by rw [hs12N]; exact he12_hi) hn_pos hB12
  have hv21 := bipartite_var_bound_rat G heven hc_lo hc_hi hb_lo hb_hi
    he12_lo he12_hi hn_pos hB21
  dsimp only at hv01 hv10 hv02 hv20 hv12 hv21
  rw [hs01N] at hv01
  rw [hs02N] at hv02
  rw [hs12N] at hv12
  set V01 : ℚ := (1 / n) * ∑ y ∈ C₁, ((C₀.filter (G.Adj y)).card / n - e01 / b) ^ 2
  set V10 : ℚ := (1 / n) * ∑ y ∈ C₀, ((C₁.filter (G.Adj y)).card / n - e01 / a) ^ 2
  set V02 : ℚ := (1 / n) * ∑ y ∈ C₂, ((C₀.filter (G.Adj y)).card / n - e02 / c) ^ 2
  set V20 : ℚ := (1 / n) * ∑ y ∈ C₀, ((C₂.filter (G.Adj y)).card / n - e02 / a) ^ 2
  set V12 : ℚ := (1 / n) * ∑ y ∈ C₂, ((C₁.filter (G.Adj y)).card / n - e12 / c) ^ 2
  set V21 : ℚ := (1 / n) * ∑ y ∈ C₁, ((C₂.filter (G.Adj y)).card / n - e12 / b) ^ 2
  have hv01' : V01 ≤ (2137 / 10000) * (e01 - b / (25 * (1 - 2 * a))) := hv01
  have hv10' : V10 ≤ (2137 / 10000) * (e01 - a / (25 * (1 - 2 * b))) := hv10
  have hv02' : V02 ≤ (2137 / 10000) * (e02 - c / (25 * (1 - 2 * a))) := hv02
  have hv20' : V20 ≤ (2137 / 10000) * (e02 - a / (25 * (1 - 2 * c))) := hv20
  have hv12' : V12 ≤ (2137 / 10000) * (e12 - c / (25 * (1 - 2 * b))) := hv12
  have hv21' : V21 ≤ (2137 / 10000) * (e12 - b / (25 * (1 - 2 * c))) := hv21
  -- Apply Step 4 (class_gap_rat) to all 3 classes C₀, C₁, C₂!
  have huniv1 : C₁ ∪ C₀ ∪ C₂ = Finset.univ := by rw [Finset.union_comm C₁ C₀, huniv]
  have huniv2 : C₂ ∪ C₀ ∪ C₁ = Finset.univ := by
    rw [Finset.union_assoc, Finset.union_comm C₂ (C₀ ∪ C₁), huniv]
  have hg0 := class_gap_rat G hTF heven hα hH hn_pos hd01 hd02 hd12 huniv hI0
    ha_lo ha_hi hb_lo hb_hi hc_lo hc_hi he01_lo he01_hi he02_lo he02_hi he12_lo he12_hi h4Q0
  have hg1 := class_gap_rat G hTF heven hα hH hn_pos hd01.symm hd12 hd02 huniv1 hI1
    hb_lo hb_hi ha_lo ha_hi hc_lo hc_hi (by rw [hs01N]; exact he01_lo) (by rw [hs01N]; exact he01_hi)
    he12_lo he12_hi he02_lo he02_hi h4Q1
  have hg2 := class_gap_rat G hTF heven hα hH hn_pos hd02.symm hd12.symm hd01 huniv2 hI2
    hc_lo hc_hi ha_lo ha_hi hb_lo hb_hi (by rw [hs02N]; exact he02_lo) (by rw [hs02N]; exact he02_hi)
    (by rw [hs12N]; exact he12_lo) (by rw [hs12N]; exact he12_hi) he01_lo he01_hi h4Q2
  dsimp only at hg0 hg1 hg2
  rw [hs01N] at hg1
  rw [hs02N, hs12N] at hg2
  have hg0' : (102 / 1000000 : ℚ) ≤ (51 / 5) * (V10 + V20) + 6 * (V01 + V02) := hg0
  have hg1' : (102 / 1000000 : ℚ) ≤ (51 / 5) * (V01 + V21) + 6 * (V10 + V12) := hg1
  have hg2' : (102 / 1000000 : ℚ) ≤ (51 / 5) * (V02 + V12) + 6 * (V20 + V21) := hg2
  -- Sum hg0' + hg1' + hg2' and plug in hv01'..hv21' + hex6!
  linarith only [hg0', hg1', hg2', hv01', hv10', hv02', hv20', hv12', hv21', hex6]

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R2_H1_R1.H1
  intro V _ G
  dsimp only
  intro hTF h4 hC5 hC8 he_lo he_hi hα hpart hcov
  by_contra hno
  push Not at hno
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := fun V' hV' => hno V' hV'
  obtain ⟨C₀, C₁, C₂, hd01, hd02, hd12, huniv, hI0, hI1, hI2,
    hcb, hba, h8a, h4c, he01_lb, he02_lb, he12_lb,
    hQ0, hQ1, hQ2, hQ12, hQ02, hQ01, h4Q0, h4Q1, h4Q2, _⟩ := hpart
  have hI0' : ∀ x ∈ C₀, ∀ y ∈ C₀, ¬ G.Adj x y := fun x hx y hy hxy => hI0 hx hy (G.ne_of_adj hxy) hxy
  have hI1' : ∀ x ∈ C₁, ∀ y ∈ C₁, ¬ G.Adj x y := fun x hx y hy hxy => hI1 hx hy (G.ne_of_adj hxy) hxy
  have hI2' : ∀ x ∈ C₂, ∀ y ∈ C₂, ¬ G.Adj x y := fun x hx y hy hxy => hI2 hx hy (G.ne_of_adj hxy) hxy
  have he_6001 : 6001 * Fintype.card V ^ 2 < 50000 * G.edgeSet.ncard :=
    density_lower_bound_6001_50000 G hTF h4 he_lo hα hH
      hd01 hd02 hd12 huniv hI0' hI1' hI2' hcb hba h8a h4c
      he01_lb he02_lb he12_lb h4Q0 h4Q1 h4Q2
  -- Build the strengthened 3-class package P C₀ C₁ C₂ ∧ P C₁ C₀ C₂ ∧ P C₂ C₀ C₁
  set n := Fintype.card V
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : Fintype.card V = 0 := by omega
    have hne : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have he0 : G.edgeSet.ncard = 0 := by
      have : G.edgeSet = ∅ := Set.eq_empty_of_forall_notMem fun e _ => by
        rcases e with ⟨u, _⟩; exact hne.false u
      rw [this, Set.ncard_empty]
    omega
  have heven : 2 ∣ n := dvd_trans ⟨2, by norm_num⟩ h4
  have hsum_card : C₀.card + C₁.card + C₂.card = n := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩)
    rw [Finset.card_union_of_disjoint hd01, huniv, Finset.card_univ] at h1
    omega
  have h2a : 2 * C₀.card < n := by omega
  have h2b : 2 * C₁.card < n := by omega
  have h2c : 2 * C₂.card < n := by omega
  have hS_gen : ∀ (A : Finset V), (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) → 2 * A.card < n →
      ∀ v ∈ A, let dv := (Finset.univ.filter (G.Adj v)).card
        let sx := ∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card
        let sx2 := ∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card ^ 2
        let r1 := A.card + dv - n / 2; let r2 := n / 2 - dv
        n ≤ 2 * (A.card + dv) →
        (r1 * dv ≤ sx → n ^ 2 * sx + 50 * r1 * sx2 < 50 * sx ^ 2) ∧
        (sx ≤ r1 * dv → n ^ 2 * (A.card * dv - sx) + 50 * r2 * sx2 < 50 * r2 * dv * sx) := by
    intro A hIA h2A v hv
    dsimp only
    intro hcov_v
    have h2dv : 2 * (Finset.univ.filter (G.Adj v)).card < n := by
      have hind : G.IsIndepSet ((Finset.univ.filter (G.Adj v) : Finset V) : Set V) := by
        intro x hx y hy _ hxy
        exact not_adj_of_cf3 hTF (Finset.mem_filter.mp hx).2 hxy
          (Finset.mem_filter.mp hy).2
      have hlt := hα _ hind
      rw [Set.ncard_coe_finset] at hlt
      omega
    exact (neighborhood_bot_weighted G hTF heven hH hIA h2A hv h2dv hcov_v).2
  have hP_build : ∀ (A B C : Finset V),
      Disjoint A B → Disjoint A C → Disjoint B C →
      (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) →
      (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) →
      (∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y) →
      2 * A.card < n → n ≤ 2 * (A.card + B.card) → n ≤ 2 * (A.card + C.card) →
      A.card * n ^ 4 < 625 * (n - 2 * B.card) * (n - 2 * C.card) *
        (∑ x ∈ A, (B.filter (G.Adj x)).card * (C.filter (G.Adj x)).card) →
      (∑ x ∈ B, (A.filter (G.Adj x)).card * (C.filter (G.Adj x)).card) +
        (∑ x ∈ C, (A.filter (G.Adj x)).card * (B.filter (G.Adj x)).card) ≤
        A.card * ∑ u ∈ B, (C.filter (G.Adj u)).card →
      4 * (∑ x ∈ A, (B.filter (G.Adj x)).card * (C.filter (G.Adj x)).card) ^ 2 ≤
        (B.card * C.card - ∑ u ∈ B, (C.filter (G.Adj u)).card) *
          ∑ v ∈ A, ∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card ^ 2 →
      let eBC := ∑ u ∈ B, (C.filter (G.Adj u)).card; let r := n / 2 - A.card
      A.card * n ^ 4 < 625 * (n - 2 * B.card) * (n - 2 * C.card) *
        (∑ x ∈ A, (B.filter (G.Adj x)).card * (C.filter (G.Adj x)).card) ∧
      (∑ x ∈ B, (A.filter (G.Adj x)).card * (C.filter (G.Adj x)).card) +
        (∑ x ∈ C, (A.filter (G.Adj x)).card * (B.filter (G.Adj x)).card) ≤ A.card * eBC ∧
      4 * (∑ x ∈ A, (B.filter (G.Adj x)).card * (C.filter (G.Adj x)).card) ^ 2 ≤
        (B.card * C.card - eBC) *
          (∑ v ∈ A, ∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card ^ 2) ∧
      (∀ v ∈ A, let dv := (Finset.univ.filter (G.Adj v)).card
        let sx := ∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card
        let sx2 := ∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card ^ 2
        let r1 := A.card + dv - n / 2; let r2 := n / 2 - dv
        n ≤ 2 * (A.card + dv) →
          (r1 * dv ≤ sx → n ^ 2 * sx + 50 * r1 * sx2 < 50 * sx ^ 2) ∧
          (sx ≤ r1 * dv → n ^ 2 * (A.card * dv - sx) + 50 * r2 * sx2 < 50 * r2 * dv * sx)) ∧
      (∀ X, (X = B ∨ X = C) → let m := ∑ y ∈ X, (A.filter (G.Adj y)).card
        let D := ∑ y ∈ X, (A.filter (G.Adj y)).card ^ 2; let r2 := X.card - r
        X.card * n ^ 2 < 25 * (n - 2 * A.card) * m ∧
        (m ≤ r2 * A.card → n ^ 2 * (A.card * X.card - m) + 50 * r * D < 50 * r * A.card * m) ∧
        (r2 * A.card ≤ m → n ^ 2 * m + 50 * r2 * D < 50 * m ^ 2)) := by
    intro A B C hdAB hdAC _ hIA hIB hIC h2A hcovAB hcovAC hQA hQsum h4QA
    refine ⟨hQA, hQsum, h4QA, hS_gen A hIA h2A, ?_⟩
    intro X hX
    rcases hX with rfl | rfl
    · exact bipartite_deg_sq_upper G heven hH hdAB hIA hIB h2A hcovAB
    · exact bipartite_deg_sq_upper G heven hH hdAC hIA hIC h2A hcovAC
  have hQ0_comm : ∑ x ∈ C₀, (C₁.filter (G.Adj x)).card * (C₂.filter (G.Adj x)).card =
      ∑ x ∈ C₀, (C₂.filter (G.Adj x)).card * (C₁.filter (G.Adj x)).card :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hQ1_comm : ∑ x ∈ C₁, (C₀.filter (G.Adj x)).card * (C₂.filter (G.Adj x)).card =
      ∑ x ∈ C₁, (C₂.filter (G.Adj x)).card * (C₀.filter (G.Adj x)).card :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hQ2_comm : ∑ x ∈ C₂, (C₀.filter (G.Adj x)).card * (C₁.filter (G.Adj x)).card =
      ∑ x ∈ C₂, (C₁.filter (G.Adj x)).card * (C₀.filter (G.Adj x)).card :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hP0 := hP_build C₀ C₁ C₂ hd01 hd02 hd12 hI0' hI1' hI2' h2a (by omega) (by omega)
    hQ0 hQ12 h4Q0
  have hP1 := hP_build C₁ C₀ C₂ hd01.symm hd12 hd02 hI1' hI0' hI2' h2b (by omega) (by omega)
    hQ1 (by rwa [hQ2_comm] at hQ02) h4Q1
  have hP2 := hP_build C₂ C₀ C₁ hd02.symm hd12.symm hd01 hI2' hI0' hI1' h2c (by omega) (by omega)
    hQ2 (by rwa [hQ0_comm, hQ1_comm] at hQ01) h4Q2
  by_cases hsplit : 8 * G.edgeSet.ncard ≤ n ^ 2
  · obtain ⟨S, hS1, hS2⟩ := h1 V G hTF h4 hC5 hC8 he_6001 hsplit hα
      ⟨C₀, C₁, C₂, hd01, hd02, hd12, huniv, hI0, hI1, hI2, hcb, hba, h8a, h4c, hP0, hP1, hP2⟩
      hcov
    exact absurd hS2 (not_le.mpr (hH S hS1))
  · have hgt : n ^ 2 < 8 * G.edgeSet.ncard := not_le.mp hsplit
    obtain ⟨S, hS1, hS2⟩ := h2 V G hTF h4 hC5 hC8 hgt he_hi hα
      ⟨C₀, C₁, C₂, hd01, hd02, hd12, huniv, hI0, hI1, hI2, hcb, hba, h8a, h4c, hP0, hP1, hP2⟩
      hcov
    exact absurd hS2 (not_le.mpr (hH S hS1))

end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1
