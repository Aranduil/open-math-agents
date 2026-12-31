import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R2_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-
# Reduction Erdos128.erdos_128.R3.H1.R1.H2.R1.H1.R2.H1.R1.H2.R1

Strengthens the unbalanced sub-Petersen 3-colorable core
(`Erdos128.erdos_128.R3.H1.R1.H2.R1.H1.R2.H1.R1.H2`, where `3n/8 < |C₀| < 2n/5`
and `2n^2/15 < e(G) ≤ 3n^2/20`) by proving five unconditional all-finite-n theorems
directly in Lean 4:

1. **Self-weighted bipartite degree-square upper bound (`bipartite_deg_sq_upper`)**
   in all 6 ordered color-class directions `(Cᵢ, Cⱼ)`, capping every directed
   bipartite degree variance.
2. **Full 3-class `S₂(v)` neighborhood bounds** on `C₀, C₁, C₂`.
3. **Global `V \ N(v)` degree-square variance cap (`sum_deg_sq_lt`)**:
   `27 * (∑ v, deg(v)^2) + 2 * n^3 < 33 * n * e(G)`.
4. **Unconditional zero-regularity Corner-1 stability breakthrough
   (`part_c_lower_bound_10001_45000`)**:
   Strictly breaks BOTH the `2n/9` bipartite-completion barrier on `|C₂|` (jumping
   from `19n/90` past `2n/9` to `10001 * n < 45000 * |C₂|`) AND the `7n/18` upper
   barrier on `|C₁|` (`90000 * |C₁| < 34999 * n`), via exact linear cancellation in
   `S₂(v)` on `C₀`, a 1-line Case-2 SOS cubic factorization, Case-1/Case-2 bipartite
   variance bounds, and pure-`ℚ` AM-GM elimination (zero regularity, zero `sqrt`).
5. **Near-Petersen density jump (`near_petersen_density_jump`)**:
   When `31 * n < 80 * |C₀|`, unconditionally forces `7 * n^2 < 50 * e(G)`
   (raising the density floor from `2/15` to `7/50 = 0.14`) and
   `49 * n^2 < 450 * (e₀₁ + e₀₂)`.

Splits the remaining unbalanced sub-Petersen core at `80 * |C₀| ≤ 31 * n`:
- H1: Mid-unbalanced sub-Petersen (`3n/8 < |C₀| ≤ 31n/80`, forcing `9n ≤ 40|C₂|`),
  equipped with `sum_deg_sq_lt`, full 3-class `S₂`, and 6-direction `bipartite_deg_sq_upper`.
- H2: Near-Petersen sub-Petersen (`31n/80 < |C₀| < 2n/5`, forcing `7n^2 < 50 e(G)`,
  `10001 n < 45000 |C₂|`, `90000 |C₁| < 34999 n`, `49 n^2 < 450 (e₀₁ + e₀₂)`),
  equipped with `sum_deg_sq_lt`, full 3-class `S₂`, and 6-direction `bipartite_deg_sq_upper`.
-/

-- Reduction Erdos128.erdos_128.R3.H1.R1.H2.R1.H1.R2.H1.R1.H2.R1 of step Erdos128.erdos_128.R3.H1.R1.H2.R1.H1.R2.H1.R1.H2

namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R2_H1_R1_H2_R1

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R2
open OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R2_H1_R1

/-- Mid-unbalanced sub-Petersen core (`3n/8 < |C₀| ≤ 31n/80`, `9n ≤ 40|C₂|`,
    `2n^2/15 < e(G) ≤ 3n^2/20`), with `sum_deg_sq_lt`, full 3-class `S₂` bounds,
    and 6-direction `bipartite_deg_sq_upper` bounds. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  let n := Fintype.card V; let N := G.neighborSet; let e := G.edgeSet.ncard
  let d := fun (A : Finset V) u => (A.filter (G.Adj u)).card
  let cn := fun u v => (univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card
  G.CliqueFree 3 → 4 ∣ n →
  (¬∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u+1=φ v ∨ φ v+1=φ u) →
  (¬∃ φ : V → Fin 8, ∀ u v, G.Adj u v → φ v-φ u=3 ∨ φ v-φ u=4 ∨ φ v-φ u=5) →
  2*n^2 < 15*e → 20*e ≤ 3*n^2 → 27*(∑ v : V, d univ v^2) + 2*n^3 < 33*n*e →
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
    C₂.card ≤ C₁.card ∧ C₁.card ≤ C₀.card ∧ 3*n < 8*C₀.card ∧ 80*C₀.card ≤ 31*n ∧ 9*n ≤ 40*C₂.card ∧
    P C₀ C₁ C₂ ∧ P C₁ C₀ C₂ ∧ P C₂ C₀ C₁) →
  (∃ x y : V, x ≠ y ∧ n ≤ 2*(N x ∪ N y).ncard ∧ 8*n^2 < 25*(n - 2*(N x ∩ N y).ncard)^2) →
  ∃ S : Set V, 2*S.ncard + 1 ≥ n ∧ 50*(G.induce S).edgeSet.ncard ≤ n^2

/-- Near-Petersen sub-Petersen core (`31n/80 < |C₀| < 2n/5`, `7n^2/50 < e(G) ≤ 3n^2/20`,
    `10001*n < 45000*|C₂|`, `90000*|C₁| < 34999*n`), with `sum_deg_sq_lt`, full 3-class `S₂`
    bounds, and 6-direction `bipartite_deg_sq_upper` bounds. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  let n := Fintype.card V; let N := G.neighborSet; let e := G.edgeSet.ncard
  let d := fun (A : Finset V) u => (A.filter (G.Adj u)).card
  let cn := fun u v => (univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card
  G.CliqueFree 3 → 4 ∣ n →
  (¬∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u+1=φ v ∨ φ v+1=φ u) →
  (¬∃ φ : V → Fin 8, ∀ u v, G.Adj u v → φ v-φ u=3 ∨ φ v-φ u=4 ∨ φ v-φ u=5) →
  7*n^2 < 50*e → 20*e ≤ 3*n^2 → 27*(∑ v : V, d univ v^2) + 2*n^3 < 33*n*e →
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
    C₂.card ≤ C₁.card ∧ C₁.card ≤ C₀.card ∧ 31*n < 80*C₀.card ∧ 5*C₀.card < 2*n ∧
    90000*C₁.card < 34999*n ∧ 10001*n < 45000*C₂.card ∧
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

/-- Directed edge count symmetry between two Finsets. -/
lemma sum_deg_symm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    ∑ u ∈ A, (B.filter (G.Adj u)).card = ∑ v ∈ B, (A.filter (G.Adj v)).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro u _
  simp [G.adj_comm]

/-- Edge count of a 3-colorable graph equals `e₀₁ + e₀₂ + e₁₂`. -/
lemma edgeSet_ncard_eq_sum_three {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₀ C₁ C₂ : Finset V}
    (hd01 : Disjoint C₀ C₁) (hd02 : Disjoint C₀ C₂) (hd12 : Disjoint C₁ C₂)
    (huniv : C₀ ∪ C₁ ∪ C₂ = Finset.univ)
    (hI0 : ∀ x ∈ C₀, ∀ y ∈ C₀, ¬ G.Adj x y)
    (hI1 : ∀ x ∈ C₁, ∀ y ∈ C₁, ¬ G.Adj x y)
    (hI2 : ∀ x ∈ C₂, ∀ y ∈ C₂, ¬ G.Adj x y) :
    G.edgeSet.ncard =
      ∑ u ∈ C₀, (C₁.filter (G.Adj u)).card +
      ∑ u ∈ C₀, (C₂.filter (G.Adj u)).card +
      ∑ u ∈ C₁, (C₂.filter (G.Adj u)).card := by
  have h2e : 2 * G.edgeSet.ncard = ∑ v ∈ (Finset.univ : Finset V), (Finset.univ.filter (G.Adj v)).card := by
    have heq : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [heq, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    apply Finset.sum_congr rfl; intro v _
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have hpart : ∀ v : V, (Finset.univ.filter (G.Adj v)).card =
      (C₀.filter (G.Adj v)).card + (C₁.filter (G.Adj v)).card + (C₂.filter (G.Adj v)).card := by
    intro v
    rw [← huniv, Finset.filter_union, Finset.filter_union]
    have h12 : Disjoint (C₀.filter (G.Adj v) ∪ C₁.filter (G.Adj v)) (C₂.filter (G.Adj v)) :=
      Finset.disjoint_union_left.mpr
        ⟨hd02.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _),
         hd12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)⟩
    have h01 : Disjoint (C₀.filter (G.Adj v)) (C₁.filter (G.Adj v)) :=
      hd01.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [Finset.card_union_of_disjoint h12, Finset.card_union_of_disjoint h01]
  have hzero : ∀ (C : Finset V), (∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y) →
      ∑ v ∈ C, (C.filter (G.Adj v)).card = 0 := fun C hIC =>
    Finset.sum_eq_zero fun v hv => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun w hw => hIC v hv w hw)
  simp_rw [hpart] at h2e
  rw [← huniv, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
    Finset.sum_union hd01] at h2e
  simp_rw [Finset.sum_add_distrib] at h2e
  rw [hzero C₀ hI0, hzero C₁ hI1, hzero C₂ hI2,
    sum_deg_symm G C₁ C₀, sum_deg_symm G C₂ C₀, sum_deg_symm G C₂ C₁] at h2e
  omega

/-- Self-weighted bipartite degree-square upper bound via `box_weighted_subset_le`. -/
lemma bipartite_deg_sq_upper {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : 2 ∣ Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    {A X : Finset V} (hdisj : Disjoint A X)
    (hIA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (hIX : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y)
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
  set f : V → ℕ := fun y => (A.filter (G.Adj y)).card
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
    have hdisjT : Disjoint A T := hdisj.mono_right hTX
    have hIT : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y := fun x hx y hy => hIX x (hTX hx) y (hTX hy)
    have hcard : 2 * ((A ∪ T : Finset V) : Set V).ncard + 1 ≥ n := by
      rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisjT, hTcard]; omega
    have hlt := hH ((A ∪ T : Finset V) : Set V) hcard
    rw [induce_edgeSet_ncard_bipartite G hdisjT hIA hIT] at hlt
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

/-- Global `V \ N(v)` degree-square variance cap: `27 * ∑ d(v)^2 + 2 * n^3 < 33 * n * e(G)`. -/
lemma sum_deg_sq_lt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (h4 : 4 ∣ Fintype.card V) (hn_pos : 0 < Fintype.card V)
    (h5indep : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    27 * (∑ v ∈ (Finset.univ : Finset V), (Finset.univ.filter (G.Adj v)).card ^ 2) +
      2 * Fintype.card V ^ 3 < 33 * Fintype.card V * G.edgeSet.ncard := by
  set n := Fintype.card V
  have hn4 : 4 ≤ n := Nat.le_of_dvd hn_pos h4
  have heven : 2 ∣ n := dvd_trans (by decide : 2 ∣ 4) h4
  let d : V → ℕ := fun v => (Finset.univ.filter (G.Adj v)).card
  have h2e : 2 * G.edgeSet.ncard = ∑ u ∈ (Finset.univ : Finset V), d u := by
    have heq : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [heq, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    apply Finset.sum_congr rfl; intro u _; dsimp only [d]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have hv_lt : ∀ v ∈ (Finset.univ : Finset V),
      2 * (n - d v) ^ 2 + 25 * (∑ u ∈ Finset.univ.filter (G.Adj v), d u) <
        25 * G.edgeSet.ncard := by
    intro v _
    let Nv : Finset V := Finset.univ.filter (G.Adj v)
    let R : Finset V := Finset.univ \ Nv
    have hNv_indep : ∀ x ∈ Nv, ∀ y ∈ Nv, ¬ G.Adj x y := fun x hx y hy hxy =>
      not_adj_of_cf3 hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2
    have h5dv : 5 * d v < 2 * n := by
      have h5 := h5indep (G.neighborSet v) (fun a ha b hb _ hab => not_adj_of_cf3 hTF ha hab hb)
      have hcard : (G.neighborSet v).ncard = d v := by
        have hset : G.neighborSet v = ((Nv : Finset V) : Set V) := by ext w; simp [Nv]
        rw [hset, Set.ncard_coe_finset]
      omega
    have hR_card : R.card = n - d v := by
      dsimp only [R, d]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hr_ge2 : 2 ≤ n / 2 := by omega
    have hr_leR : n / 2 ≤ R.card := by omega
    obtain ⟨S, hSR, hScard, havg⟩ := exists_subset_avg_le G (I := ∅) (R := R)
      (Finset.disjoint_empty_left R) (fun _ hx => (Finset.notMem_empty _ hx).elim) hr_ge2 hr_leR
    have hS_gt : n ^ 2 < 50 * (G.induce ((∅ ∪ S : Finset V) : Set V)).edgeSet.ncard := by
      apply hH; rw [Finset.empty_union, Set.ncard_coe_finset, hScard]; omega
    have hzero_I : ∑ w ∈ R, ((∅ : Finset V).filter (G.Adj w)).card = 0 := by simp
    rw [hzero_I, mul_zero, zero_add] at havg
    have hdisj_NR : Disjoint Nv R := Finset.disjoint_sdiff
    have hunion_NR : Nv ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ Nv)
    have h2e_split : 2 * G.edgeSet.ncard =
        2 * (∑ w ∈ R, (Nv.filter (G.Adj w)).card) + ∑ u ∈ R, (R.filter (G.Adj u)).card := by
      have h1 := sum_adj_union_indep G hdisj_NR hNv_indep
      rw [hunion_NR] at h1; rw [h2e]; exact h1
    have hcross_eq : ∑ w ∈ R, (Nv.filter (G.Adj w)).card = ∑ u ∈ Nv, d u := by
      rw [sum_deg_symm G R Nv]
      apply Finset.sum_congr rfl; intro u hu; dsimp only [d]; congr 1; ext w
      simp only [R, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨fun hwN => hNv_indep u hu w hwN h, h⟩⟩
    set two_eR := ∑ u ∈ R, (R.filter (G.Adj u)).card
    have hsplit : two_eR + 2 * ∑ u ∈ Nv, d u = 2 * G.edgeSet.ncard := by omega
    have hstep1 : R.card * (R.card - 1) * n ^ 2 < 25 * (n / 2) * (n / 2 - 1) * two_eR := by
      have hRpos : 0 < R.card * (R.card - 1) := Nat.mul_pos (by omega) (by omega)
      have hlt := Nat.mul_lt_mul_of_pos_left hS_gt hRpos
      have h2 := Nat.mul_le_mul_left 50 havg
      linarith
    have hstep2 : 4 * n * R.card * (R.card - 1) < 25 * (n - 2) * two_eR := by
      have hmul4 := Nat.mul_lt_mul_of_pos_left hstep1 (show 0 < 4 by omega)
      have heq1 : 4 * (R.card * (R.card - 1) * n ^ 2) = n * (4 * R.card * (R.card - 1) * n) := by ring
      have heq2 : 4 * (25 * (n / 2) * (n / 2 - 1) * two_eR) = n * (25 * (n - 2) * two_eR) := by
        have h2h : 2 * (n / 2) = n := by omega
        have h2h1 : 2 * (n / 2 - 1) = n - 2 := by omega
        calc 4 * (25 * (n / 2) * (n / 2 - 1) * two_eR)
            = 25 * (2 * (n / 2)) * (2 * (n / 2 - 1)) * two_eR := by ring
          _ = 25 * n * (n - 2) * two_eR := by rw [h2h, h2h1]
          _ = n * (25 * (n - 2) * two_eR) := by ring
      have h1 : n * (4 * R.card * (R.card - 1) * n) < n * (25 * (n - 2) * two_eR) := by linarith
      have h2 := Nat.lt_of_mul_lt_mul_left h1
      linarith
    have hstep3 : 4 * (n - 2) * R.card ^ 2 < 4 * n * R.card * (R.card - 1) := by
      have hR_ge1 : 1 ≤ R.card := by omega
      have h2R_gt : n < 2 * R.card := by omega
      zify [show 2 ≤ n by omega, hR_ge1]
      have hdiff : 4 * (n : ℤ) * (R.card : ℤ) * ((R.card : ℤ) - 1) -
          4 * ((n : ℤ) - 2) * (R.card : ℤ) ^ 2 =
          4 * (R.card : ℤ) * (2 * (R.card : ℤ) - (n : ℤ)) := by ring
      nlinarith
    have hstep4 : (n - 2) * (4 * R.card ^ 2) < (n - 2) * (25 * two_eR) := by linarith
    have hstep5 : 4 * R.card ^ 2 < 25 * two_eR := Nat.lt_of_mul_lt_mul_left hstep4
    rw [hR_card] at hstep5; dsimp only [Nv] at hsplit; omega
  have huniv_ne : (Finset.univ : Finset V).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn_pos)
  have hsum_lt := Finset.sum_lt_sum_of_nonempty huniv_ne hv_lt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hsum_lt
  have hsum_deg_nb : ∑ v ∈ (Finset.univ : Finset V), ∑ u ∈ Finset.univ.filter (G.Adj v), d u =
      ∑ u ∈ (Finset.univ : Finset V), d u ^ 2 := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    have h1 : ∑ v ∈ (Finset.univ : Finset V), (if G.Adj v u then d u else 0) =
        ∑ v ∈ Finset.univ.filter (G.Adj u), d u := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro v _; simp [G.adj_comm]
    rw [h1, Finset.sum_const, smul_eq_mul, sq]
  rw [hsum_deg_nb] at hsum_lt
  have hsq_expand : (∑ v ∈ (Finset.univ : Finset V), ((n - d v : ℕ) : ℤ) ^ 2) =
      (n : ℤ) ^ 3 - 4 * (n : ℤ) * (G.edgeSet.ncard : ℤ) +
        ∑ v ∈ (Finset.univ : Finset V), (d v : ℤ) ^ 2 := by
    have hpt_z : ∀ v ∈ (Finset.univ : Finset V),
        ((n - d v : ℕ) : ℤ) ^ 2 = (n : ℤ) ^ 2 - 2 * (n : ℤ) * (d v : ℤ) + (d v : ℤ) ^ 2 := by
      intro v _
      have hdv_le : d v ≤ n := by
        calc d v ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = n := Finset.card_univ
      zify [hdv_le]; ring
    rw [Finset.sum_congr rfl hpt_z, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have h2e_z : (∑ u ∈ (Finset.univ : Finset V), (d u : ℤ)) = 2 * (G.edgeSet.ncard : ℤ) := by
      exact_mod_cast h2e.symm
    rw [h2e_z]; ring
  have hlt_z : (2 : ℤ) * (∑ v ∈ (Finset.univ : Finset V), ((n - d v : ℕ) : ℤ) ^ 2) +
      25 * (∑ v ∈ (Finset.univ : Finset V), (d v : ℤ) ^ 2) <
      25 * (n : ℤ) * (G.edgeSet.ncard : ℤ) := by
    have h1 : ((2 * ∑ v ∈ (Finset.univ : Finset V), (n - d v) ^ 2 +
        25 * ∑ v ∈ (Finset.univ : Finset V), d v ^ 2 : ℕ) : ℤ) <
        ((n * (25 * G.edgeSet.ncard) : ℕ) : ℤ) := by exact_mod_cast hsum_lt
    push_cast at h1; linarith
  have hgoal_z : (27 : ℤ) * (∑ v ∈ (Finset.univ : Finset V), (d v : ℤ) ^ 2) + 2 * (n : ℤ) ^ 3 <
      33 * (n : ℤ) * (G.edgeSet.ncard : ℤ) := by linarith
  have hgoal_cast : ((27 * ∑ v ∈ (Finset.univ : Finset V), d v ^ 2 + 2 * n ^ 3 : ℕ) : ℤ) <
      ((33 * n * G.edgeSet.ncard : ℕ) : ℤ) := by push_cast; exact hgoal_z
  exact_mod_cast hgoal_cast

/-- Step 1 (Corner-1 algebraic pinching in `ℚ`): when `c ≤ 10001/45000` and `e ≤ 3/20`,
    all parameters are tightly pinched to Corner 1 (`a ≈ b ≈ 7/18`, `c ≈ 2/9`,
    `e01 ≈ 7/100`, `e02 ≈ e12 ≈ 1/25`) and the forward + backward excesses are tiny. -/
lemma corner1_box_bounds {a b c e01 e02 e12 : ℚ}
    (hsum : a + b + c = 1) (_hcb : c ≤ b) (hba : b ≤ a)
    (ha_hi : a < 2 / 5) (hc_lo0 : 19 / 90 < c) (hc_hi : c ≤ 10001 / 45000)
    (he01 : b < 25 * (1 - 2 * a) * e01)
    (he02 : c < 25 * (1 - 2 * a) * e02)
    (he12 : c < 25 * (1 - 2 * b) * e12)
    (he_le : e01 + e02 + e12 ≤ 3 / 20) :
    (2 / 9 : ℚ) < c ∧
    (38887 / 100000 : ℚ) ≤ a ∧ a ≤ 38892 / 100000 ∧
    (38885 / 100000 : ℚ) ≤ b ∧ b ≤ 7 / 18 ∧
    (6997 / 100000 : ℚ) ≤ e01 ∧ e01 ≤ 7004 / 100000 ∧
    (3998 / 100000 : ℚ) ≤ e02 ∧ e02 ≤ 4003 / 100000 ∧
    (3998 / 100000 : ℚ) ≤ e12 ∧ e12 ≤ 4003 / 100000 ∧
    (e01 - b / (25 * (1 - 2 * a))) + (e02 - c / (25 * (1 - 2 * a))) ≤ 9 / 1000000 ∧
    e01 - a / (25 * (1 - 2 * b)) ≤ 29 / 1000000 := by
  set s : ℚ := (a - b) / 2
  have hs_def : s = (a - b) / 2 := rfl
  have hs_nn : 0 ≤ s := by linarith only [hs_def, hba]
  have h12a : (1 / 5 : ℚ) < 1 - 2 * a := by linarith only [ha_hi]
  have h12b : (1 / 5 : ℚ) < 1 - 2 * b := by linarith only [ha_hi, hba]
  have h12c : (1 / 2 : ℚ) < 1 - 2 * c := by linarith only [hc_hi]
  have hc_pos : (0 : ℚ) < c := by linarith only [hc_lo0]
  have h12a_eq : 1 - 2 * a = c - 2 * s := by linarith only [hsum, hs_def]
  have h12b_eq : 1 - 2 * b = c + 2 * s := by linarith only [hsum, hs_def]
  have h1a_eq : 1 - a = (1 + c) / 2 - s := by linarith only [hsum, hs_def]
  have hd01 : b / (25 * (1 - 2 * a)) < e01 := by rw [div_lt_iff₀ (by linarith only [h12a])]; linarith only [he01]
  have hd02 : c / (25 * (1 - 2 * a)) < e02 := by rw [div_lt_iff₀ (by linarith only [h12a])]; linarith only [he02]
  have hd12 : c / (25 * (1 - 2 * b)) < e12 := by rw [div_lt_iff₀ (by linarith only [h12b])]; linarith only [he12]
  have hbc_eq : b + c = 1 - a := by linarith only [hsum]
  -- Exact identity for L(c, s) - (1 + 3c)/(50c)
  have hL_id : (1 - a) / (25 * (1 - 2 * a)) + c / (25 * (1 - 2 * b)) - (1 + 3 * c) / (50 * c) =
      s * (c * (1 - 2 * c) + 2 * s * (1 + 2 * c)) / (25 * c * (1 - 2 * a) * (1 - 2 * b)) := by
    have hda : 25 * (1 - 2 * a) ≠ 0 := by linarith only [h12a]
    have hdb : 25 * (1 - 2 * b) ≠ 0 := by linarith only [h12b]
    have hdc : 50 * c ≠ 0 := by linarith only [hc_pos]
    have hden : 50 * c * (1 - 2 * a) * (1 - 2 * b) ≠ 0 := by
      have : 0 < 50 * c * (1 - 2 * a) * (1 - 2 * b) := by positivity
      exact ne_of_gt this
    refine mul_left_cancel₀ hden ?_
    have t1 : 50 * c * (1 - 2 * a) * (1 - 2 * b) * ((1 - a) / (25 * (1 - 2 * a))) =
        2 * c * (1 - 2 * b) * (1 - a) := by
      calc 50 * c * (1 - 2 * a) * (1 - 2 * b) * ((1 - a) / (25 * (1 - 2 * a)))
          = 2 * c * (1 - 2 * b) * (25 * (1 - 2 * a) * ((1 - a) / (25 * (1 - 2 * a)))) := by ring
        _ = 2 * c * (1 - 2 * b) * (1 - a) := by rw [mul_div_cancel₀ _ hda]
    have t2 : 50 * c * (1 - 2 * a) * (1 - 2 * b) * (c / (25 * (1 - 2 * b))) =
        2 * c * (1 - 2 * a) * c := by
      calc 50 * c * (1 - 2 * a) * (1 - 2 * b) * (c / (25 * (1 - 2 * b)))
          = 2 * c * (1 - 2 * a) * (25 * (1 - 2 * b) * (c / (25 * (1 - 2 * b)))) := by ring
        _ = 2 * c * (1 - 2 * a) * c := by rw [mul_div_cancel₀ _ hdb]
    have t3 : 50 * c * (1 - 2 * a) * (1 - 2 * b) * ((1 + 3 * c) / (50 * c)) =
        (1 - 2 * a) * (1 - 2 * b) * (1 + 3 * c) := by
      calc 50 * c * (1 - 2 * a) * (1 - 2 * b) * ((1 + 3 * c) / (50 * c))
          = (1 - 2 * a) * (1 - 2 * b) * (50 * c * ((1 + 3 * c) / (50 * c))) := by ring
        _ = (1 - 2 * a) * (1 - 2 * b) * (1 + 3 * c) := by rw [mul_div_cancel₀ _ hdc]
    have t4 : 50 * c * (1 - 2 * a) * (1 - 2 * b) *
        (s * (c * (1 - 2 * c) + 2 * s * (1 + 2 * c)) / (25 * c * (1 - 2 * a) * (1 - 2 * b))) =
        2 * (s * (c * (1 - 2 * c) + 2 * s * (1 + 2 * c))) := by
      have hden2 : 25 * c * (1 - 2 * a) * (1 - 2 * b) ≠ 0 := by
        have : 0 < 25 * c * (1 - 2 * a) * (1 - 2 * b) := by positivity
        exact ne_of_gt this
      calc 50 * c * (1 - 2 * a) * (1 - 2 * b) *
            (s * (c * (1 - 2 * c) + 2 * s * (1 + 2 * c)) / (25 * c * (1 - 2 * a) * (1 - 2 * b)))
          = 2 * (25 * c * (1 - 2 * a) * (1 - 2 * b) *
            (s * (c * (1 - 2 * c) + 2 * s * (1 + 2 * c)) / (25 * c * (1 - 2 * a) * (1 - 2 * b)))) := by ring
        _ = 2 * (s * (c * (1 - 2 * c) + 2 * s * (1 + 2 * c))) := by rw [mul_div_cancel₀ _ hden2]
    rw [mul_sub, mul_add, t1, t2, t3, t4, h12a_eq, h12b_eq, h1a_eq]
    ring
  have hL_nn : 0 ≤ (1 - a) / (25 * (1 - 2 * a)) + c / (25 * (1 - 2 * b)) - (1 + 3 * c) / (50 * c) := by
    rw [hL_id]
    have hnum : 0 ≤ s * (c * (1 - 2 * c) + 2 * s * (1 + 2 * c)) := by positivity
    have hden : 0 < 25 * c * (1 - 2 * a) * (1 - 2 * b) := by positivity
    exact div_nonneg hnum (le_of_lt hden)
  have hsum_lb : (1 - a) / (25 * (1 - 2 * a)) + c / (25 * (1 - 2 * b)) < e01 + e02 + e12 := by
    have : b / (25 * (1 - 2 * a)) + c / (25 * (1 - 2 * a)) = (1 - a) / (25 * (1 - 2 * a)) := by
      rw [← add_div, hbc_eq]
    linarith only [hd01, hd02, hd12, this]
  -- Immediate proof that c > 2/9!
  have hc_gt : (2 / 9 : ℚ) < c := by
    have h1 : (1 + 3 * c) / (50 * c) < 3 / 20 := by linarith only [hL_nn, hsum_lb, he_le]
    rw [div_lt_iff₀ (by linarith only [hc_pos])] at h1
    linarith only [h1]
  -- Bound 3/20 - (1 + 3c)/(50c) <= 9/1000000
  have hgap_c : 3 / 20 - (1 + 3 * c) / (50 * c) ≤ 9 / 1000000 := by
    have h1 : 3 / 20 - (1 + 3 * c) / (50 * c) = (9 * c - 2) / (100 * c) := by
      have hdc : 50 * c ≠ 0 := by linarith only [hc_pos]
      have h100 : 100 * c ≠ 0 := by linarith only [hc_pos]
      refine mul_left_cancel₀ h100 ?_
      calc 100 * c * (3 / 20 - (1 + 3 * c) / (50 * c))
          = 15 * c - 2 * (50 * c * ((1 + 3 * c) / (50 * c))) := by ring
        _ = 15 * c - 2 * (1 + 3 * c) := by rw [mul_div_cancel₀ _ hdc]
        _ = 9 * c - 2 := by ring
        _ = 100 * c * ((9 * c - 2) / (100 * c)) := (mul_div_cancel₀ _ h100).symm
    rw [h1, div_le_iff₀ (by linarith only [hc_pos])]
    linarith only [hc_gt, hc_hi]
  -- Lower bound L(c, s) - (1+3c)/(50c) >= (449/1000) * s
  have hL_s : (449 / 1000 : ℚ) * s ≤
      (1 - a) / (25 * (1 - 2 * a)) + c / (25 * (1 - 2 * b)) - (1 + 3 * c) / (50 * c) := by
    rw [hL_id]
    have hden_pos : 0 < 25 * c * (1 - 2 * a) * (1 - 2 * b) := by positivity
    rw [le_div_iff₀ hden_pos]
    have hprod_le : (1 - 2 * a) * (1 - 2 * b) ≤ c ^ 2 := by
      rw [h12a_eq, h12b_eq]; nlinarith only [sq_nonneg s]
    have hc2_le : c ^ 2 ≤ (10001 / 45000 : ℚ) ^ 2 := by nlinarith only [hc_pos, hc_hi]
    have hden_le : 25 * c * (1 - 2 * a) * (1 - 2 * b) ≤ 25 * c * (10001 / 45000) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (le_trans hprod_le hc2_le) (show (0 : ℚ) ≤ 25 * c by positivity)
      linarith only [h1, show 25 * c * ((1 - 2 * a) * (1 - 2 * b)) = 25 * c * (1 - 2 * a) * (1 - 2 * b) by ring]
    have hcoeff : (449 / 1000 : ℚ) * (25 * c * (10001 / 45000) ^ 2) ≤ c * (1 - 2 * c) := by
      nlinarith only [hc_pos, hc_hi]
    have h1 : (449 / 1000 : ℚ) * (25 * c * (1 - 2 * a) * (1 - 2 * b)) ≤ c * (1 - 2 * c) := by
      linarith only [hden_le, hcoeff]
    have h2 : c * (1 - 2 * c) ≤ c * (1 - 2 * c) + 2 * s * (1 + 2 * c) := by
      have : 0 ≤ 2 * s * (1 + 2 * c) := by positivity
      linarith only [this]
    have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) hs_nn
    linarith only [h3, show s * (449 / 1000 * (25 * c * (1 - 2 * a) * (1 - 2 * b))) =
      449 / 1000 * s * (25 * c * (1 - 2 * a) * (1 - 2 * b)) by ring]
  -- Combine to bound forward excess and s!
  have hcomb_ex : (e01 - b / (25 * (1 - 2 * a))) + (e02 - c / (25 * (1 - 2 * a))) +
      (e12 - c / (25 * (1 - 2 * b))) + (449 / 1000) * s ≤ 9 / 1000000 := by
    have hbc_div : b / (25 * (1 - 2 * a)) + c / (25 * (1 - 2 * a)) = (1 - a) / (25 * (1 - 2 * a)) := by
      rw [← add_div, hbc_eq]
    linarith only [he_le, hgap_c, hL_s, hbc_div]
  have hex01_pos : 0 < e01 - b / (25 * (1 - 2 * a)) := by linarith only [hd01]
  have hex02_pos : 0 < e02 - c / (25 * (1 - 2 * a)) := by linarith only [hd02]
  have hex12_pos : 0 < e12 - c / (25 * (1 - 2 * b)) := by linarith only [hd12]
  have hex_012 : (e01 - b / (25 * (1 - 2 * a))) + (e02 - c / (25 * (1 - 2 * a))) ≤ 9 / 1000000 := by
    linarith only [hcomb_ex, hex12_pos, hs_nn]
  have hs_le : s ≤ 21 / 1000000 := by linarith only [hcomb_ex, hex01_pos, hex02_pos, hex12_pos]
  -- Clean part-size bounds
  have ha_lo : (38887 / 100000 : ℚ) ≤ a := by linarith only [hsum, hba, hc_hi]
  have ha_ub : a ≤ 38892 / 100000 := by linarith only [hsum, hs_def, hs_le, hc_gt]
  have hb_lo : (38885 / 100000 : ℚ) ≤ b := by linarith only [hsum, hs_def, hs_le, hc_hi]
  have hb_ub : b ≤ 7 / 18 := by linarith only [hsum, hba, hc_gt]
  -- Clean edge bounds
  have he01_lo : (6997 / 100000 : ℚ) ≤ e01 := by
    have h1 : (6997 / 100000 : ℚ) ≤ b / (25 * (1 - 2 * a)) := by
      rw [le_div_iff₀ (by linarith only [h12a])]; linarith only [hb_lo, ha_lo]
    linarith only [h1, hd01]
  have he01_hi : e01 ≤ 7004 / 100000 := by
    have h1 : b / (25 * (1 - 2 * a)) ≤ 7003 / 100000 := by
      rw [div_le_iff₀ (by linarith only [h12a])]; linarith only [hb_ub, ha_ub]
    linarith only [h1, hex_012, hex02_pos]
  have he02_lo : (3998 / 100000 : ℚ) ≤ e02 := by
    have h1 : (3998 / 100000 : ℚ) ≤ c / (25 * (1 - 2 * a)) := by
      rw [le_div_iff₀ (by linarith only [h12a])]; linarith only [hc_gt, ha_lo]
    linarith only [h1, hd02]
  have he02_hi : e02 ≤ 4003 / 100000 := by
    have h1 : c / (25 * (1 - 2 * a)) ≤ 4002 / 100000 := by
      rw [div_le_iff₀ (by linarith only [h12a])]; linarith only [hc_hi, ha_ub]
    linarith only [h1, hex_012, hex01_pos]
  have he12_lo : (3998 / 100000 : ℚ) ≤ e12 := by
    have h1 : (3998 / 100000 : ℚ) ≤ c / (25 * (1 - 2 * b)) := by
      rw [le_div_iff₀ (by linarith only [h12b])]; linarith only [hc_gt, hb_lo]
    linarith only [h1, hd12]
  have he12_hi : e12 ≤ 4003 / 100000 := by
    have h1 : c / (25 * (1 - 2 * b)) ≤ 4002 / 100000 := by
      rw [div_le_iff₀ (by linarith only [h12b])]; linarith only [hc_hi, hb_ub]
    linarith only [h1, hcomb_ex, hex01_pos, hex02_pos, hs_nn]
  -- Backward excess e01 - a/(25*(1-2*b)) <= 29/1000000
  have hex10 : e01 - a / (25 * (1 - 2 * b)) ≤ 29 / 1000000 := by
    have hdiff_id : b / (25 * (1 - 2 * a)) - a / (25 * (1 - 2 * b)) =
        2 * s * (1 - 2 * c) / (25 * (1 - 2 * a) * (1 - 2 * b)) := by
      have ha' : 25 * (1 - 2 * a) ≠ 0 := by linarith only [h12a]
      have hb' : 25 * (1 - 2 * b) ≠ 0 := by linarith only [h12b]
      have hden : 25 * (1 - 2 * a) * (1 - 2 * b) ≠ 0 := by
        have : 0 < 25 * (1 - 2 * a) * (1 - 2 * b) := by nlinarith only [h12a, h12b]
        exact ne_of_gt this
      rw [div_sub_div _ _ ha' hb', div_eq_div_iff (mul_ne_zero ha' hb') hden]
      have hc_eq : c = 1 - a - b := by linarith only [hsum]
      rw [hs_def, hc_eq]; ring
    have hdiff_le : b / (25 * (1 - 2 * a)) - a / (25 * (1 - 2 * b)) ≤ 20 / 1000000 := by
      rw [hdiff_id, div_le_iff₀ (by nlinarith only [h12a, h12b])]
      have hnum : 2 * s * (1 - 2 * c) ≤ 2 * (21 / 1000000) * (1 - 2 * (2 / 9)) := by
        nlinarith only [hs_nn, hs_le, hc_gt, h12c]
      have h1a : 1 - 2 * (38892 / 100000 : ℚ) ≤ 1 - 2 * a := by linarith only [ha_ub]
      have h1b : 1 - 2 * (7 / 18 : ℚ) ≤ 1 - 2 * b := by linarith only [hb_ub]
      have hden : 25 * (1 - 2 * (38892 / 100000 : ℚ)) * (1 - 2 * (7 / 18 : ℚ)) ≤
          25 * (1 - 2 * a) * (1 - 2 * b) := by nlinarith only [h1a, h1b]
      linarith only [hnum, hden]
    linarith only [hdiff_le, hex_012, hex02_pos]
  exact ⟨hc_gt, ha_lo, ha_ub, hb_lo, hb_ub, he01_lo, he01_hi, he02_lo, he02_hi,
    he12_lo, he12_hi, hex_012, hex10⟩

/-- Normalized `ℚ` Case-1 bipartite variance bound (`Var(A, X) ≤ (21/100) * excess`). -/
lemma bipartite_var_case1_rat {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : 2 ∣ Fintype.card V) (hn_pos : 0 < Fintype.card V)
    {A X : Finset V}
    (hwA_pos : (0 : ℚ) < (A.card : ℚ) / Fintype.card V)
    (hwX_pos : (0 : ℚ) < (X.card : ℚ) / Fintype.card V)
    (h12wA : (0 : ℚ) < 1 - 2 * ((A.card : ℚ) / Fintype.card V))
    (hcov_q : (1 / 2 : ℚ) ≤ (A.card : ℚ) / Fintype.card V + (X.card : ℚ) / Fintype.card V)
    (hcase1_q : ((∑ y ∈ X, (A.filter (G.Adj y)).card : ℕ) : ℚ) / (Fintype.card V : ℚ) ^ 2 ≤
      ((A.card : ℚ) / Fintype.card V + (X.card : ℚ) / Fintype.card V - 1 / 2) *
        ((A.card : ℚ) / Fintype.card V))
    (hfac_le : (A.card : ℚ) / Fintype.card V -
      (((∑ y ∈ X, (A.filter (G.Adj y)).card : ℕ) : ℚ) / (Fintype.card V : ℚ) ^ 2) /
        ((X.card : ℚ) / Fintype.card V) ≤ 21 / 100)
    (hfac_pos : (0 : ℚ) < (A.card : ℚ) / Fintype.card V -
      (((∑ y ∈ X, (A.filter (G.Adj y)).card : ℕ) : ℚ) / (Fintype.card V : ℚ) ^ 2) /
        ((X.card : ℚ) / Fintype.card V))
    (hB : let n := Fintype.card V; let m := ∑ y ∈ X, (A.filter (G.Adj y)).card
      let D2 := ∑ y ∈ X, (A.filter (G.Adj y)).card ^ 2
      let r1 := n / 2 - A.card; let r2 := X.card - r1
      m ≤ r2 * A.card → n ^ 2 * (A.card * X.card - m) + 50 * r1 * D2 < 50 * r1 * A.card * m) :
    let n : ℚ := Fintype.card V
    let wA : ℚ := A.card / n
    let wX : ℚ := X.card / n
    let eAX : ℚ := (∑ y ∈ X, (A.filter (G.Adj y)).card : ℕ) / n ^ 2
    (1 / n) * ∑ y ∈ X, ((A.filter (G.Adj y)).card / n - eAX / wX) ^ 2 ≤
      (21 / 100) * (eAX - wX / (25 * (1 - 2 * wA))) := by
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
  have hwA_p : 0 < wA := hwA_pos
  have hwX_p : 0 < wX := hwX_pos
  have h12 : 0 < 1 - 2 * wA := h12wA
  have h2A : 2 * A.card < nN := by
    have h2 : wA < 1 / 2 := by linarith only [h12]
    dsimp only [wA] at h2; rw [div_lt_iff₀ hn0] at h2
    have h3 : (2 * A.card : ℚ) < (nN : ℚ) := by dsimp only [n] at h2; linarith only [h2]
    exact_mod_cast h3
  have hcov : nN ≤ 2 * (A.card + X.card) := by
    have h1 : (1 / 2 : ℚ) ≤ wA + wX := hcov_q
    dsimp only [wA, wX] at h1; rw [← add_div, le_div_iff₀ hn0] at h1
    have h2 : (nN : ℚ) ≤ 2 * ((A.card : ℚ) + (X.card : ℚ)) := by dsimp only [n] at h1; linarith only [h1]
    exact_mod_cast h2
  set r1N := nN / 2 - A.card
  set r2N := X.card - r1N
  have hr1_eq : (r1N : ℚ) = (1 - 2 * wA) * n / 2 := by
    have h1 : 2 * r1N + 2 * A.card = nN := by omega
    have h2 : 2 * (r1N : ℚ) + 2 * (A.card : ℚ) = n := by dsimp only [n]; exact_mod_cast h1
    have hA : wA * n = (A.card : ℚ) := by dsimp only [wA]; exact div_mul_cancel₀ _ (ne_of_gt hn0)
    linarith only [h2, hA]
  have hr2_eq : (r2N : ℚ) = (wA + wX - 1 / 2) * n := by
    have h1 : r1N + r2N = X.card := by omega
    have h2 : (r1N : ℚ) + (r2N : ℚ) = (X.card : ℚ) := by exact_mod_cast h1
    have hA : wA * n = (A.card : ℚ) := by dsimp only [wA]; exact div_mul_cancel₀ _ (ne_of_gt hn0)
    have hX : wX * n = (X.card : ℚ) := by dsimp only [wX]; exact div_mul_cancel₀ _ (ne_of_gt hn0)
    linarith only [h2, hr1_eq, hA, hX]
  have hcase1 : mN ≤ r2N * A.card := by
    have hq : (mN : ℚ) ≤ (r2N : ℚ) * (A.card : ℚ) := by
      have h2 : (mN : ℚ) = eAX * n ^ 2 := by
        dsimp only [eAX]; exact (div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hn0))).symm
      have h3 : (r2N : ℚ) * (A.card : ℚ) = (wA + wX - 1 / 2) * wA * n ^ 2 := by
        have hA : wA * n = (A.card : ℚ) := by dsimp only [wA]; exact div_mul_cancel₀ _ (ne_of_gt hn0)
        rw [hr2_eq, ← hA]; ring
      rw [h2, h3]
      exact mul_le_mul_of_nonneg_right hcase1_q (sq_nonneg n)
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
  have hnorm : (wA * wX - eAX) + 25 * (1 - 2 * wA) * D2q < 25 * (1 - 2 * wA) * wA * eAX := by
    have hn4 : (0 : ℚ) < n ^ 4 := by positivity
    have hA : wA * n = (A.card : ℚ) := by dsimp only [wA]; exact div_mul_cancel₀ _ (ne_of_gt hn0)
    have hX : wX * n = (X.card : ℚ) := by dsimp only [wX]; exact div_mul_cancel₀ _ (ne_of_gt hn0)
    have hm : eAX * n ^ 2 = (mN : ℚ) := by dsimp only [eAX]; exact div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hn0))
    have hD : D2q * n ^ 3 = (D2N : ℚ) := by dsimp only [D2q]; exact div_mul_cancel₀ _ (pow_ne_zero 3 (ne_of_gt hn0))
    have hlhs : n ^ 4 * ((wA * wX - eAX) + 25 * (1 - 2 * wA) * D2q) =
        n ^ 2 * ((A.card : ℚ) * (X.card : ℚ) - (mN : ℚ)) + 50 * (r1N : ℚ) * (D2N : ℚ) := by
      rw [hr1_eq, ← hA, ← hX, ← hm, ← hD]; ring
    have hrhs : n ^ 4 * (25 * (1 - 2 * wA) * wA * eAX) =
        50 * (r1N : ℚ) * (A.card : ℚ) * (mN : ℚ) := by
      rw [hr1_eq, ← hA, ← hm]; ring
    nlinarith only [hltQ, hlhs, hrhs, hn4]
  have hvar_id : (1 / n) * ∑ y ∈ X, (((A.filter (G.Adj y)).card : ℚ) / n - eAX / wX) ^ 2 =
      D2q - eAX ^ 2 / wX := by
    have hsum_d : ∑ y ∈ X, ((A.filter (G.Adj y)).card : ℚ) = (mN : ℚ) := by dsimp only [mN]; rw [Nat.cast_sum]
    have hsum_d2 : ∑ y ∈ X, ((A.filter (G.Adj y)).card : ℚ) ^ 2 = (D2N : ℚ) := by
      dsimp only [D2N]; rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro _ _; rw [Nat.cast_pow]
    have hexp : ∑ y ∈ X, (((A.filter (G.Adj y)).card : ℚ) / n - eAX / wX) ^ 2 =
        (∑ y ∈ X, ((A.filter (G.Adj y)).card : ℚ) ^ 2) / n ^ 2 -
        2 * (eAX / wX) * ((∑ y ∈ X, ((A.filter (G.Adj y)).card : ℚ)) / n) +
        (X.card : ℚ) * (eAX / wX) ^ 2 := by
      have hpt : ∀ y ∈ X, (((A.filter (G.Adj y)).card : ℚ) / n - eAX / wX) ^ 2 =
          ((A.filter (G.Adj y)).card : ℚ) ^ 2 / n ^ 2 -
          2 * (eAX / wX) * (((A.filter (G.Adj y)).card : ℚ) / n) + (eAX / wX) ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
    rw [hexp, hsum_d, hsum_d2]
    have hX0 : (X.card : ℚ) ≠ 0 := by
      intro h0; have : wX = 0 := by dsimp only [wX]; rw [h0, zero_div]
      linarith only [hwX_p, this]
    have hX : wX * n = (X.card : ℚ) := by dsimp only [wX]; exact div_mul_cancel₀ _ (ne_of_gt hn0)
    have hm : eAX * n ^ 2 = (mN : ℚ) := by dsimp only [eAX]; exact div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hn0))
    have hD : D2q * n ^ 3 = (D2N : ℚ) := by dsimp only [D2q]; exact div_mul_cancel₀ _ (pow_ne_zero 3 (ne_of_gt hn0))
    rw [← hX, ← hm, ← hD]; field_simp; ring
  rw [hvar_id]
  have hexact : D2q - eAX ^ 2 / wX < (wA - eAX / wX) * (eAX - wX / (25 * (1 - 2 * wA))) := by
    have hpos : (0 : ℚ) < 25 * (1 - 2 * wA) * wX := by positivity
    have h12ne : 25 * (1 - 2 * wA) ≠ 0 := by linarith only [h12]
    have hwXne : wX ≠ 0 := ne_of_gt hwX_p
    have hlhs : 25 * (1 - 2 * wA) * wX * (D2q - eAX ^ 2 / wX) =
        25 * (1 - 2 * wA) * wX * D2q - 25 * (1 - 2 * wA) * eAX ^ 2 := by
      calc 25 * (1 - 2 * wA) * wX * (D2q - eAX ^ 2 / wX)
          = 25 * (1 - 2 * wA) * wX * D2q - 25 * (1 - 2 * wA) * (wX * (eAX ^ 2 / wX)) := by ring
        _ = 25 * (1 - 2 * wA) * wX * D2q - 25 * (1 - 2 * wA) * eAX ^ 2 := by rw [mul_div_cancel₀ _ hwXne]
    have hrhs : 25 * (1 - 2 * wA) * wX * ((wA - eAX / wX) * (eAX - wX / (25 * (1 - 2 * wA)))) =
        (wA * wX - eAX) * (25 * (1 - 2 * wA) * eAX - wX) := by
      have t1 : wX * (wA - eAX / wX) = wA * wX - eAX := by
        rw [mul_sub, mul_div_cancel₀ _ hwXne]; ring
      have t2 : 25 * (1 - 2 * wA) * (eAX - wX / (25 * (1 - 2 * wA))) =
          25 * (1 - 2 * wA) * eAX - wX := by
        rw [mul_sub, mul_div_cancel₀ _ h12ne]
      calc 25 * (1 - 2 * wA) * wX * ((wA - eAX / wX) * (eAX - wX / (25 * (1 - 2 * wA))))
          = (wX * (wA - eAX / wX)) * (25 * (1 - 2 * wA) * (eAX - wX / (25 * (1 - 2 * wA)))) := by ring
        _ = (wA * wX - eAX) * (25 * (1 - 2 * wA) * eAX - wX) := by rw [t1, t2]
    have hfac : (wA * wX - eAX) * (25 * (1 - 2 * wA) * eAX - wX) -
        (25 * (1 - 2 * wA) * wX * D2q - 25 * (1 - 2 * wA) * eAX ^ 2) =
        wX * (25 * (1 - 2 * wA) * wA * eAX - ((wA * wX - eAX) + 25 * (1 - 2 * wA) * D2q)) := by ring
    have hgt : 25 * (1 - 2 * wA) * wX * (D2q - eAX ^ 2 / wX) <
        25 * (1 - 2 * wA) * wX * ((wA - eAX / wX) * (eAX - wX / (25 * (1 - 2 * wA)))) := by
      nlinarith only [hlhs, hrhs, hfac, hnorm, hwX_p]
    exact lt_of_mul_lt_mul_left hgt (le_of_lt hpos)
  have hex_pos : 0 ≤ eAX - wX / (25 * (1 - 2 * wA)) := by
    have hnn : 0 ≤ D2q - eAX ^ 2 / wX := by
      rw [← hvar_id]
      exact mul_nonneg (div_nonneg zero_le_one (le_of_lt hn0))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith only [hnn, hexact, hfac_pos]
  nlinarith only [hexact, hex_pos, hfac_le]

/-- Normalized `ℚ` Case-2 bipartite variance bound for `(C₂ → C₀)` near Corner 1:
    `Var(C₂, C₀) ≤ 32 / 10000`. -/
lemma bipartite_var_case2_rat {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : 2 ∣ Fintype.card V) (hn_pos : 0 < Fintype.card V)
    {A X : Finset V}
    (hWA_lo : (2 / 9 : ℚ) ≤ (A.card : ℚ) / Fintype.card V)
    (hWA_hi : (A.card : ℚ) / Fintype.card V ≤ 10001 / 45000)
    (hWX_lo : (38887 / 100000 : ℚ) ≤ (X.card : ℚ) / Fintype.card V)
    (hWX_hi : (X.card : ℚ) / Fintype.card V ≤ 38892 / 100000)
    (he_lo : (3998 / 100000 : ℚ) ≤
      ((∑ y ∈ X, (A.filter (G.Adj y)).card : ℕ) : ℚ) / (Fintype.card V : ℚ) ^ 2)
    (he_hi : ((∑ y ∈ X, (A.filter (G.Adj y)).card : ℕ) : ℚ) / (Fintype.card V : ℚ) ^ 2 ≤
      4003 / 100000)
    (hB2 : let n := Fintype.card V; let m := ∑ y ∈ X, (A.filter (G.Adj y)).card
      let D2 := ∑ y ∈ X, (A.filter (G.Adj y)).card ^ 2
      let r1 := n / 2 - A.card; let r2 := X.card - r1
      r2 * A.card ≤ m → n ^ 2 * m + 50 * r2 * D2 < 50 * m ^ 2) :
    let n : ℚ := Fintype.card V
    let wX : ℚ := X.card / n
    let eAX : ℚ := (∑ y ∈ X, (A.filter (G.Adj y)).card : ℕ) / n ^ 2
    (1 / n) * ∑ y ∈ X, ((A.filter (G.Adj y)).card / n - eAX / wX) ^ 2 ≤ 32 / 10000 := by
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
  have hWA_lo' : 2 / 9 ≤ wA := hWA_lo
  have hWA_hi' : wA ≤ 10001 / 45000 := hWA_hi
  have hWX_lo' : 38887 / 100000 ≤ wX := hWX_lo
  have hWX_hi' : wX ≤ 38892 / 100000 := hWX_hi
  have he_lo' : 3998 / 100000 ≤ eAX := he_lo
  have he_hi' : eAX ≤ 4003 / 100000 := he_hi
  have hwX_p : 0 < wX := by linarith only [hWX_lo']
  have h2A : 2 * A.card < nN := by
    have h2 : wA < 1 / 2 := by linarith only [hWA_hi']
    dsimp only [wA] at h2; rw [div_lt_iff₀ hn0] at h2
    have h3 : (2 * A.card : ℚ) < (nN : ℚ) := by dsimp only [n] at h2; linarith only [h2]
    exact_mod_cast h3
  have hcov : nN ≤ 2 * (A.card + X.card) := by
    have h1 : (1 / 2 : ℚ) ≤ wA + wX := by linarith only [hWA_lo', hWX_lo']
    dsimp only [wA, wX] at h1; rw [← add_div, le_div_iff₀ hn0] at h1
    have h2 : (nN : ℚ) ≤ 2 * ((A.card : ℚ) + (X.card : ℚ)) := by dsimp only [n] at h1; linarith only [h1]
    exact_mod_cast h2
  set r1N := nN / 2 - A.card
  set r2N := X.card - r1N
  have hr2_eq : (r2N : ℚ) = (wA + wX - 1 / 2) * n := by
    have h1 : 2 * r1N + 2 * A.card = nN := by omega
    have h2 : 2 * (r1N : ℚ) + 2 * (A.card : ℚ) = n := by dsimp only [n]; exact_mod_cast h1
    have h3 : r1N + r2N = X.card := by omega
    have h4 : (r1N : ℚ) + (r2N : ℚ) = (X.card : ℚ) := by exact_mod_cast h3
    have hA : wA * n = (A.card : ℚ) := by dsimp only [wA]; exact div_mul_cancel₀ _ (ne_of_gt hn0)
    have hX : wX * n = (X.card : ℚ) := by dsimp only [wX]; exact div_mul_cancel₀ _ (ne_of_gt hn0)
    linarith only [h2, h4, hA, hX]
  have hcase2 : r2N * A.card ≤ mN := by
    have hq : (r2N : ℚ) * (A.card : ℚ) ≤ (mN : ℚ) := by
      have h1 : (wA + wX - 1 / 2) * wA ≤ eAX := by nlinarith only [hWA_lo', hWA_hi', hWX_hi', he_lo']
      have h2 : (mN : ℚ) = eAX * n ^ 2 := by
        dsimp only [eAX]; exact (div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hn0))).symm
      have h3 : (r2N : ℚ) * (A.card : ℚ) = (wA + wX - 1 / 2) * wA * n ^ 2 := by
        have hA : wA * n = (A.card : ℚ) := by dsimp only [wA]; exact div_mul_cancel₀ _ (ne_of_gt hn0)
        rw [hr2_eq, ← hA]; ring
      rw [h2, h3]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg n)
    exact_mod_cast hq
  have hltN := hB2 hcase2
  have hltQ : n ^ 2 * (mN : ℚ) + 50 * (r2N : ℚ) * (D2N : ℚ) < 50 * (mN : ℚ) ^ 2 := by
    have hq : ((nN ^ 2 * mN + 50 * r2N * D2N : ℕ) : ℚ) < ((50 * mN ^ 2 : ℕ) : ℚ) := by
      exact_mod_cast hltN
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_pow] at hq
    norm_num at hq; dsimp only [n]; exact hq
  have hnorm : eAX + 50 * (wA + wX - 1 / 2) * D2q < 50 * eAX ^ 2 := by
    have hn4 : (0 : ℚ) < n ^ 4 := by positivity
    have hm : eAX * n ^ 2 = (mN : ℚ) := by dsimp only [eAX]; exact div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hn0))
    have hD : D2q * n ^ 3 = (D2N : ℚ) := by dsimp only [D2q]; exact div_mul_cancel₀ _ (pow_ne_zero 3 (ne_of_gt hn0))
    have hlhs : n ^ 4 * (eAX + 50 * (wA + wX - 1 / 2) * D2q) =
        n ^ 2 * (mN : ℚ) + 50 * (r2N : ℚ) * (D2N : ℚ) := by
      rw [hr2_eq, ← hm, ← hD]; ring
    have hrhs : n ^ 4 * (50 * eAX ^ 2) = 50 * (mN : ℚ) ^ 2 := by rw [← hm]; ring
    nlinarith only [hltQ, hlhs, hrhs, hn4]
  have hvar_id : (1 / n) * ∑ y ∈ X, (((A.filter (G.Adj y)).card : ℚ) / n - eAX / wX) ^ 2 =
      D2q - eAX ^ 2 / wX := by
    have hsum_d : ∑ y ∈ X, ((A.filter (G.Adj y)).card : ℚ) = (mN : ℚ) := by dsimp only [mN]; rw [Nat.cast_sum]
    have hsum_d2 : ∑ y ∈ X, ((A.filter (G.Adj y)).card : ℚ) ^ 2 = (D2N : ℚ) := by
      dsimp only [D2N]; rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro _ _; rw [Nat.cast_pow]
    have hexp : ∑ y ∈ X, (((A.filter (G.Adj y)).card : ℚ) / n - eAX / wX) ^ 2 =
        (∑ y ∈ X, ((A.filter (G.Adj y)).card : ℚ) ^ 2) / n ^ 2 -
        2 * (eAX / wX) * ((∑ y ∈ X, ((A.filter (G.Adj y)).card : ℚ)) / n) +
        (X.card : ℚ) * (eAX / wX) ^ 2 := by
      have hpt : ∀ y ∈ X, (((A.filter (G.Adj y)).card : ℚ) / n - eAX / wX) ^ 2 =
          ((A.filter (G.Adj y)).card : ℚ) ^ 2 / n ^ 2 -
          2 * (eAX / wX) * (((A.filter (G.Adj y)).card : ℚ) / n) + (eAX / wX) ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
    rw [hexp, hsum_d, hsum_d2]
    have hX : wX * n = (X.card : ℚ) := by dsimp only [wX]; exact div_mul_cancel₀ _ (ne_of_gt hn0)
    have hm : eAX * n ^ 2 = (mN : ℚ) := by dsimp only [eAX]; exact div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hn0))
    have hD : D2q * n ^ 3 = (D2N : ℚ) := by dsimp only [D2q]; exact div_mul_cancel₀ _ (pow_ne_zero 3 (ne_of_gt hn0))
    rw [← hX, ← hm, ← hD]; field_simp; ring
  rw [hvar_id]
  have hr2_lo : (2 / 9 + 38887 / 100000 - 1 / 2 : ℚ) ≤ wA + wX - 1 / 2 := by
    linarith only [hWA_lo', hWX_lo']
  have hr2_pos : 0 < wA + wX - 1 / 2 := by linarith only [hr2_lo]
  have hD2_le : D2q ≤ (50 * (4003 / 100000 : ℚ) ^ 2 - 3998 / 100000) /
      (50 * (2 / 9 + 38887 / 100000 - 1 / 2)) := by
    have h1 : 50 * (wA + wX - 1 / 2) * D2q ≤ 50 * (4003 / 100000 : ℚ) ^ 2 - 3998 / 100000 := by
      nlinarith only [hnorm, he_lo', he_hi']
    have hD2_nn : 0 ≤ D2q := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hn0) 3)
    have h2 : 50 * (2 / 9 + 38887 / 100000 - 1 / 2 : ℚ) * D2q ≤ 50 * (wA + wX - 1 / 2) * D2q := by
      nlinarith only [hr2_lo, hD2_nn]
    rw [le_div_iff₀ (by norm_num)]; linarith only [h1, h2]
  have he2_ge : (3998 / 100000 : ℚ) ^ 2 / (38892 / 100000) ≤ eAX ^ 2 / wX := by
    rw [div_le_div_iff₀ (by norm_num) hwX_p]
    have h1 : (3998 / 100000 : ℚ) ^ 2 ≤ eAX ^ 2 := by nlinarith only [he_lo']
    nlinarith only [h1, hWX_hi']
  linarith only [hD2_le, he2_ge]

/-- Operator-norm bound on neighborhood-summed centered degrees. -/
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
    have h2 : (((B.filter (G.Adj v)).card : ℚ) / n ^ 2) * ∑ y ∈ B.filter (G.Adj v), g y ^ 2 =
        (1 / n ^ 2) * (((B.filter (G.Adj v)).card : ℚ) * ∑ y ∈ B.filter (G.Adj v), g y ^ 2) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hcs (by positivity)
  have hsum1 : ∑ v ∈ A, ((1 / n) * ∑ y ∈ B.filter (G.Adj v), g y) ^ 2 ≤
      (1 / n ^ 2) * ∑ v ∈ A,
        ((B.filter (G.Adj v)).card : ℚ) * ∑ y ∈ B.filter (G.Adj v), g y ^ 2 := by
    calc ∑ v ∈ A, ((1 / n) * ∑ y ∈ B.filter (G.Adj v), g y) ^ 2
        ≤ ∑ v ∈ A, (((B.filter (G.Adj v)).card : ℚ) / n ^ 2) *
            ∑ y ∈ B.filter (G.Adj v), g y ^ 2 := Finset.sum_le_sum hpt
      _ = (1 / n ^ 2) * ∑ v ∈ A,
            ((B.filter (G.Adj v)).card : ℚ) * ∑ y ∈ B.filter (G.Adj v), g y ^ 2 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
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
    apply Finset.sum_le_sum; intro y _
    have hle : ∑ v ∈ A, (if G.Adj v y then ((B.filter (G.Adj v)).card : ℚ) else 0) ≤
        ((∑ u ∈ A, (B.filter (G.Adj u)).card : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_le_sum; intro v _
      by_cases hadj : G.Adj v y
      · simp [hadj]
      · simp [hadj]
    have := mul_le_mul_of_nonneg_left hle (sq_nonneg (g y))
    linarith
  have hfinal := mul_le_mul_of_nonneg_left
    (le_trans hsum1 (mul_le_mul_of_nonneg_left hswap (by positivity)))
    (show (0 : ℚ) ≤ 1 / n by positivity)
  have hrhs : (1 / n) * ((1 / n ^ 2) *
      (((∑ u ∈ A, (B.filter (G.Adj u)).card : ℕ) : ℚ) * ∑ y ∈ B, g y ^ 2)) =
      (((∑ u ∈ A, (B.filter (G.Adj u)).card : ℕ) : ℚ) / n ^ 2) *
      ((1 / n) * ∑ y ∈ B, g y ^ 2) := by ring
  linarith

/-- Casts a natural bipartite completion lower bound into normalized `ℚ`. -/
lemma bipartite_lb_rat {nN aN bN mN : ℕ} (hn_pos : 0 < nN) (h2a : 2 * aN ≤ nN)
    (hlb : bN * nN ^ 2 < 25 * (nN - 2 * aN) * mN) :
    (bN : ℚ) / (nN : ℚ) <
      25 * (1 - 2 * ((aN : ℚ) / (nN : ℚ))) * ((mN : ℚ) / (nN : ℚ) ^ 2) := by
  set n : ℚ := (nN : ℚ)
  have hn0 : (0 : ℚ) < n := Nat.cast_pos.mpr hn_pos
  have hq : (bN : ℚ) * n ^ 2 < 25 * (n - 2 * (aN : ℚ)) * (mN : ℚ) := by
    have h1 : ((bN * nN ^ 2 : ℕ) : ℚ) < ((25 * (nN - 2 * aN) * mN : ℕ) : ℚ) := by exact_mod_cast hlb
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h2a, Nat.cast_mul] at h1
    norm_num at h1; dsimp only [n]; exact h1
  have hlhs : n ^ 3 * ((bN : ℚ) / n) = (bN : ℚ) * n ^ 2 := by field_simp
  have hrhs : n ^ 3 * (25 * (1 - 2 * ((aN : ℚ) / n)) * ((mN : ℚ) / n ^ 2)) =
      25 * (n - 2 * (aN : ℚ)) * (mN : ℚ) := by field_simp
  have hn3 : (0 : ℚ) < n ^ 3 := by positivity
  nlinarith only [hq, hlhs, hrhs, hn3]

/-- Decomposes normalized `S_X(v)` over the two complementary classes `B` and `C`. -/
lemma sx_decomp_rat {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V}
    (_hdAB : Disjoint A B) (_hdAC : Disjoint A C) (hdBC : Disjoint B C)
    (huniv : A ∪ B ∪ C = Finset.univ)
    (hIA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    {v : V} (hv : v ∈ A) :
    let n : ℚ := Fintype.card V
    ((∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card : ℕ) : ℚ) / n ^ 2 =
      (1 / n) * ∑ y ∈ B.filter (G.Adj v), ((A.filter (G.Adj y)).card : ℚ) / n +
      (1 / n) * ∑ z ∈ C.filter (G.Adj v), ((A.filter (G.Adj z)).card : ℚ) / n := by
  dsimp only
  set n : ℚ := (Fintype.card V : ℚ)
  have hnat : ∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card =
      ∑ y ∈ B.filter (G.Adj v), (A.filter (G.Adj y)).card +
      ∑ z ∈ C.filter (G.Adj v), (A.filter (G.Adj z)).card := by
    have hswap : ∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card =
        ∑ w ∈ Finset.univ.filter (G.Adj v), (A.filter (G.Adj w)).card := by
      simp_rw [Finset.card_filter, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _
      by_cases h1 : G.Adj v w
      · simp only [h1, true_and, ↓reduceIte]
        apply Finset.sum_congr rfl; intro x _
        simp [G.adj_comm]
      · simp [h1]
    rw [hswap, ← huniv, Finset.filter_union, Finset.filter_union]
    have hA0 : A.filter (G.Adj v) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun w hw => hIA v hv w hw
    rw [hA0, Finset.empty_union,
      Finset.sum_union (hdBC.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rw [hnat, Nat.cast_add, add_div, Nat.cast_sum, Nat.cast_sum]
  have h1 : (∑ y ∈ B.filter (G.Adj v), ((A.filter (G.Adj y)).card : ℚ)) / n ^ 2 =
      (1 / n) * ∑ y ∈ B.filter (G.Adj v), ((A.filter (G.Adj y)).card : ℚ) / n := by
    rw [← Finset.sum_div]; ring
  have h2 : (∑ z ∈ C.filter (G.Adj v), ((A.filter (G.Adj z)).card : ℚ)) / n ^ 2 =
      (1 / n) * ∑ z ∈ C.filter (G.Adj v), ((A.filter (G.Adj z)).card : ℚ) / n := by
    rw [← Finset.sum_div]; ring
  rw [h1, h2]

/-- Casts `4 * QA^2 ≤ (|B|*|C| - eBC) * s2A` into normalized `ℚ`. -/
lemma h4Q_cast_rat {nN bN cN eBCN QN s2N : ℕ}
    (hn_pos : 0 < nN) (heBC_le : eBCN ≤ bN * cN)
    (h4Q : 4 * QN ^ 2 ≤ (bN * cN - eBCN) * s2N) :
    let n : ℚ := nN
    4 * ((QN : ℚ) / n ^ 3) ^ 2 ≤
      (((bN : ℚ) / n) * ((cN : ℚ) / n) - (eBCN : ℚ) / n ^ 2) * ((s2N : ℚ) / n ^ 4) := by
  dsimp only
  set n : ℚ := (nN : ℚ)
  have hn0 : (0 : ℚ) < n := Nat.cast_pos.mpr hn_pos
  have hq : 4 * (QN : ℚ) ^ 2 ≤ ((bN : ℚ) * (cN : ℚ) - (eBCN : ℚ)) * (s2N : ℚ) := by
    have h1 : ((4 * QN ^ 2 : ℕ) : ℚ) ≤ (((bN * cN - eBCN) * s2N : ℕ) : ℚ) := by exact_mod_cast h4Q
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_sub heBC_le, Nat.cast_mul] at h1
    norm_num at h1; exact h1
  have hlhs : n ^ 6 * (4 * ((QN : ℚ) / n ^ 3) ^ 2) = 4 * (QN : ℚ) ^ 2 := by field_simp
  have hrhs : n ^ 6 * ((((bN : ℚ) / n) * ((cN : ℚ) / n) - (eBCN : ℚ) / n ^ 2) * ((s2N : ℚ) / n ^ 4)) =
      ((bN : ℚ) * (cN : ℚ) - (eBCN : ℚ)) * (s2N : ℚ) := by field_simp
  have hn6 : (0 : ℚ) < n ^ 6 := by positivity
  nlinarith only [hq, hlhs, hrhs, hn6]

/-- Normalized `ℚ` wrapper around `neighborhood_bot_weighted` for a single vertex `v ∈ A`. -/
lemma neighborhood_bot_weighted_rat {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (heven : 2 ∣ Fintype.card V)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hn_pos : 0 < Fintype.card V)
    {A : Finset V} (hIA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (h2A : 2 * A.card < Fintype.card V)
    {v : V} (hv : v ∈ A) :
    let n : ℚ := Fintype.card V
    let wA : ℚ := A.card / n
    let dv : ℚ := (Finset.univ.filter (G.Adj v)).card / n
    let sx : ℚ := (∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card : ℕ) / n ^ 2
    let sx2 : ℚ := (∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card ^ 2 : ℕ) / n ^ 3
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
  have h5dvN : 5 * dvN < 2 * nN := by
    have hNv : G.IsIndepSet (G.neighborSet v) := fun a ha b hb _ hab => not_adj_of_cf3 hTF ha hab hb
    have h := hα (G.neighborSet v) hNv
    have hc : (G.neighborSet v).ncard = dvN := by
      have : G.neighborSet v = ((Finset.univ.filter (G.Adj v) : Finset V) : Set V) := by ext w; simp
      rw [this, Set.ncard_coe_finset]
    omega
  have hdv_lt : (dvN : ℚ) / n < 2 / 5 := by
    rw [div_lt_iff₀ hn0]
    have : (5 * dvN : ℚ) < (2 * nN : ℚ) := by exact_mod_cast h5dvN
    dsimp only [n]; linarith only [this]
  have hsx2_leN : sx2N ≤ dvN * sxN := by
    calc sx2N = ∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card *
            (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card := by
            apply Finset.sum_congr rfl; intro _ _; rw [sq]
      _ ≤ ∑ x ∈ A, dvN * (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card := by
            apply Finset.sum_le_sum; intro x _
            apply Nat.mul_le_mul_right
            exact Finset.card_le_card fun w hw => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.1
      _ = dvN * sxN := by rw [← Finset.mul_sum]
  have hsx2_le : (sx2N : ℚ) / n ^ 3 ≤ ((dvN : ℚ) / n) * ((sxN : ℚ) / n ^ 2) := by
    have hq : (sx2N : ℚ) ≤ (dvN : ℚ) * (sxN : ℚ) := by exact_mod_cast hsx2_leN
    have hrhs : ((dvN : ℚ) / n) * ((sxN : ℚ) / n ^ 2) = ((dvN : ℚ) * (sxN : ℚ)) / n ^ 3 := by ring
    rw [hrhs]; exact div_le_div_of_nonneg_right hq (pow_nonneg (le_of_lt hn0) 3)
  refine ⟨hdv_lt, hsx2_le, ?_⟩
  intro hcov_q
  have hcovN : nN ≤ 2 * (A.card + dvN) := by
    have h1 : n ≤ 2 * ((A.card : ℚ) + (dvN : ℚ)) := by
      rw [← add_div, le_div_iff₀ hn0] at hcov_q; linarith only [hcov_q]
    dsimp only [n] at h1; exact_mod_cast h1
  have h2dvN : 2 * dvN < nN := by omega
  have hS2N := neighborhood_bot_weighted G hTF heven hH hIA h2A hv h2dvN hcovN
  dsimp only at hS2N
  set r1N := A.card + dvN - nN / 2
  set r2N := nN / 2 - dvN
  have hr1_eq : (r1N : ℚ) = ((A.card : ℚ) / n + (dvN : ℚ) / n - 1 / 2) * n := by
    have h1 : 2 * r1N + nN = 2 * A.card + 2 * dvN := by omega
    have h2 : 2 * (r1N : ℚ) + n = 2 * (A.card : ℚ) + 2 * (dvN : ℚ) := by
      dsimp only [n]; exact_mod_cast h1
    field_simp; linarith only [h2]
  have hr2_eq : (r2N : ℚ) = (1 / 2 - (dvN : ℚ) / n) * n := by
    have h1 : 2 * r2N + 2 * dvN = nN := by omega
    have h2 : 2 * (r2N : ℚ) + 2 * (dvN : ℚ) = n := by dsimp only [n]; exact_mod_cast h1
    field_simp; linarith only [h2]
  constructor
  · intro hC1
    have hC1N : r1N * dvN ≤ sxN := by
      have hq : (r1N : ℚ) * (dvN : ℚ) ≤ (sxN : ℚ) := by
        rw [hr1_eq]
        have hmul := mul_le_mul_of_nonneg_right hC1 (sq_nonneg n)
        have h1 : ((A.card : ℚ) / n + (dvN : ℚ) / n - 1 / 2) * ((dvN : ℚ) / n) * n ^ 2 =
            ((A.card : ℚ) / n + (dvN : ℚ) / n - 1 / 2) * n * (dvN : ℚ) := by field_simp
        have h2 : ((sxN : ℚ) / n ^ 2) * n ^ 2 = (sxN : ℚ) := by field_simp
        linarith only [hmul, h1, h2]
      exact_mod_cast hq
    have hltN := hS2N.2.1 hC1N
    have hltQ : n ^ 2 * (sxN : ℚ) + 50 * (r1N : ℚ) * (sx2N : ℚ) < 50 * (sxN : ℚ) ^ 2 := by
      have h1 : ((nN ^ 2 * sxN + 50 * r1N * sx2N : ℕ) : ℚ) < ((50 * sxN ^ 2 : ℕ) : ℚ) := by
        exact_mod_cast hltN
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_mul, Nat.cast_pow] at h1
      norm_num at h1; dsimp only [n]; exact h1
    have hn4 : (0 : ℚ) < 50 * n ^ 4 := by positivity
    have hlhs : 50 * n ^ 4 * ((sxN : ℚ) / n ^ 2 / 50 +
        ((A.card : ℚ) / n + (dvN : ℚ) / n - 1 / 2) * ((sx2N : ℚ) / n ^ 3)) =
        n ^ 2 * (sxN : ℚ) + 50 * (r1N : ℚ) * (sx2N : ℚ) := by rw [hr1_eq]; field_simp
    have hrhs : 50 * n ^ 4 * ((sxN : ℚ) / n ^ 2) ^ 2 = 50 * (sxN : ℚ) ^ 2 := by field_simp
    nlinarith only [hltQ, hlhs, hrhs, hn4]
  · intro hC2
    have hC2N : sxN ≤ r1N * dvN := by
      have hq : (sxN : ℚ) ≤ (r1N : ℚ) * (dvN : ℚ) := by
        rw [hr1_eq]
        have hmul := mul_le_mul_of_nonneg_right hC2 (sq_nonneg n)
        have h1 : ((A.card : ℚ) / n + (dvN : ℚ) / n - 1 / 2) * ((dvN : ℚ) / n) * n ^ 2 =
            ((A.card : ℚ) / n + (dvN : ℚ) / n - 1 / 2) * n * (dvN : ℚ) := by field_simp
        have h2 : ((sxN : ℚ) / n ^ 2) * n ^ 2 = (sxN : ℚ) := by field_simp
        linarith only [hmul, h1, h2]
      exact_mod_cast hq
    have hsx_le_adv : sxN ≤ A.card * dvN := le_trans hC2N (Nat.mul_le_mul_right _ (by omega))
    have hltN := hS2N.2.2 hC2N
    have hltQ : n ^ 2 * ((A.card : ℚ) * (dvN : ℚ) - (sxN : ℚ)) + 50 * (r2N : ℚ) * (sx2N : ℚ) <
        50 * (r2N : ℚ) * (dvN : ℚ) * (sxN : ℚ) := by
      have h1 : ((nN ^ 2 * (A.card * dvN - sxN) + 50 * r2N * sx2N : ℕ) : ℚ) <
          ((50 * r2N * dvN * sxN : ℕ) : ℚ) := by exact_mod_cast hltN
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hsx_le_adv, Nat.cast_mul,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at h1
      norm_num at h1; dsimp only [n]; exact h1
    have hn4 : (0 : ℚ) < 50 * n ^ 4 := by positivity
    have hlhs : 50 * n ^ 4 * ((((A.card : ℚ) / n) * ((dvN : ℚ) / n) - (sxN : ℚ) / n ^ 2) / 50 +
        (1 / 2 - (dvN : ℚ) / n) * ((sx2N : ℚ) / n ^ 3)) =
        n ^ 2 * ((A.card : ℚ) * (dvN : ℚ) - (sxN : ℚ)) + 50 * (r2N : ℚ) * (sx2N : ℚ) := by
      rw [hr2_eq]; field_simp
    have hrhs : 50 * n ^ 4 * ((1 / 2 - (dvN : ℚ) / n) * ((dvN : ℚ) / n) * ((sxN : ℚ) / n ^ 2)) =
        50 * (r2N : ℚ) * (dvN : ℚ) * (sxN : ℚ) := by rw [hr2_eq]; field_simp
    nlinarith only [hltQ, hlhs, hrhs, hn4]

/-- Exact SOS cubic bound for Case 2 of `S₂` at Corner 1:
    `((50*(1/2 - dv)*dv + 1)*mu - wA)*dv ≤ 50*(1/2 - dv)*(mu^2*dv + 1/1000)`. -/
lemma sx2_case2_cubic_rat {wA dv mu : ℚ}
    (hwA_lo : 38887 / 100000 ≤ wA) (hdv_nn : 0 ≤ dv) (hdv_hi : dv < 2 / 5)
    (hmu_lo : 17996 / 100000 ≤ mu) (hmu_hi : mu ≤ 18006 / 100000) :
    let r2 : ℚ := 1 / 2 - dv
    ((50 * r2 * dv + 1) * mu - wA) * dv ≤ 50 * r2 * (mu ^ 2 * dv + 1 / 1000) := by
  dsimp only
  set r2 : ℚ := 1 / 2 - dv
  have hr2_pos : 0 < r2 := by dsimp only [r2]; linarith only [hdv_hi]
  have hmL2 : (17996 / 100000 : ℚ) ^ 2 ≤ mu ^ 2 := by
    rw [sq, sq]; exact mul_self_le_mul_self (by norm_num) hmu_lo
  have hr2dv_nn : 0 ≤ 50 * r2 * dv :=
    mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hr2_pos)) hdv_nn
  have hslope_nn : 0 ≤ 50 * r2 * dv + 1 := add_nonneg hr2dv_nn zero_le_one
  have hs1 : 50 * r2 * dv * (17996 / 100000 : ℚ) ^ 2 ≤ 50 * r2 * dv * mu ^ 2 :=
    mul_le_mul_of_nonneg_left hmL2 hr2dv_nn
  have hs2 : (50 * r2 * dv + 1) * dv * mu ≤ (50 * r2 * dv + 1) * dv * (18006 / 100000) :=
    mul_le_mul_of_nonneg_left hmu_hi (mul_nonneg hslope_nn hdv_nn)
  have hs3 : (38887 / 100000 : ℚ) * dv ≤ wA * dv := mul_le_mul_of_nonneg_right hwA_lo hdv_nn
  have hP_nn : 0 ≤ (9003 / 1000 : ℚ) * dv ^ 3 - (6121 / 1000) * dv ^ 2 +
      (96845 / 100000) * dv + 1 / 40 := by
    have h400 : 400000 * ((9003 / 1000 : ℚ) * dv ^ 3 - (6121 / 1000) * dv ^ 2 +
        (96845 / 100000) * dv + 1 / 40) =
        9003 * dv * (20 * dv - 7) ^ 2 + (269 * dv - 100) ^ 2 + 79 * dv ^ 2 + 33 * dv := by ring
    have hrhs_nn : 0 ≤ 9003 * dv * (20 * dv - 7) ^ 2 + (269 * dv - 100) ^ 2 +
        79 * dv ^ 2 + 33 * dv := by positivity
    exact nonneg_of_mul_nonneg_right (h400 ▸ hrhs_nn) (by norm_num : (0 : ℚ) < 400000)
  have hpoly : 50 * r2 * ((17996 / 100000 : ℚ) ^ 2 * dv + 1 / 1000) -
      ((50 * r2 * dv + 1) * (18006 / 100000) - 38887 / 100000) * dv =
      (50 * (18006 / 100000 : ℚ)) * dv ^ 3 -
      (50 * (17996 / 100000 : ℚ) ^ 2 + 25 * (18006 / 100000)) * dv ^ 2 +
      (25 * (17996 / 100000 : ℚ) ^ 2 - 1 / 20 - 18006 / 100000 + 38887 / 100000) * dv + 1 / 40 := by
    have hsym : ∀ (mL2 mH aL : ℚ),
        50 * (1 / 2 - dv) * (mL2 * dv + 1 / 1000) - ((50 * (1 / 2 - dv) * dv + 1) * mH - aL) * dv =
        (50 * mH) * dv ^ 3 - (50 * mL2 + 25 * mH) * dv ^ 2 +
        (25 * mL2 - 1 / 20 - mH + aL) * dv + 1 / 40 := fun _ _ _ => by ring
    dsimp only [r2]; exact hsym _ _ _
  have hc3 : (50 * (18006 / 100000 : ℚ)) = 9003 / 1000 := by norm_num
  have hc2 : 50 * (17996 / 100000 : ℚ) ^ 2 + 25 * (18006 / 100000) ≤ 6121 / 1000 := by norm_num
  have hc1 : (96845 / 100000 : ℚ) ≤
      25 * (17996 / 100000 : ℚ) ^ 2 - 1 / 20 - 18006 / 100000 + 38887 / 100000 := by norm_num
  have hQ_ge_P : (9003 / 1000 : ℚ) * dv ^ 3 - (6121 / 1000) * dv ^ 2 +
      (96845 / 100000) * dv + 1 / 40 ≤
      50 * r2 * ((17996 / 100000 : ℚ) ^ 2 * dv + 1 / 1000) -
      ((50 * r2 * dv + 1) * (18006 / 100000) - 38887 / 100000) * dv := by
    rw [hpoly, hc3]
    have ht2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg dv)
    have ht1 := mul_le_mul_of_nonneg_right hc1 hdv_nn
    exact add_le_add (add_le_add (sub_le_sub_left ht2 _) ht1) le_rfl
  have hq_nn : 0 ≤ 50 * r2 * ((17996 / 100000 : ℚ) ^ 2 * dv + 1 / 1000) -
      ((50 * r2 * dv + 1) * (18006 / 100000) - 38887 / 100000) * dv :=
    le_trans hP_nn hQ_ge_P
  have hcalc1 : ∀ a b : ℚ, (50 * r2 * dv + 1) * dv * a - b * dv = ((50 * r2 * dv + 1) * a - b) * dv :=
    fun _ _ => by ring
  have hcalc2 : ∀ x : ℚ, 50 * r2 * (x * dv + 1 / 1000) = 50 * r2 * dv * x + 50 * r2 * (1 / 1000) :=
    fun _ => by ring
  calc ((50 * r2 * dv + 1) * mu - wA) * dv
      = (50 * r2 * dv + 1) * dv * mu - wA * dv := (hcalc1 mu wA).symm
    _ ≤ (50 * r2 * dv + 1) * dv * (18006 / 100000) - (38887 / 100000) * dv := sub_le_sub hs2 hs3
    _ = ((50 * r2 * dv + 1) * (18006 / 100000) - 38887 / 100000) * dv := hcalc1 _ _
    _ ≤ 50 * r2 * ((17996 / 100000 : ℚ) ^ 2 * dv + 1 / 1000) := sub_nonneg.mp hq_nn
    _ = 50 * r2 * dv * (17996 / 100000 : ℚ) ^ 2 + 50 * r2 * (1 / 1000) := hcalc2 _
    _ ≤ 50 * r2 * dv * mu ^ 2 + 50 * r2 * (1 / 1000) := add_le_add hs1 le_rfl
    _ = 50 * r2 * (mu ^ 2 * dv + 1 / 1000) := (hcalc2 _).symm

/-- Step 2 (Unified zero-Taylor pointwise upper bound on `sx2(v)` at Corner 1):
    for every `v ∈ C₀` (all `dv ∈ [0, 2/5)` and both `S₂` branches),
    `sx2 ≤ mu^2 * dv + 12/10000 + (2/3)*det + (5000/9)*err^2 + 15*(det + err)^2`. -/
lemma sx2_corner1_pointwise_rat
    {wA dv sx sx2 det err : ℚ}
    (hwA_lo : 38887 / 100000 ≤ wA) (hwA_hi : wA ≤ 38892 / 100000)
    (hdv_nn : 0 ≤ dv) (hdv_hi : dv < 2 / 5)
    (hsx2_le : sx2 ≤ dv * sx)
    (hdet_nn : 0 ≤ det)
    (hdecomp : sx - (1 / (25 * (1 - 2 * wA))) * dv = det + err)
    (hS2 : 1 / 2 ≤ wA + dv →
      ((wA + dv - 1 / 2) * dv ≤ sx →
        sx / 50 + (wA + dv - 1 / 2) * sx2 < sx ^ 2) ∧
      (sx ≤ (wA + dv - 1 / 2) * dv →
        (wA * dv - sx) / 50 + (1 / 2 - dv) * sx2 < (1 / 2 - dv) * dv * sx)) :
    let mu := 1 / (25 * (1 - 2 * wA))
    sx2 ≤ mu ^ 2 * dv + 12 / 10000 + (2 / 3) * det + (5000 / 9) * err ^ 2 +
      15 * (det + err) ^ 2 := by
  dsimp only
  set p : ℚ := 1 - 2 * wA
  set mu : ℚ := 1 / (25 * p)
  set t : ℚ := det + err
  have hp_lo : 1 - 2 * (38892 / 100000 : ℚ) ≤ p := by dsimp only [p]; linarith only [hwA_hi]
  have hp_hi : p ≤ 1 - 2 * (38887 / 100000 : ℚ) := by dsimp only [p]; linarith only [hwA_lo]
  have hp_pos : 0 < p := by linarith only [hp_lo]
  have hmu_lo : 17996 / 100000 ≤ mu := by
    dsimp only [mu]; rw [le_div_iff₀ (by linarith only [hp_pos])]; linarith only [hp_hi]
  have hmu_hi : mu ≤ 18006 / 100000 := by
    dsimp only [mu]; rw [div_le_iff₀ (by linarith only [hp_pos])]; linarith only [hp_lo]
  have hmu_p : 25 * p * mu = 1 := by dsimp only [mu]; exact mul_div_cancel₀ _ (by linarith only [hp_pos])
  have hsx_eq : sx = mu * dv + t := by dsimp only [mu, p, t]; linarith only [hdecomp]
  -- First prove: sx2 ≤ mu^2 * dv + 1/1000 + (2/3) * max t 0 + 15 * t^2
  have hmain : sx2 ≤ mu ^ 2 * dv + 1 / 1000 + (2 / 3) * max t 0 + 15 * t ^ 2 := by
    have hmax_ge : t ≤ max t 0 := le_max_left t 0
    have hmax_nn : 0 ≤ max t 0 := le_max_right t 0
    by_cases hcut : dv < p / 2 + 1 / 15
    · -- Case 0: dv < p/2 + 1/15 < mu, so sx2 ≤ dv * sx = mu * dv^2 + dv * t ≤ mu^2 * dv + (2/3) * max t 0
      have hdv_le_mu : dv ≤ mu := by linarith only [hcut, hp_hi, hmu_lo]
      have h1 : mu * dv ^ 2 ≤ mu ^ 2 * dv := by
        have hmu_nn : 0 ≤ mu := by linarith only [hmu_lo]
        have hprod := mul_le_mul_of_nonneg_left hdv_le_mu (mul_nonneg hmu_nn hdv_nn)
        linarith only [hprod, show mu * dv * dv = mu * dv ^ 2 by ring,
          show mu * dv * mu = mu ^ 2 * dv by ring]
      have h2 : dv * t ≤ (2 / 3) * max t 0 := by
        have ha : dv * t ≤ dv * max t 0 := mul_le_mul_of_nonneg_left hmax_ge hdv_nn
        have hb : dv * max t 0 ≤ (2 / 3) * max t 0 :=
          mul_le_mul_of_nonneg_right (by linarith only [hdv_hi]) hmax_nn
        linarith only [ha, hb]
      have h3 : dv * sx = mu * dv ^ 2 + dv * t := by rw [hsx_eq]; ring
      have h4 : 0 ≤ (1 / 1000 : ℚ) + 15 * t ^ 2 := by positivity
      linarith only [hsx2_le, h3, h1, h2, h4]
    · -- Now dv ≥ p/2 + 1/15, so r1 = wA + dv - 1/2 = dv - p/2 ≥ 1/15 > 0
      have hdv_ge : p / 2 + 1 / 15 ≤ dv := not_lt.mp hcut
      set r1 : ℚ := wA + dv - 1 / 2
      have hr1_eq : r1 = dv - p / 2 := by dsimp only [r1, p]; ring
      have hr1_ge : 1 / 15 ≤ r1 := by linarith only [hr1_eq, hdv_ge]
      have hr1_pos : 0 < r1 := by linarith only [hr1_ge]
      have hcov : 1 / 2 ≤ wA + dv := by dsimp only [r1] at hr1_pos; linarith only [hr1_pos]
      obtain ⟨hC1, hC2⟩ := hS2 hcov
      by_cases hcase : r1 * dv ≤ sx
      · -- Case 1: r1 * sx2 < sx * (sx - 1/50) = r1 * mu^2 * dv + (2*mu*r1 + 1/50)*t + t^2
        have hlt1 := hC1 hcase
        have hid : sx * (sx - 1 / 50) = r1 * (mu ^ 2 * dv) + (2 * mu * r1 + 1 / 50) * t + t ^ 2 := by
          have hmup : mu * p = 1 / 25 := by linarith only [hmu_p]
          rw [hsx_eq, hr1_eq]
          have h1 : (mu * dv + t) * (mu * dv + t - 1 / 50) -
              ((dv - p / 2) * (mu ^ 2 * dv) + (2 * mu * (dv - p / 2) + 1 / 50) * t + t ^ 2) =
              (mu * p - 1 / 25) * (mu * dv / 2 + t) := by ring
          rw [hmup] at h1; linarith only [h1]
        have hslope_le : 2 * mu * r1 + 1 / 50 ≤ (2 / 3) * r1 := by
          nlinarith only [hmu_hi, hr1_ge]
        have hslope_nn : 0 ≤ 2 * mu * r1 + 1 / 50 := by nlinarith only [hmu_lo, hr1_pos]
        have ht1 : (2 * mu * r1 + 1 / 50) * t ≤ (2 / 3) * r1 * max t 0 := by
          have ha := mul_le_mul_of_nonneg_left hmax_ge hslope_nn
          have hb := mul_le_mul_of_nonneg_right hslope_le hmax_nn
          linarith only [ha, hb]
        have ht2 : t ^ 2 ≤ 15 * r1 * t ^ 2 := by
          have := mul_le_mul_of_nonneg_right (show (1 : ℚ) ≤ 15 * r1 by linarith only [hr1_ge]) (sq_nonneg t)
          linarith only [this]
        have hmul : r1 * sx2 ≤ r1 * (mu ^ 2 * dv + 1 / 1000 + (2 / 3) * max t 0 + 15 * t ^ 2) := by
          have h0 : 0 ≤ r1 * (1 / 1000) := by linarith only [hr1_pos]
          have hlin : r1 * sx2 ≤ sx * (sx - 1 / 50) := by linarith only [hlt1]
          linarith only [hlin, hid, ht1, ht2, h0,
            show r1 * (mu ^ 2 * dv + 1 / 1000 + 2 / 3 * max t 0 + 15 * t ^ 2) =
              r1 * (mu ^ 2 * dv) + r1 * (1 / 1000) + 2 / 3 * r1 * max t 0 + 15 * r1 * t ^ 2 by ring]
        exact le_of_mul_le_mul_left hmul hr1_pos
      · -- Case 2: (wA * dv - sx) / 50 + r2 * sx2 < r2 * dv * sx
        have hlt2 := hC2 (le_of_not_ge hcase)
        set r2 : ℚ := 1 / 2 - dv
        have hr2_def : r2 = 1 / 2 - dv := rfl
        have hr2_pos : 0 < r2 := by linarith only [hr2_def, hdv_hi]
        -- 50 * r2 * sx2 < ((50 * r2 * dv + 1) * mu - wA) * dv + (50 * r2 * dv + 1) * t
        have h50 : 50 * r2 * sx2 ≤ ((50 * r2 * dv + 1) * mu - wA) * dv + (50 * r2 * dv + 1) * t := by
          have h1 : 50 * r2 * sx2 < (50 * r2 * dv + 1) * sx - wA * dv := by
            dsimp only [r2] at hlt2 ⊢; linarith only [hlt2]
          rw [hsx_eq] at h1; linarith only [h1]
        -- Linear-in-t term: (50 * r2 * dv + 1) * t ≤ 50 * r2 * (2 / 3) * max t 0
        have hslope_le : 50 * r2 * dv + 1 ≤ 50 * r2 * (2 / 3) := by
          rw [hr2_def]; nlinarith only [hdv_nn, hdv_hi, sq_nonneg (2 / 5 - dv)]
        have hslope_nn : 0 ≤ 50 * r2 * dv + 1 := by nlinarith only [hr2_pos, hdv_nn]
        have ht1 : (50 * r2 * dv + 1) * t ≤ 50 * r2 * (2 / 3) * max t 0 := by
          have ha := mul_le_mul_of_nonneg_left hmax_ge hslope_nn
          have hb := mul_le_mul_of_nonneg_right hslope_le hmax_nn
          linarith only [ha, hb]
        -- Cubic SOS bound: ((50*r2*dv + 1)*mu - wA)*dv ≤ 50 * r2 * (mu^2 * dv + 1/1000)
        have hcubic : ((50 * r2 * dv + 1) * mu - wA) * dv ≤ 50 * r2 * (mu ^ 2 * dv + 1 / 1000) :=
          sx2_case2_cubic_rat hwA_lo hdv_nn hdv_hi hmu_lo hmu_hi
        have hmul : 50 * r2 * sx2 ≤
            50 * r2 * (mu ^ 2 * dv + 1 / 1000 + (2 / 3) * max t 0 + 15 * t ^ 2) := by
          have h0 : 0 ≤ 50 * r2 * (15 * t ^ 2) := by positivity
          linarith only [h50, hcubic, ht1, h0,
            show 50 * r2 * (mu ^ 2 * dv + 1 / 1000 + 2 / 3 * max t 0 + 15 * t ^ 2) =
              50 * r2 * (mu ^ 2 * dv + 1 / 1000) + 50 * r2 * (2 / 3) * max t 0 + 50 * r2 * (15 * t ^ 2) by ring]
        exact le_of_mul_le_mul_left hmul (by linarith only [hr2_pos])
  -- Eliminate max t 0 using det ≥ 0 and AM-GM on err!
  have ham : (2 / 3) * max t 0 ≤ (2 / 3) * det + 1 / 5000 + (5000 / 9) * err ^ 2 := by
    have hmax_le : max t 0 ≤ det + max err 0 := by
      apply max_le
      · dsimp only [t]; linarith only [le_max_left err 0]
      · linarith only [hdet_nn, le_max_right err 0]
    have herr_am : (2 / 3) * max err 0 ≤ 1 / 5000 + (5000 / 9) * err ^ 2 := by
      rcases le_total err 0 with hle | hge
      · rw [max_eq_right hle, mul_zero]; positivity
      · rw [max_eq_left hge]
        nlinarith only [sq_nonneg ((50 / 3) * err - 1 / 100)]
    linarith only [hmax_le, herr_am]
  linarith only [hmain, ham]

/-- Step 3 (Unconditional Corner-1 stability contradiction):
    proves `10001 * n < 45000 * |C₂|` (strictly breaking `2n/9`!) and consequently
    `90000 * |C₁| < 34999 * n` (strictly breaking `7n/18`!) on `R2.H1.R1.H2`. -/
lemma part_c_lower_bound_10001_45000 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (h4 : 4 ∣ Fintype.card V) (hn_pos : 0 < Fintype.card V)
    (he_hi : 20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2)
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
    (h5a : 5 * C₀.card < 2 * Fintype.card V) (h90c : 19 * Fintype.card V < 90 * C₂.card)
    (he01_lb : C₁.card * Fintype.card V ^ 2 <
      25 * (Fintype.card V - 2 * C₀.card) * ∑ u ∈ C₀, (C₁.filter (G.Adj u)).card)
    (he02_lb : C₂.card * Fintype.card V ^ 2 <
      25 * (Fintype.card V - 2 * C₀.card) * ∑ u ∈ C₀, (C₂.filter (G.Adj u)).card)
    (he12_lb : C₂.card * Fintype.card V ^ 2 <
      25 * (Fintype.card V - 2 * C₁.card) * ∑ u ∈ C₁, (C₂.filter (G.Adj u)).card)
    (h4Q0 : 4 * (∑ x ∈ C₀, (C₁.filter (G.Adj x)).card * (C₂.filter (G.Adj x)).card) ^ 2 ≤
      (C₁.card * C₂.card - ∑ u ∈ C₁, (C₂.filter (G.Adj u)).card) *
        ∑ v ∈ C₀, ∑ x ∈ C₀, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card ^ 2) :
    10001 * Fintype.card V < 45000 * C₂.card ∧ 90000 * C₁.card < 34999 * Fintype.card V := by
  set nN := Fintype.card V
  have hsum_cardN : C₀.card + C₁.card + C₂.card = nN := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩)
    rw [Finset.card_union_of_disjoint hd01, huniv, Finset.card_univ] at h1; omega
  suffices hc_gt : 10001 * nN < 45000 * C₂.card by exact ⟨hc_gt, by omega⟩
  by_contra hc_leN
  push Not at hc_leN
  have heven : 2 ∣ nN := dvd_trans ⟨2, by norm_num⟩ h4
  set n : ℚ := (nN : ℚ)
  have hn0 : (0 : ℚ) < n := Nat.cast_pos.mpr hn_pos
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
  have ha_lt_q : a < 2 / 5 := by
    dsimp only [a]; rw [div_lt_iff₀ hn0]
    have h1 : (5 * C₀.card : ℚ) < (2 * nN : ℚ) := by exact_mod_cast h5a
    dsimp only [n]; linarith only [h1]
  have hc_lo0_q : 19 / 90 < c := by
    dsimp only [c]; rw [lt_div_iff₀ hn0]
    have h1 : (19 * nN : ℚ) < (90 * C₂.card : ℚ) := by exact_mod_cast h90c
    dsimp only [n]; linarith only [h1]
  have hc_hi_q : c ≤ 10001 / 45000 := by
    dsimp only [c]; rw [div_le_iff₀ hn0]
    have h1 : (45000 * C₂.card : ℚ) ≤ (10001 * nN : ℚ) := by exact_mod_cast hc_leN
    dsimp only [n]; linarith only [h1]
  have h2a_N : 2 * C₀.card < nN := by omega
  have h2b_N : 2 * C₁.card < nN := by omega
  have h2c_N : 2 * C₂.card < nN := by omega
  have he01_q : b < 25 * (1 - 2 * a) * e01 := bipartite_lb_rat hn_pos (le_of_lt h2a_N) he01_lb
  have he02_q : c < 25 * (1 - 2 * a) * e02 := bipartite_lb_rat hn_pos (le_of_lt h2a_N) he02_lb
  have he12_q : c < 25 * (1 - 2 * b) * e12 := bipartite_lb_rat hn_pos (le_of_lt h2b_N) he12_lb
  have he_le_q : e01 + e02 + e12 ≤ 3 / 20 := by
    have hq : (20 : ℚ) * ((G.edgeSet.ncard : ℕ) : ℚ) ≤ 3 * n ^ 2 := by
      dsimp only [n]; exact_mod_cast he_hi
    rw [he_eq, Nat.cast_add, Nat.cast_add] at hq
    dsimp only [e01, e02, e12]
    rw [← add_div, ← add_div, div_le_iff₀ (by positivity)]
    linarith only [hq]
  -- Apply Step 1 (Corner-1 box bounds)
  obtain ⟨hc_gt, ha_lo, ha_hi, hb_lo, hb_hi, he01_lo, he01_hi, he02_lo, he02_hi,
    he12_lo, he12_hi, hex_012, hex10⟩ :=
    corner1_box_bounds hsum_q hcb_q hba_q ha_lt_q hc_lo0_q hc_hi_q he01_q he02_q he12_q he_le_q
  have ha_pos : 0 < a := by linarith only [ha_lo]
  have hb_pos : 0 < b := by linarith only [hb_lo]
  have hc_pos : 0 < c := by linarith only [hc_gt]
  have h12a : 0 < 1 - 2 * a := by linarith only [ha_hi]
  have h12b : 0 < 1 - 2 * b := by linarith only [hb_hi]
  -- Edge symmetry for reversed pairs
  have hs01N : ∑ u ∈ C₁, (C₀.filter (G.Adj u)).card = ∑ u ∈ C₀, (C₁.filter (G.Adj u)).card :=
    (sum_deg_symm G C₀ C₁).symm
  have hs02N : ∑ u ∈ C₂, (C₀.filter (G.Adj u)).card = ∑ u ∈ C₀, (C₂.filter (G.Adj u)).card :=
    (sum_deg_symm G C₀ C₂).symm
  -- Apply bipartite_deg_sq_upper in the 4 needed directions: (C0->C1), (C0->C2), (C1->C0), (C2->C0)
  have hB01 := (bipartite_deg_sq_upper G heven hH hd01 hI0 hI1 h2a_N (by omega)).2.1
  have hB10 := (bipartite_deg_sq_upper G heven hH hd01.symm hI1 hI0 h2b_N (by omega)).2.1
  have hB02 := (bipartite_deg_sq_upper G heven hH hd02 hI0 hI2 h2a_N (by omega)).2.1
  have hB20 := (bipartite_deg_sq_upper G heven hH hd02.symm hI2 hI0 h2c_N (by omega)).2.2
  -- Extract normalized variance bounds V01, V02, V10, V20
  set V01 : ℚ := (1 / n) * ∑ y ∈ C₁, (((C₀.filter (G.Adj y)).card : ℚ) / n - e01 / b) ^ 2
  set V02 : ℚ := (1 / n) * ∑ z ∈ C₂, (((C₀.filter (G.Adj z)).card : ℚ) / n - e02 / c) ^ 2
  set V10 : ℚ := (1 / n) * ∑ v ∈ C₀, (((C₁.filter (G.Adj v)).card : ℚ) / n - e01 / a) ^ 2
  set V20 : ℚ := (1 / n) * ∑ v ∈ C₀, (((C₂.filter (G.Adj v)).card : ℚ) / n - e02 / a) ^ 2
  have hv01 : V01 ≤ (21 / 100) * (e01 - b / (25 * (1 - 2 * a))) := by
    have h := bipartite_var_case1_rat G heven hn_pos ha_pos hb_pos h12a
      (by change (1 / 2 : ℚ) ≤ a + b; linarith only [ha_lo, hb_lo])
      (by rw [hs01N]; change e01 ≤ (a + b - 1 / 2) * a; nlinarith only [ha_lo, hb_lo, he01_hi])
      (by rw [hs01N]; change a - e01 / b ≤ 21 / 100
          have : (6997 / 100000 : ℚ) / (7 / 18) ≤ e01 / b := by
            rw [div_le_div_iff₀ (by norm_num) hb_pos]; nlinarith only [he01_lo, hb_hi]
          linarith only [this, ha_hi])
      (by rw [hs01N]; change (0 : ℚ) < a - e01 / b
          have : e01 / b ≤ (7004 / 100000 : ℚ) / (38885 / 100000) := by
            rw [div_le_div_iff₀ hb_pos (by norm_num)]; nlinarith only [he01_hi, hb_lo]
          linarith only [this, ha_lo])
      hB01
    dsimp only at h; simp_rw [hs01N] at h; exact h
  have hv02 : V02 ≤ (21 / 100) * (e02 - c / (25 * (1 - 2 * a))) := by
    have h := bipartite_var_case1_rat G heven hn_pos ha_pos hc_pos h12a
      (by change (1 / 2 : ℚ) ≤ a + c; linarith only [ha_lo, hc_gt])
      (by rw [hs02N]; change e02 ≤ (a + c - 1 / 2) * a; nlinarith only [ha_lo, hc_gt, he02_hi])
      (by rw [hs02N]; change a - e02 / c ≤ 21 / 100
          have : (3998 / 100000 : ℚ) / (10001 / 45000) ≤ e02 / c := by
            rw [div_le_div_iff₀ (by norm_num) hc_pos]; nlinarith only [he02_lo, hc_hi_q]
          linarith only [this, ha_hi])
      (by rw [hs02N]; change (0 : ℚ) < a - e02 / c
          have : e02 / c ≤ (4003 / 100000 : ℚ) / (2 / 9) := by
            rw [div_le_div_iff₀ hc_pos (by norm_num)]; nlinarith only [he02_hi, hc_gt]
          linarith only [this, ha_lo])
      hB02
    dsimp only at h; simp_rw [hs02N] at h; exact h
  have hv10 : V10 ≤ (21 / 100) * (e01 - a / (25 * (1 - 2 * b))) := by
    have h := bipartite_var_case1_rat G heven hn_pos hb_pos ha_pos h12b
      (by change (1 / 2 : ℚ) ≤ b + a; linarith only [hb_lo, ha_lo])
      (by change e01 ≤ (b + a - 1 / 2) * b; nlinarith only [hb_lo, ha_lo, he01_hi])
      (by change b - e01 / a ≤ 21 / 100
          have : (6997 / 100000 : ℚ) / (38892 / 100000) ≤ e01 / a := by
            rw [div_le_div_iff₀ (by norm_num) ha_pos]; nlinarith only [he01_lo, ha_hi]
          linarith only [this, hb_hi])
      (by change (0 : ℚ) < b - e01 / a
          have : e01 / a ≤ (7004 / 100000 : ℚ) / (38887 / 100000) := by
            rw [div_le_div_iff₀ ha_pos (by norm_num)]; nlinarith only [he01_hi, ha_lo]
          linarith only [this, hb_lo])
      hB10
    dsimp only at h; exact h
  have hv20 : V20 ≤ 32 / 10000 :=
    bipartite_var_case2_rat G heven hn_pos (le_of_lt hc_gt) hc_hi_q ha_lo ha_hi he02_lo he02_hi hB20
  have hv01_nn : 0 ≤ V01 := mul_nonneg (div_nonneg zero_le_one (le_of_lt hn0))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hv02_nn : 0 ≤ V02 := mul_nonneg (div_nonneg zero_le_one (le_of_lt hn0))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Step 3A: Lower bound on s2(C₀) via Q₀ = e01*e02/a + cov and AM-GM |cov| ≤ 10*V10 + V20/40
  let d1 : V → ℚ := fun v => ((C₁.filter (G.Adj v)).card : ℚ) / n
  let d2 : V → ℚ := fun v => ((C₂.filter (G.Adj v)).card : ℚ) / n
  let dv : V → ℚ := fun v => ((Finset.univ.filter (G.Adj v)).card : ℚ) / n
  let sx : V → ℚ := fun v =>
    ((∑ x ∈ C₀, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card : ℕ) : ℚ) / n ^ 2
  let sx2 : V → ℚ := fun v =>
    ((∑ x ∈ C₀, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card ^ 2 : ℕ) : ℚ) / n ^ 3
  set Q0 : ℚ := (1 / n) * ∑ v ∈ C₀, d1 v * d2 v
  set cov : ℚ := (1 / n) * ∑ v ∈ C₀, (d1 v - e01 / a) * (d2 v - e02 / a)
  set s2_0 : ℚ := (1 / n) * ∑ v ∈ C₀, sx2 v
  have hsum_d1 : (1 / n) * ∑ v ∈ C₀, d1 v = e01 := by
    dsimp only [d1, e01]; rw [← Finset.sum_div, ← Nat.cast_sum]; ring
  have hsum_d2 : (1 / n) * ∑ v ∈ C₀, d2 v = e02 := by
    dsimp only [d2, e02]; rw [← Finset.sum_div, ← Nat.cast_sum]; ring
  have hdv_split : ∀ v ∈ C₀, dv v = d1 v + d2 v := by
    intro v hv
    dsimp only [dv, d1, d2]
    have hnat : (Finset.univ.filter (G.Adj v)).card =
        (C₁.filter (G.Adj v)).card + (C₂.filter (G.Adj v)).card := by
      rw [← huniv, Finset.filter_union, Finset.filter_union]
      have h0 : C₀.filter (G.Adj v) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun w hw => hI0 v hv w hw
      rw [h0, Finset.empty_union,
        Finset.card_union_of_disjoint (hd12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [hnat, Nat.cast_add, add_div]
  have hcov_id : Q0 = e01 * e02 / a + cov := by
    have hexp : ∑ v ∈ C₀, (d1 v - e01 / a) * (d2 v - e02 / a) =
        ∑ v ∈ C₀, d1 v * d2 v - (e02 / a) * ∑ v ∈ C₀, d1 v -
        (e01 / a) * ∑ v ∈ C₀, d2 v + (C₀.card : ℚ) * ((e01 / a) * (e02 / a)) := by
      have hpt : ∀ v ∈ C₀, (d1 v - e01 / a) * (d2 v - e02 / a) =
          d1 v * d2 v - (e02 / a) * d1 v - (e01 / a) * d2 v + (e01 / a) * (e02 / a) := fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    dsimp only [cov, Q0]; rw [hexp]
    have hA : (1 / n) * ((C₀.card : ℚ) * ((e01 / a) * (e02 / a))) = e01 * e02 / a := by
      dsimp only [a]; field_simp
    have h1 : (1 / n) * ((e02 / a) * ∑ v ∈ C₀, d1 v) = (e02 / a) * e01 := by rw [← hsum_d1]; ring
    have h2 : (1 / n) * ((e01 / a) * ∑ v ∈ C₀, d2 v) = (e01 / a) * e02 := by rw [← hsum_d2]; ring
    rw [mul_add, mul_sub, mul_sub, hA, h1, h2]; ring
  have hcov_ge : -(10 * V10 + V20 / 40) ≤ cov := by
    have hpt : ∀ v ∈ C₀, -(10 * (d1 v - e01 / a) ^ 2 + (d2 v - e02 / a) ^ 2 / 40) ≤
        (d1 v - e01 / a) * (d2 v - e02 / a) := fun v _ => by
      nlinarith only [sq_nonneg (20 * (d1 v - e01 / a) + (d2 v - e02 / a))]
    have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (div_nonneg zero_le_one (le_of_lt hn0))
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hs
    dsimp only [cov, V10, V20, d1, d2] at hs ⊢
    linarith only [hs, show (1 / n) * -(10 * ∑ v ∈ C₀, (((C₁.filter (G.Adj v)).card : ℚ) / n - e01 / a) ^ 2 +
        (∑ v ∈ C₀, (((C₂.filter (G.Adj v)).card : ℚ) / n - e02 / a) ^ 2) / 40) =
        -(10 * ((1 / n) * ∑ v ∈ C₀, (((C₁.filter (G.Adj v)).card : ℚ) / n - e01 / a) ^ 2) +
          ((1 / n) * ∑ v ∈ C₀, (((C₂.filter (G.Adj v)).card : ℚ) / n - e02 / a) ^ 2) / 40) by ring]
  have hQ0_ge : 7051 / 1000000 ≤ Q0 := by
    have hmQ : (6997 / 100000 : ℚ) * (3998 / 100000) / (38892 / 100000) ≤ e01 * e02 / a := by
      rw [div_le_div_iff₀ (by norm_num) ha_pos]
      have hprod : (6997 / 100000 : ℚ) * (3998 / 100000) ≤ e01 * e02 := by
        nlinarith only [he01_lo, he02_lo]
      nlinarith only [hprod, ha_hi]
    have hv10_num : V10 ≤ (21 / 100) * (29 / 1000000) := by linarith only [hv10, hex10]
    linarith only [hcov_id, hcov_ge, hmQ, hv10_num, hv20]
  have h4Q_rat : 4 * Q0 ^ 2 ≤ (b * c - e12) * s2_0 := by
    have hQ_eq : Q0 = ((∑ x ∈ C₀, (C₁.filter (G.Adj x)).card * (C₂.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 3 := by
      dsimp only [Q0, d1, d2]
      have : ∀ x ∈ C₀, (((C₁.filter (G.Adj x)).card : ℚ) / n) * (((C₂.filter (G.Adj x)).card : ℚ) / n) =
          (((C₁.filter (G.Adj x)).card * (C₂.filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2 := by
        intro x _; rw [Nat.cast_mul]; ring
      rw [Finset.sum_congr rfl this, ← Finset.sum_div, Nat.cast_sum]; ring
    have hs2_eq : s2_0 = ((∑ v ∈ C₀, ∑ x ∈ C₀,
        (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card ^ 2 : ℕ) : ℚ) / n ^ 4 := by
      dsimp only [s2_0, sx2]; rw [← Finset.sum_div, Nat.cast_sum]; ring
    have he12_le : ∑ u ∈ C₁, (C₂.filter (G.Adj u)).card ≤ C₁.card * C₂.card := by
      calc ∑ u ∈ C₁, (C₂.filter (G.Adj u)).card ≤ ∑ _u ∈ C₁, C₂.card :=
            Finset.sum_le_sum fun u _ => Finset.card_le_card (Finset.filter_subset _ _)
        _ = C₁.card * C₂.card := by rw [Finset.sum_const, smul_eq_mul]
    rw [hQ_eq, hs2_eq]
    exact h4Q_cast_rat hn_pos he12_le h4Q0
  have hs2_lb : 428 / 100000 ≤ s2_0 := by
    have hbc_pos : 0 < b * c - e12 := by nlinarith only [hb_lo, hc_gt, he12_hi]
    have hbc_hi : b * c - e12 ≤ (7 / 18) * (10001 / 45000) - 3998 / 100000 := by
      nlinarith only [hb_hi, hc_hi_q, hc_gt, he12_lo]
    have h4Q_lo : 4 * (7051 / 1000000 : ℚ) ^ 2 ≤ 4 * Q0 ^ 2 := by nlinarith only [hQ0_ge]
    have hs2_nn : 0 ≤ s2_0 := mul_nonneg (div_nonneg zero_le_one (le_of_lt hn0))
      (Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hn0) 3))
    nlinarith only [h4Q_rat, h4Q_lo, hbc_hi, hs2_nn]
  -- Step 3B: Upper bound on s2(C₀) via sx2_corner1_pointwise_rat summed over C₀!
  set mu : ℚ := 1 / (25 * (1 - 2 * a))
  set ex01 : ℚ := e01 - b * mu
  set ex02 : ℚ := e02 - c * mu
  have hex01_nn : 0 ≤ ex01 := by
    dsimp only [ex01, mu]
    have : b * (1 / (25 * (1 - 2 * a))) = b / (25 * (1 - 2 * a)) := by ring
    rw [this]; linarith only [hv01, hv01_nn]
  have hex02_nn : 0 ≤ ex02 := by
    dsimp only [ex02, mu]
    have : c * (1 / (25 * (1 - 2 * a))) = c / (25 * (1 - 2 * a)) := by ring
    rw [this]; linarith only [hv02, hv02_nn]
  have hex_sum : ex01 + ex02 ≤ 9 / 1000000 := by
    dsimp only [ex01, ex02, mu]
    have h1 : b * (1 / (25 * (1 - 2 * a))) = b / (25 * (1 - 2 * a)) := by ring
    have h2 : c * (1 / (25 * (1 - 2 * a))) = c / (25 * (1 - 2 * a)) := by ring
    rw [h1, h2]; exact hex_012
  let det : V → ℚ := fun v => (ex01 / b) * d1 v + (ex02 / c) * d2 v
  let EB : V → ℚ := fun v => (1 / n) * ∑ y ∈ C₁.filter (G.Adj v), (((C₀.filter (G.Adj y)).card : ℚ) / n - e01 / b)
  let EC : V → ℚ := fun v => (1 / n) * ∑ z ∈ C₂.filter (G.Adj v), (((C₀.filter (G.Adj z)).card : ℚ) / n - e02 / c)
  let err : V → ℚ := fun v => EB v + EC v
  have hsx2_pt : ∀ v ∈ C₀,
      sx2 v ≤ mu ^ 2 * dv v + 12 / 10000 + (2 / 3) * det v +
        (5000 / 9) * (err v) ^ 2 + 15 * (det v + err v) ^ 2 := by
    intro v hv
    obtain ⟨hdv_lt, hsx2_le_v, hS2_v⟩ :=
      neighborhood_bot_weighted_rat G hTF heven hα hH hn_pos hI0 h2a_N hv
    have hdet_v : 0 ≤ det v := add_nonneg
      (mul_nonneg (div_nonneg hex01_nn (le_of_lt hb_pos)) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hn0)))
      (mul_nonneg (div_nonneg hex02_nn (le_of_lt hc_pos)) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hn0)))
    have hdecomp_v : sx v - mu * dv v = det v + err v := by
      have hsx_v := sx_decomp_rat G hd01 hd02 hd12 huniv hI0 hv
      change sx v = (1 / n) * ∑ y ∈ C₁.filter (G.Adj v), ((C₀.filter (G.Adj y)).card : ℚ) / n +
        (1 / n) * ∑ z ∈ C₂.filter (G.Adj v), ((C₀.filter (G.Adj z)).card : ℚ) / n at hsx_v
      have hEB : EB v = (1 / n) * ∑ y ∈ C₁.filter (G.Adj v), ((C₀.filter (G.Adj y)).card : ℚ) / n -
          (e01 / b) * d1 v := by
        dsimp only [EB, d1]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      have hEC : EC v = (1 / n) * ∑ z ∈ C₂.filter (G.Adj v), ((C₀.filter (G.Adj z)).card : ℚ) / n -
          (e02 / c) * d2 v := by
        dsimp only [EC, d2]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      have hd1_c : (e01 / b - mu) = ex01 / b := by
        dsimp only [ex01]; rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hb_pos)]
      have hd2_c : (e02 / c - mu) = ex02 / c := by
        dsimp only [ex02]; rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hc_pos)]
      rw [hdv_split v hv]
      dsimp only [det, err]
      rw [hsx_v, hEB, hEC, ← hd1_c, ← hd2_c]; ring
    exact sx2_corner1_pointwise_rat ha_lo ha_hi
      (div_nonneg (Nat.cast_nonneg _) (le_of_lt hn0)) hdv_lt hsx2_le_v hdet_v hdecomp_v hS2_v
  have hsum_s2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsx2_pt)
    (div_nonneg zero_le_one (le_of_lt hn0))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    mul_add, mul_add, mul_add, mul_add] at hsum_s2
  -- Evaluate / bound each of the 5 summed terms!
  have hT1 : (1 / n) * ∑ v ∈ C₀, mu ^ 2 * dv v = mu ^ 2 * (e01 + e02) := by
    rw [← Finset.mul_sum, Finset.sum_congr rfl hdv_split, Finset.sum_add_distrib]
    calc (1 / n) * (mu ^ 2 * (∑ v ∈ C₀, d1 v + ∑ v ∈ C₀, d2 v))
        = mu ^ 2 * ((1 / n) * ∑ v ∈ C₀, d1 v + (1 / n) * ∑ v ∈ C₀, d2 v) := by ring
      _ = mu ^ 2 * (e01 + e02) := by rw [hsum_d1, hsum_d2]
  have hT2 : (1 / n) * ∑ _v ∈ C₀, (12 / 10000 : ℚ) = (12 / 10000) * a := by
    rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [a]; ring
  have hT3 : (1 / n) * ∑ v ∈ C₀, (2 / 3) * det v ≤ (2 / 3) * ((7004 / 100000) / (2 / 9)) * (9 / 1000000) := by
    have hdet_sum : (1 / n) * ∑ v ∈ C₀, det v = (ex01 / b) * e01 + (ex02 / c) * e02 := by
      dsimp only [det]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
      have h1 : (1 / n) * ((ex01 / b) * ∑ v ∈ C₀, d1 v) = (ex01 / b) * e01 := by rw [← hsum_d1]; ring
      have h2 : (1 / n) * ((ex02 / c) * ∑ v ∈ C₀, d2 v) = (ex02 / c) * e02 := by rw [← hsum_d2]; ring
      rw [h1, h2]
    have h1 : e01 / b ≤ (7004 / 100000 : ℚ) / (2 / 9) := by
      rw [div_le_div_iff₀ hb_pos (by norm_num)]; nlinarith only [he01_hi, hb_lo]
    have h2 : e02 / c ≤ (7004 / 100000 : ℚ) / (2 / 9) := by
      rw [div_le_div_iff₀ hc_pos (by norm_num)]; nlinarith only [he02_hi, hc_gt]
    have h3 : (ex01 / b) * e01 + (ex02 / c) * e02 = ex01 * (e01 / b) + ex02 * (e02 / c) := by ring
    have h4 : ex01 * (e01 / b) + ex02 * (e02 / c) ≤ ((7004 / 100000 : ℚ) / (2 / 9)) * (ex01 + ex02) := by
      nlinarith only [h1, h2, hex01_nn, hex02_nn]
    rw [← Finset.mul_sum]
    have h5 : (1 / n) * ((2 / 3) * ∑ v ∈ C₀, det v) = (2 / 3) * ((1 / n) * ∑ v ∈ C₀, det v) := by ring
    rw [h5, hdet_sum, h3]; nlinarith only [h4, hex_sum]
  -- Bound (1/n) ∑ (err v)^2 ≤ 2 * (e01*V01 + e02*V02) ≤ 3 / 10000000
  have herr_sq : (1 / n) * ∑ v ∈ C₀, (err v) ^ 2 ≤ 3 / 10000000 := by
    have hpt : ∀ v ∈ C₀, (err v) ^ 2 ≤ 2 * (EB v) ^ 2 + 2 * (EC v) ^ 2 := fun v _ => by
      dsimp only [err]; nlinarith only [sq_nonneg (EB v - EC v)]
    have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (div_nonneg zero_le_one (le_of_lt hn0))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add] at hs
    have hB_op := neighbor_centered_sq_le G hn_pos C₀ C₁ (e01 / b)
    have hC_op := neighbor_centered_sq_le G hn_pos C₀ C₂ (e02 / c)
    dsimp only at hB_op hC_op
    have h1 : (1 / n) * (2 * ∑ v ∈ C₀, (EB v) ^ 2) ≤ 2 * e01 * V01 := by
      have h' := mul_le_mul_of_nonneg_left hB_op (show (0 : ℚ) ≤ 2 by norm_num)
      change 2 * ((1 / n) * ∑ v ∈ C₀, (EB v) ^ 2) ≤ 2 * (e01 * V01) at h'
      linarith only [h',
        show (1 / n) * (2 * ∑ v ∈ C₀, (EB v) ^ 2) = 2 * ((1 / n) * ∑ v ∈ C₀, (EB v) ^ 2) by ring,
        show 2 * (e01 * V01) = 2 * e01 * V01 by ring]
    have h2 : (1 / n) * (2 * ∑ v ∈ C₀, (EC v) ^ 2) ≤ 2 * e02 * V02 := by
      have h' := mul_le_mul_of_nonneg_left hC_op (show (0 : ℚ) ≤ 2 by norm_num)
      change 2 * ((1 / n) * ∑ v ∈ C₀, (EC v) ^ 2) ≤ 2 * (e02 * V02) at h'
      linarith only [h',
        show (1 / n) * (2 * ∑ v ∈ C₀, (EC v) ^ 2) = 2 * ((1 / n) * ∑ v ∈ C₀, (EC v) ^ 2) by ring,
        show 2 * (e02 * V02) = 2 * e02 * V02 by ring]
    have hv01' : V01 ≤ (21 / 100) * ex01 := by
      dsimp only [ex01, mu] at *; linarith only [hv01, show b * (1 / (25 * (1 - 2 * a))) = b / (25 * (1 - 2 * a)) by ring]
    have hv02' : V02 ≤ (21 / 100) * ex02 := by
      dsimp only [ex02, mu] at *; linarith only [hv02, show c * (1 / (25 * (1 - 2 * a))) = c / (25 * (1 - 2 * a)) by ring]
    have h3 : 2 * e01 * V01 ≤ 2 * (7004 / 100000) * ((21 / 100) * ex01) := by
      have ha : 2 * e01 * V01 ≤ 2 * (7004 / 100000) * V01 := by nlinarith only [he01_hi, hv01_nn]
      linarith only [ha, hv01']
    have h4 : 2 * e02 * V02 ≤ 2 * (7004 / 100000) * ((21 / 100) * ex02) := by
      have ha : 2 * e02 * V02 ≤ 2 * (7004 / 100000) * V02 := by nlinarith only [he02_hi, hv02_nn]
      linarith only [ha, hv02']
    linarith only [hs, h1, h2, h3, h4, hex_sum]
  -- Bound (1/n) ∑ (det v + err v)^2 ≤ 2 * (1/n) ∑ (det v)^2 + 2 * (1/n) ∑ (err v)^2 ≤ 7 / 10000000
  have hdet_sq : (1 / n) * ∑ v ∈ C₀, (det v) ^ 2 ≤ 1 / 100000000 := by
    have hpt : ∀ v ∈ C₀, (det v) ^ 2 ≤ ((9 / 1000000) / (2 / 9) * (2 / 5)) ^ 2 := by
      intro v hv
      obtain ⟨hdv_lt, _, _⟩ := neighborhood_bot_weighted_rat G hTF heven hα hH hn_pos hI0 h2a_N hv
      have hd1_nn : 0 ≤ d1 v := div_nonneg (Nat.cast_nonneg _) (le_of_lt hn0)
      have hd2_nn : 0 ≤ d2 v := div_nonneg (Nat.cast_nonneg _) (le_of_lt hn0)
      have hdet_nn : 0 ≤ det v := add_nonneg
        (mul_nonneg (div_nonneg hex01_nn (le_of_lt hb_pos)) hd1_nn)
        (mul_nonneg (div_nonneg hex02_nn (le_of_lt hc_pos)) hd2_nn)
      have h1 : ex01 / b ≤ (9 / 1000000 : ℚ) / (2 / 9) := by
        rw [div_le_div_iff₀ hb_pos (by norm_num)]; nlinarith only [hex01_nn, hex02_nn, hex_sum, hb_lo]
      have h2 : ex02 / c ≤ (9 / 1000000 : ℚ) / (2 / 9) := by
        rw [div_le_div_iff₀ hc_pos (by norm_num)]; nlinarith only [hex01_nn, hex02_nn, hex_sum, hc_gt]
      have hdet_le : det v ≤ (9 / 1000000 : ℚ) / (2 / 9) * (2 / 5) := by
        have hdv_eq := hdv_split v hv
        change dv v < 2 / 5 at hdv_lt
        have hd12_lt : d1 v + d2 v < 2 / 5 := by linarith only [hdv_eq, hdv_lt]
        dsimp only [det]; nlinarith only [h1, h2, hd1_nn, hd2_nn, hd12_lt]
      nlinarith only [hdet_nn, hdet_le]
    have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (div_nonneg zero_le_one (le_of_lt hn0))
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have ha_eq : (1 / n) * ((C₀.card : ℚ) * ((9 / 1000000 : ℚ) / (2 / 9) * (2 / 5)) ^ 2) =
        a * ((9 / 1000000 : ℚ) / (2 / 9) * (2 / 5)) ^ 2 := by dsimp only [a]; ring
    rw [ha_eq] at hs
    linarith only [hs, ha_hi]
  have hT4 : (1 / n) * ∑ v ∈ C₀, (5000 / 9) * (err v) ^ 2 ≤ (5000 / 9) * (3 / 10000000) := by
    rw [← Finset.mul_sum]
    have : (1 / n) * ((5000 / 9) * ∑ v ∈ C₀, (err v) ^ 2) =
        (5000 / 9) * ((1 / n) * ∑ v ∈ C₀, (err v) ^ 2) := by ring
    rw [this]; linarith only [herr_sq]
  have hT5 : (1 / n) * ∑ v ∈ C₀, 15 * (det v + err v) ^ 2 ≤ 15 * (2 * (1 / 100000000) + 2 * (3 / 10000000)) := by
    have hpt : ∀ v ∈ C₀, (det v + err v) ^ 2 ≤ 2 * (det v) ^ 2 + 2 * (err v) ^ 2 := fun v _ => by
      nlinarith only [sq_nonneg (det v - err v)]
    have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (div_nonneg zero_le_one (le_of_lt hn0))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add] at hs
    rw [← Finset.mul_sum]
    have h1 : (1 / n) * (15 * ∑ v ∈ C₀, (det v + err v) ^ 2) =
        15 * ((1 / n) * ∑ v ∈ C₀, (det v + err v) ^ 2) := by ring
    have h2 : (1 / n) * (2 * ∑ v ∈ C₀, (det v) ^ 2) = 2 * ((1 / n) * ∑ v ∈ C₀, (det v) ^ 2) := by ring
    have h3 : (1 / n) * (2 * ∑ v ∈ C₀, (err v) ^ 2) = 2 * ((1 / n) * ∑ v ∈ C₀, (err v) ^ 2) := by ring
    rw [h1]; linarith only [hs, h2, h3, hdet_sq, herr_sq]
  have hmu_hi : mu ≤ 18006 / 100000 := by
    dsimp only [mu]; rw [div_le_iff₀ (by linarith only [h12a])]; linarith only [ha_hi]
  have hmu_nn : 0 ≤ mu := div_nonneg zero_le_one (by linarith only [h12a])
  have hT1_hi : mu ^ 2 * (e01 + e02) ≤ (18006 / 100000 : ℚ) ^ 2 * (7004 / 100000 + 4003 / 100000) := by
    have h1 : mu ^ 2 ≤ (18006 / 100000 : ℚ) ^ 2 := by nlinarith only [hmu_nn, hmu_hi]
    have h2 : 0 ≤ e01 + e02 := by linarith only [he01_lo, he02_lo]
    nlinarith only [h1, h2, he01_hi, he02_hi]
  -- Final contradiction: s2_lb (0.00428) > s2_ub (~0.00421)!
  dsimp only [s2_0] at hs2_lb
  linarith only [hsum_s2, hT1, hT2, hT3, hT4, hT5, hT1_hi, ha_hi, hs2_lb]

/-- Near-Petersen density jump: when `31 * n < 80 * |C₀|` and `5 * |C₀| < 2 * n`,
    the 3-colorable bipartite completion bounds force `7 * n^2 < 50 * e(G)`. -/
lemma near_petersen_density_jump {n a b c e01 e02 e12 : ℕ}
    (hsum : a + b + c = n) (hcb : c ≤ b) (hba : b ≤ a)
    (h31a : 31 * n < 80 * a) (h5a : 5 * a < 2 * n)
    (he01 : b * n ^ 2 < 25 * (n - 2 * a) * e01)
    (he02 : c * n ^ 2 < 25 * (n - 2 * a) * e02)
    (he12 : c * n ^ 2 < 25 * (n - 2 * b) * e12) :
    7 * n ^ 2 < 50 * (e01 + e02 + e12) := by
  have hn_pos : 0 < n := by omega
  have h2a_lt : 2 * a < n := by omega
  have h2b_lt : 2 * b < n := by omega
  -- First derive n^3 * (n - a) < 50 * a * (n - 2*a) * (e01 + e02 + e12) in ℚ!
  set nQ : ℚ := (n : ℚ)
  set aQ : ℚ := (a : ℚ) / nQ
  set bQ : ℚ := (b : ℚ) / nQ
  set cQ : ℚ := (c : ℚ) / nQ
  set e01Q : ℚ := (e01 : ℚ) / nQ ^ 2
  set e02Q : ℚ := (e02 : ℚ) / nQ ^ 2
  set e12Q : ℚ := (e12 : ℚ) / nQ ^ 2
  have hn0 : 0 < nQ := Nat.cast_pos.mpr hn_pos
  have hsumQ : aQ + bQ + cQ = 1 := by
    dsimp only [aQ, bQ, cQ]; rw [← add_div, ← add_div, div_eq_one_iff_eq (ne_of_gt hn0)]
    dsimp only [nQ]; exact_mod_cast hsum
  have hcbQ : cQ ≤ bQ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hcb) (le_of_lt hn0)
  have h31Q : (31 / 80 : ℚ) < aQ := by
    dsimp only [aQ]; rw [lt_div_iff₀ hn0]
    have : (31 * n : ℚ) < (80 * a : ℚ) := by exact_mod_cast h31a
    dsimp only [nQ]; linarith only [this]
  have h5aQ : aQ < 2 / 5 := by
    dsimp only [aQ]; rw [div_lt_iff₀ hn0]
    have : (5 * a : ℚ) < (2 * n : ℚ) := by exact_mod_cast h5a
    dsimp only [nQ]; linarith only [this]
  have h12a : 0 < 1 - 2 * aQ := by linarith only [h5aQ]
  have h12b : 0 < 1 - 2 * bQ := by
    have : bQ ≤ aQ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hba) (le_of_lt hn0)
    linarith only [this, h5aQ]
  have he01Q : bQ < 25 * (1 - 2 * aQ) * e01Q := bipartite_lb_rat hn_pos (le_of_lt h2a_lt) he01
  have he02Q : cQ < 25 * (1 - 2 * aQ) * e02Q := bipartite_lb_rat hn_pos (le_of_lt h2a_lt) he02
  have he12Q : cQ < 25 * (1 - 2 * bQ) * e12Q := bipartite_lb_rat hn_pos (le_of_lt h2b_lt) he12
  have h1 : (1 - aQ) / (25 * (1 - 2 * aQ)) < e01Q + e02Q := by
    rw [div_lt_iff₀ (by linarith only [h12a])]; linarith only [he01Q, he02Q, hsumQ]
  -- (1 - aQ) / (50 * aQ) ≤ cQ / (25 * (1 - 2 * bQ)) < e12Q
  have h2 : (1 - aQ) / (50 * aQ) < e12Q := by
    have hle : (1 - aQ) / (50 * aQ) ≤ cQ / (25 * (1 - 2 * bQ)) := by
      rw [div_le_div_iff₀ (by linarith only [h31Q]) (by linarith only [h12b])]
      have hdiff : cQ * (50 * aQ) - (1 - aQ) * (25 * (1 - 2 * bQ)) =
          25 * (1 - 2 * aQ) * (bQ - cQ) := by
        have : aQ = 1 - bQ - cQ := by linarith only [hsumQ]
        rw [this]; ring
      nlinarith only [hdiff, h12a, hcbQ]
    have hlt : cQ / (25 * (1 - 2 * bQ)) < e12Q := by
      rw [div_lt_iff₀ (by linarith only [h12b])]; linarith only [he12Q]
    linarith only [hle, hlt]
  -- Sum: (1 - aQ)/(25*(1-2*aQ)) + (1 - aQ)/(50*aQ) = (1 - aQ)/(50 * aQ * (1 - 2*aQ)) > 7/50!
  have h3 : (7 / 50 : ℚ) < (1 - aQ) / (25 * (1 - 2 * aQ)) + (1 - aQ) / (50 * aQ) := by
    have hden : 0 < 50 * aQ * (1 - 2 * aQ) := by nlinarith only [h31Q, h12a]
    have hsum_id : (1 - aQ) / (25 * (1 - 2 * aQ)) + (1 - aQ) / (50 * aQ) =
        (1 - aQ) / (50 * aQ * (1 - 2 * aQ)) := by
      have ha' : 50 * aQ ≠ 0 := by linarith only [h31Q]
      have hp' : 25 * (1 - 2 * aQ) ≠ 0 := by linarith only [h12a]
      rw [div_add_div _ _ hp' ha', div_eq_div_iff (mul_ne_zero hp' ha') (ne_of_gt hden)]; ring
    rw [hsum_id, lt_div_iff₀ hden]
    -- 7 * aQ * (1 - 2*aQ) < 1 - aQ <=> 14*aQ^2 - 8*aQ + 1 > 0
    -- On (31/80, 2/5): at aQ = 31/80, 14*(961/6400) - 248/80 + 1 = (13454 - 19840 + 6400)/6400 = +14/6400 > 0!
    -- Wait: 14*aQ^2 - 8*aQ + 1 = (1 - 8*aQ + 14*aQ^2), derivative 28*aQ - 8 > 0 for aQ > 2/7!
    have hquad : 0 < 14 * aQ ^ 2 - 8 * aQ + 1 := by
      nlinarith only [h31Q, sq_nonneg (aQ - 31 / 80)]
    linarith only [hquad]
  have he_gt : (7 / 50 : ℚ) < e01Q + e02Q + e12Q := by linarith only [h1, h2, h3]
  have hcast : (7 : ℚ) * nQ ^ 2 < 50 * ((e01 + e02 + e12 : ℕ) : ℚ) := by
    have : e01Q + e02Q + e12Q = ((e01 + e02 + e12 : ℕ) : ℚ) / nQ ^ 2 := by
      dsimp only [e01Q, e02Q, e12Q]; rw [Nat.cast_add, Nat.cast_add, ← add_div, ← add_div]
    rw [this, lt_div_iff₀ (sq_pos_of_pos hn0)] at he_gt
    linarith only [he_gt]
  dsimp only [nQ] at hcast
  exact_mod_cast hcast

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R2_H1_R1.H2
  intro V _ G
  dsimp only
  intro hTF h4 hC5 hC8 he_lo he_hi hα hpart hcov
  by_contra hno
  push Not at hno
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := fun V' hV' => hno V' hV'
  obtain ⟨C₀, C₁, C₂, hd01, hd02, hd12, huniv, hI0, hI1, hI2,
    hcb, hba, h8a, h5a, h7b, h90c, he01_lb, he02_lb, he12_lb, _, _,
    hQ0, hQ1, hQ2, hQ12, hQ02, hQ01, h4Q0, h4Q1, h4Q2, _⟩ := hpart
  have hI0' : ∀ x ∈ C₀, ∀ y ∈ C₀, ¬ G.Adj x y := fun x hx y hy hxy => hI0 hx hy (G.ne_of_adj hxy) hxy
  have hI1' : ∀ x ∈ C₁, ∀ y ∈ C₁, ¬ G.Adj x y := fun x hx y hy hxy => hI1 hx hy (G.ne_of_adj hxy) hxy
  have hI2' : ∀ x ∈ C₂, ∀ y ∈ C₂, ¬ G.Adj x y := fun x hx y hy hxy => hI2 hx hy (G.ne_of_adj hxy) hxy
  set n := Fintype.card V
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hne : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have he0 : G.edgeSet.ncard = 0 := by
      have : G.edgeSet = ∅ := Set.eq_empty_of_forall_notMem fun e _ => by
        rcases e with ⟨u, _⟩; exact hne.false u
      rw [this, Set.ncard_empty]
    omega
  have heven : 2 ∣ n := dvd_trans ⟨2, by norm_num⟩ h4
  have hsum_card : C₀.card + C₁.card + C₂.card = n := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩)
    rw [Finset.card_union_of_disjoint hd01, huniv, Finset.card_univ] at h1; omega
  have hdeg2 : 27 * (∑ v ∈ (Finset.univ : Finset V), (Finset.univ.filter (G.Adj v)).card ^ 2) +
      2 * n ^ 3 < 33 * n * G.edgeSet.ncard :=
    sum_deg_sq_lt G hTF h4 hn_pos hα hH
  obtain ⟨hc_10001, hb_34999⟩ := part_c_lower_bound_10001_45000 G hTF h4 hn_pos he_hi hα hH
    hd01 hd02 hd12 huniv hI0' hI1' hI2' hcb hba h5a h90c he01_lb he02_lb he12_lb h4Q0
  have h2a : 2 * C₀.card < n := by omega
  have h2b : 2 * C₁.card < n := by omega
  have h2c : 2 * C₂.card < n := by omega
  -- Build the strengthened 3-class package P C₀ C₁ C₂ ∧ P C₁ C₀ C₂ ∧ P C₂ C₀ C₁
  have hP_build : ∀ (A B C : Finset V),
      Disjoint A B → Disjoint A C → Disjoint B C →
      (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) →
      (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) →
      (∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y) →
      2 * A.card < n → n ≤ 2 * (A.card + B.card) → n ≤ 2 * (A.card + C.card) →
      A.card * n ^ 4 < 625 * (n - 2 * B.card) * (n - 2 * C.card) *
        ∑ x ∈ A, (B.filter (G.Adj x)).card * (C.filter (G.Adj x)).card →
      (∑ x ∈ B, (A.filter (G.Adj x)).card * (C.filter (G.Adj x)).card) +
        (∑ x ∈ C, (A.filter (G.Adj x)).card * (B.filter (G.Adj x)).card) ≤
        A.card * ∑ u ∈ B, (C.filter (G.Adj u)).card →
      4 * (∑ x ∈ A, (B.filter (G.Adj x)).card * (C.filter (G.Adj x)).card) ^ 2 ≤
        (B.card * C.card - ∑ u ∈ B, (C.filter (G.Adj u)).card) *
          ∑ v ∈ A, ∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card ^ 2 →
      let eBC := ∑ u ∈ B, (C.filter (G.Adj u)).card
      let r := n / 2 - A.card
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
        n ≤ 2 * (A.card + dv) → (r1 * dv ≤ sx → n ^ 2 * sx + 50 * r1 * sx2 < 50 * sx ^ 2) ∧
          (sx ≤ r1 * dv → n ^ 2 * (A.card * dv - sx) + 50 * r2 * sx2 < 50 * r2 * dv * sx)) ∧
      (∀ X, (X = B ∨ X = C) → let m := ∑ y ∈ X, (A.filter (G.Adj y)).card
        let D := ∑ y ∈ X, (A.filter (G.Adj y)).card ^ 2; let r2 := X.card - r
        X.card * n ^ 2 < 25 * (n - 2 * A.card) * m ∧
        (m ≤ r2 * A.card → n ^ 2 * (A.card * X.card - m) + 50 * r * D < 50 * r * A.card * m) ∧
        (r2 * A.card ≤ m → n ^ 2 * m + 50 * r2 * D < 50 * m ^ 2)) := by
    intro A B C hdAB hdAC _ hIA hIB hIC h2A hcovAB hcovAC hQA hQBC h4QA
    refine ⟨hQA, hQBC, h4QA, ?_, ?_⟩
    · intro v hv
      dsimp only
      intro hcov_v
      have h2dv : 2 * (Finset.univ.filter (G.Adj v)).card < n := by
        have hNv : G.IsIndepSet (G.neighborSet v) := fun a ha b hb _ hab => not_adj_of_cf3 hTF ha hab hb
        have h := hα (G.neighborSet v) hNv
        have hc : (G.neighborSet v).ncard = (Finset.univ.filter (G.Adj v)).card := by
          have : G.neighborSet v = ((Finset.univ.filter (G.Adj v) : Finset V) : Set V) := by ext w; simp
          rw [this, Set.ncard_coe_finset]
        omega
      exact (neighborhood_bot_weighted G hTF heven hH hIA h2A hv h2dv hcov_v).2
    · rintro X (rfl | rfl)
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
  by_cases hsplit : 80 * C₀.card ≤ 31 * n
  · have h9c : 9 * n ≤ 40 * C₂.card := by omega
    obtain ⟨S, hS1, hS2⟩ := h1 V G hTF h4 hC5 hC8 he_lo he_hi hdeg2 hα
      ⟨C₀, C₁, C₂, hd01, hd02, hd12, huniv, hI0, hI1, hI2, hcb, hba, h8a, hsplit, h9c, hP0, hP1, hP2⟩
      hcov
    exact absurd hS2 (not_le.mpr (hH S hS1))
  · have h31a : 31 * n < 80 * C₀.card := not_le.mp hsplit
    have he_7_50 : 7 * n ^ 2 < 50 * G.edgeSet.ncard := by
      rw [edgeSet_ncard_eq_sum_three G hd01 hd02 hd12 huniv hI0' hI1' hI2']
      exact near_petersen_density_jump hsum_card hcb hba h31a h5a he01_lb he02_lb he12_lb
    obtain ⟨S, hS1, hS2⟩ := h2 V G hTF h4 hC5 hC8 he_7_50 he_hi hdeg2 hα
      ⟨C₀, C₁, C₂, hd01, hd02, hd12, huniv, hI0, hI1, hI2, hcb, hba, h31a, h5a, hb_34999, hc_10001,
        hP0, hP1, hP2⟩
      hcov
    exact absurd hS2 (not_le.mpr (hH S hS1))

end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R2_H1_R1_H2_R1
