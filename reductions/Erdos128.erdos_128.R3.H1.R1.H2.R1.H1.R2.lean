import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-
# Reduction Erdos128.erdos_128.R3.H1.R1.H2.R1.H1.R2

Sharpens the 3-colorable half-covering core (Erdos128.erdos_128.R3.H1.R1.H2.R1.H1) via three
unconditional all-finite-n theorems proved directly in Lean 4:
1. Independence cap (`five_mul_indep_lt_two_mul_card`): every independent set I satisfies
   5 * |I| < 2 * n (adapting the elementary averaging proof from merged R2, Credit: @iskamag),
   giving also 5 * e(G) < n^2.
2. Three-colorable bipartite completion bounds & density jump (0.08 -> 0.12):
   ordering the three color classes as |C_2| <= |C_1| <= |C_0|, every class satisfies
   n / 5 < |C_i| < 2n / 5, all three bipartite edge counts satisfy exact completion lower bounds
     25 * (n - 2|C_0|) * e(C_0, C_1) > |C_1| * n^2,
     25 * (n - 2|C_0|) * e(C_0, C_2) > |C_2| * n^2,
     25 * (n - 2|C_1|) * e(C_1, C_2) > |C_2| * n^2,
   yielding the parametric bound 50 * |C_0| * (n - 2|C_0|) * e(G) > n^3 * (n - |C_0|) and
   the global 3-colorable edge-density lower bound 3 * n^2 < 25 * e(G) (e > 0.12 n^2).
3. Half-covering common-neighbor cap (`common_neighbor_cap`): for any x != y with
   2 * |N(x) U N(y)| >= n, their common neighborhood M = N(x) cap N(y) satisfies
   8 * n^2 < 25 * (n - 2|M|)^2 (|M| < (1/2 - sqrt(2)/5) n ~ 0.2172 n).

Splits the resulting strictly narrower band (3n^2/25 < e(G) < n^2/5) at the Petersen
density threshold 3n^2/20:
- H1: sub-Petersen 3-colorable band 3n^2/25 < e(G) <= 3n^2/20.
- H2: super-Petersen 3-colorable band 3n^2/20 < e(G) < n^2/5.
-/

-- Reduction Erdos128.erdos_128.R3.H1.R1.H2.R1.H1.R2 of step Erdos128.erdos_128.R3.H1.R1.H2.R1.H1
-- Credit: @smwphdb

namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R2

open Finset SimpleGraph
open scoped Classical

/-- Sub-Petersen 3-colorable core (3n^2/25 < e <= 3n^2/20) with ordered color-class
    bipartite lower bounds, 5*alpha < 2n, and half-covering common-neighbor cap. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    G.CliqueFree 3 →
    4 ∣ n →
    G.Colorable 3 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ n) →
    3 * n ^ 2 < 25 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * n ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * n <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ n →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (∃ C₀ C₁ C₂ : Finset V,
      Disjoint C₀ C₁ ∧ Disjoint C₀ C₂ ∧ Disjoint C₁ C₂ ∧
      C₀ ∪ C₁ ∪ C₂ = Finset.univ ∧
      G.IsIndepSet (C₀ : Set V) ∧ G.IsIndepSet (C₁ : Set V) ∧ G.IsIndepSet (C₂ : Set V) ∧
      C₂.card ≤ C₁.card ∧ C₁.card ≤ C₀.card ∧
      5 * C₀.card < 2 * n ∧ n < 5 * C₂.card ∧
      C₁.card * n ^ 2 < 25 * (n - 2 * C₀.card) * (∑ u ∈ C₀, (C₁.filter (G.Adj u)).card) ∧
      C₂.card * n ^ 2 < 25 * (n - 2 * C₀.card) * (∑ u ∈ C₀, (C₂.filter (G.Adj u)).card) ∧
      C₂.card * n ^ 2 < 25 * (n - 2 * C₁.card) * (∑ u ∈ C₁, (C₂.filter (G.Adj u)).card) ∧
      n ^ 3 * (n - C₀.card) < 50 * C₀.card * (n - 2 * C₀.card) * G.edgeSet.ncard) →
    (∃ x y : V, x ≠ y ∧
      n ≤ 2 * (G.neighborSet x ∪ G.neighborSet y).ncard ∧
      8 * n ^ 2 < 25 * (n - 2 * (G.neighborSet x ∩ G.neighborSet y).ncard) ^ 2) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ n ∧
      50 * (G.induce S).edgeSet.ncard ≤ n ^ 2

/-- Super-Petersen 3-colorable core (3n^2/20 < e < n^2/5) with ordered color-class
    bipartite lower bounds, 5*alpha < 2n, and half-covering common-neighbor cap. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    G.CliqueFree 3 →
    4 ∣ n →
    G.Colorable 3 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ n) →
    3 * n ^ 2 < 20 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < n ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * n <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ n →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (∃ C₀ C₁ C₂ : Finset V,
      Disjoint C₀ C₁ ∧ Disjoint C₀ C₂ ∧ Disjoint C₁ C₂ ∧
      C₀ ∪ C₁ ∪ C₂ = Finset.univ ∧
      G.IsIndepSet (C₀ : Set V) ∧ G.IsIndepSet (C₁ : Set V) ∧ G.IsIndepSet (C₂ : Set V) ∧
      C₂.card ≤ C₁.card ∧ C₁.card ≤ C₀.card ∧
      5 * C₀.card < 2 * n ∧ n < 5 * C₂.card ∧
      C₁.card * n ^ 2 < 25 * (n - 2 * C₀.card) * (∑ u ∈ C₀, (C₁.filter (G.Adj u)).card) ∧
      C₂.card * n ^ 2 < 25 * (n - 2 * C₀.card) * (∑ u ∈ C₀, (C₂.filter (G.Adj u)).card) ∧
      C₂.card * n ^ 2 < 25 * (n - 2 * C₁.card) * (∑ u ∈ C₁, (C₂.filter (G.Adj u)).card) ∧
      n ^ 3 * (n - C₀.card) < 50 * C₀.card * (n - 2 * C₀.card) * G.edgeSet.ncard) →
    (∃ x y : V, x ≠ y ∧
      n ≤ 2 * (G.neighborSet x ∪ G.neighborSet y).ncard ∧
      8 * n ^ 2 < 25 * (n - 2 * (G.neighborSet x ∩ G.neighborSet y).ncard) ^ 2) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ n ∧
      50 * (G.induce S).edgeSet.ncard ≤ n ^ 2

section Helpers

lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, (S.filter (G.Adj u)).card := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = (G.induce (S : Set V)).edgeFinset.card := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => (S.filter (G.Adj u)).card)]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

lemma sum_adj_union_indep {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I S : Finset V}
    (hdisj : Disjoint I S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    ∑ u ∈ I ∪ S, ((I ∪ S).filter (G.Adj u)).card =
      2 * (∑ w ∈ S, (I.filter (G.Adj w)).card) + ∑ u ∈ S, (S.filter (G.Adj u)).card := by
  rw [Finset.sum_union hdisj]
  have hfilter : ∀ u, ((I ∪ S).filter (G.Adj u)).card =
      (I.filter (G.Adj u)).card + (S.filter (G.Adj u)).card := by
    intro u
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  simp_rw [hfilter, Finset.sum_add_distrib]
  have hII : ∑ u ∈ I, (I.filter (G.Adj u)).card = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv
    exact hI u hu v hv
  have hswap : ∑ u ∈ I, (S.filter (G.Adj u)).card = ∑ w ∈ S, (I.filter (G.Adj w)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro u _
    simp [G.adj_comm]
  omega

lemma card_powersetCard_mem {V : Type} [DecidableEq V] (R : Finset V) {r : ℕ} (hr : 1 ≤ r)
    {w : V} (hw : w ∈ R) :
    ((R.powersetCard r).filter (fun S => w ∈ S)).card = (R.card - 1).choose (r - 1) := by
  have hbij : ((R.powersetCard r).filter (fun S => w ∈ S)).card =
      ((R.erase w).powersetCard (r - 1)).card := by
    apply Finset.card_bij (fun S _ => S.erase w)
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase w hS.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hS.2, hS.1.2]
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      refine ⟨insert w T, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        have hwT : w ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
        refine ⟨⟨Finset.insert_subset hw (hT.1.trans (Finset.erase_subset w R)), ?_⟩,
          Finset.mem_insert_self w T⟩
        rw [Finset.card_insert_of_notMem hwT, hT.2]
        omega
      · have hwT : w ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
        exact Finset.erase_insert hwT
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hw]

lemma card_powersetCard_mem_two {V : Type} [DecidableEq V] (R : Finset V) {r : ℕ} (hr : 2 ≤ r)
    {u v : V} (hu : u ∈ R) (hv : v ∈ R) (huv : u ≠ v) :
    ((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)).card =
      (R.card - 2).choose (r - 2) := by
  have hbij : ((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)).card =
      (((R.erase u).erase v).powersetCard (r - 2)).card := by
    apply Finset.card_bij (fun S _ => (S.erase u).erase v)
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase v (Finset.erase_subset_erase u hS.1.1), ?_⟩
      have hv' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS.2.2⟩
      rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hS.2.1, hS.1.2]
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_filter] at hS₁ hS₂
      have hv1 : v ∈ S₁.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₁.2.2⟩
      have hv2 : v ∈ S₂.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₂.2.2⟩
      have h1 : S₁.erase u = S₂.erase u := by
        rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
      rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, h1]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      have huT : u ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h)).2).1 rfl
      refine ⟨insert u (insert v T), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        have hsub : insert u (insert v T) ⊆ R := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hu
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hv
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 hx)).2).2
        have hcard : (insert u (insert v T)).card = r := by
          rw [Finset.card_insert_of_notMem (by simp [huv, huT]),
            Finset.card_insert_of_notMem hvT, hT.2]
          omega
        exact ⟨⟨hsub, hcard⟩, Finset.mem_insert_self u _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self v T)⟩
      · rw [Finset.erase_insert (by simp [huv, huT]), Finset.erase_insert hvT]
  rw [hbij, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
    Finset.card_erase_of_mem hu, Nat.sub_sub]

lemma exists_subset_avg_le {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {I R : Finset V} (hdisj : Disjoint I R)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    {r : ℕ} (hr2 : 2 ≤ r) (hrR : r ≤ R.card) :
    ∃ S ⊆ R, S.card = r ∧
      R.card * (R.card - 1) * (2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) ≤
        2 * r * (R.card - 1) * (∑ w ∈ R, (I.filter (G.Adj w)).card) +
        r * (r - 1) * (∑ u ∈ R, (R.filter (G.Adj u)).card) := by
  have hm2 : 2 ≤ R.card := le_trans hr2 hrR
  have hpos : 0 < (R.powersetCard r).card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos hrR
  have hsum_linear :
      ∑ S ∈ R.powersetCard r, ∑ w ∈ S, (I.filter (G.Adj w)).card =
        (R.card - 1).choose (r - 1) * ∑ w ∈ R, (I.filter (G.Adj w)).card := by
    have h1 : ∀ S ∈ R.powersetCard r,
        ∑ w ∈ S, (I.filter (G.Adj w)).card =
          ∑ w ∈ R, if w ∈ S then (I.filter (G.Adj w)).card else 0 := by
      intro S hS
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      card_powersetCard_mem R (by omega) hw]
  have hsum_quad :
      ∑ S ∈ R.powersetCard r, ∑ u ∈ S, (S.filter (G.Adj u)).card =
        (R.card - 2).choose (r - 2) * ∑ u ∈ R, (R.filter (G.Adj u)).card := by
    have h1 : ∀ S ∈ R.powersetCard r,
        ∑ u ∈ S, (S.filter (G.Adj u)).card =
          ∑ u ∈ R, ∑ v ∈ R, if G.Adj u v then (if u ∈ S ∧ v ∈ S then 1 else 0) else 0 := by
      intro S hS
      have hSR : S ⊆ R := (Finset.mem_powersetCard.mp hS).1
      have hinner : ∀ u ∈ S, (S.filter (G.Adj u)).card =
          ∑ v ∈ R, if G.Adj u v then (if u ∈ S ∧ v ∈ S then 1 else 0) else 0 := by
        intro u hu
        rw [Finset.card_filter]
        have : ∑ v ∈ S, (if G.Adj u v then 1 else 0) =
            ∑ v ∈ R, if v ∈ S then (if G.Adj u v then 1 else 0) else 0 := by
          symm
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSR]
        rw [this]
        apply Finset.sum_congr rfl
        intro v _
        by_cases h1 : G.Adj u v <;> by_cases h2 : v ∈ S <;> simp [hu, h1, h2]
      calc ∑ u ∈ S, (S.filter (G.Adj u)).card
          = ∑ u ∈ S, ∑ v ∈ R, if G.Adj u v then (if u ∈ S ∧ v ∈ S then 1 else 0) else 0 :=
            Finset.sum_congr rfl hinner
        _ = ∑ u ∈ R, if u ∈ S then
              (∑ v ∈ R, if G.Adj u v then (if u ∈ S ∧ v ∈ S then 1 else 0) else 0) else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSR]
        _ = ∑ u ∈ R, ∑ v ∈ R, if G.Adj u v then (if u ∈ S ∧ v ∈ S then 1 else 0) else 0 := by
            apply Finset.sum_congr rfl
            intro u _
            by_cases hu : u ∈ S
            · simp [hu]
            · simp [hu]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := R.powersetCard r) (t := R)]
    have hrhs : (R.card - 2).choose (r - 2) * ∑ u ∈ R, (R.filter (G.Adj u)).card =
        ∑ u ∈ R, ∑ v ∈ R, if G.Adj u v then (R.card - 2).choose (r - 2) else 0 := by
      simp_rw [Finset.card_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : G.Adj u v <;> simp [h]
    rw [hrhs]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      exact card_powersetCard_mem_two R hr2 hu hv (G.ne_of_adj hadj)
    · simp [hadj]
  have hsum_total :
      ∑ S ∈ R.powersetCard r, 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard =
        2 * (R.card - 1).choose (r - 1) * (∑ w ∈ R, (I.filter (G.Adj w)).card) +
        (R.card - 2).choose (r - 2) * (∑ u ∈ R, (R.filter (G.Adj u)).card) := by
    have hstep : ∀ S ∈ R.powersetCard r,
        2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard =
          2 * (∑ w ∈ S, (I.filter (G.Adj w)).card) + ∑ u ∈ S, (S.filter (G.Adj u)).card := by
      intro S hS
      rw [two_mul_induce_edgeSet_ncard,
        sum_adj_union_indep G (hdisj.mono_right (Finset.mem_powersetCard.mp hS).1) hI]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum_linear, hsum_quad]
    ring
  have hbinom1 : R.card * (R.card - 1).choose (r - 1) = r * R.card.choose r := by
    have h := Nat.add_one_mul_choose_eq (R.card - 1) (r - 1)
    have hm1 : R.card - 1 + 1 = R.card := by omega
    have hr1 : r - 1 + 1 = r := by omega
    rw [hm1, hr1] at h
    linarith
  have hbinom2 : R.card * (R.card - 1) * (R.card - 2).choose (r - 2) =
      r * (r - 1) * R.card.choose r := by
    have h1 := Nat.add_one_mul_choose_eq (R.card - 2) (r - 2)
    have hm2' : R.card - 2 + 1 = R.card - 1 := by omega
    have hr2' : r - 2 + 1 = r - 1 := by omega
    rw [hm2', hr2'] at h1
    calc R.card * (R.card - 1) * (R.card - 2).choose (r - 2)
        = R.card * ((R.card - 1) * (R.card - 2).choose (r - 2)) := by ring
      _ = R.card * ((r - 1) * (R.card - 1).choose (r - 1)) := by rw [h1, mul_comm _ (r - 1)]
      _ = (r - 1) * (R.card * (R.card - 1).choose (r - 1)) := by ring
      _ = (r - 1) * (r * R.card.choose r) := by rw [hbinom1]
      _ = r * (r - 1) * R.card.choose r := by ring
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image (R.powersetCard r)
    (fun S => 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard)
    (Finset.card_pos.mp hpos)
  refine ⟨S, (Finset.mem_powersetCard.mp hS_mem).1, (Finset.mem_powersetCard.mp hS_mem).2, ?_⟩
  have hmin_sum : (R.powersetCard r).card *
      (2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) ≤
      ∑ T ∈ R.powersetCard r, 2 * (G.induce ((I ∪ T : Finset V) : Set V)).edgeSet.ncard := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun T hT => hS_min T hT)
  rw [Finset.card_powersetCard, hsum_total] at hmin_sum
  have hmul : R.card * (R.card - 1) * (R.card.choose r *
      (2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard)) ≤
      R.card * (R.card - 1) *
        (2 * (R.card - 1).choose (r - 1) * (∑ w ∈ R, (I.filter (G.Adj w)).card) +
         (R.card - 2).choose (r - 2) * (∑ u ∈ R, (R.filter (G.Adj u)).card)) :=
    Nat.mul_le_mul_left _ hmin_sum
  have hrhs_eq :
      R.card * (R.card - 1) *
        (2 * (R.card - 1).choose (r - 1) * (∑ w ∈ R, (I.filter (G.Adj w)).card) +
         (R.card - 2).choose (r - 2) * (∑ u ∈ R, (R.filter (G.Adj u)).card)) =
      R.card.choose r *
        (2 * r * (R.card - 1) * (∑ w ∈ R, (I.filter (G.Adj w)).card) +
         r * (r - 1) * (∑ u ∈ R, (R.filter (G.Adj u)).card)) := by
    calc R.card * (R.card - 1) *
          (2 * (R.card - 1).choose (r - 1) * (∑ w ∈ R, (I.filter (G.Adj w)).card) +
           (R.card - 2).choose (r - 2) * (∑ u ∈ R, (R.filter (G.Adj u)).card))
        = 2 * (R.card - 1) * (R.card * (R.card - 1).choose (r - 1)) *
            (∑ w ∈ R, (I.filter (G.Adj w)).card) +
          (R.card * (R.card - 1) * (R.card - 2).choose (r - 2)) *
            (∑ u ∈ R, (R.filter (G.Adj u)).card) := by ring
      _ = 2 * (R.card - 1) * (r * R.card.choose r) * (∑ w ∈ R, (I.filter (G.Adj w)).card) +
          (r * (r - 1) * R.card.choose r) * (∑ u ∈ R, (R.filter (G.Adj u)).card) := by
          rw [hbinom1, hbinom2]
      _ = R.card.choose r *
          (2 * r * (R.card - 1) * (∑ w ∈ R, (I.filter (G.Adj w)).card) +
           r * (r - 1) * (∑ u ∈ R, (R.filter (G.Adj u)).card)) := by ring
  rw [hrhs_eq] at hmul
  have hlhs_eq : R.card * (R.card - 1) * (R.card.choose r *
      (2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard)) =
      R.card.choose r *
        (R.card * (R.card - 1) * (2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard)) := by
    ring
  rw [hlhs_eq] at hmul
  exact Nat.le_of_mul_le_mul_left hmul (Nat.choose_pos hrR)

/-- Exact averaging for bipartite completion of an independent set I inside a disjoint
    independent set J. -/
lemma exists_indep_completion_avg_le {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {I J : Finset V} (hdisj : Disjoint I J)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hJ : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y)
    {r : ℕ} (hr1 : 1 ≤ r) (hrJ : r ≤ J.card) :
    ∃ T ⊆ J, T.card = r ∧
      J.card * (G.induce ((I ∪ T : Finset V) : Set V)).edgeSet.ncard ≤
        r * (∑ u ∈ I, (J.filter (G.Adj u)).card) := by
  have hpos : 0 < (J.powersetCard r).card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos hrJ
  have hswap_IJ : ∑ w ∈ J, (I.filter (G.Adj w)).card = ∑ u ∈ I, (J.filter (G.Adj u)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro w _
    simp [G.adj_comm]
  have hcard_T : ∀ T ∈ J.powersetCard r,
      (G.induce ((I ∪ T : Finset V) : Set V)).edgeSet.ncard =
        ∑ w ∈ T, (I.filter (G.Adj w)).card := by
    intro T hT
    have hTJ : T ⊆ J := (Finset.mem_powersetCard.mp hT).1
    have h2 := two_mul_induce_edgeSet_ncard G (I ∪ T)
    rw [sum_adj_union_indep G (hdisj.mono_right hTJ) hI] at h2
    have hTT : ∑ u ∈ T, (T.filter (G.Adj u)).card = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      exact hJ u (hTJ hu) v (hTJ hv)
    omega
  have hsum_linear :
      ∑ T ∈ J.powersetCard r, (G.induce ((I ∪ T : Finset V) : Set V)).edgeSet.ncard =
        (J.card - 1).choose (r - 1) * ∑ u ∈ I, (J.filter (G.Adj u)).card := by
    rw [Finset.sum_congr rfl hcard_T, ← hswap_IJ]
    have h1 : ∀ T ∈ J.powersetCard r,
        ∑ w ∈ T, (I.filter (G.Adj w)).card =
          ∑ w ∈ J, if w ∈ T then (I.filter (G.Adj w)).card else 0 := by
      intro T hT
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hT).1]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      card_powersetCard_mem J hr1 hw]
  have hbinom1 : J.card * (J.card - 1).choose (r - 1) = r * J.card.choose r := by
    have h := Nat.add_one_mul_choose_eq (J.card - 1) (r - 1)
    have hm1 : J.card - 1 + 1 = J.card := by omega
    have hr1' : r - 1 + 1 = r := by omega
    rw [hm1, hr1'] at h
    linarith
  obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image (J.powersetCard r)
    (fun T => (G.induce ((I ∪ T : Finset V) : Set V)).edgeSet.ncard)
    (Finset.card_pos.mp hpos)
  refine ⟨T, (Finset.mem_powersetCard.mp hT_mem).1, (Finset.mem_powersetCard.mp hT_mem).2, ?_⟩
  have hmin_sum : (J.powersetCard r).card *
      (G.induce ((I ∪ T : Finset V) : Set V)).edgeSet.ncard ≤
      ∑ S ∈ J.powersetCard r, (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun S hS => hT_min S hS)
  rw [Finset.card_powersetCard, hsum_linear] at hmin_sum
  have hmul := Nat.mul_le_mul_left J.card hmin_sum
  have h1 : J.card * (J.card.choose r * (G.induce ((I ∪ T : Finset V) : Set V)).edgeSet.ncard) =
      J.card.choose r * (J.card * (G.induce ((I ∪ T : Finset V) : Set V)).edgeSet.ncard) := by ring
  have h2 : J.card * ((J.card - 1).choose (r - 1) * ∑ u ∈ I, (J.filter (G.Adj u)).card) =
      J.card.choose r * (r * ∑ u ∈ I, (J.filter (G.Adj u)).card) := by
    calc J.card * ((J.card - 1).choose (r - 1) * ∑ u ∈ I, (J.filter (G.Adj u)).card)
        = (J.card * (J.card - 1).choose (r - 1)) * ∑ u ∈ I, (J.filter (G.Adj u)).card := by ring
      _ = (r * J.card.choose r) * ∑ u ∈ I, (J.filter (G.Adj u)).card := by rw [hbinom1]
      _ = J.card.choose r * (r * ∑ u ∈ I, (J.filter (G.Adj u)).card) := by ring
  rw [h1, h2] at hmul
  exact Nat.le_of_mul_le_mul_left hmul (Nat.choose_pos hrJ)

/-- Bipartite completion lower bound: in any counterexample on even n = 2k, disjoint
    independent sets I, J with |I| < k and k - |I| <= |J| satisfy
    |J| * n^2 < 25 * (n - 2|I|) * e(I, J). -/
lemma bipartite_completion_gt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : 2 ∣ Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    {I J : Finset V} (hdisj : Disjoint I J)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hJ : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y)
    (hIlt : 2 * I.card < Fintype.card V)
    (hIJ : Fintype.card V ≤ 2 * (I.card + J.card)) :
    J.card * Fintype.card V ^ 2 <
      25 * (Fintype.card V - 2 * I.card) * (∑ u ∈ I, (J.filter (G.Adj u)).card) := by
  set n := Fintype.card V
  set k := n / 2
  have hn2k : n = 2 * k := by omega
  set r := k - I.card
  have hr1 : 1 ≤ r := by omega
  have hrJ : r ≤ J.card := by omega
  obtain ⟨T, hTJ, hTcard, hTle⟩ := exists_indep_completion_avg_le G hdisj hI hJ hr1 hrJ
  have hcard_IT : (I ∪ T).card = k := by
    rw [Finset.card_union_of_disjoint (hdisj.mono_right hTJ), hTcard]
    omega
  have hgt : n ^ 2 < 50 * (G.induce ((I ∪ T : Finset V) : Set V)).edgeSet.ncard := by
    apply hH ((I ∪ T : Finset V) : Set V)
    rw [Set.ncard_coe_finset, hcard_IT]
    omega
  have hJpos : 0 < J.card := by omega
  have h50r : 50 * r = 25 * (n - 2 * I.card) := by omega
  have hmul : J.card * n ^ 2 < 50 * (J.card * (G.induce ((I ∪ T : Finset V) : Set V)).edgeSet.ncard) := by
    have := Nat.mul_lt_mul_of_pos_left hgt hJpos
    linarith
  have hmul2 : 50 * (J.card * (G.induce ((I ∪ T : Finset V) : Set V)).edgeSet.ncard) ≤
      50 * (r * ∑ u ∈ I, (J.filter (G.Adj u)).card) := Nat.mul_le_mul_left 50 hTle
  have hmul3 : 50 * (r * ∑ u ∈ I, (J.filter (G.Adj u)).card) =
      25 * (n - 2 * I.card) * ∑ u ∈ I, (J.filter (G.Adj u)).card := by
    rw [← mul_assoc, h50r]
  omega

lemma not_adj_of_cliqueFree_three {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) : ¬ G.Adj a c := by
  intro hac
  exact hTF {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

lemma filter_adj_indep {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (S : Finset V) (w : V) :
    ∀ x ∈ S.filter (G.Adj w), ∀ y ∈ S.filter (G.Adj w), ¬ G.Adj x y := by
  intro x hx y hy hxy
  exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2

/-- Theorem 1 (Razborov 2021, elementary finite-n proof adapted from merged R2):
    In a triangle-free counterexample, every independent set I satisfies 5 * |I| < 2 * n. -/
lemma five_mul_indep_lt_two_mul_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (I₀ : Set V) (hI₀ : G.IsIndepSet I₀) :
    5 * I₀.ncard < 2 * Fintype.card V := by
  classical
  by_contra hge
  push Not at hge
  set n := Fintype.card V
  set k := n / 2
  have hk_cond : ∀ S : Finset V, S.card = k → 50 * (G.induce (S : Set V)).edgeSet.ncard > n ^ 2 := by
    intro S hS
    apply hH (S : Set V)
    rw [Set.ncard_coe_finset, hS]
    omega
  let indepSets : Finset (Finset V) :=
    Finset.univ.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hI₀_mem : I₀.toFinset ∈ indepSets := by
    simp only [indepSets, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
    intro x hx y hy hadj
    exact hI₀ hx hy (G.ne_of_adj hadj) hadj
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image indepSets Finset.card ⟨I₀.toFinset, hI₀_mem⟩
  have hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := (Finset.mem_filter.mp hI_mem).2
  have hI_le : ∀ J : Finset V, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → J.card ≤ I.card := by
    intro J hJ
    exact hI_max J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)
  set α := I.card
  have h5a : 2 * n ≤ 5 * α := by
    have hcard : I₀.ncard = I₀.toFinset.card := Set.ncard_eq_toFinset_card' I₀
    have hle : I₀.toFinset.card ≤ α := hI_max I₀.toFinset hI₀_mem
    omega
  have hα_lt_k : α < k := by
    by_contra hka
    push Not at hka
    obtain ⟨S, hSI, hScard⟩ := Finset.exists_subset_card_eq hka
    have hpos := hk_cond S hScard
    have hzero : 2 * (G.induce (S : Set V)).edgeSet.ncard = 0 := by
      rw [two_mul_induce_edgeSet_ncard]
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      exact hI u (hSI hu) v (hSI hv)
    omega
  set r := k - α
  have hr1 : 1 ≤ r := by omega
  have hα_pos : 0 < α := by omega
  have h_gt_ar : ∀ S : Finset V, S.card = k → α * r < 2 * (G.induce (S : Set V)).edgeSet.ncard := by
    intro S hS
    have h50 := hk_cond S hS
    have h50ar : 50 * (α * r) ≤ 2 * n ^ 2 := by
      have h2r : 2 * r + 2 * α ≤ n := by omega
      have h1 : (0 : ℤ) ≤ (5 * (α : ℤ) - 2 * n) * (10 * α - n) :=
        mul_nonneg (by omega) (by omega)
      zify
      nlinarith
    omega
  let R₁ : Finset V := (Finset.univ \ I).filter (fun v => α < 2 * (I.filter (G.Adj v)).card)
  let R₀ : Finset V := (Finset.univ \ I).filter (fun v => 2 * (I.filter (G.Adj v)).card ≤ α)
  have hR₁_indep : ∀ u ∈ R₁, ∀ v ∈ R₁, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have hdisj : Disjoint (I.filter (G.Adj u)) (I.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]
      intro x hxu hxv
      exact not_adj_of_cliqueFree_three hTF huv (Finset.mem_filter.mp hxv).2 (Finset.mem_filter.mp hxu).2
    have hunion : (I.filter (G.Adj u)).card + (I.filter (G.Adj v)).card ≤ I.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    omega
  set m₁ := R₁.card
  set m₀ := R₀.card
  have hm₁_le : m₁ ≤ α := hI_le R₁ hR₁_indep
  have hdisj_IR₀ : Disjoint I R₀ := by
    rw [Finset.disjoint_left]
    intro x hx hx0
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx0).1).2 hx
  have hdisj_IR₁ : Disjoint I R₁ := by
    rw [Finset.disjoint_left]
    intro x hx hx1
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 hx
  have hdisj_R₁R₀ : Disjoint R₁ R₀ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx0
    have h1 := (Finset.mem_filter.mp hx1).2
    have h0 := (Finset.mem_filter.mp hx0).2
    omega
  have hpart : α + m₁ + m₀ = n := by
    have hR : m₁ + m₀ = (Finset.univ \ I).card := by
      rw [← Finset.card_union_of_disjoint hdisj_R₁R₀]
      congr 1
      ext x
      simp only [R₁, R₀, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases h : α < 2 * (I.filter (G.Adj x)).card
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hsdiff : (Finset.univ \ I).card + α = n := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I), Finset.card_univ]
    omega
  have hm₀_ge_2r : 2 * r ≤ m₀ := by omega
  let indepR₀ : Finset (Finset V) :=
    R₀.powerset.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hEmpty_R₀ : (∅ : Finset V) ∈ indepR₀ := by simp [indepR₀]
  obtain ⟨J, hJ_mem, hJ_max⟩ := Finset.exists_max_image indepR₀ Finset.card ⟨∅, hEmpty_R₀⟩
  have hJ_sub : J ⊆ R₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ_mem).1
  have hJ_indep : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := (Finset.mem_filter.mp hJ_mem).2
  set β := J.card
  by_cases hβ : r ≤ β
  · obtain ⟨S, hSJ, hScard⟩ := Finset.exists_subset_card_eq hβ
    have hSR₀ : S ⊆ R₀ := hSJ.trans hJ_sub
    have hS_indep : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := fun x hx y hy => hJ_indep x (hSJ hx) y (hSJ hy)
    have hcard_IS : (I ∪ S).card = k := by
      rw [Finset.card_union_of_disjoint (hdisj_IR₀.mono_right hSR₀), hScard]
      omega
    have hgt := h_gt_ar (I ∪ S) hcard_IS
    rw [two_mul_induce_edgeSet_ncard, sum_adj_union_indep G (hdisj_IR₀.mono_right hSR₀) hI] at hgt
    have hSS : ∑ u ∈ S, (S.filter (G.Adj u)).card = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      exact hS_indep u hu v hv
    have hIS : 2 * ∑ w ∈ S, (I.filter (G.Adj w)).card ≤ r * α := by
      calc 2 * ∑ w ∈ S, (I.filter (G.Adj w)).card
          = ∑ w ∈ S, 2 * (I.filter (G.Adj w)).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _w ∈ S, α := Finset.sum_le_sum (fun w hw => (Finset.mem_filter.mp (hSR₀ hw)).2)
        _ = r * α := by rw [Finset.sum_const, hScard, smul_eq_mul]
    nlinarith
  · push Not at hβ
    have hβ_pos : 1 ≤ β := by
      have hm₀_pos : 0 < R₀.card := by omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hm₀_pos
      have hw_mem : ({w} : Finset V) ∈ indepR₀ := by
        simp only [indepR₀, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
          Finset.mem_singleton]
        refine ⟨hw, ?_⟩
        rintro _ rfl _ rfl
        exact G.loopless.irrefl _
      have := hJ_max {w} hw_mem
      simpa using this
    have hr2 : 2 ≤ r := by omega
    have hm₀2 : 2 ≤ m₀ := by omega
    set e₁ := ∑ w ∈ R₀, (I.filter (G.Adj w)).card
    set e₂ := ∑ w ∈ R₀, (R₁.filter (G.Adj w)).card
    set d₀ := ∑ u ∈ R₀, (R₀.filter (G.Adj u)).card
    have hF1 : e₁ + e₂ + d₀ ≤ m₀ * α := by
      have hsum : e₁ + e₂ + d₀ =
          ∑ w ∈ R₀, ((I.filter (G.Adj w)).card + (R₁.filter (G.Adj w)).card + (R₀.filter (G.Adj w)).card) := by
        simp only [e₁, e₂, d₀, Finset.sum_add_distrib]
      rw [hsum]
      calc ∑ w ∈ R₀, ((I.filter (G.Adj w)).card + (R₁.filter (G.Adj w)).card + (R₀.filter (G.Adj w)).card)
          ≤ ∑ _w ∈ R₀, α := by
            apply Finset.sum_le_sum
            intro w _
            have hd1 : Disjoint (I.filter (G.Adj w)) (R₁.filter (G.Adj w)) :=
              hdisj_IR₁.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hd2 : Disjoint (I.filter (G.Adj w) ∪ R₁.filter (G.Adj w)) (R₀.filter (G.Adj w)) :=
              (Finset.disjoint_union_left.mpr ⟨hdisj_IR₀, hdisj_R₁R₀⟩).mono
                (Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _))
                (Finset.filter_subset _ _)
            rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
            have hsub : I.filter (G.Adj w) ∪ R₁.filter (G.Adj w) ∪ R₀.filter (G.Adj w) ⊆
                Finset.univ.filter (G.Adj w) := by
              intro x hx
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              rcases hx with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> exact h
            exact (Finset.card_le_card hsub).trans (hI_le _ (filter_adj_indep hTF Finset.univ w))
        _ = m₀ * α := by rw [Finset.sum_const, smul_eq_mul]
    have hF2 : e₁ ≤ α * (r - 1) := by
      have hswap : e₁ = ∑ x ∈ I, (R₀.filter (G.Adj x)).card := by
        simp only [e₁, Finset.card_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro w _
        simp [G.adj_comm]
      rw [hswap]
      calc ∑ x ∈ I, (R₀.filter (G.Adj x)).card
          ≤ ∑ _x ∈ I, β := by
            apply Finset.sum_le_sum
            intro x _
            exact hJ_max (R₀.filter (G.Adj x)) (Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), filter_adj_indep hTF R₀ x⟩)
        _ = α * β := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ α * (r - 1) := Nat.mul_le_mul_left α (by omega)
    set r₁ := k - m₁
    have hr_le_r₁ : r ≤ r₁ := by omega
    have hr_sum : r + r₁ ≤ m₀ := by omega
    have hr₁2 : 2 ≤ r₁ := by omega
    obtain ⟨S, hSR₀, hScard, hSle⟩ := exists_subset_avg_le G hdisj_IR₀ hI hr2 (by omega)
    have hcard_IS : (I ∪ S).card = k := by
      rw [Finset.card_union_of_disjoint (hdisj_IR₀.mono_right hSR₀), hScard]
      omega
    have hgt := h_gt_ar (I ∪ S) hcard_IS
    have hF3_raw : m₀ * (m₀ - 1) * (α * r) <
        2 * r * (m₀ - 1) * e₁ + r * (r - 1) * d₀ := by
      have hm_pos : 0 < m₀ * (m₀ - 1) := Nat.mul_pos (by omega) (by omega)
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hgt hm_pos) hSle
    have hF3 : α * m₀ * (m₀ - 1) < 2 * (m₀ - 1) * e₁ + (r - 1) * d₀ := by
      have hrpos : 0 < r := by omega
      nlinarith
    obtain ⟨S', hS'R₀, hS'card, hS'le⟩ := exists_subset_avg_le G hdisj_R₁R₀ hR₁_indep hr₁2 (by omega)
    have hcard_R₁S' : (R₁ ∪ S').card = k := by
      rw [Finset.card_union_of_disjoint (hdisj_R₁R₀.mono_right hS'R₀), hS'card]
      omega
    have hgt' := h_gt_ar (R₁ ∪ S') hcard_R₁S'
    have hF4 : α * r * m₀ * (m₀ - 1) <
        2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ := by
      have hm_pos : 0 < m₀ * (m₀ - 1) := Nat.mul_pos (by omega) (by omega)
      have h1 : m₀ * (m₀ - 1) * (α * r) < 2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hgt' hm_pos) hS'le
      have hcomm : α * r * m₀ * (m₀ - 1) = m₀ * (m₀ - 1) * (α * r) := by ring
      linarith only [h1, hcomm]
    have hA : (0 : ℤ) < (α : ℤ) := Nat.cast_pos.mpr hα_pos
    have hR : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
    have hRR1 : (r : ℤ) ≤ (r₁ : ℤ) := Nat.cast_le.mpr hr_le_r₁
    have hsumR : (r : ℤ) + (r₁ : ℤ) ≤ (m₀ : ℤ) := by exact_mod_cast hr_sum
    have hD0 : (0 : ℤ) ≤ (d₀ : ℤ) := Nat.cast_nonneg d₀
    have h1z : (e₁ : ℤ) + (e₂ : ℤ) + (d₀ : ℤ) ≤ (m₀ : ℤ) * (α : ℤ) := by exact_mod_cast hF1
    have h2z : (e₁ : ℤ) ≤ (α : ℤ) * ((r : ℤ) - 1) := by
      have : (e₁ : ℤ) ≤ ((α * (r - 1) : ℕ) : ℤ) := Nat.cast_le.mpr hF2
      rw [Nat.cast_mul, Nat.cast_sub (by omega)] at this
      simpa using this
    have h3z : (α : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
        2 * ((m₀ : ℤ) - 1) * (e₁ : ℤ) + ((r : ℤ) - 1) * (d₀ : ℤ) := by
      have : ((α * m₀ * (m₀ - 1) : ℕ) : ℤ) < ((2 * (m₀ - 1) * e₁ + (r - 1) * d₀ : ℕ) : ℤ) :=
        Nat.cast_lt.mpr hF3
      push_cast [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_sub (show 1 ≤ r by omega)] at this
      simpa using this
    have h4z : (α : ℤ) * (r : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
        2 * (r₁ : ℤ) * ((m₀ : ℤ) - 1) * (e₂ : ℤ) + (r₁ : ℤ) * ((r₁ : ℤ) - 1) * (d₀ : ℤ) := by
      have : ((α * r * m₀ * (m₀ - 1) : ℕ) : ℤ) <
          ((2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ : ℕ) : ℤ) :=
        Nat.cast_lt.mpr hF4
      push_cast [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_sub (show 1 ≤ r₁ by omega)] at this
      simpa using this
    set A : ℤ := (α : ℤ)
    set M : ℤ := (m₀ : ℤ)
    set R : ℤ := (r : ℤ)
    set R1 : ℤ := (r₁ : ℤ)
    set E1 : ℤ := (e₁ : ℤ)
    set E2 : ℤ := (e₂ : ℤ)
    set D0 : ℤ := (d₀ : ℤ)
    have hM1 : 0 < M - 1 := by linarith
    have hMpos : 0 < M := by linarith
    have hR1pos : 0 < R1 := by linarith
    have hR1m : 0 < R - 1 := by linarith
    have hw1 : 0 < R1 * (M + R - 1) := mul_pos hR1pos (by linarith)
    have hc1 := mul_lt_mul_of_pos_left h3z hw1
    have hc2 := mul_lt_mul_of_pos_left h4z hR1m
    have hadd : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) <
        R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
        (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) := add_lt_add hc1 hc2
    have hnn1 : 0 ≤ 2 * (M - 1) * R1 * (R - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hR1m.le
    have hnn2 : 0 ≤ 2 * (M - 1) * R1 * M :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hMpos.le
    have hnn3 : 0 ≤ (R - 1) * R1 * D0 :=
      mul_nonneg (mul_nonneg hR1m.le hR1pos.le) hD0
    have hterm1 : 2 * (M - 1) * R1 * (R - 1) * (E1 + E2 + D0) ≤
        2 * (M - 1) * R1 * (R - 1) * (M * A) := mul_le_mul_of_nonneg_left h1z hnn1
    have hterm2 : 2 * (M - 1) * R1 * M * E1 ≤ 2 * (M - 1) * R1 * M * (A * (R - 1)) :=
      mul_le_mul_of_nonneg_left h2z hnn2
    have hterm3 : (R - 1) * R1 * D0 * (R + R1 - M) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnn3 (by linarith)
    have hrhs : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
        (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) ≤
        4 * A * M * (M - 1) * R1 * (R - 1) := by
      have hid : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
          (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) =
          2 * (M - 1) * R1 * (R - 1) * (E1 + E2 + D0) +
          2 * (M - 1) * R1 * M * E1 +
          (R - 1) * R1 * D0 * (R + R1 - M) := by ring
      have hsum4 : 2 * (M - 1) * R1 * (R - 1) * (M * A) +
          2 * (M - 1) * R1 * M * (A * (R - 1)) = 4 * A * M * (M - 1) * R1 * (R - 1) := by ring
      linarith only [hid, hsum4, hterm1, hterm2, hterm3]
    have hcore : 0 < R1 * (M - 3 * R + 3) + R * (R - 1) := by
      have hdecomp : R1 * (M - 3 * R + 3) + R * (R - 1) =
          (R1 - R) ^ 2 + R1 * (M - R - R1) + 2 * R + 3 * (R1 - R) := by ring
      have hnonneg1 : 0 ≤ (R1 - R) ^ 2 := sq_nonneg _
      have hnonneg2 : 0 ≤ R1 * (M - R - R1) := mul_nonneg hR1pos.le (by linarith only [hsumR])
      linarith only [hdecomp, hnonneg1, hnonneg2, hR, hRR1]
    have hlhs : 4 * A * M * (M - 1) * R1 * (R - 1) <
        R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) := by
      have hdiff : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) -
          4 * A * M * (M - 1) * R1 * (R - 1) =
          A * M * (M - 1) * (R1 * (M - 3 * R + 3) + R * (R - 1)) := by ring
      have hpos : 0 < A * M * (M - 1) * (R1 * (M - 3 * R + 3) + R * (R - 1)) :=
        mul_pos (mul_pos (mul_pos hA hMpos) hM1) hcore
      linarith only [hdiff, hpos]
    linarith only [hadd, hrhs, hlhs]

/-- Edge count decomposition across three pairwise disjoint independent sets covering univ. -/
lemma edgeSet_ncard_three_indep {V : Type} [Fintype V] [DecidableEq V]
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
  have h2e : 2 * G.edgeSet.ncard = ∑ u ∈ (Finset.univ : Finset V), (Finset.univ.filter (G.Adj u)).card := by
    have heq : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [heq, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    apply Finset.sum_congr rfl
    intro u _
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have hfilter_part : ∀ u : V, (Finset.univ.filter (G.Adj u)).card =
      (C₀.filter (G.Adj u)).card + (C₁.filter (G.Adj u)).card + (C₂.filter (G.Adj u)).card := by
    intro u
    have hd_u : Disjoint (C₀.filter (G.Adj u) ∪ C₁.filter (G.Adj u)) (C₂.filter (G.Adj u)) :=
      Finset.disjoint_union_left.mpr
        ⟨hd02.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _),
         hd12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)⟩
    rw [← huniv, Finset.filter_union, Finset.filter_union,
      Finset.card_union_of_disjoint hd_u,
      Finset.card_union_of_disjoint (hd01.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hsum_part : ∑ u ∈ (Finset.univ : Finset V), (Finset.univ.filter (G.Adj u)).card =
      (∑ u ∈ C₀, ((C₀.filter (G.Adj u)).card + (C₁.filter (G.Adj u)).card + (C₂.filter (G.Adj u)).card)) +
      (∑ u ∈ C₁, ((C₀.filter (G.Adj u)).card + (C₁.filter (G.Adj u)).card + (C₂.filter (G.Adj u)).card)) +
      (∑ u ∈ C₂, ((C₀.filter (G.Adj u)).card + (C₁.filter (G.Adj u)).card + (C₂.filter (G.Adj u)).card)) := by
    simp_rw [hfilter_part]
    rw [← huniv, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      Finset.sum_union hd01]
  have hzero : ∀ (C : Finset V), (∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y) →
      ∑ u ∈ C, (C.filter (G.Adj u)).card = 0 := by
    intro C hC
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv
    exact hC u hu v hv
  have hswap : ∀ (A B : Finset V),
      ∑ u ∈ A, (B.filter (G.Adj u)).card = ∑ v ∈ B, (A.filter (G.Adj v)).card := by
    intro A B
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro u _
    simp [G.adj_comm]
  simp only [Finset.sum_add_distrib] at hsum_part
  rw [hzero C₀ hI0, hzero C₁ hI1, hzero C₂ hI2,
    hswap C₁ C₀, hswap C₂ C₀, hswap C₂ C₁] at hsum_part
  omega

/-- Theorem 3: For any two distinct vertices x, y with 2|N(x) U N(y)| >= n in a
    triangle-free counterexample on even n, their common neighborhood M = N(x) cap N(y)
    satisfies 8 * n^2 < 25 * (n - 2|M|)^2. -/
lemma common_neighbor_cap {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3)
    (heven : 2 ∣ Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (x y : V)
    (hcov : Fintype.card V ≤ 2 * (G.neighborSet x ∪ G.neighborSet y).ncard) :
    8 * Fintype.card V ^ 2 <
      25 * (Fintype.card V - 2 * (G.neighborSet x ∩ G.neighborSet y).ncard) ^ 2 := by
  set n := Fintype.card V
  let Nx : Finset V := Finset.univ.filter (G.Adj x)
  let Ny : Finset V := Finset.univ.filter (G.Adj y)
  let M : Finset V := Nx ∩ Ny
  let X : Finset V := Nx \ Ny
  let Y : Finset V := Ny \ Nx
  have hNx_indep : ∀ u ∈ Nx, ∀ v ∈ Nx, ¬ G.Adj u v := filter_adj_indep hTF Finset.univ x
  have hNy_indep : ∀ u ∈ Ny, ∀ v ∈ Ny, ¬ G.Adj u v := filter_adj_indep hTF Finset.univ y
  have hY_indep : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v := fun u hu v hv =>
    hNy_indep u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1
  have hdisj : Disjoint Nx Y := Finset.disjoint_sdiff
  have hNx_set : (Nx : Set V) = G.neighborSet x := by
    ext v; simp [Nx]
  have hNy_set : (Ny : Set V) = G.neighborSet y := by
    ext v; simp [Ny]
  have hM_ncard : (G.neighborSet x ∩ G.neighborSet y).ncard = M.card := by
    rw [← hNx_set, ← hNy_set, ← Finset.coe_inter, Set.ncard_coe_finset]
  have hU_ncard : (G.neighborSet x ∪ G.neighborSet y).ncard = (Nx ∪ Y).card := by
    have hUeq : Nx ∪ Y = Nx ∪ Ny := Finset.union_sdiff_self_eq_union
    rw [← hNx_set, ← hNy_set, ← Finset.coe_union, ← hUeq, Set.ncard_coe_finset]
  rw [hM_ncard]
  rw [hU_ncard, Finset.card_union_of_disjoint hdisj] at hcov
  have hNx_lt : 5 * Nx.card < 2 * n := by
    have h := five_mul_indep_lt_two_mul_card G hTF hH (Nx : Set V) (by
      intro u hu v hv _
      exact hNx_indep u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv))
    rwa [Set.ncard_coe_finset] at h
  have hNx_lt2 : 2 * Nx.card < n := by omega
  have hcomp := bipartite_completion_gt G heven hH hdisj hNx_indep hY_indep hNx_lt2 hcov
  -- Every vertex in M has zero neighbors in Y (since M U Y <= Ny is independent).
  have hNx_part : M ∪ X = Nx := by
    ext v
    simp only [M, X, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj_MX : Disjoint M X := by
    rw [Finset.disjoint_left]
    intro v hvM hvX
    exact (Finset.mem_sdiff.mp hvX).2 (Finset.mem_inter.mp hvM).2
  have hNx_card : M.card + X.card = Nx.card := by
    rw [← Finset.card_union_of_disjoint hdisj_MX, hNx_part]
  have hM_zero : ∑ u ∈ M, (Y.filter (G.Adj u)).card = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv
    exact hNy_indep u (Finset.mem_inter.mp hu).2 v (Finset.mem_sdiff.mp hv).1
  have hedge_le : ∑ u ∈ Nx, (Y.filter (G.Adj u)).card ≤ X.card * Y.card := by
    rw [← hNx_part, Finset.sum_union hdisj_MX, hM_zero, zero_add]
    calc ∑ u ∈ X, (Y.filter (G.Adj u)).card
        ≤ ∑ _u ∈ X, Y.card := Finset.sum_le_sum (fun u _ => Finset.card_le_card (Finset.filter_subset _ _))
      _ = X.card * Y.card := by rw [Finset.sum_const, smul_eq_mul]
  have hY_pos : 0 < Y.card := by omega
  have hbound : Y.card * n ^ 2 < 25 * (n - 2 * Nx.card) * (X.card * Y.card) :=
    lt_of_lt_of_le hcomp (Nat.mul_le_mul_left _ hedge_le)
  have hcancel : n ^ 2 < 25 * (n - 2 * Nx.card) * X.card := by
    have h1 : Y.card * n ^ 2 < Y.card * (25 * (n - 2 * Nx.card) * X.card) := by
      linarith [hbound]
    exact Nat.lt_of_mul_lt_mul_left h1
  have hM2 : 2 * M.card ≤ n := by omega
  zify [hM2, show 2 * Nx.card ≤ n by omega] at hcancel ⊢
  have hNx_z : (Nx.card : ℤ) = M.card + X.card := by exact_mod_cast hNx_card.symm
  nlinarith [sq_nonneg ((n : ℤ) - 2 * M.card - 4 * X.card)]

lemma three_color_algebra {n a b c e01 e02 e12 : ℕ}
    (hsum : a + b + c = n) (h21 : c ≤ b) (h10 : b ≤ a) (h5a : 5 * a < 2 * n)
    (hb01 : b * n ^ 2 < 25 * (n - 2 * a) * e01)
    (hb02 : c * n ^ 2 < 25 * (n - 2 * a) * e02)
    (hb12 : c * n ^ 2 < 25 * (n - 2 * b) * e12) :
    n ^ 3 * (n - a) < 50 * a * (n - 2 * a) * (e01 + e02 + e12) ∧
    3 * n ^ 2 < 25 * (e01 + e02 + e12) := by
  have ha_le : a ≤ n := by omega
  have h2a_lt : 2 * a < n := by omega
  have h2b_lt : 2 * b < n := by omega
  have ha_pos : 0 < a := by omega
  have hstep1 : (n - a) * n ^ 2 < 25 * (n - 2 * a) * (e01 + e02) := by
    have h1 : b * n ^ 2 + c * n ^ 2 <
        25 * (n - 2 * a) * e01 + 25 * (n - 2 * a) * e02 := Nat.add_lt_add hb01 hb02
    have h2 : b + c = n - a := by omega
    nlinarith
  have hident : (n - a) * (n - 2 * b) ≤ 2 * a * c := by
    zify [ha_le, show 2 * b ≤ n by omega]
    nlinarith [show (a : ℤ) + b + c = n by exact_mod_cast hsum]
  have hstep2 : (n - a) * n ^ 2 < 50 * a * e12 := by
    have hm1 : 2 * a * (c * n ^ 2) < 2 * a * (25 * (n - 2 * b) * e12) :=
      Nat.mul_lt_mul_of_pos_left hb12 (by omega)
    have hm2 : (n - a) * (n - 2 * b) * n ^ 2 ≤ 2 * a * c * n ^ 2 :=
      Nat.mul_le_mul_right (n ^ 2) hident
    have hmul' : (n - 2 * b) * ((n - a) * n ^ 2) < (n - 2 * b) * (50 * a * e12) := by
      linarith
    exact Nat.lt_of_mul_lt_mul_left hmul'
  have hparam : n ^ 3 * (n - a) < 50 * a * (n - 2 * a) * (e01 + e02 + e12) := by
    have h1 := Nat.mul_lt_mul_of_pos_left hstep1 (show 0 < 2 * a by omega)
    have h2 := Nat.mul_lt_mul_of_pos_left hstep2 (show 0 < n - 2 * a by omega)
    zify [ha_le, show 2 * a ≤ n by omega] at h1 h2 ⊢
    nlinarith
  have h3_25 : 3 * n ^ 2 < 25 * (e01 + e02 + e12) := by
    have hfac : 6 * a * (n - 2 * a) ≤ n * (n - a) := by
      zify [ha_le, show 2 * a ≤ n by omega]
      have h3a : (n : ℤ) ≤ 3 * a := by omega
      have h4a : (n : ℤ) ≤ 4 * a := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr h3a) (sub_nonneg.mpr h4a)]
    have hfac2 : 6 * a * (n - 2 * a) * n ^ 2 ≤ n ^ 3 * (n - a) := by
      have := Nat.mul_le_mul_right (n ^ 2) hfac
      linarith
    have hlt : 2 * a * (n - 2 * a) * (3 * n ^ 2) <
        2 * a * (n - 2 * a) * (25 * (e01 + e02 + e12)) := by
      linarith [hfac2, hparam]
    exact Nat.lt_of_mul_lt_mul_left hlt
  exact ⟨hparam, h3_25⟩

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 V _ G hcf h4 hcol hC5 hAnd3 hdeg hedge hindep hexp hmatch hdel hpair
  classical
  by_contra hno
  push Not at hno
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := by
    intro V' hV'
    exact hno V' hV'
  set n := Fintype.card V
  have heven : 2 ∣ n := dvd_trans (by decide : 2 ∣ 4) h4
  -- 1. Independence cap 5 * |I| < 2 * n
  have h5indep : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n :=
    fun I hI => five_mul_indep_lt_two_mul_card G hcf hH I hI
  -- 2. Upper bound 5 * e(G) < n^2 from 5 * deg(v) < 2 * n
  have h5edges : 5 * G.edgeSet.ncard < n ^ 2 := by
    have hn_pos : 0 < n := by
      obtain ⟨v, _⟩ := hdeg
      exact Fintype.card_pos_iff.mpr ⟨v⟩
    have hdeg_lt : ∀ v : V, 5 * G.degree v < 2 * n := by
      intro v
      have hv := h5indep (G.neighborSet v) (by
        intro a ha b hb _ hab
        exact not_adj_of_cliqueFree_three hcf ha hab hb)
      have hcard : (G.neighborSet v).ncard = G.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
        congr 1
        ext w
        simp
      omega
    have hsum_lt : ∑ v : V, 5 * G.degree v < ∑ _v : V, 2 * n :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn_pos))
        (fun v _ => hdeg_lt v)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum_lt
    have heq : G.edgeFinset.card = G.edgeSet.ncard := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [heq] at hsum_lt
    nlinarith
  -- 3. Extract and order the 3 color classes A0, A1, A2 into C0 >= C1 >= C2
  obtain ⟨col⟩ := hcol
  let A0 : Finset V := Finset.univ.filter (fun v => col v = 0)
  let A1 : Finset V := Finset.univ.filter (fun v => col v = 1)
  let A2 : Finset V := Finset.univ.filter (fun v => col v = 2)
  have hA_indep : ∀ (k : Fin 3), G.IsIndepSet ((Finset.univ.filter (fun v => col v = k) : Finset V) : Set V) := by
    intro k u hu v hv _ huv
    have hu' : col u = k := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    have hv' : col v = k := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    exact col.valid huv (hu'.trans hv'.symm)
  have hA_disj : ∀ (i j : Fin 3), i ≠ j →
      Disjoint (Finset.univ.filter (fun v => col v = i)) (Finset.univ.filter (fun v => col v = j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    exact hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
  have hA_univ : A0 ∪ A1 ∪ A2 = Finset.univ := by
    ext v
    simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    generalize hc : col v = c
    fin_cases c <;> simp
  have hex_ordered : ∃ C₀ C₁ C₂ : Finset V,
      Disjoint C₀ C₁ ∧ Disjoint C₀ C₂ ∧ Disjoint C₁ C₂ ∧
      C₀ ∪ C₁ ∪ C₂ = Finset.univ ∧
      G.IsIndepSet (C₀ : Set V) ∧ G.IsIndepSet (C₁ : Set V) ∧ G.IsIndepSet (C₂ : Set V) ∧
      C₂.card ≤ C₁.card ∧ C₁.card ≤ C₀.card := by
    have hd01 := hA_disj 0 1 (by decide)
    have hd02 := hA_disj 0 2 (by decide)
    have hd12 := hA_disj 1 2 (by decide)
    have hi0 := hA_indep 0
    have hi1 := hA_indep 1
    have hi2 := hA_indep 2
    by_cases h01 : A1.card ≤ A0.card
    · by_cases h12 : A2.card ≤ A1.card
      · exact ⟨A0, A1, A2, hd01, hd02, hd12, hA_univ, hi0, hi1, hi2, h12, h01⟩
      · by_cases h02 : A2.card ≤ A0.card
        · refine ⟨A0, A2, A1, hd02, hd01, hd12.symm, ?_, hi0, hi2, hi1, by omega, h02⟩
          rw [← hA_univ]; ext x; simp only [Finset.mem_union]; tauto
        · refine ⟨A2, A0, A1, hd02.symm, hd12.symm, hd01, ?_, hi2, hi0, hi1, h01, by omega⟩
          rw [← hA_univ]; ext x; simp only [Finset.mem_union]; tauto
    · by_cases h02 : A2.card ≤ A0.card
      · refine ⟨A1, A0, A2, hd01.symm, hd12, hd02, ?_, hi1, hi0, hi2, h02, by omega⟩
        rw [← hA_univ]; ext x; simp only [Finset.mem_union]; tauto
      · by_cases h12 : A2.card ≤ A1.card
        · refine ⟨A1, A2, A0, hd12, hd01.symm, hd02.symm, ?_, hi1, hi2, hi0, by omega, h12⟩
          rw [← hA_univ]; ext x; simp only [Finset.mem_union]; tauto
        · refine ⟨A2, A1, A0, hd12.symm, hd02.symm, hd01.symm, ?_, hi2, hi1, hi0, by omega, by omega⟩
          rw [← hA_univ]; ext x; simp only [Finset.mem_union]; tauto
  obtain ⟨C₀, C₁, C₂, hd01, hd02, hd12, huniv, hi0, hi1, hi2, h21, h10⟩ := hex_ordered
  have hsum_cards : C₀.card + C₁.card + C₂.card = n := by
    rw [← Finset.card_union_of_disjoint hd01,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      huniv, Finset.card_univ]
  have h5C0 : 5 * C₀.card < 2 * n := by
    have h := h5indep (C₀ : Set V) hi0
    rwa [Set.ncard_coe_finset] at h
  have h5C2 : n < 5 * C₂.card := by omega
  have hI0' : ∀ x ∈ C₀, ∀ y ∈ C₀, ¬ G.Adj x y := fun x hx y hy hxy =>
    hi0 (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) (G.ne_of_adj hxy) hxy
  have hI1' : ∀ x ∈ C₁, ∀ y ∈ C₁, ¬ G.Adj x y := fun x hx y hy hxy =>
    hi1 (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) (G.ne_of_adj hxy) hxy
  have hI2' : ∀ x ∈ C₂, ∀ y ∈ C₂, ¬ G.Adj x y := fun x hx y hy hxy =>
    hi2 (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) (G.ne_of_adj hxy) hxy
  have hb01 := bipartite_completion_gt G heven hH hd01 hI0' hI1' (by omega) (by omega)
  have hb02 := bipartite_completion_gt G heven hH hd02 hI0' hI2' (by omega) (by omega)
  have hb12 := bipartite_completion_gt G heven hH hd12 hI1' hI2' (by omega) (by omega)
  set e01 := ∑ u ∈ C₀, (C₁.filter (G.Adj u)).card
  set e02 := ∑ u ∈ C₀, (C₂.filter (G.Adj u)).card
  set e12 := ∑ u ∈ C₁, (C₂.filter (G.Adj u)).card
  have he_decomp : G.edgeSet.ncard = e01 + e02 + e12 :=
    edgeSet_ncard_three_indep G hd01 hd02 hd12 huniv hI0' hI1' hI2'
  -- Algebraic derivation of parametric bound & 3 * n^2 < 25 * e(G)
  obtain ⟨hparam', h3_25'⟩ := three_color_algebra hsum_cards h21 h10 h5C0 hb01 hb02 hb12
  have hparam : n ^ 3 * (n - C₀.card) < 50 * C₀.card * (n - 2 * C₀.card) * G.edgeSet.ncard := by
    rwa [he_decomp]
  have h3_25 : 3 * n ^ 2 < 25 * G.edgeSet.ncard := by
    rwa [he_decomp]
  -- 4. Half-covering pair with common-neighbor cap
  obtain ⟨x, y, hxy, hcov⟩ := hpair
  have hcap := common_neighbor_cap G hcf heven hH x y hcov
  have hC_pack : ∃ C₀ C₁ C₂ : Finset V,
      Disjoint C₀ C₁ ∧ Disjoint C₀ C₂ ∧ Disjoint C₁ C₂ ∧
      C₀ ∪ C₁ ∪ C₂ = Finset.univ ∧
      G.IsIndepSet (C₀ : Set V) ∧ G.IsIndepSet (C₁ : Set V) ∧ G.IsIndepSet (C₂ : Set V) ∧
      C₂.card ≤ C₁.card ∧ C₁.card ≤ C₀.card ∧
      5 * C₀.card < 2 * n ∧ n < 5 * C₂.card ∧
      C₁.card * n ^ 2 < 25 * (n - 2 * C₀.card) * (∑ u ∈ C₀, (C₁.filter (G.Adj u)).card) ∧
      C₂.card * n ^ 2 < 25 * (n - 2 * C₀.card) * (∑ u ∈ C₀, (C₂.filter (G.Adj u)).card) ∧
      C₂.card * n ^ 2 < 25 * (n - 2 * C₁.card) * (∑ u ∈ C₁, (C₂.filter (G.Adj u)).card) ∧
      n ^ 3 * (n - C₀.card) < 50 * C₀.card * (n - 2 * C₀.card) * G.edgeSet.ncard :=
    ⟨C₀, C₁, C₂, hd01, hd02, hd12, huniv, hi0, hi1, hi2, h21, h10, h5C0, h5C2,
      hb01, hb02, hb12, hparam⟩
  have hxy_pack : ∃ x y : V, x ≠ y ∧
      n ≤ 2 * (G.neighborSet x ∪ G.neighborSet y).ncard ∧
      8 * n ^ 2 < 25 * (n - 2 * (G.neighborSet x ∩ G.neighborSet y).ncard) ^ 2 :=
    ⟨x, y, hxy, hcov, hcap⟩
  -- 5. Dispatch at the Petersen density threshold 3 * n^2 / 20
  by_cases hpet : 20 * G.edgeSet.ncard ≤ 3 * n ^ 2
  · obtain ⟨S, hS1, hS2⟩ :=
      h1 V G hcf h4 ⟨col⟩ hC5 hAnd3 hdeg h3_25 hpet h5indep hexp hmatch hdel hC_pack hxy_pack
    exact not_lt_of_ge hS2 (hH S hS1)
  · push Not at hpet
    obtain ⟨S, hS1, hS2⟩ :=
      h2 V G hcf h4 ⟨col⟩ hC5 hAnd3 hdeg hpet h5edges h5indep hexp hmatch hdel hC_pack hxy_pack
    exact not_lt_of_ge hS2 (hH S hS1)

end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R2
