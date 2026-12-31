import OMAReductions.R_Erdos128_erdos_128_R4
import Mathlib

/-!
# Reduction Erdos128.erdos_128.R4.H2.R7 of step Erdos128.erdos_128.R4.H2

Unconditionally proves that in any triangle-free graph violating the Erdős 128
sparse-half property, **every maximum-degree vertex lies on a `C₅`**
(and in particular, every `{C₃, C₅}`-free graph satisfies Erdős Problem 128,
using zero extra assumptions such as `Even n`, `diam2`, or `5α < 2n`).

Splits `OMA.R_Erdos128_erdos_128_R4.H2` cleanly into two leaves, both carrying
this strengthened max-degree `C₅` invariant:
- `H1`: Some minimum-degree vertex `v` has a `C₅` inside `G - N(v)` (`oddGirth(G - N(v)) = 5`);
- `H2`: Every minimum-degree vertex `v` has `G - N(v)` `{C₃, C₅}`-free (`oddGirth(G - N(v)) ≥ 7`),
  while every maximum-degree vertex of `G` still lies on a `C₅`.
-/

namespace OMA.R_Erdos128_erdos_128_R4_H2_R7

open Finset SimpleGraph
open scoped Classical

private lemma no_triangle_of_cliqueFree3 {V : Type*} (G : SimpleGraph V)
    (h_tf : G.CliqueFree 3) {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) : False := by
  classical
  have h1 : x ≠ y := G.ne_of_adj hxy
  have h2 : y ≠ z := G.ne_of_adj hyz
  have h3 : x ≠ z := G.ne_of_adj hxz
  have hcard : ({x, y, z} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using h2
    · simp [h1, h3]
  have hcl : G.IsNClique 3 ({x, y, z} : Finset V) := by
    refine ⟨?_, hcard⟩
    intro u hu v hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact hxy
    · exact hxz
    · exact hxy.symm
    · exact absurd rfl huv
    · exact hyz
    · exact hxz.symm
    · exact hyz.symm
    · exact absurd rfl huv
  exact h_tf ({x, y, z} : Finset V) hcl

private noncomputable def adjPairs {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U W : Finset V) : ℕ :=
  ∑ x ∈ U, (W.filter (G.Adj x)).card

private lemma adjPairs_eq_sum {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U W : Finset V) :
    adjPairs G U W = ∑ x ∈ U, ∑ y ∈ W, if G.Adj x y then 1 else 0 := by
  unfold adjPairs
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_filter]

private lemma adjPairs_comm {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U W : Finset V) :
    adjPairs G U W = adjPairs G W U := by
  rw [adjPairs_eq_sum, adjPairs_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : G.Adj x y
  · have h' : G.Adj y x := h.symm
    simp [h, h']
  · have h' : ¬ G.Adj y x := fun hyx => h hyx.symm
    simp [h, h']

private lemma adjPairs_union_left {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {U₁ U₂ W : Finset V} (h : Disjoint U₁ U₂) :
    adjPairs G (U₁ ∪ U₂) W = adjPairs G U₁ W + adjPairs G U₂ W := by
  unfold adjPairs
  exact Finset.sum_union h

private lemma adjPairs_union_right {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {U W₁ W₂ : Finset V} (h : Disjoint W₁ W₂) :
    adjPairs G U (W₁ ∪ W₂) = adjPairs G U W₁ + adjPairs G U W₂ := by
  rw [adjPairs_comm, adjPairs_union_left G h, adjPairs_comm G U W₁, adjPairs_comm G U W₂]

private lemma adjPairs_self_eq_zero_of_indep {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {I : Finset V} (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    adjPairs G I I = 0 := by
  unfold adjPairs
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y hy
  exact hI x hx y hy

private lemma two_mul_induce_edgeSet_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = adjPairs G S S := by
  classical
  have hnc : (G.induce (S : Set V)).edgeSet.ncard =
      (G.induce (S : Set V)).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset (G.induce (S : Set V)), Set.ncard_coe_finset]
  rw [hnc, ← SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (S : Set V))]
  unfold adjPairs
  rw [← Finset.sum_coe_sort S (fun x => (S.filter (G.Adj x)).card)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    exact Finset.mem_filter.mpr ⟨y.2, hy⟩
  · intro y₁ _ y₂ _ h
    exact Subtype.ext h
  · intro z hz
    rw [Finset.mem_filter] at hz
    refine ⟨⟨z, hz.1⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hz.2

private lemma card_filter_mem_powersetCard {V : Type*} [DecidableEq V]
    (U : Finset V) (k : ℕ) (hk : 1 ≤ k) {x : V} (hx : x ∈ U) :
    ((U.powersetCard k).filter (fun T => x ∈ T)).card = (U.card - 1).choose (k - 1) := by
  have hbij : ((U.erase x).powersetCard (k - 1)).card =
      ((U.powersetCard k).filter (fun T => x ∈ T)).card := by
    refine Finset.card_bij (fun S _ => insert x S) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hxS : x ∉ S := fun h => (Finset.mem_erase.mp (hS.1 h)).1 rfl
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self x S⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · exact hx
        · exact Finset.erase_subset x U (hS.1 hzS)
      · rw [Finset.card_insert_of_notMem hxS, hS.2]
        omega
    · intro S₁ hS₁ S₂ hS₂ hEq
      rw [Finset.mem_powersetCard] at hS₁ hS₂
      have hx1 : x ∉ S₁ := fun h => (Finset.mem_erase.mp (hS₁.1 h)).1 rfl
      have hx2 : x ∉ S₂ := fun h => (Finset.mem_erase.mp (hS₂.1 h)).1 rfl
      have hEr := congrArg (fun T => Finset.erase T x) hEq
      simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using hEr
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
      refine ⟨T.erase x, ?_, Finset.insert_erase hT.2⟩
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase x hT.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hT.2, hT.1.2]
  rw [← hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hx]

private lemma card_filter_two_mem_powersetCard {V : Type*} [DecidableEq V]
    (U : Finset V) (k : ℕ) (hk : 2 ≤ k) {x y : V} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    ((U.powersetCard k).filter (fun T => x ∈ T ∧ y ∈ T)).card =
      (U.card - 2).choose (k - 2) := by
  have hbij : (((U.erase x).powersetCard (k - 1)).filter (fun S => y ∈ S)).card =
      ((U.powersetCard k).filter (fun T => x ∈ T ∧ y ∈ T)).card := by
    refine Finset.card_bij (fun S _ => insert x S) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      have hxS : x ∉ S := fun h => (Finset.mem_erase.mp (hS.1.1 h)).1 rfl
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self x S, Finset.mem_insert_of_mem hS.2⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · exact hx
        · exact Finset.erase_subset x U (hS.1.1 hzS)
      · rw [Finset.card_insert_of_notMem hxS, hS.1.2]
        omega
    · intro S₁ hS₁ S₂ hS₂ hEq
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS₁ hS₂
      have hx1 : x ∉ S₁ := fun h => (Finset.mem_erase.mp (hS₁.1.1 h)).1 rfl
      have hx2 : x ∉ S₂ := fun h => (Finset.mem_erase.mp (hS₂.1.1 h)).1 rfl
      have hEr := congrArg (fun T => Finset.erase T x) hEq
      simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using hEr
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
      refine ⟨T.erase x, ?_, Finset.insert_erase hT.2.1⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.erase_subset_erase x hT.1.1, ?_⟩,
        Finset.mem_erase.mpr ⟨hxy.symm, hT.2.2⟩⟩
      rw [Finset.card_erase_of_mem hT.2.1, hT.1.2]
  rw [← hbij, card_filter_mem_powersetCard (U.erase x) (k - 1) (by omega)
    (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩), Finset.card_erase_of_mem hx,
    Nat.sub_sub, Nat.sub_sub]

private lemma mul_choose_sub_one (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    m * (m - 1).choose (k - 1) = k * m.choose k := by
  have h := Nat.add_one_mul_choose_eq (m - 1) (k - 1)
  have hm' : m - 1 + 1 = m := by omega
  have hk' : k - 1 + 1 = k := by omega
  rw [hm', hk'] at h
  linarith

private lemma sum_powersetCard_linear {V : Type*} [DecidableEq V]
    (U : Finset V) (k : ℕ) (hk : 1 ≤ k) (hkU : k ≤ U.card) (f : V → ℕ) :
    U.card * (∑ T ∈ U.powersetCard k, ∑ x ∈ T, f x) =
      k * U.card.choose k * ∑ x ∈ U, f x := by
  have hU1 : 1 ≤ U.card := le_trans hk hkU
  have hswap : ∑ T ∈ U.powersetCard k, ∑ x ∈ T, f x =
      ∑ x ∈ U, f x * ((U.powersetCard k).filter (fun T => x ∈ T)).card := by
    calc
      ∑ T ∈ U.powersetCard k, ∑ x ∈ T, f x
        = ∑ T ∈ U.powersetCard k, ∑ x ∈ U, if x ∈ T then f x else 0 := by
            refine Finset.sum_congr rfl fun T hT => ?_
            have hTU := (Finset.mem_powersetCard.mp hT).1
            have hEq : U.filter (fun x => x ∈ T) = T := by
              ext x
              simp only [Finset.mem_filter]
              exact ⟨fun hx => hx.2, fun hx => ⟨hTU hx, hx⟩⟩
            conv_lhs => rw [← hEq, Finset.sum_filter]
      _ = ∑ x ∈ U, ∑ T ∈ U.powersetCard k, if x ∈ T then f x else 0 := Finset.sum_comm
      _ = ∑ x ∈ U, f x * ((U.powersetCard k).filter (fun T => x ∈ T)).card := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hswap]
  have hcongr : ∑ x ∈ U, f x * ((U.powersetCard k).filter (fun T => x ∈ T)).card =
      (U.card - 1).choose (k - 1) * ∑ x ∈ U, f x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [card_filter_mem_powersetCard U k hk hx, mul_comm]
  rw [hcongr, ← mul_assoc, mul_choose_sub_one U.card k hU1 hk]

private lemma sum_powersetCard_adjPairs {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (k : ℕ) (hkU : k ≤ U.card) (hU2 : 2 ≤ U.card) :
    U.card * (U.card - 1) * (∑ T ∈ U.powersetCard k, adjPairs G T T) =
      k * (k - 1) * U.card.choose k * adjPairs G U U := by
  by_cases hk2 : k < 2
  · have hzero : ∑ T ∈ U.powersetCard k, adjPairs G T T = 0 := by
      refine Finset.sum_eq_zero fun T hT => ?_
      have hcard : T.card ≤ 1 := by
        rw [(Finset.mem_powersetCard.mp hT).2]
        omega
      refine adjPairs_self_eq_zero_of_indep G fun x hx y hy hxy => ?_
      exact G.ne_of_adj hxy (Finset.card_le_one.mp hcard x hx y hy)
    have hk0 : k * (k - 1) = 0 := by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
    rw [hzero, hk0]
    simp
  · have hk2' : 2 ≤ k := by omega
    have hT_rew : ∀ T ∈ U.powersetCard k,
        adjPairs G T T = ∑ x ∈ U, ∑ y ∈ U, if x ∈ T ∧ y ∈ T ∧ G.Adj x y then 1 else 0 := by
      intro T hT
      have hTU : T ⊆ U := (Finset.mem_powersetCard.mp hT).1
      rw [adjPairs_eq_sum]
      have hstep1 : (∑ x ∈ T, ∑ y ∈ T, if G.Adj x y then (1 : ℕ) else 0) =
          ∑ x ∈ T, ∑ y ∈ U, if y ∈ T ∧ G.Adj x y then (1 : ℕ) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        have hEq : U.filter (fun y => y ∈ T ∧ G.Adj x y) = T.filter (fun y => G.Adj x y) := by
          ext y
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨_, hyT, h⟩ => ⟨hyT, h⟩, fun ⟨hyT, h⟩ => ⟨hTU hyT, hyT, h⟩⟩
        rw [hEq]
      have hEq1 : U.filter (fun x => x ∈ T) = T := by
        ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hTU h, h⟩⟩
      have hstep2 : (∑ x ∈ T, ∑ y ∈ U, (if y ∈ T ∧ G.Adj x y then (1 : ℕ) else 0)) =
          ∑ x ∈ U, (if x ∈ T then ∑ y ∈ U, (if y ∈ T ∧ G.Adj x y then (1 : ℕ) else 0) else 0) := by
        have hLHS : (∑ x ∈ T, ∑ y ∈ U, (if y ∈ T ∧ G.Adj x y then (1 : ℕ) else 0)) =
            ∑ x ∈ U.filter (fun x => x ∈ T),
              ∑ y ∈ U, (if y ∈ T ∧ G.Adj x y then (1 : ℕ) else 0) :=
          Finset.sum_congr hEq1.symm fun _ _ => rfl
        rw [hLHS, Finset.sum_filter]
      rw [hstep1, hstep2]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxT : x ∈ T <;> simp [hxT]
    have hswap : ∑ T ∈ U.powersetCard k, adjPairs G T T =
        ∑ x ∈ U, ∑ y ∈ U,
          if G.Adj x y then ((U.powersetCard k).filter (fun T => x ∈ T ∧ y ∈ T)).card else 0 := by
      calc
        ∑ T ∈ U.powersetCard k, adjPairs G T T
          = ∑ T ∈ U.powersetCard k, ∑ x ∈ U, ∑ y ∈ U,
              if x ∈ T ∧ y ∈ T ∧ G.Adj x y then (1 : ℕ) else 0 := Finset.sum_congr rfl hT_rew
        _ = ∑ x ∈ U, ∑ T ∈ U.powersetCard k, ∑ y ∈ U,
              if x ∈ T ∧ y ∈ T ∧ G.Adj x y then 1 else 0 := Finset.sum_comm
        _ = ∑ x ∈ U, ∑ y ∈ U, ∑ T ∈ U.powersetCard k,
              if x ∈ T ∧ y ∈ T ∧ G.Adj x y then 1 else 0 := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x ∈ U, ∑ y ∈ U,
              if G.Adj x y then ((U.powersetCard k).filter (fun T => x ∈ T ∧ y ∈ T)).card else 0 := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                by_cases hadj : G.Adj x y
                · simp only [hadj, and_true, ↓reduceIte]
                  rw [Finset.card_filter]
                · simp [hadj]
    rw [hswap]
    have hcongr : (∑ x ∈ U, ∑ y ∈ U,
          if G.Adj x y then ((U.powersetCard k).filter (fun T => x ∈ T ∧ y ∈ T)).card else 0) =
        (U.card - 2).choose (k - 2) * adjPairs G U U := by
      rw [adjPairs_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      by_cases hadj : G.Adj x y
      · simp only [hadj, ↓reduceIte, mul_one]
        exact card_filter_two_mem_powersetCard U k hk2' hx hy (G.ne_of_adj hadj)
      · simp [hadj]
    rw [hcongr, ← mul_assoc]
    have hc1 := mul_choose_sub_one (U.card - 1) (k - 1) (by omega) (by omega)
    have hc2 := mul_choose_sub_one U.card k (by omega) (by omega)
    have hsub1 : U.card - 1 - 1 = U.card - 2 := by omega
    have hsub2 : k - 1 - 1 = k - 2 := by omega
    rw [hsub1, hsub2] at hc1
    calc
      U.card * (U.card - 1) * (U.card - 2).choose (k - 2) * adjPairs G U U
        = U.card * ((U.card - 1) * (U.card - 2).choose (k - 2)) * adjPairs G U U := by ring
      _ = U.card * ((k - 1) * (U.card - 1).choose (k - 1)) * adjPairs G U U := by rw [hc1]
      _ = (k - 1) * (U.card * (U.card - 1).choose (k - 1)) * adjPairs G U U := by ring
      _ = (k - 1) * (k * U.card.choose k) * adjPairs G U U := by rw [hc2]
      _ = k * (k - 1) * U.card.choose k * adjPairs G U U := by ring

private lemma mantel_adjPairs {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h_tf : G.CliqueFree 3) (R : Finset V) :
    2 * adjPairs G R R ≤ R.card ^ 2 := by
  by_cases hR : R.Nonempty
  · obtain ⟨w, hwR, hmax⟩ := Finset.exists_max_image R (fun x => (R.filter (G.Adj x)).card) hR
    set NR := R.filter (G.Adj w)
    set d := NR.card
    have hNR_sub : NR ⊆ R := Finset.filter_subset _ _
    have hd_le : d ≤ R.card := Finset.card_le_card hNR_sub
    have h_nr_bound : ∀ x ∈ NR, (R.filter (G.Adj x)).card ≤ R.card - d := by
      intro x hx
      have hwx : G.Adj w x := (Finset.mem_filter.mp hx).2
      have hdisj : Disjoint (R.filter (G.Adj x)) NR := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        have hxy : G.Adj x y := (Finset.mem_filter.mp hy1).2
        have hwy : G.Adj w y := (Finset.mem_filter.mp hy2).2
        exact no_triangle_of_cliqueFree3 G h_tf hwx hxy hwy
      have hcard : (R.filter (G.Adj x)).card + NR.card ≤ R.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hNR_sub)
      omega
    have hsplit : adjPairs G R R =
        (∑ x ∈ NR, (R.filter (G.Adj x)).card) + ∑ x ∈ R \ NR, (R.filter (G.Adj x)).card := by
      unfold adjPairs
      rw [← Finset.sum_sdiff hNR_sub, add_comm]
    have hsum1 : ∑ x ∈ NR, (R.filter (G.Adj x)).card ≤ d * (R.card - d) := by
      calc
        ∑ x ∈ NR, (R.filter (G.Adj x)).card ≤ ∑ _x ∈ NR, (R.card - d) := Finset.sum_le_sum h_nr_bound
        _ = d * (R.card - d) := by rw [Finset.sum_const, smul_eq_mul]
    have hsum2 : ∑ x ∈ R \ NR, (R.filter (G.Adj x)).card ≤ (R.card - d) * d := by
      calc
        ∑ x ∈ R \ NR, (R.filter (G.Adj x)).card ≤ ∑ _x ∈ R \ NR, d :=
          Finset.sum_le_sum fun x hx => hmax x (Finset.sdiff_subset hx)
        _ = (R.card - d) * d := by rw [Finset.sum_const, Finset.card_sdiff_of_subset hNR_sub, smul_eq_mul]
    have hbound : adjPairs G R R ≤ 2 * d * (R.card - d) := by
      rw [hsplit]
      linarith
    zify [hd_le] at hbound ⊢
    nlinarith [sq_nonneg ((R.card : ℤ) - 2 * (d : ℤ))]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hR]
    simp [adjPairs]

private lemma helper_lin_ub (u b k2 a X adjUU : ℕ)
    (h1u : 1 ≤ u) (h1k2 : 1 ≤ k2) (hbu : b ≤ u) (hk2u : k2 ≤ u)
    (hX : X ≤ b * a) (hUUX : adjUU + X ≤ u * a) :
    2 * (u - 1) * X + (k2 - 1) * adjUU ≤
      a * ((u - b) * (k2 - 1) + 2 * b * (u - 1)) := by
  zify [h1u, h1k2, hbu] at hX hUUX ⊢
  have hk2_le : (k2 : ℤ) - 1 ≤ 2 * ((u : ℤ) - 1) := by omega
  have h1 : (2 * ((u : ℤ) - 1) - ((k2 : ℤ) - 1)) * (X : ℤ) ≤
      (2 * ((u : ℤ) - 1) - ((k2 : ℤ) - 1)) * ((b : ℤ) * (a : ℤ)) :=
    mul_le_mul_of_nonneg_left hX (by omega)
  have h2 : ((k2 : ℤ) - 1) * ((adjUU : ℤ) + (X : ℤ)) ≤
      ((k2 : ℤ) - 1) * ((u : ℤ) * (a : ℤ)) :=
    mul_le_mul_of_nonneg_left hUUX (by omega)
  linarith only [h1, h2]

private lemma small_n_cases :
    ∀ n ∈ Finset.range 58, ∀ a ∈ Finset.range (n / 2),
      4 * n < 25 * a → 2500 * a < 543 * n →
      (n = 6 ∧ a = 1) ∨ (n = 12 ∧ a = 2) ∨ (n = 24 ∧ a = 5) ∨
        25 * a * (n / 2 - a) * (n / 2 - a - 1) ≤ (n - 2 - a - (17 * n - 1) / 50) * n ^ 2 := by
  decide

private lemma four_else_bounds (n a b : ℕ) (hn : 4 ≤ n) (ha : a < n / 2) (hb : b < n / 2)
    (hc0 : n ^ 2 * (n - 1) < 25 * a * (n / 2) * (n / 2 - 1))
    (hc1m : 2 * (n - 1 - a - b - 1) * n ^ 2 < 25 * (n - 1 - a - b) * (n / 2 - a) * (n / 2 - a - 1)) :
    4 * n < 25 * a ∧ 2500 * a < 543 * n := by
  set h := n / 2
  set r := n - 1 - a - b
  set k1 := h - a
  have h2h : 2 * h ≤ n := Nat.mul_div_le n 2
  have hn_odd : n ≤ 2 * h + 1 := by omega
  have hr_ge_k1 : k1 ≤ r := by omega
  have hk1_pos : 1 ≤ k1 := by omega
  have hh_pos : 1 ≤ h := by omega
  have h_a_low : 4 * n < 25 * a := by
    have h4h : 4 * h * (h - 1) ≤ n * (n - 1) := by
      zify [hh_pos, (by omega : 1 ≤ n)]
      nlinarith only [(by omega : (2 : ℤ) * (h : ℤ) ≤ (n : ℤ)), (by omega : (1 : ℤ) ≤ (h : ℤ))]
    have hmul : 4 * n ^ 2 * (n - 1) < 25 * a * (4 * h * (h - 1)) := by
      have h4 : 4 * (n ^ 2 * (n - 1)) < 4 * (25 * a * h * (h - 1)) := Nat.mul_lt_mul_of_pos_left hc0 (by decide)
      linarith only [h4]
    have hle : 25 * a * (4 * h * (h - 1)) ≤ 25 * a * (n * (n - 1)) := Nat.mul_le_mul_left _ h4h
    have hlt : (n * (n - 1)) * (4 * n) < (n * (n - 1)) * (25 * a) := by
      calc
        (n * (n - 1)) * (4 * n) = 4 * n ^ 2 * (n - 1) := by ring
        _ < 25 * a * (n * (n - 1)) := lt_of_lt_of_le hmul hle
        _ = (n * (n - 1)) * (25 * a) := by ring
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hk1_ge2 : 2 ≤ k1 := by
    by_contra hk1_lt
    have hk1_eq : k1 = 1 := by omega
    change 2 * (r - 1) * n ^ 2 < 25 * r * k1 * (k1 - 1) at hc1m
    rw [hk1_eq] at hc1m
    simp at hc1m
  have h_2n2_lt : 2 * n ^ 2 < 25 * k1 ^ 2 := by
    have hr2 : 2 ≤ r := le_trans hk1_ge2 hr_ge_k1
    have hrk : r * (k1 - 1) ≤ (r - 1) * k1 := by
      zify [hk1_pos, (by omega : 1 ≤ r)]
      nlinarith only [(by omega : (k1 : ℤ) ≤ (r : ℤ))]
    have h1 : (r - 1) * (2 * n ^ 2) < (r - 1) * (25 * k1 ^ 2) := by
      calc
        (r - 1) * (2 * n ^ 2) = 2 * (r - 1) * n ^ 2 := by ring
        _ < 25 * r * k1 * (k1 - 1) := hc1m
        _ = 25 * (r * (k1 - 1)) * k1 := by ring
        _ ≤ 25 * ((r - 1) * k1) * k1 := Nat.mul_le_mul_right k1 (Nat.mul_le_mul_left 25 hrk)
        _ = (r - 1) * (25 * k1 ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left h1
  have h_a_high : 2500 * a < 543 * n := by
    have hk1_big : 1414 * n < 5000 * k1 := by
      by_contra hle
      have hle' : 5000 * k1 ≤ 1414 * n := by omega
      have hsq : (5000 * k1) ^ 2 ≤ (1414 * n) ^ 2 := Nat.pow_le_pow_left hle' 2
      have hmul : 25 * (5000 * k1) ^ 2 < 5000 ^ 2 * (2 * n ^ 2) := by
        calc
          25 * (5000 * k1) ^ 2 ≤ 25 * (1414 * n) ^ 2 := Nat.mul_le_mul_left 25 hsq
          _ = 49984900 * n ^ 2 := by ring
          _ < 50000000 * n ^ 2 :=
              Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.pow_pos (by omega : 0 < n))
          _ = 5000 ^ 2 * (2 * n ^ 2) := by ring
      have hmul2 : 5000 ^ 2 * (2 * n ^ 2) < 25 * (5000 * k1) ^ 2 := by
        calc
          5000 ^ 2 * (2 * n ^ 2) < 5000 ^ 2 * (25 * k1 ^ 2) := Nat.mul_lt_mul_of_pos_left h_2n2_lt (by norm_num)
          _ = 25 * (5000 * k1) ^ 2 := by ring
      omega
    have h2k1 : 2 * k1 ≤ n - 2 * a := by omega
    omega
  exact ⟨h_a_low, h_a_high⟩

private lemma part2_contradiction (n a b : ℕ) (hn : 4 ≤ n) (hb : b < n / 2)
    (ha_high : 2500 * a < 543 * n) (hb17 : 17 * n ≤ 50 * b)
    (hc2 : (n - b) * (n - b - 1) * n ^ 2 <
      25 * a * (n / 2 - b) * ((n - 2 * b) * (n / 2 - b - 1) + 2 * b * (n - b - 1))) :
    False := by
  set h := n / 2
  set k2 := h - b
  set u := n - b
  have h2h : 2 * h ≤ n := Nat.mul_div_le n 2
  have hk2_pos : 1 ≤ k2 := by omega
  have hu_pos : 1 ≤ u := by omega
  have hbu : b ≤ u := by omega
  have h_miracle_z :
      (4 : ℤ) * (a : ℤ) * (k2 : ℤ) *
          (((u : ℤ) - (b : ℤ)) * ((k2 : ℤ) - 1) + 2 * (b : ℤ) * ((u : ℤ) - 1)) ≤
        (a : ℤ) * ((n : ℤ) - 2 * (b : ℤ)) * (n : ℤ) * ((n : ℤ) - 2) := by
    have hid : ((n : ℤ) - 2 * (b : ℤ)) * ((n : ℤ) - 2 * (b : ℤ) - 2) +
        4 * (b : ℤ) * ((n : ℤ) - (b : ℤ) - 1) = (n : ℤ) * ((n : ℤ) - 2) := by ring
    have hu_eq : (u : ℤ) = (n : ℤ) - (b : ℤ) := by omega
    have hinner : ((u : ℤ) - (b : ℤ)) * (2 * ((k2 : ℤ) - 1)) + 4 * (b : ℤ) * ((u : ℤ) - 1) ≤
        ((n : ℤ) - 2 * (b : ℤ)) * ((n : ℤ) - 2 * (b : ℤ) - 2) +
          4 * (b : ℤ) * ((n : ℤ) - (b : ℤ) - 1) := by
      rw [hu_eq]
      have hle : ((n : ℤ) - 2 * (b : ℤ)) * (2 * ((k2 : ℤ) - 1)) ≤
          ((n : ℤ) - 2 * (b : ℤ)) * ((n : ℤ) - 2 * (b : ℤ) - 2) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      linarith only [hle]
    have hinner_nn : (0 : ℤ) ≤ ((u : ℤ) - (b : ℤ)) * (2 * ((k2 : ℤ) - 1)) +
        4 * (b : ℤ) * ((u : ℤ) - 1) := by
      have hm1 : (0 : ℤ) ≤ ((u : ℤ) - (b : ℤ)) * (2 * ((k2 : ℤ) - 1)) :=
        mul_nonneg (by omega) (by omega)
      have hm2 : (0 : ℤ) ≤ 4 * (b : ℤ) * ((u : ℤ) - 1) :=
        mul_nonneg (by omega) (by omega)
      linarith only [hm1, hm2]
    have hstep1 : (2 * (k2 : ℤ)) * (((u : ℤ) - (b : ℤ)) * (2 * ((k2 : ℤ) - 1)) +
          4 * (b : ℤ) * ((u : ℤ) - 1)) ≤
        ((n : ℤ) - 2 * (b : ℤ)) * ((n : ℤ) * ((n : ℤ) - 2)) := by
      rw [← hid]
      exact mul_le_mul (by omega) hinner hinner_nn (by omega)
    calc
      (4 : ℤ) * (a : ℤ) * (k2 : ℤ) *
          (((u : ℤ) - (b : ℤ)) * ((k2 : ℤ) - 1) + 2 * (b : ℤ) * ((u : ℤ) - 1))
        = (a : ℤ) * ((2 * (k2 : ℤ)) * (((u : ℤ) - (b : ℤ)) * (2 * ((k2 : ℤ) - 1)) +
            4 * (b : ℤ) * ((u : ℤ) - 1))) := by ring
      _ ≤ (a : ℤ) * (((n : ℤ) - 2 * (b : ℤ)) * ((n : ℤ) * ((n : ℤ) - 2))) :=
          mul_le_mul_of_nonneg_left hstep1 (by omega)
      _ = (a : ℤ) * ((n : ℤ) - 2 * (b : ℤ)) * (n : ℤ) * ((n : ℤ) - 2) := by ring
  have h_quad_z :
      (543 : ℤ) * ((n : ℤ) - 2 * (b : ℤ)) * ((n : ℤ) - 2) ≤
        400 * ((u : ℤ) * ((u : ℤ) - 1)) := by
    set d : ℤ := 50 * (b : ℤ) - 17 * (n : ℤ)
    have hd_nn : (0 : ℤ) ≤ d := by omega
    have hu_eq : (u : ℤ) = (n : ℤ) - (b : ℤ) := by omega
    have hid2 : 2500 * (400 * ((u : ℤ) * ((u : ℤ) - 1)) -
          543 * ((n : ℤ) - 2 * (b : ℤ)) * ((n : ℤ) - 2)) =
        1200 * (n : ℤ) ^ 2 + 208800 * (n : ℤ) + (27900 * (n : ℤ) - 88600) * d + 400 * d ^ 2 := by
      rw [hu_eq]
      have h50 : 50 * (b : ℤ) = 17 * (n : ℤ) + d := by omega
      calc
        2500 * (400 * (((n : ℤ) - (b : ℤ)) * ((n : ℤ) - (b : ℤ) - 1)) -
              543 * ((n : ℤ) - 2 * (b : ℤ)) * ((n : ℤ) - 2))
          = 400 * (50 * (n : ℤ) - (50 * (b : ℤ))) * (50 * (n : ℤ) - (50 * (b : ℤ)) - 50) -
              27150 * (50 * (n : ℤ) - 2 * (50 * (b : ℤ))) * ((n : ℤ) - 2) := by ring
        _ = 400 * (50 * (n : ℤ) - (17 * (n : ℤ) + d)) * (50 * (n : ℤ) - (17 * (n : ℤ) + d) - 50) -
              27150 * (50 * (n : ℤ) - 2 * (17 * (n : ℤ) + d)) * ((n : ℤ) - 2) := by rw [h50]
        _ = 1200 * (n : ℤ) ^ 2 + 208800 * (n : ℤ) + (27900 * (n : ℤ) - 88600) * d + 400 * d ^ 2 := by ring
    have hpos : (0 : ℤ) ≤ 1200 * (n : ℤ) ^ 2 + 208800 * (n : ℤ) +
        (27900 * (n : ℤ) - 88600) * d + 400 * d ^ 2 := by
      have hm1 : (0 : ℤ) ≤ (27900 * (n : ℤ) - 88600) * d := mul_nonneg (by omega) hd_nn
      have hsq1 : (0 : ℤ) ≤ (n : ℤ) ^ 2 := sq_nonneg _
      have hsq2 : (0 : ℤ) ≤ d ^ 2 := sq_nonneg _
      linarith only [hm1, hsq1, hsq2, (by omega : (0 : ℤ) ≤ (n : ℤ))]
    linarith only [hid2, hpos]
  have hc2_z : ((u : ℤ) * ((u : ℤ) - 1) * (n : ℤ) ^ 2) <
      25 * (a : ℤ) * (k2 : ℤ) *
        (((u : ℤ) - (b : ℤ)) * ((k2 : ℤ) - 1) + 2 * (b : ℤ) * ((u : ℤ) - 1)) := by
    have hc2' : u * (u - 1) * n ^ 2 < 25 * a * k2 * ((n - 2 * b) * (k2 - 1) + 2 * b * (u - 1)) := hc2
    zify [hu_pos, hk2_pos, (by omega : 2 * b ≤ n), (by omega : b ≤ n)] at hc2'
    have h2b : (u : ℤ) - (b : ℤ) = (n : ℤ) - 2 * (b : ℤ) := by omega
    rw [h2b]
    exact hc2'
  have h1 : (400 : ℤ) * ((u : ℤ) * ((u : ℤ) - 1) * (n : ℤ) ^ 2) <
      2500 * (a : ℤ) * ((n : ℤ) - 2 * (b : ℤ)) * (n : ℤ) * ((n : ℤ) - 2) := by
    linarith only [hc2_z, h_miracle_z]
  have h2 : (2500 : ℤ) * (a : ℤ) * ((n : ℤ) - 2 * (b : ℤ)) * (n : ℤ) * ((n : ℤ) - 2) ≤
      ((543 * ((n : ℤ) - 2 * (b : ℤ)) * ((n : ℤ) - 2))) * (n : ℤ) ^ 2 := by
    have ha_z : (2500 : ℤ) * (a : ℤ) ≤ 543 * (n : ℤ) := by omega
    have hnn1 : (0 : ℤ) ≤ ((n : ℤ) - 2 * (b : ℤ)) := by omega
    have hnn2 : (0 : ℤ) ≤ (n : ℤ) := by omega
    have hnn3 : (0 : ℤ) ≤ ((n : ℤ) - 2) := by omega
    have hmul : (2500 : ℤ) * (a : ℤ) * (((n : ℤ) - 2 * (b : ℤ)) * (n : ℤ) * ((n : ℤ) - 2)) ≤
        (543 * (n : ℤ)) * (((n : ℤ) - 2 * (b : ℤ)) * (n : ℤ) * ((n : ℤ) - 2)) :=
      mul_le_mul_of_nonneg_right ha_z (mul_nonneg (mul_nonneg hnn1 hnn2) hnn3)
    linarith only [hmul]
  have h3 : ((543 * ((n : ℤ) - 2 * (b : ℤ)) * ((n : ℤ) - 2))) * (n : ℤ) ^ 2 ≤
      400 * ((u : ℤ) * ((u : ℤ) - 1) * (n : ℤ) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right h_quad_z (sq_nonneg (n : ℤ))
    linarith only [hmul]
  linarith only [h1, h2, h3]

private lemma part1_contradiction (n a b : ℕ) (hn : 4 ≤ n) (ha : a < n / 2)
    (ha_low : 4 * n < 25 * a) (ha_high : 2500 * a < 543 * n) (hb17 : 50 * b < 17 * n)
    (hc0 : n ^ 2 * (n - 1) < 25 * a * (n / 2) * (n / 2 - 1))
    (hc1d : (n - 1 - a - b - 1) * n ^ 2 < 25 * a * (n / 2 - a) * (n / 2 - a - 1))
    (hc2 : (n - b) * (n - b - 1) * n ^ 2 <
      25 * a * (n / 2 - b) * ((n - 2 * b) * (n / 2 - b - 1) + 2 * b * (n - b - 1))) :
    False := by
  by_cases hn58 : n < 58
  · have h_bmax : b ≤ (17 * n - 1) / 50 := by omega
    rcases small_n_cases n (Finset.mem_range.mpr hn58) a (Finset.mem_range.mpr ha)
        ha_low ha_high with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h_ge
    · norm_num at hc0
    · norm_num at hc0
    · have hb_le8 : b ≤ 8 := by omega
      by_cases hb8 : b = 8
      · subst hb8; norm_num at hc2
      · have hb_le7 : b ≤ 7 := by omega
        have hr1_ge : 10 ≤ 24 - 1 - 5 - b - 1 := by omega
        have h1 : 5760 ≤ (24 - 1 - 5 - b - 1) * 24 ^ 2 := by
          calc
            5760 = 10 * 24 ^ 2 := by norm_num
            _ ≤ (24 - 1 - 5 - b - 1) * 24 ^ 2 := Nat.mul_le_mul_right _ hr1_ge
        norm_num at hc1d
        omega
    · have h_r_le : n - 2 - a - (17 * n - 1) / 50 ≤ n - 1 - a - b - 1 := by omega
      have h_mul : (n - 2 - a - (17 * n - 1) / 50) * n ^ 2 ≤ (n - 1 - a - b - 1) * n ^ 2 :=
        Nat.mul_le_mul_right _ h_r_le
      omega
  · set h := n / 2
    set k1 := h - a
    have h2h : 2 * h ≤ n := Nat.mul_div_le n 2
    have hk1_pos : 1 ≤ k1 := by omega
    have h4k1 : 4 * (k1 : ℤ) * ((k1 : ℤ) - 1) ≤ ((n : ℤ) - 2 * (a : ℤ)) * ((n : ℤ) - 2 * (a : ℤ) - 2) := by
      have hmul := mul_le_mul (by omega : 2 * (k1 : ℤ) ≤ (n : ℤ) - 2 * (a : ℤ))
        (by omega : 2 * ((k1 : ℤ) - 1) ≤ (n : ℤ) - 2 * (a : ℤ) - 2)
        (by omega : (0 : ℤ) ≤ 2 * ((k1 : ℤ) - 1)) (by omega : (0 : ℤ) ≤ (n : ℤ) - 2 * (a : ℤ))
      linarith only [hmul]
    have hc1d_z : ((n : ℤ) - 2 - (a : ℤ) - (b : ℤ)) * (n : ℤ) ^ 2 <
        25 * (a : ℤ) * (k1 : ℤ) * ((k1 : ℤ) - 1) := by
      have hr_nat : n - 1 - a - b - 1 = n - (a + b + 2) := by omega
      have hrb : a + b + 2 ≤ n := by omega
      have hc1d' : (n - (a + b + 2)) * n ^ 2 < 25 * a * k1 * (k1 - 1) := by
        simpa [hr_nat, k1, h] using hc1d
      zify [hk1_pos, hrb] at hc1d'
      have heq : (n : ℤ) - 2 - (a : ℤ) - (b : ℤ) = (n : ℤ) - ((a : ℤ) + (b : ℤ) + 2) := by ring
      rw [heq]
      exact hc1d'
    have hP_neg :
        100 * (n : ℤ) ^ 2 * ((n : ℤ) - 2 - (a : ℤ)) -
          625 * (a : ℤ) * ((n : ℤ) - 2 * (a : ℤ)) * ((n : ℤ) - 2 * (a : ℤ) - 2) -
          34 * (n : ℤ) ^ 3 < 0 := by
      have hb_z : 100 * (n : ℤ) ^ 2 * (b : ℤ) < 34 * (n : ℤ) ^ 3 := by
        have hlt : 2 * (50 * (b : ℤ)) < 2 * (17 * (n : ℤ)) := by omega
        have hmul := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos (by omega : (0 : ℤ) < (n : ℤ)))
        linarith only [hmul]
      have h1 : 100 * (((n : ℤ) - 2 - (a : ℤ) - (b : ℤ)) * (n : ℤ) ^ 2) <
          100 * (25 * (a : ℤ) * (k1 : ℤ) * ((k1 : ℤ) - 1)) := by linarith only [hc1d_z]
      have h2 : 625 * (a : ℤ) * (4 * (k1 : ℤ) * ((k1 : ℤ) - 1)) ≤
          625 * (a : ℤ) * (((n : ℤ) - 2 * (a : ℤ)) * ((n : ℤ) - 2 * (a : ℤ) - 2)) :=
        mul_le_mul_of_nonneg_left h4k1 (by omega)
      linarith only [hb_z, h1, h2]
    set t : ℤ := 80 * (a : ℤ) - 17 * (n : ℤ)
    have hidP :
        1024 * (100 * (n : ℤ) ^ 2 * ((n : ℤ) - 2 - (a : ℤ)) -
          625 * (a : ℤ) * ((n : ℤ) - 2 * (a : ℤ)) * ((n : ℤ) - 2 * (a : ℤ) - 2) -
          34 * (n : ℤ) ^ 3) =
        859 * (n : ℤ) ^ 3 - 15 * (n : ℤ) ^ 2 * t + 145 * (n : ℤ) * t ^ 2 - 5 * t ^ 3 -
          48400 * (n : ℤ) ^ 2 + 2400 * (n : ℤ) * t - 400 * t ^ 2 := by
      have ht_def : 80 * (a : ℤ) = 17 * (n : ℤ) + t := by omega
      calc
        1024 * (100 * (n : ℤ) ^ 2 * ((n : ℤ) - 2 - (a : ℤ)) -
            625 * (a : ℤ) * ((n : ℤ) - 2 * (a : ℤ)) * ((n : ℤ) - 2 * (a : ℤ) - 2) -
            34 * (n : ℤ) ^ 3)
          = 1024 * (66 * (n : ℤ) ^ 3 - 200 * (n : ℤ) ^ 2) -
              (80 * (a : ℤ)) * (9280 * (n : ℤ) ^ 2 - 16000 * (n : ℤ)) +
              (80 * (a : ℤ)) ^ 2 * (400 * (n : ℤ) - 400) -
              (80 * (a : ℤ)) ^ 3 * 5 := by ring
        _ = 1024 * (66 * (n : ℤ) ^ 3 - 200 * (n : ℤ) ^ 2) -
              (17 * (n : ℤ) + t) * (9280 * (n : ℤ) ^ 2 - 16000 * (n : ℤ)) +
              (17 * (n : ℤ) + t) ^ 2 * (400 * (n : ℤ) - 400) -
              (17 * (n : ℤ) + t) ^ 3 * 5 := by rw [ht_def]
        _ = 859 * (n : ℤ) ^ 3 - 15 * (n : ℤ) ^ 2 * t + 145 * (n : ℤ) * t ^ 2 - 5 * t ^ 3 -
              48400 * (n : ℤ) ^ 2 + 2400 * (n : ℤ) * t - 400 * t ^ 2 := by ring
    have hP_nn : 0 ≤ 859 * (n : ℤ) ^ 3 - 15 * (n : ℤ) ^ 2 * t + 145 * (n : ℤ) * t ^ 2 -
        5 * t ^ 3 - 48400 * (n : ℤ) ^ 2 + 2400 * (n : ℤ) * t - 400 * t ^ 2 := by
      have hn58_z : (58 : ℤ) ≤ (n : ℤ) := by omega
      by_cases ht : t ≤ 0
      · set s : ℤ := -t
        have hs : 0 ≤ s := by omega
        have hrewrite :
            859 * (n : ℤ) ^ 3 - 15 * (n : ℤ) ^ 2 * t + 145 * (n : ℤ) * t ^ 2 -
              5 * t ^ 3 - 48400 * (n : ℤ) ^ 2 + 2400 * (n : ℤ) * t - 400 * t ^ 2 =
            (859 * (n : ℤ) - 49300) * (n : ℤ) ^ 2 + 15 * (n : ℤ) ^ 2 * s +
              (145 * (n : ℤ) - 2000) * s ^ 2 + 5 * s ^ 3 +
              (30 * (n : ℤ) - 40 * s) ^ 2 := by
          have hts : t = -s := by omega
          rw [hts]; ring
        rw [hrewrite]
        have p1 : (0 : ℤ) ≤ (859 * (n : ℤ) - 49300) * (n : ℤ) ^ 2 :=
          mul_nonneg (by omega) (sq_nonneg _)
        have p2 : (0 : ℤ) ≤ 15 * (n : ℤ) ^ 2 * s :=
          mul_nonneg (mul_nonneg (by omega) (sq_nonneg _)) hs
        have p3 : (0 : ℤ) ≤ (145 * (n : ℤ) - 2000) * s ^ 2 :=
          mul_nonneg (by omega) (sq_nonneg _)
        have p4 : (0 : ℤ) ≤ 5 * s ^ 3 :=
          mul_nonneg (by omega) (pow_nonneg hs 3)
        have p5 : (0 : ℤ) ≤ (30 * (n : ℤ) - 40 * s) ^ 2 := sq_nonneg _
        linarith only [p1, p2, p3, p4, p5]
      · have ht_pos : 0 < t := by omega
        have ht_ub : 125 * t < 47 * (n : ℤ) := by
          have : 2500 * (a : ℤ) < 543 * (n : ℤ) := by omega
          omega
        have hmain : (0 : ℤ) ≤ (859 * (n : ℤ) - 48400 - 15 * t) * (n : ℤ) ^ 2 :=
          mul_nonneg (by omega) (sq_nonneg _)
        have hrem : (0 : ℤ) ≤ t ^ 2 * (145 * (n : ℤ) - 5 * t - 400) :=
          mul_nonneg (sq_nonneg _) (by omega)
        have hcross : (0 : ℤ) ≤ 2400 * (n : ℤ) * t :=
          mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
        linarith only [hmain, hrem, hcross]
    linarith only [hP_neg, hidP, hP_nn]

private def HasFiveCycleAt {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∃ c : Fin 5 → V, c 0 = v ∧ Function.Injective c ∧ ∀ i : Fin 5, G.Adj (c i) (c (i + 1))

private lemma hasFiveCycleAt_of_tuple {V : Type*} {G : SimpleGraph V} {a b c d e : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d e) (e5 : G.Adj e a) :
    HasFiveCycleAt G a := by
  let f : Fin 5 → V := ![a, b, c, d, e]
  refine ⟨f, rfl, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> tauto
  · intro i
    fin_cases i
    · simpa [f] using e1
    · simpa [f] using e2
    · simpa [f] using e3
    · simpa [f] using e4
    · simpa [f] using e5

/-- In any triangle-free graph failing the sparse-half property, every maximum-degree vertex
must lie on a 5-cycle (in particular, every `{C₃, C₅}`-free graph satisfies Erdős Problem 128). -/
private lemma max_deg_has_five_cycle :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree 3 →
      (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
      ∀ v : V,
        (∀ x : V, (G.neighborFinset x).card ≤ (G.neighborFinset v).card) →
        HasFiveCycleAt G v := by
  classical
  intro V _ G h_tf h_dense v hv_max
  by_contra h_c5
  set n := Fintype.card V
  set h := n / 2
  have hh_le : 2 * h ≤ n := Nat.mul_div_le n 2
  have hh_ge : 2 * h + 1 ≥ n := by omega
  have h_finset_dense : ∀ S : Finset V, S.card = h →
      n ^ 2 < 50 * (G.induce (S : Set V)).edgeSet.ncard := by
    intro S hS
    exact h_dense (S : Set V) (by rw [Set.ncard_coe_finset, hS]; exact hh_ge)
  by_cases hn_small : h ≤ 1
  · have hex : ∃ S ⊆ (Finset.univ : Finset V), S.card = h :=
      Finset.exists_subset_card_eq (by rw [Finset.card_univ]; change h ≤ n; omega)
    obtain ⟨S, _, hScard⟩ := hex
    have hzero : (G.induce (S : Set V)).edgeSet.ncard = 0 := by
      have h2 := two_mul_induce_edgeSet_ncard G S
      have hadj0 : adjPairs G S S = 0 :=
        adjPairs_self_eq_zero_of_indep G fun x hx y hy hxy =>
          G.ne_of_adj hxy (Finset.card_le_one.mp (by omega : S.card ≤ 1) x hx y hy)
      omega
    have := h_finset_dense S hScard
    rw [hzero] at this
    simp at this
  · have hn4 : 4 ≤ n := by omega
    -- v is given as a maximum-degree vertex
    set A := G.neighborFinset v
    set B := Finset.univ.filter (fun x : V => x ≠ v ∧ ¬ G.Adj v x ∧ ∃ y ∈ A, G.Adj y x)
    set R := Finset.univ \ ({v} ∪ A ∪ B)
    set a := A.card
    set b := B.card
    set r := R.card
    have h_deg_le : ∀ w : V, (G.neighborFinset w).card ≤ a :=
      fun w => hv_max w
    have h_filter_deg_le : ∀ (S : Finset V) (w : V), (S.filter (G.Adj w)).card ≤ a := by
      intro S w
      calc
        (S.filter (G.Adj w)).card ≤ (G.neighborFinset w).card := by
          refine Finset.card_le_card fun z hz => ?_
          rw [SimpleGraph.mem_neighborFinset]
          exact (Finset.mem_filter.mp hz).2
        _ ≤ a := h_deg_le w
    have h_adjPairs_ub : ∀ U W : Finset V, adjPairs G U W ≤ U.card * a := by
      intro U W
      unfold adjPairs
      calc
        ∑ x ∈ U, (W.filter (G.Adj x)).card ≤ ∑ _x ∈ U, a :=
          Finset.sum_le_sum fun x _ => h_filter_deg_le W x
        _ = U.card * a := by rw [Finset.sum_const, smul_eq_mul]
    have hvA : v ∉ A := by simp [A, SimpleGraph.mem_neighborFinset]
    have hvB : v ∉ B := by simp [B]
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rw [SimpleGraph.mem_neighborFinset] at hxA
      rw [Finset.mem_filter] at hxB
      exact hxB.2.2.1 hxA
    have h_part_card : 1 + a + b + r = n := by
      have hsub : {v} ∪ A ∪ B ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
      have hcard_u : ({v} ∪ A ∪ B).card = 1 + a + b := by
        have hvAB : Disjoint ({v} ∪ A) B :=
          Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr hvB, hAB⟩
        have hv_A : Disjoint ({v} : Finset V) A := Finset.disjoint_singleton_left.mpr hvA
        rw [Finset.card_union_of_disjoint hvAB, Finset.card_union_of_disjoint hv_A,
          Finset.card_singleton]
      have hR_card : r + ({v} ∪ A ∪ B).card = n := by
        change (Finset.univ \ ({v} ∪ A ∪ B)).card + ({v} ∪ A ∪ B).card = Fintype.card V
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ]
        have : ({v} ∪ A ∪ B).card ≤ Fintype.card V := by
          simpa using Finset.card_le_card hsub
        omega
      omega
    have hA_indep : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
      intro x hx y hy hxy
      rw [SimpleGraph.mem_neighborFinset] at hx hy
      exact no_triangle_of_cliqueFree3 G h_tf hx hxy hy
    have hB_indep : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := by
      intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      obtain ⟨x', hx'A, hx'x⟩ := hx'.2.2
      obtain ⟨y', hy'A, hy'y⟩ := hy'.2.2
      have hvx' : G.Adj v x' := (SimpleGraph.mem_neighborFinset G v x').mp hx'A
      have hvy' : G.Adj v y' := (SimpleGraph.mem_neighborFinset G v y').mp hy'A
      have hx'y' : x' ≠ y' := by
        rintro rfl
        exact no_triangle_of_cliqueFree3 G h_tf hx'x hxy hy'y
      have hx'y : x' ≠ y := by rintro rfl; exact hy'.2.1 hvx'
      have hy'x : y' ≠ x := by rintro rfl; exact hx'.2.1 hvy'
      exact h_c5 (hasFiveCycleAt_of_tuple
        (G.ne_of_adj hvx') hx'.1.symm hy'.1.symm (G.ne_of_adj hvy')
        (G.ne_of_adj hx'x) hx'y hx'y'
        (G.ne_of_adj hxy) hy'x.symm (G.ne_of_adj hy'y).symm
        hvx' hx'x hxy hy'y.symm hvy'.symm)
    have hAR_zero : adjPairs G A R = 0 := by
      unfold adjPairs
      refine Finset.sum_eq_zero fun x hxA => ?_
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hyR hxy
      rw [Finset.mem_sdiff] at hyR
      have hy_not_u : y ∉ ({v} ∪ A ∪ B) := hyR.2
      have hy_ne_v : y ≠ v := fun h =>
        hy_not_u (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h])))
      have hy_not_A : ¬ G.Adj v y := fun h =>
        hy_not_u (Finset.mem_union_left _ (Finset.mem_union_right _
          ((SimpleGraph.mem_neighborFinset G v y).mpr h)))
      have hy_in_B : y ∈ B :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_ne_v, hy_not_A, x, hxA, hxy⟩
      exact hy_not_u (Finset.mem_union_right _ hy_in_B)
    by_cases ha_ge : h ≤ a
    · obtain ⟨S, hSA, hScard⟩ := Finset.exists_subset_card_eq ha_ge
      have hzero : (G.induce (S : Set V)).edgeSet.ncard = 0 := by
        have h2 := two_mul_induce_edgeSet_ncard G S
        have hadj0 : adjPairs G S S = 0 :=
          adjPairs_self_eq_zero_of_indep G fun x hx y hy => hA_indep x (hSA hx) y (hSA hy)
        omega
      have := h_finset_dense S hScard
      rw [hzero] at this; simp at this
    have ha_lt : a < h := by omega
    by_cases hb_ge : h ≤ b
    · obtain ⟨S, hSB, hScard⟩ := Finset.exists_subset_card_eq hb_ge
      have hzero : (G.induce (S : Set V)).edgeSet.ncard = 0 := by
        have h2 := two_mul_induce_edgeSet_ncard G S
        have hadj0 : adjPairs G S S = 0 :=
          adjPairs_self_eq_zero_of_indep G fun x hx y hy => hB_indep x (hSB hx) y (hSB hy)
        omega
      have := h_finset_dense S hScard
      rw [hzero] at this; simp at this
    have hb_lt : b < h := by omega
    -- ¬c0
    have hc0 : n ^ 2 * (n - 1) < 25 * a * h * (h - 1) := by
      set U : Finset V := Finset.univ
      have hU_card : U.card = n := Finset.card_univ
      have hF_ne : (U.powersetCard h).Nonempty := by
        rw [← Finset.card_pos, Finset.card_powersetCard, hU_card]
        exact Nat.choose_pos (by omega)
      have hsum_gt : (U.powersetCard h).card * n ^ 2 <
          ∑ S ∈ U.powersetCard h, (50 * (G.induce (S : Set V)).edgeSet.ncard) := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_lt_sum_of_nonempty hF_ne fun S hS =>
          h_finset_dense S (Finset.mem_powersetCard.mp hS).2
      have h50 : ∀ S : Finset V, 50 * (G.induce (S : Set V)).edgeSet.ncard = 25 * adjPairs G S S := by
        intro S; rw [← two_mul_induce_edgeSet_ncard G S]; ring
      have hsum_dc :
          U.card * (U.card - 1) * ∑ S ∈ U.powersetCard h, (50 * (G.induce (S : Set V)).edgeSet.ncard) =
            25 * (h * (h - 1) * U.card.choose h * adjPairs G U U) := by
        simp_rw [h50, ← Finset.mul_sum]
        have hdc := sum_powersetCard_adjPairs G U h (by omega) (by omega)
        calc
          U.card * (U.card - 1) * (25 * ∑ S ∈ U.powersetCard h, adjPairs G S S)
            = 25 * (U.card * (U.card - 1) * ∑ S ∈ U.powersetCard h, adjPairs G S S) := by ring
          _ = 25 * (h * (h - 1) * U.card.choose h * adjPairs G U U) := by rw [hdc]
      have hpos_uu : 0 < U.card * (U.card - 1) := Nat.mul_pos (by omega) (by omega)
      have hmul_gt :
          U.card * (U.card - 1) * ((U.powersetCard h).card * n ^ 2) <
            25 * (h * (h - 1) * U.card.choose h * adjPairs G U U) := by
        rw [← hsum_dc]
        exact Nat.mul_lt_mul_of_pos_left hsum_gt hpos_uu
      rw [Finset.card_powersetCard, hU_card] at hmul_gt
      have hub : adjPairs G U U ≤ n * a := by
        calc
          adjPairs G U U ≤ U.card * a := h_adjPairs_ub U U
          _ = n * a := by rw [hU_card]
      have hlt : (n.choose h * n) * (n ^ 2 * (n - 1)) <
          (n.choose h * n) * (25 * a * h * (h - 1)) := by
        calc
          (n.choose h * n) * (n ^ 2 * (n - 1)) = n * (n - 1) * (n.choose h * n ^ 2) := by ring
          _ < 25 * (h * (h - 1) * n.choose h * adjPairs G U U) := hmul_gt
          _ ≤ 25 * (h * (h - 1) * n.choose h * (n * a)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hub)
          _ = (n.choose h * n) * (25 * a * h * (h - 1)) := by ring
      exact Nat.lt_of_mul_lt_mul_left hlt
    -- ¬c1m, ¬c1d
    set k1 := h - a
    have hdisj_AR : Disjoint A R := by
      rw [Finset.disjoint_left]
      intro x hxA hxR
      exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hxA))
    have hk1_le_r : k1 ≤ r := by omega
    have h1_scaled : r * (r - 1) * n ^ 2 < 25 * k1 * (k1 - 1) * adjPairs G R R := by
      by_cases hr2 : r < 2
      · have hk1_le1 : k1 ≤ 1 := by omega
        obtain ⟨T, hTR, hTcard⟩ := Finset.exists_subset_card_eq hk1_le_r
        have hdisj_AT : Disjoint A T := Disjoint.mono_right hTR hdisj_AR
        have hzero : (G.induce ((A ∪ T : Finset V) : Set V)).edgeSet.ncard = 0 := by
          have h2 := two_mul_induce_edgeSet_ncard G (A ∪ T)
          rw [adjPairs_union_left G hdisj_AT, adjPairs_union_right G hdisj_AT,
            adjPairs_union_right G hdisj_AT] at h2
          have hAA : adjPairs G A A = 0 := adjPairs_self_eq_zero_of_indep G hA_indep
          have hAT : adjPairs G A T = 0 := by
            unfold adjPairs at hAR_zero ⊢
            have : ∑ x ∈ A, (T.filter (G.Adj x)).card ≤ ∑ x ∈ A, (R.filter (G.Adj x)).card :=
              Finset.sum_le_sum fun x _ => Finset.card_le_card (Finset.filter_subset_filter _ hTR)
            omega
          have hTA : adjPairs G T A = 0 := by rw [adjPairs_comm]; exact hAT
          have hTT : adjPairs G T T = 0 :=
            adjPairs_self_eq_zero_of_indep G fun x hx y hy hxy =>
              G.ne_of_adj hxy (Finset.card_le_one.mp (by omega : T.card ≤ 1) x hx y hy)
          omega
        have hcard_AT : (A ∪ T).card = h := by
          rw [Finset.card_union_of_disjoint hdisj_AT, hTcard]; omega
        have := h_finset_dense (A ∪ T) hcard_AT
        rw [hzero] at this; simp at this
      · have hr2' : 2 ≤ r := by omega
        have hF_ne : (R.powersetCard k1).Nonempty := by
          rw [← Finset.card_pos, Finset.card_powersetCard]
          exact Nat.choose_pos hk1_le_r
        have hsum_gt : (R.powersetCard k1).card * n ^ 2 <
            ∑ T ∈ R.powersetCard k1, (50 * (G.induce ((A ∪ T : Finset V) : Set V)).edgeSet.ncard) := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_lt_sum_of_nonempty hF_ne fun T hT => ?_
          have hTR := (Finset.mem_powersetCard.mp hT).1
          have hTcard := (Finset.mem_powersetCard.mp hT).2
          have hdisj_AT : Disjoint A T := Disjoint.mono_right hTR hdisj_AR
          refine h_finset_dense (A ∪ T) ?_
          rw [Finset.card_union_of_disjoint hdisj_AT, hTcard]; omega
        have hedg_eq : ∀ T ∈ R.powersetCard k1,
            50 * (G.induce ((A ∪ T : Finset V) : Set V)).edgeSet.ncard = 25 * adjPairs G T T := by
          intro T hT
          have hTR := (Finset.mem_powersetCard.mp hT).1
          have hdisj_AT : Disjoint A T := Disjoint.mono_right hTR hdisj_AR
          have h2 := two_mul_induce_edgeSet_ncard G (A ∪ T)
          rw [adjPairs_union_left G hdisj_AT, adjPairs_union_right G hdisj_AT,
            adjPairs_union_right G hdisj_AT] at h2
          have hAA : adjPairs G A A = 0 := adjPairs_self_eq_zero_of_indep G hA_indep
          have hAT : adjPairs G A T = 0 := by
            unfold adjPairs at hAR_zero ⊢
            have : ∑ x ∈ A, (T.filter (G.Adj x)).card ≤ ∑ x ∈ A, (R.filter (G.Adj x)).card :=
              Finset.sum_le_sum fun x _ => Finset.card_le_card (Finset.filter_subset_filter _ hTR)
            omega
          have hTA : adjPairs G T A = 0 := by rw [adjPairs_comm]; exact hAT
          omega
        have hsum_rew :
            ∑ T ∈ R.powersetCard k1, (50 * (G.induce ((A ∪ T : Finset V) : Set V)).edgeSet.ncard) =
              25 * ∑ T ∈ R.powersetCard k1, adjPairs G T T := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl hedg_eq
        rw [hsum_rew] at hsum_gt
        have hpos_rr : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
        have hmul_gt : r * (r - 1) * ((R.powersetCard k1).card * n ^ 2) <
            r * (r - 1) * (25 * ∑ T ∈ R.powersetCard k1, adjPairs G T T) :=
          Nat.mul_lt_mul_of_pos_left hsum_gt hpos_rr
        have hdc := sum_powersetCard_adjPairs G R k1 hk1_le_r hr2'
        change R.card * (R.card - 1) * ∑ T ∈ R.powersetCard k1, adjPairs G T T =
            k1 * (k1 - 1) * R.card.choose k1 * adjPairs G R R at hdc
        have hmul_gt' : r.choose k1 * (r * (r - 1) * n ^ 2) <
            r.choose k1 * (25 * k1 * (k1 - 1) * adjPairs G R R) := by
          rw [Finset.card_powersetCard] at hmul_gt
          have hleft : r.choose k1 * (r * (r - 1) * n ^ 2) = r * (r - 1) * (r.choose k1 * n ^ 2) := by ring
          have hright : r.choose k1 * (25 * k1 * (k1 - 1) * adjPairs G R R) =
              25 * (k1 * (k1 - 1) * r.choose k1 * adjPairs G R R) := by ring
          rw [hleft, hright, ← hdc]
          linarith only [hmul_gt]
        exact Nat.lt_of_mul_lt_mul_left hmul_gt'
    have hc1m : 2 * (r - 1) * n ^ 2 < 25 * r * k1 * (k1 - 1) := by
      have hman : 2 * adjPairs G R R ≤ r ^ 2 := mantel_adjPairs G h_tf R
      have h1 : 2 * (r * (r - 1) * n ^ 2) < 25 * k1 * (k1 - 1) * (2 * adjPairs G R R) := by
        linarith only [h1_scaled]
      have h2 : 25 * k1 * (k1 - 1) * (2 * adjPairs G R R) ≤ 25 * k1 * (k1 - 1) * r ^ 2 :=
        Nat.mul_le_mul_left _ hman
      have hlt : r * (2 * (r - 1) * n ^ 2) < r * (25 * r * k1 * (k1 - 1)) := by
        calc
          r * (2 * (r - 1) * n ^ 2) = 2 * (r * (r - 1) * n ^ 2) := by ring
          _ < 25 * k1 * (k1 - 1) * r ^ 2 := lt_of_lt_of_le h1 h2
          _ = r * (25 * r * k1 * (k1 - 1)) := by ring
      exact Nat.lt_of_mul_lt_mul_left hlt
    have hc1d : (r - 1) * n ^ 2 < 25 * a * k1 * (k1 - 1) := by
      have hub : adjPairs G R R ≤ r * a := h_adjPairs_ub R R
      have h1 : r * ((r - 1) * n ^ 2) < 25 * k1 * (k1 - 1) * adjPairs G R R := by
        linarith only [h1_scaled]
      have h2 : 25 * k1 * (k1 - 1) * adjPairs G R R ≤ 25 * k1 * (k1 - 1) * (r * a) :=
        Nat.mul_le_mul_left _ hub
      have hlt : r * ((r - 1) * n ^ 2) < r * (25 * a * k1 * (k1 - 1)) := by
        calc
          r * ((r - 1) * n ^ 2) < 25 * k1 * (k1 - 1) * (r * a) := lt_of_lt_of_le h1 h2
          _ = r * (25 * a * k1 * (k1 - 1)) := by ring
      exact Nat.lt_of_mul_lt_mul_left hlt
    -- ¬c2
    set U := (Finset.univ : Finset V) \ B
    set u := U.card
    set k2 := h - b
    have hu_eq : u = n - b := by
      change (Finset.univ \ B).card = n - b
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ]
    have hu_ge : h + 1 ≤ u := by omega
    have hu2 : 2 ≤ u := by omega
    have hk2_pos : 1 ≤ k2 := by omega
    have hk2_le_u : k2 ≤ u := by omega
    have hdisj_BU : Disjoint B U := Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx
    have hc2 : u * (u - 1) * n ^ 2 <
        25 * a * k2 * ((u - b) * (k2 - 1) + 2 * b * (u - 1)) := by
      have hF_ne : (U.powersetCard k2).Nonempty := by
        rw [← Finset.card_pos, Finset.card_powersetCard]
        exact Nat.choose_pos hk2_le_u
      have hsum_gt : (U.powersetCard k2).card * n ^ 2 <
          ∑ T ∈ U.powersetCard k2, (50 * (G.induce ((B ∪ T : Finset V) : Set V)).edgeSet.ncard) := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_lt_sum_of_nonempty hF_ne fun T hT => ?_
        have hTU := (Finset.mem_powersetCard.mp hT).1
        have hTcard := (Finset.mem_powersetCard.mp hT).2
        have hdisj_BT : Disjoint B T := Disjoint.mono_right hTU hdisj_BU
        refine h_finset_dense (B ∪ T) ?_
        rw [Finset.card_union_of_disjoint hdisj_BT, hTcard]; omega
      have hedg_eq : ∀ T ∈ U.powersetCard k2,
          50 * (G.induce ((B ∪ T : Finset V) : Set V)).edgeSet.ncard =
            50 * (∑ y ∈ T, (B.filter (G.Adj y)).card) + 25 * adjPairs G T T := by
        intro T hT
        have hTU := (Finset.mem_powersetCard.mp hT).1
        have hdisj_BT : Disjoint B T := Disjoint.mono_right hTU hdisj_BU
        have h2 := two_mul_induce_edgeSet_ncard G (B ∪ T)
        rw [adjPairs_union_left G hdisj_BT, adjPairs_union_right G hdisj_BT,
          adjPairs_union_right G hdisj_BT] at h2
        have hBB : adjPairs G B B = 0 := adjPairs_self_eq_zero_of_indep G hB_indep
        have hBT : adjPairs G B T = adjPairs G T B := adjPairs_comm G B T
        have hTB : adjPairs G T B = ∑ y ∈ T, (B.filter (G.Adj y)).card := rfl
        omega
      have hsum_rew :
          ∑ T ∈ U.powersetCard k2, (50 * (G.induce ((B ∪ T : Finset V) : Set V)).edgeSet.ncard) =
            50 * (∑ T ∈ U.powersetCard k2, ∑ y ∈ T, (B.filter (G.Adj y)).card) +
              25 * ∑ T ∈ U.powersetCard k2, adjPairs G T T := by
        calc
          ∑ T ∈ U.powersetCard k2, (50 * (G.induce ((B ∪ T : Finset V) : Set V)).edgeSet.ncard)
            = ∑ T ∈ U.powersetCard k2,
                (50 * (∑ y ∈ T, (B.filter (G.Adj y)).card) + 25 * adjPairs G T T) :=
                Finset.sum_congr rfl hedg_eq
          _ = (∑ T ∈ U.powersetCard k2, 50 * (∑ y ∈ T, (B.filter (G.Adj y)).card)) +
                ∑ T ∈ U.powersetCard k2, 25 * adjPairs G T T := Finset.sum_add_distrib
          _ = 50 * (∑ T ∈ U.powersetCard k2, ∑ y ∈ T, (B.filter (G.Adj y)).card) +
                25 * ∑ T ∈ U.powersetCard k2, adjPairs G T T := by
                rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [hsum_rew] at hsum_gt
      have hpos_uu : 0 < u * (u - 1) := Nat.mul_pos (by omega) (by omega)
      have hmul_gt : u * (u - 1) * ((U.powersetCard k2).card * n ^ 2) <
          u * (u - 1) * (50 * (∑ T ∈ U.powersetCard k2, ∑ y ∈ T, (B.filter (G.Adj y)).card) +
            25 * ∑ T ∈ U.powersetCard k2, adjPairs G T T) :=
        Nat.mul_lt_mul_of_pos_left hsum_gt hpos_uu
      have hdc1 := sum_powersetCard_linear U k2 hk2_pos hk2_le_u (fun y => (B.filter (G.Adj y)).card)
      have hdc2 := sum_powersetCard_adjPairs G U k2 hk2_le_u hu2
      change u * ∑ T ∈ U.powersetCard k2, ∑ y ∈ T, (B.filter (G.Adj y)).card =
          k2 * u.choose k2 * adjPairs G U B at hdc1
      change u * (u - 1) * ∑ T ∈ U.powersetCard k2, adjPairs G T T =
          k2 * (k2 - 1) * u.choose k2 * adjPairs G U U at hdc2
      set X := adjPairs G U B
      have hX_le : X ≤ b * a := by
        calc
          adjPairs G U B = adjPairs G B U := adjPairs_comm G U B
          _ ≤ B.card * a := h_adjPairs_ub B U
      have hUU_X_le : adjPairs G U U + X ≤ u * a := by
        have hdisj_UB : Disjoint U B := hdisj_BU.symm
        change adjPairs G U U + adjPairs G U B ≤ U.card * a
        rw [← adjPairs_union_right G hdisj_UB]
        exact h_adjPairs_ub U (U ∪ B)
      have hlin_ub : 2 * (u - 1) * X + (k2 - 1) * adjPairs G U U ≤
          a * ((u - b) * (k2 - 1) + 2 * b * (u - 1)) :=
        helper_lin_ub u b k2 a X (adjPairs G U U) (by omega) hk2_pos (by omega) hk2_le_u hX_le hUU_X_le
      have hrhs_eq : u * (u - 1) * (50 * (∑ T ∈ U.powersetCard k2, ∑ y ∈ T, (B.filter (G.Adj y)).card) +
            25 * ∑ T ∈ U.powersetCard k2, adjPairs G T T) =
          u.choose k2 * (25 * k2 * (2 * (u - 1) * X + (k2 - 1) * adjPairs G U U)) := by
        calc
          u * (u - 1) * (50 * (∑ T ∈ U.powersetCard k2, ∑ y ∈ T, (B.filter (G.Adj y)).card) +
              25 * ∑ T ∈ U.powersetCard k2, adjPairs G T T)
            = 50 * (u - 1) * (u * ∑ T ∈ U.powersetCard k2, ∑ y ∈ T, (B.filter (G.Adj y)).card) +
                25 * (u * (u - 1) * ∑ T ∈ U.powersetCard k2, adjPairs G T T) := by ring
          _ = 50 * (u - 1) * (k2 * u.choose k2 * X) +
                25 * (k2 * (k2 - 1) * u.choose k2 * adjPairs G U U) := by rw [hdc1, hdc2]
          _ = u.choose k2 * (25 * k2 * (2 * (u - 1) * X + (k2 - 1) * adjPairs G U U)) := by ring
      rw [hrhs_eq, Finset.card_powersetCard] at hmul_gt
      have hlt' : u.choose k2 * (u * (u - 1) * n ^ 2) <
          u.choose k2 * (25 * k2 * (2 * (u - 1) * X + (k2 - 1) * adjPairs G U U)) := by
        change u * (u - 1) * (U.card.choose k2 * n ^ 2) < _ at hmul_gt
        have hl : u.choose k2 * (u * (u - 1) * n ^ 2) = u * (u - 1) * (U.card.choose k2 * n ^ 2) := by
          change u.choose k2 * (u * (u - 1) * n ^ 2) = u * (u - 1) * (u.choose k2 * n ^ 2)
          ring
        linarith only [hmul_gt, hl]
      have hlt'' : u * (u - 1) * n ^ 2 <
          25 * k2 * (2 * (u - 1) * X + (k2 - 1) * adjPairs G U U) :=
        Nat.lt_of_mul_lt_mul_left hlt'
      calc
        u * (u - 1) * n ^ 2 < 25 * k2 * (2 * (u - 1) * X + (k2 - 1) * adjPairs G U U) := hlt''
        _ ≤ 25 * k2 * (a * ((u - b) * (k2 - 1) + 2 * b * (u - 1))) :=
            Nat.mul_le_mul_left _ hlin_ub
        _ = 25 * a * k2 * ((u - b) * (k2 - 1) + 2 * b * (u - 1)) := by ring
    have hr_eq : r = n - 1 - a - b := by omega
    have hu2b : n - b - b = n - 2 * b := by omega
    have hc1m' : 2 * (n - 1 - a - b - 1) * n ^ 2 <
        25 * (n - 1 - a - b) * (n / 2 - a) * (n / 2 - a - 1) := by
      simpa [hr_eq, k1, h] using hc1m
    have hc1d' : (n - 1 - a - b - 1) * n ^ 2 < 25 * a * (n / 2 - a) * (n / 2 - a - 1) := by
      simpa [hr_eq, k1, h] using hc1d
    have hc2' : (n - b) * (n - b - 1) * n ^ 2 <
        25 * a * (n / 2 - b) * ((n - 2 * b) * (n / 2 - b - 1) + 2 * b * (n - b - 1)) := by
      simpa [hu_eq, hu2b, k2, h] using hc2
    obtain ⟨ha_low, ha_high⟩ := four_else_bounds n a b hn4 ha_lt hb_lt hc0 hc1m'
    by_cases hb17 : 17 * n ≤ 50 * b
    · exact part2_contradiction n a b hn4 hb_lt ha_high hb17 hc2'
    · have hb17' : 50 * b < 17 * n := by omega
      exact part1_contradiction n a b hn4 ha_lt ha_low ha_high hb17' hc0 hc1d' hc2'


def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.CliqueFree 3 →
    Even (Fintype.card V) →
    (∀ R : Finset V, R.card < Fintype.card V →
      ∃ S : Finset V, S ⊆ R ∧ 2 * S.card + 1 ≥ R.card ∧
        50 * (G.induce (S : Set V)).edgeSet.ncard ≤ R.card ^ 2) →
    (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    (∀ v : V, (∀ x : V, (G.neighborFinset x).card ≤ (G.neighborFinset v).card) →
      ∃ c : Fin 5 → V, c 0 = v ∧ Function.Injective c ∧
        ∀ i : Fin 5, G.Adj (c i) (c (i + 1))) →
    (∃ v : V, (∀ x : V, (G.neighborFinset v).card ≤ (G.neighborFinset x).card) ∧
      ∃ c : Fin 5 → V, (∀ i : Fin 5, c i ∈ Finset.univ \ G.neighborFinset v) ∧
        Function.Injective c ∧ ∀ i : Fin 5, G.Adj (c i) (c (i + 1))) →
    False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.CliqueFree 3 →
    Even (Fintype.card V) →
    (∀ R : Finset V, R.card < Fintype.card V →
      ∃ S : Finset V, S ⊆ R ∧ 2 * S.card + 1 ≥ R.card ∧
        50 * (G.induce (S : Set V)).edgeSet.ncard ≤ R.card ^ 2) →
    (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    (∀ v : V, (∀ x : V, (G.neighborFinset x).card ≤ (G.neighborFinset v).card) →
      ∃ c : Fin 5 → V, c 0 = v ∧ Function.Injective c ∧
        ∀ i : Fin 5, G.Adj (c i) (c (i + 1))) →
    (∀ v : V, (∀ x : V, (G.neighborFinset v).card ≤ (G.neighborFinset x).card) →
      ∀ c : Fin 5 → V, (∀ i : Fin 5, c i ∈ Finset.univ \ G.neighborFinset v) →
        Function.Injective c → ¬ ∀ i : Fin 5, G.Adj (c i) (c (i + 1))) →
    False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R4.H2 := by
  intro h1 h2 V _ G hcf3 heven hsub hdiam halpha hexp hdeg hdense
  have hmax_c5 : ∀ v : V, (∀ x : V, (G.neighborFinset x).card ≤ (G.neighborFinset v).card) →
      ∃ c : Fin 5 → V, c 0 = v ∧ Function.Injective c ∧
        ∀ i : Fin 5, G.Adj (c i) (c (i + 1)) :=
    fun v hv => max_deg_has_five_cycle V G hcf3 hdense v hv
  by_cases h5 : ∃ v : V, (∀ x : V, (G.neighborFinset v).card ≤ (G.neighborFinset x).card) ∧
      ∃ c : Fin 5 → V, (∀ i : Fin 5, c i ∈ Finset.univ \ G.neighborFinset v) ∧
        Function.Injective c ∧ ∀ i : Fin 5, G.Adj (c i) (c (i + 1))
  · exact h1 V G hcf3 heven hsub hdiam halpha hexp hdeg hdense hmax_c5 h5
  · refine h2 V G hcf3 heven hsub hdiam halpha hexp hdeg hdense hmax_c5 ?_
    intro v hv c hc hinj hadj
    exact h5 ⟨v, hv, c, hc, hinj, hadj⟩

end OMA.R_Erdos128_erdos_128_R4_H2_R7
