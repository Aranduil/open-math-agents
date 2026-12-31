import OMAReductions.R_opg_behzads_conjecture_R2_H2_R2_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option

/-
Proof of `opg-behzads-conjecture.R2.H2.R2.H1.R1.H1`.
Author: Xavier Butler (with AI research assistance).

Proves the Behzad-Vizing Total Coloring Conjecture for all finite simple graphs `G`
with `|V| <= 10` and `G.maxDegree = 6` (Yap-Wang-Zhang 1989): every such graph admits
a proper 8-total coloring.

Architecture:
1. Generalized Vizing-Fournier edge-coloring engine (`edgeColor_of_indep_maxDeg`): any finite
   simple graph `H` with `forall v, H.degree v <= k` whose degree-`k` vertices form an
   independent set is `k`-edge-colorable, proved via Vizing fans and 2-color Kempe swaps.
2. Total-coloring peeling lemmas (`totalColor_of_zero_peel`, `totalColor_of_one_peel`,
   `totalColor_of_two_peel`), reduction to maximal `Delta <= 6` graphs with no isolated
   vertices, and strong induction on `|V|`.
3. Elementary partial-involution matching lemmas on `<= 8` vertices (`matching_of_deg_sum`,
   `matching_cover_of_deg_ge_card`, `cover_six_of_deg_four`, `pm8_one_low`,
   `perfect_matching_8`, `cover_five_of_deg_three`) using direct augmenting swaps.
4. Structural case analysis for `n = 9` (`|L| in {0, 1, 2, 3}`) and `n = 10`
   (`|L| in {0, 1, 2, 3, 4}`), assembling the final theorem.
-/

namespace BehzadDelta6

open OMA.S_opg_behzads_conjecture

/- ============================================================================
   Section 1: Generalized Vizing-Fournier Edge-Coloring Engine
   ============================================================================ -/

/-- A partial proper `k`-edge-coloring of `H`, represented symmetrically on vertex pairs. -/
private structure PartialEdgeColoring {W : Type} (H : SimpleGraph W) (k : ℕ) where
  col : W → W → Option (Fin k)
  symm : ∀ u v, col u v = col v u
  support : ∀ u v a, col u v = some a → H.Adj u v
  proper : ∀ u v w a, col u v = some a → col u w = some a → v = w

namespace PartialEdgeColoring

variable {W : Type} {H : SimpleGraph W} {k : ℕ}

private def freeAt (c : PartialEdgeColoring H k) (v : W) (a : Fin k) : Prop :=
  ∀ w : W, c.col v w ≠ some a

private def empty (H : SimpleGraph W) (k : ℕ) : PartialEdgeColoring H k where
  col _ _ := none
  symm _ _ := rfl
  support _ _ _ h := by cases h
  proper _ _ _ _ h := by cases h

private lemma ne_of_col_eq_some (c : PartialEdgeColoring H k) {u v : W} {a : Fin k}
    (h : c.col u v = some a) : u ≠ v :=
  (c.support u v a h).ne

private lemma exists_free_of_deg_lt [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (c : PartialEdgeColoring H k) {v : W} (hdeg : H.degree v < k) :
    ∃ a : Fin k, c.freeAt v a := by
  classical
  let used : Finset (Fin k) :=
    (H.neighborFinset v).biUnion fun w => (c.col v w).toFinset
  have hcard : used.card ≤ H.degree v := by
    calc used.card
        ≤ ∑ w ∈ H.neighborFinset v, ((c.col v w).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ H.neighborFinset v, 1 := by
          apply Finset.sum_le_sum
          intro w _
          cases c.col v w <;> simp
      _ = H.degree v := by simp [SimpleGraph.card_neighborFinset_eq_degree]
  have hlt : used.card < Fintype.card (Fin k) := by
    rw [Fintype.card_fin]; exact lt_of_le_of_lt hcard hdeg
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨a, fun w hw => ha ?_⟩
  simp only [used, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset, Option.mem_toFinset]
  exact ⟨w, c.support v w a hw, hw⟩

private lemma exists_free_of_uncolored [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (c : PartialEdgeColoring H k) {v u : W} (hdeg : H.degree v ≤ k)
    (hadj : H.Adj v u) (hnone : c.col v u = none) :
    ∃ a : Fin k, c.freeAt v a := by
  classical
  let used : Finset (Fin k) :=
    ((H.neighborFinset v).erase u).biUnion fun w => (c.col v w).toFinset
  have hu : u ∈ H.neighborFinset v := (SimpleGraph.mem_neighborFinset H v u).2 hadj
  have hcard : used.card ≤ H.degree v - 1 := by
    calc used.card
        ≤ ∑ w ∈ (H.neighborFinset v).erase u, ((c.col v w).toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ (H.neighborFinset v).erase u, 1 := by
          apply Finset.sum_le_sum
          intro w _
          cases c.col v w <;> simp
      _ = ((H.neighborFinset v).erase u).card := by simp
      _ = H.degree v - 1 := by
          rw [Finset.card_erase_of_mem hu, SimpleGraph.card_neighborFinset_eq_degree]
  have hpos : 0 < H.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.2 ⟨u, hu⟩
  have hlt : used.card < Fintype.card (Fin k) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨a, fun w hw => ha ?_⟩
  have hwu : w ≠ u := by
    intro h; subst h; rw [hnone] at hw; cases hw
  simp only [used, Finset.mem_biUnion, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
    Option.mem_toFinset]
  exact ⟨w, ⟨hwu, c.support v w a hw⟩, hw⟩

/-- The `(α, β)`-colored subgraph of `c`. -/
private def abGraph (c : PartialEdgeColoring H k) (α β : Fin k) : SimpleGraph W where
  Adj x y := c.col x y = some α ∨ c.col x y = some β
  symm := ⟨fun x y h => by rwa [c.symm y x]⟩
  loopless := ⟨fun x h => by
    rcases h with h | h <;> exact (c.ne_of_col_eq_some h) rfl⟩

private lemma abGraph_degree_le_two [Fintype W] [DecidableEq W]
    (c : PartialEdgeColoring H k) (α β : Fin k) [DecidableRel (c.abGraph α β).Adj] (v : W) :
    (c.abGraph α β).degree v ≤ 2 := by
  classical
  have hsub : (c.abGraph α β).neighborFinset v ⊆
      (Finset.univ.filter fun w => c.col v w = some α) ∪
      (Finset.univ.filter fun w => c.col v w = some β) := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    simp only [abGraph, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw
  have hcard1 : (Finset.univ.filter fun w => c.col v w = some α).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact c.proper v x y α hx hy
  have hcard2 : (Finset.univ.filter fun w => c.col v w = some β).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact c.proper v x y β hx hy
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))

private lemma abGraph_degree_le_one_of_free_left [Fintype W] [DecidableEq W]
    (c : PartialEdgeColoring H k) {α β : Fin k} [DecidableRel (c.abGraph α β).Adj]
    {v : W} (hf : c.freeAt v α) :
    (c.abGraph α β).degree v ≤ 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one]
  intro x hx y hy
  rw [SimpleGraph.mem_neighborFinset] at hx hy
  rcases hx with hx | hx
  · exact absurd hx (hf x)
  · rcases hy with hy | hy
    · exact absurd hy (hf y)
    · exact c.proper v x y β hx hy

private lemma abGraph_degree_le_one_of_free_right [Fintype W] [DecidableEq W]
    (c : PartialEdgeColoring H k) {α β : Fin k} [DecidableRel (c.abGraph α β).Adj]
    {v : W} (hf : c.freeAt v β) :
    (c.abGraph α β).degree v ≤ 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one]
  intro x hx y hy
  rw [SimpleGraph.mem_neighborFinset] at hx hy
  rcases hx with hx | hx
  · rcases hy with hy | hy
    · exact c.proper v x y α hx hy
    · exact absurd hy (hf y)
  · exact absurd hx (hf x)

/-- In a graph of max degree `<= 2`, no connected component has three distinct vertices of
    degree `<= 1`. -/
private lemma not_three_deg_le_one_in_component [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hdeg2 : ∀ v : W, G.degree v ≤ 2)
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hda : G.degree a ≤ 1) (hdb : G.degree b ≤ 1) (hdc : G.degree c ≤ 1)
    (hrb : G.Reachable a b) (hrc : G.Reachable a c) : False := by
  have adj_eq_of_deg1 : ∀ {x y z : W}, G.degree x ≤ 1 → G.Adj x y → G.Adj x z → y = z := by
    intro x y z hd hxy hxz
    have hcard : (G.neighborFinset x).card ≤ 1 := by
      rwa [SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_one.1 hcard y
      ((SimpleGraph.mem_neighborFinset G x y).2 hxy) z
      ((SimpleGraph.mem_neighborFinset G x z).2 hxz)
  have adj_eq_of_deg2 : ∀ {x y z w : W}, G.Adj x y → G.Adj x z → G.Adj x w →
      y ≠ z → y ≠ w → z = w := by
    intro x y z w hxy hxz hxw hyz hyw
    by_contra hzw
    have hsub : ({y, z, w} : Finset W) ⊆ G.neighborFinset x := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [SimpleGraph.mem_neighborFinset]
      rcases ht with rfl | rfl | rfl <;> assumption
    have h3 : ({y, z, w} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hzw]
      · simp [hyz, hyw]
    have hle := Finset.card_le_card hsub
    rw [h3, SimpleGraph.card_neighborFinset_eq_degree] at hle
    exact absurd (le_trans hle (hdeg2 x)) (by decide)
  obtain ⟨p, hp⟩ := hrb.exists_isPath
  obtain ⟨q, hq⟩ := hrc.exists_isPath
  have hpref : ∀ i, i ≤ p.length → i ≤ q.length → p.getVert i = q.getVert i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hip hiq
      match i with
      | 0 => simp [SimpleGraph.Walk.getVert_zero]
      | 1 =>
        have hp01 : G.Adj a (p.getVert 1) := by
          have := p.adj_getVert_succ (i := 0) (by omega)
          simpa [SimpleGraph.Walk.getVert_zero] using this
        have hq01 : G.Adj a (q.getVert 1) := by
          have := q.adj_getVert_succ (i := 0) (by omega)
          simpa [SimpleGraph.Walk.getVert_zero] using this
        exact adj_eq_of_deg1 hda hp01 hq01
      | j + 2 =>
        have hj : p.getVert j = q.getVert j := ih j (by omega) (by omega) (by omega)
        have hj1 : p.getVert (j + 1) = q.getVert (j + 1) :=
          ih (j + 1) (by omega) (by omega) (by omega)
        have hadj_prev : G.Adj (p.getVert (j + 1)) (p.getVert j) :=
          (p.adj_getVert_succ (i := j) (by omega)).symm
        have hadj_p : G.Adj (p.getVert (j + 1)) (p.getVert (j + 2)) :=
          p.adj_getVert_succ (i := j + 1) (by omega)
        have hadj_q : G.Adj (p.getVert (j + 1)) (q.getVert (j + 2)) := by
          rw [hj1]; exact q.adj_getVert_succ (i := j + 1) (by omega)
        have hne_p : p.getVert j ≠ p.getVert (j + 2) := by
          intro heq
          have hnodup := hp.support_nodup
          have h1 : p.getVert j = p.support[j]'(by simp; omega) :=
            SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)
          have h2 : p.getVert (j + 2) = p.support[j + 2]'(by simp; omega) :=
            SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)
          have hinj := hnodup.getElem_inj_iff.1 (h1.symm.trans (heq.trans h2))
          omega
        have hne_q : p.getVert j ≠ q.getVert (j + 2) := by
          rw [hj]
          intro heq
          have hnodup := hq.support_nodup
          have h1 : q.getVert j = q.support[j]'(by simp; omega) :=
            SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)
          have h2 : q.getVert (j + 2) = q.support[j + 2]'(by simp; omega) :=
            SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)
          have hinj := hnodup.getElem_inj_iff.1 (h1.symm.trans (heq.trans h2))
          omega
        exact adj_eq_of_deg2 hadj_prev hadj_p hadj_q hne_p hne_q
  rcases lt_trichotomy p.length q.length with hlt | heq | hgt
  · have hppos : 0 < p.length := by
      by_contra h0
      have hp0 : p.length = 0 := by omega
      have : a = b := by
        calc a = p.getVert 0 := (SimpleGraph.Walk.getVert_zero p).symm
          _ = p.getVert p.length := by rw [hp0]
          _ = b := p.getVert_length
      exact hab this
    have hb : q.getVert p.length = b := by
      calc q.getVert p.length = p.getVert p.length := (hpref p.length le_rfl (le_of_lt hlt)).symm
        _ = b := p.getVert_length
    have hadj1 : G.Adj b (q.getVert (p.length - 1)) := by
      have h1 := q.adj_getVert_succ (i := p.length - 1) (by omega)
      have heq1 : p.length - 1 + 1 = p.length := by omega
      rw [heq1, hb] at h1
      exact h1.symm
    have hadj2 : G.Adj b (q.getVert (p.length + 1)) := by
      have h2 := q.adj_getVert_succ (i := p.length) (by omega)
      rwa [hb] at h2
    have hne : q.getVert (p.length - 1) ≠ q.getVert (p.length + 1) := by
      intro h
      have hnodup := hq.support_nodup
      have h1 : q.getVert (p.length - 1) = q.support[p.length - 1]'(by simp; omega) :=
        SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)
      have h2 : q.getVert (p.length + 1) = q.support[p.length + 1]'(by simp; omega) :=
        SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)
      have hinj := hnodup.getElem_inj_iff.1 (h1.symm.trans (h.trans h2))
      omega
    exact hne (adj_eq_of_deg1 hdb hadj1 hadj2)
  · have : b = c := by
      calc b = p.getVert p.length := p.getVert_length.symm
        _ = q.getVert p.length := hpref p.length le_rfl (by omega)
        _ = q.getVert q.length := by rw [heq]
        _ = c := q.getVert_length
    exact hbc this
  · have hqpos : 0 < q.length := by
      by_contra h0
      have hq0 : q.length = 0 := by omega
      have : a = c := by
        calc a = q.getVert 0 := (SimpleGraph.Walk.getVert_zero q).symm
          _ = q.getVert q.length := by rw [hq0]
          _ = c := q.getVert_length
      exact hac this
    have hc : p.getVert q.length = c := by
      calc p.getVert q.length = q.getVert q.length := hpref q.length (le_of_lt hgt) le_rfl
        _ = c := q.getVert_length
    have hadj1 : G.Adj c (p.getVert (q.length - 1)) := by
      have h1 := p.adj_getVert_succ (i := q.length - 1) (by omega)
      have heq1 : q.length - 1 + 1 = q.length := by omega
      rw [heq1, hc] at h1
      exact h1.symm
    have hadj2 : G.Adj c (p.getVert (q.length + 1)) := by
      have h2 := p.adj_getVert_succ (i := q.length) (by omega)
      rwa [hc] at h2
    have hne : p.getVert (q.length - 1) ≠ p.getVert (q.length + 1) := by
      intro h
      have hnodup := hp.support_nodup
      have h1 : p.getVert (q.length - 1) = p.support[q.length - 1]'(by simp; omega) :=
        SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)
      have h2 : p.getVert (q.length + 1) = p.support[q.length + 1]'(by simp; omega) :=
        SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)
      have hinj := hnodup.getElem_inj_iff.1 (h1.symm.trans (h.trans h2))
      omega
    exact hne (adj_eq_of_deg1 hdc hadj1 hadj2)

/-- Swap colors `α` and `β` on the `(α, β)`-component of `u`. -/
private noncomputable def kempeSwap (c : PartialEdgeColoring H k) (α β : Fin k) (u : W) :
    PartialEdgeColoring H k := by
  classical
  let K : W → Prop := fun x => (c.abGraph α β).Reachable u x
  let f : W → W → Option (Fin k) := fun x y =>
    if K x then
      if c.col x y = some α then some β
      else if c.col x y = some β then some α
      else c.col x y
    else c.col x y
  refine
    { col := f
      symm := fun x y => ?_
      support := fun x y γ h => ?_
      proper := fun x y z γ hy hz => ?_ }
  · dsimp only [f]
    have hxy : c.col x y = c.col y x := c.symm x y
    by_cases hα : c.col x y = some α
    · have hreach : K x ↔ K y := by
        constructor <;> intro hr
        · exact hr.trans (SimpleGraph.Adj.reachable (Or.inl hα))
        · exact hr.trans (SimpleGraph.Adj.reachable (Or.inl (hxy ▸ hα)))
      have hα' : c.col y x = some α := hxy ▸ hα
      by_cases hKx : K x
      · have hKy : K y := hreach.1 hKx
        simp [hKx, hKy, hα, hα']
      · have hKy : ¬ K y := fun h => hKx (hreach.2 h)
        simp [hKx, hKy, hxy]
    · by_cases hβ : c.col x y = some β
      · have hreach : K x ↔ K y := by
          constructor <;> intro hr
          · exact hr.trans (SimpleGraph.Adj.reachable (Or.inr hβ))
          · exact hr.trans (SimpleGraph.Adj.reachable (Or.inr (hxy ▸ hβ)))
        have hβ' : c.col y x = some β := hxy ▸ hβ
        have hα' : c.col y x ≠ some α := hxy ▸ hα
        by_cases hKx : K x
        · have hKy : K y := hreach.1 hKx
          simp [hKx, hKy, hβ, hβ']
        · have hKy : ¬ K y := fun h => hKx (hreach.2 h)
          simp [hKx, hKy, hxy]
      · have hα' : c.col y x ≠ some α := hxy ▸ hα
        have hβ' : c.col y x ≠ some β := hxy ▸ hβ
        by_cases hKx : K x <;> by_cases hKy : K y <;>
          simp [hKx, hKy, hα', hβ', hxy]
  · dsimp only [f] at h
    split_ifs at h with hKx hα hβ
    · exact c.support x y α hα
    · exact c.support x y β hβ
    · exact c.support x y γ h
    · exact c.support x y γ h
  · dsimp only [f] at hy hz
    by_cases hKx : K x
    · simp only [hKx, ↓reduceIte] at hy hz
      split_ifs at hy with hyα hyβ <;> split_ifs at hz with hzα hzβ
      · exact c.proper x y z α hyα hzα
      · cases hy; cases hz; exact absurd hzβ hzα
      · cases hy; exact absurd hz hzβ
      · cases hy; cases hz; exact absurd hyβ hyα
      · exact c.proper x y z β hyβ hzβ
      · cases hy; exact absurd hz hzα
      · cases hz; exact absurd hy hyβ
      · cases hz; exact absurd hy hyα
      · exact c.proper x y z γ hy hz
    · simp only [hKx, ↓reduceIte] at hy hz
      exact c.proper x y z γ hy hz

private lemma kempeSwap_isSome (c : PartialEdgeColoring H k) (α β : Fin k) (u x y : W) :
    ((c.kempeSwap α β u).col x y).isSome = (c.col x y).isSome := by
  classical
  dsimp only [kempeSwap]
  split_ifs with hKx hα hβ
  · simp [hα]
  · simp [hβ]
  · rfl
  · rfl

private lemma kempeSwap_col_of_not_reach (c : PartialEdgeColoring H k) (α β : Fin k) (u x y : W)
    (h : ¬ (c.abGraph α β).Reachable u x) :
    (c.kempeSwap α β u).col x y = c.col x y := by
  classical
  dsimp only [kempeSwap]
  simp [h]

private lemma kempeSwap_col_of_ne (c : PartialEdgeColoring H k) (α β : Fin k) (u x y : W)
    {γ : Fin k} (hγ : c.col x y = some γ) (hα : γ ≠ α) (hβ : γ ≠ β) :
    (c.kempeSwap α β u).col x y = some γ := by
  classical
  dsimp only [kempeSwap]
  have h1 : c.col x y ≠ some α := by rw [hγ]; simp [hα]
  have h2 : c.col x y ≠ some β := by rw [hγ]; simp [hβ]
  split_ifs <;> simp [hγ]

private lemma kempeSwap_col_eq_some_beta (c : PartialEdgeColoring H k) (α β : Fin k) (u x y : W)
    (hreach : (c.abGraph α β).Reachable u x) (h : c.col x y = some β) (hαβ : α ≠ β) :
    (c.kempeSwap α β u).col x y = some α := by
  classical
  dsimp only [kempeSwap]
  rw [if_pos hreach, h, if_neg (by simp [hαβ.symm]), if_pos rfl]

private lemma kempeSwap_freeAt_of_reach (c : PartialEdgeColoring H k) (α β : Fin k) (u x : W)
    (hreach : (c.abGraph α β).Reachable u x) (hf : c.freeAt x α) :
    (c.kempeSwap α β u).freeAt x β := by
  classical
  intro w hw
  dsimp only [kempeSwap] at hw
  simp only [hreach, ↓reduceIte] at hw
  split_ifs at hw with hα hβ
  · exact hf w hα
  · cases hw; exact hf w hβ
  · exact hβ hw

private lemma kempeSwap_freeAt_of_reach_right (c : PartialEdgeColoring H k) (α β : Fin k) (u x : W)
    (hreach : (c.abGraph α β).Reachable u x) (hf : c.freeAt x β) (hαβ : α ≠ β) :
    (c.kempeSwap α β u).freeAt x α := by
  classical
  intro w hw
  dsimp only [kempeSwap] at hw
  simp only [hreach, ↓reduceIte] at hw
  split_ifs at hw with hα hβ
  · cases hw; exact hαβ rfl
  · exact hf w hβ
  · exact hα hw

private lemma kempeSwap_freeAt_of_not_reach (c : PartialEdgeColoring H k) (α β : Fin k) (u x : W)
    (h : ¬ (c.abGraph α β).Reachable u x) {γ : Fin k} (hf : c.freeAt x γ) :
    (c.kempeSwap α β u).freeAt x γ := by
  intro w hw
  rw [c.kempeSwap_col_of_not_reach α β u x w h] at hw
  exact hf w hw

private lemma kempeSwap_freeAt_of_ne (c : PartialEdgeColoring H k) (α β : Fin k) (u x : W)
    {γ : Fin k} (hf : c.freeAt x γ) (hα : γ ≠ α) (hβ : γ ≠ β) :
    (c.kempeSwap α β u).freeAt x γ := by
  classical
  intro w hw
  dsimp only [kempeSwap] at hw
  split_ifs at hw with hKx h1 h2
  · cases hw; exact hβ rfl
  · cases hw; exact hα rfl
  · exact hf w hw
  · exact hf w hw

/-- Color a single uncolored edge `{u, v}` with color `β` free at both endpoints. -/
private noncomputable def colorEdge (c : PartialEdgeColoring H k) (u v : W) (β : Fin k)
    (hadj : H.Adj u v) (hfu : c.freeAt u β) (hfv : c.freeAt v β) :
    PartialEdgeColoring H k := by
  classical
  let f : W → W → Option (Fin k) := fun x y =>
    if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then some β else c.col x y
  refine
    { col := f
      symm := fun x y => ?_
      support := fun x y γ h => ?_
      proper := fun x y z γ hy hz => ?_ }
  · dsimp only [f]
    by_cases h1 : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · have h2 : (y = u ∧ x = v) ∨ (y = v ∧ x = u) := by tauto
      simp [h1, h2]
    · have h2 : ¬ ((y = u ∧ x = v) ∨ (y = v ∧ x = u)) := by tauto
      simp [h1, h2, c.symm x y]
  · dsimp only [f] at h
    split_ifs at h with h1
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · exact c.support x y γ h
  · dsimp only [f] at hy hz
    split_ifs at hy with h1 <;> split_ifs at hz with h2
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
      · rfl
      · exact absurd h3 hadj.ne
      · exact absurd h3.symm hadj.ne
      · rfl
    · cases hy
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hz (hfu z)
      · exact absurd hz (hfv z)
    · cases hz
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hy (hfu y)
      · exact absurd hy (hfv y)
    · exact c.proper x y z γ hy hz

/-- Move color `γ` from `{u, y1}` to `{u, y0}`, leaving `{u, y1}` uncolored. -/
private noncomputable def rotateEdge (c : PartialEdgeColoring H k) (u y0 y1 : W) (γ : Fin k)
    (hadj0 : H.Adj u y0) (hcol1 : c.col u y1 = some γ) (hfy0 : c.freeAt y0 γ) :
    PartialEdgeColoring H k := by
  classical
  have hy01 : y0 ≠ y1 := by
    intro h; subst h; exact hfy0 u (by rwa [c.symm])
  have hu0 : u ≠ y0 := hadj0.ne
  have hu1 : u ≠ y1 := c.ne_of_col_eq_some hcol1
  let f : W → W → Option (Fin k) := fun x y =>
    if (x = u ∧ y = y0) ∨ (x = y0 ∧ y = u) then some γ
    else if (x = u ∧ y = y1) ∨ (x = y1 ∧ y = u) then none
    else c.col x y
  refine
    { col := f
      symm := fun x y => ?_
      support := fun x y a h => ?_
      proper := fun x y z a hy hz => ?_ }
  · dsimp only [f]
    by_cases h1 : (x = u ∧ y = y0) ∨ (x = y0 ∧ y = u)
    · have h1' : (y = u ∧ x = y0) ∨ (y = y0 ∧ x = u) := by tauto
      simp [h1, h1']
    · have h1' : ¬ ((y = u ∧ x = y0) ∨ (y = y0 ∧ x = u)) := by tauto
      by_cases h2 : (x = u ∧ y = y1) ∨ (x = y1 ∧ y = u)
      · have h2' : (y = u ∧ x = y1) ∨ (y = y1 ∧ x = u) := by tauto
        simp [h1, h1', h2, h2']
      · have h2' : ¬ ((y = u ∧ x = y1) ∨ (y = y1 ∧ x = u)) := by tauto
        simp [h1, h1', h2, h2', c.symm x y]
  · dsimp only [f] at h
    by_cases h1 : (x = u ∧ y = y0) ∨ (x = y0 ∧ y = u)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj0
      · exact hadj0.symm
    · rw [if_neg h1] at h
      by_cases h2 : (x = u ∧ y = y1) ∨ (x = y1 ∧ y = u)
      · rw [if_pos h2] at h; cases h
      · rw [if_neg h2] at h; exact c.support x y a h
  · dsimp only [f] at hy hz
    by_cases hy1 : (x = u ∧ y = y0) ∨ (x = y0 ∧ y = u)
    · rw [if_pos hy1] at hy
      have hγa : γ = a := Option.some.inj hy
      subst hγa
      by_cases hz1 : (x = u ∧ z = y0) ∨ (x = y0 ∧ z = u)
      · rcases hy1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz1 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
        · rfl
        · exact absurd h3 hu0
        · exact absurd h3.symm hu0
        · rfl
      · rw [if_neg hz1] at hz
        by_cases hz2 : (x = u ∧ z = y1) ∨ (x = y1 ∧ z = u)
        · rw [if_pos hz2] at hz; cases hz
        · rw [if_neg hz2] at hz
          rcases hy1 with ⟨hxu, _⟩ | ⟨hxy0, _⟩
          · have hzy1 : z = y1 := c.proper u z y1 γ (hxu ▸ hz) hcol1
            exact absurd (Or.inl ⟨hxu, hzy1⟩) hz2
          · exact absurd (hxy0 ▸ hz) (hfy0 z)
    · rw [if_neg hy1] at hy
      by_cases hy2 : (x = u ∧ y = y1) ∨ (x = y1 ∧ y = u)
      · rw [if_pos hy2] at hy; cases hy
      · rw [if_neg hy2] at hy
        by_cases hz1 : (x = u ∧ z = y0) ∨ (x = y0 ∧ z = u)
        · rw [if_pos hz1] at hz
          have hγa : γ = a := Option.some.inj hz
          subst hγa
          rcases hz1 with ⟨hxu, _⟩ | ⟨hxy0, _⟩
          · have hyy1 : y = y1 := c.proper u y y1 γ (hxu ▸ hy) hcol1
            exact absurd (Or.inl ⟨hxu, hyy1⟩) hy2
          · exact absurd (hxy0 ▸ hy) (hfy0 y)
        · rw [if_neg hz1] at hz
          by_cases hz2 : (x = u ∧ z = y1) ∨ (x = y1 ∧ z = u)
          · rw [if_pos hz2] at hz; cases hz
          · rw [if_neg hz2] at hz
            exact c.proper x y z a hy hz

/-- A Vizing fan around `u` starting at an uncolored neighbor `y0`. -/
private def IsFan (c : PartialEdgeColoring H k) (u : W) : List W → Prop
  | [] => False
  | y0 :: ys =>
      (y0 :: ys).Nodup ∧
      (∀ y ∈ y0 :: ys, H.Adj u y) ∧
      c.col u y0 = none ∧
      ∀ i (hi : i + 1 < (y0 :: ys).length),
        ∃ γ : Fin k, c.col u ((y0 :: ys)[i + 1]'hi) = some γ ∧
          c.freeAt ((y0 :: ys)[i]'(by omega)) γ

private lemma fanShift_exists (c : PartialEdgeColoring H k) (u : W) (L : List W)
    (hfan : c.IsFan u L) (β : Fin k) (hfu : c.freeAt u β)
    (hflast : ∀ hne : L ≠ [], c.freeAt (L.getLast hne) β) :
    ∃ c' : PartialEdgeColoring H k,
      ∀ x y, (c'.col x y).isSome ↔
        (c.col x y).isSome ∨
        ∃ y0, L.head? = some y0 ∧ ((x = u ∧ y = y0) ∨ (x = y0 ∧ y = u)) := by
  induction L generalizing c with
  | nil => exact False.elim hfan
  | cons y0 rest ih =>
    cases rest with
    | nil =>
      rcases hfan with ⟨_, hadj, hnone, _⟩
      have hadj0 : H.Adj u y0 := hadj y0 (by simp)
      have hfy0 : c.freeAt y0 β := by simpa using hflast (by simp)
      refine ⟨c.colorEdge u y0 β hadj0 hfu hfy0, fun x y => ?_⟩
      classical
      dsimp only [colorEdge]
      by_cases h : (x = u ∧ y = y0) ∨ (x = y0 ∧ y = u)
      · simp [h]
      · simp [h]
    | cons y1 tail =>
      rcases hfan with ⟨hnodup, hadj, hnone, hstep⟩
      have hadj0 : H.Adj u y0 := hadj y0 (by simp)
      obtain ⟨γ, hcol1, hfy0⟩ := hstep 0 (by simp)
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hcol1 hfy0
      let c1 := c.rotateEdge u y0 y1 γ hadj0 hcol1 hfy0
      have hy0_notin : y0 ∉ y1 :: tail := (List.nodup_cons.1 hnodup).1
      have hnodup1 : (y1 :: tail).Nodup := (List.nodup_cons.1 hnodup).2
      have hu_notin : ∀ y ∈ y0 :: y1 :: tail, u ≠ y := fun y hy => (hadj y hy).ne
      have hγβ : γ ≠ β := fun h => hfu y1 (h ▸ hcol1)
      have hc1_fan : c1.IsFan u (y1 :: tail) := by
        refine ⟨hnodup1, fun y hy => hadj y (List.mem_cons_of_mem y0 hy), ?_, ?_⟩
        · classical
          dsimp only [c1, rotateEdge]
          have hy01 : y0 ≠ y1 := fun h => hy0_notin (by simp [h])
          have hu0 : u ≠ y0 := hadj0.ne
          have h1 : ¬ ((u = u ∧ y1 = y0) ∨ (u = y0 ∧ y1 = u)) := by tauto
          rw [if_neg h1, if_pos (Or.inl ⟨rfl, rfl⟩)]
        · intro i hi
          obtain ⟨δ, hcol_next, hf_curr⟩ := hstep (i + 1) (by simpa using hi)
          have hmem_next : (y1 :: tail)[i + 1]'hi ∈ y1 :: tail := List.getElem_mem _
          have hmem_curr : (y1 :: tail)[i]'(by omega) ∈ y1 :: tail := List.getElem_mem _
          have hne_y0_next : (y1 :: tail)[i + 1]'hi ≠ y0 := fun h => hy0_notin (h ▸ hmem_next)
          have hne_y1_next : (y1 :: tail)[i + 1]'hi ≠ y1 := by
            intro h
            have h0 : (y1 :: tail)[0]'(by simp) = y1 := rfl
            have hinj := hnodup1.getElem_inj_iff.1 (h.trans h0.symm)
            omega
          have hne_y0_curr : (y1 :: tail)[i]'(by omega) ≠ y0 := fun h => hy0_notin (h ▸ hmem_curr)
          refine ⟨δ, ?_, ?_⟩
          · classical
            dsimp only [c1, rotateEdge]
            have hu0 : u ≠ y0 := hadj0.ne
            have hu1 : u ≠ y1 := (hadj y1 (by simp)).ne
            have h1 : ¬ ((u = u ∧ (y1 :: tail)[i + 1]'hi = y0) ∨
                (u = y0 ∧ (y1 :: tail)[i + 1]'hi = u)) := by tauto
            have h2 : ¬ ((u = u ∧ (y1 :: tail)[i + 1]'hi = y1) ∨
                (u = y1 ∧ (y1 :: tail)[i + 1]'hi = u)) := by tauto
            rw [if_neg h1, if_neg h2]
            exact hcol_next
          · intro w hw
            classical
            dsimp only [c1, rotateEdge] at hw
            by_cases h1 : ((y1 :: tail)[i]'(by omega) = u ∧ w = y0) ∨
                ((y1 :: tail)[i]'(by omega) = y0 ∧ w = u)
            · rcases h1 with ⟨hu_eq, _⟩ | ⟨hy0_eq, _⟩
              · exact hu_notin _ (List.mem_cons_of_mem _ hmem_curr) hu_eq.symm
              · exact hne_y0_curr hy0_eq
            · rw [if_neg h1] at hw
              by_cases h2 : ((y1 :: tail)[i]'(by omega) = u ∧ w = y1) ∨
                  ((y1 :: tail)[i]'(by omega) = y1 ∧ w = u)
              · rw [if_pos h2] at hw; cases hw
              · rw [if_neg h2] at hw; exact hf_curr w hw
      have hc1_fu : c1.freeAt u β := by
        intro w hw
        classical
        dsimp only [c1, rotateEdge] at hw
        by_cases h1 : (u = u ∧ w = y0) ∨ (u = y0 ∧ w = u)
        · rw [if_pos h1] at hw; exact hγβ (Option.some.inj hw)
        · rw [if_neg h1] at hw
          by_cases h2 : (u = u ∧ w = y1) ∨ (u = y1 ∧ w = u)
          · rw [if_pos h2] at hw; cases hw
          · rw [if_neg h2] at hw; exact hfu w hw
      have hc1_flast : ∀ hne : y1 :: tail ≠ [], c1.freeAt ((y1 :: tail).getLast hne) β := by
        intro hne w hw
        have hlast_eq : (y1 :: tail).getLast hne = (y0 :: y1 :: tail).getLast (by simp) := by
          simp
        classical
        dsimp only [c1, rotateEdge] at hw
        by_cases h1 : ((y1 :: tail).getLast hne = u ∧ w = y0) ∨
            ((y1 :: tail).getLast hne = y0 ∧ w = u)
        · rw [if_pos h1] at hw; exact hγβ (Option.some.inj hw)
        · rw [if_neg h1] at hw
          by_cases h2 : ((y1 :: tail).getLast hne = u ∧ w = y1) ∨
              ((y1 :: tail).getLast hne = y1 ∧ w = u)
          · rw [if_pos h2] at hw; cases hw
          · rw [if_neg h2] at hw; exact hflast (by simp) w (hlast_eq ▸ hw)
      obtain ⟨c', hc'⟩ := ih c1 hc1_fan hc1_fu hc1_flast
      refine ⟨c', fun x y => ?_⟩
      rw [hc']
      classical
      dsimp only [c1, rotateEdge]
      have hcol1_symm : c.col y1 u = some γ := by rw [c.symm]; exact hcol1
      by_cases h0 : (x = u ∧ y = y0) ∨ (x = y0 ∧ y = u)
      · rw [if_pos h0]; simp [h0]
      · rw [if_neg h0]
        by_cases h1 : (x = u ∧ y = y1) ∨ (x = y1 ∧ y = u)
        · rw [if_pos h1]
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [hcol1]
          · simp [hcol1_symm]
        · rw [if_neg h1]; simp [h0, h1]

/-- Insert one uncolored edge `{u, v0}` using Vizing fans + Kempe swaps when `H.degree u <= k`
    and every neighbor of `u` has `H.degree w < k`. -/
private lemma vizing_insert_at [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (c : PartialEdgeColoring H k) {u v0 : W}
    (hadj0 : H.Adj u v0) (hnone0 : c.col u v0 = none)
    (hdu : H.degree u ≤ k) (hdnbr : ∀ w, H.Adj u w → H.degree w < k) :
    ∃ c' : PartialEdgeColoring H k,
      ∀ x y, (c'.col x y).isSome ↔
        (c.col x y).isSome ∨ (x = u ∧ y = v0) ∨ (x = v0 ∧ y = u) := by
  classical
  -- Pick a maximum-length fan starting at `v0`
  have hex_fan : ∃ m, ∃ L : List W, L.length = m ∧ L.head? = some v0 ∧ c.IsFan u L := by
    refine ⟨1, [v0], rfl, rfl, ?_⟩
    refine ⟨by simp, by simpa using hadj0, hnone0, fun i hi => by simp at hi⟩
  have hle_fan : ∀ m, (∃ L : List W, L.length = m ∧ L.head? = some v0 ∧ c.IsFan u L) →
      m ≤ Fintype.card W := by
    rintro m ⟨L, rfl, _, hfan⟩
    cases L with
    | nil => exact False.elim hfan
    | cons a t => exact hfan.1.length_le_card
  let P : ℕ → Prop := fun m => ∃ L : List W, L.length = m ∧ L.head? = some v0 ∧ c.IsFan u L
  have hmax : ∃ m, P m ∧ ∀ m', P m' → m' ≤ m := by
    let S : Finset ℕ := (Finset.range (Fintype.card W + 1)).filter P
    have hS : S.Nonempty := by
      obtain ⟨m, hm⟩ := hex_fan
      exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hle_fan m hm)), hm⟩⟩
    obtain ⟨m, hmS, hmaxm⟩ := Finset.exists_max_image S id hS
    refine ⟨m, (Finset.mem_filter.1 hmS).2, fun m' hm' => ?_⟩
    exact hmaxm m' (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hle_fan m' hm')), hm'⟩)
  obtain ⟨m, ⟨L, hLlen, hLhead, hLfan⟩, hLmax⟩ := hmax
  have hLne : L ≠ [] := by intro h; rw [h] at hLhead; cases hLhead
  have hLadj : ∀ y ∈ L, H.Adj u y := by
    cases L with
    | nil => exact False.elim hLfan
    | cons a t => exact hLfan.2.1
  have hLnodup : L.Nodup := by
    cases L with
    | nil => exact False.elim hLfan
    | cons a t => exact hLfan.1
  let ym := L.getLast hLne
  obtain ⟨α, hfu_α⟩ := c.exists_free_of_uncolored hdu hadj0 hnone0
  obtain ⟨β, hfym_β⟩ := c.exists_free_of_deg_lt (hdnbr ym (hLadj ym (List.getLast_mem hLne)))
  by_cases hfu_β : c.freeAt u β
  · obtain ⟨c', hc'⟩ := c.fanShift_exists u L hLfan β hfu_β (fun hne => by
      simpa [ym] using hfym_β)
    refine ⟨c', fun x y => ?_⟩
    rw [hc', hLhead]
    simp
  · -- `β` is used at `u` on some neighbor `z`
    have hex_z : ∃ z, c.col u z = some β := by
      by_contra h
      exact hfu_β (fun w hw => h ⟨w, hw⟩)
    obtain ⟨z, hcol_z⟩ := hex_z
    have hαβ : α ≠ β := fun h => hfu_α z (h ▸ hcol_z)
    have hz_mem : z ∈ L := by
      by_contra hz_not
      -- Otherwise `L ++ [z]` is a longer fan!
      cases L with
      | nil => exact False.elim hLfan
      | cons a t =>
        have hfan_ext : c.IsFan u ((a :: t) ++ [z]) := by
          refine ⟨List.nodup_append.2 ⟨hLfan.1, by simp, fun x hx y hy => by
            simp only [List.mem_singleton] at hy; subst hy; intro h; subst h; exact hz_not hx⟩,
            fun y hy => ?_, by simpa using hLfan.2.2.1, ?_⟩
          · change y ∈ (a :: t) ++ [z] at hy
            rcases List.mem_append.1 hy with hy | hy
            · exact hLfan.2.1 y hy
            · simp only [List.mem_singleton] at hy; rw [hy]; exact c.support u z β hcol_z
          · intro i hi
            have hi' : i + 1 < ((a :: t) ++ [z]).length := by simpa using hi
            have hlen_ext : ((a :: t) ++ [z]).length = (a :: t).length + 1 := by simp
            by_cases hilt : i + 1 < (a :: t).length
            · obtain ⟨γ, h1, h2⟩ := hLfan.2.2.2 i hilt
              refine ⟨γ, ?_, ?_⟩
              · change c.col u (((a :: t) ++ [z])[i + 1]'hi') = some γ
                rw [List.getElem_append_left hilt]; exact h1
              · change c.freeAt (((a :: t) ++ [z])[i]'(by omega)) γ
                rw [List.getElem_append_left (by omega)]; exact h2
            · have hi_eq : i + 1 = (a :: t).length := by omega
              refine ⟨β, ?_, ?_⟩
              · change c.col u (((a :: t) ++ [z])[i + 1]'hi') = some β
                rw [List.getElem_append_right (by omega)]
                have hidx : i + 1 - (a :: t).length = 0 := by omega
                simpa [hidx] using hcol_z
              · change c.freeAt (((a :: t) ++ [z])[i]'(by omega)) β
                rw [List.getElem_append_left (by omega)]
                have hlast_eq : (a :: t)[i]'(by omega) = (a :: t).getLast hLne := by
                  rw [List.getLast_eq_getElem]
                  congr 1; omega
                rw [hlast_eq]
                exact hfym_β
        have hle := hLmax ((a :: t).length + 1) ⟨(a :: t) ++ [z], by simp,
          by simpa using hLhead, hfan_ext⟩
        omega
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hz_mem
    have hidx_pos : 0 < idx := by
      by_contra h0
      have hi0 : idx = 0 := by omega
      have hhead_val : L[0]'(by omega) = v0 := by
        cases L with
        | nil => exact False.elim hLfan
        | cons a t => simp at hLhead; simpa using hLhead
      have hzv0 : z = v0 := by
        calc z = L[idx]'hidx_lt := hidx_eq.symm
          _ = L[0]'(by omega) := by congr 1
          _ = v0 := hhead_val
      rw [hzv0, hnone0] at hcol_z
      cases hcol_z
    have hidx_lt_last : idx < L.length - 1 := by
      by_contra hge
      have hi_eq : idx = L.length - 1 := by omega
      have hzym : z = ym := by
        rw [← hidx_eq]; dsimp only [ym]; rw [List.getLast_eq_getElem]; congr 1
      rw [hzym] at hcol_z
      exact hfym_β u (by rwa [c.symm])
    let j := idx - 1
    have hj_lt : j + 1 < L.length := by omega
    have hj_lt_m : j < L.length - 1 := by omega
    let yj := L[j]'(by omega)
    have hyj1_eq : L[j + 1]'hj_lt = z := by
      have : j + 1 = idx := by omega
      simpa [this] using hidx_eq
    have hfyj_β : c.freeAt yj β := by
      cases L with
      | nil => exact False.elim hLfan
      | cons a t =>
        obtain ⟨γ, hcol_j1, hfyj_γ⟩ := hLfan.2.2.2 j hj_lt
        have hγβ : γ = β := by
          have : some γ = some β := by rw [← hcol_j1, hyj1_eq, hcol_z]
          exact Option.some.inj this
        simpa [yj, hγβ] using hfyj_γ
    -- Apply Kempe swap of `(α, β)` at `u`
    let c1 := c.kempeSwap α β u
    let K : W → Prop := fun x => (c.abGraph α β).Reachable u x
    have hKu : K u := SimpleGraph.Reachable.refl u
    have hc1_fu : c1.freeAt u β := c.kempeSwap_freeAt_of_reach α β u u hKu hfu_α
    have hnot_both : ¬ (K yj ∧ K ym) := by
      rintro ⟨hKyj, hKym⟩
      have huyj : u ≠ yj := (hLadj yj (List.getElem_mem _)).ne
      have huym : u ≠ ym := (hLadj ym (List.getLast_mem hLne)).ne
      have hyjym : yj ≠ ym := by
        intro heq
        have hlast : ym = L[L.length - 1]'(by omega) := List.getLast_eq_getElem hLne
        rw [hlast] at heq
        have hinj := hLnodup.getElem_inj_iff.1 heq
        omega
      exact not_three_deg_le_one_in_component (c.abGraph α β)
        (c.abGraph_degree_le_two α β) huyj huym hyjym
        (c.abGraph_degree_le_one_of_free_left hfu_α)
        (c.abGraph_degree_le_one_of_free_right hfyj_β)
        (c.abGraph_degree_le_one_of_free_right hfym_β)
        hKyj hKym
    by_cases hKyj : K yj
    · have hnotKym : ¬ K ym := fun h => hnot_both ⟨hKyj, h⟩
      -- Full fan `L` stays valid in `c1`, and `β` is free at `u` and `ym`!
      have hc1_fan : c1.IsFan u L := by
        cases L with
        | nil => exact False.elim hLfan
        | cons a t =>
          refine ⟨hLfan.1, hLfan.2.1, ?_, ?_⟩
          · classical
            dsimp only [c1, kempeSwap]
            have h0 : c.col u a = none := hLfan.2.2.1
            simp [h0]
          · intro i hi
            obtain ⟨γ, hcol_i, hfi⟩ := hLfan.2.2.2 i hi
            have hγα : γ ≠ α := fun h => hfu_α _ (h ▸ hcol_i)
            by_cases hij : i = j
            · subst hij
              have hγβ : γ = β := by
                have : some γ = some β := by rw [← hcol_i, hyj1_eq, hcol_z]
                exact Option.some.inj this
              rw [hγβ] at hcol_i hfi
              refine ⟨α, c.kempeSwap_col_eq_some_beta α β u u _ hKu hcol_i hαβ,
                c.kempeSwap_freeAt_of_reach_right α β u _ hKyj hfi hαβ⟩
            · have hγβ : γ ≠ β := by
                intro h
                have heq_v := c.proper u _ z β (h ▸ hcol_i) hcol_z
                rw [← hyj1_eq] at heq_v
                have hinj := hLfan.1.getElem_inj_iff.1 heq_v
                omega
              refine ⟨γ, c.kempeSwap_col_of_ne α β u u _ hcol_i hγα hγβ,
                c.kempeSwap_freeAt_of_ne α β u _ hfi hγα hγβ⟩
      have hc1_fym : ∀ hne : L ≠ [], c1.freeAt (L.getLast hne) β := fun hne => by
        simpa [ym] using c.kempeSwap_freeAt_of_not_reach α β u ym hnotKym hfym_β
      obtain ⟨c', hc'⟩ := c1.fanShift_exists u L hc1_fan β hc1_fu hc1_fym
      refine ⟨c', fun x y => ?_⟩
      rw [hc', hLhead, c.kempeSwap_isSome]
      simp
    · -- Prefix fan `L.take (j + 1)` is valid in `c1`, and `β` is free at `u` and `yj`!
      let P := L.take (j + 1)
      have hPlen : P.length = j + 1 := by simp [P]; omega
      have hPne : P ≠ [] := by intro h; rw [h] at hPlen; simp at hPlen
      have hPhead : P.head? = some v0 := by
        cases L with
        | nil => exact False.elim hLfan
        | cons a t => simpa [P] using hLhead
      have hPlast : P.getLast hPne = yj := by
        rw [List.getLast_eq_getElem]
        simp [P, yj, hPlen]
      have hc1_pfan : c1.IsFan u P := by
        cases hP : P with
        | nil => exact absurd hP hPne
        | cons a t =>
          have ha_eq : a = L[0]'(by omega) := by
            have := congrArg List.head? hP
            rw [hPhead] at this
            cases L with
            | nil => exact False.elim hLfan
            | cons a0 t0 => simp at hLhead this; exact this.symm.trans hLhead.symm
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [← hP]; exact hLnodup.take
          · intro y hy
            rw [← hP] at hy
            exact hLadj y (List.mem_of_mem_take hy)
          · classical
            dsimp only [c1, kempeSwap]
            have h0 : c.col u a = none := by
              rw [ha_eq]
              cases L with
              | nil => exact False.elim hLfan
              | cons a0 t0 => exact hLfan.2.2.1
            simp [h0]
          · intro i hi
            have hilt_P : i + 1 < P.length := by rw [hP]; exact hi
            have hilt_j : i + 1 < j + 1 := by omega
            have hilt_L : i + 1 < L.length := by omega
            have hget1 : (a :: t)[i + 1]'hi = L[i + 1]'hilt_L := by
              have h1 : (a :: t)[i + 1]'hi = P[i + 1]'hilt_P := by simp [hP]
              rw [h1]; exact List.getElem_take
            have hget0 : (a :: t)[i]'(by omega) = L[i]'(by omega) := by
              have h1 : (a :: t)[i]'(by omega) = P[i]'(by omega) := by simp [hP]
              rw [h1]; exact List.getElem_take
            cases L with
            | nil => exact False.elim hLfan
            | cons a0 t0 =>
              obtain ⟨γ, hcol_i, hfi⟩ := hLfan.2.2.2 i hilt_L
              have hγα : γ ≠ α := fun h => hfu_α _ (h ▸ hcol_i)
              have hγβ : γ ≠ β := by
                intro h
                have heq_v := c.proper u _ z β (h ▸ hcol_i) hcol_z
                rw [← hyj1_eq] at heq_v
                have hinj := hLfan.1.getElem_inj_iff.1 heq_v
                omega
              refine ⟨γ, ?_, ?_⟩
              · rw [hget1]; exact c.kempeSwap_col_of_ne α β u u _ hcol_i hγα hγβ
              · rw [hget0]; exact c.kempeSwap_freeAt_of_ne α β u _ hfi hγα hγβ
      have hc1_fyj : ∀ hne : P ≠ [], c1.freeAt (P.getLast hne) β := fun hne => by
        rw [hPlast]; exact c.kempeSwap_freeAt_of_not_reach α β u yj hKyj hfyj_β
      obtain ⟨c', hc'⟩ := c1.fanShift_exists u P hc1_pfan β hc1_fu hc1_fyj
      refine ⟨c', fun x y => ?_⟩
      rw [hc', hPhead, c.kempeSwap_isSome]
      simp

/-- Generalized Vizing-Fournier Theorem: if `H.degree v <= k` for all `v` and the degree-`k`
    vertices form an independent set, then `H` admits a proper total `k`-edge-coloring. -/
private lemma edgeColor_of_indep_maxDeg [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ)
    (hdeg : ∀ v : W, H.degree v ≤ k)
    (hindep : ∀ u v : W, H.Adj u v → H.degree u < k ∨ H.degree v < k) :
    ∃ c : PartialEdgeColoring H k, ∀ u v : W, H.Adj u v → (c.col u v).isSome := by
  classical
  -- Stage 1: color all edges whose endpoints both have `H.degree < k`
  let uncolLow : PartialEdgeColoring H k → Finset (W × W) := fun c =>
    Finset.univ.filter fun p =>
      H.Adj p.1 p.2 ∧ H.degree p.1 < k ∧ H.degree p.2 < k ∧ c.col p.1 p.2 = none
  -- Wait: in Stage 1, we work on the subgraph `H_low` induced by `{v | H.degree v < k}`!
  -- Actually even simpler: work directly on `H_low` (edges between `< k` vertices), so ALL
  -- neighbors of any vertex in `H_low` have `H_low.degree w <= H.degree w < k`!
  let Hlow : SimpleGraph W :=
    { Adj := fun u v => H.Adj u v ∧ H.degree u < k ∧ H.degree v < k
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
      loopless := ⟨fun _ ⟨h1, _, _⟩ => h1.ne rfl⟩ }
  have hHlow_deg : ∀ v : W, Hlow.degree v < k ∨ Hlow.degree v = 0 := by
    intro v
    by_cases hv : H.degree v < k
    · left
      have hle : Hlow.degree v ≤ H.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card (fun w hw => by
          rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw.1)
      exact lt_of_le_of_lt hle hv
    · right
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact hv hw.2.1
  have hHlow_nbr : ∀ u w : W, Hlow.Adj u w → Hlow.degree w < k := by
    intro u w hw
    rcases hHlow_deg w with h | h
    · exact h
    · have hpos : 0 < Hlow.degree w := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.2 ⟨u, (SimpleGraph.mem_neighborFinset Hlow w u).2 hw.symm⟩
      omega
  have hstage1 : ∃ c : PartialEdgeColoring Hlow k,
      ∀ u v : W, Hlow.Adj u v → (c.col u v).isSome := by
    let uncol : PartialEdgeColoring Hlow k → ℕ := fun c =>
      (Finset.univ.filter fun p : W × W => Hlow.Adj p.1 p.2 ∧ c.col p.1 p.2 = none).card
    suffices h : ∀ n (c : PartialEdgeColoring Hlow k), uncol c ≤ n →
        ∃ c' : PartialEdgeColoring Hlow k, ∀ u v, Hlow.Adj u v → (c'.col u v).isSome by
      exact h _ (PartialEdgeColoring.empty Hlow k) le_rfl
    intro n
    induction n with
    | zero =>
      intro c hc
      refine ⟨c, fun u v hadj => ?_⟩
      by_contra hns
      have hnone : c.col u v = none := Option.not_isSome_iff_eq_none.1 hns
      have hmem : (u, v) ∈ Finset.univ.filter fun p : W × W =>
          Hlow.Adj p.1 p.2 ∧ c.col p.1 p.2 = none := by
        simp [hadj, hnone]
      have hpos : 0 < uncol c := Finset.card_pos.2 ⟨(u, v), hmem⟩
      omega
    | succ m ih =>
      intro c hc
      by_cases hall : ∀ u v, Hlow.Adj u v → (c.col u v).isSome
      · exact ⟨c, hall⟩
      · push Not at hall
        obtain ⟨u, v, hadj, hns⟩ := hall
        have hnone : c.col u v = none := Option.not_isSome_iff_eq_none.1 hns
        have hdu : Hlow.degree u ≤ k := le_of_lt (hHlow_nbr v u hadj.symm)
        obtain ⟨c', hc'⟩ := c.vizing_insert_at hadj hnone hdu (hHlow_nbr u)
        have hlt : uncol c' < uncol c := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun p hp => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            refine ⟨hp.1, ?_⟩
            by_contra hne
            have hs : (c.col p.1 p.2).isSome := Option.ne_none_iff_isSome.1 hne
            have hs' : (c'.col p.1 p.2).isSome := (hc' p.1 p.2).2 (Or.inl hs)
            rw [hp.2] at hs'; simp at hs'
          · have hmem : (u, v) ∈ Finset.univ.filter fun p : W × W =>
                Hlow.Adj p.1 p.2 ∧ c.col p.1 p.2 = none := by simp [hadj, hnone]
            rw [← heq] at hmem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            have hs' : (c'.col u v).isSome := (hc' u v).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
            rw [hmem.2] at hs'; simp at hs'
        exact ih c' (by omega)
  obtain ⟨cLow, hcLow⟩ := hstage1
  -- Lift `cLow` to a `PartialEdgeColoring H k` where all `Hlow` edges are already colored
  let c0 : PartialEdgeColoring H k :=
    { col := cLow.col
      symm := cLow.symm
      support := fun u v a h => (cLow.support u v a h).1
      proper := cLow.proper }
  have hc0_low : ∀ u v, H.Adj u v → H.degree u < k → H.degree v < k → (c0.col u v).isSome :=
    fun u v h1 h2 h3 => hcLow u v ⟨h1, h2, h3⟩
  -- Stage 2: color remaining edges (each must touch a degree-`k` vertex!)
  let uncolH : PartialEdgeColoring H k → ℕ := fun c =>
    (Finset.univ.filter fun p : W × W => H.Adj p.1 p.2 ∧ c.col p.1 p.2 = none).card
  suffices h : ∀ n (c : PartialEdgeColoring H k),
      (∀ u v, H.Adj u v → H.degree u < k → H.degree v < k → (c.col u v).isSome) →
      uncolH c ≤ n →
      ∃ c' : PartialEdgeColoring H k, ∀ u v, H.Adj u v → (c'.col u v).isSome by
    exact h _ c0 hc0_low le_rfl
  intro n
  induction n with
  | zero =>
    intro c _ hc
    refine ⟨c, fun u v hadj => ?_⟩
    by_contra hns
    have hnone : c.col u v = none := Option.not_isSome_iff_eq_none.1 hns
    have hmem : (u, v) ∈ Finset.univ.filter fun p : W × W =>
        H.Adj p.1 p.2 ∧ c.col p.1 p.2 = none := by simp [hadj, hnone]
    have hpos : 0 < uncolH c := Finset.card_pos.2 ⟨(u, v), hmem⟩
    omega
  | succ m ih =>
    intro c hlow hc
    by_cases hall : ∀ u v, H.Adj u v → (c.col u v).isSome
    · exact ⟨c, hall⟩
    · push Not at hall
      obtain ⟨u, v, hadj, hns⟩ := hall
      have hnone : c.col u v = none := Option.not_isSome_iff_eq_none.1 hns
      -- At least one of `u, v` has `H.degree = k` (otherwise `hlow` would color it!)
      have hnotboth : ¬ (H.degree u < k ∧ H.degree v < k) := fun ⟨h1, h2⟩ =>
        hns (hlow u v hadj h1 h2)
      -- Pick the degree-`k` endpoint as fan center `s`, other endpoint as `t`
      have hex_st : ∃ s t : W, H.Adj s t ∧ c.col s t = none ∧
          (∀ w, H.Adj s w → H.degree w < k) := by
        by_cases hdu : H.degree u < k
        · have hdv : ¬ H.degree v < k := fun h => hnotboth ⟨hdu, h⟩
          refine ⟨v, u, hadj.symm, by rwa [c.symm], fun w hw => ?_⟩
          rcases hindep v w hw with h | h
          · exact absurd h hdv
          · exact h
        · refine ⟨u, v, hadj, hnone, fun w hw => ?_⟩
          rcases hindep u w hw with h | h
          · exact absurd h hdu
          · exact h
      obtain ⟨s, t, hst, hnone_st, hsnbr⟩ := hex_st
      obtain ⟨c', hc'⟩ := c.vizing_insert_at hst hnone_st (hdeg s) hsnbr
      have hlow' : ∀ x y, H.Adj x y → H.degree x < k → H.degree y < k → (c'.col x y).isSome :=
        fun x y h1 h2 h3 => (hc' x y).2 (Or.inl (hlow x y h1 h2 h3))
      have hlt : uncolH c' < uncolH c := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p hp => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          refine ⟨hp.1, ?_⟩
          by_contra hne
          have hs' : (c'.col p.1 p.2).isSome :=
            (hc' p.1 p.2).2 (Or.inl (Option.ne_none_iff_isSome.1 hne))
          rw [hp.2] at hs'; simp at hs'
        · have hmem : (s, t) ∈ Finset.univ.filter fun p : W × W =>
              H.Adj p.1 p.2 ∧ c.col p.1 p.2 = none := by simp [hst, hnone_st]
          rw [← heq] at hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          have hs' : (c'.col s t).isSome := (hc' s t).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
          rw [hmem.2] at hs'; simp at hs'
      exact ih c' hlow' (by omega)

end PartialEdgeColoring

/- ============================================================================
   Section 2: Partial-Involution Matchings, Peeling Lemmas, and Reductions
   ============================================================================ -/

/-- A matching in `G`, represented as a symmetric partial involution on `V`. -/
private structure Matching {V : Type} (G : SimpleGraph V) where
  mate : V → Option V
  symm : ∀ u v, mate u = some v → mate v = some u
  adj : ∀ u v, mate u = some v → G.Adj u v

namespace Matching

variable {V : Type} {G : SimpleGraph V}

private def empty (G : SimpleGraph V) : Matching G where
  mate _ := none
  symm _ _ h := by cases h
  adj _ _ h := by cases h

private lemma ne_of_mate (M : Matching G) {u v : V} (h : M.mate u = some v) : u ≠ v :=
  (M.adj u v h).ne

private lemma mate_inj (M : Matching G) {u v w : V}
    (hu : M.mate u = some w) (hv : M.mate v = some w) : u = v := by
  have h1 := M.symm u w hu
  have h2 := M.symm v w hv
  exact Option.some.inj (h1.symm.trans h2)

/-- Remove the edges of matching `M` from `G`. -/
private def without (G : SimpleGraph V) (M : Matching G) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ M.mate u ≠ some v
  symm := ⟨fun u v ⟨hadj, hne⟩ => ⟨hadj.symm, fun h => hne (M.symm v u h)⟩⟩
  loopless := ⟨fun _ ⟨hadj, _⟩ => hadj.ne rfl⟩

private lemma without_le (G : SimpleGraph V) (M : Matching G) : Matching.without G M ≤ G :=
  fun _ _ h => h.1

private lemma degree_without_of_some [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (M : Matching G) [DecidableRel (Matching.without G M).Adj] {v w : V}
    (hm : M.mate v = some w) :
    (Matching.without G M).degree v = G.degree v - 1 := by
  classical
  have hset : (Matching.without G M).neighborFinset v = (G.neighborFinset v).erase w := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    change (G.Adj v x ∧ M.mate v ≠ some x) ↔ x ≠ w ∧ G.Adj v x
    constructor
    · rintro ⟨hadj, hne⟩
      refine ⟨fun h => hne (by rw [h, hm]), hadj⟩
    · rintro ⟨hxw, hadj⟩
      refine ⟨hadj, fun h => hxw (Option.some.inj (h.symm.trans hm))⟩
  have hw : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v w).2 (M.adj v w hm)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_erase_of_mem hw,
    SimpleGraph.card_neighborFinset_eq_degree]

private lemma degree_without_of_none [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (M : Matching G) [DecidableRel (Matching.without G M).Adj] {v : V}
    (hm : M.mate v = none) :
    (Matching.without G M).degree v = G.degree v := by
  classical
  have hset : (Matching.without G M).neighborFinset v = G.neighborFinset v := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    change (G.Adj v x ∧ M.mate v ≠ some x) ↔ G.Adj v x
    simp [hm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, SimpleGraph.card_neighborFinset_eq_degree]

private lemma degree_without_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (M : Matching G) [DecidableRel (Matching.without G M).Adj] (v : V) :
    (Matching.without G M).degree v ≤ G.degree v := by
  cases hm : M.mate v with
  | none => rw [M.degree_without_of_none hm]
  | some w => rw [M.degree_without_of_some hm]; omega

/-- Add one disjoint edge `{u, v}` to matching `M`. -/
private noncomputable def addEdge (M : Matching G) {u v : V}
    (hadj : G.Adj u v) (hu : M.mate u = none) (hv : M.mate v = none) : Matching G := by
  classical
  refine
    { mate := fun x => if x = u then some v else if x = v then some u else M.mate x
      symm := fun x y h => ?_
      adj := fun x y h => ?_ }
  · by_cases hxu : x = u
    · subst hxu; simp only [↓reduceIte] at h
      have hyv : y = v := (Option.some.inj h).symm
      subst hyv
      rw [if_neg hadj.ne.symm, if_pos rfl]
    · rw [if_neg hxu] at h
      by_cases hxv : x = v
      · subst hxv; simp only [↓reduceIte] at h
        have hyu : y = u := (Option.some.inj h).symm
        subst hyu
        rw [if_pos rfl]
      · rw [if_neg hxv] at h
        have hyu : y ≠ u := fun h' => by
          have h1 := M.symm x y h; rw [h', hu] at h1; cases h1
        have hyv : y ≠ v := fun h' => by
          have h1 := M.symm x y h; rw [h', hv] at h1; cases h1
        rw [if_neg hyu, if_neg hyv]; exact M.symm x y h
  · by_cases hxu : x = u
    · subst hxu; simp only [↓reduceIte] at h
      have hyv : y = v := (Option.some.inj h).symm
      subst hyv; exact hadj
    · rw [if_neg hxu] at h
      by_cases hxv : x = v
      · subst hxv; simp only [↓reduceIte] at h
        have hyu : y = u := (Option.some.inj h).symm
        subst hyu; exact hadj.symm
      · rw [if_neg hxv] at h; exact M.adj x y h

/-- Delete the edge `{a, b}` from matching `M`. -/
private noncomputable def delEdge (M : Matching G) {a b : V} (hm : M.mate a = some b) :
    Matching G := by
  classical
  refine
    { mate := fun x => if x = a ∨ x = b then none else M.mate x
      symm := fun x y h => ?_
      adj := fun x y h => ?_ }
  · by_cases hx : x = a ∨ x = b
    · rw [if_pos hx] at h; cases h
    · rw [if_neg hx] at h
      have hy : ¬ (y = a ∨ y = b) := by
        rintro (hya | hyb)
        · have h1 := M.symm x y h; rw [hya, hm] at h1
          exact hx (Or.inr (Option.some.inj h1).symm)
        · have h1 := M.symm x y h; rw [hyb, M.symm a b hm] at h1
          exact hx (Or.inl (Option.some.inj h1).symm)
      rw [if_neg hy]; exact M.symm x y h
  · by_cases hx : x = a ∨ x = b
    · rw [if_pos hx] at h; cases h
    · rw [if_neg hx] at h; exact M.adj x y h

/-- Lift a matching from an induced subgraph on a subset `A` to `G`. -/
private noncomputable def liftInduce {A : Set V} (M : Matching (G.induce A)) : Matching G := by
  classical
  refine
    { mate := fun x => if hx : x ∈ A then (M.mate ⟨x, hx⟩).map Subtype.val else none
      symm := fun x y h => ?_
      adj := fun x y h => ?_ }
  · by_cases hx : x ∈ A
    · simp only [hx, ↓reduceDIte, Option.map_eq_some_iff] at h
      obtain ⟨⟨w, hw⟩, hmw, rfl⟩ := h
      simp only [hw, ↓reduceDIte, Option.map_eq_some_iff]
      exact ⟨⟨x, hx⟩, M.symm ⟨x, hx⟩ ⟨w, hw⟩ hmw, rfl⟩
    · simp only [hx, ↓reduceDIte] at h; cases h
  · by_cases hx : x ∈ A
    · simp only [hx, ↓reduceDIte, Option.map_eq_some_iff] at h
      obtain ⟨⟨w, hw⟩, hmw, rfl⟩ := h
      exact M.adj ⟨x, hx⟩ ⟨w, hw⟩ hmw
    · simp only [hx, ↓reduceDIte] at h; cases h

/-- Restrict a matching to edges incident to at least one vertex in `S`. -/
private noncomputable def restrictTouching (M : Matching G) (S : Finset V) : Matching G := by
  classical
  refine
    { mate := fun x => match M.mate x with
        | none => none
        | some y => if x ∈ S ∨ y ∈ S then some y else none
      symm := fun x y h => ?_
      adj := fun x y h => ?_ }
  · cases hmx : M.mate x with
    | none => simp [hmx] at h
    | some z =>
      simp only [hmx] at h
      by_cases hs : x ∈ S ∨ z ∈ S
      · rw [if_pos hs] at h
        have hzy : z = y := Option.some.inj h
        subst hzy
        have hmy := M.symm x z hmx
        have hs' : z ∈ S ∨ x ∈ S := hs.symm
        simp [hmy, hs']
      · rw [if_neg hs] at h; cases h
  · cases hmx : M.mate x with
    | none => simp [hmx] at h
    | some z =>
      simp only [hmx] at h
      by_cases hs : x ∈ S ∨ z ∈ S
      · rw [if_pos hs] at h
        have hzy : z = y := Option.some.inj h
        subst hzy; exact M.adj x z hmx
      · rw [if_neg hs] at h; cases h

end Matching

/-- Augment `G` by a new vertex `none : Option V` adjacent to every `some v` with `v ∈ U`. -/
private def augGraph {V : Type} (G : SimpleGraph V) (U : Finset V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | none, some v => v ∈ U
    | some v, none => v ∈ U
    | some u, some v => G.Adj u v
    | none, none => False
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> simp only at h ⊢
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x with
    | none => exact h
    | some v => exact h.ne rfl⟩

private lemma augGraph_degree_none {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) [DecidableRel (augGraph G U).Adj] :
    (augGraph G U).degree none = U.card := by
  classical
  have hset : (augGraph G U).neighborFinset none = U.image Option.some := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x with
    | none => simp [augGraph]
    | some v => simp [augGraph]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset,
    Finset.card_image_of_injective _ (Option.some_injective V)]

private lemma augGraph_degree_some {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) [DecidableRel (augGraph G U).Adj]
    (v : V) :
    (augGraph G U).degree (some v) = G.degree v + if v ∈ U then 1 else 0 := by
  classical
  have hset : (augGraph G U).neighborFinset (some v) =
      (G.neighborFinset v).image Option.some ∪ (if v ∈ U then {none} else ∅) := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x with
    | none =>
      by_cases hv : v ∈ U <;> simp [augGraph, hv]
    | some w =>
      by_cases hv : v ∈ U <;> simp [augGraph, hv]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (Option.some_injective V),
      SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image] at hx1
    obtain ⟨w, _, rfl⟩ := hx1
    split_ifs at hx2 <;> simp at hx2

/-- Convert a complete edge-coloring `c` of `H` to a function on `Sym2` pairs via `Sym2.lift`. -/
private noncomputable def colorOfEdge {W : Type} {H : SimpleGraph W} {k : ℕ}
    (c : PartialEdgeColoring H k) (hcomp : ∀ u v, H.Adj u v → (c.col u v).isSome) :
    H.edgeSet → Fin k := fun e =>
  Sym2.lift ⟨fun u v => (c.col u v).getD ⟨0, by
    by_contra hk
    have hk0 : k = 0 := by omega
    subst hk0
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hs := hcomp a b he
      cases h : c.col a b with
      | none => rw [h] at hs; simp at hs
      | some x => exact Fin.elim0 x⟩,
    fun u v => by simp [c.symm u v]⟩ e.1

private lemma colorOfEdge_mk {W : Type} {H : SimpleGraph W} {k : ℕ}
    (c : PartialEdgeColoring H k) (hcomp : ∀ u v, H.Adj u v → (c.col u v).isSome)
    {u v : W} (hadj : H.Adj u v) {a : Fin k} (hcol : c.col u v = some a) :
    colorOfEdge c hcomp ⟨s(u, v), hadj⟩ = a := by
  simp [colorOfEdge, hcol]

private lemma colorOfEdge_eq_some {W : Type} {H : SimpleGraph W} {k : ℕ}
    (c : PartialEdgeColoring H k) (hcomp : ∀ u v, H.Adj u v → (c.col u v).isSome)
    {u v : W} (hadj : H.Adj u v) :
    c.col u v = some (colorOfEdge c hcomp ⟨s(u, v), hadj⟩) := by
  have hs := hcomp u v hadj
  cases h : c.col u v with
  | none => rw [h] at hs; simp at hs
  | some a => rw [colorOfEdge_mk c hcomp hadj h]

/-- Zero-peel lemma: if `|V| <= 8` and `Delta(G) <= 6`, then `G` has an 8-total coloring. -/
private lemma totalColor_of_zero_peel {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V ≤ 8) (hdeg : ∀ v : V, G.degree v ≤ 6) :
    ∃ (cv : V → Fin 8) (ce : G.edgeSet → Fin 8), IsTotalColoring G cv ce := by
  classical
  let H := augGraph G Finset.univ
  have hHdeg : ∀ x : Option V, H.degree x ≤ 8 := by
    intro x
    cases x with
    | none => rw [augGraph_degree_none, Finset.card_univ]; exact hcard
    | some v => rw [augGraph_degree_some]; simp; have := hdeg v; omega
  have hHindep : ∀ x y : Option V, H.Adj x y → H.degree x < 8 ∨ H.degree y < 8 := by
    intro x y hadj
    cases x with
    | none =>
      cases y with
      | none => exact False.elim hadj
      | some v => right; rw [augGraph_degree_some]; simp; have := hdeg v; omega
    | some v => left; rw [augGraph_degree_some]; simp; have := hdeg v; omega
  obtain ⟨c, hcomp⟩ := PartialEdgeColoring.edgeColor_of_indep_maxDeg H 8 hHdeg hHindep
  let cv : V → Fin 8 := fun v =>
    colorOfEdge c hcomp ⟨s(none, some v), by simp [H, augGraph]⟩
  let ce : G.edgeSet → Fin 8 := fun e =>
    colorOfEdge c hcomp ⟨Sym2.map Option.some e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v => exact he⟩
  refine ⟨cv, ce, ?_, ?_, ?_⟩
  · intro u v hadj heq
    have h1 := colorOfEdge_eq_some c hcomp (u := none) (v := some u) (by simp [H, augGraph])
    have h2 := colorOfEdge_eq_some c hcomp (u := none) (v := some v) (by simp [H, augGraph])
    have hsu : some u = some v := c.proper none (some u) (some v) (cv u) h1 (heq ▸ h2)
    exact hadj.ne (Option.some.inj hsu)
  · rintro ⟨e, he⟩ ⟨f, hf⟩ hne ⟨v, hve, hvf⟩ heq
    induction e using Sym2.ind with
    | _ u1 v1 =>
      induction f using Sym2.ind with
      | _ u2 v2 =>
        have h1 : v = u1 ∨ v = v1 := Sym2.mem_iff.1 hve
        have h2 : v = u2 ∨ v = v2 := Sym2.mem_iff.1 hvf
        have hmk : ∀ a b (hab : G.Adj a b),
            ce ⟨s(a, b), hab⟩ = colorOfEdge c hcomp ⟨s(some a, some b), hab⟩ := fun _ _ _ => rfl
        -- Orient both edges from `v`
        have hex1 : ∃ w1, s(u1, v1) = s(v, w1) ∧ G.Adj v w1 := by
          rcases h1 with rfl | rfl
          · exact ⟨v1, rfl, he⟩
          · exact ⟨u1, Sym2.eq_swap, he.symm⟩
        have hex2 : ∃ w2, s(u2, v2) = s(v, w2) ∧ G.Adj v w2 := by
          rcases h2 with rfl | rfl
          · exact ⟨v2, rfl, hf⟩
          · exact ⟨u2, Sym2.eq_swap, hf.symm⟩
        obtain ⟨w1, hsw1, hadj1⟩ := hex1
        obtain ⟨w2, hsw2, hadj2⟩ := hex2
        have hce1 : ce ⟨s(u1, v1), he⟩ = colorOfEdge c hcomp ⟨s(some v, some w1), hadj1⟩ := by
          have : (⟨s(u1, v1), he⟩ : G.edgeSet) = ⟨s(v, w1), hadj1⟩ := Subtype.ext hsw1
          rw [this]; rfl
        have hce2 : ce ⟨s(u2, v2), hf⟩ = colorOfEdge c hcomp ⟨s(some v, some w2), hadj2⟩ := by
          have : (⟨s(u2, v2), hf⟩ : G.edgeSet) = ⟨s(v, w2), hadj2⟩ := Subtype.ext hsw2
          rw [this]; rfl
        have hc1 := colorOfEdge_eq_some c hcomp (u := some v) (v := some w1) hadj1
        have hc2 := colorOfEdge_eq_some c hcomp (u := some v) (v := some w2) hadj2
        rw [← hce1] at hc1
        rw [← hce2, ← heq] at hc2
        have hw : some w1 = some w2 := c.proper (some v) (some w1) (some w2) _ hc1 hc2
        have hw' : w1 = w2 := Option.some.inj hw
        exact hne (Subtype.ext (hsw1.trans ((congrArg (s(v, ·)) hw').trans hsw2.symm)))
  · rintro ⟨e, he⟩ v hve heq
    induction e using Sym2.ind with
    | _ u1 v1 =>
      have hex1 : ∃ w1, s(u1, v1) = s(v, w1) ∧ G.Adj v w1 := by
        rcases Sym2.mem_iff.1 hve with rfl | rfl
        · exact ⟨v1, rfl, he⟩
        · exact ⟨u1, Sym2.eq_swap, he.symm⟩
      obtain ⟨w1, hsw1, hadj1⟩ := hex1
      have hce1 : ce ⟨s(u1, v1), he⟩ = colorOfEdge c hcomp ⟨s(some v, some w1), hadj1⟩ := by
        have : (⟨s(u1, v1), he⟩ : G.edgeSet) = ⟨s(v, w1), hadj1⟩ := Subtype.ext hsw1
        rw [this]; rfl
      have hc1 := colorOfEdge_eq_some c hcomp (u := some v) (v := some w1) hadj1
      have hcv := colorOfEdge_eq_some c hcomp (u := some v) (v := none) (by simp [H, augGraph])
      have hcv_eq : colorOfEdge c hcomp ⟨s(some v, none), by simp [H, augGraph]⟩ = cv v := by
        dsimp only [cv]; congr 1; exact Subtype.ext Sym2.eq_swap
      rw [← hce1] at hc1
      rw [hcv_eq, ← heq] at hcv
      have hne_opt := c.proper (some v) (some w1) none _ hc1 hcv
      cases hne_opt

/-- One-peel lemma: peel one independent set `I0` and one matching `M0` avoiding `I0` so that
    `|V \ I0| <= 7` and `G - M0` has `deg <= 5` on `V \ I0` and `deg <= 6` on `I0`. -/
private lemma totalColor_of_one_peel {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (I0 : Finset V) (hI0 : ∀ u ∈ I0, ∀ v ∈ I0, ¬ G.Adj u v)
    (M0 : Matching G) (hM0_av : ∀ v ∈ I0, M0.mate v = none)
    (hUcard : (Finset.univ \ I0).card ≤ 7)
    (hdeg_all : ∀ v : V, G.degree v ≤ 6)
    (hcov : ∀ v ∈ Finset.univ \ I0, G.degree v = 6 → (M0.mate v).isSome) :
    ∃ (cv : V → Fin 8) (ce : G.edgeSet → Fin 8), IsTotalColoring G cv ce := by
  classical
  let U := Finset.univ \ I0
  let G1 := Matching.without G M0
  let H := augGraph G1 U
  have hG1_le : ∀ v : V, G1.degree v ≤ 6 := fun v => le_trans (M0.degree_without_le v) (hdeg_all v)
  have hG1_U : ∀ v ∈ U, G1.degree v ≤ 5 := by
    intro v hv
    by_cases h6 : G.degree v = 6
    · have hs := hcov v hv h6
      cases hm : M0.mate v with
      | none => rw [hm] at hs; simp at hs
      | some w => rw [M0.degree_without_of_some hm]; omega
    · have hle : G1.degree v ≤ G.degree v := by convert M0.degree_without_le v
      have := hdeg_all v; omega
  have hHdeg : ∀ x : Option V, H.degree x ≤ 7 := by
    intro x
    cases x with
    | none => rw [augGraph_degree_none]; exact hUcard
    | some v =>
      rw [augGraph_degree_some]
      by_cases hv : v ∈ U
      · rw [if_pos hv]; have := hG1_U v hv; omega
      · rw [if_neg hv]; have := hG1_le v; omega
  have hHindep : ∀ x y : Option V, H.Adj x y → H.degree x < 7 ∨ H.degree y < 7 := by
    intro x y hadj
    cases x with
    | none =>
      cases y with
      | none => exact False.elim hadj
      | some v =>
        right; rw [augGraph_degree_some]
        have hv : v ∈ U := hadj
        rw [if_pos hv]; have := hG1_U v hv; omega
    | some v =>
      left; rw [augGraph_degree_some]
      by_cases hv : v ∈ U
      · rw [if_pos hv]; have := hG1_U v hv; omega
      · rw [if_neg hv]; have := hG1_le v; omega
  obtain ⟨c, hcomp⟩ := PartialEdgeColoring.edgeColor_of_indep_maxDeg H 7 hHdeg hHindep
  let emb : Fin 7 → Fin 8 := Fin.castSucc
  let c7 : Fin 8 := ⟨7, by decide⟩
  have hemb_ne : ∀ a : Fin 7, emb a ≠ c7 := fun a h => by
    have := congrArg Fin.val h; simp [emb, c7] at this; omega
  have hemb_inj : Function.Injective emb := Fin.castSucc_injective 7
  let cv : V → Fin 8 := fun v =>
    if hv : v ∈ U then emb (colorOfEdge c hcomp ⟨s(none, some v), hv⟩) else c7
  let ce : G.edgeSet → Fin 8 := fun e =>
    if he : e.1 ∈ G1.edgeSet then
      emb (colorOfEdge c hcomp ⟨Sym2.map Option.some e.1, by
        rcases e with ⟨e, _⟩
        induction e using Sym2.ind with
        | _ u v => exact he⟩)
    else c7
  have hnot_G1 : ∀ {u v : V}, G.Adj u v → s(u, v) ∉ G1.edgeSet → M0.mate u = some v := by
    intro u v hadj hnot
    by_contra hne
    exact hnot ⟨hadj, hne⟩
  refine ⟨cv, ce, ?_, ?_, ?_⟩
  · intro u v hadj heq
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
    · simp only [cv, hu, hv, ↓reduceDIte] at heq
      have heq' := hemb_inj heq
      have h1 := colorOfEdge_eq_some c hcomp (u := none) (v := some u) hu
      have h2 := colorOfEdge_eq_some c hcomp (u := none) (v := some v) hv
      have hsu := c.proper none (some u) (some v) _ h1 (heq' ▸ h2)
      exact hadj.ne (Option.some.inj hsu)
    · simp only [cv, hu, hv, ↓reduceDIte] at heq; exact hemb_ne _ heq
    · simp only [cv, hu, hv, ↓reduceDIte] at heq; exact (hemb_ne _ heq.symm)
    · have huI : u ∈ I0 := by simp [U] at hu; exact hu
      have hvI : v ∈ I0 := by simp [U] at hv; exact hv
      exact hI0 u huI v hvI hadj
  · rintro ⟨e, he⟩ ⟨f, hf⟩ hne ⟨v, hve, hvf⟩ heq
    induction e using Sym2.ind with
    | _ u1 v1 =>
      induction f using Sym2.ind with
      | _ u2 v2 =>
        have hex1 : ∃ w1, s(u1, v1) = s(v, w1) ∧ G.Adj v w1 := by
          rcases Sym2.mem_iff.1 hve with rfl | rfl
          · exact ⟨v1, rfl, he⟩
          · exact ⟨u1, Sym2.eq_swap, he.symm⟩
        have hex2 : ∃ w2, s(u2, v2) = s(v, w2) ∧ G.Adj v w2 := by
          rcases Sym2.mem_iff.1 hvf with rfl | rfl
          · exact ⟨v2, rfl, hf⟩
          · exact ⟨u2, Sym2.eq_swap, hf.symm⟩
        obtain ⟨w1, hsw1, hadj1⟩ := hex1
        obtain ⟨w2, hsw2, hadj2⟩ := hex2
        by_cases h1 : s(u1, v1) ∈ G1.edgeSet <;> by_cases h2 : s(u2, v2) ∈ G1.edgeSet
        · simp only [ce, h1, h2, ↓reduceDIte] at heq
          have heq' := hemb_inj heq
          have hg1 : G1.Adj v w1 := by rwa [hsw1] at h1
          have hg2 : G1.Adj v w2 := by rwa [hsw2] at h2
          have hce1 : colorOfEdge c hcomp ⟨Sym2.map Option.some s(u1, v1), h1⟩ =
              colorOfEdge c hcomp ⟨s(some v, some w1), hg1⟩ := by
            congr 1; exact Subtype.ext (by show Sym2.map Option.some s(u1, v1) = s(some v, some w1); rw [hsw1]; rfl)
          have hce2 : colorOfEdge c hcomp ⟨Sym2.map Option.some s(u2, v2), h2⟩ =
              colorOfEdge c hcomp ⟨s(some v, some w2), hg2⟩ := by
            congr 1; exact Subtype.ext (by show Sym2.map Option.some s(u2, v2) = s(some v, some w2); rw [hsw2]; rfl)
          have hc1 := colorOfEdge_eq_some c hcomp (u := some v) (v := some w1) hg1
          have hc2 := colorOfEdge_eq_some c hcomp (u := some v) (v := some w2) hg2
          rw [← hce1] at hc1
          rw [← hce2, ← heq'] at hc2
          have hw := Option.some.inj (c.proper (some v) (some w1) (some w2) _ hc1 hc2)
          exact hne (Subtype.ext (hsw1.trans ((congrArg (s(v, ·)) hw).trans hsw2.symm)))
        · simp only [ce, h1, h2, ↓reduceDIte] at heq; exact hemb_ne _ heq
        · simp only [ce, h1, h2, ↓reduceDIte] at heq; exact hemb_ne _ heq.symm
        · have hm1 : M0.mate v = some w1 := hnot_G1 hadj1 (by rwa [← hsw1])
          have hm2 : M0.mate v = some w2 := hnot_G1 hadj2 (by rwa [← hsw2])
          have hw : w1 = w2 := Option.some.inj (hm1.symm.trans hm2)
          exact hne (Subtype.ext (hsw1.trans ((congrArg (s(v, ·)) hw).trans hsw2.symm)))
  · rintro ⟨e, he⟩ v hve heq
    induction e using Sym2.ind with
    | _ u1 v1 =>
      have hex1 : ∃ w1, s(u1, v1) = s(v, w1) ∧ G.Adj v w1 := by
        rcases Sym2.mem_iff.1 hve with rfl | rfl
        · exact ⟨v1, rfl, he⟩
        · exact ⟨u1, Sym2.eq_swap, he.symm⟩
      obtain ⟨w1, hsw1, hadj1⟩ := hex1
      by_cases h1 : s(u1, v1) ∈ G1.edgeSet <;> by_cases hv : v ∈ U
      · simp only [ce, cv, h1, hv, ↓reduceDIte] at heq
        have heq' := hemb_inj heq
        have hg1 : G1.Adj v w1 := by rwa [hsw1] at h1
        have hce1 : colorOfEdge c hcomp ⟨Sym2.map Option.some s(u1, v1), h1⟩ =
            colorOfEdge c hcomp ⟨s(some v, some w1), hg1⟩ := by
          congr 1; exact Subtype.ext (by show Sym2.map Option.some s(u1, v1) = s(some v, some w1); rw [hsw1]; rfl)
        have hc1 := colorOfEdge_eq_some c hcomp (u := some v) (v := some w1) hg1
        have hcv := colorOfEdge_eq_some c hcomp (u := some v) (v := none) hv
        have hcv_eq : colorOfEdge c hcomp ⟨s(some v, none), hv⟩ =
            colorOfEdge c hcomp ⟨s(none, some v), hv⟩ := by
          congr 1; exact Subtype.ext Sym2.eq_swap
        rw [← hce1] at hc1
        rw [hcv_eq, ← heq'] at hcv
        cases c.proper (some v) (some w1) none _ hc1 hcv
      · simp only [ce, cv, h1, hv, ↓reduceDIte] at heq; exact hemb_ne _ heq
      · simp only [ce, cv, h1, hv, ↓reduceDIte] at heq; exact hemb_ne _ heq.symm
      · have hvI : v ∈ I0 := by simp [U] at hv; exact hv
        have hm1 : M0.mate v = some w1 := hnot_G1 hadj1 (by rwa [← hsw1])
        rw [hM0_av v hvI] at hm1; cases hm1

/-- Two-peel lemma: peel disjoint independent sets `I0, I1` with matchings `M0 ⊆ G - I0` and
    `M1 ⊆ (G - M0) - I1` so that `|U| <= 6`, every `u ∈ U` has `deg_{G2}(u) <= 4`, and the
    degree-6 vertices of `G2` (all in `I0 ∪ I1`) form an independent set in `G2`. -/
private lemma totalColor_of_two_peel {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (I0 I1 : Finset V) (_hdisj : Disjoint I0 I1)
    (hI0 : ∀ u ∈ I0, ∀ v ∈ I0, ¬ G.Adj u v)
    (hI1 : ∀ u ∈ I1, ∀ v ∈ I1, ¬ G.Adj u v)
    (M0 : Matching G) (hM0_av : ∀ v ∈ I0, M0.mate v = none)
    (M1 : Matching (Matching.without G M0)) (hM1_av : ∀ v ∈ I1, M1.mate v = none)
    [DecidableRel (Matching.without (Matching.without G M0) M1).Adj]
    (hUcard : (Finset.univ \ (I0 ∪ I1)).card ≤ 6)
    (hdeg_all : ∀ v : V, G.degree v ≤ 6)
    (hdeg_U : ∀ v ∈ Finset.univ \ (I0 ∪ I1),
      (Matching.without (Matching.without G M0) M1).degree v ≤ 4)
    (hdeg6_indep : ∀ u v : V, (Matching.without (Matching.without G M0) M1).Adj u v →
      (Matching.without (Matching.without G M0) M1).degree u < 6 ∨
      (Matching.without (Matching.without G M0) M1).degree v < 6) :
    ∃ (cv : V → Fin 8) (ce : G.edgeSet → Fin 8), IsTotalColoring G cv ce := by
  classical
  let U := Finset.univ \ (I0 ∪ I1)
  let G1 := Matching.without G M0
  let G2 := Matching.without G1 M1
  let H := augGraph G2 U
  have hG2_le : ∀ v : V, G2.degree v ≤ 6 := fun v =>
    le_trans (M1.degree_without_le v) (le_trans (M0.degree_without_le v) (hdeg_all v))
  have hG2_U : ∀ v ∈ U, G2.degree v ≤ 4 := fun v hv => by convert hdeg_U v hv
  have hG2_indep : ∀ u v : V, G2.Adj u v → G2.degree u < 6 ∨ G2.degree v < 6 := by
    intro u v hadj
    convert hdeg6_indep u v hadj
  have hHdeg : ∀ x : Option V, H.degree x ≤ 6 := by
    intro x
    cases x with
    | none => rw [augGraph_degree_none]; exact hUcard
    | some v =>
      rw [augGraph_degree_some]
      by_cases hv : v ∈ U
      · rw [if_pos hv]; have := hG2_U v hv; omega
      · rw [if_neg hv]; have := hG2_le v; omega
  have hHindep : ∀ x y : Option V, H.Adj x y → H.degree x < 6 ∨ H.degree y < 6 := by
    intro x y hadj
    cases x with
    | none =>
      cases y with
      | none => exact False.elim hadj
      | some v =>
        right; rw [augGraph_degree_some]
        have hv : v ∈ U := hadj
        rw [if_pos hv]; have := hG2_U v hv; omega
    | some u =>
      cases y with
      | none =>
        left; rw [augGraph_degree_some]
        have hu : u ∈ U := hadj
        rw [if_pos hu]; have := hG2_U u hu; omega
      | some v =>
        have hlt := hG2_indep u v hadj
        rcases hlt with hu6 | hv6
        · left; rw [augGraph_degree_some]
          by_cases hu : u ∈ U
          · rw [if_pos hu]; have := hG2_U u hu; omega
          · rw [if_neg hu]; omega
        · right; rw [augGraph_degree_some]
          by_cases hv : v ∈ U
          · rw [if_pos hv]; have := hG2_U v hv; omega
          · rw [if_neg hv]; omega
  obtain ⟨c, hcomp⟩ := PartialEdgeColoring.edgeColor_of_indep_maxDeg H 6 hHdeg hHindep
  let emb : Fin 6 → Fin 8 := fun a => ⟨a.val, by omega⟩
  let c6 : Fin 8 := ⟨6, by decide⟩
  let c7 : Fin 8 := ⟨7, by decide⟩
  have hemb_ne6 : ∀ a : Fin 6, emb a ≠ c6 := fun a h => by
    have := congrArg (Fin.val : Fin 8 → ℕ) h; simp [emb, c6] at this; omega
  have hemb_ne7 : ∀ a : Fin 6, emb a ≠ c7 := fun a h => by
    have := congrArg (Fin.val : Fin 8 → ℕ) h; simp [emb, c7] at this; omega
  have hc67 : c6 ≠ c7 := by decide
  have hemb_inj : Function.Injective emb := fun a b h =>
    Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) h)
  let cv : V → Fin 8 := fun v =>
    if hv : v ∈ U then emb (colorOfEdge c hcomp ⟨s(none, some v), hv⟩)
    else if v ∈ I0 then c6 else c7
  let ce : G.edgeSet → Fin 8 := fun e =>
    if h2 : e.1 ∈ G2.edgeSet then
      emb (colorOfEdge c hcomp ⟨Sym2.map Option.some e.1, by
        rcases e with ⟨e, _⟩
        induction e using Sym2.ind with
        | _ u v => exact h2⟩)
    else if e.1 ∈ G1.edgeSet then c7 else c6
  have hnot_G1 : ∀ {u v : V}, G.Adj u v → s(u, v) ∉ G1.edgeSet → M0.mate u = some v := by
    intro u v hadj hnot
    by_contra hne
    exact hnot ⟨hadj, hne⟩
  have hnot_G2 : ∀ {u v : V}, s(u, v) ∈ G1.edgeSet → s(u, v) ∉ G2.edgeSet → M1.mate u = some v := by
    intro u v hg1 hnot
    by_contra hne
    exact hnot ⟨hg1, hne⟩
  have hmem_I1 : ∀ {v : V}, v ∉ U → v ∉ I0 → v ∈ I1 := by
    intro v hvU hv0
    simp only [U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and] at hvU
    tauto
  refine ⟨cv, ce, ?_, ?_, ?_⟩
  · intro u v hadj heq
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
    · simp only [cv, hu, hv, ↓reduceDIte] at heq
      have heq' := hemb_inj heq
      have h1 := colorOfEdge_eq_some c hcomp (u := none) (v := some u) hu
      have h2 := colorOfEdge_eq_some c hcomp (u := none) (v := some v) hv
      exact hadj.ne (Option.some.inj (c.proper none (some u) (some v) _ h1 (heq' ▸ h2)))
    · simp only [cv, hu, hv, ↓reduceDIte] at heq
      split_ifs at heq
      · exact hemb_ne6 _ heq
      · exact hemb_ne7 _ heq
    · simp only [cv, hu, hv, ↓reduceDIte] at heq
      split_ifs at heq
      · exact hemb_ne6 _ heq.symm
      · exact hemb_ne7 _ heq.symm
    · simp only [cv, hu, hv, ↓reduceDIte] at heq
      by_cases hu0 : u ∈ I0 <;> by_cases hv0 : v ∈ I0
      · exact hI0 u hu0 v hv0 hadj
      · simp only [hu0, hv0, ↓reduceIte] at heq; exact hc67 heq
      · simp only [hu0, hv0, ↓reduceIte] at heq; exact hc67 heq.symm
      · exact hI1 u (hmem_I1 hu hu0) v (hmem_I1 hv hv0) hadj
  · rintro ⟨e, he⟩ ⟨f, hf⟩ hne ⟨v, hve, hvf⟩ heq
    induction e using Sym2.ind with
    | _ u1 v1 =>
      induction f using Sym2.ind with
      | _ u2 v2 =>
        have hex1 : ∃ w1, s(u1, v1) = s(v, w1) ∧ G.Adj v w1 := by
          rcases Sym2.mem_iff.1 hve with rfl | rfl
          · exact ⟨v1, rfl, he⟩
          · exact ⟨u1, Sym2.eq_swap, he.symm⟩
        have hex2 : ∃ w2, s(u2, v2) = s(v, w2) ∧ G.Adj v w2 := by
          rcases Sym2.mem_iff.1 hvf with rfl | rfl
          · exact ⟨v2, rfl, hf⟩
          · exact ⟨u2, Sym2.eq_swap, hf.symm⟩
        obtain ⟨w1, hsw1, hadj1⟩ := hex1
        obtain ⟨w2, hsw2, hadj2⟩ := hex2
        by_cases h1 : s(u1, v1) ∈ G2.edgeSet <;> by_cases h2 : s(u2, v2) ∈ G2.edgeSet
        · simp only [ce, h1, h2, ↓reduceDIte] at heq
          have heq' := hemb_inj heq
          have hg1 : G2.Adj v w1 := by rwa [hsw1] at h1
          have hg2 : G2.Adj v w2 := by rwa [hsw2] at h2
          have hce1 : colorOfEdge c hcomp ⟨Sym2.map Option.some s(u1, v1), h1⟩ =
              colorOfEdge c hcomp ⟨s(some v, some w1), hg1⟩ := by
            congr 1; exact Subtype.ext (by show Sym2.map Option.some s(u1, v1) = s(some v, some w1); rw [hsw1]; rfl)
          have hce2 : colorOfEdge c hcomp ⟨Sym2.map Option.some s(u2, v2), h2⟩ =
              colorOfEdge c hcomp ⟨s(some v, some w2), hg2⟩ := by
            congr 1; exact Subtype.ext (by show Sym2.map Option.some s(u2, v2) = s(some v, some w2); rw [hsw2]; rfl)
          have hc1 := colorOfEdge_eq_some c hcomp (u := some v) (v := some w1) hg1
          have hc2 := colorOfEdge_eq_some c hcomp (u := some v) (v := some w2) hg2
          rw [← hce1] at hc1
          rw [← hce2, ← heq'] at hc2
          have hw := Option.some.inj (c.proper (some v) (some w1) (some w2) _ hc1 hc2)
          exact hne (Subtype.ext (hsw1.trans ((congrArg (s(v, ·)) hw).trans hsw2.symm)))
        · simp only [ce, h1, h2, ↓reduceDIte] at heq
          split_ifs at heq
          · exact hemb_ne7 _ heq
          · exact hemb_ne6 _ heq
        · simp only [ce, h1, h2, ↓reduceDIte] at heq
          split_ifs at heq
          · exact hemb_ne7 _ heq.symm
          · exact hemb_ne6 _ heq.symm
        · simp only [ce, h1, h2, ↓reduceDIte] at heq
          by_cases g1 : s(u1, v1) ∈ G1.edgeSet <;> by_cases g2 : s(u2, v2) ∈ G1.edgeSet
          · have hm1 : M1.mate v = some w1 := hnot_G2 (by rwa [← hsw1]) (by rwa [← hsw1])
            have hm2 : M1.mate v = some w2 := hnot_G2 (by rwa [← hsw2]) (by rwa [← hsw2])
            have hw : w1 = w2 := Option.some.inj (hm1.symm.trans hm2)
            exact hne (Subtype.ext (hsw1.trans ((congrArg (s(v, ·)) hw).trans hsw2.symm)))
          · simp only [g1, g2, ↓reduceIte] at heq; exact hc67 heq.symm
          · simp only [g1, g2, ↓reduceIte] at heq; exact hc67 heq
          · have hm1 : M0.mate v = some w1 := hnot_G1 hadj1 (by rwa [← hsw1])
            have hm2 : M0.mate v = some w2 := hnot_G1 hadj2 (by rwa [← hsw2])
            have hw : w1 = w2 := Option.some.inj (hm1.symm.trans hm2)
            exact hne (Subtype.ext (hsw1.trans ((congrArg (s(v, ·)) hw).trans hsw2.symm)))
  · rintro ⟨e, he⟩ v hve heq
    induction e using Sym2.ind with
    | _ u1 v1 =>
      have hex1 : ∃ w1, s(u1, v1) = s(v, w1) ∧ G.Adj v w1 := by
        rcases Sym2.mem_iff.1 hve with rfl | rfl
        · exact ⟨v1, rfl, he⟩
        · exact ⟨u1, Sym2.eq_swap, he.symm⟩
      obtain ⟨w1, hsw1, hadj1⟩ := hex1
      by_cases h1 : s(u1, v1) ∈ G2.edgeSet <;> by_cases hv : v ∈ U
      · simp only [ce, cv, h1, hv, ↓reduceDIte] at heq
        have heq' := hemb_inj heq
        have hg1 : G2.Adj v w1 := by rwa [hsw1] at h1
        have hce1 : colorOfEdge c hcomp ⟨Sym2.map Option.some s(u1, v1), h1⟩ =
            colorOfEdge c hcomp ⟨s(some v, some w1), hg1⟩ := by
          congr 1; exact Subtype.ext (by show Sym2.map Option.some s(u1, v1) = s(some v, some w1); rw [hsw1]; rfl)
        have hc1 := colorOfEdge_eq_some c hcomp (u := some v) (v := some w1) hg1
        have hcv := colorOfEdge_eq_some c hcomp (u := some v) (v := none) hv
        have hcv_eq : colorOfEdge c hcomp ⟨s(some v, none), hv⟩ =
            colorOfEdge c hcomp ⟨s(none, some v), hv⟩ := by
          congr 1; exact Subtype.ext Sym2.eq_swap
        rw [← hce1] at hc1
        rw [hcv_eq, ← heq'] at hcv
        cases c.proper (some v) (some w1) none _ hc1 hcv
      · simp only [ce, cv, h1, hv, ↓reduceDIte] at heq
        split_ifs at heq
        · exact hemb_ne6 _ heq
        · exact hemb_ne7 _ heq
      · simp only [ce, cv, h1, hv, ↓reduceDIte] at heq
        split_ifs at heq
        · exact hemb_ne7 _ heq.symm
        · exact hemb_ne6 _ heq.symm
      · simp only [ce, cv, h1, hv, ↓reduceDIte] at heq
        by_cases g1 : s(u1, v1) ∈ G1.edgeSet <;> by_cases hv0 : v ∈ I0
        · simp only [g1, hv0, ↓reduceIte] at heq; exact hc67 heq.symm
        · have hv1 : v ∈ I1 := hmem_I1 hv hv0
          have hm1 : M1.mate v = some w1 := hnot_G2 (by rwa [← hsw1]) (by rwa [← hsw1])
          rw [hM1_av v hv1] at hm1; cases hm1
        · have hm0 : M0.mate v = some w1 := hnot_G1 hadj1 (by rwa [← hsw1])
          rw [hM0_av v hv0] at hm0; cases hm0
        · simp only [g1, hv0, ↓reduceIte] at heq; exact hc67 heq

/-- Restrict a total coloring from a supergraph `G' >= G`. -/
private lemma totalColor_of_le {V α : Type} {G G' : SimpleGraph V} (hle : G ≤ G')
    {cv : V → α} {ce : G'.edgeSet → α} (ht : IsTotalColoring G' cv ce) :
    IsTotalColoring G cv (fun e => ce ⟨e.1, SimpleGraph.edgeSet_mono hle e.2⟩) := by
  refine ⟨fun u v h => ht.1 u v (hle h), ?_, ?_⟩
  · intro e f hne hsh
    exact ht.2.1 ⟨e.1, SimpleGraph.edgeSet_mono hle e.2⟩
      ⟨f.1, SimpleGraph.edgeSet_mono hle f.2⟩
      (fun h => hne (Subtype.ext (congrArg (Subtype.val : G'.edgeSet → Sym2 V) h))) hsh
  · intro e v hv
    exact ht.2.2 ⟨e.1, SimpleGraph.edgeSet_mono hle e.2⟩ v hv

/-- Every graph `G` with `Delta(G) <= 6` extends to a maximal `Delta <= 6` supergraph `G' >= G`,
    in which the set of vertices of degree `< 6` forms a clique. -/
private lemma exists_maximal_le6 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 6) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      G ≤ G' ∧ (∀ v : V, G'.degree v ≤ 6) ∧
      (∀ u v : V, u ≠ v → G'.degree u < 6 → G'.degree v < 6 → G'.Adj u v) := by
  classical
  let slack : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], ℕ := fun H _ =>
    ∑ v : V, (6 - H.degree v)
  suffices h : ∀ s (H : SimpleGraph V) [DecidableRel H.Adj],
      (∀ v : V, H.degree v ≤ 6) → slack H ≤ s →
      ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
        H ≤ G' ∧ (∀ v : V, G'.degree v ≤ 6) ∧
        (∀ u v : V, u ≠ v → G'.degree u < 6 → G'.degree v < 6 → G'.Adj u v) by
    exact h _ G hdeg le_rfl
  intro s
  induction s with
  | zero =>
    intro H _ hHdeg hslack
    refine ⟨H, inferInstance, le_rfl, hHdeg, fun u v _ hu _ => ?_⟩
    have h0 : 6 - H.degree u ≤ ∑ x : V, (6 - H.degree x) :=
      Finset.single_le_sum (f := fun x => 6 - H.degree x) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ u)
    change ∑ x : V, (6 - H.degree x) ≤ 0 at hslack
    omega
  | succ m ih =>
    intro H _ hHdeg hslack
    by_cases hclq : ∀ u v : V, u ≠ v → H.degree u < 6 → H.degree v < 6 → H.Adj u v
    · exact ⟨H, inferInstance, le_rfl, hHdeg, hclq⟩
    · push Not at hclq
      obtain ⟨u, v, huv, hdu, hdv, hnot⟩ := hclq
      let H1 : SimpleGraph V := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
      have hHle : H ≤ H1 := le_sup_left
      have hH1_adj : ∀ x y, H1.Adj x y ↔ H.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
        intro x y
        simp only [H1, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
          Sym2.eq_iff]
        constructor
        · rintro (h | ⟨h | h, _⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
          · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩
      have hdeg_u : H1.degree u = H.degree u + 1 := by
        have hset : H1.neighborFinset u = insert v (H.neighborFinset u) := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hH1_adj]
          constructor
          · rintro (h | ⟨_, rfl⟩ | ⟨huv', _⟩)
            · exact Or.inr h
            · exact Or.inl rfl
            · exact absurd huv' huv
          · rintro (rfl | h)
            · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
            · exact Or.inl h
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem,
          SimpleGraph.card_neighborFinset_eq_degree]
        rwa [SimpleGraph.mem_neighborFinset]
      have hdeg_v : H1.degree v = H.degree v + 1 := by
        have hset : H1.neighborFinset v = insert u (H.neighborFinset v) := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hH1_adj]
          constructor
          · rintro (h | ⟨hvu, _⟩ | ⟨_, rfl⟩)
            · exact Or.inr h
            · exact absurd hvu huv.symm
            · exact Or.inl rfl
          · rintro (rfl | h)
            · exact Or.inr (Or.inr ⟨trivial, rfl⟩)
            · exact Or.inl h
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem,
          SimpleGraph.card_neighborFinset_eq_degree]
        rw [SimpleGraph.mem_neighborFinset]
        exact fun h => hnot h.symm
      have hdeg_other : ∀ w : V, w ≠ u → w ≠ v → H1.degree w = H.degree w := by
        intro w hwu hwv
        have hset : H1.neighborFinset w = H.neighborFinset w := by
          ext x
          simp only [SimpleGraph.mem_neighborFinset, hH1_adj, hwu, hwv, false_and, or_false]
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hset,
          SimpleGraph.card_neighborFinset_eq_degree]
      have hH1deg : ∀ w : V, H1.degree w ≤ 6 := by
        intro w
        by_cases hwu : w = u
        · subst hwu; omega
        · by_cases hwv : w = v
          · subst hwv; omega
          · rw [hdeg_other w hwu hwv]; exact hHdeg w
      have hslack_lt : slack H1 < slack H := by
        apply Finset.sum_lt_sum
        · intro w _
          by_cases hwu : w = u
          · subst hwu; omega
          · by_cases hwv : w = v
            · subst hwv; omega
            · rw [hdeg_other w hwu hwv]
        · exact ⟨u, Finset.mem_univ u, by omega⟩
      obtain ⟨G', hdec', hle', hdeg', hclq'⟩ := ih H1 hH1deg (by omega)
      exact ⟨G', hdec', le_trans hHle hle', hdeg', hclq'⟩

/-- Extend an 8-total coloring across deletion of an isolated vertex `v0`. -/
private lemma totalColor_of_isolated {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v0 : V} (hiso : G.degree v0 = 0)
    (hind : ∃ (cv : {v : V // v ≠ v0} → Fin 8)
      (ce : (G.induce {v : V | v ≠ v0}).edgeSet → Fin 8),
      IsTotalColoring (G.induce {v : V | v ≠ v0}) cv ce) :
    ∃ (cv : V → Fin 8) (ce : G.edgeSet → Fin 8), IsTotalColoring G cv ce := by
  classical
  obtain ⟨cv', ce', h1, h2, h3⟩ := hind
  have hnot_adj : ∀ w : V, ¬ G.Adj v0 w := by
    intro w hadj
    have hpos : 0 < G.degree v0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.2 ⟨w, (SimpleGraph.mem_neighborFinset G v0 w).2 hadj⟩
    omega
  have hmem_ne : ∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → v ≠ v0 := by
    rintro ⟨e, he⟩ v hve rfl
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.1 hve with rfl | rfl
      · exact hnot_adj b he
      · exact hnot_adj a he.symm
  let cv : V → Fin 8 := fun v => if hv : v ≠ v0 then cv' ⟨v, hv⟩ else 0
  let liftEdge : G.edgeSet → (G.induce {v : V | v ≠ v0}).edgeSet := fun e =>
    ⟨Sym2.pmap (fun x hx => ⟨x, hx⟩) e.1 (fun x hx => hmem_ne e x hx), by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        show G.Adj a b
        exact he⟩
  have hlift_val : ∀ (e : G.edgeSet) (v : V) (hv : v ≠ v0),
      v ∈ (e : Sym2 V) → (⟨v, hv⟩ : {x : V // x ≠ v0}) ∈ (liftEdge e).1 := by
    rintro ⟨e, he⟩ v hv hve
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.1 hve with rfl | rfl <;> simp [liftEdge]
  have hlift_inj : Function.Injective liftEdge := by
    rintro ⟨e, he⟩ ⟨f, hf⟩ heq
    have hval := congrArg (fun x : (G.induce {v : V | v ≠ v0}).edgeSet =>
      Sym2.map Subtype.val x.1) heq
    have hmap : ∀ (g : G.edgeSet), Sym2.map Subtype.val (liftEdge g).1 = g.1 := by
      rintro ⟨g, hg⟩
      induction g using Sym2.ind with
      | _ a b => rfl
    rw [hmap ⟨e, he⟩, hmap ⟨f, hf⟩] at hval
    exact Subtype.ext hval
  refine ⟨cv, fun e => ce' (liftEdge e), ?_, ?_, ?_⟩
  · intro u v hadj
    have hu : u ≠ v0 := fun h => hnot_adj v (h ▸ hadj)
    have hv : v ≠ v0 := fun h => hnot_adj u (h ▸ hadj.symm)
    dsimp only [cv]; rw [dif_pos hu, dif_pos hv]
    exact h1 ⟨u, hu⟩ ⟨v, hv⟩ hadj
  · intro e f hne ⟨v, hve, hvf⟩
    have hv : v ≠ v0 := hmem_ne e v hve
    exact h2 (liftEdge e) (liftEdge f) (fun h => hne (hlift_inj h))
      ⟨⟨v, hv⟩, hlift_val e v hv hve, hlift_val f v hv hvf⟩
  · intro e v hve
    have hv : v ≠ v0 := hmem_ne e v hve
    dsimp only [cv]; rw [dif_pos hv]
    exact h3 (liftEdge e) ⟨v, hv⟩ (hlift_val e v hv hve)

/- ============================================================================
   Section 3: Elementary Matching Lemmas on <= 8 Vertices
   ============================================================================ -/

namespace Matching

private noncomputable def coveredFinset {W : Type} [Fintype W] {F : SimpleGraph W}
    (M : Matching F) : Finset W := by
  classical
  exact Finset.univ.filter fun v => (M.mate v).isSome

private noncomputable def uncoveredFinset {W : Type} [Fintype W] {F : SimpleGraph W}
    (M : Matching F) : Finset W := by
  classical
  exact Finset.univ.filter fun v => M.mate v = none

private lemma card_filter_add_not {W : Type} [DecidableEq W] (S : Finset W) (p : W → Prop)
    [DecidablePred p] :
    (S.filter p).card + (S.filter fun x => ¬ p x).card = S.card := by
  have hdisj : Disjoint (S.filter p) (S.filter fun x => ¬ p x) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
  have hunion : S.filter p ∪ S.filter (fun x => ¬ p x) = S := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma card_covered_add_uncovered {W : Type} [Fintype W] {F : SimpleGraph W}
    (M : Matching F) :
    M.coveredFinset.card + M.uncoveredFinset.card = Fintype.card W := by
  classical
  have hdisj : Disjoint M.coveredFinset M.uncoveredFinset := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [coveredFinset, uncoveredFinset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h2] at h1; simp at h1
  have hunion : M.coveredFinset ∪ M.uncoveredFinset = Finset.univ := by
    ext v
    simp only [coveredFinset, uncoveredFinset, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    cases M.mate v <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

private lemma covered_card_even {W : Type} [Fintype W] [DecidableEq W] {F : SimpleGraph W}
    (M : Matching F) :
    Even M.coveredFinset.card := by
  classical
  suffices h : ∀ n (M : Matching F), M.coveredFinset.card = n → Even n from h _ M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M hcard
    by_cases h0 : M.coveredFinset = ∅
    · rw [h0, Finset.card_empty] at hcard; subst hcard; exact ⟨0, rfl⟩
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 h0
      simp only [coveredFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      cases hma : M.mate a with
      | none => rw [hma] at ha; simp at ha
      | some b =>
        have hab : a ≠ b := M.ne_of_mate hma
        have hmb : M.mate b = some a := M.symm a b hma
        let M' := M.delEdge hma
        have hcov' : M'.coveredFinset = (M.coveredFinset.erase a).erase b := by
          ext x
          simp only [M', coveredFinset, delEdge, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase]
          by_cases hx : x = a ∨ x = b
          · rcases hx with rfl | rfl <;> simp
          · have hxa : x ≠ a := fun h => hx (Or.inl h)
            have hxb : x ≠ b := fun h => hx (Or.inr h)
            simp [hxa, hxb]
        have ha_mem : a ∈ M.coveredFinset := by simp [coveredFinset, hma]
        have hb_mem : b ∈ M.coveredFinset.erase a := by
          rw [Finset.mem_erase]; exact ⟨hab.symm, by simp [coveredFinset, hmb]⟩
        have hcard' : M'.coveredFinset.card = n - 2 := by
          rw [hcov', Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem, hcard]; omega
        have hge2 : 2 ≤ n := by
          have : ({a, b} : Finset W) ⊆ M.coveredFinset := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact ha_mem
            · exact (Finset.mem_erase.1 hb_mem).2
          have h2 : ({a, b} : Finset W).card = 2 := Finset.card_pair hab
          have := Finset.card_le_card this
          omega
        rcases ih (n - 2) (by omega) M' hcard' with ⟨r, hr⟩
        exact ⟨r + 1, by omega⟩

private lemma exists_max_covered {W : Type} [Fintype W] (F : SimpleGraph W) :
    ∃ M : Matching F, ∀ M' : Matching F, M'.coveredFinset.card ≤ M.coveredFinset.card := by
  classical
  let P : ℕ → Prop := fun m => ∃ M : Matching F, M.coveredFinset.card = m
  let S : Finset ℕ := (Finset.range (Fintype.card W + 1)).filter P
  have hS : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.zero_lt_succ _),
      Matching.empty F, ?_⟩⟩
    simp [coveredFinset, empty]
  obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S id hS
  obtain ⟨M, hM⟩ := (Finset.mem_filter.1 hmS).2
  refine ⟨M, fun M' => ?_⟩
  rw [hM]
  exact hmax M'.coveredFinset.card (Finset.mem_filter.2
    ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ _)), M', rfl⟩)

private lemma exists_max_cover_set {W : Type} (F : SimpleGraph W) (S : Finset W) :
    ∃ M : Matching F,
      (∀ x y, M.mate x = some y → x ∈ S ∨ y ∈ S) ∧
      (∀ M' : Matching F,
        (S.filter fun v => (M'.mate v).isSome).card ≤
        (S.filter fun v => (M.mate v).isSome).card) := by
  classical
  let score : Matching F → ℕ := fun M => (S.filter fun v => (M.mate v).isSome).card
  let P : ℕ → Prop := fun m => ∃ M : Matching F, score M = m
  let T : Finset ℕ := (Finset.range (S.card + 1)).filter P
  have hT : T.Nonempty := by
    refine ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.zero_lt_succ _),
      Matching.empty F, by simp [score, empty]⟩⟩
  obtain ⟨m, hmT, hmax⟩ := Finset.exists_max_image T id hT
  obtain ⟨M0, hM0⟩ := (Finset.mem_filter.1 hmT).2
  let M := M0.restrictTouching S
  have hscore_eq : score M = score M0 := by
    dsimp only [score, M, restrictTouching]
    congr 1; ext v
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hvS, hv⟩
      refine ⟨hvS, ?_⟩
      cases h : M0.mate v with
      | none => rw [h] at hv; simp at hv
      | some w => simp
    · rintro ⟨hvS, hv⟩
      refine ⟨hvS, ?_⟩
      cases h : M0.mate v with
      | none => rw [h] at hv; simp at hv
      | some w => simp [hvS]
  refine ⟨M, ?_, fun M' => ?_⟩
  · intro x y hxy
    dsimp only [M, restrictTouching] at hxy
    cases h : M0.mate x with
    | none => rw [h] at hxy; simp at hxy
    | some z =>
      simp only [h] at hxy
      by_cases hs : x ∈ S ∨ z ∈ S
      · rw [if_pos hs] at hxy
        have hzy : z = y := Option.some.inj hxy
        rwa [← hzy]
      · rw [if_neg hs] at hxy; cases hxy
  · change score M' ≤ score M
    rw [hscore_eq, hM0]
    exact hmax (score M') (Finset.mem_filter.2
      ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_filter_le _ _)), M', rfl⟩)

/-- Swap `{a, b}` in `M` with `{y, a}` when `y` is uncovered and `F.Adj y a`. -/
private noncomputable def swapEdge {W : Type} {F : SimpleGraph W} (M : Matching F) {a b y : W}
    (hm : M.mate a = some b) (hy : M.mate y = none) (hadj : F.Adj y a) : Matching F := by
  have hya : y ≠ a := hadj.ne
  have hyb : y ≠ b := fun h => by
    have := M.symm a b hm; rw [← h, hy] at this; cases this
  exact (M.delEdge hm).addEdge hadj
    (by classical dsimp only [delEdge]; rw [if_neg (by tauto)]; exact hy)
    (by classical dsimp only [delEdge]; rw [if_pos (Or.inl rfl)])

/-- Length-3 augmentation: replace `{a, b}` with `{u, a}` and `{v, b}`. -/
private noncomputable def aug3 {W : Type} {F : SimpleGraph W} (M : Matching F) {a b u v : W}
    (hm : M.mate a = some b) (hu : M.mate u = none) (hv : M.mate v = none)
    (huv : u ≠ v) (hua : F.Adj u a) (hvb : F.Adj v b) : Matching F := by
  have hab : a ≠ b := M.ne_of_mate hm
  have hua_ne : u ≠ a := hua.ne
  have hub_ne : u ≠ b := fun h => by
    have := M.symm a b hm; rw [← h, hu] at this; cases this
  have hva_ne : v ≠ a := fun h => by rw [h, hm] at hv; cases hv
  have hvb_ne : v ≠ b := hvb.ne
  let M1 := (M.delEdge hm).addEdge hua
    (by classical dsimp only [delEdge]; rw [if_neg (by tauto)]; exact hu)
    (by classical dsimp only [delEdge]; rw [if_pos (Or.inl rfl)])
  exact M1.addEdge hvb
    (by classical dsimp only [M1, addEdge, delEdge]
        rw [if_neg huv.symm, if_neg hva_ne, if_neg (by tauto)]; exact hv)
    (by classical dsimp only [M1, addEdge, delEdge]
        rw [if_neg hub_ne.symm, if_neg hab.symm, if_pos (Or.inr rfl)])

/-- Length-5 augmentation: replace disjoint `{a, b}, {c, d}` with `{u, a}, {b, c}, {d, v}`. -/
private noncomputable def aug5 {W : Type} {F : SimpleGraph W} (M : Matching F) {a b c d u v : W}
    (hm1 : M.mate a = some b) (hm2 : M.mate c = some d)
    (hac : a ≠ c) (had : a ≠ d)
    (hu : M.mate u = none) (hv : M.mate v = none) (huv : u ≠ v)
    (hua : F.Adj u a) (hbc : F.Adj b c) (hdv : F.Adj d v) : Matching F := by
  have hab : a ≠ b := M.ne_of_mate hm1
  have hcd : c ≠ d := M.ne_of_mate hm2
  have hbc_ne : b ≠ c := hbc.ne
  have hbd_ne : b ≠ d := fun h => by
    have h1 := M.symm a b hm1; have h2 := M.symm c d hm2
    rw [h] at h1; exact hac (Option.some.inj (h1.symm.trans h2))
  have hua_ne : u ≠ a := hua.ne
  have hub_ne : u ≠ b := fun h => by
    have := M.symm a b hm1; rw [← h, hu] at this; cases this
  have huc_ne : u ≠ c := fun h => by rw [h, hm2] at hu; cases hu
  have hud_ne : u ≠ d := fun h => by
    have := M.symm c d hm2; rw [← h, hu] at this; cases this
  have hva_ne : v ≠ a := fun h => by rw [h, hm1] at hv; cases hv
  have hvb_ne : v ≠ b := fun h => by
    have := M.symm a b hm1; rw [← h, hv] at this; cases this
  have hvc_ne : v ≠ c := fun h => by rw [h, hm2] at hv; cases hv
  have hvd_ne : v ≠ d := hdv.ne.symm
  let M0 := M.delEdge hm1
  have hm2' : M0.mate c = some d := by
    classical dsimp only [M0, delEdge]; rw [if_neg (by tauto)]; exact hm2
  let M1 := M0.delEdge hm2'
  let M2 := M1.addEdge hua
    (by classical dsimp only [M1, M0, delEdge]
        rw [if_neg (by tauto), if_neg (by tauto)]; exact hu)
    (by classical dsimp only [M1, M0, delEdge]
        rw [if_neg (by tauto), if_pos (Or.inl rfl)])
  let M3 := M2.addEdge hbc
    (by classical dsimp only [M2, M1, M0, addEdge, delEdge]
        rw [if_neg hub_ne.symm, if_neg hab.symm, if_neg (by tauto), if_pos (Or.inr rfl)])
    (by classical dsimp only [M2, M1, M0, addEdge, delEdge]
        rw [if_neg huc_ne.symm, if_neg hac.symm, if_pos (Or.inl rfl)])
  exact M3.addEdge hdv
    (by classical dsimp only [M3, M2, M1, M0, addEdge, delEdge]
        rw [if_neg hbd_ne.symm, if_neg hcd.symm, if_neg hud_ne.symm, if_neg had.symm,
          if_pos (Or.inr rfl)])
    (by classical dsimp only [M3, M2, M1, M0, addEdge, delEdge]
        rw [if_neg hvb_ne, if_neg hvc_ne, if_neg huv.symm, if_neg hva_ne,
          if_neg (by tauto), if_neg (by tauto)]; exact hv)

private lemma addEdge_isSome {W : Type} {F : SimpleGraph W} (M : Matching F) {u v : W}
    (hadj : F.Adj u v) (hu : M.mate u = none) (hv : M.mate v = none) (x : W) :
    ((M.addEdge hadj hu hv).mate x).isSome ↔ x = u ∨ x = v ∨ (M.mate x).isSome := by
  classical
  dsimp only [addEdge]
  by_cases h1 : x = u
  · rw [if_pos h1]; simp [h1]
  · rw [if_neg h1]
    by_cases h2 : x = v
    · rw [if_pos h2]; simp [h2]
    · rw [if_neg h2]; simp [h1, h2]

private lemma delEdge_isSome {W : Type} {F : SimpleGraph W} (M : Matching F) {a b : W}
    (hm : M.mate a = some b) (x : W) :
    ((M.delEdge hm).mate x).isSome ↔ x ≠ a ∧ x ≠ b ∧ (M.mate x).isSome := by
  classical
  dsimp only [delEdge]
  by_cases hx : x = a ∨ x = b
  · rcases hx with rfl | rfl <;> simp
  · have hxa : x ≠ a := fun h => hx (Or.inl h)
    have hxb : x ≠ b := fun h => hx (Or.inr h)
    rw [if_neg hx]; simp [hxa, hxb]

private lemma swapEdge_isSome {W : Type} {F : SimpleGraph W} (M : Matching F) {a b y : W}
    (hm : M.mate a = some b) (hy : M.mate y = none) (hadj : F.Adj y a) (x : W) :
    ((M.swapEdge hm hy hadj).mate x).isSome ↔
      x = y ∨ x = a ∨ (x ≠ b ∧ (M.mate x).isSome) := by
  dsimp only [swapEdge]
  rw [addEdge_isSome, delEdge_isSome]
  tauto

private lemma aug3_isSome {W : Type} {F : SimpleGraph W} (M : Matching F) {a b u v : W}
    (hm : M.mate a = some b) (hu : M.mate u = none) (hv : M.mate v = none)
    (huv : u ≠ v) (hua : F.Adj u a) (hvb : F.Adj v b) (x : W) :
    ((M.aug3 hm hu hv huv hua hvb).mate x).isSome ↔
      x = u ∨ x = v ∨ (M.mate x).isSome := by
  dsimp only [aug3]
  rw [addEdge_isSome, addEdge_isSome, delEdge_isSome]
  have ha : (M.mate a).isSome := by rw [hm]; simp
  have hb : (M.mate b).isSome := by rw [M.symm a b hm]; simp
  constructor
  · rintro (rfl | rfl | rfl | rfl | ⟨_, _, hx⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hb)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ha)
    · exact Or.inr (Or.inr hx)
  · rintro (rfl | rfl | hx)
    · tauto
    · tauto
    · by_cases h1 : x = a <;> by_cases h2 : x = b <;> tauto

private lemma aug5_isSome {W : Type} {F : SimpleGraph W} (M : Matching F) {a b c d u v : W}
    (hm1 : M.mate a = some b) (hm2 : M.mate c = some d) (hac : a ≠ c) (had : a ≠ d)
    (hu : M.mate u = none) (hv : M.mate v = none) (huv : u ≠ v)
    (hua : F.Adj u a) (hbc : F.Adj b c) (hdv : F.Adj d v) (x : W) :
    ((M.aug5 hm1 hm2 hac had hu hv huv hua hbc hdv).mate x).isSome ↔
      x = u ∨ x = v ∨ (M.mate x).isSome := by
  dsimp only [aug5]
  rw [addEdge_isSome, addEdge_isSome, addEdge_isSome, delEdge_isSome, delEdge_isSome]
  have ha : (M.mate a).isSome := by rw [hm1]; simp
  have hb : (M.mate b).isSome := by rw [M.symm a b hm1]; simp
  have hc : (M.mate c).isSome := by rw [hm2]; simp
  have hd : (M.mate d).isSome := by rw [M.symm c d hm2]; simp
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, _, _, _, hx⟩)
    · exact Or.inr (Or.inr hd)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hb)
    · exact Or.inr (Or.inr hc)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ha)
    · exact Or.inr (Or.inr hx)
  · rintro (rfl | rfl | hx)
    · tauto
    · tauto
    · by_cases h1 : x = a <;> by_cases h2 : x = b <;>
      by_cases h3 : x = c <;> by_cases h4 : x = d <;> tauto

private lemma card_filter_lt_of_imp {W : Type} {F : SimpleGraph W} (S : Finset W) (M M' : Matching F)
    {y : W} (hyS : y ∈ S) (hy : M.mate y = none) (hy' : (M'.mate y).isSome)
    (himp : ∀ x ∈ S, (M.mate x).isSome → (M'.mate x).isSome) :
    (S.filter fun v => (M.mate v).isSome).card <
    (S.filter fun v => (M'.mate v).isSome).card := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun x hx => ?_, fun heq => ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, himp x hx.1 hx.2⟩
  · have hy_in : y ∈ S.filter fun v => (M'.mate v).isSome := Finset.mem_filter.2 ⟨hyS, hy'⟩
    rw [← heq] at hy_in
    have h2 := (Finset.mem_filter.1 hy_in).2
    rw [hy] at h2; simp at h2

private lemma card_addEdge_gt {W : Type} [Fintype W] {F : SimpleGraph W} (M : Matching F) {u v : W}
    (hadj : F.Adj u v) (hu : M.mate u = none) (hv : M.mate v = none) :
    M.coveredFinset.card < (M.addEdge hadj hu hv).coveredFinset.card :=
  card_filter_lt_of_imp Finset.univ M (M.addEdge hadj hu hv) (Finset.mem_univ u) hu
    ((M.addEdge_isSome hadj hu hv u).2 (Or.inl rfl))
    (fun x _ hx => (M.addEdge_isSome hadj hu hv x).2 (Or.inr (Or.inr hx)))

private lemma card_aug3_gt {W : Type} [Fintype W] {F : SimpleGraph W} (M : Matching F) {a b u v : W}
    (hm : M.mate a = some b) (hu : M.mate u = none) (hv : M.mate v = none)
    (huv : u ≠ v) (hua : F.Adj u a) (hvb : F.Adj v b) :
    M.coveredFinset.card < (M.aug3 hm hu hv huv hua hvb).coveredFinset.card :=
  card_filter_lt_of_imp Finset.univ M (M.aug3 hm hu hv huv hua hvb) (Finset.mem_univ u) hu
    ((M.aug3_isSome hm hu hv huv hua hvb u).2 (Or.inl rfl))
    (fun x _ hx => (M.aug3_isSome hm hu hv huv hua hvb x).2 (Or.inr (Or.inr hx)))

private lemma card_aug5_gt {W : Type} [Fintype W] {F : SimpleGraph W} (M : Matching F)
    {a b c d u v : W}
    (hm1 : M.mate a = some b) (hm2 : M.mate c = some d) (hac : a ≠ c) (had : a ≠ d)
    (hu : M.mate u = none) (hv : M.mate v = none) (huv : u ≠ v)
    (hua : F.Adj u a) (hbc : F.Adj b c) (hdv : F.Adj d v) :
    M.coveredFinset.card < (M.aug5 hm1 hm2 hac had hu hv huv hua hbc hdv).coveredFinset.card :=
  card_filter_lt_of_imp Finset.univ M (M.aug5 hm1 hm2 hac had hu hv huv hua hbc hdv)
    (Finset.mem_univ u) hu
    ((M.aug5_isSome hm1 hm2 hac had hu hv huv hua hbc hdv u).2 (Or.inl rfl))
    (fun x _ hx => (M.aug5_isSome hm1 hm2 hac had hu hv huv hua hbc hdv x).2 (Or.inr (Or.inr hx)))

/-- Helper: in a maximum-size matching `M`, two uncovered vertices `u ≠ v` are non-adjacent,
    all their neighbors are covered, and `deg(u) + deg(v) <= M.coveredFinset.card`. -/
private lemma deg_sum_le_covered_of_max {W : Type} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj]
    (M : Matching F) (hmax : ∀ M' : Matching F, M'.coveredFinset.card ≤ M.coveredFinset.card)
    {u v : W} (huv : u ≠ v) (hu : M.mate u = none) (hv : M.mate v = none) :
    ¬ F.Adj u v ∧
    (∀ w, F.Adj u w → (M.mate w).isSome) ∧
    (∀ w, F.Adj v w → (M.mate w).isSome) ∧
    F.degree u + F.degree v ≤ M.coveredFinset.card := by
  classical
  have hnot_adj : ¬ F.Adj u v := fun h =>
    not_lt_of_ge (hmax (M.addEdge h hu hv)) (M.card_addEdge_gt h hu hv)
  have hu_cov : ∀ w, F.Adj u w → (M.mate w).isSome := by
    intro w hw
    by_contra hns
    have hwn : M.mate w = none := Option.not_isSome_iff_eq_none.1 hns
    exact not_lt_of_ge (hmax (M.addEdge hw hu hwn)) (M.card_addEdge_gt hw hu hwn)
  have hv_cov : ∀ w, F.Adj v w → (M.mate w).isSome := by
    intro w hw
    by_contra hns
    have hwn : M.mate w = none := Option.not_isSome_iff_eq_none.1 hns
    exact not_lt_of_ge (hmax (M.addEdge hw hv hwn)) (M.card_addEdge_gt hw hv hwn)
  have hnocross : ∀ a b, M.mate a = some b → ¬ (F.Adj u a ∧ F.Adj v b) := by
    rintro a b hm ⟨hua, hvb⟩
    exact not_lt_of_ge (hmax (M.aug3 hm hu hv huv hua hvb)) (M.card_aug3_gt hm hu hv huv hua hvb)
  let mateFn : W → W := fun w => (M.mate w).getD w
  have hmate_eq : ∀ w b, M.mate w = some b → mateFn w = b := fun w b h => by simp [mateFn, h]
  have hdisj : Disjoint (F.neighborFinset u) ((F.neighborFinset v).image mateFn) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rw [SimpleGraph.mem_neighborFinset] at ha1
    rw [Finset.mem_image] at ha2
    obtain ⟨b, hb, hba⟩ := ha2
    rw [SimpleGraph.mem_neighborFinset] at hb
    have hbcov := hv_cov b hb
    cases hmb : M.mate b with
    | none => rw [hmb] at hbcov; simp at hbcov
    | some a' =>
      have ha' : a' = a := by rw [← hba]; exact (hmate_eq b a' hmb).symm
      rw [ha'] at hmb
      exact hnocross a b (M.symm b a hmb) ⟨ha1, hb⟩
  have hsub : F.neighborFinset u ∪ (F.neighborFinset v).image mateFn ⊆ M.coveredFinset := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · rw [SimpleGraph.mem_neighborFinset] at hx
      simp [coveredFinset, hu_cov x hx]
    · rw [Finset.mem_image] at hx
      obtain ⟨b, hb, rfl⟩ := hx
      rw [SimpleGraph.mem_neighborFinset] at hb
      have hbcov := hv_cov b hb
      cases hmb : M.mate b with
      | none => rw [hmb] at hbcov; simp at hbcov
      | some a =>
        rw [hmate_eq b a hmb]
        simp [coveredFinset, M.symm b a hmb]
  have hinj : Set.InjOn mateFn (F.neighborFinset v : Set W) := by
    intro b1 hb1 b2 hb2 heq
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hb1 hb2
    have hc1 := hv_cov b1 hb1; have hc2 := hv_cov b2 hb2
    cases h1 : M.mate b1 with
    | none => rw [h1] at hc1; simp at hc1
    | some a1 =>
      cases h2 : M.mate b2 with
      | none => rw [h2] at hc2; simp at hc2
      | some a2 =>
        rw [hmate_eq b1 a1 h1, hmate_eq b2 a2 h2] at heq
        subst heq
        exact M.mate_inj h1 h2
  have hsum : F.degree u + F.degree v ≤ M.coveredFinset.card := by
    calc F.degree u + F.degree v
        = (F.neighborFinset u).card + (F.neighborFinset v).card := by
          simp [SimpleGraph.card_neighborFinset_eq_degree]
      _ = (F.neighborFinset u).card + ((F.neighborFinset v).image mateFn).card := by
          rw [Finset.card_image_of_injOn hinj]
      _ = (F.neighborFinset u ∪ (F.neighborFinset v).image mateFn).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ M.coveredFinset.card := Finset.card_le_card hsub
  exact ⟨hnot_adj, hu_cov, hv_cov, hsum⟩

/-- Matching Lemma 1 (Ore/Dirac for matchings). -/
private lemma matching_of_deg_sum {W : Type} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj]
    (hsum : ∀ u v : W, u ≠ v → ¬ F.Adj u v → Fintype.card W - 1 ≤ F.degree u + F.degree v) :
    ∃ M : Matching F, M.uncoveredFinset.card ≤ 1 := by
  classical
  obtain ⟨M, hmax⟩ := exists_max_covered F
  refine ⟨M, ?_⟩
  by_contra hgt
  have h2 : 1 < M.uncoveredFinset.card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 h2
  simp only [uncoveredFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  obtain ⟨hnot, _, _, hle⟩ := M.deg_sum_le_covered_of_max hmax huv hu hv
  have hge := hsum u v huv hnot
  have htot := M.card_covered_add_uncovered
  omega

private lemma perfect_matching_of_deg_sum {W : Type} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj]
    (heven : Even (Fintype.card W))
    (hsum : ∀ u v : W, u ≠ v → ¬ F.Adj u v → Fintype.card W - 1 ≤ F.degree u + F.degree v) :
    ∃ M : Matching F, ∀ v : W, (M.mate v).isSome := by
  classical
  obtain ⟨M, hle⟩ := matching_of_deg_sum F hsum
  have htot := M.card_covered_add_uncovered
  rcases heven with ⟨k, hk⟩
  rcases M.covered_card_even with ⟨r, hr⟩
  have h0 : M.uncoveredFinset.card = 0 := by omega
  refine ⟨M, fun v => ?_⟩
  by_contra hns
  have hnone : M.mate v = none := Option.not_isSome_iff_eq_none.1 hns
  have hmem : v ∈ M.uncoveredFinset := by simp [uncoveredFinset, hnone]
  have hpos : 0 < M.uncoveredFinset.card := Finset.card_pos.2 ⟨v, hmem⟩
  omega

/-- Helper for `S`-covering matchings: if `M` maximizes `|covered(M) ∩ S|` and `y ∈ S` is
    uncovered, then every neighbor `z` of `y` is covered by `M` AND its mate lies in `S \ {y}`. -/
private lemma nbr_mate_in_S_of_max_cover {W : Type} [DecidableEq W] {F : SimpleGraph W}
    (S : Finset W) (M : Matching F)
    (hmax : ∀ M' : Matching F,
      (S.filter fun v => (M'.mate v).isSome).card ≤ (S.filter fun v => (M.mate v).isSome).card)
    {y : W} (hyS : y ∈ S) (hy : M.mate y = none) :
    ∀ z : W, F.Adj y z → ∃ w ∈ S.erase y, M.mate z = some w := by
  classical
  intro z hyz
  cases hmz : M.mate z with
  | none =>
    have hlt := card_filter_lt_of_imp S M (M.addEdge hyz hy hmz) hyS hy
      ((M.addEdge_isSome hyz hy hmz y).2 (Or.inl rfl))
      (fun x _ hx => (M.addEdge_isSome hyz hy hmz x).2 (Or.inr (Or.inr hx)))
    exact absurd hlt (not_lt_of_ge (hmax _))
  | some w =>
    have hwy : w ≠ y := fun h => by
      have := M.symm z w hmz; rw [h, hy] at this; cases this
    by_cases hwS : w ∈ S
    · exact ⟨w, Finset.mem_erase.2 ⟨hwy, hwS⟩, rfl⟩
    · have hlt := card_filter_lt_of_imp S M (M.swapEdge hmz hy hyz) hyS hy
        ((M.swapEdge_isSome hmz hy hyz y).2 (Or.inl rfl))
        (fun x hxS hx => (M.swapEdge_isSome hmz hy hyz x).2
          (Or.inr (Or.inr ⟨fun h => hwS (h ▸ hxS), hx⟩)))
      exact absurd hlt (not_lt_of_ge (hmax _))

/-- Matching Lemma 2 (8-line theorem): if `F.degree y >= S.card` for every `y ∈ S`,
    then `F` has a matching covering all of `S`. -/
private lemma matching_cover_of_deg_ge_card {W : Type} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj]
    (S : Finset W) (hdeg : ∀ y ∈ S, S.card ≤ F.degree y) :
    ∃ M : Matching F, ∀ y ∈ S, (M.mate y).isSome := by
  classical
  obtain ⟨M, _, hmax⟩ := exists_max_cover_set F S
  refine ⟨M, fun y hyS => ?_⟩
  by_contra hns
  have hy : M.mate y = none := Option.not_isSome_iff_eq_none.1 hns
  let mateFn : W → W := fun z => (M.mate z).getD z
  have hsub : (F.neighborFinset y).image mateFn ⊆ S.erase y := by
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    rw [SimpleGraph.mem_neighborFinset] at hz
    obtain ⟨w', hw', hmz⟩ := M.nbr_mate_in_S_of_max_cover S hmax hyS hy z hz
    simpa [mateFn, hmz] using hw'
  have hinj : Set.InjOn mateFn (F.neighborFinset y : Set W) := by
    intro z1 hz1 z2 hz2 heq
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hz1 hz2
    obtain ⟨w1, _, hm1⟩ := M.nbr_mate_in_S_of_max_cover S hmax hyS hy z1 hz1
    obtain ⟨w2, _, hm2⟩ := M.nbr_mate_in_S_of_max_cover S hmax hyS hy z2 hz2
    simp only [mateFn, hm1, hm2, Option.getD_some] at heq
    subst heq
    exact M.mate_inj hm1 hm2
  have hle : F.degree y ≤ (S.erase y).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hyS] at hle
  have hpos : 0 < S.card := Finset.card_pos.2 ⟨y, hyS⟩
  have := hdeg y hyS
  omega

/-- Helper: extract 2 disjoint edges from a 4-element covered set. -/
private lemma extract_two_edges {W : Type} [DecidableEq W] {F : SimpleGraph W} (M : Matching F)
    (T : Finset W) (hTcard : T.card = 4)
    (hTclosed : ∀ x ∈ T, ∃ y ∈ T, M.mate x = some y) :
    ∃ a1 b1 a2 b2 : W,
      a1 ∈ T ∧ b1 ∈ T ∧ a2 ∈ T ∧ b2 ∈ T ∧
      M.mate a1 = some b1 ∧ M.mate a2 = some b2 ∧
      a1 ≠ a2 ∧ a1 ≠ b2 ∧ b1 ≠ a2 ∧ b1 ≠ b2 ∧
      T = {a1, b1, a2, b2} := by
  classical
  obtain ⟨a1, ha1⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
  obtain ⟨b1, hb1, hm1⟩ := hTclosed a1 ha1
  have hab1 : a1 ≠ b1 := M.ne_of_mate hm1
  let T' := (T.erase a1).erase b1
  have hT'card : T'.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab1.symm, hb1⟩),
      Finset.card_erase_of_mem ha1, hTcard]
  obtain ⟨a2, ha2'⟩ := Finset.card_pos.1 (by omega : 0 < T'.card)
  have ha2 : a2 ∈ T := (Finset.mem_erase.1 (Finset.mem_erase.1 ha2').2).2
  have ha2b1 : a2 ≠ b1 := (Finset.mem_erase.1 ha2').1
  have ha2a1 : a2 ≠ a1 := (Finset.mem_erase.1 (Finset.mem_erase.1 ha2').2).1
  obtain ⟨b2, hb2, hm2⟩ := hTclosed a2 ha2
  have hab2 : a2 ≠ b2 := M.ne_of_mate hm2
  have hb2a1 : b2 ≠ a1 := fun h => by
    have := M.symm a2 b2 hm2; rw [h, hm1] at this
    exact ha2b1 (Option.some.inj this.symm)
  have hb2b1 : b2 ≠ b1 := fun h => ha2a1 (M.mate_inj hm2 (h ▸ hm1))
  have heq : T = {a1, b1, a2, b2} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · omega
      · simp [hab2]
      · simp [ha2b1.symm, hb2b1.symm]
      · simp [hab1, ha2a1.symm, hb2a1.symm]
  exact ⟨a1, b1, a2, b2, ha1, hb1, ha2, hb2, hm1, hm2,
    ha2a1.symm, hb2a1.symm, ha2b1.symm, hb2b1.symm, heq⟩

/-- Helper: extract 3 disjoint edges from a 6-element covered set. -/
private lemma extract_three_edges {W : Type} [DecidableEq W] {F : SimpleGraph W} (M : Matching F)
    (T : Finset W) (hTcard : T.card = 6)
    (hTclosed : ∀ x ∈ T, ∃ y ∈ T, M.mate x = some y) :
    ∃ a1 b1 a2 b2 a3 b3 : W,
      M.mate a1 = some b1 ∧ M.mate a2 = some b2 ∧ M.mate a3 = some b3 ∧
      ({a1, b1, a2, b2, a3, b3} : Finset W) = T ∧
      a1 ≠ a2 ∧ a1 ≠ b2 ∧ a1 ≠ a3 ∧ a1 ≠ b3 ∧
      b1 ≠ a2 ∧ b1 ≠ b2 ∧ b1 ≠ a3 ∧ b1 ≠ b3 ∧
      a2 ≠ a3 ∧ a2 ≠ b3 ∧ b2 ≠ a3 ∧ b2 ≠ b3 := by
  classical
  obtain ⟨a1, ha1⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
  obtain ⟨b1, hb1, hm1⟩ := hTclosed a1 ha1
  have hab1 : a1 ≠ b1 := M.ne_of_mate hm1
  let T4 := (T.erase a1).erase b1
  have hT4card : T4.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab1.symm, hb1⟩),
      Finset.card_erase_of_mem ha1, hTcard]
  have hT4closed : ∀ x ∈ T4, ∃ y ∈ T4, M.mate x = some y := by
    intro x hx
    have hxb1 : x ≠ b1 := (Finset.mem_erase.1 hx).1
    have hxa1 : x ≠ a1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
    have hxT : x ∈ T := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2
    obtain ⟨y, hyT, hmy⟩ := hTclosed x hxT
    have hya1 : y ≠ a1 := fun h => by
      have := M.symm x y hmy; rw [h, hm1] at this; exact hxb1 (Option.some.inj this.symm)
    have hyb1 : y ≠ b1 := fun h => hxa1 (M.mate_inj hmy (h ▸ hm1))
    exact ⟨y, Finset.mem_erase.2 ⟨hyb1, Finset.mem_erase.2 ⟨hya1, hyT⟩⟩, hmy⟩
  obtain ⟨a2, b2, a3, b3, ha2, hb2, ha3, hb3, hm2, hm3,
    h23a, h23b, h23c, h23d, hT4eq⟩ := extract_two_edges M T4 hT4card hT4closed
  have hmem : ∀ x ∈ T4, x ≠ a1 ∧ x ≠ b1 ∧ x ∈ T := fun x hx =>
    ⟨(Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1, (Finset.mem_erase.1 hx).1,
     (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2⟩
  obtain ⟨h1a2, h1b2, ha2T⟩ := hmem a2 ha2
  obtain ⟨h1a2', h1b2', hb2T⟩ := hmem b2 hb2
  obtain ⟨h1a3, h1b3, ha3T⟩ := hmem a3 ha3
  obtain ⟨h1a3', h1b3', hb3T⟩ := hmem b3 hb3
  have hTeq : ({a1, b1, a2, b2, a3, b3} : Finset W) = T := by
    ext x
    constructor
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro hx
      by_cases h1 : x = a1
      · simp [h1]
      · by_cases h2 : x = b1
        · simp [h2]
        · have hx4 : x ∈ T4 := Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, hx⟩⟩
          rw [hT4eq] at hx4
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
          tauto
  exact ⟨a1, b1, a2, b2, a3, b3, hm1, hm2, hm3, hTeq,
    h1a2.symm, h1a2'.symm, h1a3.symm, h1a3'.symm,
    h1b2.symm, h1b2'.symm, h1b3.symm, h1b3'.symm,
    h23a, h23b, h23c, h23d⟩

/-- Helper: pigeonhole on a single pair `{a, b}` (if no cross-pair, adjacency sum <= 2). -/
private lemma pair_adj_sum_le_two {W : Type} [DecidableEq W] {F : SimpleGraph W}
    [DecidableRel F.Adj] {a b u v : W}
    (h1 : ¬ (F.Adj u a ∧ F.Adj v b)) (h2 : ¬ (F.Adj u b ∧ F.Adj v a)) :
    (({a, b} : Finset W).filter (F.Adj u)).card +
    (({a, b} : Finset W).filter (F.Adj v)).card ≤ 2 := by
  have hpair : ∀ (x : W), (({a, b} : Finset W).filter (F.Adj x)).card ≤
      (if F.Adj x a then 1 else 0) + (if F.Adj x b then 1 else 0) := by
    intro x
    have hsp : ({a, b} : Finset W) = {a} ∪ {b} := rfl
    rw [hsp, Finset.filter_union]
    have hu := Finset.card_union_le (({a} : Finset W).filter (F.Adj x))
      (({b} : Finset W).filter (F.Adj x))
    have ha : (({a} : Finset W).filter (F.Adj x)).card = if F.Adj x a then 1 else 0 := by
      rw [Finset.filter_singleton]; split_ifs <;> simp
    have hb : (({b} : Finset W).filter (F.Adj x)).card = if F.Adj x b then 1 else 0 := by
      rw [Finset.filter_singleton]; split_ifs <;> simp
    omega
  have hu := hpair u; have hv := hpair v
  by_cases ua : F.Adj u a <;> by_cases ub : F.Adj u b <;>
  by_cases va : F.Adj v a <;> by_cases vb : F.Adj v b
  all_goals first
    | exact False.elim (h1 ⟨ua, vb⟩)
    | exact False.elim (h2 ⟨ub, va⟩)
    | (simp only [ua, ub, va, vb, ↓reduceIte] at hu hv; omega)

/-- Helper: pigeonhole on two edges `{a1, b1}` and `{a2, b2}` for cross-adjacencies. -/
private lemma cross_pair_on_two_edges {W : Type} [DecidableEq W] {F : SimpleGraph W}
    [DecidableRel F.Adj] {a1 b1 a2 b2 u v : W}
    (hsum : 5 ≤ (({a1, b1, a2, b2} : Finset W).filter (F.Adj u)).card +
                (({a1, b1, a2, b2} : Finset W).filter (F.Adj v)).card) :
    (F.Adj u a1 ∧ F.Adj v b1) ∨ (F.Adj u b1 ∧ F.Adj v a1) ∨
    (F.Adj u a2 ∧ F.Adj v b2) ∨ (F.Adj u b2 ∧ F.Adj v a2) := by
  by_contra hno
  have hsplit : ({a1, b1, a2, b2} : Finset W) = ({a1, b1} : Finset W) ∪ {a2, b2} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
  have hle_u : (({a1, b1, a2, b2} : Finset W).filter (F.Adj u)).card ≤
      (({a1, b1} : Finset W).filter (F.Adj u)).card +
      (({a2, b2} : Finset W).filter (F.Adj u)).card := by
    rw [hsplit, Finset.filter_union]; exact Finset.card_union_le _ _
  have hle_v : (({a1, b1, a2, b2} : Finset W).filter (F.Adj v)).card ≤
      (({a1, b1} : Finset W).filter (F.Adj v)).card +
      (({a2, b2} : Finset W).filter (F.Adj v)).card := by
    rw [hsplit, Finset.filter_union]; exact Finset.card_union_le _ _
  have h1 := pair_adj_sum_le_two (F := F) (a := a1) (b := b1) (u := u) (v := v)
    (fun h => hno (Or.inl h)) (fun h => hno (Or.inr (Or.inl h)))
  have h2 := pair_adj_sum_le_two (F := F) (a := a2) (b := b2) (u := u) (v := v)
    (fun h => hno (Or.inr (Or.inr (Or.inl h)))) (fun h => hno (Or.inr (Or.inr (Or.inr h))))
  omega

/-- Matching Lemma 3: In any 8-vertex graph `F`, any 6-element subset `S` whose vertices all
    have `F.degree >= 4` is covered by some matching of `F`. -/
private lemma cover_six_of_deg_four {W : Type} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj]
    (hcard : Fintype.card W = 8) (S : Finset W) (hS : S.card = 6)
    (hdeg : ∀ y ∈ S, 4 ≤ F.degree y) :
    ∃ M : Matching F, ∀ y ∈ S, (M.mate y).isSome := by
  classical
  obtain ⟨M, htouch, hmax⟩ := exists_max_cover_set F S
  refine ⟨M, fun y hyS => ?_⟩
  by_contra hns
  have hy : M.mate y = none := Option.not_isSome_iff_eq_none.1 hns
  let covS := S.filter fun v => (M.mate v).isSome
  let uncS := S.filter fun v => M.mate v = none
  have hcov_unc : covS.card + uncS.card = 6 := by
    have h1 := card_filter_add_not S (fun v => (M.mate v).isSome)
    have heq : S.filter (fun v => ¬ (M.mate v).isSome) = uncS := by ext v; simp [uncS]
    rw [heq, hS] at h1; exact h1
  have hy_unc : y ∈ uncS := Finset.mem_filter.2 ⟨hyS, hy⟩
  have hunc_pos : 1 ≤ uncS.card := Finset.card_pos.2 ⟨y, hy_unc⟩
  let mateFn : W → W := fun z => (M.mate z).getD z
  have hout2 : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcard, hS]
  by_cases hunc2 : 2 ≤ uncS.card
  · obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Finset.one_lt_card.1 (by omega : 1 < uncS.card)
    simp only [uncS, Finset.mem_filter] at hy1 hy2
    have hsub_mates : ∀ u ∈ S, M.mate u = none →
        (F.neighborFinset u).image mateFn ⊆ covS := by
      intro u huS hu w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
      rw [SimpleGraph.mem_neighborFinset] at hz
      obtain ⟨w', hw', hmz⟩ := M.nbr_mate_in_S_of_max_cover S hmax huS hu z hz
      have hwS' : w' ∈ S := (Finset.mem_erase.1 hw').2
      have hmw' : (M.mate w').isSome := by rw [M.symm z w' hmz]; simp
      simpa [mateFn, hmz, covS] using And.intro hwS' hmw'
    have hinj_mates : ∀ u ∈ S, M.mate u = none →
        Set.InjOn mateFn (F.neighborFinset u : Set W) := by
      intro u huS hu z1 hz1 z2 hz2 heq
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hz1 hz2
      obtain ⟨w1, _, hm1⟩ := M.nbr_mate_in_S_of_max_cover S hmax huS hu z1 hz1
      obtain ⟨w2, _, hm2⟩ := M.nbr_mate_in_S_of_max_cover S hmax huS hu z2 hz2
      simp only [mateFn, hm1, hm2, Option.getD_some] at heq
      subst heq; exact M.mate_inj hm1 hm2
    have hcov_eq4 : covS.card = 4 := by
      have hle := Finset.card_le_card (hsub_mates y1 hy1.1 hy1.2)
      rw [Finset.card_image_of_injOn (hinj_mates y1 hy1.1 hy1.2),
        SimpleGraph.card_neighborFinset_eq_degree] at hle
      have := hdeg y1 hy1.1; omega
    have himg1 : (F.neighborFinset y1).image mateFn = covS :=
      Finset.eq_of_subset_of_card_le (hsub_mates y1 hy1.1 hy1.2) (by
        rw [Finset.card_image_of_injOn (hinj_mates y1 hy1.1 hy1.2),
          SimpleGraph.card_neighborFinset_eq_degree, hcov_eq4]; exact hdeg y1 hy1.1)
    have himg2 : (F.neighborFinset y2).image mateFn = covS :=
      Finset.eq_of_subset_of_card_le (hsub_mates y2 hy2.1 hy2.2) (by
        rw [Finset.card_image_of_injOn (hinj_mates y2 hy2.1 hy2.2),
          SimpleGraph.card_neighborFinset_eq_degree, hcov_eq4]; exact hdeg y2 hy2.1)
    have hex_in : ∃ a ∈ covS, ∃ b ∈ covS, M.mate a = some b := by
      by_contra hno
      have hsub_out : covS.image mateFn ⊆ Finset.univ \ S := by
        intro w hw
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hw
        have hma : (M.mate a).isSome := (Finset.mem_filter.1 ha).2
        cases hm : M.mate a with
        | none => rw [hm] at hma; simp at hma
        | some b =>
          rw [show mateFn a = b by simp [mateFn, hm], Finset.mem_sdiff]
          refine ⟨Finset.mem_univ b, fun hbS => hno ⟨a, ha, b, ?_, hm⟩⟩
          exact Finset.mem_filter.2 ⟨hbS, by rw [M.symm a b hm]; simp⟩
      have hinj_c : Set.InjOn mateFn (covS : Set W) := by
        intro a1 ha1 a2 ha2 heq
        have h1 := (Finset.mem_filter.1 ha1).2; have h2 := (Finset.mem_filter.1 ha2).2
        cases hm1 : M.mate a1 with
        | none => rw [hm1] at h1; simp at h1
        | some b1 =>
          cases hm2 : M.mate a2 with
          | none => rw [hm2] at h2; simp at h2
          | some b2 =>
            simp only [mateFn, hm1, hm2, Option.getD_some] at heq
            subst heq; exact M.mate_inj hm1 hm2
      have hle := Finset.card_le_card hsub_out
      rw [Finset.card_image_of_injOn hinj_c, hcov_eq4, hout2] at hle
      omega
    obtain ⟨a, ha, b, hb, hmab⟩ := hex_in
    have hy1a : F.Adj y1 a := by
      obtain ⟨z, hz, hzb⟩ := Finset.mem_image.1 (himg1 ▸ hb)
      rw [SimpleGraph.mem_neighborFinset] at hz
      obtain ⟨w, _, hmz⟩ := M.nbr_mate_in_S_of_max_cover S hmax hy1.1 hy1.2 z hz
      simp only [mateFn, hmz, Option.getD_some] at hzb
      have hza : z = a := M.mate_inj hmz (hzb ▸ hmab)
      rwa [← hza]
    have hy2b : F.Adj y2 b := by
      obtain ⟨z, hz, hza⟩ := Finset.mem_image.1 (himg2 ▸ ha)
      rw [SimpleGraph.mem_neighborFinset] at hz
      obtain ⟨w, _, hmz⟩ := M.nbr_mate_in_S_of_max_cover S hmax hy2.1 hy2.2 z hz
      simp only [mateFn, hmz, Option.getD_some] at hza
      have hzb : z = b := M.mate_inj hmz (hza ▸ M.symm a b hmab)
      rwa [← hzb]
    have hlt := card_filter_lt_of_imp S M (M.aug3 hmab hy1.2 hy2.2 hy12 hy1a hy2b) hy1.1 hy1.2
      ((M.aug3_isSome hmab hy1.2 hy2.2 hy12 hy1a hy2b y1).2 (Or.inl rfl))
      (fun x _ hx => (M.aug3_isSome hmab hy1.2 hy2.2 hy12 hy1a hy2b x).2 (Or.inr (Or.inr hx)))
    exact absurd hlt (not_lt_of_ge (hmax _))
  · have hcov5 : covS.card = 5 := by omega
    let crossS := covS.filter fun x => ∀ w, M.mate x = some w → w ∉ S
    let inS := covS.filter fun x => ∃ w ∈ S, M.mate x = some w
    have hsplit : inS.card + crossS.card = 5 := by
      have h1 := card_filter_add_not covS (fun x => ∃ w ∈ S, M.mate x = some w)
      have heq : covS.filter (fun x => ¬ ∃ w ∈ S, M.mate x = some w) = crossS := by
        ext x; simp only [crossS, Finset.mem_filter]; constructor
        · rintro ⟨hx, hno⟩; exact ⟨hx, fun w hm hwS => hno ⟨w, hwS, hm⟩⟩
        · rintro ⟨hx, hno⟩; exact ⟨hx, fun ⟨w, hwS, hm⟩ => hno w hm hwS⟩
      rw [heq, hcov5] at h1; exact h1
    have hin_even : Even inS.card := by
      let Min : Matching F :=
        { mate := fun x => if x ∈ inS then M.mate x else none
          symm := fun x w h => by
            by_cases hx : x ∈ inS
            · rw [if_pos hx] at h
              have hxS : x ∈ S := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
              have hwS : w ∈ S := by
                obtain ⟨w', hw'S, hmw'⟩ := (Finset.mem_filter.1 hx).2
                rwa [Option.some.inj (h.symm.trans hmw')]
              have hwin : w ∈ inS := Finset.mem_filter.2
                ⟨Finset.mem_filter.2 ⟨hwS, by rw [M.symm x w h]; simp⟩, x, hxS, M.symm x w h⟩
              rw [if_pos hwin]; exact M.symm x w h
            · rw [if_neg hx] at h; cases h
          adj := fun x w h => by
            by_cases hx : x ∈ inS
            · rw [if_pos hx] at h; exact M.adj x w h
            · rw [if_neg hx] at h; cases h }
      have heq_cov : Min.coveredFinset = inS := by
        ext x
        simp only [coveredFinset, Min, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hx : x ∈ inS
        · simp [hx, (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2]
        · simp [hx]
      rw [← heq_cov]; exact Min.covered_card_even
    have hcross_le2 : crossS.card ≤ 2 := by
      have hsub : crossS.image mateFn ⊆ Finset.univ \ S := by
        intro w hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
        have hmx := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2
        cases hm : M.mate x with
        | none => rw [hm] at hmx; simp at hmx
        | some z =>
          rw [show mateFn x = z by simp [mateFn, hm]]
          exact Finset.mem_sdiff.2 ⟨Finset.mem_univ z, (Finset.mem_filter.1 hx).2 z hm⟩
      have hinj : Set.InjOn mateFn (crossS : Set W) := by
        intro x1 hx1 x2 hx2 heq
        have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hx1).1).2
        have h2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hx2).1).2
        cases hm1 : M.mate x1 with
        | none => rw [hm1] at h1; simp at h1
        | some z1 =>
          cases hm2 : M.mate x2 with
          | none => rw [hm2] at h2; simp at h2
          | some z2 =>
            simp only [mateFn, hm1, hm2, Option.getD_some] at heq
            subst heq; exact M.mate_inj hm1 hm2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, hout2] at hle; exact hle
    rcases hin_even with ⟨r, hr⟩
    have hcross1 : crossS.card = 1 := by omega
    have hin4 : inS.card = 4 := by omega
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.1 hcross1
    have hc_mem : c ∈ crossS := by rw [hc_eq]; simp
    have hcS : c ∈ S := (Finset.mem_filter.1 (Finset.mem_filter.1 hc_mem).1).1
    have hmc_some : (M.mate c).isSome := (Finset.mem_filter.1 (Finset.mem_filter.1 hc_mem).1).2
    cases hmc : M.mate c with
    | none => rw [hmc] at hmc_some; simp at hmc_some
    | some d =>
      have hd_notS : d ∉ S := (Finset.mem_filter.1 hc_mem).2 d hmc
      have hd_out : d ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ d, hd_notS⟩
      have he_card : ((Finset.univ \ S).erase d).card = 1 := by
        rw [Finset.card_erase_of_mem hd_out, hout2]
      obtain ⟨e, he_eq⟩ := Finset.card_eq_one.1 he_card
      have he_mem : e ∈ (Finset.univ \ S).erase d := by rw [he_eq]; simp
      have hed : e ≠ d := (Finset.mem_erase.1 he_mem).1
      have he_notS : e ∉ S := (Finset.mem_sdiff.1 (Finset.mem_erase.1 he_mem).2).2
      have hme : M.mate e = none := by
        cases hm : M.mate e with
        | none => rfl
        | some x =>
          have hxS : x ∈ S := by
            rcases htouch e x hm with h | h
            · exact absurd h he_notS
            · exact h
          have hx_cross : x ∈ crossS := by
            refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hxS, by rw [M.symm e x hm]; simp⟩,
              fun w hmw => ?_⟩
            have hwe : w = e := Option.some.inj (hmw.symm.trans (M.symm e x hm))
            rwa [hwe]
          rw [hc_eq, Finset.mem_singleton] at hx_cross
          subst hx_cross
          have := M.symm e x hm; rw [hmc] at this
          exact False.elim (hed (Option.some.inj this).symm)
      have hin_closed : ∀ x ∈ inS, ∃ w ∈ inS, M.mate x = some w := by
        intro x hx
        have hxS : x ∈ S := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
        obtain ⟨w, hwS, hmw⟩ := (Finset.mem_filter.1 hx).2
        exact ⟨w, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hwS, by rw [M.symm x w hmw]; simp⟩,
          x, hxS, M.symm x w hmw⟩, hmw⟩
      obtain ⟨a1, b1, a2, b2, ha1, hb1, ha2, hb2, hm1, hm2,
        _, _, _, _, hin_eq⟩ := extract_two_edges M inS hin4 hin_closed
      have hnocross_yc : ∀ a b : W, a ∈ inS → b ∈ inS → M.mate a = some b →
          ¬ (F.Adj y a ∧ F.Adj c b) := by
        rintro a b ha_in hb_in hmab ⟨hya, hcb⟩
        let M1 := M.delEdge hmc
        have hca : c ≠ a := fun h => by
          rw [h] at hmc; rw [hmc] at hmab
          exact hd_notS (Option.some.inj hmab ▸ (Finset.mem_filter.1 (Finset.mem_filter.1 hb_in).1).1)
        have hcb_ne : c ≠ b := fun h => by
          have := M.symm a b hmab; rw [← h, hmc] at this
          exact hd_notS (Option.some.inj this ▸ (Finset.mem_filter.1 (Finset.mem_filter.1 ha_in).1).1)
        have hda : d ≠ a := fun h => hd_notS (h ▸ (Finset.mem_filter.1 (Finset.mem_filter.1 ha_in).1).1)
        have hdb : d ≠ b := fun h => hd_notS (h ▸ (Finset.mem_filter.1 (Finset.mem_filter.1 hb_in).1).1)
        have hyc : y ≠ c := fun h => by rw [h, hmc] at hy; cases hy
        have hyd : y ≠ d := fun h => hd_notS (h ▸ hyS)
        have hmab1 : M1.mate a = some b := by dsimp only [M1, delEdge]; rw [if_neg (by tauto)]; exact hmab
        have hy1 : M1.mate y = none := by dsimp only [M1, delEdge]; rw [if_neg (by tauto)]; exact hy
        have hc1 : M1.mate c = none := by dsimp only [M1, delEdge]; rw [if_pos (Or.inl rfl)]
        let M' := M1.aug3 hmab1 hy1 hc1 hyc hya hcb
        have hlt := card_filter_lt_of_imp S M M' hyS hy
          ((M1.aug3_isSome hmab1 hy1 hc1 hyc hya hcb y).2 (Or.inl rfl))
          (fun x hxS hx => by
            rw [M1.aug3_isSome hmab1 hy1 hc1 hyc hya hcb, M.delEdge_isSome hmc]
            have hxd : x ≠ d := fun h => hd_notS (h ▸ hxS)
            by_cases hxc : x = c <;> tauto)
        exact absurd hlt (not_lt_of_ge (hmax M'))
      have hnot_yc : ¬ F.Adj y c := fun hyc => by
        obtain ⟨w, hw, hmw⟩ := M.nbr_mate_in_S_of_max_cover S hmax hyS hy c hyc
        rw [hmc] at hmw; exact hd_notS (Option.some.inj hmw ▸ (Finset.mem_erase.1 hw).2)
      have hnot_ye : ¬ F.Adj y e := fun hye => by
        obtain ⟨w, _, hmw⟩ := M.nbr_mate_in_S_of_max_cover S hmax hyS hy e hye
        rw [hme] at hmw; cases hmw
      have huniv_eq : ∀ x : W, x = y ∨ x = c ∨ x = d ∨ x = e ∨ x ∈ inS := by
        intro x
        by_cases hxS : x ∈ S
        · by_cases hmx : (M.mate x).isSome
          · have hx_cov : x ∈ covS := Finset.mem_filter.2 ⟨hxS, hmx⟩
            by_cases hx_in : x ∈ inS
            · exact Or.inr (Or.inr (Or.inr (Or.inr hx_in)))
            · have hx_cr : x ∈ crossS := by
                refine Finset.mem_filter.2 ⟨hx_cov, fun w hmw hwS => hx_in ?_⟩
                exact Finset.mem_filter.2 ⟨hx_cov, w, hwS, hmw⟩
              rw [hc_eq, Finset.mem_singleton] at hx_cr; exact Or.inr (Or.inl hx_cr)
          · have hxn : M.mate x = none := Option.not_isSome_iff_eq_none.1 hmx
            have hx_unc : x ∈ uncS := Finset.mem_filter.2 ⟨hxS, hxn⟩
            obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (by omega : uncS.card = 1)
            have h1 : x = z := by rw [hz] at hx_unc; exact Finset.mem_singleton.1 hx_unc
            have h2 : y = z := by rw [hz] at hy_unc; exact Finset.mem_singleton.1 hy_unc
            exact Or.inl (h1.trans h2.symm)
        · have hx_out : x ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxS⟩
          by_cases hxd : x = d
          · exact Or.inr (Or.inr (Or.inl hxd))
          · have hx_e : x ∈ (Finset.univ \ S).erase d := Finset.mem_erase.2 ⟨hxd, hx_out⟩
            rw [he_eq, Finset.mem_singleton] at hx_e; exact Or.inr (Or.inr (Or.inr (Or.inl hx_e)))
      have hy_in_cnt : (if F.Adj y d then 3 else 4) ≤ (inS.filter (F.Adj y)).card := by
        have hsub : F.neighborFinset y ⊆
            (if F.Adj y d then {d} else ∅) ∪ inS.filter (F.Adj y) := by
          intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
          rcases huniv_eq x with rfl | rfl | rfl | rfl | hxin
          · exact absurd rfl hx.ne
          · exact absurd hx hnot_yc
          · simp [hx]
          · exact absurd hx hnot_ye
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hxin, hx⟩)
        have hle := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
        have hu := Finset.card_union_le (if F.Adj y d then ({d} : Finset W) else ∅)
          (inS.filter (F.Adj y))
        have hd4 := hdeg y hyS
        by_cases hyd : F.Adj y d <;> simp [hyd] at hle hu ⊢ <;> omega
      have hc_in_cnt : (if F.Adj y d then 3 else 2) ≤ (inS.filter (F.Adj c)).card := by
        by_cases hyd : F.Adj y d
        · have hnot_ce : ¬ F.Adj c e := fun hce => by
            have hyc : y ≠ c := fun h => by rw [h, hmc] at hy; cases hy
            have hyd_ne : y ≠ d := hyd.ne
            have hye : y ≠ e := fun h => he_notS (h ▸ hyS)
            have hce_ne : e ≠ c := hce.ne.symm
            have hcd_ne : c ≠ d := M.ne_of_mate hmc
            let M1 := (M.delEdge hmc).addEdge hyd
              (by dsimp only [delEdge]; rw [if_neg (by tauto)]; exact hy)
              (by dsimp only [delEdge]; rw [if_pos (Or.inr rfl)])
            let M' := M1.addEdge hce
              (by dsimp only [M1, addEdge, delEdge]
                  rw [if_neg hyc.symm, if_neg hcd_ne, if_pos (Or.inl rfl)])
              (by dsimp only [M1, addEdge, delEdge]
                  rw [if_neg hye.symm, if_neg hed, if_neg (by tauto)]; exact hme)
            have hlt := card_filter_lt_of_imp S M M' hyS hy
              (by rw [M1.addEdge_isSome, (M.delEdge hmc).addEdge_isSome]; right; right; left; rfl)
              (fun x hxS hx => by
                rw [M1.addEdge_isSome, (M.delEdge hmc).addEdge_isSome, M.delEdge_isSome hmc]
                have hxd : x ≠ d := fun h => hd_notS (h ▸ hxS)
                by_cases hxc : x = c
                · exact Or.inl hxc
                · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hxc, hxd, hx⟩))))
            exact absurd hlt (not_lt_of_ge (hmax M'))
          have hsub : F.neighborFinset c ⊆ {d} ∪ inS.filter (F.Adj c) := by
            intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
            rcases huniv_eq x with rfl | rfl | rfl | rfl | hxin
            · exact absurd hx.symm hnot_yc
            · exact absurd rfl hx.ne
            · simp
            · exact absurd hx hnot_ce
            · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hxin, hx⟩)
          have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
          rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton] at hle
          have hd4 := hdeg c hcS; simp [hyd]; omega
        · have hsub : F.neighborFinset c ⊆ ({d, e} : Finset W) ∪ inS.filter (F.Adj c) := by
            intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
            rcases huniv_eq x with rfl | rfl | rfl | rfl | hxin
            · exact absurd hx.symm hnot_yc
            · exact absurd rfl hx.ne
            · simp
            · simp
            · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hxin, hx⟩)
          have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
          rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
          have hde2 : ({d, e} : Finset W).card ≤ 2 := Finset.card_le_two
          have hd4 := hdeg c hcS; simp [hyd]; omega
      have hsum5 : 5 ≤ (({a1, b1, a2, b2} : Finset W).filter (F.Adj y)).card +
          (({a1, b1, a2, b2} : Finset W).filter (F.Adj c)).card := by
        rw [← hin_eq]
        by_cases hyd : F.Adj y d <;> simp [hyd] at hy_in_cnt hc_in_cnt <;> omega
      rcases cross_pair_on_two_edges hsum5 with h | h | h | h
      · exact hnocross_yc a1 b1 ha1 hb1 hm1 h
      · exact hnocross_yc b1 a1 hb1 ha1 (M.symm a1 b1 hm1) h
      · exact hnocross_yc a2 b2 ha2 hb2 hm2 h
      · exact hnocross_yc b2 a2 hb2 ha2 (M.symm a2 b2 hm2) h

/-- Matching Lemma 4: Every 8-vertex graph with one vertex `w0` of degree `>= 1` and all other
    7 vertices of degree `>= 4` has a perfect matching. -/
private lemma pm8_one_low {W : Type} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj]
    (hcard : Fintype.card W = 8) (w0 : W)
    (hw0 : 1 ≤ F.degree w0) (hother : ∀ v : W, v ≠ w0 → 4 ≤ F.degree v) :
    ∃ M : Matching F, ∀ v : W, (M.mate v).isSome := by
  classical
  obtain ⟨M, hmax⟩ := exists_max_covered F
  refine ⟨M, fun v => ?_⟩
  by_contra hns
  have hv_none : M.mate v = none := Option.not_isSome_iff_eq_none.1 hns
  have htot := M.card_covered_add_uncovered
  rcases M.covered_card_even with ⟨r, hr⟩
  have hunc_ge2 : 2 ≤ M.uncoveredFinset.card := by
    have hpos : 0 < M.uncoveredFinset.card := Finset.card_pos.2 ⟨v, by simp [uncoveredFinset, hv_none]⟩
    omega
  have hunc_eq2 : M.uncoveredFinset.card = 2 := by
    by_contra hne2
    have hge4 : 4 ≤ M.uncoveredFinset.card := by omega
    have hcard_er : 3 ≤ (M.uncoveredFinset.erase w0).card := by
      by_cases hw : w0 ∈ M.uncoveredFinset
      · rw [Finset.card_erase_of_mem hw]; omega
      · rw [Finset.erase_eq_of_notMem hw]; omega
    obtain ⟨u1, hu1, u2, hu2, hu12⟩ := Finset.one_lt_card.1 (by omega : 1 < (M.uncoveredFinset.erase w0).card)
    have hu1w : u1 ≠ w0 := (Finset.mem_erase.1 hu1).1
    have hu2w : u2 ≠ w0 := (Finset.mem_erase.1 hu2).1
    have hu1n : M.mate u1 = none := (Finset.mem_filter.1 (Finset.mem_erase.1 hu1).2).2
    have hu2n : M.mate u2 = none := (Finset.mem_filter.1 (Finset.mem_erase.1 hu2).2).2
    have hle := (M.deg_sum_le_covered_of_max hmax hu12 hu1n hu2n).2.2.2
    have := hother u1 hu1w; have := hother u2 hu2w; omega
  have hcov6 : M.coveredFinset.card = 6 := by omega
  obtain ⟨u1, hu1, u2, hu2, hu12⟩ := Finset.one_lt_card.1 (by omega : 1 < M.uncoveredFinset.card)
  have hu1n : M.mate u1 = none := (Finset.mem_filter.1 hu1).2
  have hu2n : M.mate u2 = none := (Finset.mem_filter.1 hu2).2
  have hor_w0 : u1 = w0 ∨ u2 = w0 := by
    by_contra hno
    have hle := (M.deg_sum_le_covered_of_max hmax hu12 hu1n hu2n).2.2.2
    have := hother u1 (fun h => hno (Or.inl h))
    have := hother u2 (fun h => hno (Or.inr h))
    omega
  have hex_z : ∃ z : W, z ≠ w0 ∧ M.mate w0 = none ∧ M.mate z = none := by
    rcases hor_w0 with rfl | rfl
    · exact ⟨u2, hu12.symm, hu1n, hu2n⟩
    · exact ⟨u1, hu12, hu2n, hu1n⟩
  obtain ⟨z, hzw0, hmw0, hmz⟩ := hex_z
  obtain ⟨hnot_w0z, hw0_cov, _, _⟩ := M.deg_sum_le_covered_of_max hmax hzw0.symm hmw0 hmz
  have hpos_w0 : 0 < (F.neighborFinset w0).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hw0
  obtain ⟨a, ha_nbr⟩ := Finset.card_pos.1 hpos_w0
  rw [SimpleGraph.mem_neighborFinset] at ha_nbr
  have ha_cov := hw0_cov a ha_nbr
  cases hma : M.mate a with
  | none => rw [hma] at ha_cov; simp at ha_cov
  | some b =>
    have hab : a ≠ b := M.ne_of_mate hma
    have hmb : M.mate b = some a := M.symm a b hma
    have hbw0 : b ≠ w0 := fun h => by rw [h, hmw0] at hmb; cases hmb
    have hnot_zb : ¬ F.Adj z b := fun hzb =>
      not_lt_of_ge (hmax (M.aug3 hma hmw0 hmz hzw0.symm ha_nbr hzb))
        (M.card_aug3_gt hma hmw0 hmz hzw0.symm ha_nbr hzb)
    let T4 := (M.coveredFinset.erase a).erase b
    have hT4card : T4.card = 4 := by
      have ha_in : a ∈ M.coveredFinset := by simp [coveredFinset, hma]
      have hb_in : b ∈ M.coveredFinset.erase a :=
        Finset.mem_erase.2 ⟨hab.symm, by simp [coveredFinset, hmb]⟩
      rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem ha_in, hcov6]
    have hT4closed : ∀ x ∈ T4, ∃ y ∈ T4, M.mate x = some y := by
      intro x hx
      have hxb : x ≠ b := (Finset.mem_erase.1 hx).1
      have hxa : x ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
      have hxc : (M.mate x).isSome := (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2).2
      cases hmx : M.mate x with
      | none => rw [hmx] at hxc; simp at hxc
      | some y =>
        have hya : y ≠ a := fun h => by
          have := M.symm x y hmx; rw [h, hma] at this; exact hxb (Option.some.inj this.symm)
        have hyb : y ≠ b := fun h => hxa (M.mate_inj hmx (h ▸ hma))
        exact ⟨y, Finset.mem_erase.2 ⟨hyb, Finset.mem_erase.2 ⟨hya,
          by simp [coveredFinset, M.symm x y hmx]⟩⟩, rfl⟩
    obtain ⟨c1, d1, c2, d2, hc1, hd1, hc2, hd2, hm1, hm2,
      _, _, _, _, hT4eq⟩ := extract_two_edges M T4 hT4card hT4closed
    have hnocross_bz : ∀ c d : W, c ∈ T4 → d ∈ T4 → M.mate c = some d →
        ¬ (F.Adj b c ∧ F.Adj z d) := by
      rintro c d hc_in hd_in hmcd ⟨hbc, hzd⟩
      have hac : a ≠ c := (Finset.mem_erase.1 (Finset.mem_erase.1 hc_in).2).1.symm
      have had : a ≠ d := (Finset.mem_erase.1 (Finset.mem_erase.1 hd_in).2).1.symm
      exact not_lt_of_ge (hmax (M.aug5 hma hmcd hac had hmw0 hmz hzw0.symm ha_nbr hbc hzd.symm))
        (M.card_aug5_gt hma hmcd hac had hmw0 hmz hzw0.symm ha_nbr hbc hzd.symm)
    have huniv : ∀ x : W, x = w0 ∨ x = z ∨ x = a ∨ x = b ∨ x ∈ T4 := by
      intro x
      by_cases hmx : (M.mate x).isSome
      · by_cases hxa : x = a
        · exact Or.inr (Or.inr (Or.inl hxa))
        · by_cases hxb : x = b
          · exact Or.inr (Or.inr (Or.inr (Or.inl hxb)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_erase.2
              ⟨hxb, Finset.mem_erase.2 ⟨hxa, by simp [coveredFinset, hmx]⟩⟩))))
      · have hxn : M.mate x = none := Option.not_isSome_iff_eq_none.1 hmx
        have hx_unc : x ∈ M.uncoveredFinset := by simp [uncoveredFinset, hxn]
        have hpair : M.uncoveredFinset = {w0, z} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl <;> simp [uncoveredFinset, hmw0, hmz]
          · rw [Finset.card_pair hzw0.symm, hunc_eq2]
        rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hx_unc
        rcases hx_unc with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    have hsum5 : 5 ≤ (T4.filter (F.Adj b)).card + (T4.filter (F.Adj z)).card := by
      by_cases hwb : F.Adj w0 b
      · have hnot_za : ¬ F.Adj z a := fun hza =>
          not_lt_of_ge (hmax (M.aug3 hmb hmw0 hmz hzw0.symm hwb hza))
            (M.card_aug3_gt hmb hmw0 hmz hzw0.symm hwb hza)
        have hsub_z : F.neighborFinset z ⊆ T4.filter (F.Adj z) := by
          intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
          rcases huniv x with rfl | rfl | rfl | rfl | hx4
          · exact absurd hx.symm hnot_w0z
          · exact absurd rfl hx.ne
          · exact absurd hx hnot_za
          · exact absurd hx hnot_zb
          · exact Finset.mem_filter.2 ⟨hx4, hx⟩
        have hsub_b : F.neighborFinset b ⊆ ({w0, a} : Finset W) ∪ T4.filter (F.Adj b) := by
          intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
          rcases huniv x with rfl | rfl | rfl | rfl | hx4
          · simp
          · exact absurd hx.symm hnot_zb
          · simp
          · exact absurd rfl hx.ne
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx4, hx⟩)
        have hcz := Finset.card_le_card hsub_z
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hcz
        have hcb := le_trans (Finset.card_le_card hsub_b) (Finset.card_union_le _ _)
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hcb
        have h2 : ({w0, a} : Finset W).card ≤ 2 := Finset.card_le_two
        have := hother z hzw0; have := hother b hbw0; omega
      · have hsub_z : F.neighborFinset z ⊆ ({a} : Finset W) ∪ T4.filter (F.Adj z) := by
          intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
          rcases huniv x with rfl | rfl | rfl | rfl | hx4
          · exact absurd hx.symm hnot_w0z
          · exact absurd rfl hx.ne
          · simp
          · exact absurd hx hnot_zb
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx4, hx⟩)
        have hsub_b : F.neighborFinset b ⊆ ({a} : Finset W) ∪ T4.filter (F.Adj b) := by
          intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
          rcases huniv x with rfl | rfl | rfl | rfl | hx4
          · exact absurd hx.symm hwb
          · exact absurd hx.symm hnot_zb
          · simp
          · exact absurd rfl hx.ne
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx4, hx⟩)
        have hcz := le_trans (Finset.card_le_card hsub_z) (Finset.card_union_le _ _)
        rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton] at hcz
        have hcb := le_trans (Finset.card_le_card hsub_b) (Finset.card_union_le _ _)
        rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton] at hcb
        have := hother z hzw0; have := hother b hbw0; omega
    rw [hT4eq] at hsum5
    rcases cross_pair_on_two_edges hsum5 with h | h | h | h
    · exact hnocross_bz c1 d1 hc1 hd1 hm1 h
    · exact hnocross_bz d1 c1 hd1 hc1 (M.symm c1 d1 hm1) h
    · exact hnocross_bz c2 d2 hc2 hd2 hm2 h
    · exact hnocross_bz d2 c2 hd2 hc2 (M.symm c2 d2 hm2) h

/-- Helper for `perfect_matching_8`: orient one edge `{a, b}` so that if it is shared (`1, 1`),
    the first endpoint is adjacent to both `u` and `w` and the second to neither. -/
private lemma orient_edge_pm8 {W : Type} [DecidableEq W] {F : SimpleGraph W} [DecidableRel F.Adj]
    (M : Matching F) {u w a b : W} (hm : M.mate a = some b)
    (hnc : ∀ x y, M.mate x = some y → ¬ (F.Adj u x ∧ F.Adj w y))
    (heq : ((if F.Adj u a then 1 else 0) + (if F.Adj u b then 1 else 0)) +
           ((if F.Adj w a then 1 else 0) + (if F.Adj w b then 1 else 0)) = 2) :
    ∃ p q : W, M.mate p = some q ∧ ({p, q} : Finset W) = {a, b} ∧
      ((F.Adj u p ∧ F.Adj u q ∧ ¬ F.Adj w p ∧ ¬ F.Adj w q) ∨
       (¬ F.Adj u p ∧ ¬ F.Adj u q ∧ F.Adj w p ∧ F.Adj w q) ∨
       (F.Adj u p ∧ F.Adj w p ∧ ¬ F.Adj u q ∧ ¬ F.Adj w q)) := by
  have h1 := hnc a b hm; have h2 := hnc b a (M.symm a b hm)
  by_cases ua : F.Adj u a <;> by_cases ub : F.Adj u b <;>
  by_cases wa : F.Adj w a <;> by_cases wb : F.Adj w b
  all_goals first
    | exact ⟨a, b, hm, rfl, Or.inl ⟨ua, ub, wa, wb⟩⟩
    | exact ⟨a, b, hm, rfl, Or.inr (Or.inl ⟨ua, ub, wa, wb⟩)⟩
    | exact ⟨a, b, hm, rfl, Or.inr (Or.inr ⟨ua, wa, ub, wb⟩)⟩
    | exact ⟨b, a, M.symm a b hm, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
        Or.inr (Or.inr ⟨ub, wb, ua, wa⟩)⟩
    | exact False.elim (h1 ⟨ua, wb⟩)
    | exact False.elim (h2 ⟨ub, wa⟩)
    | exact False.elim (by simp only [ua, ub, wa, wb, ↓reduceIte] at heq; omega)

/-- Helper for `perfect_matching_8` Case 1 (all 3 edges shared): contradicts `alpha <= 4`. -/
private lemma pm8_shared3 {W : Type} [Fintype W] [DecidableEq W] {F : SimpleGraph W}
    (M : Matching F) (hmax : ∀ M' : Matching F, M'.coveredFinset.card ≤ M.coveredFinset.card)
    {u w p1 q1 p2 q2 p3 q3 : W}
    (huw : u ≠ w) (hun : M.mate u = none) (hwn : M.mate w = none) (hnot_uw : ¬ F.Adj u w)
    (h1 : M.mate p1 = some q1) (h2 : M.mate p2 = some q2) (h3 : M.mate p3 = some q3)
    (hd12 : Disjoint ({p1, q1} : Finset W) {p2, q2})
    (hd13 : Disjoint ({p1, q1} : Finset W) {p3, q3})
    (hd23 : Disjoint ({p2, q2} : Finset W) {p3, q3})
    (hup1 : F.Adj u p1) (hwp1 : F.Adj w p1) (huq1 : ¬ F.Adj u q1) (hwq1 : ¬ F.Adj w q1)
    (hup2 : F.Adj u p2) (hwp2 : F.Adj w p2) (huq2 : ¬ F.Adj u q2) (hwq2 : ¬ F.Adj w q2)
    (hup3 : F.Adj u p3) (hwp3 : F.Adj w p3) (huq3 : ¬ F.Adj u q3) (hwq3 : ¬ F.Adj w q3)
    (halpha : ¬ ∃ A : Finset W, A.card = 5 ∧ ∀ a ∈ A, ∀ b ∈ A, ¬ F.Adj a b) : False := by
  have hdisj_ne : ∀ {x1 y1 x2 y2 : W}, Disjoint ({x1, y1} : Finset W) {x2, y2} →
      x1 ≠ x2 ∧ x1 ≠ y2 ∧ y1 ≠ x2 ∧ y1 ≠ y2 := fun {x1 y1 x2 y2} hd => by
    rw [Finset.disjoint_left] at hd
    refine ⟨fun h => hd (a := x1) (by simp) (by simp [h]),
      fun h => hd (a := x1) (by simp) (by simp [h]),
      fun h => hd (a := y1) (by simp) (by simp [h]),
      fun h => hd (a := y1) (by simp) (by simp [h])⟩
  obtain ⟨hp12, hp1q2, _, hq12⟩ := hdisj_ne hd12
  obtain ⟨hp13, hp1q3, _, hq13⟩ := hdisj_ne hd13
  obtain ⟨hp23, hp2q3, _, hq23⟩ := hdisj_ne hd23
  have hno5 : ∀ x1 y1 x2 y2, M.mate x1 = some y1 → M.mate x2 = some y2 →
      x1 ≠ x2 → x1 ≠ y2 → F.Adj u x1 → F.Adj y1 y2 → F.Adj x2 w → False :=
    fun x1 y1 x2 y2 ha hb hx1 hx2 hux hy hxw =>
      not_lt_of_ge (hmax (M.aug5 ha (M.symm x2 y2 hb) hx2 hx1 hun hwn huw hux hy hxw))
        (M.card_aug5_gt ha (M.symm x2 y2 hb) hx2 hx1 hun hwn huw hux hy hxw)
  have hq1q2 : ¬ F.Adj q1 q2 := fun h => hno5 p1 q1 p2 q2 h1 h2 hp12 hp1q2 hup1 h hwp2.symm
  have hq1q3 : ¬ F.Adj q1 q3 := fun h => hno5 p1 q1 p3 q3 h1 h3 hp13 hp1q3 hup1 h hwp3.symm
  have hq2q3 : ¬ F.Adj q2 q3 := fun h => hno5 p2 q2 p3 q3 h2 h3 hp23 hp2q3 hup2 h hwp3.symm
  have huq1_ne : u ≠ q1 := fun h => by have := M.symm p1 q1 h1; rw [← h, hun] at this; cases this
  have huq2_ne : u ≠ q2 := fun h => by have := M.symm p2 q2 h2; rw [← h, hun] at this; cases this
  have huq3_ne : u ≠ q3 := fun h => by have := M.symm p3 q3 h3; rw [← h, hun] at this; cases this
  have hwq1_ne : w ≠ q1 := fun h => by have := M.symm p1 q1 h1; rw [← h, hwn] at this; cases this
  have hwq2_ne : w ≠ q2 := fun h => by have := M.symm p2 q2 h2; rw [← h, hwn] at this; cases this
  have hwq3_ne : w ≠ q3 := fun h => by have := M.symm p3 q3 h3; rw [← h, hwn] at this; cases this
  refine halpha ⟨{u, w, q1, q2, q3}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hq23]
    · simp [hq12, hq13]
    · simp [hwq1_ne, hwq2_ne, hwq3_ne]
    · simp [huw, huq1_ne, huq2_ne, huq3_ne]
  · intro x hx y hy hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact hadj.ne rfl
      | exact hnot_uw hadj | exact hnot_uw hadj.symm
      | exact huq1 hadj | exact huq1 hadj.symm
      | exact huq2 hadj | exact huq2 hadj.symm
      | exact huq3 hadj | exact huq3 hadj.symm
      | exact hwq1 hadj | exact hwq1 hadj.symm
      | exact hwq2 hadj | exact hwq2 hadj.symm
      | exact hwq3 hadj | exact hwq3 hadj.symm
      | exact hq1q2 hadj | exact hq1q2 hadj.symm
      | exact hq1q3 hadj | exact hq1q3 hadj.symm
      | exact hq2q3 hadj | exact hq2q3 hadj.symm

/-- Helper for `perfect_matching_8` Case 2 (one U-edge, one V-edge, one shared edge). -/
private lemma pm8_mixed {W : Type} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj]
    (M : Matching F) (hmax : ∀ M' : Matching F, M'.coveredFinset.card ≤ M.coveredFinset.card)
    {u w u1 u2 v1 v2 p q : W}
    (huw : u ≠ w) (hun : M.mate u = none) (hwn : M.mate w = none)
    (hunc2 : M.uncoveredFinset.card = 2) (hdegq : 3 ≤ F.degree q)
    (hmU : M.mate u1 = some u2) (hmV : M.mate v1 = some v2) (hmS : M.mate p = some q)
    (hcov_eq : ({u1, u2} : Finset W) ∪ {v1, v2} ∪ {p, q} = M.coveredFinset)
    (hdUS : Disjoint ({u1, u2} : Finset W) {p, q})
    (hdVS : Disjoint ({v1, v2} : Finset W) {p, q})
    (huu1 : F.Adj u u1) (huu2 : F.Adj u u2) (hwv1 : F.Adj w v1) (hwv2 : F.Adj w v2)
    (hup : F.Adj u p) (hwp : F.Adj w p) (huq : ¬ F.Adj u q) (hwq : ¬ F.Adj w q) : False := by
  have hdisj_ne : ∀ {x1 y1 x2 y2 : W}, Disjoint ({x1, y1} : Finset W) {x2, y2} →
      x1 ≠ x2 ∧ x1 ≠ y2 ∧ y1 ≠ x2 ∧ y1 ≠ y2 := fun {x1 y1 x2 y2} hd => by
    rw [Finset.disjoint_left] at hd
    refine ⟨fun h => hd (a := x1) (by simp) (by simp [h]),
      fun h => hd (a := x1) (by simp) (by simp [h]),
      fun h => hd (a := y1) (by simp) (by simp [h]),
      fun h => hd (a := y1) (by simp) (by simp [h])⟩
  obtain ⟨hu1p, hu1q, hu2p, hu2q⟩ := hdisj_ne hdUS
  obtain ⟨hv1p, hv1q, hv2p, hv2q⟩ := hdisj_ne hdVS
  have hno5 : ∀ x1 y1 x2 y2, M.mate x1 = some y1 → M.mate x2 = some y2 →
      x1 ≠ x2 → x1 ≠ y2 → F.Adj u x1 → F.Adj y1 y2 → F.Adj x2 w → False :=
    fun x1 y1 x2 y2 ha hb hx1 hx2 hux hy hxw =>
      not_lt_of_ge (hmax (M.aug5 ha (M.symm x2 y2 hb) hx2 hx1 hun hwn huw hux hy hxw))
        (M.card_aug5_gt ha (M.symm x2 y2 hb) hx2 hx1 hun hwn huw hux hy hxw)
  have hqu1 : ¬ F.Adj q u1 := fun h => hno5 u2 u1 p q (M.symm u1 u2 hmU) hmS hu2p hu2q huu2 h.symm hwp.symm
  have hqu2 : ¬ F.Adj q u2 := fun h => hno5 u1 u2 p q hmU hmS hu1p hu1q huu1 h.symm hwp.symm
  have hqv1 : ¬ F.Adj q v1 := fun h => hno5 p q v2 v1 hmS (M.symm v1 v2 hmV) hv2p.symm hv1p.symm hup h hwv2.symm
  have hqv2 : ¬ F.Adj q v2 := fun h => hno5 p q v1 v2 hmS hmV hv1p.symm hv2p.symm hup h hwv1.symm
  have hsub : F.neighborFinset q ⊆ {p} := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx
    by_cases hxm : (M.mate x).isSome
    · have hx_cov : x ∈ M.coveredFinset := by simp [coveredFinset, hxm]
      rw [← hcov_eq] at hx_cov
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx_cov
      rcases hx_cov with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)
      · exact absurd hx hqu1
      · exact absurd hx hqu2
      · exact absurd hx hqv1
      · exact absurd hx hqv2
      · simp
      · exact absurd rfl hx.ne
    · have hxn : M.mate x = none := Option.not_isSome_iff_eq_none.1 hxm
      have hpair : M.uncoveredFinset = {u, w} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> simp [uncoveredFinset, hun, hwn]
        · rw [Finset.card_pair huw, hunc2]
      have hx_unc : x ∈ ({u, w} : Finset W) := by rw [← hpair]; simp [uncoveredFinset, hxn]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_unc
      rcases hx_unc with rfl | rfl
      · exact absurd hx.symm huq
      · exact absurd hx.symm hwq
  have hle := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton] at hle
  omega

/-- Dispatch helper for `perfect_matching_8` once the 3 edges are oriented. -/
private lemma pm8_dispatch {W : Type} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj]
    (M : Matching F) (hmax : ∀ M' : Matching F, M'.coveredFinset.card ≤ M.coveredFinset.card)
    (hdeg : ∀ v : W, 3 ≤ F.degree v)
    (halpha : ¬ ∃ A : Finset W, A.card = 5 ∧ ∀ a ∈ A, ∀ b ∈ A, ¬ F.Adj a b)
    {u w p1 q1 p2 q2 p3 q3 : W}
    (huw : u ≠ w) (hun : M.mate u = none) (hwn : M.mate w = none)
    (hnot_uw : ¬ F.Adj u w) (hunc2 : M.uncoveredFinset.card = 2)
    (hp1 : M.mate p1 = some q1) (hp2 : M.mate p2 = some q2) (hp3 : M.mate p3 = some q3)
    (hd12 : Disjoint ({p1, q1} : Finset W) {p2, q2})
    (hd13 : Disjoint ({p1, q1} : Finset W) {p3, q3})
    (hd23 : Disjoint ({p2, q2} : Finset W) {p3, q3})
    (hcov_union : ({p1, q1} : Finset W) ∪ {p2, q2} ∪ {p3, q3} = M.coveredFinset)
    (hu_p : ((if F.Adj u p1 then 1 else 0) + (if F.Adj u q1 then 1 else 0)) +
            ((if F.Adj u p2 then 1 else 0) + (if F.Adj u q2 then 1 else 0)) +
            ((if F.Adj u p3 then 1 else 0) + (if F.Adj u q3 then 1 else 0)) = 3)
    (hc1 : (F.Adj u p1 ∧ F.Adj u q1 ∧ ¬ F.Adj w p1 ∧ ¬ F.Adj w q1) ∨
           (¬ F.Adj u p1 ∧ ¬ F.Adj u q1 ∧ F.Adj w p1 ∧ F.Adj w q1) ∨
           (F.Adj u p1 ∧ F.Adj w p1 ∧ ¬ F.Adj u q1 ∧ ¬ F.Adj w q1))
    (hc2 : (F.Adj u p2 ∧ F.Adj u q2 ∧ ¬ F.Adj w p2 ∧ ¬ F.Adj w q2) ∨
           (¬ F.Adj u p2 ∧ ¬ F.Adj u q2 ∧ F.Adj w p2 ∧ F.Adj w q2) ∨
           (F.Adj u p2 ∧ F.Adj w p2 ∧ ¬ F.Adj u q2 ∧ ¬ F.Adj w q2))
    (hc3 : (F.Adj u p3 ∧ F.Adj u q3 ∧ ¬ F.Adj w p3 ∧ ¬ F.Adj w q3) ∨
           (¬ F.Adj u p3 ∧ ¬ F.Adj u q3 ∧ F.Adj w p3 ∧ F.Adj w q3) ∨
           (F.Adj u p3 ∧ F.Adj w p3 ∧ ¬ F.Adj u q3 ∧ ¬ F.Adj w q3)) : False := by
  have hunion_perm : ∀ A B C : Finset W, A ∪ B ∪ C = M.coveredFinset →
      B ∪ A ∪ C = M.coveredFinset ∧ A ∪ C ∪ B = M.coveredFinset := fun A B C h => by
    refine ⟨by rw [Finset.union_comm B A, h], by rw [Finset.union_assoc, Finset.union_comm C B,
      ← Finset.union_assoc, h]⟩
  have h132 : ({p1, q1} : Finset W) ∪ {p3, q3} ∪ {p2, q2} = M.coveredFinset :=
    (hunion_perm _ _ _ hcov_union).2
  have h213 : ({p2, q2} : Finset W) ∪ {p1, q1} ∪ {p3, q3} = M.coveredFinset :=
    (hunion_perm _ _ _ hcov_union).1
  have h231 : ({p2, q2} : Finset W) ∪ {p3, q3} ∪ {p1, q1} = M.coveredFinset :=
    (hunion_perm _ _ _ h213).2
  have h312 : ({p3, q3} : Finset W) ∪ {p1, q1} ∪ {p2, q2} = M.coveredFinset :=
    (hunion_perm _ _ _ h132).1
  have h321 : ({p3, q3} : Finset W) ∪ {p2, q2} ∪ {p1, q1} = M.coveredFinset :=
    (hunion_perm _ _ _ h231).1
  rcases hc1 with ⟨hu1a, hu1b, _, _⟩ | ⟨hu1a, hu1b, hw1a, hw1b⟩ | ⟨hu1a, hw1a, hu1b, hw1b⟩
  · rcases hc2 with ⟨hu2a, hu2b, _, _⟩ | ⟨hu2a, hu2b, hw2a, hw2b⟩ | ⟨hu2a, hw2a, hu2b, hw2b⟩
    · simp [hu1a, hu1b, hu2a, hu2b] at hu_p; omega
    · rcases hc3 with ⟨hu3a, hu3b, _, _⟩ | ⟨hu3a, hu3b, _, _⟩ | ⟨hu3a, hw3a, hu3b, hw3b⟩
      · simp [hu1a, hu1b, hu2a, hu2b, hu3a, hu3b] at hu_p
      · simp [hu1a, hu1b, hu2a, hu2b, hu3a, hu3b] at hu_p
      · exact pm8_mixed M hmax huw hun hwn hunc2 (hdeg q3) hp1 hp2 hp3 hcov_union hd13 hd23
          hu1a hu1b hw2a hw2b hu3a hw3a hu3b hw3b
    · rcases hc3 with ⟨hu3a, hu3b, _, _⟩ | ⟨hu3a, hu3b, hw3a, hw3b⟩ | ⟨hu3a, _, hu3b, _⟩
      · simp [hu1a, hu1b, hu2a, hu2b, hu3a, hu3b] at hu_p
      · exact pm8_mixed M hmax huw hun hwn hunc2 (hdeg q2) hp1 hp3 hp2 h132 hd12 hd23.symm
          hu1a hu1b hw3a hw3b hu2a hw2a hu2b hw2b
      · simp [hu1a, hu1b, hu2a, hu2b, hu3a, hu3b] at hu_p
  · rcases hc2 with ⟨hu2a, hu2b, _, _⟩ | ⟨hu2a, hu2b, _, _⟩ | ⟨hu2a, hw2a, hu2b, hw2b⟩
    · rcases hc3 with ⟨hu3a, hu3b, _, _⟩ | ⟨hu3a, hu3b, _, _⟩ | ⟨hu3a, hw3a, hu3b, hw3b⟩
      · simp [hu1a, hu1b, hu2a, hu2b, hu3a, hu3b] at hu_p
      · simp [hu1a, hu1b, hu2a, hu2b, hu3a, hu3b] at hu_p
      · exact pm8_mixed M hmax huw hun hwn hunc2 (hdeg q3) hp2 hp1 hp3 h213 hd23 hd13
          hu2a hu2b hw1a hw1b hu3a hw3a hu3b hw3b
    · simp [hu1a, hu1b, hu2a, hu2b] at hu_p
      split_ifs at hu_p <;> omega
    · rcases hc3 with ⟨hu3a, hu3b, _, _⟩ | ⟨hu3a, hu3b, _, _⟩ | ⟨hu3a, _, hu3b, _⟩
      · exact pm8_mixed M hmax huw hun hwn hunc2 (hdeg q2) hp3 hp1 hp2 h312 hd23.symm hd12
          hu3a hu3b hw1a hw1b hu2a hw2a hu2b hw2b
      · simp [hu1a, hu1b, hu2a, hu2b, hu3a, hu3b] at hu_p
      · simp [hu1a, hu1b, hu2a, hu2b, hu3a, hu3b] at hu_p
  · rcases hc2 with ⟨hu2a, hu2b, _, _⟩ | ⟨hu2a, hu2b, hw2a, hw2b⟩ | ⟨hu2a, hw2a, hu2b, hw2b⟩
    · rcases hc3 with ⟨hu3a, hu3b, _, _⟩ | ⟨hu3a, hu3b, hw3a, hw3b⟩ | ⟨hu3a, _, hu3b, _⟩
      · simp [hu1a, hu1b, hu2a, hu2b, hu3a, hu3b] at hu_p
      · exact pm8_mixed M hmax huw hun hwn hunc2 (hdeg q1) hp2 hp3 hp1 h231 hd12.symm hd13.symm
          hu2a hu2b hw3a hw3b hu1a hw1a hu1b hw1b
      · simp [hu1a, hu1b, hu2a, hu2b, hu3a, hu3b] at hu_p
    · rcases hc3 with ⟨hu3a, hu3b, _, _⟩ | ⟨hu3a, hu3b, _, _⟩ | ⟨hu3a, _, hu3b, _⟩
      · exact pm8_mixed M hmax huw hun hwn hunc2 (hdeg q1) hp3 hp2 hp1 h321 hd13.symm hd12.symm
          hu3a hu3b hw2a hw2b hu1a hw1a hu1b hw1b
      · simp [hu1a, hu1b, hu2a, hu2b, hu3a, hu3b] at hu_p
      · simp [hu1a, hu1b, hu2a, hu2b, hu3a, hu3b] at hu_p
    · rcases hc3 with ⟨hu3a, hu3b, _, _⟩ | ⟨hu3a, hu3b, _, _⟩ | ⟨hu3a, hw3a, hu3b, hw3b⟩
      · simp [hu1a, hu1b, hu2a, hu2b, hu3a, hu3b] at hu_p
      · simp [hu1a, hu1b, hu2a, hu2b, hu3a, hu3b] at hu_p
      · exact pm8_shared3 M hmax huw hun hwn hnot_uw hp1 hp2 hp3 hd12 hd13 hd23
          hu1a hw1a hu1b hw1b hu2a hw2a hu2b hw2b hu3a hw3a hu3b hw3b halpha

/-- Matching Lemma 5: Every 8-vertex graph with `minDeg >= 3` and `alpha <= 4`
    (no 5-element independent set) has a perfect matching. -/
private lemma perfect_matching_8 {W : Type} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj]
    (hcard : Fintype.card W = 8) (hdeg : ∀ v : W, 3 ≤ F.degree v)
    (halpha : ¬ ∃ A : Finset W, A.card = 5 ∧ ∀ a ∈ A, ∀ b ∈ A, ¬ F.Adj a b) :
    ∃ M : Matching F, ∀ v : W, (M.mate v).isSome := by
  classical
  obtain ⟨M, hmax⟩ := exists_max_covered F
  refine ⟨M, fun v => ?_⟩
  by_contra hns
  have hv_none : M.mate v = none := Option.not_isSome_iff_eq_none.1 hns
  have htot := M.card_covered_add_uncovered
  rcases M.covered_card_even with ⟨r, hr⟩
  have hunc_ge2 : 2 ≤ M.uncoveredFinset.card := by
    have hpos : 0 < M.uncoveredFinset.card := Finset.card_pos.2 ⟨v, by simp [uncoveredFinset, hv_none]⟩
    omega
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.1 (by omega : 1 < M.uncoveredFinset.card)
  have hun : M.mate u = none := (Finset.mem_filter.1 hu).2
  have hwn : M.mate w = none := (Finset.mem_filter.1 hw).2
  obtain ⟨hnot_uw, hu_cov, hw_cov, hsum_le⟩ := M.deg_sum_le_covered_of_max hmax huw hun hwn
  have hcov6 : M.coveredFinset.card = 6 := by have := hdeg u; have := hdeg w; omega
  have hunc2 : M.uncoveredFinset.card = 2 := by omega
  have hdu3 : F.degree u = 3 := by have := hdeg u; have := hdeg w; omega
  have hdw3 : F.degree w = 3 := by have := hdeg u; have := hdeg w; omega
  have hclosed : ∀ x ∈ M.coveredFinset, ∃ y ∈ M.coveredFinset, M.mate x = some y := by
    intro x hx
    have hxs : (M.mate x).isSome := (Finset.mem_filter.1 hx).2
    cases hmx : M.mate x with
    | none => rw [hmx] at hxs; simp at hxs
    | some y => exact ⟨y, by simp [coveredFinset, M.symm x y hmx], rfl⟩
  obtain ⟨a1, b1, a2, b2, a3, b3, hm1, hm2, hm3, hTeq,
    h12a, h12b, h13a, h13b, h12c, h12d, h13c, h13d, h23a, h23b, h23c, h23d⟩ :=
    extract_three_edges M M.coveredFinset hcov6 hclosed
  have hnc : ∀ a b, M.mate a = some b → ¬ (F.Adj u a ∧ F.Adj w b) := fun a b hm ⟨h1, h2⟩ =>
    not_lt_of_ge (hmax (M.aug3 hm hun hwn huw h1 h2)) (M.card_aug3_gt hm hun hwn huw h1 h2)
  let ec : W → W → W → ℕ := fun x a b => (if F.Adj x a then 1 else 0) + (if F.Adj x b then 1 else 0)
  have hdeg_split : ∀ x, M.mate x = none →
      (∀ z, F.Adj x z → (M.mate z).isSome) →
      F.degree x = ec x a1 b1 + ec x a2 b2 + ec x a3 b3 := by
    intro x _ hxcov
    have hsub : F.neighborFinset x = M.coveredFinset.filter (F.Adj x) := by
      ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, coveredFinset,
        Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨hxcov z h, h⟩, fun h => h.2⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub, ← hTeq]
    have hab1 : a1 ≠ b1 := M.ne_of_mate hm1
    have hab2 : a2 ≠ b2 := M.ne_of_mate hm2
    have hab3 : a3 ≠ b3 := M.ne_of_mate hm3
    have hpair_card : ∀ a b : W, a ≠ b → (({a, b} : Finset W).filter (F.Adj x)).card = ec x a b := by
      intro a b hab
      have hsp : ({a, b} : Finset W) = {a} ∪ {b} := rfl
      rw [hsp, Finset.filter_union, Finset.card_union_of_disjoint,
        Finset.filter_singleton, Finset.filter_singleton]
      · dsimp only [ec]; by_cases ha : F.Adj x a <;> by_cases hb : F.Adj x b <;> simp [ha, hb]
      · rw [Finset.disjoint_left]; intro z h1 h2
        simp only [Finset.mem_filter, Finset.mem_singleton] at h1 h2
        exact hab (h1.1.symm.trans h2.1)
    have hsp3 : ({a1, b1, a2, b2, a3, b3} : Finset W) =
        ({a1, b1} : Finset W) ∪ ({a2, b2} ∪ {a3, b3}) := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
    rw [hsp3, Finset.filter_union, Finset.filter_union,
      Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      hpair_card a1 b1 hab1, hpair_card a2 b2 hab2, hpair_card a3 b3 hab3]
    · omega
    · rw [Finset.disjoint_left]; intro z h1 h2
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1.1 with rfl | rfl <;> rcases h2.1 with rfl | rfl
      · exact h23a rfl
      · exact h23b rfl
      · exact h23c rfl
      · exact h23d rfl
    · rw [Finset.disjoint_left]; intro z h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1.1 with rfl | rfl <;> rcases h2 with ⟨rfl | rfl, _⟩ | ⟨rfl | rfl, _⟩
      · exact h12a rfl
      · exact h12b rfl
      · exact h13a rfl
      · exact h13b rfl
      · exact h12c rfl
      · exact h12d rfl
      · exact h13c rfl
      · exact h13d rfl
  have hu_eq : ec u a1 b1 + ec u a2 b2 + ec u a3 b3 = 3 := by
    rw [← hdeg_split u hun hu_cov]; exact hdu3
  have hw_eq : ec w a1 b1 + ec w a2 b2 + ec w a3 b3 = 3 := by
    rw [← hdeg_split w hwn hw_cov]; exact hdw3
  have hec_le2 : ∀ a b, M.mate a = some b → ec u a b + ec w a b ≤ 2 := fun a b hm => by
    have h1 := hnc a b hm; have h2 := hnc b a (M.symm a b hm)
    dsimp only [ec]
    by_cases ua : F.Adj u a <;> by_cases ub : F.Adj u b <;>
    by_cases wa : F.Adj w a <;> by_cases wb : F.Adj w b <;> simp_all
  have h1le := hec_le2 a1 b1 hm1; have h2le := hec_le2 a2 b2 hm2; have h3le := hec_le2 a3 b3 hm3
  have h1eq : ec u a1 b1 + ec w a1 b1 = 2 := by omega
  have h2eq : ec u a2 b2 + ec w a2 b2 = 2 := by omega
  have h3eq : ec u a3 b3 + ec w a3 b3 = 2 := by omega
  obtain ⟨p1, q1, hp1, hset1, hc1⟩ := orient_edge_pm8 M hm1 hnc h1eq
  obtain ⟨p2, q2, hp2, hset2, hc2⟩ := orient_edge_pm8 M hm2 hnc h2eq
  obtain ⟨p3, q3, hp3, hset3, hc3⟩ := orient_edge_pm8 M hm3 hnc h3eq
  have hd12 : Disjoint ({p1, q1} : Finset W) {p2, q2} := by
    rw [hset1, hset2, Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
    · exact h12a rfl
    · exact h12b rfl
    · exact h12c rfl
    · exact h12d rfl
  have hd13 : Disjoint ({p1, q1} : Finset W) {p3, q3} := by
    rw [hset1, hset3, Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
    · exact h13a rfl
    · exact h13b rfl
    · exact h13c rfl
    · exact h13d rfl
  have hd23 : Disjoint ({p2, q2} : Finset W) {p3, q3} := by
    rw [hset2, hset3, Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
    · exact h23a rfl
    · exact h23b rfl
    · exact h23c rfl
    · exact h23d rfl
  have hcov_union : ({p1, q1} : Finset W) ∪ {p2, q2} ∪ {p3, q3} = M.coveredFinset := by
    rw [hset1, hset2, hset3, ← hTeq]
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  have hec_eq : ∀ a b p q, ({p, q} : Finset W) = {a, b} → M.mate a = some b →
      ec u a b = ec u p q := fun a b p q hs hm => by
    have hab : a ≠ b := M.ne_of_mate hm
    have hp_mem : p ∈ ({a, b} : Finset W) := hs ▸ Finset.mem_insert_self p {q}
    have hq_mem : q ∈ ({a, b} : Finset W) := hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem hq_mem
    have hpq : p ≠ q := fun h => by
      subst h
      have hcard_eq := congrArg Finset.card hs
      rw [Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair hab] at hcard_eq
      omega
    dsimp only [ec]
    rcases hp_mem with rfl | rfl <;> rcases hq_mem with rfl | rfl
    · exact absurd rfl hpq
    · rfl
    · omega
    · exact absurd rfl hpq
  have hu_p : ec u p1 q1 + ec u p2 q2 + ec u p3 q3 = 3 := by
    rw [← hec_eq a1 b1 p1 q1 hset1 hm1, ← hec_eq a2 b2 p2 q2 hset2 hm2,
      ← hec_eq a3 b3 p3 q3 hset3 hm3]; exact hu_eq
  exact pm8_dispatch M hmax hdeg halpha huw hun hwn hnot_uw hunc2 hp1 hp2 hp3
    hd12 hd13 hd23 hcov_union hu_p hc1 hc2 hc3

/-- Helper for `cover_five_of_deg_three` Subcase B1 (`k = 2, r = 0`): `M` matches `S \ {y}`
    internally as `{a1, b1}, {a2, b2}`, all 3 vertices of `W \ S` are uncovered, and some edge
    `a1 ~ w` leaves `S`. -/
private lemma cover5_k2r0 {W : Type} [Fintype W] [DecidableEq W] {F : SimpleGraph W}
    [DecidableRel F.Adj]
    (S : Finset W) (M : Matching F)
    (hmax : ∀ M' : Matching F,
      (S.filter fun v => (M'.mate v).isSome).card ≤ (S.filter fun v => (M.mate v).isSome).card)
    (hdeg : ∀ v ∈ S, 3 ≤ F.degree v)
    {y a1 b1 a2 b2 w : W}
    (hyS : y ∈ S) (ha1S : a1 ∈ S) (hb1S : b1 ∈ S) (ha2S : a2 ∈ S) (hb2S : b2 ∈ S)
    (hw_notS : w ∉ S) (hS_eq : S = {y, a1, b1, a2, b2})
    (hy : M.mate y = none) (hm1 : M.mate a1 = some b1) (hm2 : M.mate a2 = some b2)
    (ha12 : a1 ≠ a2) (ha1b2 : a1 ≠ b2) (hb1a2 : b1 ≠ a2) (hb1b2 : b1 ≠ b2)
    (hout_none : ∀ z : W, z ∉ S → M.mate z = none)
    (ha1w : F.Adj a1 w) : False := by
  have hy_not_out : ∀ z : W, z ∉ S → ¬ F.Adj y z := fun z hz hyz => by
    have hzn : M.mate z = none := hout_none z hz
    have hlt := card_filter_lt_of_imp S M (M.addEdge hyz hy hzn) hyS hy
      ((M.addEdge_isSome hyz hy hzn y).2 (Or.inl rfl))
      (fun x _ hx => (M.addEdge_isSome hyz hy hzn x).2 (Or.inr (Or.inr hx)))
    exact absurd hlt (not_lt_of_ge (hmax _))
  -- `¬ F.Adj y b1` (else replace `{a1, b1}` with `{a1, w}, {y, b1}`!)
  have hnot_yb1 : ¬ F.Adj y b1 := fun hyb1 => by
    have hwn : M.mate w = none := hout_none w hw_notS
    have hyw : y ≠ w := fun h => hw_notS (h ▸ hyS)
    have hlt := card_filter_lt_of_imp S M (M.aug3 hm1 hwn hy hyw.symm ha1w.symm hyb1) hyS hy
      ((M.aug3_isSome hm1 hwn hy hyw.symm ha1w.symm hyb1 y).2 (Or.inr (Or.inl rfl)))
      (fun x _ hx => (M.aug3_isSome hm1 hwn hy hyw.symm ha1w.symm hyb1 x).2 (Or.inr (Or.inr hx)))
    exact absurd hlt (not_lt_of_ge (hmax _))
  -- `deg(y) >= 3`, all neighbors of `y` lie in `{a1, a2, b2}` (size 3), so `y ~ a1, y ~ a2, y ~ b2`!
  have hy_sub : F.neighborFinset y ⊆ {a1, a2, b2} := by
    intro z hz
    rw [SimpleGraph.mem_neighborFinset] at hz
    by_cases hzS : z ∈ S
    · rw [hS_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
        Finset.mem_insert, Finset.mem_singleton] at hzS
      rcases hzS with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hz.ne
      · simp
      · exact absurd hz hnot_yb1
      · simp
      · simp
    · exact absurd hz (hy_not_out z hzS)
  have hy_all : F.neighborFinset y = {a1, a2, b2} := by
    apply Finset.eq_of_subset_of_card_le hy_sub
    have h3 : ({a1, a2, b2} : Finset W).card ≤ 3 := by
      have := Finset.card_insert_le a1 ({a2, b2} : Finset W)
      have := Finset.card_le_two (a := a2) (b := b2); omega
    rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg y hyS; omega
  have hya1 : F.Adj y a1 := (SimpleGraph.mem_neighborFinset F y a1).1 (hy_all ▸ by simp)
  have hya2 : F.Adj y a2 := (SimpleGraph.mem_neighborFinset F y a2).1 (hy_all ▸ by simp)
  have hyb2 : F.Adj y b2 := (SimpleGraph.mem_neighborFinset F y b2).1 (hy_all ▸ by simp)
  -- `b1` cannot have a neighbor `w' ∉ S` (else `aug3` on `{a1, b1}` with `y` and `w'`!)
  have hb1_not_out : ∀ z : W, z ∉ S → ¬ F.Adj b1 z := fun z hz hb1z => by
    have hzn : M.mate z = none := hout_none z hz
    have hyz : y ≠ z := fun h => hz (h ▸ hyS)
    have hlt := card_filter_lt_of_imp S M (M.aug3 hm1 hy hzn hyz hya1 hb1z.symm) hyS hy
      ((M.aug3_isSome hm1 hy hzn hyz hya1 hb1z.symm y).2 (Or.inl rfl))
      (fun x _ hx => (M.aug3_isSome hm1 hy hzn hyz hya1 hb1z.symm x).2 (Or.inr (Or.inr hx)))
    exact absurd hlt (not_lt_of_ge (hmax _))
  -- `b1` has `deg >= 3`, non-adj to `y` and `W \ S`, so `b1` is adj to `a2` or `b2`!
  have hb1_nbr2 : F.Adj b1 a2 ∨ F.Adj b1 b2 := by
    by_contra hno
    have hsub : F.neighborFinset b1 ⊆ {a1} := by
      intro z hz; rw [SimpleGraph.mem_neighborFinset] at hz
      by_cases hzS : z ∈ S
      · rw [hS_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
          Finset.mem_insert, Finset.mem_singleton] at hzS
        rcases hzS with rfl | rfl | rfl | rfl | rfl
        · exact absurd hz.symm hnot_yb1
        · simp
        · exact absurd rfl hz.ne
        · exact absurd (Or.inl hz) hno
        · exact absurd (Or.inr hz) hno
      · exact absurd hz (hb1_not_out z hzS)
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton] at hle
    have := hdeg b1 hb1S; omega
  have hwn : M.mate w = none := hout_none w hw_notS
  have hyw : w ≠ y := fun h => hw_notS (h ▸ hyS)
  rcases hb1_nbr2 with hb1a2_adj | hb1b2_adj
  · have hlt := card_filter_lt_of_imp S M
      (M.aug5 hm1 hm2 ha12 ha1b2 hwn hy hyw ha1w.symm hb1a2_adj hyb2.symm) hyS hy
      ((M.aug5_isSome hm1 hm2 ha12 ha1b2 hwn hy hyw ha1w.symm hb1a2_adj hyb2.symm y).2
        (Or.inr (Or.inl rfl)))
      (fun x _ hx => (M.aug5_isSome hm1 hm2 ha12 ha1b2 hwn hy hyw ha1w.symm hb1a2_adj hyb2.symm x).2
        (Or.inr (Or.inr hx)))
    exact absurd hlt (not_lt_of_ge (hmax _))
  · have hm2' := M.symm a2 b2 hm2
    have hlt := card_filter_lt_of_imp S M
      (M.aug5 hm1 hm2' ha1b2 ha12 hwn hy hyw ha1w.symm hb1b2_adj hya2.symm) hyS hy
      ((M.aug5_isSome hm1 hm2' ha1b2 ha12 hwn hy hyw ha1w.symm hb1b2_adj hya2.symm y).2
        (Or.inr (Or.inl rfl)))
      (fun x _ hx => (M.aug5_isSome hm1 hm2' ha1b2 ha12 hwn hy hyw ha1w.symm hb1b2_adj hya2.symm x).2
        (Or.inr (Or.inr hx)))
    exact absurd hlt (not_lt_of_ge (hmax _))

/-- Helper for `cover5_k1r2`: if `y ~ t1` with `{c1,t1},{c2,t2} ∈ M` crossing `S` to `W \ S`,
    then `¬ F.Adj c1 c2`. -/
private lemma cover5_no_c1c2 {W : Type} [DecidableEq W] {F : SimpleGraph W}
    (S : Finset W) (M : Matching F)
    (hmax : ∀ M' : Matching F,
      (S.filter fun v => (M'.mate v).isSome).card ≤ (S.filter fun v => (M.mate v).isSome).card)
    {y c1 c2 t1 t2 : W} (hyS : y ∈ S) (hc1S : c1 ∈ S) (hc2S : c2 ∈ S)
    (ht1 : t1 ∉ S) (ht2 : t2 ∉ S) (hc12 : c1 ≠ c2)
    (hy : M.mate y = none) (hmc1 : M.mate c1 = some t1) (hmc2 : M.mate c2 = some t2)
    (hyt1 : F.Adj y t1) : ¬ F.Adj c1 c2 := fun hc1c2 => by
  have hc1t1 : c1 ≠ t1 := M.ne_of_mate hmc1
  have hc1t2 : c1 ≠ t2 := fun h => ht2 (h ▸ hc1S)
  have hc2t1 : c2 ≠ t1 := fun h => ht1 (h ▸ hc2S)
  have ht1t2 : t1 ≠ t2 := fun h => hc12 (M.mate_inj hmc1 (h ▸ hmc2))
  have hyc1 : y ≠ c1 := fun h => by rw [h, hmc1] at hy; cases hy
  have hyt1_ne : y ≠ t1 := hyt1.ne
  have hyc2 : y ≠ c2 := fun h => by rw [h, hmc2] at hy; cases hy
  have hyt2 : y ≠ t2 := fun h => ht2 (h ▸ hyS)
  let M0 := M.delEdge hmc1
  have hmc2' : M0.mate c2 = some t2 := by
    classical dsimp only [M0, delEdge]; rw [if_neg (by tauto)]; exact hmc2
  let M1 := M0.delEdge hmc2'
  let M2 := M1.addEdge hyt1
    (by classical dsimp only [M1, M0, delEdge]; rw [if_neg (by tauto), if_neg (by tauto)]; exact hy)
    (by classical dsimp only [M1, M0, delEdge]; rw [if_neg (by tauto), if_pos (Or.inr rfl)])
  let M' := M2.addEdge hc1c2
    (by classical dsimp only [M2, M1, M0, addEdge, delEdge]
        rw [if_neg hyc1.symm, if_neg hc1t1, if_neg (by tauto), if_pos (Or.inl rfl)])
    (by classical dsimp only [M2, M1, M0, addEdge, delEdge]
        rw [if_neg hyc2.symm, if_neg hc2t1, if_pos (Or.inl rfl)])
  have hlt := card_filter_lt_of_imp S M M' hyS hy
    (by rw [M2.addEdge_isSome, M1.addEdge_isSome]; right; right; left; rfl)
    (fun x hxS hx => by
      rw [M2.addEdge_isSome, M1.addEdge_isSome, M0.delEdge_isSome hmc2', M.delEdge_isSome hmc1]
      have hxt1 : x ≠ t1 := fun h => ht1 (h ▸ hxS)
      have hxt2 : x ≠ t2 := fun h => ht2 (h ▸ hxS)
      by_cases h1 : x = c1
      · exact Or.inl h1
      · by_cases h2 : x = c2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, hxt2, h1, hxt1, hx⟩))))
  exact absurd hlt (not_lt_of_ge (hmax M'))

/-- Helper for `cover5_k1r2`: if `y ~ t` and `{c, t} ∈ M` crosses `S` to `W \ S`,
    then `¬ F.Adj c t3` for uncovered `t3 ∉ S`. -/
private lemma cover5_no_ct3 {W : Type} [DecidableEq W] {F : SimpleGraph W}
    (S : Finset W) (M : Matching F)
    (hmax : ∀ M' : Matching F,
      (S.filter fun v => (M'.mate v).isSome).card ≤ (S.filter fun v => (M.mate v).isSome).card)
    {y c t t3 : W} (hyS : y ∈ S) (ht : t ∉ S) (ht3 : t3 ∉ S) (htn : t ≠ t3)
    (hy : M.mate y = none) (hmt3 : M.mate t3 = none) (hmct : M.mate c = some t)
    (hyt : F.Adj y t) : ¬ F.Adj c t3 := fun hct3 => by
  have hyc : y ≠ c := fun h => by rw [h, hmct] at hy; cases hy
  have hyt_ne : y ≠ t := hyt.ne
  have hct_ne : c ≠ t := M.ne_of_mate hmct
  have hyt3 : y ≠ t3 := fun h => ht3 (h ▸ hyS)
  have hct3_ne : t3 ≠ c := hct3.ne.symm
  let M1 := (M.delEdge hmct).addEdge hyt
    (by classical dsimp only [delEdge]; rw [if_neg (by tauto)]; exact hy)
    (by classical dsimp only [delEdge]; rw [if_pos (Or.inr rfl)])
  let M' := M1.addEdge hct3
    (by classical dsimp only [M1, addEdge, delEdge]
        rw [if_neg hyc.symm, if_neg hct_ne, if_pos (Or.inl rfl)])
    (by classical dsimp only [M1, addEdge, delEdge]
        rw [if_neg hyt3.symm, if_neg htn.symm, if_neg (by tauto)]; exact hmt3)
  have hlt := card_filter_lt_of_imp S M M' hyS hy
    (by rw [M1.addEdge_isSome, (M.delEdge hmct).addEdge_isSome]; right; right; left; rfl)
    (fun x hxS hx => by
      rw [M1.addEdge_isSome, (M.delEdge hmct).addEdge_isSome, M.delEdge_isSome hmct]
      have hxt : x ≠ t := fun h => ht (h ▸ hxS)
      by_cases hxc : x = c
      · exact Or.inl hxc
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hxc, hxt, hx⟩))))
  exact absurd hlt (not_lt_of_ge (hmax M'))

/-- Helper for `cover5_k1r2`: if `{a0, b0} ∈ M` in `S`, `{c0, t0} ∈ M` crossing `S` to `W \ S`,
    and `y ~ a0`, then `¬ F.Adj c0 b0`. -/
private lemma cover5_no_cross {W : Type} [DecidableEq W] {F : SimpleGraph W}
    (S : Finset W) (M : Matching F)
    (hmax : ∀ M' : Matching F,
      (S.filter fun v => (M'.mate v).isSome).card ≤ (S.filter fun v => (M.mate v).isSome).card)
    {y a0 b0 c0 t0 : W} (hyS : y ∈ S) (ha0S : a0 ∈ S) (hb0S : b0 ∈ S) (ht0 : t0 ∉ S)
    (hy : M.mate y = none) (hma0 : M.mate a0 = some b0) (hmc0 : M.mate c0 = some t0)
    (hya0 : F.Adj y a0) : ¬ F.Adj c0 b0 := fun hc0b0 => by
  have hc0a0 : c0 ≠ a0 := fun h => by
    rw [h, hma0] at hmc0; exact ht0 (Option.some.inj hmc0.symm ▸ hb0S)
  have hc0b0_ne : c0 ≠ b0 := hc0b0.ne
  have ht0a0 : t0 ≠ a0 := fun h => ht0 (h ▸ ha0S)
  have ht0b0 : t0 ≠ b0 := fun h => ht0 (h ▸ hb0S)
  have hyc0 : y ≠ c0 := fun h => by rw [h, hmc0] at hy; cases hy
  have hyt0 : y ≠ t0 := fun h => ht0 (h ▸ hyS)
  let M1 := M.delEdge hmc0
  have hma01 : M1.mate a0 = some b0 := by
    classical dsimp only [M1, delEdge]; rw [if_neg (by tauto)]; exact hma0
  have hy1 : M1.mate y = none := by
    classical dsimp only [M1, delEdge]; rw [if_neg (by tauto)]; exact hy
  have hc01 : M1.mate c0 = none := by
    classical dsimp only [M1, delEdge]; rw [if_pos (Or.inl rfl)]
  let M' := M1.aug3 hma01 hy1 hc01 hyc0 hya0 hc0b0
  have hlt := card_filter_lt_of_imp S M M' hyS hy
    ((M1.aug3_isSome hma01 hy1 hc01 hyc0 hya0 hc0b0 y).2 (Or.inl rfl))
    (fun x hxS hx => by
      rw [M1.aug3_isSome hma01 hy1 hc01 hyc0 hya0 hc0b0, M.delEdge_isSome hmc0]
      have hxt0 : x ≠ t0 := fun h => ht0 (h ▸ hxS)
      by_cases hxc0 : x = c0
      · exact Or.inr (Or.inl hxc0)
      · exact Or.inr (Or.inr ⟨hxc0, hxt0, hx⟩))
  exact absurd hlt (not_lt_of_ge (hmax M'))

/-- Helper for `cover5_k1r2`: the case where `y` misses `b0` (`y ~ a0, ¬ y ~ b0, y ~ t1, y ~ t2`)
    constructs the `K_{3, 4}` obstruction `A = {y, b0, c1, c2}`, `T = {a0, t1, t2}`. -/
private lemma cover5_k1r2_miss {W : Type} [DecidableEq W] {F : SimpleGraph W}
    (S : Finset W) (M : Matching F)
    (hmax : ∀ M' : Matching F,
      (S.filter fun v => (M'.mate v).isSome).card ≤ (S.filter fun v => (M.mate v).isSome).card)
    (hnoK34 : ¬ ∃ A : Finset W, A ⊆ S ∧ A.card = 4 ∧
      (∀ a ∈ A, ∀ b ∈ A, ¬ F.Adj a b) ∧
      (∃ T : Finset W, T.card ≤ 3 ∧ ∀ a ∈ A, ∀ x, F.Adj a x → x ∈ T))
    {y a0 b0 c1 c2 t1 t2 t3 : W}
    (hyS : y ∈ S) (ha0S : a0 ∈ S) (hb0S : b0 ∈ S) (hc1S : c1 ∈ S) (hc2S : c2 ∈ S)
    (ht1 : t1 ∉ S) (ht2 : t2 ∉ S) (ht3 : t3 ∉ S) (ht13 : t1 ≠ t3) (ht23 : t2 ≠ t3)
    (hc12 : c1 ≠ c2)
    (huniv0 : ∀ x : W, x = y ∨ x = a0 ∨ x = b0 ∨ x = c1 ∨ x = c2 ∨ x = t1 ∨ x = t2 ∨ x = t3)
    (hy : M.mate y = none) (hmt3 : M.mate t3 = none)
    (hma0 : M.mate a0 = some b0) (hmc1 : M.mate c1 = some t1) (hmc2 : M.mate c2 = some t2)
    (hnot_yc1 : ¬ F.Adj y c1) (hnot_yc2 : ¬ F.Adj y c2) (hnot_yt3 : ¬ F.Adj y t3)
    (hya0 : F.Adj y a0) (hnyb0 : ¬ F.Adj y b0) (hyt1 : F.Adj y t1) (hyt2 : F.Adj y t2) :
    False := by
  have hnot_b0t3 : ¬ F.Adj b0 t3 := fun hb0t3 => by
    have hyt3 : y ≠ t3 := fun h => ht3 (h ▸ hyS)
    have hlt := card_filter_lt_of_imp S M (M.aug3 hma0 hy hmt3 hyt3 hya0 hb0t3.symm) hyS hy
      ((M.aug3_isSome hma0 hy hmt3 hyt3 hya0 hb0t3.symm y).2 (Or.inl rfl))
      (fun x _ hx => (M.aug3_isSome hma0 hy hmt3 hyt3 hya0 hb0t3.symm x).2 (Or.inr (Or.inr hx)))
    exact absurd hlt (not_lt_of_ge (hmax _))
  have hnot_c1t3 := cover5_no_ct3 S M hmax hyS ht1 ht3 ht13 hy hmt3 hmc1 hyt1
  have hnot_c2t3 := cover5_no_ct3 S M hmax hyS ht2 ht3 ht23 hy hmt3 hmc2 hyt2
  have hnot_c1c2 := cover5_no_c1c2 S M hmax hyS hc1S hc2S ht1 ht2 hc12 hy hmc1 hmc2 hyt1
  have hnot_c1b0 := cover5_no_cross S M hmax hyS ha0S hb0S ht1 hy hma0 hmc1 hya0
  have hnot_c2b0 := cover5_no_cross S M hmax hyS ha0S hb0S ht2 hy hma0 hmc2 hya0
  have hyb0_ne : y ≠ b0 := fun h => by have := M.symm a0 b0 hma0; rw [← h, hy] at this; cases this
  have hyc1_ne : y ≠ c1 := fun h => by rw [h, hmc1] at hy; cases hy
  have hyc2_ne : y ≠ c2 := fun h => by rw [h, hmc2] at hy; cases hy
  have hb0c1_ne : b0 ≠ c1 := fun h => by
    have := M.symm a0 b0 hma0; rw [h, hmc1] at this; exact ht1 (Option.some.inj this.symm ▸ ha0S)
  have hb0c2_ne : b0 ≠ c2 := fun h => by
    have := M.symm a0 b0 hma0; rw [h, hmc2] at this; exact ht2 (Option.some.inj this.symm ▸ ha0S)
  refine hnoK34 ⟨{y, b0, c1, c2}, ?_, ?_, ?_, {a0, t1, t2}, ?_, ?_⟩
  · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hc12]
    · simp [hb0c1_ne, hb0c2_ne]
    · simp [hyb0_ne, hyc1_ne, hyc2_ne]
  · intro u hu v hv hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    all_goals first
      | exact hadj.ne rfl
      | exact hnyb0 hadj | exact hnyb0 hadj.symm
      | exact hnot_yc1 hadj | exact hnot_yc1 hadj.symm
      | exact hnot_yc2 hadj | exact hnot_yc2 hadj.symm
      | exact hnot_c1b0 hadj | exact hnot_c1b0 hadj.symm
      | exact hnot_c2b0 hadj | exact hnot_c2b0 hadj.symm
      | exact hnot_c1c2 hadj | exact hnot_c1c2 hadj.symm
  · have := Finset.card_insert_le a0 ({t1, t2} : Finset W)
    have := Finset.card_le_two (a := t1) (b := t2); omega
  · intro u hu x hux
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases huniv0 x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hu with rfl | rfl | rfl | rfl
      · exact absurd rfl hux.ne
      · exact absurd hux.symm hnyb0
      · exact absurd hux.symm hnot_yc1
      · exact absurd hux.symm hnot_yc2
    · simp
    · rcases hu with rfl | rfl | rfl | rfl
      · exact absurd hux hnyb0
      · exact absurd rfl hux.ne
      · exact absurd hux hnot_c1b0
      · exact absurd hux hnot_c2b0
    · rcases hu with rfl | rfl | rfl | rfl
      · exact absurd hux hnot_yc1
      · exact absurd hux.symm hnot_c1b0
      · exact absurd rfl hux.ne
      · exact absurd hux.symm hnot_c1c2
    · rcases hu with rfl | rfl | rfl | rfl
      · exact absurd hux hnot_yc2
      · exact absurd hux.symm hnot_c2b0
      · exact absurd hux hnot_c1c2
      · exact absurd rfl hux.ne
    · simp
    · simp
    · rcases hu with rfl | rfl | rfl | rfl
      · exact absurd hux hnot_yt3
      · exact absurd hux hnot_b0t3
      · exact absurd hux hnot_c1t3
      · exact absurd hux hnot_c2t3

/-- Helper for `cover_five_of_deg_three` Subcase B2 (`k = 1, r = 2`):
    `M = {{a, b}, {c1, t1}, {c2, t2}}` with `S = {y, a, b, c1, c2}`, `W \ S = {t1, t2, t3}`. -/
private lemma cover5_k1r2 {W : Type} [Fintype W] [DecidableEq W] {F : SimpleGraph W}
    [DecidableRel F.Adj]
    (S : Finset W) (M : Matching F)
    (hmax : ∀ M' : Matching F,
      (S.filter fun v => (M'.mate v).isSome).card ≤ (S.filter fun v => (M.mate v).isSome).card)
    (hdeg : ∀ v ∈ S, 3 ≤ F.degree v)
    (hnoK34 : ¬ ∃ A : Finset W, A ⊆ S ∧ A.card = 4 ∧
      (∀ a ∈ A, ∀ b ∈ A, ¬ F.Adj a b) ∧
      (∃ T : Finset W, T.card ≤ 3 ∧ ∀ a ∈ A, ∀ x, F.Adj a x → x ∈ T))
    {y a b c1 c2 t1 t2 t3 : W}
    (hyS : y ∈ S) (haS : a ∈ S) (hbS : b ∈ S) (hc1S : c1 ∈ S) (hc2S : c2 ∈ S)
    (ht1 : t1 ∉ S) (ht2 : t2 ∉ S) (ht3 : t3 ∉ S)
    (ht13 : t1 ≠ t3) (ht23 : t2 ≠ t3)
    (hc12 : c1 ≠ c2)
    (huniv : ∀ x : W, x = y ∨ x = a ∨ x = b ∨ x = c1 ∨ x = c2 ∨ x = t1 ∨ x = t2 ∨ x = t3)
    (hy : M.mate y = none) (hmt3 : M.mate t3 = none)
    (hmab : M.mate a = some b) (hmc1 : M.mate c1 = some t1) (hmc2 : M.mate c2 = some t2) :
    False := by
  have hnot_yc1 : ¬ F.Adj y c1 := fun h => by
    obtain ⟨w, hw, hmw⟩ := M.nbr_mate_in_S_of_max_cover S hmax hyS hy c1 h
    rw [hmc1] at hmw; exact ht1 (Option.some.inj hmw ▸ (Finset.mem_erase.1 hw).2)
  have hnot_yc2 : ¬ F.Adj y c2 := fun h => by
    obtain ⟨w, hw, hmw⟩ := M.nbr_mate_in_S_of_max_cover S hmax hyS hy c2 h
    rw [hmc2] at hmw; exact ht2 (Option.some.inj hmw ▸ (Finset.mem_erase.1 hw).2)
  have hnot_yt3 : ¬ F.Adj y t3 := fun h => by
    obtain ⟨w, _, hmw⟩ := M.nbr_mate_in_S_of_max_cover S hmax hyS hy t3 h
    rw [hmt3] at hmw; cases hmw
  have hy_sub : F.neighborFinset y ⊆ {a, b, t1, t2} := by
    intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
    rcases huniv x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hx.ne
    · simp
    · simp
    · exact absurd hx hnot_yc1
    · exact absurd hx hnot_yc2
    · simp
    · simp
    · exact absurd hx hnot_yt3
  by_cases hya : F.Adj y a
  · by_cases hyb : F.Adj y b
    · have hy_t : F.Adj y t1 ∨ F.Adj y t2 := by
        by_contra hno
        have hsub2 : F.neighborFinset y ⊆ {a, b} := by
          intro x hx; have hx4 := hy_sub hx; rw [SimpleGraph.mem_neighborFinset] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
          rcases hx4 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd (Or.inl hx) hno
          · exact absurd (Or.inr hx) hno
        have hle := le_trans (Finset.card_le_card hsub2) Finset.card_le_two
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
        have := hdeg y hyS; omega
      rcases hy_t with hyt1 | hyt2
      · have hnc1_t3 := cover5_no_ct3 S M hmax hyS ht1 ht3 ht13 hy hmt3 hmc1 hyt1
        have hnc1_a := cover5_no_cross S M hmax hyS hbS haS ht1 hy (M.symm a b hmab) hmc1 hyb
        have hnc1_b := cover5_no_cross S M hmax hyS haS hbS ht1 hy hmab hmc1 hya
        have hnc1_c2 := cover5_no_c1c2 S M hmax hyS hc1S hc2S ht1 ht2 hc12 hy hmc1 hmc2 hyt1
        have hsub : F.neighborFinset c1 ⊆ {t1, t2} := by
          intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
          rcases huniv x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hx.symm hnot_yc1
          · exact absurd hx hnc1_a
          · exact absurd hx hnc1_b
          · exact absurd rfl hx.ne
          · exact absurd hx hnc1_c2
          · simp
          · simp
          · exact absurd hx hnc1_t3
        have hle := le_trans (Finset.card_le_card hsub) Finset.card_le_two
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
        have := hdeg c1 hc1S; omega
      · have hnc2_t3 := cover5_no_ct3 S M hmax hyS ht2 ht3 ht23 hy hmt3 hmc2 hyt2
        have hnc2_a := cover5_no_cross S M hmax hyS hbS haS ht2 hy (M.symm a b hmab) hmc2 hyb
        have hnc2_b := cover5_no_cross S M hmax hyS haS hbS ht2 hy hmab hmc2 hya
        have hnc2_c1 := cover5_no_c1c2 S M hmax hyS hc2S hc1S ht2 ht1 hc12.symm hy hmc2 hmc1 hyt2
        have hsub : F.neighborFinset c2 ⊆ {t1, t2} := by
          intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
          rcases huniv x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hx.symm hnot_yc2
          · exact absurd hx hnc2_a
          · exact absurd hx hnc2_b
          · exact absurd hx hnc2_c1
          · exact absurd rfl hx.ne
          · simp
          · simp
          · exact absurd hx hnc2_t3
        have hle := le_trans (Finset.card_le_card hsub) Finset.card_le_two
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
        have := hdeg c2 hc2S; omega
    · have hy_sub3 : F.neighborFinset y ⊆ {a, t1, t2} := by
        intro x hx; have hx4 := hy_sub hx; rw [SimpleGraph.mem_neighborFinset] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
        rcases hx4 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hx hyb
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hy_eq3 : F.neighborFinset y = {a, t1, t2} := by
        apply Finset.eq_of_subset_of_card_le hy_sub3
        have := Finset.card_insert_le a ({t1, t2} : Finset W)
        have := Finset.card_le_two (a := t1) (b := t2)
        rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg y hyS; omega
      exact cover5_k1r2_miss S M hmax hnoK34 hyS haS hbS hc1S hc2S ht1 ht2 ht3 ht13 ht23 hc12
        huniv hy hmt3 hmab hmc1 hmc2 hnot_yc1 hnot_yc2 hnot_yt3 hya hyb
        ((SimpleGraph.mem_neighborFinset F y t1).1 (hy_eq3 ▸ by simp))
        ((SimpleGraph.mem_neighborFinset F y t2).1 (hy_eq3 ▸ by simp))
  · have hy_sub3 : F.neighborFinset y ⊆ {b, t1, t2} := by
      intro x hx; have hx4 := hy_sub hx; rw [SimpleGraph.mem_neighborFinset] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
      rcases hx4 with rfl | rfl | rfl | rfl
      · exact absurd hx hya
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hy_eq3 : F.neighborFinset y = {b, t1, t2} := by
      apply Finset.eq_of_subset_of_card_le hy_sub3
      have := Finset.card_insert_le b ({t1, t2} : Finset W)
      have := Finset.card_le_two (a := t1) (b := t2)
      rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg y hyS; omega
    exact cover5_k1r2_miss S M hmax hnoK34 hyS hbS haS hc1S hc2S ht1 ht2 ht3 ht13 ht23 hc12
      (fun x => by
        rcases huniv x with h | h | h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
      hy hmt3 (M.symm a b hmab) hmc1 hmc2 hnot_yc1 hnot_yc2 hnot_yt3
      ((SimpleGraph.mem_neighborFinset F y b).1 (hy_eq3 ▸ by simp)) hya
      ((SimpleGraph.mem_neighborFinset F y t1).1 (hy_eq3 ▸ by simp))
      ((SimpleGraph.mem_neighborFinset F y t2).1 (hy_eq3 ▸ by simp))

/-- Helper for `cover_five_of_deg_three` Subcase A: `>= 2` uncovered vertices in `S`. -/
private lemma cover5_unc2 {W : Type} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj]
    (hcard : Fintype.card W = 8) (S : Finset W) (hS : S.card = 5)
    (hdeg : ∀ v ∈ S, 3 ≤ F.degree v)
    (hnoK34 : ¬ ∃ A : Finset W, A ⊆ S ∧ A.card = 4 ∧
      (∀ a ∈ A, ∀ b ∈ A, ¬ F.Adj a b) ∧
      (∃ T : Finset W, T.card ≤ 3 ∧ ∀ a ∈ A, ∀ x, F.Adj a x → x ∈ T))
    (M : Matching F)
    (hmax : ∀ M' : Matching F,
      (S.filter fun v => (M'.mate v).isSome).card ≤ (S.filter fun v => (M.mate v).isSome).card)
    (hunc2 : 2 ≤ (S.filter fun v => M.mate v = none).card) : False := by
  classical
  let covS := S.filter fun v => (M.mate v).isSome
  let uncS := S.filter fun v => M.mate v = none
  have hcov_unc : covS.card + uncS.card = 5 := by
    have h1 := card_filter_add_not S (fun v => (M.mate v).isSome)
    have heq : S.filter (fun v => ¬ (M.mate v).isSome) = uncS := by ext v; simp [uncS]
    rw [heq, hS] at h1; exact h1
  let mateFn : W → W := fun z => (M.mate z).getD z
  have hunc2' : 2 ≤ uncS.card := by convert hunc2
  have hout3 : (Finset.univ \ S).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcard, hS]
  obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Finset.one_lt_card.1 (by omega : 1 < uncS.card)
  simp only [uncS, Finset.mem_filter] at hy1 hy2
  have hsub_mates : ∀ u ∈ S, M.mate u = none → (F.neighborFinset u).image mateFn ⊆ covS := by
    intro u huS hu w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    rw [SimpleGraph.mem_neighborFinset] at hz
    obtain ⟨w', hw', hmz⟩ := M.nbr_mate_in_S_of_max_cover S hmax huS hu z hz
    simpa [mateFn, hmz, covS] using
      And.intro (Finset.mem_erase.1 hw').2 (show (M.mate w').isSome by rw [M.symm z w' hmz]; simp)
  have hinj_mates : ∀ u ∈ S, M.mate u = none → Set.InjOn mateFn (F.neighborFinset u : Set W) := by
    intro u huS hu z1 hz1 z2 hz2 heq
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hz1 hz2
    obtain ⟨w1, _, hm1⟩ := M.nbr_mate_in_S_of_max_cover S hmax huS hu z1 hz1
    obtain ⟨w2, _, hm2⟩ := M.nbr_mate_in_S_of_max_cover S hmax huS hu z2 hz2
    simp only [mateFn, hm1, hm2, Option.getD_some] at heq; subst heq; exact M.mate_inj hm1 hm2
  have hcov3 : covS.card = 3 := by
    have hle := Finset.card_le_card (hsub_mates y1 hy1.1 hy1.2)
    rw [Finset.card_image_of_injOn (hinj_mates y1 hy1.1 hy1.2),
      SimpleGraph.card_neighborFinset_eq_degree] at hle
    have := hdeg y1 hy1.1; omega
  have himg1 : (F.neighborFinset y1).image mateFn = covS :=
    Finset.eq_of_subset_of_card_le (hsub_mates y1 hy1.1 hy1.2) (by
      rw [Finset.card_image_of_injOn (hinj_mates y1 hy1.1 hy1.2),
        SimpleGraph.card_neighborFinset_eq_degree, hcov3]; exact hdeg y1 hy1.1)
  have himg2 : (F.neighborFinset y2).image mateFn = covS :=
    Finset.eq_of_subset_of_card_le (hsub_mates y2 hy2.1 hy2.2) (by
      rw [Finset.card_image_of_injOn (hinj_mates y2 hy2.1 hy2.2),
        SimpleGraph.card_neighborFinset_eq_degree, hcov3]; exact hdeg y2 hy2.1)
  have hall_out : ∀ a ∈ covS, ∀ b, M.mate a = some b → b ∉ S := by
    intro a ha b hmab hbS
    have hb : b ∈ covS := Finset.mem_filter.2 ⟨hbS, by rw [M.symm a b hmab]; simp⟩
    have hy1a : F.Adj y1 a := by
      obtain ⟨z, hz, hzb⟩ := Finset.mem_image.1 (himg1 ▸ hb)
      rw [SimpleGraph.mem_neighborFinset] at hz
      obtain ⟨w, _, hmz⟩ := M.nbr_mate_in_S_of_max_cover S hmax hy1.1 hy1.2 z hz
      simp only [mateFn, hmz, Option.getD_some] at hzb
      have hza : z = a := M.mate_inj hmz (hzb ▸ hmab)
      rwa [← hza]
    have hy2b : F.Adj y2 b := by
      obtain ⟨z, hz, hza⟩ := Finset.mem_image.1 (himg2 ▸ ha)
      rw [SimpleGraph.mem_neighborFinset] at hz
      obtain ⟨w, _, hmz⟩ := M.nbr_mate_in_S_of_max_cover S hmax hy2.1 hy2.2 z hz
      simp only [mateFn, hmz, Option.getD_some] at hza
      have hzb : z = b := M.mate_inj hmz (hza ▸ M.symm a b hmab)
      rwa [← hzb]
    have hlt := card_filter_lt_of_imp S M (M.aug3 hmab hy1.2 hy2.2 hy12 hy1a hy2b) hy1.1 hy1.2
      ((M.aug3_isSome hmab hy1.2 hy2.2 hy12 hy1a hy2b y1).2 (Or.inl rfl))
      (fun x _ hx => (M.aug3_isSome hmab hy1.2 hy2.2 hy12 hy1a hy2b x).2 (Or.inr (Or.inr hx)))
    exact absurd hlt (not_lt_of_ge (hmax _))
  have hS_indep : ∀ u ∈ S, ∀ v ∈ S, ¬ F.Adj u v := by
    intro u huS v hvS huv
    by_cases hmu : M.mate u = none
    · obtain ⟨w, hw, hmw⟩ := M.nbr_mate_in_S_of_max_cover S hmax huS hmu v huv
      have hv_cov : v ∈ covS := Finset.mem_filter.2 ⟨hvS, by rw [hmw]; simp⟩
      exact hall_out v hv_cov w hmw (Finset.mem_erase.1 hw).2
    · by_cases hmv : M.mate v = none
      · obtain ⟨w, hw, hmw⟩ := M.nbr_mate_in_S_of_max_cover S hmax hvS hmv u huv.symm
        have hu_cov : u ∈ covS := Finset.mem_filter.2 ⟨huS, by rw [hmw]; simp⟩
        exact hall_out u hu_cov w hmw (Finset.mem_erase.1 hw).2
      · have hu_cov : u ∈ covS := Finset.mem_filter.2 ⟨huS, Option.ne_none_iff_isSome.1 hmu⟩
        have hv_cov : v ∈ covS := Finset.mem_filter.2 ⟨hvS, Option.ne_none_iff_isSome.1 hmv⟩
        cases htu : M.mate u with
        | none => exact hmu htu
        | some tu =>
          cases htv : M.mate v with
          | none => exact hmv htv
          | some tv =>
            have htu_notS := hall_out u hu_cov tu htu
            have hy1tu : F.Adj y1 tu := by
              obtain ⟨z, hz, hzu⟩ := Finset.mem_image.1 (himg1 ▸ hu_cov)
              rw [SimpleGraph.mem_neighborFinset] at hz
              obtain ⟨w, _, hmz⟩ := M.nbr_mate_in_S_of_max_cover S hmax hy1.1 hy1.2 z hz
              simp only [mateFn, hmz, Option.getD_some] at hzu
              have hztu : z = tu := M.mate_inj hmz (hzu ▸ M.symm u tu htu)
              rwa [← hztu]
            have hy2tv : F.Adj y2 tv := by
              obtain ⟨z, hz, hzv⟩ := Finset.mem_image.1 (himg2 ▸ hv_cov)
              rw [SimpleGraph.mem_neighborFinset] at hz
              obtain ⟨w, _, hmz⟩ := M.nbr_mate_in_S_of_max_cover S hmax hy2.1 hy2.2 z hz
              simp only [mateFn, hmz, Option.getD_some] at hzv
              have hztv : z = tv := M.mate_inj hmz (hzv ▸ M.symm v tv htv)
              rwa [← hztv]
            have hutv : tu ≠ tv := fun h => huv.ne (M.mate_inj htu (h ▸ htv))
            have hu_tv : tu ≠ v := fun h => htu_notS (h ▸ hvS)
            have hm1' := M.symm u tu htu
            have hlt := card_filter_lt_of_imp S M
              (M.aug5 hm1' htv hu_tv hutv hy1.2 hy2.2 hy12 hy1tu huv hy2tv.symm) hy1.1 hy1.2
              ((M.aug5_isSome hm1' htv hu_tv hutv hy1.2 hy2.2 hy12 hy1tu huv hy2tv.symm y1).2
                (Or.inl rfl))
              (fun x _ hx => (M.aug5_isSome hm1' htv hu_tv hutv hy1.2 hy2.2 hy12 hy1tu huv hy2tv.symm x).2
                (Or.inr (Or.inr hx)))
            exact absurd hlt (not_lt_of_ge (hmax _))
  refine hnoK34 ⟨S.erase y1, Finset.erase_subset _ _, ?_, ?_, Finset.univ \ S, by omega, ?_⟩
  · rw [Finset.card_erase_of_mem hy1.1, hS]
  · intro a ha b hb; exact hS_indep a (Finset.mem_erase.1 ha).2 b (Finset.mem_erase.1 hb).2
  · intro a ha x hax
    exact Finset.mem_sdiff.2 ⟨Finset.mem_univ x, fun hxS =>
      hS_indep a (Finset.mem_erase.1 ha).2 x hxS hax⟩

/-- Matching Lemma 6: In an 8-vertex graph `F`, a 5-element subset `S` with `deg >= 3` on `S`,
    at least one edge between `S` and `W \ S`, and no `K_{3, 4}` obstruction inside `S` is
    covered by some matching of `F`. -/
private lemma cover_five_of_deg_three {W : Type} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj]
    (hcard : Fintype.card W = 8) (S : Finset W) (hS : S.card = 5)
    (hdeg : ∀ v ∈ S, 3 ≤ F.degree v)
    (hcross_edge : ∃ u ∈ S, ∃ w ∉ S, F.Adj u w)
    (hnoK34 : ¬ ∃ A : Finset W, A ⊆ S ∧ A.card = 4 ∧
      (∀ a ∈ A, ∀ b ∈ A, ¬ F.Adj a b) ∧
      (∃ T : Finset W, T.card ≤ 3 ∧ ∀ a ∈ A, ∀ x, F.Adj a x → x ∈ T)) :
    ∃ M : Matching F, ∀ v ∈ S, (M.mate v).isSome := by
  classical
  obtain ⟨M, htouch, hmax⟩ := exists_max_cover_set F S
  refine ⟨M, fun y hyS => ?_⟩
  by_contra hns
  have hy : M.mate y = none := Option.not_isSome_iff_eq_none.1 hns
  let covS := S.filter fun v => (M.mate v).isSome
  let uncS := S.filter fun v => M.mate v = none
  have hcov_unc : covS.card + uncS.card = 5 := by
    have h1 := card_filter_add_not S (fun v => (M.mate v).isSome)
    have heq : S.filter (fun v => ¬ (M.mate v).isSome) = uncS := by ext v; simp [uncS]
    rw [heq, hS] at h1; exact h1
  have hy_unc : y ∈ uncS := Finset.mem_filter.2 ⟨hyS, hy⟩
  have hunc_pos : 1 ≤ uncS.card := Finset.card_pos.2 ⟨y, hy_unc⟩
  let mateFn : W → W := fun z => (M.mate z).getD z
  have hout3 : (Finset.univ \ S).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcard, hS]
  by_cases hunc2 : 2 ≤ uncS.card
  · exact cover5_unc2 hcard S hS hdeg hnoK34 M hmax hunc2
  · have hcov4 : covS.card = 4 := by omega
    have hunc1 : uncS.card = 1 := by omega
    let crossS := covS.filter fun x => ∀ w, M.mate x = some w → w ∉ S
    let inS := covS.filter fun x => ∃ w ∈ S, M.mate x = some w
    have hsplit : inS.card + crossS.card = 4 := by
      have h1 := card_filter_add_not covS (fun x => ∃ w ∈ S, M.mate x = some w)
      have heq : covS.filter (fun x => ¬ ∃ w ∈ S, M.mate x = some w) = crossS := by
        ext x; simp only [crossS, Finset.mem_filter]; constructor
        · rintro ⟨hx, hno⟩; exact ⟨hx, fun w hm hwS => hno ⟨w, hwS, hm⟩⟩
        · rintro ⟨hx, hno⟩; exact ⟨hx, fun ⟨w, hwS, hm⟩ => hno w hm hwS⟩
      rw [heq, hcov4] at h1; exact h1
    have hin_even : Even inS.card := by
      let Min : Matching F :=
        { mate := fun x => if x ∈ inS then M.mate x else none
          symm := fun x w h => by
            by_cases hx : x ∈ inS
            · rw [if_pos hx] at h
              have hxS : x ∈ S := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
              have hwS : w ∈ S := by
                obtain ⟨w', hw'S, hmw'⟩ := (Finset.mem_filter.1 hx).2
                rwa [Option.some.inj (h.symm.trans hmw')]
              have hwin : w ∈ inS := Finset.mem_filter.2
                ⟨Finset.mem_filter.2 ⟨hwS, by rw [M.symm x w h]; simp⟩, x, hxS, M.symm x w h⟩
              rw [if_pos hwin]; exact M.symm x w h
            · rw [if_neg hx] at h; cases h
          adj := fun x w h => by
            by_cases hx : x ∈ inS
            · rw [if_pos hx] at h; exact M.adj x w h
            · rw [if_neg hx] at h; cases h }
      have heq_cov : Min.coveredFinset = inS := by
        ext x; simp only [coveredFinset, Min, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hx : x ∈ inS
        · simp [hx, (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2]
        · simp [hx]
      rw [← heq_cov]; exact Min.covered_card_even
    have hcross_le3 : crossS.card ≤ 3 := by
      have hsub : crossS.image mateFn ⊆ Finset.univ \ S := by
        intro w hw; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
        have hmx := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2
        cases hm : M.mate x with
        | none => rw [hm] at hmx; simp at hmx
        | some z =>
          rw [show mateFn x = z by simp [mateFn, hm]]
          exact Finset.mem_sdiff.2 ⟨Finset.mem_univ z, (Finset.mem_filter.1 hx).2 z hm⟩
      have hinj : Set.InjOn mateFn (crossS : Set W) := by
        intro x1 hx1 x2 hx2 heq
        have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hx1).1).2
        have h2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hx2).1).2
        cases hm1 : M.mate x1 with
        | none => rw [hm1] at h1; simp at h1
        | some z1 =>
          cases hm2 : M.mate x2 with
          | none => rw [hm2] at h2; simp at h2
          | some z2 =>
            simp only [mateFn, hm1, hm2, Option.getD_some] at heq; subst heq; exact M.mate_inj hm1 hm2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, hout3] at hle; exact hle
    rcases hin_even with ⟨r, hr⟩
    have hcases : (inS.card = 4 ∧ crossS.card = 0) ∨ (inS.card = 2 ∧ crossS.card = 2) := by omega
    have hunc_eq : ∀ x ∈ S, M.mate x = none → x = y := fun x hxS hxn => by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hunc1
      have h1 : x = z := Finset.mem_singleton.1 (hz ▸ Finset.mem_filter.2 ⟨hxS, hxn⟩)
      have h2 : y = z := Finset.mem_singleton.1 (hz ▸ hy_unc)
      exact h1.trans h2.symm
    rcases hcases with ⟨hin4, hcr0⟩ | ⟨hin2, hcr2⟩
    · have hout_none : ∀ z : W, z ∉ S → M.mate z = none := by
        intro z hz
        cases hm : M.mate z with
        | none => rfl
        | some x =>
          have hxS : x ∈ S := (htouch z x hm).resolve_left hz
          have hx_cr : x ∈ crossS := by
            refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hxS, by rw [M.symm z x hm]; simp⟩,
              fun w hmw => ?_⟩
            have hwz : w = z := Option.some.inj (hmw.symm.trans (M.symm z x hm))
            rwa [hwz]
          have hpos : 0 < crossS.card := Finset.card_pos.2 ⟨x, hx_cr⟩
          omega
      have hin_closed : ∀ x ∈ inS, ∃ w ∈ inS, M.mate x = some w := by
        intro x hx
        have hxS : x ∈ S := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
        obtain ⟨w, hwS, hmw⟩ := (Finset.mem_filter.1 hx).2
        exact ⟨w, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hwS, by rw [M.symm x w hmw]; simp⟩,
          x, hxS, M.symm x w hmw⟩, hmw⟩
      obtain ⟨a1, b1, a2, b2, ha1, hb1, ha2, hb2, hm1, hm2,
        ha12, ha1b2, hb1a2, hb1b2, hin_eq⟩ := extract_two_edges M inS hin4 hin_closed
      have ha1S : a1 ∈ S := (Finset.mem_filter.1 (Finset.mem_filter.1 ha1).1).1
      have hb1S : b1 ∈ S := (Finset.mem_filter.1 (Finset.mem_filter.1 hb1).1).1
      have ha2S : a2 ∈ S := (Finset.mem_filter.1 (Finset.mem_filter.1 ha2).1).1
      have hb2S : b2 ∈ S := (Finset.mem_filter.1 (Finset.mem_filter.1 hb2).1).1
      have hS_eq : S = {y, a1, b1, a2, b2} := by
        ext x
        constructor
        · intro hxS
          by_cases hmx : (M.mate x).isSome
          · have hxin : x ∈ inS := by
              have hxcov : x ∈ covS := Finset.mem_filter.2 ⟨hxS, hmx⟩
              by_contra hnot
              have hxcr : x ∈ crossS := Finset.mem_filter.2 ⟨hxcov, fun w hmw hwS =>
                hnot (Finset.mem_filter.2 ⟨hxcov, w, hwS, hmw⟩)⟩
              have := Finset.card_pos.2 ⟨x, hxcr⟩; omega
            rw [hin_eq] at hxin
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxin ⊢; exact Or.inr hxin
          · exact Finset.mem_insert.2 (Or.inl (hunc_eq x hxS (Option.not_isSome_iff_eq_none.1 hmx)))
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hperm1 : S = {y, b1, a1, a2, b2} := by
        rw [hS_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
      have hperm2 : S = {y, a2, b2, a1, b1} := by
        rw [hS_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
      have hperm3 : S = {y, b2, a2, a1, b1} := by
        rw [hS_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
      obtain ⟨u, huS, w, hw_notS, huw⟩ := hcross_edge
      rw [hS_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
        Finset.mem_insert, Finset.mem_singleton] at huS
      rcases huS with h | h | h | h | h
      · rw [h] at huw
        have hwn := hout_none w hw_notS
        have hlt := card_filter_lt_of_imp S M (M.addEdge huw hy hwn) hyS hy
          ((M.addEdge_isSome huw hy hwn y).2 (Or.inl rfl))
          (fun x _ hx => (M.addEdge_isSome huw hy hwn x).2 (Or.inr (Or.inr hx)))
        exact absurd hlt (not_lt_of_ge (hmax _))
      · rw [h] at huw
        exact cover5_k2r0 S M hmax hdeg hyS ha1S hb1S ha2S hb2S hw_notS hS_eq
          hy hm1 hm2 ha12 ha1b2 hb1a2 hb1b2 hout_none huw
      · rw [h] at huw
        exact cover5_k2r0 S M hmax hdeg hyS hb1S ha1S ha2S hb2S hw_notS hperm1
          hy (M.symm a1 b1 hm1) hm2 hb1a2 hb1b2 ha12 ha1b2 hout_none huw
      · rw [h] at huw
        exact cover5_k2r0 S M hmax hdeg hyS ha2S hb2S ha1S hb1S hw_notS hperm2
          hy hm2 hm1 ha12.symm hb1a2.symm ha1b2.symm hb1b2.symm hout_none huw
      · rw [h] at huw
        exact cover5_k2r0 S M hmax hdeg hyS hb2S ha2S ha1S hb1S hw_notS hperm3
          hy (M.symm a2 b2 hm2) hm1 ha1b2.symm hb1b2.symm ha12.symm hb1a2.symm hout_none huw
    · obtain ⟨a, ha_in⟩ := Finset.card_pos.1 (by omega : 0 < inS.card)
      have haS : a ∈ S := (Finset.mem_filter.1 (Finset.mem_filter.1 ha_in).1).1
      obtain ⟨b, hbS, hmab⟩ := (Finset.mem_filter.1 ha_in).2
      have hab : a ≠ b := M.ne_of_mate hmab
      have hb_in : b ∈ inS := Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨hbS, by rw [M.symm a b hmab]; simp⟩, a, haS, M.symm a b hmab⟩
      have hin_eq : inS = {a, b} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [Finset.card_pair hab, hin2]
      obtain ⟨c1, hc1, c2, hc2, hc12⟩ := Finset.one_lt_card.1 (by omega : 1 < crossS.card)
      have hcr_eq : crossS = {c1, c2} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [Finset.card_pair hc12, hcr2]
      have hc1S : c1 ∈ S := (Finset.mem_filter.1 (Finset.mem_filter.1 hc1).1).1
      have hc2S : c2 ∈ S := (Finset.mem_filter.1 (Finset.mem_filter.1 hc2).1).1
      have hm1s := (Finset.mem_filter.1 (Finset.mem_filter.1 hc1).1).2
      have hm2s := (Finset.mem_filter.1 (Finset.mem_filter.1 hc2).1).2
      cases hmc1 : M.mate c1 with
      | none => rw [hmc1] at hm1s; simp at hm1s
      | some t1 =>
        cases hmc2 : M.mate c2 with
        | none => rw [hmc2] at hm2s; simp at hm2s
        | some t2 =>
          have ht1 : t1 ∉ S := (Finset.mem_filter.1 hc1).2 t1 hmc1
          have ht2 : t2 ∉ S := (Finset.mem_filter.1 hc2).2 t2 hmc2
          have ht12 : t1 ≠ t2 := fun h => hc12 (M.mate_inj hmc1 (h ▸ hmc2))
          have ht1_out : t1 ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ t1, ht1⟩
          have ht2_out : t2 ∈ (Finset.univ \ S).erase t1 :=
            Finset.mem_erase.2 ⟨ht12.symm, Finset.mem_sdiff.2 ⟨Finset.mem_univ t2, ht2⟩⟩
          have ht3_card : (((Finset.univ \ S).erase t1).erase t2).card = 1 := by
            rw [Finset.card_erase_of_mem ht2_out, Finset.card_erase_of_mem ht1_out, hout3]
          obtain ⟨t3, ht3_eq⟩ := Finset.card_eq_one.1 ht3_card
          have ht3_mem : t3 ∈ ((Finset.univ \ S).erase t1).erase t2 := by rw [ht3_eq]; simp
          have ht23 : t2 ≠ t3 := (Finset.mem_erase.1 ht3_mem).1.symm
          have ht13 : t1 ≠ t3 := (Finset.mem_erase.1 (Finset.mem_erase.1 ht3_mem).2).1.symm
          have ht3 : t3 ∉ S :=
            (Finset.mem_sdiff.1 (Finset.mem_erase.1 (Finset.mem_erase.1 ht3_mem).2).2).2
          have hmt3 : M.mate t3 = none := by
            cases hm : M.mate t3 with
            | none => rfl
            | some x =>
              have hxS : x ∈ S := (htouch t3 x hm).resolve_left ht3
              have hx_cr : x ∈ crossS := by
                refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hxS, by rw [M.symm t3 x hm]; simp⟩,
                  fun w hmw => ?_⟩
                have hw : w = t3 := Option.some.inj (hmw.symm.trans (M.symm t3 x hm))
                rwa [hw]
              rw [hcr_eq, Finset.mem_insert, Finset.mem_singleton] at hx_cr
              rcases hx_cr with rfl | rfl
              · have := M.symm t3 x hm; rw [hmc1] at this
                exact False.elim (ht13 (Option.some.inj this))
              · have := M.symm t3 x hm; rw [hmc2] at this
                exact False.elim (ht23 (Option.some.inj this))
          have huniv : ∀ x : W, x = y ∨ x = a ∨ x = b ∨ x = c1 ∨ x = c2 ∨
              x = t1 ∨ x = t2 ∨ x = t3 := by
            intro x
            by_cases hxS : x ∈ S
            · by_cases hmx : (M.mate x).isSome
              · have hxcov : x ∈ covS := Finset.mem_filter.2 ⟨hxS, hmx⟩
                by_cases hxin : x ∈ inS
                · rw [hin_eq, Finset.mem_insert, Finset.mem_singleton] at hxin
                  rcases hxin with rfl | rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr (Or.inl rfl))
                · have hxcr : x ∈ crossS := Finset.mem_filter.2 ⟨hxcov, fun w hmw hwS =>
                    hxin (Finset.mem_filter.2 ⟨hxcov, w, hwS, hmw⟩)⟩
                  rw [hcr_eq, Finset.mem_insert, Finset.mem_singleton] at hxcr
                  rcases hxcr with rfl | rfl
                  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · exact Or.inl (hunc_eq x hxS (Option.not_isSome_iff_eq_none.1 hmx))
            · by_cases h1 : x = t1
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
              · by_cases h2 : x = t2
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))))
                · have hx3 : x ∈ ((Finset.univ \ S).erase t1).erase t2 :=
                    Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1,
                      Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxS⟩⟩⟩
                  rw [ht3_eq, Finset.mem_singleton] at hx3
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx3))))))
          exact cover5_k1r2 S M hmax hdeg hnoK34 hyS haS hbS hc1S hc2S ht1 ht2 ht3
            ht13 ht23 hc12 huniv hy hmt3 hmab hmc1 hmc2

end Matching

/- ============================================================================
   Section 4: Structural Case Analysis for n = 9 and n = 10
   ============================================================================ -/

/-- Degree of a vertex in an induced subgraph `G.induce (A : Set V)` equals the number of
    neighbors of `v` in `A`. -/
private lemma degree_induce_eq_card_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    [DecidableRel (G.induce (A : Set V)).Adj] {v : V} (hv : v ∈ A) :
    (G.induce (A : Set V)).degree ⟨v, hv⟩ = (A.filter (G.Adj v)).card := by
  classical
  have hbij : ((G.induce (A : Set V)).neighborFinset ⟨v, hv⟩).image Subtype.val =
      A.filter (G.Adj v) := by
    ext x
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    constructor
    · rintro ⟨⟨w, hw⟩, hadj, rfl⟩; exact ⟨hw, hadj⟩
    · rintro ⟨hxA, hadj⟩; exact ⟨⟨x, hxA⟩, hadj, rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hbij,
    Finset.card_image_of_injective _ Subtype.val_injective]

private lemma degree_eq_induce_add_outside {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    [DecidableRel (G.induce (A : Set V)).Adj] {v : V} (hv : v ∈ A) :
    G.degree v = (G.induce (A : Set V)).degree ⟨v, hv⟩ +
      ((Finset.univ \ A).filter (G.Adj v)).card := by
  classical
  rw [degree_induce_eq_card_filter G A hv]
  have hdisj : Disjoint (A.filter (G.Adj v)) ((Finset.univ \ A).filter (G.Adj v)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 h2).1).2 (Finset.mem_filter.1 h1).1
  have hunion : A.filter (G.Adj v) ∪ (Finset.univ \ A).filter (G.Adj v) = G.neighborFinset v := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    by_cases hx : x ∈ A <;> simp [hx]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, SimpleGraph.card_neighborFinset_eq_degree]

private lemma degree_induce_ge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    [DecidableRel (G.induce (A : Set V)).Adj] {v : V} (hv : v ∈ A) :
    G.degree v - (Finset.univ \ A).card ≤ (G.induce (A : Set V)).degree ⟨v, hv⟩ := by
  have h1 := degree_eq_induce_add_outside G A hv
  have h2 := Finset.card_filter_le (Finset.univ \ A) (G.Adj v)
  omega

/-- If every vertex in a nonempty set `A` has strictly fewer than `A.card - 1` neighbors in `A`,
    then `A` contains a non-edge `{u, v}`. -/
private lemma exists_nonedge_in {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (hne : A.Nonempty)
    (hlt : ∀ v ∈ A, (A.filter (G.Adj v)).card + 1 < A.card) :
    ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ ¬ G.Adj u v := by
  obtain ⟨u, hu⟩ := hne
  have hsub : A.filter (G.Adj u) ⊆ A.erase u := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    exact Finset.mem_erase.2 ⟨hx.2.ne.symm, hx.1⟩
  have hlt' : (A.filter (G.Adj u)).card < (A.erase u).card := by
    rw [Finset.card_erase_of_mem hu]; have := hlt u hu; omega
  obtain ⟨v, hv_er, hv_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
  have hvu : v ≠ u := (Finset.mem_erase.1 hv_er).1
  have hvA : v ∈ A := (Finset.mem_erase.1 hv_er).2
  exact ⟨u, hu, v, hvA, hvu.symm, fun hadj => hv_not (Finset.mem_filter.2 ⟨hvA, hadj⟩)⟩

/-- If `w` has strictly fewer than `A.card` neighbors in `A`, then `w` has a non-neighbor in `A`. -/
private lemma exists_nonnbr_in {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (A : Finset V)
    (hlt : (A.filter (G.Adj w)).card < A.card) :
    ∃ x ∈ A, ¬ G.Adj w x := by
  obtain ⟨x, hxA, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨x, hxA, fun hadj => hx_not (Finset.mem_filter.2 ⟨hxA, hadj⟩)⟩

/-- Extend a matching `M` avoiding `I0` to cover a clique `K ⊆ univ \ I0` when the number of
    uncovered vertices of `K` is even. -/
private lemma extend_matching_on_clique {V : Type} [DecidableEq V]
    {G : SimpleGraph V} (I0 K : Finset V) (hdisj : Disjoint I0 K)
    (hclq : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v)
    (M : Matching G) (hav : ∀ v ∈ I0, M.mate v = none)
    (heven : Even (K.filter fun v => M.mate v = none).card) :
    ∃ M' : Matching G,
      (∀ v ∈ I0, M'.mate v = none) ∧
      (∀ v, (M.mate v).isSome → (M'.mate v).isSome) ∧
      (∀ v ∈ K, (M'.mate v).isSome) := by
  classical
  rcases heven with ⟨r, hr⟩
  suffices h : ∀ r (M : Matching G),
      (∀ v ∈ I0, M.mate v = none) →
      (K.filter fun v => M.mate v = none).card = r + r →
      ∃ M' : Matching G,
        (∀ v ∈ I0, M'.mate v = none) ∧
        (∀ v, (M.mate v).isSome → (M'.mate v).isSome) ∧
        (∀ v ∈ K, (M'.mate v).isSome) from h r M hav hr
  intro r
  induction r with
  | zero =>
    intro M hav h0
    refine ⟨M, hav, fun _ h => h, fun v hvK => ?_⟩
    by_contra hns
    have hmem : v ∈ K.filter fun x => M.mate x = none :=
      Finset.mem_filter.2 ⟨hvK, Option.not_isSome_iff_eq_none.1 hns⟩
    have := Finset.card_pos.2 ⟨v, hmem⟩; omega
  | succ m ih =>
    intro M hav hcard
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 (by omega : 1 < (K.filter fun x => M.mate x = none).card)
    simp only [Finset.mem_filter] at hu hv
    have hadj : G.Adj u v := hclq u hu.1 v hv.1 huv
    let M1 := M.addEdge hadj hu.2 hv.2
    have hav1 : ∀ x ∈ I0, M1.mate x = none := by
      intro x hxI
      have hxu : x ≠ u := fun h => Finset.disjoint_left.1 hdisj hxI (h ▸ hu.1)
      have hxv : x ≠ v := fun h => Finset.disjoint_left.1 hdisj hxI (h ▸ hv.1)
      dsimp only [M1, Matching.addEdge]
      rw [if_neg hxu, if_neg hxv]; exact hav x hxI
    have hset : (K.filter fun x => M1.mate x = none) =
        ((K.filter fun x => M.mate x = none).erase u).erase v := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, M1, Matching.addEdge]
      by_cases hxu : x = u
      · subst hxu; simp
      · by_cases hxv : x = v
        · subst hxv; simp [huv.symm]
        · rw [if_neg hxu, if_neg hxv]; simp [hxu, hxv]
    have hcard1 : (K.filter fun x => M1.mate x = none).card = m + m := by
      have hu_in : u ∈ K.filter fun x => M.mate x = none := Finset.mem_filter.2 hu
      have hv_in : v ∈ (K.filter fun x => M.mate x = none).erase u :=
        Finset.mem_erase.2 ⟨huv.symm, Finset.mem_filter.2 hv⟩
      rw [hset, Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem hu_in, hcard]; omega
    obtain ⟨M', hav', hext', hcov'⟩ := ih M1 hav1 hcard1
    exact ⟨M', hav', fun x hx => hext' x ((M.addEdge_isSome hadj hu.2 hv.2 x).2 (Or.inr (Or.inr hx))),
      hcov'⟩

/-- In a maximal `Delta <= 6` graph on `n ∈ {9, 10}` vertices, the low-degree clique `L`
    satisfies `L.card <= 3` (for `n = 9`) and `L.card <= 4` (for `n = 10`). -/
private lemma card_low_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 6)
    (hclq : ∀ u v : V, u ≠ v → G.degree u < 6 → G.degree v < 6 → G.Adj u v) :
    let L := Finset.univ.filter fun v : V => G.degree v < 6
    (Fintype.card V = 9 → L.card ≤ 3) ∧ (Fintype.card V = 10 → L.card ≤ 4) := by
  classical
  intro L
  let D6 := Finset.univ.filter fun v : V => G.degree v = 6
  have hLD : L.card + D6.card = Fintype.card V := by
    have h1 := Matching.card_filter_add_not (Finset.univ : Finset V) (fun v => G.degree v < 6)
    have heq : (Finset.univ : Finset V).filter (fun v => ¬ G.degree v < 6) = D6 := by
      ext v; simp only [D6, Finset.mem_filter, Finset.mem_univ, true_and]
      have := hdeg v; omega
    rw [heq, Finset.card_univ] at h1; exact h1
  -- `L.card <= 6` since `L` is a clique and every `w ∈ L` has `deg(w) <= 5`
  have hL6 : L.card ≤ 6 := by
    by_cases hL0 : L = ∅
    · rw [hL0]; simp
    · obtain ⟨w, hwL⟩ := Finset.nonempty_iff_ne_empty.2 hL0
      have hsub : L.erase w ⊆ G.neighborFinset w := by
        intro u hu
        rw [SimpleGraph.mem_neighborFinset]
        exact hclq w u (Finset.mem_erase.1 hu).1.symm (Finset.mem_filter.1 hwL).2
          (Finset.mem_filter.1 (Finset.mem_erase.1 hu).2).2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hwL, SimpleGraph.card_neighborFinset_eq_degree] at hle
      have := (Finset.mem_filter.1 hwL).2; omega
  -- Double count edges between `L` and `D6`
  have hcard_sum : ∀ (A : Finset V) (p : V → Prop) [DecidablePred p],
      (A.filter p).card = ∑ x ∈ A, if p x then 1 else 0 := by
    intro A p _
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      by_cases hp : p a
      · rw [Finset.filter_insert, if_pos hp, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.1 h).1),
          Finset.sum_insert ha, if_pos hp, ih]; omega
      · rw [Finset.filter_insert, if_neg hp, Finset.sum_insert ha, if_neg hp, ih]; omega
  have hdouble : ∑ v ∈ D6, (L.filter (G.Adj v)).card = ∑ w ∈ L, (D6.filter (G.Adj w)).card := by
    have h1 : ∀ v ∈ D6, (L.filter (G.Adj v)).card = ∑ w ∈ L, if G.Adj v w then 1 else 0 :=
      fun v _ => hcard_sum L (G.Adj v)
    have h2 : ∀ w ∈ L, (D6.filter (G.Adj w)).card = ∑ v ∈ D6, if G.Adj v w then 1 else 0 := by
      intro w _
      rw [hcard_sum D6 (G.Adj w)]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : G.Adj w v
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  have hupper : ∑ w ∈ L, (D6.filter (G.Adj w)).card ≤ L.card * (6 - L.card) := by
    have hterm : ∀ w ∈ L, (D6.filter (G.Adj w)).card ≤ 6 - L.card := by
      intro w hwL
      have hdisj : Disjoint (L.erase w) (D6.filter (G.Adj w)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have hxL := (Finset.mem_filter.1 (Finset.mem_erase.1 h1).2).2
        have hxD := (Finset.mem_filter.1 (Finset.mem_filter.1 h2).1).2
        omega
      have hsub : L.erase w ∪ D6.filter (G.Adj w) ⊆ G.neighborFinset w := by
        intro x hx
        rw [SimpleGraph.mem_neighborFinset]
        rcases Finset.mem_union.1 hx with h1 | h2
        · exact hclq w x (Finset.mem_erase.1 h1).1.symm (Finset.mem_filter.1 hwL).2
            (Finset.mem_filter.1 (Finset.mem_erase.1 h1).2).2
        · exact (Finset.mem_filter.1 h2).2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hwL,
        SimpleGraph.card_neighborFinset_eq_degree] at hle
      have hpos : 1 ≤ L.card := Finset.card_pos.2 ⟨w, hwL⟩
      have := (Finset.mem_filter.1 hwL).2; omega
    calc ∑ w ∈ L, (D6.filter (G.Adj w)).card
        ≤ ∑ _w ∈ L, (6 - L.card) := Finset.sum_le_sum hterm
      _ = L.card * (6 - L.card) := by simp
  have hlower : D6.card * (7 - D6.card) ≤ ∑ v ∈ D6, (L.filter (G.Adj v)).card := by
    have hterm : ∀ v ∈ D6, 7 - D6.card ≤ (L.filter (G.Adj v)).card := by
      intro v hvD
      have hsub : G.neighborFinset v ⊆ D6.erase v ∪ L.filter (G.Adj v) := by
        intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
        by_cases hxL : G.degree x < 6
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ x, hxL⟩, hx⟩)
        · have hx6 : G.degree x = 6 := by have := hdeg x; omega
          exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hx.ne.symm, Finset.mem_filter.2 ⟨Finset.mem_univ x, hx6⟩⟩)
      have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hvD,
        (Finset.mem_filter.1 hvD).2] at hle
      have hpos : 1 ≤ D6.card := Finset.card_pos.2 ⟨v, hvD⟩
      omega
    calc D6.card * (7 - D6.card)
        = ∑ _v ∈ D6, (7 - D6.card) := by simp
      _ ≤ ∑ v ∈ D6, (L.filter (G.Adj v)).card := Finset.sum_le_sum hterm
  have hineq : D6.card * (7 - D6.card) ≤ L.card * (6 - L.card) := by omega
  constructor
  · intro h9
    have hLcases : L.card ≤ 3 ∨ L.card = 4 ∨ L.card = 5 ∨ L.card = 6 := by omega
    rcases hLcases with h | h | h | h
    · exact h
    · have : D6.card = 5 := by omega
      rw [h, this] at hineq; omega
    · have : D6.card = 4 := by omega
      rw [h, this] at hineq; omega
    · have : D6.card = 3 := by omega
      rw [h, this] at hineq; omega
  · intro h10
    have hLcases : L.card ≤ 4 ∨ L.card = 5 ∨ L.card = 6 := by omega
    rcases hLcases with h | h | h
    · exact h
    · have : D6.card = 5 := by omega
      rw [h, this] at hineq; omega
    · have : D6.card = 4 := by omega
      rw [h, this] at hineq; omega

/-- Complete proof for `|V| = 9`, `G` maximal `Delta <= 6`, `|L| = 0` (6-regular). -/
private lemma totalColor_n9_L0 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 9) (hreg : ∀ v : V, G.degree v = 6) :
    ∃ (cv : V → Fin 8) (ce : G.edgeSet → Fin 8), IsTotalColoring G cv ce := by
  classical
  obtain ⟨u, _, v, _, huv, hnot_uv⟩ := exists_nonedge_in G Finset.univ
    (Finset.card_pos.1 (by rw [Finset.card_univ]; omega)) (fun x _ => by
      have hle : (Finset.univ.filter (G.Adj x)).card ≤ G.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card fun y hy => (SimpleGraph.mem_neighborFinset G x y).2 (Finset.mem_filter.1 hy).2
      have hrx := hreg x; rw [Finset.card_univ]; omega)
  let I0 : Finset V := {u, v}
  have hI0card : I0.card = 2 := Finset.card_pair huv
  let V0 : Finset V := Finset.univ \ I0
  have hV0card : V0.card = 7 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I0), Finset.card_univ, hcard, hI0card]
  let F0 := G.induce (V0 : Set V)
  have hF0card : Fintype.card (V0 : Set V) = 7 := by simp [hV0card]
  obtain ⟨M0_sub, hunc0⟩ := Matching.matching_of_deg_sum F0 (fun a b _ _ => by
    have ha : G.degree a.1 - (Finset.univ \ V0).card ≤ F0.degree a := by convert degree_induce_ge G V0 a.2
    have hb : G.degree b.1 - (Finset.univ \ V0).card ≤ F0.degree b := by convert degree_induce_ge G V0 b.2
    have hdiff : (Finset.univ \ V0).card = 2 := by
      have : Finset.univ \ V0 = I0 := by ext x; simp [V0]
      rw [this, hI0card]
    have hra := hreg a.1; have hrb := hreg b.1
    rw [hF0card]; omega)
  have htot0 := M0_sub.card_covered_add_uncovered
  rcases M0_sub.covered_card_even with ⟨r0, hr0⟩
  have hunc0_eq1 : M0_sub.uncoveredFinset.card = 1 := by omega
  obtain ⟨⟨x0, hx0V0⟩, hx0_eq⟩ := Finset.card_eq_one.1 hunc0_eq1
  have hx0_none : M0_sub.mate ⟨x0, hx0V0⟩ = none := by
    have hmem : (⟨x0, hx0V0⟩ : (V0 : Set V)) ∈ M0_sub.uncoveredFinset := by rw [hx0_eq]; simp
    exact (Finset.mem_filter.1 hmem).2
  let M0 : Matching G := M0_sub.liftInduce
  have hM0_av : ∀ x ∈ I0, M0.mate x = none := by
    intro x hxI; dsimp only [M0, Matching.liftInduce]
    have hxnot : x ∉ (V0 : Set V) := by simp [V0, hxI]
    simp [hxnot]
  have hM0_cov : ∀ x ∈ V0, x ≠ x0 → (M0.mate x).isSome := by
    intro x hxV hne
    dsimp only [M0, Matching.liftInduce]
    simp only [Finset.mem_coe, hxV, ↓reduceDIte, Option.isSome_map]
    by_contra hns
    have hmem : (⟨x, hxV⟩ : (V0 : Set V)) ∈ M0_sub.uncoveredFinset := by
      simp [Matching.uncoveredFinset, Option.not_isSome_iff_eq_none.1 hns]
    rw [hx0_eq, Finset.mem_singleton] at hmem
    exact hne (congrArg Subtype.val hmem)
  -- `I1 = {x0}`, `V1 = univ \ {x0}` has 8 vertices, `G1 = G - M0`, every vertex in `V1` has deg >= 4 in `G1[V1]`!
  let I1 : Finset V := {x0}
  have hdisj : Disjoint I0 I1 := by
    rw [Finset.disjoint_singleton_right]; exact (Finset.mem_sdiff.1 hx0V0).2
  let G1 := Matching.without G M0
  let V1 : Finset V := Finset.univ \ I1
  have hV1card : V1.card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I1), Finset.card_univ, hcard, Finset.card_singleton]
  let F1 := G1.induce (V1 : Set V)
  have hF1card : Fintype.card (V1 : Set V) = 8 := by simp [hV1card]
  obtain ⟨M1_sub, hM1_cov⟩ := Matching.perfect_matching_of_deg_sum F1 (by rw [hF1card]; exact ⟨4, rfl⟩)
    (fun a b _ _ => by
      have ha : G1.degree a.1 - (Finset.univ \ V1).card ≤ F1.degree a := by convert degree_induce_ge G1 V1 a.2
      have hb : G1.degree b.1 - (Finset.univ \ V1).card ≤ F1.degree b := by convert degree_induce_ge G1 V1 b.2
      have hdiff : (Finset.univ \ V1).card = 1 := by
        have : Finset.univ \ V1 = I1 := by ext x; simp [V1]
        rw [this, Finset.card_singleton]
      have hG1a : 5 ≤ G1.degree a.1 := by
        cases hm : M0.mate a.1 with
        | none => rw [M0.degree_without_of_none hm, hreg a.1]; omega
        | some w => rw [M0.degree_without_of_some hm, hreg a.1]
      have hG1b : 5 ≤ G1.degree b.1 := by
        cases hm : M0.mate b.1 with
        | none => rw [M0.degree_without_of_none hm, hreg b.1]; omega
        | some w => rw [M0.degree_without_of_some hm, hreg b.1]
      rw [hF1card]; omega)
  let M1 : Matching G1 := M1_sub.liftInduce
  have hM1_av : ∀ x ∈ I1, M1.mate x = none := by
    intro x hxI; dsimp only [M1, Matching.liftInduce]
    have hxnot : x ∉ (V1 : Set V) := by simp [V1, hxI]
    simp [hxnot]
  let G2 := Matching.without G1 M1
  have hUcard : (Finset.univ \ (I0 ∪ I1)).card = 6 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      Finset.card_union_of_disjoint hdisj, hI0card, Finset.card_singleton]
  refine totalColor_of_two_peel G I0 I1 hdisj ?_ ?_ M0 hM0_av M1 hM1_av (by omega)
    (fun x => by rw [hreg x]) ?_ ?_
  · intro a ha b hb; simp only [I0, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact fun h => h.ne rfl
    · exact hnot_uv
    · exact fun h => hnot_uv h.symm
    · exact fun h => h.ne rfl
  · intro a ha b hb; simp only [I1, Finset.mem_singleton] at ha hb; subst ha; subst hb; exact fun h => h.ne rfl
  · intro x hxU
    have hxV0 : x ∈ V0 := Finset.mem_sdiff.2 ⟨Finset.mem_univ x, fun h =>
      (Finset.mem_sdiff.1 hxU).2 (Finset.mem_union_left _ h)⟩
    have hxx0 : x ≠ x0 := fun h => (Finset.mem_sdiff.1 hxU).2 (Finset.mem_union_right _ (by simp [I1, h]))
    have hxV1 : x ∈ V1 := Finset.mem_sdiff.2 ⟨Finset.mem_univ x, by simp [I1, hxx0]⟩
    have hm0 := hM0_cov x hxV0 hxx0
    have hm1 : (M1.mate x).isSome := by
      dsimp only [M1, Matching.liftInduce]; simp [hxV1, hM1_cov ⟨x, hxV1⟩]
    cases h0 : M0.mate x with
    | none => rw [h0] at hm0; simp at hm0
    | some w0 =>
      cases h1 : M1.mate x with
      | none => rw [h1] at hm1; simp at hm1
      | some w1 =>
        change G2.degree x ≤ 4
        rw [M1.degree_without_of_some h1, M0.degree_without_of_some h0, hreg x]
  · intro a b hadj
    -- Only `x0` can have `G2.degree = 6`, and `a ≠ b`, so at least one is `≠ x0`!
    by_cases ha : a = x0
    · right
      have hb : b ≠ x0 := fun h => hadj.ne (ha.trans h.symm)
      have hbV1 : b ∈ V1 := Finset.mem_sdiff.2 ⟨Finset.mem_univ b, by simp [I1, hb]⟩
      have hm1 : (M1.mate b).isSome := by
        dsimp only [M1, Matching.liftInduce]; simp [hbV1, hM1_cov ⟨b, hbV1⟩]
      cases h1 : M1.mate b with
      | none => rw [h1] at hm1; simp at hm1
      | some w1 =>
        change G2.degree b < 6
        rw [M1.degree_without_of_some h1]
        have hle : G1.degree b ≤ G.degree b := by convert M0.degree_without_le b
        have := hreg b; omega
    · left
      have haV1 : a ∈ V1 := Finset.mem_sdiff.2 ⟨Finset.mem_univ a, by simp [I1, ha]⟩
      have hm1 : (M1.mate a).isSome := by
        dsimp only [M1, Matching.liftInduce]; simp [haV1, hM1_cov ⟨a, haV1⟩]
      cases h1 : M1.mate a with
      | none => rw [h1] at hm1; simp at hm1
      | some w1 =>
        change G2.degree a < 6
        rw [M1.degree_without_of_some h1]
        have hle : G1.degree a ≤ G.degree a := by convert M0.degree_without_le a
        have := hreg a; omega

/-- Complete proof for `|V| = 9`, `G` maximal `Delta <= 6`, `|L| ∈ {1, 2, 3}` (all via `one_peel`). -/
private lemma totalColor_n9_Lpos {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 9) (hdeg : ∀ v : V, G.degree v ≤ 6)
    (hclq : ∀ u v : V, u ≠ v → G.degree u < 6 → G.degree v < 6 → G.Adj u v)
    (hLpos : 1 ≤ (Finset.univ.filter fun v : V => G.degree v < 6).card) :
    ∃ (cv : V → Fin 8) (ce : G.edgeSet → Fin 8), IsTotalColoring G cv ce := by
  classical
  let L := Finset.univ.filter fun v : V => G.degree v < 6
  let D6 := Finset.univ.filter fun v : V => G.degree v = 6
  have hLD : L.card + D6.card = 9 := by
    have h1 := Matching.card_filter_add_not (Finset.univ : Finset V) (fun v => G.degree v < 6)
    have heq : (Finset.univ : Finset V).filter (fun v => ¬ G.degree v < 6) = D6 := by
      ext v; simp only [D6, Finset.mem_filter, Finset.mem_univ, true_and]; have := hdeg v; omega
    rw [heq, Finset.card_univ, hcard] at h1; exact h1
  have hLpos' : 1 ≤ L.card := by convert hLpos
  have hL3 : L.card ≤ 3 := (card_low_bound G hdeg hclq).1 hcard
  have hLcases : L.card = 1 ∨ L.card = 2 ∨ L.card = 3 := by omega
  rcases hLcases with hL1 | hL2 | hL3eq
  · -- `|L| = 1`, `|D6| = 8`: pick non-edge `I0 = {u, v} ⊆ D6`; `G[D6 \ I0]` has 6 vertices, deg >= 3 -> PM!
    have hD8 : D6.card = 8 := by omega
    obtain ⟨u, huD, v, hvD, huv, hnot_uv⟩ := exists_nonedge_in G D6
      (Finset.card_pos.1 (by omega)) (fun x hx => by
        have hle : (D6.filter (G.Adj x)).card ≤ G.degree x := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_le_card fun y hy => (SimpleGraph.mem_neighborFinset G x y).2 (Finset.mem_filter.1 hy).2
        have := (Finset.mem_filter.1 hx).2; omega)
    let I0 : Finset V := {u, v}
    have hI0card : I0.card = 2 := Finset.card_pair huv
    let A := D6 \ I0
    have hI0sub : I0 ⊆ D6 := by
      intro x hx; simp only [I0, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hAcard : A.card = 6 := by rw [Finset.card_sdiff_of_subset hI0sub, hD8, hI0card]
    have hAcomp : (Finset.univ \ A).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hcard, hAcard]
    let FA := G.induce (A : Set V)
    have hFAcard : Fintype.card (A : Set V) = 6 := by simp [hAcard]
    obtain ⟨M_sub, hMcov⟩ := Matching.perfect_matching_of_deg_sum FA (by rw [hFAcard]; exact ⟨3, rfl⟩)
      (fun a b _ _ => by
        have ha : G.degree a.1 - (Finset.univ \ A).card ≤ FA.degree a := by convert degree_induce_ge G A a.2
        have hb : G.degree b.1 - (Finset.univ \ A).card ≤ FA.degree b := by convert degree_induce_ge G A b.2
        have hda := (Finset.mem_filter.1 (Finset.mem_sdiff.1 a.2).1).2
        have hdb := (Finset.mem_filter.1 (Finset.mem_sdiff.1 b.2).1).2
        rw [hFAcard]; omega)
    let M0 : Matching G := M_sub.liftInduce
    refine totalColor_of_one_peel G I0 ?_ M0 ?_ ?_ hdeg ?_
    · intro a ha b hb; simp only [I0, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact fun h => h.ne rfl
      · exact hnot_uv
      · exact fun h => hnot_uv h.symm
      · exact fun h => h.ne rfl
    · intro x hxI; dsimp only [M0, Matching.liftInduce]
      have hxnot : x ∉ (A : Set V) := by simp [A, hxI]
      simp [hxnot]
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ I0), Finset.card_univ, hcard, hI0card]
    · intro x hxU hx6
      have hxA : x ∈ A := Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ x, hx6⟩,
        (Finset.mem_sdiff.1 hxU).2⟩
      dsimp only [M0, Matching.liftInduce]; simp [hxA, hMcov ⟨x, hxA⟩]
  · -- `|L| = 2`, `|D6| = 7`: pick `w1 ∈ L`, non-nbr `x ∈ D6`; `G[D6 \ {x}]` has 6 vertices, deg >= 3 -> PM!
    have hD7 : D6.card = 7 := by omega
    obtain ⟨w1, hw1L⟩ := Finset.card_pos.1 (by omega : 0 < L.card)
    have hlt_w1 : (D6.filter (G.Adj w1)).card < D6.card := by
      have hle : (D6.filter (G.Adj w1)).card ≤ G.degree w1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card fun y hy => (SimpleGraph.mem_neighborFinset G w1 y).2 (Finset.mem_filter.1 hy).2
      have := (Finset.mem_filter.1 hw1L).2; omega
    obtain ⟨x0, hx0D, hnot_w1x0⟩ := exists_nonnbr_in G w1 D6 hlt_w1
    have hw1x0 : w1 ≠ x0 := fun h => by
      have h1 := (Finset.mem_filter.1 hw1L).2; have h2 := (Finset.mem_filter.1 hx0D).2; rw [h] at h1; omega
    let I0 : Finset V := {w1, x0}
    have hI0card : I0.card = 2 := Finset.card_pair hw1x0
    let A := D6.erase x0
    have hAcard : A.card = 6 := by rw [Finset.card_erase_of_mem hx0D, hD7]
    have hAcomp : (Finset.univ \ A).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hcard, hAcard]
    let FA := G.induce (A : Set V)
    have hFAcard : Fintype.card (A : Set V) = 6 := by simp [hAcard]
    obtain ⟨M_sub, hMcov⟩ := Matching.perfect_matching_of_deg_sum FA (by rw [hFAcard]; exact ⟨3, rfl⟩)
      (fun a b _ _ => by
        have ha : G.degree a.1 - (Finset.univ \ A).card ≤ FA.degree a := by convert degree_induce_ge G A a.2
        have hb : G.degree b.1 - (Finset.univ \ A).card ≤ FA.degree b := by convert degree_induce_ge G A b.2
        have hda := (Finset.mem_filter.1 (Finset.mem_erase.1 a.2).2).2
        have hdb := (Finset.mem_filter.1 (Finset.mem_erase.1 b.2).2).2
        rw [hFAcard]; omega)
    let M0 : Matching G := M_sub.liftInduce
    refine totalColor_of_one_peel G I0 ?_ M0 ?_ ?_ hdeg ?_
    · intro a ha b hb; simp only [I0, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact fun h => h.ne rfl
      · exact hnot_w1x0
      · exact fun h => hnot_w1x0 h.symm
      · exact fun h => h.ne rfl
    · intro x hxI; dsimp only [M0, Matching.liftInduce]
      have hxnot : x ∉ (A : Set V) := by
        simp only [A, I0, Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hxI ⊢
        rintro ⟨hne, hxD⟩
        rcases hxI with rfl | rfl
        · have := (Finset.mem_filter.1 hw1L).2; have := (Finset.mem_filter.1 hxD).2; omega
        · exact hne rfl
      simp [hxnot]
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ I0), Finset.card_univ, hcard, hI0card]
    · intro x hxU hx6
      have hxx0 : x ≠ x0 := fun h => (Finset.mem_sdiff.1 hxU).2 (by simp [I0, h])
      have hxA : x ∈ A := Finset.mem_erase.2 ⟨hxx0, Finset.mem_filter.2 ⟨Finset.mem_univ x, hx6⟩⟩
      dsimp only [M0, Matching.liftInduce]; simp [hxA, hMcov ⟨x, hxA⟩]
  · -- `|L| = 3`, `|D6| = 6`:
    have hD6 : D6.card = 6 := by omega
    by_cases hne : ∃ u ∈ D6, ∃ v ∈ D6, u ≠ v ∧ ¬ G.Adj u v
    · -- Subcase 3A: `D6` has a non-edge `{u, v}` -> `S = D6 \ {u, v}` has size 4, deg in `V \ {u, v}` >= 4 -> 8-line lemma!
      obtain ⟨u, huD, v, hvD, huv, hnot_uv⟩ := hne
      let I0 : Finset V := {u, v}
      have hI0card : I0.card = 2 := Finset.card_pair huv
      let V0 := Finset.univ \ I0
      let S0 := D6 \ I0
      have hI0sub : I0 ⊆ D6 := by
        intro x hx; simp only [I0, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hS0card : S0.card = 4 := by rw [Finset.card_sdiff_of_subset hI0sub, hD6, hI0card]
      let F0 := G.induce (V0 : Set V)
      let S0_sub : Finset (V0 : Set V) := Finset.univ.filter fun x => x.1 ∈ S0
      have hS0_sub_card : S0_sub.card = 4 := by
        have himg : S0_sub.image Subtype.val = S0 := by
          ext x; simp only [S0_sub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
          · intro hx; exact ⟨⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_univ x, (Finset.mem_sdiff.1 hx).2⟩⟩, hx, rfl⟩
        rw [← hS0card, ← himg, Finset.card_image_of_injective _ Subtype.val_injective]
      obtain ⟨M_sub, hMcov⟩ := Matching.matching_cover_of_deg_ge_card F0 S0_sub (fun a ha => by
        have hda := (Finset.mem_filter.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 ha).2).1).2
        have hge := degree_induce_ge G V0 a.2
        have hdiff : (Finset.univ \ V0).card = 2 := by
          have : Finset.univ \ V0 = I0 := by ext x; simp [V0]
          rw [this, hI0card]
        rw [hda, hdiff] at hge; rw [hS0_sub_card]; omega)
      let M0 : Matching G := M_sub.liftInduce
      refine totalColor_of_one_peel G I0 ?_ M0 ?_ ?_ hdeg ?_
      · intro a ha b hb; simp only [I0, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact fun h => h.ne rfl
        · exact hnot_uv
        · exact fun h => hnot_uv h.symm
        · exact fun h => h.ne rfl
      · intro x hxI; dsimp only [M0, Matching.liftInduce]
        have hxnot : x ∉ (V0 : Set V) := by simp [V0, hxI]
        simp [hxnot]
      · rw [Finset.card_sdiff_of_subset (Finset.subset_univ I0), Finset.card_univ, hcard, hI0card]
      · intro x hxU hx6
        have hxV0 : x ∈ V0 := hxU
        have hxS0 : (⟨x, hxV0⟩ : (V0 : Set V)) ∈ S0_sub := by
          simp only [S0_sub, S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ x, hx6⟩, (Finset.mem_sdiff.1 hxU).2⟩
        dsimp only [M0, Matching.liftInduce]; simp [hxV0, hMcov ⟨x, hxV0⟩ hxS0]
    · -- Subcase 3B: `D6 = K6`! Pick `w1 ∈ L`, `x0 ∈ D6` non-adj to `w1`, cross-edge `y0 ~ w2` (`y0 ∈ D6\{x0}`, `w2 ∈ L\{w1}`),
      -- and complete on clique `D6 \ {x0, y0}` (size 4, even)!
      have hD6clq : ∀ u ∈ D6, ∀ v ∈ D6, u ≠ v → G.Adj u v := by
        intro u hu v hv huv; by_contra hnot; exact hne ⟨u, hu, v, hv, huv, hnot⟩
      obtain ⟨w1, hw1L⟩ := Finset.card_pos.1 (by omega : 0 < L.card)
      -- `w1` has 2 neighbors in `L` and `deg <= 5`, so `<= 3` neighbors in `D6`!
      have hw1_D6 : (D6.filter (G.Adj w1)).card ≤ 3 := by
        have hdisj : Disjoint (L.erase w1) (D6.filter (G.Adj w1)) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          have := (Finset.mem_filter.1 (Finset.mem_erase.1 h1).2).2
          have := (Finset.mem_filter.1 (Finset.mem_filter.1 h2).1).2; omega
        have hsub : L.erase w1 ∪ D6.filter (G.Adj w1) ⊆ G.neighborFinset w1 := by
          intro z hz; rw [SimpleGraph.mem_neighborFinset]
          rcases Finset.mem_union.1 hz with h1 | h2
          · exact hclq w1 z (Finset.mem_erase.1 h1).1.symm (Finset.mem_filter.1 hw1L).2
              (Finset.mem_filter.1 (Finset.mem_erase.1 h1).2).2
          · exact (Finset.mem_filter.1 h2).2
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hw1L, hL3eq,
          SimpleGraph.card_neighborFinset_eq_degree] at hle
        have := (Finset.mem_filter.1 hw1L).2; omega
      obtain ⟨x0, hx0D, hnot_w1x0⟩ := exists_nonnbr_in G w1 D6 (by omega)
      have hw1x0 : w1 ≠ x0 := fun h => by
        have := (Finset.mem_filter.1 hw1L).2; have := (Finset.mem_filter.1 hx0D).2; rw [h] at *; omega
      -- In `D6.erase x0` (size 5), `w1` has `<= 3` neighbors, so some `y0 ∈ D6.erase x0` is non-adj to `w1`!
      have hlt_y0 : ((D6.erase x0).filter (G.Adj w1)).card < (D6.erase x0).card := by
        have hle := Finset.card_le_card (Finset.filter_subset_filter (G.Adj w1) (Finset.erase_subset x0 D6))
        rw [Finset.card_erase_of_mem hx0D, hD6]; omega
      obtain ⟨y0, hy0_er, hnot_w1y0⟩ := exists_nonnbr_in G w1 (D6.erase x0) hlt_y0
      have hy0D : y0 ∈ D6 := (Finset.mem_erase.1 hy0_er).2
      have hy0x0 : y0 ≠ x0 := (Finset.mem_erase.1 hy0_er).1
      -- `y0` has `deg = 6` and at most 5 neighbors in `D6`, so `y0` has a neighbor `w2 ∈ L` (`w2 ≠ w1`!)
      have hex_w2 : ∃ w2 ∈ L, w2 ≠ w1 ∧ G.Adj y0 w2 := by
        have hlt : (G.neighborFinset y0).card > (D6.erase y0).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.1 hy0D).2,
            Finset.card_erase_of_mem hy0D, hD6]; omega
        obtain ⟨w2, hw2_nbr, hw2_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        rw [SimpleGraph.mem_neighborFinset] at hw2_nbr
        have hw2L : w2 ∈ L := by
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hge
          have hw26 : G.degree w2 = 6 := by have := hdeg w2; omega
          exact hw2_not (Finset.mem_erase.2 ⟨hw2_nbr.ne.symm, Finset.mem_filter.2 ⟨Finset.mem_univ w2, hw26⟩⟩)
        have hw21 : w2 ≠ w1 := fun h => hnot_w1y0 (h ▸ hw2_nbr.symm)
        exact ⟨w2, hw2L, hw21, hw2_nbr⟩
      obtain ⟨w2, hw2L, hw21, hy0w2⟩ := hex_w2
      let I0 : Finset V := {w1, x0}
      have hI0card : I0.card = 2 := Finset.card_pair hw1x0
      let M_init := (Matching.empty G).addEdge hy0w2 rfl rfl
      have hM_init_av : ∀ z ∈ I0, M_init.mate z = none := by
        intro z hzI
        have hzy0 : z ≠ y0 := by
          simp only [I0, Finset.mem_insert, Finset.mem_singleton] at hzI
          rcases hzI with rfl | rfl
          · exact fun h => by have := (Finset.mem_filter.1 hw1L).2; have := (Finset.mem_filter.1 hy0D).2; rw [h] at *; omega
          · exact hy0x0.symm
        have hzw2 : z ≠ w2 := by
          simp only [I0, Finset.mem_insert, Finset.mem_singleton] at hzI
          rcases hzI with rfl | rfl
          · exact hw21.symm
          · exact fun h => by have := (Finset.mem_filter.1 hw2L).2; have := (Finset.mem_filter.1 hx0D).2; rw [h] at *; omega
        dsimp only [M_init, Matching.addEdge, Matching.empty]
        rw [if_neg hzy0, if_neg hzw2]
      let K4 := (D6.erase x0).erase y0
      have hK4card : K4.card = 4 := by
        rw [Finset.card_erase_of_mem hy0_er, Finset.card_erase_of_mem hx0D, hD6]
      have hdisj_K4 : Disjoint I0 K4 := by
        rw [Finset.disjoint_left]; intro z hzI hzK
        have hzx0 : z ≠ x0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hzK).2).1
        have hzD : z ∈ D6 := (Finset.mem_erase.1 (Finset.mem_erase.1 hzK).2).2
        simp only [I0, Finset.mem_insert, Finset.mem_singleton] at hzI
        rcases hzI with rfl | rfl
        · have := (Finset.mem_filter.1 hw1L).2; have := (Finset.mem_filter.1 hzD).2; omega
        · exact hzx0 rfl
      have hK4_unc : (K4.filter fun z => M_init.mate z = none) = K4 := by
        ext z; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hzK
        have hzy0 : z ≠ y0 := (Finset.mem_erase.1 hzK).1
        have hzD : z ∈ D6 := (Finset.mem_erase.1 (Finset.mem_erase.1 hzK).2).2
        have hzw2 : z ≠ w2 := fun h => by
          have := (Finset.mem_filter.1 hw2L).2; have := (Finset.mem_filter.1 hzD).2; rw [h] at *; omega
        dsimp only [M_init, Matching.addEdge, Matching.empty]; rw [if_neg hzy0, if_neg hzw2]
      obtain ⟨M0, hM0_av, hM0_ext, hM0_K4⟩ := extend_matching_on_clique I0 K4 hdisj_K4
        (fun a ha b hb hab => hD6clq a (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).2
          b (Finset.mem_erase.1 (Finset.mem_erase.1 hb).2).2 hab)
        M_init hM_init_av (by rw [hK4_unc, hK4card]; exact ⟨2, rfl⟩)
      refine totalColor_of_one_peel G I0 ?_ M0 hM0_av ?_ hdeg ?_
      · intro a ha b hb; simp only [I0, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact fun h => h.ne rfl
        · exact hnot_w1x0
        · exact fun h => hnot_w1x0 h.symm
        · exact fun h => h.ne rfl
      · rw [Finset.card_sdiff_of_subset (Finset.subset_univ I0), Finset.card_univ, hcard, hI0card]
      · intro x hxU hx6
        have hxx0 : x ≠ x0 := fun h => (Finset.mem_sdiff.1 hxU).2 (by simp [I0, h])
        by_cases hxy0 : x = y0
        · rw [hxy0]
          exact hM0_ext y0 (by dsimp only [M_init, Matching.addEdge]; simp)
        · exact hM0_K4 x (Finset.mem_erase.2 ⟨hxy0, Finset.mem_erase.2 ⟨hxx0,
            Finset.mem_filter.2 ⟨Finset.mem_univ x, hx6⟩⟩⟩)

/-- Complete proof for `|V| = 9`, `G` maximal `Delta <= 6`. -/
private lemma totalColor_n9 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 9) (hdeg : ∀ v : V, G.degree v ≤ 6)
    (hclq : ∀ u v : V, u ≠ v → G.degree u < 6 → G.degree v < 6 → G.Adj u v) :
    ∃ (cv : V → Fin 8) (ce : G.edgeSet → Fin 8), IsTotalColoring G cv ce := by
  classical
  by_cases hL0 : (Finset.univ.filter fun v : V => G.degree v < 6).card = 0
  · exact totalColor_n9_L0 G hcard (fun v => by
      by_contra hne
      have hv : v ∈ Finset.univ.filter fun x : V => G.degree x < 6 :=
        Finset.mem_filter.2 ⟨Finset.mem_univ v, by have := hdeg v; omega⟩
      have := Finset.card_pos.2 ⟨v, hv⟩; omega)
  · exact totalColor_n9_Lpos G hcard hdeg hclq (by omega)

/-- Universal parity lemma for `n = 10`, `|L| ∈ {0, 1}`: if every vertex of `V1 = univ \ I1`
    (size 8) has `G.degree = 6`, `M0` avoids `I0` (`|I0| = 2`, disjoint from `I1`) and covers
    `U = univ \ (I0 ∪ I1)`, then `F1 = (G - M0)[V1]` has no 5-element independent set. -/
private lemma alpha_le4_of_two_peel_D6 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10)
    (I0 I1 : Finset V) (_hdisj : Disjoint I0 I1) (_hI0 : I0.card = 2) (hI1 : I1.card = 2)
    (hV1_deg6 : ∀ v ∉ I1, G.degree v = 6)
    (M0 : Matching G) (hM0_av : ∀ v ∈ I0, M0.mate v = none)
    (hM0_U : ∀ v ∉ I0 ∪ I1, (M0.mate v).isSome)
    (A : Finset ((Finset.univ \ I1 : Finset V) : Set V)) (hAcard : A.card = 5)
    (hAindep : ∀ a ∈ A, ∀ b ∈ A, ¬ ((Matching.without G M0).induce ((Finset.univ \ I1 : Finset V) : Set V)).Adj a b) :
    False := by
  classical
  let V1 : Finset V := Finset.univ \ I1
  let G1 := Matching.without G M0
  let F1 := G1.induce (V1 : Set V)
  have hV1card : V1.card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I1), Finset.card_univ, hcard, hI1]
  have hF1card : Fintype.card (V1 : Set V) = 8 := by simp [hV1card]
  have hV1comp : (Finset.univ \ V1).card = 2 := by
    have : Finset.univ \ V1 = I1 := by ext x; simp [V1]
    rw [this, hI1]
  -- Every `a ∈ A` has `F1.degree a <= |V1 \ A| = 3` (since `A` is independent in `F1`!)
  have hdegF1_le3 : ∀ a ∈ A, F1.degree a ≤ 3 := by
    intro a ha
    have hsub : F1.neighborFinset a ⊆ Finset.univ \ A := by
      intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
      exact Finset.mem_sdiff.2 ⟨Finset.mem_univ x, fun hxA => hAindep a ha x hxA hx⟩
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_univ, hF1card, hAcard] at hle
    exact hle
  -- First, `A` cannot intersect `I0`: any `a ∈ I0` has `M0.mate a = none`, so `G1.degree a = 6`, `F1.degree a >= 4 > 3`!
  have hA_disj_I0 : ∀ a ∈ A, a.1 ∉ I0 := by
    intro a ha haI0
    have hG1a : G1.degree a.1 = 6 := by
      rw [M0.degree_without_of_none (hM0_av a.1 haI0), hV1_deg6 a.1 (Finset.mem_sdiff.1 a.2).2]
    have hge : G1.degree a.1 - (Finset.univ \ V1).card ≤ F1.degree a := by convert degree_induce_ge G1 V1 a.2
    have hle := hdegF1_le3 a ha
    omega
  -- For EVERY `a ∈ A`, its `M0`-mate MUST belong to `A.image Subtype.val`!
  let AV : Finset V := A.image Subtype.val
  have hAVcard : AV.card = 5 := by rw [Finset.card_image_of_injective _ Subtype.val_injective, hAcard]
  have hmate_in_AV : ∀ a ∈ A, ∃ b ∈ AV, M0.mate a.1 = some b := by
    intro a ha
    have ha_not_I1 : a.1 ∉ I1 := (Finset.mem_sdiff.1 a.2).2
    have ha_not_I0 : a.1 ∉ I0 := hA_disj_I0 a ha
    have hma_some := hM0_U a.1 (fun h => (Finset.mem_union.1 h).elim ha_not_I0 ha_not_I1)
    cases hma : M0.mate a.1 with
    | none => rw [hma] at hma_some; simp at hma_some
    | some b =>
      refine ⟨b, ?_, rfl⟩
      by_contra hb_not
      -- If `b ∉ AV`, then `b ∈ I1` or `b ∈ V1 \ AV`!
      -- Either way, `G.neighborFinset a.1 ⊆ (V1 \ AV) ∪ I1`? Wait: EVERY neighbor of `a.1` in `G`
      -- other than `b` is a neighbor of `a.1` in `G1`, hence in `(V1 \ AV) ∪ I1`!
      -- AND `b` itself is ALREADY in `(V1 \ AV) ∪ I1` (since `b ∉ AV`)!
      -- Therefore `G.neighborFinset a.1 ⊆ (V1 \ AV) ∪ I1`, which has size `(8 - 5) + 2 = 5 < 6`!!
      have hsub : G.neighborFinset a.1 ⊆ (V1 \ AV) ∪ I1 := by
        intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
        by_cases hxI1 : x ∈ I1
        · exact Finset.mem_union_right _ hxI1
        · have hxV1 : x ∈ V1 := Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxI1⟩
          by_cases hxAV : x ∈ AV
          · -- `x ∈ AV` -> `x = b` is impossible (since `b ∉ AV`), so `G1.Adj a.1 x`, contradicting `hAindep`!
            have hxb : x ≠ b := fun h => hb_not (h ▸ hxAV)
            have hG1ax : G1.Adj a.1 x := ⟨hx, fun h => hxb (Option.some.inj (h.symm.trans hma))⟩
            obtain ⟨x', hx'A, hx'eq⟩ := Finset.mem_image.1 hxAV
            have hF1ax : F1.Adj a x' := by change G1.Adj a.1 x'.1; rwa [hx'eq]
            exact absurd hF1ax (hAindep a ha x' hx'A)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hxV1, hxAV⟩)
      have hAV_sub : AV ⊆ V1 := by
        intro x hx; obtain ⟨x', _, rfl⟩ := Finset.mem_image.1 hx; exact x'.2
      have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      rw [SimpleGraph.card_neighborFinset_eq_degree, hV1_deg6 a.1 ha_not_I1,
        Finset.card_sdiff_of_subset hAV_sub, hV1card, hAVcard, hI1] at hle
      omega
  -- Restrict `M0` to `AV`: every vertex of `AV` is matched inside `AV`, so `Even AV.card`, contradicting `AV.card = 5`!
  let M_AV : Matching G :=
    { mate := fun x => if x ∈ AV then M0.mate x else none
      symm := fun x y h => by
        by_cases hx : x ∈ AV
        · rw [if_pos hx] at h
          obtain ⟨a, haA, rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨b, hbAV, hmb⟩ := hmate_in_AV a haA
          have hyb : y = b := Option.some.inj (h.symm.trans hmb)
          rw [if_pos (hyb ▸ hbAV)]; exact M0.symm a.1 y h
        · rw [if_neg hx] at h; cases h
      adj := fun x y h => by
        by_cases hx : x ∈ AV
        · rw [if_pos hx] at h; exact M0.adj x y h
        · rw [if_neg hx] at h; cases h }
  have hcov_AV : M_AV.coveredFinset = AV := by
    ext x; simp only [Matching.coveredFinset, M_AV, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : x ∈ AV
    · obtain ⟨a, haA, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, _, hmb⟩ := hmate_in_AV a haA
      simp [hx, hmb]
    · simp [hx]
  rcases M_AV.covered_card_even with ⟨r, hr⟩
  rw [hcov_AV, hAVcard] at hr
  omega

/-- Complete proof for `|V| = 10`, `|L| = 0` (6-regular). -/
private lemma totalColor_n10_L0 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (hreg : ∀ v : V, G.degree v = 6) :
    ∃ (cv : V → Fin 8) (ce : G.edgeSet → Fin 8), IsTotalColoring G cv ce := by
  classical
  -- Pick two disjoint non-edges `I0 = {u1, v1}` and `I1 = {u2, v2}`
  obtain ⟨u1, _, v1, _, huv1, hnot1⟩ := exists_nonedge_in G Finset.univ
    (Finset.card_pos.1 (by rw [Finset.card_univ]; omega)) (fun x _ => by
      have hle : (Finset.univ.filter (G.Adj x)).card ≤ G.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card fun y hy => (SimpleGraph.mem_neighborFinset G x y).2 (Finset.mem_filter.1 hy).2
      have := hreg x; rw [Finset.card_univ]; omega)
  let I0 : Finset V := {u1, v1}
  have hI0card : I0.card = 2 := Finset.card_pair huv1
  let V0 : Finset V := Finset.univ \ I0
  have hV0card : V0.card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I0), Finset.card_univ, hcard, hI0card]
  obtain ⟨u2, hu2V0, v2, hv2V0, huv2, hnot2⟩ := exists_nonedge_in G V0
    (Finset.card_pos.1 (by omega)) (fun x _ => by
      have hle : (V0.filter (G.Adj x)).card ≤ G.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card fun y hy => (SimpleGraph.mem_neighborFinset G x y).2 (Finset.mem_filter.1 hy).2
      have := hreg x; omega)
  let I1 : Finset V := {u2, v2}
  have hI1card : I1.card = 2 := Finset.card_pair huv2
  have hdisj : Disjoint I0 I1 := by
    rw [Finset.disjoint_right]; intro x hx1
    simp only [I1, Finset.mem_insert, Finset.mem_singleton] at hx1
    rcases hx1 with rfl | rfl
    · exact (Finset.mem_sdiff.1 hu2V0).2
    · exact (Finset.mem_sdiff.1 hv2V0).2
  -- `M0` = PM on 8-vertex `G[V0]` (min deg >= 4)
  let F0 := G.induce (V0 : Set V)
  have hF0card : Fintype.card (V0 : Set V) = 8 := by simp [hV0card]
  obtain ⟨M0_sub, hM0_cov⟩ := Matching.perfect_matching_of_deg_sum F0 (by rw [hF0card]; exact ⟨4, rfl⟩)
    (fun a b _ _ => by
      have ha : G.degree a.1 - (Finset.univ \ V0).card ≤ F0.degree a := by convert degree_induce_ge G V0 a.2
      have hb : G.degree b.1 - (Finset.univ \ V0).card ≤ F0.degree b := by convert degree_induce_ge G V0 b.2
      have hdiff : (Finset.univ \ V0).card = 2 := by
        have : Finset.univ \ V0 = I0 := by ext x; simp [V0]
        rw [this, hI0card]
      have := hreg a.1; have := hreg b.1; rw [hF0card]; omega)
  let M0 : Matching G := M0_sub.liftInduce
  have hM0_av : ∀ x ∈ I0, M0.mate x = none := fun x hx => by
    dsimp only [M0, Matching.liftInduce]
    have hx' : x ∉ (V0 : Set V) := by simp [V0, hx]
    rw [dif_neg hx']
  have hM0_V0 : ∀ x ∈ V0, (M0.mate x).isSome := fun x hx => by
    dsimp only [M0, Matching.liftInduce]; simp [hx, hM0_cov ⟨x, hx⟩]
  -- `M1` = PM on 8-vertex `F1 = (G - M0)[V1]` (min deg >= 3, `alpha <= 4` by `alpha_le4_of_two_peel_D6`!)
  let G1 := Matching.without G M0
  let V1 : Finset V := Finset.univ \ I1
  have hV1card : V1.card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I1), Finset.card_univ, hcard, hI1card]
  let F1 := G1.induce (V1 : Set V)
  have hF1card : Fintype.card (V1 : Set V) = 8 := by simp [hV1card]
  obtain ⟨M1_sub, hM1_cov⟩ := Matching.perfect_matching_8 F1 hF1card
    (fun a => by
      have ha : G1.degree a.1 - (Finset.univ \ V1).card ≤ F1.degree a := by convert degree_induce_ge G1 V1 a.2
      have hdiff : (Finset.univ \ V1).card = 2 := by
        have : Finset.univ \ V1 = I1 := by ext x; simp [V1]
        rw [this, hI1card]
      have hG1a : 5 ≤ G1.degree a.1 := by
        cases hm : M0.mate a.1 with
        | none => rw [M0.degree_without_of_none hm, hreg a.1]; omega
        | some w => rw [M0.degree_without_of_some hm, hreg a.1]
      omega)
    (fun ⟨A, hAcard, hAindep⟩ => alpha_le4_of_two_peel_D6 G hcard I0 I1 hdisj hI0card hI1card
      (fun v _ => hreg v) M0 hM0_av (fun v hv => hM0_V0 v (Finset.mem_sdiff.2
        ⟨Finset.mem_univ v, fun h => hv (Finset.mem_union_left _ h)⟩)) A hAcard hAindep)
  let M1 : Matching G1 := M1_sub.liftInduce
  have hM1_av : ∀ x ∈ I1, M1.mate x = none := fun x hx => by
    dsimp only [M1, Matching.liftInduce]
    have hx' : x ∉ (V1 : Set V) := by simp [V1, hx]
    rw [dif_neg hx']
  have hM1_V1 : ∀ x ∈ V1, (M1.mate x).isSome := fun x hx => by
    dsimp only [M1, Matching.liftInduce]; simp [hx, hM1_cov ⟨x, hx⟩]
  let G2 := Matching.without G1 M1
  refine totalColor_of_two_peel G I0 I1 hdisj ?_ ?_ M0 hM0_av M1 hM1_av ?_ (fun x => by rw [hreg x]) ?_ ?_
  · intro a ha b hb; simp only [I0, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact fun h => h.ne rfl
    · exact hnot1
    · exact fun h => hnot1 h.symm
    · exact fun h => h.ne rfl
  · intro a ha b hb; simp only [I1, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact fun h => h.ne rfl
    · exact hnot2
    · exact fun h => hnot2 h.symm
    · exact fun h => h.ne rfl
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      Finset.card_union_of_disjoint hdisj, hI0card, hI1card]
  · intro x hxU
    have hxV0 : x ∈ V0 := Finset.mem_sdiff.2 ⟨Finset.mem_univ x, fun h =>
      (Finset.mem_sdiff.1 hxU).2 (Finset.mem_union_left _ h)⟩
    have hxV1 : x ∈ V1 := Finset.mem_sdiff.2 ⟨Finset.mem_univ x, fun h =>
      (Finset.mem_sdiff.1 hxU).2 (Finset.mem_union_right _ h)⟩
    cases h0 : M0.mate x with
    | none => have := hM0_V0 x hxV0; rw [h0] at this; simp at this
    | some w0 =>
      cases h1 : M1.mate x with
      | none => have := hM1_V1 x hxV1; rw [h1] at this; simp at this
      | some w1 =>
        change G2.degree x ≤ 4
        rw [M1.degree_without_of_some h1, M0.degree_without_of_some h0, hreg x]
  · intro a _ _
    left
    -- EVERY vertex `a` is covered by `M0` (if `a ∉ I0`) OR by `M1` (if `a ∈ I0`, since `I0 ⊆ V1`)!
    by_cases ha0 : a ∈ I0
    · have haV1 : a ∈ V1 := Finset.mem_sdiff.2 ⟨Finset.mem_univ a, Finset.disjoint_left.1 hdisj ha0⟩
      cases h1 : M1.mate a with
      | none => have := hM1_V1 a haV1; rw [h1] at this; simp at this
      | some w1 =>
        change G2.degree a < 6; rw [M1.degree_without_of_some h1]
        have hle : G1.degree a ≤ G.degree a := by convert M0.degree_without_le a
        have := hreg a; omega
    · have haV0 : a ∈ V0 := Finset.mem_sdiff.2 ⟨Finset.mem_univ a, ha0⟩
      cases h0 : M0.mate a with
      | none => have := hM0_V0 a haV0; rw [h0] at this; simp at this
      | some w0 =>
        change G2.degree a < 6
        have hle : G2.degree a ≤ G1.degree a := by convert M1.degree_without_le a
        rw [M0.degree_without_of_some h0, hreg a] at hle; omega

/-- Complete proof for `|V| = 10`, `|L| = 1` (`L = {w0}`, `1 <= deg(w0) <= 5`, `|D6| = 9`). -/
private lemma totalColor_n10_L1 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (hdeg : ∀ v : V, G.degree v ≤ 6)
    (hpos : ∀ v : V, 1 ≤ G.degree v)
    (hL1 : (Finset.univ.filter fun v : V => G.degree v < 6).card = 1) :
    ∃ (cv : V → Fin 8) (ce : G.edgeSet → Fin 8), IsTotalColoring G cv ce := by
  classical
  let L := Finset.univ.filter fun v : V => G.degree v < 6
  let D6 := Finset.univ.filter fun v : V => G.degree v = 6
  have hLD : L.card + D6.card = 10 := by
    have h1 := Matching.card_filter_add_not (Finset.univ : Finset V) (fun v => G.degree v < 6)
    have heq : (Finset.univ : Finset V).filter (fun v => ¬ G.degree v < 6) = D6 := by
      ext v; simp only [D6, Finset.mem_filter, Finset.mem_univ, true_and]; have := hdeg v; omega
    rw [heq, Finset.card_univ, hcard] at h1; exact h1
  have hL1' : L.card = 1 := hL1
  obtain ⟨w0, hw0_eq⟩ := Finset.card_eq_one.1 hL1'
  have hw0L : w0 ∈ L := by rw [hw0_eq]; simp
  have hw0_lt6 : G.degree w0 < 6 := (Finset.mem_filter.1 hw0L).2
  have hother6 : ∀ v : V, v ≠ w0 → G.degree v = 6 := by
    intro v hv; by_contra hne
    have hvL : v ∈ L := Finset.mem_filter.2 ⟨Finset.mem_univ v, by have := hdeg v; omega⟩
    rw [hw0_eq, Finset.mem_singleton] at hvL; exact hv hvL
  have hD9 : D6.card = 9 := by omega
  -- Pick `x0 ∈ D6` non-adjacent to `w0`, and `y0 ∈ D6` adjacent to `w0`!
  have hlt_x0 : (D6.filter (G.Adj w0)).card < D6.card := by
    have hle : (D6.filter (G.Adj w0)).card ≤ G.degree w0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun y hy => (SimpleGraph.mem_neighborFinset G w0 y).2 (Finset.mem_filter.1 hy).2
    omega
  obtain ⟨x0, hx0D, hnot_w0x0⟩ := exists_nonnbr_in G w0 D6 hlt_x0
  have hx0w0 : x0 ≠ w0 := fun h => by have := (Finset.mem_filter.1 hx0D).2; rw [h] at this; omega
  have hpos_w0 : 0 < (G.neighborFinset w0).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hpos w0
  obtain ⟨y0, hy0_nbr⟩ := Finset.card_pos.1 hpos_w0
  rw [SimpleGraph.mem_neighborFinset] at hy0_nbr
  have hy0w0 : y0 ≠ w0 := hy0_nbr.ne.symm
  have hy0x0 : y0 ≠ x0 := fun h => hnot_w0x0 (h ▸ hy0_nbr)
  -- `B := (D6.erase x0).erase y0` has size 7 and MUST contain a non-edge `I0 = {u1, v1}`
  -- (if `B = K7`, every `b ∈ B` has all 6 neighbors in `B`, so `x0` has deg <= 2 < 6!)
  let B := (D6.erase x0).erase y0
  have hy0D : y0 ∈ D6 := Finset.mem_filter.2 ⟨Finset.mem_univ y0, hother6 y0 hy0w0⟩
  have hBcard : B.card = 7 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hy0x0, hy0D⟩),
      Finset.card_erase_of_mem hx0D, hD9]
  have hex_I0 : ∃ u1 ∈ B, ∃ v1 ∈ B, u1 ≠ v1 ∧ ¬ G.Adj u1 v1 := by
    by_contra hclqB
    -- Every `b ∈ B` is adjacent to all 6 other vertices of `B`, hence has NO neighbor outside `B`!
    have hnot_x0B : ∀ b ∈ B, ¬ G.Adj x0 b := by
      intro b hbB hx0b
      have hsub : insert x0 (B.erase b) ⊆ G.neighborFinset b := by
        intro z hz; rw [SimpleGraph.mem_neighborFinset]
        rcases Finset.mem_insert.1 hz with rfl | hzB
        · exact hx0b.symm
        · have hzb : z ≠ b := (Finset.mem_erase.1 hzB).1
          have hzB' : z ∈ B := (Finset.mem_erase.1 hzB).2
          by_contra hnot; exact hclqB ⟨b, hbB, z, hzB', hzb.symm, hnot⟩
      have hx0_notB : x0 ∉ B.erase b := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).2).1 rfl
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hx0_notB, Finset.card_erase_of_mem hbB, hBcard,
        SimpleGraph.card_neighborFinset_eq_degree,
        (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hbB).2).2).2] at hle
      omega
    have hsub_x0 : G.neighborFinset x0 ⊆ {y0} := by
      intro z hz; rw [SimpleGraph.mem_neighborFinset] at hz
      by_cases hzw : z = w0
      · subst hzw; exact absurd hz.symm hnot_w0x0
      · by_cases hzy : z = y0
        · simp [hzy]
        · have hzB : z ∈ B := Finset.mem_erase.2 ⟨hzy, Finset.mem_erase.2
            ⟨hz.ne.symm, Finset.mem_filter.2 ⟨Finset.mem_univ z, hother6 z hzw⟩⟩⟩
          exact absurd hz (hnot_x0B z hzB)
    have hle := Finset.card_le_card hsub_x0
    rw [SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.1 hx0D).2,
      Finset.card_singleton] at hle
    omega
  obtain ⟨u1, hu1B, v1, hv1B, huv1, hnot1⟩ := hex_I0
  let I0 : Finset V := {u1, v1}
  let I1 : Finset V := {w0, x0}
  have hI0card : I0.card = 2 := Finset.card_pair huv1
  have hI1card : I1.card = 2 := Finset.card_pair hx0w0.symm
  have hdisj : Disjoint I0 I1 := by
    rw [Finset.disjoint_left]; intro z hz0 hz1
    simp only [I0, I1, Finset.mem_insert, Finset.mem_singleton] at hz0 hz1
    have hzB : z ∈ B := by rcases hz0 with rfl | rfl <;> assumption
    have hzx0 : z ≠ x0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hzB).2).1
    have hz6 : G.degree z = 6 := (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hzB).2).2).2
    rcases hz1 with rfl | rfl
    · omega
    · exact hzx0 rfl
  -- `M0` = PM on 8-vertex `G[V0]` (`w0` has neighbor `y0 ∈ V0`, all other 7 vertices have deg >= 4!) -> `pm8_one_low`!
  let V0 : Finset V := Finset.univ \ I0
  have hV0card : V0.card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I0), Finset.card_univ, hcard, hI0card]
  have hw0V0 : w0 ∈ V0 := Finset.mem_sdiff.2 ⟨Finset.mem_univ w0,
    Finset.disjoint_right.1 hdisj (by simp [I1])⟩
  have hy0V0 : y0 ∈ V0 := by
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ y0, fun hy0I0 => ?_⟩
    simp only [I0, Finset.mem_insert, Finset.mem_singleton] at hy0I0
    rcases hy0I0 with rfl | rfl
    · exact (Finset.mem_erase.1 hu1B).1 rfl
    · exact (Finset.mem_erase.1 hv1B).1 rfl
  let F0 := G.induce (V0 : Set V)
  have hF0card : Fintype.card (V0 : Set V) = 8 := by simp [hV0card]
  obtain ⟨M0_sub, hM0_cov⟩ := Matching.pm8_one_low F0 hF0card ⟨w0, hw0V0⟩
    (by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.2 ⟨⟨y0, hy0V0⟩, (SimpleGraph.mem_neighborFinset F0 ⟨w0, hw0V0⟩ ⟨y0, hy0V0⟩).2 hy0_nbr⟩)
    (fun a ha => by
      have ha_ne : a.1 ≠ w0 := fun h => ha (Subtype.ext h)
      have hge : G.degree a.1 - (Finset.univ \ V0).card ≤ F0.degree a := by convert degree_induce_ge G V0 a.2
      have hdiff : (Finset.univ \ V0).card = 2 := by
        have : Finset.univ \ V0 = I0 := by ext x; simp [V0]
        rw [this, hI0card]
      have := hother6 a.1 ha_ne; omega)
  let M0 : Matching G := M0_sub.liftInduce
  have hM0_av : ∀ x ∈ I0, M0.mate x = none := fun x hx => by
    dsimp only [M0, Matching.liftInduce]
    have hx' : x ∉ (V0 : Set V) := by simp [V0, hx]
    rw [dif_neg hx']
  have hM0_V0 : ∀ x ∈ V0, (M0.mate x).isSome := fun x hx => by
    dsimp only [M0, Matching.liftInduce]; simp [hx, hM0_cov ⟨x, hx⟩]
  -- `M1` = PM on 8-vertex `F1 = (G - M0)[V1]` (every vertex in `V1` is in `D6`!) -> `perfect_matching_8` + `alpha_le4_of_two_peel_D6`!
  let G1 := Matching.without G M0
  let V1 : Finset V := Finset.univ \ I1
  have hV1card : V1.card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I1), Finset.card_univ, hcard, hI1card]
  have hV1_deg6 : ∀ v ∉ I1, G.degree v = 6 := fun v hv =>
    hother6 v (fun h => hv (by simp [I1, h]))
  let F1 := G1.induce (V1 : Set V)
  have hF1card : Fintype.card (V1 : Set V) = 8 := by simp [hV1card]
  obtain ⟨M1_sub, hM1_cov⟩ := Matching.perfect_matching_8 F1 hF1card
    (fun a => by
      have ha : G1.degree a.1 - (Finset.univ \ V1).card ≤ F1.degree a := by convert degree_induce_ge G1 V1 a.2
      have hdiff : (Finset.univ \ V1).card = 2 := by
        have : Finset.univ \ V1 = I1 := by ext x; simp [V1]
        rw [this, hI1card]
      have hda6 : G.degree a.1 = 6 := hV1_deg6 a.1 (Finset.mem_sdiff.1 a.2).2
      have hG1a : 5 ≤ G1.degree a.1 := by
        cases hm : M0.mate a.1 with
        | none => rw [M0.degree_without_of_none hm, hda6]; omega
        | some w => rw [M0.degree_without_of_some hm, hda6]
      omega)
    (fun ⟨A, hAcard, hAindep⟩ => alpha_le4_of_two_peel_D6 G hcard I0 I1 hdisj hI0card hI1card
      hV1_deg6 M0 hM0_av (fun v hv => hM0_V0 v (Finset.mem_sdiff.2
        ⟨Finset.mem_univ v, fun h => hv (Finset.mem_union_left _ h)⟩)) A hAcard hAindep)
  let M1 : Matching G1 := M1_sub.liftInduce
  have hM1_av : ∀ x ∈ I1, M1.mate x = none := fun x hx => by
    dsimp only [M1, Matching.liftInduce]
    have hx' : x ∉ (V1 : Set V) := by simp [V1, hx]
    rw [dif_neg hx']
  have hM1_V1 : ∀ x ∈ V1, (M1.mate x).isSome := fun x hx => by
    dsimp only [M1, Matching.liftInduce]; simp [hx, hM1_cov ⟨x, hx⟩]
  let G2 := Matching.without G1 M1
  refine totalColor_of_two_peel G I0 I1 hdisj ?_ ?_ M0 hM0_av M1 hM1_av ?_ hdeg ?_ ?_
  · intro a ha b hb; simp only [I0, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact fun h => h.ne rfl
    · exact hnot1
    · exact fun h => hnot1 h.symm
    · exact fun h => h.ne rfl
  · intro a ha b hb; simp only [I1, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact fun h => h.ne rfl
    · exact hnot_w0x0
    · exact fun h => hnot_w0x0 h.symm
    · exact fun h => h.ne rfl
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      Finset.card_union_of_disjoint hdisj, hI0card, hI1card]
  · intro x hxU
    have hxV0 : x ∈ V0 := Finset.mem_sdiff.2 ⟨Finset.mem_univ x, fun h =>
      (Finset.mem_sdiff.1 hxU).2 (Finset.mem_union_left _ h)⟩
    have hxV1 : x ∈ V1 := Finset.mem_sdiff.2 ⟨Finset.mem_univ x, fun h =>
      (Finset.mem_sdiff.1 hxU).2 (Finset.mem_union_right _ h)⟩
    cases h0 : M0.mate x with
    | none => have := hM0_V0 x hxV0; rw [h0] at this; simp at this
    | some w0' =>
      cases h1 : M1.mate x with
      | none => have := hM1_V1 x hxV1; rw [h1] at this; simp at this
      | some w1' =>
        change G2.degree x ≤ 4
        rw [M1.degree_without_of_some h1, M0.degree_without_of_some h0]
        have := hdeg x; omega
  · intro a _ _
    left
    by_cases ha0 : a ∈ I0
    · have haV1 : a ∈ V1 := Finset.mem_sdiff.2 ⟨Finset.mem_univ a, Finset.disjoint_left.1 hdisj ha0⟩
      cases h1 : M1.mate a with
      | none => have := hM1_V1 a haV1; rw [h1] at this; simp at this
      | some w1' =>
        change G2.degree a < 6; rw [M1.degree_without_of_some h1]
        have hle : G1.degree a ≤ G.degree a := by convert M0.degree_without_le a
        have := hdeg a; omega
    · have haV0 : a ∈ V0 := Finset.mem_sdiff.2 ⟨Finset.mem_univ a, ha0⟩
      cases h0 : M0.mate a with
      | none => have := hM0_V0 a haV0; rw [h0] at this; simp at this
      | some w0' =>
        change G2.degree a < 6
        have hle : G2.degree a ≤ G1.degree a := by convert M1.degree_without_le a
        rw [M0.degree_without_of_some h0] at hle; have := hdeg a; omega

/-- Shared `K_{3, 4}` structural lemma for `n = 10`, `|L| ∈ {2, 3}`:
    if `A ⊆ V \ I1` (`|A| = 4`, every `a ∈ A` has `G.degree a = 6` and is covered by `M0`)
    is independent in `F1 = (G - M0)[V \ I1]` with all `F1`-neighbors inside `T` (`|T| <= 3`),
    then EVERY `a ∈ A` is adjacent in `G` to BOTH vertices of `I1`, adjacent in `F1` to ALL 3
    vertices of `T`, and has its `M0`-mate inside `A`. -/
private lemma noK34_structure {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10)
    (I1 : Finset V) (hI1 : I1.card = 2)
    (M0 : Matching G)
    (A T : Finset ((Finset.univ \ I1 : Finset V) : Set V))
    (hAcard : A.card = 4) (hTle : T.card ≤ 3)
    (hAdeg6 : ∀ a ∈ A, G.degree a.1 = 6)
    (hAM0 : ∀ a ∈ A, (M0.mate a.1).isSome)
    (_hAindep : ∀ a ∈ A, ∀ b ∈ A, ¬ ((Matching.without G M0).induce ((Finset.univ \ I1 : Finset V) : Set V)).Adj a b)
    (hAT : ∀ a ∈ A, ∀ x, ((Matching.without G M0).induce ((Finset.univ \ I1 : Finset V) : Set V)).Adj a x → x ∈ T) :
    (∀ a ∈ A, ∀ w ∈ I1, G.Adj a.1 w) ∧
    (∀ a ∈ A, ∀ t ∈ T, (Matching.without G M0).Adj a.1 t.1) ∧
    (T.card = 3) ∧
    (∀ a ∈ A, ∃ b ∈ A, M0.mate a.1 = some b.1) ∧
    (∀ a ∈ A, ∀ x : V, G.Adj a.1 x → x ∈ I1 ∨ x ∈ T.image Subtype.val ∨ x ∈ A.image Subtype.val) := by
  classical
  let V1 : Finset V := Finset.univ \ I1
  let G1 := Matching.without G M0
  let F1 := G1.induce (V1 : Set V)
  let TV : Finset V := T.image Subtype.val
  let AV : Finset V := A.image Subtype.val
  have hV1card : V1.card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I1), Finset.card_univ, hcard, hI1]
  have hF1card : Fintype.card (V1 : Set V) = 8 := by simp [hV1card]
  have hTVcard : TV.card = T.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hAVcard : AV.card = 4 := by rw [Finset.card_image_of_injective _ Subtype.val_injective, hAcard]
  have hdeg_tight : ∀ a ∈ A,
      (∀ w ∈ I1, G.Adj a.1 w) ∧
      (∀ t ∈ T, G1.Adj a.1 t.1) ∧
      T.card = 3 ∧
      (∃ b, M0.mate a.1 = some b ∧ b ∉ I1 ∧ b ∉ TV) := by
    intro a ha
    have hma_some := hAM0 a ha
    cases hma : M0.mate a.1 with
    | none => rw [hma] at hma_some; simp at hma_some
    | some b =>
      have hG1sub : G1.neighborFinset a.1 ⊆ TV ∪ I1 := by
        intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
        by_cases hxI1 : x ∈ I1
        · exact Finset.mem_union_right _ hxI1
        · have hxV1 : x ∈ V1 := Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxI1⟩
          exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨x, hxV1⟩, hAT a ha ⟨x, hxV1⟩ hx, rfl⟩)
      have hdisj_TI : Disjoint TV I1 := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨⟨x', hx'⟩, _, rfl⟩ := Finset.mem_image.1 hx1
        exact (Finset.mem_sdiff.1 hx').2 hx2
      have hG1deg5 : G1.degree a.1 = 5 := by rw [M0.degree_without_of_some hma, hAdeg6 a ha]
      have hcard_union : (TV ∪ I1).card = T.card + 2 := by
        rw [Finset.card_union_of_disjoint hdisj_TI, hTVcard, hI1]
      have hT3 : T.card = 3 := by
        have hle := Finset.card_le_card hG1sub
        rw [SimpleGraph.card_neighborFinset_eq_degree, hG1deg5, hcard_union] at hle; omega
      have hG1eq : G1.neighborFinset a.1 = TV ∪ I1 :=
        Finset.eq_of_subset_of_card_le hG1sub (by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hG1deg5, hcard_union, hT3])
      have haI1 : ∀ w ∈ I1, G.Adj a.1 w := fun w hw =>
        ((SimpleGraph.mem_neighborFinset G1 a.1 w).1 (hG1eq ▸ Finset.mem_union_right _ hw)).1
      have haT : ∀ t ∈ T, G1.Adj a.1 t.1 := fun t ht =>
        (SimpleGraph.mem_neighborFinset G1 a.1 t.1).1
          (hG1eq ▸ Finset.mem_union_left _ (Finset.mem_image.2 ⟨t, ht, rfl⟩))
      have hb_not : b ∉ TV ∪ I1 := fun hb_in =>
        ((SimpleGraph.mem_neighborFinset G1 a.1 b).1 (hG1eq ▸ hb_in)).2 hma
      exact ⟨haI1, haT, hT3, b, rfl, fun h => hb_not (Finset.mem_union_right _ h),
        fun h => hb_not (Finset.mem_union_left _ h)⟩
  obtain ⟨a0, ha0⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
  have hT3 : T.card = 3 := (hdeg_tight a0 ha0).2.2.1
  -- `A` and `T` are disjoint (since every `a ∈ A` is adj in `F1` to every `t ∈ T`, and `A` is indep in `F1`)
  have hdisj_AT : Disjoint A T := by
    rw [Finset.disjoint_left]; intro a haA haT
    exact ((hdeg_tight a haA).2.1 a haT).1.ne rfl
  -- So `(Finset.univ \ (A ∪ T))` in `V1` has size `8 - (4 + 3) = 1`!
  have hrem1 : (Finset.univ \ (A ∪ T)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hF1card,
      Finset.card_union_of_disjoint hdisj_AT, hAcard, hT3]
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.1 hrem1
  -- For every `a ∈ A`, its `M0`-mate lies in `AV ∪ {r.1}`!
  -- If some `a* ∈ A` has `M0.mate a*.1 = some r.1`, then the remaining 3 vertices `AV.erase a*.1`
  -- are matched internally by `M0`, contradicting `Even 3`!
  have hmate_in_A : ∀ a ∈ A, ∃ b ∈ A, M0.mate a.1 = some b.1 := by
    intro a ha
    obtain ⟨b, hmb, hbI1, hbTV⟩ := (hdeg_tight a ha).2.2.2
    have hbV1 : b ∈ V1 := Finset.mem_sdiff.2 ⟨Finset.mem_univ b, hbI1⟩
    by_cases hbA : (⟨b, hbV1⟩ : (V1 : Set V)) ∈ A
    · exact ⟨⟨b, hbV1⟩, hbA, hmb⟩
    · -- Then `⟨b, hbV1⟩ = r`, so `M0.mate a.1 = some r.1`!
      have hb_notT : (⟨b, hbV1⟩ : (V1 : Set V)) ∉ T := fun h =>
        hbTV (Finset.mem_image.2 ⟨⟨b, hbV1⟩, h, rfl⟩)
      have hbr : (⟨b, hbV1⟩ : (V1 : Set V)) = r := by
        have hmem : (⟨b, hbV1⟩ : (V1 : Set V)) ∈ Finset.univ \ (A ∪ T) :=
          Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => (Finset.mem_union.1 h).elim hbA hb_notT⟩
        rw [hr_eq, Finset.mem_singleton] at hmem; exact hmem
      have hmar : M0.mate a.1 = some r.1 := by rw [← hbr]; exact hmb
      -- Every other `x ∈ AV.erase a.1` must have its `M0`-mate inside `AV.erase a.1`!
      let AV3 := AV.erase a.1
      have hAV3card : AV3.card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_image.2 ⟨a, ha, rfl⟩), hAVcard]
      have hclosed3 : ∀ x ∈ AV3, ∃ y ∈ AV3, M0.mate x = some y := by
        intro x hx
        have hxa : x ≠ a.1 := (Finset.mem_erase.1 hx).1
        obtain ⟨x', hx'A, rfl⟩ := Finset.mem_image.1 (Finset.mem_erase.1 hx).2
        obtain ⟨y, hmy, hyI1, hyTV⟩ := (hdeg_tight x' hx'A).2.2.2
        have hyV1 : y ∈ V1 := Finset.mem_sdiff.2 ⟨Finset.mem_univ y, hyI1⟩
        have hy_notT : (⟨y, hyV1⟩ : (V1 : Set V)) ∉ T := fun h =>
          hyTV (Finset.mem_image.2 ⟨⟨y, hyV1⟩, h, rfl⟩)
        have hy_ne_r : (⟨y, hyV1⟩ : (V1 : Set V)) ≠ r := fun h => by
          have hyr : y = r.1 := congrArg Subtype.val h
          exact hxa (M0.mate_inj hmy (hyr ▸ hmar))
        have hyA : (⟨y, hyV1⟩ : (V1 : Set V)) ∈ A := by
          by_contra hnot
          have hmem : (⟨y, hyV1⟩ : (V1 : Set V)) ∈ Finset.univ \ (A ∪ T) :=
            Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => (Finset.mem_union.1 h).elim hnot hy_notT⟩
          rw [hr_eq, Finset.mem_singleton] at hmem; exact hy_ne_r hmem
        have hya : y ≠ a.1 := fun h => by
          have := M0.symm x'.1 y hmy; rw [h, hmar] at this
          have hx'r : x'.1 = r.1 := Option.some.inj this.symm
          have hrA : r ∈ A := by
            have : r = x' := Subtype.ext hx'r.symm
            rwa [this]
          have hr_in : r ∈ Finset.univ \ (A ∪ T) := by rw [hr_eq]; simp
          exact (Finset.mem_sdiff.1 hr_in).2 (Finset.mem_union_left _ hrA)
        exact ⟨y, Finset.mem_erase.2 ⟨hya, Finset.mem_image.2 ⟨⟨y, hyV1⟩, hyA, rfl⟩⟩, hmy⟩
      let M3 : Matching G :=
        { mate := fun x => if x ∈ AV3 then M0.mate x else none
          symm := fun x y h => by
            by_cases hx : x ∈ AV3
            · rw [if_pos hx] at h
              obtain ⟨y', hy'3, hmy'⟩ := hclosed3 x hx
              have hyy' : y = y' := Option.some.inj (h.symm.trans hmy')
              rw [if_pos (hyy' ▸ hy'3)]; exact M0.symm x y h
            · rw [if_neg hx] at h; cases h
          adj := fun x y h => by
            by_cases hx : x ∈ AV3
            · rw [if_pos hx] at h; exact M0.adj x y h
            · rw [if_neg hx] at h; cases h }
      have hcov3 : M3.coveredFinset = AV3 := by
        ext x; simp only [Matching.coveredFinset, M3, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hx : x ∈ AV3
        · obtain ⟨y, _, hmy⟩ := hclosed3 x hx; simp [hx, hmy]
        · simp [hx]
      rcases M3.covered_card_even with ⟨k, hk⟩
      rw [hcov3, hAV3card] at hk; omega
  refine ⟨fun a ha => (hdeg_tight a ha).1, fun a ha => (hdeg_tight a ha).2.1, hT3, hmate_in_A, ?_⟩
  intro a ha x hax
  by_cases hxI1 : x ∈ I1
  · exact Or.inl hxI1
  · by_cases hmx : M0.mate a.1 = some x
    · obtain ⟨b, hbA, hmb⟩ := hmate_in_A a ha
      have hxb : x = b.1 := Option.some.inj (hmx.symm.trans hmb)
      exact Or.inr (Or.inr (hxb ▸ Finset.mem_image.2 ⟨b, hbA, rfl⟩))
    · have hxV1 : x ∈ V1 := Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxI1⟩
      have hG1ax : G1.Adj a.1 x := ⟨hax, hmx⟩
      exact Or.inr (Or.inl (Finset.mem_image.2 ⟨⟨x, hxV1⟩, hAT a ha ⟨x, hxV1⟩ hG1ax, rfl⟩))

/-- Extend a matching on `G[V0]` (`|V0| = 8`) covering `V0 \ K` to a perfect matching on `V0`
    avoiding `I0 = univ \ V0`, whenever `K ⊆ V0` is a clique in `G`. -/
private lemma pm_on_V0_of_cover_complement {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10)
    (I0 K : Finset V) (hI0card : I0.card = 2) (hdisj : Disjoint I0 K)
    (hclq : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v)
    (M_sub : Matching (G.induce ((Finset.univ \ I0 : Finset V) : Set V)))
    (hcov : ∀ x : ((Finset.univ \ I0 : Finset V) : Set V), x.1 ∉ K → (M_sub.mate x).isSome) :
    ∃ M0 : Matching G,
      (∀ v ∈ I0, M0.mate v = none) ∧
      (∀ v ∈ Finset.univ \ I0, (M0.mate v).isSome) := by
  classical
  let V0 : Finset V := Finset.univ \ I0
  have hV0card : V0.card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I0), Finset.card_univ, hcard, hI0card]
  let M_init : Matching G := M_sub.liftInduce
  have hav_init : ∀ x ∈ I0, M_init.mate x = none := fun x hx => by
    dsimp only [M_init, Matching.liftInduce]
    have hx' : x ∉ (V0 : Set V) := by simp [V0, hx]
    rw [dif_neg hx']
  have hcov_comp : ∀ x ∈ V0, x ∉ K → (M_init.mate x).isSome := fun x hx hxK => by
    dsimp only [M_init, Matching.liftInduce]
    have hx' : x ∈ ((Finset.univ \ I0 : Finset V) : Set V) := hx
    rw [dif_pos hx']; simpa using hcov ⟨x, hx'⟩ hxK
  -- Uncovered vertices of `K` equal uncovered vertices of `V0`, whose cardinality is `8 - |covered|` (even!)
  have hunc_eq : K.filter (fun v => M_init.mate v = none) = V0.filter (fun v => M_init.mate v = none) := by
    ext v; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hvK, hmn⟩
      exact ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ v, Finset.disjoint_right.1 hdisj hvK⟩, hmn⟩
    · rintro ⟨hvV0, hmn⟩
      refine ⟨?_, hmn⟩
      by_contra hvK
      have := hcov_comp v hvV0 hvK; rw [hmn] at this; simp at this
  have hcov_eq : V0.filter (fun v => (M_init.mate v).isSome) = M_init.coveredFinset := by
    ext v; simp only [Matching.coveredFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ v, fun hvI => ?_⟩, h⟩
      rw [hav_init v hvI] at h; simp at h
  have hsum := Matching.card_filter_add_not V0 (fun v => (M_init.mate v).isSome)
  have hnot_eq : V0.filter (fun v => ¬ (M_init.mate v).isSome) = V0.filter (fun v => M_init.mate v = none) := by
    ext v; simp
  rw [hcov_eq, hnot_eq, ← hunc_eq, hV0card] at hsum
  rcases M_init.covered_card_even with ⟨r, hr⟩
  have heven : Even (K.filter fun v => M_init.mate v = none).card := ⟨4 - r, by omega⟩
  obtain ⟨M0, hav0, hext0, hcovK0⟩ := extend_matching_on_clique I0 K hdisj hclq M_init hav_init heven
  refine ⟨M0, hav0, fun v hvV0 => ?_⟩
  by_cases hvK : v ∈ K
  · exact hcovK0 v hvK
  · exact hext0 v (hcov_comp v hvV0 hvK)

/-- `K_{3, 4}` impossibility for `n = 10`, `|L| = 2`. -/
private lemma n10_L2_noK34 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (_hdeg : ∀ v : V, G.degree v ≤ 6)
    {w1 w2 u1 v1 d2 : V}
    (hw12 : w1 ≠ w2) (hu1v1 : u1 ≠ v1) (hnot_u1v1 : ¬ G.Adj u1 v1)
    (hw1_lt6 : G.degree w1 < 6) (hw2_lt6 : G.degree w2 < 6)
    (hw1_le_w2 : G.degree w1 ≤ G.degree w2) (hw12_adj : G.Adj w1 w2)
    (hother6 : ∀ v : V, v ≠ w1 → v ≠ w2 → G.degree v = 6)
    (hd2_not_I0 : d2 ≠ u1 ∧ d2 ≠ v1) (hd2_not_L : d2 ≠ w1 ∧ d2 ≠ w2)
    (hu1_not_L : u1 ≠ w1 ∧ u1 ≠ w2) (hv1_not_L : v1 ≠ w1 ∧ v1 ≠ w2)
    (hnot_w1d2 : ¬ G.Adj w1 d2)
    (M0 : Matching G)
    (hM0_av : ∀ x ∈ ({u1, v1} : Finset V), M0.mate x = none)
    (hM0_V0 : ∀ x ∈ (Finset.univ \ ({u1, v1} : Finset V)), (M0.mate x).isSome)
    (A T : Finset ((Finset.univ \ ({w1, d2} : Finset V) : Finset V) : Set V))
    (hAsub : ∀ a ∈ A, a.1 ≠ u1 ∧ a.1 ≠ v1 ∧ a.1 ≠ w1 ∧ a.1 ≠ w2 ∧ a.1 ≠ d2)
    (hAcard : A.card = 4) (hTle : T.card ≤ 3)
    (hAindep : ∀ a ∈ A, ∀ b ∈ A,
      ¬ ((Matching.without G M0).induce ((Finset.univ \ ({w1, d2} : Finset V) : Finset V) : Set V)).Adj a b)
    (hAT : ∀ a ∈ A, ∀ x,
      ((Matching.without G M0).induce ((Finset.univ \ ({w1, d2} : Finset V) : Finset V) : Set V)).Adj a x → x ∈ T) :
    False := by
  classical
  let I0 : Finset V := {u1, v1}
  let I1 : Finset V := {w1, d2}
  let V0 : Finset V := Finset.univ \ I0
  let V1 : Finset V := Finset.univ \ I1
  let G1 := Matching.without G M0
  let AV : Finset V := A.image Subtype.val
  let TV : Finset V := T.image Subtype.val
  have hI1card : I1.card = 2 := Finset.card_pair hd2_not_L.1.symm
  have hAVcard : AV.card = 4 := by rw [Finset.card_image_of_injective _ Subtype.val_injective, hAcard]
  have hAdeg6 : ∀ a ∈ A, G.degree a.1 = 6 := fun a ha =>
    hother6 a.1 (hAsub a ha).2.2.1 (hAsub a ha).2.2.2.1
  have hAM0 : ∀ a ∈ A, (M0.mate a.1).isSome := fun a ha =>
    hM0_V0 a.1 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, by
      simp [(hAsub a ha).1, (hAsub a ha).2.1]⟩)
  obtain ⟨hAI1, hAT_adj, hT3, hAmate, hAnbr⟩ :=
    noK34_structure G hcard I1 hI1card M0 A T hAcard hTle hAdeg6 hAM0 hAindep hAT
  have hTVcard : TV.card = 3 := by rw [Finset.card_image_of_injective _ Subtype.val_injective, hT3]
  have hAV_not_u1 : u1 ∉ AV := fun h => by
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.1 h; exact (hAsub a ha).1 heq
  have hAV_not_v1 : v1 ∉ AV := fun h => by
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.1 h; exact (hAsub a ha).2.1 heq
  have hAV_not_w1 : w1 ∉ AV := fun h => by
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.1 h; exact (hAsub a ha).2.2.1 heq
  have hAV_not_w2 : w2 ∉ AV := fun h => by
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.1 h; exact (hAsub a ha).2.2.2.1 heq
  have hAV_not_d2 : d2 ∉ AV := fun h => by
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.1 h; exact (hAsub a ha).2.2.2.2 heq
  -- Step 1: `w1` is adjacent to all 4 of `AV` plus `w2`, so `deg(w1) = 5` and `N(w1) = AV ∪ {w2}`!
  have hw1_sub : insert w2 AV ⊆ G.neighborFinset w1 := by
    intro x hx; rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_insert.1 hx with rfl | hxAV
    · exact hw12_adj
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hxAV
      exact (hAI1 a ha w1 (by simp [I1])).symm
  have hw1_card5 : (insert w2 AV).card = 5 := by rw [Finset.card_insert_of_notMem hAV_not_w2, hAVcard]
  have hw1_deg5 : G.degree w1 = 5 := by
    have hle := Finset.card_le_card hw1_sub
    rw [hw1_card5, SimpleGraph.card_neighborFinset_eq_degree] at hle; omega
  have hw1_nbr_eq : G.neighborFinset w1 = insert w2 AV :=
    (Finset.eq_of_subset_of_card_le hw1_sub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hw1_deg5, hw1_card5])).symm
  have hnot_w1u1 : ¬ G.Adj w1 u1 := fun h => by
    have hm : u1 ∈ insert w2 AV := hw1_nbr_eq ▸ (SimpleGraph.mem_neighborFinset G w1 u1).2 h
    rcases Finset.mem_insert.1 hm with h1 | h2
    · exact hu1_not_L.2 h1
    · exact hAV_not_u1 h2
  have hnot_w1v1 : ¬ G.Adj w1 v1 := fun h => by
    have hm : v1 ∈ insert w2 AV := hw1_nbr_eq ▸ (SimpleGraph.mem_neighborFinset G w1 v1).2 h
    rcases Finset.mem_insert.1 hm with h1 | h2
    · exact hv1_not_L.2 h1
    · exact hAV_not_v1 h2
  have hw2_deg5 : G.degree w2 = 5 := by omega
  -- Step 2: `M0.mate w1 = some w2`!
  have hm_w1w2 : M0.mate w1 = some w2 := by
    have hcov_w1 := hM0_V0 w1 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, by
      simp [hu1_not_L.1.symm, hv1_not_L.1.symm]⟩)
    cases hm : M0.mate w1 with
    | none => rw [hm] at hcov_w1; simp at hcov_w1
    | some y =>
      have hy_nbr : y ∈ insert w2 AV := hw1_nbr_eq ▸ (SimpleGraph.mem_neighborFinset G w1 y).2 (M0.adj w1 y hm)
      rcases Finset.mem_insert.1 hy_nbr with rfl | hyAV
      · rfl
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hyAV
        obtain ⟨b, hb, hmb⟩ := hAmate a ha
        have hbw1 : b.1 = w1 := Option.some.inj (hmb.symm.trans (M0.symm w1 a.1 hm))
        exact False.elim ((hAsub b hb).2.2.1 hbw1)
  -- Step 3: Let `s5` be the unique 10th vertex `univ \ (AV ∪ {u1, v1, w1, w2, d2})`.
  let known : Finset V := {u1, v1, w1, w2, d2}
  have hknown5 : known.card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hu1v1, hu1_not_L.1, hu1_not_L.2, hd2_not_I0.1.symm]),
      Finset.card_insert_of_notMem (by simp [hv1_not_L.1, hv1_not_L.2, hd2_not_I0.2.symm]),
      Finset.card_insert_of_notMem (by simp [hw12, hd2_not_L.1.symm]),
      Finset.card_insert_of_notMem (by simp [hd2_not_L.2.symm]), Finset.card_singleton]
  have hdisj_AVk : Disjoint AV known := by
    rw [Finset.disjoint_right]; intro x hx
    simp only [known, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hAV_not_u1
    · exact hAV_not_v1
    · exact hAV_not_w1
    · exact hAV_not_w2
    · exact hAV_not_d2
  have hrem1 : (Finset.univ \ (AV ∪ known)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      Finset.card_union_of_disjoint hdisj_AVk, hAVcard, hknown5]
  obtain ⟨s5, hs5_eq⟩ := Finset.card_eq_one.1 hrem1
  have hs5_not : s5 ∉ AV ∪ known := (Finset.mem_sdiff.1 (hs5_eq ▸ Finset.mem_singleton_self s5)).2
  have hs5_not_AV : s5 ∉ AV := fun h => hs5_not (Finset.mem_union_left _ h)
  have hs5_not_k : s5 ∉ known := fun h => hs5_not (Finset.mem_union_right _ h)
  have hs5_u1 : s5 ≠ u1 := fun h => hs5_not_k (by simp [known, h])
  have hs5_v1 : s5 ≠ v1 := fun h => hs5_not_k (by simp [known, h])
  have hs5_w1 : s5 ≠ w1 := fun h => hs5_not_k (by simp [known, h])
  have hs5_w2 : s5 ≠ w2 := fun h => hs5_not_k (by simp [known, h])
  have hs5_d2 : s5 ≠ d2 := fun h => hs5_not_k (by simp [known, h])
  have hs5_deg6 : G.degree s5 = 6 := hother6 s5 hs5_w1 hs5_w2
  have hd2_deg6 : G.degree d2 = 6 := hother6 d2 hd2_not_L.1 hd2_not_L.2
  have hu1_deg6 : G.degree u1 = 6 := hother6 u1 hu1_not_L.1 hu1_not_L.2
  have hv1_deg6 : G.degree v1 = 6 := hother6 v1 hv1_not_L.1 hv1_not_L.2
  -- Step 4: `M0.mate s5 = some d2` (so `G.Adj s5 d2`)!
  have hm_s5d2 : M0.mate s5 = some d2 := by
    have hcov_s5 := hM0_V0 s5 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, by simp [hs5_u1, hs5_v1]⟩)
    cases hm : M0.mate s5 with
    | none => rw [hm] at hcov_s5; simp at hcov_s5
    | some y =>
      by_cases hy : y = d2
      · rw [hy]
      · exfalso
        have hys5 : y ≠ s5 := (M0.ne_of_mate hm).symm
        have hy_in : y ∈ AV ∪ known := by
          by_contra hnot
          have hmem : y ∈ Finset.univ \ (AV ∪ known) := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnot⟩
          rw [hs5_eq, Finset.mem_singleton] at hmem; exact hys5 hmem
        rcases Finset.mem_union.1 hy_in with hyAV | hyk
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hyAV
          obtain ⟨b, hb, hmb⟩ := hAmate a ha
          have hbs5 : b.1 = s5 := Option.some.inj (hmb.symm.trans (M0.symm s5 a.1 hm))
          exact hs5_not_AV (hbs5 ▸ Finset.mem_image.2 ⟨b, hb, rfl⟩)
        · simp only [known, Finset.mem_insert, Finset.mem_singleton] at hyk
          rcases hyk with hy_eq | hy_eq | hy_eq | hy_eq | hy_eq
          · rw [hy_eq] at hm
            have := M0.symm s5 u1 hm; rw [hM0_av u1 (by simp)] at this; cases this
          · rw [hy_eq] at hm
            have := M0.symm s5 v1 hm; rw [hM0_av v1 (by simp)] at this; cases this
          · rw [hy_eq] at hm
            have := M0.symm s5 w1 hm; rw [hm_w1w2] at this; exact hs5_w2 (Option.some.inj this.symm)
          · rw [hy_eq] at hm
            have := M0.symm s5 w2 hm; rw [M0.symm w1 w2 hm_w1w2] at this; exact hs5_w1 (Option.some.inj this.symm)
          · exact hy hy_eq
  have hadj_s5d2 : G.Adj s5 d2 := M0.adj s5 d2 hm_s5d2
  -- Helper: any `x ∉ I1 ∪ TV ∪ AV` has ZERO neighbors in `AV`!
  have hno_nbr_AV : ∀ x : V, x ∉ I1 → x ∉ TV → x ∉ AV → ∀ a ∈ AV, ¬ G.Adj x a := by
    intro x hxI1 hxTV hxAV a haAV hxa
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 haAV
    rcases hAnbr a' ha' x hxa.symm with h1 | h2 | h3
    · exact hxI1 h1
    · exact hxTV h2
    · exact hxAV h3
  -- Step 5: `u1 ∈ TV`, `v1 ∈ TV`, `s5 ∈ TV`, hence `TV = {u1, v1, s5}` and `w2 ∉ TV`!
  have hu1_TV : u1 ∈ TV := by
    by_contra hnot
    have hu1_I1 : u1 ∉ I1 := by simp [I1, hu1_not_L.1, hd2_not_I0.1.symm]
    have hsub : G.neighborFinset u1 ⊆ Finset.univ \ (AV ∪ ({u1, v1, w1} : Finset V)) := by
      intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
      refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => ?_⟩
      rcases Finset.mem_union.1 h with h1 | h2
      · exact hno_nbr_AV u1 hu1_I1 hnot hAV_not_u1 x h1 hx
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl | rfl
        · exact hx.ne rfl
        · exact hnot_u1v1 hx
        · exact hnot_w1u1 hx.symm
    have h3 : ({u1, v1, w1} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hu1v1, hu1_not_L.1]),
        Finset.card_insert_of_notMem (by simp [hv1_not_L.1]), Finset.card_singleton]
    have hd : Disjoint AV ({u1, v1, w1} : Finset V) := by
      rw [Finset.disjoint_right]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hAV_not_u1
      · exact hAV_not_v1
      · exact hAV_not_w1
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hu1_deg6,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      Finset.card_union_of_disjoint hd, hAVcard, h3] at hle; omega
  have hv1_TV : v1 ∈ TV := by
    by_contra hnot
    have hv1_I1 : v1 ∉ I1 := by simp [I1, hv1_not_L.1, hd2_not_I0.2.symm]
    have hsub : G.neighborFinset v1 ⊆ Finset.univ \ (AV ∪ ({u1, v1, w1} : Finset V)) := by
      intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
      refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => ?_⟩
      rcases Finset.mem_union.1 h with h1 | h2
      · exact hno_nbr_AV v1 hv1_I1 hnot hAV_not_v1 x h1 hx
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl | rfl
        · exact hnot_u1v1 hx.symm
        · exact hx.ne rfl
        · exact hnot_w1v1 hx.symm
    have h3 : ({u1, v1, w1} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hu1v1, hu1_not_L.1]),
        Finset.card_insert_of_notMem (by simp [hv1_not_L.1]), Finset.card_singleton]
    have hd : Disjoint AV ({u1, v1, w1} : Finset V) := by
      rw [Finset.disjoint_right]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hAV_not_u1
      · exact hAV_not_v1
      · exact hAV_not_w1
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hv1_deg6,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      Finset.card_union_of_disjoint hd, hAVcard, h3] at hle; omega
  have hs5_TV : s5 ∈ TV := by
    by_contra hnot
    have hs5_I1 : s5 ∉ I1 := by simp [I1, hs5_w1, hs5_d2]
    have hsub : G.neighborFinset s5 ⊆ Finset.univ \ insert s5 AV := by
      intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
      refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => ?_⟩
      rcases Finset.mem_insert.1 h with rfl | h2
      · exact hx.ne rfl
      · exact hno_nbr_AV s5 hs5_I1 hnot hs5_not_AV x h2 hx
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hs5_deg6,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      Finset.card_insert_of_notMem hs5_not_AV, hAVcard] at hle; omega
  have hTV_eq : TV = {u1, v1, s5} := by
    have hsub : ({u1, v1, s5} : Finset V) ⊆ TV := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hu1_TV
      · exact hv1_TV
      · exact hs5_TV
    have h3 : ({u1, v1, s5} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hu1v1, hs5_u1.symm]),
        Finset.card_insert_of_notMem (by simp [hs5_v1.symm]), Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hTVcard, h3])).symm
  -- Step 6: `w2 ∉ TV`, so `w2` has NO neighbors in `AV`; since `deg(w2) = 5`, `w2` is adj to `s5` and `d2`!
  have hw2_not_TV : w2 ∉ TV := by rw [hTV_eq]; simp [hu1_not_L.2.symm, hv1_not_L.2.symm, hs5_w2.symm]
  have hw2_not_I1 : w2 ∉ I1 := by simp [I1, hw12.symm, hd2_not_L.2.symm]
  have hw2_sub : G.neighborFinset w2 ⊆ Finset.univ \ insert w2 AV := by
    intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => ?_⟩
    rcases Finset.mem_insert.1 h with rfl | h2
    · exact hx.ne rfl
    · exact hno_nbr_AV w2 hw2_not_I1 hw2_not_TV hAV_not_w2 x h2 hx
  have hw2_eq : G.neighborFinset w2 = Finset.univ \ insert w2 AV :=
    Finset.eq_of_subset_of_card_le hw2_sub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hw2_deg5,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
        Finset.card_insert_of_notMem hAV_not_w2, hAVcard])
  have hadj_w2s5 : G.Adj w2 s5 := (SimpleGraph.mem_neighborFinset G w2 s5).1 (by
    rw [hw2_eq]; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, by simp [hs5_w2, hs5_not_AV]⟩)
  have hadj_w2d2 : G.Adj w2 d2 := (SimpleGraph.mem_neighborFinset G w2 d2).1 (by
    rw [hw2_eq]; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, by simp [hd2_not_L.2, hAV_not_d2]⟩)
  -- Step 7: `s5` (`deg = 6`) has `N(s5) = AV ∪ {d2, w2}`, so `¬ G.Adj s5 u1`!
  have hs5_in_T : ∃ t ∈ T, t.1 = s5 := by
    obtain ⟨t, ht, hteq⟩ := Finset.mem_image.1 hs5_TV; exact ⟨t, ht, hteq⟩
  obtain ⟨ts5, hts5T, hts5_eq⟩ := hs5_in_T
  have hs5_sub : insert d2 (insert w2 AV) ⊆ G.neighborFinset s5 := by
    intro x hx; rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_insert.1 hx with rfl | hx1
    · exact hadj_s5d2
    · rcases Finset.mem_insert.1 hx1 with rfl | hxAV
      · exact hadj_w2s5.symm
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hxAV
        have h := (hAT_adj a ha ts5 hts5T).1
        rw [hts5_eq] at h; exact h.symm
  have hs5_card6 : (insert d2 (insert w2 AV)).card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp [hd2_not_L.2, hAV_not_d2]),
      Finset.card_insert_of_notMem hAV_not_w2, hAVcard]
  have hs5_nbr_eq : G.neighborFinset s5 = insert d2 (insert w2 AV) :=
    (Finset.eq_of_subset_of_card_le hs5_sub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hs5_deg6, hs5_card6])).symm
  have hnot_s5u1 : ¬ G.Adj s5 u1 := fun h => by
    have hm : u1 ∈ insert d2 (insert w2 AV) := hs5_nbr_eq ▸ (SimpleGraph.mem_neighborFinset G s5 u1).2 h
    simp only [Finset.mem_insert] at hm
    rcases hm with h1 | h2 | h3
    · exact hd2_not_I0.1 h1.symm
    · exact hu1_not_L.2 h2
    · exact hAV_not_u1 h3
  -- Step 8: `d2` (`deg = 6`) has `N(d2) = AV ∪ {s5, w2}`, so `¬ G.Adj d2 u1`!
  have hd2_sub : insert s5 (insert w2 AV) ⊆ G.neighborFinset d2 := by
    intro x hx; rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_insert.1 hx with rfl | hx1
    · exact hadj_s5d2.symm
    · rcases Finset.mem_insert.1 hx1 with rfl | hxAV
      · exact hadj_w2d2.symm
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hxAV
        exact (hAI1 a ha d2 (by simp [I1])).symm
  have hd2_card6 : (insert s5 (insert w2 AV)).card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp [hs5_w2, hs5_not_AV]),
      Finset.card_insert_of_notMem hAV_not_w2, hAVcard]
  have hd2_nbr_eq : G.neighborFinset d2 = insert s5 (insert w2 AV) :=
    (Finset.eq_of_subset_of_card_le hd2_sub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hd2_deg6, hd2_card6])).symm
  have hnot_d2u1 : ¬ G.Adj d2 u1 := fun h => by
    have hm : u1 ∈ insert s5 (insert w2 AV) := hd2_nbr_eq ▸ (SimpleGraph.mem_neighborFinset G d2 u1).2 h
    simp only [Finset.mem_insert] at hm
    rcases hm with h1 | h2 | h3
    · exact hs5_u1 h1.symm
    · exact hu1_not_L.2 h2
    · exact hAV_not_u1 h3
  -- Step 9: `u1` is non-adjacent to `{u1, v1, w1, s5, d2}` (size 5), contradicting `deg(u1) = 6`!
  let bad : Finset V := {u1, v1, w1, s5, d2}
  have hbad5 : bad.card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hu1v1, hu1_not_L.1, hs5_u1.symm, hd2_not_I0.1.symm]),
      Finset.card_insert_of_notMem (by simp [hv1_not_L.1, hs5_v1.symm, hd2_not_I0.2.symm]),
      Finset.card_insert_of_notMem (by simp [hs5_w1.symm, hd2_not_L.1.symm]),
      Finset.card_insert_of_notMem (by simp [hs5_d2]), Finset.card_singleton]
  have hu1_sub : G.neighborFinset u1 ⊆ Finset.univ \ bad := by
    intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => ?_⟩
    simp only [bad, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact hx.ne rfl
    · exact hnot_u1v1 hx
    · exact hnot_w1u1 hx.symm
    · exact hnot_s5u1 hx.symm
    · exact hnot_d2u1 hx.symm
  have hle := Finset.card_le_card hu1_sub
  rw [SimpleGraph.card_neighborFinset_eq_degree, hu1_deg6,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hbad5] at hle
  omega

/-- Complete proof for `|V| = 10`, `|L| = 2`. -/
private lemma totalColor_n10_L2 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (hdeg : ∀ v : V, G.degree v ≤ 6)
    (hclq : ∀ u v : V, u ≠ v → G.degree u < 6 → G.degree v < 6 → G.Adj u v)
    (hL2 : (Finset.univ.filter fun v : V => G.degree v < 6).card = 2) :
    ∃ (cv : V → Fin 8) (ce : G.edgeSet → Fin 8), IsTotalColoring G cv ce := by
  classical
  let L := Finset.univ.filter fun v : V => G.degree v < 6
  let D6 := Finset.univ.filter fun v : V => G.degree v = 6
  have hLD : L.card + D6.card = 10 := by
    have h1 := Matching.card_filter_add_not (Finset.univ : Finset V) (fun v => G.degree v < 6)
    have heq : (Finset.univ : Finset V).filter (fun v => ¬ G.degree v < 6) = D6 := by
      ext v; simp only [D6, Finset.mem_filter, Finset.mem_univ, true_and]; have := hdeg v; omega
    rw [heq, Finset.card_univ, hcard] at h1; exact h1
  have hL2' : L.card = 2 := hL2
  have hD8 : D6.card = 8 := by omega
  obtain ⟨w1', w2', hne', hL_eq'⟩ := Finset.card_eq_two.1 hL2'
  have hord : ∃ w1 w2 : V, w1 ≠ w2 ∧ L = {w1, w2} ∧ G.degree w1 ≤ G.degree w2 := by
    by_cases h : G.degree w1' ≤ G.degree w2'
    · exact ⟨w1', w2', hne', hL_eq', h⟩
    · exact ⟨w2', w1', hne'.symm, by rw [hL_eq', Finset.pair_comm], by omega⟩
  obtain ⟨w1, w2, hw12, hL_eq, hw1_le_w2⟩ := hord
  have hw1L : w1 ∈ L := by rw [hL_eq]; simp
  have hw2L : w2 ∈ L := by rw [hL_eq]; simp
  have hw1_lt6 : G.degree w1 < 6 := (Finset.mem_filter.1 hw1L).2
  have hw2_lt6 : G.degree w2 < 6 := (Finset.mem_filter.1 hw2L).2
  have hw12_adj : G.Adj w1 w2 := hclq w1 w2 hw12 hw1_lt6 hw2_lt6
  have hother6 : ∀ v : V, v ≠ w1 → v ≠ w2 → G.degree v = 6 := by
    intro v h1 h2; by_contra hne
    have hvL : v ∈ L := Finset.mem_filter.2 ⟨Finset.mem_univ v, by have := hdeg v; omega⟩
    rw [hL_eq, Finset.mem_insert, Finset.mem_singleton] at hvL
    exact hvL.elim h1 h2
  -- Pick non-edge `I0 = {u1, v1} ⊆ D6`
  obtain ⟨u1, hu1D, v1, hv1D, hu1v1, hnot_u1v1⟩ := exists_nonedge_in G D6
    (Finset.card_pos.1 (by omega)) (fun x hxD => by
      have hle : (D6.filter (G.Adj x)).card ≤ G.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card fun y hy => (SimpleGraph.mem_neighborFinset G x y).2 (Finset.mem_filter.1 hy).2
      have := (Finset.mem_filter.1 hxD).2; omega)
  have hu1_not_L : u1 ≠ w1 ∧ u1 ≠ w2 :=
    ⟨fun h => by have := (Finset.mem_filter.1 hu1D).2; rw [h] at this; omega,
     fun h => by have := (Finset.mem_filter.1 hu1D).2; rw [h] at this; omega⟩
  have hv1_not_L : v1 ≠ w1 ∧ v1 ≠ w2 :=
    ⟨fun h => by have := (Finset.mem_filter.1 hv1D).2; rw [h] at this; omega,
     fun h => by have := (Finset.mem_filter.1 hv1D).2; rw [h] at this; omega⟩
  let I0 : Finset V := {u1, v1}
  have hI0card : I0.card = 2 := Finset.card_pair hu1v1
  let V0 : Finset V := Finset.univ \ I0
  have hV0card : V0.card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I0), Finset.card_univ, hcard, hI0card]
  have hdisj_I0L : Disjoint I0 L := by
    rw [Finset.disjoint_left]; intro x hx0 hxL
    simp only [I0, Finset.mem_insert, Finset.mem_singleton] at hx0
    rw [hL_eq, Finset.mem_insert, Finset.mem_singleton] at hxL
    rcases hx0 with rfl | rfl <;> rcases hxL with h | h
    · exact hu1_not_L.1 h
    · exact hu1_not_L.2 h
    · exact hv1_not_L.1 h
    · exact hv1_not_L.2 h
  -- `M0`: cover `S0 = D6 \ I0` (size 6, deg >= 4 in `G[V0]`) via `cover_six_of_deg_four`, then extend on `L`!
  let F0 := G.induce (V0 : Set V)
  have hF0card : Fintype.card (V0 : Set V) = 8 := by simp [hV0card]
  let S0 : Finset (V0 : Set V) := Finset.univ.filter fun x => x.1 ∉ L
  have hS0card : S0.card = 6 := by
    have h1 := Matching.card_filter_add_not (Finset.univ : Finset (V0 : Set V)) (fun x => x.1 ∈ L)
    have hL_in : (Finset.univ.filter fun x : (V0 : Set V) => x.1 ∈ L).card = 2 := by
      have himg : ((Finset.univ.filter fun x : (V0 : Set V) => x.1 ∈ L).image Subtype.val) = L := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hxL
          exact ⟨⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_univ x, Finset.disjoint_right.1 hdisj_I0L hxL⟩⟩, hxL, rfl⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg, hL2']
    have hnot_eq : (Finset.univ : Finset (V0 : Set V)).filter (fun x => ¬ x.1 ∈ L) = S0 := rfl
    rw [hnot_eq, Finset.card_univ, hF0card, hL_in] at h1; omega
  obtain ⟨M0_init, hM0_init⟩ := Matching.cover_six_of_deg_four F0 hF0card S0 hS0card
    (fun a ha => by
      have haL : a.1 ∉ L := (Finset.mem_filter.1 ha).2
      have ha6 : G.degree a.1 = 6 := by
        by_contra hne; exact haL (Finset.mem_filter.2 ⟨Finset.mem_univ _, by have := hdeg a.1; omega⟩)
      have hge : G.degree a.1 - (Finset.univ \ V0).card ≤ F0.degree a := by convert degree_induce_ge G V0 a.2
      have hdiff : (Finset.univ \ V0).card = 2 := by
        have : Finset.univ \ V0 = I0 := by ext x; simp [V0]
        rw [this, hI0card]
      omega)
  obtain ⟨M0, hM0_av, hM0_V0⟩ := pm_on_V0_of_cover_complement G hcard I0 L hI0card hdisj_I0L
    (fun u hu v hv huv => hclq u v huv (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hv).2)
    M0_init (fun x hx => hM0_init x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩))
  -- Pick `d2 ∈ D6 \ I0` non-adjacent to `w1`
  let S0_V : Finset V := D6 \ I0
  have hI0_sub_D6 : I0 ⊆ D6 := by
    intro x hx; simp only [I0, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hS0Vcard : S0_V.card = 6 := by rw [Finset.card_sdiff_of_subset hI0_sub_D6, hD8, hI0card]
  have hlt_d2 : (S0_V.filter (G.Adj w1)).card < S0_V.card := by
    have hsub : insert w2 (S0_V.filter (G.Adj w1)) ⊆ G.neighborFinset w1 := by
      intro x hx; rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.1 hx with rfl | hx2
      · exact hw12_adj
      · exact (Finset.mem_filter.1 hx2).2
    have hw2_not : w2 ∉ S0_V.filter (G.Adj w1) := fun h => by
      have := (Finset.mem_filter.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 h).1).1).2; omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hw2_not, SimpleGraph.card_neighborFinset_eq_degree] at hle
    omega
  obtain ⟨d2, hd2S0, hnot_w1d2⟩ := exists_nonnbr_in G w1 S0_V hlt_d2
  have hd2_not_I0 : d2 ≠ u1 ∧ d2 ≠ v1 := by
    have h := (Finset.mem_sdiff.1 hd2S0).2
    exact ⟨fun heq => h (by simp [I0, heq]), fun heq => h (by simp [I0, heq])⟩
  have hd2D6 : d2 ∈ D6 := (Finset.mem_sdiff.1 hd2S0).1
  have hd2_not_L : d2 ≠ w1 ∧ d2 ≠ w2 :=
    ⟨fun h => by have := (Finset.mem_filter.1 hd2D6).2; rw [h] at this; omega,
     fun h => by have := (Finset.mem_filter.1 hd2D6).2; rw [h] at this; omega⟩
  let I1 : Finset V := {w1, d2}
  have hI1card : I1.card = 2 := Finset.card_pair hd2_not_L.1.symm
  have hdisj01 : Disjoint I0 I1 := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    simp only [I0, I1, Finset.mem_insert, Finset.mem_singleton] at hx0 hx1
    rcases hx0 with rfl | rfl <;> rcases hx1 with h | h
    · exact hu1_not_L.1 h
    · exact hd2_not_I0.1 h.symm
    · exact hv1_not_L.1 h
    · exact hd2_not_I0.2 h.symm
  -- Build `M1` covering `S1_V = S0_V.erase d2` (size 5) in `F1 = (G - M0)[V1]` via `cover_five_of_deg_three`!
  let G1 := Matching.without G M0
  let V1 : Finset V := Finset.univ \ I1
  have hV1card : V1.card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I1), Finset.card_univ, hcard, hI1card]
  let F1 := G1.induce (V1 : Set V)
  have hF1card : Fintype.card (V1 : Set V) = 8 := by simp [hV1card]
  let S1_V : Finset V := S0_V.erase d2
  have hS1Vcard : S1_V.card = 5 := by rw [Finset.card_erase_of_mem hd2S0, hS0Vcard]
  let S1 : Finset (V1 : Set V) := Finset.univ.filter fun x => x.1 ∈ S1_V
  have hS1card : S1.card = 5 := by
    have himg : S1.image Subtype.val = S1_V := by
      ext x; simp only [S1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hx
        have hxI1 : x ∉ I1 := by
          simp only [I1, Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · have := (Finset.mem_filter.1 (Finset.mem_sdiff.1 (Finset.mem_erase.1 hx).2).1).2; omega
          · exact (Finset.mem_erase.1 hx).1 rfl
        exact ⟨⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxI1⟩⟩, hx, rfl⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg, hS1Vcard]
  have hS1_props : ∀ a ∈ S1, a.1 ≠ u1 ∧ a.1 ≠ v1 ∧ a.1 ≠ w1 ∧ a.1 ≠ w2 ∧ a.1 ≠ d2 := by
    intro a ha
    have ha1 : a.1 ∈ S1_V := (Finset.mem_filter.1 ha).2
    have had2 : a.1 ≠ d2 := (Finset.mem_erase.1 ha1).1
    have haS0 := (Finset.mem_erase.1 ha1).2
    have haD6 := (Finset.mem_sdiff.1 haS0).1
    have haI0 := (Finset.mem_sdiff.1 haS0).2
    have ha6 := (Finset.mem_filter.1 haD6).2
    exact ⟨fun h => haI0 (by simp [I0, h]), fun h => haI0 (by simp [I0, h]),
      fun h => by rw [h] at ha6; omega, fun h => by rw [h] at ha6; omega, had2⟩
  have hcross : ∃ u ∈ S1, ∃ w ∉ S1, F1.Adj u w := by
    have hu1V1 : u1 ∈ V1 := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, Finset.disjoint_left.1 hdisj01 (by simp [I0])⟩
    have hu1_notS1 : (⟨u1, hu1V1⟩ : (V1 : Set V)) ∉ S1 := fun h => (hS1_props _ h).1 rfl
    by_contra hno
    have hsub : G.neighborFinset u1 ⊆ {w1, d2, w2} := by
      intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
      by_cases hxS1 : x ∈ S1_V
      · exfalso
        have hxI1 : x ∉ I1 := by
          simp only [I1, Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · have := (Finset.mem_filter.1 (Finset.mem_sdiff.1 (Finset.mem_erase.1 hxS1).2).1).2; omega
          · exact (Finset.mem_erase.1 hxS1).1 rfl
        have hxV1 : x ∈ V1 := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hxI1⟩
        have hG1ux : G1.Adj x u1 := ⟨hx.symm, fun hm => by
          have := M0.symm x u1 hm; rw [hM0_av u1 (by simp [I0])] at this; cases this⟩
        exact hno ⟨⟨x, hxV1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxS1⟩, ⟨u1, hu1V1⟩, hu1_notS1, hG1ux⟩
      · by_cases h1 : x = w1
        · simp [h1]
        · by_cases h2 : x = d2
          · simp [h2]
          · by_cases h3 : x = w2
            · simp [h3]
            · exfalso
              have hxD6 : x ∈ D6 := Finset.mem_filter.2 ⟨Finset.mem_univ x, hother6 x h1 h3⟩
              have hxI0 : x ∈ I0 := by
                by_contra hnI0
                exact hxS1 (Finset.mem_erase.2 ⟨h2, Finset.mem_sdiff.2 ⟨hxD6, hnI0⟩⟩)
              simp only [I0, Finset.mem_insert, Finset.mem_singleton] at hxI0
              rcases hxI0 with rfl | rfl
              · exact hx.ne rfl
              · exact hnot_u1v1 hx
    have hle := Finset.card_le_card hsub
    have h3 : ({w1, d2, w2} : Finset V).card ≤ 3 := le_trans (Finset.card_insert_le _ _) (by
      have := Finset.card_insert_le d2 {w2}; simp at this; omega)
    rw [SimpleGraph.card_neighborFinset_eq_degree, hother6 u1 hu1_not_L.1 hu1_not_L.2] at hle; omega
  obtain ⟨M1_sub, hM1_cov⟩ := Matching.cover_five_of_deg_three F1 hF1card S1 hS1card
    (fun a ha => by
      have ha6 : G.degree a.1 = 6 := hother6 a.1 (hS1_props a ha).2.2.1 (hS1_props a ha).2.2.2.1
      have hge : G1.degree a.1 - (Finset.univ \ V1).card ≤ F1.degree a := by convert degree_induce_ge G1 V1 a.2
      have hdiff : (Finset.univ \ V1).card = 2 := by
        have : Finset.univ \ V1 = I1 := by ext x; simp [V1]
        rw [this, hI1card]
      have hG1a : 5 ≤ G1.degree a.1 := by
        cases hm : M0.mate a.1 with
        | none => rw [M0.degree_without_of_none hm, ha6]; omega
        | some w => rw [M0.degree_without_of_some hm, ha6]
      omega)
    hcross
    (fun ⟨A, hAsubS, hAcard, hAindep, T, hTle, hAT⟩ =>
      n10_L2_noK34 G hcard hdeg hw12 hu1v1 hnot_u1v1 hw1_lt6 hw2_lt6 hw1_le_w2 hw12_adj
        hother6 hd2_not_I0 hd2_not_L hu1_not_L hv1_not_L hnot_w1d2 M0 hM0_av hM0_V0
        A T (fun a ha => hS1_props a (hAsubS ha)) hAcard hTle hAindep hAT)
  let M1 : Matching G1 := M1_sub.liftInduce
  have hM1_av : ∀ x ∈ I1, M1.mate x = none := fun x hx => by
    dsimp only [M1, Matching.liftInduce]
    have hx' : x ∉ (V1 : Set V) := by simp [V1, hx]
    rw [dif_neg hx']
  have hM1_S1 : ∀ x ∈ S1_V, (M1.mate x).isSome := fun x hx => by
    have hxI1 : x ∉ I1 := by
      simp only [I1, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · have := (Finset.mem_filter.1 (Finset.mem_sdiff.1 (Finset.mem_erase.1 hx).2).1).2; omega
      · exact (Finset.mem_erase.1 hx).1 rfl
    have hxV1 : x ∈ V1 := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hxI1⟩
    dsimp only [M1, Matching.liftInduce]
    simp [hxV1, hM1_cov ⟨x, hxV1⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)]
  let G2 := Matching.without G1 M1
  refine totalColor_of_two_peel G I0 I1 hdisj01 ?_ ?_ M0 hM0_av M1 hM1_av ?_ hdeg ?_ ?_
  · intro a ha b hb; simp only [I0, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact fun h => h.ne rfl
    · exact hnot_u1v1
    · exact fun h => hnot_u1v1 h.symm
    · exact fun h => h.ne rfl
  · intro a ha b hb; simp only [I1, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact fun h => h.ne rfl
    · exact hnot_w1d2
    · exact fun h => hnot_w1d2 h.symm
    · exact fun h => h.ne rfl
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      Finset.card_union_of_disjoint hdisj01, hI0card, hI1card]
  · intro x hxU
    have hx0 : x ∉ I0 := fun h => (Finset.mem_sdiff.1 hxU).2 (Finset.mem_union_left _ h)
    have hx1 : x ∉ I1 := fun h => (Finset.mem_sdiff.1 hxU).2 (Finset.mem_union_right _ h)
    have hxV0 : x ∈ V0 := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hx0⟩
    cases h0 : M0.mate x with
    | none => have := hM0_V0 x hxV0; rw [h0] at this; simp at this
    | some y0 =>
      by_cases hxw2 : x = w2
      · rw [hxw2] at h0 ⊢
        change G2.degree w2 ≤ 4
        have hle : G2.degree w2 ≤ G1.degree w2 := by convert M1.degree_without_le w2
        rw [M0.degree_without_of_some h0] at hle; omega
      · have hxS1 : x ∈ S1_V := by
          have hxw1 : x ≠ w1 := fun h => hx1 (by simp [I1, h])
          have hxd2 : x ≠ d2 := fun h => hx1 (by simp [I1, h])
          exact Finset.mem_erase.2 ⟨hxd2, Finset.mem_sdiff.2
            ⟨Finset.mem_filter.2 ⟨Finset.mem_univ x, hother6 x hxw1 hxw2⟩, hx0⟩⟩
        cases h1 : M1.mate x with
        | none => have := hM1_S1 x hxS1; rw [h1] at this; simp at this
        | some y1 =>
          change G2.degree x ≤ 4
          rw [M1.degree_without_of_some h1, M0.degree_without_of_some h0]; have := hdeg x; omega
  · intro a b hab
    by_cases ha0 : a ∈ I0
    · by_cases hb0 : b ∈ I0
      · exfalso
        simp only [I0, Finset.mem_insert, Finset.mem_singleton] at ha0 hb0
        rcases ha0 with rfl | rfl <;> rcases hb0 with rfl | rfl
        · exact hab.1.1.ne rfl
        · exact hnot_u1v1 hab.1.1
        · exact hnot_u1v1 hab.1.1.symm
        · exact hab.1.1.ne rfl
      · right
        cases h0 : M0.mate b with
        | none => have := hM0_V0 b (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hb0⟩); rw [h0] at this; simp at this
        | some y0 =>
          change G2.degree b < 6
          have hle : G2.degree b ≤ G1.degree b := by convert M1.degree_without_le b
          rw [M0.degree_without_of_some h0] at hle; have := hdeg b; omega
    · left
      cases h0 : M0.mate a with
      | none => have := hM0_V0 a (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ha0⟩); rw [h0] at this; simp at this
      | some y0 =>
        change G2.degree a < 6
        have hle : G2.degree a ≤ G1.degree a := by convert M1.degree_without_le a
        rw [M0.degree_without_of_some h0] at hle; have := hdeg a; omega

/-- Complete proof for `|V| = 10`, `|L| = 3`. -/
private lemma totalColor_n10_L3 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (hdeg : ∀ v : V, G.degree v ≤ 6)
    (hclq : ∀ u v : V, u ≠ v → G.degree u < 6 → G.degree v < 6 → G.Adj u v)
    (hL3 : (Finset.univ.filter fun v : V => G.degree v < 6).card = 3) :
    ∃ (cv : V → Fin 8) (ce : G.edgeSet → Fin 8), IsTotalColoring G cv ce := by
  classical
  let L := Finset.univ.filter fun v : V => G.degree v < 6
  let D6 := Finset.univ.filter fun v : V => G.degree v = 6
  have hLD : L.card + D6.card = 10 := by
    have h1 := Matching.card_filter_add_not (Finset.univ : Finset V) (fun v => G.degree v < 6)
    have heq : (Finset.univ : Finset V).filter (fun v => ¬ G.degree v < 6) = D6 := by
      ext v; simp only [D6, Finset.mem_filter, Finset.mem_univ, true_and]; have := hdeg v; omega
    rw [heq, Finset.card_univ, hcard] at h1; exact h1
  have hL3' : L.card = 3 := hL3
  have hD7 : D6.card = 7 := by omega
  obtain ⟨w1, w2, w3, h12, h13, h23, hL_eq⟩ := Finset.card_eq_three.1 hL3'
  have hw1L : w1 ∈ L := by rw [hL_eq]; simp
  have hw2L : w2 ∈ L := by rw [hL_eq]; simp
  have hw3L : w3 ∈ L := by rw [hL_eq]; simp
  have hw1_lt6 : G.degree w1 < 6 := (Finset.mem_filter.1 hw1L).2
  have hw2_lt6 : G.degree w2 < 6 := (Finset.mem_filter.1 hw2L).2
  have hw3_lt6 : G.degree w3 < 6 := (Finset.mem_filter.1 hw3L).2
  have hother6 : ∀ v : V, v ≠ w1 → v ≠ w2 → v ≠ w3 → G.degree v = 6 := by
    intro v h1 h2 h3; by_contra hne
    have hvL : v ∈ L := Finset.mem_filter.2 ⟨Finset.mem_univ v, by have := hdeg v; omega⟩
    rw [hL_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hvL
    rcases hvL with rfl | rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
    · exact h3 rfl
  -- Pick `d1 ∈ D6` non-adjacent to `w1`, set `I0 = {w1, d1}`
  have hlt_d1 : (D6.filter (G.Adj w1)).card < D6.card := by
    have hle : (D6.filter (G.Adj w1)).card ≤ G.degree w1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun y hy => (SimpleGraph.mem_neighborFinset G w1 y).2 (Finset.mem_filter.1 hy).2
    omega
  obtain ⟨d1, hd1D, hnot_w1d1⟩ := exists_nonnbr_in G w1 D6 hlt_d1
  have hd1_deg6 : G.degree d1 = 6 := (Finset.mem_filter.1 hd1D).2
  have hd1_not_L : d1 ≠ w1 ∧ d1 ≠ w2 ∧ d1 ≠ w3 :=
    ⟨fun h => by rw [h] at hd1_deg6; omega, fun h => by rw [h] at hd1_deg6; omega,
     fun h => by rw [h] at hd1_deg6; omega⟩
  let I0 : Finset V := {w1, d1}
  have hI0card : I0.card = 2 := Finset.card_pair hd1_not_L.1.symm
  let V0 : Finset V := Finset.univ \ I0
  have hV0card : V0.card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I0), Finset.card_univ, hcard, hI0card]
  let K0 : Finset V := {w2, w3}
  have hdisj_I0K0 : Disjoint I0 K0 := by
    rw [Finset.disjoint_left]; intro x hx0 hxK
    simp only [I0, K0, Finset.mem_insert, Finset.mem_singleton] at hx0 hxK
    rcases hx0 with rfl | rfl <;> rcases hxK with h | h
    · exact h12 h
    · exact h13 h
    · exact hd1_not_L.2.1 h
    · exact hd1_not_L.2.2 h
  -- `M0`: cover `S0 = D6.erase d1` (size 6, deg >= 4 in `G[V0]`), extend on `K0 = {w2, w3}`!
  let F0 := G.induce (V0 : Set V)
  have hF0card : Fintype.card (V0 : Set V) = 8 := by simp [hV0card]
  let S0 : Finset (V0 : Set V) := Finset.univ.filter fun x => x.1 ∉ K0
  have hS0card : S0.card = 6 := by
    have h1 := Matching.card_filter_add_not (Finset.univ : Finset (V0 : Set V)) (fun x => x.1 ∈ K0)
    have hK_in : (Finset.univ.filter fun x : (V0 : Set V) => x.1 ∈ K0).card = 2 := by
      have himg : ((Finset.univ.filter fun x : (V0 : Set V) => x.1 ∈ K0).image Subtype.val) = K0 := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hxK
          exact ⟨⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_univ x, Finset.disjoint_right.1 hdisj_I0K0 hxK⟩⟩, hxK, rfl⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg, Finset.card_pair h23]
    have hnot_eq : (Finset.univ : Finset (V0 : Set V)).filter (fun x => ¬ x.1 ∈ K0) = S0 := rfl
    rw [hnot_eq, Finset.card_univ, hF0card, hK_in] at h1; omega
  obtain ⟨M0_init, hM0_init⟩ := Matching.cover_six_of_deg_four F0 hF0card S0 hS0card
    (fun a ha => by
      have haK : a.1 ∉ K0 := (Finset.mem_filter.1 ha).2
      have haI0 : a.1 ∉ I0 := (Finset.mem_sdiff.1 a.2).2
      have ha6 : G.degree a.1 = 6 := hother6 a.1 (fun h => haI0 (by simp [I0, h]))
        (fun h => haK (by simp [K0, h])) (fun h => haK (by simp [K0, h]))
      have hge : G.degree a.1 - (Finset.univ \ V0).card ≤ F0.degree a := by convert degree_induce_ge G V0 a.2
      have hdiff : (Finset.univ \ V0).card = 2 := by
        have : Finset.univ \ V0 = I0 := by ext x; simp [V0]
        rw [this, hI0card]
      omega)
  obtain ⟨M0, hM0_av, hM0_V0⟩ := pm_on_V0_of_cover_complement G hcard I0 K0 hI0card hdisj_I0K0
    (fun u hu v hv huv => by
      simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] at huv ⊢
      · exact absurd rfl huv
      · exact hclq w2 w3 h23 hw2_lt6 hw3_lt6
      · exact hclq w3 w2 h23.symm hw3_lt6 hw2_lt6
      · exact absurd rfl huv)
    M0_init (fun x hx => hM0_init x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩))
  -- Pick `d2 ∈ D6.erase d1` non-adjacent to `w2`, set `I1 = {w2, d2}`
  let S0_V : Finset V := D6.erase d1
  have hS0Vcard : S0_V.card = 6 := by rw [Finset.card_erase_of_mem hd1D, hD7]
  have hlt_d2 : (S0_V.filter (G.Adj w2)).card < S0_V.card := by
    have hle : (S0_V.filter (G.Adj w2)).card ≤ G.degree w2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun y hy => (SimpleGraph.mem_neighborFinset G w2 y).2 (Finset.mem_filter.1 hy).2
    omega
  obtain ⟨d2, hd2S0, hnot_w2d2⟩ := exists_nonnbr_in G w2 S0_V hlt_d2
  have hd2_ne_d1 : d2 ≠ d1 := (Finset.mem_erase.1 hd2S0).1
  have hd2D6 : d2 ∈ D6 := (Finset.mem_erase.1 hd2S0).2
  have hd2_deg6 : G.degree d2 = 6 := (Finset.mem_filter.1 hd2D6).2
  have hd2_not_L : d2 ≠ w1 ∧ d2 ≠ w2 ∧ d2 ≠ w3 :=
    ⟨fun h => by rw [h] at hd2_deg6; omega, fun h => by rw [h] at hd2_deg6; omega,
     fun h => by rw [h] at hd2_deg6; omega⟩
  let I1 : Finset V := {w2, d2}
  have hI1card : I1.card = 2 := Finset.card_pair hd2_not_L.2.1.symm
  have hdisj01 : Disjoint I0 I1 := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    simp only [I0, I1, Finset.mem_insert, Finset.mem_singleton] at hx0 hx1
    rcases hx0 with rfl | rfl <;> rcases hx1 with h | h
    · exact h12 h
    · exact hd2_not_L.1 h.symm
    · exact hd1_not_L.2.1 h
    · exact hd2_ne_d1 h.symm
  -- Build `M1` covering `S1_V = S0_V.erase d2` (size 5) in `F1 = (G - M0)[V1]`!
  let G1 := Matching.without G M0
  let V1 : Finset V := Finset.univ \ I1
  have hV1card : V1.card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I1), Finset.card_univ, hcard, hI1card]
  let F1 := G1.induce (V1 : Set V)
  have hF1card : Fintype.card (V1 : Set V) = 8 := by simp [hV1card]
  let S1_V : Finset V := S0_V.erase d2
  have hS1Vcard : S1_V.card = 5 := by rw [Finset.card_erase_of_mem hd2S0, hS0Vcard]
  let S1 : Finset (V1 : Set V) := Finset.univ.filter fun x => x.1 ∈ S1_V
  have hS1card : S1.card = 5 := by
    have himg : S1.image Subtype.val = S1_V := by
      ext x; simp only [S1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hx
        have hxI1 : x ∉ I1 := by
          simp only [I1, Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · have := (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2).2; omega
          · exact (Finset.mem_erase.1 hx).1 rfl
        exact ⟨⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxI1⟩⟩, hx, rfl⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg, hS1Vcard]
  have hS1_deg6 : ∀ a ∈ S1, G.degree a.1 = 6 := fun a ha =>
    (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_filter.1 ha).2).2).2).2
  have hcross : ∃ u ∈ S1, ∃ w ∉ S1, F1.Adj u w := by
    have hd1V1 : d1 ∈ V1 := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, Finset.disjoint_left.1 hdisj01 (by simp [I0])⟩
    have hd1_notS1 : (⟨d1, hd1V1⟩ : (V1 : Set V)) ∉ S1 := fun h =>
      (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_filter.1 h).2).2).1 rfl
    by_contra hno
    have hsub : G.neighborFinset d1 ⊆ {w2, d2, w3} := by
      intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
      by_cases hxS1 : x ∈ S1_V
      · exfalso
        have hxI1 : x ∉ I1 := by
          simp only [I1, Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · have := (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hxS1).2).2).2; omega
          · exact (Finset.mem_erase.1 hxS1).1 rfl
        have hxV1 : x ∈ V1 := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hxI1⟩
        have hG1dx : G1.Adj x d1 := ⟨hx.symm, fun hm => by
          have := M0.symm x d1 hm; rw [hM0_av d1 (by simp [I0])] at this; cases this⟩
        exact hno ⟨⟨x, hxV1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxS1⟩, ⟨d1, hd1V1⟩, hd1_notS1, hG1dx⟩
      · by_cases h1 : x = w2
        · simp [h1]
        · by_cases h2 : x = d2
          · simp [h2]
          · by_cases h3 : x = w3
            · simp [h3]
            · exfalso
              by_cases h4 : x = w1
              · subst h4; exact hnot_w1d1 hx.symm
              · by_cases h5 : x = d1
                · subst h5; exact hx.ne rfl
                · exact hxS1 (Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h5,
                    Finset.mem_filter.2 ⟨Finset.mem_univ x, hother6 x h4 h1 h3⟩⟩⟩)
    have hle := Finset.card_le_card hsub
    have h3 : ({w2, d2, w3} : Finset V).card ≤ 3 := le_trans (Finset.card_insert_le _ _) (by
      have := Finset.card_insert_le d2 {w3}; simp at this; omega)
    rw [SimpleGraph.card_neighborFinset_eq_degree, hd1_deg6] at hle; omega
  have hnoK34 : ¬ ∃ A : Finset (V1 : Set V), A ⊆ S1 ∧ A.card = 4 ∧
      (∀ a ∈ A, ∀ b ∈ A, ¬ F1.Adj a b) ∧
      (∃ T : Finset (V1 : Set V), T.card ≤ 3 ∧ ∀ a ∈ A, ∀ x, F1.Adj a x → x ∈ T) := by
    rintro ⟨A, hAsubS, hAcard, hAindep, T, hTle, hAT⟩
    have hAM0 : ∀ a ∈ A, (M0.mate a.1).isSome := fun a ha => by
      have ha1 := (Finset.mem_filter.1 (hAsubS ha)).2
      have ha_d1 : a.1 ≠ d1 := (Finset.mem_erase.1 (Finset.mem_erase.1 ha1).2).1
      have ha6 := hS1_deg6 a (hAsubS ha)
      have ha_w1 : a.1 ≠ w1 := fun h => by rw [h] at ha6; omega
      exact hM0_V0 a.1 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, by simp [I0, ha_w1, ha_d1]⟩)
    obtain ⟨hAI1, _, _, _, _⟩ :=
      noK34_structure G hcard I1 hI1card M0 A T hAcard hTle (fun a ha => hS1_deg6 a (hAsubS ha))
        hAM0 hAindep hAT
    -- `w2` is adjacent to all 4 of `A.image Subtype.val` plus `w1, w3` -> `deg(w2) >= 6 > 5`, contradiction!
    let AV := A.image Subtype.val
    have hAV4 : AV.card = 4 := by rw [Finset.card_image_of_injective _ Subtype.val_injective, hAcard]
    have hw1_not : w1 ∉ AV := fun h => by
      obtain ⟨a, ha, heq⟩ := Finset.mem_image.1 h
      have := hS1_deg6 a (hAsubS ha); rw [heq] at this; omega
    have hw3_not : w3 ∉ AV := fun h => by
      obtain ⟨a, ha, heq⟩ := Finset.mem_image.1 h
      have := hS1_deg6 a (hAsubS ha); rw [heq] at this; omega
    have hsub : insert w1 (insert w3 AV) ⊆ G.neighborFinset w2 := by
      intro x hx; rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.1 hx with hx1 | hx1
      · rw [hx1]; exact hclq w2 w1 h12.symm hw2_lt6 hw1_lt6
      · rcases Finset.mem_insert.1 hx1 with hx3 | hxAV
        · rw [hx3]; exact hclq w2 w3 h23 hw2_lt6 hw3_lt6
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hxAV
          exact (hAI1 a ha w2 (by simp [I1])).symm
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [h13, hw1_not]),
      Finset.card_insert_of_notMem hw3_not, hAV4, SimpleGraph.card_neighborFinset_eq_degree] at hle
    omega
  obtain ⟨M1_sub, hM1_cov⟩ := Matching.cover_five_of_deg_three F1 hF1card S1 hS1card
    (fun a ha => by
      have ha6 := hS1_deg6 a ha
      have hge : G1.degree a.1 - (Finset.univ \ V1).card ≤ F1.degree a := by convert degree_induce_ge G1 V1 a.2
      have hdiff : (Finset.univ \ V1).card = 2 := by
        have : Finset.univ \ V1 = I1 := by ext x; simp [V1]
        rw [this, hI1card]
      have hG1a : 5 ≤ G1.degree a.1 := by
        cases hm : M0.mate a.1 with
        | none => rw [M0.degree_without_of_none hm, ha6]; omega
        | some w => rw [M0.degree_without_of_some hm, ha6]
      omega)
    hcross hnoK34
  let M1 : Matching G1 := M1_sub.liftInduce
  have hM1_av : ∀ x ∈ I1, M1.mate x = none := fun x hx => by
    dsimp only [M1, Matching.liftInduce]
    have hx' : x ∉ (V1 : Set V) := by simp [V1, hx]
    rw [dif_neg hx']
  have hM1_S1 : ∀ x ∈ S1_V, (M1.mate x).isSome := fun x hx => by
    have hxI1 : x ∉ I1 := by
      simp only [I1, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · have := (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2).2; omega
      · exact (Finset.mem_erase.1 hx).1 rfl
    have hxV1 : x ∈ V1 := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hxI1⟩
    dsimp only [M1, Matching.liftInduce]
    simp [hxV1, hM1_cov ⟨x, hxV1⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)]
  let G2 := Matching.without G1 M1
  refine totalColor_of_two_peel G I0 I1 hdisj01 ?_ ?_ M0 hM0_av M1 hM1_av ?_ hdeg ?_ ?_
  · intro a ha b hb; simp only [I0, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact fun h => h.ne rfl
    · exact hnot_w1d1
    · exact fun h => hnot_w1d1 h.symm
    · exact fun h => h.ne rfl
  · intro a ha b hb; simp only [I1, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact fun h => h.ne rfl
    · exact hnot_w2d2
    · exact fun h => hnot_w2d2 h.symm
    · exact fun h => h.ne rfl
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      Finset.card_union_of_disjoint hdisj01, hI0card, hI1card]
  · intro x hxU
    have hx0 : x ∉ I0 := fun h => (Finset.mem_sdiff.1 hxU).2 (Finset.mem_union_left _ h)
    have hx1 : x ∉ I1 := fun h => (Finset.mem_sdiff.1 hxU).2 (Finset.mem_union_right _ h)
    have hxV0 : x ∈ V0 := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hx0⟩
    cases h0 : M0.mate x with
    | none => have := hM0_V0 x hxV0; rw [h0] at this; simp at this
    | some y0 =>
      by_cases hxw3 : x = w3
      · rw [hxw3] at h0 ⊢
        change G2.degree w3 ≤ 4
        have hle : G2.degree w3 ≤ G1.degree w3 := by convert M1.degree_without_le w3
        rw [M0.degree_without_of_some h0] at hle; omega
      · have hxS1 : x ∈ S1_V := by
          have hxw1 : x ≠ w1 := fun h => hx0 (by simp [I0, h])
          have hxd1 : x ≠ d1 := fun h => hx0 (by simp [I0, h])
          have hxw2 : x ≠ w2 := fun h => hx1 (by simp [I1, h])
          have hxd2 : x ≠ d2 := fun h => hx1 (by simp [I1, h])
          exact Finset.mem_erase.2 ⟨hxd2, Finset.mem_erase.2 ⟨hxd1,
            Finset.mem_filter.2 ⟨Finset.mem_univ x, hother6 x hxw1 hxw2 hxw3⟩⟩⟩
        cases h1 : M1.mate x with
        | none => have := hM1_S1 x hxS1; rw [h1] at this; simp at this
        | some y1 =>
          change G2.degree x ≤ 4
          rw [M1.degree_without_of_some h1, M0.degree_without_of_some h0]; have := hdeg x; omega
  · intro a b hab
    by_cases ha0 : a ∈ I0
    · by_cases hb0 : b ∈ I0
      · exfalso
        simp only [I0, Finset.mem_insert, Finset.mem_singleton] at ha0 hb0
        rcases ha0 with rfl | rfl <;> rcases hb0 with rfl | rfl
        · exact hab.1.1.ne rfl
        · exact hnot_w1d1 hab.1.1
        · exact hnot_w1d1 hab.1.1.symm
        · exact hab.1.1.ne rfl
      · right
        cases h0 : M0.mate b with
        | none => have := hM0_V0 b (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hb0⟩); rw [h0] at this; simp at this
        | some y0 =>
          change G2.degree b < 6
          have hle : G2.degree b ≤ G1.degree b := by convert M1.degree_without_le b
          rw [M0.degree_without_of_some h0] at hle; have := hdeg b; omega
    · left
      cases h0 : M0.mate a with
      | none => have := hM0_V0 a (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ha0⟩); rw [h0] at this; simp at this
      | some y0 =>
        change G2.degree a < 6
        have hle : G2.degree a ≤ G1.degree a := by convert M1.degree_without_le a
        rw [M0.degree_without_of_some h0] at hle; have := hdeg a; omega

/-- Complete proof for `|V| = 10`, `|L| = 4`, subcase 4A: `D6` contains a non-edge `{u1, v1}`. -/
private lemma totalColor_n10_L4A {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (hdeg : ∀ v : V, G.degree v ≤ 6)
    (hclq : ∀ u v : V, u ≠ v → G.degree u < 6 → G.degree v < 6 → G.Adj u v)
    (hL4 : (Finset.univ.filter fun v : V => G.degree v < 6).card = 4)
    {u1 v1 : V} (hu1D : G.degree u1 = 6) (hv1D : G.degree v1 = 6)
    (hu1v1 : u1 ≠ v1) (hnot_u1v1 : ¬ G.Adj u1 v1) :
    ∃ (cv : V → Fin 8) (ce : G.edgeSet → Fin 8), IsTotalColoring G cv ce := by
  classical
  let L := Finset.univ.filter fun v : V => G.degree v < 6
  let D6 := Finset.univ.filter fun v : V => G.degree v = 6
  have hLD : L.card + D6.card = 10 := by
    have h1 := Matching.card_filter_add_not (Finset.univ : Finset V) (fun v => G.degree v < 6)
    have heq : (Finset.univ : Finset V).filter (fun v => ¬ G.degree v < 6) = D6 := by
      ext v; simp only [D6, Finset.mem_filter, Finset.mem_univ, true_and]; have := hdeg v; omega
    rw [heq, Finset.card_univ, hcard] at h1; exact h1
  have hL4' : L.card = 4 := hL4
  have hD6 : D6.card = 6 := by omega
  let I0 : Finset V := {u1, v1}
  have hI0card : I0.card = 2 := Finset.card_pair hu1v1
  let V0 : Finset V := Finset.univ \ I0
  have hV0card : V0.card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I0), Finset.card_univ, hcard, hI0card]
  have hdisj_I0L : Disjoint I0 L := by
    rw [Finset.disjoint_left]; intro x hx0 hxL
    have hxlt := (Finset.mem_filter.1 hxL).2
    simp only [I0, Finset.mem_insert, Finset.mem_singleton] at hx0
    rcases hx0 with rfl | rfl <;> omega
  let F0 := G.induce (V0 : Set V)
  have hF0card : Fintype.card (V0 : Set V) = 8 := by simp [hV0card]
  let S0 : Finset (V0 : Set V) := Finset.univ.filter fun x => x.1 ∉ L
  have hS0card : S0.card = 4 := by
    have h1 := Matching.card_filter_add_not (Finset.univ : Finset (V0 : Set V)) (fun x => x.1 ∈ L)
    have hL_in : (Finset.univ.filter fun x : (V0 : Set V) => x.1 ∈ L).card = 4 := by
      have himg : ((Finset.univ.filter fun x : (V0 : Set V) => x.1 ∈ L).image Subtype.val) = L := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hxL
          exact ⟨⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_univ x, Finset.disjoint_right.1 hdisj_I0L hxL⟩⟩, hxL, rfl⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg, hL4']
    have hnot_eq : (Finset.univ : Finset (V0 : Set V)).filter (fun x => ¬ x.1 ∈ L) = S0 := rfl
    rw [hnot_eq, Finset.card_univ, hF0card, hL_in] at h1; omega
  obtain ⟨M0_init, hM0_init⟩ := Matching.matching_cover_of_deg_ge_card F0 S0
    (fun a ha => by
      have haL : a.1 ∉ L := (Finset.mem_filter.1 ha).2
      have ha6 : G.degree a.1 = 6 := by
        by_contra hne; exact haL (Finset.mem_filter.2 ⟨Finset.mem_univ _, by have := hdeg a.1; omega⟩)
      have hge : G.degree a.1 - (Finset.univ \ V0).card ≤ F0.degree a := by convert degree_induce_ge G V0 a.2
      have hdiff : (Finset.univ \ V0).card = 2 := by
        have : Finset.univ \ V0 = I0 := by ext x; simp [V0]
        rw [this, hI0card]
      omega)
  obtain ⟨M0, hM0_av, hM0_V0⟩ := pm_on_V0_of_cover_complement G hcard I0 L hI0card hdisj_I0L
    (fun u hu v hv huv => hclq u v huv (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hv).2)
    M0_init (fun x hx => hM0_init x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩))
  -- Pick `w1 ∈ L` and `d2 ∈ S0_V = D6 \ I0` (size 4) non-adjacent to `w1` (`w1` has <= 2 nbrs outside `L`!)
  obtain ⟨w1, hw1L⟩ := Finset.card_pos.1 (by omega : 0 < L.card)
  have hw1_lt6 : G.degree w1 < 6 := (Finset.mem_filter.1 hw1L).2
  let S0_V : Finset V := D6 \ I0
  have hI0_sub_D6 : I0 ⊆ D6 := by
    intro x hx; simp only [I0, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by assumption⟩
  have hS0Vcard : S0_V.card = 4 := by rw [Finset.card_sdiff_of_subset hI0_sub_D6, hD6, hI0card]
  have hlt_d2 : (S0_V.filter (G.Adj w1)).card < S0_V.card := by
    have hdisj : Disjoint (L.erase w1) (S0_V.filter (G.Adj w1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have := (Finset.mem_filter.1 (Finset.mem_erase.1 hx1).2).2
      have := (Finset.mem_filter.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 hx2).1).1).2; omega
    have hsub : L.erase w1 ∪ S0_V.filter (G.Adj w1) ⊆ G.neighborFinset w1 := by
      intro x hx; rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_union.1 hx with h1 | h2
      · exact hclq w1 x (Finset.mem_erase.1 h1).1.symm hw1_lt6 (Finset.mem_filter.1 (Finset.mem_erase.1 h1).2).2
      · exact (Finset.mem_filter.1 h2).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hw1L, hL4',
      SimpleGraph.card_neighborFinset_eq_degree] at hle; omega
  obtain ⟨d2, hd2S0, hnot_w1d2⟩ := exists_nonnbr_in G w1 S0_V hlt_d2
  have hd2_deg6 : G.degree d2 = 6 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hd2S0).1).2
  have hd2_ne_w1 : d2 ≠ w1 := fun h => by rw [h] at hd2_deg6; omega
  let I1 : Finset V := {w1, d2}
  have hI1card : I1.card = 2 := Finset.card_pair hd2_ne_w1.symm
  have hdisj01 : Disjoint I0 I1 := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    simp only [I1, Finset.mem_insert, Finset.mem_singleton] at hx1
    rcases hx1 with rfl | rfl
    · exact Finset.disjoint_left.1 hdisj_I0L hx0 hw1L
    · exact (Finset.mem_sdiff.1 hd2S0).2 hx0
  -- Cover `S1_V = S0_V.erase d2` (size 3, `deg_{F1} >= 3`) via `matching_cover_of_deg_ge_card`!
  let G1 := Matching.without G M0
  let V1 : Finset V := Finset.univ \ I1
  let F1 := G1.induce (V1 : Set V)
  let S1_V : Finset V := S0_V.erase d2
  have hS1Vcard : S1_V.card = 3 := by rw [Finset.card_erase_of_mem hd2S0, hS0Vcard]
  let S1 : Finset (V1 : Set V) := Finset.univ.filter fun x => x.1 ∈ S1_V
  have hS1card : S1.card = 3 := by
    have himg : S1.image Subtype.val = S1_V := by
      ext x; simp only [S1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hx
        have hxI1 : x ∉ I1 := by
          simp only [I1, Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · have := (Finset.mem_filter.1 (Finset.mem_sdiff.1 (Finset.mem_erase.1 hx).2).1).2; omega
          · exact (Finset.mem_erase.1 hx).1 rfl
        exact ⟨⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxI1⟩⟩, hx, rfl⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg, hS1Vcard]
  obtain ⟨M1_sub, hM1_cov⟩ := Matching.matching_cover_of_deg_ge_card F1 S1
    (fun a ha => by
      have ha6 : G.degree a.1 = 6 :=
        (Finset.mem_filter.1 (Finset.mem_sdiff.1 (Finset.mem_erase.1 (Finset.mem_filter.1 ha).2).2).1).2
      have hge : G1.degree a.1 - (Finset.univ \ V1).card ≤ F1.degree a := by convert degree_induce_ge G1 V1 a.2
      have hdiff : (Finset.univ \ V1).card = 2 := by
        have : Finset.univ \ V1 = I1 := by ext x; simp [V1]
        rw [this, hI1card]
      have hG1a : 5 ≤ G1.degree a.1 := by
        cases hm : M0.mate a.1 with
        | none => rw [M0.degree_without_of_none hm, ha6]; omega
        | some w => rw [M0.degree_without_of_some hm, ha6]
      omega)
  let M1 : Matching G1 := M1_sub.liftInduce
  have hM1_av : ∀ x ∈ I1, M1.mate x = none := fun x hx => by
    dsimp only [M1, Matching.liftInduce]
    have hx' : x ∉ (V1 : Set V) := by simp [V1, hx]
    rw [dif_neg hx']
  have hM1_S1 : ∀ x ∈ S1_V, (M1.mate x).isSome := fun x hx => by
    have hxI1 : x ∉ I1 := by
      simp only [I1, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · have := (Finset.mem_filter.1 (Finset.mem_sdiff.1 (Finset.mem_erase.1 hx).2).1).2; omega
      · exact (Finset.mem_erase.1 hx).1 rfl
    have hxV1 : x ∈ V1 := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hxI1⟩
    dsimp only [M1, Matching.liftInduce]
    simp [hxV1, hM1_cov ⟨x, hxV1⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)]
  let G2 := Matching.without G1 M1
  refine totalColor_of_two_peel G I0 I1 hdisj01 ?_ ?_ M0 hM0_av M1 hM1_av ?_ hdeg ?_ ?_
  · intro a ha b hb; simp only [I0, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact fun h => h.ne rfl
    · exact hnot_u1v1
    · exact fun h => hnot_u1v1 h.symm
    · exact fun h => h.ne rfl
  · intro a ha b hb; simp only [I1, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact fun h => h.ne rfl
    · exact hnot_w1d2
    · exact fun h => hnot_w1d2 h.symm
    · exact fun h => h.ne rfl
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      Finset.card_union_of_disjoint hdisj01, hI0card, hI1card]
  · intro x hxU
    have hx0 : x ∉ I0 := fun h => (Finset.mem_sdiff.1 hxU).2 (Finset.mem_union_left _ h)
    have hx1 : x ∉ I1 := fun h => (Finset.mem_sdiff.1 hxU).2 (Finset.mem_union_right _ h)
    have hxV0 : x ∈ V0 := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hx0⟩
    cases h0 : M0.mate x with
    | none => have := hM0_V0 x hxV0; rw [h0] at this; simp at this
    | some y0 =>
      by_cases hxL : G.degree x < 6
      · change G2.degree x ≤ 4
        have hle : G2.degree x ≤ G1.degree x := by convert M1.degree_without_le x
        rw [M0.degree_without_of_some h0] at hle; omega
      · have hxD6 : x ∈ D6 := Finset.mem_filter.2 ⟨Finset.mem_univ x, by have := hdeg x; omega⟩
        have hxd2 : x ≠ d2 := fun h => hx1 (by simp [I1, h])
        have hxS1 : x ∈ S1_V := Finset.mem_erase.2 ⟨hxd2, Finset.mem_sdiff.2 ⟨hxD6, hx0⟩⟩
        cases h1 : M1.mate x with
        | none => have := hM1_S1 x hxS1; rw [h1] at this; simp at this
        | some y1 =>
          change G2.degree x ≤ 4
          rw [M1.degree_without_of_some h1, M0.degree_without_of_some h0]; have := hdeg x; omega
  · intro a b hab
    by_cases ha0 : a ∈ I0
    · by_cases hb0 : b ∈ I0
      · exfalso
        simp only [I0, Finset.mem_insert, Finset.mem_singleton] at ha0 hb0
        rcases ha0 with rfl | rfl <;> rcases hb0 with rfl | rfl
        · exact hab.1.1.ne rfl
        · exact hnot_u1v1 hab.1.1
        · exact hnot_u1v1 hab.1.1.symm
        · exact hab.1.1.ne rfl
      · right
        cases h0 : M0.mate b with
        | none => have := hM0_V0 b (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hb0⟩); rw [h0] at this; simp at this
        | some y0 =>
          change G2.degree b < 6
          have hle : G2.degree b ≤ G1.degree b := by convert M1.degree_without_le b
          rw [M0.degree_without_of_some h0] at hle; have := hdeg b; omega
    · left
      cases h0 : M0.mate a with
      | none => have := hM0_V0 a (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ha0⟩); rw [h0] at this; simp at this
      | some y0 =>
        change G2.degree a < 6
        have hle : G2.degree a ≤ G1.degree a := by convert M1.degree_without_le a
        rw [M0.degree_without_of_some h0] at hle; have := hdeg a; omega

/-- Complete proof for `|V| = 10`, `|L| = 4`, subcase 4B: `D6` is a `K_6` clique. -/
private lemma totalColor_n10_L4B {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (hdeg : ∀ v : V, G.degree v ≤ 6)
    (hclq : ∀ u v : V, u ≠ v → G.degree u < 6 → G.degree v < 6 → G.Adj u v)
    (hL4 : (Finset.univ.filter fun v : V => G.degree v < 6).card = 4)
    (hD6_clq : ∀ u v : V, u ≠ v → G.degree u = 6 → G.degree v = 6 → G.Adj u v) :
    ∃ (cv : V → Fin 8) (ce : G.edgeSet → Fin 8), IsTotalColoring G cv ce := by
  classical
  let L := Finset.univ.filter fun v : V => G.degree v < 6
  let D6 := Finset.univ.filter fun v : V => G.degree v = 6
  have hLD : L.card + D6.card = 10 := by
    have h1 := Matching.card_filter_add_not (Finset.univ : Finset V) (fun v => G.degree v < 6)
    have heq : (Finset.univ : Finset V).filter (fun v => ¬ G.degree v < 6) = D6 := by
      ext v; simp only [D6, Finset.mem_filter, Finset.mem_univ, true_and]; have := hdeg v; omega
    rw [heq, Finset.card_univ, hcard] at h1; exact h1
  have hL4' : L.card = 4 := hL4
  have hD6 : D6.card = 6 := by omega
  -- Every `w ∈ L` has at most 2 neighbors in `D6` (since `w` is adj to all 3 of `L.erase w`)
  have hL_to_D6 : ∀ w ∈ L, (D6.filter (G.Adj w)).card ≤ 2 := by
    intro w hwL
    have hw_lt6 := (Finset.mem_filter.1 hwL).2
    have hdisj : Disjoint (L.erase w) (D6.filter (G.Adj w)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have := (Finset.mem_filter.1 (Finset.mem_erase.1 hx1).2).2
      have := (Finset.mem_filter.1 (Finset.mem_filter.1 hx2).1).2; omega
    have hsub : L.erase w ∪ D6.filter (G.Adj w) ⊆ G.neighborFinset w := by
      intro x hx; rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_union.1 hx with h1 | h2
      · exact hclq w x (Finset.mem_erase.1 h1).1.symm hw_lt6 (Finset.mem_filter.1 (Finset.mem_erase.1 h1).2).2
      · exact (Finset.mem_filter.1 h2).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hwL, hL4',
      SimpleGraph.card_neighborFinset_eq_degree] at hle; omega
  obtain ⟨w1, hw1L⟩ := Finset.card_pos.1 (by omega : 0 < L.card)
  have hw1_lt6 := (Finset.mem_filter.1 hw1L).2
  -- Pick `d1 ∈ D6` non-adjacent to `w1`, and `y0 ∈ D6.erase d1` non-adjacent to `w1`!
  obtain ⟨d1, hd1D, hnot_w1d1⟩ := exists_nonnbr_in G w1 D6 (by have := hL_to_D6 w1 hw1L; omega)
  have hd1_deg6 : G.degree d1 = 6 := (Finset.mem_filter.1 hd1D).2
  have hd1_ne_w1 : d1 ≠ w1 := fun h => by rw [h] at hd1_deg6; omega
  have hlt_y0 : ((D6.erase d1).filter (G.Adj w1)).card < (D6.erase d1).card := by
    have hle : ((D6.erase d1).filter (G.Adj w1)).card ≤ (D6.filter (G.Adj w1)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    have := hL_to_D6 w1 hw1L
    rw [Finset.card_erase_of_mem hd1D, hD6]; omega
  obtain ⟨y0, hy0_er, hnot_w1y0⟩ := exists_nonnbr_in G w1 (D6.erase d1) hlt_y0
  have hy0_ne_d1 : y0 ≠ d1 := (Finset.mem_erase.1 hy0_er).1
  have hy0D : y0 ∈ D6 := (Finset.mem_erase.1 hy0_er).2
  have hy0_deg6 : G.degree y0 = 6 := (Finset.mem_filter.1 hy0D).2
  -- `y0` has `deg = 6` and at most `5` neighbors in `D6.erase y0`, so `y0` has a neighbor `w2 ∈ L \ {w1}`!
  have hy0_has_L : ∃ w2 ∈ L.erase w1, G.Adj y0 w2 := by
    by_contra hno
    have hsub : G.neighborFinset y0 ⊆ D6.erase y0 := by
      intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
      by_cases hxL : G.degree x < 6
      · exfalso
        by_cases hxw1 : x = w1
        · subst hxw1; exact hnot_w1y0 hx.symm
        · exact hno ⟨x, Finset.mem_erase.2 ⟨hxw1, Finset.mem_filter.2 ⟨Finset.mem_univ x, hxL⟩⟩, hx⟩
      · exact Finset.mem_erase.2 ⟨hx.ne.symm, Finset.mem_filter.2 ⟨Finset.mem_univ x, by have := hdeg x; omega⟩⟩
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hy0_deg6, Finset.card_erase_of_mem hy0D, hD6] at hle; omega
  obtain ⟨w2, hw2_er, hy0w2⟩ := hy0_has_L
  have hw2_ne_w1 : w2 ≠ w1 := (Finset.mem_erase.1 hw2_er).1
  have hw2L : w2 ∈ L := (Finset.mem_erase.1 hw2_er).2
  have hw2_lt6 : G.degree w2 < 6 := (Finset.mem_filter.1 hw2L).2
  -- Build PM `M0` on `V0 = univ \ I0` (`I0 = {w1, d1}`) explicitly: `{y0, w2}` + clique `K4` + clique `K2`!
  let I0 : Finset V := {w1, d1}
  have hI0card : I0.card = 2 := Finset.card_pair hd1_ne_w1.symm
  let V0 : Finset V := Finset.univ \ I0
  let K4 : Finset V := (D6.erase d1).erase y0
  let K2 : Finset V := (L.erase w1).erase w2
  have hK4card : K4.card = 4 := by rw [Finset.card_erase_of_mem hy0_er, Finset.card_erase_of_mem hd1D, hD6]
  have hK2card : K2.card = 2 := by rw [Finset.card_erase_of_mem hw2_er, Finset.card_erase_of_mem hw1L, hL4']
  let M_e : Matching G := (Matching.empty G).addEdge hy0w2 rfl rfl
  have hMe_av : ∀ x ∈ I0 ∪ K2, M_e.mate x = none := by
    intro x hx
    have hxy0 : x ≠ y0 := by
      rintro rfl
      rcases Finset.mem_union.1 hx with h1 | h2
      · simp only [I0, Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h | h
        · rw [h] at hy0_deg6; omega
        · exact hy0_ne_d1 h
      · have := (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1 h2).2).2).2; omega
    have hxw2 : x ≠ w2 := by
      rintro rfl
      rcases Finset.mem_union.1 hx with h1 | h2
      · simp only [I0, Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h | h
        · exact hw2_ne_w1 h
        · rw [h] at hw2_lt6; omega
      · exact (Finset.mem_erase.1 h2).1 rfl
    dsimp only [M_e, Matching.addEdge, Matching.empty]
    rw [if_neg hxy0, if_neg hxw2]
  have hdisj_K4 : Disjoint (I0 ∪ K2) K4 := by
    rw [Finset.disjoint_right]; intro x hx4 hx
    have hx6 := (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hx4).2).2).2
    rcases Finset.mem_union.1 hx with h1 | h2
    · simp only [I0, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl
      · omega
      · exact (Finset.mem_erase.1 (Finset.mem_erase.1 hx4).2).1 rfl
    · have := (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1 h2).2).2).2; omega
  have hK4_unc : (K4.filter fun x => M_e.mate x = none) = K4 := by
    ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hx4
    have hxy0 : x ≠ y0 := (Finset.mem_erase.1 hx4).1
    have hxw2 : x ≠ w2 := fun h => by
      have := (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hx4).2).2).2; rw [h] at this; omega
    dsimp only [M_e, Matching.addEdge, Matching.empty]; rw [if_neg hxy0, if_neg hxw2]
  obtain ⟨M_a, hMa_av, hMa_ext, hMa_K4⟩ := extend_matching_on_clique (I0 ∪ K2) K4 hdisj_K4
    (fun u hu v hv huv => hD6_clq u v huv
      (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hu).2).2).2
      (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).2).2)
    M_e hMe_av (by rw [hK4_unc, hK4card]; exact ⟨2, rfl⟩)
  have hdisj_K2 : Disjoint I0 K2 := by
    rw [Finset.disjoint_right]; intro x hx2 hx0
    simp only [I0, Finset.mem_insert, Finset.mem_singleton] at hx0
    rcases hx0 with rfl | rfl
    · exact (Finset.mem_erase.1 (Finset.mem_erase.1 hx2).2).1 rfl
    · have := (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hx2).2).2).2; omega
  have hK2_unc : (K2.filter fun x => M_a.mate x = none) = K2 := by
    ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hx2
    exact hMa_av x (Finset.mem_union_right _ hx2)
  obtain ⟨M0, hM0_av, hM0_ext, hM0_K2⟩ := extend_matching_on_clique I0 K2 hdisj_K2
    (fun u hu v hv huv => hclq u v huv
      (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hu).2).2).2
      (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).2).2)
    M_a (fun x hx => hMa_av x (Finset.mem_union_left _ hx)) (by rw [hK2_unc, hK2card]; exact ⟨1, rfl⟩)
  have hM0_V0 : ∀ x ∈ V0, (M0.mate x).isSome := by
    intro x hxV0
    have hx0 : x ∉ I0 := (Finset.mem_sdiff.1 hxV0).2
    by_cases hxy0 : x = y0
    · rw [hxy0]; exact hM0_ext y0 (hMa_ext y0 (by simp [M_e, Matching.addEdge]))
    · by_cases hxw2 : x = w2
      · rw [hxw2]; exact hM0_ext w2 (hMa_ext w2 (by simp [M_e, Matching.addEdge, hy0w2.ne.symm]))
      · by_cases hxL : G.degree x < 6
        · have hxw1 : x ≠ w1 := fun h => hx0 (by simp [I0, h])
          exact hM0_K2 x (Finset.mem_erase.2 ⟨hxw2, Finset.mem_erase.2 ⟨hxw1,
            Finset.mem_filter.2 ⟨Finset.mem_univ x, hxL⟩⟩⟩)
        · have hxd1 : x ≠ d1 := fun h => hx0 (by simp [I0, h])
          exact hM0_ext x (hMa_K4 x (Finset.mem_erase.2 ⟨hxy0, Finset.mem_erase.2 ⟨hxd1,
            Finset.mem_filter.2 ⟨Finset.mem_univ x, by have := hdeg x; omega⟩⟩⟩))
  -- Pick `d2 ∈ D6.erase d1` non-adjacent to `w2`, set `I1 = {w2, d2}`
  have hlt_d2 : ((D6.erase d1).filter (G.Adj w2)).card < (D6.erase d1).card := by
    have hle : ((D6.erase d1).filter (G.Adj w2)).card ≤ (D6.filter (G.Adj w2)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    have := hL_to_D6 w2 hw2L; rw [Finset.card_erase_of_mem hd1D, hD6]; omega
  obtain ⟨d2, hd2_er, hnot_w2d2⟩ := exists_nonnbr_in G w2 (D6.erase d1) hlt_d2
  have hd2_ne_d1 : d2 ≠ d1 := (Finset.mem_erase.1 hd2_er).1
  have hd2_deg6 : G.degree d2 = 6 := (Finset.mem_filter.1 (Finset.mem_erase.1 hd2_er).2).2
  have hd2_ne_w2 : d2 ≠ w2 := fun h => by rw [h] at hd2_deg6; omega
  let I1 : Finset V := {w2, d2}
  have hI1card : I1.card = 2 := Finset.card_pair hd2_ne_w2.symm
  have hdisj01 : Disjoint I0 I1 := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    simp only [I0, I1, Finset.mem_insert, Finset.mem_singleton] at hx0 hx1
    rcases hx0 with rfl | rfl <;> rcases hx1 with h | h
    · exact hw2_ne_w1 h.symm
    · rw [← h] at hd2_deg6; omega
    · rw [h] at hd1_deg6; omega
    · exact hd2_ne_d1 h.symm
  -- `S1_V = (D6.erase d1).erase d2` (size 4): in `H1 = (G - M0)[S1_V]`, EVERY vertex has `deg >= 2` -> PM `M1`!
  let G1 := Matching.without G M0
  let S1_V : Finset V := (D6.erase d1).erase d2
  have hS1Vcard : S1_V.card = 4 := by rw [Finset.card_erase_of_mem hd2_er, Finset.card_erase_of_mem hd1D, hD6]
  let H1 := G1.induce (S1_V : Set V)
  have hH1card : Fintype.card (S1_V : Set V) = 4 := by simp [hS1Vcard]
  have hH1deg2 : ∀ a : (S1_V : Set V), 2 ≤ H1.degree a := by
    intro a
    have ha6 : G.degree a.1 = 6 := (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1 a.2).2).2).2
    have hdeg_G_S1 : (S1_V.filter (G.Adj a.1)).card = 3 := by
      have heq : S1_V.filter (G.Adj a.1) = S1_V.erase a.1 := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hx, hax⟩; exact ⟨hax.ne.symm, hx⟩
        · rintro ⟨hxa, hx⟩
          have hx6 : G.degree x = 6 := (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2).2
          exact ⟨hx, hD6_clq a.1 x hxa.symm ha6 hx6⟩
      rw [heq, Finset.card_erase_of_mem a.2, hS1Vcard]
    have hG1_sub : S1_V.filter (G.Adj a.1) ⊆ S1_V.filter (G1.Adj a.1) ∪
        (match M0.mate a.1 with | none => ∅ | some m => {m}) := by
      intro x hx
      rcases Finset.mem_filter.1 hx with ⟨hxS, hax⟩
      cases hm : M0.mate a.1 with
      | none => exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxS, hax, by simp [hm]⟩)
      | some m =>
        by_cases hxm : x = m
        · subst hxm; exact Finset.mem_union_right _ (by simp)
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxS, hax, fun h => hxm (Option.some.inj (h.symm.trans hm))⟩)
    have hle := le_trans (Finset.card_le_card hG1_sub) (Finset.card_union_le _ _)
    have hm1 : (match M0.mate a.1 with | none => (∅ : Finset V) | some m => {m}).card ≤ 1 := by
      cases M0.mate a.1 <;> simp
    have hH1_eq : H1.degree a = (S1_V.filter (G1.Adj a.1)).card := degree_induce_eq_card_filter G1 S1_V a.2
    omega
  obtain ⟨M1_sub, hM1_cov⟩ := Matching.perfect_matching_of_deg_sum H1 (by rw [hH1card]; exact ⟨2, rfl⟩)
    (fun a b _ _ => by have := hH1deg2 a; have := hH1deg2 b; rw [hH1card]; omega)
  let M1 : Matching G1 := M1_sub.liftInduce
  have hM1_av : ∀ x ∈ I1, M1.mate x = none := fun x hx => by
    dsimp only [M1, Matching.liftInduce]
    have hx' : x ∉ (S1_V : Set V) := by
      intro hmem
      simp only [I1, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · have := (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hmem).2).2).2; omega
      · exact (Finset.mem_erase.1 hmem).1 rfl
    rw [dif_neg hx']
  have hM1_S1 : ∀ x ∈ S1_V, (M1.mate x).isSome := fun x hx => by
    dsimp only [M1, Matching.liftInduce]; simp [hx, hM1_cov ⟨x, hx⟩]
  let G2 := Matching.without G1 M1
  refine totalColor_of_two_peel G I0 I1 hdisj01 ?_ ?_ M0 hM0_av M1 hM1_av ?_ hdeg ?_ ?_
  · intro a ha b hb; simp only [I0, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact fun h => h.ne rfl
    · exact hnot_w1d1
    · exact fun h => hnot_w1d1 h.symm
    · exact fun h => h.ne rfl
  · intro a ha b hb; simp only [I1, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact fun h => h.ne rfl
    · exact hnot_w2d2
    · exact fun h => hnot_w2d2 h.symm
    · exact fun h => h.ne rfl
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      Finset.card_union_of_disjoint hdisj01, hI0card, hI1card]
  · intro x hxU
    have hx0 : x ∉ I0 := fun h => (Finset.mem_sdiff.1 hxU).2 (Finset.mem_union_left _ h)
    have hx1 : x ∉ I1 := fun h => (Finset.mem_sdiff.1 hxU).2 (Finset.mem_union_right _ h)
    have hxV0 : x ∈ V0 := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hx0⟩
    cases h0 : M0.mate x with
    | none => have := hM0_V0 x hxV0; rw [h0] at this; simp at this
    | some z0 =>
      by_cases hxL : G.degree x < 6
      · change G2.degree x ≤ 4
        have hle : G2.degree x ≤ G1.degree x := by convert M1.degree_without_le x
        rw [M0.degree_without_of_some h0] at hle; omega
      · have hxd1 : x ≠ d1 := fun h => hx0 (by simp [I0, h])
        have hxd2 : x ≠ d2 := fun h => hx1 (by simp [I1, h])
        have hxS1 : x ∈ S1_V := Finset.mem_erase.2 ⟨hxd2, Finset.mem_erase.2 ⟨hxd1,
          Finset.mem_filter.2 ⟨Finset.mem_univ x, by have := hdeg x; omega⟩⟩⟩
        cases h1 : M1.mate x with
        | none => have := hM1_S1 x hxS1; rw [h1] at this; simp at this
        | some z1 =>
          change G2.degree x ≤ 4
          rw [M1.degree_without_of_some h1, M0.degree_without_of_some h0]; have := hdeg x; omega
  · intro a b hab
    by_cases ha0 : a ∈ I0
    · by_cases hb0 : b ∈ I0
      · exfalso
        simp only [I0, Finset.mem_insert, Finset.mem_singleton] at ha0 hb0
        rcases ha0 with rfl | rfl <;> rcases hb0 with rfl | rfl
        · exact hab.1.1.ne rfl
        · exact hnot_w1d1 hab.1.1
        · exact hnot_w1d1 hab.1.1.symm
        · exact hab.1.1.ne rfl
      · right
        cases h0 : M0.mate b with
        | none => have := hM0_V0 b (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hb0⟩); rw [h0] at this; simp at this
        | some z0 =>
          change G2.degree b < 6
          have hle : G2.degree b ≤ G1.degree b := by convert M1.degree_without_le b
          rw [M0.degree_without_of_some h0] at hle; have := hdeg b; omega
    · left
      cases h0 : M0.mate a with
      | none => have := hM0_V0 a (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ha0⟩); rw [h0] at this; simp at this
      | some z0 =>
        change G2.degree a < 6
        have hle : G2.degree a ≤ G1.degree a := by convert M1.degree_without_le a
        rw [M0.degree_without_of_some h0] at hle; have := hdeg a; omega

/-- Complete proof for `|V| = 10` (maximal `Delta <= 6` graph with no isolated vertices). -/
private lemma totalColor_n10 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (hdeg : ∀ v : V, G.degree v ≤ 6)
    (hpos : ∀ v : V, 1 ≤ G.degree v)
    (hclq : ∀ u v : V, u ≠ v → G.degree u < 6 → G.degree v < 6 → G.Adj u v) :
    ∃ (cv : V → Fin 8) (ce : G.edgeSet → Fin 8), IsTotalColoring G cv ce := by
  classical
  have hLle4 : (Finset.univ.filter fun v : V => G.degree v < 6).card ≤ 4 :=
    (card_low_bound G hdeg hclq).2 hcard
  match hL : (Finset.univ.filter fun v : V => G.degree v < 6).card with
  | 0 =>
    refine totalColor_n10_L0 G hcard (fun v => ?_)
    by_contra hne
    have hvL : v ∈ Finset.univ.filter fun u : V => G.degree u < 6 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ v, by have := hdeg v; omega⟩
    have := Finset.card_pos.2 ⟨v, hvL⟩; omega
  | 1 => exact totalColor_n10_L1 G hcard hdeg hpos hL
  | 2 => exact totalColor_n10_L2 G hcard hdeg hclq hL
  | 3 => exact totalColor_n10_L3 G hcard hdeg hclq hL
  | 4 =>
    by_cases hD6 : ∀ u v : V, u ≠ v → G.degree u = 6 → G.degree v = 6 → G.Adj u v
    · exact totalColor_n10_L4B G hcard hdeg hclq hL hD6
    · push Not at hD6
      obtain ⟨u1, v1, hu1v1, hu1D, hv1D, hnot⟩ := hD6
      exact totalColor_n10_L4A G hcard hdeg hclq hL hu1D hv1D hu1v1 hnot
  | n + 5 => omega

/-- Main theorem for any simple graph `G` with `|V| <= 10` and `Delta(G) <= 6`:
    `G` is 8-total colorable. -/
private theorem totalColorable_eight :
    ∀ n : ℕ, n ≤ 10 →
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n → (∀ v : V, G.degree v ≤ 6) →
        ∃ (cv : V → Fin 8) (ce : G.edgeSet → Fin 8), IsTotalColoring G cv ce := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn10 V _ G _ hcard hdeg
    classical
    by_cases hn8 : n ≤ 8
    · exact totalColor_of_zero_peel G (by omega) hdeg
    · by_cases hiso : ∃ v0 : V, G.degree v0 = 0
      · obtain ⟨v0, hv0⟩ := hiso
        have hcard_sub : Fintype.card {v : V // v ≠ v0} = n - 1 := by
          have h1 : Fintype.card {v : V // v ≠ v0} = (Finset.univ.erase v0).card := by
            rw [Fintype.card_subtype]
            congr 1; ext x; simp
          rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, hcard]
        have hdeg_sub : ∀ v : {x : V // x ≠ v0}, (G.induce {x : V | x ≠ v0}).degree v ≤ 6 := by
          intro v
          have hle : (G.induce {x : V | x ≠ v0}).degree v ≤ G.degree v.1 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
            have hsub : ((G.induce {x : V | x ≠ v0}).neighborFinset v).image Subtype.val ⊆ G.neighborFinset v.1 := by
              intro x hx
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
              rw [SimpleGraph.mem_neighborFinset] at hy ⊢; exact hy
            rw [← Finset.card_image_of_injective _ Subtype.val_injective]
            exact Finset.card_le_card hsub
          exact le_trans hle (hdeg v.1)
        have hind := ih (n - 1) (by omega) (by omega) {v : V // v ≠ v0}
          (G.induce {v : V | v ≠ v0}) hcard_sub hdeg_sub
        exact totalColor_of_isolated G hv0 hind
      · push Not at hiso
        obtain ⟨G', _, hle, hdeg', hclq'⟩ := exists_maximal_le6 G hdeg
        have hpos' : ∀ v : V, 1 ≤ G'.degree v := by
          intro v
          have hge : G.degree v ≤ G'.degree v := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_le_card fun x hx =>
              (SimpleGraph.mem_neighborFinset G' v x).2 (hle ((SimpleGraph.mem_neighborFinset G v x).1 hx))
          have := hiso v; omega
        have hcol' : ∃ (cv : V → Fin 8) (ce : G'.edgeSet → Fin 8), IsTotalColoring G' cv ce := by
          have h910 : n = 9 ∨ n = 10 := by omega
          rcases h910 with rfl | rfl
          · exact totalColor_n9 G' hcard hdeg' hclq'
          · exact totalColor_n10 G' hcard hdeg' hpos' hclq'
        obtain ⟨cv, ce, ht⟩ := hcol'
        exact ⟨cv, fun e => ce ⟨e.1, SimpleGraph.edgeSet_mono hle e.2⟩, totalColor_of_le hle ht⟩

end BehzadDelta6

theorem OMA.solution : OMA.R_opg_behzads_conjecture_R2_H2_R2_H1_R1.H1 := by
  intro V _ G _ hcard hmax
  have hdeg : ∀ v : V, G.degree v ≤ 6 := fun v => hmax ▸ G.degree_le_maxDegree v
  obtain ⟨cv, ce, h1, h2, h3⟩ := BehzadDelta6.totalColorable_eight (Fintype.card V) hcard V G rfl hdeg
  let f : Fin 8 → Fin (G.maxDegree + 2) := Fin.cast (by omega)
  have hf : Function.Injective f := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; simpa [f] using this)
  exact ⟨f ∘ cv, f ∘ ce,
    fun u v hadj h => h1 u v hadj (hf h),
    fun e1 e2 hne hsh h => h2 e1 e2 hne hsh (hf h),
    fun e v hv h => h3 e v hv (hf h)⟩
