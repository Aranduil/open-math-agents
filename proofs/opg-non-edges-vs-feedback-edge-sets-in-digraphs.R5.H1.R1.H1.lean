import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R5_H1_R1
import Mathlib

/-!
Proof of `opg-non-edges-vs-feedback-edge-sets-in-digraphs.R5.H1.R1.H1`.

We prove the Chudnovsky-Seymour-Sullivan conjecture (`4 * F.card ≤ orderedNonEdges G`,
equivalently `2 * β(G) ≤ γ(G)`) for every finite simple triangle-free digraph `G` on at
most `10` vertices by strong induction on `Fintype.card V`:

1. **Partition induction**: Any coloring `slot : V → ℕ` whose fibers all have size `< n`
   induces a feedback arc set by combining inductive feedback sets on each fiber with all
   backward arcs `slot v < slot u`, succeeding whenever `4 * |back| ≤ |crossNonOrdered|`.
2. **Base cases `n ≤ 4`**: Acyclic for `n ≤ 3`; for `n = 4`, a 4-cycle forces both
   diagonals to be non-edges (`4 ≤ orderedNonEdges G`) and deleting one arc leaves an
   acyclic digraph.
3. **Vertex deletion**: A minimal counterexample on `5 ≤ n ≤ 10` satisfies
   `nonDeg v < 2 * degOut v` and `nonDeg v < 2 * degIn v`.
4. **Universal lower bound `3 ≤ nonDeg v`**: Neighborhood 2-cuts `B(v) ∪ {v}` and
   `B(v) ∪ C(v)` (together with partial-`C` cuts and the 4-block order `A < C < B < {v}`)
   rule out `nonDeg v ∈ {0, 1, 2}` for `n ≤ 10`. This immediately settles `n ∈ {5, 6, 7}`.
5. **Cases `n = 8, 9, 10`**:
   - `n = 8`: `nonDeg ≡ 3` and `degOut ≡ degIn ≡ 2`; either `C < B < v < A` or
     `B < v < A < C` has at most `6` backward arcs (`4 * 6 = 24 = orderedNonEdges G`).
   - `n = 9`: `nonDeg ≡ 3` gives `orderedNonEdges G = 27`, contradicting parity.
   - `n = 10`: `nonDeg ≡ 3`; summing the neighborhood cut margins `M_3(v) + M_4(v)`
     together with parity and Goodman's triangle identity `t_0 + t_3 = 30` forces
     `5 ≤ t_0` non-edge triangles. In a 3-regular non-edge graph on 10 vertices, a
     diamond-involution count shows `t_0 ≤ 4` without a `K_4`, forcing `K_4 ⊔ Prism`
     (whose complement on the remaining 6 vertices is `C_6`). A finite verification over
     all 64 orientations of `C_6` shows no valid assignment of 4 upward-closed cuts of
     sizes in `{2, 3, 4}` achieves `degOut, degIn ≥ 2`.
-/

namespace OpgNonEdgesH1Proof

open Finset OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs

private def NoSmallCycle {V : Type} (G : Digraph V) : Prop :=
  ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c

private def IsAcyclic {V : Type} (G : Digraph V) : Prop :=
  ∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle G c

private def HasGoodFAS {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] : Prop :=
  ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
    IsAcyclic (deleteArcs G F) ∧ 4 * F.card ≤ orderedNonEdges G

private lemma no_loop {V : Type} {G : Digraph V} (hg : NoSmallCycle G) (v : V) :
    ¬ G.Adj v v := by
  intro h
  exact hg 1 (fun _ => v) (by decide) ⟨le_rfl, fun a b _ => Subsingleton.elim a b, fun _ => h⟩

private lemma no_two_cycle {V : Type} {G : Digraph V} (hg : NoSmallCycle G)
    {u v : V} (huv : G.Adj u v) : ¬ G.Adj v u := by
  intro hvu
  have hne : u ≠ v := by rintro rfl; exact no_loop hg u huv
  refine hg 2 ![u, v] (by decide) ⟨by decide, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · intro i
    fin_cases i
    · simpa using huv
    · simpa using hvu

private lemma no_three_cycle {V : Type} {G : Digraph V} (hg : NoSmallCycle G)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) : ¬ G.Adj w u := by
  intro hwu
  have h1 : u ≠ v := by rintro rfl; exact no_loop hg u huv
  have h2 : v ≠ w := by rintro rfl; exact no_loop hg v hvw
  have h3 : w ≠ u := by rintro rfl; exact no_loop hg w hwu
  refine hg 3 ![u, v, w] le_rfl ⟨by decide, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm]
  · intro i
    fin_cases i
    · simpa using huv
    · simpa using hvw
    · simpa using hwu

private lemma no_cycle_of_strict_rank {V : Type} {D : Digraph V}
    (rk : V → ℕ) (hstep : ∀ u v, D.Adj u v → rk u < rk v) : IsAcyclic D := by
  intro m c ⟨hm, _, hadj⟩
  have hne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
    (fun j => rk (c j)) Finset.univ_nonempty
  have hlt : rk (c i) < rk (c (finRotate m i)) := hstep _ _ (hadj i)
  have hle : rk (c (finRotate m i)) ≤ rk (c i) := hi (finRotate m i) (Finset.mem_univ _)
  omega

private lemma cycle_const_of_le_rank {V : Type} {D : Digraph V}
    (rk : V → ℕ) (hstep : ∀ u v, D.Adj u v → rk u ≤ rk v)
    {m : ℕ} {c : Fin m → V} (hc : IsDirectedCycle D c) :
    ∀ i j : Fin m, rk (c i) = rk (c j) := by
  rcases hc with ⟨hm, _, hadj⟩
  have hle : ∀ i : Fin m, rk (c i) ≤ rk (c (finRotate m i)) := fun i => hstep _ _ (hadj i)
  have hsum : ∑ i : Fin m, rk (c (finRotate m i)) = ∑ i : Fin m, rk (c i) :=
    Equiv.sum_comp (finRotate m) (fun i => rk (c i))
  have hstep_eq : ∀ i : Fin m, rk (c i) = rk (c (finRotate m i)) := by
    have hall := (Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin m)))
      (fun i _ => hle i)).mp hsum.symm
    exact fun i => hall i (Finset.mem_univ i)
  cases m with
  | zero => omega
  | succ m' =>
    have hzero : ∀ i : Fin (m' + 1), rk (c 0) = rk (c i) := by
      intro ⟨k, hk⟩
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk' : k < m' + 1 := by omega
        have h1 : rk (c 0) = rk (c ⟨k, hk'⟩) := ih hk'
        have hrot : finRotate (m' + 1) ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := by
          rw [finRotate_apply]
          exact Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hk])
        rw [h1, hstep_eq ⟨k, hk'⟩, hrot]
    intro i j
    rw [← hzero i, ← hzero j]

private def induceDigraph {V : Type} (G : Digraph V) (S : Finset V) : Digraph {x : V // x ∈ S} where
  Adj u v := G.Adj u.1 v.1

private instance induceDigraph_decidableRel {V : Type} (G : Digraph V) [DecidableRel G.Adj]
    (S : Finset V) : DecidableRel (induceDigraph G S).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u.1 v.1))

private lemma induce_noSmallCycle {V : Type} {G : Digraph V} (hg : NoSmallCycle G) (S : Finset V) :
    NoSmallCycle (induceDigraph G S) := by
  intro m c hm ⟨h1, hinj, hadj⟩
  exact hg m (fun i => (c i).1) hm
    ⟨h1, fun a b hab => hinj (Subtype.ext hab), fun i => hadj i⟩

private lemma orderedNonEdges_induce {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (S : Finset V) :
    orderedNonEdges (induceDigraph G S) =
      ((S ×ˢ S).filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card := by
  unfold orderedNonEdges induceDigraph
  refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
    exact ⟨⟨p.1.2, p.2.2⟩, fun h => hp.1 (Subtype.ext h), hp.2.1, hp.2.2⟩
  · intro p _ q _ hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (Subtype.ext hpq.1) (Subtype.ext hpq.2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨(⟨p.1, hp.1.1⟩, ⟨p.2, hp.1.2⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hp.2.1 (congrArg Subtype.val h), hp.2.2.1, hp.2.2.2⟩

/-- General partition induction step: if `slot : V → ℕ` splits `V` into fibers of size `< |V|`
and `4 * |backArcs| ≤ |crossNonOrdered|`, then the IH on fibers yields a good feedback arc set. -/
private lemma hasGoodFAS_of_slot {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hg : NoSmallCycle G)
    (ih : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Digraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → NoSmallCycle H → HasGoodFAS H)
    (slot : V → ℕ)
    (hproper : ∀ k : ℕ, (univ.filter (fun v : V => slot v = k)).card < Fintype.card V)
    (hbound : 4 * ((univ ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2 ∧ slot p.2 < slot p.1)).card ≤
      ((univ ×ˢ univ).filter (fun p : V × V =>
        p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1 ∧ slot p.1 ≠ slot p.2)).card) :
    HasGoodFAS G := by
  let fiber (k : ℕ) : Finset V := univ.filter (fun v : V => slot v = k)
  have hfib : ∀ k : ℕ, ∃ Fk : Finset (V × V),
      (∀ p ∈ Fk, p.1 ∈ fiber k ∧ p.2 ∈ fiber k ∧ G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), (∀ i, c i ∈ fiber k) → ¬ IsDirectedCycle (deleteArcs G Fk) c) ∧
      4 * Fk.card ≤ ((fiber k ×ˢ fiber k).filter
        (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card := by
    intro k
    have hlt : Fintype.card {x : V // x ∈ fiber k} < Fintype.card V := by
      rw [Fintype.card_coe]
      exact hproper k
    obtain ⟨Fk', hFk'sub, hFk'ac, hFk'card⟩ :=
      ih {x : V // x ∈ fiber k} (induceDigraph G (fiber k)) hlt (induce_noSmallCycle hg (fiber k))
    let Fk : Finset (V × V) := Fk'.image (fun p => (p.1.1, p.2.1))
    refine ⟨Fk, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨q.1.2, q.2.2, hFk'sub q hq⟩
    · intro m c hcmem ⟨hm, hinj, hadj⟩
      refine hFk'ac m (fun i => ⟨c i, hcmem i⟩)
        ⟨hm, fun a b hab => hinj (congrArg Subtype.val hab), ?_⟩
      intro i
      have hi := hadj i
      refine ⟨hi.1, ?_⟩
      intro hmem
      exact hi.2 (Finset.mem_image.mpr
        ⟨(⟨c i, hcmem i⟩, ⟨c (finRotate m i), hcmem (finRotate m i)⟩), hmem, rfl⟩)
    · have hcard : Fk.card ≤ Fk'.card := Finset.card_image_le
      rw [orderedNonEdges_induce G (fiber k)] at hFk'card
      omega
  choose Fk hFk_sub hFk_ac hFk_card using hfib
  let ks : Finset ℕ := univ.image slot
  let back : Finset (V × V) :=
    (univ ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2 ∧ slot p.2 < slot p.1)
  let F : Finset (V × V) := back ∪ ks.biUnion Fk
  refine ⟨F, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hb | hf
    · exact (Finset.mem_filter.mp hb).2.1
    · obtain ⟨k, _, hpk⟩ := Finset.mem_biUnion.mp hf
      exact (hFk_sub k p hpk).2.2
  · intro m c hc
    have hle : ∀ u v, (deleteArcs G F).Adj u v → slot u ≤ slot v := by
      intro u v ⟨huv, hnotF⟩
      by_contra hlt
      push Not at hlt
      exact hnotF (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, huv, hlt⟩))
    have hconst := cycle_const_of_le_rank slot hle hc
    let i0 : Fin m := ⟨0, by have := hc.1; omega⟩
    let k0 : ℕ := slot (c i0)
    have hcmem : ∀ i : Fin m, c i ∈ fiber k0 := by
      intro i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconst i i0⟩
    refine hFk_ac k0 m c hcmem ⟨hc.1, hc.2.1, ?_⟩
    intro i
    have hi := hc.2.2 i
    refine ⟨hi.1, fun hmem => hi.2 (Finset.mem_union_right _ ?_)⟩
    exact Finset.mem_biUnion.mpr ⟨k0, Finset.mem_image.mpr ⟨c i0, Finset.mem_univ _, rfl⟩, hmem⟩
  · have hFcard : F.card ≤ back.card + ∑ k ∈ ks, (Fk k).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    have hsum_non :
        (∑ k ∈ ks, ((fiber k ×ˢ fiber k).filter
          (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card) +
        ((univ ×ˢ univ).filter (fun p : V × V =>
          p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1 ∧ slot p.1 ≠ slot p.2)).card =
        orderedNonEdges G := by
      let NE : Finset (V × V) :=
        (univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)
      have hNE_card : NE.card = orderedNonEdges G := rfl
      rw [← hNE_card]
      let same : Finset (V × V) := NE.filter (fun p => slot p.1 = slot p.2)
      let diff : Finset (V × V) := NE.filter (fun p => slot p.1 ≠ slot p.2)
      have hpart : same.card + diff.card = NE.card := by
        simpa [same, diff] using Finset.card_filter_add_card_filter_not
          (s := NE) (p := fun p : V × V => slot p.1 = slot p.2)
      have hdiff_eq : diff = (univ ×ˢ univ).filter (fun p : V × V =>
          p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1 ∧ slot p.1 ≠ slot p.2) := by
        ext ⟨u, v⟩
        simp [diff, NE, and_assoc]
      have hsame_eq : same = ks.biUnion (fun k => (fiber k ×ˢ fiber k).filter
          (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)) := by
        ext ⟨u, v⟩
        simp only [same, NE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_product, fiber, ks, Finset.mem_image]
        constructor
        · rintro ⟨⟨hne, h1, h2⟩, hslot⟩
          exact ⟨slot u, ⟨u, rfl⟩, ⟨rfl, hslot.symm⟩, hne, h1, h2⟩
        · rintro ⟨k, ⟨_, _⟩, ⟨hu, hv⟩, hne, h1, h2⟩
          exact ⟨⟨hne, h1, h2⟩, hu.trans hv.symm⟩
      have hdisj : Set.PairwiseDisjoint (ks : Set ℕ) (fun k => (fiber k ×ˢ fiber k).filter
          (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)) := by
        intro k1 _ k2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ⟨u, v⟩ h1 h2
        have hu1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).2
        have hu2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1).2
        exact hne (hu1.symm.trans hu2)
      rw [← hpart, ← hdiff_eq, hsame_eq, Finset.card_biUnion hdisj]
    have hsum4 : 4 * ∑ k ∈ ks, (Fk k).card ≤
        ∑ k ∈ ks, ((fiber k ×ˢ fiber k).filter
          (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => hFk_card k
    dsimp only [back] at hFcard
    omega

/-- Specialized 2-cut induction step: `S` nonempty proper with `2 * |E(T, S)| ≤ |Non(S, T)|`. -/
private lemma hasGoodFAS_of_two_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hg : NoSmallCycle G)
    (ih : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Digraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → NoSmallCycle H → HasGoodFAS H)
    (S : Finset V) (hS0 : 0 < S.card) (hSlt : S.card < Fintype.card V)
    (hcut : 2 * (((univ \ S) ×ˢ S).filter (fun p : V × V => G.Adj p.1 p.2)).card ≤
      ((S ×ˢ (univ \ S)).filter (fun p : V × V => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card) :
    HasGoodFAS G := by
  let slot : V → ℕ := fun v => if v ∈ S then 0 else 1
  have hproper : ∀ k : ℕ, (univ.filter (fun v : V => slot v = k)).card < Fintype.card V := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      have heq : univ.filter (fun v : V => slot v = 0) = S := by
        ext v; simp [slot]
      rw [heq]; exact hSlt
    · by_cases hk1 : k = 1
      · subst hk1
        have heq : univ.filter (fun v : V => slot v = 1) = univ \ S := by
          ext v; simp [slot]
        rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
        omega
      · have heq : univ.filter (fun v : V => slot v = k) = ∅ := by
          ext v; simp [slot]; split_ifs <;> omega
        rw [heq, Finset.card_empty]
        omega
  have hback_eq :
      (univ ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2 ∧ slot p.2 < slot p.1) =
      ((univ \ S) ×ˢ S).filter (fun p : V × V => G.Adj p.1 p.2) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_sdiff, slot]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
  have hcross_eq :
      ((univ ×ˢ univ).filter (fun p : V × V =>
        p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1 ∧ slot p.1 ≠ slot p.2)).card =
      2 * ((S ×ˢ (univ \ S)).filter (fun p : V × V => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card := by
    let P1 := (S ×ˢ (univ \ S)).filter (fun p : V × V => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)
    let P2 := ((univ \ S) ×ˢ S).filter (fun p : V × V => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)
    have hunion : (univ ×ˢ univ).filter (fun p : V × V =>
        p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1 ∧ slot p.1 ≠ slot p.2) = P1 ∪ P2 := by
      ext ⟨u, v⟩
      simp only [P1, P2, Finset.mem_filter, Finset.mem_union, Finset.mem_product, Finset.mem_univ,
        true_and, Finset.mem_sdiff, slot]
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · simp [hu, hv]
      · have hne : u ≠ v := fun h => hv (h ▸ hu)
        simp [hu, hv, hne]
      · have hne : u ≠ v := fun h => hu (h ▸ hv)
        simp [hu, hv, hne]
      · simp [hu, hv]
    have hdisj : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]
      intro ⟨u, v⟩ h1 h2
      have hu1 := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
      have hu2 := (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1).2
      exact hu2 hu1
    have hcard2 : P2.card = P1.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨u, v⟩ h
        simp only [P1, P2, Finset.mem_filter, Finset.mem_product] at h ⊢
        exact ⟨⟨h.1.2, h.1.1⟩, h.2.2, h.2.1⟩
      · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro ⟨u, v⟩ h
        simp only [P1, P2, Finset.mem_filter, Finset.mem_product] at h ⊢
        exact ⟨(v, u), ⟨⟨h.1.2, h.1.1⟩, h.2.2, h.2.1⟩, rfl⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard2, two_mul]
  refine hasGoodFAS_of_slot G hg ih slot hproper ?_
  rw [hback_eq, hcross_eq]
  omega

/-- Base case `n ≤ 3`: a triangle-free digraph on at most 3 vertices is acyclic. -/
private lemma hasGoodFAS_le_three {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hg : NoSmallCycle G) (hn : Fintype.card V ≤ 3) :
    HasGoodFAS G := by
  refine ⟨∅, by simp, ?_, by simp⟩
  intro m c hc
  have hm : m ≤ 3 := by
    have hcard : Fintype.card (Fin m) ≤ Fintype.card V := Fintype.card_le_of_injective c hc.2.1
    rw [Fintype.card_fin] at hcard
    omega
  exact hg m c hm ⟨hc.1, hc.2.1, fun i => (hc.2.2 i).1⟩

/-- Base case `n = 4`. -/
private lemma hasGoodFAS_eq_four {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hg : NoSmallCycle G) (hn : Fintype.card V = 4) :
    HasGoodFAS G := by
  by_cases hac : IsAcyclic G
  · refine ⟨∅, by simp, ?_, by simp⟩
    intro m c hc
    exact hac m c ⟨hc.1, hc.2.1, fun i => (hc.2.2 i).1⟩
  · unfold IsAcyclic at hac
    push Not at hac
    obtain ⟨m, c, hc⟩ := hac
    have hm_le : m ≤ 4 := by
      have hcard := Fintype.card_le_of_injective c hc.2.1
      rw [Fintype.card_fin] at hcard
      omega
    have hm_gt : 3 < m := by
      by_contra hle
      exact hg m c (by omega) hc
    have hm4 : m = 4 := by omega
    subst hm4
    have hbij : Function.Bijective c :=
      (Fintype.bijective_iff_injective_and_card c).mpr ⟨hc.2.1, by simp [hn]⟩
    have h01 : G.Adj (c 0) (c 1) := by simpa using hc.2.2 0
    have h12 : G.Adj (c 1) (c 2) := by simpa using hc.2.2 1
    have h23 : G.Adj (c 2) (c 3) := by simpa using hc.2.2 2
    have h30 : G.Adj (c 3) (c 0) := by simpa using hc.2.2 3
    have h02 : ¬ G.Adj (c 0) (c 2) := fun h => no_three_cycle hg h h23 h30
    have h20 : ¬ G.Adj (c 2) (c 0) := fun h => no_three_cycle hg h01 h12 h
    have h13 : ¬ G.Adj (c 1) (c 3) := fun h => no_three_cycle hg h h30 h01
    have h31 : ¬ G.Adj (c 3) (c 1) := fun h => no_three_cycle hg h12 h23 h
    let e : Fin 4 ≃ V := Equiv.ofBijective c hbij
    let rk : V → ℕ := fun v => (![3, 0, 1, 2] : Fin 4 → ℕ) (e.symm v)
    refine ⟨{(c 0, c 1)}, by simp [h01], ?_, ?_⟩
    · apply no_cycle_of_strict_rank rk
      intro u v ⟨huv, hnot⟩
      obtain ⟨i, rfl⟩ := hbij.2 u
      obtain ⟨j, rfl⟩ := hbij.2 v
      have hsym : ∀ k : Fin 4, e.symm (c k) = k := fun k => e.symm_apply_apply k
      dsimp only [rk]
      rw [hsym i, hsym j]
      fin_cases i <;> fin_cases j <;> simp_all
      all_goals first
        | exact False.elim (no_loop hg _ huv)
        | exact False.elim (no_two_cycle hg h01 huv)
        | exact False.elim (no_two_cycle hg h12 huv)
        | exact False.elim (no_two_cycle hg h23 huv)
        | exact False.elim (no_two_cycle hg h30 huv)
    · have hsub : ({(c 0, c 2), (c 2, c 0), (c 1, c 3), (c 3, c 1)} : Finset (V × V)) ⊆
          (Finset.univ : Finset (V × V)).filter
            (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        · exact ⟨fun h => by have := hc.2.1 h; omega, h02, h20⟩
        · exact ⟨fun h => by have := hc.2.1 h; omega, h20, h02⟩
        · exact ⟨fun h => by have := hc.2.1 h; omega, h13, h31⟩
        · exact ⟨fun h => by have := hc.2.1 h; omega, h31, h13⟩
      have h4card : ({(c 0, c 2), (c 2, c 0), (c 1, c 3), (c 3, c 1)} : Finset (V × V)).card = 4 := by
        have hne : ∀ i j : Fin 4, i ≠ j → c i ≠ c j := fun i j hij h => hij (hc.2.1 h)
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne 1 3 (by decide)]
        · simp [hne 2 1 (by decide), hne 2 3 (by decide)]
        · simp [hne 0 2 (by decide), hne 0 1 (by decide), hne 0 3 (by decide)]
      have hle := Finset.card_le_card hsub
      rw [h4card] at hle
      simpa [orderedNonEdges] using hle

private def outSet {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  univ.filter (fun u => G.Adj v u)

private def inSet {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  univ.filter (fun u => G.Adj u v)

private def nonSet {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (v : V) : Finset V :=
  univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u ∧ ¬ G.Adj u v)

private def arcsBetween {V : Type} (G : Digraph V) [DecidableRel G.Adj] (X Y : Finset V) : ℕ :=
  ((X ×ˢ Y).filter (fun p : V × V => G.Adj p.1 p.2)).card

private def nonBetween {V : Type} (G : Digraph V) [DecidableRel G.Adj] (X Y : Finset V) : ℕ :=
  ((X ×ˢ Y).filter (fun p : V × V => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card

private lemma deg_partition {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hg : NoSmallCycle G) (v : V) :
    (outSet G v).card + (inSet G v).card + (nonSet G v).card + 1 = Fintype.card V := by
  have h1 : Disjoint (outSet G v) (inSet G v) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact no_two_cycle hg (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have h2 : Disjoint (outSet G v ∪ inSet G v) (nonSet G v) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    have hn := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with ho | hi
    · exact hn.2.1 (Finset.mem_filter.mp ho).2
    · exact hn.2.2 (Finset.mem_filter.mp hi).2
  have h3 : Disjoint ((outSet G v ∪ inSet G v) ∪ nonSet G v) {v} := by
    rw [Finset.disjoint_singleton_right]
    intro hv
    rcases Finset.mem_union.mp hv with hoi | hn
    · rcases Finset.mem_union.mp hoi with ho | hi
      · exact no_loop hg v (Finset.mem_filter.mp ho).2
      · exact no_loop hg v (Finset.mem_filter.mp hi).2
    · exact (Finset.mem_filter.mp hn).2.1 rfl
  have hunion : ((outSet G v ∪ inSet G v) ∪ nonSet G v) ∪ {v} = univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_univ, iff_true,
      outSet, inSet, nonSet, Finset.mem_filter, true_and]
    by_cases huv : u = v
    · exact Or.inr huv
    · by_cases hvo : G.Adj v u
      · exact Or.inl (Or.inl (Or.inl hvo))
      · by_cases hvi : G.Adj u v
        · exact Or.inl (Or.inl (Or.inr hvi))
        · exact Or.inl (Or.inr ⟨huv, hvo, hvi⟩)
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint h3, Finset.card_union_of_disjoint h2,
    Finset.card_union_of_disjoint h1, Finset.card_singleton, Finset.card_univ] at hcard
  exact hcard

private lemma no_arc_out_in {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (hg : NoSmallCycle G) (v : V) :
    ∀ x ∈ outSet G v, ∀ y ∈ inSet G v, ¬ G.Adj x y := by
  intro x hx y hy hxy
  exact no_three_cycle hg (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2

private lemma nonBetween_comm {V : Type} (G : Digraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    nonBetween G X Y = nonBetween G Y X := by
  unfold nonBetween
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨u, v⟩ h
    simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2.2, h.2.1⟩
  · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro ⟨u, v⟩ h
    simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
    exact ⟨(v, u), ⟨⟨h.1.2, h.1.1⟩, h.2.2, h.2.1⟩, rfl⟩

private lemma orderedNonEdges_eq_sum_nonDeg {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] :
    orderedNonEdges G = ∑ v : V, (nonSet G v).card := by
  unfold orderedNonEdges nonSet
  have h1 : ((univ : Finset (V × V)).filter
      (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card =
      ∑ v : V, (univ.filter (fun u : V => v ≠ u ∧ ¬ G.Adj v u ∧ ¬ G.Adj u v)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro ⟨u, v⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at h ⊢
      exact h
    · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      exact Prod.ext h.1 h.2
    · intro ⟨u, v⟩ h
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at h
      exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  rw [h1]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  ext u
  simp [ne_comm]

private lemma even_orderedNonEdges {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] : Even (orderedNonEdges G) := by
  unfold orderedNonEdges
  let S := (univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)
  have hmem : ∀ p ∈ S, (p.2, p.1) ∈ S := by
    intro ⟨u, v⟩ hp
    have h := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1.symm, h.2.2, h.2.1⟩
  let Q : Finset (Sym2 V) := S.image (fun p => s(p.1, p.2))
  have hfib : ∀ e ∈ Q, (S.filter (fun p => s(p.1, p.2) = e)).card = 2 := by
    intro e he
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
    have hneuv : u ≠ v := (Finset.mem_filter.mp huv).2.1
    have hset : S.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        Sym2.eq_iff]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hmem (b, a) huv, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, Finset.card_pair (fun h => hneuv (congrArg Prod.fst h))]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun p : V × V => s(p.1, p.2))
    (s := S) (t := Q) (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
  exact ⟨Q.card, by dsimp only [orderedNonEdges, S] at hsum ⊢; omega⟩

/-- Finite verification for `nondeg2_algebra` over all 1,716 tuples with sum `≤ 7`. -/
private def nondeg2AllOk : Bool :=
  (List.range 8).all fun a11 =>
    (List.range (8 - a11)).all fun a10 =>
      (List.range (8 - a11 - a10)).all fun a01 =>
        (List.range (8 - a11 - a10 - a01)).all fun b11 =>
          (List.range (8 - a11 - a10 - a01 - b11)).all fun b10 =>
            (List.range (8 - a11 - a10 - a01 - b11 - b10)).all fun b01 =>
              let g := a11 * b11 + a11 * (b10 + b01) + b11 * (a10 + a01) + a10 * b10 + a01 * b01
              let arcOk :=
                3 + g + b01 ≤ 2 * (2 * b11 + b10 + b01) &&
                3 + g + a10 ≤ 2 * (2 * a11 + a10 + a01) &&
                2 + g ≤ 2 * (a11 + a10 + b11 + b01) &&
                2 + g + a10 + b01 ≤ 2 * (a11 + a01 + b11 + b10 + 1)
              let nonOk :=
                3 + g ≤ 2 * (2 * b11 + b10 + b01) &&
                3 + g ≤ 2 * (2 * a11 + a10 + a01) &&
                3 + g ≤ 2 * (a11 + a10 + b11 + b01) &&
                3 + g ≤ 2 * (a11 + a01 + b11 + b10)
              let good := decide (a10 = 0 ∧ a01 = 0 ∧ b10 = 0 ∧ b01 = 0 ∧ a11 = b11 ∧ 1 ≤ a11)
              (!arcOk || good) && (!nonOk || good)

private lemma nondeg2AllOk_true : nondeg2AllOk = true := by
  decide +kernel

/-- Core algebraic step for `|C(v)| = 2` (for `n ≤ 10`, so `a11 + a10 + a01 + b11 + b10 + b01 ≤ 7`). -/
private lemma nondeg2_algebra (a11 a10 a01 b11 b10 b01 gAB gAw1 gAw2 gBw1 gBw2 e12 g12 : ℕ)
    (hsum_le : a11 + a10 + a01 + b11 + b10 + b01 ≤ 7)
    (hmode : (e12 = 1 ∧ g12 = 0 ∧ a10 ≤ gAw2 ∧ b01 ≤ gBw1) ∨ (e12 = 0 ∧ g12 = 1))
    (hgAB : a11 * b11 + a11 * (b10 + b01) + b11 * (a10 + a01) + a10 * b10 + a01 * b01 ≤ gAB)
    (hc1 : 3 + gAB + gBw1 + gBw2 ≤ 2 * (2 * b11 + b10 + b01))
    (hc2 : 3 + gAB + gAw1 + gAw2 ≤ 2 * (2 * a11 + a10 + a01))
    (hc3 : 2 + gAB + g12 + gAw1 + gBw2 ≤ 2 * (a11 + a10 + b11 + b01))
    (hc4 : 2 + gAB + g12 + gAw2 + gBw1 ≤ 2 * (a11 + a01 + b11 + b10 + e12)) :
    a10 = 0 ∧ a01 = 0 ∧ b10 = 0 ∧ b01 = 0 ∧ a11 = b11 ∧ 1 ≤ a11 ∧
      gAw1 + gAw2 ≤ 1 ∧ gBw1 + gBw2 ≤ 1 := by
  have h0 := List.all_eq_true.mp nondeg2AllOk_true a11 (List.mem_range.mpr (by omega))
  have h1 := List.all_eq_true.mp h0 a10 (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 a01 (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 b11 (List.mem_range.mpr (by omega))
  have h4 := List.all_eq_true.mp h3 b10 (List.mem_range.mpr (by omega))
  have h5 := List.all_eq_true.mp h4 b01 (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true] at h5
  have hgood : a10 = 0 ∧ a01 = 0 ∧ b10 = 0 ∧ b01 = 0 ∧ a11 = b11 ∧ 1 ≤ a11 := by
    rcases hmode with ⟨rfl, rfl, ha10_le, hb01_le⟩ | ⟨rfl, rfl⟩
    · have hok :
          (decide (3 + (a11 * b11 + a11 * (b10 + b01) + b11 * (a10 + a01) + a10 * b10 + a01 * b01) + b01 ≤ 2 * (2 * b11 + b10 + b01)) &&
           decide (3 + (a11 * b11 + a11 * (b10 + b01) + b11 * (a10 + a01) + a10 * b10 + a01 * b01) + a10 ≤ 2 * (2 * a11 + a10 + a01)) &&
           decide (2 + (a11 * b11 + a11 * (b10 + b01) + b11 * (a10 + a01) + a10 * b10 + a01 * b01) ≤ 2 * (a11 + a10 + b11 + b01)) &&
           decide (2 + (a11 * b11 + a11 * (b10 + b01) + b11 * (a10 + a01) + a10 * b10 + a01 * b01) + a10 + b01 ≤ 2 * (a11 + a01 + b11 + b10 + 1))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_iff]
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      have hstep := h5.1
      rw [hok] at hstep
      simpa using hstep
    · have hok :
          (decide (3 + (a11 * b11 + a11 * (b10 + b01) + b11 * (a10 + a01) + a10 * b10 + a01 * b01) ≤ 2 * (2 * b11 + b10 + b01)) &&
           decide (3 + (a11 * b11 + a11 * (b10 + b01) + b11 * (a10 + a01) + a10 * b10 + a01 * b01) ≤ 2 * (2 * a11 + a10 + a01)) &&
           decide (3 + (a11 * b11 + a11 * (b10 + b01) + b11 * (a10 + a01) + a10 * b10 + a01 * b01) ≤ 2 * (a11 + a10 + b11 + b01)) &&
           decide (3 + (a11 * b11 + a11 * (b10 + b01) + b11 * (a10 + a01) + a10 * b10 + a01 * b01) ≤ 2 * (a11 + a01 + b11 + b10))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_iff]
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      have hstep := h5.2
      rw [hok] at hstep
      simpa using hstep
  rcases hgood with ⟨rfl, rfl, rfl, rfl, rfl, ha1⟩
  have ha3 : a11 ≤ 3 := by omega
  have hg_bound : a11 * a11 ≤ gAB := by simpa using hgAB
  have hsq : 4 * a11 ≤ a11 * a11 + 4 := by interval_cases a11 <;> decide
  exact ⟨rfl, rfl, rfl, rfl, rfl, ha1, by omega, by omega⟩

/-- Finite verification that no orientation of `C_6` admits 4 upward-closed cuts of sizes
in `{2, 3, 4}` giving every vertex of `C_6` total in-degree `≥ 2` and out-degree `≥ 2`. -/
private def c6AdjBool (bits i j : ℕ) : Bool :=
  if (i + 1) % 6 = j then (bits / 2 ^ i) % 2 = 1
  else if (j + 1) % 6 = i then (bits / 2 ^ j) % 2 = 0
  else false

private def c6Popcount (mask : ℕ) : ℕ :=
  (List.range 6).countP (fun i => (mask / 2 ^ i) % 2 = 1)

private def c6ValidMask (bits mask : ℕ) : Bool :=
  let pc := c6Popcount mask
  decide (2 ≤ pc ∧ pc ≤ 4) &&
  (List.range 6).all fun i =>
    if (mask / 2 ^ i) % 2 = 1 then
      (List.range 6).all fun j =>
        if c6AdjBool bits i j then (mask / 2 ^ j) % 2 = 1 else true
    else true

private def c6QuadOk (bits a0 a1 a2 a3 : ℕ) : Bool :=
  (List.range 6).all fun i =>
    let inR := (List.range 6).countP (fun j => c6AdjBool bits j i)
    let outR := (List.range 6).countP (fun j => c6AdjBool bits i j)
    let cntA :=
      (if (a0 / 2 ^ i) % 2 = 1 then 1 else 0) +
      (if (a1 / 2 ^ i) % 2 = 1 then 1 else 0) +
      (if (a2 / 2 ^ i) % 2 = 1 then 1 else 0) +
      (if (a3 / 2 ^ i) % 2 = 1 then 1 else 0)
    decide (2 ≤ inR + cntA ∧ 2 ≤ outR + (4 - cntA))

private def c6NoSolution : Bool :=
  (List.range 64).all fun bits =>
    let valid := (List.range 64).filter (c6ValidMask bits)
    valid.all fun a0 =>
      valid.all fun a1 =>
        if a1 < a0 then true
        else valid.all fun a2 =>
          if a2 < a1 then true
          else valid.all fun a3 =>
            if a3 < a2 then true
            else !c6QuadOk bits a0 a1 a2 a3

private lemma c6NoSolution_true : c6NoSolution = true := by
  decide +kernel

private lemma c6QuadOk_congr (bits a0 a1 a2 a3 b0 b1 b2 b3 : ℕ)
    (h : ∀ i : ℕ,
      (if (a0 / 2 ^ i) % 2 = 1 then 1 else 0) +
      (if (a1 / 2 ^ i) % 2 = 1 then 1 else 0) +
      (if (a2 / 2 ^ i) % 2 = 1 then 1 else 0) +
      (if (a3 / 2 ^ i) % 2 = 1 then 1 else 0) =
      (if (b0 / 2 ^ i) % 2 = 1 then 1 else 0) +
      (if (b1 / 2 ^ i) % 2 = 1 then 1 else 0) +
      (if (b2 / 2 ^ i) % 2 = 1 then 1 else 0) +
      (if (b3 / 2 ^ i) % 2 = 1 then 1 else 0)) :
    c6QuadOk bits a0 a1 a2 a3 = c6QuadOk bits b0 b1 b2 b3 := by
  unfold c6QuadOk
  congr 1
  funext i
  dsimp only
  rw [h i]

private lemma c6_no_valid_quad (bits a0 a1 a2 a3 : ℕ) (hbits : bits < 64)
    (ha0 : a0 < 64) (ha1 : a1 < 64) (ha2 : a2 < 64) (ha3 : a3 < 64)
    (hv0 : c6ValidMask bits a0 = true) (hv1 : c6ValidMask bits a1 = true)
    (hv2 : c6ValidMask bits a2 = true) (hv3 : c6ValidMask bits a3 = true)
    (hok : c6QuadOk bits a0 a1 a2 a3 = true) : False := by
  have hperm : ∀ b0 b1 b2 b3 : ℕ, b0 < 64 → b1 < 64 → b2 < 64 → b3 < 64 →
      b0 ≤ b1 → b1 ≤ b2 → b2 ≤ b3 →
      c6ValidMask bits b0 = true → c6ValidMask bits b1 = true →
      c6ValidMask bits b2 = true → c6ValidMask bits b3 = true →
      c6QuadOk bits b0 b1 b2 b3 = true → False := by
    intro b0 b1 b2 b3 hb0 hb1 hb2 hb3 h01 h12 h23 w0 w1 w2 w3 wok
    have hall := List.all_eq_true.mp c6NoSolution_true bits (List.mem_range.mpr hbits)
    dsimp only at hall
    set valid := (List.range 64).filter (c6ValidMask bits)
    have hm0 : b0 ∈ valid := List.mem_filter.mpr ⟨List.mem_range.mpr hb0, w0⟩
    have hm1 : b1 ∈ valid := List.mem_filter.mpr ⟨List.mem_range.mpr hb1, w1⟩
    have hm2 : b2 ∈ valid := List.mem_filter.mpr ⟨List.mem_range.mpr hb2, w2⟩
    have hm3 : b3 ∈ valid := List.mem_filter.mpr ⟨List.mem_range.mpr hb3, w3⟩
    have h1 := List.all_eq_true.mp hall b0 hm0
    have h2 := List.all_eq_true.mp h1 b1 hm1
    rw [if_neg (by omega : ¬ b1 < b0)] at h2
    have h3 := List.all_eq_true.mp h2 b2 hm2
    rw [if_neg (by omega : ¬ b2 < b1)] at h3
    have h4 := List.all_eq_true.mp h3 b3 hm3
    rw [if_neg (by omega : ¬ b3 < b2), wok] at h4
    exact Bool.false_ne_true h4
  let s1 := if a0 ≤ a1 then (a0, a1) else (a1, a0)
  have hs1 : s1.1 ≤ s1.2 ∧ s1.1 < 64 ∧ s1.2 < 64 ∧
      c6ValidMask bits s1.1 = true ∧ c6ValidMask bits s1.2 = true ∧
      c6QuadOk bits s1.1 s1.2 a2 a3 = true := by
    dsimp only [s1]
    split_ifs with h
    · exact ⟨h, ha0, ha1, hv0, hv1, hok⟩
    · exact ⟨by omega, ha1, ha0, hv1, hv0,
        by rw [c6QuadOk_congr bits a1 a0 a2 a3 a0 a1 a2 a3 (fun i => by omega)]; exact hok⟩
  obtain ⟨h1le, hs1a, hs1b, w1a, w1b, ok1⟩ := hs1
  let s2 := if a2 ≤ a3 then (a2, a3) else (a3, a2)
  have hs2 : s2.1 ≤ s2.2 ∧ s2.1 < 64 ∧ s2.2 < 64 ∧
      c6ValidMask bits s2.1 = true ∧ c6ValidMask bits s2.2 = true ∧
      c6QuadOk bits s1.1 s1.2 s2.1 s2.2 = true := by
    dsimp only [s2]
    split_ifs with h
    · exact ⟨h, ha2, ha3, hv2, hv3, ok1⟩
    · exact ⟨by omega, ha3, ha2, hv3, hv2,
        by rw [c6QuadOk_congr bits s1.1 s1.2 a3 a2 s1.1 s1.2 a2 a3 (fun i => by omega)]; exact ok1⟩
  obtain ⟨h2le, hs2a, hs2b, w2a, w2b, ok2⟩ := hs2
  by_cases hA : s1.2 ≤ s2.1
  · exact hperm s1.1 s1.2 s2.1 s2.2 hs1a hs1b hs2a hs2b h1le hA h2le w1a w1b w2a w2b ok2
  · by_cases hB : s2.2 ≤ s1.1
    · exact hperm s2.1 s2.2 s1.1 s1.2 hs2a hs2b hs1a hs1b h2le hB h1le w2a w2b w1a w1b
        (by rw [c6QuadOk_congr bits s2.1 s2.2 s1.1 s1.2 s1.1 s1.2 s2.1 s2.2 (fun i => by omega)]; exact ok2)
    · by_cases hC : s1.1 ≤ s2.1
      · by_cases hD : s1.2 ≤ s2.2
        · exact hperm s1.1 s2.1 s1.2 s2.2 hs1a hs2a hs1b hs2b hC (by omega) hD w1a w2a w1b w2b
            (by rw [c6QuadOk_congr bits s1.1 s2.1 s1.2 s2.2 s1.1 s1.2 s2.1 s2.2 (fun i => by omega)]; exact ok2)
        · exact hperm s1.1 s2.1 s2.2 s1.2 hs1a hs2a hs2b hs1b hC h2le (by omega) w1a w2a w2b w1b
            (by rw [c6QuadOk_congr bits s1.1 s2.1 s2.2 s1.2 s1.1 s1.2 s2.1 s2.2 (fun i => by omega)]; exact ok2)
      · by_cases hD : s1.2 ≤ s2.2
        · exact hperm s2.1 s1.1 s1.2 s2.2 hs2a hs1a hs1b hs2b (by omega) h1le hD w2a w1a w1b w2b
            (by rw [c6QuadOk_congr bits s2.1 s1.1 s1.2 s2.2 s1.1 s1.2 s2.1 s2.2 (fun i => by omega)]; exact ok2)
        · exact hperm s2.1 s1.1 s2.2 s1.2 hs2a hs1a hs2b hs1b (by omega) (by omega) (by omega) w2a w1a w2b w1b
            (by rw [c6QuadOk_congr bits s2.1 s1.1 s2.2 s1.2 s1.1 s1.2 s2.1 s2.2 (fun i => by omega)]; exact ok2)

private def bitOf6 (f : Fin 6 → Bool) : ℕ :=
  (if f 0 then 1 else 0) + 2 * ((if f 1 then 1 else 0) +
  2 * ((if f 2 then 1 else 0) + 2 * ((if f 3 then 1 else 0) +
  2 * ((if f 4 then 1 else 0) + 2 * (if f 5 then 1 else 0)))))

private lemma bitOf6_lt (f : Fin 6 → Bool) : bitOf6 f < 64 := by
  unfold bitOf6
  generalize f 0 = b0; generalize f 1 = b1; generalize f 2 = b2
  generalize f 3 = b3; generalize f 4 = b4; generalize f 5 = b5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

private lemma bitOf6_aux (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    (((if b0 then 1 else 0) + 2 * ((if b1 then 1 else 0) +
      2 * ((if b2 then 1 else 0) + 2 * ((if b3 then 1 else 0) +
      2 * ((if b4 then 1 else 0) + 2 * (if b5 then 1 else 0)))))) / 2 ^ i.val) % 2 =
    if (![b0, b1, b2, b3, b4, b5] i) then 1 else 0 := by
  fin_cases i <;>
    (cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide)

private lemma bitOf6_test (f : Fin 6 → Bool) (i : Fin 6) :
    (bitOf6 f / 2 ^ i.val) % 2 = if f i then 1 else 0 := by
  have h := bitOf6_aux (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) i
  have hf : ![f 0, f 1, f 2, f 3, f 4, f 5] i = f i := by fin_cases i <;> rfl
  rw [hf] at h
  exact h

private lemma countP_range6 (p : ℕ → Bool) :
    (List.range 6).countP p = ∑ i : Fin 6, if p i.val then 1 else 0 := by
  rw [Fin.sum_univ_six]
  simp only [List.range_succ, List.range_zero, List.countP_append, List.countP_cons,
    List.countP_nil, List.nil_append]
  change _ = (if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0) +
    (if p 3 then 1 else 0) + (if p 4 then 1 else 0) + (if p 5 then 1 else 0)
  generalize p 0 = b0; generalize p 1 = b1; generalize p 2 = b2
  generalize p 3 = b3; generalize p 4 = b4; generalize p 5 = b5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

/-- Helper: cardinality of the 6 ordered distinct pairs from 3 distinct elements. -/
private lemma card_six_pairs {α : Type} [DecidableEq α] (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({(a, b), (b, a), (a, c), (c, a), (b, c), (c, b)} : Finset (α × α)).card = 6 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hbc]
  · simp [hab, hbc.symm]
  · simp [hab, hac]
  · simp [hab.symm, hac, hbc]
  · simp [hab, hac, hbc]

/-- Helper: in a 3-regular symmetric irreflexive graph `N` on 10 vertices with at least 5
triangles, there exists a 4-clique `K`. -/
private lemma exists_K4_of_five_triangles {V : Type} [Fintype V] [DecidableEq V]
    (N : V → V → Prop) [DecidableRel N]
    (hirr : ∀ v, ¬ N v v) (hsym : ∀ u v, N u v → N v u)
    (hcard : Fintype.card V = 10)
    (hreg : ∀ v, (univ.filter (N v)).card = 3)
    (ht5 : 5 ≤ ((univ : Finset V).powersetCard 3 |>.filter
      (fun s => ∀ x ∈ s, ∀ y ∈ s, x ≠ y → N x y)).card) :
    ∃ K : Finset V, K.card = 4 ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → N x y := by
  classical
  by_contra hnoK4
  let T0 : Finset (Finset V) := (univ : Finset V).powersetCard 3 |>.filter
    (fun s => ∀ x ∈ s, ∀ y ∈ s, x ≠ y → N x y)
  let tri (v : V) : ℕ := (T0.filter (fun s => v ∈ s)).card
  have hsum_tri : ∑ v : V, tri v = 3 * T0.card := by
    have h1 : ∑ v : V, (T0.filter (fun s => v ∈ s)).card = ∑ s ∈ T0, s.card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp
    rw [h1]
    have h3 : ∀ s ∈ T0, s.card = 3 := fun s hs =>
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
  have htri_eq_edges : ∀ v : V,
      2 * tri v = (((univ.filter (N v)) ×ˢ (univ.filter (N v))).filter
        (fun p : V × V => N p.1 p.2)).card := by
    intro v
    let Nv := univ.filter (N v)
    let E := (Nv ×ˢ Nv).filter (fun p : V × V => N p.1 p.2)
    let Tv := T0.filter (fun s => v ∈ s)
    have hmap : ∀ p ∈ E, ({v, p.1, p.2} : Finset V) ∈ Tv := by
      intro ⟨x, y⟩ hp
      simp only [E, Nv, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      have hxv : x ≠ v := fun h => hirr v (h ▸ hp.1.1)
      have hyv : y ≠ v := fun h => hirr v (h ▸ hp.1.2)
      have hxy : x ≠ y := fun h => hirr x (h ▸ hp.2)
      have hc3 : ({v, x, y} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hxy]
        · simp [hxv.symm, hyv.symm]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hc3⟩, ?_⟩, by simp⟩
      intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact hp.1.1
      · exact hp.1.2
      · exact hsym _ _ hp.1.1
      · exact (hab rfl).elim
      · exact hp.2
      · exact hsym _ _ hp.1.2
      · exact hsym _ _ hp.2
      · exact (hab rfl).elim
    have hfib : ∀ s ∈ Tv, (E.filter (fun p => ({v, p.1, p.2} : Finset V) = s)).card = 2 := by
      intro s hs
      have hT := Finset.mem_filter.mp hs
      have hs3 : s.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT.1).1).2
      have hcl : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → N a b := (Finset.mem_filter.mp hT.1).2
      have herase : (s.erase v).card = 2 := by rw [Finset.card_erase_of_mem hT.2, hs3]
      obtain ⟨x, y, hxy, hse⟩ := Finset.card_eq_two.mp herase
      have hxm : x ∈ s.erase v := by rw [hse]; simp
      have hym : y ∈ s.erase v := by rw [hse]; simp
      have hx : x ∈ s := Finset.mem_of_mem_erase hxm
      have hy : y ∈ s := Finset.mem_of_mem_erase hym
      have hxv : x ≠ v := (Finset.mem_erase.mp hxm).1
      have hyv : y ≠ v := (Finset.mem_erase.mp hym).1
      have hs_eq : s = {v, x, y} := by rw [← Finset.insert_erase hT.2, hse]
      have hxyE : (x, y) ∈ E := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl v hT.2 x hx hxv.symm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl v hT.2 y hy hyv.symm⟩⟩, hcl x hx y hy hxy⟩
      have hyxE : (y, x) ∈ E := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl v hT.2 y hy hyv.symm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl v hT.2 x hx hxv.symm⟩⟩, hcl y hy x hx hxy.symm⟩
      have hfeq : E.filter (fun p => ({v, p.1, p.2} : Finset V) = s) = {(x, y), (y, x)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hpE, hset⟩
          have ha_ne_v : a ≠ v := fun h => hirr v (h ▸ (Finset.mem_filter.mp (Finset.mem_product.mp
            (Finset.mem_filter.mp hpE).1).1).2)
          have hb_ne_v : b ≠ v := fun h => hirr v (h ▸ (Finset.mem_filter.mp (Finset.mem_product.mp
            (Finset.mem_filter.mp hpE).1).2).2)
          have hab : a ≠ b := fun h => hirr a (h ▸ (Finset.mem_filter.mp hpE).2)
          have ha_mem : a ∈ ({x, y} : Finset V) := by
            rw [← hse, Finset.mem_erase]; exact ⟨ha_ne_v, by rw [← hset]; simp⟩
          have hb_mem : b ∈ ({x, y} : Finset V) := by
            rw [← hse, Finset.mem_erase]; exact ⟨hb_ne_v, by rw [← hset]; simp⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
          rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hab rfl).elim
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hxyE, hs_eq.symm⟩
          · exact ⟨hyxE, by rw [hs_eq]; ext z; simp; tauto⟩
      rw [hfeq, Finset.card_pair (fun h => hxy (congrArg Prod.fst h))]
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun p : V × V => ({v, p.1, p.2} : Finset V))
      (s := E) (t := Tv) hmap
    rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have htri_le2 : ∀ v : V, tri v ≤ 2 := by
    intro v
    obtain ⟨x, y, z, hxy, hxz, hyz, hNv⟩ := Finset.card_eq_three.mp (hreg v)
    have hvx : N v x := (Finset.mem_filter.mp (show x ∈ univ.filter (N v) by rw [hNv]; simp)).2
    have hvy : N v y := (Finset.mem_filter.mp (show y ∈ univ.filter (N v) by rw [hNv]; simp)).2
    have hvz : N v z := (Finset.mem_filter.mp (show z ∈ univ.filter (N v) by rw [hNv]; simp)).2
    have hxv : x ≠ v := fun h => hirr v (h ▸ hvx)
    have hyv : y ≠ v := fun h => hirr v (h ▸ hvy)
    have hzv : z ≠ v := fun h => hirr v (h ▸ hvz)
    have hnot_all : ¬ (N x y ∧ N x z ∧ N y z) := by
      rintro ⟨h1, h2, h3'⟩
      apply hnoK4
      refine ⟨{v, x, y, z}, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hyz]
        · simp [hxy, hxz]
        · simp [hxv.symm, hyv.symm, hzv.symm]
      · intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact hvx
        · exact hvy
        · exact hvz
        · exact hsym _ _ hvx
        · exact (hab rfl).elim
        · exact h1
        · exact h2
        · exact hsym _ _ hvy
        · exact hsym _ _ h1
        · exact (hab rfl).elim
        · exact h3'
        · exact hsym _ _ hvz
        · exact hsym _ _ h2
        · exact hsym _ _ h3'
        · exact (hab rfl).elim
    have hcard4 : ∀ (p1 p2 p3 p4 : V × V), ({p1, p2, p3, p4} : Finset (V × V)).card ≤ 4 := by
      intro p1 p2 p3 p4
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
      refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
      simp
    have hE_le4 : (((univ.filter (N v)) ×ˢ (univ.filter (N v))).filter
        (fun p : V × V => N p.1 p.2)).card ≤ 4 := by
      rw [hNv]
      by_cases h1 : N x y
      · by_cases h2 : N x z
        · have h3' : ¬ N y z := fun h => hnot_all ⟨h1, h2, h⟩
          refine (Finset.card_le_card (t := {(x, y), (y, x), (x, z), (z, x)}) ?_).trans (hcard4 _ _ _ _)
          intro ⟨a, b⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq] at hp ⊢
          rcases hp.1.1 with rfl | rfl | rfl <;> rcases hp.1.2 with rfl | rfl | rfl
          · exact (hirr _ hp.2).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact (hirr _ hp.2).elim
          · exact (h3' hp.2).elim
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · exact (h3' (hsym _ _ hp.2)).elim
          · exact (hirr _ hp.2).elim
        · refine (Finset.card_le_card (t := {(x, y), (y, x), (y, z), (z, y)}) ?_).trans (hcard4 _ _ _ _)
          intro ⟨a, b⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq] at hp ⊢
          rcases hp.1.1 with rfl | rfl | rfl <;> rcases hp.1.2 with rfl | rfl | rfl
          · exact (hirr _ hp.2).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact (h2 hp.2).elim
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact (hirr _ hp.2).elim
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact (h2 (hsym _ _ hp.2)).elim
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · exact (hirr _ hp.2).elim
      · refine (Finset.card_le_card (t := {(x, z), (z, x), (y, z), (z, y)}) ?_).trans (hcard4 _ _ _ _)
        intro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq] at hp ⊢
        rcases hp.1.1 with rfl | rfl | rfl <;> rcases hp.1.2 with rfl | rfl | rfl
        · exact (hirr _ hp.2).elim
        · exact (h1 hp.2).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact (h1 (hsym _ _ hp.2)).elim
        · exact (hirr _ hp.2).elim
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact (hirr _ hp.2).elim
    have h2 := htri_eq_edges v
    omega
  let D2 : Finset V := univ.filter (fun v => tri v = 2)
  let D1 : Finset V := univ.filter (fun v => tri v = 1)
  have hD2_struct : ∀ v ∈ D2, ∃ y x z : V,
      univ.filter (N v) = {y, x, z} ∧ y ≠ x ∧ y ≠ z ∧ x ≠ z ∧
      N y x ∧ N y z ∧ ¬ N x z ∧
      univ.filter (N y) = {v, x, z} ∧ y ∈ D2 ∧ x ∈ D1 ∧ z ∈ D1 := by
    intro v hv
    have htv : tri v = 2 := (Finset.mem_filter.mp hv).2
    have hE4 : (((univ.filter (N v)) ×ˢ (univ.filter (N v))).filter
        (fun p : V × V => N p.1 p.2)).card = 4 := by
      have := htri_eq_edges v; omega
    obtain ⟨a, b, c, hab, hac, hbc, hNv⟩ := Finset.card_eq_three.mp (hreg v)
    have hcount_exact : ∀ p q r : V, p ≠ q → p ≠ r → q ≠ r →
        univ.filter (N v) = {p, q, r} → N p q → N p r → ¬ N q r →
        univ.filter (N p) = {v, q, r} ∧ p ∈ D2 ∧ q ∈ D1 ∧ r ∈ D1 := by
      intro p q r hpq hpr hqr hNv' h1 h2 hnot
      have hvp : N v p := (Finset.mem_filter.mp (show p ∈ univ.filter (N v) by rw [hNv']; simp)).2
      have hvq : N v q := (Finset.mem_filter.mp (show q ∈ univ.filter (N v) by rw [hNv']; simp)).2
      have hvr : N v r := (Finset.mem_filter.mp (show r ∈ univ.filter (N v) by rw [hNv']; simp)).2
      have hpv : p ≠ v := fun h => hirr v (h ▸ hvp)
      have hqv : q ≠ v := fun h => hirr v (h ▸ hvq)
      have hrv : r ≠ v := fun h => hirr v (h ▸ hvr)
      have hNp : univ.filter (N p) = {v, q, r} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsym _ _ hvp⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        · rw [hreg p, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_singleton]
          · simp [hqr]
          · simp [hqv.symm, hrv.symm]
      have hpD2 : p ∈ D2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hE : (((univ.filter (N p)) ×ˢ (univ.filter (N p))).filter
            (fun u : V × V => N u.1 u.2)).card = 4 := by
          rw [hNp]
          have heq : (({v, q, r} : Finset V) ×ˢ {v, q, r}).filter (fun u : V × V => N u.1 u.2) =
              {(v, q), (q, v), (v, r), (r, v)} := by
            ext ⟨u1, u2⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨h1', h2'⟩, hN⟩
              rcases h1' with rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl
              · exact (hirr _ hN).elim
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact (hirr _ hN).elim
              · exact (hnot hN).elim
              · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
              · exact (hnot (hsym _ _ hN)).elim
              · exact (hirr _ hN).elim
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, hvq⟩
              · exact ⟨⟨Or.inr (Or.inl rfl), Or.inl rfl⟩, hsym _ _ hvq⟩
              · exact ⟨⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩, hvr⟩
              · exact ⟨⟨Or.inr (Or.inr rfl), Or.inl rfl⟩, hsym _ _ hvr⟩
          rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hrv.symm]
          · simp [hqv, hqr]
          · simp [hqv.symm, hrv.symm, hqr]
        have := htri_eq_edges p; omega
      have hq_tri1 : ∀ t s : V, t ≠ s → N v t → N p t → ¬ N t s →
          univ.filter (N v) = {p, t, s} → univ.filter (N p) = {v, t, s} → t ∈ D1 := by
        intro t s hts hvt hpt hnts hNv'' hNp''
        have hsub2 : ({v, p} : Finset V) ⊆ univ.filter (N t) := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsym _ _ hvt⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsym _ _ hpt⟩
        have hcard_sdiff : ((univ.filter (N t)) \ {v, p}).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub2, hreg t, Finset.card_pair hpv.symm]
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
        have hw_mem : w ∈ (univ.filter (N t)) \ {v, p} := by rw [hw_eq]; simp
        have htw : N t w := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw_mem).1).2
        have hw_not_vp : w ≠ v ∧ w ≠ p := by
          have := (Finset.mem_sdiff.mp hw_mem).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
          exact this
        have hws : w ≠ s := fun h => hnts (h ▸ htw)
        have hw_not_v : ¬ N v w := by
          intro hvw
          have hm : w ∈ ({p, t, s} : Finset V) := by
            rw [← hNv'']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact hw_not_vp.2 rfl
          · exact hirr _ htw
          · exact hws rfl
        have hw_not_p : ¬ N p w := by
          intro hpw
          have hm : w ∈ ({v, t, s} : Finset V) := by
            rw [← hNp'']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpw⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact hw_not_vp.1 rfl
          · exact hirr _ htw
          · exact hws rfl
        have hNt : univ.filter (N t) = {v, p, w} := by
          ext u
          by_cases hu : u ∈ ({v, p} : Finset V)
          · constructor
            · intro _; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
            · intro _; exact hsub2 hu
          · have h1' : u ∈ (univ.filter (N t)) \ {v, p} ↔ u = w := by rw [hw_eq]; simp
            rw [Finset.mem_sdiff] at h1'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
            push Not at hu
            constructor
            · intro hmem; exact Or.inr (Or.inr (h1'.mp ⟨hmem, by simp [hu.1, hu.2]⟩))
            · rintro (rfl | rfl | rfl)
              · exact (hu.1 rfl).elim
              · exact (hu.2 rfl).elim
              · exact (h1'.mpr rfl).1
        have hEt : (((univ.filter (N t)) ×ˢ (univ.filter (N t))).filter
            (fun u : V × V => N u.1 u.2)).card = 2 := by
          rw [hNt]
          have heq : (({v, p, w} : Finset V) ×ˢ {v, p, w}).filter (fun u : V × V => N u.1 u.2) =
              {(v, p), (p, v)} := by
            ext ⟨u1, u2⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨h1', h2'⟩, hN⟩
              rcases h1' with rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl
              · exact (hirr _ hN).elim
              · exact Or.inl ⟨rfl, rfl⟩
              · exact (hw_not_v hN).elim
              · exact Or.inr ⟨rfl, rfl⟩
              · exact (hirr _ hN).elim
              · exact (hw_not_p hN).elim
              · exact (hw_not_v (hsym _ _ hN)).elim
              · exact (hw_not_p (hsym _ _ hN)).elim
              · exact (hirr _ hN).elim
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, hvp⟩
              · exact ⟨⟨Or.inr (Or.inl rfl), Or.inl rfl⟩, hsym _ _ hvp⟩
          rw [heq, Finset.card_pair (fun h => hpv.symm (congrArg Prod.fst h))]
        have := htri_eq_edges t
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      refine ⟨hNp, hpD2, hq_tri1 q r hqr hvq h1 hnot hNv' hNp,
        hq_tri1 r q hqr.symm hvr h2 (fun h => hnot (hsym _ _ h))
          (by rw [hNv']; ext u; simp; tauto) (by rw [hNp]; ext u; simp; tauto)⟩
    have hnot_all : ¬ (N a b ∧ N a c ∧ N b c) := by
      rintro ⟨h1, h2, h3⟩
      have h6 : (((univ.filter (N v)) ×ˢ (univ.filter (N v))).filter
          (fun p : V × V => N p.1 p.2)).card = 6 := by
        rw [hNv]
        have heq : (({a, b, c} : Finset V) ×ˢ {a, b, c}).filter (fun p : V × V => N p.1 p.2) =
            {(a, b), (b, a), (a, c), (c, a), (b, c), (c, b)} := by
          ext ⟨u1, u2⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨h1', h2'⟩, hN⟩
            rcases h1' with rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl
            · exact (hirr _ hN).elim
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact (hirr _ hN).elim
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
            · exact (hirr _ hN).elim
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, h1⟩
            · exact ⟨⟨Or.inr (Or.inl rfl), Or.inl rfl⟩, hsym _ _ h1⟩
            · exact ⟨⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩, h2⟩
            · exact ⟨⟨Or.inr (Or.inr rfl), Or.inl rfl⟩, hsym _ _ h2⟩
            · exact ⟨⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩, h3⟩
            · exact ⟨⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩, hsym _ _ h3⟩
        rw [heq, card_six_pairs a b c hab hac hbc]
      omega
    by_cases habN : N a b
    · by_cases hacN : N a c
      · have hbcN : ¬ N b c := fun h => hnot_all ⟨habN, hacN, h⟩
        obtain ⟨hNa, ha2, hb1, hc1⟩ := hcount_exact a b c hab hac hbc hNv habN hacN hbcN
        exact ⟨a, b, c, hNv, hab, hac, hbc, habN, hacN, hbcN, hNa, ha2, hb1, hc1⟩
      · by_cases hbcN : N b c
        · have hNv' : univ.filter (N v) = {b, a, c} := by rw [hNv]; ext u; simp; tauto
          obtain ⟨hNb, hb2, ha1, hc1⟩ := hcount_exact b a c hab.symm hbc hac hNv'
            (hsym _ _ habN) hbcN hacN
          exact ⟨b, a, c, hNv', hab.symm, hbc, hac, hsym _ _ habN, hbcN, hacN, hNb, hb2, ha1, hc1⟩
        · exfalso
          rw [hNv] at hE4
          have hsub : (({a, b, c} : Finset V) ×ˢ {a, b, c}).filter (fun p : V × V => N p.1 p.2) ⊆
              {(a, b), (b, a)} := by
            intro ⟨u1, u2⟩ hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq] at hp ⊢
            rcases hp.1.1 with rfl | rfl | rfl <;> rcases hp.1.2 with rfl | rfl | rfl
            · exact (hirr _ hp.2).elim
            · exact Or.inl ⟨rfl, rfl⟩
            · exact (hacN hp.2).elim
            · exact Or.inr ⟨rfl, rfl⟩
            · exact (hirr _ hp.2).elim
            · exact (hbcN hp.2).elim
            · exact (hacN (hsym _ _ hp.2)).elim
            · exact (hbcN (hsym _ _ hp.2)).elim
            · exact (hirr _ hp.2).elim
          have hle := Finset.card_le_card hsub
          have h2 : ({(a, b), (b, a)} : Finset (V × V)).card ≤ 2 :=
            (Finset.card_insert_le _ _).trans (by simp)
          omega
    · by_cases hacN : N a c
      · by_cases hbcN : N b c
        · have hNv' : univ.filter (N v) = {c, a, b} := by rw [hNv]; ext u; simp; tauto
          obtain ⟨hNc, hc2, ha1, hb1⟩ := hcount_exact c a b hac.symm hbc.symm hab hNv'
            (hsym _ _ hacN) (hsym _ _ hbcN) habN
          exact ⟨c, a, b, hNv', hac.symm, hbc.symm, hab, hsym _ _ hacN, hsym _ _ hbcN, habN,
            hNc, hc2, ha1, hb1⟩
        · exfalso
          rw [hNv] at hE4
          have hsub : (({a, b, c} : Finset V) ×ˢ {a, b, c}).filter (fun p : V × V => N p.1 p.2) ⊆
              {(a, c), (c, a)} := by
            intro ⟨u1, u2⟩ hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq] at hp ⊢
            rcases hp.1.1 with rfl | rfl | rfl <;> rcases hp.1.2 with rfl | rfl | rfl
            · exact (hirr _ hp.2).elim
            · exact (habN hp.2).elim
            · exact Or.inl ⟨rfl, rfl⟩
            · exact (habN (hsym _ _ hp.2)).elim
            · exact (hirr _ hp.2).elim
            · exact (hbcN hp.2).elim
            · exact Or.inr ⟨rfl, rfl⟩
            · exact (hbcN (hsym _ _ hp.2)).elim
            · exact (hirr _ hp.2).elim
          have hle := Finset.card_le_card hsub
          have h2 : ({(a, c), (c, a)} : Finset (V × V)).card ≤ 2 :=
            (Finset.card_insert_le _ _).trans (by simp)
          omega
      · exfalso
        rw [hNv] at hE4
        have hsub : (({a, b, c} : Finset V) ×ˢ {a, b, c}).filter (fun p : V × V => N p.1 p.2) ⊆
            {(b, c), (c, b)} := by
          intro ⟨u1, u2⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq] at hp ⊢
          rcases hp.1.1 with rfl | rfl | rfl <;> rcases hp.1.2 with rfl | rfl | rfl
          · exact (hirr _ hp.2).elim
          · exact (habN hp.2).elim
          · exact (hacN hp.2).elim
          · exact (habN (hsym _ _ hp.2)).elim
          · exact (hirr _ hp.2).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact (hacN (hsym _ _ hp.2)).elim
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hirr _ hp.2).elim
        have hle := Finset.card_le_card hsub
        have h2 : ({(b, c), (c, b)} : Finset (V × V)).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        omega
  let ED : Finset (V × V) := (D2 ×ˢ D1).filter (fun p => N p.1 p.2)
  have hED_lo : 2 * D2.card ≤ ED.card := by
    have hsum : ED.card = ∑ v ∈ D2, (D1.filter (N v)).card := by
      unfold ED
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro ⟨v, x⟩ h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at h ⊢
        exact ⟨h.1.1, h.1.2, h.2⟩
      · intro ⟨v1, x1⟩ _ ⟨v2, x2⟩ _ h
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro ⟨v, x⟩ h
        simp only [Finset.mem_sigma, Finset.mem_filter] at h
        exact ⟨(v, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2⟩, rfl⟩
    rw [hsum]
    calc
      2 * D2.card = ∑ _ ∈ D2, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ D2, (D1.filter (N v)).card := by
        refine Finset.sum_le_sum fun v hv => ?_
        obtain ⟨y, x, z, hNv, _, _, hxz, _, _, _, _, _, hx1, hz1⟩ := hD2_struct v hv
        have hsub : ({x, z} : Finset V) ⊆ D1.filter (N v) := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hx1, (Finset.mem_filter.mp (show u ∈ univ.filter (N v) by rw [hNv]; simp)).2⟩
          · exact Finset.mem_filter.mpr ⟨hz1, (Finset.mem_filter.mp (show u ∈ univ.filter (N v) by rw [hNv]; simp)).2⟩
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair hxz] at this
  have hED_hi : ED.card ≤ 2 * D1.card := by
    have hsum : ED.card = ∑ x ∈ D1, (D2.filter (fun v => N v x)).card := by
      unfold ED
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
      · intro ⟨v, x⟩ h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at h ⊢
        exact ⟨h.1.2, h.1.1, h.2⟩
      · intro ⟨v1, x1⟩ _ ⟨v2, x2⟩ _ h
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.2 h.1
      · intro ⟨x, v⟩ h
        simp only [Finset.mem_sigma, Finset.mem_filter] at h
        exact ⟨(v, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.2.1, h.1⟩, h.2.2⟩, rfl⟩
    rw [hsum]
    calc
      ∑ x ∈ D1, (D2.filter (fun v => N v x)).card ≤ ∑ _ ∈ D1, 2 := by
        refine Finset.sum_le_sum fun x hx => ?_
        by_contra hgt
        push Not at hgt
        have h3 : (D2.filter (fun v => N v x)).card = 3 := by
          have hsub : D2.filter (fun v => N v x) ⊆ univ.filter (N x) := fun v hv =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsym _ _ (Finset.mem_filter.mp hv).2⟩
          have hle := Finset.card_le_card hsub
          rw [hreg x] at hle
          omega
        have heq : D2.filter (fun v => N v x) = univ.filter (N x) :=
          Finset.eq_of_subset_of_card_le
            (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsym _ _ (Finset.mem_filter.mp hv).2⟩)
            (by rw [h3, hreg x])
        obtain ⟨v1, v2, v3, h12, h13, h23, hNx⟩ := Finset.card_eq_three.mp (hreg x)
        have hv1 : v1 ∈ D2 := (Finset.mem_filter.mp (show v1 ∈ D2.filter (fun v => N v x) by rw [heq, hNx]; simp)).1
        have hv2 : v2 ∈ D2 := (Finset.mem_filter.mp (show v2 ∈ D2.filter (fun v => N v x) by rw [heq, hNx]; simp)).1
        have hv3 : v3 ∈ D2 := (Finset.mem_filter.mp (show v3 ∈ D2.filter (fun v => N v x) by rw [heq, hNx]; simp)).1
        have hxv1 : N x v1 := (Finset.mem_filter.mp (show v1 ∈ univ.filter (N x) by rw [hNx]; simp)).2
        have hxv2 : N x v2 := (Finset.mem_filter.mp (show v2 ∈ univ.filter (N x) by rw [hNx]; simp)).2
        have hxv3 : N x v3 := (Finset.mem_filter.mp (show v3 ∈ univ.filter (N x) by rw [hNx]; simp)).2
        have hpartner_in_Nx : ∀ v ∈ D2, N x v → ∃ y ∈ univ.filter (N x), y ≠ v ∧ N v y := by
          intro v hv hxv
          obtain ⟨y, a, b, hNv, _, _, _, h1, h2, _, _, hy2, _, _⟩ := hD2_struct v hv
          have hx_mem : x ∈ ({y, a, b} : Finset V) := by
            rw [← hNv]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsym _ _ hxv⟩
          have hvy : N v y := (Finset.mem_filter.mp (show y ∈ univ.filter (N v) by rw [hNv]; simp)).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
          rcases hx_mem with rfl | rfl | rfl
          · have h1' := (Finset.mem_filter.mp hx).2
            have h2' := (Finset.mem_filter.mp hy2).2
            omega
          · exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsym _ _ h1⟩,
              fun h => hirr v (h ▸ hvy), hvy⟩
          · exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsym _ _ h2⟩,
              fun h => hirr v (h ▸ hvy), hvy⟩
        obtain ⟨u1, hu1, _, hn1⟩ := hpartner_in_Nx v1 hv1 hxv1
        obtain ⟨u2, hu2, _, hn2⟩ := hpartner_in_Nx v2 hv2 hxv2
        obtain ⟨u3, hu3, _, hn3⟩ := hpartner_in_Nx v3 hv3 hxv3
        have htx : tri x = 1 := (Finset.mem_filter.mp hx).2
        have hE2 : (((univ.filter (N x)) ×ˢ (univ.filter (N x))).filter
            (fun p : V × V => N p.1 p.2)).card = 2 := by
          have := htri_eq_edges x; omega
        rw [hNx] at hu1 hu2 hu3 hE2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2 hu3
        have hge3 : 3 ≤ (({v1, v2, v3} : Finset V) ×ˢ {v1, v2, v3} |>.filter
            (fun p : V × V => N p.1 p.2)).card := by
          have hsub : ({(v1, u1), (v2, u2), (v3, u3)} : Finset (V × V)) ⊆
              (({v1, v2, v3} : Finset V) ×ˢ {v1, v2, v3}).filter (fun p : V × V => N p.1 p.2) := by
            intro p hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simp, by simp [hu1]⟩, hn1⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simp, by simp [hu2]⟩, hn2⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simp, by simp [hu3]⟩, hn3⟩
          have hcard3 : ({(v1, u1), (v2, u2), (v3, u3)} : Finset (V × V)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [h23]
            · simp [h12, h13]
          have := Finset.card_le_card hsub
          omega
        omega
      _ = 2 * D1.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hD2_even : Even D2.card := by
    let E2 : Finset (V × V) := (D2 ×ˢ D2).filter (fun p => N p.1 p.2)
    have hdeg1 : ∀ v ∈ D2, (D2.filter (N v)).card = 1 := by
      intro v hv
      obtain ⟨y, x, z, hNv, _, _, _, _, _, _, _, hy2, hx1, hz1⟩ := hD2_struct v hv
      have hvy : N v y := (Finset.mem_filter.mp (show y ∈ univ.filter (N v) by rw [hNv]; simp)).2
      have heq : D2.filter (N v) = {y} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hu2, hvu⟩
          have hm : u ∈ ({y, x, z} : Finset V) := by
            rw [← hNv]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · rfl
          · have h1' := (Finset.mem_filter.mp hu2).2
            have h2' := (Finset.mem_filter.mp hx1).2; omega
          · have h1' := (Finset.mem_filter.mp hu2).2
            have h2' := (Finset.mem_filter.mp hz1).2; omega
        · rintro rfl
          exact ⟨hy2, hvy⟩
      rw [heq, Finset.card_singleton]
    have hE2_card : E2.card = D2.card := by
      have hsum : E2.card = ∑ v ∈ D2, (D2.filter (N v)).card := by
        unfold E2
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
        · intro ⟨v, u⟩ h
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at h ⊢
          exact ⟨h.1.1, h.1.2, h.2⟩
        · intro ⟨v1, u1⟩ _ ⟨v2, u2⟩ _ h
          simp only [Sigma.mk.injEq, heq_eq_eq] at h
          exact Prod.ext h.1 h.2
        · intro ⟨v, u⟩ h
          simp only [Finset.mem_sigma, Finset.mem_filter] at h
          exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2⟩, rfl⟩
      rw [hsum, Finset.sum_congr rfl hdeg1, Finset.sum_const, smul_eq_mul, mul_one]
    let Q : Finset (Sym2 V) := E2.image (fun p => s(p.1, p.2))
    have hfib : ∀ e ∈ Q, (E2.filter (fun p => s(p.1, p.2) = e)).card = 2 := by
      intro e he
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
      have hNuv : N u v := (Finset.mem_filter.mp huv).2
      have hne : u ≠ v := fun h => hirr u (h ▸ hNuv)
      have hvu : (v, u) ∈ E2 := by
        have h := Finset.mem_filter.mp huv
        have hp := Finset.mem_product.mp h.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.2, hp.1⟩, hsym _ _ h.2⟩
      have hset : E2.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          Sym2.eq_iff]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hvu, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair (fun h => hne (congrArg Prod.fst h))]
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun p : V × V => s(p.1, p.2))
      (s := E2) (t := Q) (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hE2_card
    exact ⟨Q.card, by omega⟩
  have hdisj12 : Disjoint D2 D1 := by
    rw [Finset.disjoint_left]
    intro v h2 h1
    have a := (Finset.mem_filter.mp h2).2
    have b := (Finset.mem_filter.mp h1).2
    omega
  have hsum_le10 : D2.card + D1.card ≤ 10 := by
    rw [← Finset.card_union_of_disjoint hdisj12]
    exact (Finset.card_le_univ _).trans (le_of_eq hcard)
  have hD2_le4 : D2.card ≤ 4 := by
    obtain ⟨m, hm⟩ := hD2_even
    omega
  have hsum_eq : ∑ v : V, tri v = 2 * D2.card + D1.card := by
    have hsplit : ∀ v : V, tri v =
        (if v ∈ D2 then 2 else 0) + (if v ∈ D1 then 1 else 0) := by
      intro v
      have hle := htri_le2 v
      simp only [D2, D1, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h2 : tri v = 2
      · rw [if_pos h2, if_neg (by omega)]; omega
      · by_cases h1 : tri v = 1
        · rw [if_neg h2, if_pos h1]; omega
        · rw [if_neg h2, if_neg h1]; omega
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, smul_eq_mul]
    omega
  have ht5' : 5 ≤ T0.card := ht5
  omega

/-- Step A: vertex deletion bounds from failing all proper 2-cuts. -/
private lemma step_deg_bounds {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hg : NoSmallCycle G)
    (hn : 2 ≤ Fintype.card V)
    (hcut_fail : ∀ S : Finset V, 0 < S.card → S.card < Fintype.card V →
      nonBetween G S (univ \ S) < 2 * arcsBetween G (univ \ S) S) :
    (∀ v : V, (nonSet G v).card < 2 * (inSet G v).card) ∧
    (∀ v : V, (nonSet G v).card < 2 * (outSet G v).card) := by
  constructor
  · intro v
    have hfail := hcut_fail {v} (by simp) (by simp; omega)
    have harcs : arcsBetween G (univ \ {v}) {v} = (inSet G v).card := by
      unfold arcsBetween inSet
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro ⟨u, w⟩ h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
          Finset.mem_singleton, true_and] at h ⊢
        rcases h with ⟨⟨_, rfl⟩, huv⟩
        exact huv
      · intro ⟨u1, w1⟩ h1 ⟨u2, w2⟩ h2 heq
        have hw1 : w1 = v := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
        have hw2 : w2 = v := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
        exact Prod.ext heq (hw1.trans hw2.symm)
      · intro u hu
        have huv : G.Adj u v := (Finset.mem_filter.mp hu).2
        have hne : u ≠ v := fun h => no_loop hg v (h ▸ huv)
        exact ⟨(u, v), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hne]⟩,
            Finset.mem_singleton_self v⟩, huv⟩, rfl⟩
    have hnon : nonBetween G {v} (univ \ {v}) = (nonSet G v).card := by
      unfold nonBetween nonSet
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro ⟨w, u⟩ h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
          Finset.mem_singleton, true_and] at h ⊢
        rcases h with ⟨⟨rfl, hne⟩, h1, h2⟩
        exact ⟨hne, h1, h2⟩
      · intro ⟨w1, u1⟩ h1 ⟨w2, u2⟩ h2 heq
        have hw1 : w1 = v := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
        have hw2 : w2 = v := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
        exact Prod.ext (hw1.trans hw2.symm) heq
      · intro u hu
        have h := (Finset.mem_filter.mp hu).2
        exact ⟨(v, u), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self v,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h.1]⟩⟩, h.2.1, h.2.2⟩, rfl⟩
    rw [harcs, hnon] at hfail
    exact hfail
  · intro v
    have hfail := hcut_fail (univ \ {v})
      (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_singleton]; omega)
      (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_singleton]; omega)
    have hsdiff : univ \ (univ \ {v}) = {v} := by ext u; simp
    rw [hsdiff] at hfail
    have harcs : arcsBetween G {v} (univ \ {v}) = (outSet G v).card := by
      unfold arcsBetween outSet
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro ⟨w, u⟩ h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
          Finset.mem_singleton, true_and] at h ⊢
        rcases h with ⟨⟨rfl, _⟩, hvu⟩
        exact hvu
      · intro ⟨w1, u1⟩ h1 ⟨w2, u2⟩ h2 heq
        have hw1 : w1 = v := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
        have hw2 : w2 = v := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
        exact Prod.ext (hw1.trans hw2.symm) heq
      · intro u hu
        have hvu : G.Adj v u := (Finset.mem_filter.mp hu).2
        have hne : u ≠ v := fun h => no_loop hg v (h ▸ hvu)
        exact ⟨(v, u), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self v,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hne]⟩⟩, hvu⟩, rfl⟩
    have hnon : nonBetween G (univ \ {v}) {v} = (nonSet G v).card := by
      rw [nonBetween_comm]
      unfold nonBetween nonSet
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro ⟨w, u⟩ h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
          Finset.mem_singleton, true_and] at h ⊢
        rcases h with ⟨⟨rfl, hne⟩, h1, h2⟩
        exact ⟨hne, h1, h2⟩
      · intro ⟨w1, u1⟩ h1 ⟨w2, u2⟩ h2 heq
        have hw1 : w1 = v := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
        have hw2 : w2 = v := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
        exact Prod.ext (hw1.trans hw2.symm) heq
      · intro u hu
        have h := (Finset.mem_filter.mp hu).2
        exact ⟨(v, u), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self v,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h.1]⟩⟩, h.2.1, h.2.2⟩, rfl⟩
    rw [harcs, hnon] at hfail
    exact hfail

/-- Neighborhood 2-cut inequalities (`M_3(v) > 0` and `M_4(v) > 0`) for any vertex `v`. -/
private lemma step_nbhd_cuts {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hg : NoSmallCycle G)
    (hdeg_in : ∀ v : V, (nonSet G v).card < 2 * (inSet G v).card)
    (hdeg_out : ∀ v : V, (nonSet G v).card < 2 * (outSet G v).card)
    (hcut_fail : ∀ S : Finset V, 0 < S.card → S.card < Fintype.card V →
      nonBetween G S (univ \ S) < 2 * arcsBetween G (univ \ S) S) :
    (∀ v : V, (nonSet G v).card + nonBetween G (inSet G v) (outSet G v) +
        nonBetween G (inSet G v) (nonSet G v) < 2 * arcsBetween G (nonSet G v) (inSet G v)) ∧
    (∀ v : V, (nonSet G v).card + nonBetween G (outSet G v) (inSet G v) +
        nonBetween G (outSet G v) (nonSet G v) < 2 * arcsBetween G (outSet G v) (nonSet G v)) := by
  constructor
  · intro v
    let A := outSet G v
    let B := inSet G v
    let C := nonSet G v
    have hv_not_B : v ∉ B := fun h => no_loop hg v (Finset.mem_filter.mp h).2
    have hAC : Disjoint A C := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_filter.mp h2).2.2.1 (Finset.mem_filter.mp h1).2
    let S := insert v B
    have hS0 : 0 < S.card := Finset.card_pos.mpr ⟨v, Finset.mem_insert_self v B⟩
    have hT_eq : univ \ S = A ∪ C := by
      ext u
      simp only [S, A, B, C, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_union, Finset.mem_filter, outSet, inSet, nonSet, true_and, not_or]
      constructor
      · rintro ⟨hne, hni⟩
        by_cases hvo : G.Adj v u
        · exact Or.inl hvo
        · exact Or.inr ⟨hne, hvo, hni⟩
      · rintro (hvo | ⟨hne, _, hni⟩)
        · exact ⟨fun h => no_loop hg v (h ▸ hvo), no_two_cycle hg hvo⟩
        · exact ⟨hne, hni⟩
    have hA_pos : 0 < A.card := by have := hdeg_out v; dsimp only [A]; omega
    have hSlt : S.card < Fintype.card V := by
      have hpart := deg_partition G hg v
      rw [Finset.card_insert_of_notMem hv_not_B]
      dsimp only [A, B] at hA_pos ⊢
      omega
    have hfail := hcut_fail S hS0 hSlt
    rw [hT_eq] at hfail
    have harcs : arcsBetween G (A ∪ C) S = arcsBetween G C B := by
      unfold arcsBetween
      congr 1
      ext ⟨u, w⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, S, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hu, rfl | hw⟩, huw⟩
        · rcases hu with hA' | hC'
          · exact (no_two_cycle hg (Finset.mem_filter.mp hA').2 huw).elim
          · exact ((Finset.mem_filter.mp hC').2.2.2 huw).elim
        · rcases hu with hA' | hC'
          · exact (no_arc_out_in G hg v u hA' w hw huw).elim
          · exact ⟨⟨hC', hw⟩, huw⟩
      · rintro ⟨⟨hC', hw⟩, huw⟩
        exact ⟨⟨Or.inr hC', Or.inr hw⟩, huw⟩
    have hnon : nonBetween G S (A ∪ C) = C.card + nonBetween G B A + nonBetween G B C := by
      unfold nonBetween
      have h1 : (S ×ˢ (A ∪ C)).filter (fun p : V × V => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) =
          (({v} ×ˢ C).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)) ∪
          (((B ×ˢ A).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)) ∪
           ((B ×ˢ C).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))) := by
        ext ⟨u, w⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, S, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨rfl | hu, hwA | hwC⟩, h1', h2'⟩
          · exact (h1' (Finset.mem_filter.mp hwA).2).elim
          · exact Or.inl ⟨⟨rfl, hwC⟩, h1', h2'⟩
          · exact Or.inr (Or.inl ⟨⟨hu, hwA⟩, h1', h2'⟩)
          · exact Or.inr (Or.inr ⟨⟨hu, hwC⟩, h1', h2'⟩)
        · rintro (⟨⟨rfl, hwC⟩, h1', h2'⟩ | (⟨⟨hu, hwA⟩, h1', h2'⟩ | ⟨⟨hu, hwC⟩, h1', h2'⟩))
          · exact ⟨⟨Or.inl rfl, Or.inr hwC⟩, h1', h2'⟩
          · exact ⟨⟨Or.inr hu, Or.inl hwA⟩, h1', h2'⟩
          · exact ⟨⟨Or.inr hu, Or.inr hwC⟩, h1', h2'⟩
      have hd1 : Disjoint (({v} ×ˢ C).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))
          (((B ×ˢ A).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)) ∪
           ((B ×ˢ C).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))) := by
        rw [Finset.disjoint_left]
        intro ⟨u, w⟩ h1' h2'
        have huv : u = v := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).1
        subst huv
        rcases Finset.mem_union.mp h2' with hBA | hBC'
        · exact hv_not_B (Finset.mem_product.mp (Finset.mem_filter.mp hBA).1).1
        · exact hv_not_B (Finset.mem_product.mp (Finset.mem_filter.mp hBC').1).1
      have hd2 : Disjoint ((B ×ˢ A).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))
          ((B ×ˢ C).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)) := by
        rw [Finset.disjoint_left]
        intro ⟨u, w⟩ h1' h2'
        exact Finset.disjoint_left.mp hAC
          (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).2
          (Finset.mem_product.mp (Finset.mem_filter.mp h2').1).2
      have hvC : (({v} ×ˢ C).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card = C.card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro ⟨_, w⟩ h; exact (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2
        · intro ⟨u1, w1⟩ h1' ⟨u2, w2⟩ h2' heq
          have e1 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).1
          have e2 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2').1).1
          exact Prod.ext (e1.trans e2.symm) heq
        · intro w hw
          have h := (Finset.mem_filter.mp hw).2
          exact ⟨(v, w), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self v, hw⟩, h.2.1, h.2.2⟩, rfl⟩
      rw [h1, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, hvC, add_assoc]
    rw [harcs, hnon] at hfail
    exact hfail
  · intro v
    let A := outSet G v
    let B := inSet G v
    let C := nonSet G v
    have hv_not_A : v ∉ A := fun h => no_loop hg v (Finset.mem_filter.mp h).2
    have hBC : Disjoint B C := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2
    let S := B ∪ C
    have hB_pos : 0 < B.card := by have := hdeg_in v; dsimp only [B]; omega
    have hS0 : 0 < S.card := lt_of_lt_of_le hB_pos (Finset.card_le_card Finset.subset_union_left)
    have hT_eq : univ \ S = insert v A := by
      ext u
      simp only [S, A, B, C, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_union, Finset.mem_filter, outSet, inSet, nonSet, true_and, not_or]
      constructor
      · rintro ⟨hni, hnc⟩
        by_cases huv : u = v
        · exact Or.inl huv
        · by_cases hvo : G.Adj v u
          · exact Or.inr hvo
          · exact (hnc ⟨huv, hvo, hni⟩).elim
      · rintro (rfl | hvo)
        · exact ⟨no_loop hg _, fun h => h.1 rfl⟩
        · exact ⟨no_two_cycle hg hvo, fun h => h.2.1 hvo⟩
    have hSlt : S.card < Fintype.card V := by
      have hpart := deg_partition G hg v
      rw [Finset.card_union_of_disjoint hBC]
      dsimp only [B, C]
      omega
    have hfail := hcut_fail S hS0 hSlt
    rw [hT_eq] at hfail
    have harcs : arcsBetween G (insert v A) S = arcsBetween G A C := by
      unfold arcsBetween
      congr 1
      ext ⟨u, w⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, S, Finset.mem_insert]
      constructor
      · rintro ⟨⟨rfl | huA, hwB | hwC⟩, huw⟩
        · exact (no_two_cycle hg (Finset.mem_filter.mp hwB).2 huw).elim
        · exact ((Finset.mem_filter.mp hwC).2.2.1 huw).elim
        · exact (no_arc_out_in G hg v u huA w hwB huw).elim
        · exact ⟨⟨huA, hwC⟩, huw⟩
      · rintro ⟨⟨huA, hwC⟩, huw⟩
        exact ⟨⟨Or.inr huA, Or.inr hwC⟩, huw⟩
    have hnon : nonBetween G S (insert v A) = C.card + nonBetween G A B + nonBetween G A C := by
      rw [nonBetween_comm]
      unfold nonBetween
      have h1 : (insert v A ×ˢ (B ∪ C)).filter (fun p : V × V => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) =
          (({v} ×ˢ C).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)) ∪
          (((A ×ˢ B).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)) ∪
           ((A ×ˢ C).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))) := by
        ext ⟨u, w⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨rfl | hu, hwB | hwC⟩, h1', h2'⟩
          · exact (h2' (Finset.mem_filter.mp hwB).2).elim
          · exact Or.inl ⟨⟨rfl, hwC⟩, h1', h2'⟩
          · exact Or.inr (Or.inl ⟨⟨hu, hwB⟩, h1', h2'⟩)
          · exact Or.inr (Or.inr ⟨⟨hu, hwC⟩, h1', h2'⟩)
        · rintro (⟨⟨rfl, hwC⟩, h1', h2'⟩ | (⟨⟨hu, hwB⟩, h1', h2'⟩ | ⟨⟨hu, hwC⟩, h1', h2'⟩))
          · exact ⟨⟨Or.inl rfl, Or.inr hwC⟩, h1', h2'⟩
          · exact ⟨⟨Or.inr hu, Or.inl hwB⟩, h1', h2'⟩
          · exact ⟨⟨Or.inr hu, Or.inr hwC⟩, h1', h2'⟩
      have hd1 : Disjoint (({v} ×ˢ C).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))
          (((A ×ˢ B).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)) ∪
           ((A ×ˢ C).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))) := by
        rw [Finset.disjoint_left]
        intro ⟨u, w⟩ h1' h2'
        have huv : u = v := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).1
        subst huv
        rcases Finset.mem_union.mp h2' with hAB | hAC'
        · exact hv_not_A (Finset.mem_product.mp (Finset.mem_filter.mp hAB).1).1
        · exact hv_not_A (Finset.mem_product.mp (Finset.mem_filter.mp hAC').1).1
      have hd2 : Disjoint ((A ×ˢ B).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))
          ((A ×ˢ C).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)) := by
        rw [Finset.disjoint_left]
        intro ⟨u, w⟩ h1' h2'
        exact Finset.disjoint_left.mp hBC
          (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).2
          (Finset.mem_product.mp (Finset.mem_filter.mp h2').1).2
      have hvC : (({v} ×ˢ C).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card = C.card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro ⟨_, w⟩ h; exact (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2
        · intro ⟨u1, w1⟩ h1' ⟨u2, w2⟩ h2' heq
          have e1 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).1
          have e2 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2').1).1
          exact Prod.ext (e1.trans e2.symm) heq
        · intro w hw
          have h := (Finset.mem_filter.mp hw).2
          exact ⟨(v, w), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self v, hw⟩, h.2.1, h.2.2⟩, rfl⟩
      rw [h1, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, hvC, add_assoc]
    rw [harcs, hnon] at hfail
    exact hfail

/-- Steps B and C: every vertex has `2 ≤ nonDeg v`. -/
private lemma step_nondeg_ge2 {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hg : NoSmallCycle G)
    (hnbhd_cut1 : ∀ v : V, (nonSet G v).card + nonBetween G (inSet G v) (outSet G v) +
      nonBetween G (inSet G v) (nonSet G v) < 2 * arcsBetween G (nonSet G v) (inSet G v))
    (hnbhd_cut2 : ∀ v : V, (nonSet G v).card + nonBetween G (outSet G v) (inSet G v) +
      nonBetween G (outSet G v) (nonSet G v) < 2 * arcsBetween G (outSet G v) (nonSet G v)) :
    ∀ v : V, 2 ≤ (nonSet G v).card := by
  have hnon_ge1 : ∀ v : V, 1 ≤ (nonSet G v).card := by
    intro v
    by_contra h0
    have hc0 : (nonSet G v).card = 0 := by omega
    have hC_empty : nonSet G v = ∅ := Finset.card_eq_zero.mp hc0
    have hfail := hnbhd_cut1 v
    rw [hC_empty] at hfail
    simp [arcsBetween] at hfail
  intro v
  by_contra hlt2
  have hc1 : (nonSet G v).card = 1 := by have := hnon_ge1 v; omega
  obtain ⟨w, hCw⟩ := Finset.card_eq_one.mp hc1
  have hf1 := hnbhd_cut1 v
  have hf2 := hnbhd_cut2 v
  rw [hCw, Finset.card_singleton] at hf1 hf2
  let A1 := (outSet G v).filter (fun x => G.Adj x w)
  let B1 := (inSet G v).filter (fun y => G.Adj w y)
  have hp_eq : arcsBetween G (outSet G v) {w} = A1.card := by
    unfold arcsBetween
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨x, u⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at h
      rcases h with ⟨⟨hx, rfl⟩, hxw⟩
      exact Finset.mem_filter.mpr ⟨hx, hxw⟩
    · intro ⟨x1, u1⟩ h1 ⟨x2, u2⟩ h2 heq
      have e1 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
      have e2 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
      exact Prod.ext heq (e1.trans e2.symm)
    · intro x hx
      have h := Finset.mem_filter.mp hx
      exact ⟨(x, w), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h.1, Finset.mem_singleton_self w⟩, h.2⟩, rfl⟩
  have hq_eq : arcsBetween G {w} (inSet G v) = B1.card := by
    unfold arcsBetween
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro ⟨u, y⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at h
      rcases h with ⟨⟨rfl, hy⟩, hwy⟩
      exact Finset.mem_filter.mpr ⟨hy, hwy⟩
    · intro ⟨u1, y1⟩ h1 ⟨u2, y2⟩ h2 heq
      have e1 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
      have e2 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
      exact Prod.ext (e1.trans e2.symm) heq
    · intro y hy
      have h := Finset.mem_filter.mp hy
      exact ⟨(w, y), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self w, h.1⟩, h.2⟩, rfl⟩
  have hAB_lb : A1.card * B1.card ≤ nonBetween G (outSet G v) (inSet G v) := by
    rw [← Finset.card_product]
    refine Finset.card_le_card ?_
    intro ⟨x, y⟩ hxy
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx'.1, hy'.1⟩,
      no_arc_out_in G hg v x hx'.1 y hy'.1,
      fun hyx => no_three_cycle hg hyx hx'.2 hy'.2⟩
  rw [nonBetween_comm] at hf1
  rw [hq_eq] at hf1
  rw [hp_eq] at hf2
  nlinarith

/-- Final 4-block slot step for `step_nondeg_ge3` once `A` and `B` are forced to be complete to `{w1, w2}`. -/
private lemma step_nondeg_ge3_slot {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hg : NoSmallCycle G)
    (ih : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Digraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → NoSmallCycle H → HasGoodFAS H)
    (hno : ¬ HasGoodFAS G)
    (v w1 w2 : V) (hCw : nonSet G v = {w1, w2}) (hc2 : (nonSet G v).card = 2)
    (a11 : ℕ)
    (hA_all : ∀ x ∈ outSet G v, G.Adj x w1 ∧ G.Adj x w2)
    (hB_all : ∀ y ∈ inSet G v, G.Adj w1 y ∧ G.Adj w2 y)
    (hA_card : (outSet G v).card = a11) (hB_card : (inSet G v).card = a11) :
    False := by
  let A := outSet G v
  let B := inSet G v
  let slot : V → ℕ := fun u =>
    if u ∈ A then 0 else if u ∈ nonSet G v then 1 else if u ∈ B then 2 else 3
  have hproper : ∀ k : ℕ, (univ.filter (fun u : V => slot u = k)).card < Fintype.card V := by
    intro k
    have hpart := deg_partition G hg v
    have hle_sum : A.card + B.card + (nonSet G v).card + 1 = Fintype.card V := hpart
    by_cases hk0 : k = 0
    · subst hk0
      have heq : univ.filter (fun u : V => slot u = 0) = A := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, slot]; split_ifs <;> simp_all
      rw [heq]; omega
    · by_cases hk1 : k = 1
      · subst hk1
        have hsub : univ.filter (fun u : V => slot u = 1) ⊆ nonSet G v := by
          intro u hu; simp only [Finset.mem_filter, slot] at hu; split_ifs at hu <;> simp_all
        exact lt_of_le_of_lt (Finset.card_le_card hsub) (by omega)
      · by_cases hk2 : k = 2
        · subst hk2
          have hsub : univ.filter (fun u : V => slot u = 2) ⊆ B := by
            intro u hu; simp only [Finset.mem_filter, slot] at hu; split_ifs at hu <;> simp_all
          exact lt_of_le_of_lt (Finset.card_le_card hsub) (by omega)
        · by_cases hk3 : k = 3
          · subst hk3
            have hsub : univ.filter (fun u : V => slot u = 3) ⊆ {v} := by
              intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, slot] at hu
              by_cases huA : u ∈ A
              · simp [huA] at hu
              · by_cases huC : u ∈ nonSet G v
                · simp [huA, huC] at hu
                · by_cases huB : u ∈ B
                  · simp [huA, huC, huB] at hu
                  · by_contra huv
                    exact huC (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      fun h => huv (by simp [h]),
                      fun h => huA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
                      fun h => huB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩)
            exact lt_of_le_of_lt (Finset.card_le_card hsub) (by simp; omega)
          · have heq : univ.filter (fun u : V => slot u = k) = ∅ := by
              ext u; simp [slot]; split_ifs <;> omega
            rw [heq, Finset.card_empty]; omega
  have hslot_A : ∀ u ∈ A, slot u = 0 := fun u hu => by simp [slot, hu]
  have hslot_C : ∀ u ∈ nonSet G v, slot u = 1 := fun u hu => by
    have hna : u ∉ A := fun ha => (Finset.mem_filter.mp hu).2.2.1 (Finset.mem_filter.mp ha).2
    simp [slot, hna, hu]
  have hslot_B : ∀ u ∈ B, slot u = 2 := fun u hu => by
    have hna : u ∉ A := fun ha => no_two_cycle hg (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hu).2
    have hnc : u ∉ nonSet G v := fun hc => (Finset.mem_filter.mp hc).2.2.2 (Finset.mem_filter.mp hu).2
    simp [slot, hna, hnc, hu]
  have hslot_v : slot v = 3 := by
    have hna : v ∉ A := fun ha => no_loop hg v (Finset.mem_filter.mp ha).2
    have hnc : v ∉ nonSet G v := fun hc => (Finset.mem_filter.mp hc).2.1 rfl
    have hnb : v ∉ B := fun hb => no_loop hg v (Finset.mem_filter.mp hb).2
    simp [slot, hna, hnc, hnb]
  have hback_le : ((univ ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2 ∧ slot p.2 < slot p.1)).card ≤ a11 := by
    have hsub : (univ ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2 ∧ slot p.2 < slot p.1) ⊆
        {v} ×ˢ A := by
      intro ⟨x, y⟩ h
      rcases Finset.mem_filter.mp h with ⟨_, hxy, hlt⟩
      have hx_class : x ∈ A ∨ x ∈ nonSet G v ∨ x ∈ B ∨ x = v := by
        by_cases h1 : x = v
        · exact Or.inr (Or.inr (Or.inr h1))
        · by_cases h2 : G.Adj v x
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
          · by_cases h3 : G.Adj x v
            · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)))
            · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩))
      have hy_class : y ∈ A ∨ y ∈ nonSet G v ∨ y ∈ B ∨ y = v := by
        by_cases h1 : y = v
        · exact Or.inr (Or.inr (Or.inr h1))
        · by_cases h2 : G.Adj v y
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
          · by_cases h3 : G.Adj y v
            · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)))
            · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩))
      rcases hx_class with hxA | hxC | hxB | rfl
      · rw [hslot_A x hxA] at hlt; omega
      · rw [hslot_C x hxC] at hlt
        rcases hy_class with hyA | hyC | hyB | rfl
        · rw [hCw] at hxC
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
          rcases hxC with rfl | rfl
          · exact (no_two_cycle hg (hA_all y hyA).1 hxy).elim
          · exact (no_two_cycle hg (hA_all y hyA).2 hxy).elim
        · rw [hslot_C y hyC] at hlt; omega
        · rw [hslot_B y hyB] at hlt; omega
        · rw [hslot_v] at hlt; omega
      · rw [hslot_B x hxB] at hlt
        rcases hy_class with hyA | hyC | hyB | rfl
        · exact (no_three_cycle hg hxy (hA_all y hyA).1 (hB_all x hxB).1).elim
        · rw [hCw] at hyC
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyC
          rcases hyC with rfl | rfl
          · exact (no_two_cycle hg (hB_all x hxB).1 hxy).elim
          · exact (no_two_cycle hg (hB_all x hxB).2 hxy).elim
        · rw [hslot_B y hyB] at hlt; omega
        · rw [hslot_v] at hlt; omega
      · rcases hy_class with hyA | hyC | hyB | rfl
        · exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hyA⟩
        · exact ((Finset.mem_filter.mp hyC).2.2.1 hxy).elim
        · exact (no_two_cycle hg (Finset.mem_filter.mp hyB).2 hxy).elim
        · exact (no_loop hg _ hxy).elim
    have hle := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_singleton, one_mul] at hle
    exact hle.trans (le_of_eq hA_card)
  have hcross_ge : 2 * (2 + a11 * a11) ≤
      ((univ ×ˢ univ).filter (fun p : V × V =>
        p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1 ∧ slot p.1 ≠ slot p.2)).card := by
    let P1 := {v} ×ˢ nonSet G v
    let P2 := nonSet G v ×ˢ {v}
    let P3 := A ×ˢ B
    let P4 := B ×ˢ A
    have hsub : ((P1 ∪ P2) ∪ P3) ∪ P4 ⊆ (univ ×ˢ univ).filter (fun p : V × V =>
        p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1 ∧ slot p.1 ≠ slot p.2) := by
      intro ⟨x, y⟩ hp
      simp only [P1, P2, P3, P4, Finset.mem_union, Finset.mem_product, Finset.mem_singleton] at hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      rcases hp with ((⟨rfl, hyC⟩ | ⟨hxC, rfl⟩) | ⟨hxA, hyB⟩) | ⟨hxB, hyA⟩
      · have h := (Finset.mem_filter.mp hyC).2
        rw [hslot_v, hslot_C y hyC]; exact ⟨h.1.symm, h.2.1, h.2.2, by decide⟩
      · have h := (Finset.mem_filter.mp hxC).2
        rw [hslot_C x hxC, hslot_v]; exact ⟨h.1, h.2.2, h.2.1, by decide⟩
      · rw [hslot_A x hxA, hslot_B y hyB]
        refine ⟨fun h => by
            change x = y at h; subst h
            exact no_two_cycle hg (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hyB).2,
          no_arc_out_in G hg v x hxA y hyB,
          fun hyx => no_three_cycle hg hyx (hA_all x hxA).1 (hB_all y hyB).1, by decide⟩
      · rw [hslot_B x hxB, hslot_A y hyA]
        refine ⟨fun h => by
            change x = y at h; subst h
            exact no_two_cycle hg (Finset.mem_filter.mp hyA).2 (Finset.mem_filter.mp hxB).2,
          fun hxy => no_three_cycle hg hxy (hA_all y hyA).1 (hB_all x hxB).1,
          no_arc_out_in G hg v y hyA x hxB, by decide⟩
    have hd12 : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
      have e1 := Finset.mem_singleton.mp (Finset.mem_product.mp h1).1
      exact (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2.1 e1
    have hd123 : Disjoint (P1 ∪ P2) P3 := by
      rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
      have hxA := (Finset.mem_product.mp h2).1
      rcases Finset.mem_union.mp h1 with h1' | h2'
      · exact no_loop hg v ((Finset.mem_singleton.mp (Finset.mem_product.mp h1').1) ▸ (Finset.mem_filter.mp hxA).2)
      · exact (Finset.mem_filter.mp (Finset.mem_product.mp h2').1).2.2.1 (Finset.mem_filter.mp hxA).2
    have hd1234 : Disjoint ((P1 ∪ P2) ∪ P3) P4 := by
      rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
      have hxB := (Finset.mem_product.mp h2).1
      rcases Finset.mem_union.mp h1 with h12 | h3'
      · rcases Finset.mem_union.mp h12 with h1' | h2'
        · exact no_loop hg v ((Finset.mem_singleton.mp (Finset.mem_product.mp h1').1) ▸ (Finset.mem_filter.mp hxB).2)
        · exact (Finset.mem_filter.mp (Finset.mem_product.mp h2').1).2.2.2 (Finset.mem_filter.mp hxB).2
      · exact no_two_cycle hg (Finset.mem_filter.mp (Finset.mem_product.mp h3').1).2 (Finset.mem_filter.mp hxB).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
      Finset.card_union_of_disjoint hd12] at hle
    simp only [P1, P2, P3, P4, Finset.card_product, Finset.card_singleton, one_mul, mul_one,
      hc2] at hle
    have hA' : A.card = a11 := hA_card
    have hB' : B.card = a11 := hB_card
    rw [hA', hB'] at hle
    omega
  have h4le : 4 * a11 ≤ 2 * (2 + a11 * a11) := by
    have : 0 ≤ ((a11 : ℤ) - 1) ^ 2 := sq_nonneg _
    have h4z : (4 : ℤ) * (a11 : ℤ) ≤ 2 * (2 + (a11 : ℤ) * (a11 : ℤ)) := by linarith
    exact_mod_cast h4z
  exact hno (hasGoodFAS_of_slot G hg ih slot hproper (by omega))

/-- Step D: every vertex has `3 ≤ nonDeg v` (for `n ≤ 10`). -/
private lemma step_nondeg_ge3 {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hg : NoSmallCycle G)
    (hn10 : Fintype.card V ≤ 10)
    (ih : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Digraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → NoSmallCycle H → HasGoodFAS H)
    (hno : ¬ HasGoodFAS G)
    (hdeg_out : ∀ v : V, (nonSet G v).card < 2 * (outSet G v).card)
    (hcut_fail : ∀ S : Finset V, 0 < S.card → S.card < Fintype.card V →
      nonBetween G S (univ \ S) < 2 * arcsBetween G (univ \ S) S)
    (hnbhd_cut1 : ∀ v : V, (nonSet G v).card + nonBetween G (inSet G v) (outSet G v) +
      nonBetween G (inSet G v) (nonSet G v) < 2 * arcsBetween G (nonSet G v) (inSet G v))
    (hnbhd_cut2 : ∀ v : V, (nonSet G v).card + nonBetween G (outSet G v) (inSet G v) +
      nonBetween G (outSet G v) (nonSet G v) < 2 * arcsBetween G (outSet G v) (nonSet G v))
    (hnon_ge2 : ∀ v : V, 2 ≤ (nonSet G v).card) :
    ∀ v : V, 3 ≤ (nonSet G v).card := by
  intro v
  by_contra hlt3
  have hc2 : (nonSet G v).card = 2 := by have := hnon_ge2 v; omega
  obtain ⟨w1', w2', hne', hCw'⟩ := Finset.card_eq_two.mp hc2
  obtain ⟨w1, w2, hne12, hCw, hno21⟩ :
      ∃ w1 w2 : V, w1 ≠ w2 ∧ nonSet G v = {w1, w2} ∧ ¬ G.Adj w2 w1 := by
    by_cases h21 : G.Adj w2' w1'
    · exact ⟨w2', w1', hne'.symm, by rw [hCw']; ext u; simp; tauto, no_two_cycle hg h21⟩
    · exact ⟨w1', w2', hne', hCw', h21⟩
  let A := outSet G v
  let B := inSet G v
  have hAB_le7 : A.card + B.card ≤ 7 := by
    have := deg_partition G hg v; dsimp only [A, B]; omega
  let A1 := A.filter (fun x => G.Adj x w1)
  let A2 := A.filter (fun x => G.Adj x w2)
  let B1 := B.filter (fun y => G.Adj w1 y)
  let B2 := B.filter (fun y => G.Adj w2 y)
  let a11 := (A1 ∩ A2).card
  let a10 := (A1 \ A2).card
  let a01 := (A2 \ A1).card
  let b11 := (B1 ∩ B2).card
  let b10 := (B1 \ B2).card
  let b01 := (B2 \ B1).card
  have hA1_c : A1.card = a11 + a10 := (Finset.card_inter_add_card_sdiff A1 A2).symm
  have hA2_c : A2.card = a11 + a01 := by
    dsimp only [a11, a01]; rw [Finset.inter_comm]; exact (Finset.card_inter_add_card_sdiff A2 A1).symm
  have hB1_c : B1.card = b11 + b10 := (Finset.card_inter_add_card_sdiff B1 B2).symm
  have hB2_c : B2.card = b11 + b01 := by
    dsimp only [b11, b01]; rw [Finset.inter_comm]; exact (Finset.card_inter_add_card_sdiff B2 B1).symm
  have hsum_le : a11 + a10 + a01 + b11 + b10 + b01 ≤ 7 := by
    have hAu : (A1 ∪ A2).card ≤ A.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hBu : (B1 ∪ B2).card ≤ B.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hAeq : (A1 ∪ A2).card + a11 = A1.card + A2.card := Finset.card_union_add_card_inter A1 A2
    have hBeq : (B1 ∪ B2).card + b11 = B1.card + B2.card := Finset.card_union_add_card_inter B1 B2
    omega
  have hgAB : a11 * b11 + a11 * (b10 + b01) + b11 * (a10 + a01) + a10 * b10 + a01 * b01 ≤
      nonBetween G A B := by
    have hsub : (A1 ×ˢ B1) ∪ (A2 ×ˢ B2) ⊆
        (A ×ˢ B).filter (fun p : V × V => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) := by
      intro ⟨x, y⟩ h
      rcases Finset.mem_union.mp h with h1 | h2
      · rcases Finset.mem_product.mp h1 with ⟨hx, hy⟩
        have hx' := Finset.mem_filter.mp hx
        have hy' := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx'.1, hy'.1⟩,
          no_arc_out_in G hg v x hx'.1 y hy'.1, fun hyx => no_three_cycle hg hyx hx'.2 hy'.2⟩
      · rcases Finset.mem_product.mp h2 with ⟨hx, hy⟩
        have hx' := Finset.mem_filter.mp hx
        have hy' := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx'.1, hy'.1⟩,
          no_arc_out_in G hg v x hx'.1 y hy'.1, fun hyx => no_three_cycle hg hyx hx'.2 hy'.2⟩
    have hucard : ((A1 ×ˢ B1) ∪ (A2 ×ˢ B2)).card + ((A1 ∩ A2) ×ˢ (B1 ∩ B2)).card =
        (A1 ×ˢ B1).card + (A2 ×ˢ B2).card := by
      have hinter : (A1 ×ˢ B1) ∩ (A2 ×ˢ B2) = (A1 ∩ A2) ×ˢ (B1 ∩ B2) := by
        ext ⟨x, y⟩; simp; tauto
      rw [← hinter]
      exact Finset.card_union_add_card_inter (A1 ×ˢ B1) (A2 ×ˢ B2)
    simp only [Finset.card_product] at hucard
    have hle := Finset.card_le_card hsub
    change ((A1 ×ˢ B1) ∪ (A2 ×ˢ B2)).card ≤ nonBetween G A B at hle
    rw [hA1_c, hA2_c, hB1_c, hB2_c] at hucard
    have h1 : a11 * b11 ≤ (a11 + a10) * (b11 + b10) + (a11 + a01) * (b11 + b01) := by nlinarith
    nlinarith
  let gAw1 := nonBetween G A {w1}
  let gAw2 := nonBetween G A {w2}
  let gBw1 := nonBetween G B {w1}
  let gBw2 := nonBetween G B {w2}
  have harc_Aw : ∀ w : V, arcsBetween G A {w} = (A.filter (fun x => G.Adj x w)).card := by
    intro w; unfold arcsBetween
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨x, u⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at h
      exact Finset.mem_filter.mpr ⟨h.1.1, h.1.2 ▸ h.2⟩
    · intro ⟨x1, u1⟩ h1 ⟨x2, u2⟩ h2 heq
      have e1 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
      have e2 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
      exact Prod.ext heq (e1.trans e2.symm)
    · intro x hx
      have h := Finset.mem_filter.mp hx
      exact ⟨(x, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, by simp⟩, h.2⟩, rfl⟩
  have harc_wB : ∀ w : V, arcsBetween G {w} B = (B.filter (fun y => G.Adj w y)).card := by
    intro w; unfold arcsBetween
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro ⟨u, y⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at h
      exact Finset.mem_filter.mpr ⟨h.1.2, h.1.1 ▸ h.2⟩
    · intro ⟨u1, y1⟩ h1 ⟨u2, y2⟩ h2 heq
      have e1 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
      have e2 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
      exact Prod.ext (e1.trans e2.symm) heq
    · intro y hy
      have h := Finset.mem_filter.mp hy
      exact ⟨(w, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simp, h.1⟩, h.2⟩, rfl⟩
  have harc_CB : arcsBetween G {w1, w2} B = B1.card + B2.card := by
    unfold arcsBetween
    have h1 : (({w1, w2} : Finset V) ×ˢ B).filter (fun p => G.Adj p.1 p.2) =
        (({w1} ×ˢ B).filter (fun p => G.Adj p.1 p.2)) ∪
        (({w2} ×ˢ B).filter (fun p => G.Adj p.1 p.2)) := by
      ext ⟨u, y⟩; simp [Finset.mem_filter, Finset.mem_product]; tauto
    have hd : Disjoint (({w1} ×ˢ B).filter (fun p => G.Adj p.1 p.2))
        (({w2} ×ˢ B).filter (fun p => G.Adj p.1 p.2)) := by
      rw [Finset.disjoint_left]; intro ⟨u, y⟩ h1' h2'
      have e1 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).1
      have e2 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2').1).1
      exact hne12 (e1.symm.trans e2)
    rw [h1, Finset.card_union_of_disjoint hd]
    exact congrArg₂ (· + ·) (harc_wB w1) (harc_wB w2)
  have harc_AC : arcsBetween G A {w1, w2} = A1.card + A2.card := by
    unfold arcsBetween
    have h1 : (A ×ˢ ({w1, w2} : Finset V)).filter (fun p => G.Adj p.1 p.2) =
        ((A ×ˢ {w1}).filter (fun p => G.Adj p.1 p.2)) ∪
        ((A ×ˢ {w2}).filter (fun p => G.Adj p.1 p.2)) := by
      ext ⟨x, u⟩; simp [Finset.mem_filter, Finset.mem_product]; tauto
    have hd : Disjoint ((A ×ˢ {w1}).filter (fun p => G.Adj p.1 p.2))
        ((A ×ˢ {w2}).filter (fun p => G.Adj p.1 p.2)) := by
      rw [Finset.disjoint_left]; intro ⟨x, u⟩ h1' h2'
      have e1 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).2
      have e2 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2').1).2
      exact hne12 (e1.symm.trans e2)
    rw [h1, Finset.card_union_of_disjoint hd]
    exact congrArg₂ (· + ·) (harc_Aw w1) (harc_Aw w2)
  have hnon_split : ∀ X : Finset V, nonBetween G X {w1, w2} = nonBetween G X {w1} + nonBetween G X {w2} := by
    intro X; unfold nonBetween
    have h1 : (X ×ˢ ({w1, w2} : Finset V)).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) =
        ((X ×ˢ {w1}).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)) ∪
        ((X ×ˢ {w2}).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)) := by
      ext ⟨x, u⟩; simp [Finset.mem_filter, Finset.mem_product]; tauto
    have hd : Disjoint ((X ×ˢ {w1}).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))
        ((X ×ˢ {w2}).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)) := by
      rw [Finset.disjoint_left]; intro ⟨x, u⟩ h1' h2'
      have e1 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).2
      have e2 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2').1).2
      exact hne12 (e1.symm.trans e2)
    rw [h1, Finset.card_union_of_disjoint hd]
  have hcut1 : 3 + nonBetween G A B + gBw1 + gBw2 ≤ 2 * (2 * b11 + b10 + b01) := by
    have hf := hnbhd_cut1 v
    change (nonSet G v).card + nonBetween G B A + nonBetween G B (nonSet G v) <
      2 * arcsBetween G (nonSet G v) B at hf
    rw [hCw, Finset.card_pair hne12, nonBetween_comm G B A, hnon_split B, harc_CB,
      hB1_c, hB2_c] at hf
    omega
  have hcut2 : 3 + nonBetween G A B + gAw1 + gAw2 ≤ 2 * (2 * a11 + a10 + a01) := by
    have hf := hnbhd_cut2 v
    change (nonSet G v).card + nonBetween G A B + nonBetween G A (nonSet G v) <
      2 * arcsBetween G A (nonSet G v) at hf
    rw [hCw, Finset.card_pair hne12, hnon_split A, harc_AC, hA1_c, hA2_c] at hf
    omega
  have hmixed_cut : ∀ wi wj : V, wi ≠ wj → nonSet G v = {wi, wj} →
      1 + nonBetween G A B + nonBetween G A {wi} + nonBetween G B {wj} +
        (if ¬ G.Adj wi wj ∧ ¬ G.Adj wj wi then 1 else 0) <
      2 * ((A.filter (fun x => G.Adj x wi)).card + (B.filter (fun y => G.Adj wj y)).card +
        (if G.Adj wj wi then 1 else 0)) := by
    intro wi wj hnij hCij
    have hwi_C : wi ∈ nonSet G v := by rw [hCij]; simp
    have hwj_C : wj ∈ nonSet G v := by rw [hCij]; simp
    have hwi_ne_v : wi ≠ v := (Finset.mem_filter.mp hwi_C).2.1
    have hwj_ne_v : wj ≠ v := (Finset.mem_filter.mp hwj_C).2.1
    have hv_not_B : v ∉ B := fun h => no_loop hg v (Finset.mem_filter.mp h).2
    have hwi_not_B : wi ∉ B := fun h => (Finset.mem_filter.mp hwi_C).2.2.2 (Finset.mem_filter.mp h).2
    have hwj_not_A : wj ∉ A := fun h => (Finset.mem_filter.mp hwj_C).2.2.1 (Finset.mem_filter.mp h).2
    have hwi_not_A : wi ∉ A := fun h => (Finset.mem_filter.mp hwi_C).2.2.1 (Finset.mem_filter.mp h).2
    have hwj_not_B : wj ∉ B := fun h => (Finset.mem_filter.mp hwj_C).2.2.2 (Finset.mem_filter.mp h).2
    let S := insert wi (insert v B)
    have hT_eq : univ \ S = insert wj A := by
      ext u
      simp only [S, A, B, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or]
      have hmemC : u ∈ nonSet G v ↔ u = wi ∨ u = wj := by rw [hCij]; simp
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases huA : u ∈ A
        · exact Or.inr huA
        · have huC : u ∈ nonSet G v :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2,
              fun h => huA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
              fun h => h3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
          exact Or.inl ((hmemC.mp huC).resolve_left h1)
      · rintro (rfl | huA)
        · exact ⟨hnij.symm, hwj_ne_v, hwj_not_B⟩
        · exact ⟨fun h => hwi_not_A (h ▸ huA),
            fun h => no_loop hg v (h ▸ (Finset.mem_filter.mp huA).2),
            fun h => no_two_cycle hg (Finset.mem_filter.mp huA).2 (Finset.mem_filter.mp h).2⟩
    have hS0 : 0 < S.card := Finset.card_pos.mpr ⟨wi, by simp [S]⟩
    have hSlt : S.card < Fintype.card V := by
      have hpart := deg_partition G hg v
      rw [hCij, Finset.card_pair hnij] at hpart
      have hApos : 0 < A.card := by have := hdeg_out v; dsimp only [A]; omega
      have hSc : S.card = B.card + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hwi_ne_v, hwi_not_B]),
          Finset.card_insert_of_notMem hv_not_B]
      dsimp only [A, B] at hApos hSc ⊢
      omega
    have hfail := hcut_fail S hS0 hSlt
    rw [hT_eq] at hfail
    have harcs : arcsBetween G (insert wj A) S =
        (A.filter (fun x => G.Adj x wi)).card + (B.filter (fun y => G.Adj wj y)).card +
          (if G.Adj wj wi then 1 else 0) := by
      unfold arcsBetween
      let P1 := (A ×ˢ {wi}).filter (fun p => G.Adj p.1 p.2)
      let P2 := ({wj} ×ˢ B).filter (fun p => G.Adj p.1 p.2)
      let P3 := ({(wj, wi)} : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)
      have heq : (insert wj A ×ˢ S).filter (fun p => G.Adj p.1 p.2) = (P1 ∪ P2) ∪ P3 := by
        ext ⟨u, y⟩
        simp only [P1, P2, P3, S, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨rfl | huA, rfl | rfl | hyB⟩, huy⟩
          · exact Or.inr ⟨⟨rfl, rfl⟩, huy⟩
          · exact ((Finset.mem_filter.mp hwj_C).2.2.2 huy).elim
          · exact Or.inl (Or.inr ⟨⟨rfl, hyB⟩, huy⟩)
          · exact Or.inl (Or.inl ⟨⟨huA, rfl⟩, huy⟩)
          · exact (no_two_cycle hg (Finset.mem_filter.mp huA).2 huy).elim
          · exact (no_arc_out_in G hg v u huA y hyB huy).elim
        · rintro ((⟨⟨huA, rfl⟩, huy⟩ | ⟨⟨rfl, hyB⟩, huy⟩) | ⟨⟨rfl, rfl⟩, huy⟩)
          · exact ⟨⟨Or.inr huA, Or.inl rfl⟩, huy⟩
          · exact ⟨⟨Or.inl rfl, Or.inr (Or.inr hyB)⟩, huy⟩
          · exact ⟨⟨Or.inl rfl, Or.inl rfl⟩, huy⟩
      have hd12 : Disjoint P1 P2 := by
        rw [Finset.disjoint_left]; intro ⟨u, y⟩ h1 h2
        exact hwj_not_A ((Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1) ▸
          (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1)
      have hd123 : Disjoint (P1 ∪ P2) P3 := by
        rw [Finset.disjoint_left]; intro ⟨u, y⟩ h1 h2
        have he := Finset.mem_singleton.mp (Finset.mem_filter.mp h2).1
        rcases Prod.mk.inj he with ⟨rfl, rfl⟩
        rcases Finset.mem_union.mp h1 with hA' | hB'
        · exact hwj_not_A (Finset.mem_product.mp (Finset.mem_filter.mp hA').1).1
        · exact hwi_not_B (Finset.mem_product.mp (Finset.mem_filter.mp hB').1).2
      have hP3 : P3.card = if G.Adj wj wi then 1 else 0 := by
        unfold P3
        by_cases h : G.Adj wj wi
        · rw [if_pos h, Finset.filter_singleton, if_pos h, Finset.card_singleton]
        · rw [if_neg h, Finset.filter_singleton, if_neg h, Finset.card_empty]
      rw [heq, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12, hP3]
      have h1' : P1.card = (A.filter (fun x => G.Adj x wi)).card := harc_Aw wi
      have h2' : P2.card = (B.filter (fun y => G.Adj wj y)).card := harc_wB wj
      omega
    have hnon : nonBetween G S (insert wj A) =
        1 + nonBetween G A B + nonBetween G A {wi} + nonBetween G B {wj} +
          (if ¬ G.Adj wi wj ∧ ¬ G.Adj wj wi then 1 else 0) := by
      let Q0 : Finset (V × V) := {(v, wj)}
      let Q1 := (B ×ˢ A).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)
      let Q2 := ({wi} ×ˢ A).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)
      let Q3 := (B ×ˢ {wj}).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)
      let Q4 := ({(wi, wj)} : Finset (V × V)).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)
      have heq : (S ×ˢ insert wj A).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) =
          (((Q0 ∪ Q1) ∪ Q2) ∪ Q3) ∪ Q4 := by
        ext ⟨u, y⟩
        simp only [Q0, Q1, Q2, Q3, Q4, S, Finset.mem_filter, Finset.mem_product,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨rfl | rfl | huB, rfl | hyA⟩, h1', h2'⟩
          · exact Or.inr ⟨⟨rfl, rfl⟩, h1', h2'⟩
          · exact Or.inl (Or.inl (Or.inr ⟨⟨rfl, hyA⟩, h1', h2'⟩))
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨rfl, rfl⟩)))
          · exact (h1' (Finset.mem_filter.mp hyA).2).elim
          · exact Or.inl (Or.inr ⟨⟨huB, rfl⟩, h1', h2'⟩)
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨huB, hyA⟩, h1', h2'⟩)))
        · rintro ((((⟨rfl, rfl⟩ | ⟨⟨huB, hyA⟩, h1', h2'⟩) | ⟨⟨rfl, hyA⟩, h1', h2'⟩) |
            ⟨⟨huB, rfl⟩, h1', h2'⟩) | ⟨⟨rfl, rfl⟩, h1', h2'⟩)
          · have hw := (Finset.mem_filter.mp hwj_C).2
            exact ⟨⟨Or.inr (Or.inl rfl), Or.inl rfl⟩, hw.2.1, hw.2.2⟩
          · exact ⟨⟨Or.inr (Or.inr huB), Or.inr hyA⟩, h1', h2'⟩
          · exact ⟨⟨Or.inl rfl, Or.inr hyA⟩, h1', h2'⟩
          · exact ⟨⟨Or.inr (Or.inr huB), Or.inl rfl⟩, h1', h2'⟩
          · exact ⟨⟨Or.inl rfl, Or.inl rfl⟩, h1', h2'⟩
      have hd01 : Disjoint Q0 Q1 := by
        rw [Finset.disjoint_left]; intro ⟨u, y⟩ h1 h2
        rcases Prod.mk.inj (Finset.mem_singleton.mp h1) with ⟨rfl, rfl⟩
        exact hv_not_B (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
      have hd012 : Disjoint (Q0 ∪ Q1) Q2 := by
        rw [Finset.disjoint_left]; intro ⟨u, y⟩ h1 h2
        have hu : u = wi := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
        subst hu
        rcases Finset.mem_union.mp h1 with h0 | h1'
        · exact hwi_ne_v (Prod.mk.inj (Finset.mem_singleton.mp h0)).1
        · exact hwi_not_B (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).1
      have hd0123 : Disjoint ((Q0 ∪ Q1) ∪ Q2) Q3 := by
        rw [Finset.disjoint_left]; intro ⟨u, y⟩ h1 h2
        have hy : y = wj := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
        subst hy
        have huB : u ∈ B := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
        rcases Finset.mem_union.mp h1 with h01 | h2'
        · rcases Finset.mem_union.mp h01 with h0 | h1'
          · exact hv_not_B ((Prod.mk.inj (Finset.mem_singleton.mp h0)).1 ▸ huB)
          · exact hwj_not_A (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).2
        · exact hwj_not_A (Finset.mem_product.mp (Finset.mem_filter.mp h2').1).2
      have hd01234 : Disjoint (((Q0 ∪ Q1) ∪ Q2) ∪ Q3) Q4 := by
        rw [Finset.disjoint_left]; intro ⟨u, y⟩ h1 h2
        rcases Prod.mk.inj (Finset.mem_singleton.mp (Finset.mem_filter.mp h2).1) with ⟨rfl, rfl⟩
        rcases Finset.mem_union.mp h1 with h012 | h3'
        · rcases Finset.mem_union.mp h012 with h01 | h2'
          · rcases Finset.mem_union.mp h01 with h0 | h1'
            · exact hwi_ne_v (Prod.mk.inj (Finset.mem_singleton.mp h0)).1
            · exact hwi_not_B (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).1
          · exact hwj_not_A (Finset.mem_product.mp (Finset.mem_filter.mp h2').1).2
        · exact hwi_not_B (Finset.mem_product.mp (Finset.mem_filter.mp h3').1).1
      have hQ4 : Q4.card = if ¬ G.Adj wi wj ∧ ¬ G.Adj wj wi then 1 else 0 := by
        unfold Q4
        by_cases h : ¬ G.Adj wi wj ∧ ¬ G.Adj wj wi
        · rw [if_pos h, Finset.filter_singleton, if_pos h, Finset.card_singleton]
        · rw [if_neg h, Finset.filter_singleton, if_neg h, Finset.card_empty]
      have hQ0 : Q0.card = 1 := Finset.card_singleton _
      have hQ1 : Q1.card = nonBetween G A B := nonBetween_comm G B A
      have hQ2 : Q2.card = nonBetween G A {wi} := nonBetween_comm G {wi} A
      have hQ3 : Q3.card = nonBetween G B {wj} := rfl
      change ((S ×ˢ insert wj A).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card = _
      rw [heq, Finset.card_union_of_disjoint hd01234, Finset.card_union_of_disjoint hd0123,
        Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
        hQ0, hQ1, hQ2, hQ3, hQ4]
    rw [harcs, hnon] at hfail
    exact hfail
  let e12 : ℕ := if G.Adj w1 w2 then 1 else 0
  let g12 : ℕ := if G.Adj w1 w2 then 0 else 1
  have hcut3 : 2 + nonBetween G A B + g12 + gAw1 + gBw2 ≤ 2 * (a11 + a10 + b11 + b01) := by
    have hf := hmixed_cut w1 w2 hne12 hCw
    rw [if_neg hno21, add_zero, hA1_c, hB2_c] at hf
    have hg12_eq : (if ¬ G.Adj w1 w2 ∧ ¬ G.Adj w2 w1 then 1 else 0) = g12 := by
      dsimp only [g12]; by_cases h : G.Adj w1 w2 <;> simp [h, hno21]
    rw [hg12_eq] at hf
    omega
  have hcut4 : 2 + nonBetween G A B + g12 + gAw2 + gBw1 ≤ 2 * (a11 + a01 + b11 + b10 + e12) := by
    have hCw_sw : nonSet G v = {w2, w1} := by rw [hCw]; ext u; simp; tauto
    have hf := hmixed_cut w2 w1 hne12.symm hCw_sw
    rw [hA2_c, hB1_c] at hf
    have hg12_eq : (if ¬ G.Adj w2 w1 ∧ ¬ G.Adj w1 w2 then 1 else 0) = g12 := by
      dsimp only [g12]; by_cases h : G.Adj w1 w2 <;> simp [h, hno21]
    rw [hg12_eq] at hf
    dsimp only [e12]
    by_cases h : G.Adj w1 w2 <;> simp only [h, ↓reduceIte] at hf ⊢ <;> omega
  have hmode : (e12 = 1 ∧ g12 = 0 ∧ a10 ≤ gAw2 ∧ b01 ≤ gBw1) ∨ (e12 = 0 ∧ g12 = 1) := by
    by_cases h12 : G.Adj w1 w2
    · left
      refine ⟨by simp [e12, h12], by simp [g12, h12], ?_, ?_⟩
      · have hsub : ((A1 \ A2) ×ˢ {w2}) ⊆
            (A ×ˢ {w2}).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) := by
          intro ⟨x, u⟩ hp
          rcases Finset.mem_product.mp hp with ⟨hx, hu⟩
          rw [Finset.mem_singleton] at hu; subst hu
          rcases Finset.mem_sdiff.mp hx with ⟨hx1, hnx2⟩
          have hxA : x ∈ A := (Finset.mem_filter.mp hx1).1
          have hxw1 : G.Adj x w1 := (Finset.mem_filter.mp hx1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxA, by simp⟩, ?_, ?_⟩
          · exact fun hxw2 => hnx2 (Finset.mem_filter.mpr ⟨hxA, hxw2⟩)
          · exact fun hw2x => no_three_cycle hg hxw1 h12 hw2x
        have hle := Finset.card_le_card hsub
        rw [Finset.card_product, Finset.card_singleton, mul_one] at hle
        exact hle
      · have hsub : ((B2 \ B1) ×ˢ {w1}) ⊆
            (B ×ˢ {w1}).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) := by
          intro ⟨y, u⟩ hp
          rcases Finset.mem_product.mp hp with ⟨hy, hu⟩
          rw [Finset.mem_singleton] at hu; subst hu
          rcases Finset.mem_sdiff.mp hy with ⟨hy2, hny1⟩
          have hyB : y ∈ B := (Finset.mem_filter.mp hy2).1
          have hw2y : G.Adj w2 y := (Finset.mem_filter.mp hy2).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyB, by simp⟩, ?_, ?_⟩
          · exact fun hyw1 => no_three_cycle hg h12 hw2y hyw1
          · exact fun hw1y => hny1 (Finset.mem_filter.mpr ⟨hyB, hw1y⟩)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_product, Finset.card_singleton, mul_one] at hle
        exact hle
    · right
      exact ⟨by simp [e12, h12], by simp [g12, h12]⟩
  obtain ⟨ha10, ha01, hb10, hb01, hab_eq, _, hgAw_le1, hgBw_le1⟩ :=
    nondeg2_algebra a11 a10 a01 b11 b10 b01 (nonBetween G A B) gAw1 gAw2 gBw1 gBw2 e12 g12
      hsum_le hmode hgAB hcut1 hcut2 hcut3 hcut4
  have hA12_eq : A1 = A2 := by
    have h1 : A1 \ A2 = ∅ := Finset.card_eq_zero.mp ha10
    have h2 : A2 \ A1 = ∅ := Finset.card_eq_zero.mp ha01
    exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h1)
      (Finset.sdiff_eq_empty_iff_subset.mp h2)
  have hB12_eq : B1 = B2 := by
    have h1 : B1 \ B2 = ∅ := Finset.card_eq_zero.mp hb10
    have h2 : B2 \ B1 = ∅ := Finset.card_eq_zero.mp hb01
    exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h1)
      (Finset.sdiff_eq_empty_iff_subset.mp h2)
  have hA_eq : A = A1 := by
    by_contra hneA
    let A0 := A \ A1
    have hA0_pos : 0 < A0.card := by
      rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
      intro hempty
      exact hneA (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hempty)
        (Finset.filter_subset _ _))
    have hA0_lt : A0.card < Fintype.card V := by
      have h1 : A0.card ≤ A.card := Finset.card_le_card Finset.sdiff_subset
      have h2 := deg_partition G hg v
      change A.card + B.card + (nonSet G v).card + 1 = Fintype.card V at h2
      omega
    let S := univ \ A0
    have hS0 : 0 < S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
    have hSlt : S.card < Fintype.card V := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
    have hfail := hcut_fail S hS0 hSlt
    have hsdiff : univ \ S = A0 := by ext u; simp [S]
    rw [hsdiff] at hfail
    have hzero : arcsBetween G A0 S = 0 := by
      unfold arcsBetween
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ⟨x, y⟩ hxy
      rcases Finset.mem_filter.mp hxy with ⟨hprod, hxy_adj⟩
      rcases Finset.mem_product.mp hprod with ⟨hx0, hyS⟩
      have hxA : x ∈ A := (Finset.mem_sdiff.mp hx0).1
      have hnx1 : x ∉ A1 := (Finset.mem_sdiff.mp hx0).2
      have hnx2 : x ∉ A2 := hA12_eq ▸ hnx1
      have hnx_w1 : ¬ G.Adj x w1 := fun h => hnx1 (Finset.mem_filter.mpr ⟨hxA, h⟩)
      have hnx_w2 : ¬ G.Adj x w2 := fun h => hnx2 (Finset.mem_filter.mpr ⟨hxA, h⟩)
      have h_in_C : G.Adj w1 x ∨ G.Adj w2 x := by
        by_contra hnone
        push Not at hnone
        have h1 : (x, w1) ∈ (A ×ˢ {w1}).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxA, by simp⟩, hnx_w1, hnone.1⟩
        have h2 : (x, w2) ∈ (A ×ˢ {w2}).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxA, by simp⟩, hnx_w2, hnone.2⟩
        have hg1 : 1 ≤ gAw1 := Finset.card_pos.mpr ⟨(x, w1), h1⟩
        have hg2 : 1 ≤ gAw2 := Finset.card_pos.mpr ⟨(x, w2), h2⟩
        omega
      have hy_not_A0 : y ∉ A0 := (Finset.mem_sdiff.mp hyS).2
      by_cases hyA : y ∈ A
      · have hyA1 : y ∈ A1 := by
          by_contra hny1; exact hy_not_A0 (Finset.mem_sdiff.mpr ⟨hyA, hny1⟩)
        have hyA2 : y ∈ A2 := hA12_eq ▸ hyA1
        rcases h_in_C with hw1x | hw2x
        · exact no_three_cycle hg hw1x hxy_adj (Finset.mem_filter.mp hyA1).2
        · exact no_three_cycle hg hw2x hxy_adj (Finset.mem_filter.mp hyA2).2
      · by_cases hyv : y = v
        · subst hyv; exact no_two_cycle hg (Finset.mem_filter.mp hxA).2 hxy_adj
        · by_cases hyB : y ∈ B
          · exact no_arc_out_in G hg v x hxA y hyB hxy_adj
          · have hyC : y ∈ nonSet G v :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyv,
                fun h => hyA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
                fun h => hyB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
            rw [hCw] at hyC
            simp only [Finset.mem_insert, Finset.mem_singleton] at hyC
            rcases hyC with rfl | rfl
            · exact hnx_w1 hxy_adj
            · exact hnx_w2 hxy_adj
    omega
  have hB_eq : B = B1 := by
    by_contra hneB
    let B0 := B \ B1
    have hB0_pos : 0 < B0.card := by
      rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
      intro hempty
      exact hneB (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hempty)
        (Finset.filter_subset _ _))
    have hB0_lt : B0.card < Fintype.card V := by
      have h1 : B0.card ≤ B.card := Finset.card_le_card Finset.sdiff_subset
      have h2 := deg_partition G hg v
      change A.card + B.card + (nonSet G v).card + 1 = Fintype.card V at h2
      omega
    have hfail := hcut_fail B0 hB0_pos hB0_lt
    have hzero : arcsBetween G (univ \ B0) B0 = 0 := by
      unfold arcsBetween
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ⟨x, y⟩ hxy
      rcases Finset.mem_filter.mp hxy with ⟨hprod, hxy_adj⟩
      rcases Finset.mem_product.mp hprod with ⟨hxS, hy0⟩
      have hyB : y ∈ B := (Finset.mem_sdiff.mp hy0).1
      have hny1 : y ∉ B1 := (Finset.mem_sdiff.mp hy0).2
      have hny2 : y ∉ B2 := hB12_eq ▸ hny1
      have hnw1_y : ¬ G.Adj w1 y := fun h => hny1 (Finset.mem_filter.mpr ⟨hyB, h⟩)
      have hnw2_y : ¬ G.Adj w2 y := fun h => hny2 (Finset.mem_filter.mpr ⟨hyB, h⟩)
      have h_out_C : G.Adj y w1 ∨ G.Adj y w2 := by
        by_contra hnone
        push Not at hnone
        have h1 : (y, w1) ∈ (B ×ˢ {w1}).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyB, by simp⟩, hnone.1, hnw1_y⟩
        have h2 : (y, w2) ∈ (B ×ˢ {w2}).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyB, by simp⟩, hnone.2, hnw2_y⟩
        have hg1 : 1 ≤ gBw1 := Finset.card_pos.mpr ⟨(y, w1), h1⟩
        have hg2 : 1 ≤ gBw2 := Finset.card_pos.mpr ⟨(y, w2), h2⟩
        omega
      have hx_not_B0 : x ∉ B0 := (Finset.mem_sdiff.mp hxS).2
      by_cases hxB : x ∈ B
      · have hxB1 : x ∈ B1 := by
          by_contra hnx1; exact hx_not_B0 (Finset.mem_sdiff.mpr ⟨hxB, hnx1⟩)
        have hxB2 : x ∈ B2 := hB12_eq ▸ hxB1
        rcases h_out_C with hyw1 | hyw2
        · exact no_three_cycle hg (Finset.mem_filter.mp hxB1).2 hxy_adj hyw1
        · exact no_three_cycle hg (Finset.mem_filter.mp hxB2).2 hxy_adj hyw2
      · by_cases hxv : x = v
        · subst hxv; exact no_two_cycle hg (Finset.mem_filter.mp hyB).2 hxy_adj
        · by_cases hxA : x ∈ A
          · exact no_arc_out_in G hg v x hxA y hyB hxy_adj
          · have hxC : x ∈ nonSet G v :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv,
                fun h => hxA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
                fun h => hxB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
            rw [hCw] at hxC
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
            rcases hxC with rfl | rfl
            · exact hnw1_y hxy_adj
            · exact hnw2_y hxy_adj
    omega
  have hA_card : A.card = a11 := by
    rw [hA_eq, hA1_c, ha10, add_zero]
  have hB_card : B.card = a11 := by
    rw [hB_eq, hB1_c, hb10, add_zero, hab_eq]
  have hA_all : ∀ x ∈ outSet G v, G.Adj x w1 ∧ G.Adj x w2 := fun x hx =>
    ⟨(Finset.mem_filter.mp (show x ∈ A1 by rw [← hA_eq]; exact hx)).2,
     (Finset.mem_filter.mp (show x ∈ A2 by rw [← hA12_eq, ← hA_eq]; exact hx)).2⟩
  have hB_all : ∀ y ∈ inSet G v, G.Adj w1 y ∧ G.Adj w2 y := fun y hy =>
    ⟨(Finset.mem_filter.mp (show y ∈ B1 by rw [← hB_eq]; exact hy)).2,
     (Finset.mem_filter.mp (show y ∈ B2 by rw [← hB12_eq, ← hB_eq]; exact hy)).2⟩
  exact step_nondeg_ge3_slot G hg ih hno v w1 w2 hCw hc2 a11 hA_all hB_all hA_card hB_card

/-- Case `n = 8`: when `nonDeg ≡ 3` and `degOut ≡ degIn ≡ 2`, either `C < B < v0 < A` or
`B < v0 < A < C` yields a feedback arc set of size at most `6`. -/
private lemma case_n8 {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hg : NoSmallCycle G)
    (hcard : Fintype.card V = 8)
    (hreg8 : ∀ v : V, (nonSet G v).card = 3 ∧ (outSet G v).card = 2 ∧ (inSet G v).card = 2) :
    HasGoodFAS G := by
  have hnonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v0⟩ := hnonempty
  let A := outSet G v0
  let B := inSet G v0
  let C := nonSet G v0
  have hAB_c : A.card = 2 ∧ B.card = 2 ∧ C.card = 3 := by
    have := hreg8 v0; exact ⟨this.2.1, this.2.2, this.1⟩
  have htot_arcs : arcsBetween G (A ∪ B) C + arcsBetween G C (A ∪ B) ≤ 12 := by
    have h1 : arcsBetween G (A ∪ B) C ≤ ∑ w ∈ C, (inSet G w).card := by
      unfold arcsBetween inSet
      have hsum : ∑ w ∈ C, (univ.filter (fun u => G.Adj u w)).card =
          ((univ ×ˢ C).filter (fun p : V × V => G.Adj p.1 p.2)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro ⟨w, u⟩ h
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, h.1⟩, h.2⟩
        · intro ⟨w1, u1⟩ _ ⟨w2, u2⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Sigma.ext h.2 (heq_of_eq h.1)
        · intro ⟨u, w⟩ h
          simp only [Finset.mem_filter, Finset.mem_product] at h
          exact ⟨⟨w, u⟩, Finset.mem_sigma.mpr ⟨h.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩, rfl⟩
      rw [hsum]
      exact Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.product_subset_product_left (Finset.subset_univ _)))
    have h2 : arcsBetween G C (A ∪ B) ≤ ∑ w ∈ C, (outSet G w).card := by
      unfold arcsBetween outSet
      have hsum : ∑ w ∈ C, (univ.filter (fun u => G.Adj w u)).card =
          ((C ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
        · intro ⟨w, u⟩ h
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, Finset.mem_univ _⟩, h.2⟩
        · intro ⟨w1, u1⟩ _ ⟨w2, u2⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Sigma.ext h.1 (heq_of_eq h.2)
        · intro ⟨w, u⟩ h
          simp only [Finset.mem_filter, Finset.mem_product] at h
          exact ⟨⟨w, u⟩, Finset.mem_sigma.mpr ⟨h.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩, rfl⟩
      rw [hsum]
      exact Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.product_subset_product_right (Finset.subset_univ _)))
    have hs1 : ∑ w ∈ C, (inSet G w).card = 6 := by
      rw [Finset.sum_congr rfl (fun w _ => (hreg8 w).2.2), Finset.sum_const, smul_eq_mul, hAB_c.2.2]
    have hs2 : ∑ w ∈ C, (outSet G w).card = 6 := by
      rw [Finset.sum_congr rfl (fun w _ => (hreg8 w).2.1), Finset.sum_const, smul_eq_mul, hAB_c.2.2]
    omega
  have hord8 : orderedNonEdges G = 24 := by
    rw [orderedNonEdges_eq_sum_nonDeg, Finset.sum_congr rfl (fun w _ => (hreg8 w).1),
      Finset.sum_const, smul_eq_mul, Finset.card_univ, hcard]
  have hbuild8 : ∀ (slot : V → ℕ),
      (∀ k, (univ.filter (fun u => slot u = k)).card ≤ 3) →
      ((univ ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2 ∧ slot p.2 < slot p.1)).card ≤ 6 →
      HasGoodFAS G := by
    intro slot hfib3 hback6
    let back := (univ ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2 ∧ slot p.2 < slot p.1)
    refine ⟨back, fun p hp => (Finset.mem_filter.mp hp).2.1, ?_, by dsimp only [back]; omega⟩
    intro m c hc
    have hle : ∀ u v, (deleteArcs G back).Adj u v → slot u ≤ slot v := by
      intro u v ⟨huv, hnb⟩
      by_contra hlt; push Not at hlt
      exact hnb (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, huv, hlt⟩)
    have hconst := cycle_const_of_le_rank slot hle hc
    let i0 : Fin m := ⟨0, by have := hc.1; omega⟩
    have hsub : Finset.univ.image c ⊆ univ.filter (fun u => slot u = slot (c i0)) := by
      intro u hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconst i i0⟩
    have hm3 : m ≤ 3 := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hc.2.1, Finset.card_fin] at h1
      exact h1.trans (hfib3 (slot (c i0)))
    exact hg m c hm3 ⟨hc.1, hc.2.1, fun i => (hc.2.2 i).1⟩
  have hclass : ∀ u : V, u ∈ C ∨ u ∈ B ∨ u = v0 ∨ u ∈ A := by
    intro u
    by_cases h1 : u = v0
    · exact Or.inr (Or.inr (Or.inl h1))
    · by_cases h2 : G.Adj v0 u
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)))
      · by_cases h3 : G.Adj u v0
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩))
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩)
  by_cases hle6 : arcsBetween G (A ∪ B) C ≤ 6
  · let slot : V → ℕ := fun u =>
      if u ∈ C then 0 else if u ∈ B then 1 else if u = v0 then 2 else 3
    apply hbuild8 slot
    · intro k
      by_cases hk0 : k = 0
      · subst hk0; exact (Finset.card_le_card (t := C) (fun u hu => by
          simp only [Finset.mem_filter, slot] at hu; split_ifs at hu <;> simp_all)).trans (by omega)
      · by_cases hk1 : k = 1
        · subst hk1; exact (Finset.card_le_card (t := B) (fun u hu => by
            simp only [Finset.mem_filter, slot] at hu; split_ifs at hu <;> simp_all)).trans (by omega)
        · by_cases hk2 : k = 2
          · subst hk2; exact (Finset.card_le_card (t := {v0}) (fun u hu => by
              simp only [Finset.mem_filter, Finset.mem_singleton, slot] at hu ⊢; split_ifs at hu <;> simp_all)).trans (by simp)
          · by_cases hk3 : k = 3
            · subst hk3; exact (Finset.card_le_card (t := A) (fun u hu => by
                simp only [Finset.mem_filter, slot] at hu
                rcases hclass u with hC | hB | rfl | hA
                · simp [hC] at hu
                · have hnc : u ∉ C := fun hc => (Finset.mem_filter.mp hc).2.2.2 (Finset.mem_filter.mp hB).2
                  simp [hnc, hB] at hu
                · have hnc : u ∉ C := fun hc => (Finset.mem_filter.mp hc).2.1 rfl
                  have hnb : u ∉ B := fun hb => no_loop hg u (Finset.mem_filter.mp hb).2
                  simp [hnc, hnb] at hu
                · exact hA)).trans (by omega)
            · have heq : univ.filter (fun u => slot u = k) = ∅ := by
                ext u; simp [slot]; split_ifs <;> omega
              rw [heq]; simp
    · refine (Finset.card_le_card ?_).trans hle6
      intro ⟨x, y⟩ h
      rcases Finset.mem_filter.mp h with ⟨_, hxy, hlt⟩
      have hsC : ∀ u ∈ C, slot u = 0 := fun u hu => by simp [slot, hu]
      have hsB : ∀ u ∈ B, slot u = 1 := fun u hu => by
        have hnc : u ∉ C := fun hc => (Finset.mem_filter.mp hc).2.2.2 (Finset.mem_filter.mp hu).2
        simp [slot, hnc, hu]
      have hsv : slot v0 = 2 := by
        have hnc : v0 ∉ C := fun hc => (Finset.mem_filter.mp hc).2.1 rfl
        have hnb : v0 ∉ B := fun hb => no_loop hg v0 (Finset.mem_filter.mp hb).2
        simp [slot, hnc, hnb]
      have hsA : ∀ u ∈ A, slot u = 3 := fun u hu => by
        have hnc : u ∉ C := fun hc => (Finset.mem_filter.mp hc).2.2.1 (Finset.mem_filter.mp hu).2
        have hnb : u ∉ B := fun hb => no_two_cycle hg (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hb).2
        have hnv : u ≠ v0 := fun hv => no_loop hg v0 (hv ▸ (Finset.mem_filter.mp hu).2)
        simp [slot, hnc, hnb, hnv]
      rcases hclass x with hxC | hxB | rfl | hxA <;> rcases hclass y with hyC | hyB | rfl | hyA
      · rw [hsC x hxC, hsC y hyC] at hlt; omega
      · rw [hsC x hxC, hsB y hyB] at hlt; omega
      · rw [hsC x hxC, hsv] at hlt; omega
      · rw [hsC x hxC, hsA y hyA] at hlt; omega
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_union_right _ hxB, hyC⟩, hxy⟩
      · rw [hsB x hxB, hsB y hyB] at hlt; omega
      · rw [hsB x hxB, hsv] at hlt; omega
      · rw [hsB x hxB, hsA y hyA] at hlt; omega
      · exact ((Finset.mem_filter.mp hyC).2.2.1 hxy).elim
      · exact (no_two_cycle hg (Finset.mem_filter.mp hyB).2 hxy).elim
      · exact (no_loop hg _ hxy).elim
      · rw [hsv, hsA y hyA] at hlt; omega
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_union_left _ hxA, hyC⟩, hxy⟩
      · exact (no_arc_out_in G hg v0 x hxA y hyB hxy).elim
      · exact (no_two_cycle hg (Finset.mem_filter.mp hxA).2 hxy).elim
      · rw [hsA x hxA, hsA y hyA] at hlt; omega
  · have hle6' : arcsBetween G C (A ∪ B) ≤ 6 := by omega
    let slot : V → ℕ := fun u =>
      if u ∈ B then 0 else if u = v0 then 1 else if u ∈ A then 2 else 3
    apply hbuild8 slot
    · intro k
      by_cases hk0 : k = 0
      · subst hk0; exact (Finset.card_le_card (t := B) (fun u hu => by
          simp only [Finset.mem_filter, slot] at hu; split_ifs at hu <;> simp_all)).trans (by omega)
      · by_cases hk1 : k = 1
        · subst hk1; exact (Finset.card_le_card (t := {v0}) (fun u hu => by
            simp only [Finset.mem_filter, Finset.mem_singleton, slot] at hu ⊢; split_ifs at hu <;> simp_all)).trans (by simp)
        · by_cases hk2 : k = 2
          · subst hk2; exact (Finset.card_le_card (t := A) (fun u hu => by
              simp only [Finset.mem_filter, slot] at hu; split_ifs at hu <;> simp_all)).trans (by omega)
          · by_cases hk3 : k = 3
            · subst hk3; exact (Finset.card_le_card (t := C) (fun u hu => by
                simp only [Finset.mem_filter, slot] at hu
                rcases hclass u with hC | hB | rfl | hA
                · exact hC
                · simp [hB] at hu
                · have hnb : u ∉ B := fun hb => no_loop hg u (Finset.mem_filter.mp hb).2
                  simp only [hnb, ↓reduceIte] at hu
                  omega
                · have hnb : u ∉ B := fun hb => no_two_cycle hg (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hb).2
                  have hnv : u ≠ v0 := fun hv => no_loop hg v0 (hv ▸ (Finset.mem_filter.mp hA).2)
                  simp [hnb, hnv, hA] at hu)).trans (by omega)
            · have heq : univ.filter (fun u => slot u = k) = ∅ := by
                ext u; simp [slot]; split_ifs <;> omega
              rw [heq]; simp
    · refine (Finset.card_le_card ?_).trans hle6'
      intro ⟨x, y⟩ h
      rcases Finset.mem_filter.mp h with ⟨_, hxy, hlt⟩
      have hsB : ∀ u ∈ B, slot u = 0 := fun u hu => by simp [slot, hu]
      have hsv : slot v0 = 1 := by
        have hnb : v0 ∉ B := fun hb => no_loop hg v0 (Finset.mem_filter.mp hb).2
        simp [slot, hnb]
      have hsA : ∀ u ∈ A, slot u = 2 := fun u hu => by
        have hnb : u ∉ B := fun hb => no_two_cycle hg (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hb).2
        have hnv : u ≠ v0 := fun hv => no_loop hg v0 (hv ▸ (Finset.mem_filter.mp hu).2)
        simp [slot, hnb, hnv, hu]
      have hsC : ∀ u ∈ C, slot u = 3 := fun u hu => by
        have hnb : u ∉ B := fun hb => (Finset.mem_filter.mp hu).2.2.2 (Finset.mem_filter.mp hb).2
        have hnv : u ≠ v0 := (Finset.mem_filter.mp hu).2.1
        have hna : u ∉ A := fun ha => (Finset.mem_filter.mp hu).2.2.1 (Finset.mem_filter.mp ha).2
        simp [slot, hnb, hnv, hna]
      rcases hclass x with hxC | hxB | rfl | hxA <;> rcases hclass y with hyC | hyB | rfl | hyA
      · rw [hsC x hxC, hsC y hyC] at hlt; omega
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxC, Finset.mem_union_right _ hyB⟩, hxy⟩
      · exact ((Finset.mem_filter.mp hxC).2.2.2 hxy).elim
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxC, Finset.mem_union_left _ hyA⟩, hxy⟩
      · rw [hsB x hxB, hsC y hyC] at hlt; omega
      · rw [hsB x hxB, hsB y hyB] at hlt; omega
      · rw [hsB x hxB, hsv] at hlt; omega
      · rw [hsB x hxB, hsA y hyA] at hlt; omega
      · rw [hsv, hsC y hyC] at hlt; omega
      · exact (no_two_cycle hg (Finset.mem_filter.mp hyB).2 hxy).elim
      · exact (no_loop hg _ hxy).elim
      · rw [hsv, hsA y hyA] at hlt; omega
      · rw [hsA x hxA, hsC y hyC] at hlt; omega
      · exact (no_arc_out_in G hg v0 x hxA y hyB hxy).elim
      · exact (no_two_cycle hg (Finset.mem_filter.mp hxA).2 hxy).elim
      · rw [hsA x hxA, hsA y hyA] at hlt; omega

/-- Case `n = 10`, Part 1a: per-vertex neighborhood cut margin inequality `M_3(v) + M_4(v)`. -/
private lemma case_n10_margins {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hg : NoSmallCycle G)
    (hcard10 : Fintype.card V = 10)
    (hnon_eq3 : ∀ v : V, (nonSet G v).card = 3 ∧ 2 ≤ (outSet G v).card ∧ 2 ≤ (inSet G v).card)
    (hnbhd_cut1 : ∀ v : V, (nonSet G v).card + nonBetween G (inSet G v) (outSet G v) +
      nonBetween G (inSet G v) (nonSet G v) < 2 * arcsBetween G (nonSet G v) (inSet G v))
    (hnbhd_cut2 : ∀ v : V, (nonSet G v).card + nonBetween G (outSet G v) (inSet G v) +
      nonBetween G (outSet G v) (nonSet G v) < 2 * arcsBetween G (outSet G v) (nonSet G v)) :
    ∀ v : V,
      (4 * ((outSet G v).card : ℤ) * ((inSet G v).card : ℤ) - 20 : ℤ) +
      4 * (((inSet G v ×ˢ inSet G v).filter (fun p : V × V => G.Adj p.1 p.2)).card : ℤ) +
      4 * (((outSet G v ×ˢ outSet G v).filter (fun p : V × V => G.Adj p.1 p.2)).card : ℤ) ≤
        2 * (∑ u ∈ inSet G v, ((inSet G u).card : ℤ)) +
        2 * (∑ u ∈ outSet G v, ((outSet G u).card : ℤ)) := by
  have hdeg6 : ∀ v : V, (outSet G v).card + (inSet G v).card = 6 := by
    intro v; have := deg_partition G hg v; have := (hnon_eq3 v).1; omega
  have hM3_formula : ∀ v : V,
      let b := (inSet G v).card
      let eB := ((inSet G v ×ˢ inSet G v).filter (fun p : V × V => G.Adj p.1 p.2)).card
      (3 : ℤ) + 3 * b - (b * (b - 1) : ℤ) + 4 * eB <
        2 * (∑ u ∈ inSet G v, ((inSet G u).card : ℤ)) := by
    intro v
    let A := outSet G v
    let B := inSet G v
    let C := nonSet G v
    let eB := ((B ×ˢ B).filter (fun p : V × V => G.Adj p.1 p.2)).card
    let gB := ((B ×ˢ B).filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card
    have harc_sum : arcsBetween G C B + eB = ∑ u ∈ B, (inSet G u).card := by
      have h1 : ∑ u ∈ B, (inSet G u).card =
          ((univ ×ˢ B).filter (fun p : V × V => G.Adj p.1 p.2)).card := by
        unfold inSet
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro ⟨u, x⟩ h
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, h.1⟩, h.2⟩
        · intro ⟨u1, x1⟩ _ ⟨u2, x2⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Sigma.ext h.2 (heq_of_eq h.1)
        · intro ⟨x, u⟩ h
          simp only [Finset.mem_filter, Finset.mem_product] at h
          exact ⟨⟨u, x⟩, Finset.mem_sigma.mpr ⟨h.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩, rfl⟩
      rw [h1]
      unfold arcsBetween
      have hpart : (univ ×ˢ B).filter (fun p : V × V => G.Adj p.1 p.2) =
          ((C ×ˢ B).filter (fun p => G.Adj p.1 p.2)) ∪ ((B ×ˢ B).filter (fun p => G.Adj p.1 p.2)) := by
        ext ⟨x, u⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨huB, hxu⟩
          by_cases hxB : x ∈ B
          · exact Or.inr ⟨⟨hxB, huB⟩, hxu⟩
          · by_cases hxv : x = v
            · subst hxv; exact (no_two_cycle hg (Finset.mem_filter.mp huB).2 hxu).elim
            · by_cases hxA : x ∈ A
              · exact (no_arc_out_in G hg v x hxA u huB hxu).elim
              · exact Or.inl ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv,
                  fun h => hxA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
                  fun h => hxB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩, huB⟩, hxu⟩
        · rintro (⟨⟨_, huB⟩, hxu⟩ | ⟨⟨_, huB⟩, hxu⟩)
          · exact ⟨huB, hxu⟩
          · exact ⟨huB, hxu⟩
      have hdisj : Disjoint ((C ×ˢ B).filter (fun p => G.Adj p.1 p.2))
          ((B ×ˢ B).filter (fun p => G.Adj p.1 p.2)) := by
        rw [Finset.disjoint_left]; intro ⟨x, u⟩ h1' h2'
        exact (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).1).2.2.2
          (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2').1).1).2
      rw [hpart, Finset.card_union_of_disjoint hdisj]
    have hnon_sum : nonBetween G B A + nonBetween G B C + gB = 3 * B.card := by
      have h1 : 3 * B.card =
          ((B ×ˢ univ).filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card := by
        have hsum : ∑ u ∈ B, (nonSet G u).card =
            ((B ×ˢ univ).filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card := by
          unfold nonSet
          rw [← Finset.card_sigma]
          refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
          · intro ⟨u, x⟩ h
            simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, Finset.mem_univ _⟩,
              h.2.1.symm, h.2.2.1, h.2.2.2⟩
          · intro ⟨u1, x1⟩ _ ⟨u2, x2⟩ _ h
            simp only [Prod.mk.injEq] at h
            exact Sigma.ext h.1 (heq_of_eq h.2)
          · intro ⟨u, x⟩ h
            simp only [Finset.mem_filter, Finset.mem_product] at h
            exact ⟨⟨u, x⟩, Finset.mem_sigma.mpr ⟨h.1.1, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, h.2.1.symm, h.2.2.1, h.2.2.2⟩⟩, rfl⟩
        rw [← hsum, Finset.sum_congr rfl (fun u _ => (hnon_eq3 u).1), Finset.sum_const,
          smul_eq_mul, mul_comm]
      rw [h1]
      unfold nonBetween
      let Q1 := (B ×ˢ A).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)
      let Q2 := (B ×ˢ C).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)
      let Q3 := (B ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)
      have hpart : (B ×ˢ univ).filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) =
          (Q1 ∪ Q2) ∪ Q3 := by
        ext ⟨u, x⟩
        simp only [Q1, Q2, Q3, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
          Finset.mem_univ, and_true]
        constructor
        · rintro ⟨huB, hne, h1', h2'⟩
          by_cases hxA : x ∈ A
          · exact Or.inl (Or.inl ⟨⟨huB, hxA⟩, h1', h2'⟩)
          · by_cases hxB : x ∈ B
            · exact Or.inr ⟨⟨huB, hxB⟩, hne, h1', h2'⟩
            · by_cases hxv : x = v
              · subst hxv; exact (h1' (Finset.mem_filter.mp huB).2).elim
              · exact Or.inl (Or.inr ⟨⟨huB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv,
                  fun h => hxA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
                  fun h => hxB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩, h1', h2'⟩)
        · rintro ((⟨⟨huB, hxA⟩, h1', h2'⟩ | ⟨⟨huB, hxC⟩, h1', h2'⟩) | ⟨⟨huB, _⟩, hne, h1', h2'⟩)
          · exact ⟨huB, fun h => no_two_cycle hg (Finset.mem_filter.mp hxA).2 (h ▸ (Finset.mem_filter.mp huB).2), h1', h2'⟩
          · exact ⟨huB, fun h => (Finset.mem_filter.mp hxC).2.2.2 (h ▸ (Finset.mem_filter.mp huB).2), h1', h2'⟩
          · exact ⟨huB, hne, h1', h2'⟩
      have hd12 : Disjoint Q1 Q2 := by
        rw [Finset.disjoint_left]; intro ⟨u, x⟩ h1' h2'
        exact (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2').1).2).2.2.1
          (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).2).2
      have hd123 : Disjoint (Q1 ∪ Q2) Q3 := by
        rw [Finset.disjoint_left]; intro ⟨u, x⟩ h1' h2'
        have hxB := (Finset.mem_product.mp (Finset.mem_filter.mp h2').1).2
        rcases Finset.mem_union.mp h1' with hA' | hC'
        · exact no_two_cycle hg (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hA').1).2).2
            (Finset.mem_filter.mp hxB).2
        · exact (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hC').1).2).2.2.2
            (Finset.mem_filter.mp hxB).2
      rw [hpart, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
    have hB_pairs : 2 * eB + gB = B.card * (B.card - 1) := by
      let Off := (B ×ˢ B).filter (fun p : V × V => p.1 ≠ p.2)
      have hOff_card : Off.card = B.card * (B.card - 1) := by
        have h1 : Off.card + B.card = (B ×ˢ B).card := by
          let Diag := (B ×ˢ B).filter (fun p : V × V => p.1 = p.2)
          have hDiag : Diag.card = B.card := by
            refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
            · intro ⟨u, w⟩ h; exact (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
            · intro ⟨u1, w1⟩ h1 ⟨u2, w2⟩ h2 heq
              have e1 : u1 = w1 := (Finset.mem_filter.mp h1).2
              have e2 : u2 = w2 := (Finset.mem_filter.mp h2).2
              exact Prod.ext heq (e1.symm.trans (heq.trans e2))
            · intro u hu; exact ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩
          rw [← hDiag, add_comm]
          simpa [Diag, Off] using Finset.card_filter_add_card_filter_not
            (s := B ×ˢ B) (p := fun p : V × V => p.1 = p.2)
        rw [Finset.card_product] at h1
        have hBpos : 1 ≤ B.card := by have := (hnon_eq3 v).2.2; dsimp only [B]; omega
        have hmul : B.card * (B.card - 1) + B.card = B.card * B.card := by
          calc
            B.card * (B.card - 1) + B.card = B.card * ((B.card - 1) + 1) := by ring
            _ = B.card * B.card := by rw [Nat.sub_add_cancel hBpos]
        omega
      let E1 := (B ×ˢ B).filter (fun p : V × V => G.Adj p.1 p.2)
      let E2 := (B ×ˢ B).filter (fun p : V × V => G.Adj p.2 p.1)
      let G0 := (B ×ˢ B).filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)
      have hE2_card : E2.card = eB := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro ⟨u, w⟩ h
          simp only [E2, Finset.mem_filter, Finset.mem_product] at h ⊢
          exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
        · intro ⟨u1, w1⟩ _ ⟨u2, w2⟩ _ h
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
        · intro ⟨u, w⟩ h
          simp only [E2, Finset.mem_filter, Finset.mem_product] at h ⊢
          exact ⟨(w, u), ⟨⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩
      have hpart : Off = (E1 ∪ E2) ∪ G0 := by
        ext ⟨u, w⟩
        simp only [Off, E1, E2, G0, Finset.mem_filter, Finset.mem_product, Finset.mem_union]
        constructor
        · rintro ⟨hmem, hne⟩
          by_cases h1 : G.Adj u w
          · exact Or.inl (Or.inl ⟨hmem, h1⟩)
          · by_cases h2 : G.Adj w u
            · exact Or.inl (Or.inr ⟨hmem, h2⟩)
            · exact Or.inr ⟨hmem, hne, h1, h2⟩
        · rintro ((⟨hmem, h1⟩ | ⟨hmem, h2⟩) | ⟨hmem, hne, _, _⟩)
          · exact ⟨hmem, fun h => no_loop hg u (h ▸ h1)⟩
          · exact ⟨hmem, fun h => no_loop hg u (h ▸ h2)⟩
          · exact ⟨hmem, hne⟩
      have hd12 : Disjoint E1 E2 := by
        rw [Finset.disjoint_left]; intro ⟨u, w⟩ h1 h2
        exact no_two_cycle hg (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hd123 : Disjoint (E1 ∪ E2) G0 := by
        rw [Finset.disjoint_left]; intro ⟨u, w⟩ h1 h2
        have h := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h1' | h2'
        · exact h.2.1 (Finset.mem_filter.mp h1').2
        · exact h.2.2 (Finset.mem_filter.mp h2').2
      rw [← hOff_card, hpart, Finset.card_union_of_disjoint hd123,
        Finset.card_union_of_disjoint hd12, hE2_card]
      dsimp only [eB, gB, E1, G0]
      omega
    have hf1 := hnbhd_cut1 v
    rw [(hnon_eq3 v).1] at hf1
    have hcast_sum : (∑ u ∈ B, ((inSet G u).card : ℤ)) = ((∑ u ∈ B, (inSet G u).card : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast_sum]
    have hBpos : 1 ≤ B.card := by have := (hnon_eq3 v).2.2; dsimp only [B]; omega
    have hmul_cast : ((B.card * (B.card - 1) : ℕ) : ℤ) = (B.card : ℤ) * ((B.card : ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hBpos, Nat.cast_one]
    have hf1_z : (3 : ℤ) + (nonBetween G B A : ℤ) + (nonBetween G B C : ℤ) <
        2 * (arcsBetween G C B : ℤ) := by exact_mod_cast hf1
    have harc_z : (arcsBetween G C B : ℤ) + (eB : ℤ) = ((∑ u ∈ B, (inSet G u).card : ℕ) : ℤ) := by
      exact_mod_cast harc_sum
    have hnon_z : (nonBetween G B A : ℤ) + (nonBetween G B C : ℤ) + (gB : ℤ) = 3 * (B.card : ℤ) := by
      exact_mod_cast hnon_sum
    have hBp_z : 2 * (eB : ℤ) + (gB : ℤ) = (B.card : ℤ) * ((B.card : ℤ) - 1) := by
      rw [← hmul_cast]; exact_mod_cast hB_pairs
    linarith
  have hM4_formula : ∀ v : V,
      let a := (outSet G v).card
      let eA := ((outSet G v ×ˢ outSet G v).filter (fun p : V × V => G.Adj p.1 p.2)).card
      (3 : ℤ) + 3 * a - (a * (a - 1) : ℤ) + 4 * eA <
        2 * (∑ u ∈ outSet G v, ((outSet G u).card : ℤ)) := by
    intro v
    let A := outSet G v
    let B := inSet G v
    let C := nonSet G v
    let eA := ((A ×ˢ A).filter (fun p : V × V => G.Adj p.1 p.2)).card
    let gA := ((A ×ˢ A).filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card
    have harc_sum : arcsBetween G A C + eA = ∑ u ∈ A, (outSet G u).card := by
      have h1 : ∑ u ∈ A, (outSet G u).card =
          ((A ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2)).card := by
        unfold outSet
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
        · intro ⟨u, x⟩ h
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, Finset.mem_univ _⟩, h.2⟩
        · intro ⟨u1, x1⟩ _ ⟨u2, x2⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Sigma.ext h.1 (heq_of_eq h.2)
        · intro ⟨u, x⟩ h
          simp only [Finset.mem_filter, Finset.mem_product] at h
          exact ⟨⟨u, x⟩, Finset.mem_sigma.mpr ⟨h.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩, rfl⟩
      rw [h1]
      unfold arcsBetween
      have hpart : (A ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2) =
          ((A ×ˢ C).filter (fun p => G.Adj p.1 p.2)) ∪ ((A ×ˢ A).filter (fun p => G.Adj p.1 p.2)) := by
        ext ⟨u, x⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨huA, hux⟩
          by_cases hxA : x ∈ A
          · exact Or.inr ⟨⟨huA, hxA⟩, hux⟩
          · by_cases hxv : x = v
            · subst hxv; exact (no_two_cycle hg (Finset.mem_filter.mp huA).2 hux).elim
            · by_cases hxB : x ∈ B
              · exact (no_arc_out_in G hg v u huA x hxB hux).elim
              · exact Or.inl ⟨⟨huA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv,
                  fun h => hxA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
                  fun h => hxB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩, hux⟩
        · rintro (⟨⟨huA, _⟩, hux⟩ | ⟨⟨huA, _⟩, hux⟩)
          · exact ⟨huA, hux⟩
          · exact ⟨huA, hux⟩
      have hdisj : Disjoint ((A ×ˢ C).filter (fun p => G.Adj p.1 p.2))
          ((A ×ˢ A).filter (fun p => G.Adj p.1 p.2)) := by
        rw [Finset.disjoint_left]; intro ⟨u, x⟩ h1' h2'
        exact (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).2).2.2.1
          (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2').1).2).2
      rw [hpart, Finset.card_union_of_disjoint hdisj]
    have hnon_sum : nonBetween G A B + nonBetween G A C + gA = 3 * A.card := by
      have h1 : 3 * A.card =
          ((A ×ˢ univ).filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card := by
        have hsum : ∑ u ∈ A, (nonSet G u).card =
            ((A ×ˢ univ).filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card := by
          unfold nonSet
          rw [← Finset.card_sigma]
          refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
          · intro ⟨u, x⟩ h
            simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, Finset.mem_univ _⟩,
              h.2.1.symm, h.2.2.1, h.2.2.2⟩
          · intro ⟨u1, x1⟩ _ ⟨u2, x2⟩ _ h
            simp only [Prod.mk.injEq] at h
            exact Sigma.ext h.1 (heq_of_eq h.2)
          · intro ⟨u, x⟩ h
            simp only [Finset.mem_filter, Finset.mem_product] at h
            exact ⟨⟨u, x⟩, Finset.mem_sigma.mpr ⟨h.1.1, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, h.2.1.symm, h.2.2.1, h.2.2.2⟩⟩, rfl⟩
        rw [← hsum, Finset.sum_congr rfl (fun u _ => (hnon_eq3 u).1), Finset.sum_const,
          smul_eq_mul, mul_comm]
      rw [h1]
      unfold nonBetween
      let Q1 := (A ×ˢ B).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)
      let Q2 := (A ×ˢ C).filter (fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)
      let Q3 := (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)
      have hpart : (A ×ˢ univ).filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) =
          (Q1 ∪ Q2) ∪ Q3 := by
        ext ⟨u, x⟩
        simp only [Q1, Q2, Q3, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
          Finset.mem_univ, and_true]
        constructor
        · rintro ⟨huA, hne, h1', h2'⟩
          by_cases hxB : x ∈ B
          · exact Or.inl (Or.inl ⟨⟨huA, hxB⟩, h1', h2'⟩)
          · by_cases hxA : x ∈ A
            · exact Or.inr ⟨⟨huA, hxA⟩, hne, h1', h2'⟩
            · by_cases hxv : x = v
              · subst hxv; exact (h2' (Finset.mem_filter.mp huA).2).elim
              · exact Or.inl (Or.inr ⟨⟨huA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv,
                  fun h => hxA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
                  fun h => hxB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩, h1', h2'⟩)
        · rintro ((⟨⟨huA, hxB⟩, h1', h2'⟩ | ⟨⟨huA, hxC⟩, h1', h2'⟩) | ⟨⟨huA, _⟩, hne, h1', h2'⟩)
          · exact ⟨huA, fun h => no_two_cycle hg (Finset.mem_filter.mp huA).2 (h ▸ (Finset.mem_filter.mp hxB).2), h1', h2'⟩
          · exact ⟨huA, fun h => (Finset.mem_filter.mp hxC).2.2.1 (h ▸ (Finset.mem_filter.mp huA).2), h1', h2'⟩
          · exact ⟨huA, hne, h1', h2'⟩
      have hd12 : Disjoint Q1 Q2 := by
        rw [Finset.disjoint_left]; intro ⟨u, x⟩ h1' h2'
        exact (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2').1).2).2.2.2
          (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).2).2
      have hd123 : Disjoint (Q1 ∪ Q2) Q3 := by
        rw [Finset.disjoint_left]; intro ⟨u, x⟩ h1' h2'
        have hxA := (Finset.mem_product.mp (Finset.mem_filter.mp h2').1).2
        rcases Finset.mem_union.mp h1' with hB' | hC'
        · exact no_two_cycle hg (Finset.mem_filter.mp hxA).2
            (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hB').1).2).2
        · exact (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hC').1).2).2.2.1
            (Finset.mem_filter.mp hxA).2
      rw [hpart, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
    have hA_pairs : 2 * eA + gA = A.card * (A.card - 1) := by
      let Off := (A ×ˢ A).filter (fun p : V × V => p.1 ≠ p.2)
      have hOff_card : Off.card = A.card * (A.card - 1) := by
        have h1 : Off.card + A.card = (A ×ˢ A).card := by
          let Diag := (A ×ˢ A).filter (fun p : V × V => p.1 = p.2)
          have hDiag : Diag.card = A.card := by
            refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
            · intro ⟨u, w⟩ h; exact (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
            · intro ⟨u1, w1⟩ h1 ⟨u2, w2⟩ h2 heq
              have e1 : u1 = w1 := (Finset.mem_filter.mp h1).2
              have e2 : u2 = w2 := (Finset.mem_filter.mp h2).2
              exact Prod.ext heq (e1.symm.trans (heq.trans e2))
            · intro u hu; exact ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩
          rw [← hDiag, add_comm]
          simpa [Diag, Off] using Finset.card_filter_add_card_filter_not
            (s := A ×ˢ A) (p := fun p : V × V => p.1 = p.2)
        rw [Finset.card_product] at h1
        have hApos : 1 ≤ A.card := by have := (hnon_eq3 v).2.1; dsimp only [A]; omega
        have hmul : A.card * (A.card - 1) + A.card = A.card * A.card := by
          calc
            A.card * (A.card - 1) + A.card = A.card * ((A.card - 1) + 1) := by ring
            _ = A.card * A.card := by rw [Nat.sub_add_cancel hApos]
        omega
      let E1 := (A ×ˢ A).filter (fun p : V × V => G.Adj p.1 p.2)
      let E2 := (A ×ˢ A).filter (fun p : V × V => G.Adj p.2 p.1)
      let G0 := (A ×ˢ A).filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)
      have hE2_card : E2.card = eA := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro ⟨u, w⟩ h
          simp only [E2, Finset.mem_filter, Finset.mem_product] at h ⊢
          exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
        · intro ⟨u1, w1⟩ _ ⟨u2, w2⟩ _ h
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
        · intro ⟨u, w⟩ h
          simp only [E2, Finset.mem_filter, Finset.mem_product] at h ⊢
          exact ⟨(w, u), ⟨⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩
      have hpart : Off = (E1 ∪ E2) ∪ G0 := by
        ext ⟨u, w⟩
        simp only [Off, E1, E2, G0, Finset.mem_filter, Finset.mem_product, Finset.mem_union]
        constructor
        · rintro ⟨hmem, hne⟩
          by_cases h1 : G.Adj u w
          · exact Or.inl (Or.inl ⟨hmem, h1⟩)
          · by_cases h2 : G.Adj w u
            · exact Or.inl (Or.inr ⟨hmem, h2⟩)
            · exact Or.inr ⟨hmem, hne, h1, h2⟩
        · rintro ((⟨hmem, h1⟩ | ⟨hmem, h2⟩) | ⟨hmem, hne, _, _⟩)
          · exact ⟨hmem, fun h => no_loop hg u (h ▸ h1)⟩
          · exact ⟨hmem, fun h => no_loop hg u (h ▸ h2)⟩
          · exact ⟨hmem, hne⟩
      have hd12 : Disjoint E1 E2 := by
        rw [Finset.disjoint_left]; intro ⟨u, w⟩ h1 h2
        exact no_two_cycle hg (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hd123 : Disjoint (E1 ∪ E2) G0 := by
        rw [Finset.disjoint_left]; intro ⟨u, w⟩ h1 h2
        have h := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h1' | h2'
        · exact h.2.1 (Finset.mem_filter.mp h1').2
        · exact h.2.2 (Finset.mem_filter.mp h2').2
      rw [← hOff_card, hpart, Finset.card_union_of_disjoint hd123,
        Finset.card_union_of_disjoint hd12, hE2_card]
      dsimp only [eA, gA, E1, G0]
      omega
    have hf2 := hnbhd_cut2 v
    rw [(hnon_eq3 v).1] at hf2
    have hcast_sum : (∑ u ∈ A, ((outSet G u).card : ℤ)) = ((∑ u ∈ A, (outSet G u).card : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast_sum]
    have hApos : 1 ≤ A.card := by have := (hnon_eq3 v).2.1; dsimp only [A]; omega
    have hmul_cast : ((A.card * (A.card - 1) : ℕ) : ℤ) = (A.card : ℤ) * ((A.card : ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hApos, Nat.cast_one]
    have hf2_z : (3 : ℤ) + (nonBetween G A B : ℤ) + (nonBetween G A C : ℤ) <
        2 * (arcsBetween G A C : ℤ) := by exact_mod_cast hf2
    have harc_z : (arcsBetween G A C : ℤ) + (eA : ℤ) = ((∑ u ∈ A, (outSet G u).card : ℕ) : ℤ) := by
      exact_mod_cast harc_sum
    have hnon_z : (nonBetween G A B : ℤ) + (nonBetween G A C : ℤ) + (gA : ℤ) = 3 * (A.card : ℤ) := by
      exact_mod_cast hnon_sum
    have hAp_z : 2 * (eA : ℤ) + (gA : ℤ) = (A.card : ℤ) * ((A.card : ℤ) - 1) := by
      rw [← hmul_cast]; exact_mod_cast hA_pairs
    linarith
  have hM34_vertex : ∀ v : V,
      (4 * ((outSet G v).card : ℤ) * ((inSet G v).card : ℤ) - 20 : ℤ) +
      4 * (((inSet G v ×ˢ inSet G v).filter (fun p : V × V => G.Adj p.1 p.2)).card : ℤ) +
      4 * (((outSet G v ×ˢ outSet G v).filter (fun p : V × V => G.Adj p.1 p.2)).card : ℤ) ≤
        2 * (∑ u ∈ inSet G v, ((inSet G u).card : ℤ)) +
        2 * (∑ u ∈ outSet G v, ((outSet G u).card : ℤ)) := by
    intro v
    have h3 := hM3_formula v
    have h4 := hM4_formula v
    have h6 : (outSet G v).card + (inSet G v).card = 6 := hdeg6 v
    have hge := hnon_eq3 v
    have ha_cases : (outSet G v).card = 2 ∨ (outSet G v).card = 3 ∨ (outSet G v).card = 4 := by omega
    rcases ha_cases with ha2 | ha3 | ha4
    · have hb4 : (inSet G v).card = 4 := by omega
      simp only [ha2, hb4] at h3 h4 ⊢
      omega
    · have hb3 : (inSet G v).card = 3 := by omega
      simp only [ha3, hb3] at h3 h4 ⊢
      omega
    · have hb2 : (inSet G v).card = 2 := by omega
      simp only [ha4, hb2] at h3 h4 ⊢
      omega
  exact hM34_vertex

/-- Case `n = 10`, Part 1b: Goodman's identity + cut margin sum forces `5 ≤ t_0` non-edge triangles. -/
private lemma case_n10_goodman {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hg : NoSmallCycle G)
    (hcard10 : Fintype.card V = 10)
    (hnon_eq3 : ∀ v : V, (nonSet G v).card = 3 ∧ 2 ≤ (outSet G v).card ∧ 2 ≤ (inSet G v).card)
    (hnbhd_cut1 : ∀ v : V, (nonSet G v).card + nonBetween G (inSet G v) (outSet G v) +
      nonBetween G (inSet G v) (nonSet G v) < 2 * arcsBetween G (nonSet G v) (inSet G v))
    (hnbhd_cut2 : ∀ v : V, (nonSet G v).card + nonBetween G (outSet G v) (inSet G v) +
      nonBetween G (outSet G v) (nonSet G v) < 2 * arcsBetween G (outSet G v) (nonSet G v)) :
    5 ≤ ((univ : Finset V).powersetCard 3 |>.filter
      (fun s => ∀ x ∈ s, ∀ y ∈ s, x ≠ y → x ≠ y ∧ ¬ G.Adj x y ∧ ¬ G.Adj y x)).card := by
  have hdeg6 : ∀ v : V, (outSet G v).card + (inSet G v).card = 6 := by
    intro v; have := deg_partition G hg v; have := (hnon_eq3 v).1; omega
  have hM34_vertex := case_n10_margins G hg hcard10 hnon_eq3 hnbhd_cut1 hnbhd_cut2
  let N : V → V → Prop := fun u v => u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u
  let H : V → V → Prop := fun u v => G.Adj u v ∨ G.Adj v u
  let P3 : Finset (Finset V) := (univ : Finset V).powersetCard 3
  let ec (s : Finset V) : ℕ := ((s ×ˢ s).filter (fun p : V × V => G.Adj p.1 p.2)).card
  let T0 : Finset (Finset V) := P3.filter (fun s => ∀ x ∈ s, ∀ y ∈ s, x ≠ y → N x y)
  let T3 : Finset (Finset V) := P3.filter (fun s => ec s = 3)
  have hpair_ec : ∀ x y : V,
      (({(x, y), (y, x)} : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)).card =
        if H x y then 1 else 0 := by
    intro x y
    by_cases h1 : G.Adj x y
    · have h2 : ¬ G.Adj y x := no_two_cycle hg h1
      have hset : ({(x, y), (y, x)} : Finset (V × V)).filter (fun p => G.Adj p.1 p.2) = {(x, y)} := by
        ext ⟨u, w⟩; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h⟩
          · exact ⟨rfl, rfl⟩
          · exact (h2 h).elim
        · rintro ⟨rfl, rfl⟩; exact ⟨Or.inl ⟨rfl, rfl⟩, h1⟩
      rw [hset, Finset.card_singleton, if_pos (Or.inl h1)]
    · by_cases h2 : G.Adj y x
      · have hset : ({(x, y), (y, x)} : Finset (V × V)).filter (fun p => G.Adj p.1 p.2) = {(y, x)} := by
          ext ⟨u, w⟩; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h⟩
            · exact (h1 h).elim
            · exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨Or.inr ⟨rfl, rfl⟩, h2⟩
        rw [hset, Finset.card_singleton, if_pos (Or.inr h2)]
      · have hset : ({(x, y), (y, x)} : Finset (V × V)).filter (fun p => G.Adj p.1 p.2) = ∅ := by
          ext ⟨u, w⟩; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq, Finset.notMem_empty, iff_false, not_and]
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption
        rw [hset, Finset.card_empty, if_neg (by simp [H, h1, h2])]
  have hec_triple : ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c →
      ec {a, b, c} = (if H a b then 1 else 0) + (if H a c then 1 else 0) + (if H b c then 1 else 0) := by
    intro a b c hab hac hbc
    unfold ec
    let Eab := (({(a, b), (b, a)} : Finset (V × V))).filter (fun p => G.Adj p.1 p.2)
    let Eac := (({(a, c), (c, a)} : Finset (V × V))).filter (fun p => G.Adj p.1 p.2)
    let Ebc := (({(b, c), (c, b)} : Finset (V × V))).filter (fun p => G.Adj p.1 p.2)
    have heq : (({a, b, c} : Finset V) ×ˢ {a, b, c}).filter (fun p => G.Adj p.1 p.2) =
        (Eab ∪ Eac) ∪ Ebc := by
      ext ⟨u, w⟩
      simp only [Eab, Eac, Ebc, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1', h2'⟩, huw⟩
        rcases h1' with rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl
        · exact (no_loop hg _ huw).elim
        · exact Or.inl (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, huw⟩)
        · exact Or.inl (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huw⟩)
        · exact Or.inl (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, huw⟩)
        · exact (no_loop hg _ huw).elim
        · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huw⟩
        · exact Or.inl (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huw⟩)
        · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huw⟩
        · exact (no_loop hg _ huw).elim
      · rintro ((⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, huw⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, huw⟩) |
          ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, huw⟩) <;> exact ⟨⟨by simp, by simp⟩, huw⟩
    have hd12 : Disjoint Eab Eac := by
      rw [Finset.disjoint_left]; intro ⟨u, w⟩ h1' h2'
      have m1 := (Finset.mem_filter.mp h1').1; have m2 := (Finset.mem_filter.mp h2').1
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at m1 m2
      rcases m1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases m2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp_all
    have hd123 : Disjoint (Eab ∪ Eac) Ebc := by
      rw [Finset.disjoint_left]; intro ⟨u, w⟩ h1' h2'
      have m2 := (Finset.mem_filter.mp h2').1
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at m2
      rcases Finset.mem_union.mp h1' with hA' | hB'
      · have m1 := (Finset.mem_filter.mp hA').1
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at m1
        rcases m1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases m2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp_all
      · have m1 := (Finset.mem_filter.mp hB').1
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at m1
        rcases m1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases m2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp_all
    rw [heq, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
      hpair_ec a b, hpair_ec a c, hpair_ec b c]
  have hec_le3 : ∀ s ∈ P3, ec s ≤ 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hs).2
    rw [hec_triple a b c hab hac hbc]; split_ifs <;> omega
  have hT0_eq : T0 = P3.filter (fun s => ec s = 0) := by
    ext s
    simp only [T0, Finset.mem_filter]
    refine and_congr_right fun hs => ?_
    unfold ec
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro hN ⟨x, y⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hxy⟩
      rcases Finset.mem_product.mp hprod with ⟨hx, hy⟩
      have hne : x ≠ y := fun h => no_loop hg x (h ▸ hxy)
      exact (hN x hx y hy hne).2.1 hxy
    · intro hemp x hx y hy hne
      exact ⟨hne, fun h => hemp (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, h⟩),
        fun h => hemp (y, x) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, h⟩)⟩
  have hP3_card : P3.card = 120 := by
    rw [Finset.card_powersetCard, Finset.card_univ, hcard10]; decide
  have hsum_ec : ∑ s ∈ P3, ec s = 240 := by
    let E : Finset (V × V) := (univ ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2)
    have hE_card : E.card = 30 := by
      have hsum_out : E.card = ∑ v : V, (outSet G v).card := by
        unfold E outSet
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
        · intro ⟨u, w⟩ h
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            Finset.mem_sigma] at h ⊢
          exact h
        · intro ⟨u1, w1⟩ _ ⟨u2, w2⟩ _ h
          simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact Prod.ext h.1 h.2
        · intro ⟨u, w⟩ h
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩, rfl⟩
      have hsum_in : E.card = ∑ v : V, (inSet G v).card := by
        unfold E inSet
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
        · intro ⟨u, w⟩ h
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            Finset.mem_sigma] at h ⊢
          exact h
        · intro ⟨u1, w1⟩ _ ⟨u2, w2⟩ _ h
          simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact Prod.ext h.2 h.1
        · intro ⟨w, u⟩ h
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩, rfl⟩
      have h60 : 2 * E.card = 60 := by
        calc
          2 * E.card = ∑ v : V, (outSet G v).card + ∑ v : V, (inSet G v).card := by omega
          _ = ∑ v : V, ((outSet G v).card + (inSet G v).card) := (Finset.sum_add_distrib).symm
          _ = ∑ _ : V, 6 := Finset.sum_congr rfl fun v _ => hdeg6 v
          _ = 60 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, hcard10]
      omega
    have hswap : ∑ s ∈ P3, ec s = ∑ p ∈ E, (P3.filter (fun s => p.1 ∈ s ∧ p.2 ∈ s)).card := by
      have h1 : ∀ s ∈ P3, ec s = (E.filter (fun p => p.1 ∈ s ∧ p.2 ∈ s)).card := by
        intro s _
        unfold ec E
        congr 1; ext ⟨u, w⟩; simp [Finset.mem_filter, Finset.mem_product, and_comm]
      rw [Finset.sum_congr rfl h1]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    have hfib8 : ∀ p ∈ E, (P3.filter (fun s => p.1 ∈ s ∧ p.2 ∈ s)).card = 8 := by
      intro ⟨u, w⟩ hp
      have huw : G.Adj u w := (Finset.mem_filter.mp hp).2
      have hne : u ≠ w := fun h => no_loop hg u (h ▸ huw)
      have hbij : ((univ : Finset V) \ {u, w}).card = (P3.filter (fun s => u ∈ s ∧ w ∈ s)).card := by
        refine Finset.card_bij (fun z _ => ({u, w, z} : Finset V)) ?_ ?_ ?_
        · intro z hz
          rcases Finset.mem_sdiff.mp hz with ⟨_, hnz⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnz
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, by simp⟩
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · exact fun h => hnz.2 (Finset.mem_singleton.mp h).symm
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hne, fun h => hnz.1 h.symm⟩
        · intro z1 hz1 z2 hz2 heq
          rcases Finset.mem_sdiff.mp hz1 with ⟨_, hnz1⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnz1
          have hm : z1 ∈ ({u, w, z2} : Finset V) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact (hnz1.1 rfl).elim
          · exact (hnz1.2 rfl).elim
          · rfl
        · intro s hs
          rcases Finset.mem_filter.mp hs with ⟨hsP, hu, hw⟩
          have hs3 : s.card = 3 := (Finset.mem_powersetCard.mp hsP).2
          have hsub : ({u, w} : Finset V) ⊆ s := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hc1 : (s \ {u, w}).card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub, hs3, Finset.card_pair hne]
          obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hc1
          have hz_mem : z ∈ s \ {u, w} := by rw [hz_eq]; simp
          refine ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hz_mem).2⟩, ?_⟩
          ext x
          by_cases hx : x ∈ ({u, w} : Finset V)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl <;> simp [hu, hw]
          · have h1' : x ∈ s \ {u, w} ↔ x = z := by rw [hz_eq]; simp
            rw [Finset.mem_sdiff] at h1'
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx ⊢
            constructor
            · rintro (rfl | rfl | rfl)
              · exact (hx.1 rfl).elim
              · exact (hx.2 rfl).elim
              · exact (h1'.mpr rfl).1
            · intro hxs
              exact Or.inr (Or.inr (h1'.mp ⟨hxs, by simp [hx.1, hx.2]⟩))
      rw [← hbij, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard10,
        Finset.card_pair hne]
    rw [hswap, Finset.sum_congr rfl hfib8, Finset.sum_const, smul_eq_mul, hE_card]
  have hsum_ec2 : ∑ s ∈ P3, (ec s).choose 2 = 150 := by
    let adjSet (v : V) : Finset V := outSet G v ∪ inSet G v
    have hadj_card : ∀ v : V, (adjSet v).card = 6 := by
      intro v
      have hdisj : Disjoint (outSet G v) (inSet G v) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        exact no_two_cycle hg (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [Finset.card_union_of_disjoint hdisj]; exact hdeg6 v
    have hH_sym : ∀ u w, H u w ↔ H w u := fun u w => or_comm
    have hH_irr : ∀ u, ¬ H u u := fun u h => h.elim (no_loop hg u) (no_loop hg u)
    have hwedge_eq : ∀ s ∈ P3, (ec s).choose 2 =
        (s.filter (fun v => (s.filter (fun u => H v u)).card = 2)).card := by
      intro s hs
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hs).2
      have hdeg_in : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z →
          ((({x, y, z} : Finset V).filter (fun u => H x u)).card = 2 ↔ H x y ∧ H x z) := by
        intro x y z hxy hxz hyz
        constructor
        · intro h2
          have hsub : ({x, y, z} : Finset V).filter (fun u => H x u) ⊆ {y, z} := by
            intro u hu
            rcases Finset.mem_filter.mp hu with ⟨hm, hH⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with rfl | rfl | rfl
            · exact (hH_irr _ hH).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h2, Finset.card_pair hyz])
          exact ⟨(Finset.mem_filter.mp (show y ∈ ({x, y, z} : Finset V).filter (fun u => H x u) by rw [heq]; simp)).2,
            (Finset.mem_filter.mp (show z ∈ ({x, y, z} : Finset V).filter (fun u => H x u) by rw [heq]; simp)).2⟩
        · rintro ⟨h1, h2⟩
          have heq : ({x, y, z} : Finset V).filter (fun u => H x u) = {y, z} := by
            ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, h⟩
              · exact (hH_irr _ h).elim
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), h1⟩
              · exact ⟨Or.inr (Or.inr rfl), h2⟩
          rw [heq, Finset.card_pair hyz]
      have ha_w : (({a, b, c} : Finset V).filter (fun u => H a u)).card = 2 ↔ H a b ∧ H a c :=
        hdeg_in a b c hab hac hbc
      have hb_w : (({a, b, c} : Finset V).filter (fun u => H b u)).card = 2 ↔ H a b ∧ H b c := by
        have heq : ({a, b, c} : Finset V) = {b, a, c} := Finset.insert_comm a b {c}
        rw [heq, hdeg_in b a c hab.symm hbc hac, hH_sym b a]
      have hc_w : (({a, b, c} : Finset V).filter (fun u => H c u)).card = 2 ↔ H a c ∧ H b c := by
        have heq : ({a, b, c} : Finset V) = {c, a, b} := by
          ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
        rw [heq, hdeg_in c a b hac.symm hbc.symm hab, hH_sym c a, hH_sym c b]
      rw [hec_triple a b c hab hac hbc, Finset.card_filter, Finset.sum_insert (by simp [hab, hac]),
        Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
      simp_rw [ha_w, hb_w, hc_w]
      by_cases h1 : H a b <;> by_cases h2 : H a c <;> by_cases h3 : H b c <;>
        simp only [h1, h2, h3, and_self, and_true, and_false, ↓reduceIte] <;> decide
    rw [Finset.sum_congr rfl hwedge_eq]
    have hswap : ∑ s ∈ P3, (s.filter (fun v => (s.filter (fun u => H v u)).card = 2)).card =
        ∑ v : V, (P3.filter (fun s => v ∈ s ∧ (s.filter (fun u => H v u)).card = 2)).card := by
      have h1 : ∀ s ∈ P3, (s.filter (fun v => (s.filter (fun u => H v u)).card = 2)).card =
          (univ.filter (fun v => v ∈ s ∧ (s.filter (fun u => H v u)).card = 2)).card := by
        intro s _; congr 1; ext v; simp
      rw [Finset.sum_congr rfl h1]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    have hv15 : ∀ v : V, (P3.filter (fun s => v ∈ s ∧ (s.filter (fun u => H v u)).card = 2)).card = 15 := by
      intro v
      have hbij : (P3.filter (fun s => v ∈ s ∧ (s.filter (fun u => H v u)).card = 2)).card =
          ((adjSet v).powersetCard 2).card := by
        refine Finset.card_bij (fun s _ => s.erase v) ?_ ?_ ?_
        · intro s hs
          rcases Finset.mem_filter.mp hs with ⟨hsP, hvs, hd2⟩
          have hs3 : s.card = 3 := (Finset.mem_powersetCard.mp hsP).2
          have he2 : (s.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvs, hs3]
          have hsub : s.filter (fun u => H v u) ⊆ s.erase v := by
            intro u hu
            rcases Finset.mem_filter.mp hu with ⟨hus, hH⟩
            exact Finset.mem_erase.mpr ⟨fun h => hH_irr v (h ▸ hH), hus⟩
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hd2, he2])
          refine Finset.mem_powersetCard.mpr ⟨?_, he2⟩
          intro u hu
          have hH : H v u := (Finset.mem_filter.mp (heq.symm ▸ hu)).2
          rcases hH with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
        · intro s1 hs1 s2 hs2 heq
          have hv1 : v ∈ s1 := (Finset.mem_filter.mp hs1).2.1
          have hv2 : v ∈ s2 := (Finset.mem_filter.mp hs2).2.1
          rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
        · intro t ht
          rcases Finset.mem_powersetCard.mp ht with ⟨htsub, ht2⟩
          have hnv : v ∉ t := by
            intro hvt
            rcases Finset.mem_union.mp (htsub hvt) with h1 | h2
            · exact no_loop hg v (Finset.mem_filter.mp h1).2
            · exact no_loop hg v (Finset.mem_filter.mp h2).2
          refine ⟨insert v t, ?_, Finset.erase_insert hnv⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hnv, ht2]⟩,
            Finset.mem_insert_self v t, ?_⟩
          have hfilt : (insert v t).filter (fun u => H v u) = t := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hut, hH⟩
              · exact (hH_irr _ hH).elim
              · exact hut
            · intro hut
              refine ⟨Or.inr hut, ?_⟩
              rcases Finset.mem_union.mp (htsub hut) with h1 | h2
              · exact Or.inl (Finset.mem_filter.mp h1).2
              · exact Or.inr (Finset.mem_filter.mp h2).2
          rw [hfilt, ht2]
      rw [hbij, Finset.card_powersetCard, hadj_card v]; decide
    rw [hswap, Finset.sum_congr rfl (fun v _ => hv15 v), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, hcard10]
  have hgoodman : T0.card + T3.card = 30 := by
    have hpoint : ∀ s ∈ P3,
        (if ec s = 0 then 1 else 0) + (if ec s = 3 then 1 else 0) + ec s =
        1 + (ec s).choose 2 := by
      intro s hs
      have hle := hec_le3 s hs
      interval_cases (ec s) <;> decide
    have hsum_eq := Finset.sum_congr rfl hpoint
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum_eq
    rw [Finset.sum_const, smul_eq_mul, mul_one, hP3_card, hsum_ec, hsum_ec2, ← hT0_eq] at hsum_eq
    change T0.card + T3.card + 240 = 120 + 150 at hsum_eq
    omega
  have hsum_eB : ∑ v : V, ((inSet G v ×ˢ inSet G v).filter (fun p : V × V => G.Adj p.1 p.2)).card =
      T3.card := by
    let TriIn : Finset (V × V × V) :=
      (univ ×ˢ (univ ×ˢ univ)).filter (fun t => G.Adj t.2.1 t.1 ∧ G.Adj t.2.2 t.1 ∧ G.Adj t.2.1 t.2.2)
    have h1 : ∑ v : V, ((inSet G v ×ˢ inSet G v).filter (fun p : V × V => G.Adj p.1 p.2)).card =
        TriIn.card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
      · intro ⟨v, x, y⟩ h
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_product, inSet, TriIn] at h ⊢
        exact ⟨h.1.1, h.1.2, h.2⟩
      · intro ⟨v1, p1⟩ _ ⟨v2, p2⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Sigma.ext h.1 (heq_of_eq h.2)
      · intro ⟨v, x, y⟩ h
        simp only [TriIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h
        exact ⟨⟨v, (x, y)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1⟩⟩, h.2.2⟩⟩, rfl⟩
    rw [h1]
    refine Finset.card_bij (fun t _ => ({t.1, t.2.1, t.2.2} : Finset V)) ?_ ?_ ?_
    · intro ⟨v, x, y⟩ ht
      simp only [TriIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht
      have hxv : x ≠ v := fun h => no_loop hg v (h ▸ ht.1)
      have hyv : y ≠ v := fun h => no_loop hg v (h ▸ ht.2.1)
      have hxy : x ≠ y := fun h => no_loop hg x (h ▸ ht.2.2)
      have hc3 : ({v, x, y} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hxy]
        · simp [hxv.symm, hyv.symm]
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc3⟩, ?_⟩
      rw [hec_triple v x y hxv.symm hyv.symm hxy, if_pos (Or.inr ht.1), if_pos (Or.inr ht.2.1),
        if_pos (Or.inl ht.2.2)]
    · intro ⟨v1, x1, y1⟩ ht1 ⟨v2, x2, y2⟩ ht2 heq
      dsimp only at heq
      simp only [TriIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht1 ht2
      have hv2_mem : v2 ∈ ({v1, x1, y1} : Finset V) := by rw [heq]; simp
      have hx2_mem : x2 ∈ ({v1, x1, y1} : Finset V) := by rw [heq]; simp
      have hy2_mem : y2 ∈ ({v1, x1, y1} : Finset V) := by rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv2_mem hx2_mem hy2_mem
      have hv_eq : v1 = v2 := by
        rcases hv2_mem with h | h | h
        · exact h.symm
        · exfalso; subst h
          have hv1_mem : v1 ∈ ({v2, x2, y2} : Finset V) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv1_mem
          rcases hv1_mem with h1' | h1' | h1'
          · exact no_loop hg v2 (h1' ▸ ht1.1)
          · exact no_two_cycle hg ht1.1 (h1' ▸ ht2.1)
          · exact no_two_cycle hg ht1.1 (h1' ▸ ht2.2.1)
        · exfalso; subst h
          have hv1_mem : v1 ∈ ({v2, x2, y2} : Finset V) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv1_mem
          rcases hv1_mem with h1' | h1' | h1'
          · exact no_loop hg v2 (h1' ▸ ht1.2.1)
          · exact no_two_cycle hg ht1.2.1 (h1' ▸ ht2.1)
          · exact no_two_cycle hg ht1.2.1 (h1' ▸ ht2.2.1)
      subst hv_eq
      have hx2_ne : x2 ≠ v1 := fun h => no_loop hg v1 (h ▸ ht2.1)
      have hy2_ne : y2 ≠ v1 := fun h => no_loop hg v1 (h ▸ ht2.2.1)
      rcases hx2_mem with h | rfl | rfl
      · exact (hx2_ne h).elim
      · rcases hy2_mem with h | h | rfl
        · exact (hy2_ne h).elim
        · exact (no_loop hg _ (h ▸ ht2.2.2)).elim
        · rfl
      · rcases hy2_mem with h | rfl | h
        · exact (hy2_ne h).elim
        · exact (no_two_cycle hg ht1.2.2 ht2.2.2).elim
        · exact (no_loop hg _ (h ▸ ht2.2.2)).elim
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsP, hec3⟩
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hsP).2
      rw [hec_triple a b c hab hac hbc] at hec3
      have h12 : H a b := by by_contra h; rw [if_neg h] at hec3; split_ifs at hec3 <;> omega
      have h13 : H a c := by by_contra h; rw [if_neg h] at hec3; split_ifs at hec3 <;> omega
      have h23 : H b c := by by_contra h; rw [if_pos h12, if_pos h13, if_neg h] at hec3; omega
      rcases h12 with hab' | hba' <;> rcases h13 with hac' | hca' <;> rcases h23 with hbc' | hcb'
      · exact ⟨(c, a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hac', hbc', hab'⟩, by ext z; simp; tauto⟩
      · exact ⟨(b, a, c), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hab', hcb', hac'⟩, by ext z; simp; tauto⟩
      · exact (no_three_cycle hg hab' hbc' hca').elim
      · exact ⟨(b, c, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hcb', hab', hca'⟩, by ext z; simp; tauto⟩
      · exact ⟨(c, b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hbc', hac', hba'⟩, by ext z; simp; tauto⟩
      · exact (no_three_cycle hg hba' hac' hcb').elim
      · exact ⟨(a, b, c), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hba', hca', hbc'⟩, rfl⟩
      · exact ⟨(a, c, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hca', hba', hcb'⟩, by ext z; simp; tauto⟩
  have hsum_eA : ∑ v : V, ((outSet G v ×ˢ outSet G v).filter (fun p : V × V => G.Adj p.1 p.2)).card =
      T3.card := by
    let TriOut : Finset (V × V × V) :=
      (univ ×ˢ (univ ×ˢ univ)).filter (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2)
    let TriIn : Finset (V × V × V) :=
      (univ ×ˢ (univ ×ˢ univ)).filter (fun t => G.Adj t.2.1 t.1 ∧ G.Adj t.2.2 t.1 ∧ G.Adj t.2.1 t.2.2)
    have h1 : ∑ v : V, ((outSet G v ×ˢ outSet G v).filter (fun p : V × V => G.Adj p.1 p.2)).card =
        TriOut.card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
      · intro ⟨v, x, y⟩ h
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_product, outSet, TriOut] at h ⊢
        exact ⟨h.1.1, h.1.2, h.2⟩
      · intro ⟨v1, p1⟩ _ ⟨v2, p2⟩ _ h
        simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (heq_of_eq h.2)
      · intro ⟨v, x, y⟩ h
        simp only [TriOut, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h
        exact ⟨⟨v, (x, y)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1⟩⟩, h.2.2⟩⟩, rfl⟩
    have h2 : TriOut.card = TriIn.card := by
      refine Finset.card_bij (fun t _ => (t.2.2, t.1, t.2.1)) ?_ ?_ ?_
      · intro ⟨a, b, c⟩ h
        simp only [TriOut, TriIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h ⊢
        exact ⟨h.2.1, h.2.2, h.1⟩
      · intro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ h
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
      · intro ⟨c, a, b⟩ h
        simp only [TriOut, TriIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h ⊢
        exact ⟨(a, b, c), ⟨h.2.2, h.1, h.2.1⟩, rfl⟩
    have h3 : ∑ v : V, ((inSet G v ×ˢ inSet G v).filter (fun p : V × V => G.Adj p.1 p.2)).card =
        TriIn.card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
      · intro ⟨v, x, y⟩ h
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_product, inSet, TriIn] at h ⊢
        exact ⟨h.1.1, h.1.2, h.2⟩
      · intro ⟨v1, p1⟩ _ ⟨v2, p2⟩ _ h
        simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (heq_of_eq h.2)
      · intro ⟨v, x, y⟩ h
        simp only [TriIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h
        exact ⟨⟨v, (x, y)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1⟩⟩, h.2.2⟩⟩, rfl⟩
    rw [h1, h2, ← h3, hsum_eB]
  have hsum_in_in : (∑ v : V, ∑ u ∈ inSet G v, ((inSet G u).card : ℤ)) =
      ∑ u : V, ((outSet G u).card : ℤ) * ((inSet G u).card : ℤ) := by
    have h1 : ∀ v : V, ∑ u ∈ inSet G v, ((inSet G u).card : ℤ) =
        ∑ u : V, if G.Adj u v then ((inSet G u).card : ℤ) else 0 := fun v => by
      unfold inSet; rw [Finset.sum_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  have hsum_out_out : (∑ v : V, ∑ u ∈ outSet G v, ((outSet G u).card : ℤ)) =
      ∑ u : V, ((outSet G u).card : ℤ) * ((inSet G u).card : ℤ) := by
    have h1 : ∀ v : V, ∑ u ∈ outSet G v, ((outSet G u).card : ℤ) =
        ∑ u : V, if G.Adj v u then ((outSet G u).card : ℤ) else 0 := fun v => by
      unfold outSet; rw [Finset.sum_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have htot := Finset.sum_le_sum (s := (univ : Finset V)) (fun v _ => hM34_vertex v)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, hcard10, nsmul_eq_mul, mul_assoc] at htot
  have heB_z : (∑ v : V, (((inSet G v ×ˢ inSet G v).filter (fun p : V × V => G.Adj p.1 p.2)).card : ℤ)) =
      (T3.card : ℤ) := by exact_mod_cast hsum_eB
  have heA_z : (∑ v : V, (((outSet G v ×ˢ outSet G v).filter (fun p : V × V => G.Adj p.1 p.2)).card : ℤ)) =
      (T3.card : ℤ) := by exact_mod_cast hsum_eA
  rw [heB_z, heA_z, hsum_in_in, hsum_out_out] at htot
  norm_num at htot
  have hg_z : (T0.card : ℤ) + (T3.card : ℤ) = 30 := by exact_mod_cast hgoodman
  have h5z : (5 : ℤ) ≤ (T0.card : ℤ) := by linarith
  exact_mod_cast h5z

/-- Case `n = 10`, Part 2: `5 ≤ t_0` forces `K_4 ⊔ Prism`, which has no valid orientation. -/
private lemma case_n10_K4_prism {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hg : NoSmallCycle G)
    (hcard10 : Fintype.card V = 10)
    (hnon_eq3 : ∀ v : V, (nonSet G v).card = 3 ∧ 2 ≤ (outSet G v).card ∧ 2 ≤ (inSet G v).card)
    (hT0_ge5 : 5 ≤ ((univ : Finset V).powersetCard 3 |>.filter
      (fun s => ∀ x ∈ s, ∀ y ∈ s, x ≠ y → x ≠ y ∧ ¬ G.Adj x y ∧ ¬ G.Adj y x)).card) :
    False := by
  have hdeg6 : ∀ v : V, (outSet G v).card + (inSet G v).card = 6 := by
    intro v; have := deg_partition G hg v; have := (hnon_eq3 v).1; omega
  let N : V → V → Prop := fun u v => u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u
  have hN_irr : ∀ v, ¬ N v v := fun v h => h.1 rfl
  have hN_sym : ∀ u v, N u v → N v u := fun u v h => ⟨h.1.symm, h.2.2, h.2.1⟩
  have hN_reg : ∀ v, (univ.filter (N v)).card = 3 := by
    intro v
    have heq : univ.filter (N v) = nonSet G v := by
      ext u; simp [N, nonSet, ne_comm]
    rw [heq]; exact (hnon_eq3 v).1
  let T0 : Finset (Finset V) := (univ : Finset V).powersetCard 3 |>.filter
    (fun s => ∀ x ∈ s, ∀ y ∈ s, x ≠ y → N x y)
  obtain ⟨K, hK4, hKcl⟩ := exists_K4_of_five_triangles N hN_irr hN_sym hcard10 hN_reg hT0_ge5
  let R : Finset V := univ \ K
  have hR6 : R.card = 6 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard10, hK4]
  have hK_no_R : ∀ u ∈ K, ∀ x ∈ R, ¬ N u x := by
    intro u hu x hx hNux
    have hsub : K.erase u ⊆ univ.filter (N u) := by
      intro y hy
      rcases Finset.mem_erase.mp hy with ⟨hyu, hyK⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKcl u hu y hyK hyu.symm⟩
    have heq : K.erase u = univ.filter (N u) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hN_reg u, Finset.card_erase_of_mem hu, hK4])
    have hxK : x ∈ K := Finset.mem_of_mem_erase
      (heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNux⟩)
    exact (Finset.mem_sdiff.mp hx).2 hxK
  have hT1_ex : ∃ T1 : Finset V, T1 ⊆ R ∧ T1.card = 3 ∧ ∀ x ∈ T1, ∀ y ∈ T1, x ≠ y → N x y := by
    by_contra hnoR
    push Not at hnoR
    have hsub : T0 ⊆ K.powersetCard 3 := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsP, hsN⟩
      have hs3 : s.card = 3 := (Finset.mem_powersetCard.mp hsP).2
      refine Finset.mem_powersetCard.mpr ⟨?_, hs3⟩
      by_contra hnotK
      rw [Finset.not_subset] at hnotK
      obtain ⟨x, hxS, hxNK⟩ := hnotK
      have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxNK⟩
      have hsR : s ⊆ R := by
        intro y hyS
        by_contra hyNR
        have hyK : y ∈ K := by
          by_contra hyNK; exact hyNR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyNK⟩)
        have hxy : y ≠ x := fun h => hxNK (h ▸ hyK)
        exact hK_no_R y hyK x hxR (hsN y hyS x hxS hxy)
      obtain ⟨a, ha, b, hb, hab, hnab⟩ := hnoR s hsR hs3
      exact hnab (hsN a ha b hb hab)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_powersetCard, hK4] at hle
    have h43 : Nat.choose 4 3 = 4 := by decide
    have h5 : 5 ≤ T0.card := hT0_ge5
    omega
  obtain ⟨T1, hT1R, hT1c, hT1cl⟩ := hT1_ex
  let T2 : Finset V := R \ T1
  have hT2c : T2.card = 3 := by rw [Finset.card_sdiff_of_subset hT1R, hR6, hT1c]
  have hT1_to_T2 : ∀ x ∈ T1, (T2.filter (N x)).card = 1 := by
    intro x hx
    have hsub : T1.erase x ⊆ univ.filter (N x) := by
      intro y hy; rcases Finset.mem_erase.mp hy with ⟨hyx, hy1⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT1cl x hx y hy1 hyx.symm⟩
    have hpart : (univ.filter (N x)) \ (T1.erase x) = T2.filter (N x) := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, T2, R]
      constructor
      · rintro ⟨hxy, hnot⟩
        have hyNK : y ∉ K := fun hyK => hK_no_R y hyK x (hT1R hx) (hN_sym x y hxy)
        have hyNT1 : y ∉ T1 := fun hy1 => hnot ⟨fun h => hN_irr x (h ▸ hxy), hy1⟩
        exact ⟨⟨hyNK, hyNT1⟩, hxy⟩
      · rintro ⟨⟨_, hyNT1⟩, hxy⟩
        exact ⟨hxy, fun h => hyNT1 h.2⟩
    rw [← hpart, Finset.card_sdiff_of_subset hsub, hN_reg x, Finset.card_erase_of_mem hx, hT1c]
  have hT2_cl : ∀ y ∈ T2, ∀ z ∈ T2, y ≠ z → N y z := by
    have hsum_T1T2 : ((T1 ×ˢ T2).filter (fun p : V × V => N p.1 p.2)).card = 3 := by
      have h1 : ((T1 ×ˢ T2).filter (fun p : V × V => N p.1 p.2)).card =
          ∑ x ∈ T1, (T2.filter (N x)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
        · intro ⟨x, y⟩ h; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at h ⊢
          exact ⟨h.1.1, h.1.2, h.2⟩
        · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h; simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact Prod.ext h.1 h.2
        · intro ⟨x, y⟩ h; simp only [Finset.mem_sigma, Finset.mem_filter] at h
          exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2⟩, rfl⟩
      rw [h1, Finset.sum_congr rfl hT1_to_T2, Finset.sum_const, smul_eq_mul, hT1c]
    have hsum_T2 : ((T2 ×ˢ T2).filter (fun p : V × V => N p.1 p.2)).card = 6 := by
      have htot : ((T2 ×ˢ univ).filter (fun p : V × V => N p.1 p.2)).card = 9 := by
        have h1 : ((T2 ×ˢ univ).filter (fun p : V × V => N p.1 p.2)).card =
            ∑ y ∈ T2, (univ.filter (N y)).card := by
          rw [← Finset.card_sigma]
          refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
          · intro ⟨y, z⟩ h; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sigma,
              Finset.mem_univ, and_true, true_and] at h ⊢; exact ⟨h.1, h.2⟩
          · intro ⟨y1, z1⟩ _ ⟨y2, z2⟩ _ h; simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact Prod.ext h.1 h.2
          · intro ⟨y, z⟩ h; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h
            exact ⟨(y, z), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, Finset.mem_univ _⟩, h.2⟩, rfl⟩
        rw [h1, Finset.sum_congr rfl (fun y _ => hN_reg y), Finset.sum_const, smul_eq_mul, hT2c]
      have hpart : (T2 ×ˢ univ).filter (fun p : V × V => N p.1 p.2) =
          ((T2 ×ˢ T1).filter (fun p => N p.1 p.2)) ∪ ((T2 ×ˢ T2).filter (fun p => N p.1 p.2)) := by
        ext ⟨y, z⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨hy2, hyz⟩
          have hzNK : z ∉ K := fun hzK => hK_no_R z hzK y (Finset.mem_sdiff.mp hy2).1 (hN_sym y z hyz)
          by_cases hz1 : z ∈ T1
          · exact Or.inl ⟨⟨hy2, hz1⟩, hyz⟩
          · exact Or.inr ⟨⟨hy2, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzNK⟩, hz1⟩⟩, hyz⟩
        · rintro (⟨⟨hy2, _⟩, hyz⟩ | ⟨⟨hy2, _⟩, hyz⟩) <;> exact ⟨hy2, hyz⟩
      have hdisj : Disjoint ((T2 ×ˢ T1).filter (fun p => N p.1 p.2))
          ((T2 ×ˢ T2).filter (fun p => N p.1 p.2)) := by
        rw [Finset.disjoint_left]; intro ⟨y, z⟩ h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2).2
          (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
      have hsym_card : ((T2 ×ˢ T1).filter (fun p : V × V => N p.1 p.2)).card =
          ((T1 ×ˢ T2).filter (fun p : V × V => N p.1 p.2)).card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro ⟨y, x⟩ h; simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
          exact ⟨⟨h.1.2, h.1.1⟩, hN_sym y x h.2⟩
        · intro ⟨y1, x1⟩ _ ⟨y2, x2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
        · intro ⟨x, y⟩ h; simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
          exact ⟨(y, x), ⟨⟨h.1.2, h.1.1⟩, hN_sym x y h.2⟩, rfl⟩
      rw [hpart, Finset.card_union_of_disjoint hdisj, hsym_card, hsum_T1T2] at htot
      omega
    have hsub : (T2 ×ˢ T2).filter (fun p : V × V => N p.1 p.2) ⊆
        (T2 ×ˢ T2).filter (fun p : V × V => p.1 ≠ p.2) := by
      intro ⟨y, z⟩ h; rcases Finset.mem_filter.mp h with ⟨hm, hN⟩
      exact Finset.mem_filter.mpr ⟨hm, fun h => by change y = z at h; subst h; exact hN_irr y hN⟩
    have hoff6 : ((T2 ×ˢ T2).filter (fun p : V × V => p.1 ≠ p.2)).card = 6 := by
      obtain ⟨x, y, z, hxy, hxz, hyz, hT2_3⟩ := Finset.card_eq_three.mp hT2c
      rw [hT2_3]
      have heq : (({x, y, z} : Finset V) ×ˢ {x, y, z}).filter (fun p => p.1 ≠ p.2) =
          {(x, y), (y, x), (x, z), (z, x), (y, z), (z, y)} := by
        ext ⟨u, w⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨h1, h2⟩, hne⟩
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> simp_all
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨by simp, by simp⟩, hxy⟩
          · exact ⟨⟨by simp, by simp⟩, hxy.symm⟩
          · exact ⟨⟨by simp, by simp⟩, hxz⟩
          · exact ⟨⟨by simp, by simp⟩, hxz.symm⟩
          · exact ⟨⟨by simp, by simp⟩, hyz⟩
          · exact ⟨⟨by simp, by simp⟩, hyz.symm⟩
      rw [heq, card_six_pairs x y z hxy hxz hyz]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hsum_T2, hoff6])
    intro y hy z hz hyz
    have hmem : (y, z) ∈ (T2 ×ˢ T2).filter (fun p : V × V => N p.1 p.2) := by
      rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hz⟩, hyz⟩
    exact (Finset.mem_filter.mp hmem).2
  have hT2_to_T1 : ∀ y ∈ T2, (T1.filter (N y)).card = 1 := by
    intro y hy
    have hsub : T2.erase y ⊆ univ.filter (N y) := by
      intro z hz; rcases Finset.mem_erase.mp hz with ⟨hzy, hz2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT2_cl y hy z hz2 hzy.symm⟩
    have hpart : (univ.filter (N y)) \ (T2.erase y) = T1.filter (N y) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨hyx, hnot⟩
        have hxNK : x ∉ K := fun hxK => hK_no_R x hxK y (Finset.mem_sdiff.mp hy).1 (hN_sym y x hyx)
        have hxNT2 : x ∉ T2 := fun hx2 => hnot ⟨fun h => hN_irr y (h ▸ hyx), hx2⟩
        refine ⟨?_, hyx⟩
        by_contra hxNT1
        exact hxNT2 (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxNK⟩, hxNT1⟩)
      · rintro ⟨hx1, hyx⟩
        exact ⟨hyx, fun h => (Finset.mem_sdiff.mp h.2).2 hx1⟩
    rw [← hpart, Finset.card_sdiff_of_subset hsub, hN_reg y, Finset.card_erase_of_mem hy, hT2c]
  obtain ⟨a, b, c, hab, hac, hbc, hT1eq⟩ := Finset.card_eq_three.mp hT1c
  have ha1 : a ∈ T1 := by rw [hT1eq]; simp
  have hb1 : b ∈ T1 := by rw [hT1eq]; simp
  have hc1 : c ∈ T1 := by rw [hT1eq]; simp
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp (hT1_to_T2 a ha1)
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp (hT1_to_T2 b hb1)
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp (hT1_to_T2 c hc1)
  have hx_mem : x ∈ T2.filter (N a) := by rw [hx_eq]; simp
  have hy_mem : y ∈ T2.filter (N b) := by rw [hy_eq]; simp
  have hz_mem : z ∈ T2.filter (N c) := by rw [hz_eq]; simp
  have hx2 : x ∈ T2 := (Finset.mem_filter.mp hx_mem).1
  have hy2 : y ∈ T2 := (Finset.mem_filter.mp hy_mem).1
  have hz2 : z ∈ T2 := (Finset.mem_filter.mp hz_mem).1
  have hNax : N a x := (Finset.mem_filter.mp hx_mem).2
  have hNby : N b y := (Finset.mem_filter.mp hy_mem).2
  have hNcz : N c z := (Finset.mem_filter.mp hz_mem).2
  have hxy : x ≠ y := by
    intro h; subst h
    have ha_mem : a ∈ T1.filter (N x) := Finset.mem_filter.mpr ⟨ha1, hN_sym _ _ hNax⟩
    have hb_mem : b ∈ T1.filter (N x) := Finset.mem_filter.mpr ⟨hb1, hN_sym _ _ hNby⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hT2_to_T1 x hx2)
    rw [hw] at ha_mem hb_mem
    exact hab ((Finset.mem_singleton.mp ha_mem).trans (Finset.mem_singleton.mp hb_mem).symm)
  have hxz : x ≠ z := by
    intro h; subst h
    have ha_mem : a ∈ T1.filter (N x) := Finset.mem_filter.mpr ⟨ha1, hN_sym _ _ hNax⟩
    have hc_mem : c ∈ T1.filter (N x) := Finset.mem_filter.mpr ⟨hc1, hN_sym _ _ hNcz⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hT2_to_T1 x hx2)
    rw [hw] at ha_mem hc_mem
    exact hac ((Finset.mem_singleton.mp ha_mem).trans (Finset.mem_singleton.mp hc_mem).symm)
  have hyz : y ≠ z := by
    intro h; subst h
    have hb_mem : b ∈ T1.filter (N y) := Finset.mem_filter.mpr ⟨hb1, hN_sym _ _ hNby⟩
    have hc_mem : c ∈ T1.filter (N y) := Finset.mem_filter.mpr ⟨hc1, hN_sym _ _ hNcz⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hT2_to_T1 y hy2)
    rw [hw] at hb_mem hc_mem
    exact hbc ((Finset.mem_singleton.mp hb_mem).trans (Finset.mem_singleton.mp hc_mem).symm)
  have hT2eq : T2 = {x, y, z} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    · rw [hT2c, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hyz]
      · simp [hxy, hxz]
  let r : Fin 6 → V := ![a, y, c, x, b, z]
  have hr_mem : ∀ i : Fin 6, r i ∈ R := by
    intro i; fin_cases i
    · exact hT1R ha1
    · exact (Finset.mem_sdiff.mp hy2).1
    · exact hT1R hc1
    · exact (Finset.mem_sdiff.mp hx2).1
    · exact hT1R hb1
    · exact (Finset.mem_sdiff.mp hz2).1
  have hr_inj : Function.Injective r := by
    have hdisj12 : ∀ u ∈ T1, ∀ w ∈ T2, u ≠ w := fun u hu w hw h => (Finset.mem_sdiff.mp hw).2 (h ▸ hu)
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [r] at hij
    all_goals first
      | rfl
      | exact False.elim (hab hij) | exact False.elim (hab hij.symm)
      | exact False.elim (hac hij) | exact False.elim (hac hij.symm)
      | exact False.elim (hbc hij) | exact False.elim (hbc hij.symm)
      | exact False.elim (hxy hij) | exact False.elim (hxy hij.symm)
      | exact False.elim (hxz hij) | exact False.elim (hxz hij.symm)
      | exact False.elim (hyz hij) | exact False.elim (hyz hij.symm)
      | exact False.elim (hdisj12 _ ha1 _ hx2 hij) | exact False.elim (hdisj12 _ ha1 _ hx2 hij.symm)
      | exact False.elim (hdisj12 _ ha1 _ hy2 hij) | exact False.elim (hdisj12 _ ha1 _ hy2 hij.symm)
      | exact False.elim (hdisj12 _ ha1 _ hz2 hij) | exact False.elim (hdisj12 _ ha1 _ hz2 hij.symm)
      | exact False.elim (hdisj12 _ hb1 _ hx2 hij) | exact False.elim (hdisj12 _ hb1 _ hx2 hij.symm)
      | exact False.elim (hdisj12 _ hb1 _ hy2 hij) | exact False.elim (hdisj12 _ hb1 _ hy2 hij.symm)
      | exact False.elim (hdisj12 _ hb1 _ hz2 hij) | exact False.elim (hdisj12 _ hb1 _ hz2 hij.symm)
      | exact False.elim (hdisj12 _ hc1 _ hx2 hij) | exact False.elim (hdisj12 _ hc1 _ hx2 hij.symm)
      | exact False.elim (hdisj12 _ hc1 _ hy2 hij) | exact False.elim (hdisj12 _ hc1 _ hy2 hij.symm)
      | exact False.elim (hdisj12 _ hc1 _ hz2 hij) | exact False.elim (hdisj12 _ hc1 _ hz2 hij.symm)
  have hR_eq_img : R = Finset.univ.image r := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      by_cases hu1 : u ∈ T1
      · rw [hT1eq] at hu1; simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
        rcases hu1 with rfl | rfl | rfl
        · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
      · have hu2 : u ∈ T2 := Finset.mem_sdiff.mpr ⟨hu, hu1⟩
        rw [hT2eq] at hu2; simp only [Finset.mem_insert, Finset.mem_singleton] at hu2
        rcases hu2 with rfl | rfl | rfl
        · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨5, Finset.mem_univ _, rfl⟩
    · rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_fin, hR6]
  have hnotN_cycle : ∀ i : Fin 6, ¬ N (r i) (r ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩) := by
    have hnot_ay : ¬ N a y := fun h => hxy.symm (Finset.mem_singleton.mp (hx_eq ▸ Finset.mem_filter.mpr ⟨hy2, h⟩))
    have hnot_az : ¬ N a z := fun h => hxz.symm (Finset.mem_singleton.mp (hx_eq ▸ Finset.mem_filter.mpr ⟨hz2, h⟩))
    have hnot_bx : ¬ N b x := fun h => hxy (Finset.mem_singleton.mp (hy_eq ▸ Finset.mem_filter.mpr ⟨hx2, h⟩))
    have hnot_bz : ¬ N b z := fun h => hyz.symm (Finset.mem_singleton.mp (hy_eq ▸ Finset.mem_filter.mpr ⟨hz2, h⟩))
    have hnot_cx : ¬ N c x := fun h => hxz (Finset.mem_singleton.mp (hz_eq ▸ Finset.mem_filter.mpr ⟨hx2, h⟩))
    have hnot_cy : ¬ N c y := fun h => hyz (Finset.mem_singleton.mp (hz_eq ▸ Finset.mem_filter.mpr ⟨hy2, h⟩))
    intro i; fin_cases i
    · exact hnot_ay
    · exact fun h => hnot_cy (hN_sym _ _ h)
    · exact hnot_cx
    · exact fun h => hnot_bx (hN_sym _ _ h)
    · exact hnot_bz
    · exact fun h => hnot_az (hN_sym _ _ h)
  have hN_noncycle : ∀ i j : Fin 6, (i.val + 1) % 6 ≠ j.val → (j.val + 1) % 6 ≠ i.val → i ≠ j →
      N (r i) (r j) := by
    intro i j h1 h2 hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (h1 (by decide)).elim
      | exact (h2 (by decide)).elim
      | exact (hij (by decide)).elim
      | exact hT1cl _ ha1 _ hc1 hac
      | exact hT1cl _ hc1 _ ha1 hac.symm
      | exact hT1cl _ ha1 _ hb1 hab
      | exact hT1cl _ hb1 _ ha1 hab.symm
      | exact hT1cl _ hb1 _ hc1 hbc
      | exact hT1cl _ hc1 _ hb1 hbc.symm
      | exact hT2_cl _ hx2 _ hy2 hxy
      | exact hT2_cl _ hy2 _ hx2 hxy.symm
      | exact hT2_cl _ hx2 _ hz2 hxz
      | exact hT2_cl _ hz2 _ hx2 hxz.symm
      | exact hT2_cl _ hy2 _ hz2 hyz
      | exact hT2_cl _ hz2 _ hy2 hyz.symm
      | exact hNax | exact hN_sym _ _ hNax
      | exact hNby | exact hN_sym _ _ hNby
      | exact hNcz | exact hN_sym _ _ hNcz
  let bits : ℕ := bitOf6 (fun i =>
    decide (G.Adj (r i) (r ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩)))
  have hbits_adj : ∀ i j : Fin 6, c6AdjBool bits i.val j.val = decide (G.Adj (r i) (r j)) := by
    intro i j
    unfold c6AdjBool
    by_cases h1 : (i.val + 1) % 6 = j.val
    · rw [if_pos h1]
      have hj_eq : j = ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ := Fin.ext h1.symm
      rw [bitOf6_test]
      subst hj_eq
      by_cases ha : G.Adj (r i) (r ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩) <;> simp [ha]
    · rw [if_neg h1]
      by_cases h2 : (j.val + 1) % 6 = i.val
      · rw [if_pos h2]
        have hi_eq : i = ⟨(j.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ := Fin.ext h2.symm
        rw [bitOf6_test]
        subst hi_eq
        have hnotN := hnotN_cycle j
        have hne_rj : r j ≠ r ⟨(j.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ :=
          fun h => by have := hr_inj h; fin_cases j <;> simp at this
        by_cases ha : G.Adj (r j) (r ⟨(j.val + 1) % 6, Nat.mod_lt _ (by decide)⟩)
        · have hna : ¬ G.Adj (r ⟨(j.val + 1) % 6, Nat.mod_lt _ (by decide)⟩) (r j) :=
            no_two_cycle hg ha
          simp [ha, hna]
        · have hrev : G.Adj (r ⟨(j.val + 1) % 6, Nat.mod_lt _ (by decide)⟩) (r j) := by
            by_contra hnr; exact hnotN ⟨hne_rj, ha, hnr⟩
          simp [ha, hrev]
      · rw [if_neg h2]
        by_cases hij : i = j
        · subst hij; simp [no_loop hg]
        · have hNij := hN_noncycle i j h1 h2 hij
          simp [hNij.2.1]
  obtain ⟨k0, k1, k2, k3, h01, h02, h03, h12, h13, h23, hKeq⟩ := Finset.card_eq_four.mp hK4
  have hk_mem : ∀ u ∈ ({k0, k1, k2, k3} : Finset V), u ∈ K := fun u hu => hKeq.symm ▸ hu
  let maskOf (u : V) : ℕ := bitOf6 (fun i => decide (G.Adj u (r i)))
  have hmask_valid : ∀ u ∈ K, c6ValidMask bits (maskOf u) = true := by
    intro u hu
    unfold c6ValidMask c6Popcount
    rw [Bool.and_eq_true]
    have hpc_eq : (List.range 6).countP (fun i => (maskOf u / 2 ^ i) % 2 = 1) = (outSet G u).card := by
      have h1 : (List.range 6).countP (fun i => (maskOf u / 2 ^ i) % 2 = 1) =
          (Finset.univ.filter (fun i : Fin 6 => G.Adj u (r i))).card := by
        rw [countP_range6, Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [bitOf6_test]
        by_cases h : G.Adj u (r i) <;> simp [h]
      rw [h1]
      refine Finset.card_bij (fun i _ => r i) ?_ (fun i _ j _ h => hr_inj h) ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro w hw
        have huw : G.Adj u w := (Finset.mem_filter.mp hw).2
        have hwR : w ∈ R := by
          by_contra hnr
          have hwK : w ∈ K := by
            by_contra hnk; exact hnr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnk⟩)
          have hne : u ≠ w := fun h => no_loop hg u (h ▸ huw)
          exact (hKcl u hu w hwK hne).2.1 huw
        rw [hR_eq_img] at hwR
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwR
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, rfl⟩
    constructor
    · rw [decide_eq_true_iff, hpc_eq]
      have h1 := (hnon_eq3 u).2.1
      have h2 := (hnon_eq3 u).2.2
      have h3 := hdeg6 u
      omega
    · rw [List.all_eq_true]
      intro i hi
      have hi6 : i < 6 := List.mem_range.mp hi
      let fi : Fin 6 := ⟨i, hi6⟩
      by_cases hmi : (maskOf u / 2 ^ i) % 2 = 1
      · rw [if_pos hmi, List.all_eq_true]
        intro j hj
        have hj6 : j < 6 := List.mem_range.mp hj
        let fj : Fin 6 := ⟨j, hj6⟩
        by_cases hadj : c6AdjBool bits i j = true
        · rw [if_pos hadj]
          have hmi' : G.Adj u (r fi) := by
            have hb := bitOf6_test (fun k => decide (G.Adj u (r k))) fi
            have h1 : (maskOf u / 2 ^ fi.val) % 2 = 1 := hmi
            rw [hb] at h1
            by_contra hna; simp [hna] at h1
          have hadj' : G.Adj (r fi) (r fj) := by
            have hb := hbits_adj fi fj
            change c6AdjBool bits fi.val fj.val = true at hadj
            rw [hadj] at hb
            exact of_decide_eq_true hb.symm
          have hnot_rev : ¬ G.Adj (r fj) u := fun h => no_three_cycle hg hmi' hadj' h
          have hnotN : ¬ N u (r fj) := hK_no_R u hu (r fj) (hr_mem fj)
          have hne : u ≠ r fj := fun h => (Finset.mem_sdiff.mp (hr_mem fj)).2 (h ▸ hu)
          have huj : G.Adj u (r fj) := by
            by_contra hna; exact hnotN ⟨hne, hna, hnot_rev⟩
          have hb := bitOf6_test (fun k => decide (G.Adj u (r k))) fj
          change decide ((maskOf u / 2 ^ fj.val) % 2 = 1) = true
          rw [hb]; simp [huj]
        · simp [hadj]
      · rw [if_neg hmi]
  have hquad_ok : c6QuadOk bits (maskOf k0) (maskOf k1) (maskOf k2) (maskOf k3) = true := by
    unfold c6QuadOk
    rw [List.all_eq_true]
    intro i hi
    have hi6 : i < 6 := List.mem_range.mp hi
    let fi : Fin 6 := ⟨i, hi6⟩
    rw [decide_eq_true_iff]
    have hinR : (List.range 6).countP (fun j => c6AdjBool bits j i) =
        (R.filter (fun w => G.Adj w (r fi))).card := by
      have h1 : (List.range 6).countP (fun j => c6AdjBool bits j i) =
          (Finset.univ.filter (fun j : Fin 6 => G.Adj (r j) (r fi))).card := by
        rw [countP_range6, Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (if c6AdjBool bits j.val fi.val = true then 1 else 0) = _
        rw [hbits_adj j fi]; by_cases h : G.Adj (r j) (r fi) <;> simp [h]
      rw [h1]
      refine Finset.card_bij (fun j _ => r j) ?_ (fun j1 _ j2 _ h => hr_inj h) ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨hr_mem j, (Finset.mem_filter.mp hj).2⟩
      · intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwR, hwr⟩
        rw [hR_eq_img] at hwR; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwR
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwr⟩, rfl⟩
    have houtR : (List.range 6).countP (fun j => c6AdjBool bits i j) =
        (R.filter (fun w => G.Adj (r fi) w)).card := by
      have h1 : (List.range 6).countP (fun j => c6AdjBool bits i j) =
          (Finset.univ.filter (fun j : Fin 6 => G.Adj (r fi) (r j))).card := by
        rw [countP_range6, Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (if c6AdjBool bits fi.val j.val = true then 1 else 0) = _
        rw [hbits_adj fi j]; by_cases h : G.Adj (r fi) (r j) <;> simp [h]
      rw [h1]
      refine Finset.card_bij (fun j _ => r j) ?_ (fun j1 _ j2 _ h => hr_inj h) ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨hr_mem j, (Finset.mem_filter.mp hj).2⟩
      · intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwR, hwr⟩
        rw [hR_eq_img] at hwR; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwR
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwr⟩, rfl⟩
    have hcntA :
        (if (maskOf k0 / 2 ^ i) % 2 = 1 then 1 else 0) +
        (if (maskOf k1 / 2 ^ i) % 2 = 1 then 1 else 0) +
        (if (maskOf k2 / 2 ^ i) % 2 = 1 then 1 else 0) +
        (if (maskOf k3 / 2 ^ i) % 2 = 1 then 1 else 0) =
        (K.filter (fun u => G.Adj u (r fi))).card := by
      have hbit : ∀ u : V, (if (maskOf u / 2 ^ fi.val) % 2 = 1 then 1 else 0) =
          if G.Adj u (r fi) then 1 else 0 := by
        intro u; rw [bitOf6_test]; by_cases h : G.Adj u (r fi) <;> simp [h]
      change (if (maskOf k0 / 2 ^ fi.val) % 2 = 1 then 1 else 0) +
        (if (maskOf k1 / 2 ^ fi.val) % 2 = 1 then 1 else 0) +
        (if (maskOf k2 / 2 ^ fi.val) % 2 = 1 then 1 else 0) +
        (if (maskOf k3 / 2 ^ fi.val) % 2 = 1 then 1 else 0) = _
      rw [hbit k0, hbit k1, hbit k2, hbit k3, hKeq, Finset.card_filter,
        Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
      omega
    have hcntB : 4 - (K.filter (fun u => G.Adj u (r fi))).card =
        (K.filter (fun u => G.Adj (r fi) u)).card := by
      have hpart : (K.filter (fun u => G.Adj u (r fi))).card +
          (K.filter (fun u => ¬ G.Adj u (r fi))).card = K.card :=
        Finset.card_filter_add_card_filter_not (s := K) (p := fun u => G.Adj u (r fi))
      have heq : K.filter (fun u => ¬ G.Adj u (r fi)) = K.filter (fun u => G.Adj (r fi) u) := by
        ext u
        simp only [Finset.mem_filter]
        refine and_congr_right fun huK => ?_
        constructor
        · intro hna
          have hnotN := hK_no_R u huK (r fi) (hr_mem fi)
          have hne : u ≠ r fi := fun h => (Finset.mem_sdiff.mp (hr_mem fi)).2 (h ▸ huK)
          by_contra hnb; exact hnotN ⟨hne, hna, hnb⟩
        · exact no_two_cycle hg
      rw [heq, hK4] at hpart
      omega
    have hin_tot : (R.filter (fun w => G.Adj w (r fi))).card +
        (K.filter (fun u => G.Adj u (r fi))).card = (inSet G (r fi)).card := by
      unfold inSet
      have hpart : univ.filter (fun w => G.Adj w (r fi)) =
          (R.filter (fun w => G.Adj w (r fi))) ∪ (K.filter (fun u => G.Adj u (r fi))) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, R, Finset.mem_sdiff]
        by_cases hwK : w ∈ K <;> simp [hwK]
      have hd : Disjoint (R.filter (fun w => G.Adj w (r fi))) (K.filter (fun u => G.Adj u (r fi))) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
      rw [hpart, Finset.card_union_of_disjoint hd]
    have hout_tot : (R.filter (fun w => G.Adj (r fi) w)).card +
        (K.filter (fun u => G.Adj (r fi) u)).card = (outSet G (r fi)).card := by
      unfold outSet
      have hpart : univ.filter (fun w => G.Adj (r fi) w) =
          (R.filter (fun w => G.Adj (r fi) w)) ∪ (K.filter (fun u => G.Adj (r fi) u)) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, R, Finset.mem_sdiff]
        by_cases hwK : w ∈ K <;> simp [hwK]
      have hd : Disjoint (R.filter (fun w => G.Adj (r fi) w)) (K.filter (fun u => G.Adj (r fi) u)) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
      rw [hpart, Finset.card_union_of_disjoint hd]
    rw [hinR, houtR, hcntA, hcntB, hin_tot, hout_tot]
    exact ⟨(hnon_eq3 (r fi)).2.2, (hnon_eq3 (r fi)).2.1⟩
  exact c6_no_valid_quad bits (maskOf k0) (maskOf k1) (maskOf k2) (maskOf k3)
    (bitOf6_lt _) (bitOf6_lt _) (bitOf6_lt _) (bitOf6_lt _) (bitOf6_lt _)
    (hmask_valid k0 (hk_mem k0 (by simp)))
    (hmask_valid k1 (hk_mem k1 (by simp)))
    (hmask_valid k2 (hk_mem k2 (by simp)))
    (hmask_valid k3 (hk_mem k3 (by simp)))
    hquad_ok

/-- Main theorem: Chudnovsky-Seymour-Sullivan conjecture holds for all triangle-free digraphs
on at most 10 vertices. -/
private theorem css_le_ten :
    ∀ n : ℕ, n ≤ 10 →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = n → NoSmallCycle G → HasGoodFAS G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_nat =>
    intro hn10 V _ _ G _ hcard hg
    have ih : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Digraph W) [DecidableRel H.Adj],
        Fintype.card W < Fintype.card V → NoSmallCycle H → HasGoodFAS H := by
      intro W _ _ H _ hlt hH
      exact ih_nat (Fintype.card W) (by omega) (by omega) W H rfl hH
    by_cases hle3 : n ≤ 3
    · exact hasGoodFAS_le_three G hg (by omega)
    by_cases heq4 : n = 4
    · exact hasGoodFAS_eq_four G hg (by omega)
    by_contra hno
    have hcut_fail : ∀ S : Finset V, 0 < S.card → S.card < Fintype.card V →
        nonBetween G S (univ \ S) < 2 * arcsBetween G (univ \ S) S := by
      intro S hS0 hSlt
      by_contra hle
      push Not at hle
      exact hno (hasGoodFAS_of_two_cut G hg ih S hS0 hSlt hle)
    obtain ⟨hdeg_in, hdeg_out⟩ := step_deg_bounds G hg (by omega) hcut_fail
    obtain ⟨hnbhd_cut1, hnbhd_cut2⟩ := step_nbhd_cuts G hg hdeg_in hdeg_out hcut_fail
    have hnon_ge2 := step_nondeg_ge2 G hg hnbhd_cut1 hnbhd_cut2
    have hnon_ge3 := step_nondeg_ge3 G hg (by omega) ih hno hdeg_out hcut_fail
      hnbhd_cut1 hnbhd_cut2 hnon_ge2
    have hnon_eq3 : ∀ v : V, (nonSet G v).card = 3 ∧ 2 ≤ (outSet G v).card ∧ 2 ≤ (inSet G v).card := by
      intro v
      have hpart := deg_partition G hg v
      have h3 := hnon_ge3 v
      have ho := hdeg_out v
      have hi := hdeg_in v
      omega
    have hnonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v0⟩ := hnonempty
    have hv0 := hnon_eq3 v0
    have hpart0 := deg_partition G hg v0
    by_cases hn8 : n = 8
    · have hreg8 : ∀ v : V, (nonSet G v).card = 3 ∧ (outSet G v).card = 2 ∧ (inSet G v).card = 2 := by
        intro v; have h := hnon_eq3 v; have hp := deg_partition G hg v; omega
      exact hno (case_n8 G hg (hcard.trans hn8) hreg8)
    by_cases hn9 : n = 9
    · have heven := even_orderedNonEdges G
      have h27 : orderedNonEdges G = 27 := by
        rw [orderedNonEdges_eq_sum_nonDeg, Finset.sum_congr rfl (fun w _ => (hnon_eq3 w).1),
          Finset.sum_const, smul_eq_mul, Finset.card_univ, hcard, hn9]
      obtain ⟨k, hk⟩ := heven
      omega
    have hn10_eq : n = 10 := by omega
    have hcard10 : Fintype.card V = 10 := hcard.trans hn10_eq
    have hT0_ge5 := case_n10_goodman G hg hcard10 hnon_eq3 hnbhd_cut1 hnbhd_cut2
    exact case_n10_K4_prism G hg hcard10 hnon_eq3 hT0_ge5

end OpgNonEdgesH1Proof

theorem OMA.solution :
    OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R5_H1_R1.H1 := by
  intro V _ _ G _ hle10 _ hg _
  exact OpgNonEdgesH1Proof.css_le_ten (Fintype.card V) hle10 V G rfl hg
