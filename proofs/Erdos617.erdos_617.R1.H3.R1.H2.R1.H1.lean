import OMAReductions.R_Erdos617_erdos_617_R1_H3_R1_H2_R1
import Mathlib

open Finset

/-!
# Port of the finite-range proof of Erdős Problem 617, r = 7..10

Source: https://github.com/Cameron-Lyons/formal-math-lab/tree/main/erdos/617-missing-colors
The external development `Erdos617.missing_of_at_most_ten_colors` is MIT licensed,
Copyright (c) 2026 Cameron Lyons. Its declarations are copied below with the
module/import headers removed, so the proof is self-contained for the LTS checker.
The final wrapper applies the external theorem to the exact LTS step statement.
-/

namespace Erdos617
open SimpleGraph

abbrev turanNumber (n r : ℕ) : ℕ := #(turanGraph n r).edgeFinset

lemma turanNumber_add {n r : ℕ} :
    turanNumber (n + r) r = turanNumber n r + n * (r - 1) + r.choose 2 := by
  simpa [turanNumber] using card_edgeFinset_turanGraph_add (n := n) (r := r)

theorem mul_turanNumber_le {n r : ℕ} :
    2 * r * turanNumber n r ≤ (r - 1) * n ^ 2 := by
  simpa [turanNumber] using mul_card_edgeFinset_turanGraph_le (n := n) (r := r)

theorem cliqueFree_card_edgeFinset_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (h : G.CliqueFree (r + 1)) :
    #G.edgeFinset ≤ turanNumber (Fintype.card V) r := by
  simpa [turanNumber, card_edgeFinset_turanGraph] using h.card_edgeFinset_le

end Erdos617

-- ===== Erdos617.IndependentSets.lean =====


section

namespace Erdos617

open SimpleGraph Finset

theorem independent_insert_of_nonadjacent {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {S : Finset V} (hS : G.IsIndepSet S) (v : V) (h : ∀ w ∈ S, ¬ G.Adj v w) :
    G.IsIndepSet (insert v S : Finset V) := by
  rw [Finset.coe_insert]
  exact hS.insert fun w hw _ ↦ ⟨h w hw, fun e ↦ h w hw e.symm⟩

/-- Private neighbors of a vertex of a maximum independent set, together with the vertex,
form a clique. Otherwise two private neighbors can replace it in the independent set. -/
theorem private_clique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) (hI : G.IsMaximumIndepSet I)
    (i : V) (hi : i ∈ I) :
    G.IsClique (insert i (Iᶜ.filter fun x ↦ I.filter (G.Adj x) = {i}) : Finset V) := by
  let P := Iᶜ.filter fun x ↦ I.filter (G.Adj x) = {i}
  have hxdata {x : V} (hx : x ∈ P) :
      x ∉ I ∧ G.Adj x i ∧ ∀ w ∈ I.erase i, ¬ G.Adj x w := by
    obtain ⟨hxo, hsingle⟩ := mem_filter.mp hx
    have hadj : i ∈ I.filter (G.Adj x) := hsingle ▸ mem_singleton_self _
    refine ⟨mem_compl.mp hxo, (mem_filter.mp hadj).2, fun w hw e ↦ ?_⟩
    obtain ⟨hwi, hwI⟩ := mem_erase.mp hw
    have : w ∈ I.filter (G.Adj x) := mem_filter.mpr ⟨hwI, e⟩
    exact hwi (mem_singleton.mp (hsingle ▸ this))
  change G.IsClique ((insert i P : Finset V) : Set V)
  rw [coe_insert]
  refine IsClique.insert ?_ fun x hx _ ↦ (hxdata hx).2.1.symm
  intro x hx y hy hxy
  by_contra hn
  obtain ⟨hxI, _, hxrest⟩ := hxdata hx
  obtain ⟨hyI, _, hyrest⟩ := hxdata hy
  have hbase : G.IsIndepSet (I.erase i) := hI.isIndepSet.mono (erase_subset i I)
  have hxind := independent_insert_of_nonadjacent G hbase x hxrest
  have hyind := independent_insert_of_nonadjacent G hxind y (by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact fun e ↦ hn e.symm
    · exact hyrest w hw)
  have hsize := hI.maximum _ hyind
  have hxe : x ∉ I.erase i := fun h ↦ hxI (mem_of_mem_erase h)
  have hye : y ∉ insert x (I.erase i) := by
    simp only [mem_insert, not_or]
    exact ⟨hxy.symm, fun h ↦ hyI (mem_of_mem_erase h)⟩
  rw [card_insert_of_notMem hye, card_insert_of_notMem hxe, card_erase_of_mem hi] at hsize
  have : 0 < I.card := card_pos.mpr ⟨i, hi⟩
  omega

/-- If one maximum independent set has total degree excess below r, then
fewer than 2r−2 excess incidences in the whole graph force an r-clique. -/
theorem clique_of_small_independent_excess (r t : ℕ) (hr : 3  ≤  r)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = t * r + 1) (hT : (∑ v, (G.degree v - r)) < 2*r-2)
    (hi : G.IndepSetFree (t + 1))
    (hcheap : ∃ I, G.IsMaximumIndepSet I ∧ (∑ v ∈ I, (G.degree v - r)) < r) :
    ∃ S, G.IsNClique r S := by
  classical
  by_contra hcl
  let d (v : V) := G.degree v - r
  let F := univ.filter (fun S : Finset V ↦ G.IsMaximumIndepSet S)
  obtain ⟨I₀, hI₀, hcost⟩ := hcheap
  have hF : F.Nonempty := ⟨I₀, mem_filter.mpr ⟨mem_univ _, hI₀⟩⟩
  obtain ⟨I, hiF, hmin⟩ := F.exists_min_image (fun S ↦ ∑ v ∈ S, d v) hF
  have hI : G.IsMaximumIndepSet I := (mem_filter.mp hiF).2
  have hIr : I.card  ≤  t := by
    by_contra! h
    obtain ⟨S, hSI, hS⟩ := exists_subset_card_eq h
    exact hi S ⟨hI.isIndepSet.mono hSI, hS⟩
  let N (x : V) := I.filter (G.Adj x)
  let P (i : V) := Iᶜ.filter (fun x ↦ N x = {i})
  have hpriv (i : V) (h : i ∈ I) : (P i).card  ≤  r - 2 := by
    have hnot : i ∉ P i := by simp [P, h]
    have hcard : (insert i (P i)).card < r := by
      by_contra! hle
      obtain ⟨S, hS, hSr⟩ := exists_subset_card_eq hle
      exact hcl ⟨S, (private_clique G I hI i h).subset hS, hSr⟩
    rw [card_insert_of_notMem hnot] at hcard
    omega
  have hdom (x : V) (hx : x ∈ Iᶜ) : 0 < (N x).card := by
    by_contra! hempty
    have hnone : ∀ i ∈ I, ¬ G.Adj x i := by
      intro i hI e
      have : (N x).Nonempty := ⟨i, mem_filter.mpr ⟨hI, e⟩⟩
      exact (not_lt_of_ge hempty) (card_pos.mpr this)
    have hb := hI.maximum _ (independent_insert_of_nonadjacent G hI.isIndepSet x hnone)
    rw [card_insert_of_notMem (mem_compl.mp hx)] at hb
    omega
  have hlower (x : V) (hx : x ∈ Iᶜ) :
      2  ≤  (N x).card + (I.filter (fun i ↦ N x = {i})).card := by
    have hpos := hdom x hx
    by_cases hs : (N x).card = 1
    · obtain ⟨i, hi'⟩ := card_eq_one.mp hs
      have hiN : i ∈ N x := hi' ▸ mem_singleton_self _
      have hpos' : (I.filter (fun i ↦ N x = {i})).Nonempty :=
        ⟨i, mem_filter.mpr ⟨(mem_filter.mp hiN).1, hi'⟩⟩
      have := card_pos.mpr hpos'
      omega
    · omega
  let x := ∑ i ∈ I, d i
  have hsplit : x + ∑ z ∈ Iᶜ, d z = ∑ v, (G.degree v - r) := I.sum_add_sum_compl d
  have hxlt : x < r :=
    (hmin I₀ (mem_filter.mpr ⟨mem_univ _, hI₀⟩)).trans_lt hcost
  have hinc (i : V) : (Iᶜ.filter fun z ↦ G.Adj z i).card  ≤  r + d i := by
    apply le_trans _ (show G.degree i  ≤  r + d i by dsimp [d]; omega)
    apply card_le_card
    exact fun z hz ↦ (G.mem_neighborFinset i z).mpr (mem_filter.mp hz).2.symm
  have he : (∑ z ∈ Iᶜ, (N z).card)  ≤  I.card * r + x := by
    rw [show (∑ z ∈ Iᶜ, (N z).card) = ∑ i ∈ I, (Iᶜ.filter fun z ↦ G.Adj z i).card from
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj]
    simpa [sum_add_distrib, x] using sum_le_sum (s := I) (fun i _ ↦ hinc i)
  have hl := sum_le_sum (s := Iᶜ) hlower
  simp only [sum_const, nsmul_eq_mul, sum_add_distrib] at hl
  rw [show (∑ z ∈ Iᶜ, (I.filter fun i ↦ N z = {i}).card) = ∑ i ∈ I, (P i).card from
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun z i ↦ N z = {i})] at hl
  have huniv := card_add_card_compl I
  rw [hV] at huniv
  have hsub : r - 2 + 2 = r := by omega
  have hlarge : I.card * (r - 2) + 2  ≤  x + ∑ i ∈ I, (P i).card := by
    nlinarith only [hl, he, huniv, Nat.mul_le_mul_right r hIr,
      congrArg (fun n ↦ I.card * n) hsub]
  have hp : (∑ i ∈ I, (P i).card)  ≤  I.card * (r - 2) := by
    simpa using sum_le_sum (s := I) hpriv
  have hxpos : 2  ≤  x := by omega
  have hplow (i : V) (h : i ∈ I) : r - x  ≤  (P i).card := by
    have hrest : (∑ a ∈ I.erase i, (P a).card)  ≤  (I.erase i).card * (r - 2) := by
      simpa using sum_le_sum (s := I.erase i) (fun a ha ↦ hpriv a (mem_of_mem_erase ha))
    have hs := sum_erase_add I (fun a ↦ (P a).card) h
    have hc := card_erase_add_one h
    have hm := congrArg (fun n ↦ n * (r - 2)) hc
    nlinarith only [hrest, hlarge, hs, hm, hsub, Nat.sub_add_cancel (le_of_lt hxlt)]
  -- Exchanging the anchor for a private neighbor preserves the cardinality of I.
  have hswap (i : V) (hiI : i ∈ I) (z : V) (hz : z ∈ P i) : d i  ≤  d z := by
    obtain ⟨hout, hsingle⟩ := mem_filter.mp hz
    have hzI := mem_compl.mp hout
    have hzE : z ∉ I.erase i := fun h ↦ hzI (mem_of_mem_erase h)
    have hbase : G.IsIndepSet (I.erase i) := hI.isIndepSet.mono (erase_subset i I)
    let J := insert z (I.erase i)
    have hJ : G.IsIndepSet J := independent_insert_of_nonadjacent G hbase z (by
      intro w hw e
      have hwN : w ∈ N z := mem_filter.mpr ⟨mem_of_mem_erase hw, e⟩
      exact (mem_erase.mp hw).1 (mem_singleton.mp (hsingle ▸ hwN)))
    have hsize : J.card = I.card := by
      rw [show J = insert z (I.erase i) by rfl, card_insert_of_notMem hzE, card_erase_add_one hiI]
    have hmaxJ : G.IsMaximumIndepSet J :=
      ⟨hJ, fun T hT' ↦ hsize ▸ hI.maximum T hT'⟩
    have hm := hmin J (mem_filter.mpr ⟨mem_univ _, hmaxJ⟩)
    change (∑ i ∈ I, d i)  ≤  ∑ v ∈ insert z (I.erase i), d v at hm
    rw [sum_insert hzE] at hm
    have hs := sum_erase_add I d hiI
    omega
  have hblock (i : V) (h : i ∈ I) :
      (r-x) * d i  ≤  ∑ z ∈ P i, d z := by
    calc
      _  ≤  (P i).card * d i := Nat.mul_le_mul_right _ (hplow i h)
      _  ≤  _ := by simpa using sum_le_sum (s := P i) (hswap i h)
  have hdisj : (↑I : Set V).PairwiseDisjoint P := by
    intro i hiI j hjI hij
    apply Finset.disjoint_left.mpr
    intro z hiz hjz
    have hsing : ({i} : Finset V) = {j} :=
      (mem_filter.mp hiz).2.symm.trans (mem_filter.mp hjz).2
    exact hij (singleton_injective hsing)
  have hu : I.biUnion P ⊆ Iᶜ := by
    intro z hz
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp hi).1
  have hpacked := sum_le_sum (s := I) hblock
  rw [← Finset.mul_sum, ← sum_biUnion hdisj] at hpacked
  change (r - x) * x  ≤  ∑ z ∈ I.biUnion P, d z at hpacked
  have hrest : (∑ z ∈ I.biUnion P, d z)  ≤  ∑ z ∈ Iᶜ, d z :=
    sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ ↦ Nat.zero_le _)
  have hmul : 2*r-2  ≤  x + (r-x)*x := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hxpos
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hxlt)
    have : r-x = 1+b := by omega
    rw [this]
    nlinarith only [ha, hb, Nat.zero_le (a*b), Nat.sub_add_cancel (show 2  ≤  2*r by omega)]
  omega

/-- If fewer than r incidences exceed the per-vertex degree allowance r, a
graph on tr+1 vertices with independence number at most t contains an r-clique. -/
theorem clique_of_total_excess_lt (r t : ℕ) (hr : 3  ≤  r)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = t * r + 1) (hT : (∑ v, (G.degree v - r)) < r)
    (hi : G.IndepSetFree (t + 1)) : ∃ S, G.IsNClique r S := by
  apply clique_of_small_independent_excess r t hr G hV (by omega) hi
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  exact ⟨I, hI, (Finset.sum_le_sum_of_subset (I.subset_univ)).trans_lt hT⟩

theorem clique_of_degree_le_of_indepSetFree (r t : ℕ) (hr : 3  ≤  r)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = t * r + 1) (hd : ∀ v, G.degree v  ≤  r)
    (hi : G.IndepSetFree (t + 1)) : ∃ S, G.IsNClique r S := by
  apply clique_of_total_excess_lt r t hr G hV _ hi
  simpa [fun v => Nat.sub_eq_zero_of_le (hd v)] using (show 0 < r by omega)

/-- Each outside vertex blocks at most one member of C. Fewer than |C| outside
vertices therefore leave a free member that can be added to an independent set. -/
theorem extend_across_clique_within {V : Type*} [DecidableEq V] (G : SimpleGraph V) {r t : ℕ}
    (C J : Finset V) (hC : G.IsNClique r C) (hJ : G.IsNIndepSet t J)
    (disj : Disjoint C J) (ht : t < r)
    (hout : ∀ x ∉ C, ∀ y ∈ C, ∀ z ∈ C, G.Adj x y → G.Adj x z → y = z) :
    ∃ S ⊆ C ∪ J, G.IsNIndepSet (t+1) S := by
  classical
  have hfree : ∃ v ∈ C, ∀ w ∈ J, ¬ G.Adj w v := by
    by_contra! h
    have hhit (v : C) : ∃ w : J, G.Adj w.val v.val := by
      obtain ⟨w, hw, he⟩ := h v v.property
      exact ⟨⟨w, hw⟩, he⟩
    choose f hf using hhit
    have hinj : Function.Injective f := by
      intro a b he
      have hfa : (f a).val ∉ C := fun hc => Finset.disjoint_left.mp disj hc (f a).property
      exact Subtype.ext (hout _ hfa a a.property b b.property (hf a) (he ▸ hf b))
    have hcount := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_coe, hC.card_eq, hJ.card_eq] at hcount
    omega
  obtain ⟨v, hv, hfree⟩ := hfree
  have hvJ : v ∉ J := Finset.disjoint_left.mp disj hv
  refine ⟨insert v J, insert_subset (mem_union_left _ hv) subset_union_right, ?_,
    by rw [Finset.card_insert_of_notMem hvJ, hJ.card_eq]⟩
  rw [Finset.coe_insert]
  exact hJ.isIndepSet.insert fun w hw _ => ⟨fun e => hfree w hw e.symm, hfree w hw⟩

theorem extend_across_clique {V : Type*} (G : SimpleGraph V) {r t : ℕ}
    (C J : Finset V) (hC : G.IsNClique r C) (hJ : G.IsNIndepSet t J)
    (disj : Disjoint C J) (ht : t < r)
    (hout : ∀ x ∉ C, ∀ y ∈ C, ∀ z ∈ C, G.Adj x y → G.Adj x z → y = z) :
    ∃ S, G.IsNIndepSet (t+1) S := by
  classical
  obtain ⟨S, _, hS⟩ := extend_across_clique_within G C J hC hJ disj ht hout
  exact ⟨S, hS⟩

end Erdos617

-- ===== Erdos617.LocalCliqueWeights.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem weighted_independent_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → ℕ) (hcap : ∀ K : Finset V, G.IsClique (K : Set V) → ∀ v ∈ K, K.card  ≤  c v)
    (w : V → ℝ) (hnn : ∀ v, 0  ≤  w v) :
    ∃ I : Finset V, G.IsMaximumIndepSet I ∧
      2*(∑ v, w v)  ≤  ∑ i ∈ I, (((c i : ℝ)+1)*w i + ∑ x ∈ G.neighborFinset i, w x) := by
  classical
  let F := univ.filter (fun I : Finset V => G.IsMaximumIndepSet I)
  obtain ⟨I₀,h₀⟩ := G.maximumIndepSet_exists
  obtain ⟨I,hIF,hmax⟩ := F.exists_max_image (fun J => ∑ j ∈ J, w j)
    ⟨I₀,mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  have hI := (mem_filter.mp hIF).2
  let N (x : V) := I.filter (G.Adj x)
  let P (i : V) := Iᶜ.filter (fun x => N x={i})
  have pbound (i : V) (hi : i∈I) : (∑ x∈P i, w x) + w i  ≤  (c i : ℝ)*w i := by
    have notin : i ∉ P i := fun h => (mem_compl.mp (mem_filter.mp h).1) hi
    have size := hcap _ (private_clique G I hI i hi) i (mem_insert_self ..)
    change (insert i (P i)).card  ≤  c i at size
    rw [card_insert_of_notMem notin] at size
    have weight (x : V) (hx : x∈P i) : w x  ≤  w i := by
      obtain ⟨hxout,hsingle⟩ := mem_filter.mp hx
      have hxi : x ∉ I.erase i := fun h => (mem_compl.mp hxout) (mem_of_mem_erase h)
      let J := insert x (I.erase i)
      have ind : G.IsIndepSet J := independent_insert_of_nonadjacent G
        (hI.isIndepSet.mono (erase_subset ..)) x (by
          intro y hy adj
          have memN : y ∈ N x := mem_filter.mpr ⟨mem_of_mem_erase hy,adj⟩
          exact (mem_erase.mp hy).1 (mem_singleton.mp (hsingle ▸ memN)))
      have same : J.card = I.card := by
        rw [show J = insert x (I.erase i) by rfl,card_insert_of_notMem hxi,card_erase_add_one hi]
      have best : G.IsMaximumIndepSet J := ⟨ind,fun A hA => same ▸ hI.maximum A hA⟩
      have cmp := hmax J (mem_filter.mpr ⟨mem_univ _,best⟩)
      change (∑ y∈insert x (I.erase i), w y)  ≤  ∑ y∈I,w y at cmp
      rw [sum_insert hxi] at cmp
      linarith [sum_erase_add I w hi]
    have bound := sum_le_sum weight
    simp only [sum_const,nsmul_eq_mul] at bound
    have size' : ((P i).card : ℝ)+1  ≤  c i := by exact_mod_cast size
    linarith [mul_le_mul_of_nonneg_right size' (hnn i)]
  have seen (x : V) (hx : x ∈ Iᶜ) :
      2  ≤  (N x).card+(I.filter (fun i => N x={i})).card := by
    have pos : 0 < (N x).card := by
      by_contra! hn
      have hi := independent_insert_of_nonadjacent G hI.isIndepSet x (fun y hy hxy =>
        (not_lt_of_ge hn) (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hxy⟩⟩))
      have := hI.maximum _ hi
      rw [card_insert_of_notMem (mem_compl.mp hx)] at this
      omega
    by_cases hn : (N x).card=1
    · obtain ⟨i,hi⟩ := card_eq_one.mp hn
      have hN : i∈N x := hi ▸ mem_singleton_self _
      have := card_pos.mpr (show (I.filter (fun i => N x={i})).Nonempty from
        ⟨i,mem_filter.mpr ⟨(mem_filter.mp hN).1,hi⟩⟩)
      omega
    · omega
  have cover := sum_le_sum (s:=Iᶜ) (fun x hx =>
    mul_le_mul_of_nonneg_right (show (2:ℝ)  ≤  (N x).card+(I.filter (fun i => N x={i})).card by
      exact_mod_cast seen x hx) (hnn x))
  simp only [add_mul,sum_add_distrib,←mul_sum] at cover
  have inc : (∑ x∈Iᶜ, ((N x).card : ℝ)*w x)  ≤  ∑ i∈I, ∑ x∈G.neighborFinset i,w x := by
    have eq := sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow (s:=Iᶜ) (t:=I) G.Adj (fun x _ => w x)
    simp only [bipartiteAbove,bipartiteBelow,sum_const,nsmul_eq_mul] at eq
    change (∑ x∈Iᶜ, ((N x).card : ℝ)*w x) = _ at eq
    rw [eq]
    apply sum_le_sum
    intro i _
    exact sum_le_sum_of_subset_of_nonneg (fun x hx => (G.mem_neighborFinset i x).mpr
      (mem_filter.mp hx).2.symm) (fun x _ _ => hnn x)
  have priv := sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow
    (s:=Iᶜ) (t:=I) (fun x i => N x={i}) (fun x _ => w x)
  simp only [bipartiteAbove,bipartiteBelow,sum_const,nsmul_eq_mul] at priv
  change _ = ∑ i∈I,∑ x∈P i,w x at priv
  rw [priv] at cover
  have ptotal := sum_le_sum pbound
  simp only [sum_add_distrib] at ptotal
  refine ⟨I,hI,?_⟩
  simp only [add_mul,one_mul,sum_add_distrib]
  linarith [sum_add_sum_compl I w]

/-- At an equilibrium of the local clique-weight quadratic form on the
probability simplex, the common weighted degree is at least 2/α.
This is the private-neighbor argument in Claim 2.2 of
[Liu et al.](https://arxiv.org/abs/2609.00210). -/
theorem equilibrium_local_clique_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → ℕ) (hcap : ∀ K : Finset V, G.IsClique (K : Set V) → ∀ v ∈ K, K.card  ≤  c v)
    (w : V → ℝ) (hnn : ∀ v, 0  ≤  w v) (hunit : ∑ v, w v = 1)
    (q : ℝ) (heq : ∀ v, 0 < w v → ((c v : ℝ)+1)*w v + ∑ u ∈ G.neighborFinset v, w u = q) :
    2  ≤  (G.indepNum : ℝ)*q := by
  classical
  let D := univ.filter (fun v => 0 < w v)
  let incl := Function.Embedding.subtype (· ∈ D)
  let H := G.induce (D : Set V)
  have pos (v : D) : 0 < w v := (mem_filter.mp v.prop).2
  have support (v : V) (hv : v ∉ D) : w v=0 := by
    have := hnn v
    have h : ¬ 0 < w v := fun e => hv (mem_filter.mpr ⟨mem_univ _,e⟩)
    linarith
  have total : (∑ v : D, w v) = 1 := by
    rw [Finset.sum_coe_sort]
    exact (sum_subset (subset_univ D) (fun x _ hx => support x hx)).trans hunit
  have cap (K : Finset D) (hk : H.IsClique (K : Set D)) (v : D) (hv : v∈K) : K.card  ≤  c v := by
    have mapped : G.IsClique (K.map incl : Finset V) := by
      intro x hx y hy hxy
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
      exact hk ha hb (fun eq => hxy (congrArg incl eq))
    simpa using hcap _ mapped v (mem_map_of_mem incl hv)
  have localEq (v : D) :
      ((c v : ℝ)+1)*w v + ∑ u∈H.neighborFinset v,w u = q := by
    rw [←heq v (pos v)]
    congr 1
    have mapN : (H.neighborFinset v).map incl = G.neighborFinset v ∩ D := by
      ext y
      constructor
      · intro hy
        obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
        exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ((H.mem_neighborFinset ..).mp hz),z.prop⟩
      · intro hy
        obtain ⟨ha,hd⟩ := mem_inter.mp hy
        exact mem_map.mpr ⟨⟨y,hd⟩,(H.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp ha),rfl⟩
    change (∑ u∈H.neighborFinset v,w (incl u)) = _
    rw [← sum_map (H.neighborFinset v) incl w,mapN]
    exact sum_subset inter_subset_left (fun x hx h => support x (fun hd => h (mem_inter.mpr ⟨hx,hd⟩)))
  obtain ⟨I,hI,hsum⟩ := @weighted_independent_sum D (inferInstance : Fintype D) _ H _ (fun v => c v) cap (fun v => w v) (fun v => hnn v)
  simp only [total, mul_one] at hsum
  have hnum : (2:ℝ)  ≤  I.card*q := by
    calc
      2  ≤  _ := hsum
      _ = ∑ _ ∈ I, q := sum_congr rfl (fun i _ => by
        simpa using localEq i)
      _ = _ := by simp
  have mapI : G.IsIndepSet (I.map incl : Finset V) := by
    intro x hx y hy hxy he
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact hI.isIndepSet ha hb (fun eq => hxy (congrArg incl eq)) he
  have rank : I.card  ≤  G.indepNum := by simpa using mapI.card_le_indepNum
  have hq : 0  ≤  q := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg I.card) hn.le
    linarith
  have rankR : (I.card : ℝ)  ≤  (G.indepNum : ℝ) := by exact_mod_cast rank
  exact hnum.trans (mul_le_mul_of_nonneg_right rankR hq)

end Erdos617

-- ===== Erdos617.SimplexEnergy.lean =====


section

namespace Erdos617

open Finset Matrix

private theorem slope_at_zero {a b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ε  ≤  1 → 0  ≤  ε*(a+ε*b)) : 0  ≤  a := by
  by_contra! ha
  let ε := min 1 ((-a)/(2*(|b|+1)))
  have den : 0 < 2*(|b|+1) := by positivity
  have hp : 0 < ε := lt_min (by norm_num) (div_pos (neg_pos.mpr ha) den)
  have he := (le_div_iff₀ den).mp (min_le_right (1:ℝ) ((-a)/(2*(|b|+1))))
  change ε*(2*(|b|+1))  ≤  -a at he
  have hab := mul_le_mul_of_nonneg_left (le_abs_self b) hp.le
  have hpos := nonneg_of_mul_nonneg_right (h ε hp (min_le_left ..)) hp
  nlinarith only [he,hab,hpos,ha,mul_nonneg hp.le (abs_nonneg b),hp]

/-- A symmetric quadratic form has a minimum on probability vectors.
Every positive coordinate of a minimizing vector has the same linear potential. -/
theorem simplex_energy_equilibrium {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hsymm : Aᵀ=A) (x : V → ℝ)
    (hx : ∀ i, 0  ≤  x i) (hxsum : ∑ i, x i = 1) :
    ∃ w : V → ℝ, (∀ i, 0  ≤  w i) ∧ (∑ i,w i)=1 ∧
      (∀ i, 0 < w i → (A *ᵥ w) i = w ⬝ᵥ (A *ᵥ w)) ∧
      w ⬝ᵥ (A *ᵥ w)  ≤  x ⬝ᵥ (A *ᵥ x) := by
  classical
  let S := Set.Icc (0 : V → ℝ) 1 ∩ {y : V → ℝ | ∑ i,y i=1}
  let Q (y : V → ℝ) := y ⬝ᵥ (A *ᵥ y)
  have compact : IsCompact S := isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have mem {y : V → ℝ} (hn : ∀ i, 0 ≤ y i) (h1 : ∑ i,y i=1) : y∈S :=
    ⟨⟨hn,fun i => (single_le_sum (fun j _ => hn j) (mem_univ i)).trans h1.le⟩,h1⟩
  have cont : Continuous Q := by
    dsimp [Q, dotProduct, Matrix.mulVec]
    fun_prop
  obtain ⟨w,hw,hmin⟩ := compact.exists_isMinOn ⟨x,mem hx hxsum⟩ cont.continuousOn
  have lower (i : V) : Q w  ≤  (A *ᵥ w) i := by
    let v : V → ℝ := Pi.single i 1
    have cross : w ⬝ᵥ (A *ᵥ v) = (A *ᵥ w) i := by
      rw [← hsymm, dotProduct_transpose_mulVec, hsymm]
      exact single_one_dotProduct i (A *ᵥ w)
    have hf : 0  ≤  2*((A *ᵥ w) i-Q w) := by
      apply slope_at_zero (b:=Q v+Q w-2*(A *ᵥ w) i)
      intro ε he hε
      let y := (1-ε) • w + ε • v
      have ymem : y∈S := by
        apply mem
        · intro j
          change 0  ≤  (1-ε)*w j + ε*v j
          have hv : 0 ≤ v j := by by_cases h : j=i <;> simp [v,h]
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr hε) (hw.1.1 j)) (mul_nonneg he.le hv)
        · change (∑ j, ((1-ε)*w j+ε*v j))=1
          rw [sum_add_distrib,←mul_sum,←mul_sum,hw.2]
          simp [v,Pi.single_apply]
      have minim := hmin ymem
      change Q w  ≤  y ⬝ᵥ (A *ᵥ y) at minim
      simp only [y,Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, cross] at minim
      change Q w  ≤  (1-ε)*((1-ε)*Q w+ε*(Pi.single i 1 ⬝ᵥ (A *ᵥ w))) +
        ε*((1-ε)*(A *ᵥ w) i+ε*Q v) at minim
      rw [single_one_dotProduct] at minim
      nlinarith only [minim]
    linarith
  have per (i : V) (_ : i ∈ univ) : w i*Q w  ≤  w i*(A *ᵥ w) i :=
    mul_le_mul_of_nonneg_left (lower i) (hw.1.1 i)
  have sumEq : (∑ i,w i*Q w) = ∑ i,w i*(A *ᵥ w) i := by rw [←sum_mul,hw.2,one_mul]; rfl
  refine ⟨w,hw.1.1,hw.2,?_,hmin (mem hx hxsum)⟩
  intro i hi
  exact (mul_left_cancel₀ hi.ne' ((sum_eq_sum_iff_of_le per).mp sumEq i (mem_univ i))).symm

end Erdos617

-- ===== Erdos617.LocalCliqueEnergy.lean =====


section

/-!
The local clique quadratic inequality below is Theorem 2.2 of
[Localization of the Caro–Wei bound and its applications to bipartiteness](https://arxiv.org/abs/2609.00210).
We use its uniform-weight specialization to count cliques in every color at once.
-/

namespace Erdos617

open Finset SimpleGraph Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Maximum order of a clique containing a prescribed vertex. -/
noncomputable def pointClique (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (univ.filter fun C : Finset V => v ∈ C ∧ G.IsClique (C : Set V)).sup card

theorem exists_pointClique (G : SimpleGraph V) (v : V) :
    ∃ C : Finset V, v∈C ∧ G.IsNClique (pointClique G v) C := by
  classical
  let P := univ.filter fun C : Finset V => v∈C ∧ G.IsClique (C : Set V)
  have hn : P.Nonempty := ⟨{v},by simp [P]⟩
  obtain ⟨C,hC,eq⟩ := exists_mem_eq_sup P hn card
  exact ⟨C,(mem_filter.mp hC).2.1,(mem_filter.mp hC).2.2,eq.symm⟩

theorem card_le_pointClique (G : SimpleGraph V) (C : Finset V) (h : G.IsClique (C : Set V))
    (v : V) (hv : v∈C) : C.card  ≤  pointClique G v := by
  classical
  exact le_sup (f:=card) (mem_filter.mpr ⟨mem_univ _,hv,h⟩)

/-- The local clique energy bound on a probability vector. -/
theorem local_clique_energy (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ)
    (hcap : ∀ C : Finset V, G.IsClique (C : Set V) → ∀ v ∈ C, C.card  ≤  c v)
    (w : V → ℝ) (hw : ∀ v, 0  ≤  w v) (hs : ∑ v,w v=1) :
    2  ≤  (G.indepNum : ℝ)*(∑ v,w v*(((c v : ℝ)+1)*w v + ∑ u ∈ G.neighborFinset v, w u)) := by
  let A : Matrix V V ℝ := fun i j => (if i=j then (c i : ℝ)+1 else 0)+(if G.Adj i j then 1 else 0)
  have symm : Aᵀ=A := by
    ext i j
    change (if j=i then (c j : ℝ)+1 else 0)+(if G.Adj j i then 1 else 0)=_
    by_cases e : i=j
    · subst j; rfl
    · simp [A,e,Ne.symm e,G.adj_comm]
  have row (x : V → ℝ) (i : V) : (A *ᵥ x) i = ((c i : ℝ)+1)*x i+∑ j∈G.neighborFinset i,x j := by
    change ∑ j, (((if i=j then (c i : ℝ)+1 else 0)+(if G.Adj i j then 1 else 0))*x j)=_
    simp_rw [add_mul,ite_mul,zero_mul,one_mul]
    rw [sum_add_distrib,G.neighborFinset_eq_filter,sum_filter]
    simp [add_mul]
  obtain ⟨x,hx,hsum,heq,hle⟩ := simplex_energy_equilibrium A symm w hw hs
  have bound := equilibrium_local_clique_bound G c hcap x hx hsum (x ⬝ᵥ (A *ᵥ x))
    (fun i hi => (row x i).symm.trans (heq i hi))
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa only [dotProduct,row] using hle

/-- A uniform-weight bound using the sizes of cliques through individual vertices. -/
theorem card_square_le_local_clique_energy (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ)
    (hcap : ∀ C : Finset V, G.IsClique (C : Set V) → ∀ v ∈ C, C.card  ≤  c v) :
    2*(Fintype.card V)^2  ≤  G.indepNum*((∑ v,G.degree v)+Fintype.card V+(∑ v,c v)) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  let N : ℝ := Fintype.card V
  have hp : 0<N := by dsimp [N]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have sumW : (∑ _v : V, (1/N : ℝ))=1 := by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    change N*(1/N)=1
    field_simp
  have b := local_clique_energy G c hcap (fun _ => 1/N) (fun _ => by positivity) sumW
  have per (v : V) : 1/N*(((c v : ℝ)+1)*(1/N)+∑ _u∈G.neighborFinset v, (1/N:ℝ)) =
      ((G.degree v:ℝ)+1+c v)/N^2 := by
    simp only [sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree]
    field_simp
    ring
  simp_rw [per] at b
  simp_rw [div_eq_mul_inv] at b
  rw [←sum_mul, sum_add_distrib,sum_add_distrib] at b
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at b
  rw [←mul_assoc, ←div_eq_mul_inv] at b
  have le := (le_div_iff₀ (sq_pos_of_pos hp)).mp b
  dsimp only [N] at le
  exact_mod_cast le

end Erdos617

-- ===== Erdos617.Turan.lean =====


section

namespace Erdos617

open SimpleGraph
open scoped BigOperators

/-- Every `r`-coloring on more than `(r - 1)^2` vertices has `r` vertices
on whose edges a color is missing. -/
theorem missing_color_on_r_vertices (r : ℕ) (hr : 2  ≤  r)
    {V : Type*} [Fintype V] [DecidableEq V] (hV : (r - 1)^2 < Fintype.card V)
    (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k := by
  classical
  obtain ⟨a, rfl⟩ : ∃ a, r = a + 2 := ⟨r - 2, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 :=
    ⟨Fintype.card V - 1, by omega⟩
  let E := (⊤ : SimpleGraph V).edgeFinset
  let G (k : Fin (a + 2)) : SimpleGraph V := fromEdgeSet {e | coloring e ≠ k}
  by_contra h
  have hfree (k : Fin (a + 2)) : (G k).CliqueFree (a + 2) := by
    intro S hS
    exact h ⟨S, k, hS.2, fun _ hu _ hv huv ↦ (hS.1 hu hv huv).1⟩
  have hlimit (k : Fin (a + 2)) :
      E.card  ≤  (E.filter fun e ↦ coloring e = k).card + turanNumber (m + 1) (a + 1) := by
    have hfilter : E.filter (fun e ↦ coloring e ≠ k) = (G k).edgeFinset := by
      ext e
      induction e using Sym2.inductionOn with
      | _ u v =>
        simp [E, G, Finset.mem_filter, mem_edgeFinset, and_comm]
    have hcard := Finset.card_filter_add_card_filter_not (s := E) (fun e ↦ coloring e = k)
    rw [hfilter] at hcard
    have hbound := cliqueFree_card_edgeFinset_le (hfree k)
    rw [hm] at hbound
    rw [← hcard]
    apply Nat.add_le_add_left
    convert! hbound using 1
    congr 2
    apply Subsingleton.elim
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ ↦ hlimit k)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_card_fiberwise_eq_card_filter, Finset.mem_univ, Finset.filter_true]
    at hsum
  have hE : E.card = (m + 1).choose 2 := by
    rw [← hm, ← card_edgeFinset_top_eq_card_choose_two]
  rw [hE] at hsum
  have ht := mul_turanNumber_le (n := m + 1) (r := a + 1)
  simp only [Nat.add_sub_cancel] at ht
  have he : (m + 1) * m = (m + 1).choose 2 * 2 := by
    simpa using Nat.add_one_mul_choose_eq m 1
  have hsmall : (a + 1) * (m + 1).choose 2  ≤  (a + 2) * turanNumber (m + 1) (a + 1) := by
    nlinarith only [hsum]
  have hscaled := Nat.mul_le_mul_left (2 * (a + 1)) hsmall
  have hupper := Nat.mul_le_mul_left (a + 2) ht
  have hbad : (m + 1) * (m + 1)  ≤  (m + 1) * (a + 1)^2 := by
    nlinarith only [hscaled, hupper, congrArg (fun t ↦ (a + 1)^2 * t) he]
  have := Nat.le_of_mul_le_mul_left hbad (Nat.succ_pos m)
  rw [hm, show a + 2 - 1 = a + 1 by omega] at hV
  omega

end Erdos617

-- ===== Erdos617.RankBasic.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*}

/-- Maximum cardinality of an independent subset of a finite vertex set. -/
noncomputable def rankOn (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical
  exact (S.powerset.filter fun I : Finset V => G.IsIndepSet (I : Set V)).sup card

theorem exists_max_indep (G : SimpleGraph V) (S : Finset V) :
    ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ I.card = rankOn G S := by
  classical
  let F := S.powerset.filter fun I : Finset V => G.IsIndepSet (I : Set V)
  have he : G.IsIndepSet ((∅ : Finset V) : Set V) := by
    rw [coe_empty]
    exact Set.pairwise_empty _
  have hF : F.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), he⟩⟩
  obtain ⟨I, hI, hcard⟩ := exists_mem_eq_sup F hF card
  obtain ⟨hIS, hind⟩ := mem_filter.mp hI
  exact ⟨I, mem_powerset.mp hIS, hind, hcard.symm⟩

theorem card_le_rankOn (G : SimpleGraph V) {I A : Finset V} (hI : I ⊆ A)
    (hi : G.IsIndepSet (I : Set V)) : I.card  ≤  rankOn G A := by
  classical
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr hI, hi⟩)

theorem rankOn_mono (G : SimpleGraph V) {A B : Finset V} (h : A ⊆ B) :
    rankOn G A  ≤  rankOn G B := by
  obtain ⟨I, hIA, hi, hcard⟩ := exists_max_indep G A
  rw [← hcard]
  exact card_le_rankOn G (hIA.trans h) hi

theorem rankOn_le_card (G : SimpleGraph V) (S : Finset V) : rankOn G S  ≤  S.card := by
  obtain ⟨I, hI, _, hcard⟩ := exists_max_indep G S
  rw [← hcard]
  exact card_le_card hI

@[simp] theorem rankOn_empty (G : SimpleGraph V) : rankOn G ∅ = 0 := by
  simpa using rankOn_le_card G ∅

@[simp] theorem rankOn_singleton (G : SimpleGraph V) (x : V) : rankOn G {x} = 1 := by
  have hi : G.IsIndepSet (({x} : Finset V) : Set V) := by
    rw [coe_singleton]
    exact Set.pairwise_singleton _ _
  have lower := card_le_rankOn G (show ({x} : Finset V) ⊆ {x} from Subset.rfl) hi
  have upper := rankOn_le_card G {x}
  simp only [card_singleton] at lower upper
  omega

theorem rankOn_pos (G : SimpleGraph V) {S : Finset V} (hs : S.Nonempty) :
    0 < rankOn G S := by
  obtain ⟨x, hx⟩ := hs
  have h := rankOn_mono G (singleton_subset_iff.mpr hx)
  rw [rankOn_singleton] at h
  omega

variable [DecidableEq V]

theorem rankOn_union_le (G : SimpleGraph V) (A B : Finset V) :
    rankOn G (A ∪ B)  ≤  rankOn G A + rankOn G B := by
  obtain ⟨I, hI, hi, hcard⟩ := exists_max_indep G (A ∪ B)
  rw [← hcard]
  have ha := card_le_rankOn G (inter_subset_right (s₁ := I) (s₂ := A))
    (hi.mono (inter_subset_left (s₁ := I) (s₂ := A)))
  have hb : I \ A ⊆ B := by
    intro x hx
    obtain ⟨hxI, hxA⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (hI hxI)).resolve_left hxA
  have hc := card_le_rankOn G hb (hi.mono sdiff_subset)
  have := card_inter_add_card_sdiff I A
  omega

theorem rankOn_biUnion_le (G : SimpleGraph V) (P : Finset (Finset V)) :
    rankOn G (P.biUnion id)  ≤  ∑ A ∈ P, rankOn G A := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert A P ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (rankOn_union_le G _ _).trans (Nat.add_le_add_left ih _)

/-- A nonempty set is inseparable if splitting it into two nonempty parts
strictly increases the sum of their independence ranks. -/
structure RankInseparable (G : SimpleGraph V) (S : Finset V) : Prop where
  nonempty : S.Nonempty
  lt_of_partition : ∀ {A B : Finset V}, A.Nonempty → B.Nonempty → Disjoint A B →
    A ∪ B = S → rankOn G S < rankOn G A + rankOn G B

theorem RankInseparable.rank_pos {G : SimpleGraph V} {S : Finset V}
    (h : RankInseparable G S) : 0 < rankOn G S := rankOn_pos G h.nonempty

theorem RankInseparable.rank_erase {G : SimpleGraph V} {S : Finset V}
    (h : RankInseparable G S) {v : V} (hv : v ∈ S) (hcard : 1 < S.card) :
    rankOn G (S.erase v) = rankOn G S := by
  have hc := card_erase_add_one hv
  have he : (S.erase v).Nonempty := card_pos.mp (by omega)
  have hu : ({v} : Finset V) ∪ S.erase v = S := by simpa using insert_erase hv
  have hh := h.lt_of_partition (singleton_nonempty v) he (by simp) hu
  rw [rankOn_singleton] at hh
  exact le_antisymm (rankOn_mono G (erase_subset _ _)) (by omega)

theorem exists_rank_partition (G : SimpleGraph V) (S : Finset V) :
    ∃ P : Finset (Finset V), P.biUnion id = S ∧ (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ A ∈ P, RankInseparable G A) ∧ ∑ A ∈ P, rankOn G A = rankOn G S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hne : S.Nonempty
    · by_cases hin : RankInseparable G S
      · exact ⟨{S}, by simp, by simp, by simpa using hin, by simp⟩
      · have hsplit : ¬ ∀ {A B : Finset V}, A.Nonempty → B.Nonempty → Disjoint A B →
            A ∪ B = S → rankOn G S < rankOn G A + rankOn G B :=
          fun h => hin ⟨hne, h⟩
        push Not at hsplit
        obtain ⟨A, B, ha, hb, hd, hu, hge⟩ := hsplit
        subst S
        have smaller {X Y : Finset V} (hy : Y.Nonempty) (hxy : Disjoint X Y) :
            X ⊂ X ∪ Y := by
          obtain ⟨y, hy⟩ := hy
          exact (ssubset_iff_of_subset subset_union_left).mpr
            ⟨y, mem_union_right _ hy, fun hx => disjoint_left.mp hxy hx hy⟩
        obtain ⟨P, hP, hdP, hiP, hsP⟩ := ih A (smaller hb hd)
        obtain ⟨Q, hQ, hdQ, hiQ, hsQ⟩ := ih B (by simpa [union_comm] using smaller ha hd.symm)
        have cross {X Y : Finset V} (hx : X ∈ P) (hy : Y ∈ Q) : Disjoint X Y :=
          hd.mono (biUnion_subset.mp hP.le X hx) (biUnion_subset.mp hQ.le Y hy)
        have hpq : Disjoint P Q := by
          refine disjoint_left.mpr fun X hx hy => ?_
          obtain ⟨x, hxX⟩ := (hiP X hx).nonempty
          exact disjoint_left.mp (cross hx hy) hxX hxX
        refine ⟨P ∪ Q, by rw [union_biUnion, hP, hQ], ?_, ?_, ?_⟩
        · rw [coe_union]
          exact hdP.union hdQ fun _ hx _ hy _ => cross hx hy
        · intro X hx
          exact (mem_union.mp hx).elim (hiP X) (hiQ X)
        · rw [sum_union hpq, hsP, hsQ]
          exact le_antisymm hge (rankOn_union_le G A B)
    · rw [not_nonempty_iff_eq_empty.mp hne]
      exact ⟨∅, by simp, by simp, by simp, by simp⟩

def IsBlocker (G : SimpleGraph V) (A H : Finset V) : Prop :=
  H ⊆ A ∧ ∀ I ⊆ A, G.IsIndepSet (I : Set V) → I.card = rankOn G A → (I ∩ H).Nonempty

theorem exists_blocker_card (G : SimpleGraph V) {A : Finset V} (hA : A.Nonempty) :
    ∃ k : ℕ, ∃ H : Finset V, H.card = k ∧ IsBlocker G A H := by
  refine ⟨A.card, A, rfl, Subset.rfl, fun I hI _ hi => ?_⟩
  rw [inter_eq_left.mpr hI]
  exact card_pos.mp (hi ▸ rankOn_pos G hA)

/-- Least cardinality of a subset hitting every maximum independent subset.
The empty vertex set has blocker size zero by convention. -/
noncomputable def blockerSize (G : SimpleGraph V) (A : Finset V) : ℕ := by
  classical
  exact if hA : A.Nonempty then Nat.find (exists_blocker_card G hA) else 0

theorem exists_min_blocker (G : SimpleGraph V) {A : Finset V} (hA : A.Nonempty) :
    ∃ H ⊆ A, H.card = blockerSize G A ∧
      ∀ I ⊆ A, G.IsIndepSet (I : Set V) → I.card = rankOn G A → (I ∩ H).Nonempty := by
  classical
  rw [blockerSize, dif_pos hA]
  obtain ⟨H, hh, hsub, hhit⟩ := Nat.find_spec (exists_blocker_card G hA)
  exact ⟨H, hsub, hh, hhit⟩

theorem blockerSize_pos (G : SimpleGraph V) {A : Finset V} (hA : A.Nonempty) :
    0 < blockerSize G A := by
  obtain ⟨H, _, hcard, hh⟩ := exists_min_blocker G hA
  rw [← hcard]
  obtain ⟨I, hI, hi, hr⟩ := exists_max_indep G A
  obtain ⟨x, hx⟩ := hh I hI hi hr
  exact card_pos.mpr ⟨x, (mem_inter.mp hx).2⟩

theorem exists_max_indep_disjoint_of_card_lt (G : SimpleGraph V) {A H : Finset V}
    (hHA : H ⊆ A) (hlt : H.card < blockerSize G A) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = rankOn G A ∧ Disjoint I H := by
  classical
  by_cases hA : A.Nonempty
  · rw [blockerSize, dif_pos hA] at hlt
    by_contra! hn
    have hh : IsBlocker G A H := by
      refine ⟨hHA, fun I hI hi hr => ?_⟩
      by_contra he
      exact hn I hI hi hr (Finset.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp he))
    exact (Nat.not_le_of_lt hlt) (Nat.find_min' (exists_blocker_card G hA) ⟨H, rfl, hh⟩)
  · simp [blockerSize, hA] at hlt

end Erdos617

-- ===== Erdos617.BlockAccount.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- Number of graph edges induced by a finite vertex set. -/
def blockEdges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (G.induce (S : Set V)).edgeFinset.card

omit [DecidableEq V] in
theorem block_degree_sum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ x ∈ S, (S.filter (G.Adj x)).card = 2 * blockEdges G S := by
  let H := G.induce (S : Set V)
  have count (x : S) : H.degree x = (S.filter (G.Adj x.val)).card := by
    have he : (H.neighborFinset x).map (Function.Embedding.subtype (· ∈ S)) =
        S.filter (G.Adj x.val) := by
      ext v
      constructor
      · intro hv
        obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
        exact mem_filter.mpr ⟨y.prop, (H.mem_neighborFinset x y).mp hy⟩
      · intro hv
        obtain ⟨hvS, hadj⟩ := mem_filter.mp hv
        exact mem_map.mpr ⟨⟨v, hvS⟩, (H.mem_neighborFinset _ _).mpr hadj, rfl⟩
    simpa only [card_map, card_neighborFinset_eq_degree] using congrArg Finset.card he
  calc
    _ = ∑ x : S, (S.filter (G.Adj x.val)).card :=
      sum_subtype S (fun _ => Iff.rfl) _
    _ = ∑ x : S, H.degree x := sum_congr rfl fun x _ => (count x).symm
    _ = _ := H.sum_degrees_eq_twice_card_edges

omit [DecidableEq V] in
theorem blockEdges_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    blockEdges G univ = G.edgeFinset.card := by
  have hs := block_degree_sum G (univ : Finset V)
  have hd (x : V) : (univ.filter (G.Adj x)).card = G.degree x := by
    rw [← G.card_neighborFinset_eq_degree x]
    congr 1
    ext z
    simp [mem_neighborFinset]
  simp_rw [hd] at hs
  rw [G.sum_degrees_eq_twice_card_edges] at hs
  omega

private theorem filter_union_card {B T : Finset V} (hd : Disjoint B T)
    (p : V → Prop) [DecidablePred p] :
    ((B ∪ T).filter p).card = (B.filter p).card + (T.filter p).card := by
  rw [filter_union, card_union_of_disjoint (hd.mono (filter_subset ..) (filter_subset ..))]

theorem blockEdges_union (G : SimpleGraph V) [DecidableRel G.Adj]
    {A T : Finset V} (hd : Disjoint A T) :
    blockEdges G (A ∪ T) = blockEdges G A + (∑ x ∈ A, (T.filter (G.Adj x)).card) +
      blockEdges G T := by
  have hs := block_degree_sum G (A ∪ T)
  simp_rw [filter_union_card hd] at hs
  rw [sum_union hd, sum_add_distrib, sum_add_distrib, block_degree_sum, block_degree_sum] at hs
  have hcross : (∑ z ∈ T, (A.filter (G.Adj z)).card) = ∑ x ∈ A, (T.filter (G.Adj x)).card := by
    calc
      _ = ∑ x ∈ A, (T.filter fun z => G.Adj z x).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      _ = _ := sum_congr rfl fun x _ => congrArg Finset.card (filter_congr fun z _ => G.adj_comm z x)
  omega

private theorem degree_sum_on_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hAB : A ⊆ B) :
    ∑ x ∈ A, (B.filter (G.Adj x)).card  ≤  blockEdges G B + blockEdges G A := by
  let T := B \ A
  have hd : Disjoint A T := Finset.disjoint_left.mpr fun _ hx ht => (Finset.mem_sdiff.mp ht).2 hx
  have he : A ∪ T = B := union_sdiff_of_subset hAB
  have hs := blockEdges_union G hd
  rw [← he]
  simp_rw [filter_union_card hd, sum_add_distrib, block_degree_sum]
  omega

private theorem blockEdges_add_compl (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    blockEdges G B + blockEdges Gᶜ B = B.card.choose 2 := by
  let H := G.induce (B : Set V)
  let K := Gᶜ.induce (B : Set V)
  have hcompl (x y : B) : K.Adj x y ↔ x ≠ y ∧ ¬ H.Adj x y :=
    and_congr (not_congr Subtype.val_inj) Iff.rfl
  have he : H.edgeFinset ∪ K.edgeFinset = (⊤ : SimpleGraph B).edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      by_cases h : H.Adj x y
      · simp [mem_edgeFinset, hcompl, h, h.ne]
      · simp [mem_edgeFinset, hcompl, h]
  have hd : Disjoint H.edgeFinset K.edgeFinset := by
    apply Finset.disjoint_left.mpr
    intro e
    induction e using Sym2.inductionOn with
    | _ x y => exact fun hx hy => ((hcompl x y).mp (mem_edgeFinset.mp hy)).2 (mem_edgeFinset.mp hx)
  change H.edgeFinset.card + K.edgeFinset.card = _
  rw [← card_union_of_disjoint hd, he, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_coe]

/-- Closed-neighborhood elimination at minimum degree. The cost is the number of
missing pairs in the block plus the sum of its degrees above the pivot's degree. -/
theorem block_account_with_subsets (G : SimpleGraph V) [DecidableRel G.Adj] (B T : Finset V)
    (hdis : Disjoint B T) (hmin : ∀ x ∈ B, B.card  ≤  ((B ∪ T).filter (G.Adj x)).card + 1) :
    ∃ cost : ℕ, blockEdges G (B ∪ T) = B.card.choose 2 + cost + blockEdges G T ∧
      blockEdges Gᶜ B  ≤  cost ∧
      (∀ x ∈ B, (T.filter (G.Adj x)).card  ≤  cost) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬G.Adj x y →
        (T.filter (G.Adj x)).card + (T.filter (G.Adj y)).card  ≤  cost+1) ∧
      ∀ A ⊆ B, (∑ x ∈ A, (T.filter (G.Adj x)).card)  ≤  cost+A.card.choose 2 := by
  classical
  let out (x : V) := (T.filter (G.Adj x)).card
  let holes (x : V) := (B.filter (Gᶜ.Adj x)).card
  let extra (x : V) := out x - holes x
  have split (x : V) (hx : x ∈ B) : holes x + extra x = out x := by
    have hd := hmin x hx
    rw [filter_union_card hdis] at hd
    have parts : B.filter (G.Adj x) ∪ B.filter (Gᶜ.Adj x) = B.erase x := by
      ext y
      by_cases h : G.Adj x y
      · simp [h, h.ne, h.ne.symm]
      · simp [h, ne_comm, and_comm]
    have dis : Disjoint (B.filter (G.Adj x)) (B.filter (Gᶜ.Adj x)) :=
      disjoint_left.mpr fun _ h j => (mem_filter.mp j).2.2 (mem_filter.mp h).2
    have hc := congrArg Finset.card parts
    rw [card_union_of_disjoint dis, card_erase_of_mem hx] at hc
    have hn := card_pos.mpr ⟨x, hx⟩
    dsimp [holes, extra, out]
    omega
  let E := ∑ x ∈ B, extra x
  let H := blockEdges Gᶜ B
  have bound {A : Finset V} (hAB : A ⊆ B) :
      (∑ x ∈ A, out x)  ≤  H + E + blockEdges Gᶜ A := by
    calc
      _ = ∑ x ∈ A, (holes x + extra x) := sum_congr rfl fun x hx => (split x (hAB hx)).symm
      _ = (∑ x ∈ A, holes x) + (∑ x ∈ A, extra x) := sum_add_distrib
      _  ≤  (H + blockEdges Gᶜ A) + E :=
        Nat.add_le_add (degree_sum_on_subset Gᶜ hAB) (sum_le_sum_of_subset hAB)
      _ = _ := by omega
  have hsum : (∑ x ∈ B, out x) = 2*H + E := calc
    _ = ∑ x ∈ B, (holes x + extra x) := sum_congr rfl fun x hx => (split x hx).symm
    _ = _ := by rw [sum_add_distrib, show (∑ x ∈ B, holes x) = 2*H from block_degree_sum Gᶜ B]
  have cap (A : Finset V) : blockEdges Gᶜ A  ≤  A.card.choose 2 := by
    simpa [blockEdges] using (Gᶜ.induce (A : Set V)).card_edgeFinset_le_card_choose_two
  refine ⟨H+E, ?_, Nat.le_add_right _ _, ?_, ?_, fun A ha => (bound ha).trans (Nat.add_le_add_left (cap A) _)⟩
  · have hc := blockEdges_add_compl G B
    rw [blockEdges_union G hdis]
    change blockEdges G B + (∑ x ∈ B, out x) + blockEdges G T = _
    change blockEdges G B + H = _ at hc
    omega
  · intro x hx
    have he := bound (singleton_subset_iff.mpr hx)
    have hc := cap {x}
    simp at hc he
    change out x  ≤  _
    omega
  · intro x hx y hy hxy _
    have he := bound (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
    have hc := cap {x,y}
    simp [hxy] at he hc
    change out x + out y  ≤  _
    omega

/-- The single- and two-vertex closed-neighborhood cost bounds. -/
theorem block_account (G : SimpleGraph V) [DecidableRel G.Adj] (B T : Finset V)
    (hdis : Disjoint B T) (hmin : ∀ x ∈ B, B.card  ≤  ((B ∪ T).filter (G.Adj x)).card + 1) :
    ∃ cost : ℕ, blockEdges G (B ∪ T) = B.card.choose 2 + cost + blockEdges G T ∧
      blockEdges Gᶜ B  ≤  cost ∧
      (∀ x ∈ B, (T.filter (G.Adj x)).card  ≤  cost) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬G.Adj x y →
        (T.filter (G.Adj x)).card + (T.filter (G.Adj y)).card  ≤  cost+1) := by
  obtain ⟨d,eq,holes,one,two,_⟩ := block_account_with_subsets G B T hdis hmin
  exact ⟨d,eq,holes,one,two⟩

end Erdos617

-- ===== Erdos617.RankEdges.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- Graph edges with both endpoints in the given finite set, using the ambient vertex type. -/
def inducedEdgeSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  S.sym2.filter (· ∈ G.edgeSet)

omit [DecidableEq V] in
@[simp] theorem mem_inducedEdgeSet (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {x y : V} : s(x,y) ∈ inducedEdgeSet G S ↔ x ∈ S ∧ y ∈ S ∧ G.Adj x y := by
  simp [inducedEdgeSet, and_assoc]

omit [DecidableEq V] in
theorem card_inducedEdgeSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (inducedEdgeSet G S).card = blockEdges G S := by
  let H := G.induce (S : Set V)
  let f := Function.Embedding.subtype (· ∈ S)
  have he : H.edgeFinset.map f.sym2Map = inducedEdgeSet G S := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      constructor
      · intro h
        obtain ⟨z, hz, hmap⟩ := mem_map.mp h
        induction z using Sym2.inductionOn with
        | _ x y =>
          change s(x.val,y.val) = s(a,b) at hmap
          rw [← hmap]
          exact (mem_inducedEdgeSet G).mpr ⟨x.prop, y.prop, mem_edgeFinset.mp hz⟩
      · intro h
        obtain ⟨ha, hb, hab⟩ := (mem_inducedEdgeSet G).mp h
        exact mem_map.mpr ⟨s(⟨a,ha⟩, ⟨b,hb⟩), mem_edgeFinset.mpr hab, rfl⟩
  simpa [blockEdges, H] using (congrArg Finset.card he).symm

theorem boundary_edge_count (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (hu : P.biUnion id ⊆ S)
    (hd : (↑P : Set (Finset V)).PairwiseDisjoint id) :
    (inducedEdgeSet G S \ P.biUnion (inducedEdgeSet G)).card +
      (∑ A ∈ P, blockEdges G A) = blockEdges G S := by
  have hsub : P.biUnion (inducedEdgeSet G) ⊆ inducedEdgeSet G S := by
    intro e he
    obtain ⟨A, hA, hea⟩ := mem_biUnion.mp he
    have hAS : A ⊆ S := fun _ hx => hu (mem_biUnion.mpr ⟨A,hA,hx⟩)
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hx, hy, ha⟩ := (mem_inducedEdgeSet G).mp hea
      exact (mem_inducedEdgeSet G).mpr ⟨hAS hx, hAS hy, ha⟩
  have dis : (↑P : Set (Finset V)).PairwiseDisjoint (inducedEdgeSet G) := by
    intro A ha B hb hne
    apply Finset.disjoint_left.mpr
    intro e he hf
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact Finset.disjoint_left.mp (hd ha hb hne) ((mem_inducedEdgeSet G).mp he).1
        ((mem_inducedEdgeSet G).mp hf).1
  have hE := Finset.card_sdiff_of_subset hsub
  have hle := Finset.card_le_card hsub
  rw [Finset.card_biUnion dis] at hE hle
  simp_rw [card_inducedEdgeSet] at hE hle
  omega

end Erdos617

-- ===== Erdos617.RankAugment.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {S A : Finset V} {G : SimpleGraph V}

/-- An additive decomposition would result if there were no edge across this cut. -/
private theorem crossing_edge_of_inseparable (h : RankInseparable G S) {A B : Finset V}
    (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B) (hu : A ∪ B = S) :
    ∃ x ∈ A, ∃ y ∈ B, G.Adj x y := by
  classical
  by_contra! hn
  obtain ⟨I, hIA, hi, hIcard⟩ := exists_max_indep G A
  obtain ⟨J, hJB, hj, hJcard⟩ := exists_max_indep G B
  have hIJ : G.IsIndepSet (I ∪ J : Finset V) := by
    intro x hx y hy hxy e
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hi hx hy hxy e
    · exact hn x (hIA hx) y (hJB hy) e
    · exact hn y (hIA hy) x (hJB hx) e.symm
    · exact hj hx hy hxy e
  have hl := card_le_rankOn G (hu ▸ Finset.union_subset_union hIA hJB) hIJ
  rw [card_union_of_disjoint (hd.mono hIA hJB), hIcard, hJcard] at hl
  exact (h.lt_of_partition ha hb hd hu).not_ge hl

/-- A rank-inseparable set of maximum degree at most D has order at most Dα+1.
Every proper residual set has a vertex incident to an edge leaving it. -/
theorem exists_degree_ge_of_inseparable [DecidableRel G.Adj] (h : RankInseparable G S)
    (d : ℕ) (hbig : (d-1)*rankOn G S + 1 < S.card) (hd : 1  ≤  d) :
    ∃ v ∈ S, d  ≤  (S.filter (G.Adj v)).card := by
  classical
  by_contra! hdeg
  let D := d-1
  have cover (R : Finset V) (hR : R ⊂ S) :
      ∃ I ⊆ R, G.IsIndepSet I ∧ R.card  ≤  D*I.card := by
    induction R using Finset.strongInductionOn with
    | _ R ih =>
      by_cases hr : R.Nonempty
      · obtain ⟨x, hx, y, hy, hxy⟩ := crossing_edge_of_inseparable h hr
          (sdiff_nonempty.mpr (not_subset.mpr (by
            obtain ⟨y, hy, hnot⟩ := Finset.exists_of_ssubset hR
            exact ⟨y, hy, hnot⟩)))
          disjoint_sdiff (union_sdiff_of_subset hR.le)
        have hlt : (R.filter (G.Adj x)).card < (S.filter (G.Adj x)).card := by
          apply card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset_filter _ hR.le, ?_⟩
          intro he
          have hyS : y ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨(mem_sdiff.mp hy).1, hxy⟩
          exact (mem_sdiff.mp hy).2 (mem_filter.mp (he ▸ hyS)).1
        let N := insert x (R.filter (G.Adj x))
        have hNR : N ⊆ R := insert_subset hx (filter_subset ..)
        have hN : N.card  ≤  D := by
          have he := hdeg x (hR.le hx)
          have hc : N.card = (R.filter (G.Adj x)).card+1 := by simp [N]
          dsimp [D]
          omega
        let T := R \ N
        have hTR : T ⊂ R := sdiff_ssubset hNR ⟨x, mem_insert_self ..⟩
        obtain ⟨I, hIT, hi, hcount⟩ := ih T hTR (hTR.trans hR)
        have hIR : I ⊆ R := hIT.trans sdiff_subset
        have hxI : x ∉ I := fun hxi => (mem_sdiff.mp (hIT hxi)).2 (mem_insert_self ..)
        refine ⟨insert x I, insert_subset hx hIR, independent_insert_of_nonadjacent G hi x ?_, ?_⟩
        · intro z hz hzx
          exact (mem_sdiff.mp (hIT hz)).2 (mem_insert_of_mem (mem_filter.mpr ⟨hIR hz,hzx⟩))
        · have he : T.card+N.card = R.card := Finset.card_sdiff_add_card_eq_card hNR
          rw [card_insert_of_notMem hxI, Nat.mul_succ]
          omega
      · rw [not_nonempty_iff_eq_empty.mp hr]
        exact ⟨∅, Subset.rfl, by simp [IsIndepSet], by simp⟩
  obtain ⟨v, hv⟩ := h.nonempty
  obtain ⟨I, hI, hi, hc⟩ := cover (S.erase v) (erase_ssubset hv)
  have hbound := Nat.mul_le_mul_left D (card_le_rankOn G (hI.trans (erase_subset ..)) hi)
  have := card_erase_add_one hv
  change D*rankOn G S + 1 < S.card at hbig
  omega

omit [DecidableEq V] in
private theorem rankOn_congr_local (G K : SimpleGraph V) (A : Finset V)
    (h : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y ↔ K.Adj x y) : rankOn G A = rankOn K A := by
  apply Nat.le_antisymm
  · obtain ⟨I, hIA, hi, he⟩ := exists_max_indep G A
    exact he ▸ card_le_rankOn K hIA
      (fun x hx y hy hxy hK => hi hx hy hxy ((h x (hIA hx) y (hIA hy)).mpr hK))
  · obtain ⟨I, hIA, hi, he⟩ := exists_max_indep K A
    exact he ▸ card_le_rankOn G hIA
      (fun x hx y hy hxy hG => hi hx hy hxy ((h x (hIA hx) y (hIA hy)).mp hG))

/-- Attach a vertex to a smallest set meeting all maximum independent sets of A.
This preserves both the independence number and strictness on every partition. -/
theorem augment_inseparable_on [DecidableRel G.Adj] (ha : RankInseparable G A) (v : V)
    (hv : v ∉ A) :
    ∃ K : SimpleGraph V, ∃ _ : DecidableRel K.Adj, RankInseparable K (insert v A) ∧
      rankOn K (insert v A) = rankOn G A ∧
      blockEdges K (insert v A) = blockEdges G A + blockerSize G A ∧
      (∀ x ∈ A, ∀ y ∈ A, K.Adj x y ↔ G.Adj x y) := by
  classical
  obtain ⟨H, hHA, hsize, hit⟩ := exists_min_blocker G ha.nonempty
  let K : SimpleGraph V := {
    Adj := fun x y => (x ∈ A ∧ y ∈ A ∧ G.Adj x y) ∨ (x = v ∧ y ∈ H) ∨ (y = v ∧ x ∈ H)
    symm := by
      constructor
      intro x y h
      rcases h with h | h | h
      · exact Or.inl ⟨h.2.1,h.1,h.2.2.symm⟩
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    loopless := by
      constructor
      intro x h
      rcases h with h | ⟨rfl,h⟩ | ⟨rfl,h⟩
      · exact h.2.2.ne rfl
      · exact hv (hHA h)
      · exact hv (hHA h) }
  let instK : DecidableRel K.Adj := Classical.decRel _
  have same {x y : V} (hx : x ∈ A) (hy : y ∈ A) : G.Adj x y ↔ K.Adj x y := by
    constructor
    · exact fun e => Or.inl ⟨hx,hy,e⟩
    · rintro (e | ⟨rfl,_⟩ | ⟨rfl,_⟩)
      · exact e.2.2
      · exact (hv hx).elim
      · exact (hv hy).elim
  have rlocal {B : Finset V} (hB : B ⊆ A) : rankOn G B = rankOn K B :=
    rankOn_congr_local G K B fun _ hx _ hy => same (hB hx) (hB hy)
  have spoke {y : V} (hy : y ∈ A) : K.Adj v y ↔ y ∈ H := by simp [K,hv,ne_of_mem_of_not_mem hy hv]
  have rankeq : rankOn K (insert v A) = rankOn G A := by
    apply le_antisymm _ ((rlocal Subset.rfl).trans_le (rankOn_mono K (subset_insert v A)))
    obtain ⟨I, hIS, hi, hI⟩ := exists_max_indep K (insert v A)
    rw [← hI]
    by_cases hvi : v ∈ I
    · have hIA : I.erase v ⊆ A := fun _ hz =>
        (mem_insert.mp (hIS (mem_of_mem_erase hz))).resolve_left (mem_erase.mp hz).1
      have hsub := hi.mono (show (↑(I.erase v) : Set V) ⊆ ↑I from erase_subset ..)
      have hg : G.IsIndepSet (I.erase v) := fun _ hx _ hy hxy e =>
        hsub hx hy hxy ((same (hIA hx) (hIA hy)).mp e)
      have hc := card_le_rankOn G hIA hg
      have hne : (I.erase v).card ≠ rankOn G A := by
        intro he
        obtain ⟨y,hy⟩ := hit (I.erase v) hIA hg he
        obtain ⟨hyI,hyH⟩ := mem_inter.mp hy
        exact hi hvi (mem_of_mem_erase hyI) (mem_erase.mp hyI).1.symm ((spoke (hHA hyH)).mpr hyH)
      have := card_erase_add_one hvi
      omega
    · have hIA : I ⊆ A := fun z hz => (mem_insert.mp (hIS hz)).resolve_left (fun e => hvi (e ▸ hz))
      exact (card_le_rankOn K hIA hi).trans_eq (rlocal Subset.rfl).symm
  refine ⟨K, instK, ⟨⟨v,mem_insert_self ..⟩, ?_⟩, rankeq, ?_, fun _ hx _ hy => (same hx hy).symm⟩
  · intro X Y hx hy dis cov
    let X' := X ∩ A
    let Y' := Y ∩ A
    have hcover : X' ∪ Y' = A := by
      ext z
      have hz := congrArg (fun B : Finset V => z ∈ B) cov
      simp only [mem_union, mem_insert] at hz
      simp only [X',Y',mem_union,mem_inter]
      tauto
    have hdis : Disjoint X' Y' := dis.mono inter_subset_left inter_subset_left
    have hX := (rlocal (show X' ⊆ A from inter_subset_right)).trans_le
      (rankOn_mono K (show X' ⊆ X from inter_subset_left))
    have hY := (rlocal (show Y' ⊆ A from inter_subset_right)).trans_le
      (rankOn_mono K (show Y' ⊆ Y from inter_subset_left))
    rw [rankeq]
    by_cases hXne : X'.Nonempty
    · by_cases hYne : Y'.Nonempty
      · exact (ha.lt_of_partition hXne hYne hdis hcover).trans_le (Nat.add_le_add hX hY)
      · have he : X' = A := by simpa [not_nonempty_iff_eq_empty.mp hYne] using hcover
        obtain ⟨y,hyY⟩ := hy
        have hp := card_le_rankOn K (singleton_subset_iff.mpr hyY)
          (show K.IsIndepSet ({y} : Finset V) by simp [IsIndepSet])
        rw [card_singleton] at hp
        rw [he] at hX
        omega
    · have he : Y' = A := by simpa [not_nonempty_iff_eq_empty.mp hXne] using hcover
      obtain ⟨x,hxX⟩ := hx
      have hp := card_le_rankOn K (singleton_subset_iff.mpr hxX)
        (show K.IsIndepSet ({x} : Finset V) by simp [IsIndepSet])
      rw [card_singleton] at hp
      rw [he] at hY
      omega
  · have hloc : blockEdges K A = blockEdges G A := by
      rw [← card_inducedEdgeSet K, ← card_inducedEdgeSet G]
      congr 1
      ext e
      induction e using Sym2.inductionOn with
      | _ x y =>
        simp only [mem_inducedEdgeSet]
        exact and_congr_right fun hx => and_congr_right fun hy => (same hx hy).symm
    have hf : A.filter (K.Adj v) = H := by
      ext y
      simp only [mem_filter]
      exact ⟨fun h => (spoke h.1).mp h.2, fun h => ⟨hHA h,(spoke (hHA h)).mpr h⟩⟩
    have hsing : blockEdges K {v} = 0 := by
      have hc := (K.induce (↑({v} : Finset V) : Set V)).card_edgeFinset_le_card_choose_two
      change blockEdges K {v}  ≤  (Fintype.card ({v} : Finset V)).choose 2 at hc
      simpa using hc
    rw [← singleton_union, blockEdges_union K (disjoint_singleton_left.mpr hv), hsing,
      sum_singleton, hf, hloc, hsize]
    omega

theorem augment_inseparable [DecidableRel G.Adj] (ha : RankInseparable G A) (v : V)
    (hv : v ∉ A) :
    ∃ K : SimpleGraph V, ∃ _ : DecidableRel K.Adj, RankInseparable K (insert v A) ∧
      rankOn K (insert v A) = rankOn G A ∧
      blockEdges K (insert v A) = blockEdges G A + blockerSize G A := by
  obtain ⟨K, hdec, hK, hr, he, _⟩ := augment_inseparable_on ha v hv
  exact ⟨K, hdec, hK, hr, he⟩

end Erdos617

-- ===== Erdos617.RankBoundary.lean =====


section

namespace Erdos617

open Finset

private noncomputable def incident {ι ε : Type*} (E : Finset ε)
    (touch : ε → ι → Prop) (J : Finset ι) : Finset ε := by
  classical
  exact E.filter fun e => ∃ i ∈ J, touch e i

private theorem mem_incident {ι ε : Type*} {E : Finset ε}
    {touch : ε → ι → Prop} {J : Finset ι} {e : ε} :
    e ∈ incident E touch J ↔ e ∈ E ∧ ∃ i ∈ J, touch e i := by
  classical
  simp [incident]

/-- If the total number of incident edges does not exceed the sum of
the capacities, some nonempty collection of parts can accommodate
every edge incident to that collection. -/
private theorem assign_incident {ι ε : Type*} [DecidableEq ι] [DecidableEq ε]
    (cap : ι → ℕ) (E : Finset ε) (touch : ε → ι → Prop) (P : Finset ι)
    (hp : P.Nonempty) (hbudget : (incident E touch P).card  ≤  ∑ i ∈ P, cap i) :
    ∃ J ⊆ P, J.Nonempty ∧
      ∃ f : incident E touch J → Σ _ : ι, ℕ, Function.Injective f ∧
        ∀ e, (f e).1 ∈ J ∧ touch e (f e).1 ∧ (f e).2 < cap (f e).1 := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    let W := incident E touch P
    let slots (e : W) : Finset (Σ _ : ι, ℕ) :=
      (P.filter (touch e)).sigma fun i => range (cap i)
    by_cases hh : ∀ B : Finset W, B.card  ≤  (B.biUnion slots).card
    · obtain ⟨f, hfinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' slots).mp hh
      refine ⟨P, Subset.rfl, hp, f, hfinj, fun e => ?_⟩
      obtain ⟨h1, h2⟩ := mem_sigma.mp (hf e)
      exact ⟨(mem_filter.mp h1).1, (mem_filter.mp h1).2, mem_range.mp h2⟩
    · obtain ⟨B, hB⟩ : ∃ B : Finset W, (B.biUnion slots).card < B.card := by
        simpa only [not_forall, not_le] using hh
      let M := P.filter fun i => ∃ e ∈ B, touch e i
      have hM : M ⊆ P := filter_subset .. 
      have hslots : B.biUnion slots = M.sigma (fun i => range (cap i)) := by
        ext ⟨i, k⟩
        simp only [slots, M, mem_biUnion, mem_sigma, mem_filter, mem_range]
        constructor
        · rintro ⟨e, he, ⟨hi, het⟩, hk⟩
          exact ⟨⟨hi, e, he, het⟩, hk⟩
        · rintro ⟨⟨hi, e, he, het⟩, hk⟩
          exact ⟨e, he, ⟨hi, het⟩, hk⟩
      rw [hslots, card_sigma] at hB
      simp only [card_range] at hB
      have hbW : B.card  ≤  W.card := by simpa using (B.card_le_univ)
      let K := P \ M
      have hsum : (∑ i ∈ K, cap i) + ∑ i ∈ M, cap i = ∑ i ∈ P, cap i :=
        sum_sdiff hM
      have hBne : B.Nonempty := card_pos.mp (by omega)
      obtain ⟨e, he⟩ := hBne
      obtain ⟨i, hi, hit⟩ := (mem_filter.mp (show e.val ∈ incident E touch P from e.prop)).2
      have hKM : K ⊂ P := sdiff_ssubset hM ⟨i, mem_filter.mpr ⟨hi, e, he, hit⟩⟩
      have hKne : K.Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty, zero_add] at hsum
        change W.card  ≤  _ at hbudget
        omega
      have hEK : incident E touch K ⊆ W :=
        fun e he => by
          obtain ⟨he, i, hi, het⟩ := mem_filter.mp he
          exact mem_filter.mpr ⟨he, i, (mem_sdiff.mp hi).1, het⟩
      let B' := B.map (Function.Embedding.subtype (· ∈ W))
      have hB' : B' ⊆ W := by
        intro e he
        obtain ⟨b, _, rfl⟩ := mem_map.mp he
        exact b.prop
      have hd : Disjoint (incident E touch K) B' := by
        apply Finset.disjoint_left.mpr
        intro e h1 h2
        obtain ⟨b, hb, rfl⟩ := mem_map.mp h2
        obtain ⟨_, i, hi, ht⟩ := mem_filter.mp h1
        exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, b, hb, ht⟩)
      have hcnt := card_le_card (union_subset hEK hB')
      rw [card_union_of_disjoint hd, show B'.card = B.card from card_map ..] at hcnt
      have hb : (incident E touch K).card  ≤  ∑ i ∈ K, cap i := by
        change W.card  ≤  _ at hbudget
        omega
      obtain ⟨J, hJK, hJ, f, hf, ht⟩ := ih K hKM hKne hb
      exact ⟨J, hJK.trans hKM.subset, hJ, f, hf, ht⟩

/-- A capacitated assignment supplies one forbidden endpoint per boundary edge. -/
private theorem forbid_incident {V : Type*} [DecidableEq V] (cap : Finset V → ℕ)
    (E : Finset (Sym2 V)) (P : Finset (Finset V)) (hP : P.Nonempty)
    (hb : E.card  ≤  ∑ A ∈ P, cap A) :
    ∃ J ⊆ P, J.Nonempty ∧ ∃ D : Finset V → Finset V,
      (∀ A, D A ⊆ A ∧ (D A).card  ≤  cap A) ∧
      ∀ e ∈ E, (∃ A ∈ J, ∃ x ∈ A, x ∈ e) → ∃ A ∈ J, ∃ x ∈ D A, x ∈ e := by
  classical
  let touch (e : Sym2 V) (A : Finset V) := ∃ x ∈ A, x ∈ e
  have hle : (incident E touch P).card  ≤  E.card := card_le_card fun _ h => (mem_incident.mp h).1
  obtain ⟨J, hJP, hJ, f, hinj, hf⟩ := assign_incident cap E touch P hP (hle.trans hb)
  let W := incident E touch J
  choose x hx hxedge using fun e : W => (hf e).2.1
  let own (A : Finset V) := (univ : Finset W).filter fun e => (f e).1 = A
  let D (A : Finset V) := (own A).image x
  refine ⟨J, hJP, hJ, D, ?_, ?_⟩
  · intro A
    have ho (e : W) (he : e ∈ own A) : (f e).1 = A := (mem_filter.mp he).2
    refine ⟨?_, card_image_le.trans ?_⟩
    · intro z hz
      obtain ⟨e, he, rfl⟩ := mem_image.mp hz
      simpa [ho e he] using hx e
    · have hcount : (own A).card  ≤  (range (cap A)).card := by
        apply card_le_card_of_injOn (fun e : W => (f e).2)
        · intro e he
          exact mem_range.mpr (by simpa [ho e he] using (hf e).2.2)
        · intro e he e' he' heq
          apply hinj
          exact Sigma.ext ((ho e he).trans (ho e' he').symm) (heq_of_eq heq)
      simpa using hcount
  · intro e he ht
    let w : W := ⟨e, mem_incident.mpr ⟨he, ht⟩⟩
    exact ⟨(f w).1, (hf w).1, x w, mem_image.mpr ⟨w, by simp [own], rfl⟩, hxedge w⟩

open SimpleGraph

/-- Rank inseparability forces more boundary edges than the total capacities
given by the minimum blockers of the parts after deleting one vertex. -/
theorem rank_boundary {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : RankInseparable G S) {v : V} (hv : v ∈ S)
    (P : Finset (Finset V)) (hP : P.Nonempty) (hu : P.biUnion id = S.erase v)
    (hd : (P : Set (Finset V)).PairwiseDisjoint id)
    (hi : ∀ A ∈ P, RankInseparable G A)
    (_hs : ∑ A ∈ P, rankOn G A = rankOn G (S.erase v)) :
    (∑ A ∈ P, blockEdges G A) + (∑ A ∈ P, blockerSize G A) + 1  ≤ 
      blockEdges G S + P.card := by
  classical
  let cap (A : Finset V) := blockerSize G A - 1
  let E := inducedEdgeSet G S \ P.biUnion (inducedEdgeSet G)
  have hcover : P.biUnion id ⊆ S := hu ▸ erase_subset v S
  have hcap : (∑ A ∈ P, cap A) + P.card = ∑ A ∈ P, blockerSize G A := by
    calc
      _ = ∑ A ∈ P, (cap A + 1) := by simp [sum_add_distrib]
      _ = _ := sum_congr rfl fun A hA => by
        have h := blockerSize_pos G (hi A hA).nonempty
        dsimp [cap]
        omega
  have he := boundary_edge_count G S P hcover hd
  change E.card + _ = _ at he
  by_contra! hsmall
  have hbudget : E.card  ≤  ∑ A ∈ P, cap A := by omega
  obtain ⟨J, hJP, hJ, D, hD, hforbid⟩ := forbid_incident cap E P hP hbudget
  let U := J.biUnion id
  have hAS {A : Finset V} (hA : A ∈ J) : A ⊆ U :=
    fun _ h => mem_biUnion.mpr ⟨A, hA, h⟩
  have hU : U ⊆ S.erase v := by
    intro x hx
    obtain ⟨A, hA, ha⟩ := mem_biUnion.mp hx
    exact hu ▸ (mem_biUnion.mpr ⟨A, hJP hA, ha⟩)
  have hUS : U ⊆ S := hU.trans (erase_subset ..)
  have hUn : U.Nonempty := by
    obtain ⟨A, hA⟩ := hJ
    exact (hi A (hJP hA)).nonempty.mono (hAS hA)
  have hTn : (S \ U).Nonempty := ⟨v, mem_sdiff.mpr ⟨hv, fun h => notMem_erase v S (hU h)⟩⟩
  have hdistinct {A B : Finset V} (hA : A ∈ P) (hB : B ∈ P) {z : V}
      (ha : z ∈ A) (hb : z ∈ B) : A = B := by
    by_contra hh
    exact Finset.disjoint_left.mp (hd hA hB hh) ha hb
  have hchoices (A : Finset V) : ∃ M : Finset V, A ∈ J →
      M ⊆ A ∧ G.IsIndepSet (M : Set V) ∧ M.card = rankOn G A ∧ Disjoint M (D A) := by
    by_cases hA : A ∈ J
    · have hpos := blockerSize_pos G (hi A (hJP hA)).nonempty
      have hbound := (hD A).2
      dsimp [cap] at hbound
      obtain ⟨M, hM⟩ := exists_max_indep_disjoint_of_card_lt G (hD A).1 (by omega)
      exact ⟨M, fun _ => hM⟩
    · exact ⟨∅, fun h => (hA h).elim⟩
  choose M hM using hchoices
  obtain ⟨Y, hYT, hYind, hYcard⟩ := exists_max_indep G (S \ U)
  let W := J.biUnion M ∪ Y
  have hMU : J.biUnion M ⊆ U := by
    intro z hz
    obtain ⟨A, hA, h⟩ := mem_biUnion.mp hz
    exact hAS hA ((hM A hA).1 h)
  have hWS : W ⊆ S := union_subset (hMU.trans hUS) (hYT.trans sdiff_subset)
  have hlocal {A : Finset V} (hA : A ∈ J) {z : V} (hz : z ∈ W) (ha : z ∈ A) : z ∈ M A := by
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨B, hB, hz⟩ := mem_biUnion.mp hz
      have heq := hdistinct (hJP hB) (hJP hA) ((hM B hB).1 hz) ha
      exact heq ▸ hz
    · exact ((mem_sdiff.mp (hYT hz)).2 (hAS hA ha)).elim
  have havoid {A : Finset V} (hA : A ∈ J) {z : V} (hz : z ∈ W) (ha : z ∈ D A) : False :=
    Finset.disjoint_left.mp (hM A hA).2.2.2 (hlocal hA hz ((hD A).1 ha)) ha
  have hcross {x y : V} (hx : x ∈ W) (hy : y ∈ W) (hadj : G.Adj x y)
      {A : Finset V} (hA : A ∈ J) (hxa : x ∈ A) : False := by
    by_cases hinner : s(x,y) ∈ P.biUnion (inducedEdgeSet G)
    · obtain ⟨B, hB, hxy⟩ := mem_biUnion.mp hinner
      obtain ⟨hxB, hyB, _⟩ := (mem_inducedEdgeSet G).mp hxy
      have hab := hdistinct hB (hJP hA) hxB hxa
      exact (hM A hA).2.1 (hlocal hA hx hxa) (hlocal hA hy (hab ▸ hyB)) hadj.ne hadj
    · have heE : s(x,y) ∈ E := mem_sdiff.mpr
        ⟨(mem_inducedEdgeSet G).mpr ⟨hWS hx, hWS hy, hadj⟩, hinner⟩
      obtain ⟨B, hB, z, hzD, hze⟩ := hforbid _ heE ⟨A, hA, x, hxa, by simp⟩
      rcases Sym2.mem_iff'.mp hze with rfl | rfl
      · exact havoid hB hx hzD
      · exact havoid hB hy hzD
  have hWind : G.IsIndepSet (W : Set V) := by
    intro x hx y hy hne hadj
    rcases mem_union.mp hx with hx' | hx'
    · obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx'
      exact hcross hx hy hadj hA ((hM A hA).1 hxA)
    · rcases mem_union.mp hy with hy' | hy'
      · obtain ⟨A, hA, hyA⟩ := mem_biUnion.mp hy'
        exact hcross hy hx hadj.symm hA ((hM A hA).1 hyA)
      · exact hYind hx' hy' hne hadj
  have hdM : (J : Set (Finset V)).PairwiseDisjoint M :=
    fun A ha B hb hab => (hd (hJP ha) (hJP hb) hab).mono (hM A ha).1 (hM B hb).1
  have hdY : Disjoint (J.biUnion M) Y := disjoint_sdiff.mono hMU hYT
  have hcard : W.card = (∑ A ∈ J, rankOn G A) + rankOn G (S \ U) := by
    rw [show W = J.biUnion M ∪ Y from rfl, card_union_of_disjoint hdY, card_biUnion hdM, hYcard]
    exact congrArg (· + rankOn G (S \ U)) (sum_congr rfl fun A hA => (hM A hA).2.2.1)
  have hbound := card_le_rankOn G hWS hWind
  have hsum := rankOn_biUnion_le G J
  change rankOn G U  ≤  _ at hsum
  have hstrict := hS.lt_of_partition hUn hTn disjoint_sdiff (union_sdiff_of_subset hUS)
  omega

end Erdos617

-- ===== Erdos617.RankDensity.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

theorem blockEdges_erase_add (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) (hv : v ∈ S) :
    blockEdges G (S.erase v) + (S.filter (G.Adj v)).card = blockEdges G S := by
  have hd : Disjoint ({v} : Finset V) (S.erase v) := by simp
  have he := blockEdges_union G hd
  have hsingle : blockEdges G {v} = 0 := by
    have h := (G.induce (↑({v} : Finset V) : Set V)).card_edgeFinset_le_card_choose_two
    change blockEdges G {v}  ≤  (Fintype.card ({v} : Finset V)).choose 2 at h
    simpa using h
  simpa [hsingle, filter_erase, erase_eq_of_notMem, insert_erase hv, Nat.add_comm] using he.symm

theorem strict_part_card {R : Finset V} {P : Finset (Finset V)}
    (hu : P.biUnion id = R) (hd : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hne : ∀ A ∈ P, A.Nonempty) (hm : P.card ≠ 1) (A : Finset V) (hA : A ∈ P) :
    A.card < R.card := by
  have sub (B : Finset V) (hB : B ∈ P) : B ⊆ R :=
    (biUnion_subset.mp hu.le) B hB
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨sub A hA, ?_⟩
  rintro rfl
  apply hm
  suffices P = {A} by simp [this]
  ext B
  simp only [mem_singleton]
  refine ⟨?_, fun he => he ▸ hA⟩
  intro hB
  by_contra hBA
  obtain ⟨z,hz⟩ := hne B hB
  exact disjoint_left.mp (hd hB hA hBA) hz (sub B hB hz)

/-- Every inseparable part satisfies each linear supporting inequality of the
refined Turán bound. This is the graph case of the edge estimate in
[Didin, Theorem 3](https://zenodo.org/records/22831382). -/
theorem rank_density (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (h : RankInseparable G S) (d : ℕ) :
    d*S.card  ≤  blockEdges G S + (d.choose 2+1)*rankOn G S + (d-1) := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing G S d with
  | h n ih =>
    subst n
    induction d with
    | zero => simp
    | succ d lower =>
      have hp : 1  ≤  rankOn G S := h.rank_pos
      by_cases small : S.card  ≤  1
      · have he : (d+1)*S.card  ≤  d+1 := by simpa using Nat.mul_le_mul_left (d+1) small
        have ha : 1  ≤  ((d+1).choose 2+1)*rankOn G S := Nat.mul_pos (by omega) hp
        omega
      by_cases hbig : d*rankOn G S + 1 < S.card
      · obtain ⟨v, hv, hvdeg⟩ := exists_degree_ge_of_inseparable h (d+1) (by simpa using hbig) (by omega)
        have hcard := card_erase_add_one hv
        have hrank := h.rank_erase hv (by omega)
        obtain ⟨P, hu, hd, hi, hs⟩ := exists_rank_partition G (S.erase v)
        have hP : P.Nonempty := by
          by_contra! he
          have : S.erase v = ∅ := by simpa [he] using hu.symm
          rw [this, card_empty] at hcard
          omega
        -- With one part, deleting the vertex pays for the entire step.
        by_cases one : P.card = 1
        · obtain ⟨A, rfl⟩ := card_eq_one.mp one
          have hA : A = S.erase v := by simpa using hu
          subst A
          have hc := ih (S.erase v).card (by omega) G (S.erase v) (hi _ (mem_singleton_self _)) (d+1) rfl
          rw [hrank] at hc
          have hstep := blockEdges_erase_add G S v hv
          have hnstep := congrArg ((d+1) * ·) hcard
          rw [Nat.mul_add, Nat.mul_one] at hnstep
          omega
        -- With several parts, adjoin the deleted vertex to each of them.
        -- The Hall boundary estimate pays for these edges across all parts.
        · have per (A : Finset V) (hA : A ∈ P) :
              (d+1)*(A.card+1)  ≤  blockEdges G A + blockerSize G A +
                ((d+1).choose 2+1)*rankOn G A + d := by
            have hAR : A ⊆ S.erase v := (biUnion_subset.mp hu.le) A hA
            have hva : v ∉ A := fun h => notMem_erase v S (hAR h)
            have hlt := strict_part_card hu hd (fun B hB => (hi B hB).nonempty) one A hA
            obtain ⟨K, hKdec, hK, hr, he⟩ := augment_inseparable (hi A hA) v hva
            have hm := card_insert_of_notMem hva
            have hh := ih (insert v A).card (by omega) K (insert v A) hK (d+1) rfl
            simpa only [hm, hr, he, Nat.add_sub_cancel] using hh
          have combined := sum_le_sum per
          have hparts := card_biUnion hd
          simp only [id_eq, hu] at hparts
          simp only [Nat.mul_add, Nat.mul_one, sum_add_distrib, ← mul_sum, sum_const,
            nsmul_eq_mul] at combined
          have hcut := rank_boundary G h hv P hP hu hd hi hs
          rw [hs, hrank] at combined
          rw [← hparts] at combined
          have hnstep := congrArg ((d+1) * ·) hcard
          rw [Nat.mul_add, Nat.mul_one] at hnstep
          simp only [Nat.cast_id] at combined
          omega
      · -- At small order, the inequality for the preceding slope is stronger.
        have hpos : 0 < d := by
          by_contra! he
          have hd : d=0 := by omega
          simp [hd] at hbig
          omega
        have step := lower
        rw [Nat.choose_succ_succ' d 1, Nat.choose_one_right]
        have hc : (d + d.choose 2 + 1)*rankOn G S =
          (d.choose 2+1)*rankOn G S + d*rankOn G S := by ring
        rw [hc, Nat.succ_mul, Nat.add_sub_cancel]
        omega

/-- Summing the bound across disjoint inseparable parts retains the contribution
from the number of parts. -/
theorem rank_partition_density (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset (Finset V)) (hd : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hi : ∀ A ∈ P, RankInseparable G A) (d : ℕ) :
    d*(P.biUnion id).card  ≤  blockEdges G (P.biUnion id) +
      (d.choose 2+1)*(∑ A ∈ P, rankOn G A) + (d-1)*P.card := by
  have hs := sum_le_sum fun A hA => rank_density G A (hi A hA) d
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id] at hs
  have he := boundary_edge_count G (P.biUnion id) P (Subset.rfl) hd
  rw [card_biUnion hd, Nat.mul_comm (d-1)]
  simp only [id_eq]
  omega

end Erdos617

-- ===== Erdos617.BlockSizes.lean =====


section

namespace Erdos617

private lemma succ_choose_two (v : ℕ) : (v+1).choose 2 = v.choose 2 + v := by
  rw [Nat.choose_succ_succ]
  simp [Nat.add_comm]

private lemma twice_choose_two_bs (v : ℕ) : 2 * v.choose 2 + v = v*v := by
  induction v with
  | zero => decide
  | succ v ih =>
    rw [succ_choose_two]
    nlinarith only [ih]

/-- Excess above the affine lower bound for the number of pairs in a block. -/
def blockGap (t v : ℕ) := v.choose 2 + (t+1).choose 2 - t*v

lemma blockGap_spec (t v : ℕ) :
    t*v + blockGap t v = v.choose 2 + (t+1).choose 2 ∧ t  ≤  v + blockGap t v := by
  have h : t*v  ≤  v.choose 2 + (t+1).choose 2 ∧
      t*v+t  ≤  v.choose 2 + (t+1).choose 2 + v := by
    rw [succ_choose_two]
    rcases lt_trichotomy v t with h | rfl | h
    · obtain ⟨k, rfl⟩ : ∃ k, t = v+k+1 := ⟨t-v-1, by omega⟩
      constructor <;> nlinarith only [twice_choose_two_bs v, twice_choose_two_bs (v+k+1),
        Nat.zero_le (k*k), Nat.zero_le k]
    · constructor <;> nlinarith only [twice_choose_two_bs v]
    · obtain ⟨k, rfl⟩ : ∃ k, v = t+k+1 := ⟨v-t-1, by omega⟩
      constructor <;> nlinarith only [twice_choose_two_bs t, twice_choose_two_bs (t+k+1),
        Nat.zero_le (k*k), Nat.zero_le k]
  unfold blockGap
  omega

private lemma blockGap_sum (b : List ℕ) (t : ℕ) :
    t*b.sum + (b.map (blockGap t)).sum =
      (b.map (fun v => v.choose 2)).sum + b.length * (t+1).choose 2 := by
  induction b with
  | nil => simp
  | cons v b ih =>
    simp only [List.sum_cons, List.map_cons, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    have := (blockGap_spec t v).1
    omega

private lemma block_choose_sum_eq (b : List ℕ) {a t d : ℕ} (hd : a = b.length + d)
    (hsum : b.sum = t*a+1) :
    (b.map (fun v => v.choose 2)).sum =
      a*t.choose 2 + t + d*(t+1).choose 2 + (b.map (blockGap t)).sum := by
  have hc := blockGap_sum b t
  rw [hsum] at hc
  have hcenter : a*(t+1).choose 2 + a*t.choose 2 = t*(t*a) := by
    rw [succ_choose_two]
    nlinarith only [congrArg (a * ·) (twice_choose_two_bs t)]
  have hparts := congrArg (· * (t+1).choose 2) hd
  nlinarith only [hc, hcenter, hparts]

/-- The total block gaps, edge costs, and the shortfall in the number of
blocks all fit into the excess edge budget. -/
theorem total_block_gap_bound (b : List ℕ) (a t C : ℕ) (ht : 2  ≤  t)
    (hlen : b.length  ≤  a) (hsum : b.sum = t*a+1)
    (hbudget : (b.map (fun v => v.choose 2)).sum + C  ≤  a*t.choose 2+t^2) :
    a + (b.map (blockGap t)).sum + C  ≤  b.length+t^2 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlen
  have hid := block_choose_sum_eq b hd hsum
  have hq : 1  ≤  (t+1).choose 2 := by rw [succ_choose_two]; omega
  have hb := Nat.mul_le_mul_left d hq
  rw [Nat.mul_one] at hb
  omega

/-- At order `t*a+1`, a partition using at most `a` blocks and a small
quadratic edge budget uses all `a` blocks. Every block is larger than
`C+1`, and at least one block is larger than `t`. -/
theorem block_sizes_of_small_budget (b : List ℕ) (a t C : ℕ) (_ht : 2  ≤  t)
    (hlen : b.length  ≤  a) (hsum : b.sum = t*a+1)
    (hbudget : (b.map (fun v => v.choose 2)).sum + C < a*t.choose 2 + 2*t - 1) :
    b.length = a ∧ (∃ v ∈ b, t < v) ∧ ∀ v ∈ b, C+1 < v := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlen
  have hid := block_choose_sum_eq b hd hsum
  have hfull : d = 0 := by
    by_contra hn
    have hb : t  ≤  (t+1).choose 2 := by rw [succ_choose_two]; omega
    have hbig := Nat.mul_le_mul_right ((t+1).choose 2) (show 1  ≤  d by omega)
    rw [Nat.one_mul] at hbig
    omega
  have hlen' : b.length = a := by omega
  refine ⟨hlen', ?_, ?_⟩
  · by_contra! h
    have lim (l : List ℕ) (hl : ∀ v ∈ l, v  ≤  t) : l.sum  ≤  t*l.length := by
      induction l with
      | nil => simp
      | cons v l ih =>
        have hv := hl v (by simp)
        have htail := ih (fun u hu => hl u (by simp [hu]))
        simp only [List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
        omega
    have := lim b h
    rw [hlen', hsum] at this
    omega
  · intro v hv
    have hmem : blockGap t v ∈ b.map (blockGap t) := List.mem_map_of_mem hv
    have hs := List.le_sum_of_mem hmem
    have hv' := (blockGap_spec t v).2
    omega

end Erdos617

-- ===== Erdos617.BlockTransversal.lean =====


section

namespace Erdos617

open SimpleGraph Finset

/-- One block of an ordered partition and the cost of edges to later blocks. -/
structure TransversalBlock (V : Type*) where
  vertices : Finset V
  pivot : V
  cost : ℕ

variable {V : Type*} [DecidableEq V]

/-- The union of the blocks in a list. -/
def blockVertices : List (TransversalBlock V) → Finset V
  | [] => ∅
  | b :: bs => b.vertices ∪ blockVertices bs

/-- Earlier pivots have no later neighbors. Each other choice in a block
forbids at most the stated number of vertices in later blocks. -/
def BlockTransversalValid (G : SimpleGraph V) [DecidableRel G.Adj] :
    List (TransversalBlock V) → Prop
  | [] => True
  | b :: bs =>
      Disjoint b.vertices (blockVertices bs) ∧ b.pivot ∈ b.vertices ∧
      (∀ z ∈ blockVertices bs, ¬ G.Adj b.pivot z) ∧
      (∀ x ∈ b.vertices, ((blockVertices bs).filter (G.Adj x)).card  ≤  b.cost) ∧
      (∀ x ∈ b.vertices, ∀ y ∈ b.vertices, x ≠ y → ¬ G.Adj x y →
        ((blockVertices bs).filter (G.Adj x)).card +
          ((blockVertices bs).filter (G.Adj y)).card  ≤  b.cost + 1) ∧
      BlockTransversalValid G bs

/-- The pivots of a valid list form an independent set. -/
theorem independent_pivots (G : SimpleGraph V) [DecidableRel G.Adj]
    (bs : List (TransversalBlock V)) (hv : BlockTransversalValid G bs) :
    ∃ I ⊆ blockVertices bs, G.IsNIndepSet bs.length I := by
  induction bs with
  | nil => exact ⟨∅, by simp, by simp [SimpleGraph.IsIndepSet], rfl⟩
  | cons b bs ih =>
    obtain ⟨hd, hpiv, hpout, _, _, htail⟩ := hv
    obtain ⟨I, hI, hind⟩ := ih htail
    have hpI : b.pivot ∉ I := fun h ↦ Finset.disjoint_left.mp hd hpiv (hI h)
    exact ⟨insert b.pivot I, insert_subset (mem_union_left _ hpiv)
      (fun z hz ↦ mem_union_right _ (hI hz)), independent_insert_of_nonadjacent G
        hind.isIndepSet b.pivot (fun z hz ↦ hpout z (hI hz)),
      by simp [card_insert_of_notMem hpI, hind.card_eq]⟩

private theorem choose_avoiding_blocks (G : SimpleGraph V) [DecidableRel G.Adj]
    (bs : List (TransversalBlock V)) (hv : BlockTransversalValid G bs) (F : Finset V)
    (hw : ∀ b ∈ bs, F.card + (bs.map TransversalBlock.cost).sum < b.vertices.card) :
    ∃ I ⊆ blockVertices bs, Disjoint I F ∧ G.IsNIndepSet bs.length I := by
  induction bs generalizing F with
  | nil => exact ⟨∅, by simp, by simp, by simp [SimpleGraph.IsIndepSet], rfl⟩
  | cons b bs ih =>
    obtain ⟨hd, _, _, hout, _, htail⟩ := hv
    have hbound := hw b List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at hbound
    obtain ⟨x, hx, hxf⟩ : ∃ x ∈ b.vertices, x ∉ F := by
      by_contra! hall
      have := card_le_card (show b.vertices ⊆ F from fun x h ↦ hall x h)
      omega
    let N := (blockVertices bs).filter (G.Adj x)
    have hcard := (card_union_le F N).trans (Nat.add_le_add_left (hout x hx) F.card)
    have hrest (c : TransversalBlock V) (hc : c ∈ bs) :
        (F ∪ N).card + (bs.map TransversalBlock.cost).sum < c.vertices.card := by
      have h := hw c (List.mem_cons_of_mem _ hc)
      simp only [List.map_cons, List.sum_cons] at h
      omega
    obtain ⟨I, hI, havoid, hind⟩ := ih htail (F ∪ N) hrest
    have hxI : x ∉ I := fun h ↦ Finset.disjoint_left.mp hd hx (hI h)
    refine ⟨insert x I, insert_subset (mem_union_left _ hx)
      (fun z hz ↦ mem_union_right _ (hI hz)), ?_, ?_, ?_⟩
    · exact Finset.disjoint_insert_left.mpr ⟨hxf, havoid.mono_right subset_union_left⟩
    · apply independent_insert_of_nonadjacent G hind.isIndepSet
      intro z hz h
      exact Finset.disjoint_left.mp havoid hz
        (mem_union_right _ (mem_filter.mpr ⟨hI hz, h⟩))
    · simp [card_insert_of_notMem hxI, hind.card_eq]

/-- If a block contains a nonadjacent pair, take both of its vertices,
earlier pivots, and one unblocked vertex from each later block. -/
theorem larger_independent_of_nonclique_block (G : SimpleGraph V) [DecidableRel G.Adj]
    (bs : List (TransversalBlock V)) (hv : BlockTransversalValid G bs)
    (hw : ∀ b ∈ bs, (bs.map TransversalBlock.cost).sum + 1 < b.vertices.card)
    (hbad : ∃ b ∈ bs, ¬ G.IsClique (b.vertices : Set V)) :
    ∃ I ⊆ blockVertices bs, G.IsNIndepSet (bs.length + 1) I := by
  induction bs with
  | nil => simp at hbad
  | cons b bs ih =>
    obtain ⟨hd, hpiv, hpout, _, htwo, htail⟩ := hv
    by_cases hcl : G.IsClique (b.vertices : Set V)
    · obtain ⟨bad, hmem, hnb⟩ := hbad
      have hmem' : bad ∈ bs := (List.mem_cons.mp hmem).resolve_left (fun h ↦ hnb (h ▸ hcl))
      have hrest (c : TransversalBlock V) (hc : c ∈ bs) :
          (bs.map TransversalBlock.cost).sum + 1 < c.vertices.card := by
        have h := hw c (List.mem_cons_of_mem _ hc)
        simp only [List.map_cons, List.sum_cons] at h
        omega
      obtain ⟨I, hI, hind⟩ := ih htail hrest ⟨bad, hmem', hnb⟩
      have hpI : b.pivot ∉ I := fun h ↦ Finset.disjoint_left.mp hd hpiv (hI h)
      refine ⟨insert b.pivot I, insert_subset (mem_union_left _ hpiv)
        (fun z hz ↦ mem_union_right _ (hI hz)), ?_, ?_⟩
      · exact independent_insert_of_nonadjacent G hind.isIndepSet b.pivot
          fun z hz ↦ hpout z (hI hz)
      · simp [card_insert_of_notMem hpI, hind.card_eq]
    · obtain ⟨x, hx, y, hy, hne, hxy⟩ :
          ∃ x ∈ b.vertices, ∃ y ∈ b.vertices, x ≠ y ∧ ¬ G.Adj x y := by
        by_contra! h
        exact hcl fun x hx y hy hne ↦ h x hx y hy hne
      let X := (blockVertices bs).filter (G.Adj x)
      let Y := (blockVertices bs).filter (G.Adj y)
      have hcard := (card_union_le X Y).trans (htwo x hx y hy hne hxy)
      have hrest (c : TransversalBlock V) (hc : c ∈ bs) :
          (X ∪ Y).card + (bs.map TransversalBlock.cost).sum < c.vertices.card := by
        have h := hw c (List.mem_cons_of_mem _ hc)
        simp only [List.map_cons, List.sum_cons] at h
        omega
      obtain ⟨I, hI, havoid, hind⟩ := choose_avoiding_blocks G bs htail (X ∪ Y) hrest
      have hxI : x ∉ I := fun h ↦ Finset.disjoint_left.mp hd hx (hI h)
      have hyI : y ∉ insert x I := by
        exact fun h ↦ (mem_insert.mp h).elim hne.symm
          (fun h ↦ Finset.disjoint_left.mp hd hy (hI h))
      have hxind := independent_insert_of_nonadjacent G hind.isIndepSet x (by
        intro z hz hadj
        exact Finset.disjoint_left.mp havoid hz
          (mem_union_left _ (mem_filter.mpr ⟨hI hz, hadj⟩)))
      refine ⟨insert y (insert x I), insert_subset (mem_union_left _ hy)
        (insert_subset (mem_union_left _ hx) (fun z hz ↦ mem_union_right _ (hI hz))), ?_, ?_⟩
      · apply independent_insert_of_nonadjacent G hxind
        intro z hz hadj
        rcases mem_insert.mp hz with rfl | hz
        · exact hxy hadj.symm
        · exact Finset.disjoint_left.mp havoid hz
            (mem_union_right _ (mem_filter.mpr ⟨hI hz, hadj⟩))
      · simp [card_insert_of_notMem hyI, card_insert_of_notMem hxI, hind.card_eq]

end Erdos617

-- ===== Erdos617.GreedyBlocks.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Each pivot has minimum degree in the remaining vertices, and its
closed neighborhood there is precisely its own block. -/
def GreedyBlockPivots : List (TransversalBlock V) → Prop
  | [] => True
  | b :: bs =>
    let R := b.vertices ∪ blockVertices bs
    b.vertices = insert b.pivot (R.filter (G.Adj b.pivot)) ∧
      (∀ x ∈ R, (R.filter (G.Adj b.pivot)).card  ≤  (R.filter (G.Adj x)).card) ∧
      GreedyBlockPivots bs

/-- Greedy elimination restricted to a finite set of vertices. -/
theorem exists_greedyBlocks_on (R : Finset V) :
    ∃ bs : List (TransversalBlock V), blockVertices bs = R ∧
      BlockTransversalValid G bs ∧
      (bs.map (fun b => b.vertices.card)).sum = R.card ∧
      (bs.map (fun b => b.vertices.card.choose 2)).sum + (bs.map (·.cost)).sum = blockEdges G R ∧
      (∀ b ∈ bs, blockEdges Gᶜ b.vertices  ≤  b.cost) ∧ GreedyBlockPivots G bs := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases hR : R.Nonempty
    · obtain ⟨p, hp, hmin⟩ := R.exists_min_image (fun v => (R.filter (G.Adj v)).card) hR
      let B := insert p (R.filter (G.Adj p))
      let T := R \ B
      have hBp : p ∈ B := mem_insert_self ..
      have hBR : B ⊆ R := insert_subset hp (filter_subset ..)
      have hd : Disjoint B T := disjoint_sdiff
      have hu : B ∪ T = R := union_sdiff_of_subset hBR
      have hcard : B.card = (R.filter (G.Adj p)).card + 1 := by simp [B]
      have hbound (x : V) (hx : x ∈ B) :
          B.card  ≤  ((B ∪ T).filter (G.Adj x)).card + 1 := by
        rw [hu, hcard]
        exact Nat.add_le_add_right (hmin x (hBR hx)) 1
      obtain ⟨cost, hcount, hholes, h1, h2⟩ := block_account G B T hd hbound
      obtain ⟨bs, hcover, hvalid, hsize, hedges, htHoles, hpiv⟩ :=
        ih T (sdiff_ssubset hBR ⟨p, hBp⟩)
      let b : TransversalBlock V := ⟨B, p, cost⟩
      refine ⟨b :: bs, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change B ∪ blockVertices bs = R
        rwa [hcover]
      · change Disjoint B (blockVertices bs) ∧ p ∈ B ∧ _ ∧ _ ∧ _ ∧ _
        rw [hcover]
        refine ⟨hd, hBp, ?_, h1, h2, hvalid⟩
        intro z hz haz
        exact (mem_sdiff.mp hz).2 (mem_insert_of_mem (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,haz⟩))
      · simp only [List.map_cons, List.sum_cons, b]
        rw [hsize, ← card_union_of_disjoint hd, hu]
      · simp only [List.map_cons, List.sum_cons, b]
        rw [hu] at hcount
        omega
      · intro b' hb'
        rcases List.mem_cons.mp hb' with rfl | h
        · exact hholes
        · exact htHoles b' h
      · change B = insert p ((B ∪ blockVertices bs).filter (G.Adj p)) ∧ _ ∧ _
        simp only [b, hcover, hu]
        exact ⟨rfl, hmin, hpiv⟩
    · rw [not_nonempty_iff_eq_empty.mp hR]
      have zero : blockEdges G ∅ = 0 := by
        have h := (G.induce (↑(∅ : Finset V) : Set V)).card_edgeFinset_le_card_choose_two
        change blockEdges G ∅  ≤  (Fintype.card (∅ : Finset V)).choose 2 at h
        simpa using h
      exact ⟨[], rfl, trivial, rfl, zero.symm, by simp, trivial⟩

/-- Successively taking the closed neighborhood of a minimum-degree vertex
partitions the graph and accounts for all of its edges. -/
theorem exists_greedyBlocks [Fintype V] :
    ∃ bs : List (TransversalBlock V), blockVertices bs = univ ∧
      BlockTransversalValid G bs ∧
      (bs.map (fun b => b.vertices.card)).sum = Fintype.card V ∧
      (bs.map (fun b => b.vertices.card.choose 2)).sum + (bs.map (·.cost)).sum =
        G.edgeFinset.card ∧
      (∀ b ∈ bs, blockEdges Gᶜ b.vertices  ≤  b.cost) ∧ GreedyBlockPivots G bs := by
  simpa only [Finset.card_univ, blockEdges_univ] using exists_greedyBlocks_on G univ

end Erdos617

-- ===== Erdos617.BlockEdgeBound.lean =====


section

namespace Erdos617

open SimpleGraph Finset

/-- With independence number at most `a` and clique number at most `t`,
a graph on `t*a+1` vertices has at least `a * t.choose 2 + 2*t - 1` edges.
This special case of Brouwer's refinement of Turán's theorem is proved here
by minimum-degree elimination. See [Bougard and Joret, §5](https://gjoret.be/papers/turan.pdf). -/
theorem edge_bound_of_clique_and_indep_caps {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a t : ℕ} (ht : 2  ≤  t)
    (hN : Fintype.card V = t*a+1) (hα : G.IndepSetFree (a+1)) (hω : G.CliqueFree (t+1)) :
    a*t.choose 2 + 2*t-1  ≤  G.edgeFinset.card := by
  by_contra! hsmall
  obtain ⟨bs, _, hvalid, hsize, hcost, _⟩ := exists_greedyBlocks G
  obtain ⟨I, _, hI⟩ := independent_pivots G bs hvalid
  have hlen : bs.length  ≤  a := by
    by_contra! h
    obtain ⟨S, hSI, hS⟩ := exists_subset_card_eq (s := I)
      (show a+1  ≤  I.card by rw [hI.card_eq]; omega)
    exact hα S ⟨hI.isIndepSet.mono hSI, hS⟩
  let sizes := bs.map (fun b => b.vertices.card)
  obtain ⟨hfull, ⟨v, hv, hvbig⟩, hlarge⟩ := block_sizes_of_small_budget
    sizes a t (bs.map TransversalBlock.cost).sum ht (by simpa [sizes] using hlen)
    (by simpa [sizes, hN] using hsize)
    (by simpa [sizes, List.map_map, Function.comp_def, hcost] using hsmall)
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
  have hbad : ¬ G.IsClique (b.vertices : Set V) := by
    intro hc
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (s := b.vertices) hvbig
    exact hω S ⟨hc.subset hS, hcard⟩
  obtain ⟨J, _, hJ⟩ := larger_independent_of_nonclique_block G bs hvalid
    (fun c hc => hlarge _ (List.mem_map_of_mem hc)) ⟨b, hb, hbad⟩
  have heq : bs.length = a := by simpa [sizes] using hfull
  exact hα J (heq ▸ hJ)

end Erdos617

-- ===== Erdos617.ColorGraph.lean =====


section

namespace Erdos617

open SimpleGraph

def colorGraph {V : Type*} {r : ℕ} (c : Sym2 V → Fin r) (k : Fin r) : SimpleGraph V where
  Adj x y := x ≠ y ∧ c s(x, y) = k
  symm.symm x y h := ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance {V : Type*} [DecidableEq V] {r : ℕ} (c : Sym2 V → Fin r) (k : Fin r) :
    DecidableRel (colorGraph c k).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ c s(x, y) = k))

@[simp] theorem colorGraph_adj {V : Type*} {r : ℕ} (c : Sym2 V → Fin r)
    (k : Fin r) (x y : V) : (colorGraph c k).Adj x y ↔ x ≠ y ∧ c s(x, y) = k := Iff.rfl

/-- The colors partition the edges incident to a vertex. -/
theorem sum_colorGraph_degree {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (c : Sym2 V → Fin r) (x : V) :
    ∑ k : Fin r, (colorGraph c k).degree x = Fintype.card V - 1 := by
  let U := Finset.univ.erase x
  have hfilter (k : Fin r) : (colorGraph c k).neighborFinset x =
      U.filter fun y ↦ c s(x,y) = k := by
    ext y
    simp [U, mem_neighborFinset, ne_comm]
  simp_rw [degree, hfilter, Finset.sum_card_fiberwise_eq_card_filter]
  simp [U]


variable {V : Type*} {r : ℕ}

/-- Every (r+1)-vertex subset spans an edge in every color. -/
abbrev Balanced (c : Sym2 V → Fin r) : Prop :=
  ∀ S : Finset V, S.card = r + 1 → ∀ k, ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ c s(u,v) = k

theorem balanced_of_no_witness (c : Sym2 V → Fin r)
    (h : ¬ ∃ (S : Finset V) (k : Fin r), S.card = r + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c s(u,v) ≠ k) : Balanced c := by
  intro S hS k
  by_contra hn
  exact h ⟨S, k, hS, fun u hu v hv huv he => hn ⟨u, hu, v, hv, huv, he⟩⟩

/-- An outside vertex has at most one spoke of color k to a k-colored r-clique.
The other r−1 colors must all be represented among the spokes. -/
theorem exterior_clique_neighbor_count (c : Sym2 V → Fin r) (balanced : Balanced c)
    (k : Fin r) (C : Finset V) (hC : (colorGraph c k).IsNClique r C)
    (x : V) (hx : x ∉ C) :
    (C.filter fun v => c s(x,v) = k).card  ≤  1 := by
  classical
  let other := C.filter fun v => c s(x,v) ≠ k
  have hcard : (insert x C).card = r + 1 := by rw [Finset.card_insert_of_notMem hx, hC.card_eq]
  have hcover : Finset.univ.erase k ⊆ other.image (fun v => c s(x,v)) := by
    intro l hl
    have hlk := (Finset.mem_erase.mp hl).1
    obtain ⟨u, hu, v, hv, huv, hcol⟩ := balanced (insert x C) hcard l
    have spoke (z : V) (hz : z ∈ C) (e : c s(x,z) = l) :
        l ∈ other.image (fun v => c s(x,v)) :=
      Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, e ▸ hlk⟩, e⟩
    rcases Finset.mem_insert.mp hu with hux | huC
    · rcases Finset.mem_insert.mp hv with hvx | hvC
      · exact (huv (hux.trans hvx.symm)).elim
      · exact spoke v hvC (hux ▸ hcol)
    · rcases Finset.mem_insert.mp hv with hvx | hvC
      · apply spoke u huC
        rw [Sym2.eq_swap, ← hvx]
        exact hcol
      · exact (hlk (hcol.symm.trans (hC.isClique huC hvC huv).2)).elim
  have hcount := (Finset.card_le_card hcover).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin] at hcount
  have hsum := C.card_filter_add_card_filter_not (fun v => c s(x,v) = k)
  rw [hC.card_eq] at hsum
  change r - 1  ≤  (C.filter fun v => c s(x,v) ≠ k).card at hcount
  change (C.filter fun v => c s(x,v) = k).card + (C.filter fun v => c s(x,v) ≠ k).card = r at hsum
  omega

theorem exterior_clique_neighbor_unique (c : Sym2 V → Fin r) (balanced : Balanced c)
    (k : Fin r) (C : Finset V) (hC : (colorGraph c k).IsNClique r C)
    (x : V) (hx : x ∉ C) {a b : V} (ha : a ∈ C) (hb : b ∈ C)
    (hxa : (colorGraph c k).Adj x a) (hxb : (colorGraph c k).Adj x b) : a = b := by
  classical
  apply Finset.card_le_one.mp (exterior_clique_neighbor_count c balanced k C hC x hx)
  · exact Finset.mem_filter.mpr ⟨ha, hxa.2⟩
  · exact Finset.mem_filter.mpr ⟨hb, hxb.2⟩

/-- Balance descends along every injective map of vertices. -/
theorem balanced_pullback {V W : Type*} {r : ℕ} (c : Sym2 V → Fin r) (hb : Balanced c)
    (f : W ↪ V) : Balanced (fun e : Sym2 W => c (Sym2.map f e)) := by
  intro A hA j
  obtain ⟨u, hu, v, hv, huv, he⟩ := hb (A.map f) ((Finset.card_map _).trans hA) j
  obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
  exact ⟨u', hu', v', hv', fun h => huv (congrArg f h), he⟩

/-- Lift an independent set for a restricted coloring back into its specified vertex set. -/
theorem lift_independent_subset {V : Type*} {n r : ℕ} (c : Sym2 V → Fin r)
    (k : Fin r) (S : Finset V)
    (hex : ∃ I, (colorGraph (fun e : Sym2 S => c (Sym2.map Subtype.val e)) k).IsNIndepSet n I) :
    ∃ I ⊆ S, (colorGraph c k).IsNIndepSet n I := by
  let incl := Function.Embedding.subtype (· ∈ S)
  obtain ⟨I, hI⟩ := hex
  refine ⟨I.map incl, ?_, ?_, (Finset.card_map _).trans hI.card_eq⟩
  · intro a ha
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp ha
    exact w.property
  · intro a ha b hb hab hadj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
    have huv : u ≠ v := fun h => hab (congrArg incl h)
    exact hI.isIndepSet hu hv huv ⟨huv, hadj.2⟩

end Erdos617

-- ===== Erdos617.ColorCounts.lean =====


section

namespace Erdos617

open SimpleGraph

theorem twice_choose_two (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  cases n with
  | zero => decide
  | succ n =>
    have H := Nat.add_one_mul_choose_eq n 1
    simp only [Nat.choose_one_right] at H
    nlinarith only [H]

private theorem choose_two_add (n r : ℕ) :
    (n+r).choose 2 = n.choose 2 + n*r + r.choose 2 := by
  nlinarith only [twice_choose_two n, twice_choose_two r, twice_choose_two (n+r)]

/-- At order tr+1 the complement of the Turán graph comprises one clique of
order t+1 and r−1 cliques of order t. -/
private theorem turan_complement_count (r t : ℕ) (hr : 0 < r) :
    (t*r+1).choose 2 = turanNumber (t*r+1) r + r*t.choose 2 + t := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  induction t with
  | zero =>
    have h := (turanGraph 1 (s+1)).card_edgeFinset_le_card_choose_two
    change (turanGraph 1 (s+1)).edgeFinset.card  ≤  (Fintype.card (Fin 1)).choose 2 at h
    simp only [Fintype.card_fin] at h
    have h0 : (turanGraph 1 (s+1)).edgeFinset.card = 0 := Nat.eq_zero_of_le_zero h
    have hzero : turanNumber 1 (s+1) = 0 := by simpa [turanNumber] using h0
    simp [hzero]
  | succ t ih =>
    rw [Nat.succ_mul, Nat.add_right_comm _ (s+1) 1, turanNumber_add, choose_two_add,
      Nat.choose_succ_succ' t 1, Nat.choose_one_right, ih, Nat.add_sub_cancel]
    ring

/-- Every color in a balanced coloring of tr+1 vertices has at least
r * choose(t,2) + t edges. -/
theorem color_edge_count_of_balanced {r t : ℕ} (hr : 0 < r)
    {V : Type*} [Fintype V] [DecidableEq V] (hV : Fintype.card V = t*r+1)
    (c : Sym2 V → Fin r) (hb : Balanced c) (k : Fin r) :
    r*t.choose 2 + t  ≤  (colorGraph c k).edgeFinset.card := by
  classical
  let G := colorGraph c k
  have hfree : Gᶜ.CliqueFree (r+1) := by
    intro S hS
    obtain ⟨u, hu, v, hv, huv, hcol⟩ := hb S hS.card_eq k
    exact (hS.isClique hu hv huv).2 ⟨huv, hcol⟩
  have hupper := cliqueFree_card_edgeFinset_le hfree
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset :=
    disjoint_edgeFinset.mpr disjoint_compl_right
  have hcount := Finset.card_union_of_disjoint hdisj
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      by_cases h : G.Adj a b
      · simp [Finset.mem_union, mem_edgeFinset, h, h.ne]
      · simp [Finset.mem_union, mem_edgeFinset, h]
  rw [hunion, card_edgeFinset_top_eq_card_choose_two, hV,
    turan_complement_count r t hr] at hcount
  rw [hV] at hupper
  change r*t.choose 2 + t  ≤  G.edgeFinset.card
  omega

/-- The bound applies to each induced coloring of a tr+1 vertex set in a balanced coloring. -/
theorem induced_color_edge_count_of_balanced {r t : ℕ} (hr : 0 < r)
    {V : Type*} [DecidableEq V] (c : Sym2 V → Fin r) (hb : Balanced c)
    (S : Finset V) (hS : S.card = t*r+1) (k : Fin r) :
    r*t.choose 2 + t  ≤  (colorGraph (fun e : Sym2 S => c (Sym2.map Subtype.val e)) k).edgeFinset.card := by
  exact color_edge_count_of_balanced hr ((Fintype.card_coe S).trans hS) _
    (balanced_pullback c hb (Function.Embedding.subtype (· ∈ S))) k

private theorem color_edges_eq_filter {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (c : Sym2 V → Fin r) (j : Fin r) :
    (colorGraph c j).edgeFinset = (⊤ : SimpleGraph V).edgeFinset.filter (fun e => c e = j) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y => simp [mem_edgeFinset, Finset.mem_filter]

theorem sum_color_edges {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (c : Sym2 V → Fin r) :
    ∑ j, (colorGraph c j).edgeFinset.card = (Fintype.card V).choose 2 := by
  simp_rw [color_edges_eq_filter, Finset.sum_card_fiberwise_eq_card_filter]
  rw [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _), card_edgeFinset_top_eq_card_choose_two]

/-- The complement of the graph of color k is the disjoint union of the other colors. -/
theorem sum_other_color_edges {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (c : Sym2 V → Fin r) (k : Fin r) :
    ∑ j ∈ Finset.univ.erase k, (colorGraph c j).edgeFinset.card =
      (colorGraph c k)ᶜ.edgeFinset.card := by
  simp_rw [color_edges_eq_filter, Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    by_cases h : x = y <;> simp [mem_edgeFinset, Finset.mem_filter, compl_adj, h]

/-- A lower bound on each other color's edge count forces a high-degree
vertex in the complement of color k. -/
theorem exists_compl_degree_ge {r n a d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (c : Sym2 V → Fin r) (k : Fin r) (hn : Fintype.card V = n)
    (hl : ∀ j, j ≠ k → a  ≤  (colorGraph c j).edgeFinset.card)
    (hcount : n*d < 2*((r-1)*a)) : ∃ x, d < (colorGraph c k)ᶜ.degree x := by
  by_contra! h
  have he := Finset.sum_le_sum (s := Finset.univ.erase k)
    (fun j hj => hl j (Finset.mem_erase.mp hj).1)
  rw [sum_other_color_edges] at he
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  have hd := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  rw [sum_degrees_eq_twice_card_edges] at hd
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn] at hd
  exact hcount.not_ge ((Nat.mul_le_mul_left 2 he).trans hd)

end Erdos617

-- ===== Erdos617.CliqueBoundary.lean =====


section

namespace Erdos617

open Finset

/-- If a full clique and an independent set of the same size are disjoint,
their matching forces a quadratic lower bound on the total degree excess. -/
theorem full_clique_independent_excess_bound
    {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hr : 3  ≤  r) (hV : Fintype.card V = r * r + 1)
    (C : Finset V) (hC : G.IsNClique r C)
    (hout : ∀ x ∉ C, ∀ y ∈ C, ∀ z ∈ C, G.Adj x y → G.Adj x z → y = z)
    (J : Finset V) (hJ : G.IsNIndepSet r J) (hdisj : Disjoint J C)
    (hi : G.IndepSetFree (r+1)) :
    (r-1)*(r-2)  ≤  ∑ v, (G.degree v - r) := by
  classical
  have dominates {K : Finset V} (hK : G.IsNIndepSet r K) {v : V} (hv : v ∉ K) :
      ∃ z ∈ K, G.Adj v z := by
    by_contra! hn
    exact hi (insert v K) ⟨independent_insert_of_nonadjacent G hK.isIndepSet v hn,
      by rw [card_insert_of_notMem hv, hK.card_eq]⟩
  have choice (c : C) : ∃ j : J, G.Adj c.val j.val := by
    obtain ⟨j, hj, he⟩ := dominates hJ (Finset.disjoint_left.mp hdisj.symm c.prop)
    exact ⟨⟨j, hj⟩, he⟩
  choose partner hed using choice
  have hinj : Function.Injective partner := by
    intro a b he
    exact Subtype.ext (hout _ (Finset.disjoint_left.mp hdisj (partner a).prop)
      _ a.prop _ b.prop (hed a).symm (he ▸ (hed b).symm))
  have hsurj := ((Fintype.bijective_iff_injective_and_card partner).mpr
    ⟨hinj, by simpa using hC.card_eq.trans hJ.card_eq.symm⟩).surjective

  have sole (c : C) {k : V} (hk : k ∈ J) (he : G.Adj c.val k) : (partner c).val = k := by
    obtain ⟨d, hd⟩ := hsurj ⟨k, hk⟩
    have he' : G.Adj d.val k := by simpa only [hd] using hed d
    have hcd := hout k (Finset.disjoint_left.mp hdisj hk) _ c.prop _ d.prop he.symm he'.symm
    exact congrArg Subtype.val ((congrArg partner (Subtype.ext hcd)).trans hd)
  let X := (J ∪ C)ᶜ
  let N (x : V) := (J ∪ C).filter (G.Adj x)
  let L (v : V) := X.filter fun x => G.Adj x v
  let excess (v : V) := G.degree v - r
  have outside {x : V} (hx : x ∈ X) : x ∉ J ∧ x ∉ C :=
    not_or.mp (fun h => (mem_compl.mp hx) (mem_union.mpr h))
  -- A unique neighbor in the union would be the only neighbor in J.
  -- Replace it by x, freeing its matched clique vertex.
  have lower (x : V) (hx : x ∈ X) : 2  ≤  (N x).card := by
    by_contra! h
    obtain ⟨j, hj, hxj⟩ := dominates hJ (outside hx).1
    have hjN : j ∈ N x := mem_filter.mpr ⟨mem_union_left _ hj, hxj⟩
    have only {k : V} (hk : k ∈ J ∪ C) (he : G.Adj x k) : k = j := by
      by_contra hn
      have hkN : k ∈ N x := mem_filter.mpr ⟨hk, he⟩
      have := one_lt_card.mpr ⟨k, hkN, j, hjN, hn⟩
      omega
    obtain ⟨c, hc⟩ := hsurj ⟨j, hj⟩
    let K := insert x (J.erase j)
    have hK : G.IsNIndepSet r K := by
      have hxJ : x ∉ J.erase j := fun h => (outside hx).1 (mem_of_mem_erase h)
      refine ⟨independent_insert_of_nonadjacent G
        (hJ.isIndepSet.mono (erase_subset _ _)) x ?_, ?_⟩
      · intro k hk he
        exact (mem_erase.mp hk).1 (only (mem_union_left _ (mem_of_mem_erase hk)) he)
      · change (insert x (J.erase j)).card = r
        rw [card_insert_of_notMem hxJ, card_erase_of_mem hj, hJ.card_eq]
        omega
    have hcK : c.val ∉ K := by
      intro h
      rcases mem_insert.mp h with h | h
      · exact (outside hx).2 (h ▸ c.prop)
      · exact Finset.disjoint_left.mp hdisj (mem_of_mem_erase h) c.prop
    obtain ⟨w, hw, he⟩ := dominates hK hcK
    rcases mem_insert.mp hw with rfl | hw
    · have hcj := only (mem_union_right _ c.prop) he.symm
      exact Finset.disjoint_left.mp hdisj hj (hcj ▸ c.prop)
    · have hcw := sole c (mem_of_mem_erase hw) he
      rw [hc] at hcw
      exact (mem_erase.mp hw).1 hcw.symm
  have upperC (c : V) (hc : c ∈ C) : (L c).card  ≤  excess c := by
    let p := partner ⟨c, hc⟩
    let F := insert p.val (C.erase c)
    have hpC := Finset.disjoint_left.mp hdisj p.prop
    have Fsize : F.card = r := by
      have hpe : p.val ∉ C.erase c := fun hz => hpC (mem_of_mem_erase hz)
      rw [show F = insert p.val (C.erase c) from rfl, card_insert_of_notMem hpe,
        card_erase_of_mem hc, hC.card_eq]
      omega
    have hdis : Disjoint F (L c) := by
      refine Finset.disjoint_left.mpr (fun v hv hL => ?_)
      obtain ⟨hx, _⟩ := mem_filter.mp hL
      rcases mem_insert.mp hv with rfl | hv
      · exact (outside hx).1 p.prop
      · exact (outside hx).2 (mem_of_mem_erase hv)
    have hsub : F ∪ L c ⊆ G.neighborFinset c := by
      intro v hv
      apply (G.mem_neighborFinset c v).mpr
      rcases mem_union.mp hv with hv | hv
      · rcases mem_insert.mp hv with rfl | hv
        · exact hed ⟨c, hc⟩
        · exact hC.isClique hc (mem_of_mem_erase hv) (Ne.symm (mem_erase.mp hv).1)
      · exact (mem_filter.mp hv).2.symm
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdis, Fsize, G.card_neighborFinset_eq_degree] at hle
    change _  ≤  G.degree c - r
    omega
  have upperJ (j : V) (hj : j ∈ J) : (L j).card  ≤  (r-1) + excess j := by
    obtain ⟨c, hc⟩ := hsurj ⟨j, hj⟩
    have hcL : c.val ∉ L j := fun h => (outside (mem_filter.mp h).1).2 c.prop
    have hsub : insert c.val (L j) ⊆ G.neighborFinset j := by
      intro k hk
      refine (G.mem_neighborFinset _ _).mpr ?_
      rcases mem_insert.mp hk with rfl | hk
      · simpa only [hc] using (hed c).symm
      · exact (mem_filter.mp hk).2.symm
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hcL, G.card_neighborFinset_eq_degree] at hle
    change _  ≤  (r-1) + (G.degree j-r)
    omega
  have count := sum_le_sum (s := X) lower
  simp only [sum_const, nsmul_eq_mul] at count
  rw [show (∑ x ∈ X, (N x).card) = ∑ z ∈ J ∪ C, (L z).card from
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj, sum_union hdisj] at count
  have capJ := sum_le_sum (s := J) upperJ
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hJ.card_eq] at capJ
  have capC := sum_le_sum (s := C) upperC
  have cap : (∑ j ∈ J, excess j) + (∑ c ∈ C, excess c)  ≤  ∑ v, excess v := by
    rw [← sum_union hdisj]
    exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have total := card_add_card_compl (J ∪ C)
  rw [card_union_of_disjoint hdisj, hC.card_eq, hJ.card_eq, hV] at total
  change r+r+X.card = r*r+1 at total
  change (r-1)*(r-2)  ≤  ∑ v, excess v
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hr
  have hr1 : r-1 = 2+k := by omega
  have hr2 : r-2 = 1+k := by omega
  rw [hr1, hr2]
  rw [hr1, hk] at capJ
  rw [hk] at total
  nlinarith only [count, total, capJ, capC, cap]

/-- In a graph of order `r²+1` with maximum degree at most `r`, a full
clique with distinct exterior neighbors cannot coexist with a disjoint
independent `r`-set if the independence number is at most `r`. -/
theorem independent_outside_full_clique_impossible
    {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hr : 3  ≤  r) (hV : Fintype.card V = r * r + 1)
    (hdeg : ∀ v, G.degree v  ≤  r) (C : Finset V) (hC : G.IsNClique r C)
    (hout : ∀ x ∉ C, ∀ y ∈ C, ∀ z ∈ C, G.Adj x y → G.Adj x z → y = z)
    (J : Finset V) (hJ : G.IsNIndepSet r J) (hdisj : Disjoint J C)
    (hi : G.IndepSetFree (r+1)) : False := by
  have h := full_clique_independent_excess_bound G hr hV C hC hout J hJ hdisj hi
  simp only [fun v => Nat.sub_eq_zero_of_le (hdeg v), Finset.sum_const_zero] at h
  exact (Nat.mul_pos (by omega : 0 < r-1) (by omega : 0 < r-2)).not_ge h

end Erdos617

-- ===== Erdos617.BoundedDegree.lean =====


section

namespace Erdos617

open SimpleGraph

/-- No outside vertex has two neighbors in an r-clique. -/
private def ExteriorUnique {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ C : Finset V, G.IsNClique r C →
    ∀ x ∉ C, ∀ y ∈ C, ∀ z ∈ C, G.Adj x y → G.Adj x z → y = z

private theorem exteriorUnique_induce {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (h : ExteriorUnique G r) (U : Set V) : ExteriorUnique (G.induce U) r := by
  intro C hC x hx y hy z hz hxy hxz
  let incl := Function.Embedding.subtype (· ∈ U)
  have hC' := (G.isNClique_induce_iff U C r).mp hC
  apply Subtype.ext
  apply h (C.map incl) hC' x.val _ y.val (Finset.mem_map_of_mem incl hy)
    z.val (Finset.mem_map_of_mem incl hz) hxy hxz
  rintro hmem
  obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hmem
  exact hx ((Subtype.ext he : a = x) ▸ ha)

/-- At each step remove an r-clique, find an independent set in the remaining
graph, and try to extend it through the clique. At the last step both sets
have size r and counting edges rules out the case in which every independent set
of that size blocks the entire clique. -/
private theorem independent_on_blocks (r : ℕ) (hr : 3  ≤  r) (t : ℕ) (ht : t  ≤  r)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = t * r + 1)
    (hT : (∑ x, (G.degree x - r)) < r)
    (hTop : (∑ x, (G.degree x - r)) < (r-1)*(r-2))
    (hout : ExteriorUnique G r) : ∃ S, G.IsNIndepSet (t + 1) S := by
  classical
  induction t generalizing V with
  | zero =>
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by simp [hV])
    exact ⟨{x}, by simp [isNIndepSet_iff, IsIndepSet]⟩
  | succ t ih =>
    by_contra! hi
    obtain ⟨C, hC⟩ := clique_of_total_excess_lt r (t+1) hr G hV hT hi
    let U : Set V := ↑(Cᶜ : Finset V)
    let H := G.induce U
    have hU : Fintype.card U = t * r + 1 := by
      change Fintype.card (Cᶜ : Finset V) = _
      rw [Fintype.card_coe, Finset.card_compl, hV, hC.card_eq, Nat.succ_mul]
      omega
    have hdH (v : U) : H.degree v  ≤  G.degree v.val := by
      rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      apply Finset.card_le_card_of_injOn Subtype.val
      · intro w hw
        exact (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset v w).mp hw)
      · exact fun _ _ _ _ h => Subtype.ext h
    have hsub : (∑ v : U, (H.degree v - r))  ≤  ∑ v : V, (G.degree v - r) := calc
      _  ≤  ∑ v : U, (G.degree v.val - r) :=
        Finset.sum_le_sum fun v _ => Nat.sub_le_sub_right (hdH v) r
      _ = ∑ v ∈ Cᶜ, (G.degree v - r) := 
        (Finset.sum_subtype (p := fun x => x ∈ U) Cᶜ (fun _ => Iff.rfl) (fun v => G.degree v - r)).symm
      _  ≤  _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    obtain ⟨J₀, hJ₀⟩ := ih (by omega) H hU (hsub.trans_lt hT) (hsub.trans_lt hTop)
      (exteriorUnique_induce hout U)
    let incl := Function.Embedding.subtype (· ∈ U)
    let J := J₀.map incl
    have hJ : G.IsNIndepSet (t + 1) J := by
      refine ⟨?_, (Finset.card_map _).trans hJ₀.card_eq⟩
      intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
      exact hJ₀.isIndepSet ha' hb' (fun e => hab (congrArg incl e))
    have disj : Disjoint C J := by
      apply Finset.disjoint_left.mpr
      intro z hz hJz
      obtain ⟨z', _, rfl⟩ := Finset.mem_map.mp hJz
      exact Finset.mem_compl.mp z'.property hz
    rcases lt_or_eq_of_le ht with hlt | heq
    · obtain ⟨S, hS⟩ := extend_across_clique G C J hC hJ disj hlt (hout C hC)
      exact hi S hS
    · rw [heq] at hJ hV hi
      exact hTop.not_ge (full_clique_independent_excess_bound G hr hV C hC (hout C hC)
        J hJ disj.symm hi)

/-- The induction uses the total degree above r in the chosen color. -/
private theorem missing_of_excess_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (r : ℕ) (hr : 3  ≤  r) (hV : Fintype.card V = r^2 + 1)
    (c : Sym2 V → Fin r) (k : Fin r) (hT : (∑ v, ((colorGraph c k).degree v - r)) < r)
    (hTop : (∑ v, ((colorGraph c k).degree v - r)) < (r-1)*(r-2)) :
    ∃ (S : Finset V) (l : Fin r), S.card = r + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c s(u,v) ≠ l := by
  by_contra h
  have hb := balanced_of_no_witness c h
  have hout : ExteriorUnique (colorGraph c k) r := fun C hC x hx _ hy _ hz =>
    exterior_clique_neighbor_unique c hb k C hC x hx hy hz
  obtain ⟨S, hS⟩ := independent_on_blocks r hr r le_rfl (colorGraph c k)
    (by simpa [pow_two] using hV) hT hTop hout
  exact h ⟨S, k, hS.card_eq, fun _ hu _ hv huv he => hS.isIndepSet hu hv huv ⟨huv, he⟩⟩

/-- On r²+1 vertices, allowing a total of fewer than r incidences above degree r
in a fixed color still forces an (r+1)-set missing a color, for r ≥ 4. -/
theorem missing_of_total_excess_lt {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 4  ≤  r) (hV : Fintype.card V = r^2 + 1)
    (c : Sym2 V → Fin r) (k : Fin r) (hT : (∑ v, ((colorGraph c k).degree v - r)) < r) :
    ∃ (S : Finset V) (l : Fin r), S.card = r + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c s(u,v) ≠ l := by
  apply missing_of_excess_bounds r (by omega) hV c k hT
  apply hT.trans_le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show 4+m-1 = 3+m by omega, show 4+m-2 = 2+m by omega]
  nlinarith

/-- Erdős 617 holds whenever some color occurs on at most r edges at every vertex. -/
theorem missing_of_bounded_color_degree {V : Type*} [Fintype V] [DecidableEq V]
    (r : ℕ) (hr : 3  ≤  r) (hV : Fintype.card V = r^2 + 1)
    (c : Sym2 V → Fin r) (k : Fin r) (hd : ∀ v, (colorGraph c k).degree v  ≤  r) :
    ∃ (S : Finset V) (l : Fin r), S.card = r + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c s(u,v) ≠ l := by
  have zero : (∑ v, ((colorGraph c k).degree v - r)) = 0 := by
    simp [fun v => Nat.sub_eq_zero_of_le (hd v)]
  apply missing_of_excess_bounds r hr hV c k
  · omega
  · rw [zero]
    exact Nat.mul_pos (by omega) (by omega)

/-- In particular, the conclusion holds for arbitrary r if every color class is
a regular graph. Its degree may differ from those of the other colors. -/
theorem missing_of_regular_colors {V : Type*} [Fintype V] [DecidableEq V]
    (r : ℕ) (hr : 3  ≤  r) (hV : Fintype.card V = r^2 + 1)
    (c : Sym2 V → Fin r) (regular : ∀ k, ∃ d, (colorGraph c k).IsRegularOfDegree d) :
    ∃ (S : Finset V) (l : Fin r), S.card = r + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c s(u,v) ≠ l := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have small : ∃ k, (colorGraph c k).degree x  ≤  r := by
    by_contra! hall
    have lower := Finset.sum_le_sum (s := Finset.univ) (fun k _ => Nat.succ_le_of_lt (hall k))
    rw [sum_colorGraph_degree c x, hV] at lower
    simp [pow_two, Nat.mul_add] at lower
    omega
  obtain ⟨k, hk⟩ := small
  obtain ⟨d, hd⟩ := regular k
  exact missing_of_bounded_color_degree r hr hV c k (fun v => (hd v).trans_le ((hd x) ▸ hk))

/-- It suffices to find r independent vertices in each prescribed color on
(r−1)r+1 vertices of a hypothetical balanced coloring. A vertex of low degree
in that color can then be added as the final vertex. -/
theorem missing_of_last_local_step {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr : 3  ≤  r) (hV : Fintype.card V = r^2+1) (c : Sym2 V → Fin r)
    (localStep : Balanced c → ∀ (k : Fin r) (S : Finset V), S.card = (r-1)*r+1 →
      ∃ I ⊆ S, (colorGraph c k).IsNIndepSet r I) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c s(u,v) ≠ k := by
  classical
  by_contra hn
  have hb := balanced_of_no_witness c hn
  let i : Fin r := ⟨0, by omega⟩
  have high : ∃ x, r < (colorGraph c i).degree x := by
    by_contra! h
    exact hn (missing_of_bounded_color_degree r hr hV c i h)
  obtain ⟨x, hx⟩ := high
  have low : ∃ k, (colorGraph c k).degree x < r := by
    by_contra! h
    have hs := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => h j) ⟨i, Finset.mem_univ _, hx⟩
    rw [sum_colorGraph_degree, hV] at hs
    simp [pow_two] at hs
  obtain ⟨k, hk⟩ := low
  let G := colorGraph c k
  have many : (r-1)*r+1  ≤  (Gᶜ.neighborFinset x).card := by
    rw [card_neighborFinset_eq_degree, degree_compl, hV, pow_two, Nat.sub_mul, Nat.one_mul]
    change G.degree x < r at hk
    have hrr : r  ≤  r*r := by
      simpa using Nat.mul_le_mul_right r (show 1  ≤  r by omega)
    omega
  obtain ⟨S, hS, hs⟩ := Finset.exists_subset_card_eq many
  obtain ⟨I, hI, hInd⟩ := localStep hb k S hs
  have hnon (v : V) (hv : v ∈ I) : Gᶜ.Adj x v :=
    (Gᶜ.mem_neighborFinset x v).mp (hS (hI hv))
  have hxI : x ∉ I := fun h => (hnon x h).ne rfl
  have finalSet := independent_insert_of_nonadjacent G hInd.isIndepSet x
    (fun v hv => (hnon v hv).2)
  apply hn
  exact ⟨insert x I, k, by rw [Finset.card_insert_of_notMem hxI, hInd.card_eq],
    fun _ hu _ hv huv he => finalSet hu hv huv ⟨huv, he⟩⟩

end Erdos617

-- ===== Erdos617.MinimalObstruction.lean =====


section

namespace Erdos617

open SimpleGraph Finset

/-- A first failure of the independent-set bound inside a specified vertex set. -/
structure MinimalObstruction {V : Type*} {r : ℕ} (c : Sym2 V → Fin r) (k : Fin r)
    (t : ℕ) (S : Finset V) : Prop where
  card_eq : S.card = t * r + 1
  free : ∀ I ⊆ S, ¬ (colorGraph c k).IsNIndepSet (t + 1) I
  smaller : ∀ u < t, ∀ W ⊆ S, W.card = u * r + 1 →
    ∃ I ⊆ W, (colorGraph c k).IsNIndepSet (u + 1) I

variable {V : Type*} {r t : ℕ} {c : Sym2 V → Fin r} {k : Fin r} {S : Finset V}

theorem MinimalObstruction.pos (h : MinimalObstruction c k t S) : 0 < t := by
  by_contra! ht
  obtain rfl := Nat.eq_zero_of_le_zero ht
  have hc : S.card = 1 := by simpa using h.card_eq
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
  exact h.free {v} Finset.Subset.rfl ⟨by simp [IsIndepSet], by simp⟩

/-- Every smaller subset satisfies the bound, including orders between consecutive
numbers of the form u*r+1. -/
theorem MinimalObstruction.proper_subset (h : MinimalObstruction c k t S) (hr : 0 < r)
    (W : Finset V) (hW : W ⊂ S) :
    ∃ J ⊆ W, (colorGraph c k).IsIndepSet J ∧ W.card  ≤  J.card * r := by
  classical
  rcases Nat.eq_zero_or_pos W.card with hzero | hpos
  · exact ⟨∅, Finset.empty_subset _, by simp [IsIndepSet], by simp [hzero]⟩
  let u := (W.card - 1) / r
  have hsmall : W.card < t * r + 1 := h.card_eq ▸ Finset.card_lt_card hW
  have hut : u < t := (Nat.div_lt_iff_lt_mul hr).mpr (by omega)
  have hlo : u * r + 1  ≤  W.card := by
    have : u * r  ≤  W.card - 1 := Nat.div_mul_le_self _ _
    omega
  have hhi : W.card  ≤  (u + 1) * r := by
    have : W.card - 1 < (u + 1) * r :=
      (Nat.div_lt_iff_lt_mul hr).mp (show (W.card - 1) / r < u + 1 from Nat.lt_succ_self u)
    omega
  obtain ⟨A, hAW, hA⟩ := Finset.exists_subset_card_eq hlo
  obtain ⟨J, hJA, hJ⟩ := h.smaller u hut A (hAW.trans hW.le) hA
  exact ⟨J, hJA.trans hAW, hJ.isIndepSet, hJ.card_eq ▸ hhi⟩

/-- Any vertex of a minimal obstruction has at least r neighbors inside it in its color.
Otherwise its nonneighbors contain a smaller independent set to which it can be added. -/
theorem MinimalObstruction.degree_ge [DecidableEq V] (h : MinimalObstruction c k t S) (x : V) (hx : x ∈ S) :
    r  ≤  (S.filter ((colorGraph c k).Adj x)).card := by
  classical
  let G := colorGraph c k
  by_contra! hd
  let U := (S.erase x).filter fun v => ¬ G.Adj x v
  have hs := (S.erase x).card_filter_add_card_filter_not (G.Adj x)
  have hn : ((S.erase x).filter (G.Adj x)).card  ≤  (S.filter (G.Adj x)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset x S))
  rw [Finset.card_erase_of_mem hx, h.card_eq, Nat.add_sub_cancel] at hs
  have ht := h.pos
  have hsplit : (t - 1) * r + r = t * r := by
    rw [← Nat.succ_mul, show (t-1).succ = t by omega]
  have hu : (t-1)*r+1  ≤  U.card := by
    change (S.filter (G.Adj x)).card < r at hd
    change ((S.erase x).filter (G.Adj x)).card + U.card = t*r at hs
    omega
  obtain ⟨A, hAU, hA⟩ := Finset.exists_subset_card_eq hu
  have hAS : A ⊆ S := hAU.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset x S))
  obtain ⟨I, hIA, hI⟩ := h.smaller (t-1) (by omega) A hAS hA
  have hIU := hIA.trans hAU
  have hxI : x ∉ I := fun hxI => (Finset.mem_erase.mp (Finset.mem_filter.mp (hIU hxI)).1).1 rfl
  have hi := independent_insert_of_nonadjacent G hI.isIndepSet x
    (fun _ hv => (Finset.mem_filter.mp (hIU hv)).2)
  apply h.free (insert x I) (Finset.insert_subset hx (hIA.trans hAS))
  exact ⟨hi, by rw [Finset.card_insert_of_notMem hxI, hI.card_eq, Nat.sub_add_cancel ht]⟩

/-- Minimize the size of a failed independence bound inside the given set. -/
theorem minimalObstruction_of_failure {s : ℕ} (hS : S.card = s*r+1)
    (hfree : ∀ I ⊆ S, ¬ (colorGraph c k).IsNIndepSet (s+1) I) :
    ∃ (t : ℕ) (W : Finset V), t  ≤  s ∧ W ⊆ S ∧ MinimalObstruction c k t W := by
  classical
  let Bad (u : ℕ) := ∃ W ⊆ S, W.card = u*r+1 ∧
    ∀ I ⊆ W, ¬ (colorGraph c k).IsNIndepSet (u+1) I
  have hs : Bad s := ⟨S, Subset.rfl, hS, hfree⟩
  have he : ∃ u, Bad u := ⟨s, hs⟩
  obtain ⟨W, hWS, hW, hf⟩ := Nat.find_spec he
  refine ⟨Nat.find he, W, Nat.find_min' he hs, hWS, hW, hf, ?_⟩
  intro u hu A hAW hA
  by_contra! hn
  exact Nat.find_min he hu ⟨A, hAW.trans hWS, hA, hn⟩

/-- A hypothetical balanced coloring has a minimal obstruction strictly before the
last block. The last local step guarantees a failure at or below r−1. -/
theorem exists_minimalObstruction [Fintype V] [DecidableEq V] (hr : 3  ≤  r)
    (hV : Fintype.card V = r^2+1) (c : Sym2 V → Fin r) (hb : Balanced c) :
    ∃ (k : Fin r) (t : ℕ) (S : Finset V), 1  ≤  t ∧ t < r ∧ MinimalObstruction c k t S := by
  classical
  let Bad (u : ℕ) := ∃ (k : Fin r) (S : Finset V), S.card = u*r+1 ∧
    ∀ I ⊆ S, ¬ (colorGraph c k).IsNIndepSet (u+1) I
  have hlast : Bad (r-1) := by
    by_contra hn
    obtain ⟨S, k, hS, hmiss⟩ := missing_of_last_local_step hr hV c (by
      intro _ k S hS
      by_contra! hf
      exact hn ⟨k, S, hS, by simpa [Nat.sub_add_cancel (show 1  ≤  r by omega)] using hf⟩)
    obtain ⟨u, hu, v, hv, huv, he⟩ := hb S hS k
    exact hmiss u hu v hv huv he
  obtain ⟨k, S, hS, hf⟩ := hlast
  obtain ⟨t, W, ht, _, hm⟩ := minimalObstruction_of_failure hS hf
  exact ⟨k, t, W, hm.pos, by omega, hm⟩

/-- A full clique can be removed from a first obstruction. Its complement supplies an
independent set of size t, which leaves at least one member of the clique available. -/
theorem MinimalObstruction.no_clique (h : MinimalObstruction c k t S)
    (hb : Balanced c) (ht : t < r) (C : Finset V) (hCS : C ⊆ S) :
    ¬ (colorGraph c k).IsNClique r C := by
  classical
  intro hC
  have hpos := h.pos
  have hrest : (S \ C).card = (t-1)*r+1 := by
    rw [Finset.card_sdiff_of_subset hCS, h.card_eq, hC.card_eq]
    have := Nat.succ_mul (t-1) r
    rw [show (t-1).succ = t by omega] at this
    omega
  obtain ⟨J, hJsub, hJ⟩ := h.smaller (t-1) (by omega) _ Finset.sdiff_subset hrest
  rw [Nat.sub_add_cancel hpos] at hJ
  have hdisj : Disjoint C J := Finset.disjoint_left.mpr
    fun _ hc hj => (Finset.mem_sdiff.mp (hJsub hj)).2 hc
  obtain ⟨I, hI, hi⟩ := extend_across_clique_within (colorGraph c k) C J hC hJ hdisj ht
    (fun x hx _ hy _ hz => exterior_clique_neighbor_unique c hb k C hC x hx hy hz)
  exact h.free I (hI.trans (Finset.union_subset hCS (hJsub.trans Finset.sdiff_subset))) hi

/-- A small total excess leaves a maximum independent set whose vertices each
have excess at most one. -/
private theorem MinimalObstruction.exists_maximum_low_excess {V : Type*} [DecidableEq V] {r t : ℕ}
    {c : Sym2 V → Fin r} {k : Fin r} {S : Finset V} (h : MinimalObstruction c k t S)
    (ht : t < r) :
    let G := colorGraph (fun e : Sym2 S => c (Sym2.map Subtype.val e)) k
    (∑ v, (G.degree v - r)) < 2*r-2 →
      ∃ I, G.IsMaximumIndepSet I ∧ (∑ v ∈ I, (G.degree v - r)) < r := by
  classical
  intro G hT
  let d (v : S) := G.degree v - r
  let H := univ.filter fun v => 2  ≤  d v
  have hH : 2 * H.card  ≤  ∑ v, d v := calc
    2 * H.card = ∑ _ ∈ H, 2 := by simp [Nat.mul_comm]
    _  ≤  ∑ v ∈ H, d v := sum_le_sum fun _ hv => (mem_filter.mp hv).2
    _  ≤  ∑ v, d v := sum_le_sum_of_subset_of_nonneg (subset_univ H) (by simp)
  change (∑ v, d v) < 2*r-2 at hT
  have htr : (t-1)*r+r = t*r := by rw [← Nat.succ_mul, show (t-1).succ = t by have := h.pos; omega]
  have many : (t-1)*r+1  ≤  Hᶜ.card := by
    rw [card_compl, Fintype.card_coe, h.card_eq]
    omega
  obtain ⟨W, hWL, hW⟩ := exists_subset_card_eq many
  let incl := Function.Embedding.subtype (· ∈ S)
  have hWS : W.map incl ⊆ S := fun _ hy => W.property_of_mem_map_subtype hy
  obtain ⟨J, hJW, hJ⟩ := h.smaller (t-1) (by have := h.pos; omega) (W.map incl)
    hWS ((card_map _).trans hW)
  let I := J.subtype (· ∈ S)
  have hmap : I.map incl = J := subtype_map_of_mem (hJW.trans hWS)
  have hIW : I ⊆ W := map_subset_map.mp (hmap ▸ hJW)
  have hIcard : I.card = t := by
    rw [← card_map incl, hmap, hJ.card_eq, Nat.sub_add_cancel h.pos]
  have hI : G.IsIndepSet I := by
    intro a ha b hb hab e
    have hne : a.val ≠ b.val := fun he => hab (Subtype.ext he)
    exact hJ.isIndepSet (mem_subtype.mp ha) (mem_subtype.mp hb) hne ⟨hne, e.2⟩
  refine ⟨I, ⟨hI, ?_⟩, ?_⟩
  · intro K hK
    rw [hIcard]
    by_contra! hlarge
    obtain ⟨A, hAK, hA⟩ := exists_subset_card_eq hlarge
    obtain ⟨B, hBS, hB⟩ := lift_independent_subset c k S
      ⟨A, hK.mono hAK, hA⟩
    exact h.free B hBS hB
  · have hone (v : S) (hv : v ∈ I) : d v  ≤  1 := by
      have hn := mem_compl.mp (hWL (hIW hv))
      simpa [H] using hn
    exact (sum_le_sum hone).trans_lt (by simpa [hIcard] using ht)

/-- After restricting the coloring to a first obstruction, the total excess of its
degrees above r is at least 2r−2. -/
theorem MinimalObstruction.excess_ge [DecidableEq V] (h : MinimalObstruction c k t S)
    (hr : 3  ≤  r) (hb : Balanced c) (ht : t < r) :
    2*r-2  ≤  ∑ x : S, ((colorGraph (fun e : Sym2 S => c (Sym2.map Subtype.val e)) k).degree x - r) := by
  classical
  let G := colorGraph (fun e : Sym2 S => c (Sym2.map Subtype.val e)) k
  have hfree : G.IndepSetFree (t+1) := by
    intro I hI
    obtain ⟨J, hJS, hJ⟩ := lift_independent_subset c k S ⟨I, hI⟩
    exact h.free J hJS hJ
  by_contra! hsmall
  obtain ⟨C, hC⟩ := clique_of_small_independent_excess r t hr G ((Fintype.card_coe S).trans h.card_eq)
    hsmall hfree (h.exists_maximum_low_excess ht hsmall)
  let incl := Function.Embedding.subtype (· ∈ S)
  apply h.no_clique hb ht (C.map incl) (fun _ hx => C.property_of_mem_map_subtype hx)
  refine ⟨?_, (Finset.card_map _).trans hC.card_eq⟩
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb', rfl⟩ := Finset.mem_map.mp hy
  exact ⟨hxy, (hC.isClique ha hb' (fun he => hxy (congrArg incl he))).2⟩

/-- The color of a first obstruction occupies at least this many edge incidences
inside it. Degrees in this statement are relative to the obstruction. -/
theorem MinimalObstruction.twice_edges_ge [DecidableEq V] (h : MinimalObstruction c k t S)
    (hr : 3  ≤  r) (hb : Balanced c) (ht : t < r) :
    let G := colorGraph (fun e : Sym2 S => c (Sym2.map Subtype.val e)) k
    S.card*r + (2*r-2)  ≤  2*G.edgeFinset.card := by
  classical
  intro G
  have hd (x : S) : r  ≤  G.degree x := by
    have hn : (G.neighborFinset x).map (Function.Embedding.subtype (· ∈ S)) =
        S.filter ((colorGraph c k).Adj x.val) := by
      ext v
      constructor
      · intro hv
        obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
        have he := (G.mem_neighborFinset x y).mp hy
        exact mem_filter.mpr ⟨y.prop, fun hxy => he.1 (Subtype.ext hxy), he.2⟩
      · intro hv
        obtain ⟨hvS, he⟩ := mem_filter.mp hv
        refine mem_map.mpr ⟨⟨v, hvS⟩, (G.mem_neighborFinset _ _).mpr ?_, rfl⟩
        exact ⟨fun hxy => he.1 (congrArg Subtype.val hxy), he.2⟩
    have hc := congrArg Finset.card hn
    rw [card_map, card_neighborFinset_eq_degree] at hc
    exact hc ▸ h.degree_ge x.val x.prop
  have hs := h.excess_ge hr hb ht
  calc
    S.card*r + (2*r-2)  ≤  S.card*r + ∑ x, (G.degree x-r) := Nat.add_le_add_left hs _
    _ = ∑ x, (r + (G.degree x-r)) := by simp [Finset.sum_add_distrib]
    _ = ∑ x, G.degree x := Finset.sum_congr rfl fun x _ => Nat.add_sub_of_le (hd x)
    _ = 2*G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges

/-- A cut in a minimal obstruction retains an edge after fewer than the
respective residue-sized numbers of vertices are deleted on each side. -/
theorem MinimalObstruction.cross_edge_after_deletions {V : Type*} [DecidableEq V]
    {r t a b u v : ℕ} {c : Sym2 V → Fin r} {k : Fin r} {S : Finset V}
    (h : MinimalObstruction c k t S) (A B A₀ B₀ : Finset V)
    (disj : Disjoint A B) (cover : A ∪ B = S)
    (hA : A.card = a*r+u) (hB : B.card = b*r+v) (huv : u+v = r+1)
    (hA₀ : A₀ ⊆ A) (hB₀ : B₀ ⊆ B) (hdelA : A₀.card < u) (hdelB : B₀.card < v) :
    ∃ x ∈ A \ A₀, ∃ y ∈ B \ B₀, (colorGraph c k).Adj x y := by
  have ht : (a+b+1)*r = t*r := by
    have hc := congrArg Finset.card cover
    rw [card_union_of_disjoint disj, h.card_eq, hA, hB] at hc
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  have hab := Nat.eq_of_mul_eq_mul_right (show 0 < r by omega) ht
  have pick {X D : Finset V} {s z : ℕ} (hXS : X ⊆ S) (hDX : D ⊆ X)
      (hX : X.card = s*r+z) (hD : D.card < z) (hs : s < t) :
      ∃ I ⊆ X \ D, (colorGraph c k).IsNIndepSet (s+1) I := by
    have hc : s*r+1  ≤  (X \ D).card := by rw [card_sdiff_of_subset hDX, hX]; omega
    obtain ⟨W, hWX, hw⟩ := exists_subset_card_eq hc
    obtain ⟨I, hIW, hI⟩ := h.smaller s hs W (hWX.trans (sdiff_subset.trans hXS)) hw
    exact ⟨I, hIW.trans hWX, hI⟩
  have hAS : A ⊆ S := cover ▸ subset_union_left
  have hBS : B ⊆ S := cover ▸ subset_union_right
  obtain ⟨I, hIA, hI⟩ := pick hAS hA₀ hA hdelA (by omega)
  obtain ⟨J, hJB, hJ⟩ := pick hBS hB₀ hB hdelB (by omega)
  by_contra! hn
  have hIJ := disj.mono (hIA.trans sdiff_subset) (hJB.trans sdiff_subset)
  apply h.free (I ∪ J)
    (union_subset (hIA.trans (sdiff_subset.trans hAS)) (hJB.trans (sdiff_subset.trans hBS)))
  refine ⟨?_, by rw [card_union_of_disjoint hIJ, hI.card_eq, hJ.card_eq]; omega⟩
  intro x hx y hy hxy e
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact hI.isIndepSet hx hy hxy e
  · exact hn x (hIA hx) y (hJB hy) e
  · exact hn y (hIA hy) x (hJB hx) e.symm
  · exact hJ.isIndepSet hx hy hxy e

end Erdos617

-- ===== Erdos617.ObstructionBounds.lean =====


section

namespace Erdos617

open SimpleGraph Finset

private theorem obstruction_edge_arithmetic (r t x y : ℕ) (hr : 3  ≤  r) (ht : 2  ≤  t)
    (hx : (t*r+1)*r + (2*r-2)  ≤  2*x)
    (hy : (r-1)*(r*t.choose 2 + 2*t - 1)  ≤  y)
    (htotal : y+x = (t*r+1).choose 2) :
    r*(4*t+1)  ≤  r*t^2 + 4*t := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m+1 := ⟨r-1, by omega⟩
  let L := (m+1)*t.choose 2 + 2*t-1
  have hL : L+1 = (m+1)*t.choose 2 + 2*t := by dsimp [L]; omega
  have hC := congrArg (fun z => m*(m+1)*z) (twice_choose_two t)
  have hM := congrArg (fun z => m*z) hL
  have hdiff : 2*(m+1)-2 = 2*m := by omega
  rw [hdiff] at hx
  change (m+1-1)*L  ≤  y at hy
  rw [Nat.add_sub_cancel] at hy
  nlinarith only [hx, hy, htotal, hC, hM, twice_choose_two (t*(m+1)+1)]

variable {V : Type*} {r t : ℕ} {c : Sym2 V → Fin r} {k : Fin r} {S : Finset V}

theorem MinimalObstruction.two_le_parameter [DecidableEq V] (h : MinimalObstruction c k t S)
    (hr : 3  ≤  r) (hb : Balanced c) (ht : t < r) : 2  ≤  t := by
  classical
  let cp : Sym2 S → Fin r := fun e => c (Sym2.map Subtype.val e)
  have hn : Fintype.card S = t*r+1 := (Fintype.card_coe S).trans h.card_eq
  by_contra! hsmall
  have ht1 : t = 1 := by have := h.pos; omega
  have hzero (v : S) : (colorGraph cp k).degree v - r = 0 := by
    have hlt := (colorGraph cp k).degree_lt_card_verts v
    rw [hn, ht1, Nat.one_mul] at hlt
    omega
  have he := h.excess_ge hr hb ht
  change 2*r-2  ≤  ∑ v : S, ((colorGraph cp k).degree v - r) at he
  simp_rw [hzero, sum_const_zero] at he
  omega

/-- All colors other than the obstruction color meet the graph edge floor
on the same vertex set. -/
theorem MinimalObstruction.foreign_edge_sum [DecidableEq V] (h : MinimalObstruction c k t S)
    (hb : Balanced c) (htwo : 2  ≤  t) :
    (r-1)*(r*t.choose 2+2*t-1)  ≤  ∑ j ∈ Finset.univ.erase k,
      (colorGraph (fun e : Sym2 S => c (Sym2.map Subtype.val e)) j).edgeFinset.card := by
  classical
  let cp : Sym2 S → Fin r := fun e => c (Sym2.map Subtype.val e)
  let E (j : Fin r) := (colorGraph cp j).edgeFinset.card
  have hn : Fintype.card S = t*r+1 := (Fintype.card_coe S).trans h.card_eq
  have hbalanced : Balanced cp := balanced_pullback c hb (Function.Embedding.subtype (· ∈ S))
  have foreign (j : Fin r) (hjk : j ≠ k) :
      r*t.choose 2 + 2*t - 1  ≤  E j := by
    apply edge_bound_of_clique_and_indep_caps (colorGraph cp j) htwo hn
    · intro I hI
      obtain ⟨u, hu, v, hv, huv, he⟩ := hbalanced I hI.card_eq j
      exact hI.isIndepSet hu hv huv ⟨huv, he⟩
    · intro T hT
      have hI : (colorGraph cp k).IsNIndepSet (t+1) T := by
        refine ⟨?_, hT.card_eq⟩
        intro u hu v hv huv he
        exact hjk ((hT.isClique hu hv huv).2.symm.trans he.2)
      obtain ⟨I, hIS, hI⟩ := lift_independent_subset c k S ⟨T, hI⟩
      exact h.free I hIS hI
  have hs := Finset.sum_le_sum (s := Finset.univ.erase k)
    (fun j hj => foreign j (Finset.mem_erase.mp hj).1)
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  exact hs

/-- A minimal obstruction forces a numerical restriction on its independent-set
parameter `t`, by counting all colors on its `t*r+1` vertices. -/
theorem MinimalObstruction.parameter_bound [DecidableEq V] (h : MinimalObstruction c k t S)
    (hr : 3  ≤  r) (hb : Balanced c) (ht : t < r) :
    r*(4*t+1)  ≤  r*t^2 + 4*t := by
  classical
  let cp : Sym2 S → Fin r := fun e => c (Sym2.map Subtype.val e)
  let E (j : Fin r) := (colorGraph cp j).edgeFinset.card
  have hn : Fintype.card S = t*r+1 := (Fintype.card_coe S).trans h.card_eq
  have htwo := h.two_le_parameter hr hb ht
  have hs := h.foreign_edge_sum hb htwo
  have htotal := sum_color_edges cp
  change ∑ j, E j = (Fintype.card S).choose 2 at htotal
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), hn] at htotal
  have hc := h.twice_edges_ge hr hb ht
  rw [h.card_eq] at hc
  exact obstruction_edge_arithmetic r t _ _ hr htwo hc hs htotal

/-- For at least 17 colors, the first failure cannot occur with `t  ≤  4`. -/
theorem MinimalObstruction.five_le_parameter [DecidableEq V] (h : MinimalObstruction c k t S)
    (hr : 17  ≤  r) (hb : Balanced c) (ht : t < r) : 5  ≤  t := by
  by_contra! hsmall
  have hbound := h.parameter_bound (by omega) hb ht
  have hsq : r*t^2  ≤  r*(4*t) := by
    rw [pow_two]
    exact Nat.mul_le_mul_left r (Nat.mul_le_mul_right t (by omega))
  rw [Nat.mul_add, Nat.mul_one] at hbound
  omega

/-- Every counterexample to the unrestricted conjecture contains a minimal
obstruction whose parameter satisfies the edge-count inequality. -/
theorem exists_minimalObstruction_parameter_bound [Fintype V] [DecidableEq V]
    (hr : 3  ≤  r) (hV : Fintype.card V = r^2+1) (c : Sym2 V → Fin r) (hb : Balanced c) :
    ∃ (k : Fin r) (t : ℕ) (S : Finset V), 1  ≤  t ∧ t < r ∧
      MinimalObstruction c k t S ∧ r*(4*t+1)  ≤  r*t^2 + 4*t := by
  obtain ⟨k, t, S, hpos, ht, h⟩ := exists_minimalObstruction hr hV c hb
  exact ⟨k, t, S, hpos, ht, h, h.parameter_bound hr hb ht⟩

/-- Any counterexample with at least 17 colors contains an obstruction of
order `t*r+1` for some `5  ≤  t < r`. -/
theorem exists_minimalObstruction_five_le [Fintype V] [DecidableEq V]
    (hr : 17  ≤  r) (hV : Fintype.card V = r^2+1) (c : Sym2 V → Fin r) (hb : Balanced c) :
    ∃ (k : Fin r) (t : ℕ) (S : Finset V), 5  ≤  t ∧ t < r ∧ MinimalObstruction c k t S := by
  obtain ⟨k, t, S, _, ht, h⟩ := exists_minimalObstruction (by omega) hV c hb
  exact ⟨k, t, S, h.five_le_parameter hr hb ht, ht, h⟩

/-- In a balanced coloring, every set of 4r+1 vertices contains five
vertices missing any prescribed color, for r ≥ 17. -/
theorem independent_five_in_subset (hr : 17  ≤  r) (c : Sym2 V → Fin r) (hb : Balanced c)
    (k : Fin r) (S : Finset V) (hS : S.card = 4*r+1) :
    ∃ I ⊆ S, (colorGraph c k).IsNIndepSet 5 I := by
  classical
  by_contra! hn
  obtain ⟨t, W, ht, _, hm⟩ := minimalObstruction_of_failure hS hn
  have := hm.five_le_parameter hr hb (by omega)
  omega

end Erdos617

-- ===== Erdos617.HalfRange.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

theorem exists_color_edge_budget (hr : 0 < r) (hV : Fintype.card V = r^2+1)
    (c : Sym2 V → Fin r) : ∃ k : Fin r, 2*(colorGraph c k).edgeFinset.card  ≤  r*(r^2+1) := by
  let E (k : Fin r) := (colorGraph c k).edgeFinset.card
  have hne : (univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, mem_univ _⟩
  obtain ⟨k, _, hmin⟩ := univ.exists_min_image E hne
  have hs := Finset.sum_le_sum (s := univ) (fun i hi => hmin i hi)
  change ∑ _ : Fin r, E k  ≤  ∑ j, (colorGraph c j).edgeFinset.card at hs
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_color_edges, hV] at hs
  refine ⟨k, ?_⟩
  change 2*E k  ≤  r*(r^2+1)
  by_contra! hbad
  have hm := Nat.mul_lt_mul_of_pos_left hbad hr
  nlinarith only [hs, hm, twice_choose_two (r^2+1)]

theorem rank_parts_of_edge_budget {e p : ℕ} (hr : 3  ≤  r) (he : 2*e  ≤  r*(r^2+1))
    (hd : r*(r^2+1)  ≤  e + (r.choose 2+1)*r + (r-1)*p) : r  ≤  2*p := by
  have hpred : r-1+1=r := by omega
  have hc := congrArg (fun n => r*n) (twice_choose_two r)
  have hm : (r-1)*r  ≤  (r-1)*(2*p) := by
    nlinarith only [he, hd, hc, congrArg (fun n => n*r) hpred]
  exact Nat.le_of_mul_le_mul_left hm (by omega)

/-- Any balanced coloring at order r²+1 contains a first failed independence bound
on t*r+1 vertices, with t at most the integer part of r/2 plus one. -/
theorem exists_minimalObstruction_half_range (hr : 3  ≤  r) (hV : Fintype.card V = r^2+1)
    (c : Sym2 V → Fin r) (hb : Balanced c) :
    ∃ (k : Fin r) (t : ℕ) (S : Finset V),
      1  ≤  t ∧ t  ≤  r/2+1 ∧ MinimalObstruction c k t S := by
  classical
  obtain ⟨k, hk⟩ := exists_color_edge_budget (by omega) hV c
  let G := colorGraph c k
  obtain ⟨P, hu, hd, hi, hs⟩ := exists_rank_partition G univ
  have hrank : rankOn G univ  ≤  r := by
    by_contra! hbig
    obtain ⟨I, _, hI, hIr⟩ := exists_max_indep G univ
    obtain ⟨J, hJI, hJ⟩ := exists_subset_card_eq (s := I) (show r+1  ≤  I.card by omega)
    obtain ⟨u, hu, v, hv, huv, hcol⟩ := hb J hJ k
    exact hI (hJI hu) (hJI hv) huv ⟨huv, hcol⟩
  have hn := rank_partition_density G P hd hi r
  rw [hu, card_univ, hV, blockEdges_univ, hs] at hn
  have hn' := Nat.mul_le_mul_left (r.choose 2+1) hrank
  change 2*G.edgeFinset.card  ≤  r*(r^2+1) at hk
  have hp : r  ≤  2*P.card := rank_parts_of_edge_budget hr hk (by omega)
  have hcard := card_biUnion hd
  rw [hu, card_univ, hV] at hcard
  simp only [id_eq] at hcard
  obtain ⟨A, hA, hlarge⟩ : ∃ A ∈ P, rankOn G A*r < A.card := by
    by_contra! hall
    have hupp := sum_le_sum hall
    rw [← sum_mul, hs] at hupp
    have := Nat.mul_le_mul_right r hrank
    rw [pow_two] at hcard
    omega
  have hrest : (∑ _ ∈ P.erase A, 1)  ≤  ∑ B ∈ P.erase A, rankOn G B :=
    sum_le_sum fun B hB => (hi B (mem_of_mem_erase hB)).rank_pos
  have hsum := sum_erase_add P (rankOn G) hA
  simp only [sum_const, nsmul_eq_mul, Nat.mul_one, card_erase_of_mem hA, Nat.cast_id] at hrest
  rw [hs] at hsum
  obtain ⟨W, hWA, hW⟩ := exists_subset_card_eq (s := A) (show rankOn G A*r+1  ≤  A.card by omega)
  have hfree : ∀ I ⊆ W, ¬ (colorGraph c k).IsNIndepSet (rankOn G A+1) I := by
    intro I hI hsize
    have hl := card_le_rankOn G (hI.trans hWA) hsize.isIndepSet
    rw [hsize.card_eq] at hl
    omega
  obtain ⟨t, S, ht, _, hm⟩ := minimalObstruction_of_failure hW hfree
  exact ⟨k, t, S, hm.pos, by omega, hm⟩

/-- For r at least seventeen the first obstruction can be chosen with parameter
between five and the integer part of r/2 plus one, inclusive. -/
theorem exists_minimalObstruction_five_to_half (hr : 17  ≤  r) (hV : Fintype.card V = r^2+1)
    (c : Sym2 V → Fin r) (hb : Balanced c) :
    ∃ (k : Fin r) (t : ℕ) (S : Finset V),
      5  ≤  t ∧ t  ≤  r/2+1 ∧ MinimalObstruction c k t S := by
  obtain ⟨k, t, S, _, ht, hm⟩ := exists_minimalObstruction_half_range (by omega) hV c hb
  exact ⟨k, t, S, hm.five_le_parameter hr hb (by omega), ht, hm⟩

end Erdos617

-- ===== Erdos617.RankEquality.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

private theorem large_degree_sum {n d E a : ℕ} (hd : 3  ≤  d) (ha : 1 < a)
    (hn : n=d*a+1) (he : d*n=E+(d.choose 2+1)*a+(d-1)) : d*n < 2*E := by
  obtain ⟨h,rfl⟩ : ∃ h, a = h+2 := ⟨a-2, by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, d = k+3 := ⟨d-3, by omega⟩
  rw [hn] at *
  have hs := congrArg (· * (h+2)) (twice_choose_two (k+3))
  rw [show k+3-1=k+2 by omega] at he
  nlinarith only [he,hs,Nat.zero_le (k*h),Nat.zero_le k,Nat.zero_le h]

theorem rank_one_clique (G : SimpleGraph V) {S : Finset V} (h : rankOn G S = 1) :
    G.IsClique (S : Set V) := by
  intro x hx y hy hxy
  by_contra hn
  have hind : G.IsIndepSet (({x,y} : Finset V) : Set V) := by
    rw [← isClique_compl, coe_insert, coe_singleton, isClique_pair]
    exact fun he => ⟨he,hn⟩
  have hc := card_le_rankOn G (insert_subset hx (singleton_subset_iff.mpr hy)) hind
  simp [h,hxy] at hc

theorem rank_density_order_cap (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (h : RankInseparable G S) {d : ℕ} (hd : 1  ≤  d)
    (he : d*S.card = blockEdges G S + (d.choose 2+1)*rankOn G S + (d-1)) :
    S.card  ≤  d*rankOn G S+1 := by
  have hn := rank_density G S h (d+1)
  rw [Nat.choose_succ_succ' d 1, Nat.choose_one_right, Nat.succ_mul, Nat.add_sub_cancel] at hn
  have hh : (d+d.choose 2+1)*rankOn G S =
      (d.choose 2+1)*rankOn G S+d*rankOn G S := by ring
  rw [hh] at hn
  omega

private def TwoCliques (G : SimpleGraph V) (S : Finset V) (d : ℕ) : Prop :=
  ∃ C ⊆ S, ∃ D ⊆ S, G.IsNClique d C ∧ G.IsNClique d D ∧ Disjoint C D

private theorem avoiding_of_two {G : SimpleGraph V} {S : Finset V} {d : ℕ}
    (hp : TwoCliques G S d) (z : V) : ∃ C ⊆ S.erase z, G.IsNClique d C := by
  obtain ⟨C,hCS,D,hDS,hC,hD,dis⟩ := hp
  by_cases hz : z ∈ C
  · refine ⟨D, fun w hw => mem_erase.mpr ⟨?_,hDS hw⟩, hD⟩
    rintro rfl
    exact disjoint_left.mp dis hz hw
  · exact ⟨C,fun w hw => mem_erase.mpr ⟨fun eq => hz (eq ▸ hw),hCS hw⟩,hC⟩

/-- On deleting a vertex above the slope from a tight inseparable set, the
augmented rank parts are all tight and have bounded order. -/
theorem tight_augmented_parts (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (h : RankInseparable G S) (d : ℕ) (hd : 1  ≤  d)
    (he : d*S.card = blockEdges G S+(d.choose 2+1)*rankOn G S+(d-1)) {v : V}
    (hv : v ∈ S) (big : 1 < S.card) (high : d < (S.filter (G.Adj v)).card)
    (P : Finset (Finset V)) (hu : P.biUnion id = S.erase v)
    (hdis : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hi : ∀ A∈P, RankInseparable G A) (hs : ∑ A∈P, rankOn G A=rankOn G (S.erase v))
    (hP : P.Nonempty) :
    P.card ≠ 1 ∧ (∀ A∈P, d*(A.card+1) =
      blockEdges G A + blockerSize G A + (d.choose 2+1)*rankOn G A + (d-1)) ∧
    ∀ A∈P, A.card  ≤  d*rankOn G A := by
  classical
  have hcard := card_erase_add_one hv
  have rankeq := h.rank_erase hv big
  have sizes := card_biUnion hdis
  simp only [id_eq,hu] at sizes
  have multi : P.card ≠ 1 := by
    intro hp
    obtain ⟨A,rfl⟩ := card_eq_one.mp hp
    have hA : A = S.erase v := by simpa using hu
    subst A
    have hlow := rank_density G (S.erase v) (hi _ (mem_singleton_self _)) d
    rw [rankeq] at hlow
    have del := blockEdges_erase_add G S v hv
    have mul := congrArg (d * ·) hcard
    rw [Nat.mul_add, Nat.mul_one] at mul
    omega
  -- Equality of the global bound forces equality on every augmented part.
  let L (A : Finset V) := d*(A.card+1)
  let U (A : Finset V) := blockEdges G A + blockerSize G A + (d.choose 2+1)*rankOn G A + (d-1)
  have sub (A : Finset V) (hA : A ∈ P) : A ⊆ S.erase v := (biUnion_subset.mp hu.le) A hA
  have notin (A : Finset V) (hA : A ∈ P) : v ∉ A := fun hy => notMem_erase v S (sub A hA hy)
  have bound (A : Finset V) (hA : A ∈ P) : L A  ≤  U A := by
    obtain ⟨K, _, hK, hr, hedge⟩ := augment_inseparable (hi A hA) v (notin A hA)
    simpa [L, U,card_insert_of_notMem (notin A hA),hr,hedge] using rank_density K (insert v A) hK d
  have tight : ∀ A ∈ P, L A = U A := by
    apply (sum_eq_sum_iff_of_le bound).mp
    apply le_antisymm (sum_le_sum bound)
    simp only [L,U,Nat.mul_add,Nat.mul_one,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,
      ← sizes, hs, rankeq]
    have hcut := rank_boundary G h hv P hP hu hdis hi hs
    have mul := congrArg (d * ·) hcard
    rw [Nat.mul_add, Nat.mul_one] at mul
    have swap : P.card*(d-1)+P.card=P.card*d := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  have smaller (A : Finset V) (hA : A ∈ P) : A.card  ≤  d*rankOn G A := by
    obtain ⟨K, _, hK, hr, hedge⟩ := augment_inseparable (hi A hA) v (notin A hA)
    have hm := card_insert_of_notMem (notin A hA)
    have eq := tight A hA
    have cap := rank_density_order_cap K (insert v A) hK (d := d) (by omega)
      (by simpa only [hm,hr,hedge] using eq)
    rw [hm,hr] at cap
    omega
  exact ⟨multi,tight,smaller⟩

private theorem tight_cliques (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (h : RankInseparable G S) (d : ℕ) (hd : 3  ≤  d)
    (hn : S.card = d*rankOn G S+1)
    (he : d*S.card = blockEdges G S+(d.choose 2+1)*rankOn G S+(d-1)) :
    (∀ z, ∃ C ⊆ S.erase z, G.IsNClique d C) ∧ (1 < rankOn G S → TwoCliques G S d) := by
  classical
  induction en : S.card using Nat.strong_induction_on generalizing G S with
  | h n ih =>
    subst n
    by_cases one : rankOn G S = 1
    · refine ⟨fun z => ?_, by omega⟩
      have hS : S.card = d+1 := by simpa [one] using hn
      have hc : d  ≤  (S.erase z).card := by rw [card_erase_eq_ite]; split <;> omega
      obtain ⟨C,hC,hcard⟩ := exists_subset_card_eq hc
      exact ⟨C,hC,(rank_one_clique G one).subset (hC.trans (erase_subset ..)),hcard⟩
    have ha : 1 < rankOn G S := by have := h.rank_pos; omega
    have hdeg := large_degree_sum hd ha hn he
    obtain ⟨v, hv, high⟩ : ∃ v ∈ S, d < (S.filter (G.Adj v)).card := by
      by_contra! hu
      have hle := sum_le_sum hu
      rw [block_degree_sum] at hle
      simpa [Nat.mul_comm] using (not_le_of_gt hdeg) (by simpa [Nat.mul_comm] using hle)
    have big : 1 < S.card := by have := Nat.mul_pos (by omega : 0<d) h.rank_pos; omega
    have hcard := card_erase_add_one hv
    have rankeq := h.rank_erase hv big
    obtain ⟨P,hu,hdis,hi,hs⟩ := exists_rank_partition G (S.erase v)
    have sizes := card_biUnion hdis
    simp only [id_eq,hu] at sizes
    have hP : P.Nonempty := by
      by_contra! hp
      have hu0 : S.erase v = ∅ := by simpa [hp] using hu.symm
      rw [hu0, card_empty] at hcard
      omega
    have sub (A : Finset V) (hA : A ∈ P) : A ⊆ S.erase v := (biUnion_subset.mp hu.le) A hA
    have notin (A : Finset V) (hA : A ∈ P) : v ∉ A := fun hy => notMem_erase v S (sub A hA hy)
    obtain ⟨multi,tight,smaller⟩ := tight_augmented_parts G S h d (by omega) he hv big high P hu hdis hi hs hP
    -- The next slope bounds each part, and their orders sum to the common bound.
    have eqsize : ∀ A ∈ P, A.card = d*rankOn G A := by
      apply (sum_eq_sum_iff_of_le smaller).mp
      rw [← sizes, ← mul_sum, hs, rankeq]
      omega
    have partclique (A : Finset V) (hA : A ∈ P) : ∃ C ⊆ A, G.IsNClique d C := by
      obtain ⟨K, _, hK, hr, hedge, same⟩ := augment_inseparable_on (hi A hA) v (notin A hA)
      have hm := card_insert_of_notMem (notin A hA)
      have hlt := strict_part_card hu hdis (fun B hB => (hi B hB).nonempty) multi A hA
      obtain ⟨C,hCA,hC⟩ := (ih (insert v A).card (by omega) K (insert v A) hK
        (by rw [hm,hr,eqsize A hA]) (by simpa only [hm,hr,hedge] using tight A hA) rfl).1 v
      rw [erase_insert (notin A hA)] at hCA
      refine ⟨C,hCA,?_,hC.card_eq⟩
      intro x hx y hy hxy
      exact (same x (hCA hx) y (hCA hy)).mp (hC.isClique hx hy hxy)
    obtain ⟨A,hA,B,hB,hab⟩ := one_lt_card.mp (show 1<P.card by have := card_pos.mpr hP; omega)
    obtain ⟨C,hCA,hC⟩ := partclique A hA
    obtain ⟨D,hDB,hD⟩ := partclique B hB
    have pair : TwoCliques G S d :=
      ⟨C,hCA.trans ((sub A hA).trans (erase_subset ..)),D,hDB.trans ((sub B hB).trans (erase_subset ..)),
        hC,hD,(hdis hA hB hab).mono hCA hDB⟩
    exact ⟨avoiding_of_two pair, fun _ => pair⟩

/-- At the upper order endpoint of a tight linear rank bound, a clique of
order d survives the deletion of any selected vertex. -/
theorem exists_clique_avoiding_of_rank_density_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (h : RankInseparable G S) (d : ℕ) (hd : 3  ≤  d)
    (hn : S.card = d*rankOn G S+1)
    (he : d*S.card = blockEdges G S+(d.choose 2+1)*rankOn G S+(d-1)) (z : V) :
    ∃ C ⊆ S.erase z, G.IsNClique d C :=
  (tight_cliques G S h d hd hn he).1 z

/-- A tight inseparable set at the upper endpoint contains a clique of order d. -/
theorem exists_clique_of_rank_density_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (h : RankInseparable G S) (d : ℕ) (hd : 3  ≤  d)
    (hn : S.card = d*rankOn G S+1)
    (he : d*S.card = blockEdges G S+(d.choose 2+1)*rankOn G S+(d-1)) :
    ∃ C ⊆ S, G.IsNClique d C := by
  obtain ⟨z, _⟩ := h.nonempty
  obtain ⟨C,hC,hcl⟩ := exists_clique_avoiding_of_rank_density_eq G S h d hd hn he z
  exact ⟨C,hC.trans (erase_subset ..),hcl⟩

/-- For rank at least two, the equality case contains two disjoint cliques of order d. -/
theorem two_disjoint_cliques_of_rank_density_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (h : RankInseparable G S) (d : ℕ) (hd : 3  ≤  d)
    (hn : S.card = d*rankOn G S+1)
    (he : d*S.card = blockEdges G S+(d.choose 2+1)*rankOn G S+(d-1))
    (ha : 1 < rankOn G S) :
    ∃ C ⊆ S, ∃ D ⊆ S, G.IsNClique d C ∧ G.IsNClique d D ∧ Disjoint C D :=
  (tight_cliques G S h d hd hn he).2 ha

end Erdos617

-- ===== Erdos617.StrictHalfRange.lean =====


section

namespace Erdos617

open Finset SimpleGraph

theorem matching_budget {r e p : ℕ} (hr : 3  ≤  r) (he : 2*e  ≤  r*(r^2+1))
    (hp : 2*p = r) : e + (r.choose 2+1)*r + (r-1)*p  ≤  r*(r^2+1) := by
  have hc := congrArg (fun n => r*n) (twice_choose_two r)
  have hm := congrArg (fun n => (r-1)*n) hp
  have hh := congrArg (fun n => n*r) (show r-1+1=r by omega)
  nlinarith only [he, hm, hh, hc]

private theorem tight_order {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (hi : RankInseparable G A) {r : ℕ} (hr : 3  ≤  r)
    (hbig : rankOn G A*r < A.card)
    (htight : r*A.card = blockEdges G A + (r.choose 2+1)*rankOn G A + (r-1)) :
    A.card = r*rankOn G A+1 := by
  have hnext := rank_density G A hi (r+1)
  rw [Nat.choose_succ_succ' r 1, Nat.choose_one_right, Nat.add_sub_cancel] at hnext
  have hpred : r-1+1 = r := by omega
  nlinarith only [hnext, htight, hpred, hbig]

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

/-- A balanced coloring on r²+1 vertices has a first obstruction with parameter
at most the ceiling of r/2, including when r is even. -/
theorem exists_minimalObstruction_ceil_half (hr : 3  ≤  r) (hV : Fintype.card V = r^2+1)
    (c : Sym2 V → Fin r) (hb : Balanced c) :
    ∃ (k : Fin r) (t : ℕ) (S : Finset V),
      1  ≤  t ∧ t  ≤  (r+1)/2 ∧ MinimalObstruction c k t S := by
  classical
  obtain ⟨k, hk⟩ := exists_color_edge_budget (by omega) hV c
  let G := colorGraph c k
  obtain ⟨P, hu, hd, hi, hs⟩ := exists_rank_partition G univ
  have hrank : rankOn G univ  ≤  r := by
    by_contra! hbig
    obtain ⟨I, _, hI, hIr⟩ := exists_max_indep G univ
    obtain ⟨J, hJI, hJ⟩ := exists_subset_card_eq (s := I) (show r+1  ≤  I.card by omega)
    obtain ⟨u, hu, v, hv, huv, hcol⟩ := hb J hJ k
    exact hI (hJI hu) (hJI hv) huv ⟨huv, hcol⟩
  change 2*G.edgeFinset.card  ≤  r*(r^2+1) at hk
  have hn := rank_partition_density G P hd hi r
  rw [hu, card_univ, hV, blockEdges_univ, hs] at hn
  have hn' := Nat.mul_le_mul_left (r.choose 2+1) hrank
  have hp := rank_parts_of_edge_budget hr hk (by omega : r*(r^2+1)  ≤ 
    G.edgeFinset.card + (r.choose 2+1)*r + (r-1)*P.card)
  have hcard := card_biUnion hd
  rw [hu, card_univ, hV] at hcard
  simp only [id_eq] at hcard
  obtain ⟨A, hA, hlarge⟩ : ∃ A ∈ P, rankOn G A*r < A.card := by
    by_contra! hall
    have hupp := sum_le_sum hall
    rw [← sum_mul, hs] at hupp
    have := Nat.mul_le_mul_right r hrank
    rw [pow_two] at hcard
    omega
  have hrest : (∑ _ ∈ P.erase A, 1)  ≤  ∑ B ∈ P.erase A, rankOn G B :=
    sum_le_sum fun B hB => (hi B (mem_of_mem_erase hB)).rank_pos
  have hsum := sum_erase_add P (rankOn G) hA
  simp only [sum_const, nsmul_eq_mul, Nat.mul_one, card_erase_of_mem hA, Nat.cast_id] at hrest
  rw [hs] at hsum
  suffices hfailure : ∃ a  ≤  (r+1)/2, ∃ W : Finset V, W.card = a*r+1 ∧
      ∀ I ⊆ W, ¬ G.IsNIndepSet (a+1) I by
    obtain ⟨a, ha, W, hW, hfree⟩ := hfailure
    obtain ⟨t, S, ht, _, h⟩ := minimalObstruction_of_failure hW hfree
    exact ⟨k, t, S, h.pos, ht.trans ha, h⟩
  by_cases hsmall : rankOn G A  ≤  (r+1)/2
  · obtain ⟨W, hWA, hW⟩ := exists_subset_card_eq (s := A) (Nat.succ_le_of_lt hlarge)
    refine ⟨_, hsmall, W, hW, fun I hI hi => ?_⟩
    have hc := card_le_rankOn G (hI.trans hWA) hi.isIndepSet
    rw [hi.card_eq] at hc
    omega
  have hpeq : 2*P.card = r := by omega
  have hmax := matching_budget hr hk hpeq
  have he := boundary_edge_count G univ P hu.le hd
  rw [blockEdges_univ] at he
  have eqA : r*A.card = blockEdges G A + (r.choose 2+1)*rankOn G A + (r-1) := by
    apply le_antisymm (rank_density G A (hi A hA) r)
    by_contra! hlt
    have hstrict := sum_lt_sum (f := fun B : Finset V => r*B.card)
      (g := fun B => blockEdges G B + (r.choose 2+1)*rankOn G B + (r-1))
      (fun B hB => rank_density G B (hi B hB) r) ⟨A, hA, hlt⟩
    simp only [sum_add_distrib, ← mul_sum, ← hcard, hs, sum_const, nsmul_eq_mul,
      Nat.cast_id] at hstrict
    rw [Nat.mul_comm P.card (r-1)] at hstrict
    omega
  have hsize := tight_order G A (hi A hA) hr hlarge eqA
  obtain ⟨C, hCA, hC⟩ := exists_clique_of_rank_density_eq G A (hi A hA) r hr hsize eqA
  let a := rankOn G A - 1
  have ha : a+1 = rankOn G A := by dsimp [a]; omega
  have hW : (A \ C).card = a*r+1 := by
    rw [card_sdiff_of_subset hCA, hsize, hC.card_eq, ← ha, Nat.mul_add, Nat.mul_one,
      Nat.mul_comm r a]
    omega
  refine ⟨a, by omega, A \ C, hW, fun I hI hIcard => ?_⟩
  rw [ha] at hIcard
  have hdisj : Disjoint C I :=
    disjoint_left.mpr fun _ hC' hI' => (mem_sdiff.mp (hI hI')).2 hC'
  obtain ⟨J, hJ, hj⟩ := extend_across_clique_within G C I hC hIcard hdisj (by omega)
    (fun x hx _ hy _ hz => exterior_clique_neighbor_unique c hb k C hC x hx hy hz)
  have hl := card_le_rankOn G (hJ.trans (union_subset hCA (hI.trans sdiff_subset))) hj.isIndepSet
  rw [hj.card_eq] at hl
  omega

theorem exists_minimalObstruction_five_to_ceil_half (hr : 17  ≤  r)
    (hV : Fintype.card V = r^2+1) (c : Sym2 V → Fin r) (hb : Balanced c) :
    ∃ (k : Fin r) (t : ℕ) (S : Finset V),
      5  ≤  t ∧ t  ≤  (r+1)/2 ∧ MinimalObstruction c k t S := by
  obtain ⟨k, t, S, _, ht, hm⟩ := exists_minimalObstruction_ceil_half (by omega) hV c hb
  exact ⟨k, t, S, hm.five_le_parameter hr hb (by omega), ht, hm⟩

end Erdos617

-- ===== Erdos617.RankIntersection.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem rank_clique_le_one (G : SimpleGraph V) {C : Finset V}
    (hC : G.IsClique (C : Set V)) : rankOn G C  ≤  1 := by
  obtain ⟨I,hI,hi,hr⟩ := exists_max_indep G C
  by_contra! hn
  obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp (hr ▸ hn)
  exact hi hx hy hn (hC (hI hx) (hI hy) hn)

/-- In a balanced coloring, a full clique and the remaining vertices form
an additive rank partition whenever the enclosing set has rank less than r. -/
theorem RankInseparable.no_full_clique {r : ℕ} {c : Sym2 V → Fin r} {k : Fin r}
    {A : Finset V} (h : RankInseparable (colorGraph c k) A) (hb : Balanced c)
    (ha : 1 < rankOn (colorGraph c k) A) (hlt : rankOn (colorGraph c k) A < r)
    {C : Finset V} (hCA : C ⊆ A) : ¬ (colorGraph c k).IsNClique r C := by
  intro hc
  let G := colorGraph c k
  change 1 < rankOn G A at ha
  have hcone := rank_clique_le_one G hc.isClique
  have rest : (A \ C).Nonempty := by
    by_contra! hn
    have eq : C=A := by simpa [hn] using union_sdiff_of_subset hCA
    subst C
    omega
  obtain ⟨I,hI,hi,hcard⟩ := exists_max_indep G (A \ C)
  have hlow := rankOn_mono G (sdiff_subset : A \ C ⊆ A)
  obtain ⟨J,hJ,hind⟩ := extend_across_clique_within G C I hc ⟨hi,hcard⟩
    (disjoint_sdiff.mono_right hI) (hlow.trans_lt hlt)
    (fun x hx _ hy _ hz => exterior_clique_neighbor_unique c hb k C hc x hx hy hz)
  have hbig := card_le_rankOn G (hJ.trans (union_subset hCA (hI.trans sdiff_subset))) hind.isIndepSet
  have hs := h.lt_of_partition (card_pos.mp (hc.card_eq ▸ (by omega : 0<r))) rest
    disjoint_sdiff (union_sdiff_of_subset hCA)
  rw [hind.card_eq] at hbig
  change rankOn G A < rankOn G C + rankOn G (A \ C) at hs
  omega

variable [Fintype V]

private structure Cover (G : SimpleGraph V) where
  parts : Finset (Finset V)
  cover : parts.biUnion id = univ
  disj : (↑parts : Set (Finset V)).PairwiseDisjoint id
  atom : ∀ A ∈ parts, RankInseparable G A
  ranks : (∑ A ∈ parts, rankOn G A) = rankOn G univ

private theorem cover_exists (G : SimpleGraph V) : Nonempty (Cover G) := by
  obtain ⟨P,hu,hd,hi,hs⟩ := exists_rank_partition G univ
  exact ⟨⟨P,hu,hd,hi,hs⟩⟩

private theorem Cover.card_sum {G : SimpleGraph V} (P : Cover G) :
    (∑ A ∈ P.parts,A.card) = Fintype.card V := by
  simpa [P.cover] using (card_biUnion P.disj).symm

private theorem Cover.inter_sum {G : SimpleGraph V} (P : Cover G) (A : Finset V) :
    (∑ B ∈ P.parts,(A ∩ B).card) = A.card := by
  have hd : (↑P.parts : Set (Finset V)).PairwiseDisjoint (fun B => A ∩ B) :=
    fun _ hB _ hC hne => (P.disj hB hC hne).mono inter_subset_right inter_subset_right
  rw [← card_biUnion hd]
  change (P.parts.biUnion (fun B => A ∩ id B)).card = A.card
  rw [← inter_biUnion A P.parts id, P.cover,inter_univ]

private theorem Cover.part_cap {G : SimpleGraph V} (P : Cover G) {A : Finset V} (hA : A ∈ P.parts) :
    rankOn G A + P.parts.card  ≤  rankOn G univ+1 := by
  have hl := sum_le_sum (s := P.parts.erase A) (f := fun _ => 1) fun B hB =>
    (P.atom B (mem_of_mem_erase hB)).rank_pos
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one,card_erase_of_mem hA] at hl
  have hs := sum_erase_add P.parts (rankOn G) hA
  rw [P.ranks] at hs
  omega

omit [DecidableEq V] in
private theorem balanced_global_rank {r : ℕ} (c : Sym2 V → Fin r) (hb : Balanced c) (k : Fin r) :
    rankOn (colorGraph c k) univ  ≤  r := by
  by_contra! hbig
  obtain ⟨I,_,hi,hcard⟩ := exists_max_indep (colorGraph c k) univ
  obtain ⟨J,hJI,hJ⟩ := exists_subset_card_eq (s := I) (show r+1  ≤  I.card by omega)
  obtain ⟨x,hx,y,hy,hn,he⟩ := hb J hJ k
  exact hi (hJI hx) (hJI hy) hn ⟨hn,he⟩

private theorem density_summed {r : ℕ} (hr : 3  ≤  r) (hn : Fintype.card V = r^2+1)
    (c : Sym2 V → Fin r) (hb : Balanced c) (k : Fin r) (P : Cover (colorGraph c k)) :
    r*(r^2+1)  ≤  (colorGraph c k).edgeFinset.card + (r.choose 2+1)*r + (r-1)*P.parts.card ∧
    (2  ≤  P.parts.card → r*(r^2+1) <
      (colorGraph c k).edgeFinset.card + (r.choose 2+1)*r + (r-1)*P.parts.card) := by
  let G := colorGraph c k
  change Cover G at P
  have halpha := balanced_global_rank c hb k
  have hweak := rank_partition_density G P.parts P.disj P.atom r
  rw [P.cover, card_univ,hn,blockEdges_univ,P.ranks] at hweak
  have hprod := Nat.mul_le_mul_left (r.choose 2+1) halpha
  change rankOn G univ  ≤  r at halpha
  change (r.choose 2+1)*rankOn G univ  ≤  _ at hprod
  change r*(r^2+1)  ≤  G.edgeFinset.card+(r.choose 2+1)*r+(r-1)*P.parts.card ∧ _
  constructor
  · omega
  change 2  ≤  P.parts.card → r*(r^2+1) < G.edgeFinset.card+(r.choose 2+1)*r+(r-1)*P.parts.card
  intro hparts
  have hsum := P.card_sum
  rw [hn] at hsum
  obtain ⟨A,hA,ha⟩ : ∃ A ∈ P.parts, r*rankOn G A < A.card := by
    by_contra! hu
    have hs := sum_le_sum hu
    rw [← mul_sum,P.ranks,hsum] at hs
    have := Nat.mul_le_mul_left r halpha
    rw [pow_two] at hs
    omega
  have hlarge : 1 < rankOn G A := by
    have hp := (P.atom A hA).rank_pos
    by_contra! hh
    have hone : rankOn G A = 1 := by omega
    have hc := rank_one_clique G hone
    rw [hone,Nat.mul_one] at ha
    obtain ⟨B,hB,hcard⟩ := exists_subset_card_eq (s := A) (Nat.succ_le_of_lt ha)
    obtain ⟨j,hjk⟩ : ∃ j : Fin r, j ≠ k := by
      have he : (univ.erase k).Nonempty := card_pos.mp (by simp; omega)
      exact he.imp fun _ hj => (mem_erase.mp hj).1
    obtain ⟨x,hx,y,hy,hxy,he⟩ := hb B hcard j
    exact hjk (he.symm.trans (hc (hB hx) (hB hy) hxy).2)
  have strict : r*A.card < blockEdges G A + (r.choose 2+1)*rankOn G A + (r-1) := by
    refine lt_of_le_of_ne (rank_density G _ (P.atom _ hA) r) ?_
    intro eq
    have hcap := rank_density_order_cap G _ (P.atom _ hA) (by omega : 1 ≤ r) eq
    obtain ⟨C,hC,hcl⟩ := exists_clique_of_rank_density_eq G A (P.atom _ hA) r hr (by omega) eq
    have haCap := P.part_cap hA
    exact (P.atom _ hA).no_full_clique hb hlarge (by change rankOn G A < r; omega) hC hcl
  have hs := sum_lt_sum (f := fun B : Finset V => r*B.card)
    (g := fun B => blockEdges G B+(r.choose 2+1)*rankOn G B+(r-1))
    (fun B hB => rank_density G _ (P.atom _ hB) r) ⟨A,hA,strict⟩
  simp only [sum_add_distrib, ← mul_sum, hsum, P.ranks, sum_const, nsmul_eq_mul, Nat.cast_id] at hs
  have he := boundary_edge_count G univ P.parts P.cover.le P.disj
  rw [blockEdges_univ] at he
  rw [Nat.mul_comm P.parts.card] at hs
  omega

private theorem two_color_budget {r : ℕ} (hr : 3  ≤  r) (hn : Fintype.card V=r^2+1)
    (c : Sym2 V → Fin r) : ∃ i j : Fin r, i ≠ j ∧
      (colorGraph c i).edgeFinset.card+(colorGraph c j).edgeFinset.card  ≤  r*(r^2+1) := by
  let E (k : Fin r) := (colorGraph c k).edgeFinset.card
  have hU : (univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩,mem_univ _⟩
  obtain ⟨i,_,hm⟩ := univ.exists_min_image E hU
  have hF : (univ.erase i).Nonempty := card_pos.mp (by simp; omega)
  obtain ⟨j,hj,hjmin⟩ := (univ.erase i).exists_min_image E hF
  have hs := sum_le_sum hjmin
  simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id] at hs
  have hsum := sum_color_edges c
  change ∑ j, E j = (Fintype.card V).choose 2 at hsum
  rw [←sum_erase_add _ _ (mem_univ i),hn] at hsum
  have hle := hm j (mem_univ _)
  have hp := Nat.mul_le_mul_left (r-2) hle
  have hi : (r-2)*E i+2*E i=r*E i := by rw [← Nat.add_mul]; congr 1; omega
  have hj' : (r-2)*E j+E j=(r-1)*E j := by rw [← Nat.succ_mul]; congr 1; omega
  refine ⟨i,j,(mem_erase.mp hj).1.symm,?_⟩
  change E i+E j  ≤  r*(r^2+1)
  have hjr : (r-1)*E j+E j=r*E j := by rw [← Nat.succ_mul]; congr 1; omega
  refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < r)
  nlinarith only [hs,hsum,hp,hi,hj',hjr,twice_choose_two (r^2+1)]

private theorem parts_numeric (r e f p q : ℕ) (hr : 3  ≤  r)
    (he : e+f  ≤  r*(r^2+1))
    (hi : r*(r^2+1)  ≤  e+(r.choose 2+1)*r+(r-1)*p)
    (hj : r*(r^2+1)  ≤  f+(r.choose 2+1)*r+(r-1)*q)
    (hsi : 2  ≤  p → r*(r^2+1) < e+(r.choose 2+1)*r+(r-1)*p)
    (hsj : 2  ≤  q → r*(r^2+1) < f+(r.choose 2+1)*r+(r-1)*q) :
    r < p+q := by
  have hc := congrArg (fun n => r*n) (twice_choose_two r)
  have hm := congrArg (fun n => n*r) (show r-1+1=r by omega)
  have hp : (r-1)*r  ≤  (r-1)*(p+q) := by nlinarith only [he,hi,hj,hc,hm]
  have hrest := Nat.le_of_mul_le_mul_left hp (by omega : 0<r-1)
  have strict : (r-1)*r < (r-1)*(p+q) := by
    rcases le_or_gt 2 p with h | h
    · nlinarith only [he,hsi h,hj,hc,hm]
    · nlinarith only [he,hi,hsj (by omega),hc,hm]
  exact Nat.lt_of_mul_lt_mul_left strict

omit [Fintype V] in
private theorem other_rank_on_clique {r : ℕ} (c : Sym2 V → Fin r) {i j : Fin r}
    (hij : i ≠ j) {A B : Finset V} (hrank : rankOn (colorGraph c i) A = 1) :
    (A ∩ B).card  ≤  rankOn (colorGraph c j) B := by
  apply card_le_rankOn _ inter_subset_right
  intro x hx y hy hxy he
  have hc := rank_one_clique (colorGraph c i) hrank
  exact hij ((hc (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy).2.symm.trans he.2)

/-- A hypothetical balanced coloring has a set of ab+1 vertices with independence
number at most a in one color and at most b in another, where a+b  ≤  r+1. -/
theorem exists_two_color_rank_intersection {r : ℕ} (hr : 3  ≤  r)
    (hn : Fintype.card V = r^2+1) (c : Sym2 V → Fin r) (hb : Balanced c) :
    ∃ i j : Fin r, i ≠ j ∧ ∃ a b : ℕ, 2  ≤  a ∧ 2  ≤  b ∧ a+b  ≤  r+1 ∧
      ∃ W : Finset V, W.card=a*b+1 ∧ rankOn (colorGraph c i) W  ≤  a ∧
        rankOn (colorGraph c j) W  ≤  b := by
  classical
  obtain ⟨i,j,hij,he⟩ := two_color_budget hr hn c
  let G := colorGraph c i
  let H := colorGraph c j
  obtain ⟨P⟩ := cover_exists G
  obtain ⟨Q⟩ := cover_exists H
  obtain ⟨hp,hsp⟩ := density_summed hr hn c hb i P
  obtain ⟨hq,hsq⟩ := density_summed hr hn c hb j Q
  have hparts := parts_numeric r _ _ _ _ hr he hp hq hsp hsq
  have ha : rankOn G univ  ≤  r := balanced_global_rank c hb i
  have hb' : rankOn H univ  ≤  r := balanced_global_rank c hb j
  obtain ⟨A,hA,B,hB,hover⟩ :
      ∃ A ∈ P.parts, ∃ B ∈ Q.parts, rankOn G A*rankOn H B < (A ∩ B).card := by
    by_contra! hlow
    have per (A : Finset V) (hA : A ∈ P.parts) : A.card  ≤  rankOn G A * rankOn H univ := by
      have hs := sum_le_sum (hlow A hA)
      rwa [Q.inter_sum A,← mul_sum,Q.ranks] at hs
    have hs := sum_le_sum per
    rw [P.card_sum,← sum_mul,P.ranks,hn] at hs
    have hh := Nat.mul_le_mul ha hb'
    rw [pow_two] at hs
    omega
  have hr2 {a b : ℕ} (hap : 0<a) (hnab : a*b < (A ∩ B).card)
      (hu : a=1 → (A ∩ B).card  ≤  b) : 2  ≤  a := by
    by_contra! hlt
    have he : a=1 := by omega
    rw [he,Nat.one_mul] at hnab
    exact hnab.not_ge (hu he)
  have ia := hr2 (P.atom A hA).rank_pos hover (other_rank_on_clique c hij)
  have ib := hr2 (Q.atom B hB).rank_pos (Nat.mul_comm .. ▸ hover)
    (fun he => by simpa [inter_comm] using other_rank_on_clique (B:=A) c hij.symm he)
  have hpA := P.part_cap hA
  have hqB := Q.part_cap hB
  obtain ⟨W,hW,hcard⟩ := exists_subset_card_eq (s := A ∩ B) (Nat.succ_le_of_lt hover)
  exact ⟨i,j,hij,_,_,ia,ib,by omega,W,hcard,
    rankOn_mono G (hW.trans inter_subset_left),rankOn_mono H (hW.trans inter_subset_right)⟩

section Product

variable {U : Type*} [DecidableEq U]

/-- Minimality of a vertex set whose order exceeds the product of two independence numbers. -/
structure RankProductObstruction (G H : SimpleGraph U) (S : Finset U) : Prop where
  large : rankOn G S * rankOn H S < S.card
  smaller : ∀ A ⊂ S, A.card  ≤  rankOn G A * rankOn H A

variable {G H : SimpleGraph U} {S : Finset U}

omit [DecidableEq U] in
theorem RankProductObstruction.symm (h : RankProductObstruction G H S) :
    RankProductObstruction H G S :=
  ⟨Nat.mul_comm .. ▸ h.large, fun A hA => Nat.mul_comm .. ▸ h.smaller A hA⟩

theorem RankProductObstruction.card_eq (h : RankProductObstruction G H S) :
    S.card = rankOn G S*rankOn H S+1 := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by have := h.large; omega)
  have upper := (h.smaller _ (erase_ssubset hv)).trans
    (Nat.mul_le_mul (rankOn_mono G (erase_subset v S)) (rankOn_mono H (erase_subset v S)))
  have := h.large
  have := card_erase_add_one hv
  omega

/-- A minimally oversized intersection is rank-inseparable in each of its two graphs. -/
theorem RankProductObstruction.inseparable (h : RankProductObstruction G H S) :
    RankInseparable G S := by
  refine ⟨card_pos.mp (by have := h.large; omega),?_⟩
  intro A B hA hB hd cover
  have ha : A ⊂ S := by
    rw [←cover]
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,?_⟩
    obtain ⟨x,hx⟩ := hB
    exact fun eq => disjoint_left.mp hd (eq ▸ mem_union_right A hx) hx
  have hb : B ⊂ S := by
    rw [←cover]
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_right,?_⟩
    obtain ⟨x,hx⟩ := hA
    exact fun eq => disjoint_left.mp hd hx (eq ▸ mem_union_left B hx)
  have ha' := (h.smaller _ ha).trans (Nat.mul_le_mul_left (rankOn G A) (rankOn_mono H ha.le))
  have hb' := (h.smaller _ hb).trans (Nat.mul_le_mul_left (rankOn G B) (rankOn_mono H hb.le))
  have total := Nat.add_le_add ha' hb'
  rw [←card_union_of_disjoint hd,cover,←Nat.add_mul] at total
  exact Nat.lt_of_mul_lt_mul_right (h.large.trans_le total)

/-- Every vertex has at least the other graph's independence number as its degree. -/
theorem RankProductObstruction.degree_ge [DecidableRel G.Adj]
    (h : RankProductObstruction G H S) (v : U) (hv : v ∈ S) :
    rankOn H S  ≤  (S.filter (G.Adj v)).card := by
  let T := (S.erase v).filter fun x => ¬G.Adj v x
  have hsub : T ⊆ S.erase v := filter_subset ..
  have hlt := (h.smaller T (hsub.trans_ssubset (erase_ssubset hv))).trans
    (Nat.mul_le_mul_left (rankOn G T) (rankOn_mono H (hsub.trans (erase_subset ..))))
  obtain ⟨I,hIT,hi,hI⟩ := exists_max_indep G T
  have hvI : v ∉ I := fun h => notMem_erase v S (hsub (hIT h))
  have hnew := independent_insert_of_nonadjacent G hi v (fun x hx => (mem_filter.mp (hIT hx)).2)
  have cap := card_le_rankOn G (insert_subset hv (hIT.trans (hsub.trans (erase_subset ..)))) hnew
  rw [card_insert_of_notMem hvI,hI] at cap
  have hmul := Nat.mul_le_mul_right (rankOn H S) cap
  rw [Nat.add_mul,Nat.one_mul] at hmul
  have split := (S.erase v).card_filter_add_card_filter_not (G.Adj v)
  change ((S.erase v).filter (G.Adj v)).card + T.card = (S.erase v).card at split
  have hcard := card_erase_add_one hv
  have hm := card_le_card (filter_subset_filter (G.Adj v) (erase_subset v S))
  have := h.large
  omega

omit [DecidableEq U] in
theorem exists_product_obstruction (G H : SimpleGraph U) (A : Finset U)
    (hA : rankOn G A*rankOn H A < A.card) :
    ∃ S ⊆ A, RankProductObstruction G H S := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∃ W ⊂ A, rankOn G W*rankOn H W < W.card
    · obtain ⟨W,hW,hw⟩ := h
      obtain ⟨S,hS,hs⟩ := ih W hW hw
      exact ⟨S,hS.trans hW.le,hs⟩
    · refine ⟨A,Subset.rfl,hA,?_⟩
      intro W hW
      exact le_of_not_gt fun e => h ⟨W,hW,e⟩

/-- For two distinct colors a rank-one set in one color is independent in the other. -/
theorem RankProductObstruction.two_le_left {r : ℕ} {c : Sym2 U → Fin r} {i j : Fin r}
    (h : RankProductObstruction (colorGraph c i) (colorGraph c j) S) (hij : i ≠ j) :
    2  ≤  rankOn (colorGraph c i) S := by
  by_contra! hlow
  have aone : rankOn (colorGraph c i) S=1 := by have := h.inseparable.rank_pos; omega
  have hcap := other_rank_on_clique (B := S) c hij aone
  simp only [inter_self] at hcap
  have hsz := h.card_eq
  rw [aone,Nat.one_mul] at hsz
  omega

end Product

/-- The two simultaneous independence caps can be attained as actual
independence numbers on a single set, inseparable in both colors. -/
theorem exists_two_color_product_obstruction {r : ℕ} (hr : 3  ≤  r)
    (hn : Fintype.card V=r^2+1) (c : Sym2 V → Fin r) (hb : Balanced c) :
    ∃ i j : Fin r, i ≠ j ∧ ∃ W : Finset V,
      RankProductObstruction (colorGraph c i) (colorGraph c j) W ∧
      rankOn (colorGraph c i) W + rankOn (colorGraph c j) W  ≤  r+1 ∧
      2  ≤  rankOn (colorGraph c i) W ∧ 2  ≤  rankOn (colorGraph c j) W := by
  obtain ⟨i,j,hij,a,b,_,_,hs,W,hW,ha,hb'⟩ := exists_two_color_rank_intersection hr hn c hb
  let G := colorGraph c i
  let H := colorGraph c j
  have big : rankOn G W*rankOn H W<W.card := (Nat.mul_le_mul ha hb').trans_lt (by omega)
  obtain ⟨S,hSW,h⟩ := exists_product_obstruction G H W big
  have hg' := (rankOn_mono G hSW).trans ha
  have hh' := (rankOn_mono H hSW).trans hb'
  exact ⟨i,j,hij,S,h,(Nat.add_le_add hg' hh').trans hs,h.two_le_left hij,h.symm.two_le_left hij.symm⟩

end Erdos617

-- ===== Erdos617.RankObstruction.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {r t : ℕ} {c : Sym2 V → Fin r} {k : Fin r} {S : Finset V}

omit [DecidableEq V] in
private theorem MinimalObstruction.card_le_rank_mul (h : MinimalObstruction c k t S)
    (hr : 0 < r) {A : Finset V} (hA : A ⊂ S) :
    A.card  ≤  rankOn (colorGraph c k) A * r := by
  obtain ⟨I, hIA, hI, hc⟩ := h.proper_subset hr A hA
  exact hc.trans (Nat.mul_le_mul_right _ (card_le_rankOn _ hIA hI))

theorem MinimalObstruction.rank_eq (h : MinimalObstruction c k t S) (hr : 0 < r) :
    rankOn (colorGraph c k) S = t := by
  apply le_antisymm
  · by_contra! hsmall
    obtain ⟨I, hIS, hi, hcard⟩ := exists_max_indep (colorGraph c k) S
    obtain ⟨J, hJI, hJ⟩ := exists_subset_card_eq (s := I) (n := t+1) (by omega)
    exact h.free J (hJI.trans hIS) ⟨hi.mono hJI, hJ⟩
  · obtain ⟨v, hv⟩ := card_pos.mp (show 0 < S.card by rw [h.card_eq]; omega)
    have hc := h.card_le_rank_mul hr (erase_ssubset hv)
    rw [card_erase_of_mem hv, h.card_eq, Nat.add_sub_cancel] at hc
    exact (Nat.le_of_mul_le_mul_right hc hr).trans (rankOn_mono _ (erase_subset ..))

/-- Every nontrivial partition of a minimal obstruction raises the sum of the
two independence numbers. -/
theorem MinimalObstruction.rank_inseparable (h : MinimalObstruction c k t S) (hr : 0 < r) :
    RankInseparable (colorGraph c k) S := by
  refine ⟨card_pos.mp (by rw [h.card_eq]; omega), ?_⟩
  intro A B ha hb hd hu
  have hA : A ⊂ S := by
    rw [← hu]
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, ?_⟩
    obtain ⟨b, hb⟩ := hb
    exact fun he => disjoint_left.mp hd (he ▸ mem_union_right A hb) hb
  have hB : B ⊂ S := by
    rw [← hu]
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_right, ?_⟩
    obtain ⟨a, ha⟩ := ha
    exact fun he => disjoint_left.mp hd ha (he ▸ mem_union_left B ha)
  have hc := Nat.add_le_add (h.card_le_rank_mul hr hA) (h.card_le_rank_mul hr hB)
  rw [← card_union_of_disjoint hd, hu, h.card_eq, ← Nat.add_mul] at hc
  rw [h.rank_eq hr]
  exact Nat.lt_of_mul_lt_mul_right hc

theorem color_blockEdges_eq (S : Finset V) (c : Sym2 V → Fin r) (k : Fin r) :
    blockEdges (colorGraph c k) S =
      (colorGraph (fun e : Sym2 S => c (Sym2.map Subtype.val e)) k).edgeFinset.card := by
  unfold blockEdges
  apply congrArg Finset.card
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    constructor
    · intro h
      have e := mem_edgeFinset.mp h
      exact mem_edgeFinset.mpr ⟨fun he => e.1 (congrArg Subtype.val he), e.2⟩
    · intro h
      have e := mem_edgeFinset.mp h
      exact mem_edgeFinset.mpr ⟨fun he => e.1 (Subtype.ext he), e.2⟩

/-- The target color of an obstruction satisfies the bound for a single
rank-inseparable part. -/
theorem MinimalObstruction.rank_edge_bound (h : MinimalObstruction c k t S) (hr : 0 < r) :
    r*(t*r+1)  ≤  blockEdges (colorGraph c k) S + (r.choose 2+1)*t + (r-1) := by
  simpa [h.card_eq, h.rank_eq hr] using rank_density _ S (h.rank_inseparable hr) r

private theorem rank_obstruction_arithmetic (r t x y : ℕ) (hr : 0 < r) (ht : 2  ≤  t)
    (hx : r*(t*r+1)  ≤  x+(r.choose 2+1)*t+(r-1))
    (hy : (r-1)*(r*t.choose 2+2*t-1)  ≤  y)
    (hxy : y+x = (t*r+1).choose 2) :
    5*r*t+4  ≤  r*t^2+2*r+6*t := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m+1 := ⟨r-1, by omega⟩
  simp only [Nat.add_sub_cancel] at hx hy
  let L := (m+1)*t.choose 2+2*t-1
  have hL : L+1 = (m+1)*t.choose 2+2*t := by dsimp [L]; omega
  change m*L  ≤  y at hy
  have hM := congrArg (m * ·) hL
  have hC := congrArg (fun z => m*(m+1)*z) (twice_choose_two t)
  have hR := congrArg (fun z => t*z) (twice_choose_two (m+1))
  nlinarith only [hx, hy, hxy, hM, hC, hR, twice_choose_two (t*(m+1)+1)]

/-- Counting all colors in a minimal obstruction bounds its parameter uniformly. -/
theorem MinimalObstruction.rank_parameter_bound (h : MinimalObstruction c k t S)
    (hr : 3  ≤  r) (hb : Balanced c) (ht : t < r) :
    5*r*t+4  ≤  r*t^2+2*r+6*t := by
  let cp : Sym2 S → Fin r := fun e => c (Sym2.map Subtype.val e)
  let E (j : Fin r) := (colorGraph cp j).edgeFinset.card
  have htwo := h.two_le_parameter hr hb ht
  have hx := h.rank_edge_bound (by omega : 0 < r)
  rw [color_blockEdges_eq] at hx
  have hy := h.foreign_edge_sum hb htwo
  have htotal := sum_color_edges cp
  change ∑ j, E j = (Fintype.card S).choose 2 at htotal
  rw [← sum_erase_add _ _ (mem_univ k), Fintype.card_coe, h.card_eq] at htotal
  exact rank_obstruction_arithmetic r t _ _ (by omega) htwo hx hy htotal

/-- With at least eleven colors the first failure has parameter at least five. -/
theorem MinimalObstruction.five_le_of_eleven_le (h : MinimalObstruction c k t S)
    (hr : 11  ≤  r) (hb : Balanced c) (ht : t < r) : 5  ≤  t := by
  have htwo := h.two_le_parameter (by omega) hb ht
  have hbound := h.rank_parameter_bound (by omega) hb ht
  by_contra! hsmall
  have hc : t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases hc with rfl | rfl | rfl <;> norm_num at hbound <;> omega

end Erdos617

-- ===== Erdos617.ForeignRankBudget.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {r t : ℕ} {c : Sym2 V → Fin r} {k : Fin r}
  {S : Finset V}

/-- Every rank-one part in a foreign color is a clique, hence is independent in
the obstruction color and has at most t vertices. -/
theorem MinimalObstruction.foreign_rank_one_cap (h : MinimalObstruction c k t S)
    {j : Fin r} (hjk : j ≠ k) {A : Finset V} (hA : A ⊆ S)
    (hone : rankOn (colorGraph c j) A = 1) : A.card  ≤  t := by
  have hc := rank_one_clique _ hone
  have hind : (colorGraph c k).IsIndepSet (A : Set V) := by
    intro x hx y hy hxy he
    exact hjk ((hc hx hy hxy).2.symm.trans he.2)
  by_contra! hn
  obtain ⟨I,hi,hn⟩ := exists_subset_card_eq (s := A) (show t+1  ≤  A.card by omega)
  exact h.free I (hi.trans hA) ⟨hind.mono hi,hn⟩

/-- For rank-one parts the supporting linear bound has an exact triangular
remainder. Summing keeps those remainders in the edge budget. -/
theorem rank_partition_clique_deficits (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 0 < t) (P : Finset (Finset V))
    (hd : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hi : ∀ A ∈ P, RankInseparable G A)
    (hcap : ∀ A ∈ P, rankOn G A = 1 → A.card  ≤  t) :
    t*(P.biUnion id).card +
        (∑ A ∈ P.filter (fun A => rankOn G A = 1), (t-A.card+1).choose 2)  ≤ 
      blockEdges G (P.biUnion id) + (t.choose 2+1)*(∑ A ∈ P,rankOn G A) + (t-1)*P.card := by
  classical
  let D (A : Finset V) := if rankOn G A = 1 then (t-A.card+1).choose 2 else 0
  have per (A : Finset V) (hA : A ∈ P) :
      t*A.card + D A  ≤  blockEdges G A + (t.choose 2+1)*rankOn G A + (t-1) := by
    by_cases hrank : rankOn G A = 1
    · have hsize := hcap A hA hrank
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hsize
      have hcl := rank_one_clique _ hrank
      have hedge : blockEdges G A = A.card.choose 2 := by
        unfold blockEdges
        have top := (G.induce_eq_top).mpr hcl
        convert SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := A) using 1
        · congr 1
          apply Finset.ext
          intro e
          induction e using Sym2.inductionOn with
          | _ x y =>
            rw [mem_edgeFinset,mem_edgeFinset]
            change (G.induce (A : Set V)).Adj x y ↔ (⊤ : SimpleGraph A).Adj x y
            rw [top]
        · rw [Fintype.card_coe]
      simp only [D,hrank,ite_true,Nat.mul_one,hedge]
      rw [show t-A.card=b by omega]
      have hp := Nat.sub_add_cancel (show 1  ≤  t by omega)
      rw [hb] at hp ⊢
      nlinarith only [twice_choose_two A.card,twice_choose_two (A.card+b),twice_choose_two (b+1),hp]
    · simpa [D,hrank] using rank_density G A (hi A hA) t
  have hs := sum_le_sum per
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at hs
  have hc := card_biUnion hd
  simp only [id_eq] at hc
  have he := boundary_edge_count G (P.biUnion id) P Subset.rfl hd
  rw [hc,Finset.sum_filter,Nat.mul_comm (t-1)]
  change t*(∑ A ∈ P,A.card) + (∑ A ∈ P,D A)  ≤  _
  omega

private theorem foreign_budget_numeric {r t x y p W : ℕ}
    (ht : 2  ≤  t) (htr : t < r) (hp : p  ≤  r)
    (hx : r*(t*r+1)  ≤  x+(r.choose 2+1)*t+(r-1))
    (hy : x+(r-1)*y  ≤  (t*r+1).choose 2)
    (hd : t*(t*r+1)+W  ≤  y+(t.choose 2+1)*r+(t-1)*p) :
    2*(r-p)<t-1 ∧ W  ≤  t^2 := by
  let d := r-p
  have dp : d+p=r := Nat.sub_add_cancel hp
  obtain ⟨u, hu⟩ : ∃ u, t = u+2 := ⟨t-2,by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, r = t+v+1 := ⟨r-t-1,by omega⟩
  have heft := Nat.mul_le_mul_left (2*(r-1)) hd
  have Ck := congrArg (fun z => t*z) (twice_choose_two r)
  have Ct := congrArg (fun z => (r-1)*r*z) (twice_choose_two t)
  have hD : 2*(r-1)*(t-1)*d + 2*(r-1)*W + 3*r*t+2  ≤  r*t^2+4*t := by
    have m := congrArg (fun z => 2*(r-1)*(t-1)*z) dp
    have mk := congrArg (fun z => z*(t*r+1)) (Nat.sub_add_cancel (show 1 ≤ r by omega))
    have mt := congrArg (fun z => 2*(r-1)*r*z) (Nat.sub_add_cancel (show 1 ≤ t by omega))
    have mr := congrArg (fun z => z*(r*t^2+t)) (Nat.sub_add_cancel (show 1 ≤ r by omega))
    nlinarith only [heft,hx,hy,Ck,Ct,twice_choose_two (t*r+1),m,mk,mt,mr,
      Nat.sub_add_cancel (show 1 ≤ r by omega),Nat.sub_add_cancel (show 1 ≤ t by omega)]
  have hi : r*t^2+4*t < (r-1)*(t-1)*(t-1) + 3*r*t+2 := by
    rw [hv,hu]
    rw [show u+2+v+1-1=u+2+v by omega,show u+2-1=u+1 by omega]
    nlinarith only [Nat.zero_le (u*v),Nat.zero_le (u*u),Nat.zero_le v,Nat.zero_le u]
  have hh : 2*d < t-1 := by
    by_contra! hn
    have hm := Nat.mul_le_mul_left ((r-1)*(t-1)) hn
    nlinarith only [hD,hi,hm,Nat.zero_le ((r-1)*W)]
  refine ⟨hh,?_⟩
  by_contra! hn
  have hm := Nat.mul_le_mul_left (r-1) hn.le
  have sq : r*t^2+4*t < 2*(r-1)*t^2+3*r*t+2 := by
    rw [hv,hu]
    rw [show u+2+v+1-1=u+2+v by omega]
    nlinarith only [Nat.zero_le (u*u*u),Nat.zero_le (v*u*u),Nat.zero_le (u*u),Nat.zero_le (v*u),Nat.zero_le v,Nat.zero_le u]
  nlinarith only [hD,sq,hm,Nat.zero_le ((r-1)*(t-1)*d)]

/-- Every minimal obstruction admits a foreign color with almost r additive
rank parts. Its rank-one parts have bounded total triangular size deficit. -/
theorem MinimalObstruction.exists_foreign_rank_budget (h : MinimalObstruction c k t S)
    (ht : 2  ≤  t) (htr : t < r) (hb : Balanced c) :
    ∃ j : Fin r, j ≠ k ∧ ∃ P : Finset (Finset V), P.biUnion id = S ∧
      (↑P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ A ∈ P, RankInseparable (colorGraph c j) A) ∧
      (∑ A ∈ P, rankOn (colorGraph c j) A) = rankOn (colorGraph c j) S ∧
      rankOn (colorGraph c j) S  ≤  r ∧ 2*(r-P.card)<t-1 ∧
      (∀ A ∈ P, rankOn (colorGraph c j) A = 1 → A.card  ≤  t) ∧
      (∑ A ∈ P.filter (fun A => rankOn (colorGraph c j) A = 1), (t-A.card+1).choose 2)  ≤  t^2 := by
  classical
  let E (j : Fin r) := blockEdges (colorGraph c j) S
  let F := univ.erase k
  have hcF : F.card = r-1 := by simp [F]
  have hF : F.Nonempty := card_pos.mp (by rw [hcF]; omega)
  obtain ⟨j,hj,hmin⟩ := F.exists_min_image E hF
  have hjk := (mem_erase.mp hj).1
  obtain ⟨P,hu,hd,hi,hs⟩ := exists_rank_partition (colorGraph c j) S
  have rankcap : rankOn (colorGraph c j) S  ≤  r := by
    obtain ⟨I,_,hind,hcard⟩ := exists_max_indep (colorGraph c j) S
    by_contra! hlarge
    obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq (s:=I) (show r+1  ≤  I.card by omega)
    obtain ⟨x,hx,y,hy,hxy,he⟩ := hb J hc j
    exact hind (hJ hx) (hJ hy) hxy ⟨hxy,he⟩
  have cap (A : Finset V) (hA : A∈P) := h.foreign_rank_one_cap hjk ((biUnion_subset.mp hu.le) A hA)
  have hi' := rank_partition_clique_deficits _ (by omega : 0<t) P hd hi cap
  rw [hu,h.card_eq,hs] at hi'
  have hle := Nat.mul_le_mul_left (t.choose 2+1) rankcap
  have hp := sum_le_sum (s := P) (f := fun _ => 1) fun A hA => (hi A hA).rank_pos
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one,hs] at hp
  have low : F.card*E j  ≤  ∑ l ∈ F,E l := by simpa using sum_le_sum hmin
  have total := sum_color_edges (fun e : Sym2 S => c (Sym2.map Subtype.val e))
  simp_rw [←color_blockEdges_eq] at total
  change ∑ l,E l = (Fintype.card S).choose 2 at total
  rw [←sum_erase_add _ _ (mem_univ k),Fintype.card_coe,h.card_eq] at total
  have avg : E k+(r-1)*E j  ≤  (t*r+1).choose 2 := by
    rw [←hcF,←total,Nat.add_comm]
    exact Nat.add_le_add_right low _
  have key := h.rank_edge_bound (by omega : 0<r)
  obtain ⟨hparts,hdef⟩ := foreign_budget_numeric ht htr (hp.trans rankcap) key avg
    (hi'.trans (Nat.add_le_add_right (Nat.add_le_add_left hle _) _))
  exact ⟨j,hjk,P,hu,hd,hi,hs,rankcap,hparts,cap,hdef⟩

end Erdos617

-- ===== Erdos617.ClusterAmbiguity.lean =====


section

namespace Erdos617

open Finset SimpleGraph

/-- Each vertex close to a different row contributes d incident cross edges.
Counting their endpoints charges each stored edge at most twice. -/
theorem ambiguous_incidence_bound {V ι : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : ι → Finset V) (A : Finset V)
    (F : Finset (Sym2 V)) {d q : ℕ} (hrow : ∀ j, d+q  ≤  (B j).card)
    (hf : ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, G.Adj x y → s(x,y) ∈ F)
    (hA : ∀ x ∈ A, ∃ i j, i ≠ j ∧ x ∈ B i ∧
      ((B j).filter (fun y => ¬G.Adj x y)).card  ≤  q) :
    A.card*d  ≤  2*F.card := by
  classical
  have per (x : V) (hx : x ∈ A) : d  ≤  (F.filter (fun e => x ∈ e)).card := by
    obtain ⟨i,j,hij,hBi,hclose⟩ := hA x hx
    have hsplit := (B j).card_filter_add_card_filter_not (G.Adj x)
    have hsize := hrow j
    have mapped : ((B j).filter (G.Adj x)).map (Sym2.mkEmbedding x) ⊆
        F.filter (fun e => x ∈ e) := by
      intro e he
      obtain ⟨y,hy,rfl⟩ := mem_map.mp he
      obtain ⟨hyB,hxy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hf i j hij x hBi y hyB hxy,by simp⟩
    have hc := card_le_card mapped
    rw [card_map] at hc
    omega
  have perEdge (e : Sym2 V) : (A.filter (fun x => x ∈ e)).card  ≤  2 := by
    have sub : A.filter (fun x => x ∈ e) ⊆ e.toFinset :=
      fun _ hx => (Sym2.mem_toFinset).mpr (mem_filter.mp hx).2
    have hc := card_le_card sub
    rw [Sym2.card_toFinset] at hc
    split at hc <;> omega
  calc
    A.card*d = ∑ _ ∈ A, d := by simp
    _  ≤  ∑ x ∈ A, (F.filter (fun e => x ∈ e)).card := sum_le_sum per
    _ = ∑ e ∈ F, (A.filter (fun x => x ∈ e)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x e => x ∈ e)
    _  ≤  ∑ _ ∈ F, 2 := sum_le_sum fun e _ => perEdge e
    _ = 2*F.card := by simp [Nat.mul_comm]

end Erdos617

-- ===== Erdos617.ClusterAssignment.lean =====


section

namespace Erdos617

open Finset

/-- Assign every vertex to two distinct parts. If their respective costs are
at most L and q, the total cost of the assignments is at most |X|*(L+q). -/
theorem double_cluster_assignment {V ι : Type*} [Fintype ι] (X : Finset V)
    (cost : V → ι → ℕ) (L q : ℕ)
    (h : ∀ x ∈ X, ∃ i j, i ≠ j ∧ cost x i  ≤  L ∧ cost x j  ≤  q) :
    ∃ Y : ι → Finset V, (∀ i, Y i ⊆ X) ∧ (∑ i, (Y i).card) = 2*X.card ∧
      (∑ i, ∑ x ∈ Y i, cost x i)  ≤  X.card*(L+q) := by
  classical
  have pick (x : V) : ∃ J : Finset ι, x ∈ X →
      J.card = 2 ∧ (∑ i ∈ J, cost x i)  ≤  L+q := by
    by_cases hx : x ∈ X
    · obtain ⟨i,j,hij,hi,hj⟩ := h x hx
      refine ⟨{i,j},fun _ => ?_⟩
      simpa [hij] using Nat.add_le_add hi hj
    · exact ⟨∅,fun h => (hx h).elim⟩
  choose J cert using pick
  let Y (i : ι) := X.filter fun x => i ∈ J x
  have transpose (f : V → ι → ℕ) :
      (∑ i, ∑ x ∈ Y i, f x i) = ∑ x ∈ X, ∑ i ∈ J x, f x i := by
    simp_rw [Y, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← sum_filter]
    simp
  refine ⟨Y, fun _ => filter_subset .., ?_, ?_⟩
  · have counted := transpose (fun _ _ => 1)
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one] at counted
    rw [counted,sum_congr rfl (fun x hx => (cert x hx).1)]
    simp [Nat.mul_comm]
  · rw [transpose]
    simpa using sum_le_sum (fun x hx => (cert x hx).2)

end Erdos617

-- ===== Erdos617.ClusterMultiplicity.lean =====


section

namespace Erdos617

open SimpleGraph Finset

theorem enlarged_clique_budget {V : Type*} [DecidableEq V] {r : ℕ}
    (c : Sym2 V → Fin r) (hb : Balanced c) (k : Fin r) (B Y : Finset V)
    (hc : (colorGraph c k).IsClique (B : Set V)) (hd : Disjoint B Y) :
    (r-1)*(B.card+Y.card)  ≤  (r-1)*r +
      (∑ x ∈ Y, (B.filter fun y => ¬(colorGraph c k).Adj x y).card) + Y.card^2 := by
  classical
  let miss (x : V) := B.filter fun y => ¬ (colorGraph c k).Adj x y
  let colors (x : V) := ((miss x) ∪ Y).image fun y => c s(x,y)
  let hit (j : Fin r) := Y.filter fun x => j ∈ colors x
  let F := univ.erase k
  have cover (j : Fin r) (hj : j ∈ F) : B.card+Y.card  ≤  r+(hit j).card := by
    have hjk := (mem_erase.mp hj).1
    have hs : hit j ⊆ B ∪ Y := (filter_subset ..).trans subset_union_right
    have hc' : ((B ∪ Y) \ hit j).card  ≤  r := by
      by_contra! hlarge
      obtain ⟨T,hT,hn⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hlarge)
      obtain ⟨u,hu,v,hv,huv,he⟩ := hb T hn j
      obtain ⟨huBY,huH⟩ := mem_sdiff.mp (hT hu)
      obtain ⟨hvBY,hvH⟩ := mem_sdiff.mp (hT hv)
      have spoke (x y : V) (hx : x ∈ Y) (hy : y ∈ B ∪ Y) (hxy : c s(x,y)=j) :
          x ∈ hit j := by
        refine mem_filter.mpr ⟨hx, mem_image.mpr ⟨y, ?_, hxy⟩⟩
        rcases mem_union.mp hy with hy | hy
        · exact mem_union_left _ (mem_filter.mpr ⟨hy, fun e => hjk (hxy.symm.trans e.2)⟩)
        · exact mem_union_right _ hy
      rcases mem_union.mp huBY with huB | huY
      · rcases mem_union.mp hvBY with hvB | hvY
        · exact hjk (he.symm.trans (hc huB hvB huv).2)
        · exact hvH (spoke v u hvY huBY (by rwa [Sym2.eq_swap]))
      · exact huH (spoke u v huY hvBY he)
    have hn := card_sdiff_add_card_eq_card hs
    rw [card_union_of_disjoint hd] at hn
    omega
  have hsum := sum_le_sum (s := F) cover
  have hcnt : (∑ j ∈ F, (hit j).card) =
      ∑ x ∈ Y, (F.filter fun j => j ∈ colors x).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun j x => j ∈ colors x)
  have hstep (x : V) (_ : x ∈ Y) :
      (F.filter fun j => j ∈ colors x).card  ≤  (miss x).card+Y.card := by
    have subset : (F.filter fun j => j ∈ colors x) ⊆ colors x := fun _ h => (mem_filter.mp h).2
    exact (card_le_card subset).trans (card_image_le.trans (card_union_le ..))
  have hi := sum_le_sum (s := Y) hstep
  have hf : F.card = r-1 := by simp [F]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hf, Nat.cast_id] at hsum hi
  rw [hcnt] at hsum
  change (r-1)*(B.card+Y.card)  ≤  _+(∑ x ∈ Y,(miss x).card)+Y.card^2
  rw [pow_two, Nat.mul_add]
  omega

/-- Assigning exceptions to several cliques gives an additional r−1 required
foreign-color incidences for each membership beyond the first. -/
theorem cluster_multiplicity_capacity {V ι : Type*} [DecidableEq V] [Fintype ι] {r t D H : ℕ}
    (c : Sym2 V → Fin r) (hb : Balanced c) (k : Fin r)
    (B : ι → Finset V) (X : Finset V) (Y : ι → Finset V) (ht : Fintype.card ι = t)
    (hc : ∀ i, (colorGraph c k).IsClique (B i : Set V)) (hdis : ∀ i, Disjoint (B i) (Y i))
    (hcover : t*r+1  ≤  (∑ i, (B i).card)+X.card) (hY : ∀ i, Y i ⊆ X) (hX : X.card  ≤  D)
    (hlower : X.card+H  ≤  ∑ i, (Y i).card) (hupper : (∑ i, (Y i).card)  ≤  2*D) :
    (r-1)*(1+H)  ≤  (∑ i, ∑ x ∈ Y i,
        ((B i).filter fun y => ¬(colorGraph c k).Adj x y).card)+2*D^2 := by
  have per := sum_le_sum (s := univ) fun i _ =>
    enlarged_clique_budget c hb k (B i) (Y i) (hc i) (hdis i)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, ht, nsmul_eq_mul,
    Nat.cast_id] at per
  have pairs : (∑ i, (Y i).card^2)  ≤  2*D^2 := by
    have each (i : ι) (_ : i ∈ univ) : (Y i).card^2  ≤  D*(Y i).card := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ ((card_le_card (hY i)).trans hX)
    have hp := sum_le_sum (s := univ) each
    rw [← mul_sum] at hp
    nlinarith only [hp,Nat.mul_le_mul_left D hupper]
  have demand := Nat.mul_le_mul_left (r-1)
    (show t*r+1+H  ≤  (∑ i, (B i).card)+(∑ i, (Y i).card) by omega)
  nlinarith only [per, pairs, demand]

end Erdos617

-- ===== Erdos617.SparseTransversal.lean =====


section

namespace Erdos617

open Finset Function SimpleGraph

/-- A family of assignments fixing two different coordinates occupies at most
one out of every `m²` assignments. Varying those two coordinates is injective. -/
private theorem two_fixed_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (B : Finset (ι → Fin m)) {i j : ι} (hij : i ≠ j) {a b : Fin m}
    (hfix : ∀ σ ∈ B, σ i = a ∧ σ j = b) :
    B.card * m^2  ≤  Fintype.card (ι → Fin m) := by
  classical
  let code (w : B × Fin m × Fin m) :=
    Function.update (Function.update w.1.val i w.2.1) j w.2.2
  have hinj : Function.Injective code := by
    rintro ⟨σ, u, v⟩ ⟨τ, u', v'⟩ heq
    have hu : u = u' := by simpa [code, Function.update_of_ne hij] using congrFun heq i
    have hv : v = v' := by simpa [code] using congrFun heq j
    have hστ : σ = τ := by
      apply Subtype.ext
      funext k
      by_cases hki : k = i
      · subst k
        exact (hfix σ.val σ.prop).1.trans (hfix τ.val τ.prop).1.symm
      by_cases hkj : k = j
      · subst k
        exact (hfix σ.val σ.prop).2.trans (hfix τ.val τ.prop).2.symm
      simpa [code, Function.update_of_ne hki, Function.update_of_ne hkj] using congrFun heq k
    simp [hστ, hu, hv]
  simpa [pow_two] using Fintype.card_le_of_injective code hinj

/-- If every block has at least `m` vertices and all graph edges between
different blocks belong to a set of fewer than `m²` edges, then the
blocks admit an independent transversal. -/
theorem sparse_independent_transversal {V ι : Type*} [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) (X : ι → Finset V)
    (hd : Pairwise (fun i j => Disjoint (X i) (X j))) (F : Finset (Sym2 V))
    {m : ℕ} (hm : 0 < m) (hsize : ∀ i, m  ≤  (X i).card)
    (hcover : ∀ i j, i ≠ j → ∀ x ∈ X i, ∀ y ∈ X j, G.Adj x y → s(x,y) ∈ F)
    (hsmall : F.card < m^2) :
    ∃ f : ι → V, (∀ i, f i ∈ X i) ∧ ∀ i j, i ≠ j → ¬G.Adj (f i) (f j) := by
  classical
  have hex (i : ι) : ∃ g : Fin m ↪ V, Set.range g ⊆ X i :=
    Function.Embedding.exists_of_card_le_finset (by simpa using hsize i)
  choose g hg using hex
  have hmem (i : ι) (a : Fin m) : g i a ∈ X i := hg i ⟨a, rfl⟩
  have hcoord {i j : ι} {a b : Fin m} (he : g i a = g j b) : i = j ∧ a = b := by
    have h : i = j := by
      by_contra hn
      exact Finset.disjoint_left.mp (hd hn) (hmem i a) (he ▸ hmem j b)
    subst j
    exact ⟨rfl, (g i).injective he⟩
  let bad (e : Sym2 V) := (univ : Finset (ι → Fin m)).filter fun σ =>
    ∃ i j, i ≠ j ∧ s(g i (σ i), g j (σ j)) = e
  have hcount (e : Sym2 V) : (bad e).card * m^2  ≤  Fintype.card (ι → Fin m) := by
    by_cases hb : (bad e).Nonempty
    · obtain ⟨σ, hσ⟩ := hb
      obtain ⟨i, j, hij, he⟩ := (mem_filter.mp hσ).2
      have fixed {k : ι} {a : Fin m} (ha : g k a ∈ e) (τ : ι → Fin m) (hτ : τ ∈ bad e) :
          τ k = a := by
        obtain ⟨p, q, _, hpq⟩ := (mem_filter.mp hτ).2
        rw [← hpq] at ha
        rcases Sym2.mem_iff'.mp ha with h | h
        · obtain ⟨rfl, hval⟩ := hcoord h
          exact hval.symm
        · obtain ⟨rfl, hval⟩ := hcoord h
          exact hval.symm
      apply two_fixed_coordinates (bad e) hij (a := σ i) (b := σ j)
      exact fun τ hτ => ⟨fixed (he ▸ by simp) τ hτ, fixed (he ▸ by simp) τ hτ⟩
    · simp [not_nonempty_iff_eq_empty.mp hb]
  by_contra hn
  have hcov : (univ : Finset (ι → Fin m)) ⊆ F.biUnion bad := by
    intro σ _
    by_contra havoid
    apply hn
    refine ⟨fun i => g i (σ i), fun i => hmem i _, ?_⟩
    intro i j hij hadj
    exact havoid (mem_biUnion.mpr ⟨_, hcover i j hij _ (hmem i _) _ (hmem j _) hadj,
      mem_filter.mpr ⟨mem_univ σ, i, j, hij, rfl⟩⟩)
  have htot : Fintype.card (ι → Fin m)  ≤  ∑ e ∈ F, (bad e).card := by
    simpa using (card_le_card hcov).trans card_biUnion_le
  have hlim := sum_le_sum (s := F) fun e _ => hcount e
  rw [← sum_mul, sum_const, nsmul_eq_mul] at hlim
  have hpos : 0 < Fintype.card (ι → Fin m) := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hm⟩⟩
  have hlt := Nat.mul_lt_mul_of_pos_right hsmall hpos
  rw [Nat.mul_comm (m^2)] at hlt
  exact (not_lt_of_ge ((Nat.mul_le_mul_right (m^2) htot).trans hlim)) hlt

end Erdos617

-- ===== Erdos617.ClusterProximity.lean =====


section

namespace Erdos617

open Finset SimpleGraph

/-- Every outside vertex misses only a few vertices of at least one block.
Otherwise its nonneighbors admit an independent transversal, which extends
to a forbidden independent set by adding the outside vertex. -/
theorem MinimalObstruction.exists_close_block {V ι : Type*} [DecidableEq V] [Fintype ι]
    {r t : ℕ} {c : Sym2 V → Fin r} {k : Fin r} {S : Finset V}
    (h : MinimalObstruction c k t S) (B : ι → Finset V) (ht : Fintype.card ι = t)
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (hBS : ∀ i, B i ⊆ S)
    (F : Finset (Sym2 V))
    (hf : ∀ i j, i ≠ j → ∀ u ∈ B i, ∀ v ∈ B j, (colorGraph c k).Adj u v → s(u,v) ∈ F)
    {x : V} (hx : x ∈ S \ univ.biUnion B) :
    ∃ i, ((B i).filter (fun y => ¬(colorGraph c k).Adj x y)).card  ≤  Nat.sqrt F.card := by
  classical
  let G := colorGraph c k
  let N (i : ι) := (B i).filter (fun y => ¬G.Adj x y)
  by_contra! hlarge
  have hdis : Pairwise (fun i j => Disjoint (N i) (N j)) :=
    fun i j hne => (hd hne).mono (filter_subset ..) (filter_subset ..)
  obtain ⟨f, hmem, hfree⟩ := sparse_independent_transversal G N hdis F
    (Nat.succ_pos _) (fun i => Nat.succ_le_of_lt (hlarge i))
    (fun i j hij u hu v hv => hf i j hij u (mem_filter.mp hu).1 v (mem_filter.mp hv).1)
    (Nat.lt_succ_sqrt' F.card)
  let I := univ.image f
  have inj : Function.Injective f := by
    intro i j he
    by_contra hn
    exact disjoint_left.mp (hdis hn) (hmem i) (he ▸ hmem j)
  have hIS : I ⊆ S := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact hBS i (mem_filter.mp (hmem i)).1
  have hi : G.IsIndepSet (I : Set V) := by
    intro u hu v hv huv hadj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    exact hfree i j (fun h => huv (congrArg f h)) hadj
  have hxi : x ∉ I := by
    intro hxI
    obtain ⟨i, _, he⟩ := mem_image.mp hxI
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i, mem_univ i, he ▸ (mem_filter.mp (hmem i)).1⟩)
  apply h.free (insert x I) (insert_subset (mem_sdiff.mp hx).1 hIS)
  refine ⟨independent_insert_of_nonadjacent G hi x ?_, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp (hmem i)).2
  · rw [card_insert_of_notMem hxi, show I.card = t by simp [I, card_image_of_injective _ inj, ht]]

end Erdos617

-- ===== Erdos617.ClusterSingles.lean =====


section

namespace Erdos617

open Finset SimpleGraph

/-- Vertices in S with at most q nonneighbors in block i and more than q
nonneighbors in each other block. -/
noncomputable def singleBlock {V ι : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : ι → Finset V) (q : ℕ) (S : Finset V) (i : ι) : Finset V := by
  classical
  exact S.filter fun x => ((B i).filter fun z => ¬ G.Adj x z).card  ≤  q ∧
    ∀ j, j ≠ i → q < ((B j).filter fun z => ¬ G.Adj x z).card

theorem mem_singleBlock {V ι : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : ι → Finset V} {q : ℕ} {S : Finset V} {i : ι} {x : V} :
    x ∈ singleBlock G B q S i ↔ x ∈ S ∧
      ((B i).filter fun z => ¬ G.Adj x z).card  ≤  q ∧
      ∀ j, j ≠ i → q < ((B j).filter fun z => ¬ G.Adj x z).card := by
  classical
  simp only [singleBlock, mem_filter]

/-- Two vertices uniquely close to one block must be adjacent. Otherwise
the remaining blocks have a transversal of common nonneighbors, giving a
forbidden independent set together with these two vertices. -/
theorem MinimalObstruction.singleBlock_isClique {V ι : Type*} [DecidableEq V] [Fintype ι]
    {r t : ℕ} {c : Sym2 V → Fin r} {k : Fin r} {S : Finset V}
    (h : MinimalObstruction c k t S) (B : ι → Finset V) (ht : Fintype.card ι = t)
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (hBS : ∀ i, B i ⊆ S)
    (hsize : ∀ i, (B i).card  ≤  r) (F : Finset (Sym2 V))
    (hcross : ∀ i j, i ≠ j → ∀ u ∈ B i, ∀ v ∈ B j, (colorGraph c k).Adj u v → s(u,v) ∈ F)
    {q : ℕ} (hscale : r + Nat.sqrt F.card + 3  ≤  2*q) (i : ι) :
    (colorGraph c k).IsClique (singleBlock (colorGraph c k) B q S i : Set V) := by
  classical
  let G := colorGraph c k
  intro x hx y hy hxy
  by_contra hnot
  obtain ⟨hxS, _, hxfar⟩ := (mem_singleBlock G).mp hx
  obtain ⟨hyS, _, hyfar⟩ := (mem_singleBlock G).mp hy
  let K := (univ : Finset ι).erase i
  let N (v : V) (j : K) := (B j.val).filter fun z => ¬ G.Adj v z
  let Y (j : K) := (((N x j ∩ N y j).erase x).erase y)
  have hYsub (j : K) : Y j ⊆ B j.val :=
    (erase_subset ..).trans ((erase_subset ..).trans (inter_subset_left.trans (filter_subset ..)))
  have hYcard (j : K) : Nat.sqrt F.card+1  ≤  (Y j).card := by
    have hxj : q < (N x j).card := hxfar j (mem_erase.mp j.prop).1
    have hyj : q < (N y j).card := hyfar j (mem_erase.mp j.prop).1
    have hu : (N x j ∪ N y j).card  ≤  r :=
      (card_le_card (union_subset (filter_subset ..) (filter_subset ..))).trans (hsize j)
    have hc := card_union_add_card_inter (N x j) (N y j)
    have hex := (N x j ∩ N y j).pred_card_le_card_erase (a := x)
    have hey := ((N x j ∩ N y j).erase x).pred_card_le_card_erase (a := y)
    dsimp [Y]
    omega
  have hdis : Pairwise (fun j l => Disjoint (Y j) (Y l)) :=
    fun j l hjl => (hd (fun he => hjl (Subtype.ext he))).mono (hYsub j) (hYsub l)
  obtain ⟨f, hmem, hind⟩ := sparse_independent_transversal G Y hdis F
    (Nat.succ_pos _) hYcard
    (fun j l hjl u hu v hv => hcross j l (fun he => hjl (Subtype.ext he))
      u (hYsub j hu) v (hYsub l hv)) (Nat.lt_succ_sqrt' F.card)
  let I := univ.image f
  have hf : Function.Injective f := by
    intro j l he
    by_contra hn
    exact disjoint_left.mp (hdis hn) (hmem j) (he ▸ hmem l)
  have hi : G.IsIndepSet (I : Set V) := by
    intro u hu v hv huv
    obtain ⟨j, _, rfl⟩ := mem_image.mp hu
    obtain ⟨l, _, rfl⟩ := mem_image.mp hv
    exact hind j l (fun he => huv (congrArg f he))
  have hinfo {z : V} (hz : z ∈ I) :
      z ∈ S ∧ z ≠ x ∧ z ≠ y ∧ ¬G.Adj x z ∧ ¬G.Adj y z := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hz
    have h := hmem j
    obtain ⟨hzy, hz'⟩ := mem_erase.mp h
    obtain ⟨hzx, hz'⟩ := mem_erase.mp hz'
    obtain ⟨hz1, hz2⟩ := mem_inter.mp hz'
    exact ⟨hBS j (hYsub j h), hzx, hzy, (mem_filter.mp hz1).2, (mem_filter.mp hz2).2⟩
  have hxI : x ∉ I := fun hz => (hinfo hz).2.1 rfl
  have hyI : y ∉ insert x I := fun hz => (mem_insert.mp hz).elim hxy.symm
    (fun h => (hinfo h).2.2.1 rfl)
  have hIx := independent_insert_of_nonadjacent G hi x (fun _ hz => (hinfo hz).2.2.2.1)
  apply h.free (insert y (insert x I)) (insert_subset hyS (insert_subset hxS (fun _ hz => (hinfo hz).1)))
  refine ⟨independent_insert_of_nonadjacent G hIx y ?_, ?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact fun hadj => hnot hadj.symm
    · exact (hinfo hz).2.2.2.2
  · have hIcard : I.card + 1 = t := by
      simpa [I, card_image_of_injective _ hf, Fintype.card_coe, K, ht] using
        congrArg (· = t) (card_erase_add_one (mem_univ i))
    rw [card_insert_of_notMem hyI, card_insert_of_notMem hxI]
    omega

theorem clique_misses_at_most_one {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {A : Finset V} (hcl : G.IsClique (A : Set V)) {x : V} (hx : x ∈ A) :
    (A.filter (fun y => ¬G.Adj x y)).card  ≤  1 := by
  have hsub : A.filter (fun y => ¬G.Adj x y) ⊆ {x} := by
    intro y hy
    obtain ⟨hyA, hn⟩ := mem_filter.mp hy
    exact mem_singleton.mpr (by by_contra h; exact hn (hcl hx hyA (Ne.symm h)))
  simpa using card_le_card hsub

variable {V ι : Type*} [DecidableEq V] [Fintype ι]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (B : ι → Finset V) (S : Finset V)
variable {q v : ℕ}

/-- A vertex from the original blocks can be assigned only to a block containing
it, since it misses at most itself in every clique containing it. -/
theorem singleBlock_subset_original_union_exceptions
    (hcl : ∀ i, G.IsClique (B i : Set V)) (hq : 1  ≤  q) (i : ι) :
    singleBlock G B q S i ⊆ B i ∪ (S \ univ.biUnion B) := by
  classical
  intro x hx
  obtain ⟨hxS, _, hfar⟩ := (mem_singleBlock G).mp hx
  by_cases h : x ∈ univ.biUnion B
  · obtain ⟨j, _, hj⟩ := mem_biUnion.mp h
    have heq : j = i := by
      by_contra hji
      exact (not_lt_of_ge ((clique_misses_at_most_one G (hcl j) hj).trans hq)) (hfar j hji)
    exact mem_union_left _ (heq ▸ hj)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hxS,h⟩)

theorem singleBlock_missed_le (hcl : ∀ i, G.IsClique (B i : Set V))
    (hq : 1  ≤  q) (i : ι) (x : V) :
    ((singleBlock G B q S i).filter (fun y => ¬G.Adj x y)).card  ≤ 
      ((B i).filter (fun y => ¬G.Adj x y)).card + (S \ univ.biUnion B).card := by
  classical
  have hsub : (singleBlock G B q S i).filter (fun y => ¬G.Adj x y) ⊆
      ((B i).filter (fun y => ¬G.Adj x y)) ∪ (S \ univ.biUnion B) := by
    intro y hy
    obtain ⟨hy, hmiss⟩ := mem_filter.mp hy
    rcases mem_union.mp (singleBlock_subset_original_union_exceptions G B S hcl hq i hy)
      with hb | he
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,hmiss⟩)
    · exact mem_union_right _ he
  exact (card_le_card hsub).trans (card_union_le ..)

private theorem other_close_of_unassigned (i : ι) (x : V)
    (hx : x ∈ S \ univ.biUnion (singleBlock G B q S))
    (hclose : ((B i).filter (fun y => ¬G.Adj x y)).card  ≤  q) :
    ∃ j, j ≠ i ∧ ((B j).filter (fun y => ¬G.Adj x y)).card  ≤  q := by
  classical
  by_contra! hall
  exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i, mem_univ i,
    (mem_singleBlock G).mpr ⟨(mem_sdiff.mp hx).1, hclose, hall⟩⟩)

/-- An unassigned vertex lying in one original row must be close to another row. -/
theorem ambiguous_in_row_has_other (hcl : ∀ i, G.IsClique (B i : Set V)) (hq : 1  ≤  q)
    (i : ι) (x : V) (hx : x ∈ S \ univ.biUnion (singleBlock G B q S)) (hxi : x ∈ B i) :
    ∃ j, j ≠ i ∧ ((B j).filter (fun y => ¬G.Adj x y)).card  ≤  q :=
  other_close_of_unassigned G B S i x hx ((clique_misses_at_most_one G (hcl i) hxi).trans hq)

/-- If every vertex is close to some original block, an unassigned vertex
is close to two different enlarged blocks, allowing for the exceptions. -/
theorem ambiguous_has_two_close_singles (hcl : ∀ i, G.IsClique (B i : Set V))
    (hq : 1  ≤  q) (hvq : v  ≤  q)
    (hnear : ∀ x ∈ S, ∃ i, ((B i).filter (fun y => ¬G.Adj x y)).card  ≤  v)
    (x : V) (hx : x ∈ S \ univ.biUnion (singleBlock G B q S)) :
    ∃ i j, i ≠ j ∧
      ((singleBlock G B q S i).filter (fun y => ¬G.Adj x y)).card  ≤  v+(S \ univ.biUnion B).card ∧
      ((singleBlock G B q S j).filter (fun y => ¬G.Adj x y)).card  ≤  q+(S \ univ.biUnion B).card := by
  obtain ⟨i, hi⟩ := hnear x (mem_sdiff.mp hx).1
  obtain ⟨j, hji, hj⟩ := other_close_of_unassigned G B S i x hx (hi.trans hvq)
  exact ⟨i,j,hji.symm, (singleBlock_missed_le G B S hcl hq i x).trans (Nat.add_le_add_right hi _),
    (singleBlock_missed_le G B S hcl hq j x).trans (Nat.add_le_add_right hj _)⟩

end Erdos617

-- ===== Erdos617.ManyCliqueBlocks.lean =====


section

namespace Erdos617

open Finset SimpleGraph

private theorem pack_good_blocks {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (bs : List (TransversalBlock V))
    (hv : BlockTransversalValid G bs)
    (hgood : ∀ b ∈ bs, blockGap t b.vertices.card = 0 → b.cost = 0 → G.IsNClique t b.vertices) :
    ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ A ∈ P, A ⊆ blockVertices bs ∧ G.IsNClique t A) ∧
      bs.length  ≤  P.card + (bs.map (fun b => blockGap t b.vertices.card)).sum +
        (bs.map (·.cost)).sum := by
  classical
  induction bs with
  | nil => exact ⟨∅, by simp, by simp, by simp⟩
  | cons b bs ih =>
    obtain ⟨hd, hpiv, _, _, _, htail⟩ := hv
    obtain ⟨P, hdis, hall, hn⟩ := ih htail (fun c hc => hgood c (List.mem_cons_of_mem _ hc))
    have hdisj (A : Finset V) (hA : A ∈ P) : Disjoint b.vertices A :=
      hd.mono_right (hall A hA).1
    have hkeep (A : Finset V) (hA : A ∈ P) :
        A ⊆ blockVertices (b :: bs) ∧ G.IsNClique t A :=
      ⟨(hall A hA).1.trans subset_union_right, (hall A hA).2⟩
    by_cases h : G.IsNClique t b.vertices
    · have hfresh : b.vertices ∉ P := fun hP => disjoint_left.mp (hdisj _ hP) hpiv hpiv
      refine ⟨insert b.vertices P, ?_, ?_, ?_⟩
      · intro A ha B hb hab
        rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
        · exact (hab rfl).elim
        · exact hdisj _ hb
        · exact (hdisj _ ha).symm
        · exact hdis ha hb hab
      · intro A ha
        rcases mem_insert.mp ha with rfl | ha
        · exact ⟨subset_union_left, h⟩
        · exact hkeep A ha
      · simp only [card_insert_of_notMem hfresh, List.length_cons, List.map_cons, List.sum_cons]
        omega
    · refine ⟨P, hdis, hkeep, ?_⟩
      have hbad := hgood b List.mem_cons_self
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      by_cases hg : blockGap t b.vertices.card = 0
      · have hc : b.cost ≠ 0 := fun hc => h (hbad hg hc)
        omega
      · omega

/-- A graph near the minimum edge count contains many disjoint full-sized
cliques when both its independence number and its clique number are bounded. -/
theorem many_clique_blocks {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a t : ℕ} (ht : 2  ≤  t)
    (hN : Fintype.card V = t*a+1) (hα : G.IndepSetFree (a+1)) (hω : G.CliqueFree (t+1))
    (he : G.edgeFinset.card  ≤  a*t.choose 2+t^2) :
    ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ C ∈ P, G.IsNClique t C) ∧ a  ≤  P.card+t^2 := by
  classical
  obtain ⟨bs, _, hv, hsize, hcost, hholes, _⟩ := exists_greedyBlocks G
  obtain ⟨I, _, hI⟩ := independent_pivots G bs hv
  have hlen : bs.length  ≤  a := by
    by_contra! h
    obtain ⟨J, hJI, hJ⟩ := exists_subset_card_eq (s := I)
      (show a+1  ≤  I.card by rw [hI.card_eq]; omega)
    exact hα J ⟨hI.isIndepSet.mono hJI, hJ⟩
  let sizes := bs.map (fun b => b.vertices.card)
  have ha := total_block_gap_bound sizes a t (bs.map (fun b => b.cost)).sum ht
    (by simpa [sizes] using hlen) (by simpa [sizes, hN] using hsize)
    (by simpa [sizes, List.map_map, Function.comp_def, hcost] using he)
  simp only [sizes, List.map_map, Function.comp_def, List.length_map] at ha
  have hzero (b : TransversalBlock V) (hb : b ∈ bs) (hg : blockGap t b.vertices.card = 0)
      (hc : b.cost = 0) : G.IsNClique t b.vertices := by
    have hholes0 := hholes b hb
    rw [← card_inducedEdgeSet, hc] at hholes0
    have hcl : G.IsClique (b.vertices : Set V) := by
      intro x hx y hy hxy
      by_contra hnot
      have hedge : s(x,y) ∈ inducedEdgeSet Gᶜ b.vertices :=
        (mem_inducedEdgeSet _).mpr ⟨hx,hy,hxy,hnot⟩
      have := card_pos.mpr ⟨s(x,y), hedge⟩
      omega
    have hlow := (blockGap_spec t b.vertices.card).2
    have hhigh : b.vertices.card  ≤  t := by
      by_contra! h
      obtain ⟨J, hJ, hcard⟩ := exists_subset_card_eq (s := b.vertices) h
      exact hω J ⟨hcl.subset hJ, hcard⟩
    exact ⟨hcl, by omega⟩
  obtain ⟨P, hd, hP, hc⟩ := pack_good_blocks G t bs hv hzero
  exact ⟨P, hd, fun C hC => (hP C hC).2, by omega⟩

end Erdos617

-- ===== Erdos617.LowCostSet.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {r t : ℕ} {c : Sym2 V → Fin r} {k : Fin r} {S : Finset V}

private theorem upper_count (r t x y : ℕ) (hr : 0 < r)
    (hl : (r-1)*(r*t.choose 2)  ≤  y) (hs : y+x = (t*r+1).choose 2) :
    2*x  ≤  (t*r+1)*r + r*t^2 := by
  obtain ⟨m,rfl⟩ : ∃ m, r=m+1 := ⟨r-1,by omega⟩
  rw [Nat.add_sub_cancel] at hl
  have h := congrArg (fun z => m*(m+1)*z) (twice_choose_two t)
  nlinarith only [hl, hs, h, twice_choose_two (t*(m+1)+1), Nat.zero_le m]

/-- The other colors' Turán bounds limit the number of edge incidences in the obstruction color. -/
theorem MinimalObstruction.twice_edges_le (h : MinimalObstruction c k t S)
    (hr : 0 < r) (hb : Balanced c) :
    2*blockEdges (colorGraph c k) S  ≤  r*S.card+r*t^2 := by
  classical
  let cp : Sym2 S → Fin r := fun e => c (Sym2.map Subtype.val e)
  let E (j : Fin r) := (colorGraph cp j).edgeFinset.card
  have lower (j : Fin r) : r*t.choose 2  ≤  E j :=
    (Nat.le_add_right _ t).trans (induced_color_edge_count_of_balanced hr c hb S h.card_eq j)
  have hl := sum_le_sum (s := univ.erase k) fun j _ => lower j
  simp only [sum_const, card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id] at hl
  have hs := sum_color_edges cp
  change (∑ j, E j) = (Fintype.card S).choose 2 at hs
  rw [← sum_erase_add _ _ (mem_univ k),Fintype.card_coe,h.card_eq] at hs
  have hu := upper_count r t (E k) _ hr hl hs
  have he : E k = blockEdges (colorGraph c k) S := (color_blockEdges_eq S c k).symm
  simpa only [he, ← h.card_eq, Nat.mul_comm S.card r] using hu

/-- The total degree excess over r is at most r*t². -/
theorem MinimalObstruction.excess_le (h : MinimalObstruction c k t S)
    (hr : 0 < r) (hb : Balanced c) :
    (∑ x ∈ S, ((S.filter ((colorGraph c k).Adj x)).card-r))  ≤  r*t^2 := by
  have hu := h.twice_edges_le hr hb
  rw [← block_degree_sum, Nat.mul_comm r S.card] at hu
  have heq : (∑ x ∈ S, ((S.filter ((colorGraph c k).Adj x)).card-r)) + S.card*r =
      ∑ x ∈ S, (S.filter ((colorGraph c k).Adj x)).card := by
    rw [show S.card*r = ∑ _ ∈ S,r by simp, ← sum_add_distrib]
    exact sum_congr rfl fun x hx => Nat.sub_add_cancel (h.degree_ge x hx)
  omega

/-- A maximum independent set can be chosen entirely among vertices of degree
at most r+t² inside the obstruction. -/
theorem MinimalObstruction.exists_independent_degree_le (h : MinimalObstruction c k t S)
    (hr : 0 < r) (hb : Balanced c) :
    ∃ I ⊆ S, (colorGraph c k).IsNIndepSet t I ∧
      ∀ x ∈ I, (S.filter ((colorGraph c k).Adj x)).card  ≤  r+t^2 := by
  classical
  let e (x : V) := (S.filter ((colorGraph c k).Adj x)).card-r
  let H := S.filter fun x => t^2 < e x
  have hHS : H ⊆ S := filter_subset ..
  have hi : H.card*(t^2+1)  ≤  r*t^2 := calc
    _ = ∑ _ ∈ H, (t^2+1) := by simp
    _  ≤  ∑ x ∈ H, e x := sum_le_sum fun x hx => (mem_filter.mp hx).2
    _  ≤  ∑ x ∈ S, e x := sum_le_sum_of_subset hHS
    _  ≤  r*t^2 := h.excess_le hr hb
  have hfew : H.card < r := by
    by_contra! hmany
    have hx := Nat.mul_le_mul_right (t^2+1) hmany
    rw [Nat.mul_add, Nat.mul_one] at hx
    omega
  have ht := h.pos
  have hprod : (t-1)*r+r=t*r := by rw [← Nat.succ_mul, show (t-1).succ=t by omega]
  have hsize : (t-1)*r+1  ≤  (S \ H).card := by
    rw [card_sdiff_of_subset hHS,h.card_eq]
    omega
  obtain ⟨W,hW,hWcard⟩ := exists_subset_card_eq hsize
  obtain ⟨I,hI,hind⟩ := h.smaller (t-1) (by omega) W (hW.trans sdiff_subset) hWcard
  rw [Nat.sub_add_cancel ht] at hind
  refine ⟨I,hI.trans (hW.trans sdiff_subset),hind,?_⟩
  intro x hx
  obtain ⟨hS, hn⟩ := mem_sdiff.mp (hW (hI hx))
  have bound : e x  ≤  t^2 := le_of_not_gt fun hl => hn (mem_filter.mpr ⟨hS,hl⟩)
  dsimp [e] at bound
  omega

/-- A version with the weaker degree cap 2t² above r. -/
theorem MinimalObstruction.exists_low_degree_independent (h : MinimalObstruction c k t S)
    (hr : 0 < r) (hb : Balanced c) :
    ∃ I ⊆ S, (colorGraph c k).IsNIndepSet t I ∧
      ∀ x ∈ I, (S.filter ((colorGraph c k).Adj x)).card  ≤  r+2*t^2 := by
  obtain ⟨I,hI,hi,hd⟩ := h.exists_independent_degree_le hr hb
  exact ⟨I,hI,hi,fun x hx => by have := hd x hx; omega⟩

end Erdos617

-- ===== Erdos617.CheapClique.lean =====


section

namespace Erdos617

open Finset SimpleGraph

private theorem least_foreign_bound (r t x y : ℕ) (hr : 3  ≤  r)
    (hx : (t*r+1)*r  ≤  2*x) (hy : (r-1)*y+x  ≤  (t*r+1).choose 2) :
    y  ≤  r*t.choose 2+t^2 := by
  obtain ⟨m,rfl⟩ : ∃ m, r=m+3 := ⟨r-3,by omega⟩
  rw [show m+3-1=m+2 by omega] at hy
  by_contra! hlarge
  have hm := Nat.mul_le_mul_left (m+2) hlarge.le
  have hchoose := congrArg (fun z => (m+2)*(m+3)*z) (twice_choose_two t)
  nlinarith only [hx,hy,hm,hchoose,twice_choose_two (t*(m+3)+1),Nat.zero_le (m*t^2),
    Nat.zero_le (t^2),Nat.zero_le m]

variable {V : Type*} [DecidableEq V] {r t : ℕ} {c : Sym2 V → Fin r} {k : Fin r} {S : Finset V}

/-- A sparse foreign color supplies disjoint t-cliques. Averaging the obstruction
color's degree excess over them yields an independent set with small degree sum. -/
theorem MinimalObstruction.exists_independent_degree_sum_le (h : MinimalObstruction c k t S)
    (hr : 3  ≤  r) (ht : 2  ≤  t) (htr : t < r) (hscale : 2*t^2  ≤  r) (hb : Balanced c) :
    ∃ I ⊆ S, (colorGraph c k).IsNIndepSet t I ∧
      (∑ x ∈ I, (S.filter ((colorGraph c k).Adj x)).card)  ≤  t*r+2*t^2 := by
  classical
  let cp : Sym2 S → Fin r := fun e => c (Sym2.map Subtype.val e)
  let E (j : Fin r) := (colorGraph cp j).edgeFinset.card
  have hn : Fintype.card S = t*r+1 := (Fintype.card_coe S).trans h.card_eq
  have hbp := balanced_pullback c hb (Function.Embedding.subtype (· ∈ S))
  let F := univ.erase k
  have hcF : F.card = r-1 := by simp [F]
  have hF : F.Nonempty := card_pos.mp (by rw [hcF]; omega)
  obtain ⟨j,hj,hmin⟩ := F.exists_min_image E hF
  have hjk := (mem_erase.mp hj).1
  have hjlow : F.card*E j  ≤  ∑ l ∈ F, E l := by simpa using sum_le_sum hmin
  have htotal := sum_color_edges cp
  change (∑ l, E l) = (Fintype.card S).choose 2 at htotal
  rw [← sum_erase_add _ _ (mem_univ k),hn] at htotal
  have hkt := h.twice_edges_ge hr hb htr
  change S.card*r + (2*r-2)  ≤  2*E k at hkt
  rw [h.card_eq] at hkt
  have hu : E j  ≤  r*t.choose 2+t^2 := by
    apply least_foreign_bound r t (E k) (E j) hr (by omega)
    rw [← hcF,← htotal]
    exact Nat.add_le_add_right hjlow _
  have hα : (colorGraph cp j).IndepSetFree (r+1) := by
    intro I hI
    obtain ⟨x,hx,y,hy,hxy,he⟩ := hbp I hI.card_eq j
    exact hI.isIndepSet hx hy hxy ⟨hxy,he⟩
  have hω : (colorGraph cp j).CliqueFree (t+1) := by
    intro I hI
    have hind : (colorGraph cp k).IsNIndepSet (t+1) I := by
      refine ⟨?_,hI.card_eq⟩
      intro x hx y hy hxy he
      exact hjk ((hI.isClique hx hy hxy).2.symm.trans he.2)
    obtain ⟨J,hJS,hJ⟩ := lift_independent_subset c k S ⟨I,hind⟩
    exact h.free J hJS hJ
  obtain ⟨P,hd,hi,hpack⟩ := many_clique_blocks (colorGraph cp j) ht hn hα hω hu
  let excess (x : V) := (S.filter ((colorGraph c k).Adj x)).card - r
  have htotalEx : (∑ x : S, excess x)  ≤  r*t^2 := by
    rw [← sum_subtype S (fun _ => Iff.rfl) excess]
    exact h.excess_le (by omega) hb
  have hex : (∑ A ∈ P, ∑ x ∈ A, excess x.val)  ≤  r*t^2 := by
    have hsum := sum_biUnion (f := fun x : S => excess x.val) hd
    exact hsum.symm.trans_le ((sum_le_sum_of_subset (subset_univ _)).trans htotalEx)
  obtain ⟨A,hA,hcost⟩ : ∃ A ∈ P, (∑ x ∈ A, excess x.val)  ≤  2*t^2 := by
    by_contra! hbad
    have hnP := sum_le_sum (f := fun _ : Finset S => 2*t^2+1)
      (g := fun A => ∑ x ∈ A, excess x.val) (fun A hA => hbad A hA)
    change (∑ _ ∈ P, (2*t^2+1))  ≤  _ at hnP
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_add,Nat.mul_one] at hnP
    have hm := Nat.mul_le_mul_right (t^2) (show r  ≤  2*P.card by omega)
    rw [Nat.mul_assoc, Nat.mul_left_comm] at hm
    have hP : 0 < P.card := by omega
    omega
  let incl := Function.Embedding.subtype (· ∈ S)
  let I := A.map incl
  have hIS : I ⊆ S := fun _ hx => A.property_of_mem_map_subtype hx
  have hcard : I.card = t := (card_map _).trans (hi A hA).card_eq
  refine ⟨I,hIS,⟨?_,hcard⟩,?_⟩
  · intro x hx y hy hxy he
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    have hc := (hi A hA).isClique ha hb (fun e => hxy (congrArg incl e))
    exact hjk (hc.2.symm.trans he.2)
  · have hdg (x : V) (hx : x ∈ I) : (S.filter ((colorGraph c k).Adj x)).card = r+excess x :=
      (Nat.add_sub_of_le (h.degree_ge x (hIS hx))).symm
    have heI : (∑ x ∈ I,excess x)  ≤  2*t^2 := by simpa [I,incl] using hcost
    rw [sum_congr rfl hdg, sum_add_distrib, sum_const,hcard,nsmul_eq_mul,Nat.cast_id]
    omega

end Erdos617

-- ===== Erdos617.CrossEdgeBudget.lean =====


section

namespace Erdos617

open Finset SimpleGraph

private theorem clique_tangent (r b : ℕ) (hb : b  ≤  r) :
    2*r*b  ≤  2*(b.choose 2) + r^2 + b := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hb
  nlinarith only [twice_choose_two b, Nat.zero_le (u*u)]

/-- All edges crossing between almost-covering cliques belong to a set of size
at most 5rq if at most 3q vertices are uncovered and q is at least t². -/
theorem cross_edge_budget {V ι : Type*} [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (B : ι → Finset V)
    {r t q : ℕ} (ht : Fintype.card ι = t) (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hsub : ∀ i, B i ⊆ S) (hc : ∀ i, G.IsClique (B i : Set V))
    (hsize : ∀ i, (B i).card  ≤  r) (hX : (S \ univ.biUnion B).card  ≤  3*q)
    (he : 2*blockEdges G S  ≤  r*S.card+r*t^2) (hS : S.card = t*r+1)
    (htpos : 0 < t) (hq : t^2  ≤  q) :
    ∃ F : Finset (Sym2 V), F.card  ≤  5*r*q ∧
      ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, G.Adj x y → s(x,y) ∈ F := by
  classical
  let internal (i : ι) := inducedEdgeSet G (B i)
  let allInternal := univ.biUnion internal
  let F := inducedEdgeSet G S \ allInternal
  have edis : (Set.univ : Set ι).PairwiseDisjoint internal := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro e hei hej
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact disjoint_left.mp (hd hij) ((mem_inducedEdgeSet G).mp hei).1
        ((mem_inducedEdgeSet G).mp hej).1
  have sub : allInternal ⊆ inducedEdgeSet G S := by
    intro e he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hx, hy, hxy⟩ := (mem_inducedEdgeSet G).mp hi
      exact (mem_inducedEdgeSet G).mpr ⟨hsub i hx, hsub i hy, hxy⟩
  have count : F.card + ∑ i, (B i).card.choose 2 = blockEdges G S := by
    have internal_card (i : ι) : (internal i).card = (B i).card.choose 2 := by
      change (inducedEdgeSet G (B i)).card = (B i).card.choose 2
      rw [card_inducedEdgeSet, blockEdges]
      have hi := G.induce_eq_top.mpr (hc i)
      have heq : (G.induce (B i : Set V)).edgeFinset = (⊤ : SimpleGraph (B i)).edgeFinset := by
        ext e
        simp only [mem_edgeFinset, hi]
        rfl
      rw [heq, card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]
    have h := card_sdiff_add_card_eq_card sub
    change F.card + (univ.biUnion internal).card = (inducedEdgeSet G S).card at h
    rw [card_biUnion (show (↑(univ : Finset ι) : Set ι).PairwiseDisjoint internal by simpa using edis),
      card_inducedEdgeSet] at h
    simpa only [internal_card] using h
  have bdis : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint B :=
    fun _ _ _ _ hij => hd hij
  have cover := card_sdiff_add_card_eq_card (s := univ.biUnion B) (t := S)
    (biUnion_subset.mpr (fun i _ => hsub i))
  rw [card_biUnion bdis, hS] at cover
  have tangent := sum_le_sum (s := univ) (fun i _ => clique_tangent r (B i).card (hsize i))
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, ht, nsmul_eq_mul, Nat.cast_id] at tangent
  have sizes : (∑ i, (B i).card)  ≤  t*r := by simpa [ht] using sum_le_sum (s := univ) fun i _ => hsize i
  have hmiss := Nat.mul_le_mul_left (2*r) hX
  have hcover := congrArg (fun z => (2*r)*z) cover
  have hrq := Nat.mul_le_mul_left r hq
  have hrt := Nat.mul_le_mul_left r (show t  ≤  q from
    (show t  ≤  t^2 by simpa [pow_two] using Nat.mul_le_mul_left t htpos).trans hq)
  rw [hS] at he
  refine ⟨F, ?_, ?_⟩
  · nlinarith only [count, he, tangent, sizes, hmiss, hcover, hrq, hrt]
  · intro i j hij x hx y hy hxy
    refine mem_sdiff.mpr ⟨(mem_inducedEdgeSet G).mpr ⟨hsub i hx, hsub j hy, hxy⟩, ?_⟩
    intro hmem
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hmem
    obtain ⟨hxa, hya, _⟩ := (mem_inducedEdgeSet G).mp ha
    by_cases heq : i = a
    · subst a
      exact disjoint_left.mp (hd hij) hya hy
    · exact disjoint_left.mp (hd heq) hx hxa

end Erdos617

-- ===== Erdos617.PrivateBlocks.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {r t : ℕ} {c : Sym2 V → Fin r} {k : Fin r} {S : Finset V}

/-- The closed neighborhoods of an independent set partition the vertices that
hit exactly one anchor into cliques. All remaining vertices hit at least two. -/
theorem MinimalObstruction.private_blocks_with_hits (h : MinimalObstruction c k t S)
    {I : Finset V} (hIS : I ⊆ S) (hi : (colorGraph c k).IsNIndepSet t I)
    {L : ℕ} (hcost : (∑ x ∈ I, (S.filter ((colorGraph c k).Adj x)).card)  ≤  t*r+L) :
    ∃ (B : I → Finset V) (X : Finset V), Pairwise (fun a b => Disjoint (B a) (B b)) ∧
      (∀ a, B a ⊆ S ∧ (colorGraph c k).IsClique (B a : Set V)) ∧
      X = S \ univ.biUnion B ∧ X.card+1  ≤  L+t ∧
      ∀ a, B a = S.filter (fun x => I.filter (fun y => x = y ∨ (colorGraph c k).Adj x y) = {a.val}) := by
  classical
  let G := colorGraph c k
  change (∑ x ∈ I, (S.filter (G.Adj x)).card)  ≤  t*r+L at hcost
  let hits (x y : V) := x = y ∨ G.Adj x y
  let N (x : V) := I.filter (hits x)
  let B (a : I) := S.filter (fun x => N x = {a.val})
  let U := univ.biUnion B
  let X := S \ U
  have dis : Pairwise (fun a b => Disjoint (B a) (B b)) := by
    intro a b hne
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      hne (Subtype.ext (singleton_injective ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)))
  have nohit {a : I} {x y : V} (hx : x ∈ B a) (hy : y ∈ I.erase a.val) : ¬ hits x y := by
    intro he
    have hn : y ∈ N x := mem_filter.mpr ⟨mem_of_mem_erase hy,he⟩
    exact (mem_erase.mp hy).1 (mem_singleton.mp ((mem_filter.mp hx).2 ▸ hn))
  have cl (a : I) : G.IsClique (B a : Set V) := by
    intro x hx y hy hxy
    by_contra hn
    let J := I.erase a.val
    have hxJ : x ∉ J := fun h => nohit hx h (Or.inl rfl)
    have hyJ : y ∉ insert x J := by
      intro h
      rcases mem_insert.mp h with eq | hj
      · exact hxy eq.symm
      · exact nohit hy hj (Or.inl rfl)
    have hJ := hi.isIndepSet.mono (erase_subset a.val I)
    have h1 := independent_insert_of_nonadjacent G hJ x (fun _ hz e => nohit hx hz (Or.inr e))
    have h2 := independent_insert_of_nonadjacent G h1 y (by
      intro z hz e
      rcases mem_insert.mp hz with rfl | hz
      · exact hn e.symm
      · exact nohit hy hz (Or.inr e))
    apply h.free (insert y (insert x J))
      (insert_subset (mem_filter.mp hy).1 (insert_subset (mem_filter.mp hx).1 ((erase_subset ..).trans hIS)))
    refine ⟨h2, ?_⟩
    rw [card_insert_of_notMem hyJ, card_insert_of_notMem hxJ,
      show J.card+1 = I.card from card_erase_add_one a.prop, hi.card_eq]
  have dom (x : V) (hx : x ∈ S) : 1  ≤  (N x).card := by
    by_contra! hn
    have he : ∀ y ∈ I, ¬ hits x y := by
      intro y hy e
      have := card_pos.mpr (show (N x).Nonempty from ⟨y, mem_filter.mpr ⟨hy,e⟩⟩)
      omega
    have hxI : x ∉ I := fun h => he x h (Or.inl rfl)
    exact h.free (insert x I) (insert_subset hx hIS)
      ⟨independent_insert_of_nonadjacent G hi.isIndepSet x (fun _ hy e => he _ hy (Or.inr e)),
        by rw [card_insert_of_notMem hxI, hi.card_eq]⟩
  have many (x : V) (hx : x ∈ X) : 2  ≤  (N x).card := by
    have hdom := dom x (mem_sdiff.mp hx).1
    by_contra! hn
    obtain ⟨a, ha⟩ := card_eq_one.mp (show (N x).card = 1 by omega)
    have haN : a ∈ N x := ha ▸ mem_singleton_self _
    let i : I := ⟨a,(mem_filter.mp haN).1⟩
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨(mem_sdiff.mp hx).1,ha⟩⟩)
  have bound (a : V) (ha : a ∈ I) :
      (S.filter (fun x => hits x a)).card = (S.filter (G.Adj a)).card+1 := by
    have he : S.filter (fun x => hits x a) = insert a (S.filter (G.Adj a)) := by
      ext y
      simp only [mem_filter, mem_insert, hits]
      constructor
      · rintro ⟨hs,rfl | e⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hs,e.symm⟩
      · rintro (rfl | ⟨hs,e⟩)
        · exact ⟨hIS ha,Or.inl rfl⟩
        · exact ⟨hs,Or.inr e.symm⟩
    rw [he, card_insert_of_notMem (by simp)]
  have total : (∑ z ∈ S, (N z).card)  ≤  t*r+L+t := calc
    _ = ∑ a ∈ I, (S.filter fun x => hits x a).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow hits
    _ = ∑ a ∈ I, ((S.filter (G.Adj a)).card+1) := sum_congr rfl bound
    _  ≤  _ := by simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Nat.cast_id, hi.card_eq] using Nat.add_le_add_right hcost t
  have hUS : U ⊆ S := biUnion_subset.mpr fun _ _ => filter_subset .. 
  have h1 := sum_le_sum (s := U) fun x hx => dom x (hUS hx)
  have h2 := sum_le_sum (s := X) many
  have hparts := sum_union (s₁ := U) (s₂ := X) (f := fun z => (N z).card) disjoint_sdiff
  rw [show U ∪ X = S from union_sdiff_of_subset hUS] at hparts
  have hc : X.card+U.card=S.card := card_sdiff_add_card_eq_card hUS
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h1 h2
  refine ⟨B, X, dis, fun a => ⟨filter_subset ..,cl a⟩, rfl, ?_, fun _ => rfl⟩
  rw [h.card_eq] at hc
  omega

/-- Disjoint private cliques and the cardinality bound on their complement. -/
theorem MinimalObstruction.private_blocks (h : MinimalObstruction c k t S)
    {I : Finset V} (hIS : I ⊆ S) (hi : (colorGraph c k).IsNIndepSet t I)
    {L : ℕ} (hcost : (∑ x ∈ I, (S.filter ((colorGraph c k).Adj x)).card)  ≤  t*r+L) :
    ∃ (B : I → Finset V) (X : Finset V), Pairwise (fun a b => Disjoint (B a) (B b)) ∧
      (∀ a, B a ⊆ S ∧ (colorGraph c k).IsClique (B a : Set V)) ∧
      X = S \ univ.biUnion B ∧ X.card+1  ≤  L+t := by
  obtain ⟨B,X,hd,hB,hX,hs,_⟩ := h.private_blocks_with_hits hIS hi hcost
  exact ⟨B,X,hd,hB,hX,hs⟩

/-- A cheap independent set supplies disjoint cliques covering almost the
entire obstruction, with a common bound on the edges crossing between them. -/
theorem MinimalObstruction.exists_sparse_clique_cover (h : MinimalObstruction c k t S)
    (hr : 3  ≤  r) (hb : Balanced c) (htr : t < r) (hscale : 2*t^2  ≤  r) :
    ∃ (I : Finset V) (B : I → Finset V), Fintype.card I = t ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧ (∀ i, B i ⊆ S) ∧
      (∀ i, (colorGraph c k).IsClique (B i : Set V)) ∧ (∀ i, (B i).card  ≤  r) ∧
      (S \ univ.biUnion B).card  ≤  3*t^2 ∧
      ∃ F : Finset (Sym2 V), F.card  ≤  5*r*t^2 ∧
        ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, (colorGraph c k).Adj x y → s(x,y) ∈ F := by
  classical
  have ht := h.pos
  obtain ⟨I, hIS, hi, hcost⟩ := h.exists_independent_degree_sum_le hr (h.two_le_parameter hr hb htr)
    htr hscale hb
  obtain ⟨B, X, hd, hB, hXeq, hX⟩ := h.private_blocks hIS hi hcost
  have hIt : Fintype.card I = t := (Fintype.card_coe I).trans hi.card_eq
  have hsub := fun i => (hB i).1
  have hcl := fun i => (hB i).2
  have hsize (i : I) : (B i).card  ≤  r := by
    by_contra! hbig
    obtain ⟨C, hCB, hC⟩ := exists_subset_card_eq (Nat.le_of_lt hbig)
    exact h.no_clique hb htr C (hCB.trans (hsub i))
      ⟨fun _ hx _ hy hxy => hcl i (hCB hx) (hCB hy) hxy, hC⟩
  have h12 : t  ≤  t^2 := by simpa [pow_two] using Nat.mul_le_mul_left t ht
  have hfew : (S \ univ.biUnion B).card  ≤  3*t^2 := by rw [← hXeq]; omega
  exact ⟨I, B, hIt, hd, hsub, hcl, hsize, hfew,
    cross_edge_budget (colorGraph c k) S B hIt hd hsub hcl hsize hfew
      (h.twice_edges_le (by omega) hb) h.card_eq ht (le_refl (t^2))⟩

end Erdos617

-- ===== Erdos617.QuadraticObstruction.lean =====


section

/-!
# A quadratic parameter bound for a balanced coloring

Inside a minimal obstruction of order `t*r+1`, a maximum independent set
with small total degree gives t disjoint monochromatic cliques covering all
but at most `3*t²` vertices. At most `5*r*t²` edges of the obstruction color
run between these cliques. If `r > 1000*t²`, an independent transversal shows
that the vertices close to just one clique themselves form a clique for each
index. Each remaining vertex can be assigned to two of the resulting cliques.
Balance requires at least `r-1` additional foreign-color incidences per extra
assignment. Counting the nonneighbors of those vertices gives fewer.
-/

namespace Erdos617

open Finset SimpleGraph

private theorem row_size_lower {V ι : Type*} [DecidableEq V] [Fintype ι] {r t : ℕ}
    (S : Finset V) (B : ι → Finset V) (ht : Fintype.card ι = t) (hS : S.card = t*r+1)
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (hsub : ∀ i, B i ⊆ S)
    (hsize : ∀ i, (B i).card  ≤  r) (i : ι) :
    r  ≤  (B i).card + (S \ univ.biUnion B).card := by
  classical
  have cover := card_sdiff_add_card_eq_card (biUnion_subset.mpr (fun j _ => hsub j) :
    univ.biUnion B ⊆ S)
  rw [card_biUnion (fun a _ b _ hne => hd (i := a) (j := b) hne), hS] at cover
  have rest := sum_le_sum (s := univ.erase i) (fun j _ => hsize j)
  have split := sum_erase_add univ (fun j => (B j).card) (mem_univ i)
  have hpos : 0 < t := ht ▸ Fintype.card_pos_iff.mpr ⟨i⟩
  have hmul : (t-1)*r+r=t*r := by rw [← Nat.succ_mul, show (t-1).succ=t by omega]
  simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, ht, nsmul_eq_mul,
    Nat.cast_id] at rest
  omega

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {r t : ℕ}
    {c : Sym2 V → Fin r} {k : Fin r} {S : Finset V}

/-- If the palette is large compared with t², unique close rows form cliques.
Each remaining vertex can be counted in two such rows with low total cost. -/
private theorem incompatible_cluster_cover (h : MinimalObstruction c k t S)
    (hb : Balanced c) (hlarge : 1000*t^2 < r) (B : ι → Finset V) (ht : Fintype.card ι = t)
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (hsub : ∀i, B i ⊆ S)
    (hc : ∀i, (colorGraph c k).IsClique (B i : Set V)) (hsize : ∀i, (B i).card  ≤  r)
    (hfew : (S \ univ.biUnion B).card  ≤  3*t^2) (F : Finset (Sym2 V))
    (he : F.card  ≤  5*r*t^2)
    (hcross : ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, (colorGraph c k).Adj x y → s(x,y) ∈ F) :
    False := by
  classical
  let G := colorGraph c k
  let v := r/10
  let q := 6*v
  let X := S \ univ.biUnion B
  let U := singleBlock G B q S
  let H := S \ univ.biUnion U
  let A := H \ X
  have tpos := h.pos
  have apos : 0 < t^2 := Nat.pow_pos tpos
  have hv : 100*t^2  ≤  v := by dsimp [v]; omega
  have vr : 10*v  ≤  r := by dsimp [v]; omega
  have rv : r  ≤  11*v := by dsimp [v] at *; omega
  have hscale0 : r+3  ≤  11*v := by dsimp [v] at *; omega
  have hsparse : F.card  ≤  55*v*t^2 :=
    he.trans (by nlinarith only [Nat.mul_le_mul_right (t^2) rv])
  have hsqrt : Nat.sqrt F.card  ≤  v := by
    have hs : F.card  ≤  v*v := by nlinarith only [hsparse, Nat.mul_le_mul_left v hv]
    simpa using Nat.sqrt_le_sqrt hs
  have hq : 1  ≤  q := by dsimp [q]; omega
  have hnear (x : V) (hx : x ∈ S) : ∃ i, ((B i).filter fun y => ¬ G.Adj x y).card  ≤  v := by
    by_cases hxB : x ∈ univ.biUnion B
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hxB
      exact ⟨i, (clique_misses_at_most_one G (hc i) hi).trans (by omega)⟩
    · obtain ⟨i, hmiss⟩ := h.exists_close_block B ht hd hsub F hcross (mem_sdiff.mpr ⟨hx, hxB⟩)
      exact ⟨i, hmiss.trans hsqrt⟩
  have hclique (i : ι) : G.IsClique (U i : Set V) :=
    h.singleBlock_isClique B ht hd hsub hsize F hcross (by dsimp [q]; omega) i
  have hrow (j : ι) : 3*v+q  ≤  (B j).card := by
    have hl := row_size_lower S B ht h.card_eq hd hsub hsize j
    dsimp [q]
    omega
  -- Charge each ambiguous vertex in an original row to its neighbors in a second row.
  have amb := ambiguous_incidence_bound G B A F hrow hcross (by
    intro x hx
    obtain ⟨hxH, hxX⟩ := mem_sdiff.mp hx
    have hxS := (mem_sdiff.mp hxH).1
    have hxB : x ∈ univ.biUnion B := by
      by_contra hn
      exact hxX (mem_sdiff.mpr ⟨hxS,hn⟩)
    obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hxB
    obtain ⟨j, hji, hj⟩ := ambiguous_in_row_has_other G B S hc hq i x hxH hxi
    exact ⟨i, j, hji.symm, hxi, hj⟩)
  have hA : A.card  ≤  37*t^2 := by
    have hm : (3*v)*A.card  ≤  (3*v)*(37*t^2) := by nlinarith only [amb, hsparse]
    exact Nat.le_of_mul_le_mul_left hm (by omega)
  have hX : X.card  ≤  3*t^2 := hfew
  have hH : H.card  ≤  40*t^2 := by
    have hcut : H.card  ≤  A.card + X.card := card_le_card_sdiff_add_card
    omega
  let cost (x : V) (i : ι) := ((U i).filter fun y => ¬G.Adj x y).card
  obtain ⟨Y, hY, hcount, hcost⟩ := double_cluster_assignment H cost (v+X.card) (q+X.card)
    (ambiguous_has_two_close_singles G B S hc hq (by dsimp [q]; omega) hnear)
  have hdis (i : ι) : Disjoint (U i) (Y i) := disjoint_left.mpr fun x hxi hxy =>
    (mem_sdiff.mp (hY i hxy)).2 (mem_biUnion.mpr ⟨i, mem_univ _, hxi⟩)
  have hcover : t*r+1  ≤  (∑ i, (U i).card) + H.card := by
    have hl := card_biUnion_le (s := (univ : Finset ι)) (t := U)
    have hu : S.card  ≤  H.card + (univ.biUnion U).card := card_le_card_sdiff_add_card
    rw [h.card_eq] at hu
    omega
  -- Each ambiguous vertex contributes two memberships to the foreign-color count.
  have demand := cluster_multiplicity_capacity c hb k U H Y ht hclique hdis hcover hY
    (le_refl H.card) (by omega : H.card+H.card  ≤  _) hcount.le
  change (r-1)*(1+H.card)  ≤  (∑ i, ∑ x ∈ Y i, cost x i)+2*H.card^2 at demand
  have unit : v+X.card+(q+X.card)+2*H.card  ≤  r-1 := by
    dsimp [q]
    omega
  have total := Nat.mul_le_mul_left H.card unit
  have hr : 1 < r := by omega
  nlinarith only [demand, hcost, total, Nat.sub_add_cancel (show 1  ≤  r by omega), hr]

/-- Every minimal obstruction below the palette size satisfies r  ≤  1000*t². -/
theorem MinimalObstruction.quadratic_bound (h : MinimalObstruction c k t S)
    (hr : 3  ≤  r) (hb : Balanced c) (htr : t < r) : r  ≤  1000*t^2 := by
  classical
  by_contra! hlarge
  obtain ⟨I, B, hIt, hd, hsub, hcl, hsize, hfew, F, he, hcross⟩ :=
    h.exists_sparse_clique_cover hr hb htr (by omega)
  exact incompatible_cluster_cover h hb hlarge B hIt hd hsub hcl hsize hfew F he hcross

/-- Any prescribed color can be avoided on p+1 vertices of any set of p*r+1
vertices in a balanced coloring as soon as r exceeds 1000*p². -/
theorem independent_in_subset_of_quadratic_palette {p : ℕ} (hr : 3  ≤  r)
    (hb : Balanced c) (hlarge : 1000*p^2 < r) (hS : S.card = p*r+1) (k : Fin r) :
    ∃ I ⊆ S, (colorGraph c k).IsNIndepSet (p+1) I := by
  by_contra! hfree
  obtain ⟨t, W, htp, _, h⟩ := minimalObstruction_of_failure hS hfree
  have hpos : 0 < p := lt_of_lt_of_le h.pos htp
  have hp : p  ≤  p^2 := by simpa [pow_two] using Nat.mul_le_mul_left p hpos
  have ht2 := Nat.pow_le_pow_left htp 2
  have hbound := h.quadratic_bound hr hb (by omega)
  omega

/-- Both parameter bounds hold for the same color and vertex set in a counterexample. -/
theorem exists_minimalObstruction_quadratic_range [Fintype V] (hr : 3  ≤  r)
    (hV : Fintype.card V = r^2+1) (c : Sym2 V → Fin r) (hb : Balanced c) :
    ∃ (k : Fin r) (t : ℕ) (S : Finset V),
      r  ≤  1000*t^2 ∧ t  ≤  (r+1)/2 ∧ MinimalObstruction c k t S := by
  obtain ⟨k, t, S, _, ht, h⟩ := exists_minimalObstruction_ceil_half hr hV c hb
  exact ⟨k, t, S, h.quadratic_bound hr hb (by omega), ht, h⟩

/-- A sufficient local statement for the original conclusion, restricted to the
range of parameters that survives the quadratic and rank estimates. -/
theorem missing_of_local_window [Fintype V] (hr : 3  ≤  r) (hV : Fintype.card V = r^2+1)
    (c : Sym2 V → Fin r)
    (hlocal : ∀ (k : Fin r) (t : ℕ), r  ≤  1000*t^2 → t  ≤  (r+1)/2 →
      5*r*t+4  ≤  r*t^2+2*r+6*t → ∀ W : Finset V, W.card = t*r+1 →
      ∃ I ⊆ W, (colorGraph c k).IsNIndepSet (t+1) I) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c s(u,v) ≠ k := by
  by_contra hn
  have hb := balanced_of_no_witness c hn
  obtain ⟨k, t, W, hlo, hhi, h⟩ := exists_minimalObstruction_quadratic_range hr hV c hb
  obtain ⟨I, hIW, hi⟩ := hlocal k t hlo hhi (h.rank_parameter_bound hr hb (by omega)) W h.card_eq
  exact h.free I hIW hi

end Erdos617

-- ===== Erdos617.NestedObstruction.lean =====


section

namespace Erdos617

open Finset

variable {V : Type*} [DecidableEq V] {r t : ℕ} {c : Sym2 V → Fin r} {k : Fin r} {S : Finset V}

/-- Every first obstruction contains a two-color obstruction. The rank of the
second color there is at most half of t. -/
theorem MinimalObstruction.exists_nested_product_obstruction (h : MinimalObstruction c k t S)
    (hr : 3  ≤  r) (hb : Balanced c) (htr : t < r) :
    ∃ j : Fin r, j ≠ k ∧ ∃ W ⊆ S,
      RankProductObstruction (colorGraph c k) (colorGraph c j) W ∧
      rankOn (colorGraph c k) W  ≤  t ∧ 2*rankOn (colorGraph c j) W  ≤  t ∧
      2  ≤  rankOn (colorGraph c k) W ∧ 2  ≤  rankOn (colorGraph c j) W ∧
      2*W.card  ≤  t^2+2 := by
  classical
  obtain ⟨j,hjk,P,hu,hd,hi,hs,hrank,hp,_,_⟩ :=
    h.exists_foreign_rank_budget (h.two_le_parameter hr hb htr) htr hb
  let G := colorGraph c k
  let H := colorGraph c j
  change (∑ A ∈ P, rankOn H A) = rankOn H S at hs
  change rankOn H S  ≤  r at hrank
  obtain ⟨A,hA,hbig⟩ : ∃ A ∈ P, t*rankOn H A < A.card := by
    by_contra! hsmall
    have lower := sum_le_sum hsmall
    have hc := card_biUnion hd
    simp only [id_eq,hu] at hc
    rw [← hc,← mul_sum,hs,h.card_eq] at lower
    have := Nat.mul_le_mul_left t hrank
    omega
  have hAS : A ⊆ S := (biUnion_subset.mp hu.le) A hA
  have amax := sum_le_sum (s := P.erase A) (f := fun _ => 1)
    fun B hB => (hi B (mem_of_mem_erase hB)).rank_pos
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one,card_erase_of_mem hA] at amax
  change P.card-1  ≤  ∑ B ∈ P.erase A, rankOn H B at amax
  have ha := sum_erase_add P (rankOn H) hA
  rw [hs] at ha
  have hhalf : 2*rankOn H A  ≤  t := by omega
  have hG : rankOn G A  ≤  t := (rankOn_mono G hAS).trans_eq (h.rank_eq (by omega))
  have hov := (Nat.mul_le_mul_right (rankOn H A) hG).trans_lt hbig
  obtain ⟨W,hWA,hW⟩ := exists_product_obstruction G H A hov
  have hfirst := (rankOn_mono G hWA).trans hG
  have hsecond := (Nat.mul_le_mul_left 2 (rankOn_mono H hWA)).trans hhalf
  refine ⟨j,hjk,W,hWA.trans hAS,hW,hfirst,hsecond,hW.two_le_left hjk.symm,hW.symm.two_le_left hjk,?_⟩
  have hm := Nat.mul_le_mul hfirst hsecond
  rw [hW.card_eq]
  nlinarith only [hm]

/-- The outer obstruction and its nested two-color obstruction satisfy their
respective independence bounds on the same coloring. -/
theorem exists_nested_obstruction_quadratic_range [Fintype V] (hr : 3  ≤  r)
    (hn : Fintype.card V=r^2+1) (c : Sym2 V → Fin r) (hb : Balanced c) :
    ∃ (k j : Fin r) (t : ℕ) (S W : Finset V), j ≠ k ∧ W ⊆ S ∧
      r  ≤  1000*t^2 ∧ t  ≤  (r+1)/2 ∧ MinimalObstruction c k t S ∧
      RankProductObstruction (colorGraph c k) (colorGraph c j) W ∧
      rankOn (colorGraph c k) W  ≤  t ∧ 2*rankOn (colorGraph c j) W  ≤  t ∧
      2  ≤  rankOn (colorGraph c k) W ∧ 2  ≤  rankOn (colorGraph c j) W ∧
      2*W.card  ≤  t^2+2 := by
  obtain ⟨k,t,S,hlo,hhi,h⟩ := exists_minimalObstruction_quadratic_range hr hn c hb
  obtain ⟨j,hjk,W,hWS,hw⟩ := h.exists_nested_product_obstruction hr hb (by omega)
  exact ⟨k,j,t,S,W,hjk,hWS,hlo,hhi,h,hw⟩

end Erdos617

-- ===== Erdos617.OddEndpoint.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {r s : ℕ} {c : Sym2 V → Fin r} {k : Fin r}

omit [DecidableEq V] in
theorem local_rank_cap
    (hsmall : ∀ (a : ℕ), a  ≤  s → ∀ W : Finset V, ¬MinimalObstruction c k a W)
    (X : Finset V) (hX : rankOn (colorGraph c k) X  ≤  s) :
    X.card  ≤  rankOn (colorGraph c k) X*r := by
  by_contra! hn
  obtain ⟨W,hW,hc⟩ := exists_subset_card_eq (s := X) (Nat.succ_le_of_lt hn)
  have no (I : Finset V) (hi : I ⊆ W) (hr : (colorGraph c k).IsNIndepSet
      (rankOn (colorGraph c k) X+1) I) : False := by
    have hh := card_le_rankOn _ (hi.trans hW) hr.isIndepSet
    rw [hr.card_eq] at hh
    omega
  obtain ⟨a,A,ha,_,hm⟩ := minimalObstruction_of_failure hc no
  exact hsmall a (ha.trans hX) A hm

private theorem degree_on_large_part (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (ha : rankOn G A=s+1)
    (hsmall : ∀ X : Finset V, rankOn G X  ≤  s → X.card  ≤  rankOn G X*r)
    (d : ℕ) (hn : A.card=(s+1)*r+2+d) :
    (r+1+d)*A.card  ≤  2*blockEdges G A := by
  classical
  have per (x : V) (hx : x ∈ A) : r+1+d  ≤  (A.filter (G.Adj x)).card := by
    let W := (A.erase x).filter fun y => ¬G.Adj x y
    obtain ⟨I,hI,hi,hnI⟩ := exists_max_indep G W
    have hxI : x ∉ I := fun he => (mem_erase.mp (mem_filter.mp (hI he)).1).1 rfl
    have hi' := independent_insert_of_nonadjacent G hi x (fun y hy => (mem_filter.mp (hI hy)).2)
    have big := card_le_rankOn G (insert_subset hx (hI.trans ((filter_subset ..).trans (erase_subset ..)))) hi'
    rw [card_insert_of_notMem hxI,hnI,ha] at big
    have hW : rankOn G W  ≤  s := by omega
    have small := (hsmall W (by omega)).trans (Nat.mul_le_mul_right r hW)
    have split := card_filter_add_card_filter_not (s := A.erase x) (G.Adj x)
    have adj := card_le_card (filter_subset_filter (G.Adj x) (erase_subset x A))
    change ((A.erase x).filter (G.Adj x)).card+W.card=(A.erase x).card at split
    rw [card_erase_of_mem hx,hn,Nat.succ_mul] at split
    omega
  have sum := sum_le_sum per
  simpa [block_degree_sum,Nat.mul_comm] using sum

/-- On a part of rank s+1, exceeding the nominal order by even one extra vertex
costs at least s+1 edges above the supporting rank-density inequality. -/
private theorem extra_vertex_cost {r s n e d : ℕ} (hr : r=2*s+1) (hn : n=(s+1)*r+2+d)
    (he : (r+1+d)*n  ≤  2*e) : r*n+(s+1)  ≤  e+(r.choose 2+1)*(s+1)+(r-1) := by
  have ch := congrArg (fun z => z*(s+1)) (twice_choose_two r)
  subst r
  subst n
  simp only [Nat.add_sub_cancel] at *
  nlinarith only [he,ch,Nat.zero_le (d*d),Nat.zero_le (s*s*d),Nat.zero_le (s*d),Nat.zero_le d]

private theorem sparse_budget_short {r s e : ℕ} (hr : r=2*s+1) (he : 2*e  ≤  r*(r^2+1)) :
    e+(r.choose 2+1)*r+(r-1)*(s+1) < r*(r^2+1)+(s+1) := by
  have ch := congrArg (fun z => z*r) (twice_choose_two r)
  subst r
  simp only [Nat.add_sub_cancel]
  nlinarith only [he,ch]

/-- At the odd endpoint, the complement of a first obstruction in any
below-average color is partitioned by s full monochromatic cliques. -/
theorem odd_endpoint_of_sparse_color [Fintype V] (hs : 1  ≤  s) (hr : r=2*s+1)
    (hV : Fintype.card V = r^2+1) (c : Sym2 V → Fin r) (hb : Balanced c) (k : Fin r)
    (hk : 2*(colorGraph c k).edgeFinset.card  ≤  r*(r^2+1))
    (hsmall : ∀ (a : ℕ), a  ≤  s → ∀ W : Finset V, ¬MinimalObstruction c k a W) :
    ∃ (A : Finset V) (Q : Finset (Finset V)), MinimalObstruction c k (s+1) A ∧
      Q.card=s ∧ Q.biUnion id=univ \ A ∧ (↑Q : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ C ∈ Q, (colorGraph c k).IsNClique r C := by
  classical
  let G := colorGraph c k
  have low (X : Finset V) (hX : rankOn G X  ≤  s) : X.card  ≤  rankOn G X*r :=
    local_rank_cap hsmall X hX
  have α : rankOn G univ  ≤  r := by
    obtain ⟨I,_,hi,hn⟩ := exists_max_indep G univ
    by_contra! hh
    obtain ⟨B,hB,hcard⟩ := exists_subset_card_eq (s:=I) (show r+1 ≤ I.card by omega)
    obtain ⟨x,hx,y,hy,hxy,he⟩ := hb B hcard k
    exact hi (hB hx) (hB hy) hxy ⟨hxy,he⟩
  obtain ⟨P,hu,hd,hat,ha⟩ := exists_rank_partition G univ
  have hsum := card_biUnion hd
  simp only [id_eq,hu,card_univ,hV] at hsum
  have hdens := rank_partition_density G P hd hat r
  rw [hu,card_univ,hV,blockEdges_univ,ha] at hdens
  have α' := Nat.mul_le_mul_left (r.choose 2+1) α
  change 2*G.edgeFinset.card  ≤  r*(r^2+1) at hk
  have hp := rank_parts_of_edge_budget (by omega : 3 ≤ r) hk
    (show r*(r^2+1)  ≤  G.edgeFinset.card+(r.choose 2+1)*r+(r-1)*P.card by omega)
  obtain ⟨A,hA,large⟩ : ∃ A ∈ P, rankOn G A*r < A.card := by
    by_contra! bounds
    have hh := sum_le_sum bounds
    rw [←sum_mul,ha,←hsum] at hh
    have := Nat.mul_le_mul_right r α
    rw [pow_two] at hh
    omega
  have ranklarge : s < rankOn G A := by
    by_contra! hh
    exact large.not_ge (low A hh)
  let Q := P.erase A
  have qcard : Q.card=P.card-1 := card_erase_of_mem hA
  have qrank := sum_erase_add P (rankOn G) hA
  change (∑ C ∈ Q, rankOn G C)+rankOn G A=_ at qrank
  rw [ha] at qrank
  have pos (C : Finset V) (hC : C∈Q) : 1 ≤ rankOn G C := (hat C (mem_of_mem_erase hC)).rank_pos
  have hnum := sum_le_sum pos
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one] at hnum
  have qc : Q.card=s := by omega
  have ra : rankOn G A=s+1 := by omega
  have rs : (∑ C ∈ Q,rankOn G C)=s := by omega
  have one (C : Finset V) (hC : C∈Q) : rankOn G C=1 := by
    apply Eq.symm
    apply (sum_eq_sum_iff_of_le pos).mp _ C hC
    simp [rs,qc]
  have cap (C : Finset V) (hC : C ∈ Q) : C.card ≤ r := by
    have hh := low C (by rw [one C hC]; exact hs)
    simpa only [one C hC,Nat.one_mul] using hh
  have qsize := sum_erase_add P card hA
  change (∑ C ∈ Q,C.card)+A.card=_ at qsize
  rw [←hsum] at qsize
  have qa := sum_erase_add P (blockEdges G) hA
  change (∑ C ∈ Q,blockEdges G C)+blockEdges G A=_ at qa
  have be := boundary_edge_count G univ P hu.le hd
  rw [blockEdges_univ] at be
  have ac : A.card=(s+1)*r+1 := by
    rw [ra] at large
    by_contra neq
    obtain ⟨d,nd⟩ : ∃ d, A.card=(s+1)*r+2+d := ⟨A.card-((s+1)*r+2),by omega⟩
    have deg := degree_on_large_part G A ra low d nd
    have extra := extra_vertex_cost hr nd deg
    have row := sum_le_sum (s:=Q) (fun C hC => rank_density G C (hat C (mem_of_mem_erase hC)) r)
    simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,qc,rs] at row
    have total := congrArg (r*·) qsize
    rw [Nat.mul_add] at total
    have split := congrArg (fun z => (r.choose 2+1)*z) (show s+(s+1)=r by omega)
    rw [Nat.mul_add] at split
    have pred : s*(r-1)+(r-1) = (r-1)*(s+1) := by ring
    have short := sparse_budget_short hr hk
    omega
  have sc : (∑ C ∈ Q,C.card)=s*r := by
    rw [ac] at qsize
    have id : s*r+(s+1)*r=r^2 := by rw [←Nat.add_mul,pow_two,show s+(s+1)=r by omega]
    omega
  have allfull (C : Finset V) (hC : C∈Q) : C.card=r := by
    apply (sum_eq_sum_iff_of_le cap).mp _ C hC
    simp [qc,sc]
  have disQ : (↑Q : Set (Finset V)).PairwiseDisjoint id :=
    fun _ hC _ hD hCD => hd (mem_of_mem_erase hC) (mem_of_mem_erase hD) hCD
  have full : A ∪ Q.biUnion id=univ := by
    calc
      _ = (insert A (P.erase A)).biUnion id := by simp only [biUnion_insert,id_eq,Q]
      _ = _ := by rw [insert_erase hA,hu]
  have cover : Q.biUnion id=univ \ A := by
    ext x
    constructor
    · intro hx
      obtain ⟨B,hB,hx⟩ := mem_biUnion.mp hx
      exact mem_sdiff.mpr ⟨mem_univ _,fun h => disjoint_left.mp
        (hd (mem_of_mem_erase hB) hA (mem_erase.mp hB).1) hx h⟩
    · intro hx
      have := mem_univ x
      rw [←full,mem_union] at this
      exact this.resolve_left (mem_sdiff.mp hx).2
  refine ⟨A,Q,⟨ac,?_,?_⟩,qc,cover,disQ,fun C hC => ⟨rank_one_clique G (one C hC),allfull C hC⟩⟩
  · intro I hI hi
    have hα := card_le_rankOn G hI hi.isIndepSet
    rw [hi.card_eq,ra] at hα
    omega
  · intro a small W _ hn
    by_contra! absent
    obtain ⟨v,T,hv,_,hbad⟩ := minimalObstruction_of_failure hn absent
    exact hsmall v (by omega) T hbad

/-- In an odd palette, either a smaller obstruction exists or a sparse color
has a first obstruction and s disjoint full cliques covering its complement. -/
theorem odd_endpoint_dichotomy [Fintype V] (hs : 1  ≤  s) (hr : r=2*s+1)
    (hV : Fintype.card V = r^2+1) (c : Sym2 V → Fin r) (hb : Balanced c) :
    (∃ (k : Fin r) (a : ℕ) (W : Finset V), a  ≤  s ∧ MinimalObstruction c k a W) ∨
      ∃ (k : Fin r) (A : Finset V) (Q : Finset (Finset V)),
        2*(colorGraph c k).edgeFinset.card  ≤  r*(r^2+1) ∧ MinimalObstruction c k (s+1) A ∧
        Q.card=s ∧ Q.biUnion id=univ \ A ∧ (↑Q : Set (Finset V)).PairwiseDisjoint id ∧
        ∀ C ∈ Q, (colorGraph c k).IsNClique r C := by
  classical
  by_cases smaller : ∃ (k : Fin r) (a : ℕ) (W : Finset V), a  ≤  s ∧ MinimalObstruction c k a W
  · exact Or.inl smaller
  right
  obtain ⟨k,hk⟩ := exists_color_edge_budget (by omega) hV c
  obtain ⟨A,Q,hA,hq,hu,hd,hfull⟩ := odd_endpoint_of_sparse_color hs hr hV c hb k hk
    (fun a ha W hm => smaller ⟨k,a,W,ha,hm⟩)
  exact ⟨k,A,Q,hk,hA,hq,hu,hd,hfull⟩

end Erdos617

-- ===== Erdos617.OddIntersection.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {r s : ℕ}

/-- Unless a smaller obstruction exists, every color at the odd endpoint has
strictly fewer than s edges of shortfall from the average. -/
theorem odd_endpoint_edge_floor (hs : 1  ≤  s) (hr : r=2*s+1)
    (hn : Fintype.card V = r^2+1) (c : Sym2 V → Fin r) (hb : Balanced c) (k : Fin r)
    (hsmall : ∀ a  ≤  s, ∀ W : Finset V, ¬MinimalObstruction c k a W) :
    r*(r^2+1) < 2*(colorGraph c k).edgeFinset.card+2*s := by
  classical
  let G := colorGraph c k
  have cap : rankOn G univ  ≤  r := by
    obtain ⟨I,_,hi,hI⟩ := exists_max_indep G univ
    by_contra! h
    obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq (s:=I) (show r+1  ≤  I.card by omega)
    obtain ⟨x,hx,y,hy,hn,he⟩ := hb J hc k
    exact hi (hJ hx) (hJ hy) hn ⟨hn,he⟩
  obtain ⟨P,hu,hd,hat,ha⟩ := exists_rank_partition G univ
  have count := card_biUnion hd
  simp only [id_eq,hu,card_univ,hn] at count
  obtain ⟨A,hA,hlarge⟩ : ∃ A∈P, rankOn G A*r < A.card := by
    by_contra! hall
    have ub := sum_le_sum hall
    rw [←sum_mul,ha,←count] at ub
    have := Nat.mul_le_mul_right r cap
    rw [pow_two] at ub
    omega
  obtain ⟨W,hW,hw⟩ := exists_subset_card_eq (s:=A) (Nat.succ_le_of_lt hlarge)
  have big : s < rankOn G A := by
    by_contra! h
    have none (I : Finset V) (hI : I ⊆ W) (hi : G.IsNIndepSet (rankOn G A+1) I) : False := by
      have hc := card_le_rankOn G (hI.trans hW) hi.isIndepSet
      rw [hi.card_eq] at hc
      omega
    obtain ⟨a,T,ha,_,hm⟩ := minimalObstruction_of_failure (c:=c) (k:=k) hw none
    exact hsmall a (ha.trans h) T hm
  have per := sum_le_sum (s:=P.erase A) (f:=fun _ => 1) fun B hB =>
    (hat B (mem_of_mem_erase hB)).rank_pos
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one,card_erase_of_mem hA] at per
  have parts := sum_erase_add P (rankOn G) hA
  rw [ha] at parts
  have lim : P.card  ≤  s+1 := by omega
  have dens := rank_partition_density G P hd hat r
  rw [hu,card_univ,hn,blockEdges_univ,ha] at dens
  have lim' := Nat.mul_le_mul_left (r-1) lim
  have cap' := Nat.mul_le_mul_left (r.choose 2+1) cap
  have bound : r*(r^2+1) < G.edgeFinset.card+(r.choose 2+1)*r+(r-1)*(s+1) := by
    rcases lt_or_eq_of_le lim with less | eq
    · have strict := Nat.mul_lt_mul_of_pos_left less (by omega : 0 < r-1)
      omega
    have sg : r*A.card < blockEdges G A+(r.choose 2+1)*rankOn G A+(r-1) := by
      refine lt_of_le_of_ne (rank_density G A (hat A hA) r) ?_
      intro tight
      have endpoint := rank_density_order_cap G A (hat A hA) (by omega : 1  ≤  r) tight
      rw [Nat.mul_comm (rankOn G A) r] at hlarge
      obtain ⟨C,hC,hcl⟩ := exists_clique_of_rank_density_eq G A (hat A hA) r (by omega) (by omega) tight
      exact (hat A hA).no_full_clique hb (by change 1<rankOn G A; omega)
        (by change rankOn G A < r; omega) hC hcl
    have sl := sum_lt_sum (f:=fun B : Finset V => r*B.card)
      (g:=fun B : Finset V => blockEdges G B+(r.choose 2+1)*rankOn G B+(r-1))
      (fun B hB => rank_density G B (hat B hB) r) ⟨A,hA,sg⟩
    simp only [sum_add_distrib,←mul_sum,←count,ha,sum_const,nsmul_eq_mul,Nat.cast_id] at sl
    have boundary := boundary_edge_count G univ P hu.le hd
    rw [blockEdges_univ] at boundary
    rw [Nat.mul_comm P.card] at sl
    omega
  have ch := congrArg (r*·) (twice_choose_two r)
  change r*(r^2+1) < 2*G.edgeFinset.card+2*s
  generalize he : G.edgeFinset.card = e at bound ⊢
  rw [hr, Nat.add_sub_cancel] at bound
  rw [hr] at ch ⊢
  nlinarith only [ch,bound]

/-- At least three colors are at or below the mean edge count at the odd endpoint. -/
theorem odd_endpoint_three_sparse (hs : 1  ≤  s) (hr : r=2*s+1)
    (hn : Fintype.card V = r^2+1) (c : Sym2 V → Fin r) (hb : Balanced c)
    (hsmall : ∀ (k : Fin r) (a : ℕ), a  ≤  s → ∀ W : Finset V, ¬MinimalObstruction c k a W) :
    3  ≤  (univ.filter fun k => 2*(colorGraph c k).edgeFinset.card  ≤  r*(r^2+1)).card := by
  classical
  let E (i : Fin r) := (colorGraph c i).edgeFinset.card
  let μ := r*(2*s^2+2*s+1)
  have even : r*(r^2+1)=2*μ := by dsimp [μ]; rw [hr]; ring
  have per (i : Fin r) (_ : i ∈ univ) : μ+1  ≤  E i + if 2*E i  ≤  r*(r^2+1) then s else 0 := by
    have h := odd_endpoint_edge_floor hs hr hn c hb i (hsmall i)
    change r*(r^2+1) < 2*E i+2*s at h
    rw [even] at h ⊢
    split <;> omega
  have lower := sum_le_sum per
  simp only [sum_add_distrib] at lower
  rw [←sum_filter] at lower
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at lower
  have total := sum_color_edges c
  change ∑ i, E i = (Fintype.card V).choose 2 at total
  rw [hn] at total
  have sumEq : (r^2+1).choose 2=r*μ := by
    have h := twice_choose_two (r^2+1)
    have he := congrArg (r*·) even
    nlinarith only [he,h]
  rw [total,sumEq,Nat.mul_one] at lower
  by_contra! fewer
  change (univ.filter (fun i => 2*E i  ≤  r*(r^2+1))).card < 3 at fewer
  have le := Nat.mul_le_mul_right s (show (univ.filter (fun i => 2*E i  ≤  r*(r^2+1))).card  ≤  2 by omega)
  omega

theorem odd_endpoint_two_sparse (hs : 1  ≤  s) (hr : r=2*s+1)
    (hn : Fintype.card V = r^2+1) (c : Sym2 V → Fin r) (hb : Balanced c)
    (hsmall : ∀ (k : Fin r) (a : ℕ), a  ≤  s → ∀ W : Finset V, ¬MinimalObstruction c k a W) :
    ∃ i j : Fin r, i≠j ∧ 2*(colorGraph c i).edgeFinset.card  ≤  r*(r^2+1) ∧
      2*(colorGraph c j).edgeFinset.card  ≤  r*(r^2+1) := by
  have many := odd_endpoint_three_sparse hs hr hn c hb hsmall
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < _ by exact lt_of_lt_of_le (by decide : 1<3) many)
  exact ⟨i,j,hij,(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩

theorem card_inter_complement_sum (A B : Finset V) (Q : Finset (Finset V))
    (hu : Q.biUnion id=univ \ A) (hd : (↑Q : Set (Finset V)).PairwiseDisjoint id) :
    (∑ C ∈ Q,(B ∩ C).card)+(B ∩ A).card=B.card := by
  have dis : (↑Q : Set (Finset V)).PairwiseDisjoint (fun C => B ∩ C) :=
    fun _ hC _ hD hne => (hd hC hD hne).mono inter_subset_right inter_subset_right
  have split := card_sdiff_add_card_inter B A
  rw [←card_biUnion dis]
  change (Q.biUnion (fun C => B ∩ id C)).card+(B ∩ A).card=B.card
  rw [←inter_biUnion,hu]
  rwa [←inter_sdiff_assoc,inter_univ]

theorem full_clique_intersections {c : Sym2 V → Fin r} {i j : Fin r} (hne : i≠j)
    (hr : r=2*s+1) {A : Finset V} (hA : MinimalObstruction c j (s+1) A)
    {Q : Finset (Finset V)} (hc : Q.card=s) (hu : Q.biUnion id=univ \ A)
    (hd : (↑Q : Set (Finset V)).PairwiseDisjoint id ∧ ∀ C∈Q,(colorGraph c j).IsNClique r C)
    {B : Finset V} (hB : (colorGraph c i).IsNClique r B) :
    (B∩A).card=s+1 ∧ ∀ C ∈ Q,(B∩C).card=1 := by
  have indep : (colorGraph c j).IsIndepSet (B : Set V) :=
    fun _ hx _ hy hxy he => hne ((hB.isClique hx hy hxy).2.symm.trans he.2)
  have bound := card_le_rankOn _ (inter_subset_right : B∩A ⊆ A) (indep.mono inter_subset_left)
  rw [hA.rank_eq (by omega)] at bound
  have one (C : Finset V) (hC : C ∈ Q) : (B∩C).card  ≤  1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra h
    exact indep (mem_inter.mp hx).1 (mem_inter.mp hy).1 h ((hd.2 C hC).isClique (mem_inter.mp hx).2 (mem_inter.mp hy).2 h)
  have all := sum_le_sum one
  have split := card_inter_complement_sum A B Q hu hd.1
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one,hc] at all
  rw [hB.card_eq] at split
  refine ⟨by omega,?_⟩
  apply (sum_eq_sum_iff_of_le one).mp
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one,hc]
  omega

private theorem two_endpoint_grids {c : Sym2 V → Fin r} {i j : Fin r} (hij : i≠j)
    (hr : r=2*s+1) {A B : Finset V} {P Q : Finset (Finset V)}
    (hA : MinimalObstruction c i (s+1) A) (hB : MinimalObstruction c j (s+1) B)
    (pC : P.card=s) (qC : Q.card=s) (pU : P.biUnion id=univ \ A)
    (qU : Q.biUnion id=univ \ B) (pD : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (qD : (↑Q : Set (Finset V)).PairwiseDisjoint id)
    (pG : ∀ C ∈ P, (colorGraph c i).IsNClique r C)
    (qG : ∀ D ∈ Q, (colorGraph c j).IsNClique r D) :
    (∀ C ∈ P, ∀ D ∈ Q,(C ∩ D).card=1) ∧ (A ∩ B).card=(s+1)^2+1 ∧
    rankOn (colorGraph c i) (A∩B)  ≤  s+1 ∧ rankOn (colorGraph c j) (A∩B)  ≤  s+1 := by
  have one (C : Finset V) (hC : C ∈ P) := full_clique_intersections hij hr hB qC qU ⟨qD,qG⟩ (pG _ hC)
  have split := card_inter_complement_sum A B P pU pD
  have rows (C : Finset V) (hC : C∈P) : (B∩C).card=s+1 := by simpa [inter_comm B C] using (one C hC).1
  rw [sum_congr rfl rows,sum_const,nsmul_eq_mul,Nat.cast_id,pC,inter_comm B A,hB.card_eq] at split
  have size : (A∩B).card=(s+1)^2+1 := by rw [hr] at split; nlinarith only [split]
  exact ⟨fun C hC => (one C hC).2,size,
    (rankOn_mono _ inter_subset_left).trans_eq (hA.rank_eq (by omega)),
    (rankOn_mono _ inter_subset_right).trans_eq (hB.rank_eq (by omega))⟩

/-- At the odd endpoint a sparse color has fewer than s edges between
different parts of its decomposition. Its s displayed cliques are all
of its monochromatic r-cliques. -/
theorem odd_endpoint_crossing_edges {c : Sym2 V → Fin r} {k : Fin r} {A : Finset V}
    {P : Finset (Finset V)} (hs : 1  ≤  s) (hr : r=2*s+1) (hb : Balanced c)
    (hk : 2*(colorGraph c k).edgeFinset.card  ≤  r*(r^2+1))
    (hA : MinimalObstruction c k (s+1) A) (hN : P.card=s) (hU : P.biUnion id=univ \ A)
    (hD : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hG : ∀ C∈P,(colorGraph c k).IsNClique r C) :
    let G := colorGraph c k
    (inducedEdgeSet G univ \ (insert A P).biUnion (inducedEdgeSet G)).card < s ∧
      ∀ D : Finset V, G.IsNClique r D ↔ D ∈ P := by
  classical
  intro G
  have disA (C : Finset V) (hC : C∈P) : Disjoint A C := by
    have sub := biUnion_subset.mp hU.le C hC
    exact disjoint_sdiff.mono_right sub
  have notA : A ∉ P := by
    intro h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by rw [hA.card_eq]; omega)
    exact disjoint_left.mp (disA A h) hx hx
  have dis : (↑(insert A P) : Set (Finset V)).PairwiseDisjoint id := by
    rw [coe_insert]
    exact hD.insert fun C hC _ => disA C hC
  let X := inducedEdgeSet G univ \ (insert A P).biUnion (inducedEdgeSet G)
  have edge := boundary_edge_count G univ (insert A P) (subset_univ _) dis
  change X.card+(∑ C∈insert A P,blockEdges G C)=blockEdges G univ at edge
  have cliqueEdges (C : Finset V) (hC : C∈P) : blockEdges G C=r.choose 2 := by
    let H := G.induce (C : Set V)
    have eq : H=⊤ := G.induce_eq_top.mpr (hG C hC).isClique
    have eqq : H.edgeFinset=(⊤ : SimpleGraph C).edgeFinset := by
      ext e
      rw [mem_edgeFinset,mem_edgeFinset,eq]
      rfl
    change H.edgeFinset.card=r.choose 2
    rw [eqq,card_edgeFinset_top_eq_card_choose_two,Fintype.card_coe,(hG C hC).card_eq]
  rw [sum_insert notA,sum_congr rfl cliqueEdges,sum_const,hN,nsmul_eq_mul,Nat.cast_id,
    blockEdges_univ] at edge
  have atom := hA.rank_inseparable (by omega)
  have dens : r*A.card < blockEdges G A+(r.choose 2+1)*(s+1)+(r-1) := by
    have rankEq : rankOn G A=s+1 := hA.rank_eq (by omega)
    rw [←rankEq]
    refine lt_of_le_of_ne (rank_density G A atom r) ?_
    intro eq
    obtain ⟨C,hC,cl⟩ := exists_clique_of_rank_density_eq G A atom r (by omega)
      (by rw [rankEq,Nat.mul_comm r]; exact hA.card_eq) eq
    exact hA.no_clique hb (by omega) C hC cl
  rw [hA.card_eq] at dens
  have short : X.card<s := by
    change 2*G.edgeFinset.card  ≤  r*(r^2+1) at hk
    generalize h_e : G.edgeFinset.card = e at edge hk
    generalize h_a : blockEdges G A = a at edge dens
    generalize h_x : X.card = x at edge ⊢
    have ch := twice_choose_two r
    rw [hr] at edge hk ch
    rw [hr,Nat.add_sub_cancel] at dens
    nlinarith only [edge,hk,ch,dens]
  refine ⟨short,fun D => ⟨?_,hG D⟩⟩
  intro hCl
  obtain ⟨x,hxD,hxA⟩ : ∃ x∈D,x∉A := by
    by_contra! h
    exact hA.no_clique hb (by omega) D h hCl
  have hxU : x∈P.biUnion id := hU ▸ mem_sdiff.mpr ⟨mem_univ _,hxA⟩
  obtain ⟨C,hCP,hxC⟩ := mem_biUnion.mp hxU
  by_contra hDP
  obtain ⟨z,hzD,hzC⟩ : ∃ z∈D,z∉C := by
    by_contra! sub
    exact hDP ((eq_of_subset_of_card_le sub ((hG C hCP).card_eq.trans hCl.card_eq.symm).le) ▸ hCP)
  have outside (y : V) (hy : y∈D.erase x) : y∉C := by
    intro hyC
    have hz {u : V} (hu : u∈C) : z≠u := fun eq => hzC (eq ▸ hu)
    exact (mem_erase.mp hy).1 (exterior_clique_neighbor_unique c hb k C (hG C hCP) z hzC hyC hxC
      (hCl.isClique hzD (mem_of_mem_erase hy) (hz hyC)) (hCl.isClique hzD hxD (hz hxC)))
  have sub : (D.erase x).map (Sym2.mkEmbedding x) ⊆ X := by
    intro e he
    obtain ⟨y,hy,rfl⟩ := mem_map.mp he
    change s(x,y) ∈ inducedEdgeSet G univ \ (insert A P).biUnion (inducedEdgeSet G)
    refine mem_sdiff.mpr ⟨(mem_inducedEdgeSet G).mpr ⟨mem_univ _,mem_univ _,
      hCl.isClique hxD (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm⟩,?_⟩
    intro mem
    obtain ⟨B,hB,hm⟩ := mem_biUnion.mp mem
    obtain ⟨hxB,hyB,_⟩ := (mem_inducedEdgeSet G).mp hm
    by_cases heq : B=C
    · exact outside y hy (heq ▸ hyB)
    · exact disjoint_left.mp (dis hB (mem_insert_of_mem hCP) heq) hxB hxC
  have lower := card_le_card sub
  rw [card_map,card_erase_of_mem hxD,hCl.card_eq] at lower
  omega

/-- Simultaneous odd-endpoint decompositions for all sparse colors. There are
at least three of them, and every pair of the clique families crosses in a grid. -/
theorem odd_endpoint_grids (hs : 1  ≤  s) (hr : r=2*s+1)
    (hn : Fintype.card V=r^2+1) (c : Sym2 V → Fin r) (hb : Balanced c)
    (hsmall : ∀ (k : Fin r) (a : ℕ), a  ≤  s → ∀ W : Finset V, ¬MinimalObstruction c k a W) :
    let T := univ.filter fun i => 2*(colorGraph c i).edgeFinset.card  ≤  r*(r^2+1)
    3  ≤  T.card ∧ ∃ (A : T → Finset V) (P : T → Finset (Finset V)),
      (∀ i, MinimalObstruction c i.val (s+1) (A i) ∧ (P i).card=s ∧
        (P i).biUnion id=univ \ A i ∧ (↑(P i) : Set (Finset V)).PairwiseDisjoint id ∧
        (∀ C, (colorGraph c i.val).IsNClique r C ↔ C∈P i) ∧
        (inducedEdgeSet (colorGraph c i.val) univ \
          (insert (A i) (P i)).biUnion (inducedEdgeSet (colorGraph c i.val))).card < s) ∧
      ∀ i j, i≠j → (∀ C∈P i, ∀ D∈P j,(C∩D).card=1) ∧
        (A i ∩ A j).card=(s+1)^2+1 ∧ rankOn (colorGraph c i.val) (A i ∩ A j)  ≤  s+1 ∧
        rankOn (colorGraph c j.val) (A i ∩ A j)  ≤  s+1 := by
  classical
  intro T
  choose A P hA hN hU hD hG using fun i : T =>
    odd_endpoint_of_sparse_color hs hr hn c hb i.val (mem_filter.mp i.prop).2 (hsmall i.val)
  have exactFamily (i : T) := odd_endpoint_crossing_edges hs hr hb (mem_filter.mp i.prop).2
    (hA i) (hN i) (hU i) (hD i) (hG i)
  refine ⟨odd_endpoint_three_sparse hs hr hn c hb hsmall,A,P,
    fun i => ⟨hA i,hN i,hU i,hD i,(exactFamily i).2,(exactFamily i).1⟩,?_⟩
  intro i j hij
  exact two_endpoint_grids (fun eq => hij (Subtype.ext eq)) hr (hA i) (hA j)
    (hN i) (hN j) (hU i) (hU j) (hD i) (hD j) (hG i) (hG j)

/-- If the first obstruction occurs at the odd endpoint, two of the cores
meet in precisely (s+1)²+1 vertices, and both independence numbers there
are at most s+1. The two complement clique families form a grid of singletons. -/
theorem odd_endpoint_intersection (hs : 1  ≤  s) (hr : r=2*s+1)
    (hn : Fintype.card V=r^2+1) (c : Sym2 V → Fin r) (hb : Balanced c)
    (hsmall : ∀ (k : Fin r) (a : ℕ), a  ≤  s → ∀ W : Finset V, ¬MinimalObstruction c k a W) :
    ∃ (i j : Fin r) (A B : Finset V) (P Q : Finset (Finset V)),
      i≠j ∧ MinimalObstruction c i (s+1) A ∧ MinimalObstruction c j (s+1) B ∧
      P.card=s ∧ Q.card=s ∧ P.biUnion id=univ \ A ∧ Q.biUnion id=univ \ B ∧
      (∀ C ∈ P, (colorGraph c i).IsNClique r C) ∧
      (∀ D ∈ Q, (colorGraph c j).IsNClique r D) ∧
      (∀ C ∈ P, ∀ D ∈ Q, (C∩D).card=1) ∧
      (A∩B).card=(s+1)^2+1 ∧
      rankOn (colorGraph c i) (A∩B)  ≤  s+1 ∧ rankOn (colorGraph c j) (A∩B)  ≤  s+1 := by
  obtain ⟨i,j,hij,hi,hj⟩ := odd_endpoint_two_sparse hs hr hn c hb hsmall
  obtain ⟨A,P,hA,pC,pU,pD,pG⟩ := odd_endpoint_of_sparse_color hs hr hn c hb i hi (hsmall i)
  obtain ⟨B,Q,hB,qC,qU,qD,qG⟩ := odd_endpoint_of_sparse_color hs hr hn c hb j hj (hsmall j)
  exact ⟨i,j,A,B,P,Q,hij,hA,hB,pC,qC,pU,qU,pG,qG,
    two_endpoint_grids hij hr hA hB pC qC pU qU pD qD pG qG⟩

end Erdos617

-- ===== Erdos617.FullCliquePropagation.lean =====


section

namespace Erdos617

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

omit [DecidableEq V] in
/-- An r-clique of one color is a maximum independent set in every other color. -/
theorem full_clique_maximum_in_other_color (c : Sym2 V → Fin r) (hb : Balanced c) {k j : Fin r}
    (hjk : j≠k) {C : Finset V} (hC : (colorGraph c k).IsNClique r C) :
    (colorGraph c j).IsMaximumIndepSet C := by
  refine ⟨fun x hx y hy hxy ha => hjk (ha.2.symm.trans (hC.isClique hx hy hxy).2),?_⟩
  intro I hi
  by_contra! large
  obtain ⟨T,hTI,hT⟩ := exists_subset_card_eq (s:=I) (show r+1  ≤  I.card by rw [hC.card_eq] at large; omega)
  obtain ⟨u,hu,v,hv,huv,he⟩ := hb T hT j
  exact hi (hTI hu) (hTI hv) huv ⟨huv,he⟩

/-- Count the foreign colors for which an outside vertex has a unique
neighbor on the specified full clique. Each such color supplies one anchor. -/
theorem full_line_unique_spoke_count (hr : 2  ≤  r) (c : Sym2 V → Fin r) (hb : Balanced c) (k : Fin r)
    {C : Finset V} (hC : (colorGraph c k).IsNClique r C) {x : V} (hx : x ∉ C) :
    r-2+(if (C.filter ((colorGraph c k).Adj x)).Nonempty then 1 else 0)  ≤ 
      ∑ j ∈ univ.erase k, (C.filter fun i => C.filter ((colorGraph c j).Adj x)={i}).card := by
  classical
  let N (j : Fin r) := C.filter ((colorGraph c j).Adj x)
  have low (j : Fin r) (hj : j ∈ univ.erase k) :
      2  ≤  (N j).card+(C.filter fun i => N j={i}).card := by
    have hI := full_clique_maximum_in_other_color c hb (mem_erase.mp hj).1 hC
    have pos : 0<(N j).card := by
      by_contra! h
      have ind := independent_insert_of_nonadjacent _ hI.isIndepSet x (by
        intro y hy hadj
        exact (Nat.not_lt_of_ge h) (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hadj⟩⟩))
      have bound := hI.maximum _ ind
      rw [card_insert_of_notMem hx] at bound
      omega
    by_cases h : (N j).card=1
    · obtain ⟨i,hi⟩ := card_eq_one.mp h
      have hiN : i ∈ N j := hi ▸ mem_singleton_self _
      have right : 0<(C.filter fun a => N j={a}).card :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨(mem_filter.mp hiN).1,hi⟩⟩
      omega
    · omega
  have equal (j : Fin r) : N j=C.filter (fun i => c s(x,i)=j) := by
    ext i
    by_cases hi : i∈C
    · have ne : x≠i := fun h => hx (h ▸ hi)
      simp [N,hi,ne]
    · simp [N,hi]
  have all : ∑ j,(N j).card = r := by
    simp only [equal,sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun _ _ => mem_univ _),hC.card_eq]
  have split := sum_erase_add univ (fun j => (N j).card) (mem_univ k)
  have lower := sum_le_sum low
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem (mem_univ k),
    card_univ,Fintype.card_fin] at lower
  change r-2+(if (N k).Nonempty then 1 else 0)  ≤  ∑ j∈univ.erase k,(C.filter fun i => N j={i}).card
  split <;> rename_i h
  · have := card_pos.mpr h
    omega
  · omega

/-- In a balanced coloring every full monochromatic clique meets at least
r−2 further full cliques in other colors. Every outside vertex sending an
edge of the original color into the clique increases the lower bound by one. -/
theorem full_clique_propagation (hr : 2  ≤  r) (hn : Fintype.card V=r^2+1)
    (c : Sym2 V → Fin r) (hb : Balanced c) (k : Fin r) (C : Finset V)
    (hC : (colorGraph c k).IsNClique r C) :
    ∃ P : Finset (Finset V),
      r-2+(Cᶜ.filter (fun x => (C.filter ((colorGraph c k).Adj x)).Nonempty)).card  ≤  P.card ∧
      ∀ A ∈ P, (A∩C).card=1 ∧ ∃ j ≠ k, (colorGraph c j).IsNClique r A := by
  classical
  let F := univ.erase k
  let Z := F ×ˢ C
  let N (j : Fin r) (x : V) := C.filter ((colorGraph c j).Adj x)
  let B (a : Fin r × V) := Cᶜ.filter (fun x => N a.1 x={a.2})
  let A (a : Fin r × V) := insert a.2 (B a)
  let T := Z.filter (fun a => (A a).card=r)
  let K := Cᶜ.filter fun x => (N k x).Nonempty
  have acl (a : Fin r × V) (ha : a∈Z) : (colorGraph c a.1).IsClique (A a : Set V) :=
    private_clique _ C (full_clique_maximum_in_other_color c hb (mem_erase.mp (mem_product.mp ha).1).1 hC)
      a.2 (mem_product.mp ha).2
  have split (a : Fin r × V) (ha : a∈Z) : A a ∩ C={a.2} := by
    ext x
    have hi : a.2∈C := (mem_product.mp ha).2
    simp only [A,B,mem_inter,mem_insert,mem_filter,mem_compl,mem_singleton]
    grind
  have same {U : Finset V} {i j : Fin r} (hU : U.card=r)
      (hz : (colorGraph c i).IsClique (U : Set V)) (hw : (colorGraph c j).IsClique (U : Set V)) : i=j := by
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (by omega : 1<U.card)
    exact (hz hx hy hxy).2.symm.trans (hw hx hy hxy).2
  have inj : Set.InjOn A (T : Set (Fin r × V)) := by
    intro a ha b hb' he
    obtain ⟨hZa,hnA⟩ := mem_filter.mp ha
    obtain ⟨hZb,_⟩ := mem_filter.mp hb'
    have hs := (split a hZa).symm.trans ((congrArg (· ∩ C) he).trans (split b hZb))
    exact Prod.ext (same hnA (acl a hZa) (he ▸ acl b hZb)) (singleton_inj.mp hs)
  refine ⟨T.image A,?_,?_⟩
  · rw [card_image_of_injOn inj]
    have row (a : Fin r × V) (ha : a∈Z) : (B a).card  ≤  (r-2)+(if (A a).card=r then 1 else 0) := by
      have ne : a.2 ∉ B a := fun h => (mem_compl.mp (mem_filter.mp h).1) (mem_product.mp ha).2
      have sz : (A a).card=(B a).card+1 := card_insert_of_notMem ne
      have cap : (A a).card  ≤  r := by
        by_contra! high
        obtain ⟨U,hU,hnU⟩ := exists_subset_card_eq (s:=A a) (show r+1 ≤ (A a).card by omega)
        obtain ⟨x,hx,y,hy,hxy,he⟩ := hb U hnU k
        exact (mem_erase.mp (mem_product.mp ha).1).1 (((acl a ha) (hU hx) (hU hy) hxy).2.symm.trans he)
      split <;> omega
    have upper := sum_le_sum row
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,sum_boole] at upper
    change (∑ a∈Z,(B a).card)  ≤  Z.card*(r-2)+T.card at upper
    have count (j : Fin r) : (∑ x∈Cᶜ,(C.filter fun i => N j x={i}).card) = ∑ i∈C,(B (j,i)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x i => N j x={i})
    have per (x : V) (hx : x∈Cᶜ) :
        r-2+(if (N k x).Nonempty then 1 else 0)  ≤  ∑ j∈F,(C.filter fun i => N j x={i}).card :=
      full_line_unique_spoke_count hr c hb k hC (mem_compl.mp hx)
    have lower := sum_le_sum per
    rw [sum_comm (s:=Cᶜ) (t:=F)] at lower
    simp_rw [count] at lower
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,sum_boole] at lower
    rw [←sum_product'] at lower
    change Cᶜ.card*(r-2)+K.card  ≤  ∑ a∈Z,(B a).card at lower
    have total := lower.trans upper
    have hnC := C.card_add_card_compl
    rw [hC.card_eq,hn] at hnC
    have hZ : Z.card=(r-1)*r := by simp [Z,F,hC.card_eq]
    rw [hZ] at total
    have gap : Cᶜ.card=(r-1)*r+1 := by
      have e := congrArg (·*r) (show r-1+1=r by omega)
      rw [Nat.add_mul,Nat.one_mul] at e
      rw [pow_two] at hnC
      omega
    rw [gap,Nat.add_mul,Nat.one_mul] at total
    change r-2+K.card  ≤  T.card
    omega
  · intro U hU
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hU
    obtain ⟨ha,hnA⟩ := mem_filter.mp ha
    exact ⟨by rw [split a ha]; simp, a.1, (mem_erase.mp (mem_product.mp ha).1).1, acl a ha,hnA⟩

end Erdos617

-- ===== Erdos617.OddPrivateRows.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {r s : ℕ}
variable {c : Sym2 V → Fin r} {k j : Fin r} {S : Finset V}

/-- The full cliques outside an odd-endpoint core pay for most of the sparse
color's edges. The total degree excess remaining inside the core is at most sr. -/
theorem odd_core_excess (_hs : 1  ≤  s) (hr : r=2*s+1)
    (hk : 2*(colorGraph c k).edgeFinset.card  ≤  r*(r^2+1))
    (h : MinimalObstruction c k (s+1) S) (P : Finset (Finset V)) (hN : P.card=s)
    (hu : P.biUnion id=univ \ S) (hd : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hcl : ∀ T∈P,(colorGraph c k).IsNClique r T) :
    (∑ x ∈ S, ((S.filter ((colorGraph c k).Adj x)).card-r))  ≤  s*r := by
  classical
  let G := colorGraph c k
  have dis (T : Finset V) (hT : T∈P) : Disjoint S T :=
    disjoint_sdiff.mono_right (biUnion_subset.mp hu.le T hT)
  have hnot : S∉P := by
    intro hS
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<S.card by rw [h.card_eq]; omega)
    exact disjoint_left.mp (dis S hS) hx hx
  have allD : (↑(insert S P) : Set (Finset V)).PairwiseDisjoint id := by
    rw [coe_insert]
    exact hd.insert fun T hT _ => dis T hT
  have bound := boundary_edge_count G univ (insert S P) (subset_univ _) allD
  have cliqueEdges (C : Finset V) (hC : C∈P) : blockEdges G C=r.choose 2 := by
    let H := G.induce (C : Set V)
    have eq : H=⊤ := G.induce_eq_top.mpr (hcl C hC).isClique
    have eqq : H.edgeFinset=(⊤ : SimpleGraph C).edgeFinset := by
      ext e
      rw [mem_edgeFinset,mem_edgeFinset,eq]
      rfl
    change H.edgeFinset.card=r.choose 2
    rw [eqq,card_edgeFinset_top_eq_card_choose_two,Fintype.card_coe,(hcl C hC).card_eq]
  rw [sum_insert hnot,sum_congr rfl cliqueEdges,sum_const,hN,nsmul_eq_mul,Nat.cast_id,
    blockEdges_univ] at bound
  let e := ∑ x∈S, ((S.filter (G.Adj x)).card-r)
  have cost : e+S.card*r=2*blockEdges G S := by
    rw [← block_degree_sum,show S.card*r = ∑ _ ∈ S,r by simp, ← sum_add_distrib]
    exact sum_congr rfl fun x hx => Nat.sub_add_cancel (h.degree_ge x hx)
  rw [h.card_eq] at cost
  have hc := congrArg (s*·) (twice_choose_two r)
  change e  ≤  s*r
  change 2*G.edgeFinset.card  ≤  r*(r^2+1) at hk
  have poly := congrArg (r*r*·) hr
  nlinarith only [cost,hk,hc,bound,poly,Nat.zero_le (inducedEdgeSet G univ \ (insert S P).biUnion (inducedEdgeSet G)).card]

/-- On a full j-clique, an outside vertex has at most two spokes of any
specified foreign color k. -/
theorem other_clique_spokes_le_two (hb : Balanced c) (hkj : k ≠ j) {C : Finset V}
    (hC : (colorGraph c j).IsNClique r C) {x : V} (hx : x∉C) :
    (C.filter ((colorGraph c k).Adj x)).card  ≤  2 := by
  classical
  let N (l : Fin r) := C.filter ((colorGraph c l).Adj x)
  have positive (l : Fin r) (hl : l ∈ (univ.erase j).erase k) : 1 ≤ (N l).card := by
    have im := full_clique_maximum_in_other_color c hb (mem_erase.mp (mem_of_mem_erase hl)).1 hC
    by_contra! hz
    have ind := independent_insert_of_nonadjacent _ im.isIndepSet x (by
      intro y hy he
      have : 0<(N l).card := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,he⟩⟩
      omega)
    have bound := im.maximum _ ind
    rw [card_insert_of_notMem hx] at bound
    omega
  have equal (l : Fin r) : N l=C.filter (fun i => c s(x,i)=l) := by
    ext i
    by_cases hi : i∈C
    · have ne : x≠i := fun h => hx (h ▸ hi)
      simp [N,hi,ne]
    · simp [N,hi]
  have all : ∑ l,(N l).card=r := by
    simp only [equal,sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun _ _ => mem_univ _),hC.card_eq]
  have hku : k∈univ.erase j := mem_erase.mpr ⟨hkj,mem_univ _⟩
  have cut := sum_erase_add (univ.erase j) (fun l => (N l).card) hku
  have cut' := sum_erase_add univ (fun l => (N l).card) (mem_univ j)
  have low := sum_le_sum positive
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one,card_erase_of_mem hku,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at low
  change (N k).card  ≤  2
  omega

/-- A second sparse color supplies a maximum independent set in the core
with total excess at most r. Each outside vertex has at most two neighbors
in this independent set. -/
theorem odd_endpoint_cheap_anchor (hs : 1  ≤  s) (hr : r=2*s+1) (hb : Balanced c)
    (hkj : k≠j) (hk : 2*(colorGraph c k).edgeFinset.card  ≤  r*(r^2+1))
    (h : MinimalObstruction c k (s+1) S) (P Q : Finset (Finset V)) (hp : P.card=s)
    (hpu : P.biUnion id=univ \ S) (hpd : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hpc : ∀ C∈P,(colorGraph c k).IsNClique r C)
    (hq : Q.card=s) (hqd : (↑Q : Set (Finset V)).PairwiseDisjoint id)
    (hqc : ∀ C∈Q,(colorGraph c j).IsNClique r C) :
    ∃ C ∈ Q, let I := C ∩ S
      (colorGraph c k).IsNIndepSet (s+1) I ∧
      (∑ x∈I,(S.filter ((colorGraph c k).Adj x)).card)  ≤  (s+1)*r+r ∧
      ∀ x∈S \ I,(I.filter ((colorGraph c k).Adj x)).card  ≤  2 := by
  classical
  let G := colorGraph c k
  let e (x : V) := (S.filter (G.Adj x)).card-r
  have dis : (↑Q : Set (Finset V)).PairwiseDisjoint (fun C => C∩S) :=
    fun _ hC _ hD hCD => (hqd hC hD hCD).mono inter_subset_left inter_subset_left
  have inc : Q.biUnion (fun C => C∩S) ⊆ S := biUnion_subset.mpr fun _ _ => inter_subset_right
  have low := odd_core_excess hs hr hk h P hp hpu hpd hpc
  change (∑ x∈S,e x)  ≤  s*r at low
  have cap := (sum_le_sum_of_subset (f:=e) inc).trans low
  rw [sum_biUnion dis] at cap
  obtain ⟨C,hC,small⟩ : ∃ C∈Q, (∑ x∈C∩S,e x)  ≤  r := by
    by_contra! big
    have nQ := card_pos.mp (show 0<Q.card by omega)
    have z := sum_lt_sum_of_nonempty nQ big
    simp only [sum_const,hq,nsmul_eq_mul,Nat.cast_id] at z
    omega
  let I := C∩S
  have sz : I.card=s+1 := (full_clique_intersections hkj.symm hr h hp hpu ⟨hpd,hpc⟩ (hqc _ hC)).1
  have ind : G.IsIndepSet (I : Set V) := fun _ hx _ hy hxy ha =>
    hkj (ha.2.symm.trans ((hqc C hC).isClique (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy).2)
  refine ⟨C,hC,⟨ind,sz⟩,?_,?_⟩
  · have counts : (∑ x∈I,e x)+(s+1)*r = ∑ x∈I,(S.filter (G.Adj x)).card := by
      rw [←sz,show I.card*r=∑ _∈I,r by simp, ←sum_add_distrib]
      exact sum_congr rfl fun x hx => Nat.sub_add_cancel (h.degree_ge x (mem_inter.mp hx).2)
    change (∑ x∈I,e x)  ≤  r at small
    change (∑ x∈I,(S.filter (G.Adj x)).card)  ≤  _
    omega
  · intro x hx
    have hxC : x∉C := fun hxC => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨hxC,(mem_sdiff.mp hx).1⟩)
    exact (card_le_card (filter_subset_filter _ inter_subset_left)).trans
      (other_clique_spokes_le_two hb hkj (hqc _ hC) hxC)

/-- Near-full, disjoint private cliques inside a sparse odd-endpoint core.
All vertices left over meet precisely two anchors, and the sum of the row
deficits from order r is at most 3s. -/
theorem odd_endpoint_private_rows (hs : 1  ≤  s) (hr : r=2*s+1) (hb : Balanced c)
    (hkj : k≠j) (hk : 2*(colorGraph c k).edgeFinset.card  ≤  r*(r^2+1))
    (h : MinimalObstruction c k (s+1) S) (P Q : Finset (Finset V)) (hp : P.card=s)
    (hpu : P.biUnion id=univ \ S) (hpd : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hpc : ∀ C∈P,(colorGraph c k).IsNClique r C)
    (hq : Q.card=s) (hqd : (↑Q : Set (Finset V)).PairwiseDisjoint id)
    (hqc : ∀ C∈Q,(colorGraph c j).IsNClique r C) :
    ∃ (C : Finset V) (_ : C∈Q),
    let I := C∩S
    ∃ (B : I → Finset V) (X : Finset V),
      (colorGraph c k).IsNIndepSet (s+1) I ∧
      Pairwise (fun a b => Disjoint (B a) (B b)) ∧
      (∀ a, B a ⊆ S ∧ (colorGraph c k).IsClique (B a : Set V) ∧ (B a).card < r) ∧
      (∀ a, B a = S.filter (fun x => I.filter (fun y => x=y ∨ (colorGraph c k).Adj x y)={a.val})) ∧
      X=S \ univ.biUnion B ∧ (∀ x∈X, (I.filter ((colorGraph c k).Adj x)).card=2) ∧
      (∑ a, (r-(B a).card))+1=X.card ∧ X.card ≤ 3*s+1 ∧
      ∃ a, r-2 ≤ (B a).card := by
  classical
  obtain ⟨C,hC,hi,hcost,htwo⟩ := odd_endpoint_cheap_anchor hs hr hb hkj hk h P Q hp hpu hpd hpc hq hqd hqc
  let I := C∩S
  let G := colorGraph c k
  obtain ⟨B,X,hdis,hrow,xeq,xsize,eqB⟩ :=
    h.private_blocks_with_hits (show I⊆S from inter_subset_right) hi hcost
  have isz : Fintype.card I=s+1 := (Fintype.card_coe I).trans hi.card_eq
  have cap (a : I) : (B a).card < r := by
    by_contra! large
    obtain ⟨D,hD,szD⟩ := exists_subset_card_eq large
    exact h.no_clique hb (by omega) D (hD.trans (hrow a).1) ⟨(hrow a).2.subset hD,szD⟩
  let N (x : V) := I.filter (fun y => x=y ∨ G.Adj x y)
  have Nself (x : V) (hx : x ∈ I) : N x={x} := by
    ext y
    simp only [N,mem_filter,mem_singleton]
    constructor
    · rintro ⟨hy,h | h⟩
      · exact h.symm
      · exact (hi.isIndepSet hx hy h.ne h).elim
    · rintro rfl
      exact ⟨hx, Or.inl rfl⟩
  have single (x y : V) (hx : x ∈ S) (he : N x={y}) : x∈univ.biUnion B := by
    have hy : y∈I := (mem_filter.mp (show y∈N x from he ▸ mem_singleton_self _)).1
    have hb' := eqB (⟨y,hy⟩ : I)
    exact mem_biUnion.mpr ⟨⟨y,hy⟩,mem_univ _,hb' ▸ mem_filter.mpr ⟨hx,he⟩⟩
  have double (x : V) (hx : x ∈ X) : (I.filter (G.Adj x)).card=2 := by
    obtain ⟨hxS,hxout⟩ := mem_sdiff.mp (xeq ▸ hx : x∈S \ univ.biUnion B)
    have hxI : x∉I := fun hm => hxout (single x x hxS (Nself x hm))
    have upper := htwo x (mem_sdiff.mpr ⟨hxS,hxI⟩)
    have ne : N x = I.filter (G.Adj x) := by
      ext y
      by_cases h : y∈I
      · simp [N,h,show x≠y from fun eq => hxI (eq ▸ h)]
      · simp [N,h]
    by_contra fail
    have max1 : (N x).card ≤ 1 := by rw [ne]; change (I.filter (G.Adj x)).card ≤ 2 at upper; omega
    rcases Nat.eq_zero_or_pos (N x).card with hz | hz
    · have ind := independent_insert_of_nonadjacent G hi.isIndepSet x (by
        intro y hy he
        have pos : 0<(N x).card := card_pos.mpr ⟨y, mem_filter.mpr ⟨hy,Or.inr he⟩⟩
        omega)
      exact h.free (insert x I) (insert_subset hxS inter_subset_right)
        ⟨ind,by rw [card_insert_of_notMem hxI,hi.card_eq]⟩
    · obtain ⟨y,hy⟩ := card_eq_one.mp (show (N x).card=1 by omega)
      exact hxout (single x y hxS hy)
  have unionSize := card_biUnion (s:=univ) (t:=B) (fun a _ b _ hne => hdis hne)
  have total := card_sdiff_add_card_eq_card
    (show univ.biUnion B ⊆ S from biUnion_subset.mpr fun i _ => (hrow i).1)
  rw [←xeq,unionSize,h.card_eq] at total
  have cancel := sum_congr (s₁:=univ) (g:=fun _ => r) rfl (fun i _ => Nat.sub_add_cancel (cap i).le)
  rw [sum_add_distrib,sum_const,card_univ,isz,nsmul_eq_mul] at cancel
  simp only [Nat.cast_id] at cancel
  have δ : (∑ i,(r-(B i).card))+1=X.card := by omega
  refine ⟨C,hC,B,X,hi,hdis,fun i => ⟨(hrow i).1,(hrow i).2,cap i⟩,eqB,xeq,double,δ,by omega,?_⟩
  by_contra! small
  have all := sum_le_sum (s:=univ) (f:=fun _ => 3) (g:= fun i => r-(B i).card)
    (fun i _ => by have := small i; omega)
  simp only [sum_const,card_univ,isz,nsmul_eq_mul,Nat.cast_id] at all
  omega

/-- Unless there is a smaller obstruction, the core of a sparse color
contains a clique of size r−2, in addition to its s full outside cliques. -/
theorem odd_endpoint_near_full_clique (hs : 1  ≤  s) (hr : r=2*s+1)
    (hn : Fintype.card V=r^2+1) (c : Sym2 V → Fin r) (hb : Balanced c)
    (hsmall : ∀ (k : Fin r) (a : ℕ), a  ≤  s → ∀ W : Finset V, ¬MinimalObstruction c k a W) :
    ∃ (k : Fin r) (S D : Finset V), MinimalObstruction c k (s+1) S ∧ D⊆S ∧
      (colorGraph c k).IsNClique (r-2) D := by
  classical
  obtain ⟨k,j,hkj,hk,hj⟩ := odd_endpoint_two_sparse hs hr hn c hb hsmall
  obtain ⟨S,P,h,hp,hpu,hpd,hpc⟩ := odd_endpoint_of_sparse_color hs hr hn c hb k hk (hsmall k)
  obtain ⟨_,Q,_,hq,_,hqd,hqc⟩ := odd_endpoint_of_sparse_color hs hr hn c hb j hj (hsmall j)
  obtain ⟨_,_,B,_,_,_,rows,_,_,_,_,_,i,large⟩ :=
    odd_endpoint_private_rows hs hr hb hkj hk h P Q hp hpu hpd hpc hq hqd hqc
  obtain ⟨D,hD,sz⟩ := exists_subset_card_eq large
  exact ⟨k,S,D,h,hD.trans (rows i).1,⟨(rows i).2.1.subset hD,sz⟩⟩

end Erdos617

-- ===== Erdos617.OddBags.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {r : ℕ}

/-- Every color other than k needs at least |S|−r distinct edges in S.
An oriented list of pairs covering all such edges therefore limits |S|. -/
theorem foreign_pair_budget (c : Sym2 V → Fin r) (hb : Balanced c) (k : Fin r)
    (S : Finset V) (P : Finset (V × V))
    (hP : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) ≠ k → (x,y) ∈ P ∨ (y,x) ∈ P) :
    (r-1)*S.card  ≤  (r-1)*r + P.card := by
  classical
  let col (p : V × V) := c s(p.1,p.2)
  let F := univ.erase k
  have bound (j : Fin r) (hj : j ∈ F) :
      S.card  ≤  r+(P.filter fun p => col p = j).card := by
    let E := P.filter fun p => col p = j
    let H := E.image Prod.fst
    have hsmall : (S \ H).card  ≤  r := by
      by_contra! hlarge
      obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hlarge)
      obtain ⟨x, hx, y, hy, hxy, he⟩ := hb T hc j
      obtain ⟨hxS, hxH⟩ := mem_sdiff.mp (hT hx)
      obtain ⟨hyS, hyH⟩ := mem_sdiff.mp (hT hy)
      rcases hP x hxS y hyS hxy (he ▸ (mem_erase.mp hj).1) with hf | hf
      · exact hxH (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨hf,he⟩,rfl⟩)
      · exact hyH (mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨hf,by simpa [col, Sym2.eq_swap] using he⟩,rfl⟩)
    have hs := card_sdiff_add_card_inter S H
    have hi : (S ∩ H).card  ≤  E.card := (card_le_card inter_subset_right).trans card_image_le
    change S.card  ≤  r+E.card
    omega
  have hsum := sum_le_sum (s := F) bound
  rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter] at hsum
  have hf : F.card = r-1 := by simp [F]
  simp only [sum_const, hf, nsmul_eq_mul, Nat.cast_id] at hsum
  exact hsum.trans (Nat.add_le_add_left (card_filter_le ..) _)

/-- With two overlapping monochromatic cliques, all foreign pairs on their union
cross between the two outside bags. -/
theorem three_clique_bag_budget (c : Sym2 V → Fin r) (hb : Balanced c) (k : Fin r)
    (A B C : Finset V) (hd : Disjoint A B) (hd' : Disjoint (A ∪ B) C)
    (hAB : (colorGraph c k).IsClique ((A ∪ B : Finset V) : Set V))
    (hBC : (colorGraph c k).IsClique ((B ∪ C : Finset V) : Set V)) :
    (r-1)*(A.card+B.card+C.card)  ≤  (r-1)*r + A.card*C.card := by
  have h := foreign_pair_budget c hb k ((A ∪ B) ∪ C) (A ×ˢ C) (by
    intro x hx y hy hxy hcol
    have hcAB : ¬ (x ∈ A ∪ B ∧ y ∈ A ∪ B) := fun h => hcol (hAB h.1 h.2 hxy).2
    have hcBC : ¬ (x ∈ B ∪ C ∧ y ∈ B ∪ C) := fun h => hcol (hBC h.1 h.2 hxy).2
    simp only [mem_union] at hx hy hcAB hcBC
    simp only [mem_product]
    grind)
  simpa only [card_union_of_disjoint hd', card_union_of_disjoint hd, card_product] using h

/-- The sum of consecutive products along a path is bounded by the total inner
weight times s when the endpoint weights together are at most s. -/
theorem path_product_bound {s t : ℕ} (ht : 2  ≤  t) (w : Fin (t+1) → ℕ)
    (hw : ∀ i, w i  ≤  s) (hend : w 0+w (Fin.last t)  ≤  s) :
    (∑ i : Fin t, w i.castSucc*w i.succ) +
      s*(w 0+w (Fin.last t))  ≤  s*∑ i, w i := by
  let a := w (Fin.last t)
  let b := s-a
  have hab : a+b=s := by dsimp [a,b]; have := hw (Fin.last t); omega
  have hz : w 0  ≤  b := by dsimp [a,b]; omega
  let inner (i : Fin (t+1)) := if i=0 ∨ i=Fin.last t then 0 else w i
  have h0 : inner 0=0 := by simp [inner]
  have ht' : inner (Fin.last t)=0 := by simp [inner]
  have interp (x y : ℕ) (hx : x  ≤  s) (hy : y  ≤  s) : x*y  ≤  a*x+b*y := by
    rcases le_total x y with hxy | hyx
    · have h := Nat.mul_le_mul_left x hy
      nlinarith only [h, Nat.mul_le_mul_left b hxy, congrArg (·*x) hab]
    · have h := Nat.mul_le_mul_right y hx
      nlinarith only [h,Nat.mul_le_mul_left a hyx,congrArg (·*y) hab]
  have per (i : Fin t) : w i.castSucc*w i.succ  ≤  a*inner i.castSucc + b*inner i.succ := by
    have hl := Fin.castSucc_ne_last i
    have hr := Fin.succ_ne_zero i
    by_cases hi : i.castSucc = 0
    · have hi' : i.succ ≠ Fin.last t := by
        intro he
        have h1 := congrArg Fin.val hi
        have h2 := congrArg Fin.val he
        simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_succ, Fin.val_last] at h1 h2
        omega
      simp only [hi,h0,Nat.mul_zero,Nat.zero_add,inner,hr,hi',or_self,ite_false]
      exact Nat.mul_le_mul_right _ hz
    · by_cases he : i.succ = Fin.last t
      · simp only [he,ht',Nat.mul_zero,Nat.add_zero,inner,hi,hl,or_self,ite_false]
        exact Nat.le_of_eq (Nat.mul_comm ..)
      · simpa [inner,hi,hl,hr,he] using interp _ _ (hw i.castSucc) (hw i.succ)
  have edge := sum_le_sum (s := univ) fun i _ => per i
  have lc := Fin.sum_univ_castSucc inner
  have rc := Fin.sum_univ_succ inner
  rw [ht',add_zero] at lc
  rw [h0,zero_add] at rc
  simp only [sum_add_distrib, ← mul_sum, ← lc, ← rc, ← Nat.add_mul, hab] at edge
  have hne : (0 : Fin (t+1)) ≠ Fin.last t := by
    intro he
    have h := congrArg Fin.val he
    simp only [Fin.val_zero,Fin.val_last] at h
    omega
  have split (i : Fin (t+1)) :
      w i = inner i + (if i=0 then w 0 else 0) + (if i=Fin.last t then w (Fin.last t) else 0) := by
    by_cases hi : i=0
    · subst i
      simp [h0,hne]
    · by_cases h : i=Fin.last t
      · subst i
        simp [ht',hi]
      · simp [inner,hi,h]
  have hs := sum_congr (s₁ := univ) rfl fun i _ => split i
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at hs
  nlinarith only [edge, congrArg (s*·) hs]

/-- Consecutive bags of an odd cycle form cliques. The ordering starts with a
light bag, alternates with a center bag, and closes by joining the two end
light bags. Only bags in a common three-bag estimate need be disjoint. -/
structure OddCliqueBags (G : SimpleGraph V) (t : ℕ) where
  light : Fin (t+1) → Finset V
  center : Fin t → Finset V
  left_disjoint (i : Fin t) : Disjoint (light i.castSucc) (center i)
  right_disjoint (i : Fin t) : Disjoint (light i.castSucc ∪ center i) (light i.succ)
  ends_disjoint : Disjoint (light 0) (light (Fin.last t))
  left_clique (i : Fin t) : G.IsClique ((light i.castSucc ∪ center i : Finset V) : Set V)
  right_clique (i : Fin t) : G.IsClique ((center i ∪ light i.succ : Finset V) : Set V)
  ends_clique : G.IsClique ((light 0 ∪ light (Fin.last t) : Finset V) : Set V)

/-- An odd cycle of 2t+1 monochromatic clique bags can cover at most tr vertices
if each light bag and their closing pair have size at most r−1. -/
theorem odd_clique_bag_bound {t : ℕ} (hr : 2  ≤  r) (ht : 2  ≤  t)
    (c : Sym2 V → Fin r) (hb : Balanced c) (k : Fin r) (B : OddCliqueBags (colorGraph c k) t)
    (hsize : ∀ i, (B.light i).card  ≤  r-1)
    (hend : (B.light 0).card+(B.light (Fin.last t)).card  ≤  r-1) :
    (∑ i, (B.light i).card) + (∑ i, (B.center i).card)  ≤  t*r := by
  let w (i : Fin (t+1)) := (B.light i).card
  let v (i : Fin t) := (B.center i).card
  have per (i : Fin t) : (r-1)*(w i.castSucc + v i + w i.succ)  ≤ 
      (r-1)*r + w i.castSucc*w i.succ :=
    three_clique_bag_budget c hb k _ _ _ (B.left_disjoint i) (B.right_disjoint i)
      (B.left_clique i) (B.right_clique i)
  have budget := sum_le_sum (s := univ) fun i _ => per i
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id] at budget
  have path := path_product_bound ht w hsize hend
  have left := congrArg ((r-1)*·) (Fin.sum_univ_castSucc w)
  have right := congrArg ((r-1)*·) (Fin.sum_univ_succ w)
  change (∑ i, w i) + (∑ i, v i)  ≤  t*r
  have hm : (r-1)*((∑ i, w i) + (∑ i, v i))  ≤  (r-1)*(t*r) := by
    nlinarith only [path,budget,left,right]
  exact Nat.le_of_mul_le_mul_left hm (by omega)

/-- A first obstruction on tr+1 vertices cannot consist of an odd cycle of
clique bags in its obstruction color, even if extra edges join other bags. -/
theorem MinimalObstruction.no_odd_clique_bag_cover {t : ℕ} {S : Finset V} {c : Sym2 V → Fin r}
    {k : Fin r} (h : MinimalObstruction c k t S) (hb : Balanced c) (ht : 2  ≤  t)
    (htr : t < r) (B : OddCliqueBags (colorGraph c k) t) (hsub : ∀ i, B.light i ⊆ S) :
    ¬ S ⊆ univ.biUnion B.light ∪ univ.biUnion B.center := by
  intro hcover
  have cap {A : Finset V} (hAS : A ⊆ S) (hc : (colorGraph c k).IsClique (A : Set V)) :
      A.card  ≤  r-1 := by
    by_contra! hlarge
    obtain ⟨C,hCA,hn⟩ := exists_subset_card_eq (s := A) (show r  ≤  A.card by omega)
    exact h.no_clique hb htr C (hCA.trans hAS) ⟨hc.subset hCA,hn⟩
  have hsize (i : Fin (t+1)) : (B.light i).card  ≤  r-1 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact cap (hsub _) (B.ends_clique.subset (subset_union_right (s₁ := B.light 0)))
    · exact cap (hsub _) ((B.left_clique j).subset (subset_union_left (s₂ := B.center j)))
  have ends := cap (union_subset (hsub 0) (hsub (Fin.last t))) B.ends_clique
  rw [card_union_of_disjoint B.ends_disjoint] at ends
  have bound := odd_clique_bag_bound (by omega) ht c hb k B hsize ends
  have total := (card_le_card hcover).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_biUnion_le (s := univ) (t := B.light))
      (card_biUnion_le (s := univ) (t := B.center))))
  rw [h.card_eq] at total
  omega

end Erdos617

-- ===== Erdos617.BinaryAnchor.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {r t : ℕ} {c : Sym2 V → Fin r}
variable {k : Fin r} {S I : Finset V}

/-- Edges between two disjoint monochromatic cliques are scarce in the same
color. In particular, a complete monochromatic rectangle across the two rows
is bounded in terms of their size deficits. -/
private theorem rectangle_cap (hb : Balanced c) (A B U W : Finset V)
    (hA : (colorGraph c k).IsClique (A : Set V)) (hB : (colorGraph c k).IsClique (B : Set V))
    (hab : Disjoint A B) (hu : U⊆A) (hw : W⊆B)
    (hadj : ∀ u∈U, ∀ w∈W,(colorGraph c k).Adj u w)
    (ha : A.card ≤ r) (hb' : B.card ≤ r) :
    U.card*W.card  ≤  r + (r-A.card)*(r-B.card) := by
  classical
  let R := A×ˢB \ U×ˢW
  have cap := foreign_pair_budget c hb k (A∪B) R (by
    intro x hx y hy hne hc
    have noA : ¬(x∈A ∧ y∈A) := fun h => hc (hA h.1 h.2 hne).2
    have noB : ¬(x∈B ∧ y∈B) := fun h => hc (hB h.1 h.2 hne).2
    have noU : ¬(x∈U ∧ y∈W) := fun h => hc (hadj x h.1 y h.2).2
    have noW : ¬(x∈W ∧ y∈U) := fun h => hc (hadj y h.2 x h.1).symm.2
    simp only [R,mem_sdiff,mem_product,mem_union] at *
    tauto)
  have sub : U×ˢW ⊆ A×ˢB := product_subset_product hu hw
  have count := card_sdiff_add_card_eq_card sub
  change R.card + (U×ˢW).card = (A×ˢB).card at count
  rw [card_product,card_product] at count
  rw [card_union_of_disjoint hab] at cap
  have p : 0<r := lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
  have h₁ := Nat.sub_add_cancel ha
  have h₂ := Nat.sub_add_cancel hb'
  have h₃ : r-1+1=r := by omega
  nlinarith only [cap,count,congrArg ((A.card+B.card)*·) h₃,congrArg (r*·) h₃,
    congrArg (·*(r-B.card)) h₁, congrArg (A.card*·) h₂,congrArg (r*·) h₂,h₁,h₂]

/-- If all vertices of T have their closed anchor-neighborhood contained in J,
then the independence number on T is at most |J|. -/
theorem MinimalObstruction.anchor_rank_bound (h : MinimalObstruction c k t S)
    (hIS : I⊆S) (ind : (colorGraph c k).IsNIndepSet t I) (J T : Finset V) (hJI : J⊆I)
    (hTS : T⊆S) (hits : ∀ x∈T, I.filter (fun u => x=u ∨ (colorGraph c k).Adj x u) ⊆ J) :
    rankOn (colorGraph c k) T  ≤  J.card := by
  classical
  let G := colorGraph c k
  obtain ⟨H,hH,hi,hc⟩ := exists_max_indep G T
  have apart : Disjoint H (I\J) := disjoint_left.mpr (by
    intro x hx hxJ
    exact (mem_sdiff.mp hxJ).2 (hits x (hH hx) (mem_filter.mpr ⟨(mem_sdiff.mp hxJ).1, Or.inl rfl⟩)))
  have merged : G.IsIndepSet (↑(H∪(I\J)) : Set V) := by
    intro x hx y hy hxy edge
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hi hx hy hxy edge
    · exact (mem_sdiff.mp hy).2 (hits x (hH hx) (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,Or.inr edge⟩))
    · exact (mem_sdiff.mp hx).2 (hits y (hH hy) (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,Or.inr edge.symm⟩))
    · exact ind.isIndepSet (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 hxy edge
  have total := card_le_rankOn G (union_subset (hH.trans hTS) (sdiff_subset.trans hIS)) merged
  have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
  change _  ≤  rankOn (colorGraph c k) S at total
  rw [h.rank_eq hr,card_union_of_disjoint apart,hc] at total
  have count := card_sdiff_add_card_eq_card hJI
  rw [ind.card_eq] at count
  change rankOn G T  ≤  J.card
  omega

/-- A vertex with precisely two anchor hits must be close to one of the two
private cliques, uniformly in the number of anchors. -/
private theorem close_of_binary_hits (h : MinimalObstruction c k t S) (hb : Balanced c)
    (hIS : I⊆S) (ind : (colorGraph c k).IsNIndepSet t I) (B : I → Finset V)
    (hc : ∀ i, B i ⊆ S ∧ (colorGraph c k).IsClique (B i : Set V) ∧ (B i).card<r)
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hrow : ∀ i, B i=S.filter (fun x => I.filter (fun y => x=y ∨ (colorGraph c k).Adj x y)={i.val}))
    {d : ℕ} (hδ : ∀ i, r-(B i).card  ≤  d) (x : V) (hx : x∈S\univ.biUnion B)
    (h2 : (I.filter ((colorGraph c k).Adj x)).card=2) :
    ∃ i, ((B i).filter fun y => ¬(colorGraph c k).Adj x y).card  ≤  Nat.sqrt (r+d^2) := by
  classical
  let G := colorGraph c k
  let N (v : V) := I.filter fun u => v=u ∨ G.Adj v u
  obtain ⟨a,b,hab,hpair⟩ := card_eq_two.mp h2
  have hi : {a,b} ⊆ I := hpair ▸ filter_subset .. 
  let i : I := ⟨a,hi (by simp)⟩
  let j : I := ⟨b,hi (by simp)⟩
  have hij : i≠j := fun eq => hab (congrArg Subtype.val eq)
  have hxI : x∉I := by
    intro hm
    have ha : G.Adj x a := (mem_filter.mp (show a∈I.filter (G.Adj x) from hpair ▸ mem_insert_self ..)).2
    exact ind.isIndepSet hm i.prop ha.ne ha
  have nx : N x={a,b} := by
    rw [←hpair]
    ext y
    by_cases hy : y∈I
    · simp [N,hy,show x≠y from fun eq => hxI (eq ▸ hy),G]
    · simp [N,hy]
  have own (l : I) {y : V} (hy : y∈B l) : N y={l.val} := by
    rw [hrow l] at hy
    exact (mem_filter.mp hy).2
  let U := (B i).filter fun y => ¬G.Adj x y
  let W := (B j).filter fun y => ¬G.Adj x y
  have rect (y : V) (hy : y∈U) (z : V) (hz : z∈W) : G.Adj y z := by
    obtain ⟨hyi,xy⟩ := mem_filter.mp hy
    obtain ⟨hzj,xz⟩ := mem_filter.mp hz
    have xx {u : V} {l : I} (hu : u∈B l) : x≠u := by
      rintro rfl
      exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨l,mem_univ _,hu⟩)
    have yz : y≠z := fun eq => disjoint_left.mp (hd hij) hyi (eq ▸ hzj)
    by_contra no
    let T : Finset V := {x,y,z}
    have hT : T⊆S := insert_subset (mem_sdiff.mp hx).1 (insert_subset ((hc i).1 hyi) (singleton_subset_iff.mpr ((hc j).1 hzj)))
    have rk := h.anchor_rank_bound hIS ind {a,b} T hi hT (by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact nx.le
      rcases mem_insert.mp hu with rfl | hu
      · exact (own i hyi).le.trans (singleton_subset_iff.mpr (mem_insert_self ..))
      · obtain rfl := mem_singleton.mp hu
        exact (own j hzj).le.trans (singleton_subset_iff.mpr (by simp [j])))
    have hind : G.IsIndepSet (T : Set V) := by
      have cl : Gᶜ.IsNClique 3 T := SimpleGraph.is3Clique_triple_iff.mpr
        ⟨⟨xx hyi,xy⟩,⟨xx hzj,xz⟩,⟨yz,no⟩⟩
      exact (G.isNClique_compl.mp cl).isIndepSet
    have count := card_le_rankOn G (Subset.rfl : T⊆T) hind
    have valT : T.card=3 := by simp [T,xx hyi,xx hzj,yz]
    rw [valT] at count
    simp only [card_pair hab] at rk
    change rankOn G T  ≤  2 at rk
    omega
  have bound := rectangle_cap hb (B i) (B j) U W (hc i).2.1 (hc j).2.1 (hd hij)
    (filter_subset ..) (filter_subset ..) rect (hc i).2.2.le (hc j).2.2.le
  have limit := Nat.mul_le_mul (hδ i) (hδ j)
  simp only [←pow_two] at limit
  by_contra! big
  have l := Nat.mul_le_mul (Nat.succ_le_of_lt (big i)) (Nat.succ_le_of_lt (big j))
  change _  ≤  U.card*W.card at l
  have := Nat.lt_succ_sqrt' (r+d^2)
  nlinarith only [this,l,bound,limit]

/-- Whenever every exception has two anchor neighbors, a bound on the largest
private-row deficit bounds the entire palette, independently of the rank.
The adjacent private rows cannot absorb all the exceptional vertices. -/
theorem MinimalObstruction.binary_row_deficit_bound (h : MinimalObstruction c k t S) (hb : Balanced c)
    (hIS : I⊆S) (ind : (colorGraph c k).IsNIndepSet t I) (B : I → Finset V)
    (hc : ∀ i, B i ⊆ S ∧ (colorGraph c k).IsClique (B i : Set V) ∧ (B i).card<r)
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hrow : ∀ i, B i=S.filter (fun x => I.filter (fun y => x=y ∨ (colorGraph c k).Adj x y)={i.val}))
    (h2 : ∀ x∈S\univ.biUnion B, (I.filter ((colorGraph c k).Adj x)).card=2)
    (d : ℕ) (hδ : ∀ i, r-(B i).card  ≤  d) : r  ≤  4*(d+1)^2+2 := by
  classical
  let G := colorGraph c k
  let X := S \ univ.biUnion B
  let q := Nat.sqrt (r+d^2)
  let miss (x : V) (i : I) := ((B i).filter fun y => ¬G.Adj x y).card
  let Y (i : I) := X.filter fun x => miss x i  ≤  q
  have cover : S ⊆ univ.biUnion (fun i => B i ∪ Y i) := by
    intro x hx
    by_cases mem : x∈univ.biUnion B
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp mem
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ hi⟩
    · have hxX := mem_sdiff.mpr ⟨hx,mem⟩
      obtain ⟨i,hi⟩ := close_of_binary_hits h hb hIS ind B hc hd hrow hδ x hxX (h2 x hxX)
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ (mem_filter.mpr ⟨hxX,hi⟩)⟩
  obtain ⟨i,hi⟩ : ∃ i, r < (B i ∪ Y i).card := by
    by_contra! small
    have ub := (card_le_card cover).trans
      (card_biUnion_le_card_mul univ _ r (fun i _ => small i))
    rw [h.card_eq,card_univ,Fintype.card_coe,ind.card_eq] at ub
    omega
  have dis : Disjoint (B i) (Y i) := disjoint_left.mpr (by
    intro x hB hY
    exact (mem_sdiff.mp (mem_filter.mp hY).1).2 (mem_biUnion.mpr ⟨i,mem_univ _,hB⟩))
  rw [card_union_of_disjoint dis] at hi
  have rowSize := (hc i).2.2
  obtain ⟨A,hAY,hA⟩ := exists_subset_card_eq (s:=Y i) (n:=r-(B i).card+1) (by omega)
  have cap := enlarged_clique_budget c hb k (B i) A (hc i).2.1 (dis.mono_right hAY)
  have lim := sum_le_sum (s:=A) (f:=fun x => miss x i) (g:=fun _ => q)
    (fun x hx => (mem_filter.mp (hAY hx)).2)
  rw [sum_const,nsmul_eq_mul] at lim
  simp only [Nat.cast_id] at lim
  change (r-1)*((B i).card+A.card)  ≤  (r-1)*r+(∑ x∈A,miss x i)+A.card^2 at cap
  have sz : (B i).card+A.card=r+1 := by omega
  rw [sz,Nat.mul_add,Nat.mul_one] at cap
  have dlim := hδ i
  have aa : A.card ≤ d+1 := by omega
  have prod := Nat.mul_le_mul_right q aa
  have sq := Nat.pow_le_pow_left aa 2
  have small : r-1  ≤  (d+1)*q+(d+1)^2 := by omega
  have sqrt := Nat.sqrt_le' (r+d^2)
  change q^2  ≤  r+d^2 at sqrt
  have hdd := Nat.pow_le_pow_left (Nat.le_succ d) 2
  rcases le_total (d+1) q with l | l
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le l
    have gap := congrArg (·^2) hu
    have step := congrArg ((d+1)*·) hu
    nlinarith only [small,sqrt,hdd,gap,step,Nat.zero_le (u^2),Nat.sub_add_cancel (show 1 ≤ r by have := k.isLt; omega)]
  · have step := Nat.mul_le_mul_left (d+1) l
    nlinarith only [small,step,Nat.sub_add_cancel (show 1 ≤ r by have := k.isLt; omega),Nat.zero_le ((d+1)^2)]

/-- At the odd endpoint a sparse core has a binary-anchor decomposition with
mean private-row deficit less than three and an individual deficit d with
4(d+1)²+2 ≥ r. Both conclusions describe the same disjoint cliques. -/
theorem odd_endpoint_row_deficit_range [Fintype V] {s : ℕ} (hs : 1  ≤  s) (hr : r=2*s+1)
    (hn : Fintype.card V=r^2+1) (c : Sym2 V → Fin r) (hb : Balanced c)
    (hsmall : ∀ (k : Fin r) (a : ℕ), a  ≤  s → ∀ W : Finset V, ¬MinimalObstruction c k a W) :
    ∃ (k : Fin r) (S I : Finset V) (B : I → Finset V),
      MinimalObstruction c k (s+1) S ∧ (colorGraph c k).IsNIndepSet (s+1) I ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, B i ⊆ S ∧ (colorGraph c k).IsClique (B i : Set V) ∧ (B i).card<r) ∧
      (∑ i, (r-(B i).card))  ≤  3*s ∧
      (∃ i, r-2 ≤ (B i).card) ∧ ∃ i, r  ≤  4*(r-(B i).card+1)^2+2 := by
  classical
  obtain ⟨k,j,hkj,hk,hj⟩ := odd_endpoint_two_sparse hs hr hn c hb hsmall
  obtain ⟨S,P,h,hp,hpu,hpd,hpc⟩ := odd_endpoint_of_sparse_color hs hr hn c hb k hk (hsmall k)
  obtain ⟨_,Q,_,hq,_,hqd,hqc⟩ := odd_endpoint_of_sparse_color hs hr hn c hb j hj (hsmall j)
  obtain ⟨C,_,B,X,hi,hd,hcl,hrow,hX,h2,sumX,limit,lg⟩ :=
    odd_endpoint_private_rows hs hr hb hkj hk h P Q hp hpu hpd hpc hq hqd hqc
  let I:=C∩S
  have pos : (univ : Finset I).Nonempty := card_pos.mp (by rw [card_univ,Fintype.card_coe,hi.card_eq]; omega)
  obtain ⟨i,_,mx⟩ := univ.exists_max_image (fun a : I => r-(B a).card) pos
  subst X
  exact ⟨k,S,I,B,h,hi,hd,hcl,Nat.le_of_succ_le_succ (sumX.le.trans limit),lg,i,h.binary_row_deficit_bound hb inter_subset_right hi B hcl hd
    hrow h2 _ (fun a => mx a (mem_univ _))⟩

end Erdos617

-- ===== Erdos617.TriangleFreeRegular.lean =====


section

namespace Erdos617

open Finset

/-- At this order, a triangle-free regular graph of degree `r-1` has an
independent set of at least `r` vertices. -/
theorem triangle_free_regular_impossible (r : ℕ) (hr : 6  ≤  r)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2*r) (hdeg : ∀ v, G.degree v = r-1)
    (htri : G.CliqueFree 3) (hi : G.IndepSetFree r) : False := by
  classical
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  let A := G.neighborFinset v
  let B := (insert v A)ᶜ
  have memB {x : V} : x ∈ B ↔ x ≠ v ∧ ¬ G.Adj v x := by simp [B, A]
  have hA : A.card = r-1 := hdeg v
  have hB : B.card = r := by
    have := card_add_card_compl (insert v A)
    rw [card_insert_of_notMem (G.notMem_neighborFinset_self v), hA, hV] at this
    change (insert v A)ᶜ.card = r
    omega
  let D (b : V) := B.filter (G.Adj b)
  let M (a : V) := B.filter fun b => ¬ G.Adj a b
  have noTriangle {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
      False := htri {x,y,z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy,hxz,hyz⟩)
  have miss (a : V) (ha : a ∈ A) : (M a).card = 2 := by
    have hva := (G.mem_neighborFinset v a).mp ha
    have he : B.filter (G.Adj a) = (G.neighborFinset a).erase v := by
      ext b
      constructor
      · intro hb
        obtain ⟨hb, hab⟩ := mem_filter.mp hb
        exact mem_erase.mpr ⟨(memB.mp hb).1, (G.mem_neighborFinset a b).mpr hab⟩
      · intro hb
        obtain ⟨hbv, hba⟩ := mem_erase.mp hb
        have hab := (G.mem_neighborFinset a b).mp hba
        exact mem_filter.mpr ⟨memB.mpr ⟨hbv, fun hvb => noTriangle hva hvb hab⟩, hab⟩
    have hc := card_filter_add_card_filter_not (s := B) (G.Adj a)
    rw [he, card_erase_of_mem ((G.mem_neighborFinset a v).mpr hva.symm),
      G.card_neighborFinset_eq_degree, hdeg, hB] at hc
    change (B.filter fun b => ¬ G.Adj a b).card = 2
    omega
  have balance (b : V) (hb : b ∈ B) :
      (D b).card = (A.filter fun a => ¬ G.Adj a b).card := by
    let P := A.filter fun a => G.Adj a b
    have he : P ∪ D b = G.neighborFinset b := by
      ext w
      constructor
      · intro hw
        apply (G.mem_neighborFinset b w).mpr
        rcases mem_union.mp hw with hw | hw
        · exact (mem_filter.mp hw).2.symm
        · exact (mem_filter.mp hw).2
      · intro hw
        have hbw := (G.mem_neighborFinset b w).mp hw
        by_cases hwA : w ∈ A
        · exact mem_union_left _ (mem_filter.mpr ⟨hwA, hbw.symm⟩)
        · have hwB : w ∈ B := memB.mpr ⟨fun he => (memB.mp hb).2 (he ▸ hbw.symm),
              fun h => hwA ((G.mem_neighborFinset v w).mpr h)⟩
          exact mem_union_right _ (mem_filter.mpr ⟨hwB, hbw⟩)
    have hd : Disjoint P (D b) := by
      apply Finset.disjoint_left.mpr
      intro a ha h
      exact (memB.mp (mem_filter.mp h).1).2 ((G.mem_neighborFinset v a).mp (mem_filter.mp ha).1)
    have hcount := congrArg Finset.card he
    rw [card_union_of_disjoint hd, G.card_neighborFinset_eq_degree, hdeg] at hcount
    have hc := card_filter_add_card_filter_not (s := A) (fun a => G.Adj a b)
    change P.card + _ = _ at hc
    omega
  have small (b : V) (hb : b ∈ B) : (D b).card  ≤  2 := by
    by_contra! hbig
    have hn (a : V) (ha : a ∈ A) : ¬ G.Adj a b := by
      intro hab
      have hsub : D b ⊆ M a := by
        intro w hw
        obtain ⟨hwB, hbw⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨hwB, fun haw => noTriangle hab haw hbw⟩
      have hle := card_le_card hsub
      rw [miss a ha] at hle
      omega
    have hcard := balance b hb
    rw [filter_eq_self.mpr hn, hA] at hcard
    have eq : D b = B.erase b := by
      apply eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨hwB, hbw⟩ := mem_filter.mp hw
        exact mem_erase.mpr ⟨hbw.ne.symm, hwB⟩
      · rw [card_erase_of_mem hb, hB, hcard]
    have hind : G.IsIndepSet (B.erase b) := by
      rw [← eq]
      apply (G.isIndepSet_neighborSet_of_triangleFree htri b).mono
      intro x hx
      exact (mem_filter.mp hx).2
    have hlarge : G.IsIndepSet (insert v (B.erase b) : Finset V) := by
      rw [Finset.coe_insert]
      refine hind.insert (fun w hw _ => ?_)
      have hn := (memB.mp (mem_of_mem_erase hw)).2
      exact ⟨hn, fun h => hn h.symm⟩
    apply hi (insert v (B.erase b))
    refine ⟨hlarge, ?_⟩
    rw [card_insert_of_notMem (fun hv => (memB.mp (mem_of_mem_erase hv)).1 rfl),
      card_erase_of_mem hb, hB]
    omega
  have hsum : (∑ b ∈ B, (D b).card) = (r-1)*2 := by
    rw [sum_congr rfl balance, ← show (∑ a ∈ A, (M a).card) =
      ∑ b ∈ B, (A.filter fun a => ¬ G.Adj a b).card from
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun a b => ¬ G.Adj a b)]
    rw [sum_congr rfl miss]
    simp [hA]
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card by omega)
  let Y := B.filter (G.Adj a)
  have split : Y ∪ M a = B := filter_union_filter_not_eq ..
  have part : Disjoint Y (M a) := disjoint_filter_filter_not ..
  have hY (y : V) (hy : y ∈ Y) : D y = (M a).filter (G.Adj y) := by
    ext z
    have hay := (mem_filter.mp hy).2
    constructor
    · intro hz
      obtain ⟨hzB, hyz⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hzB, fun haz => noTriangle hay haz hyz⟩, hyz⟩
    · intro hz
      obtain ⟨hzM, hyz⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨(mem_filter.mp hzM).1, hyz⟩
  have hYsum : (∑ y ∈ Y, (D y).card)  ≤  (M a).card * 2 := by
    rw [sum_congr rfl (fun y hy => congrArg Finset.card (hY y hy))]
    rw [show (∑ y ∈ Y, ((M a).filter (G.Adj y)).card) =
      ∑ z ∈ M a, (Y.filter fun y => G.Adj y z).card from
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj]
    have bound (z : V) (hz : z ∈ M a) : (Y.filter fun y => G.Adj y z).card  ≤  2 := by
      apply le_trans _ (small z (mem_filter.mp hz).1)
      apply card_le_card
      intro y hy
      obtain ⟨hyY, hyz⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨(mem_filter.mp hyY).1, hyz.symm⟩
    simpa using sum_le_sum (s := M a) bound
  have hMsum : (∑ z ∈ M a, (D z).card)  ≤  (M a).card * 2 := by
    simpa using sum_le_sum (s := M a) (fun z hz => small z (mem_filter.mp hz).1)
  rw [← split, sum_union part] at hsum
  rw [miss a ha] at hYsum hMsum
  omega

end Erdos617

-- ===== Erdos617.TwoBlockBoundary.lean =====


section

namespace Erdos617

open SimpleGraph Finset

/-- Selecting one endpoint per color edge leaves an independent complement. -/
private theorem color_edges_at_least_r_on_two_blocks {V : Type*} [Fintype V] [DecidableEq V]
    (r : ℕ) (hV : Fintype.card V = 2 * r) (c : Sym2 V → Fin r) (hb : Balanced c) (j : Fin r) :
    r  ≤  (colorGraph c j).edgeFinset.card := by
  let E := (colorGraph c j).edgeFinset
  let C := E.image (fun e : Sym2 V ↦ e.out.1)
  have hC : C.card  ≤  E.card := card_image_le
  by_contra! hfew
  change E.card < r at hfew
  have hcomp : r + 1  ≤  Cᶜ.card := by rw [card_compl, hV]; omega
  obtain ⟨S, hS, hs⟩ := exists_subset_card_eq hcomp
  obtain ⟨u, hu, v, hv, huv, he⟩ := hb S hs j
  let e : Sym2 V := s(u,v)
  have heE : e ∈ E := mem_edgeFinset.mpr (show (colorGraph c j).Adj u v from ⟨huv, he⟩)
  have hcovered : e.out.1 ∈ C := mem_image_of_mem _ heE
  have hmem : e.out.1 = u ∨ e.out.1 = v := Sym2.mem_iff.mp e.out_fst_mem
  rcases hmem with eqa | eqb
  · exact mem_compl.mp (hS hu) (eqa ▸ hcovered)
  · exact mem_compl.mp (hS hv) (eqb ▸ hcovered)

/-- If the complement of a color on `2*r` vertices is triangle-free, the color
contains an `r`-clique. -/
theorem clique_on_two_blocks_of_triangle_free (r : ℕ) (hr : 6  ≤  r)
    {V : Type*} [Fintype V] [DecidableEq V] (hV : Fintype.card V = 2 * r)
    (c : Sym2 V → Fin r) (hb : Balanced c) (k : Fin r)
    (ht : (colorGraph c k)ᶜ.CliqueFree 3) :
    ∃ C, (colorGraph c k).IsNClique r C := by
  classical
  let H := (colorGraph c k)ᶜ
  by_contra hnone
  have hi : H.IndepSetFree r := by
    intro C hC
    exact hnone ⟨C, (isNIndepSet_compl _).mp hC⟩
  have hupper (v : V) : H.degree v  ≤  r - 1 := by
    by_contra! hlarge
    have hcard : r  ≤  (H.neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree]
      omega
    obtain ⟨C, hC, hs⟩ := exists_subset_card_eq hcard
    apply hi C
    refine ⟨?_, hs⟩
    have hn := H.isIndepSet_neighborSet_of_triangleFree ht v
    exact hn.mono (fun w hw ↦ (H.mem_neighborFinset v w).mp (hC hw))
  have hothers := sum_le_sum (s := univ.erase k)
    (fun j _ ↦ color_edges_at_least_r_on_two_blocks r hV c hb j)
  rw [sum_other_color_edges c k] at hothers
  simp only [sum_const, card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hothers
  have hsumH : ∑ x, H.degree x = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
  have hreg (v : V) : H.degree v = r-1 := by
    by_contra hne
    have hstrict := sum_lt_sum (s := univ) (fun x _ ↦ hupper x)
      ⟨v, mem_univ _, lt_of_le_of_ne (hupper v) hne⟩
    rw [hsumH] at hstrict
    simp only [sum_const, card_univ, nsmul_eq_mul, hV] at hstrict
    change (r - 1) * r  ≤  H.edgeFinset.card at hothers
    nlinarith only [hstrict, hothers]
  exact triangle_free_regular_impossible r hr H hV hreg ht hi

end Erdos617

-- ===== Erdos617.DeletionRank.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {r t : ℕ} {c : Sym2 V → Fin r} {k : Fin r} {S : Finset V}

/-- Below the first full clique, a set of rank at most two has order below 2r. -/
theorem rank_two_clique_free_card_lt (hb : Balanced c) (hr : 6  ≤  r) {A : Finset V}
    (clfree : ∀ C⊆A, ¬(colorGraph c k).IsNClique r C) (rk : rankOn (colorGraph c k) A  ≤  2) :
    A.card < 2*r := by
  classical
  by_contra! hn
  obtain ⟨D,hD,sz⟩ := exists_subset_card_eq hn
  let incl := Function.Embedding.subtype (· ∈ D)
  let cD (e : Sym2 D) := c (Sym2.map incl e)
  have no : (colorGraph cD k)ᶜ.CliqueFree 3 := by
    intro Q hQ
    have ind := (colorGraph cD k).isNClique_compl.mp hQ
    have hi : (colorGraph c k).IsIndepSet ((Q.map incl : Finset V) : Set V) := by
      intro x hx y hy ne edge
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
      exact ind.isIndepSet ha hb (fun eq => ne (congrArg incl eq))
        ⟨fun eq => ne (congrArg incl eq), edge.2⟩
    have sub : Q.map incl ⊆ D := by
      intro x hx
      obtain ⟨a,_,rfl⟩ := mem_map.mp hx
      exact a.prop
    have low := (card_le_rankOn _ (sub.trans hD) hi).trans rk
    rw [card_map,ind.card_eq] at low
    omega
  obtain ⟨C,hC⟩ := clique_on_two_blocks_of_triangle_free r hr
    ((Fintype.card_coe D).trans sz) cD (balanced_pullback c hb incl) k no
  apply clfree (C.map incl) (by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    exact hD a.prop)
  refine ⟨?_, (card_map _).trans hC.card_eq⟩
  intro x hx y hy hxy
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
  exact ⟨hxy,(hC.isClique ha hb (fun eq => hxy (congrArg incl eq))).2⟩

/-- A set of rank at most two inside a minimal obstruction of rank below r
has strictly fewer than 2r vertices. -/
theorem MinimalObstruction.rank_two_card_lt (h : MinimalObstruction c k t S)
    (hb : Balanced c) (hr : 6  ≤  r) (ht : t<r) {A : Finset V}
    (ha : A⊆S) (rk : rankOn (colorGraph c k) A  ≤  2) : A.card < 2*r :=
  rank_two_clique_free_card_lt hb hr (fun C sub => h.no_clique hb ht C (sub.trans ha)) rk

/-- A proper subset attaining its rank-times-r order has rank at least three. -/
theorem MinimalObstruction.three_le_tight_rank (h : MinimalObstruction c k t S)
    (hb : Balanced c) (hr : 6 ≤ r) (ht : t<r) {A : Finset V}
    (ha : A⊆S) (pos : A.Nonempty) (sz : A.card=rankOn (colorGraph c k) A*r) :
    3  ≤  rankOn (colorGraph c k) A := by
  have hp := rankOn_pos (colorGraph c k) pos
  by_contra! hl
  rcases show rankOn (colorGraph c k) A = 1 ∨ rankOn (colorGraph c k) A=2 by omega with one | two
  · rw [one,Nat.one_mul] at sz
    exact h.no_clique hb ht A ha ⟨rank_one_clique _ one,sz⟩
  · rw [two] at sz
    exact (h.rank_two_card_lt hb hr ht ha (by omega)).ne sz

/-- If a vertex-deleted minimal obstruction admits a rank-additive bipartition,
both parts have rank at least three. -/
theorem MinimalObstruction.erase_split_ranks (h : MinimalObstruction c k t S)
    (hb : Balanced c) (hr : 6 ≤ r) (ht : t<r) {v : V} (hv : v∈S) {A B : Finset V}
    (ha : A.Nonempty) (hb' : B.Nonempty) (hd : Disjoint A B) (hu : A∪B=S.erase v)
    (sum : rankOn (colorGraph c k) A+rankOn (colorGraph c k) B ≤ t) :
    3  ≤  rankOn (colorGraph c k) A ∧ 3  ≤  rankOn (colorGraph c k) B := by
  let G := colorGraph c k
  have supA : A ⊆ S.erase v := hu ▸ subset_union_left
  have supB : B ⊆ S.erase v := hu ▸ subset_union_right
  have bounds {D : Finset V} (hh : D⊆S.erase v) : D.card  ≤  rankOn G D*r := by
    obtain ⟨J,hJ,ind,sz⟩ := h.proper_subset (by omega) D (hh.trans_ssubset (erase_ssubset hv))
    exact sz.trans (Nat.mul_le_mul_right _ (card_le_rankOn _ hJ ind))
  have tot := congrArg Finset.card hu
  rw [card_union_of_disjoint hd,card_erase_of_mem hv,h.card_eq,Nat.add_sub_cancel] at tot
  have max := Nat.mul_le_mul_right r sum
  rw [Nat.add_mul] at max
  change rankOn G A*r+rankOn G B*r  ≤  t*r at max
  have a := bounds supA
  have b := bounds supB
  exact ⟨h.three_le_tight_rank hb hr ht (supA.trans (erase_subset ..)) ha (by
    change A.card=rankOn G A*r; omega), h.three_le_tight_rank hb hr ht (supB.trans (erase_subset ..)) hb' (by
    change B.card=rankOn G B*r; omega)⟩

/-- At ranks at most five, rank-inseparability persists after deleting any vertex. -/
theorem MinimalObstruction.erase_rank_inseparable (h : MinimalObstruction c k t S)
    (hb : Balanced c) (hr : 6 ≤ r) (ht : t ≤ 5) {v : V} (hv : v∈S) :
    RankInseparable (colorGraph c k) (S.erase v) := by
  have rpos : 0<r := by omega
  have tpos := h.pos
  have sz : 1<S.card := by rw [h.card_eq]; exact Nat.lt_add_one_of_le (Nat.mul_pos tpos rpos)
  have rk := (h.rank_inseparable rpos).rank_erase hv sz
  rw [h.rank_eq rpos] at rk
  refine ⟨card_pos.mp (by rw [card_erase_of_mem hv]; omega),?_⟩
  intro A B ha hb' hd hu
  rw [rk]
  by_contra! le
  obtain ⟨l,r⟩ := h.erase_split_ranks hb hr (by omega) hv ha hb' hd hu le
  omega

/-- The region supported by any pair of anchors has at most 2r−1 vertices. -/
theorem MinimalObstruction.two_anchor_card_lt (h : MinimalObstruction c k t S)
    (hb : Balanced c) (hr : 6  ≤  r) (ht : t<r) {I J T : Finset V} (hIS : I⊆S)
    (ind : (colorGraph c k).IsNIndepSet t I) (hJI : J⊆I) (sz : J.card=2)
    (hTS : T⊆S) (hits : ∀ x∈T, I.filter (fun u => x=u ∨ (colorGraph c k).Adj x u) ⊆ J) :
    T.card < 2*r :=
  h.rank_two_card_lt hb hr ht hTS ((h.anchor_rank_bound hIS ind J T hJI hTS hits).trans_eq sz)

/-- One vertex below the upper order endpoint, a tight rank bound still
forces a full clique when the rank is at least three and the slope at least five. -/
theorem exists_clique_of_saturated_rank_density_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (hi : RankInseparable G A) (d : ℕ) (hd : 5 ≤ d)
    (hα : 3 ≤ rankOn G A) (sz : A.card=d*rankOn G A)
    (he : d*A.card=blockEdges G A+(d.choose 2+1)*rankOn G A+(d-1)) :
    ∃ C ⊆ A, G.IsNClique d C := by
  classical
  have many : d*A.card<2*blockEdges G A := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hd
    obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hα
    have eq := congrArg (fun x => x*rankOn G A) (twice_choose_two d)
    rw [hm,hq,show 5+m-1=4+m by omega] at he
    rw [hm,hq] at eq sz
    rw [hm]
    nlinarith only [he,eq,sz,congrArg ((5+m)*·) sz,Nat.zero_le (m*q),Nat.zero_le m,Nat.zero_le q]
  obtain ⟨v,hv,high⟩ : ∃ v∈A, d < (A.filter (G.Adj v)).card := by
    by_contra! small
    have bound := sum_le_sum small
    rw [block_degree_sum] at bound
    simpa [Nat.mul_comm] using many.not_ge (by simpa [Nat.mul_comm] using bound)
  have big : 1<A.card := by
    have bound := Nat.mul_le_mul hd hα
    omega
  have rankeq := hi.rank_erase hv big
  obtain ⟨P,hu,hdis,hat,hs⟩ := exists_rank_partition G (A.erase v)
  have ppos : P.Nonempty := by
    by_contra! hz
    have hz' : A.erase v=∅ := by simpa [hz] using hu.symm
    have hc := card_erase_add_one hv
    rw [hz',card_empty] at hc
    omega
  obtain ⟨multi,tight,smaller⟩ := tight_augmented_parts G A hi d (by omega) he hv big high P hu hdis hat hs ppos
  have totals := card_biUnion hdis
  simp only [id_eq,hu] at totals
  have partsz : ∃ B∈P, B.card=d*rankOn G B := by
    by_contra! no
    have per (B : Finset V) (hB : B∈P) : B.card+1 ≤ d*rankOn G B := lt_of_le_of_ne (smaller B hB) (no B hB)
    have tol := sum_le_sum per
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one,←mul_sum,←totals,hs,rankeq] at tol
    have esc := card_erase_add_one hv
    have hp := card_pos.mpr ppos
    omega
  obtain ⟨B,hB,ord⟩ := partsz
  have sub : B⊆A.erase v := biUnion_subset.mp hu.le B hB
  have nv : v∉B := fun h => notMem_erase v A (sub h)
  obtain ⟨K,_,hK,rk,edge,same⟩ := augment_inseparable_on (hat B hB) v nv
  have ordK : (insert v B).card=d*rankOn K (insert v B)+1 := by rw [card_insert_of_notMem nv,rk,ord]
  have eqK : d*(insert v B).card=blockEdges K (insert v B)+(d.choose 2+1)*rankOn K (insert v B)+(d-1) := by
    simpa only [card_insert_of_notMem nv,rk,edge] using tight B hB
  obtain ⟨C,subC,hC⟩ := exists_clique_avoiding_of_rank_density_eq K (insert v B) hK d (by omega) ordK eqK v
  rw [erase_insert nv] at subC
  refine ⟨C,subC.trans (sub.trans (erase_subset ..)),?_,hC.card_eq⟩
  intro x hx y hy xy
  exact (same x (subC hx) y (subC hy)).mp (hC.isClique hx hy xy)

/-- Each part in a rank-additive decomposition of a vertex deletion costs
at least one edge of slack in the original supporting inequality. -/
theorem MinimalObstruction.erase_partition_slack (h : MinimalObstruction c k t S)
    (hb : Balanced c) (hr : 3 ≤ r) (ht : t<r) {v : V} (hv : v∈S)
    (P : Finset (Finset V)) (hu : P.biUnion id=S.erase v)
    (hd : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hi : ∀ A∈P, RankInseparable (colorGraph c k) A)
    (hs : ∑ A∈P, rankOn (colorGraph c k) A=rankOn (colorGraph c k) (S.erase v)) :
    r*S.card+P.card  ≤  blockEdges (colorGraph c k) S+(r.choose 2+1)*t+(r-1) := by
  classical
  let G := colorGraph c k
  have ins := h.rank_inseparable (by omega)
  have sz : 1<S.card := by rw [h.card_eq]; exact Nat.lt_add_one_of_le (Nat.mul_pos h.pos (by omega))
  have rk := (ins.rank_erase hv sz).trans (h.rank_eq (by omega))
  have sizes := card_biUnion hd
  simp only [id_eq,hu] at sizes
  have sub (A : Finset V) (ha : A∈P) : A⊆S.erase v := biUnion_subset.mp hu.le A ha
  have le (A : Finset V) (ha : A∈P) : A.card ≤ r*rankOn G A := by
    obtain ⟨I,hI,ind,lim⟩ := h.proper_subset (by omega) A ((sub A ha).trans_ssubset (erase_ssubset hv))
    rw [Nat.mul_comm]
    exact lim.trans (Nat.mul_le_mul_right _ (card_le_rankOn _ hI ind))
  have sumrank : ∑ A∈P, rankOn G A=t := hs.trans rk
  have order : ∀ A∈P, A.card=r*rankOn G A := by
    apply (sum_eq_sum_iff_of_le le).mp
    rw [←sizes,←mul_sum,sumrank,card_erase_of_mem hv,h.card_eq,Nat.add_sub_cancel,Nat.mul_comm]
  have ppos : P.Nonempty := by
    by_contra! empty
    have eq : S.erase v=∅ := by simpa [empty] using hu.symm
    have many := card_erase_add_one hv
    rw [eq,card_empty] at many
    omega
  have per (A : Finset V) (ha : A∈P) : r*(A.card+1)+1  ≤ 
      blockEdges G A+blockerSize G A+(r.choose 2+1)*rankOn G A+(r-1) := by
    have nv : v∉A := fun mem => notMem_erase v S (sub A ha mem)
    obtain ⟨K,_,hK,rkK,ed,same⟩ := augment_inseparable_on (hi A ha) v nv
    have lo := rank_density K (insert v A) hK r
    rw [card_insert_of_notMem nv,rkK,ed] at lo
    apply lt_of_le_of_ne lo
    intro equality
    have ordK : (insert v A).card=r*rankOn K (insert v A)+1 := by rw [card_insert_of_notMem nv,rkK,order A ha]
    obtain ⟨C,hC,hcl⟩ := exists_clique_avoiding_of_rank_density_eq K (insert v A) hK r hr ordK
      (by simpa only [card_insert_of_notMem nv,rkK,ed] using equality) v
    rw [erase_insert nv] at hC
    apply h.no_clique hb ht C (hC.trans ((sub A ha).trans (erase_subset ..)))
    exact ⟨fun x hx y hy xy => (same x (hC hx) y (hC hy)).mp (hcl.isClique hx hy xy),hcl.card_eq⟩
  have combined := sum_le_sum per
  simp only [Nat.mul_add,Nat.mul_one,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,
    Nat.mul_one,←sizes,sumrank] at combined
  have cut := rank_boundary G ins hv P ppos hu hd hi hs
  have card := congrArg (r*·) (card_erase_add_one hv)
  rw [Nat.mul_add,Nat.mul_one] at card
  have swap : P.card*(r-1)+P.card=P.card*r := by rw [←Nat.mul_succ]; congr 1; omega
  change r*S.card+P.card  ≤  blockEdges G S+(r.choose 2+1)*t+(r-1)
  omega

/-- Every first obstruction with rank at least three and below r costs at least
two edges above the rank-density supporting line. -/
theorem MinimalObstruction.rank_edge_slack_two (h : MinimalObstruction c k t S)
    (hb : Balanced c) (hr : 6 ≤ r) (ht : 3 ≤ t) (thi : t<r) :
    r*S.card+2  ≤  blockEdges (colorGraph c k) S+(r.choose 2+1)*t+(r-1) := by
  classical
  let G := colorGraph c k
  have rk := h.rank_eq (by omega)
  have orig := h.rank_edge_bound (by omega)
  have hn := h.card_eq
  have many : r*S.card < 2*blockEdges G S := by
    have ch := congrArg (fun x => x*t) (twice_choose_two r)
    change r*(t*r+1)  ≤  blockEdges G S+(r.choose 2+1)*t+(r-1) at orig
    generalize edge_count : blockEdges G S=e at orig ⊢
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hr
    obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le ht
    rw [hm,hq,show 6+m-1=5+m by omega] at orig
    rw [hm,hq] at ch hn
    rw [hm]
    nlinarith only [orig,ch,hn,congrArg ((6+m)*·) hn,Nat.zero_le (m*q),Nat.zero_le m,Nat.zero_le q]
  obtain ⟨v,hv,high⟩ : ∃ v∈S, r<(S.filter (G.Adj v)).card := by
    by_contra! small
    have bound := sum_le_sum small
    rw [block_degree_sum] at bound
    exact many.not_ge (by simpa [Nat.mul_comm] using bound)
  let A := S.erase v
  obtain ⟨P,hu,hd,hi,hs⟩ := exists_rank_partition G A
  by_cases multi : 2 ≤ P.card
  · exact (Nat.add_le_add_left multi _).trans (h.erase_partition_slack hb (by omega) thi hv P hu hd hi hs)
  have nz : P.Nonempty := by
    by_contra! emp
    have zz : A=∅ := by simpa [emp] using hu.symm
    have cA := card_erase_add_one hv
    change A.card+1=S.card at cA
    rw [zz,card_empty] at cA
    have p := Nat.mul_pos h.pos (show 0<r by omega)
    omega
  have one : P.card=1 := by have := card_pos.mpr nz; omega
  obtain ⟨T,rfl⟩ := card_eq_one.mp one
  have ze : T=A := by simpa using hu
  have ins : RankInseparable G A := ze ▸ hi T (mem_singleton_self T)
  have eq : rankOn G A=t := ((h.rank_inseparable (by omega)).rank_erase hv (by
    rw [hn]; exact Nat.lt_add_one_of_le (Nat.mul_pos (by omega) (by omega)))).trans rk
  have sz : A.card=r*rankOn G A := by
    rw [eq,Nat.mul_comm]; exact (card_erase_of_mem hv).trans (by rw [hn,Nat.add_sub_cancel])
  have lo := rank_density G A ins r
  have strict : r*A.card<blockEdges G A+(r.choose 2+1)*rankOn G A+(r-1) := by
    refine lt_of_le_of_ne lo (fun tight => ?_)
    obtain ⟨C,sub,hC⟩ := exists_clique_of_saturated_rank_density_eq G A ins r (by omega) (by rw [eq]; omega) sz tight
    exact h.no_clique hb thi C (sub.trans (erase_subset ..)) hC
  rw [eq] at strict
  have edges := blockEdges_erase_add G S v hv
  change blockEdges G A + _ = blockEdges G S at edges
  have step := congrArg (r*·) (card_erase_add_one hv)
  change r*(A.card+1)=r*S.card at step
  rw [Nat.mul_add,Nat.mul_one] at step
  change r*S.card+2  ≤  blockEdges G S+(r.choose 2+1)*t+(r-1)
  omega

/-- With at least nine colors, every first obstruction of rank below r has rank at least five. -/
theorem MinimalObstruction.five_le_of_nine_le (h : MinimalObstruction c k t S)
    (hb : Balanced c) (hr : 9 ≤ r) (ht : t<r) : 5 ≤ t := by
  have bound := h.rank_parameter_bound (by omega) hb ht
  have two := h.two_le_parameter (by omega) hb ht
  by_contra! low
  rcases show t=2 ∨ t=3 ∨ t=4 by omega with ht2 | ht3 | ht4
  · subst t; norm_num at bound; omega
  · subst t; norm_num at bound; omega
  · subst t
    norm_num at bound
    have slack := h.rank_edge_slack_two hb (by omega) (by omega) (by omega)
    rw [h.card_eq,color_blockEdges_eq] at slack
    let cp : Sym2 S → Fin r := fun e => c (Sym2.map Subtype.val e)
    have total := sum_color_edges cp
    rw [←sum_erase_add _ _ (mem_univ k),Fintype.card_coe,h.card_eq] at total
    have foreign := h.foreign_edge_sum hb (by omega)
    change (r-1)*(r*Nat.choose 4 2+2*4-1)  ≤  ∑ j∈univ.erase k, (colorGraph cp j).edgeFinset.card at foreign
    change r*(4*r+1)+2  ≤  (colorGraph cp k).edgeFinset.card+(Nat.choose r 2+1)*4+(r-1) at slack
    rcases show r=9 ∨ r=10 by omega with hr9 | hr10 <;> subst r <;> norm_num [Nat.choose] at slack total foreign <;> omega

end Erdos617

-- ===== Erdos617.SevenCore.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {c : Sym2 V → Fin 7} {k : Fin 7} {S : Finset V}

/-- Twenty-one vertices of rank at most three in a rank-four obstruction
induce at least 76 edges of the distinguished color. -/
theorem MinimalObstruction.seven_residual_edges (h : MinimalObstruction c k 4 S) (hb : Balanced c)
    {W : Finset V} (ws : W ⊆ S) (nw : W.card=21) (cap : rankOn (colorGraph c k) W ≤ 3) :
    76 ≤ blockEdges (colorGraph c k) W := by
  classical
  let G := colorGraph c k
  have ns : S.card=29 := h.card_eq
  have pw : W ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨ws,fun he => by rw [he,ns] at nw; contradiction⟩
  have bound {A : Finset V} (sub : A⊆W) : A.card ≤ rankOn G A*7 := by
    obtain ⟨I,hi,ind,sz⟩ := h.proper_subset (by decide) A (sub.trans_ssubset pw)
    exact sz.trans (Nat.mul_le_mul_right 7 (card_le_rankOn G hi ind))
  have low := bound (Subset.rfl : W⊆W)
  change rankOn G W  ≤  3 at cap
  have rw' : rankOn G W=3 := by omega
  have ins : RankInseparable G W := by
    refine ⟨card_pos.mp (by omega),?_⟩
    intro A B ha hB hd hu
    have subA : A⊆W := hu ▸ subset_union_left
    have subB : B⊆W := hu ▸ subset_union_right
    by_contra! small
    have eq := congrArg Finset.card hu
    rw [card_union_of_disjoint hd,nw] at eq
    have a := bound subA
    have b := bound subB
    have highA := h.three_le_tight_rank hb (by decide) (by decide) (subA.trans ws) ha
      (by change A.card=rankOn G A*7; omega)
    have highB := h.three_le_tight_rank hb (by decide) (by decide) (subB.trans ws) hB
      (by change B.card=rankOn G B*7; omega)
    change 3 ≤ rankOn G A at highA
    change 3 ≤ rankOn G B at highB
    omega
  have density := rank_density G W ins 7
  have strict : 7*W.card < blockEdges G W+(Nat.choose 7 2+1)*rankOn G W+(7-1) := by
    refine lt_of_le_of_ne density fun equality => ?_
    obtain ⟨C,hC,cl⟩ := exists_clique_of_saturated_rank_density_eq G W ins 7 (by decide) rw'.ge
      (by rw [nw,rw']) equality
    exact h.no_clique hb (by decide) C (hC.trans ws) cl
  norm_num [nw,rw',Nat.choose] at strict
  change 76 ≤ blockEdges G W
  omega

/-- If two nonadjacent vertices outside W have, in total, at most seven
neighbors in W, the residue contradicts the rank-two order bound. -/
theorem MinimalObstruction.seven_no_light_pair (h : MinimalObstruction c k 4 S) (hb : Balanced c)
    {W : Finset V} (ws : W⊆S) (nw : W.card=21) {y z : V}
    (ys : y∈S) (zs : z∈S) (yw : y∉W) (zw : z∉W) (yz : y≠z) (no : ¬(colorGraph c k).Adj y z)
    (light : (W.filter ((colorGraph c k).Adj y)).card+(W.filter ((colorGraph c k).Adj z)).card ≤ 7) :
    False := by
  classical
  let G := colorGraph c k
  let D := W.filter (G.Adj y) ∪ W.filter (G.Adj z)
  let A := W \ D
  have sub : D ⊆ W := union_subset (filter_subset ..) (filter_subset ..)
  have size := card_sdiff_add_card_eq_card sub
  have dcap := (card_union_le (W.filter (G.Adj y)) (W.filter (G.Adj z))).trans light
  change D.card ≤ 7 at dcap
  change A.card+D.card=W.card at size
  obtain ⟨I,hi,ind,eq⟩ := exists_max_indep G A
  have iW : I⊆W := hi.trans sdiff_subset
  have yi : y∉I := fun hy => yw (iW hy)
  have zi : z∉insert y I := by simp [Ne.symm yz,show z∉I from fun hz => zw (iW hz)]
  have ay := independent_insert_of_nonadjacent G ind y (by
    intro v hv e
    exact (mem_sdiff.mp (hi hv)).2 (mem_union_left _ (mem_filter.mpr ⟨iW hv,e⟩)))
  have az := independent_insert_of_nonadjacent G ay z (by
    intro v hv e
    rcases mem_insert.mp hv with eq | hv
    · subst v; exact no e.symm
    · exact (mem_sdiff.mp (hi hv)).2 (mem_union_right _ (mem_filter.mpr ⟨iW hv,e⟩)))
  have upper := card_le_rankOn G (insert_subset zs (insert_subset ys (iW.trans ws))) az
  rw [card_insert_of_notMem zi,card_insert_of_notMem yi,eq] at upper
  have rk : rankOn G S=4 := h.rank_eq (by decide)
  have small := h.rank_two_card_lt hb (by decide) (by decide) (sdiff_subset.trans ws : A⊆S)
    (by change rankOn G A ≤ 2; omega)
  change A.card<14 at small
  omega

end Erdos617

-- ===== Erdos617.SevenPairs.lean =====


section

namespace Erdos617

open Finset SimpleGraph

/-- In any balanced coloring with at least six colors, an (r+1)-set
containing no r-clique in the target color has two disjoint edges avoiding it. -/
theorem two_missing_pairs_of_six_le {V : Type*} [DecidableEq V] {r : ℕ} {c : Sym2 V → Fin r} {k : Fin r}
    {B : Finset V} (hr : 6 ≤ r) (hb : Balanced c) (n : B.card=r+1)
    (no : ∀ T⊆B, ¬(colorGraph c k).IsNClique r T) :
    ∃ a∈B, ∃ b∈B, ∃ u∈B, ∃ v∈B, a≠b ∧ u≠v ∧ Disjoint ({a,b}:Finset V) {u,v} ∧
      ¬(colorGraph c k).Adj a b ∧ ¬(colorGraph c k).Adj u v := by
  classical
  let G := colorGraph c k
  let N (a : V) := B.filter fun b => a≠b ∧ ¬G.Adj a b
  have avoid (a : V) (ha : a∈B) :
      ∃ u∈B.erase a, ∃ v∈B.erase a, u≠v ∧ ¬G.Adj u v := by
    by_contra! clique
    apply no (B.erase a) (erase_subset ..)
    exact ⟨fun u hu v hv uv => clique u hu v hv uv, by rw [card_erase_of_mem ha,n,Nat.add_sub_cancel]⟩
  by_contra fail
  have low (a : V) (ha : a∈B) : (N a).card  ≤  2 := by
    obtain ⟨u,hu,v,hv,uv,noUV⟩ := avoid a ha
    have sub : N a ⊆ {u,v} := by
      intro b hB
      obtain ⟨hb,ab,noAB⟩ := mem_filter.mp hB
      by_contra notin
      apply fail
      have notA : a∉({u,v}:Finset V) := by
        simp only [mem_insert,mem_singleton,not_or]
        exact ⟨Ne.symm (mem_erase.mp hu).1,Ne.symm (mem_erase.mp hv).1⟩
      refine ⟨a,ha,b,hb,u,mem_of_mem_erase hu,v,mem_of_mem_erase hv,ab,uv,?_,noAB,noUV⟩
      apply Finset.disjoint_left.mpr
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact notA
      · exact mem_singleton.mp hw ▸ notin
    exact (card_le_card sub).trans card_le_two
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<B.card by omega)
  obtain ⟨a,ha,b,hb',ab,non⟩ := avoid z hz
  have aB := mem_of_mem_erase ha
  have bB := mem_of_mem_erase hb'
  let R (z : V) := (N z).image fun w => (z,w)
  have memR {u v : V} (hv : v∈B) (hne : u≠v) (nh : ¬G.Adj u v) : (u,v)∈R u :=
    mem_image_of_mem _ (mem_filter.mpr ⟨hv,hne,nh⟩)
  have cap := foreign_pair_budget c hb k B (R a ∪ R b) (by
    intro u hu v hv uv col
    have nv : ¬G.Adj u v := fun e => col e.2
    by_cases au : a=u
    · subst u; exact Or.inl (mem_union_left _ (memR hv uv nv))
    by_cases av : a=v
    · subst v; exact Or.inr (mem_union_left _ (memR hu uv.symm (fun e => nv e.symm)))
    by_cases bu : b=u
    · subst u; exact Or.inl (mem_union_right _ (memR hv uv nv))
    by_cases bv : b=v
    · subst v; exact Or.inr (mem_union_right _ (memR hu uv.symm (fun e => nv e.symm)))
    exfalso
    apply fail
    refine ⟨a,aB,b,bB,u,hu,v,hv,ab,uv,?_,non,nv⟩
    simp [Finset.disjoint_left,au,av,bu,bv])
  have aCap : (R a).card ≤ 2 := card_image_le.trans (low a aB)
  have bCap : (R b).card ≤ 2 := card_image_le.trans (low b bB)
  have comb := card_union_le (R a) (R b)
  rw [n,Nat.mul_add,Nat.mul_one] at cap
  omega

/-- Inside eight vertices of a balanced seven-color coloring with no full
clique of the prescribed color there are two vertex-disjoint edges avoiding it. -/
theorem two_missing_pairs {V : Type*} [DecidableEq V] {c : Sym2 V → Fin 7} {k : Fin 7}
    {B : Finset V} (hb : Balanced c) (n : B.card=8)
    (no : ∀ T⊆B, ¬(colorGraph c k).IsNClique 7 T) :
    ∃ a∈B, ∃ b∈B, ∃ u∈B, ∃ v∈B, a≠b ∧ u≠v ∧ Disjoint ({a,b}:Finset V) {u,v} ∧
      ¬(colorGraph c k).Adj a b ∧ ¬(colorGraph c k).Adj u v :=
  two_missing_pairs_of_six_le (by decide) hb n no

end Erdos617

-- ===== Erdos617.SevenProfile.lean =====


section

namespace Erdos617

open Finset SimpleGraph

/-- The foreign colors leave at most 112 edges of the obstruction color.
The order and minimum degree then force a vertex of degree exactly seven. -/
theorem MinimalObstruction.seven_edge_profile {V : Type*} [DecidableEq V]
    {c : Sym2 V → Fin 7} {k : Fin 7} {S : Finset V} (h : MinimalObstruction c k 4 S)
    (hb : Balanced c) :
    blockEdges (colorGraph c k) S ≤ 112 ∧ ∃ x∈S,(S.filter ((colorGraph c k).Adj x)).card=7 := by
  classical
  let d := fun e : Sym2 S => c (Sym2.map Subtype.val e)
  have n : S.card=29 := h.card_eq
  have total := sum_color_edges d
  rw [←sum_erase_add _ _ (mem_univ k),Fintype.card_coe,n] at total
  have foreign := h.foreign_edge_sum hb (by decide)
  change (7-1)*(7*Nat.choose 4 2+2*4-1)  ≤  ∑ j∈univ.erase k, (colorGraph d j).edgeFinset.card at foreign
  norm_num [Nat.choose] at total foreign
  have limit : blockEdges (colorGraph c k) S ≤ 112 := by
    rw [color_blockEdges_eq]
    change (colorGraph d k).edgeFinset.card ≤ 112
    omega
  refine ⟨limit,?_⟩
  by_contra! hnone
  have low := sum_le_sum (s:=S) (f:=fun _ => 8) (g:=fun x => (S.filter ((colorGraph c k).Adj x)).card)
    (fun x hx => by have := h.degree_ge x hx; have := hnone x hx; omega)
  rw [block_degree_sum,sum_const,nsmul_eq_mul,n] at low
  norm_num at low
  omega

end Erdos617

-- ===== Erdos617.SevenColors.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {c : Sym2 V → Fin 7} {k : Fin 7} {S : Finset V}

/-- The closed-neighborhood reduction of Sneiderman's seven-color argument,
with a subset edge bound on the endpoints of two disjoint missing edges.
See https://github.com/Robby955/erdos-617-fixed-cases/blob/main/r7-r8/main.tex. -/
theorem MinimalObstruction.not_seven_four (h : MinimalObstruction c k 4 S) (hb : Balanced c) :
    False := by
  classical
  let G := colorGraph c k
  obtain ⟨edge,x,hx,degree⟩ := h.seven_edge_profile hb
  let N := S.filter (G.Adj x)
  let B := insert x N
  let W := S \ B
  have sub : B⊆S := insert_subset hx (filter_subset ..)
  have xn : x∉N := by simp [N]
  have sizeB : B.card=8 := by rw [show B=insert x N from rfl,card_insert_of_notMem xn]; exact congrArg (·+1) degree
  have size : S.card=29 := h.card_eq
  have szw := card_sdiff_add_card_eq_card sub
  have sizeW : W.card=21 := by change (S \ B).card=21; omega
  have union : B∪W=S := union_sdiff_of_subset sub
  have apart : Disjoint B W := disjoint_sdiff
  have wS : W⊆S := sdiff_subset
  have rk : rankOn G W ≤ 3 := by
    obtain ⟨I,hI,ind,eq⟩ := exists_max_indep G W
    have nI : x∉I := fun hm => (mem_sdiff.mp (hI hm)).2 (mem_insert_self ..)
    have add := independent_insert_of_nonadjacent G ind x (by
      intro v hv ev
      exact (mem_sdiff.mp (hI hv)).2 (mem_insert_of_mem (mem_filter.mpr ⟨wS (hI hv),ev⟩)))
    have cap := card_le_rankOn G (insert_subset hx (hI.trans wS)) add
    rw [card_insert_of_notMem nI,eq] at cap
    have re : rankOn G S=4 := h.rank_eq (by decide)
    omega
  have res : 76 ≤ blockEdges G W := h.seven_residual_edges hb wS sizeW rk
  have d (y : V) (hy : y∈B) : B.card ≤ ((B∪W).filter (G.Adj y)).card+1 := by
    rw [union,sizeB]
    exact Nat.succ_le_succ (h.degree_ge y (sub hy))
  obtain ⟨cost,ledger,_,_,_,quartet⟩ := block_account_with_subsets G B W apart d
  rw [union,sizeB] at ledger
  norm_num [Nat.choose] at ledger
  change blockEdges G S ≤ 112 at edge
  have cheap : cost ≤ 8 := by omega
  obtain ⟨a,ha,b,hb',u,hu,v,hv,ab,uv,dis,noAB,noUV⟩ := two_missing_pairs hb sizeB
    (fun T ht => h.no_clique hb (by decide) T (ht.trans sub))
  let A : Finset V := {a,b}
  let U : Finset V := {u,v}
  have aB : A⊆B := insert_subset ha (singleton_subset_iff.mpr hb')
  have uB : U⊆B := insert_subset hu (singleton_subset_iff.mpr hv)
  have lim := quartet (A∪U) (union_subset aB uB)
  rw [card_union_of_disjoint dis,sum_union dis,show A.card=2 from card_pair ab,
    show U.card=2 from card_pair uv] at lim
  simp only [sum_pair ab,sum_pair uv] at lim
  norm_num [Nat.choose] at lim
  let out (w : V) := (W.filter (G.Adj w)).card
  change out a+out b+(out u+out v) ≤ _ at lim
  have split : out a+out b ≤ 7 ∨ out u+out v ≤ 7 := by omega
  rcases split with l|l
  · exact h.seven_no_light_pair hb wS sizeW (sub ha) (sub hb') (disjoint_left.mp apart ha)
      (disjoint_left.mp apart hb') ab noAB l
  · exact h.seven_no_light_pair hb wS sizeW (sub hu) (sub hv) (disjoint_left.mp apart hu)
      (disjoint_left.mp apart hv) uv noUV l

/-- The seven-color case of the Erdős–Gyárfás conjecture. -/
theorem seven_colors [Fintype V] (hn : Fintype.card V=7^2+1)
    (c : Sym2 V → Fin 7) : ∃ (S : Finset V) (k : Fin 7), S.card=7+1 ∧
      ∀ u∈S, ∀ v∈S, u≠v → c s(u,v)≠k := by
  by_contra bad
  have hb := balanced_of_no_witness c bad
  obtain ⟨k,t,S,_,upper,h⟩ := exists_minimalObstruction_ceil_half (by decide) hn c hb
  have lt : t<7 := by omega
  obtain ⟨_,_,_,_,_,_,half,_,two,_⟩ := h.exists_nested_product_obstruction (by decide) hb lt
  obtain rfl : t=4 := by omega
  exact h.not_seven_four hb

end Erdos617

-- ===== Erdos617.LocalPaletteEnergy.lean =====


section

namespace Erdos617

open Finset SimpleGraph

/-- Rounding the uniform clique bound at an order one above a multiple
of the independence bound. -/
theorem clique_energy_floor {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a q : ℕ} (hrank : G.indepNum  ≤  a) (hn : Fintype.card V=q*a+1) :
    2*q*Fintype.card V+2*q+1  ≤  (∑ x,G.degree x)+Fintype.card V+∑ x,pointClique G x := by
  have h := (card_square_le_local_clique_energy G _ (card_le_pointClique G)).trans
    (Nat.mul_le_mul_right _ hrank)
  apply Nat.succ_le_of_lt
  by_contra! hle
  have bad := h.trans (Nat.mul_le_mul_left a hle)
  rw [hn] at bad
  nlinarith only [bad]

theorem balanced_indepNum_le {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (c : Sym2 V → Fin r) (hb : Balanced c) (k : Fin r) : (colorGraph c k).indepNum  ≤  r := by
  obtain ⟨I,hi⟩ := (colorGraph c k).exists_isNIndepSet_indepNum
  by_contra! high
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (s:=I) (show r+1 ≤ I.card by rw [hi.card_eq]; omega)
  obtain ⟨x,hx,y,hy,hxy,he⟩ := hb T ht k
  exact hi.isIndepSet (hT hx) (hT hy) hxy ⟨hxy,he⟩

/-- Upper bounds for the independence and local clique numbers on the obstruction. -/
theorem MinimalObstruction.point_clique_caps {V : Type*} [DecidableEq V] {r t : ℕ}
    {c : Sym2 V → Fin r} {k : Fin r} {S : Finset V} (h : MinimalObstruction c k t S)
    (hb : Balanced c) (htr : t < r) :
    let G := colorGraph (fun e : Sym2 S => c (Sym2.map Subtype.val e))
    (G k).indepNum  ≤  t ∧ (∀ x, pointClique (G k) x  ≤  r-1) ∧
      ∀ j ≠ k, ∀ x, pointClique (G j) x  ≤  t := by
  classical
  intro G
  have ha : (G k).indepNum  ≤  t := by
    obtain ⟨T,hT⟩ := (G k).exists_isNIndepSet_indepNum
    obtain ⟨A,hAS,hi⟩ := lift_independent_subset c k S ⟨T,hT⟩
    have bound := card_le_rankOn _ hAS hi.isIndepSet
    rwa [hi.card_eq,h.rank_eq (by omega)] at bound
  refine ⟨ha,?_,?_⟩
  · intro x
    obtain ⟨C,_,hC⟩ := exists_pointClique (G k) x
    by_contra! high
    obtain ⟨D,hD,hn⟩ := exists_subset_card_eq (s:=C) (show r ≤ C.card by rw [hC.card_eq]; omega)
    let incl := Function.Embedding.subtype (·∈S)
    apply h.no_clique hb htr (D.map incl) (fun _ hy => D.property_of_mem_map_subtype hy)
    refine ⟨?_,(card_map ..).trans hn⟩
    intro u hu v hv huv
    obtain ⟨a,ha,ea⟩ := mem_map.mp hu
    obtain ⟨b,hb',eb⟩ := mem_map.mp hv
    subst u v
    exact ⟨huv,(hC.isClique (hD ha) (hD hb') (fun e => huv (congrArg incl e))).2⟩
  · intro j hj x
    obtain ⟨C,_,hC⟩ := exists_pointClique (G j) x
    have hind : (G k).IsIndepSet (C : Set S) := fun _ hy _ hz hne he =>
      hj ((hC.isClique hy hz hne).2.symm.trans he.2)
    exact hC.card_eq ▸ hind.card_le_indepNum.trans ha

theorem sum_palette_degrees {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (c : Sym2 V → Fin r) :
    (∑ j, ∑ x,(colorGraph c j).degree x) = Fintype.card V*(Fintype.card V-1) := by
  rw [sum_comm]
  simp [sum_colorGraph_degree]

/-- The total shortfall in local clique sizes across all vertices and colors
is less than (t−3)|S|. The displayed form retains the integer rounding gain. -/
theorem MinimalObstruction.total_local_clique_deficit {V : Type*} [DecidableEq V] {r t : ℕ}
    {c : Sym2 V → Fin r} {k : Fin r} {S : Finset V} (h : MinimalObstruction c k t S)
    (hb : Balanced c) (htr : t < r) :
    let G := colorGraph (fun e : Sym2 S => c (Sym2.map Subtype.val e))
    (∑ x : S, ((r-1-pointClique (G k) x) + ∑ j∈univ.erase k,(t-pointClique (G j) x))) +
      3*S.card+3*r  ≤  t*S.card+2*t+2 := by
  classical
  intro G
  let d (j : Fin r) := ∑ x,(G j).degree x
  let w (j : Fin r) := ∑ x,pointClique (G j) x
  let F := univ.erase k
  let n := Fintype.card S
  have nc : n=S.card := Fintype.card_coe _
  have hn : n=t*r+1 := nc.trans h.card_eq
  have fsize : F.card=r-1 := by simp [F]
  have ⟨ha,ck,cj⟩ := h.point_clique_caps hb htr
  have first := clique_energy_floor (G k) ha (by simpa [Nat.mul_comm r t] using hn : n=r*t+1)
  change 2*r*n+2*r+1  ≤  d k+n+w k at first
  have per (j : Fin r) (_ : j∈F) : 2*t*n+2*t+1  ≤  d j+n+w j :=
    clique_energy_floor (G j) (balanced_indepNum_le _ (balanced_pullback c hb
      (Function.Embedding.subtype (·∈S))) j) hn
  have rest := sum_le_sum per
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,fsize] at rest
  have degrees := sum_erase_add univ d (mem_univ k)
  change (∑ j∈F,d j)+d k=∑ j,∑ x,(G j).degree x at degrees
  rw [sum_palette_degrees] at degrees
  change (∑ j∈F,d j)+d k=n*(n-1) at degrees
  have ckSum := sum_congr (s₁:=univ) rfl (fun (x:S) _ =>
    Nat.sub_add_cancel (ck x))
  change (∑ x:S,((r-1-pointClique (G k) x)+pointClique (G k) x))=∑ _ : S,(r-1) at ckSum
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at ckSum
  change (∑ x:S,(r-1-pointClique (G k) x))+w k=n*(r-1) at ckSum
  have cjSum (j : Fin r) (hj : j∈F) :
      (∑ x:S,(t-pointClique (G j) x))+w j=n*t := by
    change (∑ x:S,(t-pointClique (G j) x))+(∑ x:S,pointClique (G j) x)=n*t
    rw [←sum_add_distrib]
    calc
      _ = ∑ _ : S,t := sum_congr rfl (fun x _ => Nat.sub_add_cancel (cj j (mem_erase.mp hj).1 x))
      _ = n*t := by simp [n]
  have foreign := sum_congr rfl cjSum
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,fsize] at foreign
  rw [sum_add_distrib,Finset.sum_comm (s:=univ) (t:=F),←nc]
  have hr' : r-1+1=r := by omega
  have nn : n-1=t*r := by omega
  rw [nn] at degrees
  have mult : (r-1)*t+t=t*r := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,hr',Nat.mul_comm]
  have hcoeff : (r-1)*n+n=r*n := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,hr']
  nlinarith only [first,rest,foreign,ckSum,degrees,mult,hcoeff,hn,hr',
    congrArg (·*n) mult,congrArg (n*·) hr']

theorem MinimalObstruction.exists_local_clique_deficit {V : Type*} [DecidableEq V] {r t : ℕ}
    {c : Sym2 V → Fin r} {k : Fin r} {S : Finset V} (h : MinimalObstruction c k t S)
    (hr : 3  ≤  r) (hb : Balanced c) (htr : t < r) :
    let G := colorGraph (fun e : Sym2 S => c (Sym2.map Subtype.val e))
    ∃ x : S, (r-1-pointClique (G k) x) + (∑ j∈univ.erase k, (t-pointClique (G j) x))  ≤  t-4 := by
  classical
  intro G
  by_contra! high
  have hn := h.total_local_clique_deficit hb htr
  have low := sum_le_sum (s:=univ) (f:=fun _ : S => t-4+1) fun x _ => high x
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,Nat.cast_id] at low
  have ⟨j,_,W,_,_,_,half,_,two,_⟩ := h.exists_nested_product_obstruction hr hb htr
  have ht : t-4+1+3=t := by omega
  have step := congrArg (S.card*·) ht
  rw [Nat.mul_add,Nat.mul_comm S.card t] at step
  change _+3*S.card+3*r  ≤  t*S.card+2*t+2 at hn
  dsimp only [G] at low
  nlinarith only [step,low,hn,htr,hr]

end Erdos617

-- ===== Erdos617.GlobalCliqueEnergy.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

theorem balanced_pointClique_le (hr : 2  ≤  r) (c : Sym2 V → Fin r) (hb : Balanced c)
    (k : Fin r) (x : V) : pointClique (colorGraph c k) x  ≤  r := by
  obtain ⟨C,_,hC⟩ := exists_pointClique (colorGraph c k) x
  obtain ⟨j,hj⟩ : (univ.erase k).Nonempty := card_pos.mp (by simp; omega)
  have hind : (colorGraph c j).IsIndepSet (C : Set V) := fun _ hy _ hz hne he =>
    (mem_erase.mp hj).1 (he.2.symm.trans (hC.isClique hy hz hne).2)
  rw [←hC.card_eq]
  exact hind.card_le_indepNum.trans (balanced_indepNum_le c hb j)

/-- The total shortfall from an r-clique through every vertex in every color. -/
theorem global_clique_deficit (hr : 2  ≤  r) (hn : Fintype.card V = r^2+1)
    (c : Sym2 V → Fin r) (hb : Balanced c) :
    (∑ x : V, ∑ j, (r-pointClique (colorGraph c j) x))+2*Fintype.card V+r  ≤ 
      r*Fintype.card V+2 := by
  classical
  let n := Fintype.card V
  let w (j : Fin r) (x : V) := pointClique (colorGraph c j) x
  let d (j : Fin r) := ∑ x, (colorGraph c j).degree x
  have per (j : Fin r) : 2*r*n+2*r+1  ≤  d j+n+∑ x,w j x :=
    clique_energy_floor _ (balanced_indepNum_le c hb j) (by simpa [pow_two] using hn)
  have total := sum_le_sum (s:=univ) fun j _ => per j
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_id] at total
  have degrees : (∑ j,d j) = n*(n-1) := sum_palette_degrees c
  have costs (j : Fin r) : (∑ x, (r-w j x))+(∑ x,w j x)=n*r := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ _ : V,r := sum_congr rfl (fun x _ => Nat.sub_add_cancel (balanced_pointClique_le hr c hb j x))
      _ = n*r := by simp [n]
  have cost := sum_congr (s₁:=univ) rfl fun j _ => costs j
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_id] at cost
  change (∑ x : V, ∑ j, (r-w j x))+2*n+r  ≤  r*n+2
  rw [sum_comm]
  have eq : n-1=r*r := by simp [n,hn,pow_two]
  rw [degrees,eq] at total
  change n=r^2+1 at hn
  nlinarith only [total,cost,hn]

/-- The colors in which x lies in a monochromatic r-clique. -/
noncomputable def fullColors (c : Sym2 V → Fin r) (x : V) : Finset (Fin r) := by
  classical
  exact univ.filter fun j => ∃ C : Finset V, x∈C ∧ (colorGraph c j).IsNClique r C

theorem mem_fullColors (c : Sym2 V → Fin r) (x : V) (j : Fin r) :
    j ∈ fullColors c x ↔ ∃ C : Finset V, x∈C ∧ (colorGraph c j).IsNClique r C := by
  classical
  simp [fullColors]

private theorem fullColors_count (c : Sym2 V → Fin r) (x : V) :
    r  ≤  (∑ j, (r-pointClique (colorGraph c j) x))+(fullColors c x).card := by
  classical
  have per (j : Fin r) : 1  ≤  (r-pointClique (colorGraph c j) x) +
      (if j∈fullColors c x then 1 else 0) := by
    split
    · omega
    · rename_i hj
      by_contra! low
      obtain ⟨C,hx,hC⟩ := exists_pointClique (colorGraph c j) x
      have le : r  ≤  C.card := by rw [hC.card_eq]; omega
      by_cases hr : r=0
      · exact Fin.elim0 (hr ▸ j)
      have le' : ({x} : Finset V).card  ≤  r := by simp; omega
      obtain ⟨B,hxB,hBC,hB⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx) le' le
      exact hj ((mem_fullColors ..).mpr ⟨B,singleton_subset_iff.mp hxB,hC.isClique.subset hBC,hB⟩)
  have m := sum_le_sum (s:=univ) fun j _ => per j
  simpa [sum_add_distrib] using m

/-- An unrestricted lower bound on incidences between vertices and colors
of monochromatic cliques of order r. -/
theorem full_color_incidences (hr : 3  ≤  r) (hn : Fintype.card V=r^2+1)
    (c : Sym2 V → Fin r) (hb : Balanced c) :
    2*Fintype.card V+r  ≤  (∑ x : V,(fullColors c x).card)+2 := by
  have total := sum_le_sum (s:=univ) fun x _ => fullColors_count c x
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at total
  have cap := global_clique_deficit (by omega) hn c hb
  nlinarith only [cap,total]

/-- A single vertex in an arbitrary counterexample lies on full cliques
of at least three different colors. -/
theorem exists_three_full_colors (hr : 3  ≤  r) (hn : Fintype.card V=r^2+1)
    (c : Sym2 V → Fin r) (hb : Balanced c) : ∃ x : V, 3  ≤  (fullColors c x).card := by
  by_contra! h
  have upper := sum_le_sum (s:=univ) (g:=fun _ : V => 2) fun x _ => Nat.le_of_lt_succ (h x)
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at upper
  have lower := full_color_incidences hr hn c hb
  omega

/-- The missing-color conclusion when every vertex is contained in full
cliques of at most two colors. -/
theorem missing_of_at_most_two_full_colors (hr : 3  ≤  r) (hn : Fintype.card V=r^2+1)
    (c : Sym2 V → Fin r) (h : ∀ x : V,(fullColors c x).card  ≤  2) :
    ∃ (S : Finset V) (k : Fin r), S.card=r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u≠v → c s(u,v)≠k := by
  by_contra fail
  obtain ⟨x,hx⟩ := exists_three_full_colors hr hn c (balanced_of_no_witness c fail)
  exact (Nat.not_succ_le_self 2) (hx.trans (h x))

end Erdos617

-- ===== Erdos617.CliqueRows.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For two different cliques of maximum order, a missing edge in their
union has their entire intersection as common neighbors. -/
theorem max_clique_inter_le_codegree {s b : ℕ} (cap : ∀ x, pointClique G x ≤ s)
    (codeg : ∀ x y : V, x≠y → ¬G.Adj x y → (G.neighborFinset x∩G.neighborFinset y).card ≤ b)
    {A B : Finset V} (ha : G.IsNClique s A) (hb : G.IsNClique s B) (hne : A≠B) :
    (A∩B).card ≤ b := by
  classical
  have nonsub : ¬B⊆A := fun inc => hne ((eq_of_subset_of_card_le inc
    (by rw [ha.card_eq,hb.card_eq])).symm)
  obtain ⟨w,hw,hwA⟩ := not_subset.mp nonsub
  have bad : ¬G.IsClique (↑(A∪B) : Set V) := by
    intro cl
    have greater := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_union_left,fun eq => hwA (eq ▸ mem_union_right A hw)⟩ : A ⊂ A∪B)
    have le := (card_le_pointClique G (A∪B) cl w (mem_union_right A hw)).trans (cap w)
    rw [ha.card_eq] at greater
    omega
  have nonedge : ∃ u∈A, ∃ v∈B, u≠v ∧ ¬G.Adj u v := by
    by_contra! all
    apply bad
    intro u hu v hv ne
    rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
    · exact ha.isClique hu hv ne
    · exact all u hu v hv ne
    · exact (all v hv u hu ne.symm).symm
    · exact hb.isClique hu hv ne
  obtain ⟨u,hu,v,hv,ne,no⟩ := nonedge
  have huB : u∉B := fun hh => no (hb.isClique hh hv ne)
  have hvA : v∉A := fun hh => no (ha.isClique hu hh ne)
  apply (card_le_card ?_).trans (codeg u v ne no)
  intro z hz
  obtain ⟨za,zb⟩ := mem_inter.mp hz
  exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (ha.isClique hu za (fun eq => huB (eq ▸ zb))),
    (G.mem_neighborFinset _ _).mpr (hb.isClique hv zb (fun eq => hvA (eq ▸ za)))⟩

/-- A common point of two cliques is adjacent to every other vertex in
their union. -/
theorem clique_union_le_degree {A B : Finset V} (ha : G.IsClique (A : Set V))
    (hb : G.IsClique (B : Set V)) {x : V} (hx : x∈A∩B) : (A∪B).card  ≤  G.degree x+1 := by
  have inside : x∈A∪B := mem_union_left _ (mem_inter.mp hx).1
  have inc : (A∪B).erase x ⊆ G.neighborFinset x := by
    intro z hz
    obtain ⟨ne,hm⟩ := mem_erase.mp hz
    apply (G.mem_neighborFinset ..).mpr
    exact (mem_union.mp hm).elim (fun hh => ha (mem_inter.mp hx).1 hh ne.symm)
      (fun hh => hb (mem_inter.mp hx).2 hh ne.symm)
  have le := card_le_card inc
  rw [card_neighborFinset_eq_degree] at le
  have eq := card_erase_add_one inside
  omega

/-- On 33 vertices the degree, codegree and local clique bounds force four
disjoint 7-cliques. Each of the five remaining vertices belongs to a 6-clique. -/
theorem eight_clique_rows (hn : Fintype.card V=33) (deg : ∀ x,G.degree x ≤ 9)
    (codeg : ∀ x y : V, x≠y → ¬G.Adj x y → (G.neighborFinset x∩G.neighborFinset y).card ≤ 2)
    (cap : ∀ x,pointClique G x  ≤  7) (cost : (∑ x,(7-pointClique G x))  ≤  5) :
    ∃ Q : Finset (Finset V), Q.card=4 ∧
      (∀ A∈Q,G.IsNClique 7 A) ∧ (Q : Set (Finset V)).PairwiseDisjoint id ∧
      (Q.biUnion id)ᶜ.card=5 ∧ ∀ x∉Q.biUnion id, pointClique G x=6 := by
  classical
  let Q := univ.filter (G.IsNClique 7)
  let X := (Q.biUnion id)ᶜ
  have cl (A : Finset V) (ha : A∈Q) : G.IsNClique 7 A := (mem_filter.mp ha).2
  have dis : (Q : Set (Finset V)).PairwiseDisjoint id := by
    intro A ha B hb ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have cu := clique_union_le_degree G (cl A ha).isClique (cl B hb).isClique (mem_inter.mpr ⟨hx,hy⟩)
    have ci := max_clique_inter_le_codegree G cap codeg (cl A ha) (cl B hb) ne
    have eq := card_union_add_card_inter A B
    rw [(cl A ha).card_eq,(cl B hb).card_eq] at eq
    have := deg x
    omega
  have count := card_biUnion dis
  change (Q.biUnion id).card=∑ A∈Q,A.card at count
  rw [sum_congr rfl (fun A hA => (cl A hA).card_eq),sum_const,nsmul_eq_mul,Nat.cast_id] at count
  have sizes : X.card+(Q.biUnion id).card=33 := by simp [X,hn]
  have low (x : V) (hx : x∈X) : 1 ≤ 7-pointClique G x := by
    by_contra! small
    have top : pointClique G x=7 := by have := cap x; omega
    obtain ⟨A,ha,hA⟩ := exists_pointClique G x
    rw [top] at hA
    exact (mem_compl.mp hx) (mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,hA⟩,ha⟩)
  have per := sum_le_sum low
  have total := sum_le_sum_of_subset (f:=fun x => 7-pointClique G x) (subset_univ X)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one] at per
  have nX : X.card=5 := by omega
  refine ⟨Q,by omega,cl,dis,nX,?_⟩
  intro x hx
  have hx' : x∈X := mem_compl.mpr hx
  have eq : (∑ _x∈X,1) = ∑ x∈X,(7-pointClique G x) := by simp; omega
  have hit := (sum_eq_sum_iff_of_le low).mp eq x hx'
  omega

end Erdos617

-- ===== Erdos617.EightProfile.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- In a rank-four eight-color obstruction the target color has 143 edges,
maximum degree at most nine, and at most five total units of shortfall from
seven in its through-vertex clique sizes. -/
theorem MinimalObstruction.eight_energy_profile {c : Sym2 V → Fin 8} {k : Fin 8} {S : Finset V}
    (h : MinimalObstruction c k 4 S) (hb : Balanced c) :
    let G := colorGraph (fun e : Sym2 S => c (Sym2.map Subtype.val e)) k
    Fintype.card S=33 ∧ (∀ v : S, G.degree v ≤ 9) ∧
      (∑ v : S, (7-pointClique G v))  ≤  5 ∧ (∀ v : S, pointClique G v ≤ 7) ∧
      G.edgeFinset.card=143 := by
  classical
  intro G
  let H := colorGraph c k
  let cp : Sym2 S → Fin 8 := fun e => c (Sym2.map Subtype.val e)
  have hn : S.card=33 := h.card_eq
  have n : Fintype.card S=33 := (Fintype.card_coe S).trans hn
  obtain ⟨ind,cap,_⟩ := h.point_clique_caps hb (by decide)
  have sum := sum_color_edges cp
  rw [←sum_erase_add _ _ (mem_univ k),n] at sum
  have foreign := h.foreign_edge_sum hb (by decide)
  change (8-1)*(8*Nat.choose 4 2+2*4-1)  ≤  ∑ j∈univ.erase k,(colorGraph cp j).edgeFinset.card at foreign
  have slack := h.rank_edge_slack_two hb (by decide) (by decide) (by decide)
  rw [hn,color_blockEdges_eq] at slack
  change 8*33+2 ≤ (colorGraph cp k).edgeFinset.card+(Nat.choose 8 2+1)*4+(8-1) at slack
  norm_num [Nat.choose] at sum foreign slack
  have cnt : G.edgeFinset.card=143 := by change (colorGraph cp k).edgeFinset.card=143; omega
  have cost := clique_energy_floor (a:=4) (q:=8) G ind (by omega)
  rw [G.sum_degrees_eq_twice_card_edges,cnt,n] at cost
  have both : (∑ v:S,(7-pointClique G v))+(∑ v:S, pointClique G v) = 33*7 := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ _ : S, 7 := sum_congr rfl (fun x _ => Nat.sub_add_cancel (cap x))
      _ = 33*7 := by simp [hn]
  refine ⟨n,?_,by omega,cap,cnt⟩
  intro x
  let A := S.erase x.val
  have sep := h.erase_rank_inseparable hb (by decide) (by decide) x.prop
  have eq : rankOn H A=4 := ((h.rank_inseparable (by decide)).rank_erase x.prop (by omega)).trans (h.rank_eq (by decide))
  have sz : A.card=32 := by dsimp [A]; rw [card_erase_of_mem x.prop, hn]
  have low := rank_density H A sep 8
  have strict : 8*A.card < blockEdges H A+(Nat.choose 8 2+1)*rankOn H A+(8-1) := by
    refine lt_of_le_of_ne low (fun tight => ?_)
    obtain ⟨C,sub,hC⟩ := exists_clique_of_saturated_rank_density_eq H A sep 8 (by decide) (by omega)
      (by rw [sz,eq]) tight
    exact h.no_clique hb (by decide) C (sub.trans (erase_subset ..)) hC
  rw [sz,eq] at strict
  norm_num [Nat.choose] at strict
  have edges := blockEdges_erase_add H S x.val x.prop
  have whole : blockEdges H S=143 := (color_blockEdges_eq S c k).trans cnt
  rw [whole] at edges
  change blockEdges H A+(S.filter (H.Adj x.val)).card=143 at edges
  let incl := Function.Embedding.subtype (· ∈ S)
  have image : (G.neighborFinset x).map incl=S.filter (H.Adj x.val) := by
    ext y
    constructor
    · intro hy
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
      have e := (G.mem_neighborFinset x u).mp hu
      exact mem_filter.mpr ⟨u.prop,fun eq => e.1 (Subtype.ext eq),e.2⟩
    · intro hy
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      exact mem_map.mpr ⟨⟨y,hy⟩,(G.mem_neighborFinset ..).mpr ⟨fun eq => e.1 (congrArg Subtype.val eq), e.2⟩,rfl⟩
  have deg := congrArg Finset.card image
  rw [card_map,card_neighborFinset_eq_degree] at deg
  omega

/-- In an eight-color rank-four obstruction, two distinct nonneighbors in
the target color have at most two common neighbors. -/
theorem MinimalObstruction.eight_common_neighbors {c : Sym2 V → Fin 8} {k : Fin 8} {S : Finset V}
    (h : MinimalObstruction c k 4 S) (hb : Balanced c) :
    let G := colorGraph (fun e : Sym2 S => c (Sym2.map Subtype.val e)) k
    ∀ x y : S, x ≠ y → ¬G.Adj x y → (G.neighborFinset x ∩ G.neighborFinset y).card  ≤  2 := by
  classical
  intro G x y xy nxy
  let H := colorGraph c k
  let D := G.neighborFinset x ∪ G.neighborFinset y
  let R := (insert x (insert y D))ᶜ
  let incl := Function.Embedding.subtype (·∈S)
  let A := R.map incl
  have sub : A⊆S := fun _ hw => R.property_of_mem_map_subtype hw
  have data {w : V} (hw : w∈A) : x.val≠w ∧ y.val≠w ∧ ¬H.Adj x.val w ∧ ¬H.Adj y.val w := by
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hw
    change a∈(insert x (insert y (G.neighborFinset x ∪ G.neighborFinset y)))ᶜ at ha
    simp only [mem_compl,mem_insert,mem_union,mem_neighborFinset,not_or] at ha
    exact ⟨fun e => ha.1 (Subtype.ext e).symm,fun e => ha.2.1 (Subtype.ext e).symm,
      fun e => ha.2.2.1 ⟨fun z => ha.1 z.symm,e.2⟩,fun e => ha.2.2.2 ⟨fun z => ha.2.1 z.symm,e.2⟩⟩
  have xx : x.val≠y.val := fun e => xy (Subtype.ext e)
  have he : ¬H.Adj x.val y.val := fun e => nxy ⟨xy,e.2⟩
  obtain ⟨J,hJ,ind,eq⟩ := exists_max_indep H A
  have xJ : x.val∉J := fun hx => (data (hJ hx)).1 rfl
  have yJ : y.val∉insert x.val J := by
    rw [mem_insert,not_or]; exact ⟨xx.symm,fun hy => (data (hJ hy)).2.1 rfl⟩
  have ia := independent_insert_of_nonadjacent H ind x.val (fun _ hu => (data (hJ hu)).2.2.1)
  have ib := independent_insert_of_nonadjacent H ia y.val (by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact fun e => he e.symm
    · exact (data (hJ hz)).2.2.2)
  have rc := card_le_rankOn H (insert_subset y.prop (insert_subset x.prop (hJ.trans sub))) ib
  rw [card_insert_of_notMem yJ,card_insert_of_notMem xJ,eq] at rc
  have rce : rankOn H S=4 := h.rank_eq (by decide)
  have bound := h.rank_two_card_lt hb (by decide) (by decide) sub (by change rankOn H A ≤ 2; omega)
  have sizes : A.card=R.card := card_map _
  have ⟨n,deg,_⟩ := h.eight_energy_profile hb
  have nx : x∉insert y D := by simp [D,xy,nxy,G.adj_comm y x]
  have ny : y∉D := by simp [D,nxy]
  have total : R.card+(D.card+2)=33 := by
    rw [show D.card+2=(insert x (insert y D)).card by rw [card_insert_of_notMem nx,card_insert_of_notMem ny]]
    simpa only [R, card_compl_add_card] using n
  have degsum := card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
  change D.card+_=_+_ at degsum
  rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at degsum
  have dx : G.degree x ≤ 9 := deg x
  have dy : G.degree y ≤ 9 := deg y
  omega

end Erdos617

-- ===== Erdos617.EightRows.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- With maximum degree nine and at most two common neighbors for every
nonedge, a six-clique through an outside vertex cannot meet a seven-clique. -/
theorem no_six_clique_outside_rows (G : SimpleGraph V) [DecidableRel G.Adj]
    (deg : ∀ x, G.degree x ≤ 9) (cap : ∀ x, pointClique G x ≤ 7)
    (common : ∀ x y, x≠y → ¬G.Adj x y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2)
    (Q : Finset (Finset V)) (row : ∀ A∈Q, G.IsNClique 7 A)
    (hole : (Q.biUnion id)ᶜ.card ≤ 5) {x : V} (out : x∉Q.biUnion id)
    {C : Finset V} (six : G.IsNClique 6 C) (hx : x∈C) : False := by
  classical
  obtain ⟨y,hy,hyU⟩ : ∃ y∈C, y∈Q.biUnion id := by
    by_contra! none
    have sub : C ⊆ (Q.biUnion id)ᶜ := fun y hy => mem_compl.mpr (none y hy)
    have h := card_le_card sub
    rw [six.card_eq] at h
    omega
  obtain ⟨A,hA,hyA⟩ := mem_biUnion.mp hyU
  change y∈A at hyA
  have seven := row A hA
  have xout : x∉A := fun h => out (mem_biUnion.mpr ⟨A,hA,h⟩)
  obtain ⟨z,hz,non⟩ : ∃ z∈A, ¬G.Adj x z := by
    by_contra! near
    have big : G.IsClique (↑(insert x A) : Set V) := by
      rw [coe_insert]
      exact seven.isClique.insert (fun z hz _ => near z hz)
    have up := (card_le_pointClique G _ big x (mem_insert_self ..)).trans (cap x)
    rw [card_insert_of_notMem xout,seven.card_eq] at up
    omega
  have xz : x≠z := fun eq => xout (eq ▸ hz)
  have znot : z∉C := fun h => non (six.isClique hx h xz)
  have small : (A∩C).card ≤ 2 := by
    refine (card_le_card (t:=G.neighborFinset x ∩ G.neighborFinset z) ?_).trans (common x z xz non)
    intro w hw
    obtain ⟨wa,wc⟩ := mem_inter.mp hw
    exact mem_inter.mpr ⟨(G.mem_neighborFinset x w).mpr (six.isClique hx wc (fun eq => xout (eq ▸ wa))),
      (G.mem_neighborFinset z w).mpr (seven.isClique hz wa (fun eq => znot (eq ▸ wc)))⟩
  have neighbors : (A∪C).erase y ⊆ G.neighborFinset y := by
    intro w hw
    obtain ⟨different,mem⟩ := mem_erase.mp hw
    rcases mem_union.mp mem with ha|hc
    · exact (G.mem_neighborFinset y w).mpr (seven.isClique hyA ha different.symm)
    · exact (G.mem_neighborFinset y w).mpr (six.isClique hy hc different.symm)
  have bound := (card_le_card neighbors).trans_eq (G.card_neighborFinset_eq_degree y)
  have lower := card_erase_add_one (mem_union_left C hyA)
  have count := card_union_add_card_inter A C
  rw [seven.card_eq,six.card_eq] at count
  have := deg y
  omega

end Erdos617

-- ===== Erdos617.SmallRange.lean =====


section

namespace Erdos617

/-- The half-range and density estimates exclude every balanced coloring on
the conjectured number of vertices for three through six colors. -/
theorem missing_of_at_most_six_colors {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr : 3  ≤  r) (hmax : r  ≤  6) (hV : Fintype.card V = r^2+1) (c : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c s(u,v) ≠ k := by
  by_contra hn
  have hb := balanced_of_no_witness c hn
  obtain ⟨k, t, S, _, ht, h⟩ := exists_minimalObstruction_ceil_half hr hV c hb
  have htwo := h.two_le_parameter hr hb (by omega)
  have hbound := h.rank_parameter_bound hr hb (by omega)
  have hthree : t  ≤  3 := by omega
  interval_cases t <;> interval_cases r <;> norm_num at *

end Erdos617

-- ===== Erdos617.EightColors.lean =====


section

namespace Erdos617

open Finset SimpleGraph

/-- A rank-four obstruction cannot occur in any balanced eight-coloring. -/
theorem MinimalObstruction.not_eight_four {V : Type*} [DecidableEq V] {c : Sym2 V → Fin 8}
    {k : Fin 8} {S : Finset V} (h : MinimalObstruction c k 4 S) (hb : Balanced c) : False := by
  classical
  let G := colorGraph (fun e : Sym2 S => c (Sym2.map Subtype.val e)) k
  obtain ⟨n,deg,cost,cap,_⟩ := h.eight_energy_profile hb
  have com := h.eight_common_neighbors hb
  obtain ⟨Q,_,row,_,hole,low⟩ := eight_clique_rows G n deg com cap cost
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(Q.biUnion id)ᶜ.card by omega)
  have out : x∉Q.biUnion id := mem_compl.mp hx
  obtain ⟨C,hxC,cl⟩ := exists_pointClique G x
  rw [low x out] at cl
  exact no_six_clique_outside_rows G deg cap com Q row hole.le out cl hxC

/-- The eight-color case of the Erdős–Gyárfás conjecture. -/
theorem eight_colors {V : Type*} [Fintype V] [DecidableEq V] (hn : Fintype.card V=8^2+1)
    (c : Sym2 V → Fin 8) : ∃ (S : Finset V) (k : Fin 8), S.card=8+1 ∧
      ∀ u∈S, ∀ v∈S, u≠v → c s(u,v)≠k := by
  by_contra bad
  have hb := balanced_of_no_witness c bad
  obtain ⟨k,t,S,_,upper,h⟩ := exists_minimalObstruction_ceil_half (by decide) hn c hb
  have lt : t<8 := by omega
  obtain ⟨_,_,_,_,_,_,half,_,two,_⟩ := h.exists_nested_product_obstruction (by decide) hb lt
  obtain rfl : t=4 := by omega
  exact h.not_eight_four hb

end Erdos617

-- ===== Erdos617.ClosedNeighborhoodSlack.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {r t : ℕ} {c : Sym2 V → Fin r} {k : Fin r} {S : Finset V}

/-- A saturated subset of rank at most five cannot be split rank-additively:
each part in such a split would have rank at least three. -/
theorem MinimalObstruction.saturated_inseparable (h : MinimalObstruction c k t S)
    (hb : Balanced c) (hr : 6 ≤ r) (ht : t<r) {W : Finset V} (ws : W⊂S)
    (pos : W.Nonempty) (sat : W.card=rankOn (colorGraph c k) W*r)
    (cap : rankOn (colorGraph c k) W ≤ 5) : RankInseparable (colorGraph c k) W := by
  let G := colorGraph c k
  have bound {A : Finset V} (sub : A⊆W) : A.card  ≤  rankOn G A*r := by
    obtain ⟨I,hI,ind,lim⟩ := h.proper_subset (by omega) A (sub.trans_ssubset ws)
    exact lim.trans (Nat.mul_le_mul_right _ (card_le_rankOn _ hI ind))
  refine ⟨pos,?_⟩
  intro A B ha hB hd hu
  have subA : A⊆W := hu ▸ subset_union_left
  have subB : B⊆W := hu ▸ subset_union_right
  by_contra! small
  have eq := congrArg Finset.card hu
  rw [card_union_of_disjoint hd,sat] at eq
  have upper := Nat.mul_le_mul_right r small
  rw [Nat.add_mul] at upper
  change rankOn G A*r+rankOn G B*r  ≤  rankOn G W*r at upper
  change A.card+B.card=rankOn G W*r at eq
  have a := bound subA
  have b := bound subB
  have ra := h.three_le_tight_rank hb hr ht (subA.trans ws.le) ha (by change A.card=rankOn G A*r; omega)
  have rb := h.three_le_tight_rank hb hr ht (subB.trans ws.le) hB (by change B.card=rankOn G B*r; omega)
  omega

/-- Two independent vertices outside a saturated rank-(t−1) set together
have at least r neighbor incidences into it. -/
theorem MinimalObstruction.outside_pair_cost (h : MinimalObstruction c k t S)
    (hr : 0<r) (ht : 2 ≤ t) {W : Finset V} (ws : W⊂S) (sz : W.card=(t-1)*r)
    {a b : V} (ha : a∈S) (hb : b∈S) (na : a∉W) (nb : b∉W) (ab : a≠b)
    (non : ¬(colorGraph c k).Adj a b) :
    r  ≤  (W.filter ((colorGraph c k).Adj a)).card+(W.filter ((colorGraph c k).Adj b)).card := by
  classical
  let G := colorGraph c k
  let D := W.filter (G.Adj a) ∪ W.filter (G.Adj b)
  let A := W \ D
  have ds : D⊆W := union_subset (filter_subset ..) (filter_subset ..)
  have szA := card_sdiff_add_card_eq_card ds
  change A.card+D.card=W.card at szA
  obtain ⟨I,hI,ind,eq⟩ := exists_max_indep G A
  have iw : I⊆W := hI.trans sdiff_subset
  have ia := independent_insert_of_nonadjacent G ind a (by
    intro w hw e
    exact (mem_sdiff.mp (hI hw)).2 (mem_union_left _ (mem_filter.mpr ⟨iw hw,e⟩)))
  have ib := independent_insert_of_nonadjacent G ia b (by
    intro w hw e
    rcases mem_insert.mp hw with rfl | hw
    · exact non e.symm
    · exact (mem_sdiff.mp (hI hw)).2 (mem_union_right _ (mem_filter.mpr ⟨iw hw,e⟩)))
  have ia' : a∉I := fun hw => na (iw hw)
  have ib' : b∉insert a I := by simp [Ne.symm ab,show b∉I from fun hw => nb (iw hw)]
  have rk := card_le_rankOn G (insert_subset hb (insert_subset ha (iw.trans ws.le))) ib
  rw [card_insert_of_notMem ib',card_insert_of_notMem ia',eq] at rk
  have rt : rankOn G S=t := h.rank_eq hr
  obtain ⟨J,hJ,indJ,small⟩ := h.proper_subset hr A ((sdiff_subset : A⊆W).trans_ssubset ws)
  have low := small.trans (Nat.mul_le_mul_right r (card_le_rankOn G hJ indJ))
  have cut : rankOn G A+1 ≤ t-1 := by omega
  have mul := Nat.mul_le_mul_right r cut
  rw [Nat.add_mul,Nat.one_mul,←sz] at mul
  have dcap : D.card ≤ (W.filter (G.Adj a)).card+(W.filter (G.Adj b)).card := card_union_le _ _
  change r  ≤  (W.filter (G.Adj a)).card+(W.filter (G.Adj b)).card
  omega

/-- Deleting the closed neighborhood of a degree-r vertex leaves a saturated
rank-(t−1) set inside the obstruction. -/
theorem MinimalObstruction.degree_eq_nonneighbor_data (h : MinimalObstruction c k t S)
    (hr : 0<r) (lo : 1 ≤ t) {x : V} (hx : x∈S)
    (deg : (S.filter ((colorGraph c k).Adj x)).card=r) :
    let W := S \ insert x (S.filter ((colorGraph c k).Adj x))
    W⊂S ∧ W.card=(t-1)*r ∧ rankOn (colorGraph c k) W=t-1 := by
  classical
  dsimp only
  let G := colorGraph c k
  let B := insert x (S.filter (G.Adj x))
  let W := S \ B
  have sub : B⊆S := insert_subset hx (filter_subset ..)
  have sizeB : B.card=r+1 := by
    rw [show B=insert x (S.filter (G.Adj x)) from rfl,card_insert_of_notMem (by simp)]
    exact congrArg (·+1) deg
  have ws : W⊂S := (ssubset_iff_of_subset sdiff_subset).mpr ⟨x,hx,fun hw => (mem_sdiff.mp hw).2 (mem_insert_self ..)⟩
  have split := card_sdiff_add_card_eq_card sub
  change W.card+B.card=S.card at split
  have sumid : (t-1)*r+r=t*r := by rw [←Nat.succ_mul]; congr 1; omega
  have sz : W.card=(t-1)*r := by have := h.card_eq; omega
  have rk : rankOn G W=t-1 := by
    obtain ⟨I,hI,ind,eq⟩ := exists_max_indep G W
    have nI : x∉I := fun hm => (mem_sdiff.mp (hI hm)).2 (mem_insert_self ..)
    have add := independent_insert_of_nonadjacent G ind x (by
      intro v hv ev
      exact (mem_sdiff.mp (hI hv)).2 (mem_insert_of_mem (mem_filter.mpr ⟨ws.le (hI hv),ev⟩)))
    have cap := card_le_rankOn G (insert_subset hx (hI.trans ws.le)) add
    rw [card_insert_of_notMem nI,eq] at cap
    have rt : rankOn G S=t := h.rank_eq (by omega)
    obtain ⟨J,hJ,indJ,low⟩ := h.proper_subset (by omega) W ws
    have lr := low.trans (Nat.mul_le_mul_right r (card_le_rankOn G hJ indJ))
    rw [sz] at lr
    have := Nat.le_of_mul_le_mul_right lr (show 0<r by omega)
    omega
  exact ⟨ws,sz,rk⟩

/-- A degree-r vertex whose nonneighbors form an inseparable set costs at
least r−4 edges above the supporting rank-density inequality. -/
theorem MinimalObstruction.closed_neighborhood_slack (h : MinimalObstruction c k t S)
    (hb : Balanced c) (hr : 6 ≤ r) (lo : 4 ≤ t) (ht : t<r) {x : V} (hx : x∈S)
    (deg : (S.filter ((colorGraph c k).Adj x)).card=r)
    (ins : RankInseparable (colorGraph c k) (S \ insert x (S.filter ((colorGraph c k).Adj x)))) :
    r*S.card+(r-4)  ≤  blockEdges (colorGraph c k) S+(r.choose 2+1)*t+(r-1) := by
  classical
  let G := colorGraph c k
  let B := insert x (S.filter (G.Adj x))
  let W := S \ B
  have sub : B⊆S := insert_subset hx (filter_subset ..)
  have sizeB : B.card=r+1 := by
    rw [show B=insert x (S.filter (G.Adj x)) from rfl,card_insert_of_notMem (by simp)]
    exact congrArg (·+1) deg
  have ws : W⊂S := (ssubset_iff_of_subset sdiff_subset).mpr ⟨x,hx,fun hw => (mem_sdiff.mp hw).2 (mem_insert_self ..)⟩
  have split := card_sdiff_add_card_eq_card sub
  change W.card+B.card=S.card at split
  have sumid : (t-1)*r+r=t*r := by rw [←Nat.succ_mul]; congr 1; omega
  have sz : W.card=(t-1)*r := by have := h.card_eq; omega
  have ⟨_,_,rk⟩ := h.degree_eq_nonneighbor_data (by omega) (by omega) hx deg
  change rankOn G W=t-1 at rk
  have density := rank_density G W ins r
  have strict : r*W.card < blockEdges G W+(r.choose 2+1)*rankOn G W+(r-1) := by
    refine lt_of_le_of_ne density fun equality => ?_
    obtain ⟨C,hC,cl⟩ := exists_clique_of_saturated_rank_density_eq G W ins r (by omega) (by omega)
      (by rw [sz,rk,Nat.mul_comm]) equality
    exact h.no_clique hb ht C (hC.trans ws.le) cl
  have uni : B∪W=S := union_sdiff_of_subset sub
  have dis : Disjoint B W := disjoint_sdiff
  have md (a : V) (ha : a∈B) : B.card ≤ ((B∪W).filter (G.Adj a)).card+1 := by
    rw [uni,sizeB]; exact Nat.succ_le_succ (h.degree_ge a (sub ha))
  obtain ⟨cost,ledger,_,_,_,quartet⟩ := block_account_with_subsets G B W dis md
  obtain ⟨a,ha,b,hb',u,hu,v,hv,ab,uv,d,ab',uv'⟩ := two_missing_pairs_of_six_le hr hb sizeB
    (fun C hc => h.no_clique hb ht C (hc.trans sub))
  let out (w : V) := (W.filter (G.Adj w)).card
  have large {a b : V} (ha : a∈B) (hb : b∈B) (ne : a≠b) (non : ¬G.Adj a b) : r ≤ out a+out b :=
    h.outside_pair_cost (by omega) (by omega) ws sz (sub ha) (sub hb)
      (Finset.disjoint_left.mp dis ha) (Finset.disjoint_left.mp dis hb) ne non
  let A : Finset V := {a,b}
  let U : Finset V := {u,v}
  have aB : A⊆B := insert_subset ha (singleton_subset_iff.mpr hb')
  have uB : U⊆B := insert_subset hu (singleton_subset_iff.mpr hv)
  have lim := quartet (A∪U) (union_subset aB uB)
  rw [card_union_of_disjoint d,sum_union d,show A.card=2 from card_pair ab,
    show U.card=2 from card_pair uv] at lim
  simp only [sum_pair ab,sum_pair uv] at lim
  change out a+out b+(out u+out v) ≤ cost+6 at lim
  have la := large ha hb' ab ab'
  have lu := large hu hv uv uv'
  rw [uni,sizeB,Nat.choose_succ_succ' r 1,Nat.choose_one_right] at ledger
  rw [rk] at strict
  have nmod : W.card+r+1=S.card := by omega
  have cod := congrArg (r*·) nmod
  have prod := congrArg ((r.choose 2+1)*·) (show t-1+1=t by omega)
  have ch := twice_choose_two r
  change r*S.card+(r-4)  ≤  blockEdges G S+(r.choose 2+1)*t+(r-1)
  nlinarith only [strict,ledger,lim,la,lu,cod,prod,ch,Nat.sub_add_cancel (show 4 ≤ r by omega)]

/-- The degree-r slack bound is unconditional on the nonneighbors when
the obstruction rank is at most six. -/
theorem MinimalObstruction.closed_neighborhood_slack_of_rank_le_six
    (h : MinimalObstruction c k t S) (hb : Balanced c) (hr : 6 ≤ r) (lo : 4 ≤ t) (high : t ≤ 6)
    (ht : t<r) {x : V} (hx : x∈S) (deg : (S.filter ((colorGraph c k).Adj x)).card=r) :
    r*S.card+(r-4)  ≤  blockEdges (colorGraph c k) S+(r.choose 2+1)*t+(r-1) := by
  let W := S \ insert x (S.filter ((colorGraph c k).Adj x))
  have ⟨ws,sz,rk⟩ := h.degree_eq_nonneighbor_data (by omega) (by omega) hx deg
  change W⊂S at ws
  change W.card=(t-1)*r at sz
  change rankOn (colorGraph c k) W=t-1 at rk
  exact h.closed_neighborhood_slack hb hr lo ht hx deg (h.saturated_inseparable hb hr ht ws
    (card_pos.mp (by rw [sz]; exact Nat.mul_pos (by omega) (by omega))) (by rw [rk,sz])
    (by rw [rk]; omega))

/-- A sparse rank-five obstruction at nine colors cannot exist. -/
theorem MinimalObstruction.not_nine_five_of_edges {c : Sym2 V → Fin 9} {k : Fin 9}
    (h : MinimalObstruction c k 5 S) (hb : Balanced c) (bound : blockEdges (colorGraph c k) S ≤ 225) :
    False := by
  classical
  let G := colorGraph c k
  have sz : S.card=46 := h.card_eq
  obtain ⟨x,hx,deg⟩ : ∃ x∈S, (S.filter (G.Adj x)).card=9 := by
    by_contra! no
    have d := sum_le_sum (s:=S) (f:=fun _ => 10) (g:=fun y => (S.filter (G.Adj y)).card)
      (fun y hy => by have lo := h.degree_ge y hy; change 9 ≤ (S.filter (G.Adj y)).card at lo; have := no y hy; omega)
    rw [block_degree_sum,sum_const,nsmul_eq_mul,sz] at d
    change blockEdges G S ≤ 225 at bound
    omega
  have elim := h.closed_neighborhood_slack_of_rank_le_six hb (by decide) (by decide) (by decide) (by decide) hx deg
  rw [sz] at elim
  norm_num [Nat.choose] at elim
  omega

end Erdos617

-- ===== Erdos617.NineColors.lean =====


section

namespace Erdos617

open Finset

/-- The nine-color case follows from the sparse color at the odd endpoint.
Deleting a degree-nine closed neighborhood leaves a saturated rank-four set. -/
theorem nine_colors {V : Type*} [Fintype V] [DecidableEq V] (hn : Fintype.card V=9^2+1)
    (c : Sym2 V → Fin 9) : ∃ (S : Finset V) (k : Fin 9), S.card=9+1 ∧
      ∀ u∈S, ∀ v∈S, u≠v → c s(u,v)≠k := by
  by_contra bad
  have hb := balanced_of_no_witness c bad
  have small (k : Fin 9) (a : ℕ) (ha : a ≤ 4) (W : Finset V) (h : MinimalObstruction c k a W) : False := by
    have := h.five_le_of_nine_le hb (by decide) (by omega)
    omega
  obtain ⟨k,_,_,hk,_⟩ := odd_endpoint_two_sparse (s:=4) (by decide) (by decide) hn c hb small
  obtain ⟨S,P,h,sz,cover,dis,cl⟩ :=
    odd_endpoint_of_sparse_color (s:=4) (by decide) (by decide) hn c hb k hk (small k)
  have budget := odd_core_excess (s:=4) (by decide) (by decide) hk h P sz cover dis cl
  let G := colorGraph c k
  have sum : (∑ x∈S, ((S.filter (G.Adj x)).card-9))+S.card*9=2*blockEdges G S := by
    rw [←block_degree_sum,show S.card*9=∑ _∈S,9 by simp,←sum_add_distrib]
    exact sum_congr rfl (fun x hx => Nat.sub_add_cancel (h.degree_ge x hx))
  change (∑ x∈S, ((S.filter (G.Adj x)).card-9))  ≤  4*9 at budget
  rw [h.card_eq] at sum
  exact h.not_nine_five_of_edges hb (by change blockEdges G S ≤ 225; omega)

end Erdos617

-- ===== Erdos617.ThreePairCosts.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {r : ℕ} {c : Sym2 V → Fin r} {k : Fin r}

private theorem two_pair_weight (hr : 6 ≤ r) (hb : Balanced c) {B : Finset V}
    (size : B.card=r+1) (no : ∀ T⊆B, ¬(colorGraph c k).IsNClique r T)
    (w : V → ℕ) (L : ℕ)
    (cover : ∀ a∈B, ∀ b∈B, a≠b → ¬(colorGraph c k).Adj a b → L ≤ w a+w b) :
    ∃ A⊆B, A.card=4 ∧ 2*L ≤ ∑ z∈A,w z := by
  obtain ⟨a,ha,b,hb',u,hu,v,hv,ab,uv,d,nn,nn'⟩ := two_missing_pairs_of_six_le hr hb size no
  refine ⟨{a,b}∪{u,v},union_subset (insert_subset ha (singleton_subset_iff.mpr hb'))
    (insert_subset hu (singleton_subset_iff.mpr hv)),by rw [card_union_of_disjoint d,card_pair ab,card_pair uv],?_⟩
  rw [sum_union d,sum_pair ab,sum_pair uv]
  have := cover a ha b hb' ab nn
  have := cover u hu v hv uv nn'
  omega

/-- The endpoint cost forced by one, two or three disjoint missing edges
in sets of sizes r, r+1 and r+2 respectively. -/
theorem missing_edge_endpoint_cost (hr : 10 ≤ r) (hb : Balanced c) {B : Finset V}
    (no : ∀ T⊆B, ¬(colorGraph c k).IsNClique r T) (w : V → ℕ) {L cost : ℕ}
    (cover : ∀ a∈B, ∀ b∈B, a≠b → ¬(colorGraph c k).Adj a b → L ≤ w a+w b)
    (bound : ∀ A⊆B,(∑ a∈A,w a) ≤ cost+A.card.choose 2) :
    (B.card=r → L ≤ cost+1) ∧ (B.card=r+1 → 2*L ≤ cost+6) ∧ (B.card=r+2 → 3*L ≤ cost+15) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro sz
    obtain ⟨a,ha,b,hb',hne,nn⟩ : ∃ a∈B, ∃ b∈B, a≠b ∧ ¬(colorGraph c k).Adj a b := by
      by_contra! every
      exact no B Subset.rfl ⟨every,sz⟩
    have lim := bound {a,b} (insert_subset ha (singleton_subset_iff.mpr hb'))
    rw [card_pair hne,sum_pair hne] at lim
    exact (cover a ha b hb' hne nn).trans lim
  · intro sz
    obtain ⟨A,sub,n,large⟩ := two_pair_weight (by omega) hb sz no w L cover
    exact large.trans (by simpa [n,Nat.choose] using bound A sub)
  · intro sz
    by_contra! low
    have four (z : V) (hz : z∈B) : ∃ A⊆B.erase z, A.card=4 ∧ 2*L ≤ ∑ u∈A,w u :=
      two_pair_weight (by omega) hb (by rw [card_erase_of_mem hz,sz]; omega)
        (fun C sub => no C (sub.trans (erase_subset ..))) w L
        (fun a ha b hb' => cover a (mem_of_mem_erase ha) b (mem_of_mem_erase hb'))
    let N (x : V) := B.filter (fun u => x≠u ∧ ¬(colorGraph c k).Adj x u)
    have hit {A : Finset V} (sub : A⊆B) (n : A.card=4) (lar : 2*L ≤ ∑ u∈A,w u)
        {u v : V} (hu : u∈B) (hv : v∈B) (uv : u≠v) (nn : ¬(colorGraph c k).Adj u v) : u∈A ∨ v∈A := by
      by_contra! far
      have dis : Disjoint A ({u,v}:Finset V) := by
        apply Finset.disjoint_left.mpr
        intro z hz hz'
        rcases mem_insert.mp hz' with eq | eq
        · exact far.1 (eq ▸ hz)
        · exact far.2 (mem_singleton.mp eq ▸ hz)
      have cap := bound (A∪{u,v}) (union_subset sub (insert_subset hu (singleton_subset_iff.mpr hv)))
      rw [card_union_of_disjoint dis,n,card_pair uv,sum_union dis,sum_pair uv] at cap
      have p := cover u hu v hv uv nn
      norm_num [Nat.choose] at cap
      omega
    have small (z : V) (hz : z∈B) : (N z).card ≤ 4 := by
      obtain ⟨A,sub,n,lar⟩ := four z hz
      refine (card_le_card (t:=A) ?_).trans n.le
      intro w hw
      obtain ⟨hw,d,nn⟩ := mem_filter.mp hw
      exact (hit (sub.trans (erase_subset ..)) n lar hz hw d nn).resolve_left (fun h => notMem_erase z B (sub h))
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0<B.card)
    obtain ⟨A,sub,n,lar⟩ := four z hz
    let R (u : V) := (N u).image (fun v => (u,v))
    have cap := foreign_pair_budget c hb k B (A.biUnion R) (by
      intro a ha b hb' ab col
      have nn : ¬(colorGraph c k).Adj a b := fun e => col e.2
      rcases hit (sub.trans (erase_subset ..)) n lar ha hb' ab nn with aA|bA
      · exact Or.inl (mem_biUnion.mpr ⟨a,aA,mem_image_of_mem _ (mem_filter.mpr ⟨hb',ab,nn⟩)⟩)
      · exact Or.inr (mem_biUnion.mpr ⟨b,bA,mem_image_of_mem _ (mem_filter.mpr ⟨ha,ab.symm,fun e => nn e.symm⟩)⟩))
    have upper := (card_biUnion_le : (A.biUnion R).card ≤ ∑ a∈A,(R a).card).trans
      (sum_le_sum (s:=A) (g:=fun _ => 4) (fun a ha => card_image_le.trans (small a (mem_of_mem_erase (sub ha)))))
    rw [sz,Nat.mul_add] at cap
    simp [n] at upper
    omega

end Erdos617

-- ===== Erdos617.RankFiveShell.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {r t : ℕ} {c : Sym2 V → Fin r} {k : Fin r} {S : Finset V}

/-- Minimum-degree elimination records the edge cost and the total weight
of any set of endpoints used to bound that cost. -/
theorem rank_shell_account (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (pos : A.Nonempty) :
    ∃ d W cost B, W⊂A ∧ W.card+d+1=A.card ∧ rankOn G W+1 ≤ rankOn G A ∧
      blockEdges G A=(d+1).choose 2+cost+blockEdges G W ∧ A.card*d ≤ 2*blockEdges G A ∧
      B⊆A ∧ B.card=d+1 ∧
      ∀ L, (∀ D⊆W, rankOn G D+2 ≤ rankOn G A → D.card+L ≤ W.card) →
        ∃ w : V → ℕ, (∀ a∈B, ∀ b∈B, a≠b → ¬G.Adj a b → L ≤ w a+w b) ∧
          ∀ U⊆B, (∑ u∈U,w u)  ≤  cost+U.card.choose 2 := by
  classical
  let deg (z : V) := (A.filter (G.Adj z)).card
  obtain ⟨x,hx,min⟩ := A.exists_min_image deg pos
  let B := insert x (A.filter (G.Adj x))
  let W := A \ B
  have ba : B⊆A := insert_subset hx (filter_subset ..)
  have sz : B.card=deg x+1 := card_insert_of_notMem (by simp)
  have ws : W⊂A := (ssubset_iff_of_subset sdiff_subset).mpr ⟨x,hx,fun h => (mem_sdiff.mp h).2 (mem_insert_self ..)⟩
  have n := card_sdiff_add_card_eq_card ba
  change W.card+B.card=A.card at n
  have dis : Disjoint B W := disjoint_sdiff
  have uni : B∪W=A := union_sdiff_of_subset ba
  have mind (z : V) (hz : z∈B) : B.card ≤ ((B∪W).filter (G.Adj z)).card+1 := by
    rw [uni,sz]; exact Nat.succ_le_succ (min z (ba hz))
  obtain ⟨cost,eq,_,_,_,budget⟩ := block_account_with_subsets G B W dis mind
  rw [uni,sz] at eq
  refine ⟨deg x,W,cost,B,ws,by omega,?_,eq,?_,ba,sz,?_⟩
  · obtain ⟨I,hi,ind,ei⟩ := exists_max_indep G W
    have xi : x∉I := fun hy => (mem_sdiff.mp (hi hy)).2 (mem_insert_self ..)
    have ind' := independent_insert_of_nonadjacent G ind x (by
      intro z hz e
      exact (mem_sdiff.mp (hi hz)).2 (mem_insert_of_mem (mem_filter.mpr ⟨ws.le (hi hz),e⟩)))
    have bound := card_le_rankOn G (insert_subset hx (hi.trans ws.le)) ind'
    rwa [card_insert_of_notMem xi,ei] at bound
  · have tot := sum_le_sum min
    rw [←block_degree_sum]
    simpa [deg] using tot
  · intro L lim
    let w (a : V) := (W.filter (G.Adj a)).card
    have cover (a : V) (ha : a∈B) (b : V) (hb' : b∈B) (ab : a≠b) (non : ¬G.Adj a b) : L ≤ w a+w b := by
      let N := W.filter (G.Adj a) ∪ W.filter (G.Adj b)
      let D := W \ N
      have inside : N⊆W := union_subset (filter_subset ..) (filter_subset ..)
      have count := card_sdiff_add_card_eq_card inside
      change D.card+N.card=W.card at count
      obtain ⟨I,hi,ind,eq⟩ := exists_max_indep G D
      have iw : I⊆W := hi.trans sdiff_subset
      have na : a∉W := Finset.disjoint_left.mp dis ha
      have nb : b∉W := Finset.disjoint_left.mp dis hb'
      have ia := independent_insert_of_nonadjacent G ind a (by
        intro z hz e; exact (mem_sdiff.mp (hi hz)).2 (mem_union_left _ (mem_filter.mpr ⟨iw hz,e⟩)))
      have ib := independent_insert_of_nonadjacent G ia b (by
        intro z hz e
        rcases mem_insert.mp hz with rfl|hz
        · exact non e.symm
        · exact (mem_sdiff.mp (hi hz)).2 (mem_union_right _ (mem_filter.mpr ⟨iw hz,e⟩)))
      have bni : b∉insert a I := by simp [Ne.symm ab,show b∉I from fun h => nb (iw h)]
      have rk := card_le_rankOn G (insert_subset (ba hb') (insert_subset (ba ha) (iw.trans ws.le))) ib
      rw [card_insert_of_notMem bni,card_insert_of_notMem (fun h => na (iw h)),eq] at rk
      have bound := lim D sdiff_subset rk
      have count' : N.card ≤ w a+w b := card_union_le ..
      omega
    exact ⟨w,cover,budget⟩

/-- Minimum-degree elimination with an edge lower bound coming from the
maximum order of a common nonneighborhood of an independent pair. -/
theorem MinimalObstruction.rank_shell (h : MinimalObstruction c k t S)
    (hb : Balanced c) (hr : 10 ≤ r) (ht : t<r) {A : Finset V} (sub : A⊆S) (pos : A.Nonempty) :
    let G := colorGraph c k
    ∃ d W cost, W⊂A ∧ W.card+d+1=A.card ∧ rankOn G W+1 ≤ rankOn G A ∧
      blockEdges G A=(d+1).choose 2+cost+blockEdges G W ∧ A.card*d ≤ 2*blockEdges G A ∧
      (∀ L, (∀ D⊆W, rankOn G D+2 ≤ rankOn G A → D.card+L ≤ W.card) →
        (d+1=r → L ≤ cost+1) ∧ (d=r → 2*L ≤ cost+6) ∧ (d=r+1 → 3*L ≤ cost+15)) := by
  intro G
  obtain ⟨d,W,cost,B,ws,card,rank,eq,avg,ba,sz,data⟩ := rank_shell_account G A pos
  refine ⟨d,W,cost,ws,card,rank,eq,avg,?_⟩
  intro L lim
  obtain ⟨w,cover,budget⟩ := data L lim
  obtain ⟨one,two,three⟩ := missing_edge_endpoint_cost hr hb
    (fun T hT => h.no_clique hb ht T (hT.trans (ba.trans sub))) w cover budget
  exact ⟨fun eq => one (by omega),fun eq => two (by omega),fun eq => three (by omega)⟩

end Erdos617

-- ===== Erdos617.RankFiveRange.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {r : ℕ} {c : Sym2 V → Fin r} {k : Fin r} {S : Finset V}



omit [DecidableEq V] in
private theorem order_cap (h : MinimalObstruction c k 5 S) (hr : 0<r) {A : Finset V}
    (sub : A⊂S) {q : ℕ} (rk : rankOn (colorGraph c k) A ≤ q) : A.card ≤ q*r := by
  obtain ⟨I,hi,ind,small⟩ := h.proper_subset hr A sub
  exact small.trans (Nat.mul_le_mul_right _ ((card_le_rankOn _ hi ind).trans rk))

private theorem short_density (h : MinimalObstruction c k 5 S) (hr : 10 ≤ r) (hb : Balanced c)
    {A : Finset V} (sub : A⊂S) {q : ℕ} (qlo : 2 ≤ q) (qhi : q ≤ 3)
    (sz : A.card+1=q*r) (rk : rankOn (colorGraph c k) A ≤ q) :
    r*A.card ≤ blockEdges (colorGraph c k) A+(r.choose 2+1)*q+(r-1) := by
  have prod := Nat.mul_le_mul_right r qlo
  have ins : RankInseparable (colorGraph c k) A := by
    refine ⟨card_pos.mp (by omega),?_⟩
    intro X Y posX posY dis eq
    by_contra! sum
    have ax : X⊆A := eq ▸ subset_union_left
    have ay : Y⊆A := eq ▸ subset_union_right
    have lx := rankOn_pos (colorGraph c k) posX
    have ly := rankOn_pos (colorGraph c k) posY
    change rankOn (colorGraph c k) A ≤ q at rk
    have small (Z : Finset V) (incl : Z⊆A) (pos : Z.Nonempty) (cap : rankOn (colorGraph c k) Z ≤ 2) :
        Z.card<rankOn (colorGraph c k) Z*r := by
      have bound := order_cap h (by omega) (incl.trans_ssubset sub) (le_refl (rankOn (colorGraph c k) Z))
      refine lt_of_le_of_ne bound fun e => ?_
      have := h.three_le_tight_rank hb (by omega) (by omega) (incl.trans sub.le) pos e
      change 3 ≤ rankOn (colorGraph c k) Z at this
      omega
    have u := small X ax posX (by omega)
    have v := small Y ay posY (by omega)
    have both := Nat.mul_le_mul_right r (sum.trans rk)
    rw [Nat.add_mul] at both
    have sizes := congrArg card eq
    rw [card_union_of_disjoint dis] at sizes
    omega
  have bound := rank_density (colorGraph c k) A ins r
  exact bound.trans (by gcongr)

/-- A lower edge bound at exact rank-three order, inside a rank-five obstruction. -/
theorem MinimalObstruction.rank_three_at_three_rows (h : MinimalObstruction c k 5 S) (hr : 10 ≤ r) (hb : Balanced c)
    {A : Finset V} (sub : A⊂S) (sz : A.card=3*r) (rk : rankOn (colorGraph c k) A ≤ 3) :
    3*r*(r+1) ≤ 2*blockEdges (colorGraph c k) A+14 := by
  obtain ⟨d,W,cost,ws,card,rank,eq,avg,prices⟩ := h.rank_shell hb hr (by omega) sub.le
    (card_pos.mp (by omega))
  change rankOn (colorGraph c k) W+1 ≤ rankOn (colorGraph c k) A at rank
  change rankOn (colorGraph c k) A ≤ 3 at rk
  have low := h.rank_two_card_lt hb (by omega) (by omega) (ws.le.trans sub.le) (by omega)
  rw [sz] at card avg
  by_cases high : r+1 ≤ d
  · exact (Nat.mul_le_mul_left (3*r) high).trans (avg.trans (Nat.le_add_right ..))
  have deq : d=r := by omega
  have nw : W.card+1=2*r := by omega
  have den := short_density h hr hb (ws.trans sub) (q:=2) (by decide) (by decide) nw (by omega)
  have mid := (prices r (by
    intro D ds rd
    have one : rankOn (colorGraph c k) D ≤ 1 := by omega
    have b := order_cap h (by omega) (ds.trans_ssubset (ws.trans sub)) one
    simp only [Nat.one_mul] at b
    have less : D.card<r := by
      refine lt_of_le_of_ne b fun e => ?_
      have pos : D.Nonempty := card_pos.mp (by omega)
      have q := rankOn_pos (colorGraph c k) pos
      have one' : rankOn (colorGraph c k) D=1 := by omega
      exact h.no_clique hb (by omega) D ((ds.trans ws.le).trans sub.le) ⟨rank_one_clique _ one',e⟩
    omega)).2.1 deq
  rw [deq,Nat.choose_succ_succ' r 1,Nat.choose_one_right] at eq
  have m := congrArg (r*·) nw
  have e := twice_choose_two r
  change r*W.card ≤ blockEdges (colorGraph c k) W+(r.choose 2+1)*2+(r-1) at den
  change blockEdges (colorGraph c k) A=r+r.choose 2+cost+blockEdges (colorGraph c k) W at eq
  change 3*r*(r+1) ≤ 2*blockEdges (colorGraph c k) A+14
  nlinarith only [den,m,e,mid,eq,Nat.sub_add_cancel (show 1 ≤ r by omega)]

/-- The corresponding floor at exact rank-four order. -/
theorem MinimalObstruction.rank_four_at_four_rows (h : MinimalObstruction c k 5 S) (hr : 10 ≤ r) (hb : Balanced c)
    {A : Finset V} (sub : A⊂S) (sz : A.card=4*r) (rk : rankOn (colorGraph c k) A ≤ 4) :
    2*r*(r+1) ≤ blockEdges (colorGraph c k) A+8 := by
  obtain ⟨d,W,cost,ws,card,rank,eq,avg,prices⟩ := h.rank_shell hb hr (by omega) sub.le (card_pos.mp (by omega))
  rw [sz] at card avg
  change rankOn (colorGraph c k) W+1 ≤ rankOn (colorGraph c k) A at rank
  change rankOn (colorGraph c k) A ≤ 4 at rk
  have low := order_cap h (by omega) (ws.trans sub) (q:=3) (by omega)
  change 2*r*(r+1) ≤ blockEdges (colorGraph c k) A+8
  by_cases high : r+1 ≤ d
  · have comp := Nat.mul_le_mul_left (4*r) high
    nlinarith only [avg,comp]
  rcases show d+1=r ∨ d=r by omega with deq | deq
  · have nw : W.card=3*r := by omega
    have den := h.rank_three_at_three_rows hr hb (ws.trans sub) nw (by omega)
    have mid := (prices (r+1) (by
      intro D ds rd
      have cap := h.rank_two_card_lt hb (by omega) (by omega) ((ds.trans ws.le).trans sub.le) (by omega)
      omega)).1 deq
    rw [deq] at eq
    have ch := twice_choose_two r
    change 3*r*(r+1) ≤ 2*blockEdges (colorGraph c k) W+14 at den
    nlinarith only [den,mid,eq,ch]
  · have nw : W.card+1=3*r := by omega
    have den := short_density h hr hb (ws.trans sub) (q:=3) (by decide) (by decide) nw (by omega)
    have mid := (prices r (by
      intro D ds rd
      have cap := h.rank_two_card_lt hb (by omega) (by omega) ((ds.trans ws.le).trans sub.le) (by omega)
      omega)).2.1 deq
    rw [deq,Nat.choose_succ_succ' r 1,Nat.choose_one_right] at eq
    have m := congrArg (r*·) nw
    have ch := twice_choose_two r
    change r*W.card ≤ blockEdges (colorGraph c k) W+(r.choose 2+1)*3+(r-1) at den
    nlinarith only [den,m,ch,mid,eq,Nat.sub_add_cancel (show 1 ≤ r by omega)]

/-- Four rows less one vertex still require at least 2r²−6 edges. -/
theorem MinimalObstruction.rank_four_one_short (h : MinimalObstruction c k 5 S) (hr : 10 ≤ r) (hb : Balanced c)
    {A : Finset V} (sub : A⊂S) (sz : A.card+1=4*r) (rk : rankOn (colorGraph c k) A ≤ 4) :
    2*r*r ≤ blockEdges (colorGraph c k) A+6 := by
  classical
  have pos : A.Nonempty := card_pos.mp (by omega)
  by_cases ins : RankInseparable (colorGraph c k) A
  · have den := (rank_density (colorGraph c k) A ins r).trans (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left (r.choose 2+1) rk) (blockEdges (colorGraph c k) A)) (r-1))
    have mult := congrArg (r*·) sz
    nlinarith only [den,mult,twice_choose_two r,Nat.sub_add_cancel (show 1 ≤ r by omega)]
  obtain ⟨X,Y,posX,posY,dis,union,sum⟩ : ∃ X Y : Finset V, X.Nonempty ∧ Y.Nonempty ∧
      Disjoint X Y ∧ X∪Y=A ∧ rankOn (colorGraph c k) X+rankOn (colorGraph c k) Y ≤ rankOn (colorGraph c k) A := by
    by_contra! every
    exact ins ⟨pos,fun {X Y} hx hy hd he => every X Y hx hy hd he⟩
  have split {X Y : Finset V} (dis : Disjoint X Y) (union : X∪Y=A)
      (one : rankOn (colorGraph c k) X=1) (three : rankOn (colorGraph c k) Y=3) : 2*r*r ≤ blockEdges (colorGraph c k) A+6 := by
    have subX : X⊆A := union ▸ subset_union_left
    have subY : Y⊆A := union ▸ subset_union_right
    have nx := order_cap h (by omega) (subX.trans_ssubset sub) one.le
    simp only [Nat.one_mul] at nx
    have ny := order_cap h (by omega) (subY.trans_ssubset sub) three.le
    have hx : X.card<r := lt_of_le_of_ne nx (fun eq => h.no_clique hb (by omega) X
      (subX.trans sub.le) ⟨rank_one_clique (colorGraph c k) one,eq⟩)
    have sizes := congrArg card union
    rw [card_union_of_disjoint dis] at sizes
    have den := h.rank_three_at_three_rows hr hb (subY.trans_ssubset sub) (by omega) three.le
    have hedge : 2*blockEdges (colorGraph c k) X+X.card=X.card*X.card := by
      rw [←block_degree_sum]
      have loc (v : V) (hv : v∈X) : X.filter ((colorGraph c k).Adj v)=X.erase v := by
        ext u
        constructor
        · intro hu
          exact mem_erase.mpr ⟨(mem_filter.mp hu).2.ne.symm,(mem_filter.mp hu).1⟩
        · intro hu
          obtain ⟨ne,hu⟩ := mem_erase.mp hu
          exact mem_filter.mpr ⟨hu,rank_one_clique (colorGraph c k) one hv hu ne.symm⟩
      have div (v : V) (hv : v∈X) : (X.filter ((colorGraph c k).Adj v)).card=X.card-1 := by rw [loc v hv,card_erase_of_mem hv]
      rw [sum_congr rfl div,sum_const,nsmul_eq_mul]
      have nx' : 1 ≤ X.card := by omega
      have step := congrArg (X.card*·) (Nat.sub_add_cancel nx')
      simpa [Nat.mul_add] using step
    have total := blockEdges_union (colorGraph c k) dis
    rw [union] at total
    have xr : X.card+1=r := by omega
    have sq := congrArg (fun a : ℕ => a*a) xr
    nlinarith only [den,total,hedge,sq,xr,Nat.zero_le (∑ x∈X,(Y.filter ((colorGraph c k).Adj x)).card)]
  have Xle : X⊆A := union ▸ subset_union_left
  have Yle : Y⊆A := union ▸ subset_union_right
  have rx := rankOn_pos (colorGraph c k) posX
  have ry := rankOn_pos (colorGraph c k) posY
  by_cases highX : 3 ≤ rankOn (colorGraph c k) X
  · exact split dis.symm ((union_comm Y X).trans union) (by omega) (by omega)
  by_cases highY : 3 ≤ rankOn (colorGraph c k) Y
  · exact split dis union (by omega) (by omega)
  have small {D : Finset V} (inc : D⊆A) (pos : D.Nonempty) (s : rankOn (colorGraph c k) D<3) : D.card<rankOn (colorGraph c k) D*r := by
    exact lt_of_le_of_ne (order_cap h (by omega) (inc.trans_ssubset sub) le_rfl)
      (fun eq => (Nat.not_le_of_gt s) (h.three_le_tight_rank hb (by omega) (by omega) (inc.trans sub.le) pos eq))
  have bX := small Xle posX (by omega)
  have bY := small Yle posY (by omega)
  have sizes := congrArg card union
  rw [card_union_of_disjoint dis] at sizes
  have prod := Nat.mul_le_mul_right r (sum.trans rk)
  rw [Nat.add_mul] at prod
  omega

/-- A rank-five minimal obstruction costs more edges than the palette allows
when the number of colors is at least 33. -/
theorem MinimalObstruction.rank_five_lt_thirty_three (h : MinimalObstruction c k 5 S)
    (hb : Balanced c) : r<33 := by
  classical
  by_contra! hr
  have ht : 5<r := by omega
  have sz := h.card_eq
  have rk := h.rank_eq (by omega)
  have total := sum_color_edges (fun e : Sym2 S => c (Sym2.map Subtype.val e))
  rw [←sum_erase_add _ _ (mem_univ k),Fintype.card_coe,sz] at total
  have foreign := h.foreign_edge_sum hb (by omega)
  rw [←color_blockEdges_eq] at total
  norm_num [Nat.choose] at foreign
  have nedge := twice_choose_two (5*r+1)
  have top : 2*blockEdges (colorGraph c k) S  ≤  5*r*r+7*r+18 := by
    have multi := congrArg (·*(10*r+9)) (Nat.sub_add_cancel (show 1 ≤ r by omega))
    nlinarith only [total,foreign,nedge,multi,Nat.sub_add_cancel (show 1 ≤ r by omega)]
  obtain ⟨d,W,cost,ws,card,rank,eq,avg,prices⟩ := h.rank_shell hb (by omega) ht Subset.rfl (card_pos.mp (by omega))
  have base := order_cap h (by omega) ws (q:=4) (by omega)
  rw [sz] at card avg
  have dhigh : d ≤ r+1 := by
    by_contra! hlarge
    have mul := Nat.mul_le_mul_left (5*r+1) (Nat.succ_le_of_lt hlarge)
    nlinarith only [mul,avg,top,hr]
  rcases show d=r ∨ d=r+1 by omega with deq | deq
  · have nw : W.card=4*r := by omega
    have den := h.rank_four_at_four_rows (by omega) hb ws nw (by omega)
    have price := (prices r (by
      intro D ds rd
      have bound := order_cap h (by omega) (ds.trans_ssubset ws) (q:=3) (by omega)
      omega)).2.1 deq
    rw [deq,Nat.choose_succ_succ' r 1,Nat.choose_one_right] at eq
    nlinarith only [den,price,eq,top,twice_choose_two r,hr]
  · have nw : W.card+1=4*r := by omega
    have den := h.rank_four_one_short (by omega) hb ws nw (by omega)
    have price := (prices (r-1) (by
      intro D ds rd
      have bound := order_cap h (by omega) (ds.trans_ssubset ws) (q:=3) (by omega)
      omega)).2.2 deq
    rw [deq,Nat.choose_succ_succ' (r+1) 1,Nat.choose_succ_succ' r 1,
      Nat.choose_one_right,Nat.choose_one_right] at eq
    nlinarith only [den,price,eq,top,twice_choose_two r,hr,Nat.sub_add_cancel (show 1 ≤ r by omega)]

/-- Every first obstruction on at least 33 colors has independence rank at least six. -/
theorem MinimalObstruction.six_le_of_thirty_three_le {t : ℕ} (h : MinimalObstruction c k t S)
    (hr : 33 ≤ r) (hb : Balanced c) (ht : t<r) : 6 ≤ t := by
  have lower := h.five_le_of_nine_le hb (by omega) ht
  by_contra! small
  obtain rfl : t=5 := by omega
  exact (h.rank_five_lt_thirty_three hb).not_ge hr

/-- In a balanced coloring on at least 33 colors, every set of 5r+1 vertices
contains an independent six-set in every prescribed color. -/
theorem independent_six_in_subset_of_thirty_three_le (hr : 33 ≤ r) (hb : Balanced c)
    (sz : S.card=5*r+1) (k : Fin r) : ∃ I⊆S, (colorGraph c k).IsNIndepSet 6 I := by
  by_contra! failure
  obtain ⟨t,W,small,_,h⟩ := minimalObstruction_of_failure sz failure
  have := h.six_le_of_thirty_three_le hr hb (by omega)
  omega

end Erdos617

-- ===== Erdos617.TenCore.lean =====


section

namespace Erdos617

open Finset SimpleGraph

/-- On 51 vertices, a rank-five minimal obstruction in ten colors costs
at least 281 edges of its distinguished color. -/
theorem MinimalObstruction.ten_five_edges {V : Type*} [DecidableEq V]
    {c : Sym2 V → Fin 10} {k : Fin 10} {S : Finset V}
    (h : MinimalObstruction c k 5 S) (hb : Balanced c) :
    281 ≤ blockEdges (colorGraph c k) S := by
  classical
  let G := colorGraph c k
  have size : S.card=51 := h.card_eq
  have rk : rankOn G S=5 := h.rank_eq (by decide)
  obtain ⟨d,W,cost,ws,sz,rkW,eq,avg,charges⟩ := h.rank_shell hb (by decide) (by decide)
    (Subset.rfl : S⊆S) (card_pos.mp (by omega))
  change rankOn G W+1 ≤ rankOn G S at rkW
  have lim {D : Finset V} (sub : D⊂S) (j : ℕ) (cap : rankOn G D ≤ j) : D.card ≤ j*10 := by
    obtain ⟨I,hi,ind,bound⟩ := h.proper_subset (by decide) D sub
    exact bound.trans (Nat.mul_le_mul_right 10 ((card_le_rankOn G hi ind).trans cap))
  have wc := lim ws 4 (by omega)
  change S.card*d ≤ 2*blockEdges G S at avg
  change 281 ≤ blockEdges G S
  by_contra! small
  rw [size] at avg sz
  have deq : d=10 := by omega
  have wn : W.card=40 := by omega
  have density := h.rank_four_at_four_rows (by decide) hb ws wn (by change rankOn G W ≤ 4; omega)
  change 2*10*(10+1) ≤ blockEdges G W+8 at density
  have pairs := (charges 10 (by
    intro D sub cD
    change rankOn G D+2 ≤ rankOn G S at cD
    have upper := lim (sub.trans_ssubset ws) 3 (by omega)
    omega)).2.1 deq
  change blockEdges G S=(d+1).choose 2+cost+blockEdges G W at eq
  rw [deq] at eq
  norm_num [Nat.choose] at eq
  omega

end Erdos617

-- ===== Erdos617.EvenEndpoint.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {r s : ℕ} {c : Sym2 V → Fin r} {k : Fin r}

/-- Above the rank-s threshold, removing extra vertices reduces the number
of edges by at least r per vertex, down to a first obstruction of order sr+1. -/
theorem extract_minimal_with_edge_slope (hs : 0<s)
    (none : ∀ a<s, ∀ T : Finset V, ¬MinimalObstruction c k a T)
    (A : Finset V) (rk : rankOn (colorGraph c k) A ≤ s) (large : s*r+1 ≤ A.card) :
    ∃ W⊆A, MinimalObstruction c k s W ∧
      blockEdges (colorGraph c k) W+r*A.card ≤ blockEdges (colorGraph c k) A+r*W.card := by
  classical
  let G := colorGraph c k
  have small (D : Finset V) (cap : rankOn G D<s) : D.card ≤ (s-1)*r :=
    (local_rank_cap (s:=s-1) (fun u hu => none u (by omega)) D (by change rankOn G D ≤ s-1; omega)).trans
      (Nat.mul_le_mul_right r (by change rankOn G D ≤ s-1; omega))
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases eq : A.card=s*r+1
    · refine ⟨A,Subset.rfl,⟨eq,?_,?_⟩,le_rfl⟩
      · intro I sub ind
        have cap := (card_le_rankOn _ sub ind.isIndepSet).trans rk
        rw [ind.card_eq] at cap
        omega
      · intro a ha D _ sz
        by_contra! no
        obtain ⟨b,T,le,_,h⟩ := minimalObstruction_of_failure sz no
        exact none b (by omega) T h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card by omega)
    have sub := erase_ssubset hx
    obtain ⟨W,iw,h,bound⟩ := ih _ sub ((rankOn_mono G sub.le).trans rk) (by rw [card_erase_of_mem hx]; omega)
    let D := (A.erase x).filter fun y => ¬G.Adj x y
    have cap : rankOn G D<s := by
      obtain ⟨I,hI,ind,ord⟩ := exists_max_indep G D
      have inside : D⊆A.erase x := filter_subset ..
      have xx : x∉I := fun mem => notMem_erase x A (inside (hI mem))
      have plus := independent_insert_of_nonadjacent G ind x (fun _ hi => (mem_filter.mp (hI hi)).2)
      have lim := (card_le_rankOn G (insert_subset hx ((hI.trans inside).trans sub.le)) plus).trans rk
      rwa [card_insert_of_notMem xx,ord] at lim
    have dBound := small D cap
    have count := card_filter_add_card_filter_not (s:=A.erase x) (G.Adj x)
    change ((A.erase x).filter (G.Adj x)).card+D.card=(A.erase x).card at count
    have d := card_le_card (filter_subset_filter (G.Adj x) sub.le)
    have calcRank : (s-1)*r+r=s*r := by rw [←Nat.succ_mul]; congr 1; omega
    have ed := blockEdges_erase_add G A x hx
    have count' := card_erase_add_one hx
    have total := congrArg (r*·) count'
    rw [Nat.mul_add,Nat.mul_one] at total
    refine ⟨W,iw.trans sub.le,h,?_⟩
    change blockEdges G W+r*(A.erase x).card ≤ blockEdges G (A.erase x)+r*W.card at bound
    change blockEdges G W+r*A.card ≤ blockEdges G A+r*W.card
    omega

/-- At the even half-range endpoint each average-sparse color has a rank-s
minimal obstruction whose edge slack is at most r−1. -/
theorem even_endpoint_sparse_core [Fintype V] (hs : 2 ≤ s) (ev : 2*s=r)
    (hn : Fintype.card V=r^2+1) (c : Sym2 V → Fin r) (hb : Balanced c) (k : Fin r)
    (sparse : 2*(colorGraph c k).edgeFinset.card ≤ r*(r^2+1))
    (none : ∀ a<s, ∀ T : Finset V, ¬MinimalObstruction c k a T) :
    ∃ W : Finset V, MinimalObstruction c k s W ∧
      blockEdges (colorGraph c k) W+(r.choose 2+1)*s ≤ r*W.card := by
  classical
  let G := colorGraph c k
  let H := r.choose 2+1
  have α : rankOn G univ ≤ r := by
    obtain ⟨I,_,ind,eq⟩ := exists_max_indep G univ
    by_contra! high
    obtain ⟨J,sub,sz⟩ := exists_subset_card_eq (s:=I) (show r+1 ≤ I.card by omega)
    obtain ⟨a,ha,b,hb',ne,col⟩ := hb J sz k
    exact ind (sub ha) (sub hb') ne ⟨ne,col⟩
  obtain ⟨P,hu,hd,hi,ss⟩ := exists_rank_partition G univ
  have nParts := card_biUnion hd
  simp only [id_eq,hu,card_univ,hn] at nParts
  have dens := rank_partition_density G P hd hi r
  rw [hu,card_univ,hn,blockEdges_univ,ss] at dens
  have mulRank := Nat.mul_le_mul_left H α
  have minParts := rank_parts_of_edge_budget (by omega) sparse (show
    r*(r^2+1) ≤ G.edgeFinset.card+H*r+(r-1)*P.card by change _ ≤ G.edgeFinset.card+H*rankOn G univ+_ at dens; omega)
  obtain ⟨A,ha,large⟩ : ∃ A∈P, rankOn G A*r<A.card := by
    by_contra! small
    have le := sum_le_sum small
    rw [←nParts,←sum_mul,ss,pow_two] at le
    have := Nat.mul_le_mul_right r α
    omega
  have lower : s ≤ rankOn G A := by
    by_contra! less
    have cap := local_rank_cap (s:=s-1) (fun a ha => none a (by omega)) A
      (show rankOn G A ≤ s-1 by omega)
    exact large.not_ge cap
  have ranks := sum_erase_add P (rankOn G) ha
  rw [ss] at ranks
  have cnt := card_erase_of_mem ha
  have otherRank := sum_le_sum (s:=P.erase A) (f:=fun _ => 1) fun B hB => (hi B (mem_of_mem_erase hB)).rank_pos
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one] at otherRank
  have rhi : rankOn G A<r := by omega
  have npos := card_pos.mpr (show P.Nonempty from ⟨A,ha⟩)
  have sizes := sum_erase_add P card ha
  rw [←nParts] at sizes
  have edges := sum_erase_add P (blockEdges G) ha
  have border := boundary_edge_count G univ P hu.le hd
  rw [blockEdges_univ] at border
  have all := sum_le_sum (s:=P.erase A) fun B hB => rank_density G B (hi B (mem_of_mem_erase hB)) r
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at all
  have total := matching_budget (by omega) sparse ev
  change G.edgeFinset.card+H*r+(r-1)*s  ≤  r*(r^2+1) at total
  change r*(∑ B∈P.erase A,B.card)  ≤  (∑ B∈P.erase A,blockEdges G B)+H*(∑ B∈P.erase A,rankOn G B)+
    (P.erase A).card*(r-1) at all
  have sizesR := congrArg (r*·) sizes
  have rankR := congrArg (H*·) ranks
  rw [Nat.mul_add] at sizesR rankR
  by_cases eq : rankOn G A=s
  · obtain ⟨W,_,h,sub⟩ := extract_minimal_with_edge_slope (by omega) none A eq.le (by simpa [eq] using large)
    have part := Nat.mul_le_mul_right (r-1) (show (P.erase A).card ≤ s by omega)
    rw [Nat.mul_comm s (r-1)] at part
    rw [eq] at rankR
    refine ⟨W,h,?_⟩
    change blockEdges G W+r*A.card ≤ blockEdges G A+r*W.card at sub
    change blockEdges G W+H*s ≤ r*W.card
    omega
  · have strict : r*A.card<blockEdges G A+H*rankOn G A+(r-1) := by
      refine lt_of_le_of_ne (rank_density G A (hi A ha) r) (fun tight => ?_)
      have endpt := rank_density_order_cap G A (hi A ha) (by omega : 1 ≤ r) tight
      rw [Nat.mul_comm (rankOn G A) r] at large
      obtain ⟨C,hC,cl⟩ := exists_clique_of_rank_density_eq G A (hi A ha) r (by omega) (by omega) tight
      exact (hi A ha).no_full_clique hb (by change 1<rankOn G A; omega) rhi hC cl
    have part := Nat.mul_le_mul_right (r-1) (show (P.erase A).card+1 ≤ s by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm s (r-1)] at part
    omega

end Erdos617

-- ===== Erdos617.TenColors.lean =====


section

namespace Erdos617

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {c : Sym2 V → Fin 10} {k : Fin 10}

private theorem ten_no_smaller_rank (hb : Balanced c) (q : ℕ) (hq : q<5) (W : Finset V)
    (h : MinimalObstruction c k q W) : False := by
  have := h.five_le_of_nine_le hb (by decide) (by omega)
  omega

/-- The 281-edge bound extends to every set of rank five on at least 51 vertices.
Deleting a vertex above this order removes at least ten edges. -/
theorem ten_rank_five_support (hb : Balanced c) (A : Finset V) (rk : rankOn (colorGraph c k) A=5)
    (sz : 51 ≤ A.card) : 10*A.card  ≤  blockEdges (colorGraph c k) A+229 := by
  obtain ⟨W,_,h,shrink⟩ := extract_minimal_with_edge_slope (by decide : 0<5)
    (ten_no_smaller_rank hb) A rk.le sz
  have n : W.card=51 := h.card_eq
  have floor := h.ten_five_edges hb
  omega

/-- Ten colors in the original missing-color interface. -/
theorem ten_colors [Fintype V] (hn : Fintype.card V=10^2+1) (c : Sym2 V → Fin 10) :
    ∃ (S : Finset V) (k : Fin 10), S.card=10+1 ∧
      ∀ u∈S, ∀ v∈S, u≠v → c s(u,v)≠k := by
  by_contra no
  have hb := balanced_of_no_witness c no
  obtain ⟨k,sparse⟩ := exists_color_edge_budget (by decide) hn c
  obtain ⟨S,h,upper⟩ := even_endpoint_sparse_core (by decide : 2 ≤ 5) (by decide) hn c hb k sparse
    (ten_no_smaller_rank hb)
  have floor := h.ten_five_edges hb
  rw [h.card_eq] at upper
  norm_num [Nat.choose] at upper
  omega

end Erdos617

-- ===== Erdos617.VerifiedRange.lean =====


section

namespace Erdos617

/-- Every coloring in the exact conjecture range through ten colors has
a set of r+1 vertices missing a color. -/
theorem missing_of_at_most_ten_colors {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr : 3 ≤ r) (upper : r ≤ 10) (hn : Fintype.card V=r^2+1) (c : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card=r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u≠v → c s(u,v)≠k := by
  rcases show r ≤ 6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 by omega with small|rfl|rfl|rfl|rfl
  · exact missing_of_at_most_six_colors hr small hn c
  · exact seven_colors hn c
  · exact eight_colors hn c
  · exact nine_colors hn c
  · exact ten_colors hn c

/-- Rank at most four can never be the first obstruction for any palette
of at least seven colors, independently of the ambient number of vertices. -/
theorem MinimalObstruction.five_le_of_seven_le {V : Type*} [DecidableEq V] {r t : ℕ}
    {c : Sym2 V → Fin r} {k : Fin r} {S : Finset V} (h : MinimalObstruction c k t S)
    (hr : 7 ≤ r) (hb : Balanced c) (ht : t<r) : 5 ≤ t := by
  rcases show r=7 ∨ r=8 ∨ 9 ≤ r by omega with rfl|rfl|large
  · obtain ⟨_,_,_,_,_,_,half,_,two,_⟩ := h.exists_nested_product_obstruction (by decide) hb ht
    by_contra! low
    obtain rfl : t=4 := by omega
    exact h.not_seven_four hb
  · obtain ⟨_,_,_,_,_,_,half,_,two,_⟩ := h.exists_nested_product_obstruction (by decide) hb ht
    by_contra! low
    obtain rfl : t=4 := by omega
    exact h.not_eight_four hb
  · exact h.five_le_of_nine_le hb large ht

/-- In every balanced coloring on any vertex type, each set of 4r+1
vertices contains five vertices avoiding any prescribed color, for r≥7. -/
theorem independent_five_in_subset_of_seven_le {V : Type*} [DecidableEq V] {r : ℕ}
    (hr : 7 ≤ r) (c : Sym2 V → Fin r) (hb : Balanced c) (k : Fin r) (S : Finset V)
    (size : S.card=4*r+1) : ∃ I⊆S, (colorGraph c k).IsNIndepSet 5 I := by
  classical
  by_contra! no
  obtain ⟨t,W,ht,_,h⟩ := minimalObstruction_of_failure size no
  have := h.five_le_of_seven_le hr hb (by omega)
  omega

end Erdos617

theorem OMA.solution : OMA.R_Erdos617_erdos_617_R1_H3_R1_H2_R1.H1 := by
  intro r hr7 hr10 coloring hc
  exact Erdos617.missing_of_at_most_ten_colors (by omega) hr10 (by simp) coloring

