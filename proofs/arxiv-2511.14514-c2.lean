import OMAStatements.S_arxiv_2511_14514_c2

/- 反例构造取自 https://mathdb.com/pdf/2611.00030v1 第 2 节。
   每块包含一个菱形和一条到公共顶点的三边路径。只需证明删边数的下界。 -/

open OMA.S_arxiv_2511_14514_c2
open SimpleGraph

namespace DiamondFan

inductive Vertex (n : ℕ) where
  | hub
  | a (i : Fin n)
  | b (i : Fin n)
  | c (i : Fin n)
  | d (i : Fin n)
  | x (i : Fin n)
  | y (i : Fin n)
  deriving DecidableEq, Fintype

open Vertex

variable {n : ℕ}

def block (i : Fin n) : Finset (Sym2 (Vertex n)) :=
  {s(a i, b i), s(a i, c i), s(a i, d i), s(b i, c i),
   s(b i, d i), s(c i, x i), s(x i, y i), s(y i, hub)}

def graph (n : ℕ) : SimpleGraph (Vertex n) :=
  fromEdgeSet (↑(Finset.univ.biUnion (@block n)))

lemma separate (n : ℕ) :
    (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint block := by
  intro i _ j _ hij
  change Disjoint (block i) (block j)
  simp [block, hij.symm]

lemma edge_bound (n : ℕ) : (graph n).edgeSet.ncard ≤ 8 * n := by
  have size (i : Fin n) : (block i).card = 8 := by
    simp [block, Finset.card_insert_of_notMem]
  unfold graph
  rw [edgeSet_fromEdgeSet]
  apply le_trans (Set.ncard_le_ncard Set.sdiff_subset)
  rw [Set.ncard_coe_finset, Finset.card_biUnion (separate n)]
  simp [size, Nat.mul_comm]

lemma connected (n : ℕ) : (graph n).Connected := by
  have hy (i : Fin n) : (graph n).Reachable hub (y i) := by
    apply Adj.reachable
    simp [graph, block]
  have hx (i : Fin n) : (graph n).Reachable hub (x i) := by
    refine (hy i).trans (Adj.reachable ?_)
    simp [graph, block]
  have hc (i : Fin n) : (graph n).Reachable hub (c i) := by
    refine (hx i).trans (Adj.reachable ?_)
    simp [graph, block]
  have ha (i : Fin n) : (graph n).Reachable hub (a i) := by
    refine (hc i).trans (Adj.reachable ?_)
    simp [graph, block]
  rw [connected_iff_exists_forall_reachable]
  refine ⟨hub, ?_⟩
  rintro (_ | i | i | i | i | i | i)
  · exact Reachable.refl _
  · exact ha i
  · refine (hc i).trans (Adj.reachable ?_)
    simp [graph, block]
  · exact hc i
  · refine (ha i).trans (Adj.reachable ?_)
    simp [graph, block]
  · exact hx i
  · exact hy i

open scoped Classical in
noncomputable def removed (S : Set (Sym2 (Vertex n))) (e : Sym2 (Vertex n)) : ℕ :=
  if e ∈ S then 1 else 0

lemma deg_count (S : Set (Sym2 (Vertex n))) (u : Vertex n) (N : Finset (Vertex n))
    (hN : (graph n).neighborSet u = ↑N) :
    (((graph n).deleteEdges S).neighborSet u).ncard +
      (∑ v ∈ N, removed S s(u, v)) = N.card := by
  classical
  have h : ((graph n).deleteEdges S).neighborSet u =
      ↑(N.filter fun v => s(u, v) ∉ S) := by
    ext v
    rw [mem_neighborSet, deleteEdges_adj, ← mem_neighborSet, hN]
    simp
  rw [h, Set.ncard_coe_finset, add_comm]
  have hc := Finset.card_filter_add_card_filter_not (s := N) (fun v => s(u, v) ∈ S)
  rw [Finset.card_filter] at hc
  exact hc

-- 菱形的五条边至少删两条。cx 是菱形唯一的外接边。
lemma diamond {ab ac ad bc bd cx da db dc dd : ℕ}
    (ha : da + (ab + (ac + ad)) = 3)
    (hb : db + (ab + (bc + bd)) = 3)
    (hc : dc + (ac + (bc + cx)) = 3)
    (hd : dd + (ad + bd) = 2)
    (hcx : cx ≤ 1)
    (hab : ab = 0 → da ≠ db) (hac : ac = 0 → da ≠ dc)
    (had : ad = 0 → da ≠ dd) (hbc : bc = 0 → db ≠ dc)
    (hbd : bd = 0 → db ≠ dd) :
    2 ≤ ab + (ac + (ad + (bc + bd))) := by
  omega

-- 三边路径若全保留，中间两个顶点的度都是 2。
lemma path {cx xy yh dx dy : ℕ}
    (hx : dx + (cx + xy) = 2) (hy : dy + (xy + yh) = 2)
    (hxy : xy = 0 → dx ≠ dy) : 1 ≤ cx + (xy + yh) := by
  omega

set_option maxHeartbeats 900000 in
lemma block_bound (S : Set (Sym2 (Vertex n)))
    (hS : LocallyIrregular ((graph n).deleteEdges S)) (i : Fin n) :
    3 ≤ ∑ e ∈ block i, removed S e := by
  have ha := deg_count S (a i) {b i, c i, d i} (by
    ext v
    simp [graph, block, exists_or]
    grind)
  have hb := deg_count S (b i) {a i, c i, d i} (by
    ext v
    simp [graph, block, exists_or]
    grind)
  have hc := deg_count S (c i) {a i, b i, x i} (by
    ext v
    simp [graph, block, exists_or]
    grind)
  have hd := deg_count S (d i) {a i, b i} (by
    ext v
    simp [graph, block, exists_or]
    grind)
  have hx := deg_count S (x i) {c i, y i} (by
    ext v
    simp [graph, block, exists_or]
    grind)
  have hy := deg_count S (y i) {x i, hub} (by
    ext v
    simp [graph, block, exists_or]
    grind)
  simp [Finset.sum_insert, Finset.card_insert_of_notMem] at ha hb hc hd hx hy
  rw [Sym2.eq_swap (a := b i) (b := a i)] at hb
  rw [Sym2.eq_swap (a := c i) (b := a i)] at hc
  rw [Sym2.eq_swap (a := c i) (b := b i)] at hc
  rw [Sym2.eq_swap (a := d i) (b := a i)] at hd
  rw [Sym2.eq_swap (a := d i) (b := b i)] at hd
  rw [Sym2.eq_swap (a := x i) (b := c i)] at hx
  rw [Sym2.eq_swap (a := y i) (b := x i)] at hy
  have force (u v : Vertex n) (h : (graph n).Adj u v) (h0 : removed S s(u, v) = 0) :
      (((graph n).deleteEdges S).neighborSet u).ncard ≠
      (((graph n).deleteEdges S).neighborSet v).ncard := by
    apply hS u v
    exact deleteEdges_adj.mpr ⟨h, by simpa [removed] using h0⟩
  have hab := force (a i) (b i) (by simp [graph, block])
  have hac := force (a i) (c i) (by simp [graph, block])
  have had := force (a i) (d i) (by simp [graph, block])
  have hbc := force (b i) (c i) (by simp [graph, block])
  have hbd := force (b i) (d i) (by simp [graph, block])
  have hxy := force (x i) (y i) (by simp [graph, block])
  have hcx : removed S s(c i, x i) ≤ 1 := by
    unfold removed
    split <;> decide
  have h₁ := diamond ha hb hc hd hcx hab hac had hbc hbd
  have h₂ := path hx hy hxy
  simp [block, Finset.sum_insert]
  omega

lemma lower_bound (n : ℕ) : 3 * n ≤ edgeIrregulator (graph n) := by
  classical
  unfold edgeIrregulator
  apply le_csInf
  · refine ⟨(graph n).edgeSet.ncard, (graph n).edgeSet, Set.Subset.rfl, rfl, ?_⟩
    intro u v huv
    exact False.elim ((deleteEdges_adj.mp huv).2 (deleteEdges_adj.mp huv).1)
  · rintro k ⟨S, _, rfl, hS⟩
    calc
      3 * n = ∑ _i : Fin n, (3 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ i : Fin n, ∑ e ∈ block i, removed S e :=
        Finset.sum_le_sum (fun i _ => block_bound S hS i)
      _ = ∑ e ∈ Finset.univ.biUnion (@block n), removed S e :=
        (Finset.sum_biUnion (separate n)).symm
      _ = ((Finset.univ.biUnion (@block n)).filter (fun e => e ∈ S)).card := by
        rw [Finset.card_filter]
        rfl
      _ ≤ S.ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun e he => (Finset.mem_filter.mp he).2)

end DiamondFan

open DiamondFan

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2511_14514_c2.main) := by
  rintro ⟨c, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * c)
  have hu := h (Vertex n) (graph n) (connected n)
  have hl : 3 * (n : ℝ) ≤ edgeIrregulator (graph n) := by exact_mod_cast lower_bound n
  have hm : ((graph n).edgeSet.ncard : ℝ) ≤ 8 * (n : ℝ) := by exact_mod_cast edge_bound n
  linarith
