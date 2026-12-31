import OMAReductions.R_arxiv_2007_06066_R3_H2_R1

/-!
# Diamond-free quartic-contact reduction for linear arboricity

Reduces `OMA.R_arxiv_2007_06066_R3_H2_R1.H2` (minimal leafless diamond-free 2-degenerate
graph of maximum degree at most 4) to two strictly sharper diamond-free, locally sparse
(`∑ deg_s ≤ 4|s| - 8`) quartic-contact obstructions `H1` and `H2`:

- `H1`: same-polarity locked pair `(u, v)` in a diamond-free, locally sparse 2-degenerate
  graph with all contacts quartic, unsafe shortcut `u-v`, at most two other degree-2
  neighbors at every vertex, and no `(2, 4, 4)` triangle sharing a quartic vertex with
  another degree-2 vertex.
- `H2`: opposite-polarity locked pair `(u, v)` in a diamond-free, locally sparse
  2-degenerate graph with `¬ K.Adj u v` (obtained by ruling out a twin C4 with a common
  cubic neighbor) and all contacts quartic.

Credits and reused components:
- Diamond-contraction lifting (`DiamondLift.r3_h1`) reused from
  `proofs/arxiv-2007.06066.R3.H1.lean` by @ordinarybob (via LTS Wiki).
- Diamond-contraction descent schema adapted from
  `reductions/arxiv-2007.06066.R3.lean` by @PythonProgrammer77 (via LTS Wiki).
- Local edge calculus, `slide`, `join_arms`, `restore_twins`, `shortcut`, `lift_mark`,
  `propagate`, and `opposite_side` adapted from
  `reductions/arxiv-2007.06066.R1.H2.R3.lean` by @COBOL0825, @Qwert-ly, @7fff-zip,
  and @guozichaolh (via LTS Wiki).
- New proofs in this file: diamond-free induction bridge (`descend_lt`), pendant and C1
  elimination, path-fork leaf lemma (`not_reachable_two_leaves`), degree-2 neighborhood
  bound (`deg2_neighbors_le_two`), triangle-plus-degree-2 elimination (`no_tri_deg2_extra`),
  twin-C4-plus-common-cubic elimination (`no_twin_common_deg3`), and diamond-free/sparsity
  preservation into `H1` and `H2`.
-/

namespace OMA.R_arxiv_2007_06066_R3_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2007.06066.R3.H1.lean (via LTS Wiki)
namespace DiamondLift

open OMA.S_arxiv_2007_06066 OMA.R_arxiv_2007_06066_R3
open Finset SimpleGraph

variable {n : ℕ}

private noncomputable abbrev d (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (G.neighborSet v).ncard

private lemma paint_adj {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    {i : Fin 2} {u v : Fin n} :
    (colorClass G c i).Adj u v ↔ G.Adj u v ∧ c s(u, v) = i := by
  rw [colorClass, fromEdgeSet_adj]
  exact ⟨And.left, fun h => ⟨h, h.1.ne⟩⟩

private lemma colorClass_le (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin 2) (i : Fin 2) :
    colorClass G c i ≤ G := fun _ _ h => (paint_adj.mp h).1

private lemma d_mono {G H : SimpleGraph (Fin n)} (sub : G ≤ H) (v : Fin n) :
    d G v ≤ d H v :=
  Set.ncard_le_ncard (show G.neighborSet v ⊆ H.neighborSet v from fun _ h => sub h)

private lemma d_pos {G : SimpleGraph (Fin n)} {u v : Fin n}
    (ne : u ≠ v) (r : G.Reachable u v) : 0 < d G u :=
  (Set.ncard_pos (Set.toFinite _)).mpr (r.nonempty_neighborSet_left ne)

private lemma not_adj_of_d_zero {G : SimpleGraph (Fin n)} {u : Fin n}
    (h0 : d G u = 0) (v : Fin n) : ¬ G.Adj u v := fun huv =>
  (d_pos huv.ne huv.reachable).ne' h0

private lemma not_reachable_of_d_zero {G : SimpleGraph (Fin n)} {u v : Fin n}
    (ne : u ≠ v) (h0 : d G u = 0) : ¬ G.Reachable u v := fun r =>
  (d_pos ne r).ne' h0

private lemma d_zero_of_no_adj {G : SimpleGraph (Fin n)} {u : Fin n}
    (h : ∀ v, ¬ G.Adj u v) : d G u = 0 := by
  have he : G.neighborSet u = ∅ := by
    ext v
    simp [h v]
  simp [d, he]

private lemma split_d (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin 2) (v : Fin n) :
    d (colorClass G c 0) v + d (colorClass G c 1) v = d G v := by
  let A := (colorClass G c 0).neighborSet v
  let B := (colorClass G c 1).neighborSet v
  have dj : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro w hw hw'
    exact (by decide : (0 : Fin 2) ≠ 1) ((paint_adj.mp hw).2.symm.trans (paint_adj.mp hw').2)
  have un : A ∪ B = G.neighborSet v := by
    ext w
    change (colorClass G c 0).Adj v w ∨ (colorClass G c 1).Adj v w ↔ G.Adj v w
    rw [paint_adj, paint_adj, ← and_or_left]
    exact ⟨And.left, fun h => ⟨h, by omega⟩⟩
  exact (Set.ncard_union_eq dj).symm.trans (congrArg Set.ncard un)

private lemma split_d_ij (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin 2)
    {i j : Fin 2} (hij : i ≠ j) (v : Fin n) :
    d (colorClass G c i) v + d (colorClass G c j) v = d G v := by
  have h := split_d G c v
  fin_cases i <;> fin_cases j <;> simp_all [add_comm]

private lemma off_edge (G : SimpleGraph (Fin n)) {u v w : Fin n}
    (wu : w ≠ u) (wv : w ≠ v) : d (G ⊔ edge u v) w = d G w := by
  unfold d
  congr 1
  ext z
  simp [edge_adj, wu, wv]

private lemma d_one (G : SimpleGraph (Fin n)) {u v : Fin n}
    (ne : u ≠ v) (fresh : ¬ G.Adj u v) : d (G ⊔ edge u v) u = d G u + 1 := by
  have h : (G ⊔ edge u v).neighborSet u = insert v (G.neighborSet u) := by
    ext w
    simp [edge_adj, or_comm]
    grind
  unfold d
  rw [h, Set.ncard_insert_of_notMem (show v ∉ G.neighborSet u from fresh)]

private lemma d_two (G : SimpleGraph (Fin n)) {u v : Fin n}
    (ne : u ≠ v) (fresh : ¬ G.Adj u v) : d (G ⊔ edge u v) v = d G v + 1 := by
  rw [edge_comm]
  exact d_one G ne.symm (fun h => fresh h.symm)

private lemma paint_update (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin 2)
    {u v : Fin n} (fresh : ¬ G.Adj u v) (j i : Fin 2) :
    colorClass (G ⊔ edge u v) (Function.update c s(u, v) j) i =
      if i = j then colorClass G c i ⊔ edge u v else colorClass G c i := by
  ext p q
  have h : (edge u v).Adj p q ↔ s(p, q) = s(u, v) ∧ p ≠ q := by
    rw [edge_adj, Sym2.eq_iff]
  by_cases pair : s(p, q) = s(u, v)
  · have old : ¬ G.Adj p q := fun a =>
      fresh ((mem_edgeSet G).mp (pair ▸ (mem_edgeSet G).mpr a))
    by_cases e : i = j
    · simp [paint_adj, h, pair, old, e]
    · simp [paint_adj, h, pair, old, e, Ne.symm e]
  · by_cases e : i = j <;> simp [paint_adj, h, pair, e, Function.update_of_ne]

private lemma extend {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    (hc : IsLinearColoring G c) {u v : Fin n} (fresh : ¬ G.Adj u v) {i : Fin 2}
    (capu : d (colorClass G c i) u < 2) (capv : d (colorClass G c i) v < 2)
    (sep : ¬ (colorClass G c i).Reachable u v) :
    IsLinearColoring (G ⊔ edge u v) (Function.update c s(u, v) i) := by
  have ne : u ≠ v := by rintro rfl; exact sep .rfl
  have no : ¬ (colorClass G c i).Adj u v := fun h => fresh (paint_adj.mp h).1
  intro k
  rw [paint_update G c fresh]
  split_ifs with h
  · subst k
    refine ⟨(hc i).1.sup_edge_of_not_reachable sep, fun w => ?_⟩
    change d _ w ≤ 2
    by_cases wu : w = u
    · rw [wu, d_one _ ne no]; omega
    by_cases wv : w = v
    · rw [wv, d_two _ ne no]; omega
    rw [off_edge _ wu wv]
    exact (hc i).2 w
  · exact hc k

private lemma restrict {G H : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    (le : G ≤ H) (hc : IsLinearColoring H c) : IsLinearColoring G c := by
  intro i
  have sub : colorClass G c i ≤ colorClass H c i := fun _ _ h =>
    paint_adj.mpr ⟨le (paint_adj.mp h).1, (paint_adj.mp h).2⟩
  exact ⟨(hc i).1.anti sub, fun v => (d_mono sub v).trans ((hc i).2 v)⟩

private lemma colorClass_sup_edge {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    {u v : Fin n} (fresh : ¬ G.Adj u v) (i : Fin 2) :
    colorClass (G ⊔ edge u v) c i =
      if c s(u, v) = i then colorClass G c i ⊔ edge u v else colorClass G c i := by
  ext p q
  have h : (edge u v).Adj p q ↔ s(p, q) = s(u, v) ∧ p ≠ q := by
    rw [edge_adj, Sym2.eq_iff]
  by_cases pair : s(p, q) = s(u, v)
  · have old : ¬ G.Adj p q := fun a =>
      fresh ((mem_edgeSet G).mp (pair ▸ (mem_edgeSet G).mpr a))
    by_cases e : c s(u, v) = i
    · simp [paint_adj, h, pair, old, e]
    · simp [paint_adj, h, pair, old, e]
  · by_cases e : c s(u, v) = i <;> simp [paint_adj, h, pair, e]

private lemma reachable_sup_edge {G : SimpleGraph (Fin n)} {a b u v : Fin n}
    (h : (G ⊔ edge a b).Reachable u v) :
    G.Reachable u v ∨ (G.Reachable u a ∧ G.Reachable b v) ∨ (G.Reachable u b ∧ G.Reachable a v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl .rfl
  | @cons u w v e _ ih =>
    rcases (sup_adj ..).mp e with hG | hE
    · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (hG.reachable.trans h1)
      · exact Or.inr (Or.inl ⟨hG.reachable.trans h1, h2⟩)
      · exact Or.inr (Or.inr ⟨hG.reachable.trans h1, h2⟩)
    · rcases ((edge_adj ..).mp hE).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inl ⟨.rfl, h1⟩)
        · exact Or.inr (Or.inl ⟨.rfl, h2⟩)
        · exact Or.inl h2
      · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inr ⟨.rfl, h1⟩)
        · exact Or.inl h2
        · exact Or.inr (Or.inr ⟨.rfl, h2⟩)

private lemma not_reachable_sup_edge {G : SimpleGraph (Fin n)} {a b u v : Fin n}
    (huv : ¬ G.Reachable u v)
    (h1 : ¬ (G.Reachable u a ∧ G.Reachable b v))
    (h2 : ¬ (G.Reachable u b ∧ G.Reachable a v)) :
    ¬ (G ⊔ edge a b).Reachable u v := by
  intro r
  rcases reachable_sup_edge r with h | h | h
  · exact huv h
  · exact h1 h
  · exact h2 h

private lemma exists_closed_subtrail_of_not_nodup {G : SimpleGraph (Fin n)} :
    ∀ {u v : Fin n} (q : G.Walk u v), q.IsTrail → ¬ q.support.Nodup →
      ∃ (w : Fin n) (b : G.Walk w w), b.length ≤ q.length ∧ b.IsTrail ∧ b ≠ .nil := by
  classical
  intro u v q htr hnd
  induction q with
  | nil => simp at hnd
  | @cons u w v e r ih =>
    rw [Walk.support_cons, List.nodup_cons] at hnd
    push Not at hnd
    by_cases hu : u ∈ r.support
    · let b : G.Walk u u := Walk.cons e (r.takeUntil u hu)
      have hdecomp : Walk.cons e r = b.append (r.dropUntil u hu) := by
        simp [b, Walk.cons_append, Walk.take_spec]
      refine ⟨u, b, ?_, ?_, fun h => by have := congrArg Walk.length h; simp [b] at this⟩
      · have hlen := congrArg Walk.length hdecomp
        rw [Walk.length_append] at hlen
        omega
      · rw [hdecomp] at htr
        refine ⟨?_⟩
        have he := htr.edges_nodup
        rw [Walk.edges_append] at he
        exact he.of_append_left
    · have hrtr : r.IsTrail := by
        refine ⟨?_⟩
        have he := htr.edges_nodup
        rw [Walk.edges_cons] at he
        exact he.of_cons
      obtain ⟨z, b, hlen, hbtr, hbne⟩ := ih hrtr (hnd hu)
      exact ⟨z, b, by simp; omega, hbtr, hbne⟩

private lemma no_nonempty_closed_trail {G : SimpleGraph (Fin n)} (hA : G.IsAcyclic) :
    ∀ k : ℕ, ∀ {v : Fin n} (p : G.Walk v v), p.length = k → p.IsTrail → p ≠ .nil → False := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v p hlen htr hne
    by_cases hnd : p.support.tail.Nodup
    · exact hA p ⟨⟨htr, hne⟩, hnd⟩
    · cases p with
      | nil => exact (hne rfl).elim
      | @cons _ u _ huv q =>
        simp only [Walk.support_cons, List.tail_cons] at hnd
        have hqtr : q.IsTrail := by
          refine ⟨?_⟩
          have he := htr.edges_nodup
          rw [Walk.edges_cons] at he
          exact he.of_cons
        obtain ⟨w, b, hblen, hbtr, hbne⟩ := exists_closed_subtrail_of_not_nodup q hqtr hnd
        have hlt : b.length < k := by
          rw [← hlen, Walk.length_cons]
          omega
        exact ih b.length hlt b rfl hbtr hbne

private lemma no_reach_one {H K : SimpleGraph (Fin n)} (sub : H ≤ K) (hA : K.IsAcyclic)
    {a b : Fin n} (hab : K.Adj a b) (hno : ¬ H.Adj a b) : ¬ H.Reachable a b := by
  rintro ⟨p⟩
  let p' := p.toPath
  have htr : p'.val.IsTrail := p'.property.isTrail
  let q : K.Walk b b := Walk.cons hab.symm (p'.val.map (Hom.ofLE sub))
  apply no_nonempty_closed_trail hA q.length q rfl _ (fun h => by have := congrArg Walk.length h; simp [q] at this)
  refine ⟨?_⟩
  rw [Walk.edges_cons, List.nodup_cons]
  have hme : (p'.val.map (Hom.ofLE sub)).edges = p'.val.edges := by
    simp [Walk.edges_map, Hom.ofLE]
  rw [hme]
  refine ⟨fun hmem => ?_, htr.edges_nodup⟩
  have hadj := p'.val.adj_of_mem_edges hmem
  exact hno hadj.symm

private lemma no_reach_two {H K : SimpleGraph (Fin n)} (sub : H ≤ K) (hA : K.IsAcyclic)
    {a b c : Fin n} (hab : K.Adj a b) (hbc : K.Adj b c) (hac : a ≠ c)
    (hb0 : d H b = 0) : ¬ H.Reachable a c := by
  rintro ⟨p⟩
  let p' := p.toPath
  have htr : p'.val.IsTrail := p'.property.isTrail
  let q : K.Walk c c := Walk.cons hbc.symm (Walk.cons hab.symm (p'.val.map (Hom.ofLE sub)))
  apply no_nonempty_closed_trail hA q.length q rfl _ (fun h => by have := congrArg Walk.length h; simp [q] at this)
  refine ⟨?_⟩
  rw [Walk.edges_cons, Walk.edges_cons, List.nodup_cons, List.nodup_cons]
  have hme : (p'.val.map (Hom.ofLE sub)).edges = p'.val.edges := by
    simp [Walk.edges_map, Hom.ofLE]
  rw [hme]
  refine ⟨?_, ?_, htr.edges_nodup⟩
  · intro hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hbc.ne.symm h1
      · exact hac h1.symm
    · exact not_adj_of_d_zero hb0 c (p'.val.adj_of_mem_edges hmem).symm
  · intro hmem
    exact not_adj_of_d_zero hb0 a (p'.val.adj_of_mem_edges hmem)

private lemma not_triangle_of_isAcyclic {K : SimpleGraph (Fin n)} (hA : K.IsAcyclic)
    {a b c : Fin n} (hab : K.Adj a b) (hbc : K.Adj b c) (hca : K.Adj c a) : False := by
  let q : K.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hca .nil))
  apply no_nonempty_closed_trail hA q.length q rfl _ (fun h => by have := congrArg Walk.length h; simp [q] at this)
  refine ⟨?_⟩
  simp only [q, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, Sym2.eq_iff]
  grind [hab.ne, hbc.ne, hca.ne]

private lemma triangle_nonmono {K : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    (hc : IsLinearColoring K c) {a b d' : Fin n}
    (hab : K.Adj a b) (hbd : K.Adj b d') (hda : K.Adj d' a) :
    ¬ (c s(a, b) = c s(b, d') ∧ c s(b, d') = c s(d', a)) := by
  rintro ⟨h1, h2⟩
  let i := c s(a, b)
  exact not_triangle_of_isAcyclic (hc i).1
    (paint_adj.mpr ⟨hab, rfl⟩)
    (paint_adj.mpr ⟨hbd, h1.symm⟩)
    (paint_adj.mpr ⟨hda, h2.symm.trans h1.symm⟩)

private lemma no_k4_of_isDegenerate {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hd : IsDegenerate G 2) {a b c e : Fin n}
    (hab : G.Adj a b) (hac : G.Adj a c) (hae : G.Adj a e)
    (hbc : G.Adj b c) (hbe : G.Adj b e) (hce : G.Adj c e) : False := by
  let s : Finset (Fin n) := {a, b, c, e}
  obtain ⟨v, hv, hle⟩ := hd s ⟨a, by simp [s]⟩
  have hgt : ∀ u ∈ s, 2 < (s.filter (G.Adj u)).card := by
    intro u hu
    simp only [s, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact two_lt_card.mpr ⟨b, mem_filter.mpr ⟨by simp [s], hab⟩,
        c, mem_filter.mpr ⟨by simp [s], hac⟩, e, mem_filter.mpr ⟨by simp [s], hae⟩,
        hbc.ne, hbe.ne, hce.ne⟩
    · exact two_lt_card.mpr ⟨a, mem_filter.mpr ⟨by simp [s], hab.symm⟩,
        c, mem_filter.mpr ⟨by simp [s], hbc⟩, e, mem_filter.mpr ⟨by simp [s], hbe⟩,
        hac.ne, hae.ne, hce.ne⟩
    · exact two_lt_card.mpr ⟨a, mem_filter.mpr ⟨by simp [s], hac.symm⟩,
        b, mem_filter.mpr ⟨by simp [s], hbc.symm⟩, e, mem_filter.mpr ⟨by simp [s], hce⟩,
        hab.ne, hae.ne, hbe.ne⟩
    · exact two_lt_card.mpr ⟨a, mem_filter.mpr ⟨by simp [s], hae.symm⟩,
        b, mem_filter.mpr ⟨by simp [s], hbe.symm⟩, c, mem_filter.mpr ⟨by simp [s], hce.symm⟩,
        hab.ne, hac.ne, hbc.ne⟩
  exact Nat.not_lt_of_ge hle (hgt v hv)

/-! ### Case 1: `A.card = 3` -/

private lemma case3_ordered {G H : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    {x y a b u : Fin n} {i j : Fin 2} (hij : i ≠ j)
    (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b) (hxu : x ≠ u)
    (hya : y ≠ a) (hyb : y ≠ b) (hyu : y ≠ u)
    (hab : a ≠ b) (hau : a ≠ u) (hbu : b ≠ u)
    (hH : IsLinearColoring H c)
    (hG : G = H ⊔ edge x a ⊔ edge x b ⊔ edge y b ⊔ edge y u ⊔ edge y a ⊔ edge x y ⊔ edge x u)
    (hx0 : ∀ v, ¬ H.Adj x v) (hy0 : ∀ v, ¬ H.Adj y v)
    (hdi_a : d (colorClass H c i) a ≤ 1) (hdi_b : d (colorClass H c i) b = 0)
    (hdi_u : d (colorClass H c i) u ≤ 1) (hri : ¬ (colorClass H c i).Reachable a u)
    (hdj_a : d (colorClass H c j) a ≤ 1) (hdj_u : d (colorClass H c j) u ≤ 1)
    (hrj : ¬ (colorClass H c j).Reachable a u) :
    ∃ f : Sym2 (Fin n) → Fin 2, IsLinearColoring G f := by
  have hHi_x : d (colorClass H c i) x = 0 := d_zero_of_no_adj fun v hv => hx0 v (paint_adj.mp hv).1
  have hHi_y : d (colorClass H c i) y = 0 := d_zero_of_no_adj fun v hv => hy0 v (paint_adj.mp hv).1
  have hHj_x : d (colorClass H c j) x = 0 := d_zero_of_no_adj fun v hv => hx0 v (paint_adj.mp hv).1
  have hHj_y : d (colorClass H c j) y = 0 := d_zero_of_no_adj fun v hv => hy0 v (paint_adj.mp hv).1
  -- Step 1: add edge x a of color i
  let H1 := H ⊔ edge x a
  let c1 := Function.update c s(x, a) i
  have f1 : ¬ H.Adj x a := hx0 a
  have hc1 : IsLinearColoring H1 c1 :=
    extend hH f1 (by omega) (by omega) (not_reachable_of_d_zero hxa hHi_x)
  have h1i : colorClass H1 c1 i = colorClass H c i ⊔ edge x a := by
    simp [H1, c1, paint_update H c f1]
  have h1j : colorClass H1 c1 j = colorClass H c j := by
    simp [H1, c1, paint_update H c f1, hij.symm]
  -- Step 2: add edge x b of color i
  let H2 := H1 ⊔ edge x b
  let c2 := Function.update c1 s(x, b) i
  have f2 : ¬ H1.Adj x b := by
    simp only [H1, sup_adj, edge_adj]; grind [hx0 b]
  have hc2 : IsLinearColoring H2 c2 := by
    refine extend hc1 f2 ?_ ?_ ?_
    · rw [h1i, d_one _ hxa (fun h => f1 (paint_adj.mp h).1)]; omega
    · rw [h1i, off_edge _ hxb.symm hab.symm]; omega
    · rw [h1i]
      exact not_reachable_sup_edge (not_reachable_of_d_zero hxb hHi_x)
        (fun h => not_reachable_of_d_zero hab.symm hdi_b h.2.symm)
        (fun h => not_reachable_of_d_zero hxb.symm hdi_b h.2.symm)
  have h2i : colorClass H2 c2 i = colorClass H1 c1 i ⊔ edge x b := by
    simp [H2, c2, paint_update H1 c1 f2]
  have h2j : colorClass H2 c2 j = colorClass H c j := by
    simp [H2, c2, paint_update H1 c1 f2, hij.symm, h1j]
  -- Step 3: add edge y b of color i
  let H3 := H2 ⊔ edge y b
  let c3 := Function.update c2 s(y, b) i
  have f3 : ¬ H2.Adj y b := by
    simp only [H2, H1, sup_adj, edge_adj]; grind [hy0 b]
  have hc3 : IsLinearColoring H3 c3 := by
    refine extend hc2 f3 ?_ ?_ ?_
    · rw [h2i, off_edge _ hxy.symm hyb, h1i, off_edge _ hxy.symm hya]; omega
    · rw [h2i, d_two _ hxb (fun h => f2 (paint_adj.mp h).1), h1i, off_edge _ hxb.symm hab.symm]; omega
    · rw [h2i]
      refine not_reachable_sup_edge ?_ ?_ ?_
      · rw [h1i]
        exact not_reachable_sup_edge (not_reachable_of_d_zero hyb hHi_y)
          (fun h => not_reachable_of_d_zero hxy.symm hHi_y h.1)
          (fun h => not_reachable_of_d_zero hya hHi_y h.1)
      · exact fun h => (not_reachable_sup_edge (not_reachable_of_d_zero hxy.symm hHi_y)
          (fun h' => not_reachable_of_d_zero hxy.symm hHi_y h'.1)
          (fun h' => not_reachable_of_d_zero hya hHi_y h'.1)) (h1i ▸ h.1)
      · exact fun h => (not_reachable_sup_edge (not_reachable_of_d_zero hyb hHi_y)
          (fun h' => not_reachable_of_d_zero hxy.symm hHi_y h'.1)
          (fun h' => not_reachable_of_d_zero hya hHi_y h'.1)) (h1i ▸ h.1)
  have h3i : colorClass H3 c3 i = colorClass H2 c2 i ⊔ edge y b := by
    simp [H3, c3, paint_update H2 c2 f3]
  have h3j : colorClass H3 c3 j = colorClass H c j := by
    simp [H3, c3, paint_update H2 c2 f3, hij.symm, h2j]
  -- Step 4: add edge y u of color i
  let H4 := H3 ⊔ edge y u
  let c4 := Function.update c3 s(y, u) i
  have f4 : ¬ H3.Adj y u := by
    simp only [H3, H2, H1, sup_adj, edge_adj]; grind [hy0 u]
  have h1i_not_bu : ¬ (colorClass H1 c1 i).Reachable b u := by
    rw [h1i]
    exact not_reachable_sup_edge (not_reachable_of_d_zero hbu hdi_b)
      (fun h => not_reachable_of_d_zero hxb.symm hdi_b h.1)
      (fun h => not_reachable_of_d_zero hab.symm hdi_b h.1)
  have h1i_not_xu : ¬ (colorClass H1 c1 i).Reachable x u := by
    rw [h1i]
    exact not_reachable_sup_edge (not_reachable_of_d_zero hxu hHi_x)
      (fun h => hri h.2)
      (fun h => not_reachable_of_d_zero hxu hHi_x h.2)
  have h2i_not_bu : ¬ (colorClass H2 c2 i).Reachable b u := by
    rw [h2i]
    exact not_reachable_sup_edge h1i_not_bu
      (fun h => h1i_not_bu h.2)
      (fun h => h1i_not_xu h.2)
  have h2i_not_yu : ¬ (colorClass H2 c2 i).Reachable y u := by
    rw [h2i]
    have h1y : ∀ v, v ≠ y → ¬ (colorClass H1 c1 i).Reachable y v := fun v hv => by
      rw [h1i]
      exact not_reachable_sup_edge (not_reachable_of_d_zero hv.symm hHi_y)
        (fun h => not_reachable_of_d_zero hxy.symm hHi_y h.1)
        (fun h => not_reachable_of_d_zero hya hHi_y h.1)
    exact not_reachable_sup_edge (h1y u hyu.symm)
      (fun h => h1y x hxy h.1) (fun h => h1y b hyb.symm h.1)
  have hc4 : IsLinearColoring H4 c4 := by
    refine extend hc3 f4 ?_ ?_ ?_
    · rw [h3i, d_one _ hyb (fun h => f3 (paint_adj.mp h).1),
          h2i, off_edge _ hxy.symm hyb, h1i, off_edge _ hxy.symm hya]; omega
    · rw [h3i, off_edge _ hyu.symm hbu.symm, h2i, off_edge _ hxu.symm hbu.symm,
          h1i, off_edge _ hxu.symm hau.symm]; omega
    · rw [h3i]
      exact not_reachable_sup_edge h2i_not_yu
        (fun h => h2i_not_bu h.2) (fun h => h2i_not_yu h.2)
  have h4j : colorClass H4 c4 j = colorClass H c j := by
    simp [H4, c4, paint_update H3 c3 f4, hij.symm, h3j]
  -- Step 5: add edge y a of color j
  let H5 := H4 ⊔ edge y a
  let c5 := Function.update c4 s(y, a) j
  have f5 : ¬ H4.Adj y a := by
    simp only [H4, H3, H2, H1, sup_adj, edge_adj]; grind [hy0 a]
  have hc5 : IsLinearColoring H5 c5 := by
    refine extend hc4 f5 ?_ ?_ ?_
    · rw [h4j]; omega
    · rw [h4j]; omega
    · rw [h4j]; exact not_reachable_of_d_zero hya hHj_y
  have h5j : colorClass H5 c5 j = colorClass H c j ⊔ edge y a := by
    simp [H5, c5, paint_update H4 c4 f5, h4j]
  -- Step 6: add edge x y of color j
  let H6 := H5 ⊔ edge x y
  let c6 := Function.update c5 s(x, y) j
  have f6 : ¬ H5.Adj x y := by
    simp only [H5, H4, H3, H2, H1, sup_adj, edge_adj]; grind [hx0 y]
  have hc6 : IsLinearColoring H6 c6 := by
    refine extend hc5 f6 ?_ ?_ ?_
    · rw [h5j, off_edge _ hxy hxa]; omega
    · rw [h5j, d_one _ hya (fun h => hy0 a (paint_adj.mp h).1)]; omega
    · rw [h5j]
      exact not_reachable_sup_edge (not_reachable_of_d_zero hxy hHj_x)
        (fun h => not_reachable_of_d_zero hxy hHj_x h.1)
        (fun h => not_reachable_of_d_zero hxa hHj_x h.1)
  have h6j : colorClass H6 c6 j = colorClass H5 c5 j ⊔ edge x y := by
    simp [H6, c6, paint_update H5 c5 f6]
  -- Step 7: add edge x u of color j
  let H7 := H6 ⊔ edge x u
  let c7 := Function.update c6 s(x, u) j
  have f7 : ¬ H6.Adj x u := by
    simp only [H6, H5, H4, H3, H2, H1, sup_adj, edge_adj]; grind [hx0 u]
  have h5j_not_xu : ¬ (colorClass H5 c5 j).Reachable x u := by
    rw [h5j]
    exact not_reachable_sup_edge (not_reachable_of_d_zero hxu hHj_x)
      (fun h => not_reachable_of_d_zero hxy hHj_x h.1)
      (fun h => not_reachable_of_d_zero hxa hHj_x h.1)
  have h5j_not_yu : ¬ (colorClass H5 c5 j).Reachable y u := by
    rw [h5j]
    exact not_reachable_sup_edge (not_reachable_of_d_zero hyu hHj_y)
      (fun h => hrj h.2)
      (fun h => not_reachable_of_d_zero hya hHj_y h.1)
  have hc7 : IsLinearColoring H7 c7 := by
    refine extend hc6 f7 ?_ ?_ ?_
    · rw [h6j, d_one _ hxy (fun h => f6 (paint_adj.mp h).1), h5j, off_edge _ hxy hxa]; omega
    · rw [h6j, off_edge _ hxu.symm hyu.symm, h5j, off_edge _ hyu.symm hau.symm]; omega
    · rw [h6j]
      exact not_reachable_sup_edge h5j_not_xu
        (fun h => h5j_not_yu h.2) (fun h => h5j_not_xu h.2)
  exact ⟨c7, hG.symm ▸ hc7⟩

private lemma case3 {G K : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {x y : Fin n} {A T : Finset (Fin n)}
    (hd : IsDegenerate G 2) (hmax : G.maxDegree ≤ 4) (hxy : G.Adj x y)
    (hA : ∀ z, z ∈ A ↔ G.Adj x z ∧ G.Adj y z) (hA3 : A.card = 3)
    (hT : T = A)
    (hK : ∀ u v, K.Adj u v ↔ u ≠ v ∧ u ≠ y ∧ v ≠ y ∧
      ((u ≠ x ∧ v ≠ x ∧ G.Adj u v) ∨ (u ∈ T ∧ v ∈ T) ∨
       (u = x ∧ x ∈ T ∧ (G.Adj x v ∨ G.Adj y v)) ∨
       (v = x ∧ x ∈ T ∧ (G.Adj x u ∨ G.Adj y u))))
    {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring K c) :
    ∃ f : Sym2 (Fin n) → Fin 2, IsLinearColoring G f := by
  obtain ⟨a, b, u, hab, hau, hbu, hAeq⟩ := card_eq_three.mp hA3
  have hmem : ∀ z, z ∈ A ↔ z = a ∨ z = b ∨ z = u := by simp [hAeq]
  have hxa : G.Adj x a := ((hA a).mp ((hmem a).mpr (Or.inl rfl))).1
  have hya : G.Adj y a := ((hA a).mp ((hmem a).mpr (Or.inl rfl))).2
  have hxb : G.Adj x b := ((hA b).mp ((hmem b).mpr (Or.inr (Or.inl rfl)))).1
  have hyb : G.Adj y b := ((hA b).mp ((hmem b).mpr (Or.inr (Or.inl rfl)))).2
  have hxu : G.Adj x u := ((hA u).mp ((hmem u).mpr (Or.inr (Or.inr rfl)))).1
  have hyu : G.Adj y u := ((hA u).mp ((hmem u).mpr (Or.inr (Or.inr rfl)))).2
  have hxA : x ∉ A := fun hx => ((hA x).mp hx).1.ne rfl
  have hyA : y ∉ A := fun hy => ((hA y).mp hy).2.ne rfl
  have hnab : ¬ G.Adj a b := fun h => no_k4_of_isDegenerate hd hxy hxa hxb hya hyb h
  have hnau : ¬ G.Adj a u := fun h => no_k4_of_isDegenerate hd hxy hxa hxu hya hyu h
  have hnbu : ¬ G.Adj b u := fun h => no_k4_of_isDegenerate hd hxy hxb hxu hyb hyu h
  -- x and y have no neighbors outside {x, y, a, b, u}
  have hx_nbr : ∀ z, G.Adj x z → z = y ∨ z = a ∨ z = b ∨ z = u := by
    intro z hz
    have hsub : insert y A ⊆ G.neighborFinset x := by
      intro w hw
      rw [mem_neighborFinset]
      rcases mem_insert.mp hw with rfl | hw'
      · exact hxy
      · exact ((hA w).mp hw').1
    have hcard : (insert y A).card = 4 := by rw [card_insert_of_notMem hyA, hA3]
    have hdeg : (G.neighborFinset x).card ≤ 4 := by
      rw [card_neighborFinset_eq_degree]
      exact (G.degree_le_maxDegree x).trans hmax
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hzin : z ∈ insert y A := heq.symm ▸ (mem_neighborFinset ..).mpr hz
    simpa [hAeq] using hzin
  have hy_nbr : ∀ z, G.Adj y z → z = x ∨ z = a ∨ z = b ∨ z = u := by
    intro z hz
    have hsub : insert x A ⊆ G.neighborFinset y := by
      intro w hw
      rw [mem_neighborFinset]
      rcases mem_insert.mp hw with rfl | hw'
      · exact hxy.symm
      · exact ((hA w).mp hw').2
    have hcard : (insert x A).card = 4 := by rw [card_insert_of_notMem hxA, hA3]
    have hdeg : (G.neighborFinset y).card ≤ 4 := by
      rw [card_neighborFinset_eq_degree]
      exact (G.degree_le_maxDegree y).trans hmax
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hzin : z ∈ insert x A := heq.symm ▸ (mem_neighborFinset ..).mpr hz
    simpa [hAeq] using hzin
  let H : SimpleGraph (Fin n) :=
    { Adj := fun p q => p ≠ x ∧ p ≠ y ∧ q ≠ x ∧ q ≠ y ∧ G.Adj p q
      symm := ⟨fun _ _ h => ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2.2.2.2.ne rfl⟩ }
  have hH_le_K : H ≤ K := fun p q h =>
    (hK p q).mpr ⟨h.2.2.2.2.ne, h.2.1, h.2.2.2.1, Or.inl ⟨h.1, h.2.2.1, h.2.2.2.2⟩⟩
  have hKeq : K = H ⊔ edge a b ⊔ edge b u ⊔ edge a u := by
    ext p q
    simp only [sup_adj, edge_adj, hK, hT, hAeq, mem_insert, mem_singleton, H]
    constructor
    · rintro ⟨hpq, hpy, hqy, hcases⟩
      rcases hcases with ⟨hpx, hqx, hGpq⟩ | ⟨hpA, hqA⟩ | ⟨rfl, hxT, _⟩ | ⟨rfl, hxT, _⟩
      · exact Or.inl (Or.inl (Or.inl ⟨hpx, hpy, hqx, hqy, hGpq⟩))
      · grind
      · exact (hxA (by simpa [hAeq] using hxT)).elim
      · exact (hxA (by simpa [hAeq] using hxT)).elim
    · intro h
      rcases h with ((⟨hpx, hpy, hqx, hqy, hGpq⟩ | ⟨h1, hpq⟩) | ⟨h2, hpq⟩) | ⟨h3, hpq⟩
      · exact ⟨hGpq.ne, hpy, hqy, Or.inl ⟨hpx, hqx, hGpq⟩⟩
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hpq, hya.ne.symm, hyb.ne.symm, Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩)⟩
        · exact ⟨hpq, hyb.ne.symm, hya.ne.symm, Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩)⟩
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hpq, hyb.ne.symm, hyu.ne.symm, Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩)⟩
        · exact ⟨hpq, hyu.ne.symm, hyb.ne.symm, Or.inr (Or.inl ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩)⟩
      · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hpq, hya.ne.symm, hyu.ne.symm, Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩)⟩
        · exact ⟨hpq, hyu.ne.symm, hya.ne.symm, Or.inr (Or.inl ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩)⟩
  have hGeq : ∀ (a' b' u' : Fin n),
      ({a', b', u'} : Finset (Fin n)) = {a, b, u} →
      G = H ⊔ edge x a' ⊔ edge x b' ⊔ edge y b' ⊔ edge y u' ⊔ edge y a' ⊔ edge x y ⊔ edge x u' := by
    intro a' b' u' hset
    have hmem' : ∀ z, z = a' ∨ z = b' ∨ z = u' ↔ z = a ∨ z = b ∨ z = u := by
      intro z
      have := Finset.ext_iff.mp hset z
      simpa using this
    have hxa' : G.Adj x a' := ((hA a').mp (hAeq.symm ▸ (by simpa [hAeq] using (hmem' a').mp (Or.inl rfl)))).1
    have hxb' : G.Adj x b' := ((hA b').mp (hAeq.symm ▸ (by simpa [hAeq] using (hmem' b').mp (Or.inr (Or.inl rfl))))).1
    have hxu' : G.Adj x u' := ((hA u').mp (hAeq.symm ▸ (by simpa [hAeq] using (hmem' u').mp (Or.inr (Or.inr rfl))))).1
    have hya' : G.Adj y a' := ((hA a').mp (hAeq.symm ▸ (by simpa [hAeq] using (hmem' a').mp (Or.inl rfl)))).2
    have hyb' : G.Adj y b' := ((hA b').mp (hAeq.symm ▸ (by simpa [hAeq] using (hmem' b').mp (Or.inr (Or.inl rfl))))).2
    have hyu' : G.Adj y u' := ((hA u').mp (hAeq.symm ▸ (by simpa [hAeq] using (hmem' u').mp (Or.inr (Or.inr rfl))))).2
    ext p q
    simp only [sup_adj, edge_adj, H]
    constructor
    · intro hGpq
      by_cases hpx : p = x
      · subst p
        rcases hx_nbr q hGpq with rfl | hq
        · exact Or.inl (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hxy.ne⟩)
        · rcases (hmem' q).mpr hq with rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hxa'.ne⟩))))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hxb'.ne⟩)))))
          · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hxu'.ne⟩
      by_cases hqx : q = x
      · subst q
        rcases hx_nbr p hGpq.symm with rfl | hp
        · exact Or.inl (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hxy.ne.symm⟩)
        · rcases (hmem' p).mpr hp with rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hxa'.ne.symm⟩))))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hxb'.ne.symm⟩)))))
          · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hxu'.ne.symm⟩
      by_cases hpy : p = y
      · subst p
        rcases hy_nbr q hGpq with rfl | hq
        · exact (hqx rfl).elim
        · rcases (hmem' q).mpr hq with rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hya'.ne⟩))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hyb'.ne⟩))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hyu'.ne⟩)))
      by_cases hqy : q = y
      · subst q
        rcases hy_nbr p hGpq.symm with rfl | hp
        · exact (hpx rfl).elim
        · rcases (hmem' p).mpr hp with rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hya'.ne.symm⟩))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hyb'.ne.symm⟩))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hyu'.ne.symm⟩)))
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hpx, hpy, hqx, hqy, hGpq⟩))))))
    · intro h
      rcases h with ((((((⟨_, _, _, _, hGpq⟩ | ⟨h1, _⟩) | ⟨h2, _⟩) | ⟨h3, _⟩) | ⟨h4, _⟩) | ⟨h5, _⟩) | ⟨h6, _⟩) | ⟨h7, _⟩
      · exact hGpq
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxa'; exact hxa'.symm
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxb'; exact hxb'.symm
      · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hyb'; exact hyb'.symm
      · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hyu'; exact hyu'.symm
      · rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hya'; exact hya'.symm
      · rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; exact hxy.symm
      · rcases h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxu'; exact hxu'.symm
  -- Helper to run case3_ordered for any ordering (a', b', u') of {a, b, u}
  have run : ∀ (a' b' u' : Fin n),
      ({a', b', u'} : Finset (Fin n)) = {a, b, u} →
      a' ≠ b' → a' ≠ u' → b' ≠ u' →
      c s(a', b') = c s(b', u') → c s(a', b') ≠ c s(a', u') →
      ∃ f : Sym2 (Fin n) → Fin 2, IsLinearColoring G f := by
    intro a' b' u' hset hab' hau' hbu' heq1 hne2
    let i := c s(a', b')
    let j := c s(a', u')
    have hij : i ≠ j := hne2
    have hmem' : ∀ z, z ∈ ({a', b', u'} : Finset (Fin n)) → z ∈ A := by
      intro z hz; rw [hAeq]; rwa [← hset]
    have hxa' : G.Adj x a' := ((hA a').mp (hmem' a' (by simp))).1
    have hya' : G.Adj y a' := ((hA a').mp (hmem' a' (by simp))).2
    have hxb' : G.Adj x b' := ((hA b').mp (hmem' b' (by simp))).1
    have hyb' : G.Adj y b' := ((hA b').mp (hmem' b' (by simp))).2
    have hxu' : G.Adj x u' := ((hA u').mp (hmem' u' (by simp))).1
    have hyu' : G.Adj y u' := ((hA u').mp (hmem' u' (by simp))).2
    have hnab' : ¬ G.Adj a' b' := fun h => no_k4_of_isDegenerate hd hxy hxa' hxb' hya' hyb' h
    have hnau' : ¬ G.Adj a' u' := fun h => no_k4_of_isDegenerate hd hxy hxa' hxu' hya' hyu' h
    have hnbu' : ¬ G.Adj b' u' := fun h => no_k4_of_isDegenerate hd hxy hxb' hxu' hyb' hyu' h
    have hKeq' : K = H ⊔ edge a' b' ⊔ edge b' u' ⊔ edge a' u' := by
      rw [hKeq]
      ext p q
      simp only [sup_adj, edge_adj]
      have htri : ∀ {p q : Fin n},
          ((p = a ∧ q = b ∨ p = b ∧ q = a) ∧ p ≠ q ∨
           (p = b ∧ q = u ∨ p = u ∧ q = b) ∧ p ≠ q ∨
           (p = a ∧ q = u ∨ p = u ∧ q = a) ∧ p ≠ q) ↔
          (p ∈ ({a, b, u} : Finset (Fin n)) ∧ q ∈ ({a, b, u} : Finset (Fin n)) ∧ p ≠ q) := by
        intro p q; simp; grind
      have htri' : ∀ {p q : Fin n},
          ((p = a' ∧ q = b' ∨ p = b' ∧ q = a') ∧ p ≠ q ∨
           (p = b' ∧ q = u' ∨ p = u' ∧ q = b') ∧ p ≠ q ∨
           (p = a' ∧ q = u' ∨ p = u' ∧ q = a') ∧ p ≠ q) ↔
          (p ∈ ({a', b', u'} : Finset (Fin n)) ∧ q ∈ ({a', b', u'} : Finset (Fin n)) ∧ p ≠ q) := by
        intro p q; simp; grind
      have hiff : ((p = a ∧ q = b ∨ p = b ∧ q = a) ∧ p ≠ q ∨
           (p = b ∧ q = u ∨ p = u ∧ q = b) ∧ p ≠ q ∨
           (p = a ∧ q = u ∨ p = u ∧ q = a) ∧ p ≠ q) ↔
          ((p = a' ∧ q = b' ∨ p = b' ∧ q = a') ∧ p ≠ q ∨
           (p = b' ∧ q = u' ∨ p = u' ∧ q = b') ∧ p ≠ q ∨
           (p = a' ∧ q = u' ∨ p = u' ∧ q = a') ∧ p ≠ q) := by
        rw [htri, htri', hset]
      simp only [or_assoc, hiff]
    have hf1 : ¬ H.Adj a' b' := fun h => hnab' h.2.2.2.2
    have hnbu_H : ¬ H.Adj b' u' := fun h => hnbu' h.2.2.2.2
    have hnau_H : ¬ H.Adj a' u' := fun h => hnau' h.2.2.2.2
    have hf2 : ¬ (H ⊔ edge a' b').Adj b' u' := by
      simp only [sup_adj, edge_adj]; grind
    have hf3 : ¬ (H ⊔ edge a' b' ⊔ edge b' u').Adj a' u' := by
      simp only [sup_adj, edge_adj]; grind
    have hKi : colorClass K c i = colorClass H c i ⊔ edge a' b' ⊔ edge b' u' := by
      rw [hKeq', colorClass_sup_edge hf3, if_neg hij.symm,
          colorClass_sup_edge hf2, if_pos heq1.symm,
          colorClass_sup_edge hf1, if_pos rfl]
    have hKj : colorClass K c j = colorClass H c j ⊔ edge a' u' := by
      rw [hKeq', colorClass_sup_edge hf3, if_pos rfl,
          colorClass_sup_edge hf2, if_neg (heq1 ▸ hij),
          colorClass_sup_edge hf1, if_neg hij]
    have hno1 : ¬ (colorClass H c i).Adj a' b' := fun h => hf1 (paint_adj.mp h).1
    have hno2_H : ¬ (colorClass H c i).Adj b' u' := fun h => hnbu_H (paint_adj.mp h).1
    have hno2 : ¬ (colorClass H c i ⊔ edge a' b').Adj b' u' := by
      simp only [sup_adj, edge_adj]; grind
    have hno3 : ¬ (colorClass H c j).Adj a' u' := fun h => hnau' (paint_adj.mp h).1.2.2.2.2
    have hdi_a' : d (colorClass H c i) a' ≤ 1 := by
      have h2 := (hc i).2 a'
      change d (colorClass K c i) a' ≤ 2 at h2
      rw [hKi, off_edge _ hab' hau', d_one _ hab' hno1] at h2
      omega
    have hdi_b' : d (colorClass H c i) b' = 0 := by
      have h2 := (hc i).2 b'
      change d (colorClass K c i) b' ≤ 2 at h2
      rw [hKi, d_one _ hbu' hno2, d_two _ hab' hno1] at h2
      omega
    have hdi_u' : d (colorClass H c i) u' ≤ 1 := by
      have h2 := (hc i).2 u'
      change d (colorClass K c i) u' ≤ 2 at h2
      rw [hKi, d_two _ hbu' hno2, off_edge _ hau'.symm hbu'.symm] at h2
      omega
    have hdj_a' : d (colorClass H c j) a' ≤ 1 := by
      have h2 := (hc j).2 a'
      change d (colorClass K c j) a' ≤ 2 at h2
      rw [hKj, d_one _ hau' hno3] at h2
      omega
    have hdj_u' : d (colorClass H c j) u' ≤ 1 := by
      have h2 := (hc j).2 u'
      change d (colorClass K c j) u' ≤ 2 at h2
      rw [hKj, d_two _ hau' hno3] at h2
      omega
    have hsubi : colorClass H c i ≤ colorClass K c i := fun _ _ h =>
      paint_adj.mpr ⟨hH_le_K (paint_adj.mp h).1, (paint_adj.mp h).2⟩
    have hsubj : colorClass H c j ≤ colorClass K c j := fun _ _ h =>
      paint_adj.mpr ⟨hH_le_K (paint_adj.mp h).1, (paint_adj.mp h).2⟩
    have hKab_i : (colorClass K c i).Adj a' b' := by
      rw [hKi]; simp [edge_adj, hab']
    have hKbu_i : (colorClass K c i).Adj b' u' := by
      rw [hKi]; simp [edge_adj, hbu']
    have hKau_j : (colorClass K c j).Adj a' u' := by
      rw [hKj]; simp [edge_adj, hau']
    have hri : ¬ (colorClass H c i).Reachable a' u' :=
      no_reach_two hsubi (hc i).1 hKab_i hKbu_i hau' hdi_b'
    have hrj : ¬ (colorClass H c j).Reachable a' u' :=
      no_reach_one hsubj (hc j).1 hKau_j hno3
    exact case3_ordered hij hxy.ne hxa'.ne hxb'.ne hxu'.ne hya'.ne hyb'.ne hyu'.ne
      hab' hau' hbu' (restrict hH_le_K hc) (hGeq a' b' u' hset)
      (fun _ h => h.1 rfl) (fun _ h => h.2.1 rfl)
      hdi_a' hdi_b' hdi_u' hri hdj_a' hdj_u' hrj
  have hKab : K.Adj a b := by rw [hKeq]; simp [edge_adj, hab]
  have hKbu : K.Adj b u := by rw [hKeq]; simp [edge_adj, hbu]
  have hKua : K.Adj u a := by rw [hKeq]; simp [edge_adj, hau.symm]
  have hnm := triangle_nonmono hc hKab hKbu hKua
  by_cases h1 : c s(a, b) = c s(b, u)
  · have h2 : c s(a, b) ≠ c s(a, u) := fun h =>
      hnm ⟨h1, h1.symm.trans (h.trans (congrArg c (Sym2.eq_swap)))⟩
    exact run a b u rfl hab hau hbu h1 h2
  by_cases h2 : c s(b, u) = c s(u, a)
  · have h3 : c s(b, u) ≠ c s(b, a) := fun h => h1 ((congrArg c Sym2.eq_swap).trans h.symm)
    exact run b u a (by ext z; simp only [mem_insert, mem_singleton]; grind) hbu hab.symm hau.symm h2 h3
  · have h3 : c s(u, a) = c s(a, b) := by
      have : ∀ x y z : Fin 2, x ≠ y → y ≠ z → z = x := by decide
      exact this _ _ _ h1 h2
    exact run u a b (by ext z; simp only [mem_insert, mem_singleton]; grind) hau.symm hbu.symm hab h3
      (fun h => h1 (h3.symm.trans (h.trans (congrArg c Sym2.eq_swap))))

/-! ### Case 2: `A.card = 2` -/

private lemma case2_sub1_oriented {G M : SimpleGraph (Fin n)} {c0 : Sym2 (Fin n) → Fin 2}
    {x y a b : Fin n} {i j : Fin 2} (hij : i ≠ j)
    (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hM : IsLinearColoring M c0)
    (hG : G = M ⊔ edge y a ⊔ edge x a ⊔ edge x b ⊔ edge x y ⊔ edge y b)
    (hno_ya : ¬ M.Adj y a) (hno_xa : ¬ M.Adj x a) (hno_xb : ¬ M.Adj x b)
    (hno_xy : ¬ M.Adj x y) (hno_yb : ¬ M.Adj y b)
    (hdi_a : d (colorClass M c0 i) a = 0)
    (hdi_x : d (colorClass M c0 i) x = 0)
    (hdi_y : d (colorClass M c0 i) y ≤ 1)
    (hdi_b : d (colorClass M c0 i) b ≤ 1)
    (hri_yb : ¬ (colorClass M c0 i).Reachable y b)
    (hdj_x : d (colorClass M c0 j) x ≤ 1)
    (hdj_y : d (colorClass M c0 j) y = 0)
    (hdj_b : d (colorClass M c0 j) b ≤ 1)
    (hrj_xb : ¬ (colorClass M c0 j).Reachable x b) :
    ∃ f : Sym2 (Fin n) → Fin 2, IsLinearColoring G f := by
  -- Step 1: add edge y a of color i
  let M1 := M ⊔ edge y a
  let c1 := Function.update c0 s(y, a) i
  have hc1 : IsLinearColoring M1 c1 :=
    extend hM hno_ya (by omega) (by omega)
      (fun r => not_reachable_of_d_zero hya.symm hdi_a r.symm)
  have h1i : colorClass M1 c1 i = colorClass M c0 i ⊔ edge y a := by
    simp [M1, c1, paint_update M c0 hno_ya]
  have h1j : colorClass M1 c1 j = colorClass M c0 j := by
    simp [M1, c1, paint_update M c0 hno_ya, hij.symm]
  -- Step 2: add edge x a of color i
  let M2 := M1 ⊔ edge x a
  let c2 := Function.update c1 s(x, a) i
  have f2 : ¬ M1.Adj x a := by
    simp only [M1, sup_adj, edge_adj]; grind
  have hc2 : IsLinearColoring M2 c2 := by
    refine extend hc1 f2 ?_ ?_ ?_
    · rw [h1i, off_edge _ hxy hxa]; omega
    · rw [h1i, d_two _ hya (fun h => hno_ya (paint_adj.mp h).1)]; omega
    · rw [h1i]
      exact not_reachable_sup_edge (not_reachable_of_d_zero hxa hdi_x)
        (fun h => not_reachable_of_d_zero hxy hdi_x h.1)
        (fun h => not_reachable_of_d_zero hxa hdi_x h.1)
  have h2i : colorClass M2 c2 i = colorClass M1 c1 i ⊔ edge x a := by
    simp [M2, c2, paint_update M1 c1 f2]
  have h2j : colorClass M2 c2 j = colorClass M c0 j := by
    simp [M2, c2, paint_update M1 c1 f2, hij.symm, h1j]
  -- Step 3: add edge x b of color i
  let M3 := M2 ⊔ edge x b
  let c3 := Function.update c2 s(x, b) i
  have f3 : ¬ M2.Adj x b := by
    simp only [M2, M1, sup_adj, edge_adj]; grind
  have h1i_not_xb : ¬ (colorClass M1 c1 i).Reachable x b := by
    rw [h1i]
    exact not_reachable_sup_edge (not_reachable_of_d_zero hxb hdi_x)
      (fun h => not_reachable_of_d_zero hxy hdi_x h.1)
      (fun h => not_reachable_of_d_zero hxa hdi_x h.1)
  have h1i_not_ab : ¬ (colorClass M1 c1 i).Reachable a b := by
    rw [h1i]
    exact not_reachable_sup_edge (not_reachable_of_d_zero hab hdi_a)
      (fun h => not_reachable_of_d_zero hya.symm hdi_a h.1)
      (fun h => hri_yb h.2)
  have hc3 : IsLinearColoring M3 c3 := by
    refine extend hc2 f3 ?_ ?_ ?_
    · rw [h2i, d_one _ hxa (fun h => f2 (paint_adj.mp h).1), h1i, off_edge _ hxy hxa]; omega
    · rw [h2i, off_edge _ hxb.symm hab.symm, h1i, off_edge _ hyb.symm hab.symm]; omega
    · rw [h2i]
      exact not_reachable_sup_edge h1i_not_xb
        (fun h => h1i_not_ab h.2) (fun h => h1i_not_xb h.2)
  have h3j : colorClass M3 c3 j = colorClass M c0 j := by
    simp [M3, c3, paint_update M2 c2 f3, hij.symm, h2j]
  -- Step 4: add edge x y of color j
  let M4 := M3 ⊔ edge x y
  let c4 := Function.update c3 s(x, y) j
  have f4 : ¬ M3.Adj x y := by
    simp only [M3, M2, M1, sup_adj, edge_adj]; grind
  have hc4 : IsLinearColoring M4 c4 := by
    refine extend hc3 f4 ?_ ?_ ?_
    · rw [h3j]; omega
    · rw [h3j]; omega
    · rw [h3j]; exact fun r => not_reachable_of_d_zero hxy.symm hdj_y r.symm
  have h4j : colorClass M4 c4 j = colorClass M c0 j ⊔ edge x y := by
    simp [M4, c4, paint_update M3 c3 f4, h3j]
  -- Step 5: add edge y b of color j
  let M5 := M4 ⊔ edge y b
  let c5 := Function.update c4 s(y, b) j
  have f5 : ¬ M4.Adj y b := by
    simp only [M4, M3, M2, M1, sup_adj, edge_adj]; grind
  have hc5 : IsLinearColoring M5 c5 := by
    refine extend hc4 f5 ?_ ?_ ?_
    · rw [h4j, d_two _ hxy (fun h => hno_xy (paint_adj.mp h).1)]; omega
    · rw [h4j, off_edge _ hxb.symm hyb.symm]; omega
    · rw [h4j]
      exact not_reachable_sup_edge (not_reachable_of_d_zero hyb hdj_y)
        (fun h => not_reachable_of_d_zero hxy.symm hdj_y h.1)
        (fun h => hrj_xb h.2)
  exact ⟨c5, hG.symm ▸ hc5⟩

private lemma case2_sub2_oriented {G M : SimpleGraph (Fin n)} {c0 : Sym2 (Fin n) → Fin 2}
    {x y a b : Fin n} {i j : Fin 2} (hij : i ≠ j)
    (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hM : IsLinearColoring M c0)
    (hG : G = M ⊔ edge x a ⊔ edge x y ⊔ edge y b ⊔ edge x b ⊔ edge y a)
    (hno_xa : ¬ M.Adj x a) (hno_xy : ¬ M.Adj x y) (hno_yb : ¬ M.Adj y b)
    (hno_xb : ¬ M.Adj x b) (hno_ya : ¬ M.Adj y a)
    (hdi_x : d (colorClass M c0 i) x = 0)
    (hdi_y : d (colorClass M c0 i) y = 0)
    (hdi_a : d (colorClass M c0 i) a ≤ 1)
    (hdi_b : d (colorClass M c0 i) b ≤ 1)
    (hri_ab : ¬ (colorClass M c0 i).Reachable a b)
    (hdj_x : d (colorClass M c0 j) x ≤ 1)
    (hdj_y : d (colorClass M c0 j) y ≤ 1)
    (hdj_a : d (colorClass M c0 j) a ≤ 1)
    (hdj_b : d (colorClass M c0 j) b ≤ 1)
    (hrj_xy : ¬ (colorClass M c0 j).Reachable x y)
    (hrj_xb : ¬ (colorClass M c0 j).Reachable x b)
    (hrj_yb : ¬ (colorClass M c0 j).Reachable y b)
    (hrj_ya : ¬ (colorClass M c0 j).Reachable y a) :
    ∃ f : Sym2 (Fin n) → Fin 2, IsLinearColoring G f := by
  -- Step 1: add edge x a of color i
  let M1 := M ⊔ edge x a
  let c1 := Function.update c0 s(x, a) i
  have hc1 : IsLinearColoring M1 c1 :=
    extend hM hno_xa (by omega) (by omega) (not_reachable_of_d_zero hxa hdi_x)
  have h1i : colorClass M1 c1 i = colorClass M c0 i ⊔ edge x a := by
    simp [M1, c1, paint_update M c0 hno_xa]
  have h1j : colorClass M1 c1 j = colorClass M c0 j := by
    simp [M1, c1, paint_update M c0 hno_xa, hij.symm]
  -- Step 2: add edge x y of color i
  let M2 := M1 ⊔ edge x y
  let c2 := Function.update c1 s(x, y) i
  have f2 : ¬ M1.Adj x y := by
    simp only [M1, sup_adj, edge_adj]; grind
  have hc2 : IsLinearColoring M2 c2 := by
    refine extend hc1 f2 ?_ ?_ ?_
    · rw [h1i, d_one _ hxa (fun h => hno_xa (paint_adj.mp h).1)]; omega
    · rw [h1i, off_edge _ hxy.symm hya]; omega
    · rw [h1i]
      exact not_reachable_sup_edge (not_reachable_of_d_zero hxy hdi_x)
        (fun h => not_reachable_of_d_zero hya hdi_y h.2.symm)
        (fun h => not_reachable_of_d_zero hxy.symm hdi_y h.2.symm)
  have h2i : colorClass M2 c2 i = colorClass M1 c1 i ⊔ edge x y := by
    simp [M2, c2, paint_update M1 c1 f2]
  have h2j : colorClass M2 c2 j = colorClass M c0 j := by
    simp [M2, c2, paint_update M1 c1 f2, hij.symm, h1j]
  -- Step 3: add edge y b of color i
  let M3 := M2 ⊔ edge y b
  let c3 := Function.update c2 s(y, b) i
  have f3 : ¬ M2.Adj y b := by
    simp only [M2, M1, sup_adj, edge_adj]; grind
  have h1i_not_xb : ¬ (colorClass M1 c1 i).Reachable x b := by
    rw [h1i]
    exact not_reachable_sup_edge (not_reachable_of_d_zero hxb hdi_x)
      (fun h => hri_ab h.2)
      (fun h => not_reachable_of_d_zero hxb hdi_x h.2)
  have h1i_not_yb : ¬ (colorClass M1 c1 i).Reachable y b := by
    rw [h1i]
    exact not_reachable_sup_edge (not_reachable_of_d_zero hyb hdi_y)
      (fun h => not_reachable_of_d_zero hxy.symm hdi_y h.1)
      (fun h => not_reachable_of_d_zero hya hdi_y h.1)
  have hc3 : IsLinearColoring M3 c3 := by
    refine extend hc2 f3 ?_ ?_ ?_
    · rw [h2i, d_two _ hxy (fun h => f2 (paint_adj.mp h).1), h1i, off_edge _ hxy.symm hya]; omega
    · rw [h2i, off_edge _ hxb.symm hyb.symm, h1i, off_edge _ hxb.symm hab.symm]; omega
    · rw [h2i]
      exact not_reachable_sup_edge h1i_not_yb
        (fun h => h1i_not_yb h.2) (fun h => h1i_not_xb h.2)
  have h3j : colorClass M3 c3 j = colorClass M c0 j := by
    simp [M3, c3, paint_update M2 c2 f3, hij.symm, h2j]
  -- Step 4: add edge x b of color j
  let M4 := M3 ⊔ edge x b
  let c4 := Function.update c3 s(x, b) j
  have f4 : ¬ M3.Adj x b := by
    simp only [M3, M2, M1, sup_adj, edge_adj]; grind
  have hc4 : IsLinearColoring M4 c4 := by
    refine extend hc3 f4 ?_ ?_ ?_
    · rw [h3j]; omega
    · rw [h3j]; omega
    · rw [h3j]; exact hrj_xb
  have h4j : colorClass M4 c4 j = colorClass M c0 j ⊔ edge x b := by
    simp [M4, c4, paint_update M3 c3 f4, h3j]
  -- Step 5: add edge y a of color j
  let M5 := M4 ⊔ edge y a
  let c5 := Function.update c4 s(y, a) j
  have f5 : ¬ M4.Adj y a := by
    simp only [M4, M3, M2, M1, sup_adj, edge_adj]; grind
  have hc5 : IsLinearColoring M5 c5 := by
    refine extend hc4 f5 ?_ ?_ ?_
    · rw [h4j, off_edge _ hxy.symm hyb]; omega
    · rw [h4j, off_edge _ hxa.symm hab]; omega
    · rw [h4j]
      exact not_reachable_sup_edge hrj_ya
        (fun h => hrj_xy h.1.symm)
        (fun h => hrj_yb h.1)
  exact ⟨c5, hG.symm ▸ hc5⟩

private lemma case2_sub1 {G K K' M : SimpleGraph (Fin n)}
    {c c0 : Sym2 (Fin n) → Fin 2} {x y a b : Fin n}
    (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hc : IsLinearColoring K c) (hK'_le : K' ≤ K)
    (hKeq : K = K' ⊔ edge x a ⊔ edge a b ⊔ edge x b)
    (hG_eq : G = M ⊔ edge y a ⊔ edge x a ⊔ edge x b ⊔ edge x y ⊔ edge y b)
    (hM_lc : IsLinearColoring M c0) (hM_dx : d M x ≤ 1) (hM_dy : d M y ≤ 1)
    (hM_deg_other : ∀ (k : Fin 2) (v : Fin n), v ≠ x → v ≠ y →
      d (colorClass M c0 k) v = d (colorClass K' c k) v)
    (hM_deg_xy : ∀ k : Fin 2,
      d (colorClass M c0 k) x + d (colorClass M c0 k) y = d (colorClass K' c k) x)
    (hM_reach_x : ∀ (k : Fin 2) {v : Fin n}, v ≠ y →
      (colorClass M c0 k).Reachable x v → (colorClass K' c k).Reachable x v)
    (hM_reach_y : ∀ (k : Fin 2) {v : Fin n}, v ≠ y →
      (colorClass M c0 k).Reachable y v → (colorClass K' c k).Reachable x v)
    (hf1 : ¬ K'.Adj x a) (hf_ab : ¬ K'.Adj a b) (hf_xb : ¬ K'.Adj x b)
    (hno_ya : ¬ M.Adj y a) (hno_xa : ¬ M.Adj x a) (hno_xb : ¬ M.Adj x b)
    (hno_xy : ¬ M.Adj x y) (hno_yb : ¬ M.Adj y b)
    (heq1 : c s(x, a) = c s(a, b)) (hne2 : c s(x, a) ≠ c s(x, b)) :
    ∃ f : Sym2 (Fin n) → Fin 2, IsLinearColoring G f := by
  let i := c s(x, a)
  let j := c s(x, b)
  have hij : i ≠ j := hne2
  have hf2 : ¬ (K' ⊔ edge x a).Adj a b := by
    simp only [sup_adj, edge_adj]; grind
  have hf3 : ¬ (K' ⊔ edge x a ⊔ edge a b).Adj x b := by
    simp only [sup_adj, edge_adj]; grind
  have hKi : colorClass K c i = colorClass K' c i ⊔ edge x a ⊔ edge a b := by
    rw [hKeq, colorClass_sup_edge hf3, if_neg hij.symm,
        colorClass_sup_edge hf2, if_pos heq1.symm,
        colorClass_sup_edge hf1, if_pos rfl]
  have hKj : colorClass K c j = colorClass K' c j ⊔ edge x b := by
    rw [hKeq, colorClass_sup_edge hf3, if_pos rfl,
        colorClass_sup_edge hf2, if_neg (heq1 ▸ hij),
        colorClass_sup_edge hf1, if_neg hij]
  have hno1 : ¬ (colorClass K' c i).Adj x a := fun h => hf1 (paint_adj.mp h).1
  have hno_ab : ¬ (colorClass K' c i).Adj a b := fun h => hf_ab (paint_adj.mp h).1
  have hno2 : ¬ (colorClass K' c i ⊔ edge x a).Adj a b := by
    simp only [sup_adj, edge_adj]; grind
  have hno3 : ¬ (colorClass K' c j).Adj x b := fun h => hf_xb (paint_adj.mp h).1
  have hdK'i_x : d (colorClass K' c i) x ≤ 1 := by
    have h2 := (hc i).2 x; change d (colorClass K c i) x ≤ 2 at h2
    rw [hKi, off_edge _ hxa hxb, d_one _ hxa hno1] at h2; omega
  have hdK'i_a : d (colorClass K' c i) a = 0 := by
    have h2 := (hc i).2 a; change d (colorClass K c i) a ≤ 2 at h2
    rw [hKi, d_one _ hab hno2, d_two _ hxa hno1] at h2; omega
  have hdK'i_b : d (colorClass K' c i) b ≤ 1 := by
    have h2 := (hc i).2 b; change d (colorClass K c i) b ≤ 2 at h2
    rw [hKi, d_two _ hab hno2, off_edge _ hxb.symm hab.symm] at h2; omega
  have hdK'j_x : d (colorClass K' c j) x ≤ 1 := by
    have h2 := (hc j).2 x; change d (colorClass K c j) x ≤ 2 at h2
    rw [hKj, d_one _ hxb hno3] at h2; omega
  have hdK'j_b : d (colorClass K' c j) b ≤ 1 := by
    have h2 := (hc j).2 b; change d (colorClass K c j) b ≤ 2 at h2
    rw [hKj, d_two _ hxb hno3] at h2; omega
  have hsubi : colorClass K' c i ≤ colorClass K c i := fun _ _ h =>
    paint_adj.mpr ⟨hK'_le (paint_adj.mp h).1, (paint_adj.mp h).2⟩
  have hsubj : colorClass K' c j ≤ colorClass K c j := fun _ _ h =>
    paint_adj.mpr ⟨hK'_le (paint_adj.mp h).1, (paint_adj.mp h).2⟩
  have hnrK'i : ¬ (colorClass K' c i).Reachable x b :=
    no_reach_two hsubi (hc i).1 (by rw [hKi]; simp [edge_adj, hxa])
      (by rw [hKi]; simp [edge_adj, hab]) hxb hdK'i_a
  have hnrK'j : ¬ (colorClass K' c j).Reachable x b :=
    no_reach_one hsubj (hc j).1 (by rw [hKj]; simp [edge_adj, hxb]) hno3
  have hdi_a : d (colorClass M c0 i) a = 0 := by rw [hM_deg_other i a hxa.symm hya.symm, hdK'i_a]
  have hdi_b : d (colorClass M c0 i) b ≤ 1 := by rw [hM_deg_other i b hxb.symm hyb.symm]; exact hdK'i_b
  have hdj_b : d (colorClass M c0 j) b ≤ 1 := by rw [hM_deg_other j b hxb.symm hyb.symm]; exact hdK'j_b
  have hsum_i : d (colorClass M c0 i) x + d (colorClass M c0 i) y ≤ 1 := by rw [hM_deg_xy i]; exact hdK'i_x
  have hsum_j : d (colorClass M c0 j) x + d (colorClass M c0 j) y ≤ 1 := by rw [hM_deg_xy j]; exact hdK'j_x
  have hsum_x : d (colorClass M c0 i) x + d (colorClass M c0 j) x ≤ 1 := by
    rw [split_d_ij M c0 hij x]; exact hM_dx
  have hsum_y : d (colorClass M c0 i) y + d (colorClass M c0 j) y ≤ 1 := by
    rw [split_d_ij M c0 hij y]; exact hM_dy
  have hri_xb : ¬ (colorClass M c0 i).Reachable x b := fun r => hnrK'i (hM_reach_x i hyb.symm r)
  have hri_yb : ¬ (colorClass M c0 i).Reachable y b := fun r => hnrK'i (hM_reach_y i hyb.symm r)
  have hrj_xb : ¬ (colorClass M c0 j).Reachable x b := fun r => hnrK'j (hM_reach_x j hyb.symm r)
  have hrj_yb : ¬ (colorClass M c0 j).Reachable y b := fun r => hnrK'j (hM_reach_y j hyb.symm r)
  have hG2 : G = M ⊔ edge x a ⊔ edge y a ⊔ edge y b ⊔ edge y x ⊔ edge x b := by
    rw [hG_eq, edge_comm y x]; ac_rfl
  have hcase : (d (colorClass M c0 i) x = 0 ∧ d (colorClass M c0 j) y = 0) ∨
      (d (colorClass M c0 i) y = 0 ∧ d (colorClass M c0 j) x = 0) := by omega
  rcases hcase with ⟨hix0, hjy0⟩ | ⟨hiy0, hjx0⟩
  · exact case2_sub1_oriented hij hxy hxa hxb hya hyb hab hM_lc hG_eq
      hno_ya hno_xa hno_xb hno_xy hno_yb
      hdi_a hix0 (by omega) hdi_b hri_yb (by omega) hjy0 hdj_b hrj_xb
  · exact case2_sub1_oriented hij hxy.symm hya hyb hxa hxb hab hM_lc hG2
      hno_xa hno_ya hno_yb (fun h => hno_xy h.symm) hno_xb
      hdi_a hiy0 (by omega) hdi_b hri_xb (by omega) hjx0 hdj_b hrj_yb

private lemma case2_sub2 {G K K' M : SimpleGraph (Fin n)}
    {c c0 : Sym2 (Fin n) → Fin 2} {x y a b : Fin n}
    (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hc : IsLinearColoring K c) (hK'_le : K' ≤ K)
    (hKeq : K = K' ⊔ edge x a ⊔ edge x b ⊔ edge a b)
    (hG_eq : G = M ⊔ edge x a ⊔ edge x b ⊔ edge y a ⊔ edge y b ⊔ edge x y)
    (hM_lc : IsLinearColoring M c0) (hM_dx : d M x ≤ 1) (hM_dy : d M y ≤ 1)
    (hM_deg_other : ∀ (k : Fin 2) (v : Fin n), v ≠ x → v ≠ y →
      d (colorClass M c0 k) v = d (colorClass K' c k) v)
    (hM_deg_xy : ∀ k : Fin 2,
      d (colorClass M c0 k) x + d (colorClass M c0 k) y = d (colorClass K' c k) x)
    (hM_reach_x : ∀ (k : Fin 2) {v : Fin n}, v ≠ y →
      (colorClass M c0 k).Reachable x v → (colorClass K' c k).Reachable x v)
    (hM_reach_y : ∀ (k : Fin 2) {v : Fin n}, v ≠ y →
      (colorClass M c0 k).Reachable y v → (colorClass K' c k).Reachable x v)
    (hM_reach_oo : ∀ (k : Fin 2) {u v : Fin n}, u ≠ y → v ≠ y →
      (colorClass M c0 k).Reachable u v → (colorClass K' c k).Reachable u v)
    (hM_not_xy : ∀ k : Fin 2, ¬ (colorClass M c0 k).Reachable x y)
    (hf1 : ¬ K'.Adj x a) (hf_xb : ¬ K'.Adj x b) (hf_ab : ¬ K'.Adj a b)
    (hno_xa : ¬ M.Adj x a) (hno_xb : ¬ M.Adj x b) (hno_ya : ¬ M.Adj y a)
    (hno_yb : ¬ M.Adj y b) (hno_xy : ¬ M.Adj x y)
    (h1 : c s(x, a) ≠ c s(a, b)) (h2 : c s(x, b) ≠ c s(b, a)) :
    ∃ f : Sym2 (Fin n) → Fin 2, IsLinearColoring G f := by
  let i := c s(x, a)
  let j := c s(a, b)
  have hij : i ≠ j := h1
  have hxb_eq : c s(x, b) = i := by
    have hxb_ne_j : c s(x, b) ≠ j := fun h => h2 (h.trans (congrArg c Sym2.eq_swap))
    have : ∀ p q r : Fin 2, p ≠ r → q ≠ r → q = p := by decide
    exact this i (c s(x, b)) j hij hxb_ne_j
  have hf2 : ¬ (K' ⊔ edge x a).Adj x b := by
    simp only [sup_adj, edge_adj]; grind
  have hf3 : ¬ (K' ⊔ edge x a ⊔ edge x b).Adj a b := by
    simp only [sup_adj, edge_adj]; grind
  have hKi : colorClass K c i = colorClass K' c i ⊔ edge x a ⊔ edge x b := by
    rw [hKeq, colorClass_sup_edge hf3, if_neg hij.symm,
        colorClass_sup_edge hf2, if_pos hxb_eq,
        colorClass_sup_edge hf1, if_pos rfl]
  have hKj : colorClass K c j = colorClass K' c j ⊔ edge a b := by
    rw [hKeq, colorClass_sup_edge hf3, if_pos rfl,
        colorClass_sup_edge hf2, if_neg (hxb_eq ▸ hij),
        colorClass_sup_edge hf1, if_neg hij]
  have hno1 : ¬ (colorClass K' c i).Adj x a := fun h => hf1 (paint_adj.mp h).1
  have hno_xb' : ¬ (colorClass K' c i).Adj x b := fun h => hf_xb (paint_adj.mp h).1
  have hno2 : ¬ (colorClass K' c i ⊔ edge x a).Adj x b := by
    simp only [sup_adj, edge_adj]; grind
  have hno3 : ¬ (colorClass K' c j).Adj a b := fun h => hf_ab (paint_adj.mp h).1
  have hdK'i_x : d (colorClass K' c i) x = 0 := by
    have h2' := (hc i).2 x; change d (colorClass K c i) x ≤ 2 at h2'
    rw [hKi, d_one _ hxb hno2, d_one _ hxa hno1] at h2'; omega
  have hdK'i_a : d (colorClass K' c i) a ≤ 1 := by
    have h2' := (hc i).2 a; change d (colorClass K c i) a ≤ 2 at h2'
    rw [hKi, off_edge _ hxa.symm hab, d_two _ hxa hno1] at h2'; omega
  have hdK'i_b : d (colorClass K' c i) b ≤ 1 := by
    have h2' := (hc i).2 b; change d (colorClass K c i) b ≤ 2 at h2'
    rw [hKi, d_two _ hxb hno2, off_edge _ hxb.symm hab.symm] at h2'; omega
  have hdK'j_a : d (colorClass K' c j) a ≤ 1 := by
    have h2' := (hc j).2 a; change d (colorClass K c j) a ≤ 2 at h2'
    rw [hKj, d_one _ hab hno3] at h2'; omega
  have hdK'j_b : d (colorClass K' c j) b ≤ 1 := by
    have h2' := (hc j).2 b; change d (colorClass K c j) b ≤ 2 at h2'
    rw [hKj, d_two _ hab hno3] at h2'; omega
  have hsubi : colorClass K' c i ≤ colorClass K c i := fun _ _ h =>
    paint_adj.mpr ⟨hK'_le (paint_adj.mp h).1, (paint_adj.mp h).2⟩
  have hsubj : colorClass K' c j ≤ colorClass K c j := fun _ _ h =>
    paint_adj.mpr ⟨hK'_le (paint_adj.mp h).1, (paint_adj.mp h).2⟩
  have hnrK'i_ab : ¬ (colorClass K' c i).Reachable a b :=
    no_reach_two hsubi (hc i).1 (by rw [hKi]; simp [edge_adj, hxa.symm])
      (by rw [hKi]; simp [edge_adj, hxb]) hab hdK'i_x
  have hnrK'j_ab : ¬ (colorClass K' c j).Reachable a b :=
    no_reach_one hsubj (hc j).1 (by rw [hKj]; simp [edge_adj, hab]) hno3
  have hdi_x : d (colorClass M c0 i) x = 0 := by have := hM_deg_xy i; omega
  have hdi_y : d (colorClass M c0 i) y = 0 := by have := hM_deg_xy i; omega
  have hdi_a : d (colorClass M c0 i) a ≤ 1 := by rw [hM_deg_other i a hxa.symm hya.symm]; exact hdK'i_a
  have hdi_b : d (colorClass M c0 i) b ≤ 1 := by rw [hM_deg_other i b hxb.symm hyb.symm]; exact hdK'i_b
  have hdj_x : d (colorClass M c0 j) x ≤ 1 := (d_mono (colorClass_le M c0 j) x).trans hM_dx
  have hdj_y : d (colorClass M c0 j) y ≤ 1 := (d_mono (colorClass_le M c0 j) y).trans hM_dy
  have hdj_a : d (colorClass M c0 j) a ≤ 1 := by rw [hM_deg_other j a hxa.symm hya.symm]; exact hdK'j_a
  have hdj_b : d (colorClass M c0 j) b ≤ 1 := by rw [hM_deg_other j b hxb.symm hyb.symm]; exact hdK'j_b
  have hri_ab : ¬ (colorClass M c0 i).Reachable a b := fun r =>
    hnrK'i_ab (hM_reach_oo i hya.symm hyb.symm r)
  have hG_ab1 : G = M ⊔ edge x a ⊔ edge x y ⊔ edge y b ⊔ edge x b ⊔ edge y a := by
    rw [hG_eq]; ac_rfl
  have hG_ab2 : G = M ⊔ edge y a ⊔ edge y x ⊔ edge x b ⊔ edge y b ⊔ edge x a := by
    rw [hG_eq, edge_comm y x]; ac_rfl
  have hG_ba1 : G = M ⊔ edge x b ⊔ edge x y ⊔ edge y a ⊔ edge x a ⊔ edge y b := by
    rw [hG_eq]; ac_rfl
  have hG_ba2 : G = M ⊔ edge y b ⊔ edge y x ⊔ edge x a ⊔ edge y a ⊔ edge x b := by
    rw [hG_eq, edge_comm y x]; ac_rfl
  by_cases hrb : (colorClass K' c j).Reachable x b
  · have hra : ¬ (colorClass K' c j).Reachable x a := fun h => hnrK'j_ab (h.symm.trans hrb)
    have hrj_xa : ¬ (colorClass M c0 j).Reachable x a := fun r => hra (hM_reach_x j hya.symm r)
    have hrj_ya : ¬ (colorClass M c0 j).Reachable y a := fun r => hra (hM_reach_y j hya.symm r)
    by_cases hyb_r : (colorClass M c0 j).Reachable y b
    · have hxb_nr : ¬ (colorClass M c0 j).Reachable x b := fun h => hM_not_xy j (h.trans hyb_r.symm)
      exact case2_sub2_oriented hij hxy.symm hyb hya hxb hxa hab.symm hM_lc hG_ba2
        hno_yb (fun h => hno_xy h.symm) hno_xa hno_ya hno_xb
        hdi_y hdi_x hdi_b hdi_a (fun r => hri_ab r.symm) hdj_y hdj_x hdj_b hdj_a
        (fun r => hM_not_xy j r.symm) hrj_ya hrj_xa hxb_nr
    · exact case2_sub2_oriented hij hxy hxb hxa hyb hya hab.symm hM_lc hG_ba1
        hno_xb hno_xy hno_ya hno_xa hno_yb
        hdi_x hdi_y hdi_b hdi_a (fun r => hri_ab r.symm) hdj_x hdj_y hdj_b hdj_a
        (hM_not_xy j) hrj_xa hrj_ya hyb_r
  · have hrj_xb : ¬ (colorClass M c0 j).Reachable x b := fun r => hrb (hM_reach_x j hyb.symm r)
    have hrj_yb : ¬ (colorClass M c0 j).Reachable y b := fun r => hrb (hM_reach_y j hyb.symm r)
    by_cases hya_r : (colorClass M c0 j).Reachable y a
    · have hxa_nr : ¬ (colorClass M c0 j).Reachable x a := fun h => hM_not_xy j (h.trans hya_r.symm)
      exact case2_sub2_oriented hij hxy.symm hya hyb hxa hxb hab hM_lc hG_ab2
        hno_ya (fun h => hno_xy h.symm) hno_xb hno_yb hno_xa
        hdi_y hdi_x hdi_a hdi_b hri_ab hdj_y hdj_x hdj_a hdj_b
        (fun r => hM_not_xy j r.symm) hrj_yb hrj_xb hxa_nr
    · exact case2_sub2_oriented hij hxy hxa hxb hya hyb hab hM_lc hG_ab1
        hno_xa hno_xy hno_yb hno_xb hno_ya
        hdi_x hdi_y hdi_a hdi_b hri_ab hdj_x hdj_y hdj_a hdj_b
        (hM_not_xy j) hrj_xb hrj_yb hya_r

private lemma case2 {G K : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {x y : Fin n} {A T : Finset (Fin n)}
    (hd : IsDegenerate G 2) (hmax : G.maxDegree ≤ 4) (hxy : G.Adj x y)
    (hA : ∀ z, z ∈ A ↔ G.Adj x z ∧ G.Adj y z) (hA2 : A.card = 2)
    (hT : T = insert x A)
    (hK : ∀ u v, K.Adj u v ↔ u ≠ v ∧ u ≠ y ∧ v ≠ y ∧
      ((u ≠ x ∧ v ≠ x ∧ G.Adj u v) ∨ (u ∈ T ∧ v ∈ T) ∨
       (u = x ∧ x ∈ T ∧ (G.Adj x v ∨ G.Adj y v)) ∨
       (v = x ∧ x ∈ T ∧ (G.Adj x u ∨ G.Adj y u))))
    {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring K c) :
    ∃ f : Sym2 (Fin n) → Fin 2, IsLinearColoring G f := by
  obtain ⟨a, b, hab, hAeq⟩ := card_eq_two.mp hA2
  have hxa : G.Adj x a := ((hA a).mp (by simp [hAeq])).1
  have hya : G.Adj y a := ((hA a).mp (by simp [hAeq])).2
  have hxb : G.Adj x b := ((hA b).mp (by simp [hAeq])).1
  have hyb : G.Adj y b := ((hA b).mp (by simp [hAeq])).2
  have hnab : ¬ G.Adj a b := fun h => no_k4_of_isDegenerate hd hxy hxa hxb hya hyb h
  have hTeq : T = {x, a, b} := by rw [hT, hAeq]
  have hxT : x ∈ T := by rw [hTeq]; simp
  let S : Finset (Fin n) := {x, y, a, b}
  let K' : SimpleGraph (Fin n) :=
    { Adj := fun u v => K.Adj u v ∧ ¬ (u ∈ T ∧ v ∈ T)
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun ht => h.2 ⟨ht.2, ht.1⟩⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let M : SimpleGraph (Fin n) :=
    { Adj := fun u v => G.Adj u v ∧ ¬ (u ∈ S ∧ v ∈ S)
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun hs => h.2 ⟨hs.2, hs.1⟩⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hK'_le : K' ≤ K := fun _ _ h => h.1
  have hK'c : IsLinearColoring K' c := restrict hK'_le hc
  have hK'y : ∀ v, ¬ K'.Adj y v := fun v h => ((hK y v).mp h.1).2.1 rfl
  -- Projection π sends y to x and fixes all other vertices
  let π : Fin n → Fin n := fun v => if v = y then x else v
  let c0 : Sym2 (Fin n) → Fin 2 := fun e => c (Sym2.map π e)
  have hπ_map : ∀ u v, M.Adj u v → K'.Adj (π u) (π v) := by
    intro u v ⟨hGuv, hnotS⟩
    have hnot_both_xy : ¬ (u ∈ ({x, y} : Finset (Fin n)) ∧ v ∈ ({x, y} : Finset (Fin n))) := by
      rintro ⟨hu, hv⟩
      exact hnotS ⟨by simp only [S, mem_insert, mem_singleton] at hu ⊢; grind,
                   by simp only [S, mem_insert, mem_singleton] at hv ⊢; grind⟩
    by_cases huy : u = y
    · subst u
      have hvy : v ≠ y := hGuv.ne.symm
      have hvx : v ≠ x := fun h => hnot_both_xy ⟨by simp, by simp [h]⟩
      have hva : v ≠ a := fun h => hnotS ⟨by simp [S], by simp [S, h]⟩
      have hvb : v ≠ b := fun h => hnotS ⟨by simp [S], by simp [S, h]⟩
      have hvT : v ∉ T := by simp [hTeq, hvx, hva, hvb]
      simp only [π, ite_true, if_neg hvy]
      refine ⟨(hK x v).mpr ⟨hvx.symm, hxy.ne, hvy, Or.inr (Or.inr (Or.inl ⟨rfl, hxT, Or.inr hGuv⟩))⟩,
        fun ht => hvT ht.2⟩
    by_cases hvy : v = y
    · subst v
      have hux : u ≠ x := fun h => hnot_both_xy ⟨by simp [h], by simp⟩
      have hua : u ≠ a := fun h => hnotS ⟨by simp [S, h], by simp [S]⟩
      have hub : u ≠ b := fun h => hnotS ⟨by simp [S, h], by simp [S]⟩
      have huT : u ∉ T := by simp [hTeq, hux, hua, hub]
      simp only [π, if_neg huy, ite_true]
      refine ⟨(hK u x).mpr ⟨hux, huy, hxy.ne, Or.inr (Or.inr (Or.inr ⟨rfl, hxT, Or.inr hGuv.symm⟩))⟩,
        fun ht => huT ht.1⟩
    · simp only [π, if_neg huy, if_neg hvy]
      have hnotT : ¬ (u ∈ T ∧ v ∈ T) := by
        rintro ⟨hu, hv⟩
        exact hnotS ⟨by simp only [hTeq, S, mem_insert, mem_singleton] at hu ⊢; grind,
                     by simp only [hTeq, S, mem_insert, mem_singleton] at hv ⊢; grind⟩
      refine ⟨(hK u v).mpr ⟨hGuv.ne, huy, hvy, ?_⟩, hnotT⟩
      by_cases hux : u = x
      · subst u; exact Or.inr (Or.inr (Or.inl ⟨rfl, hxT, Or.inl hGuv⟩))
      by_cases hvx : v = x
      · subst v; exact Or.inr (Or.inr (Or.inr ⟨rfl, hxT, Or.inl hGuv.symm⟩))
      exact Or.inl ⟨hux, hvx, hGuv⟩
  have hπ_edge_inj : ∀ {u1 v1 u2 v2 : Fin n},
      M.Adj u1 v1 → M.Adj u2 v2 →
      Sym2.map π s(u1, v1) = Sym2.map π s(u2, v2) → s(u1, v1) = s(u2, v2) := by
    intro u1 v1 u2 v2 h1 h2 hEq
    have hnotA : ∀ w, M.Adj x w → ¬ M.Adj y w := by
      intro w hxw hyw
      have hwA : w ∈ A := (hA w).mpr ⟨hxw.1, hyw.1⟩
      rw [hAeq] at hwA
      exact hxw.2 ⟨by simp [S], by simp only [S, mem_insert, mem_singleton] at hwA ⊢; grind⟩
    have hEq' : (π u1 = π u2 ∧ π v1 = π v2) ∨ (π u1 = π v2 ∧ π v1 = π u2) := by
      simpa [Sym2.eq_iff] using hEq
    have hfib : ∀ {p q : Fin n}, π p = π q → p = q ∨ (p = x ∧ q = y) ∨ (p = y ∧ q = x) := by
      intro p q hpq
      simp only [π] at hpq
      split_ifs at hpq with hp hq hq
      · exact Or.inl (hp.trans hq.symm)
      · exact Or.inr (Or.inr ⟨hp, hpq.symm⟩)
      · exact Or.inr (Or.inl ⟨hpq, hq⟩)
      · exact Or.inl hpq
    have check_pair : ∀ {a1 b1 a2 b2 : Fin n}, M.Adj a1 b1 → M.Adj a2 b2 →
        π a1 = π a2 → π b1 = π b2 → a1 = a2 ∧ b1 = b2 := by
      intro a1 b1 a2 b2 ha1 ha2 ha hb
      rcases hfib ha with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hfib hb with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact (hnotA a1 ha1.symm ha2.symm).elim
        · exact (hnotA a1 ha2.symm ha1.symm).elim
      · rcases hfib hb with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hnotA b1 ha1 ha2).elim
        · exact (ha1.1.ne rfl).elim
        · exact (ha1.2 ⟨by simp [S], by simp [S]⟩).elim
      · rcases hfib hb with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hnotA b1 ha2 ha1).elim
        · exact (ha1.2 ⟨by simp [S], by simp [S]⟩).elim
        · exact (ha1.1.ne rfl).elim
    rcases hEq' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨rfl, rfl⟩ := check_pair h1 h2 ha hb
      rfl
    · obtain ⟨rfl, rfl⟩ := check_pair h1 h2.symm ha hb
      exact Sym2.eq_swap
  let φ (k : Fin 2) : colorClass M c0 k →g colorClass K' c k :=
    { toFun := π
      map_rel' := fun {u v} h => by
        obtain ⟨hMuv, hc0⟩ := paint_adj.mp h
        exact paint_adj.mpr ⟨hπ_map u v hMuv, hc0⟩ }
  -- Map of a trail in colorClass M c0 k under φ k is a trail in colorClass K' c k
  have hmap_trail : ∀ (k : Fin 2) {u v : Fin n} (p : (colorClass M c0 k).Walk u v),
      p.IsTrail → (p.map (φ k)).IsTrail := by
    intro k u v p htr
    refine ⟨?_⟩
    rw [Walk.edges_map]
    refine List.Nodup.map_on ?_ htr.edges_nodup
    intro e1 he1 e2 he2 hmap
    induction e1 using Sym2.ind with
    | _ u1 v1 =>
      induction e2 using Sym2.ind with
      | _ u2 v2 =>
        exact hπ_edge_inj (paint_adj.mp (p.adj_of_mem_edges he1)).1
          (paint_adj.mp (p.adj_of_mem_edges he2)).1 hmap
  have hM_acyclic : ∀ k : Fin 2, (colorClass M c0 k).IsAcyclic := by
    intro k v p hp
    let q := p.map (φ k)
    have hqne : q ≠ .nil := by
      intro hnil
      have hlen := congrArg Walk.length hnil
      simp only [q, Walk.length_map, Walk.length_nil] at hlen
      cases p with
      | nil => exact hp.ne_nil rfl
      | cons _ _ => simp at hlen
    exact no_nonempty_closed_trail (hK'c k).1 q.length q rfl (hmap_trail k p hp.isTrail) hqne
  have hM_not_xy : ∀ k : Fin 2, ¬ (colorClass M c0 k).Reachable x y := by
    intro k ⟨p⟩
    let p' := p.toPath
    have hπx : π x = x := if_neg hxy.ne
    have hπy : π y = x := if_pos rfl
    let q0 : (colorClass K' c k).Walk (π x) (π y) := p'.val.map (φ k)
    let q : (colorClass K' c k).Walk x x := q0.copy hπx hπy
    have hqtr : q.IsTrail := by
      rw [Walk.isTrail_copy]
      exact hmap_trail k p'.val p'.property.isTrail
    have hqne : q ≠ .nil := by
      intro hnil
      have hlen := congrArg Walk.length hnil
      simp only [q, q0, Walk.length_copy, Walk.length_map, Walk.length_nil] at hlen
      have := Walk.eq_of_length_eq_zero hlen
      exact hxy.ne this
    exact no_nonempty_closed_trail (hK'c k).1 q.length q rfl hqtr hqne
  -- Degree relations between M and K'
  have hM_dx : d M x ≤ 1 := by
    let _ : DecidableRel M.Adj := Classical.decRel _
    unfold d
    rw [← degree_eq_ncard, ← card_neighborFinset_eq_degree]
    have hsub : M.neighborFinset x ⊆ G.neighborFinset x \ insert y A := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rw [mem_sdiff, mem_neighborFinset]
      refine ⟨hw.1, fun h => hw.2 ⟨by simp [S], ?_⟩⟩
      rcases mem_insert.mp h with rfl | hwA
      · simp [S]
      · rw [hAeq] at hwA; simp only [S, mem_insert, mem_singleton] at hwA ⊢; grind
    exact (card_le_card hsub).trans (spare_edges hmax hxy hA (by omega)).2
  have hM_dy : d M y ≤ 1 := by
    let _ : DecidableRel M.Adj := Classical.decRel _
    unfold d
    rw [← degree_eq_ncard, ← card_neighborFinset_eq_degree]
    have hyx : ∀ z, z ∈ A ↔ G.Adj y z ∧ G.Adj x z := fun z => (hA z).trans and_comm
    have hsub : M.neighborFinset y ⊆ G.neighborFinset y \ insert x A := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rw [mem_sdiff, mem_neighborFinset]
      refine ⟨hw.1, fun h => hw.2 ⟨by simp [S], ?_⟩⟩
      rcases mem_insert.mp h with rfl | hwA
      · simp [S]
      · rw [hAeq] at hwA; simp only [S, mem_insert, mem_singleton] at hwA ⊢; grind
    exact (card_le_card hsub).trans (spare_edges hmax hxy.symm hyx (by omega)).2
  have hM_deg_other : ∀ (k : Fin 2) (v : Fin n), v ≠ x → v ≠ y →
      d (colorClass M c0 k) v = d (colorClass K' c k) v := by
    intro k v hvx hvy
    have hbij : Set.BijOn π ((colorClass M c0 k).neighborSet v) ((colorClass K' c k).neighborSet v) := by
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        have h := (φ k).map_rel hw
        simpa [φ, π, if_neg hvy] using h
      · intro w1 hw1 w2 hw2 hEq
        have h1 : M.Adj v w1 := (paint_adj.mp hw1).1
        have h2 : M.Adj v w2 := (paint_adj.mp hw2).1
        have hs : Sym2.map π s(v, w1) = Sym2.map π s(v, w2) := by
          simp [hEq]
        have heq := hπ_edge_inj h1 h2 hs
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨_, h2'⟩
        · exact h
        · exact (h1.1.ne h2'.symm).elim
      · intro w hw
        obtain ⟨⟨hKvw, hnotT⟩, hcK⟩ := paint_adj.mp hw
        obtain ⟨hvw, _, hwy, hcases⟩ := (hK v w).mp hKvw
        by_cases hwx : w = x
        · subst w
          have hvnotT : v ∉ T := fun hvT => hnotT ⟨hvT, hxT⟩
          have hva : v ≠ a := fun h => hvnotT (by rw [hTeq]; simp [h])
          have hvb : v ≠ b := fun h => hvnotT (by rw [hTeq]; simp [h])
          have hvS : v ∉ S := by simp [S, hvx, hvy, hva, hvb]
          have hor : G.Adj x v ∨ G.Adj y v := by
            rcases hcases with ⟨_, hxx, _⟩ | ⟨hvT, _⟩ | ⟨hvx', _⟩ | ⟨_, _, h⟩
            · exact (hxx rfl).elim
            · exact (hvnotT hvT).elim
            · exact (hvx hvx').elim
            · exact h
          rcases hor with hGxv | hGyv
          · refine ⟨x, ?_, if_neg hxy.ne⟩
            refine paint_adj.mpr ⟨⟨hGxv.symm, fun h => hvS h.1⟩, ?_⟩
            simpa [c0, π, if_neg hvy, if_neg hxy.ne] using hcK
          · refine ⟨y, ?_, if_pos rfl⟩
            refine paint_adj.mpr ⟨⟨hGyv.symm, fun h => hvS h.1⟩, ?_⟩
            simpa [c0, π, if_neg hvy] using hcK
        · have hGvw : G.Adj v w := by
            rcases hcases with ⟨_, _, h⟩ | ⟨hvT, hwT⟩ | ⟨hvx', _⟩ | ⟨hwx', _⟩
            · exact h
            · exact (hnotT ⟨hvT, hwT⟩).elim
            · exact (hvx hvx').elim
            · exact (hwx hwx').elim
          have hnotS : ¬ (v ∈ S ∧ w ∈ S) := by
            rintro ⟨hvS, hwS⟩
            have hvT : v ∈ T := by simp only [S, hTeq, mem_insert, mem_singleton] at hvS ⊢; grind
            have hwT : w ∈ T := by simp only [S, hTeq, mem_insert, mem_singleton] at hwS ⊢; grind
            exact hnotT ⟨hvT, hwT⟩
          refine ⟨w, ?_, if_neg hwy⟩
          refine paint_adj.mpr ⟨⟨hGvw, hnotS⟩, ?_⟩
          simpa [c0, π, if_neg hvy, if_neg hwy] using hcK
    exact Set.ncard_congr (fun w _ => π w) (fun w hw => hbij.mapsTo hw)
      (fun w1 w2 hw1 hw2 h => hbij.injOn hw1 hw2 h)
      (fun w hw => by obtain ⟨a, ha, rfl⟩ := hbij.surjOn hw; exact ⟨a, ha, rfl⟩)
  have hM_deg_xy : ∀ k : Fin 2,
      d (colorClass M c0 k) x + d (colorClass M c0 k) y = d (colorClass K' c k) x := by
    intro k
    let A1 := (colorClass M c0 k).neighborSet x
    let A2 := (colorClass M c0 k).neighborSet y
    have hdj : Disjoint A1 A2 := by
      apply Set.disjoint_left.mpr
      intro w hw1 hw2
      have h1 := (paint_adj.mp hw1).1
      have h2 := (paint_adj.mp hw2).1
      have hwA : w ∈ A := (hA w).mpr ⟨h1.1, h2.1⟩
      rw [hAeq] at hwA
      exact h1.2 ⟨by simp [S], by simp only [S, mem_insert, mem_singleton] at hwA ⊢; grind⟩
    have hun : A1 ∪ A2 = (colorClass K' c k).neighborSet x := by
      ext w
      constructor
      · rintro (hw | hw)
        · have h := (φ k).map_rel hw
          have hwy : w ≠ y := fun he => (paint_adj.mp hw).1.2 ⟨by simp [S], by simp [S, he]⟩
          simpa [φ, π, if_neg hxy.ne, if_neg hwy] using h
        · have h := (φ k).map_rel hw
          have hwy : w ≠ y := (paint_adj.mp hw).1.1.ne.symm
          simpa [φ, π, if_neg hwy] using h
      · intro hw
        obtain ⟨⟨hKxw, hnotT⟩, hcK⟩ := paint_adj.mp hw
        obtain ⟨hxw, _, hwy, hcases⟩ := (hK x w).mp hKxw
        have hwT : w ∉ T := fun h => hnotT ⟨hxT, h⟩
        have hwa : w ≠ a := fun h => hwT (by rw [hTeq]; simp [h])
        have hwb : w ≠ b := fun h => hwT (by rw [hTeq]; simp [h])
        have hwS : w ∉ S := by simp [S, hxw.symm, hwy, hwa, hwb]
        have hor : G.Adj x w ∨ G.Adj y w := by
          rcases hcases with ⟨hxx, _⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨hwx, _⟩
          · exact (hxx rfl).elim
          · exact (hwT h).elim
          · exact h
          · exact (hxw hwx.symm).elim
        rcases hor with hGxw | hGyw
        · left
          refine paint_adj.mpr ⟨⟨hGxw, fun h => hwS h.2⟩, ?_⟩
          simpa [c0, π, if_neg hxy.ne, if_neg hwy] using hcK
        · right
          refine paint_adj.mpr ⟨⟨hGyw, fun h => hwS h.2⟩, ?_⟩
          simpa [c0, π, if_neg hwy] using hcK
    exact (Set.ncard_union_eq hdj).symm.trans (congrArg Set.ncard hun)
  have hM_lc : IsLinearColoring M c0 := by
    intro k
    refine ⟨hM_acyclic k, fun v => ?_⟩
    change d (colorClass M c0 k) v ≤ 2
    by_cases hvx : v = x
    · subst v; exact (d_mono (colorClass_le M c0 k) x).trans (hM_dx.trans (by decide))
    by_cases hvy : v = y
    · subst v; exact (d_mono (colorClass_le M c0 k) y).trans (hM_dy.trans (by decide))
    rw [hM_deg_other k v hvx hvy]
    exact (hK'c k).2 v
  have hM_reach : ∀ (k : Fin 2) {u v : Fin n},
      (colorClass M c0 k).Reachable u v → (colorClass K' c k).Reachable (π u) (π v) :=
    fun k _ _ r => r.map (φ k)
  -- Graph identities for K and G
  have hKeq : K = K' ⊔ edge x a ⊔ edge x b ⊔ edge a b := by
    ext p q
    simp only [sup_adj, edge_adj, K', hTeq, mem_insert, mem_singleton]
    constructor
    · intro hKpq
      by_cases hTpq : (p = x ∨ p = a ∨ p = b) ∧ (q = x ∨ q = a ∨ q = b)
      · grind [hKpq.ne]
      · exact Or.inl (Or.inl (Or.inl ⟨hKpq, hTpq⟩))
    · intro h
      rcases h with ((⟨hKpq, _⟩ | ⟨h1, hpq⟩) | ⟨h2, hpq⟩) | ⟨h3, hpq⟩
      · exact hKpq
      · rcases h1 with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · rw [hp, hq]; exact (hK x a).mpr ⟨hxa.ne, hxy.ne, hya.ne.symm, Or.inr (Or.inl ⟨by rw [hTeq]; simp, by rw [hTeq]; simp⟩)⟩
        · rw [hp, hq]; exact (hK a x).mpr ⟨hxa.ne.symm, hya.ne.symm, hxy.ne, Or.inr (Or.inl ⟨by rw [hTeq]; simp, by rw [hTeq]; simp⟩)⟩
      · rcases h2 with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · rw [hp, hq]; exact (hK x b).mpr ⟨hxb.ne, hxy.ne, hyb.ne.symm, Or.inr (Or.inl ⟨by rw [hTeq]; simp, by rw [hTeq]; simp⟩)⟩
        · rw [hp, hq]; exact (hK b x).mpr ⟨hxb.ne.symm, hyb.ne.symm, hxy.ne, Or.inr (Or.inl ⟨by rw [hTeq]; simp, by rw [hTeq]; simp⟩)⟩
      · rcases h3 with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · rw [hp, hq]; exact (hK a b).mpr ⟨hab, hya.ne.symm, hyb.ne.symm, Or.inr (Or.inl ⟨by rw [hTeq]; simp, by rw [hTeq]; simp⟩)⟩
        · rw [hp, hq]; exact (hK b a).mpr ⟨hab.symm, hyb.ne.symm, hya.ne.symm, Or.inr (Or.inl ⟨by rw [hTeq]; simp, by rw [hTeq]; simp⟩)⟩
  have hG_eq : G = M ⊔ edge x a ⊔ edge x b ⊔ edge y a ⊔ edge y b ⊔ edge x y := by
    ext p q
    simp only [sup_adj, edge_adj, M, S, mem_insert, mem_singleton]
    constructor
    · intro hGpq
      by_cases hSpq : (p = x ∨ p = y ∨ p = a ∨ p = b) ∧ (q = x ∨ q = y ∨ q = a ∨ q = b)
      · grind [hGpq.ne, hGpq.symm]
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hGpq, hSpq⟩))))
    · intro h
      rcases h with ((((⟨hGpq, _⟩ | ⟨h1, _⟩) | ⟨h2, _⟩) | ⟨h3, _⟩) | ⟨h4, _⟩) | ⟨h5, _⟩
      · exact hGpq
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxa; exact hxa.symm
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxb; exact hxb.symm
      · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hya; exact hya.symm
      · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hyb; exact hyb.symm
      · rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; exact hxy.symm
  -- Triangle edges in K are non-monochromatic
  have hKxa : K.Adj x a := by rw [hKeq]; simp [edge_adj, hxa.ne]
  have hKxb : K.Adj x b := by rw [hKeq]; simp [edge_adj, hxb.ne]
  have hKab : K.Adj a b := by rw [hKeq]; simp [edge_adj, hab]
  have hnm := triangle_nonmono hc hKxa hKab hKxb.symm
  have hM_reach_x : ∀ (k : Fin 2) {v : Fin n}, v ≠ y →
      (colorClass M c0 k).Reachable x v → (colorClass K' c k).Reachable x v := fun k v hvy r => by
    simpa [π, if_neg hxy.ne, if_neg hvy] using hM_reach k r
  have hM_reach_y : ∀ (k : Fin 2) {v : Fin n}, v ≠ y →
      (colorClass M c0 k).Reachable y v → (colorClass K' c k).Reachable x v := fun k v hvy r => by
    simpa [π, if_neg hvy] using hM_reach k r
  have hM_reach_oo : ∀ (k : Fin 2) {u v : Fin n}, u ≠ y → v ≠ y →
      (colorClass M c0 k).Reachable u v → (colorClass K' c k).Reachable u v := fun k u v huy hvy r => by
    simpa [π, if_neg huy, if_neg hvy] using hM_reach k r
  have hnoK'_xa : ¬ K'.Adj x a := fun h => h.2 ⟨hxT, by rw [hTeq]; simp⟩
  have hnoK'_xb : ¬ K'.Adj x b := fun h => h.2 ⟨hxT, by rw [hTeq]; simp⟩
  have hnoK'_ab : ¬ K'.Adj a b := fun h => h.2 ⟨by rw [hTeq]; simp, by rw [hTeq]; simp⟩
  have hnoM : ∀ u v, u ∈ S → v ∈ S → ¬ M.Adj u v := fun _ _ hu hv h => h.2 ⟨hu, hv⟩
  have hno_xa : ¬ M.Adj x a := hnoM x a (by simp [S]) (by simp [S])
  have hno_xb : ¬ M.Adj x b := hnoM x b (by simp [S]) (by simp [S])
  have hno_ya : ¬ M.Adj y a := hnoM y a (by simp [S]) (by simp [S])
  have hno_yb : ¬ M.Adj y b := hnoM y b (by simp [S]) (by simp [S])
  have hno_xy : ¬ M.Adj x y := hnoM x y (by simp [S]) (by simp [S])
  by_cases h1 : c s(x, a) = c s(a, b)
  · have h2 : c s(x, a) ≠ c s(x, b) := fun h =>
      hnm ⟨h1, h1.symm.trans (h.trans (congrArg c Sym2.eq_swap))⟩
    exact case2_sub1 hxy.ne hxa.ne hxb.ne hya.ne hyb.ne hab hc hK'_le
      (by rw [hKeq]; ac_rfl) (by rw [hG_eq]; ac_rfl)
      hM_lc hM_dx hM_dy hM_deg_other hM_deg_xy hM_reach_x hM_reach_y
      hnoK'_xa hnoK'_ab hnoK'_xb hno_ya hno_xa hno_xb hno_xy hno_yb h1 h2
  by_cases h2 : c s(x, b) = c s(b, a)
  · have h3 : c s(x, b) ≠ c s(x, a) := fun h =>
      h1 (h.symm.trans (h2.trans (congrArg c Sym2.eq_swap)))
    exact case2_sub1 hxy.ne hxb.ne hxa.ne hyb.ne hya.ne hab.symm hc hK'_le
      (by rw [hKeq, edge_comm b a]; ac_rfl) (by rw [hG_eq]; ac_rfl)
      hM_lc hM_dx hM_dy hM_deg_other hM_deg_xy hM_reach_x hM_reach_y
      hnoK'_xb (fun h => hnoK'_ab h.symm) hnoK'_xa hno_yb hno_xb hno_xa hno_xy hno_ya h2 h3
  · exact case2_sub2 hxy.ne hxa.ne hxb.ne hya.ne hyb.ne hab hc hK'_le hKeq hG_eq
      hM_lc hM_dx hM_dy hM_deg_other hM_deg_xy hM_reach_x hM_reach_y hM_reach_oo hM_not_xy
      hnoK'_xa hnoK'_xb hnoK'_ab hno_xa hno_xb hno_ya hno_yb hno_xy h1 h2


private theorem r3_h1 : OMA.R_arxiv_2007_06066_R3.H1 := by
  intro n G _ x y A T K hd hmax hxy hA h2 h3 hT hK ⟨c, hc⟩
  rcases show A.card = 2 ∨ A.card = 3 by omega with hA2 | hA3
  · rw [if_pos hA2] at hT
    exact case2 hd hmax hxy hA hA2 hT hK hc
  · rw [if_neg (by omega : A.card ≠ 2)] at hT
    exact case3 hd hmax hxy hA hA3 hT hK hc

end DiamondLift

open SimpleGraph OMA.S_arxiv_2007_06066
open OMA.R_arxiv_2007_06066_R3 (degree_eq_ncard)

variable {n : ℕ}

private lemma colorClass_le (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin 2) (i : Fin 2) :
    colorClass G c i ≤ G := by
  intro x y h
  rw [colorClass, fromEdgeSet_adj] at h
  exact h.1.1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2007.06066.R1.H2.R3.lean (via LTS Wiki)
private noncomputable abbrev d (G : SimpleGraph (Fin n)) (x : Fin n) := (G.neighborSet x).ncard

private abbrev Fits (G : SimpleGraph (Fin n)) := ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c

private lemma paint_adj {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} {i : Fin 2} {x y : Fin n} :
    (colorClass G c i).Adj x y ↔ G.Adj x y ∧ c s(x,y) = i := by
  rw [colorClass, fromEdgeSet_adj]
  exact ⟨And.left, fun h => ⟨h,h.1.ne⟩⟩

private lemma d_mono {G H : SimpleGraph (Fin n)} (sub : G ≤ H) (x : Fin n) : d G x ≤ d H x :=
  Set.ncard_le_ncard (show G.neighborSet x ⊆ H.neighborSet x from fun _ h => sub h)

private lemma split_d (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin 2) (v : Fin n) :
    d (colorClass G c 0) v + d (colorClass G c 1) v = d G v := by
  let A := (colorClass G c 0).neighborSet v
  let B := (colorClass G c 1).neighborSet v
  have dj : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro w hw hw'
    exact (by decide : (0 : Fin 2) ≠ 1) ((paint_adj.mp hw).2.symm.trans (paint_adj.mp hw').2)
  have un : A ∪ B = G.neighborSet v := by
    ext w
    change (colorClass G c 0).Adj v w ∨ (colorClass G c 1).Adj v w ↔ G.Adj v w
    rw [paint_adj, paint_adj, ← and_or_left]
    exact ⟨And.left, fun h => ⟨h,by omega⟩⟩
  exact (Set.ncard_union_eq dj).symm.trans (congrArg Set.ncard un)

private lemma d_pos {G : SimpleGraph (Fin n)} {x y : Fin n} (ne : x ≠ y) (r : G.Reachable x y) :
    0 < d G x := (Set.ncard_pos (Set.toFinite _)).mpr (r.nonempty_neighborSet_left ne)

private lemma adjacent {x y : Fin n} (ne : x ≠ y) : (edge x y).Adj x y :=
  (edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩, ne⟩

private lemma off_edge (G : SimpleGraph (Fin n)) {x y z : Fin n} (zx : z ≠ x) (zy : z ≠ y) :
    d (G ⊔ edge x y) z = d G z := by
  unfold d
  congr 1
  ext w
  simp [edge_adj, zx, zy]

private lemma d_one (G : SimpleGraph (Fin n)) {x y : Fin n} (ne : x ≠ y) (fresh : ¬ G.Adj x y) :
    d (G ⊔ edge x y) x = d G x + 1 := by
  have h : (G ⊔ edge x y).neighborSet x = insert y (G.neighborSet x) := by
    ext w
    simp [edge_adj, or_comm]
    grind
  unfold d
  rw [h, Set.ncard_insert_of_notMem (show y ∉ G.neighborSet x from fresh)]

private lemma d_two (G : SimpleGraph (Fin n)) {x y : Fin n} (ne : x ≠ y) (fresh : ¬ G.Adj x y) :
    d (G ⊔ edge x y) y = d G y + 1 := by
  rw [edge_comm]
  exact d_one G ne.symm (fun h => fresh h.symm)

private lemma paint_update {G : SimpleGraph (Fin n)} (c : Sym2 (Fin n) → Fin 2) {x y : Fin n} (fresh : ¬ G.Adj x y)
    (j i : Fin 2) :
    colorClass (G ⊔ edge x y) (Function.update c s(x,y) j) i =
      if i = j then colorClass G c i ⊔ edge x y else colorClass G c i := by
  ext p q
  have h : (edge x y).Adj p q ↔ s(p,q) = s(x,y) ∧ p ≠ q := by
    rw [edge_adj, Sym2.eq_iff]
  by_cases pair : s(p,q) = s(x,y)
  · have old : ¬ G.Adj p q := fun a =>
      fresh ((mem_edgeSet G).mp (pair ▸ (mem_edgeSet G).mpr a))
    by_cases e : i = j
    · simp [paint_adj, h, pair, old, e]
    · simp [paint_adj, h, pair, old, e, Ne.symm e]
  · by_cases e : i = j <;> simp [paint_adj, h, pair, e, Function.update_of_ne]

private lemma extend {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring G c)
    {x y : Fin n} (fresh : ¬ G.Adj x y) {i : Fin 2}
    (capx : d (colorClass G c i) x < 2) (capy : d (colorClass G c i) y < 2)
    (sep : ¬ (colorClass G c i).Reachable x y) :
    IsLinearColoring (G ⊔ edge x y) (Function.update c s(x,y) i) := by
  have ne : x ≠ y := by rintro rfl; exact sep .rfl
  have no : ¬ (colorClass G c i).Adj x y := fun h => fresh (paint_adj.mp h).1
  intro j
  rw [paint_update c fresh]
  split_ifs with h
  · subst j
    refine ⟨(hc i).1.sup_edge_of_not_reachable sep, fun v => ?_⟩
    change d _ v ≤ 2
    by_cases vx : v = x
    · rw [vx, d_one _ ne no]
      omega
    by_cases vy : v = y
    · rw [vy, d_two _ ne no]
      omega
    rw [off_edge _ vx vy]
    exact (hc i).2 v
  · exact hc j

/-- A path cannot cross a cut with no crossing edge. -/
private lemma keep_cut {G : SimpleGraph (Fin n)} (P : Fin n → Prop)
    (cl : ∀ {v w}, G.Adj v w → P v → P w) {a b : Fin n}
    (r : G.Reachable a b) (ha : P a) : P b := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => exact ha
  | cons h _ ih => exact ih (cl h ha)

private lemma keep_sep {G : SimpleGraph (Fin n)} {x y z : Fin n}
    (xy : ¬ G.Reachable x y) (xz : ¬ G.Reachable x z) :
    ¬ (G ⊔ edge y z).Reachable x y := by
  intro r
  apply xy
  refine keep_cut (G.Reachable x) ?_ r .rfl
  intro v w e h
  rcases (sup_adj ..).mp e with a|a
  · exact h.trans a.reachable
  · rcases ((edge_adj ..).mp a).1 with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (xy h).elim
    · exact (xz h).elim

private lemma arms {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring G c)
    {u x y : Fin n} (ux : u ≠ x) (uy : u ≠ y) (xy : x ≠ y)
    (fx : ¬ G.Adj u x) (fy : ¬ G.Adj u y)
    (hx : d G x ≤ 1) (hy : d G y ≤ 1)
    {i j : Fin 2} (iok : d (colorClass G c i) u < 2) (jok : d (colorClass G c j) u < 2)
    (both : i = j → d (colorClass G c i) u = 0 ∧ ¬ (colorClass G c i).Reachable x y)
    (r : ¬ (colorClass G c i).Reachable u x) (s : ¬ (colorClass G c j).Reachable u y) :
    Fits (G ⊔ edge u x ⊔ edge u y) := by
  have iy := (d_mono (colorClass_le G c j) y).trans hy
  have onex := (d_mono (colorClass_le G c i) x).trans hx
  have step := extend hc fx iok (by omega) r
  have fresh : ¬ (G ⊔ edge u x).Adj u y := by
    simp [edge_adj, fy, xy.symm, ux]
  refine ⟨_,extend step fresh (i := j) ?_ ?_ ?_⟩ <;> rw [paint_update c fx]
  · split_ifs with h
    · subst j
      have no : ¬ (colorClass G c i).Adj u x := fun h => fx (paint_adj.mp h).1
      rw [d_one _ ux no, (both rfl).1]
      decide
    · exact jok
  · split_ifs
    · rw [off_edge _ uy.symm xy.symm]
      omega
    · omega
  · split_ifs with h
    · subst j
      intro hr
      exact keep_sep (G := colorClass G c i) (x := y) (y := u) (z := x)
        (fun h => s h.symm) (fun h => (both rfl).2 h.symm) hr.symm
    · exact s
/-- Two leaves in distinct components of both colors can be joined to a
common pivot of degree at most two. -/
private lemma join_arms {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring G c)
    {u x y : Fin n} (ux : u ≠ x) (uy : u ≠ y) (xy : x ≠ y)
    (fx : ¬ G.Adj u x) (fy : ¬ G.Adj u y)
    (hu : d G u ≤ 2) (hx : d G x ≤ 1) (hy : d G y ≤ 1)
    (sep : ∀ i, ¬ (colorClass G c i).Reachable x y) :
    Fits (G ⊔ edge u x ⊔ edge u y) := by
  by_cases emp : ∃ i, d (colorClass G c i) u = 0
  · obtain ⟨i,hi⟩ := emp
    refine arms hc ux uy xy fx fy hx hy (i := i) (j := i)
      (by omega) (by omega) (fun _ => ⟨hi,sep i⟩) ?_ ?_
    · exact fun h => (d_pos ux h).ne' hi
    · exact fun h => (d_pos uy h).ne' hi
  have h0 : d (colorClass G c 0) u ≠ 0 := fun h => emp ⟨0,h⟩
  have h1 : d (colorClass G c 1) u ≠ 0 := fun h => emp ⟨1,h⟩
  have hsum := split_d G c u
  have ok0 : d (colorClass G c 0) u < 2 := by omega
  have ok1 : d (colorClass G c 1) u < 2 := by omega
  have bad0 (i : Fin 2) (hx : (colorClass G c i).Reachable u x)
      (hy : (colorClass G c i).Reachable u y) : False := sep i (hx.symm.trans hy)
  have bad1 (v : Fin n) (ne : u ≠ v) (s : d G v ≤ 1)
      (r : (colorClass G c 0).Reachable u v) (t : (colorClass G c 1).Reachable u v) :
      False := by
    have := split_d G c v
    have := d_pos ne.symm r.symm
    have := d_pos ne.symm t.symm
    omega
  by_cases h : ¬ (colorClass G c 0).Reachable u x ∧ ¬ (colorClass G c 1).Reachable u y
  · exact arms hc ux uy xy fx fy hx hy ok0 ok1 (by simp) h.1 h.2
  rw [sup_assoc, sup_comm (edge u x), ← sup_assoc]
  refine arms hc uy ux xy.symm fy fx hy hx ok0 ok1 (by simp) ?_ ?_
  · intro hy'
    exact h ⟨fun hx' => bad0 0 hx' hy', bad1 y uy hy hy'⟩
  · intro hx'
    exact h ⟨fun r => bad1 x ux hx r hx', bad0 1 hx'⟩
private lemma restrict {G H : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (le : G ≤ H) (hc : IsLinearColoring H c) :
    IsLinearColoring G c := by
  intro i
  have sub : colorClass G c i ≤ colorClass H c i := by
    intro x y ha
    rw [paint_adj] at ha ⊢
    exact ⟨le ha.1,ha.2⟩
  exact ⟨(hc i).1.anti sub, fun v => (d_mono sub v).trans ((hc i).2 v)⟩

/-- Move the endpoint x of the edge xb to an isolated vertex y. Any
monochromatic x-y path afterward would have closed a cycle beforehand. -/
private lemma unpin {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} {x y b : Fin n}
    (hc : IsLinearColoring (G ⊔ edge x b) c)
    (xb : x ≠ b) (yb : y ≠ b) (xy : x ≠ y)
    (fresh : ¬ G.Adj x b) (iso : d G y = 0) :
    ∃ c' : Sym2 (Fin n) → Fin 2, IsLinearColoring (G ⊔ edge y b) c' ∧
      ∀ i, ¬ (colorClass (G ⊔ edge y b) c' i).Reachable x y := by
  let j := c s(x,b)
  let H := colorClass G c j
  have he : colorClass (G ⊔ edge x b) c j = H ⊔ edge x b := by
    ext v w
    rw [paint_adj, sup_adj, sup_adj, paint_adj]
    have same (a : (edge x b).Adj v w) : c s(v,w) = j :=
      congrArg c (Sym2.eq_iff.mpr ((edge_adj ..).mp a).1)
    constructor
    · rintro ⟨e,eq⟩
      exact e.imp_left (fun h => ⟨h,eq⟩)
    · rintro (⟨h,eq⟩|h)
      · exact ⟨Or.inl h,eq⟩
      · exact ⟨Or.inr h,same h⟩
  have no : ¬ H.Adj x b := fun h => fresh (paint_adj.mp h).1
  have sep : ¬ H.Reachable x b := by
    have ac := (hc j).1
    rw [he] at ac
    intro r
    exact ((isAcyclic_sup_fromEdgeSet_iff.mp ac).2 r).elim xb no
  have cap : d H b < 2 := by
    have h : d (colorClass (G ⊔ edge x b) c j) b ≤ 2 := (hc j).2 b
    rw [he, d_two _ xb no] at h
    omega
  have gy : ¬ G.Adj y b := fun h => (d_pos yb h.reachable).ne' iso
  have dy (i : Fin 2) : d (colorClass G c i) y = 0 :=
    Nat.eq_zero_of_le_zero ((d_mono (colorClass_le G c i) y).trans iso.le)
  have rs (i : Fin 2) : ¬ (colorClass G c i).Reachable x y :=
    fun h => (d_pos xy.symm h.symm).ne' (dy i)
  have yr : ¬ (colorClass G c j).Reachable y b :=
    fun h => (d_pos yb h).ne' (dy j)
  refine ⟨_,extend (restrict le_sup_left hc) gy (i := j) (by rw [dy]; decide) cap yr, ?_⟩
  intro i
  rw [paint_update c gy]
  split_ifs with h
  · subst i
    exact keep_sep (rs j) sep
  · exact rs i
private lemma pop {G : SimpleGraph (Fin n)} {a b : Fin n} (ab : G.Adj a b) :
    ∃ H : SimpleGraph (Fin n), ¬ H.Adj a b ∧ H ⊔ edge a b = G := by
  refine ⟨G.deleteEdges {s(a,b)}, by simp [deleteEdges_adj], ?_⟩
  refine le_antisymm (sup_le (G.deleteEdges_le _) ((edge_le_iff (G := G)).mpr (Or.inr ab))) ?_
  intro v w e
  rw [sup_adj, deleteEdges_adj, Set.mem_singleton_iff, edge_adj]
  by_cases h : s(v,w) = s(a,b)
  · exact Or.inr ⟨Sym2.eq_iff.mp h,e.ne⟩
  · exact Or.inl ⟨e,h⟩

private lemma count_edge (G : SimpleGraph (Fin n)) {a b : Fin n} (ab : a ≠ b) (f : ¬ G.Adj a b) :
    (G ⊔ edge a b).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  rw [edgeSet_sup, edgeSet_edge_of_ne ab, Set.union_comm, Set.singleton_union]
  exact Set.ncard_insert_of_notMem (show s(a,b) ∉ G.edgeSet from fun h => f ((mem_edgeSet G).mp h))

private lemma deg_sub {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (sub : H ≤ G) (deg : IsDegenerate G 2) : IsDegenerate H 2 := by
  intro s ne
  obtain ⟨v,vs,hv⟩ := deg s ne
  refine ⟨v,vs,(Finset.card_le_card ?_).trans hv⟩
  intro w hw
  simp only [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1,sub hw.2⟩

private lemma deg_promote {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {x : Fin n} (deg : IsDegenerate G 2) (dx : d H x ≤ 2)
    (sub : ∀ {v w}, v ≠ x → w ≠ x → H.Adj v w → G.Adj v w) :
    IsDegenerate H 2 := by
  intro s ne
  by_cases hx : x ∈ s
  · refine ⟨x,hx,?_⟩
    have sub' : s.filter (H.Adj x) ⊆ H.neighborFinset x := by
      intro w hw
      exact (H.mem_neighborFinset x w).mpr (Finset.mem_filter.mp hw).2
    refine (Finset.card_le_card sub').trans ?_
    rw [card_neighborFinset_eq_degree,degree_eq_ncard]
    exact dx
  obtain ⟨v,vs,hv⟩ := deg s ne
  refine ⟨v,vs,(Finset.card_le_card ?_).trans hv⟩
  intro w hw
  simp only [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1,sub (fun h => hx (h ▸ vs)) (fun h => hx (h ▸ hw.1)) hw.2⟩

private abbrev Smaller (m : ℕ) :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.edgeSet.ncard < m → IsDegenerate G 2 → G.maxDegree ≤ 4 → Fits G

private lemma slide {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] {x y b : Fin n}
    (deg : IsDegenerate H 2) (hmax : ∀ w, d H w ≤ 4) (ih : Smaller (H.edgeSet.ncard + 2))
    (xy : x ≠ y) (hx : d H x = 1) (hy : d H y = 1)
    (yb : H.Adj y b) (xb : ¬ H.Adj x b) (ne : x ≠ b) :
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring H c ∧ ∀ i, ¬ (colorClass H c i).Reachable x y := by
  classical
  obtain ⟨K,f,eq⟩ := pop yb
  have hsub : K ≤ H := eq ▸ (show K ≤ K ⊔ edge y b from le_sup_left)
  have fresh : ¬ K.Adj x b := fun e => xb (hsub e)
  have iso : d K y = 0 := by
    rw [← eq, d_one _ yb.ne f] at hy
    omega
  have sm : d (K ⊔ edge x b) x ≤ 2 := by
    rw [d_one _ ne fresh]
    have := d_mono hsub x
    omega
  have de : IsDegenerate (K ⊔ edge x b) 2 := by
    refine deg_promote deg sm ?_
    intro v w vx wx e
    rcases (sup_adj ..).mp e with h | h
    · exact hsub h
    · rcases ((edge_adj ..).mp h).1 with h|h
      · exact (vx h.1).elim
      · exact (wx h.2).elim
  have mx : (K ⊔ edge x b).maxDegree ≤ 4 := by
    apply maxDegree_le_of_forall_degree_le
    intro w
    rw [degree_eq_ncard]
    change d _ w ≤ 4
    by_cases wx : w = x
    · subst w
      exact sm.trans (by decide)
    by_cases wb : w = b
    · subst w
      rw [d_two _ ne fresh, ← d_two K yb.ne f, eq]
      exact hmax b
    rw [off_edge _ wx wb]
    exact (d_mono hsub w).trans (hmax w)
  have lt : (K ⊔ edge x b).edgeSet.ncard < H.edgeSet.ncard + 2 := by
    rw [← eq,count_edge _ ne fresh,count_edge _ yb.ne f]
    omega
  obtain ⟨c,hc⟩ := ih n _ lt de mx
  rw [← eq]
  exact unpin hc ne yb.ne xy fresh iso

private lemma two_low (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (deg : IsDegenerate G 2)
    (nonempty : ∃ v w, G.Adj v w)
    (critical : ∀ v w, G.Adj v w → G.degree v ≤ 2 → G.degree v = 2 ∧ G.degree w = 4) :
    ∃ u x y, G.Adj u x ∧ G.Adj u y ∧ x ≠ y ∧ G.degree x = 2 ∧ G.degree y = 2 := by
  let S := Finset.univ.filter (fun v => 3 ≤ G.degree v)
  have mem (v : Fin n) : v ∈ S ↔ 3 ≤ G.degree v := by simp [S]
  have ne : S.Nonempty := by
    obtain ⟨v,w,a⟩ := nonempty
    by_cases h : G.degree v ≤ 2
    · exact ⟨w,(mem w).mpr (by rw [(critical v w a h).2]; decide)⟩
    · exact ⟨v,(mem v).mpr (by omega)⟩
  obtain ⟨u,hu,bound⟩ := deg S ne
  have uu := (mem u).mp hu
  let A := G.neighborFinset u
  let T := S.filter (G.Adj u)
  have s : T ⊆ A := fun v h => (G.mem_neighborFinset u v).mpr (Finset.mem_filter.mp h).2
  have eq : (A \ T).card = G.degree u - T.card := by
    rw [Finset.card_sdiff_of_subset s,G.card_neighborFinset_eq_degree]
  have low (x : Fin n) (hx : x ∈ A \ T) : G.Adj u x ∧ G.degree x = 2 ∧ G.degree u = 4 := by
    obtain ⟨ax,nx⟩ := Finset.mem_sdiff.mp hx
    have a := (G.mem_neighborFinset u x).mp ax
    have ns : ¬ 3 ≤ G.degree x := fun h => nx (Finset.mem_filter.mpr ⟨(mem x).mpr h,a⟩)
    exact ⟨a,critical x u a.symm (by omega)⟩
  change T.card ≤ 2 at bound
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (A \ T).card by omega)
  obtain ⟨ux,dx,du⟩ := low x hx
  have c := Finset.card_erase_of_mem hx
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < ((A \ T).erase x).card by omega)
  obtain ⟨yx,hy'⟩ := Finset.mem_erase.mp hy
  exact ⟨u,x,y,ux,(low y hy').1,yx.symm,dx,(low y hy').2.1⟩
private lemma strip {G : SimpleGraph (Fin n)} {u x y : Fin n}
    (ux : G.Adj u x) (uy : G.Adj u y) (xy : x ≠ y) :
    ∃ H : SimpleGraph (Fin n), ¬ H.Adj u x ∧ ¬ H.Adj u y ∧ H ⊔ edge u x ⊔ edge u y = G ∧
      d H u + 2 = d G u ∧ d H x + 1 = d G x ∧ d H y + 1 = d G y ∧
      H.edgeSet.ncard + 2 = G.edgeSet.ncard ∧ H ≤ G := by
  obtain ⟨M,fy,eqy⟩ := pop uy
  have mx : M.Adj u x := by
    have e : (M ⊔ edge u y).Adj u x := by rw [eqy]; exact ux
    rcases (sup_adj ..).mp e with h|h
    · exact h
    · rcases ((edge_adj ..).mp h).1 with h|h
      · exact (xy h.2).elim
      · exact (uy.ne h.1).elim
  obtain ⟨H,fx,eqx⟩ := pop mx
  have one : H ≤ M := by rw [← eqx]; exact le_sup_left
  have two : M ≤ G := by rw [← eqy]; exact le_sup_left
  refine ⟨H,fx,fun h => fy (one h), by rw [eqx,eqy],?_,?_,?_,?_,one.trans two⟩
  · rw [← eqy,d_one _ uy.ne fy,← eqx,d_one _ ux.ne fx]
  · rw [← eqy,off_edge _ ux.ne.symm xy,← eqx,d_two _ ux.ne fx]
  · rw [← eqy,d_two _ uy.ne fy,← eqx,off_edge _ uy.ne.symm xy.symm]
  · rw [← eqy,count_edge _ uy.ne fy,← eqx,count_edge _ ux.ne fx]

private lemma bound_d (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (mx : G.maxDegree ≤ 4) (v : Fin n) :
    d G v ≤ 4 := by
  rw [d,← degree_eq_ncard]
  exact (G.degree_le_maxDegree v).trans mx

/-- Removing just the two pivot edges, a minimal obstruction leaves one
common neighbor of the two leaves. -/
private lemma force_twin {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (deg : IsDegenerate G 2) (mx : G.maxDegree ≤ 4)
    (critical : ∀ v w, G.Adj v w → G.degree v ≤ 2 → G.degree v = 2 ∧ G.degree w = 4)
    (ih : Smaller G.edgeSet.ncard) (bad : ¬ Fits G)
    {u x y : Fin n} (ux : G.Adj u x) (uy : G.Adj u y) (xy : x ≠ y)
    (dx : G.degree x = 2) (dy : G.degree y = 2) :
    ∃ H : SimpleGraph (Fin n), ∃ b, ¬ H.Adj u x ∧ ¬ H.Adj u y ∧ H ⊔ edge u x ⊔ edge u y = G ∧
      H.Adj b x ∧ H.Adj b y ∧ b ≠ u ∧ d H u = 2 ∧ d H b = 4 ∧ d H x = 1 ∧ d H y = 1 ∧
      H.edgeSet.ncard + 2 = G.edgeSet.ncard ∧ H ≤ G := by
  classical
  obtain ⟨H,fx,fy,eq,du',dx',dy',sz,sub⟩ := strip ux uy xy
  have du : d H u = 2 := by
    rw [show d G u = G.degree u from (degree_eq_ncard G u).symm,(critical x u ux.symm dx.le).2] at du'
    omega
  have hx : d H x = 1 := by
    rw [show d G x = G.degree x from (degree_eq_ncard G x).symm,dx] at dx'
    omega
  have hy : d H y = 1 := by
    rw [show d G y = G.degree y from (degree_eq_ncard G y).symm,dy] at dy'
    omega
  obtain ⟨b,yb⟩ := (Set.ncard_pos (Set.toFinite (H.neighborSet y))).mp
    (show 0 < d H y by omega)
  change H.Adj y b at yb
  have bu : b ≠ u := by rintro rfl; exact fy yb.symm
  have db := (critical y b (sub yb) dy.le).2
  have xb : x ≠ b := fun h => by rw [h] at dx; omega
  have hb : d H b = 4 := by
    have t : d G b = 4 := (degree_eq_ncard G b).symm.trans db
    rwa [← eq,off_edge _ bu yb.ne.symm,off_edge _ bu xb.symm] at t
  by_cases edgeX : H.Adj x b
  · exact ⟨H,b,fx,fy,eq,edgeX.symm,yb.symm,bu,du,hb,hx,hy,sz,sub⟩
  exfalso
  have sh : Smaller (H.edgeSet.ncard + 2) := by rw [sz]; exact ih
  have mh (w : Fin n) : d H w ≤ 4 := (d_mono sub w).trans (bound_d G mx w)
  obtain ⟨c,hc,sep⟩ := slide (deg_sub sub deg) mh sh xy hx hy yb edgeX xb
  apply bad
  rw [← eq]
  exact join_arms hc ux.ne uy.ne xy fx fy du.le hx.le hy.le sep
private lemma no_nbr {G : SimpleGraph (Fin n)} {x : Fin n} (dx : d G x = 0) (w : Fin n) : ¬ G.Adj w x :=
  fun e => (d_pos e.ne.symm e.symm.reachable).ne' dx

/-- Add two leaves with prescribed colors, using only the available
capacity at their common vertex. -/
private lemma sprout {H : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring H c)
    {b x y : Fin n} (bx : b ≠ x) (by' : b ≠ y) (xy : x ≠ y)
    (hx : d H x = 0) (hy : d H y = 0)
    {i j : Fin 2} (ok : d (colorClass H c i) b < 2) (ok' : d (colorClass H c j) b < 2)
    (same : i = j → d (colorClass H c i) b = 0) :
    ∃ c' : Sym2 (Fin n) → Fin 2, IsLinearColoring (H ⊔ edge b x ⊔ edge b y) c' ∧
      (∀ k, k ≠ i → d (colorClass (H ⊔ edge b x ⊔ edge b y) c' k) x = 0) ∧
      (∀ k, k ≠ j → d (colorClass (H ⊔ edge b x ⊔ edge b y) c' k) y = 0) ∧
      (∀ k, k ≠ i → k ≠ j → colorClass (H ⊔ edge b x ⊔ edge b y) c' k = colorClass H c k) := by
  let M := H ⊔ edge b x
  let f := Function.update c s(b,x) i
  have nx := no_nbr hx b
  have dy : d M y = 0 := (off_edge H by'.symm xy.symm).trans hy
  have ny := no_nbr dy b
  have iso (k : Fin 2) : d (colorClass H c k) x = 0 :=
    Nat.eq_zero_of_le_zero ((d_mono (colorClass_le H c k) x).trans hx.le)
  have iy (k : Fin 2) : d (colorClass M f k) y = 0 :=
    Nat.eq_zero_of_le_zero ((d_mono (colorClass_le M f k) y).trans dy.le)
  have step : IsLinearColoring M f := extend hc nx ok (by rw [iso]; decide)
    (fun h => (d_pos bx.symm h.symm).ne' (iso i))
  have cap : d (colorClass M f j) b < 2 := by
    unfold M f
    rw [paint_update c nx]
    split_ifs with e
    · subst j
      have fresh : ¬ (colorClass H c i).Adj b x := fun h => nx (paint_adj.mp h).1
      rw [d_one _ bx fresh, same rfl]
      decide
    · exact ok'
  refine ⟨_,extend step ny cap (by rw [iy]; decide)
    (fun h => (d_pos by'.symm h.symm).ne' (iy j)),?_,?_,?_⟩
  · intro k ki
    rw [paint_update f ny]
    have t : d (colorClass M f k) x = 0 := by
      unfold M f
      rw [paint_update c nx,if_neg ki,iso]
    split_ifs
    · rw [off_edge _ bx.symm xy]
      exact t
    · exact t
  · intro k kj
    rw [paint_update f ny,if_neg kj]
    exact iy k
  · intro k ki kj
    rw [paint_update f ny,if_neg kj,paint_update c nx,if_neg ki]
private lemma twin_first {H : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring H c)
    {b u x y : Fin n} (bx : b ≠ x) (by' : b ≠ y) (xy : x ≠ y)
    (ux : u ≠ x) (uy : u ≠ y) (ub : u ≠ b)
    (hx : d H x = 0) (hy : d H y = 0) (hu : d H u = 2)
    (choice : (∀ i, d (colorClass H c i) b < 2) ∨
      ∃ i j, i ≠ j ∧ d (colorClass H c i) b = 0 ∧ d (colorClass H c j) u = 0) :
    Fits (H ⊔ edge b x ⊔ edge b y ⊔ edge u x ⊔ edge u y) := by
  let M := H ⊔ edge b x ⊔ edge b y
  have dx : d M x = 1 := by
    unfold M
    rw [off_edge _ bx.symm xy,d_two _ bx (no_nbr hx b),hx]
  have dy : d M y = 1 := by
    have tt : d (H ⊔ edge b x) y = 0 := (off_edge H by'.symm xy.symm).trans hy
    unfold M
    rw [d_two _ by' (no_nbr tt b),tt]
  have du : d M u = 2 := by
    unfold M
    rw [off_edge _ ub uy,off_edge _ ub ux,hu]
  have nx : ¬ M.Adj u x := by
    simp [M,edge_adj,no_nbr hx u,ub,ux,uy]
  have ny : ¬ M.Adj u y := by
    simp [M,edge_adj,no_nbr hy u,ub,ux,uy]
  rcases choice with split | ⟨i,j,ne,ci,cj⟩
  · obtain ⟨f,hf,ix,iy,_⟩ := sprout hc bx by' xy hx hy (split 0) (split 1) (by simp)
    refine join_arms hf ux uy xy nx ny du.le dx.le dy.le ?_
    intro k r
    by_cases kz : k = 0
    · exact (d_pos xy.symm r.symm).ne' (iy k (by omega))
    · exact (d_pos xy r).ne' (ix k kz)
  · obtain ⟨f,hf,ix,_,off⟩ := sprout hc bx by' xy hx hy (i := i) (j := i)
      (by omega) (by omega) (fun _ => ci)
    have uu : d (colorClass M f j) u = 0 := by
      rw [off j ne.symm ne.symm]
      exact cj
    have rs : ¬ (colorClass M f j).Reachable x y :=
      fun h => (d_pos xy h).ne' (ix j ne.symm)
    exact arms hf ux uy xy nx ny dx.le dy.le (i := j) (j := j)
      (uu.le.trans_lt (by decide)) (uu.le.trans_lt (by decide)) (fun _ => ⟨uu,rs⟩)
      (fun h => (d_pos ux h).ne' uu) (fun h => (d_pos uy h).ne' uu)
private lemma restore_twins {H : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring H c)
    {b u x y : Fin n} (bx : b ≠ x) (by' : b ≠ y) (xy : x ≠ y)
    (ux : u ≠ x) (uy : u ≠ y) (ub : u ≠ b)
    (hx : d H x = 0) (hy : d H y = 0) (hu : d H u = 2) (hb : d H b = 2)
    (choice : ∀ i, d (colorClass H c i) b ≠ 0 ∨ d (colorClass H c i) u ≠ 0) :
    Fits (H ⊔ edge b x ⊔ edge b y ⊔ edge u x ⊔ edge u y) := by
  have either (v : Fin n) (h : d H v = 2) :
      (∀ i, d (colorClass H c i) v < 2) ∨ ∃ i, d (colorClass H c i) v = 0 := by
    have s := split_d H c v
    by_cases h0 : d (colorClass H c 0) v = 0
    · exact Or.inr ⟨0,h0⟩
    by_cases h1 : d (colorClass H c 1) v = 0
    · exact Or.inr ⟨1,h1⟩
    left
    intro i
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> omega
  rcases either b hb with hs|⟨i,hi⟩
  · exact twin_first hc bx by' xy ux uy ub hx hy hu (Or.inl hs)
  rcases either u hu with hs|⟨j,hj⟩
  · have eq : H ⊔ edge b x ⊔ edge b y ⊔ edge u x ⊔ edge u y =
        H ⊔ edge u x ⊔ edge u y ⊔ edge b x ⊔ edge b y := by ac_rfl
    rw [eq]
    exact twin_first hc ux uy xy bx by' ub.symm hx hy hb (Or.inl hs)
  have ne : i ≠ j := by
    rintro rfl
    exact (choice i).elim (fun h => h hi) (fun h => h hj)
  exact twin_first hc bx by' xy ux uy ub hx hy hu (Or.inr ⟨i,j,ne,hi,hj⟩)
/-- A monochromatic degree-two mark can be made bichromatic by recoloring
one incident edge whenever its other endpoint has room in the missing color. -/
private lemma locked {H : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring H c)
    {u : Fin n} (du : d H u = 2)
    (forced : ∀ f : Sym2 (Fin n) → Fin 2, IsLinearColoring H f → ∃ i, d (colorClass H f i) u = 0)
    {i : Fin 2} (empty : d (colorClass H c i) u = 0)
    {w : Fin n} (uw : H.Adj u w) :
    d (colorClass H c i) w = 2 ∧ 3 ≤ d H w := by
  obtain ⟨K,fresh,eq⟩ := pop uw
  have sub : K ≤ H := by rw [← eq]; exact le_sup_left
  have hsub (k : Fin 2) : colorClass K c k ≤ colorClass H c k := by
    intro a b e
    rw [paint_adj] at e ⊢
    exact ⟨sub e.1,e.2⟩
  have ku : d (colorClass K c i) u = 0 :=
    Nat.eq_zero_of_le_zero ((d_mono (hsub i) u).trans empty.le)
  have dk : d K u = 1 := by
    rw [← eq,d_one _ uw.ne fresh] at du
    omega
  have sat : 2 ≤ d (colorClass K c i) w := by
    by_contra! cap
    have sep : ¬ (colorClass K c i).Reachable u w :=
      fun r => (d_pos uw.ne r).ne' ku
    have hf := extend (restrict sub hc) fresh (ku.le.trans_lt (by decide)) cap sep
    have hh : IsLinearColoring H (Function.update c s(u,w) i) := by rw [← eq]; exact hf
    obtain ⟨j,hj⟩ := forced _ hh
    rw [← eq,paint_update c fresh] at hj
    split_ifs at hj with ji
    · subst j
      have no : ¬ (colorClass K c i).Adj u w := fun h => fresh (paint_adj.mp h).1
      rw [d_one _ uw.ne no] at hj
      omega
    · have s := split_d K c u
      rcases show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega with
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  refine ⟨le_antisymm ((hc i).2 w) (sat.trans (d_mono (hsub i) w)),?_⟩
  rw [← eq,d_two _ uw.ne fresh]
  have := sat.trans (d_mono (colorClass_le K c i) w)
  omega

/-- A compatible coloring of a graph with two marked degree-two vertices
is one in which they are not both monochromatic in the same color. -/
private abbrev Compatible (G : SimpleGraph (Fin n)) (u v : Fin n) :=
  ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c ∧
    ∀ i, d (colorClass G c i) u ≠ 0 ∨ d (colorClass G c i) v ≠ 0

/-- Necessary structure of a counterexample to compatibility. -/
private lemma stuck {G : SimpleGraph (Fin n)} {u v : Fin n} (du : d G u = 2) (dv : d G v = 2)
    (fit : Fits G) (bad : ¬ Compatible G u v) :
    ¬ G.Adj u v ∧ (∀ w, G.Adj u w ∨ G.Adj v w → 3 ≤ d G w) ∧
    ∀ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c →
      ∃ i, d (colorClass G c i) u = 0 ∧ d (colorClass G c i) v = 0 ∧
        ∀ w, G.Adj u w ∨ G.Adj v w → d (colorClass G c i) w = 2 := by
  have fail (c : Sym2 (Fin n) → Fin 2) (hc : IsLinearColoring G c) :
      ∃ i, d (colorClass G c i) u = 0 ∧ d (colorClass G c i) v = 0 := by
    by_contra! h
    refine bad ⟨c,hc,fun i => ?_⟩
    by_cases f : d (colorClass G c i) u = 0
    · exact Or.inr (h i f)
    · exact Or.inl f
  have all (c : Sym2 (Fin n) → Fin 2) (hc : IsLinearColoring G c) :
      ∃ i, d (colorClass G c i) u = 0 ∧ d (colorClass G c i) v = 0 ∧
        ∀ w, G.Adj u w ∨ G.Adj v w → d (colorClass G c i) w = 2 ∧ 3 ≤ d G w := by
    obtain ⟨i,hu,hv⟩ := fail c hc
    refine ⟨i,hu,hv,fun w hw => ?_⟩
    rcases hw with h|h
    · exact locked hc du (fun f hf => (fail f hf).imp (fun _ a => a.1)) hu h
    · exact locked hc dv (fun f hf => (fail f hf).imp (fun _ a => a.2)) hv h
  obtain ⟨c,hc⟩ := fit
  obtain ⟨_,_,_,sat⟩ := all c hc
  refine ⟨fun e => ?_,fun w h => (sat w h).2, ?_⟩
  · have := (sat v (Or.inl e)).2
    omega
  · intro f hf
    obtain ⟨i,hu,hv,t⟩ := all f hf
    exact ⟨i,hu,hv,fun w h => (t w h).1⟩
private lemma extra {H K : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (sub : H ≤ K)
    (hc : IsLinearColoring K c) {u : Fin n} (du : d H u = 2)
    {i : Fin 2} (empty : d (colorClass H c i) u = 0)
    {w : Fin n} (e : K.Adj u w) (f : ¬ H.Adj u w) :
    (colorClass K c i).Adj u w := by
  rw [paint_adj]
  refine ⟨e,?_⟩
  by_contra eq
  let j := c s(u,w)
  have ji : j ≠ i := eq
  have two : d (colorClass H c j) u = 2 := by
    have s := split_d H c u
    rcases show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega with ⟨h,g⟩|⟨h,g⟩ <;>
      rw [g] <;> rw [h] at empty <;> omega
  have ss : (colorClass H c j).neighborSet u ⊂ (colorClass K c j).neighborSet u := by
    refine Set.ssubset_iff_of_subset ?_ |>.mpr ⟨w,paint_adj.mpr ⟨e,rfl⟩,?_⟩
    · intro z hz
      exact paint_adj.mpr ⟨sub (paint_adj.mp hz).1,(paint_adj.mp hz).2⟩
    · exact fun h => f (paint_adj.mp h).1
  have lt : d (colorClass H c j) u < d (colorClass K c j) u :=
    Set.ncard_lt_ncard ss (Set.toFinite _)
  exact (lt.trans_le ((hc j).2 u)).ne two

private lemma triangle {G : SimpleGraph (Fin n)} {u v x : Fin n} (uv : G.Adj u v) (ux : G.Adj u x)
    (vx : G.Adj v x) : ¬ G.IsAcyclic := by
  intro ac
  have e1 : edge u x ≤ G := (edge_le_iff (G := G)).mpr (Or.inr ux)
  have e2 : edge v x ≤ G := (edge_le_iff (G := G)).mpr (Or.inr vx)
  have e3 : edge u v ≤ G := (edge_le_iff (G := G)).mpr (Or.inr uv)
  have h := isAcyclic_sup_fromEdgeSet_iff.mp (ac.anti (sup_le (sup_le e1 e2) e3))
  have r : (edge u x ⊔ edge v x).Reachable u v :=
    ((adjacent ux.ne).reachable.mono le_sup_left).trans
      ((adjacent vx.ne).symm.reachable.mono le_sup_right)
  have no : ¬ (edge u x ⊔ edge v x).Adj u v := by
    simp [edge_adj,uv.ne,ux.ne,vx.ne]
  exact (h.2 r).elim uv.ne no

/-- Shortcut test. If the direct edge uv preserves 2-degeneracy, adjoin
it together with the path uxv, using three of the four removed edges.
A forced common missing color would color all three triangle edges. -/
private lemma shortcut {H : SimpleGraph (Fin n)} {u v x : Fin n} (uv : u ≠ v) (ux : u ≠ x) (vx : v ≠ x)
    (du : d H u = 2) (dv : d H v = 2) (dx : d H x = 0) (f : ¬ H.Adj u v)
    (mx : ∀ w, d H w ≤ 4) (ih : Smaller (H.edgeSet.ncard + 4))
    [DecidableRel (H ⊔ edge u v).Adj] (de : IsDegenerate (H ⊔ edge u v) 2) :
    Compatible H u v := by
  classical
  let M := H ⊔ edge u v
  let K := M ⊔ edge u x ⊔ edge v x
  have xm : d M x = 0 := (off_edge H ux.symm vx.symm).trans dx
  have a := no_nbr xm u
  have b : ¬ (M ⊔ edge u x).Adj v x := by simp [edge_adj, no_nbr xm v, uv.symm, vx]
  have xk : d K x = 2 := by
    unfold K
    rw [d_two _ vx b,d_two _ ux a,xm]
  have deg : IsDegenerate K 2 := by
    refine deg_promote de xk.le ?_
    intro p q px qx e
    simpa [K,M,edge_adj,px,qx] using e
  have maximum : K.maxDegree ≤ 4 := by
    apply maxDegree_le_of_forall_degree_le
    intro p
    rw [degree_eq_ncard]
    change d K p ≤ 4
    by_cases px : p = x
    · rw [px,xk]; decide
    unfold K
    by_cases pu : p = u
    · rw [pu,off_edge _ uv ux,d_one _ ux a]
      unfold M
      rw [d_one _ uv f,du]
    by_cases pv : p = v
    · rw [pv,d_one _ vx b,off_edge _ uv.symm vx]
      unfold M
      rw [d_two _ uv f,dv]
    rw [off_edge _ pv px,off_edge _ pu px]
    unfold M
    rw [off_edge _ pu pv]
    exact mx p
  have lt : K.edgeSet.ncard < H.edgeSet.ncard + 4 := by
    unfold K
    rw [count_edge _ vx b,count_edge _ ux a]
    unfold M
    rw [count_edge _ uv f]
    omega
  obtain ⟨c,hc⟩ := ih n K lt deg maximum
  have sub : H ≤ K := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have ex : K.Adj u x := (sup_adj ..).mpr (Or.inl ((sup_adj ..).mpr (Or.inr (adjacent ux))))
  have ey : K.Adj v x := (sup_adj ..).mpr (Or.inr (adjacent vx))
  have ez : K.Adj u v := (sup_adj ..).mpr (Or.inl ((sup_adj ..).mpr
    (Or.inl ((sup_adj ..).mpr (Or.inr (adjacent uv))))))
  refine ⟨c,restrict sub hc,fun i => ?_⟩
  by_contra! h
  exact triangle (extra sub hc du h.1 ez f) (extra sub hc du h.1 ex (no_nbr dx u))
    (extra sub hc dv h.2 ey (no_nbr dx v)) (hc i).1
/-- A smaller graph admits a two-linear coloring but has two specified
degree-two vertices u and v that always miss the same color. In that
color all their neighbors must be saturated. Inserting the edge uv
destroys 2-degeneracy, and the original local degree condition is retained
away from u and v. -/
private lemma residual {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {u v x y : Fin n} (g : H ⊔ edge v x ⊔ edge v y ⊔ edge u x ⊔ edge u y = G)
    (sub : H ≤ G) (deg : IsDegenerate G 2) (mx : G.maxDegree ≤ 4)
    (critical : ∀ w z, G.Adj w z → G.degree w ≤ 2 → G.degree w = 2 ∧ G.degree z = 4)
    (ih : Smaller (H.edgeSet.ncard + 4)) (uv : u ≠ v) (ux : u ≠ x) (vx : v ≠ x)
    (hu : d H u = 2) (hv : d H v = 2) (hx : d H x = 0) (hy : d H y = 0)
    (bad : ¬ Compatible H u v) :
    IsDegenerate H 2 ∧ H.maxDegree ≤ 4 ∧ u ≠ v ∧ ¬ H.Adj u v ∧
    H.degree u = 2 ∧ H.degree v = 2 ∧
    (∀ w, H.Adj u w ∨ H.Adj v w → 3 ≤ H.degree w) ∧
    (∀ w z, H.Adj w z → w ≠ u → w ≠ v → H.degree w ≤ 2 →
      H.degree w = 2 ∧ H.degree z = 4) ∧
    (∀ dec : DecidableRel (H ⊔ edge u v).Adj,
      ¬ @IsDegenerate n (H ⊔ edge u v) dec 2) ∧
    (∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring H c) ∧
    (∀ c : Sym2 (Fin n) → Fin 2, IsLinearColoring H c → ∃ i,
      ((colorClass H c i).neighborSet u).ncard = 0 ∧
      ((colorClass H c i).neighborSet v).ncard = 0 ∧
      ∀ w, H.Adj u w ∨ H.Adj v w → ((colorClass H c i).neighborSet w).ncard = 2) := by
  have bound (w : Fin n) := (d_mono sub w).trans (bound_d G mx w)
  have mh : H.maxDegree ≤ 4 := by
    apply maxDegree_le_of_forall_degree_le
    intro w
    rw [degree_eq_ncard]
    exact bound w
  have dh := deg_sub sub deg
  have fit : Fits H := ih n H (by omega) dh mh
  obtain ⟨nonadj,high,colors⟩ := stuck hu hv fit bad
  refine ⟨dh,mh,uv,nonadj,(degree_eq_ncard H u).trans hu,(degree_eq_ncard H v).trans hv,
    fun w e => ?_,?_,?_,fit,colors⟩
  · rw [degree_eq_ncard]
    exact high w e
  · have same {w z : Fin n} (e : H.Adj w z) (wu : w ≠ u) (wv : w ≠ v) :
        G.degree w = H.degree w := by
      have wx : w ≠ x := by rintro rfl; exact no_nbr hx z e.symm
      have wy : w ≠ y := by rintro rfl; exact no_nbr hy z e.symm
      rw [degree_eq_ncard,degree_eq_ncard]
      change d G w = d H w
      rw [← g,off_edge _ wu wy,off_edge _ wu wx,off_edge _ wv wy,off_edge _ wv wx]
    intro w z e wu wv le
    have small : d H w ≤ 2 := (degree_eq_ncard H w).symm.le.trans le
    have zu : z ≠ u := by
      rintro rfl
      exact (by decide : ¬ 3 ≤ 2) ((high w (Or.inl e.symm)).trans small)
    have zv : z ≠ v := by
      rintro rfl
      exact (by decide : ¬ 3 ≤ 2) ((high w (Or.inr e.symm)).trans small)
    rw [← same e wu wv, ← same e.symm zu zv]
    exact critical w z (sub e) ((same e wu wv).le.trans le)
  · intro dec de
    let _ := dec
    exact bad (shortcut uv ux vx hu hv hx nonadj bound ih de)

-- Cubic contact descent by COBOL0825
-- Reinsert an isolated mark with one neighbor of degree two and one
-- of degree at most three. Any missing color of the restored mark
-- has EXACTLY its old graph, even if the other color joins components.
theorem lift_mark {K : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    (hc : IsLinearColoring K c) {u a w : Fin n} (ua : u ≠ a) (uw : u ≠ w) (aw : a ≠ w)
    (du : d K u = 0) (da : d K a ≤ 3) (dw : d K w = 2) :
    ∃ f : Sym2 (Fin n) → Fin 2, IsLinearColoring (K ⊔ edge u a ⊔ edge u w) f ∧
      ∀ i, d (colorClass (K ⊔ edge u a ⊔ edge u w) f i) u = 0 →
        colorClass (K ⊔ edge u a ⊔ edge u w) f i = colorClass K c i := by
  have sum := split_d K c a
  obtain ⟨i,hi⟩ : ∃ i, d (colorClass K c i) a < 2 := by
    by_cases ok : d (colorClass K c 0) a < 2
    · exact ⟨0,ok⟩
    exact ⟨1, by omega⟩
  let M := K ⊔ edge u a
  let f := Function.update c s(u,a) i
  have fa := no_nbr du a
  have zero (j : Fin 2) : d (colorClass K c j) u = 0 :=
    Nat.eq_zero_of_le_zero ((d_mono (colorClass_le K c j) u).trans du.le)
  have step : IsLinearColoring M f :=
    extend hc (show ¬ K.Adj u a from fun h => fa h.symm) (by rw [zero]; decide) hi
      (fun h => (d_pos ua h).ne' (zero i))
  have fw : ¬ M.Adj u w := by
    have f0 : ¬ K.Adj u w := fun h => no_nbr du w h.symm
    simp [M,edge_adj,f0,ua,aw.symm]
  have one : d M u = 1 := by
    unfold M
    rw [d_one _ ua (fun h => fa h.symm),du]
  have two : d M w = 2 := (off_edge K uw.symm aw.symm).trans dw
  have sw := split_d M f w
  have su := split_d M f u
  obtain ⟨j,hj,sep⟩ : ∃ j, d (colorClass M f j) w < 2 ∧
      (d (colorClass M f j) w = 0 ∨ d (colorClass M f j) u = 0) := by
    by_cases ok : d (colorClass M f 0) w < 2 ∧
        (d (colorClass M f 0) w = 0 ∨ d (colorClass M f 0) u = 0)
    · exact ⟨0,ok⟩
    exact ⟨1, by omega⟩
  have sep' : ¬ (colorClass M f j).Reachable u w := by
    intro h
    exact sep.elim (d_pos uw.symm h.symm).ne' (d_pos uw h).ne'
  refine ⟨_,extend step fw (lt_of_le_of_lt (d_mono (colorClass_le M f j) u) (by omega))
    hj sep',?_⟩
  intro k hk
  change d (colorClass (M ⊔ edge u w) (Function.update f s(u,w) j) k) u = 0 at hk
  change colorClass (M ⊔ edge u w) (Function.update f s(u,w) j) k = _
  rw [paint_update f fw] at hk ⊢
  split_ifs at hk ⊢
  · exact False.elim ((d_pos uw ((adjacent uw).reachable.mono le_sup_right)).ne' hk)
  · unfold M f at hk ⊢
    rw [paint_update c (show ¬ K.Adj u a from fun h => fa h.symm)] at hk ⊢
    split_ifs at hk ⊢
    · exact False.elim ((d_pos ua ((adjacent ua).reachable.mono le_sup_right)).ne' hk)
    · rfl

-- A small replacement test. Two isolated vertices act as fresh twins.
private lemma new_arm (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    {x u v : Fin n} (xu : x ≠ u) (xv : x ≠ v) (uv : u ≠ v)
    (dx : d K x = 0) (du : d K u ≤ 3) (dv : d K v ≤ 3)
    (deg : IsDegenerate K 2) (mx : K.maxDegree ≤ 4)
    [DecidableRel (K ⊔ edge x u ⊔ edge x v).Adj] :
    let L := K ⊔ edge x u ⊔ edge x v
    IsDegenerate L 2 ∧ L.maxDegree ≤ 4 ∧ L.edgeSet.ncard = K.edgeSet.ncard + 2 ∧
    d L u = d K u + 1 ∧ d L v = d K v + 1 ∧ L.Adj x u ∧ L.Adj x v := by
  intro L
  have fu : ¬ K.Adj x u := fun h => no_nbr dx u h.symm
  have f0 : ¬ K.Adj x v := fun h => no_nbr dx v h.symm
  have fv : ¬ (K ⊔ edge x u).Adj x v := by simp [edge_adj, f0, uv.symm, xu]
  have ex : d L x = 2 := by
    unfold L
    rw [d_one _ xv fv,d_one _ xu fu,dx]
  have eu : d L u = d K u + 1 := by
    unfold L
    rw [off_edge _ xu.symm uv,d_two _ xu fu]
  have ev : d L v = d K v + 1 := by
    unfold L
    rw [d_two _ xv fv,off_edge _ xv.symm uv.symm]
  refine ⟨deg_promote deg ex.le ?_,?_,?_,eu,ev,?_,?_⟩
  · intro p q px qx e
    simpa [L,edge_adj,px,qx] using e
  · apply maxDegree_le_of_forall_degree_le
    intro t
    rw [degree_eq_ncard]
    change d L t ≤ 4
    by_cases tx : t = x
    · rw [tx,ex]; decide
    by_cases tu : t = u
    · rw [tu,eu]; omega
    by_cases tv : t = v
    · rw [tv,ev]; omega
    unfold L
    rw [off_edge _ tx tv,off_edge _ tx tu]
    exact bound_d K mx t
  · unfold L
    rw [count_edge _ xv fv,count_edge _ xu fu]
  · exact (sup_adj ..).mpr (Or.inl ((sup_adj ..).mpr (Or.inr (adjacent xu))))
  · exact (sup_adj ..).mpr (Or.inr (adjacent xv))

private lemma no_square {G : SimpleGraph (Fin n)} {x y w z : Fin n}
    (xy : x ≠ y) (wz : w ≠ z) (xw : G.Adj x w) (xz : G.Adj x z)
    (yw : G.Adj y w) (yz : G.Adj y z) (ac : G.IsAcyclic) : False := by
  have e1 : edge x w ≤ G := (edge_le_iff (G := G)).mpr (Or.inr xw)
  have e2 : edge y w ≤ G := (edge_le_iff (G := G)).mpr (Or.inr yw)
  have e3 : edge y z ≤ G := (edge_le_iff (G := G)).mpr (Or.inr yz)
  have e4 : edge x z ≤ G := (edge_le_iff (G := G)).mpr (Or.inr xz)
  have h := isAcyclic_sup_fromEdgeSet_iff.mp (ac.anti (sup_le (sup_le (sup_le e1 e2) e3) e4))
  have r : (edge x w ⊔ edge y w ⊔ edge y z).Reachable x z :=
    (((adjacent xw.ne).reachable.mono le_sup_left).trans
      ((adjacent yw.ne).symm.reachable.mono le_sup_right)).mono le_sup_left |>.trans
        ((adjacent yz.ne).reachable.mono le_sup_right)
  have no : ¬ (edge x w ⊔ edge y w ⊔ edge y z).Adj x z := by
    simp [edge_adj,xy,wz.symm,xw.ne,yz.ne.symm]
  exact (h.2 r).elim xz.ne no

theorem smaller_pair_compatible (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    {x y w z : Fin n} (xy : x ≠ y) (wz : w ≠ z)
    (dx : d K x = 0) (dy : d K y = 0) (dw : d K w = 2) (dz : d K z = 2)
    (deg : IsDegenerate K 2) (mx : K.maxDegree ≤ 4)
    (ih : Smaller (K.edgeSet.ncard + 5)) : Compatible K w z := by
  classical
  have xw : x ≠ w := by rintro rfl; omega
  have xz : x ≠ z := by rintro rfl; omega
  have yw : y ≠ w := by rintro rfl; omega
  have yz : y ≠ z := by rintro rfl; omega
  let L := K ⊔ edge x w ⊔ edge x z
  let N := L ⊔ edge y w ⊔ edge y z
  obtain ⟨dl,ml,sl,lw,lz,exw,exz⟩ := new_arm K xw xz wz dx (by omega) (by omega) deg mx
  have dyl : d L y = 0 := by
    unfold L
    rw [off_edge _ xy.symm yz,off_edge _ xy.symm yw,dy]
  have lw' : d L w ≤ 3 := by change d L w = _ at lw; omega
  have lz' : d L z ≤ 3 := by change d L z = _ at lz; omega
  obtain ⟨dn,mn,sn,_,_,eyw,eyz⟩ := new_arm L yw yz wz dyl lw' lz' dl ml
  change L.edgeSet.ncard = _ at sl
  change N.edgeSet.ncard = _ at sn
  obtain ⟨c,hc⟩ := ih n N (by omega) dn mn
  have sub : L ≤ N := le_sup_left.trans le_sup_left
  have sub' : K ≤ N := (le_sup_left.trans le_sup_left : K ≤ L).trans sub
  refine ⟨c,restrict sub' hc, fun i => ?_⟩
  by_contra! h
  exact no_square xy wz
    (extra sub' hc dw h.1 (sub exw.symm) (no_nbr dx w)).symm
    (extra sub' hc dz h.2 (sub exz.symm) (no_nbr dx z)).symm
    (extra sub' hc dw h.1 eyw.symm (no_nbr dy w)).symm
    (extra sub' hc dz h.2 eyz.symm (no_nbr dy z)).symm (hc i).1

private lemma other_contact {G : SimpleGraph (Fin n)} {u w : Fin n}
    (du : d G u = 2) (_uw : G.Adj u w) : ∃ a, G.Adj u a ∧ a ≠ w := by
  obtain ⟨a,b,ab,he⟩ := Set.ncard_eq_two.mp du
  have ha : G.Adj u a := show a ∈ G.neighborSet u by rw [he]; simp
  have hb : G.Adj u b := show b ∈ G.neighborSet u by rw [he]; simp
  by_cases aw : a = w
  · exact ⟨b,hb,by rw [← aw]; exact ab.symm⟩
  exact ⟨a,ha,aw⟩

-- Same-file continuation. A forced lock propagates through a cubic
-- neighbor with its polarity reversed. Two steps suffice.
private abbrev Polarity (G : SimpleGraph (Fin n)) (u v : Fin n) (k : ℕ) :=
  ∀ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c →
    ∃ i, d (colorClass G c i) u = 0 ∧ d (colorClass G c i) v = k

private lemma reverse_polarity {G : SimpleGraph (Fin n)} {u v : Fin n} {k : ℕ}
    (du : d G u = 2) (dv : d G v = 2) (kk : k = 0 ∨ k = 2)
    (pol : Polarity G u v k) : Polarity G v u k := by
  intro c hc
  obtain ⟨i,h,g⟩ := pol c hc
  rcases kk with rfl|rfl
  · exact ⟨i,g,h⟩
  have su := split_d G c u
  have sv := split_d G c v
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact ⟨1,by omega⟩
  · exact ⟨0,by omega⟩

private lemma propagate (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (mx : G.maxDegree ≤ 4)
    {u v w : Fin n} {k : ℕ} (uv : u ≠ v)
    (du : d G u = 2) (dv : d G v = 2) (fit : Fits G)
    (pol : Polarity G u v k) (uw : G.Adj u w) (dw : d G w = 3) :
    ∃ K : SimpleGraph (Fin n),
      K.edgeSet.ncard + 2 = G.edgeSet.ncard ∧ K ≤ G ∧
      d K u = 0 ∧ d K w = 2 ∧ d K v = 2 ∧ Polarity K w v (2-k) := by
  classical
  obtain ⟨c,hc⟩ := fit
  have force : ∀ f : Sym2 (Fin n) → Fin 2, IsLinearColoring G f →
      ∃ i, d (colorClass G f i) u = 0 := by
    intro f hf
    obtain ⟨i,a,_⟩ := pol f hf
    exact ⟨i,a⟩
  obtain ⟨a,ua,aw⟩ := other_contact du uw
  have va : v ≠ a := by
    obtain ⟨i,h,_⟩ := pol c hc
    have hi := (locked hc du force h ua).2
    rintro rfl
    omega
  have vw : v ≠ w := by rintro rfl; omega
  obtain ⟨K,_,_,eq,ku,ka,kw,sz,sub⟩ := strip ua uw aw
  have kv : d K v = 2 := by
    rwa [← eq,off_edge _ uv.symm vw,off_edge _ uv.symm va] at dv
  refine ⟨K,sz,sub,by omega,by omega,kv,?_⟩
  intro f hf
  have bound := bound_d G mx a
  obtain ⟨g,hg,off⟩ := lift_mark hf ua.ne uw.ne aw (by omega) (by omega) (by omega)
  rw [eq] at hg off
  obtain ⟨i,hu,hv⟩ := pol g hg
  have hw := (locked hg du force hu uw).1
  rw [off i hu] at hw hv
  have sw := split_d K f w
  have sv := split_d K f v
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact ⟨1,by omega⟩
  · exact ⟨0,by omega⟩

private lemma contact_bound {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (mx : G.maxDegree ≤ 4) {u v w : Fin n} {k : ℕ}
    (du : d G u = 2) (fit : Fits G) (pol : Polarity G u v k)
    (uw : G.Adj u w) : d G w = 3 ∨ G.degree w = 4 := by
  obtain ⟨c,hc⟩ := fit
  obtain ⟨i,h,_⟩ := pol c hc
  have b := (locked hc du (fun f hf => (pol f hf).imp (fun _ h => h.1)) h uw).2
  have a := bound_d G mx w
  rw [degree_eq_ncard]
  change _ ∨ d G w = 4
  omega

-- Propagating one more time produces a forbidden same-color pair
-- in a graph small enough for the artificial twin test.
private lemma opposite_side (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    (deg : IsDegenerate K 2) (mx : K.maxDegree ≤ 4)
    (ih : Smaller (K.edgeSet.ncard + 3)) {u v t : Fin n}
    (uv : u ≠ v) (du : d K u = 2) (dv : d K v = 2)
    (dt : d K t = 0) (pol : Polarity K u v 2) :
    ∀ w, K.Adj u w → K.degree w = 4 := by
  classical
  have fit := ih n K (by omega) deg mx
  intro w uw
  rcases contact_bound mx du fit pol uw with dw|four
  · obtain ⟨L,sz,sub,lu,lw,lv,p⟩ := propagate K mx uv du dv fit pol uw dw
    have lmx : L.maxDegree ≤ 4 := by
      apply maxDegree_le_of_forall_degree_le
      intro x
      rw [degree_eq_ncard]
      exact (d_mono sub x).trans (bound_d K mx x)
    have ut : u ≠ t := by rintro rfl; omega
    have wv : w ≠ v := by rintro rfl; omega
    have lt : d L t = 0 := Nat.eq_zero_of_le_zero ((d_mono sub t).trans dt.le)
    have small : Smaller (L.edgeSet.ncard + 5) := by
      rw [show L.edgeSet.ncard + 5 = K.edgeSet.ncard + 3 by omega]
      exact ih
    obtain ⟨c,hc,h⟩ := smaller_pair_compatible L ut wv lu lt lw lv (deg_sub sub deg) lmx small
    obtain ⟨i,hw,hv⟩ := p c hc
    exact ((h i).elim (fun e => e hw) (fun e => e hv)).elim
  · exact four


-- New reductions and structural eliminations for the diamond-free core

private lemma exists_isLinearColoring_of_edgeless (G : SimpleGraph (Fin n))
    (hE : ∀ x y, ¬ G.Adj x y) : Fits G := by
  refine ⟨fun _ => 0, fun i => ?_⟩
  have empty : colorClass G (fun _ => 0) i = ⊥ := by
    ext x y
    simp [colorClass, fromEdgeSet_adj, hE]
  rw [empty]
  exact ⟨isAcyclic_bot, fun v => by simp⟩

private lemma sum_degrees_eq_two_mul_ncard (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ u, G.degree u = 2 * G.edgeSet.ncard := by
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset,
    SimpleGraph.coe_edgeFinset]

-- Diamond-free descent bridge adapted from OMA.R_arxiv_2007_06066_R3.descend.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2007.06066.R3.lean (via LTS Wiki)
private lemma descend_lt {m : ℕ}
    (ih : ∀ (k : ℕ) (G : SimpleGraph (Fin k)) [DecidableRel G.Adj],
      G.edgeSet.ncard < m → IsDegenerate G 2 → G.maxDegree ≤ 4 →
      (∀ u v a b, G.Adj u v → G.Adj u a → G.Adj v a → G.Adj u b → G.Adj v b → a = b) →
      Fits G) :
    Smaller m := by
  classical
  intro k G _ hlt hd hm
  suffices go : ∀ s : ℕ, ∀ (J : SimpleGraph (Fin k)) [DecidableRel J.Adj],
      ∑ u, J.degree u = s → J.edgeSet.ncard < m → IsDegenerate J 2 → J.maxDegree ≤ 4 → Fits J by
    exact go _ G rfl hlt hd hm
  intro s
  induction s using Nat.strong_induction_on with
  | _ s rec =>
    intro J _ hsum hltJ hdJ hmJ
    by_cases hs : ∀ x y a b, J.Adj x y → J.Adj x a → J.Adj y a →
        J.Adj x b → J.Adj y b → a = b
    · exact ih k J hltJ hdJ hmJ hs
    push Not at hs
    obtain ⟨x, y, a, b, hxy, hxa, hya, hxb, hyb, hab⟩ := hs
    let A := J.neighborFinset x ∩ J.neighborFinset y
    have ha (z : Fin k) : z ∈ A ↔ J.Adj x z ∧ J.Adj y z := by
      simp only [A, Finset.mem_inter, mem_neighborFinset]
    have h2 : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨a, (ha a).mpr ⟨hxa, hya⟩,
      b, (ha b).mpr ⟨hxb, hyb⟩, hab⟩
    have h3 := (OMA.R_arxiv_2007_06066_R3.spare_edges hmJ hxy ha h2).1
    let T := if A.card = 2 then insert x A else A
    have ht (z) (hz : z ∈ T) : z = x ∨ z ∈ A := by
      unfold T at hz
      split at hz
      · exact Finset.mem_insert.mp hz
      · exact Or.inr hz
    have hc : T.card = 3 := by
      have hn : x ∉ A := fun hx => ((ha x).mp hx).1.ne rfl
      unfold T
      split
      · rw [Finset.card_insert_of_notMem hn]
        omega
      · omega
    let R (u v : Fin k) : Prop :=
      u ≠ y ∧ v ≠ y ∧ ((u ≠ x ∧ v ≠ x ∧ J.Adj u v) ∨ (u ∈ T ∧ v ∈ T) ∨
       (u = x ∧ x ∈ T ∧ (J.Adj x v ∨ J.Adj y v)) ∨
       (v = x ∧ x ∈ T ∧ (J.Adj x u ∨ J.Adj y u)))
    let K := SimpleGraph.fromRel R
    let _ : DecidableRel K.Adj := Classical.decRel _
    have he (u v) : K.Adj u v ↔ u ≠ v ∧ u ≠ y ∧ v ≠ y ∧
        ((u ≠ x ∧ v ≠ x ∧ J.Adj u v) ∨ (u ∈ T ∧ v ∈ T) ∨
         (u = x ∧ x ∈ T ∧ (J.Adj x v ∨ J.Adj y v)) ∨
         (v = x ∧ x ∈ T ∧ (J.Adj x u ∨ J.Adj y u))) := by
      rw [show K = SimpleGraph.fromRel R from rfl, fromRel_adj]
      change (u ≠ v ∧ (R u v ∨ R v u)) ↔ u ≠ v ∧ R u v
      refine and_congr_right fun _ => or_iff_left_of_imp ?_
      rintro ⟨vy, uy, H⟩
      refine ⟨uy, vy, ?_⟩
      rcases H with ⟨vx, ux, hvu⟩ | ⟨vt, ut⟩ | h' | h'
      · exact Or.inl ⟨ux, vx, hvu.symm⟩
      · exact Or.inr (Or.inl ⟨ut, vt⟩)
      · exact Or.inr (Or.inr (Or.inr h'))
      · exact Or.inr (Or.inr (Or.inl h'))
    have cmp := OMA.R_arxiv_2007_06066_R3.compare_counts hmJ hxy ha h2 ht hc he
    have kd : IsDegenerate K 2 := by
      apply OMA.R_arxiv_2007_06066_R3.degenerate_replacement hdJ hxy ha _ cmp
      intro u v huv hn
      rcases ((he u v).mp huv).2.2.2 with ⟨_, _, hadj⟩ | ⟨hu, hv⟩ | ⟨ux, _⟩ | ⟨vx, _⟩
      · exact (hn hadj).elim
      · rcases ht u hu with ux | ua
        · exact Or.inl ux
        · rcases ht v hv with vx | va
          · exact Or.inr (Or.inl vx)
          · exact Or.inr (Or.inr ⟨ua, va⟩)
      · exact Or.inl ux
      · exact Or.inr (Or.inl vx)
    have hle (u : Fin k) : K.degree u ≤ J.degree u := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
        neighborFinset_eq_filter, neighborFinset_eq_filter]
      exact (cmp Finset.univ Finset.univ (Finset.Subset.refl _)
        (Finset.mem_univ _) (Finset.mem_univ _)).1 u
    have hk := K.maxDegree_le_of_forall_degree_le 4
      (fun u => (hle u).trans ((J.degree_le_maxDegree u).trans hmJ))
    have hlt_sum : ∑ u, K.degree u < s := by
      rw [← hsum]
      have hy0 : K.degree y = 0 := by
        rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rw [mem_neighborFinset] at hz
        exact ((he y z).mp hz).2.1 rfl
      exact Finset.sum_lt_sum (fun u _ => hle u) ⟨y, Finset.mem_univ _, hy0.symm ▸
        (J.degree_pos_iff_exists_adj y).mpr ⟨x, hxy.symm⟩⟩
    have hltK : K.edgeSet.ncard < m := by
      have h1 := sum_degrees_eq_two_mul_ncard K
      have h2' := sum_degrees_eq_two_mul_ncard J
      omega
    exact DiamondLift.r3_h1 k J x y A T K hdJ hmJ hxy ha h2 h3 rfl he
      (rec _ hlt_sum K rfl hltK kd hk)

private lemma split_d_ne (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin 2)
    {i j : Fin 2} (hij : i ≠ j) (v : Fin n) :
    d (colorClass G c i) v + d (colorClass G c j) v = d G v := by
  have h := split_d G c v
  fin_cases i <;> fin_cases j <;> simp_all [add_comm]

private lemma not_adj_sup_edge {G : SimpleGraph (Fin n)} {x y p q : Fin n}
    (hG : ¬ G.Adj p q) (h1 : p ≠ x ∨ q ≠ y) (h2 : p ≠ y ∨ q ≠ x) :
    ¬ (G ⊔ edge x y).Adj p q := by
  rintro (h | h)
  · exact hG h
  · rcases ((edge_adj ..).mp h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1.elim (· rfl) (· rfl)
    · exact h2.elim (· rfl) (· rfl)

private lemma adj_of_sup_edge {G : SimpleGraph (Fin n)} {x y p q : Fin n}
    (h : (G ⊔ edge x y).Adj p q) (h1 : p ≠ x ∨ q ≠ y) (h2 : p ≠ y ∨ q ≠ x) :
    G.Adj p q := by
  rcases h with h | h
  · exact h
  · rcases ((edge_adj ..).mp h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (h1.elim (· rfl) (· rfl)).elim
    · exact (h2.elim (· rfl) (· rfl)).elim

private lemma d_col_off {G : SimpleGraph (Fin n)} (c : Sym2 (Fin n) → Fin 2)
    {x y z : Fin n} (fresh : ¬ G.Adj x y) (zx : z ≠ x) (zy : z ≠ y) (j i : Fin 2) :
    d (colorClass (G ⊔ edge x y) (Function.update c s(x, y) j) i) z =
      d (colorClass G c i) z := by
  rw [paint_update c fresh]
  split_ifs
  · exact off_edge _ zx zy
  · rfl

private lemma d_col_ne {G : SimpleGraph (Fin n)} (c : Sym2 (Fin n) → Fin 2)
    {x y : Fin n} (fresh : ¬ G.Adj x y) {j i : Fin 2} (hij : i ≠ j) (z : Fin n) :
    d (colorClass (G ⊔ edge x y) (Function.update c s(x, y) j) i) z =
      d (colorClass G c i) z := by
  rw [paint_update c fresh, if_neg hij]

private lemma d_col_left {G : SimpleGraph (Fin n)} (c : Sym2 (Fin n) → Fin 2)
    {x y : Fin n} (ne : x ≠ y) (fresh : ¬ G.Adj x y) (j : Fin 2) :
    d (colorClass (G ⊔ edge x y) (Function.update c s(x, y) j) j) x =
      d (colorClass G c j) x + 1 := by
  rw [paint_update c fresh, if_pos rfl]
  exact d_one _ ne (fun h => fresh (paint_adj.mp h).1)

private lemma d_col_right {G : SimpleGraph (Fin n)} (c : Sym2 (Fin n) → Fin 2)
    {x y : Fin n} (ne : x ≠ y) (fresh : ¬ G.Adj x y) (j : Fin 2) :
    d (colorClass (G ⊔ edge x y) (Function.update c s(x, y) j) j) y =
      d (colorClass G c j) y + 1 := by
  rw [paint_update c fresh, if_pos rfl]
  exact d_two _ ne (fun h => fresh (paint_adj.mp h).1)

private lemma extend_zero_right {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    (hc : IsLinearColoring G c) {x y : Fin n} (ne : x ≠ y) (fresh : ¬ G.Adj x y) {i : Fin 2}
    (capx : d (colorClass G c i) x < 2) (zy : d (colorClass G c i) y = 0) :
    IsLinearColoring (G ⊔ edge x y) (Function.update c s(x, y) i) :=
  extend hc fresh capx (by omega) (fun r => (d_pos ne.symm r.symm).ne' zy)

private lemma extend_zero_left {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    (hc : IsLinearColoring G c) {x y : Fin n} (ne : x ≠ y) (fresh : ¬ G.Adj x y) {i : Fin 2}
    (zx : d (colorClass G c i) x = 0) (capy : d (colorClass G c i) y < 2) :
    IsLinearColoring (G ⊔ edge x y) (Function.update c s(x, y) i) :=
  extend hc fresh (by omega) capy (fun r => (d_pos ne r).ne' zx)

private lemma sub_maxDegree {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (sub : H ≤ G) (mx : G.maxDegree ≤ 4) : H.maxDegree ≤ 4 := by
  apply maxDegree_le_of_forall_degree_le
  intro v
  rw [degree_eq_ncard]
  exact (d_mono sub v).trans (bound_d G mx v)

/-- Pendant-vertex and C1 elimination on a minimal counterexample. -/
private lemma critical_of_minimal {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (deg : IsDegenerate G 2) (mx : G.maxDegree ≤ 4)
    (ih : Smaller G.edgeSet.ncard) (bad : ¬ Fits G) :
    ∀ v w, G.Adj v w → G.degree v ≤ 2 → G.degree v = 2 ∧ G.degree w = 4 := by
  classical
  intro v w vw dvle
  have dvpos : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).mpr ⟨w, vw⟩
  have hdv : G.degree v = 1 ∨ G.degree v = 2 := by omega
  rcases hdv with dv1 | dv2
  · exfalso
    obtain ⟨K, fvw, eq⟩ := pop vw
    have sub : K ≤ G := eq ▸ le_sup_left
    have sz : K.edgeSet.ncard + 1 = G.edgeSet.ncard := by
      rw [← eq, count_edge _ vw.ne fvw]
    obtain ⟨c, hc⟩ := ih n K (by omega) (deg_sub sub deg) (sub_maxDegree sub mx)
    have kv : d K v = 0 := by
      have h1 : d G v = 1 := (degree_eq_ncard G v).symm.trans dv1
      rw [← eq, d_one _ vw.ne fvw] at h1
      omega
    have kw : d K w ≤ 3 := by
      have h1 : d G w ≤ 4 := bound_d G mx w
      rw [← eq, d_two _ vw.ne fvw] at h1
      omega
    have sw := split_d K c w
    obtain ⟨i, hi⟩ : ∃ i, d (colorClass K c i) w < 2 := by
      by_cases h0 : d (colorClass K c 0) w < 2
      · exact ⟨0, h0⟩
      · exact ⟨1, by omega⟩
    have zv : d (colorClass K c i) v = 0 :=
      Nat.eq_zero_of_le_zero ((d_mono (colorClass_le K c i) v).trans kv.le)
    exact bad ⟨_, eq ▸ extend_zero_left hc vw.ne fvw zv hi⟩
  · refine ⟨dv2, ?_⟩
    by_contra hne4
    have dwle : G.degree w ≤ 3 := by
      have := (G.degree_le_maxDegree w).trans mx
      omega
    obtain ⟨z, vz, zw⟩ := other_contact ((degree_eq_ncard G v).symm.trans dv2) vw
    obtain ⟨K, fvw, fvz, eq, kv', kw', kz', sz, sub⟩ := strip vw vz zw.symm
    obtain ⟨c, hc⟩ := ih n K (by omega) (deg_sub sub deg) (sub_maxDegree sub mx)
    have kv : d K v = 0 := by
      have h1 : d G v = 2 := (degree_eq_ncard G v).symm.trans dv2
      omega
    have kw : d K w ≤ 2 := by
      have h1 : d G w ≤ 3 := by rw [d, ← degree_eq_ncard]; exact dwle
      omega
    have kz : d K z ≤ 3 := by
      have := bound_d G mx z
      omega
    have zv (j : Fin 2) : d (colorClass K c j) v = 0 :=
      Nat.eq_zero_of_le_zero ((d_mono (colorClass_le K c j) v).trans kv.le)
    have sz' := split_d K c z
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, d (colorClass K c b) z < 2 := by
      by_cases h0 : d (colorClass K c 0) z < 2
      · exact ⟨0, h0⟩
      · exact ⟨1, by omega⟩
    let a : Fin 2 := 1 - b
    have hab : a ≠ b := by fin_cases b <;> decide
    have sw_ab := split_d_ne K c hab w
    have fvz' : ¬ (K ⊔ edge v w).Adj v z :=
      not_adj_sup_edge fvz (Or.inr zw) (Or.inl vw.ne)
    by_cases hwa : d (colorClass K c a) w < 2
    · have s1 := extend_zero_left hc vw.ne fvw (zv a) hwa
      have zv1 : d (colorClass (K ⊔ edge v w) (Function.update c s(v, w) a) b) v = 0 := by
        rw [d_col_ne c fvw hab.symm v]; exact zv b
      have hz1 : d (colorClass (K ⊔ edge v w) (Function.update c s(v, w) a) b) z < 2 := by
        rw [d_col_ne c fvw hab.symm z]; exact hb
      exact bad ⟨_, eq ▸ extend_zero_left s1 vz.ne fvz' zv1 hz1⟩
    · have hwb : d (colorClass K c b) w = 0 := by omega
      have s1 := extend_zero_left hc vw.ne fvw (zv b) (by omega)
      have hv1 : d (colorClass (K ⊔ edge v w) (Function.update c s(v, w) b) b) v < 2 := by
        rw [d_col_left c vw.ne fvw b, zv b]; decide
      have hz1 : d (colorClass (K ⊔ edge v w) (Function.update c s(v, w) b) b) z < 2 := by
        rw [d_col_off c fvw vz.ne.symm zw b b]; exact hb
      have hsep : ¬ (colorClass (K ⊔ edge v w) (Function.update c s(v, w) b) b).Reachable v z := by
        rw [paint_update c fvw, if_pos rfl]
        intro hr
        exact keep_sep (G := colorClass K c b) (x := z) (y := v) (z := w)
          (fun h => (d_pos vz.ne h.symm).ne' (zv b))
          (fun h => (d_pos zw.symm h.symm).ne' hwb) hr.symm
      exact bad ⟨_, eq ▸ extend s1 fvz' hv1 hz1 hsep⟩

/-- Auxiliary step for the leaf-uniqueness lemma in a graph of maximum degree at most 2. -/
private lemma no_fork_step {H : SimpleGraph (Fin n)} (hmax : ∀ z, d H z ≤ 2)
    {a v w : Fin n} (hv : d H v ≤ 1) (hw : d H w ≤ 1) (hvw : v ≠ w)
    (p : H.Walk a v) (q : H.Walk a w) (hp : p.IsPath) (hq : q.IsPath)
    (prev : Fin n) (hprev : H.Adj a prev) (hp0 : prev ∉ p.support) (hq0 : prev ∉ q.support) :
    False := by
  cases p with
  | nil =>
    cases q with
    | nil => exact hvw rfl
    | @cons _ b _ hqb q' =>
      have hbp : b ≠ prev := fun h => hq0 (h ▸ List.mem_cons_of_mem _ q'.start_mem_support)
      have h1 : (H.neighborSet a).ncard ≤ 1 := hv
      exact hbp ((Set.ncard_le_one (Set.toFinite (H.neighborSet a))).mp h1 b hqb prev hprev)
  | @cons _ b1 _ hab1 p' =>
    cases q with
    | nil =>
      have hbp : b1 ≠ prev := fun h => hp0 (h ▸ List.mem_cons_of_mem _ p'.start_mem_support)
      have h1 : (H.neighborSet a).ncard ≤ 1 := hw
      exact hbp ((Set.ncard_le_one (Set.toFinite (H.neighborSet a))).mp h1 b1 hab1 prev hprev)
    | @cons _ b2 _ hab2 q' =>
      have hb1p : b1 ≠ prev := fun h => hp0 (h ▸ List.mem_cons_of_mem _ p'.start_mem_support)
      have hb2p : b2 ≠ prev := fun h => hq0 (h ▸ List.mem_cons_of_mem _ q'.start_mem_support)
      have hb12 : b1 = b2 := by
        by_contra hne
        have hsub : ({prev, b1, b2} : Set (Fin n)) ⊆ H.neighborSet a := by
          intro z hz
          rcases hz with rfl | rfl | rfl
          · exact hprev
          · exact hab1
          · exact hab2
        have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_insert_of_notMem (by simp [hb1p.symm, hb2p.symm]),
          Set.ncard_insert_of_notMem (by simp [hne]), Set.ncard_singleton] at hc
        have := hmax a
        unfold d at this
        omega
      subst hb12
      have hp' := (SimpleGraph.Walk.cons_isPath_iff hab1 p').mp hp
      have hq' := (SimpleGraph.Walk.cons_isPath_iff hab2 q').mp hq
      exact no_fork_step hmax hv hw hvw p' q' hp'.1 hq'.1 a hab1.symm hp'.2 hq'.2
termination_by p.length

/-- In any graph of maximum degree at most 2, a vertex of degree at most 1 cannot reach
two distinct other vertices of degree at most 1. -/
private lemma not_reachable_two_leaves {H : SimpleGraph (Fin n)} (hmax : ∀ z, d H z ≤ 2)
    {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : d H u ≤ 1) (hv : d H v ≤ 1) (hw : d H w ≤ 1) :
    ¬ (H.Reachable u v ∧ H.Reachable u w) := by
  rintro ⟨⟨p0⟩, ⟨q0⟩⟩
  let p := p0.toPath
  let q := q0.toPath
  cases hp_eq : p.1 with
  | nil => exact huv rfl
  | @cons _ b1 _ hab1 p' =>
    cases hq_eq : q.1 with
    | nil => exact huw rfl
    | @cons _ b2 _ hab2 q' =>
      have hu' : (H.neighborSet u).ncard ≤ 1 := hu
      have hb12 : b1 = b2 :=
        (Set.ncard_le_one (Set.toFinite (H.neighborSet u))).mp hu' b1 hab1 b2 hab2
      subst hb12
      have hp := p.2
      have hq := q.2
      rw [hp_eq] at hp
      rw [hq_eq] at hq
      have hp' := (SimpleGraph.Walk.cons_isPath_iff hab1 p').mp hp
      have hq' := (SimpleGraph.Walk.cons_isPath_iff hab2 q').mp hq
      exact no_fork_step hmax hv hw hvw p' q' hp'.1 hq'.1 u hab1.symm hp'.2 hq'.2

private lemma extend_star3 {K : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    (hc : IsLinearColoring K c) {v x1 x2 x3 : Fin n}
    (vx1 : v ≠ x1) (vx2 : v ≠ x2) (vx3 : v ≠ x3)
    (x12 : x1 ≠ x2) (x13 : x1 ≠ x3) (x23 : x2 ≠ x3)
    (f1 : ¬ K.Adj v x1) (f2 : ¬ K.Adj v x2) (f3 : ¬ K.Adj v x3)
    {a b : Fin 2} (hab : a ≠ b)
    (hva : d (colorClass K c a) v = 0) (hvb : d (colorClass K c b) v ≤ 1)
    (hx1 : d K x1 ≤ 1) (hx2 : d K x2 ≤ 1) (hx3 : d K x3 ≤ 1)
    (hsep1 : ¬ (colorClass K c b).Reachable v x1)
    (hsep23 : ¬ (colorClass K c a).Reachable x2 x3) :
    Fits (K ⊔ edge v x1 ⊔ edge v x2 ⊔ edge v x3) := by
  have hx1b : d (colorClass K c b) x1 < 2 := by
    have := d_mono (colorClass_le K c b) x1; omega
  have hx2a : d (colorClass K c a) x2 < 2 := by
    have := d_mono (colorClass_le K c a) x2; omega
  have hx3a : d (colorClass K c a) x3 < 2 := by
    have := d_mono (colorClass_le K c a) x3; omega
  have s1 := extend hc f1 (by omega) hx1b hsep1
  let K1 := K ⊔ edge v x1
  let c1 := Function.update c s(v, x1) b
  have f2' : ¬ K1.Adj v x2 := not_adj_sup_edge f2 (Or.inr x12.symm) (Or.inl vx1)
  have hva1 : d (colorClass K1 c1 a) v = 0 := by
    rw [d_col_ne c f1 hab v]; exact hva
  have hx2a1 : d (colorClass K1 c1 a) x2 < 2 := by
    rw [d_col_ne c f1 hab x2]; exact hx2a
  have s2 := extend_zero_left s1 vx2 f2' hva1 hx2a1
  let K2 := K1 ⊔ edge v x2
  let c2 := Function.update c1 s(v, x2) a
  have f3' : ¬ K2.Adj v x3 :=
    not_adj_sup_edge (not_adj_sup_edge f3 (Or.inr x13.symm) (Or.inl vx1))
      (Or.inr x23.symm) (Or.inl vx2)
  have hva2 : d (colorClass K2 c2 a) v < 2 := by
    rw [d_col_left c1 vx2 f2' a, hva1]; decide
  have hx3a2 : d (colorClass K2 c2 a) x3 < 2 := by
    rw [d_col_off c1 f2' vx3.symm x23.symm a a, d_col_ne c f1 hab x3]; exact hx3a
  have hsep2 : ¬ (colorClass K2 c2 a).Reachable v x3 := by
    have heq : colorClass K2 c2 a = colorClass K c a ⊔ edge v x2 := by
      simp [K2, c2, paint_update c1 f2', K1, c1, paint_update c f1, hab]
    rw [heq]
    intro hr
    exact keep_sep (G := colorClass K c a) (x := x3) (y := v) (z := x2)
      (fun h => (d_pos vx3 h.symm).ne' hva)
      (fun h => hsep23 h.symm) hr.symm
  exact ⟨_, extend s2 f3' hva2 hx3a2 hsep2⟩

/-- Theorem A: No vertex in a minimal counterexample has three or more degree-2 neighbors. -/
private lemma deg2_neighbors_le_two {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (deg : IsDegenerate G 2) (mx : G.maxDegree ≤ 4)
    (ih : Smaller G.edgeSet.ncard) (bad : ¬ Fits G) (v : Fin n) :
    ((G.neighborFinset v).filter (fun u => G.degree u = 2)).card ≤ 2 := by
  classical
  by_contra hgt
  obtain ⟨u1, hu1, u2, hu2, u3, hu3, h12, h13, h23⟩ :=
    Finset.two_lt_card.mp (Nat.lt_of_not_ge hgt)
  obtain ⟨hvu1, du1⟩ := Finset.mem_filter.mp hu1
  obtain ⟨hvu2, du2⟩ := Finset.mem_filter.mp hu2
  obtain ⟨hvu3, du3⟩ := Finset.mem_filter.mp hu3
  rw [mem_neighborFinset] at hvu1 hvu2 hvu3
  obtain ⟨K1, f1, eq1⟩ := pop hvu3
  have hvu2' : K1.Adj v u2 :=
    adj_of_sup_edge (eq1.symm ▸ hvu2) (Or.inr h23) (Or.inl hvu3.ne)
  obtain ⟨K2, f2, eq2⟩ := pop hvu2'
  have hvu1' : K2.Adj v u1 :=
    adj_of_sup_edge (adj_of_sup_edge (by rw [eq2, eq1]; exact hvu1) (Or.inr h13) (Or.inl hvu3.ne))
      (Or.inr h12) (Or.inl hvu2.ne)
  obtain ⟨K, f3, eq3⟩ := pop hvu1'
  have eqG : K ⊔ edge v u1 ⊔ edge v u2 ⊔ edge v u3 = G := by rw [eq3, eq2, eq1]
  have sub1 : K ≤ K2 := eq3 ▸ le_sup_left
  have sub2 : K2 ≤ K1 := eq2 ▸ le_sup_left
  have sub3 : K1 ≤ G := eq1 ▸ le_sup_left
  have sub : K ≤ G := sub1.trans (sub2.trans sub3)
  have f2K : ¬ K.Adj v u2 := fun h => f2 (sub1 h)
  have f1K : ¬ K.Adj v u3 := fun h => f1 (sub2 (sub1 h))
  have sz : K.edgeSet.ncard + 3 = G.edgeSet.ncard := by
    rw [← eq1, count_edge _ hvu3.ne f1, ← eq2, count_edge _ hvu2.ne f2,
      ← eq3, count_edge _ hvu1.ne f3]
  obtain ⟨c, hc⟩ := ih n K (by omega) (deg_sub sub deg) (sub_maxDegree sub mx)
  have dvK : d K v ≤ 1 := by
    have h4 : d G v ≤ 4 := bound_d G mx v
    rw [← eq1, d_one _ hvu3.ne f1, ← eq2, d_one _ hvu2.ne f2, ← eq3, d_one _ hvu1.ne f3] at h4
    omega
  have du1K : d K u1 ≤ 1 := by
    have h2' : d G u1 = 2 := (degree_eq_ncard G u1).symm.trans du1
    rw [← eq1, off_edge _ hvu1.ne.symm h13, ← eq2, off_edge _ hvu1.ne.symm h12,
      ← eq3, d_two _ hvu1.ne f3] at h2'
    omega
  have du2K : d K u2 ≤ 1 := by
    have h2' : d G u2 = 2 := (degree_eq_ncard G u2).symm.trans du2
    rw [← eq1, off_edge _ hvu2.ne.symm h23, ← eq2, d_two _ hvu2.ne f2] at h2'
    have := d_mono sub1 u2
    omega
  have du3K : d K u3 ≤ 1 := by
    have h2' : d G u3 = 2 := (degree_eq_ncard G u3).symm.trans du3
    rw [← eq1, d_two _ hvu3.ne f1] at h2'
    have := d_mono (sub1.trans sub2) u3
    omega
  have sv := split_d K c v
  obtain ⟨a, ha⟩ : ∃ a : Fin 2, d (colorClass K c a) v = 0 := by
    by_cases h0 : d (colorClass K c 0) v = 0
    · exact ⟨0, h0⟩
    · exact ⟨1, by omega⟩
  let b : Fin 2 := 1 - a
  have hab : a ≠ b := by fin_cases a <;> decide
  have hvb : d (colorClass K c b) v ≤ 1 := by
    have := d_mono (colorClass_le K c b) v; omega
  have d_le1 (x : Fin n) (hx : d K x ≤ 1) (j : Fin 2) : d (colorClass K c j) x ≤ 1 :=
    (d_mono (colorClass_le K c j) x).trans hx
  have not_b_of_a (x y : Fin n) (hxy : x ≠ y) (hx : d K x ≤ 1)
      (r : (colorClass K c a).Reachable x y) : ¬ (colorClass K c b).Reachable v x := by
    have hpa := d_pos hxy r
    have sx := split_d_ne K c hab x
    have hxb : d (colorClass K c b) x = 0 := by omega
    intro hr
    exact (d_pos (by rintro rfl; exact (d_pos hxy r).ne' ha) hr.symm).ne' hxb
  have finish (x1 x2 x3 : Fin n)
      (vx1 : v ≠ x1) (vx2 : v ≠ x2) (vx3 : v ≠ x3)
      (x12 : x1 ≠ x2) (x13 : x1 ≠ x3) (x23 : x2 ≠ x3)
      (fn1 : ¬ K.Adj v x1) (fn2 : ¬ K.Adj v x2) (fn3 : ¬ K.Adj v x3)
      (hx1 : d K x1 ≤ 1) (hx2 : d K x2 ≤ 1) (hx3 : d K x3 ≤ 1)
      (hsep1 : ¬ (colorClass K c b).Reachable v x1)
      (hsep23 : ¬ (colorClass K c a).Reachable x2 x3)
      (heq : K ⊔ edge v x1 ⊔ edge v x2 ⊔ edge v x3 = G) : False :=
    bad (heq ▸ extend_star3 hc vx1 vx2 vx3 x12 x13 x23 fn1 fn2 fn3 hab ha hvb hx1 hx2 hx3 hsep1 hsep23)
  by_cases r12 : (colorClass K c a).Reachable u1 u2
  · have n23 : ¬ (colorClass K c a).Reachable u2 u3 := fun r23 =>
      not_reachable_two_leaves (hc a).2 h12.symm h23 h13 (d_le1 u2 du2K a) (d_le1 u1 du1K a) (d_le1 u3 du3K a) ⟨r12.symm, r23⟩
    exact finish u1 u2 u3 hvu1.ne hvu2.ne hvu3.ne h12 h13 h23 f3 f2K f1K du1K du2K du3K
      (not_b_of_a u1 u2 h12 du1K r12) n23 eqG
  by_cases r13 : (colorClass K c a).Reachable u1 u3
  · have n32 : ¬ (colorClass K c a).Reachable u3 u2 := fun r32 =>
      not_reachable_two_leaves (hc a).2 h13.symm h23.symm h12 (d_le1 u3 du3K a) (d_le1 u1 du1K a) (d_le1 u2 du2K a) ⟨r13.symm, r32⟩
    exact finish u1 u3 u2 hvu1.ne hvu3.ne hvu2.ne h13 h12 h23.symm f3 f1K f2K du1K du3K du2K
      (not_b_of_a u1 u3 h13 du1K r13) n32 (by rw [← eqG]; ac_rfl)
  by_cases r23 : (colorClass K c a).Reachable u2 u3
  · exact finish u2 u3 u1 hvu2.ne hvu3.ne hvu1.ne h23 h12.symm h13.symm f2K f1K f3 du2K du3K du1K
      (not_b_of_a u2 u3 h23 du2K r23) (fun r => r13 r.symm) (by rw [← eqG]; ac_rfl)
  by_cases rb1 : (colorClass K c b).Reachable v u1
  · have nb2 : ¬ (colorClass K c b).Reachable v u2 := fun rb2 =>
      not_reachable_two_leaves (hc b).2 hvu1.ne hvu2.ne h12 hvb (d_le1 u1 du1K b) (d_le1 u2 du2K b) ⟨rb1, rb2⟩
    exact finish u2 u1 u3 hvu2.ne hvu1.ne hvu3.ne h12.symm h23 h13 f2K f3 f1K du2K du1K du3K
      nb2 r13 (by rw [← eqG]; ac_rfl)
  · exact finish u1 u2 u3 hvu1.ne hvu2.ne hvu3.ne h12 h13 h23 f3 f2K f1K du1K du2K du3K
      rb1 r23 eqG

/-- Theorem B: In a minimal counterexample, no `(2, 4, 4)` triangle shares a quartic vertex
with another degree-2 vertex. -/
private lemma no_tri_deg2_extra {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (deg : IsDegenerate G 2) (mx : G.maxDegree ≤ 4)
    (critical : ∀ a b, G.Adj a b → G.degree a ≤ 2 → G.degree a = 2 ∧ G.degree b = 4)
    (ih : Smaller G.edgeSet.ncard) (bad : ¬ Fits G)
    {u v w t : Fin n} (uv : G.Adj u v) (vw : G.Adj v w) (uw : G.Adj u w)
    (vt : G.Adj v t) (tu : t ≠ u) (du : G.degree u = 2) : G.degree t ≠ 2 := by
  classical
  intro dt
  have dw : G.degree w = 4 := (critical u w uw du.le).2
  have tw : t ≠ w := by rintro rfl; omega
  have tv : t ≠ v := vt.ne.symm
  obtain ⟨K1, fvt, eq1⟩ := pop vt
  have hvw1 : K1.Adj v w :=
    adj_of_sup_edge (eq1.symm ▸ vw) (Or.inr tw.symm) (Or.inl vt.ne)
  obtain ⟨K2, fvw, eq2⟩ := pop hvw1
  have huw2 : K2.Adj u w :=
    adj_of_sup_edge (adj_of_sup_edge (by rw [eq2, eq1]; exact uw) (Or.inl uv.ne) (Or.inl tu.symm))
      (Or.inl uv.ne) (Or.inl uw.ne)
  obtain ⟨K3, fuw, eq3⟩ := pop huw2
  have huv3 : K3.Adj u v :=
    adj_of_sup_edge
      (adj_of_sup_edge
        (adj_of_sup_edge (by rw [eq3, eq2, eq1]; exact uv) (Or.inl uv.ne) (Or.inl tu.symm))
        (Or.inl uv.ne) (Or.inl uw.ne))
      (Or.inr vw.ne) (Or.inl uw.ne)
  obtain ⟨K, fuv, eq4⟩ := pop huv3
  have eqG : K ⊔ edge u v ⊔ edge u w ⊔ edge v w ⊔ edge v t = G := by rw [eq4, eq3, eq2, eq1]
  have sub3 : K ≤ K3 := eq4 ▸ le_sup_left
  have sub2 : K3 ≤ K2 := eq3 ▸ le_sup_left
  have sub1 : K2 ≤ K1 := eq2 ▸ le_sup_left
  have sub : K ≤ G := sub3.trans (sub2.trans (sub1.trans (eq1 ▸ le_sup_left)))
  have fuwK : ¬ K.Adj u w := fun h => fuw (sub3 h)
  have fvwK : ¬ K.Adj v w := fun h => fvw (sub2 (sub3 h))
  have fvtK : ¬ K.Adj v t := fun h => fvt (sub1 (sub2 (sub3 h)))
  have sz : K.edgeSet.ncard + 4 = G.edgeSet.ncard := by
    rw [← eq1, count_edge _ vt.ne fvt, ← eq2, count_edge _ vw.ne fvw,
      ← eq3, count_edge _ uw.ne fuw, ← eq4, count_edge _ uv.ne fuv]
  obtain ⟨c, hc⟩ := ih n K (by omega) (deg_sub sub deg) (sub_maxDegree sub mx)
  have duK : d K u = 0 := by
    have h2 : d G u = 2 := (degree_eq_ncard G u).symm.trans du
    rw [← eq1, off_edge _ uv.ne tu.symm, ← eq2, off_edge _ uv.ne uw.ne,
      ← eq3, d_one _ uw.ne fuw, ← eq4, d_one _ uv.ne fuv] at h2
    omega
  have dvK : d K v ≤ 1 := by
    have h4 : d G v ≤ 4 := bound_d G mx v
    rw [← eq1, d_one _ vt.ne fvt, ← eq2, d_one _ vw.ne fvw,
      ← eq3, off_edge _ uv.ne.symm vw.ne, ← eq4, d_two _ uv.ne fuv] at h4
    omega
  have dwK : d K w ≤ 2 := by
    have h4 : d G w ≤ 4 := bound_d G mx w
    rw [← eq1, off_edge _ vw.ne.symm tw.symm, ← eq2, d_two _ vw.ne fvw,
      ← eq3, d_two _ uw.ne fuw, ← eq4, off_edge _ uw.ne.symm vw.ne.symm] at h4
    omega
  have dtK : d K t ≤ 1 := by
    have h2 : d G t = 2 := (degree_eq_ncard G t).symm.trans dt
    rw [← eq1, d_two _ vt.ne fvt, ← eq2, off_edge _ tv tw,
      ← eq3, off_edge _ tu tw, ← eq4, off_edge _ tu tv] at h2
    omega
  have zu (j : Fin 2) : d (colorClass K c j) u = 0 :=
    Nat.eq_zero_of_le_zero ((d_mono (colorClass_le K c j) u).trans duK.le)
  have sv := split_d K c v
  have sw := split_d K c w
  by_cases hwm : ∃ a : Fin 2, d (colorClass K c a) w = 0
  · obtain ⟨a, hwa⟩ := hwm
    let b : Fin 2 := 1 - a
    have hab : a ≠ b := by fin_cases a <;> decide
    have sv_ab := split_d_ne K c hab v
    by_cases hva : d (colorClass K c a) v = 0
    · have hta : d (colorClass K c a) t < 2 := by have := d_mono (colorClass_le K c a) t; omega
      have hvb : d (colorClass K c b) v < 2 := by have := d_mono (colorClass_le K c b) v; omega
      have s1 := extend_zero_left hc vt.ne fvtK hva hta
      let G1 := K ⊔ edge v t; let c1 := Function.update c s(v, t) a
      have f12 : ¬ G1.Adj v w := not_adj_sup_edge fvwK (Or.inr tw.symm) (Or.inl vt.ne)
      have hv1 : d (colorClass G1 c1 a) v < 2 := by rw [d_col_left c vt.ne fvtK a, hva]; decide
      have hw1 : d (colorClass G1 c1 a) w = 0 := by rw [d_col_off c fvtK vw.ne.symm tw.symm a a]; exact hwa
      have s2 := extend_zero_right s1 vw.ne f12 hv1 hw1
      let G2 := G1 ⊔ edge v w; let c2 := Function.update c1 s(v, w) a
      have f23 : ¬ G2.Adj w u :=
        not_adj_sup_edge (not_adj_sup_edge (fun h => fuwK h.symm) (Or.inl vw.ne.symm) (Or.inl tw.symm))
          (Or.inl vw.ne.symm) (Or.inr uv.ne)
      have hw2 : d (colorClass G2 c2 a) w < 2 := by rw [d_col_right c1 vw.ne f12 a, hw1]; decide
      have hu2 : d (colorClass G2 c2 a) u = 0 := by
        rw [d_col_off c1 f12 uv.ne uw.ne a a, d_col_off c fvtK uv.ne tu.symm a a]; exact zu a
      have s3 := extend_zero_right s2 uw.ne.symm f23 hw2 hu2
      let G3 := G2 ⊔ edge w u; let c3 := Function.update c2 s(w, u) a
      have f34 : ¬ G3.Adj v u :=
        not_adj_sup_edge
          (not_adj_sup_edge (not_adj_sup_edge (fun h => fuv h.symm) (Or.inr tu.symm) (Or.inl vt.ne))
            (Or.inr uw.ne) (Or.inl vw.ne))
          (Or.inl vw.ne) (Or.inl uv.ne.symm)
      have hv3 : d (colorClass G3 c3 b) v < 2 := by
        rw [d_col_ne c2 f23 hab.symm v, d_col_ne c1 f12 hab.symm v, d_col_ne c fvtK hab.symm v]; exact hvb
      have hu3 : d (colorClass G3 c3 b) u = 0 := by
        rw [d_col_ne c2 f23 hab.symm u, d_col_ne c1 f12 hab.symm u, d_col_ne c fvtK hab.symm u]; exact zu b
      have s4 := extend_zero_right s3 uv.ne.symm f34 hv3 hu3
      have hG3 : G3 ⊔ edge v u = G := by
        dsimp [G3, G2, G1]; rw [edge_comm w u, edge_comm v u, ← eqG]; ac_rfl
      exact bad ⟨_, hG3 ▸ s4⟩
    · have hvb : d (colorClass K c b) v = 0 := by omega
      have hva1 : d (colorClass K c a) v < 2 := by have := d_mono (colorClass_le K c a) v; omega
      have htb : d (colorClass K c b) t < 2 := by have := d_mono (colorClass_le K c b) t; omega
      have s1 := extend_zero_right hc vw.ne fvwK hva1 hwa
      let G1 := K ⊔ edge v w; let c1 := Function.update c s(v, w) a
      have f12 : ¬ G1.Adj w u := not_adj_sup_edge (fun h => fuwK h.symm) (Or.inl vw.ne.symm) (Or.inr uv.ne)
      have hw1 : d (colorClass G1 c1 a) w < 2 := by rw [d_col_right c vw.ne fvwK a, hwa]; decide
      have hu1 : d (colorClass G1 c1 a) u = 0 := by rw [d_col_off c fvwK uv.ne uw.ne a a]; exact zu a
      have s2 := extend_zero_right s1 uw.ne.symm f12 hw1 hu1
      let G2 := G1 ⊔ edge w u; let c2 := Function.update c1 s(w, u) a
      have f23 : ¬ G2.Adj v t :=
        not_adj_sup_edge (not_adj_sup_edge fvtK (Or.inr tw) (Or.inl vw.ne))
          (Or.inl vw.ne) (Or.inl uv.ne.symm)
      have hv2 : d (colorClass G2 c2 b) v = 0 := by
        rw [d_col_ne c1 f12 hab.symm v, d_col_ne c fvwK hab.symm v]; exact hvb
      have ht2 : d (colorClass G2 c2 b) t < 2 := by
        rw [d_col_ne c1 f12 hab.symm t, d_col_ne c fvwK hab.symm t]; exact htb
      have s3 := extend_zero_left s2 vt.ne f23 hv2 ht2
      let G3 := G2 ⊔ edge v t; let c3 := Function.update c2 s(v, t) b
      have f34 : ¬ G3.Adj v u :=
        not_adj_sup_edge
          (not_adj_sup_edge (not_adj_sup_edge (fun h => fuv h.symm) (Or.inr uw.ne) (Or.inl vw.ne))
            (Or.inl vw.ne) (Or.inl uv.ne.symm))
          (Or.inr tu.symm) (Or.inl vt.ne)
      have hv3 : d (colorClass G3 c3 b) v < 2 := by rw [d_col_left c2 vt.ne f23 b, hv2]; decide
      have hu3 : d (colorClass G3 c3 b) u = 0 := by
        rw [d_col_off c2 f23 uv.ne tu.symm b b, d_col_ne c1 f12 hab.symm u, d_col_ne c fvwK hab.symm u]; exact zu b
      have s4 := extend_zero_right s3 uv.ne.symm f34 hv3 hu3
      have hG3 : G3 ⊔ edge v u = G := by
        dsimp [G3, G2, G1]; rw [edge_comm w u, edge_comm v u, ← eqG]; ac_rfl
      exact bad ⟨_, hG3 ▸ s4⟩
  · push Not at hwm
    have hw_le1 (j : Fin 2) : d (colorClass K c j) w ≤ 1 := by
      have h0 := hwm 0; have h1 := hwm 1
      rcases show j = 0 ∨ j = 1 by omega with rfl | rfl <;> omega
    obtain ⟨a, hva⟩ : ∃ a : Fin 2, d (colorClass K c a) v = 0 := by
      by_cases h0 : d (colorClass K c 0) v = 0
      · exact ⟨0, h0⟩
      · exact ⟨1, by omega⟩
    let b : Fin 2 := 1 - a
    have hab : a ≠ b := by fin_cases a <;> decide
    have st_ab := split_d_ne K c hab t
    have hvb : d (colorClass K c b) v ≤ 1 := by have := d_mono (colorClass_le K c b) v; omega
    have htb : d (colorClass K c b) t ≤ 1 := by have := d_mono (colorClass_le K c b) t; omega
    by_cases hvt_r : (colorClass K c b).Reachable v t
    · have hta : d (colorClass K c a) t = 0 := by
        have hpos := d_pos tv hvt_r.symm
        omega
      have nvw_b : ¬ (colorClass K c b).Reachable v w := fun hvw_r =>
        not_reachable_two_leaves (hc b).2 vt.ne vw.ne tw hvb htb (hw_le1 b) ⟨hvt_r, hvw_r⟩
      have s1 := extend_zero_left hc vw.ne fvwK hva (by have := hw_le1 a; omega)
      let G1 := K ⊔ edge v w; let c1 := Function.update c s(v, w) a
      have f12 : ¬ G1.Adj v t := not_adj_sup_edge fvtK (Or.inr tw) (Or.inl vw.ne)
      have hv1 : d (colorClass G1 c1 a) v < 2 := by rw [d_col_left c vw.ne fvwK a, hva]; decide
      have ht1 : d (colorClass G1 c1 a) t = 0 := by rw [d_col_off c fvwK tv tw a a]; exact hta
      have s2 := extend_zero_right s1 vt.ne f12 hv1 ht1
      let G2 := G1 ⊔ edge v t; let c2 := Function.update c1 s(v, t) a
      have f23 : ¬ G2.Adj v u :=
        not_adj_sup_edge (not_adj_sup_edge (fun h => fuv h.symm) (Or.inr uw.ne) (Or.inl vw.ne))
          (Or.inr tu.symm) (Or.inl vt.ne)
      have hv2 : d (colorClass G2 c2 b) v < 2 := by
        rw [d_col_ne c1 f12 hab.symm v, d_col_ne c fvwK hab.symm v]; omega
      have hu2 : d (colorClass G2 c2 b) u = 0 := by
        rw [d_col_ne c1 f12 hab.symm u, d_col_ne c fvwK hab.symm u]; exact zu b
      have s3 := extend_zero_right s2 uv.ne.symm f23 hv2 hu2
      let G3 := G2 ⊔ edge v u; let c3 := Function.update c2 s(v, u) b
      have f34 : ¬ G3.Adj u w :=
        not_adj_sup_edge
          (not_adj_sup_edge (not_adj_sup_edge fuwK (Or.inl uv.ne) (Or.inl uw.ne))
            (Or.inl uv.ne) (Or.inl tu.symm))
          (Or.inl uv.ne) (Or.inr vw.ne.symm)
      have hu3 : d (colorClass G3 c3 b) u < 2 := by rw [d_col_right c2 uv.ne.symm f23 b, hu2]; decide
      have hw3 : d (colorClass G3 c3 b) w < 2 := by
        rw [d_col_off c2 f23 vw.ne.symm uw.ne.symm b b, d_col_ne c1 f12 hab.symm w, d_col_ne c fvwK hab.symm w]
        have := hw_le1 b; omega
      have hsep3 : ¬ (colorClass G3 c3 b).Reachable u w := by
        have heq : colorClass G3 c3 b = colorClass K c b ⊔ edge v u := by
          simp [G3, c3, paint_update c2 f23, G2, c2, paint_update c1 f12, G1, c1, paint_update c fvwK, hab.symm]
        rw [heq, edge_comm v u]
        intro hr
        exact keep_sep (G := colorClass K c b) (x := w) (y := u) (z := v)
          (fun h => (d_pos uw.ne h.symm).ne' (zu b))
          (fun h => nvw_b h.symm) hr.symm
      have s4 := extend s3 f34 hu3 hw3 hsep3
      have hG3 : G3 ⊔ edge u w = G := by
        dsimp [G3, G2, G1]; rw [edge_comm v u, ← eqG]; ac_rfl
      exact bad ⟨_, hG3 ▸ s4⟩
    · have s1 := extend hc fvtK (by omega) (by omega) hvt_r
      let G1 := K ⊔ edge v t; let c1 := Function.update c s(v, t) b
      have f12 : ¬ G1.Adj w u := not_adj_sup_edge (fun h => fuwK h.symm) (Or.inl vw.ne.symm) (Or.inl tw.symm)
      have hw1 : d (colorClass G1 c1 b) w < 2 := by
        rw [d_col_off c fvtK vw.ne.symm tw.symm b b]; have := hw_le1 b; omega
      have hu1 : d (colorClass G1 c1 b) u = 0 := by rw [d_col_off c fvtK uv.ne tu.symm b b]; exact zu b
      have s2 := extend_zero_right s1 uw.ne.symm f12 hw1 hu1
      let G2 := G1 ⊔ edge w u; let c2 := Function.update c1 s(w, u) b
      have f23 : ¬ G2.Adj w v :=
        not_adj_sup_edge (not_adj_sup_edge (fun h => fvwK h.symm) (Or.inl vw.ne.symm) (Or.inl tw.symm))
          (Or.inr uv.ne.symm) (Or.inl uw.ne.symm)
      have hw2 : d (colorClass G2 c2 a) w < 2 := by
        rw [d_col_ne c1 f12 hab w, d_col_ne c fvtK hab w]; have := hw_le1 a; omega
      have hv2 : d (colorClass G2 c2 a) v = 0 := by
        rw [d_col_ne c1 f12 hab v, d_col_ne c fvtK hab v]; exact hva
      have s3 := extend_zero_right s2 vw.ne.symm f23 hw2 hv2
      let G3 := G2 ⊔ edge w v; let c3 := Function.update c2 s(w, v) a
      have f34 : ¬ G3.Adj v u :=
        not_adj_sup_edge
          (not_adj_sup_edge (not_adj_sup_edge (fun h => fuv h.symm) (Or.inr tu.symm) (Or.inl vt.ne))
            (Or.inl vw.ne) (Or.inl uv.ne.symm))
          (Or.inl vw.ne) (Or.inr uw.ne)
      have hv3 : d (colorClass G3 c3 a) v < 2 := by rw [d_col_right c2 vw.ne.symm f23 a, hv2]; decide
      have hu3 : d (colorClass G3 c3 a) u = 0 := by
        rw [d_col_off c2 f23 uw.ne uv.ne a a, d_col_ne c1 f12 hab u, d_col_ne c fvtK hab u]; exact zu a
      have s4 := extend_zero_right s3 uv.ne.symm f34 hv3 hu3
      have hG3 : G3 ⊔ edge v u = G := by
        dsimp [G3, G2, G1]; rw [edge_comm w u, edge_comm w v, edge_comm v u, ← eqG]; ac_rfl
      exact bad ⟨_, hG3 ▸ s4⟩

private lemma twin_deg3_caseA {K : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    (hc : IsLinearColoring K c) {u v x y z : Fin n} {a b : Fin 2}
    (uv : u ≠ v) (ux : u ≠ x) (uy : u ≠ y) (uz : u ≠ z)
    (vx : v ≠ x) (vy : v ≠ y) (vz : v ≠ z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (fux : ¬ K.Adj u x) (fvx : ¬ K.Adj v x) (fuy : ¬ K.Adj u y)
    (fvy : ¬ K.Adj v y) (fuz : ¬ K.Adj u z) (fvz : ¬ K.Adj v z)
    (dx : d K x = 0) (dy : d K y = 0) (du : d K u ≤ 1) (dv : d K v ≤ 1) (dz : d K z ≤ 1)
    (hab : a ≠ b)
    (hub : d (colorClass K c b) u = 0) (hvb : d (colorClass K c b) v = 0)
    (hzb : d (colorClass K c b) z = 0) (nrz : ¬ (colorClass K c a).Reachable v z) :
    Fits (K ⊔ edge u x ⊔ edge v x ⊔ edge u y ⊔ edge v y ⊔ edge u z ⊔ edge v z) := by
  have zx (j : Fin 2) : d (colorClass K c j) x = 0 :=
    Nat.eq_zero_of_le_zero ((d_mono (colorClass_le K c j) x).trans dx.le)
  have zy (j : Fin 2) : d (colorClass K c j) y = 0 :=
    Nat.eq_zero_of_le_zero ((d_mono (colorClass_le K c j) y).trans dy.le)
  have le1 (w : Fin n) (hw : d K w ≤ 1) (j : Fin 2) : d (colorClass K c j) w ≤ 1 :=
    (d_mono (colorClass_le K c j) w).trans hw
  have s1 := extend hc fvz (by have := le1 v dv a; omega) (by have := le1 z dz a; omega) nrz
  let G1 := K ⊔ edge v z; let c1 := Function.update c s(v, z) a
  have f12 : ¬ G1.Adj u y := not_adj_sup_edge fuy (Or.inl uv) (Or.inl uz)
  have hu1 : d (colorClass G1 c1 a) u < 2 := by
    rw [d_col_off c fvz uv uz a a]; have := le1 u du a; omega
  have hy1 : d (colorClass G1 c1 a) y = 0 := by rw [d_col_off c fvz vy.symm yz a a]; exact zy a
  have s2 := extend_zero_right s1 uy f12 hu1 hy1
  let G2 := G1 ⊔ edge u y; let c2 := Function.update c1 s(u, y) a
  have f23 : ¬ G2.Adj u z :=
    not_adj_sup_edge (not_adj_sup_edge fuz (Or.inl uv) (Or.inl uz)) (Or.inr yz.symm) (Or.inl uy)
  have hu2b : d (colorClass G2 c2 b) u = 0 := by
    rw [d_col_ne c1 f12 hab.symm u, d_col_ne c fvz hab.symm u]; exact hub
  have hz2b : d (colorClass G2 c2 b) z = 0 := by
    rw [d_col_ne c1 f12 hab.symm z, d_col_ne c fvz hab.symm z]; exact hzb
  have s3 := extend_zero_right s2 uz f23 (by rw [hu2b]; decide) hz2b
  let G3 := G2 ⊔ edge u z; let c3 := Function.update c2 s(u, z) b
  have f34 : ¬ G3.Adj u x :=
    not_adj_sup_edge
      (not_adj_sup_edge (not_adj_sup_edge fux (Or.inl uv) (Or.inl uz)) (Or.inr xy) (Or.inl uy))
      (Or.inr xz) (Or.inl uz)
  have hu3b : d (colorClass G3 c3 b) u < 2 := by rw [d_col_left c2 uz f23 b, hu2b]; decide
  have hx3b : d (colorClass G3 c3 b) x = 0 := by
    rw [d_col_off c2 f23 ux.symm xz b b, d_col_ne c1 f12 hab.symm x, d_col_ne c fvz hab.symm x]; exact zx b
  have s4 := extend_zero_right s3 ux f34 hu3b hx3b
  let G4 := G3 ⊔ edge u x; let c4 := Function.update c3 s(u, x) b
  have f45 : ¬ G4.Adj x v :=
    not_adj_sup_edge
      (not_adj_sup_edge
        (not_adj_sup_edge (not_adj_sup_edge (fun h => fvx h.symm) (Or.inl vx.symm) (Or.inl xz))
          (Or.inl ux.symm) (Or.inl xy))
        (Or.inl ux.symm) (Or.inl xz))
      (Or.inl ux.symm) (Or.inr uv.symm)
  have hx4b : d (colorClass G4 c4 b) x < 2 := by rw [d_col_right c3 ux f34 b, hx3b]; decide
  have hv4b : d (colorClass G4 c4 b) v = 0 := by
    rw [d_col_off c3 f34 uv.symm vx b b, d_col_off c2 f23 uv.symm vz b b,
      d_col_ne c1 f12 hab.symm v, d_col_ne c fvz hab.symm v]; exact hvb
  have s5 := extend_zero_right s4 vx.symm f45 hx4b hv4b
  let G5 := G4 ⊔ edge x v; let c5 := Function.update c4 s(x, v) b
  have f56 : ¬ G5.Adj v y :=
    not_adj_sup_edge
      (not_adj_sup_edge
        (not_adj_sup_edge
          (not_adj_sup_edge (not_adj_sup_edge fvy (Or.inr yz) (Or.inl vz)) (Or.inl uv.symm) (Or.inl vy))
          (Or.inl uv.symm) (Or.inl vz))
        (Or.inl uv.symm) (Or.inl vx))
      (Or.inl vx) (Or.inr xy.symm)
  have hv5b : d (colorClass G5 c5 b) v < 2 := by rw [d_col_right c4 vx.symm f45 b, hv4b]; decide
  have hy5b : d (colorClass G5 c5 b) y = 0 := by
    rw [d_col_off c4 f45 xy.symm vy.symm b b, d_col_off c3 f34 uy.symm xy.symm b b,
      d_col_off c2 f23 uy.symm yz b b, d_col_ne c1 f12 hab.symm y, d_col_ne c fvz hab.symm y]; exact zy b
  have s6 := extend_zero_right s5 vy f56 hv5b hy5b
  have hEq : G5 ⊔ edge v y = K ⊔ edge u x ⊔ edge v x ⊔ edge u y ⊔ edge v y ⊔ edge u z ⊔ edge v z := by
    dsimp [G5, G4, G3, G2, G1]; rw [edge_comm x v]; ac_rfl
  exact ⟨_, hEq ▸ s6⟩

private lemma twin_deg3_caseB1 {K : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    (hc : IsLinearColoring K c) {u v x y z : Fin n} {a b : Fin 2}
    (uv : u ≠ v) (ux : u ≠ x) (uy : u ≠ y) (uz : u ≠ z)
    (vx : v ≠ x) (vy : v ≠ y) (vz : v ≠ z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (fux : ¬ K.Adj u x) (fvx : ¬ K.Adj v x) (fuy : ¬ K.Adj u y)
    (fvy : ¬ K.Adj v y) (fuz : ¬ K.Adj u z) (fvz : ¬ K.Adj v z)
    (dx : d K x = 0) (dy : d K y = 0) (du : d K u ≤ 1) (dv : d K v ≤ 1) (dz : d K z ≤ 1)
    (hab : a ≠ b)
    (hub : d (colorClass K c b) u = 0) (hvb : d (colorClass K c b) v = 0)
    (hza : d (colorClass K c a) z = 0) :
    Fits (K ⊔ edge u x ⊔ edge v x ⊔ edge u y ⊔ edge v y ⊔ edge u z ⊔ edge v z) := by
  have zx (j : Fin 2) : d (colorClass K c j) x = 0 :=
    Nat.eq_zero_of_le_zero ((d_mono (colorClass_le K c j) x).trans dx.le)
  have zy (j : Fin 2) : d (colorClass K c j) y = 0 :=
    Nat.eq_zero_of_le_zero ((d_mono (colorClass_le K c j) y).trans dy.le)
  have le1 (w : Fin n) (hw : d K w ≤ 1) (j : Fin 2) : d (colorClass K c j) w ≤ 1 :=
    (d_mono (colorClass_le K c j) w).trans hw
  have s1 := extend_zero_right hc uz fuz (by have := le1 u du a; omega) hza
  let G1 := K ⊔ edge u z; let c1 := Function.update c s(u, z) a
  have f12 : ¬ G1.Adj v y := not_adj_sup_edge fvy (Or.inl uv.symm) (Or.inl vz)
  have hv1 : d (colorClass G1 c1 a) v < 2 := by
    rw [d_col_off c fuz uv.symm vz a a]; have := le1 v dv a; omega
  have hy1 : d (colorClass G1 c1 a) y = 0 := by rw [d_col_off c fuz uy.symm yz a a]; exact zy a
  have s2 := extend_zero_right s1 vy f12 hv1 hy1
  let G2 := G1 ⊔ edge v y; let c2 := Function.update c1 s(v, y) a
  have f23 : ¬ G2.Adj v z :=
    not_adj_sup_edge (not_adj_sup_edge fvz (Or.inl uv.symm) (Or.inl vz)) (Or.inr yz.symm) (Or.inl vy)
  have hv2b : d (colorClass G2 c2 b) v = 0 := by
    rw [d_col_ne c1 f12 hab.symm v, d_col_ne c fuz hab.symm v]; exact hvb
  have hz2b : d (colorClass G2 c2 b) z < 2 := by
    rw [d_col_ne c1 f12 hab.symm z, d_col_ne c fuz hab.symm z]; have := le1 z dz b; omega
  have s3 := extend_zero_left s2 vz f23 hv2b hz2b
  let G3 := G2 ⊔ edge v z; let c3 := Function.update c2 s(v, z) b
  have f34 : ¬ G3.Adj v x :=
    not_adj_sup_edge
      (not_adj_sup_edge (not_adj_sup_edge fvx (Or.inl uv.symm) (Or.inl vz)) (Or.inr xy) (Or.inl vy))
      (Or.inr xz) (Or.inl vz)
  have hv3b : d (colorClass G3 c3 b) v < 2 := by rw [d_col_left c2 vz f23 b, hv2b]; decide
  have hx3b : d (colorClass G3 c3 b) x = 0 := by
    rw [d_col_off c2 f23 vx.symm xz b b, d_col_ne c1 f12 hab.symm x, d_col_ne c fuz hab.symm x]; exact zx b
  have s4 := extend_zero_right s3 vx f34 hv3b hx3b
  let G4 := G3 ⊔ edge v x; let c4 := Function.update c3 s(v, x) b
  have f45 : ¬ G4.Adj x u :=
    not_adj_sup_edge
      (not_adj_sup_edge
        (not_adj_sup_edge (not_adj_sup_edge (fun h => fux h.symm) (Or.inl ux.symm) (Or.inl xz))
          (Or.inl vx.symm) (Or.inl xy))
        (Or.inl vx.symm) (Or.inl xz))
      (Or.inl vx.symm) (Or.inr uv)
  have hx4b : d (colorClass G4 c4 b) x < 2 := by rw [d_col_right c3 vx f34 b, hx3b]; decide
  have hu4b : d (colorClass G4 c4 b) u = 0 := by
    rw [d_col_off c3 f34 uv ux b b, d_col_off c2 f23 uv uz b b,
      d_col_ne c1 f12 hab.symm u, d_col_ne c fuz hab.symm u]; exact hub
  have s5 := extend_zero_right s4 ux.symm f45 hx4b hu4b
  let G5 := G4 ⊔ edge x u; let c5 := Function.update c4 s(x, u) b
  have f56 : ¬ G5.Adj u y :=
    not_adj_sup_edge
      (not_adj_sup_edge
        (not_adj_sup_edge
          (not_adj_sup_edge (not_adj_sup_edge fuy (Or.inr yz) (Or.inl uz)) (Or.inl uv) (Or.inl uy))
          (Or.inl uv) (Or.inl uz))
        (Or.inl uv) (Or.inl ux))
      (Or.inl ux) (Or.inr xy.symm)
  have hu5b : d (colorClass G5 c5 b) u < 2 := by rw [d_col_right c4 ux.symm f45 b, hu4b]; decide
  have hy5b : d (colorClass G5 c5 b) y = 0 := by
    rw [d_col_off c4 f45 xy.symm uy.symm b b, d_col_off c3 f34 vy.symm xy.symm b b,
      d_col_off c2 f23 vy.symm yz b b, d_col_ne c1 f12 hab.symm y, d_col_ne c fuz hab.symm y]; exact zy b
  have s6 := extend_zero_right s5 uy f56 hu5b hy5b
  have hEq : G5 ⊔ edge u y = K ⊔ edge u x ⊔ edge v x ⊔ edge u y ⊔ edge v y ⊔ edge u z ⊔ edge v z := by
    dsimp [G5, G4, G3, G2, G1]; rw [edge_comm x u]; ac_rfl
  exact ⟨_, hEq ▸ s6⟩

private lemma twin_deg3_caseB2 {K : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    (hc : IsLinearColoring K c) {u v x y z : Fin n} {a b : Fin 2}
    (uv : u ≠ v) (ux : u ≠ x) (uy : u ≠ y) (uz : u ≠ z)
    (vx : v ≠ x) (vy : v ≠ y) (vz : v ≠ z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (fux : ¬ K.Adj u x) (fvx : ¬ K.Adj v x) (fuy : ¬ K.Adj u y)
    (fvy : ¬ K.Adj v y) (fuz : ¬ K.Adj u z) (fvz : ¬ K.Adj v z)
    (dx : d K x = 0) (dy : d K y = 0) (du : d K u ≤ 1) (dv : d K v ≤ 1) (dz : d K z ≤ 1)
    (hab : a ≠ b)
    (hub : d (colorClass K c b) u = 0) (hzb : d (colorClass K c b) z = 0)
    (hva : d (colorClass K c a) v = 0) :
    Fits (K ⊔ edge u x ⊔ edge v x ⊔ edge u y ⊔ edge v y ⊔ edge u z ⊔ edge v z) := by
  have zx (j : Fin 2) : d (colorClass K c j) x = 0 :=
    Nat.eq_zero_of_le_zero ((d_mono (colorClass_le K c j) x).trans dx.le)
  have zy (j : Fin 2) : d (colorClass K c j) y = 0 :=
    Nat.eq_zero_of_le_zero ((d_mono (colorClass_le K c j) y).trans dy.le)
  have le1 (w : Fin n) (hw : d K w ≤ 1) (j : Fin 2) : d (colorClass K c j) w ≤ 1 :=
    (d_mono (colorClass_le K c j) w).trans hw
  have s1 := extend_zero_left hc vz fvz hva (by have := le1 z dz a; omega)
  let G1 := K ⊔ edge v z; let c1 := Function.update c s(v, z) a
  have f12 : ¬ G1.Adj v x := not_adj_sup_edge fvx (Or.inr xz) (Or.inl vz)
  have hv1 : d (colorClass G1 c1 a) v < 2 := by rw [d_col_left c vz fvz a, hva]; decide
  have hx1 : d (colorClass G1 c1 a) x = 0 := by rw [d_col_off c fvz vx.symm xz a a]; exact zx a
  have s2 := extend_zero_right s1 vx f12 hv1 hx1
  let G2 := G1 ⊔ edge v x; let c2 := Function.update c1 s(v, x) a
  have f23 : ¬ G2.Adj u y :=
    not_adj_sup_edge (not_adj_sup_edge fuy (Or.inl uv) (Or.inl uz)) (Or.inl uv) (Or.inl ux)
  have hu2 : d (colorClass G2 c2 a) u < 2 := by
    rw [d_col_off c1 f12 uv ux a a, d_col_off c fvz uv uz a a]; have := le1 u du a; omega
  have hy2 : d (colorClass G2 c2 a) y = 0 := by
    rw [d_col_off c1 f12 vy.symm xy.symm a a, d_col_off c fvz vy.symm yz a a]; exact zy a
  have s3 := extend_zero_right s2 uy f23 hu2 hy2
  let G3 := G2 ⊔ edge u y; let c3 := Function.update c2 s(u, y) a
  have f34 : ¬ G3.Adj u z :=
    not_adj_sup_edge
      (not_adj_sup_edge (not_adj_sup_edge fuz (Or.inl uv) (Or.inl uz)) (Or.inl uv) (Or.inl ux))
      (Or.inr yz.symm) (Or.inl uy)
  have hu3b : d (colorClass G3 c3 b) u = 0 := by
    rw [d_col_ne c2 f23 hab.symm u, d_col_ne c1 f12 hab.symm u, d_col_ne c fvz hab.symm u]; exact hub
  have hz3b : d (colorClass G3 c3 b) z = 0 := by
    rw [d_col_ne c2 f23 hab.symm z, d_col_ne c1 f12 hab.symm z, d_col_ne c fvz hab.symm z]; exact hzb
  have s4 := extend_zero_right s3 uz f34 (by rw [hu3b]; decide) hz3b
  let G4 := G3 ⊔ edge u z; let c4 := Function.update c3 s(u, z) b
  have f45 : ¬ G4.Adj u x :=
    not_adj_sup_edge
      (not_adj_sup_edge
        (not_adj_sup_edge (not_adj_sup_edge fux (Or.inl uv) (Or.inl uz)) (Or.inl uv) (Or.inl ux))
        (Or.inr xy) (Or.inl uy))
      (Or.inr xz) (Or.inl uz)
  have hu4b : d (colorClass G4 c4 b) u < 2 := by rw [d_col_left c3 uz f34 b, hu3b]; decide
  have hx4b : d (colorClass G4 c4 b) x = 0 := by
    rw [d_col_off c3 f34 ux.symm xz b b, d_col_ne c2 f23 hab.symm x,
      d_col_ne c1 f12 hab.symm x, d_col_ne c fvz hab.symm x]; exact zx b
  have s5 := extend_zero_right s4 ux f45 hu4b hx4b
  let G5 := G4 ⊔ edge u x; let c5 := Function.update c4 s(u, x) b
  have f56 : ¬ G5.Adj v y :=
    not_adj_sup_edge
      (not_adj_sup_edge
        (not_adj_sup_edge
          (not_adj_sup_edge (not_adj_sup_edge fvy (Or.inr yz) (Or.inl vz)) (Or.inr xy.symm) (Or.inl vx))
          (Or.inl uv.symm) (Or.inl vy))
        (Or.inl uv.symm) (Or.inl vz))
      (Or.inl uv.symm) (Or.inl vx)
  have hv5b : d (colorClass G5 c5 b) v < 2 := by
    rw [d_col_off c4 f45 uv.symm vx b b, d_col_off c3 f34 uv.symm vz b b,
      d_col_ne c2 f23 hab.symm v, d_col_ne c1 f12 hab.symm v, d_col_ne c fvz hab.symm v]
    have := le1 v dv b; omega
  have hy5b : d (colorClass G5 c5 b) y = 0 := by
    rw [d_col_off c4 f45 uy.symm xy.symm b b, d_col_off c3 f34 uy.symm yz b b,
      d_col_ne c2 f23 hab.symm y, d_col_ne c1 f12 hab.symm y, d_col_ne c fvz hab.symm y]; exact zy b
  have s6 := extend_zero_right s5 vy f56 hv5b hy5b
  have hEq : G5 ⊔ edge v y = K ⊔ edge u x ⊔ edge v x ⊔ edge u y ⊔ edge v y ⊔ edge u z ⊔ edge v z := by
    dsimp [G5, G4, G3, G2, G1]; ac_rfl
  exact ⟨_, hEq ▸ s6⟩

/-- Helper for Theorem D: 6-edge extension on `{u, v, x, y, z}`. -/
private lemma extend_twin_deg3 {K : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    (hc : IsLinearColoring K c) {u v x y z : Fin n}
    (uv : u ≠ v) (ux : u ≠ x) (uy : u ≠ y) (uz : u ≠ z)
    (vx : v ≠ x) (vy : v ≠ y) (vz : v ≠ z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (fux : ¬ K.Adj u x) (fvx : ¬ K.Adj v x) (fuy : ¬ K.Adj u y)
    (fvy : ¬ K.Adj v y) (fuz : ¬ K.Adj u z) (fvz : ¬ K.Adj v z)
    (dx : d K x = 0) (dy : d K y = 0) (du : d K u ≤ 1) (dv : d K v ≤ 1) (dz : d K z ≤ 1) :
    Fits (K ⊔ edge u x ⊔ edge v x ⊔ edge u y ⊔ edge v y ⊔ edge u z ⊔ edge v z) := by
  have le1 (w : Fin n) (hw : d K w ≤ 1) (j : Fin 2) : d (colorClass K c j) w ≤ 1 :=
    (d_mono (colorClass_le K c j) w).trans hw
  have su := split_d K c u; have sv := split_d K c v; have sz' := split_d K c z
  obtain ⟨bu, hbu⟩ : ∃ j : Fin 2, d (colorClass K c j) u = 0 := by
    by_cases h : d (colorClass K c 0) u = 0
    · exact ⟨0, h⟩
    · exact ⟨1, by omega⟩
  obtain ⟨bv, hbv⟩ : ∃ j : Fin 2, d (colorClass K c j) v = 0 := by
    by_cases h : d (colorClass K c 0) v = 0
    · exact ⟨0, h⟩
    · exact ⟨1, by omega⟩
  obtain ⟨bz, hbz⟩ : ∃ j : Fin 2, d (colorClass K c j) z = 0 := by
    by_cases h : d (colorClass K c 0) z = 0
    · exact ⟨0, h⟩
    · exact ⟨1, by omega⟩
  by_cases huv_b : bu = bv
  · subst huv_b
    by_cases huz_b : bu = bz
    · subst huz_b
      let a : Fin 2 := 1 - bu
      have hab : a ≠ bu := by fin_cases bu <;> decide
      by_cases r1 : (colorClass K c a).Reachable v z
      · have n2 : ¬ (colorClass K c a).Reachable u z := fun r2 =>
          not_reachable_two_leaves (hc a).2 vz.symm uz.symm uv.symm
            (le1 z dz a) (le1 v dv a) (le1 u du a) ⟨r1.symm, r2.symm⟩
        have h := twin_deg3_caseA hc uv.symm vx vy vz ux uy uz xy xz yz
          fvx fux fvy fuy fvz fuz dx dy dv du dz hab hbv hbu hbz n2
        have hEq : K ⊔ edge v x ⊔ edge u x ⊔ edge v y ⊔ edge u y ⊔ edge v z ⊔ edge u z =
            K ⊔ edge u x ⊔ edge v x ⊔ edge u y ⊔ edge v y ⊔ edge u z ⊔ edge v z := by ac_rfl
        exact hEq ▸ h
      · exact twin_deg3_caseA hc uv ux uy uz vx vy vz xy xz yz
          fux fvx fuy fvy fuz fvz dx dy du dv dz hab hbu hbv hbz r1
    · exact twin_deg3_caseB1 hc uv ux uy uz vx vy vz xy xz yz
        fux fvx fuy fvy fuz fvz dx dy du dv dz (Ne.symm huz_b) hbu hbv hbz
  · by_cases huz_b : bu = bz
    · subst huz_b
      exact twin_deg3_caseB2 hc uv ux uy uz vx vy vz xy xz yz
        fux fvx fuy fvy fuz fvz dx dy du dv dz (Ne.symm huv_b) hbu hbz hbv
    · have hvz_b : bv = bz := by fin_cases bu <;> fin_cases bv <;> fin_cases bz <;> simp_all
      subst hvz_b
      have h := twin_deg3_caseB2 hc uv.symm vx vy vz ux uy uz xy xz yz
        fvx fux fvy fuy fvz fuz dx dy dv du dz huv_b hbv hbz hbu
      have hEq : K ⊔ edge v x ⊔ edge u x ⊔ edge v y ⊔ edge u y ⊔ edge v z ⊔ edge u z =
          K ⊔ edge u x ⊔ edge v x ⊔ edge u y ⊔ edge v y ⊔ edge u z ⊔ edge v z := by ac_rfl
      exact hEq ▸ h

/-- Theorem D: In a minimal counterexample, a twin C4 cannot share a common degree-3 neighbor. -/
private lemma no_twin_common_deg3 {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (deg : IsDegenerate G 2) (mx : G.maxDegree ≤ 4)
    (critical : ∀ a b, G.Adj a b → G.degree a ≤ 2 → G.degree a = 2 ∧ G.degree b = 4)
    (ih : Smaller G.edgeSet.ncard) (bad : ¬ Fits G)
    {u v x y z : Fin n} (uv : u ≠ v) (xy : x ≠ y)
    (ux : G.Adj u x) (vx : G.Adj v x) (uy : G.Adj u y) (vy : G.Adj v y)
    (dx : G.degree x = 2) (dy : G.degree y = 2)
    (uz : G.Adj u z) (vz : G.Adj v z) : G.degree z ≠ 3 := by
  classical
  intro dz
  have du : G.degree u = 4 := (critical x u ux.symm dx.le).2
  have dv : G.degree v = 4 := (critical x v vx.symm dx.le).2
  have xz : x ≠ z := by rintro rfl; omega
  have yz : y ≠ z := by rintro rfl; omega
  obtain ⟨M, fux, fuy, eqM, dMu, dMx, dMy, szM, subM⟩ := strip ux uy xy
  have hvxM : M.Adj v x :=
    adj_of_sup_edge (adj_of_sup_edge (eqM.symm ▸ vx) (Or.inl uv.symm) (Or.inl vy.ne))
      (Or.inl uv.symm) (Or.inl vx.ne)
  have hvyM : M.Adj v y :=
    adj_of_sup_edge (adj_of_sup_edge (eqM.symm ▸ vy) (Or.inl uv.symm) (Or.inl vy.ne))
      (Or.inl uv.symm) (Or.inl vx.ne)
  obtain ⟨H, fvx, fvy, eqH, dHv, dHx, dHy, szH, subH⟩ := strip hvxM hvyM xy
  have huzH : H.Adj u z :=
    adj_of_sup_edge
      (adj_of_sup_edge
        (adj_of_sup_edge
          (adj_of_sup_edge (by rw [eqH, eqM]; exact uz) (Or.inr yz.symm) (Or.inl uy.ne))
          (Or.inr xz.symm) (Or.inl ux.ne))
        (Or.inl uv) (Or.inl uy.ne))
      (Or.inl uv) (Or.inl ux.ne)
  have hvzH : H.Adj v z :=
    adj_of_sup_edge
      (adj_of_sup_edge
        (adj_of_sup_edge
          (adj_of_sup_edge (by rw [eqH, eqM]; exact vz) (Or.inl uv.symm) (Or.inl vy.ne))
          (Or.inl uv.symm) (Or.inl vx.ne))
        (Or.inr yz.symm) (Or.inl vy.ne))
      (Or.inr xz.symm) (Or.inl vx.ne)
  obtain ⟨K, fuzK, fvzK, eqK, dKz, dKu, dKv, szK, subK⟩ := strip huzH.symm hvzH.symm uv
  have eqG : K ⊔ edge u x ⊔ edge v x ⊔ edge u y ⊔ edge v y ⊔ edge u z ⊔ edge v z = G := by
    have h1 : K ⊔ edge z u ⊔ edge z v ⊔ edge v x ⊔ edge v y ⊔ edge u x ⊔ edge u y = G := by
      rw [eqK, eqH, eqM]
    rw [← h1, edge_comm z u, edge_comm z v]
    ac_rfl
  have sub : K ≤ G := subK.trans (subH.trans subM)
  have sz : K.edgeSet.ncard + 6 = G.edgeSet.ncard := by omega
  obtain ⟨c, hc⟩ := ih n K (by omega) (deg_sub sub deg) (sub_maxDegree sub mx)
  have fuxK : ¬ K.Adj u x := fun h => fux (subH (subK h))
  have fuyK : ¬ K.Adj u y := fun h => fuy (subH (subK h))
  have fvxK : ¬ K.Adj v x := fun h => fvx (subK h)
  have fvyK : ¬ K.Adj v y := fun h => fvy (subK h)
  have dxG : d G x = 2 := (degree_eq_ncard G x).symm.trans dx
  have dyG : d G y = 2 := (degree_eq_ncard G y).symm.trans dy
  have duG : d G u = 4 := (degree_eq_ncard G u).symm.trans du
  have dvG : d G v = 4 := (degree_eq_ncard G v).symm.trans dv
  have dzG : d G z = 3 := (degree_eq_ncard G z).symm.trans dz
  have dxK : d K x = 0 := by
    have hxH : d H x = 0 := by omega
    have h1 : d H x = d K x := by rw [← eqK, off_edge _ xz vx.ne.symm, off_edge _ xz ux.ne.symm]
    omega
  have dyK : d K y = 0 := by
    have hyH : d H y = 0 := by omega
    have h1 : d H y = d K y := by rw [← eqK, off_edge _ yz vy.ne.symm, off_edge _ yz uy.ne.symm]
    omega
  have duK : d K u ≤ 1 := by
    have h1 : d M u = d H u := by rw [← eqH, off_edge _ uv uy.ne, off_edge _ uv ux.ne]
    omega
  have dvK : d K v ≤ 1 := by
    have h1 : d G v = d M v := by rw [← eqM, off_edge _ uv.symm vy.ne, off_edge _ uv.symm vx.ne]
    omega
  have dzK : d K z ≤ 1 := by
    have h1 : d G z = d M z := by rw [← eqM, off_edge _ uz.ne.symm yz.symm, off_edge _ uz.ne.symm xz.symm]
    have h2 : d M z = d H z := by rw [← eqH, off_edge _ vz.ne.symm yz.symm, off_edge _ vz.ne.symm xz.symm]
    omega
  exact bad (eqG ▸ extend_twin_deg3 hc uv ux.ne uy.ne uz.ne vx.ne vy.ne vz.ne xy xz yz
    fuxK fvxK fuyK fvyK (fun h => fuzK h.symm) (fun h => fvzK h.symm) dxK dyK duK dvK dzK)

/-- Same-polarity diamond-free, locally sparse obstruction with all contacts quartic,
bounded degree-2 neighborhoods, and triangle isolation. -/
def H1 : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (u v : Fin n),
    IsDegenerate H 2 → H.maxDegree ≤ 4 →
    (∀ a b p q, H.Adj a b → H.Adj a p → H.Adj b p → H.Adj a q → H.Adj b q → p = q) →
    (∀ s : Finset (Fin n), 4 ≤ s.card →
      ∑ a ∈ s, (s.filter (H.Adj a)).card ≤ 4 * s.card - 8) →
    u ≠ v → ¬ H.Adj u v → H.degree u = 2 → H.degree v = 2 →
    (∀ w, H.Adj u w ∨ H.Adj v w → H.degree w = 4) →
    (∀ w z, H.Adj w z → w ≠ u → w ≠ v → H.degree w ≤ 2 →
      H.degree w = 2 ∧ H.degree z = 4) →
    (∀ a, ((H.neighborFinset a).filter (fun t => t ≠ u ∧ t ≠ v ∧ H.degree t = 2)).card ≤ 2) →
    (∀ a b c t, H.Adj a b → H.Adj b c → H.Adj a c → H.Adj b t →
      a ≠ u → a ≠ v → t ≠ u → t ≠ v → t ≠ a → H.degree a = 2 → H.degree t ≠ 2) →
    (∀ dec : DecidableRel (H ⊔ edge u v).Adj, ¬ @IsDegenerate n (H ⊔ edge u v) dec 2) →
    (∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring H c) →
    (∀ c : Sym2 (Fin n) → Fin 2, IsLinearColoring H c → ∃ i,
      ((colorClass H c i).neighborSet u).ncard = 0 ∧
      ((colorClass H c i).neighborSet v).ncard = 0 ∧
      ∀ w, H.Adj u w ∨ H.Adj v w → ((colorClass H c i).neighborSet w).ncard = 2) →
    False

/-- Opposite-polarity diamond-free, locally sparse obstruction with non-adjacent marks
and all contacts quartic. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj] (u v : Fin n),
    IsDegenerate K 2 → K.maxDegree ≤ 4 →
    (∀ a b p q, K.Adj a b → K.Adj a p → K.Adj b p → K.Adj a q → K.Adj b q → p = q) →
    (∀ s : Finset (Fin n), 4 ≤ s.card →
      ∑ a ∈ s, (s.filter (K.Adj a)).card ≤ 4 * s.card - 8) →
    u ≠ v → ¬ K.Adj u v → K.degree u = 2 → K.degree v = 2 →
    (∀ w, K.Adj u w ∨ K.Adj v w → K.degree w = 4) →
    (∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring K c) →
    (∀ c : Sym2 (Fin n) → Fin 2, IsLinearColoring K c → ∃ i,
      ((colorClass K c i).neighborSet u).ncard = 0 ∧
      ((colorClass K c i).neighborSet v).ncard = 2) →
    False

lemma no_cubic_df (exclude : H2) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (deg : IsDegenerate G 2) (mx : G.maxDegree ≤ 4)
    (df : ∀ a b p q, G.Adj a b → G.Adj a p → G.Adj b p → G.Adj a q → G.Adj b q → p = q)
    (ih : Smaller (G.edgeSet.ncard + 4)) {u v : Fin n} (uv : u ≠ v)
    (du : d G u = 2) (dv : d G v = 2) (pol : Polarity G u v 0)
    (no_comm : ∀ w, G.Adj u w → G.Adj v w → G.degree w ≠ 3) :
    ∀ w, G.Adj u w → G.degree w = 4 := by
  classical
  intro w uw
  have fit := ih n G (by omega) deg mx
  rcases contact_bound mx du fit pol uw with dw | four
  · obtain ⟨K, sz, sub, ku, kw, kv, p⟩ := propagate G mx uv du dv fit pol uw dw
    have km : K.maxDegree ≤ 4 := sub_maxDegree sub mx
    have kd : IsDegenerate K 2 := deg_sub sub deg
    have kdf : ∀ a b p' q', K.Adj a b → K.Adj a p' → K.Adj b p' → K.Adj a q' → K.Adj b q' → p' = q' :=
      fun a b p' q' ab ap bp aq bq => df a b p' q' (sub ab) (sub ap) (sub bp) (sub aq) (sub bq)
    have ksp := OMA.R_arxiv_2007_06066_R3.sparse kd kdf
    have wv : w ≠ v := by rintro rfl; omega
    have nwv : ¬ K.Adj w v := fun h => no_comm w uw (sub h.symm) ((degree_eq_ncard G w).trans dw)
    have small : Smaller (K.edgeSet.ncard + 3) := by
      intro m M _ lt
      exact ih m M (by omega)
    have left := opposite_side K kd km small wv kw kv ku p
    have right := opposite_side K kd km small wv.symm kv kw ku
      (reverse_polarity kw kv (Or.inr rfl) p)
    exfalso
    exact exclude n K w v kd km kdf ksp wv nwv
      ((degree_eq_ncard K w).trans kw) ((degree_eq_ncard K v).trans kv)
      (fun x h => h.elim (left x) (right x)) (small n K (by omega) kd km) p
  · exact four

private lemma diamond_free_solve (one : H1) (two : H2) (m : ℕ) :
    ∀ (k : ℕ) (G : SimpleGraph (Fin k)) [DecidableRel G.Adj],
      G.edgeSet.ncard = m → IsDegenerate G 2 → G.maxDegree ≤ 4 →
      (∀ a b p q, G.Adj a b → G.Adj a p → G.Adj b p → G.Adj a q → G.Adj b q → p = q) →
      Fits G := by
  classical
  induction m using Nat.strong_induction_on with
  | _ m rec =>
    intro k G _ size deg mx df
    have ih : Smaller G.edgeSet.ncard :=
      descend_lt (fun k' J _ lt => rec _ (lt.trans_eq size) k' J rfl)
    by_cases ne : ∃ v w, G.Adj v w
    · by_contra bad
      have critical := critical_of_minimal deg mx ih bad
      have hdeg2 := deg2_neighbors_le_two deg mx ih bad
      obtain ⟨u, x, y, ux, uy, xy, dx, dy⟩ := two_low G deg ne critical
      obtain ⟨M, v, _, _, g, vx, vy, vu, mu, mv, mx', my, sz, sub⟩ :=
        force_twin deg mx critical ih bad ux uy xy dx dy
      obtain ⟨H, _, _, m_eq, hv', hx', hy', sz', sub'⟩ := strip vx vy xy
      have huv : u ≠ v := vu.symm
      have hu : d H u = 2 := by
        rwa [← m_eq, off_edge _ huv uy.ne, off_edge _ huv ux.ne] at mu
      have hv : d H v = 2 := by omega
      have hx : d H x = 0 := by omega
      have hy : d H y = 0 := by omega
      have hh : H ⊔ edge v x ⊔ edge v y ⊔ edge u x ⊔ edge u y = G := by rw [m_eq, g]
      have subHG : H ≤ G := sub'.trans sub
      have notFit : ¬ Compatible H u v := by
        rintro ⟨c, hc, h⟩
        apply bad
        rw [← hh]
        exact restore_twins hc vx.ne vy.ne xy ux.ne uy.ne huv hx hy hu hv
          (fun i => (h i).symm)
      have cut : H.edgeSet.ncard + 4 = G.edgeSet.ncard := by omega
      have small : Smaller (H.edgeSet.ncard + 4) := by rw [cut]; exact ih
      have stuckPair := residual hh subHG deg mx critical small huv ux.ne vx.ne
        hu hv hx hy notFit
      have hdf : ∀ a b p q, H.Adj a b → H.Adj a p → H.Adj b p → H.Adj a q → H.Adj b q → p = q :=
        fun a b p q ab ap bp aq bq =>
          df a b p q (subHG ab) (subHG ap) (subHG bp) (subHG aq) (subHG bq)
      have hsp := OMA.R_arxiv_2007_06066_R3.sparse stuckPair.1 hdf
      have hdeg_same {t : Fin k} (tu : t ≠ u) (tv : t ≠ v) (tx : t ≠ x) (ty : t ≠ y) :
          G.degree t = H.degree t := by
        rw [degree_eq_ncard, degree_eq_ncard]
        change d G t = d H t
        rw [← hh, off_edge _ tu ty, off_edge _ tu tx, off_edge _ tv ty, off_edge _ tv tx]
      have hx0 : H.degree x = 0 := (degree_eq_ncard H x).trans hx
      have hy0 : H.degree y = 0 := (degree_eq_ncard H y).trans hy
      have no_comm_H : ∀ w, H.Adj u w → H.Adj v w → H.degree w ≠ 3 := by
        intro w huw hvw
        have wu : w ≠ u := huw.ne.symm
        have wv : w ≠ v := hvw.ne.symm
        have wx : w ≠ x := fun h => no_nbr hx u (h ▸ huw)
        have wy : w ≠ y := fun h => no_nbr hy u (h ▸ huw)
        rw [← hdeg_same wu wv wx wy]
        exact no_twin_common_deg3 deg mx critical ih bad huv xy ux (sub vx) uy (sub vy)
          dx dy (subHG huw) (subHG hvw)
      have p : Polarity H u v 0 := by
        intro c hc
        obtain ⟨i, hm, hn, _⟩ := stuckPair.2.2.2.2.2.2.2.2.2.2 c hc
        exact ⟨i, hm, hn⟩
      have l := no_cubic_df two H stuckPair.1 stuckPair.2.1 hdf small huv hu hv p no_comm_H
      have r := no_cubic_df two H stuckPair.1 stuckPair.2.1 hdf small huv.symm hv hu
        (reverse_polarity hu hv (Or.inl rfl) p) (fun w h1 h2 => no_comm_H w h2 h1)
      have hdeg2_H : ∀ a, ((H.neighborFinset a).filter
          (fun t => t ≠ u ∧ t ≠ v ∧ H.degree t = 2)).card ≤ 2 := by
        intro a
        refine le_trans (Finset.card_le_card ?_) (hdeg2 a)
        intro t ht
        obtain ⟨hat, tu, tv, hdt⟩ := Finset.mem_filter.mp ht
        rw [mem_neighborFinset] at hat
        have tx : t ≠ x := by rintro rfl; omega
        have ty : t ≠ y := by rintro rfl; omega
        refine Finset.mem_filter.mpr ⟨(G.mem_neighborFinset a t).mpr (subHG hat), ?_⟩
        rw [hdeg_same tu tv tx ty]
        exact hdt
      have htri_H : ∀ a b c t, H.Adj a b → H.Adj b c → H.Adj a c → H.Adj b t →
          a ≠ u → a ≠ v → t ≠ u → t ≠ v → t ≠ a → H.degree a = 2 → H.degree t ≠ 2 := by
        intro a b c t ab bc ac bt au av tu tv ta da dt
        have ax : a ≠ x := by rintro rfl; omega
        have ay : a ≠ y := by rintro rfl; omega
        have tx : t ≠ x := by rintro rfl; omega
        have ty : t ≠ y := by rintro rfl; omega
        have daG : G.degree a = 2 := (hdeg_same au av ax ay).trans da
        have dtG : G.degree t = 2 := (hdeg_same tu tv tx ty).trans dt
        exact no_tri_deg2_extra deg mx critical ih bad (subHG ab) (subHG bc) (subHG ac)
          (subHG bt) ta daG dtG
      exact one k H u v stuckPair.1 stuckPair.2.1 hdf hsp huv
        stuckPair.2.2.2.1 stuckPair.2.2.2.2.1 stuckPair.2.2.2.2.2.1
        (fun w h => h.elim (l w) (r w))
        stuckPair.2.2.2.2.2.2.2.1
        hdeg2_H htri_H
        stuckPair.2.2.2.2.2.2.2.2.1
        stuckPair.2.2.2.2.2.2.2.2.2.1
        stuckPair.2.2.2.2.2.2.2.2.2.2
    · exact exists_isLinearColoring_of_edgeless G (fun v w e => ne ⟨v, w, e⟩)

theorem main : H1 → H2 → OMA.R_arxiv_2007_06066_R3_H2_R1.H2 := by
  intro one two n G _ _ hd hm ht _ _ _ _
  exact diamond_free_solve one two _ n G rfl hd hm ht

end OMA.R_arxiv_2007_06066_R3_H2_R1_H2_R1
