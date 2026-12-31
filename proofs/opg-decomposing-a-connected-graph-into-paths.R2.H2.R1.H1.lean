import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2_H2_R1

/-
Proof of Lovász's 1968 Path-and-Cycle Decomposition Theorem for
`opg-decomposing-a-connected-graph-into-paths.R2.H2.R1.H1`.

Every finite simple graph `G` on `n` vertices admits an edge-disjoint
decomposition into simple paths and simple cycles with at most `⌊n / 2⌋`
pieces (in fact at most `(u + g) / 2`, where `u` is the number of odd-degree
vertices and `g` is the number of positive even-degree vertices).

Proof outline:
1. Simultaneous Star-Fan Absorption: Given a path-and-cycle decomposition
   `(P', C')` of `G' = G \ B` where `B = {v--w | w ∈ S}` is a star at `v`
   and every neighbor of `v` in `G` is an endpoint of at least one path in `P'`,
   build the directed graph `H` on `N_G(v)` whose arcs come from paths having
   `v` as an internal vertex. By edge-disjointness, every vertex of `H` has
   in-degree at most `1` (and `0` on `S`), so the reachable sets from `S` are
   pairwise disjoint and each contains a stopping path-end. Executing all `|S|`
   rotation chains and final attachments simultaneously absorbs all of `B`
   without increasing the total piece count.
2. All-Odd Base Case (`g = 0`): Peel simple cycles until a forest remains,
   decompose the forest into `u / 2` simple paths (one endpoint per odd vertex),
   and absorb each cycle back using the single-edge extension specialization of
   the star-fan rotation graph (using two distinct sources on the cycle at the
   first step so the unique path ending at the start vertex cannot block both).
3. General Case (strong induction on `(g, |E(G)|)`): When `g ≥ 1`, choose a
   vertex `v` having at least one neighbor in the set `W` of positive-even
   vertices (picking `v ∈ W` if `G[W]` has an edge, else an odd neighbor of `W`),
   delete the star `B = E_W(v)`, apply the induction hypothesis, and absorb `B`
   simultaneously via Star-Fan Absorption.

Author: Xavier Butler (with AI research assistance).
-/

namespace GallaiLovaszR2H2R1H1

open scoped Sym2 Classical

section ListPathsAndCycles

variable {V : Type}

/-- Consecutive undirected edges along a vertex list. -/
private def pathEdges : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | a :: b :: t => s(a, b) :: pathEdges (b :: t)

/-- Edges of a closed cycle represented by its distinct vertex list `[v₀, ..., v_{k-1}]`. -/
private def cycleEdges : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | a :: b :: t => pathEdges (a :: b :: t) ++ [s((a :: b :: t).getLast (by simp), a)]

/-- A list represents a simple path (of length ≥ 1) in `G`. -/
private def IsLPath (G : SimpleGraph V) (p : List V) : Prop :=
  2 ≤ p.length ∧ p.Nodup ∧ ∀ e ∈ pathEdges p, e ∈ G.edgeSet

/-- A list represents a simple cycle (of length ≥ 3) in `G`. -/
private def IsLCycle (G : SimpleGraph V) (c : List V) : Prop :=
  3 ≤ c.length ∧ c.Nodup ∧ ∀ e ∈ cycleEdges c, e ∈ G.edgeSet

/-- All edges appearing in a decomposition `(P, C)` as a list. -/
private def decompEdgeList (P C : List (List V)) : List (Sym2 V) :=
  P.flatMap pathEdges ++ C.flatMap cycleEdges

/-- `(P, C)` is a valid path-and-cycle edge decomposition of `G`. -/
private def IsDecomp [Fintype V] (G : SimpleGraph V) (P C : List (List V)) : Prop :=
  (∀ p ∈ P, IsLPath G p) ∧
  (∀ c ∈ C, IsLCycle G c) ∧
  ((decompEdgeList P C : List (Sym2 V)) : Multiset (Sym2 V)) = G.edgeSet.toFinite.toFinset.val

private lemma pathEdges_nil : pathEdges ([] : List V) = [] := rfl
private lemma pathEdges_singleton (a : V) : pathEdges [a] = [] := rfl
private lemma pathEdges_cons_cons (a b : V) (t : List V) :
    pathEdges (a :: b :: t) = s(a, b) :: pathEdges (b :: t) := rfl

private lemma pathEdges_length (l : List V) : (pathEdges l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      simp only [pathEdges_cons_cons, List.length_cons, ih]
      omega

private lemma pathEdges_append_cons (l : List V) (a : V) (r : List V) :
    pathEdges (l ++ a :: r) = pathEdges (l ++ [a]) ++ pathEdges (a :: r) := by
  induction l with
  | nil => simp [pathEdges]
  | cons x t ih =>
    cases t with
    | nil => simp [pathEdges]
    | cons y rest =>
      change s(x, y) :: pathEdges ((y :: rest) ++ a :: r) =
        s(x, y) :: (pathEdges ((y :: rest) ++ [a]) ++ pathEdges (a :: r))
      rw [ih]

private lemma pathEdges_snoc (l : List V) (hl : l ≠ []) (b : V) :
    pathEdges (l ++ [b]) = pathEdges l ++ [s(l.getLast hl, b)] := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x t ih =>
    cases t with
    | nil => simp [pathEdges]
    | cons y rest =>
      change s(x, y) :: pathEdges ((y :: rest) ++ [b]) =
        s(x, y) :: (pathEdges (y :: rest) ++ [s((x :: y :: rest).getLast hl, b)])
      rw [List.getLast_cons (List.cons_ne_nil y rest), ih (List.cons_ne_nil y rest)]

private lemma pathEdges_reverse (l : List V) :
    pathEdges l.reverse = (pathEdges l).reverse := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      have hne : (b :: r).reverse ≠ [] := by simp
      rw [List.reverse_cons, pathEdges_snoc _ hne a, ih, pathEdges_cons_cons]
      have hlast : (b :: r).reverse.getLast hne = b := by simp
      rw [hlast, Sym2.eq_swap, List.reverse_cons]

private lemma pathEdges_reverse_perm (l : List V) :
    (pathEdges l.reverse).Perm (pathEdges l) := by
  rw [pathEdges_reverse]
  exact List.reverse_perm _

private lemma mem_pathEdges_iff_exists_adj (l : List V) (e : Sym2 V) :
    e ∈ pathEdges l ↔ ∃ i : ℕ, ∃ h : i + 1 < l.length,
      e = s(l[i]'(by omega), l[i + 1]'h) := by
  induction l with
  | nil => simp [pathEdges]
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges]
    | cons b r =>
      rw [pathEdges_cons_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, h, rfl⟩)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨i + 1, by simpa using Nat.succ_lt_succ h, rfl⟩
      · rintro ⟨i, h, rfl⟩
        cases i with
        | zero => left; rfl
        | succ j =>
          right
          exact ⟨j, by simpa using Nat.lt_of_succ_lt_succ h, rfl⟩

private lemma mem_support_of_mem_pathEdges {l : List V} {u v : V}
    (h : s(u, v) ∈ pathEdges l) : u ∈ l ∧ v ∈ l := by
  rw [mem_pathEdges_iff_exists_adj] at h
  rcases h with ⟨i, hi, heq⟩
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨List.getElem_mem _, List.getElem_mem _⟩
  · exact ⟨List.getElem_mem _, List.getElem_mem _⟩

private lemma mem_support_of_mem_cycleEdges {c : List V} {u v : V}
    (h : s(u, v) ∈ cycleEdges c) : u ∈ c ∧ v ∈ c := by
  cases c with
  | nil => simp [cycleEdges] at h
  | cons a t =>
    cases t with
    | nil => simp [cycleEdges] at h
    | cons b r =>
      simp only [cycleEdges, List.mem_append, List.mem_singleton] at h
      rcases h with h1 | h2
      · exact mem_support_of_mem_pathEdges h1
      · rw [Sym2.eq_iff] at h2
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨List.getLast_mem _, List.mem_cons_self⟩
        · exact ⟨List.mem_cons_self, List.getLast_mem _⟩

/- Bridge from `IsLPath` / `IsLCycle` to `SimpleGraph.Path` and `SimpleGraph.Walk.IsCycle`. -/

private def listToWalk (G : SimpleGraph V) :
    (l : List V) → (hl : l ≠ []) → (∀ e ∈ pathEdges l, e ∈ G.edgeSet) →
      G.Walk (l.head hl) (l.getLast hl)
  | [], hl, _ => absurd rfl hl
  | [_], _, _ => .nil
  | a :: b :: t, _, hadj =>
    let hab : G.Adj a b := hadj s(a, b) (by simp [pathEdges])
    let rest := listToWalk G (b :: t) (by simp) (fun e he => hadj e (by simp [pathEdges, he]))
    .cons hab rest

private lemma listToWalk_support (G : SimpleGraph V) (l : List V) (hl : l ≠ [])
    (hadj : ∀ e ∈ pathEdges l, e ∈ G.edgeSet) :
    (listToWalk G l hl hadj).support = l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      simp only [listToWalk]
      exact congrArg (a :: ·) (ih (by simp) _)

private lemma listToWalk_edges (G : SimpleGraph V) (l : List V) (hl : l ≠ [])
    (hadj : ∀ e ∈ pathEdges l, e ∈ G.edgeSet) :
    (listToWalk G l hl hadj).edges = pathEdges l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      simp only [listToWalk, pathEdges_cons_cons]
      exact congrArg (s(a, b) :: ·) (ih (by simp) _)

private lemma listToWalk_isPath (G : SimpleGraph V) (l : List V) (hl : l ≠ [])
    (hnodup : l.Nodup) (hadj : ∀ e ∈ pathEdges l, e ∈ G.edgeSet) :
    (listToWalk G l hl hadj).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, listToWalk_support]
  exact hnodup

private def lpathToSigma (G : SimpleGraph V) (p : List V) (hp : IsLPath G p) :
    Σ u v, G.Path u v :=
  have hne : p ≠ [] := by
    intro h; rw [h] at hp; exact absurd hp.1 (by simp)
  ⟨p.head hne, p.getLast hne,
    ⟨listToWalk G p hne hp.2.2, listToWalk_isPath G p hne hp.2.1 hp.2.2⟩⟩

private lemma lpathToSigma_edges (G : SimpleGraph V) (p : List V) (hp : IsLPath G p) :
    (lpathToSigma G p hp).2.2.val.edges = pathEdges p := by
  unfold lpathToSigma
  exact listToWalk_edges G p _ hp.2.2

private lemma exists_lcycle_sigma (G : SimpleGraph V) (c : List V) (hc : IsLCycle G c) :
    ∃ s : Σ u, {w : G.Walk u u // w.IsCycle}, s.2.val.edges = cycleEdges c := by
  cases c with
  | nil => exact absurd hc.1 (by simp)
  | cons a t =>
    cases t with
    | nil => exact absurd hc.1 (by simp)
    | cons b r =>
      rcases hc with ⟨hlen, hnodup, hadj⟩
      have hne : a :: b :: r ≠ [] := List.cons_ne_nil _ _
      have hpathAdj : ∀ e ∈ pathEdges (a :: b :: r), e ∈ G.edgeSet :=
        fun e he => hadj e (by simp [cycleEdges, he])
      have hclose : G.Adj ((a :: b :: r).getLast hne) a :=
        hadj s((a :: b :: r).getLast hne, a) (by simp [cycleEdges])
      let pWalk : G.Walk a ((a :: b :: r).getLast hne) := listToWalk G (a :: b :: r) hne hpathAdj
      let w : G.Walk a a := pWalk.append (.cons hclose .nil)
      have hw_edges : w.edges = cycleEdges (a :: b :: r) := by
        have h1 : w.edges = pWalk.edges ++ (SimpleGraph.Walk.cons hclose SimpleGraph.Walk.nil).edges :=
          SimpleGraph.Walk.edges_append pWalk _
        rw [h1]
        have h2 : pWalk.edges = pathEdges (a :: b :: r) := listToWalk_edges G (a :: b :: r) hne hpathAdj
        rw [h2]
        rfl
      have hw_supp : w.support = (a :: b :: r) ++ [a] := by
        have h1 : w.support = pWalk.support ++ (SimpleGraph.Walk.cons hclose SimpleGraph.Walk.nil).support.tail :=
          SimpleGraph.Walk.support_append pWalk _
        rw [h1]
        have h2 : pWalk.support = a :: b :: r := listToWalk_support G (a :: b :: r) hne hpathAdj
        rw [h2]
        rfl
      have hne_nil : w ≠ SimpleGraph.Walk.nil := by
        intro hnil
        have := congrArg List.length hw_edges
        rw [hnil] at this
        simp [cycleEdges, pathEdges_length] at this
      have hsupp_tail : w.support.tail.Nodup := by
        rw [hw_supp]
        change ((b :: r) ++ [a]).Nodup
        have hbr_nodup : (b :: r).Nodup := (List.nodup_cons.mp hnodup).2
        have ha_not : a ∉ b :: r := (List.nodup_cons.mp hnodup).1
        rw [List.nodup_append]
        exact ⟨hbr_nodup, List.nodup_singleton a, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; intro h; exact ha_not (h ▸ hx)⟩
      have hedges_nodup : w.edges.Nodup := by
        rw [hw_edges]
        have hpe_nodup : (pathEdges (a :: b :: r)).Nodup := by
          rw [← listToWalk_edges G (a :: b :: r) hne hpathAdj]
          exact (listToWalk_isPath G (a :: b :: r) hne hnodup hpathAdj).edges_nodup
        rw [cycleEdges, List.nodup_append]
        refine ⟨hpe_nodup, List.nodup_singleton _, fun e he e' he' => ?_⟩
        simp only [List.mem_singleton] at he'
        subst he'
        intro heq
        subst heq
        rw [mem_pathEdges_iff_exists_adj] at he
        rcases he with ⟨i, hi, heq⟩
        have hlast_idx : (a :: b :: r).getLast hne = (a :: b :: r)[(a :: b :: r).length - 1]'(by simp) :=
          List.getLast_eq_getElem hne
        rw [hlast_idx, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · change (a :: b :: r)[0]'(by simp) = (a :: b :: r)[i + 1]'hi at h2
          have := hnodup.getElem_inj_iff.mp h2
          omega
        · change (a :: b :: r)[0]'(by simp) = (a :: b :: r)[i]'(by omega) at h2
          have hi0 : 0 = i := hnodup.getElem_inj_iff.mp h2
          have hi1 : (a :: b :: r).length - 1 = i + 1 := hnodup.getElem_inj_iff.mp h1
          omega
      exact ⟨⟨a, ⟨w, { edges_nodup := hedges_nodup, ne_nil := hne_nil, support_nodup := hsupp_tail }⟩⟩,
        hw_edges⟩

private theorem bridge_decomp [Fintype V] (J : SimpleGraph V)
    (P C : List (List V)) (hD : IsDecomp J P C)
    (hbound : 2 * (P.length + C.length) ≤ Fintype.card V + 1) :
    ∃ (P' : List (Σ u v, J.Path u v)) (C' : List (Σ u, {w : J.Walk u u // w.IsCycle})),
      2 * (P'.length + C'.length) ≤ Fintype.card V + 1 ∧
      ((P'.flatMap (fun p => p.2.2.val.edges) ++ C'.flatMap (fun c => c.2.val.edges) : List _) :
        Multiset _) = J.edgeSet.toFinite.toFinset.val := by
  let P' : List (Σ u v, J.Path u v) := P.attach.map (fun ⟨p, hp⟩ => lpathToSigma J p (hD.1 p hp))
  let C' : List (Σ u, {w : J.Walk u u // w.IsCycle}) :=
    C.attach.map (fun ⟨c, hc⟩ => Classical.choose (exists_lcycle_sigma J c (hD.2.1 c hc)))
  refine ⟨P', C', ?_, ?_⟩
  · simpa [P', C'] using hbound
  · have hPeq : P'.flatMap (fun p => p.2.2.val.edges) = P.flatMap pathEdges := by
      simp only [P', List.flatMap_map]
      trans P.attach.flatMap (fun x => pathEdges x.1)
      · congr 1; funext ⟨p, hp⟩; exact lpathToSigma_edges J p (hD.1 p hp)
      · rw [← List.flatMap_map, List.map_attach_eq_pmap]
        simp
    have hCeq : C'.flatMap (fun c => c.2.val.edges) = C.flatMap cycleEdges := by
      simp only [C', List.flatMap_map]
      trans C.attach.flatMap (fun x => cycleEdges x.1)
      · congr 1; funext ⟨c, hc⟩; exact Classical.choose_spec (exists_lcycle_sigma J c (hD.2.1 c hc))
      · rw [← List.flatMap_map, List.map_attach_eq_pmap]
        simp
    rw [hPeq, hCeq]
    exact hD.2.2

end ListPathsAndCycles

section ParityAndSplitting

noncomputable section

variable {V : Type}

/-- Count of edges in an edge list `es` incident to vertex `x`. -/
private def incCount (es : List (Sym2 V)) (x : V) : ℕ :=
  (es.filter (fun e => decide (x ∈ e))).length

private lemma incCount_nil (x : V) : incCount ([] : List (Sym2 V)) x = 0 := rfl

private lemma incCount_cons (e : Sym2 V) (es : List (Sym2 V)) (x : V) :
    incCount (e :: es) x = (if x ∈ e then 1 else 0) + incCount es x := by
  unfold incCount
  by_cases hx : x ∈ e <;> simp [hx, Nat.add_comm]

private lemma incCount_append (es₁ es₂ : List (Sym2 V)) (x : V) :
    incCount (es₁ ++ es₂) x = incCount es₁ x + incCount es₂ x := by
  unfold incCount
  rw [List.filter_append, List.length_append]

private lemma incCount_flatMap {α : Type} (L : List α) (f : α → List (Sym2 V)) (x : V) :
    incCount (L.flatMap f) x = (L.map (fun a => incCount (f a) x)).sum := by
  induction L with
  | nil => simp [incCount]
  | cons a t ih =>
    simp only [List.flatMap_cons, incCount_append, List.map_cons, List.sum_cons, ih]

private lemma incCount_perm {es₁ es₂ : List (Sym2 V)} (h : es₁.Perm es₂) (x : V) :
    incCount es₁ x = incCount es₂ x := by
  unfold incCount
  exact (h.filter _).length_eq

/-- For a nodup list `p` of length ≥ 2, the incidence count of `x` in `pathEdges p` is:
`1` if `x` is an endpoint, `2` if `x` is internal, `0` if `x ∉ p`. -/
private lemma incCount_pathEdges {p : List V} (hlen : 2 ≤ p.length) (hnodup : p.Nodup) (x : V) :
    incCount (pathEdges p) x =
      (if x = p.head (by intro h; rw [h] at hlen; simp at hlen) then 1 else 0) +
      (if x = p.getLast (by intro h; rw [h] at hlen; simp at hlen) then 1 else 0) +
      (if x ∈ p ∧ x ≠ p.head (by intro h; rw [h] at hlen; simp at hlen) ∧
          x ≠ p.getLast (by intro h; rw [h] at hlen; simp at hlen) then 2 else 0) := by
  induction p with
  | nil => simp at hlen
  | cons a t ih =>
    cases t with
    | nil => simp at hlen
    | cons b r =>
      rcases List.nodup_cons.mp hnodup with ⟨ha_not, hbr_nodup⟩
      cases r with
      | nil =>
        have hab : a ≠ b := fun h => ha_not (h ▸ List.mem_cons_self)
        simp only [pathEdges_cons_cons, pathEdges_singleton, incCount_cons, incCount_nil,
          List.head_cons, List.getLast_cons (List.cons_ne_nil b []), List.getLast_singleton,
          Sym2.mem_iff, List.mem_cons, List.not_mem_nil, or_false]
        by_cases hxa : x = a
        · subst hxa; simp [hab]
        · by_cases hxb : x = b
          · subst hxb; simp [Ne.symm hab]
          · simp [hxa, hxb]
      | cons c rest =>
        have hbr_len : 2 ≤ (b :: c :: rest).length := by simp
        have hih := ih hbr_len hbr_nodup
        rw [pathEdges_cons_cons, incCount_cons, hih]
        have hab : a ≠ b := fun h => ha_not (h ▸ List.mem_cons_self)
        have ha_not_cr : a ∉ c :: rest := fun h => ha_not (List.mem_cons_of_mem _ h)
        have hb_not_cr : b ∉ c :: rest := (List.nodup_cons.mp hbr_nodup).1
        have ha_last : a ≠ (c :: rest).getLast (List.cons_ne_nil c rest) :=
          fun h => ha_not_cr (h ▸ List.getLast_mem _)
        have hb_last : b ≠ (c :: rest).getLast (List.cons_ne_nil c rest) :=
          fun h => hb_not_cr (h ▸ List.getLast_mem _)
        simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b (c :: rest)),
          List.getLast_cons (List.cons_ne_nil c rest), Sym2.mem_iff, List.mem_cons]
        by_cases hxa : x = a
        · subst hxa
          simp [hab, ha_last]
          exact ⟨fun h => ha_not_cr (h ▸ List.mem_cons_self),
            fun h => ha_not_cr (List.mem_cons_of_mem _ h)⟩
        · by_cases hxb : x = b
          · subst hxb
            simp [Ne.symm hab, hb_last]
          · by_cases hxl : x = (c :: rest).getLast (List.cons_ne_nil c rest)
            · subst hxl
              simp [Ne.symm ha_last, Ne.symm hb_last]
            · by_cases hxm : x ∈ c :: rest
              · simp [hxa, hxb, hxl]
              · simp [hxa, hxb, hxl]

/-- For a simple cycle `c`, every vertex has even incidence count (0 or 2). -/
private lemma even_incCount_cycleEdges {c : List V} (hlen : 3 ≤ c.length) (hnodup : c.Nodup)
    (x : V) : Even (incCount (cycleEdges c) x) := by
  cases c with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b r =>
      have hne : a :: b :: r ≠ [] := List.cons_ne_nil _ _
      have hbr : b :: r ≠ [] := List.cons_ne_nil _ _
      have hlen2 : 2 ≤ (a :: b :: r).length := by omega
      have hne_al : a ≠ (b :: r).getLast hbr := by
        rcases List.nodup_cons.mp hnodup with ⟨ha_not, _⟩
        exact fun h => ha_not (h ▸ List.getLast_mem _)
      simp only [cycleEdges, incCount_append, incCount_cons, incCount_nil, Sym2.mem_iff]
      rw [incCount_pathEdges hlen2 hnodup x]
      simp only [List.head_cons, List.getLast_cons hbr]
      by_cases hxa : x = a
      · subst hxa; simp [hne_al]
      · by_cases hxl : x = (b :: r).getLast hbr
        · subst hxl; simp [Ne.symm hne_al]
        · by_cases hxm : x ∈ a :: b :: r
          · simp [hxa, hxl, hxm]
          · simp [hxa, hxl, hxm]

/-- Whether a path `p` (assumed length ≥ 2) has `x` as its left (`false`) or right (`true`) endpoint. -/
private def pathEnd (p : List V) (hp : p ≠ []) (side : Bool) : V :=
  if side then p.getLast hp else p.head hp

/-- Number of path-ends of `P` located at vertex `x`. -/
private def endCount (P : List (List V)) (x : V) : ℕ :=
  (P.map (fun p =>
    match p with
    | [] => 0
    | a :: t => (if x = a then 1 else 0) + (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0))).sum

private lemma endCount_eq_card_ends (P : List (List V)) (hP : ∀ p ∈ P, 2 ≤ p.length) (x : V) :
    endCount P x = (Finset.univ.filter (fun ps : Fin P.length × Bool =>
      pathEnd (P[ps.1.val]'ps.1.isLt)
        (by have := hP _ (List.getElem_mem ps.1.isLt); intro h; rw [h] at this; simp at this)
        ps.2 = x)).card := by
  induction P with
  | nil => simp [endCount]
  | cons p ps ih =>
    have hp2 : 2 ≤ p.length := hP p List.mem_cons_self
    have hps2 : ∀ q ∈ ps, 2 ≤ q.length := fun q hq => hP q (List.mem_cons_of_mem _ hq)
    cases p with
    | nil => simp at hp2
    | cons a t =>
      change ((if x = a then 1 else 0) +
        (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0)) + endCount ps x = _
      rw [ih hps2]
      have hcard :
          (Finset.univ.filter (fun q : Fin ((a :: t) :: ps).length × Bool =>
            pathEnd (((a :: t) :: ps)[q.1.val]'q.1.isLt)
              (by have := hP _ (List.getElem_mem q.1.isLt); intro h; rw [h] at this; simp at this)
              q.2 = x)).card =
          ((if x = a then 1 else 0) +
            (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0)) +
          (Finset.univ.filter (fun q : Fin ps.length × Bool =>
            pathEnd (ps[q.1.val]'q.1.isLt)
              (by have := hps2 _ (List.getElem_mem q.1.isLt); intro h; rw [h] at this; simp at this)
              q.2 = x)).card := by
        rw [Finset.card_filter, Finset.card_filter]
        rw [Fintype.sum_prod_type]
        change (∑ i : Fin (ps.length + 1), ∑ b : Bool,
          if pathEnd (((a :: t) :: ps)[i.val]'i.isLt) _ b = x then 1 else 0) = _
        rw [Fin.sum_univ_succ, Fintype.sum_prod_type]
        congr 1
        · simp only [Fin.val_zero, List.getElem_cons_zero, Fintype.sum_bool, pathEnd,
            List.head_cons, ↓reduceIte]
          by_cases h1 : x = a <;> by_cases h2 : x = (a :: t).getLast (List.cons_ne_nil _ _) <;>
            simp [h1, h2, eq_comm, Nat.add_comm]
      exact hcard.symm

/-- Incidence count of `x` in `G.edgeFinset.val` equals `G.degree x`. -/
private lemma incCount_edgeFinset [Fintype V] (G : SimpleGraph V) (es : List (Sym2 V))
    (hes : (es : Multiset (Sym2 V)) = G.edgeSet.toFinite.toFinset.val) (x : V) :
    incCount es x = G.degree x := by
  have h1 : (incCount es x : ℕ) =
      (Multiset.filter (fun e : Sym2 V => x ∈ e) (es : Multiset (Sym2 V))).card := by
    unfold incCount
    rw [Multiset.filter_coe, Multiset.coe_card]
  rw [h1, hes]
  have h2 : (Multiset.filter (fun e : Sym2 V => x ∈ e) G.edgeSet.toFinite.toFinset.val).card =
      (G.edgeSet.toFinite.toFinset.filter (fun e : Sym2 V => x ∈ e)).card := rfl
  rw [h2]
  have h3 : G.edgeSet.toFinite.toFinset.filter (fun e : Sym2 V => x ∈ e) = G.incidenceFinset x := by
    ext e
    simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
  rw [h3, SimpleGraph.card_incidenceFinset_eq_degree]

/-- Degree parity in any valid decomposition: `G.degree x ≡ endCount P x (mod 2)`. -/
private lemma degree_parity_endCount [Fintype V] {G : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G P C) (x : V) :
    G.degree x % 2 = endCount P x % 2 := by
  rw [← incCount_edgeFinset G (decompEdgeList P C) hD.2.2 x]
  unfold decompEdgeList
  rw [incCount_append, incCount_flatMap, incCount_flatMap]
  have hCeven : Even (C.map (fun c => incCount (cycleEdges c) x)).sum := by
    have hall : ∀ c ∈ C, Even (incCount (cycleEdges c) x) := fun c hc =>
      even_incCount_cycleEdges (hD.2.1 c hc).1 (hD.2.1 c hc).2.1 x
    clear hD
    induction C with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hall c List.mem_cons_self).add (ih fun c' hc' => hall c' (List.mem_cons_of_mem _ hc'))
  have hPmod : (P.map (fun p => incCount (pathEdges p) x)).sum % 2 = endCount P x % 2 := by
    have hall : ∀ p ∈ P, IsLPath G p := hD.1
    clear hD hCeven
    induction P with
    | nil => simp [endCount]
    | cons p ps ih =>
      have hp := hall p List.mem_cons_self
      have hps := ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      cases p with
      | nil => exact absurd hp.1 (by simp)
      | cons a t =>
        change (incCount (pathEdges (a :: t)) x +
          (ps.map (fun p => incCount (pathEdges p) x)).sum) % 2 =
          (((if x = a then 1 else 0) +
            (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0)) +
            endCount ps x) % 2
        have hinc := incCount_pathEdges hp.1 hp.2.1 x
        simp only [List.head_cons] at hinc
        have hhead_mod : incCount (pathEdges (a :: t)) x % 2 =
            ((if x = a then 1 else 0) +
              (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0)) % 2 := by
          rw [hinc]
          by_cases h1 : x = a <;>
            by_cases h2 : x = (a :: t).getLast (List.cons_ne_nil _ _) <;>
            by_cases h3 : x ∈ a :: t <;>
            simp [h1, h2, h3]
        omega
  rcases hCeven with ⟨k, hk⟩
  omega

/-- Every odd-degree vertex has at least one path endpoint in any valid decomposition. -/
private lemma endCount_pos_of_odd_degree [Fintype V] {G : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G P C) {x : V} (hodd : Odd (G.degree x)) :
    1 ≤ endCount P x := by
  have hpar := degree_parity_endCount hD x
  rcases hodd with ⟨k, hk⟩
  omega

/-- In any valid decomposition, the combined edge list is duplicate-free (`Nodup`). -/
private lemma decompEdgeList_nodup [Fintype V] {G : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G P C) : (decompEdgeList P C).Nodup := by
  rw [← Multiset.coe_nodup, hD.2.2]
  exact G.edgeSet.toFinite.toFinset.nodup

/-- Splitting a path `p` at an internal vertex `v`: `p = L ++ v :: R` with `L ≠ []` and `R ≠ []`. -/
private lemma split_internal_vertex {p : List V} (hne : p ≠ [])
    {v : V} (hv : v ∈ p) (hhead : v ≠ p.head hne) (hlast : v ≠ p.getLast hne) :
    ∃ L R : List V, L ≠ [] ∧ R ≠ [] ∧ p = L ++ v :: R := by
  obtain ⟨L, R, rfl⟩ := List.append_of_mem hv
  refine ⟨L, R, ?_, ?_, rfl⟩
  · intro hL; subst hL; exact hhead rfl
  · intro hR; subst hR
    have : (L ++ [v]).getLast hne = v := List.getLast_append_singleton L
    exact hlast this.symm

private lemma pathEdges_cons_ne_nil (v : V) (R : List V) (hR : R ≠ []) :
    pathEdges (v :: R) = s(v, R.head hR) :: pathEdges R := by
  cases R with
  | nil => exact absurd rfl hR
  | cons r0 rs => rfl

/-- Reversing the left half `L` of `L ++ v :: R` keeps `Nodup`, keeps the same right half,
and replaces edge `s(L.getLast, v)` with `s(L.head, v)` in the edge multiset. -/
private lemma rotate_left_edges (L R : List V) (hL : L ≠ []) (v : V) :
    (pathEdges (L.reverse ++ v :: R) : Multiset (Sym2 V)) + {s(L.getLast hL, v)} =
    (pathEdges (L ++ v :: R) : Multiset (Sym2 V)) + {s(L.head hL, v)} := by
  have hLr : L.reverse ≠ [] := by simpa using hL
  rw [pathEdges_append_cons L.reverse v R, pathEdges_append_cons L v R]
  rw [pathEdges_snoc L.reverse hLr v, pathEdges_snoc L hL v]
  have hlast_rev : L.reverse.getLast hLr = L.head hL := List.getLast_reverse hLr
  rw [hlast_rev]
  have hperm : (pathEdges L.reverse : Multiset (Sym2 V)) = (pathEdges L : Multiset (Sym2 V)) :=
    Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm L)
  simp only [← Multiset.coe_add, hperm, Multiset.coe_singleton]
  ac_rfl

/-- Reversing the right half `R` of `L ++ v :: R` replaces edge `s(v, R.head)` with `s(v, R.getLast)`. -/
private lemma rotate_right_edges (L R : List V) (hR : R ≠ []) (v : V) :
    (pathEdges (L ++ v :: R.reverse) : Multiset (Sym2 V)) + {s(v, R.head hR)} =
    (pathEdges (L ++ v :: R) : Multiset (Sym2 V)) + {s(v, R.getLast hR)} := by
  have hRr : R.reverse ≠ [] := by simpa using hR
  rw [pathEdges_append_cons L v R.reverse, pathEdges_append_cons L v R]
  rw [pathEdges_cons_ne_nil v R hR, pathEdges_cons_ne_nil v R.reverse hRr, List.head_reverse hRr]
  have hperm : (pathEdges R.reverse : Multiset (Sym2 V)) = (pathEdges R : Multiset (Sym2 V)) :=
    Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm R)
  have hcons1 : ((s(v, R.getLast hR) :: pathEdges R.reverse : List (Sym2 V)) : Multiset (Sym2 V)) =
      {s(v, R.getLast hR)} + (pathEdges R.reverse : Multiset (Sym2 V)) := by
    rw [Multiset.singleton_add]; rfl
  have hcons2 : ((s(v, R.head hR) :: pathEdges R : List (Sym2 V)) : Multiset (Sym2 V)) =
      {s(v, R.head hR)} + (pathEdges R : Multiset (Sym2 V)) := by
    rw [Multiset.singleton_add]; rfl
  simp only [← Multiset.coe_add, hcons1, hcons2, hperm]
  ac_rfl

/-- Reversing both halves `L` and `R` simultaneously replaces `{s(L.getLast, v), s(v, R.head)}`
with `{s(L.head, v), s(v, R.getLast)}`. -/
private lemma rotate_both_edges (L R : List V) (hL : L ≠ []) (hR : R ≠ []) (v : V) :
    (pathEdges (L.reverse ++ v :: R.reverse) : Multiset (Sym2 V)) +
        {s(L.getLast hL, v)} + {s(v, R.head hR)} =
    (pathEdges (L ++ v :: R) : Multiset (Sym2 V)) +
        {s(L.head hL, v)} + {s(v, R.getLast hR)} := by
  have h1 := rotate_left_edges L R.reverse hL v
  have h2 := rotate_right_edges L R hR v
  calc
    (pathEdges (L.reverse ++ v :: R.reverse) : Multiset (Sym2 V)) +
        {s(L.getLast hL, v)} + {s(v, R.head hR)}
      = ((pathEdges (L ++ v :: R.reverse) : Multiset (Sym2 V)) + {s(L.head hL, v)}) +
        {s(v, R.head hR)} := by rw [h1]
    _ = ((pathEdges (L ++ v :: R.reverse) : Multiset (Sym2 V)) + {s(v, R.head hR)}) +
        {s(L.head hL, v)} := by ac_rfl
    _ = ((pathEdges (L ++ v :: R) : Multiset (Sym2 V)) + {s(v, R.getLast hR)}) +
        {s(L.head hL, v)} := by rw [h2]
    _ = (pathEdges (L ++ v :: R) : Multiset (Sym2 V)) +
        {s(L.head hL, v)} + {s(v, R.getLast hR)} := by ac_rfl

private lemma nodup_rotate_sides {L R : List V} {v : V}
    (h : (L ++ v :: R).Nodup) (revL revR : Bool) :
    ((if revL then L.reverse else L) ++ v :: (if revR then R.reverse else R)).Nodup := by
  rw [List.nodup_append] at h ⊢
  rcases h with ⟨hL, hvR, hdisj⟩
  rcases List.nodup_cons.mp hvR with ⟨hv_not, hR⟩
  refine ⟨?_, ?_, ?_⟩
  · cases revL <;> simpa using hL
  · rw [List.nodup_cons]
    cases revR <;> simp [hv_not, hR]
  · intro a ha b hb
    have ha' : a ∈ L := by cases revL <;> simpa using ha
    have hb' : b ∈ v :: R := by cases revR <;> simpa using hb
    exact hdisj a ha' b hb'

end

end ParityAndSplitting

/- Section 3: Rotation Graph, Predecessor Uniqueness, Disjoint Reachability, and Chains -/
section RotationGraph

open scoped Classical

variable {V : Type}

private lemma split_unique_of_nodup {L₁ R₁ L₂ R₂ : List V} {v : V}
    (hnodup : (L₁ ++ v :: R₁).Nodup) (heq : L₁ ++ v :: R₁ = L₂ ++ v :: R₂) :
    L₁ = L₂ ∧ R₁ = R₂ := by
  have hlen : L₁.length = L₂.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hget : (L₁ ++ v :: R₁)[L₁.length]'(by simp) = (L₂ ++ v :: R₂)[L₁.length]'(by simp; omega) := by
        simp only [heq]
      rw [List.getElem_append_right (Nat.le_refl _)] at hget
      rw [List.getElem_append_left hlt] at hget
      simp only [Nat.sub_self, List.getElem_cons_zero] at hget
      have hvL₂ : v ∈ L₂ := by rw [hget]; exact List.getElem_mem hlt
      rw [heq, List.nodup_append] at hnodup
      exact hnodup.2.2 v hvL₂ v List.mem_cons_self rfl
    · have hget : (L₁ ++ v :: R₁)[L₂.length]'(by simp; omega) = (L₂ ++ v :: R₂)[L₂.length]'(by simp) := by
        simp only [heq]
      rw [List.getElem_append_left hgt] at hget
      rw [List.getElem_append_right (Nat.le_refl _)] at hget
      simp only [Nat.sub_self, List.getElem_cons_zero] at hget
      have hvL₁ : v ∈ L₁ := by rw [← hget]; exact List.getElem_mem hgt
      rw [List.nodup_append] at hnodup
      exact hnodup.2.2 v hvL₁ v List.mem_cons_self rfl
  have ⟨hL, hvR⟩ := List.append_inj heq hlen
  exact ⟨hL, List.cons.inj hvR |>.2⟩

private lemma nodup_flatMap_getElem_eq {α β : Type} {L : List α} {f : α → List β}
    (hnd : (L.flatMap f).Nodup) {i j : Fin L.length} {x : β}
    (hi : x ∈ f (L[i.val]'i.isLt)) (hj : x ∈ f (L[j.val]'j.isLt)) :
    i = j := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        simp only [Fin.val_zero, List.getElem_cons_zero] at hi
        simp only [Fin.val_succ, List.getElem_cons_succ] at hj
        have hmem : x ∈ t.flatMap f := List.mem_flatMap.mpr ⟨t[j'.val]'j'.isLt, List.getElem_mem j'.isLt, hj⟩
        exact absurd rfl (hnd.2.2 x hi x hmem)
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.val_succ, List.getElem_cons_succ] at hi
        simp only [Fin.val_zero, List.getElem_cons_zero] at hj
        have hmem : x ∈ t.flatMap f := List.mem_flatMap.mpr ⟨t[i'.val]'i'.isLt, List.getElem_mem i'.isLt, hi⟩
        exact absurd rfl (hnd.2.2 x hj x hmem)
      | succ j' =>
        simp only [Fin.val_succ, List.getElem_cons_succ] at hi hj
        congr 1
        exact ih hnd.2.1 hi hj

/-- `v` is strictly internal to path `p`. -/
private def isInternal (p : List V) (v : V) : Prop :=
  v ∈ p ∧ ∀ h : p ≠ [], v ≠ p.head h ∧ v ≠ p.getLast h

private lemma isInternal_ne_nil {p : List V} {v : V} (h : isInternal p v) : p ≠ [] := by
  intro hp; subst hp; simp [isInternal] at h

private noncomputable def splitAtV (p : List V) (v : V) (h : isInternal p v) : List V × List V :=
  let hne := isInternal_ne_nil h
  let hex := split_internal_vertex hne h.1 (h.2 hne).1 (h.2 hne).2
  (Classical.choose hex, Classical.choose (Classical.choose_spec hex))

private lemma splitAtV_spec (p : List V) (v : V) (h : isInternal p v) :
    (splitAtV p v h).1 ≠ [] ∧ (splitAtV p v h).2 ≠ [] ∧
    p = (splitAtV p v h).1 ++ v :: (splitAtV p v h).2 := by
  unfold splitAtV
  exact Classical.choose_spec (Classical.choose_spec
    (split_internal_vertex (isInternal_ne_nil h) h.1 (h.2 (isInternal_ne_nil h)).1 (h.2 (isInternal_ne_nil h)).2))

private lemma splitAtV_left_ne (p : List V) (v : V) (h : isInternal p v) : (splitAtV p v h).1 ≠ [] :=
  (splitAtV_spec p v h).1

private lemma splitAtV_right_ne (p : List V) (v : V) (h : isInternal p v) : (splitAtV p v h).2 ≠ [] :=
  (splitAtV_spec p v h).2.1

private lemma splitAtV_eq (p : List V) (v : V) (h : isInternal p v) :
    p = (splitAtV p v h).1 ++ v :: (splitAtV p v h).2 :=
  (splitAtV_spec p v h).2.2

private lemma length_ge_two_ne_nil {p : List V} (h : 2 ≤ p.length) : p ≠ [] := by
  intro hp; subst hp; simp at h

/-- Endpoint of path `P[e.1]` on side `e.2` (`false` = head, `true` = getLast). -/
private def endPt (P : List (List V)) (hP : ∀ p ∈ P, 2 ≤ p.length)
    (e : Fin P.length × Bool) : V :=
  pathEnd (P[e.1.val]'e.1.isLt) (length_ge_two_ne_nil (hP _ (List.getElem_mem e.1.isLt))) e.2

/-- Opposite endpoint of path `P[e.1]` from side `e.2`. -/
private def otherEndPt (P : List (List V)) (hP : ∀ p ∈ P, 2 ≤ p.length)
    (e : Fin P.length × Bool) : V :=
  endPt P hP (e.1, !e.2)

private lemma endPt_ne_otherEndPt {P : List (List V)} {hP : ∀ p ∈ P, 2 ≤ p.length}
    (hnd : ∀ p ∈ P, p.Nodup) (e : Fin P.length × Bool) :
    endPt P hP e ≠ otherEndPt P hP e := by
  have hpnd := hnd _ (List.getElem_mem e.1.isLt)
  have hplen := hP _ (List.getElem_mem e.1.isLt)
  have hhead_ne_last_aux : ∀ (p : List V) (h2 : 2 ≤ p.length), p.Nodup →
      p.head (length_ge_two_ne_nil h2) ≠ p.getLast (length_ge_two_ne_nil h2) := by
    intro p h2 hndp
    cases p with
    | nil => simp at h2
    | cons a t =>
      cases t with
      | nil => simp at h2
      | cons b r =>
        simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b r)]
        intro heq
        have hmem : a ∈ b :: r := by rw [heq]; exact List.getLast_mem _
        exact (List.nodup_cons.mp hndp).1 hmem
  have hhead_ne_last := hhead_ne_last_aux (P[e.1.val]'e.1.isLt) hplen hpnd
  cases hb : e.2 <;> simp [endPt, otherEndPt, pathEnd, hb, hhead_ne_last, Ne.symm hhead_ne_last]

private lemma endCount_eq_card_endPt (P : List (List V)) (hP : ∀ p ∈ P, 2 ≤ p.length) (x : V) :
    endCount P x = (Finset.univ.filter (fun e : Fin P.length × Bool => endPt P hP e = x)).card :=
  endCount_eq_card_ends P hP x

/-- Target vertex of the rotation arc out of path-end `e` around pivot `v` (if `v` is internal). -/
private noncomputable def arcTarget (P : List (List V)) (v : V)
    (e : Fin P.length × Bool) : Option V :=
  let p := P[e.1.val]'e.1.isLt
  if h : isInternal p v then
    let lr := splitAtV p v h
    if e.2 then some (lr.2.head (splitAtV_right_ne p v h))
    else some (lr.1.getLast (splitAtV_left_ne p v h))
  else none

private lemma arcTarget_isSome_iff (P : List (List V)) (v : V) (e : Fin P.length × Bool) :
    (arcTarget P v e).isSome ↔ isInternal (P[e.1.val]'e.1.isLt) v := by
  unfold arcTarget
  by_cases h : isInternal (P[e.1.val]'e.1.isLt) v
  · cases e.2 <;> simp [h]
  · simp [h]

private lemma arcTarget_eq_some_internal {P : List (List V)} {v : V} {e : Fin P.length × Bool}
    {y : V} (h : arcTarget P v e = some y) :
    isInternal (P[e.1.val]'e.1.isLt) v := by
  have : (arcTarget P v e).isSome := by simp [h]
  exact (arcTarget_isSome_iff P v e).mp this

private lemma arcTarget_edge_mem {P : List (List V)} {v : V} {e : Fin P.length × Bool}
    {y : V} (h : arcTarget P v e = some y) :
    s(v, y) ∈ pathEdges (P[e.1.val]'e.1.isLt) := by
  have hint := arcTarget_eq_some_internal h
  unfold arcTarget at h
  simp only [hint, ↓reduceDIte] at h
  have hpeq := splitAtV_eq (P[e.1.val]'e.1.isLt) v hint
  have hLne := splitAtV_left_ne (P[e.1.val]'e.1.isLt) v hint
  have hRne := splitAtV_right_ne (P[e.1.val]'e.1.isLt) v hint
  rw [hpeq, pathEdges_append_cons]
  cases hb : e.2
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    rw [pathEdges_snoc _ hLne v]
    simp [Sym2.eq_swap]
  · simp only [hb, ↓reduceIte, Option.some.injEq] at h
    subst h
    rw [pathEdges_cons_ne_nil v _ hRne]
    simp

private lemma arcTarget_adj {G' : SimpleGraph V} {P : List (List V)}
    (hP : ∀ p ∈ P, IsLPath G' p) {v : V} {e : Fin P.length × Bool} {y : V}
    (h : arcTarget P v e = some y) : G'.Adj v y := by
  have hmem := arcTarget_edge_mem h
  have hp := hP _ (List.getElem_mem e.1.isLt)
  exact hp.2.2 _ hmem

private lemma arcTarget_ne_v {G' : SimpleGraph V} {P : List (List V)}
    (hP : ∀ p ∈ P, IsLPath G' p) {v : V} {e : Fin P.length × Bool} {y : V}
    (h : arcTarget P v e = some y) : y ≠ v :=
  (arcTarget_adj hP h).ne.symm

/-- Predecessor uniqueness in the rotation graph `H`: at most one path-end maps to any vertex `y`. -/
private lemma arcTarget_inj [Fintype V] {G' : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G' P C) {v : V} {e₁ e₂ : Fin P.length × Bool} {y : V}
    (h₁ : arcTarget P v e₁ = some y) (h₂ : arcTarget P v e₂ = some y) :
    e₁ = e₂ := by
  have hnd_all := decompEdgeList_nodup hD
  unfold decompEdgeList at hnd_all
  have hnd_P : (P.flatMap pathEdges).Nodup := (List.nodup_append.mp hnd_all).1
  have he₁ := arcTarget_edge_mem h₁
  have he₂ := arcTarget_edge_mem h₂
  have hidx : e₁.1 = e₂.1 := nodup_flatMap_getElem_eq hnd_P he₁ he₂
  rcases e₁ with ⟨i₁, b₁⟩
  rcases e₂ with ⟨i₂, b₂⟩
  simp only at hidx
  subst hidx
  have hint := arcTarget_eq_some_internal h₁
  have hpnd : (P[i₁.val]'i₁.isLt).Nodup := (hD.1 _ (List.getElem_mem i₁.isLt)).2.1
  have hpeq := splitAtV_eq (P[i₁.val]'i₁.isLt) v hint
  have hLne := splitAtV_left_ne (P[i₁.val]'i₁.isLt) v hint
  have hRne := splitAtV_right_ne (P[i₁.val]'i₁.isLt) v hint
  rw [hpeq, List.nodup_append] at hpnd
  have hLR_ne : (splitAtV (P[i₁.val]'i₁.isLt) v hint).1.getLast hLne ≠
      (splitAtV (P[i₁.val]'i₁.isLt) v hint).2.head hRne :=
    hpnd.2.2 _ (List.getLast_mem hLne) _ (List.mem_cons_of_mem v (List.head_mem hRne))
  unfold arcTarget at h₁ h₂
  simp only [hint, ↓reduceDIte] at h₁ h₂
  cases b₁ <;> cases b₂
  · rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h₁ h₂
    exact absurd (h₁.trans h₂.symm) hLR_ne
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h₁ h₂
    exact absurd (h₂.trans h₁.symm) hLR_ne
  · rfl

/-- Directed edge `x → y` in the rotation graph `H` around `v`. -/
private def StepEdge (P : List (List V)) (hP : ∀ p ∈ P, 2 ≤ p.length) (v : V) (x y : V) : Prop :=
  ∃ e : Fin P.length × Bool, endPt P hP e = x ∧ arcTarget P v e = some y

/-- Reachability `w →* x` in the rotation graph `H`. -/
private def Reachable (P : List (List V)) (hP : ∀ p ∈ P, 2 ≤ p.length) (v : V) : V → V → Prop :=
  Relation.ReflTransGen (StepEdge P hP v)

private lemma stepEdge_left_unique [Fintype V] {G' : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G' P C) {hP : ∀ p ∈ P, 2 ≤ p.length} {v a₁ a₂ y : V}
    (h₁ : StepEdge P hP v a₁ y) (h₂ : StepEdge P hP v a₂ y) : a₁ = a₂ := by
  rcases h₁ with ⟨e₁, he₁, ht₁⟩
  rcases h₂ with ⟨e₂, he₂, ht₂⟩
  have heq := arcTarget_inj hD ht₁ ht₂
  subst heq
  exact he₁.symm.trans he₂

/-- Reachable sets from distinct sources `w₁, w₂` (non-neighbors of `v` in `G'`) are disjoint. -/
private lemma reachable_disjoint [Fintype V] {G' : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G' P C) {hP : ∀ p ∈ P, 2 ≤ p.length} {v w₁ w₂ x : V}
    (hw₁ : ¬ G'.Adj v w₁) (hw₂ : ¬ G'.Adj v w₂)
    (hr₁ : Reachable P hP v w₁ x) (hr₂ : Reachable P hP v w₂ x) : w₁ = w₂ := by
  induction hr₁ with
  | refl =>
    rcases Relation.ReflTransGen.cases_tail hr₂ with rfl | ⟨u, _, e, _, ht⟩
    · rfl
    · exact absurd (arcTarget_adj hD.1 ht) hw₁
  | tail _ hstep₁ ih =>
    rcases Relation.ReflTransGen.cases_tail hr₂ with rfl | ⟨u', hr₂', hstep₂⟩
    · rcases hstep₁ with ⟨e, _, ht⟩
      exact absurd (arcTarget_adj hD.1 ht) hw₂
    · have hu : _ = u' := stepEdge_left_unique hD hstep₁ hstep₂
      subst hu
      exact ih hr₂'

private lemma reachable_ne_v {G' : SimpleGraph V} {P : List (List V)}
    (hP : ∀ p ∈ P, IsLPath G' p) {hP2 : ∀ p ∈ P, 2 ≤ p.length} {v w x : V}
    (hwv : w ≠ v) (hr : Reachable P hP2 v w x) : x ≠ v := by
  rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨_, _, _, _, ht⟩
  · exact hwv
  · exact arcTarget_ne_v hP ht

/-- Every source `w` whose reachable set has `endCount P x ≥ 1` reaches a stopping path-end. -/
private lemma exists_stopping_reachable [Fintype V] {G' : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G' P C) {hP2 : ∀ p ∈ P, 2 ≤ p.length} {v w : V}
    (hw : ¬ G'.Adj v w)
    (hend : ∀ x, Reachable P hP2 v w x → 1 ≤ endCount P x) :
    ∃ x, Reachable P hP2 v w x ∧ ∃ e : Fin P.length × Bool,
      endPt P hP2 e = x ∧ ¬ isInternal (P[e.1.val]'e.1.isLt) v := by
  by_contra hno
  push Not at hno
  let Rw : Finset V := Finset.univ.filter (fun x => Reachable P hP2 v w x)
  let Ew : Finset (Fin P.length × Bool) := Finset.univ.filter (fun e => endPt P hP2 e ∈ Rw)
  have hw_mem : w ∈ Rw := by
    simp only [Rw, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.ReflTransGen.refl
  have hRw_le_Ew : Rw.card ≤ Ew.card := by
    have hcard_Ew : Ew.card = ∑ x ∈ Rw, (Finset.univ.filter (fun e : Fin P.length × Bool =>
        endPt P hP2 e = x)).card := by
      have hbi : Ew = Rw.biUnion (fun x => Finset.univ.filter (fun e : Fin P.length × Bool =>
          endPt P hP2 e = x)) := by
        ext e; simp [Ew]
      rw [hbi, Finset.card_biUnion]
      intro x _ y _ hxy
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hxy (h1.symm.trans h2)
    rw [hcard_Ew]
    calc
      Rw.card = ∑ _x ∈ Rw, 1 := by simp
      _ ≤ ∑ x ∈ Rw, endCount P x := by
        apply Finset.sum_le_sum
        intro x hx
        simp only [Rw, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hend x hx
      _ = ∑ x ∈ Rw, (Finset.univ.filter (fun e : Fin P.length × Bool =>
            endPt P hP2 e = x)).card := by
        apply Finset.sum_congr rfl
        intro x _
        exact endCount_eq_card_endPt P hP2 x
  have hEw_le : Ew.card ≤ (Rw.erase w).card := by
    let f : Fin P.length × Bool → V := fun e => (arcTarget P v e).getD w
    have hmaps : ∀ e ∈ Ew, f e ∈ Rw.erase w := by
      intro e he
      simp only [Ew, Rw, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hint : isInternal (P[e.1.val]'e.1.isLt) v := hno (endPt P hP2 e) he e rfl
      have hisSome : (arcTarget P v e).isSome := (arcTarget_isSome_iff P v e).mpr hint
      rcases Option.isSome_iff_exists.mp hisSome with ⟨y, hy⟩
      have hfy : f e = y := by simp [f, hy]
      rw [hfy, Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro hyw; subst hyw; exact hw (arcTarget_adj hD.1 hy)
      · simp only [Rw, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Relation.ReflTransGen.tail he ⟨e, rfl, hy⟩
    have hinj : Set.InjOn f Ew := by
      intro e₁ he₁ e₂ he₂ hfeq
      rw [Finset.mem_coe] at he₁ he₂
      simp only [Ew, Rw, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      have hint₁ := hno (endPt P hP2 e₁) he₁ e₁ rfl
      have hint₂ := hno (endPt P hP2 e₂) he₂ e₂ rfl
      rcases Option.isSome_iff_exists.mp ((arcTarget_isSome_iff P v e₁).mpr hint₁) with ⟨y₁, hy₁⟩
      rcases Option.isSome_iff_exists.mp ((arcTarget_isSome_iff P v e₂).mpr hint₂) with ⟨y₂, hy₂⟩
      have hy12 : y₁ = y₂ := by simpa [f, hy₁, hy₂] using hfeq
      subst hy12
      exact arcTarget_inj hD hy₁ hy₂
    exact Finset.card_le_card_of_injOn f hmaps hinj
  have herase : (Rw.erase w).card + 1 = Rw.card := Finset.card_erase_add_one hw_mem
  omega

private lemma not_isInternal_iff_not_mem_or_otherEnd {P : List (List V)}
    {hP2 : ∀ p ∈ P, 2 ≤ p.length} {v : V} {e : Fin P.length × Bool}
    (hne : endPt P hP2 e ≠ v) :
    ¬ isInternal (P[e.1.val]'e.1.isLt) v ↔
      v ∉ (P[e.1.val]'e.1.isLt) ∨ v = otherEndPt P hP2 e := by
  have hpne := length_ge_two_ne_nil (hP2 _ (List.getElem_mem e.1.isLt))
  constructor
  · intro hni
    by_cases hmem : v ∈ P[e.1.val]'e.1.isLt
    · right
      unfold isInternal at hni
      by_cases hh : v = (P[e.1.val]'e.1.isLt).head hpne
      · cases hb : e.2
        · simp [endPt, pathEnd, hb] at hne
          exact absurd hh.symm hne
        · simp [otherEndPt, endPt, pathEnd, hb, hh]
      · have hl : v = (P[e.1.val]'e.1.isLt).getLast hpne := by
          by_contra hnl
          exact hni ⟨hmem, fun _ => ⟨hh, hnl⟩⟩
        cases hb : e.2
        · simp [otherEndPt, endPt, pathEnd, hb, hl]
        · simp [endPt, pathEnd, hb] at hne
          exact absurd hl.symm hne
    · exact Or.inl hmem
  · intro h hint
    rcases h with hnot | hoth
    · exact hnot hint.1
    · rcases hint.2 hpne with ⟨hh, hl⟩
      cases hb : e.2
      · simp [otherEndPt, endPt, pathEnd, hb] at hoth
        exact hl hoth
      · simp [otherEndPt, endPt, pathEnd, hb] at hoth
        exact hh hoth

/-- If a stopping path-end `e` reachable from `w` has `v` as its opposite endpoint,
then `P[e.1]` has length at least 3 (so closing it with `s(v, endPt e)` gives a valid cycle). -/
private lemma stopping_length_ge_three [Fintype V] {G' : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G' P C) {hP2 : ∀ p ∈ P, 2 ≤ p.length} {v w : V}
    (hw : ¬ G'.Adj v w) {e : Fin P.length × Bool}
    (hr : Reachable P hP2 v w (endPt P hP2 e))
    (hni : ¬ isInternal (P[e.1.val]'e.1.isLt) v)
    (hoth : v = otherEndPt P hP2 e) :
    3 ≤ (P[e.1.val]'e.1.isLt).length := by
  have hlen2 := hP2 _ (List.getElem_mem e.1.isLt)
  by_contra hlt
  have hlen_eq : (P[e.1.val]'e.1.isLt).length = 2 := by omega
  have hmem_edge : s(v, endPt P hP2 e) ∈ pathEdges (P[e.1.val]'e.1.isLt) := by
    cases hp : P[e.1.val]'e.1.isLt with
    | nil => simp [hp] at hlen_eq
    | cons a t =>
      cases t with
      | nil => simp [hp] at hlen_eq
      | cons b r =>
        cases r with
        | cons c r' => simp [hp] at hlen_eq
        | nil =>
          cases hb : e.2
          · have h1 : endPt P hP2 e = a := by simp [endPt, pathEnd, hb, hp]
            have h2 : otherEndPt P hP2 e = b := by simp [otherEndPt, endPt, pathEnd, hb, hp]
            rw [h1, hoth, h2]
            simp [pathEdges, Sym2.eq_swap]
          · have h1 : endPt P hP2 e = b := by simp [endPt, pathEnd, hb, hp]
            have h2 : otherEndPt P hP2 e = a := by simp [otherEndPt, endPt, pathEnd, hb, hp]
            rw [h1, hoth, h2]
            simp [pathEdges]
  rcases Relation.ReflTransGen.cases_tail hr with hweq | ⟨_, _, e', _, ht'⟩
  · rw [hweq] at hmem_edge
    have hp := hD.1 _ (List.getElem_mem e.1.isLt)
    exact hw (hp.2.2 _ hmem_edge)
  · have hmem' := arcTarget_edge_mem ht'
    have hnd_P : (P.flatMap pathEdges).Nodup :=
      (List.nodup_append.mp (decompEdgeList_nodup hD)).1
    have hidx : e.1 = e'.1 := nodup_flatMap_getElem_eq hnd_P hmem_edge hmem'
    have hint' := arcTarget_eq_some_internal ht'
    rw [← hidx] at hint'
    exact hni hint'

/-- Two-source stopping variant: if `endCount P v ≤ 1`, at least one of two distinct sources
reaches a stopping path-end whose path completely avoids `v`. -/
private lemma exists_stopping_avoid_v_of_two_sources [Fintype V] {G' : SimpleGraph V}
    {P C : List (List V)} (hD : IsDecomp G' P C) {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w₁ w₂ : V} (hwne : w₁ ≠ w₂) (hw₁v : w₁ ≠ v) (hw₂v : w₂ ≠ v)
    (hw₁ : ¬ G'.Adj v w₁) (hw₂ : ¬ G'.Adj v w₂)
    (hv_le : endCount P v ≤ 1)
    (hend : ∀ x, (Reachable P hP2 v w₁ x ∨ Reachable P hP2 v w₂ x) → 1 ≤ endCount P x) :
    ∃ w, (w = w₁ ∨ w = w₂) ∧ ∃ x, Reachable P hP2 v w x ∧
      ∃ e : Fin P.length × Bool, endPt P hP2 e = x ∧ v ∉ (P[e.1.val]'e.1.isLt) := by
  obtain ⟨x₁, hr₁, e₁, he₁, hni₁⟩ :=
    exists_stopping_reachable hD hw₁ (fun x hx => hend x (Or.inl hx))
  obtain ⟨x₂, hr₂, e₂, he₂, hni₂⟩ :=
    exists_stopping_reachable hD hw₂ (fun x hx => hend x (Or.inr hx))
  have hx₁v : endPt P hP2 e₁ ≠ v := by rw [he₁]; exact reachable_ne_v hD.1 hw₁v hr₁
  have hx₂v : endPt P hP2 e₂ ≠ v := by rw [he₂]; exact reachable_ne_v hD.1 hw₂v hr₂
  rcases (not_isInternal_iff_not_mem_or_otherEnd hx₁v).mp hni₁ with hnot₁ | hoth₁
  · exact ⟨w₁, Or.inl rfl, x₁, hr₁, e₁, he₁, hnot₁⟩
  · rcases (not_isInternal_iff_not_mem_or_otherEnd hx₂v).mp hni₂ with hnot₂ | hoth₂
    · exact ⟨w₂, Or.inr rfl, x₂, hr₂, e₂, he₂, hnot₂⟩
    · exfalso
      let f₁ : Fin P.length × Bool := (e₁.1, !e₁.2)
      let f₂ : Fin P.length × Bool := (e₂.1, !e₂.2)
      have hf₁ : f₁ ∈ Finset.univ.filter (fun e : Fin P.length × Bool => endPt P hP2 e = v) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hoth₁.symm
      have hf₂ : f₂ ∈ Finset.univ.filter (fun e : Fin P.length × Bool => endPt P hP2 e = v) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hoth₂.symm
      have hcard_le : (Finset.univ.filter (fun e : Fin P.length × Bool => endPt P hP2 e = v)).card ≤ 1 := by
        rw [← endCount_eq_card_endPt P hP2 v]; exact hv_le
      have hfeq : f₁ = f₂ := Finset.card_le_one.mp hcard_le f₁ hf₁ f₂ hf₂
      have heeq : e₁ = e₂ := by
        rcases e₁ with ⟨i₁, b₁⟩
        rcases e₂ with ⟨i₂, b₂⟩
        simp only [f₁, f₂, Prod.mk.injEq, Bool.not_inj_iff] at hfeq
        exact Prod.ext hfeq.1 hfeq.2
      have hx12 : x₁ = x₂ := by rw [← he₁, ← he₂, heeq]
      subst hx12
      exact hwne (reachable_disjoint hD hw₁ hw₂ hr₁ hr₂)

/-- A valid directed rotation chain from `w` through `arcs` to stopping path-end `stop`. -/
private def ValidChain (P : List (List V)) (hP2 : ∀ p ∈ P, 2 ≤ p.length) (v : V) :
    V → List (Fin P.length × Bool) → Fin P.length × Bool → Prop
  | w, [], stop => endPt P hP2 stop = w ∧ ¬ isInternal (P[stop.1.val]'stop.1.isLt) v
  | w, a :: rest, stop =>
      endPt P hP2 a = w ∧ ∃ y, arcTarget P v a = some y ∧ ValidChain P hP2 v y rest stop

private lemma validChain_verts_reachable {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w : V} {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop) :
    ∀ u ∈ arcs.map (endPt P hP2) ++ [endPt P hP2 stop], Reachable P hP2 v w u := by
  induction arcs generalizing w with
  | nil =>
    intro u hu
    simp only [List.map_nil, List.nil_append, List.mem_singleton] at hu
    rw [hu, hc.1]
    exact Relation.ReflTransGen.refl
  | cons a rest ih =>
    rcases hc with ⟨ha_end, y, ha_tgt, hrest⟩
    intro u hu
    simp only [List.map_cons, List.cons_append, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · rw [ha_end]; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head ⟨a, ha_end, ha_tgt⟩ (ih hrest u hu')

private lemma validChain_arcs_internal {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w : V} {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop) :
    ∀ a ∈ arcs, isInternal (P[a.1.val]'a.1.isLt) v := by
  induction arcs generalizing w with
  | nil => intro _ ha; simp at ha
  | cons a rest ih =>
    rcases hc with ⟨_, _, ha_tgt, hrest⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact arcTarget_eq_some_internal ha_tgt
    · exact ih hrest b hb'

private lemma validChain_stop_not_internal {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w : V} {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop) :
    ¬ isInternal (P[stop.1.val]'stop.1.isLt) v := by
  induction arcs generalizing w with
  | nil => exact hc.2
  | cons _ rest ih =>
    rcases hc with ⟨_, _, _, hrest⟩
    exact ih hrest

private lemma validChain_suffix_of_mem {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w u : V} {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop)
    (hnd : (arcs.map (endPt P hP2) ++ [endPt P hP2 stop]).Nodup)
    (hu : u ∈ arcs.map (endPt P hP2) ++ [endPt P hP2 stop]) :
    ∃ arcs', ValidChain P hP2 v u arcs' stop ∧
      (arcs'.map (endPt P hP2) ++ [endPt P hP2 stop]).Nodup := by
  induction arcs generalizing w with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.mem_singleton] at hu
    refine ⟨[], ?_, List.nodup_singleton _⟩
    exact ⟨hu.symm, hc.2⟩
  | cons a rest ih =>
    rcases hc with ⟨ha_end, y, ha_tgt, hrest⟩
    simp only [List.map_cons, List.cons_append, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact ⟨a :: rest, ⟨rfl, y, ha_tgt, hrest⟩, hnd⟩
    · simp only [List.map_cons, List.cons_append, List.nodup_cons] at hnd
      exact ih hrest hnd.2 hu'

private lemma validChain_to_nodup {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w : V} {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop) :
    ∃ arcs', ValidChain P hP2 v w arcs' stop ∧
      (arcs'.map (endPt P hP2) ++ [endPt P hP2 stop]).Nodup := by
  induction arcs generalizing w with
  | nil => exact ⟨[], hc, List.nodup_singleton _⟩
  | cons a rest ih =>
    rcases hc with ⟨ha_end, y, ha_tgt, hrest⟩
    obtain ⟨rest', hrest', hnd'⟩ := ih hrest
    by_cases hw : w ∈ rest'.map (endPt P hP2) ++ [endPt P hP2 stop]
    · exact validChain_suffix_of_mem hrest' hnd' hw
    · refine ⟨a :: rest', ⟨ha_end, y, ha_tgt, hrest'⟩, ?_⟩
      simp only [List.map_cons, List.cons_append, List.nodup_cons, ha_end]
      exact ⟨hw, hnd'⟩

/-- Every reachable stopping path-end has a vertex-disjoint (`Nodup`) rotation chain. -/
private lemma exists_nodup_chain_of_reachable {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w x : V} (hr : Reachable P hP2 v w x) {stop : Fin P.length × Bool}
    (hstop_end : endPt P hP2 stop = x) (hstop_ni : ¬ isInternal (P[stop.1.val]'stop.1.isLt) v) :
    ∃ arcs : List (Fin P.length × Bool), ValidChain P hP2 v w arcs stop ∧
      (arcs.map (endPt P hP2) ++ [endPt P hP2 stop]).Nodup := by
  have hex : ∃ arcs, ValidChain P hP2 v w arcs stop := by
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], hstop_end, hstop_ni⟩
    | head hstep _ ih =>
      rcases hstep with ⟨a, ha_end, ha_tgt⟩
      rcases ih with ⟨rest, hrest⟩
      exact ⟨a :: rest, ha_end, _, ha_tgt, hrest⟩
  rcases hex with ⟨arcs, harcs⟩
  exact validChain_to_nodup harcs

/-- Telescoping edge multiset balance along a valid rotation chain from `w`. -/
private lemma chain_edges_balance {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w : V} {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop) :
    ((arcs.map (fun a => s(v, endPt P hP2 a)) ++ [s(v, endPt P hP2 stop)] : List (Sym2 V)) :
      Multiset (Sym2 V)) =
    ((arcs.filterMap (fun a => (arcTarget P v a).map (fun y => s(v, y))) : List (Sym2 V)) :
      Multiset (Sym2 V)) + {s(v, w)} := by
  induction arcs generalizing w with
  | nil =>
    simp [hc.1]
  | cons a rest ih =>
    rcases hc with ⟨ha_end, y, ha_tgt, hrest⟩
    have hih := ih hrest
    simp only [List.map_cons, List.cons_append, List.filterMap_cons, ha_tgt, Option.map_some,
      ha_end]
    change (s(v, w) ::ₘ
      ((rest.map (fun a => s(v, endPt P hP2 a)) ++ [s(v, endPt P hP2 stop)] : List (Sym2 V)) :
        Multiset (Sym2 V))) =
      (s(v, y) ::ₘ ((rest.filterMap (fun a => (arcTarget P v a).map (fun y => s(v, y))) :
        List (Sym2 V)) : Multiset (Sym2 V))) + {s(v, w)}
    rw [hih, ← Multiset.singleton_add, ← Multiset.singleton_add]
    ac_rfl

/-- Telescoping endpoint multiset balance along a valid rotation chain from `w`. -/
private lemma chain_ends_balance {P : List (List V)} {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w : V} {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop) :
    ((arcs.map (endPt P hP2) ++ [endPt P hP2 stop] : List V) : Multiset V) =
    ((arcs.filterMap (arcTarget P v) : List V) : Multiset V) + {w} := by
  induction arcs generalizing w with
  | nil =>
    simp [hc.1]
  | cons a rest ih =>
    rcases hc with ⟨ha_end, y, ha_tgt, hrest⟩
    have hih := ih hrest
    simp only [List.map_cons, List.cons_append, List.filterMap_cons, ha_tgt, ha_end]
    change (w ::ₘ ((rest.map (endPt P hP2) ++ [endPt P hP2 stop] : List V) : Multiset V)) =
      (y ::ₘ ((rest.filterMap (arcTarget P v) : List V) : Multiset V)) + {w}
    rw [hih, ← Multiset.singleton_add, ← Multiset.singleton_add]
    ac_rfl

end RotationGraph

/- Section 4: Simultaneous Star-Fan Absorption and Single-Edge Extension -/
section SimultaneousAbsorption

open scoped Classical

variable {V : Type}

private lemma filterMap_arcTarget_eq_map {P : List (List V)} {v : V} {β : Type}
    (f : V → β) (arcs : List (Fin P.length × Bool))
    (hall : ∀ a ∈ arcs, isInternal (P[a.1.val]'a.1.isLt) v) :
    arcs.map (fun a => f ((arcTarget P v a).getD v)) =
    arcs.filterMap (fun a => (arcTarget P v a).map f) := by
  induction arcs with
  | nil => rfl
  | cons a rest ih =>
    have hint := hall a List.mem_cons_self
    rcases Option.isSome_iff_exists.mp ((arcTarget_isSome_iff P v a).mpr hint) with ⟨y, hy⟩
    simp only [List.map_cons, List.filterMap_cons, hy, Option.getD_some, Option.map_some]
    congr 1
    exact ih (fun b hb => hall b (List.mem_cons_of_mem _ hb))

private lemma filterMap_arcTarget_id_eq_map {P : List (List V)} {v : V}
    (arcs : List (Fin P.length × Bool))
    (hall : ∀ a ∈ arcs, isInternal (P[a.1.val]'a.1.isLt) v) :
    arcs.map (fun a => (arcTarget P v a).getD v) =
    arcs.filterMap (arcTarget P v) := by
  have h := filterMap_arcTarget_eq_map id arcs hall
  simpa using h

private lemma sym2_mk_left_injective (v : V) : Function.Injective (fun w : V => s(v, w)) := by
  intro w₁ w₂ h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, h⟩ | ⟨h₁, h₂⟩
  · exact h
  · exact h₂.trans h₁

private lemma head_eq_split_left {p : List V} {v : V} (hpne : p ≠ []) (hint : isInternal p v) :
    p.head hpne = (splitAtV p v hint).1.head (splitAtV_left_ne p v hint) := by
  have h : ∀ (q L R : List V) (hq : q ≠ []) (hL : L ≠ []),
      q = L ++ v :: R → q.head hq = L.head hL := by
    rintro _ L R hq hL rfl
    exact List.head_append_of_ne_nil hL
  exact h p _ _ hpne (splitAtV_left_ne p v hint) (splitAtV_eq p v hint)

private lemma getLast_eq_split_right {p : List V} {v : V} (hpne : p ≠ []) (hint : isInternal p v) :
    p.getLast hpne = (splitAtV p v hint).2.getLast (splitAtV_right_ne p v hint) := by
  have h : ∀ (q L R : List V) (hq : q ≠ []) (hR : R ≠ []),
      q = L ++ v :: R → q.getLast hq = R.getLast hR := by
    rintro _ L R hq hR rfl
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil v R), List.getLast_cons hR]
  exact h p _ _ hpne (splitAtV_right_ne p v hint) (splitAtV_eq p v hint)

private lemma bool_filter_map_multiset {β : Type} (P : Bool → Prop) [DecidablePred P] (f : Bool → β) :
    (((Finset.univ : Finset Bool).filter P).val.map f) =
    (if P false then {f false} else 0) + (if P true then {f true} else 0) := by
  have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [huniv]
  by_cases hf : P false <;> by_cases ht : P true <;>
    simp [hf, ht, Finset.filter_insert, Finset.filter_singleton]

private lemma list_toFinset_val_of_nodup {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup) :
    L.toFinset.val = (L : Multiset α) := by
  rw [List.toFinset_val]
  exact Multiset.dedup_eq_self.mpr (Multiset.coe_nodup.mpr hnd)

private lemma multiset_map_eq_sum_singleton {α β : Type} (S : Finset α) (f : α → β) :
    S.val.map f = ∑ x ∈ S, ({f x} : Multiset β) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Finset.sum_insert ha, ← ih,
      Multiset.singleton_add]

private lemma multiset_map_finset_sum {α β γ : Type} (S : Finset α) (m : α → Multiset β) (f : β → γ) :
    (∑ x ∈ S, m x).map f = ∑ x ∈ S, (m x).map f := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, ih, Finset.sum_insert ha]

private lemma biUnion_val_of_pairwise_disjoint {α β : Type} [DecidableEq β]
    (S : Finset α) (t : α → Finset β)
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (t a) (t b)) :
    (S.biUnion t).val = ∑ a ∈ S, (t a).val := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hd : Disjoint (t a) (s.biUnion t) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun hab => ha (hab ▸ hb))
    rw [← Finset.disjUnion_eq_union _ _ hd, Finset.disjUnion_val]
    congr 1
    exact ih (fun x hx y hy hxy => hdisj x (Finset.mem_insert_of_mem hx) y
      (Finset.mem_insert_of_mem hy) hxy)

private lemma list_finRange_flatMap_multiset {α β : Type} (L : List α) (f : α → List β) :
    ((L.flatMap f : List β) : Multiset β) =
    ∑ i : Fin L.length, ((f (L[i.val]'i.isLt) : List β) : Multiset β) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, ← Multiset.coe_add, ih]
    change ((f a : List β) : Multiset β) + ∑ i : Fin t.length, ((f (t[i.val]'i.isLt) : List β) : Multiset β) =
      ∑ i : Fin (t.length + 1), ((f ((a :: t)[i.val]'i.isLt) : List β) : Multiset β)
    rw [Fin.sum_univ_succ]
    simp

private def sumInl {α β : Type} : Sum α β → Option α
  | Sum.inl a => some a
  | Sum.inr _ => none

private def sumInr {α β : Type} : Sum α β → Option β
  | Sum.inl _ => none
  | Sum.inr b => some b

private lemma filterMap_inl_inr_length {α β : Type} (L : List (Sum α β)) :
    (L.filterMap sumInl).length + (L.filterMap sumInr).length = L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases x <;> simp only [List.filterMap_cons, sumInl, sumInr, List.length_cons] <;> omega

private lemma filterMap_inl_inr_edges {α β γ : Type} (L : List (Sum α β))
    (f : α → List γ) (g : β → List γ) :
    (((L.filterMap sumInl).flatMap f ++ (L.filterMap sumInr).flatMap g :
      List γ) : Multiset γ) =
    ∑ i : Fin L.length,
      ((match L[i.val]'i.isLt with | Sum.inl a => f a | Sum.inr b => g b : List γ) : Multiset γ) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases x with
    | inl a =>
      simp only [List.filterMap_cons, sumInl, sumInr, List.flatMap_cons]
      have hcomm :
          (((f a ++ (xs.filterMap sumInl).flatMap f) ++ (xs.filterMap sumInr).flatMap g :
            List γ) : Multiset γ) =
          ((f a : List γ) : Multiset γ) +
          (((xs.filterMap sumInl).flatMap f ++ (xs.filterMap sumInr).flatMap g :
            List γ) : Multiset γ) := by
        simp only [← Multiset.coe_add]
        ac_rfl
      rw [hcomm, ih]
      change ((f a : List γ) : Multiset γ) +
        ∑ i : Fin xs.length,
          ((match xs[i.val]'i.isLt with | Sum.inl a => f a | Sum.inr b => g b : List γ) : Multiset γ) =
        ∑ i : Fin (xs.length + 1),
          ((match (Sum.inl a :: xs)[i.val]'i.isLt with | Sum.inl a => f a | Sum.inr b => g b : List γ) : Multiset γ)
      rw [Fin.sum_univ_succ]
      simp
    | inr b =>
      simp only [List.filterMap_cons, sumInl, sumInr, List.flatMap_cons]
      have hcomm :
          (((xs.filterMap sumInl).flatMap f ++ (g b ++ (xs.filterMap sumInr).flatMap g) :
            List γ) : Multiset γ) =
          ((g b : List γ) : Multiset γ) +
          (((xs.filterMap sumInl).flatMap f ++ (xs.filterMap sumInr).flatMap g :
            List γ) : Multiset γ) := by
        simp only [← Multiset.coe_add]
        ac_rfl
      rw [hcomm, ih]
      change ((g b : List γ) : Multiset γ) +
        ∑ i : Fin xs.length,
          ((match xs[i.val]'i.isLt with | Sum.inl a => f a | Sum.inr b => g b : List γ) : Multiset γ) =
        ∑ i : Fin (xs.length + 1),
          ((match (Sum.inr b :: xs)[i.val]'i.isLt with | Sum.inl a => f a | Sum.inr b => g b : List γ) : Multiset γ)
      rw [Fin.sum_univ_succ]
      simp

private lemma sum_fin_bool_multiset {n : ℕ} {β : Type} (A : Finset (Fin n × Bool))
    (f : Fin n × Bool → β) :
    ∑ i : Fin n, (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ A)).val.map
      (fun b => f (i, b))) =
    A.val.map f := by
  rw [multiset_map_eq_sum_singleton]
  trans (∑ i : Fin n, ∑ b : Bool, if (i, b) ∈ A then ({f (i, b)} : Multiset β) else 0)
  · apply Finset.sum_congr rfl
    intro i _
    rw [bool_filter_map_multiset, Fintype.sum_bool, add_comm]
  · rw [← Fintype.sum_prod_type (fun x : Fin n × Bool => if x ∈ A then ({f x} : Multiset β) else 0),
      ← Finset.sum_filter]
    congr 1; ext x; simp

private lemma cycleEdges_cons_eq (v : V) (p : List V) (hp : p ≠ []) :
    (cycleEdges (v :: p) : Multiset (Sym2 V)) =
    (pathEdges p : Multiset (Sym2 V)) + {s(v, p.head hp)} + {s(v, p.getLast hp)} := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a t =>
    unfold cycleEdges
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil a t), pathEdges]
    have hcons : ((s(v, a) :: pathEdges (a :: t) : List (Sym2 V)) : Multiset (Sym2 V)) =
        {s(v, a)} + (pathEdges (a :: t) : Multiset (Sym2 V)) := by
      rw [Multiset.singleton_add]; rfl
    simp only [← Multiset.coe_add, hcons, Multiset.coe_singleton, Sym2.eq_swap]
    ac_rfl

private lemma cycleEdges_eq_pathEdges_add (p : List V) (hp2 : 2 ≤ p.length) :
    (cycleEdges p : Multiset (Sym2 V)) =
    (pathEdges p : Multiset (Sym2 V)) +
      {s(p.getLast (length_ge_two_ne_nil hp2), p.head (length_ge_two_ne_nil hp2))} := by
  cases p with
  | nil => simp at hp2
  | cons a t =>
    cases t with
    | nil => simp at hp2
    | cons b r =>
      unfold cycleEdges
      simp only [List.head_cons, ← Multiset.coe_add, Multiset.coe_singleton]

private lemma reachable_adj_of_le {G G' : SimpleGraph V} (hle : G' ≤ G)
    {P : List (List V)} (hP : ∀ p ∈ P, IsLPath G' p) {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {v w x : V} (hw : G.Adj v w) (hr : Reachable P hP2 v w x) : G.Adj v x := by
  rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨_, _, _, _, ht⟩
  · exact hw
  · exact hle (arcTarget_adj hP ht)

private lemma rotate_len_eq {L R : List V} {v : V} (revL revR : Bool) :
    ((if revL then L.reverse else L) ++ v :: (if revR then R.reverse else R)).length =
    (L ++ v :: R).length := by
  cases revL <;> cases revR <;> simp

/-- Simultaneous Star-Fan Absorption: absorbs a star `S` at `v` into `(P', C')` without
increasing `P'.length + C'.length`. -/
private lemma star_fan_absorb [Fintype V] {G G' : SimpleGraph V}
    {P' C' : List (List V)} (hD : IsDecomp G' P' C')
    (hle : G' ≤ G) {v : V} {S : Finset V}
    (hS_adj : ∀ w ∈ S, G.Adj v w)
    (hS_not_adj : ∀ w ∈ S, ¬ G'.Adj v w)
    (hEdges_eq : G'.edgeSet.toFinite.toFinset.val + (S.image (fun w => s(v, w))).val =
      G.edgeSet.toFinite.toFinset.val)
    (hend : ∀ x, G.Adj v x → 1 ≤ endCount P' x) :
    ∃ P C : List (List V), IsDecomp G P C ∧ P.length + C.length = P'.length + C'.length := by
  have hP2 : ∀ p ∈ P', 2 ≤ p.length := fun p hp => (hD.1 p hp).1
  have hchain_ex : ∀ w : V, w ∈ S →
      ∃ (arcs : List (Fin P'.length × Bool)) (stop : Fin P'.length × Bool),
        ValidChain P' hP2 v w arcs stop ∧
        (arcs.map (endPt P' hP2) ++ [endPt P' hP2 stop]).Nodup := by
    intro w hw
    obtain ⟨x, hr, stop, hstop_end, hstop_ni⟩ :=
      exists_stopping_reachable hD (hS_not_adj w hw)
        (fun x hx => hend x (reachable_adj_of_le hle hD.1 (hS_adj w hw) hx))
    obtain ⟨arcs, hc, hnd⟩ := exists_nodup_chain_of_reachable hr hstop_end hstop_ni
    exact ⟨arcs, stop, hc, hnd⟩
  by_cases hSempty : S = ∅
  · subst hSempty
    have hGe : G'.edgeSet.toFinite.toFinset.val = G.edgeSet.toFinite.toFinset.val := by
      simpa using hEdges_eq
    refine ⟨P', C', ⟨?_, ?_, hD.2.2.trans hGe⟩, rfl⟩
    · intro p hp
      exact ⟨(hD.1 p hp).1, (hD.1 p hp).2.1, fun e he => SimpleGraph.edgeSet_mono hle ((hD.1 p hp).2.2 e he)⟩
    · intro c hc
      exact ⟨(hD.2.1 c hc).1, (hD.2.1 c hc).2.1, fun e he => SimpleGraph.edgeSet_mono hle ((hD.2.1 c hc).2.2 e he)⟩
  · obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
    have hP'pos : 0 < P'.length := by
      have h1 := hend w₀ (hS_adj w₀ hw₀)
      rw [endCount_eq_card_endPt P' hP2 w₀] at h1
      obtain ⟨e₀, _⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) e₀.1.isLt
    let dummyEnd : Fin P'.length × Bool := (⟨0, hP'pos⟩, false)
    let arcsF : V → List (Fin P'.length × Bool) := fun w =>
      if hw : w ∈ S then Classical.choose (hchain_ex w hw) else []
    let stopF : V → Fin P'.length × Bool := fun w =>
      if hw : w ∈ S then Classical.choose (Classical.choose_spec (hchain_ex w hw)) else dummyEnd
    have hspec : ∀ w ∈ S,
        ValidChain P' hP2 v w (arcsF w) (stopF w) ∧
        ((arcsF w).map (endPt P' hP2) ++ [endPt P' hP2 (stopF w)]).Nodup := by
      intro w hw
      simp only [arcsF, stopF, hw, ↓reduceDIte]
      exact Classical.choose_spec (Classical.choose_spec (hchain_ex w hw))
    have harcs_nodup : ∀ w ∈ S, (arcsF w).Nodup := fun w hw =>
      List.Nodup.of_map (endPt P' hP2) (List.nodup_append.mp (hspec w hw).2).1
    let rotSet : Finset (Fin P'.length × Bool) := S.biUnion (fun w => (arcsF w).toFinset)
    let stopSet : Finset (Fin P'.length × Bool) := S.image stopF
    have hrot_disj : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ →
        Disjoint (arcsF w₁).toFinset (arcsF w₂).toFinset := by
      intro w₁ hw₁ w₂ hw₂ hne
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      rw [List.mem_toFinset] at ha₁ ha₂
      have hr₁ := validChain_verts_reachable (hspec w₁ hw₁).1 (endPt P' hP2 a)
        (List.mem_append_left _ (List.mem_map_of_mem ha₁))
      have hr₂ := validChain_verts_reachable (hspec w₂ hw₂).1 (endPt P' hP2 a)
        (List.mem_append_left _ (List.mem_map_of_mem ha₂))
      exact hne (reachable_disjoint hD (hS_not_adj w₁ hw₁) (hS_not_adj w₂ hw₂) hr₁ hr₂)
    have hstop_inj : Set.InjOn stopF S := by
      intro w₁ hw₁ w₂ hw₂ heq
      rw [Finset.mem_coe] at hw₁ hw₂
      have hr₁ := validChain_verts_reachable (hspec w₁ hw₁).1 (endPt P' hP2 (stopF w₁))
        (List.mem_append_right _ List.mem_cons_self)
      have hr₂ := validChain_verts_reachable (hspec w₂ hw₂).1 (endPt P' hP2 (stopF w₁))
        (by rw [heq]; exact List.mem_append_right _ List.mem_cons_self)
      exact reachable_disjoint hD (hS_not_adj w₁ hw₁) (hS_not_adj w₂ hw₂) hr₁ hr₂
    have hrot_int : ∀ a ∈ rotSet, isInternal (P'[a.1.val]'a.1.isLt) v := by
      intro a ha
      rcases Finset.mem_biUnion.mp ha with ⟨w, hw, haw⟩
      exact validChain_arcs_internal (hspec w hw).1 a (List.mem_toFinset.mp haw)
    have hstop_ni : ∀ e ∈ stopSet, ¬ isInternal (P'[e.1.val]'e.1.isLt) v := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
      exact validChain_stop_not_internal (hspec w hw).1
    have hrot_adj : ∀ a ∈ rotSet, G.Adj v (endPt P' hP2 a) := by
      intro a ha
      rcases Finset.mem_biUnion.mp ha with ⟨w, hw, haw⟩
      have hr := validChain_verts_reachable (hspec w hw).1 (endPt P' hP2 a)
        (List.mem_append_left _ (List.mem_map_of_mem (List.mem_toFinset.mp haw)))
      exact reachable_adj_of_le hle hD.1 (hS_adj w hw) hr
    have hstop_reach : ∀ e ∈ stopSet, ∃ w ∈ S, Reachable P' hP2 v w (endPt P' hP2 e) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
      exact ⟨w, hw, validChain_verts_reachable (hspec w hw).1 _
        (List.mem_append_right _ List.mem_cons_self)⟩
    have hstop_adj : ∀ e ∈ stopSet, G.Adj v (endPt P' hP2 e) := by
      intro e he
      rcases hstop_reach e he with ⟨w, hw, hr⟩
      exact reachable_adj_of_le hle hD.1 (hS_adj w hw) hr
    let transformIdx : Fin P'.length → Sum (List V) (List V) := fun i =>
      if h : isInternal (P'[i.val]'i.isLt) v then
        let lr := splitAtV (P'[i.val]'i.isLt) v h
        Sum.inl ((if decide ((i, false) ∈ rotSet) then lr.1.reverse else lr.1) ++
          v :: (if decide ((i, true) ∈ rotSet) then lr.2.reverse else lr.2))
      else if decide ((i, false) ∈ stopSet) && decide ((i, true) ∈ stopSet) then
        Sum.inr (v :: P'[i.val]'i.isLt)
      else if decide ((i, false) ∈ stopSet) then
        if v ∈ P'[i.val]'i.isLt then Sum.inr (P'[i.val]'i.isLt) else Sum.inl (v :: P'[i.val]'i.isLt)
      else if decide ((i, true) ∈ stopSet) then
        if v ∈ P'[i.val]'i.isLt then Sum.inr (P'[i.val]'i.isLt) else Sum.inl (P'[i.val]'i.isLt ++ [v])
      else Sum.inl (P'[i.val]'i.isLt)
    let itemEdges : Sum (List V) (List V) → List (Sym2 V) := fun s =>
      match s with | Sum.inl p => pathEdges p | Sum.inr c => cycleEdges c
    let addedAt : Fin P'.length → Multiset (Sym2 V) := fun i =>
      (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet ∨ (i, b) ∈ stopSet)).val.map
        (fun b => s(v, endPt P' hP2 (i, b))))
    let removedAt : Fin P'.length → Multiset (Sym2 V) := fun i =>
      (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet)).val.map
        (fun b => s(v, (arcTarget P' v (i, b)).getD v)))
    -- Local edge balance at every path index i
    have hlocal_edges : ∀ i : Fin P'.length,
        ((itemEdges (transformIdx i) : List (Sym2 V)) : Multiset (Sym2 V)) + removedAt i =
        ((pathEdges (P'[i.val]'i.isLt) : List (Sym2 V)) : Multiset (Sym2 V)) + addedAt i := by
      intro i
      have hp2 : 2 ≤ (P'[i.val]'i.isLt).length := hP2 _ (List.getElem_mem i.isLt)
      have hpne : P'[i.val]'i.isLt ≠ [] := length_ge_two_ne_nil hp2
      by_cases hint : isInternal (P'[i.val]'i.isLt) v
      · have hno_stop_f : (i, false) ∉ stopSet := fun h => hstop_ni _ h hint
        have hno_stop_t : (i, true) ∉ stopSet := fun h => hstop_ni _ h hint
        have hLne := splitAtV_left_ne (P'[i.val]'i.isLt) v hint
        have hRne := splitAtV_right_ne (P'[i.val]'i.isLt) v hint
        have hpeq := splitAtV_eq (P'[i.val]'i.isLt) v hint
        have hendF : endPt P' hP2 (i, false) = (splitAtV (P'[i.val]'i.isLt) v hint).1.head hLne :=
          head_eq_split_left hpne hint
        have hendT : endPt P' hP2 (i, true) = (splitAtV (P'[i.val]'i.isLt) v hint).2.getLast hRne :=
          getLast_eq_split_right hpne hint
        have htgtF : (arcTarget P' v (i, false)).getD v = (splitAtV (P'[i.val]'i.isLt) v hint).1.getLast hLne := by
          unfold arcTarget; simp [hint]
        have htgtT : (arcTarget P' v (i, true)).getD v = (splitAtV (P'[i.val]'i.isLt) v hint).2.head hRne := by
          unfold arcTarget; simp [hint]
        have hbool_add : addedAt i =
            (if (i, false) ∈ rotSet then {s(v, (splitAtV (P'[i.val]'i.isLt) v hint).1.head hLne)} else 0) +
            (if (i, true) ∈ rotSet then {s(v, (splitAtV (P'[i.val]'i.isLt) v hint).2.getLast hRne)} else 0) := by
          unfold addedAt
          rw [bool_filter_map_multiset]
          simp only [hno_stop_f, hno_stop_t, or_false, hendF, hendT]
        have hbool_rem : removedAt i =
            (if (i, false) ∈ rotSet then {s(v, (splitAtV (P'[i.val]'i.isLt) v hint).1.getLast hLne)} else 0) +
            (if (i, true) ∈ rotSet then {s(v, (splitAtV (P'[i.val]'i.isLt) v hint).2.head hRne)} else 0) := by
          unfold removedAt
          rw [bool_filter_map_multiset]
          simp only [htgtF, htgtT]
        dsimp only [transformIdx, itemEdges]
        rw [dif_pos hint, hbool_add, hbool_rem]
        by_cases hf : (i, false) ∈ rotSet <;> by_cases ht : (i, true) ∈ rotSet
        · simp only [hf, ht, decide_true, ↓reduceIte]
          have hrb := rotate_both_edges _ _ hLne hRne v
          rw [← hpeq] at hrb
          simpa [Sym2.eq_swap, add_assoc] using hrb
        · simp only [hf, ht, decide_true, decide_false, ↓reduceIte, add_zero, Bool.false_eq_true]
          have hrl := rotate_left_edges _ (splitAtV (P'[i.val]'i.isLt) v hint).2 hLne v
          rw [← hpeq] at hrl
          simpa [Sym2.eq_swap] using hrl
        · simp only [hf, ht, decide_true, decide_false, ↓reduceIte, zero_add, Bool.false_eq_true]
          have hrr := rotate_right_edges (splitAtV (P'[i.val]'i.isLt) v hint).1 _ hRne v
          rw [← hpeq] at hrr
          simpa using hrr
        · simp only [hf, ht, decide_false, ↓reduceIte, add_zero, Bool.false_eq_true, ← hpeq]
      · have hno_rot_f : (i, false) ∉ rotSet := fun h => hint (hrot_int _ h)
        have hno_rot_t : (i, true) ∉ rotSet := fun h => hint (hrot_int _ h)
        have hrem0 : removedAt i = 0 := by
          unfold removedAt
          rw [bool_filter_map_multiset]
          simp [hno_rot_f, hno_rot_t]
        have hbool_add : addedAt i =
            (if (i, false) ∈ stopSet then {s(v, (P'[i.val]'i.isLt).head hpne)} else 0) +
            (if (i, true) ∈ stopSet then {s(v, (P'[i.val]'i.isLt).getLast hpne)} else 0) := by
          unfold addedAt
          rw [bool_filter_map_multiset]
          have hf_eq : endPt P' hP2 (i, false) = (P'[i.val]'i.isLt).head hpne := rfl
          have ht_eq : endPt P' hP2 (i, true) = (P'[i.val]'i.isLt).getLast hpne := rfl
          simp only [hno_rot_f, hno_rot_t, false_or, hf_eq, ht_eq]
        rw [hrem0, add_zero, hbool_add]
        dsimp only [transformIdx, itemEdges]
        rw [dif_neg hint]
        by_cases hf : (i, false) ∈ stopSet <;> by_cases ht : (i, true) ∈ stopSet
        · simp only [hf, ht, decide_true, Bool.and_self, ↓reduceIte]
          rw [cycleEdges_cons_eq v _ hpne]
          ac_rfl
        · simp only [hf, ht, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, add_zero]
          by_cases hvp : v ∈ P'[i.val]'i.isLt
          · simp only [hvp, ↓reduceIte]
            have hne_f : endPt P' hP2 (i, false) ≠ v := (hstop_adj _ hf).ne.symm
            have hoth : v = otherEndPt P' hP2 (i, false) :=
              ((not_isInternal_iff_not_mem_or_otherEnd hne_f).mp hint).resolve_left (not_not.mpr hvp)
            have hvlast : v = (P'[i.val]'i.isLt).getLast hpne := hoth
            rw [cycleEdges_eq_pathEdges_add _ hp2, ← hvlast]
          · simp only [hvp, ↓reduceIte, pathEdges_cons_ne_nil v _ hpne]
            have hcons : ((s(v, (P'[i.val]'i.isLt).head hpne) :: pathEdges (P'[i.val]'i.isLt) :
                List (Sym2 V)) : Multiset (Sym2 V)) =
                {s(v, (P'[i.val]'i.isLt).head hpne)} + (pathEdges (P'[i.val]'i.isLt) : Multiset (Sym2 V)) := by
              rw [Multiset.singleton_add]; rfl
            rw [hcons, add_comm]
        · simp only [hf, ht, decide_true, decide_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, zero_add]
          by_cases hvp : v ∈ P'[i.val]'i.isLt
          · simp only [hvp, ↓reduceIte]
            have hne_t : endPt P' hP2 (i, true) ≠ v := (hstop_adj _ ht).ne.symm
            have hoth : v = otherEndPt P' hP2 (i, true) :=
              ((not_isInternal_iff_not_mem_or_otherEnd hne_t).mp hint).resolve_left (not_not.mpr hvp)
            have hvhead : v = (P'[i.val]'i.isLt).head hpne := hoth
            rw [cycleEdges_eq_pathEdges_add _ hp2, ← hvhead, Sym2.eq_swap]
          · simp only [hvp, ↓reduceIte, pathEdges_snoc _ hpne v]
            simp only [← Multiset.coe_add, Multiset.coe_singleton, Sym2.eq_swap]
        · simp only [hf, ht, decide_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, add_zero]
    have hlocal_mem_G : ∀ i : Fin P'.length, ∀ e ∈ itemEdges (transformIdx i), e ∈ G.edgeSet := by
      intro i e he
      have he_m : e ∈ ((itemEdges (transformIdx i) : List (Sym2 V)) : Multiset (Sym2 V)) + removedAt i :=
        Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr he))
      rw [hlocal_edges i, Multiset.mem_add] at he_m
      rcases he_m with hp_mem | hadd_mem
      · exact SimpleGraph.edgeSet_mono hle ((hD.1 _ (List.getElem_mem i.isLt)).2.2 e (Multiset.mem_coe.mp hp_mem))
      · unfold addedAt at hadd_mem
        rcases Multiset.mem_map.mp hadd_mem with ⟨b, hb, rfl⟩
        have hb' : (i, b) ∈ rotSet ∨ (i, b) ∈ stopSet :=
          (Finset.mem_filter.mp (show b ∈ (Finset.univ : Finset Bool).filter _ from hb)).2
        rcases hb' with hrot | hstop
        · exact hrot_adj (i, b) hrot
        · exact hstop_adj (i, b) hstop
    let items : List (Sum (List V) (List V)) := (List.finRange P'.length).map transformIdx
    let addedP : List (List V) := items.filterMap sumInl
    let addedC : List (List V) := items.filterMap sumInr
    refine ⟨addedP, addedC ++ C', ⟨?_, ?_, ?_⟩, ?_⟩
    -- 1. All paths in `addedP` satisfy `IsLPath G`
    · intro q hq
      rcases List.mem_filterMap.mp hq with ⟨s, hs, hsq⟩
      rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
      have hedge : ∀ e ∈ pathEdges q, e ∈ G.edgeSet := by
        intro e he
        cases hti : transformIdx i with
        | inl p' =>
          rw [hti] at hsq
          have hqp : p' = q := Option.some.inj hsq
          subst hqp
          have hmem : e ∈ itemEdges (transformIdx i) := by rw [hti]; exact he
          exact hlocal_mem_G i e hmem
        | inr c' => rw [hti] at hsq; simp [sumInl] at hsq
      have hp_valid := hD.1 (P'[i.val]'i.isLt) (List.getElem_mem i.isLt)
      dsimp only [transformIdx] at hsq
      by_cases hint : isInternal (P'[i.val]'i.isLt) v
      · rw [dif_pos hint] at hsq
        have hqeq : q = (if decide ((i, false) ∈ rotSet) then (splitAtV (P'[i.val]'i.isLt) v hint).1.reverse
              else (splitAtV (P'[i.val]'i.isLt) v hint).1) ++
            v :: (if decide ((i, true) ∈ rotSet) then (splitAtV (P'[i.val]'i.isLt) v hint).2.reverse
              else (splitAtV (P'[i.val]'i.isLt) v hint).2) := (Option.some.inj hsq).symm
        have hpeq := splitAtV_eq (P'[i.val]'i.isLt) v hint
        refine ⟨?_, ?_, hedge⟩
        · rw [hqeq, rotate_len_eq, ← hpeq]; exact hp_valid.1
        · rw [hqeq]; exact nodup_rotate_sides (hpeq ▸ hp_valid.2.1) _ _
      · rw [dif_neg hint] at hsq
        by_cases hf : (i, false) ∈ stopSet <;> by_cases ht : (i, true) ∈ stopSet
        · simp [hf, ht, sumInl] at hsq
        · simp only [hf, ht, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte] at hsq
          by_cases hvp : v ∈ P'[i.val]'i.isLt
          · simp [hvp, sumInl] at hsq
          · simp only [hvp, ↓reduceIte, sumInl, Option.some.injEq] at hsq
            subst hsq
            exact ⟨by simp; have := hp_valid.1; omega, List.nodup_cons.mpr ⟨hvp, hp_valid.2.1⟩, hedge⟩
        · simp only [hf, ht, decide_true, decide_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte] at hsq
          by_cases hvp : v ∈ P'[i.val]'i.isLt
          · simp [hvp, sumInl] at hsq
          · simp only [hvp, ↓reduceIte, sumInl, Option.some.injEq] at hsq
            subst hsq
            refine ⟨by simp; have := hp_valid.1; omega, ?_, hedge⟩
            rw [List.nodup_append]
            exact ⟨hp_valid.2.1, List.nodup_singleton v, fun a ha b hb => by
              rw [List.mem_singleton.mp hb]; intro hab; exact hvp (hab ▸ ha)⟩
        · simp only [hf, ht, decide_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
            sumInl, Option.some.injEq] at hsq
          subst hsq
          exact ⟨hp_valid.1, hp_valid.2.1, hedge⟩
    -- 2. All cycles in `addedC ++ C'` satisfy `IsLCycle G`
    · intro c hc
      rcases List.mem_append.mp hc with hc_new | hc_old
      · rcases List.mem_filterMap.mp hc_new with ⟨s, hs, hsc⟩
        rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
        have hedge : ∀ e ∈ cycleEdges c, e ∈ G.edgeSet := by
          intro e he
          cases hti : transformIdx i with
          | inl p' => rw [hti] at hsc; simp [sumInr] at hsc
          | inr c' =>
            rw [hti] at hsc
            have hcp : c' = c := Option.some.inj hsc
            subst hcp
            have hmem : e ∈ itemEdges (transformIdx i) := by rw [hti]; exact he
            exact hlocal_mem_G i e hmem
        have hp_valid := hD.1 (P'[i.val]'i.isLt) (List.getElem_mem i.isLt)
        dsimp only [transformIdx] at hsc
        by_cases hint : isInternal (P'[i.val]'i.isLt) v
        · rw [dif_pos hint] at hsc; simp [sumInr] at hsc
        · rw [dif_neg hint] at hsc
          by_cases hf : (i, false) ∈ stopSet <;> by_cases ht : (i, true) ∈ stopSet
          · simp only [hf, ht, decide_true, Bool.and_self, ↓reduceIte, sumInr, Option.some.injEq] at hsc
            subst hsc
            have hne_f : endPt P' hP2 (i, false) ≠ v := (hstop_adj _ hf).ne.symm
            have hne_t : endPt P' hP2 (i, true) ≠ v := (hstop_adj _ ht).ne.symm
            have hv_not : v ∉ P'[i.val]'i.isLt := by
              rcases (not_isInternal_iff_not_mem_or_otherEnd hne_f).mp hint with hnot | hoth
              · exact hnot
              · exact absurd hoth.symm hne_t
            exact ⟨by simp; have := hp_valid.1; omega,
              List.nodup_cons.mpr ⟨hv_not, hp_valid.2.1⟩, hedge⟩
          · simp only [hf, ht, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte] at hsc
            by_cases hvp : v ∈ P'[i.val]'i.isLt
            · simp only [hvp, ↓reduceIte, sumInr, Option.some.injEq] at hsc
              subst hsc
              have hne_f : endPt P' hP2 (i, false) ≠ v := (hstop_adj _ hf).ne.symm
              have hoth : v = otherEndPt P' hP2 (i, false) :=
                ((not_isInternal_iff_not_mem_or_otherEnd hne_f).mp hint).resolve_left (not_not.mpr hvp)
              rcases hstop_reach _ hf with ⟨w, hw, hr⟩
              exact ⟨stopping_length_ge_three hD (hS_not_adj w hw) hr hint hoth, hp_valid.2.1, hedge⟩
            · simp [hvp, sumInr] at hsc
          · simp only [hf, ht, decide_true, decide_false, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte] at hsc
            by_cases hvp : v ∈ P'[i.val]'i.isLt
            · simp only [hvp, ↓reduceIte, sumInr, Option.some.injEq] at hsc
              subst hsc
              have hne_t : endPt P' hP2 (i, true) ≠ v := (hstop_adj _ ht).ne.symm
              have hoth : v = otherEndPt P' hP2 (i, true) :=
                ((not_isInternal_iff_not_mem_or_otherEnd hne_t).mp hint).resolve_left (not_not.mpr hvp)
              rcases hstop_reach _ ht with ⟨w, hw, hr⟩
              exact ⟨stopping_length_ge_three hD (hS_not_adj w hw) hr hint hoth, hp_valid.2.1, hedge⟩
            · simp [hvp, sumInr] at hsc
          · simp [hf, ht, sumInr] at hsc
      · exact ⟨(hD.2.1 c hc_old).1, (hD.2.1 c hc_old).2.1,
          fun e he => SimpleGraph.edgeSet_mono hle ((hD.2.1 c hc_old).2.2 e he)⟩
    -- 3. Global edge multiset identity
    · unfold decompEdgeList
      rw [List.flatMap_append]
      have hitems_edges :
          ((addedP.flatMap pathEdges ++ addedC.flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
          ∑ i : Fin P'.length, ((itemEdges (transformIdx i) : List (Sym2 V)) : Multiset (Sym2 V)) := by
        dsimp only [addedP, addedC]
        rw [filterMap_inl_inr_edges items pathEdges cycleEdges]
        have hlen_items : items.length = P'.length := by simp [items]
        refine Finset.sum_bij (fun i _ => ⟨i.val, by rw [← hlen_items]; exact i.isLt⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.val, by rw [hlen_items]; exact j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i _ => ?_)
        simp only [items, itemEdges, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        cases transformIdx ⟨i.val, by rw [← hlen_items]; exact i.isLt⟩ <;> rfl
      have hsum_local :
          (∑ i : Fin P'.length, ((itemEdges (transformIdx i) : List (Sym2 V)) : Multiset (Sym2 V))) +
            (∑ i : Fin P'.length, removedAt i) =
          ((P'.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
            (∑ i : Fin P'.length, addedAt i) := by
        rw [← Finset.sum_add_distrib, list_finRange_flatMap_multiset P' pathEdges,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => hlocal_edges i)
      have hsum_added : ∑ i : Fin P'.length, addedAt i =
          (rotSet.val.map (fun a => s(v, endPt P' hP2 a))) +
          (stopSet.val.map (fun e => s(v, endPt P' hP2 e))) := by
        have hdisj_rs : Disjoint rotSet stopSet := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          exact hstop_ni e h2 (hrot_int e h1)
        have hunion : ∑ i : Fin P'.length, addedAt i =
            (rotSet ∪ stopSet).val.map (fun e => s(v, endPt P' hP2 e)) := by
          rw [← sum_fin_bool_multiset (rotSet ∪ stopSet) (fun e => s(v, endPt P' hP2 e))]
          apply Finset.sum_congr rfl
          intro i _
          have hfilt : (Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet ∨ (i, b) ∈ stopSet) =
              (Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet ∪ stopSet) := by
            ext b; simp [Finset.mem_union]
          unfold addedAt; rw [hfilt]
        rw [hunion, ← Finset.disjUnion_eq_union _ _ hdisj_rs, Finset.disjUnion_val, Multiset.map_add]
      have hsum_removed : ∑ i : Fin P'.length, removedAt i =
          rotSet.val.map (fun a => s(v, (arcTarget P' v a).getD v)) :=
        sum_fin_bool_multiset rotSet (fun a => s(v, (arcTarget P' v a).getD v))
      have hrot_val : rotSet.val = ∑ w ∈ S, ((arcsF w : List (Fin P'.length × Bool)) : Multiset _) := by
        unfold rotSet
        rw [biUnion_val_of_pairwise_disjoint S (fun w => (arcsF w).toFinset) hrot_disj]
        apply Finset.sum_congr rfl
        intro w hw
        exact list_toFinset_val_of_nodup (harcs_nodup w hw)
      have hstop_val : stopSet.val = S.val.map stopF :=
        Finset.image_val_of_injOn hstop_inj
      have htelescope : ∑ i : Fin P'.length, addedAt i =
          (∑ i : Fin P'.length, removedAt i) + (S.image (fun w => s(v, w))).val := by
        rw [hsum_added, hsum_removed, hrot_val, hstop_val]
        have hS_img : (S.image (fun w => s(v, w))).val = S.val.map (fun w => s(v, w)) :=
          Finset.image_val_of_injOn (fun _ _ _ _ h => sym2_mk_left_injective v h)
        rw [hS_img]
        have hmap_sum1 :
            (∑ w ∈ S, ((arcsF w : List (Fin P'.length × Bool)) : Multiset _)).map
              (fun a => s(v, endPt P' hP2 a)) =
            ∑ w ∈ S, (((arcsF w).map (fun a => s(v, endPt P' hP2 a)) : List (Sym2 V)) : Multiset _) := by
          rw [multiset_map_finset_sum]
          exact Finset.sum_congr rfl (fun _ _ => Multiset.map_coe _ _)
        have hmap_sum2 :
            (∑ w ∈ S, ((arcsF w : List (Fin P'.length × Bool)) : Multiset _)).map
              (fun a => s(v, (arcTarget P' v a).getD v)) =
            ∑ w ∈ S, (((arcsF w).filterMap (fun a => (arcTarget P' v a).map (fun y => s(v, y))) :
              List (Sym2 V)) : Multiset _) := by
          rw [multiset_map_finset_sum]
          apply Finset.sum_congr rfl
          intro w hw
          rw [Multiset.map_coe]
          congr 1
          exact filterMap_arcTarget_eq_map (fun y => s(v, y)) (arcsF w)
            (validChain_arcs_internal (hspec w hw).1)
        have hstop_sum :
            (S.val.map stopF).map (fun e => s(v, endPt P' hP2 e)) =
            ∑ w ∈ S, ({s(v, endPt P' hP2 (stopF w))} : Multiset (Sym2 V)) := by
          rw [Multiset.map_map]
          exact multiset_map_eq_sum_singleton S (fun w => s(v, endPt P' hP2 (stopF w)))
        have hS_sum :
            S.val.map (fun w => s(v, w)) = ∑ w ∈ S, ({s(v, w)} : Multiset (Sym2 V)) :=
          multiset_map_eq_sum_singleton S (fun w => s(v, w))
        rw [hmap_sum1, hmap_sum2, hstop_sum, hS_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro w hw
        have hbal := chain_edges_balance (hspec w hw).1
        simpa [← Multiset.coe_add, Multiset.coe_singleton] using hbal
      rw [htelescope, ← add_assoc] at hsum_local
      have hcancel :
          (∑ i : Fin P'.length, ((itemEdges (transformIdx i) : List (Sym2 V)) : Multiset (Sym2 V))) =
          ((P'.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
            (S.image (fun w => s(v, w))).val := by
        have hswap :
            (∑ i : Fin P'.length, ((itemEdges (transformIdx i) : List (Sym2 V)) : Multiset (Sym2 V))) +
              (∑ i : Fin P'.length, removedAt i) =
            (((P'.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
              (S.image (fun w => s(v, w))).val) + (∑ i : Fin P'.length, removedAt i) := by
          rw [hsum_local]; ac_rfl
        exact add_right_cancel hswap
      have hgoal :
          ((addedP.flatMap pathEdges ++ (addedC.flatMap cycleEdges ++ C'.flatMap cycleEdges) :
            List (Sym2 V)) : Multiset (Sym2 V)) =
          ((decompEdgeList P' C' : List (Sym2 V)) : Multiset (Sym2 V)) +
            (S.image (fun w => s(v, w))).val := by
        have h1 :
            ((addedP.flatMap pathEdges ++ (addedC.flatMap cycleEdges ++ C'.flatMap cycleEdges) :
              List (Sym2 V)) : Multiset (Sym2 V)) =
            ((addedP.flatMap pathEdges ++ addedC.flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
            ((C'.flatMap cycleEdges : List (Sym2 V)) : Multiset (Sym2 V)) := by
          simp only [← Multiset.coe_add]; ac_rfl
        rw [h1, hitems_edges, hcancel]
        unfold decompEdgeList
        simp only [← Multiset.coe_add]
        ac_rfl
      rw [hgoal, hD.2.2, hEdges_eq]
    -- 4. Total count conservation
    · have hlen_items : addedP.length + addedC.length = P'.length := by
        have h1 := filterMap_inl_inr_length items
        rw [List.length_map, List.length_finRange] at h1
        exact h1
      rw [List.length_append]
      omega

/-- Endpoint pair of a path (empty if path is empty). -/
private def pathEndPair (p : List V) : List V :=
  match p with
  | [] => []
  | a :: t => [a, (a :: t).getLast (List.cons_ne_nil _ _)]

/-- Multiset of all `2 * P.length` path endpoints in `P`. -/
private def endMultiset (P : List (List V)) : Multiset V :=
  ((P.flatMap pathEndPair : List V) : Multiset V)

private lemma count_endMultiset (P : List (List V)) (x : V) :
    Multiset.count x (endMultiset P) = endCount P x := by
  induction P with
  | nil => simp [endMultiset, endCount]
  | cons p ps ih =>
    cases p with
    | nil =>
      change Multiset.count x (endMultiset ps) = 0 + endCount ps x
      rw [zero_add]; exact ih
    | cons a t =>
      change Multiset.count x
          ((([a, (a :: t).getLast (List.cons_ne_nil _ _)] : List V) : Multiset V) + endMultiset ps) =
        ((if x = a then 1 else 0) +
          (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0)) + endCount ps x
      rw [Multiset.count_add, ih]
      change Multiset.count x (a ::ₘ (a :: t).getLast (List.cons_ne_nil _ _) ::ₘ 0) + endCount ps x = _
      rw [Multiset.count_cons, Multiset.count_cons, Multiset.count_zero]
      by_cases h1 : x = a <;> by_cases h2 : x = (a :: t).getLast (List.cons_ne_nil _ _) <;>
        simp [h1, h2, eq_comm, Nat.add_comm]

private lemma pathEnds_eq_pair (p : List V) (hp : p ≠ []) :
    ((pathEndPair p : List V) : Multiset V) = {p.head hp} + {p.getLast hp} := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a t =>
    simp only [pathEndPair, List.head_cons]
    change (a ::ₘ (a :: t).getLast (List.cons_ne_nil _ _) ::ₘ 0) = _
    rw [← Multiset.singleton_add, ← Multiset.singleton_add, add_zero]

/-- Single-Edge Extension (no cycle closing): absorbs a single edge `s(v, w)` into a path-only
decomposition `P` along a nodup chain ending at a path avoiding `v`, preserving `P.length`
and shifting `endCount` by `+1` at `v` and `-1` at `w`. -/
private lemma single_edge_ext [Fintype V] {G G' : SimpleGraph V}
    {P : List (List V)} (hD : IsDecomp G' P [])
    (hle : G' ≤ G) {v w : V} (hvw : G.Adj v w)
    (hEdges_eq : G'.edgeSet.toFinite.toFinset.val + {s(v, w)} = G.edgeSet.toFinite.toFinset.val)
    {hP2 : ∀ p ∈ P, 2 ≤ p.length}
    {arcs : List (Fin P.length × Bool)} {stop : Fin P.length × Bool}
    (hc : ValidChain P hP2 v w arcs stop)
    (hnd : (arcs.map (endPt P hP2) ++ [endPt P hP2 stop]).Nodup)
    (hv_not : v ∉ P[stop.1.val]'stop.1.isLt) :
    ∃ P' : List (List V), IsDecomp G P' [] ∧ P'.length = P.length ∧
      ∀ x : V, endCount P' x + (if x = w then 1 else 0) = endCount P x + (if x = v then 1 else 0) := by
  have harcs_nodup : arcs.Nodup :=
    List.Nodup.of_map (endPt P hP2) (List.nodup_append.mp hnd).1
  let rotSet : Finset (Fin P.length × Bool) := arcs.toFinset
  have hrot_int : ∀ a ∈ rotSet, isInternal (P[a.1.val]'a.1.isLt) v := fun a ha =>
    validChain_arcs_internal hc a (List.mem_toFinset.mp ha)
  have hstop_ni : ¬ isInternal (P[stop.1.val]'stop.1.isLt) v := validChain_stop_not_internal hc
  have hrot_adj : ∀ a ∈ rotSet, G.Adj v (endPt P hP2 a) := fun a ha =>
    reachable_adj_of_le hle hD.1 hvw
      (validChain_verts_reachable hc _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_toFinset.mp ha))))
  have hstop_adj : G.Adj v (endPt P hP2 stop) :=
    reachable_adj_of_le hle hD.1 hvw
      (validChain_verts_reachable hc _ (List.mem_append_right _ List.mem_cons_self))
  let newPath : Fin P.length → List V := fun i =>
    if h : isInternal (P[i.val]'i.isLt) v then
      let lr := splitAtV (P[i.val]'i.isLt) v h
      (if decide ((i, false) ∈ rotSet) then lr.1.reverse else lr.1) ++
        v :: (if decide ((i, true) ∈ rotSet) then lr.2.reverse else lr.2)
    else if i = stop.1 then
      if stop.2 then (P[i.val]'i.isLt) ++ [v] else v :: (P[i.val]'i.isLt)
    else P[i.val]'i.isLt
  let P' : List (List V) := (List.finRange P.length).map newPath
  let addedEdgesAt : Fin P.length → Multiset (Sym2 V) := fun i =>
    (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet ∨ (i, b) = stop)).val.map
      (fun b => s(v, endPt P hP2 (i, b))))
  let removedEdgesAt : Fin P.length → Multiset (Sym2 V) := fun i =>
    (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet)).val.map
      (fun b => s(v, (arcTarget P v (i, b)).getD v)))
  have hlocal_edges : ∀ i : Fin P.length,
      ((pathEdges (newPath i) : List (Sym2 V)) : Multiset (Sym2 V)) + removedEdgesAt i =
      ((pathEdges (P[i.val]'i.isLt) : List (Sym2 V)) : Multiset (Sym2 V)) + addedEdgesAt i := by
    intro i
    have hpne : P[i.val]'i.isLt ≠ [] := length_ge_two_ne_nil (hP2 _ (List.getElem_mem i.isLt))
    by_cases hint : isInternal (P[i.val]'i.isLt) v
    · have hne_stop : i ≠ stop.1 := fun h => hstop_ni (h ▸ hint)
      have hLne := splitAtV_left_ne (P[i.val]'i.isLt) v hint
      have hRne := splitAtV_right_ne (P[i.val]'i.isLt) v hint
      have hpeq := splitAtV_eq (P[i.val]'i.isLt) v hint
      have hendF : endPt P hP2 (i, false) = (splitAtV (P[i.val]'i.isLt) v hint).1.head hLne :=
        head_eq_split_left hpne hint
      have hendT : endPt P hP2 (i, true) = (splitAtV (P[i.val]'i.isLt) v hint).2.getLast hRne :=
        getLast_eq_split_right hpne hint
      have htgtF : (arcTarget P v (i, false)).getD v = (splitAtV (P[i.val]'i.isLt) v hint).1.getLast hLne := by
        unfold arcTarget; simp [hint]
      have htgtT : (arcTarget P v (i, true)).getD v = (splitAtV (P[i.val]'i.isLt) v hint).2.head hRne := by
        unfold arcTarget; simp [hint]
      have hbool_add : addedEdgesAt i =
          (if (i, false) ∈ rotSet then {s(v, (splitAtV (P[i.val]'i.isLt) v hint).1.head hLne)} else 0) +
          (if (i, true) ∈ rotSet then {s(v, (splitAtV (P[i.val]'i.isLt) v hint).2.getLast hRne)} else 0) := by
        unfold addedEdgesAt
        rw [bool_filter_map_multiset]
        have hnf : (i, false) ≠ stop := fun h => hne_stop (congr_arg Prod.fst h)
        have hnt : (i, true) ≠ stop := fun h => hne_stop (congr_arg Prod.fst h)
        simp only [hnf, hnt, or_false, hendF, hendT]
      have hbool_rem : removedEdgesAt i =
          (if (i, false) ∈ rotSet then {s(v, (splitAtV (P[i.val]'i.isLt) v hint).1.getLast hLne)} else 0) +
          (if (i, true) ∈ rotSet then {s(v, (splitAtV (P[i.val]'i.isLt) v hint).2.head hRne)} else 0) := by
        unfold removedEdgesAt
        rw [bool_filter_map_multiset]
        simp only [htgtF, htgtT]
      dsimp only [newPath]
      rw [dif_pos hint, hbool_add, hbool_rem]
      by_cases hf : (i, false) ∈ rotSet <;> by_cases ht : (i, true) ∈ rotSet
      · simp only [hf, ht, decide_true, ↓reduceIte]
        have hrb := rotate_both_edges _ _ hLne hRne v
        rw [← hpeq] at hrb
        simpa [Sym2.eq_swap, add_assoc] using hrb
      · simp only [hf, ht, decide_true, decide_false, ↓reduceIte, add_zero, Bool.false_eq_true]
        have hrl := rotate_left_edges _ (splitAtV (P[i.val]'i.isLt) v hint).2 hLne v
        rw [← hpeq] at hrl
        simpa [Sym2.eq_swap] using hrl
      · simp only [hf, ht, decide_true, decide_false, ↓reduceIte, zero_add, Bool.false_eq_true]
        have hrr := rotate_right_edges (splitAtV (P[i.val]'i.isLt) v hint).1 _ hRne v
        rw [← hpeq] at hrr
        simpa using hrr
      · simp only [hf, ht, decide_false, ↓reduceIte, add_zero, Bool.false_eq_true, ← hpeq]
    · have hno_rot_f : (i, false) ∉ rotSet := fun h => hint (hrot_int _ h)
      have hno_rot_t : (i, true) ∉ rotSet := fun h => hint (hrot_int _ h)
      have hrem0 : removedEdgesAt i = 0 := by
        unfold removedEdgesAt
        rw [bool_filter_map_multiset]
        simp [hno_rot_f, hno_rot_t]
      rw [hrem0, add_zero]
      dsimp only [newPath]
      rw [dif_neg hint]
      by_cases his : i = stop.1
      · rw [if_pos his]
        have hadd : addedEdgesAt i = {s(v, endPt P hP2 (i, stop.2))} := by
          unfold addedEdgesAt
          rw [bool_filter_map_multiset]
          cases hb : stop.2
          · have h1 : (i, false) = stop := Prod.ext his hb.symm
            have h2 : (i, true) ≠ stop := fun h => by have := congr_arg Prod.snd h; simp [hb] at this
            simp [hno_rot_t, h1, h2]
          · have h1 : (i, false) ≠ stop := fun h => by have := congr_arg Prod.snd h; simp [hb] at this
            have h2 : (i, true) = stop := Prod.ext his hb.symm
            simp [hno_rot_f, h1, h2]
        rw [hadd]
        cases hb : stop.2
        · simp only [Bool.false_eq_true, ↓reduceIte, pathEdges_cons_ne_nil v _ hpne]
          have hcons : ((s(v, (P[i.val]'i.isLt).head hpne) :: pathEdges (P[i.val]'i.isLt) :
              List (Sym2 V)) : Multiset (Sym2 V)) =
              {s(v, (P[i.val]'i.isLt).head hpne)} + (pathEdges (P[i.val]'i.isLt) : Multiset (Sym2 V)) := by
            rw [Multiset.singleton_add]; rfl
          rw [hcons, add_comm]; rfl
        · simp only [↓reduceIte, pathEdges_snoc _ hpne v]
          simp only [← Multiset.coe_add, Multiset.coe_singleton, Sym2.eq_swap]; rfl
      · rw [if_neg his]
        have hadd0 : addedEdgesAt i = 0 := by
          unfold addedEdgesAt
          rw [bool_filter_map_multiset]
          have hnf : (i, false) ≠ stop := fun h => his (congr_arg Prod.fst h)
          have hnt : (i, true) ≠ stop := fun h => his (congr_arg Prod.fst h)
          simp [hno_rot_f, hno_rot_t, hnf, hnt]
        rw [hadd0, add_zero]
  have hlocal_mem_G : ∀ i : Fin P.length, ∀ e ∈ pathEdges (newPath i), e ∈ G.edgeSet := by
    intro i e he
    have he_m : e ∈ ((pathEdges (newPath i) : List (Sym2 V)) : Multiset (Sym2 V)) + removedEdgesAt i :=
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr he))
    rw [hlocal_edges i, Multiset.mem_add] at he_m
    rcases he_m with hp_mem | hadd_mem
    · exact SimpleGraph.edgeSet_mono hle ((hD.1 _ (List.getElem_mem i.isLt)).2.2 e (Multiset.mem_coe.mp hp_mem))
    · unfold addedEdgesAt at hadd_mem
      rcases Multiset.mem_map.mp hadd_mem with ⟨b, hb, rfl⟩
      have hb' : (i, b) ∈ rotSet ∨ (i, b) = stop :=
        (Finset.mem_filter.mp (show b ∈ (Finset.univ : Finset Bool).filter _ from hb)).2
      rcases hb' with hrot | rfl
      · exact hrot_adj (i, b) hrot
      · exact hstop_adj
  have hnewPath_valid : ∀ i : Fin P.length, IsLPath G (newPath i) := by
    intro i
    have hp_valid := hD.1 (P[i.val]'i.isLt) (List.getElem_mem i.isLt)
    refine ⟨?_, ?_, hlocal_mem_G i⟩
    · dsimp only [newPath]
      by_cases hint : isInternal (P[i.val]'i.isLt) v
      · rw [dif_pos hint, rotate_len_eq, ← splitAtV_eq _ _ hint]; exact hp_valid.1
      · rw [dif_neg hint]
        by_cases his : i = stop.1
        · rw [if_pos his]
          cases stop.2 <;> simp <;> have := hp_valid.1 <;> omega
        · rw [if_neg his]; exact hp_valid.1
    · dsimp only [newPath]
      by_cases hint : isInternal (P[i.val]'i.isLt) v
      · rw [dif_pos hint]
        exact nodup_rotate_sides (splitAtV_eq (P[i.val]'i.isLt) v hint ▸ hp_valid.2.1) _ _
      · rw [dif_neg hint]
        by_cases his : i = stop.1
        · rw [if_pos his]
          have hv_not_p : v ∉ P[i.val]'i.isLt := his ▸ hv_not
          cases stop.2
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact List.nodup_cons.mpr ⟨hv_not_p, hp_valid.2.1⟩
          · simp only [↓reduceIte]
            rw [List.nodup_append]
            exact ⟨hp_valid.2.1, List.nodup_singleton v, fun a ha b hb' => by
              rw [List.mem_singleton.mp hb']; intro hab; exact hv_not_p (hab ▸ ha)⟩
        · rw [if_neg his]; exact hp_valid.2.1
  -- Global edge balance
  have hglobal_edges : ((decompEdgeList P' [] : List (Sym2 V)) : Multiset (Sym2 V)) =
      G.edgeSet.toFinite.toFinset.val := by
    unfold decompEdgeList
    simp only [List.flatMap_nil, List.append_nil]
    have hP'_sum : ((P'.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) =
        ∑ i : Fin P.length, ((pathEdges (newPath i) : List (Sym2 V)) : Multiset (Sym2 V)) := by
      rw [list_finRange_flatMap_multiset P' pathEdges]
      have hlen : P'.length = P.length := by simp [P']
      refine Finset.sum_bij (fun i _ => ⟨i.val, by rw [← hlen]; exact i.isLt⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨⟨j.val, by rw [hlen]; exact j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => ?_)
      simp [P']
    have hsum_local :
        (∑ i : Fin P.length, ((pathEdges (newPath i) : List (Sym2 V)) : Multiset (Sym2 V))) +
          (∑ i : Fin P.length, removedEdgesAt i) =
        ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) +
          (∑ i : Fin P.length, addedEdgesAt i) := by
      rw [← Finset.sum_add_distrib, list_finRange_flatMap_multiset P pathEdges,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => hlocal_edges i)
    have hstop_not_rot : stop ∉ rotSet := fun h => hstop_ni (hrot_int stop h)
    have hsum_add : ∑ i : Fin P.length, addedEdgesAt i =
        ((arcs.map (fun a => s(v, endPt P hP2 a)) ++ [s(v, endPt P hP2 stop)] : List (Sym2 V)) :
          Multiset (Sym2 V)) := by
      have heq : ∑ i : Fin P.length, addedEdgesAt i =
          (insert stop rotSet).val.map (fun e => s(v, endPt P hP2 e)) := by
        rw [← sum_fin_bool_multiset (insert stop rotSet) (fun e => s(v, endPt P hP2 e))]
        apply Finset.sum_congr rfl
        intro i _
        have hfilt : (Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet ∨ (i, b) = stop) =
            (Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ insert stop rotSet) := by
          ext b; simp [or_comm]
        unfold addedEdgesAt; rw [hfilt]
      rw [heq, Finset.insert_val_of_notMem hstop_not_rot]
      rw [show rotSet.val = (arcs : Multiset _) from list_toFinset_val_of_nodup harcs_nodup]
      simp only [Multiset.map_cons, ← Multiset.coe_add, Multiset.coe_singleton, Multiset.map_coe]
      rw [← Multiset.singleton_add, add_comm]
    have hsum_rem : ∑ i : Fin P.length, removedEdgesAt i =
        ((arcs.filterMap (fun a => (arcTarget P v a).map (fun y => s(v, y))) : List (Sym2 V)) :
          Multiset (Sym2 V)) := by
      rw [sum_fin_bool_multiset rotSet (fun a => s(v, (arcTarget P v a).getD v))]
      rw [show rotSet.val = (arcs : Multiset _) from list_toFinset_val_of_nodup harcs_nodup]
      rw [Multiset.map_coe]
      congr 1
      exact filterMap_arcTarget_eq_map (fun y => s(v, y)) arcs (validChain_arcs_internal hc)
    rw [hsum_add, hsum_rem, chain_edges_balance hc] at hsum_local
    have hcancel :
        (∑ i : Fin P.length, ((pathEdges (newPath i) : List (Sym2 V)) : Multiset (Sym2 V))) =
        ((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) + {s(v, w)} := by
      have hswap :
          (∑ i : Fin P.length, ((pathEdges (newPath i) : List (Sym2 V)) : Multiset (Sym2 V))) +
            ((arcs.filterMap (fun a => (arcTarget P v a).map (fun y => s(v, y))) : List (Sym2 V)) :
              Multiset (Sym2 V)) =
          (((P.flatMap pathEdges : List (Sym2 V)) : Multiset (Sym2 V)) + {s(v, w)}) +
            ((arcs.filterMap (fun a => (arcTarget P v a).map (fun y => s(v, y))) : List (Sym2 V)) :
              Multiset (Sym2 V)) := by
        rw [hsum_local]; ac_rfl
      exact add_right_cancel hswap
    rw [hP'_sum, hcancel]
    have hD22 := hD.2.2
    unfold decompEdgeList at hD22
    simp only [List.flatMap_nil, List.append_nil] at hD22
    rw [hD22, hEdges_eq]
  -- Global endpoint multiset balance
  have hend_bal : endMultiset P' + {w} = endMultiset P + {v} := by
    let remEndsAt : Fin P.length → Multiset V := fun i =>
      (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet ∨ (i, b) = stop)).val.map
        (fun b => endPt P hP2 (i, b)))
    let addEndsAt : Fin P.length → Multiset V := fun i =>
      (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet)).val.map
        (fun b => (arcTarget P v (i, b)).getD v)) +
      (if i = stop.1 then {v} else 0)
    have hlocal_ends : ∀ i : Fin P.length,
        ((pathEndPair (newPath i) : List V) : Multiset V) + remEndsAt i =
        ((pathEndPair (P[i.val]'i.isLt) : List V) : Multiset V) + addEndsAt i := by
      intro i
      have hpne : P[i.val]'i.isLt ≠ [] := length_ge_two_ne_nil (hP2 _ (List.getElem_mem i.isLt))
      have hnew_ne : newPath i ≠ [] := length_ge_two_ne_nil (hnewPath_valid i).1
      rw [pathEnds_eq_pair (newPath i) hnew_ne, pathEnds_eq_pair (P[i.val]'i.isLt) hpne]
      by_cases hint : isInternal (P[i.val]'i.isLt) v
      · have hne_stop : i ≠ stop.1 := fun h => hstop_ni (h ▸ hint)
        have hLne := splitAtV_left_ne (P[i.val]'i.isLt) v hint
        have hRne := splitAtV_right_ne (P[i.val]'i.isLt) v hint
        have hp_head := head_eq_split_left hpne hint
        have hp_last := getLast_eq_split_right hpne hint
        have htgtF : (arcTarget P v (i, false)).getD v = (splitAtV (P[i.val]'i.isLt) v hint).1.getLast hLne := by
          unfold arcTarget; simp [hint]
        have htgtT : (arcTarget P v (i, true)).getD v = (splitAtV (P[i.val]'i.isLt) v hint).2.head hRne := by
          unfold arcTarget; simp [hint]
        have hrem_i : remEndsAt i =
            (if (i, false) ∈ rotSet then {(splitAtV (P[i.val]'i.isLt) v hint).1.head hLne} else 0) +
            (if (i, true) ∈ rotSet then {(splitAtV (P[i.val]'i.isLt) v hint).2.getLast hRne} else 0) := by
          unfold remEndsAt
          rw [bool_filter_map_multiset]
          have hnf : (i, false) ≠ stop := fun h => hne_stop (congr_arg Prod.fst h)
          have hnt : (i, true) ≠ stop := fun h => hne_stop (congr_arg Prod.fst h)
          have hf_eq : endPt P hP2 (i, false) = (splitAtV (P[i.val]'i.isLt) v hint).1.head hLne := hp_head
          have ht_eq : endPt P hP2 (i, true) = (splitAtV (P[i.val]'i.isLt) v hint).2.getLast hRne := hp_last
          simp only [hnf, hnt, or_false, hf_eq, ht_eq]
        have hadd_i : addEndsAt i =
            (if (i, false) ∈ rotSet then {(splitAtV (P[i.val]'i.isLt) v hint).1.getLast hLne} else 0) +
            (if (i, true) ∈ rotSet then {(splitAtV (P[i.val]'i.isLt) v hint).2.head hRne} else 0) := by
          unfold addEndsAt
          rw [if_neg hne_stop, add_zero, bool_filter_map_multiset]
          simp only [htgtF, htgtT]
        have hdef : newPath i =
            (if decide ((i, false) ∈ rotSet) then (splitAtV (P[i.val]'i.isLt) v hint).1.reverse
              else (splitAtV (P[i.val]'i.isLt) v hint).1) ++
              v :: (if decide ((i, true) ∈ rotSet) then (splitAtV (P[i.val]'i.isLt) v hint).2.reverse
              else (splitAtV (P[i.val]'i.isLt) v hint).2) := by
          dsimp only [newPath]; rw [dif_pos hint]
        have hnew_head : (newPath i).head hnew_ne =
            if (i, false) ∈ rotSet then (splitAtV (P[i.val]'i.isLt) v hint).1.getLast hLne
            else (splitAtV (P[i.val]'i.isLt) v hint).1.head hLne := by
          have hL' : (if decide ((i, false) ∈ rotSet) then (splitAtV (P[i.val]'i.isLt) v hint).1.reverse
              else (splitAtV (P[i.val]'i.isLt) v hint).1) ≠ [] := by
            cases decide ((i, false) ∈ rotSet) <;> simpa using hLne
          have hh : (newPath i).head hnew_ne =
              (if decide ((i, false) ∈ rotSet) then (splitAtV (P[i.val]'i.isLt) v hint).1.reverse
                else (splitAtV (P[i.val]'i.isLt) v hint).1).head hL' := by
            generalize hq : newPath i = q at hnew_ne hdef ⊢
            subst hdef
            exact List.head_append_of_ne_nil hL'
          rw [hh]
          by_cases hf : (i, false) ∈ rotSet
          · simp only [hf, decide_true, ↓reduceIte]
            exact List.head_reverse (by simpa using hLne)
          · simp [hf]
        have hnew_last : (newPath i).getLast hnew_ne =
            if (i, true) ∈ rotSet then (splitAtV (P[i.val]'i.isLt) v hint).2.head hRne
            else (splitAtV (P[i.val]'i.isLt) v hint).2.getLast hRne := by
          have hR' : (if decide ((i, true) ∈ rotSet) then (splitAtV (P[i.val]'i.isLt) v hint).2.reverse
              else (splitAtV (P[i.val]'i.isLt) v hint).2) ≠ [] := by
            cases decide ((i, true) ∈ rotSet) <;> simpa using hRne
          have hl : (newPath i).getLast hnew_ne =
              (if decide ((i, true) ∈ rotSet) then (splitAtV (P[i.val]'i.isLt) v hint).2.reverse
                else (splitAtV (P[i.val]'i.isLt) v hint).2).getLast hR' := by
            generalize hq : newPath i = q at hnew_ne hdef ⊢
            subst hdef
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil v _), List.getLast_cons hR']
          rw [hl]
          by_cases ht : (i, true) ∈ rotSet
          · simp only [ht, decide_true, ↓reduceIte]
            exact List.getLast_reverse (by simpa using hRne)
          · simp [ht]
        rw [hnew_head, hnew_last, hp_head, hp_last, hrem_i, hadd_i]
        by_cases hf : (i, false) ∈ rotSet <;> by_cases ht : (i, true) ∈ rotSet <;>
          simp only [hf, ht, ↓reduceIte, add_zero, zero_add] <;> ac_rfl
      · have hno_rot_f : (i, false) ∉ rotSet := fun h => hint (hrot_int _ h)
        have hno_rot_t : (i, true) ∉ rotSet := fun h => hint (hrot_int _ h)
        by_cases his : i = stop.1
        · have hrem_i : remEndsAt i = {endPt P hP2 (i, stop.2)} := by
            unfold remEndsAt
            rw [bool_filter_map_multiset]
            cases hb : stop.2
            · have h1 : (i, false) = stop := Prod.ext his hb.symm
              have h2 : (i, true) ≠ stop := fun h => by have := congr_arg Prod.snd h; simp [hb] at this
              simp [hno_rot_t, h1, h2]
            · have h1 : (i, false) ≠ stop := fun h => by have := congr_arg Prod.snd h; simp [hb] at this
              have h2 : (i, true) = stop := Prod.ext his hb.symm
              simp [hno_rot_f, h1, h2]
          have hadd_i : addEndsAt i = {v} := by
            unfold addEndsAt
            rw [bool_filter_map_multiset, if_pos his]
            simp [hno_rot_f, hno_rot_t]
          rw [hrem_i, hadd_i]
          cases hb : stop.2
          · have hdef : newPath i = v :: (P[i.val]'i.isLt) := by
              dsimp only [newPath]; rw [dif_neg hint, if_pos his, hb]; rfl
            have hh : (newPath i).head hnew_ne = v := by
              generalize hq : newPath i = q at hnew_ne hdef ⊢; subst hdef; rfl
            have hl : (newPath i).getLast hnew_ne = (P[i.val]'i.isLt).getLast hpne := by
              generalize hq : newPath i = q at hnew_ne hdef ⊢; subst hdef
              exact List.getLast_cons hpne
            have he_eq : endPt P hP2 (i, false) = (P[i.val]'i.isLt).head hpne := rfl
            rw [hh, hl, he_eq]; ac_rfl
          · have hdef : newPath i = (P[i.val]'i.isLt) ++ [v] := by
              dsimp only [newPath]; rw [dif_neg hint, if_pos his, hb]; rfl
            have hh : (newPath i).head hnew_ne = (P[i.val]'i.isLt).head hpne := by
              generalize hq : newPath i = q at hnew_ne hdef ⊢; subst hdef
              exact List.head_append_of_ne_nil hpne
            have hl : (newPath i).getLast hnew_ne = v := by
              generalize hq : newPath i = q at hnew_ne hdef ⊢; subst hdef
              exact List.getLast_append_singleton _
            have he_eq : endPt P hP2 (i, true) = (P[i.val]'i.isLt).getLast hpne := rfl
            rw [hh, hl, he_eq]; ac_rfl
        · have hrem_i : remEndsAt i = 0 := by
            unfold remEndsAt
            rw [bool_filter_map_multiset]
            have hnf : (i, false) ≠ stop := fun h => his (congr_arg Prod.fst h)
            have hnt : (i, true) ≠ stop := fun h => his (congr_arg Prod.fst h)
            simp [hno_rot_f, hno_rot_t, hnf, hnt]
          have hadd_i : addEndsAt i = 0 := by
            unfold addEndsAt
            rw [bool_filter_map_multiset, if_neg his]
            simp [hno_rot_f, hno_rot_t]
          have hdef : newPath i = P[i.val]'i.isLt := by
            dsimp only [newPath]; rw [dif_neg hint, if_neg his]
          rw [hrem_i, hadd_i, add_zero, add_zero]
          generalize hq : newPath i = q at hnew_ne hdef ⊢
          subst hdef; rfl
    have hsum_ends :
        endMultiset P' + (∑ i : Fin P.length, remEndsAt i) =
        endMultiset P + (∑ i : Fin P.length, addEndsAt i) := by
      have h1 : endMultiset P' = ∑ i : Fin P.length, ((pathEndPair (newPath i) : List V) : Multiset V) := by
        unfold endMultiset
        rw [list_finRange_flatMap_multiset P' pathEndPair]
        have hlen : P'.length = P.length := by simp [P']
        refine Finset.sum_bij (fun i _ => ⟨i.val, by rw [← hlen]; exact i.isLt⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.val, by rw [hlen]; exact j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i _ => ?_)
        simp [P']
      have h2 : endMultiset P = ∑ i : Fin P.length, ((pathEndPair (P[i.val]'i.isLt) : List V) : Multiset V) :=
        list_finRange_flatMap_multiset P pathEndPair
      rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => hlocal_ends i)
    have hstop_not_rot : stop ∉ rotSet := fun h => hstop_ni (hrot_int stop h)
    have hsum_rem_ends : ∑ i : Fin P.length, remEndsAt i =
        ((arcs.map (endPt P hP2) ++ [endPt P hP2 stop] : List V) : Multiset V) := by
      have heq : ∑ i : Fin P.length, remEndsAt i =
          (insert stop rotSet).val.map (endPt P hP2) := by
        rw [← sum_fin_bool_multiset (insert stop rotSet) (endPt P hP2)]
        apply Finset.sum_congr rfl
        intro i _
        have hfilt : (Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet ∨ (i, b) = stop) =
            (Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ insert stop rotSet) := by
          ext b; simp [or_comm]
        unfold remEndsAt; rw [hfilt]
      rw [heq, Finset.insert_val_of_notMem hstop_not_rot]
      rw [show rotSet.val = (arcs : Multiset _) from list_toFinset_val_of_nodup harcs_nodup]
      simp only [Multiset.map_cons, ← Multiset.coe_add, Multiset.coe_singleton, Multiset.map_coe]
      rw [← Multiset.singleton_add, add_comm]
    have hsum_add_ends : ∑ i : Fin P.length, addEndsAt i =
        ((arcs.filterMap (arcTarget P v) : List V) : Multiset V) + {v} := by
      have hsplit : ∑ i : Fin P.length, addEndsAt i =
          (∑ i : Fin P.length, (((Finset.univ : Finset Bool).filter (fun b => (i, b) ∈ rotSet)).val.map
            (fun b => (arcTarget P v (i, b)).getD v))) +
          (∑ i : Fin P.length, if i = stop.1 then ({v} : Multiset V) else 0) :=
        Finset.sum_add_distrib
      rw [hsplit, Finset.sum_ite_eq' Finset.univ stop.1 (fun _ => ({v} : Multiset V))]
      simp only [Finset.mem_univ, ↓reduceIte]
      congr 1
      rw [sum_fin_bool_multiset rotSet (fun a => (arcTarget P v a).getD v)]
      rw [show rotSet.val = (arcs : Multiset _) from list_toFinset_val_of_nodup harcs_nodup]
      rw [Multiset.map_coe]
      congr 1
      exact filterMap_arcTarget_id_eq_map arcs (validChain_arcs_internal hc)
    rw [hsum_rem_ends, hsum_add_ends, chain_ends_balance hc] at hsum_ends
    have hswap :
        (endMultiset P' + {w}) + ((arcs.filterMap (arcTarget P v) : List V) : Multiset V) =
        (endMultiset P + {v}) + ((arcs.filterMap (arcTarget P v) : List V) : Multiset V) := by
      calc
        (endMultiset P' + {w}) + ((arcs.filterMap (arcTarget P v) : List V) : Multiset V)
          = endMultiset P' + (((arcs.filterMap (arcTarget P v) : List V) : Multiset V) + {w}) := by ac_rfl
        _ = endMultiset P + (((arcs.filterMap (arcTarget P v) : List V) : Multiset V) + {v}) := hsum_ends
        _ = (endMultiset P + {v}) + ((arcs.filterMap (arcTarget P v) : List V) : Multiset V) := by ac_rfl
    exact add_right_cancel hswap
  refine ⟨P', ⟨?_, by simp, hglobal_edges⟩, by simp [P'], ?_⟩
  · intro q hq
    rcases List.mem_map.mp hq with ⟨i, _, rfl⟩
    exact hnewPath_valid i
  · intro x
    have hcnt := congr_arg (Multiset.count x) hend_bal
    simp only [Multiset.count_add, Multiset.count_singleton, count_endMultiset] at hcnt
    simpa [eq_comm] using hcnt

end SimultaneousAbsorption

/- Section 5: Edge Deletion, Forest Decomposition, Cycle Absorption, and All-Odd Theorem -/
section AllOddTheorem

open scoped Classical

variable {V : Type}

/-- Instance-free degree of vertex `x` in `G` (avoids `Fintype (G.neighborSet x)` mismatches). -/
private noncomputable def deg [Fintype V] (G : SimpleGraph V) (x : V) : ℕ :=
  (Finset.univ.filter (fun y => G.Adj x y)).card

private lemma deg_eq_degree [Fintype V] (G : SimpleGraph V) (x : V) :
    deg G x = G.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold deg
  congr 1
  ext y
  simp [SimpleGraph.mem_neighborFinset]

private lemma deg_eq_card_incidence [Fintype V] (G : SimpleGraph V) (x : V) :
    deg G x = (G.edgeSet.toFinite.toFinset.filter (fun e => x ∈ e)).card := by
  rw [deg_eq_degree, ← SimpleGraph.card_incidenceFinset_eq_degree]
  congr 1
  ext e
  simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]

private lemma deg_pos_iff_exists_adj [Fintype V] (G : SimpleGraph V) (x : V) :
    0 < deg G x ↔ ∃ y : V, G.Adj x y := by
  unfold deg
  rw [Finset.card_pos]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  · rintro ⟨y, hy⟩; exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩

private lemma deg_mono [Fintype V] {G' G : SimpleGraph V} (hle : G' ≤ G) (x : V) :
    deg G' x ≤ deg G x := by
  unfold deg
  apply Finset.card_le_card
  intro y hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hle (Finset.mem_filter.mp hy).2⟩

private lemma endCount_pos_of_odd_deg [Fintype V] {G : SimpleGraph V} {P C : List (List V)}
    (hD : IsDecomp G P C) {x : V} (hodd : Odd (deg G x)) :
    1 ≤ endCount P x :=
  endCount_pos_of_odd_degree hD (deg_eq_degree G x ▸ hodd)

private noncomputable def oddVerts [Fintype V] (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun x => Odd (deg G x))

private noncomputable def posEvenVerts [Fintype V] (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun x => 0 < deg G x ∧ Even (deg G x))

private noncomputable def activeVerts [Fintype V] (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun x => 0 < deg G x)

private lemma activeVerts_card_eq [Fintype V] (G : SimpleGraph V) :
    (activeVerts G).card = (oddVerts G).card + (posEvenVerts G).card := by
  have hunion : activeVerts G = oddVerts G ∪ posEvenVerts G := by
    ext x
    simp only [activeVerts, oddVerts, posEvenVerts, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hpos
      rcases Nat.even_or_odd (deg G x) with he | ho
      · exact Or.inr ⟨hpos, he⟩
      · exact Or.inl ho
    · intro h
      rcases h with ho | ⟨hpos, _⟩
      · rcases ho with ⟨k, hk⟩; omega
      · exact hpos
  have hdisj : Disjoint (oddVerts G) (posEvenVerts G) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [oddVerts, posEvenVerts, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact (Nat.not_even_iff_odd.mpr h1) h2.2
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma activeVerts_mono [Fintype V] {G' G : SimpleGraph V} (hle : G' ≤ G) :
    activeVerts G' ⊆ activeVerts G := by
  intro x hx
  simp only [activeVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact Nat.lt_of_lt_of_le hx (deg_mono hle x)

private lemma sum_endCount_eq_twice_length [Fintype V] (P : List (List V))
    (hP : ∀ p ∈ P, 2 ≤ p.length) :
    ∑ x : V, endCount P x = 2 * P.length := by
  induction P with
  | nil => simp [endCount]
  | cons p ps ih =>
    have hp2 : 2 ≤ p.length := hP p List.mem_cons_self
    have hps2 : ∀ q ∈ ps, 2 ≤ q.length := fun q hq => hP q (List.mem_cons_of_mem _ hq)
    cases p with
    | nil => simp at hp2
    | cons a t =>
      have hsplit : ∑ x : V, endCount ((a :: t) :: ps) x =
          (∑ x : V, (if x = a then 1 else 0)) +
          (∑ x : V, (if x = (a :: t).getLast (List.cons_ne_nil _ _) then 1 else 0)) +
          (∑ x : V, endCount ps x) := by
        simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        rfl
      rw [hsplit, ih hps2]
      simp [Finset.sum_ite_eq']
      omega

private lemma deleteEdges_edgeFinset_eq [Fintype V] (G : SimpleGraph V) (E : Finset (Sym2 V)) :
    (G.deleteEdges (E : Set (Sym2 V))).edgeSet.toFinite.toFinset =
    G.edgeSet.toFinite.toFinset \ E := by
  ext e
  simp [SimpleGraph.edgeSet_deleteEdges]

private lemma deleteEdges_edgeFinset_val_add [Fintype V] (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : E ⊆ G.edgeSet.toFinite.toFinset) :
    (G.deleteEdges (E : Set (Sym2 V))).edgeSet.toFinite.toFinset.val + E.val =
    G.edgeSet.toFinite.toFinset.val := by
  rw [deleteEdges_edgeFinset_eq]
  have hdisj : Disjoint (G.edgeSet.toFinite.toFinset \ E) E := Finset.sdiff_disjoint
  rw [← Finset.disjUnion_val (G.edgeSet.toFinite.toFinset \ E) E hdisj,
    Finset.disjUnion_eq_union, Finset.sdiff_union_of_subset hE]

private lemma deleteEdges_card_add [Fintype V] (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : E ⊆ G.edgeSet.toFinite.toFinset) :
    (G.deleteEdges (E : Set (Sym2 V))).edgeSet.toFinite.toFinset.card + E.card =
    G.edgeSet.toFinite.toFinset.card := by
  rw [deleteEdges_edgeFinset_eq]
  exact Finset.card_sdiff_add_card_eq_card hE

private lemma deleteEdges_deg_add [Fintype V] (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : E ⊆ G.edgeSet.toFinite.toFinset) (x : V) :
    deg (G.deleteEdges (E : Set (Sym2 V))) x + (E.filter (fun e => x ∈ e)).card =
    deg G x := by
  rw [deg_eq_card_incidence, deg_eq_card_incidence, deleteEdges_edgeFinset_eq]
  have hdisj : Disjoint ((G.edgeSet.toFinite.toFinset \ E).filter (fun e => x ∈ e))
      (E.filter (fun e => x ∈ e)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext e
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro (⟨⟨heG, _⟩, hx⟩ | ⟨heE, hx⟩)
    · exact ⟨heG, hx⟩
    · exact ⟨hE heE, hx⟩
  · rintro ⟨heG, hx⟩
    by_cases heE : e ∈ E
    · exact Or.inr ⟨heE, hx⟩
    · exact Or.inl ⟨⟨heG, heE⟩, hx⟩

private lemma mem_pathEdges_mem_list {p : List V} {u w : V} (h : s(u, w) ∈ pathEdges p) :
    u ∈ p ∧ w ∈ p := by
  induction p with
  | nil => simp [pathEdges] at h
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges] at h
    | cons b r =>
      simp only [pathEdges, List.mem_cons] at h
      rcases h with heq | htail
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
      · rcases ih htail with ⟨hu, hw⟩
        exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hw⟩

private lemma pathEdges_nodup_of_nodup {p : List V} (hnd : p.Nodup) : (pathEdges p).Nodup := by
  induction p with
  | nil => simp [pathEdges]
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges]
    | cons b r =>
      rcases List.nodup_cons.mp hnd with ⟨ha_not, hbr⟩
      simp only [pathEdges, List.nodup_cons]
      exact ⟨fun hmem => ha_not (mem_pathEdges_mem_list hmem).1, ih hbr⟩

private lemma cycleEdges_nodup_of_nodup {c : List V} (h3 : 3 ≤ c.length) (hnd : c.Nodup) :
    (cycleEdges c).Nodup := by
  cases c with
  | nil => simp at h3
  | cons a t =>
    cases t with
    | nil => simp at h3
    | cons b r =>
      cases r with
      | nil => simp at h3
      | cons d r' =>
        unfold cycleEdges
        rw [List.nodup_append]
        refine ⟨pathEdges_nodup_of_nodup hnd, List.nodup_singleton _, ?_⟩
        intro e he e' he'
        rw [List.mem_singleton.mp he']
        intro heq
        subst heq
        rcases List.nodup_cons.mp hnd with ⟨ha_not, hbr⟩
        change s((a :: b :: d :: r').getLast _, a) ∈ s(a, b) :: pathEdges (b :: d :: r') at he
        rcases List.mem_cons.mp he with he_ab | he_tail
        · rw [Sym2.eq_iff] at he_ab
          have hlast_eq : (a :: b :: d :: r').getLast (List.cons_ne_nil _ _) =
              (d :: r').getLast (List.cons_ne_nil _ _) := by
            simp [List.getLast_cons]
          rcases he_ab with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [hlast_eq] at h1
            exact ha_not (List.mem_cons_of_mem b (h1 ▸ List.getLast_mem (List.cons_ne_nil d r')))
          · rw [hlast_eq] at h1
            exact (List.nodup_cons.mp hbr).1 (h1 ▸ List.getLast_mem (List.cons_ne_nil d r'))
        · exact ha_not (mem_pathEdges_mem_list he_tail).2

private lemma incCount_eq_card_filter_toFinset (es : List (Sym2 V)) (hnd : es.Nodup) (x : V) :
    (es.toFinset.filter (fun e => x ∈ e)).card = incCount es x := by
  have h1 : (es.toFinset.filter (fun e => x ∈ e)).val =
      Multiset.filter (fun e => x ∈ e) es.toFinset.val := rfl
  rw [Finset.card_def, h1, list_toFinset_val_of_nodup hnd, Multiset.filter_coe, Multiset.coe_card]
  rfl

/-- Acyclicity predicate for simple graphs (no `Walk.IsCycle`). -/
private def IsAcyclicG (G : SimpleGraph V) : Prop :=
  ∀ ⦃v : V⦄ (w : G.Walk v v), ¬ w.IsCycle

private lemma isAcyclicG_anti {G' G : SimpleGraph V} (hle : G' ≤ G) (h : IsAcyclicG G) :
    IsAcyclicG G' := by
  intro v w hw
  exact h (w.mapLe hle) (hw.mapLe hle)

private lemma walk_edges_eq_pathEdges_support {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.edges = pathEdges w.support := by
  induction w with
  | nil => rfl
  | @cons a b c hadj p ih =>
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.support_cons]
    cases hp : p.support with
    | nil => exact absurd hp (SimpleGraph.Walk.support_ne_nil p)
    | cons b' t =>
      have hbb : b' = b := by
        have hhd := SimpleGraph.Walk.head_support p
        simp [hp] at hhd
        exact hhd
      subst hbb
      rw [pathEdges, ih, hp]

/-- Extract a list-cycle `IsLCycle G c` from a graph that is not acyclic. -/
private lemma extract_lcycle_of_not_acyclic {G : SimpleGraph V} (h : ¬ IsAcyclicG G) :
    ∃ c : List V, IsLCycle G c := by
  unfold IsAcyclicG at h
  push Not at h
  rcases h with ⟨u, w, hw⟩
  let c : List V := w.support.dropLast
  have hsupp_len : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
  have h3 : 3 ≤ w.length := hw.three_le_length
  have hclen : 3 ≤ c.length := by
    simp only [c, List.length_dropLast, hsupp_len]
    omega
  have hsupp_eq : w.support = c ++ [u] := by
    have hne : w.support ≠ [] := SimpleGraph.Walk.support_ne_nil w
    have hlast : w.support.getLast hne = u := SimpleGraph.Walk.getLast_support w
    have hdrop := (List.dropLast_append_getLast hne).symm
    simp only [c, hlast] at hdrop ⊢
    exact hdrop
  have hc_head : ∀ hne : c ≠ [], c.head hne = u := by
    intro hne
    have h1 := SimpleGraph.Walk.head_support w
    have haux : ∀ (s : List V) (hs : s ≠ []), s = c ++ [u] → s.head hs = c.head hne := by
      rintro _ hs rfl
      exact List.head_append_of_ne_nil hne
    exact (haux w.support (SimpleGraph.Walk.support_ne_nil w) hsupp_eq).symm.trans h1
  have hc_nodup : c.Nodup := by
    have htail_nd : w.support.tail.Nodup := hw.support_nodup
    cases hc : c with
    | nil => simp [hc] at hclen
    | cons a t =>
      have ha : a = u := by
        have := hc_head (by rw [hc]; exact List.cons_ne_nil _ _)
        simpa [hc] using this
      subst a
      rw [hc] at hsupp_eq
      have htail_eq : w.support.tail = t ++ [u] := by
        rw [hsupp_eq]; rfl
      rw [htail_eq, List.nodup_append] at htail_nd
      rw [List.nodup_cons]
      refine ⟨?_, htail_nd.1⟩
      intro hu_mem
      exact htail_nd.2.2 u hu_mem u List.mem_cons_self rfl
  have hce_eq : cycleEdges c = w.edges := by
    rw [walk_edges_eq_pathEdges_support w, hsupp_eq]
    have hc2 : 2 ≤ c.length := by omega
    have hcne : c ≠ [] := length_ge_two_ne_nil hc2
    rw [pathEdges_snoc c hcne u]
    have hce_aux : ∀ (q : List V) (hq2 : 2 ≤ q.length),
        q.head (length_ge_two_ne_nil hq2) = u →
        cycleEdges q = pathEdges q ++ [s(q.getLast (length_ge_two_ne_nil hq2), u)] := by
      intro q hq2 hqh
      cases q with
      | nil => simp at hq2
      | cons a t =>
        cases t with
        | nil => simp at hq2
        | cons b r =>
          simp only [List.head_cons] at hqh
          subst a
          rfl
    exact hce_aux c hc2 (hc_head hcne)
  refine ⟨c, hclen, hc_nodup, ?_⟩
  intro e he
  rw [hce_eq] at he
  exact SimpleGraph.Walk.edges_subset_edgeSet w he

/-- Helper: in an acyclic graph, any maximal-length simple path has degree-1 head endpoint. -/
private lemma max_path_head_deg_one [Fintype V] {G : SimpleGraph V} (hacyc : IsAcyclicG G)
    {p : List V} (hp : IsLPath G p)
    (hmax : ∀ q : List V, IsLPath G q → q.length ≤ p.length) :
    deg G (p.head (length_ge_two_ne_nil hp.1)) = 1 := by
  cases p with
  | nil => exact absurd hp.1 (by simp)
  | cons a t =>
    cases t with
    | nil => exact absurd hp.1 (by simp)
    | cons b r =>
      simp only [List.head_cons]
      have hab : G.Adj a b := hp.2.2 s(a, b) (by simp [pathEdges])
      unfold deg
      have hsub : Finset.univ.filter (fun w => G.Adj a w) = {b} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro haw
          by_contra hwb
          by_cases hwm : w ∈ a :: b :: r
          · have hwa : w ≠ a := haw.ne.symm
            have hwr : w ∈ r := by
              rcases List.mem_cons.mp hwm with rfl | hwm'
              · exact absurd rfl hwa
              · rcases List.mem_cons.mp hwm' with rfl | hwr'
                · exact absurd rfl hwb
                · exact hwr'
            obtain ⟨L, R, rfl⟩ := List.append_of_mem hwr
            let cyc : List V := a :: b :: (L ++ [w])
            have hcyc_len : 3 ≤ cyc.length := by simp [cyc]
            have hcyc_nd : cyc.Nodup := by
              have hpref : cyc <+: a :: b :: (L ++ w :: R) := by
                refine ⟨R, ?_⟩
                simp [cyc, List.append_assoc]
              exact hp.2.1.sublist hpref.sublist
            have hcyc_edges : ∀ e ∈ cycleEdges cyc, e ∈ G.edgeSet := by
              intro e he
              have hce := cycleEdges_eq_pathEdges_add cyc (by omega)
              have he_m : e ∈ (cycleEdges cyc : Multiset (Sym2 V)) := Multiset.mem_coe.mpr he
              rw [hce, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_singleton] at he_m
              rcases he_m with hpe | heq
              · have hsub_pe : pathEdges cyc ⊆ pathEdges (a :: b :: (L ++ w :: R)) := by
                  have hsplit : a :: b :: (L ++ w :: R) = cyc ++ R := by
                    simp [cyc, List.append_assoc]
                  rw [hsplit]
                  cases R with
                  | nil => simp
                  | cons r0 rs =>
                    rw [pathEdges_append_cons]
                    intro x hx
                    exact List.mem_append_left _ (by
                      have hsnoc := pathEdges_snoc cyc (by simp [cyc]) r0
                      rw [hsnoc]; exact List.mem_append_left _ hx)
                exact hp.2.2 e (hsub_pe hpe)
              · subst heq
                have hlast : cyc.getLast (length_ge_two_ne_nil (by omega)) = w := by
                  simp [cyc]
                have hhead : cyc.head (length_ge_two_ne_nil (by omega)) = a := rfl
                rw [hlast, hhead]
                exact haw.symm
            obtain ⟨⟨_, ⟨wcyc, hwcyc⟩⟩, _⟩ := exists_lcycle_sigma G cyc ⟨hcyc_len, hcyc_nd, hcyc_edges⟩
            exact hacyc wcyc hwcyc
          · have hlonger : IsLPath G (w :: a :: b :: r) := by
              refine ⟨by simp, List.nodup_cons.mpr ⟨hwm, hp.2.1⟩, ?_⟩
              intro e he
              change e ∈ s(w, a) :: pathEdges (a :: b :: r) at he
              rcases List.mem_cons.mp he with rfl | htail
              · exact haw.symm
              · exact hp.2.2 e htail
            have hle := hmax _ hlonger
            simp at hle
        · rintro rfl; exact hab
      rw [hsub, Finset.card_singleton]

private lemma isLPath_reverse {G : SimpleGraph V} {p : List V} (hp : IsLPath G p) :
    IsLPath G p.reverse := by
  refine ⟨by simpa using hp.1, List.nodup_reverse.mpr hp.2.1, ?_⟩
  intro e he
  exact hp.2.2 e ((pathEdges_reverse_perm p).mem_iff.mp he)

/-- Forest Decomposition: every acyclic graph with no positive even-degree vertices
decomposes into edge-disjoint paths with `endCount P x = 1` on odd-degree vertices and `0` elsewhere. -/
private lemma forest_decomp [Fintype V] (G : SimpleGraph V) (hacyc : IsAcyclicG G)
    (heven0 : posEvenVerts G = ∅) :
    ∃ P : List (List V), IsDecomp G P [] ∧
      ∀ x : V, endCount P x = if Odd (deg G x) then 1 else 0 := by
  suffices h : ∀ m : ℕ, ∀ (G : SimpleGraph V),
      G.edgeSet.toFinite.toFinset.card = m → IsAcyclicG G → posEvenVerts G = ∅ →
      ∃ P : List (List V), IsDecomp G P [] ∧
        ∀ x : V, endCount P x = if Odd (deg G x) then 1 else 0 by
    exact h G.edgeSet.toFinite.toFinset.card G rfl hacyc heven0
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G hm hacyc heven0
    by_cases hempty : G.edgeSet.toFinite.toFinset = ∅
    · refine ⟨[], ⟨by simp, by simp, ?_⟩, ?_⟩
      · unfold decompEdgeList
        change (0 : Multiset (Sym2 V)) = G.edgeSet.toFinite.toFinset.val
        rw [hempty]; rfl
      · intro x
        have hdeg0 : deg G x = 0 := by
          rw [deg_eq_card_incidence, hempty]; simp
        simp [endCount, hdeg0]
    · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have he₀_mem : e₀ ∈ G.edgeSet := (Set.Finite.mem_toFinset _).mp he₀
      have hex2 : ∃ p : List V, IsLPath G p ∧ p.length = 2 := by
        induction e₀ using Sym2.ind with
        | _ a₀ b₀ =>
          have hab₀ : G.Adj a₀ b₀ := he₀_mem
          refine ⟨[a₀, b₀], ⟨by simp, ?_, ?_⟩, rfl⟩
          · simp [hab₀.ne]
          · intro e he; simp only [pathEdges, List.mem_singleton] at he; subst he; exact hab₀
      let maxLen : ℕ := Nat.findGreatest (fun k => ∃ p : List V, IsLPath G p ∧ p.length = k)
        (Fintype.card V)
      have h2le : 2 ≤ Fintype.card V := by
        rcases hex2 with ⟨p0, hp0, hp0len⟩
        have hcard : p0.length ≤ Fintype.card V := by
          simpa [List.toFinset_card_of_nodup hp0.2.1] using Finset.card_le_univ p0.toFinset
        omega
      have hmax_spec : ∃ p : List V, IsLPath G p ∧ p.length = maxLen :=
        Nat.findGreatest_spec (P := fun k => ∃ p : List V, IsLPath G p ∧ p.length = k) (m := 2) h2le hex2
      rcases hmax_spec with ⟨p, hp, hplen⟩
      have hmax : ∀ q : List V, IsLPath G q → q.length ≤ p.length := by
        intro q hq
        have hqle : q.length ≤ Fintype.card V := by
          simpa [List.toFinset_card_of_nodup hq.2.1] using Finset.card_le_univ q.toFinset
        rw [hplen]
        exact Nat.le_findGreatest hqle ⟨q, hq, rfl⟩
      have hpne : p ≠ [] := length_ge_two_ne_nil hp.1
      have hdeg_head : deg G (p.head hpne) = 1 := max_path_head_deg_one hacyc hp hmax
      have hdeg_last : deg G (p.getLast hpne) = 1 := by
        have hrev_ne : p.reverse ≠ [] := by simpa using hpne
        have hrev_deg := max_path_head_deg_one hacyc (isLPath_reverse hp)
          (fun q hq => by rw [List.length_reverse]; exact hmax q hq)
        simpa [List.head_reverse hrev_ne] using hrev_deg
      have hhead_ne_last : p.head hpne ≠ p.getLast hpne := by
        cases p with
        | nil => exact absurd rfl hpne
        | cons a t =>
          cases t with
          | nil => exact absurd hp.1 (by simp)
          | cons b r =>
            simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b r)]
            intro heq
            exact (List.nodup_cons.mp hp.2.1).1 (heq ▸ List.getLast_mem _)
      let E : Finset (Sym2 V) := (pathEdges p).toFinset
      have hE_sub : E ⊆ G.edgeSet.toFinite.toFinset := by
        intro e he
        exact (Set.Finite.mem_toFinset _).mpr (hp.2.2 e (List.mem_toFinset.mp he))
      let G' : SimpleGraph V := G.deleteEdges (E : Set (Sym2 V))
      have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
      have hpe_nd : (pathEdges p).Nodup := pathEdges_nodup_of_nodup hp.2.1
      have hE_pos : 0 < E.card := by
        rw [List.toFinset_card_of_nodup hpe_nd]
        cases p with
        | nil => exact absurd rfl hpne
        | cons a t =>
          cases t with
          | nil => exact absurd hp.1 (by simp)
          | cons b r => simp [pathEdges]
      have hcard_lt : G'.edgeSet.toFinite.toFinset.card < m := by
        have := deleteEdges_card_add G E hE_sub
        omega
      have hdeg' : ∀ x : V, deg G' x + incCount (pathEdges p) x = deg G x := by
        intro x
        rw [← incCount_eq_card_filter_toFinset (pathEdges p) hpe_nd x]
        exact deleteEdges_deg_add G E hE_sub x
      have heven0' : posEvenVerts G' = ∅ := by
        ext x
        simp only [posEvenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        intro hpos heven
        have hinc := incCount_pathEdges hp.1 hp.2.1 x
        have hdx := hdeg' x
        by_cases h1 : x = p.head hpne
        · have hinc1 : incCount (pathEdges p) x = 1 := by
            rw [hinc, h1]; simp [hhead_ne_last]
          have hG1 : deg G x = 1 := h1 ▸ hdeg_head
          omega
        · by_cases h2 : x = p.getLast hpne
          · have hinc1 : incCount (pathEdges p) x = 1 := by
              rw [hinc, h2]; simp [Ne.symm hhead_ne_last]
            have hG1 : deg G x = 1 := h2 ▸ hdeg_last
            omega
          · have hinc_even : Even (incCount (pathEdges p) x) := by
              rw [hinc]; simp only [h1, h2, ↓reduceIte, add_zero]
              split_ifs <;> simp
            have hG_even : Even (deg G x) := by
              rw [← hdx]; exact heven.add hinc_even
            have hG_pos : 0 < deg G x := by omega
            have hmem : x ∈ posEvenVerts G := by
              simp [posEvenVerts, hG_pos, hG_even]
            rw [heven0] at hmem
            exact Finset.notMem_empty x hmem
      obtain ⟨P', hD', hend'⟩ := ih G'.edgeSet.toFinite.toFinset.card hcard_lt G' rfl
        (isAcyclicG_anti hle hacyc) heven0'
      refine ⟨p :: P', ⟨?_, by simp, ?_⟩, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hp
        · have hq'' := hD'.1 q hq'
          exact ⟨hq''.1, hq''.2.1, fun e he => SimpleGraph.edgeSet_mono hle (hq''.2.2 e he)⟩
      · unfold decompEdgeList
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [← Multiset.coe_add]
        have hD'22 := hD'.2.2
        unfold decompEdgeList at hD'22
        simp only [List.flatMap_nil, List.append_nil] at hD'22
        rw [hD'22, ← list_toFinset_val_of_nodup hpe_nd, add_comm]
        exact deleteEdges_edgeFinset_val_add G E hE_sub
      · intro x
        have hend_cons : endCount (p :: P') x =
            (if x = p.head hpne then 1 else 0) + (if x = p.getLast hpne then 1 else 0) + endCount P' x := by
          cases p with
          | nil => exact absurd rfl hpne
          | cons a t => rfl
        rw [hend_cons, hend' x]
        have hinc := incCount_pathEdges hp.1 hp.2.1 x
        have hdx := hdeg' x
        by_cases h1 : x = p.head hpne
        · have hinc1 : incCount (pathEdges p) x = 1 := by rw [hinc, h1]; simp [hhead_ne_last]
          have hG1 : deg G x = 1 := h1 ▸ hdeg_head
          have hG'0 : deg G' x = 0 := by omega
          rw [hG1, hG'0]
          simp [h1, hhead_ne_last]
        · by_cases h2 : x = p.getLast hpne
          · have hinc1 : incCount (pathEdges p) x = 1 := by rw [hinc, h2]; simp [Ne.symm hhead_ne_last]
            have hG1 : deg G x = 1 := h2 ▸ hdeg_last
            have hG'0 : deg G' x = 0 := by omega
            rw [hG1, hG'0]
            simp [h2, Ne.symm hhead_ne_last]
          · have hinc_even : Even (incCount (pathEdges p) x) := by
              rw [hinc]; simp only [h1, h2, ↓reduceIte, add_zero]
              split_ifs <;> simp
            have hodd_iff : Odd (deg G' x) ↔ Odd (deg G x) := by
              rcases hinc_even with ⟨k, hk⟩
              constructor <;> rintro ⟨m', hm'⟩
              · exact ⟨m' + k, by omega⟩
              · exact ⟨m' - k, by omega⟩
            simp [h1, h2, hodd_iff]

/-- Inductive helper for absorbing the remaining `m - 1` edges of a cycle in the All-Odd case. -/
private lemma absorb_chain_tail [Fintype V] {G : SimpleGraph V} (heven0 : posEvenVerts G = ∅)
    (v₀ : V) :
    ∀ (rem : List V) (cur : V) (curG : SimpleGraph V) (curP : List (List V)),
      ∀ (hrem_ne : rem ≠ []),
      rem.getLast hrem_ne = v₀ →
      cur ∉ rem →
      rem.Nodup →
      curG ≤ G →
      (∀ e ∈ pathEdges (cur :: rem), e ∈ G.edgeSet ∧ e ∉ curG.edgeSet) →
      curG.edgeSet.toFinite.toFinset.val + ((pathEdges (cur :: rem) : List (Sym2 V)) : Multiset (Sym2 V)) =
        G.edgeSet.toFinite.toFinset.val →
      IsDecomp curG curP [] →
      (∀ x : V, endCount curP x + (if x = cur then 1 else 0) =
        (if Odd (deg G x) then 1 else 0) + (if x = v₀ then 1 else 0)) →
      ∃ P : List (List V), IsDecomp G P [] ∧
        ∀ x : V, endCount P x = if Odd (deg G x) then 1 else 0 := by
  intro rem
  induction rem with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons nxt more ih =>
    intro cur curG curP hrem_ne hlast hcur_not hrem_nd hle hpe_spec hEdges_eq hD hend
    have hP2 : ∀ p ∈ curP, 2 ≤ p.length := fun p hp => (hD.1 p hp).1
    have hcur_ne_nxt : cur ≠ nxt := fun h => hcur_not (h ▸ List.mem_cons_self)
    have hcur_ne_v0 : cur ≠ v₀ := fun h => hcur_not (h ▸ hlast ▸ List.getLast_mem hrem_ne)
    have hedge_step : s(cur, nxt) ∈ G.edgeSet ∧ s(cur, nxt) ∉ curG.edgeSet :=
      hpe_spec s(cur, nxt) (by simp [pathEdges])
    have hadj_G : G.Adj cur nxt := hedge_step.1
    have hnot_curG : ¬ curG.Adj cur nxt := hedge_step.2
    have hcur_odd : Odd (deg G cur) := by
      have hpos : 0 < deg G cur := (deg_pos_iff_exists_adj G cur).mpr ⟨nxt, hadj_G⟩
      rcases Nat.even_or_odd (deg G cur) with he | ho
      · exfalso
        have : cur ∈ posEvenVerts G := by simp [posEvenVerts, hpos, he]
        rw [heven0] at this; exact Finset.notMem_empty cur this
      · exact ho
    have hend_cur0 : endCount curP cur = 0 := by
      have h := hend cur
      simp only [↓reduceIte, hcur_odd, hcur_ne_v0] at h
      omega
    have hend_adj : ∀ x : V, G.Adj cur x → 1 ≤ endCount curP x := by
      intro x hx
      have hx_ne : x ≠ cur := hx.ne.symm
      have hx_odd : Odd (deg G x) := by
        have hpos : 0 < deg G x := (deg_pos_iff_exists_adj G x).mpr ⟨cur, hx.symm⟩
        rcases Nat.even_or_odd (deg G x) with he | ho
        · exfalso
          have : x ∈ posEvenVerts G := by simp [posEvenVerts, hpos, he]
          rw [heven0] at this; exact Finset.notMem_empty x this
        · exact ho
      have h := hend x
      simp only [hx_ne, hx_odd, ↓reduceIte, add_zero] at h
      omega
    obtain ⟨x_stop, hr, stop, hstop_end, hstop_ni⟩ :=
      exists_stopping_reachable hD hnot_curG
        (fun x hx => hend_adj x (reachable_adj_of_le hle hD.1 hadj_G hx))
    have hstop_ne_cur : endPt curP hP2 stop ≠ cur := by
      rw [hstop_end]; exact reachable_ne_v hD.1 hcur_ne_nxt.symm hr
    have hcur_not_stop : cur ∉ curP[stop.1.val]'stop.1.isLt := by
      rcases (not_isInternal_iff_not_mem_or_otherEnd hstop_ne_cur).mp hstop_ni with hnot | hoth
      · exact hnot
      · exfalso
        have h1 : 1 ≤ endCount curP cur := by
          rw [endCount_eq_card_endPt curP hP2 cur]
          exact Finset.card_pos.mpr ⟨(stop.1, !stop.2), by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hoth.symm⟩
        omega
    obtain ⟨arcs, hchain, hnd_chain⟩ := exists_nodup_chain_of_reachable hr hstop_end hstop_ni
    cases more with
    | nil =>
      have hnxt_eq : nxt = v₀ := by simpa using hlast
      subst hnxt_eq
      have hpe_sing : ((pathEdges [cur, nxt] : List (Sym2 V)) : Multiset (Sym2 V)) = {s(cur, nxt)} := rfl
      rw [hpe_sing] at hEdges_eq
      obtain ⟨P', hD', _, hend'⟩ := single_edge_ext hD hle hadj_G hEdges_eq hchain hnd_chain hcur_not_stop
      refine ⟨P', hD', ?_⟩
      intro x
      have h1 := hend' x
      have h2 := hend x
      omega
    | cons nxt2 more' =>
      let remEdges : Finset (Sym2 V) := (pathEdges (nxt :: nxt2 :: more')).toFinset
      have hrem_nd_pe : (pathEdges (nxt :: nxt2 :: more')).Nodup :=
        pathEdges_nodup_of_nodup hrem_nd
      have hrem_sub : remEdges ⊆ G.edgeSet.toFinite.toFinset := by
        intro e he
        exact (Set.Finite.mem_toFinset _).mpr
          (hpe_spec e (List.mem_cons_of_mem _ (List.mem_toFinset.mp he))).1
      let midG : SimpleGraph V := G.deleteEdges (remEdges : Set (Sym2 V))
      have hmid_le_G : midG ≤ G := SimpleGraph.deleteEdges_le _
      have hcur_le_mid : curG ≤ midG := by
        intro a b hab
        simp only [midG, SimpleGraph.deleteEdges_adj, Finset.mem_coe, remEdges, List.mem_toFinset]
        exact ⟨hle hab, fun hmem => (hpe_spec s(a, b) (List.mem_cons_of_mem _ hmem)).2 hab⟩
      have hcur_add_mid : curG.edgeSet.toFinite.toFinset.val + {s(cur, nxt)} =
          midG.edgeSet.toFinite.toFinset.val := by
        have h1 : curG.edgeSet.toFinite.toFinset.val + {s(cur, nxt)} + remEdges.val =
            G.edgeSet.toFinite.toFinset.val := by
          rw [list_toFinset_val_of_nodup hrem_nd_pe]
          have hcons : ((pathEdges (cur :: nxt :: nxt2 :: more') : List (Sym2 V)) : Multiset (Sym2 V)) =
              {s(cur, nxt)} + ((pathEdges (nxt :: nxt2 :: more') : List (Sym2 V)) : Multiset (Sym2 V)) := by
            simp only [pathEdges]; rw [Multiset.singleton_add]; rfl
          rw [← hEdges_eq, hcons, add_assoc]
        have h2 := deleteEdges_edgeFinset_val_add G remEdges hrem_sub
        exact add_right_cancel (h1.trans h2.symm)
      have hmid_adj : midG.Adj cur nxt := by
        have hpe_nd : (pathEdges (cur :: nxt :: nxt2 :: more')).Nodup :=
          pathEdges_nodup_of_nodup (List.nodup_cons.mpr ⟨hcur_not, hrem_nd⟩)
        have hnot_rem : s(cur, nxt) ∉ pathEdges (nxt :: nxt2 :: more') :=
          (List.nodup_cons.mp hpe_nd).1
        simp only [midG, SimpleGraph.deleteEdges_adj, Finset.mem_coe, remEdges, List.mem_toFinset]
        exact ⟨hadj_G, hnot_rem⟩
      obtain ⟨midP, hmidD, _, hmid_end⟩ :=
        single_edge_ext hD hcur_le_mid hmid_adj hcur_add_mid hchain hnd_chain hcur_not_stop
      have hrem_ne' : nxt2 :: more' ≠ [] := List.cons_ne_nil _ _
      have hlast' : (nxt2 :: more').getLast hrem_ne' = v₀ := by
        simpa [List.getLast_cons hrem_ne'] using hlast
      have hmid_edges_eq : midG.edgeSet.toFinite.toFinset.val +
          ((pathEdges (nxt :: nxt2 :: more') : List (Sym2 V)) : Multiset (Sym2 V)) =
          G.edgeSet.toFinite.toFinset.val := by
        rw [← list_toFinset_val_of_nodup hrem_nd_pe]
        exact deleteEdges_edgeFinset_val_add G remEdges hrem_sub
      exact ih nxt midG midP hrem_ne' hlast'
        (List.nodup_cons.mp hrem_nd).1 (List.nodup_cons.mp hrem_nd).2
        hmid_le_G
        (fun e he => ⟨(hpe_spec e (List.mem_cons_of_mem _ he)).1,
          by simp [midG, SimpleGraph.edgeSet_deleteEdges, remEdges, he]⟩)
        hmid_edges_eq hmidD
        (fun x => by have h1 := hmid_end x; have h2 := hend x; omega)

private lemma cycleEdges_reverse_tail_multiset (v₀ : V) (t : List V) (ht : 2 ≤ t.length) :
    ((cycleEdges (v₀ :: t.reverse) : List (Sym2 V)) : Multiset (Sym2 V)) =
    ((cycleEdges (v₀ :: t) : List (Sym2 V)) : Multiset (Sym2 V)) := by
  have htne : t ≠ [] := length_ge_two_ne_nil ht
  have htrne : t.reverse ≠ [] := by simpa using htne
  rw [cycleEdges_cons_eq v₀ t.reverse htrne, cycleEdges_cons_eq v₀ t htne]
  have hperm : (pathEdges t.reverse : Multiset (Sym2 V)) = (pathEdges t : Multiset (Sym2 V)) :=
    Multiset.coe_eq_coe.mpr (pathEdges_reverse_perm t)
  rw [hperm, List.head_reverse htrne, List.getLast_reverse htrne]
  ac_rfl

/-- Absorbs a simple cycle `c` into a path-only decomposition `P₀` of `G \ cycleEdges c`
when `G` has no positive even-degree vertices. -/
private lemma absorb_cycle_all_odd [Fintype V] {G : SimpleGraph V} (heven0 : posEvenVerts G = ∅)
    {c : List V} (hc : IsLCycle G c)
    {P₀ : List (List V)}
    (hD₀ : IsDecomp (G.deleteEdges ((cycleEdges c).toFinset : Set (Sym2 V))) P₀ [])
    (hend₀ : ∀ x : V, endCount P₀ x = if Odd (deg G x) then 1 else 0) :
    ∃ P : List (List V), IsDecomp G P [] ∧
      ∀ x : V, endCount P x = if Odd (deg G x) then 1 else 0 := by
  cases c with
  | nil => exact absurd hc.1 (by simp)
  | cons v₀ t =>
    cases t with
    | nil => exact absurd hc.1 (by simp)
    | cons v₁ r =>
      cases r with
      | nil => exact absurd hc.1 (by simp)
      | cons v₂ r' =>
        let G₀ : SimpleGraph V := G.deleteEdges ((cycleEdges (v₀ :: v₁ :: v₂ :: r')).toFinset : Set (Sym2 V))
        have hle₀ : G₀ ≤ G := SimpleGraph.deleteEdges_le _
        have hP2 : ∀ p ∈ P₀, 2 ≤ p.length := fun p hp => (hD₀.1 p hp).1
        let vlast : V := (v₂ :: r').getLast (List.cons_ne_nil _ _)
        have hv0_not : v₀ ∉ v₁ :: v₂ :: r' := (List.nodup_cons.mp hc.2.1).1
        have hv1_not : v₁ ∉ v₂ :: r' := (List.nodup_cons.mp (List.nodup_cons.mp hc.2.1).2).1
        have hvlast_mem : vlast ∈ v₂ :: r' := List.getLast_mem (List.cons_ne_nil v₂ r')
        have hwne : v₁ ≠ vlast := fun h => hv1_not (h ▸ hvlast_mem)
        have hv1_ne_v0 : v₁ ≠ v₀ := fun h => hv0_not (h ▸ List.mem_cons_self)
        have hvlast_ne_v0 : vlast ≠ v₀ := fun h => hv0_not (h ▸ List.mem_cons_of_mem v₁ hvlast_mem)
        have hmem_e1 : s(v₀, v₁) ∈ cycleEdges (v₀ :: v₁ :: v₂ :: r') := by
          simp [cycleEdges, pathEdges]
        have hmem_e2 : s(v₀, vlast) ∈ cycleEdges (v₀ :: v₁ :: v₂ :: r') := by
          have hlast_eq : (v₀ :: v₁ :: v₂ :: r').getLast (List.cons_ne_nil _ _) = vlast := by
            simp [vlast]
          simp [cycleEdges, hlast_eq, Sym2.eq_swap]
        have hadj_1 : G.Adj v₀ v₁ := hc.2.2 _ hmem_e1
        have hadj_2 : G.Adj v₀ vlast := hc.2.2 _ hmem_e2
        have hnot_1 : ¬ G₀.Adj v₀ v₁ := by
          simp [G₀, SimpleGraph.deleteEdges_adj, hmem_e1]
        have hnot_2 : ¬ G₀.Adj v₀ vlast := by
          simp [G₀, SimpleGraph.deleteEdges_adj, hmem_e2]
        have hv0_le1 : endCount P₀ v₀ ≤ 1 := by rw [hend₀ v₀]; split_ifs <;> omega
        have hend_adj : ∀ x : V, G.Adj v₀ x → 1 ≤ endCount P₀ x := by
          intro x hx
          have hpos : 0 < deg G x := (deg_pos_iff_exists_adj G x).mpr ⟨v₀, hx.symm⟩
          have hodd : Odd (deg G x) := by
            rcases Nat.even_or_odd (deg G x) with he | ho
            · exfalso
              have : x ∈ posEvenVerts G := by simp [posEvenVerts, hpos, he]
              rw [heven0] at this; exact Finset.notMem_empty x this
            · exact ho
          rw [hend₀ x]; simp [hodd]
        obtain ⟨w, hw_or, x_stop, hr, stop, hstop_end, hv0_not_stop⟩ :=
          exists_stopping_avoid_v_of_two_sources hD₀ hwne hv1_ne_v0 hvlast_ne_v0 hnot_1 hnot_2 hv0_le1
            (fun x hx => by
              rcases hx with hx1 | hx2
              · exact hend_adj x (reachable_adj_of_le hle₀ hD₀.1 hadj_1 hx1)
              · exact hend_adj x (reachable_adj_of_le hle₀ hD₀.1 hadj_2 hx2))
        have hstop_ni : ¬ isInternal (P₀[stop.1.val]'stop.1.isLt) v₀ := fun hint => hv0_not_stop hint.1
        obtain ⟨arcs, hchain, hnd_chain⟩ := exists_nodup_chain_of_reachable hr hstop_end hstop_ni
        have horient : ∃ (rest : List V),
            rest ≠ [] ∧ (v₀ :: w :: rest).Nodup ∧
            ((cycleEdges (v₀ :: w :: rest) : List (Sym2 V)) : Multiset (Sym2 V)) =
              ((cycleEdges (v₀ :: v₁ :: v₂ :: r') : List (Sym2 V)) : Multiset (Sym2 V)) := by
          rcases hw_or with rfl | rfl
          · exact ⟨v₂ :: r', List.cons_ne_nil _ _, hc.2.1, rfl⟩
          · let t := v₁ :: v₂ :: r'
            have htlen : 2 ≤ t.length := by simp [t]
            have htrne : t.reverse ≠ [] := by simp [t]
            have htr_head : t.reverse.head htrne = vlast := by
              rw [List.head_reverse htrne]; simp [t, vlast]
            cases htr : t.reverse with
            | nil => exact absurd htr htrne
            | cons a rest =>
              have ha : a = vlast := by simpa [htr] using htr_head
              subst ha
              have hrest_ne : rest ≠ [] := by
                have hlen : (vlast :: rest).length = t.length := by
                  have hrev := List.length_reverse (as := t)
                  rw [htr] at hrev
                  exact hrev
                intro h; subst h; simp at hlen; omega
              have hnd' : (v₀ :: vlast :: rest).Nodup := by
                rw [← htr, List.nodup_cons]
                refine ⟨by rw [List.mem_reverse]; exact hv0_not,
                  List.nodup_reverse.mpr (List.nodup_cons.mp hc.2.1).2⟩
              refine ⟨rest, hrest_ne, hnd', ?_⟩
              rw [← htr]
              exact cycleEdges_reverse_tail_multiset v₀ t htlen
        rcases horient with ⟨rest, hrest_ne, hnd_orient, hce_perm⟩
        have hce_len_orient : 3 ≤ (v₀ :: w :: rest).length := by
          cases rest with
          | nil => exact absurd rfl hrest_ne
          | cons _ _ => simp
        have hce_nodup_orient : (cycleEdges (v₀ :: w :: rest)).Nodup :=
          cycleEdges_nodup_of_nodup hce_len_orient hnd_orient
        have hce_toFinset_eq : (cycleEdges (v₀ :: w :: rest)).toFinset =
            (cycleEdges (v₀ :: v₁ :: v₂ :: r')).toFinset := by
          ext e
          simp only [List.mem_toFinset]
          have := congr_arg (e ∈ ·) hce_perm
          simpa using this
        have hce_edges_G : ∀ e ∈ cycleEdges (v₀ :: w :: rest), e ∈ G.edgeSet := by
          intro e he
          have : e ∈ cycleEdges (v₀ :: v₁ :: v₂ :: r') := by
            have := congr_arg (e ∈ ·) hce_perm
            exact (by simpa using this : e ∈ cycleEdges (v₀ :: w :: rest) ↔ _).mp he
          exact hc.2.2 e this
        let rem : List V := rest ++ [v₀]
        have hrem_ne : rem ≠ [] := by simp [rem]
        have hce_split : cycleEdges (v₀ :: w :: rest) = s(v₀, w) :: pathEdges (w :: rem) := by
          have hwrest_ne : w :: rest ≠ [] := List.cons_ne_nil _ _
          have h1 : cycleEdges (v₀ :: w :: rest) =
              pathEdges (v₀ :: w :: rest) ++ [s((v₀ :: w :: rest).getLast (List.cons_ne_nil _ _), v₀)] := by
            cases rest with
            | nil => exact absurd rfl hrest_ne
            | cons _ _ => rfl
          rw [h1]
          have hlast_eq : (v₀ :: w :: rest).getLast (List.cons_ne_nil _ _) =
              (w :: rest).getLast hwrest_ne := List.getLast_cons hwrest_ne
          rw [hlast_eq, pathEdges, List.cons_append, ← pathEdges_snoc (w :: rest) hwrest_ne v₀]
          rfl
        have hrem_pe_nd : (pathEdges (w :: rem)).Nodup := by
          rw [hce_split] at hce_nodup_orient
          exact (List.nodup_cons.mp hce_nodup_orient).2
        have he1_not_rem : s(v₀, w) ∉ pathEdges (w :: rem) := by
          rw [hce_split] at hce_nodup_orient
          exact (List.nodup_cons.mp hce_nodup_orient).1
        let remE : Finset (Sym2 V) := (pathEdges (w :: rem)).toFinset
        have hremE_sub : remE ⊆ G.edgeSet.toFinite.toFinset := by
          intro e he
          exact (Set.Finite.mem_toFinset _).mpr
            (hce_edges_G e (by rw [hce_split]; exact List.mem_cons_of_mem _ (List.mem_toFinset.mp he)))
        let G₁ : SimpleGraph V := G.deleteEdges (remE : Set (Sym2 V))
        have hG₁_le_G : G₁ ≤ G := SimpleGraph.deleteEdges_le _
        have hG₀_le_G₁ : G₀ ≤ G₁ := by
          intro a b hab
          simp only [G₀, SimpleGraph.deleteEdges_adj, Finset.mem_coe] at hab
          rw [← hce_toFinset_eq, List.mem_toFinset, hce_split, List.mem_cons, not_or] at hab
          simp only [G₁, SimpleGraph.deleteEdges_adj, Finset.mem_coe, remE, List.mem_toFinset]
          exact ⟨hab.1, hab.2.2⟩
        have hG₁_adj : G₁.Adj v₀ w := by
          have hadj_w : G.Adj v₀ w := hce_edges_G _ (by rw [hce_split]; exact List.mem_cons_self)
          simp only [G₁, SimpleGraph.deleteEdges_adj, Finset.mem_coe, remE, List.mem_toFinset]
          exact ⟨hadj_w, he1_not_rem⟩
        have hG₀_add_G₁ : G₀.edgeSet.toFinite.toFinset.val + {s(v₀, w)} =
            G₁.edgeSet.toFinite.toFinset.val := by
          have hG₀_eq : G₀ = G.deleteEdges ((cycleEdges (v₀ :: w :: rest)).toFinset : Set (Sym2 V)) := by
            simp [G₀, hce_toFinset_eq]
          have hce_sub : (cycleEdges (v₀ :: w :: rest)).toFinset ⊆ G.edgeSet.toFinite.toFinset := by
            intro e he; exact (Set.Finite.mem_toFinset _).mpr (hce_edges_G e (List.mem_toFinset.mp he))
          have h1 : G₀.edgeSet.toFinite.toFinset.val + {s(v₀, w)} + remE.val =
              G.edgeSet.toFinite.toFinset.val := by
            have htot := deleteEdges_edgeFinset_val_add G (cycleEdges (v₀ :: w :: rest)).toFinset hce_sub
            rw [← hG₀_eq] at htot
            rw [list_toFinset_val_of_nodup hce_nodup_orient, hce_split] at htot
            rw [list_toFinset_val_of_nodup hrem_pe_nd]
            have hcons : ((s(v₀, w) :: pathEdges (w :: rem) : List (Sym2 V)) : Multiset (Sym2 V)) =
                {s(v₀, w)} + ((pathEdges (w :: rem) : List (Sym2 V)) : Multiset (Sym2 V)) := by
              rw [Multiset.singleton_add]; rfl
            rw [hcons, ← add_assoc] at htot
            exact htot
          have h2 := deleteEdges_edgeFinset_val_add G remE hremE_sub
          exact add_right_cancel (h1.trans h2.symm)
        obtain ⟨P₁, hD₁, _, hend₁⟩ :=
          single_edge_ext hD₀ hG₀_le_G₁ hG₁_adj hG₀_add_G₁ (hP2 := hP2) hchain hnd_chain hv0_not_stop
        have hrem_nd : rem.Nodup := by
          rcases List.nodup_cons.mp hnd_orient with ⟨hv0_not', hw_nd⟩
          rcases List.nodup_cons.mp hw_nd with ⟨_, hrest_nd⟩
          rw [List.nodup_append]
          refine ⟨hrest_nd, List.nodup_singleton v₀, fun a ha b hb => ?_⟩
          rw [List.mem_singleton.mp hb]
          intro hab; subst hab
          exact hv0_not' (List.mem_cons_of_mem w ha)
        have hw_not_rem : w ∉ rem := by
          rcases List.nodup_cons.mp hnd_orient with ⟨hv0_not', hw_nd⟩
          rcases List.nodup_cons.mp hw_nd with ⟨hw_not_rest, _⟩
          simp only [rem, List.mem_append, List.mem_singleton, not_or]
          exact ⟨hw_not_rest, fun h => hv0_not' (h ▸ List.mem_cons_self)⟩
        have hG₁_edges_eq : G₁.edgeSet.toFinite.toFinset.val +
            ((pathEdges (w :: rem) : List (Sym2 V)) : Multiset (Sym2 V)) =
            G.edgeSet.toFinite.toFinset.val := by
          rw [← list_toFinset_val_of_nodup hrem_pe_nd]
          exact deleteEdges_edgeFinset_val_add G remE hremE_sub
        exact absorb_chain_tail heven0 v₀ rem w G₁ P₁ hrem_ne
          (List.getLast_append_singleton rest) hw_not_rem hrem_nd hG₁_le_G
          (fun e he => ⟨hce_edges_G e (by rw [hce_split]; exact List.mem_cons_of_mem _ he),
            by simp [G₁, SimpleGraph.edgeSet_deleteEdges, remE, he]⟩)
          hG₁_edges_eq hD₁
          (fun x => by rw [hend₁ x, hend₀ x])

/-- All-Odd Theorem: every finite simple graph with no positive even-degree vertices
decomposes into `|oddVerts G| / 2` edge-disjoint simple paths (and no cycles). -/
private lemma all_odd_theorem [Fintype V] (G : SimpleGraph V) (heven0 : posEvenVerts G = ∅) :
    ∃ P : List (List V), IsDecomp G P [] ∧
      ∀ x : V, endCount P x = if Odd (deg G x) then 1 else 0 := by
  suffices h : ∀ m : ℕ, ∀ (G : SimpleGraph V),
      G.edgeSet.toFinite.toFinset.card = m → posEvenVerts G = ∅ →
      ∃ P : List (List V), IsDecomp G P [] ∧
        ∀ x : V, endCount P x = if Odd (deg G x) then 1 else 0 by
    exact h G.edgeSet.toFinite.toFinset.card G rfl heven0
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G hm heven0
    by_cases hacyc : IsAcyclicG G
    · exact forest_decomp G hacyc heven0
    · obtain ⟨c, hc⟩ := extract_lcycle_of_not_acyclic hacyc
      let E : Finset (Sym2 V) := (cycleEdges c).toFinset
      have hce_nd : (cycleEdges c).Nodup := cycleEdges_nodup_of_nodup hc.1 hc.2.1
      have hE_sub : E ⊆ G.edgeSet.toFinite.toFinset := fun e he =>
        (Set.Finite.mem_toFinset _).mpr (hc.2.2 e (List.mem_toFinset.mp he))
      let G₀ : SimpleGraph V := G.deleteEdges (E : Set (Sym2 V))
      have hE_pos : 0 < E.card := by
        rw [List.toFinset_card_of_nodup hce_nd]
        cases c with
        | nil => exact absurd hc.1 (by simp)
        | cons a t =>
          cases t with
          | nil => exact absurd hc.1 (by simp)
          | cons b r => simp [cycleEdges, pathEdges]
      have hcard_lt : G₀.edgeSet.toFinite.toFinset.card < m := by
        have := deleteEdges_card_add G E hE_sub; omega
      have hdeg₀ : ∀ x : V, deg G₀ x + incCount (cycleEdges c) x = deg G x := fun x => by
        rw [← incCount_eq_card_filter_toFinset (cycleEdges c) hce_nd x]
        exact deleteEdges_deg_add G E hE_sub x
      have heven₀ : posEvenVerts G₀ = ∅ := by
        ext x
        simp only [posEvenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        intro hpos heven
        have hinc_even := even_incCount_cycleEdges hc.1 hc.2.1 x
        have hdx := hdeg₀ x
        have hG_even : Even (deg G x) := by rw [← hdx]; exact heven.add hinc_even
        have hG_pos : 0 < deg G x := by omega
        have hmem : x ∈ posEvenVerts G := by simp [posEvenVerts, hG_pos, hG_even]
        rw [heven0] at hmem
        exact Finset.notMem_empty x hmem
      have hodd_iff : ∀ x : V, Odd (deg G₀ x) ↔ Odd (deg G x) := by
        intro x
        have hdx := hdeg₀ x
        rcases even_incCount_cycleEdges hc.1 hc.2.1 x with ⟨k, hk⟩
        constructor <;> rintro ⟨m', hm'⟩
        · exact ⟨m' + k, by omega⟩
        · exact ⟨m' - k, by omega⟩
      obtain ⟨P₀, hD₀, hend₀⟩ := ih G₀.edgeSet.toFinite.toFinset.card hcard_lt G₀ rfl heven₀
      exact absorb_cycle_all_odd heven0 hc hD₀ (fun x => by simp only [hend₀ x, hodd_iff x])

end AllOddTheorem

/- Section 6: Main Lovasz (1968) Theorem and OMA.solution Bridge -/
section MainLovaszTheorem

open scoped Classical

variable {V : Type}

/-- Strong form of Lovasz's 1968 Theorem: every finite simple graph `G` decomposes into
paths `P` and cycles `C` with `2 * (P.length + C.length) ≤ |activeVerts G|`. -/
private lemma lovasz_strong [Fintype V] (G : SimpleGraph V) :
    ∃ P C : List (List V), IsDecomp G P C ∧
      2 * (P.length + C.length) ≤ (activeVerts G).card := by
  let M : ℕ := Fintype.card (Sym2 V) + 1
  let measure : SimpleGraph V → ℕ := fun H =>
    (posEvenVerts H).card * M + H.edgeSet.toFinite.toFinset.card
  suffices h : ∀ k : ℕ, ∀ (G : SimpleGraph V), measure G = k →
      ∃ P C : List (List V), IsDecomp G P C ∧
        2 * (P.length + C.length) ≤ (activeVerts G).card by
    exact h (measure G) G rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro G hk
    by_cases heven0 : posEvenVerts G = ∅
    · obtain ⟨P, hD, hend⟩ := all_odd_theorem G heven0
      refine ⟨P, [], hD, ?_⟩
      have hP2 : ∀ p ∈ P, 2 ≤ p.length := fun p hp => (hD.1 p hp).1
      have hsum := sum_endCount_eq_twice_length P hP2
      have hcard_odd : ∑ x : V, endCount P x = (oddVerts G).card := by
        calc
          ∑ x : V, endCount P x = ∑ x : V, if Odd (deg G x) then 1 else 0 :=
            Finset.sum_congr rfl (fun x _ => hend x)
          _ = (oddVerts G).card := by rw [oddVerts, Finset.card_filter]
      have hact := activeVerts_card_eq G
      simp only [heven0, Finset.card_empty, add_zero] at hact
      simp only [List.length_nil, add_zero]
      omega
    · obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr heven0
      have hw₀_pos : 0 < deg G w₀ := (Finset.mem_filter.mp hw₀).2.1
      obtain ⟨v, hv_adj⟩ := (deg_pos_iff_exists_adj G w₀).mp hw₀_pos
      have hv_adj_w0 : G.Adj v w₀ := hv_adj.symm
      let S : Finset V := Finset.univ.filter (fun w => G.Adj v w ∧ w ∈ posEvenVerts G)
      have hw₀_S : w₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hv_adj_w0, hw₀⟩
      have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨w₀, hw₀_S⟩
      have hS_sub_even : S ⊆ posEvenVerts G := fun w hw => (Finset.mem_filter.mp hw).2.2
      have hS_adj : ∀ w ∈ S, G.Adj v w := fun w hw => (Finset.mem_filter.mp hw).2.1
      let E : Finset (Sym2 V) := S.image (fun w => s(v, w))
      have hE_card : E.card = S.card :=
        Finset.card_image_of_injective S (sym2_mk_left_injective v)
      have hE_sub : E ⊆ G.edgeSet.toFinite.toFinset := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
        exact (Set.Finite.mem_toFinset _).mpr (hS_adj w hw)
      let G' : SimpleGraph V := G.deleteEdges (E : Set (Sym2 V))
      have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
      have hS_not_adj : ∀ w ∈ S, ¬ G'.Adj v w := fun w hw => by
        simp only [G', SimpleGraph.deleteEdges_adj, Finset.mem_coe, E, not_and, not_not]
        intro _; exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
      have hdeg_S : ∀ w ∈ S, deg G' w + 1 = deg G w := by
        intro w hw
        have hfilt : E.filter (fun e => w ∈ e) = {s(v, w)} := by
          ext e
          simp only [E, Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨u, hu, rfl⟩, hwu⟩
            rw [Sym2.mem_iff] at hwu
            rcases hwu with rfl | rfl
            · exact absurd rfl (hS_adj w hw).ne
            · rfl
          · rintro rfl
            exact ⟨⟨w, hw, rfl⟩, Sym2.mem_mk_right v w⟩
        have h := deleteEdges_deg_add G E hE_sub w
        rw [hfilt, Finset.card_singleton] at h
        exact h
      have hdeg_other : ∀ x : V, x ≠ v → x ∉ S → deg G' x = deg G x := by
        intro x hxv hxS
        have hfilt : E.filter (fun e => x ∈ e) = ∅ := by
          ext e
          simp only [E, Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false,
            not_and]
          rintro ⟨u, hu, rfl⟩ hxu
          rw [Sym2.mem_iff] at hxu
          rcases hxu with rfl | rfl
          · exact hxv rfl
          · exact hxS hu
        have h := deleteEdges_deg_add G E hE_sub x
        rw [hfilt, Finset.card_empty, add_zero] at h
        exact h
      have hG'_even_sub : posEvenVerts G' ⊆ insert v (posEvenVerts G \ S) := by
        intro x hx
        by_cases hxv : x = v
        · rw [hxv]; exact Finset.mem_insert_self v _
        · apply Finset.mem_insert_of_mem
          rw [Finset.mem_sdiff]
          by_cases hxS : x ∈ S
          · exfalso
            have hx_even_G : Even (deg G x) := (Finset.mem_filter.mp (hS_sub_even hxS)).2.2
            have hx_even_G' : Even (deg G' x) := (Finset.mem_filter.mp hx).2.2
            have hdx := hdeg_S x hxS
            rcases hx_even_G with ⟨a, ha⟩
            rcases hx_even_G' with ⟨b, hb⟩
            omega
          · have hdx := hdeg_other x hxv hxS
            have hx' := (Finset.mem_filter.mp hx).2
            rw [hdx] at hx'
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx'⟩, hxS⟩
      have heven_le : (posEvenVerts G').card ≤ (posEvenVerts G).card := by
        have h1 : (posEvenVerts G').card ≤ (insert v (posEvenVerts G \ S)).card :=
          Finset.card_le_card hG'_even_sub
        have h2 : (insert v (posEvenVerts G \ S)).card ≤ (posEvenVerts G \ S).card + 1 :=
          Finset.card_insert_le _ _
        have h3 : (posEvenVerts G \ S).card + S.card = (posEvenVerts G).card :=
          Finset.card_sdiff_add_card_eq_card hS_sub_even
        omega
      have hedges_lt : G'.edgeSet.toFinite.toFinset.card < G.edgeSet.toFinite.toFinset.card := by
        have h := deleteEdges_card_add G E hE_sub
        omega
      have hedges_le_M : G'.edgeSet.toFinite.toFinset.card < M := by
        have : G'.edgeSet.toFinite.toFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
        omega
      have hmeas_lt : measure G' < k := by
        rw [← hk]
        dsimp only [measure]
        rcases Nat.lt_or_eq_of_le heven_le with hlt | heq
        · have hmul : (posEvenVerts G').card * M + M ≤ (posEvenVerts G).card * M := by
            have : ((posEvenVerts G').card + 1) * M ≤ (posEvenVerts G).card * M :=
              Nat.mul_le_mul_right M hlt
            linarith
          omega
        · rw [heq]; omega
      obtain ⟨P', C', hD', hbound'⟩ := ih (measure G') hmeas_lt G' rfl
      have hend_adj : ∀ x : V, G.Adj v x → 1 ≤ endCount P' x := by
        intro x hx
        apply endCount_pos_of_odd_deg hD'
        by_cases hxS : x ∈ S
        · have hx_pos : 0 < deg G x := (Finset.mem_filter.mp (hS_sub_even hxS)).2.1
          have hx_even : Even (deg G x) := (Finset.mem_filter.mp (hS_sub_even hxS)).2.2
          have hdx := hdeg_S x hxS
          rcases hx_even with ⟨a, ha⟩
          exact ⟨a - 1, by omega⟩
        · have hxv : x ≠ v := hx.ne.symm
          rw [hdeg_other x hxv hxS]
          have hpos : 0 < deg G x := (deg_pos_iff_exists_adj G x).mpr ⟨v, hx.symm⟩
          rcases Nat.even_or_odd (deg G x) with he | ho
          · exfalso
            exact hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx,
              Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos, he⟩⟩)
          · exact ho
      obtain ⟨P, C, hD, hlen⟩ := star_fan_absorb hD' hle hS_adj hS_not_adj
        (deleteEdges_edgeFinset_val_add G E hE_sub) hend_adj
      have hact_le : (activeVerts G').card ≤ (activeVerts G).card :=
        Finset.card_le_card (activeVerts_mono hle)
      refine ⟨P, C, hD, by omega⟩

end MainLovaszTheorem

end GallaiLovaszR2H2R1H1

/-- Lovasz's 1968 Path-and-Cycle Decomposition Theorem: every finite connected simple graph
on `n` vertices decomposes into paths and cycles of total count at most `(n + 1) / 2`
(in fact at most `n / 2`). -/
theorem OMA.solution : OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H2_R1.H1 := by
  intro X _ J _
  classical
  obtain ⟨P, C, hD, hbound⟩ := GallaiLovaszR2H2R1H1.lovasz_strong J
  have hcard : (GallaiLovaszR2H2R1H1.activeVerts J).card ≤ Fintype.card X := Finset.card_le_univ _
  exact GallaiLovaszR2H2R1H1.bridge_decomp J P C hD (by omega)
