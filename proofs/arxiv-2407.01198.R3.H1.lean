import OMAReductions.R_arxiv_2407_01198_R3

-- Credit: @GusEllerm
/-!
# Proof of `arxiv-2407.01198.R3.H1` (Zero-sum cycles for `2 ≤ |A| ≤ 3` at `δ(G) ≥ |A| + 1`)

Adapted from `lflowers01/cycles-weight-divisible-by-k` (Copyright 2026 Lucas Daniel Flowers,
Copyright 2026 The Formal Conjectures Authors), licensed under the Apache License, Version 2.0
(http://www.apache.org/licenses/LICENSE-2.0).

Original repository: https://github.com/lflowers01/cycles-weight-divisible-by-k
Modules integrated verbatim (with Lean v4.36 module/public headers removed for single-file
compilation under Lean v4.33.1 and a prime-order cyclic group bridge `A ≃+ ZMod |A|`):
`CyclesMod3.Foundations`, `CyclesMod3.WalkCycleAlgebra`, `CyclesMod3.ConnectedDeficitK3`,
`CyclesMod3.PendantTailK3`, `CyclesMod3.CoreClosureK3`, `CyclesMod3.StalledC2LargeK3`,
`CyclesMod3.CycleMod3MinDeg4`.
-/


/-! ### Module: CyclesMod3.Foundations -/



/-!
# Foundational Definitions, Reductions, and Sharpness for Weighted Cycles Modulo `k`

Shared Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) foundations for `Arxiv/2407.01198`
(*Cycles of weight divisible by `k`*, Ajit A. Diwan):

1. `cycleWeight`: verbatim definition matching upstream `Arxiv.«2407.01198».cycleWeight`.
2. `cycleWeightGroup` and `dvd_cycleWeight_iff_cycleWeightGroup_zmod_eq_zero`: general
   `AddCommGroup` formulation and exact `ZMod k` equivalence.
3. `map_cycleWeight`, `isCycle_map_iff_of_injective`, and `exists_connected_fin_reduction`:
   walk/cycle transport along graph homomorphisms/embeddings and universe-polymorphic reduction
   from `{V : Type*} [Fintype V]` (without `[DecidableEq V]`) to a connected `SimpleGraph (Fin n)`.
4. `absorbedEdgeWeight` and `odd_dvd_cycleWeight_iff_sum_absorbedEdgeWeight_eq_zero`: vertex-weight
   absorption into pure `ZMod k` edge weights for all odd `k` (in particular `k = 3`).
5. `sharpnessGraph` (`K_{k-1} ∨ K_{1, m}` of order `k + m`) and `completeGraph (Fin (k + 1))`:
   kernel-checked counterexamples at minimum degree `k` for every `k ≥ 2` and arbitrarily large
   order.
6. *Provenance:* `cycleWeight` is copied verbatim from `google-deepmind/formal-conjectures`
   (`e9d6584f46a23a9b04d3a5ad09071b6b5cc9f322`); `map_cycleWeightGroup` adapts `@minimumnz`'s
   `map_cycleWeight` (`lefttosolve2/open-math-agents`, `b2932978eb761a65453e8e626dc4d79e4d92a58e`),
   while `exists_connected_fin_reduction` re-implements the connected `Fin n` reduction via
   `SimpleGraph.ConnectedComponent` without `[DecidableEq V]`; odd-`k` edge absorption and
   `sharpnessGraph` are independently implemented following Diwan (`arXiv:2407.01198v1`).
-/


namespace S1Graphs

open SimpleGraph

/-! ## 1. Verbatim `cycleWeight` and Abelian-Group Generalization -/

/-- The weight of a closed walk `c` in a graph with vertex weights `wv` and edge weights `we`:
the sum of `wv` over `c.support.tail` plus the sum of `we` over `c.edges` (counting list
occurrences; under `c.IsCycle`, each cycle vertex and undirected cycle edge is counted once).
Copied verbatim from `FormalConjectures/Arxiv/2407.01198/CyclesOfWeightDivisibleByK.lean`
(`Arxiv.«2407.01198».cycleWeight`). -/
def cycleWeight {V : Type*} {G : SimpleGraph V} {v : V} (wv : V → ℤ) (we : Sym2 V → ℤ)
    (c : G.Walk v v) : ℤ :=
  (c.support.tail.map wv).sum + (c.edges.map we).sum

/-- General abelian-group version of `cycleWeight` over any `[AddCommGroup A]`. -/
def cycleWeightGroup {V : Type*} {A : Type*} [AddCommGroup A] {G : SimpleGraph V} {v : V}
    (wv : V → A) (we : Sym2 V → A) (c : G.Walk v v) : A :=
  (c.support.tail.map wv).sum + (c.edges.map we).sum

@[simp]
theorem cycleWeightGroup_int_eq_cycleWeight {V : Type*} {G : SimpleGraph V} {v : V}
    (wv : V → ℤ) (we : Sym2 V → ℤ) (c : G.Walk v v) :
    cycleWeightGroup wv we c = cycleWeight wv we c :=
  rfl

theorem map_addMonoidHom_cycleWeightGroup {V A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {G : SimpleGraph V} {v : V} (φ : A →+ B) (wv : V → A) (we : Sym2 V → A)
    (c : G.Walk v v) :
    φ (cycleWeightGroup wv we c) = cycleWeightGroup (φ ∘ wv) (φ ∘ we) c := by
  simp [cycleWeightGroup, map_list_sum, List.map_map]

@[simp]
theorem cast_cycleWeight_eq_cycleWeightGroup {V : Type*} {G : SimpleGraph V} {v : V}
    (k : ℕ) (wv : V → ℤ) (we : Sym2 V → ℤ) (c : G.Walk v v) :
    (cycleWeight wv we c : ZMod k) =
      cycleWeightGroup (fun x => (wv x : ZMod k)) (fun e => (we e : ZMod k)) c := by
  simpa [Function.comp_def] using
    map_addMonoidHom_cycleWeightGroup (Int.castAddHom (ZMod k)) wv we c

/-- Exact equivalence between integer divisibility `(k : ℤ) ∣ cycleWeight wv we c` and vanishing of
`cycleWeightGroup` in `ZMod k`. -/
theorem dvd_cycleWeight_iff_cycleWeightGroup_zmod_eq_zero {V : Type*} {G : SimpleGraph V} {v : V}
    (k : ℕ) (wv : V → ℤ) (we : Sym2 V → ℤ) (c : G.Walk v v) :
    (k : ℤ) ∣ cycleWeight wv we c ↔
      cycleWeightGroup (fun x => (wv x : ZMod k)) (fun e => (we e : ZMod k)) c = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, cast_cycleWeight_eq_cycleWeightGroup]

/-! ## 2. Walk/Cycle Embedding Transport and Connected `Fin n` Reduction -/

@[simp]
theorem map_cycleWeightGroup {V V' A : Type*} [AddCommGroup A]
    {G : SimpleGraph V} {G' : SimpleGraph V'} (f : G →g G') {v : V}
    (wv : V' → A) (we : Sym2 V' → A) (c : G.Walk v v) :
    cycleWeightGroup wv we (c.map f) =
      cycleWeightGroup (wv ∘ f) (we ∘ Sym2.map f) c := by
  simp [cycleWeightGroup, Walk.support_map, ← List.map_tail, Walk.edges_map, List.map_map]

@[simp]
theorem map_cycleWeight {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : G →g G') {v : V} (wv : V' → ℤ) (we : Sym2 V' → ℤ) (c : G.Walk v v) :
    cycleWeight wv we (c.map f) =
      cycleWeight (wv ∘ f) (we ∘ Sym2.map f) c :=
  map_cycleWeightGroup f wv we c

theorem isCycle_map_iff_of_injective {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {f : G →g G'} (hinj : Function.Injective f) {v : V} {c : G.Walk v v} :
    (c.map f).IsCycle ↔ c.IsCycle :=
  Walk.isCycle_map_iff_of_injective hinj

/-- Any finite simple graph `{V : Type*} [Fintype V]` with `1 ≤ G.minDegree` (without assuming
`[DecidableEq V]`) contains an induced connected component isomorphic to a connected
`G₂ : SimpleGraph (Fin n)` with `G.minDegree ≤ G₂.minDegree`. -/
theorem exists_connected_fin_reduction {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : 1 ≤ G.minDegree) :
    ∃ (n : ℕ) (G₂ : SimpleGraph (Fin n)) (inst : DecidableRel G₂.Adj) (_ : G₂ ↪g G),
      G₂.Connected ∧ G.minDegree ≤ @SimpleGraph.minDegree (Fin n) G₂ _ inst := by
  have hne : Nonempty V := by
    by_contra! h
    have hzero : G.minDegree = 0 := G.minDegree_of_subsingleton
    omega
  obtain ⟨v₀⟩ := hne
  let C : G.ConnectedComponent := G.connectedComponentMk v₀
  let s : Set V := C.supp
  let _ : DecidablePred (· ∈ s) := Classical.decPred _
  let _ : DecidableEq s := Classical.decEq s
  let H : SimpleGraph s := G.induce s
  have _ : Nonempty s := C.nonempty_supp.to_subtype
  have hdeg_s : ∀ u : s, H.degree u = G.degree u.1 := by
    intro u
    exact G.degree_induce_of_neighborSet_subset (fun _ hw => C.mem_supp_of_adj_mem_supp u.2 hw)
  have hmin_H : G.minDegree ≤ H.minDegree := by
    refine H.le_minDegree_of_forall_le_degree G.minDegree (fun u => ?_)
    rw [hdeg_s u]
    exact G.minDegree_le_degree u.1
  let n : ℕ := Fintype.card s
  let e : Fin n ≃ s := (Fintype.equivFin s).symm
  let G₂ : SimpleGraph (Fin n) := H.comap e
  let iso : G₂ ≃g H := Iso.comap e H
  let emb : G₂ ↪g G := (Embedding.induce s).comp iso.toEmbedding
  refine ⟨n, G₂, inferInstance, emb, ?_, ?_⟩
  · exact iso.connected_iff.mpr C.connected_toSimpleGraph
  · rw [iso.minDegree_eq]
    exact hmin_H

/-- Direct reduction of cycle-weight divisibility from arbitrary universe-polymorphic finite graphs
`{V : Type*} [Fintype V]` (without `[DecidableEq V]`) to connected graphs on `Fin n`. -/
theorem exists_cycle_weight_dvd_of_connected_fin {k d : ℕ} (hd : 1 ≤ d)
    (hfin : ∀ (n : ℕ) (G₂ : SimpleGraph (Fin n)) [DecidableRel G₂.Adj],
      G₂.Connected → d ≤ G₂.minDegree →
      ∀ (wv : Fin n → ℤ) (we : Sym2 (Fin n) → ℤ),
        ∃ (v : Fin n) (c : G₂.Walk v v), c.IsCycle ∧ (k : ℤ) ∣ cycleWeight wv we c)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : d ≤ G.minDegree) (wv : V → ℤ) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (k : ℤ) ∣ cycleWeight wv we c := by
  obtain ⟨n, G₂, inst, f, hconn, hmin⟩ := exists_connected_fin_reduction G (le_trans hd hG)
  let _ := inst
  obtain ⟨v₀, c₀, hc₀, hdvd⟩ :=
    hfin n G₂ hconn (le_trans hG hmin) (wv ∘ f) (we ∘ Sym2.map f)
  refine ⟨f v₀, c₀.map f.toHom, (isCycle_map_iff_of_injective f.injective).mpr hc₀, ?_⟩
  simpa [map_cycleWeight] using hdvd

/-! ## 3. Odd-`k` Vertex-Weight Absorption into Pure Edge Weights -/

private lemma list_sum_map_add {α M : Type*} [AddCommMonoid M] (l : List α)
    (f g : α → M) : (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ac_rfl

private lemma list_sum_map_mul {α R : Type*} [Semiring R] (l : List α) (r : R) (f : α → R) :
    (l.map (fun x => r * f x)).sum = r * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, mul_add]

/-- Along any closed walk, summing a vertex function over dart sources equals summing over
`support.tail`. -/
theorem sum_darts_fst_eq_sum_support_tail {V A : Type*} [AddCommGroup A]
    {G : SimpleGraph V} {v : V} (f : V → A) (c : G.Walk v v) :
    (c.darts.map (fun d => f d.fst)).sum = (c.support.tail.map f).sum := by
  have h1 := congrArg (fun l : List V => (l.map f).sum) (Walk.map_fst_darts_append c)
  have h2 := congrArg (fun l : List V => (l.map f).sum) (Walk.cons_tail_support c)
  simp only [List.map_append, List.sum_append, List.map_map, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero] at h1 h2
  have h3 : (c.darts.map (f ∘ fun d => d.fst)).sum + f v = (c.support.tail.map f).sum + f v := by
    rw [h1, ← h2, add_comm]
  exact add_right_cancel h3

/-- Along any closed walk, summing `f u + f w` over edges `s(u, w) ∈ c.edges` equals twice the sum
of `f` over `c.support.tail`. -/
theorem sum_edges_endpoint_add_eq_two_nsmul {V A : Type*} [AddCommGroup A]
    {G : SimpleGraph V} {v : V} (f : V → A) (c : G.Walk v v) :
    (c.edges.map (Sym2.lift ⟨fun u w => f u + f w, fun u w => add_comm (f u) (f w)⟩)).sum =
      (c.support.tail.map f).sum + (c.support.tail.map f).sum := by
  rw [Walk.edges_eq_map_darts, List.map_map]
  have hfun :
      (Sym2.lift ⟨fun u w => f u + f w, fun u w => add_comm (f u) (f w)⟩ ∘ Dart.edge) =
        (fun d : G.Dart => f d.fst + f d.snd) := by
    funext d
    rfl
  rw [hfun, list_sum_map_add, sum_darts_fst_eq_sum_support_tail]
  congr 1
  rw [← Walk.map_snd_darts, List.map_map]
  rfl

/-- Twice the integer `cycleWeight` of any closed walk is a pure edge-weight sum. -/
theorem two_mul_cycleWeight {V : Type*} {G : SimpleGraph V} {v : V}
    (wv : V → ℤ) (we : Sym2 V → ℤ) (c : G.Walk v v) :
    2 * cycleWeight wv we c =
      (c.edges.map (fun e => 2 * we e +
        Sym2.lift ⟨fun x y => wv x + wv y, fun x y => add_comm (wv x) (wv y)⟩ e)).sum := by
  rw [list_sum_map_add, list_sum_map_mul, sum_edges_endpoint_add_eq_two_nsmul]
  unfold cycleWeight
  omega

/-- Pure `ZMod k` edge weights absorbing vertex weights via `(k + 1) / 2 ≡ 2⁻¹ (mod k)` for odd `k`.
Uses `Sym2.lift` for orientation-independent undirected edge weights. -/
def absorbedEdgeWeight (k : ℕ) {V : Type*} (wv : V → ℤ) (we : Sym2 V → ℤ) : Sym2 V → ZMod k :=
  Sym2.lift ⟨fun u v =>
    (we s(u, v) : ZMod k) + ((k + 1) / 2 : ℕ) * ((wv u : ZMod k) + (wv v : ZMod k)),
    fun u v => by
      dsimp only
      rw [Sym2.eq_swap, add_comm (wv u : ZMod k)]⟩

/-- For odd `k`, the pure edge-weight sum of `absorbedEdgeWeight k wv we` along any closed walk
equals `(cycleWeight wv we c : ZMod k)`. -/
theorem sum_absorbedEdgeWeight_eq_cast_cycleWeight {k : ℕ} (hk : Odd k)
    {V : Type*} {G : SimpleGraph V} {v : V}
    (wv : V → ℤ) (we : Sym2 V → ℤ) (c : G.Walk v v) :
    (c.edges.map (absorbedEdgeWeight k wv we)).sum = (cycleWeight wv we c : ZMod k) := by
  let ep : Sym2 V → ZMod k :=
    Sym2.lift ⟨fun u w => (wv u : ZMod k) + (wv w : ZMod k), fun u w => add_comm _ _⟩
  have hdecomp : absorbedEdgeWeight k wv we =
      fun e => (we e : ZMod k) + ((k + 1) / 2 : ℕ) * ep e := by
    funext e
    induction e using Sym2.ind with
    | _ u w => rfl
  rw [hdecomp, list_sum_map_add, list_sum_map_mul]
  have hep : (c.edges.map ep).sum =
      2 * (c.support.tail.map (fun u => (wv u : ZMod k))).sum := by
    rw [sum_edges_endpoint_add_eq_two_nsmul, two_mul]
  rw [hep, ← mul_assoc]
  have hnat : ((k + 1) / 2) * 2 = k + 1 := by
    obtain ⟨m, rfl⟩ := hk
    omega
  have hinv : (((k + 1) / 2 : ℕ) : ZMod k) * 2 = 1 := by
    have hcast : ((((k + 1) / 2) * 2 : ℕ) : ZMod k) = ((k + 1 : ℕ) : ZMod k) :=
      congrArg Nat.cast hnat
    push_cast at hcast
    simpa [ZMod.natCast_self] using hcast
  rw [hinv, one_mul, cast_cycleWeight_eq_cycleWeightGroup, cycleWeightGroup, add_comm]

/-- **Odd-`k` vertex-weight absorption theorem:** for odd `k`, every simple cycle `c` has
`(k : ℤ) ∣ cycleWeight wv we c` if and only if `(c.edges.map (absorbedEdgeWeight k wv we)).sum = 0`
in `ZMod k`. -/
theorem odd_dvd_cycleWeight_iff_sum_absorbedEdgeWeight_eq_zero {k : ℕ} (hk : Odd k)
    {V : Type*} {G : SimpleGraph V} {v : V}
    (wv : V → ℤ) (we : Sym2 V → ℤ) {c : G.Walk v v} (_hc : c.IsCycle) :
    (k : ℤ) ∣ cycleWeight wv we c ↔ (c.edges.map (absorbedEdgeWeight k wv we)).sum = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← sum_absorbedEdgeWeight_eq_cast_cycleWeight hk]

/-- Specialization of vertex-weight absorption to `k = 3`. -/
theorem three_dvd_cycleWeight_iff_sum_absorbedEdgeWeight_eq_zero
    {V : Type*} {G : SimpleGraph V} {v : V}
    (wv : V → ℤ) (we : Sym2 V → ℤ) {c : G.Walk v v} (hc : c.IsCycle) :
    (3 : ℤ) ∣ cycleWeight wv we c ↔ (c.edges.map (absorbedEdgeWeight 3 wv we)).sum = 0 :=
  odd_dvd_cycleWeight_iff_sum_absorbedEdgeWeight_eq_zero ⟨1, rfl⟩ wv we hc

/-! ## 4. Sharpness at Minimum Degree `k`: `K_{k-1} ∨ K_{1, m}` and `completeGraph (Fin (k + 1))` -/

/-- The graph join `K_{k-1} ∨ K_{1, m}` on `Fin (k + m)`:
- vertices `0, ..., k - 2` form the `K_{k-1}` clique (universal to the rest of the graph),
- vertex `k - 1` is the center of the star `K_{1, m}` (also universal),
- vertices `k, ..., k + m - 1` are the `m` independent leaves of `K_{1, m}`, each of degree `k`.
When `m = 1`, `sharpnessGraph k 1 = completeGraph (Fin (k + 1))`. -/
def sharpnessGraph (k m : ℕ) : SimpleGraph (Fin (k + m)) where
  Adj u v := u ≠ v ∧ (u.val < k ∨ v.val < k)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp]
theorem sharpnessGraph_adj {k m : ℕ} {u v : Fin (k + m)} :
    (sharpnessGraph k m).Adj u v ↔ u ≠ v ∧ (u.val < k ∨ v.val < k) :=
  Iff.rfl

instance instDecidableRelSharpnessGraph (k m : ℕ) : DecidableRel (sharpnessGraph k m).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ (u.val < k ∨ v.val < k)))

/-- At `m = 1`, `K_{k-1} ∨ K_{1, 1}` is literally `completeGraph (Fin (k + 1))`. -/
theorem sharpnessGraph_one_eq_completeGraph (k : ℕ) :
    sharpnessGraph k 1 = completeGraph (Fin (k + 1)) := by
  ext u v
  simp only [sharpnessGraph_adj, top_adj]
  refine ⟨fun h => h.1, fun hne => ⟨hne, ?_⟩⟩
  have hu : u.val < k + 1 := u.isLt
  have hv : v.val < k + 1 := v.isLt
  have hval : u.val ≠ v.val := fun heq => hne (Fin.ext heq)
  omega

theorem sharpnessGraph_connected {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    (sharpnessGraph k m).Connected := by
  have hk0 : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) hk
  have _ : 0 < m := hm
  let h₀ : Fin (k + m) := ⟨0, by omega⟩
  refine (sharpnessGraph k m).connected_iff_exists_forall_reachable.mpr ⟨h₀, fun w => ?_⟩
  by_cases hw : h₀ = w
  · subst hw
    exact Reachable.rfl
  · exact Adj.reachable ⟨hw, Or.inl hk0⟩

theorem sharpnessGraph_degree_of_lt {k m : ℕ} {v : Fin (k + m)} (hv : v.val < k) :
    (sharpnessGraph k m).degree v = k + m - 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (sharpnessGraph k m).neighborFinset v = Finset.univ.erase v := by
    ext w
    rw [mem_neighborFinset, sharpnessGraph_adj, Finset.mem_erase]
    simp only [Finset.mem_univ, and_true]
    exact ⟨fun h => h.1.symm, fun h => ⟨Ne.symm h, Or.inl hv⟩⟩
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

theorem sharpnessGraph_degree_of_ge {k m : ℕ} {v : Fin (k + m)} (hv : k ≤ v.val) :
    (sharpnessGraph k m).degree v = k := by
  rw [← card_neighborFinset_eq_degree]
  let emb : Fin k ↪ Fin (k + m) := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
  have hset : (sharpnessGraph k m).neighborFinset v = Finset.univ.map emb := by
    ext w
    rw [mem_neighborFinset, sharpnessGraph_adj, Finset.mem_map]
    simp only [Finset.mem_univ, true_and, emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, hlt | hlt⟩
      · omega
      · exact ⟨⟨w.val, hlt⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      have hi : i.val < k := i.isLt
      refine ⟨fun hvw => ?_, Or.inr hi⟩
      have : v.val = i.val := congrArg Fin.val hvw
      omega
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem sharpnessGraph_minDegree {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    (sharpnessGraph k m).minDegree = k := by
  have _ : 2 ≤ k := hk
  have hne : Nonempty (Fin (k + m)) := ⟨⟨0, by omega⟩⟩
  apply le_antisymm
  · let leaf : Fin (k + m) := ⟨k, by omega⟩
    calc (sharpnessGraph k m).minDegree
        ≤ (sharpnessGraph k m).degree leaf := (sharpnessGraph k m).minDegree_le_degree leaf
      _ = k := sharpnessGraph_degree_of_ge (v := leaf) (le_refl k)
  · refine (sharpnessGraph k m).le_minDegree_of_forall_le_degree k (fun v => ?_)
    by_cases hv : v.val < k
    · rw [sharpnessGraph_degree_of_lt hv]
      omega
    · rw [sharpnessGraph_degree_of_ge (Nat.le_of_not_lt hv)]

/-- Vertex weights on `sharpnessGraph k m`: `1` on the `K_{k-1}` clique (`val < k - 1`) and `0`
on the star `K_{1, m}` (`val ≥ k - 1`). -/
def sharpnessVertexWeight (k m : ℕ) (v : Fin (k + m)) : ℤ :=
  if v.val < k - 1 then 1 else 0

/-- Edge weights on `sharpnessGraph k m`: identically `0`. -/
def sharpnessEdgeWeight (k m : ℕ) (_ : Sym2 (Fin (k + m))) : ℤ := 0

private lemma list_sum_ite_one_zero {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] :
    (l.map (fun x => if p x then (1 : ℤ) else 0)).sum =
      ((l.filter (fun x => decide (p x))).length : ℤ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases ha : p a <;> simp [ha, ih, add_comm]

private lemma mem_tail_support_of_mem_support_of_ne_nil {V : Type*} {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} (hne : c ≠ Walk.nil) {u : V} (hu : u ∈ c.support) :
    u ∈ c.support.tail := by
  cases c with
  | nil => exact (hne rfl).elim
  | cons h p =>
    simp only [Walk.support_cons, List.tail_cons, List.mem_cons] at hu ⊢
    rcases hu with rfl | hu
    · exact p.end_mem_support
    · exact hu

/-- Every simple cycle in `sharpnessGraph k m` visits at least one vertex of `K_{k-1}`
(since the complement `K_{1, m}` is a star, hence acyclic). -/
theorem exists_mem_tail_lt_pred_of_isCycle_sharpnessGraph {k m : ℕ} (hk : 2 ≤ k)
    {v : Fin (k + m)} {c : (sharpnessGraph k m).Walk v v} (hc : c.IsCycle) :
    ∃ u ∈ c.support.tail, u.val < k - 1 := by
  have _ : 2 ≤ k := hk
  by_contra! hall
  have hsupp : ∀ u ∈ c.support, k - 1 ≤ u.val := fun u hu =>
    hall u (mem_tail_support_of_mem_support_of_ne_nil hc.ne_nil hu)
  have hlen : 3 ≤ c.length := hc.three_le_length
  let v0 := c.getVert 0
  let v1 := c.getVert 1
  let v2 := c.getVert 2
  let v3 := c.getVert 3
  have hv0 : k - 1 ≤ v0.val := hsupp v0 (c.getVert_mem_support 0)
  have hv1 : k - 1 ≤ v1.val := hsupp v1 (c.getVert_mem_support 1)
  have hv2 : k - 1 ≤ v2.val := hsupp v2 (c.getVert_mem_support 2)
  have hv3 : k - 1 ≤ v3.val := hsupp v3 (c.getVert_mem_support 3)
  have h01 : (sharpnessGraph k m).Adj v0 v1 := c.adj_getVert_succ (by omega)
  have h12 : (sharpnessGraph k m).Adj v1 v2 := c.adj_getVert_succ (by omega)
  have h23 : (sharpnessGraph k m).Adj v2 v3 := c.adj_getVert_succ (by omega)
  have hne01 : v0.val ≠ v1.val := fun h => h01.1 (Fin.ext h)
  have hne12 : v1.val ≠ v2.val := fun h => h12.1 (Fin.ext h)
  have hne23 : v2.val ≠ v3.val := fun h => h23.1 (Fin.ext h)
  have hor01 : v0.val < k ∨ v1.val < k := h01.2
  have hor12 : v1.val < k ∨ v2.val < k := h12.2
  have hor23 : v2.val < k ∨ v3.val < k := h23.2
  by_cases h1 : v1.val = k - 1
  · have hv3_eq : v3.val = k - 1 := by omega
    have heq13 : c.getVert 1 = c.getVert 3 := Fin.ext (h1.trans hv3_eq.symm)
    have hinj := hc.getVert_injOn
      (show 1 ∈ {i | 1 ≤ i ∧ i ≤ c.length} by simp; omega)
      (show 3 ∈ {i | 1 ≤ i ∧ i ≤ c.length} by simp; omega)
      heq13
    omega
  · have hv0_eq : v0.val = k - 1 := by omega
    have hv2_eq : v2.val = k - 1 := by omega
    have heq02 : c.getVert 0 = c.getVert 2 := Fin.ext (hv0_eq.trans hv2_eq.symm)
    have hinj := hc.getVert_injOn'
      (show 0 ∈ {i | i ≤ c.length - 1} by simp)
      (show 2 ∈ {i | i ≤ c.length - 1} by simp; omega)
      heq02
    omega

/-- Every simple cycle in `sharpnessGraph k m` has weight strictly between `0` and `k`, hence
not divisible by `k`. -/
theorem sharpnessGraph_no_cycle_weight_dvd {k m : ℕ} (hk : 2 ≤ k)
    {v : Fin (k + m)} {c : (sharpnessGraph k m).Walk v v} (hc : c.IsCycle) :
    ¬ ((k : ℤ) ∣ cycleWeight (sharpnessVertexWeight k m) (sharpnessEdgeWeight k m) c) := by
  let pred : Fin (k + m) → Bool := fun u => decide (u.val < k - 1)
  let filt : List (Fin (k + m)) := c.support.tail.filter pred
  have hw : cycleWeight (sharpnessVertexWeight k m) (sharpnessEdgeWeight k m) c =
      (filt.length : ℤ) := by
    unfold cycleWeight sharpnessVertexWeight sharpnessEdgeWeight
    have he0 : (c.edges.map (fun _ => (0 : ℤ))).sum = 0 := by simp
    rw [he0, add_zero, list_sum_ite_one_zero]
  obtain ⟨u, hu_mem, hu_lt⟩ := exists_mem_tail_lt_pred_of_isCycle_sharpnessGraph hk hc
  have hpos : 1 ≤ filt.length := by
    have hu_filt : u ∈ filt := List.mem_filter.mpr ⟨hu_mem, decide_eq_true hu_lt⟩
    exact List.length_pos_of_mem hu_filt
  have hle : filt.length ≤ k - 1 := by
    let vals : List ℕ := filt.map Fin.val
    have hnodup : vals.Nodup := (hc.support_nodup.filter pred).map Fin.val_injective
    have hsub : vals.toFinset ⊆ Finset.range (k - 1) := by
      intro x hx
      rw [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      rw [List.mem_filter] at hw
      exact Finset.mem_range.mpr (of_decide_eq_true hw.2)
    calc filt.length
        = vals.length := (List.length_map _).symm
      _ = vals.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ (Finset.range (k - 1)).card := Finset.card_le_card hsub
      _ = k - 1 := Finset.card_range (k - 1)
  rw [hw]
  intro hdvd
  have hdvd_nat : k ∣ filt.length := Int.ofNat_dvd.mp hdvd
  have hk_le : k ≤ filt.length := Nat.le_of_dvd (by omega) hdvd_nat
  omega

/-- **Sharpness at minimum order `k + 1` (`completeGraph (Fin (k + 1))`):**
For every `k ≥ 2`, `completeGraph (Fin (k + 1))` is connected, has `minDegree = k`, and admits
integer vertex and edge weights such that no simple cycle has weight divisible by `k`. -/
theorem completeGraph_sharpness {k : ℕ} (hk : 2 ≤ k) :
    (completeGraph (Fin (k + 1))).Connected ∧
    (completeGraph (Fin (k + 1))).minDegree = k ∧
    ∃ (wv : Fin (k + 1) → ℤ) (we : Sym2 (Fin (k + 1)) → ℤ),
      ∀ (v : Fin (k + 1)) (c : (completeGraph (Fin (k + 1))).Walk v v),
        c.IsCycle → ¬ ((k : ℤ) ∣ cycleWeight wv we c) := by
  have hne : Nonempty (Fin (k + 1)) := ⟨⟨0, by omega⟩⟩
  let iso : completeGraph (Fin (k + 1)) ≃g sharpnessGraph k 1 :=
    ⟨Equiv.refl _, by simp [sharpnessGraph_one_eq_completeGraph]⟩
  refine ⟨connected_top, ?_, sharpnessVertexWeight k 1, sharpnessEdgeWeight k 1, ?_⟩
  · simp [minDegree_top]
  · intro v c hc
    have hc' : (c.map iso.toHom).IsCycle :=
      (isCycle_map_iff_of_injective iso.injective).mpr hc
    have hndvd := sharpnessGraph_no_cycle_weight_dvd hk hc'
    rw [map_cycleWeight] at hndvd
    exact hndvd

/-- **Sharpness for the infinite family `K_{k-1} ∨ K_{1, m}` of order `k + m` (`m ≥ 1`):**
For every `k ≥ 2` and `m ≥ 1`, `sharpnessGraph k m` on `Fin (k + m)` is connected, has
`minDegree = k`, and has integer weights with no simple cycle of weight divisible by `k`. -/
theorem sharpnessGraph_family_sharpness {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    Fintype.card (Fin (k + m)) = k + m ∧
    (sharpnessGraph k m).Connected ∧
    (sharpnessGraph k m).minDegree = k ∧
    ∃ (wv : Fin (k + m) → ℤ) (we : Sym2 (Fin (k + m)) → ℤ),
      ∀ (v : Fin (k + m)) (c : (sharpnessGraph k m).Walk v v),
        c.IsCycle → ¬ ((k : ℤ) ∣ cycleWeight wv we c) :=
  ⟨Fintype.card_fin (k + m),
   sharpnessGraph_connected hk hm,
   sharpnessGraph_minDegree hk hm,
   sharpnessVertexWeight k m,
   sharpnessEdgeWeight k m,
   fun _ _ hc => sharpnessGraph_no_cycle_weight_dvd hk hc⟩

/-- **Arbitrarily large sharpness theorem at `minDegree = k`:**
For every `k ≥ 2` and every size threshold `N : ℕ`, there exist `n ≥ N`, a connected simple graph
`G : SimpleGraph (Fin n)` with `G.minDegree = k`, and integer weights `(wv, we)` such that no
simple cycle has weight divisible by `k`. -/
theorem exists_arbitrarily_large_sharpness {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    ∃ (n : ℕ) (_ : N ≤ n) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj)
      (wv : Fin n → ℤ) (we : Sym2 (Fin n) → ℤ),
      G.Connected ∧
      @SimpleGraph.minDegree (Fin n) G _ inst = k ∧
      ∀ (v : Fin n) (c : G.Walk v v), c.IsCycle → ¬ ((k : ℤ) ∣ cycleWeight wv we c) := by
  let m : ℕ := max 1 N
  have hm : 1 ≤ m := le_max_left 1 N
  have hN : N ≤ k + m := by
    have : N ≤ m := le_max_right 1 N
    omega
  exact ⟨k + m, hN, sharpnessGraph k m, inferInstance,
    sharpnessVertexWeight k m, sharpnessEdgeWeight k m,
    sharpnessGraph_connected hk hm,
    sharpnessGraph_minDegree hk hm,
    fun _ _ hc => sharpnessGraph_no_cycle_weight_dvd hk hc⟩

end S1Graphs

/-! ### Module: CyclesMod3.WalkCycleAlgebra -/



/-!
# Walk/Cycle Closure Algebra, Known `k = 2` Base Case, and `K_5` (`k = 3`) Base Witness

Shared path-and-cycle algebraic infrastructure (`Arxiv/2407.01198`):

1. **Simple-path weight & cycle-closure algebra:**
   - `pathWeightGroup` and `edgePathWeight` over any `[AddCommGroup A]` (in particular `ZMod k`).
   - `cons_concat_isCycle_and_weight`: closing a simple `x--y` path `P` through an external vertex
     `v ∉ P.support` yields a simple cycle with exact `cycleWeightGroup` and pure-edge formulas.
   - `two_disjoint_paths_isCycle_and_weight`: concatenating two internally vertex-disjoint simple
     `x--y` paths `P₁, P₂` with `P₁.edges ≠ P₂.edges` yields a simple cycle `(P₁.append P₂.reverse)`
     of pure-edge weight `(P₁.edges.map w).sum + (P₂.edges.map w).sum`.
   - `exists_zero_of_card_eq`: `Fintype` pigeonhole (`S.card = Fintype.card A → 0 ∈ S`) and
     corollaries closing `|A|` pairwise-distinct-weight `x--y` paths through a common vertex or
     internally disjoint cap path `Q`.
2. **Known `k = 2` (`G.minDegree ≥ 3`) base case (`exists_cycle_weight_dvd_two`):**
   - Proved for any `[AddCommGroup A] [Fintype A]` with `Fintype.card A = 2` and specialized to
     `(2 : ℤ) ∣ cycleWeight wv we c` via `K`-free `Finset.exists_max_image U m` deficit induction
     and `exists_cycle_weight_dvd_of_connected_fin`.
   - *Attribution:* Known baseline case (`2 * 2 - 1 = 3`) of Ajit A. Diwan, *Cycles of weight
     divisible by k* (`arXiv:2407.01198v1`, 2024, Theorem 2); also previously formalized in Lean 4
     by `@minimumnz` in `lefttosolve2/open-math-agents` (`reductions/arxiv-2407.01198.R1.lean`).
3. **Kernel-checked `K_5` witness for `k = 3, minDegree = 4`:**
   - `completeGraph_fin5_exists_cycle_weight_dvd_three`: proved via
     `three_dvd_cycleWeight_iff_sum_absorbedEdgeWeight_eq_zero` and a 20-cycle kernel-checked
     (`decide +kernel`, purely kernel-reduced) cover over `ZMod 3` edge weights of `K_5`.
4. **Provenance (adapted vs. independent proof code):**
   - *Adapted from `@minimumnz`* (`lefttosolve2/open-math-agents`,
     `reductions/arxiv-2407.01198.R1.lean` at commit
     `b2932978eb761a65453e8e626dc4d79e4d92a58e`, Apache-2.0): external-vertex cycle closure
     (`cons_concat_isCycle`, `cycleWeightGroup_cons_concat`, `cons_concat_isCycle_and_weight`,
     extended here with `sum_edges_cons_concat`) and Section 2's order-`2` `K`-free
     `Finset.exists_max_image` vertex-deficit induction (`card_two_eq_zero_or_eq_zero`,
     `deficit_induction`, `exists_cycle_cycleWeightGroup_eq_zero_of_card_two`, and
     `exists_cycle_weight_dvd_two`, generalized from `Fin n` to `{V : Type*} [DecidableEq V]` and
     refactored via `exp_two_triad_contradiction`).
   - *Independently implemented here:* pure-edge and two-path concatenation/reversal algebra
     (`edgePathWeight*`, `two_disjoint_paths_isCycle_and_weight`,
     `cycleWeightGroup_append_reverse`, using standard walk-splitting and endpoint-subtraction
     identities independently of `open-math-agents` PR `#188331`), `Fintype` pigeonhole closure
     lemmas (`exists_zero_of_card_eq`, `exists_index_add_eq_zero_of_injective`,
     `exists_zero_cycle_of_distinct_paths_vertex_cap`,
     `exists_zero_edge_cycle_of_distinct_paths_cap`), and Section 3's kernel-checked 20-cycle
     `K_5` cover (`k5AllAssignments`, `completeGraph_fin5_exists_cycle_weight_dvd_three`).
-/


namespace S1Graphs

open SimpleGraph

/-! ## 1. Simple-Path Weight and Cycle-Closure Algebra -/

private lemma list_sum_map_concat {α M : Type*} [AddCommMonoid M] (l : List α) (a : α)
    (f : α → M) : ((l.concat a).map f).sum = (l.map f).sum + f a := by
  rw [List.concat_eq_append, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

private lemma list_sum_map_append_singleton {α M : Type*} [AddCommMonoid M] (l : List α) (a : α)
    (f : α → M) : ((l ++ [a]).map f).sum = (l.map f).sum + f a := by
  rw [← List.concat_eq_append]
  exact list_sum_map_concat l a f

/-- Total vertex-plus-edge weight of a walk `P : G.Walk x y` in an abelian group `A`.
Includes both endpoints `x` and `y` in `P.support`. -/
def pathWeightGroup {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {x y : V}
    (wv : V → A) (we : Sym2 V → A) (P : G.Walk x y) : A :=
  (P.support.map wv).sum + (P.edges.map we).sum

/-- Pure edge weight `(P.edges.map w).sum` of a walk `P : G.Walk x y` in an abelian group `A`
(such as `ZMod k`). -/
def edgePathWeight {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {x y : V}
    (w : Sym2 V → A) (P : G.Walk x y) : A :=
  (P.edges.map w).sum

@[simp]
theorem edgePathWeight_nil {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {x : V}
    (w : Sym2 V → A) :
    edgePathWeight w (Walk.nil : G.Walk x x) = 0 :=
  rfl

@[simp]
theorem edgePathWeight_cons {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {u x y : V}
    (h : G.Adj u x) (P : G.Walk x y) (w : Sym2 V → A) :
    edgePathWeight w (Walk.cons h P) = w s(u, x) + edgePathWeight w P := by
  simp [edgePathWeight]

@[simp]
theorem edgePathWeight_concat {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {x y v : V}
    (P : G.Walk x y) (h : G.Adj y v) (w : Sym2 V → A) :
    edgePathWeight w (P.concat h) = edgePathWeight w P + w s(y, v) := by
  rw [edgePathWeight, Walk.edges_concat, list_sum_map_concat]
  rfl

@[simp]
theorem edgePathWeight_append {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {x y z : V}
    (P : G.Walk x y) (Q : G.Walk y z) (w : Sym2 V → A) :
    edgePathWeight w (P.append Q) = edgePathWeight w P + edgePathWeight w Q := by
  simp [edgePathWeight]

@[simp]
theorem edgePathWeight_reverse {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {x y : V}
    (P : G.Walk x y) (w : Sym2 V → A) :
    edgePathWeight w P.reverse = edgePathWeight w P := by
  simp [edgePathWeight, Walk.edges_reverse]

@[simp]
theorem pathWeightGroup_nil {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {x : V}
    (wv : V → A) (we : Sym2 V → A) :
    pathWeightGroup wv we (Walk.nil : G.Walk x x) = wv x := by
  simp [pathWeightGroup]

@[simp]
theorem pathWeightGroup_cons {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {u x y : V}
    (h : G.Adj u x) (P : G.Walk x y) (wv : V → A) (we : Sym2 V → A) :
    pathWeightGroup wv we (Walk.cons h P) =
      wv u + we s(u, x) + pathWeightGroup wv we P := by
  simp only [pathWeightGroup, Walk.support_cons, List.map_cons, List.sum_cons, Walk.edges_cons]
  ac_rfl

@[simp]
theorem pathWeightGroup_concat {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {x y v : V}
    (P : G.Walk x y) (h : G.Adj y v) (wv : V → A) (we : Sym2 V → A) :
    pathWeightGroup wv we (P.concat h) =
      pathWeightGroup wv we P + wv v + we s(y, v) := by
  rw [pathWeightGroup, Walk.support_concat, list_sum_map_append_singleton,
    Walk.edges_concat, list_sum_map_concat]
  unfold pathWeightGroup
  ac_rfl

theorem pathWeightGroup_toWalk {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {x y : V}
    (h : G.Adj x y) (wv : V → A) (we : Sym2 V → A) :
    pathWeightGroup wv we (Walk.cons h Walk.nil) = wv x + wv y + we s(x, y) := by
  rw [pathWeightGroup_cons, pathWeightGroup_nil]
  ac_rfl

/-- Closing a simple `x--y` path `P` (`x ≠ y`) via an external vertex `v ∉ P.support` with edges
`hvx : G.Adj v x` and `hyv : G.Adj y v` produces a simple cycle at `v`. -/
theorem cons_concat_isCycle {V : Type*} {G : SimpleGraph V} {v x y : V} {P : G.Walk x y}
    (hP : P.IsPath) (hxy : x ≠ y) (hv : v ∉ P.support)
    (hvx : G.Adj v x) (hyv : G.Adj y v) :
    (Walk.cons hvx (P.concat hyv)).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨hP.concat hv hyv, ?_⟩
  rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
  rintro (hmem | heq)
  · exact hv (P.fst_mem_support_of_mem_edges hmem)
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hyv.ne rfl
    · exact hxy rfl

theorem cycleWeightGroup_cons_concat {V A : Type*} [AddCommGroup A]
    {G : SimpleGraph V} {v x y : V} (P : G.Walk x y)
    (hvx : G.Adj v x) (hyv : G.Adj y v) (wv : V → A) (we : Sym2 V → A) :
    cycleWeightGroup wv we (Walk.cons hvx (P.concat hyv)) =
      pathWeightGroup wv we P + wv v + we s(v, x) + we s(y, v) := by
  rw [cycleWeightGroup, Walk.support_cons, List.tail_cons, Walk.support_concat,
    list_sum_map_append_singleton, Walk.edges_cons, List.map_cons, List.sum_cons,
    Walk.edges_concat, list_sum_map_concat]
  unfold pathWeightGroup
  ac_rfl

theorem sum_edges_cons_concat {V A : Type*} [AddCommGroup A]
    {G : SimpleGraph V} {v x y : V} (P : G.Walk x y)
    (hvx : G.Adj v x) (hyv : G.Adj y v) (w : Sym2 V → A) :
    ((Walk.cons hvx (P.concat hyv)).edges.map w).sum =
      edgePathWeight w P + w s(v, x) + w s(y, v) := by
  rw [Walk.edges_cons, List.map_cons, List.sum_cons, Walk.edges_concat, list_sum_map_concat]
  unfold edgePathWeight
  ac_rfl

/-- Combined cycle-closure theorem through an external vertex `v ∉ P.support`: establishes
`IsCycle` together with exact `cycleWeightGroup` and pure-edge weight formulas. -/
theorem cons_concat_isCycle_and_weight {V A : Type*} [AddCommGroup A]
    {G : SimpleGraph V} {v x y : V} {P : G.Walk x y}
    (hP : P.IsPath) (hxy : x ≠ y) (hv : v ∉ P.support)
    (hvx : G.Adj v x) (hyv : G.Adj y v)
    (wv : V → A) (we : Sym2 V → A) :
    (Walk.cons hvx (P.concat hyv)).IsCycle ∧
    cycleWeightGroup wv we (Walk.cons hvx (P.concat hyv)) =
      pathWeightGroup wv we P + wv v + we s(v, x) + we s(y, v) ∧
    ((Walk.cons hvx (P.concat hyv)).edges.map we).sum =
      edgePathWeight we P + we s(v, x) + we s(y, v) :=
  ⟨cons_concat_isCycle hP hxy hv hvx hyv,
   cycleWeightGroup_cons_concat P hvx hyv wv we,
   sum_edges_cons_concat P hvx hyv we⟩

/-- Two internally vertex-disjoint simple `x--y` paths `P₁, P₂` with `P₁.edges ≠ P₂.edges` form a
simple cycle `P₁.append P₂.reverse` whose pure-edge weight is the sum of their edge weights. -/
theorem two_disjoint_paths_isCycle_and_weight {V A : Type*} [AddCommGroup A]
    {G : SimpleGraph V} {x y : V} {P₁ P₂ : G.Walk x y}
    (hP₁ : P₁.IsPath) (hP₂ : P₂.IsPath) (_hxy : x ≠ y)
    (hdisj : ∀ z, z ∈ P₁.support → z ∈ P₂.support → z = x ∨ z = y)
    (hne : P₁.edges ≠ P₂.edges) (w : Sym2 V → A) :
    (P₁.append P₂.reverse).IsCycle ∧
    ((P₁.append P₂.reverse).edges.map w).sum = (P₁.edges.map w).sum + (P₂.edges.map w).sum := by
  refine ⟨?_, ?_⟩
  · have htail : P₁.support.tail.Disjoint P₂.reverse.support.tail := by
      intro z hz₁ hz₂
      have h1 : x ∉ P₁.support.tail := by
        have hnd := hP₁.support_nodup
        rw [← Walk.cons_tail_support P₁, List.nodup_cons] at hnd
        exact hnd.1
      have h2 : y ∉ P₂.reverse.support.tail := by
        have hnd := hP₂.reverse.support_nodup
        rw [← Walk.cons_tail_support P₂.reverse, List.nodup_cons] at hnd
        exact hnd.1
      have hmem₁ : z ∈ P₁.support := (Walk.mem_support_iff P₁).mpr (Or.inr hz₁)
      have hmem₂ : z ∈ P₂.support := by
        have hrev : z ∈ P₂.reverse.support := (Walk.mem_support_iff P₂.reverse).mpr (Or.inr hz₂)
        simpa [Walk.support_reverse] using hrev
      rcases hdisj z hmem₁ hmem₂ with rfl | rfl
      · exact h1 hz₁
      · exact h2 hz₂
    have hlen : 1 < P₁.length ∨ 1 < P₂.reverse.length := by
      rw [Walk.length_reverse]
      by_contra! hle
      exact hne (congrArg Walk.edges (Walk.eq_of_length_le_one hle.1 hle.2))
    exact hP₁.isCycle_append hP₂.reverse htail hlen
  · simp [Walk.edges_append, Walk.edges_reverse]

/-- Group-valued vertex+edge weight of `P₁.append P₂.reverse` in terms of `pathWeightGroup`. -/
theorem cycleWeightGroup_append_reverse {V A : Type*} [AddCommGroup A]
    {G : SimpleGraph V} {x y : V} (P₁ P₂ : G.Walk x y) (wv : V → A) (we : Sym2 V → A) :
    cycleWeightGroup wv we (P₁.append P₂.reverse) =
      pathWeightGroup wv we P₁ + pathWeightGroup wv we P₂ - wv x - wv y := by
  have hs₁ : (P₁.support.map wv).sum = wv x + (P₁.support.tail.map wv).sum := by
    conv_lhs => rw [← Walk.cons_tail_support P₁]
    rw [List.map_cons, List.sum_cons]
  have hs₂ : (P₂.support.map wv).sum = wv y + (P₂.reverse.support.tail.map wv).sum := by
    have hrev : (P₂.support.map wv).sum = (P₂.reverse.support.map wv).sum := by
      rw [Walk.support_reverse, List.map_reverse, List.sum_reverse]
    rw [hrev]
    conv_lhs => rw [← Walk.cons_tail_support P₂.reverse]
    rw [List.map_cons, List.sum_cons]
  rw [cycleWeightGroup, Walk.tail_support_append, List.map_append, List.sum_append,
    Walk.edges_append, List.map_append, List.sum_append, Walk.edges_reverse,
    List.map_reverse, List.sum_reverse]
  unfold pathWeightGroup
  rw [hs₁, hs₂, sub_eq_add_neg, sub_eq_add_neg]
  let t1 := (P₁.support.tail.map wv).sum
  let t2 := (P₂.reverse.support.tail.map wv).sum
  let e1 := (P₁.edges.map we).sum
  let e2 := (P₂.edges.map we).sum
  change t1 + t2 + (e1 + e2) = (wv x + t1 + e1) + (wv y + t2 + e2) + -wv x + -wv y
  calc t1 + t2 + (e1 + e2)
      = (t1 + t2 + (e1 + e2)) + (wv x + -wv x) + (wv y + -wv y) := by
        rw [add_neg_cancel, add_neg_cancel, add_zero, add_zero]
    _ = (wv x + t1 + e1) + (wv y + t2 + e2) + -wv x + -wv y := by ac_rfl

/-- `Fintype` pigeonhole principle for zero: any `Finset A` of full cardinality `Fintype.card A`
contains `0 : A`. -/
theorem exists_zero_of_card_eq {A : Type*} [Fintype A] [Zero A] (S : Finset A)
    (hS : S.card = Fintype.card A) : (0 : A) ∈ S := by
  have huniv : S = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by simp [hS])
  rw [huniv]
  exact Finset.mem_univ 0

/-- If `|ι| = |A|` and `f : ι → A` is injective, then for any offset `c : A` there exists `i : ι`
with `f i + c = 0`. -/
theorem exists_index_add_eq_zero_of_injective {ι A : Type*} [Fintype ι] [Fintype A]
    [AddCommGroup A] (hcard : Fintype.card ι = Fintype.card A)
    {f : ι → A} (hf : Function.Injective f) (c : A) :
    ∃ i : ι, f i + c = 0 := by
  let _ : DecidableEq A := Classical.decEq A
  let g : ι → A := fun i => f i + c
  have hg : Function.Injective g := fun i j hij => hf (add_right_cancel hij)
  let S : Finset A := Finset.univ.image g
  have hScard : S.card = Fintype.card A := by
    rw [Finset.card_image_of_injective Finset.univ hg, Finset.card_univ, hcard]
  have h0 : (0 : A) ∈ S := exists_zero_of_card_eq S hScard
  rcases Finset.mem_image.mp h0 with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

/-- Closing `|A|` simple `x--y` paths with pairwise distinct `pathWeightGroup`s through a common
external vertex `v` (`v ∉ (P i).support`) yields a zero-weight simple cycle. -/
theorem exists_zero_cycle_of_distinct_paths_vertex_cap {V ι A : Type*} [Fintype ι] [Fintype A]
    [AddCommGroup A] {G : SimpleGraph V} {v x y : V} (hcard : Fintype.card ι = Fintype.card A)
    (P : ι → G.Walk x y) (hP : ∀ i, (P i).IsPath) (hxy : x ≠ y)
    (hv : ∀ i, v ∉ (P i).support) (hvx : G.Adj v x) (hyv : G.Adj y v)
    (wv : V → A) (we : Sym2 V → A)
    (hinj : Function.Injective (fun i => pathWeightGroup wv we (P i))) :
    ∃ i : ι, (Walk.cons hvx ((P i).concat hyv)).IsCycle ∧
      cycleWeightGroup wv we (Walk.cons hvx ((P i).concat hyv)) = 0 := by
  obtain ⟨i, hi⟩ := exists_index_add_eq_zero_of_injective hcard hinj
    (wv v + we s(v, x) + we s(y, v))
  refine ⟨i, cons_concat_isCycle (hP i) hxy (hv i) hvx hyv, ?_⟩
  rw [cycleWeightGroup_cons_concat]
  simpa [add_assoc] using hi

/-- Closing `|A|` simple `x--y` paths with pairwise distinct `edgePathWeight`s through a common
internally vertex-disjoint simple path `Q : G.Walk x y` (`(P i).edges ≠ Q.edges`) yields a
simple cycle of pure-edge weight `0`. -/
theorem exists_zero_edge_cycle_of_distinct_paths_cap {V ι A : Type*} [Fintype ι] [Fintype A]
    [AddCommGroup A] {G : SimpleGraph V} {x y : V} (hcard : Fintype.card ι = Fintype.card A)
    (P : ι → G.Walk x y) (Q : G.Walk x y)
    (hP : ∀ i, (P i).IsPath) (hQ : Q.IsPath) (hxy : x ≠ y)
    (hdisj : ∀ i z, z ∈ (P i).support → z ∈ Q.support → z = x ∨ z = y)
    (hne : ∀ i, (P i).edges ≠ Q.edges) (w : Sym2 V → A)
    (hinj : Function.Injective (fun i => edgePathWeight w (P i))) :
    ∃ i : ι, ((P i).append Q.reverse).IsCycle ∧
      (((P i).append Q.reverse).edges.map w).sum = 0 := by
  obtain ⟨i, hi⟩ := exists_index_add_eq_zero_of_injective hcard hinj (edgePathWeight w Q)
  obtain ⟨hcyc, hsum⟩ := two_disjoint_paths_isCycle_and_weight
    (hP i) hQ hxy (hdisj i) (hne i) w
  exact ⟨i, hcyc, hsum.trans hi⟩

/-! ## 2. Known `k = 2` (`G.minDegree ≥ 3`) Base Case via `K`-Free Deficit Induction -/

private lemma card_two_eq_zero_or_eq_zero {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : Fintype.card A = 2) {a b : A} (hab : a ≠ b) : a = 0 ∨ b = 0 := by
  let _ : DecidableEq A := Classical.decEq A
  by_contra! h
  rcases h with ⟨ha, hb⟩
  let S : Finset A := {0, a, b}
  have hcard : S.card = 3 := by
    have h0 : (0 : A) ∉ ({a, b} : Finset A) := by simp [ha.symm, hb.symm]
    have hab' : a ∉ ({b} : Finset A) := by simp [hab]
    simp [S, h0, hab']
  have hle : S.card ≤ Fintype.card A := Finset.card_le_univ S
  omega

private lemma card_two_add_self_eq_zero {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : Fintype.card A = 2) (a : A) : a + a = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · have hne : a + a ≠ a := by
      intro h
      exact ha (add_left_cancel (h.trans (add_zero a).symm))
    rcases card_two_eq_zero_or_eq_zero hA hne with h2 | h1
    · exact h2
    · exact (ha h1).elim

private lemma exp_two_triad_contradiction {A : Type*} [AddCommGroup A]
    (h2 : ∀ a : A, a + a = 0)
    {wP wvx wvy wx wy wv_v : A}
    (hxy : wP = wx + wv_v + wy + wvx + wvy)
    (hvy : wv_v + wy + wvy = wv_v + wvx + wP)
    (hxv : wx + wv_v + wvx = wP + wv_v + wvy) :
    wP + wv_v + wvx + wvy = 0 := by
  have eq_iff : ∀ p q : A, p = q ↔ p + q = 0 := by
    intro p q
    refine ⟨fun h => h ▸ h2 q, fun hpq => ?_⟩
    calc p = p + (q + q) := by rw [h2 q, add_zero]
      _ = (p + q) + q := by ac_rfl
      _ = 0 + q := by rw [hpq]
      _ = q := zero_add q
  have h1 : (wv_v + wy + wvy) + (wv_v + wvx + wP) = 0 := (eq_iff _ _).mp hvy
  have h3 : (wx + wv_v + wvx) + (wP + wv_v + wvy) = 0 := (eq_iff _ _).mp hxv
  have h4 : wP + (wx + wv_v + wy + wvx + wvy) = 0 := (eq_iff _ _).mp hxy
  have hsum : (wv_v + wy + wvy + (wv_v + wvx + wP)) +
      (wx + wv_v + wvx + (wP + wv_v + wvy)) +
      (wP + (wx + wv_v + wy + wvx + wvy)) = 0 := by
    rw [h1, h3, h4, add_zero, add_zero]
  have hrearr : (wv_v + wy + wvy + (wv_v + wvx + wP)) +
      (wx + wv_v + wvx + (wP + wv_v + wvy)) +
      (wP + (wx + wv_v + wy + wvx + wvy)) =
      (wP + wv_v + wvx + wvy) + (wP + wP) + (wx + wx) + (wy + wy) +
      (wv_v + wv_v) + (wv_v + wv_v) + (wvx + wvx) + (wvy + wvy) := by
    ac_rfl
  rw [hrearr, h2 wP, h2 wx, h2 wy, h2 wv_v, h2 wvx, h2 wvy] at hsum
  simpa using hsum

/-- Degree of `u` inside a vertex subset `U : Finset V`. -/
private def degIn_wca {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (u : V) : ℕ :=
  (U.filter (G.Adj u)).card

private lemma deficit_induction {V A : Type*} [DecidableEq V] [AddCommGroup A] [Fintype A]
    (hA : Fintype.card A = 2) (G : SimpleGraph V) [DecidableRel G.Adj]
    (wv : V → A) (we : Sym2 V → A)
    (hno : ∀ (v : V) (c : G.Walk v v), c.IsCycle → cycleWeightGroup wv we c ≠ 0) :
    ∀ (n : ℕ) (U : Finset V) (m : V → ℕ),
      U.card = n → U.Nonempty → (∀ u ∈ U, 3 ≤ degIn_wca G U u + m u) →
      ((∃ x ∈ U, 3 ≤ m x) ∨
       (∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ 2 ≤ m x ∧ 2 ≤ m y ∧
         ∃ P : G.Walk x y, P.IsPath ∧ ∀ z ∈ P.support, z ∈ U) ∨
       (∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ 1 ≤ m x ∧ 1 ≤ m y ∧
         ∃ P₁ P₂ : G.Walk x y, P₁.IsPath ∧ P₂.IsPath ∧
           (∀ z ∈ P₁.support, z ∈ U) ∧ (∀ z ∈ P₂.support, z ∈ U) ∧
           pathWeightGroup wv we P₁ ≠ pathWeightGroup wv we P₂)) := by
  intro n
  induction n with
  | zero =>
    intro U _ hcard hne
    exact absurd hcard (Finset.Nonempty.card_pos hne).ne'
  | succ n ih =>
    intro U m hcard hne hdeg
    obtain ⟨v, hvU, hvmax⟩ := Finset.exists_max_image U m hne
    by_cases hmv3 : 3 ≤ m v
    · exact Or.inl ⟨v, hvU, hmv3⟩
    have hmv_le : m v ≤ 2 := by omega
    have hU'_ne : (U.erase v).Nonempty := by
      have hvdeg : 1 ≤ degIn_wca G U v := by
        have := hdeg v hvU
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hvdeg
      rw [Finset.mem_filter] at hw
      exact ⟨w, Finset.mem_erase.mpr ⟨hw.2.ne', hw.1⟩⟩
    let U' : Finset V := U.erase v
    let m' : V → ℕ := fun u => if G.Adj v u then m u + 1 else m u
    have hcard' : U'.card = n := by
      dsimp only [U']
      rw [Finset.card_erase_of_mem hvU, hcard]
      omega
    have hdeg' : ∀ u ∈ U', 3 ≤ degIn_wca G U' u + m' u := by
      intro u hu
      have huU : u ∈ U := Finset.mem_of_mem_erase hu
      have hbase := hdeg u huU
      dsimp only [degIn_wca] at hbase
      have hfilt : U'.filter (G.Adj u) = (U.filter (G.Adj u)).erase v := Finset.filter_erase _ _ _
      dsimp only [degIn_wca, m']
      rw [hfilt]
      by_cases hvu : G.Adj v u
      · have hvmem : v ∈ U.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hvU, hvu.symm⟩
        have hpos : 1 ≤ (U.filter (G.Adj u)).card := Finset.card_pos.mpr ⟨v, hvmem⟩
        rw [Finset.card_erase_of_mem hvmem]
        simp only [hvu, ↓reduceIte]
        omega
      · have hvnot : v ∉ U.filter (G.Adj u) := by
          rw [Finset.mem_filter]
          exact fun h => hvu h.2.symm
        rw [Finset.erase_eq_of_notMem hvnot]
        simp only [hvu, ↓reduceIte]
        exact hbase
    rcases ih U' m' hcard' hU'_ne hdeg' with hA' | hB' | hC'
    · rcases hA' with ⟨x, hxU', hx3⟩
      have hxU : x ∈ U := Finset.mem_of_mem_erase hxU'
      have hxv : x ≠ v := (Finset.mem_erase.mp hxU').1
      have hmx_le : m x ≤ m v := hvmax x hxU
      dsimp only [m'] at hx3
      by_cases hvx : G.Adj v x
      · simp only [hvx, ↓reduceIte] at hx3
        refine Or.inr (Or.inl ⟨v, hvU, x, hxU, hxv.symm, by omega, by omega,
          Walk.cons hvx Walk.nil, hvx.isPath_toWalk, ?_⟩)
        intro z hz
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl
        · exact hvU
        · exact hxU
      · simp only [hvx, ↓reduceIte] at hx3
        omega
    · rcases hB' with ⟨x, hxU', y, hyU', hxy, hmx', hmy', P, hP, hPsupp⟩
      have hxU : x ∈ U := Finset.mem_of_mem_erase hxU'
      have hyU : y ∈ U := Finset.mem_of_mem_erase hyU'
      have hxv : x ≠ v := (Finset.mem_erase.mp hxU').1
      have hyv_ne : y ≠ v := (Finset.mem_erase.mp hyU').1
      have hvP : v ∉ P.support := fun hvmem => (Finset.mem_erase.mp (hPsupp v hvmem)).1 rfl
      have hPU : ∀ z ∈ P.support, z ∈ U := fun z hz => Finset.mem_of_mem_erase (hPsupp z hz)
      dsimp only [m'] at hmx' hmy'
      by_cases hvx : G.Adj v x <;> by_cases hvy : G.Adj v y
      · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
        have hmx1 : 1 ≤ m x := by omega
        have hmy1 : 1 ≤ m y := by omega
        have hmv1 : 1 ≤ m v := le_trans hmx1 (hvmax x hxU)
        let C : G.Walk v v := Walk.cons hvx (P.concat hvy.symm)
        have hC_cyc : C.IsCycle := cons_concat_isCycle hP hxy hvP hvx hvy.symm
        have hC_nz : cycleWeightGroup wv we C ≠ 0 := hno v C hC_cyc
        rw [cycleWeightGroup_cons_concat] at hC_nz
        let P₂ : G.Walk x y := Walk.cons hvx.symm (Walk.cons hvy Walk.nil)
        have hP₂_path : P₂.IsPath := by
          rw [Walk.cons_isPath_iff]
          refine ⟨hvy.isPath_toWalk, ?_⟩
          simp [hxv, hxy]
        have hP₂_U : ∀ z ∈ P₂.support, z ∈ U := by
          intro z hz
          simp only [P₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact hxU
          · exact hvU
          · exact hyU
        let Q₁ : G.Walk v y := Walk.cons hvy Walk.nil
        let Q₂ : G.Walk v y := Walk.cons hvx P
        have hQ₁_path : Q₁.IsPath := hvy.isPath_toWalk
        have hQ₂_path : Q₂.IsPath := (Walk.cons_isPath_iff hvx P).mpr ⟨hP, hvP⟩
        have hQ₁_U : ∀ z ∈ Q₁.support, z ∈ U := by
          intro z hz
          simp only [Q₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact hvU
          · exact hyU
        have hQ₂_U : ∀ z ∈ Q₂.support, z ∈ U := by
          intro z hz
          simp only [Q₂, Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hvU
          · exact hPU z hz
        let R₁ : G.Walk x v := Walk.cons hvx.symm Walk.nil
        let R₂ : G.Walk x v := P.concat hvy.symm
        have hR₁_path : R₁.IsPath := hvx.symm.isPath_toWalk
        have hR₂_path : R₂.IsPath := hP.concat hvP hvy.symm
        have hR₁_U : ∀ z ∈ R₁.support, z ∈ U := by
          intro z hz
          simp only [R₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact hxU
          · exact hvU
        have hR₂_U : ∀ z ∈ R₂.support, z ∈ U := by
          intro z hz
          simp only [R₂, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact hPU z hz
          · exact hvU
        by_cases hne1 : pathWeightGroup wv we P ≠ pathWeightGroup wv we P₂
        · exact Or.inr (Or.inr ⟨x, hxU, y, hyU, hxy, hmx1, hmy1,
            P, P₂, hP, hP₂_path, hPU, hP₂_U, hne1⟩)
        by_cases hne2 : pathWeightGroup wv we Q₁ ≠ pathWeightGroup wv we Q₂
        · exact Or.inr (Or.inr ⟨v, hvU, y, hyU, hyv_ne.symm, hmv1, hmy1,
            Q₁, Q₂, hQ₁_path, hQ₂_path, hQ₁_U, hQ₂_U, hne2⟩)
        by_cases hne3 : pathWeightGroup wv we R₁ ≠ pathWeightGroup wv we R₂
        · exact Or.inr (Or.inr ⟨x, hxU, v, hvU, hxv, hmx1, hmv1,
            R₁, R₂, hR₁_path, hR₂_path, hR₁_U, hR₂_U, hne3⟩)
        rw [not_ne_iff] at hne1 hne2 hne3
        have hsx : s(x, v) = s(v, x) := Sym2.eq_swap
        have hsy : s(v, y) = s(y, v) := Sym2.eq_swap
        have eq1 : pathWeightGroup wv we P =
            wv x + wv v + wv y + we s(v, x) + we s(y, v) := by
          rw [hne1]
          dsimp only [P₂]
          rw [pathWeightGroup_cons, pathWeightGroup_cons, pathWeightGroup_nil, hsx, hsy]
          ac_rfl
        have eq2 : wv v + wv y + we s(y, v) =
            wv v + we s(v, x) + pathWeightGroup wv we P := by
          calc wv v + wv y + we s(y, v)
              = wv v + we s(v, y) + wv y := by rw [hsy]; ac_rfl
            _ = pathWeightGroup wv we Q₁ := by
                dsimp only [Q₁]; rw [pathWeightGroup_cons, pathWeightGroup_nil]
            _ = pathWeightGroup wv we Q₂ := hne2
            _ = wv v + we s(v, x) + pathWeightGroup wv we P := by
                dsimp only [Q₂]; rw [pathWeightGroup_cons]
        have eq3 : wv x + wv v + we s(v, x) =
            pathWeightGroup wv we P + wv v + we s(y, v) := by
          calc wv x + wv v + we s(v, x)
              = wv x + we s(x, v) + wv v := by rw [hsx]; ac_rfl
            _ = pathWeightGroup wv we R₁ := by
                dsimp only [R₁]; rw [pathWeightGroup_cons, pathWeightGroup_nil]
            _ = pathWeightGroup wv we R₂ := hne3
            _ = pathWeightGroup wv we P + wv v + we s(y, v) := by
                dsimp only [R₂]; rw [pathWeightGroup_concat]
        have hzero := exp_two_triad_contradiction (card_two_add_self_eq_zero hA)
          eq1 eq2 eq3
        exact (hC_nz hzero).elim
      · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
        have hmv2 : 2 ≤ m v := le_trans hmy' (hvmax y hyU)
        refine Or.inr (Or.inl ⟨v, hvU, y, hyU, hyv_ne.symm, hmv2, hmy',
          Walk.cons hvx P, (Walk.cons_isPath_iff hvx P).mpr ⟨hP, hvP⟩, ?_⟩)
        intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hvU
        · exact hPU z hz
      · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
        have hmv2 : 2 ≤ m v := le_trans hmx' (hvmax x hxU)
        refine Or.inr (Or.inl ⟨x, hxU, v, hvU, hxv, hmx', hmv2,
          P.concat hvy.symm, hP.concat hvP hvy.symm, ?_⟩)
        intro z hz
        simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hPU z hz
        · exact hvU
      · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
        exact Or.inr (Or.inl ⟨x, hxU, y, hyU, hxy, hmx', hmy', P, hP, hPU⟩)
    · rcases hC' with ⟨x, hxU', y, hyU', hxy, hmx', hmy', P₁, P₂, hP₁, hP₂, hP₁s, hP₂s, hneP⟩
      have hxU : x ∈ U := Finset.mem_of_mem_erase hxU'
      have hyU : y ∈ U := Finset.mem_of_mem_erase hyU'
      have hxv : x ≠ v := (Finset.mem_erase.mp hxU').1
      have hyv_ne : y ≠ v := (Finset.mem_erase.mp hyU').1
      have hvP₁ : v ∉ P₁.support := fun hm => (Finset.mem_erase.mp (hP₁s v hm)).1 rfl
      have hvP₂ : v ∉ P₂.support := fun hm => (Finset.mem_erase.mp (hP₂s v hm)).1 rfl
      have hP₁U : ∀ z ∈ P₁.support, z ∈ U := fun z hz => Finset.mem_of_mem_erase (hP₁s z hz)
      have hP₂U : ∀ z ∈ P₂.support, z ∈ U := fun z hz => Finset.mem_of_mem_erase (hP₂s z hz)
      dsimp only [m'] at hmx' hmy'
      by_cases hvx : G.Adj v x <;> by_cases hvy : G.Adj v y
      · let C₁ : G.Walk v v := Walk.cons hvx (P₁.concat hvy.symm)
        let C₂ : G.Walk v v := Walk.cons hvx (P₂.concat hvy.symm)
        have hC₁ : C₁.IsCycle := cons_concat_isCycle hP₁ hxy hvP₁ hvx hvy.symm
        have hC₂ : C₂.IsCycle := cons_concat_isCycle hP₂ hxy hvP₂ hvx hvy.symm
        have hneC : cycleWeightGroup wv we C₁ ≠ cycleWeightGroup wv we C₂ := by
          rw [cycleWeightGroup_cons_concat, cycleWeightGroup_cons_concat]
          intro heq
          have heq' : pathWeightGroup wv we P₁ + (wv v + we s(v, x) + we s(y, v)) =
              pathWeightGroup wv we P₂ + (wv v + we s(v, x) + we s(y, v)) := by
            simpa only [add_assoc] using heq
          exact hneP (add_right_cancel heq')
        rcases card_two_eq_zero_or_eq_zero hA hneC with hz₁ | hz₂
        · exact (hno v C₁ hC₁ hz₁).elim
        · exact (hno v C₂ hC₂ hz₂).elim
      · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
        have hmv1 : 1 ≤ m v := le_trans hmy' (hvmax y hyU)
        let Q₁ : G.Walk v y := Walk.cons hvx P₁
        let Q₂ : G.Walk v y := Walk.cons hvx P₂
        refine Or.inr (Or.inr ⟨v, hvU, y, hyU, hyv_ne.symm, hmv1, hmy',
          Q₁, Q₂,
          (Walk.cons_isPath_iff hvx P₁).mpr ⟨hP₁, hvP₁⟩,
          (Walk.cons_isPath_iff hvx P₂).mpr ⟨hP₂, hvP₂⟩,
          ?_, ?_, ?_⟩)
        · intro z hz
          simp only [Q₁, Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hvU
          · exact hP₁U z hz
        · intro z hz
          simp only [Q₂, Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hvU
          · exact hP₂U z hz
        · simp only [Q₁, Q₂, pathWeightGroup_cons]
          exact fun heq => hneP (add_left_cancel heq)
      · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
        have hmv1 : 1 ≤ m v := le_trans hmx' (hvmax x hxU)
        let Q₁ : G.Walk x v := P₁.concat hvy.symm
        let Q₂ : G.Walk x v := P₂.concat hvy.symm
        refine Or.inr (Or.inr ⟨x, hxU, v, hvU, hxv, hmx', hmv1,
          Q₁, Q₂,
          hP₁.concat hvP₁ hvy.symm,
          hP₂.concat hvP₂ hvy.symm,
          ?_, ?_, ?_⟩)
        · intro z hz
          simp only [Q₁, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact hP₁U z hz
          · exact hvU
        · intro z hz
          simp only [Q₂, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact hP₂U z hz
          · exact hvU
        · simp only [Q₁, Q₂, pathWeightGroup_concat]
          intro heq
          have heq' : pathWeightGroup wv we P₁ + (wv v + we s(y, v)) =
              pathWeightGroup wv we P₂ + (wv v + we s(y, v)) := by
            simpa only [add_assoc] using heq
          exact hneP (add_right_cancel heq')
      · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
        exact Or.inr (Or.inr ⟨x, hxU, y, hyU, hxy, hmx', hmy',
          P₁, P₂, hP₁, hP₂, hP₁U, hP₂U, hneP⟩)

/-- **Known `|A| = 2` (`G.minDegree ≥ 3`) abelian-group base case:**
For any finite abelian group `A` of cardinality `2` and any finite simple graph `G` with
`G.minDegree ≥ 3`, every vertex/edge weighting `(wv, we)` in `A` admits a simple cycle of
zero `cycleWeightGroup`.

*Attribution:* Special case `|A| = 2` (`2|A| - 1 = 3`) of Ajit A. Diwan, *Cycles of weight
divisible by k* (`arXiv:2407.01198v1`, 2024, Theorem 2); also previously formalized in Lean 4 by
`@minimumnz` (`lefttosolve2/open-math-agents`, `reductions/arxiv-2407.01198.R1.lean`). -/
theorem exists_cycle_cycleWeightGroup_eq_zero_of_card_two
    {V A : Type*} [Fintype V] [AddCommGroup A] [Fintype A] (hA : Fintype.card A = 2)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : 3 ≤ G.minDegree)
    (wv : V → A) (we : Sym2 V → A) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ cycleWeightGroup wv we c = 0 := by
  obtain ⟨n, G₂, inst, f, hconn, hmin⟩ := exists_connected_fin_reduction G (by omega)
  let _ := inst
  have hne : Nonempty (Fin n) := hconn.nonempty
  have hmin3 : 3 ≤ G₂.minDegree := le_trans hG hmin
  have hfin : ∃ (v₀ : Fin n) (c₀ : G₂.Walk v₀ v₀),
      c₀.IsCycle ∧ cycleWeightGroup (wv ∘ f) (we ∘ Sym2.map f) c₀ = 0 := by
    by_contra! hno
    have hU : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
    have hdeg : ∀ u ∈ (Finset.univ : Finset (Fin n)),
        3 ≤ degIn_wca G₂ Finset.univ u + (fun _ : Fin n => 0) u := by
      intro u _
      have heq : degIn_wca G₂ Finset.univ u = G₂.degree u := by
        rw [degIn_wca, ← G₂.neighborFinset_eq_filter, card_neighborFinset_eq_degree]
      rw [heq, add_zero]
      exact le_trans hmin3 (G₂.minDegree_le_degree u)
    have hcfg := deficit_induction hA G₂ (wv ∘ f) (we ∘ Sym2.map f) hno
      n Finset.univ (fun _ => 0) (Finset.card_fin n) hU hdeg
    rcases hcfg with ⟨x, _, hx⟩ | ⟨x, _, _, _, _, hx, _⟩ | ⟨x, _, _, _, _, hx, _⟩ <;> cases hx
  obtain ⟨v₀, c₀, hc₀, hz₀⟩ := hfin
  refine ⟨f v₀, c₀.map f.toHom, (isCycle_map_iff_of_injective f.injective).mpr hc₀, ?_⟩
  simpa [map_cycleWeightGroup] using hz₀

/-- **Known `k = 2` (`G.minDegree ≥ 3`) integer divisibility base case:**
Every finite simple graph with `G.minDegree ≥ 3` and integer weights `(wv, we)` has a simple
cycle whose weight is divisible by `2`.

*Attribution:* Known baseline case `k = 2` (`2k - 1 = 3 = k + 1`) of Ajit A. Diwan,
*Cycles of weight divisible by k* (`arXiv:2407.01198v1`, 2024, Theorem 2); also previously
formalized in Lean 4 by `@minimumnz` (`lefttosolve2/open-math-agents`,
`reductions/arxiv-2407.01198.R1.lean`). Included here as the self-contained `k = 2` base
case via `exists_cycle_weight_dvd_of_connected_fin` and `K`-free `Finset.exists_max_image` deficit
induction. -/
theorem exists_cycle_weight_dvd_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : 3 ≤ G.minDegree) (wv : V → ℤ) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (2 : ℤ) ∣ cycleWeight wv we c := by
  refine exists_cycle_weight_dvd_of_connected_fin (k := 2) (d := 3) (by decide) ?_ G hG wv we
  intro n G₂ _ _ hmin3 wv₂ we₂
  have hcard2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  obtain ⟨v, c, hc, hz⟩ := exists_cycle_cycleWeightGroup_eq_zero_of_card_two hcard2 G₂ hmin3
    (fun x => (wv₂ x : ZMod 2)) (fun e => (we₂ e : ZMod 2))
  exact ⟨v, c, hc, (dvd_cycleWeight_iff_cycleWeightGroup_zmod_eq_zero 2 wv₂ we₂ c).mpr hz⟩

/-! ## 3. Kernel-Checked `K_5` Base Witness (`k = 3, minDegree = 4`) -/

/-- Non-vacuity check: `completeGraph (Fin 5)` has `minDegree = 4 = 3 + 1`. -/
theorem completeGraph_fin5_minDegree : (completeGraph (Fin 5)).minDegree = 4 := by
  simp [minDegree_top]

private def allNat3 (f : ℕ → Bool) : Bool :=
  f 0 && f 1 && f 2

private lemma allNat3_iff (f : ℕ → Bool) :
    allNat3 f = true ↔ ∀ x : ℕ, x < 3 → f x = true := by
  simp only [allNat3, Bool.and_eq_true]
  refine ⟨fun ⟨⟨h0, h1⟩, h2⟩ x hx => ?_,
    fun h => ⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩⟩
  have hcases : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

/-- Level-pruned 20-cycle hitting-set check on the 10 edge values `e_{ij} ∈ {0, 1, 2}` of `K_5`
(10 triangles, 3 four-cycles, and 7 five-cycles; prunes `K_4` to its 42 zero-free states). -/
private def k5AllAssignments : Bool :=
  allNat3 fun e01 => allNat3 fun e02 => allNat3 fun e12 =>
    ((e01 + e12 + e02) % 3 == 0) ||
    allNat3 fun e03 => allNat3 fun e13 =>
      ((e01 + e13 + e03) % 3 == 0) ||
      allNat3 fun e23 =>
        ((e02 + e23 + e03) % 3 == 0) ||
        ((e12 + e23 + e13) % 3 == 0) ||
        ((e01 + e12 + e23 + e03) % 3 == 0) ||
        ((e02 + e12 + e13 + e03) % 3 == 0) ||
        ((e01 + e13 + e23 + e02) % 3 == 0) ||
        allNat3 fun e04 => allNat3 fun e14 =>
          ((e01 + e14 + e04) % 3 == 0) ||
          ((e03 + e23 + e12 + e14 + e04) % 3 == 0) ||
          allNat3 fun e24 =>
            ((e02 + e24 + e04) % 3 == 0) ||
            ((e12 + e24 + e14) % 3 == 0) ||
            ((e01 + e14 + e24 + e23 + e03) % 3 == 0) ||
            ((e01 + e13 + e23 + e24 + e04) % 3 == 0) ||
            ((e02 + e24 + e14 + e13 + e03) % 3 == 0) ||
            allNat3 fun e34 =>
              ((e03 + e34 + e04) % 3 == 0) ||
              ((e13 + e34 + e14) % 3 == 0) ||
              ((e23 + e34 + e24) % 3 == 0) ||
              ((e02 + e12 + e13 + e34 + e04) % 3 == 0) ||
              ((e01 + e14 + e34 + e23 + e02) % 3 == 0) ||
              ((e01 + e12 + e24 + e34 + e03) % 3 == 0)

private theorem k5AllAssignments_true : k5AllAssignments = true := by
  decide +kernel

private lemma zmod3_natCast_sum_val (l : List (ZMod 3)) :
    (((l.map ZMod.val).sum : ℕ) : ZMod 3) = l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add, ZMod.natCast_zmod_val, ih]

private lemma zmod3_list_sum_eq_zero (l : List (ZMod 3))
    (h : (l.map ZMod.val).sum % 3 = 0) : l.sum = 0 := by
  have hcast : (((l.map ZMod.val).sum : ℕ) : ZMod 3) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 3).mpr (Nat.dvd_of_mod_eq_zero h)
  exact zmod3_natCast_sum_val l ▸ hcast

private lemma cons_isCycle_of_nodup_and_len {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) (p : G.Walk v u) (hnd : p.support.Nodup) (hlen : 2 ≤ p.length) :
    (Walk.cons h p).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  simp only [Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_def, Walk.support_copy,
    Walk.length_cons]
  exact ⟨hnd, by omega⟩

private def k5Tri (a b c : Fin 5) (h0 : a ≠ b) (h1 : b ≠ c) (h2 : c ≠ a) :
    (completeGraph (Fin 5)).Walk a a :=
  Walk.cons h0 (Walk.cons h1 (Walk.cons h2 Walk.nil))

private def k5Quad (a b c d : Fin 5) (h0 : a ≠ b) (h1 : b ≠ c) (h2 : c ≠ d) (h3 : d ≠ a) :
    (completeGraph (Fin 5)).Walk a a :=
  Walk.cons h0 (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)))

private def k5Pent (a b c d e : Fin 5)
    (h0 : a ≠ b) (h1 : b ≠ c) (h2 : c ≠ d) (h3 : d ≠ e) (h4 : e ≠ a) :
    (completeGraph (Fin 5)).Walk a a :=
  Walk.cons h0 (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil))))

private lemma k5Tri_zero {w : Sym2 (Fin 5) → ZMod 3} {a b c : Fin 5}
    (h0 : a ≠ b) (h1 : b ≠ c) (h2 : c ≠ a) (hnd : ([b, c, a] : List (Fin 5)).Nodup)
    (hsum : ((w s(a, b)).val + (w s(b, c)).val + (w s(a, c)).val) % 3 = 0) :
    ∃ (v : Fin 5) (cyc : (completeGraph (Fin 5)).Walk v v),
      cyc.IsCycle ∧ (cyc.edges.map w).sum = 0 := by
  refine ⟨a, k5Tri a b c h0 h1 h2, cons_isCycle_of_nodup_and_len h0 _ hnd (by simp),
    zmod3_list_sum_eq_zero _ ?_⟩
  have hswap : s(c, a) = s(a, c) := Sym2.eq_swap
  simp only [k5Tri, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, hswap]
  omega

private lemma k5Quad_zero {w : Sym2 (Fin 5) → ZMod 3} {a b c d : Fin 5}
    (h0 : a ≠ b) (h1 : b ≠ c) (h2 : c ≠ d) (h3 : d ≠ a)
    (hnd : ([b, c, d, a] : List (Fin 5)).Nodup)
    (hsum : ((w s(a, b)).val + (w s(b, c)).val + (w s(c, d)).val + (w s(a, d)).val) % 3 = 0) :
    ∃ (v : Fin 5) (cyc : (completeGraph (Fin 5)).Walk v v),
      cyc.IsCycle ∧ (cyc.edges.map w).sum = 0 := by
  refine ⟨a, k5Quad a b c d h0 h1 h2 h3, cons_isCycle_of_nodup_and_len h0 _ hnd (by simp),
    zmod3_list_sum_eq_zero _ ?_⟩
  have hswap : s(d, a) = s(a, d) := Sym2.eq_swap
  simp only [k5Quad, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, hswap]
  omega

private lemma k5Pent_zero {w : Sym2 (Fin 5) → ZMod 3} {a b c d e : Fin 5}
    (h0 : a ≠ b) (h1 : b ≠ c) (h2 : c ≠ d) (h3 : d ≠ e) (h4 : e ≠ a)
    (hnd : ([b, c, d, e, a] : List (Fin 5)).Nodup)
    (hsum : ((w s(a, b)).val + (w s(b, c)).val + (w s(c, d)).val +
      (w s(d, e)).val + (w s(a, e)).val) % 3 = 0) :
    ∃ (v : Fin 5) (cyc : (completeGraph (Fin 5)).Walk v v),
      cyc.IsCycle ∧ (cyc.edges.map w).sum = 0 := by
  refine ⟨a, k5Pent a b c d e h0 h1 h2 h3 h4, cons_isCycle_of_nodup_and_len h0 _ hnd (by simp),
    zmod3_list_sum_eq_zero _ ?_⟩
  have hswap : s(e, a) = s(a, e) := Sym2.eq_swap
  simp only [k5Pent, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, hswap]
  omega

/-- Every `ZMod 3` edge-weighting of `completeGraph (Fin 5)` has a simple cycle of edge-sum `0`. -/
theorem completeGraph_fin5_exists_zero_edge_cycle (w : Sym2 (Fin 5) → ZMod 3) :
    ∃ (v : Fin 5) (c : (completeGraph (Fin 5)).Walk v v),
      c.IsCycle ∧ (c.edges.map w).sum = 0 := by
  have s21 : s((2 : Fin 5), 1) = s(1, 2) := Sym2.eq_swap
  have s32 : s((3 : Fin 5), 2) = s(2, 3) := Sym2.eq_swap
  have s41 : s((4 : Fin 5), 1) = s(1, 4) := Sym2.eq_swap
  have s42 : s((4 : Fin 5), 2) = s(2, 4) := Sym2.eq_swap
  have s43 : s((4 : Fin 5), 3) = s(3, 4) := Sym2.eq_swap
  have h0 := k5AllAssignments_true
  unfold k5AllAssignments at h0
  rw [allNat3_iff] at h0; specialize h0 (w s(0, 1)).val (ZMod.val_lt _)
  rw [allNat3_iff] at h0; specialize h0 (w s(0, 2)).val (ZMod.val_lt _)
  rw [allNat3_iff] at h0; specialize h0 (w s(1, 2)).val (ZMod.val_lt _)
  simp only [Bool.or_eq_true, beq_iff_eq] at h0
  rcases h0 with h | h0
  · exact k5Tri_zero (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) (by decide) h
  rw [allNat3_iff] at h0; specialize h0 (w s(0, 3)).val (ZMod.val_lt _)
  rw [allNat3_iff] at h0; specialize h0 (w s(1, 3)).val (ZMod.val_lt _)
  simp only [Bool.or_eq_true, beq_iff_eq] at h0
  rcases h0 with h | h0
  · exact k5Tri_zero (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide) (by decide) h
  rw [allNat3_iff] at h0; specialize h0 (w s(2, 3)).val (ZMod.val_lt _)
  simp only [Bool.or_eq_true, beq_iff_eq] at h0
  rcases h0 with ((((h | h) | h) | h) | h) | h0
  · exact k5Tri_zero (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide) (by decide) h
  · exact k5Tri_zero (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide) (by decide) h
  · exact k5Quad_zero (a := 0) (b := 1) (c := 2) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact k5Quad_zero (a := 0) (b := 2) (c := 1) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [s21]; exact h)
  · exact k5Quad_zero (a := 0) (b := 1) (c := 3) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [s32]; exact h)
  rw [allNat3_iff] at h0; specialize h0 (w s(0, 4)).val (ZMod.val_lt _)
  rw [allNat3_iff] at h0; specialize h0 (w s(1, 4)).val (ZMod.val_lt _)
  simp only [Bool.or_eq_true, beq_iff_eq] at h0
  rcases h0 with (h | h) | h0
  · exact k5Tri_zero (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide) (by decide) h
  · exact k5Pent_zero (a := 0) (b := 3) (c := 2) (d := 1) (e := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [s32, s21]; exact h)
  rw [allNat3_iff] at h0; specialize h0 (w s(2, 4)).val (ZMod.val_lt _)
  simp only [Bool.or_eq_true, beq_iff_eq] at h0
  rcases h0 with ((((h | h) | h) | h) | h) | h0
  · exact k5Tri_zero (a := 0) (b := 2) (c := 4) (by decide) (by decide) (by decide) (by decide) h
  · exact k5Tri_zero (a := 1) (b := 2) (c := 4) (by decide) (by decide) (by decide) (by decide) h
  · exact k5Pent_zero (a := 0) (b := 1) (c := 4) (d := 2) (e := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [s42]; exact h)
  · exact k5Pent_zero (a := 0) (b := 1) (c := 3) (d := 2) (e := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [s32]; exact h)
  · exact k5Pent_zero (a := 0) (b := 2) (c := 4) (d := 1) (e := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [s41]; exact h)
  rw [allNat3_iff] at h0; specialize h0 (w s(3, 4)).val (ZMod.val_lt _)
  simp only [Bool.or_eq_true, beq_iff_eq] at h0
  rcases h0 with ((((h | h) | h) | h) | h) | h
  · exact k5Tri_zero (a := 0) (b := 3) (c := 4) (by decide) (by decide) (by decide) (by decide) h
  · exact k5Tri_zero (a := 1) (b := 3) (c := 4) (by decide) (by decide) (by decide) (by decide) h
  · exact k5Tri_zero (a := 2) (b := 3) (c := 4) (by decide) (by decide) (by decide) (by decide) h
  · exact k5Pent_zero (a := 0) (b := 2) (c := 1) (d := 3) (e := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [s21]; exact h)
  · exact k5Pent_zero (a := 0) (b := 1) (c := 4) (d := 3) (e := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [s43, s32]; exact h)
  · exact k5Pent_zero (a := 0) (b := 1) (c := 2) (d := 4) (e := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [s43]; exact h)

/-- **Kernel-checked `K_5` base witness (`k = 3, minDegree = 4`):**
Every integer vertex and edge weighting `(wv, we)` of `completeGraph (Fin 5)` admits a simple
cycle whose weight is divisible by `3`.
(Improves Diwan's Corollary 1 complete-graph threshold `k + 1 + 2Ω(k) = 6` down to `5` at `k = 3`,
and provides a concrete kernel-checked non-vacuity and base-case witness.) -/
theorem completeGraph_fin5_exists_cycle_weight_dvd_three
    (wv : Fin 5 → ℤ) (we : Sym2 (Fin 5) → ℤ) :
    ∃ (v : Fin 5) (c : (completeGraph (Fin 5)).Walk v v),
      c.IsCycle ∧ (3 : ℤ) ∣ cycleWeight wv we c := by
  obtain ⟨v, c, hc, hz⟩ := completeGraph_fin5_exists_zero_edge_cycle (absorbedEdgeWeight 3 wv we)
  exact ⟨v, c, hc,
    (three_dvd_cycleWeight_iff_sum_absorbedEdgeWeight_eq_zero wv we hc).mpr hz⟩

end S1Graphs

/-! ### Module: CyclesMod3.ConnectedDeficitK3 -/



/-!
# Connected Deficit Infrastructure, `ZMod 3` Lifts, and Cut-Vertex Bridges (`k = 3`)

Connected `Finset V` deficit machinery over `ZMod 3` (`Arxiv/2407.01198`):

1. **Connected `Finset V` infrastructure:**
   - `degIn`, `IsConnSet`, `isConnSet_univ_of_connected`, and `degIn_erase_add_ite`.
   - `compOf` and `comp_erase_dichotomy`: given a surviving neighbor `u₀ ∈ U.erase v` of `v`,
     erasing `v ∈ U` from a connected vertex set `U` either leaves a single connected component
     `C = U.erase v`, or splits `U.erase v` into at least two disjoint connected components
     `C, C₂ ⊆ U.erase v`, each containing a neighbor of `v` and preserving
     `degIn G C_i u + m' u = degIn G U u + m u`.
2. **`ZMod 3` deficit configurations & lifts:**
   - `NoZeroEdgeCycle`, `ConfigA`, `ConfigB`, `ConfigC2`, `ConfigC3`, and `StalledC2`.
   - `lift_configA`, `lift_configB`, `lift_configC3`, `lift_configC2`, and
     `stalledC2_hasTwoPathWeights`.
3. **Cut-vertex bridge lemmas:**
   - `HasTwoPathWeights` (aliased as `TwoPathsFromV`), `cut_bridge_configC3`, and
     `cut_bridge_configC2`.
-/


namespace S1Graphs.ConnectedDeficitK3

open SimpleGraph

/-! ## 1. Connected `Finset V` Infrastructure and Component Decomposition -/

/-- Degree of `u` inside a finite vertex set `U : Finset V`. -/
def degIn {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (u : V) : ℕ :=
  (U.filter (G.Adj u)).card

/-- A `Finset V` is connected in `G` if it is nonempty and every pair of vertices in `U` is
joined by a simple path whose support lies entirely in `U`. -/
def IsConnSet {V : Type*} (G : SimpleGraph V) (U : Finset V) : Prop :=
  U.Nonempty ∧ ∀ x ∈ U, ∀ y ∈ U, ∃ P : G.Walk x y, P.IsPath ∧ ∀ z ∈ P.support, z ∈ U

theorem isConnSet_univ_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) : IsConnSet G Finset.univ := by
  have _ : Nonempty V := hconn.nonempty
  refine ⟨Finset.univ_nonempty, fun x _ y _ => ?_⟩
  obtain ⟨P, hP⟩ := (hconn x y).exists_isPath
  exact ⟨P, hP, fun z _ => Finset.mem_univ z⟩

theorem degIn_erase_add_ite {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {v u : V} (hv : v ∈ U) (_hu : u ∈ U.erase v) (m : V → ℕ) :
    degIn G (U.erase v) u + (if G.Adj v u then m u + 1 else m u) = degIn G U u + m u := by
  have hfilt : (U.erase v).filter (G.Adj u) = (U.filter (G.Adj u)).erase v :=
    Finset.filter_erase _ _ _
  dsimp only [degIn]
  rw [hfilt]
  by_cases hvu : G.Adj v u
  · have hvmem : v ∈ U.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hv, hvu.symm⟩
    have hpos : 1 ≤ (U.filter (G.Adj u)).card := Finset.card_pos.mpr ⟨v, hvmem⟩
    rw [Finset.card_erase_of_mem hvmem]
    simp only [hvu, ↓reduceIte]
    omega
  · have hvnot : v ∉ U.filter (G.Adj u) := by
      rw [Finset.mem_filter]
      exact fun h => hvu h.2.symm
    rw [Finset.erase_eq_of_notMem hvnot]
    simp only [hvu, ↓reduceIte]

/-- The connected component of `u₀` inside `S : Finset V`, defined as the set of vertices in `S`
reachable from `u₀` by a simple path contained in `S`. -/
noncomputable def compOf {V : Type*} (G : SimpleGraph V) (S : Finset V) (u₀ : V) : Finset V :=
  @Finset.filter V (fun y => ∃ P : G.Walk u₀ y, P.IsPath ∧ ∀ z ∈ P.support, z ∈ S)
    (Classical.decPred _) S

theorem mem_compOf {V : Type*} {G : SimpleGraph V} {S : Finset V} {u₀ y : V} :
    y ∈ compOf G S u₀ ↔
      y ∈ S ∧ ∃ P : G.Walk u₀ y, P.IsPath ∧ ∀ z ∈ P.support, z ∈ S := by
  unfold compOf
  exact @Finset.mem_filter V _ (Classical.decPred _) S y

theorem compOf_subset {V : Type*} {G : SimpleGraph V} {S : Finset V} {u₀ : V} :
    compOf G S u₀ ⊆ S := by
  intro y hy
  exact (mem_compOf.mp hy).1

theorem self_mem_compOf {V : Type*} {G : SimpleGraph V} {S : Finset V} {u₀ : V} (hu₀ : u₀ ∈ S) :
    u₀ ∈ compOf G S u₀ := by
  rw [mem_compOf]
  refine ⟨hu₀, Walk.nil, Walk.IsPath.nil, ?_⟩
  intro z hz
  simp only [Walk.support_nil, List.mem_singleton] at hz
  exact hz ▸ hu₀

theorem adj_mem_compOf {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {u₀ x y : V} (hx : x ∈ compOf G S u₀) (hyS : y ∈ S) (hxy : G.Adj x y) :
    y ∈ compOf G S u₀ := by
  obtain ⟨_, P, _, hPS⟩ := mem_compOf.mp hx
  rw [mem_compOf]
  refine ⟨hyS, (P.concat hxy).bypass, (P.concat hxy).bypass_isPath, ?_⟩
  intro z hz
  have hz' := (P.concat hxy).support_bypass_subset_support hz
  simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz'
  rcases hz' with hz' | rfl
  · exact hPS z hz'
  · exact hyS

theorem not_adj_of_mem_compOf_of_mem_sdiff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {u₀ : V} :
    ∀ x ∈ compOf G S u₀, ∀ y ∈ S \ compOf G S u₀, ¬ G.Adj x y := by
  intro x hx y hy hadj
  rw [Finset.mem_sdiff] at hy
  exact hy.2 (adj_mem_compOf hx hy.1 hadj)

private lemma walk_support_mem_compOf {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {u₀ a b : V} (W : G.Walk a b)
    (ha : a ∈ compOf G S u₀) (hWS : ∀ z ∈ W.support, z ∈ S) :
    ∀ z ∈ W.support, z ∈ compOf G S u₀ := by
  induction W with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ ha
  | @cons a a' b hadj W' ih =>
    have ha'S : a' ∈ S := hWS a' (by simp)
    have ha' : a' ∈ compOf G S u₀ := adj_mem_compOf ha ha'S hadj
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ha
    · exact ih ha' (fun w hw => hWS w (by simp [hw])) z hz

theorem isConnSet_compOf {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {u₀ : V}
    (hu₀ : u₀ ∈ S) : IsConnSet G (compOf G S u₀) := by
  refine ⟨⟨u₀, self_mem_compOf hu₀⟩, fun x hx y hy => ?_⟩
  obtain ⟨_, Px, _, hPxS⟩ := mem_compOf.mp hx
  obtain ⟨_, Py, _, hPyS⟩ := mem_compOf.mp hy
  let W : G.Walk x y := Px.reverse.append Py
  have hWS : ∀ z ∈ W.support, z ∈ S := by
    intro z hz
    simp only [W, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with hz | hz
    · exact hPxS z hz
    · exact hPyS z hz
  have hWC : ∀ z ∈ W.support, z ∈ compOf G S u₀ := walk_support_mem_compOf W hx hWS
  exact ⟨W.bypass, W.bypass_isPath, fun z hz => hWC z (W.support_bypass_subset_support hz)⟩

theorem degIn_eq_of_isolated_in_erase {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U C : Finset V} {v : V} (hv : v ∈ U) (hC_sub : C ⊆ U.erase v)
    (hno_cross : ∀ x ∈ C, ∀ y ∈ (U.erase v) \ C, ¬ G.Adj x y) (m : V → ℕ) :
    ∀ u ∈ C, degIn G C u + (if G.Adj v u then m u + 1 else m u) = degIn G U u + m u := by
  intro u hu
  have huE : u ∈ U.erase v := hC_sub hu
  have hfilt : C.filter (G.Adj u) = (U.erase v).filter (G.Adj u) := by
    ext y
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hyC, hadj⟩ => ⟨hC_sub hyC, hadj⟩, fun ⟨hyE, hadj⟩ => ⟨?_, hadj⟩⟩
    by_contra hyC
    exact hno_cross u hu y (Finset.mem_sdiff.mpr ⟨hyE, hyC⟩) hadj
  have hdeg_eq : degIn G C u = degIn G (U.erase v) u := congrArg Finset.card hfilt
  rw [hdeg_eq]
  exact degIn_erase_add_ite G hv huE m

private lemma exists_adj_v_outside_of_walk {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U C : Finset V} {v a b : V}
    (hno_cross : ∀ x ∈ C, ∀ y ∈ (U.erase v) \ C, ¬ G.Adj x y)
    (W : G.Walk a b) (hWU : ∀ z ∈ W.support, z ∈ U)
    (ha : a ∈ (U.erase v) \ C) (hb : b ∈ C) :
    ∃ u₂ ∈ (U.erase v) \ C, G.Adj v u₂ := by
  induction W with
  | nil =>
    exact ((Finset.mem_sdiff.mp ha).2 hb).elim
  | @cons a a' b hadj W' ih =>
    by_cases ha'v : a' = v
    · subst ha'v
      exact ⟨a, ha, hadj.symm⟩
    · have ha'U : a' ∈ U := hWU a' (by simp)
      have ha'E : a' ∈ U.erase v := Finset.mem_erase.mpr ⟨ha'v, ha'U⟩
      have ha'notC : a' ∉ C := fun ha'C => hno_cross a' ha'C a ha hadj.symm
      have ha'S : a' ∈ (U.erase v) \ C := Finset.mem_sdiff.mpr ⟨ha'E, ha'notC⟩
      exact ih (fun z hz => hWU z (by simp [hz])) ha'S hb

/-- **Connected component dichotomy of `U.erase v`:**
Given a connected `U : Finset V`, `v ∈ U`, and a neighbor `u₀ ∈ U.erase v` of `v`, the component
`C` of `u₀` in `U.erase v` is either all of `U.erase v`, or there is a second neighbor `u₂` of `v`
in `(U.erase v) \ C` generating a disjoint connected component `C₂ ⊆ (U.erase v) \ C`, with both
`C` and `C₂` preserving `degIn + m' = degIn + m`. -/
theorem comp_erase_dichotomy {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {v u₀ : V} (hconn : IsConnSet G U) (hv : v ∈ U)
    (hu₀ : u₀ ∈ U.erase v) (_hadj₀ : G.Adj v u₀) (m : V → ℕ) :
    let m' : V → ℕ := fun u => if G.Adj v u then m u + 1 else m u
    ∃ C : Finset V,
      C ⊆ U.erase v ∧
      u₀ ∈ C ∧
      IsConnSet G C ∧
      (∀ x ∈ C, ∀ y ∈ (U.erase v) \ C, ¬ G.Adj x y) ∧
      (∀ u ∈ C, degIn G C u + m' u = degIn G U u + m u) ∧
      (C = U.erase v ∨
        ∃ u₂ ∈ (U.erase v) \ C, G.Adj v u₂ ∧
          ∃ C₂ : Finset V,
            C₂ ⊆ (U.erase v) \ C ∧
            Disjoint C C₂ ∧
            u₂ ∈ C₂ ∧
            IsConnSet G C₂ ∧
            (∀ x ∈ C₂, ∀ y ∈ (U.erase v) \ C₂, ¬ G.Adj x y) ∧
            (∀ u ∈ C₂, degIn G C₂ u + m' u = degIn G U u + m u)) := by
  intro m'
  let C : Finset V := compOf G (U.erase v) u₀
  have hC_sub : C ⊆ U.erase v := compOf_subset
  have hu₀C : u₀ ∈ C := self_mem_compOf hu₀
  have hC_conn : IsConnSet G C := isConnSet_compOf hu₀
  have hC_iso : ∀ x ∈ C, ∀ y ∈ (U.erase v) \ C, ¬ G.Adj x y := not_adj_of_mem_compOf_of_mem_sdiff
  have hC_deg : ∀ u ∈ C, degIn G C u + m' u = degIn G U u + m u :=
    degIn_eq_of_isolated_in_erase G hv hC_sub hC_iso m
  refine ⟨C, hC_sub, hu₀C, hC_conn, hC_iso, hC_deg, ?_⟩
  by_cases hCE : C = U.erase v
  · exact Or.inl hCE
  · right
    have hsdiff_ne : ((U.erase v) \ C).Nonempty :=
      Finset.sdiff_nonempty.mpr (fun hsub => hCE (Finset.Subset.antisymm hC_sub hsub))
    obtain ⟨w₀, hw₀⟩ := hsdiff_ne
    have hw₀U : w₀ ∈ U := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hw₀).1
    have hu₀U : u₀ ∈ U := Finset.mem_of_mem_erase hu₀
    obtain ⟨P, _, hPU⟩ := hconn.2 w₀ hw₀U u₀ hu₀U
    obtain ⟨u₂, hu₂_sdiff, hadj₂⟩ := exists_adj_v_outside_of_walk hC_iso P hPU hw₀ hu₀C
    have hu₂E : u₂ ∈ U.erase v := (Finset.mem_sdiff.mp hu₂_sdiff).1
    have hu₂_notC : u₂ ∉ C := (Finset.mem_sdiff.mp hu₂_sdiff).2
    let C₂ : Finset V := compOf G (U.erase v) u₂
    have hC₂_subE : C₂ ⊆ U.erase v := compOf_subset
    have hu₂C₂ : u₂ ∈ C₂ := self_mem_compOf hu₂E
    have hC₂_conn : IsConnSet G C₂ := isConnSet_compOf hu₂E
    have hC₂_iso : ∀ x ∈ C₂, ∀ y ∈ (U.erase v) \ C₂, ¬ G.Adj x y :=
      not_adj_of_mem_compOf_of_mem_sdiff
    have hC₂_deg : ∀ u ∈ C₂, degIn G C₂ u + m' u = degIn G U u + m u :=
      degIn_eq_of_isolated_in_erase G hv hC₂_subE hC₂_iso m
    have hC₂_sub_sdiff : C₂ ⊆ (U.erase v) \ C := by
      intro z hzC₂
      rw [Finset.mem_sdiff]
      refine ⟨hC₂_subE hzC₂, fun hzC => ?_⟩
      obtain ⟨Q, _, hQC₂⟩ := hC₂_conn.2 z hzC₂ u₂ hu₂C₂
      have hQE : ∀ y ∈ Q.support, y ∈ U.erase v := fun y hy => hC₂_subE (hQC₂ y hy)
      exact hu₂_notC (walk_support_mem_compOf Q hzC hQE u₂ Q.end_mem_support)
    have hdisj : Disjoint C C₂ := by
      rw [Finset.disjoint_left]
      intro z hzC hzC₂
      exact (Finset.mem_sdiff.mp (hC₂_sub_sdiff hzC₂)).2 hzC
    exact ⟨u₂, hu₂_sdiff, hadj₂, C₂, hC₂_sub_sdiff, hdisj, hu₂C₂, hC₂_conn, hC₂_iso, hC₂_deg⟩

/-! ## 2. `ZMod 3` Deficit Configurations and Exact Lifts -/

/-- Hypothesis that `G` contains no simple cycle of pure `ZMod 3` edge-weight sum `0`. -/
def NoZeroEdgeCycle {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ZMod 3) : Prop :=
  ∀ (v : V) (c : G.Walk v v), c.IsCycle → (c.edges.map w).sum ≠ 0

/-- Type A configuration (`k = 3, D = 4`): a vertex in `U` with deficit `4 ≤ m x`. -/
def ConfigA {V : Type*} (U : Finset V) (m : V → ℕ) : Prop :=
  ∃ x ∈ U, 4 ≤ m x

/-- Type B configuration (`k = 3, D = 4`): two distinct vertices in `U` with `3 ≤ m x` and
`3 ≤ m y`. -/
def ConfigB {V : Type*} (U : Finset V) (m : V → ℕ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ 3 ≤ m x ∧ 3 ≤ m y

/-- Type C(2) configuration (`k = 3, D = 4`): two distinct vertices in `U` with `2 ≤ m x`,
`2 ≤ m y`, and two simple `x--y` paths in `U` of distinct `ZMod 3` edge weights. -/
def ConfigC2 {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ZMod 3)
    (U : Finset V) (m : V → ℕ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ 2 ≤ m x ∧ 2 ≤ m y ∧
    ∃ P₁ P₂ : G.Walk x y, P₁.IsPath ∧ P₂.IsPath ∧
      (∀ z ∈ P₁.support, z ∈ U) ∧ (∀ z ∈ P₂.support, z ∈ U) ∧
      edgePathWeight w P₁ ≠ edgePathWeight w P₂

/-- Type C(3) configuration (`k = 3, D = 4`): two distinct vertices in `U` with `1 ≤ m x`,
`1 ≤ m y`, and simple `x--y` paths in `U` realizing every residue `t : ZMod 3`. -/
def ConfigC3 {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ZMod 3)
    (U : Finset V) (m : V → ℕ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ 1 ≤ m x ∧ 1 ≤ m y ∧
    ∀ t : ZMod 3, ∃ P : G.Walk x y, P.IsPath ∧ (∀ z ∈ P.support, z ∈ U) ∧ edgePathWeight w P = t

/-- Unique rigid stalled C(2) state when `v` attaches to both `x, y ∈ C` without creating a zero
cycle or advancing to `ConfigC2 U m` / `ConfigC3 U m`. -/
def StalledC2 {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ZMod 3)
    (m : V → ℕ) (v : V) (C : Finset V) : Prop :=
  ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ G.Adj v x ∧ G.Adj v y ∧ m x = 1 ∧ m y = 1 ∧
    ∃ c : ZMod 3, c ≠ 0 ∧ w s(v, x) = c ∧ w s(v, y) = c ∧
      ∃ P₀ P₂ : G.Walk x y, P₀.IsPath ∧ P₂.IsPath ∧
        (∀ z ∈ P₀.support, z ∈ C) ∧ (∀ z ∈ P₂.support, z ∈ C) ∧
        edgePathWeight w P₀ = 0 ∧ edgePathWeight w P₂ = 2 * c

/-- Existence of two simple `a--b` paths in `S` with distinct `ZMod 3` edge weights. -/
def HasTwoPathWeights {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ZMod 3)
    (S : Finset V) (a b : V) : Prop :=
  ∃ P₁ P₂ : G.Walk a b, P₁.IsPath ∧ P₂.IsPath ∧
    (∀ z ∈ P₁.support, z ∈ S) ∧ (∀ z ∈ P₂.support, z ∈ S) ∧
    edgePathWeight w P₁ ≠ edgePathWeight w P₂

/-- Alias matching the `TwoPathsFromV` name for `HasTwoPathWeights`. -/
abbrev TwoPathsFromV {V : Type*} := @HasTwoPathWeights V

private lemma zmod3_triad_zero (wP wvx wvy : ZMod 3)
    (h1 : wP = wvx + wvy) (h2 : wvy = wvx + wP) (h3 : wvx = wP + wvy) :
    wP + wvx + wvy = 0 := by
  revert wP wvx wvy
  decide +kernel

private lemma zmod3_eq_of_three_distinct {u₁ u₂ u₃ : ZMod 3}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) (t : ZMod 3) :
    t = u₁ ∨ t = u₂ ∨ t = u₃ := by
  revert u₁ u₂ u₃ t
  decide +kernel

private def c2StallBool (a₁ a₂ ex ey : ZMod 3) : Bool :=
  (a₁ == a₂) ||
  (a₁ + ex + ey == 0) ||
  (a₂ + ex + ey == 0) ||
  ((ex + ey != a₁) && (ex + ey != a₂)) ||
  ((ey != ex + a₁) && (ey != ex + a₂)) ||
  ((ex != a₁ + ey) && (ex != a₂ + ey)) ||
  ((ex != 0) && (ex == ey) &&
    (((a₁ == 0) && (a₂ == 2 * ex)) || ((a₂ == 0) && (a₁ == 2 * ex))))

private lemma c2StallBool_true : ∀ a₁ a₂ ex ey : ZMod 3, c2StallBool a₁ a₂ ex ey = true := by
  decide +kernel

private lemma zmod3_c2_stall_classification (a₁ a₂ ex ey : ZMod 3)
    (hne : a₁ ≠ a₂)
    (hc1 : a₁ + ex + ey ≠ 0) (hc2 : a₂ + ex + ey ≠ 0)
    (hxy_stall : ¬ (ex + ey ≠ a₁ ∧ ex + ey ≠ a₂))
    (hvy_stall : ¬ (ey ≠ ex + a₁ ∧ ey ≠ ex + a₂))
    (hxv_stall : ¬ (ex ≠ a₁ + ey ∧ ex ≠ a₂ + ey)) :
    ex ≠ 0 ∧ ex = ey ∧ ((a₁ = 0 ∧ a₂ = 2 * ex) ∨ (a₂ = 0 ∧ a₁ = 2 * ex)) := by
  have h := c2StallBool_true a₁ a₂ ex ey
  unfold c2StallBool at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | ⟨⟨h1, h2⟩, h3⟩
  · exact (hne h).elim
  · exact (hc1 h).elim
  · exact (hc2 h).elim
  · exact (hxy_stall h).elim
  · exact (hvy_stall h).elim
  · exact (hxv_stall h).elim
  · exact ⟨h1, h2, h3⟩

private lemma zmod3_two_mul_add_self (c : ZMod 3) : 2 * c + c = 0 ∧ c + 2 * c = 0 := by
  revert c
  decide +kernel

private lemma zmod3_cauchy_davenport (a₁ a₂ b₁ b₂ t : ZMod 3)
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    t = a₁ + b₁ ∨ t = a₁ + b₂ ∨ t = a₂ + b₁ ∨ t = a₂ + b₂ := by
  revert a₁ a₂ b₁ b₂ t
  decide +kernel

/-- Lifting `ConfigA C m'` to `ConfigA U m ∨ ConfigB U m`. -/
theorem lift_configA {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U C : Finset V} {m : V → ℕ} {v : V}
    (hvU : v ∈ U) (hvmax : ∀ u ∈ U, m u ≤ m v) (hC_sub : C ⊆ U.erase v)
    (hA : ConfigA C (fun u => if G.Adj v u then m u + 1 else m u)) :
    ConfigA U m ∨ ConfigB U m := by
  rcases hA with ⟨x, hxC, hx4⟩
  have hxE : x ∈ U.erase v := hC_sub hxC
  have hxU : x ∈ U := Finset.mem_of_mem_erase hxE
  have hxv : x ≠ v := (Finset.mem_erase.mp hxE).1
  have hmx_le : m x ≤ m v := hvmax x hxU
  by_cases hvx : G.Adj v x
  · simp only [hvx, ↓reduceIte] at hx4
    exact Or.inr ⟨v, hvU, x, hxU, hxv.symm, by omega, by omega⟩
  · simp only [hvx, ↓reduceIte] at hx4
    exact Or.inl ⟨x, hxU, hx4⟩

/-- Lifting `ConfigB C m'` to `ConfigB U m ∨ ConfigC2 G w U m` using connectivity of `C`. -/
theorem lift_configB {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U C : Finset V} {m : V → ℕ} {v : V}
    (hno : NoZeroEdgeCycle G w) (hvU : v ∈ U) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hC_sub : C ⊆ U.erase v) (hC_conn : IsConnSet G C)
    (hB : ConfigB C (fun u => if G.Adj v u then m u + 1 else m u)) :
    ConfigB U m ∨ ConfigC2 G w U m := by
  rcases hB with ⟨x, hxC, y, hyC, hxy, hmx', hmy'⟩
  have hxE : x ∈ U.erase v := hC_sub hxC
  have hyE : y ∈ U.erase v := hC_sub hyC
  have hxU : x ∈ U := Finset.mem_of_mem_erase hxE
  have hyU : y ∈ U := Finset.mem_of_mem_erase hyE
  have hxv : x ≠ v := (Finset.mem_erase.mp hxE).1
  have hyv_ne : y ≠ v := (Finset.mem_erase.mp hyE).1
  by_cases hvx : G.Adj v x <;> by_cases hvy : G.Adj v y
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    have hmx2 : 2 ≤ m x := by omega
    have hmy2 : 2 ≤ m y := by omega
    have hmv2 : 2 ≤ m v := le_trans hmx2 (hvmax x hxU)
    obtain ⟨P, hP, hPC⟩ := hC_conn.2 x hxC y hyC
    have hvP : v ∉ P.support := fun hm => (Finset.mem_erase.mp (hC_sub (hPC v hm))).1 rfl
    have hPU : ∀ z ∈ P.support, z ∈ U := fun z hz => Finset.mem_of_mem_erase (hC_sub (hPC z hz))
    have hsx : s(x, v) = s(v, x) := Sym2.eq_swap
    have hsy : s(y, v) = s(v, y) := Sym2.eq_swap
    let P₂ : G.Walk x y := Walk.cons hvx.symm (Walk.cons hvy Walk.nil)
    have hP₂_path : P₂.IsPath := by
      rw [Walk.cons_isPath_iff]
      refine ⟨hvy.isPath_toWalk, ?_⟩
      simp [hxv, hxy]
    have hP₂_U : ∀ z ∈ P₂.support, z ∈ U := by
      intro z hz
      simp only [P₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact hxU
      · exact hvU
      · exact hyU
    by_cases hne1 : edgePathWeight w P ≠ edgePathWeight w P₂
    · exact Or.inr ⟨x, hxU, y, hyU, hxy, hmx2, hmy2, P, P₂, hP, hP₂_path, hPU, hP₂_U, hne1⟩
    let Q₁ : G.Walk v y := Walk.cons hvy Walk.nil
    let Q₂ : G.Walk v y := Walk.cons hvx P
    have hQ₁_U : ∀ z ∈ Q₁.support, z ∈ U := by
      intro z hz
      simp only [Q₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hvU
      · exact hyU
    have hQ₂_U : ∀ z ∈ Q₂.support, z ∈ U := by
      intro z hz
      simp only [Q₂, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hvU
      · exact hPU z hz
    by_cases hne2 : edgePathWeight w Q₁ ≠ edgePathWeight w Q₂
    · exact Or.inr ⟨v, hvU, y, hyU, hyv_ne.symm, hmv2, hmy2, Q₁, Q₂,
        hvy.isPath_toWalk, (Walk.cons_isPath_iff hvx P).mpr ⟨hP, hvP⟩, hQ₁_U, hQ₂_U, hne2⟩
    let R₁ : G.Walk x v := Walk.cons hvx.symm Walk.nil
    let R₂ : G.Walk x v := P.concat hvy.symm
    have hR₁_U : ∀ z ∈ R₁.support, z ∈ U := by
      intro z hz
      simp only [R₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hxU
      · exact hvU
    have hR₂_U : ∀ z ∈ R₂.support, z ∈ U := by
      intro z hz
      simp only [R₂, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hPU z hz
      · exact hvU
    by_cases hne3 : edgePathWeight w R₁ ≠ edgePathWeight w R₂
    · exact Or.inr ⟨x, hxU, v, hvU, hxv, hmx2, hmv2, R₁, R₂,
        hvx.symm.isPath_toWalk, hP.concat hvP hvy.symm, hR₁_U, hR₂_U, hne3⟩
    rw [not_ne_iff] at hne1 hne2 hne3
    simp only [P₂, edgePathWeight_cons, edgePathWeight_nil, add_zero, hsx] at hne1
    simp only [Q₁, Q₂, edgePathWeight_cons, edgePathWeight_nil, add_zero] at hne2
    simp only [R₁, R₂, edgePathWeight_cons, edgePathWeight_nil, edgePathWeight_concat,
      add_zero, hsx, hsy] at hne3
    let cyc : G.Walk v v := Walk.cons hvx (P.concat hvy.symm)
    have hcyc : cyc.IsCycle := cons_concat_isCycle hP hxy hvP hvx hvy.symm
    have hsum : (cyc.edges.map w).sum = 0 := by
      rw [sum_edges_cons_concat, hsy]
      exact zmod3_triad_zero _ _ _ hne1 hne2 hne3
    exact (hno v cyc hcyc hsum).elim
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    exact Or.inl ⟨v, hvU, y, hyU, hyv_ne.symm, le_trans hmy' (hvmax y hyU), hmy'⟩
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    exact Or.inl ⟨x, hxU, v, hvU, hxv, hmx', le_trans hmx' (hvmax x hxU)⟩
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    exact Or.inl ⟨x, hxU, y, hyU, hxy, hmx', hmy'⟩

/-- Lifting `ConfigC3 G w C m'` to `ConfigC3 G w U m` (closing through `v` when
`G.Adj v x ∧ G.Adj v y` contradicts `NoZeroEdgeCycle`). -/
theorem lift_configC3 {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U C : Finset V} {m : V → ℕ} {v : V}
    (hno : NoZeroEdgeCycle G w) (hvU : v ∈ U) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hC_sub : C ⊆ U.erase v)
    (hC3 : ConfigC3 G w C (fun u => if G.Adj v u then m u + 1 else m u)) :
    ConfigC3 G w U m := by
  rcases hC3 with ⟨x, hxC, y, hyC, hxy, hmx', hmy', hpaths⟩
  have hxE : x ∈ U.erase v := hC_sub hxC
  have hyE : y ∈ U.erase v := hC_sub hyC
  have hxU : x ∈ U := Finset.mem_of_mem_erase hxE
  have hyU : y ∈ U := Finset.mem_of_mem_erase hyE
  have hxv : x ≠ v := (Finset.mem_erase.mp hxE).1
  have hyv_ne : y ≠ v := (Finset.mem_erase.mp hyE).1
  by_cases hvx : G.Adj v x <;> by_cases hvy : G.Adj v y
  · obtain ⟨P, hP, hPC, hwP⟩ := hpaths (-(w s(v, x) + w s(y, v)))
    have hvP : v ∉ P.support := fun hm => (Finset.mem_erase.mp (hC_sub (hPC v hm))).1 rfl
    let cyc : G.Walk v v := Walk.cons hvx (P.concat hvy.symm)
    have hcyc : cyc.IsCycle := cons_concat_isCycle hP hxy hvP hvx hvy.symm
    have hsum : (cyc.edges.map w).sum = 0 := by
      rw [sum_edges_cons_concat, hwP, add_assoc, neg_add_cancel]
    exact (hno v cyc hcyc hsum).elim
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    refine ⟨v, hvU, y, hyU, hyv_ne.symm, le_trans hmy' (hvmax y hyU), hmy', fun t => ?_⟩
    obtain ⟨P, hP, hPC, hwP⟩ := hpaths (t - w s(v, x))
    have hvP : v ∉ P.support := fun hm => (Finset.mem_erase.mp (hC_sub (hPC v hm))).1 rfl
    refine ⟨Walk.cons hvx P, (Walk.cons_isPath_iff hvx P).mpr ⟨hP, hvP⟩, ?_, ?_⟩
    · intro z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hvU
      · exact Finset.mem_of_mem_erase (hC_sub (hPC z hz))
    · rw [edgePathWeight_cons, hwP, add_sub_cancel]
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    refine ⟨x, hxU, v, hvU, hxv, hmx', le_trans hmx' (hvmax x hxU), fun t => ?_⟩
    obtain ⟨P, hP, hPC, hwP⟩ := hpaths (t - w s(y, v))
    have hvP : v ∉ P.support := fun hm => (Finset.mem_erase.mp (hC_sub (hPC v hm))).1 rfl
    refine ⟨P.concat hvy.symm, hP.concat hvP hvy.symm, ?_, ?_⟩
    · intro z hz
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact Finset.mem_of_mem_erase (hC_sub (hPC z hz))
      · exact hvU
    · rw [edgePathWeight_concat, hwP, sub_add_cancel]
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    refine ⟨x, hxU, y, hyU, hxy, hmx', hmy', fun t => ?_⟩
    obtain ⟨P, hP, hPC, hwP⟩ := hpaths t
    exact ⟨P, hP, fun z hz => Finset.mem_of_mem_erase (hC_sub (hPC z hz)), hwP⟩

/-- Lifting `ConfigC2 G w C m'` to `ConfigC2 G w U m ∨ ConfigC3 G w U m ∨ StalledC2 G w m v C`. -/
theorem lift_configC2 {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U C : Finset V} {m : V → ℕ} {v : V}
    (hno : NoZeroEdgeCycle G w) (hvU : v ∈ U) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hC_sub : C ⊆ U.erase v)
    (hC2 : ConfigC2 G w C (fun u => if G.Adj v u then m u + 1 else m u)) :
    ConfigC2 G w U m ∨ ConfigC3 G w U m ∨ StalledC2 G w m v C := by
  rcases hC2 with ⟨x, hxC, y, hyC, hxy, hmx', hmy', P₁, P₂, hP₁, hP₂, hP₁C, hP₂C, hneP⟩
  have hxE : x ∈ U.erase v := hC_sub hxC
  have hyE : y ∈ U.erase v := hC_sub hyC
  have hxU : x ∈ U := Finset.mem_of_mem_erase hxE
  have hyU : y ∈ U := Finset.mem_of_mem_erase hyE
  have hxv : x ≠ v := (Finset.mem_erase.mp hxE).1
  have hyv_ne : y ≠ v := (Finset.mem_erase.mp hyE).1
  have hvP₁ : v ∉ P₁.support := fun hm => (Finset.mem_erase.mp (hC_sub (hP₁C v hm))).1 rfl
  have hvP₂ : v ∉ P₂.support := fun hm => (Finset.mem_erase.mp (hC_sub (hP₂C v hm))).1 rfl
  have hP₁U : ∀ z ∈ P₁.support, z ∈ U := fun z hz => Finset.mem_of_mem_erase (hC_sub (hP₁C z hz))
  have hP₂U : ∀ z ∈ P₂.support, z ∈ U := fun z hz => Finset.mem_of_mem_erase (hC_sub (hP₂C z hz))
  by_cases hvx : G.Adj v x <;> by_cases hvy : G.Adj v y
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    have hmx1 : 1 ≤ m x := by omega
    have hmy1 : 1 ≤ m y := by omega
    have hmv1 : 1 ≤ m v := le_trans hmx1 (hvmax x hxU)
    have hsx : s(x, v) = s(v, x) := Sym2.eq_swap
    have hsy : s(y, v) = s(v, y) := Sym2.eq_swap
    let ex : ZMod 3 := w s(v, x)
    let ey : ZMod 3 := w s(v, y)
    let a₁ : ZMod 3 := edgePathWeight w P₁
    let a₂ : ZMod 3 := edgePathWeight w P₂
    have hc1 : a₁ + ex + ey ≠ 0 := by
      intro hsum
      let cyc : G.Walk v v := Walk.cons hvx (P₁.concat hvy.symm)
      have hcyc : cyc.IsCycle := cons_concat_isCycle hP₁ hxy hvP₁ hvx hvy.symm
      have heq : (cyc.edges.map w).sum = 0 := by
        rw [sum_edges_cons_concat, hsy]
        exact hsum
      exact hno v cyc hcyc heq
    have hc2 : a₂ + ex + ey ≠ 0 := by
      intro hsum
      let cyc : G.Walk v v := Walk.cons hvx (P₂.concat hvy.symm)
      have hcyc : cyc.IsCycle := cons_concat_isCycle hP₂ hxy hvP₂ hvx hvy.symm
      have heq : (cyc.edges.map w).sum = 0 := by
        rw [sum_edges_cons_concat, hsy]
        exact hsum
      exact hno v cyc hcyc heq
    let P₃ : G.Walk x y := Walk.cons hvx.symm (Walk.cons hvy Walk.nil)
    have hP₃ : P₃.IsPath := by
      rw [Walk.cons_isPath_iff]
      refine ⟨hvy.isPath_toWalk, ?_⟩
      simp [hxv, hxy]
    have hP₃U : ∀ z ∈ P₃.support, z ∈ U := by
      intro z hz
      simp only [P₃, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact hxU
      · exact hvU
      · exact hyU
    have hwP₃ : edgePathWeight w P₃ = ex + ey := by simp [P₃, hsx, ex, ey]
    by_cases hxy3 : ex + ey ≠ a₁ ∧ ex + ey ≠ a₂
    · refine Or.inr (Or.inl ⟨x, hxU, y, hyU, hxy, hmx1, hmy1, fun t => ?_⟩)
      rcases zmod3_eq_of_three_distinct hneP hxy3.1.symm hxy3.2.symm t with rfl | rfl | rfl
      · exact ⟨P₁, hP₁, hP₁U, rfl⟩
      · exact ⟨P₂, hP₂, hP₂U, rfl⟩
      · exact ⟨P₃, hP₃, hP₃U, hwP₃⟩
    let Q₁ : G.Walk v y := Walk.cons hvx P₁
    let Q₂ : G.Walk v y := Walk.cons hvx P₂
    let Q₃ : G.Walk v y := Walk.cons hvy Walk.nil
    have hQ₁U : ∀ z ∈ Q₁.support, z ∈ U := by
      intro z hz
      simp only [Q₁, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hvU
      · exact hP₁U z hz
    have hQ₂U : ∀ z ∈ Q₂.support, z ∈ U := by
      intro z hz
      simp only [Q₂, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hvU
      · exact hP₂U z hz
    have hQ₃U : ∀ z ∈ Q₃.support, z ∈ U := by
      intro z hz
      simp only [Q₃, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hvU
      · exact hyU
    by_cases hvy3 : ey ≠ ex + a₁ ∧ ey ≠ ex + a₂
    · refine Or.inr (Or.inl ⟨v, hvU, y, hyU, hyv_ne.symm, hmv1, hmy1, fun t => ?_⟩)
      have hQ12 : ex + a₁ ≠ ex + a₂ := fun h => hneP (add_left_cancel h)
      rcases zmod3_eq_of_three_distinct hQ12 hvy3.1.symm hvy3.2.symm t with rfl | rfl | rfl
      · exact ⟨Q₁, (Walk.cons_isPath_iff hvx P₁).mpr ⟨hP₁, hvP₁⟩, hQ₁U, by simp [Q₁, ex, a₁]⟩
      · exact ⟨Q₂, (Walk.cons_isPath_iff hvx P₂).mpr ⟨hP₂, hvP₂⟩, hQ₂U, by simp [Q₂, ex, a₂]⟩
      · exact ⟨Q₃, hvy.isPath_toWalk, hQ₃U, by simp [Q₃, ey]⟩
    let R₁ : G.Walk x v := P₁.concat hvy.symm
    let R₂ : G.Walk x v := P₂.concat hvy.symm
    let R₃ : G.Walk x v := Walk.cons hvx.symm Walk.nil
    have hR₁U : ∀ z ∈ R₁.support, z ∈ U := by
      intro z hz
      simp only [R₁, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hP₁U z hz
      · exact hvU
    have hR₂U : ∀ z ∈ R₂.support, z ∈ U := by
      intro z hz
      simp only [R₂, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hP₂U z hz
      · exact hvU
    have hR₃U : ∀ z ∈ R₃.support, z ∈ U := by
      intro z hz
      simp only [R₃, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hxU
      · exact hvU
    by_cases hxv3 : ex ≠ a₁ + ey ∧ ex ≠ a₂ + ey
    · refine Or.inr (Or.inl ⟨x, hxU, v, hvU, hxv, hmx1, hmv1, fun t => ?_⟩)
      have hR12 : a₁ + ey ≠ a₂ + ey := fun h => hneP (add_right_cancel h)
      rcases zmod3_eq_of_three_distinct hR12 hxv3.1.symm hxv3.2.symm t with rfl | rfl | rfl
      · exact ⟨R₁, hP₁.concat hvP₁ hvy.symm, hR₁U, by simp [R₁, hsy, a₁, ey]⟩
      · exact ⟨R₂, hP₂.concat hvP₂ hvy.symm, hR₂U, by simp [R₂, hsy, a₂, ey]⟩
      · exact ⟨R₃, hvx.symm.isPath_toWalk, hR₃U, by simp [R₃, hsx, ex]⟩
    -- All three 3-path upgrades stalled: apply ZMod 3 classification
    obtain ⟨hex_ne, hex_ey, hpair⟩ :=
      zmod3_c2_stall_classification a₁ a₂ ex ey hneP hc1 hc2 hxy3 hvy3 hxv3
    have ⟨P₀, P₂', hP₀, hP₂', hP₀C, hP₂'C, hwP₀, hwP₂'⟩ :
        ∃ P₀ P₂' : G.Walk x y, P₀.IsPath ∧ P₂'.IsPath ∧
          (∀ z ∈ P₀.support, z ∈ C) ∧ (∀ z ∈ P₂'.support, z ∈ C) ∧
          edgePathWeight w P₀ = 0 ∧ edgePathWeight w P₂' = 2 * ex := by
      rcases hpair with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · exact ⟨P₁, P₂, hP₁, hP₂, hP₁C, hP₂C, h1, h2⟩
      · exact ⟨P₂, P₁, hP₂, hP₁, hP₂C, hP₁C, h2, h1⟩
    have hvP₂' : v ∉ P₂'.support := fun hm => (Finset.mem_erase.mp (hC_sub (hP₂'C v hm))).1 rfl
    have hP₂'U : ∀ z ∈ P₂'.support, z ∈ U := fun z hz =>
      Finset.mem_of_mem_erase (hC_sub (hP₂'C z hz))
    by_cases hmx2 : 2 ≤ m x
    · -- 2 ≤ m x ≤ m v: (x, v) already has weights ex ≠ 0 and 2 * ex + ex = 0
      have hmv2 : 2 ≤ m v := le_trans hmx2 (hvmax x hxU)
      let W₂ : G.Walk x v := P₂'.concat hvy.symm
      have hW₂U : ∀ z ∈ W₂.support, z ∈ U := by
        intro z hz
        simp only [W₂, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hP₂'U z hz
        · exact hvU
      have hneW : edgePathWeight w R₃ ≠ edgePathWeight w W₂ := by
        have hwR₃ : edgePathWeight w R₃ = ex := by simp [R₃, hsx, ex]
        have hwW₂ : edgePathWeight w W₂ = 0 := by
          rw [edgePathWeight_concat, hwP₂', hsy]
          change 2 * ex + ey = 0
          rw [← hex_ey]
          exact (zmod3_two_mul_add_self ex).1
        rw [hwR₃, hwW₂]
        exact hex_ne
      exact Or.inl ⟨x, hxU, v, hvU, hxv, hmx2, hmv2, R₃, W₂,
        hvx.symm.isPath_toWalk, hP₂'.concat hvP₂' hvy.symm, hR₃U, hW₂U, hneW⟩
    by_cases hmy2 : 2 ≤ m y
    · -- 2 ≤ m y ≤ m v: (v, y) already has weights ex ≠ 0 and ex + 2 * ex = 0
      have hmv2 : 2 ≤ m v := le_trans hmy2 (hvmax y hyU)
      let Y₂ : G.Walk v y := Walk.cons hvx P₂'
      have hY₂U : ∀ z ∈ Y₂.support, z ∈ U := by
        intro z hz
        simp only [Y₂, Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hvU
        · exact hP₂'U z hz
      have hneY : edgePathWeight w Q₃ ≠ edgePathWeight w Y₂ := by
        have hwQ₃ : edgePathWeight w Q₃ = ex := by
          simp only [Q₃, edgePathWeight_cons, edgePathWeight_nil, add_zero]
          exact hex_ey.symm
        have hwY₂ : edgePathWeight w Y₂ = 0 := by
          rw [edgePathWeight_cons, hwP₂']
          exact (zmod3_two_mul_add_self ex).2
        rw [hwQ₃, hwY₂]
        exact hex_ne
      exact Or.inl ⟨v, hvU, y, hyU, hyv_ne.symm, hmv2, hmy2, Q₃, Y₂,
        hvy.isPath_toWalk, (Walk.cons_isPath_iff hvx P₂').mpr ⟨hP₂', hvP₂'⟩, hQ₃U, hY₂U, hneY⟩
    -- Both m x = 1 and m y = 1: exact StalledC2 state
    have hmx_eq : m x = 1 := by omega
    have hmy_eq : m y = 1 := by omega
    exact Or.inr (Or.inr ⟨x, hxC, y, hyC, hxy, hvx, hvy, hmx_eq, hmy_eq,
      ex, hex_ne, rfl, hex_ey.symm, P₀, P₂', hP₀, hP₂', hP₀C, hP₂'C, hwP₀, hwP₂'⟩)
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    have hmv2 : 2 ≤ m v := le_trans hmy' (hvmax y hyU)
    let Q₁ : G.Walk v y := Walk.cons hvx P₁
    let Q₂ : G.Walk v y := Walk.cons hvx P₂
    refine Or.inl ⟨v, hvU, y, hyU, hyv_ne.symm, hmv2, hmy', Q₁, Q₂,
      (Walk.cons_isPath_iff hvx P₁).mpr ⟨hP₁, hvP₁⟩,
      (Walk.cons_isPath_iff hvx P₂).mpr ⟨hP₂, hvP₂⟩, ?_, ?_, ?_⟩
    · intro z hz
      simp only [Q₁, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hvU
      · exact hP₁U z hz
    · intro z hz
      simp only [Q₂, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hvU
      · exact hP₂U z hz
    · simp only [Q₁, Q₂, edgePathWeight_cons]
      exact fun h => hneP (add_left_cancel h)
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    have hmv2 : 2 ≤ m v := le_trans hmx' (hvmax x hxU)
    let R₁ : G.Walk x v := P₁.concat hvy.symm
    let R₂ : G.Walk x v := P₂.concat hvy.symm
    refine Or.inl ⟨x, hxU, v, hvU, hxv, hmx', hmv2, R₁, R₂,
      hP₁.concat hvP₁ hvy.symm, hP₂.concat hvP₂ hvy.symm, ?_, ?_, ?_⟩
    · intro z hz
      simp only [R₁, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hP₁U z hz
      · exact hvU
    · intro z hz
      simp only [R₂, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hP₂U z hz
      · exact hvU
    · simp only [R₁, R₂, edgePathWeight_concat]
      exact fun h => hneP (add_right_cancel h)
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    exact Or.inl ⟨x, hxU, y, hyU, hxy, hmx', hmy', P₁, P₂, hP₁, hP₂, hP₁U, hP₂U, hneP⟩

/-- Every `StalledC2 G w m v C` state (`v ∉ C`) yields a terminal `x ∈ C` with `1 ≤ m x` and
`HasTwoPathWeights G w (insert v C) v x` (weights `c ≠ 0` and `0`). -/
theorem stalledC2_hasTwoPathWeights {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {m : V → ℕ} {v : V} {C : Finset V}
    (hvC : v ∉ C) (hst : StalledC2 G w m v C) :
    ∃ x ∈ C, 1 ≤ m x ∧ HasTwoPathWeights G w (insert v C) v x := by
  rcases hst with ⟨x, hxC, _, _, _, hvx, hvy, hmx1, _, c, hc_ne, hwvx, hwvy,
    _, P₂, _, hP₂, _, hP₂C, _, hwP₂⟩
  refine ⟨x, hxC, by omega, ?_⟩
  let Q₁ : G.Walk v x := Walk.cons hvx Walk.nil
  let Q₂ : G.Walk v x := Walk.cons hvy P₂.reverse
  have hv_not_rev : v ∉ P₂.reverse.support := by
    rw [Walk.support_reverse, List.mem_reverse]
    exact fun hm => hvC (hP₂C v hm)
  refine ⟨Q₁, Q₂, hvx.isPath_toWalk,
    (Walk.cons_isPath_iff hvy P₂.reverse).mpr ⟨hP₂.reverse, hv_not_rev⟩, ?_, ?_, ?_⟩
  · intro z hz
    simp only [Q₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_insert_self _ C
    · exact Finset.mem_insert_of_mem hxC
  · intro z hz
    simp only [Q₂, Walk.support_cons, Walk.support_reverse, List.mem_cons,
      List.mem_reverse] at hz
    rcases hz with rfl | hz
    · exact Finset.mem_insert_self _ C
    · exact Finset.mem_insert_of_mem (hP₂C z hz)
  · have hw1 : edgePathWeight w Q₁ = c := by
      simp [Q₁, hwvx]
    have hw2 : edgePathWeight w Q₂ = 0 := by
      simp only [Q₂, edgePathWeight_cons, edgePathWeight_reverse, hwvy, hwP₂]
      exact (zmod3_two_mul_add_self c).2
    rw [hw1, hw2]
    exact hc_ne

/-! ## 3. Cut-Vertex Bridge Lemmas Across Disjoint `C₁, C₂ ⊆ U.erase v` -/

private lemma glue_paths_across_cut {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U C₁ C₂ : Finset V} {v x₁ x₂ : V}
    (hC₁ : C₁ ⊆ U.erase v) (hC₂ : C₂ ⊆ U.erase v) (hdisj : Disjoint C₁ C₂) (hvU : v ∈ U)
    {P₁ : G.Walk v x₁} {P₂ : G.Walk v x₂}
    (hP₁ : P₁.IsPath) (hP₂ : P₂.IsPath)
    (hP₁_supp : ∀ z ∈ P₁.support, z ∈ insert v C₁)
    (hP₂_supp : ∀ z ∈ P₂.support, z ∈ insert v C₂) :
    (P₁.reverse.append P₂).IsPath ∧
      (∀ z ∈ (P₁.reverse.append P₂).support, z ∈ U) := by
  refine ⟨?_, ?_⟩
  · refine Walk.IsPath.mk' ?_
    rw [Walk.support_append, List.nodup_append]
    refine ⟨hP₁.reverse.support_nodup, hP₂.support_nodup.tail, ?_⟩
    intro z hz₁ z' hz₂ hzz'
    subst hzz'
    have hv_not_tail : v ∉ P₂.support.tail := by
      have hnd := hP₂.support_nodup
      rw [← Walk.cons_tail_support P₂, List.nodup_cons] at hnd
      exact hnd.1
    have hzv : z ≠ v := fun heq => hv_not_tail (heq ▸ hz₂)
    have hzP₁ : z ∈ P₁.support := by simpa [Walk.support_reverse] using hz₁
    have hzP₂ : z ∈ P₂.support := (Walk.mem_support_iff P₂).mpr (Or.inr hz₂)
    have hzC₁ : z ∈ C₁ := (Finset.mem_insert.mp (hP₁_supp z hzP₁)).resolve_left hzv
    have hzC₂ : z ∈ C₂ := (Finset.mem_insert.mp (hP₂_supp z hzP₂)).resolve_left hzv
    exact Finset.disjoint_left.mp hdisj hzC₁ hzC₂
  · intro z hz
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with hz | hz
    · rcases Finset.mem_insert.mp (hP₁_supp z hz) with rfl | hzC₁
      · exact hvU
      · exact Finset.mem_of_mem_erase (hC₁ hzC₁)
    · rcases Finset.mem_insert.mp (hP₂_supp z hz) with rfl | hzC₂
      · exact hvU
      · exact Finset.mem_of_mem_erase (hC₂ hzC₂)

/-- **Cut-vertex `ConfigC3` bridge (`ZMod 3` Cauchy-Davenport across `v`):**
If disjoint subsets `C₁, C₂ ⊆ U.erase v` contain terminals `x₁ ∈ C₁`, `x₂ ∈ C₂` with
`1 ≤ m x₁`, `1 ≤ m x₂` and two distinct-weight `v--x_i` paths in `insert v C_i` on each side,
then gluing across `v` realizes all three `ZMod 3` weights between `x₁` and `x₂` (`ConfigC3`). -/
theorem cut_bridge_configC3 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U C₁ C₂ : Finset V} {m : V → ℕ} {v x₁ x₂ : V}
    (hC₁ : C₁ ⊆ U.erase v) (hC₂ : C₂ ⊆ U.erase v) (hdisj : Disjoint C₁ C₂)
    (hvU : v ∈ U) (hx₁ : x₁ ∈ C₁) (hx₂ : x₂ ∈ C₂)
    (hm₁ : 1 ≤ m x₁) (hm₂ : 1 ≤ m x₂)
    (h1 : HasTwoPathWeights G w (insert v C₁) v x₁)
    (h2 : HasTwoPathWeights G w (insert v C₂) v x₂) :
    ConfigC3 G w U m := by
  rcases h1 with ⟨P₁, P₂, hP₁, hP₂, hP₁S, hP₂S, ha⟩
  rcases h2 with ⟨Q₁, Q₂, hQ₁, hQ₂, hQ₁S, hQ₂S, hb⟩
  have hx₁U : x₁ ∈ U := Finset.mem_of_mem_erase (hC₁ hx₁)
  have hx₂U : x₂ ∈ U := Finset.mem_of_mem_erase (hC₂ hx₂)
  have hx12 : x₁ ≠ x₂ := fun heq => Finset.disjoint_left.mp hdisj hx₁ (heq ▸ hx₂)
  refine ⟨x₁, hx₁U, x₂, hx₂U, hx12, hm₁, hm₂, fun t => ?_⟩
  rcases zmod3_cauchy_davenport _ _ _ _ t ha hb with ht | ht | ht | ht
  · obtain ⟨hp, hu⟩ := glue_paths_across_cut hC₁ hC₂ hdisj hvU hP₁ hQ₁ hP₁S hQ₁S
    exact ⟨P₁.reverse.append Q₁, hp, hu, by simp [ht]⟩
  · obtain ⟨hp, hu⟩ := glue_paths_across_cut hC₁ hC₂ hdisj hvU hP₁ hQ₂ hP₁S hQ₂S
    exact ⟨P₁.reverse.append Q₂, hp, hu, by simp [ht]⟩
  · obtain ⟨hp, hu⟩ := glue_paths_across_cut hC₁ hC₂ hdisj hvU hP₂ hQ₁ hP₂S hQ₁S
    exact ⟨P₂.reverse.append Q₁, hp, hu, by simp [ht]⟩
  · obtain ⟨hp, hu⟩ := glue_paths_across_cut hC₁ hC₂ hdisj hvU hP₂ hQ₂ hP₂S hQ₂S
    exact ⟨P₂.reverse.append Q₂, hp, hu, by simp [ht]⟩

/-- **Cut-vertex `ConfigC2` bridge:**
If disjoint subsets `C₁, C₂ ⊆ U.erase v` contain `x₁ ∈ C₁`, `x₂ ∈ C₂` with `2 ≤ m x₁`,
`2 ≤ m x₂`, one simple `v--x₁` path in `insert v C₁`, and `HasTwoPathWeights` from `v` to `x₂` in
`insert v C₂`, then gluing across `v` yields `ConfigC2 G w U m`. -/
theorem cut_bridge_configC2 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U C₁ C₂ : Finset V} {m : V → ℕ} {v x₁ x₂ : V}
    (hC₁ : C₁ ⊆ U.erase v) (hC₂ : C₂ ⊆ U.erase v) (hdisj : Disjoint C₁ C₂)
    (hvU : v ∈ U) (hx₁ : x₁ ∈ C₁) (hx₂ : x₂ ∈ C₂)
    (hm₁ : 2 ≤ m x₁) (hm₂ : 2 ≤ m x₂)
    (h1 : ∃ P : G.Walk v x₁, P.IsPath ∧ ∀ z ∈ P.support, z ∈ insert v C₁)
    (h2 : HasTwoPathWeights G w (insert v C₂) v x₂) :
    ConfigC2 G w U m := by
  rcases h1 with ⟨P, hP, hPS⟩
  rcases h2 with ⟨Q₁, Q₂, hQ₁, hQ₂, hQ₁S, hQ₂S, hneQ⟩
  have hx₁U : x₁ ∈ U := Finset.mem_of_mem_erase (hC₁ hx₁)
  have hx₂U : x₂ ∈ U := Finset.mem_of_mem_erase (hC₂ hx₂)
  have hx12 : x₁ ≠ x₂ := fun heq => Finset.disjoint_left.mp hdisj hx₁ (heq ▸ hx₂)
  obtain ⟨hp1, hu1⟩ := glue_paths_across_cut hC₁ hC₂ hdisj hvU hP hQ₁ hPS hQ₁S
  obtain ⟨hp2, hu2⟩ := glue_paths_across_cut hC₁ hC₂ hdisj hvU hP hQ₂ hPS hQ₂S
  refine ⟨x₁, hx₁U, x₂, hx₂U, hx12, hm₁, hm₂,
    P.reverse.append Q₁, P.reverse.append Q₂, hp1, hp2, hu1, hu2, ?_⟩
  simp only [edgePathWeight_append, edgePathWeight_reverse]
  exact fun heq => hneQ (add_left_cancel heq)

end S1Graphs.ConnectedDeficitK3

/-! ### Module: CyclesMod3.PendantTailK3 -/



/-!
# Pendant-Tail Decomposition, Universal 3-Arc Triad, and `k = 3` Tail Transitions

General `L ≥ 1` pendant-path tail decomposition and deficit-closure lemmas over `ZMod 3`
(`Arxiv/2407.01198`):

1. **Pendant-tail decomposition (`PendantDecomp`):**
   - Exact internal-degree formulas `degIn_leaf_eq_one`, `degIn_internal_eq_two`,
     `degIn_core_nonroot`, and `degIn_core_root`.
   - Canonical simple tail subpaths `tailPath` (and `.reverse`) with exact support
     `{p k | a.val ≤ k.val ∧ k.val ≤ b.val}`.
2. **Universal 3-arc triad lemma (`three_arc_cycle_configC2`):**
   - Three internally disjoint simple paths `P_ab, P_bd, P_da` in `U` between vertices with
     `2 ≤ m` force `ConfigC2 G w U m` under `NoZeroEdgeCycle G w`.
3. **Main `L ≥ 1` pendant-tail transition theorems:**
   - `pendant_not_adj_leaf`, `pendant_only_adj_leaf_extend`, `pendant_only_adj_leaf_two_paths`,
     `pendant_skip_prev_configC2`, and `pendant_adj_prev_dichotomy`.
-/


namespace S1Graphs.PendantTailK3

open SimpleGraph
open S1Graphs.ConnectedDeficitK3

/-! ## 1. Pendant-Tail Decomposition, Degrees, and Tail Subpaths -/

/-- Decomposition of `C` into a core `V_core` rooted at `r = p 0 ∈ V_core` plus an induced
pendant path `p 0 — p 1 — ... — p L` whose vertices `p i` (`i ≠ 0`) lie outside `V_core` and
have no edges to `V_core \ {r}`. -/
def PendantDecomp {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (C V_core : Finset V) (r : V) (L : ℕ) (p : Fin (L + 1) → V) : Prop :=
  r ∈ V_core ∧
  Function.Injective p ∧
  p 0 = r ∧
  (∀ i : Fin (L + 1), i.val ≠ 0 → p i ∉ V_core) ∧
  C = V_core ∪ Finset.univ.image p ∧
  (∀ u ∈ V_core, u ≠ r → ∀ i : Fin (L + 1), i.val ≠ 0 → ¬ G.Adj u (p i)) ∧
  (∀ i j : Fin (L + 1), (i.val ≠ 0 ∨ j.val ≠ 0) →
    (G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val))

theorem core_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hd : PendantDecomp G C V_core r L p) : V_core ⊆ C := by
  intro u hu
  rw [hd.2.2.2.2.1]
  exact Finset.mem_union_left _ hu

theorem tail_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hd : PendantDecomp G C V_core r L p) (i : Fin (L + 1)) : p i ∈ C := by
  rw [hd.2.2.2.2.1]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem p (Finset.mem_univ i))

theorem leaf_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hd : PendantDecomp G C V_core r L p) : p ⟨L, Nat.lt_succ_self L⟩ ∈ C :=
  tail_mem hd ⟨L, Nat.lt_succ_self L⟩

theorem leaf_notMem_core {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hL : 1 ≤ L) (hd : PendantDecomp G C V_core r L p) :
    p ⟨L, Nat.lt_succ_self L⟩ ∉ V_core :=
  hd.2.2.2.1 ⟨L, Nat.lt_succ_self L⟩ (by simp; omega)

theorem filter_adj_leaf_eq_singleton {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hL : 1 ≤ L) (hd : PendantDecomp G C V_core r L p) :
    C.filter (G.Adj (p ⟨L, Nat.lt_succ_self L⟩)) = {p ⟨L - 1, by omega⟩} := by
  rcases hd with ⟨_, _, hp0, _, hC_eq, hno_cross, htail_adj⟩
  let idxL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
  let idxPrev : Fin (L + 1) := ⟨L - 1, by omega⟩
  have hL_ne : idxL.val ≠ 0 := by simp [idxL]; omega
  ext z
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hzC, hadj⟩
    rw [hC_eq, Finset.mem_union, Finset.mem_image] at hzC
    rcases hzC with hzCore | ⟨j, _, rfl⟩
    · by_cases hzr : z = r
      · rw [hzr, ← hp0] at hadj ⊢
        have hrel := (htail_adj idxL 0 (Or.inl hL_ne)).mp hadj
        have hzero : (0 : Fin (L + 1)) = idxPrev := by
          ext
          simp only [idxL, idxPrev, Fin.val_zero] at hrel ⊢
          omega
        exact congrArg p hzero
      · exact (hno_cross z hzCore hzr idxL hL_ne hadj.symm).elim
    · have hrel := (htail_adj idxL j (Or.inl hL_ne)).mp hadj
      have hj_lt : j.val < L + 1 := j.isLt
      have hj_eq : j = idxPrev := by
        ext
        simp only [idxL, idxPrev] at hrel ⊢
        omega
      exact congrArg p hj_eq
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [hC_eq]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem p (Finset.mem_univ idxPrev))
    · refine (htail_adj idxL idxPrev (Or.inl hL_ne)).mpr (Or.inr ?_)
      simp only [idxL, idxPrev]
      omega

/-- Leaf membership, non-core property, and `degIn G C leaf = 1` for `1 ≤ L`. -/
theorem degIn_leaf_eq_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hL : 1 ≤ L) (hd : PendantDecomp G C V_core r L p) :
    p ⟨L, Nat.lt_succ_self L⟩ ∈ C ∧
    p ⟨L, Nat.lt_succ_self L⟩ ∉ V_core ∧
    degIn G C (p ⟨L, Nat.lt_succ_self L⟩) = 1 := by
  refine ⟨leaf_mem hd, leaf_notMem_core hL hd, ?_⟩
  unfold degIn
  rw [filter_adj_leaf_eq_singleton hL hd, Finset.card_singleton]

/-- Every internal tail vertex `p ⟨j, _⟩` (`0 < j < L`) has `degIn G C = 2`. -/
theorem degIn_internal_eq_two {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hd : PendantDecomp G C V_core r L p) {j : ℕ} (hj0 : 0 < j) (hjL : j < L) :
    degIn G C (p ⟨j, by omega⟩) = 2 := by
  rcases hd with ⟨_, hp_inj, hp0, _, hC_eq, hno_cross, htail_adj⟩
  let idxJ : Fin (L + 1) := ⟨j, by omega⟩
  let idxPrev : Fin (L + 1) := ⟨j - 1, by omega⟩
  let idxNext : Fin (L + 1) := ⟨j + 1, by omega⟩
  have hj_ne : idxJ.val ≠ 0 := by simp [idxJ]; omega
  have hfilt : C.filter (G.Adj (p idxJ)) = {p idxPrev, p idxNext} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hzC, hadj⟩
      rw [hC_eq, Finset.mem_union, Finset.mem_image] at hzC
      rcases hzC with hzCore | ⟨k, _, rfl⟩
      · by_cases hzr : z = r
        · rw [hzr, ← hp0] at hadj ⊢
          have hrel := (htail_adj idxJ 0 (Or.inl hj_ne)).mp hadj
          left
          have hzero : (0 : Fin (L + 1)) = idxPrev := by
            ext
            simp only [idxJ, idxPrev, Fin.val_zero] at hrel ⊢
            omega
          exact congrArg p hzero
        · exact (hno_cross z hzCore hzr idxJ hj_ne hadj.symm).elim
      · have hrel := (htail_adj idxJ k (Or.inl hj_ne)).mp hadj
        rcases hrel with hnext | hprev
        · right
          have hk : k = idxNext := Fin.ext (by simp [idxJ, idxNext] at hnext ⊢; omega)
          exact congrArg p hk
        · left
          have hk : k = idxPrev := Fin.ext (by simp [idxJ, idxPrev] at hprev ⊢; omega)
          exact congrArg p hk
    · rintro (rfl | rfl)
      · refine ⟨?_, ?_⟩
        · rw [hC_eq]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem p (Finset.mem_univ idxPrev))
        · refine (htail_adj idxJ idxPrev (Or.inl hj_ne)).mpr (Or.inr ?_)
          simp only [idxJ, idxPrev]
          omega
      · refine ⟨?_, ?_⟩
        · rw [hC_eq]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem p (Finset.mem_univ idxNext))
        · exact (htail_adj idxJ idxNext (Or.inl hj_ne)).mpr (Or.inl (by simp [idxJ, idxNext]))
  have hne_pn : p idxPrev ≠ p idxNext := by
    intro heq
    have hidx := congrArg Fin.val (hp_inj heq)
    simp only [idxPrev, idxNext] at hidx
    omega
  unfold degIn
  rw [hfilt]
  simp [hne_pn]

/-- Non-root core vertices `u ∈ V_core \ {r}` have identical degree in `C` and `V_core`. -/
theorem degIn_core_nonroot {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {C V_core : Finset V} {r u : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hd : PendantDecomp G C V_core r L p) (hu : u ∈ V_core) (hur : u ≠ r) :
    degIn G C u = degIn G V_core u := by
  rcases hd with ⟨hr_core, _, hp0, _, hC_eq, hno_cross, _⟩
  unfold degIn
  congr 1
  ext z
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hzC, hadj⟩ => ⟨?_, hadj⟩, fun ⟨hzCore, hadj⟩ => ⟨?_, hadj⟩⟩
  · rw [hC_eq, Finset.mem_union, Finset.mem_image] at hzC
    rcases hzC with hzCore | ⟨i, _, rfl⟩
    · exact hzCore
    · by_cases hi0 : i.val = 0
      · have hi_eq : i = 0 := Fin.ext hi0
        rw [hi_eq, hp0]
        exact hr_core
      · exact (hno_cross u hu hur i hi0 hadj).elim
  · rw [hC_eq]
    exact Finset.mem_union_left _ hzCore

/-- For `1 ≤ L`, the root `r` gains exactly the single pendant neighbor `p 1` in `C`. -/
theorem degIn_core_root {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hL : 1 ≤ L) (hd : PendantDecomp G C V_core r L p) :
    degIn G C r = degIn G V_core r + 1 := by
  rcases hd with ⟨_, _, hp0, hp_not_core, hC_eq, _, htail_adj⟩
  let idx1 : Fin (L + 1) := ⟨1, by omega⟩
  have h1_ne : idx1.val ≠ 0 := by simp [idx1]
  have hfilt : C.filter (G.Adj r) = insert (p idx1) (V_core.filter (G.Adj r)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hzC, hadj⟩
      rw [hC_eq, Finset.mem_union, Finset.mem_image] at hzC
      rcases hzC with hzCore | ⟨j, _, rfl⟩
      · exact Or.inr ⟨hzCore, hadj⟩
      · by_cases hj0 : j.val = 0
        · have hj_eq : j = 0 := Fin.ext hj0
          rw [hj_eq, hp0] at hadj
          exact (G.ne_of_adj hadj rfl).elim
        · left
          rw [← hp0] at hadj
          have hrel := (htail_adj 0 j (Or.inr hj0)).mp hadj
          have hj1 : j = idx1 := Fin.ext (by simp [idx1] at hrel ⊢; omega)
          exact congrArg p hj1
    · rintro (rfl | ⟨hzCore, hadj⟩)
      · refine ⟨?_, ?_⟩
        · rw [hC_eq]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem p (Finset.mem_univ idx1))
        · rw [← hp0]
          exact (htail_adj 0 idx1 (Or.inr h1_ne)).mpr (Or.inl rfl)
      · refine ⟨?_, hadj⟩
        rw [hC_eq]
        exact Finset.mem_union_left _ hzCore
  have hnotMem : p idx1 ∉ V_core.filter (G.Adj r) := by
    rw [Finset.mem_filter]
    exact fun h => hp_not_core idx1 h1_ne h.1
  unfold degIn
  rw [hfilt]
  simp [hnotMem]

def tailPathAux {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (h : PendantDecomp G C V_core r L p) :
    (n : ℕ) → (a b : Fin (L + 1)) → a.val + n = b.val → G.Walk (p a) (p b)
  | 0, a, b, hsum =>
    have hab_eq : a = b := Fin.ext (by omega)
    hab_eq ▸ Walk.nil
  | n + 1, a, b, hsum =>
    let a' : Fin (L + 1) := ⟨a.val + 1, by omega⟩
    have hadj : G.Adj (p a) (p a') :=
      (h.2.2.2.2.2.2 a a' (Or.inr (Nat.succ_ne_zero a.val))).mpr (Or.inl rfl)
    Walk.cons hadj (tailPathAux h n a' b (by dsimp only [a']; omega))

theorem mem_tailPathAux_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (h : PendantDecomp G C V_core r L p) :
    ∀ (n : ℕ) (a b : Fin (L + 1)) (hsum : a.val + n = b.val) (z : V),
      z ∈ (tailPathAux h n a b hsum).support ↔
        ∃ k : Fin (L + 1), (a.val ≤ k.val ∧ k.val ≤ b.val) ∧ p k = z
  | 0, a, b, hsum, z => by
    have hab_eq : a = b := Fin.ext (by omega)
    subst hab_eq
    simp only [tailPathAux, Walk.support_nil, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨a, ⟨le_rfl, le_rfl⟩, rfl⟩
    · rintro ⟨k, ⟨hak, hka⟩, rfl⟩
      have hk : k = a := Fin.ext (le_antisymm hka hak)
      exact congrArg p hk
  | n + 1, a, b, hsum, z => by
    let a' : Fin (L + 1) := ⟨a.val + 1, by omega⟩
    have hsum' : a'.val + n = b.val := by dsimp only [a']; omega
    simp only [tailPathAux, Walk.support_cons, List.mem_cons]
    rw [mem_tailPathAux_support h n a' b hsum' z]
    constructor
    · rintro (rfl | ⟨k, ⟨ha'k, hkb⟩, rfl⟩)
      · exact ⟨a, ⟨le_rfl, by omega⟩, rfl⟩
      · exact ⟨k, ⟨by dsimp only [a'] at ha'k; omega, hkb⟩, rfl⟩
    · rintro ⟨k, ⟨hak, hkb⟩, rfl⟩
      by_cases hka : k.val = a.val
      · left
        exact congrArg p (Fin.ext hka)
      · right
        exact ⟨k, ⟨by dsimp only [a']; omega, hkb⟩, rfl⟩

theorem tailPathAux_isPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (h : PendantDecomp G C V_core r L p) :
    ∀ (n : ℕ) (a b : Fin (L + 1)) (hsum : a.val + n = b.val),
      (tailPathAux h n a b hsum).IsPath
  | 0, a, b, hsum => by
    have hab_eq : a = b := Fin.ext (by omega)
    subst hab_eq
    exact Walk.IsPath.nil
  | n + 1, a, b, hsum => by
    let a' : Fin (L + 1) := ⟨a.val + 1, by omega⟩
    have hsum' : a'.val + n = b.val := by dsimp only [a']; omega
    simp only [tailPathAux]
    rw [Walk.cons_isPath_iff]
    refine ⟨tailPathAux_isPath h n a' b hsum', ?_⟩
    rw [mem_tailPathAux_support h n a' b hsum' (p a)]
    rintro ⟨k, ⟨ha'k, _⟩, hpka⟩
    have hka : k.val = a.val := congrArg Fin.val (h.2.1 hpka)
    dsimp only [a'] at ha'k
    omega

/-- Simple subpath along the pendant tail from `p a` to `p b` (`a.val ≤ b.val`). -/
def tailPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (h : PendantDecomp G C V_core r L p) (a b : Fin (L + 1)) (hab : a.val ≤ b.val) :
    G.Walk (p a) (p b) :=
  tailPathAux h (b.val - a.val) a b (by omega)

theorem tailPath_isPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (h : PendantDecomp G C V_core r L p) (a b : Fin (L + 1)) (hab : a.val ≤ b.val) :
    (tailPath h a b hab).IsPath := by
  unfold tailPath
  exact tailPathAux_isPath h (b.val - a.val) a b (by omega)

@[simp]
theorem mem_tailPath_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (h : PendantDecomp G C V_core r L p) (a b : Fin (L + 1)) (hab : a.val ≤ b.val) (z : V) :
    z ∈ (tailPath h a b hab).support ↔
      ∃ k : Fin (L + 1), (a.val ≤ k.val ∧ k.val ≤ b.val) ∧ p k = z := by
  unfold tailPath
  exact mem_tailPathAux_support h (b.val - a.val) a b (by omega) z

theorem tailPath_support_set {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (h : PendantDecomp G C V_core r L p) (a b : Fin (L + 1)) (hab : a.val ≤ b.val) :
    {z : V | z ∈ (tailPath h a b hab).support} =
      {z : V | ∃ k : Fin (L + 1), (a.val ≤ k.val ∧ k.val ≤ b.val) ∧ p k = z} := by
  ext z
  exact mem_tailPath_support h a b hab z

theorem tailPath_reverse_isPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (h : PendantDecomp G C V_core r L p) (a b : Fin (L + 1)) (hab : a.val ≤ b.val) :
    (tailPath h a b hab).reverse.IsPath :=
  (tailPath_isPath h a b hab).reverse

@[simp]
theorem mem_tailPath_reverse_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (h : PendantDecomp G C V_core r L p) (a b : Fin (L + 1)) (hab : a.val ≤ b.val) (z : V) :
    z ∈ (tailPath h a b hab).reverse.support ↔
      ∃ k : Fin (L + 1), (a.val ≤ k.val ∧ k.val ≤ b.val) ∧ p k = z := by
  rw [Walk.support_reverse, List.mem_reverse, mem_tailPath_support]

/-! ## 2. Walk Gluing Helpers and Universal 3-Arc Triad Lemma -/

private lemma isPath_append_of_inter {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b c : V} {P : G.Walk a b} {Q : G.Walk b c}
    (hP : P.IsPath) (hQ : Q.IsPath)
    (hinter : ∀ z, z ∈ P.support → z ∈ Q.support → z = b) :
    (P.append Q).IsPath := by
  induction P with
  | nil =>
    simpa using hQ
  | @cons x y b hadj P' ih =>
    obtain ⟨hP', hxP'⟩ := (Walk.cons_isPath_iff hadj P').mp hP
    have hxb : x ≠ b := fun h => by
      subst h
      exact hxP' P'.end_mem_support
    have hPQ' : (P'.append Q).IsPath :=
      ih hP' hQ (fun z hzP' hzQ => hinter z (by simp [hzP']) hzQ)
    have hxPQ' : x ∉ (P'.append Q).support := by
      rw [Walk.mem_support_append_iff]
      rintro (hx_in_P' | hx_in_Q)
      · exact hxP' hx_in_P'
      · exact hxb (hinter x (by simp) hx_in_Q)
    simpa [Walk.cons_append] using
      (Walk.cons_isPath_iff hadj (P'.append Q)).mpr ⟨hPQ', hxPQ'⟩

private lemma mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V} {u v x y : V}
    {P : G.Walk u v} (hmem : s(x, y) ∈ P.edges) : x ∈ P.support ∧ y ∈ P.support := by
  induction P with
  | nil =>
    simp at hmem
  | @cons a b v hadj P' ih =>
    simp only [Walk.edges_cons, List.mem_cons] at hmem
    simp only [Walk.support_cons, List.mem_cons]
    rcases hmem with heq | hmem'
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl rfl, Or.inr P'.start_mem_support⟩
      · exact ⟨Or.inr P'.start_mem_support, Or.inl rfl⟩
    · obtain ⟨hx, hy⟩ := ih hmem'
      exact ⟨Or.inr hx, Or.inr hy⟩

private lemma zmod3_triad_sum_zero (w1 w2 w3 : ZMod 3)
    (h1 : w1 = w3 + w2) (h2 : w2 = w1 + w3) (h3 : w3 = w2 + w1) :
    w1 + w2 + w3 = 0 := by
  revert w1 w2 w3
  decide +kernel

private lemma zmod3_cauchy_davenport_sum (a1 a2 b1 b2 t : ZMod 3)
    (ha : a1 ≠ a2) (hb : b1 ≠ b2) :
    t = a1 + b1 ∨ t = a1 + b2 ∨ t = a2 + b1 ∨ t = a2 + b2 := by
  revert a1 a2 b1 b2 t
  decide +kernel

/-- **Universal 3-Arc Triad Lemma (`three_arc_cycle_configC2`):**
If three pairwise distinct vertices `a, b, d ∈ U` with `2 ≤ m` are joined by simple paths
`P_ab, P_bd, P_da` in `U` whose supports intersect only at shared endpoints, then
`NoZeroEdgeCycle G w` forces `ConfigC2 G w U m`. -/
theorem three_arc_cycle_configC2 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {U : Finset V} {m : V → ℕ} {a b d : V}
    (hno : NoZeroEdgeCycle G w)
    (haU : a ∈ U) (hbU : b ∈ U) (hdU : d ∈ U)
    (hab : a ≠ b) (hbd : b ≠ d) (hda : d ≠ a)
    (hma : 2 ≤ m a) (hmb : 2 ≤ m b) (hmd : 2 ≤ m d)
    {P_ab : G.Walk a b} {P_bd : G.Walk b d} {P_da : G.Walk d a}
    (hP_ab : P_ab.IsPath) (hP_bd : P_bd.IsPath) (hP_da : P_da.IsPath)
    (hU_ab : ∀ z ∈ P_ab.support, z ∈ U)
    (hU_bd : ∀ z ∈ P_bd.support, z ∈ U)
    (hU_da : ∀ z ∈ P_da.support, z ∈ U)
    (hinter_b : ∀ z, z ∈ P_ab.support → z ∈ P_bd.support → z = b)
    (hinter_d : ∀ z, z ∈ P_bd.support → z ∈ P_da.support → z = d)
    (hinter_a : ∀ z, z ∈ P_da.support → z ∈ P_ab.support → z = a) :
    ConfigC2 G w U m := by
  let P₁ : G.Walk a d := P_ab.append P_bd
  let P₂ : G.Walk a d := P_da.reverse
  have hP₁ : P₁.IsPath := isPath_append_of_inter hP_ab hP_bd hinter_b
  have hP₂ : P₂.IsPath := hP_da.reverse
  have hdisj_ad : ∀ z, z ∈ P₁.support → z ∈ P₂.support → z = a ∨ z = d := by
    intro z hz₁ hz₂
    rw [Walk.mem_support_append_iff] at hz₁
    rw [Walk.support_reverse, List.mem_reverse] at hz₂
    rcases hz₁ with hz_ab | hz_bd
    · exact Or.inl (hinter_a z hz₂ hz_ab)
    · exact Or.inr (hinter_d z hz_bd hz₂)
  have hne_edges : P₁.edges ≠ P₂.edges := by
    intro heq
    cases P_bd with
    | nil => exact hbd rfl
    | @cons _ w' _ hadj_bw rest =>
      have hmem1 : s(b, w') ∈ P₁.edges := by
        simp [P₁, Walk.edges_append]
      rw [heq] at hmem1
      have hb_in_P₂ : b ∈ P₂.support := (mem_support_of_mem_edges hmem1).1
      rw [Walk.support_reverse, List.mem_reverse] at hb_in_P₂
      exact hbd (hinter_d b (by simp) hb_in_P₂)
  obtain ⟨hcyc, hcyc_sum⟩ :=
    two_disjoint_paths_isCycle_and_weight hP₁ hP₂ hda.symm hdisj_ad hne_edges w
  have hsum_ne :
      edgePathWeight w P_ab + edgePathWeight w P_bd + edgePathWeight w P_da ≠ 0 := by
    intro hz
    apply hno a (P₁.append P₂.reverse) hcyc
    rw [hcyc_sum]
    change edgePathWeight w P₁ + edgePathWeight w P₂ = 0
    simp only [P₁, P₂, edgePathWeight_append, edgePathWeight_reverse]
    exact hz
  let Q_ab : G.Walk a b := P_da.reverse.append P_bd.reverse
  have hQ_ab : Q_ab.IsPath := by
    refine isPath_append_of_inter hP_da.reverse hP_bd.reverse (fun z hz1 hz2 => ?_)
    rw [Walk.support_reverse, List.mem_reverse] at hz1 hz2
    exact hinter_d z hz2 hz1
  have hU_Qab : ∀ z ∈ Q_ab.support, z ∈ U := by
    intro z hz
    simp only [Q_ab, Walk.mem_support_append_iff, Walk.support_reverse,
      List.mem_reverse] at hz
    rcases hz with hz | hz
    · exact hU_da z hz
    · exact hU_bd z hz
  by_cases hne1 : edgePathWeight w P_ab ≠ edgePathWeight w Q_ab
  · exact ⟨a, haU, b, hbU, hab, hma, hmb, P_ab, Q_ab, hP_ab, hQ_ab, hU_ab, hU_Qab, hne1⟩
  let Q_bd : G.Walk b d := P_ab.reverse.append P_da.reverse
  have hQ_bd : Q_bd.IsPath := by
    refine isPath_append_of_inter hP_ab.reverse hP_da.reverse (fun z hz1 hz2 => ?_)
    rw [Walk.support_reverse, List.mem_reverse] at hz1 hz2
    exact hinter_a z hz2 hz1
  have hU_Qbd : ∀ z ∈ Q_bd.support, z ∈ U := by
    intro z hz
    simp only [Q_bd, Walk.mem_support_append_iff, Walk.support_reverse,
      List.mem_reverse] at hz
    rcases hz with hz | hz
    · exact hU_ab z hz
    · exact hU_da z hz
  by_cases hne2 : edgePathWeight w P_bd ≠ edgePathWeight w Q_bd
  · exact ⟨b, hbU, d, hdU, hbd, hmb, hmd, P_bd, Q_bd, hP_bd, hQ_bd, hU_bd, hU_Qbd, hne2⟩
  let Q_da : G.Walk d a := P_bd.reverse.append P_ab.reverse
  have hQ_da : Q_da.IsPath := by
    refine isPath_append_of_inter hP_bd.reverse hP_ab.reverse (fun z hz1 hz2 => ?_)
    rw [Walk.support_reverse, List.mem_reverse] at hz1 hz2
    exact hinter_b z hz2 hz1
  have hU_Qda : ∀ z ∈ Q_da.support, z ∈ U := by
    intro z hz
    simp only [Q_da, Walk.mem_support_append_iff, Walk.support_reverse,
      List.mem_reverse] at hz
    rcases hz with hz | hz
    · exact hU_bd z hz
    · exact hU_ab z hz
  by_cases hne3 : edgePathWeight w P_da ≠ edgePathWeight w Q_da
  · exact ⟨d, hdU, a, haU, hda, hmd, hma, P_da, Q_da, hP_da, hQ_da, hU_da, hU_Qda, hne3⟩
  rw [not_ne_iff] at hne1 hne2 hne3
  simp only [Q_ab, Q_bd, Q_da, edgePathWeight_append,
    edgePathWeight_reverse] at hne1 hne2 hne3
  exact (hsum_ne (zmod3_triad_sum_zero _ _ _ hne1 hne2 hne3)).elim

/-! ## 3. Main `L ≥ 1` Pendant-Tail Transition Theorems -/

/-- If `v` is non-adjacent to the pendant leaf `p L`, then `3 ≤ m leaf ≤ m v` yields
`ConfigB U m`. -/
theorem pendant_not_adj_leaf {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U C V_core : Finset V} {m : V → ℕ} {v r : V}
    {L : ℕ} {p : Fin (L + 1) → V}
    (hL : 1 ≤ L) (hd : PendantDecomp G C V_core r L p)
    (hC_sub : C ⊆ U.erase v) (hvU : v ∈ U) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u))
    (hnadj : ¬ G.Adj v (p ⟨L, Nat.lt_succ_self L⟩)) :
    ConfigB U m := by
  let leaf := p ⟨L, Nat.lt_succ_self L⟩
  obtain ⟨hleafC, _, hleaf_deg⟩ := degIn_leaf_eq_one hL hd
  have hleafE : leaf ∈ U.erase v := hC_sub hleafC
  have hleafU : leaf ∈ U := Finset.mem_of_mem_erase hleafE
  have hleaf_ne : leaf ≠ v := (Finset.mem_erase.mp hleafE).1
  have h4 := hdeg leaf hleafC
  change 4 ≤ degIn G C (p ⟨L, Nat.lt_succ_self L⟩) +
    (if G.Adj v (p ⟨L, Nat.lt_succ_self L⟩) then m leaf + 1 else m leaf) at h4
  simp only [hleaf_deg, hnadj, ↓reduceIte] at h4
  have hm_leaf : 3 ≤ m leaf := by omega
  exact ⟨v, hvU, leaf, hleafU, hleaf_ne.symm,
    le_trans hm_leaf (hvmax leaf hleafU), hm_leaf⟩

/-- If `v` attaches inside `C = U.erase v` exclusively to `leaf = p L`, then `U` decomposes as
a pendant tail of length `L + 1` over the same core `(V_core, r)`. -/
theorem pendant_only_adj_leaf_extend {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U C V_core : Finset V} {v r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hd : PendantDecomp G C V_core r L p) (hvU : v ∈ U)
    (hadj_leaf : G.Adj v (p ⟨L, Nat.lt_succ_self L⟩))
    (honly : ∀ z ∈ C, G.Adj v z → z = p ⟨L, Nat.lt_succ_self L⟩)
    (hCE : C = U.erase v) :
    ∃ p' : Fin (L + 2) → V, PendantDecomp G U V_core r (L + 1) p' := by
  have hv_notC : v ∉ C := by
    rw [hCE]
    exact fun h => (Finset.mem_erase.mp h).1 rfl
  have hcore_sub : V_core ⊆ C := core_subset hd
  have htail_C : ∀ k : Fin (L + 1), p k ∈ C := tail_mem hd
  rcases hd with ⟨hr_core, hp_inj, hp0, hp_not_core, hC_eq, hno_cross, htail_adj⟩
  let p' : Fin (L + 2) → V := fun i => if hi : i.val < L + 1 then p ⟨i.val, hi⟩ else v
  refine ⟨p', hr_core, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [p'] at hij
    by_cases hi : i.val < L + 1 <;> by_cases hj : j.val < L + 1
    · simp only [hi, hj, ↓reduceDIte] at hij
      have hidx : (⟨i.val, hi⟩ : Fin (L + 1)) = ⟨j.val, hj⟩ := hp_inj hij
      have hval : i.val = j.val := congrArg (Fin.val : Fin (L + 1) → ℕ) hidx
      exact Fin.ext hval
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact (hv_notC (hij ▸ htail_C ⟨i.val, hi⟩)).elim
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact (hv_notC (hij.symm ▸ htail_C ⟨j.val, hj⟩)).elim
    · exact Fin.ext (by omega)
  · have h0 : (0 : Fin (L + 2)).val < L + 1 := by simp
    dsimp only [p']
    simp only [h0, ↓reduceDIte]
    have hfin0 : (⟨(0 : Fin (L + 2)).val, h0⟩ : Fin (L + 1)) = 0 := Fin.ext (by simp)
    rw [hfin0]
    exact hp0
  · intro i hi0
    dsimp only [p']
    by_cases hi : i.val < L + 1
    · simp only [hi, ↓reduceDIte]
      exact hp_not_core ⟨i.val, hi⟩ hi0
    · simp only [hi, ↓reduceDIte]
      exact fun hv_core => hv_notC (hcore_sub hv_core)
  · ext z
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hzU
      by_cases hzv : z = v
      · right
        refine ⟨⟨L + 1, Nat.lt_succ_self (L + 1)⟩, ?_⟩
        simp [p', hzv]
      · have hzC : z ∈ C := by
          rw [hCE]
          exact Finset.mem_erase.mpr ⟨hzv, hzU⟩
        rw [hC_eq, Finset.mem_union, Finset.mem_image] at hzC
        rcases hzC with hzCore | ⟨k, _, rfl⟩
        · exact Or.inl hzCore
        · right
          have hk_lt : k.val < L + 1 := k.isLt
          refine ⟨⟨k.val, Nat.lt_succ_of_lt hk_lt⟩, ?_⟩
          dsimp only [p']
          simp only [hk_lt, ↓reduceDIte]
    · rintro (hzCore | ⟨i, rfl⟩)
      · have hzC : z ∈ C := hcore_sub hzCore
        rw [hCE] at hzC
        exact Finset.mem_of_mem_erase hzC
      · dsimp only [p']
        by_cases hi : i.val < L + 1
        · simp only [hi, ↓reduceDIte]
          have hzC : p ⟨i.val, hi⟩ ∈ C := htail_C ⟨i.val, hi⟩
          rw [hCE] at hzC
          exact Finset.mem_of_mem_erase hzC
        · simp only [hi, ↓reduceDIte]
          exact hvU
  · intro u hu hur i hi0
    dsimp only [p']
    by_cases hi : i.val < L + 1
    · simp only [hi, ↓reduceDIte]
      exact hno_cross u hu hur ⟨i.val, hi⟩ hi0
    · simp only [hi, ↓reduceDIte]
      intro huv
      have hu_eq : u = p ⟨L, Nat.lt_succ_self L⟩ := honly u (hcore_sub hu) huv.symm
      by_cases hL0 : L = 0
      · subst hL0
        exact hur (hu_eq.trans hp0)
      · exact hp_not_core ⟨L, Nat.lt_succ_self L⟩ hL0 (hu_eq ▸ hu)
  · intro i j hij0
    dsimp only [p']
    by_cases hi : i.val < L + 1 <;> by_cases hj : j.val < L + 1
    · simp only [hi, hj, ↓reduceDIte]
      exact htail_adj ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij0
    · simp only [hi, hj, ↓reduceDIte]
      have hj_eq : j.val = L + 1 := by omega
      constructor
      · intro hadj
        have hpeq := honly (p ⟨i.val, hi⟩) (htail_C ⟨i.val, hi⟩) hadj.symm
        have hidx : (⟨i.val, hi⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ := hp_inj hpeq
        have hival : i.val = L := congrArg Fin.val hidx
        exact Or.inl (by omega)
      · intro hrel
        have hival : i.val = L := by omega
        have hfin : (⟨i.val, hi⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext hival
        rw [hfin]
        exact hadj_leaf.symm
    · simp only [hi, hj, ↓reduceDIte]
      have hi_eq : i.val = L + 1 := by omega
      constructor
      · intro hadj
        have hpeq := honly (p ⟨j.val, hj⟩) (htail_C ⟨j.val, hj⟩) hadj
        have hidx : (⟨j.val, hj⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ := hp_inj hpeq
        have hjval : j.val = L := congrArg Fin.val hidx
        exact Or.inr (by omega)
      · intro hrel
        have hjval : j.val = L := by omega
        have hfin : (⟨j.val, hj⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext hjval
        rw [hfin]
        exact hadj_leaf
    · simp only [hi, hj, ↓reduceDIte]
      have hi_eq : i.val = L + 1 := by omega
      have hj_eq : j.val = L + 1 := by omega
      exact ⟨fun h => (G.ne_of_adj h rfl).elim, fun h => by omega⟩

/-- Prepending `v — p L — ... — p 0 = r` transports `HasTwoPathWeights G w V_core r x₁` to
`HasTwoPathWeights G w (insert v C) v x₁` for every `L : ℕ` (including `L = 0`). -/
theorem pendant_only_adj_leaf_two_paths {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {C V_core : Finset V} {v r x₁ : V}
    {L : ℕ} {p : Fin (L + 1) → V}
    (hd : PendantDecomp G C V_core r L p) (hvC : v ∉ C)
    (hadj_leaf : G.Adj v (p ⟨L, Nat.lt_succ_self L⟩))
    (_hx₁ : x₁ ∈ V_core) (_hx₁r : x₁ ≠ r)
    (htwo : HasTwoPathWeights G w V_core r x₁) :
    HasTwoPathWeights G w (insert v C) v x₁ := by
  have hcore_sub : V_core ⊆ C := core_subset hd
  have htail_C : ∀ k : Fin (L + 1), p k ∈ C := tail_mem hd
  have hp0 : p 0 = r := hd.2.2.1
  subst hp0
  let idxL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
  have h0L : (0 : Fin (L + 1)).val ≤ idxL.val := by simp
  let T₀ : G.Walk (p idxL) (p 0) := (tailPath hd 0 idxL h0L).reverse
  have hT₀_path : T₀.IsPath := tailPath_reverse_isPath hd 0 idxL h0L
  have hv_not_T₀ : v ∉ T₀.support := by
    intro hmem
    rcases (mem_tailPath_reverse_support hd 0 idxL h0L v).mp hmem with ⟨k, _, hk_eq⟩
    exact hvC (hk_eq ▸ htail_C k)
  let T : G.Walk v (p 0) := Walk.cons hadj_leaf T₀
  have hT_path : T.IsPath := (Walk.cons_isPath_iff hadj_leaf T₀).mpr ⟨hT₀_path, hv_not_T₀⟩
  rcases htwo with ⟨P₁, P₂, hP₁, hP₂, hP₁_core, hP₂_core, hne⟩
  have hinter : ∀ (P : G.Walk (p 0) x₁), (∀ z ∈ P.support, z ∈ V_core) →
      ∀ z, z ∈ T.support → z ∈ P.support → z = p 0 := by
    intro P hP_core z hzT hzP
    have hzCore : z ∈ V_core := hP_core z hzP
    simp only [T, Walk.support_cons, List.mem_cons] at hzT
    rcases hzT with rfl | hzT₀
    · exact (hvC (hcore_sub hzCore)).elim
    · rcases (mem_tailPath_reverse_support hd 0 idxL h0L z).mp hzT₀ with ⟨k, _, rfl⟩
      by_cases hk0 : k.val = 0
      · exact congrArg p (Fin.ext hk0)
      · exact (hd.2.2.2.1 k hk0 hzCore).elim
  have hsupp : ∀ (P : G.Walk (p 0) x₁), (∀ z ∈ P.support, z ∈ V_core) →
      ∀ z ∈ (T.append P).support, z ∈ insert v C := by
    intro P hP_core z hz
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with hzT | hzP
    · simp only [T, Walk.support_cons, List.mem_cons] at hzT
      rcases hzT with rfl | hzT₀
      · exact Finset.mem_insert_self _ C
      · rcases (mem_tailPath_reverse_support hd 0 idxL h0L z).mp hzT₀ with ⟨k, _, rfl⟩
        exact Finset.mem_insert_of_mem (htail_C k)
    · exact Finset.mem_insert_of_mem (hcore_sub (hP_core z hzP))
  refine ⟨T.append P₁, T.append P₂,
    isPath_append_of_inter hT_path hP₁ (hinter P₁ hP₁_core),
    isPath_append_of_inter hT_path hP₂ (hinter P₂ hP₂_core),
    hsupp P₁ hP₁_core, hsupp P₂ hP₂_core, ?_⟩
  simp only [edgePathWeight_append]
  exact fun h => hne (add_left_cancel h)

/-- If `2 ≤ L`, `V_core` is connected, `v` is adjacent to `leaf` and to at least one other
vertex in `C`, and `v` skips `prev = p (L - 1)`, then `(v, leaf, prev)` closes via
`three_arc_cycle_configC2` to yield `ConfigC2 G w U m`. -/
theorem pendant_skip_prev_configC2 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C V_core : Finset V} {m : V → ℕ}
    {v r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hL : 2 ≤ L) (hd : PendantDecomp G C V_core r L p)
    (hcore_conn : IsConnSet G V_core)
    (hC_sub : C ⊆ U.erase v) (hvU : v ∈ U) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u))
    (hno : NoZeroEdgeCycle G w)
    (hadj_leaf : G.Adj v (p ⟨L, Nat.lt_succ_self L⟩))
    (hnadj_prev : ¬ G.Adj v (p ⟨L - 1, by omega⟩))
    (hex : ∃ z ∈ C, z ≠ p ⟨L, Nat.lt_succ_self L⟩ ∧ G.Adj v z) :
    ConfigC2 G w U m := by
  let idxL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
  let idxPrev : Fin (L + 1) := ⟨L - 1, by omega⟩
  let leaf := p idxL
  let prev := p idxPrev
  change G.Adj v leaf at hadj_leaf
  change ¬ G.Adj v prev at hnadj_prev
  have hL1 : 1 ≤ L := by omega
  obtain ⟨hleafC, hleaf_not_core, hleaf_deg⟩ := degIn_leaf_eq_one hL1 hd
  change leaf ∈ C at hleafC
  change leaf ∉ V_core at hleaf_not_core
  change degIn G C leaf = 1 at hleaf_deg
  have hprevC : prev ∈ C := tail_mem hd idxPrev
  have hprev_deg : degIn G C prev = 2 := degIn_internal_eq_two hd (by omega) (by omega)
  have hleafU : leaf ∈ U := Finset.mem_of_mem_erase (hC_sub hleafC)
  have hprevU : prev ∈ U := Finset.mem_of_mem_erase (hC_sub hprevC)
  have hv_ne_leaf : v ≠ leaf := ((Finset.mem_erase.mp (hC_sub hleafC)).1).symm
  have hv_ne_prev : v ≠ prev := ((Finset.mem_erase.mp (hC_sub hprevC)).1).symm
  have hleaf_ne_prev : leaf ≠ prev := fun heq => by
    have hval := congrArg Fin.val (hd.2.1 heq)
    simp only [idxL, idxPrev] at hval
    omega
  have hm_leaf : 2 ≤ m leaf := by
    have h4 := hdeg leaf hleafC
    simp only [hleaf_deg, hadj_leaf, ↓reduceIte] at h4
    omega
  have hm_prev : 2 ≤ m prev := by
    have h4 := hdeg prev hprevC
    simp only [hprev_deg, hnadj_prev, ↓reduceIte] at h4
    omega
  have hm_v : 2 ≤ m v := le_trans hm_leaf (hvmax leaf hleafU)
  have hadj_lp : G.Adj leaf prev :=
    (hd.2.2.2.2.2.2 idxL idxPrev (Or.inl (by simp [idxL]; omega))).mpr
      (Or.inr (by simp [idxL, idxPrev]; omega))
  have hex_walk : ∃ W : G.Walk v prev,
      ∀ u ∈ W.support, u ∈ insert v (C.erase leaf) := by
    rcases hex with ⟨z, hzC, hz_ne, hvz⟩
    have hz_in_union : z ∈ V_core ∪ Finset.univ.image p := hd.2.2.2.2.1 ▸ hzC
    rw [Finset.mem_union, Finset.mem_image] at hz_in_union
    rcases hz_in_union with hzCore | ⟨k, _, rfl⟩
    · obtain ⟨Q₀, _, hQ₀_core⟩ := hcore_conn.2 z hzCore r hd.1
      let Q₁ : G.Walk z (p 0) := hd.2.2.1 ▸ Q₀
      have hQ₁_core : ∀ u ∈ Q₁.support, u ∈ V_core := by
        have hp0 : p 0 = r := hd.2.2.1
        subst hp0
        exact hQ₀_core
      have h0P : (0 : Fin (L + 1)).val ≤ idxPrev.val := by simp
      let T : G.Walk (p 0) prev := tailPath hd 0 idxPrev h0P
      refine ⟨Walk.cons hvz (Q₁.append T), ?_⟩
      intro u hu
      simp only [Walk.support_cons, Walk.mem_support_append_iff, List.mem_cons] at hu
      rcases hu with rfl | huQ | huT
      · exact Finset.mem_insert_self _ _
      · have huCore : u ∈ V_core := hQ₁_core u huQ
        have hu_ne_leaf : u ≠ leaf := fun h => by
          rw [h] at huCore
          exact hleaf_not_core huCore
        exact Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hu_ne_leaf, core_subset hd huCore⟩)
      · rcases (mem_tailPath_support hd 0 idxPrev h0P u).mp huT with ⟨j, ⟨_, hj_le⟩, rfl⟩
        have hj_ne : p j ≠ leaf := fun h => by
          have hval := congrArg Fin.val (hd.2.1 h)
          simp only [idxL, idxPrev] at hval hj_le
          omega
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj_ne, tail_mem hd j⟩)
    · have hk_lt : k.val < L := by
        have hk_isLt : k.val < L + 1 := k.isLt
        have hk_ne : k.val ≠ L := fun h => hz_ne (congrArg p (Fin.ext h))
        omega
      let T : G.Walk (p k) prev := tailPath hd k idxPrev (by simp [idxPrev]; omega)
      refine ⟨Walk.cons hvz T, ?_⟩
      intro u hu
      simp only [Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | huT
      · exact Finset.mem_insert_self _ _
      · have huT' : u ∈ (tailPath hd k idxPrev (by simp [idxPrev]; omega)).support := huT
        rw [mem_tailPath_support] at huT'
        rcases huT' with ⟨j, ⟨_, hj_le⟩, rfl⟩
        have hj_ne : p j ≠ leaf := fun h => by
          have hval := congrArg Fin.val (hd.2.1 h)
          simp only [idxL, idxPrev] at hval hj_le
          omega
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj_ne, tail_mem hd j⟩)
  obtain ⟨W, hW_supp⟩ := hex_walk
  let P_pv : G.Walk prev v := W.bypass.reverse
  have hP_pv_avoid : ∀ u ∈ P_pv.support, u ∈ insert v (C.erase leaf) := by
    intro u hu
    rw [Walk.support_reverse, List.mem_reverse] at hu
    exact hW_supp u (W.support_bypass_subset_support hu)
  have hleaf_not_pv : leaf ∉ P_pv.support := by
    intro hm
    have hmem := hP_pv_avoid leaf hm
    rw [Finset.mem_insert, Finset.mem_erase] at hmem
    rcases hmem with hlv | ⟨hll, _⟩
    · exact hv_ne_leaf hlv.symm
    · exact hll rfl
  refine three_arc_cycle_configC2 hno hvU hleafU hprevU hv_ne_leaf hleaf_ne_prev
    hv_ne_prev.symm hm_v hm_leaf hm_prev hadj_leaf.isPath_toWalk hadj_lp.isPath_toWalk
    W.bypass_isPath.reverse ?_ ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact hvU
    · exact hleafU
  · intro u hu
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact hleafU
    · exact hprevU
  · intro u hu
    have hmem := hP_pv_avoid u hu
    rw [Finset.mem_insert, Finset.mem_erase] at hmem
    rcases hmem with rfl | ⟨_, huC⟩
    · exact hvU
    · exact Finset.mem_of_mem_erase (hC_sub huC)
  · intro u hu1 hu2
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hu1 hu2
    rcases hu1 with rfl | rfl
    · rcases hu2 with hvl | hvp
      · exact (hv_ne_leaf hvl).elim
      · exact (hv_ne_prev hvp).elim
    · rfl
  · intro u hu1 hu2
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hu1
    rcases hu1 with rfl | rfl
    · exact (hleaf_not_pv hu2).elim
    · rfl
  · intro u hu1 hu2
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hu2
    rcases hu2 with rfl | rfl
    · rfl
    · exact (hleaf_not_pv hu1).elim

/-- **Adjacent-to-`prev` dichotomy (`pendant_adj_prev_dichotomy`):**
When `1 ≤ L`, `G.Adj v leaf`, and `G.Adj v prev`:
1. Either `ConfigC2 G w U m` holds (on `(v, leaf)`), or some `u_star ∈ {v, leaf}` satisfies
   `2 ≤ m u_star` and `HasTwoPathWeights G w {v, leaf, prev} u_star prev`.
2. Consequently, if some `x₁ ∈ V_core \ {r}` has `1 ≤ m x₁` and
   `HasTwoPathWeights G w V_core r x₁`, then `ConfigC2 G w U m ∨ ConfigC3 G w U m`. -/
theorem pendant_adj_prev_dichotomy {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C V_core : Finset V} {m : V → ℕ}
    {v r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hL : 1 ≤ L) (hd : PendantDecomp G C V_core r L p)
    (hC_sub : C ⊆ U.erase v) (hvU : v ∈ U) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u))
    (hno : NoZeroEdgeCycle G w)
    (hadj_leaf : G.Adj v (p ⟨L, Nat.lt_succ_self L⟩))
    (hadj_prev : G.Adj v (p ⟨L - 1, by omega⟩)) :
    (ConfigC2 G w U m ∨
      ∃ u_star ∈ ({v, p ⟨L, Nat.lt_succ_self L⟩} : Finset V),
        2 ≤ m u_star ∧
        HasTwoPathWeights G w {v, p ⟨L, Nat.lt_succ_self L⟩, p ⟨L - 1, by omega⟩}
          u_star (p ⟨L - 1, by omega⟩)) ∧
    ((∃ x₁ ∈ V_core, x₁ ≠ r ∧ 1 ≤ m x₁ ∧ HasTwoPathWeights G w V_core r x₁) →
      ConfigC2 G w U m ∨ ConfigC3 G w U m) := by
  let idxL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
  let idxPrev : Fin (L + 1) := ⟨L - 1, by omega⟩
  let leaf := p idxL
  let prev := p idxPrev
  let tri : Finset V := {v, leaf, prev}
  change G.Adj v leaf at hadj_leaf
  change G.Adj v prev at hadj_prev
  obtain ⟨hleafC, hleaf_not_core, hleaf_deg⟩ := degIn_leaf_eq_one hL hd
  change leaf ∈ C at hleafC
  change leaf ∉ V_core at hleaf_not_core
  change degIn G C leaf = 1 at hleaf_deg
  have hprevC : prev ∈ C := tail_mem hd idxPrev
  have hleafU : leaf ∈ U := Finset.mem_of_mem_erase (hC_sub hleafC)
  have hprevU : prev ∈ U := Finset.mem_of_mem_erase (hC_sub hprevC)
  have hv_ne_leaf : v ≠ leaf := ((Finset.mem_erase.mp (hC_sub hleafC)).1).symm
  have hv_ne_prev : v ≠ prev := ((Finset.mem_erase.mp (hC_sub hprevC)).1).symm
  have hleaf_ne_prev : leaf ≠ prev := fun heq => by
    have hval := congrArg Fin.val (hd.2.1 heq)
    simp only [idxL, idxPrev] at hval
    omega
  have hm_leaf : 2 ≤ m leaf := by
    have h4 := hdeg leaf hleafC
    simp only [hleaf_deg, hadj_leaf, ↓reduceIte] at h4
    omega
  have hm_v : 2 ≤ m v := le_trans hm_leaf (hvmax leaf hleafU)
  have hadj_lp : G.Adj leaf prev :=
    (hd.2.2.2.2.2.2 idxL idxPrev (Or.inl (by simp [idxL]; omega))).mpr
      (Or.inr (by simp [idxL, idxPrev]; omega))
  have htri_v : v ∈ tri := by simp [tri]
  have htri_l : leaf ∈ tri := by simp [tri]
  have htri_p : prev ∈ tri := by simp [tri]
  have htri_sub : tri ⊆ U := by
    intro z hz
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hvU
    · exact hleafU
    · exact hprevU
  have hcyc_ne : w s(leaf, prev) + w s(v, leaf) + w s(v, prev) ≠ 0 := by
    intro hsum
    let cyc : G.Walk v v :=
      Walk.cons hadj_leaf ((Walk.cons hadj_lp Walk.nil).concat hadj_prev.symm)
    have hv_not_lp : v ∉ (Walk.cons hadj_lp Walk.nil).support := by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro (h1 | h2)
      · exact hv_ne_leaf h1
      · exact hv_ne_prev h2
    have hcyc : cyc.IsCycle :=
      cons_concat_isCycle hadj_lp.isPath_toWalk hleaf_ne_prev hv_not_lp
        hadj_leaf hadj_prev.symm
    have heq : (cyc.edges.map w).sum = 0 := by
      rw [sum_edges_cons_concat]
      have hsp : s(prev, v) = s(v, prev) := Sym2.eq_swap
      simp only [edgePathWeight_cons, edgePathWeight_nil, add_zero, hsp]
      exact hsum
    exact hno v cyc hcyc heq
  have hpart1 : ConfigC2 G w U m ∨
      ∃ u_star ∈ ({v, leaf} : Finset V),
        2 ≤ m u_star ∧ HasTwoPathWeights G w tri u_star prev := by
    let P_vl1 : G.Walk v leaf := Walk.cons hadj_leaf Walk.nil
    let P_vl2 : G.Walk v leaf := Walk.cons hadj_prev (Walk.cons hadj_lp.symm Walk.nil)
    have hP_vl2 : P_vl2.IsPath := by
      rw [Walk.cons_isPath_iff]
      refine ⟨hadj_lp.symm.isPath_toWalk, ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro (h1 | h2)
      · exact hv_ne_prev h1
      · exact hv_ne_leaf h2
    have hU_vl1 : ∀ z ∈ P_vl1.support, z ∈ U := by
      intro z hz
      simp only [P_vl1, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hvU
      · exact hleafU
    have hU_vl2 : ∀ z ∈ P_vl2.support, z ∈ U := by
      intro z hz
      simp only [P_vl2, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact hvU
      · exact hprevU
      · exact hleafU
    by_cases hne_vl : edgePathWeight w P_vl1 ≠ edgePathWeight w P_vl2
    · exact Or.inl ⟨v, hvU, leaf, hleafU, hv_ne_leaf, hm_v, hm_leaf,
        P_vl1, P_vl2, hadj_leaf.isPath_toWalk, hP_vl2, hU_vl1, hU_vl2, hne_vl⟩
    let P_vp1 : G.Walk v prev := Walk.cons hadj_prev Walk.nil
    let P_vp2 : G.Walk v prev := Walk.cons hadj_leaf (Walk.cons hadj_lp Walk.nil)
    have hP_vp2 : P_vp2.IsPath := by
      rw [Walk.cons_isPath_iff]
      refine ⟨hadj_lp.isPath_toWalk, ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro (h1 | h2)
      · exact hv_ne_leaf h1
      · exact hv_ne_prev h2
    have htri_vp1 : ∀ z ∈ P_vp1.support, z ∈ tri := by
      intro z hz
      simp only [P_vp1, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact htri_v
      · exact htri_p
    have htri_vp2 : ∀ z ∈ P_vp2.support, z ∈ tri := by
      intro z hz
      simp only [P_vp2, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact htri_v
      · exact htri_l
      · exact htri_p
    by_cases hne_vp : edgePathWeight w P_vp1 ≠ edgePathWeight w P_vp2
    · exact Or.inr ⟨v, by simp, hm_v, P_vp1, P_vp2,
        hadj_prev.isPath_toWalk, hP_vp2, htri_vp1, htri_vp2, hne_vp⟩
    let P_lp1 : G.Walk leaf prev := Walk.cons hadj_lp Walk.nil
    let P_lp2 : G.Walk leaf prev := Walk.cons hadj_leaf.symm (Walk.cons hadj_prev Walk.nil)
    have hP_lp2 : P_lp2.IsPath := by
      rw [Walk.cons_isPath_iff]
      refine ⟨hadj_prev.isPath_toWalk, ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro (h1 | h2)
      · exact hv_ne_leaf h1.symm
      · exact hleaf_ne_prev h2
    have htri_lp1 : ∀ z ∈ P_lp1.support, z ∈ tri := by
      intro z hz
      simp only [P_lp1, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact htri_l
      · exact htri_p
    have htri_lp2 : ∀ z ∈ P_lp2.support, z ∈ tri := by
      intro z hz
      simp only [P_lp2, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact htri_l
      · exact htri_v
      · exact htri_p
    by_cases hne_lp : edgePathWeight w P_lp1 ≠ edgePathWeight w P_lp2
    · exact Or.inr ⟨leaf, by simp, hm_leaf, P_lp1, P_lp2,
        hadj_lp.isPath_toWalk, hP_lp2, htri_lp1, htri_lp2, hne_lp⟩
    rw [not_ne_iff] at hne_vl hne_vp hne_lp
    have hslp : s(prev, leaf) = s(leaf, prev) := Sym2.eq_swap
    have hsvl : s(leaf, v) = s(v, leaf) := Sym2.eq_swap
    simp only [P_vl1, P_vl2, P_vp1, P_vp2, P_lp1, P_lp2, edgePathWeight_cons,
      edgePathWeight_nil, add_zero] at hne_vl hne_vp hne_lp
    rw [hslp] at hne_vl
    rw [hsvl] at hne_lp
    have hzero : w s(v, leaf) + w s(v, prev) + w s(leaf, prev) = 0 :=
      zmod3_triad_sum_zero _ _ _
        (by rw [hne_vl, add_comm])
        (by rw [hne_vp, add_comm])
        (by rw [hne_lp, add_comm])
    have hzero' : w s(leaf, prev) + w s(v, leaf) + w s(v, prev) = 0 := by
      calc w s(leaf, prev) + w s(v, leaf) + w s(v, prev)
          = w s(v, leaf) + w s(v, prev) + w s(leaf, prev) := by ac_rfl
        _ = 0 := hzero
    exact (hcyc_ne hzero').elim
  refine ⟨hpart1, fun hcore_two => ?_⟩
  rcases hpart1 with hC2 | ⟨u_star, hu_mem, hmu2, P₁, P₂, hP₁, hP₂, hP₁_tri, hP₂_tri, hneP⟩
  · exact Or.inl hC2
  · right
    rcases hcore_two with
      ⟨x₁, hx₁_core, _hx₁r, hmx₁, R₁, R₂, hR₁, hR₂, hR₁_core, hR₂_core, hneR⟩
    have huU : u_star ∈ U := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
      rcases hu_mem with rfl | rfl
      · exact hvU
      · exact hleafU
    have hx₁U : x₁ ∈ U := Finset.mem_of_mem_erase (hC_sub (core_subset hd hx₁_core))
    have hu_ne_x₁ : u_star ≠ x₁ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
      rcases hu_mem with rfl | rfl
      · exact ((Finset.mem_erase.mp (hC_sub (core_subset hd hx₁_core))).1).symm
      · intro heq
        rw [← heq] at hx₁_core
        exact hleaf_not_core hx₁_core
    have hp0 : p 0 = r := hd.2.2.1
    subst hp0
    have h0P : (0 : Fin (L + 1)).val ≤ idxPrev.val := by simp
    let M₀ : G.Walk prev (p 0) := (tailPath hd 0 idxPrev h0P).reverse
    have hM₀ : M₀.IsPath := tailPath_reverse_isPath hd 0 idxPrev h0P
    have glue : ∀ {P : G.Walk u_star prev} {R : G.Walk (p 0) x₁},
        P.IsPath → R.IsPath →
        (∀ z ∈ P.support, z ∈ tri) → (∀ z ∈ R.support, z ∈ V_core) →
        ((P.append M₀).append R).IsPath ∧
          (∀ z ∈ ((P.append M₀).append R).support, z ∈ U) := by
      intro P R hP hR hP_tri hR_core
      have hPM : (P.append M₀).IsPath := by
        refine isPath_append_of_inter hP hM₀ (fun z hzP hzM => ?_)
        have hz_tri := hP_tri z hzP
        rcases (mem_tailPath_reverse_support hd 0 idxPrev h0P z).mp hzM with
          ⟨k, ⟨_, hk_le⟩, rfl⟩
        simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hz_tri
        rcases hz_tri with hkv | hkl | hkp
        · exact (((Finset.mem_erase.mp (hC_sub (tail_mem hd k))).1) hkv).elim
        · have hval := congrArg Fin.val (hd.2.1 hkl)
          simp only [idxL, idxPrev] at hval hk_le
          omega
        · exact hkp
      have hPMR : ((P.append M₀).append R).IsPath := by
        refine isPath_append_of_inter hPM hR (fun z hzPM hzR => ?_)
        have hzCore : z ∈ V_core := hR_core z hzR
        rw [Walk.mem_support_append_iff] at hzPM
        rcases hzPM with hzP | hzM
        · have hz_tri := hP_tri z hzP
          simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hz_tri
          rcases hz_tri with rfl | rfl | rfl
          · exact (((Finset.mem_erase.mp (hC_sub (core_subset hd hzCore))).1) rfl).elim
          · exact (hleaf_not_core hzCore).elim
          · by_cases hprev0 : idxPrev.val = 0
            · exact congrArg p (Fin.ext hprev0)
            · exact (hd.2.2.2.1 idxPrev hprev0 hzCore).elim
        · rcases (mem_tailPath_reverse_support hd 0 idxPrev h0P z).mp hzM with ⟨k, _, rfl⟩
          by_cases hk0 : k.val = 0
          · exact congrArg p (Fin.ext hk0)
          · exact (hd.2.2.2.1 k hk0 hzCore).elim
      refine ⟨hPMR, fun z hz => ?_⟩
      simp only [Walk.mem_support_append_iff] at hz
      rcases hz with (hzP | hzM) | hzR
      · exact htri_sub (hP_tri z hzP)
      · rcases (mem_tailPath_reverse_support hd 0 idxPrev h0P z).mp hzM with ⟨k, _, rfl⟩
        exact Finset.mem_of_mem_erase (hC_sub (tail_mem hd k))
      · exact Finset.mem_of_mem_erase (hC_sub (core_subset hd (hR_core z hzR)))
    refine ⟨u_star, huU, x₁, hx₁U, hu_ne_x₁, by omega, hmx₁, fun t => ?_⟩
    have ha_ne : edgePathWeight w P₁ + edgePathWeight w M₀ ≠
        edgePathWeight w P₂ + edgePathWeight w M₀ :=
      fun h => hneP (add_right_cancel h)
    rcases zmod3_cauchy_davenport_sum
        (edgePathWeight w P₁ + edgePathWeight w M₀)
        (edgePathWeight w P₂ + edgePathWeight w M₀)
        (edgePathWeight w R₁) (edgePathWeight w R₂) t ha_ne hneR with
      ht | ht | ht | ht
    · obtain ⟨hW, hWU⟩ := glue hP₁ hR₁ hP₁_tri hR₁_core
      exact ⟨(P₁.append M₀).append R₁, hW, hWU, by simp [ht.symm]⟩
    · obtain ⟨hW, hWU⟩ := glue hP₁ hR₂ hP₁_tri hR₂_core
      exact ⟨(P₁.append M₀).append R₂, hW, hWU, by simp [ht.symm]⟩
    · obtain ⟨hW, hWU⟩ := glue hP₂ hR₁ hP₂_tri hR₁_core
      exact ⟨(P₂.append M₀).append R₁, hW, hWU, by simp [ht.symm]⟩
    · obtain ⟨hW, hWU⟩ := glue hP₂ hR₂ hP₂_tri hR₂_core
      exact ⟨(P₂.append M₀).append R₂, hW, hWU, by simp [ht.symm]⟩

end S1Graphs.PendantTailK3

/-! ### Module: CyclesMod3.CoreClosureK3 -/



/-!
# Finite Escaping Cores and Core-Side Inductive Closures (`k = 3, minDegree ≥ 4`)

Formalizes the three finite `ZMod 3` escaping cores (`CoreDiamond`, `CoreK4`, `CorePocketDw`),
their connectivity, degree, and root-to-nonroot two-path-weight invariants, the `|C| = 3`
`StalledC2` core-birth theorem (`stalledC2_card_three`), the `L = 0` single- and multi-component
core transition theorems (`escapingCore_L0_two_paths_or_close`, `escapingCore_L0_single_comp`),
and the `L ≥ 1` core-side multi-hit closures (`escapingCore_L1_multi_hit`,
`escapingCore_tail_adj_prev_all_hit`).
-/


namespace S1Graphs.CoreClosureK3

open SimpleGraph S1Graphs.ConnectedDeficitK3

/-! ## 1. Escaping Core Definitions -/

/-- `CoreDiamond` (`C^ = K_4 - e`, `4` vertices, `5` edges) with attachment root `r ∈ {q₁, q₂}`. -/
def CoreDiamond {V : Type*} [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ZMod 3)
    (V_core : Finset V) (r : V) : Prop :=
  ∃ q₁ q₂ h₁ h₂ : V,
    ([q₁, q₂, h₁, h₂] : List V).Nodup ∧
    V_core = {q₁, q₂, h₁, h₂} ∧
    (r = q₁ ∨ r = q₂) ∧
    ¬ G.Adj q₁ q₂ ∧ G.Adj h₁ h₂ ∧
    G.Adj q₁ h₁ ∧ G.Adj q₁ h₂ ∧ G.Adj q₂ h₁ ∧ G.Adj q₂ h₂ ∧
    w s(h₁, h₂) = 0 ∧
    ∃ c : ZMod 3, c ≠ 0 ∧
      w s(q₁, h₁) = c ∧ w s(q₁, h₂) = c ∧ w s(q₂, h₁) = c ∧ w s(q₂, h₂) = c

/-- `CoreK4` (`C~ = K_4`, `4` vertices, `6` edges) with any vertex `r ∈ V_core` as root. -/
def CoreK4 {V : Type*} [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ZMod 3)
    (V_core : Finset V) (r : V) : Prop :=
  ∃ q₁ q₂ h₁ h₂ : V,
    ([q₁, q₂, h₁, h₂] : List V).Nodup ∧
    V_core = {q₁, q₂, h₁, h₂} ∧
    r ∈ V_core ∧
    G.Adj q₁ q₂ ∧ G.Adj h₁ h₂ ∧
    G.Adj q₁ h₁ ∧ G.Adj q₁ h₂ ∧ G.Adj q₂ h₁ ∧ G.Adj q₂ h₂ ∧
    w s(q₁, q₂) = 0 ∧ w s(h₁, h₂) = 0 ∧
    ∃ c : ZMod 3, c ≠ 0 ∧
      w s(q₁, h₁) = c ∧ w s(q₁, h₂) = c ∧ w s(q₂, h₁) = c ∧ w s(q₂, h₂) = c

/-- `CorePocketDw` (`D]w = K_{2,3} + e`, `5` vertices, `7` edges) with degree-2 root `r = p`. -/
def CorePocketDw {V : Type*} [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ZMod 3)
    (V_core : Finset V) (r : V) : Prop :=
  ∃ q₁ q₂ h₁ h₂ p : V,
    ([q₁, q₂, h₁, h₂, p] : List V).Nodup ∧
    V_core = {q₁, q₂, h₁, h₂, p} ∧
    r = p ∧
    ¬ G.Adj q₁ q₂ ∧ G.Adj h₁ h₂ ∧
    G.Adj q₁ h₁ ∧ G.Adj q₁ h₂ ∧ G.Adj q₂ h₁ ∧ G.Adj q₂ h₂ ∧
    G.Adj p q₁ ∧ G.Adj p q₂ ∧ ¬ G.Adj p h₁ ∧ ¬ G.Adj p h₂ ∧
    w s(h₁, h₂) = 0 ∧ w s(p, q₁) = 0 ∧ w s(p, q₂) = 0 ∧
    ∃ c : ZMod 3, c ≠ 0 ∧
      w s(q₁, h₁) = c ∧ w s(q₁, h₂) = c ∧ w s(q₂, h₁) = c ∧ w s(q₂, h₂) = c

/-- Disjunction of the three `ZMod 3` escaping cores (`C^`, `C~`, `D]w`). -/
def EscapingCore {V : Type*} [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ZMod 3)
    (V_core : Finset V) (r : V) : Prop :=
  CoreDiamond G w V_core r ∨ CoreK4 G w V_core r ∨ CorePocketDw G w V_core r

/-! ## 2. Structural Degree, Connectivity, and Root Two-Path Invariants -/

private lemma card_four_of_nodup {V : Type*} [DecidableEq V] {a b d e : V}
    (hnd : ([a, b, d, e] : List V).Nodup) :
    ({a, b, d, e} : Finset V).card = 4 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
  rcases hnd with ⟨ha, hb, hd, _⟩
  rw [Finset.card_insert_of_notMem (by simpa [Finset.mem_insert, Finset.mem_singleton] using ha),
    Finset.card_insert_of_notMem (by simpa [Finset.mem_insert, Finset.mem_singleton] using hb),
    Finset.card_insert_of_notMem (by simpa [Finset.mem_singleton] using hd),
    Finset.card_singleton]

private lemma card_five_of_nodup {V : Type*} [DecidableEq V] {a b d e f : V}
    (hnd : ([a, b, d, e, f] : List V).Nodup) :
    ({a, b, d, e, f} : Finset V).card = 5 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
  rcases hnd with ⟨ha, hb, hd, he, _⟩
  rw [Finset.card_insert_of_notMem (by simpa [Finset.mem_insert, Finset.mem_singleton] using ha),
    Finset.card_insert_of_notMem (by simpa [Finset.mem_insert, Finset.mem_singleton] using hb),
    Finset.card_insert_of_notMem (by simpa [Finset.mem_insert, Finset.mem_singleton] using hd),
    Finset.card_insert_of_notMem (by simpa [Finset.mem_singleton] using he),
    Finset.card_singleton]

theorem escapingCore_card_le_five {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {V_core : Finset V} {r : V} (h : EscapingCore G w V_core r) :
    V_core.card ≤ 5 := by
  rcases h with ⟨q₁, q₂, h₁, h₂, hnd, rfl, _⟩ | ⟨q₁, q₂, h₁, h₂, hnd, rfl, _⟩ |
    ⟨q₁, q₂, h₁, h₂, p, hnd, rfl, _⟩
  · have hc := card_four_of_nodup hnd; omega
  · have hc := card_four_of_nodup hnd; omega
  · have hc := card_five_of_nodup hnd; omega

private lemma degIn_le_card_sub_one {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) {u : V} (hu : u ∈ S) :
    degIn G S u ≤ S.card - 1 := by
  have hsub : S.filter (G.Adj u) ⊆ S.erase u := by
    intro z hz
    rw [Finset.mem_filter] at hz
    exact Finset.mem_erase.mpr ⟨hz.2.ne', hz.1⟩
  calc degIn G S u = (S.filter (G.Adj u)).card := rfl
    _ ≤ (S.erase u).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hu

private lemma degIn_le_card_sub_two {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) {u z₀ : V} (hu : u ∈ S) (hz₀ : z₀ ∈ S)
    (hne : z₀ ≠ u) (hnadj : ¬ G.Adj u z₀) :
    degIn G S u ≤ S.card - 2 := by
  have hsub : S.filter (G.Adj u) ⊆ (S.erase u).erase z₀ := by
    intro z hz
    rw [Finset.mem_filter] at hz
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨hz.2.ne', hz.1⟩⟩
    rintro rfl
    exact hnadj hz.2
  have hzE : z₀ ∈ S.erase u := Finset.mem_erase.mpr ⟨hne, hz₀⟩
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, hu⟩
  calc degIn G S u = (S.filter (G.Adj u)).card := rfl
    _ ≤ ((S.erase u).erase z₀).card := Finset.card_le_card hsub
    _ = (S.erase u).card - 1 := Finset.card_erase_of_mem hzE
    _ = S.card - 1 - 1 := by rw [Finset.card_erase_of_mem hu]
    _ = S.card - 2 := by omega

theorem escapingCore_degIn_le_three {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {V_core : Finset V} {r : V}
    (h : EscapingCore G w V_core r) : ∀ u ∈ V_core, degIn G V_core u ≤ 3 := by
  intro u hu
  rcases h with ⟨q₁, q₂, h₁, h₂, hnd, rfl, _⟩ | ⟨q₁, q₂, h₁, h₂, hnd, rfl, _⟩ |
    ⟨q₁, q₂, h₁, h₂, p, hnd, rfl, _, hnq, _, _, _, _, _, _, _, hnph₁, hnph₂, _⟩
  · have hc := card_four_of_nodup hnd
    have hd := degIn_le_card_sub_one G {q₁, q₂, h₁, h₂} hu; omega
  · have hc := card_four_of_nodup hnd
    have hd := degIn_le_card_sub_one G {q₁, q₂, h₁, h₂} hu; omega
  · let S : Finset V := {q₁, q₂, h₁, h₂, p}
    have hc : S.card = 5 := card_five_of_nodup hnd
    change degIn G S u ≤ 3
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with ⟨hq₁, hb, hd, he, _⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · have h1 := degIn_le_card_sub_two G S (by simp [S]) (z₀ := q₂) (by simp [S])
        (fun e => hq₁ (Or.inl e.symm)) hnq; omega
    · have h1 := degIn_le_card_sub_two G S (by simp [S]) (z₀ := q₁) (by simp [S])
        (fun e => hq₁ (Or.inl e)) (fun ha => hnq ha.symm); omega
    · have h1 := degIn_le_card_sub_two G S (by simp [S]) (z₀ := p) (by simp [S])
        (fun e => hd (Or.inr e.symm)) (fun ha => hnph₁ ha.symm); omega
    · have h1 := degIn_le_card_sub_two G S (by simp [S]) (z₀ := p) (by simp [S])
        (fun e => he e.symm) (fun ha => hnph₂ ha.symm); omega
    · have h1 := degIn_le_card_sub_two G S (by simp [S]) (z₀ := h₁) (by simp [S])
        (fun e => hd (Or.inr e)) hnph₁; omega

theorem escapingCore_degIn_root_le_three {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {V_core : Finset V} {r : V}
    (h : EscapingCore G w V_core r) : degIn G V_core r ≤ 3 := by
  have hr : r ∈ V_core := by
    rcases h with ⟨q₁, q₂, h₁, h₂, _, rfl, hr, _⟩ | ⟨_, _, _, _, _, rfl, hr, _⟩ |
      ⟨q₁, q₂, h₁, h₂, p, _, rfl, rfl, _⟩
    · rcases hr with rfl | rfl <;> simp
    · exact hr
    · simp
  exact escapingCore_degIn_le_three h r hr

private lemma isConnSet_of_walks_to_hub {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {hub : V} (hhub : hub ∈ S)
    (hw : ∀ x ∈ S, ∃ W : G.Walk x hub, ∀ z ∈ W.support, z ∈ S) :
    IsConnSet G S := by
  refine ⟨⟨hub, hhub⟩, fun x hx y hy => ?_⟩
  obtain ⟨Wx, hWx⟩ := hw x hx
  obtain ⟨Wy, hWy⟩ := hw y hy
  let W : G.Walk x y := Wx.append Wy.reverse
  refine ⟨W.bypass, W.bypass_isPath, fun z hz => ?_⟩
  have hz' := W.support_bypass_subset_support hz
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz'
  exact hz'.elim (hWx z) (hWy z)

theorem escapingCore_isConnSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {V_core : Finset V} {r : V} (h : EscapingCore G w V_core r) :
    IsConnSet G V_core ∧ r ∈ V_core := by
  rcases h with
    ⟨q₁, q₂, h₁, h₂, _, rfl, hr, _, hh₁₂, hq₁h₁, _, hq₂h₁, _⟩ |
    ⟨q₁, q₂, h₁, h₂, _, rfl, hr, _, hh₁₂, hq₁h₁, _, hq₂h₁, _⟩ |
    ⟨q₁, q₂, h₁, h₂, p, _, rfl, rfl, _, hh₁₂, hq₁h₁, _, hq₂h₁, _, hpq₁, _⟩
  · refine ⟨isConnSet_of_walks_to_hub (hub := h₁) (by simp) fun x hx => ?_,
      by rcases hr with rfl | rfl <;> simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨Walk.cons hq₁h₁ Walk.nil, by simp⟩
    · exact ⟨Walk.cons hq₂h₁ Walk.nil, by simp⟩
    · exact ⟨Walk.nil, by simp⟩
    · exact ⟨Walk.cons hh₁₂.symm Walk.nil, by simp⟩
  · refine ⟨isConnSet_of_walks_to_hub (hub := h₁) (by simp) fun x hx => ?_, hr⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨Walk.cons hq₁h₁ Walk.nil, by simp⟩
    · exact ⟨Walk.cons hq₂h₁ Walk.nil, by simp⟩
    · exact ⟨Walk.nil, by simp⟩
    · exact ⟨Walk.cons hh₁₂.symm Walk.nil, by simp⟩
  · refine ⟨isConnSet_of_walks_to_hub (hub := h₁) (by simp) fun x hx => ?_, by simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Walk.cons hq₁h₁ Walk.nil, by simp⟩
    · exact ⟨Walk.cons hq₂h₁ Walk.nil, by simp⟩
    · exact ⟨Walk.nil, by simp⟩
    · exact ⟨Walk.cons hh₁₂.symm Walk.nil, by simp⟩
    · exact ⟨Walk.cons hpq₁ (Walk.cons hq₁h₁ Walk.nil), by simp⟩

private lemma path1_spec {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {S : Finset V} {a b : V} (hab : G.Adj a b) (ha : a ∈ S) (hb : b ∈ S) :
    ∃ P : G.Walk a b, P.IsPath ∧ (∀ z ∈ P.support, z ∈ S) ∧ edgePathWeight w P = w s(a, b) := by
  refine ⟨Walk.cons hab Walk.nil, ?_, ?_, by simp⟩
  · rw [Walk.cons_isPath_iff]; exact ⟨Walk.IsPath.nil, by simp [hab.ne]⟩
  · intro z hz
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> assumption

private lemma path2_spec {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {S : Finset V} {a b d : V} (hab : G.Adj a b) (hbd : G.Adj b d) (had : a ≠ d)
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) :
    ∃ P : G.Walk a d, P.IsPath ∧ (∀ z ∈ P.support, z ∈ S) ∧
      edgePathWeight w P = w s(a, b) + w s(b, d) := by
  refine ⟨Walk.cons hab (Walk.cons hbd Walk.nil), ?_, ?_, by simp⟩
  · rw [Walk.cons_isPath_iff]; refine ⟨?_, by simp [hab.ne, had]⟩
    rw [Walk.cons_isPath_iff]; exact ⟨Walk.IsPath.nil, by simp [hbd.ne]⟩
  · intro z hz
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> assumption

private lemma path3_spec {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {S : Finset V} {a b d e : V} (hab : G.Adj a b) (hbd : G.Adj b d) (hde : G.Adj d e)
    (had : a ≠ d) (hae : a ≠ e) (hbe : b ≠ e)
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (he : e ∈ S) :
    ∃ P : G.Walk a e, P.IsPath ∧ (∀ z ∈ P.support, z ∈ S) ∧
      edgePathWeight w P = w s(a, b) + (w s(b, d) + w s(d, e)) := by
  refine ⟨Walk.cons hab (Walk.cons hbd (Walk.cons hde Walk.nil)), ?_, ?_, by simp⟩
  · rw [Walk.cons_isPath_iff]; refine ⟨?_, by simp [hab.ne, had, hae]⟩
    rw [Walk.cons_isPath_iff]; refine ⟨?_, by simp [hbd.ne, hbe]⟩
    rw [Walk.cons_isPath_iff]; exact ⟨Walk.IsPath.nil, by simp [hde.ne]⟩
  · intro z hz
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption

private lemma zmod3_c_ne_sum3 {c : ZMod 3} (hc : c ≠ 0) : c ≠ c + (c + c) := by
  revert c hc; decide +kernel

private lemma zmod3_zero_ne_two {c : ZMod 3} (hc : c ≠ 0) : (0 : ZMod 3) ≠ c + c := by
  revert c hc; decide +kernel

private lemma zmod3_zero_ne_zero_two {c : ZMod 3} (hc : c ≠ 0) : (0 : ZMod 3) ≠ 0 + (c + c) := by
  revert c hc; decide +kernel

theorem escapingCore_exists_nonroot_two_paths {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {V_core : Finset V} {r : V}
    (h : EscapingCore G w V_core r) :
    ∃ x₁ ∈ V_core, x₁ ≠ r ∧ degIn G V_core x₁ ≤ 3 ∧ HasTwoPathWeights G w V_core r x₁ := by
  have hdeg := escapingCore_degIn_le_three h
  rcases h with
    ⟨q₁, q₂, h₁, h₂, hnd, hVc, hr, _, _, hq₁h₁, hq₁h₂, hq₂h₁, hq₂h₂, _, c, hc,
      hw11, hw12, hw21, hw22⟩ |
    ⟨q₁, q₂, h₁, h₂, _, hVc, hr, hq₁₂, hh₁₂, hq₁h₁, hq₁h₂, hq₂h₁, hq₂h₂, hwq, hwh, c, hc,
      hw11, hw12, hw21, hw22⟩ |
    ⟨q₁, q₂, h₁, h₂, p, hnd, hVc, hrp, _, _, hq₁h₁, _, hq₂h₁, _, hpq₁, hpq₂, hnph₁, _,
      _, hwp1, hwp2, c, hc, hw11, _, hw21, _⟩
  · subst hVc
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with ⟨hq₁n, _, hh₁n, _⟩
    rcases hr with hrq | hrq <;> rw [hrq]
    · obtain ⟨P₁, hP₁, hs₁, hw₁⟩ := path1_spec (w := w) (S := {q₁, q₂, h₁, h₂}) hq₁h₁
        (by simp) (by simp)
      obtain ⟨P₂, hP₂, hs₂, hw₂⟩ := path3_spec (w := w) (S := {q₁, q₂, h₁, h₂})
        hq₁h₂ hq₂h₂.symm hq₂h₁ (fun e => hq₁n (Or.inl e)) hq₁h₁.ne (fun e => hh₁n e.symm)
        (by simp) (by simp) (by simp) (by simp)
      refine ⟨h₁, by simp, hq₁h₁.ne', hdeg h₁ (by simp), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩
      rw [hw₁, hw₂, Sym2.eq_swap (a := h₂) (b := q₂), hw11, hw12, hw22, hw21]
      exact zmod3_c_ne_sum3 hc
    · obtain ⟨P₁, hP₁, hs₁, hw₁⟩ := path1_spec (w := w) (S := {q₁, q₂, h₁, h₂}) hq₂h₁
        (by simp) (by simp)
      obtain ⟨P₂, hP₂, hs₂, hw₂⟩ := path3_spec (w := w) (S := {q₁, q₂, h₁, h₂})
        hq₂h₂ hq₁h₂.symm hq₁h₁ (fun e => hq₁n (Or.inl e.symm)) hq₂h₁.ne (fun e => hh₁n e.symm)
        (by simp) (by simp) (by simp) (by simp)
      refine ⟨h₁, by simp, hq₂h₁.ne', hdeg h₁ (by simp), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩
      rw [hw₁, hw₂, Sym2.eq_swap (a := h₂) (b := q₁), hw21, hw22, hw12, hw11]
      exact zmod3_c_ne_sum3 hc
  · subst hVc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hrq | hrq | hrq | hrq <;> rw [hrq]
    · obtain ⟨P₁, hP₁, hs₁, hw₁⟩ := path1_spec (w := w) (S := {q₁, q₂, h₁, h₂}) hq₁₂
        (by simp) (by simp)
      obtain ⟨P₂, hP₂, hs₂, hw₂⟩ := path2_spec (w := w) (S := {q₁, q₂, h₁, h₂})
        hq₁h₁ hq₂h₁.symm hq₁₂.ne (by simp) (by simp) (by simp)
      refine ⟨q₂, by simp, hq₁₂.ne', hdeg q₂ (by simp), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩
      rw [hw₁, hw₂, Sym2.eq_swap (a := h₁) (b := q₂), hwq, hw11, hw21]
      exact zmod3_zero_ne_two hc
    · obtain ⟨P₁, hP₁, hs₁, hw₁⟩ := path1_spec (w := w) (S := {q₁, q₂, h₁, h₂}) hq₁₂.symm
        (by simp) (by simp)
      obtain ⟨P₂, hP₂, hs₂, hw₂⟩ := path2_spec (w := w) (S := {q₁, q₂, h₁, h₂})
        hq₂h₁ hq₁h₁.symm hq₁₂.ne' (by simp) (by simp) (by simp)
      refine ⟨q₁, by simp, hq₁₂.ne, hdeg q₁ (by simp), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩
      rw [hw₁, hw₂, Sym2.eq_swap (a := q₂) (b := q₁), Sym2.eq_swap (a := h₁) (b := q₁),
        hwq, hw21, hw11]
      exact zmod3_zero_ne_two hc
    · obtain ⟨P₁, hP₁, hs₁, hw₁⟩ := path1_spec (w := w) (S := {q₁, q₂, h₁, h₂}) hh₁₂
        (by simp) (by simp)
      obtain ⟨P₂, hP₂, hs₂, hw₂⟩ := path2_spec (w := w) (S := {q₁, q₂, h₁, h₂})
        hq₁h₁.symm hq₁h₂ hh₁₂.ne (by simp) (by simp) (by simp)
      refine ⟨h₂, by simp, hh₁₂.ne', hdeg h₂ (by simp), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩
      rw [hw₁, hw₂, Sym2.eq_swap (a := h₁) (b := q₁), hwh, hw11, hw12]
      exact zmod3_zero_ne_two hc
    · obtain ⟨P₁, hP₁, hs₁, hw₁⟩ := path1_spec (w := w) (S := {q₁, q₂, h₁, h₂}) hh₁₂.symm
        (by simp) (by simp)
      obtain ⟨P₂, hP₂, hs₂, hw₂⟩ := path2_spec (w := w) (S := {q₁, q₂, h₁, h₂})
        hq₁h₂.symm hq₁h₁ hh₁₂.ne' (by simp) (by simp) (by simp)
      refine ⟨h₁, by simp, hh₁₂.ne, hdeg h₁ (by simp), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩
      rw [hw₁, hw₂, Sym2.eq_swap (a := h₂) (b := h₁), Sym2.eq_swap (a := h₂) (b := q₁),
        hwh, hw12, hw11]
      exact zmod3_zero_ne_two hc
  · subst hVc; rw [hrp]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with ⟨hq₁n, _, hh₁n, _⟩
    obtain ⟨P₁, hP₁, hs₁, hw₁⟩ := path1_spec (w := w) (S := {q₁, q₂, h₁, h₂, p}) hpq₁
      (by simp) (by simp)
    obtain ⟨P₂, hP₂, hs₂, hw₂⟩ := path3_spec (w := w) (S := {q₁, q₂, h₁, h₂, p})
      hpq₂ hq₂h₁ hq₁h₁.symm (fun e => hh₁n (Or.inr e.symm)) hpq₁.ne (fun e => hq₁n (Or.inl e.symm))
      (by simp) (by simp) (by simp) (by simp)
    refine ⟨q₁, by simp, hpq₁.ne', hdeg q₁ (by simp), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩
    rw [hw₁, hw₂, Sym2.eq_swap (a := h₁) (b := q₁), hwp1, hwp2, hw21, hw11]
    exact zmod3_zero_ne_zero_two hc

/-! ## 3. Fast `Nat`-Encoded Reflective Witness Engine (`decide +kernel`) -/

private inductive Wit : Type
  | zeroCyc (a b : ℕ) (rest : List ℕ)
  | cfgB (i j : ℕ)
  | cfgC2 (i j : ℕ) (l1 l2 : List ℕ)
  | cfgC3 (i j : ℕ) (l0 l1 l2 : List ℕ)
  | twoPaths (vi x1 : ℕ) (l1 l2 : List ℕ)

private def allNat3 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2
private def allNat4 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2 && f 3

private lemma allNat3_iff (f : ℕ → Bool) : allNat3 f = true ↔ ∀ x < 3, f x = true := by
  simp only [allNat3, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ x hx; match x with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
  · intro h; exact ⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩

private lemma allNat4_iff (f : ℕ → Bool) : allNat4 f = true ↔ ∀ x < 4, f x = true := by
  simp only [allNat4, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ x hx
    match x with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  · intro h; exact ⟨⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩, h 3 (by decide)⟩

private def natMax (a b : ℕ) : ℕ := if Nat.ble a b then b else a

private lemma natMax_le {a b x : ℕ} (ha : a ≤ x) (hb : b ≤ x) : natMax a b ≤ x := by
  dsimp only [natMax]; split_ifs <;> assumption

private lemma not_beq_nat_iff {a b : ℕ} : (!Nat.beq a b) = true ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simp only [Bool.not_false, true_iff]; intro e; rw [← Nat.beq_eq, h] at e; cases e
  · simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_not]; exact Nat.beq_eq.mp h

private def evalWalkN (spec : ℕ → ℕ → ℕ) : ℕ → ℕ → List ℕ → ℕ
  | cur, dst, [] => if Nat.beq cur dst then 0 else 3
  | cur, dst, nxt :: rest =>
    let w1 := spec cur nxt
    let w2 := evalWalkN spec nxt dst rest
    if Nat.ble w1 2 && Nat.ble w2 2 then Nat.mod (Nat.add w1 w2) 3 else 3

private def validWalkStruct (N i : ℕ) (l : List ℕ) : Bool :=
  (i < N) && l.all (· < N) && (i :: l).Nodup

private def validWitStruct (N : ℕ) (allowB : Bool) (tpV : Option ℕ) : Wit → Bool
  | .zeroCyc a b rest => (b < N) && validWalkStruct N a rest && (2 ≤ rest.length)
  | .cfgB i j => allowB && (i < N) && (j < N) && (i != j)
  | .cfgC2 i j l1 l2 =>
    (i < N) && (j < N) && (i != j) && validWalkStruct N i l1 && validWalkStruct N i l2
  | .cfgC3 i j l0 l1 l2 =>
    (i < N) && (j < N) && (i != j) &&
      validWalkStruct N i l0 && validWalkStruct N i l1 && validWalkStruct N i l2
  | .twoPaths vi x1 l1 l2 =>
    match tpV with
    | none => false
    | some v0 =>
      (vi == v0) && (vi < N) && (x1 < N) && (vi != x1) &&
        validWalkStruct N vi l1 && validWalkStruct N vi l2

private def checkWitN (spec : ℕ → ℕ → ℕ) (m : ℕ → ℕ) : Wit → Bool
  | .zeroCyc a b rest =>
    let w1 := spec a b; let w2 := evalWalkN spec a b rest
    Nat.ble w1 2 && Nat.ble w2 2 && Nat.beq (Nat.mod (Nat.add w1 w2) 3) 0
  | .cfgB i j => Nat.ble 3 (m i) && Nat.ble 3 (m j)
  | .cfgC2 i j l1 l2 =>
    Nat.ble 2 (m i) && Nat.ble 2 (m j) &&
      let w1 := evalWalkN spec i j l1; let w2 := evalWalkN spec i j l2
      Nat.ble w1 2 && Nat.ble w2 2 && !Nat.beq w1 w2
  | .cfgC3 i j l0 l1 l2 =>
    Nat.ble 1 (m i) && Nat.ble 1 (m j) &&
      Nat.beq (evalWalkN spec i j l0) 0 && Nat.beq (evalWalkN spec i j l1) 1 &&
      Nat.beq (evalWalkN spec i j l2) 2
  | .twoPaths vi x1 l1 l2 =>
    Nat.ble 1 (m x1) &&
      let w1 := evalWalkN spec vi x1 l1; let w2 := evalWalkN spec vi x1 l2
      Nat.ble w1 2 && Nat.ble w2 2 && !Nat.beq w1 w2

private def nthDef {V : Type*} (d : V) : List V → ℕ → V
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthDef d xs n

private lemma nthDef_mem {V : Type*} (d : V) :
    ∀ {l : List V} {i : ℕ}, i < l.length → nthDef d l i ∈ l
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: xs, n + 1, hi =>
    List.mem_cons_of_mem _ (nthDef_mem d (Nat.lt_of_succ_lt_succ hi))

private lemma nthDef_inj {V : Type*} (d : V) :
    ∀ {l : List V}, l.Nodup → ∀ i < l.length, ∀ j < l.length,
      nthDef d l i = nthDef d l j → i = j
  | [], _, i, hi, _, _, _ => by simp at hi
  | _ :: _, _, 0, _, 0, _, _ => rfl
  | _ :: xs, hnd, 0, _, j + 1, hj, heq => by
    dsimp only [nthDef] at heq; rw [List.nodup_cons] at hnd
    exact (hnd.1 (heq ▸ nthDef_mem d (Nat.lt_of_succ_lt_succ hj))).elim
  | _ :: xs, hnd, i + 1, hi, 0, _, heq => by
    dsimp only [nthDef] at heq; rw [List.nodup_cons] at hnd
    exact (hnd.1 (heq.symm ▸ nthDef_mem d (Nat.lt_of_succ_lt_succ hi))).elim
  | _ :: xs, hnd, i + 1, hi, j + 1, hj, heq => by
    rw [List.nodup_cons] at hnd
    exact congrArg Nat.succ
      (nthDef_inj d hnd.2 i (Nat.lt_of_succ_lt_succ hi) j (Nat.lt_of_succ_lt_succ hj) heq)

private lemma nodup_snoc {V : Type*} {v : V} :
    ∀ {l : List V}, l.Nodup → v ∉ l → (l ++ [v]).Nodup
  | [], _, _ => by simp
  | x :: xs, hnd, hnot => by
    rw [List.nodup_cons] at hnd
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton]
    refine ⟨?_, nodup_snoc hnd.2 fun h => hnot (List.mem_cons_of_mem _ h)⟩
    rintro (hx | rfl); exact hnd.1 hx; exact hnot List.mem_cons_self

private lemma nodup_map_of_inj_on {V : Type*} {N : ℕ} {vtx : ℕ → V}
    (hinj : ∀ i < N, ∀ j < N, vtx i = vtx j → i = j) :
    ∀ {l : List ℕ}, l.Nodup → (∀ x ∈ l, x < N) → (l.map vtx).Nodup
  | [], _, _ => by simp
  | x :: xs, hnd, hall => by
    rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj_on hinj hnd.2 (fun y hy => hall y (List.mem_cons_of_mem _ hy))⟩
    rw [List.mem_map]; rintro ⟨y, hy, hyx⟩
    exact hnd.1 (hinj y (hall y (List.mem_cons_of_mem _ hy)) x (hall x List.mem_cons_self) hyx ▸ hy)

private lemma zmod3_cast_mod_add {a b : ℕ} (ha : a < 3) (hb : b < 3) :
    (((a + b) % 3 : ℕ) : ZMod 3) = (a : ZMod 3) + (b : ZMod 3) := by
  match a, b with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => decide +kernel
  | n + 3, _ => omega
  | _, n + 3 => omega

private lemma zmod3_mul_cast_ne {c : ZMod 3} {a b : ℕ} (hc : c ≠ 0)
    (ha : a < 3) (hb : b < 3) (hne : a ≠ b) :
    c * (a : ZMod 3) ≠ c * (b : ZMod 3) := by
  match a, b with
  | 0, 0 | 1, 1 | 2, 2 => exact (hne rfl).elim
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => revert c hc; decide +kernel
  | n + 3, _ => omega
  | _, n + 3 => omega

private lemma zmod3_mul_surj {c : ZMod 3} (hc : c ≠ 0) (t : ZMod 3) :
    t = c * (0 : ℕ) ∨ t = c * (1 : ℕ) ∨ t = c * (2 : ℕ) := by
  revert c hc t; decide +kernel

private lemma zmod3_inv_mul {c a : ZMod 3} (hc : c ≠ 0) : c * (c * a) = a := by
  revert c a hc; decide +kernel

private lemma cons_rev_isCycle {V : Type*} {G : SimpleGraph V} {u v : V}
    (hab : G.Adj u v) (P : G.Walk u v) (hnd : P.support.Nodup) (hlen : 2 ≤ P.length) :
    (Walk.cons hab P.reverse).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  simp only [Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_def, Walk.support_copy,
    Walk.support_reverse, Walk.length_cons, Walk.length_reverse]
  exact ⟨List.nodup_reverse.mpr hnd, by omega⟩

private def buildEdgeWalkN {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {N : ℕ} {vtx : ℕ → V} {c : ZMod 3} {spec : ℕ → ℕ → ℕ}
    (hadj : ∀ i < N, ∀ j < N, spec i j < 3 →
      G.Adj (vtx i) (vtx j) ∧ w s(vtx i, vtx j) = c * (spec i j : ZMod 3)) :
    ∀ (cur dst : ℕ) (l : List ℕ),
      cur < N → (∀ x ∈ l, x < N) → evalWalkN spec cur dst l < 3 →
      { P : G.Walk (vtx cur) (vtx dst) //
        P.support = (cur :: l).map vtx ∧ P.length = l.length ∧
          edgePathWeight w P = c * (evalWalkN spec cur dst l : ZMod 3) }
  | cur, dst, [], _, _, hev => by
    simp only [evalWalkN] at hev
    split_ifs at hev with heq
    · rw [Nat.beq_eq] at heq; subst heq
      exact ⟨Walk.nil, by simp, by simp, by simp [evalWalkN, Nat.beq_refl]⟩
    · omega
  | cur, dst, nxt :: rest, hcur, hall, hev => by
    have hnxt : nxt < N := hall nxt List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < N := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    simp only [evalWalkN] at hev
    split_ifs at hev with hlt
    · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hlt
      have hw1 : spec cur nxt < 3 := by omega
      have hw2 : evalWalkN spec nxt dst rest < 3 := by omega
      obtain ⟨hst, hwst⟩ := hadj cur hcur nxt hnxt hw1
      obtain ⟨P', hsup', hlen', hwt'⟩ := buildEdgeWalkN hadj nxt dst rest hnxt hrest hw2
      refine ⟨Walk.cons hst P', by simp [hsup'], by simp [hlen'], ?_⟩
      simp only [evalWalkN, Nat.ble_eq.mpr hlt.1, Nat.ble_eq.mpr hlt.2, Bool.and_self, ↓reduceIte]
      change edgePathWeight w (Walk.cons hst P') =
        c * (((spec cur nxt + evalWalkN spec nxt dst rest) % 3 : ℕ) : ZMod 3)
      rw [edgePathWeight_cons, hwst, hwt', ← mul_add, ← zmod3_cast_mod_add hw1 hw2]
    · omega

private lemma validWalkStruct_iff {N i : ℕ} {l : List ℕ} :
    validWalkStruct N i l = true ↔ i < N ∧ (∀ x ∈ l, x < N) ∧ (i :: l).Nodup := by
  unfold validWalkStruct
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

private lemma realize_walkN {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {N : ℕ} {vtx : ℕ → V} {S : Finset V} {c : ZMod 3} {spec : ℕ → ℕ → ℕ}
    (hinj : ∀ i < N, ∀ j < N, vtx i = vtx j → i = j)
    (hvtx : ∀ k < N, vtx k ∈ S)
    (hadj : ∀ i < N, ∀ j < N, spec i j < 3 →
      G.Adj (vtx i) (vtx j) ∧ w s(vtx i, vtx j) = c * (spec i j : ZMod 3))
    {i j : ℕ} {l : List ℕ}
    (hv : validWalkStruct N i l = true) (hlt : evalWalkN spec i j l < 3) :
    ∃ P : G.Walk (vtx i) (vtx j),
      P.IsPath ∧ (∀ z ∈ P.support, z ∈ S) ∧ P.length = l.length ∧
        edgePathWeight w P = c * (evalWalkN spec i j l : ZMod 3) := by
  obtain ⟨hi, hl, hnd⟩ := validWalkStruct_iff.mp hv
  obtain ⟨P, hsup, hlen, hwt⟩ := buildEdgeWalkN hadj i j l hi hl hlt
  refine ⟨P, ?_, ?_, hlen, hwt⟩
  · rw [Walk.isPath_def, hsup]
    refine nodup_map_of_inj_on hinj hnd fun k hk => ?_
    rw [List.mem_cons] at hk; exact hk.elim (fun e => e ▸ hi) (hl k)
  · intro z hz; rw [hsup, List.mem_map] at hz; obtain ⟨k, hk, rfl⟩ := hz
    rw [List.mem_cons] at hk
    exact hk.elim (fun e => e ▸ hvtx i hi) fun hk' => hvtx k (hl k hk')

private theorem sound_checkWitN {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {U S_tp : Finset V} {m : V → ℕ} {N : ℕ} {vtx : ℕ → V} {c : ZMod 3}
    {spec : ℕ → ℕ → ℕ} {m_idx : ℕ → ℕ} {allowB : Bool} {tpV : Option ℕ}
    (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0) (hS_sub : S_tp ⊆ U)
    (hinj : ∀ i < N, ∀ j < N, vtx i = vtx j → i = j)
    (hvtx_S : ∀ k < N, vtx k ∈ S_tp)
    (hm_le : ∀ k < N, m_idx k ≤ m (vtx k))
    (hadj : ∀ i < N, ∀ j < N, spec i j < 3 →
      G.Adj (vtx i) (vtx j) ∧ w s(vtx i, vtx j) = c * (spec i j : ZMod 3))
    {wit : Wit} (hv : validWitStruct N allowB tpV wit = true)
    (hcw : checkWitN spec m_idx wit = true) :
    (allowB = true ∧ ConfigB U m) ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m ∨
      ∃ v0 x1, tpV = some v0 ∧ x1 < N ∧ x1 ≠ v0 ∧ 1 ≤ m (vtx x1) ∧
        HasTwoPathWeights G w S_tp (vtx v0) (vtx x1) := by
  have hvtx_U : ∀ k < N, vtx k ∈ U := fun k hk => hS_sub (hvtx_S k hk)
  cases wit with
  | zeroCyc a b rest =>
    simp only [validWitStruct, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨hb, hvw⟩, hlen2⟩
    have ha : a < N := (validWalkStruct_iff.mp hvw).1
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcw
    rcases hcw with ⟨⟨hw1', hw2'⟩, hmod⟩
    have hw1 : spec a b < 3 := by omega
    have hw2 : evalWalkN spec a b rest < 3 := by omega
    have hmod' : (spec a b + evalWalkN spec a b rest) % 3 = 0 := hmod
    obtain ⟨hab, hwab⟩ := hadj a ha b hb hw1
    obtain ⟨P, hP, _, hPlen, hPwt⟩ := realize_walkN hinj hvtx_S hadj hvw hw2
    have hcyc := cons_rev_isCycle hab P (by rwa [← Walk.isPath_def]) (by omega)
    have hwz : ((Walk.cons hab P.reverse).edges.map w).sum = 0 := by
      change edgePathWeight w (Walk.cons hab P.reverse) = 0
      rw [edgePathWeight_cons, edgePathWeight_reverse, hwab, hPwt, ← mul_add,
        ← zmod3_cast_mod_add hw1 hw2, hmod']
      simp
    exact (hno (vtx a) _ hcyc hwz).elim
  | cfgB i j =>
    simp only [validWitStruct, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hv
    rcases hv with ⟨⟨⟨hallow, hi⟩, hj⟩, hne⟩
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq] at hcw
    exact Or.inl ⟨hallow, vtx i, hvtx_U i hi, vtx j, hvtx_U j hj,
      fun e => hne (hinj i hi j hj e), le_trans hcw.1 (hm_le i hi), le_trans hcw.2 (hm_le j hj)⟩
  | cfgC2 i j l1 l2 =>
    simp only [validWitStruct, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hv
    rcases hv with ⟨⟨⟨⟨hi, hj⟩, hne⟩, hv1⟩, hv2⟩
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, not_beq_nat_iff] at hcw
    rcases hcw with ⟨⟨hmi, hmj⟩, ⟨⟨hw1', hw2'⟩, hne_w⟩⟩
    have hw1 : evalWalkN spec i j l1 < 3 := by omega
    have hw2 : evalWalkN spec i j l2 < 3 := by omega
    obtain ⟨P₁, hP₁, hs₁, _, hwt1⟩ := realize_walkN hinj hvtx_U hadj hv1 hw1
    obtain ⟨P₂, hP₂, hs₂, _, hwt2⟩ := realize_walkN hinj hvtx_U hadj hv2 hw2
    refine Or.inr (Or.inl ⟨vtx i, hvtx_U i hi, vtx j, hvtx_U j hj,
      fun e => hne (hinj i hi j hj e), le_trans hmi (hm_le i hi),
      le_trans hmj (hm_le j hj), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩)
    rw [hwt1, hwt2]; exact zmod3_mul_cast_ne hc hw1 hw2 hne_w
  | cfgC3 i j l0 l1 l2 =>
    simp only [validWitStruct, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hv
    rcases hv with ⟨⟨⟨⟨⟨hi, hj⟩, hne⟩, hv0⟩, hv1⟩, hv2⟩
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcw
    rcases hcw with ⟨⟨⟨⟨hmi, hmj⟩, he0⟩, he1⟩, he2⟩
    obtain ⟨P₀, hP₀, hs₀, _, hwt0⟩ := realize_walkN (j := j) hinj hvtx_U hadj hv0 (by omega)
    obtain ⟨P₁, hP₁, hs₁, _, hwt1⟩ := realize_walkN (j := j) hinj hvtx_U hadj hv1 (by omega)
    obtain ⟨P₂, hP₂, hs₂, _, hwt2⟩ := realize_walkN (j := j) hinj hvtx_U hadj hv2 (by omega)
    refine Or.inr (Or.inr (Or.inl ⟨vtx i, hvtx_U i hi, vtx j, hvtx_U j hj,
      fun e => hne (hinj i hi j hj e), le_trans hmi (hm_le i hi),
      le_trans hmj (hm_le j hj), fun t => ?_⟩))
    rcases zmod3_mul_surj hc t with rfl | rfl | rfl
    · exact ⟨P₀, hP₀, hs₀, by rw [hwt0, he0]⟩
    · exact ⟨P₁, hP₁, hs₁, by rw [hwt1, he1]⟩
    · exact ⟨P₂, hP₂, hs₂, by rw [hwt2, he2]⟩
  | twoPaths vi x1 l1 l2 =>
    cases tpV with
    | none => simp [validWitStruct] at hv
    | some v0 =>
      simp only [validWitStruct, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hv
      rcases hv with ⟨⟨⟨⟨⟨rfl, hvi⟩, hx1⟩, hne⟩, hv1⟩, hv2⟩
      simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, not_beq_nat_iff] at hcw
      rcases hcw with ⟨hmx1, ⟨⟨hw1', hw2'⟩, hne_w⟩⟩
      have hw1 : evalWalkN spec vi x1 l1 < 3 := by omega
      have hw2 : evalWalkN spec vi x1 l2 < 3 := by omega
      obtain ⟨P₁, hP₁, hs₁, _, hwt1⟩ := realize_walkN hinj hvtx_S hadj hv1 hw1
      obtain ⟨P₂, hP₂, hs₂, _, hwt2⟩ := realize_walkN hinj hvtx_S hadj hv2 hw2
      refine Or.inr (Or.inr (Or.inr ⟨vi, x1, rfl, hx1, Ne.symm hne,
        le_trans hmx1 (hm_le x1 hx1), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩))
      rw [hwt1, hwt2]; exact zmod3_mul_cast_ne hc hw1 hw2 hne_w

private theorem sound_checkWitN_list {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {U S_tp : Finset V} {m : V → ℕ} {N : ℕ} {vtx : ℕ → V} {c : ZMod 3}
    {spec : ℕ → ℕ → ℕ} {m_idx : ℕ → ℕ} {allowB : Bool} {tpV : Option ℕ}
    (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0) (hS_sub : S_tp ⊆ U)
    (hinj : ∀ i < N, ∀ j < N, vtx i = vtx j → i = j)
    (hvtx_S : ∀ k < N, vtx k ∈ S_tp) (hm_le : ∀ k < N, m_idx k ≤ m (vtx k))
    (hadj : ∀ i < N, ∀ j < N, spec i j < 3 →
      G.Adj (vtx i) (vtx j) ∧ w s(vtx i, vtx j) = c * (spec i j : ZMod 3))
    {wits : List Wit} (hval : wits.all (validWitStruct N allowB tpV) = true)
    (hany : wits.any (checkWitN spec m_idx) = true) :
    (allowB = true ∧ ConfigB U m) ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m ∨
      ∃ v0 x1, tpV = some v0 ∧ x1 < N ∧ x1 ≠ v0 ∧ 1 ≤ m (vtx x1) ∧
        HasTwoPathWeights G w S_tp (vtx v0) (vtx x1) := by
  obtain ⟨wit, hw_mem, hcw⟩ := List.any_eq_true.mp hany
  exact sound_checkWitN hno hc hS_sub hinj hvtx_S hm_le hadj
    ((List.all_eq_true.mp hval) wit hw_mem) hcw

private def codeEdge {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ZMod 3) (c : ZMod 3) (v u : V) : ℕ :=
  if G.Adj v u then (c * w s(v, u)).val else 3

private lemma codeEdge_lt4 {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ZMod 3) (c : ZMod 3) (v u : V) : codeEdge G w c v u < 4 := by
  by_cases ha : G.Adj v u <;> simp only [codeEdge, ha, ↓reduceIte]
  · have := ZMod.val_lt (c * w s(v, u)); omega
  · decide

private lemma codeEdge_eq3_iff {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {c : ZMod 3} {v u : V} :
    (codeEdge G w c v u == 3) = true ↔ ¬ G.Adj v u := by
  by_cases ha : G.Adj v u
  · refine ⟨fun h => ?_, fun h => (h ha).elim⟩
    simp only [codeEdge, ha, ↓reduceIte, beq_iff_eq] at h
    have := ZMod.val_lt (c * w s(v, u)); omega
  · simp [codeEdge, ha]

private lemma codeEdge_lt3_iff {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {c : ZMod 3} {v u : V} :
    codeEdge G w c v u < 3 ↔ G.Adj v u := by
  by_cases ha : G.Adj v u <;> simp only [codeEdge, ha, ↓reduceIte]
  · exact iff_of_true (ZMod.val_lt _) trivial
  · decide

private lemma codeEdge_spec {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {c : ZMod 3} {v u : V} (hc : c ≠ 0)
    (h : codeEdge G w c v u < 3) :
    G.Adj v u ∧ w s(v, u) = c * (codeEdge G w c v u : ZMod 3) := by
  have ha : G.Adj v u := codeEdge_lt3_iff.mp h
  refine ⟨ha, ?_⟩
  simp only [codeEdge, ha, ↓reduceIte, ZMod.natCast_zmod_val]
  exact (zmod3_inv_mul hc).symm

private lemma codeEdge_spec_symm {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {c : ZMod 3} {v u : V} (hc : c ≠ 0)
    (h : codeEdge G w c v u < 3) :
    G.Adj u v ∧ w s(u, v) = c * (codeEdge G w c v u : ZMod 3) := by
  obtain ⟨ha, hw⟩ := codeEdge_spec hc h
  exact ⟨ha.symm, by rw [Sym2.eq_swap]; exact hw⟩

private lemma m_bound_codeEdge {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ZMod 3) (c : ZMod 3) {C : Finset V} {m : V → ℕ}
    {v u : V} {d : ℕ} (hdeg : 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u))
    (hd : degIn G C u ≤ d) :
    (if codeEdge G w c v u == 3 then 4 - d else 3 - d) ≤ m u := by
  by_cases ha : G.Adj v u
  · have hne3 : (codeEdge G w c v u == 3) = false := by
      rw [Bool.eq_false_iff]; exact fun h => (codeEdge_eq3_iff.mp h) ha
    simp only [hne3, Bool.false_eq_true, ↓reduceIte]; simp only [ha, ↓reduceIte] at hdeg; omega
  · have heq3 : (codeEdge G w c v u == 3) = true := codeEdge_eq3_iff.mpr ha
    simp only [heq3, ↓reduceIte]; simp only [ha, ↓reduceIte] at hdeg; omega

/-! ## 4. Kernel-Checked `Nat` Witness Tables for All 13 Core Obligations -/

private def validWitTailStruct (N p0 r0 : ℕ) : Wit → Bool
  | .zeroCyc a b rest =>
    !(((a == p0) && (b == r0)) || ((a == r0) && (b == p0))) &&
      validWitStruct N false none (.zeroCyc a b rest)
  | w => validWitStruct N false none w

private def specThmAN (wxy wxz wyz wvz : ℕ) : ℕ → ℕ → ℕ
  | 0, 1 | 1, 0 => wxy
  | 0, 2 | 2, 0 => wxz
  | 1, 2 | 2, 1 => wyz
  | 3, 0 | 0, 3 | 3, 1 | 1, 3 => 1
  | 3, 2 | 2, 3 => wvz
  | _, _ => 3

private def mThmAN (wvz : ℕ) : ℕ → ℕ
  | 0 | 1 => 1
  | 2 | 3 => if wvz == 3 then 2 else 1
  | _ => 0

private def specB4N (isK4 : Bool) (o0 o1 o2 o3 : ℕ) : ℕ → ℕ → ℕ
  | 0, 1 | 1, 0 => if isK4 then 0 else 3
  | 2, 3 | 3, 2 => 0
  | 0, 2 | 2, 0 | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 1, 3 | 3, 1 => 1
  | 4, 0 | 0, 4 => o0
  | 4, 1 | 1, 4 => o1
  | 4, 2 | 2, 4 => o2
  | 4, 3 | 3, 4 => o3
  | _, _ => 3

private def mB4N (isK4 : Bool) (o0 o1 o2 o3 : ℕ) : ℕ → ℕ :=
  let m0 := if isK4 then (if o0 == 3 then 1 else 0) else (if o0 == 3 then 2 else 1)
  let m1 := if isK4 then (if o1 == 3 then 1 else 0) else (if o1 == 3 then 2 else 1)
  let m2 := if o2 == 3 then 1 else 0
  let m3 := if o3 == 3 then 1 else 0
  let mv := natMax (natMax m0 m1) (natMax m2 m3)
  fun k => match k with | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3 | 4 => mv | _ => 0

private def specBPocketN (o0 o1 o2 o3 o4 : ℕ) : ℕ → ℕ → ℕ
  | 2, 3 | 3, 2 | 4, 0 | 0, 4 | 4, 1 | 1, 4 => 0
  | 0, 2 | 2, 0 | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 1, 3 | 3, 1 => 1
  | 5, 0 | 0, 5 => o0
  | 5, 1 | 1, 5 => o1
  | 5, 2 | 2, 5 => o2
  | 5, 3 | 3, 5 => o3
  | 5, 4 | 4, 5 => o4
  | _, _ => 3

private def mBPocketN (o0 o1 o2 o3 o4 : ℕ) : ℕ → ℕ :=
  let m0 := if o0 == 3 then 1 else 0
  let m1 := if o1 == 3 then 1 else 0
  let m2 := if o2 == 3 then 1 else 0
  let m3 := if o3 == 3 then 1 else 0
  let m4 := if o4 == 3 then 2 else 1
  let mv := natMax (natMax (natMax m0 m1) (natMax m2 m3)) m4
  fun k => match k with | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3 | 4 => m4 | 5 => mv | _ => 0

private def specC1_4N (isK4 : Bool) (wrl wvl o0 o1 o2 o3 : ℕ) : ℕ → ℕ → ℕ
  | 0, 4 | 4, 0 => wrl
  | 5, 4 | 4, 5 => wvl
  | 5, 0 | 0, 5 => o0
  | 5, 1 | 1, 5 => o1
  | 5, 2 | 2, 5 => o2
  | 5, 3 | 3, 5 => o3
  | i, j => if Nat.ble i 3 && Nat.ble j 3 then specB4N isK4 o0 o1 o2 o3 i j else 3

private def mC1_4N (isK4 : Bool) (o1 o2 o3 : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => if isK4 then (if o1 == 3 then 1 else 0) else (if o1 == 3 then 2 else 1)
  | 2 => if o2 == 3 then 1 else 0
  | 3 => if o3 == 3 then 1 else 0
  | 4 | 5 => 2
  | _ => 0

private def specC1_PocketN (wrl wvl o0 o1 o2 o3 o4 : ℕ) : ℕ → ℕ → ℕ
  | 4, 5 | 5, 4 => wrl
  | 6, 5 | 5, 6 => wvl
  | 6, 0 | 0, 6 => o0
  | 6, 1 | 1, 6 => o1
  | 6, 2 | 2, 6 => o2
  | 6, 3 | 3, 6 => o3
  | 6, 4 | 4, 6 => o4
  | i, j => if Nat.ble i 4 && Nat.ble j 4 then specBPocketN o0 o1 o2 o3 o4 i j else 3

private def mC1_PocketN (o0 o1 o2 o3 : ℕ) : ℕ → ℕ
  | 0 => if o0 == 3 then 1 else 0
  | 1 => if o1 == 3 then 1 else 0
  | 2 => if o2 == 3 then 1 else 0
  | 3 => if o3 == 3 then 1 else 0
  | 4 => 0
  | 5 | 6 => 2
  | _ => 0

private def specC2_4N (isK4 : Bool) (wt wpl wvp wvl o0 o1 o2 o3 : ℕ) : ℕ → ℕ → ℕ
  | 4, 0 | 0, 4 => wt
  | 4, 5 | 5, 4 => wpl
  | 6, 4 | 4, 6 => wvp
  | 6, 5 | 5, 6 => wvl
  | 6, 0 | 0, 6 => o0
  | 6, 1 | 1, 6 => o1
  | 6, 2 | 2, 6 => o2
  | 6, 3 | 3, 6 => o3
  | i, j => if Nat.ble i 3 && Nat.ble j 3 then specB4N isK4 o0 o1 o2 o3 i j else 3

private def mC2_4N (isK4 : Bool) (o1 o2 o3 : ℕ) : ℕ → ℕ
  | 0 | 4 => 0
  | 1 => if isK4 then (if o1 == 3 then 1 else 0) else (if o1 == 3 then 2 else 1)
  | 2 => if o2 == 3 then 1 else 0
  | 3 => if o3 == 3 then 1 else 0
  | 5 | 6 => 2
  | _ => 0

private def specC2_PocketN (wt wpl wvp wvl o0 o1 o2 o3 o4 : ℕ) : ℕ → ℕ → ℕ
  | 5, 4 | 4, 5 => wt
  | 5, 6 | 6, 5 => wpl
  | 7, 5 | 5, 7 => wvp
  | 7, 6 | 6, 7 => wvl
  | 7, 0 | 0, 7 => o0
  | 7, 1 | 1, 7 => o1
  | 7, 2 | 2, 7 => o2
  | 7, 3 | 3, 7 => o3
  | 7, 4 | 4, 7 => o4
  | i, j => if Nat.ble i 4 && Nat.ble j 4 then specBPocketN o0 o1 o2 o3 o4 i j else 3

private def mC2_PocketN (o0 o1 o2 o3 : ℕ) : ℕ → ℕ
  | 0 => if o0 == 3 then 1 else 0
  | 1 => if o1 == 3 then 1 else 0
  | 2 => if o2 == 3 then 1 else 0
  | 3 => if o3 == 3 then 1 else 0
  | 4 | 5 => 0
  | 6 | 7 => 2
  | _ => 0

private def witsThmA : List Wit := [
  .cfgC3 0 2 [2] [3, 1, 2] [1, 2],
  .zeroCyc 0 1 [3, 2, 1],
  .cfgC3 0 1 [1] [2, 3, 1] [2, 1],
  .cfgC2 2 3 [0, 1, 3] [1, 0, 3],
  .zeroCyc 0 1 [2, 3, 1],
  .cfgC2 2 3 [0, 1, 3] [0, 3],
  .cfgC3 0 2 [2] [1, 3, 2] [1, 2],
  .zeroCyc 0 2 [3, 2],
  .zeroCyc 1 2 [3, 2]
]

private def witsB1D : List Wit := [
  .twoPaths 4 0 [3, 1, 2, 0] [3, 0],
  .twoPaths 4 0 [2, 1, 3, 0] [2, 0],
  .twoPaths 4 2 [1, 3, 0, 2] [1, 2],
  .twoPaths 4 2 [0, 3, 1, 2] [0, 2]
]

private def witsB2D : List Wit := [
  .cfgC2 0 4 [2, 1, 3, 4] [2, 3, 4],
  .cfgC2 1 4 [3, 0, 2, 4] [2, 4],
  .zeroCyc 0 2 [3, 1, 4, 2],
  .cfgC3 1 4 [4] [3, 0, 2, 4] [2, 4],
  .zeroCyc 1 2 [4, 2],
  .cfgC3 3 4 [2, 4] [0, 2, 1, 4] [0, 2, 4],
  .cfgC3 0 4 [2, 4] [2, 1, 4] [3, 1, 2, 4],
  .zeroCyc 0 2 [4, 3, 1, 2],
  .cfgC3 0 4 [4] [2, 1, 3, 4] [2, 3, 4],
  .zeroCyc 0 2 [4, 3, 2],
  .zeroCyc 0 2 [4, 1, 2],
  .cfgC3 2 3 [3] [0, 4, 1, 3] [0, 3],
  .cfgC3 2 4 [3, 4] [1, 3, 0, 4] [0, 3, 4],
  .zeroCyc 2 3 [4, 3],
  .cfgC3 2 4 [1, 4] [1, 3, 0, 4] [0, 3, 1, 4],
  .cfgC3 1 4 [2, 3, 4] [2, 0, 4] [2, 0, 3, 4],
  .cfgC3 2 4 [0, 4] [0, 3, 1, 4] [1, 3, 0, 4]
]

private def witsB1K : List Wit := [
  .twoPaths 4 0 [3, 1, 2, 0] [3, 0],
  .twoPaths 4 3 [2, 3] [2, 0, 1, 3],
  .twoPaths 4 2 [1, 3, 0, 2] [1, 0, 2],
  .twoPaths 4 1 [0, 1] [0, 2, 1],
  .zeroCyc 0 1 [4, 1],
  .zeroCyc 0 2 [4, 1, 2],
  .zeroCyc 0 1 [2, 4, 1],
  .zeroCyc 0 2 [3, 1, 4, 2],
  .zeroCyc 0 1 [4, 2, 1],
  .zeroCyc 2 3 [4, 3],
  .zeroCyc 0 1 [4, 3, 2, 1],
  .zeroCyc 0 2 [4, 3, 1, 2]
]

private def witsB2K : List Wit := [
  .zeroCyc 2 3 [4, 3],
  .zeroCyc 0 1 [3, 4, 2, 1],
  .cfgC3 0 4 [1, 2, 3, 4] [1, 2, 4] [2, 1, 3, 4],
  .cfgC3 0 1 [1] [2, 4, 3, 1] [2, 1],
  .zeroCyc 0 2 [3, 4, 1, 2],
  .cfgC3 0 4 [1, 4] [2, 1, 3, 4] [1, 2, 3, 4],
  .zeroCyc 0 1 [3, 4, 1],
  .zeroCyc 0 2 [3, 1, 4, 2],
  .cfgC3 0 4 [1, 4] [3, 1, 2, 4] [1, 2, 4],
  .zeroCyc 0 1 [2, 4, 1],
  .cfgC3 2 4 [3, 4] [0, 3, 1, 4] [0, 1, 3, 4],
  .cfgC3 3 4 [2, 4] [0, 2, 1, 4] [0, 1, 2, 4],
  .cfgC3 2 4 [0, 1, 4] [0, 1, 3, 4] [0, 3, 1, 4],
  .cfgC3 3 4 [0, 1, 4] [0, 1, 2, 4] [0, 2, 1, 4],
  .zeroCyc 0 2 [4, 3, 1, 2],
  .cfgC3 1 4 [0, 4] [2, 0, 3, 4] [0, 2, 3, 4],
  .zeroCyc 0 1 [4, 3, 2, 1],
  .zeroCyc 0 3 [4, 2, 1, 3],
  .cfgC3 1 4 [0, 4] [3, 0, 2, 4] [0, 2, 4],
  .zeroCyc 0 1 [4, 2, 1],
  .zeroCyc 0 1 [4, 1],
  .zeroCyc 0 2 [4, 1, 2],
  .cfgC3 2 3 [3] [0, 4, 1, 3] [0, 1, 3],
  .cfgC3 2 4 [3, 4] [1, 3, 0, 4] [0, 1, 3, 4],
  .cfgC3 3 4 [2, 4] [1, 2, 0, 4] [0, 1, 2, 4],
  .cfgC3 1 4 [0, 2, 3, 4] [2, 0, 4] [0, 4],
  .cfgC3 1 4 [0, 2, 4] [2, 0, 4] [0, 4]
]

private def witsB1P : List Wit := [
  .twoPaths 5 0 [4, 0] [4, 1, 2, 0],
  .twoPaths 5 4 [3, 0, 2, 1, 4] [3, 0, 4],
  .twoPaths 5 3 [2, 3] [2, 0, 3],
  .twoPaths 5 2 [1, 3, 0, 2] [1, 2],
  .twoPaths 5 1 [0, 4, 1] [0, 2, 1]
]

private def witsB2P : List Wit := [
  .cfgC2 4 5 [0, 2, 1, 3, 5] [0, 2, 3, 5],
  .zeroCyc 0 2 [4, 5, 3, 1, 2],
  .cfgC3 0 4 [4] [2, 1, 3, 5, 4] [2, 1, 4],
  .zeroCyc 0 2 [4, 5, 3, 2],
  .cfgC2 4 5 [0, 3, 1, 2, 5] [0, 2, 5],
  .zeroCyc 0 2 [3, 1, 4, 5, 2],
  .cfgC3 1 4 [4] [3, 0, 2, 5, 4] [2, 0, 4],
  .zeroCyc 0 2 [4, 5, 2],
  .cfgC2 4 5 [1, 5] [0, 2, 1, 5],
  .zeroCyc 1 4 [5, 4],
  .zeroCyc 0 2 [4, 5, 1, 2],
  .cfgC3 3 4 [0, 2, 1, 4] [0, 4] [0, 2, 1, 5, 4],
  .cfgC2 4 5 [0, 5] [1, 2, 0, 5],
  .zeroCyc 0 4 [5, 4],
  .zeroCyc 0 2 [5, 4, 1, 2],
  .cfgC3 2 4 [0, 3, 1, 4] [0, 4] [1, 3, 0, 5, 4],
  .zeroCyc 0 2 [5, 3, 2],
  .zeroCyc 2 3 [5, 3],
  .zeroCyc 0 2 [5, 3, 1, 2]
]

private def witsC1D : List Wit := [
  .cfgC2 4 5 [0, 2, 1, 3, 5] [0, 2, 3, 5],
  .cfgC2 4 5 [0, 3, 1, 2, 5] [0, 2, 5],
  .cfgC2 4 5 [5] [0, 2, 1, 5],
  .zeroCyc 0 2 [4, 5, 1, 2],
  .zeroCyc 0 4 [5, 4],
  .cfgC2 4 5 [5] [0, 5],
  .cfgC3 2 5 [1, 5] [1, 3, 0, 4, 5] [0, 3, 1, 5],
  .cfgC2 1 4 [2, 0, 5, 4] [2, 0, 4],
  .cfgC3 2 3 [3] [0, 4, 5, 1, 3] [0, 3],
  .cfgC3 2 4 [1, 5, 4] [1, 3, 0, 4] [0, 3, 1, 5, 4],
  .cfgC2 1 5 [2, 0, 4, 5] [2, 0, 5],
  .cfgC3 2 4 [0, 4] [0, 3, 1, 5, 4] [1, 3, 0, 4]
]

private def witsC1K : List Wit := [
  .cfgC2 4 5 [0, 2, 1, 3, 5] [0, 1, 2, 3, 5],
  .cfgC2 4 5 [0, 3, 1, 2, 5] [0, 1, 2, 5],
  .cfgC2 4 5 [0, 1, 5] [0, 2, 1, 5],
  .zeroCyc 0 4 [5, 4],
  .cfgC2 4 5 [5] [0, 5],
  .cfgC3 1 4 [0, 4] [2, 0, 5, 4] [0, 5, 4],
  .cfgC3 1 4 [0, 4] [0, 5, 4] [2, 0, 4],
  .cfgC3 1 5 [0, 5] [2, 0, 4, 5] [0, 4, 5],
  .cfgC3 1 4 [0, 5, 4] [0, 4] [2, 0, 5, 4],
  .cfgC3 1 4 [0, 5, 4] [2, 0, 4] [0, 4],
  .cfgC3 1 5 [0, 5] [0, 4, 5] [2, 0, 5]
]

private def witsC1P : List Wit := [
  .zeroCyc 4 5 [6, 5],
  .cfgC2 5 6 [6] [4, 6],
  .cfgC2 5 6 [4, 0, 2, 1, 3, 6] [4, 0, 2, 3, 6],
  .cfgC2 5 6 [4, 0, 3, 1, 2, 6] [4, 0, 2, 6],
  .cfgC2 5 6 [4, 1, 6] [4, 0, 2, 1, 6],
  .cfgC2 5 6 [4, 0, 6] [4, 1, 2, 0, 6],
  .cfgC3 0 5 [4, 5] [2, 1, 4, 6, 5] [2, 1, 4, 5],
  .cfgC3 0 5 [2, 1, 4, 6, 5] [4, 6, 5] [2, 1, 4, 5],
  .cfgC3 0 6 [4, 6] [2, 1, 4, 5, 6] [2, 1, 4, 6],
  .cfgC3 0 5 [2, 1, 4, 5] [4, 5] [2, 1, 4, 6, 5],
  .cfgC3 0 5 [4, 6, 5] [2, 1, 4, 5] [2, 1, 4, 6, 5],
  .cfgC3 0 6 [2, 1, 4, 5, 6] [4, 5, 6] [2, 1, 4, 6]
]

private def witsC2D : List Wit := [
  .cfgC2 5 6 [6] [4, 6],
  .zeroCyc 4 5 [6, 5],
  .cfgC2 1 5 [2, 0, 4, 6, 5] [2, 0, 4, 5],
  .cfgC2 5 6 [4, 6] [4, 0, 2, 1, 6],
  .cfgC3 1 5 [6, 4, 5] [2, 0, 4, 6, 5] [2, 0, 4, 5],
  .cfgC3 2 5 [1, 3, 0, 4, 5] [0, 4, 5] [0, 3, 1, 6, 4, 5],
  .cfgC2 5 6 [4, 0, 3, 1, 2, 6] [4, 0, 2, 6],
  .cfgC2 1 6 [2, 0, 4, 5, 6] [2, 0, 4, 6],
  .zeroCyc 0 2 [4, 6, 1, 2],
  .cfgC3 2 6 [1, 3, 0, 4, 5, 6] [0, 4, 5, 6] [0, 3, 1, 6],
  .cfgC3 2 5 [0, 4, 5] [0, 3, 1, 6, 4, 5] [1, 3, 0, 4, 5],
  .cfgC3 2 6 [0, 4, 5, 6] [0, 3, 1, 6] [1, 3, 0, 4, 5, 6],
  .cfgC3 2 5 [0, 3, 1, 6, 4, 5] [1, 3, 0, 4, 6, 5] [0, 4, 6, 5],
  .cfgC3 1 5 [6, 4, 5] [2, 0, 4, 5] [2, 0, 4, 6, 5]
]

private def witsC2K : List Wit := [
  .cfgC2 5 6 [6] [4, 6],
  .zeroCyc 4 5 [6, 5],
  .cfgC3 1 5 [0, 4, 5] [2, 0, 4, 6, 5] [0, 4, 6, 5],
  .cfgC2 5 6 [4, 0, 1, 6] [4, 6],
  .cfgC2 5 6 [4, 0, 2, 1, 6] [4, 0, 1, 6],
  .cfgC3 1 5 [0, 4, 5] [0, 4, 6, 5] [2, 0, 4, 5],
  .cfgC3 1 6 [0, 4, 6] [2, 0, 4, 5, 6] [0, 4, 5, 6],
  .cfgC3 1 5 [0, 4, 6, 5] [0, 4, 5] [2, 0, 4, 6, 5],
  .cfgC3 1 6 [0, 4, 6] [0, 4, 5, 6] [2, 0, 4, 6],
  .cfgC3 1 5 [0, 4, 6, 5] [2, 0, 4, 5] [0, 4, 5],
  .cfgC3 1 5 [2, 0, 4, 5] [0, 4, 5] [0, 4, 6, 5],
  .cfgC3 1 6 [0, 4, 5, 6] [0, 4, 6] [2, 0, 4, 5, 6],
  .cfgC3 1 5 [2, 0, 4, 6, 5] [0, 4, 6, 5] [0, 4, 5],
  .cfgC3 1 6 [2, 0, 4, 6] [0, 4, 6] [0, 4, 5, 6],
  .cfgC3 1 6 [2, 0, 4, 5, 6] [0, 4, 5, 6] [0, 4, 6],
  .cfgC3 1 6 [0, 4, 5, 6] [2, 0, 4, 6] [0, 4, 6]
]

private def witsC2P : List Wit := [
  .cfgC2 6 7 [7] [5, 7],
  .zeroCyc 5 6 [7, 6],
  .cfgC3 0 6 [4, 5, 6] [2, 1, 4, 5, 7, 6] [2, 1, 4, 5, 6],
  .cfgC2 6 7 [5, 4, 0, 7] [5, 7],
  .cfgC2 6 7 [5, 4, 1, 2, 0, 7] [5, 4, 0, 7],
  .cfgC3 0 6 [2, 1, 4, 5, 7, 6] [4, 5, 7, 6] [2, 1, 4, 5, 6],
  .cfgC3 0 7 [4, 5, 7] [2, 1, 4, 5, 6, 7] [2, 1, 4, 5, 7],
  .cfgC3 0 6 [2, 1, 4, 5, 6] [4, 5, 6] [2, 1, 4, 5, 7, 6],
  .cfgC3 0 7 [2, 1, 4, 5, 6, 7] [4, 5, 6, 7] [2, 1, 4, 5, 7],
  .cfgC3 0 6 [4, 5, 7, 6] [2, 1, 4, 5, 6] [2, 1, 4, 5, 7, 6],
  .cfgC3 0 6 [2, 1, 4, 5, 6] [2, 1, 4, 5, 7, 6] [4, 5, 7, 6],
  .cfgC3 0 7 [2, 1, 4, 5, 7] [4, 5, 7] [2, 1, 4, 5, 6, 7],
  .cfgC3 0 6 [2, 1, 4, 5, 7, 6] [2, 1, 4, 5, 6] [4, 5, 6],
  .cfgC3 0 7 [2, 1, 4, 5, 7] [2, 1, 4, 5, 6, 7] [4, 5, 6, 7],
  .cfgC3 0 7 [2, 1, 4, 5, 6, 7] [2, 1, 4, 5, 7] [4, 5, 7],
  .cfgC3 0 7 [4, 5, 6, 7] [2, 1, 4, 5, 7] [2, 1, 4, 5, 6, 7]
]

private theorem witsThmA_v : witsThmA.all (validWitStruct 4 true none) = true := by decide +kernel
private theorem witsB1D_v : witsB1D.all (validWitStruct 5 true (some 4)) = true := by decide +kernel
private theorem witsB2D_v : witsB2D.all (validWitStruct 5 true none) = true := by decide +kernel
private theorem witsB1K_v : witsB1K.all (validWitStruct 5 true (some 4)) = true := by decide +kernel
private theorem witsB2K_v : witsB2K.all (validWitStruct 5 true none) = true := by decide +kernel
private theorem witsB1P_v : witsB1P.all (validWitStruct 6 true (some 5)) = true := by decide +kernel
private theorem witsB2P_v : witsB2P.all (validWitStruct 6 true none) = true := by decide +kernel
private theorem witsC1D_v : witsC1D.all (validWitStruct 6 false none) = true := by decide +kernel
private theorem witsC1K_v : witsC1K.all (validWitStruct 6 false none) = true := by decide +kernel
private theorem witsC1P_v : witsC1P.all (validWitStruct 7 false none) = true := by decide +kernel
private theorem witsC2D_v : witsC2D.all (validWitTailStruct 7 4 0) = true := by decide +kernel
private theorem witsC2K_v : witsC2K.all (validWitTailStruct 7 4 0) = true := by decide +kernel
private theorem witsC2P_v : witsC2P.all (validWitTailStruct 8 5 4) = true := by decide +kernel

private theorem thmA_okN :
    (allNat3 fun wxy => allNat3 fun wxz => allNat3 fun wyz => allNat4 fun wvz =>
      !(((wxy == 0) && ((wxz + wyz) % 3 == 2)) || ((wxy == 2) && ((wxz + wyz) % 3 == 0))) ||
        (((wvz == 3) || (wvz == 0)) && (wxy == 0) && (wxz == 1) && (wyz == 1)) ||
        witsThmA.any (checkWitN (specThmAN wxy wxz wyz wvz) (mThmAN wvz))) = true := by
  decide +kernel

private theorem b1D_okN :
    (allNat4 fun o0 => allNat4 fun o1 => allNat4 fun o2 => allNat4 fun o3 =>
      ((o0 == 3) && (o1 == 3) && (o2 == 3) && (o3 == 3)) ||
        witsB1D.any (checkWitN (specB4N false o0 o1 o2 o3) (mB4N false o0 o1 o2 o3))) = true := by
  decide +kernel

private theorem b2D_okN :
    (allNat4 fun o0 => allNat4 fun o1 => allNat4 fun o2 => allNat4 fun o3 =>
      ((o0 == 3) && (o1 == 3) && (o2 == 3) && (o3 == 3)) ||
        ((Nat.ble o0 2) && (o1 == 3) && (o2 == 3) && (o3 == 3)) ||
        ((o0 == 3) && (Nat.ble o1 2) && (o2 == 3) && (o3 == 3)) ||
        ((o0 == 0) && (o1 == 0) && (o2 == 3) && (o3 == 3)) ||
        witsB2D.any (checkWitN (specB4N false o0 o1 o2 o3) (mB4N false o0 o1 o2 o3))) = true := by
  decide +kernel

private theorem b1K_okN :
    (allNat4 fun o0 => allNat4 fun o1 => allNat4 fun o2 => allNat4 fun o3 =>
      ((o0 == 3) && (o1 == 3) && (o2 == 3) && (o3 == 3)) ||
        witsB1K.any (checkWitN (specB4N true o0 o1 o2 o3) (mB4N true o0 o1 o2 o3))) = true := by
  decide +kernel

private theorem b2K_okN :
    (allNat4 fun o0 => allNat4 fun o1 => allNat4 fun o2 => allNat4 fun o3 =>
      ((o0 == 3) && (o1 == 3) && (o2 == 3) && (o3 == 3)) ||
        ((Nat.ble o0 2) && (o1 == 3) && (o2 == 3) && (o3 == 3)) ||
        ((o0 == 3) && (Nat.ble o1 2) && (o2 == 3) && (o3 == 3)) ||
        ((o0 == 3) && (o1 == 3) && (Nat.ble o2 2) && (o3 == 3)) ||
        ((o0 == 3) && (o1 == 3) && (o2 == 3) && (Nat.ble o3 2)) ||
        witsB2K.any (checkWitN (specB4N true o0 o1 o2 o3) (mB4N true o0 o1 o2 o3))) = true := by
  decide +kernel

private theorem b1P_okN :
    (allNat4 fun o0 => allNat4 fun o1 => allNat4 fun o2 => allNat4 fun o3 => allNat4 fun o4 =>
      ((o0 == 3) && (o1 == 3) && (o2 == 3) && (o3 == 3) && (o4 == 3)) ||
        witsB1P.any (checkWitN (specBPocketN o0 o1 o2 o3 o4) (mBPocketN o0 o1 o2 o3 o4))) =
      true := by decide +kernel

private theorem b2P_okN :
    (allNat4 fun o0 => allNat4 fun o1 => allNat4 fun o2 => allNat4 fun o3 => allNat4 fun o4 =>
      ((o0 == 3) && (o1 == 3) && (o2 == 3) && (o3 == 3) && (o4 == 3)) ||
        ((o0 == 3) && (o1 == 3) && (o2 == 3) && (o3 == 3) && (Nat.ble o4 2)) ||
        witsB2P.any (checkWitN (specBPocketN o0 o1 o2 o3 o4) (mBPocketN o0 o1 o2 o3 o4))) =
      true := by decide +kernel

private theorem c1D_okN :
    (allNat3 fun wrl => allNat3 fun wvl =>
      allNat4 fun o0 => allNat4 fun o1 => allNat4 fun o2 => allNat4 fun o3 =>
        ((o0 == 3) && (o1 == 3) && (o2 == 3) && (o3 == 3)) ||
          witsC1D.any (checkWitN (specC1_4N false wrl wvl o0 o1 o2 o3)
            (mC1_4N false o1 o2 o3))) = true := by decide +kernel

private theorem c1K_okN :
    (allNat3 fun wrl => allNat3 fun wvl =>
      allNat4 fun o0 => allNat4 fun o1 => allNat4 fun o2 => allNat4 fun o3 =>
        ((o0 == 3) && (o1 == 3) && (o2 == 3) && (o3 == 3)) ||
          witsC1K.any (checkWitN (specC1_4N true wrl wvl o0 o1 o2 o3)
            (mC1_4N true o1 o2 o3))) = true := by decide +kernel

private theorem c1P_okN :
    (allNat3 fun wrl => allNat3 fun wvl => allNat3 fun ox =>
      witsC1P.any (checkWitN (specC1_PocketN wrl wvl ox 3 3 3 3) (mC1_PocketN 0 0 0 0)) &&
      witsC1P.any (checkWitN (specC1_PocketN wrl wvl 3 ox 3 3 3) (mC1_PocketN 0 0 0 0)) &&
      witsC1P.any (checkWitN (specC1_PocketN wrl wvl 3 3 ox 3 3) (mC1_PocketN 0 0 0 0)) &&
      witsC1P.any (checkWitN (specC1_PocketN wrl wvl 3 3 3 ox 3) (mC1_PocketN 0 0 0 0)) &&
      witsC1P.any (checkWitN (specC1_PocketN wrl wvl 3 3 3 3 ox) (mC1_PocketN 3 3 3 3))) =
      true := by decide +kernel

private theorem c2D_okN :
    (allNat3 fun wt => allNat3 fun wpl => allNat3 fun wvp =>
      let wvl := Nat.mod (Nat.add wvp wpl) 3
      Nat.beq wvl 0 ||
        (allNat4 fun o1 => allNat4 fun o2 =>
          witsC2D.any (checkWitN (specC2_4N false wt wpl wvp wvl 3 o1 o2 3)
            (mC2_4N false o1 o2 0)))) = true := by decide +kernel

private theorem c2K_okN :
    (allNat3 fun wt => allNat3 fun wpl => allNat3 fun wvp =>
      let wvl := Nat.mod (Nat.add wvp wpl) 3
      Nat.beq wvl 0 ||
        (allNat4 fun o1 =>
          witsC2K.any (checkWitN (specC2_4N true wt wpl wvp wvl 3 o1 3 3)
            (mC2_4N true o1 0 0)))) = true := by decide +kernel

private theorem c2P_okN :
    (allNat3 fun wt => allNat3 fun wpl => allNat3 fun wvp =>
      let wvl := Nat.mod (Nat.add wvp wpl) 3
      Nat.beq wvl 0 ||
        (allNat4 fun o0 =>
          witsC2P.any (checkWitN (specC2_PocketN wt wpl wvp wvl o0 3 3 3 3)
            (mC2_PocketN o0 0 0 0)))) = true := by decide +kernel

/-! ## 5. Theorem A (`|C| = 3` `StalledC2`) and Shared Core Model Helpers -/

private lemma degIn_le_card_sub_three {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) {u z₁ z₂ : V} (hu : u ∈ S) (hz₁ : z₁ ∈ S)
    (hz₂ : z₂ ∈ S) (h1u : z₁ ≠ u) (h2u : z₂ ≠ u) (h21 : z₂ ≠ z₁)
    (hn1 : ¬ G.Adj u z₁) (hn2 : ¬ G.Adj u z₂) :
    degIn G S u ≤ S.card - 3 := by
  have hsub : S.filter (G.Adj u) ⊆ ((S.erase u).erase z₁).erase z₂ := by
    intro z hz; rw [Finset.mem_filter] at hz
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
    · rintro rfl; exact hn2 hz.2
    · rintro rfl; exact hn1 hz.2
    · exact Finset.mem_erase.mpr ⟨hz.2.ne', hz.1⟩
  have hz1E : z₁ ∈ S.erase u := Finset.mem_erase.mpr ⟨h1u, hz₁⟩
  have hz2E : z₂ ∈ (S.erase u).erase z₁ :=
    Finset.mem_erase.mpr ⟨h21, Finset.mem_erase.mpr ⟨h2u, hz₂⟩⟩
  calc degIn G S u = (S.filter (G.Adj u)).card := rfl
    _ ≤ (((S.erase u).erase z₁).erase z₂).card := Finset.card_le_card hsub
    _ = ((S.erase u).erase z₁).card - 1 := Finset.card_erase_of_mem hz2E
    _ = (S.erase u).card - 1 - 1 := by rw [Finset.card_erase_of_mem hz1E]
    _ = S.card - 1 - 1 - 1 := by rw [Finset.card_erase_of_mem hu]
    _ = S.card - 3 := by omega

private lemma nat_lt3_eq_of_zmod3 {n k : ℕ} (hn : n < 3) (hk : k < 3)
    (h : (n : ZMod 3) = (k : ZMod 3)) : n = k := by
  match n, k with
  | 0, 0 | 1, 1 | 2, 2 => rfl
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => revert h; decide +kernel
  | m + 3, _ => omega
  | _, m + 3 => omega

private lemma zmod3_mul_two_c {c : ZMod 3} (hc : c ≠ 0) : c * (2 * c) = (2 : ℕ) := by
  revert c hc; decide +kernel

private lemma zero_ne_two_mul {c : ZMod 3} (hc : c ≠ 0) : (0 : ZMod 3) ≠ 2 * c := by
  revert c hc; decide +kernel

private lemma card_three_eq_triple {V : Type*} [DecidableEq V] {C : Finset V} {x y : V}
    (hc : C.card = 3) (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    ∃ z ∈ C, x ≠ z ∧ y ≠ z ∧ C = {x, y, z} := by
  have hyE : y ∈ C.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have h1 : ((C.erase x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem hyE, Finset.card_erase_of_mem hx, hc]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
  have hzmem : z ∈ (C.erase x).erase y := by rw [hz]; simp
  rw [Finset.mem_erase, Finset.mem_erase] at hzmem
  refine ⟨z, hzmem.2.2, hzmem.2.1.symm, hzmem.1.symm, ?_⟩
  ext u; constructor
  · intro hu
    by_cases hux : u = x
    · simp [hux]
    · by_cases huy : u = y
      · simp [huy]
      · have huR : u ∈ (C.erase x).erase y :=
          Finset.mem_erase.mpr ⟨huy, Finset.mem_erase.mpr ⟨hux, hu⟩⟩
        rw [hz, Finset.mem_singleton] at huR; simp [huR]
  · intro hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hzmem.2.2

private lemma path_in_triple_cases {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z)
    {P : G.Walk x y} (hP : P.IsPath) (hPC : ∀ u ∈ P.support, u ∈ ({x, y, z} : Finset V)) :
    (G.Adj x y ∧ edgePathWeight w P = w s(x, y)) ∨
      (G.Adj x z ∧ G.Adj z y ∧ edgePathWeight w P = w s(x, z) + w s(z, y)) := by
  cases P with
  | nil => exact (hxy rfl).elim
  | @cons _ u₁ _ h1 P1 =>
    have hu1 : u₁ ∈ ({x, y, z} : Finset V) := hPC u₁ (by simp)
    rw [Walk.cons_isPath_iff] at hP; rcases hP with ⟨hP1, hx_not⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
    rcases hu1 with rfl | rfl | hu1z
    · exact (h1.ne rfl).elim
    · cases P1 with
      | nil => exact Or.inl ⟨h1, by simp⟩
      | @cons _ _ _ _ P2 =>
        rw [Walk.cons_isPath_iff] at hP1; exact (hP1.2 (Walk.end_mem_support P2)).elim
    · subst u₁; cases P1 with
      | nil => exact (hyz.symm rfl).elim
      | @cons _ u₂ _ h2 P2 =>
        have hu2 : u₂ ∈ ({x, y, z} : Finset V) := hPC u₂ (by simp)
        have hne_xu2 : u₂ ≠ x := by
          rintro rfl; exact hx_not (List.mem_cons_of_mem _ (Walk.start_mem_support P2))
        rw [Walk.cons_isPath_iff] at hP1; rcases hP1 with ⟨hP2, _⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu2
        rcases hu2 with hu2x | hu2y | hu2z
        · exact (hne_xu2 hu2x).elim
        · subst u₂; cases P2 with
          | nil => exact Or.inr ⟨h1, h2, by simp⟩
          | @cons _ _ _ _ P3 =>
            rw [Walk.cons_isPath_iff] at hP2; exact (hP2.2 (Walk.end_mem_support P3)).elim
        · exact (h2.ne hu2z.symm).elim

/-- **Theorem A (`|C| = 3` `StalledC2` Core Birth):** -/
theorem stalledC2_card_three {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C : Finset V} {m : V → ℕ} {v : V}
    (hcard : C.card = 3) (hvU : v ∈ U) (hCE : C = U.erase v)
    (hno : NoZeroEdgeCycle G w) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u))
    (hst : StalledC2 G w m v C) :
    ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m ∨ (∃ r ∈ U, EscapingCore G w U r) := by
  obtain ⟨x, hxC, y, hyC, hxy, hvx, hvy, hmx, hmy, c, hc, hwvx, hwvy,
    P₀, P₂, hP₀, hP₂, hP₀C, hP₂C, hwP₀, hwP₂⟩ := hst
  obtain ⟨z, hzC, hxz, hyz, hCeq⟩ := card_three_eq_triple hcard hxC hyC hxy
  have hv_not_C : v ∉ C := by rw [hCE]; simp
  have hxv : x ≠ v := fun e => hv_not_C (e ▸ hxC)
  have hyv : y ≠ v := fun e => hv_not_C (e ▸ hyC)
  have hzv : z ≠ v := fun e => hv_not_C (e ▸ hzC)
  have hxU : x ∈ U := Finset.mem_of_mem_erase (hCE ▸ hxC)
  have hyU : y ∈ U := Finset.mem_of_mem_erase (hCE ▸ hyC)
  have hzU : z ∈ U := Finset.mem_of_mem_erase (hCE ▸ hzC)
  have hU_eq : U = {v, z, x, y} := by
    have hins : insert v C = U := by rw [hCE, Finset.insert_erase hvU]
    rw [← hins, hCeq]; ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
  have h0_c := path_in_triple_cases (w := w) hxy hyz hP₀ (fun u hu => hCeq ▸ hP₀C u hu)
  have h2_c := path_in_triple_cases (w := w) hxy hyz hP₂ (fun u hu => hCeq ▸ hP₂C u hu)
  have h02_ne := zero_ne_two_mul hc
  have htri : G.Adj x y ∧ G.Adj x z ∧ G.Adj z y ∧
      ((w s(x, y) = 0 ∧ w s(x, z) + w s(y, z) = 2 * c) ∨
       (w s(x, y) = 2 * c ∧ w s(x, z) + w s(y, z) = 0)) := by
    have hsw : s(z, y) = s(y, z) := Sym2.eq_swap
    rcases h0_c with ⟨hxyA, hw0⟩ | ⟨hxzA, hzyA, hw0⟩ <;>
      rcases h2_c with ⟨hxyB, hw2⟩ | ⟨hxzB, hzyB, hw2⟩
    · exact (h02_ne (by rw [← hwP₀, ← hwP₂, hw0, hw2])).elim
    · exact ⟨hxyA, hxzB, hzyB, Or.inl ⟨by rw [← hw0, hwP₀], by rw [← hsw, ← hw2, hwP₂]⟩⟩
    · exact ⟨hxyB, hxzA, hzyA, Or.inr ⟨by rw [← hw2, hwP₂], by rw [← hsw, ← hw0, hwP₀]⟩⟩
    · exact (h02_ne (by rw [← hwP₀, ← hwP₂, hw0, hw2])).elim
  rcases htri with ⟨hxyA, hxzA, hzyA, hw_cases⟩
  let wxy := (c * w s(x, y)).val; let wxz := (c * w s(x, z)).val
  let wyz := (c * w s(y, z)).val; let wvz := codeEdge G w c v z
  have hpairB : (((wxy == 0) && ((wxz + wyz) % 3 == 2)) ||
      ((wxy == 2) && ((wxz + wyz) % 3 == 0))) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    rcases hw_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine ⟨by simp [wxy, h1], nat_lt3_eq_of_zmod3 (Nat.mod_lt _ (by decide)) (by
      decide) ?_⟩
      rw [zmod3_cast_mod_add (ZMod.val_lt _) (ZMod.val_lt _), ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ← mul_add, h2, zmod3_mul_two_c hc]
    · right; refine ⟨nat_lt3_eq_of_zmod3 (ZMod.val_lt _) (by decide) ?_,
        nat_lt3_eq_of_zmod3 (Nat.mod_lt _ (by decide)) (by decide) ?_⟩
      · rw [ZMod.natCast_zmod_val, h1, zmod3_mul_two_c hc]
      · rw [zmod3_cast_mod_add (ZMod.val_lt _) (ZMod.val_lt _), ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val, ← mul_add, h2, mul_zero]; rfl
  have hcov := (allNat4_iff _).mp ((allNat3_iff _).mp ((allNat3_iff _).mp
    ((allNat3_iff _).mp thmA_okN wxy (ZMod.val_lt _)) wxz (ZMod.val_lt _))
    wyz (ZMod.val_lt _)) wvz (codeEdge_lt4 G w c v z)
  rw [hpairB] at hcov
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcov
  have hnd_v : ([v, z, x, y] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, hxy, not_false, by simp⟩
    · rintro (rfl | rfl | rfl); exact hzv rfl; exact hxv rfl; exact hyv rfl
    · rintro (rfl | rfl); exact hxz.symm rfl; exact hyz.symm rfl
  rcases hcov with ⟨⟨⟨hwvz30, hwxy0⟩, hwxz1⟩, hwyz1⟩ | hany
  · have hxy0 : w s(x, y) = 0 := by
      calc w s(x, y) = c * (c * w s(x, y)) := (zmod3_inv_mul hc).symm
        _ = c * (wxy : ZMod 3) := by rw [ZMod.natCast_zmod_val]
        _ = 0 := by rw [hwxy0]; simp
    have hzx_c : w s(z, x) = c := by
      calc w s(z, x) = w s(x, z) := congrArg w Sym2.eq_swap
        _ = c * (wxz : ZMod 3) := by rw [ZMod.natCast_zmod_val]; exact (zmod3_inv_mul hc).symm
        _ = c := by rw [hwxz1]; simp
    have hzy_c : w s(z, y) = c := by
      calc w s(z, y) = w s(y, z) := congrArg w Sym2.eq_swap
        _ = c * (wyz : ZMod 3) := by rw [ZMod.natCast_zmod_val]; exact (zmod3_inv_mul hc).symm
        _ = c := by rw [hwyz1]; simp
    rcases hwvz30 with hwvz3 | hwvz0
    · have h3eq : (codeEdge G w c v z == 3) = true := beq_iff_eq.mpr hwvz3
      have hnvz : ¬ G.Adj v z := codeEdge_eq3_iff.mp h3eq
      exact Or.inr (Or.inr (Or.inr ⟨v, hvU, Or.inl ⟨v, z, x, y, hnd_v, hU_eq, Or.inl rfl,
        hnvz, hxyA, hvx, hvy, hxzA.symm, hzyA, hxy0, c, hc, hwvx, hwvy, hzx_c, hzy_c⟩⟩))
    · have h0eq : codeEdge G w c v z = 0 := hwvz0
      obtain ⟨hvzA, hwvz_c⟩ := codeEdge_spec hc (by omega : codeEdge G w c v z < 3)
      have hwvz_z : w s(v, z) = 0 := by rw [hwvz_c, h0eq]; simp
      exact Or.inr (Or.inr (Or.inr ⟨v, hvU, Or.inr (Or.inl ⟨v, z, x, y, hnd_v, hU_eq, hvU,
        hvzA, hxyA, hvx, hvy, hxzA.symm, hzyA, hwvz_z, hxy0, c, hc, hwvx, hwvy, hzx_c, hzy_c⟩)⟩))
  · have hnd4 : ([x, y, z, v] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨?_, ?_, hzv, not_false, by simp⟩
      · rintro (rfl | rfl | rfl); exact hxy rfl; exact hxz rfl; exact hxv rfl
      · rintro (rfl | rfl); exact hyz rfl; exact hyv rfl
    let vtx := nthDef v [x, y, z, v]
    have hinj := nthDef_inj v hnd4
    have hvtx_U : ∀ k < 4, vtx k ∈ U := by
      intro k hk; match k with | 0 => exact hxU | 1 => exact hyU | 2 => exact hzU | 3 => exact hvU
    have hdegz : degIn G C z ≤ 2 := by have := degIn_le_card_sub_one G C hzC; omega
    have hmz := m_bound_codeEdge G w c (hdeg z hzC) hdegz
    have hm_le : ∀ k < 4, mThmAN wvz k ≤ m (vtx k) := by
      intro k hk
      match k with
      | 0 => change 1 ≤ m x; omega
      | 1 => change 1 ≤ m y; omega
      | 2 => change mThmAN wvz 2 ≤ m z; dsimp only [mThmAN, wvz]; exact hmz
      | 3 =>
        change mThmAN wvz 3 ≤ m v
        dsimp only [mThmAN, wvz]
        have hmvx := hvmax x hxU
        have hmvz := hvmax z hzU
        cases h3 : (codeEdge G w c v z == 3) <;>
          simp only [h3, Bool.false_eq_true, ↓reduceIte] at hmz ⊢ <;> omega
    have hadj : ∀ i < 4, ∀ j < 4, specThmAN wxy wxz wyz wvz i j < 3 →
        G.Adj (vtx i) (vtx j) ∧ w s(vtx i, vtx j) = c * (specThmAN wxy wxz wyz wvz i j : ZMod
      3) := by
      intro i hi j hj hlt
      match i, j with
      | 0, 1 => simp only [vtx, nthDef, specThmAN, wxy, ZMod.natCast_zmod_val]
                exact ⟨hxyA, (zmod3_inv_mul hc).symm⟩
      | 1, 0 => simp only [vtx, nthDef, specThmAN, wxy, ZMod.natCast_zmod_val, Sym2.eq_swap]
                exact ⟨hxyA.symm, (zmod3_inv_mul hc).symm⟩
      | 0, 2 => simp only [vtx, nthDef, specThmAN, wxz, ZMod.natCast_zmod_val]
                exact ⟨hxzA, (zmod3_inv_mul hc).symm⟩
      | 2, 0 => simp only [vtx, nthDef, specThmAN, wxz, ZMod.natCast_zmod_val, Sym2.eq_swap]
                exact ⟨hxzA.symm, (zmod3_inv_mul hc).symm⟩
      | 1, 2 => simp only [vtx, nthDef, specThmAN, wyz, ZMod.natCast_zmod_val]
                exact ⟨hzyA.symm, (zmod3_inv_mul hc).symm⟩
      | 2, 1 => simp only [vtx, nthDef, specThmAN, wyz, ZMod.natCast_zmod_val, Sym2.eq_swap]
                exact ⟨hzyA, (zmod3_inv_mul hc).symm⟩
      | 3, 0 => simp only [vtx, nthDef, specThmAN]; exact ⟨hvx, by rw [hwvx]; simp⟩
      | 0, 3 => simp only [vtx, nthDef, specThmAN]
                exact ⟨hvx.symm, by rw [Sym2.eq_swap, hwvx]; simp⟩
      | 3, 1 => simp only [vtx, nthDef, specThmAN]; exact ⟨hvy, by rw [hwvy]; simp⟩
      | 1, 3 => simp only [vtx, nthDef, specThmAN]
                exact ⟨hvy.symm, by rw [Sym2.eq_swap, hwvy]; simp⟩
      | 3, 2 => simp only [vtx, nthDef, specThmAN, wvz] at hlt ⊢; exact codeEdge_spec hc hlt
      | 2, 3 => simp only [vtx, nthDef, specThmAN, wvz] at hlt ⊢; exact codeEdge_spec_symm hc hlt
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => simp [specThmAN] at hlt
      | n + 4, _ => omega
      | _, n + 4 => omega
    rcases sound_checkWitN_list hno hc (Finset.Subset.refl U) hinj hvtx_U hm_le hadj
        witsThmA_v hany with ⟨_, hB⟩ | hC2 | hC3 | ⟨_, _, hnone, _⟩
    · exact Or.inl hB
    · exact Or.inr (Or.inl hC2)
    · exact Or.inr (Or.inr (Or.inl hC3))
    · simp at hnone

/-! ## 6. Theorems B1 and B2: `L = 0` Escaping Core Transitions -/

private lemma core4_hadjN {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {q₁ q₂ h₁ h₂ v : V} {c : ZMod 3} {isK4 : Bool} (hc : c ≠ 0)
    (hq₁₂ : if isK4 then G.Adj q₁ q₂ ∧ w s(q₁, q₂) = 0 else ¬ G.Adj q₁ q₂)
    (hh₁₂ : G.Adj h₁ h₂) (hwh : w s(h₁, h₂) = 0)
    (h11 : G.Adj q₁ h₁) (h12 : G.Adj q₁ h₂) (h21 : G.Adj q₂ h₁) (h22 : G.Adj q₂ h₂)
    (hw11 : w s(q₁, h₁) = c) (hw12 : w s(q₁, h₂) = c)
    (hw21 : w s(q₂, h₁) = c) (hw22 : w s(q₂, h₂) = c) :
    let vtx := nthDef v [q₁, q₂, h₁, h₂, v]
    let o0 := codeEdge G w c v q₁; let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂
    ∀ i < 5, ∀ j < 5, specB4N isK4 o0 o1 o2 o3 i j < 3 →
      G.Adj (vtx i) (vtx j) ∧
        w s(vtx i, vtx j) = c * (specB4N isK4 o0 o1 o2 o3 i j : ZMod 3) := by
  intro vtx o0 o1 o2 o3 i hi j hj hlt
  match i, j with
  | 0, 1 => cases isK4 <;> simp [specB4N] at hlt hq₁₂; simp only [vtx, nthDef, specB4N]
            exact ⟨hq₁₂.1, by rw [hq₁₂.2]; simp⟩
  | 1, 0 => cases isK4 <;> simp [specB4N] at hlt hq₁₂; simp only [vtx, nthDef, specB4N]
            exact ⟨hq₁₂.1.symm, by rw [Sym2.eq_swap, hq₁₂.2]; simp⟩
  | 2, 3 => simp only [vtx, nthDef, specB4N]; exact ⟨hh₁₂, by rw [hwh]; simp⟩
  | 3, 2 => simp only [vtx, nthDef, specB4N]; exact ⟨hh₁₂.symm, by rw [Sym2.eq_swap, hwh]; simp⟩
  | 0, 2 => simp only [vtx, nthDef, specB4N]; exact ⟨h11, by rw [hw11]; simp⟩
  | 2, 0 => simp only [vtx, nthDef, specB4N]; exact ⟨h11.symm, by rw [Sym2.eq_swap, hw11]; simp⟩
  | 0, 3 => simp only [vtx, nthDef, specB4N]; exact ⟨h12, by rw [hw12]; simp⟩
  | 3, 0 => simp only [vtx, nthDef, specB4N]; exact ⟨h12.symm, by rw [Sym2.eq_swap, hw12]; simp⟩
  | 1, 2 => simp only [vtx, nthDef, specB4N]; exact ⟨h21, by rw [hw21]; simp⟩
  | 2, 1 => simp only [vtx, nthDef, specB4N]; exact ⟨h21.symm, by rw [Sym2.eq_swap, hw21]; simp⟩
  | 1, 3 => simp only [vtx, nthDef, specB4N]; exact ⟨h22, by rw [hw22]; simp⟩
  | 3, 1 => simp only [vtx, nthDef, specB4N]; exact ⟨h22.symm, by rw [Sym2.eq_swap, hw22]; simp⟩
  | 4, 0 => simp only [vtx, nthDef, specB4N, o0] at hlt ⊢; exact codeEdge_spec hc hlt
  | 0, 4 => simp only [vtx, nthDef, specB4N, o0] at hlt ⊢; exact codeEdge_spec_symm hc hlt
  | 4, 1 => simp only [vtx, nthDef, specB4N, o1] at hlt ⊢; exact codeEdge_spec hc hlt
  | 1, 4 => simp only [vtx, nthDef, specB4N, o1] at hlt ⊢; exact codeEdge_spec_symm hc hlt
  | 4, 2 => simp only [vtx, nthDef, specB4N, o2] at hlt ⊢; exact codeEdge_spec hc hlt
  | 2, 4 => simp only [vtx, nthDef, specB4N, o2] at hlt ⊢; exact codeEdge_spec_symm hc hlt
  | 4, 3 => simp only [vtx, nthDef, specB4N, o3] at hlt ⊢; exact codeEdge_spec hc hlt
  | 3, 4 => simp only [vtx, nthDef, specB4N, o3] at hlt ⊢; exact codeEdge_spec_symm hc hlt
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => simp [specB4N] at hlt
  | n + 5, _ => omega
  | _, n + 5 => omega

private lemma corePocket_hadjN {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {q₁ q₂ h₁ h₂ p v : V} {c : ZMod 3} (hc : c ≠ 0)
    (hh₁₂ : G.Adj h₁ h₂) (hwh : w s(h₁, h₂) = 0)
    (hpq₁ : G.Adj p q₁) (hwp1 : w s(p, q₁) = 0) (hpq₂ : G.Adj p q₂) (hwp2 : w s(p, q₂) = 0)
    (h11 : G.Adj q₁ h₁) (h12 : G.Adj q₁ h₂) (h21 : G.Adj q₂ h₁) (h22 : G.Adj q₂ h₂)
    (hw11 : w s(q₁, h₁) = c) (hw12 : w s(q₁, h₂) = c)
    (hw21 : w s(q₂, h₁) = c) (hw22 : w s(q₂, h₂) = c) :
    let vtx := nthDef v [q₁, q₂, h₁, h₂, p, v]
    let o0 := codeEdge G w c v q₁; let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂; let o4 := codeEdge G w c v p
    ∀ i < 6, ∀ j < 6, specBPocketN o0 o1 o2 o3 o4 i j < 3 →
      G.Adj (vtx i) (vtx j) ∧
        w s(vtx i, vtx j) = c * (specBPocketN o0 o1 o2 o3 o4 i j : ZMod 3) := by
  intro vtx o0 o1 o2 o3 o4 i hi j hj hlt
  match i, j with
  | 2, 3 => simp only [vtx, nthDef, specBPocketN]; exact ⟨hh₁₂, by rw [hwh]; simp⟩
  | 3, 2 => simp only [vtx, nthDef, specBPocketN]
            exact ⟨hh₁₂.symm, by rw [Sym2.eq_swap, hwh]; simp⟩
  | 4, 0 => simp only [vtx, nthDef, specBPocketN]; exact ⟨hpq₁, by rw [hwp1]; simp⟩
  | 0, 4 => simp only [vtx, nthDef, specBPocketN]
            exact ⟨hpq₁.symm, by rw [Sym2.eq_swap, hwp1]; simp⟩
  | 4, 1 => simp only [vtx, nthDef, specBPocketN]; exact ⟨hpq₂, by rw [hwp2]; simp⟩
  | 1, 4 => simp only [vtx, nthDef, specBPocketN]
            exact ⟨hpq₂.symm, by rw [Sym2.eq_swap, hwp2]; simp⟩
  | 0, 2 => simp only [vtx, nthDef, specBPocketN]; exact ⟨h11, by rw [hw11]; simp⟩
  | 2, 0 => simp only [vtx, nthDef, specBPocketN]
            exact ⟨h11.symm, by rw [Sym2.eq_swap, hw11]; simp⟩
  | 0, 3 => simp only [vtx, nthDef, specBPocketN]; exact ⟨h12, by rw [hw12]; simp⟩
  | 3, 0 => simp only [vtx, nthDef, specBPocketN]
            exact ⟨h12.symm, by rw [Sym2.eq_swap, hw12]; simp⟩
  | 1, 2 => simp only [vtx, nthDef, specBPocketN]; exact ⟨h21, by rw [hw21]; simp⟩
  | 2, 1 => simp only [vtx, nthDef, specBPocketN]
            exact ⟨h21.symm, by rw [Sym2.eq_swap, hw21]; simp⟩
  | 1, 3 => simp only [vtx, nthDef, specBPocketN]; exact ⟨h22, by rw [hw22]; simp⟩
  | 3, 1 => simp only [vtx, nthDef, specBPocketN]
            exact ⟨h22.symm, by rw [Sym2.eq_swap, hw22]; simp⟩
  | 5, 0 => simp only [vtx, nthDef, specBPocketN, o0] at hlt ⊢; exact codeEdge_spec hc hlt
  | 0, 5 => simp only [vtx, nthDef, specBPocketN, o0] at hlt ⊢; exact codeEdge_spec_symm hc hlt
  | 5, 1 => simp only [vtx, nthDef, specBPocketN, o1] at hlt ⊢; exact codeEdge_spec hc hlt
  | 1, 5 => simp only [vtx, nthDef, specBPocketN, o1] at hlt ⊢; exact codeEdge_spec_symm hc hlt
  | 5, 2 => simp only [vtx, nthDef, specBPocketN, o2] at hlt ⊢; exact codeEdge_spec hc hlt
  | 2, 5 => simp only [vtx, nthDef, specBPocketN, o2] at hlt ⊢; exact codeEdge_spec_symm hc hlt
  | 5, 3 => simp only [vtx, nthDef, specBPocketN, o3] at hlt ⊢; exact codeEdge_spec hc hlt
  | 3, 5 => simp only [vtx, nthDef, specBPocketN, o3] at hlt ⊢; exact codeEdge_spec_symm hc hlt
  | 5, 4 => simp only [vtx, nthDef, specBPocketN, o4] at hlt ⊢; exact codeEdge_spec hc hlt
  | 4, 5 => simp only [vtx, nthDef, specBPocketN, o4] at hlt ⊢; exact codeEdge_spec_symm hc hlt
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => simp [specBPocketN] at hlt
  | 4, 2 | 2, 4 | 4, 3 | 3, 4 => simp [specBPocketN] at hlt
  | n + 6, _ => omega
  | _, n + 6 => omega

private lemma core4_m_leN {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (w : Sym2 V → ZMod 3) (c : ZMod 3) {U C : Finset V} {m : V → ℕ} {q₁ q₂ h₁ h₂ v : V}
    {isK4 : Bool} (hnd : ([q₁, q₂, h₁, h₂] : List V).Nodup) (hC : C = {q₁, q₂, h₁, h₂})
    (hC_sub : C ⊆ U.erase v) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u))
    (hq_nadj : isK4 = false → ¬ G.Adj q₁ q₂) :
    let vtx := nthDef v [q₁, q₂, h₁, h₂, v]
    let o0 := codeEdge G w c v q₁; let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂
    ∀ k < 5, mB4N isK4 o0 o1 o2 o3 k ≤ m (vtx k) := by
  intro vtx o0 o1 o2 o3
  have hc4 : C.card = 4 := hC ▸ card_four_of_nodup hnd
  have hmemU : ∀ u ∈ C, u ∈ U := fun u hu => Finset.mem_of_mem_erase (hC_sub hu)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
  rcases hnd with ⟨hq₁n, _, _⟩
  have h0C : q₁ ∈ C := by simp [hC]
  have h1C : q₂ ∈ C := by simp [hC]
  have h2C : h₁ ∈ C := by simp [hC]
  have h3C : h₂ ∈ C := by simp [hC]
  have hm0 : (if isK4 then (if o0 == 3 then 1 else 0) else (if o0 == 3 then 2 else 1)) ≤ m q₁ := by
    cases isK4
    · have hd := degIn_le_card_sub_two G C h0C h1C (fun e => hq₁n (Or.inl e.symm)) (hq_nadj rfl)
      exact m_bound_codeEdge G w c (hdeg q₁ h0C) (by omega : degIn G C q₁ ≤ 2)
    · have hd := degIn_le_card_sub_one G C h0C
      exact m_bound_codeEdge G w c (hdeg q₁ h0C) (by omega : degIn G C q₁ ≤ 3)
  have hm1 : (if isK4 then (if o1 == 3 then 1 else 0) else (if o1 == 3 then 2 else 1)) ≤ m q₂ := by
    cases isK4
    · have hd := degIn_le_card_sub_two G C h1C h0C (fun e => hq₁n (Or.inl e))
        fun ha => hq_nadj rfl ha.symm
      exact m_bound_codeEdge G w c (hdeg q₂ h1C) (by omega : degIn G C q₂ ≤ 2)
    · have hd := degIn_le_card_sub_one G C h1C
      exact m_bound_codeEdge G w c (hdeg q₂ h1C) (by omega : degIn G C q₂ ≤ 3)
  have hm2 := m_bound_codeEdge G w c (hdeg h₁ h2C)
    (by have := degIn_le_card_sub_one G C h2C; omega : degIn G C h₁ ≤ 3)
  have hm3 := m_bound_codeEdge G w c (hdeg h₂ h3C)
    (by have := degIn_le_card_sub_one G C h3C; omega : degIn G C h₂ ≤ 3)
  have hv0 := hvmax q₁ (hmemU q₁ h0C); have hv1 := hvmax q₂ (hmemU q₂ h1C)
  have hv2 := hvmax h₁ (hmemU h₁ h2C); have hv3 := hvmax h₂ (hmemU h₂ h3C)
  intro k hk; match k with
  | 0 => exact hm0 | 1 => exact hm1 | 2 => exact hm2 | 3 => exact hm3
  | 4 => exact natMax_le (natMax_le (le_trans hm0 hv0) (le_trans hm1 hv1))
          (natMax_le (le_trans hm2 hv2) (le_trans hm3 hv3))

private lemma corePocket_m_leN {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (w : Sym2 V → ZMod 3) (c : ZMod 3) {U C : Finset V} {m : V → ℕ}
    {q₁ q₂ h₁ h₂ p v r₀ : V} (hcore : EscapingCore G w C r₀)
    (hnd : ([q₁, q₂, h₁, h₂, p] : List V).Nodup) (hC : C = {q₁, q₂, h₁, h₂, p})
    (hh₁₂ : G.Adj h₁ h₂) (hnph₁ : ¬ G.Adj p h₁) (hnph₂ : ¬ G.Adj p h₂)
    (hC_sub : C ⊆ U.erase v) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u)) :
    let vtx := nthDef v [q₁, q₂, h₁, h₂, p, v]
    let o0 := codeEdge G w c v q₁; let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂; let o4 := codeEdge G w c v p
    ∀ k < 6, mBPocketN o0 o1 o2 o3 o4 k ≤ m (vtx k) := by
  intro vtx o0 o1 o2 o3 o4
  have hc5 : C.card = 5 := hC ▸ card_five_of_nodup hnd
  have hd3 := escapingCore_degIn_le_three hcore
  have hmemU : ∀ u ∈ C, u ∈ U := fun u hu => Finset.mem_of_mem_erase (hC_sub hu)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
  rcases hnd with ⟨_, _, hh₁n, hh₂n, _⟩
  have h0C : q₁ ∈ C := by simp [hC]
  have h1C : q₂ ∈ C := by simp [hC]
  have h2C : h₁ ∈ C := by simp [hC]
  have h3C : h₂ ∈ C := by simp [hC]
  have h4C : p ∈ C := by simp [hC]
  have hm0 := m_bound_codeEdge G w c (hdeg q₁ h0C) (hd3 q₁ h0C)
  have hm1 := m_bound_codeEdge G w c (hdeg q₂ h1C) (hd3 q₂ h1C)
  have hm2 := m_bound_codeEdge G w c (hdeg h₁ h2C) (hd3 h₁ h2C)
  have hm3 := m_bound_codeEdge G w c (hdeg h₂ h3C) (hd3 h₂ h3C)
  have hdp := degIn_le_card_sub_three G C h4C h2C h3C
    (fun e => hh₁n (Or.inr e)) (fun e => hh₂n e) hh₁₂.ne' hnph₁ hnph₂
  have hm4 := m_bound_codeEdge G w c (hdeg p h4C) (by omega : degIn G C p ≤ 2)
  have hv0 := hvmax q₁ (hmemU q₁ h0C); have hv1 := hvmax q₂ (hmemU q₂ h1C)
  have hv2 := hvmax h₁ (hmemU h₁ h2C); have hv3 := hvmax h₂ (hmemU h₂ h3C)
  have hv4 := hvmax p (hmemU p h4C)
  intro k hk; match k with
  | 0 => exact hm0 | 1 => exact hm1 | 2 => exact hm2 | 3 => exact hm3 | 4 => exact hm4
  | 5 => exact natMax_le (natMax_le (natMax_le (le_trans hm0 hv0) (le_trans hm1 hv1))
          (natMax_le (le_trans hm2 hv2) (le_trans hm3 hv3))) (le_trans hm4 hv4)

private lemma only_adj_of_mem4 {V : Type*} {G : SimpleGraph V} {C : Finset V} {v a b d e : V}
    (hmem : ∀ z ∈ C, z = a ∨ z = b ∨ z = d ∨ z = e)
    (hnb : ¬ G.Adj v b) (hnd : ¬ G.Adj v d) (hne : ¬ G.Adj v e) :
    ∀ z ∈ C, G.Adj v z → z = a := by
  intro z hz hvz
  rcases hmem z hz with rfl | rfl | rfl | rfl
  · rfl
  · exact (hnb hvz).elim
  · exact (hnd hvz).elim
  · exact (hne hvz).elim

/-- **Theorem B1 (`escapingCore_L0_two_paths_or_close`):** -/
theorem escapingCore_L0_two_paths_or_close {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C : Finset V} {m : V → ℕ} {v r₀ : V}
    (hcore : EscapingCore G w C r₀) (hvU : v ∈ U) (hC_sub : C ⊆ U.erase v)
    (hu₀ : ∃ u₀ ∈ C, G.Adj v u₀) (hno : NoZeroEdgeCycle G w)
    (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u)) :
    ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m ∨
      ∃ x₁ ∈ C, 1 ≤ m x₁ ∧ HasTwoPathWeights G w (insert v C) v x₁ := by
  have hv_not : v ∉ C := fun hvC => (Finset.mem_erase.mp (hC_sub hvC)).1 rfl
  have hS_sub : insert v C ⊆ U := Finset.insert_subset_iff.mpr
    ⟨hvU, fun u hu => Finset.mem_of_mem_erase (hC_sub hu)⟩
  rcases hcore with
    ⟨q₁, q₂, h₁, h₂, hnd, hC, _, hnq, hh₁₂, h11, h12, h21, h22, hwh, c, hc,
      hw11, hw12, hw21, hw22⟩ |
    ⟨q₁, q₂, h₁, h₂, hnd, hC, _, hq₁₂, hh₁₂, h11, h12, h21, h22, hwq, hwh, c, hc,
      hw11, hw12, hw21, hw22⟩ |
    hP
  · let o0 := codeEdge G w c v q₁; let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂
    have hcov := (allNat4_iff _).mp ((allNat4_iff _).mp ((allNat4_iff _).mp
      ((allNat4_iff _).mp b1D_okN o0 (codeEdge_lt4 G w c v _)) o1 (codeEdge_lt4 G w c v _))
      o2 (codeEdge_lt4 G w c v _)) o3 (codeEdge_lt4 G w c v _)
    rw [Bool.or_eq_true] at hcov
    rcases hcov with hall3 | hany
    · dsimp only [o0, o1, o2, o3] at hall3
      simp only [Bool.and_eq_true, codeEdge_eq3_iff] at hall3
      obtain ⟨u₀, huC, hvu⟩ := hu₀; rw [hC] at huC
      simp only [Finset.mem_insert, Finset.mem_singleton] at huC
      rcases huC with rfl | rfl | rfl | rfl
      · exact (hall3.1.1.1 hvu).elim
      · exact (hall3.1.1.2 hvu).elim
      · exact (hall3.1.2 hvu).elim
      · exact (hall3.2 hvu).elim
    · have hnd5 : ([q₁, q₂, h₁, h₂, v] : List V).Nodup := nodup_snoc hnd (by
        intro hm; apply hv_not; rw [hC]; simpa [Finset.mem_insert] using hm)
      have hinj := nthDef_inj v hnd5
      have hvS : ∀ k < 5, nthDef v [q₁, q₂, h₁, h₂, v] k ∈ insert v C := by
        intro k hk; match k with | 0 | 1 | 2 | 3 => simp [nthDef, hC] | 4 => simp [nthDef]
      have hmle := core4_m_leN w c (isK4 := false) hnd hC hC_sub hvmax hdeg (fun _ => hnq)
      have hadj := core4_hadjN (v := v) (isK4 := false) hc (by simpa using hnq) hh₁₂ hwh
        h11 h12 h21 h22 hw11 hw12 hw21 hw22
      rcases sound_checkWitN_list hno hc hS_sub hinj hvS hmle hadj witsB1D_v hany with
        ⟨_, hB⟩ | hC2 | hC3 | ⟨v0, x1, hv0, hx1, hne, hmx1, htp⟩
      · exact Or.inl hB
      · exact Or.inr (Or.inl hC2)
      · exact Or.inr (Or.inr (Or.inl hC3))
      · injection hv0 with hv0'; subst hv0'
        have hxC : nthDef v [q₁, q₂, h₁, h₂, v] x1 ∈ C := by
          match x1 with | 0 | 1 | 2 | 3 => simp [nthDef, hC] | 4 => exact (hne rfl).elim
        exact Or.inr (Or.inr (Or.inr ⟨_, hxC, hmx1, htp⟩))
  · let o0 := codeEdge G w c v q₁; let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂
    have hcov := (allNat4_iff _).mp ((allNat4_iff _).mp ((allNat4_iff _).mp
      ((allNat4_iff _).mp b1K_okN o0 (codeEdge_lt4 G w c v _)) o1 (codeEdge_lt4 G w c v _))
      o2 (codeEdge_lt4 G w c v _)) o3 (codeEdge_lt4 G w c v _)
    rw [Bool.or_eq_true] at hcov
    rcases hcov with hall3 | hany
    · dsimp only [o0, o1, o2, o3] at hall3
      simp only [Bool.and_eq_true, codeEdge_eq3_iff] at hall3
      obtain ⟨u₀, huC, hvu⟩ := hu₀; rw [hC] at huC
      simp only [Finset.mem_insert, Finset.mem_singleton] at huC
      rcases huC with rfl | rfl | rfl | rfl
      · exact (hall3.1.1.1 hvu).elim
      · exact (hall3.1.1.2 hvu).elim
      · exact (hall3.1.2 hvu).elim
      · exact (hall3.2 hvu).elim
    · have hnd5 : ([q₁, q₂, h₁, h₂, v] : List V).Nodup := nodup_snoc hnd (by
        intro hm; apply hv_not; rw [hC]; simpa [Finset.mem_insert] using hm)
      have hinj := nthDef_inj v hnd5
      have hvS : ∀ k < 5, nthDef v [q₁, q₂, h₁, h₂, v] k ∈ insert v C := by
        intro k hk; match k with | 0 | 1 | 2 | 3 => simp [nthDef, hC] | 4 => simp [nthDef]
      have hmle := core4_m_leN w c (isK4 := true) hnd hC hC_sub hvmax hdeg (by intro h; simp at h)
      have hadj := core4_hadjN (v := v) (isK4 := true) hc (by simp [hq₁₂, hwq]) hh₁₂ hwh
        h11 h12 h21 h22 hw11 hw12 hw21 hw22
      rcases sound_checkWitN_list hno hc hS_sub hinj hvS hmle hadj witsB1K_v hany with
        ⟨_, hB⟩ | hC2 | hC3 | ⟨v0, x1, hv0, hx1, hne, hmx1, htp⟩
      · exact Or.inl hB
      · exact Or.inr (Or.inl hC2)
      · exact Or.inr (Or.inr (Or.inl hC3))
      · injection hv0 with hv0'; subst hv0'
        have hxC : nthDef v [q₁, q₂, h₁, h₂, v] x1 ∈ C := by
          match x1 with | 0 | 1 | 2 | 3 => simp [nthDef, hC] | 4 => exact (hne rfl).elim
        exact Or.inr (Or.inr (Or.inr ⟨_, hxC, hmx1, htp⟩))
  · have hcore' : EscapingCore G w C r₀ := Or.inr (Or.inr hP)
    rcases hP with ⟨q₁, q₂, h₁, h₂, p, hnd, hC, _, _, hh₁₂, h11, h12, h21, h22,
      hpq₁, hpq₂, hnph₁, hnph₂, hwh, hwp1, hwp2, c, hc, hw11, hw12, hw21, hw22⟩
    let o0 := codeEdge G w c v q₁; let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂; let o4 := codeEdge G w c v p
    have hcov := (allNat4_iff _).mp ((allNat4_iff _).mp ((allNat4_iff _).mp
      ((allNat4_iff _).mp ((allNat4_iff _).mp b1P_okN o0 (codeEdge_lt4 G w c v _))
      o1 (codeEdge_lt4 G w c v _)) o2 (codeEdge_lt4 G w c v _))
      o3 (codeEdge_lt4 G w c v _)) o4 (codeEdge_lt4 G w c v _)
    rw [Bool.or_eq_true] at hcov
    rcases hcov with hall3 | hany
    · dsimp only [o0, o1, o2, o3, o4] at hall3
      simp only [Bool.and_eq_true, codeEdge_eq3_iff] at hall3
      obtain ⟨u₀, huC, hvu⟩ := hu₀; rw [hC] at huC
      simp only [Finset.mem_insert, Finset.mem_singleton] at huC
      rcases huC with rfl | rfl | rfl | rfl | rfl
      · exact (hall3.1.1.1.1 hvu).elim
      · exact (hall3.1.1.1.2 hvu).elim
      · exact (hall3.1.1.2 hvu).elim
      · exact (hall3.1.2 hvu).elim
      · exact (hall3.2 hvu).elim
    · have hnd6 : ([q₁, q₂, h₁, h₂, p, v] : List V).Nodup := nodup_snoc hnd (by
        intro hm; apply hv_not; rw [hC]; simpa [Finset.mem_insert] using hm)
      have hinj := nthDef_inj v hnd6
      have hvS : ∀ k < 6, nthDef v [q₁, q₂, h₁, h₂, p, v] k ∈ insert v C := by
        intro k hk; match k with | 0 | 1 | 2 | 3 | 4 => simp [nthDef, hC] | 5 => simp [nthDef]
      have hmle := corePocket_m_leN w c hcore' hnd hC hh₁₂ hnph₁ hnph₂ hC_sub hvmax hdeg
      have hadj := corePocket_hadjN (v := v) hc hh₁₂ hwh hpq₁ hwp1 hpq₂ hwp2
        h11 h12 h21 h22 hw11 hw12 hw21 hw22
      rcases sound_checkWitN_list hno hc hS_sub hinj hvS hmle hadj witsB1P_v hany with
        ⟨_, hB⟩ | hC2 | hC3 | ⟨v0, x1, hv0, hx1, hne, hmx1, htp⟩
      · exact Or.inl hB
      · exact Or.inr (Or.inl hC2)
      · exact Or.inr (Or.inr (Or.inl hC3))
      · injection hv0 with hv0'; subst hv0'
        have hxC : nthDef v [q₁, q₂, h₁, h₂, p, v] x1 ∈ C := by
          match x1 with | 0 | 1 | 2 | 3 | 4 => simp [nthDef, hC] | 5 => exact (hne rfl).elim
        exact Or.inr (Or.inr (Or.inr ⟨_, hxC, hmx1, htp⟩))


private lemma codeEdge_ble2_iff {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {c : ZMod 3} {v u : V} :
    Nat.ble (codeEdge G w c v u) 2 = true ↔ G.Adj v u := by
  rw [Nat.ble_eq, ← codeEdge_lt3_iff (w := w) (c := c)]; omega

private lemma evalWalkN_mono {sp₁ sp₂ : ℕ → ℕ → ℕ}
    (hsp : ∀ i j, sp₁ i j < 3 → sp₂ i j = sp₁ i j) :
    ∀ cur dst l, evalWalkN sp₁ cur dst l < 3 → evalWalkN sp₂ cur dst l = evalWalkN sp₁ cur dst l
  | _, _, [], _ => rfl
  | cur, dst, nxt :: rest, hlt => by
    dsimp only [evalWalkN] at hlt ⊢
    split_ifs at hlt with h12
    · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h12
      rw [hsp cur nxt (by omega), evalWalkN_mono hsp nxt dst rest (by omega),
        Nat.ble_eq.mpr h12.1, Nat.ble_eq.mpr h12.2]
    · omega

private lemma checkWitN_mono {sp₁ sp₂ : ℕ → ℕ → ℕ} {m₁ m₂ : ℕ → ℕ}
    (hsp : ∀ i j, sp₁ i j < 3 → sp₂ i j = sp₁ i j) (hm : ∀ i, m₁ i ≤ m₂ i) :
    ∀ wit, checkWitN sp₁ m₁ wit = true → checkWitN sp₂ m₂ wit = true
  | .zeroCyc a b rest, h => by
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h ⊢
    rw [hsp a b (by omega), evalWalkN_mono hsp a b rest (by omega)]; exact h
  | .cfgB i j, h => by
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq] at h ⊢
    exact ⟨le_trans h.1 (hm i), le_trans h.2 (hm j)⟩
  | .cfgC2 i j l1 l2, h => by
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, not_beq_nat_iff] at h ⊢
    rw [evalWalkN_mono hsp i j l1 (by omega), evalWalkN_mono hsp i j l2 (by omega)]
    exact ⟨⟨le_trans h.1.1 (hm i), le_trans h.1.2 (hm j)⟩, h.2⟩
  | .cfgC3 i j l0 l1 l2, h => by
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h ⊢
    rcases h with ⟨⟨⟨⟨hmi, hmj⟩, h0⟩, h1⟩, h2⟩
    rw [evalWalkN_mono hsp i j l0 (by omega), evalWalkN_mono hsp i j l1 (by omega),
      evalWalkN_mono hsp i j l2 (by omega)]
    exact ⟨⟨⟨⟨le_trans hmi (hm i), le_trans hmj (hm j)⟩, h0⟩, h1⟩, h2⟩
  | .twoPaths vi x1 l1 l2, h => by
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, not_beq_nat_iff] at h ⊢
    rw [evalWalkN_mono hsp vi x1 l1 (by omega), evalWalkN_mono hsp vi x1 l2 (by omega)]
    exact ⟨le_trans h.1 (hm x1), h.2⟩

private lemma any_checkWitN_mono {sp₁ sp₂ : ℕ → ℕ → ℕ} {m₁ m₂ : ℕ → ℕ} {wits : List Wit}
    (hsp : ∀ i j, sp₁ i j < 3 → sp₂ i j = sp₁ i j) (hm : ∀ i, m₁ i ≤ m₂ i)
    (hany : wits.any (checkWitN sp₁ m₁) = true) :
    wits.any (checkWitN sp₂ m₂) = true := by
  obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hany
  exact List.any_eq_true.mpr ⟨w, hw, checkWitN_mono hsp hm w hcw⟩

/-- **Theorem B2 (`escapingCore_L0_single_comp`):** -/
theorem escapingCore_L0_single_comp {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C : Finset V} {m : V → ℕ} {v r₀ : V}
    (hcore : EscapingCore G w C r₀) (hvU : v ∈ U) (hCE : C = U.erase v)
    (hu₀ : ∃ u₀ ∈ C, G.Adj v u₀) (hno : NoZeroEdgeCycle G w)
    (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u)) :
    ConfigA U m ∨ ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m ∨
      EscapingCore G w U v ∨
      ∃ r ∈ C, EscapingCore G w C r ∧ G.Adj v r ∧ (∀ z ∈ C, G.Adj v z → z = r) := by
  have hC_sub : C ⊆ U.erase v := by rw [hCE]
  have hv_not : v ∉ C := by rw [hCE]; simp
  have hU_ins : insert v C = U := by rw [hCE, Finset.insert_erase hvU]
  have hS_sub : insert v C ⊆ U := by rw [hU_ins]
  rcases hcore with
    ⟨q₁, q₂, h₁, h₂, hnd, hC, _, hnq, hh₁₂, h11, h12, h21, h22, hwh, c, hc,
      hw11, hw12, hw21, hw22⟩ |
    ⟨q₁, q₂, h₁, h₂, hnd, hC, _, hq₁₂, hh₁₂, h11, h12, h21, h22, hwq, hwh, c, hc,
      hw11, hw12, hw21, hw22⟩ |
    hP
  · let o0 := codeEdge G w c v q₁; let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂
    have hcov := (allNat4_iff _).mp ((allNat4_iff _).mp ((allNat4_iff _).mp
      ((allNat4_iff _).mp b2D_okN o0 (codeEdge_lt4 G w c v _)) o1 (codeEdge_lt4 G w c v _))
      o2 (codeEdge_lt4 G w c v _)) o3 (codeEdge_lt4 G w c v _)
    have hmem4 : ∀ z ∈ C, z = q₁ ∨ z = q₂ ∨ z = h₁ ∨ z = h₂ := by
      intro z hz; rw [hC] at hz; simpa [Finset.mem_insert, Finset.mem_singleton] using hz
    rw [Bool.or_eq_true] at hcov
    rcases hcov with hspec | hany
    · dsimp only [o0, o1, o2, o3] at hspec
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hspec
      rcases hspec with ((hall3 | ⟨⟨⟨hs0, hn1⟩, hn2⟩, hn3⟩) | ⟨⟨⟨hn0, hs1⟩, hn2⟩, hn3⟩) |
        ⟨⟨⟨ho0, ho1⟩, hn2⟩, hn3⟩
      · simp only [codeEdge_eq3_iff] at hall3
        obtain ⟨u₀, huC, hvu₀⟩ := hu₀
        rcases hmem4 u₀ huC with rfl | rfl | rfl | rfl
        · exact (hall3.1.1.1 hvu₀).elim
        · exact (hall3.1.1.2 hvu₀).elim
        · exact (hall3.1.2 hvu₀).elim
        · exact (hall3.2 hvu₀).elim
      · rw [codeEdge_ble2_iff] at hs0; rw [codeEdge_eq3_iff] at hn1 hn2 hn3
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q₁, by simp [hC],
          Or.inl ⟨q₁, q₂, h₁, h₂, hnd, hC, Or.inl rfl, hnq, hh₁₂, h11, h12, h21, h22,
            hwh, c, hc, hw11, hw12, hw21, hw22⟩,
          hs0, only_adj_of_mem4 hmem4 hn1 hn2 hn3⟩))))
      · rw [codeEdge_ble2_iff] at hs1; rw [codeEdge_eq3_iff] at hn0 hn2 hn3
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q₂, by simp [hC],
          Or.inl ⟨q₁, q₂, h₁, h₂, hnd, hC, Or.inr rfl, hnq, hh₁₂, h11, h12, h21, h22,
            hwh, c, hc, hw11, hw12, hw21, hw22⟩,
          hs1, only_adj_of_mem4 (fun z hz => by
            rcases hmem4 z hz with rfl | rfl | rfl | rfl <;> simp) hn0 hn2 hn3⟩))))
      · rw [beq_iff_eq] at ho0 ho1; rw [codeEdge_eq3_iff] at hn2 hn3
        obtain ⟨hv0, hwv0⟩ := codeEdge_spec hc (by omega : codeEdge G w c v q₁ < 3)
        obtain ⟨hv1, hwv1⟩ := codeEdge_spec hc (by omega : codeEdge G w c v q₂ < 3)
        have hnd5 : ([q₁, q₂, h₁, h₂, v] : List V).Nodup := nodup_snoc hnd (by
          intro hm; apply hv_not; rw [hC]; simpa [Finset.mem_insert] using hm)
        have hU_eq : U = {q₁, q₂, h₁, h₂, v} := by
          rw [← hU_ins, hC]; ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr
          ⟨q₁, q₂, h₁, h₂, v, hnd5, hU_eq, rfl, hnq, hh₁₂, h11, h12, h21, h22,
            hv0, hv1, hn2, hn3, hwh, by rw [hwv0, ho0]; simp, by rw [hwv1, ho1]; simp,
            c, hc, hw11, hw12, hw21, hw22⟩))))))
    · have hnd5 : ([q₁, q₂, h₁, h₂, v] : List V).Nodup := nodup_snoc hnd (by
        intro hm; apply hv_not; rw [hC]; simpa [Finset.mem_insert] using hm)
      have hinj := nthDef_inj v hnd5
      have hvS : ∀ k < 5, nthDef v [q₁, q₂, h₁, h₂, v] k ∈ insert v C := by
        intro k hk; match k with | 0 | 1 | 2 | 3 => simp [nthDef, hC] | 4 => simp [nthDef]
      have hmle := core4_m_leN w c (isK4 := false) hnd hC hC_sub hvmax hdeg (fun _ => hnq)
      have hadj := core4_hadjN (v := v) (isK4 := false) hc (by simpa using hnq) hh₁₂ hwh
        h11 h12 h21 h22 hw11 hw12 hw21 hw22
      rcases sound_checkWitN_list hno hc hS_sub hinj hvS hmle hadj witsB2D_v hany with
        ⟨_, hB⟩ | hC2 | hC3 | ⟨_, _, hnone, _⟩
      · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr (Or.inl hC2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hC3)))
      · simp at hnone
  · let o0 := codeEdge G w c v q₁; let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂
    have hcov := (allNat4_iff _).mp ((allNat4_iff _).mp ((allNat4_iff _).mp
      ((allNat4_iff _).mp b2K_okN o0 (codeEdge_lt4 G w c v _)) o1 (codeEdge_lt4 G w c v _))
      o2 (codeEdge_lt4 G w c v _)) o3 (codeEdge_lt4 G w c v _)
    have hmem4 : ∀ z ∈ C, z = q₁ ∨ z = q₂ ∨ z = h₁ ∨ z = h₂ := by
      intro z hz; rw [hC] at hz; simpa [Finset.mem_insert, Finset.mem_singleton] using hz
    have mkK4 : ∀ r ∈ C, EscapingCore G w C r := fun r hrC =>
      Or.inr (Or.inl ⟨q₁, q₂, h₁, h₂, hnd, hC, hrC, hq₁₂, hh₁₂, h11, h12, h21, h22,
        hwq, hwh, c, hc, hw11, hw12, hw21, hw22⟩)
    rw [Bool.or_eq_true] at hcov
    rcases hcov with hspec | hany
    · dsimp only [o0, o1, o2, o3] at hspec
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hspec
      rcases hspec with (((hall3 | ⟨⟨⟨hs0, hn1⟩, hn2⟩, hn3⟩) | ⟨⟨⟨hn0, hs1⟩, hn2⟩, hn3⟩) |
        ⟨⟨⟨hn0, hn1⟩, hs2⟩, hn3⟩) | ⟨⟨⟨hn0, hn1⟩, hn2⟩, hs3⟩
      · simp only [codeEdge_eq3_iff] at hall3
        obtain ⟨u₀, huC, hvu₀⟩ := hu₀
        rcases hmem4 u₀ huC with rfl | rfl | rfl | rfl
        · exact (hall3.1.1.1 hvu₀).elim
        · exact (hall3.1.1.2 hvu₀).elim
        · exact (hall3.1.2 hvu₀).elim
        · exact (hall3.2 hvu₀).elim
      · rw [codeEdge_ble2_iff] at hs0; rw [codeEdge_eq3_iff] at hn1 hn2 hn3
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q₁, by simp [hC], mkK4 q₁ (by simp [hC]),
          hs0, only_adj_of_mem4 hmem4 hn1 hn2 hn3⟩))))
      · rw [codeEdge_ble2_iff] at hs1; rw [codeEdge_eq3_iff] at hn0 hn2 hn3
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q₂, by simp [hC], mkK4 q₂ (by simp [hC]),
          hs1, only_adj_of_mem4 (fun z hz => by
            rcases hmem4 z hz with rfl | rfl | rfl | rfl <;> simp) hn0 hn2 hn3⟩))))
      · rw [codeEdge_ble2_iff] at hs2; rw [codeEdge_eq3_iff] at hn0 hn1 hn3
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, by simp [hC], mkK4 h₁ (by simp [hC]),
          hs2, only_adj_of_mem4 (fun z hz => by
            rcases hmem4 z hz with rfl | rfl | rfl | rfl <;> simp) hn0 hn1 hn3⟩))))
      · rw [codeEdge_ble2_iff] at hs3; rw [codeEdge_eq3_iff] at hn0 hn1 hn2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₂, by simp [hC], mkK4 h₂ (by simp [hC]),
          hs3, only_adj_of_mem4 (fun z hz => by
            rcases hmem4 z hz with rfl | rfl | rfl | rfl <;> simp) hn0 hn1 hn2⟩))))
    · have hnd5 : ([q₁, q₂, h₁, h₂, v] : List V).Nodup := nodup_snoc hnd (by
        intro hm; apply hv_not; rw [hC]; simpa [Finset.mem_insert] using hm)
      have hinj := nthDef_inj v hnd5
      have hvS : ∀ k < 5, nthDef v [q₁, q₂, h₁, h₂, v] k ∈ insert v C := by
        intro k hk; match k with | 0 | 1 | 2 | 3 => simp [nthDef, hC] | 4 => simp [nthDef]
      have hmle := core4_m_leN w c (isK4 := true) hnd hC hC_sub hvmax hdeg (by intro h; simp at h)
      have hadj := core4_hadjN (v := v) (isK4 := true) hc (by simp [hq₁₂, hwq]) hh₁₂ hwh
        h11 h12 h21 h22 hw11 hw12 hw21 hw22
      rcases sound_checkWitN_list hno hc hS_sub hinj hvS hmle hadj witsB2K_v hany with
        ⟨_, hB⟩ | hC2 | hC3 | ⟨_, _, hnone, _⟩
      · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr (Or.inl hC2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hC3)))
      · simp at hnone
  · have hcore' : EscapingCore G w C r₀ := Or.inr (Or.inr hP)
    rcases hP with ⟨q₁, q₂, h₁, h₂, p, hnd, hC, _, hnq, hh₁₂, h11, h12, h21, h22,
      hpq₁, hpq₂, hnph₁, hnph₂, hwh, hwp1, hwp2, c, hc, hw11, hw12, hw21, hw22⟩
    let o0 := codeEdge G w c v q₁; let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂; let o4 := codeEdge G w c v p
    have hcov := (allNat4_iff _).mp ((allNat4_iff _).mp ((allNat4_iff _).mp
      ((allNat4_iff _).mp ((allNat4_iff _).mp b2P_okN o0 (codeEdge_lt4 G w c v _))
      o1 (codeEdge_lt4 G w c v _)) o2 (codeEdge_lt4 G w c v _))
      o3 (codeEdge_lt4 G w c v _)) o4 (codeEdge_lt4 G w c v _)
    rw [Bool.or_eq_true] at hcov
    rcases hcov with hspec | hany
    · dsimp only [o0, o1, o2, o3, o4] at hspec
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hspec
      rcases hspec with hall3 | ⟨⟨⟨⟨hn0, hn1⟩, hn2⟩, hn3⟩, hs4⟩
      · simp only [codeEdge_eq3_iff] at hall3
        obtain ⟨u₀, huC, hvu₀⟩ := hu₀; rw [hC] at huC
        simp only [Finset.mem_insert, Finset.mem_singleton] at huC
        rcases huC with rfl | rfl | rfl | rfl | rfl
        · exact (hall3.1.1.1.1 hvu₀).elim
        · exact (hall3.1.1.1.2 hvu₀).elim
        · exact (hall3.1.1.2 hvu₀).elim
        · exact (hall3.1.2 hvu₀).elim
        · exact (hall3.2 hvu₀).elim
      · rw [codeEdge_ble2_iff] at hs4; rw [codeEdge_eq3_iff] at hn0 hn1 hn2 hn3
        have hp_only : ∀ z ∈ C, G.Adj v z → z = p := by
          intro z hz hvz; rw [hC] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl
          · exact (hn0 hvz).elim
          · exact (hn1 hvz).elim
          · exact (hn2 hvz).elim
          · exact (hn3 hvz).elim
          · rfl
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, by simp [hC],
          Or.inr (Or.inr ⟨q₁, q₂, h₁, h₂, p, hnd, hC, rfl, hnq, hh₁₂, h11, h12, h21, h22,
            hpq₁, hpq₂, hnph₁, hnph₂, hwh, hwp1, hwp2, c, hc, hw11, hw12, hw21, hw22⟩),
          hs4, hp_only⟩))))
    · have hnd6 : ([q₁, q₂, h₁, h₂, p, v] : List V).Nodup := nodup_snoc hnd (by
        intro hm; apply hv_not; rw [hC]; simpa [Finset.mem_insert] using hm)
      have hinj := nthDef_inj v hnd6
      have hvS : ∀ k < 6, nthDef v [q₁, q₂, h₁, h₂, p, v] k ∈ insert v C := by
        intro k hk; match k with | 0 | 1 | 2 | 3 | 4 => simp [nthDef, hC] | 5 => simp [nthDef]
      have hmle := corePocket_m_leN w c hcore' hnd hC hh₁₂ hnph₁ hnph₂ hC_sub hvmax hdeg
      have hadj := corePocket_hadjN (v := v) hc hh₁₂ hwh hpq₁ hwp1 hpq₂ hwp2
        h11 h12 h21 h22 hw11 hw12 hw21 hw22
      rcases sound_checkWitN_list hno hc hS_sub hinj hvS hmle hadj witsB2P_v hany with
        ⟨_, hB⟩ | hC2 | hC3 | ⟨_, _, hnone, _⟩
      · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr (Or.inl hC2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hC3)))
      · simp at hnone



/-! ## 7. Theorem C1: `L = 1` Pendant-Leaf Multi-Hit Core Closure -/

private lemma core4_inner_hadj {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {q₁ q₂ h₁ h₂ : V} {c : ZMod 3} {isK4 : Bool} {vtx : ℕ → V}
    (hv0 : vtx 0 = q₁) (hv1 : vtx 1 = q₂) (hv2 : vtx 2 = h₁) (hv3 : vtx 3 = h₂)
    (hq₁₂ : if isK4 then G.Adj q₁ q₂ ∧ w s(q₁, q₂) = 0 else ¬ G.Adj q₁ q₂)
    (hh₁₂ : G.Adj h₁ h₂) (hwh : w s(h₁, h₂) = 0)
    (h11 : G.Adj q₁ h₁) (h12 : G.Adj q₁ h₂) (h21 : G.Adj q₂ h₁) (h22 : G.Adj q₂ h₂)
    (hw11 : w s(q₁, h₁) = c) (hw12 : w s(q₁, h₂) = c)
    (hw21 : w s(q₂, h₁) = c) (hw22 : w s(q₂, h₂) = c)
    (i : ℕ) (hi : i < 4) (j : ℕ) (hj : j < 4)
    (hlt : specB4N isK4 3 3 3 3 i j < 3) :
    G.Adj (vtx i) (vtx j) ∧
      w s(vtx i, vtx j) = c * (specB4N isK4 3 3 3 3 i j : ZMod 3) := by
  match i, j with
  | 0, 1 =>
    cases isK4 <;> simp only [specB4N, Bool.false_eq_true, ↓reduceIte] at hlt hq₁₂ ⊢
    · omega
    · rw [hv0, hv1]; exact ⟨hq₁₂.1, by rw [hq₁₂.2]; simp⟩
  | 1, 0 =>
    cases isK4 <;> simp only [specB4N, Bool.false_eq_true, ↓reduceIte] at hlt hq₁₂ ⊢
    · omega
    · rw [hv1, hv0]; exact ⟨hq₁₂.1.symm, by rw [Sym2.eq_swap, hq₁₂.2]; simp⟩
  | 2, 3 => simp only [specB4N, hv2, hv3]; exact ⟨hh₁₂, by rw [hwh]; simp⟩
  | 3, 2 => simp only [specB4N, hv3, hv2]; exact ⟨hh₁₂.symm, by rw [Sym2.eq_swap, hwh]; simp⟩
  | 0, 2 => simp only [specB4N, hv0, hv2]; exact ⟨h11, by rw [hw11]; simp⟩
  | 2, 0 => simp only [specB4N, hv2, hv0]; exact ⟨h11.symm, by rw [Sym2.eq_swap, hw11]; simp⟩
  | 0, 3 => simp only [specB4N, hv0, hv3]; exact ⟨h12, by rw [hw12]; simp⟩
  | 3, 0 => simp only [specB4N, hv3, hv0]; exact ⟨h12.symm, by rw [Sym2.eq_swap, hw12]; simp⟩
  | 1, 2 => simp only [specB4N, hv1, hv2]; exact ⟨h21, by rw [hw21]; simp⟩
  | 2, 1 => simp only [specB4N, hv2, hv1]; exact ⟨h21.symm, by rw [Sym2.eq_swap, hw21]; simp⟩
  | 1, 3 => simp only [specB4N, hv1, hv3]; exact ⟨h22, by rw [hw22]; simp⟩
  | 3, 1 => simp only [specB4N, hv3, hv1]; exact ⟨h22.symm, by rw [Sym2.eq_swap, hw22]; simp⟩
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => change 3 < 3 at hlt; omega
  | n + 4, _ => omega
  | _, n + 4 => omega

private lemma corePocket_inner_hadj {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {q₁ q₂ h₁ h₂ p : V} {c : ZMod 3} {vtx : ℕ → V}
    (hv0 : vtx 0 = q₁) (hv1 : vtx 1 = q₂) (hv2 : vtx 2 = h₁) (hv3 : vtx 3 = h₂)
    (hv4 : vtx 4 = p)
    (hh₁₂ : G.Adj h₁ h₂) (hwh : w s(h₁, h₂) = 0)
    (hpq₁ : G.Adj p q₁) (hwp1 : w s(p, q₁) = 0) (hpq₂ : G.Adj p q₂) (hwp2 : w s(p, q₂) = 0)
    (h11 : G.Adj q₁ h₁) (h12 : G.Adj q₁ h₂) (h21 : G.Adj q₂ h₁) (h22 : G.Adj q₂ h₂)
    (hw11 : w s(q₁, h₁) = c) (hw12 : w s(q₁, h₂) = c)
    (hw21 : w s(q₂, h₁) = c) (hw22 : w s(q₂, h₂) = c)
    (i : ℕ) (hi : i < 5) (j : ℕ) (hj : j < 5)
    (hlt : specBPocketN 3 3 3 3 3 i j < 3) :
    G.Adj (vtx i) (vtx j) ∧
      w s(vtx i, vtx j) = c * (specBPocketN 3 3 3 3 3 i j : ZMod 3) := by
  match i, j with
  | 2, 3 => simp only [specBPocketN, hv2, hv3]; exact ⟨hh₁₂, by rw [hwh]; simp⟩
  | 3, 2 => simp only [specBPocketN, hv3, hv2]; exact ⟨hh₁₂.symm, by rw [Sym2.eq_swap, hwh]; simp⟩
  | 4, 0 => simp only [specBPocketN, hv4, hv0]; exact ⟨hpq₁, by rw [hwp1]; simp⟩
  | 0, 4 => simp only [specBPocketN, hv0, hv4]; exact ⟨hpq₁.symm, by rw [Sym2.eq_swap, hwp1]; simp⟩
  | 4, 1 => simp only [specBPocketN, hv4, hv1]; exact ⟨hpq₂, by rw [hwp2]; simp⟩
  | 1, 4 => simp only [specBPocketN, hv1, hv4]; exact ⟨hpq₂.symm, by rw [Sym2.eq_swap, hwp2]; simp⟩
  | 0, 2 => simp only [specBPocketN, hv0, hv2]; exact ⟨h11, by rw [hw11]; simp⟩
  | 2, 0 => simp only [specBPocketN, hv2, hv0]; exact ⟨h11.symm, by rw [Sym2.eq_swap, hw11]; simp⟩
  | 0, 3 => simp only [specBPocketN, hv0, hv3]; exact ⟨h12, by rw [hw12]; simp⟩
  | 3, 0 => simp only [specBPocketN, hv3, hv0]; exact ⟨h12.symm, by rw [Sym2.eq_swap, hw12]; simp⟩
  | 1, 2 => simp only [specBPocketN, hv1, hv2]; exact ⟨h21, by rw [hw21]; simp⟩
  | 2, 1 => simp only [specBPocketN, hv2, hv1]; exact ⟨h21.symm, by rw [Sym2.eq_swap, hw21]; simp⟩
  | 1, 3 => simp only [specBPocketN, hv1, hv3]; exact ⟨h22, by rw [hw22]; simp⟩
  | 3, 1 => simp only [specBPocketN, hv3, hv1]; exact ⟨h22.symm, by rw [Sym2.eq_swap, hw22]; simp⟩
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 4, 2 | 2, 4 | 4, 3 | 3, 4 =>
    change 3 < 3 at hlt; omega
  | n + 5, _ => omega
  | _, n + 5 => omega

private lemma specC1_4N_lt4 {isK4 : Bool} {wrl wvl a0 a1 a2 a3 i j : ℕ}
    (hi : i < 4) (hj : j < 4) :
    specC1_4N isK4 wrl wvl a0 a1 a2 a3 i j = specB4N isK4 3 3 3 3 i j := by
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 |
    2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl
  | n + 4, _ => omega
  | _, n + 4 => omega

private lemma specC2_4N_lt4 {isK4 : Bool} {wt wpl wvp wvl a0 a1 a2 a3 i j : ℕ}
    (hi : i < 4) (hj : j < 4) :
    specC2_4N isK4 wt wpl wvp wvl a0 a1 a2 a3 i j = specB4N isK4 3 3 3 3 i j := by
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 |
    2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl
  | n + 4, _ => omega
  | _, n + 4 => omega

private lemma specC1_PocketN_lt5 {wrl wvl a0 a1 a2 a3 a4 i j : ℕ}
    (hi : i < 5) (hj : j < 5) :
    specC1_PocketN wrl wvl a0 a1 a2 a3 a4 i j = specBPocketN 3 3 3 3 3 i j := by
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 |
    2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 |
    4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => rfl
  | n + 5, _ => omega
  | _, n + 5 => omega

private lemma specC2_PocketN_lt5 {wt wpl wvp wvl a0 a1 a2 a3 a4 i j : ℕ}
    (hi : i < 5) (hj : j < 5) :
    specC2_PocketN wt wpl wvp wvl a0 a1 a2 a3 a4 i j = specBPocketN 3 3 3 3 3 i j := by
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 |
    2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 |
    4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => rfl
  | n + 5, _ => omega
  | _, n + 5 => omega


private lemma degIn_insert_of_not_adj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {leaf u : V} (hn : ¬ G.Adj u leaf) :
    degIn G (insert leaf S) u = degIn G S u := by
  simp [degIn, Finset.filter_insert, hn]

private lemma degIn_leaf_le_one {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {V_core : Finset V} {r leaf : V}
    (honly : ∀ u ∈ V_core, u ≠ r → ¬ G.Adj u leaf) :
    degIn G (insert leaf V_core) leaf ≤ 1 := by
  have hsub : (insert leaf V_core).filter (G.Adj leaf) ⊆ ({r} : Finset V) := by
    intro u hu; rw [Finset.mem_filter, Finset.mem_insert] at hu; rw [Finset.mem_singleton]
    rcases hu.1 with rfl | huV
    · exact (G.loopless.irrefl u hu.2).elim
    · by_contra hne; exact honly u huV hne hu.2.symm
  exact le_trans (Finset.card_le_card hsub) (by simp)

private lemma nodup4_swap01 {V : Type*} {a b d e : V} (h : ([a, b, d, e] : List V).Nodup) :
    ([b, a, d, e] : List V).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with ⟨ha, hb, hd, _⟩
  refine ⟨?_, ?_, hd, not_false, by simp⟩
  · rintro (rfl | rfl | rfl); exact ha (Or.inl rfl); exact hb (Or.inl rfl); exact hb (Or.inr rfl)
  · rintro (rfl | rfl); exact ha (Or.inr (Or.inl rfl)); exact ha (Or.inr (Or.inr rfl))

private lemma nodup4_swap_pairs {V : Type*} {a b d e : V} (h : ([a, b, d, e] : List V).Nodup) :
    ([d, e, a, b] : List V).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with ⟨ha, hb, hd, _⟩
  refine ⟨?_, ?_, fun e' => ha (Or.inl e'), not_false, by simp⟩
  · rintro (rfl | rfl | rfl); exact hd rfl; exact ha (Or.inr (Or.inl rfl)); exact hb (Or.inl rfl)
  · rintro (rfl | rfl); exact ha (Or.inr (Or.inr rfl)); exact hb (Or.inr rfl)

private lemma core4_norm_root {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {V_core : Finset V} {r : V} {isK4 : Bool}
    (h : if isK4 then CoreK4 G w V_core r else CoreDiamond G w V_core r) :
    ∃ q₂ h₁ h₂ : V, ∃ c : ZMod 3, c ≠ 0 ∧
      ([r, q₂, h₁, h₂] : List V).Nodup ∧ V_core = {r, q₂, h₁, h₂} ∧
      (if isK4 then G.Adj r q₂ ∧ w s(r, q₂) = 0 else ¬ G.Adj r q₂) ∧
      G.Adj h₁ h₂ ∧ w s(h₁, h₂) = 0 ∧
      G.Adj r h₁ ∧ G.Adj r h₂ ∧ G.Adj q₂ h₁ ∧ G.Adj q₂ h₂ ∧
      w s(r, h₁) = c ∧ w s(r, h₂) = c ∧ w s(q₂, h₁) = c ∧ w s(q₂, h₂) = c := by
  cases isK4
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    rcases h with ⟨q₁, q₂, h₁, h₂, hnd, hVc, hr, hnq, hh₁₂, h11, h12, h21, h22, hwh,
      c, hc, hw11, hw12, hw21, hw22⟩
    rcases hr with rfl | rfl
    · exact ⟨q₂, h₁, h₂, c, hc, hnd, hVc, hnq, hh₁₂, hwh, h11, h12, h21, h22,
        hw11, hw12, hw21, hw22⟩
    · refine ⟨q₁, h₁, h₂, c, hc, nodup4_swap01 hnd, ?_, fun ha => hnq ha.symm, hh₁₂, hwh,
        h21, h22, h11, h12, hw21, hw22, hw11, hw12⟩
      rw [hVc]; ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
  · simp only [↓reduceIte] at h ⊢
    rcases h with ⟨q₁, q₂, h₁, h₂, hnd, hVc, hr, hq₁₂, hh₁₂, h11, h12, h21, h22, hwq, hwh,
      c, hc, hw11, hw12, hw21, hw22⟩
    have hr' : r ∈ ({q₁, q₂, h₁, h₂} : Finset V) := hVc ▸ hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases hr' with rfl | rfl | rfl | rfl
    · exact ⟨q₂, h₁, h₂, c, hc, hnd, hVc, ⟨hq₁₂, hwq⟩, hh₁₂, hwh, h11, h12, h21, h22,
        hw11, hw12, hw21, hw22⟩
    · refine ⟨q₁, h₁, h₂, c, hc, nodup4_swap01 hnd, ?_,
        ⟨hq₁₂.symm, by rw [Sym2.eq_swap]; exact hwq⟩, hh₁₂, hwh,
        h21, h22, h11, h12, hw21, hw22, hw11, hw12⟩
      rw [hVc]; ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    · refine ⟨h₂, q₁, q₂, c, hc, nodup4_swap_pairs hnd, ?_, ⟨hh₁₂, hwh⟩, hq₁₂, hwq,
        h11.symm, h21.symm, h12.symm, h22.symm,
        by rw [Sym2.eq_swap]; exact hw11, by rw [Sym2.eq_swap]; exact hw21,
        by rw [Sym2.eq_swap]; exact hw12, by rw [Sym2.eq_swap]; exact hw22⟩
      rw [hVc]; ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    · refine ⟨h₁, q₁, q₂, c, hc, nodup4_swap01 (nodup4_swap_pairs hnd), ?_,
        ⟨hh₁₂.symm, by rw [Sym2.eq_swap]; exact hwh⟩, hq₁₂, hwq,
        h12.symm, h22.symm, h11.symm, h21.symm,
        by rw [Sym2.eq_swap]; exact hw12, by rw [Sym2.eq_swap]; exact hw22,
        by rw [Sym2.eq_swap]; exact hw11, by rw [Sym2.eq_swap]; exact hw21⟩
      rw [hVc]; ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)

private lemma c1_4_closeN {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U C V_core : Finset V} {m : V → ℕ} {r leaf v : V} {isK4 : Bool}
    (h4 : if isK4 then CoreK4 G w V_core r else CoreDiamond G w V_core r)
    (hleaf_not : leaf ∉ V_core) (hC_eq : C = insert leaf V_core) (hr_leaf : G.Adj r leaf)
    (hleaf_only : ∀ u ∈ V_core, u ≠ r → ¬ G.Adj u leaf)
    (hvU : v ∈ U) (hC_sub : C ⊆ U.erase v) (hv_leaf : G.Adj v leaf)
    (hv_core : ∃ z ∈ V_core, G.Adj v z) (hno : NoZeroEdgeCycle G w)
    (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u)) :
    ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m := by
  obtain ⟨q₂, h₁, h₂, c, hc, hnd, hVc, hq₁₂, hh₁₂, hwh, h11, h12, h21, h22,
    hw11, hw12, hw21, hw22⟩ := core4_norm_root h4
  have hv_not : v ∉ C := fun hvC => (Finset.mem_erase.mp (hC_sub hvC)).1 rfl
  let wrl := (c * w s(r, leaf)).val; let wvl := (c * w s(v, leaf)).val
  let o0 := codeEdge G w c v r; let o1 := codeEdge G w c v q₂
  let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂
  have hnot3 : ¬ (((o0 == 3) && (o1 == 3) && (o2 == 3) && (o3 == 3)) = true) := by
    intro hall3; dsimp only [o0, o1, o2, o3] at hall3
    simp only [Bool.and_eq_true, codeEdge_eq3_iff] at hall3
    obtain ⟨z, hzV, hvz⟩ := hv_core; rw [hVc] at hzV
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzV
    rcases hzV with rfl | rfl | rfl | rfl
    · exact hall3.1.1.1 hvz
    · exact hall3.1.1.2 hvz
    · exact hall3.1.2 hvz
    · exact hall3.2 hvz
  have hnd5 : ([r, q₂, h₁, h₂, leaf] : List V).Nodup := nodup_snoc hnd (by
    intro hm; apply hleaf_not; rw [hVc]; simpa [Finset.mem_insert] using hm)
  have hnd6 : ([r, q₂, h₁, h₂, leaf, v] : List V).Nodup := nodup_snoc hnd5 (by
    intro hm; apply hv_not
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hC_eq, hVc])
  let vtx := nthDef v [r, q₂, h₁, h₂, leaf, v]
  have hinj := nthDef_inj v hnd6
  have hvU_fn : ∀ k < 6, vtx k ∈ U := by
    intro k hk; match k with
    | 0 | 1 | 2 | 3 =>
      exact Finset.mem_of_mem_erase (hC_sub (by simp [vtx, nthDef, hC_eq, hVc]))
    | 4 => exact Finset.mem_of_mem_erase (hC_sub (by simp [vtx, nthDef, hC_eq]))
    | 5 => exact hvU
  have hc4 : V_core.card = 4 := hVc ▸ card_four_of_nodup hnd
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd'
  rcases hnd' with ⟨hrn, _, _⟩
  have hdl : degIn G C leaf ≤ 1 := hC_eq ▸ degIn_leaf_le_one G hleaf_only
  have hdgl := hdeg leaf (by simp [hC_eq]); simp only [hv_leaf, ↓reduceIte] at hdgl
  have hmle : ∀ k < 6, mC1_4N isK4 o1 o2 o3 k ≤ m (vtx k) := by
    intro k hk
    match k with
    | 0 => exact Nat.zero_le _
    | 1 =>
      change mC1_4N isK4 o1 o2 o3 1 ≤ m q₂
      have hne : q₂ ≠ r := fun e => hrn (Or.inl e.symm)
      have hdC : degIn G C q₂ = degIn G V_core q₂ :=
        hC_eq ▸ degIn_insert_of_not_adj G (hleaf_only q₂ (by simp [hVc]) hne)
      have hdg := hdeg q₂ (by simp [hC_eq, hVc]); rw [hdC] at hdg
      cases isK4
      · simp only [Bool.false_eq_true, ↓reduceIte] at hq₁₂
        have hd := degIn_le_card_sub_two G V_core
          (by simp [hVc] : q₂ ∈ V_core) (by simp [hVc] : r ∈ V_core)
          hne.symm fun ha => hq₁₂ ha.symm
        exact m_bound_codeEdge G w c hdg (by omega : degIn G V_core q₂ ≤ 2)
      · have hd := degIn_le_card_sub_one G V_core (by simp [hVc] : q₂ ∈ V_core)
        exact m_bound_codeEdge G w c hdg (by omega : degIn G V_core q₂ ≤ 3)
    | 2 =>
      change mC1_4N isK4 o1 o2 o3 2 ≤ m h₁
      have hdC : degIn G C h₁ = degIn G V_core h₁ :=
        hC_eq ▸ degIn_insert_of_not_adj G (hleaf_only h₁ (by simp [hVc]) h11.ne')
      have hdg := hdeg h₁ (by simp [hC_eq, hVc]); rw [hdC] at hdg
      have hd := degIn_le_card_sub_one G V_core (by simp [hVc] : h₁ ∈ V_core)
      exact m_bound_codeEdge G w c hdg (by omega : degIn G V_core h₁ ≤ 3)
    | 3 =>
      change mC1_4N isK4 o1 o2 o3 3 ≤ m h₂
      have hdC : degIn G C h₂ = degIn G V_core h₂ :=
        hC_eq ▸ degIn_insert_of_not_adj G (hleaf_only h₂ (by simp [hVc]) h12.ne')
      have hdg := hdeg h₂ (by simp [hC_eq, hVc]); rw [hdC] at hdg
      have hd := degIn_le_card_sub_one G V_core (by simp [hVc] : h₂ ∈ V_core)
      exact m_bound_codeEdge G w c hdg (by omega : degIn G V_core h₂ ≤ 3)
    | 4 => change 2 ≤ m leaf; omega
    | 5 =>
      have hmv := hvmax leaf (Finset.mem_of_mem_erase (hC_sub (by simp [hC_eq])))
      change 2 ≤ m v; omega
  have hadj : ∀ i < 6, ∀ j < 6, specC1_4N isK4 wrl wvl o0 o1 o2 o3 i j < 3 →
      G.Adj (vtx i) (vtx j) ∧
        w s(vtx i, vtx j) = c * (specC1_4N isK4 wrl wvl o0 o1 o2 o3 i j : ZMod 3) := by
    intro i hi j hj hlt
    by_cases hij : i < 4 ∧ j < 4
    · rw [specC1_4N_lt4 hij.1 hij.2] at hlt ⊢
      exact core4_inner_hadj (vtx := vtx) rfl rfl rfl rfl hq₁₂ hh₁₂ hwh
        h11 h12 h21 h22 hw11 hw12 hw21 hw22 i hij.1 j hij.2 hlt
    · match i, j with
    | 0, 4 => simp only [vtx, nthDef, specC1_4N, wrl, ZMod.natCast_zmod_val]
              exact ⟨hr_leaf, (zmod3_inv_mul hc).symm⟩
    | 4, 0 => simp only [vtx, nthDef, specC1_4N, wrl, ZMod.natCast_zmod_val, Sym2.eq_swap]
              exact ⟨hr_leaf.symm, (zmod3_inv_mul hc).symm⟩
    | 5, 4 => simp only [vtx, nthDef, specC1_4N, wvl, ZMod.natCast_zmod_val]
              exact ⟨hv_leaf, (zmod3_inv_mul hc).symm⟩
    | 4, 5 => simp only [vtx, nthDef, specC1_4N, wvl, ZMod.natCast_zmod_val, Sym2.eq_swap]
              exact ⟨hv_leaf.symm, (zmod3_inv_mul hc).symm⟩
    | 5, 0 => simp only [vtx, nthDef, specC1_4N, o0] at hlt ⊢; exact codeEdge_spec hc hlt
    | 0, 5 => simp only [vtx, nthDef, specC1_4N, o0] at hlt ⊢; exact codeEdge_spec_symm hc hlt
    | 5, 1 => simp only [vtx, nthDef, specC1_4N, o1] at hlt ⊢; exact codeEdge_spec hc hlt
    | 1, 5 => simp only [vtx, nthDef, specC1_4N, o1] at hlt ⊢; exact codeEdge_spec_symm hc hlt
    | 5, 2 => simp only [vtx, nthDef, specC1_4N, o2] at hlt ⊢; exact codeEdge_spec hc hlt
    | 2, 5 => simp only [vtx, nthDef, specC1_4N, o2] at hlt ⊢; exact codeEdge_spec_symm hc hlt
    | 5, 3 => simp only [vtx, nthDef, specC1_4N, o3] at hlt ⊢; exact codeEdge_spec hc hlt
    | 3, 5 => simp only [vtx, nthDef, specC1_4N, o3] at hlt ⊢; exact codeEdge_spec_symm hc hlt
    | 4, 1 | 1, 4 | 4, 2 | 2, 4 | 4, 3 | 3, 4 | 4, 4 | 5, 5 => simp [specC1_4N] at hlt
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 |
      2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      exact (hij ⟨by decide, by decide⟩).elim
    | n + 6, _ => omega
    | _, n + 6 => omega
  cases isK4
  · have hcov := (allNat4_iff _).mp ((allNat4_iff _).mp ((allNat4_iff _).mp ((allNat4_iff _).mp
      ((allNat3_iff _).mp ((allNat3_iff _).mp c1D_okN wrl (ZMod.val_lt _)) wvl (ZMod.val_lt _))
      o0 (codeEdge_lt4 G w c v _)) o1 (codeEdge_lt4 G w c v _))
      o2 (codeEdge_lt4 G w c v _)) o3 (codeEdge_lt4 G w c v _)
    rw [Bool.or_eq_true] at hcov
    rcases sound_checkWitN_list hno hc (Finset.Subset.refl U) hinj hvU_fn hmle hadj
        witsC1D_v (hcov.resolve_left hnot3) with ⟨hf, _⟩ | hC2 | hC3 | ⟨_, _, hnone, _⟩
    · simp at hf
    · exact Or.inr (Or.inl hC2)
    · exact Or.inr (Or.inr hC3)
    · simp at hnone
  · have hcov := (allNat4_iff _).mp ((allNat4_iff _).mp ((allNat4_iff _).mp ((allNat4_iff _).mp
      ((allNat3_iff _).mp ((allNat3_iff _).mp c1K_okN wrl (ZMod.val_lt _)) wvl (ZMod.val_lt _))
      o0 (codeEdge_lt4 G w c v _)) o1 (codeEdge_lt4 G w c v _))
      o2 (codeEdge_lt4 G w c v _)) o3 (codeEdge_lt4 G w c v _)
    rw [Bool.or_eq_true] at hcov
    rcases sound_checkWitN_list hno hc (Finset.Subset.refl U) hinj hvU_fn hmle hadj
        witsC1K_v (hcov.resolve_left hnot3) with ⟨hf, _⟩ | hC2 | hC3 | ⟨_, _, hnone, _⟩
    · simp at hf
    · exact Or.inr (Or.inl hC2)
    · exact Or.inr (Or.inr hC3)
    · simp at hnone

private lemma specC1_PocketN_mono {wrl wvl a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℕ}
    (h0 : a0 < 3 → b0 = a0) (h1 : a1 < 3 → b1 = a1) (h2 : a2 < 3 → b2 = a2)
    (h3 : a3 < 3 → b3 = a3) (h4 : a4 < 3 → b4 = a4) :
    ∀ i j, specC1_PocketN wrl wvl a0 a1 a2 a3 a4 i j < 3 →
      specC1_PocketN wrl wvl b0 b1 b2 b3 b4 i j = specC1_PocketN wrl wvl a0 a1 a2 a3 a4 i j := by
  intro i j hlt
  match i, j with
  | 4, 5 | 5, 4 | 6, 5 | 5, 6 => rfl
  | 6, 0 | 0, 6 => simp only [specC1_PocketN] at hlt ⊢; exact h0 hlt
  | 6, 1 | 1, 6 => simp only [specC1_PocketN] at hlt ⊢; exact h1 hlt
  | 6, 2 | 2, 6 => simp only [specC1_PocketN] at hlt ⊢; exact h2 hlt
  | 6, 3 | 3, 6 => simp only [specC1_PocketN] at hlt ⊢; exact h3 hlt
  | 6, 4 | 4, 6 => simp only [specC1_PocketN] at hlt ⊢; exact h4 hlt
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 |
    2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 |
    4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => rfl
  | 5, 0 | 0, 5 | 5, 1 | 1, 5 | 5, 2 | 2, 5 | 5, 3 | 3, 5 | 5, 5 | 6, 6 =>
    change 3 < 3 at hlt; omega
  | n + 7, _ => change 3 < 3 at hlt; omega
  | 0, n + 7 | 1, n + 7 | 2, n + 7 | 3, n + 7 | 4, n + 7 | 5, n + 7 | 6, n + 7 =>
    change 3 < 3 at hlt; omega

private lemma mC1P_zero_le (o0 o1 o2 o3 i : ℕ) :
    mC1_PocketN 0 0 0 0 i ≤ mC1_PocketN o0 o1 o2 o3 i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 => exact Nat.zero_le _
  | 5 | 6 => exact le_rfl
  | n + 7 => exact le_rfl

/-- **Theorem C1 (`escapingCore_L1_multi_hit`):**
For `L = 1` (`C = insert leaf V_core` with `leaf` attached only to `r ∈ V_core`), if `v` is
adjacent to `leaf` and at least one vertex of `V_core`, then `(U, m)` closes into
`ConfigB / ConfigC2 / ConfigC3`. -/
theorem escapingCore_L1_multi_hit {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C V_core : Finset V} {m : V → ℕ}
    {v r leaf : V}
    (hcore : EscapingCore G w V_core r) (hleaf_not : leaf ∉ V_core)
    (hC_eq : C = insert leaf V_core) (hr_leaf : G.Adj r leaf)
    (hleaf_only : ∀ u ∈ V_core, u ≠ r → ¬ G.Adj u leaf)
    (hvU : v ∈ U) (hC_sub : C ⊆ U.erase v)
    (hv_leaf : G.Adj v leaf) (hv_core : ∃ z ∈ V_core, G.Adj v z)
    (hno : NoZeroEdgeCycle G w) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u)) :
    ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m := by
  rcases hcore with hD | hK | hP
  · exact c1_4_closeN (isK4 := false) (by simpa using hD) hleaf_not hC_eq hr_leaf hleaf_only
      hvU hC_sub hv_leaf hv_core hno hvmax hdeg
  · exact c1_4_closeN (isK4 := true) (by simpa using hK) hleaf_not hC_eq hr_leaf hleaf_only
      hvU hC_sub hv_leaf hv_core hno hvmax hdeg
  · have hcore' : EscapingCore G w V_core r := Or.inr (Or.inr hP)
    have hd3 := escapingCore_degIn_le_three hcore'
    rcases hP with ⟨q₁, q₂, h₁, h₂, p, hnd, hVc, hrp, hnq, hh₁₂, h11, h12, h21, h22,
      hpq₁, hpq₂, hnph₁, hnph₂, hwh, hwp1, hwp2, c, hc, hw11, hw12, hw21, hw22⟩
    subst hrp
    have hv_not : v ∉ C := fun hvC => (Finset.mem_erase.mp (hC_sub hvC)).1 rfl
    let wrl := (c * w s(r, leaf)).val
    let wvl := (c * w s(v, leaf)).val
    let o0 := codeEdge G w c v q₁
    let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁
    let o3 := codeEdge G w c v h₂
    let o4 := codeEdge G w c v r
    have c1P_at : ∀ ox < 3,
        (witsC1P.any (checkWitN (specC1_PocketN wrl wvl ox 3 3 3 3) (mC1_PocketN 0 0 0 0)) &&
         witsC1P.any (checkWitN (specC1_PocketN wrl wvl 3 ox 3 3 3) (mC1_PocketN 0 0 0 0)) &&
         witsC1P.any (checkWitN (specC1_PocketN wrl wvl 3 3 ox 3 3) (mC1_PocketN 0 0 0 0)) &&
         witsC1P.any (checkWitN (specC1_PocketN wrl wvl 3 3 3 ox 3) (mC1_PocketN 0 0 0 0)) &&
         witsC1P.any (checkWitN (specC1_PocketN wrl wvl 3 3 3 3 ox) (mC1_PocketN 3 3 3 3))) =
          true := fun ox hox =>
      (allNat3_iff _).mp ((allNat3_iff _).mp ((allNat3_iff _).mp c1P_okN
        wrl (ZMod.val_lt _)) wvl (ZMod.val_lt _)) ox hox
    have hany : witsC1P.any
        (checkWitN (specC1_PocketN wrl wvl o0 o1 o2 o3 o4) (mC1_PocketN o0 o1 o2 o3)) = true := by
      by_cases h0 : o0 < 3
      · have hi := c1P_at o0 h0; simp only [Bool.and_eq_true] at hi
        exact any_checkWitN_mono (specC1_PocketN_mono (fun _ => rfl) (by omega) (by omega)
          (by omega) (by omega)) (mC1P_zero_le o0 o1 o2 o3) hi.1.1.1.1
      · by_cases h1 : o1 < 3
        · have hi := c1P_at o1 h1; simp only [Bool.and_eq_true] at hi
          exact any_checkWitN_mono (specC1_PocketN_mono (by omega) (fun _ => rfl) (by omega)
            (by omega) (by omega)) (mC1P_zero_le o0 o1 o2 o3) hi.1.1.1.2
        · by_cases h2 : o2 < 3
          · have hi := c1P_at o2 h2; simp only [Bool.and_eq_true] at hi
            exact any_checkWitN_mono (specC1_PocketN_mono (by omega) (by omega) (fun _ => rfl)
              (by omega) (by omega)) (mC1P_zero_le o0 o1 o2 o3) hi.1.1.2
          · by_cases h3 : o3 < 3
            · have hi := c1P_at o3 h3; simp only [Bool.and_eq_true] at hi
              exact any_checkWitN_mono (specC1_PocketN_mono (by omega) (by omega) (by omega)
                (fun _ => rfl) (by omega)) (mC1P_zero_le o0 o1 o2 o3) hi.1.2
            · have e0 : o0 = 3 := by have := codeEdge_lt4 G w c v q₁; omega
              have e1 : o1 = 3 := by have := codeEdge_lt4 G w c v q₂; omega
              have e2 : o2 = 3 := by have := codeEdge_lt4 G w c v h₁; omega
              have e3 : o3 = 3 := by have := codeEdge_lt4 G w c v h₂; omega
              have h4 : o4 < 3 := by
                by_contra hn4
                have e4 : o4 = 3 := by have := codeEdge_lt4 G w c v r; omega
                have hn0 := (codeEdge_eq3_iff (w := w) (c := c)).mp (beq_iff_eq.mpr e0)
                have hn1 := (codeEdge_eq3_iff (w := w) (c := c)).mp (beq_iff_eq.mpr e1)
                have hn2 := (codeEdge_eq3_iff (w := w) (c := c)).mp (beq_iff_eq.mpr e2)
                have hn3 := (codeEdge_eq3_iff (w := w) (c := c)).mp (beq_iff_eq.mpr e3)
                have hnr := (codeEdge_eq3_iff (w := w) (c := c)).mp (beq_iff_eq.mpr e4)
                obtain ⟨z, hzV, hvz⟩ := hv_core; rw [hVc] at hzV
                simp only [Finset.mem_insert, Finset.mem_singleton] at hzV
                rcases hzV with rfl | rfl | rfl | rfl | rfl
                · exact hn0 hvz
                · exact hn1 hvz
                · exact hn2 hvz
                · exact hn3 hvz
                · exact hnr hvz
              have hi := c1P_at o4 h4; simp only [Bool.and_eq_true] at hi
              rw [e0, e1, e2, e3]; exact hi.2
    have hnd6 : ([q₁, q₂, h₁, h₂, r, leaf] : List V).Nodup := nodup_snoc hnd (by
      intro hm; apply hleaf_not; rw [hVc]; simpa [Finset.mem_insert] using hm)
    have hnd7 : ([q₁, q₂, h₁, h₂, r, leaf, v] : List V).Nodup := nodup_snoc hnd6 (by
      intro hm; apply hv_not
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hC_eq, hVc])
    let vtx := nthDef v [q₁, q₂, h₁, h₂, r, leaf, v]
    have hinj := nthDef_inj v hnd7
    have hvU_fn : ∀ k < 7, vtx k ∈ U := by
      intro k hk; match k with
      | 0 | 1 | 2 | 3 | 4 =>
        exact Finset.mem_of_mem_erase (hC_sub (by simp [vtx, nthDef, hC_eq, hVc]))
      | 5 => exact Finset.mem_of_mem_erase (hC_sub (by simp [vtx, nthDef, hC_eq]))
      | 6 => exact hvU
    have hdl : degIn G C leaf ≤ 1 := hC_eq ▸ degIn_leaf_le_one G hleaf_only
    have hdgl := hdeg leaf (by simp [hC_eq])
    simp only [hv_leaf, ↓reduceIte] at hdgl
    have hnd' := hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd'
    rcases hnd' with ⟨_, _, hh₁n, hh₂n, _⟩
    have hmle : ∀ k < 7, mC1_PocketN o0 o1 o2 o3 k ≤ m (vtx k) := by
      intro k hk
      match k with
      | 0 =>
        change mC1_PocketN o0 o1 o2 o3 0 ≤ m q₁
        have hdC : degIn G C q₁ = degIn G V_core q₁ :=
          hC_eq ▸ degIn_insert_of_not_adj G (hleaf_only q₁ (by simp [hVc]) hpq₁.ne')
        have hdg := hdeg q₁ (by simp [hC_eq, hVc]); rw [hdC] at hdg
        exact m_bound_codeEdge G w c hdg (hd3 q₁ (by simp [hVc]))
      | 1 =>
        change mC1_PocketN o0 o1 o2 o3 1 ≤ m q₂
        have hdC : degIn G C q₂ = degIn G V_core q₂ :=
          hC_eq ▸ degIn_insert_of_not_adj G (hleaf_only q₂ (by simp [hVc]) hpq₂.ne')
        have hdg := hdeg q₂ (by simp [hC_eq, hVc]); rw [hdC] at hdg
        exact m_bound_codeEdge G w c hdg (hd3 q₂ (by simp [hVc]))
      | 2 =>
        change mC1_PocketN o0 o1 o2 o3 2 ≤ m h₁
        have hdC : degIn G C h₁ = degIn G V_core h₁ :=
          hC_eq ▸ degIn_insert_of_not_adj G
            (hleaf_only h₁ (by simp [hVc]) fun e => hh₁n (Or.inr e))
        have hdg := hdeg h₁ (by simp [hC_eq, hVc]); rw [hdC] at hdg
        exact m_bound_codeEdge G w c hdg (hd3 h₁ (by simp [hVc]))
      | 3 =>
        change mC1_PocketN o0 o1 o2 o3 3 ≤ m h₂
        have hdC : degIn G C h₂ = degIn G V_core h₂ :=
          hC_eq ▸ degIn_insert_of_not_adj G (hleaf_only h₂ (by simp [hVc]) hh₂n)
        have hdg := hdeg h₂ (by simp [hC_eq, hVc]); rw [hdC] at hdg
        exact m_bound_codeEdge G w c hdg (hd3 h₂ (by simp [hVc]))
      | 4 => exact Nat.zero_le _
      | 5 => change 2 ≤ m leaf; omega
      | 6 =>
        have hmv := hvmax leaf (Finset.mem_of_mem_erase (hC_sub (by simp [hC_eq])))
        change 2 ≤ m v; omega
    have hadj : ∀ i < 7, ∀ j < 7, specC1_PocketN wrl wvl o0 o1 o2 o3 o4 i j < 3 →
        G.Adj (vtx i) (vtx j) ∧
          w s(vtx i, vtx j) = c * (specC1_PocketN wrl wvl o0 o1 o2 o3 o4 i j : ZMod 3) := by
      intro i hi j hj hlt
      by_cases hij : i < 5 ∧ j < 5
      · rw [specC1_PocketN_lt5 hij.1 hij.2] at hlt ⊢
        exact corePocket_inner_hadj (vtx := vtx) rfl rfl rfl rfl rfl hh₁₂ hwh
          hpq₁ hwp1 hpq₂ hwp2 h11 h12 h21 h22 hw11 hw12 hw21 hw22 i hij.1 j hij.2 hlt
      · match i, j with
      | 4, 5 => simp only [vtx, nthDef, specC1_PocketN, wrl, ZMod.natCast_zmod_val]
                exact ⟨hr_leaf, (zmod3_inv_mul hc).symm⟩
      | 5, 4 => simp only [vtx, nthDef, specC1_PocketN, wrl, ZMod.natCast_zmod_val, Sym2.eq_swap]
                exact ⟨hr_leaf.symm, (zmod3_inv_mul hc).symm⟩
      | 6, 5 => simp only [vtx, nthDef, specC1_PocketN, wvl, ZMod.natCast_zmod_val]
                exact ⟨hv_leaf, (zmod3_inv_mul hc).symm⟩
      | 5, 6 => simp only [vtx, nthDef, specC1_PocketN, wvl, ZMod.natCast_zmod_val, Sym2.eq_swap]
                exact ⟨hv_leaf.symm, (zmod3_inv_mul hc).symm⟩
      | 6, 0 => simp only [vtx, nthDef, specC1_PocketN, o0] at hlt ⊢; exact codeEdge_spec hc hlt
      | 0, 6 => simp only [vtx, nthDef, specC1_PocketN, o0] at hlt ⊢
                exact codeEdge_spec_symm hc hlt
      | 6, 1 => simp only [vtx, nthDef, specC1_PocketN, o1] at hlt ⊢; exact codeEdge_spec hc hlt
      | 1, 6 => simp only [vtx, nthDef, specC1_PocketN, o1] at hlt ⊢
                exact codeEdge_spec_symm hc hlt
      | 6, 2 => simp only [vtx, nthDef, specC1_PocketN, o2] at hlt ⊢; exact codeEdge_spec hc hlt
      | 2, 6 => simp only [vtx, nthDef, specC1_PocketN, o2] at hlt ⊢
                exact codeEdge_spec_symm hc hlt
      | 6, 3 => simp only [vtx, nthDef, specC1_PocketN, o3] at hlt ⊢; exact codeEdge_spec hc hlt
      | 3, 6 => simp only [vtx, nthDef, specC1_PocketN, o3] at hlt ⊢
                exact codeEdge_spec_symm hc hlt
      | 6, 4 => simp only [vtx, nthDef, specC1_PocketN, o4] at hlt ⊢; exact codeEdge_spec hc hlt
      | 4, 6 => simp only [vtx, nthDef, specC1_PocketN, o4] at hlt ⊢
                exact codeEdge_spec_symm hc hlt
      | 5, 0 | 0, 5 | 5, 1 | 1, 5 | 5, 2 | 2, 5 | 5, 3 | 3, 5 | 5, 5 | 6, 6 =>
        simp [specC1_PocketN] at hlt
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 |
        2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 |
        4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 =>
        exact (hij ⟨by decide, by decide⟩).elim
      | n + 7, _ => omega
      | _, n + 7 => omega
    rcases sound_checkWitN_list hno hc (Finset.Subset.refl U) hinj hvU_fn hmle hadj
        witsC1P_v hany with ⟨hf, _⟩ | hC2 | hC3 | ⟨_, _, hnone, _⟩
    · simp at hf
    · exact Or.inr (Or.inl hC2)
    · exact Or.inr (Or.inr hC3)
    · simp at hnone

/-! ## 8. Collapsed `P_tail` Segment Soundness and Theorem C2 -/

private lemma nodup_append_of_disj {α : Type*} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → (∀ x ∈ l₁, x ∉ l₂) → (l₁ ++ l₂).Nodup
  | [], _, _, h2, _ => h2
  | a :: as, l₂, h1, h2, hd => by
    rw [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
    exact ⟨⟨h1.1, hd a List.mem_cons_self⟩,
      nodup_append_of_disj h1.2 h2 fun x hx => hd x (List.mem_cons_of_mem _ hx)⟩

private def InTailEnv {V : Type*} {G : SimpleGraph V} {p0 r0 : ℕ} {vtx : ℕ → V}
    (P_tail : G.Walk (vtx p0) (vtx r0)) (verts : List ℕ) (z : V) : Prop :=
  (∃ k ∈ verts, z = vtx k) ∨
    (p0 ∈ verts ∧ r0 ∈ verts ∧ z ∈ P_tail.support ∧ z ≠ vtx p0 ∧ z ≠ vtx r0)

private lemma inTailEnv_cons {V : Type*} {G : SimpleGraph V} {p0 r0 cur : ℕ} {vtx : ℕ → V}
    {P_tail : G.Walk (vtx p0) (vtx r0)} {vs : List ℕ} {z : V}
    (h : InTailEnv P_tail vs z) : InTailEnv P_tail (cur :: vs) z :=
  h.elim (fun ⟨k, hk, heq⟩ => Or.inl ⟨k, List.mem_cons_of_mem _ hk, heq⟩)
    fun ⟨hp, hr, hz, h1, h2⟩ =>
      Or.inr ⟨List.mem_cons_of_mem _ hp, List.mem_cons_of_mem _ hr, hz, h1, h2⟩

private lemma not_inTailEnv_of_not_mem {V : Type*} {G : SimpleGraph V} {N p0 r0 cur : ℕ}
    {vtx : ℕ → V} {P_tail : G.Walk (vtx p0) (vtx r0)} {vs : List ℕ}
    (hinj : ∀ i < N, ∀ j < N, vtx i = vtx j → i = j)
    (hPt_disj : ∀ z ∈ P_tail.support, ∀ k < N, z = vtx k → k = p0 ∨ k = r0)
    (hcur : cur < N) (hall : ∀ x ∈ vs, x < N) (hnot : cur ∉ vs) :
    ¬ InTailEnv P_tail vs (vtx cur) := by
  rintro (⟨k, hk, heq⟩ | ⟨_, _, hzPt, hne0, hner⟩)
  · exact hnot (hinj cur hcur k (hall k hk) heq ▸ hk)
  · rcases hPt_disj (vtx cur) hzPt cur hcur rfl with rfl | rfl
    · exact hne0 rfl
    · exact hner rfl

private lemma walk_pos_len_of_ne {V : Type*} {G : SimpleGraph V} {a b : V}
    (hne : a ≠ b) (Q : G.Walk a b) : 1 ≤ Q.length := by
  cases Q with
  | nil => exact (hne rfl).elim
  | cons _ _ => simp

private theorem buildTailWalkN {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {N p0 r0 : ℕ} {vtx : ℕ → V} {c : ZMod 3} {wt_tail : ℕ} {spec : ℕ → ℕ → ℕ}
    (P_tail : G.Walk (vtx p0) (vtx r0))
    (hp0 : p0 < N) (hr0 : r0 < N) (hpr_ne : p0 ≠ r0)
    (hinj : ∀ i < N, ∀ j < N, vtx i = vtx j → i = j)
    (hPt_path : P_tail.IsPath)
    (hPt_disj : ∀ z ∈ P_tail.support, ∀ k < N, z = vtx k → k = p0 ∨ k = r0)
    (hPt_wt : edgePathWeight w P_tail = c * (wt_tail : ZMod 3))
    (hsp_tail : ∀ i j, ((i = p0 ∧ j = r0) ∨ (i = r0 ∧ j = p0)) → spec i j = wt_tail)
    (hadj_non : ∀ i < N, ∀ j < N, ¬ ((i = p0 ∧ j = r0) ∨ (i = r0 ∧ j = p0)) →
      spec i j < 3 → G.Adj (vtx i) (vtx j) ∧ w s(vtx i, vtx j) = c * (spec i j : ZMod 3)) :
    ∀ (cur dst : ℕ) (l : List ℕ),
      cur < N → (∀ x ∈ l, x < N) → (cur :: l).Nodup → evalWalkN spec cur dst l < 3 →
      ∃ P : G.Walk (vtx cur) (vtx dst),
        P.IsPath ∧ (∀ z ∈ P.support, InTailEnv P_tail (cur :: l) z) ∧
          l.length ≤ P.length ∧ edgePathWeight w P = c * (evalWalkN spec cur dst l : ZMod 3)
  | cur, dst, [], _, _, _, hev => by
    simp only [evalWalkN] at hev
    split_ifs at hev with heq
    · rw [Nat.beq_eq] at heq; subst heq
      refine ⟨Walk.nil, Walk.IsPath.nil, ?_, by simp, by simp [evalWalkN, Nat.beq_refl]⟩
      intro z hz; simp only [Walk.support_nil, List.mem_singleton] at hz
      exact Or.inl ⟨cur, List.mem_cons_self, hz⟩
    · omega
  | cur, dst, nxt :: rest, hcur, hall, hnd, hev => by
    have hnxt : nxt < N := hall nxt List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < N := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    rw [List.nodup_cons] at hnd; rcases hnd with ⟨hcur_not, hnd_tail⟩
    simp only [evalWalkN] at hev
    split_ifs at hev with hlt
    · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hlt
      have hw1_lt : spec cur nxt < 3 := by omega
      have hw2_lt : evalWalkN spec nxt dst rest < 3 := by omega
      obtain ⟨P', hP', henv', hlen', hwt'⟩ :=
        buildTailWalkN P_tail hp0 hr0 hpr_ne hinj hPt_path hPt_disj hPt_wt hsp_tail hadj_non
          nxt dst rest hnxt hrest hnd_tail hw2_lt
      by_cases hpair : (cur = p0 ∧ nxt = r0) ∨ (cur = r0 ∧ nxt = p0)
      · have hw1 : spec cur nxt = wt_tail := hsp_tail cur nxt hpair
        have hQ_ex : ∃ Q : G.Walk (vtx cur) (vtx nxt),
            Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ P_tail.support) ∧
              1 ≤ Q.length ∧ edgePathWeight w Q = c * (spec cur nxt : ZMod 3) := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨P_tail, hPt_path, fun _ h => h,
              walk_pos_len_of_ne (fun e => hpr_ne (hinj cur hcur nxt hnxt e)) P_tail,
              by rw [hw1, hPt_wt]⟩
          · refine ⟨P_tail.reverse, ?_, ?_,
              walk_pos_len_of_ne (fun e => hpr_ne.symm (hinj cur hcur nxt hnxt e)) P_tail.reverse,
              by rw [edgePathWeight_reverse, hw1, hPt_wt]⟩
            · rw [Walk.isPath_def, Walk.support_reverse, List.nodup_reverse]
              rwa [← Walk.isPath_def]
            · intro z hz; rwa [Walk.support_reverse, List.mem_reverse] at hz
        obtain ⟨Q, hQp, hQsub, hQlen, hQwt⟩ := hQ_ex
        refine ⟨Q.append P', ?_, ?_, ?_, ?_⟩
        · rw [Walk.isPath_def, Walk.support_append]
          have hndQ : Q.support.Nodup := by rwa [← Walk.isPath_def]
          have hndP : P'.support.Nodup := by rwa [← Walk.isPath_def]
          rw [← Walk.cons_tail_support P', List.nodup_cons] at hndP
          refine nodup_append_of_disj hndQ hndP.2 fun z hzQ hzT => ?_
          have hzP : z ∈ P'.support := by
            rw [← Walk.cons_tail_support P']; exact List.mem_cons_of_mem _ hzT
          rcases henv' z hzP with ⟨k, hk, hzk⟩ | ⟨hp_in, hr_in, _⟩
          · rcases hPt_disj z (hQsub z hzQ) k (hall k hk) hzk with rfl | rfl
            · rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact hcur_not hk
              · exact hndP.1 (hzk ▸ hzT)
            · rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact hndP.1 (hzk ▸ hzT)
              · exact hcur_not hk
          · rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hcur_not hp_in
            · exact hcur_not hr_in
        · intro z hz; rw [Walk.support_append, List.mem_append] at hz
          rcases hz with hzQ | hzT
          · have hzPt := hQsub z hzQ
            by_cases hz0 : z = vtx p0
            · refine Or.inl ⟨p0, ?_, hz0⟩; rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp
            · by_cases hzr : z = vtx r0
              · refine Or.inl ⟨r0, ?_, hzr⟩; rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> simp
              · refine Or.inr ⟨?_, ?_, hzPt, hz0, hzr⟩ <;>
                  (rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
          · have hzP : z ∈ P'.support := by
              rw [← Walk.cons_tail_support P']; exact List.mem_cons_of_mem _ hzT
            exact inTailEnv_cons (henv' z hzP)
        · rw [Walk.length_append]; simp only [List.length_cons]; omega
        · simp only [evalWalkN, Nat.ble_eq.mpr hlt.1, Nat.ble_eq.mpr hlt.2,
            Bool.and_self, ↓reduceIte]
          change edgePathWeight w (Q.append P') =
            c * (((spec cur nxt + evalWalkN spec nxt dst rest) % 3 : ℕ) : ZMod 3)
          rw [edgePathWeight_append, hQwt, hwt', ← mul_add, ← zmod3_cast_mod_add hw1_lt hw2_lt]
      · obtain ⟨hst, hwst⟩ := hadj_non cur hcur nxt hnxt hpair hw1_lt
        refine ⟨Walk.cons hst P', ?_, ?_, ?_, ?_⟩
        · rw [Walk.cons_isPath_iff]
          exact ⟨hP', fun hm => not_inTailEnv_of_not_mem hinj hPt_disj hcur hall hcur_not
            (henv' _ hm)⟩
        · intro z hz; rw [Walk.support_cons, List.mem_cons] at hz
          exact hz.elim (fun h => Or.inl ⟨cur, List.mem_cons_self, h⟩)
            fun hz' => inTailEnv_cons (henv' z hz')
        · simp only [Walk.length_cons, List.length_cons]; omega
        · simp only [evalWalkN, Nat.ble_eq.mpr hlt.1, Nat.ble_eq.mpr hlt.2,
            Bool.and_self, ↓reduceIte]
          change edgePathWeight w (Walk.cons hst P') =
            c * (((spec cur nxt + evalWalkN spec nxt dst rest) % 3 : ℕ) : ZMod 3)
          rw [edgePathWeight_cons, hwst, hwt', ← mul_add, ← zmod3_cast_mod_add hw1_lt hw2_lt]
    · omega

private theorem sound_checkWitTailN {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {U : Finset V} {m : V → ℕ} {N p0 r0 : ℕ} {vtx : ℕ → V} {c : ZMod 3} {wt_tail : ℕ}
    {spec : ℕ → ℕ → ℕ} {m_idx : ℕ → ℕ}
    (P_tail : G.Walk (vtx p0) (vtx r0))
    (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0)
    (hp0 : p0 < N) (hr0 : r0 < N) (hpr_ne : p0 ≠ r0)
    (hinj : ∀ i < N, ∀ j < N, vtx i = vtx j → i = j)
    (hvtx_U : ∀ k < N, vtx k ∈ U) (hm_le : ∀ k < N, m_idx k ≤ m (vtx k))
    (hPt_path : P_tail.IsPath) (hPt_U : ∀ z ∈ P_tail.support, z ∈ U)
    (hPt_disj : ∀ z ∈ P_tail.support, ∀ k < N, z = vtx k → k = p0 ∨ k = r0)
    (hPt_wt : edgePathWeight w P_tail = c * (wt_tail : ZMod 3))
    (hsp_tail : ∀ i j, ((i = p0 ∧ j = r0) ∨ (i = r0 ∧ j = p0)) → spec i j = wt_tail)
    (hadj_non : ∀ i < N, ∀ j < N, ¬ ((i = p0 ∧ j = r0) ∨ (i = r0 ∧ j = p0)) →
      spec i j < 3 → G.Adj (vtx i) (vtx j) ∧ w s(vtx i, vtx j) = c * (spec i j : ZMod 3))
    {wits : List Wit} (hval : wits.all (validWitTailStruct N p0 r0) = true)
    (hany : wits.any (checkWitN spec m_idx) = true) :
    ConfigC2 G w U m ∨ ConfigC3 G w U m := by
  obtain ⟨wit, hw_mem, hcw⟩ := List.any_eq_true.mp hany
  have hv := (List.all_eq_true.mp hval) wit hw_mem
  have realize : ∀ {i j : ℕ} {l : List ℕ},
      validWalkStruct N i l = true → evalWalkN spec i j l < 3 →
      ∃ P : G.Walk (vtx i) (vtx j), P.IsPath ∧ (∀ z ∈ P.support, z ∈ U) ∧
        l.length ≤ P.length ∧ edgePathWeight w P = c * (evalWalkN spec i j l : ZMod 3) := by
    intro i j l hvs hev
    obtain ⟨hi, hl, hnd⟩ := validWalkStruct_iff.mp hvs
    obtain ⟨P, hP, henv, hlen, hwt⟩ :=
      buildTailWalkN P_tail hp0 hr0 hpr_ne hinj hPt_path hPt_disj hPt_wt hsp_tail hadj_non
        i j l hi hl hnd hev
    refine ⟨P, hP, ?_, hlen, hwt⟩
    intro z hz
    rcases henv z hz with ⟨k, hk, rfl⟩ | ⟨_, _, hzPt, _⟩
    · rw [List.mem_cons] at hk
      exact hk.elim (fun e => e ▸ hvtx_U i hi) fun hk' => hvtx_U k (hl k hk')
    · exact hPt_U z hzPt
  cases wit with
  | zeroCyc a b rest =>
    simp only [validWitTailStruct, validWitStruct, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨hnprB, ⟨hb, hvw⟩, hlen2⟩
    have hnpr : ¬ ((a = p0 ∧ b = r0) ∨ (a = r0 ∧ b = p0)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp at hnprB
    have ha : a < N := (validWalkStruct_iff.mp hvw).1
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcw
    rcases hcw with ⟨⟨hw1', hw2'⟩, hmod⟩
    have hw1 : spec a b < 3 := by omega
    have hw2 : evalWalkN spec a b rest < 3 := by omega
    have hmod' : (spec a b + evalWalkN spec a b rest) % 3 = 0 := hmod
    obtain ⟨hab, hwab⟩ := hadj_non a ha b hb hnpr hw1
    obtain ⟨P, hP, _, hPlen, hPwt⟩ := realize (j := b) hvw hw2
    have hcyc := cons_rev_isCycle hab P (by rwa [← Walk.isPath_def]) (by omega)
    have hwz : ((Walk.cons hab P.reverse).edges.map w).sum = 0 := by
      change edgePathWeight w (Walk.cons hab P.reverse) = 0
      rw [edgePathWeight_cons, edgePathWeight_reverse, hwab, hPwt, ← mul_add,
        ← zmod3_cast_mod_add hw1 hw2, hmod']
      simp
    exact (hno (vtx a) _ hcyc hwz).elim
  | cfgB _ _ => simp [validWitTailStruct, validWitStruct] at hv
  | twoPaths _ _ _ _ => simp [validWitTailStruct, validWitStruct] at hv
  | cfgC2 i j l1 l2 =>
    simp only [validWitTailStruct, validWitStruct, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne] at hv
    rcases hv with ⟨⟨⟨⟨hi, hj⟩, hne⟩, hv1⟩, hv2⟩
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, not_beq_nat_iff] at hcw
    rcases hcw with ⟨⟨hmi, hmj⟩, ⟨⟨hw1', hw2'⟩, hne_w⟩⟩
    have hw1 : evalWalkN spec i j l1 < 3 := by omega
    have hw2 : evalWalkN spec i j l2 < 3 := by omega
    obtain ⟨P₁, hP₁, hs₁, _, hwt1⟩ := realize (j := j) hv1 hw1
    obtain ⟨P₂, hP₂, hs₂, _, hwt2⟩ := realize (j := j) hv2 hw2
    refine Or.inl ⟨vtx i, hvtx_U i hi, vtx j, hvtx_U j hj,
      fun e => hne (hinj i hi j hj e), le_trans hmi (hm_le i hi),
      le_trans hmj (hm_le j hj), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩
    rw [hwt1, hwt2]; exact zmod3_mul_cast_ne hc hw1 hw2 hne_w
  | cfgC3 i j l0 l1 l2 =>
    simp only [validWitTailStruct, validWitStruct, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne] at hv
    rcases hv with ⟨⟨⟨⟨⟨hi, hj⟩, hne⟩, hv0⟩, hv1⟩, hv2⟩
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcw
    rcases hcw with ⟨⟨⟨⟨hmi, hmj⟩, he0⟩, he1⟩, he2⟩
    obtain ⟨P₀, hP₀, hs₀, _, hwt0⟩ := realize (j := j) hv0 (by omega)
    obtain ⟨P₁, hP₁, hs₁, _, hwt1⟩ := realize (j := j) hv1 (by omega)
    obtain ⟨P₂, hP₂, hs₂, _, hwt2⟩ := realize (j := j) hv2 (by omega)
    refine Or.inr ⟨vtx i, hvtx_U i hi, vtx j, hvtx_U j hj,
      fun e => hne (hinj i hi j hj e), le_trans hmi (hm_le i hi),
      le_trans hmj (hm_le j hj), fun t => ?_⟩
    rcases zmod3_mul_surj hc t with rfl | rfl | rfl
    · exact ⟨P₀, hP₀, hs₀, by rw [hwt0, he0]⟩
    · exact ⟨P₁, hP₁, hs₁, by rw [hwt1, he1]⟩
    · exact ⟨P₂, hP₂, hs₂, by rw [hwt2, he2]⟩

private lemma c2_triangle_fast {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {U : Finset V} {m : V → ℕ} {v prev leaf : V}
    (hno : NoZeroEdgeCycle G w) (hvU : v ∈ U) (hpU : prev ∈ U) (hlU : leaf ∈ U)
    (hv_leaf : G.Adj v leaf) (hv_prev : G.Adj v prev) (hprev_leaf : G.Adj prev leaf)
    (hm_leaf : 2 ≤ m leaf) (hm_v : 2 ≤ m v) :
    ConfigC2 G w U m ∨
      (w s(v, leaf) = w s(v, prev) + w s(prev, leaf) ∧
        w s(v, prev) + w s(prev, leaf) ≠ 0) := by
  by_cases hneq : w s(v, leaf) ≠ w s(v, prev) + w s(prev, leaf)
  · left
    obtain ⟨P₁, hP₁, hs₁, hw₁⟩ := path1_spec (w := w) (S := U) hv_leaf hvU hlU
    obtain ⟨P₂, hP₂, hs₂, hw₂⟩ := path2_spec (w := w) (S := U) hv_prev hprev_leaf
      hv_leaf.ne hvU hpU hlU
    exact ⟨v, hvU, leaf, hlU, hv_leaf.ne, hm_v, hm_leaf, P₁, P₂, hP₁, hP₂, hs₁, hs₂,
      by rw [hw₁, hw₂]; exact hneq⟩
  · rw [not_ne_iff] at hneq; right; refine ⟨hneq, ?_⟩
    intro hsum
    let P : G.Walk v leaf := Walk.cons hv_prev (Walk.cons hprev_leaf Walk.nil)
    have hPnd : P.support.Nodup := by
      simp only [P, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false]
      exact ⟨by rintro (rfl | rfl); exact hv_prev.ne rfl; exact hv_leaf.ne rfl,
        hprev_leaf.ne, not_false, by simp⟩
    have hcyc := cons_rev_isCycle hv_leaf P hPnd (by simp [P])
    have hwz : ((Walk.cons hv_leaf P.reverse).edges.map w).sum = 0 := by
      change edgePathWeight w (Walk.cons hv_leaf P.reverse) = 0
      simp only [P, edgePathWeight_cons, edgePathWeight_reverse, edgePathWeight_nil, add_zero]
      rw [hneq, hsum, add_zero]
    exact hno v _ hcyc hwz

private lemma c2_tri_weights {c a b l : ZMod 3} (hc : c ≠ 0)
    (heq : l = a + b) (hnz : a + b ≠ 0) :
    let wvp := (c * a).val
    let wpl := (c * b).val
    let wvl := Nat.mod (Nat.add wvp wpl) 3
    l = c * (wvl : ZMod 3) ∧ Nat.beq wvl 0 = false := by
  intro wvp wpl wvl
  have hcast : (wvl : ZMod 3) = c * l := by
    change (((wvp + wpl) % 3 : ℕ) : ZMod 3) = c * l
    rw [zmod3_cast_mod_add (ZMod.val_lt _) (ZMod.val_lt _), ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ← mul_add, heq]
  refine ⟨by rw [hcast, zmod3_inv_mul hc], ?_⟩
  cases hb : Nat.beq wvl 0
  · rfl
  · exfalso
    have hz : wvl = 0 := Nat.beq_eq.mp hb
    have hcl : c * l = 0 := by rw [← hcast, hz]; simp
    have hl0 : l = 0 := by rw [← zmod3_inv_mul (a := l) hc, hcl, mul_zero]
    exact hnz (heq ▸ hl0)

private lemma c2_4_closeN {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U C V_core : Finset V} {m : V → ℕ} {v r leaf prev : V}
    {isK4 : Bool} (h4 : if isK4 then CoreK4 G w V_core r else CoreDiamond G w V_core r)
    (hVc_sub : V_core ⊆ C) (hleaf_C : leaf ∈ C) (hleaf_not : leaf ∉ V_core)
    (hprev_C : prev ∈ C) (hprev_not : prev ∉ V_core) (hlp_ne : leaf ≠ prev)
    (hvU : v ∈ U) (hC_sub : C ⊆ U.erase v)
    (hv_leaf : G.Adj v leaf) (hv_prev : G.Adj v prev) (hprev_leaf : G.Adj prev leaf)
    (hm_leaf : 2 ≤ m leaf) (hm_v : 2 ≤ m v)
    (P_tail : G.Walk prev r) (hPt_path : P_tail.IsPath)
    (hPt_C : ∀ z ∈ P_tail.support, z ∈ C) (hPt_core : ∀ z ∈ P_tail.support, z ∈ V_core → z = r)
    (hPt_nleaf : leaf ∉ P_tail.support)
    (hdeg_core : ∀ u ∈ V_core, u ≠ r →
      4 ≤ degIn G V_core u + (if G.Adj v u then m u + 1 else m u))
    (hno : NoZeroEdgeCycle G w) (hw_eq : w s(v, leaf) = w s(v, prev) + w s(prev, leaf))
    (hw_nz : w s(v, prev) + w s(prev, leaf) ≠ 0) :
    ConfigC2 G w U m ∨ ConfigC3 G w U m := by
  obtain ⟨q₂, h₁, h₂, c, hc, hnd, hVc, hq₁₂, hh₁₂, hwh, h11, h12, h21, h22,
    hw11, hw12, hw21, hw22⟩ := core4_norm_root h4
  have hv_not : v ∉ C := fun hvC => (Finset.mem_erase.mp (hC_sub hvC)).1 rfl
  obtain ⟨hwvl_eq, hbeq0⟩ := c2_tri_weights hc hw_eq hw_nz
  let wt := (c * edgePathWeight w P_tail).val
  let wpl := (c * w s(prev, leaf)).val
  let wvp := (c * w s(v, prev)).val
  let wvl := Nat.mod (Nat.add wvp wpl) 3
  let o1 := codeEdge G w c v q₂
  let o2 := codeEdge G w c v h₁
  have hnd5 : ([r, q₂, h₁, h₂, prev] : List V).Nodup := nodup_snoc hnd (by
    intro hm; apply hprev_not; rw [hVc]; simpa [Finset.mem_insert] using hm)
  have hnd6 : ([r, q₂, h₁, h₂, prev, leaf] : List V).Nodup := nodup_snoc hnd5 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact hleaf_not (by simp [hVc])
    · exact hleaf_not (by simp [hVc])
    · exact hleaf_not (by simp [hVc])
    · exact hleaf_not (by simp [hVc])
    · exact hlp_ne rfl)
  have hnd7 : ([r, q₂, h₁, h₂, prev, leaf, v] : List V).Nodup := nodup_snoc hnd6 (by
    intro hm; apply hv_not
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hVc_sub (by simp [hVc])
    · exact hVc_sub (by simp [hVc])
    · exact hVc_sub (by simp [hVc])
    · exact hVc_sub (by simp [hVc])
    · exact hprev_C
    · exact hleaf_C)
  let vtx := nthDef v [r, q₂, h₁, h₂, prev, leaf, v]
  have hinj := nthDef_inj v hnd7
  have hvtx_U : ∀ k < 7, vtx k ∈ U := by
    intro k hk; match k with
    | 0 | 1 | 2 | 3 =>
      exact Finset.mem_of_mem_erase (hC_sub (hVc_sub (by simp [vtx, nthDef, hVc])))
    | 4 => exact Finset.mem_of_mem_erase (hC_sub hprev_C)
    | 5 => exact Finset.mem_of_mem_erase (hC_sub hleaf_C)
    | 6 => exact hvU
  have hPt_U : ∀ z ∈ P_tail.support, z ∈ U :=
    fun z hz => Finset.mem_of_mem_erase (hC_sub (hPt_C z hz))
  have hPt_wt : edgePathWeight w P_tail = c * (wt : ZMod 3) := by
    simp only [wt, ZMod.natCast_zmod_val]; exact (zmod3_inv_mul hc).symm
  have hc4 : V_core.card = 4 := hVc ▸ card_four_of_nodup hnd
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd'
  rcases hnd' with ⟨hrn, _, _⟩
  have hq2_ne : q₂ ≠ r := fun e => hrn (Or.inl e.symm)
  have hPt_disj : ∀ z ∈ P_tail.support, ∀ k < 7, z = vtx k → k = 4 ∨ k = 0 := by
    intro z hzPt k hk hzk; match k with
    | 0 => exact Or.inr rfl
    | 1 => dsimp only [vtx, nthDef] at hzk; subst hzk
           exact (hq2_ne (hPt_core _ hzPt (by simp [hVc]))).elim
    | 2 => dsimp only [vtx, nthDef] at hzk; subst hzk
           exact (h11.ne' (hPt_core _ hzPt (by simp [hVc]))).elim
    | 3 => dsimp only [vtx, nthDef] at hzk; subst hzk
           exact (h12.ne' (hPt_core _ hzPt (by simp [hVc]))).elim
    | 4 => exact Or.inl rfl
    | 5 => dsimp only [vtx, nthDef] at hzk; subst hzk; exact (hPt_nleaf hzPt).elim
    | 6 => dsimp only [vtx, nthDef] at hzk; subst hzk; exact (hv_not (hPt_C _ hzPt)).elim
  have hadj_in := core4_inner_hadj (isK4 := isK4) (vtx := vtx) rfl rfl rfl rfl hq₁₂ hh₁₂ hwh
    h11 h12 h21 h22 hw11 hw12 hw21 hw22
  cases isK4
  · simp only [Bool.false_eq_true, ↓reduceIte] at hq₁₂
    have hm_le : ∀ k < 7, mC2_4N false o1 o2 0 k ≤ m (vtx k) := by
      intro k hk; match k with
      | 0 | 3 | 4 => exact Nat.zero_le _
      | 1 =>
        change mC2_4N false o1 o2 0 1 ≤ m q₂
        have hd := degIn_le_card_sub_two G V_core
          (by simp [hVc] : q₂ ∈ V_core) (by simp [hVc] : r ∈ V_core)
          hq2_ne.symm fun ha => hq₁₂ ha.symm
        exact m_bound_codeEdge G w c (hdeg_core q₂ (by simp [hVc]) hq2_ne)
          (by omega : degIn G V_core q₂ ≤ 2)
      | 2 =>
        change mC2_4N false o1 o2 0 2 ≤ m h₁
        have hd := degIn_le_card_sub_one G V_core (by simp [hVc] : h₁ ∈ V_core)
        exact m_bound_codeEdge G w c (hdeg_core h₁ (by simp [hVc]) h11.ne')
          (by omega : degIn G V_core h₁ ≤ 3)
      | 5 => exact hm_leaf
      | 6 => exact hm_v
    have hadj_non : ∀ i < 7, ∀ j < 7, ¬ ((i = 4 ∧ j = 0) ∨ (i = 0 ∧ j = 4)) →
        specC2_4N false wt wpl wvp wvl 3 o1 o2 3 i j < 3 →
        G.Adj (vtx i) (vtx j) ∧
          w s(vtx i, vtx j) = c * (specC2_4N false wt wpl wvp wvl 3 o1 o2 3 i j : ZMod 3) := by
      intro i hi j hj hpair hlt
      by_cases hij : i < 4 ∧ j < 4
      · rw [specC2_4N_lt4 hij.1 hij.2] at hlt ⊢; exact hadj_in i hij.1 j hij.2 hlt
      · match i, j with
      | 4, 0 => exact (hpair (Or.inl ⟨rfl, rfl⟩)).elim
      | 0, 4 => exact (hpair (Or.inr ⟨rfl, rfl⟩)).elim
      | 4, 5 => simp only [vtx, nthDef, specC2_4N, wpl, ZMod.natCast_zmod_val]
                exact ⟨hprev_leaf, (zmod3_inv_mul hc).symm⟩
      | 5, 4 => simp only [vtx, nthDef, specC2_4N, wpl, ZMod.natCast_zmod_val, Sym2.eq_swap]
                exact ⟨hprev_leaf.symm, (zmod3_inv_mul hc).symm⟩
      | 6, 4 => simp only [vtx, nthDef, specC2_4N, wvp, ZMod.natCast_zmod_val]
                exact ⟨hv_prev, (zmod3_inv_mul hc).symm⟩
      | 4, 6 => simp only [vtx, nthDef, specC2_4N, wvp, ZMod.natCast_zmod_val, Sym2.eq_swap]
                exact ⟨hv_prev.symm, (zmod3_inv_mul hc).symm⟩
      | 6, 5 => simp only [vtx, nthDef, specC2_4N]; exact ⟨hv_leaf, hwvl_eq⟩
      | 5, 6 => simp only [vtx, nthDef, specC2_4N, Sym2.eq_swap]; exact ⟨hv_leaf.symm, hwvl_eq⟩
      | 6, 1 => simp only [vtx, nthDef, specC2_4N, o1] at hlt ⊢; exact codeEdge_spec hc hlt
      | 1, 6 => simp only [vtx, nthDef, specC2_4N, o1] at hlt ⊢; exact codeEdge_spec_symm hc hlt
      | 6, 2 => simp only [vtx, nthDef, specC2_4N, o2] at hlt ⊢; exact codeEdge_spec hc hlt
      | 2, 6 => simp only [vtx, nthDef, specC2_4N, o2] at hlt ⊢; exact codeEdge_spec_symm hc hlt
      | 6, 0 | 0, 6 | 6, 3 | 3, 6 | 4, 1 | 1, 4 | 4, 2 | 2, 4 | 4, 3 | 3, 4 |
        5, 0 | 0, 5 | 5, 1 | 1, 5 | 5, 2 | 2, 5 | 5, 3 | 3, 5 | 4, 4 | 5, 5 | 6, 6 =>
        change 3 < 3 at hlt; omega
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 |
        2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
        exact (hij ⟨by decide, by decide⟩).elim
      | n + 7, _ => omega
      | _, n + 7 => omega
    have h0 := (allNat3_iff _).mp ((allNat3_iff _).mp ((allNat3_iff _).mp c2D_okN
      wt (ZMod.val_lt _)) wpl (ZMod.val_lt _)) wvp (ZMod.val_lt _)
    dsimp only at h0
    rw [hbeq0, Bool.false_or] at h0
    have hany := (allNat4_iff _).mp ((allNat4_iff _).mp h0
      o1 (codeEdge_lt4 G w c v _)) o2 (codeEdge_lt4 G w c v _)
    exact sound_checkWitTailN (P_tail : G.Walk (vtx 4) (vtx 0)) hno hc
      (show 4 < 7 by decide) (show 0 < 7 by decide) (by decide) hinj hvtx_U hm_le hPt_path
      hPt_U hPt_disj hPt_wt
      (by rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl) hadj_non witsC2D_v hany
  · have hm_le : ∀ k < 7, mC2_4N true o1 0 0 k ≤ m (vtx k) := by
      intro k hk; match k with
      | 0 | 2 | 3 | 4 => exact Nat.zero_le _
      | 1 =>
        change mC2_4N true o1 0 0 1 ≤ m q₂
        have hd := degIn_le_card_sub_one G V_core (by simp [hVc] : q₂ ∈ V_core)
        exact m_bound_codeEdge G w c (hdeg_core q₂ (by simp [hVc]) hq2_ne)
          (by omega : degIn G V_core q₂ ≤ 3)
      | 5 => exact hm_leaf
      | 6 => exact hm_v
    have hadj_non : ∀ i < 7, ∀ j < 7, ¬ ((i = 4 ∧ j = 0) ∨ (i = 0 ∧ j = 4)) →
        specC2_4N true wt wpl wvp wvl 3 o1 3 3 i j < 3 →
        G.Adj (vtx i) (vtx j) ∧
          w s(vtx i, vtx j) = c * (specC2_4N true wt wpl wvp wvl 3 o1 3 3 i j : ZMod 3) := by
      intro i hi j hj hpair hlt
      by_cases hij : i < 4 ∧ j < 4
      · rw [specC2_4N_lt4 hij.1 hij.2] at hlt ⊢; exact hadj_in i hij.1 j hij.2 hlt
      · match i, j with
      | 4, 0 => exact (hpair (Or.inl ⟨rfl, rfl⟩)).elim
      | 0, 4 => exact (hpair (Or.inr ⟨rfl, rfl⟩)).elim
      | 4, 5 => simp only [vtx, nthDef, specC2_4N, wpl, ZMod.natCast_zmod_val]
                exact ⟨hprev_leaf, (zmod3_inv_mul hc).symm⟩
      | 5, 4 => simp only [vtx, nthDef, specC2_4N, wpl, ZMod.natCast_zmod_val, Sym2.eq_swap]
                exact ⟨hprev_leaf.symm, (zmod3_inv_mul hc).symm⟩
      | 6, 4 => simp only [vtx, nthDef, specC2_4N, wvp, ZMod.natCast_zmod_val]
                exact ⟨hv_prev, (zmod3_inv_mul hc).symm⟩
      | 4, 6 => simp only [vtx, nthDef, specC2_4N, wvp, ZMod.natCast_zmod_val, Sym2.eq_swap]
                exact ⟨hv_prev.symm, (zmod3_inv_mul hc).symm⟩
      | 6, 5 => simp only [vtx, nthDef, specC2_4N]; exact ⟨hv_leaf, hwvl_eq⟩
      | 5, 6 => simp only [vtx, nthDef, specC2_4N, Sym2.eq_swap]; exact ⟨hv_leaf.symm, hwvl_eq⟩
      | 6, 1 => simp only [vtx, nthDef, specC2_4N, o1] at hlt ⊢; exact codeEdge_spec hc hlt
      | 1, 6 => simp only [vtx, nthDef, specC2_4N, o1] at hlt ⊢; exact codeEdge_spec_symm hc hlt
      | 6, 0 | 0, 6 | 6, 2 | 2, 6 | 6, 3 | 3, 6 | 4, 1 | 1, 4 | 4, 2 | 2, 4 | 4, 3 | 3, 4 |
        5, 0 | 0, 5 | 5, 1 | 1, 5 | 5, 2 | 2, 5 | 5, 3 | 3, 5 | 4, 4 | 5, 5 | 6, 6 =>
        change 3 < 3 at hlt; omega
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 |
        2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
        exact (hij ⟨by decide, by decide⟩).elim
      | n + 7, _ => omega
      | _, n + 7 => omega
    have h0 := (allNat3_iff _).mp ((allNat3_iff _).mp ((allNat3_iff _).mp c2K_okN
      wt (ZMod.val_lt _)) wpl (ZMod.val_lt _)) wvp (ZMod.val_lt _)
    dsimp only at h0
    rw [hbeq0, Bool.false_or] at h0
    have hany := (allNat4_iff _).mp h0 o1 (codeEdge_lt4 G w c v _)
    exact sound_checkWitTailN (P_tail : G.Walk (vtx 4) (vtx 0)) hno hc
      (show 4 < 7 by decide) (show 0 < 7 by decide) (by decide) hinj hvtx_U hm_le hPt_path
      hPt_U hPt_disj hPt_wt
      (by rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl) hadj_non witsC2K_v hany

/-- **Theorem C2 (`escapingCore_tail_adj_prev_all_hit`):**
For `L ≥ 2`, whenever `v` is adjacent to both `leaf` and `prev` at the tip of pendant path
`P_tail : G.Walk prev r` attached to `EscapingCore G w V_core r`, `(U, m)` closes unconditionally
into `ConfigC2 G w U m ∨ ConfigC3 G w U m`. -/
theorem escapingCore_tail_adj_prev_all_hit {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C V_core : Finset V} {m : V → ℕ}
    {v r leaf prev : V}
    (hcore : EscapingCore G w V_core r) (hVc_sub : V_core ⊆ C)
    (hleaf_C : leaf ∈ C) (hleaf_not : leaf ∉ V_core)
    (hprev_C : prev ∈ C) (hprev_not : prev ∉ V_core) (hlp_ne : leaf ≠ prev)
    (hvU : v ∈ U) (hC_sub : C ⊆ U.erase v)
    (hv_leaf : G.Adj v leaf) (hv_prev : G.Adj v prev) (hprev_leaf : G.Adj prev leaf)
    (hm_leaf : 2 ≤ m leaf) (hm_v : 2 ≤ m v)
    (P_tail : G.Walk prev r) (hPt_path : P_tail.IsPath)
    (hPt_C : ∀ z ∈ P_tail.support, z ∈ C) (hPt_core : ∀ z ∈ P_tail.support, z ∈ V_core → z = r)
    (hPt_nleaf : leaf ∉ P_tail.support)
    (hdeg_core : ∀ u ∈ V_core, u ≠ r →
      4 ≤ degIn G V_core u + (if G.Adj v u then m u + 1 else m u))
    (hno : NoZeroEdgeCycle G w) :
    ConfigC2 G w U m ∨ ConfigC3 G w U m := by
  have hpU : prev ∈ U := Finset.mem_of_mem_erase (hC_sub hprev_C)
  have hlU : leaf ∈ U := Finset.mem_of_mem_erase (hC_sub hleaf_C)
  rcases c2_triangle_fast hno hvU hpU hlU hv_leaf hv_prev hprev_leaf hm_leaf hm_v with
    hC2 | ⟨hw_eq, hw_nz⟩
  · exact Or.inl hC2
  · rcases hcore with hD | hK | hP
    · exact c2_4_closeN (isK4 := false) (by simpa using hD) hVc_sub hleaf_C hleaf_not
        hprev_C hprev_not hlp_ne hvU hC_sub hv_leaf hv_prev hprev_leaf hm_leaf hm_v
        P_tail hPt_path hPt_C hPt_core hPt_nleaf hdeg_core hno hw_eq hw_nz
    · exact c2_4_closeN (isK4 := true) (by simpa using hK) hVc_sub hleaf_C hleaf_not
        hprev_C hprev_not hlp_ne hvU hC_sub hv_leaf hv_prev hprev_leaf hm_leaf hm_v
        P_tail hPt_path hPt_C hPt_core hPt_nleaf hdeg_core hno hw_eq hw_nz
    · have hcore' : EscapingCore G w V_core r := Or.inr (Or.inr hP)
      have hd3 := escapingCore_degIn_le_three hcore'
      rcases hP with ⟨q₁, q₂, h₁, h₂, p, hnd, hVc, hrp, hnq, hh₁₂, h11, h12, h21, h22,
        hpq₁, hpq₂, hnph₁, hnph₂, hwh, hwp1, hwp2, c, hc, hw11, hw12, hw21, hw22⟩
      subst hrp
      have hv_not : v ∉ C := fun hvC => (Finset.mem_erase.mp (hC_sub hvC)).1 rfl
      obtain ⟨hwvl_eq, hbeq0⟩ := c2_tri_weights hc hw_eq hw_nz
      let wt := (c * edgePathWeight w P_tail).val
      let wpl := (c * w s(prev, leaf)).val
      let wvp := (c * w s(v, prev)).val
      let wvl := Nat.mod (Nat.add wvp wpl) 3
      let o0 := codeEdge G w c v q₁
      have hnd6 : ([q₁, q₂, h₁, h₂, r, prev] : List V).Nodup := nodup_snoc hnd (by
        intro hm; apply hprev_not; rw [hVc]; simpa [Finset.mem_insert] using hm)
      have hnd7 : ([q₁, q₂, h₁, h₂, r, prev, leaf] : List V).Nodup := nodup_snoc hnd6 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact hleaf_not (by simp [hVc])
        · exact hleaf_not (by simp [hVc])
        · exact hleaf_not (by simp [hVc])
        · exact hleaf_not (by simp [hVc])
        · exact hleaf_not (by simp [hVc])
        · exact hlp_ne rfl)
      have hnd8 : ([q₁, q₂, h₁, h₂, r, prev, leaf, v] : List V).Nodup := nodup_snoc hnd7 (by
        intro hm; apply hv_not
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hVc_sub (by simp [hVc])
        · exact hVc_sub (by simp [hVc])
        · exact hVc_sub (by simp [hVc])
        · exact hVc_sub (by simp [hVc])
        · exact hVc_sub (by simp [hVc])
        · exact hprev_C
        · exact hleaf_C)
      let vtx := nthDef v [q₁, q₂, h₁, h₂, r, prev, leaf, v]
      have hinj := nthDef_inj v hnd8
      have hvtx_U : ∀ k < 8, vtx k ∈ U := by
        intro k hk; match k with
        | 0 | 1 | 2 | 3 | 4 =>
          exact Finset.mem_of_mem_erase (hC_sub (hVc_sub (by simp [vtx, nthDef, hVc])))
        | 5 => exact hpU
        | 6 => exact hlU
        | 7 => exact hvU
      have hPt_U : ∀ z ∈ P_tail.support, z ∈ U :=
        fun z hz => Finset.mem_of_mem_erase (hC_sub (hPt_C z hz))
      have hPt_wt : edgePathWeight w P_tail = c * (wt : ZMod 3) := by
        simp only [wt, ZMod.natCast_zmod_val]; exact (zmod3_inv_mul hc).symm
      have hnd' := hnd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd'
      rcases hnd' with ⟨_, _, hh₁n, hh₂n, _⟩
      have hPt_disj : ∀ z ∈ P_tail.support, ∀ k < 8, z = vtx k → k = 5 ∨ k = 4 := by
        intro z hzPt k hk hzk; match k with
        | 0 => dsimp only [vtx, nthDef] at hzk; subst hzk
               exact (hpq₁.ne' (hPt_core _ hzPt (by simp [hVc]))).elim
        | 1 => dsimp only [vtx, nthDef] at hzk; subst hzk
               exact (hpq₂.ne' (hPt_core _ hzPt (by simp [hVc]))).elim
        | 2 => dsimp only [vtx, nthDef] at hzk; subst hzk
               exact ((fun e => hh₁n (Or.inr e)) (hPt_core _ hzPt (by simp [hVc]))).elim
        | 3 => dsimp only [vtx, nthDef] at hzk; subst hzk
               exact (hh₂n (hPt_core _ hzPt (by simp [hVc]))).elim
        | 4 => exact Or.inr rfl
        | 5 => exact Or.inl rfl
        | 6 => dsimp only [vtx, nthDef] at hzk; subst hzk; exact (hPt_nleaf hzPt).elim
        | 7 => dsimp only [vtx, nthDef] at hzk; subst hzk; exact (hv_not (hPt_C _ hzPt)).elim
      have hm_le : ∀ k < 8, mC2_PocketN o0 0 0 0 k ≤ m (vtx k) := by
        intro k hk; match k with
        | 0 =>
          change mC2_PocketN o0 0 0 0 0 ≤ m q₁
          exact m_bound_codeEdge G w c (hdeg_core q₁ (by simp [hVc]) hpq₁.ne')
            (hd3 q₁ (by simp [hVc]))
        | 1 | 2 | 3 | 4 | 5 => exact Nat.zero_le _
        | 6 => exact hm_leaf
        | 7 => exact hm_v
      have hadj_non : ∀ i < 8, ∀ j < 8, ¬ ((i = 5 ∧ j = 4) ∨ (i = 4 ∧ j = 5)) →
          specC2_PocketN wt wpl wvp wvl o0 3 3 3 3 i j < 3 →
          G.Adj (vtx i) (vtx j) ∧
            w s(vtx i, vtx j) = c * (specC2_PocketN wt wpl wvp wvl o0 3 3 3 3 i j : ZMod 3) := by
        intro i hi j hj hpair hlt
        by_cases hij : i < 5 ∧ j < 5
        · rw [specC2_PocketN_lt5 hij.1 hij.2] at hlt ⊢
          exact corePocket_inner_hadj (vtx := vtx) rfl rfl rfl rfl rfl hh₁₂ hwh
            hpq₁ hwp1 hpq₂ hwp2 h11 h12 h21 h22 hw11 hw12 hw21 hw22 i hij.1 j hij.2 hlt
        · match i, j with
        | 5, 4 => exact (hpair (Or.inl ⟨rfl, rfl⟩)).elim
        | 4, 5 => exact (hpair (Or.inr ⟨rfl, rfl⟩)).elim
        | 5, 6 => simp only [vtx, nthDef, specC2_PocketN, wpl, ZMod.natCast_zmod_val]
                  exact ⟨hprev_leaf, (zmod3_inv_mul hc).symm⟩
        | 6, 5 => simp only [vtx, nthDef, specC2_PocketN, wpl, ZMod.natCast_zmod_val, Sym2.eq_swap]
                  exact ⟨hprev_leaf.symm, (zmod3_inv_mul hc).symm⟩
        | 7, 5 => simp only [vtx, nthDef, specC2_PocketN, wvp, ZMod.natCast_zmod_val]
                  exact ⟨hv_prev, (zmod3_inv_mul hc).symm⟩
        | 5, 7 => simp only [vtx, nthDef, specC2_PocketN, wvp, ZMod.natCast_zmod_val, Sym2.eq_swap]
                  exact ⟨hv_prev.symm, (zmod3_inv_mul hc).symm⟩
        | 7, 6 => simp only [vtx, nthDef, specC2_PocketN]; exact ⟨hv_leaf, hwvl_eq⟩
        | 6, 7 => simp only [vtx, nthDef, specC2_PocketN, Sym2.eq_swap]
                  exact ⟨hv_leaf.symm, hwvl_eq⟩
        | 7, 0 => simp only [vtx, nthDef, specC2_PocketN, o0] at hlt ⊢; exact codeEdge_spec hc hlt
        | 0, 7 => simp only [vtx, nthDef, specC2_PocketN, o0] at hlt ⊢
                  exact codeEdge_spec_symm hc hlt
        | 7, 1 | 1, 7 | 7, 2 | 2, 7 | 7, 3 | 3, 7 | 7, 4 | 4, 7 |
          5, 0 | 0, 5 | 5, 1 | 1, 5 | 5, 2 | 2, 5 | 5, 3 | 3, 5 |
          6, 0 | 0, 6 | 6, 1 | 1, 6 | 6, 2 | 2, 6 | 6, 3 | 3, 6 | 6, 4 | 4, 6 |
          5, 5 | 6, 6 | 7, 7 =>
          change 3 < 3 at hlt; omega
        | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 |
          2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 |
          4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 =>
          exact (hij ⟨by decide, by decide⟩).elim
        | n + 8, _ => omega
        | _, n + 8 => omega
      have h0 := (allNat3_iff _).mp ((allNat3_iff _).mp ((allNat3_iff _).mp c2P_okN
        wt (ZMod.val_lt _)) wpl (ZMod.val_lt _)) wvp (ZMod.val_lt _)
      dsimp only at h0
      rw [hbeq0, Bool.false_or] at h0
      have hany := (allNat4_iff _).mp h0 o0 (codeEdge_lt4 G w c v _)
      exact sound_checkWitTailN (P_tail : G.Walk (vtx 5) (vtx 4)) hno hc
        (show 5 < 8 by decide) (show 4 < 8 by decide) (by decide) hinj hvtx_U hm_le hPt_path
        hPt_U hPt_disj hPt_wt
        (by rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl) hadj_non witsC2P_v hany

end S1Graphs.CoreClosureK3

/-! ### Module: CyclesMod3.StalledC2LargeK3 -/



/-!
# Closure of `StalledC2` on Connected Subsets with `4 ≤ C.card` (`k = 3`)

Proves `stalledC2_deg_two_card_ge_four`: using the smaller-instance 5-state induction hypothesis
(`S.card < U.card`), `NoZeroEdgeCycle G w`, connectivity (`IsConnSet G U` and `IsConnSet G C`),
the maximum-deficit hypothesis (`∀ u ∈ U, m u ≤ m v` with `v ∈ U`), and the degree-deficit
hypothesis (`∀ u ∈ U, 4 ≤ degIn G U u + m u`), whenever `C = U.erase v` (`4 ≤ C.card`) enters the
rigid `StalledC2` state at `(x, y)` with `degIn G C x = 2` and `degIn G C y = 2`, `(U, m)`
satisfies `ConfigA U m ∨ ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m`.
-/


namespace S1Graphs.StalledC2LargeK3

open SimpleGraph
open S1Graphs.ConnectedDeficitK3
open S1Graphs.PendantTailK3
open S1Graphs.CoreClosureK3

/-! ## 1. Deficit Monotonicity, Tightened Deficit, and Cut Confinement -/

private lemma configA_mono {V : Type*} {U : Finset V} {m₀ m : V → ℕ}
    (hle : ∀ u ∈ U, m₀ u ≤ m u) : ConfigA U m₀ → ConfigA U m := by
  rintro ⟨x, hxU, hx4⟩
  exact ⟨x, hxU, le_trans hx4 (hle x hxU)⟩

private lemma configB_mono {V : Type*} {U : Finset V} {m₀ m : V → ℕ}
    (hle : ∀ u ∈ U, m₀ u ≤ m u) : ConfigB U m₀ → ConfigB U m := by
  rintro ⟨x, hxU, y, hyU, hxy, hx3, hy3⟩
  exact ⟨x, hxU, y, hyU, hxy, le_trans hx3 (hle x hxU), le_trans hy3 (hle y hyU)⟩

private lemma configC2_mono {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {U : Finset V} {m₀ m : V → ℕ}
    (hle : ∀ u ∈ U, m₀ u ≤ m u) : ConfigC2 G w U m₀ → ConfigC2 G w U m := by
  rintro ⟨x, hxU, y, hyU, hxy, hx2, hy2, hpaths⟩
  exact ⟨x, hxU, y, hyU, hxy, le_trans hx2 (hle x hxU), le_trans hy2 (hle y hyU), hpaths⟩

private lemma configC3_mono {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {U : Finset V} {m₀ m : V → ℕ}
    (hle : ∀ u ∈ U, m₀ u ≤ m u) : ConfigC3 G w U m₀ → ConfigC3 G w U m := by
  rintro ⟨x, hxU, y, hyU, hxy, hx1, hy1, hpaths⟩
  exact ⟨x, hxU, y, hyU, hxy, le_trans hx1 (hle x hxU), le_trans hy1 (hle y hyU), hpaths⟩

private lemma degIn_eq_erase_add_ite {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U : Finset V} {v u : V} (hv : v ∈ U) (hu : u ∈ U.erase v) :
    degIn G U u = degIn G (U.erase v) u + if G.Adj v u then 1 else 0 := by
  have h := degIn_erase_add_ite G hv hu (fun _ => 0)
  simp only [zero_add, add_zero] at h
  exact h.symm

private lemma degIn_v_ge_two {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U C : Finset V} {v x y : V}
    (hCE : C = U.erase v) (hxC : x ∈ C) (hyC : y ∈ C) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) : 2 ≤ degIn G U v := by
  have hxU : x ∈ U := Finset.mem_of_mem_erase (hCE ▸ hxC)
  have hyU : y ∈ U := Finset.mem_of_mem_erase (hCE ▸ hyC)
  have hsub : ({x, y} : Finset V) ⊆ U.filter (G.Adj v) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hxU, hvx⟩
    · exact Finset.mem_filter.mpr ⟨hyU, hvy⟩
  have hcard : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy
  unfold degIn
  exact hcard ▸ Finset.card_le_card hsub

private lemma degIn_ge_two_of_not_configAB {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U : Finset V} {m : V → ℕ} {v : V}
    (hvU : v ∈ U) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdegU : ∀ u ∈ U, 4 ≤ degIn G U u + m u)
    (hvd2 : 2 ≤ degIn G U v) (hnB : ¬ ConfigB U m) :
    ∀ u ∈ U, 2 ≤ degIn G U u := by
  intro u huU
  by_cases huv : u = v
  · exact huv ▸ hvd2
  · by_contra! hlt
    have hmu3 : 3 ≤ m u := by
      have h4 := hdegU u huU
      omega
    exact hnB ⟨v, hvU, u, huU, Ne.symm huv, le_trans hmu3 (hvmax u huU), hmu3⟩

private def tightDeficit {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (v u : V) : ℕ :=
  if u = v then U.sup (fun z => 4 - degIn G U z) else 4 - degIn G U u

private lemma tightDeficit_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U : Finset V} {m : V → ℕ} {v : V}
    (hvmax : ∀ u ∈ U, m u ≤ m v) (hdegU : ∀ u ∈ U, 4 ≤ degIn G U u + m u) :
    ∀ u ∈ U, tightDeficit G U v u ≤ m u := by
  intro u huU
  unfold tightDeficit
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    refine Finset.sup_le (fun z hzU => ?_)
    have h4 := hdegU z hzU
    have hzm := hvmax z hzU
    omega
  · simp only [huv, ↓reduceIte]
    have h4 := hdegU u huU
    omega

private lemma tightDeficit_le_vmax {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U : Finset V} {v : V} :
    ∀ u ∈ U, tightDeficit G U v u ≤ tightDeficit G U v v := by
  intro u huU
  unfold tightDeficit
  simp only [↓reduceIte]
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ↓reduceIte]
    exact Finset.le_sup (f := fun z => 4 - degIn G U z) huU

private lemma tightDeficit_deg {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U : Finset V} {v : V} (hvU : v ∈ U) :
    ∀ u ∈ U, 4 ≤ degIn G U u + tightDeficit G U v u := by
  intro u _huU
  unfold tightDeficit
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    have hle : 4 - degIn G U u ≤ U.sup (fun z => 4 - degIn G U z) :=
      Finset.le_sup (f := fun z => 4 - degIn G U z) hvU
    omega
  · simp only [huv, ↓reduceIte]
    omega

private lemma walk_outside_hits_cut {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {w₀ u₀ z b : V} (Q : G.Walk z b)
    (hz : z ∈ (U.erase w₀) \ compOf G (U.erase w₀) u₀)
    (hb : b ∈ insert w₀ (compOf G (U.erase w₀) u₀))
    (hQU : ∀ u ∈ Q.support, u ∈ U) : w₀ ∈ Q.support := by
  induction Q with
  | nil =>
    rcases Finset.mem_sdiff.mp hz with ⟨hzE, hzNot⟩
    rcases Finset.mem_insert.mp hb with rfl | hbC
    · exact ((Finset.mem_erase.mp hzE).1 rfl).elim
    · exact (hzNot hbC).elim
  | @cons z z' b hadj Q' ih =>
    simp only [Walk.support_cons, List.mem_cons]
    by_cases hz'w : z' = w₀
    · exact Or.inr (hz'w ▸ Q'.start_mem_support)
    · have hz'U : z' ∈ U := hQU z' (by simp)
      have hz'E : z' ∈ U.erase w₀ := Finset.mem_erase.mpr ⟨hz'w, hz'U⟩
      have hz'Not : z' ∉ compOf G (U.erase w₀) u₀ := fun hz'C =>
        not_adj_of_mem_compOf_of_mem_sdiff z' hz'C z hz hadj.symm
      exact Or.inr (ih (Finset.mem_sdiff.mpr ⟨hz'E, hz'Not⟩) hb
        (fun u hu => hQU u (by simp [hu])))

private lemma isPath_mem_insert_compOf {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {w₀ u₀ a b : V} {P : G.Walk a b}
    (hP : P.IsPath) (hPU : ∀ u ∈ P.support, u ∈ U)
    (ha : a ∈ insert w₀ (compOf G (U.erase w₀) u₀))
    (hb : b ∈ insert w₀ (compOf G (U.erase w₀) u₀)) :
    ∀ z ∈ P.support, z ∈ insert w₀ (compOf G (U.erase w₀) u₀) := by
  induction P with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ ha
  | @cons a a' b hadj P' ih =>
    obtain ⟨hP', ha_not⟩ := (Walk.cons_isPath_iff hadj P').mp hP
    have hP'U : ∀ u ∈ P'.support, u ∈ U := fun u hu => hPU u (by simp [hu])
    by_cases ha' : a' ∈ insert w₀ (compOf G (U.erase w₀) u₀)
    · intro z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ha
      · exact ih hP' hP'U ha' hb z hz
    · have ha'w : a' ≠ w₀ := fun h => ha' (Finset.mem_insert.mpr (Or.inl h))
      have ha'Not : a' ∉ compOf G (U.erase w₀) u₀ := fun h =>
        ha' (Finset.mem_insert_of_mem h)
      have ha'S : a' ∈ (U.erase w₀) \ compOf G (U.erase w₀) u₀ :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ha'w, hPU a' (by simp)⟩, ha'Not⟩
      rcases Finset.mem_insert.mp ha with rfl | haC
      · exact (ha_not (walk_outside_hits_cut P' ha'S hb hP'U)).elim
      · exact (not_adj_of_mem_compOf_of_mem_sdiff a haC a' ha'S hadj).elim

/-! ## 2. Cut-Vertex Side-1 Path-Weight Extraction (`cut_side1_hasTwoPathWeights`) -/

private lemma isPath_append_of_inter {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b d : V} {P : G.Walk a b} {Q : G.Walk b d}
    (hP : P.IsPath) (hQ : Q.IsPath)
    (hinter : ∀ z, z ∈ P.support → z ∈ Q.support → z = b) :
    (P.append Q).IsPath := by
  induction P with
  | nil => simpa using hQ
  | @cons x y b hadj P' ih =>
    obtain ⟨hP', hxP'⟩ := (Walk.cons_isPath_iff hadj P').mp hP
    have hxb : x ≠ b := fun h => hxP' (h ▸ P'.end_mem_support)
    have hPQ' : (P'.append Q).IsPath :=
      ih hP' hQ (fun z hzP' hzQ => hinter z (by simp [hzP']) hzQ)
    have hxPQ' : x ∉ (P'.append Q).support := by
      rw [Walk.mem_support_append_iff]
      rintro (hx_in_P' | hx_in_Q)
      · exact hxP' hx_in_P'
      · exact hxb (hinter x (by simp) hx_in_Q)
    simpa [Walk.cons_append] using (Walk.cons_isPath_iff hadj (P'.append Q)).mpr ⟨hPQ', hxPQ'⟩

private lemma exists_first_hit_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {p : V → Prop} [DecidablePred p] {a b : V}
    (W : G.Walk a b) (hW : W.IsPath) (hWS : ∀ z ∈ W.support, z ∈ S) (hb : p b) :
    ∃ (h : V) (L : G.Walk a h), p h ∧ L.IsPath ∧ (∀ z ∈ L.support, z ∈ S) ∧
      (∀ z ∈ L.support, z ∈ W.support) ∧ ∀ z ∈ L.support, p z → z = h := by
  induction W with
  | @nil a =>
    refine ⟨a, Walk.nil, hb, Walk.IsPath.nil, hWS, fun _ hz => hz, fun z hz _ => ?_⟩
    simpa using hz
  | @cons a a' b hadj W' ih =>
    by_cases ha : p a
    · refine ⟨a, Walk.nil, ha, Walk.IsPath.nil, ?_, ?_, fun z hz _ => by simpa using hz⟩
      · intro z hz
        simp only [Walk.support_nil, List.mem_singleton] at hz
        exact hWS z (by simp [hz])
      · intro z hz
        simp only [Walk.support_nil, List.mem_singleton] at hz
        simp [hz]
    · obtain ⟨hW', ha_not⟩ := (Walk.cons_isPath_iff hadj W').mp hW
      obtain ⟨h, L', hh, hL', hL'S, hL'W, hfirst⟩ :=
        ih hW' (fun z hz => hWS z (by simp [hz])) hb
      have ha_notL : a ∉ L'.support := fun hm => ha_not (hL'W a hm)
      refine ⟨h, Walk.cons hadj L', hh, (Walk.cons_isPath_iff hadj L').mpr ⟨hL', ha_notL⟩,
        ?_, ?_, ?_⟩
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hWS z (by simp)
        · exact hL'S z hz
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz ⊢
        exact hz.imp id (hL'W z)
      · intro z hz hpz
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact (ha hpz).elim
        · exact hfirst z hz hpz

private lemma split_path_at_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {x y h : V} (P : G.Walk x y) (hP : P.IsPath) (hh : h ∈ P.support) :
    ∃ (A : G.Walk x h) (B : G.Walk h y),
      A.IsPath ∧ B.IsPath ∧
      (∀ z ∈ A.support, z ∈ P.support) ∧ (∀ z ∈ B.support, z ∈ P.support) ∧
      (∀ z, z ∈ A.support → z ∈ B.support → z = h) ∧
      edgePathWeight w A + edgePathWeight w B = edgePathWeight w P := by
  induction P with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hh
    subst hh
    exact ⟨Walk.nil, Walk.nil, Walk.IsPath.nil, Walk.IsPath.nil,
      fun _ hz => hz, fun _ hz => hz, fun z hz _ => by simpa using hz, by simp⟩
  | @cons x x' y hadj P' ih =>
    obtain ⟨hP', hx_not⟩ := (Walk.cons_isPath_iff hadj P').mp hP
    by_cases hhx : h = x
    · subst hhx
      refine ⟨Walk.nil, Walk.cons hadj P', Walk.IsPath.nil, hP,
        fun z hz => ?_, fun _ hz => hz, fun z hz _ => by simpa using hz, by simp⟩
      simp only [Walk.support_nil, List.mem_singleton] at hz
      simp [hz]
    · simp only [Walk.support_cons, List.mem_cons] at hh
      have hh' : h ∈ P'.support := hh.resolve_left hhx
      obtain ⟨A', B, hA', hB, hA'P, hBP, hinter, hwAB⟩ := ih hP' hh'
      have hx_notA : x ∉ A'.support := fun hm => hx_not (hA'P x hm)
      refine ⟨Walk.cons hadj A', B, (Walk.cons_isPath_iff hadj A').mpr ⟨hA', hx_notA⟩, hB,
        ?_, ?_, ?_, ?_⟩
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz ⊢
        exact hz.imp id (hA'P z)
      · intro z hz
        simp [hBP z hz]
      · intro z hzA hzB
        simp only [Walk.support_cons, List.mem_cons] at hzA
        rcases hzA with rfl | hzA'
        · exact (hx_not (hBP z hzB)).elim
        · exact hinter z hzA' hzB
      · rw [edgePathWeight_cons, add_assoc, hwAB, edgePathWeight_cons]

private lemma zmod3_two_c_add_c (c : ZMod 3) : 2 * c + c = 0 := by
  revert c
  decide +kernel

private lemma zmod3_cut_p0 (wL wA wB c : ZMod 3) (hc : c ≠ 0) (hAB : wA + wB = 0) :
    wL + wA ≠ wL + (wB + (c + c)) ∨ wL + wB ≠ wL + (wA + (c + c)) := by
  revert wL wA wB c
  decide +kernel

private lemma zmod3_cut_p2 (wL wA wB c : ZMod 3) (hc : c ≠ 0) (hAB : wA + wB = 2 * c) :
    wL + wA ≠ wL + (wB + (c + c)) ∨ wL + wB ≠ wL + (wA + (c + c)) := by
  revert wL wA wB c
  decide +kernel

private lemma internal_hit_two_paths {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {S : Finset V}
    {v x y w₀ h : V} {c : ZMod 3}
    (hvS : v ∈ S) (hxS : x ∈ S) (hyS : y ∈ S)
    (hxy : x ≠ y) (hxv : x ≠ v) (hyv : y ≠ v)
    (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    (hhx : h ≠ x) (hhy : h ≠ y)
    {L : G.Walk w₀ h} (hL : L.IsPath) (hLS : ∀ z ∈ L.support, z ∈ S)
    (hv_notL : v ∉ L.support)
    {P : G.Walk x y} (hP : P.IsPath) (hPS : ∀ z ∈ P.support, z ∈ S)
    (hv_notP : v ∉ P.support) (hhP : h ∈ P.support)
    (hfirstP : ∀ z ∈ L.support, z ∈ P.support → z = h)
    (halg : ∀ wA wB : ZMod 3, wA + wB = edgePathWeight w P →
      edgePathWeight w L + wA ≠ edgePathWeight w L + (wB + (c + c)) ∨
      edgePathWeight w L + wB ≠ edgePathWeight w L + (wA + (c + c))) :
    HasTwoPathWeights G w S w₀ x ∨ HasTwoPathWeights G w S w₀ y := by
  obtain ⟨A, B, hA, hB, hAP, hBP, hinterAB, hwAB⟩ := split_path_at_mem (w := w) P hP hhP
  have hx_notB : x ∉ B.support := fun hm => hhx (hinterAB x A.start_mem_support hm).symm
  have hy_notA : y ∉ A.support := fun hm => hhy (hinterAB y hm B.end_mem_support).symm
  let Vyx : G.Walk y x := Walk.cons hvy.symm (Walk.cons hvx Walk.nil)
  let Vxy : G.Walk x y := Walk.cons hvx.symm (Walk.cons hvy Walk.nil)
  have hVyx : Vyx.IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨hvx.isPath_toWalk, ?_⟩
    simp [hyv, hxy.symm]
  have hVxy : Vxy.IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨hvy.isPath_toWalk, ?_⟩
    simp [hxv, hxy]
  have hBV : (B.append Vyx).IsPath := by
    refine isPath_append_of_inter hB hVyx (fun z hzB hzV => ?_)
    simp only [Vyx, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hzV
    rcases hzV with hzy | hzv | hzx
    · exact hzy
    · exact (hv_notP (hBP v (hzv ▸ hzB))).elim
    · exact (hx_notB (hzx ▸ hzB)).elim
  have hAV : (A.reverse.append Vxy).IsPath := by
    refine isPath_append_of_inter hA.reverse hVxy (fun z hzA hzV => ?_)
    rw [Walk.support_reverse, List.mem_reverse] at hzA
    simp only [Vxy, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hzV
    rcases hzV with hzx | hzv | hzy
    · exact hzx
    · exact (hv_notP (hAP v (hzv ▸ hzA))).elim
    · exact (hy_notA (hzy ▸ hzA)).elim
  let Q₁ : G.Walk w₀ x := L.append A.reverse
  let Q₂ : G.Walk w₀ x := L.append (B.append Vyx)
  let R₁ : G.Walk w₀ y := L.append B
  let R₂ : G.Walk w₀ y := L.append (A.reverse.append Vxy)
  have hQ₁ : Q₁.IsPath := isPath_append_of_inter hL hA.reverse (fun z hzL hzA => by
    rw [Walk.support_reverse, List.mem_reverse] at hzA
    exact hfirstP z hzL (hAP z hzA))
  have hQ₂ : Q₂.IsPath := isPath_append_of_inter hL hBV (fun z hzL hzBV => by
    rw [Walk.mem_support_append_iff] at hzBV
    rcases hzBV with hzB | hzV
    · exact hfirstP z hzL (hBP z hzB)
    · simp only [Vyx, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hzV
      rcases hzV with hzy | hzv | hzx
      · exact hzy.trans (hfirstP y (hzy ▸ hzL) P.end_mem_support)
      · exact (hv_notL (hzv ▸ hzL)).elim
      · exact (hhx (hfirstP x (hzx ▸ hzL) P.start_mem_support).symm).elim)
  have hR₁ : R₁.IsPath := isPath_append_of_inter hL hB
    (fun z hzL hzB => hfirstP z hzL (hBP z hzB))
  have hR₂ : R₂.IsPath := isPath_append_of_inter hL hAV (fun z hzL hzAV => by
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hzAV
    rcases hzAV with hzA | hzV
    · exact hfirstP z hzL (hAP z hzA)
    · simp only [Vxy, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hzV
      rcases hzV with hzx | hzv | hzy
      · exact hzx.trans (hfirstP x (hzx ▸ hzL) P.start_mem_support)
      · exact (hv_notL (hzv ▸ hzL)).elim
      · exact (hhy (hfirstP y (hzy ▸ hzL) P.end_mem_support).symm).elim)
  have hQ₁S : ∀ z ∈ Q₁.support, z ∈ S := by
    intro z hz
    simp only [Q₁, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    exact hz.elim (hLS z) (fun h => hPS z (hAP z h))
  have hQ₂S : ∀ z ∈ Q₂.support, z ∈ S := by
    intro z hz
    simp only [Q₂, Vyx, Walk.mem_support_append_iff, Walk.support_cons, Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hzL | hzB | rfl | rfl | rfl
    · exact hLS z hzL
    · exact hPS z (hBP z hzB)
    · exact hyS
    · exact hvS
    · exact hxS
  have hR₁S : ∀ z ∈ R₁.support, z ∈ S := by
    intro z hz
    simp only [R₁, Walk.mem_support_append_iff] at hz
    exact hz.elim (hLS z) (fun h => hPS z (hBP z h))
  have hR₂S : ∀ z ∈ R₂.support, z ∈ S := by
    intro z hz
    simp only [R₂, Vxy, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
      Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hzL | hzA | rfl | rfl | rfl
    · exact hLS z hzL
    · exact hPS z (hAP z hzA)
    · exact hxS
    · exact hvS
    · exact hyS
  have hsx : s(x, v) = s(v, x) := Sym2.eq_swap
  have hsy : s(y, v) = s(v, y) := Sym2.eq_swap
  rcases halg (edgePathWeight w A) (edgePathWeight w B) hwAB with hneQ | hneR
  · refine Or.inl ⟨Q₁, Q₂, hQ₁, hQ₂, hQ₁S, hQ₂S, ?_⟩
    simpa [Q₁, Q₂, Vyx, hsy, hwvx, hwvy] using hneQ
  · refine Or.inr ⟨R₁, R₂, hR₁, hR₂, hR₁S, hR₂S, ?_⟩
    simpa [R₁, R₂, Vxy, hsx, hwvx, hwvy] using hneR

private lemma cut_side1_hasTwoPathWeights {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U C : Finset V} {m₀ : V → ℕ}
    {v x y w₀ : V} {c : ZMod 3}
    (hvU : v ∈ U) (hCE : C = U.erase v) (hC_conn : IsConnSet G C)
    (hw₀C : w₀ ∈ C) (hxC : x ∈ C) (hyC : y ∈ C) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hmv : 1 ≤ m₀ v) (hmx : 1 ≤ m₀ x) (hmy : 1 ≤ m₀ y)
    (hc_ne : c ≠ 0) (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    {P₀ P₂ : G.Walk x y} (hP₀ : P₀.IsPath) (hP₂ : P₂.IsPath)
    (hP₀C : ∀ z ∈ P₀.support, z ∈ C) (hP₂C : ∀ z ∈ P₂.support, z ∈ C)
    (hwP₀ : edgePathWeight w P₀ = 0) (hwP₂ : edgePathWeight w P₂ = 2 * c) :
    ∃ t₁ ∈ compOf G (U.erase w₀) v,
      1 ≤ m₀ t₁ ∧ HasTwoPathWeights G w (insert w₀ (compOf G (U.erase w₀) v)) w₀ t₁ := by
  let C₁ := compOf G (U.erase w₀) v
  let S₁ := insert w₀ C₁
  have hv_notC : v ∉ C := fun h => (Finset.mem_erase.mp (hCE ▸ h)).1 rfl
  have hvw₀ : v ≠ w₀ := ((Finset.mem_erase.mp (hCE ▸ hw₀C)).1).symm
  have hvC₁ : v ∈ C₁ := self_mem_compOf (Finset.mem_erase.mpr ⟨hvw₀, hvU⟩)
  have hvS₁ : v ∈ S₁ := Finset.mem_insert_of_mem hvC₁
  have hxU : x ∈ U := Finset.mem_of_mem_erase (hCE ▸ hxC)
  have hyU : y ∈ U := Finset.mem_of_mem_erase (hCE ▸ hyC)
  have hxv : x ≠ v := (Finset.mem_erase.mp (hCE ▸ hxC)).1
  have hyv : y ≠ v := (Finset.mem_erase.mp (hCE ▸ hyC)).1
  have hxS₁ : x ∈ S₁ := by
    by_cases hxw : x = w₀
    · exact Finset.mem_insert.mpr (Or.inl hxw)
    · exact Finset.mem_insert_of_mem (adj_mem_compOf hvC₁ (Finset.mem_erase.mpr ⟨hxw, hxU⟩) hvx)
  have hyS₁ : y ∈ S₁ := by
    by_cases hyw : y = w₀
    · exact Finset.mem_insert.mpr (Or.inl hyw)
    · exact Finset.mem_insert_of_mem (adj_mem_compOf hvC₁ (Finset.mem_erase.mpr ⟨hyw, hyU⟩) hvy)
  have hP₀S₁ : ∀ z ∈ P₀.support, z ∈ S₁ := isPath_mem_insert_compOf hP₀
    (fun z hz => Finset.mem_of_mem_erase (hCE ▸ hP₀C z hz)) hxS₁ hyS₁
  have hP₂S₁ : ∀ z ∈ P₂.support, z ∈ S₁ := isPath_mem_insert_compOf hP₂
    (fun z hz => Finset.mem_of_mem_erase (hCE ▸ hP₂C z hz)) hxS₁ hyS₁
  obtain ⟨W₀, hW₀, hW₀C⟩ := hC_conn.2 w₀ hw₀C x hxC
  obtain ⟨h, L, hh, hL, hLC, _, hfirst⟩ :=
    exists_first_hit_path (p := fun z => z ∈ P₀.support ∨ z ∈ P₂.support) W₀ hW₀ hW₀C
      (Or.inl P₀.start_mem_support)
  have hhS₁ : h ∈ S₁ := hh.elim (hP₀S₁ h) (hP₂S₁ h)
  have hLS₁ : ∀ z ∈ L.support, z ∈ S₁ := isPath_mem_insert_compOf hL
    (fun z hz => Finset.mem_of_mem_erase (hCE ▸ hLC z hz)) (Finset.mem_insert_self w₀ C₁) hhS₁
  have hv_notL : v ∉ L.support := fun hm => hv_notC (hLC v hm)
  have hv_notP₀ : v ∉ P₀.support := fun hm => hv_notC (hP₀C v hm)
  have hv_notP₂ : v ∉ P₂.support := fun hm => hv_notC (hP₂C v hm)
  have hsx : s(x, v) = s(v, x) := Sym2.eq_swap
  have hsy : s(y, v) = s(v, y) := Sym2.eq_swap
  by_cases hhx : h = x
  · subst hhx
    refine ⟨v, hvC₁, hmv, L.concat hvx.symm, L.append (P₂.concat hvy.symm),
      hL.concat hv_notL hvx.symm, ?_, ?_, ?_, ?_⟩
    · refine isPath_append_of_inter hL (hP₂.concat hv_notP₂ hvy.symm) (fun z hzL hzP => ?_)
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hzP
      rcases hzP with hzP | rfl
      · exact hfirst z hzL (Or.inr hzP)
      · exact (hv_notL hzL).elim
    · intro z hz
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hzL | rfl
      · exact hLS₁ z hzL
      · exact hvS₁
    · intro z hz
      simp only [Walk.mem_support_append_iff, Walk.support_concat, List.mem_append,
        List.mem_singleton] at hz
      rcases hz with hzL | hzP | rfl
      · exact hLS₁ z hzL
      · exact hP₂S₁ z hzP
      · exact hvS₁
    · simp only [edgePathWeight_concat, edgePathWeight_append, hsx, hsy, hwvx, hwvy, hwP₂,
        zmod3_two_c_add_c, add_zero]
      intro heq
      exact hc_ne (add_left_cancel (heq.trans (add_zero _).symm))
  by_cases hhy : h = y
  · subst hhy
    refine ⟨v, hvC₁, hmv, L.concat hvy.symm, L.append (P₂.reverse.concat hvx.symm),
      hL.concat hv_notL hvy.symm, ?_, ?_, ?_, ?_⟩
    · have hv_notRev : v ∉ P₂.reverse.support := by simpa [Walk.support_reverse] using hv_notP₂
      refine isPath_append_of_inter hL (hP₂.reverse.concat hv_notRev hvx.symm) (fun z hzL hzP => ?_)
      simp only [Walk.support_concat, Walk.support_reverse, List.mem_append,
        List.mem_reverse, List.mem_singleton] at hzP
      rcases hzP with hzP | rfl
      · exact hfirst z hzL (Or.inr hzP)
      · exact (hv_notL hzL).elim
    · intro z hz
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hzL | rfl
      · exact hLS₁ z hzL
      · exact hvS₁
    · intro z hz
      simp only [Walk.mem_support_append_iff, Walk.support_concat, Walk.support_reverse,
        List.mem_append, List.mem_reverse, List.mem_singleton] at hz
      rcases hz with hzL | hzP | rfl
      · exact hLS₁ z hzL
      · exact hP₂S₁ z hzP
      · exact hvS₁
    · simp only [edgePathWeight_concat, edgePathWeight_append, edgePathWeight_reverse,
        hsx, hsy, hwvx, hwvy, hwP₂, zmod3_two_c_add_c, add_zero]
      intro heq
      exact hc_ne (add_left_cancel (heq.trans (add_zero _).symm))
  have hxw₀ : x ≠ w₀ := fun hxw => hhx ((hfirst w₀ L.start_mem_support
    (Or.inl (hxw ▸ P₀.start_mem_support))).symm.trans hxw.symm)
  have hyw₀ : y ≠ w₀ := fun hyw => hhy ((hfirst w₀ L.start_mem_support
    (Or.inl (hyw ▸ P₀.end_mem_support))).symm.trans hyw.symm)
  have hxC₁ : x ∈ C₁ := (Finset.mem_insert.mp hxS₁).resolve_left hxw₀
  have hyC₁ : y ∈ C₁ := (Finset.mem_insert.mp hyS₁).resolve_left hyw₀
  rcases hh with hhP₀ | hhP₂
  · rcases internal_hit_two_paths hvS₁ hxS₁ hyS₁ hxy hxv hyv hvx hvy hwvx hwvy hhx hhy
        hL hLS₁ hv_notL hP₀ hP₀S₁ hv_notP₀ hhP₀ (fun z hzL hzP => hfirst z hzL (Or.inl hzP))
        (fun wA wB hAB => zmod3_cut_p0 _ wA wB c hc_ne (hwP₀ ▸ hAB)) with h2x | h2y
    · exact ⟨x, hxC₁, hmx, h2x⟩
    · exact ⟨y, hyC₁, hmy, h2y⟩
  · rcases internal_hit_two_paths hvS₁ hxS₁ hyS₁ hxy hxv hyv hvx hvy hwvx hwvy hhx hhy
        hL hLS₁ hv_notL hP₂ hP₂S₁ hv_notP₂ hhP₂ (fun z hzL hzP => hfirst z hzL (Or.inr hzP))
        (fun wA wB hAB => zmod3_cut_p2 _ wA wB c hc_ne (hwP₂ ▸ hAB)) with h2x | h2y
    · exact ⟨x, hxC₁, hmx, h2x⟩
    · exact ⟨y, hyC₁, hmy, h2y⟩

/-! ## 3. Cut-Vertex Side-2 Lifts Across Arbitrary `w₀` -/

private lemma zmod3_triad_sum_zero (wP ea eb : ZMod 3)
    (h1 : wP = ea + eb) (h2 : ea = eb + wP) (h3 : eb = ea + wP) :
    wP + ea + eb = 0 := by
  revert wP ea eb
  decide +kernel

private lemma cut_side2_lift_ABC2C3 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {U C₁ C₂ : Finset V} {m₀ : V → ℕ} {v w₀ t₁ : V}
    (hno : NoZeroEdgeCycle G w)
    (hvU : v ∈ U) (hw₀U : w₀ ∈ U) (hvC₁ : v ∈ C₁)
    (hC₁ : C₁ ⊆ U.erase w₀) (hC₂ : C₂ ⊆ U.erase w₀) (hdisj : Disjoint C₁ C₂)
    (hC₂_conn : IsConnSet G C₂)
    (hvmax : ∀ u ∈ U, m₀ u ≤ m₀ v)
    (ht₁ : t₁ ∈ C₁) (hmt₁ : 1 ≤ m₀ t₁)
    (htwo₁ : HasTwoPathWeights G w (insert w₀ C₁) w₀ t₁)
    (h : ConfigA C₂ (fun u => if G.Adj w₀ u then m₀ u + 1 else m₀ u) ∨
      ConfigB C₂ (fun u => if G.Adj w₀ u then m₀ u + 1 else m₀ u) ∨
      ConfigC2 G w C₂ (fun u => if G.Adj w₀ u then m₀ u + 1 else m₀ u) ∨
      ConfigC3 G w C₂ (fun u => if G.Adj w₀ u then m₀ u + 1 else m₀ u)) :
    ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  have bridge : ∀ {u : V}, u ∈ C₂ → 1 ≤ m₀ u →
      HasTwoPathWeights G w (insert w₀ C₂) w₀ u → ConfigC3 G w U m₀ :=
    fun hu hmu h2 => cut_bridge_configC3 hC₁ hC₂ hdisj hw₀U ht₁ hu hmt₁ hmu htwo₁ h2
  rcases h with hA | hB | hC2 | hC3
  · rcases hA with ⟨a, haC₂, ha4⟩
    have haU : a ∈ U := Finset.mem_of_mem_erase (hC₂ haC₂)
    have hav : a ≠ v := fun heq => Finset.disjoint_left.mp hdisj hvC₁ (heq ▸ haC₂)
    by_cases hwa : G.Adj w₀ a
    · simp only [hwa, ↓reduceIte] at ha4
      exact Or.inr (Or.inl ⟨v, hvU, a, haU, hav.symm,
        le_trans (by omega) (hvmax a haU), by omega⟩)
    · simp only [hwa, ↓reduceIte] at ha4
      exact Or.inl ⟨a, haU, ha4⟩
  · rcases hB with ⟨a, haC₂, b, hbC₂, hab, hma, hmb⟩
    have haU : a ∈ U := Finset.mem_of_mem_erase (hC₂ haC₂)
    have hbU : b ∈ U := Finset.mem_of_mem_erase (hC₂ hbC₂)
    have hav : a ≠ v := fun heq => Finset.disjoint_left.mp hdisj hvC₁ (heq ▸ haC₂)
    have hbv : b ≠ v := fun heq => Finset.disjoint_left.mp hdisj hvC₁ (heq ▸ hbC₂)
    by_cases hwa : G.Adj w₀ a
    · by_cases hwb : G.Adj w₀ b
      · simp only [hwa, hwb, ↓reduceIte] at hma hmb
        obtain ⟨P, hP, hPC₂⟩ := hC₂_conn.2 a haC₂ b hbC₂
        have hw₀_notP : w₀ ∉ P.support := fun hm =>
          (Finset.mem_erase.mp (hC₂ (hPC₂ w₀ hm))).1 rfl
        have hPU : ∀ z ∈ P.support, z ∈ U := fun z hz =>
          Finset.mem_of_mem_erase (hC₂ (hPC₂ z hz))
        have haw₀ : a ≠ w₀ := (Finset.mem_erase.mp (hC₂ haC₂)).1
        have hbw₀ : b ≠ w₀ := (Finset.mem_erase.mp (hC₂ hbC₂)).1
        have hsa : s(a, w₀) = s(w₀, a) := Sym2.eq_swap
        have hsb : s(b, w₀) = s(w₀, b) := Sym2.eq_swap
        let P' : G.Walk a b := Walk.cons hwa.symm (Walk.cons hwb Walk.nil)
        have hP' : P'.IsPath := by
          rw [Walk.cons_isPath_iff]
          refine ⟨hwb.isPath_toWalk, ?_⟩
          simp [haw₀, hab]
        have hP'U : ∀ z ∈ P'.support, z ∈ U := by
          intro z hz
          simp only [P', Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact haU
          · exact hw₀U
          · exact hbU
        by_cases hne1 : edgePathWeight w P ≠ edgePathWeight w P'
        · exact Or.inr (Or.inr (Or.inl ⟨a, haU, b, hbU, hab, by omega, by omega,
            P, P', hP, hP', hPU, hP'U, hne1⟩))
        let Qa₁ : G.Walk w₀ a := Walk.cons hwa Walk.nil
        let Qa₂ : G.Walk w₀ a := Walk.cons hwb P.reverse
        have hw₀_notRev : w₀ ∉ P.reverse.support := by simpa [Walk.support_reverse] using hw₀_notP
        by_cases hne2 : edgePathWeight w Qa₁ ≠ edgePathWeight w Qa₂
        · refine Or.inr (Or.inr (Or.inr (bridge haC₂ (by omega) ⟨Qa₁, Qa₂,
            hwa.isPath_toWalk, (Walk.cons_isPath_iff hwb P.reverse).mpr ⟨hP.reverse, hw₀_notRev⟩,
            ?_, ?_, hne2⟩)))
          · intro z hz
            simp only [Qa₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
              h ▸ Finset.mem_insert_of_mem haC₂)
          · intro z hz
            simp only [Qa₂, Walk.support_cons, Walk.support_reverse, List.mem_cons,
              List.mem_reverse] at hz
            exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
              Finset.mem_insert_of_mem (hPC₂ z h))
        let Qb₁ : G.Walk w₀ b := Walk.cons hwb Walk.nil
        let Qb₂ : G.Walk w₀ b := Walk.cons hwa P
        by_cases hne3 : edgePathWeight w Qb₁ ≠ edgePathWeight w Qb₂
        · refine Or.inr (Or.inr (Or.inr (bridge hbC₂ (by omega) ⟨Qb₁, Qb₂,
            hwb.isPath_toWalk, (Walk.cons_isPath_iff hwa P).mpr ⟨hP, hw₀_notP⟩,
            ?_, ?_, hne3⟩)))
          · intro z hz
            simp only [Qb₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
              h ▸ Finset.mem_insert_of_mem hbC₂)
          · intro z hz
            simp only [Qb₂, Walk.support_cons, List.mem_cons] at hz
            exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
              Finset.mem_insert_of_mem (hPC₂ z h))
        rw [not_ne_iff] at hne1 hne2 hne3
        simp only [P', Qa₁, Qa₂, Qb₁, Qb₂, edgePathWeight_cons, edgePathWeight_nil,
          edgePathWeight_reverse, add_zero, hsa] at hne1 hne2 hne3
        let cyc : G.Walk w₀ w₀ := Walk.cons hwa (P.concat hwb.symm)
        have hcyc : cyc.IsCycle := cons_concat_isCycle hP hab hw₀_notP hwa hwb.symm
        have hsum : (cyc.edges.map w).sum = 0 := by
          rw [sum_edges_cons_concat, hsb]
          exact zmod3_triad_sum_zero _ _ _ hne1 hne2 hne3
        exact (hno w₀ cyc hcyc hsum).elim
      · simp only [hwb, ↓reduceIte] at hmb
        exact Or.inr (Or.inl ⟨v, hvU, b, hbU, hbv.symm, le_trans hmb (hvmax b hbU), hmb⟩)
    · simp only [hwa, ↓reduceIte] at hma
      exact Or.inr (Or.inl ⟨v, hvU, a, haU, hav.symm, le_trans hma (hvmax a haU), hma⟩)
  · rcases hC2 with ⟨a, haC₂, b, hbC₂, hab, hma, hmb, P₁, P₂, hP₁, hP₂, hP₁C, hP₂C, hneP⟩
    have haU : a ∈ U := Finset.mem_of_mem_erase (hC₂ haC₂)
    have hbU : b ∈ U := Finset.mem_of_mem_erase (hC₂ hbC₂)
    have hw₀_not1 : w₀ ∉ P₁.support := fun hm => (Finset.mem_erase.mp (hC₂ (hP₁C w₀ hm))).1 rfl
    have hw₀_not2 : w₀ ∉ P₂.support := fun hm => (Finset.mem_erase.mp (hC₂ (hP₂C w₀ hm))).1 rfl
    by_cases hwa : G.Adj w₀ a
    · have hmb1 : 1 ≤ m₀ b := by by_cases hwb : G.Adj w₀ b <;> simp [hwb] at hmb <;> omega
      refine Or.inr (Or.inr (Or.inr (bridge hbC₂ hmb1 ⟨Walk.cons hwa P₁, Walk.cons hwa P₂,
        (Walk.cons_isPath_iff hwa P₁).mpr ⟨hP₁, hw₀_not1⟩,
        (Walk.cons_isPath_iff hwa P₂).mpr ⟨hP₂, hw₀_not2⟩, ?_, ?_, ?_⟩)))
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
          Finset.mem_insert_of_mem (hP₁C z h))
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
          Finset.mem_insert_of_mem (hP₂C z h))
      · simp only [edgePathWeight_cons]
        exact fun h => hneP (add_left_cancel h)
    · by_cases hwb : G.Adj w₀ b
      · simp only [hwa, ↓reduceIte] at hma
        have hr1 : w₀ ∉ P₁.reverse.support := by simpa [Walk.support_reverse] using hw₀_not1
        have hr2 : w₀ ∉ P₂.reverse.support := by simpa [Walk.support_reverse] using hw₀_not2
        refine Or.inr (Or.inr (Or.inr (bridge haC₂ (by omega)
          ⟨Walk.cons hwb P₁.reverse, Walk.cons hwb P₂.reverse,
            (Walk.cons_isPath_iff hwb P₁.reverse).mpr ⟨hP₁.reverse, hr1⟩,
            (Walk.cons_isPath_iff hwb P₂.reverse).mpr ⟨hP₂.reverse, hr2⟩, ?_, ?_, ?_⟩)))
        · intro z hz
          simp only [Walk.support_cons, Walk.support_reverse, List.mem_cons, List.mem_reverse] at hz
          exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
            Finset.mem_insert_of_mem (hP₁C z h))
        · intro z hz
          simp only [Walk.support_cons, Walk.support_reverse, List.mem_cons, List.mem_reverse] at hz
          exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
            Finset.mem_insert_of_mem (hP₂C z h))
        · simp only [edgePathWeight_cons, edgePathWeight_reverse]
          exact fun h => hneP (add_left_cancel h)
      · simp only [hwa, hwb, ↓reduceIte] at hma hmb
        exact Or.inr (Or.inr (Or.inl ⟨a, haU, b, hbU, hab, hma, hmb, P₁, P₂, hP₁, hP₂,
          fun z hz => Finset.mem_of_mem_erase (hC₂ (hP₁C z hz)),
          fun z hz => Finset.mem_of_mem_erase (hC₂ (hP₂C z hz)), hneP⟩))
  · rcases hC3 with ⟨a, haC₂, b, hbC₂, hab, hma, hmb, hpaths⟩
    have haU : a ∈ U := Finset.mem_of_mem_erase (hC₂ haC₂)
    have hbU : b ∈ U := Finset.mem_of_mem_erase (hC₂ hbC₂)
    by_cases hwa : G.Adj w₀ a <;> by_cases hwb : G.Adj w₀ b
    · obtain ⟨P, hP, hPC, hwP⟩ := hpaths (-(w s(w₀, a) + w s(b, w₀)))
      have hw₀_notP : w₀ ∉ P.support := fun hm => (Finset.mem_erase.mp (hC₂ (hPC w₀ hm))).1 rfl
      let cyc : G.Walk w₀ w₀ := Walk.cons hwa (P.concat hwb.symm)
      have hcyc : cyc.IsCycle := cons_concat_isCycle hP hab hw₀_notP hwa hwb.symm
      have hsum : (cyc.edges.map w).sum = 0 := by
        rw [sum_edges_cons_concat, hwP, add_assoc, neg_add_cancel]
      exact (hno w₀ cyc hcyc hsum).elim
    · simp only [hwb, ↓reduceIte] at hmb
      obtain ⟨P₁, hP₁, hP₁C, hw1⟩ := hpaths 0
      obtain ⟨P₂, hP₂, hP₂C, hw2⟩ := hpaths 1
      have hn1 : w₀ ∉ P₁.support := fun hm => (Finset.mem_erase.mp (hC₂ (hP₁C w₀ hm))).1 rfl
      have hn2 : w₀ ∉ P₂.support := fun hm => (Finset.mem_erase.mp (hC₂ (hP₂C w₀ hm))).1 rfl
      refine Or.inr (Or.inr (Or.inr (bridge hbC₂ hmb ⟨Walk.cons hwa P₁, Walk.cons hwa P₂,
        (Walk.cons_isPath_iff hwa P₁).mpr ⟨hP₁, hn1⟩,
        (Walk.cons_isPath_iff hwa P₂).mpr ⟨hP₂, hn2⟩, ?_, ?_, ?_⟩)))
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
          Finset.mem_insert_of_mem (hP₁C z h))
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
          Finset.mem_insert_of_mem (hP₂C z h))
      · simp only [edgePathWeight_cons, hw1, hw2]
        intro heq
        exact zero_ne_one (add_left_cancel heq)
    · simp only [hwa, ↓reduceIte] at hma
      obtain ⟨P₁, hP₁, hP₁C, hw1⟩ := hpaths 0
      obtain ⟨P₂, hP₂, hP₂C, hw2⟩ := hpaths 1
      have hr1 : w₀ ∉ P₁.reverse.support := fun hm =>
        (Finset.mem_erase.mp (hC₂ (hP₁C w₀ (by simpa [Walk.support_reverse] using hm)))).1 rfl
      have hr2 : w₀ ∉ P₂.reverse.support := fun hm =>
        (Finset.mem_erase.mp (hC₂ (hP₂C w₀ (by simpa [Walk.support_reverse] using hm)))).1 rfl
      refine Or.inr (Or.inr (Or.inr (bridge haC₂ hma
        ⟨Walk.cons hwb P₁.reverse, Walk.cons hwb P₂.reverse,
          (Walk.cons_isPath_iff hwb P₁.reverse).mpr ⟨hP₁.reverse, hr1⟩,
          (Walk.cons_isPath_iff hwb P₂.reverse).mpr ⟨hP₂.reverse, hr2⟩, ?_, ?_, ?_⟩)))
      · intro z hz
        simp only [Walk.support_cons, Walk.support_reverse, List.mem_cons, List.mem_reverse] at hz
        exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
          Finset.mem_insert_of_mem (hP₁C z h))
      · intro z hz
        simp only [Walk.support_cons, Walk.support_reverse, List.mem_cons, List.mem_reverse] at hz
        exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
          Finset.mem_insert_of_mem (hP₂C z h))
      · simp only [edgePathWeight_cons, edgePathWeight_reverse, hw1, hw2]
        intro heq
        exact zero_ne_one (add_left_cancel heq)
    · simp only [hwa, hwb, ↓reduceIte] at hma hmb
      refine Or.inr (Or.inr (Or.inr ⟨a, haU, b, hbU, hab, hma, hmb, fun t => ?_⟩))
      obtain ⟨P, hP, hPC, hwP⟩ := hpaths t
      exact ⟨P, hP, fun z hz => Finset.mem_of_mem_erase (hC₂ (hPC z hz)), hwP⟩

/-! ## 4. Restricted Virtual-Edge Smoothing and Path/Cycle Lifting -/

private def restrictAddEdge {V : Type*} (G : SimpleGraph V) (S : Finset V) (p q : V)
    (hpq : p ≠ q) : SimpleGraph V where
  Adj a b := (a ∈ S ∧ b ∈ S ∧ G.Adj a b) ∨ (a = p ∧ b = q) ∨ (a = q ∧ b = p)
  symm := ⟨by
    intro a b h
    rcases h with ⟨ha, hb, hab⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hb, ha, hab.symm⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨by
    intro a h
    rcases h with ⟨_, _, haa⟩ | ⟨rfl, hab⟩ | ⟨hab, rfl⟩
    · exact G.loopless.irrefl a haa
    · exact hpq hab
    · exact hpq hab⟩

private instance instDecidableRelRestrictAddEdge {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (p q : V) (hpq : p ≠ q) :
    DecidableRel (restrictAddEdge G S p q hpq).Adj :=
  fun a b => inferInstanceAs
    (Decidable ((a ∈ S ∧ b ∈ S ∧ G.Adj a b) ∨ (a = p ∧ b = q) ∨ (a = q ∧ b = p)))

private def addEdgeWeight {V : Type*} [DecidableEq V] (w : Sym2 V → ZMod 3)
    (p q : V) (wpq : ZMod 3) (e : Sym2 V) : ZMod 3 :=
  if e = s(p, q) then wpq else w e

private lemma adj_mem_S_of_restrictAddEdge {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {p q : V} {hpq : p ≠ q} (hpS : p ∈ S) (hqS : q ∈ S) {a b : V}
    (h : (restrictAddEdge G S p q hpq).Adj a b) : a ∈ S ∧ b ∈ S := by
  rcases h with ⟨ha, hb, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ha, hb⟩
  · exact ⟨hpS, hqS⟩
  · exact ⟨hqS, hpS⟩

private lemma degIn_restrictAddEdge_other {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {p q u : V} (hpq : p ≠ q)
    (huS : u ∈ S) (hup : u ≠ p) (huq : u ≠ q) :
    degIn (restrictAddEdge G S p q hpq) S u = degIn G S u := by
  unfold degIn
  congr 1
  ext z
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hzS, ⟨_, _, hadj⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · exact ⟨hzS, hadj⟩
    · exact (hup h1).elim
    · exact (huq h1).elim
  · rintro ⟨hzS, hadj⟩
    exact ⟨hzS, Or.inl ⟨huS, hzS, hadj⟩⟩

private lemma degIn_restrictAddEdge_left {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {p q : V} (hpq : p ≠ q)
    (hpS : p ∈ S) (hqS : q ∈ S) (hnadj : ¬ G.Adj p q) :
    degIn (restrictAddEdge G S p q hpq) S p = degIn G S p + 1 := by
  have hfilt : S.filter ((restrictAddEdge G S p q hpq).Adj p) =
      insert q (S.filter (G.Adj p)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hzS, ⟨_, _, hadj⟩ | ⟨_, rfl⟩ | ⟨hqp, _⟩⟩
      · exact Or.inr ⟨hzS, hadj⟩
      · exact Or.inl rfl
      · exact (hpq hqp).elim
    · rintro (rfl | ⟨hzS, hadj⟩)
      · exact ⟨hqS, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨hzS, Or.inl ⟨hpS, hzS, hadj⟩⟩
  have hq_not : q ∉ S.filter (G.Adj p) := by
    rw [Finset.mem_filter]
    exact fun h => hnadj h.2
  unfold degIn
  rw [hfilt, Finset.card_insert_of_notMem hq_not]

private lemma degIn_restrictAddEdge_right {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {p q : V} (hpq : p ≠ q)
    (hpS : p ∈ S) (hqS : q ∈ S) (hnadj : ¬ G.Adj p q) :
    degIn (restrictAddEdge G S p q hpq) S q = degIn G S q + 1 := by
  have hfilt : S.filter ((restrictAddEdge G S p q hpq).Adj q) =
      insert p (S.filter (G.Adj q)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hzS, ⟨_, _, hadj⟩ | ⟨hqp, _⟩ | ⟨_, rfl⟩⟩
      · exact Or.inr ⟨hzS, hadj⟩
      · exact (hpq hqp.symm).elim
      · exact Or.inl rfl
    · rintro (rfl | ⟨hzS, hadj⟩)
      · exact ⟨hpS, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · exact ⟨hzS, Or.inl ⟨hqS, hzS, hadj⟩⟩
  have hp_not : p ∉ S.filter (G.Adj q) := by
    rw [Finset.mem_filter]
    exact fun h => hnadj h.2.symm
  unfold degIn
  rw [hfilt, Finset.card_insert_of_notMem hp_not]

private def virtualArc {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {p q : V} (hpq : p ≠ q) (R : G.Walk p q) (a c : V)
    (h : (a = p ∧ c = q) ∨ (a = q ∧ c = p)) : G.Walk a c :=
  if hap : a = p then
    have hcq : c = q := h.elim (fun h1 => h1.2) (fun h2 => (hpq (hap.symm.trans h2.1)).elim)
    hap ▸ hcq ▸ R
  else
    have haq : a = q := h.elim (fun h1 => (hap h1.1).elim) (fun h2 => h2.1)
    have hcp : c = p := h.elim (fun h1 => (hap h1.1).elim) (fun h2 => h2.2)
    haq ▸ hcp ▸ R.reverse

private lemma virtualArc_supp_weight {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {p q : V} (hpq : p ≠ q) (R : G.Walk p q) (w : Sym2 V → ZMod 3)
    {a c : V} (h : (a = p ∧ c = q) ∨ (a = q ∧ c = p)) :
    (∀ z, z ∈ (virtualArc hpq R a c h).support ↔ z ∈ R.support) ∧
    edgePathWeight w (virtualArc hpq R a c h) = edgePathWeight w R := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [virtualArc]
  · simp [virtualArc, hpq.symm, Walk.support_reverse]

private lemma virtualArc_isPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {p q : V} (hpq : p ≠ q) {R : G.Walk p q} (hR : R.IsPath)
    {a c : V} (h : (a = p ∧ c = q) ∨ (a = q ∧ c = p)) :
    (virtualArc hpq R a c h).IsPath := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [virtualArc] using hR
  · simpa [virtualArc, hpq.symm] using hR.reverse

private def liftRestrictWalk {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {p q : V} {hpq : p ≠ q} (R : G.Walk p q) :
    ∀ {a b : V}, (restrictAddEdge G S p q hpq).Walk a b → G.Walk a b
  | _, _, Walk.nil => Walk.nil
  | a, _, @Walk.cons _ _ _ c _ hadj W' =>
    if hG : G.Adj a c then
      Walk.cons hG (liftRestrictWalk R W')
    else
      have hor : (a = p ∧ c = q) ∨ (a = q ∧ c = p) := by
        rcases hadj with ⟨_, _, h⟩ | h1 | h2
        · exact (hG h).elim
        · exact Or.inl h1
        · exact Or.inr h2
      (virtualArc hpq R a c hor).append (liftRestrictWalk R W')

private lemma liftRestrictWalk_eq_of_notMem_edges {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {p q : V} {hpq : p ≠ q}
    (R : G.Walk p q) {a b : V} (W : (restrictAddEdge G S p q hpq).Walk a b)
    (hnot : s(p, q) ∉ W.edges) :
    (liftRestrictWalk R W).support = W.support ∧ (liftRestrictWalk R W).edges = W.edges := by
  induction W with
  | nil => simp [liftRestrictWalk]
  | @cons a c b hadj W' ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hG : G.Adj a c := by
      rcases hadj with ⟨_, _, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact (hnot.1 rfl).elim
      · exact (hnot.1 Sym2.eq_swap).elim
    obtain ⟨hs, he⟩ := ih hnot.2
    simp [liftRestrictWalk, hG, hs, he]

private lemma liftRestrictWalk_weight {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {p q : V} {hpq : p ≠ q}
    (hnadj : ¬ G.Adj p q) (R : G.Walk p q) (w : Sym2 V → ZMod 3)
    {a b : V} (W : (restrictAddEdge G S p q hpq).Walk a b) :
    edgePathWeight w (liftRestrictWalk R W) =
      edgePathWeight (addEdgeWeight w p q (edgePathWeight w R)) W := by
  induction W with
  | nil => rfl
  | @cons a c b hadj W' ih =>
    by_cases hG : G.Adj a c
    · have hne : s(a, c) ≠ s(p, q) := by
        rw [ne_eq, Sym2.eq_iff]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hnadj hG
        · exact hnadj hG.symm
      simp [liftRestrictWalk, hG, addEdgeWeight, hne, ih]
    · have hor : (a = p ∧ c = q) ∨ (a = q ∧ c = p) := by
        rcases hadj with ⟨_, _, h⟩ | h1 | h2
        · exact (hG h).elim
        · exact Or.inl h1
        · exact Or.inr h2
      have heq : s(a, c) = s(p, q) := by
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      simp [liftRestrictWalk, hG, addEdgeWeight, heq,
        (virtualArc_supp_weight hpq R w hor).2, ih]

private lemma mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V} {u v x y : V}
    {P : G.Walk u v} (hmem : s(x, y) ∈ P.edges) : x ∈ P.support ∧ y ∈ P.support := by
  induction P with
  | nil => simp at hmem
  | @cons a b v hadj P' ih =>
    simp only [Walk.edges_cons, List.mem_cons] at hmem
    simp only [Walk.support_cons, List.mem_cons]
    rcases hmem with heq | hmem'
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl rfl, Or.inr P'.start_mem_support⟩
      · exact ⟨Or.inr P'.start_mem_support, Or.inl rfl⟩
    · obtain ⟨hx, hy⟩ := ih hmem'
      exact ⟨Or.inr hx, Or.inr hy⟩

private lemma liftRestrictWalk_support_sub {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {p q : V} {hpq : p ≠ q}
    (hnadj : ¬ G.Adj p q) (R : G.Walk p q)
    {a b : V} (W : (restrictAddEdge G S p q hpq).Walk a b) (z : V)
    (hz : z ∈ (liftRestrictWalk R W).support) :
    z ∈ W.support ∨ (s(p, q) ∈ W.edges ∧ z ∈ R.support) := by
  induction W with
  | nil =>
    simp only [liftRestrictWalk, Walk.support_nil, List.mem_singleton] at hz
    exact Or.inl (by simp [hz])
  | @cons a c b hadj W' ih =>
    by_cases hG : G.Adj a c
    · simp only [liftRestrictWalk, hG, ↓reduceDIte, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact Or.inl (by simp)
      · rcases ih hz' with hW' | ⟨he, hR'⟩
        · exact Or.inl (by simp [hW'])
        · exact Or.inr ⟨by simp [he], hR'⟩
    · have hor : (a = p ∧ c = q) ∨ (a = q ∧ c = p) := by
        rcases hadj with ⟨_, _, h⟩ | h1 | h2
        · exact (hG h).elim
        · exact Or.inl h1
        · exact Or.inr h2
      have heq : s(p, q) = s(a, c) := by
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      simp only [liftRestrictWalk, hG, ↓reduceDIte, Walk.mem_support_append_iff] at hz
      rcases hz with hzV | hz'
      · exact Or.inr ⟨by simp [heq], (virtualArc_supp_weight hpq R (fun _ => 0) hor).1 z |>.mp hzV⟩
      · rcases ih hz' with hW' | ⟨he, hR'⟩
        · exact Or.inl (by simp [hW'])
        · exact Or.inr ⟨by simp [he], hR'⟩

private lemma walk_support_mem_S {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {p q : V} {hpq : p ≠ q} (hpS : p ∈ S) (hqS : q ∈ S)
    {a b : V} (haS : a ∈ S) (W : (restrictAddEdge G S p q hpq).Walk a b) :
    ∀ z ∈ W.support, z ∈ S := by
  induction W with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ haS
  | @cons a c b hadj W' ih =>
    have hcS : c ∈ S := (adj_mem_S_of_restrictAddEdge hpS hqS hadj).2
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun h => h ▸ haS) (ih hcS z)

private lemma liftRestrictWalk_isPath {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {p q : V} {hpq : p ≠ q}
    (hpS : p ∈ S) (hqS : q ∈ S) (hnadj : ¬ G.Adj p q)
    {R : G.Walk p q} (hR : R.IsPath) (hRS : ∀ z ∈ R.support, z ∈ S → z = p ∨ z = q)
    {a b : V} (haS : a ∈ S) {W : (restrictAddEdge G S p q hpq).Walk a b} (hW : W.IsPath) :
    (liftRestrictWalk R W).IsPath := by
  induction W with
  | nil => exact Walk.IsPath.nil
  | @cons a c b hadj W' ih =>
    have hcS : c ∈ S := (adj_mem_S_of_restrictAddEdge hpS hqS hadj).2
    obtain ⟨hW', ha_notW'⟩ := (Walk.cons_isPath_iff hadj W').mp hW
    have hW'G : (liftRestrictWalk R W').IsPath := ih hcS hW'
    by_cases hG : G.Adj a c
    · simp only [liftRestrictWalk, hG, ↓reduceDIte]
      rw [Walk.cons_isPath_iff]
      refine ⟨hW'G, fun ha_in => ?_⟩
      rcases liftRestrictWalk_support_sub hnadj R W' a ha_in with haW' | ⟨he, haR⟩
      · exact ha_notW' haW'
      · obtain ⟨hpW', hqW'⟩ := mem_support_of_mem_edges he
        rcases hRS a haR haS with rfl | rfl
        · exact ha_notW' hpW'
        · exact ha_notW' hqW'
    · have hor : (a = p ∧ c = q) ∨ (a = q ∧ c = p) := by
        rcases hadj with ⟨_, _, h⟩ | h1 | h2
        · exact (hG h).elim
        · exact Or.inl h1
        · exact Or.inr h2
      have hnot_e : s(p, q) ∉ W'.edges := fun he => by
        obtain ⟨hpW', hqW'⟩ := mem_support_of_mem_edges he
        rcases hor with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact ha_notW' hpW'
        · exact ha_notW' hqW'
      have hsupp_eq := (liftRestrictWalk_eq_of_notMem_edges R W' hnot_e).1
      simp only [liftRestrictWalk, hG, ↓reduceDIte]
      refine isPath_append_of_inter (virtualArc_isPath hpq hR hor) hW'G (fun z hzV hzW' => ?_)
      rw [hsupp_eq] at hzW'
      have hzR : z ∈ R.support := (virtualArc_supp_weight hpq R (fun _ => 0) hor).1 z |>.mp hzV
      have hzS : z ∈ S := walk_support_mem_S hpS hqS hcS W' z hzW'
      have hza : z ≠ a := fun h => ha_notW' (h ▸ hzW')
      rcases hRS z hzR hzS with rfl | rfl <;> rcases hor with ⟨hap, hcq⟩ | ⟨haq, hcp⟩
      · exact (hza hap.symm).elim
      · exact hcp.symm
      · exact hcq.symm
      · exact (hza haq.symm).elim

private lemma split_path_at_edge {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {w' : Sym2 V → ZMod 3} {v' u : V} (P : H.Walk v' u) (hP : P.IsPath)
    (e : Sym2 V) (he : e ∈ P.edges) :
    ∃ (a b : V) (_ : H.Adj a b) (A : H.Walk v' a) (B : H.Walk b u),
      s(a, b) = e ∧ A.IsPath ∧ B.IsPath ∧
      (∀ z ∈ A.support, z ∈ P.support) ∧ (∀ z ∈ B.support, z ∈ P.support) ∧
      (∀ z, z ∈ A.support → z ∈ B.support → False) ∧
      e ∉ A.edges ∧ e ∉ B.edges ∧
      edgePathWeight w' A + w' e + edgePathWeight w' B = edgePathWeight w' P := by
  induction P with
  | nil => simp at he
  | @cons v' c u hadj P' ih =>
    obtain ⟨hP', hv'_not⟩ := (Walk.cons_isPath_iff hadj P').mp hP
    by_cases hhead : s(v', c) = e
    · have he_notB : e ∉ P'.edges := fun hm => by
        rw [← hhead] at hm
        exact hv'_not (mem_support_of_mem_edges hm).1
      refine ⟨v', c, hadj, Walk.nil, P', hhead, Walk.IsPath.nil, hP',
        fun z hz => ?_, fun z hz => by simp [hz], ?_, by simp, he_notB, ?_⟩
      · simp only [Walk.support_nil, List.mem_singleton] at hz
        simp [hz]
      · intro z hzA hzB
        simp only [Walk.support_nil, List.mem_singleton] at hzA
        exact hv'_not (hzA ▸ hzB)
      · simp [← hhead]
    · simp only [Walk.edges_cons, List.mem_cons] at he
      obtain ⟨a, b, hab, A', B, hsab, hA', hB, hA'P, hBP, hdisj, heA', heB, hw⟩ :=
        ih hP' (he.resolve_left (Ne.symm hhead))
      have hv'_notA : v' ∉ A'.support := fun hm => hv'_not (hA'P v' hm)
      refine ⟨a, b, hab, Walk.cons hadj A', B, hsab,
        (Walk.cons_isPath_iff hadj A').mpr ⟨hA', hv'_notA⟩, hB, ?_, ?_, ?_, ?_, heB, ?_⟩
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz ⊢
        exact hz.imp id (hA'P z)
      · intro z hz
        simp [hBP z hz]
      · intro z hzA hzB
        simp only [Walk.support_cons, List.mem_cons] at hzA
        exact hzA.elim (fun h => hv'_not (h ▸ hBP z hzB)) (fun h => hdisj z h hzB)
      · simp only [Walk.edges_cons, List.mem_cons, not_or]
        exact ⟨Ne.symm hhead, heA'⟩
      · calc edgePathWeight w' (Walk.cons hadj A') + w' e + edgePathWeight w' B
            = w' s(v', c) + (edgePathWeight w' A' + w' e + edgePathWeight w' B) := by
                rw [edgePathWeight_cons]; ac_rfl
          _ = edgePathWeight w' (Walk.cons hadj P') := by rw [hw, edgePathWeight_cons]

private lemma close_virtual_arc_contradiction {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {S : Finset V} {p q a b : V} (hpq : p ≠ q)
    (hno : NoZeroEdgeCycle G w) (hnadj : ¬ G.Adj p q)
    {R : G.Walk p q} (hR : R.IsPath) (hRS : ∀ z ∈ R.support, z ∈ S → z = p ∨ z = q)
    (hor : (a = p ∧ b = q) ∨ (a = q ∧ b = p))
    {Q : G.Walk a b} (hQ : Q.IsPath) (hQS : ∀ z ∈ Q.support, z ∈ S)
    (hsum0 : edgePathWeight w Q + edgePathWeight w R = 0) : False := by
  let V_ab := virtualArc hpq R a b hor
  have hV : V_ab.IsPath := virtualArc_isPath hpq hR hor
  obtain ⟨hVsupp, hVw⟩ := virtualArc_supp_weight hpq R w hor
  have hab : a ≠ b := by
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpq
    · exact hpq.symm
  have hdisj : ∀ z, z ∈ Q.support → z ∈ V_ab.support → z = a ∨ z = b := by
    intro z hzQ hzV
    rcases hRS z ((hVsupp z).mp hzV) (hQS z hzQ) with rfl | rfl <;>
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hne_edges : Q.edges ≠ V_ab.edges := by
    intro heq
    cases R with
    | nil => exact hpq rfl
    | @cons _ w₁ _ hadj_pw R' =>
      have hmemV : s(p, w₁) ∈ V_ab.edges := by
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [V_ab, virtualArc]
        · simp [V_ab, virtualArc, hpq.symm, Walk.edges_reverse]
      rw [← heq] at hmemV
      have hw₁S : w₁ ∈ S := hQS w₁ (mem_support_of_mem_edges hmemV).2
      have hw₁R : w₁ ∈ (Walk.cons hadj_pw R').support := by simp
      rcases hRS w₁ hw₁R hw₁S with hwp | hwq
      · exact G.ne_of_adj hadj_pw hwp.symm
      · exact hnadj (hwq ▸ hadj_pw)
  obtain ⟨hcyc, hcyc_sum⟩ := two_disjoint_paths_isCycle_and_weight hQ hV hab hdisj hne_edges w
  apply hno a (Q.append V_ab.reverse) hcyc
  rw [hcyc_sum]
  change edgePathWeight w Q + edgePathWeight w V_ab = 0
  rw [hVw, hsum0]

private lemma noZeroEdgeCycle_restrictAddEdge {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {S : Finset V} {p q : V} (hpq : p ≠ q)
    (hno : NoZeroEdgeCycle G w) (hpS : p ∈ S) (hqS : q ∈ S) (hnadj : ¬ G.Adj p q)
    {R : G.Walk p q} (hR : R.IsPath) (hRS : ∀ z ∈ R.support, z ∈ S → z = p ∨ z = q) :
    NoZeroEdgeCycle (restrictAddEdge G S p q hpq) (addEdgeWeight w p q (edgePathWeight w R)) := by
  let G' := restrictAddEdge G S p q hpq
  let w' := addEdgeWeight w p q (edgePathWeight w R)
  intro u cyc hcyc hsum
  cases cyc with
  | nil => exact hcyc.ne_nil rfl
  | @cons _ v' _ hadj₀ P =>
    have huS : u ∈ S := (adj_mem_S_of_restrictAddEdge hpS hqS hadj₀).1
    have hv'S : v' ∈ S := (adj_mem_S_of_restrictAddEdge hpS hqS hadj₀).2
    obtain ⟨hP, hnot₀⟩ := (Walk.cons_isCycle_iff P hadj₀).mp hcyc
    by_cases hmem : s(p, q) ∈ (Walk.cons hadj₀ P).edges
    · by_cases hhead : s(u, v') = s(p, q)
      · have hnotP : s(p, q) ∉ P.edges := hhead ▸ hnot₀
        obtain ⟨hPsupp, _⟩ := liftRestrictWalk_eq_of_notMem_edges R P hnotP
        have hPG : (liftRestrictWalk R P).IsPath :=
          liftRestrictWalk_isPath hpS hqS hnadj hR hRS hv'S hP
        have hPGS : ∀ z ∈ (liftRestrictWalk R P).reverse.support, z ∈ S := by
          intro z hz
          rw [Walk.support_reverse, List.mem_reverse, hPsupp] at hz
          exact walk_support_mem_S hpS hqS hv'S P z hz
        have hor : (u = p ∧ v' = q) ∨ (u = q ∧ v' = p) := by
          simpa [Sym2.eq_iff] using hhead
        have hsum' : edgePathWeight w (liftRestrictWalk R P).reverse + edgePathWeight w R = 0 := by
          rw [edgePathWeight_reverse, liftRestrictWalk_weight hnadj R w P]
          have hw0 : w' s(u, v') = edgePathWeight w R := by simp [w', addEdgeWeight, hhead]
          simp only [Walk.edges_cons, List.map_cons, List.sum_cons] at hsum
          change w' s(u, v') + edgePathWeight w' P = 0 at hsum
          rw [hw0, add_comm] at hsum
          exact hsum
        exact close_virtual_arc_contradiction hpq hno hnadj hR hRS hor hPG.reverse hPGS hsum'
      · simp only [Walk.edges_cons, List.mem_cons] at hmem
        have hmemP : s(p, q) ∈ P.edges := hmem.resolve_left (Ne.symm hhead)
        obtain ⟨a, b, hab, A, B, hsab, hA, hB, _, _, hdisjAB, heA, heB, hwAB⟩ :=
          split_path_at_edge (w' := w') P hP s(p, q) hmemP
        have hu_notA : u ∉ A.support := fun hm => hdisjAB u hm B.end_mem_support
        have hconsA : (Walk.cons hadj₀ A).IsPath :=
          (Walk.cons_isPath_iff hadj₀ A).mpr ⟨hA, hu_notA⟩
        have hM' : (B.append (Walk.cons hadj₀ A)).IsPath := by
          refine isPath_append_of_inter hB hconsA (fun z hzB hzCA => ?_)
          simp only [Walk.support_cons, List.mem_cons] at hzCA
          exact hzCA.elim id (fun hzA => (hdisjAB z hzA hzB).elim)
        have hnotM' : s(p, q) ∉ (B.append (Walk.cons hadj₀ A)).edges := by
          simp only [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons, not_or]
          exact ⟨heB, Ne.symm hhead, heA⟩
        have hbS : b ∈ S := (adj_mem_S_of_restrictAddEdge hpS hqS hab).2
        let MG := liftRestrictWalk R (B.append (Walk.cons hadj₀ A))
        have hMG : MG.IsPath := liftRestrictWalk_isPath hpS hqS hnadj hR hRS hbS hM'
        obtain ⟨hMGsupp, _⟩ := liftRestrictWalk_eq_of_notMem_edges R _ hnotM'
        have hMGS : ∀ z ∈ MG.reverse.support, z ∈ S := by
          intro z hz
          rw [Walk.support_reverse, List.mem_reverse, hMGsupp] at hz
          exact walk_support_mem_S hpS hqS hbS _ z hz
        have hor : (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by simpa [Sym2.eq_iff] using hsab
        have hsum' : edgePathWeight w MG.reverse + edgePathWeight w R = 0 := by
          rw [edgePathWeight_reverse, liftRestrictWalk_weight hnadj R w _]
          simp only [Walk.edges_cons, List.map_cons, List.sum_cons] at hsum
          change w' s(u, v') + edgePathWeight w' P = 0 at hsum
          rw [← hwAB] at hsum
          have hwpq : w' s(p, q) = edgePathWeight w R := by simp [w', addEdgeWeight]
          rw [hwpq] at hsum
          simp only [edgePathWeight_append, edgePathWeight_cons]
          calc edgePathWeight w' B + (w' s(u, v') + edgePathWeight w' A) + edgePathWeight w R
              = w' s(u, v') + (edgePathWeight w' A + edgePathWeight w R + edgePathWeight w' B) := by
                  ac_rfl
            _ = 0 := hsum
        exact close_virtual_arc_contradiction hpq hno hnadj hR hRS hor hMG.reverse hMGS hsum'
    · simp only [Walk.edges_cons, List.mem_cons, not_or] at hmem
      have hG₀ : G.Adj u v' := by
        rcases hadj₀ with ⟨_, _, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact (hmem.1 rfl).elim
        · exact (hmem.1 Sym2.eq_swap).elim
      obtain ⟨hPsupp, hPedges⟩ := liftRestrictWalk_eq_of_notMem_edges R P hmem.2
      have hPG : (liftRestrictWalk R P).IsPath :=
        liftRestrictWalk_isPath hpS hqS hnadj hR hRS hv'S hP
      have hcycG : (Walk.cons hG₀ (liftRestrictWalk R P)).IsCycle := by
        rw [Walk.cons_isCycle_iff]
        exact ⟨hPG, hPedges ▸ hnot₀⟩
      apply hno u (Walk.cons hG₀ (liftRestrictWalk R P)) hcycG
      have hw0 : w s(u, v') = w' s(u, v') := by simp [w', addEdgeWeight, Ne.symm hmem.1]
      have hwP : ((liftRestrictWalk R P).edges.map w).sum = edgePathWeight w' P := by
        change edgePathWeight w (liftRestrictWalk R P) = edgePathWeight w' P
        exact liftRestrictWalk_weight hnadj R w P
      simp only [Walk.edges_cons, List.map_cons, List.sum_cons] at hsum ⊢
      rw [hw0, hwP]
      exact hsum

/-! ## 5. Cut-Vertex Side-2 `CorePred + PendantDecomp` Discharge -/

private lemma tailPath_from_root {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C Vc : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hd : PendantDecomp G C Vc r L p) :
    ∃ T : G.Walk r (p ⟨L, Nat.lt_succ_self L⟩), T.IsPath ∧
      (∀ z ∈ T.support, z ∈ C) ∧ ∀ z ∈ T.support, z ∈ Vc → z = r := by
  have hex : ∃ T : G.Walk (p 0) (p ⟨L, Nat.lt_succ_self L⟩), T.IsPath ∧
      (∀ z ∈ T.support, z ∈ C) ∧ ∀ z ∈ T.support, z ∈ Vc → z = p 0 := by
    let idxL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
    let T := tailPath hd 0 idxL (Nat.zero_le L)
    refine ⟨T, tailPath_isPath hd 0 idxL (Nat.zero_le L), ?_, ?_⟩
    · intro z hz
      obtain ⟨k, _, rfl⟩ := (mem_tailPath_support hd 0 idxL (Nat.zero_le L) z).mp hz
      rw [hd.2.2.2.2.1]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    · intro z hz hzVc
      obtain ⟨k, _, rfl⟩ := (mem_tailPath_support hd 0 idxL (Nat.zero_le L) z).mp hz
      by_cases hk0 : k.val = 0
      · exact congrArg p (Fin.ext hk0)
      · exact (hd.2.2.2.1 k hk0 hzVc).elim
  exact hd.2.2.1 ▸ hex

private lemma cut_side2_lift_pendant_pos {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {U C₁ C₂ Vc : Finset V} {m₀ : V → ℕ} {w₀ t₁ r x₁ : V}
    {L : ℕ} {p : Fin (L + 1) → V}
    (hw₀U : w₀ ∈ U) (hC₁ : C₁ ⊆ U.erase w₀) (hC₂ : C₂ ⊆ U.erase w₀)
    (hdisj : Disjoint C₁ C₂)
    (hno_cross : ∀ a ∈ C₂, ∀ b ∈ (U.erase w₀) \ C₂, ¬ G.Adj a b)
    (ht₁ : t₁ ∈ C₁) (hmt₁ : 1 ≤ m₀ t₁)
    (htwo₁ : HasTwoPathWeights G w (insert w₀ C₁) w₀ t₁)
    (hd2 : ∀ u ∈ C₂, 2 ≤ degIn G U u)
    (hm₀_eq : ∀ u ∈ C₂, m₀ u = 4 - degIn G U u)
    (hL : 1 ≤ L) (hd : PendantDecomp G C₂ Vc r L p)
    (hx₁ : x₁ ∈ Vc) (hx₁r : x₁ ≠ r) (hx₁_deg : degIn G Vc x₁ ≤ 3)
    (htwo_core : HasTwoPathWeights G w Vc r x₁) :
    ConfigC3 G w U m₀ := by
  let idxL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
  let leaf := p idxL
  obtain ⟨hleafC₂, _, hleaf_deg⟩ := degIn_leaf_eq_one hL hd
  change degIn G C₂ leaf = 1 at hleaf_deg
  have hdeg_iso := degIn_eq_of_isolated_in_erase G hw₀U hC₂ hno_cross (fun _ => 0)
  have hleaf_eq := hdeg_iso leaf hleafC₂
  have hleaf_d2 := hd2 leaf hleafC₂
  have hadj_leaf : G.Adj w₀ leaf := by
    by_contra hnadj
    simp only [hleaf_deg, hnadj, ↓reduceIte, add_zero] at hleaf_eq
    omega
  have hleaf_degU : degIn G U leaf = 2 := by
    simp only [hleaf_deg, hadj_leaf, ↓reduceIte, zero_add, add_zero] at hleaf_eq
    omega
  have hm_leaf : 1 ≤ m₀ leaf := by
    have hm := hm₀_eq leaf hleafC₂
    omega
  have hw₀_notC₂ : w₀ ∉ C₂ := fun hm => (Finset.mem_erase.mp (hC₂ hm)).1 rfl
  have hVc_sub : Vc ⊆ C₂ := fun z hz => hd.2.2.2.2.1 ▸ Finset.mem_union_left _ hz
  have hx₁C₂ : x₁ ∈ C₂ := hVc_sub hx₁
  by_cases hmx₁ : 1 ≤ m₀ x₁
  · exact cut_bridge_configC3 hC₁ hC₂ hdisj hw₀U ht₁ hx₁C₂ hmt₁ hmx₁ htwo₁
      (pendant_only_adj_leaf_two_paths hd hw₀_notC₂ hadj_leaf hx₁ hx₁r htwo_core)
  · have hx₁_degC₂ : degIn G C₂ x₁ = degIn G Vc x₁ := degIn_core_nonroot hd hx₁ hx₁r
    have hx₁_eq := hdeg_iso x₁ hx₁C₂
    have hm_x₁_eq := hm₀_eq x₁ hx₁C₂
    have hadj_x₁ : G.Adj w₀ x₁ := by
      by_contra hnadj
      simp only [hnadj, ↓reduceIte, add_zero] at hx₁_eq
      omega
    obtain ⟨T, hT, hTC₂, hTVc⟩ := tailPath_from_root hd
    rcases htwo_core with ⟨R₁, R₂, hR₁, hR₂, hR₁Vc, hR₂Vc, hneR⟩
    have build : ∀ (R : G.Walk r x₁), R.IsPath → (∀ z ∈ R.support, z ∈ Vc) →
        (Walk.cons hadj_x₁ (R.reverse.append T)).IsPath ∧
        (∀ z ∈ (Walk.cons hadj_x₁ (R.reverse.append T)).support, z ∈ insert w₀ C₂) := by
      intro R hR hRVc
      have hRT : (R.reverse.append T).IsPath := isPath_append_of_inter hR.reverse hT
        (fun z hzR hzT => by
          rw [Walk.support_reverse, List.mem_reverse] at hzR
          exact hTVc z hzT (hRVc z hzR))
      have hRTC₂ : ∀ z ∈ (R.reverse.append T).support, z ∈ C₂ := by
        intro z hz
        rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
        exact hz.elim (fun h => hVc_sub (hRVc z h)) (hTC₂ z)
      have hw₀_not : w₀ ∉ (R.reverse.append T).support := fun hm => hw₀_notC₂ (hRTC₂ w₀ hm)
      refine ⟨(Walk.cons_isPath_iff hadj_x₁ _).mpr ⟨hRT, hw₀_not⟩, fun z hz => ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at hz
      exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _)
        (fun h => Finset.mem_insert_of_mem (hRTC₂ z h))
    obtain ⟨hQ₁, hQ₁S⟩ := build R₁ hR₁ hR₁Vc
    obtain ⟨hQ₂, hQ₂S⟩ := build R₂ hR₂ hR₂Vc
    refine cut_bridge_configC3 hC₁ hC₂ hdisj hw₀U ht₁ hleafC₂ hmt₁ hm_leaf htwo₁
      ⟨Walk.cons hadj_x₁ (R₁.reverse.append T), Walk.cons hadj_x₁ (R₂.reverse.append T),
        hQ₁, hQ₂, hQ₁S, hQ₂S, ?_⟩
    simp only [edgePathWeight_cons, edgePathWeight_append, edgePathWeight_reverse]
    exact fun heq => hneR (add_right_cancel (add_left_cancel heq))

private lemma pendantDecomp_zero_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C Vc : Finset V} {r : V} {p : Fin (0 + 1) → V}
    (hd : PendantDecomp G C Vc r 0 p) : C = Vc := by
  rw [hd.2.2.2.2.1, Finset.union_eq_left]
  intro z hz
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
  have hi0 : i = 0 := Fin.ext (by omega)
  rw [hi0, hd.2.2.1]
  exact hd.1

private lemma cut_side2_lift_pendant_zero {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {U C₁ C₂ : Finset V} {m₀ : V → ℕ} {v w₀ t₁ r : V}
    (hno : NoZeroEdgeCycle G w) (hvU : v ∈ U) (hw₀U : w₀ ∈ U) (hvC₁ : v ∈ C₁)
    (hC₁ : C₁ ⊆ U.erase w₀) (hC₂ : C₂ ⊆ U.erase w₀) (hdisj : Disjoint C₁ C₂)
    (hno_cross : ∀ a ∈ C₂, ∀ b ∈ (U.erase w₀) \ C₂, ¬ G.Adj a b)
    (hu₀ : ∃ u₂ ∈ C₂, G.Adj w₀ u₂)
    (hvmax : ∀ u ∈ U, m₀ u ≤ m₀ v)
    (hdegU : ∀ u ∈ U, 4 ≤ degIn G U u + m₀ u)
    (ht₁ : t₁ ∈ C₁) (hmt₁ : 1 ≤ m₀ t₁)
    (htwo₁ : HasTwoPathWeights G w (insert w₀ C₁) w₀ t₁)
    (hcore : EscapingCore G w C₂ r) :
    ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  let U' := insert w₀ C₂
  let mc : V → ℕ := fun u => if u = w₀ then m₀ v else m₀ u
  have hw₀_notC₂ : w₀ ∉ C₂ := fun hm => (Finset.mem_erase.mp (hC₂ hm)).1 rfl
  have hU'_sub : U' ⊆ U := Finset.insert_subset_iff.mpr
    ⟨hw₀U, fun u hu => Finset.mem_of_mem_erase (hC₂ hu)⟩
  have hC₂_sub' : C₂ ⊆ U'.erase w₀ := by
    rw [Finset.erase_insert hw₀_notC₂]
  have hw₀max : ∀ u ∈ U', mc u ≤ mc w₀ := by
    intro u hu
    by_cases huw : u = w₀
    · simp [mc, huw]
    · simp only [mc, huw, ↓reduceIte]
      exact hvmax u (hU'_sub hu)
  have hdeg' : ∀ u ∈ C₂, 4 ≤ degIn G C₂ u + (if G.Adj w₀ u then mc u + 1 else mc u) := by
    intro u hu
    have huw : u ≠ w₀ := fun h => hw₀_notC₂ (h ▸ hu)
    simp only [mc, huw, ↓reduceIte]
    rw [degIn_eq_of_isolated_in_erase G hw₀U hC₂ hno_cross m₀ u hu]
    exact hdegU u (Finset.mem_of_mem_erase (hC₂ hu))
  have bridge : ∀ {u : V}, u ∈ C₂ → 1 ≤ m₀ u →
      HasTwoPathWeights G w U' w₀ u → ConfigC3 G w U m₀ :=
    fun hu hmu h2 => cut_bridge_configC3 hC₁ hC₂ hdisj hw₀U ht₁ hu hmt₁ hmu htwo₁ h2
  rcases escapingCore_L0_two_paths_or_close hcore (Finset.mem_insert_self w₀ C₂) hC₂_sub'
      hu₀ hno hw₀max hdeg' with hB | hC2 | hC3 | ⟨x₁, hx₁C₂, hmx₁, htwo₂⟩
  · rcases hB with ⟨a, haU', b, hbU', hab, hma, hmb⟩
    by_cases haw : a = w₀
    · have hbw : b ≠ w₀ := fun h => hab (haw.trans h.symm)
      have hbC₂ : b ∈ C₂ := (Finset.mem_insert.mp hbU').resolve_left hbw
      have hbv : b ≠ v := fun h => Finset.disjoint_left.mp hdisj hvC₁ (h ▸ hbC₂)
      simp only [mc, hbw, ↓reduceIte] at hmb
      exact Or.inl ⟨v, hvU, b, hU'_sub hbU', hbv.symm,
        le_trans hmb (hvmax b (hU'_sub hbU')), hmb⟩
    · have haC₂ : a ∈ C₂ := (Finset.mem_insert.mp haU').resolve_left haw
      have hav : a ≠ v := fun h => Finset.disjoint_left.mp hdisj hvC₁ (h ▸ haC₂)
      simp only [mc, haw, ↓reduceIte] at hma
      exact Or.inl ⟨v, hvU, a, hU'_sub haU', hav.symm,
        le_trans hma (hvmax a (hU'_sub haU')), hma⟩
  · rcases hC2 with ⟨a, haU', b, hbU', hab, hma, hmb, P₁, P₂, hP₁, hP₂, hP₁S, hP₂S, hneP⟩
    by_cases haw : a = w₀
    · subst haw
      have hbC₂ : b ∈ C₂ := (Finset.mem_insert.mp hbU').resolve_left hab.symm
      simp only [mc, hab.symm, ↓reduceIte] at hmb
      exact Or.inr (Or.inr (bridge hbC₂ (by omega) ⟨P₁, P₂, hP₁, hP₂, hP₁S, hP₂S, hneP⟩))
    · by_cases hbw : b = w₀
      · subst hbw
        have haC₂ : a ∈ C₂ := (Finset.mem_insert.mp haU').resolve_left haw
        simp only [mc, haw, ↓reduceIte] at hma
        refine Or.inr (Or.inr (bridge haC₂ (by omega) ⟨P₁.reverse, P₂.reverse,
          hP₁.reverse, hP₂.reverse, ?_, ?_, by simpa [edgePathWeight_reverse] using hneP⟩))
        · intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz; exact hP₁S z hz
        · intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz; exact hP₂S z hz
      · simp only [mc, haw, hbw, ↓reduceIte] at hma hmb
        exact Or.inr (Or.inl ⟨a, hU'_sub haU', b, hU'_sub hbU', hab, hma, hmb,
          P₁, P₂, hP₁, hP₂, fun z hz => hU'_sub (hP₁S z hz),
          fun z hz => hU'_sub (hP₂S z hz), hneP⟩)
  · rcases hC3 with ⟨a, haU', b, hbU', hab, hma, hmb, hpaths⟩
    by_cases haw : a = w₀
    · subst haw
      have hbC₂ : b ∈ C₂ := (Finset.mem_insert.mp hbU').resolve_left hab.symm
      simp only [mc, hab.symm, ↓reduceIte] at hmb
      obtain ⟨P₁, hP₁, hP₁S, hw1⟩ := hpaths 0
      obtain ⟨P₂, hP₂, hP₂S, hw2⟩ := hpaths 1
      exact Or.inr (Or.inr (bridge hbC₂ hmb ⟨P₁, P₂, hP₁, hP₂, hP₁S, hP₂S,
        by rw [hw1, hw2]; exact zero_ne_one⟩))
    · by_cases hbw : b = w₀
      · subst hbw
        have haC₂ : a ∈ C₂ := (Finset.mem_insert.mp haU').resolve_left haw
        simp only [mc, haw, ↓reduceIte] at hma
        obtain ⟨P₁, hP₁, hP₁S, hw1⟩ := hpaths 0
        obtain ⟨P₂, hP₂, hP₂S, hw2⟩ := hpaths 1
        refine Or.inr (Or.inr (bridge haC₂ hma ⟨P₁.reverse, P₂.reverse,
          hP₁.reverse, hP₂.reverse, ?_, ?_, ?_⟩))
        · intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz; exact hP₁S z hz
        · intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz; exact hP₂S z hz
        · rw [edgePathWeight_reverse, edgePathWeight_reverse, hw1, hw2]
          exact zero_ne_one
      · simp only [mc, haw, hbw, ↓reduceIte] at hma hmb
        refine Or.inr (Or.inr ⟨a, hU'_sub haU', b, hU'_sub hbU', hab, hma, hmb, fun t => ?_⟩)
        obtain ⟨P, hP, hPS, hwP⟩ := hpaths t
        exact ⟨P, hP, fun z hz => hU'_sub (hPS z hz), hwP⟩
  · have hx₁w : x₁ ≠ w₀ := fun h => hw₀_notC₂ (h ▸ hx₁C₂)
    simp only [mc, hx₁w, ↓reduceIte] at hmx₁
    exact Or.inr (Or.inr (bridge hx₁C₂ hmx₁ htwo₂))

private lemma exists_adj_cut_outside {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U C₁ : Finset V} {w₀ a b : V}
    (hno_cross : ∀ x ∈ C₁, ∀ y ∈ (U.erase w₀) \ C₁, ¬ G.Adj x y)
    (W : G.Walk a b) (hWU : ∀ z ∈ W.support, z ∈ U)
    (ha : a ∈ (U.erase w₀) \ C₁) (hb : b ∈ C₁) :
    ∃ u₂ ∈ (U.erase w₀) \ C₁, G.Adj w₀ u₂ := by
  induction W with
  | nil => exact ((Finset.mem_sdiff.mp ha).2 hb).elim
  | @cons a a' b hadj W' ih =>
    by_cases ha'w : a' = w₀
    · exact ⟨a, ha, ha'w ▸ hadj.symm⟩
    · have ha'E : a' ∈ U.erase w₀ := Finset.mem_erase.mpr ⟨ha'w, hWU a' (by simp)⟩
      have ha'not : a' ∉ C₁ := fun hc => hno_cross a' hc a ha hadj.symm
      exact ih (fun z hz => hWU z (by simp [hz])) (Finset.mem_sdiff.mpr ⟨ha'E, ha'not⟩) hb

private lemma cut_vertex_discharge
    {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U C : Finset V} {m₀ : V → ℕ} {v x y w₀ : V} {c : ZMod 3}
    (hIH : ∀ (S : Finset V) (ms : V → ℕ),
      S.card < U.card → IsConnSet G S → (∀ u ∈ S, 4 ≤ degIn G S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G w S ms ∨ ConfigC3 G w S ms ∨
        ∃ Vc r L p, EscapingCore G w Vc r ∧ PendantDecomp G S Vc r L p)
    (hno : NoZeroEdgeCycle G w) (hU_conn : IsConnSet G U) (hvU : v ∈ U) (hCE : C = U.erase v)
    (hC_conn : IsConnSet G C) (hw₀U : w₀ ∈ U) (hnot_conn : ¬ IsConnSet G (U.erase w₀))
    (hvmax : ∀ u ∈ U, m₀ u ≤ m₀ v) (hdegU : ∀ u ∈ U, 4 ≤ degIn G U u + m₀ u)
    (hd2 : ∀ u ∈ U, 2 ≤ degIn G U u) (hm₀_other : ∀ u ∈ U, u ≠ v → m₀ u = 4 - degIn G U u)
    (hxC : x ∈ C) (hyC : y ∈ C) (hxy : x ≠ y) (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hmv : 1 ≤ m₀ v) (hmx : 1 ≤ m₀ x) (hmy : 1 ≤ m₀ y)
    (hc_ne : c ≠ 0) (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    {P₀ P₂ : G.Walk x y} (hP₀ : P₀.IsPath) (hP₂ : P₂.IsPath)
    (hP₀C : ∀ z ∈ P₀.support, z ∈ C) (hP₂C : ∀ z ∈ P₂.support, z ∈ C)
    (hwP₀ : edgePathWeight w P₀ = 0) (hwP₂ : edgePathWeight w P₂ = 2 * c) :
    ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  have hw₀_ne_v : w₀ ≠ v := fun h => hnot_conn (h ▸ hCE ▸ hC_conn)
  have hw₀C : w₀ ∈ C := hCE ▸ Finset.mem_erase.mpr ⟨hw₀_ne_v, hw₀U⟩
  obtain ⟨t₁, ht₁, hmt₁, htwo₁⟩ := cut_side1_hasTwoPathWeights hvU hCE hC_conn hw₀C hxC hyC hxy
    hvx hvy hmv hmx hmy hc_ne hwvx hwvy hP₀ hP₂ hP₀C hP₂C hwP₀ hwP₂
  let C₁ := compOf G (U.erase w₀) v
  have hvE : v ∈ U.erase w₀ := Finset.mem_erase.mpr ⟨hw₀_ne_v.symm, hvU⟩
  have hvC₁ : v ∈ C₁ := self_mem_compOf hvE
  have hC₁_sub : C₁ ⊆ U.erase w₀ := compOf_subset
  have hC₁_ne : C₁ ≠ U.erase w₀ := fun heq => hnot_conn (heq ▸ isConnSet_compOf hvE)
  obtain ⟨z₀, hz₀⟩ := Finset.sdiff_nonempty.mpr
    (fun hsub => hC₁_ne (Finset.Subset.antisymm hC₁_sub hsub))
  obtain ⟨W₀, _, hW₀U⟩ := hU_conn.2 z₀ (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hz₀).1) v hvU
  obtain ⟨u₂, hu₂_sd, hadj_u₂⟩ :=
    exists_adj_cut_outside not_adj_of_mem_compOf_of_mem_sdiff W₀ hW₀U hz₀ hvC₁
  have hu₂E : u₂ ∈ U.erase w₀ := (Finset.mem_sdiff.mp hu₂_sd).1
  have hu₂_notC₁ : u₂ ∉ C₁ := (Finset.mem_sdiff.mp hu₂_sd).2
  let C₂ := compOf G (U.erase w₀) u₂
  have hC₂_sub : C₂ ⊆ U.erase w₀ := compOf_subset
  have hu₂C₂ : u₂ ∈ C₂ := self_mem_compOf hu₂E
  have hC₂_conn : IsConnSet G C₂ := isConnSet_compOf hu₂E
  have hC₂_iso : ∀ a ∈ C₂, ∀ b ∈ (U.erase w₀) \ C₂, ¬ G.Adj a b :=
    not_adj_of_mem_compOf_of_mem_sdiff
  have hdisj : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨_, P₁, _, hP₁S⟩ := mem_compOf.mp hz1
    obtain ⟨_, P₂, _, hP₂S⟩ := mem_compOf.mp hz2
    refine hu₂_notC₁ (mem_compOf.mpr ⟨hu₂E, (P₁.append P₂.reverse).bypass,
      (P₁.append P₂.reverse).bypass_isPath, fun y' hy' => ?_⟩)
    have hy'' := (P₁.append P₂.reverse).support_bypass_subset_support hy'
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hy''
    exact hy''.elim (hP₁S y') (hP₂S y')
  have hC₂_lt : C₂.card < U.card := by
    have hle := Finset.card_le_card hC₂_sub
    have her := Finset.card_erase_of_mem hw₀U
    have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨v, hvU⟩
    omega
  have hdegC₂ : ∀ u ∈ C₂,
      4 ≤ degIn G C₂ u + (if G.Adj w₀ u then m₀ u + 1 else m₀ u) := by
    intro u hu
    rw [degIn_eq_of_isolated_in_erase G hw₀U hC₂_sub hC₂_iso m₀ u hu]
    exact hdegU u (Finset.mem_of_mem_erase (hC₂_sub hu))
  rcases hIH C₂ (fun u => if G.Adj w₀ u then m₀ u + 1 else m₀ u) hC₂_lt hC₂_conn hdegC₂ with
    hA | hB | hC2 | hC3 | ⟨Vc, r, L, p, hcore, hd⟩
  · exact cut_side2_lift_ABC2C3 hno hvU hw₀U hvC₁ hC₁_sub hC₂_sub hdisj hC₂_conn hvmax
      ht₁ hmt₁ htwo₁ (Or.inl hA)
  · exact cut_side2_lift_ABC2C3 hno hvU hw₀U hvC₁ hC₁_sub hC₂_sub hdisj hC₂_conn hvmax
      ht₁ hmt₁ htwo₁ (Or.inr (Or.inl hB))
  · exact cut_side2_lift_ABC2C3 hno hvU hw₀U hvC₁ hC₁_sub hC₂_sub hdisj hC₂_conn hvmax
      ht₁ hmt₁ htwo₁ (Or.inr (Or.inr (Or.inl hC2)))
  · exact cut_side2_lift_ABC2C3 hno hvU hw₀U hvC₁ hC₁_sub hC₂_sub hdisj hC₂_conn hvmax
      ht₁ hmt₁ htwo₁ (Or.inr (Or.inr (Or.inr hC3)))
  · by_cases hL0 : L = 0
    · subst hL0
      have hC₂_Vc := pendantDecomp_zero_eq hd
      exact Or.inr (cut_side2_lift_pendant_zero hno hvU hw₀U hvC₁ hC₁_sub hC₂_sub hdisj
        hC₂_iso ⟨u₂, hu₂C₂, hadj_u₂⟩ hvmax hdegU ht₁ hmt₁ htwo₁ (hC₂_Vc ▸ hcore))
    · obtain ⟨x₁, hx₁, hx₁r, hx₁_deg, htwo_c⟩ := escapingCore_exists_nonroot_two_paths hcore
      refine Or.inr (Or.inr (Or.inr (cut_side2_lift_pendant_pos hw₀U hC₁_sub hC₂_sub hdisj
        hC₂_iso ht₁ hmt₁ htwo₁ (fun u hu => hd2 u (Finset.mem_of_mem_erase (hC₂_sub hu)))
        (fun u hu => hm₀_other u (Finset.mem_of_mem_erase (hC₂_sub hu))
          (fun h => Finset.disjoint_left.mp hdisj hvC₁ (h ▸ hu)))
        (by omega) hd hx₁ hx₁r hx₁_deg htwo_c)))

/-! ## 6. Virtual-Edge Configuration Lifts and Degree-2 Utilities -/

private lemma exists_two_neighbors_of_degIn_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {u₂ : V}
    (hd2 : degIn G U u₂ = 2) :
    ∃ p q : V, p ∈ U.erase u₂ ∧ q ∈ U.erase u₂ ∧ p ≠ q ∧ G.Adj u₂ p ∧ G.Adj u₂ q ∧
      ∀ z ∈ U, G.Adj u₂ z → z = p ∨ z = q := by
  unfold degIn at hd2
  obtain ⟨p, q, hpq, hfilt⟩ := Finset.card_eq_two.mp hd2
  have hpF : p ∈ U.filter (G.Adj u₂) := by rw [hfilt]; simp
  have hqF : q ∈ U.filter (G.Adj u₂) := by rw [hfilt]; simp
  obtain ⟨hpU, hup⟩ := Finset.mem_filter.mp hpF
  obtain ⟨hqU, huq⟩ := Finset.mem_filter.mp hqF
  refine ⟨p, q, Finset.mem_erase.mpr ⟨hup.ne.symm, hpU⟩,
    Finset.mem_erase.mpr ⟨huq.ne.symm, hqU⟩, hpq, hup, huq, fun z hzU hadj => ?_⟩
  have hzF : z ∈ U.filter (G.Adj u₂) := Finset.mem_filter.mpr ⟨hzU, hadj⟩
  rw [hfilt, Finset.mem_insert, Finset.mem_singleton] at hzF
  exact hzF

private def walkToRestrict {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {p q : V} (hpq : p ≠ q) :
    ∀ {a b : V} (W : G.Walk a b), (∀ z ∈ W.support, z ∈ S) →
      (restrictAddEdge G S p q hpq).Walk a b
  | _, _, Walk.nil, _ => Walk.nil
  | a, _, @Walk.cons _ _ _ c _ hadj W', hWS =>
    Walk.cons (Or.inl ⟨hWS a (by simp), hWS c (by simp), hadj⟩)
      (walkToRestrict hpq W' (fun z hz => hWS z (by simp [hz])))

private lemma walkToRestrict_support {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {p q : V} (hpq : p ≠ q) {a b : V} (W : G.Walk a b) (hWS : ∀ z ∈ W.support, z ∈ S) :
    (walkToRestrict hpq W hWS).support = W.support := by
  induction W with
  | nil => rfl
  | @cons a c b hadj W' ih =>
    have h1 : (walkToRestrict hpq (Walk.cons hadj W') hWS).support =
        a :: (walkToRestrict hpq W' (fun z hz => hWS z (by simp [hz]))).support :=
      Walk.support_cons _ _
    rw [h1, Walk.support_cons, ih]

private lemma isConnSet_restrictAddEdge {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {p q : V} (hpq : p ≠ q) (hconn : IsConnSet G S) :
    IsConnSet (restrictAddEdge G S p q hpq) S := by
  refine ⟨hconn.1, fun a ha b hb => ?_⟩
  obtain ⟨P, hP, hPS⟩ := hconn.2 a ha b hb
  let P' := walkToRestrict hpq P hPS
  have hsupp : P'.support = P.support := walkToRestrict_support hpq P hPS
  refine ⟨P', ?_, fun z hz => hPS z (hsupp ▸ hz)⟩
  rw [Walk.isPath_def, hsupp]
  exact hP.support_nodup

private lemma lift_ABC2C3_restrictAddEdge {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {U S : Finset V} {ms m₀ : V → ℕ} {p q : V} (hpq : p ≠ q)
    (hSU : S ⊆ U) (hpS : p ∈ S) (hqS : q ∈ S) (hnadj : ¬ G.Adj p q)
    {R : G.Walk p q} (hR : R.IsPath) (hRU : ∀ z ∈ R.support, z ∈ U)
    (hRS : ∀ z ∈ R.support, z ∈ S → z = p ∨ z = q)
    (hms : ∀ u ∈ S, ms u ≤ m₀ u)
    (h : ConfigA S ms ∨ ConfigB S ms ∨
      ConfigC2 (restrictAddEdge G S p q hpq) (addEdgeWeight w p q (edgePathWeight w R)) S ms ∨
      ConfigC3 (restrictAddEdge G S p q hpq) (addEdgeWeight w p q (edgePathWeight w R)) S ms) :
    ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  have suppU : ∀ {a b : V} (W : (restrictAddEdge G S p q hpq).Walk a b),
      (∀ z ∈ W.support, z ∈ S) → ∀ z ∈ (liftRestrictWalk R W).support, z ∈ U := by
    intro a b W hWS z hz
    rcases liftRestrictWalk_support_sub hnadj R W z hz with hzW | ⟨_, hzR⟩
    · exact hSU (hWS z hzW)
    · exact hRU z hzR
  rcases h with hA | hB | hC2 | hC3
  · rcases hA with ⟨a, haS, ha4⟩
    exact Or.inl ⟨a, hSU haS, le_trans ha4 (hms a haS)⟩
  · rcases hB with ⟨a, haS, b, hbS, hab, ha3, hb3⟩
    exact Or.inr (Or.inl ⟨a, hSU haS, b, hSU hbS, hab,
      le_trans ha3 (hms a haS), le_trans hb3 (hms b hbS)⟩)
  · rcases hC2 with ⟨a, haS, b, hbS, hab, ha2, hb2, P₁, P₂, hP₁, hP₂, hP₁S, hP₂S, hneP⟩
    refine Or.inr (Or.inr (Or.inl ⟨a, hSU haS, b, hSU hbS, hab,
      le_trans ha2 (hms a haS), le_trans hb2 (hms b hbS),
      liftRestrictWalk R P₁, liftRestrictWalk R P₂,
      liftRestrictWalk_isPath hpS hqS hnadj hR hRS haS hP₁,
      liftRestrictWalk_isPath hpS hqS hnadj hR hRS haS hP₂,
      suppU P₁ hP₁S, suppU P₂ hP₂S, ?_⟩))
    rwa [liftRestrictWalk_weight hnadj R w P₁, liftRestrictWalk_weight hnadj R w P₂]
  · rcases hC3 with ⟨a, haS, b, hbS, hab, ha1, hb1, hpaths⟩
    refine Or.inr (Or.inr (Or.inr ⟨a, hSU haS, b, hSU hbS, hab,
      le_trans ha1 (hms a haS), le_trans hb1 (hms b hbS), fun t => ?_⟩))
    obtain ⟨P, hP, hPS, hwP⟩ := hpaths t
    exact ⟨liftRestrictWalk R P, liftRestrictWalk_isPath hpS hqS hnadj hR hRS haS hP,
      suppU P hPS, by rw [liftRestrictWalk_weight hnadj R w P, hwP]⟩

private lemma no_pendant_pos_of_minDeg_two {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {S Vc : Finset V} {r : V}
    {L : ℕ} {f : Fin (L + 1) → V}
    (hd2 : ∀ u ∈ S, 2 ≤ degIn H S u) (hd : PendantDecomp H S Vc r L f) :
    S = Vc := by
  by_cases hL0 : L = 0
  · subst hL0
    exact pendantDecomp_zero_eq hd
  · obtain ⟨hleafS, _, hleaf_deg⟩ := degIn_leaf_eq_one (by omega) hd
    have hge := hd2 _ hleafS
    omega

private lemma degIn_smooth_deg2_eq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {u₂ p q : V}
    (hu₂U : u₂ ∈ U) (hpE : p ∈ U.erase u₂) (hqE : q ∈ U.erase u₂) (hpq : p ≠ q)
    (hup : G.Adj u₂ p) (huq : G.Adj u₂ q) (hnadj : ¬ G.Adj p q)
    (honly : ∀ z ∈ U, G.Adj u₂ z → z = p ∨ z = q) :
    ∀ u ∈ U.erase u₂, degIn (restrictAddEdge G (U.erase u₂) p q hpq) (U.erase u₂) u =
      degIn G U u := by
  intro u huE
  have huU : u ∈ U := Finset.mem_of_mem_erase huE
  have hdegU := degIn_eq_erase_add_ite G hu₂U huE
  by_cases h1 : u = p
  · subst h1
    rw [degIn_restrictAddEdge_left hpq hpE hqE hnadj, hdegU]
    simp [hup]
  · by_cases h2 : u = q
    · subst h2
      rw [degIn_restrictAddEdge_right hpq hpE hqE hnadj, hdegU]
      simp [huq]
    · have hn : ¬ G.Adj u₂ u := fun ha => (honly u huU ha).elim h1 h2
      rw [degIn_restrictAddEdge_other hpq huE h1 h2, hdegU]
      simp [hn]

private lemma deg2_smooth_to_core
    {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U : Finset V} {m₀ : V → ℕ} {u₂ p q : V} (hpq : p ≠ q)
    (hIH : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj] (w' : Sym2 V → ZMod 3)
      (S : Finset V) (ms : V → ℕ),
      S.card < U.card → NoZeroEdgeCycle G' w' → IsConnSet G' S →
      (∀ u ∈ S, 4 ≤ degIn G' S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G' w' S ms ∨ ConfigC3 G' w' S ms ∨
        ∃ Vc r L f, EscapingCore G' w' Vc r ∧ PendantDecomp G' S Vc r L f)
    (hno : NoZeroEdgeCycle G w) (hu₂U : u₂ ∈ U)
    (hS_conn : IsConnSet G (U.erase u₂))
    (hpE : p ∈ U.erase u₂) (hqE : q ∈ U.erase u₂)
    (hup : G.Adj u₂ p) (huq : G.Adj u₂ q) (hnadj : ¬ G.Adj p q)
    (honly : ∀ z ∈ U, G.Adj u₂ z → z = p ∨ z = q)
    (hd2 : ∀ u ∈ U, 2 ≤ degIn G U u)
    (hm₀_ge : ∀ u ∈ U, 4 - degIn G U u ≤ m₀ u) :
    (ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀) ∨
      ∃ r, EscapingCore (restrictAddEdge G (U.erase u₂) p q hpq)
        (addEdgeWeight w p q (w s(p, u₂) + w s(u₂, q))) (U.erase u₂) r := by
  let S := U.erase u₂
  let R : G.Walk p q := Walk.cons hup.symm (Walk.cons huq Walk.nil)
  have hR : R.IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨huq.isPath_toWalk, ?_⟩
    simp [hup.ne.symm, hpq]
  have hwR : edgePathWeight w R = w s(p, u₂) + w s(u₂, q) := by simp [R]
  have hRU : ∀ z ∈ R.support, z ∈ U := by
    intro z hz
    simp only [R, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact Finset.mem_of_mem_erase hpE
    · exact hu₂U
    · exact Finset.mem_of_mem_erase hqE
  have hRS : ∀ z ∈ R.support, z ∈ S → z = p ∨ z = q := by
    intro z hz hzS
    simp only [R, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact ((Finset.mem_erase.mp hzS).1 rfl).elim
    · exact Or.inr rfl
  have hno' := noZeroEdgeCycle_restrictAddEdge hpq hno hpE hqE hnadj hR hRS
  have hconn' := isConnSet_restrictAddEdge hpq hS_conn
  have hS_lt : S.card < U.card := by
    dsimp only [S]
    have her := Finset.card_erase_of_mem hu₂U
    have hpos := Finset.card_pos.mpr ⟨u₂, hu₂U⟩
    omega
  have hdeg_eq := degIn_smooth_deg2_eq hu₂U hpE hqE hpq hup huq hnadj honly
  let ms : V → ℕ := fun u => 4 - degIn G U u
  have hdegS : ∀ u ∈ S, 4 ≤ degIn (restrictAddEdge G S p q hpq) S u + ms u := by
    intro u hu
    dsimp only [ms]
    rw [hdeg_eq u hu]
    omega
  have hms_le : ∀ u ∈ S, ms u ≤ m₀ u := fun u hu => hm₀_ge u (Finset.mem_of_mem_erase hu)
  rcases hIH (restrictAddEdge G S p q hpq) (addEdgeWeight w p q (edgePathWeight w R)) S ms
      hS_lt hno' hconn' hdegS with hA | hB | hC2 | hC3 | ⟨Vc, r, L, f, hcore, hd⟩
  · exact Or.inl (lift_ABC2C3_restrictAddEdge (w := w) hpq (Finset.erase_subset u₂ U)
      hpE hqE hnadj hR hRU hRS hms_le (Or.inl hA))
  · exact Or.inl (lift_ABC2C3_restrictAddEdge (w := w) hpq (Finset.erase_subset u₂ U)
      hpE hqE hnadj hR hRU hRS hms_le (Or.inr (Or.inl hB)))
  · exact Or.inl (lift_ABC2C3_restrictAddEdge (w := w) hpq (Finset.erase_subset u₂ U)
      hpE hqE hnadj hR hRU hRS hms_le (Or.inr (Or.inr (Or.inl hC2))))
  · exact Or.inl (lift_ABC2C3_restrictAddEdge (w := w) hpq (Finset.erase_subset u₂ U)
      hpE hqE hnadj hR hRU hRS hms_le (Or.inr (Or.inr (Or.inr hC3))))
  · have hVc_eq : Vc = U.erase u₂ := (no_pendant_pos_of_minDeg_two
      (fun u hu => by rw [hdeg_eq u hu]; exact hd2 u (Finset.mem_of_mem_erase hu)) hd).symm
    subst hVc_eq
    rw [hwR] at hcore
    exact Or.inr ⟨r, hcore⟩

private inductive SubWit : Type
  | zeroCyc (a b : ℕ) (rest : List ℕ)
  | cfgC2 (i j : ℕ) (l1 l2 : List ℕ)
  | cfgC3 (i j : ℕ) (l0 l1 l2 : List ℕ)

private def allN3 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2
private def allN4 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2 && f 3
private def allN5 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4

private lemma allN3_iff (f : ℕ → Bool) : allN3 f = true ↔ ∀ x < 3, f x = true := by
  simp only [allN3, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ x hx
    match x with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
  · intro h
    exact ⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩

private lemma allN4_iff (f : ℕ → Bool) : allN4 f = true ↔ ∀ x < 4, f x = true := by
  simp only [allN4, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ x hx
    match x with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  · intro h
    exact ⟨⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩, h 3 (by decide)⟩

private lemma allN5_iff (f : ℕ → Bool) : allN5 f = true ↔ ∀ x < 5, f x = true := by
  simp only [allN5, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ x hx
    match x with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
  · intro h
    exact ⟨⟨⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩,
      h 3 (by decide)⟩, h 4 (by decide)⟩

private lemma not_beq_nat {a b : ℕ} : (!Nat.beq a b) = true ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simp only [Bool.not_false, true_iff]
    intro e; rw [← Nat.beq_eq, h] at e; cases e
  · simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_not]
    exact Nat.beq_eq.mp h

private def evalSW (spec : ℕ → ℕ → ℕ) : ℕ → ℕ → List ℕ → ℕ
  | cur, dst, [] => if Nat.beq cur dst then 0 else 3
  | cur, dst, nxt :: rest =>
    let w1 := spec cur nxt
    let w2 := evalSW spec nxt dst rest
    if Nat.ble w1 2 && Nat.ble w2 2 then Nat.mod (Nat.add w1 w2) 3 else 3

private def validWalkSW (N i : ℕ) (l : List ℕ) : Bool :=
  (i < N) && l.all (· < N) && (i :: l).Nodup

private def validSW (N : ℕ) : SubWit → Bool
  | .zeroCyc a b rest => (b < N) && validWalkSW N a rest && (2 ≤ rest.length)
  | .cfgC2 i j l1 l2 =>
    (i < N) && (j < N) && (i != j) && validWalkSW N i l1 && validWalkSW N i l2
  | .cfgC3 i j l0 l1 l2 =>
    (i < N) && (j < N) && (i != j) &&
      validWalkSW N i l0 && validWalkSW N i l1 && validWalkSW N i l2

private def checkSW (spec : ℕ → ℕ → ℕ) (m : ℕ → ℕ) : SubWit → Bool
  | .zeroCyc a b rest =>
    let w1 := spec a b
    let w2 := evalSW spec a b rest
    Nat.ble w1 2 && Nat.ble w2 2 && Nat.beq (Nat.mod (Nat.add w1 w2) 3) 0
  | .cfgC2 i j l1 l2 =>
    Nat.ble 2 (m i) && Nat.ble 2 (m j) &&
      let w1 := evalSW spec i j l1
      let w2 := evalSW spec i j l2
      Nat.ble w1 2 && Nat.ble w2 2 && !Nat.beq w1 w2
  | .cfgC3 i j l0 l1 l2 =>
    Nat.ble 1 (m i) && Nat.ble 1 (m j) &&
      Nat.beq (evalSW spec i j l0) 0 && Nat.beq (evalSW spec i j l1) 1 &&
      Nat.beq (evalSW spec i j l2) 2

private def nthV {V : Type*} (d : V) : List V → ℕ → V
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthV d xs n

private lemma nthV_mem {V : Type*} (d : V) :
    ∀ {l : List V} {i : ℕ}, i < l.length → nthV d l i ∈ l
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: xs, _ + 1, hi => List.mem_cons_of_mem _ (nthV_mem d (Nat.lt_of_succ_lt_succ hi))

private lemma nthV_inj {V : Type*} (d : V) :
    ∀ {l : List V}, l.Nodup → ∀ i < l.length, ∀ j < l.length,
      nthV d l i = nthV d l j → i = j
  | [], _, _, hi, _, _, _ => by simp at hi
  | _ :: _, _, 0, _, 0, _, _ => rfl
  | _ :: _, hnd, 0, _, _ + 1, hj, heq => by
    dsimp only [nthV] at heq; rw [List.nodup_cons] at hnd
    exact (hnd.1 (heq ▸ nthV_mem d (Nat.lt_of_succ_lt_succ hj))).elim
  | _ :: _, hnd, _ + 1, hi, 0, _, heq => by
    dsimp only [nthV] at heq; rw [List.nodup_cons] at hnd
    exact (hnd.1 (heq.symm ▸ nthV_mem d (Nat.lt_of_succ_lt_succ hi))).elim
  | _ :: _, hnd, i + 1, hi, j + 1, hj, heq => by
    rw [List.nodup_cons] at hnd
    exact congrArg Nat.succ
      (nthV_inj d hnd.2 i (Nat.lt_of_succ_lt_succ hi) j (Nat.lt_of_succ_lt_succ hj) heq)

private lemma nodup_snocV {V : Type*} {v : V} :
    ∀ {l : List V}, l.Nodup → v ∉ l → (l ++ [v]).Nodup
  | [], _, _ => by simp
  | _ :: _, hnd, hnot => by
    rw [List.nodup_cons] at hnd
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton]
    refine ⟨?_, nodup_snocV hnd.2 fun h => hnot (List.mem_cons_of_mem _ h)⟩
    rintro (hx | rfl); exact hnd.1 hx; exact hnot List.mem_cons_self

private lemma nodup_map_inj {V : Type*} {N : ℕ} {vtx : ℕ → V}
    (hinj : ∀ i < N, ∀ j < N, vtx i = vtx j → i = j) :
    ∀ {l : List ℕ}, l.Nodup → (∀ x ∈ l, x < N) → (l.map vtx).Nodup
  | [], _, _ => by simp
  | x :: xs, hnd, hall => by
    rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj hinj hnd.2 (fun y hy => hall y (List.mem_cons_of_mem _ hy))⟩
    rw [List.mem_map]; rintro ⟨y, hy, hyx⟩
    have hyN := hall y (List.mem_cons_of_mem _ hy)
    exact hnd.1 (hinj y hyN x (hall x List.mem_cons_self) hyx ▸ hy)

private lemma zmod3_cast_mod {a b : ℕ} (ha : a < 3) (hb : b < 3) :
    (((a + b) % 3 : ℕ) : ZMod 3) = (a : ZMod 3) + (b : ZMod 3) := by
  match a, b with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => decide +kernel
  | n + 3, _ => omega
  | _, n + 3 => omega

private lemma zmod3_mul_ne {c : ZMod 3} {a b : ℕ} (hc : c ≠ 0)
    (ha : a < 3) (hb : b < 3) (hne : a ≠ b) :
    c * (a : ZMod 3) ≠ c * (b : ZMod 3) := by
  match a, b with
  | 0, 0 | 1, 1 | 2, 2 => exact (hne rfl).elim
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => revert c hc; decide +kernel
  | n + 3, _ => omega
  | _, n + 3 => omega

private lemma zmod3_surj_mul {c : ZMod 3} (hc : c ≠ 0) (t : ZMod 3) :
    t = c * (0 : ℕ) ∨ t = c * (1 : ℕ) ∨ t = c * (2 : ℕ) := by
  revert c hc t; decide +kernel

private lemma cons_rev_isCycleSW {V : Type*} {G : SimpleGraph V} {u v : V}
    (hab : G.Adj u v) (P : G.Walk u v) (hnd : P.support.Nodup) (hlen : 2 ≤ P.length) :
    (Walk.cons hab P.reverse).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  simp only [Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_def, Walk.support_copy,
    Walk.support_reverse, Walk.length_cons, Walk.length_reverse]
  exact ⟨List.nodup_reverse.mpr hnd, by omega⟩

private def buildWalkSW {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {N : ℕ} {vtx : ℕ → V} {c : ZMod 3} {spec : ℕ → ℕ → ℕ}
    (hadj : ∀ i < N, ∀ j < N, spec i j < 3 →
      G.Adj (vtx i) (vtx j) ∧ w s(vtx i, vtx j) = c * (spec i j : ZMod 3)) :
    ∀ (cur dst : ℕ) (l : List ℕ),
      cur < N → (∀ x ∈ l, x < N) → evalSW spec cur dst l < 3 →
      { P : G.Walk (vtx cur) (vtx dst) //
        P.support = (cur :: l).map vtx ∧ P.length = l.length ∧
          edgePathWeight w P = c * (evalSW spec cur dst l : ZMod 3) }
  | cur, dst, [], _, _, hev => by
    simp only [evalSW] at hev
    split_ifs at hev with heq
    · rw [Nat.beq_eq] at heq; subst heq
      exact ⟨Walk.nil, by simp, by simp, by simp [evalSW, Nat.beq_refl]⟩
    · omega
  | cur, dst, nxt :: rest, hcur, hall, hev => by
    have hnxt : nxt < N := hall nxt List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < N := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    simp only [evalSW] at hev
    split_ifs at hev with hlt
    · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hlt
      have hw1 : spec cur nxt < 3 := by omega
      have hw2 : evalSW spec nxt dst rest < 3 := by omega
      obtain ⟨hst, hwst⟩ := hadj cur hcur nxt hnxt hw1
      obtain ⟨P', hsup', hlen', hwt'⟩ := buildWalkSW hadj nxt dst rest hnxt hrest hw2
      refine ⟨Walk.cons hst P', by simp [hsup'], by simp [hlen'], ?_⟩
      simp only [evalSW, Nat.ble_eq.mpr hlt.1, Nat.ble_eq.mpr hlt.2, Bool.and_self, ↓reduceIte]
      change edgePathWeight w (Walk.cons hst P') =
        c * (((spec cur nxt + evalSW spec nxt dst rest) % 3 : ℕ) : ZMod 3)
      rw [edgePathWeight_cons, hwst, hwt', ← mul_add, ← zmod3_cast_mod hw1 hw2]
    · omega

private lemma validWalkSW_iff {N i : ℕ} {l : List ℕ} :
    validWalkSW N i l = true ↔ i < N ∧ (∀ x ∈ l, x < N) ∧ (i :: l).Nodup := by
  unfold validWalkSW
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

private lemma realize_walkSW {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {N : ℕ} {vtx : ℕ → V} {U : Finset V} {c : ZMod 3} {spec : ℕ → ℕ → ℕ}
    (hinj : ∀ i < N, ∀ j < N, vtx i = vtx j → i = j) (hvtx : ∀ k < N, vtx k ∈ U)
    (hadj : ∀ i < N, ∀ j < N, spec i j < 3 →
      G.Adj (vtx i) (vtx j) ∧ w s(vtx i, vtx j) = c * (spec i j : ZMod 3))
    {i j : ℕ} {l : List ℕ} (hv : validWalkSW N i l = true) (hlt : evalSW spec i j l < 3) :
    ∃ P : G.Walk (vtx i) (vtx j),
      P.IsPath ∧ (∀ z ∈ P.support, z ∈ U) ∧ P.length = l.length ∧
        edgePathWeight w P = c * (evalSW spec i j l : ZMod 3) := by
  obtain ⟨hi, hl, hnd⟩ := validWalkSW_iff.mp hv
  obtain ⟨P, hsup, hlen, hwt⟩ := buildWalkSW hadj i j l hi hl hlt
  refine ⟨P, ?_, ?_, hlen, hwt⟩
  · rw [Walk.isPath_def, hsup]
    refine nodup_map_inj hinj hnd fun k hk => ?_
    rw [List.mem_cons] at hk; exact hk.elim (fun e => e ▸ hi) (hl k)
  · intro z hz; rw [hsup, List.mem_map] at hz; obtain ⟨k, hk, rfl⟩ := hz
    rw [List.mem_cons] at hk
    exact hk.elim (fun e => e ▸ hvtx i hi) fun hk' => hvtx k (hl k hk')

private theorem sound_checkSW_list {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {U : Finset V} {m : V → ℕ} {N : ℕ} {vtx : ℕ → V} {c : ZMod 3}
    {spec : ℕ → ℕ → ℕ} {m_idx : ℕ → ℕ}
    (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0)
    (hinj : ∀ i < N, ∀ j < N, vtx i = vtx j → i = j) (hvtx : ∀ k < N, vtx k ∈ U)
    (hm_le : ∀ k < N, m_idx k ≤ m (vtx k))
    (hadj : ∀ i < N, ∀ j < N, spec i j < 3 →
      G.Adj (vtx i) (vtx j) ∧ w s(vtx i, vtx j) = c * (spec i j : ZMod 3))
    {wits : List SubWit} (hval : wits.all (validSW N) = true)
    (hany : wits.any (checkSW spec m_idx) = true) :
    ConfigC2 G w U m ∨ ConfigC3 G w U m := by
  obtain ⟨wit, hw_mem, hcw⟩ := List.any_eq_true.mp hany
  have hv := (List.all_eq_true.mp hval) wit hw_mem
  cases wit with
  | zeroCyc a b rest =>
    simp only [validSW, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨hb, hvw⟩, hlen2⟩
    have ha : a < N := (validWalkSW_iff.mp hvw).1
    simp only [checkSW, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcw
    rcases hcw with ⟨⟨hw1', hw2'⟩, hmod⟩
    have hw1 : spec a b < 3 := by omega
    have hw2 : evalSW spec a b rest < 3 := by omega
    have hmod' : (spec a b + evalSW spec a b rest) % 3 = 0 := hmod
    obtain ⟨hab, hwab⟩ := hadj a ha b hb hw1
    obtain ⟨P, hP, _, hPlen, hPwt⟩ := realize_walkSW hinj hvtx hadj hvw hw2
    have hcyc := cons_rev_isCycleSW hab P (by rwa [← Walk.isPath_def]) (by omega)
    have hwz : ((Walk.cons hab P.reverse).edges.map w).sum = 0 := by
      change edgePathWeight w (Walk.cons hab P.reverse) = 0
      rw [edgePathWeight_cons, edgePathWeight_reverse, hwab, hPwt, ← mul_add,
        ← zmod3_cast_mod hw1 hw2, hmod']
      simp
    exact (hno (vtx a) _ hcyc hwz).elim
  | cfgC2 i j l1 l2 =>
    simp only [validSW, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hv
    rcases hv with ⟨⟨⟨⟨hi, hj⟩, hne⟩, hv1⟩, hv2⟩
    simp only [checkSW, Bool.and_eq_true, Nat.ble_eq, not_beq_nat] at hcw
    rcases hcw with ⟨⟨hmi, hmj⟩, ⟨⟨hw1', hw2'⟩, hne_w⟩⟩
    have hw1 : evalSW spec i j l1 < 3 := by omega
    have hw2 : evalSW spec i j l2 < 3 := by omega
    obtain ⟨P₁, hP₁, hs₁, _, hwt1⟩ := realize_walkSW hinj hvtx hadj hv1 hw1
    obtain ⟨P₂, hP₂, hs₂, _, hwt2⟩ := realize_walkSW hinj hvtx hadj hv2 hw2
    refine Or.inl ⟨vtx i, hvtx i hi, vtx j, hvtx j hj,
      fun e => hne (hinj i hi j hj e), le_trans hmi (hm_le i hi),
      le_trans hmj (hm_le j hj), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩
    rw [hwt1, hwt2]; exact zmod3_mul_ne hc hw1 hw2 hne_w
  | cfgC3 i j l0 l1 l2 =>
    simp only [validSW, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hv
    rcases hv with ⟨⟨⟨⟨⟨hi, hj⟩, hne⟩, hv0⟩, hv1⟩, hv2⟩
    simp only [checkSW, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcw
    rcases hcw with ⟨⟨⟨⟨hmi, hmj⟩, he0⟩, he1⟩, he2⟩
    obtain ⟨P₀, hP₀, hs₀, _, hwt0⟩ := realize_walkSW (j := j) hinj hvtx hadj hv0 (by omega)
    obtain ⟨P₁, hP₁, hs₁, _, hwt1⟩ := realize_walkSW (j := j) hinj hvtx hadj hv1 (by omega)
    obtain ⟨P₂, hP₂, hs₂, _, hwt2⟩ := realize_walkSW (j := j) hinj hvtx hadj hv2 (by omega)
    refine Or.inr ⟨vtx i, hvtx i hi, vtx j, hvtx j hj,
      fun e => hne (hinj i hi j hj e), le_trans hmi (hm_le i hi),
      le_trans hmj (hm_le j hj), fun t => ?_⟩
    rcases zmod3_surj_mul hc t with rfl | rfl | rfl
    · exact ⟨P₀, hP₀, hs₀, by rw [hwt0, he0]⟩
    · exact ⟨P₁, hP₁, hs₁, by rw [hwt1, he1]⟩
    · exact ⟨P₂, hP₂, hs₂, by rw [hwt2, he2]⟩

private def coreDSW : ℕ → ℕ → ℕ
  | 2, 3 | 3, 2 => 0
  | 0, 2 | 2, 0 | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 1, 3 | 3, 1 => 1
  | _, _ => 3

private def coreKSW : ℕ → ℕ → ℕ
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 0
  | 0, 2 | 2, 0 | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 1, 3 | 3, 1 => 1
  | _, _ => 3

private def corePSW : ℕ → ℕ → ℕ
  | 2, 3 | 3, 2 | 4, 0 | 0, 4 | 4, 1 | 1, 4 => 0
  | 0, 2 | 2, 0 | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 1, 3 | 3, 1 => 1
  | _, _ => 3

private def subdivSpec (cspec : ℕ → ℕ → ℕ) (N pi qi w1 w2 i j : ℕ) : ℕ :=
  if (Nat.beq i pi && Nat.beq j N) || (Nat.beq i N && Nat.beq j pi) then w1
  else if (Nat.beq i qi && Nat.beq j N) || (Nat.beq i N && Nat.beq j qi) then w2
  else if (Nat.beq i pi && Nat.beq j qi) || (Nat.beq i qi && Nat.beq j pi) then 3
  else if Nat.ble (Nat.add i 1) N && Nat.ble (Nat.add j 1) N then cspec i j
  else 3

private def dropPSpec (pi qi w1 w2 w3 i j : ℕ) : ℕ :=
  if (Nat.beq i pi && Nat.beq j 5) || (Nat.beq i 5 && Nat.beq j pi) then w1
  else if (Nat.beq i qi && Nat.beq j 5) || (Nat.beq i 5 && Nat.beq j qi) then w2
  else if (Nat.beq i 4 && Nat.beq j 5) || (Nat.beq i 5 && Nat.beq j 4) then w3
  else if (Nat.beq i pi && Nat.beq j qi) || (Nat.beq i qi && Nat.beq j pi) then 3
  else if Nat.ble i 4 && Nat.ble j 4 then corePSW i j
  else 3

private def witsSubdivD : List SubWit := [
  .cfgC2 0 4 [4] [3, 1, 2, 4], .cfgC2 0 4 [3, 2, 4] [4],
  .cfgC2 0 4 [4] [2, 1, 3, 4], .cfgC2 0 4 [2, 3, 4] [4],
  .cfgC2 1 4 [4] [3, 0, 2, 4], .cfgC2 0 4 [2, 4] [3, 1, 4],
  .cfgC2 1 4 [4] [2, 0, 3, 4], .cfgC2 0 4 [3, 4] [2, 1, 4],
  .cfgC2 0 4 [2, 1, 3, 4] [2, 4], .cfgC2 0 4 [3, 4] [3, 1, 2, 4]
]

private def witsSubdivK : List SubWit := [
  .cfgC2 0 4 [4] [2, 1, 4], .cfgC3 2 4 [1, 4] [1, 3, 0, 4] [0, 4],
  .cfgC3 2 4 [0, 4] [0, 3, 1, 4] [1, 4], .cfgC3 0 4 [4] [3, 1, 2, 4] [1, 2, 4],
  .cfgC3 2 4 [4] [1, 3, 0, 4] [1, 0, 4], .cfgC3 1 4 [2, 4] [3, 0, 4] [0, 4],
  .cfgC3 0 4 [4] [2, 1, 3, 4] [1, 3, 4], .cfgC3 3 4 [4] [1, 2, 0, 4] [1, 0, 4],
  .cfgC3 1 4 [3, 4] [2, 0, 4] [0, 4], .cfgC3 1 4 [4] [3, 0, 2, 4] [0, 2, 4],
  .cfgC3 2 4 [4] [0, 3, 1, 4] [0, 1, 4], .cfgC3 0 4 [2, 4] [3, 1, 4] [1, 4],
  .cfgC3 1 4 [4] [2, 0, 3, 4] [0, 3, 4], .cfgC3 3 4 [4] [0, 2, 1, 4] [0, 1, 4],
  .cfgC3 0 4 [3, 4] [2, 1, 4] [1, 4], .cfgC2 0 4 [2, 1, 3, 4] [2, 4],
  .cfgC3 0 4 [3, 4] [3, 1, 2, 4] [2, 4], .cfgC3 0 4 [2, 4] [2, 1, 3, 4] [3, 4],
  .cfgC2 1 4 [4] [2, 0, 4], .cfgC2 1 4 [2, 0, 3, 4] [2, 4],
  .cfgC2 2 4 [0, 3, 1, 4] [0, 4], .cfgC2 2 4 [4] [0, 3, 4],
  .cfgC2 3 4 [0, 2, 1, 4] [0, 4], .cfgC2 3 4 [4] [0, 2, 4]
]

private def witsSubdivP : List SubWit := [
  .cfgC2 4 5 [0, 5] [0, 3, 1, 2, 5], .cfgC3 1 5 [2, 5] [3, 0, 5] [4, 0, 5],
  .cfgC2 4 5 [0, 5] [0, 2, 1, 3, 5], .cfgC3 1 5 [3, 5] [2, 0, 5] [4, 0, 5],
  .cfgC2 4 5 [5] [1, 2, 0, 5], .cfgC3 2 5 [0, 5] [0, 3, 1, 4, 5] [1, 4, 5],
  .cfgC2 4 5 [1, 5] [1, 3, 0, 2, 5], .cfgC3 0 5 [2, 5] [3, 1, 5] [4, 1, 5],
  .cfgC2 4 5 [1, 5] [1, 2, 0, 3, 5], .cfgC3 0 5 [3, 5] [2, 1, 5] [4, 1, 5],
  .cfgC2 4 5 [5] [0, 2, 1, 5], .cfgC3 2 5 [1, 5] [1, 3, 0, 4, 5] [0, 4, 5],
  .cfgC2 4 5 [0, 2, 1, 3, 5] [0, 2, 5], .cfgC3 0 5 [3, 5] [3, 1, 2, 5] [2, 5]
]

private def witsDropP : List SubWit := [
  .zeroCyc 0 4 [5, 4], .zeroCyc 0 3 [4, 5, 2, 3], .zeroCyc 0 3 [4, 5, 2, 1, 3],
  .cfgC3 0 4 [4] [3, 1, 2, 5, 4] [5, 4], .zeroCyc 0 3 [5, 4, 1, 3],
  .zeroCyc 0 2 [4, 5, 3, 2], .zeroCyc 0 2 [4, 5, 3, 1, 2],
  .cfgC3 0 4 [4] [2, 1, 3, 5, 4] [5, 4], .zeroCyc 0 2 [5, 4, 1, 2],
  .zeroCyc 1 4 [5, 4], .zeroCyc 0 2 [3, 1, 4, 5, 2],
  .cfgC3 0 4 [4] [3, 1, 5, 4] [2, 5, 4], .zeroCyc 0 2 [4, 5, 1, 3, 2],
  .zeroCyc 0 2 [3, 5, 4, 1, 2], .cfgC3 0 4 [4] [2, 1, 5, 4] [2, 1, 4],
  .zeroCyc 0 2 [4, 5, 1, 2], .cfgC3 0 4 [4] [2, 1, 3, 5, 4] [2, 1, 4],
  .zeroCyc 0 2 [4, 5, 2], .zeroCyc 0 3 [4, 5, 3]
]

private theorem witsSubdivD_v : witsSubdivD.all (validSW 5) = true := by decide +kernel
private theorem witsSubdivK_v : witsSubdivK.all (validSW 5) = true := by decide +kernel
private theorem witsSubdivP_v : witsSubdivP.all (validSW 6) = true := by decide +kernel
private theorem witsDropP_v : witsDropP.all (validSW 6) = true := by decide +kernel

private def mSubdivD : ℕ → ℕ | 0 | 1 | 4 => 2 | 2 | 3 => 1 | _ => 0
private def mSubdivP : ℕ → ℕ | 4 | 5 => 2 | 0 | 1 | 2 | 3 => 1 | _ => 0
private def mDropP : ℕ → ℕ | 0 | 1 | 2 | 3 | 4 | 5 => 1 | _ => 0

private def mSubdivK (vi w1 w2 k : ℕ) : ℕ :=
  if Nat.beq k 4 then 2
  else if Nat.beq w1 0 && Nat.beq w2 0 && Nat.beq k vi then 2
  else if Nat.ble k 3 then 1 else 0

private theorem subdivD_ok :
    (allN4 fun pi => allN4 fun qi =>
      Nat.beq pi qi || Nat.beq (coreDSW pi qi) 3 ||
        allN3 fun w1 => allN3 fun w2 =>
          !Nat.beq (Nat.mod (Nat.add w1 w2) 3) (coreDSW pi qi) ||
            witsSubdivD.any (checkSW (subdivSpec coreDSW 4 pi qi w1 w2) mSubdivD)) = true := by
  decide +kernel

private theorem subdivK_ok :
    (allN4 fun vi => allN4 fun pi => allN4 fun qi =>
      Nat.beq pi qi || Nat.beq (coreKSW pi qi) 3 ||
        allN3 fun w1 => allN3 fun w2 =>
          !Nat.beq (Nat.mod (Nat.add w1 w2) 3) (coreKSW pi qi) ||
            witsSubdivK.any (checkSW (subdivSpec coreKSW 4 pi qi w1 w2)
              (mSubdivK vi w1 w2))) = true := by
  decide +kernel

private theorem subdivP_ok :
    (allN5 fun pi => allN5 fun qi =>
      Nat.beq pi qi || Nat.beq (corePSW pi qi) 3 ||
        allN3 fun w1 => allN3 fun w2 =>
          !Nat.beq (Nat.mod (Nat.add w1 w2) 3) (corePSW pi qi) ||
            witsSubdivP.any (checkSW (subdivSpec corePSW 5 pi qi w1 w2) mSubdivP)) = true := by
  decide +kernel

private theorem dropP_ok :
    (allN4 fun pi => allN4 fun qi =>
      Nat.beq pi qi || Nat.beq (corePSW pi qi) 3 ||
        allN3 fun w1 => allN3 fun w2 => allN3 fun w3 =>
          !Nat.beq (Nat.mod (Nat.add w1 w2) 3) (corePSW pi qi) ||
            witsDropP.any (checkSW (dropPSpec pi qi w1 w2 w3) mDropP)) = true := by
  decide +kernel

private lemma zmod3_inv_mulSW {c a : ZMod 3} (hc : c ≠ 0) : c * (c * a) = a := by
  revert c a hc; decide +kernel

private lemma nat_lt3_eqSW {n k : ℕ} (hn : n < 3) (hk : k < 3)
    (h : (n : ZMod 3) = (k : ZMod 3)) : n = k := by
  match n, k with
  | 0, 0 | 1, 1 | 2, 2 => rfl
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => revert h; decide +kernel
  | _ + 3, _ => omega
  | _, _ + 3 => omega

private lemma mem_list_idx {V : Type*} (d : V) :
    ∀ {l : List V} {z : V}, z ∈ l → ∃ i < l.length, nthV d l i = z
  | [], _, hz => by simp at hz
  | _ :: _, _, hz => by
    rcases List.mem_cons.mp hz with rfl | hzas
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, hi, heq⟩ := mem_list_idx d hzas
      exact ⟨i + 1, Nat.succ_lt_succ hi, heq⟩

private lemma nthV_append_left {V : Type*} (d : V) {l₁ l₂ : List V} {i : ℕ}
    (hi : i < l₁.length) : nthV d (l₁ ++ l₂) i = nthV d l₁ i := by
  induction l₁ generalizing i with
  | nil => simp at hi
  | cons _ _ ih =>
    cases i with
    | zero => rfl
    | succ _ => exact ih (by simpa using hi)

private lemma nthV_append_last {V : Type*} (d x : V) :
    ∀ (l : List V), nthV d (l ++ [x]) l.length = x
  | [] => rfl
  | _ :: xs => nthV_append_last d x xs

private lemma pair_beq_iff {a b x y : ℕ} :
    ((Nat.beq a x && Nat.beq b y) || (Nat.beq a y && Nat.beq b x)) = true ↔
      (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  simp [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]

private lemma subdiv_core_close {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U : Finset V} {m₀ : V → ℕ}
    {u₂ p q : V} (hpq : p ≠ q) {N : ℕ} {l : List V} {c' : ZMod 3}
    {cspec : ℕ → ℕ → ℕ} {m_fn : ℕ → ℕ → ℕ → ℕ} {wits : List SubWit}
    (hno : NoZeroEdgeCycle G w) (hc' : c' ≠ 0)
    (hu₂U : u₂ ∈ U) (hu₂_not : u₂ ∉ l) (hup : G.Adj u₂ p) (huq : G.Adj u₂ q)
    (hlen : l.length = N) (hnd : l.Nodup)
    (hlU : ∀ z ∈ l, z ∈ U) (hpL : p ∈ l) (hqL : q ∈ l)
    (hcs_diag : ∀ i < N, cspec i i = 3)
    (hcs_le3 : ∀ i < N, ∀ j < N, cspec i j ≤ 3)
    (hG'_adj : ∀ i < N, ∀ j < N, i ≠ j →
      (cspec i j < 3 →
        (restrictAddEdge G (U.erase u₂) p q hpq).Adj (nthV u₂ l i) (nthV u₂ l j) ∧
          addEdgeWeight w p q (w s(p, u₂) + w s(u₂, q)) s(nthV u₂ l i, nthV u₂ l j) =
            c' * (cspec i j : ZMod 3)) ∧
      (cspec i j = 3 →
        ¬ (restrictAddEdge G (U.erase u₂) p q hpq).Adj (nthV u₂ l i) (nthV u₂ l j)))
    (hm_le : ∀ k < N + 1,
      m_fn (c' * w s(p, u₂)).val (c' * w s(u₂, q)).val k ≤ m₀ (nthV u₂ (l ++ [u₂]) k))
    (hval : wits.all (validSW (N + 1)) = true)
    (hcov : ∀ pi < N, ∀ qi < N, Nat.beq pi qi = false → Nat.beq (cspec pi qi) 3 = false →
      ∀ w1 < 3, ∀ w2 < 3, (w1 + w2) % 3 = cspec pi qi →
        wits.any (checkSW (subdivSpec cspec N pi qi w1 w2) (m_fn w1 w2)) = true) :
    ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  obtain ⟨pi, hpiL, hpi_eq⟩ := mem_list_idx u₂ hpL
  obtain ⟨qi, hqiL, hqi_eq⟩ := mem_list_idx u₂ hqL
  have hpi : pi < N := hlen ▸ hpiL
  have hqi : qi < N := hlen ▸ hqiL
  have hpq_ne : pi ≠ qi := fun e => hpq (hpi_eq ▸ hqi_eq ▸ congrArg (nthV u₂ l) e)
  have hG'pq : (restrictAddEdge G (U.erase u₂) p q hpq).Adj (nthV u₂ l pi) (nthV u₂ l qi) := by
    rw [hpi_eq, hqi_eq]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hcs_ne3 : cspec pi qi ≠ 3 := fun e => (hG'_adj pi hpi qi hqi hpq_ne).2 e hG'pq
  have hcs_lt3 : cspec pi qi < 3 := by have := hcs_le3 pi hpi qi hqi; omega
  have hw'_pq : addEdgeWeight w p q (w s(p, u₂) + w s(u₂, q)) s(p, q) =
      c' * (cspec pi qi : ZMod 3) := by
    have h1 := ((hG'_adj pi hpi qi hqi hpq_ne).1 hcs_lt3).2
    rwa [hpi_eq, hqi_eq] at h1
  let w1 := (c' * w s(p, u₂)).val
  let w2 := (c' * w s(u₂, q)).val
  have hw_mod : (w1 + w2) % 3 = cspec pi qi := by
    refine nat_lt3_eqSW (Nat.mod_lt _ (by decide)) hcs_lt3 ?_
    rw [zmod3_cast_mod (ZMod.val_lt _) (ZMod.val_lt _), ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ← mul_add]
    have hadd : w s(p, u₂) + w s(u₂, q) = c' * (cspec pi qi : ZMod 3) := by
      simpa [addEdgeWeight] using hw'_pq
    rw [hadd, zmod3_inv_mulSW hc']
  let vtx := nthV u₂ (l ++ [u₂])
  have hnd_all : (l ++ [u₂]).Nodup := nodup_snocV hnd hu₂_not
  have hlen_all : (l ++ [u₂]).length = N + 1 := by simp [hlen]
  have hinj : ∀ i < N + 1, ∀ j < N + 1, vtx i = vtx j → i = j := by
    intro i hi j hj heq
    exact nthV_inj u₂ hnd_all i (hlen_all ▸ hi) j (hlen_all ▸ hj) heq
  have hvtxU : ∀ k < N + 1, vtx k ∈ U := by
    intro k hk
    dsimp only [vtx]
    have hmem := nthV_mem u₂ (l := l ++ [u₂]) (hlen_all ▸ hk)
    rw [List.mem_append, List.mem_singleton] at hmem
    exact hmem.elim (hlU _) (fun e => e.symm ▸ hu₂U)
  have vtx_lt : ∀ k < N, vtx k = nthV u₂ l k := fun k hk => nthV_append_left u₂ (hlen ▸ hk)
  have vtx_N : vtx N = u₂ := hlen ▸ nthV_append_last u₂ u₂ l
  have hbeq_pq : Nat.beq pi qi = false := by
    cases h : Nat.beq pi qi
    · rfl
    · exact (hpq_ne (Nat.beq_eq.mp h)).elim
  have hbeq_cs : Nat.beq (cspec pi qi) 3 = false := by
    cases h : Nat.beq (cspec pi qi) 3
    · rfl
    · exact (hcs_ne3 (Nat.beq_eq.mp h)).elim
  have hany := hcov pi hpi qi hqi hbeq_pq hbeq_cs w1 (ZMod.val_lt _) w2 (ZMod.val_lt _) hw_mod
  refine sound_checkSW_list hno hc' hinj hvtxU hm_le (fun i hi j hj hlt => ?_) hval hany
  unfold subdivSpec at hlt ⊢
  split_ifs at hlt ⊢ with hb1 hb2 hb3 hb4
  · rcases pair_beq_iff.mp hb1 with ⟨hip, hjN⟩ | ⟨hiN, hjp⟩
    · rw [hip, hjN, vtx_lt pi hpi, hpi_eq, vtx_N]
      exact ⟨hup.symm, by simp only [w1, ZMod.natCast_zmod_val]; exact (zmod3_inv_mulSW hc').symm⟩
    · rw [hiN, hjp, vtx_N, vtx_lt pi hpi, hpi_eq]
      refine ⟨hup, ?_⟩
      rw [Sym2.eq_swap]; simp only [w1, ZMod.natCast_zmod_val]; exact (zmod3_inv_mulSW hc').symm
  · rcases pair_beq_iff.mp hb2 with ⟨hiq, hjN⟩ | ⟨hiN, hjq⟩
    · rw [hiq, hjN, vtx_lt qi hqi, hqi_eq, vtx_N]
      refine ⟨huq.symm, ?_⟩
      rw [Sym2.eq_swap]; simp only [w2, ZMod.natCast_zmod_val]; exact (zmod3_inv_mulSW hc').symm
    · rw [hiN, hjq, vtx_N, vtx_lt qi hqi, hqi_eq]
      exact ⟨huq, by simp only [w2, ZMod.natCast_zmod_val]; exact (zmod3_inv_mulSW hc').symm⟩
  · omega
  · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hb4
    change i + 1 ≤ N ∧ j + 1 ≤ N at hb4
    have hiN : i < N := by omega
    have hjN : j < N := by omega
    have hij : i ≠ j := fun e => by subst e; rw [hcs_diag i hiN] at hlt; omega
    have hnot_pq : ¬ ((i = pi ∧ j = qi) ∨ (i = qi ∧ j = pi)) := fun hp => hb3 (pair_beq_iff.mpr hp)
    obtain ⟨hG'ij, hw'ij⟩ := (hG'_adj i hiN j hjN hij).1 hlt
    rw [← vtx_lt i hiN, ← vtx_lt j hjN] at hG'ij hw'ij
    have hsym_ne : s(vtx i, vtx j) ≠ s(p, q) := by
      rw [ ← hpi_eq, ← hqi_eq, ← vtx_lt pi hpi, ← vtx_lt qi hqi, ne_eq, Sym2.eq_iff]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hnot_pq (Or.inl ⟨hinj i hi pi (by omega) h1, hinj j hj qi (by omega) h2⟩)
      · exact hnot_pq (Or.inr ⟨hinj i hi qi (by omega) h1, hinj j hj pi (by omega) h2⟩)
    have hGij : G.Adj (vtx i) (vtx j) := by
      rcases hG'ij with ⟨_, _, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h
      · exact (hsym_ne (by rw [h1, h2])).elim
      · exact (hsym_ne (by rw [h1, h2, Sym2.eq_swap])).elim
    simp only [addEdgeWeight, hsym_ne, ↓reduceIte] at hw'ij
    exact ⟨hGij, hw'ij⟩
  · omega

private lemma core4_H_adj {V : Type*} {H : SimpleGraph V} {w' : Sym2 V → ZMod 3}
    {q₁ q₂ h₁ h₂ d : V} {c' : ZMod 3} {isK4 : Bool}
    (hq₁₂ : if isK4 then H.Adj q₁ q₂ ∧ w' s(q₁, q₂) = 0 else ¬ H.Adj q₁ q₂)
    (hh₁₂ : H.Adj h₁ h₂) (hwh : w' s(h₁, h₂) = 0)
    (h11 : H.Adj q₁ h₁) (h12 : H.Adj q₁ h₂) (h21 : H.Adj q₂ h₁) (h22 : H.Adj q₂ h₂)
    (hw11 : w' s(q₁, h₁) = c') (hw12 : w' s(q₁, h₂) = c')
    (hw21 : w' s(q₂, h₁) = c') (hw22 : w' s(q₂, h₂) = c') :
    let l := [q₁, q₂, h₁, h₂]
    let cspec := if isK4 then coreKSW else coreDSW
    ∀ i < 4, ∀ j < 4, i ≠ j →
      (cspec i j < 3 → H.Adj (nthV d l i) (nthV d l j) ∧
        w' s(nthV d l i, nthV d l j) = c' * (cspec i j : ZMod 3)) ∧
      (cspec i j = 3 → ¬ H.Adj (nthV d l i) (nthV d l j)) := by
  intro l cspec i hi j hj hij
  match i, j with
  | 0, 1 =>
    cases isK4 <;> simp only [cspec, l, nthV, coreDSW, coreKSW, Bool.false_eq_true,
      ↓reduceIte] at hq₁₂ ⊢
    · exact ⟨fun h => by omega, fun _ => hq₁₂⟩
    · exact ⟨fun _ => ⟨hq₁₂.1, by simp [hq₁₂.2]⟩, fun h => by omega⟩
  | 1, 0 =>
    cases isK4 <;> simp only [cspec, l, nthV, coreDSW, coreKSW, Bool.false_eq_true,
      ↓reduceIte] at hq₁₂ ⊢
    · exact ⟨fun h => by omega, fun _ ha => hq₁₂ ha.symm⟩
    · exact ⟨fun _ => ⟨hq₁₂.1.symm, by rw [Sym2.eq_swap, hq₁₂.2]; simp⟩, fun h => by omega⟩
  | 2, 3 =>
    cases isK4 <;> exact ⟨fun _ => ⟨hh₁₂, by simp [cspec, l, nthV, coreDSW, coreKSW, hwh]⟩,
      fun h => by simp [cspec, coreDSW, coreKSW] at h⟩
  | 3, 2 =>
    cases isK4 <;> exact ⟨fun _ => ⟨hh₁₂.symm,
      by simp [cspec, l, nthV, coreDSW, coreKSW, Sym2.eq_swap, hwh]⟩,
      fun h => by simp [cspec, coreDSW, coreKSW] at h⟩
  | 0, 2 =>
    cases isK4 <;> exact ⟨fun _ => ⟨h11, by simp [cspec, l, nthV, coreDSW, coreKSW, hw11]⟩,
      fun h => by simp [cspec, coreDSW, coreKSW] at h⟩
  | 2, 0 =>
    cases isK4 <;> exact ⟨fun _ => ⟨h11.symm,
      by simp [cspec, l, nthV, coreDSW, coreKSW, Sym2.eq_swap, hw11]⟩,
      fun h => by simp [cspec, coreDSW, coreKSW] at h⟩
  | 0, 3 =>
    cases isK4 <;> exact ⟨fun _ => ⟨h12, by simp [cspec, l, nthV, coreDSW, coreKSW, hw12]⟩,
      fun h => by simp [cspec, coreDSW, coreKSW] at h⟩
  | 3, 0 =>
    cases isK4 <;> exact ⟨fun _ => ⟨h12.symm,
      by simp [cspec, l, nthV, coreDSW, coreKSW, Sym2.eq_swap, hw12]⟩,
      fun h => by simp [cspec, coreDSW, coreKSW] at h⟩
  | 1, 2 =>
    cases isK4 <;> exact ⟨fun _ => ⟨h21, by simp [cspec, l, nthV, coreDSW, coreKSW, hw21]⟩,
      fun h => by simp [cspec, coreDSW, coreKSW] at h⟩
  | 2, 1 =>
    cases isK4 <;> exact ⟨fun _ => ⟨h21.symm,
      by simp [cspec, l, nthV, coreDSW, coreKSW, Sym2.eq_swap, hw21]⟩,
      fun h => by simp [cspec, coreDSW, coreKSW] at h⟩
  | 1, 3 =>
    cases isK4 <;> exact ⟨fun _ => ⟨h22, by simp [cspec, l, nthV, coreDSW, coreKSW, hw22]⟩,
      fun h => by simp [cspec, coreDSW, coreKSW] at h⟩
  | 3, 1 =>
    cases isK4 <;> exact ⟨fun _ => ⟨h22.symm,
      by simp [cspec, l, nthV, coreDSW, coreKSW, Sym2.eq_swap, hw22]⟩,
      fun h => by simp [cspec, coreDSW, coreKSW] at h⟩
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact (hij rfl).elim
  | _ + 4, _ => omega
  | _, _ + 4 => omega

private lemma coreP_H_adj {V : Type*} {H : SimpleGraph V} {w' : Sym2 V → ZMod 3}
    {q₁ q₂ h₁ h₂ pr d : V} {c' : ZMod 3}
    (hnq : ¬ H.Adj q₁ q₂) (hh₁₂ : H.Adj h₁ h₂) (hwh : w' s(h₁, h₂) = 0)
    (hpq₁ : H.Adj pr q₁) (hwp1 : w' s(pr, q₁) = 0)
    (hpq₂ : H.Adj pr q₂) (hwp2 : w' s(pr, q₂) = 0)
    (hnph₁ : ¬ H.Adj pr h₁) (hnph₂ : ¬ H.Adj pr h₂)
    (h11 : H.Adj q₁ h₁) (h12 : H.Adj q₁ h₂) (h21 : H.Adj q₂ h₁) (h22 : H.Adj q₂ h₂)
    (hw11 : w' s(q₁, h₁) = c') (hw12 : w' s(q₁, h₂) = c')
    (hw21 : w' s(q₂, h₁) = c') (hw22 : w' s(q₂, h₂) = c') :
    let l := [q₁, q₂, h₁, h₂, pr]
    ∀ i < 5, ∀ j < 5, i ≠ j →
      (corePSW i j < 3 → H.Adj (nthV d l i) (nthV d l j) ∧
        w' s(nthV d l i, nthV d l j) = c' * (corePSW i j : ZMod 3)) ∧
      (corePSW i j = 3 → ¬ H.Adj (nthV d l i) (nthV d l j)) := by
  intro l i hi j hj hij
  match i, j with
  | 0, 1 => exact ⟨fun h => by simp [corePSW] at h, fun _ => hnq⟩
  | 1, 0 => exact ⟨fun h => by simp [corePSW] at h, fun _ ha => hnq ha.symm⟩
  | 4, 2 => exact ⟨fun h => by simp [corePSW] at h, fun _ => hnph₁⟩
  | 2, 4 => exact ⟨fun h => by simp [corePSW] at h, fun _ ha => hnph₁ ha.symm⟩
  | 4, 3 => exact ⟨fun h => by simp [corePSW] at h, fun _ => hnph₂⟩
  | 3, 4 => exact ⟨fun h => by simp [corePSW] at h, fun _ ha => hnph₂ ha.symm⟩
  | 2, 3 => exact ⟨fun _ => ⟨hh₁₂, by simp [l, nthV, corePSW, hwh]⟩,
      fun h => by simp [corePSW] at h⟩
  | 3, 2 => exact ⟨fun _ => ⟨hh₁₂.symm, by simp [l, nthV, corePSW, Sym2.eq_swap, hwh]⟩,
      fun h => by simp [corePSW] at h⟩
  | 4, 0 => exact ⟨fun _ => ⟨hpq₁, by simp [l, nthV, corePSW, hwp1]⟩,
      fun h => by simp [corePSW] at h⟩
  | 0, 4 => refine ⟨fun _ => ⟨hpq₁.symm, ?_⟩, fun h => by simp [corePSW] at h⟩
            simp only [l, nthV, corePSW]; rw [Sym2.eq_swap, hwp1]; simp
  | 4, 1 => exact ⟨fun _ => ⟨hpq₂, by simp [l, nthV, corePSW, hwp2]⟩,
      fun h => by simp [corePSW] at h⟩
  | 1, 4 => refine ⟨fun _ => ⟨hpq₂.symm, ?_⟩, fun h => by simp [corePSW] at h⟩
            simp only [l, nthV, corePSW]; rw [Sym2.eq_swap, hwp2]; simp
  | 0, 2 => exact ⟨fun _ => ⟨h11, by simp [l, nthV, corePSW, hw11]⟩,
      fun h => by simp [corePSW] at h⟩
  | 2, 0 => exact ⟨fun _ => ⟨h11.symm, by simp [l, nthV, corePSW, Sym2.eq_swap, hw11]⟩,
      fun h => by simp [corePSW] at h⟩
  | 0, 3 => exact ⟨fun _ => ⟨h12, by simp [l, nthV, corePSW, hw12]⟩,
      fun h => by simp [corePSW] at h⟩
  | 3, 0 => exact ⟨fun _ => ⟨h12.symm, by simp [l, nthV, corePSW, Sym2.eq_swap, hw12]⟩,
      fun h => by simp [corePSW] at h⟩
  | 1, 2 => exact ⟨fun _ => ⟨h21, by simp [l, nthV, corePSW, hw21]⟩,
      fun h => by simp [corePSW] at h⟩
  | 2, 1 => exact ⟨fun _ => ⟨h21.symm, by simp [l, nthV, corePSW, Sym2.eq_swap, hw21]⟩,
      fun h => by simp [corePSW] at h⟩
  | 1, 3 => exact ⟨fun _ => ⟨h22, by simp [l, nthV, corePSW, hw22]⟩,
      fun h => by simp [corePSW] at h⟩
  | 3, 1 => exact ⟨fun _ => ⟨h22.symm, by simp [l, nthV, corePSW, Sym2.eq_swap, hw22]⟩,
      fun h => by simp [corePSW] at h⟩
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => exact (hij rfl).elim
  | _ + 5, _ => omega
  | _, _ + 5 => omega

private lemma degIn_le_two_of_sub_pair {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S : Finset V} {z a b : V}
    (hsub : S.filter (H.Adj z) ⊆ ({a, b} : Finset V)) : degIn H S z ≤ 2 := by
  calc degIn H S z = (S.filter (H.Adj z)).card := rfl
    _ ≤ ({a, b} : Finset V).card := Finset.card_le_card hsub
    _ ≤ ({b} : Finset V).card + 1 := Finset.card_insert_le a {b}
    _ = 2 := by simp

private lemma subdiv_escapingCore_discharge {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {U : Finset V} {m₀ : V → ℕ} {v u₂ p q r : V} (hpq : p ≠ q)
    (hno : NoZeroEdgeCycle G w) (hvU : v ∈ U) (hu₂U : u₂ ∈ U)
    (hpE : p ∈ U.erase u₂) (hqE : q ∈ U.erase u₂)
    (hup : G.Adj u₂ p) (huq : G.Adj u₂ q) (hnadj : ¬ G.Adj p q)
    (honly : ∀ z ∈ U, G.Adj u₂ z → z = p ∨ z = q)
    (hm₀_u₂ : 2 ≤ m₀ u₂) (hm₀_v : 2 ≤ m₀ v)
    (hm₀_ge : ∀ u ∈ U, 4 - degIn G U u ≤ m₀ u)
    (hv_nz : u₂ = v → w s(p, u₂) ≠ 0)
    (hcore : EscapingCore (restrictAddEdge G (U.erase u₂) p q hpq)
      (addEdgeWeight w p q (w s(p, u₂) + w s(u₂, q))) (U.erase u₂) r) :
    ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  let S := U.erase u₂
  let H := restrictAddEdge G S p q hpq
  have hd3 := escapingCore_degIn_le_three hcore
  have hdeg_eq := degIn_smooth_deg2_eq hu₂U hpE hqE hpq hup huq hnadj honly
  have hm1 : ∀ z ∈ S, 1 ≤ m₀ z := fun z hz => by
    have h1 := hd3 z hz
    have h2 := hdeg_eq z hz
    have h3 := hm₀_ge z (Finset.mem_of_mem_erase hz)
    omega
  have hu₂_notS : u₂ ∉ S := fun h => (Finset.mem_erase.mp h).1 rfl
  rcases hcore with hD | hK | hP
  · rcases hD with ⟨q₁, q₂, h₁, h₂, hnd, hS_eq, _, hnq, hh₁₂, h11, h12, h21, h22, hwh,
      c', hc', hw11, hw12, hw21, hw22⟩
    let l := [q₁, q₂, h₁, h₂]
    have mem_iff : ∀ z, z ∈ S ↔ z ∈ l := fun z => by simp [S, hS_eq, l]
    have hd_q1 : degIn H S q₁ ≤ 2 := degIn_le_two_of_sub_pair H (a := h₁) (b := h₂) fun z hz => by
      obtain ⟨hzS, hadj⟩ := Finset.mem_filter.mp hz
      rw [mem_iff] at hzS
      simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hzS
      rcases hzS with rfl | rfl | rfl | rfl
      · exact (H.loopless.irrefl _ hadj).elim
      · exact (hnq hadj).elim
      · simp
      · simp
    have hd_q2 : degIn H S q₂ ≤ 2 := degIn_le_two_of_sub_pair H (a := h₁) (b := h₂) fun z hz => by
      obtain ⟨hzS, hadj⟩ := Finset.mem_filter.mp hz
      rw [mem_iff] at hzS
      simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hzS
      rcases hzS with rfl | rfl | rfl | rfl
      · exact (hnq hadj.symm).elim
      · exact (H.loopless.irrefl _ hadj).elim
      · simp
      · simp
    refine subdiv_core_close (N := 4) (l := l) (cspec := coreDSW) (m_fn := fun _ _ => mSubdivD)
      hpq hno hc' hu₂U (fun hm => hu₂_notS ((mem_iff u₂).mpr hm)) hup huq rfl hnd
      (fun z hz => Finset.mem_of_mem_erase ((mem_iff z).mpr hz))
      ((mem_iff p).mp hpE) ((mem_iff q).mp hqE)
      (fun i hi => by match i with | 0 | 1 | 2 | 3 => rfl)
      (fun i hi j hj => by
        match i, j with
        | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 |
          2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => decide)
      (core4_H_adj (isK4 := false) (by simpa using hnq) hh₁₂ hwh h11 h12 h21 h22
        hw11 hw12 hw21 hw22)
      (fun k hk => ?_) witsSubdivD_v (fun pi hpi qi hqi hbp hbc w1 hw1 w2 hw2 hmod => ?_)
    · dsimp only [H, S] at hd_q1 hd_q2
      match k with
      | 0 =>
        have hq1S : q₁ ∈ S := (mem_iff q₁).mpr (by simp [l])
        have h1 := hdeg_eq q₁ hq1S; have h2 := hm₀_ge q₁ (Finset.mem_of_mem_erase hq1S)
        change 2 ≤ m₀ q₁; omega
      | 1 =>
        have hq2S : q₂ ∈ S := (mem_iff q₂).mpr (by simp [l])
        have h1 := hdeg_eq q₂ hq2S; have h2 := hm₀_ge q₂ (Finset.mem_of_mem_erase hq2S)
        change 2 ≤ m₀ q₂; omega
      | 2 => exact hm1 h₁ ((mem_iff h₁).mpr (by simp [l]))
      | 3 => exact hm1 h₂ ((mem_iff h₂).mpr (by simp [l]))
      | 4 => exact hm₀_u₂
    · have h := (allN4_iff _).mp ((allN4_iff _).mp subdivD_ok pi hpi) qi hqi
      rw [hbp, hbc, Bool.false_or, Bool.false_or] at h
      have h2 := (allN3_iff _).mp ((allN3_iff _).mp h w1 hw1) w2 hw2
      have hm : Nat.beq (Nat.mod (Nat.add w1 w2) 3) (coreDSW pi qi) = true := Nat.beq_eq.mpr hmod
      rw [hm] at h2; simpa using h2
  · rcases hK with ⟨q₁, q₂, h₁, h₂, hnd, hS_eq, _, hq₁₂, hh₁₂, h11, h12, h21, h22,
      hwq, hwh, c', hc', hw11, hw12, hw21, hw22⟩
    let l := [q₁, q₂, h₁, h₂]
    have mem_iff : ∀ z, z ∈ S ↔ z ∈ l := fun z => by simp [S, hS_eq, l]
    have hex_vi : ∃ vi < 4,
        (u₂ ≠ v → nthV u₂ (l ++ [u₂]) vi = v) := by
      by_cases huv : u₂ = v
      · exact ⟨0, by decide, fun h => (h huv).elim⟩
      · have hvL : v ∈ l := (mem_iff v).mp (Finset.mem_erase.mpr ⟨Ne.symm huv, hvU⟩)
        obtain ⟨vi, hvi, hveq⟩ := mem_list_idx u₂ hvL
        exact ⟨vi, by simpa [l] using hvi, fun _ => (nthV_append_left u₂ hvi).trans hveq⟩
    obtain ⟨vi, hvi, hvi_spec⟩ := hex_vi
    refine subdiv_core_close (N := 4) (l := l) (cspec := coreKSW) (m_fn := mSubdivK vi)
      hpq hno hc' hu₂U (fun hm => hu₂_notS ((mem_iff u₂).mpr hm)) hup huq rfl hnd
      (fun z hz => Finset.mem_of_mem_erase ((mem_iff z).mpr hz))
      ((mem_iff p).mp hpE) ((mem_iff q).mp hqE)
      (fun i hi => by match i with | 0 | 1 | 2 | 3 => rfl)
      (fun i hi j hj => by
        match i, j with
        | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 |
          2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => decide)
      (core4_H_adj (isK4 := true) (by simp [hq₁₂, hwq]) hh₁₂ hwh h11 h12 h21 h22
        hw11 hw12 hw21 hw22)
      (fun k hk => ?_) witsSubdivK_v (fun pi hpi qi hqi hbp hbc w1 hw1 w2 hw2 hmod => ?_)
    · unfold mSubdivK
      split_ifs with hk4 h00 hk3
      · rw [Nat.beq_eq.mp hk4]; exact hm₀_u₂
      · simp only [Bool.and_eq_true, Nat.beq_eq] at h00
        have hw1_z : w s(p, u₂) = 0 := by
          have hcast : ((c' * w s(p, u₂)).val : ZMod 3) = 0 := by rw [h00.1.1]; simp
          rw [ZMod.natCast_zmod_val] at hcast
          rw [← zmod3_inv_mulSW (a := w s(p, u₂)) hc', hcast, mul_zero]
        have huv : u₂ ≠ v := fun heq => hv_nz heq hw1_z
        rw [h00.2, hvi_spec huv]; exact hm₀_v
      · match k with
        | 0 => exact hm1 q₁ ((mem_iff q₁).mpr (by simp [l]))
        | 1 => exact hm1 q₂ ((mem_iff q₂).mpr (by simp [l]))
        | 2 => exact hm1 h₁ ((mem_iff h₁).mpr (by simp [l]))
        | 3 => exact hm1 h₂ ((mem_iff h₂).mpr (by simp [l]))
        | 4 => exact (hk4 rfl).elim
      · exact Nat.zero_le _
    · have h := (allN4_iff _).mp ((allN4_iff _).mp ((allN4_iff _).mp subdivK_ok vi hvi)
        pi hpi) qi hqi
      rw [hbp, hbc, Bool.false_or, Bool.false_or] at h
      have h2 := (allN3_iff _).mp ((allN3_iff _).mp h w1 hw1) w2 hw2
      have hm : Nat.beq (Nat.mod (Nat.add w1 w2) 3) (coreKSW pi qi) = true := Nat.beq_eq.mpr hmod
      rw [hm] at h2; simpa using h2
  · rcases hP with ⟨q₁, q₂, h₁, h₂, pr, hnd, hS_eq, _, hnq, hh₁₂, h11, h12, h21, h22,
      hpq₁, hpq₂, hnph₁, hnph₂, hwh, hwp1, hwp2, c', hc', hw11, hw12, hw21, hw22⟩
    let l := [q₁, q₂, h₁, h₂, pr]
    have mem_iff : ∀ z, z ∈ S ↔ z ∈ l := fun z => by simp [S, hS_eq, l]
    have hd_pr : degIn H S pr ≤ 2 := degIn_le_two_of_sub_pair H (a := q₁) (b := q₂) fun z hz => by
      obtain ⟨hzS, hadj⟩ := Finset.mem_filter.mp hz
      rw [mem_iff] at hzS
      simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hzS
      rcases hzS with rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact (hnph₁ hadj).elim
      · exact (hnph₂ hadj).elim
      · exact (H.loopless.irrefl _ hadj).elim
    refine subdiv_core_close (N := 5) (l := l) (cspec := corePSW) (m_fn := fun _ _ => mSubdivP)
      hpq hno hc' hu₂U (fun hm => hu₂_notS ((mem_iff u₂).mpr hm)) hup huq rfl hnd
      (fun z hz => Finset.mem_of_mem_erase ((mem_iff z).mpr hz))
      ((mem_iff p).mp hpE) ((mem_iff q).mp hqE)
      (fun i hi => by match i with | 0 | 1 | 2 | 3 | 4 => rfl)
      (fun i hi j hj => by
        match i, j with
        | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 |
          2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 |
          4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => decide)
      (coreP_H_adj hnq hh₁₂ hwh hpq₁ hwp1 hpq₂ hwp2 hnph₁ hnph₂ h11 h12 h21 h22
        hw11 hw12 hw21 hw22)
      (fun k hk => ?_) witsSubdivP_v (fun pi hpi qi hqi hbp hbc w1 hw1 w2 hw2 hmod => ?_)
    · match k with
      | 0 => exact hm1 q₁ ((mem_iff q₁).mpr (by simp [l]))
      | 1 => exact hm1 q₂ ((mem_iff q₂).mpr (by simp [l]))
      | 2 => exact hm1 h₁ ((mem_iff h₁).mpr (by simp [l]))
      | 3 => exact hm1 h₂ ((mem_iff h₂).mpr (by simp [l]))
      | 4 =>
        dsimp only [H, S] at hd_pr
        have hprS : pr ∈ S := (mem_iff pr).mpr (by simp [l])
        have h1 := hdeg_eq pr hprS; have h2 := hm₀_ge pr (Finset.mem_of_mem_erase hprS)
        change 2 ≤ m₀ pr; omega
      | 5 => exact hm₀_u₂
    · have h := (allN5_iff _).mp ((allN5_iff _).mp subdivP_ok pi hpi) qi hqi
      rw [hbp, hbc, Bool.false_or, Bool.false_or] at h
      have h2 := (allN3_iff _).mp ((allN3_iff _).mp h w1 hw1) w2 hw2
      have hm : Nat.beq (Nat.mod (Nat.add w1 w2) 3) (corePSW pi qi) = true := Nat.beq_eq.mpr hmod
      rw [hm] at h2; simpa using h2

private lemma deg2_nonadj_discharge
    {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U C : Finset V} {m₀ : V → ℕ} {v x y u₂ p q : V}
    {c : ZMod 3} (hpq : p ≠ q)
    (hIH : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj] (w' : Sym2 V → ZMod 3)
      (S : Finset V) (ms : V → ℕ),
      S.card < U.card → NoZeroEdgeCycle G' w' → IsConnSet G' S →
      (∀ u ∈ S, 4 ≤ degIn G' S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G' w' S ms ∨ ConfigC3 G' w' S ms ∨
        ∃ Vc r L f, EscapingCore G' w' Vc r ∧ PendantDecomp G' S Vc r L f)
    (hno : NoZeroEdgeCycle G w) (hvU : v ∈ U) (hCE : C = U.erase v)
    (hxC : x ∈ C) (hyC : y ∈ C) (hxy : x ≠ y) (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hc_ne : c ≠ 0) (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    (hu₂U : u₂ ∈ U) (hu₂_deg : degIn G U u₂ = 2) (hS_conn : IsConnSet G (U.erase u₂))
    (hpE : p ∈ U.erase u₂) (hqE : q ∈ U.erase u₂)
    (hup : G.Adj u₂ p) (huq : G.Adj u₂ q) (hnadj : ¬ G.Adj p q)
    (honly : ∀ z ∈ U, G.Adj u₂ z → z = p ∨ z = q)
    (hd2 : ∀ u ∈ U, 2 ≤ degIn G U u)
    (hvmax : ∀ u ∈ U, m₀ u ≤ m₀ v) (hm₀_ge : ∀ u ∈ U, 4 - degIn G U u ≤ m₀ u) :
    ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  have hm₀_u₂ : 2 ≤ m₀ u₂ := by have := hm₀_ge u₂ hu₂U; omega
  have hm₀_v : 2 ≤ m₀ v := le_trans hm₀_u₂ (hvmax u₂ hu₂U)
  have hv_nz : u₂ = v → w s(p, u₂) ≠ 0 := by
    intro huv; subst huv
    have hxU : x ∈ U := Finset.mem_of_mem_erase (hCE ▸ hxC)
    have hyU : y ∈ U := Finset.mem_of_mem_erase (hCE ▸ hyC)
    have hsub : ({x, y} : Finset V) ⊆ U.filter (G.Adj u₂) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hxU, hvx⟩
      · exact Finset.mem_filter.mpr ⟨hyU, hvy⟩
    have heq_f : ({x, y} : Finset V) = U.filter (G.Adj u₂) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hxy]; exact le_of_eq hu₂_deg)
    have hpF : p ∈ U.filter (G.Adj u₂) := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hpE, hup⟩
    rw [← heq_f, Finset.mem_insert, Finset.mem_singleton] at hpF
    rcases hpF with rfl | rfl
    · rw [Sym2.eq_swap, hwvx]; exact hc_ne
    · rw [Sym2.eq_swap, hwvy]; exact hc_ne
  rcases deg2_smooth_to_core hpq hIH hno hu₂U hS_conn hpE hqE hup huq hnadj honly hd2 hm₀_ge with
    hABC | ⟨r, hcore⟩
  · exact hABC
  · rcases subdiv_escapingCore_discharge hpq hno hvU hu₂U hpE hqE hup huq hnadj honly
        hm₀_u₂ hm₀_v hm₀_ge hv_nz hcore with hC2 | hC3
    · exact Or.inr (Or.inr (Or.inl hC2))
    · exact Or.inr (Or.inr (Or.inr hC3))

/-! ## 7. Two-Connected Vertex-Erase Reduction to `StalledC2` -/

private lemma exists_two_adj_in_erase_of_degIn_ge_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {z₀ : V}
    (hd2 : 2 ≤ degIn G U z₀) :
    ∃ a ∈ U.erase z₀, ∃ b ∈ U.erase z₀, a ≠ b ∧ G.Adj z₀ a ∧ G.Adj z₀ b := by
  have hlt : 1 < (U.filter (G.Adj z₀)).card := by
    unfold degIn at hd2; omega
  obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp hlt
  obtain ⟨haU, hza⟩ := Finset.mem_filter.mp haF
  obtain ⟨hbU, hzb⟩ := Finset.mem_filter.mp hbF
  exact ⟨a, Finset.mem_erase.mpr ⟨hza.ne', haU⟩,
    b, Finset.mem_erase.mpr ⟨hzb.ne', hbU⟩, hab, hza, hzb⟩

private lemma pendantDecomp_one_spec {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S Vc : Finset V} {r : V} {f : Fin (1 + 1) → V}
    (hd : PendantDecomp G S Vc r 1 f) :
    let leaf := f ⟨1, by decide⟩
    S = insert leaf Vc ∧ G.Adj r leaf ∧ ∀ u ∈ Vc, u ≠ r → ¬ G.Adj u leaf := by
  intro leaf
  rcases hd with ⟨hr_core, _, hf0, _, hS_eq, hno_cross, htail_adj⟩
  refine ⟨?_, ?_, fun u hu hur => hno_cross u hu hur ⟨1, by decide⟩ (by decide)⟩
  · ext z
    simp only [hS_eq, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert]
    constructor
    · rintro (hzV | ⟨i, rfl⟩)
      · exact Or.inr hzV
      · match i with
        | ⟨0, _⟩ => exact Or.inr (hf0.symm ▸ hr_core)
        | ⟨1, _⟩ => exact Or.inl rfl
    · rintro (rfl | hzV)
      · exact Or.inr ⟨⟨1, by decide⟩, rfl⟩
      · exact Or.inl hzV
  · rw [← hf0]
    exact (htail_adj 0 ⟨1, by decide⟩ (Or.inr (by decide))).mpr (Or.inl rfl)

private lemma two_conn_erase_reduce_to_stalled
    {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U : Finset V} {mz : V → ℕ} {z₀ : V}
    (hIH : ∀ (S : Finset V) (ms : V → ℕ),
      S.card < U.card → IsConnSet G S → (∀ u ∈ S, 4 ≤ degIn G S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G w S ms ∨ ConfigC3 G w S ms ∨
        ∃ Vc r L f, EscapingCore G w Vc r ∧ PendantDecomp G S Vc r L f)
    (hno : NoZeroEdgeCycle G w) (hz₀U : z₀ ∈ U)
    (hS_conn : IsConnSet G (U.erase z₀)) (hz₀_deg2 : 2 ≤ degIn G U z₀)
    (hz₀_max : ∀ u ∈ U, mz u ≤ mz z₀)
    (hdeg_mz : ∀ u ∈ U, 4 ≤ degIn G U u + mz u) :
    ConfigA U mz ∨ ConfigB U mz ∨ ConfigC2 G w U mz ∨ ConfigC3 G w U mz ∨
      EscapingCore G w U z₀ ∨ StalledC2 G w mz z₀ (U.erase z₀) := by
  let S := U.erase z₀
  let m' : V → ℕ := fun u => if G.Adj z₀ u then mz u + 1 else mz u
  have hS_sub : S ⊆ U.erase z₀ := Finset.Subset.refl S
  have hS_lt : S.card < U.card := by
    dsimp only [S]
    have her := Finset.card_erase_of_mem hz₀U
    have hpos := Finset.card_pos.mpr ⟨z₀, hz₀U⟩
    omega
  have hdegS : ∀ u ∈ S, 4 ≤ degIn G S u + m' u := fun u hu => by
    dsimp only [S, m']
    rw [degIn_erase_add_ite G hz₀U hu mz]
    exact hdeg_mz u (Finset.mem_of_mem_erase hu)
  obtain ⟨a, haS, b, hbS, hab, hza, hzb⟩ := exists_two_adj_in_erase_of_degIn_ge_two hz₀_deg2
  rcases hIH S m' hS_lt hS_conn hdegS with hA | hB | hC2 | hC3 | ⟨Vc, r, L, f, hcore, hd⟩
  · rcases lift_configA hz₀U hz₀_max hS_sub hA with hA' | hB'
    · exact Or.inl hA'
    · exact Or.inr (Or.inl hB')
  · rcases lift_configB hno hz₀U hz₀_max hS_sub hS_conn hB with hB' | hC2'
    · exact Or.inr (Or.inl hB')
    · exact Or.inr (Or.inr (Or.inl hC2'))
  · rcases lift_configC2 hno hz₀U hz₀_max hS_sub hC2 with hC2' | hC3' | hst
    · exact Or.inr (Or.inr (Or.inl hC2'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hC3')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hst))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (lift_configC3 hno hz₀U hz₀_max hS_sub hC3))))
  · by_cases hL0 : L = 0
    · subst hL0
      have hSVc := pendantDecomp_zero_eq hd
      rcases escapingCore_L0_single_comp (hSVc ▸ hcore) hz₀U rfl ⟨a, haS, hza⟩
          hno hz₀_max hdegS with
        hA' | hB' | hC2' | hC3' | hEsc | ⟨r', _, _, _, honly⟩
      · exact Or.inl hA'
      · exact Or.inr (Or.inl hB')
      · exact Or.inr (Or.inr (Or.inl hC2'))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hC3')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEsc))))
      · exact (hab ((honly a haS hza).trans (honly b hbS hzb).symm)).elim
    · by_cases hL1 : L = 1
      · subst hL1
        let leaf := f ⟨1, by decide⟩
        by_cases hadj_l : G.Adj z₀ leaf
        · obtain ⟨hS_ins, hr_leaf, hleaf_only⟩ := pendantDecomp_one_spec hd
          have hexV : ∃ z ∈ Vc, G.Adj z₀ z := by
            by_cases hal : a = leaf
            · have hbl : b ≠ leaf := fun h => hab (hal.trans h.symm)
              have hbI : b ∈ insert leaf Vc := hS_ins ▸ hbS
              exact ⟨b, (Finset.mem_insert.mp hbI).resolve_left hbl, hzb⟩
            · have haI : a ∈ insert leaf Vc := hS_ins ▸ haS
              exact ⟨a, (Finset.mem_insert.mp haI).resolve_left hal, hza⟩
          rcases escapingCore_L1_multi_hit hcore (leaf_notMem_core (by decide) hd)
              hS_ins hr_leaf hleaf_only hz₀U hS_sub hadj_l hexV hno hz₀_max hdegS with
            hB' | hC2' | hC3'
          · exact Or.inr (Or.inl hB')
          · exact Or.inr (Or.inr (Or.inl hC2'))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hC3')))
        · exact Or.inr (Or.inl (pendant_not_adj_leaf (by decide) hd hS_sub hz₀U
            hz₀_max hdegS hadj_l))
      · have hL2 : 2 ≤ L := by omega
        let idxL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
        let idxPrev : Fin (L + 1) := ⟨L - 1, by omega⟩
        let leaf := f idxL
        let prev := f idxPrev
        by_cases hadj_l : G.Adj z₀ leaf
        · by_cases hadj_p : G.Adj z₀ prev
          · have hf0 : f 0 = r := hd.2.2.1; subst hf0
            obtain ⟨hleafS, hleaf_not, hleaf_deg⟩ := degIn_leaf_eq_one (by omega) hd
            change degIn G S leaf = 1 at hleaf_deg
            have hm_leaf : 2 ≤ mz leaf := by
              have h4 := hdegS leaf hleafS
              change 4 ≤ degIn G S leaf +
                (if G.Adj z₀ leaf then mz leaf + 1 else mz leaf) at h4
              simp only [hleaf_deg, hadj_l, ↓reduceIte] at h4; omega
            have hm_z0 : 2 ≤ mz z₀ :=
              le_trans hm_leaf (hz₀_max leaf (Finset.mem_of_mem_erase hleafS))
            have hlp_ne : leaf ≠ prev := fun heq => by
              have hv := congrArg Fin.val (hd.2.1 heq); simp only [idxL, idxPrev] at hv; omega
            have hprev_leaf : G.Adj prev leaf :=
              (hd.2.2.2.2.2.2 idxPrev idxL (Or.inr (by simp [idxL]; omega))).mpr
                (Or.inl (by simp [idxPrev, idxL]; omega))
            have h0P : (0 : Fin (L + 1)).val ≤ idxPrev.val := by simp
            let P_tail : G.Walk prev (f 0) := (tailPath hd 0 idxPrev h0P).reverse
            rcases escapingCore_tail_adj_prev_all_hit hcore (core_subset hd) hleafS hleaf_not
                (tail_mem hd idxPrev) (hd.2.2.2.1 idxPrev (by simp [idxPrev]; omega)) hlp_ne
                hz₀U hS_sub hadj_l hadj_p hprev_leaf hm_leaf hm_z0 P_tail
                (tailPath_reverse_isPath hd 0 idxPrev h0P)
                (fun z hz => by
                  obtain ⟨k, _, rfl⟩ := (mem_tailPath_reverse_support hd 0 idxPrev h0P z).mp hz
                  exact tail_mem hd k)
                (fun z hz hzV => by
                  obtain ⟨k, _, rfl⟩ := (mem_tailPath_reverse_support hd 0 idxPrev h0P z).mp hz
                  by_cases hk0 : k.val = 0
                  · exact congrArg f (Fin.ext hk0)
                  · exact (hd.2.2.2.1 k hk0 hzV).elim)
                (fun hz => by
                  obtain ⟨k, ⟨_, hkle⟩, hkl⟩ :=
                    (mem_tailPath_reverse_support hd 0 idxPrev h0P leaf).mp hz
                  have hv := congrArg Fin.val (hd.2.1 hkl)
                  simp only [idxPrev, idxL] at hkle hv; omega)
                (fun u hu hur => by
                  rw [← degIn_core_nonroot hd hu hur]; exact hdegS u (core_subset hd hu))
                hno with hC2' | hC3'
            · exact Or.inr (Or.inr (Or.inl hC2'))
            · exact Or.inr (Or.inr (Or.inr (Or.inl hC3')))
          · have hex : ∃ z ∈ S, z ≠ leaf ∧ G.Adj z₀ z := by
              by_cases hal : a = leaf
              · exact ⟨b, hbS, fun h => hab (hal.trans h.symm), hzb⟩
              · exact ⟨a, haS, hal, hza⟩
            exact Or.inr (Or.inr (Or.inl (pendant_skip_prev_configC2 hL2 hd
              (escapingCore_isConnSet hcore).1 hS_sub hz₀U hz₀_max hdegS hno
              hadj_l hadj_p hex)))
        · exact Or.inr (Or.inl (pendant_not_adj_leaf (by omega) hd hS_sub hz₀U
            hz₀_max hdegS hadj_l))

/-! ## 8. Degree-2 Triangle Discharge (`G.Adj p q`) -/

private lemma not_mem_isPath_of_unique_adj {V : Type*} {G : SimpleGraph V}
    {A : Finset V} {u₂ y' a b : V} (P : G.Walk a b) (hP : P.IsPath)
    (ha : a ≠ u₂) (hb : b ≠ u₂) (hPA : ∀ z ∈ P.support, z ∈ A)
    (honly : ∀ z ∈ A, G.Adj u₂ z → z = y') : u₂ ∉ P.support := by
  induction P with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton]
    exact ha.symm
  | @cons a d b hadj P' ih =>
    obtain ⟨hP', ha_not⟩ := (Walk.cons_isPath_iff hadj P').mp hP
    simp only [Walk.support_cons, List.mem_cons, not_or]
    refine ⟨ha.symm, ?_⟩
    by_cases hdu : d = u₂
    · subst hdu
      cases P' with
      | nil => exact (hb rfl).elim
      | @cons _ e _ hadj2 R =>
        have ha_eq : a = y' := honly a (hPA a (by simp)) hadj.symm
        have he_eq : e = y' := honly e (hPA e (by simp)) hadj2
        have he_mem : e ∈ (Walk.cons hadj2 R).support :=
          List.mem_cons_of_mem _ R.start_mem_support
        exact (ha_not (ha_eq.trans he_eq.symm ▸ he_mem)).elim
    · exact ih hP' hdu hb (fun z hz => hPA z (List.mem_cons_of_mem _ hz))

private lemma isConnSet_erase_of_unique_adj {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V} {u₂ y' : V}
    (hconn : IsConnSet G A) (hy' : y' ∈ A.erase u₂)
    (honly : ∀ z ∈ A, G.Adj u₂ z → z = y') : IsConnSet G (A.erase u₂) := by
  refine ⟨⟨y', hy'⟩, fun a ha b hb => ?_⟩
  obtain ⟨ha_ne, haA⟩ := Finset.mem_erase.mp ha
  obtain ⟨hb_ne, hbA⟩ := Finset.mem_erase.mp hb
  obtain ⟨P, hP, hPA⟩ := hconn.2 a haA b hbA
  have hnot := not_mem_isPath_of_unique_adj P hP ha_ne hb_ne hPA honly
  exact ⟨P, hP, fun z hz => Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hz), hPA z hz⟩⟩

private lemma exists_unique_neighbor_of_degIn_one {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {y' : V}
    (hd1 : degIn G T y' = 1) :
    ∃ q' ∈ T.erase y', G.Adj y' q' ∧ ∀ z ∈ T, G.Adj y' z → z = q' := by
  unfold degIn at hd1
  obtain ⟨q', hfilt⟩ := Finset.card_eq_one.mp hd1
  have hqF : q' ∈ T.filter (G.Adj y') := hfilt ▸ Finset.mem_singleton_self q'
  obtain ⟨hqT, hyq⟩ := Finset.mem_filter.mp hqF
  refine ⟨q', Finset.mem_erase.mpr ⟨hyq.ne', hqT⟩, hyq, fun z hzT hadj => ?_⟩
  have hzF : z ∈ T.filter (G.Adj y') := Finset.mem_filter.mpr ⟨hzT, hadj⟩
  rwa [hfilt, Finset.mem_singleton] at hzF

private lemma zmod3_cdSW (a₁ a₂ b₁ b₂ t : ZMod 3) (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    t = a₁ + b₁ ∨ t = a₁ + b₂ ∨ t = a₂ + b₁ ∨ t = a₂ + b₂ := by
  revert a₁ a₂ b₁ b₂ t; decide +kernel

private lemma glue_two_paths_configC3 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U S₁ S₂ : Finset V} {m : V → ℕ}
    {a hub b : V} (hS₁ : S₁ ⊆ U) (hS₂ : S₂ ⊆ U)
    (hinter : ∀ z, z ∈ S₁ → z ∈ S₂ → z = hub)
    (ha : a ∈ S₁) (hb : b ∈ S₂) (hab : a ≠ b) (hma : 1 ≤ m a) (hmb : 1 ≤ m b)
    (h1 : HasTwoPathWeights G w S₁ a hub) (h2 : HasTwoPathWeights G w S₂ hub b) :
    ConfigC3 G w U m := by
  rcases h1 with ⟨P₁, P₂, hP₁, hP₂, hP₁S, hP₂S, hneP⟩
  rcases h2 with ⟨Q₁, Q₂, hQ₁, hQ₂, hQ₁S, hQ₂S, hneQ⟩
  have build : ∀ {P : G.Walk a hub} {Q : G.Walk hub b}, P.IsPath → Q.IsPath →
      (∀ z ∈ P.support, z ∈ S₁) → (∀ z ∈ Q.support, z ∈ S₂) →
      (P.append Q).IsPath ∧ ∀ z ∈ (P.append Q).support, z ∈ U := by
    intro P Q hP hQ hPS hQS
    refine ⟨isPath_append_of_inter hP hQ (fun z hzP hzQ => hinter z (hPS z hzP) (hQS z hzQ)),
      fun z hz => ?_⟩
    rw [Walk.mem_support_append_iff] at hz
    exact hz.elim (fun h => hS₁ (hPS z h)) (fun h => hS₂ (hQS z h))
  refine ⟨a, hS₁ ha, b, hS₂ hb, hab, hma, hmb, fun t => ?_⟩
  rcases zmod3_cdSW _ _ _ _ t hneP hneQ with ht | ht | ht | ht
  · obtain ⟨hp, hu⟩ := build hP₁ hQ₁ hP₁S hQ₁S
    exact ⟨P₁.append Q₁, hp, hu, by simp [ht.symm]⟩
  · obtain ⟨hp, hu⟩ := build hP₁ hQ₂ hP₁S hQ₂S
    exact ⟨P₁.append Q₂, hp, hu, by simp [ht.symm]⟩
  · obtain ⟨hp, hu⟩ := build hP₂ hQ₁ hP₂S hQ₁S
    exact ⟨P₂.append Q₁, hp, hu, by simp [ht.symm]⟩
  · obtain ⟨hp, hu⟩ := build hP₂ hQ₂ hP₂S hQ₂S
    exact ⟨P₂.append Q₂, hp, hu, by simp [ht.symm]⟩

private lemma zmod3_ne_3c {c : ZMod 3} (hc : c ≠ 0) : c ≠ c + (c + c) := by
  revert c hc; decide +kernel

private lemma zmod3_zero_ne_2c {c : ZMod 3} (hc : c ≠ 0) : (0 : ZMod 3) ≠ c + c := by
  revert c hc; decide +kernel

private lemma hasTwoPathWeights_symm {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {S : Finset V} {a b : V} (h : HasTwoPathWeights G w S a b) :
    HasTwoPathWeights G w S b a := by
  rcases h with ⟨P₁, P₂, hP₁, hP₂, h1S, h2S, hne⟩
  refine ⟨P₁.reverse, P₂.reverse, hP₁.reverse, hP₂.reverse, ?_, ?_,
    by simpa [edgePathWeight_reverse] using hne⟩
  · intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz; exact h1S z hz
  · intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz; exact h2S z hz

private lemma two_paths_1_3 {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {S : Finset V} {a b d e : V} {c : ZMod 3} (hc : c ≠ 0)
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (he : e ∈ S) (hab : a ≠ b) (hde : d ≠ e)
    (had : G.Adj a d) (hae : G.Adj a e) (hbe : G.Adj b e) (hbd : G.Adj b d)
    (hwad : w s(a, d) = c) (hwae : w s(a, e) = c)
    (hwbe : w s(b, e) = c) (hwbd : w s(b, d) = c) : HasTwoPathWeights G w S a d := by
  let P₁ : G.Walk a d := Walk.cons had Walk.nil
  let P₂ : G.Walk a d := Walk.cons hae (Walk.cons hbe.symm (Walk.cons hbd Walk.nil))
  have hP₂ : P₂.IsPath := by
    rw [Walk.cons_isPath_iff]; refine ⟨?_, by simp [hae.ne, hab, had.ne]⟩
    rw [Walk.cons_isPath_iff]; exact ⟨hbd.isPath_toWalk, by simp [hbe.ne', hde.symm]⟩
  refine ⟨P₁, P₂, had.isPath_toWalk, hP₂, ?_, ?_, ?_⟩
  · intro z hz; simp only [P₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> assumption
  · intro z hz; simp only [P₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
  · have hseb : s(e, b) = s(b, e) := Sym2.eq_swap
    simp only [P₁, P₂, edgePathWeight_cons, edgePathWeight_nil, add_zero]
    rw [hseb, hwad, hwae, hwbe, hwbd]; exact zmod3_ne_3c hc

private lemma two_paths_0_2 {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {S : Finset V} {a b d : V} {c : ZMod 3} (hc : c ≠ 0)
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S)
    (had : G.Adj a d) (hab : G.Adj a b) (hbd : G.Adj b d)
    (hwad : w s(a, d) = 0) (hwab : w s(a, b) = c) (hwbd : w s(b, d) = c) :
    HasTwoPathWeights G w S a d := by
  let P₁ : G.Walk a d := Walk.cons had Walk.nil
  let P₂ : G.Walk a d := Walk.cons hab (Walk.cons hbd Walk.nil)
  have hP₂ : P₂.IsPath := by
    rw [Walk.cons_isPath_iff]; exact ⟨hbd.isPath_toWalk, by simp [hab.ne, had.ne]⟩
  refine ⟨P₁, P₂, had.isPath_toWalk, hP₂, ?_, ?_, ?_⟩
  · intro z hz; simp only [P₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> assumption
  · intro z hz; simp only [P₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> assumption
  · simp only [P₁, P₂, edgePathWeight_cons, edgePathWeight_nil, add_zero]
    rw [hwad, hwab, hwbd]; exact zmod3_zero_ne_2c hc

private lemma two_paths_pocket_root {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {S : Finset V} {pr q₁ q₂ h₁ : V} {c : ZMod 3} (hc : c ≠ 0)
    (hpr : pr ∈ S) (hq₁ : q₁ ∈ S) (hq₂ : q₂ ∈ S) (hh₁ : h₁ ∈ S)
    (hq₁₂ : q₁ ≠ q₂) (hpr_h₁ : pr ≠ h₁)
    (hpq₁ : G.Adj pr q₁) (hpq₂ : G.Adj pr q₂) (hq₂h₁ : G.Adj q₂ h₁) (hq₁h₁ : G.Adj q₁ h₁)
    (hwp1 : w s(pr, q₁) = 0) (hwp2 : w s(pr, q₂) = 0)
    (hw21 : w s(q₂, h₁) = c) (hw11 : w s(q₁, h₁) = c) : HasTwoPathWeights G w S pr q₁ := by
  let P₁ : G.Walk pr q₁ := Walk.cons hpq₁ Walk.nil
  let P₂ : G.Walk pr q₁ := Walk.cons hpq₂ (Walk.cons hq₂h₁ (Walk.cons hq₁h₁.symm Walk.nil))
  have hP₂ : P₂.IsPath := by
    rw [Walk.cons_isPath_iff]; refine ⟨?_, by simp [hpq₂.ne, hpr_h₁, hpq₁.ne]⟩
    rw [Walk.cons_isPath_iff]; exact ⟨hq₁h₁.symm.isPath_toWalk, by simp [hq₂h₁.ne, hq₁₂.symm]⟩
  refine ⟨P₁, P₂, hpq₁.isPath_toWalk, hP₂, ?_, ?_, ?_⟩
  · intro z hz; simp only [P₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> assumption
  · intro z hz; simp only [P₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
  · have hsh : s(h₁, q₁) = s(q₁, h₁) := Sym2.eq_swap
    simp only [P₁, P₂, edgePathWeight_cons, edgePathWeight_nil, add_zero]
    rw [hsh, hwp1, hwp2, hw21, hw11, zero_add]; exact zmod3_zero_ne_2c hc

private lemma two_adj_degIn_ge_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u a b : V}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hua : G.Adj u a) (hub : G.Adj u b) :
    2 ≤ degIn G S u := by
  have hsub : ({a, b} : Finset V) ⊆ S.filter (G.Adj u) := fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    exact hz.elim (fun e => e ▸ Finset.mem_filter.mpr ⟨ha, hua⟩)
      (fun e => e ▸ Finset.mem_filter.mpr ⟨hb, hub⟩)
  unfold degIn
  exact Finset.card_pair hab ▸ Finset.card_le_card hsub

private lemma escapingCore_minDeg_ge_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {Vc : Finset V} {r : V} (h : EscapingCore G w Vc r) :
    ∀ u ∈ Vc, 2 ≤ degIn G Vc u := by
  intro u hu
  rcases h with
    ⟨q₁, q₂, h₁, h₂, hnd, rfl, _, _, hh₁₂, h11, h12, h21, h22, _⟩ |
    ⟨q₁, q₂, h₁, h₂, hnd, rfl, _, _, hh₁₂, h11, h12, h21, h22, _⟩ |
    ⟨q₁, q₂, h₁, h₂, pr, hnd, rfl, _, _, hh₁₂, h11, h12, h21, h22, hpq₁, hpq₂, _⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    have hq12 : q₁ ≠ q₂ := fun e => hnd.1 (Or.inl e)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact two_adj_degIn_ge_two (by simp) (by simp) hh₁₂.ne h11 h12
    · exact two_adj_degIn_ge_two (by simp) (by simp) hh₁₂.ne h21 h22
    · exact two_adj_degIn_ge_two (by simp) (by simp) hq12 h11.symm h21.symm
    · exact two_adj_degIn_ge_two (by simp) (by simp) hq12 h12.symm h22.symm
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    have hq12 : q₁ ≠ q₂ := fun e => hnd.1 (Or.inl e)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact two_adj_degIn_ge_two (by simp) (by simp) hh₁₂.ne h11 h12
    · exact two_adj_degIn_ge_two (by simp) (by simp) hh₁₂.ne h21 h22
    · exact two_adj_degIn_ge_two (by simp) (by simp) hq12 h11.symm h21.symm
    · exact two_adj_degIn_ge_two (by simp) (by simp) hq12 h12.symm h22.symm
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    have hq12 : q₁ ≠ q₂ := fun e => hnd.1 (Or.inl e)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact two_adj_degIn_ge_two (by simp) (by simp) hh₁₂.ne h11 h12
    · exact two_adj_degIn_ge_two (by simp) (by simp) hh₁₂.ne h21 h22
    · exact two_adj_degIn_ge_two (by simp) (by simp) hq12 h11.symm h21.symm
    · exact two_adj_degIn_ge_two (by simp) (by simp) hq12 h12.symm h22.symm
    · exact two_adj_degIn_ge_two (by simp) (by simp) hq12 hpq₁ hpq₂

private lemma escapingCore_exists_nonroot_avoid {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {Vc : Finset V} {r : V} (h : EscapingCore G w Vc r) (bad : V) :
    ∃ x₁ ∈ Vc, x₁ ≠ r ∧ x₁ ≠ bad ∧ degIn G Vc x₁ ≤ 3 ∧ HasTwoPathWeights G w Vc r x₁ := by
  have hdeg := escapingCore_degIn_le_three h
  have hex2 : ∃ x₁ x₂ : V, x₁ ∈ Vc ∧ x₂ ∈ Vc ∧ x₁ ≠ x₂ ∧ x₁ ≠ r ∧ x₂ ≠ r ∧
      HasTwoPathWeights G w Vc r x₁ ∧ HasTwoPathWeights G w Vc r x₂ := by
    rcases h with
      ⟨q₁, q₂, h₁, h₂, hnd, rfl, hr, _, hh₁₂, h11, h12, h21, h22, _, c, hc,
        hw11, hw12, hw21, hw22⟩ |
      ⟨q₁, q₂, h₁, h₂, hnd, rfl, hr, _, hh₁₂, h11, h12, h21, h22, _, _, c, hc,
        hw11, hw12, hw21, hw22⟩ |
      ⟨q₁, q₂, h₁, h₂, pr, hnd, rfl, hrp, _, _, h11, _, h21, _, hpq₁, hpq₂, _, _,
        _, hwp1, hwp2, c, hc, hw11, _, hw21, _⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
      have hq12 : q₁ ≠ q₂ := fun e => hnd.1 (Or.inl e)
      rcases hr with rfl | rfl
      · exact ⟨h₁, h₂, by simp, by simp, hh₁₂.ne, h11.ne', h12.ne',
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hq12 hh₁₂.ne
            h11 h12 h22 h21 hw11 hw12 hw22 hw21,
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hq12 hh₁₂.ne.symm
            h12 h11 h21 h22 hw12 hw11 hw21 hw22⟩
      · exact ⟨h₁, h₂, by simp, by simp, hh₁₂.ne, h21.ne', h22.ne',
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hq12.symm hh₁₂.ne
            h21 h22 h12 h11 hw21 hw22 hw12 hw11,
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hq12.symm hh₁₂.ne.symm
            h22 h21 h11 h12 hw22 hw21 hw11 hw12⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
      have hq12 : q₁ ≠ q₂ := fun e => hnd.1 (Or.inl e)
      have hs11 : w s(h₁, q₁) = c := by rw [Sym2.eq_swap]; exact hw11
      have hs12 : w s(h₂, q₁) = c := by rw [Sym2.eq_swap]; exact hw12
      have hs21 : w s(h₁, q₂) = c := by rw [Sym2.eq_swap]; exact hw21
      have hs22 : w s(h₂, q₂) = c := by rw [Sym2.eq_swap]; exact hw22
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨h₁, h₂, by simp, by simp, hh₁₂.ne, h11.ne', h12.ne',
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hq12 hh₁₂.ne
            h11 h12 h22 h21 hw11 hw12 hw22 hw21,
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hq12 hh₁₂.ne.symm
            h12 h11 h21 h22 hw12 hw11 hw21 hw22⟩
      · exact ⟨h₁, h₂, by simp, by simp, hh₁₂.ne, h21.ne', h22.ne',
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hq12.symm hh₁₂.ne
            h21 h22 h12 h11 hw21 hw22 hw12 hw11,
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hq12.symm hh₁₂.ne.symm
            h22 h21 h11 h12 hw22 hw21 hw11 hw12⟩
      · exact ⟨q₁, q₂, by simp, by simp, hq12, h11.ne, h21.ne,
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hh₁₂.ne hq12
            h11.symm h21.symm h22.symm h12.symm hs11 hs21 hs22 hs12,
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hh₁₂.ne hq12.symm
            h21.symm h11.symm h12.symm h22.symm hs21 hs11 hs12 hs22⟩
      · exact ⟨q₁, q₂, by simp, by simp, hq12, h12.ne, h22.ne,
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hh₁₂.ne.symm hq12
            h12.symm h22.symm h21.symm h11.symm hs12 hs22 hs21 hs11,
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hh₁₂.ne.symm hq12.symm
            h22.symm h12.symm h11.symm h21.symm hs22 hs12 hs11 hs21⟩
    · rw [hrp]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
      have hq12 : q₁ ≠ q₂ := fun e => hnd.1 (Or.inl e)
      have hph1 : pr ≠ h₁ := fun e => hnd.2.2.1 (Or.inr e.symm)
      exact ⟨q₁, q₂, by simp, by simp, hq12, hpq₁.ne', hpq₂.ne',
        two_paths_pocket_root hc (by simp) (by simp) (by simp) (by simp) hq12 hph1
          hpq₁ hpq₂ h21 h11 hwp1 hwp2 hw21 hw11,
        two_paths_pocket_root hc (by simp) (by simp) (by simp) (by simp) hq12.symm hph1
          hpq₂ hpq₁ h11 h21 hwp2 hwp1 hw11 hw21⟩
  obtain ⟨x₁, x₂, hx₁, hx₂, hne, hr₁, hr₂, ht₁, ht₂⟩ := hex2
  by_cases hb1 : x₁ = bad
  · exact ⟨x₂, hx₂, hr₂, fun e => hne (hb1.trans e.symm), hdeg x₂ hx₂, ht₂⟩
  · exact ⟨x₁, hx₁, hr₁, hb1, hdeg x₁ hx₁, ht₁⟩

private lemma core_bipartite_adj_two_paths {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {S : Finset V} {q₁ q₂ h₁ h₂ u z : V} {c : ZMod 3} (hc : c ≠ 0)
    (hq₁ : q₁ ∈ S) (hq₂ : q₂ ∈ S) (hh₁ : h₁ ∈ S) (hh₂ : h₂ ∈ S) (hq12 : q₁ ≠ q₂)
    (hh₁₂ : G.Adj h₁ h₂) (hwh : w s(h₁, h₂) = 0)
    (h11 : G.Adj q₁ h₁) (h12 : G.Adj q₁ h₂) (h21 : G.Adj q₂ h₁) (h22 : G.Adj q₂ h₂)
    (hw11 : w s(q₁, h₁) = c) (hw12 : w s(q₁, h₂) = c)
    (hw21 : w s(q₂, h₁) = c) (hw22 : w s(q₂, h₂) = c)
    (hq_pair : G.Adj q₁ q₂ → w s(q₁, q₂) = 0)
    (hu : u = q₁ ∨ u = q₂ ∨ u = h₁ ∨ u = h₂) (hz : z = q₁ ∨ z = q₂ ∨ z = h₁ ∨ z = h₂)
    (hadj : G.Adj u z) : HasTwoPathWeights G w S u z := by
  have hs11 : w s(h₁, q₁) = c := by rw [Sym2.eq_swap]; exact hw11
  have tp_qh1 : HasTwoPathWeights G w S q₁ h₁ := two_paths_1_3 hc hq₁ hq₂ hh₁ hh₂ hq12 hh₁₂.ne
    h11 h12 h22 h21 hw11 hw12 hw22 hw21
  have tp_qh2 : HasTwoPathWeights G w S q₁ h₂ := two_paths_1_3 hc hq₁ hq₂ hh₂ hh₁ hq12
    hh₁₂.ne.symm h12 h11 h21 h22 hw12 hw11 hw21 hw22
  have tp_2h1 : HasTwoPathWeights G w S q₂ h₁ := two_paths_1_3 hc hq₂ hq₁ hh₁ hh₂ hq12.symm
    hh₁₂.ne h21 h22 h12 h11 hw21 hw22 hw12 hw11
  have tp_2h2 : HasTwoPathWeights G w S q₂ h₂ := two_paths_1_3 hc hq₂ hq₁ hh₂ hh₁ hq12.symm
    hh₁₂.ne.symm h22 h21 h11 h12 hw22 hw21 hw11 hw12
  have tp_hh : HasTwoPathWeights G w S h₁ h₂ :=
    two_paths_0_2 hc hh₁ hq₁ hh₂ hh₁₂ h11.symm h12 hwh hs11 hw12
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl
  · exact (hadj.ne rfl).elim
  · exact two_paths_0_2 hc hq₁ hh₁ hq₂ hadj h11 h21.symm (hq_pair hadj) hw11
      (by rw [Sym2.eq_swap]; exact hw21)
  · exact tp_qh1
  · exact tp_qh2
  · exact hasTwoPathWeights_symm (two_paths_0_2 hc hq₁ hh₁ hq₂ hadj.symm h11 h21.symm
      (hq_pair hadj.symm) hw11 (by rw [Sym2.eq_swap]; exact hw21))
  · exact (hadj.ne rfl).elim
  · exact tp_2h1
  · exact tp_2h2
  · exact hasTwoPathWeights_symm tp_qh1
  · exact hasTwoPathWeights_symm tp_2h1
  · exact (hadj.ne rfl).elim
  · exact tp_hh
  · exact hasTwoPathWeights_symm tp_qh2
  · exact hasTwoPathWeights_symm tp_2h2
  · exact hasTwoPathWeights_symm tp_hh
  · exact (hadj.ne rfl).elim

private lemma escapingCore_adj_two_paths {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {Vc : Finset V} {r u z : V}
    (h : EscapingCore G w Vc r) (hu : u ∈ Vc) (hz : z ∈ Vc) (hadj : G.Adj u z) :
    HasTwoPathWeights G w Vc u z := by
  rcases h with
    ⟨q₁, q₂, h₁, h₂, hnd, rfl, _, hnq, hh₁₂, h11, h12, h21, h22, hwh, c, hc,
      hw11, hw12, hw21, hw22⟩ |
    ⟨q₁, q₂, h₁, h₂, hnd, rfl, _, _, hh₁₂, h11, h12, h21, h22, hwq, hwh, c, hc,
      hw11, hw12, hw21, hw22⟩ |
    ⟨q₁, q₂, h₁, h₂, pr, hnd, rfl, _, hnq, hh₁₂, h11, h12, h21, h22, hpq₁, hpq₂, hnph₁, hnph₂,
      hwh, hwp1, hwp2, c, hc, hw11, hw12, hw21, hw22⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hz
    exact core_bipartite_adj_two_paths hc (by simp) (by simp) (by simp) (by simp)
      (fun e => hnd.1 (Or.inl e)) hh₁₂ hwh h11 h12 h21 h22 hw11 hw12 hw21 hw22
      (fun ha => (hnq ha).elim) hu hz hadj
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hz
    exact core_bipartite_adj_two_paths hc (by simp) (by simp) (by simp) (by simp)
      (fun e => hnd.1 (Or.inl e)) hh₁₂ hwh h11 h12 h21 h22 hw11 hw12 hw21 hw22
      (fun _ => hwq) hu hz hadj
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    have hq12 : q₁ ≠ q₂ := fun e => hnd.1 (Or.inl e)
    have hph1 : pr ≠ h₁ := fun e => hnd.2.2.1 (Or.inr e.symm)
    have tp_p1 : HasTwoPathWeights G w {q₁, q₂, h₁, h₂, pr} pr q₁ :=
      two_paths_pocket_root hc (by simp) (by simp) (by simp) (by simp) hq12 hph1
        hpq₁ hpq₂ h21 h11 hwp1 hwp2 hw21 hw11
    have tp_p2 : HasTwoPathWeights G w {q₁, q₂, h₁, h₂, pr} pr q₂ :=
      two_paths_pocket_root hc (by simp) (by simp) (by simp) (by simp) hq12.symm hph1
        hpq₂ hpq₁ h11 h21 hwp2 hwp1 hw11 hw21
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hz
    by_cases hup : u = pr
    · rw [hup] at hadj ⊢
      rcases hz with h | h | h | h | h <;> rw [h] at hadj ⊢
      · exact tp_p1
      · exact tp_p2
      · exact (hnph₁ hadj).elim
      · exact (hnph₂ hadj).elim
      · exact (hadj.ne rfl).elim
    · by_cases hzp : z = pr
      · rw [hzp] at hadj ⊢
        rcases hu with h | h | h | h | h <;> rw [h] at hadj ⊢
        · exact hasTwoPathWeights_symm tp_p1
        · exact hasTwoPathWeights_symm tp_p2
        · exact (hnph₁ hadj.symm).elim
        · exact (hnph₂ hadj.symm).elim
        · exact (hadj.ne rfl).elim
      · have hu4 : u = q₁ ∨ u = q₂ ∨ u = h₁ ∨ u = h₂ := by
          rcases hu with h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact (hup h).elim
        have hz4 : z = q₁ ∨ z = q₂ ∨ z = h₁ ∨ z = h₂ := by
          rcases hz with h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact (hzp h).elim
        exact core_bipartite_adj_two_paths hc (by simp) (by simp) (by simp) (by simp)
          hq12 hh₁₂ hwh h11 h12 h21 h22 hw11 hw12 hw21 hw22 (fun ha => (hnq ha).elim)
          hu4 hz4 hadj

private lemma pendant_leaf_to_core_two_paths {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {T Vc : Finset V} {r x₁ : V}
    {L : ℕ} {f : Fin (L + 1) → V} (hd : PendantDecomp G T Vc r L f)
    (htwo : HasTwoPathWeights G w Vc r x₁) :
    HasTwoPathWeights G w T (f ⟨L, Nat.lt_succ_self L⟩) x₁ := by
  rw [← hd.2.2.1] at htwo
  let idxL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
  have h0L : (0 : Fin (L + 1)).val ≤ idxL.val := by simp
  let M : G.Walk (f idxL) (f 0) := (tailPath hd 0 idxL h0L).reverse
  have hM : M.IsPath := tailPath_reverse_isPath hd 0 idxL h0L
  rcases htwo with ⟨P₁, P₂, hP₁, hP₂, h1V, h2V, hne⟩
  have build : ∀ {P : G.Walk (f 0) x₁}, P.IsPath → (∀ z ∈ P.support, z ∈ Vc) →
      (M.append P).IsPath ∧ ∀ z ∈ (M.append P).support, z ∈ T := by
    intro P hP hPV
    refine ⟨isPath_append_of_inter hM hP (fun z hzM hzP => ?_), fun z hz => ?_⟩
    · obtain ⟨k, _, rfl⟩ := (mem_tailPath_reverse_support hd 0 idxL h0L z).mp hzM
      by_cases hk0 : k.val = 0
      · exact congrArg f (Fin.ext hk0)
      · exact (hd.2.2.2.1 k hk0 (hPV _ hzP)).elim
    · rw [Walk.mem_support_append_iff] at hz
      rcases hz with hzM | hzP
      · obtain ⟨k, _, rfl⟩ := (mem_tailPath_reverse_support hd 0 idxL h0L z).mp hzM
        exact tail_mem hd k
      · exact core_subset hd (hPV z hzP)
  obtain ⟨hp1, hs1⟩ := build hP₁ h1V
  obtain ⟨hp2, hs2⟩ := build hP₂ h2V
  refine ⟨M.append P₁, M.append P₂, hp1, hp2, hs1, hs2, ?_⟩
  simp only [edgePathWeight_append]
  exact fun e => hne (add_left_cancel e)

private lemma triangle_two_paths_to_y {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {m₀ : V → ℕ} {u₂ x' y' : V} {c' : ZMod 3}
    (hu₂x : G.Adj u₂ x') (hu₂y : G.Adj u₂ y') (hxy : G.Adj x' y')
    (hc : c' ≠ 0) (hwux : w s(u₂, x') = c') (hwuy : w s(u₂, y') = c')
    (hmu₂ : 1 ≤ m₀ u₂) (hmx : 1 ≤ m₀ x') :
    ∃ s_star ∈ ({u₂, x'} : Finset V), 1 ≤ m₀ s_star ∧
      HasTwoPathWeights G w {u₂, x', y'} s_star y' := by
  by_cases hw0 : w s(x', y') = 0
  · let P₁ : G.Walk x' y' := Walk.cons hxy Walk.nil
    let P₂ : G.Walk x' y' := Walk.cons hu₂x.symm (Walk.cons hu₂y Walk.nil)
    have hP₂ : P₂.IsPath := by
      rw [Walk.cons_isPath_iff]; exact ⟨hu₂y.isPath_toWalk, by simp [hu₂x.ne', hxy.ne]⟩
    refine ⟨x', by simp, hmx, P₁, P₂, hxy.isPath_toWalk, hP₂, ?_, ?_, ?_⟩
    · intro z hz; simp only [P₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> simp
    · intro z hz; simp only [P₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> simp
    · have hs : s(x', u₂) = s(u₂, x') := Sym2.eq_swap
      simp only [P₁, P₂, edgePathWeight_cons, edgePathWeight_nil, add_zero]
      rw [hw0, hs, hwux, hwuy]; exact zmod3_zero_ne_2c hc
  · let P₁ : G.Walk u₂ y' := Walk.cons hu₂y Walk.nil
    let P₂ : G.Walk u₂ y' := Walk.cons hu₂x (Walk.cons hxy Walk.nil)
    have hP₂ : P₂.IsPath := by
      rw [Walk.cons_isPath_iff]; exact ⟨hxy.isPath_toWalk, by simp [hu₂x.ne, hu₂y.ne]⟩
    refine ⟨u₂, by simp, hmu₂, P₁, P₂, hu₂y.isPath_toWalk, hP₂, ?_, ?_, ?_⟩
    · intro z hz; simp only [P₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> simp
    · intro z hz; simp only [P₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> simp
    · simp only [P₁, P₂, edgePathWeight_cons, edgePathWeight_nil, add_zero, hwux, hwuy]
      exact fun e => hw0 (add_left_cancel (e.symm.trans (add_zero c').symm))

private lemma degIn_T_p_ge_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U T : Finset V} {x' y' p' : V}
    (hT_sub : T ⊆ U) (hT_conn : IsConnSet G T) (hT_card : 3 ≤ T.card)
    (hx'_notT : x' ∉ T) (hx'U : x' ∈ U) (hy'T : y' ∈ T) (hp'T : p' ∈ T) (hp'y : p' ≠ y')
    (hx'p : G.Adj x' p') (hy'_deg : degIn G T y' = 1)
    (hp'_degU : degIn G U p' = degIn G T p' + 1)
    (hx'_onlyT : ∀ z ∈ T, G.Adj x' z → z = y' ∨ z = p')
    (htri_all : ∀ u ∈ U, degIn G U u = 2 → ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
      G.Adj u a → G.Adj u b → G.Adj a b) :
    2 ≤ degIn G T p' := by
  by_contra! hlt
  have hcard_pos : 0 < ((T.erase y').erase p').card := by
    have h1 := Finset.card_erase_of_mem hy'T
    have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp'y, hp'T⟩)
    omega
  obtain ⟨z₃, hz₃E⟩ := Finset.card_pos.mp hcard_pos
  have hz₃_ne_p : z₃ ≠ p' := (Finset.mem_erase.mp hz₃E).1
  have hz₃_ne_y : z₃ ≠ y' := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz₃E)).1
  have hz₃T : z₃ ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz₃E)
  obtain ⟨W, hW, hWT⟩ := hT_conn.2 p' hp'T z₃ hz₃T
  cases W with
  | nil => exact hz₃_ne_p rfl
  | @cons _ r' _ hp'r W' =>
    have hr'T : r' ∈ T := hWT r' (List.mem_cons_of_mem _ W'.start_mem_support)
    have hpos : 1 ≤ degIn G T p' := Finset.card_pos.mpr ⟨r', Finset.mem_filter.mpr ⟨hr'T, hp'r⟩⟩
    have hd1 : degIn G T p' = 1 := by omega
    by_cases hry : r' = y'
    · subst hry
      obtain ⟨_, hp'_not⟩ := (Walk.cons_isPath_iff hp'r W').mp hW
      cases W' with
      | nil => exact hz₃_ne_y rfl
      | @cons _ w₂ _ hy'w₂ W'' =>
        obtain ⟨q₀, _, _, hy_only⟩ := exists_unique_neighbor_of_degIn_one hy'_deg
        have hqp : p' = q₀ := hy_only p' hp'T hp'r.symm
        have hqw : w₂ = q₀ := hy_only w₂ (hWT w₂ (by simp)) hy'w₂
        rw [hqp.trans hqw.symm] at hp'_not
        exact hp'_not (List.mem_cons_of_mem _ W''.start_mem_support)
    · have hnxr : ¬ G.Adj x' r' := fun ha => (hx'_onlyT r' hr'T ha).elim hry hp'r.ne'
      have hxr_ne : x' ≠ r' := fun e => hx'_notT (e ▸ hr'T)
      exact hnxr (htri_all p' (hT_sub hp'T) (by omega) x' hx'U r' (hT_sub hr'T)
        hxr_ne hx'p.symm hp'r)

private lemma c2_via_u2_xp {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U T : Finset V} {m₀ : V → ℕ}
    {u₂ x' p' b : V} (hT_sub : T ⊆ U) (hu₂U : u₂ ∈ U) (hx'U : x' ∈ U)
    (hu₂_notT : u₂ ∉ T) (hx'_notT : x' ∉ T) (hp'T : p' ∈ T) (hbT : b ∈ T)
    (hu₂x : G.Adj u₂ x') (hx'p : G.Adj x' p')
    (hmu₂ : 2 ≤ m₀ u₂) (hmb : 2 ≤ m₀ b) (htwo : HasTwoPathWeights G w T p' b) :
    ConfigC2 G w U m₀ := by
  rcases htwo with ⟨P₁, P₂, hP₁, hP₂, h1T, h2T, hne⟩
  let M : G.Walk u₂ p' := Walk.cons hu₂x (Walk.cons hx'p Walk.nil)
  have hu₂p : u₂ ≠ p' := fun e => hu₂_notT (by rwa [e])
  have hM : M.IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨hx'p.isPath_toWalk, by simp [hu₂x.ne, hu₂p]⟩
  have build : ∀ {P : G.Walk p' b}, P.IsPath → (∀ z ∈ P.support, z ∈ T) →
      (M.append P).IsPath ∧ ∀ z ∈ (M.append P).support, z ∈ U := by
    intro P hP hPT
    refine ⟨isPath_append_of_inter hM hP (fun z hzM hzP => ?_), fun z hz => ?_⟩
    · simp only [M, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hzM
      rcases hzM with rfl | rfl | rfl
      · exact (hu₂_notT (hPT _ hzP)).elim
      · exact (hx'_notT (hPT _ hzP)).elim
      · rfl
    · rw [Walk.mem_support_append_iff] at hz
      rcases hz with hzM | hzP
      · simp only [M, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hzM
        rcases hzM with rfl | rfl | rfl
        · exact hu₂U
        · exact hx'U
        · exact hT_sub hp'T
      · exact hT_sub (hPT z hzP)
  obtain ⟨hp1, hs1⟩ := build hP₁ h1T
  obtain ⟨hp2, hs2⟩ := build hP₂ h2T
  refine ⟨u₂, hu₂U, b, hT_sub hbT, fun e => hu₂_notT (e ▸ hbT), hmu₂, hmb,
    M.append P₁, M.append P₂, hp1, hp2, hs1, hs2, ?_⟩
  simp only [edgePathWeight_append]
  exact fun e => hne (add_left_cancel e)

private lemma c3_via_adj_outside {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U T : Finset V} {m : V → ℕ}
    {x' p' b : V} (hT_sub : T ⊆ U) (hx'U : x' ∈ U) (hx'_notT : x' ∉ T) (hbT : b ∈ T)
    (hxp : G.Adj x' p') (hmx : 1 ≤ m x') (hmb : 1 ≤ m b)
    (hpaths : ∀ t : ZMod 3, ∃ P : G.Walk p' b,
      P.IsPath ∧ (∀ z ∈ P.support, z ∈ T) ∧ edgePathWeight w P = t) :
    ConfigC3 G w U m := by
  refine ⟨x', hx'U, b, hT_sub hbT, fun e => hx'_notT (by rwa [e]), hmx, hmb, fun t => ?_⟩
  obtain ⟨P, hP, hPT, hwP⟩ := hpaths (t - w s(x', p'))
  have hx'_notP : x' ∉ P.support := fun hm => hx'_notT (hPT x' hm)
  refine ⟨Walk.cons hxp P, (Walk.cons_isPath_iff hxp P).mpr ⟨hP, hx'_notP⟩, ?_, ?_⟩
  · intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | h
    · exact hx'U
    · exact hT_sub (hPT z h)
  · rw [edgePathWeight_cons, hwP, add_sub_cancel]

private lemma card_quad_le_four {V : Type*} [DecidableEq V] (a b d e : V) :
    ({a, b, d, e} : Finset V).card ≤ 4 :=
  le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
    (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (Finset.card_insert_le _ _) (by simp)))))

private lemma deg2_triangle_discharge
    {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U : Finset V} {m₀ : V → ℕ} {u₂ : V}
    (hIH : ∀ (S : Finset V) (ms : V → ℕ),
      S.card < U.card → IsConnSet G S → (∀ u ∈ S, 4 ≤ degIn G S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G w S ms ∨ ConfigC3 G w S ms ∨
        ∃ Vc r L f, EscapingCore G w Vc r ∧ PendantDecomp G S Vc r L f)
    (hno : NoZeroEdgeCycle G w) (hcard5 : 5 ≤ U.card)
    (h2conn : ∀ z ∈ U, IsConnSet G (U.erase z))
    (htri_all : ∀ u ∈ U, degIn G U u = 2 → ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
      G.Adj u a → G.Adj u b → G.Adj a b)
    (hd2 : ∀ u ∈ U, 2 ≤ degIn G U u)
    (hu₂U : u₂ ∈ U) (hu₂_deg : degIn G U u₂ = 2)
    (hu₂_max : ∀ u ∈ U, m₀ u ≤ m₀ u₂) (hm₀_u₂ : 2 ≤ m₀ u₂)
    (hm₀_ge : ∀ u ∈ U, 4 - degIn G U u ≤ m₀ u)
    (hm₀_deg3 : ∀ u ∈ U, m₀ u = 1 → degIn G U u = 3) :
    ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  have hdeg_m₀ : ∀ u ∈ U, 4 ≤ degIn G U u + m₀ u := fun u hu => by have := hm₀_ge u hu; omega
  rcases two_conn_erase_reduce_to_stalled hIH hno hu₂U (h2conn u₂ hu₂U) (by omega)
      hu₂_max hdeg_m₀ with hA | hB | hC2 | hC3 | hEsc | hst
  · exact Or.inl hA
  · exact Or.inr (Or.inl hB)
  · exact Or.inr (Or.inr (Or.inl hC2))
  · exact Or.inr (Or.inr (Or.inr hC3))
  · rcases hEsc with ⟨q₁, q₂, h₁, h₂, _, rfl, _⟩ | ⟨q₁, q₂, h₁, h₂, _, rfl, _⟩ |
      ⟨q₁, q₂, h₁, h₂, pr, hnd, hU_eq, hu₂p, hnq, _, _, _, _, _, hpq₁, hpq₂, _⟩
    · have := card_quad_le_four q₁ q₂ h₁ h₂; omega
    · have := card_quad_le_four q₁ q₂ h₁ h₂; omega
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
      rw [← hu₂p] at hpq₁ hpq₂
      exact (hnq (htri_all u₂ hu₂U hu₂_deg q₁ (by simp [hU_eq]) q₂ (by simp [hU_eq])
        (fun e => hnd.1 (Or.inl e)) hpq₁ hpq₂)).elim
  · let S := U.erase u₂
    rcases hst with ⟨x', hx'S, y', hy'S, hxy_ne, hu₂x, hu₂y, hmx'1, hmy'1,
      c', hc', hwux, hwuy, _⟩
    have hx'U : x' ∈ U := Finset.mem_of_mem_erase hx'S
    have hy'U : y' ∈ U := Finset.mem_of_mem_erase hy'S
    have hxy : G.Adj x' y' := htri_all u₂ hu₂U hu₂_deg x' hx'U y' hy'U hxy_ne hu₂x hu₂y
    have honly_u2 : ∀ z ∈ U, G.Adj u₂ z → z = x' ∨ z = y' := by
      have hsub : ({x', y'} : Finset V) ⊆ U.filter (G.Adj u₂) := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hx'U, hu₂x⟩
        · exact Finset.mem_filter.mpr ⟨hy'U, hu₂y⟩
      have heq := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair hxy_ne]; exact le_of_eq hu₂_deg)
      intro z hzU hadj
      have hzF : z ∈ U.filter (G.Adj u₂) := Finset.mem_filter.mpr ⟨hzU, hadj⟩
      rwa [← heq, Finset.mem_insert, Finset.mem_singleton] at hzF
    have hx'_degS : degIn G S x' = 2 := by
      have h1 := hm₀_deg3 x' hx'U hmx'1; have h2 := degIn_eq_erase_add_ite G hu₂U hx'S
      simp only [hu₂x, ↓reduceIte] at h2; dsimp only [S]; omega
    have hy'_degS : degIn G S y' = 2 := by
      have h1 := hm₀_deg3 y' hy'U hmy'1; have h2 := degIn_eq_erase_add_ite G hu₂U hy'S
      simp only [hu₂y, ↓reduceIte] at h2; dsimp only [S]; omega
    let T := S.erase x'
    have hy'T : y' ∈ T := Finset.mem_erase.mpr ⟨hxy_ne.symm, hy'S⟩
    have hT_sub : T ⊆ U := fun z hz => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
    have hu₂_notT : u₂ ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
    have hx'_notT : x' ∉ T := fun h => (Finset.mem_erase.mp h).1 rfl
    have hT_conn : IsConnSet G T := by
      have hTeq : T = (U.erase x').erase u₂ := Finset.erase_right_comm
      rw [hTeq]
      refine isConnSet_erase_of_unique_adj (h2conn x' hx'U) (by rwa [← hTeq]) fun z hz hadj => ?_
      exact (honly_u2 z (Finset.mem_of_mem_erase hz) hadj).resolve_left (Finset.mem_erase.mp hz).1
    have hT_card : 3 ≤ T.card ∧ T.card < U.card := by
      dsimp only [T, S]
      have h1 := Finset.card_erase_of_mem hu₂U; have h2 := Finset.card_erase_of_mem hx'S; omega
    have hy'_degT : degIn G T y' = 1 := by
      have h1 := degIn_eq_erase_add_ite G hx'S hy'T
      change degIn G S y' = degIn G T y' + if G.Adj x' y' then 1 else 0 at h1
      simp only [hxy, ↓reduceIte] at h1; omega
    obtain ⟨p', hp'T, hp'y, hx'p, hx'_onlyT⟩ :
        ∃ p' ∈ T, p' ≠ y' ∧ G.Adj x' p' ∧ ∀ z ∈ T, G.Adj x' z → z = y' ∨ z = p' := by
      obtain ⟨p₁, q₁, hp1T, hq1T, hpq1, hxp1, hxq1, honlyS⟩ :=
        exists_two_neighbors_of_degIn_two hx'_degS
      rcases honlyS y' hy'S hxy with rfl | rfl
      · exact ⟨q₁, hq1T, hpq1.symm, hxq1, fun z hzT ha =>
          honlyS z (Finset.mem_of_mem_erase hzT) ha⟩
      · exact ⟨p₁, hp1T, hpq1, hxp1, fun z hzT ha =>
          (honlyS z (Finset.mem_of_mem_erase hzT) ha).symm⟩
    have hdeg_U_T : ∀ z ∈ T, z ≠ y' →
        degIn G U z = degIn G T z + if G.Adj x' z then 1 else 0 := by
      intro z hzT hzy
      have hzS : z ∈ S := Finset.mem_of_mem_erase hzT
      have hnu : ¬ G.Adj u₂ z := fun ha =>
        (honly_u2 z (hT_sub hzT) ha).elim (Finset.mem_erase.mp hzT).1 hzy
      have h1 := degIn_eq_erase_add_ite G hu₂U hzS
      simp only [hnu, ↓reduceIte, add_zero] at h1
      exact h1.trans (degIn_eq_erase_add_ite G hx'S hzT)
    have hp'_degU : degIn G U p' = degIn G T p' + 1 := by
      have h1 := hdeg_U_T p' hp'T hp'y; simp only [hx'p, ↓reduceIte] at h1; exact h1
    have hd2_T : ∀ z ∈ T, z ≠ y' → 2 ≤ degIn G T z := by
      intro z hzT hzy
      by_cases hzp : z = p'
      · rw [hzp]; exact degIn_T_p_ge_two hT_sub hT_conn hT_card.1 hx'_notT hx'U hy'T hp'T hp'y
          hx'p hy'_degT hp'_degU hx'_onlyT htri_all
      · have hnx : ¬ G.Adj x' z := fun ha => (hx'_onlyT z hzT ha).elim hzy hzp
        have h1 := hdeg_U_T z hzT hzy; simp only [hnx, ↓reduceIte, add_zero] at h1
        rw [← h1]; exact hd2 z (hT_sub hzT)
    obtain ⟨s_star, hs_mem, hms_star, htp_star⟩ :=
      triangle_two_paths_to_y hu₂x hu₂y hxy hc' hwux hwuy (by omega) (le_of_eq hmx'1.symm)
    have glue_y : ∀ {b : V}, b ∈ T → 1 ≤ m₀ b →
        HasTwoPathWeights G w T y' b → ConfigC3 G w U m₀ := by
      intro b hbT hmb htp
      have hS1_sub : ({u₂, x', y'} : Finset V) ⊆ U := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hinter : ∀ z, z ∈ ({u₂, x', y'} : Finset V) → z ∈ T → z = y' := fun z hz1 hzT => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with rfl | rfl | rfl
        · exact (hu₂_notT hzT).elim
        · exact (hx'_notT hzT).elim
        · rfl
      have hs_in : s_star ∈ ({u₂, x', y'} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem ⊢
        exact hs_mem.elim Or.inl (Or.inr ∘ Or.inl)
      have hs_ne_b : s_star ≠ b := by
        intro e; rw [e] at hs_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
        exact hs_mem.elim (fun h => hu₂_notT (by rwa [← h])) (fun h => hx'_notT (by rwa [← h]))
      exact glue_two_paths_configC3 hS1_sub hT_sub hinter hs_in hbT hs_ne_b hms_star hmb
        htp_star htp
    let ms : V → ℕ := fun z => 4 - degIn G T z
    have hms_other : ∀ z ∈ T, z ≠ y' → z ≠ p' → ms z ≤ m₀ z := fun z hzT hzy hzp => by
      have hnx : ¬ G.Adj x' z := fun ha => (hx'_onlyT z hzT ha).elim hzy hzp
      have h1 := hdeg_U_T z hzT hzy; simp only [hnx, ↓reduceIte, add_zero] at h1
      dsimp only [ms]; rw [← h1]; exact hm₀_ge z (hT_sub hzT)
    have hm₀_ge1 : ∀ z ∈ T, 1 ≤ ms z → z ≠ p' → 1 ≤ m₀ z := fun z hzT hms1 hzp => by
      by_cases hzy : z = y'
      · rw [hzy]; exact le_of_eq hmy'1.symm
      · exact le_trans hms1 (hms_other z hzT hzy hzp)
    have hm₀_ge1_of_ms2 : ∀ z ∈ T, 2 ≤ ms z → 1 ≤ m₀ z := fun z hzT hms2 => by
      by_cases hzp : z = p'
      · rw [hzp]; dsimp only [ms] at hms2; rw [hzp] at hms2
        have h := hm₀_ge p' (hT_sub hp'T); omega
      · exact hm₀_ge1 z hzT (by omega) hzp
    rcases hIH T ms hT_card.2 hT_conn (fun z _ => by dsimp only [ms]; omega) with
      ⟨a, haT, ha4⟩ | ⟨a, haT, b, hbT, hab, ha3, hb3⟩ |
      ⟨a, haT, b, hbT, hab, ha2, hb2, P₁, P₂, hP₁, hP₂, h1T, h2T, hne⟩ |
      ⟨a, haT, b, hbT, hab, ha1, hb1, hpaths⟩ | ⟨Vc, r, L, f, hcore, hd⟩
    · dsimp only [ms] at ha4
      by_cases hay : a = y'
      · rw [hay, hy'_degT] at ha4; omega
      · have := hd2_T a haT hay; omega
    · dsimp only [ms] at ha3 hb3
      have hay : a = y' := by by_contra h; have := hd2_T a haT h; omega
      have hby : b = y' := by by_contra h; have := hd2_T b hbT h; omega
      exact (hab (hay.trans hby.symm)).elim
    · have htp : HasTwoPathWeights G w T a b := ⟨P₁, P₂, hP₁, hP₂, h1T, h2T, hne⟩
      by_cases hay : a = y'
      · rw [hay] at htp; exact Or.inr (Or.inr (Or.inr (glue_y hbT (hm₀_ge1_of_ms2 b hbT hb2) htp)))
      · by_cases hby : b = y'
        · rw [hby] at htp
          exact Or.inr (Or.inr (Or.inr
            (glue_y haT (hm₀_ge1_of_ms2 a haT ha2) (hasTwoPathWeights_symm htp))))
        · by_cases hap : a = p'
          · rw [hap] at htp
            exact Or.inr (Or.inr (Or.inl (c2_via_u2_xp hT_sub hu₂U hx'U hu₂_notT hx'_notT
              hp'T hbT hu₂x hx'p hm₀_u₂ (le_trans hb2 (hms_other b hbT hby (hap ▸ hab.symm))) htp)))
          · by_cases hbp : b = p'
            · rw [hbp] at htp
              exact Or.inr (Or.inr (Or.inl (c2_via_u2_xp hT_sub hu₂U hx'U hu₂_notT hx'_notT hp'T
                haT hu₂x hx'p hm₀_u₂ (le_trans ha2 (hms_other a haT hay (hbp ▸ hab)))
                (hasTwoPathWeights_symm htp))))
            · exact Or.inr (Or.inr (Or.inl ⟨a, hT_sub haT, b, hT_sub hbT, hab,
                le_trans ha2 (hms_other a haT hay hap), le_trans hb2 (hms_other b hbT hby hbp),
                P₁, P₂, hP₁, hP₂, fun z hz => hT_sub (h1T z hz),
                fun z hz => hT_sub (h2T z hz), hne⟩))
    · by_cases hap : a = p'
      · subst hap
        by_cases hby : b = y'
        · subst hby
          obtain ⟨P, hP, hPT, hwP⟩ := hpaths (-(w s(x', a) + w s(b, x')))
          have hx'_notP : x' ∉ P.support := fun hm => hx'_notT (hPT x' hm)
          have hcyc := cons_concat_isCycle hP hab hx'_notP hx'p hxy.symm
          have hsum : ((Walk.cons hx'p (P.concat hxy.symm)).edges.map w).sum = 0 := by
            rw [sum_edges_cons_concat, hwP, add_assoc, neg_add_cancel]
          exact (hno x' _ hcyc hsum).elim
        · exact Or.inr (Or.inr (Or.inr (c3_via_adj_outside hT_sub hx'U hx'_notT hbT hx'p
            (le_of_eq hmx'1.symm) (le_trans hb1 (hms_other b hbT hby hab.symm)) hpaths)))
      · by_cases hbp : b = p'
        · subst hbp
          by_cases hay : a = y'
          · subst hay
            obtain ⟨P, hP, hPT, hwP⟩ := hpaths (-(w s(x', a) + w s(b, x')))
            have hx'_notP : x' ∉ P.support := fun hm => hx'_notT (hPT x' hm)
            have hcyc := cons_concat_isCycle hP hab hx'_notP hxy hx'p.symm
            have hsum : ((Walk.cons hxy (P.concat hx'p.symm)).edges.map w).sum = 0 := by
              rw [sum_edges_cons_concat, hwP, add_assoc, neg_add_cancel]
            exact (hno x' _ hcyc hsum).elim
          · refine Or.inr (Or.inr (Or.inr (c3_via_adj_outside hT_sub hx'U hx'_notT haT hx'p
              (le_of_eq hmx'1.symm) (le_trans ha1 (hms_other a haT hay hab)) fun t => ?_)))
            obtain ⟨P, hP, hPT, hwP⟩ := hpaths t
            exact ⟨P.reverse, hP.reverse,
              fun z hz => hPT z (by simpa [Walk.support_reverse] using hz),
              by rw [edgePathWeight_reverse, hwP]⟩
        · refine Or.inr (Or.inr (Or.inr ⟨a, hT_sub haT, b, hT_sub hbT, hab,
            hm₀_ge1 a haT ha1 hap, hm₀_ge1 b hbT hb1 hbp, fun t => ?_⟩))
          obtain ⟨P, hP, hPT, hwP⟩ := hpaths t
          exact ⟨P, hP, fun z hz => hT_sub (hPT z hz), hwP⟩
    · by_cases hL0 : L = 0
      · subst hL0
        have := escapingCore_minDeg_ge_two (pendantDecomp_zero_eq hd ▸ hcore) y' hy'T; omega
      · have hL1 : 1 ≤ L := by omega
        let leaf := f ⟨L, Nat.lt_succ_self L⟩
        obtain ⟨hleafT, hleaf_notV, hleaf_deg⟩ := degIn_leaf_eq_one hL1 hd
        change leaf ∈ T at hleafT; change leaf ∉ Vc at hleaf_notV
        change degIn G T leaf = 1 at hleaf_deg
        have hleaf_eq : leaf = y' := by by_contra hne; have := hd2_T leaf hleafT hne; omega
        obtain ⟨x₁, hx₁V, hx₁r, hx₁p, hx₁_deg, htp_core⟩ :=
          escapingCore_exists_nonroot_avoid hcore p'
        have hx₁T : x₁ ∈ T := core_subset hd hx₁V
        have hx₁y : x₁ ≠ y' := fun e => hleaf_notV (by rwa [hleaf_eq, ← e])
        have hdeg_x1 : degIn G T x₁ ≤ 3 := by rwa [degIn_core_nonroot hd hx₁V hx₁r]
        have hm₀_x1 : 1 ≤ m₀ x₁ := le_trans (by dsimp only [ms]; omega)
          (hms_other x₁ hx₁T hx₁y hx₁p)
        have htp_T : HasTwoPathWeights G w T y' x₁ := by
          rw [← hleaf_eq]; exact pendant_leaf_to_core_two_paths hd htp_core
        exact Or.inr (Or.inr (Or.inr (glue_y hx₁T hm₀_x1 htp_T)))

/-! ## 9. Minimum-Degree-3 Discharge and Main Theorem -/

private lemma three_adj_degIn_ge_three {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {S : Finset V} {u a b e : V}
    (ha : a ∈ S) (hb : b ∈ S) (he : e ∈ S) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hua : H.Adj u a) (hub : H.Adj u b) (hue : H.Adj u e) : 3 ≤ degIn H S u := by
  have hsub : ({a, b, e} : Finset V) ⊆ S.filter (H.Adj u) := fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha, hua⟩
    · exact Finset.mem_filter.mpr ⟨hb, hub⟩
    · exact Finset.mem_filter.mpr ⟨he, hue⟩
  have hc3 : ({a, b, e} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hae]), Finset.card_pair hbe]
  unfold degIn
  exact hc3 ▸ Finset.card_le_card hsub

private lemma dropP_core_close {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U : Finset V} {m₀ : V → ℕ}
    {apex p q d q₁ q₂ h₁ h₂ : V} (hpq : p ≠ q) {c' : ZMod 3}
    (hno : NoZeroEdgeCycle G w) (hc' : c' ≠ 0)
    (hapexU : apex ∈ U) (hap : G.Adj apex p) (haq : G.Adj apex q) (had : G.Adj apex d)
    (hnd : ([q₁, q₂, h₁, h₂, d] : List V).Nodup)
    (hapex_not : apex ∉ ([q₁, q₂, h₁, h₂, d] : List V))
    (hlU : ∀ z ∈ ([q₁, q₂, h₁, h₂, d] : List V), z ∈ U)
    (hp4 : p ∈ ([q₁, q₂, h₁, h₂] : List V)) (hq4 : q ∈ ([q₁, q₂, h₁, h₂] : List V))
    (hG'_adj : ∀ i < 5, ∀ j < 5, i ≠ j →
      (corePSW i j < 3 →
        (restrictAddEdge G (U.erase apex) p q hpq).Adj
          (nthV apex [q₁, q₂, h₁, h₂, d] i) (nthV apex [q₁, q₂, h₁, h₂, d] j) ∧
        addEdgeWeight w p q (w s(p, apex) + w s(apex, q))
          s(nthV apex [q₁, q₂, h₁, h₂, d] i, nthV apex [q₁, q₂, h₁, h₂, d] j) =
          c' * (corePSW i j : ZMod 3)) ∧
      (corePSW i j = 3 →
        ¬ (restrictAddEdge G (U.erase apex) p q hpq).Adj
          (nthV apex [q₁, q₂, h₁, h₂, d] i) (nthV apex [q₁, q₂, h₁, h₂, d] j)))
    (hm1_all : ∀ z ∈ ([q₁, q₂, h₁, h₂, d, apex] : List V), 1 ≤ m₀ z) :
    ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  let l := [q₁, q₂, h₁, h₂, d]
  obtain ⟨pi, hpi4', hpi_eq4⟩ := mem_list_idx apex hp4
  obtain ⟨qi, hqi4', hqi_eq4⟩ := mem_list_idx apex hq4
  have hpi4 : pi < 4 := by simpa using hpi4'
  have hqi4 : qi < 4 := by simpa using hqi4'
  have hpi5 : pi < 5 := by omega
  have hqi5 : qi < 5 := by omega
  have hpi_eq : nthV apex l pi = p := (nthV_append_left apex hpi4').trans hpi_eq4
  have hqi_eq : nthV apex l qi = q := (nthV_append_left apex hqi4').trans hqi_eq4
  have hpq_ne : pi ≠ qi := fun e => hpq (hpi_eq ▸ hqi_eq ▸ congrArg (nthV apex l) e)
  have hG'pq :
      (restrictAddEdge G (U.erase apex) p q hpq).Adj (nthV apex l pi) (nthV apex l qi) := by
    rw [hpi_eq, hqi_eq]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hcs_ne3 : corePSW pi qi ≠ 3 := fun e => (hG'_adj pi hpi5 qi hqi5 hpq_ne).2 e hG'pq
  have hcs_lt3 : corePSW pi qi < 3 := by
    have hle : corePSW pi qi ≤ 3 := by
      match pi, qi with
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 |
        2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => decide
    omega
  have hw'_pq : addEdgeWeight w p q (w s(p, apex) + w s(apex, q)) s(p, q) =
      c' * (corePSW pi qi : ZMod 3) := by
    have h1 := ((hG'_adj pi hpi5 qi hqi5 hpq_ne).1 hcs_lt3).2
    rwa [hpi_eq, hqi_eq] at h1
  let w1 := (c' * w s(p, apex)).val
  let w2 := (c' * w s(apex, q)).val
  let w3 := (c' * w s(d, apex)).val
  have hw_mod : (w1 + w2) % 3 = corePSW pi qi := by
    refine nat_lt3_eqSW (Nat.mod_lt _ (by decide)) hcs_lt3 ?_
    rw [zmod3_cast_mod (ZMod.val_lt _) (ZMod.val_lt _), ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ← mul_add]
    have hadd : w s(p, apex) + w s(apex, q) = c' * (corePSW pi qi : ZMod 3) := by
      simpa [addEdgeWeight] using hw'_pq
    rw [hadd, zmod3_inv_mulSW hc']
  let vtx := nthV apex (l ++ [apex])
  have hnd_all : (l ++ [apex]).Nodup := nodup_snocV hnd hapex_not
  have hinj : ∀ i < 6, ∀ j < 6, vtx i = vtx j → i = j := fun i hi j hj heq =>
    nthV_inj apex hnd_all i (by simpa [l] using hi) j (by simpa [l] using hj) heq
  have hvtxU : ∀ k < 6, vtx k ∈ U := fun k hk => by
    dsimp only [vtx]
    have hm := nthV_mem apex (l := l ++ [apex]) (by simpa [l] using hk)
    rw [List.mem_append, List.mem_singleton] at hm
    exact hm.elim (hlU _) (fun e => e.symm ▸ hapexU)
  have vtx_lt : ∀ k < 5, vtx k = nthV apex l k := fun k hk =>
    nthV_append_left apex (by simpa [l] using hk)
  have vtx_4 : vtx 4 = d := rfl
  have vtx_5 : vtx 5 = apex := rfl
  have hbeq_pq : Nat.beq pi qi = false := by
    cases h : Nat.beq pi qi
    · rfl
    · exact (hpq_ne (Nat.beq_eq.mp h)).elim
  have hbeq_cs : Nat.beq (corePSW pi qi) 3 = false := by
    cases h : Nat.beq (corePSW pi qi) 3
    · rfl
    · exact (hcs_ne3 (Nat.beq_eq.mp h)).elim
  have hcov := (allN4_iff _).mp ((allN4_iff _).mp dropP_ok pi hpi4) qi hqi4
  rw [hbeq_pq, hbeq_cs, Bool.false_or, Bool.false_or] at hcov
  have h2 := (allN3_iff _).mp ((allN3_iff _).mp ((allN3_iff _).mp hcov
    w1 (ZMod.val_lt _)) w2 (ZMod.val_lt _)) w3 (ZMod.val_lt _)
  have hm_mod : Nat.beq (Nat.mod (Nat.add w1 w2) 3) (corePSW pi qi) = true :=
    Nat.beq_eq.mpr hw_mod
  rw [hm_mod] at h2
  have hm_le : ∀ k < 6, mDropP k ≤ m₀ (vtx k) := fun k hk => by
    match k with
    | 0 => exact hm1_all q₁ (by simp)
    | 1 => exact hm1_all q₂ (by simp)
    | 2 => exact hm1_all h₁ (by simp)
    | 3 => exact hm1_all h₂ (by simp)
    | 4 => exact hm1_all d (by simp)
    | 5 => exact hm1_all apex (by simp)
  refine sound_checkSW_list hno hc' hinj hvtxU hm_le (fun i hi j hj hlt => ?_) witsDropP_v
    (by simpa using h2)
  unfold dropPSpec at hlt ⊢
  split_ifs at hlt ⊢ with hb1 hb2 hb3 hb4 hb5
  · rcases pair_beq_iff.mp hb1 with ⟨hip, hj5⟩ | ⟨hi5, hjp⟩
    · rw [hip, hj5, vtx_lt pi hpi5, hpi_eq, vtx_5]
      exact ⟨hap.symm, by simp only [w1, ZMod.natCast_zmod_val]; exact (zmod3_inv_mulSW hc').symm⟩
    · rw [hi5, hjp, vtx_5, vtx_lt pi hpi5, hpi_eq]
      refine ⟨hap, ?_⟩
      rw [Sym2.eq_swap]; simp only [w1, ZMod.natCast_zmod_val]; exact (zmod3_inv_mulSW hc').symm
  · rcases pair_beq_iff.mp hb2 with ⟨hiq, hj5⟩ | ⟨hi5, hjq⟩
    · rw [hiq, hj5, vtx_lt qi hqi5, hqi_eq, vtx_5]
      refine ⟨haq.symm, ?_⟩
      rw [Sym2.eq_swap]; simp only [w2, ZMod.natCast_zmod_val]; exact (zmod3_inv_mulSW hc').symm
    · rw [hi5, hjq, vtx_5, vtx_lt qi hqi5, hqi_eq]
      exact ⟨haq, by simp only [w2, ZMod.natCast_zmod_val]; exact (zmod3_inv_mulSW hc').symm⟩
  · rcases pair_beq_iff.mp hb3 with ⟨hi4, hj5⟩ | ⟨hi5, hj4⟩
    · rw [hi4, hj5, vtx_4, vtx_5]
      exact ⟨had.symm, by simp only [w3, ZMod.natCast_zmod_val]; exact (zmod3_inv_mulSW hc').symm⟩
    · rw [hi5, hj4, vtx_5, vtx_4]
      refine ⟨had, ?_⟩
      rw [Sym2.eq_swap]; simp only [w3, ZMod.natCast_zmod_val]; exact (zmod3_inv_mulSW hc').symm
  · omega
  · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hb5
    have hi5 : i < 5 := by omega
    have hj5 : j < 5 := by omega
    have hij : i ≠ j := fun e => by
      subst e
      have hd_eq : corePSW i i = 3 := by match i with | 0 | 1 | 2 | 3 | 4 => rfl
      omega
    have hnot_pq : ¬ ((i = pi ∧ j = qi) ∨ (i = qi ∧ j = pi)) := fun hp => hb4 (pair_beq_iff.mpr hp)
    obtain ⟨hG'ij, hw'ij⟩ := (hG'_adj i hi5 j hj5 hij).1 hlt
    rw [← vtx_lt i hi5, ← vtx_lt j hj5] at hG'ij hw'ij
    have hsym_ne : s(vtx i, vtx j) ≠ s(p, q) := by
      rw [← hpi_eq, ← hqi_eq, ← vtx_lt pi hpi5, ← vtx_lt qi hqi5, ne_eq, Sym2.eq_iff]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hnot_pq (Or.inl ⟨hinj i hi pi (by omega) h1, hinj j hj qi (by omega) h2⟩)
      · exact hnot_pq (Or.inr ⟨hinj i hi qi (by omega) h1, hinj j hj pi (by omega) h2⟩)
    have hGij : G.Adj (vtx i) (vtx j) := by
      rcases hG'ij with ⟨_, _, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h
      · exact (hsym_ne (by rw [h1, h2])).elim
      · exact (hsym_ne (by rw [h1, h2, Sym2.eq_swap])).elim
    simp only [addEdgeWeight, hsym_ne, ↓reduceIte] at hw'ij
    exact ⟨hGij, hw'ij⟩
  · omega

private lemma one_leg_drop_discharge
    {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U : Finset V} {m₀ : V → ℕ} {apex p q d : V} (hpq : p ≠ q)
    (hIH : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj] (w' : Sym2 V → ZMod 3)
      (S : Finset V) (ms : V → ℕ),
      S.card < U.card → NoZeroEdgeCycle G' w' → IsConnSet G' S →
      (∀ u ∈ S, 4 ≤ degIn G' S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G' w' S ms ∨ ConfigC3 G' w' S ms ∨
        ∃ Vc r L f, EscapingCore G' w' Vc r ∧ PendantDecomp G' S Vc r L f)
    (hno : NoZeroEdgeCycle G w) (hd3 : ∀ u ∈ U, 3 ≤ degIn G U u)
    (hm₀_ge : ∀ u ∈ U, 4 - degIn G U u ≤ m₀ u)
    (hapexU : apex ∈ U) (hS_conn : IsConnSet G (U.erase apex))
    (hpS : p ∈ U.erase apex) (hqS : q ∈ U.erase apex) (hdS : d ∈ U.erase apex)
    (hpd : p ≠ d) (hqd : q ≠ d)
    (hap : G.Adj apex p) (haq : G.Adj apex q) (had : G.Adj apex d)
    (honly_apex : ∀ z ∈ U, G.Adj apex z → z = p ∨ z = q ∨ z = d)
    (hnadj_pq : ¬ G.Adj p q) (hd_deg3 : degIn G U d = 3) (hapex_deg3 : degIn G U apex = 3) :
    ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  let S := U.erase apex
  let R : G.Walk p q := Walk.cons hap.symm (Walk.cons haq Walk.nil)
  have hR : R.IsPath := by
    rw [Walk.cons_isPath_iff]; exact ⟨haq.isPath_toWalk, by simp [hap.ne.symm, hpq]⟩
  have hwR : edgePathWeight w R = w s(p, apex) + w s(apex, q) := by simp [R]
  have hRU : ∀ z ∈ R.support, z ∈ U := fun z hz => by
    simp only [R, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact Finset.mem_of_mem_erase hpS
    · exact hapexU
    · exact Finset.mem_of_mem_erase hqS
  have hRS : ∀ z ∈ R.support, z ∈ S → z = p ∨ z = q := fun z hz hzS => by
    simp only [R, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact ((Finset.mem_erase.mp hzS).1 rfl).elim
    · exact Or.inr rfl
  let H := restrictAddEdge G S p q hpq
  have hno' := noZeroEdgeCycle_restrictAddEdge hpq hno hpS hqS hnadj_pq hR hRS
  have hconn' := isConnSet_restrictAddEdge hpq hS_conn
  have hS_lt : S.card < U.card := by
    dsimp only [S]
    have her := Finset.card_erase_of_mem hapexU
    have hpos := Finset.card_pos.mpr ⟨apex, hapexU⟩; omega
  have hd_degH : degIn H S d = 2 := by
    have h1 : degIn H S d = degIn G S d :=
      degIn_restrictAddEdge_other (G := G) hpq hdS hpd.symm hqd.symm
    have h2 := degIn_eq_erase_add_ite G hapexU hdS
    change degIn G U d = degIn G S d + if G.Adj apex d then 1 else 0 at h2
    simp only [had, ↓reduceIte] at h2; omega
  have hother_degH : ∀ u ∈ S, u ≠ d → degIn H S u = degIn G U u := fun u hu hud => by
    have huU : u ∈ U := Finset.mem_of_mem_erase hu
    have hdegU := degIn_eq_erase_add_ite G hapexU hu
    change degIn G U u = degIn G S u + if G.Adj apex u then 1 else 0 at hdegU
    by_cases h1 : u = p
    · rw [h1] at hdegU ⊢
      dsimp only [H, S] at hdegU ⊢
      rw [degIn_restrictAddEdge_left hpq hpS hqS hnadj_pq, hdegU]
      simp [hap]
    · by_cases h2 : u = q
      · rw [h2] at hdegU ⊢
        dsimp only [H, S] at hdegU ⊢
        rw [degIn_restrictAddEdge_right hpq hpS hqS hnadj_pq, hdegU]
        simp [haq]
      · have hn : ¬ G.Adj apex u := fun ha => by
          rcases honly_apex u huU ha with hp | hq | hd_eq
          · exact h1 hp
          · exact h2 hq
          · exact hud hd_eq
        dsimp only [H]
        rw [degIn_restrictAddEdge_other hpq hu h1 h2, hdegU]
        simp [hn]
  have hd3_other : ∀ u ∈ S, u ≠ d → 3 ≤ degIn H S u := fun u hu hud => by
    rw [hother_degH u hu hud]; exact hd3 u (Finset.mem_of_mem_erase hu)
  have hd2_H : ∀ u ∈ S, 2 ≤ degIn H S u := fun u hu => by
    by_cases hud : u = d
    · rw [hud, hd_degH]
    · exact le_trans (by decide) (hd3_other u hu hud)
  let ms : V → ℕ := fun u => 4 - degIn H S u
  have hms_le2 : ∀ u ∈ S, ms u ≤ 2 := fun u hu => by have := hd2_H u hu; dsimp only [ms]; omega
  rcases hIH H (addEdgeWeight w p q (edgePathWeight w R)) S ms hS_lt hno' hconn'
      (fun u _ => by dsimp only [ms]; omega) with
    ⟨a, haS, ha4⟩ | ⟨a, haS, _, _, _, ha3, _⟩ |
    ⟨a, haS, b, hbS, hab, ha2, hb2, _⟩ | ⟨a, haS, b, hbS, hab, ha1, hb1, hpaths⟩ |
    ⟨Vc, r, L, f, hcore, hd⟩
  · have := hms_le2 a haS; omega
  · have := hms_le2 a haS; omega
  · have had_eq : a = d := by
      by_contra h; have := hd3_other a haS h; dsimp only [ms] at ha2; omega
    have hbd_eq : b = d := by
      by_contra h; have := hd3_other b hbS h; dsimp only [ms] at hb2; omega
    exact (hab (had_eq.trans hbd_eq.symm)).elim
  · let ms1 : V → ℕ := fun u => if u = d then 1 else ms u
    have hms1_le : ∀ u ∈ S, ms1 u ≤ m₀ u := fun u hu => by
      dsimp only [ms1]; split_ifs with hud
      · rw [hud]; have := hm₀_ge d (Finset.mem_of_mem_erase hdS); omega
      · dsimp only [ms]; rw [hother_degH u hu hud]; exact hm₀_ge u (Finset.mem_of_mem_erase hu)
    refine lift_ABC2C3_restrictAddEdge (w := w) hpq (Finset.erase_subset apex U)
      hpS hqS hnadj_pq hR hRU hRS hms1_le (Or.inr (Or.inr (Or.inr ?_)))
    exact ⟨a, haS, b, hbS, hab, by dsimp only [ms1]; split_ifs <;> omega,
      by dsimp only [ms1]; split_ifs <;> omega, hpaths⟩
  · have hVc : Vc = S := (no_pendant_pos_of_minDeg_two hd2_H hd).symm; subst hVc
    have hd3_core := escapingCore_degIn_le_three hcore
    rw [hwR] at hcore
    rcases hcore with
      ⟨q₁, q₂, h₁, h₂, hnd, hS_eq, _, hnq, _⟩ |
      ⟨q₁, q₂, h₁, h₂, hnd, hS_eq, _, hq₁₂, hh₁₂, h11, h12, h21, h22, _⟩ |
      ⟨q₁, q₂, h₁, h₂, pr, hnd, hS_eq, _, hnq, hh₁₂, h11, h12, h21, h22,
        hpq₁, hpq₂, hnph₁, hnph₂, hwh, hwp1, hwp2, c', hc', hw11, hw12, hw21, hw22⟩
    · have hq1_le : degIn H S q₁ ≤ 2 :=
        degIn_le_two_of_sub_pair H (a := h₁) (b := h₂) fun z hz => by
        obtain ⟨hzS, hadj⟩ := Finset.mem_filter.mp hz; rw [hS_eq] at hzS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
        rcases hzS with rfl | rfl | rfl | rfl
        · exact (H.loopless.irrefl _ hadj).elim
        · exact (hnq hadj).elim
        · simp
        · simp
      have hq2_le : degIn H S q₂ ≤ 2 :=
        degIn_le_two_of_sub_pair H (a := h₁) (b := h₂) fun z hz => by
        obtain ⟨hzS, hadj⟩ := Finset.mem_filter.mp hz; rw [hS_eq] at hzS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
        rcases hzS with rfl | rfl | rfl | rfl
        · exact (hnq hadj.symm).elim
        · exact (H.loopless.irrefl _ hadj).elim
        · simp
        · simp
      have hq1_d : q₁ = d := by
        by_contra h; have := hd3_other q₁ (by simp [hS_eq]) h; omega
      have hq2_d : q₂ = d := by
        by_contra h; have := hd3_other q₂ (by simp [hS_eq]) h; omega
      simp only [List.nodup_cons, List.mem_cons] at hnd
      exact (hnd.1 (Or.inl (hq1_d.trans hq2_d.symm))).elim
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
      have hd_in : d ∈ ({q₁, q₂, h₁, h₂} : Finset V) := hS_eq ▸ hdS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd_in
      have hd_ge3 : 3 ≤ degIn H S d := by
        rcases hd_in with rfl | rfl | rfl | rfl
        · exact three_adj_degIn_ge_three (by simp [hS_eq]) (by simp [hS_eq]) (by simp [hS_eq])
            h21.ne h22.ne hh₁₂.ne hq₁₂ h11 h12
        · exact three_adj_degIn_ge_three (by simp [hS_eq]) (by simp [hS_eq]) (by simp [hS_eq])
            h11.ne h12.ne hh₁₂.ne hq₁₂.symm h21 h22
        · exact three_adj_degIn_ge_three (by simp [hS_eq]) (by simp [hS_eq]) (by simp [hS_eq])
            hq₁₂.ne h12.ne h22.ne h11.symm h21.symm hh₁₂
        · exact three_adj_degIn_ge_three (by simp [hS_eq]) (by simp [hS_eq]) (by simp [hS_eq])
            hq₁₂.ne h11.ne h21.ne h12.symm h22.symm hh₁₂.symm
      omega
    · have hnd' := hnd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd'
      have hq12 : q₁ ≠ q₂ := fun e => hnd'.1 (Or.inl e)
      have hh1p : h₁ ≠ pr := fun e => hnd'.2.2.1 (Or.inr e)
      have hh2p : h₂ ≠ pr := hnd'.2.2.2.1
      have hd_pr : d = pr := by
        have hq1S : q₁ ∈ S := by simp [hS_eq]
        have hq2S : q₂ ∈ S := by simp [hS_eq]
        have hh1S : h₁ ∈ S := by simp [hS_eq]
        have hh2S : h₂ ∈ S := by simp [hS_eq]
        have hprS : pr ∈ S := by simp [hS_eq]
        have hd_in : d ∈ ({q₁, q₂, h₁, h₂, pr} : Finset V) := hS_eq ▸ hdS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd_in
        rcases hd_in with h | h | h | h | h
        · rw [h] at hd_degH
          have := three_adj_degIn_ge_three hh1S hh2S hprS hh₁₂.ne hh1p hh2p h11 h12 hpq₁.symm
          omega
        · rw [h] at hd_degH
          have := three_adj_degIn_ge_three hh1S hh2S hprS hh₁₂.ne hh1p hh2p h21 h22 hpq₂.symm
          omega
        · rw [h] at hd_degH
          have := three_adj_degIn_ge_three hq1S hq2S hh2S hq12 h12.ne h22.ne h11.symm h21.symm hh₁₂
          omega
        · rw [h] at hd_degH
          have := three_adj_degIn_ge_three hq1S hq2S hh1S hq12 h11.ne h21.ne
            h12.symm h22.symm hh₁₂.symm
          omega
        · exact h
      rw [← hd_pr] at hnd hS_eq hpq₁ hpq₂ hnph₁ hnph₂ hwp1 hwp2
      have mem_l : ∀ z, z ∈ S ↔ z ∈ ([q₁, q₂, h₁, h₂, d] : List V) := fun z => by simp [hS_eq]
      have hp4 : p ∈ ([q₁, q₂, h₁, h₂] : List V) := by
        have hpL := (mem_l p).mp hpS
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpL ⊢
        exact hpL.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun h =>
          h.elim (Or.inr ∘ Or.inr ∘ Or.inl) fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inr)
            fun h => (hpd h).elim
      have hq4 : q ∈ ([q₁, q₂, h₁, h₂] : List V) := by
        have hqL := (mem_l q).mp hqS
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqL ⊢
        exact hqL.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun h =>
          h.elim (Or.inr ∘ Or.inr ∘ Or.inl) fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inr)
            fun h => (hqd h).elim
      have hm1_S : ∀ z ∈ S, 1 ≤ m₀ z := fun z hzS => by
        by_cases hzd : z = d
        · rw [hzd]; have := hm₀_ge d (Finset.mem_of_mem_erase hdS); omega
        · have h1 := hd3_core z hzS
          have h2 := hother_degH z hzS hzd
          have h3 := hm₀_ge z (Finset.mem_of_mem_erase hzS); omega
      have hm1_all : ∀ z ∈ ([q₁, q₂, h₁, h₂, d, apex] : List V), 1 ≤ m₀ z := fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with h | h | h | h | h | h <;> rw [h]
        · exact hm1_S q₁ (by simp [hS_eq])
        · exact hm1_S q₂ (by simp [hS_eq])
        · exact hm1_S h₁ (by simp [hS_eq])
        · exact hm1_S h₂ (by simp [hS_eq])
        · exact hm1_S d hdS
        · have := hm₀_ge apex hapexU; omega
      rcases dropP_core_close hpq hno hc' hapexU hap haq had hnd
          (fun hm => (Finset.mem_erase.mp ((mem_l apex).mpr hm)).1 rfl)
          (fun z hz => Finset.mem_of_mem_erase ((mem_l z).mpr hz)) hp4 hq4
          (coreP_H_adj hnq hh₁₂ hwh hpq₁ hwp1 hpq₂ hwp2 hnph₁ hnph₂ h11 h12 h21 h22
            hw11 hw12 hw21 hw22) hm1_all with hC2 | hC3
      · exact Or.inr (Or.inr (Or.inl hC2))
      · exact Or.inr (Or.inr (Or.inr hC3))

private def diam5Spec (d wx wy wa wua i j : ℕ) : ℕ :=
  match i, j with
  | 0, 1 | 1, 0 => 1
  | 0, 2 | 2, 0 => 1
  | 0, 3 | 3, 0 => d
  | 1, 3 | 3, 1 => wx
  | 2, 3 | 3, 2 => wy
  | 1, 4 | 4, 1 => wa
  | 3, 4 | 4, 3 => wua
  | _, _ => 3

private def mDiam5 : ℕ → ℕ | 0 | 1 | 2 => 1 | _ => 0

private def witsDiam5 : List SubWit := [
  .zeroCyc 1 3 [4, 3], .zeroCyc 0 1 [2, 3, 4, 1], .zeroCyc 0 1 [3, 4, 1],
  .zeroCyc 0 1 [2, 3, 1], .zeroCyc 0 2 [3, 2], .zeroCyc 0 1 [3, 1],
  .cfgC3 1 2 [3, 2] [4, 3, 0, 2] [0, 2],
  .cfgC3 1 2 [4, 3, 2] [3, 0, 2] [0, 2],
  .cfgC3 1 2 [3, 2] [0, 3, 2] [0, 2]
]

private theorem witsDiam5_v : witsDiam5.all (validSW 5) = true := by decide +kernel

private def diam5Surv (d wx wy wa wua : ℕ) : Bool :=
  (Nat.beq wx 1 && Nat.beq wy 1 && (Nat.beq d 0 || Nat.beq d 2) &&
    Nat.beq (Nat.mod (Nat.add wa wua) 3) 1) ||
  (Nat.beq wx 2 && Nat.beq wy 0)

private theorem diam5_ok :
    (allN3 fun d => allN3 fun wx => allN3 fun wy => allN3 fun wa => allN3 fun wua =>
      diam5Surv d wx wy wa wua ||
        witsDiam5.any (checkSW (diam5Spec d wx wy wa wua) mDiam5)) = true := by
  decide +kernel

private lemma val_eq_mulSW {c x : ZMod 3} (hc : c ≠ 0) {k : ℕ} (h : (c * x).val = k) :
    x = c * (k : ZMod 3) := by
  rw [← h, ZMod.natCast_zmod_val, zmod3_inv_mulSW hc]

private lemma mul_cast0_eqSW (c : ZMod 3) : c * ((0 : ℕ) : ZMod 3) = 0 := by
  revert c; decide +kernel

private lemma mul_cast1_eqSW (c : ZMod 3) : c * ((1 : ℕ) : ZMod 3) = c := by
  revert c; decide +kernel

private lemma mul_cast2_eqSW (c : ZMod 3) : c * ((2 : ℕ) : ZMod 3) = 2 * c := by
  revert c; decide +kernel

private lemma diam5_force {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U : Finset V} {m₀ : V → ℕ}
    {v x y u₃ a₁ : V} {c : ZMod 3}
    (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0)
    (hnd : ([v, x, y, u₃, a₁] : List V).Nodup)
    (hlU : ∀ z ∈ ([v, x, y, u₃, a₁] : List V), z ∈ U)
    (hmv : 1 ≤ m₀ v) (hmx : 1 ≤ m₀ x) (hmy : 1 ≤ m₀ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvu₃ : G.Adj v u₃)
    (hxu₃ : G.Adj x u₃) (hyu₃ : G.Adj y u₃) (hxa₁ : G.Adj x a₁) (hu₃a₁ : G.Adj u₃ a₁)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c) :
    (ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀) ∨
      (w s(x, u₃) = c ∧ w s(y, u₃) = c ∧ (w s(v, u₃) = 0 ∨ w s(v, u₃) = 2 * c) ∧
        w s(x, a₁) + w s(u₃, a₁) = c) ∨
      (w s(x, u₃) = 2 * c ∧ w s(y, u₃) = 0) := by
  let d := (c * w s(v, u₃)).val
  let wx := (c * w s(x, u₃)).val
  let wy := (c * w s(y, u₃)).val
  let wa := (c * w s(x, a₁)).val
  let wua := (c * w s(u₃, a₁)).val
  have hcov := (allN3_iff _).mp ((allN3_iff _).mp ((allN3_iff _).mp ((allN3_iff _).mp
    ((allN3_iff _).mp diam5_ok d (ZMod.val_lt _)) wx (ZMod.val_lt _))
    wy (ZMod.val_lt _)) wa (ZMod.val_lt _)) wua (ZMod.val_lt _)
  rw [Bool.or_eq_true] at hcov
  rcases hcov with hsurv | hany
  · right
    unfold diam5Surv at hsurv
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hsurv
    rcases hsurv with ⟨⟨⟨hwx1, hwy1⟩, hd02⟩, hmod⟩ | ⟨hwx2, hwy0⟩
    · refine Or.inl ⟨(val_eq_mulSW hc hwx1).trans (mul_cast1_eqSW c),
        (val_eq_mulSW hc hwy1).trans (mul_cast1_eqSW c), ?_, ?_⟩
      · rcases hd02 with hd0 | hd2
        · exact Or.inl ((val_eq_mulSW hc hd0).trans (mul_cast0_eqSW c))
        · exact Or.inr ((val_eq_mulSW hc hd2).trans (mul_cast2_eqSW c))
      · have hmod' : (wa + wua) % 3 = 1 := hmod
        have hcast : (((wa + wua) % 3 : ℕ) : ZMod 3) = ((1 : ℕ) : ZMod 3) :=
          congrArg Nat.cast hmod'
        rw [zmod3_cast_mod (ZMod.val_lt _) (ZMod.val_lt _), ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val, ← mul_add] at hcast
        have hc2 := congrArg (c * ·) hcast
        rwa [zmod3_inv_mulSW hc, mul_cast1_eqSW] at hc2
    · exact Or.inr ⟨(val_eq_mulSW hc hwx2).trans (mul_cast2_eqSW c),
        (val_eq_mulSW hc hwy0).trans (mul_cast0_eqSW c)⟩
  · left
    let l := [v, x, y, u₃, a₁]
    let vtx := nthV v l
    have hinj : ∀ i < 5, ∀ j < 5, vtx i = vtx j → i = j := fun i hi j hj heq =>
      nthV_inj v hnd i (by simpa [l] using hi) j (by simpa [l] using hj) heq
    have hvtxU : ∀ k < 5, vtx k ∈ U := fun k hk =>
      hlU (vtx k) (nthV_mem v (by simpa [l] using hk))
    have hm_le : ∀ k < 5, mDiam5 k ≤ m₀ (vtx k) := fun k hk => by
      match k with
      | 0 => exact hmv
      | 1 => exact hmx
      | 2 => exact hmy
      | 3 | 4 => exact Nat.zero_le _
    refine sound_checkSW_list hno hc hinj hvtxU hm_le (fun i hi j hj hlt => ?_) witsDiam5_v hany
    match i, j with
    | 0, 1 => dsimp only [vtx, l, nthV, diam5Spec]
              exact ⟨hvx, by rw [hwvx]; exact (mul_cast1_eqSW c).symm⟩
    | 1, 0 => dsimp only [vtx, l, nthV, diam5Spec]; rw [Sym2.eq_swap]
              exact ⟨hvx.symm, by rw [hwvx]; exact (mul_cast1_eqSW c).symm⟩
    | 0, 2 => dsimp only [vtx, l, nthV, diam5Spec]
              exact ⟨hvy, by rw [hwvy]; exact (mul_cast1_eqSW c).symm⟩
    | 2, 0 => dsimp only [vtx, l, nthV, diam5Spec]; rw [Sym2.eq_swap]
              exact ⟨hvy.symm, by rw [hwvy]; exact (mul_cast1_eqSW c).symm⟩
    | 0, 3 => exact ⟨hvu₃, val_eq_mulSW hc rfl⟩
    | 3, 0 => rw [Sym2.eq_swap]; exact ⟨hvu₃.symm, val_eq_mulSW hc rfl⟩
    | 1, 3 => exact ⟨hxu₃, val_eq_mulSW hc rfl⟩
    | 3, 1 => rw [Sym2.eq_swap]; exact ⟨hxu₃.symm, val_eq_mulSW hc rfl⟩
    | 2, 3 => exact ⟨hyu₃, val_eq_mulSW hc rfl⟩
    | 3, 2 => rw [Sym2.eq_swap]; exact ⟨hyu₃.symm, val_eq_mulSW hc rfl⟩
    | 1, 4 => exact ⟨hxa₁, val_eq_mulSW hc rfl⟩
    | 4, 1 => rw [Sym2.eq_swap]; exact ⟨hxa₁.symm, val_eq_mulSW hc rfl⟩
    | 3, 4 => exact ⟨hu₃a₁, val_eq_mulSW hc rfl⟩
    | 4, 3 => rw [Sym2.eq_swap]; exact ⟨hu₃a₁.symm, val_eq_mulSW hc rfl⟩
    | 0, 0 | 0, 4 | 4, 0 | 1, 1 | 1, 2 | 2, 1 | 2, 2 | 2, 4 | 4, 2 | 3, 3 | 4, 4 =>
      simp [diam5Spec] at hlt
    | _ + 5, _ => omega
    | _, _ + 5 => omega

private lemma split_path_at_vertex {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {x y u : V} (P : G.Walk x y) (hP : P.IsPath) (hu : u ∈ P.support) :
    ∃ (A : G.Walk x u) (B : G.Walk u y),
      A.IsPath ∧ B.IsPath ∧
      (∀ z ∈ A.support, z ∈ P.support) ∧ (∀ z ∈ B.support, z ∈ P.support) ∧
      (∀ z, z ∈ A.support → z ∈ B.support → z = u) ∧
      edgePathWeight w A + edgePathWeight w B = edgePathWeight w P := by
  induction P with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hu
    subst hu
    refine ⟨Walk.nil, Walk.nil, Walk.IsPath.nil, Walk.IsPath.nil,
      fun _ h => h, fun _ h => h, fun z hz _ => ?_, by simp⟩
    simpa using hz
  | @cons x d y hadj P' ih =>
    by_cases hxu : x = u
    · subst hxu
      refine ⟨Walk.nil, Walk.cons hadj P', Walk.IsPath.nil, hP,
        fun z hz => ?_, fun _ h => h, fun z hz _ => by simpa using hz, by simp⟩
      simp only [Walk.support_nil, List.mem_singleton] at hz
      rw [hz]; exact List.mem_cons_self
    · obtain ⟨hP', hx_not⟩ := (Walk.cons_isPath_iff hadj P').mp hP
      simp only [Walk.support_cons, List.mem_cons] at hu
      obtain ⟨A', B, hA', hB, hA'S, hBS, hinter, hw⟩ := ih hP' (hu.resolve_left (Ne.symm hxu))
      have hx_notA : x ∉ A'.support := fun hm => hx_not (hA'S x hm)
      refine ⟨Walk.cons hadj A', B, (Walk.cons_isPath_iff hadj A').mpr ⟨hA', hx_notA⟩, hB,
        fun z hz => ?_, fun z hz => List.mem_cons_of_mem _ (hBS z hz),
        fun z hzA hzB => ?_, ?_⟩
      · simp only [Walk.support_cons, List.mem_cons] at hz ⊢
        exact hz.imp id (hA'S z)
      · simp only [Walk.support_cons, List.mem_cons] at hzA
        refine hzA.elim (fun e => ?_) (fun h => hinter z h hzB)
        rw [← e] at hx_not; exact (hx_not (hBS z hzB)).elim
      · rw [edgePathWeight_cons, edgePathWeight_cons, add_assoc, hw]

private lemma peel_first_step {V : Type*} {G : SimpleGraph V} {C : Finset V}
    {w : Sym2 V → ZMod 3} {x y u₃ a₁ : V} (P : G.Walk x y) (hP : P.IsPath) (hxy : x ≠ y)
    (hPC : ∀ z ∈ P.support, z ∈ C) (hu₃_not : u₃ ∉ P.support)
    (honly : ∀ z ∈ C, G.Adj x z → z = u₃ ∨ z = a₁) :
    ∃ P₁ : G.Walk a₁ y, P₁.IsPath ∧ (∀ z ∈ P₁.support, z ∈ P.support ∧ z ≠ x) ∧
      w s(x, a₁) + edgePathWeight w P₁ = edgePathWeight w P := by
  cases P with
  | nil => exact (hxy rfl).elim
  | @cons _ s₁ _ hadj₁ P₁ =>
    obtain ⟨hP₁, hx_not⟩ := (Walk.cons_isPath_iff hadj₁ P₁).mp hP
    have hs₁_in : s₁ ∈ (Walk.cons hadj₁ P₁).support :=
      List.mem_cons_of_mem _ P₁.start_mem_support
    have hs₁_ne : s₁ ≠ u₃ := fun e => hu₃_not (by rw [← e]; exact hs₁_in)
    have hs₁_eq : s₁ = a₁ := (honly s₁ (hPC s₁ hs₁_in) hadj₁).resolve_left hs₁_ne
    cases hs₁_eq
    refine ⟨P₁, hP₁, fun z hz => ⟨List.mem_cons_of_mem _ hz, fun e => ?_⟩,
      (edgePathWeight_cons hadj₁ P₁ w).symm⟩
    rw [e] at hz; exact hx_not hz

private lemma zmod3_leg_c (c wa wb wq wub : ZMod 3)
    (h0 : wa + wb + wq = 0) (hb : wb + wub = c) (heq : wb = c) :
    wa + (wq + wub) + c + 0 = 0 := by
  revert c wa wb wq wub h0 hb heq; decide +kernel

private lemma zmod3_leg_2c (c wa wb wq wub : ZMod 3)
    (h0 : wa + wb + wq = 0) (hb : wb + wub = c) (heq : wb = c * ((2 : ℕ) : ZMod 3)) :
    wa + (wq + wub) + c + c + c = 0 := by
  revert c wa wb wq wub h0 hb heq; decide +kernel

private lemma force_leg_zero {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {v x y u₃ a₁ b₁ : V} {c : ZMod 3}
    (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0)
    (hxy : x ≠ y) (hyu₃_ne : y ≠ u₃) (hxu₃_ne : x ≠ u₃) (hvy_ne : v ≠ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvu₃ : G.Adj v u₃) (hyu₃ : G.Adj y u₃)
    (hxa₁ : G.Adj x a₁) (hu₃b₁ : G.Adj u₃ b₁)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    (hwvu₃ : w s(v, u₃) = 0) (hwyu₃ : w s(y, u₃) = c)
    {Q : G.Walk a₁ b₁} (hQ : Q.IsPath)
    (hQ_avoid : ∀ z ∈ Q.support, z ≠ v ∧ z ≠ x ∧ z ≠ y ∧ z ≠ u₃)
    (hwQ : w s(x, a₁) + w s(y, b₁) + edgePathWeight w Q = 0)
    (hsum_b : w s(y, b₁) + w s(u₃, b₁) = c) :
    w s(y, b₁) = 0 ∧ w s(u₃, b₁) = c := by
  have hu₃_notQ : u₃ ∉ Q.support := fun hm => (hQ_avoid u₃ hm).2.2.2 rfl
  let Qu : G.Walk a₁ u₃ := Q.concat hu₃b₁.symm
  have hQu : Qu.IsPath := hQ.concat hu₃_notQ hu₃b₁.symm
  have hx_notQu : x ∉ Qu.support := by
    simp only [Qu, Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (hm | heq)
    · exact (hQ_avoid x hm).2.1 rfl
    · exact hxu₃_ne heq
  let M₁ : G.Walk x u₃ := Walk.cons hxa₁ Qu
  have hM₁ : M₁.IsPath := (Walk.cons_isPath_iff hxa₁ Qu).mpr ⟨hQu, hx_notQu⟩
  have hv_notM₁ : v ∉ M₁.support := by
    simp only [M₁, Qu, Walk.support_cons, Walk.support_concat, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false]
    rintro (heq | hm | heq)
    · exact hvx.ne heq
    · exact (hQ_avoid v hm).1 rfl
    · exact hvu₃.ne heq
  have hy_notM₁ : y ∉ M₁.support := by
    simp only [M₁, Qu, Walk.support_cons, Walk.support_concat, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false]
    rintro (heq | hm | heq)
    · exact hxy heq.symm
    · exact (hQ_avoid y hm).2.2.1 rfl
    · exact hyu₃_ne heq
  have hwM₁ : edgePathWeight w M₁ = w s(x, a₁) + (edgePathWeight w Q + w s(u₃, b₁)) := by
    simp [M₁, Qu, Sym2.eq_swap]
  rcases zmod3_surj_mul hc (w s(y, b₁)) with hwb0 | hwb1 | hwb2
  · rw [mul_cast0_eqSW] at hwb0
    exact ⟨hwb0, by rwa [hwb0, zero_add] at hsum_b⟩
  · rw [mul_cast1_eqSW] at hwb1
    have hcyc := cons_concat_isCycle hM₁ hxu₃_ne hv_notM₁ hvx hvu₃.symm
    have hsum : ((Walk.cons hvx (M₁.concat hvu₃.symm)).edges.map w).sum = 0 := by
      rw [sum_edges_cons_concat, hwM₁, hwvx, Sym2.eq_swap (a := u₃) (b := v), hwvu₃]
      exact zmod3_leg_c c _ _ _ _ hwQ hsum_b hwb1
    exact (hno v _ hcyc hsum).elim
  · let M₂ : G.Walk x y := M₁.concat hyu₃.symm
    have hM₂ : M₂.IsPath := hM₁.concat hy_notM₁ hyu₃.symm
    have hv_notM₂ : v ∉ M₂.support := by
      simp only [M₂, Walk.support_concat, List.mem_append, List.mem_singleton]
      rintro (hm | heq)
      · exact hv_notM₁ hm
      · exact hvy_ne heq
    have hcyc := cons_concat_isCycle hM₂ hxy hv_notM₂ hvx hvy.symm
    have hsum : ((Walk.cons hvx (M₂.concat hvy.symm)).edges.map w).sum = 0 := by
      rw [sum_edges_cons_concat, edgePathWeight_concat, hwM₁,
        Sym2.eq_swap (a := u₃) (b := y), hwyu₃, hwvx, Sym2.eq_swap (a := y) (b := v), hwvy]
      exact zmod3_leg_2c c _ _ _ _ hwQ hsum_b hwb2
    exact (hno v _ hcyc hsum).elim

private lemma zmod3_c_add_eq_zero {c b : ZMod 3} (h : c + b = 0) : b = 2 * c := by
  revert c b h; decide +kernel

private lemma zmod3_c_zero_c_c (c : ZMod 3) : 0 + c + c + c = 0 := by
  revert c; decide +kernel

private lemma zmod3_2c_c_zero (c : ZMod 3) : 2 * c + c + 0 = 0 := by
  revert c; decide +kernel

private lemma zmod3_c_2c_c (c : ZMod 3) : c + (2 * c + (c + 0)) = c := by
  revert c; decide +kernel

private lemma zmod3_c_c_eq_2c (c : ZMod 3) : c + (c + 0) = 2 * c := by
  revert c; decide +kernel

private lemma c3_of_d_eq_2c {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U C : Finset V} {m₀ : V → ℕ}
    {v x y u₃ : V} {c : ZMod 3} (hc : c ≠ 0)
    (hC_sub : C ⊆ U) (hvU : v ∈ U) (hxU : x ∈ U) (hyU : y ∈ U) (hu₃U : u₃ ∈ U)
    (hxy : x ≠ y) (hmx : 1 ≤ m₀ x) (hmy : 1 ≤ m₀ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvu₃ : G.Adj v u₃)
    (hxu₃ : G.Adj x u₃) (hyu₃ : G.Adj y u₃)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    (hwvu₃ : w s(v, u₃) = 2 * c) (hwyu₃ : w s(y, u₃) = c)
    {P₀ : G.Walk x y} (hP₀ : P₀.IsPath) (hP₀C : ∀ z ∈ P₀.support, z ∈ C)
    (hwP₀ : edgePathWeight w P₀ = 0) : ConfigC3 G w U m₀ := by
  refine ⟨x, hxU, y, hyU, hxy, hmx, hmy, fun t => ?_⟩
  rcases zmod3_surj_mul hc t with rfl | rfl | rfl
  · exact ⟨P₀, hP₀, fun z hz => hC_sub (hP₀C z hz), by rw [hwP₀, mul_cast0_eqSW]⟩
  · let Q₁ : G.Walk x y := Walk.cons hvx.symm (Walk.cons hvu₃ (Walk.cons hyu₃.symm Walk.nil))
    have hQ₁ : Q₁.IsPath := by
      rw [Walk.cons_isPath_iff]; refine ⟨?_, by simp [hvx.ne', hxu₃.ne, hxy]⟩
      rw [Walk.cons_isPath_iff]; exact ⟨hyu₃.symm.isPath_toWalk, by simp [hvu₃.ne, hvy.ne]⟩
    refine ⟨Q₁, hQ₁, fun z hz => ?_, ?_⟩
    · simp only [Q₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    · simp only [Q₁, edgePathWeight_cons, edgePathWeight_nil]
      rw [Sym2.eq_swap (a := x) (b := v), Sym2.eq_swap (a := u₃) (b := y),
        hwvx, hwvu₃, hwyu₃, mul_cast1_eqSW]
      exact zmod3_c_2c_c c
  · let Q₂ : G.Walk x y := Walk.cons hvx.symm (Walk.cons hvy Walk.nil)
    have hQ₂ : Q₂.IsPath := by
      rw [Walk.cons_isPath_iff]; exact ⟨hvy.isPath_toWalk, by simp [hvx.ne', hxy]⟩
    refine ⟨Q₂, hQ₂, fun z hz => ?_, ?_⟩
    · simp only [Q₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · simp only [Q₂, edgePathWeight_cons, edgePathWeight_nil]
      rw [Sym2.eq_swap (a := x) (b := v), hwvx, hwvy, mul_cast2_eqSW]
      exact zmod3_c_c_eq_2c c

private lemma not_u3_mem_P0 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {C : Finset V}
    {v x y u₃ : V} {c : ZMod 3} (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0)
    (hv_notC : v ∉ C) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvu₃ : G.Adj v u₃)
    (hxu₃ : G.Adj x u₃) (hyu₃ : G.Adj y u₃)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    (hwvu₃ : w s(v, u₃) = 0) (hwyu₃ : w s(y, u₃) = c)
    {P₀ : G.Walk x y} (hP₀ : P₀.IsPath) (hP₀C : ∀ z ∈ P₀.support, z ∈ C)
    (hwP₀ : edgePathWeight w P₀ = 0) : u₃ ∉ P₀.support := by
  intro hu₃P₀
  obtain ⟨A, B, hA, hB, hAS, hBS, hinter, hwAB⟩ := split_path_at_vertex (w := w) P₀ hP₀ hu₃P₀
  rw [hwP₀] at hwAB
  have hv_notA : v ∉ A.support := fun hm => hv_notC (hP₀C v (hAS v hm))
  have hv_notB : v ∉ B.reverse.support := fun hm =>
    hv_notC (hP₀C v (hBS v (by simpa [Walk.support_reverse] using hm)))
  rcases zmod3_surj_mul hc (edgePathWeight w A) with hwA0 | hwA1 | hwA2
  · rw [mul_cast0_eqSW] at hwA0
    have hy_notA : y ∉ A.support := fun hm => hyu₃.ne (hinter y hm B.end_mem_support)
    let Ay : G.Walk x y := A.concat hyu₃.symm
    have hv_notAy : v ∉ Ay.support := by
      simp only [Ay, Walk.support_concat, List.mem_append, List.not_mem_nil,
        List.mem_cons, or_false]
      exact fun h => h.elim hv_notA hvy.ne
    have hcyc := cons_concat_isCycle (hA.concat hy_notA hyu₃.symm) hxy hv_notAy hvx hvy.symm
    have hsum : ((Walk.cons hvx (Ay.concat hvy.symm)).edges.map w).sum = 0 := by
      rw [sum_edges_cons_concat, edgePathWeight_concat, hwA0,
        Sym2.eq_swap (a := u₃) (b := y), Sym2.eq_swap (a := y) (b := v), hwyu₃, hwvx, hwvy]
      exact zmod3_c_zero_c_c c
    exact hno v _ hcyc hsum
  · rw [mul_cast1_eqSW] at hwA1
    have hwB2 : edgePathWeight w B = 2 * c := zmod3_c_add_eq_zero (by rwa [hwA1] at hwAB)
    have hcyc := cons_concat_isCycle hB.reverse hyu₃.ne hv_notB hvy hvu₃.symm
    have hsum : ((Walk.cons hvy (B.reverse.concat hvu₃.symm)).edges.map w).sum = 0 := by
      rw [sum_edges_cons_concat, edgePathWeight_reverse, hwB2, hwvy,
        Sym2.eq_swap (a := u₃) (b := v), hwvu₃]
      exact zmod3_2c_c_zero c
    exact hno v _ hcyc hsum
  · rw [mul_cast2_eqSW] at hwA2
    have hcyc := cons_concat_isCycle hA hxu₃.ne hv_notA hvx hvu₃.symm
    have hsum : ((Walk.cons hvx (A.concat hvu₃.symm)).edges.map w).sum = 0 := by
      rw [sum_edges_cons_concat, hwA2, hwvx, Sym2.eq_swap (a := u₃) (b := v), hwvu₃]
      exact zmod3_2c_c_zero c
    exact hno v _ hcyc hsum

private lemma walk_via_u3_in_R {V : Type*} {G : SimpleGraph V} {R : Finset V}
    {u₃ a b : V} (hu₃R : u₃ ∈ R) (haR : a ∈ R) (hbR : b ∈ R)
    (ha : a = u₃ ∨ G.Adj u₃ a) (hb : b = u₃ ∨ G.Adj u₃ b) :
    ∃ W : G.Walk a b, ∀ z ∈ W.support, z ∈ R := by
  have h1 : ∃ W₁ : G.Walk a u₃, ∀ z ∈ W₁.support, z ∈ R := by
    rcases ha with rfl | hadj
    · exact ⟨Walk.nil, fun z hz => by
        simp only [Walk.support_nil, List.mem_singleton] at hz; rwa [hz]⟩
    · refine ⟨Walk.cons hadj.symm Walk.nil, fun z hz => ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      exact hz.elim (fun e => by rwa [e]) (fun e => by rwa [e])
  have h2 : ∃ W₂ : G.Walk u₃ b, ∀ z ∈ W₂.support, z ∈ R := by
    rcases hb with rfl | hadj
    · exact ⟨Walk.nil, fun z hz => by
        simp only [Walk.support_nil, List.mem_singleton] at hz; rwa [hz]⟩
    · refine ⟨Walk.cons hadj Walk.nil, fun z hz => ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      exact hz.elim (fun e => by rwa [e]) (fun e => by rwa [e])
  obtain ⟨W₁, hW₁⟩ := h1; obtain ⟨W₂, hW₂⟩ := h2
  refine ⟨W₁.append W₂, fun z hz => ?_⟩
  rw [Walk.mem_support_append_iff] at hz
  exact hz.elim (hW₁ z) (hW₂ z)

private lemma reroute_walk_to_R {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C : Finset V} {x y u₃ : V} (hnxy : ¬ G.Adj x y) (hu₃R : u₃ ∈ (C.erase x).erase y)
    (hx_star : ∀ z ∈ C, G.Adj x z → z = u₃ ∨ G.Adj u₃ z)
    (hy_star : ∀ z ∈ C, G.Adj y z → z = u₃ ∨ G.Adj u₃ z) :
    ∀ (n : ℕ) {s t : V} (W : G.Walk s t), W.length ≤ n →
      s ∈ (C.erase x).erase y → t ∈ (C.erase x).erase y →
      (∀ z ∈ W.support, z ∈ C) →
      ∃ W' : G.Walk s t, ∀ z ∈ W'.support, z ∈ (C.erase x).erase y := by
  intro n
  induction n with
  | zero =>
    intro s t W hlen hs _ _
    cases W with
    | nil =>
      exact ⟨Walk.nil, fun z hz => by
        simp only [Walk.support_nil, List.mem_singleton] at hz; rwa [hz]⟩
    | cons _ _ => rw [Walk.length_cons] at hlen; omega
  | succ n ih =>
    intro s t W hlen hs ht hWC
    cases W with
    | nil =>
      exact ⟨Walk.nil, fun z hz => by
        simp only [Walk.support_nil, List.mem_singleton] at hz; rwa [hz]⟩
    | @cons _ m _ hadj₁ W₁ =>
      let R := (C.erase x).erase y
      by_cases hmR : m ∈ R
      · rw [Walk.length_cons] at hlen
        obtain ⟨W₁', hW₁'⟩ := ih W₁ (by omega) hmR ht
          (fun z hz => hWC z (List.mem_cons_of_mem _ hz))
        refine ⟨Walk.cons hadj₁ W₁', fun z hz => ?_⟩
        simp only [Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun e => by rwa [e]) (hW₁' z)
      · have hmC : m ∈ C := hWC m (List.mem_cons_of_mem _ W₁.start_mem_support)
        have hxy_m : m = x ∨ m = y := by
          by_cases hmx : m = x
          · exact Or.inl hmx
          · by_cases hmy : m = y
            · exact Or.inr hmy
            · exact (hmR (Finset.mem_erase.mpr ⟨hmy, Finset.mem_erase.mpr ⟨hmx, hmC⟩⟩)).elim
        cases W₁ with
        | nil => exact (hmR ht).elim
        | @cons _ s' _ hadj₂ W₂ =>
          rw [Walk.length_cons, Walk.length_cons] at hlen
          have hsC : s ∈ C := hWC s List.mem_cons_self
          have hs'C : s' ∈ C := hWC s' (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ W₂.start_mem_support))
          have hmid : s' ∈ R ∧ ∃ Wm : G.Walk s s', ∀ z ∈ Wm.support, z ∈ R := by
            rcases hxy_m with rfl | rfl
            · have hs'R : s' ∈ R := Finset.mem_erase.mpr
                ⟨fun e => by cases e; exact hnxy hadj₂,
                  Finset.mem_erase.mpr ⟨hadj₂.ne', hs'C⟩⟩
              exact ⟨hs'R, walk_via_u3_in_R hu₃R hs hs'R
                (hx_star s hsC hadj₁.symm) (hx_star s' hs'C hadj₂)⟩
            · have hs'R : s' ∈ R := Finset.mem_erase.mpr ⟨hadj₂.ne',
                Finset.mem_erase.mpr
                  ⟨fun e => by cases e; exact hnxy hadj₂.symm, hs'C⟩⟩
              exact ⟨hs'R, walk_via_u3_in_R hu₃R hs hs'R
                (hy_star s hsC hadj₁.symm) (hy_star s' hs'C hadj₂)⟩
          obtain ⟨hs'R, Wm, hWm⟩ := hmid
          obtain ⟨W₂', hW₂'⟩ := ih W₂ (by omega) hs'R ht
            (fun z hz => hWC z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
          refine ⟨Wm.append W₂', fun z hz => ?_⟩
          rw [Walk.mem_support_append_iff] at hz
          exact hz.elim (hWm z) (hW₂' z)

private lemma isConnSet_R_vx {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C : Finset V} {x y u₃ : V} (hC_conn : IsConnSet G C) (hnxy : ¬ G.Adj x y)
    (hu₃R : u₃ ∈ (C.erase x).erase y)
    (hx_star : ∀ z ∈ C, G.Adj x z → z = u₃ ∨ G.Adj u₃ z)
    (hy_star : ∀ z ∈ C, G.Adj y z → z = u₃ ∨ G.Adj u₃ z) :
    IsConnSet G ((C.erase x).erase y) := by
  refine ⟨⟨u₃, hu₃R⟩, fun a ha b hb => ?_⟩
  have haC : a ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)
  have hbC : b ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb)
  obtain ⟨W, _, hWC⟩ := hC_conn.2 a haC b hbC
  obtain ⟨W', hW'⟩ := reroute_walk_to_R hnxy hu₃R hx_star hy_star W.length W le_rfl ha hb hWC
  exact ⟨W'.bypass, W'.bypass_isPath, fun z hz => hW' z (W'.support_bypass_subset_support hz)⟩

private lemma zmod3_4c_eq_c (c : ZMod 3) : c + (c + (c + (c + 0))) = c := by
  revert c; decide +kernel

private lemma c3_x_a1_diamond {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U : Finset V} {m₀ : V → ℕ}
    {v x y u₃ a₁ : V} {c : ZMod 3} (hc : c ≠ 0)
    (hvU : v ∈ U) (hxU : x ∈ U) (hyU : y ∈ U) (hu₃U : u₃ ∈ U) (ha₁U : a₁ ∈ U)
    (hxy : x ≠ y) (hva₁ : v ≠ a₁) (hvu₃ : v ≠ u₃) (hya₁ : y ≠ a₁)
    (hmx : 1 ≤ m₀ x) (hma₁ : 1 ≤ m₀ a₁)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxu₃ : G.Adj x u₃) (hyu₃ : G.Adj y u₃)
    (hxa₁ : G.Adj x a₁) (hu₃a₁ : G.Adj u₃ a₁)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    (hwxu₃ : w s(x, u₃) = c) (hwyu₃ : w s(y, u₃) = c)
    (hwxa₁ : w s(x, a₁) = 0) (hwu₃a₁ : w s(u₃, a₁) = c) :
    ConfigC3 G w U m₀ := by
  refine ⟨x, hxU, a₁, ha₁U, hxa₁.ne, hmx, hma₁, fun t => ?_⟩
  rcases zmod3_surj_mul hc t with rfl | rfl | rfl
  · refine ⟨Walk.cons hxa₁ Walk.nil, hxa₁.isPath_toWalk, fun z hz => ?_, ?_⟩
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> assumption
    · simp [hwxa₁]
  · let P₁ : G.Walk x a₁ :=
      Walk.cons hvx.symm (Walk.cons hvy (Walk.cons hyu₃ (Walk.cons hu₃a₁ Walk.nil)))
    have hP₁ : P₁.IsPath := by
      rw [Walk.cons_isPath_iff]; refine ⟨?_, by simp [hvx.ne', hxy, hxu₃.ne, hxa₁.ne]⟩
      rw [Walk.cons_isPath_iff]; refine ⟨?_, by simp [hvy.ne, hvu₃, hva₁]⟩
      rw [Walk.cons_isPath_iff]; exact ⟨hu₃a₁.isPath_toWalk, by simp [hyu₃.ne, hya₁]⟩
    refine ⟨P₁, hP₁, fun z hz => ?_, ?_⟩
    · simp only [P₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
    · simp only [P₁, edgePathWeight_cons, edgePathWeight_nil]
      rw [Sym2.eq_swap (a := x) (b := v), hwvx, hwvy, hwyu₃, hwu₃a₁, mul_cast1_eqSW]
      exact zmod3_4c_eq_c c
  · let P₂ : G.Walk x a₁ := Walk.cons hxu₃ (Walk.cons hu₃a₁ Walk.nil)
    have hP₂ : P₂.IsPath := by
      rw [Walk.cons_isPath_iff]; exact ⟨hu₃a₁.isPath_toWalk, by simp [hxu₃.ne, hxa₁.ne]⟩
    refine ⟨P₂, hP₂, fun z hz => ?_, ?_⟩
    · simp only [P₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · simp only [P₂, edgePathWeight_cons, edgePathWeight_nil]
      rw [hwxu₃, hwu₃a₁, mul_cast2_eqSW]; exact zmod3_c_c_eq_2c c

private lemma path_u3_a1_in_R_eq_c {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {R : Finset V}
    {v x y u₃ a₁ : V} {c : ZMod 3} (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0)
    (hv_notR : v ∉ R) (hx_notR : x ∉ R) (hy_notR : y ∉ R)
    (hxy : x ≠ y) (hxu₃_ne : x ≠ u₃)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvu₃ : G.Adj v u₃)
    (hyu₃ : G.Adj y u₃) (hxa₁ : G.Adj x a₁)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    (hwvu₃ : w s(v, u₃) = 0) (hwyu₃ : w s(y, u₃) = c) (hwxa₁ : w s(x, a₁) = 0)
    {P : G.Walk u₃ a₁} (hP : P.IsPath) (hPR : ∀ z ∈ P.support, z ∈ R) :
    edgePathWeight w P = c := by
  have hv_notP : v ∉ P.support := fun hm => hv_notR (hPR v hm)
  have hx_notP : x ∉ P.support := fun hm => hx_notR (hPR x hm)
  have hy_notP : y ∉ P.support := fun hm => hy_notR (hPR y hm)
  let Px : G.Walk u₃ x := P.concat hxa₁.symm
  have hPx : Px.IsPath := hP.concat hx_notP hxa₁.symm
  have hv_notPx : v ∉ Px.support := by
    simp only [Px, Walk.support_concat, List.mem_append, List.not_mem_nil,
      List.mem_cons, or_false]
    exact fun h => h.elim hv_notP hvx.ne
  have hy_notPx : y ∉ Px.support := by
    simp only [Px, Walk.support_concat, List.mem_append, List.not_mem_nil,
      List.mem_cons, or_false]
    exact fun h => h.elim hy_notP hxy.symm
  rcases zmod3_surj_mul hc (edgePathWeight w P) with hw0 | hw1 | hw2
  · rw [mul_cast0_eqSW] at hw0
    let Pyx : G.Walk y x := Walk.cons hyu₃ Px
    have hPyx : Pyx.IsPath := (Walk.cons_isPath_iff hyu₃ Px).mpr ⟨hPx, hy_notPx⟩
    have hv_notPyx : v ∉ Pyx.support := by
      simp only [Pyx, Walk.support_cons, List.mem_cons]
      exact fun h => h.elim hvy.ne hv_notPx
    have hcyc := cons_concat_isCycle hPyx hxy.symm hv_notPyx hvy hvx.symm
    have hsum : ((Walk.cons hvy (Pyx.concat hvx.symm)).edges.map w).sum = 0 := by
      dsimp only [Pyx, Px]
      rw [sum_edges_cons_concat, edgePathWeight_cons, edgePathWeight_concat,
        hw0, hwyu₃, Sym2.eq_swap (a := a₁) (b := x), hwxa₁, hwvy,
        Sym2.eq_swap (a := x) (b := v), hwvx]
      simpa using zmod3_c_zero_c_c c
    exact (hno v _ hcyc hsum).elim
  · exact hw1.trans (mul_cast1_eqSW c)
  · rw [mul_cast2_eqSW] at hw2
    have hcyc := cons_concat_isCycle hPx hxu₃_ne.symm hv_notPx hvu₃ hvx.symm
    have hsum : ((Walk.cons hvu₃ (Px.concat hvx.symm)).edges.map w).sum = 0 := by
      dsimp only [Px]
      rw [sum_edges_cons_concat, edgePathWeight_concat, hw2,
        Sym2.eq_swap (a := a₁) (b := x), hwxa₁, hwvu₃,
        Sym2.eq_swap (a := x) (b := v), hwvx]
      simpa using zmod3_2c_c_zero c
    exact (hno v _ hcyc hsum).elim

private lemma zmod3_c_zero_c_c_zero (c : ZMod 3) : 0 + (c + 0) + c + c = 0 := by
  revert c; decide +kernel

private lemma not_path_a1_b1_wt_c {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {R : Finset V}
    {v x y a₁ b₁ : V} {c : ZMod 3} (hno : NoZeroEdgeCycle G w)
    (hv_notR : v ∉ R) (hx_notR : x ∉ R) (hy_notR : y ∉ R) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxa₁ : G.Adj x a₁) (hyb₁ : G.Adj y b₁)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    (hwxa₁ : w s(x, a₁) = 0) (hwyb₁ : w s(y, b₁) = 0)
    {P : G.Walk a₁ b₁} (hP : P.IsPath) (hPR : ∀ z ∈ P.support, z ∈ R) :
    edgePathWeight w P ≠ c := by
  intro hwc
  have hv_notP : v ∉ P.support := fun hm => hv_notR (hPR v hm)
  have hx_notP : x ∉ P.support := fun hm => hx_notR (hPR x hm)
  have hy_notP : y ∉ P.support := fun hm => hy_notR (hPR y hm)
  let Py : G.Walk a₁ y := P.concat hyb₁.symm
  have hPy : Py.IsPath := hP.concat hy_notP hyb₁.symm
  have hx_notPy : x ∉ Py.support := by
    simp only [Py, Walk.support_concat, List.mem_append, List.not_mem_nil,
      List.mem_cons, or_false]
    exact fun h => h.elim hx_notP hxy
  let Pxy : G.Walk x y := Walk.cons hxa₁ Py
  have hPxy : Pxy.IsPath := (Walk.cons_isPath_iff hxa₁ Py).mpr ⟨hPy, hx_notPy⟩
  have hv_notPxy : v ∉ Pxy.support := by
    simp only [Pxy, Py, Walk.support_cons, Walk.support_concat, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false]
    rintro (heq | hm | heq)
    · exact hvx.ne heq
    · exact hv_notP hm
    · exact hvy.ne heq
  have hcyc := cons_concat_isCycle hPxy hxy hv_notPxy hvx hvy.symm
  have hsum : ((Walk.cons hvx (Pxy.concat hvy.symm)).edges.map w).sum = 0 := by
    dsimp only [Pxy, Py]
    rw [sum_edges_cons_concat, edgePathWeight_cons, edgePathWeight_concat,
      hwxa₁, hwc, Sym2.eq_swap (a := b₁) (b := y), hwyb₁, hwvx,
      Sym2.eq_swap (a := y) (b := v), hwvy]
    exact zmod3_c_zero_c_c_zero c
  exact hno v _ hcyc hsum

private lemma degIn_U_eq_degIn_R {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U C : Finset V} {v x y z : V}
    (hvU : v ∈ U) (hCE : C = U.erase v) (hxC : x ∈ C) (hy_rx : y ∈ C.erase x)
    (hzR : z ∈ (C.erase x).erase y) :
    degIn G U z = degIn G ((C.erase x).erase y) z +
      (if G.Adj y z then 1 else 0) + (if G.Adj x z then 1 else 0) +
      (if G.Adj v z then 1 else 0) := by
  have hzCx : z ∈ C.erase x := Finset.mem_of_mem_erase hzR
  have hzC : z ∈ C := Finset.mem_of_mem_erase hzCx
  have hzE : z ∈ U.erase v := hCE ▸ hzC
  have h1 := degIn_eq_erase_add_ite G hvU hzE
  rw [← hCE] at h1
  have h2 := degIn_eq_erase_add_ite G hxC hzCx
  have h3 := degIn_eq_erase_add_ite G hy_rx hzR
  rw [h1, h2, h3]

private lemma walk_trapped_in_set {V : Type*} {G : SimpleGraph V} {K E : Finset V}
    (htrap : ∀ a ∈ K, ∀ b ∈ E, G.Adj a b → b ∈ K) :
    ∀ {a b : V} (W : G.Walk a b), a ∈ K → (∀ z ∈ W.support, z ∈ E) → b ∈ K := by
  intro a b W
  induction W with
  | nil => exact fun ha _ => ha
  | @cons a d b hadj W' ih =>
    intro ha hWE
    exact ih (htrap a ha d (hWE d (List.mem_cons_of_mem _ W'.start_mem_support)) hadj)
      (fun z hz => hWE z (List.mem_cons_of_mem _ hz))

private lemma degIn_R_u3_ge_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U C : Finset V} {v x y u₃ a₁ b₁ : V}
    (hvU : v ∈ U) (hCE : C = U.erase v) (hxC : x ∈ C) (hy_rx : y ∈ C.erase x)
    (h2conn : ∀ z ∈ U, IsConnSet G (U.erase z))
    (hu₃R : u₃ ∈ (C.erase x).erase y)
    (ha₁R : a₁ ∈ (C.erase x).erase y) (hb₁R : b₁ ∈ (C.erase x).erase y)
    (hxa₁ : G.Adj x a₁) (hyb₁ : G.Adj y b₁) (hu₃a₁ : G.Adj u₃ a₁) (hu₃b₁ : G.Adj u₃ b₁)
    (hv_only : ∀ z ∈ U, G.Adj v z → z = x ∨ z = y ∨ z = u₃)
    (hx_only : ∀ z ∈ C, G.Adj x z → z = u₃ ∨ z = a₁)
    (hy_only : ∀ z ∈ C, G.Adj y z → z = u₃ ∨ z = b₁)
    (ha₁_deg4 : 4 ≤ degIn G U a₁) :
    2 ≤ degIn G ((C.erase x).erase y) u₃ := by
  let R := (C.erase x).erase y
  by_cases hab : a₁ = b₁
  · rw [← hab] at hyb₁ hy_only
    by_contra! hlt
    have hpos : 1 ≤ degIn G R u₃ :=
      Finset.card_pos.mpr ⟨a₁, Finset.mem_filter.mpr ⟨ha₁R, hu₃a₁⟩⟩
    have hd1 : degIn G R u₃ = 1 := by dsimp only [R] at hlt hpos ⊢; omega
    obtain ⟨q₀, _, _, hq₀_only⟩ := exists_unique_neighbor_of_degIn_one hd1
    have hqa : a₁ = q₀ := hq₀_only a₁ ha₁R hu₃a₁
    have hu₃_onlyR : ∀ z ∈ R, G.Adj u₃ z → z = a₁ := fun z hz ha =>
      (hq₀_only z hz ha).trans hqa.symm
    have ha₁C : a₁ ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha₁R)
    have ha₁U : a₁ ∈ U := Finset.mem_of_mem_erase (hCE ▸ ha₁C)
    have hva₁ : ¬ G.Adj v a₁ := fun ha => by
      rcases hv_only a₁ ha₁U ha with rfl | rfl | rfl
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha₁R)).1 rfl
      · exact (Finset.mem_erase.mp ha₁R).1 rfl
      · exact hu₃a₁.ne rfl
    have hdeg_a1 := degIn_U_eq_degIn_R (G := G) hvU hCE hxC hy_rx ha₁R
    simp only [hxa₁, hyb₁, hva₁, ↓reduceIte, add_zero] at hdeg_a1
    have hdR_a1 : 2 ≤ degIn G R a₁ := by dsimp only [R]; omega
    have hex_z0 : ∃ z₀ ∈ R, z₀ ≠ u₃ ∧ G.Adj a₁ z₀ := by
      by_contra! hall
      have hle : degIn G R a₁ ≤ 1 := by
        unfold degIn
        calc (R.filter (G.Adj a₁)).card ≤ ({u₃} : Finset V).card :=
              Finset.card_le_card fun z hz => by
                obtain ⟨hzR, hadj⟩ := Finset.mem_filter.mp hz
                rw [Finset.mem_singleton]
                by_contra hzu
                exact hall z hzR hzu hadj
          _ = 1 := Finset.card_singleton u₃
      omega
    obtain ⟨z₀, hz₀R, hz₀u₃, ha₁z₀⟩ := hex_z0
    have hz₀C : z₀ ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz₀R)
    have hz₀U : z₀ ∈ U := Finset.mem_of_mem_erase (hCE ▸ hz₀C)
    have hva₁_ne : v ≠ a₁ := fun e => (Finset.mem_erase.mp (hCE ▸ ha₁C)).1 e.symm
    have hvE : v ∈ U.erase a₁ := Finset.mem_erase.mpr ⟨hva₁_ne, hvU⟩
    have hz₀E : z₀ ∈ U.erase a₁ := Finset.mem_erase.mpr ⟨ha₁z₀.ne', hz₀U⟩
    obtain ⟨W, _, hWE⟩ := (h2conn a₁ ha₁U).2 v hvE z₀ hz₀E
    let K : Finset V := {v, x, y, u₃}
    have htrap : ∀ s ∈ K, ∀ t ∈ U.erase a₁, G.Adj s t → t ∈ K := by
      intro s hsK t htE hadj
      obtain ⟨hta₁, htU⟩ := Finset.mem_erase.mp htE
      by_cases htv : t = v
      · simp [K, htv]
      · have htC : t ∈ C := hCE ▸ Finset.mem_erase.mpr ⟨htv, htU⟩
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at hsK ⊢
        rcases hsK with rfl | rfl | rfl | rfl
        · exact Or.inr (hv_only t htU hadj)
        · exact Or.inr (Or.inr (Or.inr ((hx_only t htC hadj).resolve_right hta₁)))
        · exact Or.inr (Or.inr (Or.inr ((hy_only t htC hadj).resolve_right hta₁)))
        · by_cases htx : t = x
          · exact Or.inr (Or.inl htx)
          · by_cases hty : t = y
            · exact Or.inr (Or.inr (Or.inl hty))
            · have htR : t ∈ R := Finset.mem_erase.mpr ⟨hty, Finset.mem_erase.mpr ⟨htx, htC⟩⟩
              exact (hta₁ (hu₃_onlyR t htR hadj)).elim
    have hz₀K : z₀ ∈ K := walk_trapped_in_set htrap W (by simp [K]) hWE
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hz₀K
    rcases hz₀K with rfl | rfl | rfl | hzu
    · exact (Finset.mem_erase.mp (hCE ▸ hz₀C)).1 rfl
    · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz₀R)).1 rfl
    · exact (Finset.mem_erase.mp hz₀R).1 rfl
    · exact hz₀u₃ hzu
  · exact two_adj_degIn_ge_two ha₁R hb₁R hab hu₃a₁ hu₃b₁

private lemma rvx_hih_discharge {V : Type} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {U C : Finset V} {m₀ : V → ℕ} {v x y u₃ a₁ b₁ : V} {c : ZMod 3}
    (hIH : ∀ (S : Finset V) (ms : V → ℕ),
      S.card < U.card → IsConnSet G S → (∀ u ∈ S, 4 ≤ degIn G S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G w S ms ∨ ConfigC3 G w S ms ∨
        ∃ Vc r L f, EscapingCore G w Vc r ∧ PendantDecomp G S Vc r L f)
    (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0)
    (hvU : v ∈ U) (hCE : C = U.erase v) (hC_conn : IsConnSet G C)
    (h2conn : ∀ z ∈ U, IsConnSet G (U.erase z))
    (hd3 : ∀ u ∈ U, 3 ≤ degIn G U u) (hm₀_ge : ∀ u ∈ U, 4 - degIn G U u ≤ m₀ u)
    (hmv : 1 ≤ m₀ v) (hmx : 1 ≤ m₀ x) (hmy : 1 ≤ m₀ y)
    (hxC : x ∈ C) (hyC : y ∈ C) (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hu₃R : u₃ ∈ (C.erase x).erase y)
    (ha₁R : a₁ ∈ (C.erase x).erase y) (hb₁R : b₁ ∈ (C.erase x).erase y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvu₃ : G.Adj v u₃)
    (hxu₃ : G.Adj x u₃) (hyu₃ : G.Adj y u₃)
    (hxa₁ : G.Adj x a₁) (hyb₁ : G.Adj y b₁) (hu₃a₁ : G.Adj u₃ a₁) (hu₃b₁ : G.Adj u₃ b₁)
    (hv_only : ∀ z ∈ U, G.Adj v z → z = x ∨ z = y ∨ z = u₃)
    (hx_only : ∀ z ∈ C, G.Adj x z → z = u₃ ∨ z = a₁)
    (hy_only : ∀ z ∈ C, G.Adj y z → z = u₃ ∨ z = b₁)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c) (hwvu₃ : w s(v, u₃) = 0)
    (hwxu₃ : w s(x, u₃) = c) (hwyu₃ : w s(y, u₃) = c)
    (hwxa₁ : w s(x, a₁) = 0) (hwyb₁ : w s(y, b₁) = 0)
    (ha₁_deg4 : 4 ≤ degIn G U a₁) (hb₁_deg4 : 4 ≤ degIn G U b₁) :
    ConfigC3 G w U m₀ := by
  let R := (C.erase x).erase y
  have hR_subC : R ⊆ C := fun z hz => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
  have hR_subU : R ⊆ U := fun z hz => Finset.mem_of_mem_erase (hCE ▸ hR_subC hz)
  have hxU : x ∈ U := Finset.mem_of_mem_erase (hCE ▸ hxC)
  have hyU : y ∈ U := Finset.mem_of_mem_erase (hCE ▸ hyC)
  have hv_notR : v ∉ R := fun hm => (Finset.mem_erase.mp (hCE ▸ hR_subC hm)).1 rfl
  have hx_notR : x ∉ R := fun hm => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl
  have hy_notR : y ∉ R := fun hm => (Finset.mem_erase.mp hm).1 rfl
  have hy_rx : y ∈ C.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyC⟩
  have hR_conn : IsConnSet G R := isConnSet_R_vx hC_conn hnxy hu₃R
    (fun z hz ha => (hx_only z hz ha).imp id fun e => by rw [e]; exact hu₃a₁)
    (fun z hz ha => (hy_only z hz ha).imp id fun e => by rw [e]; exact hu₃b₁)
  have hR_lt : R.card < U.card := by
    have hle := Finset.card_le_card (fun z hz => hCE ▸ hR_subC hz : R ⊆ U.erase v)
    have her := Finset.card_erase_of_mem hvU
    have hpos := Finset.card_pos.mpr ⟨v, hvU⟩; omega
  have hnv_not_u3 : ∀ z ∈ R, z ≠ u₃ → ¬ G.Adj v z := fun z hzR hzu ha => by
    rcases hv_only z (hR_subU hzR) ha with rfl | rfl | rfl
    · exact hx_notR hzR
    · exact hy_notR hzR
    · exact hzu rfl
  have hdeg_other : ∀ z ∈ R, z ∉ ({u₃, a₁, b₁} : Finset V) → degIn G R z = degIn G U z := by
    intro z hzR hz_not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
    rcases hz_not with ⟨hzu, hza, hzb⟩
    have hnv := hnv_not_u3 z hzR hzu
    have hnx : ¬ G.Adj x z := fun ha => (hx_only z (hR_subC hzR) ha).elim hzu hza
    have hny : ¬ G.Adj y z := fun ha => (hy_only z (hR_subC hzR) ha).elim hzu hzb
    have h1 := degIn_U_eq_degIn_R (G := G) hvU hCE hxC hy_rx hzR
    change degIn G U z = degIn G R z + (if G.Adj y z then 1 else 0) +
      (if G.Adj x z then 1 else 0) + (if G.Adj v z then 1 else 0) at h1
    simp only [hny, hnx, hnv, ↓reduceIte, add_zero] at h1; exact h1.symm
  have hd_a1 : 2 ≤ degIn G R a₁ ∧ (a₁ ≠ b₁ → 3 ≤ degIn G R a₁) := by
    have h1 := degIn_U_eq_degIn_R (G := G) hvU hCE hxC hy_rx ha₁R
    change degIn G U a₁ = degIn G R a₁ + (if G.Adj y a₁ then 1 else 0) +
      (if G.Adj x a₁ then 1 else 0) + (if G.Adj v a₁ then 1 else 0) at h1
    have hnv := hnv_not_u3 a₁ ha₁R hu₃a₁.ne'
    simp only [hxa₁, hnv, ↓reduceIte, add_zero] at h1
    have hle1 : (if G.Adj y a₁ then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨by omega, fun hab => ?_⟩
    have hny : ¬ G.Adj y a₁ := fun ha => (hy_only a₁ (hR_subC ha₁R) ha).elim hu₃a₁.ne' hab
    simp only [hny, ↓reduceIte, add_zero] at h1; omega
  have hd_b1 : 2 ≤ degIn G R b₁ ∧ (a₁ ≠ b₁ → 3 ≤ degIn G R b₁) := by
    have h1 := degIn_U_eq_degIn_R (G := G) hvU hCE hxC hy_rx hb₁R
    change degIn G U b₁ = degIn G R b₁ + (if G.Adj y b₁ then 1 else 0) +
      (if G.Adj x b₁ then 1 else 0) + (if G.Adj v b₁ then 1 else 0) at h1
    have hnv := hnv_not_u3 b₁ hb₁R hu₃b₁.ne'
    simp only [hyb₁, hnv, ↓reduceIte, add_zero] at h1
    have hle1 : (if G.Adj x b₁ then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨by omega, fun hab => ?_⟩
    have hnx : ¬ G.Adj x b₁ := fun ha => (hx_only b₁ (hR_subC hb₁R) ha).elim hu₃b₁.ne' hab.symm
    simp only [hnx, ↓reduceIte, add_zero] at h1; omega
  have hd_u3 : 2 ≤ degIn G R u₃ := degIn_R_u3_ge_two hvU hCE hxC hy_rx h2conn
    hu₃R ha₁R hb₁R hxa₁ hyb₁ hu₃a₁ hu₃b₁ hv_only hx_only hy_only ha₁_deg4
  have hd2_R : ∀ z ∈ R, 2 ≤ degIn G R z := fun z hzR => by
    by_cases hz_in : z ∈ ({u₃, a₁, b₁} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
      rcases hz_in with rfl | rfl | rfl
      · exact hd_u3
      · exact hd_a1.1
      · exact hd_b1.1
    · rw [hdeg_other z hzR hz_in]; exact le_trans (by decide) (hd3 z (hR_subU hzR))
  have hnot_tp_a1 : ¬ HasTwoPathWeights G w R u₃ a₁ := by
    rintro ⟨P₁, P₂, hP₁, hP₂, h1R, h2R, hne⟩
    have hw1 := path_u3_a1_in_R_eq_c hno hc hv_notR hx_notR hy_notR hxy hxu₃.ne
      hvx hvy hvu₃ hyu₃ hxa₁ hwvx hwvy hwvu₃ hwyu₃ hwxa₁ hP₁ h1R
    have hw2 := path_u3_a1_in_R_eq_c hno hc hv_notR hx_notR hy_notR hxy hxu₃.ne
      hvx hvy hvu₃ hyu₃ hxa₁ hwvx hwvy hwvu₃ hwyu₃ hwxa₁ hP₂ h2R
    exact hne (hw1.trans hw2.symm)
  have hnot_tp_b1 : ¬ HasTwoPathWeights G w R u₃ b₁ := by
    rintro ⟨P₁, P₂, hP₁, hP₂, h1R, h2R, hne⟩
    have hw1 := path_u3_a1_in_R_eq_c hno hc hv_notR hy_notR hx_notR hxy.symm hyu₃.ne
      hvy hvx hvu₃ hxu₃ hyb₁ hwvy hwvx hwvu₃ hwxu₃ hwyb₁ hP₁ h1R
    have hw2 := path_u3_a1_in_R_eq_c hno hc hv_notR hy_notR hx_notR hxy.symm hyu₃.ne
      hvy hvx hvu₃ hxu₃ hyb₁ hwvy hwvx hwvu₃ hwxu₃ hwyb₁ hP₂ h2R
    exact hne (hw1.trans hw2.symm)
  let ms : V → ℕ := fun z => 4 - degIn G R z
  have lift_one : ∀ {p q : V}, p ∈ R → q ∈ R → p ≠ q → q ∉ ({u₃, a₁, b₁} : Finset V) →
      1 ≤ ms p → 1 ≤ ms q →
      (∀ t : ZMod 3, ∃ P : G.Walk p q,
        P.IsPath ∧ (∀ z ∈ P.support, z ∈ R) ∧ edgePathWeight w P = t) →
      ConfigC3 G w U m₀ := by
    intro p q hpR hqR hpq hq_not hmp1 hmq1 hpq_paths
    have hmq0 : 1 ≤ m₀ q := by
      dsimp only [ms] at hmq1; rw [hdeg_other q hqR hq_not] at hmq1
      exact le_trans hmq1 (hm₀_ge q (hR_subU hqR))
    by_cases hp_in : p ∈ ({u₃, a₁, b₁} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
      rcases hp_in with rfl | rfl | rfl
      · exact c3_via_adj_outside hR_subU hvU hv_notR hqR hvu₃ hmv hmq0 hpq_paths
      · exact c3_via_adj_outside hR_subU hxU hx_notR hqR hxa₁ hmx hmq0 hpq_paths
      · exact c3_via_adj_outside hR_subU hyU hy_notR hqR hyb₁ hmy hmq0 hpq_paths
    · have hmp0 : 1 ≤ m₀ p := by
        dsimp only [ms] at hmp1; rw [hdeg_other p hpR hp_in] at hmp1
        exact le_trans hmp1 (hm₀_ge p (hR_subU hpR))
      refine ⟨p, hR_subU hpR, q, hR_subU hqR, hpq, hmp0, hmq0, fun t => ?_⟩
      obtain ⟨P, hP, hPR, hwP⟩ := hpq_paths t
      exact ⟨P, hP, fun z hz => hR_subU (hPR z hz), hwP⟩
  rcases hIH R ms hR_lt hR_conn (fun z _ => by dsimp only [ms]; omega) with
    ⟨r₁, hr₁R, hr₁4⟩ | ⟨r₁, hr₁R, _, _, _, hr₁3, _⟩ |
    ⟨r₁, hr₁R, r₂, hr₂R, hr₁₂, hr₁2, hr₂2, P₁, P₂, hP₁, hP₂, h1R, h2R, hne⟩ |
    ⟨r₁, hr₁R, r₂, hr₂R, hr₁₂, hr₁1, hr₂1, hpaths⟩ | ⟨Vc, r, L, f, hcore, hd⟩
  · have := hd2_R r₁ hr₁R; dsimp only [ms] at hr₁4; omega
  · have := hd2_R r₁ hr₁R; dsimp only [ms] at hr₁3; omega
  · have htp : HasTwoPathWeights G w R r₁ r₂ := ⟨P₁, P₂, hP₁, hP₂, h1R, h2R, hne⟩
    have mem3 : ∀ {z : V}, z ∈ R → 2 ≤ ms z → z ∈ ({u₃, a₁, b₁} : Finset V) := by
      intro z hzR h2; by_contra hn
      have h3 := hd3 z (hR_subU hzR); rw [← hdeg_other z hzR hn] at h3
      dsimp only [ms] at h2; omega
    have h1 := mem3 hr₁R hr₁2; have h2 := mem3 hr₂R hr₂2
    by_cases hab : a₁ = b₁
    · subst hab
      simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact (hr₁₂ rfl).elim
      · exact (hnot_tp_a1 htp).elim
      · exact (hnot_tp_a1 (hasTwoPathWeights_symm htp)).elim
      · exact (hr₁₂ rfl).elim
    · have ha3 := hd_a1.2 hab; have hb3 := hd_b1.2 hab
      dsimp only [ms] at hr₁2 hr₂2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hr1u : r₁ = u₃ := by
        rcases h1 with rfl | rfl | rfl
        · rfl
        · omega
        · omega
      have hr2u : r₂ = u₃ := by
        rcases h2 with rfl | rfl | rfl
        · rfl
        · omega
        · omega
      exact (hr₁₂ (hr1u.trans hr2u.symm)).elim
  · by_cases hr2_in : r₂ ∈ ({u₃, a₁, b₁} : Finset V)
    · by_cases hr1_in : r₁ ∈ ({u₃, a₁, b₁} : Finset V)
      · obtain ⟨P₀', hP₀', h0R, hw0'⟩ := hpaths 0
        obtain ⟨Pc', hPc', hcR, hwc'⟩ := hpaths c
        have htp : HasTwoPathWeights G w R r₁ r₂ :=
          ⟨P₀', Pc', hP₀', hPc', h0R, hcR, by rw [hw0', hwc']; exact hc.symm⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr1_in hr2_in
        rcases hr1_in with rfl | rfl | rfl <;> rcases hr2_in with rfl | rfl | rfl
        · exact (hr₁₂ rfl).elim
        · exact (hnot_tp_a1 htp).elim
        · exact (hnot_tp_b1 htp).elim
        · exact (hnot_tp_a1 (hasTwoPathWeights_symm htp)).elim
        · exact (hr₁₂ rfl).elim
        · exact (not_path_a1_b1_wt_c hno hv_notR hx_notR hy_notR hxy hvx hvy hxa₁ hyb₁
            hwvx hwvy hwxa₁ hwyb₁ hPc' hcR hwc').elim
        · exact (hnot_tp_b1 (hasTwoPathWeights_symm htp)).elim
        · exact (not_path_a1_b1_wt_c hno hv_notR hx_notR hy_notR hxy hvx hvy hxa₁ hyb₁
            hwvx hwvy hwxa₁ hwyb₁ hPc'.reverse
            (fun z hz => hcR z (by simpa [Walk.support_reverse] using hz))
            (by rw [edgePathWeight_reverse, hwc'])).elim
        · exact (hr₁₂ rfl).elim
      · refine lift_one hr₂R hr₁R hr₁₂.symm hr1_in hr₂1 hr₁1 fun t => ?_
        obtain ⟨P, hP, hPR, hwP⟩ := hpaths t
        exact ⟨P.reverse, hP.reverse,
          fun z hz => hPR z (by simpa [Walk.support_reverse] using hz),
          by rw [edgePathWeight_reverse, hwP]⟩
    · exact lift_one hr₁R hr₂R hr₁₂ hr2_in hr₁1 hr₂1 hpaths
  · have hRVc : R = Vc := no_pendant_pos_of_minDeg_two hd2_R hd
    exact (hnot_tp_a1 (escapingCore_adj_two_paths (hRVc ▸ hcore) hu₃R ha₁R hu₃a₁)).elim

private lemma zmod3_2c_ne_0_and_c {c : ZMod 3} (hc : c ≠ 0) : 2 * c ≠ 0 ∧ 2 * c ≠ c := by
  revert c hc; decide +kernel

private lemma zmod3_add_swap_zero {a b p q : ZMod 3} (h1 : a + p = 0) (h2 : b + q = p) :
    a + b + q = 0 := by
  rw [← h1, ← h2, add_assoc]

private lemma nodup5_diamond {V : Type*} {C : Finset V} {v x y u₃ a₁ : V}
    (hv_notC : v ∉ C) (hxC : x ∈ C) (hyC : y ∈ C) (hu₃C : u₃ ∈ C) (ha₁C : a₁ ∈ C)
    (hxy : x ≠ y) (hxu₃ : x ≠ u₃) (hxa₁ : x ≠ a₁)
    (hyu₃ : y ≠ u₃) (hya₁ : y ≠ a₁) (hu₃a₁ : u₃ ≠ a₁) :
    ([v, x, y, u₃, a₁] : List V).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨⟨fun e => hv_notC (e ▸ hxC), fun e => hv_notC (e ▸ hyC),
      fun e => hv_notC (e ▸ hu₃C), fun e => hv_notC (e ▸ ha₁C)⟩,
    ⟨hxy, hxu₃, hxa₁⟩, ⟨hyu₃, hya₁⟩, hu₃a₁, ⟨not_false, List.nodup_nil⟩⟩

private lemma diamond_residual_discharge {V : Type} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {U C : Finset V} {m₀ : V → ℕ} {v x y u₃ a₁ b₁ : V} {c : ZMod 3}
    (hIH : ∀ (S : Finset V) (ms : V → ℕ),
      S.card < U.card → IsConnSet G S → (∀ u ∈ S, 4 ≤ degIn G S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G w S ms ∨ ConfigC3 G w S ms ∨
        ∃ Vc r L f, EscapingCore G w Vc r ∧ PendantDecomp G S Vc r L f)
    (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0)
    (hvU : v ∈ U) (hCE : C = U.erase v) (hC_conn : IsConnSet G C)
    (h2conn : ∀ z ∈ U, IsConnSet G (U.erase z))
    (hd3 : ∀ u ∈ U, 3 ≤ degIn G U u) (hm₀_ge : ∀ u ∈ U, 4 - degIn G U u ≤ m₀ u)
    (hmv : 1 ≤ m₀ v) (hmx : 1 ≤ m₀ x) (hmy : 1 ≤ m₀ y)
    (hxC : x ∈ C) (hyC : y ∈ C) (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hu₃R : u₃ ∈ (C.erase x).erase y)
    (ha₁R : a₁ ∈ (C.erase x).erase y) (hb₁R : b₁ ∈ (C.erase x).erase y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvu₃ : G.Adj v u₃)
    (hxu₃ : G.Adj x u₃) (hyu₃ : G.Adj y u₃)
    (hxa₁ : G.Adj x a₁) (hyb₁ : G.Adj y b₁) (hu₃a₁ : G.Adj u₃ a₁) (hu₃b₁ : G.Adj u₃ b₁)
    (hv_only : ∀ z ∈ U, G.Adj v z → z = x ∨ z = y ∨ z = u₃)
    (hx_only : ∀ z ∈ C, G.Adj x z → z = u₃ ∨ z = a₁)
    (hy_only : ∀ z ∈ C, G.Adj y z → z = u₃ ∨ z = b₁)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    {P₀ : G.Walk x y} (hP₀ : P₀.IsPath) (hP₀C : ∀ z ∈ P₀.support, z ∈ C)
    (hwP₀ : edgePathWeight w P₀ = 0) :
    ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  have hC_sub : C ⊆ U := fun z hz => Finset.mem_of_mem_erase (hCE ▸ hz)
  have hv_notC : v ∉ C := fun hm => (Finset.mem_erase.mp (hCE ▸ hm)).1 rfl
  have hu₃C : u₃ ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₃R)
  have ha₁C : a₁ ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha₁R)
  have hb₁C : b₁ ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb₁R)
  have hya₁ : y ≠ a₁ := (Finset.mem_erase.mp ha₁R).1.symm
  have hxb₁ : x ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb₁R)).1.symm
  have hnd_a : ([v, x, y, u₃, a₁] : List V).Nodup := nodup5_diamond hv_notC hxC hyC hu₃C ha₁C
    hxy hxu₃.ne hxa₁.ne hyu₃.ne hya₁ hu₃a₁.ne
  have hnd_b : ([v, y, x, u₃, b₁] : List V).Nodup := nodup5_diamond hv_notC hyC hxC hu₃C hb₁C
    hxy.symm hyu₃.ne hyb₁.ne hxu₃.ne hxb₁ hu₃b₁.ne
  have hlU_a : ∀ z ∈ ([v, x, y, u₃, a₁] : List V), z ∈ U := fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact hvU
    · exact hC_sub hxC
    · exact hC_sub hyC
    · exact hC_sub hu₃C
    · exact hC_sub ha₁C
  have hlU_b : ∀ z ∈ ([v, y, x, u₃, b₁] : List V), z ∈ U := fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact hvU
    · exact hC_sub hyC
    · exact hC_sub hxC
    · exact hC_sub hu₃C
    · exact hC_sub hb₁C
  rcases diam5_force hno hc hnd_a hlU_a hmv hmx hmy hvx hvy hvu₃ hxu₃ hyu₃ hxa₁ hu₃a₁
      hwvx hwvy with hC23 | ⟨hwxu₃, hwyu₃, hd02, hsum_a⟩ | ⟨hwx2, hwy0⟩
  · exact hC23
  · rcases diam5_force hno hc hnd_b hlU_b hmv hmy hmx hvy hvx hvu₃ hyu₃ hxu₃ hyb₁ hu₃b₁
        hwvy hwvx with hC23 | ⟨_, _, _, hsum_b⟩ | ⟨hwy2, _⟩
    · exact hC23
    · rcases hd02 with hwvu₃ | hwvu₃_2
      · have hu₃_notP₀ : u₃ ∉ P₀.support := not_u3_mem_P0 hno hc hv_notC hxy hvx hvy hvu₃
          hxu₃ hyu₃ hwvx hwvy hwvu₃ hwyu₃ hP₀ hP₀C hwP₀
        obtain ⟨P₁, hP₁, hP₁S, hwP₁⟩ := peel_first_step P₀ hP₀ hxy hP₀C hu₃_notP₀ hx_only
        have hP₁_revC : ∀ z ∈ P₁.reverse.support, z ∈ C := fun z hz =>
          hP₀C z (hP₁S z (by simpa [Walk.support_reverse] using hz)).1
        have hu₃_notP₁ : u₃ ∉ P₁.reverse.support := fun hm =>
          hu₃_notP₀ (hP₁S u₃ (by simpa [Walk.support_reverse] using hm)).1
        obtain ⟨Qr, hQr, hQrS, hwQr⟩ :=
          peel_first_step P₁.reverse hP₁.reverse hya₁ hP₁_revC hu₃_notP₁ hy_only
        let Q : G.Walk a₁ b₁ := Qr.reverse
        have hQ_avoid : ∀ z ∈ Q.support, z ≠ v ∧ z ≠ x ∧ z ≠ y ∧ z ≠ u₃ := by
          intro z hz
          obtain ⟨hzP₁r, hzy⟩ := hQrS z (by simpa [Q, Walk.support_reverse] using hz)
          obtain ⟨hzP₀, hzx⟩ := hP₁S z (by simpa [Walk.support_reverse] using hzP₁r)
          exact ⟨fun e => hv_notC (e ▸ hP₀C z hzP₀), hzx, hzy, fun e => hu₃_notP₀ (e ▸ hzP₀)⟩
        have hwQ : w s(x, a₁) + w s(y, b₁) + edgePathWeight w Q = 0 := by
          have h1 : w s(x, a₁) + edgePathWeight w P₁ = 0 := hwP₁.trans hwP₀
          have h2 : w s(y, b₁) + edgePathWeight w Q = edgePathWeight w P₁ := by
            dsimp only [Q]; rw [edgePathWeight_reverse, hwQr, edgePathWeight_reverse]
          exact zmod3_add_swap_zero h1 h2
        obtain ⟨hwyb₁, hwu₃b₁⟩ := force_leg_zero hno hc hxy hyu₃.ne hxu₃.ne hvy.ne
          hvx hvy hvu₃ hyu₃ hxa₁ hu₃b₁ hwvx hwvy hwvu₃ hwyu₃ hQr.reverse hQ_avoid hwQ hsum_b
        have hQr_avoid : ∀ z ∈ Qr.support, z ≠ v ∧ z ≠ y ∧ z ≠ x ∧ z ≠ u₃ := fun z hz => by
          have h := hQ_avoid z (by simpa [Q, Walk.support_reverse] using hz)
          exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
        have hwQr0 : w s(y, b₁) + w s(x, a₁) + edgePathWeight w Qr = 0 := by
          have hqeq : edgePathWeight w Qr = edgePathWeight w Q := by
            dsimp only [Q]; rw [edgePathWeight_reverse]
          rw [hqeq, add_comm (w s(y, b₁))]; exact hwQ
        obtain ⟨hwxa₁, hwu₃a₁⟩ := force_leg_zero hno hc hxy.symm hxu₃.ne hyu₃.ne hvx.ne
          hvy hvx hvu₃ hxu₃ hyb₁ hu₃a₁ hwvy hwvx hwvu₃ hwxu₃ hQr hQr_avoid hwQr0 hsum_a
        by_cases ha4 : 4 ≤ degIn G U a₁
        · by_cases hb4 : 4 ≤ degIn G U b₁
          · exact Or.inr (rvx_hih_discharge hIH hno hc hvU hCE hC_conn h2conn hd3 hm₀_ge
              hmv hmx hmy hxC hyC hxy hnxy hu₃R ha₁R hb₁R hvx hvy hvu₃ hxu₃ hyu₃
              hxa₁ hyb₁ hu₃a₁ hu₃b₁ hv_only hx_only hy_only hwvx hwvy hwvu₃ hwxu₃ hwyu₃
              hwxa₁ hwyb₁ ha4 hb4)
          · have hmb₁ : 1 ≤ m₀ b₁ := by have := hm₀_ge b₁ (hC_sub hb₁C); omega
            exact Or.inr (c3_x_a1_diamond hc hvU (hC_sub hyC) (hC_sub hxC) (hC_sub hu₃C)
              (hC_sub hb₁C) hxy.symm (fun e => hv_notC (e ▸ hb₁C)) hvu₃.ne hxb₁ hmy hmb₁
              hvy hvx hyu₃ hxu₃ hyb₁ hu₃b₁ hwvy hwvx hwyu₃ hwxu₃ hwyb₁ hwu₃b₁)
        · have hma₁ : 1 ≤ m₀ a₁ := by have := hm₀_ge a₁ (hC_sub ha₁C); omega
          exact Or.inr (c3_x_a1_diamond hc hvU (hC_sub hxC) (hC_sub hyC) (hC_sub hu₃C)
            (hC_sub ha₁C) hxy (fun e => hv_notC (e ▸ ha₁C)) hvu₃.ne hya₁ hmx hma₁
            hvx hvy hxu₃ hyu₃ hxa₁ hu₃a₁ hwvx hwvy hwxu₃ hwyu₃ hwxa₁ hwu₃a₁)
      · exact Or.inr (c3_of_d_eq_2c hc hC_sub hvU (hC_sub hxC) (hC_sub hyC) (hC_sub hu₃C)
          hxy hmx hmy hvx hvy hvu₃ hxu₃ hyu₃ hwvx hwvy hwvu₃_2 hwyu₃ hP₀ hP₀C hwP₀)
    · exact ((zmod3_2c_ne_0_and_c hc).2 (hwy2.symm.trans hwyu₃)).elim
  · rcases diam5_force hno hc hnd_b hlU_b hmv hmy hmx hvy hvx hvu₃ hyu₃ hxu₃ hyb₁ hu₃b₁
        hwvy hwvx with hC23 | ⟨_, hwx_c, _, _⟩ | ⟨hwy2, _⟩
    · exact hC23
    · exact ((zmod3_2c_ne_0_and_c hc).2 (hwx2.symm.trans hwx_c)).elim
    · exact ((zmod3_2c_ne_0_and_c hc).1 (hwy2.symm.trans hwy0)).elim

private lemma exists_third_neighbor_of_degIn_three {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {v x y : V}
    (hvU : v ∈ U) (hxU : x ∈ U) (hyU : y ∈ U) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hv_deg3 : degIn G U v = 3) :
    ∃ u₃ ∈ ((U.erase v).erase x).erase y, G.Adj v u₃ ∧
      ∀ z ∈ U, G.Adj v z → z = x ∨ z = y ∨ z = u₃ := by
  have hv_ex : v ∈ U.erase x := Finset.mem_erase.mpr ⟨hvx.ne, hvU⟩
  have h1 := degIn_eq_erase_add_ite G hxU hv_ex
  simp only [hvx.symm, ↓reduceIte] at h1
  have hd2_ex : degIn G (U.erase x) v = 2 := by omega
  obtain ⟨p₁, q₁, hp₁, hq₁, hpq₁, hvp₁, hvq₁, honly_ex⟩ :=
    exists_two_neighbors_of_degIn_two hd2_ex
  have hy_ex : y ∈ U.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyU⟩
  have mk_mem : ∀ {u : V}, u ∈ (U.erase x).erase v → u ≠ y →
      u ∈ ((U.erase v).erase x).erase y := fun {u} hu huy => by
    rw [Finset.erase_right_comm] at hu
    exact Finset.mem_erase.mpr ⟨huy, hu⟩
  rcases honly_ex y hy_ex hvy with rfl | rfl
  · refine ⟨q₁, mk_mem hq₁ hpq₁.symm, hvq₁, fun z hzU hadj => ?_⟩
    by_cases hzx : z = x
    · exact Or.inl hzx
    · exact Or.inr (honly_ex z (Finset.mem_erase.mpr ⟨hzx, hzU⟩) hadj)
  · refine ⟨p₁, mk_mem hp₁ hpq₁, hvp₁, fun z hzU hadj => ?_⟩
    by_cases hzx : z = x
    · exact Or.inl hzx
    · exact Or.inr ((honly_ex z (Finset.mem_erase.mpr ⟨hzx, hzU⟩) hadj).symm)

private lemma extract_other_deg2_neighbor {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {x y u₃ : V}
    (hnxy : ¬ G.Adj x y) (hx_deg : degIn G C x = 2) (hu₃C : u₃ ∈ C) (hxu₃ : G.Adj x u₃) :
    ∃ a₁ ∈ (C.erase x).erase y, u₃ ≠ a₁ ∧ G.Adj x a₁ ∧
      ∀ z ∈ C, G.Adj x z → z = u₃ ∨ z = a₁ := by
  obtain ⟨p₁, q₁, hp₁, hq₁, hpq₁, hxp₁, hxq₁, honly⟩ :=
    exists_two_neighbors_of_degIn_two hx_deg
  rcases honly u₃ hu₃C hxu₃ with rfl | rfl
  · have hqy : q₁ ≠ y := fun e => hnxy (by rwa [e] at hxq₁)
    exact ⟨q₁, Finset.mem_erase.mpr ⟨hqy, hq₁⟩, hpq₁, hxq₁, honly⟩
  · have hpy : p₁ ≠ y := fun e => hnxy (by rwa [e] at hxp₁)
    exact ⟨p₁, Finset.mem_erase.mpr ⟨hpy, hp₁⟩, hpq₁.symm, hxp₁,
      fun z hz ha => (honly z hz ha).symm⟩

private lemma deg3_apex_discharge {V : Type} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {U C : Finset V} {m₀ : V → ℕ} {v x y : V} {c : ZMod 3}
    (hIH : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj] (w' : Sym2 V → ZMod 3)
      (S : Finset V) (ms : V → ℕ),
      S.card < U.card → NoZeroEdgeCycle G' w' → IsConnSet G' S →
      (∀ u ∈ S, 4 ≤ degIn G' S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G' w' S ms ∨ ConfigC3 G' w' S ms ∨
        ∃ Vc r L f, EscapingCore G' w' Vc r ∧ PendantDecomp G' S Vc r L f)
    (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0) (hcard5 : 5 ≤ U.card)
    (hvU : v ∈ U) (hCE : C = U.erase v) (hC_conn : IsConnSet G C)
    (h2conn : ∀ z ∈ U, IsConnSet G (U.erase z))
    (hd3 : ∀ u ∈ U, 3 ≤ degIn G U u) (hm₀_ge : ∀ u ∈ U, 4 - degIn G U u ≤ m₀ u)
    (hxC : x ∈ C) (hyC : y ∈ C) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hx_deg : degIn G C x = 2) (hy_deg : degIn G C y = 2) (hv_deg3 : degIn G U v = 3)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    {P₀ : G.Walk x y} (hP₀ : P₀.IsPath) (hP₀C : ∀ z ∈ P₀.support, z ∈ C)
    (hwP₀ : edgePathWeight w P₀ = 0) :
    ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  have hxE : x ∈ U.erase v := hCE ▸ hxC
  have hyE : y ∈ U.erase v := hCE ▸ hyC
  have hxU : x ∈ U := Finset.mem_of_mem_erase hxE
  have hyU : y ∈ U := Finset.mem_of_mem_erase hyE
  have hv_notC : v ∉ C := fun hm => (Finset.mem_erase.mp (hCE ▸ hm)).1 rfl
  have hx_degU : degIn G U x = 3 := by
    have h1 := degIn_eq_erase_add_ite G hvU hxE
    rw [← hCE] at h1; simp only [hx_deg, hvx, ↓reduceIte] at h1; exact h1
  have hy_degU : degIn G U y = 3 := by
    have h1 := degIn_eq_erase_add_ite G hvU hyE
    rw [← hCE] at h1; simp only [hy_deg, hvy, ↓reduceIte] at h1; exact h1
  obtain ⟨u₃, hu₃R', hvu₃, hv_only⟩ :=
    exists_third_neighbor_of_degIn_three hvU hxU hyU hxy hvx hvy hv_deg3
  have hu₃R : u₃ ∈ (C.erase x).erase y := by rwa [hCE]
  have hu₃C : u₃ ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₃R)
  have hu₃E : u₃ ∈ U.erase v := hCE ▸ hu₃C
  have hu₃U : u₃ ∈ U := Finset.mem_of_mem_erase hu₃E
  have hxu₃_ne : x ≠ u₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu₃R)).1.symm
  have hyu₃_ne : y ≠ u₃ := (Finset.mem_erase.mp hu₃R).1.symm
  by_cases hxu₃ : G.Adj x u₃
  · by_cases hyu₃ : G.Adj y u₃
    · by_cases hxy_adj : G.Adj x y
      · exfalso
        have pair_only : ∀ {a b : V}, b ∈ C → degIn G C a = 2 → G.Adj a b → G.Adj a u₃ →
            b ≠ u₃ → ∀ z ∈ C, G.Adj a z → z = b ∨ z = u₃ := by
          intro a b hbC ha_deg hab hau₃ hbu₃ z hzC hadj
          have hsub : ({b, u₃} : Finset V) ⊆ C.filter (G.Adj a) := fun t ht => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hbC, hab⟩
            · exact Finset.mem_filter.mpr ⟨hu₃C, hau₃⟩
          have heq := Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_pair hbu₃]; exact le_of_eq ha_deg)
          have hzF : z ∈ C.filter (G.Adj a) := Finset.mem_filter.mpr ⟨hzC, hadj⟩
          rwa [← heq, Finset.mem_insert, Finset.mem_singleton] at hzF
        have hx_o := pair_only hyC hx_deg hxy_adj hxu₃ hyu₃_ne
        have hy_o := pair_only hxC hy_deg hxy_adj.symm hyu₃ hxu₃_ne
        have hex_z0 : ∃ z₀ ∈ U, z₀ ∉ ({v, x, y, u₃} : Finset V) := by
          by_contra! hall
          have hle := Finset.card_le_card (fun z hz => hall z hz : U ⊆ {v, x, y, u₃})
          have h4 := card_quad_le_four v x y u₃; omega
        obtain ⟨z₀, hz₀U, hz₀_not⟩ := hex_z0
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz₀_not
        have hv_eu3 : v ∈ U.erase u₃ := Finset.mem_erase.mpr ⟨hvu₃.ne, hvU⟩
        have hz₀_eu3 : z₀ ∈ U.erase u₃ := Finset.mem_erase.mpr ⟨hz₀_not.2.2.2, hz₀U⟩
        obtain ⟨W, _, hWE⟩ := (h2conn u₃ hu₃U).2 v hv_eu3 z₀ hz₀_eu3
        let K : Finset V := {v, x, y}
        have htrap : ∀ s ∈ K, ∀ t ∈ U.erase u₃, G.Adj s t → t ∈ K := by
          intro s hsK t htE hadj
          obtain ⟨htu₃, htU⟩ := Finset.mem_erase.mp htE
          by_cases htv : t = v
          · simp [K, htv]
          · have htC : t ∈ C := hCE ▸ Finset.mem_erase.mpr ⟨htv, htU⟩
            simp only [K, Finset.mem_insert, Finset.mem_singleton] at hsK ⊢
            rcases hsK with rfl | rfl | rfl
            · rcases hv_only t htU hadj with rfl | rfl | h
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact (htu₃ h).elim
            · exact Or.inr (Or.inr ((hx_o t htC hadj).resolve_right htu₃))
            · exact Or.inr (Or.inl ((hy_o t htC hadj).resolve_right htu₃))
        have hz₀K : z₀ ∈ K := walk_trapped_in_set htrap W (by simp [K]) hWE
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at hz₀K
        exact hz₀K.elim hz₀_not.1 fun h => h.elim hz₀_not.2.1 hz₀_not.2.2.1
      · obtain ⟨a₁, ha₁R, hu₃a₁_ne, hxa₁, hx_only⟩ :=
          extract_other_deg2_neighbor hxy_adj hx_deg hu₃C hxu₃
        obtain ⟨b₁, hb₁R', hu₃b₁_ne, hyb₁, hy_only⟩ :=
          extract_other_deg2_neighbor (fun ha => hxy_adj ha.symm) hy_deg hu₃C hyu₃
        have hb₁R : b₁ ∈ (C.erase x).erase y := by
          rw [Finset.erase_right_comm]; exact hb₁R'
        have ha₁C : a₁ ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha₁R)
        have hb₁C : b₁ ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb₁R)
        by_cases hu₃a₁ : G.Adj u₃ a₁
        · by_cases hu₃b₁ : G.Adj u₃ b₁
          · have hmv1 : 1 ≤ m₀ v := by have := hm₀_ge v hvU; omega
            have hmx1 : 1 ≤ m₀ x := by have := hm₀_ge x hxU; omega
            have hmy1 : 1 ≤ m₀ y := by have := hm₀_ge y hyU; omega
            rcases diamond_residual_discharge (fun S ms hlt => hIH G w S ms hlt hno) hno hc
                hvU hCE hC_conn h2conn hd3 hm₀_ge hmv1 hmx1 hmy1 hxC hyC hxy hxy_adj hu₃R
                ha₁R hb₁R hvx hvy hvu₃ hxu₃ hyu₃ hxa₁ hyb₁ hu₃a₁ hu₃b₁ hv_only hx_only hy_only
                hwvx hwvy hP₀ hP₀C hwP₀ with hC2 | hC3
            · exact Or.inr (Or.inr (Or.inl hC2))
            · exact Or.inr (Or.inr (Or.inr hC3))
          · refine one_leg_drop_discharge hu₃b₁_ne hIH hno hd3 hm₀_ge hyU (h2conn y hyU)
              (Finset.mem_erase.mpr ⟨hyu₃_ne.symm, hu₃U⟩)
              (Finset.mem_erase.mpr ⟨hyb₁.ne', Finset.mem_of_mem_erase (hCE ▸ hb₁C)⟩)
              (Finset.mem_erase.mpr ⟨hvy.ne, hvU⟩)
              hvu₃.ne' (fun e => hv_notC (e ▸ hb₁C))
              hyu₃ hyb₁ hvy.symm (fun z hzU hadj => ?_) hu₃b₁ hv_deg3 hy_degU
            by_cases hzv : z = v
            · exact Or.inr (Or.inr hzv)
            · exact (hy_only z (hCE ▸ Finset.mem_erase.mpr ⟨hzv, hzU⟩) hadj).imp id Or.inl
        · refine one_leg_drop_discharge hu₃a₁_ne hIH hno hd3 hm₀_ge hxU (h2conn x hxU)
            (Finset.mem_erase.mpr ⟨hxu₃_ne.symm, hu₃U⟩)
            (Finset.mem_erase.mpr ⟨hxa₁.ne', Finset.mem_of_mem_erase (hCE ▸ ha₁C)⟩)
            (Finset.mem_erase.mpr ⟨hvx.ne, hvU⟩)
            hvu₃.ne' (fun e => hv_notC (e ▸ ha₁C))
            hxu₃ hxa₁ hvx.symm (fun z hzU hadj => ?_) hu₃a₁ hv_deg3 hx_degU
          by_cases hzv : z = v
          · exact Or.inr (Or.inr hzv)
          · exact (hx_only z (hCE ▸ Finset.mem_erase.mpr ⟨hzv, hzU⟩) hadj).imp id Or.inl
    · refine one_leg_drop_discharge hyu₃_ne hIH hno hd3 hm₀_ge hvU (hCE ▸ hC_conn)
        hyE hu₃E hxE hxy.symm hxu₃_ne.symm hvy hvu₃ hvx (fun z hzU hadj => ?_) hyu₃
        hx_degU hv_deg3
      rcases hv_only z hzU hadj with rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · refine one_leg_drop_discharge hxu₃_ne hIH hno hd3 hm₀_ge hvU (hCE ▸ hC_conn)
      hxE hu₃E hyE hxy hyu₃_ne.symm hvx hvu₃ hvy (fun z hzU hadj => ?_) hxu₃
      hy_degU hv_deg3
    rcases hv_only z hzU hadj with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

private lemma mindeg3_stalled_discharge {V : Type} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {U C : Finset V} {m₀ : V → ℕ} {v x y : V} {c : ZMod 3}
    (hIH : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj] (w' : Sym2 V → ZMod 3)
      (S : Finset V) (ms : V → ℕ),
      S.card < U.card → NoZeroEdgeCycle G' w' → IsConnSet G' S →
      (∀ u ∈ S, 4 ≤ degIn G' S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G' w' S ms ∨ ConfigC3 G' w' S ms ∨
        ∃ Vc r L f, EscapingCore G' w' Vc r ∧ PendantDecomp G' S Vc r L f)
    (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0) (hcard5 : 5 ≤ U.card)
    (hvU : v ∈ U) (hCE : C = U.erase v) (hC_conn : IsConnSet G C)
    (h2conn : ∀ z ∈ U, IsConnSet G (U.erase z))
    (hd3 : ∀ u ∈ U, 3 ≤ degIn G U u) (hm₀_ge : ∀ u ∈ U, 4 - degIn G U u ≤ m₀ u)
    (hxC : x ∈ C) (hyC : y ∈ C) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hx_deg : degIn G C x = 2) (hy_deg : degIn G C y = 2)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    {P₀ : G.Walk x y} (hP₀ : P₀.IsPath) (hP₀C : ∀ z ∈ P₀.support, z ∈ C)
    (hwP₀ : edgePathWeight w P₀ = 0) :
    ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  by_cases hv4 : 4 ≤ degIn G U v
  · let mz : V → ℕ := fun u => 4 - degIn G U u
    have lift_mz : ConfigA U mz ∨ ConfigB U mz ∨ ConfigC2 G w U mz ∨ ConfigC3 G w U mz →
        ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
      rintro (hA | hB | hC2 | hC3)
      · exact Or.inl (configA_mono hm₀_ge hA)
      · exact Or.inr (Or.inl (configB_mono hm₀_ge hB))
      · exact Or.inr (Or.inr (Or.inl (configC2_mono hm₀_ge hC2)))
      · exact Or.inr (Or.inr (Or.inr (configC3_mono hm₀_ge hC3)))
    have hxE : x ∈ U.erase v := hCE ▸ hxC
    have hxU : x ∈ U := Finset.mem_of_mem_erase hxE
    have hx_degU : degIn G U x = 3 := by
      have h1 := degIn_eq_erase_add_ite G hvU hxE
      rw [← hCE] at h1; simp only [hx_deg, hvx, ↓reduceIte] at h1; exact h1
    have hx_max : ∀ u ∈ U, mz u ≤ mz x := fun u hu => by
      have := hd3 u hu; dsimp only [mz]; omega
    rcases two_conn_erase_reduce_to_stalled (fun S ms hlt => hIH G w S ms hlt hno) hno hxU
        (h2conn x hxU) (by omega) hx_max (fun u _ => by dsimp only [mz]; omega) with
      hA | hB | hC2 | hC3 | hEsc | hst
    · exact lift_mz (Or.inl hA)
    · exact lift_mz (Or.inr (Or.inl hB))
    · exact lift_mz (Or.inr (Or.inr (Or.inl hC2)))
    · exact lift_mz (Or.inr (Or.inr (Or.inr hC3)))
    · rcases hEsc with ⟨q₁, q₂, h₁, h₂, _, rfl, _⟩ | ⟨q₁, q₂, h₁, h₂, _, rfl, _⟩ |
        ⟨q₁, q₂, h₁, h₂, pr, _, hU_eq, hxpr, _, _, _, _, _, _, _, _, hnph₁, hnph₂, _⟩
      · have := card_quad_le_four q₁ q₂ h₁ h₂; omega
      · have := card_quad_le_four q₁ q₂ h₁ h₂; omega
      · have hle2 : degIn G U pr ≤ 2 := degIn_le_two_of_sub_pair G (a := q₁) (b := q₂)
          fun z hz => by
          obtain ⟨hzU, hadj⟩ := Finset.mem_filter.mp hz; rw [hU_eq] at hzU
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzU
          rcases hzU with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact (hnph₁ hadj).elim
          · exact (hnph₂ hadj).elim
          · exact (G.loopless.irrefl _ hadj).elim
        rw [← hxpr] at hle2; omega
    · rcases hst with ⟨x', hx'S, y', hy'S, hx'y', hxx', hxy', hmx'1, hmy'1,
        c', hc', hwxx', hwxy', Q₀, _, hQ₀, _, hQ₀S, _, hwQ₀, _⟩
      have hx'_degU : degIn G U x' = 3 := by
        have h3 := hd3 x' (Finset.mem_of_mem_erase hx'S); dsimp only [mz] at hmx'1; omega
      have hy'_degU : degIn G U y' = 3 := by
        have h3 := hd3 y' (Finset.mem_of_mem_erase hy'S); dsimp only [mz] at hmy'1; omega
      have hx'_degS : degIn G (U.erase x) x' = 2 := by
        have h1 := degIn_eq_erase_add_ite G hxU hx'S
        simp only [hxx', ↓reduceIte] at h1; omega
      have hy'_degS : degIn G (U.erase x) y' = 2 := by
        have h1 := degIn_eq_erase_add_ite G hxU hy'S
        simp only [hxy', ↓reduceIte] at h1; omega
      exact deg3_apex_discharge hIH hno hc' hcard5 hxU rfl (h2conn x hxU) h2conn hd3 hm₀_ge
        hx'S hy'S hx'y' hxx' hxy' hx'_degS hy'_degS hx_degU hwxx' hwxy' hQ₀ hQ₀S hwQ₀
  · have hv_deg3 : degIn G U v = 3 := by have := hd3 v hvU; omega
    exact deg3_apex_discharge hIH hno hc hcard5 hvU hCE hC_conn h2conn hd3 hm₀_ge
      hxC hyC hxy hvx hvy hx_deg hy_deg hv_deg3 hwvx hwvy hP₀ hP₀C hwP₀

/-- Using the smaller-instance 5-state induction hypothesis `hIH` (`S.card < U.card`),
`NoZeroEdgeCycle G w`, connectivity (`IsConnSet G U` and `IsConnSet G C`), the maximum-deficit
hypothesis (`∀ u ∈ U, m u ≤ m v` with `v ∈ U`), and `∀ u ∈ U, 4 ≤ degIn G U u + m u`, whenever
`C = U.erase v` (`4 ≤ C.card`) enters `StalledC2` at `(x, y)` with `degIn G C x = 2` and
`degIn G C y = 2`, `(U, m)` satisfies
`ConfigA U m ∨ ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m`. -/
theorem stalledC2_deg_two_card_ge_four
    {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U C : Finset V} {m : V → ℕ} {v x y : V} {c : ZMod 3}
    (hIH : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj]
      (w' : Sym2 V → ZMod 3) (S : Finset V) (ms : V → ℕ),
      S.card < U.card → NoZeroEdgeCycle G' w' → IsConnSet G' S →
      (∀ u ∈ S, 4 ≤ degIn G' S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G' w' S ms ∨ ConfigC3 G' w' S ms ∨
        ∃ Vc r L f, EscapingCore G' w' Vc r ∧ PendantDecomp G' S Vc r L f)
    (hno : NoZeroEdgeCycle G w)
    (hU_conn : IsConnSet G U) (hvU : v ∈ U) (hCE : C = U.erase v)
    (hC_conn : IsConnSet G C) (hcard4 : 4 ≤ C.card)
    (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdegU : ∀ u ∈ U, 4 ≤ degIn G U u + m u)
    (hxC : x ∈ C) (hyC : y ∈ C) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hmx : m x = 1) (hmy : m y = 1)
    (hx_deg : degIn G C x = 2) (hy_deg : degIn G C y = 2)
    (hc_ne : c ≠ 0) (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    {P₀ P₂ : G.Walk x y} (hP₀ : P₀.IsPath) (hP₂ : P₂.IsPath)
    (hP₀C : ∀ z ∈ P₀.support, z ∈ C) (hP₂C : ∀ z ∈ P₂.support, z ∈ C)
    (hwP₀ : edgePathWeight w P₀ = 0) (hwP₂ : edgePathWeight w P₂ = 2 * c) :
    ConfigA U m ∨ ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m := by
  have _ : m x = m y := hmx.trans hmy.symm
  by_cases hnB : ConfigB U m
  · exact Or.inr (Or.inl hnB)
  have hvd2 : 2 ≤ degIn G U v := degIn_v_ge_two hCE hxC hyC hxy hvx hvy
  have hd2 : ∀ u ∈ U, 2 ≤ degIn G U u := degIn_ge_two_of_not_configAB hvU hvmax hdegU hvd2 hnB
  have hcard5 : 5 ≤ U.card := by
    have her := Finset.card_erase_of_mem hvU; rw [← hCE] at her
    have hpos := Finset.card_pos.mpr ⟨v, hvU⟩; omega
  let m₀ := tightDeficit G U v
  have hm₀_le : ∀ u ∈ U, m₀ u ≤ m u := tightDeficit_le hvmax hdegU
  have hm₀_max : ∀ u ∈ U, m₀ u ≤ m₀ v := tightDeficit_le_vmax
  have hm₀_deg : ∀ u ∈ U, 4 ≤ degIn G U u + m₀ u := tightDeficit_deg hvU
  have hm₀_ge : ∀ u ∈ U, 4 - degIn G U u ≤ m₀ u := fun u hu => by have := hm₀_deg u hu; omega
  have lift_m₀ : ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ →
      ConfigA U m ∨ ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m := by
    rintro (hA | hB | hC2 | hC3)
    · exact Or.inl (configA_mono hm₀_le hA)
    · exact Or.inr (Or.inl (configB_mono hm₀_le hB))
    · exact Or.inr (Or.inr (Or.inl (configC2_mono hm₀_le hC2)))
    · exact Or.inr (Or.inr (Or.inr (configC3_mono hm₀_le hC3)))
  apply lift_m₀
  have hxE : x ∈ U.erase v := hCE ▸ hxC
  have hyE : y ∈ U.erase v := hCE ▸ hyC
  have hx_degU : degIn G U x = 3 := by
    have h1 := degIn_eq_erase_add_ite G hvU hxE
    rw [← hCE] at h1; simp only [hx_deg, hvx, ↓reduceIte] at h1; exact h1
  have hy_degU : degIn G U y = 3 := by
    have h1 := degIn_eq_erase_add_ite G hvU hyE
    rw [← hCE] at h1; simp only [hy_deg, hvy, ↓reduceIte] at h1; exact h1
  have hm₀x : m₀ x = 1 := by
    dsimp only [m₀, tightDeficit]
    simp only [(Finset.mem_erase.mp hxE).1, ↓reduceIte, hx_degU]
  have hm₀y : m₀ y = 1 := by
    dsimp only [m₀, tightDeficit]
    simp only [(Finset.mem_erase.mp hyE).1, ↓reduceIte, hy_degU]
  have hm₀v1 : 1 ≤ m₀ v := hm₀x ▸ hm₀_max x (Finset.mem_of_mem_erase hxE)
  by_cases h2conn : ∀ z ∈ U, IsConnSet G (U.erase z)
  · by_cases hex2 : ∃ u₂ ∈ U, degIn G U u₂ = 2
    · by_cases hnonadj : ∃ u₂ ∈ U, degIn G U u₂ = 2 ∧
          ∃ p ∈ U.erase u₂, ∃ q ∈ U.erase u₂, p ≠ q ∧ G.Adj u₂ p ∧ G.Adj u₂ q ∧ ¬ G.Adj p q
      · obtain ⟨u₂, hu₂U, hu₂_deg, p, hpE, q, hqE, hpq, hup, huq, hnadj⟩ := hnonadj
        have honly : ∀ z ∈ U, G.Adj u₂ z → z = p ∨ z = q := by
          have hsub : ({p, q} : Finset V) ⊆ U.filter (G.Adj u₂) := fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hpE, hup⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hqE, huq⟩
          have heq := Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_pair hpq]; exact le_of_eq hu₂_deg)
          intro z hzU hadj
          have hzF : z ∈ U.filter (G.Adj u₂) := Finset.mem_filter.mpr ⟨hzU, hadj⟩
          rwa [← heq, Finset.mem_insert, Finset.mem_singleton] at hzF
        exact deg2_nonadj_discharge hpq hIH hno hvU hCE hxC hyC hxy hvx hvy hc_ne hwvx hwvy
          hu₂U hu₂_deg (h2conn u₂ hu₂U) hpE hqE hup huq hnadj honly hd2 hm₀_max hm₀_ge
      · have htri_all : ∀ u ∈ U, degIn G U u = 2 → ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
            G.Adj u a → G.Adj u b → G.Adj a b := by
          intro u huU hud a haU b hbU hab hua hub
          by_contra hnadj
          exact hnonadj ⟨u, huU, hud, a, Finset.mem_erase.mpr ⟨hua.ne', haU⟩,
            b, Finset.mem_erase.mpr ⟨hub.ne', hbU⟩, hab, hua, hub, hnadj⟩
        obtain ⟨u₂, hu₂U, hu₂_deg⟩ := hex2
        have hm₀_v_le2 : m₀ v ≤ 2 := by
          dsimp only [m₀, tightDeficit]; simp only [↓reduceIte]
          exact Finset.sup_le fun z hzU => by have := hd2 z hzU; omega
        have hm₀_u₂ : 2 ≤ m₀ u₂ := by have := hm₀_ge u₂ hu₂U; omega
        have hm₀_v_ge2 : 2 ≤ m₀ v := le_trans hm₀_u₂ (hm₀_max u₂ hu₂U)
        have hu₂_max : ∀ u ∈ U, m₀ u ≤ m₀ u₂ := fun u hu =>
          le_trans (hm₀_max u hu) (le_trans hm₀_v_le2 hm₀_u₂)
        have hm₀_deg3 : ∀ u ∈ U, m₀ u = 1 → degIn G U u = 3 := fun u huU hm1 => by
          by_cases huv : u = v
          · rw [huv] at hm1; omega
          · dsimp only [m₀, tightDeficit] at hm1; simp only [huv, ↓reduceIte] at hm1
            have := hd2 u huU; omega
        exact deg2_triangle_discharge (fun S ms hlt => hIH G w S ms hlt hno) hno hcard5 h2conn
          htri_all hd2 hu₂U hu₂_deg hu₂_max hm₀_u₂ hm₀_ge hm₀_deg3
    · have hd3 : ∀ u ∈ U, 3 ≤ degIn G U u := fun u hu => by
        have h2 := hd2 u hu; have hne : degIn G U u ≠ 2 := fun e => hex2 ⟨u, hu, e⟩; omega
      exact mindeg3_stalled_discharge hIH hno hc_ne hcard5 hvU hCE hC_conn h2conn hd3 hm₀_ge
        hxC hyC hxy hvx hvy hx_deg hy_deg hwvx hwvy hP₀ hP₀C hwP₀
  · have hex_cut : ∃ w₀ ∈ U, ¬ IsConnSet G (U.erase w₀) := by
      by_contra hall
      exact h2conn fun z hz => by by_contra hn; exact hall ⟨z, hz, hn⟩
    obtain ⟨w₀, hw₀U, hnot_conn⟩ := hex_cut
    exact cut_vertex_discharge (fun S ms hlt => hIH G w S ms hlt hno) hno hU_conn hvU hCE
      hC_conn hw₀U hnot_conn hm₀_max hm₀_deg hd2
      (fun u _ huv => by dsimp only [m₀, tightDeficit]; simp only [huv, ↓reduceIte])
      hxC hyC hxy hvx hvy hm₀v1 (le_of_eq hm₀x.symm) (le_of_eq hm₀y.symm)
      hc_ne hwvx hwvy hP₀ hP₂ hP₀C hP₂C hwP₀ hwP₂

end S1Graphs.StalledC2LargeK3

/-! ### Module: CyclesMod3.CycleMod3MinDeg4 -/



/-!
# Main `k = 3` (`minDegree ≥ 4`) Connected Deficit Induction and Divisibility Theorems

Combines `ConnectedDeficitK3`, `PendantTailK3`, `CoreClosureK3`, and `StalledC2LargeK3` via
strong induction on `U.card` to establish:
1. `S1Graphs.exists_cycle_weight_dvd_three`: every finite simple graph with `4 ≤ G.minDegree` and
   integer vertex/edge weights contains a simple cycle whose weight is divisible by `3`.
2. `S1Graphs.exists_cycle_weight_dvd_le_three`: unified `2 ≤ k ≤ 3` theorem
   at `k + 1 ≤ G.minDegree`.
-/


namespace S1Graphs.CycleMod3MinDeg4

open SimpleGraph
open S1Graphs.ConnectedDeficitK3
open S1Graphs.PendantTailK3
open S1Graphs.CoreClosureK3
open S1Graphs.StalledC2LargeK3

/-! ## 1. Deficit Monotonicity and `L = 0, 1` `PendantDecomp` Unpackers -/

/-- Unified 5-state induction predicate on `(U, m)`. -/
def FiveState {V : Type*} [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ZMod 3)
    (U : Finset V) (m : V → ℕ) : Prop :=
  ConfigA U m ∨ ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m ∨
    ∃ (V_core : Finset V) (r : V) (L : ℕ) (p : Fin (L + 1) → V),
      EscapingCore G w V_core r ∧ PendantDecomp G U V_core r L p

private lemma configA_mono {V : Type*} {U : Finset V} {m₀ m : V → ℕ}
    (hle : ∀ u ∈ U, m₀ u ≤ m u) : ConfigA U m₀ → ConfigA U m :=
  fun ⟨x, hx, h4⟩ => ⟨x, hx, le_trans h4 (hle x hx)⟩

private lemma configB_mono {V : Type*} {U : Finset V} {m₀ m : V → ℕ}
    (hle : ∀ u ∈ U, m₀ u ≤ m u) : ConfigB U m₀ → ConfigB U m :=
  fun ⟨x, hx, y, hy, hxy, h1, h2⟩ =>
    ⟨x, hx, y, hy, hxy, le_trans h1 (hle x hx), le_trans h2 (hle y hy)⟩

private lemma configC2_mono {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {U : Finset V} {m₀ m : V → ℕ} (hle : ∀ u ∈ U, m₀ u ≤ m u) :
    ConfigC2 G w U m₀ → ConfigC2 G w U m :=
  fun ⟨x, hx, y, hy, hxy, h1, h2, hp⟩ =>
    ⟨x, hx, y, hy, hxy, le_trans h1 (hle x hx), le_trans h2 (hle y hy), hp⟩

private lemma configC3_mono {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {U : Finset V} {m₀ m : V → ℕ} (hle : ∀ u ∈ U, m₀ u ≤ m u) :
    ConfigC3 G w U m₀ → ConfigC3 G w U m :=
  fun ⟨x, hx, y, hy, hxy, h1, h2, hp⟩ =>
    ⟨x, hx, y, hy, hxy, le_trans h1 (hle x hx), le_trans h2 (hle y hy), hp⟩

private lemma pendantDecomp_zero_of_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {V_core : Finset V} {r : V} (hr : r ∈ V_core) :
    PendantDecomp G V_core V_core r 0 (fun _ => r) := by
  refine ⟨hr, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro i j _
    exact Fin.ext ((Nat.lt_one_iff.mp i.isLt).trans (Nat.lt_one_iff.mp j.isLt).symm)
  · intro i hi; exact (hi (Nat.lt_one_iff.mp i.isLt)).elim
  · ext z; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨Or.inl, fun h => h.elim id fun ⟨_, heq⟩ => heq ▸ hr⟩
  · intro _ _ _ i hi; exact (hi (Nat.lt_one_iff.mp i.isLt)).elim
  · intro i j hij
    rcases hij with hi | hj
    · exact (hi (Nat.lt_one_iff.mp i.isLt)).elim
    · exact (hj (Nat.lt_one_iff.mp j.isLt)).elim

private lemma pendantDecomp_zero_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {p : Fin 1 → V} (hd : PendantDecomp G C V_core r 0 p) :
    C = V_core := by
  rcases hd with ⟨hr, _, hp0, _, hC, _, _⟩
  rw [hC]; ext z; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun h => h.elim id ?_, Or.inl⟩
  rintro ⟨i, rfl⟩
  have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  rw [hi0, hp0]; exact hr

private lemma pendantDecomp_one_unpack {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {p : Fin 2 → V} (hd : PendantDecomp G C V_core r 1 p) :
    let leaf := p ⟨1, by decide⟩
    leaf ∉ V_core ∧ C = insert leaf V_core ∧ G.Adj r leaf ∧
      (∀ u ∈ V_core, u ≠ r → ¬ G.Adj u leaf) := by
  intro leaf
  rcases hd with ⟨hr, _, hp0, hnot, hC, hno_cross, htail⟩
  refine ⟨hnot ⟨1, by decide⟩ (by decide), ?_, ?_, ?_⟩
  · rw [hC]; ext z
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro (hz | ⟨i, rfl⟩)
      · exact Or.inr hz
      · fin_cases i
        · exact Or.inr (hp0 ▸ hr)
        · exact Or.inl rfl
    · rintro (rfl | hz)
      · exact Or.inr ⟨⟨1, by decide⟩, rfl⟩
      · exact Or.inl hz
  · rw [← hp0]; exact (htail 0 ⟨1, by decide⟩ (Or.inr (by decide))).mpr (Or.inl rfl)
  · intro u hu hur; exact hno_cross u hu hur ⟨1, by decide⟩ (by decide)

/-! ## 2. Pendant Multi-Hit Closure, Cut-Side Witness Extraction, and Single-Component Step -/

private lemma pendant_multi_hit_close {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C V_core : Finset V} {m : V → ℕ}
    {v r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hL : 1 ≤ L) (hcore : EscapingCore G w V_core r) (hd : PendantDecomp G C V_core r L p)
    (hvU : v ∈ U) (hC_sub : C ⊆ U.erase v) (hno : NoZeroEdgeCycle G w)
    (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u))
    (hv_leaf : G.Adj v (p ⟨L, Nat.lt_succ_self L⟩))
    (hex : ∃ z ∈ C, z ≠ p ⟨L, Nat.lt_succ_self L⟩ ∧ G.Adj v z) :
    ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m := by
  by_cases hL1 : L = 1
  · subst hL1
    obtain ⟨hleaf_not, hC_eq, hr_leaf, hleaf_only⟩ := pendantDecomp_one_unpack hd
    have hv_core : ∃ z ∈ V_core, G.Adj v z := by
      obtain ⟨z, hzC, hzne, hvz⟩ := hex
      rw [hC_eq, Finset.mem_insert] at hzC
      exact ⟨z, hzC.resolve_left hzne, hvz⟩
    exact escapingCore_L1_multi_hit hcore hleaf_not hC_eq hr_leaf hleaf_only
      hvU hC_sub hv_leaf hv_core hno hvmax hdeg
  · have hL2 : 2 ≤ L := by omega
    let idxL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
    let idxPrev : Fin (L + 1) := ⟨L - 1, by omega⟩
    by_cases hv_prev : G.Adj v (p idxPrev)
    · obtain ⟨hleaf_C, hleaf_not, hleaf_deg⟩ := degIn_leaf_eq_one hL hd
      have hprev_C : p idxPrev ∈ C := tail_mem hd idxPrev
      have hprev_not : p idxPrev ∉ V_core := hd.2.2.2.1 idxPrev (by simp [idxPrev]; omega)
      have hlp_ne : p idxL ≠ p idxPrev := fun heq => by
        have hv_eq := congrArg Fin.val (hd.2.1 heq); simp only [idxL, idxPrev] at hv_eq; omega
      have hprev_leaf : G.Adj (p idxPrev) (p idxL) :=
        (hd.2.2.2.2.2.2 idxPrev idxL (Or.inr (by simp [idxL]; omega))).mpr
          (Or.inl (by simp [idxL, idxPrev]; omega))
      have hm_leaf : 2 ≤ m (p idxL) := by
        have h4 := hdeg (p idxL) hleaf_C
        dsimp only [idxL] at h4 ⊢
        rw [hleaf_deg] at h4
        simp only [hv_leaf, ↓reduceIte] at h4; omega
      have hm_v : 2 ≤ m v :=
        le_trans hm_leaf (hvmax (p idxL) (Finset.mem_of_mem_erase (hC_sub hleaf_C)))
      have hp0 : p 0 = r := hd.2.2.1
      have h0P : (0 : Fin (L + 1)).val ≤ idxPrev.val := by simp
      let P_tail : G.Walk (p idxPrev) r := hp0 ▸ (tailPath hd 0 idxPrev h0P).reverse
      have hPt_path : P_tail.IsPath := by
        subst hp0; exact tailPath_reverse_isPath hd 0 idxPrev h0P
      have hPt_C : ∀ z ∈ P_tail.support, z ∈ C := by
        subst hp0; intro z hz
        obtain ⟨k, _, rfl⟩ := (mem_tailPath_reverse_support hd 0 idxPrev h0P z).mp hz
        exact tail_mem hd k
      have hPt_core : ∀ z ∈ P_tail.support, z ∈ V_core → z = r := by
        subst hp0; intro z hz hzV
        obtain ⟨k, _, rfl⟩ := (mem_tailPath_reverse_support hd 0 idxPrev h0P z).mp hz
        by_cases hk0 : k.val = 0
        · exact congrArg p (Fin.ext hk0)
        · exact (hd.2.2.2.1 k hk0 hzV).elim
      have hPt_nleaf : p idxL ∉ P_tail.support := by
        subst hp0; intro hz
        obtain ⟨k, ⟨_, hkle⟩, hk_eq⟩ := (mem_tailPath_reverse_support hd 0 idxPrev h0P _).mp hz
        have hval := congrArg Fin.val (hd.2.1 hk_eq); simp only [idxL, idxPrev] at hval hkle; omega
      have hdeg_core : ∀ u ∈ V_core, u ≠ r →
          4 ≤ degIn G V_core u + (if G.Adj v u then m u + 1 else m u) := by
        intro u hu hur
        have hdC := degIn_core_nonroot hd hu hur
        have h4 := hdeg u (core_subset hd hu); rwa [hdC] at h4
      exact Or.inr (escapingCore_tail_adj_prev_all_hit hcore (core_subset hd)
        hleaf_C hleaf_not hprev_C hprev_not hlp_ne hvU hC_sub hv_leaf hv_prev hprev_leaf
        hm_leaf hm_v P_tail hPt_path hPt_C hPt_core hPt_nleaf hdeg_core hno)
    · exact Or.inr (Or.inl (pendant_skip_prev_configC2 hL2 hd (escapingCore_isConnSet hcore).1
        hC_sub hvU hvmax hdeg hno hv_leaf hv_prev hex))

private lemma state_hasTwoPathWeights_or_close {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C₁ : Finset V} {m : V → ℕ} {v : V}
    (hvU : v ∈ U) (hC_sub : C₁ ⊆ U.erase v) (hC_conn : IsConnSet G C₁)
    (hu₀ : ∃ u₀ ∈ C₁, G.Adj v u₀) (hno : NoZeroEdgeCycle G w)
    (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C₁, 4 ≤ degIn G C₁ u + (if G.Adj v u then m u + 1 else m u))
    (hst : FiveState G w C₁ (fun u => if G.Adj v u then m u + 1 else m u)) :
    (ConfigA U m ∨ ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m) ∨
      ∃ x₁ ∈ C₁, 1 ≤ m x₁ ∧ HasTwoPathWeights G w (insert v C₁) v x₁ := by
  have hv_not : v ∉ C₁ := fun hvC => (Finset.mem_erase.mp (hC_sub hvC)).1 rfl
  rcases hst with hA | hB | hC2 | hC3 | ⟨V_core, r, L, p, hcore, hd⟩
  · rcases lift_configA hvU hvmax hC_sub hA with hA' | hB'
    · exact Or.inl (Or.inl hA')
    · exact Or.inl (Or.inr (Or.inl hB'))
  · rcases lift_configB hno hvU hvmax hC_sub hC_conn hB with hB' | hC2'
    · exact Or.inl (Or.inr (Or.inl hB'))
    · exact Or.inl (Or.inr (Or.inr (Or.inl hC2')))
  · rcases lift_configC2 hno hvU hvmax hC_sub hC2 with hC2' | hC3' | hstall
    · exact Or.inl (Or.inr (Or.inr (Or.inl hC2')))
    · exact Or.inl (Or.inr (Or.inr (Or.inr hC3')))
    · exact Or.inr (stalledC2_hasTwoPathWeights hv_not hstall)
  · exact Or.inl (Or.inr (Or.inr (Or.inr (lift_configC3 hno hvU hvmax hC_sub hC3))))
  · by_cases hL0 : L = 0
    · subst hL0
      have hCEq : C₁ = V_core := pendantDecomp_zero_eq hd
      subst hCEq
      rcases escapingCore_L0_two_paths_or_close hcore hvU hC_sub hu₀ hno hvmax hdeg with
        hB | hC2 | hC3 | htp
      · exact Or.inl (Or.inr (Or.inl hB))
      · exact Or.inl (Or.inr (Or.inr (Or.inl hC2)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr hC3)))
      · exact Or.inr htp
    · have hL1 : 1 ≤ L := by omega
      by_cases hv_leaf : G.Adj v (p ⟨L, Nat.lt_succ_self L⟩)
      · obtain ⟨x₁, hx₁V, hx₁r, hdx₁, htwo⟩ := escapingCore_exists_nonroot_two_paths hcore
        have hx₁C : x₁ ∈ C₁ := core_subset hd hx₁V
        by_cases hmx₁ : 1 ≤ m x₁
        · exact Or.inr ⟨x₁, hx₁C, hmx₁,
            pendant_only_adj_leaf_two_paths hd hv_not hv_leaf hx₁V hx₁r htwo⟩
        · have hdC := degIn_core_nonroot hd hx₁V hx₁r
          have h4 := hdeg x₁ hx₁C; rw [hdC] at h4
          have hvx₁ : G.Adj v x₁ := by
            by_contra hnv; simp only [hnv, ↓reduceIte] at h4; omega
          have hx₁_ne_leaf : x₁ ≠ p ⟨L, Nat.lt_succ_self L⟩ := fun heq =>
            leaf_notMem_core hL1 hd (heq ▸ hx₁V)
          rcases pendant_multi_hit_close hL1 hcore hd hvU hC_sub hno hvmax hdeg hv_leaf
              ⟨x₁, hx₁C, hx₁_ne_leaf, hvx₁⟩ with hB | hC2 | hC3
          · exact Or.inl (Or.inr (Or.inl hB))
          · exact Or.inl (Or.inr (Or.inr (Or.inl hC2)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr hC3)))
      · exact Or.inl (Or.inr (Or.inl
          (pendant_not_adj_leaf hL1 hd hC_sub hvU hvmax hdeg hv_leaf)))

/-! ## 3. Cut-Vertex Gluing and Single-Component `EscapingCore + PendantDecomp` Step -/

private lemma cut_split_close {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C₁ C₂ : Finset V} {m : V → ℕ} {v : V}
    (hvU : v ∈ U) (hC₁ : C₁ ⊆ U.erase v) (hC₂ : C₂ ⊆ U.erase v) (hdisj : Disjoint C₁ C₂)
    (hC₁_conn : IsConnSet G C₁) (hC₂_conn : IsConnSet G C₂)
    (hu₁ : ∃ u₁ ∈ C₁, G.Adj v u₁) (hu₂ : ∃ u₂ ∈ C₂, G.Adj v u₂)
    (hno : NoZeroEdgeCycle G w) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg₁ : ∀ u ∈ C₁, 4 ≤ degIn G C₁ u + (if G.Adj v u then m u + 1 else m u))
    (hdeg₂ : ∀ u ∈ C₂, 4 ≤ degIn G C₂ u + (if G.Adj v u then m u + 1 else m u))
    (hst₁ : FiveState G w C₁ (fun u => if G.Adj v u then m u + 1 else m u))
    (hst₂ : FiveState G w C₂ (fun u => if G.Adj v u then m u + 1 else m u)) :
    FiveState G w U m := by
  rcases state_hasTwoPathWeights_or_close hvU hC₁ hC₁_conn hu₁ hno hvmax hdeg₁ hst₁ with
    (hA | hB | hC2 | hC3) | ⟨x₁, hx₁, hm₁, htp₁⟩
  · exact Or.inl hA
  · exact Or.inr (Or.inl hB)
  · exact Or.inr (Or.inr (Or.inl hC2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hC3)))
  · rcases state_hasTwoPathWeights_or_close hvU hC₂ hC₂_conn hu₂ hno hvmax hdeg₂ hst₂ with
      (hA | hB | hC2 | hC3) | ⟨x₂, hx₂, hm₂, htp₂⟩
    · exact Or.inl hA
    · exact Or.inr (Or.inl hB)
    · exact Or.inr (Or.inr (Or.inl hC2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hC3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (cut_bridge_configC3 hC₁ hC₂ hdisj hvU hx₁ hx₂ hm₁ hm₂ htp₁ htp₂))))

private lemma single_comp_pendant_step {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C V_core : Finset V} {m : V → ℕ}
    {v r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hvU : v ∈ U) (hCE : C = U.erase v) (hu₀ : ∃ u₀ ∈ C, G.Adj v u₀)
    (hno : NoZeroEdgeCycle G w) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u))
    (hcore : EscapingCore G w V_core r) (hd : PendantDecomp G C V_core r L p) :
    FiveState G w U m := by
  have hC_sub : C ⊆ U.erase v := by rw [hCE]
  by_cases hL0 : L = 0
  · subst hL0
    have hCEq : C = V_core := pendantDecomp_zero_eq hd
    subst hCEq
    rcases escapingCore_L0_single_comp hcore hvU hCE hu₀ hno hvmax hdeg with
      hA | hB | hC2 | hC3 | hcoreU | ⟨r', hr', hcore', hvr', honly'⟩
    · exact Or.inl hA
    · exact Or.inr (Or.inl hB)
    · exact Or.inr (Or.inr (Or.inl hC2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hC3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨U, v, 0, fun _ => v, hcoreU, pendantDecomp_zero_of_mem hvU⟩)))
    · have hd0 : PendantDecomp G C C r' 0 (fun _ => r') := pendantDecomp_zero_of_mem hr'
      obtain ⟨p', hp'⟩ := pendant_only_adj_leaf_extend hd0 hvU hvr' honly' hCE
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨C, r', 1, p', hcore', hp'⟩)))
  · have hL1 : 1 ≤ L := by omega
    by_cases hv_leaf : G.Adj v (p ⟨L, Nat.lt_succ_self L⟩)
    · by_cases honly : ∀ z ∈ C, G.Adj v z → z = p ⟨L, Nat.lt_succ_self L⟩
      · obtain ⟨p', hp'⟩ := pendant_only_adj_leaf_extend hd hvU hv_leaf honly hCE
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨V_core, r, L + 1, p', hcore, hp'⟩)))
      · simp only [not_forall] at honly
        obtain ⟨z, hzC, hvz, hzne⟩ := honly
        rcases pendant_multi_hit_close hL1 hcore hd hvU hC_sub hno hvmax hdeg hv_leaf
            ⟨z, hzC, hzne, hvz⟩ with hB | hC2 | hC3
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr (Or.inl hC2))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hC3)))
    · exact Or.inr (Or.inl (pendant_not_adj_leaf hL1 hd hC_sub hvU hvmax hdeg hv_leaf))

private lemma fiveState_univ_zero_false {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → ZMod 3} (hmin : 4 ≤ G.minDegree)
    (hst : FiveState G w Finset.univ (fun _ => 0)) : False := by
  have deg_univ : ∀ u : Fin n, 4 ≤ degIn G Finset.univ u := fun u => by
    have heq : degIn G Finset.univ u = G.degree u := by
      rw [degIn, ← G.neighborFinset_eq_filter, card_neighborFinset_eq_degree]
    rw [heq]; exact le_trans hmin (G.minDegree_le_degree u)
  rcases hst with ⟨_, _, h⟩ | ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, h, _⟩ |
    ⟨_, _, _, _, _, h, _⟩ | ⟨V_core, r, L, p, hcore, hd⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · by_cases hL0 : L = 0
    · subst hL0
      have hUeq : (Finset.univ : Finset (Fin n)) = V_core := pendantDecomp_zero_eq hd
      have hd3 : degIn G Finset.univ r ≤ 3 := hUeq ▸ escapingCore_degIn_le_three hcore r hd.1
      have hd4 := deg_univ r; omega
    · have hL1 : 1 ≤ L := by omega
      have hd1 := (degIn_leaf_eq_one hL1 hd).2.2
      have hd4 := deg_univ (p ⟨L, Nat.lt_succ_self L⟩); omega

/-! ## 3b. `|C| ≥ 3` Lower Bound on `StalledC2` and Main Strong Induction -/

private lemma path_in_pair_eq_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {x y : V} (hxy : x ≠ y) {P : G.Walk x y}
    (hP : P.IsPath) (hPC : ∀ z ∈ P.support, z ∈ ({x, y} : Finset V)) :
    edgePathWeight w P = w s(x, y) := by
  cases P with
  | nil => exact (hxy rfl).elim
  | @cons _ u₁ _ h1 P1 =>
    have hu1 : u₁ ∈ ({x, y} : Finset V) := hPC u₁ (by simp)
    rw [Walk.cons_isPath_iff] at hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
    rcases hu1 with rfl | rfl
    · exact (h1.ne rfl).elim
    · cases P1 with
      | nil => simp
      | @cons _ _ _ _ P2 =>
        rw [Walk.cons_isPath_iff] at hP; exact (hP.1.2 (Walk.end_mem_support P2)).elim

private lemma zero_ne_two_mul_c (c : ZMod 3) (hc : c ≠ 0) : (0 : ZMod 3) ≠ 2 * c := by
  revert c hc; decide +kernel

private lemma stalledC2_card_ge_three {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {m : V → ℕ} {v : V} {C : Finset V}
    (hst : StalledC2 G w m v C) : 3 ≤ C.card := by
  rcases hst with ⟨x, hxC, y, hyC, hxy, _, _, _, _, c, hc, _, _,
    P₀, P₂, hP₀, hP₂, hP₀C, hP₂C, hwP₀, hwP₂⟩
  have hsub : ({x, y} : Finset V) ⊆ C := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    exact hz.elim (fun e => e ▸ hxC) (fun e => e ▸ hyC)
  by_contra hlt
  have heq : ({x, y} : Finset V) = C :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hxy]; omega)
  have e0 := path_in_pair_eq_edge (w := w) hxy hP₀ (fun z hz => heq.symm ▸ hP₀C z hz)
  have e2 := path_in_pair_eq_edge (w := w) hxy hP₂ (fun z hz => heq.symm ▸ hP₂C z hz)
  have h02 : (0 : ZMod 3) = 2 * c := by rw [← hwP₀, ← hwP₂, e0, e2]
  exact zero_ne_two_mul_c c hc h02

private lemma lift_configC2_tight {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C : Finset V} {m : V → ℕ} {v : V}
    (hno : NoZeroEdgeCycle G w) (hvU : v ∈ U) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hC_sub : C ⊆ U.erase v)
    (hdeg₁ : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u))
    (hC2₀ : ConfigC2 G w C (fun u => 4 - degIn G C u)) :
    ConfigC2 G w U m ∨ ConfigC3 G w U m ∨
      ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ G.Adj v x ∧ G.Adj v y ∧
        m x = 1 ∧ m y = 1 ∧ degIn G C x = 2 ∧ degIn G C y = 2 ∧
        ∃ c : ZMod 3, c ≠ 0 ∧ w s(v, x) = c ∧ w s(v, y) = c ∧
          ∃ P₀ P₂ : G.Walk x y, P₀.IsPath ∧ P₂.IsPath ∧
            (∀ z ∈ P₀.support, z ∈ C) ∧ (∀ z ∈ P₂.support, z ∈ C) ∧
            edgePathWeight w P₀ = 0 ∧ edgePathWeight w P₂ = 2 * c := by
  rcases hC2₀ with ⟨x₀, hx₀C, y₀, hy₀C, hx₀y₀, hm₀x₀, hm₀y₀, P₁, P₂, hP₁, hP₂, hP₁C, hP₂C, hneP⟩
  have hx₀_le2 : degIn G C x₀ ≤ 2 := by dsimp only at hm₀x₀; omega
  have hy₀_le2 : degIn G C y₀ ≤ 2 := by dsimp only at hm₀y₀; omega
  have hx₀v : x₀ ≠ v := (Finset.mem_erase.mp (hC_sub hx₀C)).1
  have hy₀v : y₀ ≠ v := (Finset.mem_erase.mp (hC_sub hy₀C)).1
  let m_xy : V → ℕ := fun u => if u = v then m v else if u = x₀ ∨ u = y₀ then m u else 0
  have hm_xy_le : ∀ u, m_xy u ≤ m u := fun u => by
    dsimp only [m_xy]
    split_ifs with huv _
    · rw [huv]
    · exact le_rfl
    · exact Nat.zero_le _
  have hm_xy_v : m_xy v = m v := by simp [m_xy]
  have hvmax_xy : ∀ u ∈ U, m_xy u ≤ m_xy v := fun u hu => by
    rw [hm_xy_v]; exact le_trans (hm_xy_le u) (hvmax u hu)
  have hm_xy_x₀ : m_xy x₀ = m x₀ := by simp [m_xy, hx₀v]
  have hm_xy_y₀ : m_xy y₀ = m y₀ := by simp [m_xy, hy₀v]
  have h2x₀ : 2 ≤ (if G.Adj v x₀ then m_xy x₀ + 1 else m_xy x₀) := by
    rw [hm_xy_x₀]; have := hdeg₁ x₀ hx₀C; omega
  have h2y₀ : 2 ≤ (if G.Adj v y₀ then m_xy y₀ + 1 else m_xy y₀) := by
    rw [hm_xy_y₀]; have := hdeg₁ y₀ hy₀C; omega
  have hC2_xy : ConfigC2 G w C (fun u => if G.Adj v u then m_xy u + 1 else m_xy u) :=
    ⟨x₀, hx₀C, y₀, hy₀C, hx₀y₀, h2x₀, h2y₀, P₁, P₂, hP₁, hP₂, hP₁C, hP₂C, hneP⟩
  rcases lift_configC2 hno hvU hvmax_xy hC_sub hC2_xy with hC2 | hC3 | hst
  · exact Or.inl (configC2_mono (fun u _ => hm_xy_le u) hC2)
  · exact Or.inr (Or.inl (configC3_mono (fun u _ => hm_xy_le u) hC3))
  · right; right
    rcases hst with ⟨x, hxC, y, hyC, hxy, hvx, hvy, hmx_xy, hmy_xy,
      c, hc, hwvx, hwvy, Q₀, Q₂, hQ₀, hQ₂, hQ₀C, hQ₂C, hwQ₀, hwQ₂⟩
    have mem_pair : ∀ {z : V}, z ∈ C → G.Adj v z → m_xy z = 1 → m z = 1 ∧ degIn G C z = 2 := by
      intro z hzC hvz hmz
      have hzv : z ≠ v := (Finset.mem_erase.mp (hC_sub hzC)).1
      dsimp only [m_xy] at hmz
      simp only [hzv, ↓reduceIte] at hmz
      by_cases hz_eq : z = x₀ ∨ z = y₀
      · simp only [hz_eq, ↓reduceIte] at hmz
        have hz_le2 : degIn G C z ≤ 2 := by
          rcases hz_eq with rfl | rfl
          · exact hx₀_le2
          · exact hy₀_le2
        have hz_ge4 := hdeg₁ z hzC
        simp only [hvz, ↓reduceIte] at hz_ge4
        exact ⟨hmz, by omega⟩
      · simp only [hz_eq, ↓reduceIte] at hmz
        omega
    obtain ⟨hmx, hx_deg⟩ := mem_pair hxC hvx hmx_xy
    obtain ⟨hmy, hy_deg⟩ := mem_pair hyC hvy hmy_xy
    exact ⟨x, hxC, y, hyC, hxy, hvx, hvy, hmx, hmy, hx_deg, hy_deg,
      c, hc, hwvx, hwvy, Q₀, Q₂, hQ₀, hQ₂, hQ₀C, hQ₂C, hwQ₀, hwQ₂⟩

theorem fiveState_of_isConnSet :
    ∀ (n : ℕ) {W : Type} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (w : Sym2 W → ZMod 3) (U : Finset W) (m : W → ℕ),
      U.card = n → IsConnSet G U → NoZeroEdgeCycle G w →
      (∀ u ∈ U, 4 ≤ degIn G U u + m u) →
      FiveState G w U m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _instEq G _ w U m hcard hconn hno hdegU
    obtain ⟨v, hvU, hvmax⟩ := Finset.exists_max_image U m hconn.1
    by_cases hmv4 : 4 ≤ m v
    · exact Or.inl ⟨v, hvU, hmv4⟩
    · have hd_pos : 0 < (U.filter (G.Adj v)).card := by
        have h4 := hdegU v hvU; dsimp only [degIn] at h4; omega
      obtain ⟨u₀, hu₀F⟩ := Finset.card_pos.mp hd_pos
      rw [Finset.mem_filter] at hu₀F
      have hu₀E : u₀ ∈ U.erase v := Finset.mem_erase.mpr ⟨hu₀F.2.ne', hu₀F.1⟩
      obtain ⟨C, hC_sub, hu₀C, hC_conn, _, hC_deg, hsplit⟩ :=
        comp_erase_dichotomy hconn hvU hu₀E hu₀F.2 m
      let m' : W → ℕ := fun u => if G.Adj v u then m u + 1 else m u
      have hdeg₁ : ∀ u ∈ C, 4 ≤ degIn G C u + m' u := fun u hu => by
        have heq : degIn G C u + m' u = degIn G U u + m u := hC_deg u hu
        rw [heq]; exact hdegU u (Finset.mem_of_mem_erase (hC_sub hu))
      have hEr_lt : (U.erase v).card < n := by
        rw [Finset.card_erase_of_mem hvU, hcard]
        have h2 : 2 ≤ U.card := Finset.card_pair hu₀F.2.ne' ▸ Finset.card_le_card (by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          exact hz.elim (fun e => e ▸ hu₀F.1) (fun e => e ▸ hvU))
        omega
      have hC_lt : C.card < n := lt_of_le_of_lt (Finset.card_le_card hC_sub) hEr_lt
      rcases hsplit with hCE | ⟨u₂, _, hvu₂, C₂, hC₂_sdiff, hdisj, hu₂C₂, hC₂_conn, _, hC₂_deg⟩
      · let m₀ : W → ℕ := fun u => 4 - degIn G C u
        have hm₀_le : ∀ u ∈ C, m₀ u ≤ m' u := fun u hu => by
          have := hdeg₁ u hu; dsimp only [m₀]; omega
        have hdeg₀ : ∀ u ∈ C, 4 ≤ degIn G C u + m₀ u := fun u _ => by dsimp only [m₀]; omega
        rcases ih C.card hC_lt G w C m₀ rfl hC_conn hno hdeg₀ with
          hA₀ | hB₀ | hC2₀ | hC3₀ | ⟨V_core, r, L, p, hcore, hd⟩
        · rcases lift_configA hvU hvmax hC_sub (configA_mono hm₀_le hA₀) with hA | hB
          · exact Or.inl hA
          · exact Or.inr (Or.inl hB)
        · rcases lift_configB hno hvU hvmax hC_sub hC_conn (configB_mono hm₀_le hB₀) with hB | hC2
          · exact Or.inr (Or.inl hB)
          · exact Or.inr (Or.inr (Or.inl hC2))
        · rcases lift_configC2_tight hno hvU hvmax hC_sub hdeg₁ hC2₀ with
            hC2 | hC3 | ⟨x, hxC, y, hyC, hxy, hvx, hvy, hmx, hmy, hx_deg, hy_deg,
              c, hc, hwvx, hwvy, P₀, P₂, hP₀, hP₂, hP₀C, hP₂C, hwP₀, hwP₂⟩
          · exact Or.inr (Or.inr (Or.inl hC2))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hC3)))
          · have hstall : StalledC2 G w m v C :=
              ⟨x, hxC, y, hyC, hxy, hvx, hvy, hmx, hmy, c, hc, hwvx, hwvy,
                P₀, P₂, hP₀, hP₂, hP₀C, hP₂C, hwP₀, hwP₂⟩
            have hc3 : 3 ≤ C.card := stalledC2_card_ge_three hstall
            by_cases hc_eq3 : C.card = 3
            · rcases stalledC2_card_three hc_eq3 hvU hCE hno hvmax hdeg₁ hstall with
                hB | hC2 | hC3 | ⟨r, hrU, hcoreU⟩
              · exact Or.inr (Or.inl hB)
              · exact Or.inr (Or.inr (Or.inl hC2))
              · exact Or.inr (Or.inr (Or.inr (Or.inl hC3)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨U, r, 0, fun _ => r, hcoreU, pendantDecomp_zero_of_mem hrU⟩)))
            · have hc4 : 4 ≤ C.card := by omega
              rcases stalledC2_deg_two_card_ge_four
                  (fun G' instG' w' S ms hS_lt hno' hS_conn hdegS =>
                    @ih S.card (lt_of_lt_of_eq hS_lt hcard) W _instEq G' instG' w' S ms rfl
                      hS_conn hno' hdegS)
                  hno hconn hvU hCE hC_conn hc4 hvmax hdegU
                  hxC hyC hxy hvx hvy hmx hmy hx_deg hy_deg hc hwvx hwvy
                  hP₀ hP₂ hP₀C hP₂C hwP₀ hwP₂ with
                hA | hB | hC2 | hC3
              · exact Or.inl hA
              · exact Or.inr (Or.inl hB)
              · exact Or.inr (Or.inr (Or.inl hC2))
              · exact Or.inr (Or.inr (Or.inr (Or.inl hC3)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            (lift_configC3 hno hvU hvmax hC_sub (configC3_mono hm₀_le hC3₀)))))
        · exact single_comp_pendant_step hvU hCE ⟨u₀, hu₀C, hu₀F.2⟩ hno hvmax hdeg₁ hcore hd
      · have hC₂_sub : C₂ ⊆ U.erase v :=
          fun z hz => (Finset.mem_sdiff.mp (hC₂_sdiff hz)).1
        have hC₂_lt : C₂.card < n := lt_of_le_of_lt (Finset.card_le_card hC₂_sub) hEr_lt
        have hdeg₂ : ∀ u ∈ C₂, 4 ≤ degIn G C₂ u + m' u := fun u hu => by
          have heq : degIn G C₂ u + m' u = degIn G U u + m u := hC₂_deg u hu
          rw [heq]; exact hdegU u (Finset.mem_of_mem_erase (hC₂_sub hu))
        exact cut_split_close hvU hC_sub hC₂_sub hdisj hC_conn hC₂_conn
          ⟨u₀, hu₀C, hu₀F.2⟩ ⟨u₂, hu₂C₂, hvu₂⟩ hno hvmax hdeg₁ hdeg₂
          (ih C.card hC_lt G w C m' rfl hC_conn hno hdeg₁)
          (ih C₂.card hC₂_lt G w C₂ m' rfl hC₂_conn hno hdeg₂)

/-! ## 4. Pure `ZMod 3` Zero-Cycle Theorem and Top-Level Divisibility Theorems -/

end S1Graphs.CycleMod3MinDeg4

namespace S1Graphs

open SimpleGraph
open S1Graphs.ConnectedDeficitK3
open S1Graphs.CycleMod3MinDeg4

/-- Every connected `G : SimpleGraph (Fin n)` with `4 ≤ G.minDegree` and `w : Sym2 (Fin n) → ZMod 3`
contains a simple cycle of edge-weight sum `0`. -/
theorem exists_zero_edge_cycle_zmod3 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : 4 ≤ G.minDegree) (w : Sym2 (Fin n) → ZMod 3) :
    ∃ (v : Fin n) (c : G.Walk v v), c.IsCycle ∧ (c.edges.map w).sum = 0 := by
  by_contra! hno
  have hne : Nonempty (Fin n) := hconn.nonempty
  have hU_conn : IsConnSet G Finset.univ := by
    refine ⟨Finset.univ_nonempty, fun x _ y _ => ?_⟩
    obtain ⟨W₀⟩ := hconn x y
    exact ⟨W₀.bypass, W₀.bypass_isPath, fun _ _ => Finset.mem_univ _⟩
  have hdeg : ∀ u ∈ (Finset.univ : Finset (Fin n)),
      4 ≤ degIn G Finset.univ u + (fun _ : Fin n => 0) u := by
    intro u _
    have heq : degIn G Finset.univ u = G.degree u := by
      rw [degIn, ← G.neighborFinset_eq_filter, card_neighborFinset_eq_degree]
    rw [heq, add_zero]; exact le_trans hmin (G.minDegree_le_degree u)
  exact fiveState_univ_zero_false hmin
    (fiveState_of_isConnSet n G w Finset.univ (fun _ => 0) (Finset.card_fin n) hU_conn hno hdeg)

/-- **Main theorem (`k = 3` case of Diwan's Question 2, `arXiv:2407.01198v1`):**
Every finite simple graph with minimum degree at least `4` and any integer weights on its vertices
and edges contains a simple cycle whose weight is divisible by `3`. -/
theorem exists_cycle_weight_dvd_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : 4 ≤ G.minDegree) (wv : V → ℤ) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (3 : ℤ) ∣ cycleWeight wv we c := by
  refine exists_cycle_weight_dvd_of_connected_fin (k := 3) (d := 4) (by decide) ?_ G hG wv we
  intro n G₂ _ hconn hmin4 wv₂ we₂
  obtain ⟨v, c, hc, hz⟩ :=
    exists_zero_edge_cycle_zmod3 G₂ hconn hmin4 (absorbedEdgeWeight 3 wv₂ we₂)
  exact ⟨v, c, hc, (three_dvd_cycleWeight_iff_sum_absorbedEdgeWeight_eq_zero wv₂ we₂ hc).mpr hz⟩

/-- **Unified `2 ≤ k ≤ 3` theorem:**
For `2 ≤ k ≤ 3`, every finite simple graph with minimum degree at least `k + 1` and any integer
weights on its vertices and edges contains a simple cycle whose weight is divisible by `k`. -/
theorem exists_cycle_weight_dvd_le_three (k : ℕ) (hk₂ : 2 ≤ k) (hk₃ : k ≤ 3)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : k + 1 ≤ G.minDegree) (wv : V → ℤ) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (k : ℤ) ∣ cycleWeight wv we c := by
  have hk : k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl
  · exact exists_cycle_weight_dvd_two G hG wv we
  · exact exists_cycle_weight_dvd_three G hG wv we

end S1Graphs

/-! ### Bridge from `S1Graphs.exists_cycle_weight_dvd_le_three` to the target step -/

namespace OMA.P_arxiv_2407_01198_R3_H1

private theorem exists_equivZModOfPrimeCard {A : Type} [AddCommGroup A] [Fintype A]
    (hp : (Fintype.card A).Prime) : Nonempty (ZMod (Fintype.card A) ≃+ A) := by
  let k := Fintype.card A
  have hkpos : 0 < k := hp.pos
  have : NeZero k := ⟨hp.ne_zero⟩
  have hnt : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hp.one_lt
  obtain ⟨g, hg⟩ := exists_ne (0 : A)
  have hk_g : k • g = 0 := card_nsmul_eq_zero
  have hord_dvd : addOrderOf g ∣ k := addOrderOf_dvd_card (x := g)
  have hord_ne1 : addOrderOf g ≠ 1 := by
    intro h1
    have h0 : addOrderOf g • g = 0 := addOrderOf_nsmul_eq_zero g
    rw [h1, one_nsmul] at h0
    exact hg h0
  have hord_eq : addOrderOf g = k :=
    (hp.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
  have hnsmul_mod : ∀ n : ℕ, (n % k) • g = n • g := by
    intro n
    have hdiv := Nat.div_add_mod n k
    calc
      (n % k) • g = (n / k) • (k • g) + (n % k) • g := by
        rw [hk_g, smul_zero, zero_add]
      _ = ((n / k) * k) • g + (n % k) • g := by rw [mul_nsmul']
      _ = (k * (n / k) + n % k) • g := by rw [mul_comm, ← add_nsmul]
      _ = n • g := by rw [hdiv]
  let f : ZMod k →+ A :=
    { toFun := fun z => z.val • g
      map_zero' := by simp
      map_add' := fun x y => by
        rw [ZMod.val_add, hnsmul_mod, add_nsmul] }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hdvd : k ∣ z.val := by
      have hdvd' : addOrderOf g ∣ z.val := addOrderOf_dvd_of_nsmul_eq_zero hz
      rwa [hord_eq] at hdvd'
    have hlt : z.val < k := z.val_lt
    have hv0 : z.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact (ZMod.val_eq_zero z).mp hv0
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [k]⟩
  exact ⟨AddEquiv.ofBijective f hbij⟩

end OMA.P_arxiv_2407_01198_R3_H1

theorem OMA.solution : OMA.R_arxiv_2407_01198_R3.H1 := by
  intro A _ _ h2 h3 V _ _ G _ wv we hmin
  let k := Fintype.card A
  have hk_cases : k = 2 ∨ k = 3 := by omega
  have hp : k.Prime := by
    rcases hk_cases with h | h <;> rw [h] <;> decide
  have : NeZero k := ⟨hp.ne_zero⟩
  obtain ⟨e⟩ := OMA.P_arxiv_2407_01198_R3_H1.exists_equivZModOfPrimeCard hp
  let wvZ : V → ℤ := fun v => ((e.symm (wv v)).val : ℤ)
  let weZ : Sym2 V → ℤ := fun s => ((e.symm (we s)).val : ℤ)
  obtain ⟨u, c, hc, hdvd⟩ :=
    S1Graphs.exists_cycle_weight_dvd_le_three k h2 h3 G hmin wvZ weZ
  refine ⟨u, c, hc, ?_⟩
  have hcast : ((S1Graphs.cycleWeight wvZ weZ c : ℤ) : ZMod k) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  have hmap_list : ∀ {α : Type} (l : List α) (f : α → A),
      (((l.map (fun a => ((e.symm (f a)).val : ℤ))).sum : ℤ) : ZMod k) =
        e.symm ((l.map f).sum) := by
    intro α l f
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, map_add, ih]
      congr 1
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hzero_symm : e.symm (OMA.S_arxiv_2407_01198.cycleWeight G wv we c) = 0 := by
    unfold OMA.S_arxiv_2407_01198.cycleWeight
    rw [map_add, ← hmap_list c.support.tail wv, ← hmap_list c.edges we]
    simpa [S1Graphs.cycleWeight, wvZ, weZ] using hcast
  exact e.symm.injective (hzero_symm.trans (map_zero e.symm).symm)
