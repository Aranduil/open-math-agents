import OMAStatements.S_arxiv_2605_04783_c2
import Mathlib

/-!
Proof for arxiv-2605.04783-c2 (Theorem 6 of Chen, Yang and Zhang).

The paper's proof cites two outside results: the bound `N(K_3, G) ≤ f n + O(1)` for
`F_k`-free graphs (Zhu et al., arXiv 2207.10162) and Erdős–Simonovits stability. Both are
replaced by elementary counting, following the route the Consensus Board's codex seat proposed
(job_0c81136c791aec4d). Triangles are counted as ordered triples (`otri`, six per triangle) and
edges as ordered pairs (`opairs`, two per edge).

1. `F_k`-free means that the link of every vertex has no matching of size `k` (`LF`); this is
   proved in both directions, and `(t+1)F_k`-freeness of the join `K_t ∨ H` follows from the
   admissibility conditions (`join_lf`, `join_free`).
2. Edge and triangle counts of `K_t ∨ H_{x+y}(P,Q,R)` are computed exactly (`join_edges`,
   `join_tri`), which gives `t e(H) + N(K_3, H) = t x y + f (x+y) + Φ(P,Q,R,t)`.
3. For a graph `G` whose links have no `k`-matching: a cover of every link by at most
   `2(k-1)` vertices gives `N(K_3) ≤ (2k-2)² n` (`tri_le_lin`); edges in at least `2k-1`
   triangles have maximum degree at most `k-1`, so for every bipartition the triangles are at
   most `f n` plus a constant times the edges inside the parts (`tri_le_part`); with a max cut
   this gives rough stability (`rough_stab`).
4. The exact step (Theorem 7 of the paper, `thm7`): for large `n`, `t e(G) + N(K_3, G)` is at
   most `t ⌊n²/4⌋ + f n + c`, and equality forces `G ≅ H_n(P,Q,R)` with `(P,Q,R)` admissible and
   `Φ = c`. A missing cross edge outside `A × B` or an edge inside a part outside `A`, `B` is
   shown to cost more than it can gain (`struct_iso`, `core_E`).
5. Lemma 4 of the paper, v2 (`stab_T`): a `(t+1)F_k`-free graph with at least `(t/4 - 1/20) n²`
   triangles has `t` vertices whose removal leaves a graph whose links have no `k`-matching.
   Splitting the triangles by the number of vertices in this set (`tri_split`) and step 4 give
   the value; in the equality case each of the `t` vertices is adjacent to all others
   (`tri_split_eq`), so `G ≅ K_t ∨ H_{n-t}(P,Q,R)` (`iso_join_T`).
6. `f` exists since a graph with `ν, Δ ≤ k-1` has at most `2(k-1)²` edges, and `c` exists since
   admissible triples have at most `2f` vertices on each side (`exists_f`, `exists_c`).
-/


namespace OMA.P2605
open Finset Classical SimpleGraph OMA.S_arxiv_2605_04783_c2

noncomputable section Gen
variable {W : Type} [Fintype W] [DecidableEq W]

/-- A family of pairwise vertex-disjoint pairs, each related by `E`. -/
def IsMatR (E : W → W → Prop) (M : Finset (W × W)) : Prop :=
  (∀ p ∈ M, E p.1 p.2) ∧
    ∀ p ∈ M, ∀ p' ∈ M, p ≠ p' → p.1 ≠ p'.1 ∧ p.1 ≠ p'.2 ∧ p.2 ≠ p'.1 ∧ p.2 ≠ p'.2

lemma IsMatR.mono {E E' : W → W → Prop} (h : ∀ u v, E u v → E' u v) {M : Finset (W × W)}
    (hM : IsMatR E M) : IsMatR E' M :=
  ⟨fun p hp => h _ _ (hM.1 p hp), hM.2⟩

lemma IsMatR.subset {E : W → W → Prop} {M M' : Finset (W × W)} (hM : IsMatR E M)
    (hs : M' ⊆ M) : IsMatR E M' :=
  ⟨fun p hp => hM.1 p (hs hp), fun p hp p' hp' => hM.2 p (hs hp) p' (hs hp')⟩

/-- Every link has fewer than `k` pairwise disjoint edges: no `F_k` (centred anywhere). -/
def LF (G : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ v (M : Finset (W × W)), IsMatR (fun a b => G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) M → M.card < k

/-- Ends of a family of pairs. -/
def ends (M : Finset (W × W)) : Finset W := M.image Prod.fst ∪ M.image Prod.snd

lemma card_ends_le (M : Finset (W × W)) : (ends M).card ≤ 2 * M.card := by
  unfold ends
  calc _ ≤ (M.image Prod.fst).card + (M.image Prod.snd).card := card_union_le _ _
    _ ≤ M.card + M.card := add_le_add card_image_le card_image_le
    _ = _ := by ring

lemma mem_ends {M : Finset (W × W)} {p : W × W} (hp : p ∈ M) : p.1 ∈ ends M ∧ p.2 ∈ ends M := by
  unfold ends
  exact ⟨mem_union_left _ (mem_image_of_mem _ hp), mem_union_right _ (mem_image_of_mem _ hp)⟩

/-- If `M` is a maximal matching of `E` (no pair can be added), its ends meet every pair. -/
lemma exists_cover (E : W → W → Prop) (k : ℕ) (h : ∀ M, IsMatR E M → M.card < k) :
    ∃ C : Finset W, C.card ≤ 2 * (k - 1) ∧ ∀ u v, E u v → u ∈ C ∨ v ∈ C := by
  set S := (univ : Finset (Finset (W × W))).filter (IsMatR E) with hS
  have hne : S.Nonempty := ⟨∅, by simp [hS, IsMatR]⟩
  obtain ⟨M, hMS, hmax⟩ := S.exists_max_image Finset.card hne
  have hM : IsMatR E M := (mem_filter.1 hMS).2
  refine ⟨ends M, ?_, ?_⟩
  · have := h M hM
    have := card_ends_le M
    omega
  · intro u v huv
    by_contra hc
    push Not at hc
    have hnot : (u, v) ∉ M := fun hm => hc.1 (mem_ends hm).1
    have hM' : IsMatR E (insert (u, v) M) := by
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases mem_insert.1 hp with rfl | hp
        · exact huv
        · exact hM.1 p hp
      · have key : ∀ p ∈ M, u ≠ p.1 ∧ u ≠ p.2 ∧ v ≠ p.1 ∧ v ≠ p.2 := by
          intro p hp
          have := mem_ends hp
          refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
          exacts [hc.1 this.1, hc.1 this.2, hc.2 this.1, hc.2 this.2]
        intro p hp p' hp' hpp
        rcases mem_insert.1 hp with rfl | hp <;> rcases mem_insert.1 hp' with rfl | hp'
        · exact absurd rfl hpp
        · exact key p' hp'
        · have := key p hp
          exact ⟨this.1.symm, this.2.2.1.symm, this.2.1.symm, this.2.2.2.symm⟩
        · exact hM.2 p hp p' hp' hpp
    have h1 := hmax _ (mem_filter.2 ⟨mem_univ _, hM'⟩)
    rw [card_insert_of_notMem hnot] at h1
    omega

/-- Ordered pairs related by `E`. -/
def opairs (E : W → W → Prop) : Finset (W × W) := univ.filter fun p => E p.1 p.2

lemma card_opairs_le_cover (E : W → W → Prop) (C : Finset W)
    (hC : ∀ u v, E u v → u ∈ C ∨ v ∈ C) :
    (opairs E).card ≤ ∑ c ∈ C, ((univ.filter (E c)).card + (univ.filter fun u => E u c).card) := by
  have hsub : opairs E ⊆ C.biUnion fun c =>
      ({c} ×ˢ univ.filter (E c)) ∪ (univ.filter (fun u => E u c) ×ˢ {c}) := by
    intro p hp
    simp only [opairs, mem_filter, mem_univ, true_and] at hp
    rw [mem_biUnion]
    rcases hC _ _ hp with h | h
    · exact ⟨p.1, h, mem_union_left _ (by simp [hp])⟩
    · exact ⟨p.2, h, mem_union_right _ (by simp [hp])⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun c _ => ?_))
  refine (card_union_le _ _).trans ?_
  simp [card_product]

end Gen
end OMA.P2605

namespace OMA.P2605
open Finset Classical SimpleGraph OMA.S_arxiv_2605_04783_c2

noncomputable section Graph
variable {W : Type} [Fintype W] [DecidableEq W]

lemma card_opairs_adj (G : SimpleGraph W) [DecidableRel G.Adj] :
    (opairs G.Adj).card = 2 * #G.edgeFinset := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  unfold opairs
  rw [card_filter, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun u _ => ?_
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj u v <;> simp [h]

/-- Ordered triangles. -/
def otri (G : SimpleGraph W) : Finset (W × W × W) :=
  univ.filter fun x => G.Adj x.1 x.2.1 ∧ G.Adj x.2.1 x.2.2 ∧ G.Adj x.1 x.2.2

lemma card_otri (G : SimpleGraph W) : (otri G).card = 6 * #(G.cliqueFinset 3) := by
  rw [card_eq_sum_card_fiberwise (f := fun x : W × W × W => ({x.1, x.2.1, x.2.2} : Finset W))
    (t := G.cliqueFinset 3)]
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun s hs => ?_
    rw [mem_cliqueFinset_iff, is3Clique_iff] at hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hs
    have hab' : a ≠ b := hab.ne
    have hac' : a ≠ c := hac.ne
    have hbc' : b ≠ c := hbc.ne
    have : (otri G).filter (fun x : W × W × W => ({x.1, x.2.1, x.2.2} : Finset W) = {a, b, c}) =
        {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
      ext ⟨x, y, z⟩
      simp only [otri, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hxy, hyz, hxz⟩, he⟩
        have hx : x ∈ ({a, b, c} : Finset W) := he ▸ by simp
        have hy : y ∈ ({a, b, c} : Finset W) := he ▸ by simp
        have hz : z ∈ ({a, b, c} : Finset W) := he ▸ by simp
        simp only [mem_insert, mem_singleton] at hx hy hz
        have := hxy.ne; have := hyz.ne; have := hxz.ne
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          rcases hz with rfl | rfl | rfl <;> simp_all
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨⟨hab, hbc, hac⟩, rfl⟩
        · exact ⟨⟨hac, hbc.symm, hab⟩, by ext; simp; tauto⟩
        · exact ⟨⟨hab.symm, hac, hbc⟩, by ext; simp; tauto⟩
        · exact ⟨⟨hbc, hac.symm, hab.symm⟩, by ext; simp; tauto⟩
        · exact ⟨⟨hac.symm, hab, hbc.symm⟩, by ext; simp; tauto⟩
        · exact ⟨⟨hbc.symm, hab.symm, hac.symm⟩, by ext; simp; tauto⟩
    rw [this]
    simp [hab', hac', hbc', hab'.symm, hac'.symm, hbc'.symm]
  · intro x hx
    simp only [otri, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
    rw [mem_coe, mem_cliqueFinset_iff, is3Clique_iff]
    exact ⟨_, _, _, hx.1, hx.2.2, hx.2.1, rfl⟩

/-- A pair matching of `G` gives a matching in the sense of the statement. -/
lemma card_le_nu (G : SimpleGraph W) {M : Finset (W × W)} (hM : IsMatR G.Adj M) :
    M.card ≤ nu G := by
  have hinj : Set.InjOn (fun p : W × W => s(p.1, p.2)) M := by
    intro p hp p' hp' he
    by_contra hne
    have h := hM.2 p hp p' hp' hne
    have : p.1 ∈ s(p'.1, p'.2) := by simp only at he; rw [← he]; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 this with h1 | h1
    · exact h.1 h1
    · exact h.2.1 h1
  rw [← card_image_of_injOn hinj]
  unfold nu
  refine le_sup (f := Finset.card) (mem_filter.2 ⟨mem_univ _, ?_, ?_⟩)
  · intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    exact hM.1 p hp
  · intro e he e' he' hne v hv hv'
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    obtain ⟨p', hp', rfl⟩ := mem_image.1 he'
    have hpp : p ≠ p' := by rintro rfl; exact hne rfl
    have h := hM.2 p hp p' hp' hpp
    rcases Sym2.mem_iff.1 hv with rfl | rfl <;> rcases Sym2.mem_iff.1 hv' with h2 | h2 <;>
      simp_all

/-- Conversely, `ν(G) < k` as soon as every pair matching has fewer than `k` pairs. -/
lemma nu_lt_of (G : SimpleGraph W) {k : ℕ} (h : ∀ M, IsMatR G.Adj M → M.card < k)
    (hk : 1 ≤ k) : nu G ≤ k - 1 := by
  unfold nu
  refine Finset.sup_le fun M hM => ?_
  obtain ⟨hE, hD⟩ := (mem_filter.1 hM).2
  have hmk : ∀ e : Sym2 W, s((Quot.out e).1, (Quot.out e).2) = e := fun e => by
    exact Quot.out_eq e
  have hinj : Set.InjOn (fun e : Sym2 W => ((Quot.out e).1, (Quot.out e).2)) M := by
    intro e _ e' _ he
    simp only [Prod.mk.injEq] at he
    rw [← hmk e, ← hmk e', he.1, he.2]
  have hMat : IsMatR G.Adj (M.image fun e : Sym2 W => ((Quot.out e).1, (Quot.out e).2)) := by
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨e, he, rfl⟩ := mem_image.1 hp
      have := hE e he
      rw [← hmk e] at this
      exact this
    · intro p hp p' hp' hne
      obtain ⟨e, he, rfl⟩ := mem_image.1 hp
      obtain ⟨e', he', rfl⟩ := mem_image.1 hp'
      have hee : e ≠ e' := by rintro rfl; exact hne rfl
      have m1 : (Quot.out e).1 ∈ e := by
        have := Sym2.mem_mk_left (Quot.out e).1 (Quot.out e).2; rwa [hmk e] at this
      have m2 : (Quot.out e).2 ∈ e := by
        have := Sym2.mem_mk_right (Quot.out e).1 (Quot.out e).2; rwa [hmk e] at this
      have m1' : (Quot.out e').1 ∈ e' := by
        have := Sym2.mem_mk_left (Quot.out e').1 (Quot.out e').2; rwa [hmk e'] at this
      have m2' : (Quot.out e').2 ∈ e' := by
        have := Sym2.mem_mk_right (Quot.out e').1 (Quot.out e').2; rwa [hmk e'] at this
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq
      · exact hD e he e' he' hee _ m1 (heq ▸ m1')
      · exact hD e he e' he' hee _ m1 (heq ▸ m2')
      · exact hD e he e' he' hee _ m2 (heq ▸ m1')
      · exact hD e he e' he' hee _ m2 (heq ▸ m2')
  have := h _ hMat
  rw [card_image_of_injOn hinj] at this
  omega

end Graph
end OMA.P2605

namespace OMA.P2605
open Finset Classical SimpleGraph OMA.S_arxiv_2605_04783_c2

noncomputable section Transfer
variable {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

lemma Iso.matR_lt {J : SimpleGraph V} {J' : SimpleGraph V'} (φ : J ≃g J') {k : ℕ}
    (h : ∀ M, IsMatR J.Adj M → M.card < k) : ∀ M, IsMatR J'.Adj M → M.card < k := by
  intro M hM
  let g : V' × V' ↪ V × V := ⟨fun p => (φ.symm p.1, φ.symm p.2), fun p q hpq => by
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hpq
    exact Prod.ext hpq.1 hpq.2⟩
  have := h (M.map g) ⟨?_, ?_⟩
  · rwa [card_map] at this
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_map.1 hp
    exact (φ.symm.map_adj_iff).2 (hM.1 q hq)
  · intro p hp p' hp' hne
    obtain ⟨q, hq, rfl⟩ := mem_map.1 hp
    obtain ⟨q', hq', rfl⟩ := mem_map.1 hp'
    have hqq : q ≠ q' := by rintro rfl; exact hne rfl
    have := hM.2 q hq q' hq' hqq
    exact ⟨fun h => this.1 (φ.symm.injective h), fun h => this.2.1 (φ.symm.injective h),
      fun h => this.2.2.1 (φ.symm.injective h), fun h => this.2.2.2 (φ.symm.injective h)⟩

lemma Iso.degree_eq' {J : SimpleGraph V} {J' : SimpleGraph V'} [DecidableRel J.Adj]
    [DecidableRel J'.Adj] (φ : J ≃g J') (v : V) : J'.degree (φ v) = J.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have : J'.neighborFinset (φ v) = (J.neighborFinset v).map φ.toEquiv.toEmbedding := by
    ext w
    simp only [mem_neighborFinset, mem_map_equiv]
    conv_lhs => rw [← φ.apply_symm_apply w]
    exact φ.map_adj_iff
  rw [this, card_map]

lemma Iso.card_otri {J : SimpleGraph V} {J' : SimpleGraph V'} (φ : J ≃g J') :
    (otri J').card = (otri J).card := by
  refine card_bij (fun x _ => (φ.symm x.1, φ.symm x.2.1, φ.symm x.2.2)) ?_ ?_ ?_
  · intro x hx
    simp only [otri, mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨φ.symm.map_adj_iff.2 hx.1, φ.symm.map_adj_iff.2 hx.2.1, φ.symm.map_adj_iff.2 hx.2.2⟩
  · intro x _ y _ h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  · intro y hy
    refine ⟨(φ y.1, φ y.2.1, φ y.2.2), ?_, by simp⟩
    simp only [otri, mem_filter, mem_univ, true_and] at hy ⊢
    exact ⟨φ.map_adj_iff.2 hy.1, φ.map_adj_iff.2 hy.2.1, φ.map_adj_iff.2 hy.2.2⟩

lemma Iso.card_cliques {J : SimpleGraph V} {J' : SimpleGraph V'} (φ : J ≃g J') :
    #(J'.cliqueFinset 3) = #(J.cliqueFinset 3) := by
  have h1 := OMA.P2605.card_otri J
  have h2 := OMA.P2605.card_otri J'
  have := OMA.P2605.Iso.card_otri φ
  omega

end Transfer

noncomputable section FBound
variable {W : Type} [Fintype W] [DecidableEq W]

/-- A graph with fewer than `k` disjoint edges and degrees at most `k-1` has at most `f`
edges. -/
lemma edges_le_f {k f : ℕ} (hk : 1 ≤ k) (hf : IsF k f) (J : SimpleGraph W) [DecidableRel J.Adj]
    (hm : ∀ M, IsMatR J.Adj M → M.card < k) (hd : ∀ v, J.degree v ≤ k - 1) :
    #J.edgeFinset ≤ f := by
  let e := Fintype.equivFin W
  let φ : J ≃g J.map e.toEmbedding := SimpleGraph.Iso.map e J
  have hb : Bounded k (J.map e.toEmbedding) := by
    refine ⟨nu_lt_of _ (Iso.matR_lt φ hm) hk, fun i => ?_⟩
    have := Iso.degree_eq' φ (e.symm i)
    have h2 : φ (e.symm i) = i := e.apply_symm_apply i
    rw [h2] at this
    have h3 := hd (e.symm i)
    rw [← this] at h3
    convert h3 using 2
  have := hf.2 _ _ hb
  calc #J.edgeFinset = #(J.map e.toEmbedding).edgeFinset := SimpleGraph.Iso.card_edgeFinset_eq φ
    _ ≤ f := by convert this

lemma edges_le_of_bounded {k : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
    (hm : ∀ M, IsMatR J.Adj M → M.card < k) (hd : ∀ v, J.degree v ≤ k - 1) :
    2 * #J.edgeFinset ≤ 4 * (k - 1) * (k - 1) := by
  obtain ⟨C, hC, hcov⟩ := exists_cover J.Adj k hm
  rw [← card_opairs_adj]
  refine (card_opairs_le_cover _ C hcov).trans ?_
  have : ∀ c ∈ C, (univ.filter (J.Adj c)).card + (univ.filter fun u => J.Adj u c).card ≤
      2 * (k - 1) := by
    intro c _
    have h1 : (univ.filter (J.Adj c)).card = J.degree c := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    have h2 : (univ.filter fun u => J.Adj u c).card = J.degree c := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      congr 1; ext u; simp [adj_comm]
    have := hd c
    omega
  refine (sum_le_sum (g := fun _ => 2 * (k - 1)) fun c hc => ?_).trans ?_
  · have := this c hc
    convert this using 3 <;> congr
  · rw [sum_const, smul_eq_mul]
    nlinarith

end FBound

lemma exists_f {k : ℕ} (hk : 1 ≤ k) : ∃ f, IsF k f := by
  set S := {e : ℕ | ∃ m : ℕ, ∃ G : SimpleGraph (Fin m), Bounded k G ∧ #G.edgeFinset = e}
  have hbdd : BddAbove S := by
    refine ⟨2 * (k - 1) * (k - 1), ?_⟩
    rintro e ⟨m, G, hG, rfl⟩
    have := edges_le_of_bounded (k := k) G (fun M hM => by
      have := card_le_nu G hM; have := hG.1; omega) hG.2
    nlinarith
  have hne : S.Nonempty := ⟨0, 0, ⊥, ⟨by
    unfold nu
    refine Finset.sup_le fun M hM => ?_
    have : M = ∅ := by
      ext e; constructor
      · intro he; exact absurd ((mem_filter.1 hM).2.1 e he) (by simp)
      · simp
    simp [this], fun v => v.elim0⟩, by simp⟩
  refine ⟨sSup S, ?_, fun m G hG => le_csSup hbdd ⟨m, G, hG, rfl⟩⟩
  obtain ⟨m, G, hG, he⟩ := Nat.sSup_mem hne hbdd
  exact ⟨m, G, hG, he⟩

end OMA.P2605

namespace OMA.P2605
open Finset Classical SimpleGraph OMA.S_arxiv_2605_04783_c2

noncomputable section JoinCount

lemma card_opairs_sum {W : Type} [Fintype W] [DecidableEq W] (E : W → W → Prop) :
    (opairs E).card = ∑ u, ∑ v, if E u v then 1 else 0 := by
  unfold opairs
  rw [card_filter, ← univ_product_univ, sum_product]

lemma two_edges_sum {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) :
    2 * #G.edgeFinset = ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by
  rw [← card_opairs_adj, card_opairs_sum]

lemma otri_sum {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) :
    6 * #(G.cliqueFinset 3) = ∑ u, ∑ v, ∑ w, (if G.Adj u v then 1 else 0) *
      (if G.Adj v w then 1 else 0) * (if G.Adj u w then 1 else 0) := by
  rw [← card_otri]
  unfold otri
  rw [card_filter, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun u _ => ?_
  rw [← univ_product_univ, sum_product]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj v w <;> by_cases h3 : G.Adj u w <;>
    simp [h1, h2, h3]

variable {t x y a b : ℕ} {P : SimpleGraph (Fin a)} {Q : SimpleGraph (Fin b)}
  {R : Finset (Fin a × Fin b)}

lemma join_adj (u v : Fin t ⊕ (Fin x ⊕ Fin y)) :
    (joinGraph t x y P Q R).Adj u v ↔ joinRel t x y P Q R u v := by
  unfold joinGraph
  rw [SimpleGraph.fromRel_adj]
  rcases u with i | (i | i) <;> rcases v with j | (j | j)
  · simp only [joinRel, ne_eq, Sum.inl.injEq]
    constructor
    · rintro ⟨h, _⟩; exact h
    · intro h; exact ⟨h, Or.inl h⟩
  all_goals simp only [joinRel, ne_eq, reduceCtorEq, not_false_eq_true, true_and, Sum.inr.injEq,
    Sum.inl.injEq, or_self]
  all_goals
    constructor
    · rintro ⟨_, ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩⟩
      · exact ⟨hu, hv, h⟩
      · exact ⟨hv, hu, h.symm⟩
    · rintro ⟨hu, hv, h⟩
      refine ⟨fun hij => ?_, Or.inl ⟨hu, hv, h⟩⟩
      subst hij
      exact h.ne rfl


/-- The graph `H_{x+y}(P,Q,R)` inside the join. -/
def HG (t x y : ℕ) {a b : ℕ} (P : SimpleGraph (Fin a)) (Q : SimpleGraph (Fin b))
    (R : Finset (Fin a × Fin b)) : SimpleGraph (Fin x ⊕ Fin y) :=
  (joinGraph t x y P Q R).comap Sum.inr

lemma adj_ll (i j : Fin t) : (joinGraph t x y P Q R).Adj (.inl i) (.inl j) ↔ i ≠ j := by
  rw [join_adj]; rfl

lemma adj_lr (i : Fin t) (z : Fin x ⊕ Fin y) :
    (joinGraph t x y P Q R).Adj (.inl i) (.inr z) ↔ True := by
  rw [join_adj]; simp [joinRel]

lemma adj_rl (i : Fin t) (z : Fin x ⊕ Fin y) :
    (joinGraph t x y P Q R).Adj (.inr z) (.inl i) ↔ True := by
  rw [join_adj]; simp [joinRel]

lemma adj_rr (z z' : Fin x ⊕ Fin y) :
    (joinGraph t x y P Q R).Adj (.inr z) (.inr z') ↔ (HG t x y P Q R).Adj z z' := Iff.rfl

lemma sum_ne_one {n : ℕ} (i : Fin n) : (∑ j : Fin n, if i ≠ j then 1 else 0) = n - 1 := by
  rw [sum_boole]
  have : (univ.filter fun j : Fin n => i ≠ j) = univ.erase i := by
    ext j; simp [eq_comm]
  rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_id]

lemma lvl1_edges : 2 * #(joinGraph t x y P Q R).edgeFinset =
    t * (t - 1) + 2 * (t * (x + y)) + 2 * #(HG t x y P Q R).edgeFinset := by
  rw [two_edges_sum, two_edges_sum (HG t x y P Q R)]
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type (α₁ := Fin t), adj_ll, adj_lr, adj_rl, adj_rr, if_true,
    sum_ne_one, sum_const, card_univ, Fintype.card_fin, Fintype.card_sum, smul_eq_mul, mul_one]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    smul_eq_mul]
  ring

lemma sum_distinct3 (n : ℕ) : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
    ((if i ≠ j then 1 else 0) * if j ≠ l then 1 else 0) * if i ≠ l then 1 else 0) =
      n * (n - 1) * (n - 2) := by
  have inner : ∀ i j : Fin n, (∑ l : Fin n,
      ((if i ≠ j then 1 else 0) * if j ≠ l then 1 else 0) * if i ≠ l then 1 else 0) =
      (if i ≠ j then 1 else 0) * (n - 2) := by
    intro i j
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ne_eq, not_false_eq_true, if_true, one_mul]
      have : (∑ l : Fin n, (if ¬j = l then 1 else 0) * if ¬i = l then 1 else 0) =
          #((univ.erase i).erase j) := by
        have e2 : (univ.filter fun l : Fin n => ¬j = l ∧ ¬i = l) = (univ.erase i).erase j := by
          ext l; simp [eq_comm, and_comm]
        rw [← e2, card_filter]
        refine sum_congr rfl fun l _ => ?_
        by_cases h1 : j = l <;> by_cases h2 : i = l <;> simp [h1, h2]
      rw [this, card_erase_of_mem (by simp [Ne.symm hij]), card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin]
      omega
  simp only [inner, ← sum_mul, sum_ne_one, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

lemma lvl1_tri : 6 * #((joinGraph t x y P Q R).cliqueFinset 3) =
    t * (t - 1) * (t - 2) + 3 * (t * (t - 1) * (x + y)) +
      3 * (t * (2 * #(HG t x y P Q R).edgeFinset)) + 6 * #((HG t x y P Q R).cliqueFinset 3) := by
  rw [otri_sum, otri_sum (HG t x y P Q R), two_edges_sum (HG t x y P Q R)]
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type (α₁ := Fin t), adj_ll, adj_lr, adj_rl, adj_rr, if_true,
    mul_one, one_mul]
  simp only [sum_add_distrib, sum_distinct3, sum_ne_one, sum_const, card_univ, Fintype.card_fin,
    Fintype.card_sum, smul_eq_mul, ← mul_sum]
  ring

section Lvl2
variable {x' y' : ℕ}

lemma hAA (i j : Fin a) : (HG t (a + x') (b + y') P Q R).Adj (.inl (Fin.castAdd x' i))
    (.inl (Fin.castAdd x' j)) ↔ P.Adj i j := by
  rw [HG, comap_adj, join_adj]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨i.isLt, j.isLt, h⟩⟩

lemma hBB (i j : Fin b) : (HG t (a + x') (b + y') P Q R).Adj (.inr (Fin.castAdd y' i))
    (.inr (Fin.castAdd y' j)) ↔ Q.Adj i j := by
  rw [HG, comap_adj, join_adj]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨i.isLt, j.isLt, h⟩⟩

lemma hAB (i : Fin a) (k : Fin b) : (HG t (a + x') (b + y') P Q R).Adj (.inl (Fin.castAdd x' i))
    (.inr (Fin.castAdd y' k)) ↔ (i, k) ∈ R := by
  rw [HG, comap_adj, join_adj]
  exact ⟨fun h => h i.isLt k.isLt, fun h _ _ => h⟩

lemma hBA (i : Fin a) (k : Fin b) : (HG t (a + x') (b + y') P Q R).Adj (.inr (Fin.castAdd y' k))
    (.inl (Fin.castAdd x' i)) ↔ (i, k) ∈ R := by
  rw [HG, comap_adj, join_adj]
  exact ⟨fun h => h i.isLt k.isLt, fun h _ _ => h⟩

lemma hAX (i : Fin a) (m : Fin x') : (HG t (a + x') (b + y') P Q R).Adj (.inl (Fin.castAdd x' i))
    (.inl (Fin.natAdd a m)) ↔ False := by
  rw [HG, comap_adj, join_adj]
  simp only [joinRel, iff_false]
  rintro ⟨_, h, _⟩; simp at h

lemma hXA (i : Fin a) (m : Fin x') : (HG t (a + x') (b + y') P Q R).Adj (.inl (Fin.natAdd a m))
    (.inl (Fin.castAdd x' i)) ↔ False := by
  rw [HG, comap_adj, join_adj]
  simp only [joinRel, iff_false]
  rintro ⟨h, _⟩; simp at h

lemma hXX (m m' : Fin x') : (HG t (a + x') (b + y') P Q R).Adj (.inl (Fin.natAdd a m))
    (.inl (Fin.natAdd a m')) ↔ False := by
  rw [HG, comap_adj, join_adj]
  simp only [joinRel, iff_false]
  rintro ⟨h, _⟩; simp at h

lemma hBY (i : Fin b) (m : Fin y') : (HG t (a + x') (b + y') P Q R).Adj (.inr (Fin.castAdd y' i))
    (.inr (Fin.natAdd b m)) ↔ False := by
  rw [HG, comap_adj, join_adj]
  simp only [joinRel, iff_false]
  rintro ⟨_, h, _⟩; simp at h

lemma hYB (i : Fin b) (m : Fin y') : (HG t (a + x') (b + y') P Q R).Adj (.inr (Fin.natAdd b m))
    (.inr (Fin.castAdd y' i)) ↔ False := by
  rw [HG, comap_adj, join_adj]
  simp only [joinRel, iff_false]
  rintro ⟨h, _⟩; simp at h

lemma hYY (m m' : Fin y') : (HG t (a + x') (b + y') P Q R).Adj (.inr (Fin.natAdd b m))
    (.inr (Fin.natAdd b m')) ↔ False := by
  rw [HG, comap_adj, join_adj]
  simp only [joinRel, iff_false]
  rintro ⟨h, _⟩; simp at h

lemma hAY (i : Fin a) (m : Fin y') : (HG t (a + x') (b + y') P Q R).Adj (.inl (Fin.castAdd x' i))
    (.inr (Fin.natAdd b m)) ↔ True := by
  rw [HG, comap_adj, join_adj]
  simp only [joinRel, iff_true]
  intro _ h; simp at h

lemma hYA (i : Fin a) (m : Fin y') : (HG t (a + x') (b + y') P Q R).Adj (.inr (Fin.natAdd b m))
    (.inl (Fin.castAdd x' i)) ↔ True := by
  rw [HG, comap_adj, join_adj]
  simp only [joinRel, iff_true]
  intro _ h; simp at h

lemma hXB (m : Fin x') (k : Fin b) : (HG t (a + x') (b + y') P Q R).Adj (.inl (Fin.natAdd a m))
    (.inr (Fin.castAdd y' k)) ↔ True := by
  rw [HG, comap_adj, join_adj]
  simp only [joinRel, iff_true]
  intro h; simp at h

lemma hBX (m : Fin x') (k : Fin b) : (HG t (a + x') (b + y') P Q R).Adj (.inr (Fin.castAdd y' k))
    (.inl (Fin.natAdd a m)) ↔ True := by
  rw [HG, comap_adj, join_adj]
  simp only [joinRel, iff_true]
  intro h; simp at h

lemma hXY (m : Fin x') (l : Fin y') : (HG t (a + x') (b + y') P Q R).Adj (.inl (Fin.natAdd a m))
    (.inr (Fin.natAdd b l)) ↔ True := by
  rw [HG, comap_adj, join_adj]
  simp only [joinRel, iff_true]
  intro h; simp at h

lemma hYX (m : Fin x') (l : Fin y') : (HG t (a + x') (b + y') P Q R).Adj (.inr (Fin.natAdd b l))
    (.inl (Fin.natAdd a m)) ↔ True := by
  rw [HG, comap_adj, join_adj]
  simp only [joinRel, iff_true]
  intro h; simp at h

lemma sumR : (∑ i : Fin a, ∑ k : Fin b, if (i, k) ∈ R then 1 else 0) = #R := by
  have : (∑ i : Fin a, ∑ k : Fin b, if (i, k) ∈ R then 1 else 0) =
      ∑ p : Fin a × Fin b, if p ∈ R then 1 else 0 := by
    rw [← univ_product_univ, sum_product]
  rw [this, sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]

lemma sumR' : (∑ k : Fin b, ∑ i : Fin a, if (i, k) ∈ R then 1 else 0) = #R := by
  rw [sum_comm, sumR]

lemma lvl2_edges : 2 * #(HG t (a + x') (b + y') P Q R).edgeFinset =
    2 * #P.edgeFinset + 2 * #Q.edgeFinset + 2 * #R + 2 * (a * y') + 2 * (x' * b) +
      2 * (x' * y') := by
  rw [two_edges_sum, two_edges_sum P, two_edges_sum Q]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_add, hAA, hBB, hAB, hBA, hAX, hXA, hXX, hBY, hYB,
    hYY, hAY, hYA, hXB, hBX, hXY, hYX, if_true, if_false, sum_const_zero, add_zero, zero_add,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  simp only [sum_add_distrib, sumR, sumR', sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

lemma sumRR (i j : Fin a) : (∑ k : Fin b, (if (i, k) ∈ R then 1 else 0) *
    if (j, k) ∈ R then 1 else 0) = #(NA R i ∩ NA R j) := by
  unfold NA
  rw [← filter_and, card_filter]
  refine sum_congr rfl fun k _ => ?_
  by_cases h1 : (i, k) ∈ R <;> by_cases h2 : (j, k) ∈ R <;> simp [h1, h2]

lemma sumRR' (k l : Fin b) : (∑ i : Fin a, (if (i, k) ∈ R then 1 else 0) *
    if (i, l) ∈ R then 1 else 0) = #(NB R k ∩ NB R l) := by
  unfold NB
  rw [← filter_and, card_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h1 : (i, k) ∈ R <;> by_cases h2 : (i, l) ∈ R <;> simp [h1, h2]

/-- Ordered `P`-edges weighted by common `R`-neighbours. -/
def cP (P : SimpleGraph (Fin a)) (R : Finset (Fin a × Fin b)) : ℕ :=
  ∑ i, ∑ j, (if P.Adj i j then 1 else 0) * #(NA R i ∩ NA R j)

/-- Ordered `Q`-edges weighted by common `R`-neighbours. -/
def cQ (Q : SimpleGraph (Fin b)) (R : Finset (Fin a × Fin b)) : ℕ :=
  ∑ k, ∑ l, (if Q.Adj k l then 1 else 0) * #(NB R k ∩ NB R l)

lemma L_PRR : (∑ i : Fin a, ∑ j : Fin a, ∑ k : Fin b, ((if P.Adj i j then 1 else 0) *
    if (j, k) ∈ R then 1 else 0) * if (i, k) ∈ R then 1 else 0) = cP P R := by
  unfold cP
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← sumRR, mul_sum]
  exact sum_congr rfl fun k _ => by ring

lemma L_RRP : (∑ i : Fin a, ∑ k : Fin b, ∑ j : Fin a, ((if (i, k) ∈ R then 1 else 0) *
    if (j, k) ∈ R then 1 else 0) * if P.Adj i j then 1 else 0) = cP P R := by
  rw [← L_PRR]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

lemma L_RPR : (∑ k : Fin b, ∑ i : Fin a, ∑ j : Fin a, ((if (i, k) ∈ R then 1 else 0) *
    if P.Adj i j then 1 else 0) * if (j, k) ∈ R then 1 else 0) = cP P R := by
  rw [← L_RRP, sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

lemma L_QRR : (∑ k : Fin b, ∑ l : Fin b, ∑ i : Fin a, ((if Q.Adj k l then 1 else 0) *
    if (i, l) ∈ R then 1 else 0) * if (i, k) ∈ R then 1 else 0) = cQ Q R := by
  unfold cQ
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [← sumRR', mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma L_RRQ : (∑ k : Fin b, ∑ i : Fin a, ∑ l : Fin b, ((if (i, k) ∈ R then 1 else 0) *
    if (i, l) ∈ R then 1 else 0) * if Q.Adj k l then 1 else 0) = cQ Q R := by
  rw [← L_QRR]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring

lemma L_RQR : (∑ i : Fin a, ∑ k : Fin b, ∑ l : Fin b, ((if (i, k) ∈ R then 1 else 0) *
    if Q.Adj k l then 1 else 0) * if (i, l) ∈ R then 1 else 0) = cQ Q R := by
  rw [← L_RRQ, sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring

lemma sym_pairs {n : ℕ} (f : Fin n → Fin n → ℕ) (hf : ∀ i j, f i j = f j i)
    (h0 : ∀ i, f i i = 0) : (∑ i, ∑ j, f i j) = 2 * ∑ i, ∑ j, if i < j then f i j else 0 := by
  have split : ∀ i j, f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.2 h.le]
    · simp [h0]
    · simp [h, not_lt.2 h.le]
  have h2 : (∑ i, ∑ j, if j < i then f i j else 0) = ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hf]
  rw [two_mul]
  conv_lhs => rw [show (∑ i, ∑ j, f i j) = ∑ i, ∑ j, ((if i < j then f i j else 0) +
    (if j < i then f i j else 0)) from sum_congr rfl fun i _ => sum_congr rfl fun j _ => split i j]
  simp only [sum_add_distrib]
  rw [h2]

lemma cP_eq : cP P R = 2 * ∑ u : Fin a, ∑ u' : Fin a,
    if P.Adj u u' ∧ u < u' then #(NA R u ∩ NA R u') else 0 := by
  unfold cP
  rw [sym_pairs]
  · congr 1
    refine sum_congr rfl fun u _ => sum_congr rfl fun u' _ => ?_
    by_cases h1 : P.Adj u u' <;> by_cases h2 : u < u' <;> simp [h1, h2]
  · intro i j
    rw [inter_comm]
    by_cases h : P.Adj i j
    · simp [h, h.symm]
    · have h' : ¬P.Adj j i := fun h' => h h'.symm
      simp [h, h']
  · intro i; simp

lemma cQ_eq : cQ Q R = 2 * ∑ v : Fin b, ∑ v' : Fin b,
    if Q.Adj v v' ∧ v < v' then #(NB R v ∩ NB R v') else 0 := by
  unfold cQ
  rw [sym_pairs]
  · congr 1
    refine sum_congr rfl fun u _ => sum_congr rfl fun u' _ => ?_
    by_cases h1 : Q.Adj u u' <;> by_cases h2 : u < u' <;> simp [h1, h2]
  · intro i j
    rw [inter_comm]
    by_cases h : Q.Adj i j
    · simp [h, h.symm]
    · have h' : ¬Q.Adj j i := fun h' => h h'.symm
      simp [h, h']
  · intro i; simp

lemma lvl2_tri : 6 * #((HG t (a + x') (b + y') P Q R).cliqueFinset 3) =
    6 * #(P.cliqueFinset 3) + 6 * #(Q.cliqueFinset 3) + 3 * cP P R + 3 * cQ Q R +
      3 * (y' * (2 * #P.edgeFinset)) + 3 * (x' * (2 * #Q.edgeFinset)) := by
  rw [otri_sum, otri_sum P, otri_sum Q, two_edges_sum P, two_edges_sum Q]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_add, hAA, hBB, hAB, hBA, hAX, hXA, hXX, hBY, hYB,
    hYY, hAY, hYA, hXB, hBX, hXY, hYX, if_true, if_false, mul_zero, zero_mul, sum_const_zero,
    add_zero, zero_add, mul_one, one_mul]
  simp only [sum_add_distrib, L_PRR, L_RRP, L_RPR, L_QRR, L_RRQ, L_RQR, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, ← mul_sum]
  ring

end Lvl2

lemma choose2 (t : ℕ) : 2 * t.choose 2 = t * (t - 1) := by
  have := Nat.descFactorial_eq_factorial_mul_choose t 2
  simp [Nat.descFactorial, Nat.factorial] at this
  linarith

lemma choose3 (t : ℕ) : 6 * t.choose 3 = t * (t - 1) * (t - 2) := by
  have := Nat.descFactorial_eq_factorial_mul_choose t 3
  simp [Nat.descFactorial, Nat.factorial] at this
  linarith

lemma join_edges (t x y : ℕ) {a b : ℕ} (P : SimpleGraph (Fin a)) (Q : SimpleGraph (Fin b))
    (R : Finset (Fin a × Fin b)) (ha : a ≤ x) (hb : b ≤ y) :
    #(joinGraph t x y P Q R).edgeFinset = t.choose 2 + t * (x + y) + (x * y - a * b + #R) +
      #P.edgeFinset + #Q.edgeFinset := by
  obtain ⟨x', rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y', rfl⟩ := Nat.exists_eq_add_of_le hb
  have h1 := lvl1_edges (t := t) (x := a + x') (y := b + y') (P := P) (Q := Q) (R := R)
  have h2 := lvl2_edges (t := t) (x' := x') (y' := y') (P := P) (Q := Q) (R := R)
  have h3 := choose2 t
  have h4 : (a + x') * (b + y') - a * b = a * y' + x' * b + x' * y' := by
    rw [show (a + x') * (b + y') = a * b + (a * y' + x' * b + x' * y') by ring,
      Nat.add_sub_cancel_left]
  rw [h4]
  linarith

lemma join_tri (t x y : ℕ) {a b : ℕ} (P : SimpleGraph (Fin a)) (Q : SimpleGraph (Fin b))
    (R : Finset (Fin a × Fin b)) (ha : a ≤ x) (hb : b ≤ y) :
    #((joinGraph t x y P Q R).cliqueFinset 3) = t.choose 3 + (x + y) * t.choose 2 +
      t * ((x * y - a * b + #R) + #P.edgeFinset + #Q.edgeFinset) +
      (#P.edgeFinset * (y - b) + #Q.edgeFinset * (x - a) + #(P.cliqueFinset 3) +
        #(Q.cliqueFinset 3) + tau P Q R) := by
  obtain ⟨x', rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y', rfl⟩ := Nat.exists_eq_add_of_le hb
  have h1 := lvl1_tri (t := t) (x := a + x') (y := b + y') (P := P) (Q := Q) (R := R)
  have h1' := lvl2_edges (t := t) (x' := x') (y' := y') (P := P) (Q := Q) (R := R)
  have h2 := lvl2_tri (t := t) (x' := x') (y' := y') (P := P) (Q := Q) (R := R)
  have h3 := choose2 t
  have h3' := choose3 t
  have h4 : (a + x') * (b + y') - a * b = a * y' + x' * b + x' * y' := by
    rw [show (a + x') * (b + y') = a * b + (a * y' + x' * b + x' * y') by ring,
      Nat.add_sub_cancel_left]
  have h5 : tau P Q R * 2 = cP P R + cQ Q R := by
    rw [cP_eq, cQ_eq, tau]; ring
  rw [h4, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  nlinarith

end JoinCount
end OMA.P2605

namespace OMA.P2605
open Finset Classical SimpleGraph OMA.S_arxiv_2605_04783_c2

noncomputable section

section MatTools
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Pull a matching back along an injective map whose range contains its ends. -/
lemma matR_pullback (ι : α → β) (hι : Function.Injective ι) {E : β → β → Prop}
    {E' : α → α → Prop} (M : Finset (β × β)) (hM : IsMatR E M)
    (hrange : ∀ p ∈ M, (∃ a, ι a = p.1) ∧ ∃ a, ι a = p.2)
    (hE : ∀ a a', (ι a, ι a') ∈ M → E' a a') :
    ∃ M' : Finset (α × α), IsMatR E' M' ∧ M'.card = M.card := by
  set M' := (univ : Finset (α × α)).filter fun q => (ι q.1, ι q.2) ∈ M with hM'
  have hinj : Set.InjOn (fun q : α × α => (ι q.1, ι q.2)) M' := by
    intro q _ q' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hι h.1) (hι h.2)
  have himg : M'.image (fun q : α × α => (ι q.1, ι q.2)) = M := by
    ext p
    simp only [mem_image, hM', mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact hq
    · intro hp
      obtain ⟨⟨a, ha⟩, ⟨a', ha'⟩⟩ := hrange p hp
      refine ⟨(a, a'), ?_, ?_⟩
      · simp only; rw [ha, ha']; exact hp
      · simp only; rw [ha, ha']
  refine ⟨M', ⟨?_, ?_⟩, ?_⟩
  · intro q hq
    exact hE _ _ (mem_filter.1 hq).2
  · intro q hq q' hq' hne
    have h1 := (mem_filter.1 hq).2
    have h2 := (mem_filter.1 hq').2
    have hne' : (ι q.1, ι q.2) ≠ (ι q'.1, ι q'.2) := fun h => hne (hinj hq hq' h)
    obtain ⟨d1, d2, d3, d4⟩ := hM.2 _ h1 _ h2 hne'
    exact ⟨fun h => d1 (by simp [h]), fun h => d2 (by simp [h]), fun h => d3 (by simp [h]),
      fun h => d4 (by simp [h])⟩
  · rw [← himg, card_image_of_injOn hinj]

/-- Push a matching forward along an injective map. -/
lemma matR_map (ι : α → β) (hι : Function.Injective ι) {E : α → α → Prop}
    {E' : β → β → Prop} (M : Finset (α × α)) (hM : IsMatR E M)
    (hE : ∀ p ∈ M, E' (ι p.1) (ι p.2)) :
    IsMatR E' (M.image fun p => (ι p.1, ι p.2)) ∧
      (M.image fun p => (ι p.1, ι p.2)).card = M.card := by
  have hinj : Set.InjOn (fun q : α × α => (ι q.1, ι q.2)) M := by
    intro q _ q' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hι h.1) (hι h.2)
  refine ⟨⟨?_, ?_⟩, card_image_of_injOn hinj⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    exact hE q hq
  · intro p hp p' hp' hne
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    obtain ⟨q', hq', rfl⟩ := mem_image.1 hp'
    have hqq : q ≠ q' := by rintro rfl; exact hne rfl
    obtain ⟨d1, d2, d3, d4⟩ := hM.2 q hq q' hq' hqq
    exact ⟨hι.ne d1, hι.ne d2, hι.ne d3, hι.ne d4⟩

/-- A pair matching attaining `nu`. -/
lemma exists_pairs_of_nu (J : SimpleGraph α) :
    ∃ M : Finset (α × α), IsMatR J.Adj M ∧ M.card = nu J := by
  obtain ⟨M0, hM0, heq⟩ := Finset.exists_mem_eq_sup
    ((univ : Finset (Finset (Sym2 α))).filter (IsMatchingSet J)) ⟨∅, by
      simp [IsMatchingSet]⟩ Finset.card
  obtain ⟨hE, hD⟩ := (mem_filter.1 hM0).2
  have hmk : ∀ e : Sym2 α, s((Quot.out e).1, (Quot.out e).2) = e := fun e => by
    exact Quot.out_eq e
  have hinj : Set.InjOn (fun e : Sym2 α => ((Quot.out e).1, (Quot.out e).2)) M0 := by
    intro e _ e' _ he
    simp only [Prod.mk.injEq] at he
    rw [← hmk e, ← hmk e', he.1, he.2]
  refine ⟨M0.image fun e : Sym2 α => ((Quot.out e).1, (Quot.out e).2), ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨e, he, rfl⟩ := mem_image.1 hp
    have := hE e he
    rw [← hmk e] at this
    exact this
  · intro p hp p' hp' hne
    obtain ⟨e, he, rfl⟩ := mem_image.1 hp
    obtain ⟨e', he', rfl⟩ := mem_image.1 hp'
    have hee : e ≠ e' := by rintro rfl; exact hne rfl
    have m1 : (Quot.out e).1 ∈ e := by
      have := Sym2.mem_mk_left (Quot.out e).1 (Quot.out e).2; rwa [hmk e] at this
    have m2 : (Quot.out e).2 ∈ e := by
      have := Sym2.mem_mk_right (Quot.out e).1 (Quot.out e).2; rwa [hmk e] at this
    have m1' : (Quot.out e').1 ∈ e' := by
      have := Sym2.mem_mk_left (Quot.out e').1 (Quot.out e').2; rwa [hmk e'] at this
    have m2' : (Quot.out e').2 ∈ e' := by
      have := Sym2.mem_mk_right (Quot.out e').1 (Quot.out e').2; rwa [hmk e'] at this
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq
    · exact hD e he e' he' hee _ m1 (heq ▸ m1')
    · exact hD e he e' he' hee _ m1 (heq ▸ m2')
    · exact hD e he e' he' hee _ m2 (heq ▸ m1')
    · exact hD e he e' he' hee _ m2 (heq ▸ m2')
  · rw [card_image_of_injOn hinj, ← heq]; rfl

end MatTools

section Friend
variable {W : Type} [Fintype W] [DecidableEq W]

lemma friendship_adj_none {k : ℕ} (p : Fin k × Bool) : (friendship k).Adj none (some p) := by
  simp [friendship]

lemma friendship_adj_pair {k : ℕ} (i : Fin k) :
    (friendship k).Adj (some (i, false)) (some (i, true)) := by
  simp [friendship]

lemma not_copy_of_lf (G : SimpleGraph W) {k : ℕ} (h : LF G k) : (friendship k).Free G := by
  rintro ⟨c⟩
  have hadj : ∀ u v, (friendship k).Adj u v → G.Adj (c u) (c v) :=
    fun u v huv => c.toHom.map_adj huv
  have hci : Function.Injective c := c.injective
  let g : Fin k → W × W := fun i => (c (some (i, false)), c (some (i, true)))
  have hg : Function.Injective g := by
    intro i j hij
    have h1 := hci (congrArg Prod.fst hij)
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at h1
    exact h1
  have hM : IsMatR (fun a b => G.Adj (c none) a ∧ G.Adj (c none) b ∧ G.Adj a b)
      (univ.image g) := by
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨i, _, rfl⟩ := mem_image.1 hp
      exact ⟨hadj _ _ (friendship_adj_none _), hadj _ _ (friendship_adj_none _),
        hadj _ _ (friendship_adj_pair i)⟩
    · intro p hp p' hp' hne
      obtain ⟨i, _, rfl⟩ := mem_image.1 hp
      obtain ⟨j, _, rfl⟩ := mem_image.1 hp'
      have hij : i ≠ j := by rintro rfl; exact hne rfl
      refine ⟨hci.ne ?_, hci.ne ?_, hci.ne ?_, hci.ne ?_⟩ <;> simp [hij]
  have := h (c none) _ hM
  rw [card_image_of_injective _ hg, card_univ, Fintype.card_fin] at this
  exact lt_irrefl _ this

lemma lf_of_not_copy (G : SimpleGraph W) {k : ℕ} (h : (friendship k).Free G) : LF G k := by
  intro v M hM
  by_contra hk
  push Not at hk
  let e : Fin k → W × W := fun i => (M.equivFin.symm (Fin.castLE hk i)).1
  have heM : ∀ i, e i ∈ M := fun i => (M.equivFin.symm (Fin.castLE hk i)).2
  have he : Function.Injective e := by
    intro i j hij
    have := Subtype.ext hij
    have := M.equivFin.symm.injective this
    exact Fin.castLE_injective hk this
  let φ : Option (Fin k × Bool) → W := fun o =>
    match o with
    | none => v
    | some (i, false) => (e i).1
    | some (i, true) => (e i).2
  have hadjv : ∀ p : Fin k × Bool, G.Adj v (φ (some p)) := by
    rintro ⟨i, (_ | _)⟩
    · exact (hM.1 _ (heM i)).1
    · exact (hM.1 _ (heM i)).2.1
  have hhom : ∀ u w, (friendship k).Adj u w → G.Adj (φ u) (φ w) := by
    have key : ∀ u w, (u = none ∧ w ≠ none) ∨ (∃ i : Fin k, u = some (i, false) ∧
        w = some (i, true)) → G.Adj (φ u) (φ w) := by
      rintro u w (⟨rfl, hw⟩ | ⟨i, rfl, rfl⟩)
      · obtain ⟨p, rfl⟩ := Option.ne_none_iff_exists'.1 hw
        exact hadjv p
      · exact (hM.1 _ (heM i)).2.2
    intro u w huw
    rcases (fromRel_adj _ u w).1 huw with ⟨_, h1 | h1⟩
    · exact key u w h1
    · exact (key w u h1).symm
  have hφ : Function.Injective φ := by
    have hne1 : ∀ p : Fin k × Bool, φ (some p) ≠ v := fun p => (hadjv p).ne.symm
    have hpair : ∀ i, (e i).1 ≠ (e i).2 := fun i => (hM.1 _ (heM i)).2.2.ne
    rintro (_ | ⟨i, bi⟩) (_ | ⟨j, bj⟩) hij
    · rfl
    · exact absurd hij.symm (hne1 _)
    · exact absurd hij (hne1 _)
    · by_cases hij' : i = j
      · subst hij'
        cases bi <;> cases bj
        · rfl
        · exact absurd hij (hpair i)
        · exact absurd hij.symm (hpair i)
        · rfl
      · have hd := hM.2 _ (heM i) _ (heM j) (he.ne hij')
        obtain ⟨d1, d2, d3, d4⟩ := hd
        cases bi <;> cases bj
        · exact absurd hij d1
        · exact absurd hij d2
        · exact absurd hij d3
        · exact absurd hij d4
  exact h ⟨⟨⟨φ, fun {u w} huw => hhom u w huw⟩, hφ⟩⟩

end Friend

section JoinAdj
variable {t x y a b : ℕ} {P : SimpleGraph (Fin a)} {Q : SimpleGraph (Fin b)}
  {R : Finset (Fin a × Fin b)}

lemma join_adj_ll (u u' : Fin x) :
    (joinGraph t x y P Q R).Adj (.inr (.inl u)) (.inr (.inl u')) ↔
      ∃ hu : u.val < a, ∃ hu' : u'.val < a, P.Adj ⟨u, hu⟩ ⟨u', hu'⟩ := by
  simp only [joinGraph, fromRel_adj, joinRel]
  constructor
  · rintro ⟨_, h | ⟨hu, hu', h⟩⟩
    · exact h
    · exact ⟨hu', hu, h.symm⟩
  · rintro ⟨hu, hu', h⟩
    refine ⟨?_, Or.inl ⟨hu, hu', h⟩⟩
    intro he
    simp only [Sum.inr.injEq, Sum.inl.injEq] at he
    subst he
    exact h.ne rfl

lemma join_adj_rr (w w' : Fin y) :
    (joinGraph t x y P Q R).Adj (.inr (.inr w)) (.inr (.inr w')) ↔
      ∃ hw : w.val < b, ∃ hw' : w'.val < b, Q.Adj ⟨w, hw⟩ ⟨w', hw'⟩ := by
  simp only [joinGraph, fromRel_adj, joinRel]
  constructor
  · rintro ⟨_, h | ⟨hu, hu', h⟩⟩
    · exact h
    · exact ⟨hu', hu, h.symm⟩
  · rintro ⟨hu, hu', h⟩
    refine ⟨?_, Or.inl ⟨hu, hu', h⟩⟩
    intro he
    simp only [Sum.inr.injEq] at he
    subst he
    exact h.ne rfl

lemma join_adj_lr (u : Fin x) (w : Fin y) :
    (joinGraph t x y P Q R).Adj (.inr (.inl u)) (.inr (.inr w)) ↔
      ∀ hu : u.val < a, ∀ hw : w.val < b, ((⟨u, hu⟩ : Fin a), (⟨w, hw⟩ : Fin b)) ∈ R := by
  simp only [joinGraph, fromRel_adj, joinRel]
  constructor
  · rintro ⟨_, h | h⟩ <;> exact h
  · intro h
    exact ⟨by simp, Or.inl h⟩

lemma join_adj_rl (u : Fin x) (w : Fin y) :
    (joinGraph t x y P Q R).Adj (.inr (.inr w)) (.inr (.inl u)) ↔
      ∀ hu : u.val < a, ∀ hw : w.val < b, ((⟨u, hu⟩ : Fin a), (⟨w, hw⟩ : Fin b)) ∈ R := by
  rw [adj_comm]; exact join_adj_lr u w

end JoinAdj

lemma sum_of_isLeft {α β : Type} (z : α ⊕ β) (h : z.isLeft) : ∃ u, z = Sum.inl u := by
  cases z with
  | inl u => exact ⟨u, rfl⟩
  | inr _ => simp at h

lemma sum_of_not_isLeft {α β : Type} (z : α ⊕ β) (h : ¬ z.isLeft) : ∃ w, z = Sum.inr w := by
  cases z with
  | inl _ => simp at h
  | inr w => exact ⟨w, rfl⟩

lemma sum_of_isRight {α β : Type} (z : α ⊕ β) (h : z.isRight) : ∃ w, z = Sum.inr w := by
  cases z with
  | inl _ => simp at h
  | inr w => exact ⟨w, rfl⟩

lemma sum_of_not_isRight {α β : Type} (z : α ⊕ β) (h : ¬ z.isRight) : ∃ u, z = Sum.inl u := by
  cases z with
  | inl u => exact ⟨u, rfl⟩
  | inr _ => simp at h

section JoinLF
variable {t x y a b : ℕ} {P : SimpleGraph (Fin a)} {Q : SimpleGraph (Fin b)}
  {R : Finset (Fin a × Fin b)}

/-- Two pairs of a matching that share a chosen end are equal. -/
lemma matR_inj_choice {α : Type} {E : α → α → Prop} {M : Finset (α × α)} (hM : IsMatR E M)
    (g : α × α → α) (hg : ∀ p, g p = p.1 ∨ g p = p.2) : Set.InjOn g M := by
  intro p hp p' hp' hgg
  by_contra hne
  obtain ⟨d1, d2, d3, d4⟩ := hM.2 p hp p' hp' hne
  rcases hg p with h1 | h1 <;> rcases hg p' with h2 | h2 <;> rw [h1, h2] at hgg
  · exact d1 hgg
  · exact d2 hgg
  · exact d3 hgg
  · exact d4 hgg

lemma join_lf_X {k f : ℕ} (hk : 1 ≤ k) (hR : Admissible k f P Q R) (ha : a ≤ x) (hb : b ≤ y)
    (u : Fin x) (M : Finset ((Fin x ⊕ Fin y) × (Fin x ⊕ Fin y)))
    (hM : IsMatR (fun p q => (joinGraph t x y P Q R).Adj (.inr (.inl u)) (.inr p) ∧
      (joinGraph t x y P Q R).Adj (.inr (.inl u)) (.inr q) ∧
      (joinGraph t x y P Q R).Adj (.inr p) (.inr q)) M) : M.card < k := by
  obtain ⟨_, hQ, hA1, _⟩ := hR
  obtain ⟨_, ⟨hnuQ, _⟩, _⟩ := hQ
  by_cases hu : u.val < a
  · set u0 : Fin a := ⟨u, hu⟩
    set M1 := M.filter fun p => p.1.isLeft ∨ p.2.isLeft
    set M2 := M.filter fun p => ¬ (p.1.isLeft ∨ p.2.isLeft)
    have hsplit : M1.card + M2.card = M.card := card_filter_add_card_filter_not _
    have h1 : M1.card ≤ P.degree u0 := by
      let g : (Fin x ⊕ Fin y) × (Fin x ⊕ Fin y) → Fin x ⊕ Fin y :=
        fun p => if p.1.isLeft then p.1 else p.2
      have key : ∀ z : Fin x ⊕ Fin y, z.isLeft →
          (joinGraph t x y P Q R).Adj (.inr (.inl u)) (.inr z) →
          z ∈ (P.neighborFinset u0).image (fun w => (Sum.inl (Fin.castLE ha w) : Fin x ⊕ Fin y)) := by
        intro z hz hadj
        obtain ⟨u', rfl⟩ := sum_of_isLeft z hz
        obtain ⟨_, hu', hP⟩ := (join_adj_ll u u').1 hadj
        refine mem_image.2 ⟨⟨u', hu'⟩, ?_, ?_⟩
        · rw [mem_neighborFinset]; exact hP
        · rfl
      have hmaps : ∀ p ∈ M1, g p ∈ (P.neighborFinset u0).image
          (fun w => (Sum.inl (Fin.castLE ha w) : Fin x ⊕ Fin y)) := by
        intro p hp
        obtain ⟨hpM, hl⟩ := mem_filter.1 hp
        obtain ⟨hv1, hv2, _⟩ := hM.1 p hpM
        simp only [g]
        split_ifs with h
        · exact key _ h hv1
        · exact key _ (by simpa [h] using hl) hv2
      have hinj : Set.InjOn g M1 := matR_inj_choice (hM.subset (filter_subset _ _)) g
        (fun p => by simp only [g]; split_ifs <;> simp)
      calc M1.card = (M1.image g).card := (card_image_of_injOn hinj).symm
        _ ≤ ((P.neighborFinset u0).image
            (fun w => (Sum.inl (Fin.castLE ha w) : Fin x ⊕ Fin y))).card :=
          card_le_card (fun z hz => by
            obtain ⟨p, hp, rfl⟩ := mem_image.1 hz; exact hmaps p hp)
        _ ≤ (P.neighborFinset u0).card := card_image_le
        _ = P.degree u0 := card_neighborFinset_eq_degree _ _
    have h2 : M2.card ≤ nu (Q.induce (NA R u0 : Set (Fin b))) := by
      have hM2 := hM.subset (filter_subset (fun p : (Fin x ⊕ Fin y) × (Fin x ⊕ Fin y) =>
        ¬ (p.1.isLeft ∨ p.2.isLeft)) M)
      let ι : ↥(NA R u0 : Set (Fin b)) → Fin x ⊕ Fin y := fun s => Sum.inr (Fin.castLE hb s.val)
      have hι : Function.Injective ι := by
        intro s s' h
        simp only [ι, Sum.inr.injEq] at h
        exact Subtype.ext (Fin.castLE_injective hb h)
      have hside : ∀ p ∈ M2, ∃ w w' : Fin y, p = (Sum.inr w, Sum.inr w') := by
        intro p hp
        obtain ⟨_, hl⟩ := mem_filter.1 hp
        push Not at hl
        obtain ⟨w, hw⟩ := sum_of_not_isLeft p.1 (by simp [hl.1])
        obtain ⟨w', hw'⟩ := sum_of_not_isLeft p.2 (by simp [hl.2])
        exact ⟨w, w', Prod.ext hw hw'⟩
      have hrange : ∀ p ∈ M2, (∃ s, ι s = p.1) ∧ ∃ s, ι s = p.2 := by
        intro p hp
        obtain ⟨w, w', rfl⟩ := hside p hp
        obtain ⟨hv1, hv2, hww⟩ := hM2.1 _ hp
        obtain ⟨hw, hw', _⟩ := (join_adj_rr w w').1 hww
        have m1 := (join_adj_lr u w).1 hv1 hu hw
        have m2 := (join_adj_lr u w').1 hv2 hu hw'
        refine ⟨⟨⟨⟨w, hw⟩, ?_⟩, rfl⟩, ⟨⟨⟨w', hw'⟩, ?_⟩, rfl⟩⟩
        · simp only [NA, coe_filter, mem_univ, true_and]; exact m1
        · simp only [NA, coe_filter, mem_univ, true_and]; exact m2
      have hE : ∀ s s', (ι s, ι s') ∈ M2 → (Q.induce (NA R u0 : Set (Fin b))).Adj s s' := by
        intro s s' hss
        obtain ⟨_, _, hq⟩ := hM2.1 _ hss
        obtain ⟨_, _, hq'⟩ := (join_adj_rr _ _).1 hq
        exact hq'
      obtain ⟨M', hM', hcard⟩ := matR_pullback ι hι M2 hM2 hrange hE
      rw [← hcard]
      exact card_le_nu _ hM'
    have := hA1 u0
    omega
  · let ι : Fin b → Fin x ⊕ Fin y := fun w => Sum.inr (Fin.castLE hb w)
    have hι : Function.Injective ι := by
      intro s s' h
      simp only [ι, Sum.inr.injEq] at h
      exact Fin.castLE_injective hb h
    have hnb : ∀ z : Fin x ⊕ Fin y, (joinGraph t x y P Q R).Adj (.inr (.inl u)) (.inr z) →
        ∃ w, z = Sum.inr w := by
      intro z hz
      cases z with
      | inl u' => obtain ⟨hu', _⟩ := (join_adj_ll u u').1 hz; exact absurd hu' hu
      | inr w => exact ⟨w, rfl⟩
    have hrange : ∀ p ∈ M, (∃ s, ι s = p.1) ∧ ∃ s, ι s = p.2 := by
      intro p hp
      obtain ⟨hv1, hv2, hww⟩ := hM.1 _ hp
      obtain ⟨w, hw⟩ := hnb _ hv1
      obtain ⟨w', hw'⟩ := hnb _ hv2
      rw [hw, hw'] at hww
      obtain ⟨hwb, hwb', _⟩ := (join_adj_rr w w').1 hww
      exact ⟨⟨⟨w, hwb⟩, hw.symm⟩, ⟨⟨w', hwb'⟩, hw'.symm⟩⟩
    have hE : ∀ s s', (ι s, ι s') ∈ M → Q.Adj s s' := by
      intro s s' hss
      obtain ⟨_, _, hq⟩ := hM.1 _ hss
      obtain ⟨_, _, hq'⟩ := (join_adj_rr _ _).1 hq
      exact hq'
    obtain ⟨M', hM', hcard⟩ := matR_pullback ι hι M hM hrange hE
    have := card_le_nu Q hM'
    omega

lemma join_lf_Y {k f : ℕ} (hk : 1 ≤ k) (hR : Admissible k f P Q R) (ha : a ≤ x) (hb : b ≤ y)
    (w : Fin y) (M : Finset ((Fin x ⊕ Fin y) × (Fin x ⊕ Fin y)))
    (hM : IsMatR (fun p q => (joinGraph t x y P Q R).Adj (.inr (.inr w)) (.inr p) ∧
      (joinGraph t x y P Q R).Adj (.inr (.inr w)) (.inr q) ∧
      (joinGraph t x y P Q R).Adj (.inr p) (.inr q)) M) : M.card < k := by
  obtain ⟨hP, _, _, hA2⟩ := hR
  obtain ⟨_, ⟨hnuP, _⟩, _⟩ := hP
  by_cases hw : w.val < b
  · set w0 : Fin b := ⟨w, hw⟩
    set M1 := M.filter fun p => p.1.isRight ∨ p.2.isRight
    set M2 := M.filter fun p => ¬ (p.1.isRight ∨ p.2.isRight)
    have hsplit : M1.card + M2.card = M.card := card_filter_add_card_filter_not _
    have h1 : M1.card ≤ Q.degree w0 := by
      let g : (Fin x ⊕ Fin y) × (Fin x ⊕ Fin y) → Fin x ⊕ Fin y :=
        fun p => if p.1.isRight then p.1 else p.2
      have key : ∀ z : Fin x ⊕ Fin y, z.isRight →
          (joinGraph t x y P Q R).Adj (.inr (.inr w)) (.inr z) →
          z ∈ (Q.neighborFinset w0).image (fun v => (Sum.inr (Fin.castLE hb v) : Fin x ⊕ Fin y)) := by
        intro z hz hadj
        obtain ⟨w', rfl⟩ := sum_of_isRight z hz
        obtain ⟨_, hw', hQ⟩ := (join_adj_rr w w').1 hadj
        refine mem_image.2 ⟨⟨w', hw'⟩, ?_, ?_⟩
        · rw [mem_neighborFinset]; exact hQ
        · rfl
      have hmaps : ∀ p ∈ M1, g p ∈ (Q.neighborFinset w0).image
          (fun v => (Sum.inr (Fin.castLE hb v) : Fin x ⊕ Fin y)) := by
        intro p hp
        obtain ⟨hpM, hl⟩ := mem_filter.1 hp
        obtain ⟨hv1, hv2, _⟩ := hM.1 p hpM
        simp only [g]
        split_ifs with h
        · exact key _ h hv1
        · exact key _ (by simpa [h] using hl) hv2
      have hinj : Set.InjOn g M1 := matR_inj_choice (hM.subset (filter_subset _ _)) g
        (fun p => by simp only [g]; split_ifs <;> simp)
      calc M1.card = (M1.image g).card := (card_image_of_injOn hinj).symm
        _ ≤ ((Q.neighborFinset w0).image
            (fun v => (Sum.inr (Fin.castLE hb v) : Fin x ⊕ Fin y))).card :=
          card_le_card (fun z hz => by
            obtain ⟨p, hp, rfl⟩ := mem_image.1 hz; exact hmaps p hp)
        _ ≤ (Q.neighborFinset w0).card := card_image_le
        _ = Q.degree w0 := card_neighborFinset_eq_degree _ _
    have h2 : M2.card ≤ nu (P.induce (NB R w0 : Set (Fin a))) := by
      have hM2 := hM.subset (filter_subset (fun p : (Fin x ⊕ Fin y) × (Fin x ⊕ Fin y) =>
        ¬ (p.1.isRight ∨ p.2.isRight)) M)
      let ι : ↥(NB R w0 : Set (Fin a)) → Fin x ⊕ Fin y := fun s => Sum.inl (Fin.castLE ha s.val)
      have hι : Function.Injective ι := by
        intro s s' h
        simp only [ι, Sum.inl.injEq] at h
        exact Subtype.ext (Fin.castLE_injective ha h)
      have hside : ∀ p ∈ M2, ∃ u u' : Fin x, p = (Sum.inl u, Sum.inl u') := by
        intro p hp
        obtain ⟨_, hl⟩ := mem_filter.1 hp
        push Not at hl
        obtain ⟨u, hu⟩ := sum_of_not_isRight p.1 (by simp [hl.1])
        obtain ⟨u', hu'⟩ := sum_of_not_isRight p.2 (by simp [hl.2])
        exact ⟨u, u', Prod.ext hu hu'⟩
      have hrange : ∀ p ∈ M2, (∃ s, ι s = p.1) ∧ ∃ s, ι s = p.2 := by
        intro p hp
        obtain ⟨u, u', rfl⟩ := hside p hp
        obtain ⟨hv1, hv2, huu⟩ := hM2.1 _ hp
        obtain ⟨hu, hu', _⟩ := (join_adj_ll u u').1 huu
        have m1 := (join_adj_rl u w).1 hv1 hu hw
        have m2 := (join_adj_rl u' w).1 hv2 hu' hw
        refine ⟨⟨⟨⟨u, hu⟩, ?_⟩, rfl⟩, ⟨⟨⟨u', hu'⟩, ?_⟩, rfl⟩⟩
        · simp only [NB, coe_filter, mem_univ, true_and]; exact m1
        · simp only [NB, coe_filter, mem_univ, true_and]; exact m2
      have hE : ∀ s s', (ι s, ι s') ∈ M2 → (P.induce (NB R w0 : Set (Fin a))).Adj s s' := by
        intro s s' hss
        obtain ⟨_, _, hq⟩ := hM2.1 _ hss
        obtain ⟨_, _, hq'⟩ := (join_adj_ll _ _).1 hq
        exact hq'
      obtain ⟨M', hM', hcard⟩ := matR_pullback ι hι M2 hM2 hrange hE
      rw [← hcard]
      exact card_le_nu _ hM'
    have := hA2 w0
    omega
  · let ι : Fin a → Fin x ⊕ Fin y := fun u => Sum.inl (Fin.castLE ha u)
    have hι : Function.Injective ι := by
      intro s s' h
      simp only [ι, Sum.inl.injEq] at h
      exact Fin.castLE_injective ha h
    have hnb : ∀ z : Fin x ⊕ Fin y, (joinGraph t x y P Q R).Adj (.inr (.inr w)) (.inr z) →
        ∃ u, z = Sum.inl u := by
      intro z hz
      cases z with
      | inl u => exact ⟨u, rfl⟩
      | inr w' => obtain ⟨hw', _⟩ := (join_adj_rr w w').1 hz; exact absurd hw' hw
    have hrange : ∀ p ∈ M, (∃ s, ι s = p.1) ∧ ∃ s, ι s = p.2 := by
      intro p hp
      obtain ⟨hv1, hv2, huu⟩ := hM.1 _ hp
      obtain ⟨u, hu⟩ := hnb _ hv1
      obtain ⟨u', hu'⟩ := hnb _ hv2
      rw [hu, hu'] at huu
      obtain ⟨hua, hua', _⟩ := (join_adj_ll u u').1 huu
      exact ⟨⟨⟨u, hua⟩, hu.symm⟩, ⟨⟨u', hua'⟩, hu'.symm⟩⟩
    have hE : ∀ s s', (ι s, ι s') ∈ M → P.Adj s s' := by
      intro s s' hss
      obtain ⟨_, _, hq⟩ := hM.1 _ hss
      obtain ⟨_, _, hq'⟩ := (join_adj_ll _ _).1 hq
      exact hq'
    obtain ⟨M', hM', hcard⟩ := matR_pullback ι hι M hM hrange hE
    have := card_le_nu P hM'
    omega

lemma join_lf (x y : ℕ) {k f a b : ℕ} (hk : 1 ≤ k) (P : SimpleGraph (Fin a))
    (Q : SimpleGraph (Fin b)) (R : Finset (Fin a × Fin b)) (hR : Admissible k f P Q R)
    (ha : a ≤ x) (hb : b ≤ y) (t : ℕ) :
    ∀ v : Fin x ⊕ Fin y, ∀ M : Finset ((Fin x ⊕ Fin y) × (Fin x ⊕ Fin y)),
      IsMatR (fun p q => (joinGraph t x y P Q R).Adj (.inr v) (.inr p) ∧
        (joinGraph t x y P Q R).Adj (.inr v) (.inr q) ∧
        (joinGraph t x y P Q R).Adj (.inr p) (.inr q)) M → M.card < k := by
  rintro (u | w) M hM
  · exact join_lf_X hk hR ha hb u M hM
  · exact join_lf_Y hk hR ha hb w M hM

lemma many_adj {k t : ℕ} (i : Fin (t + 1)) {p q : Option (Fin k × Bool)}
    (h : (friendship k).Adj p q) : (manyFk k t).Adj (i, p) (i, q) := by
  rw [manyFk, fromRel_adj]
  refine ⟨fun he => h.ne (congrArg Prod.snd he), Or.inl ⟨rfl, h⟩⟩

lemma join_free (x y : ℕ) {k f a b : ℕ} (hk : 1 ≤ k) (P : SimpleGraph (Fin a))
    (Q : SimpleGraph (Fin b)) (R : Finset (Fin a × Fin b)) (hR : Admissible k f P Q R)
    (ha : a ≤ x) (hb : b ≤ y) (t : ℕ) : (manyFk k t).Free (joinGraph t x y P Q R) := by
  rintro ⟨c⟩
  have hci : Function.Injective c := c.injective
  have hadj : ∀ u v, (manyFk k t).Adj u v → (joinGraph t x y P Q R).Adj (c u) (c v) :=
    fun u v huv => c.toHom.map_adj huv
  have hex : ∀ i : Fin (t + 1), ∃ z, ∃ s : Fin t, c (i, z) = Sum.inl s := by
    intro i
    by_contra hno
    push Not at hno
    have hr : ∀ z, ∃ w, c (i, z) = Sum.inr w := by
      intro z
      cases hcz : c (i, z) with
      | inl s => exact absurd hcz (hno z s)
      | inr w => exact ⟨w, rfl⟩
    obtain ⟨v0, hv0⟩ := hr none
    let g : Fin k → (Fin t ⊕ (Fin x ⊕ Fin y)) × (Fin t ⊕ (Fin x ⊕ Fin y)) :=
      fun j => (c (i, some (j, false)), c (i, some (j, true)))
    have hg : Function.Injective g := by
      intro j j' hjj
      have h1 := hci (congrArg Prod.fst hjj)
      simp only [Prod.mk.injEq, Option.some.injEq, true_and, and_true] at h1
      exact h1
    have hN : IsMatR (fun p q => (joinGraph t x y P Q R).Adj (c (i, none)) p ∧
        (joinGraph t x y P Q R).Adj (c (i, none)) q ∧ (joinGraph t x y P Q R).Adj p q)
        (univ.image g) := by
      refine ⟨?_, ?_⟩
      · intro p hp
        obtain ⟨j, _, rfl⟩ := mem_image.1 hp
        exact ⟨hadj _ _ (many_adj i (friendship_adj_none _)),
          hadj _ _ (many_adj i (friendship_adj_none _)),
          hadj _ _ (many_adj i (friendship_adj_pair j))⟩
      · intro p hp p' hp' hne
        obtain ⟨j, _, rfl⟩ := mem_image.1 hp
        obtain ⟨j', _, rfl⟩ := mem_image.1 hp'
        have hjj : j ≠ j' := by rintro rfl; exact hne rfl
        refine ⟨hci.ne ?_, hci.ne ?_, hci.ne ?_, hci.ne ?_⟩ <;> simp [hjj]
    rw [hv0] at hN
    obtain ⟨M', hM', hcard⟩ := matR_pullback (Sum.inr : Fin x ⊕ Fin y → Fin t ⊕ (Fin x ⊕ Fin y))
      Sum.inr_injective _ hN
      (fun p hp => by
        obtain ⟨j, _, rfl⟩ := mem_image.1 hp
        obtain ⟨w1, hw1⟩ := hr (some (j, false))
        obtain ⟨w2, hw2⟩ := hr (some (j, true))
        exact ⟨⟨w1, hw1.symm⟩, ⟨w2, hw2.symm⟩⟩)
      (fun p q hpq => hN.1 _ hpq)
    have := join_lf x y hk P Q R hR ha hb t v0 M' hM'
    rw [hcard, card_image_of_injective _ hg, card_univ, Fintype.card_fin] at this
    exact lt_irrefl _ this
  choose z s hs using hex
  have hsinj : Function.Injective s := by
    intro i i' hii
    have : c (i, z i) = c (i', z i') := by rw [hs, hs, hii]
    exact congrArg Prod.fst (hci this)
  have := Fintype.card_le_of_injective s hsinj
  simp at this

end JoinLF

lemma IsMatR.union {α : Type} [DecidableEq α] {E : α → α → Prop} {M1 M2 : Finset (α × α)}
    (h1 : IsMatR E M1) (h2 : IsMatR E M2)
    (h12 : ∀ p ∈ M1, ∀ q ∈ M2, p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) :
    IsMatR E (M1 ∪ M2) := by
  refine ⟨fun p hp => ?_, fun p hp q hq hne => ?_⟩
  · rcases mem_union.1 hp with hp | hp
    · exact h1.1 p hp
    · exact h2.1 p hp
  · rcases mem_union.1 hp with hp | hp <;> rcases mem_union.1 hq with hq | hq
    · exact h1.2 p hp q hq hne
    · exact h12 p hp q hq
    · obtain ⟨d1, d2, d3, d4⟩ := h12 q hq p hp
      exact ⟨d1.symm, d3.symm, d2.symm, d4.symm⟩
    · exact h2.2 p hp q hq hne

lemma admissible_of_lf_X {x y k a b : ℕ} (hk : 1 ≤ k) (P : SimpleGraph (Fin a))
    (Q : SimpleGraph (Fin b)) (R : Finset (Fin a × Fin b)) (hx : a + k ≤ x) (hy : b + k ≤ y)
    (h : LF (joinGraph 0 x y P Q R) k) (u : Fin a) :
    P.degree u + nu (Q.induce (NA R u : Set (Fin b))) ≤ k - 1 := by
  have ha : a ≤ x := by omega
  have hb : b ≤ y := by omega
  set J := joinGraph 0 x y P Q R
  set S : Set (Fin b) := (NA R u : Set (Fin b))
  set ctr : Fin 0 ⊕ (Fin x ⊕ Fin y) := .inr (.inl (Fin.castLE ha u))
  obtain ⟨D, hDsub, hDcard⟩ := exists_subset_card_eq (s := P.neighborFinset u)
    (n := min (P.degree u) k) (by rw [card_neighborFinset_eq_degree]; exact min_le_left _ _)
  have hDk : D.card ≤ k := hDcard ▸ min_le_right _ _
  let e := D.equivFin
  let ιA : D → Fin 0 ⊕ (Fin x ⊕ Fin y) := fun w => .inr (.inl (Fin.castLE ha w.val))
  let ρ : D → Fin 0 ⊕ (Fin x ⊕ Fin y) := fun w => .inr (.inr ⟨b + (e w).val, by
    have := (e w).isLt; omega⟩)
  have hιA : Function.Injective ιA := by
    intro w w' hww
    simp only [ιA, Sum.inr.injEq, Sum.inl.injEq] at hww
    exact Subtype.ext (Fin.castLE_injective ha hww)
  have hρ : Function.Injective ρ := by
    intro w w' hww
    simp only [ρ, Sum.inr.injEq, Fin.mk.injEq, Nat.add_left_cancel_iff] at hww
    exact e.injective (Fin.ext hww)
  set MA := D.attach.image fun w => (ιA w, ρ w)
  have hMAcard : MA.card = D.card := by
    rw [card_image_of_injective _ (fun w w' hww => hιA (congrArg Prod.fst hww)), card_attach]
  have hfree : ∀ (z : Fin 0 ⊕ (Fin x ⊕ Fin y)) (i : Fin y), b ≤ i.val →
      (∃ v : Fin x, z = .inr (.inl v)) → J.Adj z (.inr (.inr i)) := by
    rintro z i hi ⟨v, rfl⟩
    exact (join_adj_lr v i).2 fun _ hw => absurd hw (by omega)
  have hMA : IsMatR (fun p q => J.Adj ctr p ∧ J.Adj ctr q ∧ J.Adj p q) MA := by
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨w, _, rfl⟩ := mem_image.1 hp
      refine ⟨?_, hfree _ _ (by simp) ⟨_, rfl⟩, hfree _ _ (by simp) ⟨_, rfl⟩⟩
      exact (join_adj_ll _ _).2 ⟨u.isLt, w.val.isLt, (mem_neighborFinset _ _ _).1 (hDsub w.2)⟩
    · intro p hp p' hp' hne
      obtain ⟨w, _, rfl⟩ := mem_image.1 hp
      obtain ⟨w', _, rfl⟩ := mem_image.1 hp'
      have hww : w ≠ w' := by rintro rfl; exact hne rfl
      exact ⟨hιA.ne hww, by simp [ιA, ρ], by simp [ιA, ρ], hρ.ne hww⟩
  obtain ⟨MB0, hMB0, hMB0card⟩ := exists_pairs_of_nu (Q.induce S)
  let ιB : S → Fin 0 ⊕ (Fin x ⊕ Fin y) := fun s => .inr (.inr (Fin.castLE hb s.val))
  have hιB : Function.Injective ιB := by
    intro s s' hss
    simp only [ιB, Sum.inr.injEq] at hss
    exact Subtype.ext (Fin.castLE_injective hb hss)
  have hctrB : ∀ s : S, J.Adj ctr (ιB s) := by
    intro s
    have hs : (u, s.val) ∈ R := by
      have := s.2
      simp only [S, NA, coe_filter, mem_univ, true_and] at this
      exact this
    exact (join_adj_lr _ _).2 fun _ _ => hs
  obtain ⟨hMB, hMBcard⟩ := matR_map ιB hιB MB0 hMB0
    (E' := fun p q => J.Adj ctr p ∧ J.Adj ctr q ∧ J.Adj p q) (fun p hp => by
      refine ⟨hctrB _, hctrB _, ?_⟩
      have := hMB0.1 p hp
      exact (join_adj_rr _ _).2 ⟨p.1.val.isLt, p.2.val.isLt, this⟩)
  set MB := MB0.image fun p => (ιB p.1, ιB p.2)
  have hcross : ∀ p ∈ MA, ∀ q ∈ MB, p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
    intro p hp q hq
    obtain ⟨w, _, rfl⟩ := mem_image.1 hp
    obtain ⟨r, _, rfl⟩ := mem_image.1 hq
    refine ⟨by simp [ιA, ιB], by simp [ιA, ιB], ?_, ?_⟩ <;>
    · simp only [ρ, ιB, ne_eq, Sum.inr.injEq, Fin.ext_iff, Fin.val_castLE]
      have := (r.1).val.isLt
      have := (r.2).val.isLt
      omega
  have hU := IsMatR.union hMA hMB hcross
  have hlt := h ctr _ hU
  have hdisj : Disjoint MA MB := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (hcross p hp p hq).1 rfl
  rw [Finset.card_union_of_disjoint hdisj, hMAcard, hMBcard, hMB0card, hDcard] at hlt
  change P.degree u + nu (Q.induce S) ≤ k - 1
  rcases le_or_gt k (P.degree u) with hd | hd
  · rw [min_eq_right hd] at hlt; omega
  · rw [min_eq_left hd.le] at hlt
    omega

lemma admissible_of_lf_Y {x y k a b : ℕ} (hk : 1 ≤ k) (P : SimpleGraph (Fin a))
    (Q : SimpleGraph (Fin b)) (R : Finset (Fin a × Fin b)) (hx : a + k ≤ x) (hy : b + k ≤ y)
    (h : LF (joinGraph 0 x y P Q R) k) (v : Fin b) :
    Q.degree v + nu (P.induce (NB R v : Set (Fin a))) ≤ k - 1 := by
  have ha : a ≤ x := by omega
  have hb : b ≤ y := by omega
  set J := joinGraph 0 x y P Q R
  set S : Set (Fin a) := (NB R v : Set (Fin a))
  set ctr : Fin 0 ⊕ (Fin x ⊕ Fin y) := .inr (.inr (Fin.castLE hb v))
  obtain ⟨D, hDsub, hDcard⟩ := exists_subset_card_eq (s := Q.neighborFinset v)
    (n := min (Q.degree v) k) (by rw [card_neighborFinset_eq_degree]; exact min_le_left _ _)
  have hDk : D.card ≤ k := hDcard ▸ min_le_right _ _
  let e := D.equivFin
  let ιA : D → Fin 0 ⊕ (Fin x ⊕ Fin y) := fun w => .inr (.inr (Fin.castLE hb w.val))
  let ρ : D → Fin 0 ⊕ (Fin x ⊕ Fin y) := fun w => .inr (.inl ⟨a + (e w).val, by
    have := (e w).isLt; omega⟩)
  have hιA : Function.Injective ιA := by
    intro w w' hww
    simp only [ιA, Sum.inr.injEq] at hww
    exact Subtype.ext (Fin.castLE_injective hb hww)
  have hρ : Function.Injective ρ := by
    intro w w' hww
    simp only [ρ, Sum.inr.injEq, Sum.inl.injEq, Fin.mk.injEq, Nat.add_left_cancel_iff] at hww
    exact e.injective (Fin.ext hww)
  set MA := D.attach.image fun w => (ιA w, ρ w)
  have hMAcard : MA.card = D.card := by
    rw [card_image_of_injective _ (fun w w' hww => hιA (congrArg Prod.fst hww)), card_attach]
  have hfree : ∀ (z : Fin 0 ⊕ (Fin x ⊕ Fin y)) (i : Fin x), a ≤ i.val →
      (∃ w : Fin y, z = .inr (.inr w)) → J.Adj z (.inr (.inl i)) := by
    rintro z i hi ⟨w, rfl⟩
    exact (join_adj_rl i w).2 fun hu _ => absurd hu (by omega)
  have hMA : IsMatR (fun p q => J.Adj ctr p ∧ J.Adj ctr q ∧ J.Adj p q) MA := by
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨w, _, rfl⟩ := mem_image.1 hp
      refine ⟨?_, hfree _ _ (by simp) ⟨_, rfl⟩, hfree _ _ (by simp) ⟨_, rfl⟩⟩
      exact (join_adj_rr _ _).2 ⟨v.isLt, w.val.isLt, (mem_neighborFinset _ _ _).1 (hDsub w.2)⟩
    · intro p hp p' hp' hne
      obtain ⟨w, _, rfl⟩ := mem_image.1 hp
      obtain ⟨w', _, rfl⟩ := mem_image.1 hp'
      have hww : w ≠ w' := by rintro rfl; exact hne rfl
      exact ⟨hιA.ne hww, by simp [ιA, ρ], by simp [ιA, ρ], hρ.ne hww⟩
  obtain ⟨MB0, hMB0, hMB0card⟩ := exists_pairs_of_nu (P.induce S)
  let ιB : S → Fin 0 ⊕ (Fin x ⊕ Fin y) := fun s => .inr (.inl (Fin.castLE ha s.val))
  have hιB : Function.Injective ιB := by
    intro s s' hss
    simp only [ιB, Sum.inr.injEq, Sum.inl.injEq] at hss
    exact Subtype.ext (Fin.castLE_injective ha hss)
  have hctrB : ∀ s : S, J.Adj ctr (ιB s) := by
    intro s
    have hs : (s.val, v) ∈ R := by
      have := s.2
      simp only [S, NB, coe_filter, mem_univ, true_and] at this
      exact this
    exact (join_adj_rl _ _).2 fun _ _ => hs
  obtain ⟨hMB, hMBcard⟩ := matR_map ιB hιB MB0 hMB0
    (E' := fun p q => J.Adj ctr p ∧ J.Adj ctr q ∧ J.Adj p q) (fun p hp => by
      refine ⟨hctrB _, hctrB _, ?_⟩
      have := hMB0.1 p hp
      exact (join_adj_ll _ _).2 ⟨p.1.val.isLt, p.2.val.isLt, this⟩)
  set MB := MB0.image fun p => (ιB p.1, ιB p.2)
  have hcross : ∀ p ∈ MA, ∀ q ∈ MB, p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
    intro p hp q hq
    obtain ⟨w, _, rfl⟩ := mem_image.1 hp
    obtain ⟨r, _, rfl⟩ := mem_image.1 hq
    refine ⟨by simp [ιA, ιB], by simp [ιA, ιB], ?_, ?_⟩ <;>
    · simp only [ρ, ιB, ne_eq, Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff, Fin.val_castLE]
      have := (r.1).val.isLt
      have := (r.2).val.isLt
      omega
  have hU := IsMatR.union hMA hMB hcross
  have hlt := h ctr _ hU
  have hdisj : Disjoint MA MB := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (hcross p hp p hq).1 rfl
  rw [Finset.card_union_of_disjoint hdisj, hMAcard, hMBcard, hMB0card, hDcard] at hlt
  change Q.degree v + nu (P.induce S) ≤ k - 1
  rcases le_or_gt k (Q.degree v) with hd | hd
  · rw [min_eq_right hd] at hlt; omega
  · rw [min_eq_left hd.le] at hlt; omega

lemma admissible_of_lf (x y : ℕ) {k a b : ℕ} (hk : 1 ≤ k) (P : SimpleGraph (Fin a))
    (Q : SimpleGraph (Fin b)) (R : Finset (Fin a × Fin b)) (hx : a + k ≤ x) (hy : b + k ≤ y)
    (h : LF (joinGraph 0 x y P Q R) k) :
    (∀ u, P.degree u + nu (Q.induce (NA R u : Set (Fin b))) ≤ k - 1) ∧
      (∀ v, Q.degree v + nu (P.induce (NB R v : Set (Fin a))) ≤ k - 1) :=
  ⟨admissible_of_lf_X hk P Q R hx hy h, admissible_of_lf_Y hk P Q R hx hy h⟩

end
end OMA.P2605

namespace OMA.P2605
open Finset Classical SimpleGraph OMA.S_arxiv_2605_04783_c2

noncomputable section Quantities
variable {W : Type} [Fintype W] [DecidableEq W]

/-- Ordered internal pairs of the partition `X`, `Xᶜ`. -/
def intP (G : SimpleGraph W) (X : Finset W) : Finset (W × W) :=
  opairs fun u v => G.Adj u v ∧ (u ∈ X ↔ v ∈ X)

/-- Missing cross pairs, from `X` to `Xᶜ`. -/
def missP (G : SimpleGraph W) (X : Finset W) : Finset (W × W) :=
  univ.filter fun p => p.1 ∈ X ∧ p.2 ∉ X ∧ ¬ G.Adj p.1 p.2

/-- Six times `t e(G) + N(K_3, G)`. -/
def val6 (t : ℕ) (G : SimpleGraph W) : ℕ := 3 * t * (opairs G.Adj).card + (otri G).card

end Quantities
end OMA.P2605

namespace OMA.P2605
open Finset Classical SimpleGraph OMA.S_arxiv_2605_04783_c2

noncomputable section

section HeavyTools
variable {W : Type} [Fintype W] [DecidableEq W]

/-- Number of common neighbours. -/
def codeg (G : SimpleGraph W) (a b : W) : ℕ := (univ.filter fun w => G.Adj a w ∧ G.Adj b w).card

lemma codeg_comm (G : SimpleGraph W) (a b : W) : codeg G a b = codeg G b a := by
  unfold codeg; congr 1; ext w; simp [and_comm]

/-- Greedy choice of distinct representatives avoiding a forbidden set. -/
lemma greedy (F : Finset W) (S : W → Finset W) :
    ∀ U : Finset W, (∀ u ∈ U, u ∉ S u) → (∀ u ∈ U, (F.erase u).card + U.card ≤ (S u).card) →
    ∃ g : W → W, (∀ u ∈ U, g u ∈ S u ∧ g u ∉ F) ∧ Set.InjOn g U := by
  intro U
  induction U using Finset.induction_on with
  | empty => intro _ _; exact ⟨id, by simp, by simp⟩
  | insert a U ha ih =>
    intro hS hc
    obtain ⟨g, hg, hinj⟩ := ih (fun u hu => hS u (mem_insert_of_mem hu)) (fun u hu => by
      have := hc u (mem_insert_of_mem hu); rw [card_insert_of_notMem ha] at this; omega)
    have hca := hc a (mem_insert_self a U)
    rw [card_insert_of_notMem ha] at hca
    have hlt : ((F ∪ U.image g) ∩ S a).card < (S a).card := by
      have h1 : F ∩ S a ⊆ F.erase a := fun w hw => by
        rw [mem_inter] at hw
        refine mem_erase.2 ⟨?_, hw.1⟩
        rintro rfl
        exact hS w (mem_insert_self w U) hw.2
      calc ((F ∪ U.image g) ∩ S a).card ≤ (F ∩ S a).card + (U.image g).card := by
            rw [union_inter_distrib_right]
            exact (card_union_le _ _).trans (Nat.add_le_add le_rfl (card_le_card inter_subset_left))
        _ ≤ (F.erase a).card + U.card := add_le_add (card_le_card h1) card_image_le
        _ < _ := by omega
    obtain ⟨w, hw, hw'⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hwF : w ∉ F := fun h => hw' (mem_inter.2 ⟨mem_union_left _ h, hw⟩)
    have hwg : ∀ u ∈ U, g u ≠ w := fun u hu h =>
      hw' (mem_inter.2 ⟨mem_union_right _ (mem_image.2 ⟨u, hu, h⟩), hw⟩)
    refine ⟨Function.update g a w, ?_, ?_⟩
    · intro u hu
      rcases mem_insert.1 hu with rfl | hu
      · simp [hw, hwF]
      · have hua : u ≠ a := fun h => ha (h ▸ hu)
        simp only [Function.update_of_ne hua]
        exact hg u hu
    · intro u hu u' hu' he
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hu hu'
      rcases hu with rfl | hu <;> rcases hu' with rfl | hu'
      · rfl
      · have hua : u' ≠ u := fun h => ha (h ▸ hu')
        simp only [Function.update_self, Function.update_of_ne hua] at he
        exact absurd he.symm (hwg u' hu')
      · have hua : u ≠ u' := fun h => ha (h ▸ hu)
        simp only [Function.update_self, Function.update_of_ne hua] at he
        exact absurd he (hwg u hu)
      · have hua : u ≠ a := fun h => ha (h ▸ hu)
        have hua' : u' ≠ a := fun h => ha (h ▸ hu')
        simp only [Function.update_of_ne hua, Function.update_of_ne hua'] at he
        exact hinj hu hu' he

/-- Link relation at `v`. -/
def lk (G : SimpleGraph W) (v : W) (a b : W) : Prop := G.Adj v a ∧ G.Adj v b ∧ G.Adj a b

/-- A vertex has at most `k-1` heavy neighbours (pairs with at least `2k-1` common
neighbours). -/
lemma heavy_deg (G : SimpleGraph W) {k : ℕ} (hk : 1 ≤ k) (h : LF G k) (v : W) :
    (univ.filter fun u => G.Adj v u ∧ 2 * k - 1 ≤ codeg G v u).card ≤ k - 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq
    (s := univ.filter fun u => G.Adj v u ∧ 2 * k - 1 ≤ codeg G v u) (n := k) (by omega)
  have hUm : ∀ u ∈ U, G.Adj v u ∧ 2 * k - 1 ≤ codeg G v u := fun u hu => by
    have := hU hu; simp only [mem_filter, mem_univ, true_and] at this; exact this
  set S : W → Finset W := fun u => univ.filter fun w => G.Adj v w ∧ G.Adj u w with hSdef
  obtain ⟨g, hg, hinj⟩ := greedy U S U (fun u _ => by simp [hSdef]) (fun u hu => by
    have h1 := (hUm u hu).2
    have h2 : (U.erase u).card = k - 1 := by rw [card_erase_of_mem hu, hUc]
    have : (S u).card = codeg G v u := rfl
    omega)
  set M := U.image fun u => (u, g u) with hMdef
  have hMc : M.card = k := by
    rw [hMdef, card_image_of_injective _ (fun u u' h => (Prod.mk.inj h).1), hUc]
  have hM : IsMatR (lk G v) M := by
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hp
      have := (hg u hu).1
      simp only [hSdef, mem_filter, mem_univ, true_and] at this
      exact ⟨(hUm u hu).1, this.1, this.2⟩
    · intro p hp p' hp' hne
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hp
      obtain ⟨u', hu', rfl⟩ := mem_image.1 hp'
      have huu : u ≠ u' := fun h => hne (h ▸ rfl)
      refine ⟨huu, ?_, ?_, ?_⟩
      · intro h; simp only at h; exact (hg u' hu').2 (by rw [← h]; exact hu)
      · intro h; simp only at h; exact (hg u hu).2 (by rw [h]; exact hu')
      · intro h; exact huu (hinj hu hu' h)
  have := h v M hM
  omega

/-- Heavy pairs inside the neighbourhood of `c`, restricted to `Z`. -/
def hrel (G : SimpleGraph W) (k : ℕ) (c : W) (Z : Finset W) (a b : W) : Prop :=
  G.Adj a b ∧ 2 * k - 1 ≤ codeg G a b ∧ G.Adj c a ∧ G.Adj c b ∧ a ∈ Z ∧ b ∈ Z

/-- The same, as a graph. -/
def hgraph (G : SimpleGraph W) (k : ℕ) (c : W) (Z : Finset W) : SimpleGraph W where
  Adj := hrel G k c Z
  symm := ⟨fun a b h => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨h1.symm, by rwa [codeg_comm], h4, h3, h6, h5⟩⟩
  loopless := ⟨fun a h => by
    obtain ⟨h1, -⟩ := h
    exact G.loopless.irrefl a h1⟩

lemma hgraph_bound (G : SimpleGraph W) {k f : ℕ} (hk : 1 ≤ k) (hf : IsF k f) (h : LF G k)
    (c : W) (Z : Finset W) : (opairs (hgraph G k c Z).Adj).card ≤ 2 * f := by
  rw [card_opairs_adj]
  have := edges_le_f hk hf (hgraph G k c Z) (fun M hM => h c M (hM.mono fun a b hab => by
    obtain ⟨h1, -, h3, h4, -⟩ := hab
    exact ⟨h3, h4, h1⟩)) (fun a => by
      refine le_trans ?_ (heavy_deg G hk h a)
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      exact card_le_card fun b hb => by
        simp only [mem_filter, mem_univ, true_and] at hb ⊢
        obtain ⟨h1, h2, -⟩ := hb
        exact ⟨h1, h2⟩)
  omega

end HeavyTools

section Orient
variable {W : Type} [Fintype W] [DecidableEq W]

lemma tri_le_lin (G : SimpleGraph W) {k : ℕ} (h : LF G k) :
    (otri G).card ≤ 6 * (2 * (k - 1)) ^ 2 * Fintype.card W := by
  choose C hC hcov using fun v => exists_cover (lk G v) k (h v)
  set Pt := (univ : Finset (W × W × W)).filter fun x => x.2.1 ∈ C x.1 ∧ x.2.2 ∈ C x.2.1
    with hPt
  have hPc : Pt.card ≤ (2 * (k - 1)) ^ 2 * Fintype.card W := by
    have hsub : Pt ⊆ univ.biUnion fun p => (C p).biUnion fun q => (C q).image fun r => (p, q, r) := by
      intro x hx
      simp only [hPt, mem_filter, mem_univ, true_and] at hx
      simp only [mem_biUnion, mem_univ, true_and, mem_image]
      exact ⟨x.1, x.2.1, hx.1, x.2.2, hx.2, rfl⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ p, ((C p).biUnion fun q => (C q).image fun r => (p, q, r)).card
        ≤ ∑ _p : W, (2 * (k - 1)) ^ 2 := sum_le_sum fun p _ => by
          refine card_biUnion_le.trans ?_
          calc ∑ q ∈ C p, ((C q).image fun r => (p, q, r)).card ≤ ∑ _q ∈ C p, 2 * (k - 1) :=
                sum_le_sum fun q _ => card_image_le.trans (hC q)
            _ = (C p).card * (2 * (k - 1)) := by simp
            _ ≤ (2 * (k - 1)) * (2 * (k - 1)) := Nat.mul_le_mul_right _ (hC p)
            _ = _ := by ring
      _ = _ := by simp [mul_comm]
  let τ2 : W × W × W → W × W × W := fun x => (x.1, x.2.2, x.2.1)
  let τ3 : W × W × W → W × W × W := fun x => (x.2.1, x.1, x.2.2)
  let τ4 : W × W × W → W × W × W := fun x => (x.2.1, x.2.2, x.1)
  let τ5 : W × W × W → W × W × W := fun x => (x.2.2, x.1, x.2.1)
  let τ6 : W × W × W → W × W × W := fun x => (x.2.2, x.2.1, x.1)
  have hsub : otri G ⊆ ((((Pt ∪ Pt.image τ2) ∪ Pt.image τ3) ∪ Pt.image τ4) ∪ Pt.image τ5) ∪
      Pt.image τ6 := by
    rintro ⟨a, b, c⟩ hx
    simp only [otri, mem_filter, mem_univ, true_and] at hx
    obtain ⟨hab, hbc, hac⟩ := hx
    have h1 := hcov a b c ⟨hab, hac, hbc⟩
    have h2 := hcov b a c ⟨hab.symm, hbc, hac⟩
    have h3 := hcov c a b ⟨hac.symm, hbc.symm, hab⟩
    have m : ∀ p q r, q ∈ C p → r ∈ C q → (p, q, r) ∈ Pt := fun p q r h h' => by
      simp [hPt, h, h']
    simp only [mem_union, mem_image]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · exact Or.inl (Or.inl (Or.inr ⟨_, m c a b h3 h1, rfl⟩))
    · exact Or.inr ⟨_, m c b a h3 h2, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (m a b c h1 h2)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (m a b c h1 h2)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, m b a c h2 h1, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, m a c b h1 h3, rfl⟩))))
    · exact Or.inl (Or.inr ⟨_, m b c a h2 h3, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, m a c b h1 h3, rfl⟩))))
  refine (card_le_card hsub).trans ?_
  have i2 := card_image_le (s := Pt) (f := τ2)
  have i3 := card_image_le (s := Pt) (f := τ3)
  have i4 := card_image_le (s := Pt) (f := τ4)
  have i5 := card_image_le (s := Pt) (f := τ5)
  have i6 := card_image_le (s := Pt) (f := τ6)
  have u1 := card_union_le Pt (Pt.image τ2)
  have u2 := card_union_le (Pt ∪ Pt.image τ2) (Pt.image τ3)
  have u3 := card_union_le ((Pt ∪ Pt.image τ2) ∪ Pt.image τ3) (Pt.image τ4)
  have u4 := card_union_le (((Pt ∪ Pt.image τ2) ∪ Pt.image τ3) ∪ Pt.image τ4) (Pt.image τ5)
  have u5 := card_union_le ((((Pt ∪ Pt.image τ2) ∪ Pt.image τ3) ∪ Pt.image τ4) ∪ Pt.image τ5)
    (Pt.image τ6)
  have : 6 * (2 * (k - 1)) ^ 2 * Fintype.card W = 6 * ((2 * (k - 1)) ^ 2 * Fintype.card W) := by
    ring
  omega

end Orient

section Part
variable {W : Type} [Fintype W] [DecidableEq W]

lemma mem_intP (G : SimpleGraph W) (X : Finset W) (p : W × W) :
    p ∈ intP G X ↔ G.Adj p.1 p.2 ∧ (p.1 ∈ X ↔ p.2 ∈ X) := by
  simp [intP, opairs]

lemma mem_otri (G : SimpleGraph W) (x : W × W × W) :
    x ∈ otri G ↔ G.Adj x.1 x.2.1 ∧ G.Adj x.2.1 x.2.2 ∧ G.Adj x.1 x.2.2 := by
  simp [otri]

/-- Fibres of a set of triples over its first two coordinates, inside common neighbours. -/
lemma fiber12_le (G : SimpleGraph W) (s : Finset (W × W × W)) (hs : s ⊆ otri G) (m : ℕ)
    (hm : ∀ x ∈ s, codeg G x.1 x.2.1 ≤ m) (q : W × W) :
    (s.filter fun x => (x.1, x.2.1) = q).card ≤ m := by
  rcases (s.filter fun x => (x.1, x.2.1) = q).eq_empty_or_nonempty with h0 | ⟨x0, hx0⟩
  · rw [h0]; simp
  · rw [mem_filter] at hx0
    have hq : codeg G q.1 q.2 ≤ m := by rw [← hx0.2]; exact hm x0 hx0.1
    refine le_trans ?_ hq
    have hsub : (s.filter fun x => (x.1, x.2.1) = q) ⊆
        (univ.filter fun w => G.Adj q.1 w ∧ G.Adj q.2 w).image fun w => (q.1, q.2, w) := by
      intro x hx
      rw [mem_filter] at hx
      have ht := (mem_otri G x).1 (hs hx.1)
      rw [mem_image]
      refine ⟨x.2.2, ?_, ?_⟩
      · rw [← hx.2]; simp [ht.2.2, ht.2.1]
      · rw [← hx.2]
    exact (card_le_card hsub).trans card_image_le

lemma tri_le_part (G : SimpleGraph W) {k f : ℕ} (hk : 1 ≤ k) (hf : IsF k f) (h : LF G k)
    (X : Finset W) :
    (otri G).card ≤ 6 * f * Fintype.card W + 15 * k * (intP G X).card := by
  set T0 := (otri G).filter fun x => (x.1 ∈ X ↔ x.2.1 ∈ X) with hT0
  let ρ : W × W × W → W × W × W := fun x => (x.2.2, x.1, x.2.1)
  let ρ' : W × W × W → W × W × W := fun x => (x.2.1, x.2.2, x.1)
  have hA : otri G ⊆ (T0 ∪ T0.image ρ) ∪ T0.image ρ' := by
    rintro ⟨a, b, c⟩ hx
    have ht := (mem_otri G _).1 hx
    simp only at ht
    obtain ⟨hab, hbc, hac⟩ := ht
    simp only [mem_union, mem_image, hT0, mem_filter, mem_otri]
    by_cases h1 : (a ∈ X ↔ b ∈ X)
    · exact Or.inl (Or.inl ⟨⟨hab, hbc, hac⟩, h1⟩)
    by_cases h2 : (b ∈ X ↔ c ∈ X)
    · exact Or.inl (Or.inr ⟨(b, c, a), ⟨⟨hbc, hac.symm, hab.symm⟩, h2⟩, rfl⟩)
    · have h3 : (c ∈ X ↔ a ∈ X) := by tauto
      exact Or.inr ⟨(c, a, b), ⟨⟨hac.symm, hab, hbc.symm⟩, h3⟩, rfl⟩
  have hAc : (otri G).card ≤ 3 * T0.card := by
    refine (card_le_card hA).trans ?_
    have := card_union_le (T0 ∪ T0.image ρ) (T0.image ρ')
    have := card_union_le T0 (T0.image ρ)
    have := card_image_le (s := T0) (f := ρ)
    have := card_image_le (s := T0) (f := ρ')
    omega
  set La := T0.filter fun x => codeg G x.1 x.2.1 < 2 * k - 1 with hLa
  set H1 := T0.filter fun x => 2 * k - 1 ≤ codeg G x.1 x.2.1 ∧ ¬(x.2.2 ∈ X ↔ x.1 ∈ X) with hH1
  set Lb := (otri G).filter fun x => (x.1 ∈ X ↔ x.2.2 ∈ X) ∧ codeg G x.1 x.2.2 < 2 * k - 1
    with hLb
  set HH := T0.filter fun x => 2 * k - 1 ≤ codeg G x.1 x.2.1 ∧ 2 * k - 1 ≤ codeg G x.1 x.2.2
    with hHH
  have hB : T0 ⊆ ((La ∪ H1) ∪ Lb) ∪ HH := by
    intro x hx
    have hx' := hx
    rw [hT0, mem_filter] at hx'
    simp only [mem_union, hLa, hH1, hLb, hHH, mem_filter]
    by_cases l1 : codeg G x.1 x.2.1 < 2 * k - 1
    · exact Or.inl (Or.inl (Or.inl ⟨hx, l1⟩))
    push Not at l1
    by_cases s2 : (x.2.2 ∈ X ↔ x.1 ∈ X)
    · by_cases l2 : codeg G x.1 x.2.2 < 2 * k - 1
      · exact Or.inl (Or.inr ⟨hx'.1, by tauto, l2⟩)
      · push Not at l2
        exact Or.inr ⟨hx, l1, l2⟩
    · exact Or.inl (Or.inl (Or.inr ⟨hx, l1, s2⟩))
  have hBc : T0.card ≤ La.card + H1.card + Lb.card + HH.card := by
    refine (card_le_card hB).trans ?_
    have := card_union_le ((La ∪ H1) ∪ Lb) HH
    have := card_union_le (La ∪ H1) Lb
    have := card_union_le La H1
    omega
  have hT0o : T0 ⊆ otri G := filter_subset _ _
  -- light pairs a b
  have hLac : La.card ≤ (2 * k - 2) * (intP G X).card := by
    refine card_le_mul_card_image_of_maps_to (f := fun x => (x.1, x.2.1)) ?_ _ ?_
    · intro x hx
      rw [hLa, mem_filter, hT0, mem_filter] at hx
      rw [mem_intP]
      exact ⟨((mem_otri G x).1 hx.1.1).1, hx.1.2⟩
    · intro q _
      refine fiber12_le G La ((filter_subset _ _).trans hT0o) _ (fun x hx => ?_) q
      rw [hLa, mem_filter] at hx
      omega
  have hHHc : HH.card ≤ (k - 1) * (intP G X).card := by
    refine card_le_mul_card_image_of_maps_to (f := fun x => (x.1, x.2.1)) ?_ _ ?_
    · intro x hx
      rw [hHH, mem_filter, hT0, mem_filter] at hx
      rw [mem_intP]
      exact ⟨((mem_otri G x).1 hx.1.1).1, hx.1.2⟩
    · intro q _
      have hsub : (HH.filter fun x => (x.1, x.2.1) = q) ⊆
          (univ.filter fun w => G.Adj q.1 w ∧ 2 * k - 1 ≤ codeg G q.1 w).image
            fun w => (q.1, q.2, w) := by
        intro x hx
        rw [mem_filter, hHH, mem_filter, hT0, mem_filter] at hx
        have ht := (mem_otri G x).1 hx.1.1.1
        rw [mem_image]
        refine ⟨x.2.2, ?_, ?_⟩
        · rw [← hx.2]; simp only [mem_filter, mem_univ, true_and]; exact ⟨ht.2.2, hx.1.2.2⟩
        · rw [← hx.2]
      exact (card_le_card hsub).trans (card_image_le.trans (heavy_deg G hk h q.1))
  have hLbc : Lb.card ≤ (2 * k - 2) * (intP G X).card := by
    refine card_le_mul_card_image_of_maps_to (f := fun x => (x.1, x.2.2)) ?_ _ ?_
    · intro x hx
      rw [hLb, mem_filter] at hx
      rw [mem_intP]
      exact ⟨((mem_otri G x).1 hx.1).2.2, hx.2.1⟩
    · intro q _
      rcases (Lb.filter fun x => (x.1, x.2.2) = q).eq_empty_or_nonempty with h0 | ⟨x0, hx0⟩
      · rw [h0]; simp
      · rw [mem_filter, hLb, mem_filter] at hx0
        have hq : codeg G q.1 q.2 ≤ 2 * k - 2 := by rw [← hx0.2]; simp only; omega
        refine le_trans ?_ hq
        have hsub : (Lb.filter fun x => (x.1, x.2.2) = q) ⊆
            (univ.filter fun w => G.Adj q.1 w ∧ G.Adj q.2 w).image fun w => (q.1, w, q.2) := by
          intro x hx
          rw [mem_filter, hLb, mem_filter] at hx
          have ht := (mem_otri G x).1 hx.1.1
          rw [mem_image]
          refine ⟨x.2.1, ?_, ?_⟩
          · rw [← hx.2]; simp [ht.1, ht.2.1.symm]
          · rw [← hx.2]
        exact (card_le_card hsub).trans card_image_le
  have hH1c : H1.card ≤ 2 * f * Fintype.card W := by
    rw [← card_univ]
    refine card_le_mul_card_image_of_maps_to (f := fun x => x.2.2) (t := univ)
      (fun _ _ => mem_univ _) _ ?_
    intro c _
    set Z : Finset W := if c ∈ X then Xᶜ else X with hZ
    have hsub : (H1.filter fun x => x.2.2 = c) ⊆
        (opairs (hgraph G k c Z).Adj).image fun p => (p.1, p.2, c) := by
      intro x hx
      rw [mem_filter, hH1, mem_filter, hT0, mem_filter] at hx
      obtain ⟨⟨⟨hxo, hs1⟩, hh, hs2⟩, hxc⟩ := hx
      have ht := (mem_otri G x).1 hxo
      rw [mem_image]
      refine ⟨(x.1, x.2.1), ?_, ?_⟩
      · simp only [opairs, mem_filter, mem_univ, true_and]
        show hrel G k c Z x.1 x.2.1
        rw [← hxc]
        refine ⟨ht.1, hh, ht.2.2.symm, ht.2.1.symm, ?_, ?_⟩
        · rw [hZ]; split_ifs with hc
          · rw [mem_compl]; rw [← hxc] at hc; tauto
          · rw [← hxc] at hc; tauto
        · rw [hZ]; split_ifs with hc
          · rw [mem_compl]; rw [← hxc] at hc; tauto
          · rw [← hxc] at hc; tauto
      · rw [← hxc]
    exact (card_le_card hsub).trans (card_image_le.trans (hgraph_bound G hk hf h c Z))
  have hk2 : 2 * k - 2 ≤ 2 * k := by omega
  have e1 : (2 * k - 2) * (intP G X).card ≤ 2 * k * (intP G X).card :=
    Nat.mul_le_mul_right _ hk2
  have e2 : (k - 1) * (intP G X).card ≤ k * (intP G X).card :=
    Nat.mul_le_mul_right _ (by omega)
  have e3 : 3 * (2 * f * Fintype.card W) = 6 * f * Fintype.card W := by ring
  have e4 : 15 * k * (intP G X).card = 3 * (2 * k * (intP G X).card) +
      3 * (2 * k * (intP G X).card) + 3 * (k * (intP G X).card) := by ring
  omega

end Part

section Cut
variable {W : Type} [Fintype W] [DecidableEq W]

lemma card_split {α : Type} [Fintype α] (q r : α → Prop) :
    (univ.filter q).card = (univ.filter fun x => q x ∧ r x).card +
      (univ.filter fun x => q x ∧ ¬ r x).card := by
  rw [← card_filter_add_card_filter_not (s := univ.filter q) r, filter_filter, filter_filter]

lemma card_swap (P : W → W → Prop) :
    (univ.filter fun p : W × W => P p.1 p.2).card =
      (univ.filter fun p : W × W => P p.2 p.1).card := by
  refine card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ <;> intro p hp <;> simp_all

/-- `e = i + 2 c` with `c = |X||Xᶜ| - missing`. -/
lemma e2_split (G : SimpleGraph W) (X : Finset W) :
    (opairs G.Adj).card + 2 * (missP G X).card = (intP G X).card + 2 * (X.card * Xᶜ.card) := by
  have a : (univ.filter fun p : W × W => G.Adj p.1 p.2).card =
      (univ.filter fun p : W × W => G.Adj p.1 p.2 ∧ (p.1 ∈ X ↔ p.2 ∈ X)).card +
      (univ.filter fun p : W × W => G.Adj p.1 p.2 ∧ ¬(p.1 ∈ X ↔ p.2 ∈ X)).card := by
    convert card_split (fun p : W × W => G.Adj p.1 p.2) (fun p => (p.1 ∈ X ↔ p.2 ∈ X))
  have b : (univ.filter fun p : W × W => G.Adj p.1 p.2 ∧ ¬(p.1 ∈ X ↔ p.2 ∈ X)).card =
      (univ.filter fun p : W × W => (G.Adj p.1 p.2 ∧ ¬(p.1 ∈ X ↔ p.2 ∈ X)) ∧ p.1 ∈ X).card +
      (univ.filter fun p : W × W => (G.Adj p.1 p.2 ∧ ¬(p.1 ∈ X ↔ p.2 ∈ X)) ∧ ¬ p.1 ∈ X).card := by
    convert card_split (fun p : W × W => G.Adj p.1 p.2 ∧ ¬(p.1 ∈ X ↔ p.2 ∈ X)) (fun p => p.1 ∈ X)
  have i0 : (intP G X).card =
      (univ.filter fun p : W × W => G.Adj p.1 p.2 ∧ (p.1 ∈ X ↔ p.2 ∈ X)).card := by
    unfold intP opairs; congr
  have o0 : (opairs G.Adj).card = (univ.filter fun p : W × W => G.Adj p.1 p.2).card := rfl
  have e1 : (univ.filter fun p : W × W => (G.Adj p.1 p.2 ∧ ¬(p.1 ∈ X ↔ p.2 ∈ X)) ∧ p.1 ∈ X).card
      = (univ.filter fun p : W × W => G.Adj p.1 p.2 ∧ p.1 ∈ X ∧ p.2 ∉ X).card :=
    congrArg Finset.card (filter_congr fun p _ => by tauto)
  have e2 : (univ.filter fun p : W × W => (G.Adj p.1 p.2 ∧ ¬(p.1 ∈ X ↔ p.2 ∈ X)) ∧ ¬ p.1 ∈ X).card
      = (univ.filter fun p : W × W => G.Adj p.1 p.2 ∧ p.1 ∉ X ∧ p.2 ∈ X).card :=
    congrArg Finset.card (filter_congr fun p _ => by tauto)
  have h2 : (univ.filter fun p : W × W => G.Adj p.1 p.2 ∧ p.1 ∈ X ∧ p.2 ∉ X).card +
      (missP G X).card = X.card * Xᶜ.card := by
    rw [← card_product, ← card_filter_add_card_filter_not (s := X ×ˢ Xᶜ) (fun p => G.Adj p.1 p.2)]
    congr 1
    · congr 1; ext p; simp [mem_product]; tauto
    · unfold missP; congr 1; ext p; simp [mem_product]; tauto
  have h3 : (univ.filter fun p : W × W => G.Adj p.1 p.2 ∧ p.1 ∉ X ∧ p.2 ∈ X).card =
      (univ.filter fun p : W × W => G.Adj p.1 p.2 ∧ p.1 ∈ X ∧ p.2 ∉ X).card := by
    refine card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      rw [G.adj_comm]; tauto
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      rw [G.adj_comm]; tauto
    · intro p _; rfl
    · intro p _; rfl
  omega

lemma intP_compl (G : SimpleGraph W) (X : Finset W) : intP G Xᶜ = intP G X := by
  ext p; simp only [mem_intP, mem_compl]; tauto

lemma missP_compl (G : SimpleGraph W) (X : Finset W) :
    (missP G Xᶜ).card = (missP G X).card := by
  unfold missP
  refine card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_compl, not_not,
      Prod.fst_swap, Prod.snd_swap] at hp ⊢
    rw [G.adj_comm]; tauto
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_compl, not_not,
      Prod.fst_swap, Prod.snd_swap] at hp ⊢
    rw [G.adj_comm]; tauto
  · intro p _; rfl
  · intro p _; rfl

/-- Internal pairs split off the pairs through `v`. -/
lemma intP_at (G : SimpleGraph W) (Y : Finset W) (v : W) :
    (intP G Y).card = (univ.filter fun p : W × W =>
        (G.Adj p.1 p.2 ∧ (p.1 ∈ Y ↔ p.2 ∈ Y)) ∧ p.1 ≠ v ∧ p.2 ≠ v).card +
      2 * (univ.filter fun w => G.Adj v w ∧ (v ∈ Y ↔ w ∈ Y)).card := by
  have a : (univ.filter fun p : W × W => G.Adj p.1 p.2 ∧ (p.1 ∈ Y ↔ p.2 ∈ Y)).card =
      (univ.filter fun p : W × W => (G.Adj p.1 p.2 ∧ (p.1 ∈ Y ↔ p.2 ∈ Y)) ∧ p.1 = v).card +
      (univ.filter fun p : W × W => (G.Adj p.1 p.2 ∧ (p.1 ∈ Y ↔ p.2 ∈ Y)) ∧ ¬ p.1 = v).card := by
    convert card_split (fun p : W × W => G.Adj p.1 p.2 ∧ (p.1 ∈ Y ↔ p.2 ∈ Y)) (fun p => p.1 = v)
  have b : (univ.filter fun p : W × W => (G.Adj p.1 p.2 ∧ (p.1 ∈ Y ↔ p.2 ∈ Y)) ∧ ¬ p.1 = v).card =
      (univ.filter fun p : W × W => ((G.Adj p.1 p.2 ∧ (p.1 ∈ Y ↔ p.2 ∈ Y)) ∧ ¬ p.1 = v) ∧
        p.2 = v).card +
      (univ.filter fun p : W × W => ((G.Adj p.1 p.2 ∧ (p.1 ∈ Y ↔ p.2 ∈ Y)) ∧ ¬ p.1 = v) ∧
        ¬ p.2 = v).card := by
    convert card_split (fun p : W × W => (G.Adj p.1 p.2 ∧ (p.1 ∈ Y ↔ p.2 ∈ Y)) ∧ ¬ p.1 = v)
      (fun p => p.2 = v)
  have i0 : (intP G Y).card =
      (univ.filter fun p : W × W => G.Adj p.1 p.2 ∧ (p.1 ∈ Y ↔ p.2 ∈ Y)).card := by
    unfold intP opairs; congr
  have e1 : (univ.filter fun p : W × W => (G.Adj p.1 p.2 ∧ (p.1 ∈ Y ↔ p.2 ∈ Y)) ∧ p.1 = v).card
      = (univ.filter fun w => G.Adj v w ∧ (v ∈ Y ↔ w ∈ Y)).card := by
    refine card_nbij' (fun p => p.2) (fun w => (v, w)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hp; subst h3; exact ⟨h1, h2⟩
    · intro w hw; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
      exact ⟨hw, trivial⟩
    · intro p hp; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
      obtain ⟨-, h3⟩ := hp; ext <;> simp [h3]
    · intro w _; rfl
  have e2 : (univ.filter fun p : W × W => ((G.Adj p.1 p.2 ∧ (p.1 ∈ Y ↔ p.2 ∈ Y)) ∧ ¬ p.1 = v) ∧
      p.2 = v).card = (univ.filter fun w => G.Adj v w ∧ (v ∈ Y ↔ w ∈ Y)).card := by
    refine card_nbij' (fun p => p.1) (fun w => (w, v)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      obtain ⟨⟨⟨h1, h2⟩, -⟩, h3⟩ := hp; subst h3; exact ⟨h1.symm, h2.symm⟩
    · intro w hw; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
      refine ⟨⟨⟨hw.1.symm, hw.2.symm⟩, fun h => ?_⟩, trivial⟩
      subst h; exact G.loopless.irrefl _ hw.1
    · intro p hp; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
      obtain ⟨-, h3⟩ := hp; ext <;> simp [h3]
    · intro w _; rfl
  have e3 : (univ.filter fun p : W × W => ((G.Adj p.1 p.2 ∧ (p.1 ∈ Y ↔ p.2 ∈ Y)) ∧ ¬ p.1 = v) ∧
      ¬ p.2 = v).card = (univ.filter fun p : W × W =>
        (G.Adj p.1 p.2 ∧ (p.1 ∈ Y ↔ p.2 ∈ Y)) ∧ p.1 ≠ v ∧ p.2 ≠ v).card :=
    congrArg Finset.card (filter_congr fun p _ => by tauto)
  omega

/-- Local optimality of a maximum cut. -/
lemma cut_local (G : SimpleGraph W) (X : Finset W)
    (hmin : ∀ Y : Finset W, (intP G X).card ≤ (intP G Y).card) {v : W} (hv : v ∈ X) :
    (univ.filter fun w => G.Adj v w ∧ w ∈ X).card ≤
      (univ.filter fun w => G.Adj v w ∧ w ∉ X).card := by
  have h1 := intP_at G X v
  have h2 := intP_at G (X.erase v) v
  have h3 := hmin (X.erase v)
  have e1 : (univ.filter fun p : W × W =>
        (G.Adj p.1 p.2 ∧ (p.1 ∈ X.erase v ↔ p.2 ∈ X.erase v)) ∧ p.1 ≠ v ∧ p.2 ≠ v).card =
      (univ.filter fun p : W × W =>
        (G.Adj p.1 p.2 ∧ (p.1 ∈ X ↔ p.2 ∈ X)) ∧ p.1 ≠ v ∧ p.2 ≠ v).card := by
    refine congrArg Finset.card (filter_congr fun p _ => ?_)
    constructor
    · rintro ⟨⟨ha, hi⟩, h1, h2⟩
      simp only [mem_erase, h1, h2, ne_eq, not_false_eq_true, true_and] at hi
      exact ⟨⟨ha, hi⟩, h1, h2⟩
    · rintro ⟨⟨ha, hi⟩, h1, h2⟩
      refine ⟨⟨ha, ?_⟩, h1, h2⟩
      simp only [mem_erase, h1, h2, ne_eq, not_false_eq_true, true_and]
      exact hi
  have e2 : (univ.filter fun w => G.Adj v w ∧ (v ∈ X ↔ w ∈ X)).card =
      (univ.filter fun w => G.Adj v w ∧ w ∈ X).card :=
    congrArg Finset.card (filter_congr fun w _ => by simp [hv])
  have e3 : (univ.filter fun w => G.Adj v w ∧ (v ∈ X.erase v ↔ w ∈ X.erase v)).card =
      (univ.filter fun w => G.Adj v w ∧ w ∉ X).card := by
    refine congrArg Finset.card (filter_congr fun w _ => ?_)
    constructor
    · rintro ⟨ha, hi⟩
      refine ⟨ha, fun hw => ?_⟩
      have hne : w ≠ v := fun h => by subst h; exact G.loopless.irrefl _ ha
      simp only [mem_erase, ne_eq, not_true_eq_false, false_and, false_iff] at hi
      exact hi ⟨hne, hw⟩
    · rintro ⟨ha, hw⟩
      refine ⟨ha, ?_⟩
      simp only [mem_erase, ne_eq, not_true_eq_false, false_and, false_iff, not_and]
      exact fun _ h => hw h
  omega

end Cut

section Stab
variable {W : Type} [Fintype W] [DecidableEq W]

/-- Pairs of a relation with a vertex cover, all neighbourhoods of cover vertices in `N`. -/
lemma opairs_cover_le (E : W → W → Prop) (C : Finset W) (hC : ∀ u v, E u v → u ∈ C ∨ v ∈ C)
    (D : ℕ) (hD : ∀ c ∈ C, ∃ N : Finset W, N.card ≤ D ∧ (∀ b, E c b → b ∈ N) ∧
      ∀ u, E u c → u ∈ N) :
    (opairs E).card ≤ C.card * (2 * D) := by
  refine (card_opairs_le_cover E C hC).trans ?_
  have hD' : ∀ c ∈ C, (univ.filter (E c)).card + (univ.filter fun u => E u c).card ≤ 2 * D := by
    intro c hc
    obtain ⟨N, hN, h1, h2⟩ := hD c hc
    have s1 : univ.filter (E c) ⊆ N := fun b hb => h1 b (mem_filter.1 hb).2
    have s2 : (univ.filter fun u => E u c) ⊆ N := fun b hb => h2 b (mem_filter.1 hb).2
    have := card_le_card s1
    have := card_le_card s2
    omega
  have := Finset.sum_le_card_nsmul C _ (2 * D) hD'
  simpa using this

lemma mem_opairs (E : W → W → Prop) (p : W × W) : p ∈ opairs E ↔ E p.1 p.2 := by
  simp [opairs]

lemma matching_part (G : SimpleGraph W) {k : ℕ} (hL : LF G k) (X : Finset W)
    (M : Finset (W × W)) (hM : IsMatR (fun a b => G.Adj a b ∧ a ∈ X ∧ b ∈ X) M) :
    M.card * Xᶜ.card ≤ (missP G X).card + (k - 1) * Xᶜ.card := by
  set S := (M ×ˢ Xᶜ).filter fun z : (W × W) × W => ¬ (G.Adj z.2 z.1.1 ∧ G.Adj z.2 z.1.2)
    with hS
  set Gd := (M ×ˢ Xᶜ).filter fun z : (W × W) × W => G.Adj z.2 z.1.1 ∧ G.Adj z.2 z.1.2
    with hGd
  have h1 : Gd.card + S.card = M.card * Xᶜ.card := by
    rw [← card_product]
    exact card_filter_add_card_filter_not _
  have h2 : Gd.card ≤ (k - 1) * Xᶜ.card := by
    refine card_le_mul_card_image_of_maps_to (f := Prod.snd) ?_ _ ?_
    · intro z hz
      rw [hGd, mem_filter, mem_product] at hz
      exact hz.1.2
    · intro y _
      have hlt : (M.filter fun p => G.Adj y p.1 ∧ G.Adj y p.2).card < k := by
        refine hL y _ ⟨fun p hp => ?_, fun p hp p' hp' hne =>
          hM.2 p (mem_filter.1 hp).1 p' (mem_filter.1 hp').1 hne⟩
        rw [mem_filter] at hp
        exact ⟨hp.2.1, hp.2.2, (hM.1 p hp.1).1⟩
      have hle : (Gd.filter fun z => z.2 = y).card ≤
          (M.filter fun p => G.Adj y p.1 ∧ G.Adj y p.2).card := by
        refine card_le_card_of_injOn Prod.fst ?_ ?_
        · intro z hz
          have hz' := mem_filter.1 (mem_coe.1 hz)
          obtain ⟨hz1, hz2⟩ := hz'
          rw [hGd, mem_filter, mem_product] at hz1
          rw [mem_coe, mem_filter]
          refine ⟨hz1.1.1, ?_⟩
          rw [← hz2]
          exact hz1.2
        · intro z hz z' hz' heq
          have e1 := (mem_filter.1 (mem_coe.1 hz)).2
          have e2 := (mem_filter.1 (mem_coe.1 hz')).2
          exact Prod.ext heq (e1.trans e2.symm)
      omega
  have h3 : S.card ≤ (missP G X).card := by
    refine card_le_card_of_injOn (fun z => (if G.Adj z.2 z.1.1 then z.1.2 else z.1.1, z.2)) ?_ ?_
    · intro z hz
      have hz' := mem_filter.1 (mem_coe.1 hz)
      obtain ⟨hz1, hbad⟩ := hz'
      rw [mem_product] at hz1
      obtain ⟨hpM, hyX⟩ := hz1
      obtain ⟨-, hX1, hX2⟩ := hM.1 _ hpM
      rw [mem_compl] at hyX
      rw [mem_coe]
      unfold missP
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      by_cases hA : G.Adj z.2 z.1.1
      · simp only [hA, if_true]
        exact ⟨hX2, hyX, fun hadj => hbad ⟨hA, hadj.symm⟩⟩
      · simp only [hA, if_false]
        exact ⟨hX1, hyX, fun hadj => hA hadj.symm⟩
    · intro z hz z' hz' heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨he1, he2⟩ := heq
      refine Prod.ext ?_ he2
      by_contra hne
      have hzM := (mem_product.1 (mem_filter.1 (mem_coe.1 hz)).1).1
      have hzM' := (mem_product.1 (mem_filter.1 (mem_coe.1 hz')).1).1
      obtain ⟨d1, d2, d3, d4⟩ := hM.2 _ hzM _ hzM' hne
      split_ifs at he1 <;> contradiction
  omega

lemma deg_in (G : SimpleGraph W) {k : ℕ} (hL : LF G k) (Y : Finset W)
    (hmin : ∀ Z : Finset W, (intP G Y).card ≤ (intP G Z).card) {v : W} (hv : v ∈ Y) :
    ((univ.filter fun w => G.Adj v w ∧ w ∈ Y).card - 2 * (k - 1)) *
      ((univ.filter fun w => G.Adj v w ∧ w ∈ Y).card - 2 * (k - 1)) ≤ (missP G Y).card := by
  have hcut := cut_local G Y hmin hv
  obtain ⟨C, hCc, hC⟩ := exists_cover
    (fun a b => G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧ a ∈ Y ∧ b ∉ Y) k
    (fun M hM => hL v M (IsMatR.mono (fun a b hab => ⟨hab.1, hab.2.1, hab.2.2.1⟩) hM))
  set NX := univ.filter fun w => G.Adj v w ∧ w ∈ Y with hNX
  set NY := univ.filter fun w => G.Adj v w ∧ w ∉ Y with hNY
  have hsub : (NX \ C) ×ˢ (NY \ C) ⊆ missP G Y := by
    rintro ⟨a, b⟩ hab
    rw [mem_product, mem_sdiff, mem_sdiff] at hab
    obtain ⟨⟨ha, haC⟩, hb, hbC⟩ := hab
    have ha' := (mem_filter.1 ha).2
    have hb' := (mem_filter.1 hb).2
    unfold missP
    rw [mem_filter]
    refine ⟨mem_univ _, ha'.2, hb'.2, fun hadj => ?_⟩
    rcases hC a b ⟨ha'.1, hb'.1, hadj, ha'.2, hb'.2⟩ with h1 | h1
    · exact haC h1
    · exact hbC h1
  have h1 := card_le_card hsub
  rw [card_product] at h1
  have e1 := le_card_sdiff C NX
  have e2 := le_card_sdiff C NY
  calc (NX.card - 2 * (k - 1)) * (NX.card - 2 * (k - 1)) ≤ (NX \ C).card * (NY \ C).card :=
        Nat.mul_le_mul (by omega) (by omega)
    _ ≤ _ := h1

lemma side_bound (G : SimpleGraph W) {k ν : ℕ} (hL : LF G k) (Y : Finset W)
    (hmin : ∀ Z : Finset W, (intP G Y).card ≤ (intP G Z).card)
    (hν : ∀ M, IsMatR (fun a b => G.Adj a b ∧ a ∈ Y ∧ b ∈ Y) M → M.card < ν) :
    (opairs fun a b => G.Adj a b ∧ a ∈ Y ∧ b ∈ Y).card ≤
      2 * (ν - 1) * (2 * (2 * (k - 1) + Nat.sqrt (missP G Y).card)) := by
  obtain ⟨C, hCc, hC⟩ := exists_cover _ ν hν
  refine (opairs_cover_le _ C hC _ ?_).trans (Nat.mul_le_mul_right _ hCc)
  intro c _
  by_cases hc : c ∈ Y
  · refine ⟨univ.filter fun w => G.Adj c w ∧ w ∈ Y, ?_, ?_, ?_⟩
    · have h1 := deg_in G hL Y hmin hc
      have h2 := Nat.le_sqrt.2 h1
      omega
    · intro b hb
      rw [mem_filter]
      exact ⟨mem_univ _, hb.1, hb.2.2⟩
    · intro u hu
      rw [mem_filter]
      exact ⟨mem_univ _, hu.1.symm, hu.2.1⟩
  · refine ⟨∅, by simp, fun b hb => absurd hb.2.1 hc, fun u hu => absurd hu.2.2 hc⟩

lemma ar1 (n d : ℕ) : (n - d) * d ≤ n ^ 2 / 4 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  rcases le_total d n with hd | hd
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [Nat.add_sub_cancel_left]
    zify
    nlinarith [sq_nonneg ((e : ℤ) - d)]
  · rw [Nat.sub_eq_zero_of_le hd]
    simp

lemma ar2 {n x B : ℕ} (hx : x ≤ n) (hq : n ^ 2 / 4 ≤ x * (n - x) + B * n) (hn : 8 * B + 8 ≤ n) :
    n ≤ 8 * x := by
  by_contra hc
  push Not at hc
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hx
  rw [Nat.add_sub_cancel_left] at hq
  have h4 := Nat.div_add_mod ((x + y) ^ 2) 4
  have h5 := Nat.mod_lt ((x + y) ^ 2) (show 4 > 0 by norm_num)
  have h6 : 7 * x < y := by omega
  generalize (x + y) ^ 2 / 4 = q at hq h4
  generalize (x + y) ^ 2 % 4 = rm at h4 h5
  zify at *
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ y - 7 * x by linarith)
    (show (0 : ℤ) ≤ 7 * y - x by linarith),
    mul_le_mul_of_nonneg_left hn (show (0 : ℤ) ≤ x + y by positivity)]

lemma ar3 {s c h C : ℕ} (hs : s * s ≤ c * (h + s) + C) : s ≤ c * h + c + C + 1 := by
  by_contra hc
  push Not at hc
  have h1 : (c * h + c + C + 2) * s ≤ s * s := Nat.mul_le_mul_right _ hc
  have h2 : 1 ≤ s := by omega
  have h3 := Nat.mul_le_mul_left (c * h) h2
  have h4 := Nat.mul_le_mul_left C h2
  nlinarith

lemma nbhd_bound (G : SimpleGraph W) {k : ℕ} (hL : LF G k) (hn : 0 < Fintype.card W) :
    ∃ A : Finset W, (intP G A).card + (opairs G.Adj).card ≤
      2 * (2 * (k - 1) * (2 * Fintype.card W)) + 2 * (Fintype.card W ^ 2 / 4) := by
  have : Nonempty W := Fintype.card_pos_iff.1 hn
  obtain ⟨x0, -, hx0⟩ := exists_max_image univ (fun v => (univ.filter (G.Adj v)).card)
    univ_nonempty
  obtain ⟨A, hA⟩ : ∃ A : Finset W, A = univ.filter (G.Adj x0) := ⟨_, rfl⟩
  refine ⟨A, ?_⟩
  set iA := univ.filter fun p : W × W => G.Adj p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∈ A with hiA
  set iB := univ.filter fun p : W × W => G.Adj p.1 p.2 ∧ p.1 ∉ A ∧ p.2 ∉ A with hiB
  set cAB := univ.filter fun p : W × W => G.Adj p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∉ A with hcAB
  set cBA := univ.filter fun p : W × W => G.Adj p.1 p.2 ∧ p.1 ∉ A ∧ p.2 ∈ A with hcBA
  set DB := univ.filter fun p : W × W => G.Adj p.1 p.2 ∧ p.1 ∉ A with hDB
  have f1 : (intP G A).card ≤ iA.card + iB.card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro p hp
    rw [mem_intP] at hp
    rw [mem_union]
    by_cases h1 : p.1 ∈ A
    · exact Or.inl (mem_filter.2 ⟨mem_univ _, hp.1, h1, hp.2.1 h1⟩)
    · exact Or.inr (mem_filter.2 ⟨mem_univ _, hp.1, h1, fun h2 => h1 (hp.2.2 h2)⟩)
  have f2 : (opairs G.Adj).card ≤ iA.card + iB.card + cAB.card + cBA.card := by
    have u1 := card_union_le (iA ∪ iB ∪ cAB) cBA
    have u2 := card_union_le (iA ∪ iB) cAB
    have u3 := card_union_le iA iB
    have : opairs G.Adj ⊆ iA ∪ iB ∪ cAB ∪ cBA := by
      intro p hp
      have hp' := (mem_filter.1 hp).2
      simp only [mem_union, hiA, hiB, hcAB, hcBA, mem_filter, mem_univ, true_and]
      tauto
    have := card_le_card this
    omega
  have f3 : cAB.card ≤ cBA.card := by
    refine card_le_card_of_injOn Prod.swap ?_ ?_
    · intro p hp
      have hp' := (mem_filter.1 (mem_coe.1 hp)).2
      rw [mem_coe, hcBA, mem_filter]
      exact ⟨mem_univ _, hp'.1.symm, hp'.2.2, hp'.2.1⟩
    · intro p _ p' _ he
      exact Prod.swap_injective he
  have f4 : iB.card + cBA.card ≤ DB.card := by
    rw [← card_filter_add_card_filter_not (s := DB) (fun p : W × W => p.2 ∈ A)]
    have s1 : iB ⊆ DB.filter fun p : W × W => ¬ p.2 ∈ A := by
      intro p hp
      have hp' := (mem_filter.1 hp).2
      rw [mem_filter, hDB, mem_filter]
      exact ⟨⟨mem_univ _, hp'.1, hp'.2.1⟩, hp'.2.2⟩
    have s2 : cBA ⊆ DB.filter fun p : W × W => p.2 ∈ A := by
      intro p hp
      have hp' := (mem_filter.1 hp).2
      rw [mem_filter, hDB, mem_filter]
      exact ⟨⟨mem_univ _, hp'.1, hp'.2.1⟩, hp'.2.2⟩
    have := card_le_card s1
    have := card_le_card s2
    omega
  have f5 : iA.card ≤ 2 * (k - 1) * (2 * Fintype.card W) := by
    obtain ⟨C, hCc, hC⟩ := exists_cover _ k (hL x0)
    have h1 := opairs_cover_le _ C hC (Fintype.card W)
      (fun c _ => ⟨univ, le_of_eq card_univ, fun b _ => mem_univ b, fun u _ => mem_univ u⟩)
    have h2 : iA ⊆ opairs fun a b => G.Adj x0 a ∧ G.Adj x0 b ∧ G.Adj a b := by
      intro p hp
      have hp' := (mem_filter.1 hp).2
      rw [mem_opairs]
      have a1 := hp'.2.1
      have a2 := hp'.2.2
      rw [hA, mem_filter] at a1 a2
      exact ⟨a1.2, a2.2, hp'.1⟩
    exact (card_le_card h2).trans (h1.trans (Nat.mul_le_mul_right _ hCc))
  have f6 : DB.card ≤ A.card * Aᶜ.card := by
    refine card_le_mul_card_image_of_maps_to (f := Prod.fst) ?_ _ ?_
    · intro p hp
      rw [mem_compl]
      exact (mem_filter.1 hp).2.2
    · intro b _
      rw [hA]
      refine le_trans ?_ (hx0 b (mem_univ b))
      refine card_le_card_of_injOn Prod.snd ?_ ?_
      · intro p hp
        have hp' := mem_filter.1 (mem_coe.1 hp)
        rw [mem_coe, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [← hp'.2]
        exact (mem_filter.1 hp'.1).2.1
      · intro p hp p' hp' he
        have e1 := (mem_filter.1 (mem_coe.1 hp)).2
        have e2 := (mem_filter.1 (mem_coe.1 hp')).2
        exact Prod.ext (e1.trans e2.symm) he
  have f7 : A.card * Aᶜ.card ≤ Fintype.card W ^ 2 / 4 := by
    rw [card_compl, mul_comm]
    exact ar1 _ _
  omega

lemma arA {t q f n E2 T C0 h : ℕ} (ht : 1 ≤ t)
    (hval : 6 * t * q + 6 * f * n ≤ 3 * t * E2 + T + 6 * C0) (hT : T ≤ 6 * h ^ 2 * n) :
    2 * q ≤ E2 + 2 * h ^ 2 * n + 2 * C0 := by
  have e1 : h ^ 2 * n ≤ t * (h ^ 2 * n) := Nat.le_mul_of_pos_left _ ht
  have e2 : C0 ≤ t * C0 := Nat.le_mul_of_pos_left _ ht
  have h1 : 3 * t * (2 * q) ≤ 3 * t * (E2 + 2 * h ^ 2 * n + 2 * C0) := by
    nlinarith [Nat.zero_le (f * n)]
  exact Nat.le_of_mul_le_mul_left h1 (by omega)

lemma arB {r iA E2 q h n C0 : ℕ} (hr : r ≤ iA) (hAb : iA + E2 ≤ 2 * (h * (2 * n)) + 2 * q)
    (hA2 : 2 * q ≤ E2 + 2 * h ^ 2 * n + 2 * C0) (hn : 0 < n) :
    r ≤ (4 * h + 2 * h ^ 2 + 2 * C0) * n := by
  have eC : C0 ≤ C0 * n := Nat.le_mul_of_pos_right _ hn
  linarith

lemma arKey {t k q f n E2 T C0 r m P : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hval : 6 * t * q + 6 * f * n ≤ 3 * t * E2 + T + 6 * C0)
    (hTP : T ≤ 6 * f * n + 15 * k * r) (hsplit : E2 + 2 * m = r + 2 * P) :
    q + m ≤ P + 3 * k * r + C0 := by
  have e3 : 3 * t + 15 * k ≤ 18 * t * k := by nlinarith
  have e4 : (3 * t + 15 * k) * r ≤ 18 * t * k * r := Nat.mul_le_mul_right _ e3
  have e2 : C0 ≤ t * C0 := Nat.le_mul_of_pos_left _ ht
  have e5 : 3 * t * (E2 + 2 * m) = 3 * t * (r + 2 * P) := by rw [hsplit]
  have h1 : 6 * t * (q + m) ≤ 6 * t * (P + 3 * k * r + C0) := by
    linarith
  exact Nat.le_of_mul_le_mul_left h1 (by omega)

lemma arC {m r q P k a1 n C0 : ℕ} (hkey : q + m ≤ P + 3 * k * r + C0) (hPq : P ≤ q)
    (hr : r ≤ a1 * n) (hn : 0 < n) :
    m ≤ (3 * k * a1 + C0) * n ∧ q ≤ P + (3 * k * a1 + C0) * n := by
  have eC : C0 ≤ C0 * n := Nat.le_mul_of_pos_right _ hn
  have hkr : 3 * k * r ≤ 3 * k * (a1 * n) := Nat.mul_le_mul_left _ hr
  constructor
  · linarith
  · linarith

lemma arM {M y m B n k : ℕ} (hk : 1 ≤ k) (h1 : M * y ≤ m + (k - 1) * y) (hm : m ≤ B * n)
    (hb : n ≤ 8 * y) (hy : 0 < y) : M < k + 8 * B := by
  have e1 : B * n ≤ B * (8 * y) := Nat.mul_le_mul_left _ hb
  have h2 : M * y ≤ (8 * B + (k - 1)) * y := by
    have : (8 * B + (k - 1)) * y = B * (8 * y) + (k - 1) * y := by ring
    omega
  have := Nat.le_of_mul_le_mul_right h2 hy
  omega

lemma arR {r S1 S2 ν h s : ℕ} (hrU : r ≤ S1 + S2) (hS1 : S1 ≤ 2 * (ν - 1) * (2 * (h + s)))
    (hS2 : S2 ≤ 2 * (ν - 1) * (2 * (h + s))) : r ≤ 8 * ν * (h + s) := by
  have e : 2 * (ν - 1) * (2 * (h + s)) ≤ 2 * ν * (2 * (h + s)) :=
    Nat.mul_le_mul_right _ (by omega)
  have : 8 * ν * (h + s) = 2 * (2 * ν * (2 * (h + s))) := by ring
  omega

lemma arS {s m k r C0 ν h : ℕ} (hsq : s * s ≤ m) (hm : m ≤ 3 * k * r + C0)
    (hr : r ≤ 8 * ν * (h + s)) : s * s ≤ 24 * k * ν * (h + s) + C0 := by
  have e : 3 * k * r ≤ 3 * k * (8 * ν * (h + s)) := Nat.mul_le_mul_left _ hr
  have : 3 * k * (8 * ν * (h + s)) = 24 * k * ν * (h + s) := by ring
  omega

lemma arF {r m k R0 C0 : ℕ} (hr : r ≤ R0) (hm : m ≤ 3 * k * r + C0) :
    r ≤ (3 * k + 1) * R0 + C0 ∧ m ≤ (3 * k + 1) * R0 + C0 ∧
      3 * k * r + C0 ≤ (3 * k + 1) * R0 + C0 := by
  have e : 3 * k * r ≤ 3 * k * R0 := Nat.mul_le_mul_left _ hr
  have : (3 * k + 1) * R0 = 3 * k * R0 + R0 := by ring
  omega

lemma rough_stab {k t f : ℕ} (hk : 3 ≤ k) (ht : 1 ≤ t) (hf : IsF k f) (C0 : ℕ) :
    ∃ β n₁ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W),
      n₁ ≤ Fintype.card W → LF G k →
      6 * t * (Fintype.card W ^ 2 / 4) + 6 * f * Fintype.card W ≤ val6 t G + 6 * C0 →
      ∃ X : Finset W, (intP G X).card ≤ β ∧ (missP G X).card ≤ β ∧
        Fintype.card W ^ 2 / 4 ≤ X.card * Xᶜ.card + β := by
  obtain ⟨h, hh⟩ : ∃ h, h = 2 * (k - 1) := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ a1, a1 = 4 * h + 2 * h ^ 2 + 2 * C0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 3 * k * a1 + C0 := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = k + 8 * B := ⟨_, rfl⟩
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = 24 * k * ν * h + 24 * k * ν + C0 + 1 := ⟨_, rfl⟩
  obtain ⟨R0, hR0⟩ : ∃ R0, R0 = 8 * ν * (h + s0) := ⟨_, rfl⟩
  refine ⟨(3 * k + 1) * R0 + C0, 8 * B + 8, ?_⟩
  intro W _ _ G hn hL hval
  unfold val6 at hval
  have hk1 : 1 ≤ k := by omega
  have hn0 : 0 < Fintype.card W := by omega
  have hT := tri_le_lin G hL
  rw [← hh] at hT
  have hA2 := arA ht hval hT
  obtain ⟨A, hAb⟩ := nbhd_bound G hL hn0
  rw [← hh] at hAb
  obtain ⟨X, -, hXmin⟩ := exists_min_image univ (fun Y : Finset W => (intP G Y).card)
    univ_nonempty
  have hmin : ∀ Y : Finset W, (intP G X).card ≤ (intP G Y).card := fun Y => hXmin Y (mem_univ _)
  have hr1 := arB (hmin A) hAb hA2 hn0
  rw [← ha1] at hr1
  have hkey := arKey ht hk1 hval (tri_le_part G hk1 hf hL X) (e2_split G X)
  have hc : Xᶜ.card = Fintype.card W - X.card := card_compl X
  have hcc := card_add_card_compl X
  have hPq : X.card * Xᶜ.card ≤ Fintype.card W ^ 2 / 4 := by
    rw [hc, mul_comm]
    exact ar1 _ _
  obtain ⟨hmB, hqB⟩ := arC hkey hPq hr1 hn0
  rw [← hB] at hmB hqB
  have hb1 : Fintype.card W ≤ 8 * X.card := by
    refine ar2 (card_le_univ X) ?_ (by omega)
    rw [← hc]
    exact hqB
  have hb2 : Fintype.card W ≤ 8 * Xᶜ.card := by
    refine ar2 (card_le_univ Xᶜ) ?_ (by omega)
    rw [show Fintype.card W - Xᶜ.card = X.card by omega, mul_comm]
    exact hqB
  have hνX : ∀ M, IsMatR (fun a b => G.Adj a b ∧ a ∈ X ∧ b ∈ X) M → M.card < ν := by
    intro M hM
    rw [hν]
    exact arM hk1 (matching_part G hL X M hM) hmB hb2 (by omega)
  have hνY : ∀ M, IsMatR (fun a b => G.Adj a b ∧ a ∈ Xᶜ ∧ b ∈ Xᶜ) M → M.card < ν := by
    intro M hM
    have h1 := matching_part G hL Xᶜ M hM
    rw [compl_compl, missP_compl] at h1
    rw [hν]
    exact arM hk1 h1 hmB hb1 (by omega)
  have hminc : ∀ Y : Finset W, (intP G Xᶜ).card ≤ (intP G Y).card := by
    intro Y
    rw [intP_compl]
    exact hmin Y
  have hS1 := side_bound G hL X hmin hνX
  have hS2 := side_bound G hL Xᶜ hminc hνY
  rw [missP_compl] at hS2
  rw [← hh] at hS1 hS2
  have hsub : intP G X ⊆ (opairs fun a b => G.Adj a b ∧ a ∈ X ∧ b ∈ X) ∪
      opairs fun a b => G.Adj a b ∧ a ∈ Xᶜ ∧ b ∈ Xᶜ := by
    intro p hp
    rw [mem_intP] at hp
    rw [mem_union, mem_opairs, mem_opairs, mem_compl, mem_compl]
    by_cases h1 : p.1 ∈ X
    · exact Or.inl ⟨hp.1, h1, hp.2.1 h1⟩
    · exact Or.inr ⟨hp.1, h1, fun h2 => h1 (hp.2.2 h2)⟩
  have hrU := (card_le_card hsub).trans (card_union_le _ _)
  have hrS := arR hrU hS1 hS2
  have hm : (missP G X).card ≤ 3 * k * (intP G X).card + C0 := by omega
  have hss := arS (Nat.sqrt_le (missP G X).card) hm hrS
  have hsle := ar3 hss
  rw [← hs0] at hsle
  have hrR : (intP G X).card ≤ R0 := by
    rw [hR0]
    exact hrS.trans (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨f1, f2, f3⟩ := arF hrR hm
  refine ⟨X, f1, f2, ?_⟩
  omega

end Stab
end
end OMA.P2605
namespace OMA.P2605
open Finset Classical SimpleGraph OMA.S_arxiv_2605_04783_c2

noncomputable section TSplit

/-- Indicator of a triangle on three ordered vertices. -/
def trI_B {n : ℕ} (G : SimpleGraph (Fin n)) (u v w : Fin n) : ℕ :=
  (if G.Adj u v then 1 else 0) * (if G.Adj v w then 1 else 0) * (if G.Adj u w then 1 else 0)

lemma trI_B_swap12 {n : ℕ} (G : SimpleGraph (Fin n)) (u v w : Fin n) :
    trI_B G u v w = trI_B G v u w := by
  unfold trI_B
  rw [show G.Adj v u ↔ G.Adj u v from adj_comm _ _ _]
  by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj v w <;> by_cases h3 : G.Adj u w <;>
    simp [h1, h2, h3]

lemma trI_B_swap23 {n : ℕ} (G : SimpleGraph (Fin n)) (u v w : Fin n) :
    trI_B G u v w = trI_B G u w v := by
  unfold trI_B
  rw [show G.Adj w v ↔ G.Adj v w from adj_comm _ _ _]
  by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj v w <;> by_cases h3 : G.Adj u w <;>
    simp [h1, h2, h3]

lemma trI_B_le {n : ℕ} (G : SimpleGraph (Fin n)) (u v w : Fin n) : trI_B G u v w ≤ 1 := by
  unfold trI_B
  by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj v w <;> by_cases h3 : G.Adj u w <;>
    simp [h1, h2, h3]

lemma trI_B_eq_one {n : ℕ} (G : SimpleGraph (Fin n)) {u v w : Fin n} (h : trI_B G u v w = 1) :
    G.Adj u v ∧ G.Adj v w ∧ G.Adj u w := by
  unfold trI_B at h
  by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj v w <;> by_cases h3 : G.Adj u w <;>
    simp_all

/-- A triple sum of the indicator. -/
def S3_B {n : ℕ} (G : SimpleGraph (Fin n)) (A B C : Finset (Fin n)) : ℕ :=
  ∑ u ∈ A, ∑ v ∈ B, ∑ w ∈ C, trI_B G u v w

lemma six_tri_B {n : ℕ} (G : SimpleGraph (Fin n)) :
    6 * #(G.cliqueFinset 3) = ∑ u, ∑ v, ∑ w, trI_B G u v w := by
  rw [otri_sum]; rfl

lemma split3_B {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :
    ∑ u, ∑ v, ∑ w, trI_B G u v w = S3_B G T T T + S3_B G T T Tᶜ + S3_B G T Tᶜ T +
      S3_B G T Tᶜ Tᶜ + S3_B G Tᶜ T T + S3_B G Tᶜ T Tᶜ + S3_B G Tᶜ Tᶜ T + S3_B G Tᶜ Tᶜ Tᶜ := by
  have e1 : ∀ h : Fin n → ℕ, ∑ i, h i = ∑ i ∈ T, h i + ∑ i ∈ Tᶜ, h i :=
    fun h => (sum_add_sum_compl T h).symm
  simp_rw [e1]
  simp only [sum_add_distrib, S3_B]
  ring

lemma S3_perm1_B {n : ℕ} (G : SimpleGraph (Fin n)) (A B C : Finset (Fin n)) :
    S3_B G A B C = S3_B G A C B := by
  unfold S3_B
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  exact trI_B_swap23 G u w v

lemma S3_perm2_B {n : ℕ} (G : SimpleGraph (Fin n)) (A B C : Finset (Fin n)) :
    S3_B G A B C = S3_B G B A C := by
  unfold S3_B
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  exact trI_B_swap12 G v u w

lemma card_compl_B {n : ℕ} (T : Finset (Fin n)) : (Tᶜ).card = n - T.card := by
  rw [card_compl, Fintype.card_fin]

/-- Sum over the complement written as a sum over the induced graph. -/
lemma sum_compl_sub_B {n : ℕ} (T : Finset (Fin n)) (h : Fin n → ℕ) :
    ∑ v ∈ Tᶜ, h v = ∑ v : ((Tᶜ : Finset (Fin n)) : Set (Fin n)), h v.1 :=
  sum_subtype (Tᶜ) (fun _ => Iff.rfl) h

lemma edges_GT_B {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :
    ∑ v ∈ Tᶜ, ∑ w ∈ Tᶜ, (if G.Adj v w then 1 else 0) =
      2 * #(G.induce ((Tᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset := by
  have h := two_edges_sum (G.induce ((Tᶜ : Finset (Fin n)) : Set (Fin n)))
  rw [sum_compl_sub_B]
  have e : ∀ v : ((Tᶜ : Finset (Fin n)) : Set (Fin n)), ∑ w ∈ Tᶜ, (if G.Adj v.1 w then 1 else 0) =
      ∑ w : ((Tᶜ : Finset (Fin n)) : Set (Fin n)), (if G.Adj v.1 w.1 then 1 else 0) :=
    fun v => sum_compl_sub_B T _
  rw [sum_congr rfl fun v _ => e v]
  convert h.symm using 4 with v _ w _
  exact Iff.rfl

lemma tri_GT_B {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :
    S3_B G Tᶜ Tᶜ Tᶜ = 6 * #((G.induce ((Tᶜ : Finset (Fin n)) : Set (Fin n))).cliqueFinset 3) := by
  have h := otri_sum (G.induce ((Tᶜ : Finset (Fin n)) : Set (Fin n)))
  rw [S3_B, sum_compl_sub_B]
  have e : ∀ u : ((Tᶜ : Finset (Fin n)) : Set (Fin n)), ∑ v ∈ Tᶜ, ∑ w ∈ Tᶜ, trI_B G u.1 v w =
      ∑ v : ((Tᶜ : Finset (Fin n)) : Set (Fin n)), ∑ w : ((Tᶜ : Finset (Fin n)) : Set (Fin n)),
        trI_B G u.1 v.1 w.1 := by
    intro u
    rw [sum_compl_sub_B]
    exact sum_congr rfl fun v _ => sum_compl_sub_B T _
  rw [sum_congr rfl fun u _ => e u]
  convert h.symm using 6 with u _ v _ w _
  unfold trI_B
  congr 1

lemma bTTT_B {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :
    S3_B G T T T ≤ T.card * (T.card - 1) * (T.card - 2) := by
  unfold S3_B
  have h1 : ∀ u ∈ T, ∑ v ∈ T, ∑ w ∈ T, trI_B G u v w ≤ (T.card - 1) * (T.card - 2) := by
    intro u hu
    have h2 : ∀ v ∈ T, ∑ w ∈ T, trI_B G u v w ≤ if u = v then 0 else T.card - 2 := by
      intro v hv
      by_cases huv : u = v
      · subst huv
        rw [if_pos rfl]
        refine le_of_eq (sum_eq_zero fun w _ => ?_)
        unfold trI_B; simp
      · rw [if_neg huv]
        calc ∑ w ∈ T, trI_B G u v w ≤ ∑ w ∈ (T.erase u).erase v, 1 := by
              rw [← sum_filter_add_sum_filter_not T (fun w => w ∈ (T.erase u).erase v)]
              have hz : ∑ w ∈ T.filter (fun w => w ∉ (T.erase u).erase v), trI_B G u v w = 0 := by
                refine sum_eq_zero fun w hw => ?_
                simp only [mem_filter, mem_erase, not_and, not_not] at hw
                obtain ⟨hwT, hw2⟩ := hw
                by_cases hwv : w = v
                · subst hwv; unfold trI_B; simp
                · by_cases hwu : w = u
                  · subst hwu; unfold trI_B; simp
                  · exact absurd hwT (hw2 hwv hwu)
              rw [hz, add_zero]
              refine (sum_le_sum fun w _ => trI_B_le G u v w).trans ?_
              rw [sum_const, sum_const]
              simp only [smul_eq_mul, mul_one]
              exact card_le_card fun w hw => by
                simp only [mem_filter] at hw; exact hw.2
          _ = T.card - 2 := by
              rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem, card_erase_of_mem hu]
              · omega
              · exact mem_erase.2 ⟨Ne.symm huv, hv⟩
    calc ∑ v ∈ T, ∑ w ∈ T, trI_B G u v w ≤ ∑ v ∈ T, (if u = v then 0 else T.card - 2) :=
          sum_le_sum h2
      _ = (T.card - 1) * (T.card - 2) := by
          rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul]
          congr 1
          rw [show T.filter (fun v => ¬ u = v) = T.erase u by
            ext w; simp [mem_erase, eq_comm, and_comm]]
          rw [card_erase_of_mem hu]
  calc ∑ u ∈ T, ∑ v ∈ T, ∑ w ∈ T, trI_B G u v w ≤ ∑ u ∈ T, (T.card - 1) * (T.card - 2) :=
        sum_le_sum h1
    _ = _ := by rw [sum_const, smul_eq_mul]; ring

/-- The bound for two vertices in `T`, as a triple sum. -/
lemma bTTO_B {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :
    S3_B G T T Tᶜ ≤ ∑ u ∈ T, ∑ v ∈ T, ∑ w ∈ Tᶜ, (if u = v then 0 else 1) := by
  unfold S3_B
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => sum_le_sum fun w _ => ?_
  by_cases huv : u = v
  · subst huv; unfold trI_B; simp
  · rw [if_neg huv]; exact trI_B_le G u v w

lemma bTTO_val_B {n : ℕ} (T : Finset (Fin n)) :
    ∑ u ∈ T, ∑ v ∈ T, ∑ w ∈ Tᶜ, (if u = v then 0 else 1) = T.card * (T.card - 1) * (n - T.card) := by
  have : ∀ u ∈ T, ∑ v ∈ T, ∑ w ∈ Tᶜ, (if u = v then 0 else 1) = (T.card - 1) * (n - T.card) := by
    intro u hu
    simp only [sum_const, card_compl_B, smul_eq_mul]
    rw [← mul_sum, mul_comm]
    congr 1
    rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one]
    rw [show T.filter (fun v => ¬ u = v) = T.erase u by
      ext w; simp [mem_erase, eq_comm, and_comm]]
    rw [card_erase_of_mem hu]
  rw [sum_congr rfl this, sum_const, smul_eq_mul]; ring

/-- The bound for one vertex in `T`, as a triple sum. -/
lemma bTOO_B {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :
    S3_B G T Tᶜ Tᶜ ≤ ∑ u ∈ T, ∑ v ∈ Tᶜ, ∑ w ∈ Tᶜ, (if G.Adj v w then 1 else 0) := by
  unfold S3_B
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => sum_le_sum fun w _ => ?_
  unfold trI_B
  by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj v w <;> by_cases h3 : G.Adj u w <;>
    simp [h1, h2, h3]

lemma split_le6_B (n : ℕ) (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :
    6 * #(G.cliqueFinset 3) = S3_B G T T T + 3 * S3_B G T T Tᶜ + 3 * S3_B G T Tᶜ Tᶜ +
      S3_B G Tᶜ Tᶜ Tᶜ := by
  rw [six_tri_B, split3_B]
  have e1 : S3_B G T Tᶜ T = S3_B G T T Tᶜ := S3_perm1_B G T Tᶜ T
  have e2 : S3_B G Tᶜ T T = S3_B G T T Tᶜ := by
    rw [S3_perm2_B, S3_perm1_B]
  have e3 : S3_B G Tᶜ T Tᶜ = S3_B G T Tᶜ Tᶜ := S3_perm2_B G Tᶜ T Tᶜ
  have e4 : S3_B G Tᶜ Tᶜ T = S3_B G T Tᶜ Tᶜ := by
    rw [S3_perm1_B, S3_perm2_B]
  rw [e1, e2, e3, e4]; ring

lemma tri_split (n : ℕ) (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :
    #(G.cliqueFinset 3) ≤ T.card.choose 3 + (n - T.card) * T.card.choose 2 +
      T.card * #(G.induce ((Tᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset +
      #((G.induce ((Tᶜ : Finset (Fin n)) : Set (Fin n))).cliqueFinset 3) := by
  have h6 := split_le6_B n G T
  have h1 := bTTT_B G T
  have h2 := (bTTO_B G T).trans (le_of_eq (bTTO_val_B T))
  have h3 := bTOO_B G T
  rw [sum_const, smul_eq_mul, edges_GT_B] at h3
  have h4 := tri_GT_B G T
  have c3 := choose3 T.card
  have c2 := choose2 T.card
  have : 6 * #(G.cliqueFinset 3) ≤ 6 * (T.card.choose 3 + (n - T.card) * T.card.choose 2 +
      T.card * #(G.induce ((Tᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset +
      #((G.induce ((Tᶜ : Finset (Fin n)) : Set (Fin n))).cliqueFinset 3)) := by
    rw [h6]
    nlinarith
  omega

lemma tri_split_eq (n : ℕ) (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (hn : T.card < n)
    (hGT : ∀ v, v ∉ T → ∃ w, w ∉ T ∧ G.Adj v w)
    (h : #(G.cliqueFinset 3) = T.card.choose 3 + (n - T.card) * T.card.choose 2 +
      T.card * #(G.induce ((Tᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset +
      #((G.induce ((Tᶜ : Finset (Fin n)) : Set (Fin n))).cliqueFinset 3)) :
    ∀ u ∈ T, ∀ v, u ≠ v → G.Adj u v := by
  have h6 := split_le6_B n G T
  have h1 := bTTT_B G T
  have h2 := bTTO_B G T
  have h2v := bTTO_val_B (n := n) T
  have h3 := bTOO_B G T
  have h3v : ∑ u ∈ T, ∑ v ∈ Tᶜ, ∑ w ∈ Tᶜ, (if G.Adj v w then 1 else 0) =
      T.card * (2 * #(G.induce ((Tᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset) := by
    rw [sum_const, smul_eq_mul, edges_GT_B]
  have h4 := tri_GT_B G T
  have c3 := choose3 T.card
  have c2 := choose2 T.card
  have eTTO : S3_B G T T Tᶜ = ∑ u ∈ T, ∑ v ∈ T, ∑ w ∈ Tᶜ, (if u = v then 0 else 1) := by
    nlinarith
  have eTOO : S3_B G T Tᶜ Tᶜ = ∑ u ∈ T, ∑ v ∈ Tᶜ, ∑ w ∈ Tᶜ, (if G.Adj v w then 1 else 0) := by
    nlinarith
  -- termwise equalities
  have tTTO : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ Tᶜ, trI_B G u v w = if u = v then 0 else 1 := by
    have l1 : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ Tᶜ, trI_B G u v w ≤ if u = v then 0 else 1 := by
      intro u _ v _ w _
      by_cases huv : u = v
      · subst huv; unfold trI_B; simp
      · rw [if_neg huv]; exact trI_B_le G u v w
    have q1 := (sum_eq_sum_iff_of_le (fun u hu => sum_le_sum fun v hv => sum_le_sum fun w hw =>
      l1 u hu v hv w hw)).1 eTTO
    intro u hu v hv w hw
    have q2 := (sum_eq_sum_iff_of_le (fun v hv => sum_le_sum fun w hw => l1 u hu v hv w hw)).1
      (q1 u hu)
    exact (sum_eq_sum_iff_of_le (fun w hw => l1 u hu v hv w hw)).1 (q2 v hv) w hw
  have tTOO : ∀ u ∈ T, ∀ v ∈ Tᶜ, ∀ w ∈ Tᶜ, trI_B G u v w = if G.Adj v w then 1 else 0 := by
    have l1 : ∀ u ∈ T, ∀ v ∈ Tᶜ, ∀ w ∈ Tᶜ, trI_B G u v w ≤ if G.Adj v w then 1 else 0 := by
      intro u _ v _ w _
      unfold trI_B
      by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj v w <;> by_cases h3 : G.Adj u w <;>
        simp [h1, h2, h3]
    have q1 := (sum_eq_sum_iff_of_le (fun u hu => sum_le_sum fun v hv => sum_le_sum fun w hw =>
      l1 u hu v hv w hw)).1 eTOO
    intro u hu v hv w hw
    have q2 := (sum_eq_sum_iff_of_le (fun v hv => sum_le_sum fun w hw => l1 u hu v hv w hw)).1
      (q1 u hu)
    exact (sum_eq_sum_iff_of_le (fun w hw => l1 u hu v hv w hw)).1 (q2 v hv) w hw
  intro u hu v huv
  by_cases hv : v ∈ T
  · obtain ⟨w, hw⟩ : (Tᶜ).Nonempty := by
      rw [← card_pos, card_compl_B]; omega
    have := tTTO u hu v hv w hw
    rw [if_neg huv] at this
    exact (trI_B_eq_one G this).1
  · obtain ⟨w, hw, hvw⟩ := hGT v hv
    have := tTOO u hu v (mem_compl.2 hv) w (mem_compl.2 hw)
    rw [if_pos hvw] at this
    exact (trI_B_eq_one G this).1

end TSplit

noncomputable section IsoJ

/-- Drop the empty left summand. -/
def dropL_B {Z : Type} : Fin 0 ⊕ Z → Z
  | .inl i => i.elim0
  | .inr z => z

lemma inr_dropL_B {Z : Type} (q : Fin 0 ⊕ Z) : Sum.inr (dropL_B q) = q := by
  rcases q with i | z
  · exact i.elim0
  · rfl

lemma join_rr_B (t s x y : ℕ) {a b : ℕ} (P : SimpleGraph (Fin a)) (Q : SimpleGraph (Fin b))
    (R : Finset (Fin a × Fin b)) (z z' : Fin x ⊕ Fin y) :
    (joinGraph t x y P Q R).Adj (.inr z) (.inr z') ↔ (joinGraph s x y P Q R).Adj (.inr z) (.inr z') := by
  rw [join_adj, join_adj]
  rcases z with u | u <;> rcases z' with v | v <;> exact Iff.rfl

lemma iso_join_T (n t x y : ℕ) {a b : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n))
    (P : SimpleGraph (Fin a)) (Q : SimpleGraph (Fin b)) (R : Finset (Fin a × Fin b))
    (hc : T.card = t) (hT : ∀ u ∈ T, ∀ v, u ≠ v → G.Adj u v)
    (φ : G.induce ((Tᶜ : Finset (Fin n)) : Set (Fin n)) ≃g joinGraph 0 x y P Q R) :
    Nonempty (G ≃g joinGraph t x y P Q R) := by
  let eT : T ≃ Fin t := T.equivFinOfCardEq hc
  have memc : ∀ v : Fin n, v ∉ T → v ∈ ((Tᶜ : Finset (Fin n)) : Set (Fin n)) := by
    intro v hv; simpa using hv
  have memc' : ∀ w : ((Tᶜ : Finset (Fin n)) : Set (Fin n)), w.1 ∉ T := by
    intro w; have := w.2; simpa using this
  let f : Fin n → Fin t ⊕ (Fin x ⊕ Fin y) := fun v =>
    if h : v ∈ T then Sum.inl (eT ⟨v, h⟩) else Sum.inr (dropL_B (φ ⟨v, memc v h⟩))
  let g : Fin t ⊕ (Fin x ⊕ Fin y) → Fin n := fun q => match q with
    | .inl i => (eT.symm i).1
    | .inr z => (φ.symm (Sum.inr z)).1
  have fin : ∀ v (h : v ∈ T), f v = Sum.inl (eT ⟨v, h⟩) := fun v h => dif_pos h
  have fout : ∀ v (h : v ∉ T), f v = Sum.inr (dropL_B (φ ⟨v, memc v h⟩)) := fun v h => dif_neg h
  have lf : ∀ v, g (f v) = v := by
    intro v
    by_cases h : v ∈ T
    · rw [fin v h]; simp [g]
    · rw [fout v h]
      change (φ.symm (Sum.inr (dropL_B (φ ⟨v, memc v h⟩)))).1 = v
      rw [inr_dropL_B, RelIso.symm_apply_apply]
  have rf : ∀ q, f (g q) = q := by
    intro q
    rcases q with i | z
    · change f (eT.symm i).1 = _
      rw [fin _ (eT.symm i).2]
      simp
    · change f (φ.symm (Sum.inr z)).1 = _
      rw [fout _ (memc' _)]
      have : (⟨(φ.symm (Sum.inr z)).1, memc _ (memc' _)⟩ : ((Tᶜ : Finset (Fin n)) : Set (Fin n))) =
          φ.symm (Sum.inr z) := rfl
      rw [this, RelIso.apply_symm_apply]
      rfl
  let e : Fin n ≃ Fin t ⊕ (Fin x ⊕ Fin y) := ⟨f, g, lf, rf⟩
  refine ⟨⟨e, ?_⟩⟩
  intro u v
  change (joinGraph t x y P Q R).Adj (f u) (f v) ↔ G.Adj u v
  by_cases hu : u ∈ T <;> by_cases hv : v ∈ T
  · rw [fin u hu, fin v hv, adj_ll]
    constructor
    · intro hne
      have huv : u ≠ v := by
        intro huv; subst huv; exact hne rfl
      exact hT u hu v huv
    · intro hadj heq
      have := congrArg Subtype.val (eT.injective heq)
      exact G.ne_of_adj hadj this
  · rw [fin u hu, fout v hv, adj_lr]
    simp only [true_iff]
    exact hT u hu v (fun h => hv (h ▸ hu))
  · rw [fout u hu, fin v hv, adj_rl]
    simp only [true_iff]
    exact (hT v hv u (fun h => hu (h ▸ hv))).symm
  · rw [fout u hu, fout v hv, join_rr_B t 0, inr_dropL_B, inr_dropL_B, φ.map_adj_iff]
    exact Iff.rfl

end IsoJ

noncomputable section FamB
variable {n : ℕ}

/-- Link relation of `v`. -/
def lk_B (G : SimpleGraph (Fin n)) (v : Fin n) (a b : Fin n) : Prop :=
  G.Adj v a ∧ G.Adj v b ∧ G.Adj a b

lemma mem_ends_iff_B {M : Finset (Fin n × Fin n)} {x : Fin n} :
    x ∈ ends M ↔ ∃ p ∈ M, p.1 = x ∨ p.2 = x := by
  unfold ends
  simp only [mem_union, mem_image]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨p, hp, Or.inl rfl⟩
    · exact ⟨p, hp, Or.inr rfl⟩
  · rintro ⟨p, hp, h | h⟩
    · exact Or.inl ⟨p, hp, h⟩
    · exact Or.inr ⟨p, hp, h⟩

/-- A family of vertex-disjoint friendship graphs, with centres `C`. -/
def Fam_B (G : SimpleGraph (Fin n)) (k : ℕ) (C : Finset (Fin n))
    (Mf : Fin n → Finset (Fin n × Fin n)) : Prop :=
  (∀ c ∈ C, IsMatR (lk_B G c) (Mf c) ∧ (Mf c).card = k) ∧
    (∀ c ∈ C, ∀ c' ∈ C, c ∉ ends (Mf c')) ∧
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ x ∈ ends (Mf c), x ∉ ends (Mf c'))

/-- The vertices used by a family. -/
def VS_B (C : Finset (Fin n)) (Mf : Fin n → Finset (Fin n × Fin n)) : Finset (Fin n) :=
  C ∪ C.biUnion fun c => ends (Mf c)

lemma sub_VS_B (C : Finset (Fin n)) (Mf : Fin n → Finset (Fin n × Fin n)) : C ⊆ VS_B C Mf :=
  subset_union_left

lemma ends_sub_VS_B {C : Finset (Fin n)} (Mf : Fin n → Finset (Fin n × Fin n)) {c : Fin n}
    (hc : c ∈ C) : ends (Mf c) ⊆ VS_B C Mf := by
  intro x hx
  exact mem_union_right _ (mem_biUnion.2 ⟨c, hc, hx⟩)

lemma card_VS_B {G : SimpleGraph (Fin n)} {k : ℕ} {C : Finset (Fin n)}
    {Mf : Fin n → Finset (Fin n × Fin n)} (h : Fam_B G k C Mf) :
    (VS_B C Mf).card ≤ (2 * k + 1) * C.card := by
  unfold VS_B
  refine (card_union_le _ _).trans ?_
  have : (C.biUnion fun c => ends (Mf c)).card ≤ C.card * (2 * k) := by
    refine card_biUnion_le_card_mul _ _ _ fun c hc => ?_
    have := card_ends_le (Mf c)
    rw [(h.1 c hc).2] at this
    exact this
  nlinarith

lemma not_mem_ends_self_B {G : SimpleGraph (Fin n)} {v : Fin n} {M : Finset (Fin n × Fin n)}
    (hM : IsMatR (lk_B G v) M) : v ∉ ends M := by
  intro hv
  obtain ⟨p, hp, h | h⟩ := mem_ends_iff_B.1 hv
  · exact (hM.1 p hp).1.ne h.symm
  · exact (hM.1 p hp).2.1.ne h.symm

lemma fam_empty_B (G : SimpleGraph (Fin n)) (k : ℕ) (Mf : Fin n → Finset (Fin n × Fin n)) :
    Fam_B G k ∅ Mf := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

lemma ext_B {G : SimpleGraph (Fin n)} {k : ℕ} {C : Finset (Fin n)}
    {Mf : Fin n → Finset (Fin n × Fin n)} (h : Fam_B G k C Mf) {v : Fin n}
    (hv : v ∉ VS_B C Mf) {M : Finset (Fin n × Fin n)} (hM : IsMatR (lk_B G v) M)
    (hcard : M.card = k) (hout : ∀ x ∈ ends M, x ∉ VS_B C Mf) :
    Fam_B G k (insert v C) (Function.update Mf v M) := by
  have hvC : v ∉ C := fun h' => hv (sub_VS_B C Mf h')
  have hne : ∀ c ∈ C, c ≠ v := fun c hc h' => hvC (h' ▸ hc)
  have upd : ∀ c ∈ C, Function.update Mf v M c = Mf c :=
    fun c hc => Function.update_of_ne (hne c hc) _ _
  have updv : Function.update Mf v M v = M := Function.update_self _ _ _
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro c hc0
    rcases mem_insert.1 hc0 with hcv | hc
    · rw [hcv, updv]; exact ⟨hM, hcard⟩
    · rw [upd c hc]; exact h1 c hc
  · intro c hc0 c' hc0'
    rcases mem_insert.1 hc0 with hcv | hc <;> rcases mem_insert.1 hc0' with hcv' | hc'
    · rw [hcv, hcv', updv]; exact not_mem_ends_self_B hM
    · rw [hcv, upd c' hc']; exact fun hx => hv (ends_sub_VS_B Mf hc' hx)
    · rw [hcv', updv]; exact fun hx => hout c hx (sub_VS_B C Mf hc)
    · rw [upd c' hc']; exact h2 c hc c' hc'
  · intro c hc0 c' hc0' hcc x hx
    rcases mem_insert.1 hc0 with hcv | hc <;> rcases mem_insert.1 hc0' with hcv' | hc'
    · exact absurd (hcv.trans hcv'.symm) hcc
    · rw [hcv, updv] at hx; rw [upd c' hc']
      exact fun hx' => hout x hx (ends_sub_VS_B Mf hc' hx')
    · rw [upd c hc] at hx; rw [hcv', updv]
      exact fun hx' => hout x hx' (ends_sub_VS_B Mf hc hx)
    · rw [upd c hc] at hx; rw [upd c' hc']; exact h3 c hc c' hc' hcc x hx

lemma pair_eq_B {G : SimpleGraph (Fin n)} {v : Fin n} {M : Finset (Fin n × Fin n)}
    (hM : IsMatR (lk_B G v) M) {p q : Fin n × Fin n} (hp : p ∈ M) (hq : q ∈ M)
    (h : p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) : p = q := by
  by_contra hpq
  obtain ⟨d1, d2, d3, d4⟩ := hM.2 p hp q hq hpq
  rcases h with h | h | h | h
  exacts [d1 h, d2 h, d3 h, d4 h]

lemma copy_B {G : SimpleGraph (Fin n)} {k t : ℕ} {C : Finset (Fin n)}
    {Mf : Fin n → Finset (Fin n × Fin n)} (h : Fam_B G k C Mf) (hC : C.card = t + 1) :
    ¬ (manyFk k t).Free G := by
  obtain ⟨h1, h2, h3⟩ := h
  let eC : Fin (t + 1) ≃ C := (C.equivFinOfCardEq hC).symm
  let c : Fin (t + 1) → Fin n := fun i => (eC i).1
  have hcC : ∀ i, c i ∈ C := fun i => (eC i).2
  have hcinj : Function.Injective c := fun i i' hii => eC.injective (Subtype.ext hii)
  let eM : ∀ i, Fin k ≃ Mf (c i) := fun i => ((Mf (c i)).equivFinOfCardEq (h1 _ (hcC i)).2).symm
  let pr : Fin (t + 1) → Fin k → Fin n × Fin n := fun i j => (eM i j).1
  have hpr : ∀ i j, pr i j ∈ Mf (c i) := fun i j => (eM i j).2
  have hprinj : ∀ i j j', pr i j = pr i j' → j = j' :=
    fun i j j' hjj => (eM i).injective (Subtype.ext hjj)
  have hlk : ∀ i j, lk_B G (c i) (pr i j).1 (pr i j).2 := fun i j => (h1 _ (hcC i)).1.1 _ (hpr i j)
  let g : Fin (t + 1) → Fin k × Bool → Fin n := fun i jb =>
    if jb.2 then (pr i jb.1).2 else (pr i jb.1).1
  let φ : Fin (t + 1) × Option (Fin k × Bool) → Fin n := fun x =>
    match x.2 with
    | none => c x.1
    | some jb => g x.1 jb
  have hφn : ∀ i, φ (i, none) = c i := fun i => rfl
  have hφs : ∀ i jb, φ (i, some jb) = g i jb := fun i jb => rfl
  have hg_ends : ∀ i jb, g i jb ∈ ends (Mf (c i)) := by
    intro i ⟨j, b⟩
    have := mem_ends (hpr i j)
    cases b
    · exact this.1
    · exact this.2
  have hadjc : ∀ i jb, G.Adj (c i) (g i jb) := by
    intro i ⟨j, b⟩
    cases b
    · exact (hlk i j).1
    · exact (hlk i j).2.1
  have hhomf : ∀ i p q, (friendship k).Adj p q → G.Adj (φ (i, p)) (φ (i, q)) := by
    intro i
    have key : ∀ p q : Option (Fin k × Bool), (p = none ∧ q ≠ none) ∨ (∃ j : Fin k,
        p = some (j, false) ∧ q = some (j, true)) → G.Adj (φ (i, p)) (φ (i, q)) := by
      rintro p q (⟨rfl, hq⟩ | ⟨j, rfl, rfl⟩)
      · obtain ⟨jb, rfl⟩ := Option.ne_none_iff_exists'.1 hq
        rw [hφn, hφs]; exact hadjc i jb
      · rw [hφs, hφs]; exact (hlk i j).2.2
    intro p q hpq
    rw [friendship, fromRel_adj] at hpq
    rcases hpq with ⟨_, h' | h'⟩
    · exact key p q h'
    · exact (key q p h').symm
  have hhom : ∀ u w, (manyFk k t).Adj u w → G.Adj (φ u) (φ w) := by
    rintro ⟨i, p⟩ ⟨i', q⟩ huw
    rw [manyFk, fromRel_adj] at huw
    rcases huw with ⟨_, ⟨hii, hpq⟩ | ⟨hii, hpq⟩⟩
    · simp only at hii hpq; subst hii; exact hhomf _ p q hpq
    · simp only at hii hpq; subst hii; exact (hhomf _ q p hpq).symm
  have hφ : Function.Injective φ := by
    rintro ⟨i, p⟩ ⟨i', q⟩ hpq
    rcases p with _ | jb <;> rcases q with _ | jb'
    · rw [hφn, hφn] at hpq; rw [hcinj hpq]
    · rw [hφn, hφs] at hpq
      exact absurd (hpq ▸ hg_ends i' jb') (h2 _ (hcC i) _ (hcC i'))
    · rw [hφs, hφn] at hpq
      exact absurd (hpq.symm ▸ hg_ends i jb) (h2 _ (hcC i') _ (hcC i))
    · rw [hφs, hφs] at hpq
      have hii : i = i' := by
        by_contra hii
        exact h3 _ (hcC i) _ (hcC i') (hcinj.ne hii) _ (hg_ends i jb) (hpq ▸ hg_ends i' jb')
      subst hii
      obtain ⟨j, b⟩ := jb
      obtain ⟨j', b'⟩ := jb'
      have hM := (h1 _ (hcC i)).1
      have hp12 : ∀ j, (pr i j).1 ≠ (pr i j).2 := fun j => (hlk i j).2.2.ne
      have hjj : pr i j = pr i j' := by
        refine pair_eq_B hM (hpr i j) (hpr i j') ?_
        simp only [g] at hpq
        cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] at hpq <;>
          simp [hpq]
      have := hprinj i j j' hjj
      subst this
      simp only [g] at hpq
      cases b <;> cases b'
      · rfl
      · simp only [Bool.false_eq_true, if_false, if_true] at hpq; exact absurd hpq (hp12 j)
      · simp only [Bool.false_eq_true, if_false, if_true] at hpq; exact absurd hpq.symm (hp12 j)
      · rfl
  exact fun hfree => hfree ⟨⟨⟨φ, fun {u w} huw => hhom u w huw⟩, hφ⟩⟩

end FamB

noncomputable section GreedyB
variable {n : ℕ}

/-- Number of ordered link pairs of `v`. -/
def Lk_B (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := (opairs (lk_B G v)).card

lemma card_filter_fst_B (F : Finset (Fin n)) :
    ((univ : Finset (Fin n × Fin n)).filter fun p => p.1 ∈ F).card ≤ F.card * n := by
  calc _ ≤ (F ×ˢ (univ : Finset (Fin n))).card := card_le_card fun p hp => by
          simp only [mem_filter, mem_univ, true_and] at hp; simp [hp]
    _ = F.card * n := by simp [card_product]

lemma card_filter_snd_B (F : Finset (Fin n)) :
    ((univ : Finset (Fin n × Fin n)).filter fun p => p.2 ∈ F).card ≤ F.card * n := by
  calc _ ≤ ((univ : Finset (Fin n)) ×ˢ F).card := card_le_card fun p hp => by
          simp only [mem_filter, mem_univ, true_and] at hp; simp [hp]
    _ = F.card * n := by simp [card_product, mul_comm]

lemma exists_mat_B {G : SimpleGraph (Fin n)} {k : ℕ} (v : Fin n) (F : Finset (Fin n))
    (h : (2 * F.card + 2 * (2 * (k - 1))) * n < Lk_B G v) :
    ∃ M, IsMatR (lk_B G v) M ∧ M.card = k ∧ ∀ x ∈ ends M, x ∉ F := by
  by_contra hno
  push Not at hno
  let E' : Fin n → Fin n → Prop := fun a b => lk_B G v a b ∧ a ∉ F ∧ b ∉ F
  have hlt : ∀ M, IsMatR E' M → M.card < k := by
    intro M hM
    by_contra hk
    push Not at hk
    obtain ⟨M1, hM1, hc1⟩ := exists_subset_card_eq hk
    obtain ⟨x, hx, hxF⟩ := hno M1 ((hM.subset hM1).mono fun a b hab => hab.1) hc1
    obtain ⟨p, hp, hpx | hpx⟩ := mem_ends_iff_B.1 hx
    · exact (hM.1 p (hM1 hp)).2.1 (hpx ▸ hxF)
    · exact (hM.1 p (hM1 hp)).2.2 (hpx ▸ hxF)
  obtain ⟨C, hC, hcov⟩ := exists_cover E' k hlt
  have h1 := card_opairs_le_cover E' C hcov
  have h12 : (opairs E').card ≤ C.card * (2 * n) := by
    refine h1.trans ?_
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun c _ => ?_
    rw [show 2 * n = n + n by ring]
    exact add_le_add ((card_le_univ _).trans (le_of_eq (Fintype.card_fin n)))
      ((card_le_univ _).trans (le_of_eq (Fintype.card_fin n)))
  have hsub : opairs (lk_B G v) ⊆ opairs E' ∪
      ((univ.filter fun p : Fin n × Fin n => p.1 ∈ F) ∪ univ.filter fun p => p.2 ∈ F) := by
    intro p hp
    simp only [opairs, mem_filter, mem_univ, true_and] at hp
    by_cases h1 : p.1 ∈ F
    · exact mem_union_right _ (mem_union_left _ (by simp [h1]))
    · by_cases h2 : p.2 ∈ F
      · exact mem_union_right _ (mem_union_right _ (by simp [h2]))
      · exact mem_union_left _ (by simp [opairs, E', hp, h1, h2])
  have h3 := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have h6 := card_filter_fst_B F
  have h7 := card_filter_snd_B F
  unfold Lk_B at h
  have : C.card * (2 * n) ≤ 2 * (k - 1) * (2 * n) := Nat.mul_le_mul_right _ hC
  have h8 : (opairs (lk_B G v)).card ≤ C.card * (2 * n) + (F.card * n + F.card * n) :=
    h3.trans (add_le_add h12 (add_le_add h6 h7))
  nlinarith

lemma VS_insert_B (C : Finset (Fin n)) (Mf : Fin n → Finset (Fin n × Fin n)) {a : Fin n}
    (ha : a ∉ C) (M : Finset (Fin n × Fin n)) :
    VS_B (insert a C) (Function.update Mf a M) ⊆ insert a (VS_B C Mf ∪ ends M) := by
  intro x hx
  unfold VS_B at hx
  rcases mem_union.1 hx with hx | hx
  · rcases mem_insert.1 hx with rfl | hx
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_left _ (sub_VS_B C Mf hx))
  · obtain ⟨c, hc, hxc⟩ := mem_biUnion.1 hx
    rcases mem_insert.1 hc with rfl | hc
    · rw [Function.update_self] at hxc
      exact mem_insert_of_mem (mem_union_right _ hxc)
    · have hne : c ≠ a := fun h' => ha (h' ▸ hc)
      rw [Function.update_of_ne hne] at hxc
      exact mem_insert_of_mem (mem_union_left _ (ends_sub_VS_B Mf hc hxc))

lemma greedy_B (G : SimpleGraph (Fin n)) (k : ℕ) (C0 : Finset (Fin n)) :
    ∀ (C : Finset (Fin n)) (Mf : Fin n → Finset (Fin n × Fin n)) (B : ℕ), Fam_B G k C Mf →
      Disjoint C0 (VS_B C Mf) → (VS_B C Mf).card + (2 * k + 1) * C0.card ≤ B →
      (∀ v ∈ C0, (2 * B + 2 * (2 * (k - 1))) * n < Lk_B G v) →
      ∃ Mf', Fam_B G k (C ∪ C0) Mf' := by
  induction C0 using Finset.induction_on with
  | empty => intro C Mf B hF _ _ _; exact ⟨Mf, by simpa using hF⟩
  | insert a s has ih =>
    intro C Mf B hF hdis hB hheavy
    have haV : a ∉ VS_B C Mf := disjoint_left.1 hdis (mem_insert_self a s)
    have hsV : Disjoint s (VS_B C Mf) := disjoint_of_subset_left (subset_insert a s) hdis
    have hcs : (insert a s).card = s.card + 1 := card_insert_of_notMem has
    set F := VS_B C Mf ∪ s with hFdef
    have hFc : F.card ≤ (VS_B C Mf).card + s.card := card_union_le _ _
    have hFB : F.card ≤ B := by nlinarith
    have hLa := hheavy a (mem_insert_self a s)
    have hmono : (2 * F.card + 2 * (2 * (k - 1))) * n ≤ (2 * B + 2 * (2 * (k - 1))) * n :=
      Nat.mul_le_mul_right _ (by omega)
    obtain ⟨M, hM, hMc, hMF⟩ := exists_mat_B (G := G) a F (lt_of_le_of_lt hmono hLa)
    have hout : ∀ x ∈ ends M, x ∉ VS_B C Mf := fun x hx hxV => hMF x hx (mem_union_left _ hxV)
    have hF1 := ext_B hF haV hM hMc hout
    have haC : a ∉ C := fun h' => haV (sub_VS_B C Mf h')
    have hsub := VS_insert_B C Mf haC M
    have hdis1 : Disjoint s (VS_B (insert a C) (Function.update Mf a M)) := by
      refine disjoint_left.2 fun x hxs hxV => ?_
      rcases mem_insert.1 (hsub hxV) with rfl | hx
      · exact has hxs
      · rcases mem_union.1 hx with hx | hx
        · exact disjoint_left.1 hsV hxs hx
        · exact hMF x hx (mem_union_right _ hxs)
    have hc1 : (VS_B (insert a C) (Function.update Mf a M)).card ≤ (VS_B C Mf).card + 2 * k + 1 := by
      refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
      have := card_union_le (VS_B C Mf) (ends M)
      have := card_ends_le M
      omega
    obtain ⟨Mf', hMf'⟩ := ih (insert a C) (Function.update Mf a M) B hF1 hdis1
      (by nlinarith) (fun v hv => hheavy v (mem_insert_of_mem hv))
    refine ⟨Mf', ?_⟩
    rw [insert_union, ← union_insert] at hMf'
    exact hMf'

/-- Link pairs of `v` inside `U`. -/
def lkU_B (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (v : Fin n) (a b : Fin n) : Prop :=
  a ∈ U ∧ b ∈ U ∧ lk_B G v a b

/-- Every vertex of `U` has fewer than `k` disjoint link edges inside `U`. -/
def LFU_B (G : SimpleGraph (Fin n)) (k : ℕ) (U : Finset (Fin n)) : Prop :=
  ∀ v ∈ U, ∀ M, IsMatR (lkU_B G U v) M → M.card < k

lemma exists_S_B {G : SimpleGraph (Fin n)} {k t : ℕ} (hfree : (manyFk k t).Free G) :
    ∃ S : Finset (Fin n), S.card ≤ (2 * k + 1) * (t + 1) ∧ LFU_B G k Sᶜ := by
  have key : ∀ j : ℕ, (∃ S : Finset (Fin n), S.card ≤ (2 * k + 1) * j ∧ LFU_B G k Sᶜ) ∨
      ∃ C Mf, Fam_B G k C Mf ∧ C.card = j := by
    intro j
    induction j with
    | zero => exact Or.inr ⟨∅, fun _ => ∅, fam_empty_B G k _, rfl⟩
    | succ j ih =>
      rcases ih with ⟨S, hS, hL⟩ | ⟨C, Mf, hF, hc⟩
      · exact Or.inl ⟨S, hS.trans (Nat.mul_le_mul_left _ (Nat.le_succ j)), hL⟩
      · by_cases hL : LFU_B G k (VS_B C Mf)ᶜ
        · refine Or.inl ⟨VS_B C Mf, ?_, hL⟩
          have := card_VS_B hF
          rw [hc] at this
          exact this.trans (Nat.mul_le_mul_left _ (Nat.le_succ j))
        · unfold LFU_B at hL
          push Not at hL
          obtain ⟨v, hv, M, hM, hkM⟩ := hL
          obtain ⟨M1, hM1, hc1⟩ := exists_subset_card_eq hkM
          have hvV : v ∉ VS_B C Mf := mem_compl.1 hv
          have hM1' : IsMatR (lk_B G v) M1 := (hM.subset hM1).mono fun a b hab => hab.2.2
          have hout : ∀ x ∈ ends M1, x ∉ VS_B C Mf := by
            intro x hx
            obtain ⟨p, hp, hpx | hpx⟩ := mem_ends_iff_B.1 hx
            · exact hpx ▸ mem_compl.1 (hM.1 p (hM1 hp)).1
            · exact hpx ▸ mem_compl.1 (hM.1 p (hM1 hp)).2.1
          have hvC : v ∉ C := fun h' => hvV (sub_VS_B C Mf h')
          refine Or.inr ⟨insert v C, Function.update Mf v M1, ext_B hF hvV hM1' hc1 hout, ?_⟩
          rw [card_insert_of_notMem hvC, hc]
  rcases key (t + 1) with h | ⟨C, Mf, hF, hc⟩
  · exact h
  · exact absurd hfree (copy_B hF hc)

end GreedyB

noncomputable section CountB
variable {n : ℕ}

lemma sum3_le_univ_B (f : Fin n → Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    ∑ p ∈ U, ∑ q ∈ U, ∑ r ∈ U, f p q r ≤ ∑ p, ∑ q, ∑ r, f p q r := by
  refine (sum_le_sum fun p _ => sum_le_sum fun q _ =>
    sum_le_sum_of_subset (subset_univ U)).trans ?_
  refine (sum_le_sum fun p _ => sum_le_sum_of_subset (subset_univ U)).trans ?_
  exact sum_le_sum_of_subset (subset_univ U)

lemma pm1_B (f : Fin n → Fin n → Fin n → ℕ) :
    ∑ p, ∑ q, ∑ r, f p r q = ∑ p, ∑ q, ∑ r, f p q r :=
  sum_congr rfl fun p _ => sum_comm

lemma pm2_B (f : Fin n → Fin n → Fin n → ℕ) :
    ∑ p, ∑ q, ∑ r, f q p r = ∑ p, ∑ q, ∑ r, f p q r :=
  sum_comm

lemma pm3_B (f : Fin n → Fin n → Fin n → ℕ) :
    ∑ p, ∑ q, ∑ r, f q r p = ∑ p, ∑ q, ∑ r, f p q r := by
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_comm

lemma pm4_B (f : Fin n → Fin n → Fin n → ℕ) :
    ∑ p, ∑ q, ∑ r, f r p q = ∑ p, ∑ q, ∑ r, f p q r := by
  rw [← pm3_B]

lemma pm5_B (f : Fin n → Fin n → Fin n → ℕ) :
    ∑ p, ∑ q, ∑ r, f r q p = ∑ p, ∑ q, ∑ r, f p q r :=
  (pm1_B (fun a b c => f b c a)).trans (pm3_B f)

/-- Directed two-paths through covers. -/
def P2_B (C : Fin n → Finset (Fin n)) (x y z : Fin n) : ℕ :=
  if y ∈ C x ∧ z ∈ C y then 1 else 0

end CountB

noncomputable section LinB
variable {n : ℕ}

lemma sum_P2_B (C : Fin n → Finset (Fin n)) (K : ℕ) (hC : ∀ u, (C u).card ≤ K) :
    ∑ p, ∑ q, ∑ r, P2_B C p q r ≤ n * (K * K) := by
  have h1 : ∀ p q, ∑ r, P2_B C p q r ≤ if q ∈ C p then K else 0 := by
    intro p q
    by_cases hq : q ∈ C p
    · simp only [P2_B, hq, true_and, if_true]
      rw [sum_boole]
      refine le_trans (card_le_card fun r hr => ?_) (hC q)
      simpa using hr
    · simp [P2_B, hq]
  have h2 : ∀ p, ∑ q, (if q ∈ C p then K else 0) ≤ K * K := by
    intro p
    rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ (le_trans (card_le_card fun q hq => ?_) (hC p))
    simpa using hq
  calc ∑ p, ∑ q, ∑ r, P2_B C p q r ≤ ∑ p : Fin n, K * K :=
        sum_le_sum fun p _ => (sum_le_sum fun q _ => h1 p q).trans (h2 p)
    _ = n * (K * K) := by simp

lemma tri_lin_B (G : SimpleGraph (Fin n)) {k : ℕ} (hk : 1 ≤ k) (U : Finset (Fin n))
    (hU : LFU_B G k U) : S3_B G U U U ≤ 6 * (n * (2 * (k - 1) * (2 * (k - 1)))) := by
  let E : Fin n → Fin n → Fin n → Prop := fun u a b => u ∈ U ∧ lkU_B G U u a b
  have hE : ∀ u, ∀ M, IsMatR (E u) M → M.card < k := by
    intro u M hM
    by_cases hu : u ∈ U
    · exact hU u hu M (hM.mono fun a b hab => hab.2)
    · have : M = ∅ := eq_empty_of_forall_notMem fun p hp => hu (hM.1 p hp).1
      rw [this, card_empty]; omega
  choose C hC hcov using fun u => exists_cover (E u) k (hE u)
  have hpt : ∀ p ∈ U, ∀ q ∈ U, ∀ r ∈ U, trI_B G p q r ≤ P2_B C p q r + P2_B C p r q +
      P2_B C q p r + P2_B C q r p + P2_B C r p q + P2_B C r q p := by
    intro p hp q hq r hr
    rcases Nat.eq_zero_or_pos (trI_B G p q r) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · have h1 : trI_B G p q r = 1 := le_antisymm (trI_B_le G p q r) hpos
      obtain ⟨apq, aqr, apr⟩ := trI_B_eq_one G h1
      have c1 := hcov p q r ⟨hp, hq, hr, apq, apr, aqr⟩
      have c2 := hcov q p r ⟨hq, hp, hr, apq.symm, aqr, apr⟩
      have c3 := hcov r p q ⟨hr, hp, hq, apr.symm, aqr.symm, apq⟩
      have : P2_B C p q r = 1 ∨ P2_B C p r q = 1 ∨ P2_B C q p r = 1 ∨ P2_B C q r p = 1 ∨
          P2_B C r p q = 1 ∨ P2_B C r q p = 1 := by
        rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rcases c3 with c3 | c3 <;>
          simp [P2_B, c1, c2, c3]
      rw [h1]
      rcases this with h | h | h | h | h | h <;> omega
  have hK : ∀ u, (C u).card ≤ 2 * (k - 1) := hC
  have hs := sum_P2_B C (2 * (k - 1)) hK
  calc S3_B G U U U ≤ ∑ p ∈ U, ∑ q ∈ U, ∑ r ∈ U, (P2_B C p q r + P2_B C p r q +
      P2_B C q p r + P2_B C q r p + P2_B C r p q + P2_B C r q p) :=
        sum_le_sum fun p hp => sum_le_sum fun q hq => sum_le_sum fun r hr => hpt p hp q hq r hr
    _ ≤ ∑ p, ∑ q, ∑ r, (P2_B C p q r + P2_B C p r q +
      P2_B C q p r + P2_B C q r p + P2_B C r p q + P2_B C r q p) := sum3_le_univ_B _ U
    _ = 6 * ∑ p, ∑ q, ∑ r, P2_B C p q r := by
        simp only [sum_add_distrib]
        rw [pm1_B (P2_B C), pm2_B (P2_B C), pm3_B (P2_B C), pm4_B (P2_B C), pm5_B (P2_B C)]
        ring
    _ ≤ 6 * (n * (2 * (k - 1) * (2 * (k - 1)))) := Nat.mul_le_mul_left _ hs

/-- Ordered edges inside `U`. -/
def IU_B (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) : ℕ :=
  ∑ a ∈ U, ∑ b ∈ U, if G.Adj a b then 1 else 0

lemma edges_lin_B (G : SimpleGraph (Fin n)) {k : ℕ} (U : Finset (Fin n))
    (hU : LFU_B G k U) : 2 * IU_B G U ≤ n ^ 2 + 4 * (2 * (k - 1)) * n := by
  rcases U.eq_empty_or_nonempty with hU0 | hne
  · simp [IU_B, hU0]
  let d : Fin n → ℕ := fun a => ∑ b ∈ U, if G.Adj a b then 1 else 0
  obtain ⟨x, hx, hmax⟩ := U.exists_max_image d hne
  set A0 := U.filter (G.Adj x) with hA0
  set B0 := U.filter (fun b => ¬ G.Adj x b) with hB0
  have hdx : d x = A0.card := by
    simp only [d]; rw [sum_boole, Nat.cast_id, hA0]
  have hAB : A0.card + B0.card = U.card := card_filter_add_card_filter_not _
  have hUn : U.card ≤ n := (card_le_univ U).trans (le_of_eq (Fintype.card_fin n))
  have hA0U : A0 ⊆ U := filter_subset _ _
  have hB0U : B0 ⊆ U := filter_subset _ _
  have hsplit : ∀ g : Fin n → ℕ, ∑ b ∈ U, g b = ∑ b ∈ A0, g b + ∑ b ∈ B0, g b :=
    fun g => (sum_filter_add_sum_filter_not U (G.Adj x) g).symm
  have hI : IU_B G U = ∑ a ∈ A0, ∑ b ∈ A0, (if G.Adj a b then 1 else 0) +
      ∑ a ∈ B0, ∑ b ∈ A0, (if G.Adj a b then 1 else 0) +
      ∑ a ∈ U, ∑ b ∈ B0, (if G.Adj a b then 1 else 0) := by
    unfold IU_B
    rw [sum_congr rfl fun a _ => hsplit (fun b => if G.Adj a b then 1 else 0), sum_add_distrib,
      hsplit (fun a => ∑ b ∈ A0, if G.Adj a b then 1 else 0)]
  -- first term: the link of `x` inside `U`
  obtain ⟨C, hC, hcov⟩ := exists_cover (lkU_B G U x) k (hU x hx)
  have hX1 : ∑ a ∈ A0, ∑ b ∈ A0, (if G.Adj a b then 1 else 0) ≤ 2 * (A0.card * (2 * (k - 1))) := by
    have hpt : ∀ a ∈ A0, ∀ b ∈ A0, (if G.Adj a b then 1 else 0) ≤
        (if a ∈ C then 1 else 0) + (if b ∈ C then 1 else 0) := by
      intro a ha b hb
      by_cases hab : G.Adj a b
      · have ha' := mem_filter.1 ha
        have hb' := mem_filter.1 hb
        rcases hcov a b ⟨ha'.1, hb'.1, ha'.2, hb'.2, hab⟩ with h | h <;> simp [hab, h]
      · simp [hab]
    have hcnt : ∑ b ∈ A0, (if b ∈ C then 1 else 0) ≤ 2 * (k - 1) := by
      rw [sum_boole]
      exact le_trans (card_le_card fun b hb => (mem_filter.1 hb).2) hC
    calc _ ≤ ∑ a ∈ A0, ∑ b ∈ A0, ((if a ∈ C then 1 else 0) + (if b ∈ C then 1 else 0)) :=
          sum_le_sum fun a ha => sum_le_sum fun b hb => hpt a ha b hb
      _ = ∑ a ∈ A0, (A0.card * (if a ∈ C then 1 else 0)) +
            A0.card * ∑ b ∈ A0, (if b ∈ C then 1 else 0) := by
          simp only [sum_add_distrib, sum_const, smul_eq_mul]
      _ = 2 * (A0.card * ∑ b ∈ A0, (if b ∈ C then 1 else 0)) := by
          rw [← mul_sum]; ring
      _ ≤ 2 * (A0.card * (2 * (k - 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcnt)
  have hX2 : ∑ a ∈ B0, ∑ b ∈ A0, (if G.Adj a b then 1 else 0) ≤ B0.card * A0.card := by
    calc _ ≤ ∑ a ∈ B0, d a := sum_le_sum fun a _ => sum_le_sum_of_subset hA0U
      _ ≤ ∑ a ∈ B0, A0.card := sum_le_sum fun a ha => hdx ▸ hmax a (hB0U ha)
      _ = B0.card * A0.card := by simp
  have hX3 : ∑ a ∈ U, ∑ b ∈ B0, (if G.Adj a b then 1 else 0) ≤ B0.card * A0.card := by
    rw [sum_comm]
    calc _ = ∑ b ∈ B0, d b := by
          refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
          rw [show G.Adj a b ↔ G.Adj b a from adj_comm _ _ _]
      _ ≤ ∑ b ∈ B0, A0.card := sum_le_sum fun b hb => hdx ▸ hmax b (hB0U hb)
      _ = B0.card * A0.card := by simp
  rw [hI]
  have hA : A0.card ≤ n := by omega
  have h4 : 4 * (B0.card * A0.card) ≤ n ^ 2 := by
    have h5 : (A0.card + B0.card) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h6 : 4 * (B0.card * A0.card) ≤ (A0.card + B0.card) ^ 2 := by
      have := sq_nonneg ((A0.card : ℤ) - B0.card)
      zify
      nlinarith
    omega
  have h7 : A0.card * (2 * (k - 1)) ≤ n * (2 * (k - 1)) := Nat.mul_le_mul_right _ hA
  nlinarith

end LinB

noncomputable section StabB
variable {n : ℕ}

/-- Ordered triangles at `u` with the other two vertices outside `S`. -/
def LS_B (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (u : Fin n) : ℕ :=
  ∑ v ∈ Sᶜ, ∑ w ∈ Sᶜ, trI_B G u v w

lemma LS_le_IU_B (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (u : Fin n) :
    LS_B G S u ≤ IU_B G Sᶜ := by
  refine sum_le_sum fun v _ => sum_le_sum fun w _ => ?_
  unfold trI_B
  by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj v w <;> by_cases h3 : G.Adj u w <;>
    simp [h1, h2, h3]

lemma LS_le_Lk_B (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (u : Fin n) :
    LS_B G S u ≤ Lk_B G u := by
  unfold Lk_B
  rw [card_opairs_sum]
  refine (sum_le_sum fun v _ => sum_le_sum_of_subset (subset_univ _)).trans
    ((sum_le_sum_of_subset (subset_univ _)).trans (sum_le_sum fun v _ => sum_le_sum fun w _ => ?_))
  unfold trI_B lk_B
  by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj v w <;> by_cases h3 : G.Adj u w <;>
    simp [h1, h2, h3]

lemma S3_le_B (G : SimpleGraph (Fin n)) (A B C : Finset (Fin n)) :
    S3_B G A B C ≤ A.card * B.card * C.card := by
  calc S3_B G A B C ≤ ∑ u ∈ A, ∑ v ∈ B, ∑ w ∈ C, 1 :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => sum_le_sum fun w _ => trI_B_le G u v w
    _ = A.card * B.card * C.card := by simp [sum_const]; ring

lemma stab_T {k t : ℕ} (hk : 3 ≤ k) (ht : 1 ≤ t) : ∃ n₂, ∀ n ≥ n₂, ∀ G : SimpleGraph (Fin n),
    (manyFk k t).Free G → (5 * t - 1) * n ^ 2 ≤ 20 * #(G.cliqueFinset 3) →
    ∃ T : Finset (Fin n), T.card = t ∧ LF (G.induce ((Tᶜ : Finset (Fin n)) : Set (Fin n))) k := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  set K := 2 * (k - 1) with hKdef
  set s0 := (2 * k + 1) * (t' + 1 + 1) with hs0
  set D := 2 * s0 + 2 * (2 * (k - 1)) with hD
  have hs0pos : 1 ≤ s0 := by rw [hs0]; nlinarith
  refine ⟨5 * s0 * (D + 1) + 80 * s0 ^ 2 + 120 * (t' + 1) * K + 120 * K ^ 2 + 1, ?_⟩
  intro n hn G hfree hN
  obtain ⟨S, hS, hLS⟩ := exists_S_B hfree
  set T0 := S.filter (fun u => n ^ 2 < 5 * s0 * LS_B G S u) with hT0
  have hn1 : 5 * s0 * (D + 1) ≤ n := by omega
  have hheavy : ∀ v ∈ T0, (2 * s0 + 2 * (2 * (k - 1))) * n < Lk_B G v := by
    intro v hv
    have h1 := (mem_filter.1 hv).2
    have h2 := LS_le_Lk_B G S v
    have h3 : n * (5 * s0 * (D + 1)) ≤ n ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left _ hn1
    have h4 : 5 * s0 * ((D + 1) * n) < 5 * s0 * Lk_B G v := by
      have := Nat.mul_le_mul_left (5 * s0) h2
      nlinarith
    have h5 := Nat.lt_of_mul_lt_mul_left h4
    rw [← hD]; nlinarith
  have hT0S : T0 ⊆ S := filter_subset _ _
  -- at most `t` heavy vertices
  have hle : T0.card ≤ t' + 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨C0, hC0, hc0⟩ := exists_subset_card_eq (show t' + 1 + 1 ≤ T0.card by omega)
    obtain ⟨Mf', hF'⟩ := greedy_B G k C0 ∅ (fun _ => ∅) s0 (fam_empty_B G k _)
      (by simp [VS_B]) (by simp [VS_B, hc0, hs0])
      (fun v hv => hheavy v (hC0 hv))
    rw [empty_union] at hF'
    exact copy_B hF' hc0 hfree
  -- at least `t` heavy vertices
  have hge : t' + 1 ≤ T0.card := by
    by_contra hc
    push Not at hc
    have h6 := split_le6_B n G S
    have hSn : S.card ≤ n := (card_le_univ S).trans (le_of_eq (Fintype.card_fin n))
    have hSc : (Sᶜ).card ≤ n := (card_le_univ _).trans (le_of_eq (Fintype.card_fin n))
    have a1 := S3_le_B G S S S
    have a2 := S3_le_B G S S Sᶜ
    have hss : S.card * S.card ≤ s0 * s0 := Nat.mul_le_mul hS hS
    have a1' : S3_B G S S S ≤ s0 * s0 * n :=
      a1.trans (Nat.mul_le_mul hss hSn)
    have a2' : S3_B G S S Sᶜ ≤ s0 * s0 * n :=
      a2.trans (Nat.mul_le_mul hss hSc)
    have a3 : S3_B G S Sᶜ Sᶜ = ∑ u ∈ T0, LS_B G S u +
        ∑ u ∈ S.filter (fun u => ¬ n ^ 2 < 5 * s0 * LS_B G S u), LS_B G S u :=
      (sum_filter_add_sum_filter_not S _ _).symm
    have a3a : ∑ u ∈ T0, LS_B G S u ≤ T0.card * IU_B G Sᶜ := by
      calc _ ≤ ∑ u ∈ T0, IU_B G Sᶜ := sum_le_sum fun u _ => LS_le_IU_B G S u
        _ = _ := by simp
    have a3b : 5 * s0 * ∑ u ∈ S.filter (fun u => ¬ n ^ 2 < 5 * s0 * LS_B G S u), LS_B G S u ≤
        s0 * n ^ 2 := by
      rw [mul_sum]
      calc _ ≤ ∑ u ∈ S.filter (fun u => ¬ n ^ 2 < 5 * s0 * LS_B G S u), n ^ 2 :=
            sum_le_sum fun u hu => by
              have := (mem_filter.1 hu).2; omega
        _ = (S.filter (fun u => ¬ n ^ 2 < 5 * s0 * LS_B G S u)).card * n ^ 2 := by simp
        _ ≤ s0 * n ^ 2 := Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans hS)
    have a3b' : 5 * ∑ u ∈ S.filter (fun u => ¬ n ^ 2 < 5 * s0 * LS_B G S u), LS_B G S u ≤
        n ^ 2 := by
      have : s0 * (5 * ∑ u ∈ S.filter (fun u => ¬ n ^ 2 < 5 * s0 * LS_B G S u), LS_B G S u) ≤
          s0 * n ^ 2 := by rw [← mul_assoc, mul_comm s0 5]; exact a3b
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have a4 := tri_lin_B G (by omega : 1 ≤ k) Sᶜ hLS
    have a5 := edges_lin_B G Sᶜ hLS
    have a6 : 2 * (T0.card * IU_B G Sᶜ) ≤ t' * (n ^ 2 + 4 * (2 * (k - 1)) * n) := by
      have : T0.card ≤ t' := by omega
      calc 2 * (T0.card * IU_B G Sᶜ) = T0.card * (2 * IU_B G Sᶜ) := by ring
        _ ≤ t' * (n ^ 2 + 4 * (2 * (k - 1)) * n) := Nat.mul_le_mul this a5
    have hN' : (5 * t' + 4) * n ^ 2 ≤ 20 * #(G.cliqueFinset 3) := by
      have : 5 * (t' + 1) - 1 = 5 * t' + 4 := by omega
      rw [this] at hN; exact hN
    have hbig : (80 * (s0 * s0) + 120 * t' * K + 120 * (K * K)) * n < 12 * (n * n) := by
      have hlt : 80 * (s0 * s0) + 120 * t' * K + 120 * (K * K) < n := by
        have : 120 * t' * K ≤ 120 * (t' + 1) * K := by
          apply Nat.mul_le_mul_right; omega
        have e1 : s0 ^ 2 = s0 * s0 := sq s0
        have e2 : K ^ 2 = K * K := sq K
        have : 0 ≤ 5 * s0 * (D + 1) := Nat.zero_le _
        rw [e1, e2] at hn
        linarith
      have hpos : 0 < n := by omega
      have := Nat.mul_lt_mul_of_pos_right hlt hpos
      have : 0 ≤ n * n := Nat.zero_le _
      linarith
    rw [← hKdef] at a4 a5 a6
    linarith
  have hcard : T0.card = t' + 1 := le_antisymm hle hge
  refine ⟨T0, hcard, ?_⟩
  -- the graph outside T0 has no friendship graph
  intro v M hM
  by_contra hkM
  push Not at hkM
  obtain ⟨M1, hM1, hc1⟩ := exists_subset_card_eq hkM
  have hM1' := hM.subset hM1
  have hvT : v.1 ∉ T0 := by have := v.2; simpa using this
  obtain ⟨hM2, hc2⟩ := matR_map (Subtype.val) Subtype.val_injective M1 hM1'
    (E' := lk_B G v.1) (fun p hp => hM1'.1 p hp)
  set M2 := M1.image fun p => (p.1.1, p.2.1) with hM2def
  have hout : ∀ x ∈ ends M2, x ∉ T0 := by
    intro x hx
    obtain ⟨q, hq, hqx | hqx⟩ := mem_ends_iff_B.1 hx
    · obtain ⟨p, _, rfl⟩ := mem_image.1 hq
      have := p.1.2; rw [← hqx]; simpa using this
    · obtain ⟨p, _, rfl⟩ := mem_image.1 hq
      have := p.2.2; rw [← hqx]; simpa using this
  have hv0 : v.1 ∉ VS_B (∅ : Finset (Fin n)) (fun _ => ∅) := by simp [VS_B]
  have hF1 := ext_B (fam_empty_B G k (fun _ => ∅)) hv0 hM2 (hc2.trans hc1)
    (fun x _ => by simp [VS_B])
  have hsub := VS_insert_B (∅ : Finset (Fin n)) (fun _ => ∅) (notMem_empty v.1) M2
  have hdis : Disjoint T0 (VS_B (insert v.1 ∅) (Function.update (fun _ => ∅) v.1 M2)) := by
    refine disjoint_left.2 fun x hxT hxV => ?_
    rcases mem_insert.1 (hsub hxV) with rfl | hx
    · exact hvT hxT
    · rcases mem_union.1 hx with hx | hx
      · simp [VS_B] at hx
      · exact hout x hx hxT
  have hVc := card_VS_B hF1
  rw [card_insert_of_notMem (notMem_empty _), card_empty] at hVc
  obtain ⟨Mf', hF'⟩ := greedy_B G k T0 (insert v.1 ∅) (Function.update (fun _ => ∅) v.1 M2) s0
    hF1 hdis (by rw [hcard, hs0]; nlinarith) hheavy
  have hcc : (insert v.1 ∅ ∪ T0).card = t' + 1 + 1 := by
    rw [insert_union, empty_union, card_insert_of_notMem hvT, hcard]
  exact copy_B hF' hcc hfree

end StabB

end OMA.P2605

namespace OMA.P2605
open Finset Classical SimpleGraph OMA.S_arxiv_2605_04783_c2

noncomputable section StructIso
variable {W : Type} [Fintype W] [DecidableEq W]

/-- Index of `w` in `S` under `S.equivFin` (0 outside `S`). -/
def idx_I (S : Finset W) (w : W) : ℕ := if h : w ∈ S then (S.equivFin ⟨w, h⟩).val else 0

lemma idx_lt_I {S : Finset W} {w : W} (h : w ∈ S) : idx_I S w < S.card := by
  unfold idx_I; rw [dif_pos h]; exact (S.equivFin ⟨w, h⟩).isLt

lemma idx_inj_I {S : Finset W} {w w' : W} (h : w ∈ S) (h' : w' ∈ S)
    (he : idx_I S w = idx_I S w') : w = w' := by
  unfold idx_I at he; rw [dif_pos h, dif_pos h'] at he
  have := S.equivFin.injective (Fin.ext he)
  exact congrArg Subtype.val this

/-- Index of `w` inside the side `S`, with the vertices of `A` first. -/
def six_I (S A : Finset W) (w : W) : ℕ :=
  if w ∈ A then idx_I A w else A.card + idx_I (S \ A) w

lemma six_lt_I {S A : Finset W} (hA : A ⊆ S) {w : W} (h : w ∈ S) : six_I S A w < S.card := by
  have hc : (S \ A).card + A.card = S.card := card_sdiff_add_card_eq_card hA
  unfold six_I
  split_ifs with hw
  · have := idx_lt_I hw
    have := card_le_card hA
    omega
  · have := idx_lt_I (mem_sdiff.2 ⟨h, hw⟩)
    omega

lemma six_lt_iff_I {S A : Finset W} {w : W} : six_I S A w < A.card ↔ w ∈ A := by
  unfold six_I
  split_ifs with hw
  · exact ⟨fun _ => hw, fun _ => idx_lt_I hw⟩
  · exact ⟨fun h => by omega, fun h => absurd h hw⟩

lemma six_inj_I {S A : Finset W} {w w' : W} (h : w ∈ S) (h' : w' ∈ S)
    (he : six_I S A w = six_I S A w') : w = w' := by
  by_cases hw : w ∈ A <;> by_cases hw' : w' ∈ A
  · unfold six_I at he; rw [if_pos hw, if_pos hw'] at he
    exact idx_inj_I hw hw' he
  · have h1 : six_I S A w < A.card := six_lt_iff_I.2 hw
    have h2 : ¬ six_I S A w' < A.card := fun h2 => hw' (six_lt_iff_I.1 h2)
    omega
  · have h1 : six_I S A w' < A.card := six_lt_iff_I.2 hw'
    have h2 : ¬ six_I S A w < A.card := fun h2 => hw (six_lt_iff_I.1 h2)
    omega
  · unfold six_I at he; rw [if_neg hw, if_neg hw'] at he
    exact idx_inj_I (mem_sdiff.2 ⟨h, hw⟩) (mem_sdiff.2 ⟨h', hw'⟩) (by omega)

/-- The vertex of `A` with index `i`. -/
def psi_I (A : Finset W) (i : Fin A.card) : W := (A.equivFin.symm i : W)

lemma psi_six_I {S A : Finset W} {w : W} (h : w ∈ A) (i : Fin A.card)
    (hi : i.val = six_I S A w) : psi_I A i = w := by
  unfold six_I at hi; rw [if_pos h] at hi
  unfold idx_I at hi; rw [dif_pos h] at hi
  have : i = A.equivFin ⟨w, h⟩ := Fin.ext hi
  unfold psi_I; rw [this, Equiv.symm_apply_apply]

lemma psi_inj_I (A : Finset W) : Function.Injective (psi_I A) := by
  intro i j h
  unfold psi_I at h
  exact A.equivFin.symm.injective (Subtype.ext h)

lemma compl_sub_I {X B : Finset W} (hB : Disjoint B X) : B ⊆ Xᶜ := by
  intro w hw
  rw [mem_compl]
  exact fun hx => disjoint_left.1 hB hw hx

/-- The vertex map onto the join. -/
def emb_I (X A B : Finset W) (hA : A ⊆ X) (hB : Disjoint B X) (w : W) :
    Fin 0 ⊕ (Fin X.card ⊕ Fin Xᶜ.card) :=
  if h : w ∈ X then .inr (.inl ⟨six_I X A w, six_lt_I hA h⟩)
  else .inr (.inr ⟨six_I Xᶜ B w, six_lt_I (compl_sub_I hB) (mem_compl.2 h)⟩)

lemma emb_inj_I (X A B : Finset W) (hA : A ⊆ X) (hB : Disjoint B X) :
    Function.Injective (emb_I X A B hA hB) := by
  intro u v he
  unfold emb_I at he
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
  · rw [dif_pos hu, dif_pos hv] at he
    simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.mk.injEq] at he
    exact six_inj_I hu hv he
  · rw [dif_pos hu, dif_neg hv] at he
    simp at he
  · rw [dif_neg hu, dif_pos hv] at he
    simp at he
  · rw [dif_neg hu, dif_neg hv] at he
    simp only [Sum.inr.injEq, Fin.mk.injEq] at he
    exact six_inj_I (mem_compl.2 hu) (mem_compl.2 hv) he

lemma emb_bij_I (X A B : Finset W) (hA : A ⊆ X) (hB : Disjoint B X) :
    Function.Bijective (emb_I X A B hA hB) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨emb_inj_I X A B hA hB, ?_⟩
  have h1 := card_compl X
  have h2 := card_le_univ X
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- A cross pair, seen from the join. -/
lemma cross_I (G : SimpleGraph W) {X A B : Finset W} (hA : A ⊆ X) (hB : Disjoint B X)
    (hcross : ∀ u ∈ X, ∀ v ∉ X, ¬ G.Adj u v → u ∈ A ∧ v ∈ B) {u v : W} (hu : u ∈ X)
    (hv : v ∉ X) :
    (∀ h1 : six_I X A u < A.card, ∀ h2 : six_I Xᶜ B v < B.card,
        ((⟨six_I X A u, h1⟩ : Fin A.card), (⟨six_I Xᶜ B v, h2⟩ : Fin B.card)) ∈
          (univ.filter fun p : Fin A.card × Fin B.card => G.Adj (psi_I A p.1) (psi_I B p.2))) ↔
      G.Adj u v := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨huA, hvB⟩ := hcross u hu v hv hn
    have hm := h (six_lt_iff_I.2 huA) (six_lt_iff_I.2 hvB)
    rw [mem_filter] at hm
    rw [psi_six_I huA _ rfl, psi_six_I hvB _ rfl] at hm
    exact hn hm.2
  · intro hadj h1 h2
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [psi_six_I (six_lt_iff_I.1 h1) _ rfl, psi_six_I (six_lt_iff_I.1 h2) _ rfl]
    exact hadj

lemma struct_iso (G : SimpleGraph W) (X A B : Finset W)
    (hA : A ⊆ X) (hB : Disjoint B X)
    (hint : ∀ u v, G.Adj u v → (u ∈ X ↔ v ∈ X) → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
    (hcross : ∀ u ∈ X, ∀ v ∉ X, ¬ G.Adj u v → u ∈ A ∧ v ∈ B) :
    ∃ (ψA : Fin A.card → W) (ψB : Fin B.card → W), Function.Injective ψA ∧
      Function.Injective ψB ∧ (∀ i, ψA i ∈ A) ∧ (∀ w ∈ A, ∃ i, ψA i = w) ∧ (∀ j, ψB j ∈ B) ∧
      (∀ w ∈ B, ∃ j, ψB j = w) ∧
      Nonempty (G ≃g joinGraph 0 X.card Xᶜ.card (G.comap ψA) (G.comap ψB)
        (univ.filter fun p : Fin A.card × Fin B.card => G.Adj (ψA p.1) (ψB p.2))) := by
  refine ⟨psi_I A, psi_I B, psi_inj_I A, psi_inj_I B, fun i => (A.equivFin.symm i).2,
    fun w hw => ⟨A.equivFin ⟨w, hw⟩, by unfold psi_I; rw [Equiv.symm_apply_apply]⟩,
    fun j => (B.equivFin.symm j).2,
    fun w hw => ⟨B.equivFin ⟨w, hw⟩, by unfold psi_I; rw [Equiv.symm_apply_apply]⟩, ?_⟩
  refine ⟨⟨Equiv.ofBijective _ (emb_bij_I X A B hA hB), fun {u v} => ?_⟩⟩
  simp only [Equiv.ofBijective_apply]
  unfold emb_I
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
  · rw [dif_pos hu, dif_pos hv, join_adj_ll]
    constructor
    · rintro ⟨h1, h2, hadj⟩
      rw [comap_adj] at hadj
      rwa [psi_six_I (six_lt_iff_I.1 h1) _ rfl, psi_six_I (six_lt_iff_I.1 h2) _ rfl] at hadj
    · intro hadj
      have hAA : u ∈ A ∧ v ∈ A := by
        rcases hint u v hadj (iff_of_true hu hv) with h | h
        · exact h
        · exact absurd hu (fun hx => disjoint_left.1 hB h.1 hx)
      refine ⟨six_lt_iff_I.2 hAA.1, six_lt_iff_I.2 hAA.2, ?_⟩
      rw [comap_adj, psi_six_I hAA.1 _ rfl, psi_six_I hAA.2 _ rfl]
      exact hadj
  · rw [dif_pos hu, dif_neg hv, join_adj_lr]
    exact cross_I G hA hB hcross hu hv
  · rw [dif_neg hu, dif_pos hv, join_adj_rl, G.adj_comm]
    exact cross_I G hA hB hcross hv hu
  · rw [dif_neg hu, dif_neg hv, join_adj_rr]
    constructor
    · rintro ⟨h1, h2, hadj⟩
      rw [comap_adj] at hadj
      rwa [psi_six_I (six_lt_iff_I.1 h1) _ rfl, psi_six_I (six_lt_iff_I.1 h2) _ rfl] at hadj
    · intro hadj
      have hBB : u ∈ B ∧ v ∈ B := by
        rcases hint u v hadj (iff_of_false hu hv) with h | h
        · exact absurd (hA h.1) hu
        · exact h
      refine ⟨six_lt_iff_I.2 hBB.1, six_lt_iff_I.2 hBB.2, ?_⟩
      rw [comap_adj, psi_six_I hBB.1 _ rfl, psi_six_I hBB.2 _ rfl]
      exact hadj

end StructIso
end OMA.P2605
namespace OMA.P2605
open Finset Classical SimpleGraph OMA.S_arxiv_2605_04783_c2

noncomputable section Thm7E

section SideE
variable {W : Type} [Fintype W] [DecidableEq W]

/-- Common neighbours in `S` of a set `Z` outside `S`: all but the missing pairs. -/
lemma cn_E (G : SimpleGraph W) (S Z : Finset W) (hZ : ∀ w ∈ Z, w ∉ S) :
    S.card ≤ (S.filter fun x => ∀ w ∈ Z, G.Adj x w).card + (missP G S).card := by
  rw [← card_filter_add_card_filter_not (s := S) (fun x => ∀ w ∈ Z, G.Adj x w)]
  refine Nat.add_le_add_left ?_ _
  refine card_le_card_of_injOn (fun x => (x, if h : ∃ w ∈ Z, ¬ G.Adj x w then h.choose else x))
    ?_ ?_
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq] at hx
    obtain ⟨hxS, hx⟩ := hx
    have h : ∃ w ∈ Z, ¬ G.Adj x w := by push Not at hx; exact hx
    simp only [dif_pos h, missP, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨hxS, hZ _ h.choose_spec.1, h.choose_spec.2⟩
  · intro x _ x' _ he
    simp only [Prod.mk.injEq] at he
    exact he.1

/-- Edges outside `S` form no `k` disjoint pairs. -/
lemma matY_E (G : SimpleGraph W) {k : ℕ} (hL : LF G k) (S : Finset W)
    (hS : (missP G S).card < S.card) (M : Finset (W × W))
    (hM : IsMatR (fun a b => G.Adj a b ∧ a ∉ S ∧ b ∉ S) M) : M.card < k := by
  have h := cn_E G S (ends M) (by
    intro w hw
    unfold ends at hw
    rcases mem_union.1 hw with hw | hw <;> obtain ⟨p, hp, rfl⟩ := mem_image.1 hw
    · exact (hM.1 p hp).2.1
    · exact (hM.1 p hp).2.2)
  obtain ⟨w, hw⟩ : (S.filter fun x => ∀ w ∈ ends M, G.Adj x w).Nonempty := by
    rw [← card_pos]; omega
  have hw' := (mem_filter.1 hw).2
  refine hL w M ⟨fun p hp => ⟨hw' _ (mem_ends hp).1, hw' _ (mem_ends hp).2, (hM.1 p hp).1⟩, hM.2⟩

/-- At `v ∉ S`: a matching inside `S` in the neighbourhood of `v`, plus the neighbours of
`v` outside `S`, number fewer than `k`. -/
lemma adm_E (G : SimpleGraph W) {k : ℕ} (hL : LF G k) (S : Finset W)
    (hS : (missP G S).card + 2 * k ≤ S.card) {v : W} (hv : v ∉ S) (M1 : Finset (W × W))
    (hM1 : IsMatR (fun a b => G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧ a ∈ S ∧ b ∈ S) M1) :
    M1.card + (univ.filter fun w => G.Adj v w ∧ w ∉ S).card < k := by
  have h1 : M1.card < k := hL v M1 (IsMatR.mono (fun a b h => ⟨h.1, h.2.1, h.2.2.1⟩) hM1)
  by_contra hcon
  push Not at hcon
  obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq (s := univ.filter fun w => G.Adj v w ∧ w ∉ S)
    (n := k - M1.card) (by omega)
  have hUm : ∀ y ∈ U, G.Adj v y ∧ y ∉ S := fun y hy => (mem_filter.1 (hU hy)).2
  set Sy : W → Finset W := fun y => S.filter fun x => ∀ w ∈ ({v, y} : Finset W), G.Adj x w
  have hF := card_ends_le M1
  obtain ⟨g, hg, hinj⟩ := greedy (ends M1) Sy U
    (fun y hy hyS => (hUm y hy).2 (mem_filter.1 hyS).1)
    (fun y hy => by
      have := cn_E G S {v, y} (by
        intro w hw
        rcases mem_insert.1 hw with rfl | hw
        · exact hv
        · rw [mem_singleton.1 hw]; exact (hUm y hy).2)
      have := card_erase_le (s := ends M1) (a := y)
      show ((ends M1).erase y).card + U.card ≤
        (S.filter fun x => ∀ w ∈ ({v, y} : Finset W), G.Adj x w).card
      omega)
  have hgS : ∀ y ∈ U, g y ∈ S ∧ G.Adj (g y) v ∧ G.Adj (g y) y := by
    intro y hy
    have := (mem_filter.1 (hg y hy).1)
    exact ⟨this.1, this.2 v (by simp), this.2 y (by simp)⟩
  set M2 := U.image fun y => (g y, y)
  have hM2c : M2.card = U.card := by
    refine card_image_of_injOn fun y _ y' _ h => ?_
    simp only [Prod.mk.injEq] at h
    exact h.2
  have hM2 : IsMatR (fun a b => G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) M2 := by
    refine ⟨fun p hp => ?_, fun p hp p' hp' hne => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hp
      exact ⟨(hgS y hy).2.1.symm, (hUm y hy).1, (hgS y hy).2.2⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hp
      obtain ⟨y', hy', rfl⟩ := mem_image.1 hp'
      have hyy : y ≠ y' := by rintro rfl; exact hne rfl
      refine ⟨fun h => hyy (hinj hy hy' h), fun h => (hUm y' hy').2 ?_,
        fun h => (hUm y hy).2 ?_, hyy⟩
      · simp only at h; rw [← h]; exact (hgS y hy).1
      · simp only at h; rw [h]; exact (hgS y' hy').1
  have hU12 : ∀ p ∈ M1, ∀ q ∈ M2, p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
    intro p hp q hq
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hq
    have hp1 := hM1.1 p hp
    have hgF := (hg y hy).2
    obtain ⟨-, -, -, hpa, hpb⟩ := hp1
    refine ⟨fun h => hgF ?_, fun h => (hUm y hy).2 ?_, fun h => hgF ?_, fun h => (hUm y hy).2 ?_⟩
    · simp only at h; rw [← h]; exact (mem_ends hp).1
    · simp only at h; rw [← h]; exact hpa
    · simp only at h; rw [← h]; exact (mem_ends hp).2
    · simp only at h; rw [← h]; exact hpb
  have hU := IsMatR.union (IsMatR.mono (fun a b h => ⟨h.1, h.2.1, h.2.2.1⟩) hM1) hM2 hU12
  have hdisj : Disjoint M1 M2 := by
    rw [Finset.disjoint_left]
    intro p hp hp2
    exact (hU12 p hp p hp2).1 rfl
  have := hL v _ hU
  rw [card_union_of_disjoint hdisj, hM2c, hUc] at this
  omega

/-- Adding a missing cross pair at a vertex `u ∈ S` with no neighbour in `S` keeps `LF`. -/
lemma addLF_E (G G' : SimpleGraph W) {k : ℕ} (hL : LF G k) (S : Finset W)
    (hS : (missP G S).card + 2 * k ≤ S.card) {u v : W} (hu : u ∈ S)
    (hu0 : ∀ w ∈ S, ¬ G.Adj u w) (hv : v ∉ S)
    (hG' : ∀ a b, G'.Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) : LF G' k := by
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  have hk : 0 < k := hL u ∅ ⟨by simp, by simp⟩
  intro z M hM
  by_cases hzS : z ∈ S
  · by_cases hzu : z = u
    · subst hzu
      refine matY_E G hL S (by omega) M ⟨fun p hp => ?_, hM.2⟩
      obtain ⟨h1, h2, h3⟩ := hM.1 p hp
      have o1 : p.1 ∉ S := by
        rcases (hG' _ _).1 h1 with h | h | h
        · exact fun hm => hu0 _ hm h
        · rw [h.2]; exact hv
        · exact absurd h.1 huv
      have o2 : p.2 ∉ S := by
        rcases (hG' _ _).1 h2 with h | h | h
        · exact fun hm => hu0 _ hm h
        · rw [h.2]; exact hv
        · exact absurd h.1 huv
      refine ⟨?_, o1, o2⟩
      rcases (hG' _ _).1 h3 with h | h | h
      · exact h
      · exact absurd (h.1 ▸ hzS) o1
      · exact absurd (h.2 ▸ hzS) o2
    · refine hL z M ⟨fun p hp => ?_, hM.2⟩
      obtain ⟨h1, h2, h3⟩ := hM.1 p hp
      have g1 : ∀ w, G'.Adj z w → G.Adj z w := by
        intro w hw
        rcases (hG' _ _).1 hw with h | h | h
        · exact h
        · exact absurd h.1 hzu
        · exact absurd (h.1 ▸ hzS) hv
      refine ⟨g1 _ h1, g1 _ h2, ?_⟩
      rcases (hG' _ _).1 h3 with h | h | h
      · exact h
      · have := g1 _ h1; rw [h.1] at this; exact absurd this.symm (hu0 z hzS)
      · have := g1 _ h2; rw [h.2] at this; exact absurd this.symm (hu0 z hzS)
  · rw [← card_filter_add_card_filter_not (s := M) (fun p => p.1 ∈ S ∧ p.2 ∈ S)]
    have hA := adm_E G hL S hS hzS (M.filter fun p => p.1 ∈ S ∧ p.2 ∈ S) ⟨fun p hp => ?_,
      (hM.subset (filter_subset _ _)).2⟩
    · refine lt_of_le_of_lt (Nat.add_le_add_left ?_ _) hA
      refine card_le_card_of_injOn (fun p => if p.2 ∉ S then p.2 else p.1) ?_ ?_
      · intro p hp
        simp only [coe_filter, Set.mem_ofPred_eq] at hp
        obtain ⟨hpM, hp⟩ := hp
        obtain ⟨h1, h2, -⟩ := hM.1 p hpM
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        have g1 : ∀ w, G'.Adj z w → w ∉ S → G.Adj z w := by
          intro w hw hwS
          rcases (hG' _ _).1 hw with h | h | h
          · exact h
          · exact absurd (h.1 ▸ hu) hzS
          · exact absurd (h.2 ▸ hu) hwS
        split_ifs with h
        · have : p.1 ∉ S := fun h' => hp ⟨h', h⟩
          exact ⟨g1 _ h1 this, this⟩
        · exact ⟨g1 _ h2 h, h⟩
      · refine (matR_inj_choice hM _ fun p => ?_).mono (filter_subset _ _)
        split_ifs <;> simp
    · obtain ⟨hpM, hp1, hp2⟩ := mem_filter.1 hp
      obtain ⟨h1, h2, h3⟩ := hM.1 p hpM
      have e3 : G.Adj p.1 p.2 := by
        rcases (hG' _ _).1 h3 with h | h | h
        · exact h
        · exact absurd (h.2 ▸ hp2) hv
        · exact absurd (h.1 ▸ hp1) hv
      refine ⟨?_, ?_, e3, hp1, hp2⟩
      · rcases (hG' _ _).1 h1 with h | h | h
        · exact h
        · exact absurd (h.1 ▸ hu) hzS
        · rw [h.2] at e3; exact absurd e3 (hu0 _ hp2)
      · rcases (hG' _ _).1 h2 with h | h | h
        · exact h
        · exact absurd (h.1 ▸ hu) hzS
        · rw [h.2] at e3; exact absurd e3.symm (hu0 _ hp1)

/-- Adding an edge raises `val6`. -/
lemma val6_lt_E (G G' : SimpleGraph W) {t : ℕ} (ht : 1 ≤ t) {u v : W} (hn : ¬ G.Adj u v)
    (hG' : ∀ a b, G'.Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
    val6 t G < val6 t G' := by
  have h1 : opairs G.Adj ⊂ opairs G'.Adj := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun p hp => ?_, fun he => ?_⟩
    · rw [mem_opairs] at hp ⊢; exact (hG' _ _).2 (Or.inl hp)
    · have : (u, v) ∈ opairs G'.Adj := by rw [mem_opairs]; exact (hG' _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      rw [← he, mem_opairs] at this
      exact hn this
  have h2 : otri G ⊆ otri G' := by
    intro x hx
    simp only [otri, mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨(hG' _ _).2 (Or.inl hx.1), (hG' _ _).2 (Or.inl hx.2.1), (hG' _ _).2 (Or.inl hx.2.2)⟩
  have h3 := card_lt_card h1
  have h4 := card_le_card h2
  unfold val6
  have : 3 * t * (opairs G.Adj).card < 3 * t * (opairs G'.Adj).card :=
    Nat.mul_lt_mul_of_pos_left h3 (by omega)
  omega

lemma val6_eq_E (t : ℕ) (G : SimpleGraph W) :
    val6 t G = 6 * (t * #G.edgeFinset + #(G.cliqueFinset 3)) := by
  unfold val6
  rw [card_opairs_adj, card_otri]
  ring

end SideE

section IsoE
variable {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

lemma LF_iso_E {G : SimpleGraph V} {J : SimpleGraph V'} (φ : G ≃g J) {k : ℕ} (h : LF G k) :
    LF J k := by
  intro v M hM
  have := matR_map φ.symm φ.symm.injective M hM
    (E' := fun a b => G.Adj (φ.symm v) a ∧ G.Adj (φ.symm v) b ∧ G.Adj a b) (fun p hp => by
      obtain ⟨h1, h2, h3⟩ := hM.1 p hp
      exact ⟨φ.symm.map_adj_iff.2 h1, φ.symm.map_adj_iff.2 h2, φ.symm.map_adj_iff.2 h3⟩)
  have h' := h _ _ this.1
  rwa [this.2] at h'

lemma noiso_E (P : SimpleGraph V) (h : ∀ u, ∃ v, P.Adj u v) :
    Fintype.card V ≤ 2 * #P.edgeFinset := by
  rw [← card_opairs_adj, ← card_univ]
  refine card_le_card_of_injOn (fun u => (u, (h u).choose)) (fun u _ => ?_) ?_
  · simp only [opairs, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact (h u).choose_spec
  · intro u _ u' _ he
    simp only [Prod.mk.injEq] at he
    exact he.1

end IsoE

section ArE

lemma tri_le_E {a : ℕ} (P : SimpleGraph (Fin a)) : #(P.cliqueFinset 3) ≤ 2 ^ a := by
  refine (card_le_univ _).trans ?_
  simp [Fintype.card_finset]

lemma tau_le_E {a b : ℕ} (P : SimpleGraph (Fin a)) (Q : SimpleGraph (Fin b))
    (R : Finset (Fin a × Fin b)) : tau P Q R ≤ a * (a * b) + b * (b * a) := by
  unfold tau
  refine add_le_add ((sum_le_sum fun u _ => sum_le_sum fun u' _ => (?_ : _ ≤ b)).trans ?_)
    ((sum_le_sum fun v _ => sum_le_sum fun v' _ => (?_ : _ ≤ a)).trans ?_)
  · split_ifs
    · exact (card_le_univ _).trans (by simp)
    · exact Nat.zero_le _
  · simp
  · split_ifs
    · exact (card_le_univ _).trans (by simp)
    · exact Nat.zero_le _
  · simp

lemma half_E (n : ℕ) : n / 2 * (n - n / 2) = n ^ 2 / 4 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have e1 : 2 * m / 2 = m := by omega
    have e2 : 2 * m - m = m := by omega
    have e3 : (2 * m) ^ 2 = 4 * (m * m) := by ring
    rw [e1, e2, e3]
    omega
  · have e1 : (2 * m + 1) / 2 = m := by omega
    have e2 : 2 * m + 1 - m = m + 1 := by omega
    have e3 : (2 * m + 1) ^ 2 = 4 * (m * m + m) + 1 := by ring
    rw [e1, e2, e3]
    have : m * (m + 1) = m * m + m := by ring
    rw [this]
    omega

lemma bal_E {x y n : ℕ} (hn : x + y = n) (h : n ^ 2 / 4 ≤ x * y) : x ≤ y + 1 ∧ y ≤ x + 1 := by
  constructor
  · by_contra hc
    have := ar1 n (y + 1)
    have e : n - (y + 1) = x - 1 := by omega
    rw [e] at this
    obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at this
    nlinarith
  · by_contra hc
    have := ar1 n (x + 1)
    have e : n - (x + 1) = y - 1 := by omega
    rw [e] at this
    obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at this
    nlinarith

end ArE

/-- `joinGraph 0 x y P Q R` has no `F_k`. -/
lemma joinLF_E {k f a b : ℕ} (hk : 1 ≤ k) (x y : ℕ) (P : SimpleGraph (Fin a))
    (Q : SimpleGraph (Fin b)) (R : Finset (Fin a × Fin b)) (hR : Admissible k f P Q R)
    (ha : a ≤ x) (hb : b ≤ y) : LF (joinGraph 0 x y P Q R) k := by
  intro v M hM
  rcases v with i | v
  · exact i.elim0
  obtain ⟨M', hM', hc⟩ := matR_pullback Sum.inr Sum.inr_injective M hM
    (E' := fun p q => (joinGraph 0 x y P Q R).Adj (.inr v) (.inr p) ∧
      (joinGraph 0 x y P Q R).Adj (.inr v) (.inr q) ∧ (joinGraph 0 x y P Q R).Adj (.inr p) (.inr q))
    (fun p _ => ⟨⟨dropL_B p.1, inr_dropL_B _⟩, ⟨dropL_B p.2, inr_dropL_B _⟩⟩)
    (fun a a' h => hM.1 _ h)
  rw [← hc]
  exact join_lf x y hk P Q R hR ha hb 0 v M' hM'

/-- The value of `joinGraph 0 x y P Q R`. -/
lemma joinval_E (t x y : ℕ) {a b : ℕ} (P : SimpleGraph (Fin a)) (Q : SimpleGraph (Fin b))
    (R : Finset (Fin a × Fin b)) (ha : a ≤ x) (hb : b ≤ y) :
    t * #(joinGraph 0 x y P Q R).edgeFinset + #((joinGraph 0 x y P Q R).cliqueFinset 3) =
      t * ((x * y - a * b + #R) + #P.edgeFinset + #Q.edgeFinset) +
      (#P.edgeFinset * (y - b) + #Q.edgeFinset * (x - a) + #(P.cliqueFinset 3) +
        #(Q.cliqueFinset 3) + tau P Q R) := by
  rw [join_edges 0 x y P Q R ha hb, join_tri 0 x y P Q R ha hb]
  have c2 : Nat.choose 0 2 = 0 := by decide
  have c3 : Nat.choose 0 3 = 0 := by decide
  rw [c2, c3]
  ring

lemma valf_E (t f x y n : ℕ) {a b : ℕ} (P : SimpleGraph (Fin a)) (Q : SimpleGraph (Fin b))
    (R : Finset (Fin a × Fin b)) (ha : a ≤ x) (hb : b ≤ y) (hn : x + y = n)
    (hP : #P.edgeFinset = f) (hQ : #Q.edgeFinset = f) :
    ((t * #(joinGraph 0 x y P Q R).edgeFinset + #((joinGraph 0 x y P Q R).cliqueFinset 3) : ℕ) : ℤ) =
      ((t * (x * y) + f * n : ℕ) : ℤ) + Phi f t P Q R := by
  rw [joinval_E t x y P Q R ha hb, hP, hQ]
  have hab : a * b ≤ x * y := Nat.mul_le_mul ha hb
  unfold Phi
  subst hn
  push_cast [Nat.cast_sub hab, Nat.cast_sub ha, Nat.cast_sub hb]
  ring

/-- The lower bound: a join graph on `W` with value `t ⌊n²/4⌋ + f n + c`. -/
lemma lower_E {k t f : ℕ} (hk : 1 ≤ k) {c : ℤ} (hc : IsMaxPhi k t f c) (W : Type) [Fintype W]
    [DecidableEq W] (hn : 4 * f ≤ Fintype.card W) :
    ∃ G0 : SimpleGraph W, LF G0 k ∧
      ((t * #G0.edgeFinset + #(G0.cliqueFinset 3) : ℕ) : ℤ) =
        ((t * (Fintype.card W ^ 2 / 4) + f * Fintype.card W : ℕ) : ℤ) + c := by
  obtain ⟨⟨a, b, P, Q, R, hadm, hPhi⟩, -⟩ := hc
  have hInP := hadm.1
  have hInQ := hadm.2.1
  set n := Fintype.card W with hn'
  have hPa := noiso_E P hInP.1
  have hQb := noiso_E Q hInQ.1
  rw [Fintype.card_fin, hInP.2.2] at hPa
  rw [Fintype.card_fin, hInQ.2.2] at hQb
  have ha : a ≤ n / 2 := by omega
  have hb : b ≤ n - n / 2 := by omega
  have hcard : Fintype.card W = Fintype.card (Fin 0 ⊕ (Fin (n / 2) ⊕ Fin (n - n / 2))) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  set e := Fintype.equivOfCardEq hcard
  set J := joinGraph 0 (n / 2) (n - n / 2) P Q R
  let φ : J.comap e ≃g J := SimpleGraph.Iso.comap e J
  refine ⟨J.comap e, LF_iso_E φ.symm (joinLF_E hk _ _ P Q R hadm ha hb), ?_⟩
  have key : ((t * #J.edgeFinset + #(J.cliqueFinset 3) : ℕ) : ℤ) =
      ((t * (n ^ 2 / 4) + f * n : ℕ) : ℤ) + c := by
    rw [← hPhi, ← half_E n]
    exact valf_E t f _ _ n P Q R ha hb (by omega) hInP.2.2 hInQ.2.2
  convert key using 4
  · exact SimpleGraph.Iso.card_edgeFinset_eq φ
  · exact (OMA.P2605.Iso.card_cliques φ).symm

set_option maxHeartbeats 1000000 in
/-- Every maximizer on enough vertices has the extremal value and is a join graph. -/
lemma core_E {k t f : ℕ} (hk : 3 ≤ k) (ht : 1 ≤ t) (hf : IsF k f) {c : ℤ}
    (hc : IsMaxPhi k t f c) :
    ∃ n₁ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W),
      n₁ ≤ Fintype.card W → LF G k → (∀ G' : SimpleGraph W, LF G' k → val6 t G' ≤ val6 t G) →
      ((t * #G.edgeFinset + #(G.cliqueFinset 3) : ℕ) : ℤ) =
          ((t * (Fintype.card W ^ 2 / 4) + f * Fintype.card W : ℕ) : ℤ) + c ∧
        ∃ a b : ℕ, ∃ P : SimpleGraph (Fin a), ∃ Q : SimpleGraph (Fin b),
        ∃ R : Finset (Fin a × Fin b), ∃ x y : ℕ,
          Admissible k f P Q R ∧ Phi f t P Q R = c ∧ x + y = Fintype.card W ∧ x ≤ y + 1 ∧
          y ≤ x + 1 ∧ a ≤ x ∧ b ≤ y ∧ Nonempty (G ≃g joinGraph 0 x y P Q R) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨β, n₂, hst⟩ := rough_stab hk ht hf c.natAbs
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * 2 ^ (2 * f) + 2 * ((2 * f) * ((2 * f) * (2 * f))) := ⟨_, rfl⟩
  obtain ⟨L, hLd⟩ : ∃ L, L = β + 3 * k + 2 * f + 2 * t * f + K + c.natAbs + 1 := ⟨_, rfl⟩
  refine ⟨n₂ + 4 * f + 4 * (L + β + 1), fun W _ _ G hn hL hmax => ?_⟩
  set n := Fintype.card W with hn'
  obtain ⟨G0, hG0, hv0⟩ := lower_E hk1 hc W (by omega)
  have hmax0 := hmax G0 hG0
  rw [val6_eq_E, val6_eq_E] at hmax0
  have hlow : ((t * (n ^ 2 / 4) + f * n : ℕ) : ℤ) + c ≤
      ((t * #G.edgeFinset + #(G.cliqueFinset 3) : ℕ) : ℤ) := by
    rw [← hv0]
    exact_mod_cast (by omega : t * #G0.edgeFinset + #(G0.cliqueFinset 3) ≤
      t * #G.edgeFinset + #(G.cliqueFinset 3))
  have habs : -(c.natAbs : ℤ) ≤ c := by omega
  have hval : 6 * t * (n ^ 2 / 4) + 6 * f * n ≤ val6 t G + 6 * c.natAbs := by
    rw [val6_eq_E]
    have h1 : ((t * (n ^ 2 / 4) + f * n : ℕ) : ℤ) ≤
        ((t * #G.edgeFinset + #(G.cliqueFinset 3) : ℕ) : ℤ) + c.natAbs := by linarith
    have h2 : t * (n ^ 2 / 4) + f * n ≤ t * #G.edgeFinset + #(G.cliqueFinset 3) + c.natAbs := by
      exact_mod_cast h1
    have h6 : 6 * t * (n ^ 2 / 4) + 6 * f * n = 6 * (t * (n ^ 2 / 4) + f * n) := by ring
    rw [h6]
    omega
  obtain ⟨X, hI, hM, hcut⟩ := hst W G (by omega) hL hval
  set x := X.card with hxd
  set y := Xᶜ.card with hyd
  have hxy : x + y = n := card_add_card_compl X
  have hMc : (missP G Xᶜ).card ≤ β := by rw [missP_compl]; exact hM
  have hsz : ∀ z w, z + w = n → n ^ 2 / 4 ≤ z * w + β → L ≤ z := by
    intro z w hzw hzw2
    by_contra hz
    push Not at hz
    have h1 : z * w ≤ L * n := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (4 * (L + β + 1)) * n ≤ n * n := Nat.mul_le_mul_right _ (by omega)
    have h3 : n ^ 2 < 4 * (n ^ 2 / 4) + 4 := by omega
    have h4 : n ^ 2 = n * n := by ring
    have h5 : 1 ≤ n := by omega
    nlinarith
  have hxL : L ≤ x := hsz x y hxy hcut
  have hyL : L ≤ y := hsz y x (by omega) (by rw [mul_comm]; exact hcut)
  have hSX : (missP G X).card + 2 * k ≤ X.card := by omega
  have hSY : (missP G Xᶜ).card + 2 * k ≤ Xᶜ.card := by omega
  set A := X.filter fun v => ∃ w ∈ X, G.Adj v w with hAdef
  set B := Xᶜ.filter fun v => ∃ w ∈ Xᶜ, G.Adj v w with hBdef
  have hAX : A ⊆ X := filter_subset _ _
  have hBX' : B ⊆ Xᶜ := filter_subset _ _
  have hBX : Disjoint B X := by
    rw [Finset.disjoint_left]
    intro v hv
    exact mem_compl.1 (mem_filter.1 hv).1
  have hint : ∀ u v, G.Adj u v → (u ∈ X ↔ v ∈ X) → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) := by
    intro u v huv hiff
    by_cases hu : u ∈ X
    · have hv := hiff.1 hu
      exact Or.inl ⟨mem_filter.2 ⟨hu, v, hv, huv⟩, mem_filter.2 ⟨hv, u, hu, huv.symm⟩⟩
    · have hv : v ∉ X := fun h => hu (hiff.2 h)
      exact Or.inr ⟨mem_filter.2 ⟨mem_compl.2 hu, v, mem_compl.2 hv, huv⟩,
        mem_filter.2 ⟨mem_compl.2 hv, u, mem_compl.2 hu, huv.symm⟩⟩
  have hcross : ∀ u ∈ X, ∀ v ∉ X, ¬ G.Adj u v → u ∈ A ∧ v ∈ B := by
    intro u hu v hv hnadj
    have huv : u ≠ v := fun h => hv (h ▸ hu)
    have hG' : ∀ a b, (G ⊔ SimpleGraph.edge u v).Adj a b ↔
        G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
      intro a b
      rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · refine Or.inr ⟨h, ?_⟩
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv
          · exact huv.symm
    have hlt := val6_lt_E G _ ht hnadj hG'
    by_contra hcon
    have hLF' : LF (G ⊔ SimpleGraph.edge u v) k := by
      by_cases hA : u ∈ A
      · have hB : v ∉ B := fun hB => hcon ⟨hA, hB⟩
        have hv0 : ∀ w ∈ Xᶜ, ¬ G.Adj v w := fun w hw h =>
          hB (mem_filter.2 ⟨mem_compl.2 hv, w, hw, h⟩)
        exact addLF_E G _ hL Xᶜ hSY (mem_compl.2 hv) hv0 (by rw [mem_compl, not_not]; exact hu)
          (fun a b => (hG' a b).trans (or_congr_right or_comm))
      · have hu0 : ∀ w ∈ X, ¬ G.Adj u w := fun w hw h => hA (mem_filter.2 ⟨hu, w, hw, h⟩)
        exact addLF_E G _ hL X hSX hu hu0 hv hG'
    have := hmax _ hLF'
    omega
  obtain ⟨ψA, ψB, hiA, hiB, hmA, hsA, hmB, hsB, ⟨φ⟩⟩ := struct_iso G X A B hAX hBX hint hcross
  generalize hP : G.comap ψA = P at φ
  generalize hQ : G.comap ψB = Q at φ
  generalize hR : (univ.filter fun p : Fin A.card × Fin B.card => G.Adj (ψA p.1) (ψB p.2)) = R
    at φ
  have hPadj : ∀ i j, P.Adj i j ↔ G.Adj (ψA i) (ψA j) := by intro i j; rw [← hP]; rfl
  have hQadj : ∀ i j, Q.Adj i j ↔ G.Adj (ψB i) (ψB j) := by intro i j; rw [← hQ]; rfl
  have hAo : ∀ i, ψA i ∉ Xᶜ := fun i => by rw [mem_compl, not_not]; exact hAX (hmA i)
  have hBo : ∀ j, ψB j ∉ X := fun j => mem_compl.1 (hBX' (hmB j))
  -- `P`
  have hPiso : ∀ i, ∃ j, P.Adj i j := by
    intro i
    obtain ⟨-, w, hw, h⟩ := mem_filter.1 (hmA i)
    obtain ⟨j, rfl⟩ := hsA w (mem_filter.2 ⟨hw, ψA i, hAX (hmA i), h.symm⟩)
    exact ⟨j, (hPadj _ _).2 h⟩
  have hPm : ∀ M, IsMatR P.Adj M → M.card < k := by
    intro M hM
    have := matR_map ψA hiA M hM (E' := fun a b => G.Adj a b ∧ a ∉ Xᶜ ∧ b ∉ Xᶜ)
      (fun p hp => ⟨(hPadj _ _).1 (hM.1 p hp), hAo _, hAo _⟩)
    rw [← this.2]
    exact matY_E G hL Xᶜ (by omega) _ this.1
  have hPdeg : ∀ i, P.degree i ≤ k - 1 := by
    intro i
    have h1 := adm_E G hL Xᶜ hSY (hAo i) ∅ ⟨by simp, by simp⟩
    rw [card_empty, zero_add] at h1
    have h2 : P.degree i ≤ (univ.filter fun w => G.Adj (ψA i) w ∧ w ∉ Xᶜ).card := by
      rw [← card_neighborFinset_eq_degree]
      refine card_le_card_of_injOn ψA (fun j hj => ?_) hiA.injOn
      rw [mem_coe, mem_neighborFinset] at hj
      rw [mem_coe, mem_filter]
      exact ⟨mem_univ _, (hPadj _ _).1 hj, hAo j⟩
    omega
  have hPe : #P.edgeFinset ≤ f := edges_le_f hk1 hf P hPm hPdeg
  have hAc : A.card ≤ 2 * f := by
    have := noiso_E P hPiso
    rw [Fintype.card_fin] at this
    omega
  -- `Q`
  have hQiso : ∀ j, ∃ j', Q.Adj j j' := by
    intro j
    obtain ⟨-, w, hw, h⟩ := mem_filter.1 (hmB j)
    obtain ⟨j', rfl⟩ := hsB w (mem_filter.2 ⟨hw, ψB j, hBX' (hmB j), h.symm⟩)
    exact ⟨j', (hQadj _ _).2 h⟩
  have hQm : ∀ M, IsMatR Q.Adj M → M.card < k := by
    intro M hM
    have := matR_map ψB hiB M hM (E' := fun a b => G.Adj a b ∧ a ∉ X ∧ b ∉ X)
      (fun p hp => ⟨(hQadj _ _).1 (hM.1 p hp), hBo _, hBo _⟩)
    rw [← this.2]
    exact matY_E G hL X (by omega) _ this.1
  have hQdeg : ∀ j, Q.degree j ≤ k - 1 := by
    intro j
    have h1 := adm_E G hL X hSX (hBo j) ∅ ⟨by simp, by simp⟩
    rw [card_empty, zero_add] at h1
    have h2 : Q.degree j ≤ (univ.filter fun w => G.Adj (ψB j) w ∧ w ∉ X).card := by
      rw [← card_neighborFinset_eq_degree]
      refine card_le_card_of_injOn ψB (fun j' hj => ?_) hiB.injOn
      rw [mem_coe, mem_neighborFinset] at hj
      rw [mem_coe, mem_filter]
      exact ⟨mem_univ _, (hQadj _ _).1 hj, hBo j'⟩
    omega
  have hQe : #Q.edgeFinset ≤ f := edges_le_f hk1 hf Q hQm hQdeg
  have hBc : B.card ≤ 2 * f := by
    have := noiso_E Q hQiso
    rw [Fintype.card_fin] at this
    omega
  -- the join
  have ha : A.card ≤ x := card_le_card hAX
  have hb : B.card ≤ y := card_le_card hBX'
  have hLJ := LF_iso_E φ hL
  have e1 : #G.edgeFinset = #(joinGraph 0 x y P Q R).edgeFinset :=
    SimpleGraph.Iso.card_edgeFinset_eq φ
  have e2 := OMA.P2605.Iso.card_cliques φ
  have hVJ := joinval_E t x y P Q R ha hb
  rw [← e1, e2] at hVJ
  have hlow0 := hlow
  rw [hVJ] at hlow
  -- bounds
  have hr : #R ≤ A.card * B.card := (card_le_univ _).trans (by simp)
  have hab : A.card * B.card ≤ x * y := Nat.mul_le_mul ha hb
  have hN : x * y ≤ n ^ 2 / 4 := by
    have := ar1 n y
    rwa [show n - y = x by omega] at this
  have hTP := tri_le_E P
  have hTQ := tri_le_E Q
  have hta := tau_le_E P Q R
  have hpa : 2 ^ A.card ≤ 2 ^ (2 * f) := Nat.pow_le_pow_right (by norm_num) hAc
  have hpb : 2 ^ B.card ≤ 2 ^ (2 * f) := Nat.pow_le_pow_right (by norm_num) hBc
  have hq1 : A.card * (A.card * B.card) ≤ (2 * f) * ((2 * f) * (2 * f)) :=
    Nat.mul_le_mul hAc (Nat.mul_le_mul hAc hBc)
  have hq2 : B.card * (B.card * A.card) ≤ (2 * f) * ((2 * f) * (2 * f)) :=
    Nat.mul_le_mul hBc (Nat.mul_le_mul hBc hAc)
  have hKb : #(P.cliqueFinset 3) + #(Q.cliqueFinset 3) + tau P Q R ≤ K := by omega
  obtain ⟨D, hDd⟩ : ∃ D, D = x * y - A.card * B.card + #R := ⟨_, rfl⟩
  have hD : D ≤ n ^ 2 / 4 := by omega
  rw [← hDd] at hlow
  obtain ⟨X', hX'⟩ : ∃ X', X' = x - A.card := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = y - B.card := ⟨_, rfl⟩
  rw [← hX', ← hY'] at hlow
  generalize hN4 : n ^ 2 / 4 = N4 at hlow hD hN
  have htD : t * D ≤ t * N4 := Nat.mul_le_mul_left t hD
  have htP : t * #P.edgeFinset ≤ t * f := Nat.mul_le_mul_left t hPe
  have htQ : t * #Q.edgeFinset ≤ t * f := Nat.mul_le_mul_left t hQe
  have hfX : f * X' ≤ f * x := Nat.mul_le_mul_left f (by omega)
  have hfY : f * Y' ≤ f * y := Nat.mul_le_mul_left f (by omega)
  have hfn : f * n = f * x + f * y := by rw [← hxy]; ring
  have hePf : #P.edgeFinset = f := by
    by_contra hne
    have h1 : (#P.edgeFinset + 1) * Y' ≤ f * Y' := Nat.mul_le_mul_right Y' (by omega)
    have h2 : #Q.edgeFinset * X' ≤ f * X' := Nat.mul_le_mul_right X' hQe
    have hYb : 2 * t * f + K + c.natAbs + 1 ≤ Y' := by omega
    push_cast at hlow
    have h1' : ((#P.edgeFinset : ℤ) + 1) * Y' ≤ f * Y' := by exact_mod_cast h1
    have h2' : (#Q.edgeFinset : ℤ) * X' ≤ f * X' := by exact_mod_cast h2
    have hYb' : 2 * (t : ℤ) * f + K + c.natAbs + 1 ≤ Y' := by exact_mod_cast hYb
    have htD' : (t : ℤ) * D ≤ t * N4 := by exact_mod_cast htD
    have htP' : (t : ℤ) * #P.edgeFinset ≤ t * f := by exact_mod_cast htP
    have htQ' : (t : ℤ) * #Q.edgeFinset ≤ t * f := by exact_mod_cast htQ
    have hfX' : (f : ℤ) * X' ≤ f * x := by exact_mod_cast hfX
    have hfY' : (f : ℤ) * Y' ≤ f * y := by exact_mod_cast hfY
    have hfn' : (f : ℤ) * n = f * x + f * y := by exact_mod_cast hfn
    have hKb' : ((#(P.cliqueFinset 3) : ℕ) : ℤ) + #(Q.cliqueFinset 3) + tau P Q R ≤ K := by
      exact_mod_cast hKb
    linarith
  have hQef : #Q.edgeFinset = f := by
    by_contra hne
    have h1 : (#Q.edgeFinset + 1) * X' ≤ f * X' := Nat.mul_le_mul_right X' (by omega)
    have h2 : #P.edgeFinset * Y' ≤ f * Y' := Nat.mul_le_mul_right Y' hPe
    have hXb : 2 * t * f + K + c.natAbs + 1 ≤ X' := by omega
    push_cast at hlow
    have h1' : ((#Q.edgeFinset : ℤ) + 1) * X' ≤ f * X' := by exact_mod_cast h1
    have h2' : (#P.edgeFinset : ℤ) * Y' ≤ f * Y' := by exact_mod_cast h2
    have hXb' : 2 * (t : ℤ) * f + K + c.natAbs + 1 ≤ X' := by exact_mod_cast hXb
    have htD' : (t : ℤ) * D ≤ t * N4 := by exact_mod_cast htD
    have htP' : (t : ℤ) * #P.edgeFinset ≤ t * f := by exact_mod_cast htP
    have htQ' : (t : ℤ) * #Q.edgeFinset ≤ t * f := by exact_mod_cast htQ
    have hfX' : (f : ℤ) * X' ≤ f * x := by exact_mod_cast hfX
    have hfY' : (f : ℤ) * Y' ≤ f * y := by exact_mod_cast hfY
    have hfn' : (f : ℤ) * n = f * x + f * y := by exact_mod_cast hfn
    have hKb' : ((#(P.cliqueFinset 3) : ℕ) : ℤ) + #(Q.cliqueFinset 3) + tau P Q R ≤ K := by
      exact_mod_cast hKb
    linarith
  have hadm : Admissible k f P Q R :=
    ⟨⟨hPiso, ⟨nu_lt_of P hPm hk1, hPdeg⟩, hePf⟩, ⟨hQiso, ⟨nu_lt_of Q hQm hk1, hQdeg⟩, hQef⟩,
      admissible_of_lf x y hk1 P Q R (by omega) (by omega) hLJ⟩
  have hPhi := hc.2 _ _ P Q R hadm
  have hV := valf_E t f x y n P Q R ha hb hxy hePf hQef
  rw [← e1, e2] at hV
  rw [hV, hN4] at hlow0
  have htxy : t * (x * y) ≤ t * N4 := Nat.mul_le_mul_left t hN
  have htxy' : (t : ℤ) * (x * y) ≤ t * N4 := by exact_mod_cast htxy
  push_cast at hlow0
  have hcP : c ≤ Phi f t P Q R := by linarith
  have hNxy : t * N4 ≤ t * (x * y) := by
    have : (t : ℤ) * N4 ≤ t * (x * y) := by linarith
    exact_mod_cast this
  have hNxy' : N4 ≤ x * y := Nat.le_of_mul_le_mul_left hNxy (by omega)
  refine ⟨?_, A.card, B.card, P, Q, R, x, y, hadm, le_antisymm hPhi hcP, hxy,
    (bal_E hxy (by rw [hN4]; exact hNxy')).1, (bal_E hxy (by rw [hN4]; exact hNxy')).2, ha, hb, ⟨φ⟩⟩
  rw [hV]
  push_cast
  linarith

theorem thm7 {k t f : ℕ} (hk : 3 ≤ k) (ht : 1 ≤ t) (hf : IsF k f) {c : ℤ}
    (hc : IsMaxPhi k t f c) :
    ∃ n₁ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W),
      n₁ ≤ Fintype.card W → LF G k →
      ((t * #G.edgeFinset + #(G.cliqueFinset 3) : ℕ) : ℤ) ≤
          ((t * (Fintype.card W ^ 2 / 4) + f * Fintype.card W : ℕ) : ℤ) + c ∧
      (((t * #G.edgeFinset + #(G.cliqueFinset 3) : ℕ) : ℤ) =
          ((t * (Fintype.card W ^ 2 / 4) + f * Fintype.card W : ℕ) : ℤ) + c →
        ∃ a b : ℕ, ∃ P : SimpleGraph (Fin a), ∃ Q : SimpleGraph (Fin b),
        ∃ R : Finset (Fin a × Fin b), ∃ x y : ℕ,
          Admissible k f P Q R ∧ Phi f t P Q R = c ∧ x + y = Fintype.card W ∧ x ≤ y + 1 ∧
          y ≤ x + 1 ∧ a ≤ x ∧ b ≤ y ∧ Nonempty (G ≃g joinGraph 0 x y P Q R)) := by
  obtain ⟨n₁, h₁⟩ := core_E hk ht hf hc
  refine ⟨n₁, fun W _ _ G hn hL => ?_⟩
  obtain ⟨Gm, hGm, hmaxm⟩ := (univ.filter fun G' : SimpleGraph W => LF G' k).exists_max_image
    (val6 t) ⟨G, mem_filter.2 ⟨mem_univ _, hL⟩⟩
  have hLm := (mem_filter.1 hGm).2
  have hmax' : ∀ G' : SimpleGraph W, LF G' k → val6 t G' ≤ val6 t Gm :=
    fun G' h => hmaxm G' (mem_filter.2 ⟨mem_univ _, h⟩)
  obtain ⟨heq, -⟩ := h₁ W Gm hn hLm hmax'
  have hGG := hmax' G hL
  rw [val6_eq_E, val6_eq_E] at hGG
  have hle : ((t * #G.edgeFinset + #(G.cliqueFinset 3) : ℕ) : ℤ) ≤
      ((t * #Gm.edgeFinset + #(Gm.cliqueFinset 3) : ℕ) : ℤ) := by
    exact_mod_cast (by omega : t * #G.edgeFinset + #(G.cliqueFinset 3) ≤
      t * #Gm.edgeFinset + #(Gm.cliqueFinset 3))
  refine ⟨hle.trans heq.le, fun hE => ?_⟩
  have hmaxG : ∀ G' : SimpleGraph W, LF G' k → val6 t G' ≤ val6 t G := by
    intro G' h
    have h1 := hmax' G' h
    rw [val6_eq_E, val6_eq_E] at h1 ⊢
    have h2 : t * #Gm.edgeFinset + #(Gm.cliqueFinset 3) ≤
        t * #G.edgeFinset + #(G.cliqueFinset 3) := by
      have : ((t * #Gm.edgeFinset + #(Gm.cliqueFinset 3) : ℕ) : ℤ) ≤
          ((t * #G.edgeFinset + #(G.cliqueFinset 3) : ℕ) : ℤ) := by rw [heq, hE]
      exact_mod_cast this
    omega
  exact (h₁ W G hn hL hmaxG).2

end Thm7E
end OMA.P2605

namespace OMA.P2605
open Finset Classical SimpleGraph OMA.S_arxiv_2605_04783_c2

noncomputable section Exist

lemma exists_InP {k f : ℕ} (hk : 1 ≤ k) (hf : IsF k f) : ∃ a, ∃ P : SimpleGraph (Fin a), InP k f P := by
  obtain ⟨⟨m, G, hG, hGe⟩, -⟩ := hf
  set S : Finset (Fin m) := univ.filter fun v => ∃ w, G.Adj v w with hS
  let ι : Fin S.card → Fin m := fun i => (S.equivFin.symm i : Fin m)
  have hι : Function.Injective ι := by
    intro i j h
    exact S.equivFin.symm.injective (Subtype.ext h)
  have hιS : ∀ i, ι i ∈ S := fun i => (S.equivFin.symm i).2
  have hsurj : ∀ v ∈ S, ∃ i, ι i = v := fun v hv =>
    ⟨S.equivFin ⟨v, hv⟩, by simp [ι]⟩
  have hadjS : ∀ u v, G.Adj u v → u ∈ S ∧ v ∈ S := fun u v h =>
    ⟨by simp only [hS, mem_filter, mem_univ, true_and]; exact ⟨v, h⟩,
     by simp only [hS, mem_filter, mem_univ, true_and]; exact ⟨u, h.symm⟩⟩
  set P := G.comap ι with hP
  refine ⟨S.card, P, ?_, ⟨?_, fun i => ?_⟩, ?_⟩
  · intro i
    have h1 := hιS i
    simp only [hS, mem_filter, mem_univ, true_and] at h1
    obtain ⟨w, hw⟩ := h1
    obtain ⟨j, rfl⟩ := hsurj w (hadjS _ _ hw).2
    exact ⟨j, hw⟩
  · refine nu_lt_of P (fun M hM => ?_) hk
    obtain ⟨hM', hc⟩ := matR_map ι hι M hM (E' := G.Adj) (fun p hp => hM.1 p hp)
    have := card_le_nu G hM'
    have := hG.1
    omega
  · have h1 : P.degree i ≤ G.degree (ι i) := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine card_le_card_of_injOn ι (fun j hj => ?_) (fun a _ b _ h => hι h)
      simp only [mem_coe, mem_neighborFinset] at hj ⊢
      exact hj
    exact h1.trans (hG.2 _)
  · have h2 : (opairs P.Adj).card = (opairs G.Adj).card := by
      refine card_bij (fun p _ => (ι p.1, ι p.2)) (fun p hp => ?_) (fun p _ q _ h => ?_)
        (fun q hq => ?_)
      · simp only [opairs, mem_filter, mem_univ, true_and] at hp ⊢
        exact hp
      · simp only [Prod.mk.injEq] at h
        exact Prod.ext (hι h.1) (hι h.2)
      · simp only [opairs, mem_filter, mem_univ, true_and] at hq
        obtain ⟨i, hi⟩ := hsurj _ (hadjS _ _ hq).1
        obtain ⟨j, hj⟩ := hsurj _ (hadjS _ _ hq).2
        refine ⟨(i, j), ?_, by simp [hi, hj]⟩
        simp only [opairs, mem_filter, mem_univ, true_and, hP, comap_adj, hi, hj]
        exact hq
    rw [card_opairs_adj, card_opairs_adj] at h2
    rw [← hGe]
    convert Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h2 using 2
    congr 1

lemma exists_c {k f : ℕ} (hk : 1 ≤ k) (hf : IsF k f) (t : ℕ) : ∃ c, IsMaxPhi k t f c := by
  set S : Set ℤ := {z | ∃ a b : ℕ, ∃ P : SimpleGraph (Fin a), ∃ Q : SimpleGraph (Fin b),
    ∃ R : Finset (Fin a × Fin b), Admissible k f P Q R ∧ Phi f t P Q R = z} with hS
  have hne : S.Nonempty := by
    obtain ⟨a, P, hP⟩ := exists_InP hk hf
    have hnu0 : ∀ (b : ℕ) (Q : SimpleGraph (Fin b)) (u : Fin a),
        nu (Q.induce (NA (∅ : Finset (Fin a × Fin b)) u : Set (Fin b))) ≤ 0 := by
      intro b Q u
      refine nu_lt_of _ (fun M hM => ?_) le_rfl
      rw [Nat.lt_one_iff, card_eq_zero, eq_empty_iff_forall_notMem]
      intro p hp
      have := p.1.2
      simp [NA] at this
    have hnu1 : ∀ v : Fin a,
        nu (P.induce (NB (∅ : Finset (Fin a × Fin a)) v : Set (Fin a))) ≤ 0 := by
      intro v
      refine nu_lt_of _ (fun M hM => ?_) le_rfl
      rw [Nat.lt_one_iff, card_eq_zero, eq_empty_iff_forall_notMem]
      intro p hp
      have := p.1.2
      simp [NB] at this
    refine ⟨_, a, a, P, P, ∅, ⟨hP, hP, fun u => ?_, fun v => ?_⟩, rfl⟩
    · have := hnu0 a P u; have := hP.2.1.2 u; omega
    · have := hnu1 v; have := hP.2.1.2 v; omega
  have hbdd : BddAbove S := by
    refine ⟨((2 * f + 2 * f * (2 * f)) * t + 2 * 2 ^ (2 * f) +
      (2 * f * (2 * f * (2 * f)) + 2 * f * (2 * f * (2 * f))) : ℕ), ?_⟩
    rintro z ⟨a, b, P, Q, R, hadm, rfl⟩
    have hPa := noiso_E P hadm.1.1
    have hQb := noiso_E Q hadm.2.1.1
    rw [Fintype.card_fin, hadm.1.2.2] at hPa
    rw [Fintype.card_fin, (hadm.2.1).2.2] at hQb
    have hR : #R ≤ a * b := by
      calc #R ≤ #(univ : Finset (Fin a × Fin b)) := card_le_univ R
        _ = a * b := by simp
    have hab : a * b ≤ 2 * f * (2 * f) := Nat.mul_le_mul hPa hQb
    have hNP : #(P.cliqueFinset 3) ≤ 2 ^ (2 * f) :=
      (tri_le_E P).trans (Nat.pow_le_pow_right (by norm_num) hPa)
    have hNQ : #(Q.cliqueFinset 3) ≤ 2 ^ (2 * f) :=
      (tri_le_E Q).trans (Nat.pow_le_pow_right (by norm_num) hQb)
    have htau := tau_le_E P Q R
    have h1 : a * (a * b) ≤ 2 * f * (2 * f * (2 * f)) :=
      Nat.mul_le_mul hPa (Nat.mul_le_mul hPa hQb)
    have h2 : b * (b * a) ≤ 2 * f * (2 * f * (2 * f)) :=
      Nat.mul_le_mul hQb (Nat.mul_le_mul hQb hPa)
    unfold Phi
    push_cast
    have hR' : ((#R : ℕ) : ℤ) ≤ 2 * f * (2 * f) := by exact_mod_cast hR.trans hab
    have hNP' : ((#(P.cliqueFinset 3) : ℕ) : ℤ) ≤ 2 ^ (2 * f) := by exact_mod_cast hNP
    have hNQ' : ((#(Q.cliqueFinset 3) : ℕ) : ℤ) ≤ 2 ^ (2 * f) := by exact_mod_cast hNQ
    have htau' : ((tau P Q R : ℕ) : ℤ) ≤ 2 * f * (2 * f * (2 * f)) + 2 * f * (2 * f * (2 * f)) := by
      exact_mod_cast htau.trans (add_le_add h1 h2)
    have h0 : (0 : ℤ) ≤ (a * b : ℕ) := by positivity
    have ht0 : (0 : ℤ) ≤ t := by positivity
    have hfa : (0 : ℤ) ≤ ((f * (a + b) : ℕ) : ℤ) := by positivity
    push_cast at h0 hfa
    nlinarith
  refine ⟨sSup S, ?_, fun a b P Q R h => le_csSup hbdd ⟨a, b, P, Q, R, h, rfl⟩⟩
  obtain ⟨a, b, P, Q, R, h, he⟩ := Int.csSup_mem hne hbdd
  exact ⟨a, b, P, Q, R, h, he⟩

end Exist
end OMA.P2605

namespace OMA.P2605
open Finset Classical SimpleGraph OMA.S_arxiv_2605_04783_c2

noncomputable section Final

lemma bal_mul {x y m : ℕ} (hm : x + y = m) (h1 : x ≤ y + 1) (h2 : y ≤ x + 1) :
    x * y = m ^ 2 / 4 := by
  rw [← half_E m]
  rcases (by omega : x = y ∨ x = y + 1 ∨ y = x + 1) with h | h | h
  · have e1 : m / 2 = x := by omega
    rw [e1, show m - x = y by omega]
  · have e1 : m / 2 = y := by omega
    rw [e1, show m - y = x by omega, mul_comm]
  · have e1 : m / 2 = x := by omega
    rw [e1, show m - x = y by omega]

lemma jt_val {k f : ℕ} (t x y : ℕ) {a b : ℕ} (P : SimpleGraph (Fin a)) (Q : SimpleGraph (Fin b))
    (R : Finset (Fin a × Fin b)) (hR : Admissible k f P Q R) (ha : a ≤ x) (hb : b ≤ y) :
    (#((joinGraph t x y P Q R).cliqueFinset 3) : ℤ) =
      ((t.choose 3 + (x + y) * t.choose 2 + t * (x * y) + f * (x + y) : ℕ) : ℤ) +
        Phi f t P Q R := by
  have h1 := joinval_E t x y P Q R ha hb
  have h2 := valf_E t f x y (x + y) P Q R ha hb rfl hR.1.2.2 (hR.2.1).2.2
  rw [h1] at h2
  rw [join_tri t x y P Q R ha hb]
  push_cast at h2 ⊢
  linarith

lemma back_dir {k t f : ℕ} (hk : 1 ≤ k) {c : ℤ} (n : ℕ) (G : SimpleGraph (Fin n))
    (h : ∃ a b : ℕ, ∃ P : SimpleGraph (Fin a), ∃ Q : SimpleGraph (Fin b),
        ∃ R : Finset (Fin a × Fin b), ∃ x y : ℕ,
          Admissible k f P Q R ∧ Phi f t P Q R = c ∧ x + y = n - t ∧ x ≤ y + 1 ∧ y ≤ x + 1 ∧
          a ≤ x ∧ b ≤ y ∧ Nonempty (G ≃g joinGraph t x y P Q R)) :
    (manyFk k t).Free G ∧ (#(G.cliqueFinset 3) : ℤ) = bound t f n c := by
  obtain ⟨a, b, P, Q, R, x, y, hR, hPhi, hxy, h1, h2, ha, hb, ⟨φ⟩⟩ := h
  refine ⟨(free_congr_right φ).2 (join_free x y hk P Q R hR ha hb t), ?_⟩
  rw [← Iso.card_cliques φ, jt_val t x y P Q R hR ha hb, hPhi, bound, hxy,
    bal_mul hxy h1 h2]

lemma big_bound (t f c : ℤ) (m : ℕ) (q : ℕ) (hq : (m : ℤ) ^ 2 - 3 ≤ 4 * q) (ht : 1 ≤ t)
    (hf : 0 ≤ f) (A B : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hm : 10 * t ^ 2 + 5 * t ^ 3 + 15 * t + 20 * |c| + 1 ≤ m) :
    (5 * t - 1) * ((m : ℤ) + t) ^ 2 ≤ 20 * (A + B + t * q + f * m + c) := by
  have hc : -|c| ≤ c := neg_abs_le c
  have hc0 : 0 ≤ |c| := abs_nonneg c
  have ht0 : 0 ≤ t := by linarith
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have e1 : 20 * (t * q) ≥ 5 * t * ((m : ℤ) ^ 2 - 3) := by nlinarith
  have e2 : (m : ℤ) * (m - 10 * t ^ 2) ≥ (m : ℤ) * (5 * t ^ 3 + 15 * t + 20 * |c| + 1) := by
    apply mul_le_mul_of_nonneg_left _ hm0; linarith
  have e3 : (m : ℤ) * (5 * t ^ 3 + 15 * t + 20 * |c| + 1) ≥ 5 * t ^ 3 + 15 * t + 20 * |c| + 1 := by
    have ht3 : (0 : ℤ) ≤ t ^ 3 := by positivity
    have ht2 : (0 : ℤ) ≤ t ^ 2 := by positivity
    have : (1 : ℤ) ≤ m := by linarith
    have hK : (0 : ℤ) ≤ 5 * t ^ 3 + 15 * t + 20 * |c| + 1 := by linarith
    exact le_mul_of_one_le_left hK this
  have e4 : 0 ≤ f * (m : ℤ) := mul_nonneg hf hm0
  have e5 : (5 * t - 1) * (2 * (m : ℤ) * t + t ^ 2) ≤ 10 * t ^ 2 * m + 5 * t ^ 3 := by
    nlinarith
  nlinarith

end Final
end OMA.P2605

namespace OMA.P2605
open Finset Classical SimpleGraph OMA.S_arxiv_2605_04783_c2

noncomputable section Final2

lemma bound_big {t f : ℕ} (c : ℤ) (ht : 1 ≤ t) (m : ℕ)
    (hm : 10 * t ^ 2 + 5 * t ^ 3 + 15 * t + 20 * c.natAbs + 1 ≤ m) :
    (((5 * t - 1) * (m + t) ^ 2 : ℕ) : ℤ) ≤ 20 * bound t f (m + t) c := by
  unfold bound
  simp only [Nat.add_sub_cancel]
  have h0 : m ^ 2 ≤ 4 * (m ^ 2 / 4) + 3 := by omega
  generalize m ^ 2 / 4 = q at h0 ⊢
  have hq : (m : ℤ) ^ 2 - 3 ≤ 4 * q := by
    have : ((m ^ 2 : ℕ) : ℤ) ≤ ((4 * q + 3 : ℕ) : ℤ) := by exact_mod_cast h0
    push_cast at this; linarith
  have hm' : 10 * (t : ℤ) ^ 2 + 5 * t ^ 3 + 15 * t + 20 * |c| + 1 ≤ m := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hm
  have := big_bound (t : ℤ) f c m q hq (by exact_mod_cast ht) (by positivity)
    (t.choose 3 : ℕ) ((m * t.choose 2 : ℕ) : ℤ) (by positivity) (by positivity) hm'
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 5 * t)]
  push_cast at this ⊢
  linarith

lemma join0_nbr {x y a b : ℕ} {P : SimpleGraph (Fin a)} {Q : SimpleGraph (Fin b)}
    {R : Finset (Fin a × Fin b)} (ha : a < x) (hb : b < y) (z : Fin 0 ⊕ (Fin x ⊕ Fin y)) :
    ∃ z', (joinGraph 0 x y P Q R).Adj z z' := by
  rcases z with i | u | w
  · exact i.elim0
  · refine ⟨.inr (.inr ⟨b, hb⟩), (join_adj_lr u ⟨b, hb⟩).2 fun _ hw => ?_⟩
    exact absurd hw (lt_irrefl _)
  · refine ⟨.inr (.inl ⟨a, ha⟩), (join_adj_rl ⟨a, ha⟩ w).2 fun hu _ => ?_⟩
    exact absurd hu (lt_irrefl _)

lemma cardW (n : ℕ) (T : Finset (Fin n)) :
    Fintype.card ((Tᶜ : Finset (Fin n)) : Set (Fin n)) = n - T.card := by
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]

theorem final : ∀ k t : ℕ, 3 ≤ k → 1 ≤ t → ∃ f : ℕ, ∃ c : ℤ, IsF k f ∧ IsMaxPhi k t f c ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ G : SimpleGraph (Fin n), (manyFk k t).Free G →
          (#(G.cliqueFinset 3) : ℤ) ≤ bound t f n c) ∧
      (∃ G : SimpleGraph (Fin n), (manyFk k t).Free G ∧
          (#(G.cliqueFinset 3) : ℤ) = bound t f n c) ∧
      ∀ G : SimpleGraph (Fin n),
        ((manyFk k t).Free G ∧ (#(G.cliqueFinset 3) : ℤ) = bound t f n c) ↔
        ∃ a b : ℕ, ∃ P : SimpleGraph (Fin a), ∃ Q : SimpleGraph (Fin b),
        ∃ R : Finset (Fin a × Fin b), ∃ x y : ℕ,
          Admissible k f P Q R ∧ Phi f t P Q R = c ∧ x + y = n - t ∧ x ≤ y + 1 ∧ y ≤ x + 1 ∧
          a ≤ x ∧ b ≤ y ∧ Nonempty (G ≃g joinGraph t x y P Q R) := by
  intro k t hk ht
  have hk1 : 1 ≤ k := by omega
  obtain ⟨f, hf⟩ := exists_f hk1
  obtain ⟨c, hc⟩ := exists_c hk1 hf t
  obtain ⟨n₂, hn₂⟩ := stab_T (k := k) (t := t) hk ht
  obtain ⟨n₁, hn₁⟩ := thm7 hk ht hf hc
  set N := 10 * t ^ 2 + 5 * t ^ 3 + 15 * t + 20 * c.natAbs + 1 with hN
  refine ⟨f, c, hf, hc, n₂ + t + n₁ + 4 * f + 2 * k + 2 + N, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + t := ⟨n - t, by omega⟩
  have hmt : m + t - t = m := Nat.add_sub_cancel m t
  have hbig := bound_big (f := f) c ht m (by omega)
  push_cast at hbig
  -- the core: for a free graph with many triangles
  have core : ∀ G : SimpleGraph (Fin (m + t)), (manyFk k t).Free G →
      (5 * t - 1) * (m + t) ^ 2 ≤ 20 * #(G.cliqueFinset 3) →
      (#(G.cliqueFinset 3) : ℤ) ≤ bound t f (m + t) c ∧
      ((#(G.cliqueFinset 3) : ℤ) = bound t f (m + t) c →
        ∃ a b : ℕ, ∃ P : SimpleGraph (Fin a), ∃ Q : SimpleGraph (Fin b),
        ∃ R : Finset (Fin a × Fin b), ∃ x y : ℕ,
          Admissible k f P Q R ∧ Phi f t P Q R = c ∧ x + y = m + t - t ∧ x ≤ y + 1 ∧
          y ≤ x + 1 ∧ a ≤ x ∧ b ≤ y ∧ Nonempty (G ≃g joinGraph t x y P Q R)) := by
    intro G hG hmany
    obtain ⟨T, hTc, hLF⟩ := hn₂ (m + t) (by omega) G hG hmany
    have hW := cardW (m + t) T
    rw [hTc, hmt] at hW
    obtain ⟨hle, heq⟩ := hn₁ _ (G.induce ((Tᶜ : Finset (Fin (m + t))) : Set (Fin (m + t))))
      (by rw [hW]; omega) hLF
    rw [hW] at hle heq
    have hsplit := tri_split (m + t) G T
    rw [hTc, hmt] at hsplit
    have hsplit' : #(G.cliqueFinset 3) ≤ t.choose 3 + m * t.choose 2 +
        t * #(G.induce ((Tᶜ : Finset (Fin (m + t))) : Set (Fin (m + t)))).edgeFinset +
        #((G.induce ((Tᶜ : Finset (Fin (m + t))) : Set (Fin (m + t)))).cliqueFinset 3) := by
      convert hsplit using 10 <;> congr
    have hsplitZ := (Nat.cast_le (α := ℤ)).2 hsplit'
    have hle' : ((t * #(G.induce ((Tᶜ : Finset (Fin (m + t))) : Set (Fin (m + t)))).edgeFinset +
        #((G.induce ((Tᶜ : Finset (Fin (m + t))) : Set (Fin (m + t)))).cliqueFinset 3) : ℕ) : ℤ) ≤
        ((t * (m ^ 2 / 4) + f * m : ℕ) : ℤ) + c := by
      convert hle using 10 <;> congr
    clear hle hsplit
    unfold bound
    rw [hmt]
    push_cast at hle' hsplitZ ⊢
    refine ⟨by linarith, fun hEq => ?_⟩
    have hX : ((t * #(G.induce ((Tᶜ : Finset (Fin (m + t))) : Set (Fin (m + t)))).edgeFinset +
        #((G.induce ((Tᶜ : Finset (Fin (m + t))) : Set (Fin (m + t)))).cliqueFinset 3) : ℕ) : ℤ) =
        ((t * (m ^ 2 / 4) + f * m : ℕ) : ℤ) + c := by
      push_cast; linarith
    obtain ⟨a, b, P, Q, R, x, y, hR, hPhi, hxy, h1, h2, ha, hb, ⟨φ⟩⟩ := heq (by convert hX using 10 <;> congr)
    have hPa := noiso_E P hR.1.1
    have hQb := noiso_E Q hR.2.1.1
    rw [Fintype.card_fin, hR.1.2.2] at hPa
    rw [Fintype.card_fin, (hR.2.1).2.2] at hQb
    have hax : a < x := by omega
    have hby : b < y := by omega
    have hGT : ∀ v, v ∉ T → ∃ w, w ∉ T ∧ G.Adj v w := by
      intro v hv
      let v' : ((Tᶜ : Finset (Fin (m + t))) : Set (Fin (m + t))) := ⟨v, by simpa using hv⟩
      obtain ⟨z', hz'⟩ := join0_nbr (P := P) (Q := Q) (R := R) hax hby (φ v')
      refine ⟨(φ.symm z').1, by simpa using (φ.symm z').2, ?_⟩
      have h3 : (G.induce ((Tᶜ : Finset (Fin (m + t))) : Set (Fin (m + t)))).Adj v' (φ.symm z') := by
        rw [← φ.map_adj_iff]; simpa using hz'
      exact h3
    have hsplitEq : #(G.cliqueFinset 3) = T.card.choose 3 + (m + t - T.card) * T.card.choose 2 +
        T.card * #(G.induce ((Tᶜ : Finset (Fin (m + t))) : Set (Fin (m + t)))).edgeFinset +
        #((G.induce ((Tᶜ : Finset (Fin (m + t))) : Set (Fin (m + t)))).cliqueFinset 3) := by
      rw [hTc, hmt]
      have : ((#(G.cliqueFinset 3) : ℕ) : ℤ) = ((t.choose 3 + m * t.choose 2 +
          t * #(G.induce ((Tᶜ : Finset (Fin (m + t))) : Set (Fin (m + t)))).edgeFinset +
          #((G.induce ((Tᶜ : Finset (Fin (m + t))) : Set (Fin (m + t)))).cliqueFinset 3) : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    have hT := tri_split_eq (m + t) G T (by omega) hGT (by convert hsplitEq using 10 <;> congr)
    exact ⟨a, b, P, Q, R, x, y, hR, hPhi, by omega, h1, h2, ha, hb,
      iso_join_T (m + t) t x y G T P Q R hTc hT φ⟩
  refine ⟨fun G hG => ?_, ?_, fun G => ⟨fun ⟨hG, hEq⟩ => ?_, fun h => back_dir hk1 _ G h⟩⟩
  · by_cases hm : (5 * t - 1) * (m + t) ^ 2 ≤ 20 * #(G.cliqueFinset 3)
    · exact (core G hG hm).1
    · push Not at hm
      have : ((20 * #(G.cliqueFinset 3) : ℕ) : ℤ) < (((5 * t - 1) * (m + t) ^ 2 : ℕ) : ℤ) := by
        exact_mod_cast hm
      push_cast at this
      linarith
  · obtain ⟨⟨a, b, P, Q, R, hR, hPhi⟩, -⟩ := hc
    have hPa := noiso_E P hR.1.1
    have hQb := noiso_E Q hR.2.1.1
    rw [Fintype.card_fin, hR.1.2.2] at hPa
    rw [Fintype.card_fin, (hR.2.1).2.2] at hQb
    set x := m / 2
    set y := m - m / 2
    have hcard : Fintype.card (Fin (m + t)) = Fintype.card (Fin t ⊕ (Fin x ⊕ Fin y)) := by
      simp only [Fintype.card_fin, Fintype.card_sum]; omega
    let e : Fin (m + t) ≃ Fin t ⊕ (Fin x ⊕ Fin y) := Fintype.equivOfCardEq hcard
    let G := (joinGraph t x y P Q R).map e.symm.toEmbedding
    have φ : G ≃g joinGraph t x y P Q R := (SimpleGraph.Iso.map e.symm _).symm
    exact ⟨G, back_dir hk1 _ G ⟨a, b, P, Q, R, x, y, hR, hPhi, by omega, by omega, by omega,
      by omega, by omega, ⟨φ⟩⟩⟩
  · have hmany : (5 * t - 1) * (m + t) ^ 2 ≤ 20 * #(G.cliqueFinset 3) := by
      have : (((5 * t - 1) * (m + t) ^ 2 : ℕ) : ℤ) ≤ ((20 * #(G.cliqueFinset 3) : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    exact (core G hG hmany).2 hEq

end Final2
end OMA.P2605

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_04783_c2.main := OMA.P2605.final
