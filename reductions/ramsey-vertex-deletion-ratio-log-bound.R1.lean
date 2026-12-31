import OMAStatements.S_ramsey_vertex_deletion_ratio_log_bound

/-!
Vertex deletion, rooted bicliques and two embedding tests
==========================================================

Li and Li, arXiv 2612.21986, Conjecture 3. Proposal by @bigdegenenergy,
statement by @cenyejinxi. See Wigderson, arXiv 2208.11181, Sections 2–3,
and the earlier notes by @Harry-Jing and @perturbedmuffin concerning
mixed neighbourhoods. Mathematics and Lean here by Astra (OpenAI Codex),
computing resources from @JohnnyHBomb.

Unconditional results in ZRam
------------------------------

Put H = G-v, n = |H|, R = r(H). Write red for the host graph P and
blue for its complement. The code only uses non-induced copies.

* degeneracy_bound sharpens the 4dR estimate in Wigderson, Proposition 3.1.
  For d ≥ 2 and H d-degenerate,

      (d−1) r(G) ≤ (d−1)(n+1) + d²(R−1).

  The leading coefficient one as d grows cannot be reduced. For every
  k ≥ 4 and n ≥ r(K_k) we compute r(G) = kn+1 and R = n on Wigderson's
  example, a universal vertex over K_k and n−k isolates. Here d = k−1.
  See supported_upper for all graphs whose H has support at most k,
  block_lower for the opposite inequality, pineapple for equality
  witnesses and logarithmic_lower for f(n) > log₄ n + 1/n when n ≥ 64.

* In a bad colouring on r(G)−1 vertices, partition around a vertex into
  its colour classes of sizes m ≥ l. Mixed neighbourhoods have size < R,
  so ml ≤ (m+l)(R−1). On the larger side, after swapping colours, there
  is no blue H and no red H inside a red neighbourhood. A minimal failure
  of blue embedding gives m < n+d(R−1). See divided for using both
  inequalities, and private_count and half_bound for another bound by
  exchanging vertices of a maximum clique.

* smooth_extension handles 2^(128 (1+floor(log₂ n))) ≤ R and n ≥ 8.
  Take b = floor(log₂ R / 128). Glue a separate K_{b,b} to H at every
  vertex, sharing just that vertex. The resulting J satisfies

      R ≤ r(J) ≤ R + floor(sqrt R).

  The first-moment estimate is a finite injection overwriting the
  colours of a monochromatic copy. It bounds degeneracy by 320b here.
  A vertex is bad for red if a set of at most |J| other vertices can
  prevent it from rooting a red K_{b,b}. On all bad vertices, every
  pair of sets of size at least 2^(12b) admits a vertex on the first
  side blue-adjacent to at least 15/16 of the other. Otherwise a
  binomial double count finds a common b-set with many partners even
  after private exclusions (common_set, bad_dense). A greedy embedding
  of J in blue now bounds the number of bad vertices. From the vertices
  good for both colours take a monochromatic H and attach the bicliques
  in turn, protecting all the other roots (simultaneous, wing_cost).

The open upper bound
--------------------

H1 and H2 are open. Both concern only graphs on n blocks of 2b vertices
with a spanning K_{b,b} in each block, log₂ n ≤ b ≤ n, and r(J) in the
exponential window displayed below. Both ask for blue embeddings in hosts
where every red neighbourhood misses a red J. H1 only treats expanding
red hosts. H2 only needs complementary induced pieces in two hosts, with
no condition on edges across that split.

Theorem main uses a large expanding induced subgraph or two large sets
with all crossing edges blue (expand_set, join_embedding). The smaller
Ramsey number regime follows unconditionally from induced_small and
core_degree. Conversely necessity follows by testing a cone on the
whole of J. Thus the two tests together are equivalent to Conjecture 3
using the known lower side, reproved here.
-/

namespace OMA.R_ramsey_vertex_deletion_ratio_log_bound_R1

open OMA.S_ramsey_vertex_deletion_ratio_log_bound
open Finset SimpleGraph

namespace ZRam

theorem two_colours {V : Type} (P : SimpleGraph V) (a b : ℕ) (s : Finset V)
    (hs : (a+b).choose a ≤ s.card) :
    (∃ A ⊆ s, a < A.card ∧ P.IsClique A) ∨ (∃ B ⊆ s, b < B.card ∧ Pᶜ.IsClique B) := by
  classical
  have h0 := Nat.choose_pos (show a ≤ a+b by omega)
  obtain ⟨x,hx⟩ := card_pos.mp (h0.trans_le hs)
  induction a generalizing b s x with
  | zero => exact Or.inl ⟨{x},singleton_subset_iff.mpr hx,by simp,by simp⟩
  | succ a iha =>
    induction b generalizing s x with
    | zero => exact Or.inr ⟨{x},singleton_subset_iff.mpr hx,by simp,by simp⟩
    | succ b ihb =>
      let S := s.erase x
      let R := S.filter (P.Adj x)
      let B := S.filter (fun y => ¬ P.Adj x y)
      have hR : R ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
      have hB : B ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
      have h : R.card+B.card=s.card-1 :=
        (card_filter_add_card_filter_not (s := S) (P.Adj x)).trans (card_erase_of_mem hx)
      change (a+1+b).succ.choose a.succ ≤ s.card at hs
      rw [Nat.choose_succ_succ,Nat.succ_eq_add_one] at hs
      by_cases hr : (a+(b+1)).choose a ≤ R.card
      · have pr := Nat.choose_pos (show a ≤ a+(b+1) by omega)
        obtain ⟨y,hy⟩ := card_pos.mp (pr.trans_le hr)
        rcases iha (b+1) R hr pr y hy with ⟨C,sub,hc,cl⟩|⟨C,sub,hc,cl⟩
        · have e : x ∉ C := fun h => ((mem_filter.mp (sub h)).2).ne rfl
          refine Or.inl ⟨insert x C,insert_subset hx (sub.trans hR),by rw [card_insert_of_notMem e]; omega,?_⟩
          rw [coe_insert]
          exact cl.insert (fun y hy _ => (mem_filter.mp (sub hy)).2)
        · exact Or.inr ⟨C,sub.trans hR,hc,cl⟩
      · have hb : (a+1+b).choose (a+1) ≤ B.card := by
          rw [show a+1+b = a+(b+1) by omega] at hs ⊢
          omega
        have pb := Nat.choose_pos (show a+1 ≤ a+1+b by omega)
        obtain ⟨y,hy⟩ := card_pos.mp (pb.trans_le hb)
        rcases ihb B hb pb y hy with ⟨C,sub,hc,cl⟩|⟨C,sub,hc,cl⟩
        · exact Or.inl ⟨C,sub.trans hB,hc,cl⟩
        · have e : x ∉ C := fun h => notMem_erase _ _ (mem_filter.mp (sub h)).1
          refine Or.inr ⟨insert x C,insert_subset hx (sub.trans hB),by rw [card_insert_of_notMem e]; omega,?_⟩
          rw [coe_insert]
          exact cl.insert (fun y hy hne => (P.compl_adj _ _).mpr ⟨hne,(mem_filter.mp (sub hy)).2⟩)

theorem from_clique {V W : Type} [Fintype V] {P : SimpleGraph W} (G : SimpleGraph V)
    {A : Finset W} (h : Fintype.card V ≤ A.card) (hc : P.IsClique A) : G ⊑ P := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card ↥A by simpa using h)
  let hi := e.trans (Function.Embedding.subtype (· ∈ A))
  refine ⟨⟨⟨hi,?_⟩,hi.injective⟩⟩
  intro x y hxy
  exact hc (e x).property (e y).property (hi.injective.ne hxy.ne)

theorem finite_ramsey {V : Type} [Fintype V] (G : SimpleGraph V) :
    {N : ℕ | ∀ P : SimpleGraph (Fin N), G ⊑ P ∨ G ⊑ Pᶜ}.Nonempty := by
  let a := Fintype.card V
  refine ⟨(a+a).choose a,fun P => ?_⟩
  rcases two_colours P a a univ (by simp) with ⟨A,_,ha,h⟩|⟨A,_,ha,h⟩
  · exact Or.inl (from_clique G ha.le h)
  · exact Or.inr (from_clique G ha.le h)

theorem at_threshold {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∀ P : SimpleGraph (Fin (ramseyNumber G)), G ⊑ P ∨ G ⊑ Pᶜ :=
  Nat.sInf_mem (finite_ramsey G)

theorem lower {V : Type} [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ ramseyNumber G := by
  rcases at_threshold G ⊥ with h|h <;> simpa using Fintype.card_le_of_embedding h.some.toEmbedding

end ZRam

namespace ZRam

theorem on_set {V W : Type} [Fintype V] (H : SimpleGraph V) (P : SimpleGraph W)
    {s : Finset W} (h : ramseyNumber H ≤ s.card) :
    (∃ e : H.Copy P, ∀ x, e x ∈ s) ∨ (∃ e : H.Copy Pᶜ, ∀ x, e x ∈ s) := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (ramseyNumber H)) ≤ Fintype.card ↥s by simpa using h)
  let g := j.trans (Function.Embedding.subtype (· ∈ s))
  rcases at_threshold H (P.comap g) with r|b
  · let e := r.some
    let f : (P.comap g).Copy P := ⟨⟨g,fun a => comap_adj.mp a⟩,g.injective⟩
    exact Or.inl ⟨f.comp e,fun x => (j (e x)).property⟩
  · let e := b.some
    let f : (P.comap g)ᶜ.Copy Pᶜ := ⟨⟨g,fun a =>
      (P.compl_adj _ _).mpr ⟨g.injective.ne a.ne,((P.comap g).compl_adj _ _ |>.mp a).2⟩⟩,g.injective⟩
    exact Or.inr ⟨f.comp e,fun x => (j (e x)).property⟩

theorem on_host {V W : Type} [Fintype V] [Fintype W] (H : SimpleGraph V) (P : SimpleGraph W)
    (h : ramseyNumber H ≤ Fintype.card W) : H ⊑ P ∨ H ⊑ Pᶜ := by
  rcases on_set H P (s := univ) (by simpa using h) with ⟨e,_⟩|⟨e,_⟩
  · exact Or.inl ⟨e⟩
  · exact Or.inr ⟨e⟩

theorem subgraph_le {V W : Type} [Fintype V] [Fintype W] {H : SimpleGraph V} {G : SimpleGraph W}
    (s : H ⊑ G) : ramseyNumber H ≤ ramseyNumber G := by
  apply Nat.sInf_le
  intro P
  exact (at_threshold G P).imp s.trans s.trans

theorem witness {V : Type} {G : SimpleGraph V} {n : ℕ} (h : n < ramseyNumber G) :
    ∃ P : SimpleGraph (Fin n), ¬ G ⊑ P ∧ ¬ G ⊑ Pᶜ := by
  by_contra! hn
  exact h.not_ge (Nat.sInf_le (show ∀ P : SimpleGraph (Fin n), G ⊑ P ∨ G ⊑ Pᶜ from
    fun P => or_iff_not_imp_left.mpr (fun hP => hn P ⟨fun g => hP ⟨g⟩⟩)))

theorem add_apex {V W : Type} {G : SimpleGraph V} {v : V} {P : SimpleGraph W}
    (x : W) (e : (G.induce ({v}ᶜ : Set V)).Copy P) (h : ∀ y, P.Adj x (e y)) :
    G ⊑ P := by
  classical
  let g : V → W := fun a => if ha : a = v then x else e ⟨a,ha⟩
  have hx : g v = x := dif_pos rfl
  have hg : ∀ a, ∀ ha : a ≠ v, g a = e ⟨a,ha⟩ := by
    intro a ha
    exact dif_neg ha
  refine ⟨⟨⟨g,?_⟩,?_⟩⟩
  · intro a b hab
    by_cases ha : a=v
    · subst a
      rw [hx,hg b hab.ne.symm]
      exact h _
    by_cases hb : b=v
    · subst b
      rw [hx,hg a ha]
      exact (h _).symm
    rw [hg a ha,hg b hb]
    exact e.toHom.map_adj (induce_adj.mpr hab)
  · intro a b ht
    change g a = g b at ht
    by_cases ha : a=v
    · subst a
      by_contra hn
      rw [hx,hg b (Ne.symm hn)] at ht
      exact (h _).ne ht
    by_cases hb : b=v
    · subst b
      rw [hx,hg a ha] at ht
      exact ((h _).ne ht.symm).elim
    rw [hg a ha,hg b hb] at ht
    exact congrArg Subtype.val (e.injective ht)

theorem residual_size {n : ℕ} (v : Fin (n+1)) :
    Fintype.card ↥({v}ᶜ : Set (Fin (n+1))) = n := by
  change Fintype.card {x : Fin (n+1) // ¬x ∈ ({v} : Set (Fin (n+1)))} = n
  rw [Fintype.card_subtype_compl]
  simp

end ZRam

namespace ZRam

theorem red_neighbourhood {U V W : Type} {G : SimpleGraph U} {P : SimpleGraph W}
    {v : U} (h : ¬ G ⊑ P) {j : V ↪ W} {x : W} (hj : ∀ y, P.Adj x (j y)) :
    ¬ G.induce ({v}ᶜ : Set U) ⊑ P.comap j := by
  intro hc
  let f : (P.comap j).Copy P := ⟨⟨j,fun a => comap_adj.mp a⟩,j.injective⟩
  exact h (add_apex x (f.comp hc.some) (fun y => hj _))

theorem local_obstruction {U V W : Type} {G : SimpleGraph U} {P : SimpleGraph W}
    {v : U} (h : ¬ G ⊑ P) (hb : ¬ G ⊑ Pᶜ) {j : V ↪ W} {x : W}
    (hj : ∀ y, Pᶜ.Adj x (j y)) :
    let H := G.induce ({v}ᶜ : Set U)
    ¬ H ⊑ (P.comap j)ᶜ ∧ ∀ e : H.Copy (P.comap j), ∀ z : V, ¬ ∀ i, (P.comap j).Adj z (e i) := by
  intro H
  constructor
  · have u : (P.comap j)ᶜ = Pᶜ.comap j := by
      ext a b
      simp only [compl_adj,comap_adj,j.injective.ne_iff]
    rw [u]
    exact red_neighbourhood hb hj
  · intro e z hz
    let f : (P.comap j).Copy P := ⟨⟨j,fun a => comap_adj.mp a⟩,j.injective⟩
    exact h (add_apex (j z) (f.comp e) hz)

theorem select_host {U W : Type} [Fintype W] [Nonempty W]
    {G : SimpleGraph U} (v : U) {P : SimpleGraph W} (h : ¬ G ⊑ P) (hb : ¬ G ⊑ Pᶜ) :
    let H := G.induce ({v}ᶜ : Set U)
    ∃ m : ℕ, Fintype.card W ≤ 2*m+1 ∧ ∃ Q : SimpleGraph (Fin m),
      ¬ H ⊑ Qᶜ ∧ ∀ e : H.Copy Q, ∀ z, ¬ ∀ i, Q.Adj z (e i) := by
  classical
  intro H
  let x := Classical.arbitrary W
  let B := (univ.erase x).filter (fun y => ¬ P.Adj x y)
  let R := (univ.erase x).filter (P.Adj x)
  have h0 : R.card+B.card=Fintype.card W - 1 := by
    rw [← card_univ,← card_erase_of_mem (mem_univ x)]
    exact card_filter_add_card_filter_not _
  rcases le_total R.card B.card with e|e
  · let j := (Fintype.equivFin ↥B).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ B))
    have hj : ∀ y, Pᶜ.Adj x (j y) := by
      intro y
      obtain ⟨h1,h2⟩ := mem_filter.mp ((Fintype.equivFin ↥B).symm y).property
      exact (P.compl_adj _ _).mpr ⟨(mem_erase.mp h1).1.symm,h2⟩
    exact ⟨Fintype.card ↥B,by rw [Fintype.card_coe]; omega,P.comap j,local_obstruction h hb hj⟩
  · let j := (Fintype.equivFin ↥R).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ R))
    have hj : ∀ y, Pᶜᶜ.Adj x (j y) := by
      rw [compl_compl]
      exact fun y => (mem_filter.mp ((Fintype.equivFin ↥R).symm y).property).2
    exact ⟨Fintype.card ↥R,by rw [Fintype.card_coe]; omega,Pᶜ.comap j,
      local_obstruction hb (by rwa [compl_compl]) hj⟩

theorem small_star {V W : Type} [Fintype V] {H : SimpleGraph V} {P : SimpleGraph W}
    (hb : ¬ H ⊑ Pᶜ) (hr : ∀ e : H.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i))
    {s : Finset W} {x : W} (h : ∀ y ∈ s, P.Adj x y) : s.card < ramseyNumber H := by
  by_contra! he
  rcases on_set H P he with ⟨f,hf⟩|⟨f,_⟩
  · exact hr f x fun y => h (f y) (hf y)
  exact hb ⟨f⟩

end ZRam

namespace ZRam

theorem mixed {U W : Type} [Fintype U] {G : SimpleGraph U} (v : U)
    {P : SimpleGraph W} (h : ¬ G ⊑ P) (hb : ¬ G ⊑ Pᶜ)
    {s : Finset W} {x y : W} (hr : ∀ z ∈ s, P.Adj x z) (hu : ∀ z ∈ s, Pᶜ.Adj y z) :
    s.card < ramseyNumber (G.induce ({v}ᶜ : Set U)) := by
  classical
  by_contra! he
  rcases on_set _ P he with ⟨f,hf⟩|⟨f,hf⟩
  · exact h (add_apex x f (fun i => hr _ (hf i)))
  · exact hb (add_apex y f (fun i => hu _ (hf i)))

theorem crossing {U W : Type} [Fintype U] {G : SimpleGraph U} (v : U) {P : SimpleGraph W}
    (h : ¬ G ⊑ P) (hb : ¬ G ⊑ Pᶜ) {R B : Finset W} {x : W}
    (hr : ∀ y ∈ R, P.Adj x y) (hu : ∀ z ∈ B, Pᶜ.Adj x z) :
    R.card*B.card ≤ (R.card+B.card)*(ramseyNumber (G.induce ({v}ᶜ : Set U))-1) := by
  classical
  let t := ramseyNumber (G.induce ({v}ᶜ : Set U))-1
  let f : W → W → ℕ := fun y z => if P.Adj y z then 1 else 0
  let g : W → W → ℕ := fun y z => if Pᶜ.Adj z y then 1 else 0
  have a : ∑ y ∈ R, ∑ z ∈ B, f y z ≤ R.card * t := by
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro y _
    change ∑ z ∈ B, (if P.Adj y z then 1 else 0 : ℕ) ≤ t
    rw [← card_filter]
    have hi := mixed v h hb (x := y) (y := x) (s := B.filter (P.Adj y))
      (fun _ hz => (mem_filter.mp hz).2) (fun z hz => hu z (mem_filter.mp hz).1)
    exact Nat.le_sub_one_of_lt hi
  have b : ∑ y ∈ R, ∑ z ∈ B, g y z ≤ B.card * t := by
    rw [sum_comm,← smul_eq_mul]
    apply sum_le_card_nsmul
    intro z _
    change ∑ y ∈ R, (if Pᶜ.Adj z y then 1 else 0 : ℕ) ≤ t
    rw [← card_filter]
    have hi := mixed v h hb (x := x) (y := z) (s := R.filter (Pᶜ.Adj z))
      (fun y hy => hr y (mem_filter.mp hy).1) (fun _ hy => (mem_filter.mp hy).2)
    exact Nat.le_sub_one_of_lt hi
  have e : ∀ y ∈ R, ∀ z ∈ B, f y z + g y z = 1 := by
    intro y hy z hz
    have ne : z ≠ y := fun eq => ((P.compl_adj x z).mp (hu z hz)).2 (eq.symm ▸ hr y hy)
    have he : P.Adj z y ↔ P.Adj y z := ⟨Adj.symm,Adj.symm⟩
    unfold f g
    by_cases j : P.Adj y z <;> simp [compl_adj,he,ne,j]
  calc
    _ = ∑ _ ∈ R, ∑ _ ∈ B, (1:ℕ) := by simp
    _ = ∑ y ∈ R, ∑ z ∈ B, (f y z + g y z) :=
      sum_congr rfl fun y hy => sum_congr rfl fun z hz => (e y hy z hz).symm
    _ ≤ _ := by simp only [sum_add_distrib,add_mul]; exact Nat.add_le_add a b

theorem small_side {a b d : ℕ} (h : a*b ≤ (a+b)*d) (he : b ≤ a) : b ≤ 2*d := by
  rcases eq_zero_or_pos a with e|e
  · omega
  apply Nat.le_of_mul_le_mul_left _ e
  calc
    a*b ≤ (a+b)*d := h
    _ ≤ (a+a)*d := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem split_host {U W : Type} [Fintype U] [Fintype W] [Nonempty W]
    {G : SimpleGraph U} (v : U) {P : SimpleGraph W} (h : ¬ G ⊑ P) (hb : ¬ G ⊑ Pᶜ) :
    let H := G.induce ({v}ᶜ : Set U)
    ∃ m l : ℕ, l ≤ m ∧ Fintype.card W = m+l+1 ∧
      m*l ≤ (m+l)*(ramseyNumber H-1) ∧ ∃ Q : SimpleGraph (Fin m),
      ¬ H ⊑ Qᶜ ∧ ∀ e : H.Copy Q, ∀ z, ¬ ∀ i, Q.Adj z (e i) := by
  classical
  intro H
  let x := Classical.arbitrary W
  let B := (univ.erase x).filter (fun y => ¬ P.Adj x y)
  let R := (univ.erase x).filter (P.Adj x)
  have h0 : R.card+B.card=Fintype.card W - 1 := by
    rw [← card_univ,← card_erase_of_mem (mem_univ x)]
    exact card_filter_add_card_filter_not _
  have hpos : 0 < Fintype.card W := Fintype.card_pos
  have hh : R.card*B.card ≤ (R.card+B.card)*(ramseyNumber H-1) :=
    crossing v h hb (x := x) (fun _ hy => (mem_filter.mp hy).2)
      (fun z hz => (P.compl_adj _ _).mpr ⟨(mem_erase.mp (mem_filter.mp hz).1).1.symm,(mem_filter.mp hz).2⟩)
  rcases le_total R.card B.card with e|e
  · let j := (Fintype.equivFin ↥B).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ B))
    have hj : ∀ y, Pᶜ.Adj x (j y) := by
      intro y
      obtain ⟨h1,h2⟩ := mem_filter.mp ((Fintype.equivFin ↥B).symm y).property
      exact (P.compl_adj _ _).mpr ⟨(mem_erase.mp h1).1.symm,h2⟩
    refine ⟨Fintype.card ↥B,R.card,?_,?_,?_,P.comap j,local_obstruction h hb hj⟩
    · rwa [Fintype.card_coe]
    · rw [Fintype.card_coe]; omega
    · rwa [Fintype.card_coe,mul_comm B.card,add_comm B.card]
  · let j := (Fintype.equivFin ↥R).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ R))
    have hj : ∀ y, Pᶜᶜ.Adj x (j y) := by
      rw [compl_compl]
      exact fun y => (mem_filter.mp ((Fintype.equivFin ↥R).symm y).property).2
    refine ⟨Fintype.card ↥R,B.card,?_,?_,?_,Pᶜ.comap j,
      local_obstruction hb (by rwa [compl_compl]) hj⟩
    · rwa [Fintype.card_coe]
    · rw [Fintype.card_coe]; omega
    · rwa [Fintype.card_coe]

end ZRam

namespace ZRam

theorem extend_one {V W : Type} [DecidableEq V] {H : SimpleGraph V} {P : SimpleGraph W}
    {s : Finset V} {x : V} {f : V → W} (inj : Set.InjOn f (↑(s.erase x) : Set V))
    (hf : ∀ a ∈ s.erase x, ∀ b ∈ s.erase x, H.Adj a b → Pᶜ.Adj (f a) (f b))
    {y : W} (fresh : ∀ b ∈ s.erase x, y ≠ f b)
    (free : ∀ b ∈ s, H.Adj x b → ¬ P.Adj y (f b)) :
    ∃ g : V → W, Set.InjOn g (↑s : Set V) ∧
      ∀ a ∈ s, ∀ b ∈ s, H.Adj a b → Pᶜ.Adj (g a) (g b) := by
  let g : V → W := fun a => if a=x then y else f a
  have h : ∀ b ∈ s, H.Adj x b → Pᶜ.Adj y (g b) := by
    intro b hb hxb
    rw [show g b = f b from if_neg hxb.ne.symm]
    exact (P.compl_adj _ _).mpr ⟨fresh b (mem_erase.mpr ⟨hxb.ne.symm,hb⟩),free b hb hxb⟩
  refine ⟨g,?_,?_⟩
  · intro a ha b hb e
    unfold g at e
    by_cases ha' : a=x
    · by_cases hb' : b=x
      · exact ha'.trans hb'.symm
      rw [if_pos ha',if_neg hb'] at e
      exact (fresh b (mem_erase.mpr ⟨hb',hb⟩) e).elim
    by_cases hb' : b=x
    · rw [if_neg ha',if_pos hb'] at e
      exact (fresh a (mem_erase.mpr ⟨ha',ha⟩) e.symm).elim
    rw [if_neg ha',if_neg hb'] at e
    exact inj (mem_erase.mpr ⟨ha',ha⟩) (mem_erase.mpr ⟨hb',hb⟩) e
  · intro a ha b hb hab
    by_cases ha' : a=x
    · subst a
      rw [show g x = y from if_pos rfl]
      exact h b hb hab
    by_cases hb' : b=x
    · subst b
      rw [show g x = y from if_pos rfl]
      exact (h a ha hab.symm).symm
    rw [show g a = f a from if_neg ha',show g b = f b from if_neg hb']
    exact hf a (mem_erase.mpr ⟨ha',ha⟩) b (mem_erase.mpr ⟨hb',hb⟩) hab

theorem critical_set {V W : Type} [Fintype V] [Nonempty W] [DecidableEq V]
    {H : SimpleGraph V} {P : SimpleGraph W} (hb : ¬ H ⊑ Pᶜ) :
    let Good := fun (s : Finset V) (f : V → W) => Set.InjOn f (↑s : Set V) ∧
      ∀ a ∈ s, ∀ b ∈ s, H.Adj a b → Pᶜ.Adj (f a) (f b)
    ∃ s : Finset V, s.Nonempty ∧ (¬ ∃ f, Good s f) ∧
      (∀ u : Finset V, u.card < s.card → ∃ f, Good u f) ∧
      ∀ x ∈ s, ∀ f, Good (s.erase x) f → ∀ y : W,
        (∀ b ∈ s.erase x, y ≠ f b) → ∃ b ∈ s, H.Adj x b ∧ P.Adj y (f b) := by
  classical
  intro Good
  let A := univ.filter (fun s : Finset V => ¬∃ f, Good s f)
  have hu : univ ∈ A := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨f,hi,he⟩
    exact hb ⟨⟨⟨f,fun h => he _ (mem_univ _) _ (mem_univ _) h⟩,fun _ _ h =>
      hi (mem_univ _) (mem_univ _) h⟩⟩
  obtain ⟨s,hs,hmin⟩ := exists_min_image A Finset.card ⟨_,hu⟩
  have hbad := (mem_filter.mp hs).2
  refine ⟨s,?_,hbad,?_,?_⟩
  · by_contra! he
    rw [he] at hbad
    exact hbad ⟨fun _ => Classical.arbitrary W,by simp [Good]⟩
  · intro u h
    by_contra he
    exact h.not_ge (hmin u (mem_filter.mpr ⟨mem_univ _,he⟩))
  · intro x _ f hf y hy
    by_contra! he
    exact hbad (extend_one (H := H) (P := P) hf.1 hf.2 hy he)

theorem core_degree {V W : Type} [Fintype V] [Fintype W] [Nonempty W]
    {H : SimpleGraph V} [DecidableRel H.Adj] {P : SimpleGraph W}
    (hb : ¬ H ⊑ Pᶜ) (hr : ∀ e : H.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) :
    ∃ s : Finset V, s.Nonempty ∧ ∀ x ∈ s,
      Fintype.card W < s.card + (s.filter (H.Adj x)).card*(ramseyNumber H - 1) := by
  classical
  obtain ⟨s,hs,_,hm,h⟩ := critical_set hb
  refine ⟨s,hs,?_⟩
  intro x hx
  obtain ⟨f,hf⟩ := hm (s.erase x) (card_lt_card (erase_ssubset hx))
  let N : V → Finset W := fun b => univ.filter (P.Adj (f b))
  let T := s.filter (H.Adj x)
  have hn : ∀ b ∈ T, (N b).card ≤ ramseyNumber H - 1 :=
    fun b _ => Nat.le_sub_one_of_lt (small_star hb hr (x := f b) (fun _ hy => (mem_filter.mp hy).2))
  have sub : univ ⊆ (s.erase x).image f ∪ T.biUnion N := by
    intro y _
    by_cases hy : y ∈ (s.erase x).image f
    · exact mem_union_left _ hy
    have h1 : ∀ b ∈ s.erase x, y ≠ f b := fun b hh e => hy (mem_image.mpr ⟨b,hh,e.symm⟩)
    obtain ⟨b,hb,hxb,hyb⟩ := h x hx f hf y h1
    exact mem_union_right _ (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hb,hxb⟩,
      mem_filter.mpr ⟨mem_univ _,hyb.symm⟩⟩)
  apply lt_of_le_of_lt (b := ((s.erase x).image f ∪ T.biUnion N).card)
    (by rw [← card_univ]; exact card_le_card sub)
  exact lt_of_le_of_lt (card_union_le _ _)
    (Nat.add_lt_add_of_lt_of_le (lt_of_le_of_lt card_image_le (card_lt_card (erase_ssubset hx)))
      (card_biUnion_le_card_mul T N _ hn))

end ZRam

namespace ZRam

theorem tangent {m l a K : ℕ} (hl : l ≤ m) (hp : m*l ≤ (m+l)*a)
    (hk : m ≤ K) : (m+l)*K ≤ (m+l)*a + K^2 := by
  have hv : (m+l)*(K-m) ≤ (K+m)*(K-m) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add (by omega) (by omega))
  rw [Nat.mul_sub,Nat.mul_sub] at hv
  have ha := Nat.mul_le_mul_left (m+l) hk
  have hb := Nat.mul_le_mul_left (K+m) hk
  nlinarith

theorem divided {m l a k b : ℕ} (hl : l ≤ m) (hp : m*l ≤ (m+l)*a)
    (hk : m ≤ k+(b+1)*a) :
    b*(m+l+2) ≤ b*(k+2)+(b+1)^2*a := by
  by_cases ha : a = 0
  · subst a
    simp only [mul_zero,nonpos_iff_eq_zero,mul_eq_zero] at hp
    have e : l=0 := by omega
    rw [e,add_zero,mul_zero,add_zero]
    simp only [mul_zero,add_zero] at hk
    exact Nat.mul_le_mul_left _ (by omega)
  have hh := tangent hl hp hk
  have h : b*(m+l) ≤ b*k+(b+1)^2*a := by
    by_cases hx : m+l ≤ k+(b+2)*a
    · apply le_trans (Nat.mul_le_mul_left b hx)
      rw [mul_add,← mul_assoc b]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by nlinarith : b*(b+2) ≤ (b+1)^2)) _
    · apply Nat.le_of_mul_le_mul_right _ (show 0 < a by omega)
      have ht := Nat.mul_le_mul_right k (le_of_not_ge hx)
      nlinarith only [hh,ht]
  nlinarith only [h]

theorem core_witness {U : Type} [Fintype U] [DecidableEq U] (G : SimpleGraph U) (v : U)
    (hG : 2 < ramseyNumber G) :
    let H := G.induce ({v}ᶜ : Set U)
    ∃ m l : ℕ, l ≤ m ∧ ramseyNumber G = m+l+2 ∧
      m*l ≤ (m+l)*(ramseyNumber H-1) ∧
      ∃ Q : SimpleGraph (Fin m), (¬ H ⊑ Qᶜ) ∧
        (∀ e : H.Copy Q, ∀ z, ¬ ∀ i, Q.Adj z (e i)) ∧ 0 < m := by
  intro H
  let g := ramseyNumber G - 1
  have hg : 1 < g := by unfold g; omega
  have : NeZero g := ⟨by omega⟩
  obtain ⟨P,h,hb⟩ := witness (G := G) (n := g) (by unfold g; omega)
  obtain ⟨m,l,hl,he,hp,Q,h1,h2⟩ := split_host v h hb
  rw [Fintype.card_fin] at he
  have hgg : ramseyNumber G = g+1 := by unfold g; omega
  exact ⟨m,l,hl,by omega,hp,Q,h1,h2,by omega⟩

theorem weighted_bound {U : Type} [Fintype U] [DecidableEq U] (G : SimpleGraph U) (v : U)
    [DecidableRel G.Adj] {k b : ℕ} :
    let H := G.induce ({v}ᶜ : Set U)
    (∀ s : Finset ↥({v}ᶜ : Set U), s.Nonempty → ∃ x ∈ s,
      s.card + (s.filter (H.Adj x)).card * (ramseyNumber H-1) ≤
        k+1+(b+1)*(ramseyNumber H-1)) →
    b*ramseyNumber G ≤ b*(k+2)+(b+1)^2*(ramseyNumber H-1) := by
  intro H hh
  by_cases hG : 2 < ramseyNumber G
  · obtain ⟨m,l,hl,he,hp,Q,h1,h2,hm⟩ := core_witness G v hG
    have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨s,hs,hc⟩ := core_degree h1 h2
    obtain ⟨x,hx,hb⟩ := hh s hs
    have h := (hc x hx).trans_le hb
    rw [Fintype.card_fin] at h
    rw [he]
    exact divided hl hp (by omega)
  exact le_trans (Nat.mul_le_mul_left b (show ramseyNumber G ≤ k+2 by omega))
    (Nat.le_add_right _ _)

theorem degeneracy_bound {n b : ℕ} (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1))
    [DecidableRel G.Adj] :
    let H := G.induce ({v}ᶜ : Set (Fin (n+1)))
    (∀ s : Finset ↥({v}ᶜ : Set (Fin (n+1))), s.Nonempty → ∃ x ∈ s,
      (s.filter (H.Adj x)).card ≤ b+1) →
    b*ramseyNumber G ≤ b*(n+1)+(b+1)^2*(ramseyNumber H-1) := by
  intro H h
  rcases n with _|n
  · have h1 : ramseyNumber G ≤ 1 := by
      apply Nat.sInf_le
      intro P
      exact Or.inl ⟨⟨⟨id,fun {x y} e => (e.ne (by omega)).elim⟩,Function.injective_id⟩⟩
    exact (Nat.mul_le_mul_left b h1).trans (Nat.le_add_right _ _)
  apply weighted_bound (k := n) G v
  intro s hs
  obtain ⟨x,hx,hb⟩ := h s hs
  exact ⟨x,hx,Nat.add_le_add ((card_le_univ s).trans_eq (residual_size v))
    (Nat.mul_le_mul_right _ hb)⟩

end ZRam

namespace ZRam

theorem extend_subset {V W : Type} [Fintype V] [Fintype W] {s : Finset V}
    (h : Fintype.card V ≤ Fintype.card W) (e : ↥s ↪ W) :
    ∃ g : V ↪ W, ∀ x : ↥s, g x = e x := by
  classical
  have hc : Fintype.card {x : V // ¬ x ∈ s} ≤ Fintype.card {y : W // y ∉ Set.range e} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl]
    have he := Fintype.card_congr (Equiv.ofInjective e e.injective)
    exact tsub_le_tsub h he.ge
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let g : V → W := fun x => if hx : x ∈ s then e ⟨x,hx⟩ else (f ⟨x,hx⟩).val
  have hi : Function.Injective g := by
    intro x y eq
    unfold g at eq
    split_ifs at eq with hx hy hy
    · exact congrArg Subtype.val (e.injective eq)
    · exact ((f ⟨y,hy⟩).property ⟨_,eq⟩).elim
    · exact ((f ⟨x,hx⟩).property ⟨_,eq.symm⟩).elim
    · exact congrArg Subtype.val (f.injective (Subtype.ext eq))
  exact ⟨⟨g,hi⟩,fun x => dif_pos x.property⟩

theorem pad_copy {V W : Type} [Fintype V] [Fintype W] {H : SimpleGraph V}
    {P : SimpleGraph W} {s : Finset V} (hs : ∀ a b, H.Adj a b → a ∈ s)
    (h : Fintype.card V ≤ Fintype.card W) (he : H.induce (s : Set V) ⊑ P) : H ⊑ P := by
  let e := he.some
  obtain ⟨g,hg⟩ := extend_subset h e.toEmbedding
  refine ⟨⟨⟨g,?_⟩,g.injective⟩⟩
  intro a b hab
  have ha := hg ⟨a,hs a b hab⟩
  have hb := hg ⟨b,hs b a hab.symm⟩
  change g a = _ at ha
  change g b = _ at hb
  rw [ha,hb]
  exact e.toHom.map_adj (induce_adj.mpr hab)

theorem padded_number {V : Type} [Fintype V] (H : SimpleGraph V) {s : Finset V}
    (hs : ∀ a b, H.Adj a b → a ∈ s) :
    ramseyNumber H = max (Fintype.card V) (ramseyNumber (H.induce (s : Set V))) := by
  refine le_antisymm (Nat.sInf_le ?_) (max_le (lower H) (subgraph_le ⟨Copy.induce _ _⟩))
  intro P
  have hg : Fintype.card V ≤ Fintype.card (Fin (max (Fintype.card V)
      (ramseyNumber (H.induce (s : Set V))))) := by simp
  exact (on_host (H.induce (s : Set V)) P (by simp)).imp (pad_copy hs hg) (pad_copy hs hg)

theorem padded_clique {V : Type} [Fintype V] (H : SimpleGraph V) {s : Finset V}
    (hs : ∀ a b, H.Adj a b → a ∈ s)
    (hn : (s.card+s.card).choose s.card ≤ Fintype.card V) :
    ramseyNumber H = Fintype.card V := by
  refine le_antisymm (Nat.sInf_le ?_) (lower H)
  intro P
  rcases two_colours P s.card s.card univ (by simpa using hn) with ⟨A,_,ha,h⟩|⟨A,_,ha,h⟩
  · exact Or.inl (pad_copy hs (by simp) (from_clique _ (by simpa using ha.le) h))
  · exact Or.inr (pad_copy hs (by simp) (from_clique _ (by simpa using ha.le) h))

end ZRam

namespace ZRam

theorem large_fan {U W : Type} [Fintype U] {G : SimpleGraph U} (v : U)
    {P : SimpleGraph W} (h : ¬ G ⊑ P) (hb : ¬ G ⊑ Pᶜ)
    {x : W} {s : Finset W} (hp : ∀ y ∈ s, P.Adj x y)
    {k : ℕ} (hk : k * ramseyNumber (G.induce ({v}ᶜ : Set U)) < s.card) :
    ∃ A ⊆ s, k < A.card ∧ P.IsClique A := by
  classical
  induction k generalizing s with
  | zero =>
    obtain ⟨a,ha⟩ := card_pos.mp (by simpa using hk : 0 < s.card)
    exact ⟨{a},singleton_subset_iff.mpr ha,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.card by omega)
    let T := (s.erase a).filter (P.Adj a)
    let M := (s.erase a).filter (fun y => ¬ P.Adj a y)
    have hs : T ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
    have hm : M.card < ramseyNumber (G.induce ({v}ᶜ : Set U)) := by
      apply mixed v h hb (x := x) (y := a)
      · exact fun y hy => hp y (mem_erase.mp (mem_filter.mp hy).1).2
      · exact fun y hy => (P.compl_adj _ _).mpr
          ⟨(mem_erase.mp (mem_filter.mp hy).1).1.symm,(mem_filter.mp hy).2⟩
    have eq : T.card+M.card=s.card-1 :=
      (card_filter_add_card_filter_not (s := s.erase a) (P.Adj a)).trans (card_erase_of_mem ha)
    rw [Nat.succ_mul] at hk
    obtain ⟨A,hA,hc,cl⟩ := ih (s := T) (fun y hy => hp y (hs hy)) (by omega)
    have ne : a ∉ A := fun e => ((mem_filter.mp (hA e)).2).ne rfl
    refine ⟨insert a A,insert_subset ha (hA.trans hs),by rw [card_insert_of_notMem ne]; omega,?_⟩
    rw [coe_insert]
    exact cl.insert (fun y hy _ => (mem_filter.mp (hA hy)).2)

theorem fan_lift {U W : Type} [Fintype U] [DecidableEq U] {G : SimpleGraph U} (v : U)
    {P : SimpleGraph W} {x : W} {s : Finset W} (hp : ∀ y ∈ s, P.Adj x y)
    (hs : Fintype.card ↥({v}ᶜ : Set U) ≤ s.card) {A : Finset W} (ha : A ⊆ s)
    (hc : P.IsClique A) {S : Finset ↥({v}ᶜ : Set U)}
    (he : ∀ a b, (G.induce ({v}ᶜ : Set U)).Adj a b → a ∈ S) (hh : S.card ≤ A.card) :
    G ⊑ P := by
  let H := G.induce ({v}ᶜ : Set U)
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card ↥A by simpa using hh)
  let e : ↥S ↪ ↥s := ⟨fun a => ⟨i a,ha (i a).property⟩,
    fun _ _ eq => i.injective (Subtype.ext (congrArg (fun t : ↥s => t.val) eq))⟩
  obtain ⟨g,hg⟩ := extend_subset (s := S) (by simpa using hs) e
  let j := g.trans (Function.Embedding.subtype (· ∈ s))
  have hj : ∀ a ∈ S, j a ∈ A := by
    intro a h
    have e1 : g a = e ⟨a,h⟩ := hg ⟨a,h⟩
    change (g a).val ∈ A
    rw [e1]
    exact (i ⟨a,h⟩).property
  let f : H.Copy P := ⟨⟨j,fun {a b} hab => hc (hj a (he a b hab)) (hj b (he b a hab.symm))
    (j.injective.ne hab.ne)⟩,j.injective⟩
  exact add_apex x f (fun a => hp _ (g a).property)

theorem many_neighbours {n k : ℕ} {W : Type} [Fintype W]
    {G : SimpleGraph (Fin (n+1))} (v : Fin (n+1))
    {P : SimpleGraph W} [DecidableRel P.Adj] (h : ¬ G ⊑ P) (hb : ¬ G ⊑ Pᶜ)
    {S : Finset ↥({v}ᶜ : Set (Fin (n+1)))}
    (he : ∀ a b, (G.induce ({v}ᶜ : Set (Fin (n+1)))).Adj a b → a ∈ S)
    (hh : S.card ≤ k+1)
    (hn : 2*n ≤ Fintype.card W)
    (hm : n+k*ramseyNumber (G.induce ({v}ᶜ : Set (Fin (n+1)))) < Fintype.card W)
    (x : W) : n ≤ (univ.filter (P.Adj x)).card := by
  classical
  let B := (univ.erase x).filter (fun y => ¬P.Adj x y)
  have hB : ∀ y ∈ B, Pᶜ.Adj x y := fun y hy => (P.compl_adj _ _).mpr
    ⟨(mem_erase.mp (mem_filter.mp hy).1).1.symm,(mem_filter.mp hy).2⟩
  have h0 : ((univ.erase x).filter (P.Adj x)).card+B.card=Fintype.card W-1 := by
    rw [← card_univ,← card_erase_of_mem (mem_univ x)]
    exact card_filter_add_card_filter_not _
  by_contra! hx
  have h1 : ((univ.erase x).filter (P.Adj x)).card < n :=
    lt_of_le_of_lt (card_le_card (filter_subset_filter _ (erase_subset _ _))) hx
  obtain ⟨A,hA,hc,cl⟩ := large_fan v hb (by rwa [compl_compl]) hB (k := k) (by omega)
  exact hb (fan_lift v hB (by rw [residual_size]; omega) hA cl he (hh.trans hc))

theorem cone_in_clique {n k : ℕ} {W : Type} [Fintype W]
    {G : SimpleGraph (Fin (n+1))} (v : Fin (n+1))
    {P : SimpleGraph W} [DecidableRel P.Adj]
    {S : Finset ↥({v}ᶜ : Set (Fin (n+1)))}
    (he : ∀ a b, (G.induce ({v}ᶜ : Set (Fin (n+1)))).Adj a b → a ∈ S)
    (hh : S.card ≤ k) (hn : ∀ x, n ≤ (univ.filter (P.Adj x)).card)
    {A : Finset W} (ha : k < A.card) (hc : P.IsClique A) : G ⊑ P := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  let s := univ.filter (P.Adj x)
  have hs : ∀ y ∈ s, P.Adj x y := fun y hy => (mem_filter.mp hy).2
  have hsub : A.erase x ⊆ s := fun y hy =>
    mem_filter.mpr ⟨mem_univ _,hc hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm⟩
  exact fan_lift v hs (by rw [residual_size]; exact hn x) hsub
    (hc.subset (coe_subset.mpr (erase_subset _ _))) he (by rw [card_erase_of_mem hx]; omega)

theorem small_support {n k M : ℕ} {G : SimpleGraph (Fin (n+1))} (v : Fin (n+1))
    {S : Finset ↥({v}ᶜ : Set (Fin (n+1)))}
    (he : ∀ a b, (G.induce ({v}ᶜ : Set (Fin (n+1)))).Adj a b → a ∈ S)
    (hh : S.card ≤ k+1)
    (hn : 2*n ≤ M)
    (hm : n+k*ramseyNumber (G.induce ({v}ᶜ : Set (Fin (n+1)))) < M)
    (hc : (k+1+(k+1)).choose (k+1) ≤ M) : ramseyNumber G ≤ M := by
  classical
  by_contra! h
  obtain ⟨P,h1,h2⟩ := witness h
  rcases two_colours P (k+1) (k+1) univ (by simpa using hc) with ⟨A,_,ha,cl⟩|⟨A,_,ha,cl⟩
  · exact h1 (cone_in_clique v he hh (many_neighbours v h1 h2 he hh (by simpa using hn)
      (by simpa using hm)) ha cl)
  · exact h2 (cone_in_clique v he hh (many_neighbours v h2 (by rwa [compl_compl]) he hh
      (by simpa using hn) (by simpa using hm)) ha cl)

end ZRam

namespace ZRam

theorem private_clique {W : Type} [DecidableEq W] {P : SimpleGraph W}
    {I : Finset W} (hi : Pᶜ.IsClique I) (hm : ∀ J : Finset W, Pᶜ.IsClique J → J.card ≤ I.card)
    (x : W) {D : Finset W} (hd : ∀ y ∈ D, ∀ z ∈ I.erase x, Pᶜ.Adj z y) :
    P.IsClique D := by
  intro y hy z hz hyz
  by_contra hn
  have h : Pᶜ.Adj y z := (P.compl_adj _ _).mpr ⟨hyz,hn⟩
  have i0 : Pᶜ.IsClique (I.erase x) := hi.subset (coe_subset.mpr (erase_subset _ _))
  have i1 : Pᶜ.IsClique (insert y (I.erase x) : Finset W) := by
    rw [coe_insert]
    exact i0.insert (fun u hu _ => (hd y hy u hu).symm)
  have i2 : Pᶜ.IsClique (insert z (insert y (I.erase x)) : Finset W) := by
    rw [coe_insert]
    apply i1.insert
    intro u hu _
    rcases mem_insert.mp hu with rfl|he
    · exact h.symm
    exact (hd z hz u he).symm
  have ne : y ∉ I.erase x := fun he => (hd y hy y he).ne rfl
  have ne' : z ∉ insert y (I.erase x) := fun he =>
    (mem_insert.mp he).elim hyz.symm (fun h => (hd z hz z h).ne rfl)
  have hh := hm _ i2
  rw [card_insert_of_notMem ne',card_insert_of_notMem ne] at hh
  by_cases hx : x ∈ I
  · rw [card_erase_of_mem hx] at hh; omega
  rw [erase_eq_of_notMem hx] at hh
  omega

theorem incidence {V W : Type} (I : Finset V) (U : Finset W)
    (R : V → W → Prop) [∀ i, DecidablePred (R i)] [∀ w, DecidablePred (fun i => R i w)]
    {a : ℕ} (h : ∀ i ∈ I, (U.filter (R i)).card ≤ a) :
    ∑ y ∈ U, (I.filter (fun i => R i y)).card ≤ I.card*a := by
  simp only [card_filter] at h ⊢
  rw [sum_comm,← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ h

theorem private_count {W : Type} [Fintype W] (P : SimpleGraph W) (R r b : ℕ)
    (hd : ∀ x : W, ∀ s : Finset W, (∀ y ∈ s, P.Adj x y) → s.card < R)
    (hr : ∀ J : Finset W, P.IsClique J → J.card ≤ r)
    (hb : ∀ J : Finset W, Pᶜ.IsClique J → J.card ≤ b) :
    2*Fintype.card W ≤ b*(R+r) := by
  classical
  let A := univ.filter (fun I : Finset W => Pᶜ.IsClique I)
  have hu : ∅ ∈ A := by simp [A]
  obtain ⟨I,hI,hmax⟩ := exists_max_image A Finset.card ⟨_,hu⟩
  have hi := (mem_filter.mp hI).2
  have hm : ∀ J : Finset W, Pᶜ.IsClique J → J.card ≤ I.card :=
    fun J h => hmax J (mem_filter.mpr ⟨mem_univ _,h⟩)
  let F := fun x y => ¬ Pᶜ.Adj x y
  let D := fun x y => ∀ z ∈ I.erase x, Pᶜ.Adj z y
  have hF : ∀ x ∈ I, (univ.filter (F x)).card ≤ R := by
    intro x _
    let U := univ.filter (F x)
    have hx : x ∈ U := mem_filter.mpr ⟨mem_univ _,fun e => e.ne rfl⟩
    have h : (U.erase x).card < R := by
      apply hd x
      intro y hy
      obtain ⟨ne,he⟩ := mem_erase.mp hy
      by_contra hn
      exact (mem_filter.mp he).2 ((P.compl_adj x y).mpr ⟨ne.symm,hn⟩)
    rw [card_erase_of_mem hx] at h
    change U.card ≤ R
    omega
  have hD : ∀ x ∈ I, (univ.filter (D x)).card ≤ r :=
    fun x _ => hr _ (private_clique hi hm x (fun _ hy => (mem_filter.mp hy).2))
  have hw : ∀ y : W,
      2 ≤ (I.filter (fun i => F i y)).card + (I.filter (fun i => D i y)).card := by
    intro y
    let B := I.filter (fun i => F i y)
    have ne : B.Nonempty := by
      by_contra he
      have hu : ∀ i ∈ I, Pᶜ.Adj i y :=
        fun i hi => Classical.byContradiction fun hn => he ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
      have hy : y ∉ I := fun h => (hu y h).ne rfl
      have h := hm (insert y I) (by rw [coe_insert]; exact hi.insert (fun i h _ => (hu i h).symm))
      rw [card_insert_of_notMem hy] at h
      omega
    have h0 := card_pos.mpr ne
    by_cases hh : B.card = 1
    · obtain ⟨x,hx⟩ := card_eq_one.mp hh
      have mx : x ∈ B := by rw [hx]; simp
      have md : D x y := by
        intro i he
        by_contra hn
        have e : i ∈ B := mem_filter.mpr ⟨(mem_erase.mp he).2,hn⟩
        rw [hx] at e
        exact (mem_erase.mp he).1 (mem_singleton.mp e)
      have hd : 0 < (I.filter (fun i => D i y)).card :=
        card_pos.mpr ⟨x,mem_filter.mpr ⟨(mem_filter.mp mx).1,md⟩⟩
      exact le_trans (by decide : 2 ≤ 1+1) (Nat.add_le_add h0 hd)
    exact le_trans (show 2 ≤ B.card by omega) (Nat.le_add_right _ _)
  calc
    _ = ∑ _ : W, (2:ℕ) := by simp [mul_comm]
    _ ≤ ∑ y : W, ((I.filter (fun i => F i y)).card + (I.filter (fun i => D i y)).card) :=
      sum_le_sum (fun y _ => hw y)
    _ ≤ I.card*R+I.card*r := by
      rw [sum_add_distrib]
      exact Nat.add_le_add (incidence _ _ F hF) (incidence _ _ D hD)
    _ ≤ _ := by rw [← mul_add]; exact Nat.mul_le_mul_right _ (hb _ hi)

end ZRam

namespace ZRam

theorem clique_inside {V W : Type} [Fintype V] {H : SimpleGraph V}
    {P : SimpleGraph W} {J : Finset W} (ha : Fintype.card V ≤ J.card) (hc : P.IsClique J) :
    ∃ e : H.Copy P, ∀ i, e i ∈ J := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card ↥J by simpa using ha)
  let j := g.trans (Function.Embedding.subtype (· ∈ J))
  let e : H.Copy P := ⟨⟨j,fun {a b} h => hc (g a).property (g b).property
    (j.injective.ne h.ne)⟩,j.injective⟩
  exact ⟨e,fun i => (g i).property⟩

theorem blue_width {V W : Type} [Fintype V] {H : SimpleGraph V}
    {P : SimpleGraph W} (hb : ¬ H ⊑ Pᶜ) :
    ∀ J : Finset W, Pᶜ.IsClique J → J.card < Fintype.card V := by
  intro J hc
  exact lt_of_not_ge fun h => hb (from_clique H h hc)

theorem red_width {V W : Type} [Fintype V] {H : SimpleGraph V} {P : SimpleGraph W}
    (hr : ∀ e : H.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) :
    ∀ J : Finset W, P.IsClique J → J.card ≤ Fintype.card V := by
  classical
  intro J hc
  by_contra! h
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < J.card by omega)
  obtain ⟨e,he⟩ := clique_inside (H := H) (J := J.erase z)
    (by rw [card_erase_of_mem hz]; omega) (hc.subset (coe_subset.mpr (erase_subset _ _)))
  exact hr e z (fun i => hc hz (mem_erase.mp (he i)).2 (mem_erase.mp (he i)).1.symm)

theorem size_local {V W : Type} [Fintype V] [Fintype W] {H : SimpleGraph V}
    {P : SimpleGraph W} (hb : ¬ H ⊑ Pᶜ) (hr : ∀ e : H.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) :
    2*Fintype.card W ≤ (Fintype.card V-1)*(ramseyNumber H+Fintype.card V) :=
  private_count P _ _ _ (fun _ _ h => small_star hb hr h) (red_width hr)
    (fun J hc => Nat.le_sub_one_of_lt (blue_width hb J hc))

theorem half_bound {k : ℕ} (G : SimpleGraph (Fin (k+1))) (v : Fin (k+1))
    (hk : 1 ≤ k) :
    let R := ramseyNumber (G.induce ({v}ᶜ : Set (Fin (k+1))))
    2*ramseyNumber G ≤ (k-1)*(R+k) + 4*R := by
  intro R
  have hr : k ≤ R := by simpa only [residual_size] using lower (G.induce ({v}ᶜ : Set (Fin (k+1))))
  unfold R at hr ⊢
  by_cases he : 2 < ramseyNumber G
  · obtain ⟨m,l,hl,he,hp,Q,h1,h2,_⟩ := core_witness G v he
    have hm := size_local h1 h2
    rw [Fintype.card_fin,residual_size] at hm
    have hx := small_side hp hl
    omega
  omega

theorem nonempty_clique {W : Type} {k : ℕ} {P : SimpleGraph W}
    (h : (⊤ : SimpleGraph (Fin k)) ⊑ P) : ∃ J : Finset W, J.card=k ∧ P.IsClique J := by
  classical
  have hh := (not_cliqueFree_iff_top_isContained k).mpr h
  unfold CliqueFree at hh
  push Not at hh
  obtain ⟨J,hJ⟩ := hh
  exact ⟨J,hJ.card_eq,hJ.isClique⟩

end ZRam

namespace ZRam

theorem block_lower {V : Type} [Fintype V] {G : SimpleGraph V} {n k : ℕ}
    (v : V) (hv : ∀ y, y ≠ v → G.Adj v y)
    (hn : n < Fintype.card V)
    {A : Finset V} (ha : k < A.card) (hc : G.IsClique A) : k*n < ramseyNumber G := by
  let P := SimpleGraph.comap (fun z : Fin k × Fin n => z.1) (⊤ : SimpleGraph (Fin k))
  by_contra! h
  rcases on_host G P (by simpa using h) with h1|h1
  · let f := h1.some
    let i : ↥A → Fin k := fun a => (f a.val).1
    have hi : Function.Injective i := by
      intro x y e
      by_contra hne
      have he := hc x.property y.property (mt Subtype.ext hne)
      exact (top_adj _ _).mp (comap_adj.mp (f.toHom.map_adj he)) e
    have hh := Fintype.card_le_of_injective i hi
    rw [Fintype.card_fin,Fintype.card_coe] at hh
    omega
  · let f := h1.some
    have he : ∀ x, (f x).1 = (f v).1 := by
      intro x
      by_cases hx : x=v
      · rw [hx]
      by_contra ht
      exact ((P.compl_adj _ _).mp (f.toHom.map_adj (hv x hx))).2
        (comap_adj.mpr ((top_adj _ _).mpr (Ne.symm ht)))
    have hi : Function.Injective (fun a => (f a).2) := by
      intro x y hxy
      exact f.injective (Prod.ext ((he x).trans (he y).symm) hxy)
    have hh := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_fin] at hh
    omega

theorem square_lower {k : ℕ} (hk : 0 < k) :
    (k-1)^2 < ramseyNumber (⊤ : SimpleGraph (Fin k)) := by
  rw [sq]
  exact block_lower ⟨0,hk⟩ (fun _ hx => (top_adj _ _).mpr hx.symm)
    (by rw [Fintype.card_fin]; omega) (A := univ)
    (by rw [card_univ,Fintype.card_fin]; omega) (fun _ _ _ _ ne => (top_adj _ _).mpr ne)

theorem clique_succ {k : ℕ} (hk : 4 ≤ k) :
    ramseyNumber (⊤ : SimpleGraph (Fin (k+1))) ≤
      k*ramseyNumber (⊤ : SimpleGraph (Fin k)) + 1 := by
  let v : Fin (k+1) := 0
  let R := ramseyNumber (⊤ : SimpleGraph (Fin k))
  let H := (⊤ : SimpleGraph (Fin (k+1))).induce ({v}ᶜ : Set (Fin (k+1)))
  have hh : ramseyNumber H ≤ R := by
    apply subgraph_le
    exact isContained_top_iff.mpr (Function.Embedding.nonempty_of_card_le (by rw [residual_size,Fintype.card_fin]))
  have h := half_bound (⊤ : SimpleGraph (Fin (k+1))) v (by omega)
  have hu : 2*ramseyNumber (⊤ : SimpleGraph (Fin (k+1))) ≤ (k-1)*(R+k)+4*R :=
    h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right hh k)) (Nat.mul_le_mul_left 4 hh))
  have hr : (k-1)^2 < R := square_lower (by omega)
  have h0 : (k-1)*k ≤ (k-3)*R+2 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 4+j-1 = j+3 by omega,show 4+j-3 = j+1 by omega] at *
    nlinarith only [Nat.mul_le_mul_left (j+1) hr,Nat.zero_le j,Nat.zero_le (j^2),Nat.zero_le (j^3)]
  have he : (k-3)*R + 2*R = (k-1)*R := by rw [← add_mul]; congr 1; omega
  have he' : (k-1)*R+R=k*R := by rw [← Nat.succ_mul,show (k-1).succ = k by omega]
  rw [mul_add] at hu
  change _ ≤ k*R+1
  omega

theorem supported_upper {n k : ℕ} {G : SimpleGraph (Fin (n+1))} (v : Fin (n+1))
    {S : Finset ↥({v}ᶜ : Set (Fin (n+1)))}
    (he : ∀ a b, (G.induce ({v}ᶜ : Set (Fin (n+1)))).Adj a b → a ∈ S)
    (hh : S.card ≤ k) (hk : 4 ≤ k) (hn : ramseyNumber (⊤ : SimpleGraph (Fin k)) ≤ n) :
    ramseyNumber (G.induce ({v}ᶜ : Set (Fin (n+1)))) = n ∧ ramseyNumber G ≤ k*n+1 := by
  classical
  let H := G.induce ({v}ᶜ : Set (Fin (n+1)))
  have hR : ramseyNumber H = n := by
    rw [padded_number H he,residual_size]
    apply max_eq_left
    apply le_trans _ hn
    apply subgraph_le
    exact isContained_top_iff.mpr (Function.Embedding.nonempty_of_card_le (by simpa using hh))
  refine ⟨hR,?_⟩
  by_contra! h
  obtain ⟨P,h1,h2⟩ := witness h
  have hM : 2*n ≤ Fintype.card (Fin (k*n+1)) := by rw [Fintype.card_fin]; nlinarith
  have hm : n+(k-1)*ramseyNumber H < Fintype.card (Fin (k*n+1)) := by
    rw [Fintype.card_fin,hR,add_comm n,← Nat.succ_mul,show (k-1).succ = k by omega]; omega
  have hs : S.card ≤ k-1+1 := by omega
  have hc := (clique_succ hk).trans (Nat.add_le_add_right (Nat.mul_le_mul_left k hn) 1)
  rcases on_host (⊤ : SimpleGraph (Fin (k+1))) P (by simpa using hc) with u|u
  · obtain ⟨A,hA,cl⟩ := nonempty_clique u
    exact h1 (cone_in_clique v he hh (many_neighbours v h1 h2 he hs hM hm) (by omega : k < A.card) cl)
  · obtain ⟨A,hA,cl⟩ := nonempty_clique u
    exact h2 (cone_in_clique v he hh (many_neighbours v h2 (by rwa [compl_compl]) he hs hM hm)
      (by omega : k < A.card) cl)

end ZRam

namespace ZRam

theorem pineapple {k n : ℕ} (hk : 4 ≤ k) (hn : ramseyNumber (⊤ : SimpleGraph (Fin k)) ≤ n) :
    ∃ (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)),
      ramseyNumber (G.induce ({v}ᶜ : Set (Fin (n+1)))) = n ∧ ramseyNumber G = k*n+1 := by
  classical
  let v : Fin (n+1) := 0
  have hkn := (lower (⊤ : SimpleGraph (Fin k))).trans hn
  rw [Fintype.card_fin] at hkn
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset ↥({v}ᶜ : Set (Fin (n+1)))))
    (show k ≤ (univ : Finset ↥({v}ᶜ : Set (Fin (n+1)))).card by rw [card_univ,residual_size]; exact hkn)
  let B := S.map (Function.Embedding.subtype (· ∈ ({v}ᶜ : Set (Fin (n+1)))))
  let A := insert v B
  have hb : v ∉ B := by
    intro h
    obtain ⟨x,_,hx⟩ := mem_map.mp h
    exact x.property (show x.val = v from hx)
  have ha : k < A.card := by
    rw [show A = insert v B from rfl,card_insert_of_notMem hb,show B.card = k from (card_map _).trans hs]
    omega
  let G : SimpleGraph (Fin (n+1)) :=
    { Adj := fun a b => a ≠ b ∧ (a=v ∨ b=v ∨ a ∈ A ∧ b ∈ A)
      symm := ⟨by
        rintro a b ⟨h,h'⟩
        exact ⟨h.symm,by tauto⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hv : ∀ y, y ≠ v → G.Adj v y := fun y hy => ⟨hy.symm,Or.inl rfl⟩
  have hc : G.IsClique A := fun {_} hx {_} hy ne => ⟨ne,Or.inr (Or.inr ⟨hx,hy⟩)⟩
  have hl := block_lower v hv (by rw [Fintype.card_fin]; exact Nat.lt_succ_self n) ha hc
  have he : ∀ a b, (G.induce ({v}ᶜ : Set (Fin (n+1)))).Adj a b → a ∈ S := by
    rintro a b ⟨_,h|h|⟨h,_⟩⟩
    · exact (a.property h).elim
    · exact (b.property h).elim
    rcases mem_insert.mp h with h|h
    · exact (a.property h).elim
    obtain ⟨x,hx,h⟩ := mem_map.mp h
    rwa [← show x = a from Subtype.ext h]
  obtain ⟨h1,h2⟩ := supported_upper v he hs.le hk hn
  exact ⟨G,v,h1,by omega⟩

theorem pointwise_le {n : ℕ} (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)) :
    (ramseyNumber G : ℝ) / (ramseyNumber (G.induce ({v}ᶜ : Set (Fin (n+1)))) : ℝ) ≤ f n := by
  classical
  let F := fun (P : SimpleGraph (Fin (n+1))) (x : Fin (n+1)) =>
    (ramseyNumber P : ℝ) / (ramseyNumber (P.induce ({x}ᶜ : Set (Fin (n+1)))) : ℝ)
  exact (le_ciSup (Finite.bddAbove_range (F G)) v).trans
    (le_ciSup (Finite.bddAbove_range (fun P => ⨆ x, F P x)) G)

theorem lower_envelope {k n : ℕ} (hk : 4 ≤ k) (hn : ramseyNumber (⊤ : SimpleGraph (Fin k)) ≤ n) :
    (k : ℝ) + 1 / n ≤ f n := by
  obtain ⟨G,v,h,r⟩ := pineapple hk hn
  have h0 := (lower (⊤ : SimpleGraph (Fin k))).trans hn
  rw [Fintype.card_fin] at h0
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh := pointwise_le G v
  rw [h,r,Nat.cast_add,Nat.cast_mul,Nat.cast_one,add_div,mul_div_cancel_right₀ _ hp.ne'] at hh
  exact hh

theorem diagonal_upper (k : ℕ) :
    ramseyNumber (⊤ : SimpleGraph (Fin (k+1))) ≤ (k+k).choose k := by
  apply Nat.sInf_le
  intro P
  rcases two_colours P k k univ (by simp) with ⟨A,_,h,c⟩|⟨A,_,h,c⟩
  · exact Or.inl (from_clique _ (by rwa [Fintype.card_fin]) c)
  · exact Or.inr (from_clique _ (by rwa [Fintype.card_fin]) c)

theorem logarithmic_lower {n : ℕ} (hn : 64 ≤ n) :
    Real.log n / Real.log 4 + 1 / n < f n := by
  let j := Nat.log 4 n
  have hj : 3 ≤ j := Nat.le_log_of_pow_le (by decide) hn
  have hu : ramseyNumber (⊤ : SimpleGraph (Fin (j+1))) ≤ n := by
    apply (diagonal_upper j).trans
    apply (Nat.choose_le_two_pow _ _).trans
    rw [← two_mul, pow_mul]
    exact Nat.pow_log_le_self 4 (by omega)
  apply lt_of_lt_of_le _ (lower_envelope (k := j+1) (by omega) hu)
  apply add_lt_add_left
  apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<4))).mpr
  rw [← Real.log_pow]
  exact Real.log_lt_log (by exact_mod_cast (show 0<n by omega))
    (by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<4) n)

end ZRam

namespace ZRam

theorem overwrite_bound {I E K : Type} [Fintype I] [Fintype E] [Fintype K] (g : K → E → I)
    (h : ∀ c : I → Bool, ∃ k : K, ∃ b : Bool,
      Function.Injective (g k) ∧ ∀ e, c (g k e) = b) :
    2 ^ Fintype.card E ≤ Fintype.card K * 2 := by
  classical
  choose k b hi he using h
  let w : ((E → Bool) × (I → Bool)) → (K × Bool) × (I → Bool) :=
    fun p => ((k p.2,b p.2),Function.extend (g (k p.2)) p.1 p.2)
  have hin : Function.Injective w := by
    rintro ⟨a,c⟩ ⟨a',c'⟩ hw
    obtain ⟨e,r⟩ := Prod.mk.inj hw
    obtain ⟨ek,eb⟩ := Prod.mk.inj e
    change k c = k c' at ek
    change b c = b c' at eb
    change Function.extend (g (k c)) a c = Function.extend (g (k c')) a' c' at r
    rw [← ek] at r
    refine Prod.ext ?_ ?_
    · funext x
      exact ((hi c).extend_apply a c x).symm.trans
        ((congrFun r (g (k c) x)).trans ((hi c).extend_apply a' c' x))
    · funext y
      change c y = c' y
      by_cases hy : ∃ x, g (k c) x = y
      · obtain ⟨x,rfl⟩ := hy
        rw [he c x,ek,he c' x,eb]
      · exact (Function.extend_apply' a c y hy).symm.trans
          ((congrFun r y).trans (Function.extend_apply' a' c' y hy))
  have hc := Fintype.card_le_of_injective w hin
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool] at hc
  exact Nat.le_of_mul_le_mul_right hc (by positivity)

theorem colour_count {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    2 ^ H.edgeFinset.card ≤ ramseyNumber H ^ Fintype.card V * 2 := by
  classical
  let W := Fin (ramseyNumber H)
  let g := fun (f : V → W) (e : ↥H.edgeFinset) => Sym2.map f e.val
  have h : ∀ c : Sym2 W → Bool, ∃ f : V → W, ∃ b : Bool,
      Function.Injective (g f) ∧ ∀ e, c (g f e) = b := by
    intro c
    let P : SimpleGraph W :=
      { Adj := fun a b => a ≠ b ∧ c s(a,b) = true
        symm := ⟨fun _ _ h => ⟨h.1.symm,by rw [Sym2.eq_swap]; exact h.2⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    rcases at_threshold H P with hf|hf
    · let f := hf.some
      refine ⟨f,true,(Sym2.map.injective f.injective).comp Subtype.val_injective,?_⟩
      rintro ⟨e,he⟩
      induction e using Sym2.inductionOn with
      | _ x y => exact (f.toHom.map_adj (show H.Adj x y from mem_edgeFinset.mp he)).2
    · let f := hf.some
      refine ⟨f,false,(Sym2.map.injective f.injective).comp Subtype.val_injective,?_⟩
      rintro ⟨e,he⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨ne,hp⟩ := (P.compl_adj _ _).mp (f.toHom.map_adj (show H.Adj x y from mem_edgeFinset.mp he))
        exact Bool.eq_false_iff.mpr (fun h => hp ⟨ne,h⟩)
  simpa only [Fintype.card_coe,Fintype.card_fun,W,Fintype.card_fin] using overwrite_bound g h

theorem small_degree_at {V : Type} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ} (hr : ramseyNumber H < 2^k) :
    ∃ x, H.degree x ≤ 2*k := by
  have hp := Nat.pow_lt_pow_left hr (Fintype.card_pos (α := V)).ne'
  have h := (colour_count H).trans_lt (Nat.mul_lt_mul_of_pos_right hp (by decide : 0 < 2))
  rw [← pow_mul,← pow_succ] at h
  have he : H.edgeFinset.card ≤ k*Fintype.card V := by
    by_contra! hh
    exact h.not_ge (Nat.pow_le_pow_right (by decide) hh)
  by_contra! h
  have hx := sum_lt_sum_of_nonempty univ_nonempty (fun x (_ : x ∈ univ) => h x)
  rw [H.sum_degrees_eq_twice_card_edges,sum_const,card_univ,smul_eq_mul] at hx
  nlinarith only [he,hx]

theorem induced_small {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {k : ℕ} (hr : ramseyNumber H < 2^k) (s : Finset V) (hs : s.Nonempty) :
    ∃ x ∈ s, (s.filter (H.Adj x)).card ≤ 2*k := by
  classical
  let J := H.induce (↑s : Set V)
  have : Nonempty ↥s := hs.to_subtype
  have hj : J ⊑ H := ⟨⟨⟨Subtype.val,fun h => h⟩,Subtype.val_injective⟩⟩
  obtain ⟨x,hx⟩ := small_degree_at J ((subgraph_le hj).trans_lt hr)
  refine ⟨x.val,x.property,le_trans (le_of_eq ?_) hx⟩
  rw [← card_neighborFinset_eq_degree,neighborFinset_eq_filter]
  symm
  apply card_bij (fun a _ => a.val)
  · intro a ha
    exact mem_filter.mpr ⟨a.property,(mem_filter.mp ha).2⟩
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro a ha
    obtain ⟨h1,h2⟩ := mem_filter.mp ha
    exact ⟨⟨a,h1⟩,mem_filter.mpr ⟨mem_univ _,h2⟩,rfl⟩

end ZRam

namespace ZRam

theorem choose_dense {V W : Type} [Fintype V] [DecidableEq W]
    (P : SimpleGraph W) [DecidableRel P.Adj] {T : Finset W} {L : ℕ}
    (h : ∀ A ⊆ T, ∀ B ⊆ T, L ≤ A.card → L ≤ B.card →
      ∃ a ∈ A, 15*B.card ≤ 16*(B.filter (P.Adj a)).card)
    {U : Finset W} (hu : U ⊆ T) (hs : Fintype.card V * (L+1) < U.card)
    {C : V → Finset W} (hc : ∀ v, C v ⊆ T) (f : V → W) :
    ∃ a ∈ U, (∀ x, a ≠ f x) ∧
      ∀ v, L ≤ (C v).card → 15*(C v).card ≤ 16*((C v).filter (P.Adj a)).card := by
  classical
  let Bad := fun v => U.filter (fun a => L ≤ (C v).card ∧
    16*((C v).filter (P.Adj a)).card < 15*(C v).card)
  have hb : ∀ v ∈ univ, (Bad v).card ≤ L := by
    intro v _
    by_contra! he
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt he)
    have hl := (mem_filter.mp ha).2.1
    obtain ⟨b,hb,ht⟩ := h (Bad v) ((filter_subset _ _).trans hu) (C v) (hc v) he.le hl
    exact ht.not_gt (mem_filter.mp hb).2.2
  have hi : (univ.image f ∪ univ.biUnion Bad).card < U.card := by
    apply lt_of_le_of_lt _ hs
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add card_image_le (card_biUnion_le_card_mul _ _ L hb)).trans
    rw [card_univ,mul_add,mul_one,add_comm]
  obtain ⟨a,ha,hn⟩ := exists_mem_notMem_of_card_lt_card hi
  obtain ⟨hf,hb⟩ := not_or.mp (mt mem_union.mpr hn)
  refine ⟨a,ha,fun x e => hf (mem_image.mpr ⟨x,mem_univ _,e.symm⟩),?_⟩
  intro v hl
  by_contra! he
  exact hb (mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr ⟨ha,hl,he⟩⟩)

theorem dense_step {u v : ℕ} (h : 15*u ≤ 16*v) {a : ℝ} (ha : a ≤ u) :
    a*(15/16) ≤ v := by
  have h' : (15:ℝ)*(u:ℝ) ≤ 16*(v:ℝ) := by exact_mod_cast h
  linarith

end ZRam

namespace ZRam

theorem dense_embed {V W : Type} [Fintype V] [Nonempty W]
    (H : SimpleGraph V) [DecidableRel H.Adj] (P : SimpleGraph W) [DecidableRel P.Adj]
    {T : Finset W} {L D : ℕ}
    (h : ∀ A ⊆ T, ∀ B ⊆ T, L ≤ A.card → L ≤ B.card →
      ∃ a ∈ A, 15*B.card ≤ 16*(B.filter (P.Adj a)).card)
    (hd : ∀ s : Finset V, s.Nonempty → ∃ x ∈ s, (s.filter (H.Adj x)).card ≤ D)
    (hp : (↑((Fintype.card V+1)*(L+1) : ℕ) : ℝ) ≤ T.card*(15/16:ℝ)^D) : H ⊑ P := by
  classical
  let d (s : Finset V) (x : V) := (s.filter (H.Adj x)).card
  let m (j : ℕ) := (T.card:ℝ)*(15/16:ℝ)^j
  have hm : ∀ {j a : ℕ}, j ≤ D → m j ≤ a → (Fintype.card V+1)*(L+1) ≤ a := by
    intro j a hj ha
    have he : m D ≤ m j := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj) (by positivity)
    exact_mod_cast hp.trans (he.trans ha)
  have aux : ∀ s : Finset V, ∃ (f : V → W) (C : V → Finset W),
      Set.InjOn f (↑s : Set V) ∧ (∀ x ∈ s, ∀ y ∈ s, H.Adj x y → P.Adj (f x) (f y)) ∧
      (∀ y, C y ⊆ T) ∧
      (∀ y, ∀ z ∈ C y, ∀ x ∈ s, H.Adj y x → P.Adj z (f x)) ∧
      (∀ y, d s y ≤ D → m (d s y) ≤ (C y).card) := by
    intro s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with h0|hs
      · subst s
        exact ⟨fun _ => Classical.arbitrary W,fun _ => T,by simp [d,m]⟩
      obtain ⟨x,hx,hx'⟩ := hd s hs
      let t := s.erase x
      obtain ⟨f,C,hi,hf,hc,ha,hb⟩ := ih t (erase_ssubset hx)
      have hle : ∀ v, d t v ≤ d s v := fun _ =>
        card_le_card (filter_subset_filter _ (erase_subset _ _))
      have ht := (hle x).trans hx'
      have hu := hm ht (hb x ht)
      rw [add_mul,one_mul] at hu
      obtain ⟨a,ha0,hn,had⟩ := choose_dense P h (hc x) (by omega) hc f
      let g := fun v => if v=x then a else f v
      let B := fun v => if H.Adj v x then (C v).filter (P.Adj a) else C v
      have hsub : ∀ v, B v ⊆ C v := by
        intro v
        unfold B
        split
        · exact filter_subset _ _
        · exact Subset.rfl
      have hy : ∀ v ∈ s, H.Adj x v → P.Adj a (g v) := by
        intro v hv he
        rw [show g v = f v from if_neg he.ne.symm]
        exact ha x a ha0 v (mem_erase.mpr ⟨he.ne.symm,hv⟩) he
      refine ⟨g,B,?_,?_,fun v => (hsub v).trans (hc v),?_,?_⟩
      · intro v hv w hw e
        unfold g at e
        split at e <;> split at e
        · grind
        · exact (hn _ e).elim
        · exact (hn _ e.symm).elim
        · exact hi (mem_erase.mpr ⟨by assumption,hv⟩) (mem_erase.mpr ⟨by assumption,hw⟩) e
      · intro v hv w hw he
        by_cases hv' : v=x
        · subst v
          rw [show g x = a from if_pos rfl]
          exact hy w hw he
        by_cases hw' : w=x
        · subst w
          rw [show g x = a from if_pos rfl]
          exact (hy v hv he.symm).symm
        rw [show g v = f v from if_neg hv',show g w = f w from if_neg hw']
        exact hf v (mem_erase.mpr ⟨hv',hv⟩) w (mem_erase.mpr ⟨hw',hw⟩) he
      · intro y z hz v hv he
        by_cases hv' : v=x
        · subst v
          rw [show g x = a from if_pos rfl]
          unfold B at hz
          rw [if_pos he] at hz
          exact (mem_filter.mp hz).2.symm
        rw [show g v = f v from if_neg hv']
        exact ha y z (hsub _ hz) v (mem_erase.mpr ⟨hv',hv⟩) he
      · intro y hd'
        have hy' := (hle y).trans hd'
        have hyc := hb y hy'
        have he : d s y = d (insert x t) y := by rw [show insert x t = s from insert_erase hx]
        have hn' : x ∉ t.filter (H.Adj y) := fun h => notMem_erase _ _ (mem_filter.mp h).1
        unfold d at he
        rw [filter_insert] at he
        unfold B
        by_cases hyx : H.Adj y x
        · rw [if_pos hyx,card_insert_of_notMem hn'] at he
          change d s y = d t y + 1 at he
          rw [if_pos hyx,he,show m (d t y + 1) = m (d t y)*(15/16) by unfold m; rw [pow_succ,mul_assoc]]
          have hlo := hm hy' hyc
          rw [add_mul,one_mul] at hlo
          exact dense_step (had y (by omega)) hyc
        · rw [if_neg hyx] at he
          change d s y = d t y at he
          rw [if_neg hyx,he]
          exact hyc
  obtain ⟨f,_,hi,hf,_⟩ := aux univ
  exact ⟨⟨⟨f,fun e => hf _ (mem_univ _) _ (mem_univ _) e⟩,fun _ _ e =>
    hi (mem_univ _) (mem_univ _) e⟩⟩

end ZRam

namespace ZRam

theorem choose_compare {n m b : ℕ} (h : n+64*b ≤ 64*m) :
    n.choose b ≤ 64^b * m.choose b := by
  induction b with
  | zero => simp
  | succ b ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos b)
    rw [Nat.choose_succ_right_eq, mul_assoc (64^_),Nat.choose_succ_right_eq,pow_succ]
    calc
      _ ≤ (64^b*m.choose b)*(64*(m-b)) :=
        Nat.mul_le_mul (ih (by omega)) (by omega)
      _ = 64^b*64*(m.choose b*(m-b)) := by ring

theorem common_set {W : Type} {A B : Finset W} {N : W → Finset W} {b p : ℕ}
    (hb : b ≤ B.card) (ha : 64^b*p < A.card)
    (h : ∀ x ∈ A, N x ⊆ B ∧ B.card+64*b ≤ 64*(N x).card) :
    ∃ Y ⊆ B, Y.card = b ∧ ∃ X ⊆ A, p < X.card ∧
      ∀ x ∈ X, Y ⊆ N x := by
  classical
  let r := fun x (Y : Finset W) => Y ⊆ N x
  let F := B.powersetCard b
  by_contra! hn
  have hs : ∑ x ∈ A, (bipartiteAbove r F x).card ≤ F.card * p := by
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow,← smul_eq_mul]
    apply sum_le_card_nsmul
    intro Y hY
    obtain ⟨hu,hb⟩ := mem_powersetCard.mp hY
    by_contra! ht
    obtain ⟨x,hx,he⟩ := hn Y hu hb _ (filter_subset _ _) ht
    exact he (mem_filter.mp hx).2
  have hl : A.card * B.card.choose b ≤ 64^b * ∑ x ∈ A, (bipartiteAbove r F x).card := by
    rw [mul_sum,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    apply (choose_compare (h x hx).2).trans
    apply Nat.mul_le_mul_left
    rw [← card_powersetCard]
    apply card_le_card
    intro Y hY
    obtain ⟨ht,he⟩ := mem_powersetCard.mp hY
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ht.trans (h x hx).1,he⟩,ht⟩
  have he := hl.trans (Nat.mul_le_mul_left _ hs)
  unfold F at he
  rw [card_powersetCard] at he
  nlinarith only [he,Nat.mul_lt_mul_of_pos_right ha (Nat.choose_pos hb)]

theorem bad_dense {W : Type} (P : SimpleGraph W) [DecidableRel P.Adj] [DecidableRel Pᶜ.Adj]
    {b M L : ℕ} (h1 : 64*(M+b+1) ≤ L) (h2 : 64^b*(M+b) < L)
    {T : Finset W}
    (bad : ∀ x ∈ T, ∃ D : Finset W, x ∉ D ∧ D.card ≤ M ∧
      ¬∃ A B : Finset W, x ∈ A ∧ b ≤ A.card ∧ b ≤ B.card ∧
        (∀ y ∈ A, y ∉ D) ∧ (∀ y ∈ B, y ∉ D) ∧ (∀ y ∈ A, ∀ z ∈ B, P.Adj y z)) :
    ∀ A ⊆ T, ∀ B ⊆ T, L ≤ A.card → L ≤ B.card →
      ∃ a ∈ A, 15*B.card ≤ 16*(B.filter (Pᶜ.Adj a)).card := by
  classical
  intro A hA B _ ha hh
  choose! D hd hm hbad using bad
  by_contra! h
  let N := fun x => (B.filter (P.Adj x)) \ D x
  have hN : ∀ x ∈ A, N x ⊆ B ∧ B.card+64*b ≤ 64*(N x).card := by
    intro x hx
    refine ⟨(sdiff_subset).trans (filter_subset _ _),?_⟩
    have hsub : B ⊆ B.filter (P.Adj x) ∪ B.filter (Pᶜ.Adj x) ∪ {x} := by
      intro y hy
      by_cases he : y=x
      · exact mem_union_right _ (mem_singleton.mpr he)
      apply mem_union_left
      by_cases e : P.Adj x y
      · exact mem_union_left _ (mem_filter.mpr ⟨hy,e⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hy,(P.compl_adj _ _).mpr ⟨Ne.symm he,e⟩⟩)
    have ht := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_singleton] at ht
    have ho := card_union_le (B.filter (P.Adj x)) (B.filter (Pᶜ.Adj x))
    have hw := h x hx
    have hq := hm _ (hA hx)
    have hk := le_card_sdiff (D x) (B.filter (P.Adj x))
    unfold N
    omega
  obtain ⟨Y,_,hy,X,hx,hc,he⟩ := common_set (b := b) (p := M+b) (by omega) (h2.trans_le ha) hN
  obtain ⟨x,hx'⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hc)
  have xt := hA (hx hx')
  refine hbad x xt ⟨X \ D x,Y,mem_sdiff.mpr ⟨hx',hd x xt⟩,?_,hy.ge,
    fun _ hz => (mem_sdiff.mp hz).2,fun _ hz => (mem_sdiff.mp (he x hx' hz)).2,?_⟩
  · have h := le_card_sdiff (D x) X
    have h' := hm x xt
    omega
  · exact fun _ hz _ hw => (mem_filter.mp (mem_sdiff.mp (he _ (mem_sdiff.mp hz).1 hw)).1).2

end ZRam

namespace ZRam

theorem simultaneous {V I W : Type} [Fintype V] [Fintype I]
    {e : V → W} (he : Function.Injective e) (o : I) (p : (I → W) → Prop)
    (h : ∀ v, ∀ D : Finset W, e v ∉ D → D.card ≤ Fintype.card (V × I) →
      ∃ f : I → W, f o = e v ∧ p f ∧ (∀ i, f i ∉ D)) :
    ∃ g : V × I → W, (∀ x, g (x,o) = e x) ∧ (∀ x, p (fun i => g (x,i))) ∧
      (∀ a b : V × I, a.1 ≠ b.1 → g a ≠ g b) := by
  classical
  suffices hs : ∀ s : Finset V, ∃ g : V × I → W, (∀ x, g (x,o) = e x) ∧
      (∀ x ∈ s, p (fun i => g (x,i))) ∧ (∀ a b : V × I, a.1 ≠ b.1 → g a ≠ g b) by
    obtain ⟨g,h1,h2,h3⟩ := hs univ
    exact ⟨g,h1,fun x => h2 x (mem_univ _),h3⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun z => e z.1,fun _ => rfl,by simp,fun _ _ h => he.ne h⟩
  | @insert x s hx ih =>
    obtain ⟨g,hg,hp,hj⟩ := ih
    let D := (univ.image g).erase (e x)
    obtain ⟨f,hf,hfp,ha⟩ := h x D (notMem_erase _ _)
      ((card_le_card (erase_subset _ _)).trans (card_image_le.trans_eq card_univ))
    have hav : ∀ i, ∀ z : V × I, z.1 ≠ x → f i ≠ g z := by
      intro i z hz heq
      apply ha i
      rw [heq]
      exact mem_erase.mpr ⟨by rw [← hg]; exact hj z (x,o) hz,mem_image_of_mem _ (mem_univ z)⟩
    let r := fun z : V × I => if z.1=x then f z.2 else g z
    refine ⟨r,?_,?_,?_⟩
    · intro v
      by_cases hv : v=x
      · subst v
        exact (if_pos rfl).trans hf
      exact (if_neg hv).trans (hg v)
    · intro v hv
      rcases mem_insert.mp hv with he|he
      · subst v
        simpa only [r,if_true] using hfp
      have hne : v ≠ x := fun e => hx (e ▸ he)
      simpa only [r,if_neg hne] using hp v he
    · intro a b hn
      unfold r
      split <;> split
      · grind
      · exact hav _ b (by assumption)
      · exact (hav _ a (by assumption)).symm
      · exact hj _ _ hn

theorem rooted_selection {W : Type} {b : ℕ} (o : Fin b) {A : Finset W}
    {x : W} (hx : x ∈ A) (hb : b ≤ A.card) :
    ∃ f : Fin b ↪ W, f o = x ∧ ∀ i, f i ∈ A := by
  classical
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin b) ≤ Fintype.card ↥A by simpa using hb)
  let f := g.trans (Equiv.swap (g o) ⟨x,hx⟩).toEmbedding
  exact ⟨f.trans (Function.Embedding.subtype (· ∈ A)),
    congrArg Subtype.val (Equiv.swap_apply_left _ _),fun i => (f i).property⟩

theorem rooted_biclique {W : Type} {b : ℕ} (o : Fin b) {P : SimpleGraph W}
    {x : W} {A B D : Finset W} (hx : x ∈ A) (ha : b ≤ A.card) (hb : b ≤ B.card)
    (hA : ∀ y ∈ A, y ∉ D) (hB : ∀ y ∈ B, y ∉ D)
    (hr : ∀ y ∈ A, ∀ z ∈ B, P.Adj y z) :
    ∃ f : Fin b × Bool → W, f (o,false) = x ∧
      (Function.Injective f ∧ (∀ i j : Fin b × Bool, i.2 ≠ j.2 → P.Adj (f i) (f j))) ∧
      ∀ i, f i ∉ D := by
  obtain ⟨u,hu,hu'⟩ := rooted_selection o hx ha
  obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (Nat.zero_le o.val |>.trans_lt o.isLt) hb)
  obtain ⟨v,_,hv⟩ := rooted_selection o hy hb
  let f := fun z : Fin b × Bool => if z.2 then v z.1 else u z.1
  have hp : ∀ i j, P.Adj (u i) (v j) := fun i j => hr _ (hu' i) _ (hv j)
  have he : ∀ i j : Fin b × Bool, i.2 ≠ j.2 → P.Adj (f i) (f j) := by
    rintro ⟨i,_|_⟩ ⟨j,_|_⟩ ne
    · exact (ne rfl).elim
    · exact hp _ _
    · exact (hp _ _).symm
    · exact (ne rfl).elim
  refine ⟨f,hu,⟨?_,he⟩,?_⟩
  · intro i j h
    have eq : i.2 = j.2 := by by_contra! ht; exact (he i j ht).ne h
    refine Prod.ext ?_ eq
    unfold f at h
    rw [eq] at h
    split at h
    · exact v.injective h
    · exact u.injective h
  · rintro ⟨i,_|_⟩
    · exact hA _ (hu' i)
    · exact hB _ (hv i)

theorem wing_lift {V W : Type} [Fintype V] {b : ℕ} (o : Fin b)
    {H : SimpleGraph V} {P : SimpleGraph W} (e : H.Copy P)
    {J : SimpleGraph (V × (Fin b × Bool))}
    (hJ : ∀ a c, J.Adj a c →
      (a.1 = c.1 ∧ a.2.2 ≠ c.2.2) ∨
        (a.2 = (o,false) ∧ c.2 = (o,false) ∧ H.Adj a.1 c.1))
    (h : ∀ v, ∀ D : Finset W, e v ∉ D → D.card ≤ Fintype.card (V × (Fin b × Bool)) →
      ∃ A B : Finset W, e v ∈ A ∧ b ≤ A.card ∧ b ≤ B.card ∧
        (∀ y ∈ A, y ∉ D) ∧ (∀ y ∈ B, y ∉ D) ∧ (∀ y ∈ A, ∀ z ∈ B, P.Adj y z)) : J ⊑ P := by
  let p := fun f : Fin b × Bool → W =>
    Function.Injective f ∧ (∀ i j : Fin b × Bool, i.2 ≠ j.2 → P.Adj (f i) (f j))
  have good : ∀ v, ∀ D : Finset W, e v ∉ D → D.card ≤ Fintype.card (V × (Fin b × Bool)) →
      ∃ f : Fin b × Bool → W, f (o,false) = e v ∧ p f ∧ (∀ i, f i ∉ D) := by
    intro v D hd hm
    obtain ⟨A,B,hx,ha,hb,hA,hB,hr⟩ := h v D hd hm
    exact rooted_biclique o hx ha hb hA hB hr
  obtain ⟨g,hg,hp,hi⟩ := simultaneous e.injective (o,false) p good
  refine ⟨⟨⟨g,?_⟩,?_⟩⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩ he
    rcases hJ _ _ he with ⟨he,h⟩|⟨h1,h2,h⟩
    · change x = y at he
      subst y
      exact (hp x).2 i j h
    · change i = _ at h1
      change j = _ at h2
      subst i j
      rw [hg,hg]
      exact e.toHom.map_adj h
  · rintro ⟨x,i⟩ ⟨y,j⟩ he
    have eq : x = y := by by_contra! hn; exact hi (x,i) (y,j) hn he
    subst y
    exact Prod.ext rfl ((hp x).1 he)

end ZRam

namespace ZRam

theorem wing_small {V : Type} [Fintype V] {b D : ℕ} (o : Fin b) (hD : 2*b ≤ D)
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {J : SimpleGraph (V × (Fin b × Bool))} [DecidableRel J.Adj]
    (hJ : ∀ a c, J.Adj a c →
      (a.1 = c.1 ∧ a.2.2 ≠ c.2.2) ∨
        (a.2 = (o,false) ∧ c.2 = (o,false) ∧ H.Adj a.1 c.1))
    (hd : ∀ s : Finset V, s.Nonempty → ∃ x ∈ s, (s.filter (H.Adj x)).card ≤ D)
    (s : Finset (V × (Fin b × Bool))) (hs : s.Nonempty) :
    ∃ x ∈ s, (s.filter (J.Adj x)).card ≤ D := by
  classical
  by_cases ha : ∃ x ∈ s, x.2 ≠ (o,false)
  · obtain ⟨x,hx,ne⟩ := ha
    have h : ∀ y ∈ s.filter (J.Adj x), x.1 = y.1 := by
      intro y hy
      exact (hJ x y (mem_filter.mp hy).2).resolve_right (fun t => ne t.1) |>.1
    refine ⟨x,hx,le_trans (b := (univ : Finset (Fin b × Bool)).card) ?_ (by simpa [mul_comm] using hD)⟩
    exact card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
      (fun u hu v hv he => Prod.ext ((h u hu).symm.trans (h v hv)) he)
  push Not at ha
  obtain ⟨x,hx,ht⟩ := hd (s.image Prod.fst) (hs.image _)
  obtain ⟨a,h0,rfl⟩ := mem_image.mp hx
  refine ⟨a,h0,le_trans ?_ ht⟩
  apply card_le_card_of_injOn Prod.fst
  · intro c hc
    obtain ⟨h1,h2⟩ := mem_filter.mp hc
    refine mem_filter.mpr ⟨mem_image_of_mem _ h1,?_⟩
    rcases hJ _ _ h2 with ⟨_,h⟩|⟨_,_,h⟩
    · rw [ha a h0,ha c h1] at h
      exact (h rfl).elim
    · exact h
  · intro u hu v hv e
    exact Prod.ext e ((ha u (mem_filter.mp hu).1).trans (ha v (mem_filter.mp hv).1).symm)

theorem wing_cost {V : Type} [Fintype V] {b L D K : ℕ} (o : Fin b)
    {H : SimpleGraph V} {J : SimpleGraph (V × (Fin b × Bool))} [DecidableRel J.Adj]
    (hJ : ∀ a c, J.Adj a c →
      (a.1 = c.1 ∧ a.2.2 ≠ c.2.2) ∨
        (a.2 = (o,false) ∧ c.2 = (o,false) ∧ H.Adj a.1 c.1))
    (hd : ∀ s : Finset (V × (Fin b × Bool)), s.Nonempty →
      ∃ x ∈ s, (s.filter (J.Adj x)).card ≤ D)
    (hK : 0 < K) :
    let M := Fintype.card (V × (Fin b × Bool))
    64*(M+b+1) ≤ L → 64^b*(M+b) < L →
    (↑((M+1)*(L+1) : ℕ) : ℝ) ≤ K*(15/16:ℝ)^D →
    ramseyNumber J ≤ ramseyNumber H + 2*K := by
  classical
  intro M h1 h2 hp
  apply Nat.sInf_le
  intro P
  by_contra hn
  obtain ⟨h,hu⟩ := not_or.mp hn
  let W := Fin (ramseyNumber H + 2*K)
  have : NeZero (ramseyNumber H+2*K) := ⟨by omega⟩
  let Good := fun (Q : SimpleGraph W) (x : W) => ∀ D : Finset W, x ∉ D → D.card ≤ M →
      ∃ A B : Finset W, x ∈ A ∧ b ≤ A.card ∧ b ≤ B.card ∧
        (∀ y ∈ A, y ∉ D) ∧ (∀ y ∈ B, y ∉ D) ∧ (∀ y ∈ A, ∀ z ∈ B, Q.Adj y z)
  let Bad := fun Q => univ.filter (fun x => ¬Good Q x)
  have small : ∀ Q : SimpleGraph W, ¬ J ⊑ Qᶜ → (Bad Q).card < K := by
    intro Q hn
    by_contra! he
    have ha : ∀ x ∈ Bad Q, ∃ D : Finset W, x ∉ D ∧ D.card ≤ M ∧
        ¬∃ A B : Finset W, x ∈ A ∧ b ≤ A.card ∧ b ≤ B.card ∧
          (∀ y ∈ A, y ∉ D) ∧ (∀ y ∈ B, y ∉ D) ∧ (∀ y ∈ A, ∀ z ∈ B, Q.Adj y z) := by
      intro x hx
      have h' := (mem_filter.mp hx).2
      unfold Good at h'
      simp only [not_forall,exists_prop] at h'
      exact h'
    exact hn (dense_embed J Qᶜ (bad_dense Q h1 h2 ha) hd
      (hp.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he) (by positivity))))
  let U := univ \ (Bad P ∪ Bad Pᶜ)
  have hU : ramseyNumber H ≤ U.card := by
    have hc := small P hu
    have he := small Pᶜ (by rwa [compl_compl])
    have ht := (card_le_card_sdiff_add_card (s := univ) (t := Bad P ∪ Bad Pᶜ)).trans
      (Nat.add_le_add_left (card_union_le _ _) _)
    rw [card_univ,Fintype.card_fin] at ht
    unfold U
    omega
  have hok : ∀ Q : SimpleGraph W, ∀ x, x ∉ Bad Q → Good Q x := by
    intro Q x hx
    by_contra hn'
    exact hx (mem_filter.mpr ⟨mem_univ _,hn'⟩)
  rcases on_set H P hU with ⟨e,he⟩|⟨e,he⟩
  · exact h (wing_lift o e hJ (fun v => hok P (e v)
      (fun hv => (mem_sdiff.mp (he v)).2 (mem_union_left _ hv))))
  · exact hu (wing_lift o e hJ (fun v => hok Pᶜ (e v)
      (fun hv => (mem_sdiff.mp (he v)).2 (mem_union_right _ hv))))

end ZRam

namespace ZRam

theorem scales {M b : ℕ} (hb : 1 ≤ b) (ht : M + b + 1 ≤ 2^(4*b)) :
    64*(M+b+1) ≤ 2^(12*b) ∧ 64^b*(M+b) < 2^(12*b) ∧
    (↑((M+1)*(2^(12*b)+1) : ℕ) : ℝ) ≤ (↑(2^(57*b) : ℕ) : ℝ)*(15/16:ℝ)^(320*b) := by
  have h2 : 64^b*(M+b) < 2^(12*b) := by
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (show M+b < 2^(4*b) by omega) (by positivity : 0 < 64^b))
    rw [show 64=2^6 by decide,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_,h2,?_⟩
  · apply (Nat.mul_le_mul_left _ ht).trans
    rw [show 64=2^6 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc : 2^(12*b)+1 ≤ 2^(13*b) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12*b+1 ≤ 13*b)
    rw [pow_succ] at h
    have : 0 < 2^(12*b) := by positivity
    omega
  have hm := Nat.mul_le_mul (show M+1 ≤ 2^(4*b) by omega) hc
  rw [← pow_add,show 4*b+13*b=17*b by omega] at hm
  apply le_trans (b := (2:ℝ)^(17*b)) (by exact_mod_cast hm)
  rw [Nat.cast_pow,Nat.cast_ofNat,show 57*b = 17*b+40*b by omega,pow_add,
    show 320*b = 8*(40*b) by omega,pow_mul (15/16:ℝ),mul_assoc,← mul_pow]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

theorem smooth_cost {V : Type} [Fintype V] {b : ℕ} (o : Fin b) (hb : 4 ≤ b)
    {H : SimpleGraph V} {J : SimpleGraph (V × (Fin b × Bool))}
    (hJ : ∀ a c, J.Adj a c →
      (a.1 = c.1 ∧ a.2.2 ≠ c.2.2) ∨
        (a.2 = (o,false) ∧ c.2 = (o,false) ∧ H.Adj a.1 c.1))
    (hn : Fintype.card V ≤ 2^b)
    (hl : 2^(128*b) ≤ ramseyNumber H) (hu : ramseyNumber H < 2^(128*(b+1))) :
    ramseyNumber J ≤ ramseyNumber H + Nat.sqrt (ramseyNumber H) := by
  classical
  let M := Fintype.card (V × (Fin b × Bool))
  have ht : M+b+1 ≤ 2^(4*b) := by
    have hb' := (Nat.lt_two_pow_self (n := b))
    have h2 : 2 ≤ 2^b := by omega
    have hm : M ≤ 2^(3*b) := by
      unfold M
      rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
      apply (Nat.mul_le_mul hn (Nat.mul_le_mul hb'.le h2)).trans
      rw [← pow_add,← pow_add,show b+(b+b)=3*b by omega]
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ 3*b)
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3*b+1 ≤ 4*b)
    rw [pow_succ] at hu
    omega
  obtain ⟨h1,h2,h3⟩ := scales (by omega : 1 ≤ b) ht
  have hd : ∀ s : Finset V, s.Nonempty → ∃ x ∈ s, (s.filter (H.Adj x)).card ≤ 320*b := by
    intro s hs
    obtain ⟨x,hx,h⟩ := induced_small H hu s hs
    exact ⟨x,hx,by omega⟩
  have hd' := wing_small o (by omega : 2*b ≤ 320*b) hJ hd
  apply (wing_cost o hJ hd' (by positivity : 0 < 2^(57*b)) h1 h2 h3).trans
  apply Nat.add_le_add_left
  rw [Nat.le_sqrt,← pow_succ',← pow_add]
  exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hl

end ZRam

namespace ZRam

theorem expand_set {W : Type} [Fintype W] (P : SimpleGraph W)
    (h : ∀ A B : Finset W, Disjoint A B → (∀ a ∈ A, ∀ c ∈ B, ¬ P.Adj a c) →
      16*A.card < Fintype.card W ∨ 16*B.card < Fintype.card W) :
    ∃ S : Finset W, 3*Fintype.card W ≤ 4*S.card ∧
      ∀ A ⊆ S, ∀ B ⊆ S, Disjoint A B → (∀ a ∈ A, ∀ c ∈ B, ¬ P.Adj a c) →
        (A.Nonempty → 5*A.card ≤ S.card → 4*A.card + B.card < S.card) ∧
        (8*A.card < S.card ∨ 8*B.card < S.card) := by
  classical
  let m := Fintype.card W
  let K := univ.filter (fun p : Finset W × Finset W =>
    Disjoint p.1 p.2 ∧ (∀ x ∈ p.1, ∀ y ∈ p.2, ¬P.Adj x y) ∧
      16*p.1.card ≤ m ∧ m ≤ 4*p.1.card+p.2.card)
  have hk : (∅,univ) ∈ K := by simp [K,m]
  obtain ⟨⟨X,S⟩,hx,hmax⟩ := exists_max_image K (fun p => p.1.card) ⟨_,hk⟩
  obtain ⟨hd,hp,hc,he⟩ := (mem_filter.mp hx).2
  change Disjoint X S at hd
  change 16*X.card ≤ Fintype.card W at hc
  change Fintype.card W ≤ 4*X.card+S.card at he
  have hs : 3*Fintype.card W ≤ 4*S.card := by omega
  refine ⟨S,hs,?_⟩
  intro A ha B hb hd' hp'
  constructor
  · intro hn hl
    by_contra! hu
    have heq := card_union_of_disjoint (disjoint_of_subset_right ha hd)
    have hd'' : Disjoint (X ∪ A) B :=
      disjoint_union_left.mpr ⟨disjoint_of_subset_right hb hd,hd'⟩
    have hp'' : ∀ x ∈ X ∪ A, ∀ y ∈ B, ¬ P.Adj x y := by
      intro x hx y hy
      rcases mem_union.mp hx with j|j
      · exact hp x j y (hb hy)
      · exact hp' x j y hy
    have hj : 16*(X ∪ A).card ≤ Fintype.card W := by
      have hh := h (X ∪ A) B hd'' hp''
      omega
    have hm := hmax (X ∪ A,B) (mem_filter.mpr ⟨mem_univ _,hd'',hp'',hj,
      show Fintype.card W ≤ 4*(X ∪ A).card+B.card by omega⟩)
    change (X ∪ A).card ≤ X.card at hm
    have ha0 := card_pos.mpr hn
    omega
  · have hh := h A B hd' hp'
    omega

theorem expand_host {W : Type} [Fintype W] (P : SimpleGraph W)
    (h : ∀ A B : Finset W, Disjoint A B → (∀ a ∈ A, ∀ c ∈ B, ¬ P.Adj a c) →
      16*A.card < Fintype.card W ∨ 16*B.card < Fintype.card W) :
    ∃ S : Finset W, 3*Fintype.card W ≤ 4*S.card ∧
      ∀ A B : Finset ↥S, Disjoint A B →
        (∀ a ∈ A, ∀ c ∈ B, ¬(P.induce (↑S : Set W)).Adj a c) →
        (A.Nonempty → 5*A.card ≤ Fintype.card ↥S → 4*A.card+B.card < Fintype.card ↥S) ∧
        (8*A.card < Fintype.card ↥S ∨ 8*B.card < Fintype.card ↥S) := by
  classical
  obtain ⟨S,hs,he⟩ := expand_set P h
  refine ⟨S,hs,?_⟩
  intro A B hd hp
  let f := Function.Embedding.subtype (· ∈ S)
  have hf : ∀ T : Finset ↥S, T.map f ⊆ S := by
    intro T x hx
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    exact a.property
  have hg : ∀ a ∈ A.map f, ∀ c ∈ B.map f, ¬ P.Adj a c := by
    intro a ha c hc
    obtain ⟨u,hu,rfl⟩ := mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hc
    exact hp u hu v hv
  have hdm : Disjoint (A.map f) (B.map f) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,h⟩ := mem_map.mp hb
    exact Finset.disjoint_left.mp hd hx (f.injective h ▸ hy)
  simpa only [card_map,map_nonempty,Fintype.card_coe] using
    he _ (hf A) _ (hf B) hdm hg

end ZRam

namespace ZRam

theorem star_restrict {V W : Type} {H : SimpleGraph V} {P : SimpleGraph W}
    (h : ∀ e : H.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) (A : Set W) :
    ∀ e : H.Copy (P.induce A), ∀ z, ¬ ∀ i, (P.induce A).Adj z (e i) :=
  fun e z he => h ((Copy.induce P A).comp e) z.val he

theorem blue_restrict {V W : Type} {H : SimpleGraph V} {P : SimpleGraph W}
    (h : ¬ H ⊑ Pᶜ) (A : Set W) : ¬ H ⊑ (P.induce A)ᶜ := by
  intro he
  apply h
  apply he.trans
  refine ⟨⟨⟨Subtype.val,?_⟩,Subtype.val_injective⟩⟩
  intro u v e
  exact (P.compl_adj _ _).mpr ⟨mt Subtype.ext e.ne,((P.induce A).compl_adj _ _ |>.mp e).2⟩

theorem join_embedding {V W : Type} {H : SimpleGraph V} {P : SimpleGraph W}
    {A B : Finset W} (hd : Disjoint A B) (h : ∀ a ∈ A, ∀ c ∈ B, ¬ P.Adj a c)
    {s : Set V} (hA : H.induce s ⊑ (P.induce (↑A : Set W))ᶜ)
    (hB : H.induce sᶜ ⊑ (P.induce (↑B : Set W))ᶜ) : H ⊑ Pᶜ := by
  classical
  let e := hA.some
  let f := hB.some
  let g := fun x => if hx : x ∈ s then (e ⟨x,hx⟩).val else (f ⟨x,hx⟩).val
  have cross : ∀ x y, Pᶜ.Adj (e x).val (f y).val := by
    intro x y
    refine (P.compl_adj _ _).mpr ⟨?_,h _ (e x).property _ (f y).property⟩
    intro he
    exact Finset.disjoint_left.mp hd (e x).property
      (show (e x).val ∈ B by rw [he]; exact (f y).property)
  have hin : Function.Injective g := by
    intro x y he
    unfold g at he
    split at he <;> split at he
    · exact congrArg Subtype.val (e.injective (Subtype.ext he))
    · exact ((cross _ _).ne he).elim
    · exact ((cross _ _).ne he.symm).elim
    · exact congrArg Subtype.val (f.injective (Subtype.ext he))
  refine ⟨⟨⟨g,?_⟩,hin⟩⟩
  intro x y he
  have ne := hin.ne he.ne
  refine (P.compl_adj _ _).mpr ⟨ne,?_⟩
  unfold g
  split <;> split
  · exact ((P.induce (↑A : Set W)).compl_adj _ _).mp
      (e.toHom.map_adj (show (H.induce s).Adj ⟨x,by assumption⟩ ⟨y,by assumption⟩ from he)) |>.2
  · exact h _ (e _).property _ (f _).property
  · exact fun ha => h _ (e _).property _ (f _).property ha.symm
  · exact ((P.induce (↑B : Set W)).compl_adj _ _).mp
      (f.toHom.map_adj (show (H.induce sᶜ).Adj ⟨x,by exact (by assumption : x ∉ s)⟩
        ⟨y,by exact (by assumption : y ∉ s)⟩ from he)) |>.2

theorem two_tests {V : Type} (J : SimpleGraph V) (B : ℕ)
    (h1 : ∀ (W : Type) [Fintype W] (P : SimpleGraph W),
      (∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) →
      (∀ A B : Finset W, Disjoint A B → (∀ a ∈ A, ∀ c ∈ B, ¬P.Adj a c) →
        (A.Nonempty → 5*A.card ≤ Fintype.card W → 4*A.card + B.card < Fintype.card W) ∧
        (8*A.card < Fintype.card W ∨ 8*B.card < Fintype.card W)) →
      B < Fintype.card W → J ⊑ Pᶜ)
    (h2 : ∀ (W U : Type) [Fintype W] [Fintype U] (P : SimpleGraph W) (Q : SimpleGraph U),
      (∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) →
      (∀ e : J.Copy Q, ∀ z, ¬ ∀ i, Q.Adj z (e i)) →
      B < Fintype.card W → B < Fintype.card U →
      ∃ s : Set V, J.induce s ⊑ Pᶜ ∧ J.induce sᶜ ⊑ Qᶜ)
    {W : Type} [Fintype W] (P : SimpleGraph W) (hb : ¬ J ⊑ Pᶜ)
    (hr : ∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) :
    Fintype.card W ≤ 16*B := by
  classical
  by_contra! he
  have cut : ∀ A C : Finset W, Disjoint A C → (∀ a ∈ A, ∀ c ∈ C, ¬P.Adj a c) →
      16*A.card < Fintype.card W ∨ 16*C.card < Fintype.card W := by
    intro A C hd hp
    by_contra! h
    have ha : B < Fintype.card ↥A := by rw [Fintype.card_coe]; omega
    have hc : B < Fintype.card ↥C := by rw [Fintype.card_coe]; omega
    obtain ⟨s,hu,hv⟩ := h2 ↥A ↥C _ _ (star_restrict hr A) (star_restrict hr C) ha hc
    exact hb (join_embedding hd hp hu hv)
  obtain ⟨S,hs,hp⟩ := expand_host P cut
  exact blue_restrict hb S (h1 ↥S _ (star_restrict hr S) hp (by rw [Fintype.card_coe]; omega))

end ZRam

namespace ZRam

theorem size_upper {V : Type} [Fintype V] (H : SimpleGraph V) :
    ramseyNumber H ≤ 2^(2*Fintype.card V) := by
  let a := Fintype.card V
  rw [two_mul]
  apply le_trans _ (Nat.choose_le_two_pow _ a)
  apply Nat.sInf_le
  intro P
  rcases two_colours P a a univ (by simp [a]) with ⟨A,_,ha,h⟩|⟨A,_,ha,h⟩
  · exact Or.inl (from_clique H ha.le h)
  · exact Or.inr (from_clique H ha.le h)

theorem high_scale {V : Type} [Fintype V] (H : SimpleGraph V)
    (hn : 8 ≤ Fintype.card V)
    (hl : 2^(128*(Nat.log 2 (Fintype.card V)+1)) ≤ ramseyNumber H) :
    ∃ b : ℕ, 4 ≤ b ∧ b ≤ Fintype.card V ∧ Fintype.card V ≤ 2^b ∧
      2^(128*b) ≤ ramseyNumber H ∧ ramseyNumber H < 2^(128*(b+1)) := by
  let b := Nat.log 2 (ramseyNumber H) / 128
  have hs := Nat.le_log_of_pow_le (by decide : 1<2) hl
  have h3 := Nat.le_log_of_pow_le (x := 3) (by decide : 1<2) hn
  have hb : Nat.log 2 (Fintype.card V)+1 ≤ b := by unfold b; omega
  have hr : ramseyNumber H ≠ 0 := by have := lower H; omega
  have he : 2^(128*b) ≤ ramseyNumber H :=
    (Nat.le_log_iff_pow_le (by decide) hr).mp (by unfold b; omega)
  have h0 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (he.trans (size_upper H))
  refine ⟨b,by omega,by omega,?_,he,?_⟩
  · exact (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le.trans
      (Nat.pow_le_pow_right (by decide) hb)
  · exact (Nat.lt_pow_succ_log_self (by decide : 1<2) _).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold b; omega))

theorem smooth_extension {V : Type} [Fintype V] (H : SimpleGraph V)
    (hn : 8 ≤ Fintype.card V)
    (hl : 2^(128*(Nat.log 2 (Fintype.card V)+1)) ≤ ramseyNumber H) :
    ∃ (b : ℕ) (J : SimpleGraph (V × (Fin b × Bool))),
      4 ≤ b ∧ b ≤ Fintype.card V ∧ Fintype.card V ≤ 2^b ∧
      2^(128*b) ≤ ramseyNumber J ∧ ramseyNumber J ≤ 2^(161*b) ∧
      (∀ a c : V × (Fin b × Bool), a.1 = c.1 → a.2.2 ≠ c.2.2 → J.Adj a c) ∧
      H ⊑ J ∧ ramseyNumber J ≤ ramseyNumber H + Nat.sqrt (ramseyNumber H) := by
  obtain ⟨b,hb,hn',hs,h0,h1⟩ := high_scale H hn hl
  let o : Fin b := ⟨0,by omega⟩
  let J : SimpleGraph (V × (Fin b × Bool)) :=
    { Adj := fun a c => (a.1 = c.1 ∧ a.2.2 ≠ c.2.2) ∨
        (a.2 = (o,false) ∧ c.2 = (o,false) ∧ H.Adj a.1 c.1)
      symm := ⟨by
        rintro a c (⟨e,h⟩|⟨e,e',h⟩)
        · exact Or.inl ⟨e.symm,h.symm⟩
        · exact Or.inr ⟨e',e,h.symm⟩⟩
      loopless := ⟨fun _ h => h.elim (fun h => h.2 rfl) (fun h => h.2.2.ne rfl)⟩ }
  have he : H ⊑ J := ⟨⟨⟨fun x => (x,o,false),fun h => Or.inr ⟨rfl,rfl,h⟩⟩,
    fun _ _ e => congrArg Prod.fst e⟩⟩
  have hc := smooth_cost (H := H) (J := J) o hb (fun _ _ h => h) hs h0 h1
  refine ⟨b,J,hb,hn',hs,h0.trans (subgraph_le he),?_,fun _ _ e h => Or.inl ⟨e,h⟩,he,hc⟩
  have ht := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 128*(b+1)+1 ≤ 161*b)
  rw [pow_succ] at ht
  have := Nat.sqrt_le_self (ramseyNumber H)
  omega

end ZRam

namespace ZRam

theorem local_bound {C : ℕ} (hh : ∀ (V : Type) [Fintype V] (b : ℕ) (J : SimpleGraph (V × (Fin b × Bool))),
      8 ≤ Fintype.card V → 4 ≤ b → b ≤ Fintype.card V → Fintype.card V ≤ 2^b →
      2^(128*b) ≤ ramseyNumber J → ramseyNumber J ≤ 2^(161*b) →
      (∀ a c : V × (Fin b × Bool), a.1 = c.1 → a.2.2 ≠ c.2.2 → J.Adj a c) →
      let B := C * (Nat.log 2 (Fintype.card V)+1) * ramseyNumber J
      ∀ (W : Type) [Fintype W] (P : SimpleGraph W), (¬ J ⊑ Pᶜ) →
      (∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) → Fintype.card W ≤ B)
    {V W : Type} [Fintype V] [Fintype W] [Nonempty W] (H : SimpleGraph V) (P : SimpleGraph W)
    (hn : 8 ≤ Fintype.card V) (hb : ¬ H ⊑ Pᶜ) (hr : ∀ e : H.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) :
    Fintype.card W ≤ (2*C+257)*(Nat.log 2 (Fintype.card V)+1)*ramseyNumber H := by
  classical
  let L := Nat.log 2 (Fintype.card V)+1
  let R := ramseyNumber H
  by_cases he : 2^(128*L) ≤ R
  · obtain ⟨b,J,hb',hn',hs,h0,h1,hJ,hc,hk⟩ := smooth_extension H hn he
    have hbu : ¬ J ⊑ Pᶜ := fun e => hb (hc.trans e)
    have hru : ∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i) :=
      fun e z h => hr (e.comp hc.some) z (fun i => h (hc.some i))
    have h := hh V b J hn hb' hn' hs h0 h1 hJ W P hbu hru
    have hr' : ramseyNumber J ≤ 2*R := by
      have := Nat.sqrt_le_self R
      unfold R at *
      omega
    apply (h.trans (Nat.mul_le_mul_left _ hr')).trans
    change C*L*(2*R) ≤ (2*C+257)*L*R
    rw [add_mul,add_mul]
    exact le_trans (le_of_eq (by ring : C*L*(2*R)=2*C*L*R)) (Nat.le_add_right _ _)
  obtain ⟨s,hs,hc⟩ := core_degree hb hr
  obtain ⟨x,hx,hdeg⟩ := induced_small H (lt_of_not_ge he) s hs
  have hp : Fintype.card V ≤ L*R := (lower H).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  apply (hc x hx).le.trans
  apply (Nat.add_le_add ((card_le_univ _).trans hp)
    (Nat.mul_le_mul hdeg (Nat.sub_le _ _))).trans
  change L*R+2*(128*L)*R ≤ (2*C+257)*L*R
  apply le_trans _ (Nat.mul_le_mul_right R (Nat.mul_le_mul_right L (Nat.le_add_left 257 (2*C))))
  exact le_of_eq (by ring)

theorem to_discrete {C : ℕ} (hh : ∀ (V : Type) [Fintype V] (b : ℕ) (J : SimpleGraph (V × (Fin b × Bool))),
      8 ≤ Fintype.card V → 4 ≤ b → b ≤ Fintype.card V → Fintype.card V ≤ 2^b →
      2^(128*b) ≤ ramseyNumber J → ramseyNumber J ≤ 2^(161*b) →
      (∀ a c : V × (Fin b × Bool), a.1 = c.1 → a.2.2 ≠ c.2.2 → J.Adj a c) →
      let B := C * (Nat.log 2 (Fintype.card V)+1) * ramseyNumber J
      ∀ (W : Type) [Fintype W] (P : SimpleGraph W), (¬ J ⊑ Pᶜ) →
      (∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) → Fintype.card W ≤ B) :
    ∀ n : ℕ, 8 ≤ n → ∀ (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)),
    ramseyNumber G ≤ (4*C+516) * (Nat.log 2 n+1) * ramseyNumber (G.induce ({v}ᶜ : Set (Fin (n+1)))) := by
  intro n hn G v
  let H := G.induce ({v}ᶜ : Set (Fin (n+1)))
  let L := Nat.log 2 n + 1
  let R := ramseyNumber H
  have ht : 1 ≤ L*R := by
    have hr : n ≤ R := by simpa only [residual_size] using lower H
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero _) (by omega))
  change ramseyNumber G ≤ (4*C+516)*L*R
  have h : ramseyNumber G ≤ 2*((2*C+257)*L*R)+2 := by
    by_cases hG : 2 < ramseyNumber G
    · obtain ⟨m,l,hl,he,_,P,hb,hr,hm⟩ := core_witness G v hG
      have : NeZero m := ⟨hm.ne'⟩
      have h := local_bound hh H P (by rw [residual_size]; exact hn) hb hr
      rw [Fintype.card_fin,residual_size] at h
      change m ≤ (2*C+257)*L*R at h
      omega
    · omega
  nlinarith only [h,ht]

end ZRam

namespace ZRam

theorem log_bracket {n : ℕ} (hn : 8 ≤ n) :
    Real.log n ≤ (↑(Nat.log 2 n + 1) : ℝ) * Real.log 2 ∧
    (↑(Nat.log 2 n + 1) : ℝ) * Real.log 2 ≤ 2 * Real.log n := by
  have h0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have h1 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast (show 2≤n by omega))
  constructor
  · rw [← Real.log_pow]
    apply Real.log_le_log h0
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  · have h : Real.log ((2:ℝ)^(Nat.log 2 n)) ≤ Real.log n :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega))
    rw [Real.log_pow] at h
    rw [Nat.cast_add,Nat.cast_one]
    linarith

theorem discrete_suffices {C : ℕ} (hd : ∀ n : ℕ, 8 ≤ n → ∀ (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)),
    ramseyNumber G ≤ C * (Nat.log 2 n+1) * ramseyNumber (G.induce ({v}ᶜ : Set (Fin (n+1))))) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → f n ≤ C * Real.log (n : ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨((C:ℝ)+1)*2 / Real.log 2,by positivity,8,?_⟩
  intro n hn
  unfold f
  apply ciSup_le
  intro G
  apply ciSup_le
  intro v
  let H := G.induce ({v}ᶜ : Set (Fin (n+1)))
  let L : ℝ := ↑(Nat.log 2 n + 1)
  have hR : n ≤ ramseyNumber H := by simpa only [residual_size] using lower H
  have hr : (0:ℝ) < ramseyNumber H := by exact_mod_cast (show 0 < ramseyNumber H by omega)
  have hu : (ramseyNumber G:ℝ) / ramseyNumber H ≤ C*L :=
    (div_le_iff₀ hr).mpr (by unfold L; exact_mod_cast hd n hn G v)
  apply hu.trans
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ h2).mpr
  have h := mul_le_mul_of_nonneg_left (log_bracket hn).2 (Nat.cast_nonneg C (α := ℝ))
  have h₀ := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : 1 ≤ (n:ℝ))
  unfold L
  linarith

theorem discrete_necessary (h : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → f n ≤ C * Real.log (n : ℝ)) :
    ∃ C : ℕ, ∀ n : ℕ, 8 ≤ n → ∀ (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)),
    ramseyNumber G ≤ C * (Nat.log 2 n+1) * ramseyNumber (G.induce ({v}ᶜ : Set (Fin (n+1)))) := by
  obtain ⟨c,hc,N,hN⟩ := h
  obtain ⟨a,ha⟩ := exists_nat_gt (c * Real.log 2)
  let C := a+2^(2*N)
  refine ⟨C,?_⟩
  intro n hn G v
  let L := Nat.log 2 n + 1
  let H := G.induce ({v}ᶜ : Set (Fin (n+1)))
  have hR : n ≤ ramseyNumber H := by simpa only [residual_size] using lower H
  have hR' : 0 < ramseyNumber H := by omega
  by_cases he : N ≤ n
  · have hr : (0:ℝ) < ramseyNumber H := by exact_mod_cast hR'
    have h0 := (pointwise_le G v).trans (hN n he)
    have h1 : (ramseyNumber G:ℝ) / ramseyNumber H ≤ (C:ℝ)*L := by
      apply h0.trans
      apply (mul_le_mul_of_nonneg_left (log_bracket hn).1 hc.le).trans
      rw [mul_comm (L:ℝ) (Real.log 2),← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (ha.le.trans (by exact_mod_cast Nat.le_add_right a (2^(2*N)))) (by positivity)
    have h2 := (div_le_iff₀ hr).mp h1
    exact_mod_cast h2
  · have h0 : ramseyNumber G ≤ C := by
      apply (size_upper G).trans
      apply le_trans _ (Nat.le_add_left _ _)
      rw [Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact h0.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_right _ hR'))

end ZRam

namespace ZRam

theorem cone_forces_blue {C : ℕ} (hd : ∀ n : ℕ, 8 ≤ n → ∀ (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)),
    ramseyNumber G ≤ C * (Nat.log 2 n+1) * ramseyNumber (G.induce ({v}ᶜ : Set (Fin (n+1)))))
    {V W : Type} [Fintype V] [Fintype W] (J : SimpleGraph V) (hn : 8 ≤ Fintype.card V)
    (P : SimpleGraph W) (hr : ∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i))
    (hm : C*(Nat.log 2 (Fintype.card V)+1)*ramseyNumber J ≤ Fintype.card W) : J ⊑ Pᶜ := by
  classical
  let n := Fintype.card V
  let v : Fin (n+1) := 0
  let e := Fintype.equivOfCardEq
    (show Fintype.card ↥({v}ᶜ : Set (Fin (n+1))) = Fintype.card V from residual_size v)
  let G : SimpleGraph (Fin (n+1)) :=
    { Adj := fun x y => x ≠ y ∧ ∀ (hx : x ≠ v) (hy : y ≠ v), J.Adj (e ⟨x,hx⟩) (e ⟨y,hy⟩)
      symm := ⟨fun _ _ h => ⟨h.1.symm,fun _ _ => (h.2 _ _).symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let H := G.induce ({v}ᶜ : Set (Fin (n+1)))
  have h : H ⊑ J := ⟨⟨⟨e,fun {x y} h => h.2 x.property y.property⟩,e.injective⟩⟩
  let f := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ ({v}ᶜ : Set (Fin (n+1)))))
  have hJ : ∀ x y, J.Adj x y → G.Adj (f x) (f y) := by
    intro x y h
    refine ⟨f.injective.ne h.ne,?_⟩
    intro hx hy
    change J.Adj (e (e.symm x)) (e (e.symm y))
    simpa only [Equiv.apply_symm_apply] using h
  let u : J.Copy G := ⟨⟨f,fun h => hJ _ _ h⟩,f.injective⟩
  have ha : ∀ x, G.Adj v (u x) :=
    fun x => ⟨Ne.symm (show f x ≠ v from (e.symm x).property),fun h => (h rfl).elim⟩
  have he : ramseyNumber G ≤ Fintype.card W :=
    (hd n hn G v).trans ((Nat.mul_le_mul_left _ (subgraph_le h)).trans hm)
  rcases on_host G P he with h|h
  · exact (hr (h.some.comp u) (h.some v) (fun x => h.some.toHom.map_adj (ha x))).elim
  · exact ⟨h.some.comp u⟩

theorem measure_blocks {n b : ℕ} (hn : 8 ≤ n) (hb : 4 ≤ b) (hu : b ≤ n) :
    8 ≤ n*(b*2) ∧ Nat.log 2 (n*(b*2))+1 ≤ 3*(Nat.log 2 n+1) := by
  have h : 8 ≤ n*(b*2) := hn.trans (Nat.le_mul_of_pos_right _ (by omega))
  let k := Nat.log 2 n+1
  have ht : n < 2^k := Nat.lt_pow_succ_log_self (by decide) _
  have hp : n*(b*2) < 2^(3*k) := by
    rw [show 3*k=k+(k+k) by omega,pow_add 2 k (k+k),pow_add 2 k k]
    exact Nat.mul_lt_mul_of_lt_of_le ht (Nat.mul_le_mul (by omega) (by omega)) (by positivity)
  exact ⟨h,Nat.log_lt_of_lt_pow (by omega) hp⟩

theorem tests_necessary {c : ℕ} (hd : ∀ n : ℕ, 8 ≤ n → ∀ (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)),
    ramseyNumber G ≤ c * (Nat.log 2 n+1) * ramseyNumber (G.induce ({v}ᶜ : Set (Fin (n+1))))) :
    let C := 3*c
    ∀ (V : Type) [Fintype V] (b : ℕ) (J : SimpleGraph (V × (Fin b × Bool))),
      8 ≤ Fintype.card V → 4 ≤ b → b ≤ Fintype.card V → Fintype.card V ≤ 2^b →
      2^(128*b) ≤ ramseyNumber J → ramseyNumber J ≤ 2^(161*b) →
      (∀ a c : V × (Fin b × Bool), a.1 = c.1 → a.2.2 ≠ c.2.2 → J.Adj a c) →
      let B := C * (Nat.log 2 (Fintype.card V)+1) * ramseyNumber J
      ∀ (W : Type) [Fintype W] (P : SimpleGraph W), (¬ J ⊑ Pᶜ) →
      (∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) → Fintype.card W ≤ B := by
  intro C V inst b J hn hb hu _ _ _ _ B W inst' P hp hr
  obtain ⟨h1,h2⟩ := measure_blocks hn hb hu
  have hJ : 8 ≤ Fintype.card (V × (Fin b × Bool)) := by simpa using h1
  have hle : c*(Nat.log 2 (Fintype.card (V × (Fin b × Bool)))+1)*ramseyNumber J ≤ B := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    apply Nat.mul_le_mul_right
    unfold C
    rw [mul_comm 3 c,mul_assoc]
    exact Nat.mul_le_mul_left _ h2
  by_contra! h
  exact hp (cone_forces_blue hd J hJ P hr (hle.trans h.le))

end ZRam

open ZRam

/-- The expander test. Each fibre contains all edges of a balanced biclique.
A small red set has more than three times its size in external red neighbours.
Any two disjoint sets of at least an eighth of the host have a red edge between them. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] (b : ℕ) (J : SimpleGraph (V × (Fin b × Bool))),
      8 ≤ Fintype.card V → 4 ≤ b → b ≤ Fintype.card V → Fintype.card V ≤ 2^b →
      2^(128*b) ≤ ramseyNumber J → ramseyNumber J ≤ 2^(161*b) →
      (∀ a c : V × (Fin b × Bool), a.1 = c.1 → a.2.2 ≠ c.2.2 → J.Adj a c) →
      let B := C * (Nat.log 2 (Fintype.card V)+1) * ramseyNumber J
      ∀ (W : Type) [Fintype W] (P : SimpleGraph W),
      (∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) →
      (∀ A B : Finset W, Disjoint A B → (∀ a ∈ A, ∀ c ∈ B, ¬P.Adj a c) →
        (A.Nonempty → 5*A.card ≤ Fintype.card W → 4*A.card + B.card < Fintype.card W) ∧
        (8*A.card < Fintype.card W ∨ 8*B.card < Fintype.card W)) →
      B < Fintype.card W → J ⊑ Pᶜ

/-- The splitting test. In two independent hosts one may divide the target vertices
between them, ignoring all edges across the division. Each host only forbids
a red copy of the target inside a red neighbourhood. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] (b : ℕ) (J : SimpleGraph (V × (Fin b × Bool))),
      8 ≤ Fintype.card V → 4 ≤ b → b ≤ Fintype.card V → Fintype.card V ≤ 2^b →
      2^(128*b) ≤ ramseyNumber J → ramseyNumber J ≤ 2^(161*b) →
      (∀ a c : V × (Fin b × Bool), a.1 = c.1 → a.2.2 ≠ c.2.2 → J.Adj a c) →
      let B := C * (Nat.log 2 (Fintype.card V)+1) * ramseyNumber J
      ∀ (W U : Type) [Fintype W] [Fintype U] (P : SimpleGraph W) (Q : SimpleGraph U),
      (∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) →
      (∀ e : J.Copy Q, ∀ z, ¬ ∀ i, Q.Adj z (e i)) →
      B < Fintype.card W → B < Fintype.card U →
      ∃ s : Set (V × (Fin b × Bool)), J.induce s ⊑ Pᶜ ∧ J.induce sᶜ ⊑ Qᶜ

theorem necessity (h : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → f n ≤ C * Real.log (n : ℝ)) :
    H1 ∧ H2 := by
  obtain ⟨c,hc⟩ := discrete_necessary h
  have hv := tests_necessary hc
  constructor
  · refine ⟨3*c,?_⟩
    intro V inst b J hn hb hu hs h0 h1 hf B W iw P hp _ hm
    by_contra hc'
    exact hm.not_ge (hv V b J hn hb hu hs h0 h1 hf W P hc' hp)
  · refine ⟨3*c,?_⟩
    intro V inst b J hn hb hu hs h0 h1 hf B W U iw iu P Q hp hq hw hv'
    have g := hv V b J hn hb hu hs h0 h1 hf
    have hP : J ⊑ Pᶜ := by
      by_contra h
      exact hw.not_ge (g W P h hp)
    have hQ : J ⊑ Qᶜ := by
      by_contra h
      exact hv'.not_ge (g U Q h hq)
    exact ⟨∅,⟨hP.some.comp (Copy.induce J _)⟩,⟨hQ.some.comp (Copy.induce J _)⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_ramsey_vertex_deletion_ratio_log_bound.main := by
  intro h1 h2
  obtain ⟨c,hc⟩ := h1
  obtain ⟨d,hd⟩ := h2
  apply discrete_suffices
  apply to_discrete (C := 16*(c+d))
  intro V inst b J hn hb hu hs hl hr hf B W iw P hp ht
  let K := (c+d)*(Nat.log 2 (Fintype.card V)+1)*ramseyNumber J
  have he : B = 16*K := by unfold B K; ring
  have hkc : c*(Nat.log 2 (Fintype.card V)+1)*ramseyNumber J ≤ K :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have hkd : d*(Nat.log 2 (Fintype.card V)+1)*ramseyNumber J ≤ K :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  rw [he]
  refine two_tests J K ?_ ?_ P hp ht
  · intro W iw P hp hE hm
    exact hc V b J hn hb hu hs hl hr hf W P hp hE (hkc.trans_lt hm)
  · intro W U iw iu P Q hp hq hw hv
    exact hd V b J hn hb hu hs hl hr hf W U P Q hp hq (hkd.trans_lt hw) (hkd.trans_lt hv)

end OMA.R_ramsey_vertex_deletion_ratio_log_bound_R1
