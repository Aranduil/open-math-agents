import OMAReductions.R_TuzaConjecture_tuza_conjecture_R1_H2_R2_H1_R1
import Mathlib

-- Source: proofs/TuzaConjecture.tuza_conjecture.R3.H2.R1.H1.lean (@EHRobinson, PR #397238)

/-!
# Tuza's inequality for graphs on at most ten vertices

This file settles the step
`TuzaConjecture.tuza_conjecture.R1.H2.R2.H1.R1.H1`.
It reuses the proof given for `TuzaConjecture.tuza_conjecture.R3.H2.R1.H1` by `@EHRobinson`
(PR #397238); only the import and the final theorem `OMA.solution` differ. That proof covers
every graph on at most ten vertices. Of the hypotheses of the present step, only
`Fintype.card V ≤ 10` is used; the others are not used.

**Goal.** Every graph `G` on at most ten vertices satisfies `τ(G) ≤ 2 ν(G)`. Such a graph embeds
in `Fin 10`, and the inequality passes back along the embedding (`Good.of_map`), so we work on
`Fin 10`.

**Certificate form.** `Good G` says that some triangle packing `P` and some triangle cover `C`
satisfy `|C| ≤ 2 |P|`. This gives the inequality (`Good.ineq`). We prove `Good G` by strong
induction on the number of edges (`good10`).

**Local reduction** (`reduce`). Let `P₀` be a nonempty triangle packing of `G` and `C₀` a set of
at most `2 |P₀|` edges, such that every triangle of `G` sharing an edge with a member of `P₀`
contains an edge of `C₀`. Delete `C₀` and all edges of `P₀`. A good pair `P', C'` for the smaller
graph gives the good pair `P' ∪ P₀, C' ∪ C₀` for `G`. Also, an edge in no triangle can simply be
deleted (`useless`).

**Invariant** (`Hyp D G`). All graphs with fewer edges are good, and every vertex of `G` that is
not isolated has degree at least `D`. Here `D` is the least positive degree. After relabelling,
vertex `0` has neighbours exactly `1, ..., D` (`root`).

**Case trees.** A state is a pair `Y, N` of bit masks: known edges and known non-edges, the pair
`(i, j)` being bit `10 i + j`. All other pairs are undecided. A `Tree` refutes a state:
* `leaf P C`: the local reduction applies, with every undecided pair treated as a possible edge
  (`C` is a bit mask);
* `useless i j`: the edge `ij` lies in no possible triangle;
* `deg i j`: vertex `i` has a neighbour `j`, but too many non-edges for degree `D`;
* `br i j a b`: `ij` is a non-edge (tree `a`) or an edge (tree `b`);
* `orb i j ps a b`: each `p` in `ps` is a permutation of the vertices preserving the state. If `ij`
  or one of its images is a non-edge, then by symmetry `ij` is (tree `a`); otherwise `ij` and all
  its images are edges (tree `b`).

**What the kernel checks.** A computer search found the nine trees `t1, ..., t9`, one for each `D`.
The search is not trusted: `check` tests every node, and `c1, ..., c9` run `check` by
`decide +kernel`. The theorem `sound` holds for every degree parameter `D`, every tree `t` and every
state `Y, N`: if `check D t Y N = true`, then every graph `G` on `Fin 10` that lies in the state
(`Sat G Y N`) and satisfies `Hyp D G` is good.
-/

namespace Tuza10
open TuzaConjecture Finset

def Good {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (P : Finset (Finset V)) (C : Finset (Sym2 V)),
    (∀ t ∈ P, G.IsNClique 3 t) ∧ (∀ s ∈ P, ∀ t ∈ P, s ≠ t → (s ∩ t).card ≤ 1) ∧
    (∀ e ∈ C, e ∈ G.edgeSet) ∧
    (∀ t, G.IsNClique 3 t → ∃ e ∈ C, ∀ x ∈ e, x ∈ t) ∧ C.card ≤ 2 * P.card

theorem Good.ineq {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (h : Good G) :
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G := by
  obtain ⟨P, C, h1, h2, h3, h4, h5⟩ := h
  have a : triangleCoverNumber G ≤ C.card := by
    apply Nat.sInf_le
    refine ⟨(C : Set (Sym2 V)), ⟨fun e he => h3 e (by simpa using he), fun t ht => ?_⟩, by simp⟩
    obtain ⟨e, he, hx⟩ := h4 t ht
    exact ⟨e, by simpa using he, hx⟩
  have b : P.card ≤ trianglePackingNumber G := by
    apply le_csSup
    · refine ⟨Fintype.card (Finset V), ?_⟩
      rintro n ⟨T, -, rfl⟩
      rw [← Nat.card_eq_fintype_card]
      exact Set.ncard_le_card T
    · refine ⟨(P : Set (Finset V)), ⟨fun t ht => h1 t (by simpa using ht), ?_⟩, by simp⟩
      intro s hs t ht hst
      have := h2 s (by simpa using hs) t (by simpa using ht) hst
      rw [← Finset.coe_inter, Set.ncard_coe_finset]
      exact this
  omega

theorem Good.of_map {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} (f : V ↪ W) (h : Good (G.map f)) : Good G := by
  classical
  obtain ⟨P, C, h1, h2, h3, h4, h5⟩ := h
  refine ⟨univ.filter (fun s => s.map f ∈ P), univ.filter (fun e => e.map f ∈ C),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht' := h1 _ (by simpa using ht)
    rw [SimpleGraph.isNClique_map_iff (by norm_num)] at ht'
    obtain ⟨s, hs, e⟩ := ht'
    rwa [← Finset.map_injective f e]
  · intro s hs t ht hst
    have := h2 _ (by simpa using hs) _ (by simpa using ht)
      (fun e => hst (Finset.map_injective f e))
    rwa [← Finset.map_inter, Finset.card_map] at this
  · intro e he
    have := h3 _ (by simpa using he)
    induction e with
    | _ a b => simpa using this
  · intro t ht
    have ht' : (G.map f).IsNClique 3 (t.map f) :=
      (SimpleGraph.isNClique_map_iff (by norm_num) ..).2 ⟨t, ht, rfl⟩
    obtain ⟨e, he, hx⟩ := h4 _ ht'
    induction e with
    | _ a b =>
      obtain ⟨a', ha, rfl⟩ := Finset.mem_map.1 (hx a (by simp))
      obtain ⟨b', hb, rfl⟩ := Finset.mem_map.1 (hx b (by simp))
      refine ⟨s(a', b'), by simpa using he, ?_⟩
      intro x hx
      rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption
  · have hP : P.card ≤ (univ.filter (fun s : Finset V => s.map f ∈ P)).card := by
      refine (Finset.card_le_card ?_).trans
        (Finset.card_image_le (f := fun s : Finset V => s.map f))
      intro t ht
      have ht' := h1 t ht
      rw [SimpleGraph.isNClique_map_iff (by norm_num)] at ht'
      obtain ⟨s, hs, rfl⟩ := ht'
      exact Finset.mem_image.2 ⟨s, by simpa using ht, rfl⟩
    have hC : (univ.filter (fun e : Sym2 V => e.map f ∈ C)).card ≤ C.card :=
      Finset.card_le_card_of_injOn (fun e => e.map f) (fun e he => by simpa using he)
        (fun a _ b _ h => Sym2.map.injective f.injective h)
    omega

/-- The local reduction. -/
theorem reduce (G : SimpleGraph (Fin 10))
    (IH : ∀ G' : SimpleGraph (Fin 10), G'.edgeSet.ncard < G.edgeSet.ncard → Good G')
    (P0 : Finset (Finset (Fin 10))) (C0 : Finset (Sym2 (Fin 10))) (hne : P0.Nonempty)
    (h1 : ∀ t ∈ P0, G.IsNClique 3 t)
    (h2 : ∀ s ∈ P0, ∀ t ∈ P0, s ≠ t → (s ∩ t).card ≤ 1)
    (h4 : ∀ t, G.IsNClique 3 t → ∀ s ∈ P0, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → x ∈ t → y ∈ t →
      ∃ e ∈ C0, ∀ x ∈ e, x ∈ t ∧ e ∈ G.edgeSet)
    (h5 : C0.card ≤ 2 * P0.card) : Good G := by
  classical
  let D : Set (Sym2 (Fin 10)) := {e | e ∈ C0 ∨ ∃ s ∈ P0, ∀ x ∈ e, x ∈ s}
  have hadj : ∀ a b, (G.deleteEdges D).Adj a b ↔ G.Adj a b ∧ s(a, b) ∉ D := by
    intro a b; simp [SimpleGraph.deleteEdges_adj]
  have hlt : (G.deleteEdges D).edgeSet.ncard < G.edgeSet.ncard := by
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    rw [SimpleGraph.edgeSet_ssubset_edgeSet]
    refine lt_of_le_of_ne (SimpleGraph.deleteEdges_le D) ?_
    intro he
    obtain ⟨s, hs⟩ := hne
    obtain ⟨a, b, c, hab, -, -, rfl⟩ := SimpleGraph.is3Clique_iff.1 (h1 s hs)
    rw [← he, hadj] at hab
    refine hab.2 (Or.inr ⟨_, hs, ?_⟩)
    intro x hx
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp
  obtain ⟨P', C', g1, g2, g3, g4, g5⟩ := IH _ hlt
  have key : ∀ t, (G.deleteEdges D).IsNClique 3 t → ∀ s ∈ P0, (s ∩ t).card ≤ 1 := by
    intro t ht s hs
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    rw [Finset.mem_inter] at ha hb
    have := ht.1 (Finset.mem_coe.2 ha.2) (Finset.mem_coe.2 hb.2) hab
    rw [hadj] at this
    refine this.2 (Or.inr ⟨s, hs, ?_⟩)
    intro x hx
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact ha.1
    · exact hb.1
  have hdis : Disjoint P' P0 := by
    rw [Finset.disjoint_left]
    intro t ht ht0
    have := key t (g1 t ht) t ht0
    rw [Finset.inter_self, (h1 t ht0).2] at this
    omega
  refine ⟨P' ∪ P0, C' ∪ C0.filter (· ∈ G.edgeSet), ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_union.1 ht with h | h
    · exact (g1 t h).mono (SimpleGraph.deleteEdges_le D)
    · exact h1 t h
  · intro s hs t ht hst
    rcases Finset.mem_union.1 hs with h | h <;> rcases Finset.mem_union.1 ht with h' | h'
    · exact g2 s h t h' hst
    · rw [Finset.inter_comm]; exact key s (g1 s h) t h'
    · exact key t (g1 t h') s h
    · exact h2 s h t h' hst
  · intro e he
    rcases Finset.mem_union.1 he with h | h
    · exact SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le D) (g3 e h)
    · exact (Finset.mem_filter.1 h).2
  · intro t ht
    by_cases hc : ∃ e ∈ C0, ∀ x ∈ e, x ∈ t ∧ e ∈ G.edgeSet
    · obtain ⟨e, he, hx⟩ := hc
      refine ⟨e, Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he, ?_⟩), fun x hx' => (hx x hx').1⟩
      induction e with
      | _ a b => exact (hx a (by simp)).2
    · have : (G.deleteEdges D).IsNClique 3 t := by
        refine ⟨?_, ht.2⟩
        intro a ha b hb hab
        have hG := ht.1 ha hb hab
        rw [Finset.mem_coe] at ha hb
        rw [hadj]
        refine ⟨hG, ?_⟩
        rintro (h | ⟨s, hs, h⟩)
        · refine hc ⟨_, h, ?_⟩
          intro x hx
          rcases Sym2.mem_iff.1 hx with rfl | rfl
          · exact ⟨ha, hG⟩
          · exact ⟨hb, hG⟩
        · exact hc (h4 t ht s hs a (h a (by simp)) b (h b (by simp)) hab ha hb)
      obtain ⟨e, he, hx⟩ := g4 t this
      exact ⟨e, Finset.mem_union_left _ he, hx⟩
  · have a1 := Finset.card_union_le C' (C0.filter (· ∈ G.edgeSet))
    have a2 := Finset.card_filter_le C0 (· ∈ G.edgeSet)
    rw [Finset.card_union_of_disjoint hdis]
    omega

/-- An edge in no triangle can be deleted. -/
theorem useless (G : SimpleGraph (Fin 10))
    (IH : ∀ G' : SimpleGraph (Fin 10), G'.edgeSet.ncard < G.edgeSet.ncard → Good G')
    (i j : Fin 10) (hij : G.Adj i j) (h : ∀ k, G.Adj i k → G.Adj j k → False) : Good G := by
  classical
  have hle := SimpleGraph.deleteEdges_le (G := G) {s(i, j)}
  have hlt : (G.deleteEdges {s(i, j)}).edgeSet.ncard < G.edgeSet.ncard := by
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    rw [SimpleGraph.edgeSet_ssubset_edgeSet]
    refine lt_of_le_of_ne hle ?_
    intro he
    rw [← he, SimpleGraph.deleteEdges_adj] at hij
    exact hij.2 rfl
  obtain ⟨P, C, g1, g2, g3, g4, g5⟩ := IH _ hlt
  refine ⟨P, C, fun t ht => (g1 t ht).mono hle, g2,
    fun e he => SimpleGraph.edgeSet_mono hle (g3 e he), ?_, g5⟩
  intro t ht
  apply g4 t
  refine ⟨?_, ht.2⟩
  intro a ha b hb hab
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨ht.1 ha hb hab, ?_⟩
  intro he
  have hcard : 2 < t.card := by rw [ht.2]; norm_num
  rw [Finset.mem_coe] at ha hb
  obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ t, c ≠ a ∧ c ≠ b := by
    by_contra hcon
    push Not at hcon
    have : t ⊆ {a, b} := by
      intro c hc
      by_cases h' : c = a
      · simp [h']
      · simp [hcon c hc h']
    have := (Finset.card_le_card this).trans Finset.card_le_two
    omega
  have e1 := ht.1 (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hc) hca.symm
  have e2 := ht.1 (Finset.mem_coe.2 hb) (Finset.mem_coe.2 hc) hcb.symm
  rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h c e1 e2
  · exact h c e2 e1

/- ### The checker -/

inductive Tree where
  | leaf (P : List (ℕ × ℕ × ℕ)) (C : ℕ)
  | useless (i j : ℕ)
  | deg (i j : ℕ)
  | br (i j : ℕ) (a b : Tree)
  | orb (i j : ℕ) (ps : List (List ℕ)) (a b : Tree)

abbrev F := Fin 10
def fn (n : ℕ) : F := ⟨n % 10, Nat.mod_lt _ (by norm_num)⟩
def fr : List F := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
theorem mem_fr (x : F) : x ∈ fr := by revert x; decide
def bt (m : ℕ) (i j : F) : Bool := m.testBit (10 * i.val + j.val)
def st (m : ℕ) (i j : F) : ℕ := m ||| 2 ^ (10 * i.val + j.val) ||| 2 ^ (10 * j.val + i.val)

theorem bt_st {m : ℕ} {i j a b : F} (h : bt (st m i j) a b = true) :
    bt m a b = true ∨ (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  simp only [bt, st, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · right; left; constructor <;> (apply Fin.ext; omega)
  · right; right; constructor <;> (apply Fin.ext; omega)

theorem foldl_st {α : Type} (R : F → F → Prop) (hR : ∀ a b, R a b → R b a) (f g : α → F) :
    ∀ (l : List α) (m : ℕ), (∀ a b, bt m a b = true → R a b) → (∀ x ∈ l, R (f x) (g x)) →
      ∀ a b, bt (l.foldl (fun m x => st m (f x) (g x)) m) a b = true → R a b := by
  intro l
  induction l with
  | nil => intro m h _ a b hab; exact h a b hab
  | cons x l ih =>
    intro m h hl
    apply ih
    · intro a b hab
      rcases bt_st hab with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h a b h'
      · exact hl x (by simp)
      · exact hR _ _ (hl x (by simp))
    · intro y hy; exact hl y (by simp [hy])

def hit (C : ℕ) (x y : F) : Bool := bt C x y || bt C y x
def ech (N C : ℕ) (x y : F) : Bool :=
  hit C x y || fr.all (fun k => k == x || k == y || bt N x k || bt N y k || hit C x k || hit C y k)
def tch (Y N C : ℕ) (t : F × F × F) : Bool :=
  bt Y t.1 t.2.1 && bt Y t.1 t.2.2 && bt Y t.2.1 t.2.2 &&
  ech N C t.1 t.2.1 && ech N C t.1 t.2.2 && ech N C t.2.1 t.2.2
def inT (x : F) (t : F × F × F) : Bool := x == t.1 || x == t.2.1 || x == t.2.2
def nd (s t : F × F × F) : Bool :=
  !(inT s.1 t && inT s.2.1 t) && !(inT s.1 t && inT s.2.2 t) && !(inT s.2.1 t && inT s.2.2 t)
def disj : List (F × F × F) → Bool
  | [] => true
  | t :: l => l.all (fun s => nd t s) && disj l
def prs : List (F × F) := fr.flatMap (fun i => fr.map (fun j => (i, j)))
def lch (Y N : ℕ) (Q : List (F × F × F)) (C : ℕ) : Bool :=
  !Q.isEmpty && Q.all (tch Y N C) && disj Q &&
    decide ((prs.filter (fun p => bt C p.1 p.2)).length ≤ 2 * Q.length)
def app (p : List ℕ) (i : F) : F := fn (p.getD i.val 0)
def pok (Y N : ℕ) (p : List ℕ) : Bool :=
  fr.all (fun i => fr.all (fun j =>
    (i == j || !(app p i == app p j)) && (!bt Y i j || bt Y (app p i) (app p j)) &&
      (!bt N i j || bt N (app p i) (app p j))))

def check (D : ℕ) : Tree → ℕ → ℕ → Bool
  | .leaf P C, Y, N => lch Y N (P.map (fun t => (fn t.1, fn t.2.1, fn t.2.2))) C
  | .useless i j, Y, N => bt Y (fn i) (fn j) && fr.all (fun k => bt N (fn i) k || bt N (fn j) k ||
      k == fn i || k == fn j)
  | .deg i j, Y, N => bt Y (fn i) (fn j) &&
      decide ((fr.filter (fun k => !(k == fn i) && !bt N (fn i) k)).length < D)
  | .br i j a b, Y, N => check D a Y (st N (fn i) (fn j)) && check D b (st Y (fn i) (fn j)) N
  | .orb i j ps a b, Y, N => ps.all (pok Y N) && check D a Y (st N (fn i) (fn j)) &&
      check D b (ps.foldl (fun m p => st m (app p (fn i)) (app p (fn j))) (st Y (fn i) (fn j))) N

/- ### Soundness -/

def Sat (G : SimpleGraph F) (Y N : ℕ) : Prop :=
  (∀ i j, bt Y i j = true → G.Adj i j) ∧ (∀ i j, bt N i j = true → ¬ G.Adj i j)

def Hyp (D : ℕ) (G : SimpleGraph F) : Prop :=
  (∀ G' : SimpleGraph F, G'.edgeSet.ncard < G.edgeSet.ncard → Good G') ∧
  ∀ v w, G.Adj v w → D ≤ {u | G.Adj v u}.ncard

theorem map_adj' (G : SimpleGraph F) (e : F ≃ F) (a b : F) :
    (G.map e.toEmbedding).Adj a b ↔ G.Adj (e.symm a) (e.symm b) := by
  have := SimpleGraph.map_adj_apply (G := G) (f := e.toEmbedding) (a := e.symm a) (b := e.symm b)
  simpa using this

theorem Hyp.map {D : ℕ} {G : SimpleGraph F} (h : Hyp D G) (e : F ≃ F) :
    Hyp D (G.map e.toEmbedding) := by
  constructor
  · intro G' hG'
    apply h.1
    rwa [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ (Function.Embedding.injective _)]
      at hG'
  · intro v w hvw
    rw [map_adj'] at hvw
    have := h.2 _ _ hvw
    have he : {u | (G.map e.toEmbedding).Adj v u} = e '' {u | G.Adj (e.symm v) u} := by
      ext u
      simp only [Set.mem_ofPred_eq, map_adj', Set.mem_image]
      constructor
      · intro hu; exact ⟨_, hu, by simp⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    rwa [he, Set.ncard_image_of_injective _ e.injective]

theorem ech_sound {G : SimpleGraph F} {Y N C : ℕ} (hS : Sat G Y N) {x y : F}
    (h : ech N C x y = true) (hxy : G.Adj x y) {t : Finset F} (ht : G.IsNClique 3 t)
    (hx : x ∈ t) (hy : y ∈ t) :
    ∃ u ∈ t, ∃ v ∈ t, G.Adj u v ∧ bt C u v = true := by
  have hh : ∀ u ∈ t, ∀ v ∈ t, G.Adj u v → hit C u v = true →
      ∃ u ∈ t, ∃ v ∈ t, G.Adj u v ∧ bt C u v = true := by
    intro u hu v hv huv h
    simp only [hit, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨u, hu, v, hv, huv, h⟩
    · exact ⟨v, hv, u, hu, huv.symm, h⟩
  simp only [ech, Bool.or_eq_true] at h
  rcases h with h | h
  · exact hh x hx y hy hxy h
  obtain ⟨c, hc, hcx, hcy⟩ : ∃ c ∈ t, c ≠ x ∧ c ≠ y := by
    by_contra hcon
    push Not at hcon
    have : t ⊆ {x, y} := by
      intro c hc
      by_cases h' : c = x
      · simp [h']
      · simp [hcon c hc h']
    have := (Finset.card_le_card this).trans Finset.card_le_two
    have := ht.2
    omega
  have e1 := ht.1 (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hc) hcx.symm
  have e2 := ht.1 (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hc) hcy.symm
  have := List.all_eq_true.1 h c (mem_fr c)
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with ((((h | h) | h) | h) | h) | h
  · exact absurd h hcx
  · exact absurd h hcy
  · exact absurd e1 (hS.2 _ _ h)
  · exact absurd e2 (hS.2 _ _ h)
  · exact hh x hx c hc e1 h
  · exact hh y hy c hc e2 h

def tset (t : F × F × F) : Finset F := {t.1, t.2.1, t.2.2}

theorem nd_sound {s t : F × F × F} (h : nd s t = true) : (tset s ∩ tset t).card ≤ 1 := by
  have hin : ∀ x, x ∈ tset t ↔ inT x t = true := by
    intro x; simp [tset, inT, or_assoc]
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_inter, hin] at ha hb
  obtain ⟨ha, ha'⟩ := ha
  obtain ⟨hb, hb'⟩ := hb
  simp only [tset, Finset.mem_insert, Finset.mem_singleton] at ha hb
  simp only [nd, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all

theorem disj_sound : ∀ {Q : List (F × F × F)}, disj Q = true →
    Q.Pairwise (fun s t => (tset s ∩ tset t).card ≤ 1)
  | [], _ => List.Pairwise.nil
  | t :: l, h => by
    simp only [disj, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons (fun s hs => nd_sound (h.1 s hs)) (disj_sound h.2)

theorem lch_sound {D : ℕ} {G : SimpleGraph F} {Y N C : ℕ} {Q : List (F × F × F)}
    (hS : Sat G Y N) (hH : Hyp D G) (h : lch Y N Q C = true) : Good G := by
  classical
  simp only [lch, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hcl : ∀ q ∈ Q, G.Adj q.1 q.2.1 ∧ G.Adj q.1 q.2.2 ∧ G.Adj q.2.1 q.2.2 := by
    intro q hq
    have := h2 q hq
    simp only [tch, Bool.and_eq_true] at this
    exact ⟨hS.1 _ _ this.1.1.1.1.1, hS.1 _ _ this.1.1.1.1.2, hS.1 _ _ this.1.1.1.2⟩
  have hcl' : ∀ q ∈ Q, G.IsNClique 3 (tset q) := by
    intro q hq
    exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, (hcl q hq).1, (hcl q hq).2.1, (hcl q hq).2.2, rfl⟩
  have hpw := disj_sound h3
  have hnod : (Q.map tset).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine hpw.imp_of_mem ?_
    intro a b ha hb hab he
    rw [← he, Finset.inter_self, (hcl' a ha).2] at hab
    omega
  have hcard : (Q.map tset).toFinset.card = Q.length := by
    rw [List.toFinset_card_of_nodup hnod, List.length_map]
  refine reduce G hH.1 (Q.map tset).toFinset
    (((prs.filter (fun p => bt C p.1 p.2)).map (fun p => s(p.1, p.2))).toFinset) ?_ ?_ ?_ ?_ ?_
  · cases Q with
    | nil => simp at h1
    | cons q l => exact ⟨tset q, by simp⟩
  · intro t ht
    simp only [List.mem_toFinset, List.mem_map] at ht
    obtain ⟨q, hq, rfl⟩ := ht
    exact hcl' q hq
  · intro s hs t ht hst
    simp only [List.mem_toFinset, List.mem_map] at hs ht
    obtain ⟨p, hp, rfl⟩ := hs
    obtain ⟨q, hq, rfl⟩ := ht
    have hsym : Std.Symm (fun s t : F × F × F => (tset s ∩ tset t).card ≤ 1) :=
      ⟨fun a b h => by rwa [Finset.inter_comm]⟩
    exact hpw.forall hp hq (fun e => hst (by rw [e]))
  · intro t ht s hs x hx y hy hxy hxt hyt
    simp only [List.mem_toFinset, List.mem_map] at hs
    obtain ⟨q, hq, rfl⟩ := hs
    have hq' := h2 q hq
    simp only [tch, Bool.and_eq_true] at hq'
    obtain ⟨a1, a2, a3⟩ := hcl q hq
    have : ∃ u ∈ t, ∃ v ∈ t, G.Adj u v ∧ bt C u v = true := by
      simp only [tset, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact ech_sound hS hq'.1.1.2 a1 ht hxt hyt
      · exact ech_sound hS hq'.1.2 a2 ht hxt hyt
      · exact ech_sound hS hq'.1.1.2 a1 ht hyt hxt
      · exact absurd rfl hxy
      · exact ech_sound hS hq'.2 a3 ht hxt hyt
      · exact ech_sound hS hq'.1.2 a2 ht hyt hxt
      · exact ech_sound hS hq'.2 a3 ht hyt hxt
      · exact absurd rfl hxy
    obtain ⟨u, hu, v, hv, huv, hC⟩ := this
    refine ⟨s(u, v), ?_, ?_⟩
    · simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
      refine ⟨(u, v), ⟨?_, hC⟩, rfl⟩
      simp only [prs, List.mem_flatMap, List.mem_map]
      exact ⟨u, mem_fr u, v, mem_fr v, rfl⟩
    · intro z hz
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact ⟨hu, huv⟩
      · exact ⟨hv, huv⟩
  · rw [hcard]
    refine (List.toFinset_card_le _).trans ?_
    rwa [List.length_map]

theorem sound (D : ℕ) : ∀ (t : Tree) (Y N : ℕ), check D t Y N = true →
    ∀ G : SimpleGraph F, Sat G Y N → Hyp D G → Good G := by
  intro t
  induction t with
  | leaf P C => intro Y N h G hS hH; exact lch_sound hS hH h
  | useless i j =>
    intro Y N h G hS hH
    simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    refine useless G hH.1 _ _ (hS.1 _ _ h.1) ?_
    intro k h1 h2
    rcases h.2 k (mem_fr k) with ((h' | h') | h') | h'
    · exact hS.2 _ _ h' h1
    · exact hS.2 _ _ h' h2
    · exact h1.ne h'.symm
    · exact h2.ne h'.symm
  | deg i j =>
    intro Y N h G hS hH
    exfalso
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := hH.2 _ _ (hS.1 _ _ h.1)
    have h2 : {u | G.Adj (fn i) u}.ncard ≤
        (fr.filter (fun k => !(k == fn i) && !bt N (fn i) k)).length := by
      refine le_trans ?_ (List.toFinset_card_le _)
      rw [← Set.ncard_coe_finset]
      apply Set.ncard_le_ncard _ (Set.toFinite _)
      intro u hu
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, Bool.and_eq_true,
        Bool.not_eq_true', beq_eq_false_iff_ne]
      refine ⟨mem_fr u, fun e => (hu : G.Adj _ _).ne e.symm, ?_⟩
      by_contra hc
      exact hS.2 _ _ (by simpa using hc) hu
    omega
  | br i j a b iha ihb =>
    intro Y N h G hS hH
    simp only [check, Bool.and_eq_true] at h
    by_cases hij : G.Adj (fn i) (fn j)
    · refine ihb _ _ h.2 G ⟨?_, hS.2⟩ hH
      exact foldl_st G.Adj (fun _ _ h => h.symm) (fun _ : Unit => fn i) (fun _ => fn j) [()] Y hS.1
        (fun _ _ => hij)
    · refine iha _ _ h.1 G ⟨hS.1, ?_⟩ hH
      exact foldl_st (fun a b => ¬ G.Adj a b) (fun _ _ h h' => h h'.symm)
        (fun _ : Unit => fn i) (fun _ => fn j) [()] N hS.2 (fun _ _ => hij)
  | orb i j ps a b iha ihb =>
    intro Y N h G hS hH
    simp only [check, Bool.and_eq_true, List.all_eq_true] at h
    have ha : ∀ G : SimpleGraph F, Sat G Y N → Hyp D G → ¬ G.Adj (fn i) (fn j) → Good G := by
      intro G hS hH hij
      refine iha _ _ h.1.2 G ⟨hS.1, ?_⟩ hH
      exact foldl_st (fun a b => ¬ G.Adj a b) (fun _ _ h h' => h h'.symm)
        (fun _ : Unit => fn i) (fun _ => fn j) [()] N hS.2 (fun _ _ => hij)
    by_cases hij : G.Adj (fn i) (fn j)
    swap
    · exact ha G hS hH hij
    by_cases hp : ∀ p ∈ ps, G.Adj (app p (fn i)) (app p (fn j))
    · refine ihb _ _ h.2 G ⟨?_, hS.2⟩ hH
      refine foldl_st G.Adj (fun _ _ h => h.symm) (fun p => app p (fn i)) (fun p => app p (fn j))
        ps _ ?_ hp
      exact foldl_st G.Adj (fun _ _ h => h.symm) (fun _ : Unit => fn i) (fun _ => fn j) [()] Y hS.1
        (fun _ _ => hij)
    · push Not at hp
      obtain ⟨p, hp, hpe⟩ := hp
      have hk := h.1.1 p hp
      simp only [pok, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq, beq_eq_false_iff_ne] at hk
      have hinj : Function.Injective (app p) := by
        intro x y hxy
        rcases (hk x (mem_fr x) y (mem_fr y)).1.1 with h | h
        · exact h
        · exact absurd hxy h
      let e : F ≃ F := Equiv.ofBijective (app p) (Finite.injective_iff_bijective.1 hinj)
      have hadj : ∀ x y, (G.map e.symm.toEmbedding).Adj x y ↔ G.Adj (app p x) (app p y) := by
        intro x y; rw [map_adj']; rfl
      refine Good.of_map e.symm.toEmbedding (ha _ ⟨?_, ?_⟩ (hH.map e.symm) ?_)
      · intro x y hxy
        rw [hadj]
        rcases (hk x (mem_fr x) y (mem_fr y)).1.2 with h | h
        · rw [hxy] at h; exact absurd h (by simp)
        · exact hS.1 _ _ h
      · intro x y hxy
        rw [hadj]
        rcases (hk x (mem_fr x) y (mem_fr y)).2 with h | h
        · rw [hxy] at h; exact absurd h (by simp)
        · exact hS.2 _ _ h
      · rw [hadj]; exact hpe

/-- Vertex `0` has neighbours exactly `1, ..., D`. -/
def rY (D : ℕ) : ℕ := (fr.filter (fun k => decide (1 ≤ k.val ∧ k.val ≤ D))).foldl
  (fun m k => st m 0 k) 0
def rN (D : ℕ) : ℕ := (fr.filter (fun k => decide (D < k.val))).foldl (fun m k => st m 0 k) 0

theorem root {D : ℕ} {t : Tree} (h : check D t (rY D) (rN D) = true) (G : SimpleGraph F)
    (hH : Hyp D G) (v : F) (hv : {u | G.Adj v u}.ncard = D) (hD : D ≤ 9) : Good G := by
  classical
  have hc : Fintype.card {x // G.Adj v x} = Fintype.card {k : F // 1 ≤ k.val ∧ k.val ≤ D} := by
    have e1 : Fintype.card {x // G.Adj v x} = D := by
      rw [← hv, ← Nat.card_eq_fintype_card]; rfl
    rw [e1, Fintype.card_subtype]
    interval_cases D <;> decide
  have hc' : Fintype.card {x // ¬ G.Adj v x} = Fintype.card {k : F // ¬ (1 ≤ k.val ∧ k.val ≤ D)} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hc]
  let e0 : F ≃ F := Equiv.subtypeCongr (Fintype.equivOfCardEq hc) (Fintype.equivOfCardEq hc')
  have he0 : ∀ x, G.Adj v x ↔ (1 ≤ (e0 x).val ∧ (e0 x).val ≤ D) := by
    intro x
    by_cases hx : G.Adj v x
    · have : e0 x = (Fintype.equivOfCardEq hc ⟨x, hx⟩ : F) := by
        simp [e0, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos hx]
      rw [this]
      exact ⟨fun _ => (Fintype.equivOfCardEq hc ⟨x, hx⟩).2, fun _ => hx⟩
    · have : e0 x = (Fintype.equivOfCardEq hc' ⟨x, hx⟩ : F) := by
        simp [e0, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg hx]
      rw [this]
      exact ⟨fun h => absurd h hx, fun h => absurd h (Fintype.equivOfCardEq hc' ⟨x, hx⟩).2⟩
  have hvv : ¬ (1 ≤ (e0 v).val ∧ (e0 v).val ≤ D) := by rw [← he0]; exact G.loopless.irrefl v
  let e : F ≃ F := e0.trans (Equiv.swap (e0 v) 0)
  have hev : e v = 0 := by simp [e]
  have he : ∀ x, G.Adj v x ↔ (1 ≤ (e x).val ∧ (e x).val ≤ D) := by
    intro x
    rw [he0]
    show _ ↔ (1 ≤ (Equiv.swap (e0 v) 0 (e0 x)).val ∧ (Equiv.swap (e0 v) 0 (e0 x)).val ≤ D)
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]; constructor
      · intro h; exact absurd h hvv
      · intro h; simp at h
    · rw [h2]; constructor
      · intro h; simp at h
      · intro h; exact absurd h hvv
    · rfl
  have hadj : ∀ k, (G.map e.toEmbedding).Adj 0 k ↔ (1 ≤ k.val ∧ k.val ≤ D) := by
    intro k
    rw [map_adj', ← hev, Equiv.symm_apply_apply, he, Equiv.apply_symm_apply]
  refine Good.of_map e.toEmbedding (sound D t _ _ h _ ⟨?_, ?_⟩ (hH.map e))
  · refine foldl_st (G.map e.toEmbedding).Adj (fun _ _ h => h.symm) (fun _ => 0) (fun k => k) _ 0 ?_ ?_
    · intro a b h; simp [bt] at h
    · intro k hk
      rw [hadj]
      simpa using (List.mem_filter.1 hk).2
  · refine foldl_st (fun a b => ¬ (G.map e.toEmbedding).Adj a b) (fun _ _ h h' => h h'.symm)
      (fun _ => 0) (fun k => k) _ 0 ?_ ?_
    · intro a b h; simp [bt] at h
    · intro k hk
      rw [hadj]
      have := (List.mem_filter.1 hk).2
      simp only [decide_eq_true_eq] at this
      omega

/- ### The case trees -/

def t1 : Tree :=
 
(.useless 0 1)

theorem c1 : check 1 t1 (rY 1) (rN 1) = true := by decide +kernel

def t2 : Tree :=
 
(.br 1 2
(.useless 0 1)
(.leaf [(0,1,2)] 4096))

theorem c2 : check 2 t2 (rY 2) (rN 2) = true := by decide +kernel

def t3 : Tree :=
 
(.orb 1 2 [[0,1,3,2,4,5,6,7,8,9],[0,2,3,1,4,5,6,7,8,9]]
(.orb 1 3 [[0,2,1,3,4,5,6,7,8,9]]
(.useless 0 1)
(.leaf [(0,1,3)] 8196))
(.leaf [(0,1,2)] 4104))

theorem c3 : check 3 t3 (rY 3) (rN 3) = true := by decide +kernel

def t4 : Tree :=
 
(.orb 1 2 [[0,1,3,2,4,5,6,7,8,9],[0,1,4,2,3,5,6,7,8,9],[0,2,3,1,4,5,6,7,8,9],[0,2,4,1,3,5,6,7,8,9],[0,3,4,1,2,5,6,7,8,9]]
(.orb 1 3 [[0,1,2,4,3,5,6,7,8,9],[0,2,1,3,4,5,6,7,8,9],[0,2,1,4,3,5,6,7,8,9]]
(.br 1 4
(.useless 0 1)
(.leaf [(0,1,4)] 16400))
(.leaf [(0,1,3),(0,2,4)] 25174032))
(.leaf [(0,1,2),(0,3,4)] 17179873304))

theorem c4 : check 4 t4 (rY 4) (rN 4) = true := by decide +kernel

def t5 : Tree :=
 
(.orb 1 2 [[0,1,3,2,4,5,6,7,8,9],[0,1,4,2,3,5,6,7,8,9],[0,1,5,2,3,4,6,7,8,9],[0,2,3,1,4,5,6,7,8,9],[0,2,4,1,3,5,6,7,8,9],[0,2,5,1,3,4,6,7,8,9],[0,3,4,1,2,5,6,7,8,9],[0,3,5,1,2,4,6,7,8,9],[0,4,5,1,2,3,6,7,8,9]]
(.orb 1 3 [[0,1,2,4,3,5,6,7,8,9],[0,1,2,5,3,4,6,7,8,9],[0,2,1,3,4,5,6,7,8,9],[0,2,1,4,3,5,6,7,8,9],[0,2,1,5,3,4,6,7,8,9]]
(.orb 1 4 [[0,1,2,3,5,4,6,7,8,9]]
(.br 1 5
(.br 1 6
(.deg 1 0)
(.br 1 7
(.deg 1 0)
(.br 1 8
(.deg 1 0)
(.br 1 9
(.deg 1 0)
(.useless 0 1)))))
(.leaf [(0,1,5)] 32800))
(.br 2 3
(.orb 2 4 [[0,1,2,3,5,4,6,7,8,9],[0,1,3,2,4,5,6,7,8,9],[0,1,3,2,5,4,6,7,8,9]]
(.br 2 5
(.br 2 6
(.deg 2 0)
(.br 2 7
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.useless 0 2)))))
(.leaf [(0,1,4),(0,2,5)] 33570856))
(.leaf [(0,1,4),(0,2,5)] 33570864))
(.leaf [(0,1,4),(0,2,3)] 8405040)))
(.orb 3 4 [[0,1,2,3,5,4,6,7,8,9],[0,1,2,4,5,3,6,7,8,9]]
(.orb 3 5 [[0,1,2,4,3,5,6,7,8,9]]
(.br 4 5
(.leaf [(0,1,3),(0,2,4)] 16785414)
(.leaf [(0,1,3),(0,4,5)] 35184372097030))
(.orb 1 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,5,8,6,7,9],[0,1,2,3,4,5,9,6,7,8],[0,2,1,3,4,5,6,7,8,9],[0,2,1,3,4,5,7,6,8,9],[0,2,1,3,4,5,8,6,7,9],[0,2,1,3,4,5,9,6,7,8],[0,3,4,1,2,5,6,7,8,9],[0,3,4,1,2,5,7,6,8,9],[0,3,4,1,2,5,8,6,7,9],[0,3,4,1,2,5,9,6,7,8],[0,4,3,1,2,5,6,7,8,9],[0,4,3,1,2,5,7,6,8,9],[0,4,3,1,2,5,8,6,7,9],[0,4,3,1,2,5,9,6,7,8]]
(.orb 1 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8]]
(.orb 1 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 1 9
(.deg 1 0)
(.orb 3 9 [[0,1,2,4,3,5,6,7,8,9]]
(.leaf [(0,1,3),(0,2,5)] 33587224)
(.br 5 9
(.leaf [(0,1,5),(1,3,9)] 549755838496)
(.br 2 9
(.orb 2 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,5,8,6,7,9],[1,0,9,3,4,5,6,7,8,2],[1,0,9,3,4,5,7,6,8,2],[1,0,9,3,4,5,8,6,7,2]]
(.orb 2 7 [[0,1,2,3,4,5,6,8,7,9]]
(.br 2 8
(.deg 2 0)
(.orb 3 8 [[0,1,2,4,3,5,6,7,8,9]]
(.leaf [(0,1,5),(0,2,3)] 33587224)
(.br 5 8
(.leaf [(0,2,5),(2,3,8)] 274903072800)
(.leaf [(2,3,8),(4,5,8),(0,2,4),(1,4,9),(3,5,9),(0,1,3)] 605201068117607708098566))))
(.orb 3 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,8,7,9]]
(.br 3 8
(.leaf [(0,1,5),(0,2,3)] 33587224)
(.br 4 7
(.br 5 7
(.deg 7 2)
(.br 6 7
(.deg 7 2)
(.br 7 8
(.deg 7 2)
(.br 7 9
(.deg 7 2)
(.leaf [(0,2,3),(2,4,5),(2,7,8)] 302231454938841984532488)))))
(.leaf [(0,2,5),(2,3,8),(2,4,7)] 141012668252196)))
(.leaf [(2,3,7),(2,4,8),(0,2,5),(0,1,3),(3,5,9),(1,4,5)] 618970905230696957511991302)))
(.orb 3 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,5,8,6,7,9],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,7,6,8,9],[0,1,2,4,3,5,8,6,7,9]]
(.orb 3 7 [[0,1,2,3,4,5,6,8,7,9]]
(.br 3 8
(.leaf [(0,1,5),(0,2,3)] 33587224)
(.leaf [(0,1,3),(2,3,5),(3,8,9)] 618970019642690721607057410))
(.leaf [(2,3,7),(3,8,9),(0,2,5),(0,1,4),(1,3,5),(4,5,9)] 619876714079564291247702022))
(.leaf [(2,3,6),(2,4,7),(0,2,5),(0,1,3),(3,5,9),(1,4,5)] 302674753820897126121474)))
(.orb 2 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,5,8,6,7,9],[1,0,9,3,4,5,6,7,8,2],[1,0,9,3,4,5,7,6,8,2],[1,0,9,3,4,5,8,6,7,2]]
(.orb 2 7 [[0,1,2,3,4,5,6,8,7,9]]
(.br 2 8
(.leaf [(0,1,3),(0,2,5),(2,4,9),(1,4,5),(3,5,9)] 302674753820897067401222)
(.orb 3 8 [[0,1,2,4,3,5,6,7,8,9]]
(.br 4 8
(.br 5 8
(.deg 8 2)
(.br 6 8
(.deg 8 2)
(.br 7 8
(.deg 8 2)
(.br 8 9
(.deg 8 2)
(.leaf [(0,2,3),(2,4,5),(2,8,9)] 618970019642725322408853512)))))
(.leaf [(0,2,3),(2,4,8),(2,5,9)] 576742227867336712))
(.leaf [(2,3,8),(0,2,4),(2,5,9),(1,3,9),(0,3,5),(1,4,5)] 302674753820897335836678)))
(.orb 3 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,8,7,9]]
(.br 3 8
(.orb 4 7 [[0,1,2,3,4,5,6,8,7,9]]
(.br 5 7
(.deg 7 2)
(.br 6 7
(.deg 7 2)
(.br 7 8
(.deg 7 2)
(.br 7 9
(.deg 7 2)
(.leaf [(0,2,3),(2,4,5),(2,7,8)] 302231454938842252967944)))))
(.leaf [(2,4,7),(0,2,3),(2,5,9),(1,3,5),(0,4,5),(1,4,9)] 619876714080444415576408088))
(.leaf [(2,3,8),(0,2,4),(2,5,9),(1,3,9),(0,3,5),(1,4,5)] 618970905230696820609908742))
(.leaf [(2,3,7),(2,4,8),(0,2,5),(0,1,3),(3,5,9),(1,4,5)] 302674753820897470054406)))
(.orb 3 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,5,8,6,7,9],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,7,6,8,9],[0,1,2,4,3,5,8,6,7,9]]
(.orb 3 7 [[0,1,2,3,4,5,6,8,7,9]]
(.br 3 8
(.leaf [(2,6,9),(0,2,3),(2,4,5),(0,1,5),(1,4,9),(3,5,9)] 302674753820313539059722)
(.leaf [(0,1,3),(2,3,5),(3,8,9)] 618970019642690721607057410))
(.leaf [(2,6,9),(2,3,7),(3,8,9),(0,2,5),(0,1,4),(1,3,5),(4,5,9)] 619877747025104455856553986))
(.leaf [(2,3,6),(3,7,9),(2,4,7),(0,2,5),(0,1,3),(2,8,9),(4,6,9)] 619877747025104455856553986)))))))
(.orb 3 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,7,9,8]]
(.br 3 9
(.leaf [(0,1,3),(0,2,5)] 33587224)
(.br 4 8
(.br 4 9
(.leaf [(0,1,4),(0,2,5)] 33587224)
(.br 5 8
(.br 2 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,3),(1,4,5),(1,8,9)] 618970019642725321822183434)))))
(.leaf [(0,1,3),(1,4,9),(1,5,8)] 288793326105690122)))
(.leaf [(0,1,5),(1,3,9),(1,4,8)] 282024733081634)))
(.orb 5 8 [[0,1,2,3,4,5,6,7,9,8]]
(.leaf [(0,1,5),(1,3,8),(1,4,9)] 563224831877152)
(.br 8 9
(.leaf [(0,1,3),(1,4,8),(1,5,9)] 576742227280191496)
(.leaf [(0,1,3),(1,4,5),(1,8,9)] 618970019642725321821708296)))))
(.orb 3 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,8,7,9],[0,1,2,4,3,5,6,9,7,8]]
(.orb 3 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 3 9
(.br 3 6
(.deg 3 0)
(.leaf [(0,1,3),(0,2,5)] 33587224))
(.orb 4 7 [[0,1,2,3,4,5,6,8,7,9]]
(.br 4 8
(.br 4 9
(.br 4 6
(.deg 4 0)
(.leaf [(0,1,4),(0,2,5)] 33587224))
(.orb 5 7 [[0,1,2,3,4,5,6,8,7,9]]
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,3),(1,4,5),(1,7,8)] 302231454938841666322442)))))
(.br 5 9
(.leaf [(1,5,7),(1,3,9),(0,1,4),(2,4,5),(0,2,3)] 302821822771610675347480)
(.br 7 8
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.br 2 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,3),(1,4,5),(1,7,9)] 604462909842498959998986)))))))
(.leaf [(0,1,3),(1,4,5),(1,7,8)] 302231454938841666322442)))))
(.br 4 9
(.br 5 7
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,3),(1,4,5),(1,7,8)] 302231454938841666338824)))))
(.orb 5 8 [[0,1,2,4,3,5,6,7,9,8]]
(.br 5 9
(.orb 7 8 [[0,1,2,4,3,5,6,7,9,8]]
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.br 2 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,3),(1,4,5),(1,7,9)] 604462909842498960015368)))))))
(.leaf [(0,1,3),(1,4,5),(1,7,8)] 302231454938841666338824))
(.br 7 8
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.br 2 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,3),(1,4,5),(1,7,9)] 604462909842498960015368)))))))
(.leaf [(0,1,3),(1,4,5),(1,7,8)] 302231454938841666338824)))
(.orb 7 8 [[0,1,2,4,3,5,6,7,9,8]]
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,3),(1,4,5),(1,7,9)] 604462909842498960015368))))
(.leaf [(0,1,3),(1,4,5),(1,7,8)] 302231454938841666338824))))
(.br 5 7
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,3),(1,4,5),(1,7,8)] 302231454938841666338824)))))
(.br 5 8
(.br 5 9
(.br 7 8
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.br 2 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,3),(1,4,5),(1,7,9)] 604462909842498960015368)))))))
(.leaf [(0,1,3),(1,4,5),(1,7,8)] 302231454938841666338824))
(.leaf [(1,5,7),(1,4,8),(0,1,3),(2,3,5),(0,2,4),(4,5,9)] 302821895145898388226054))
(.leaf [(1,5,7),(0,1,3),(1,4,9),(2,3,5),(0,2,4),(4,5,8)] 619876714080303678155161624)))))
(.br 4 9
(.orb 5 7 [[0,1,2,3,4,5,6,8,7,9]]
(.br 5 8
(.br 5 9
(.br 7 8
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.br 2 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,3),(1,4,5),(1,7,9)] 604462909842498960015368)))))))
(.leaf [(0,1,3),(1,4,5),(1,7,8)] 302231454938841666338824))
(.br 7 8
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.br 2 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,3),(1,4,5),(1,7,9)] 604462909842498960015368)))))))
(.leaf [(0,1,3),(1,4,5),(1,7,8)] 302231454938841666338824)))
(.leaf [(1,4,7),(1,3,9),(0,1,5),(0,2,4),(2,3,5),(4,5,8)] 619876714079881465690095640))
(.leaf [(1,3,9),(0,1,5),(0,2,4),(1,4,7),(2,3,5),(4,5,8)] 619876714079881465690095640))
(.orb 5 7 [[0,1,2,3,4,5,6,8,7,9]]
(.br 5 8
(.br 5 9
(.br 7 8
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.br 2 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,3),(1,4,5),(1,7,9)] 604462909842498960015368)))))))
(.leaf [(0,1,3),(1,4,5),(1,7,8)] 302231454938841666338824))
(.leaf [(1,4,7),(4,5,9),(0,2,4),(1,3,9),(0,1,5),(2,3,5)] 302821751171447800725510))
(.leaf [(1,4,7),(1,3,9),(0,1,5),(0,2,4),(2,3,5),(4,5,8)] 302822039401823952437254))
(.br 5 9
(.leaf [(1,3,9),(0,1,5),(0,2,4),(1,4,7),(2,3,5),(4,5,8)] 302821823193823140413464)
(.br 7 8
(.leaf [(0,1,3),(1,4,7),(1,5,8)] 288371113640640520)
(.leaf [(0,1,3),(1,4,5),(1,7,8)] 302231454938841666338824)))))))
(.br 4 7
(.orb 4 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 4 9
(.br 4 6
(.deg 4 0)
(.leaf [(0,1,4),(0,2,5)] 33587224))
(.br 5 7
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,4),(1,3,5),(1,7,8)] 302231454903691653980176)))))
(.br 5 8
(.br 5 9
(.br 7 8
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.br 2 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,4),(1,3,5),(1,7,9)] 604462909807348947656720)))))))
(.leaf [(0,1,4),(1,3,5),(1,7,8)] 302231454903691653980176))
(.leaf [(1,5,7),(1,3,8),(0,1,4),(2,4,5),(0,2,3),(3,5,9)] 302821894864698289422342))
(.leaf [(1,5,7),(3,5,8),(0,2,3),(0,1,4),(1,3,9),(2,4,5)] 619876714080022478056357912))))
(.br 5 7
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.br 8 9
(.orb 2 8 [[0,1,2,3,4,5,6,7,9,8]]
(.leaf [(1,3,8),(1,7,9),(0,1,4),(2,4,5),(0,2,3)] 885443750757395070982)
(.leaf [(1,7,8),(2,7,9),(2,3,8),(1,3,9),(0,3,5),(0,1,4)] 885443750757663506438))
(.leaf [(1,7,8),(3,8,9),(1,4,9),(0,1,3),(2,3,5),(0,2,4)] 618970905086440895113068550))))))
(.orb 5 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 5 9
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(2,5,7),(1,7,9),(0,2,3),(1,3,5),(0,4,5),(1,4,8)] 619574482696683077668724768))))
(.br 8 9
(.leaf [(0,1,5),(1,3,8),(1,4,9)] 563224831483936)
(.leaf [(1,5,7),(7,8,9),(1,3,8),(0,1,4),(2,4,5),(0,2,3)] 618970905158463269705506848)))
(.leaf [(1,5,7),(1,3,8),(0,1,4),(2,4,5),(0,2,3),(3,5,9)] 618970905734924022008930336))
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(2,5,7),(1,7,9),(0,2,3),(3,5,9),(1,3,8),(4,5,8)] 619574482625400295739392024))))
(.leaf [(0,2,3),(2,4,5),(0,1,4),(1,3,8),(3,5,9),(1,7,9),(5,7,8)] 619876714080303953033068568)))))
(.orb 4 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 4 9
(.br 5 7
(.orb 5 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 5 9
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.br 2 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,3),(1,4,5),(1,8,9)] 618970019642725321821790218)))))))
(.leaf [(0,1,5),(1,3,8),(1,7,9)] 604462909807589465546784))
(.leaf [(1,4,7),(1,3,8),(0,1,5),(0,2,3),(2,4,5),(3,5,9)] 302821750890247701921798))
(.leaf [(1,4,7),(0,1,5),(0,2,3),(1,3,8),(2,4,5),(3,5,9)] 619876714079600265591291928))
(.orb 5 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 5 9
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 2 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,3),(1,4,5),(1,8,9)] 618970019642725321821790218))))
(.leaf [(1,3,8),(1,7,9),(4,5,7),(0,1,5),(0,2,4),(2,3,5)] 618970167216678770692980742))
(.leaf [(1,3,8),(3,5,9),(0,2,3),(2,4,5),(0,1,4),(1,5,7)] 619876714079600265591291928))
(.leaf [(1,4,7),(0,1,5),(0,2,3),(1,3,8),(2,4,5),(3,5,9)] 619876714079600265591291928)))
(.orb 5 7 [[0,1,2,4,3,5,6,8,7,9]]
(.br 5 8
(.br 5 9
(.br 7 8
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.br 2 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,5),(1,3,8),(1,4,7)] 141012366811168)))))))
(.leaf [(0,1,5),(1,3,9),(1,7,8)] 302231454904207050039328))
(.leaf [(1,4,7),(1,3,8),(0,1,5),(0,2,3),(2,4,5),(3,5,9)] 302821750890247701921798))
(.leaf [(1,4,7),(1,3,9),(0,1,5),(0,2,3),(2,4,5),(3,5,8)] 302822039120623853633542))
(.br 5 9
(.leaf [(1,3,9),(3,5,8),(0,2,3),(2,4,5),(0,1,4),(1,5,7)] 302821822912623041609752)
(.br 7 8
(.leaf [(0,1,5),(1,3,8),(1,4,7)] 141012366819362)
(.leaf [(0,2,3),(2,4,5),(0,1,5),(1,4,7),(1,3,8),(3,5,9),(5,7,8)] 619876714080163215544713240)))))
(.br 5 7
(.orb 5 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 5 9
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,5),(1,3,8),(1,4,7)] 141012366811168))))
(.leaf [(0,1,5),(1,3,8),(1,7,9)] 604462909807589465546784))
(.leaf [(1,4,7),(1,3,8),(0,1,5),(0,2,3),(2,4,5),(3,5,9)] 619876714583932299189968928))
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(2,4,7),(1,7,9),(3,5,9),(0,2,3),(1,3,8),(4,5,8)] 619574483417259018048004128))))
(.leaf [(0,2,3),(2,4,5),(0,1,4),(4,7,8),(1,7,9),(3,5,9),(1,3,8)] 619876714872162675341680672)))
(.orb 5 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 5 9
(.leaf [(1,3,8),(1,4,9),(0,1,5),(0,2,4),(2,3,5),(4,5,7)] 619876714151586734962401312)
(.br 7 8
(.leaf [(1,3,8),(3,5,9),(0,2,3),(1,4,9),(0,1,5),(2,4,5)] 619574483273143829972148256)
(.leaf [(1,3,8),(3,5,9),(0,2,3),(1,4,9),(0,1,5),(2,4,5),(4,7,8)] 619876714728047487265824800)))
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 7 9
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.leaf [(1,4,7),(2,5,7),(0,2,3),(0,1,5),(1,3,8),(3,5,9)] 618971052660393483975057408)))
(.leaf [(0,2,3),(2,4,5),(0,1,4),(4,7,9),(1,5,7),(1,3,8),(3,5,9)] 619575515570200798562410496))
(.leaf [(0,2,3),(2,4,5),(0,1,4),(4,7,8),(1,5,7),(1,3,8),(3,5,9)] 619877747025104455856087040)))))))
(.orb 5 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8]]
(.orb 5 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 5 9
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,4,5,6,8,9,7]]
(.leaf [(0,1,5),(1,3,7),(1,4,8)] 281612416213024)
(.leaf [(0,1,5),(1,3,7),(1,8,9)] 618970019642690274888671264))
(.leaf [(1,3,7),(1,4,8),(0,1,5),(0,2,3),(2,4,5),(3,5,9)] 619876714583932299189968928))
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8]]
(.leaf [(1,3,7),(3,5,8),(0,2,3),(1,4,8),(0,1,5),(2,4,5)] 619574483417259018048004128)
(.leaf [(0,2,3),(2,4,5),(0,1,4),(4,7,8),(1,3,7),(1,5,8),(3,5,9)] 619876714872162675341680672)))
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,4,5,6,8,9,7]]
(.orb 7 9 [[0,1,2,3,4,5,6,8,7,9]]
(.leaf [(0,2,3),(2,4,5),(0,1,4),(1,3,7),(1,5,8),(3,5,9)] 618971052660393483975057408)
(.leaf [(0,2,3),(2,4,5),(0,1,4),(4,7,9),(1,3,7),(1,5,8),(3,5,9)] 619575515570200798562410496))
(.leaf [(0,2,3),(2,4,5),(0,1,4),(4,7,8),(1,3,7),(5,7,9),(1,5,8)] 619877747025104455856087040)))))
(.orb 5 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,5,8,6,7,9],[0,1,2,3,4,5,9,6,7,8]]
(.orb 5 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8]]
(.orb 5 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 5 9
(.orb 6 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8],[0,1,2,3,4,5,7,8,6,9],[0,1,2,3,4,5,7,9,6,8],[0,1,2,3,4,5,8,9,6,7]]
(.leaf [(1,3,6),(1,4,7),(0,1,5),(0,2,3),(2,4,5)] 619877599451116647414259744)
(.leaf [(0,1,5),(1,3,6),(1,4,7),(1,8,9)] 618970019642830943657615392))
(.leaf [(1,3,6),(1,4,7),(0,1,5),(0,2,3),(2,4,6),(2,5,9)] 619877747601529989394096160))
(.leaf [(1,3,6),(1,4,7),(0,1,5),(0,2,3),(2,4,6),(2,5,8),(3,5,9)] 619877747889760365545807904))
(.leaf [(1,3,6),(2,4,6),(0,1,4),(1,5,7),(2,3,7),(0,2,5),(3,5,8)] 619877748033875553621663776))
(.leaf [(0,1,3),(0,2,4),(1,4,6),(1,5,7),(2,3,7),(2,5,6),(3,5,8)] 619877747025104455856087040))))
(.orb 1 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,5,8,6,7,9],[0,1,2,3,4,5,9,6,7,8],[0,2,1,3,4,5,6,7,8,9],[0,2,1,3,4,5,7,6,8,9],[0,2,1,3,4,5,8,6,7,9],[0,2,1,3,4,5,9,6,7,8]]
(.orb 1 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8]]
(.orb 1 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 1 9
(.deg 1 0)
(.orb 3 9 [[0,1,2,4,3,5,6,7,8,9],[0,1,2,5,3,4,6,7,8,9]]
(.leaf [(0,1,3),(1,4,5)] 35184372137992)
(.br 2 9
(.orb 2 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,5,8,6,7,9],[1,0,9,3,4,5,6,7,8,2],[1,0,9,3,4,5,7,6,8,2],[1,0,9,3,4,5,8,6,7,2]]
(.orb 2 7 [[0,1,2,3,4,5,6,8,7,9]]
(.br 2 8
(.deg 2 0)
(.orb 3 8 [[0,1,2,4,3,5,6,7,8,9],[0,1,2,5,3,4,6,7,8,9]]
(.leaf [(0,2,3),(2,4,5)] 35184422420488)
(.leaf [(0,1,3),(0,2,4),(1,4,5),(3,4,8),(2,5,8),(3,5,9)] 605201068117624887967750)))
(.orb 3 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,8,7,9],[0,1,2,5,3,4,6,7,8,9],[0,1,2,5,3,4,6,8,7,9]]
(.br 3 8
(.leaf [(0,2,3),(2,4,5)] 35184422420488)
(.leaf [(2,3,8),(2,4,5),(0,1,4),(0,3,5),(1,5,9),(3,4,9)] 618970905230696837252907014))
(.leaf [(0,1,3),(0,2,4),(1,4,5),(3,4,7),(2,5,7),(2,3,8),(3,5,9)] 618970905230696974691860486)))
(.orb 3 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,5,8,6,7,9],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,7,6,8,9],[0,1,2,4,3,5,8,6,7,9],[0,1,2,5,3,4,6,7,8,9],[0,1,2,5,3,4,7,6,8,9],[0,1,2,5,3,4,8,6,7,9]]
(.orb 3 7 [[0,1,2,3,4,5,6,8,7,9]]
(.br 3 8
(.leaf [(0,2,3),(2,4,5)] 35184422420488)
(.leaf [(2,3,8),(2,4,5),(0,1,4),(0,3,5),(1,5,9),(3,4,9)] 302674753820587880095754))
(.orb 4 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,8,7,9]]
(.br 4 8
(.leaf [(2,3,7),(3,8,9),(0,2,4),(0,1,3),(3,4,5),(1,4,9)] 619876714080021687790772240)
(.leaf [(2,3,7),(2,4,8),(0,2,5),(3,8,9),(0,1,3),(3,4,5),(1,4,9)] 619876714080303162767482896))
(.leaf [(0,1,3),(0,2,4),(1,4,5),(2,3,7),(2,5,8),(3,5,9),(3,4,8)] 619876714079564308427571206)))
(.leaf [(0,1,3),(0,2,4),(1,4,5),(2,3,6),(2,5,7),(4,6,9),(3,4,7)] 302674753820914305990658)))
(.orb 2 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,5,8,6,7,9],[1,0,9,3,4,5,6,7,8,2],[1,0,9,3,4,5,7,6,8,2],[1,0,9,3,4,5,8,6,7,2]]
(.orb 2 7 [[0,1,2,3,4,5,6,8,7,9]]
(.br 2 8
(.orb 3 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,5,8,6,7,9],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,7,6,8,9],[0,1,2,4,3,5,8,6,7,9],[0,1,2,5,3,4,6,7,8,9],[0,1,2,5,3,4,7,6,8,9],[0,1,2,5,3,4,8,6,7,9]]
(.orb 3 7 [[0,1,2,3,4,5,6,8,7,9]]
(.br 3 8
(.leaf [(0,1,3),(0,2,4),(1,4,5),(3,4,9),(2,3,5)] 302674753820312960245808)
(.orb 4 8 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 8
(.deg 8 3)
(.br 6 8
(.deg 8 3)
(.br 4 6
(.deg 6 8)
(.br 5 6
(.deg 6 4)
(.br 6 7
(.deg 6 4)
(.br 6 9
(.deg 6 4)
(.br 4 7
(.deg 7 6)
(.br 5 7
(.deg 7 4)
(.br 7 8
(.deg 7 4)
(.br 7 9
(.deg 7 4)
(.br 8 9
(.deg 8 3)
(.leaf [(0,1,4),(2,3,4),(4,5,9),(4,6,7)] 148151011476313751570))))))))))))
(.leaf [(3,4,8),(0,1,3),(0,2,5),(2,4,9),(1,4,5),(3,5,9)] 618970168082213464891727920)))
(.orb 4 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,8,7,9]]
(.br 5 7
(.deg 7 3)
(.br 6 7
(.deg 7 3)
(.br 4 6
(.deg 6 7)
(.br 5 6
(.deg 6 4)
(.br 6 8
(.deg 6 4)
(.br 6 9
(.deg 6 4)
(.br 7 8
(.deg 7 3)
(.br 7 9
(.deg 7 3)
(.leaf [(0,1,3),(2,3,4),(3,5,9),(3,7,8)] 302232031365010909298698)))))))))
(.leaf [(3,4,7),(3,5,8),(0,1,3),(2,3,9),(0,2,4),(1,4,5)] 302674753820914247270406)))
(.leaf [(3,4,6),(3,5,7),(4,5,8),(0,1,3),(0,2,4),(1,4,9)] 302674753820914247270406))
(.orb 3 8 [[0,1,2,4,3,5,6,7,8,9],[0,1,2,5,3,4,6,7,8,9]]
(.orb 4 8 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 8
(.deg 8 2)
(.br 6 8
(.deg 8 2)
(.br 7 8
(.deg 8 2)
(.br 8 9
(.deg 8 2)
(.leaf [(0,2,3),(2,4,5),(2,8,9)] 618970019642725322408853512)))))
(.leaf [(0,2,3),(2,4,8),(2,5,9)] 576742227867336712))
(.leaf [(0,1,3),(0,2,4),(1,4,5),(3,4,8),(2,5,8),(2,3,9)] 302674753820914515705862)))
(.orb 3 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,8,7,9],[0,1,2,5,3,4,6,7,8,9],[0,1,2,5,3,4,6,8,7,9]]
(.br 3 8
(.orb 4 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,8,7,9]]
(.br 5 7
(.deg 7 2)
(.br 6 7
(.deg 7 2)
(.br 7 8
(.deg 7 2)
(.br 7 9
(.deg 7 2)
(.leaf [(0,2,3),(2,4,5),(2,7,8)] 302231454938842252967944)))))
(.leaf [(2,4,7),(2,5,8),(0,2,3),(0,1,4),(1,3,5),(3,4,9)] 619876714079564806290980872))
(.orb 4 7 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 7
(.deg 7 2)
(.br 6 7
(.deg 7 2)
(.br 7 8
(.deg 7 2)
(.br 7 9
(.deg 7 2)
(.leaf [(2,3,8),(0,2,4),(0,1,3),(1,4,5),(3,4,9),(2,5,7)] 618970905230556100301422598)))))
(.orb 4 8 [[0,1,2,3,5,4,6,7,8,9]]
(.leaf [(2,3,8),(0,2,4),(2,5,7),(0,1,3),(1,4,5),(3,4,9)] 618970168081932058768711728)
(.leaf [(2,4,7),(0,2,3),(2,5,8),(3,4,8),(0,1,4),(4,5,9),(1,3,5)] 619876714079565081168887816))))
(.leaf [(0,1,3),(0,2,4),(1,4,5),(3,4,7),(2,5,7),(2,3,8),(3,5,9)] 302674753820914649923590)))
(.orb 3 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,5,8,6,7,9],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,7,6,8,9],[0,1,2,4,3,5,8,6,7,9],[0,1,2,5,3,4,6,7,8,9],[0,1,2,5,3,4,7,6,8,9],[0,1,2,5,3,4,8,6,7,9]]
(.orb 3 7 [[0,1,2,3,4,5,6,8,7,9]]
(.br 3 8
(.leaf [(2,6,9),(0,1,3),(0,2,4),(2,3,5),(3,4,9),(1,4,5)] 302674753820313539059722)
(.leaf [(2,6,9),(2,3,8),(2,4,5),(0,1,4),(0,3,5),(1,5,9),(3,4,9)] 618970168082213465093054512))
(.leaf [(2,6,9),(2,3,7),(3,8,9),(0,2,4),(0,1,3),(3,4,5),(1,4,9)] 619877747025104473036423170))
(.leaf [(0,1,3),(0,2,4),(1,4,5),(3,4,6),(4,7,9),(2,5,6),(2,3,7)] 619877747025104473036423170))))))
(.orb 3 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,7,9,8],[0,1,2,5,3,4,6,7,8,9],[0,1,2,5,3,4,6,7,9,8]]
(.br 3 9
(.leaf [(0,1,3),(1,4,5)] 35184372137992)
(.orb 4 8 [[0,1,2,3,5,4,6,7,8,9]]
(.br 4 9
(.leaf [(0,1,4),(1,3,5)] 34359779344)
(.br 5 8
(.br 2 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,3),(1,4,5),(1,8,9)] 618970019642725321822224392)))))
(.leaf [(0,1,3),(1,4,9),(1,5,8)] 288793326105706504)))
(.orb 4 9 [[0,1,2,3,5,4,6,7,8,9]]
(.leaf [(0,1,4),(1,3,9),(1,5,8)] 288230925907828752)
(.leaf [(0,1,3),(1,4,8),(1,5,9)] 576742227280707592))))
(.br 8 9
(.leaf [(0,1,3),(1,4,8),(1,5,9)] 576742227280191496)
(.leaf [(0,1,3),(1,4,5),(1,8,9)] 618970019642725321821708296))))
(.orb 3 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,8,7,9],[0,1,2,4,3,5,6,9,7,8],[0,1,2,5,3,4,6,7,8,9],[0,1,2,5,3,4,6,8,7,9],[0,1,2,5,3,4,6,9,7,8]]
(.orb 3 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 3 9
(.leaf [(0,1,3),(1,4,5)] 35184372137992)
(.orb 4 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,8,7,9]]
(.br 4 8
(.br 4 9
(.leaf [(0,1,4),(1,3,5)] 34359779344)
(.orb 5 7 [[0,1,2,3,4,5,6,8,7,9]]
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,3),(1,4,5),(1,7,8)] 302231454938841666338824)))))
(.br 5 9
(.br 7 8
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.br 2 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,3),(1,4,5),(1,7,9)] 604462909842498960015368)))))))
(.leaf [(0,1,3),(1,4,5),(1,7,8)] 302231454938841666338824))
(.leaf [(1,5,7),(0,1,3),(1,4,9),(3,5,9),(2,3,4),(0,2,5)] 619876714080022220358320152))))
(.br 4 9
(.br 5 7
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,3),(1,4,5),(1,7,8)] 302231454938841666338824)))))
(.orb 5 8 [[0,1,2,4,3,5,6,7,9,8]]
(.br 5 9
(.orb 7 8 [[0,1,2,4,3,5,6,7,9,8],[0,1,2,5,3,4,6,8,9,7]]
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.br 2 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,3),(1,4,5),(1,7,9)] 604462909842498960015368)))))))
(.leaf [(0,1,3),(1,4,5),(1,7,8)] 302231454938841666338824))
(.leaf [(1,5,7),(1,4,8),(0,1,3),(3,5,9),(2,3,4),(0,2,5)] 619876714079740745381609496))
(.leaf [(1,5,7),(1,4,8),(0,1,3),(3,5,9),(2,3,4),(0,2,5)] 619876714079740745381609496)))
(.br 5 7
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,3),(1,4,5),(1,7,8)] 302231454938841666338824)))))
(.br 5 8
(.leaf [(1,5,7),(1,4,8),(0,1,3),(3,4,9),(2,3,5),(0,2,4)] 302821895145915568095238)
(.br 5 9
(.leaf [(1,5,7),(1,4,8),(0,1,3),(3,4,9),(2,3,5),(0,2,4)] 302821823053102831927320)
(.leaf [(1,5,7),(4,5,8),(3,5,9),(0,2,5),(1,4,9),(0,1,3),(2,3,4)] 619876714080303695335030808))))))
(.orb 4 9 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 9
(.leaf [(1,3,9),(0,1,4),(1,5,7),(4,5,8),(2,3,4),(0,2,5)] 302674176796680002256904)
(.br 7 8
(.leaf [(0,1,3),(1,4,7),(1,5,8)] 288371113640640520)
(.leaf [(0,1,3),(1,4,5),(1,7,8)] 302231454938841666338824)))
(.leaf [(1,4,7),(4,5,8),(3,4,9),(0,2,4),(1,5,9),(0,1,3),(2,3,5)] 619876714079564806358089736))))
(.orb 4 7 [[0,1,2,3,5,4,6,7,8,9]]
(.orb 4 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 4 9
(.leaf [(0,1,4),(1,3,5)] 34359779344)
(.br 5 7
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,4),(1,3,5),(1,7,8)] 302231454903691653980176)))))
(.br 5 8
(.leaf [(1,5,7),(1,3,8),(0,1,4),(3,4,9),(2,4,5),(0,2,3)] 302821894864715469291526)
(.br 5 9
(.leaf [(1,5,7),(1,3,8),(0,1,4),(3,4,9),(2,4,5),(0,2,3)] 302821822771902733123608)
(.leaf [(1,5,7),(3,5,8),(4,5,9),(0,2,5),(1,3,9),(0,1,4),(2,3,4)] 619876714080022495236227096)))))
(.br 5 7
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.br 8 9
(.leaf [(1,7,8),(3,4,8),(1,3,9),(0,1,4),(2,4,5),(0,2,3)] 885443750774843375622)
(.orb 2 8 [[0,1,2,3,4,5,6,7,9,8]]
(.leaf [(1,7,8),(1,3,9),(3,4,8),(0,1,4),(2,4,5),(0,2,3)] 618970905086440912024502278)
(.leaf [(1,7,8),(2,7,9),(1,3,9),(4,8,9),(2,3,8),(0,1,4),(0,2,5)] 618970905086440912292937734)))))))
(.orb 5 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 5 9
(.leaf [(1,5,7),(0,1,3),(1,4,8),(3,4,9),(2,3,5),(0,2,4)] 618970905158463286885376032)
(.br 7 8
(.br 2 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(2,5,7),(1,7,9),(0,2,3),(0,1,4),(1,3,5),(3,4,8)] 590440242533152325638))))
(.leaf [(1,7,8),(3,4,8),(0,2,3),(2,4,5),(0,1,5),(1,4,9),(3,5,9)] 618970905734924039188799520)))
(.leaf [(1,5,7),(0,1,3),(1,4,8),(3,5,8),(2,3,4),(0,2,5),(4,5,9)] 619876714080303970212937752))))
(.orb 4 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,7,9,8]]
(.br 4 9
(.orb 5 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 5 9
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 2 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,3),(1,4,5),(1,8,9)] 618970019642725321821790218))))
(.leaf [(1,3,8),(1,7,9),(4,5,7),(0,1,4),(2,3,4),(0,2,5)] 618970167216677980427395120))
(.leaf [(1,3,8),(1,5,9),(0,1,4),(4,5,7),(2,3,4),(0,2,5)] 618970167793138732730818608))
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8]]
(.leaf [(1,4,7),(0,1,3),(1,5,8),(3,5,9),(2,3,4),(0,2,5)] 619574482624696625477484568)
(.leaf [(1,3,8),(3,5,9),(1,7,9),(4,5,7),(0,1,4),(0,2,5),(2,3,4)] 619876714079600282771161112)))
(.br 5 8
(.br 5 9
(.leaf [(1,3,8),(1,4,9),(0,1,5),(4,5,7),(2,3,5),(0,2,4)] 618970167217240930380816432)
(.br 7 8
(.br 2 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(2,3,8),(1,8,9),(0,2,4),(0,1,3),(1,4,5),(3,4,9)] 590440101795663970310))))
(.leaf [(1,7,8),(4,5,7),(0,2,4),(2,3,5),(0,1,3),(1,5,9),(3,4,9)] 618970167793701682684239920)))
(.br 5 9
(.orb 7 8 [[0,1,2,3,5,4,6,7,9,8],[0,1,2,4,5,3,6,8,9,7]]
(.leaf [(1,4,7),(1,3,9),(0,1,5),(3,5,8),(2,4,5),(0,2,3)] 590368008982927802392)
(.leaf [(0,1,3),(0,2,4),(2,3,5),(3,4,9),(1,4,5),(5,7,8),(1,7,9)] 618970167505471306532528176))
(.leaf [(1,5,7),(3,5,8),(4,5,9),(0,2,5),(1,3,9),(0,1,4),(2,3,4)] 619876714080163232724582424))))
(.leaf [(1,4,7),(0,1,3),(1,5,8),(3,4,8),(2,3,5),(0,2,4),(4,5,9)] 619876714079565081235996680))))
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,4,5,6,8,9,7]]
(.leaf [(0,1,3),(0,2,4),(2,3,5),(3,4,7),(1,5,7),(1,4,8),(4,5,9)] 619575515570200815742279680)
(.leaf [(0,1,3),(0,2,4),(2,3,5),(3,4,7),(3,8,9),(1,4,8),(4,5,9),(1,5,7)] 619877747025104473035956224))))
(.orb 3 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,5,8,6,7,9],[0,1,2,3,4,5,9,6,7,8],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,7,6,8,9],[0,1,2,4,3,5,8,6,7,9],[0,1,2,4,3,5,9,6,7,8],[0,1,2,5,3,4,6,7,8,9],[0,1,2,5,3,4,7,6,8,9],[0,1,2,5,3,4,8,6,7,9],[0,1,2,5,3,4,9,6,7,8]]
(.orb 3 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8]]
(.orb 3 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 3 9
(.leaf [(0,1,3),(1,4,5)] 35184372137992)
(.orb 4 9 [[0,1,2,3,5,4,6,7,8,9]]
(.leaf [(0,3,4),(1,3,5),(2,3,9)] 34905038864)
(.orb 4 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,5,8,6,7,9],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,7,6,8,9],[0,1,2,3,5,4,8,6,7,9]]
(.orb 4 7 [[0,1,2,3,4,5,6,8,7,9]]
(.br 4 8
(.orb 5 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,5,8,6,7,9]]
(.br 6 7
(.deg 6 1)
(.br 6 8
(.deg 6 1)
(.br 6 9
(.deg 6 1)
(.leaf [(1,6,7),(2,6,8),(0,1,3),(0,2,4),(1,4,5),(3,4,9)] 302674753222196377190424))))
(.leaf [(1,5,6),(2,5,7),(0,1,3),(0,2,4),(1,4,9),(2,3,9)] 302674753222196377190424))
(.leaf [(1,4,8),(0,1,3),(1,5,9),(0,2,4),(2,3,5),(3,4,9)] 302674753503671353901080))
(.leaf [(1,4,7),(2,4,8),(0,1,3),(0,2,5),(1,5,9),(2,3,9),(3,4,5)] 619877747025104971243765768))
(.leaf [(1,4,6),(1,5,7),(0,1,3),(2,5,6),(0,2,4),(2,3,9),(3,4,5)] 619877747025104971243765768))))
(.orb 4 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,7,9,8]]
(.br 4 9
(.orb 5 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 5 9
(.br 8 9
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 6 9
(.deg 9 1)
(.br 7 9
(.deg 9 1)
(.leaf [(0,1,3),(1,4,5),(1,6,8),(1,7,9)] 604758057747678312472586)))))
(.leaf [(0,1,3),(3,4,5),(3,8,9)] 618970019642725321830047792))
(.leaf [(1,3,8),(1,5,9),(0,1,4),(2,3,9),(0,2,5),(3,4,5)] 618970167793138664011407408))
(.br 8 9
(.leaf [(0,3,4),(1,3,5),(2,3,8)] 34636603408)
(.leaf [(0,3,4),(1,3,5),(3,8,9)] 618970019642690171817730064)))
(.br 5 8
(.leaf [(1,3,8),(1,4,9),(0,1,5),(2,3,9),(0,2,4),(3,4,5)] 605200779605997416398856)
(.leaf [(1,3,8),(1,4,9),(0,1,5),(2,5,8),(2,3,9),(0,2,4),(3,4,5)] 605201067836373568110600)))
(.leaf [(0,1,3),(0,2,4),(1,4,8),(1,5,9),(2,3,9),(2,5,8),(3,4,5)] 619877747025105246121672712)))
(.orb 4 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,8,7,9],[0,1,2,3,5,4,6,9,7,8]]
(.orb 4 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 4 9
(.orb 5 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8]]
(.orb 5 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 5 9
(.leaf [(1,3,7),(2,3,8),(0,1,4),(0,2,5),(3,4,5)] 619876714007436293778251824)
(.leaf [(1,3,7),(1,5,9),(0,1,4),(2,3,8),(0,2,5),(3,4,5)] 619876714583897046081675312))
(.leaf [(1,3,7),(1,5,8),(0,1,4),(2,3,8),(0,2,5),(3,4,5)] 619876714872127422233387056))
(.leaf [(1,3,7),(1,5,8),(0,1,4),(2,5,7),(0,2,3),(3,4,5)] 619876714079458737837416464))
(.orb 5 7 [[0,1,2,3,4,5,6,8,7,9]]
(.br 5 8
(.leaf [(1,3,7),(1,4,9),(0,1,5),(2,3,8),(0,2,4),(3,4,5)] 619876714584459996035096624)
(.leaf [(1,3,7),(1,5,8),(0,1,4),(2,3,8),(0,2,5),(2,4,9),(3,4,5)] 619876714872690372186808368))
(.leaf [(1,3,7),(1,5,8),(0,1,4),(2,5,7),(0,2,3),(2,4,9),(3,4,5)] 619876714080021687790837776)))
(.br 5 7
(.orb 5 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 5 9
(.leaf [(1,3,7),(1,4,8),(0,1,5),(2,3,8),(0,2,4),(3,4,5)] 619876714008280718708383792)
(.leaf [(1,3,7),(1,4,8),(0,1,5),(2,3,8),(0,2,4),(2,5,9),(3,4,5)] 619876714584741471011807280))
(.leaf [(1,3,7),(0,1,4),(1,5,8),(0,2,3),(2,4,8),(2,5,9),(3,4,5)] 618970905086441684698578952))
(.leaf [(1,3,7),(1,4,8),(0,1,5),(2,5,7),(2,3,8),(0,2,4),(3,4,5)] 619876714080303162767548432)))
(.leaf [(0,1,3),(0,2,4),(1,4,7),(1,5,8),(2,3,8),(2,5,9),(3,5,7),(3,4,9)] 619877747025105383560626184)))
(.leaf [(0,1,3),(0,2,4),(1,4,6),(1,5,7),(2,3,7),(2,5,6),(3,4,8),(3,5,9)] 619877747025104473035956224)))))
(.orb 1 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,5,8,6,7,9],[0,1,2,3,4,5,9,6,7,8],[0,2,1,3,4,5,6,7,8,9],[0,2,1,3,4,5,7,6,8,9],[0,2,1,3,4,5,8,6,7,9],[0,2,1,3,4,5,9,6,7,8],[0,3,1,2,4,5,6,7,8,9],[0,3,1,2,4,5,7,6,8,9],[0,3,1,2,4,5,8,6,7,9],[0,3,1,2,4,5,9,6,7,8],[0,4,1,2,3,5,6,7,8,9],[0,4,1,2,3,5,7,6,8,9],[0,4,1,2,3,5,8,6,7,9],[0,4,1,2,3,5,9,6,7,8],[0,5,1,2,3,4,6,7,8,9],[0,5,1,2,3,4,7,6,8,9],[0,5,1,2,3,4,8,6,7,9],[0,5,1,2,3,4,9,6,7,8]]
(.orb 1 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8]]
(.orb 1 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 1 9
(.orb 2 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,5,8,6,7,9],[0,1,2,3,4,5,9,6,7,8],[0,1,3,2,4,5,6,7,8,9],[0,1,3,2,4,5,7,6,8,9],[0,1,3,2,4,5,8,6,7,9],[0,1,3,2,4,5,9,6,7,8],[0,1,4,2,3,5,6,7,8,9],[0,1,4,2,3,5,7,6,8,9],[0,1,4,2,3,5,8,6,7,9],[0,1,4,2,3,5,9,6,7,8],[0,1,5,2,3,4,6,7,8,9],[0,1,5,2,3,4,7,6,8,9],[0,1,5,2,3,4,8,6,7,9],[0,1,5,2,3,4,9,6,7,8]]
(.orb 2 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8]]
(.orb 2 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 2 9
(.orb 3 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,5,8,6,7,9],[0,1,2,3,4,5,9,6,7,8],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,7,6,8,9],[0,1,2,4,3,5,8,6,7,9],[0,1,2,4,3,5,9,6,7,8],[0,1,2,5,3,4,6,7,8,9],[0,1,2,5,3,4,7,6,8,9],[0,1,2,5,3,4,8,6,7,9],[0,1,2,5,3,4,9,6,7,8]]
(.orb 3 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8]]
(.orb 3 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 3 9
(.orb 4 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,5,8,6,7,9],[0,1,2,3,4,5,9,6,7,8],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,7,6,8,9],[0,1,2,3,5,4,8,6,7,9],[0,1,2,3,5,4,9,6,7,8]]
(.br 5 6
(.br 6 7
(.br 6 8
(.br 6 9
(.br 4 7
(.br 5 7
(.br 7 8
(.br 7 9
(.br 4 8
(.br 5 8
(.br 8 9
(.br 4 9
(.br 5 9
(.leaf [(0,1,2),(0,3,4),(1,3,5)] 35235911700486)
(.deg 9 5))
(.deg 9 4))
(.deg 8 9))
(.deg 8 5))
(.deg 8 4))
(.deg 7 9))
(.deg 7 8))
(.deg 7 5))
(.deg 7 4))
(.deg 6 9))
(.deg 6 8))
(.deg 6 7))
(.deg 6 5))
(.br 6 7
(.deg 6 4)
(.br 6 8
(.deg 6 4)
(.br 6 9
(.deg 6 4)
(.br 7 8
(.deg 7 4)
(.br 7 9
(.deg 7 4)
(.br 8 9
(.deg 8 4)
(.leaf [(0,1,2),(0,3,4),(1,3,5),(2,4,5),(4,6,7),(4,8,9)] 619876714079564256493187120))))))))
(.orb 4 9 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 9
(.deg 9 3)
(.br 6 9
(.deg 9 3)
(.br 4 6
(.deg 6 9)
(.br 5 6
(.deg 6 4)
(.br 6 7
(.deg 6 4)
(.br 6 8
(.deg 6 4)
(.br 4 7
(.deg 7 6)
(.br 5 7
(.deg 7 4)
(.br 7 8
(.deg 7 4)
(.br 7 9
(.deg 7 4)
(.br 4 8
(.deg 8 6)
(.br 5 8
(.deg 8 4)
(.br 8 9
(.deg 8 4)
(.leaf [(0,1,3),(2,3,4),(3,5,9)] 576460803868196866))))))))))))))
(.leaf [(0,1,3),(2,3,4),(3,5,9)] 576460803868196866)))
(.orb 4 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,7,9,8]]
(.br 5 8
(.deg 8 3)
(.br 6 8
(.deg 8 3)
(.br 4 6
(.deg 6 8)
(.br 5 6
(.deg 6 4)
(.br 6 7
(.deg 6 4)
(.br 6 9
(.deg 6 4)
(.br 4 7
(.deg 7 6)
(.br 5 7
(.deg 7 4)
(.br 7 8
(.deg 7 4)
(.br 7 9
(.deg 7 4)
(.br 8 9
(.deg 8 3)
(.leaf [(0,1,3),(2,3,4),(3,8,9)] 618970019642690189014335490))))))))))))
(.br 8 9
(.br 6 8
(.deg 8 3)
(.br 4 6
(.deg 6 8)
(.br 5 6
(.deg 6 4)
(.br 6 7
(.deg 6 4)
(.br 6 9
(.deg 6 4)
(.br 4 7
(.deg 7 6)
(.br 5 7
(.deg 7 4)
(.br 7 8
(.deg 7 4)
(.br 7 9
(.deg 7 4)
(.leaf [(0,1,3),(2,3,4),(3,5,8)] 288230427716485122))))))))))
(.leaf [(0,1,3),(2,3,4),(3,8,9)] 618970019642690189014335490))))
(.orb 4 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,8,7,9],[0,1,2,3,5,4,6,9,7,8]]
(.br 5 7
(.deg 7 3)
(.br 6 7
(.deg 7 3)
(.br 4 6
(.deg 6 7)
(.br 5 6
(.deg 6 4)
(.br 6 8
(.deg 6 4)
(.br 6 9
(.deg 6 4)
(.br 7 8
(.deg 7 3)
(.br 7 9
(.deg 7 3)
(.leaf [(3,7,8),(4,5,6),(6,7,9),(0,1,4),(2,3,4),(0,2,5)] 619876714079564308024397830)))))))))
(.leaf [(3,4,7),(3,5,8),(4,5,9),(0,1,3),(0,2,4),(1,2,5)] 619876714079564308024397830)))
(.leaf [(3,4,6),(3,5,7),(4,5,8),(0,1,3),(0,2,4),(1,2,5)] 619877747025104472977182726))
(.orb 3 9 [[0,1,2,4,3,5,6,7,8,9],[0,1,2,5,3,4,6,7,8,9]]
(.orb 4 9 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 9
(.deg 9 2)
(.br 6 9
(.deg 9 2)
(.br 7 9
(.deg 9 2)
(.br 8 9
(.deg 9 2)
(.leaf [(0,1,2),(2,3,4),(2,5,9)] 576460769542012930)))))
(.leaf [(0,1,2),(2,3,4),(2,5,9)] 576460769542012930))
(.leaf [(0,1,2),(2,3,4),(2,5,9)] 576460769542012930)))
(.orb 3 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,7,9,8],[0,1,2,5,3,4,6,7,8,9],[0,1,2,5,3,4,6,7,9,8]]
(.br 3 9
(.orb 4 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,7,9,8]]
(.br 5 8
(.deg 8 2)
(.br 6 8
(.deg 8 2)
(.br 7 8
(.deg 8 2)
(.br 8 9
(.deg 8 2)
(.leaf [(0,1,2),(2,3,4),(2,8,9)] 618970019642690154688151554)))))
(.br 8 9
(.br 6 8
(.deg 8 2)
(.br 7 8
(.deg 8 2)
(.br 6 9
(.deg 9 2)
(.br 7 9
(.deg 9 2)
(.leaf [(0,1,2),(2,3,4),(2,5,8)] 288230393390301186)))))
(.leaf [(0,1,2),(2,3,4),(2,8,9)] 618970019642690154688151554)))
(.orb 4 8 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 8
(.deg 8 2)
(.br 6 8
(.deg 8 2)
(.br 7 8
(.deg 8 2)
(.br 8 9
(.deg 8 2)
(.leaf [(0,1,2),(2,3,4),(2,8,9)] 618970019642690154688151554)))))
(.leaf [(2,3,9),(4,5,8),(0,2,4),(1,2,5),(0,3,5),(1,3,4)] 605201068117350546411526)))
(.br 8 9
(.leaf [(0,1,2),(2,3,4),(2,5,8)] 288230393390301186)
(.leaf [(0,1,2),(2,3,4),(2,8,9)] 618970019642690154688151554))))
(.orb 3 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,8,7,9],[0,1,2,4,3,5,6,9,7,8],[0,1,2,5,3,4,6,7,8,9],[0,1,2,5,3,4,6,8,7,9],[0,1,2,5,3,4,6,9,7,8]]
(.orb 3 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 3 9
(.orb 4 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,8,7,9],[0,1,2,3,5,4,6,9,7,8]]
(.br 5 7
(.deg 7 2)
(.br 6 7
(.deg 7 2)
(.br 7 8
(.deg 7 2)
(.br 7 9
(.deg 7 2)
(.orb 5 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 4 8
(.deg 8 2)
(.br 6 8
(.deg 8 2)
(.br 8 9
(.deg 8 2)
(.leaf [(0,1,2),(2,3,4),(2,5,7),(2,8,9)] 618970019786805342898225154))))
(.leaf [(0,1,2),(2,3,4),(2,5,8),(2,7,9)] 604463198037708246089730))))))
(.leaf [(2,4,7),(2,5,8),(4,5,9),(0,1,2),(0,3,4),(1,3,5)] 619876714079564256535126026))
(.orb 4 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,8,7,9]]
(.br 5 7
(.deg 7 2)
(.br 6 7
(.deg 7 2)
(.br 7 8
(.deg 7 2)
(.br 7 9
(.deg 7 2)
(.leaf [(0,1,2),(2,3,9),(2,4,5),(2,7,8)] 302231454939392017170434)))))
(.leaf [(2,3,9),(2,4,7),(2,5,8),(0,1,2),(0,3,4),(1,3,5)] 619876714079564806290939914)))
(.orb 4 7 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 7
(.deg 7 2)
(.br 6 7
(.deg 7 2)
(.br 7 8
(.deg 7 2)
(.br 7 9
(.deg 7 2)
(.leaf [(0,1,2),(2,3,8),(2,4,5),(2,7,9)] 604462909842774164504578)))))
(.orb 4 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,7,9,8]]
(.br 4 9
(.leaf [(2,3,8),(4,5,7),(0,2,4),(1,2,5),(0,3,5),(1,3,4)] 619876714079599543978049554)
(.br 5 8
(.br 6 8
(.deg 8 2)
(.br 7 8
(.deg 8 2)
(.br 8 9
(.deg 8 2)
(.leaf [(0,1,2),(2,3,4),(2,5,7),(2,8,9)] 618970019786805342898225154))))
(.br 5 9
(.leaf [(2,4,7),(2,3,9),(2,5,8),(0,1,2),(0,3,4),(1,3,5)] 618970167505471306465329164)
(.leaf [(2,4,7),(2,3,8),(2,5,9),(0,1,2),(3,4,9),(0,3,5),(1,4,5)] 619877747025104473035898882))))
(.leaf [(2,4,7),(2,3,8),(2,5,9),(0,1,2),(3,4,9),(0,3,5),(1,4,5)] 619877747025104473035898882))))
(.leaf [(2,3,7),(4,5,7),(2,4,8),(2,5,9),(0,1,2),(0,3,4),(1,3,5)] 619877747025104473035898882)))
(.leaf [(2,3,6),(4,5,6),(2,4,7),(2,5,8),(0,1,2),(0,3,4),(1,3,5)] 619877747025104473035898882))
(.orb 2 9 [[0,1,3,2,4,5,6,7,8,9],[0,1,4,2,3,5,6,7,8,9],[0,1,5,2,3,4,6,7,8,9]]
(.orb 3 9 [[0,1,2,4,3,5,6,7,8,9],[0,1,2,5,3,4,6,7,8,9]]
(.orb 4 9 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 9
(.deg 9 1)
(.br 6 9
(.deg 9 1)
(.br 7 9
(.deg 9 1)
(.br 8 9
(.deg 9 1)
(.leaf [(0,1,2),(1,3,4),(1,5,9)] 576460769483329542)))))
(.leaf [(0,1,2),(1,3,4),(1,5,9)] 576460769483350020))
(.leaf [(0,1,2),(1,3,4),(1,5,9)] 576460769483350020))
(.orb 2 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,5,8,6,7,9],[0,1,3,2,4,5,6,7,8,9],[0,1,3,2,4,5,7,6,8,9],[0,1,3,2,4,5,8,6,7,9],[0,1,4,2,3,5,6,7,8,9],[0,1,4,2,3,5,7,6,8,9],[0,1,4,2,3,5,8,6,7,9],[0,1,5,2,3,4,6,7,8,9],[0,1,5,2,3,4,7,6,8,9],[0,1,5,2,3,4,8,6,7,9]]
(.orb 2 7 [[0,1,2,3,4,5,6,8,7,9]]
(.br 2 8
(.leaf [(0,1,2),(0,3,4),(1,3,5),(1,4,9),(2,3,9),(2,4,5)] 302674753820914247274502)
(.orb 3 8 [[0,1,2,4,3,5,6,7,8,9],[0,1,2,5,3,4,6,7,8,9]]
(.orb 4 8 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 8
(.deg 8 2)
(.br 6 8
(.deg 8 2)
(.br 7 8
(.deg 8 2)
(.br 8 9
(.deg 8 2)
(.leaf [(2,5,8),(0,1,2),(0,3,4),(2,3,9),(1,3,5),(1,4,9)] 618970168081932591202045958)))))
(.br 8 9
(.br 6 8
(.deg 8 2)
(.br 7 8
(.deg 8 2)
(.leaf [(2,4,8),(0,1,2),(0,3,4),(1,3,5),(1,4,9),(2,3,9)] 148439523928729194502)))
(.leaf [(2,4,8),(5,8,9),(1,2,9),(3,4,9),(0,2,3),(1,3,5),(0,1,4)] 618970168082214066178756614)))
(.leaf [(2,3,8),(4,5,8),(0,1,2),(0,3,4),(1,4,9),(1,3,5),(2,5,9)] 302674753820914515709958)))
(.orb 3 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,8,7,9],[0,1,2,5,3,4,6,7,8,9],[0,1,2,5,3,4,6,8,7,9]]
(.br 3 8
(.orb 4 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,8,7,9]]
(.br 5 7
(.deg 7 2)
(.br 6 7
(.deg 7 2)
(.br 7 8
(.deg 7 2)
(.br 7 9
(.deg 7 2)
(.leaf [(0,1,2),(2,3,4),(2,5,9),(2,7,8)] 302232031364427372560386)))))
(.leaf [(2,4,7),(2,5,8),(0,1,2),(2,3,9),(0,3,4),(1,3,5),(1,4,9)] 619876714079564806291464202))
(.orb 4 7 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 7
(.deg 7 2)
(.br 6 7
(.deg 7 2)
(.br 7 8
(.deg 7 2)
(.br 7 9
(.deg 7 2)
(.leaf [(0,1,2),(2,3,4),(2,5,9),(2,7,8)] 302232031364427372560386)))))
(.leaf [(2,3,8),(2,4,7),(0,1,2),(2,5,9),(0,3,4),(1,3,5),(1,4,9)] 619877747025104473036423170)))
(.leaf [(2,3,7),(4,5,7),(2,4,8),(3,5,8),(0,1,2),(0,3,4),(1,3,9)] 619877747025104473036423170)))
(.leaf [(2,3,6),(4,5,6),(2,4,7),(2,5,8),(0,1,2),(0,3,4),(1,4,9)] 619877747025104473036423170))))
(.orb 2 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,3,2,4,5,6,7,8,9],[0,1,3,2,4,5,6,7,9,8],[0,1,4,2,3,5,6,7,8,9],[0,1,4,2,3,5,6,7,9,8],[0,1,5,2,3,4,6,7,8,9],[0,1,5,2,3,4,6,7,9,8]]
(.br 2 9
(.orb 3 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,7,9,8],[0,1,2,5,3,4,6,7,8,9],[0,1,2,5,3,4,6,7,9,8]]
(.br 3 9
(.orb 4 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,7,9,8]]
(.br 5 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,2),(1,3,4),(1,8,9)] 618970019642690154629488644)))))
(.br 8 9
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 6 9
(.deg 9 1)
(.br 7 9
(.deg 9 1)
(.leaf [(0,1,2),(1,3,4),(1,5,8)] 288230393331638276)))))
(.leaf [(0,1,2),(1,3,4),(1,8,9)] 618970019642690154629488644)))
(.orb 4 8 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,2),(1,3,4),(1,8,9)] 618970019642690154629488644)))))
(.orb 4 9 [[0,1,2,3,5,4,6,7,8,9]]
(.leaf [(1,3,9),(4,5,8),(0,1,4),(1,2,5),(0,3,5),(2,3,4)] 618970167433097551177351202)
(.br 8 9
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.leaf [(0,1,2),(1,3,4),(1,5,8)] 288230393331638276)))
(.leaf [(0,1,2),(1,3,4),(1,8,9)] 618970019642690154629488644)))))
(.br 8 9
(.leaf [(0,1,2),(1,3,4),(1,5,8)] 288230393331638276)
(.leaf [(0,1,2),(1,3,4),(1,8,9)] 618970019642690154629488644)))
(.orb 3 8 [[0,1,2,4,3,5,6,7,8,9],[0,1,2,5,3,4,6,7,8,9]]
(.br 3 9
(.orb 4 8 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,3),(1,2,4),(1,8,9)] 618970019642690137466392584)))))
(.orb 4 9 [[0,1,2,3,5,4,6,7,8,9]]
(.leaf [(1,2,9),(4,5,8),(0,1,4),(1,3,5),(0,2,5),(2,3,4)] 618970167433097001958408226)
(.br 8 9
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.leaf [(0,1,3),(1,2,4),(1,5,8)] 288230376168542216)))
(.leaf [(0,1,3),(1,2,4),(1,8,9)] 618970019642690137466392584))))
(.orb 4 8 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(1,5,8),(2,3,9),(0,1,2),(1,3,4),(0,3,5),(2,4,5)] 605201067835875092070402)))))
(.orb 4 9 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 9
(.br 8 9
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 6 9
(.deg 9 1)
(.br 7 9
(.deg 9 1)
(.leaf [(1,4,8),(2,3,9),(0,1,2),(1,3,5),(0,3,4),(2,4,5)] 147862500227067936770)))))
(.leaf [(1,8,9),(2,3,9),(4,5,8),(0,2,4),(1,2,5),(0,3,5),(1,3,4)] 618970167505190364517498882))
(.br 8 9
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.leaf [(1,4,8),(0,1,2),(0,3,4),(2,4,5),(2,3,9),(1,3,5)] 147790407414264660002)))
(.leaf [(1,4,8),(5,8,9),(2,3,9),(0,1,2),(1,3,5),(0,3,4),(2,4,5)] 618970167433097551714222114)))
(.br 8 9
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.orb 4 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,7,6,8,9]]
(.leaf [(1,4,8),(0,1,2),(0,3,4),(1,3,5),(2,3,9),(2,4,5)] 148438785040314286098)
(.leaf [(1,4,8),(4,5,6),(5,7,8),(0,2,4),(3,4,9),(0,1,3),(2,3,5)] 148438855409058463762))))
(.leaf [(1,4,8),(5,8,9),(1,2,9),(3,4,9),(0,1,3),(2,3,5),(0,2,4)] 605201068117350068781058)))))
(.orb 3 9 [[0,1,2,4,3,5,6,7,8,9],[0,1,2,5,3,4,6,7,8,9]]
(.orb 4 9 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 9
(.br 6 9
(.deg 9 1)
(.br 7 9
(.deg 9 1)
(.br 8 9
(.deg 9 1)
(.leaf [(1,2,9),(0,1,3),(0,2,4),(2,3,5),(3,4,8),(1,4,5)] 302674176796662830465026))))
(.br 8 9
(.br 6 9
(.deg 9 1)
(.br 7 9
(.deg 9 1)
(.leaf [(1,2,9),(0,1,3),(0,2,4),(2,3,5),(3,4,8),(1,4,5)] 147790407139386753058)))
(.leaf [(1,2,9),(5,8,9),(3,4,8),(0,1,3),(1,4,5),(0,2,4),(2,3,5)] 618970167433097276836315170)))
(.leaf [(1,3,8),(4,5,8),(0,3,4),(2,3,5),(0,1,2),(1,5,9),(2,4,9)] 618970168081545271630118930))
(.leaf [(1,3,8),(4,5,8),(0,1,2),(0,3,4),(1,5,9),(2,4,9),(2,3,5)] 605201068117624946688002))))
(.br 8 9
(.leaf [(0,1,2),(0,3,4),(1,3,5),(1,4,8),(2,3,9),(2,5,8),(4,5,9)] 907727382414335587123202)
(.orb 2 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,3,2,4,5,6,7,8,9],[0,1,3,2,4,5,7,6,8,9],[0,1,4,2,3,5,6,7,8,9],[0,1,4,2,3,5,7,6,8,9],[0,1,5,2,3,4,6,7,8,9],[0,1,5,2,3,4,7,6,8,9]]
(.br 2 7
(.leaf [(0,1,2),(0,3,4),(1,3,5),(1,4,8),(2,3,8),(5,8,9),(2,4,5)] 618970168082214341056663558)
(.orb 3 7 [[0,1,2,4,3,5,6,7,8,9],[0,1,2,5,3,4,6,7,8,9]]
(.leaf [(0,1,2),(0,3,4),(1,3,5),(1,4,8),(2,3,8),(5,8,9),(2,4,5)] 619876714079565081168891912)
(.leaf [(2,3,7),(4,5,7),(0,1,2),(0,3,4),(1,4,8),(2,4,9),(2,5,8),(3,8,9)] 619877747025104473036685314)))
(.leaf [(2,3,6),(4,5,6),(2,4,7),(3,5,7),(0,1,2),(0,3,4),(1,3,8),(1,4,9)] 619877747025104473036685314)))))
(.orb 2 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8],[0,1,3,2,4,5,6,7,8,9],[0,1,3,2,4,5,6,8,7,9],[0,1,3,2,4,5,6,9,7,8],[0,1,4,2,3,5,6,7,8,9],[0,1,4,2,3,5,6,8,7,9],[0,1,4,2,3,5,6,9,7,8],[0,1,5,2,3,4,6,7,8,9],[0,1,5,2,3,4,6,8,7,9],[0,1,5,2,3,4,6,9,7,8]]
(.orb 2 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 2 9
(.orb 3 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,8,7,9],[0,1,2,4,3,5,6,9,7,8],[0,1,2,5,3,4,6,7,8,9],[0,1,2,5,3,4,6,8,7,9],[0,1,2,5,3,4,6,9,7,8]]
(.orb 3 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 3 9
(.orb 4 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,8,7,9],[0,1,2,3,5,4,6,9,7,8]]
(.br 5 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.orb 5 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 4 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,2),(1,3,4),(1,5,7),(1,8,9)] 618970019786805342705475588))))
(.leaf [(0,1,2),(1,3,4),(1,5,8),(1,7,9)] 604463198037707919253508))))))
(.leaf [(1,4,7),(1,5,8),(4,5,9),(0,1,2),(0,3,4),(2,3,5)] 619876714079564256493223948))
(.orb 4 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,8,7,9]]
(.br 5 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,2),(1,3,9),(1,4,5),(1,7,8)] 302231454939391422160900)))))
(.leaf [(1,3,9),(1,4,7),(1,5,8),(0,1,2),(0,3,4),(2,3,5)] 619876714079564806249037836)))
(.orb 4 7 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,2),(1,3,8),(1,4,5),(1,7,9)] 604462909842773837668356)))))
(.orb 4 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,7,9,8]]
(.br 4 9
(.leaf [(1,3,8),(4,5,7),(0,1,4),(1,2,5),(0,3,5),(2,3,4)] 619876714079599543952908308)
(.br 5 8
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,2),(1,3,4),(1,5,7),(1,8,9)] 618970019786805342705475588))))
(.br 5 9
(.leaf [(1,4,7),(1,3,9),(1,5,8),(0,1,2),(0,3,4),(2,3,5)] 618970167505471306373144586)
(.leaf [(1,4,7),(1,3,8),(1,5,9),(0,1,2),(3,4,9),(0,3,5),(2,4,5)] 619876714080162493906329620))))
(.leaf [(1,4,7),(1,3,8),(1,5,9),(0,1,2),(3,4,9),(0,3,5),(2,4,5)] 619876714079565081126944780))))
(.leaf [(1,3,7),(4,5,7),(1,4,8),(1,5,9),(0,1,2),(0,3,4),(2,3,5)] 619876714079564376743927812))
(.orb 3 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,8,7,9],[0,1,2,5,3,4,6,7,8,9],[0,1,2,5,3,4,6,8,7,9]]
(.br 3 8
(.br 3 9
(.orb 4 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,8,7,9]]
(.br 5 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,3),(1,2,9),(1,4,5),(1,7,8)] 302231454938842203213832)))))
(.leaf [(1,2,9),(1,4,7),(1,5,8),(0,1,3),(0,2,4),(2,3,5)] 619876714079564257030094860))
(.orb 4 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,8,7,9]]
(.br 5 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,2),(1,3,9),(1,4,5),(1,7,8)] 302231454939391422160900)))))
(.orb 4 9 [[0,1,2,3,5,4,6,7,8,9]]
(.leaf [(1,4,7),(1,5,8),(0,1,2),(1,3,9),(0,3,4),(2,3,5)] 302822399337915465908236)
(.leaf [(1,4,7),(1,5,8),(0,1,2),(1,3,9),(0,3,4),(2,3,5),(2,4,9)] 619876714079564806785908748))))
(.br 3 9
(.orb 4 7 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.orb 5 8 [[0,1,3,2,4,5,6,7,9,8]]
(.leaf [(1,2,9),(1,3,8),(1,5,7),(0,1,4),(0,2,3),(2,4,5)] 604758130333055673729058)
(.leaf [(0,1,2),(1,3,4),(1,5,9),(1,7,8)] 302232031364426777550852))))))
(.orb 4 8 [[0,1,3,2,4,5,6,7,9,8],[0,1,2,3,5,4,6,7,8,9],[0,1,3,2,5,4,6,7,9,8]]
(.br 4 9
(.orb 5 8 [[0,1,3,2,4,5,6,7,9,8]]
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,4),(1,2,3),(1,5,7),(1,8,9)] 618970019786805325533982736))))
(.orb 7 8 [[0,1,3,2,4,5,6,7,9,8],[0,1,4,2,3,5,6,8,9,7]]
(.br 6 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.br 6 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,2),(1,3,4),(1,5,7),(1,8,9)] 618970019786805342705868804)))))
(.leaf [(0,1,2),(1,3,4),(1,5,9),(1,7,8)] 302232031364426777550852)))
(.br 5 8
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,2),(1,3,5),(1,4,9),(1,7,8)] 302231455466641607417860))))
(.br 5 9
(.leaf [(1,4,7),(1,2,9),(0,1,3),(1,5,8),(0,2,4),(2,3,5)] 604758201898085699043346)
(.leaf [(1,4,7),(1,3,8),(0,1,2),(1,5,9),(2,4,9),(2,3,5),(0,3,4)] 619876714079564531908001804))))
(.leaf [(1,4,7),(1,3,8),(4,5,8),(2,4,9),(0,3,4),(1,5,9),(0,1,2)] 619876714079564531908001804)))
(.orb 4 7 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,2),(1,3,9),(1,4,5),(1,7,8)] 302231454939391422160900)))))
(.orb 4 8 [[0,1,2,3,5,4,6,7,8,9]]
(.br 4 9
(.br 5 8
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,2),(1,3,9),(1,4,5),(1,7,8)] 302231454939391422160900))))
(.br 5 9
(.leaf [(1,4,7),(1,3,8),(1,2,9),(0,1,5),(0,2,3),(2,4,5)] 618970167504908356956594186)
(.leaf [(1,4,7),(1,3,8),(0,1,2),(1,5,9),(2,3,9),(2,4,5),(0,3,4)] 619876714079599544489779220)))
(.leaf [(1,3,8),(1,4,7),(1,2,9),(0,1,5),(3,4,9),(0,2,3),(2,4,5)] 302822399373391912534050))
(.leaf [(1,4,7),(1,3,8),(1,2,9),(0,1,5),(4,5,8),(2,3,5),(0,2,4)] 619876714079565081663815692)))))
(.leaf [(1,2,9),(0,1,3),(0,2,4),(2,3,5),(3,4,7),(1,5,7),(1,4,8)] 619876714079564377280798724)))
(.orb 3 7 [[0,1,2,4,3,5,6,7,8,9],[0,1,2,5,3,4,6,7,8,9]]
(.orb 3 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 3 9
(.orb 4 7 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,3),(1,2,8),(1,4,5),(1,7,9)] 604462909842499228192776)))))
(.orb 4 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,7,9,8]]
(.br 4 9
(.leaf [(1,2,8),(4,5,7),(0,1,4),(1,3,5),(0,2,5),(2,3,4)] 619876714079599458137444376)
(.br 5 8
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,3),(1,2,4),(1,5,7),(1,8,9)] 618970019786805325542379528))))
(.br 5 9
(.leaf [(1,4,7),(1,2,9),(1,5,8),(0,1,3),(0,2,4),(2,3,5)] 618970167505471289210048518)
(.leaf [(1,4,7),(1,2,8),(1,5,9),(0,1,3),(2,4,9),(0,2,5),(3,4,5)] 619876714080162408090865688))))
(.leaf [(1,4,7),(1,2,8),(1,5,9),(0,1,3),(2,4,9),(0,2,5),(3,4,5)] 619876714079564257298530316)))
(.orb 4 7 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,3),(1,2,9),(1,4,5),(1,7,8)] 302231454938842203213832)))))
(.orb 4 8 [[0,1,2,3,5,4,6,7,8,9]]
(.br 4 9
(.br 5 8
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,3),(1,2,9),(1,4,5),(1,7,8)] 302231454938842203213832))))
(.br 5 9
(.leaf [(1,4,7),(1,2,8),(1,3,9),(0,1,5),(0,2,3),(2,4,5)] 618970167504908889012441094)
(.leaf [(1,4,7),(1,2,8),(0,1,3),(1,5,9),(2,3,9),(3,4,5),(0,2,4)] 619876714079600007893258264)))
(.leaf [(1,2,8),(1,4,7),(1,3,9),(0,1,5),(2,4,9),(0,2,3),(3,4,5)] 302822399373117303062562))
(.leaf [(1,4,7),(1,2,8),(1,3,9),(0,1,5),(4,5,8),(2,3,5),(0,2,4)] 619876714079564807054344204))))
(.orb 4 7 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.orb 5 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 5 9
(.leaf [(1,5,7),(1,2,8),(1,3,9),(0,1,4),(0,2,3),(2,4,5)] 618970905158463286751821858)
(.leaf [(1,7,8),(2,3,8),(5,7,9),(1,2,9),(0,2,4),(0,1,3),(1,4,5)] 618970905734924039055245346))
(.leaf [(1,7,8),(5,7,9),(1,2,9),(2,3,8),(0,2,4),(0,1,3),(1,4,5)] 618970905230556099555098626))))))
(.orb 4 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,7,9,8]]
(.br 4 9
(.orb 5 8 [[0,1,2,3,4,5,6,7,9,8]]
(.leaf [(1,4,7),(1,2,8),(1,3,9),(0,1,5),(0,2,3),(2,4,5)] 618970167793138732596604976)
(.leaf [(1,4,7),(0,1,2),(0,3,4),(2,4,5),(2,3,8),(1,5,8),(1,3,9)] 618970905230591266730557458))
(.leaf [(1,4,7),(1,2,8),(1,3,9),(0,1,5),(2,4,9),(0,2,3),(3,4,5)] 618970905231154216683978770))
(.leaf [(1,4,7),(0,1,2),(0,3,4),(1,3,8),(1,5,9),(2,3,5),(2,4,8)] 618970905230696837043453954))))
(.orb 3 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,7,9,8],[0,1,2,5,3,4,6,7,8,9],[0,1,2,5,3,4,6,7,9,8]]
(.br 3 9
(.orb 4 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,7,9,8]]
(.br 4 9
(.leaf [(1,2,8),(0,1,3),(0,2,4),(2,3,5),(3,4,7),(1,4,5)] 618970168081369091560050694)
(.leaf [(1,2,8),(1,4,9),(0,1,3),(1,5,7),(3,4,7),(2,3,5),(0,2,4)] 618970168081932041513472006))
(.leaf [(1,3,7),(4,5,7),(0,3,4),(2,3,5),(0,1,2),(2,4,8),(1,4,9)] 619876714079564394737483788))
(.orb 4 8 [[0,1,2,3,5,4,6,7,8,9]]
(.leaf [(1,2,8),(1,3,9),(0,1,4),(1,5,7),(3,4,7),(2,4,5),(0,2,3)] 618970168081932591269285894)
(.orb 4 9 [[0,1,2,3,5,4,6,7,8,9]]
(.leaf [(1,2,9),(1,4,8),(2,5,8),(0,1,3),(0,2,4),(1,5,7),(3,4,5)] 618970168081651116292575238)
(.leaf [(1,3,7),(4,5,7),(1,4,8),(2,5,8),(0,1,2),(0,3,4),(1,5,9),(2,3,9)] 619876714079564944493297676))))
(.leaf [(1,3,7),(4,5,7),(0,1,2),(0,3,4),(1,4,8),(1,5,9),(2,4,9),(2,3,5)] 619876714079564377549234180))))
(.leaf [(0,1,2),(0,3,4),(1,3,7),(1,4,8),(1,5,9),(2,3,9),(2,5,8),(2,4,7)] 619877747025104473036816386)))
(.leaf [(0,1,2),(0,3,4),(1,3,6),(1,4,7),(1,5,8),(2,3,8),(2,5,7),(2,4,6)] 619877747025104473035960320)))

theorem c5 : check 5 t5 (rY 5) (rN 5) = true := by decide +kernel

def t6 : Tree :=
 
(.orb 1 2 [[0,1,3,2,4,5,6,7,8,9],[0,1,4,2,3,5,6,7,8,9],[0,1,5,2,3,4,6,7,8,9],[0,1,6,2,3,4,5,7,8,9],[0,2,3,1,4,5,6,7,8,9],[0,2,4,1,3,5,6,7,8,9],[0,2,5,1,3,4,6,7,8,9],[0,2,6,1,3,4,5,7,8,9],[0,3,4,1,2,5,6,7,8,9],[0,3,5,1,2,4,6,7,8,9],[0,3,6,1,2,4,5,7,8,9],[0,4,5,1,2,3,6,7,8,9],[0,4,6,1,2,3,5,7,8,9],[0,5,6,1,2,3,4,7,8,9]]
(.orb 1 3 [[0,1,2,4,3,5,6,7,8,9],[0,1,2,5,3,4,6,7,8,9],[0,1,2,6,3,4,5,7,8,9],[0,2,1,3,4,5,6,7,8,9],[0,2,1,4,3,5,6,7,8,9],[0,2,1,5,3,4,6,7,8,9],[0,2,1,6,3,4,5,7,8,9]]
(.orb 1 4 [[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,6,4,5,7,8,9]]
(.br 1 5
(.deg 1 0)
(.br 1 6
(.deg 1 0)
(.br 1 7
(.deg 1 0)
(.br 1 8
(.deg 1 0)
(.br 1 9
(.deg 1 0)
(.br 5 6
(.orb 2 5 [[0,1,2,3,4,6,5,7,8,9],[0,1,3,2,4,5,6,7,8,9],[0,1,3,2,4,6,5,7,8,9],[0,1,4,2,3,5,6,7,8,9],[0,1,4,2,3,6,5,7,8,9],[1,0,7,8,9,5,6,2,3,4],[1,0,8,7,9,5,6,2,3,4],[1,0,9,7,8,5,6,2,3,4],[1,0,7,8,9,6,5,2,3,4],[1,0,8,7,9,6,5,2,3,4],[1,0,9,7,8,6,5,2,3,4]]
(.orb 3 5 [[0,1,2,4,3,5,6,7,8,9]]
(.br 4 5
(.deg 5 0)
(.br 5 7
(.deg 5 0)
(.br 5 8
(.deg 5 0)
(.br 5 9
(.deg 5 0)
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,4,5,6,8,9,7]]
(.orb 7 9 [[0,1,2,3,4,5,6,8,7,9]]
(.br 2 7
(.deg 7 1)
(.br 3 7
(.deg 7 1)
(.br 4 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.leaf [(0,1,5),(1,6,7)] 147573952589676511248)))))
(.leaf [(0,1,6),(1,5,7),(1,8,9)] 618970019786805325526040640))
(.leaf [(0,1,6),(1,5,7),(1,8,9)] 618970019786805325525647424))))))
(.orb 5 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8]]
(.br 5 8
(.deg 5 0)
(.br 5 9
(.deg 5 0)
(.orb 3 4 [[1,0,7,8,9,5,6,2,3,4]]
(.br 8 9
(.orb 3 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,7,9,8]]
(.br 2 3
(.deg 3 0)
(.br 3 6
(.deg 3 0)
(.br 3 7
(.deg 3 0)
(.br 3 9
(.deg 3 0)
(.br 2 8
(.deg 8 1)
(.br 4 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.leaf [(0,1,6),(0,2,3),(0,4,5)] 35184380543076)))))))))
(.leaf [(0,1,5),(3,5,8),(4,5,9)] 865254353286463522))
(.orb 3 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,7,9,8]]
(.br 2 3
(.deg 3 0)
(.br 3 6
(.deg 3 0)
(.br 3 7
(.deg 3 0)
(.br 3 9
(.deg 3 0)
(.leaf [(0,1,6),(0,2,3),(0,4,5)] 35184380543076)))))
(.leaf [(0,1,5),(3,5,8),(4,5,9)] 865254353286463522)))
(.leaf [(0,1,5),(3,4,5),(5,8,9)] 618970020507381283084566562))))
(.br 3 4
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,4,5,6,8,9,7]]
(.orb 7 9 [[0,1,2,3,4,5,6,8,7,9]]
(.br 2 7
(.deg 7 1)
(.br 3 7
(.deg 7 1)
(.br 4 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.leaf [(0,1,5),(1,6,7)] 147573952589676511264)))))
(.leaf [(0,1,6),(1,5,7),(1,8,9)] 618970019786805325526040640))
(.leaf [(0,1,6),(1,5,7),(1,8,9)] 618970019786805325525647424))
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,4,5,6,8,9,7]]
(.orb 7 9 [[0,1,2,3,4,5,6,8,7,9]]
(.br 2 7
(.deg 7 1)
(.br 3 7
(.deg 7 1)
(.br 4 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.leaf [(0,1,5),(1,6,7)] 147573952589676511264)))))
(.leaf [(0,1,6),(1,5,7),(1,8,9)] 618970019786805325526040640))
(.leaf [(0,1,6),(1,5,7),(1,8,9)] 618970019786805325525647424)))))
(.orb 2 3 [[0,1,2,4,3,5,6,7,8,9],[0,1,3,4,2,5,6,7,8,9],[1,0,7,8,9,5,6,2,3,4],[1,0,7,9,8,5,6,2,3,4],[1,0,8,9,7,5,6,2,3,4]]
(.orb 2 4 [[0,1,3,2,4,5,6,7,8,9]]
(.br 2 7
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.leaf [(0,1,5),(0,2,6)] 67141728))))
(.leaf [(0,1,5),(0,2,4),(0,3,6)] 85916156000))
(.leaf [(0,1,5),(0,2,3),(0,4,6)] 70368752599152)))
(.orb 2 5 [[0,1,2,3,4,6,5,7,8,9],[0,1,3,2,4,5,6,7,8,9],[0,1,3,2,4,6,5,7,8,9],[0,1,4,2,3,5,6,7,8,9],[0,1,4,2,3,6,5,7,8,9],[1,0,7,8,9,5,6,2,3,4],[1,0,8,7,9,5,6,2,3,4],[1,0,9,7,8,5,6,2,3,4],[1,0,7,8,9,6,5,2,3,4],[1,0,8,7,9,6,5,2,3,4],[1,0,9,7,8,6,5,2,3,4]]
(.orb 3 5 [[0,1,2,4,3,5,6,7,8,9]]
(.br 4 5
(.br 5 7
(.deg 5 0)
(.br 5 8
(.deg 5 0)
(.br 5 9
(.deg 5 0)
(.leaf [(0,1,5)] 32832))))
(.orb 5 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8]]
(.br 5 8
(.deg 5 0)
(.br 5 9
(.deg 5 0)
(.br 4 6
(.orb 6 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 6 9
(.br 2 6
(.deg 6 0)
(.br 3 6
(.deg 6 0)
(.br 6 7
(.deg 6 0)
(.orb 2 3 [[1,0,8,9,7,6,5,4,2,3]]
(.br 2 4
(.deg 2 0)
(.br 2 7
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.br 3 4
(.deg 3 0)
(.br 3 7
(.deg 3 0)
(.br 3 8
(.deg 3 0)
(.br 3 9
(.deg 3 0)
(.leaf [(0,1,5),(0,2,4)] 16810064)))))))))
(.leaf [(0,1,5),(0,2,3)] 8421456)))))
(.br 8 9
(.br 2 8
(.deg 8 1)
(.br 3 8
(.deg 8 1)
(.br 4 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.leaf [(0,1,5),(1,6,9),(1,7,8)] 907284660521330586779680)))))
(.leaf [(0,4,5),(1,5,6),(5,8,9)] 618970019714782915859677200)))
(.br 8 9
(.leaf [(0,4,5),(1,5,8),(5,6,9)] 590367903137115963408)
(.leaf [(0,4,5),(1,5,6),(5,8,9)] 618970019714782915859677200)))
(.leaf [(0,1,5),(0,4,6)] 70368744210512))))
(.br 4 6
(.orb 6 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8]]
(.orb 6 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 2 6
(.deg 6 0)
(.br 3 6
(.deg 6 0)
(.br 6 9
(.deg 6 0)
(.leaf [(0,1,6),(1,5,9)] 576460752303980608))))
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 2 7
(.deg 7 1)
(.br 3 7
(.deg 7 1)
(.br 4 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,5),(1,6,8),(1,7,9)] 619574777700402631389839392)))))
(.leaf [(0,1,5),(1,6,8),(1,7,9)] 604758057712493940539424)))
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,4,5,6,8,9,7]]
(.orb 7 9 [[0,1,2,3,4,5,6,8,7,9]]
(.br 2 7
(.deg 7 1)
(.br 3 7
(.deg 7 1)
(.br 4 7
(.deg 7 1)
(.leaf [(0,1,5),(1,6,7)] 147573952589676511264))))
(.leaf [(0,1,5),(1,6,7),(1,8,9)] 618970167216642727126597664))
(.leaf [(0,1,5),(1,6,7),(1,8,9)] 618970167216642727126204448)))
(.leaf [(0,1,5),(0,4,6)] 70368744210512))))
(.orb 5 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8]]
(.orb 5 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 5 9
(.deg 5 0)
(.br 3 4
(.orb 3 6 [[0,1,2,4,3,5,6,7,8,9]]
(.br 2 3
(.deg 3 0)
(.br 3 7
(.deg 3 0)
(.br 3 8
(.deg 3 0)
(.br 3 9
(.deg 3 0)
(.leaf [(0,1,6),(0,2,3),(0,4,5)] 105553124720676)))))
(.leaf [(0,3,5),(1,5,9),(4,5,6)] 648588715086053416))
(.leaf [(0,5,6),(1,5,9),(3,4,5)] 648518363521744992)))
(.orb 3 4 [[1,0,7,8,9,5,6,2,3,4]]
(.orb 3 6 [[0,1,2,4,3,5,6,7,8,9]]
(.br 2 3
(.deg 3 0)
(.br 3 7
(.deg 3 0)
(.br 3 8
(.deg 3 0)
(.br 3 9
(.deg 3 0)
(.leaf [(0,1,6),(0,2,3),(0,4,5)] 105553124720676)))))
(.orb 6 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 6 9
(.br 8 9
(.br 2 8
(.deg 8 1)
(.br 3 8
(.deg 8 1)
(.br 4 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 2 9
(.deg 9 1)
(.br 3 9
(.deg 9 1)
(.br 4 9
(.deg 9 1)
(.br 7 9
(.deg 9 1)
(.leaf [(0,1,6),(1,5,8)] 288230376151875648)))))))))
(.leaf [(0,1,6),(1,8,9)] 618970019642690137449726016))
(.br 8 9
(.br 2 8
(.deg 8 1)
(.br 3 8
(.deg 8 1)
(.br 4 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.leaf [(0,1,5),(1,6,9),(1,7,8)] 907284660521330586779680)))))
(.br 2 6
(.br 2 3
(.deg 2 0)
(.br 2 4
(.deg 2 0)
(.br 2 7
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.leaf [(0,1,5),(0,2,3),(0,4,6)] 70368752599140))))))
(.br 6 7
(.br 2 7
(.deg 7 1)
(.br 3 7
(.deg 7 1)
(.br 4 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,5),(1,6,9),(1,7,8)] 302821750714016000180256))))))
(.leaf [(0,1,5),(1,6,7),(1,8,9)] 618970167216642727126827040)))))
(.br 8 9
(.orb 2 6 [[1,0,7,8,9,5,6,2,3,4]]
(.br 2 3
(.deg 2 0)
(.br 2 4
(.deg 2 0)
(.br 2 7
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.leaf [(0,1,5),(0,2,3),(0,4,6)] 70368752599140))))))
(.orb 2 3 [[0,1,2,4,3,5,6,7,8,9],[1,0,7,8,9,5,6,2,3,4],[1,0,7,9,8,5,6,2,3,4]]
(.br 2 4
(.deg 2 0)
(.br 2 7
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.br 3 7
(.deg 3 0)
(.br 3 8
(.deg 3 0)
(.br 3 9
(.deg 3 0)
(.leaf [(0,1,5),(0,2,4)] 16810080))))))))
(.leaf [(0,1,5),(0,2,3),(0,4,6)] 70368769376352)))
(.br 2 6
(.br 2 3
(.deg 2 0)
(.br 2 4
(.deg 2 0)
(.br 2 7
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.leaf [(0,1,5),(0,2,3),(0,4,6)] 70368752599140))))))
(.br 6 7
(.br 2 7
(.deg 7 1)
(.br 3 7
(.deg 7 1)
(.br 4 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,5),(1,6,8),(1,7,9)] 604758057712493941030944))))))
(.leaf [(0,1,5),(1,6,7),(1,8,9)] 618970167216642727126827040))))))
(.orb 3 6 [[0,1,2,4,3,5,6,7,8,9],[1,0,7,8,9,5,6,2,3,4],[1,0,7,9,8,5,6,2,3,4]]
(.br 4 6
(.leaf [(0,1,6),(0,3,4)] 17179934756)
(.orb 6 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 6 9
(.br 2 6
(.deg 6 0)
(.br 6 7
(.deg 6 0)
(.leaf [(0,1,5),(0,2,6),(0,3,4)] 17247010916)))
(.orb 2 6 [[1,0,7,8,9,5,6,2,3,4]]
(.br 2 3
(.deg 2 0)
(.br 2 4
(.deg 2 0)
(.br 2 7
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.br 6 7
(.deg 6 0)
(.leaf [(0,1,5),(0,2,3),(0,4,6)] 70368752599152)))))))
(.leaf [(0,1,5),(0,2,6),(0,3,4)] 17247010916)))
(.br 2 6
(.br 2 3
(.deg 2 0)
(.br 2 4
(.deg 2 0)
(.br 2 7
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.leaf [(0,1,5),(0,2,3),(0,4,6)] 70368752599152))))))
(.leaf [(0,1,5),(0,2,6),(0,3,4)] 17247010916))))
(.orb 2 6 [[1,0,7,8,9,5,6,2,3,4]]
(.br 2 3
(.deg 2 0)
(.br 2 4
(.deg 2 0)
(.br 2 7
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.leaf [(0,1,5),(0,2,3),(0,4,6)] 70368752599152))))))
(.leaf [(0,1,5),(0,2,6),(0,3,4)] 17247010916)))))
(.br 3 4
(.orb 3 6 [[0,1,2,4,3,5,6,7,8,9]]
(.br 2 3
(.deg 3 0)
(.br 3 7
(.deg 3 0)
(.br 3 8
(.deg 3 0)
(.br 3 9
(.deg 3 0)
(.leaf [(0,1,6),(0,2,3),(0,4,5)] 105553124720676)))))
(.orb 6 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8]]
(.orb 6 8 [[0,1,2,3,4,5,6,7,9,8]]
(.leaf [(0,1,6),(1,5,9)] 576460752303980608)
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 2 7
(.deg 7 1)
(.br 3 7
(.deg 7 1)
(.br 4 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,5),(1,6,8),(1,7,9)] 619574777700402631389839392)))))
(.leaf [(0,1,5),(1,6,8),(1,7,9)] 604758057712493940539424)))
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,4,5,6,8,9,7]]
(.orb 7 9 [[0,1,2,3,4,5,6,8,7,9]]
(.br 2 7
(.deg 7 1)
(.br 3 7
(.deg 7 1)
(.br 4 7
(.deg 7 1)
(.leaf [(0,1,5),(1,6,7)] 147573952589676511264))))
(.leaf [(0,1,5),(1,6,7),(1,8,9)] 618970167216642727126597664))
(.leaf [(0,1,5),(1,6,7),(1,8,9)] 618970167216642727126204448))))
(.orb 3 6 [[0,1,2,4,3,5,6,7,8,9]]
(.br 4 6
(.leaf [(0,1,6),(0,3,4)] 17179934756)
(.orb 6 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8]]
(.orb 6 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 2 6
(.deg 6 0)
(.br 6 9
(.deg 6 0)
(.leaf [(0,1,5),(0,2,6),(0,3,4)] 17247010904)))
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 2 7
(.deg 7 1)
(.br 3 7
(.deg 7 1)
(.br 4 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,5),(1,6,8),(1,7,9)] 619574777700402631389839392)))))
(.leaf [(0,1,5),(1,6,8),(1,7,9)] 604758057712493940539424)))
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,4,5,6,8,9,7]]
(.orb 7 9 [[0,1,2,3,4,5,6,8,7,9]]
(.br 2 7
(.deg 7 1)
(.br 3 7
(.deg 7 1)
(.br 4 7
(.deg 7 1)
(.leaf [(0,1,5),(1,6,7)] 147573952589676511264))))
(.leaf [(0,1,5),(1,6,7),(1,8,9)] 618970167216642727126597664))
(.leaf [(0,1,5),(1,6,7),(1,8,9)] 618970167216642727126204448))))
(.orb 6 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8]]
(.orb 6 8 [[0,1,2,3,4,5,6,7,9,8]]
(.leaf [(0,1,6),(1,5,9)] 576460752303980608)
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 2 7
(.deg 7 1)
(.br 3 7
(.deg 7 1)
(.br 4 7
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(0,1,5),(1,6,8),(1,7,9)] 619574777700402631389839392)))))
(.leaf [(0,1,5),(1,6,8),(1,7,9)] 604758057712493940539424)))
(.orb 7 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,4,5,6,8,9,7]]
(.orb 7 9 [[0,1,2,3,4,5,6,8,7,9]]
(.br 2 7
(.deg 7 1)
(.br 3 7
(.deg 7 1)
(.br 4 7
(.deg 7 1)
(.leaf [(0,1,5),(1,6,7)] 147573952589676511264))))
(.leaf [(0,1,5),(1,6,7),(1,8,9)] 618970167216642727126597664))
(.leaf [(0,1,5),(1,6,7),(1,8,9)] 618970167216642727126204448)))))))
(.orb 2 3 [[0,1,2,4,3,5,6,7,8,9],[0,1,3,4,2,5,6,7,8,9],[1,0,7,8,9,5,6,2,3,4],[1,0,7,9,8,5,6,2,3,4],[1,0,8,9,7,5,6,2,3,4]]
(.orb 2 4 [[0,1,3,2,4,5,6,7,8,9]]
(.br 2 7
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.leaf [(0,1,5),(0,2,6)] 67141728))))
(.leaf [(0,1,5),(0,2,4),(0,3,6)] 85916156000))
(.leaf [(0,1,5),(0,2,3),(0,4,6)] 70368752599152)))))))))
(.br 2 3
(.orb 2 4 [[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,6,4,5,7,8,9],[0,1,3,2,4,5,6,7,8,9],[0,1,3,2,5,4,6,7,8,9],[0,1,3,2,6,4,5,7,8,9]]
(.br 2 5
(.deg 2 0)
(.br 2 6
(.deg 2 0)
(.br 2 7
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.br 5 6
(.orb 3 5 [[0,1,2,3,4,6,5,7,8,9]]
(.br 3 4
(.deg 3 0)
(.br 3 6
(.deg 3 0)
(.br 3 7
(.deg 3 0)
(.br 3 8
(.deg 3 0)
(.br 3 9
(.deg 3 0)
(.leaf [(0,1,4),(0,2,5),(0,3,6)] 85932916832))))))
(.leaf [(0,1,4),(0,2,5),(0,3,6)] 85932916832))
(.orb 3 5 [[0,1,2,3,4,6,5,7,8,9]]
(.br 3 4
(.deg 3 0)
(.br 3 6
(.deg 3 0)
(.br 3 7
(.deg 3 0)
(.br 3 8
(.deg 3 0)
(.br 3 9
(.deg 3 0)
(.leaf [(0,1,4),(0,2,5),(0,3,6)] 85932916832))))))
(.leaf [(0,1,4),(0,2,5),(0,3,6)] 85932916832))))))))
(.leaf [(0,1,4),(0,2,5),(0,3,6)] 68753047664))
(.orb 2 4 [[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,6,4,5,7,8,9],[0,1,3,2,4,5,6,7,8,9],[0,1,3,2,5,4,6,7,8,9],[0,1,3,2,6,4,5,7,8,9]]
(.orb 2 5 [[0,1,2,3,4,6,5,7,8,9]]
(.br 2 6
(.deg 2 0)
(.br 2 7
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.br 3 6
(.orb 3 4 [[0,1,2,3,5,4,6,7,8,9]]
(.br 3 5
(.deg 3 0)
(.br 3 7
(.deg 3 0)
(.br 3 8
(.deg 3 0)
(.br 3 9
(.deg 3 0)
(.leaf [(0,1,4),(0,2,3)] 8405088)))))
(.leaf [(0,1,4),(0,2,6),(0,3,5)] 34426863720))
(.orb 3 4 [[0,1,2,3,5,4,6,7,8,9]]
(.leaf [(0,1,4),(0,2,3)] 8405088)
(.leaf [(0,1,4),(0,2,6),(0,3,5)] 34426863720)))))))
(.br 3 4
(.leaf [(0,1,4),(0,2,3)] 8405088)
(.orb 3 5 [[0,1,2,3,4,6,5,7,8,9],[0,2,1,4,3,5,6,7,8,9],[0,2,1,4,3,6,5,7,8,9]]
(.leaf [(0,1,5),(0,2,6),(0,3,4)] 17247010900)
(.leaf [(0,1,4),(0,2,5),(0,3,6)] 68753047656))))
(.orb 4 5 [[0,1,2,3,4,6,5,7,8,9],[0,1,2,3,5,6,4,7,8,9]]
(.orb 4 6 [[0,1,2,3,5,4,6,7,8,9]]
(.br 5 6
(.leaf [(0,1,4),(0,2,5),(0,3,6)] 68753047566)
(.leaf [(0,1,4),(0,2,3),(0,5,6)] 72057594046333040))
(.leaf [(0,1,4),(0,2,3),(0,5,6)] 72057594046333040))
(.leaf [(0,1,4),(0,2,3),(0,5,6)] 72057594046333040)))))
(.orb 3 4 [[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,6,4,5,7,8,9],[0,1,2,4,5,3,6,7,8,9],[0,1,2,4,6,3,5,7,8,9],[0,1,2,5,6,3,4,7,8,9]]
(.orb 3 5 [[0,1,2,3,4,6,5,7,8,9],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,6,5,7,8,9]]
(.br 3 6
(.br 3 7
(.deg 3 0)
(.br 3 8
(.deg 3 0)
(.br 3 9
(.deg 3 0)
(.orb 1 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8],[0,2,1,3,4,5,6,7,8,9],[0,2,1,3,4,5,6,8,7,9],[0,2,1,3,4,5,6,9,7,8]]
(.orb 1 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 1 9
(.deg 1 0)
(.orb 4 5 [[0,1,2,3,4,6,5,7,8,9],[0,1,2,3,5,6,4,7,8,9]]
(.orb 4 6 [[0,1,2,3,5,4,6,7,8,9]]
(.br 4 7
(.deg 4 0)
(.br 4 8
(.deg 4 0)
(.br 4 9
(.deg 4 0)
(.leaf [(0,1,3),(0,2,4)] 16785414))))
(.leaf [(0,1,3),(0,2,4),(0,5,6)] 72057594054713414))
(.leaf [(0,1,3),(0,2,4),(0,5,6)] 72057594054713366)))
(.orb 4 5 [[0,1,2,3,4,6,5,7,8,9],[0,1,2,3,5,6,4,7,8,9]]
(.orb 4 6 [[0,1,2,3,5,4,6,7,8,9]]
(.br 4 7
(.deg 4 0)
(.br 4 8
(.deg 4 0)
(.br 4 9
(.deg 4 0)
(.leaf [(0,1,3),(0,2,4)] 16785414))))
(.leaf [(0,1,3),(0,2,4),(0,5,6)] 72057594054713414))
(.leaf [(0,1,3),(0,2,4),(0,5,6)] 72057594054713366)))
(.orb 4 5 [[0,1,2,3,4,6,5,7,8,9],[0,1,2,3,5,6,4,7,8,9],[3,1,2,0,7,8,9,4,5,6],[3,1,2,0,7,9,8,4,5,6],[3,1,2,0,8,9,7,4,5,6]]
(.orb 4 6 [[0,1,2,3,5,4,6,7,8,9]]
(.br 4 7
(.deg 4 0)
(.br 4 8
(.deg 4 0)
(.br 4 9
(.deg 4 0)
(.leaf [(0,1,3),(0,2,4)] 16785414))))
(.leaf [(0,1,3),(0,2,4),(0,5,6)] 72057594054713414))
(.leaf [(0,1,3),(0,2,4),(0,5,6)] 72057594054713366))))))
(.br 4 5
(.leaf [(0,1,4),(0,2,5),(0,3,6)] 68753047622)
(.leaf [(0,1,3),(0,2,6),(0,4,5)] 35184439205958)))
(.br 5 6
(.orb 1 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8],[0,2,1,3,4,5,6,7,8,9],[0,2,1,3,4,5,6,8,7,9],[0,2,1,3,4,5,6,9,7,8],[0,3,4,1,2,5,6,7,8,9],[0,3,4,1,2,5,6,8,7,9],[0,3,4,1,2,5,6,9,7,8],[0,4,3,1,2,5,6,7,8,9],[0,4,3,1,2,5,6,8,7,9],[0,4,3,1,2,5,6,9,7,8],[0,5,6,1,2,3,4,7,8,9],[0,5,6,1,2,3,4,8,7,9],[0,5,6,1,2,3,4,9,7,8],[0,6,5,1,2,3,4,7,8,9],[0,6,5,1,2,3,4,8,7,9],[0,6,5,1,2,3,4,9,7,8]]
(.orb 1 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 1 9
(.deg 1 0)
(.orb 3 9 [[0,1,2,4,3,5,6,7,8,9],[0,1,2,5,6,3,4,7,8,9],[0,1,2,6,5,3,4,7,8,9]]
(.br 4 9
(.br 2 9
(.deg 9 1)
(.br 5 9
(.deg 9 1)
(.br 6 9
(.deg 9 1)
(.br 7 9
(.deg 9 1)
(.br 8 9
(.deg 9 1)
(.leaf [(0,1,3),(1,4,5),(1,6,9)] 590295845543077838858))))))
(.leaf [(0,1,5),(1,3,6),(1,4,9)] 563018672996386))
(.leaf [(0,2,3),(2,4,5),(0,1,5),(0,4,6),(1,4,9),(1,3,6),(3,5,9)] 619876714007506766466121734)))
(.orb 3 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,7,9,8],[0,1,2,5,6,3,4,7,8,9],[0,1,2,5,6,3,4,7,9,8],[0,1,2,6,5,3,4,7,8,9],[0,1,2,6,5,3,4,7,9,8]]
(.br 3 9
(.br 3 7
(.deg 3 0)
(.br 2 7
(.br 4 7
(.deg 7 3)
(.br 5 7
(.deg 7 3)
(.br 6 7
(.deg 7 3)
(.br 7 8
(.deg 7 3)
(.br 7 9
(.deg 7 3)
(.leaf [(0,1,3),(2,3,5),(3,6,7)] 147573952692789182474))))))
(.leaf [(0,3,5),(1,3,6),(2,3,7)] 103213498408)))
(.br 4 8
(.br 2 8
(.deg 8 1)
(.br 5 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(1,3,9),(1,5,8),(2,6,8),(0,3,6),(0,1,4),(0,2,5)] 618970167361321415146045464))))))
(.br 4 9
(.leaf [(1,4,8),(1,3,9),(0,1,5),(2,3,5),(0,3,6),(0,2,4)] 618970167361039940169334808)
(.orb 5 8 [[0,1,2,3,4,6,5,7,8,9]]
(.br 2 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(1,3,9),(4,8,9),(1,6,8),(0,1,4),(2,4,5),(0,3,5)] 604758058099625783984134)))))
(.leaf [(1,3,9),(0,3,5),(2,3,6),(0,2,4),(0,1,6),(4,6,8),(1,4,5)] 618970167361602890122756120)))))
(.leaf [(0,2,3),(2,4,5),(0,1,5),(0,4,6),(1,4,8),(3,5,8),(1,3,6)] 619876714007506766466383878)))
(.leaf [(0,1,3),(0,2,5),(0,4,6),(1,6,7),(1,4,8),(1,5,9),(4,5,7),(2,4,9)] 619877748033875553621663840))
(.orb 1 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8],[0,2,1,3,4,5,6,7,8,9],[0,2,1,3,4,5,6,8,7,9],[0,2,1,3,4,5,6,9,7,8],[0,3,4,1,2,5,6,7,8,9],[0,3,4,1,2,5,6,8,7,9],[0,3,4,1,2,5,6,9,7,8],[0,4,3,1,2,5,6,7,8,9],[0,4,3,1,2,5,6,8,7,9],[0,4,3,1,2,5,6,9,7,8]]
(.orb 1 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 1 9
(.deg 1 0)
(.orb 3 9 [[0,1,2,4,3,5,6,7,8,9]]
(.br 4 9
(.br 2 9
(.deg 9 1)
(.br 5 9
(.deg 9 1)
(.br 6 9
(.deg 9 1)
(.br 7 9
(.deg 9 1)
(.br 8 9
(.deg 9 1)
(.leaf [(0,1,3),(1,4,5),(1,6,9)] 590295845543077838858))))))
(.leaf [(0,1,3),(1,4,9),(1,5,6)] 72620543991447562))
(.orb 5 9 [[0,1,2,3,4,6,5,7,8,9]]
(.leaf [(0,1,5),(1,3,6),(1,4,9)] 563018672988192)
(.leaf [(0,2,3),(2,4,5),(0,1,4),(0,5,6),(4,6,9),(1,3,6),(1,5,9)] 619876714079564360504049670))))
(.orb 3 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,7,9,8]]
(.br 3 9
(.br 3 7
(.deg 3 0)
(.br 2 7
(.br 4 7
(.deg 7 3)
(.br 5 7
(.deg 7 3)
(.br 6 7
(.deg 7 3)
(.br 7 8
(.deg 7 3)
(.br 7 9
(.deg 7 3)
(.leaf [(0,1,3),(2,3,5),(3,6,7)] 147573952692789182474))))))
(.leaf [(0,1,3),(2,3,7),(3,5,6)] 72057697259749378)))
(.br 4 8
(.br 2 8
(.deg 8 1)
(.br 5 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(1,3,9),(1,5,8),(2,6,8),(0,1,4),(2,4,5),(0,2,3),(0,5,6)] 618970167433379009183973400))))))
(.leaf [(1,4,8),(1,3,9),(0,1,5),(0,2,3),(0,4,6),(2,4,5),(3,5,6)] 618970167433660484160684056)))
(.orb 5 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,4,6,5,7,8,9],[0,1,2,3,4,6,5,7,9,8]]
(.leaf [(1,3,8),(1,4,9),(0,1,5),(0,2,3),(0,4,6),(2,4,5),(3,5,6)] 619876714728047487265890336)
(.leaf [(0,2,3),(2,4,5),(0,1,4),(0,5,6),(4,6,8),(1,3,6),(1,5,8),(3,5,9)] 619877747025104455856087104))))
(.orb 5 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8],[0,1,2,3,4,6,5,7,8,9],[0,1,2,3,4,6,5,8,7,9],[0,1,2,3,4,6,5,9,7,8]]
(.leaf [(1,3,7),(1,4,8),(2,4,7),(2,3,8),(0,1,5),(0,2,6),(3,5,6)] 619876714872162675341746208)
(.leaf [(0,1,3),(0,2,4),(0,5,6),(1,4,7),(1,5,8),(1,6,9),(4,5,9),(2,3,9)] 619877747025104455856087104)))))
(.orb 1 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8],[0,2,1,3,4,5,6,7,8,9],[0,2,1,3,4,5,6,8,7,9],[0,2,1,3,4,5,6,9,7,8]]
(.orb 1 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 1 9
(.deg 1 0)
(.orb 3 9 [[0,1,2,4,3,5,6,7,8,9],[0,1,2,5,3,4,6,7,8,9],[0,1,2,6,3,4,5,7,8,9]]
(.orb 4 9 [[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,6,4,5,7,8,9]]
(.br 2 9
(.deg 9 1)
(.br 5 9
(.deg 9 1)
(.br 6 9
(.deg 9 1)
(.br 7 9
(.deg 9 1)
(.br 8 9
(.deg 9 1)
(.leaf [(0,1,3),(1,4,5),(1,6,9)] 590295845543077855240))))))
(.leaf [(0,1,3),(1,4,5),(1,6,9)] 590295845543077855240))
(.br 2 9
(.leaf [(0,1,3),(0,2,4),(0,5,6),(2,3,5),(1,4,5),(1,6,9),(3,4,6)] 619876714079564377147047942)
(.leaf [(0,1,3),(0,2,4),(0,5,6),(1,4,5),(1,6,9),(2,3,6),(2,5,9),(3,4,9)] 619876714079564377683918854))))
(.orb 3 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,7,9,8],[0,1,2,5,3,4,6,7,8,9],[0,1,2,5,3,4,6,7,9,8],[0,1,2,6,3,4,5,7,8,9],[0,1,2,6,3,4,5,7,9,8]]
(.br 3 9
(.orb 4 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,7,9,8],[0,1,2,3,6,4,5,7,8,9],[0,1,2,3,6,4,5,7,9,8]]
(.br 2 8
(.deg 8 1)
(.br 5 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,3),(1,4,5),(1,8,9)] 618970019642725321821765640))))))
(.leaf [(1,4,8),(5,6,8),(1,5,9),(4,6,9),(0,1,3),(0,2,6),(0,4,5)] 619876714079564394041294856))
(.orb 4 8 [[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,6,4,5,7,8,9]]
(.br 2 8
(.deg 8 1)
(.br 5 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(1,3,9),(1,5,8),(2,6,8),(0,1,4),(0,2,3),(0,5,6),(2,4,5)] 618970167433379026363842584))))))
(.orb 4 9 [[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,6,4,5,7,8,9]]
(.leaf [(1,3,9),(0,1,4),(1,5,6),(4,5,8),(0,2,5),(0,3,6),(2,3,4)] 618970167433097551387131928)
(.leaf [(1,4,8),(5,6,8),(0,1,3),(1,5,9),(0,2,5),(0,4,6),(2,3,4),(3,6,9)] 619876714079564943797108744))))
(.leaf [(0,1,3),(0,2,4),(0,5,6),(2,3,5),(3,4,8),(3,6,9),(1,4,6),(1,5,8)] 619877747025104473035956288)))
(.orb 3 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,8,7,9],[0,1,2,4,3,5,6,9,7,8],[0,1,2,5,3,4,6,7,8,9],[0,1,2,5,3,4,6,8,7,9],[0,1,2,5,3,4,6,9,7,8],[0,1,2,6,3,4,5,7,8,9],[0,1,2,6,3,4,5,8,7,9],[0,1,2,6,3,4,5,9,7,8]]
(.orb 3 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 3 9
(.orb 4 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,8,7,9],[0,1,2,3,5,4,6,9,7,8],[0,1,2,3,6,4,5,7,8,9],[0,1,2,3,6,4,5,8,7,9],[0,1,2,3,6,4,5,9,7,8]]
(.br 5 7
(.deg 7 1)
(.br 6 7
(.deg 7 1)
(.br 7 8
(.deg 7 1)
(.br 7 9
(.deg 7 1)
(.leaf [(1,7,8),(2,7,9),(5,6,7),(0,1,5),(1,3,4),(2,3,5),(0,3,6)] 619876714080303145579282456)))))
(.leaf [(1,4,7),(1,5,8),(1,6,9),(0,1,3),(2,5,7),(2,4,9),(0,2,6)] 619876714079564256602341384))
(.leaf [(1,3,9),(0,1,4),(1,5,6),(0,2,5),(0,3,6),(2,4,6),(3,4,5)] 619876714079564806358155272))
(.leaf [(1,3,8),(2,3,9),(0,1,4),(1,5,6),(0,2,5),(0,3,6),(2,4,6),(3,4,5)] 619876714079565081236062216))
(.leaf [(0,1,3),(0,2,4),(0,5,6),(1,4,7),(1,5,8),(1,6,9),(2,3,8),(2,6,7)] 619877747025104473035956288)))))
(.orb 1 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,9,7,8],[0,2,1,3,4,5,6,7,8,9],[0,2,1,3,4,5,6,8,7,9],[0,2,1,3,4,5,6,9,7,8],[0,3,1,2,4,5,6,7,8,9],[0,3,1,2,4,5,6,8,7,9],[0,3,1,2,4,5,6,9,7,8],[0,4,1,2,3,5,6,7,8,9],[0,4,1,2,3,5,6,8,7,9],[0,4,1,2,3,5,6,9,7,8],[0,5,1,2,3,4,6,7,8,9],[0,5,1,2,3,4,6,8,7,9],[0,5,1,2,3,4,6,9,7,8],[0,6,1,2,3,4,5,7,8,9],[0,6,1,2,3,4,5,8,7,9],[0,6,1,2,3,4,5,9,7,8]]
(.orb 1 8 [[0,1,2,3,4,5,6,7,9,8]]
(.br 1 9
(.leaf [(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)] 619876714079564376869699586)
(.orb 2 9 [[0,1,3,2,4,5,6,7,8,9],[0,1,4,2,3,5,6,7,8,9],[0,1,5,2,3,4,6,7,8,9],[0,1,6,2,3,4,5,7,8,9]]
(.orb 3 9 [[0,1,2,4,3,5,6,7,8,9],[0,1,2,5,3,4,6,7,8,9],[0,1,2,6,3,4,5,7,8,9]]
(.br 4 9
(.deg 9 1)
(.br 5 9
(.deg 9 1)
(.br 6 9
(.deg 9 1)
(.br 7 9
(.deg 9 1)
(.br 8 9
(.deg 9 1)
(.leaf [(1,4,9),(5,6,9),(0,1,5),(1,2,3),(2,4,5),(0,2,6),(0,3,4)] 302822399654677994029074))))))
(.orb 2 7 [[0,1,2,3,4,5,6,8,7,9]]
(.leaf [(1,3,9),(4,5,9),(0,1,4),(1,2,5),(0,2,3),(0,5,6),(2,4,6)] 619876714079564377012834310)
(.orb 3 7 [[0,1,2,3,4,5,6,8,7,9],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,8,7,9],[0,1,2,5,3,4,6,7,8,9],[0,1,2,5,3,4,6,8,7,9],[0,1,2,6,3,4,5,7,8,9],[0,1,2,6,3,4,5,8,7,9]]
(.br 4 7
(.deg 7 2)
(.br 5 7
(.deg 7 2)
(.br 6 7
(.deg 7 2)
(.br 7 8
(.deg 7 2)
(.br 7 9
(.deg 7 2)
(.leaf [(0,1,2),(2,3,4),(2,5,6),(2,7,8)] 302231526961268637302786))))))
(.leaf [(1,3,9),(4,5,9),(0,1,4),(1,2,5),(0,2,3),(0,5,6),(3,5,7),(2,4,7)] 619876714079564377147052038))))
(.leaf [(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,9),(2,4,6),(2,5,9),(3,6,9)] 619876714079564376870223874)))
(.orb 2 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,3,2,4,5,6,7,8,9],[0,1,3,2,4,5,6,7,9,8],[0,1,4,2,3,5,6,7,8,9],[0,1,4,2,3,5,6,7,9,8],[0,1,5,2,3,4,6,7,8,9],[0,1,5,2,3,4,6,7,9,8],[0,1,6,2,3,4,5,7,8,9],[0,1,6,2,3,4,5,7,9,8]]
(.br 2 9
(.orb 3 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,7,9,8],[0,1,2,5,3,4,6,7,8,9],[0,1,2,5,3,4,6,7,9,8],[0,1,2,6,3,4,5,7,8,9],[0,1,2,6,3,4,5,7,9,8]]
(.br 4 8
(.deg 8 1)
(.br 5 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(0,1,2),(1,3,4),(1,5,6),(1,8,9)] 618970019714747748667482116))))))
(.leaf [(1,3,8),(4,5,8),(1,4,9),(3,5,9),(0,1,2),(0,5,6),(0,3,4),(2,3,6)] 619876714079564376878878726))
(.orb 3 8 [[0,1,2,4,3,5,6,7,8,9],[0,1,2,5,3,4,6,7,8,9],[0,1,2,6,3,4,5,7,8,9]]
(.br 4 8
(.deg 8 1)
(.br 5 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(1,2,9),(1,4,8),(5,6,8),(0,1,5),(1,3,6),(0,2,3),(0,4,6),(2,4,5)] 618970167433062350145568780))))))
(.leaf [(1,2,9),(0,1,3),(0,2,4),(0,5,6),(2,3,5),(1,4,5),(1,6,8),(3,4,6)] 619876714079564377415749638)))
(.leaf [(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,8),(1,6,9),(2,3,9),(3,6,8)] 619876714079564376870486018)))
(.leaf [(0,1,2),(0,3,4),(0,5,6),(1,3,7),(2,5,7),(4,6,7),(1,6,8),(1,4,5),(2,4,8)] 619877747025104473035960384)))

theorem c6 : check 6 t6 (rY 6) (rN 6) = true := by decide +kernel

def t7 : Tree :=
 
(.orb 1 2 [[0,1,3,2,4,5,6,7,8,9],[0,1,4,2,3,5,6,7,8,9],[0,1,5,2,3,4,6,7,8,9],[0,1,6,2,3,4,5,7,8,9],[0,1,7,2,3,4,5,6,8,9],[0,2,3,1,4,5,6,7,8,9],[0,2,4,1,3,5,6,7,8,9],[0,2,5,1,3,4,6,7,8,9],[0,2,6,1,3,4,5,7,8,9],[0,2,7,1,3,4,5,6,8,9],[0,3,4,1,2,5,6,7,8,9],[0,3,5,1,2,4,6,7,8,9],[0,3,6,1,2,4,5,7,8,9],[0,3,7,1,2,4,5,6,8,9],[0,4,5,1,2,3,6,7,8,9],[0,4,6,1,2,3,5,7,8,9],[0,4,7,1,2,3,5,6,8,9],[0,5,6,1,2,3,4,7,8,9],[0,5,7,1,2,3,4,6,8,9],[0,6,7,1,2,3,4,5,8,9]]
(.orb 1 3 [[0,1,2,4,3,5,6,7,8,9],[0,1,2,5,3,4,6,7,8,9],[0,1,2,6,3,4,5,7,8,9],[0,1,2,7,3,4,5,6,8,9],[0,2,1,3,4,5,6,7,8,9],[0,2,1,4,3,5,6,7,8,9],[0,2,1,5,3,4,6,7,8,9],[0,2,1,6,3,4,5,7,8,9],[0,2,1,7,3,4,5,6,8,9]]
(.br 1 4
(.deg 1 0)
(.br 1 5
(.deg 1 0)
(.br 1 6
(.deg 1 0)
(.br 1 7
(.deg 1 0)
(.br 1 8
(.deg 1 0)
(.br 1 9
(.deg 1 0)
(.orb 4 5 [[0,1,2,3,4,6,5,7,8,9],[0,1,2,3,4,7,5,6,8,9],[0,1,2,3,5,6,4,7,8,9],[0,1,2,3,5,7,4,6,8,9],[0,1,2,3,6,7,4,5,8,9]]
(.orb 4 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,7,6,8,9]]
(.br 2 4
(.deg 4 0)
(.br 3 4
(.deg 4 0)
(.br 4 7
(.deg 4 0)
(.br 4 8
(.deg 4 0)
(.br 4 9
(.deg 4 0)
(.orb 2 3 [[0,4,5,6,1,2,3,7,8,9],[1,0,8,9,4,5,6,7,2,3]]
(.br 2 5
(.deg 2 0)
(.br 2 6
(.deg 2 0)
(.br 2 7
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.br 3 5
(.deg 3 0)
(.br 3 6
(.deg 3 0)
(.br 3 7
(.deg 3 0)
(.br 3 8
(.deg 3 0)
(.br 3 9
(.deg 3 0)
(.orb 5 6 [[4,1,2,3,0,8,9,7,5,6]]
(.br 5 7
(.deg 5 0)
(.br 5 8
(.deg 5 0)
(.br 5 9
(.deg 5 0)
(.br 6 7
(.deg 6 0)
(.br 6 8
(.deg 6 0)
(.br 6 9
(.deg 6 0)
(.leaf [(1,4,8),(1,5,9),(0,1,6),(2,5,8),(3,6,8),(3,4,9),(2,6,9)] 619876714007401229707231360)))))))
(.leaf [(0,1,5),(1,4,7),(1,8,9),(2,5,6),(0,3,6),(0,2,4),(3,4,8)] 619877747025069288655470784))))))))))))
(.orb 2 7 [[0,1,3,2,4,5,6,7,8,9],[0,4,5,6,1,2,3,7,8,9],[0,4,6,5,1,2,3,7,8,9],[1,0,8,9,4,5,6,7,2,3],[1,0,9,8,4,5,6,7,2,3]]
(.br 2 5
(.deg 2 0)
(.br 2 6
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.orb 5 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,4,6,5,7,8,9],[0,1,2,3,4,6,5,7,9,8]]
(.br 3 5
(.deg 5 0)
(.br 5 7
(.deg 5 0)
(.br 5 9
(.deg 5 0)
(.br 3 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.leaf [(0,3,5),(1,5,7),(0,4,7),(0,1,6),(2,5,6),(1,4,8),(2,3,4)] 618970905735768584226996336)))))))
(.leaf [(0,2,3),(0,1,4),(0,5,6),(1,5,8),(1,6,9),(2,5,9),(2,4,8)] 619876714079458824433025156))))))
(.orb 2 5 [[0,1,2,3,4,6,5,7,8,9],[4,1,2,3,0,8,9,7,5,6],[4,1,2,3,0,9,8,7,5,6],[0,1,3,2,4,5,6,7,8,9],[0,1,3,2,4,6,5,7,8,9],[4,1,3,2,0,8,9,7,5,6],[4,1,3,2,0,9,8,7,5,6],[1,4,5,6,0,8,9,7,2,3],[1,4,5,6,0,9,8,7,2,3],[1,4,6,5,0,8,9,7,2,3],[1,4,6,5,0,9,8,7,2,3]]
(.br 2 6
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.br 3 5
(.deg 5 0)
(.br 5 8
(.deg 5 0)
(.br 5 9
(.deg 5 0)
(.leaf [(0,2,6),(1,5,6),(0,1,4),(0,3,5),(1,7,8),(5,7,9),(2,3,4)] 619877747025069288630304960)))))))
(.leaf [(0,1,4),(0,2,3),(0,5,6),(1,5,7),(1,6,8),(2,5,8),(3,5,9),(3,6,7)] 619877747025069288663859392)))))))))
(.br 6 7
(.orb 2 4 [[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,6,7,4,5,8,9],[0,1,2,3,7,6,4,5,8,9],[0,1,3,2,4,5,6,7,8,9],[0,1,3,2,5,4,6,7,8,9],[0,1,3,2,6,7,4,5,8,9],[0,1,3,2,7,6,4,5,8,9],[1,0,8,9,4,5,6,7,2,3],[1,0,9,8,4,5,6,7,2,3],[1,0,8,9,5,4,6,7,2,3],[1,0,9,8,5,4,6,7,2,3],[1,0,8,9,6,7,4,5,2,3],[1,0,9,8,6,7,4,5,2,3],[1,0,8,9,7,6,4,5,2,3],[1,0,9,8,7,6,4,5,2,3]]
(.br 2 3
(.deg 2 0)
(.br 2 5
(.deg 2 0)
(.br 2 6
(.deg 2 0)
(.br 2 7
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.br 3 4
(.deg 4 0)
(.br 4 8
(.deg 4 0)
(.br 4 9
(.deg 4 0)
(.orb 3 6 [[0,1,2,3,4,5,7,6,8,9]]
(.br 3 5
(.deg 3 0)
(.br 3 7
(.deg 3 0)
(.br 3 8
(.deg 3 0)
(.br 3 9
(.deg 3 0)
(.br 6 8
(.deg 6 0)
(.br 6 9
(.deg 6 0)
(.leaf [(1,4,8),(1,6,9),(2,3,9),(2,6,8),(0,4,6),(3,4,7),(0,3,5)] 619877599451116698970669248)))))))
(.leaf [(1,4,8),(0,1,6),(1,5,7),(0,2,5),(2,3,7),(0,4,7),(3,4,6)] 619877599451116698970669248)))))))))))
(.leaf [(0,2,4),(2,5,6),(0,1,6),(3,4,6),(0,3,5),(1,4,8),(4,7,9)] 619877599451116698987446464))
(.orb 2 4 [[0,1,2,3,5,4,6,7,8,9],[0,1,3,2,4,5,6,7,8,9],[0,1,3,2,5,4,6,7,8,9],[1,0,8,9,4,5,6,7,2,3],[1,0,9,8,4,5,6,7,2,3],[1,0,8,9,5,4,6,7,2,3],[1,0,9,8,5,4,6,7,2,3]]
(.br 2 3
(.deg 2 0)
(.br 2 5
(.deg 2 0)
(.br 2 6
(.deg 2 0)
(.br 2 7
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.br 3 4
(.deg 4 0)
(.br 4 8
(.deg 4 0)
(.br 4 9
(.deg 4 0)
(.leaf [(1,4,8),(0,3,4),(4,6,7),(0,1,6),(1,5,7),(0,2,7),(2,5,6)] 619877747025069288647082176))))))))))
(.orb 2 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,3,2,4,5,6,7,8,9],[0,1,3,2,4,5,7,6,8,9],[1,0,8,9,4,5,6,7,2,3],[1,0,9,8,4,5,6,7,2,3],[1,0,8,9,4,5,7,6,2,3],[1,0,9,8,4,5,7,6,2,3]]
(.br 2 3
(.deg 2 0)
(.br 2 7
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.leaf [(1,4,8),(1,5,9),(2,5,8),(2,4,9),(0,2,3),(0,1,6),(0,4,7)] 618970168082178486812475440)))))
(.leaf [(0,2,4),(2,5,6),(3,4,6),(0,3,5),(0,1,6),(6,7,8),(1,4,8),(4,7,9)] 619877747025069288663859392)))))
(.orb 2 4 [[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,6,4,5,7,8,9],[0,1,2,3,7,4,5,6,8,9],[0,1,3,2,4,5,6,7,8,9],[0,1,3,2,5,4,6,7,8,9],[0,1,3,2,6,4,5,7,8,9],[0,1,3,2,7,4,5,6,8,9],[1,0,8,9,4,5,6,7,2,3],[1,0,9,8,4,5,6,7,2,3],[1,0,8,9,5,4,6,7,2,3],[1,0,9,8,5,4,6,7,2,3],[1,0,8,9,6,4,5,7,2,3],[1,0,9,8,6,4,5,7,2,3],[1,0,8,9,7,4,5,6,2,3],[1,0,9,8,7,4,5,6,2,3]]
(.br 2 3
(.deg 2 0)
(.br 2 5
(.deg 2 0)
(.br 2 6
(.deg 2 0)
(.br 2 7
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.orb 3 5 [[0,1,2,3,4,6,5,7,8,9],[0,1,2,3,4,7,5,6,8,9]]
(.br 3 4
(.deg 3 0)
(.br 3 6
(.deg 3 0)
(.br 3 7
(.deg 3 0)
(.br 3 8
(.deg 3 0)
(.br 3 9
(.deg 3 0)
(.leaf [(2,3,8),(0,2,5),(2,6,7),(0,3,6),(3,4,7),(0,1,4),(1,5,6)] 619877747025104438659432640))))))
(.orb 5 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,4,6,5,7,8,9],[0,1,2,3,4,6,5,7,9,8],[0,1,2,3,4,7,5,6,8,9],[0,1,2,3,4,7,5,6,9,8]]
(.br 3 8
(.deg 8 1)
(.br 4 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(1,8,9),(4,6,8),(2,3,8),(0,2,5),(2,6,7),(0,3,6),(1,5,6)] 619876714728047504428974240))))))
(.leaf [(1,5,8),(1,6,9),(0,1,4),(2,6,8),(2,5,9),(0,2,3),(0,5,6),(3,5,7)] 619877747025104473019171008)))))))))
(.leaf [(0,1,4),(0,2,5),(0,3,6),(2,4,6),(3,4,5),(4,7,8),(1,5,8),(1,6,7)] 619877747025104473035948224)))))))))
(.orb 3 4 [[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,6,4,5,7,8,9],[0,1,2,3,7,4,5,6,8,9],[0,1,2,4,5,3,6,7,8,9],[0,1,2,4,6,3,5,7,8,9],[0,1,2,4,7,3,5,6,8,9],[0,1,2,5,6,3,4,7,8,9],[0,1,2,5,7,3,4,6,8,9],[0,1,2,6,7,3,4,5,8,9]]
(.orb 3 5 [[0,1,2,3,4,6,5,7,8,9],[0,1,2,3,4,7,5,6,8,9],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,6,5,7,8,9],[0,1,2,4,3,7,5,6,8,9]]
(.br 3 6
(.deg 3 0)
(.br 3 7
(.deg 3 0)
(.br 3 8
(.deg 3 0)
(.br 3 9
(.deg 3 0)
(.br 6 7
(.orb 1 8 [[0,1,2,3,4,5,6,7,9,8],[0,2,1,3,4,5,6,7,8,9],[0,2,1,3,4,5,6,7,9,8]]
(.br 1 9
(.deg 1 0)
(.br 2 8
(.deg 8 3)
(.br 4 8
(.deg 8 2)
(.br 5 8
(.deg 8 2)
(.br 6 8
(.deg 8 2)
(.br 7 8
(.deg 8 2)
(.br 8 9
(.deg 8 2)
(.orb 4 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,7,6,8,9]]
(.br 4 5
(.deg 4 0)
(.br 4 7
(.deg 4 0)
(.br 4 9
(.deg 4 0)
(.br 5 6
(.deg 6 0)
(.br 6 9
(.deg 6 0)
(.leaf [(1,4,9),(0,1,5),(1,3,6),(0,2,6),(0,3,7),(2,3,8)] 618970019859039048388050950))))))
(.leaf [(1,3,9),(0,2,3),(3,6,8),(2,4,6),(4,7,8),(0,1,4),(0,5,6)] 618970019859109417132228614)))))))))
(.orb 4 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,7,6,8,9],[3,1,2,0,8,9,6,7,4,5],[3,1,2,0,9,8,6,7,4,5],[3,1,2,0,8,9,7,6,4,5],[3,1,2,0,9,8,7,6,4,5]]
(.br 4 5
(.deg 4 0)
(.br 4 7
(.deg 4 0)
(.br 4 8
(.deg 4 0)
(.br 4 9
(.deg 4 0)
(.br 5 6
(.deg 6 0)
(.br 6 8
(.deg 6 0)
(.br 6 9
(.deg 6 0)
(.leaf [(1,4,8),(2,4,9),(0,4,5),(1,5,6),(1,3,9),(0,1,7),(2,3,7)] 618970019859039048388313094))))))))
(.leaf [(0,1,4),(2,4,6),(0,3,6),(1,5,6),(0,2,5),(1,3,8),(1,7,9)] 619877599451151831819935936)))
(.orb 1 8 [[0,1,2,3,4,5,6,7,9,8],[0,2,1,3,4,5,6,7,8,9],[0,2,1,3,4,5,6,7,9,8]]
(.br 1 9
(.deg 1 0)
(.br 2 8
(.deg 8 3)
(.br 4 8
(.deg 8 2)
(.br 5 8
(.deg 8 2)
(.br 6 8
(.deg 8 2)
(.br 7 8
(.deg 8 2)
(.br 8 9
(.deg 8 2)
(.leaf [(0,1,4),(0,2,5),(1,3,9),(1,6,7),(0,3,6),(2,4,8),(2,3,7)] 618970167433062006808641542))))))))
(.orb 4 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,7,6,8,9],[3,1,2,0,8,9,6,7,4,5],[3,1,2,0,9,8,6,7,4,5],[3,1,2,0,8,9,7,6,4,5],[3,1,2,0,9,8,7,6,4,5]]
(.br 4 5
(.deg 4 0)
(.br 4 7
(.deg 4 0)
(.br 4 8
(.deg 4 0)
(.br 4 9
(.deg 4 0)
(.leaf [(0,1,5),(2,4,5),(0,4,7),(2,3,8),(0,2,6),(1,4,8),(1,3,9)] 618970167432991638064726022)))))
(.leaf [(0,1,4),(1,5,6),(0,2,5),(0,3,6),(1,3,8),(1,7,9),(2,3,7),(2,4,6)] 619877747025104421496348864))))))))
(.orb 5 6 [[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,6,7,5,8,9]]
(.orb 5 7 [[0,1,2,3,4,6,5,7,8,9]]
(.br 5 8
(.deg 5 0)
(.br 5 9
(.deg 5 0)
(.br 6 7
(.br 6 8
(.deg 6 0)
(.br 6 9
(.deg 6 0)
(.br 7 8
(.deg 7 0)
(.br 7 9
(.deg 7 0)
(.orb 1 8 [[0,1,2,3,4,5,6,7,9,8],[0,2,1,3,4,5,6,7,8,9],[0,2,1,3,4,5,6,7,9,8],[0,3,4,1,2,5,6,7,8,9],[0,3,4,1,2,5,6,7,9,8],[0,4,3,1,2,5,6,7,8,9],[0,4,3,1,2,5,6,7,9,8]]
(.br 1 9
(.deg 1 0)
(.br 2 8
(.deg 8 5)
(.br 3 8
(.deg 8 2)
(.br 4 8
(.deg 8 2)
(.br 8 9
(.deg 8 2)
(.leaf [(1,5,9),(6,8,9),(0,2,5),(3,5,8),(2,3,6),(0,1,3)] 618970019642936669378183174))))))
(.leaf [(0,1,5),(0,2,3),(0,4,6),(2,6,8),(1,3,6),(1,4,8),(1,7,9)] 618970019643535387248525336))))))
(.leaf [(0,1,5),(2,3,5),(0,3,6),(1,3,7),(1,4,6),(2,6,7),(0,2,4)] 618970167217487976924938264))))
(.leaf [(0,1,3),(1,4,5),(1,6,7),(2,3,6),(0,4,6),(2,4,7),(0,2,5),(3,5,7)] 618970905951237679050023008))
(.leaf [(0,1,3),(1,4,5),(1,6,7),(2,3,6),(3,5,7),(0,2,5),(0,4,6),(2,4,7)] 619877747025104455856087232)))
(.orb 1 8 [[0,1,2,3,4,5,6,7,9,8],[0,2,1,3,4,5,6,7,8,9],[0,2,1,3,4,5,6,7,9,8]]
(.br 1 9
(.deg 1 0)
(.leaf [(0,1,3),(1,4,5),(1,6,7),(0,2,4),(0,5,6),(2,3,6),(2,5,7),(3,4,7)] 618970167433062058348249094))
(.orb 3 8 [[0,1,2,3,4,5,6,7,9,8],[0,1,2,4,3,5,6,7,8,9],[0,1,2,4,3,5,6,7,9,8],[0,1,2,5,3,4,6,7,8,9],[0,1,2,5,3,4,6,7,9,8],[0,1,2,6,3,4,5,7,8,9],[0,1,2,6,3,4,5,7,9,8],[0,1,2,7,3,4,5,6,8,9],[0,1,2,7,3,4,5,6,9,8]]
(.br 4 8
(.deg 8 1)
(.br 5 8
(.deg 8 1)
(.br 6 8
(.deg 8 1)
(.br 7 8
(.deg 8 1)
(.br 8 9
(.deg 8 1)
(.leaf [(1,8,9),(2,4,8),(5,6,8),(0,2,5),(2,3,6),(0,1,3),(0,4,6),(1,6,7)] 619876714079564943797108872))))))
(.leaf [(0,1,3),(0,2,4),(0,5,6),(1,4,5),(1,6,8),(1,7,9),(3,4,8),(4,6,7),(2,3,6)] 619877747025104473035956416)))))
(.orb 1 8 [[0,1,2,3,4,5,6,7,9,8],[0,2,1,3,4,5,6,7,8,9],[0,2,1,3,4,5,6,7,9,8],[0,3,1,2,4,5,6,7,8,9],[0,3,1,2,4,5,6,7,9,8],[0,4,1,2,3,5,6,7,8,9],[0,4,1,2,3,5,6,7,9,8],[0,5,1,2,3,4,6,7,8,9],[0,5,1,2,3,4,6,7,9,8],[0,6,1,2,3,4,5,7,8,9],[0,6,1,2,3,4,5,7,9,8],[0,7,1,2,3,4,5,6,8,9],[0,7,1,2,3,4,5,6,9,8]]
(.br 1 9
(.leaf [(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,7),(2,4,6),(2,5,7),(3,6,7)] 619876714079564376869830786)
(.orb 2 9 [[0,1,3,2,4,5,6,7,8,9],[0,1,4,2,3,5,6,7,8,9],[0,1,5,2,3,4,6,7,8,9],[0,1,6,2,3,4,5,7,8,9],[0,1,7,2,3,4,5,6,8,9]]
(.br 3 9
(.deg 9 1)
(.br 4 9
(.deg 9 1)
(.br 5 9
(.deg 9 1)
(.br 6 9
(.deg 9 1)
(.br 7 9
(.deg 9 1)
(.br 8 9
(.deg 9 1)
(.br 2 8
(.deg 8 9)
(.br 3 8
(.deg 8 2)
(.br 4 8
(.deg 8 2)
(.br 5 8
(.deg 8 2)
(.br 6 8
(.deg 8 2)
(.br 7 8
(.deg 8 2)
(.leaf [(1,3,9),(4,5,9),(6,7,9),(0,1,4),(1,2,6),(1,5,7),(0,3,6),(0,2,5)] 618970167433062057811382278)))))))))))))
(.leaf [(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(1,7,9),(2,3,7),(2,6,9),(2,4,5)] 619876714079564376870355074)))
(.leaf [(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,8),(1,6,7),(2,4,6),(3,6,8),(2,3,7)] 619877747025104473035960512)))

theorem c7 : check 7 t7 (rY 7) (rN 7) = true := by decide +kernel

def t8 : Tree :=
 
(.orb 1 2 [[0,1,3,2,4,5,6,7,8,9],[0,1,4,2,3,5,6,7,8,9],[0,1,5,2,3,4,6,7,8,9],[0,1,6,2,3,4,5,7,8,9],[0,1,7,2,3,4,5,6,8,9],[0,1,8,2,3,4,5,6,7,9],[0,2,3,1,4,5,6,7,8,9],[0,2,4,1,3,5,6,7,8,9],[0,2,5,1,3,4,6,7,8,9],[0,2,6,1,3,4,5,7,8,9],[0,2,7,1,3,4,5,6,8,9],[0,2,8,1,3,4,5,6,7,9],[0,3,4,1,2,5,6,7,8,9],[0,3,5,1,2,4,6,7,8,9],[0,3,6,1,2,4,5,7,8,9],[0,3,7,1,2,4,5,6,8,9],[0,3,8,1,2,4,5,6,7,9],[0,4,5,1,2,3,6,7,8,9],[0,4,6,1,2,3,5,7,8,9],[0,4,7,1,2,3,5,6,8,9],[0,4,8,1,2,3,5,6,7,9],[0,5,6,1,2,3,4,7,8,9],[0,5,7,1,2,3,4,6,8,9],[0,5,8,1,2,3,4,6,7,9],[0,6,7,1,2,3,4,5,8,9],[0,6,8,1,2,3,4,5,7,9],[0,7,8,1,2,3,4,5,6,9]]
(.br 1 3
(.deg 1 0)
(.br 1 4
(.deg 1 0)
(.br 1 5
(.deg 1 0)
(.br 1 6
(.deg 1 0)
(.br 1 7
(.deg 1 0)
(.br 1 8
(.deg 1 0)
(.br 1 9
(.deg 1 0)
(.br 2 3
(.deg 2 0)
(.br 2 4
(.deg 2 0)
(.br 2 5
(.deg 2 0)
(.br 2 6
(.deg 2 0)
(.br 2 7
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.br 3 9
(.deg 9 1)
(.br 4 9
(.deg 9 1)
(.br 5 9
(.deg 9 1)
(.br 6 9
(.deg 9 1)
(.br 7 9
(.deg 9 1)
(.br 8 9
(.deg 9 1)
(.orb 3 4 [[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,6,4,5,7,8,9],[0,1,2,3,7,4,5,6,8,9],[0,1,2,3,8,4,5,6,7,9],[0,1,2,4,5,3,6,7,8,9],[0,1,2,4,6,3,5,7,8,9],[0,1,2,4,7,3,5,6,8,9],[0,1,2,4,8,3,5,6,7,9],[0,1,2,5,6,3,4,7,8,9],[0,1,2,5,7,3,4,6,8,9],[0,1,2,5,8,3,4,6,7,9],[0,1,2,6,7,3,4,5,8,9],[0,1,2,6,8,3,4,5,7,9],[0,1,2,7,8,3,4,5,6,9]]
(.br 3 5
(.deg 3 0)
(.br 3 6
(.deg 3 0)
(.br 3 7
(.deg 3 0)
(.br 3 8
(.deg 3 0)
(.br 4 5
(.deg 4 0)
(.br 4 6
(.deg 4 0)
(.br 4 7
(.deg 4 0)
(.br 4 8
(.deg 4 0)
(.leaf [(0,1,5),(2,3,5),(4,5,9),(0,3,6),(0,2,7),(0,4,8),(2,4,6),(1,4,7),(1,6,9)] 619877747025104455856087488)))))))))
(.leaf [(0,1,3),(0,2,4),(0,5,6),(0,7,8),(1,4,5),(1,6,7),(1,8,9),(3,4,7),(4,6,8)] 619877747025104473035956672))))))))))))))))))))))
(.leaf [(0,1,2),(0,3,4),(0,5,6),(0,7,8),(1,3,5),(1,4,7),(1,6,8),(2,3,8),(3,6,7),(2,4,6)] 619877747025104473035960768))

theorem c8 : check 8 t8 (rY 8) (rN 8) = true := by decide +kernel

def t9 : Tree :=
 
(.br 1 2
(.deg 1 0)
(.br 1 3
(.deg 1 0)
(.br 1 4
(.deg 1 0)
(.br 1 5
(.deg 1 0)
(.br 1 6
(.deg 1 0)
(.br 1 7
(.deg 1 0)
(.br 1 8
(.deg 1 0)
(.br 1 9
(.deg 1 0)
(.br 2 3
(.deg 2 0)
(.br 2 4
(.deg 2 0)
(.br 2 5
(.deg 2 0)
(.br 2 6
(.deg 2 0)
(.br 2 7
(.deg 2 0)
(.br 2 8
(.deg 2 0)
(.br 2 9
(.deg 2 0)
(.br 3 4
(.deg 3 0)
(.br 3 5
(.deg 3 0)
(.br 3 6
(.deg 3 0)
(.br 3 7
(.deg 3 0)
(.br 3 8
(.deg 3 0)
(.br 3 9
(.deg 3 0)
(.br 4 5
(.deg 4 0)
(.br 4 6
(.deg 4 0)
(.br 4 7
(.deg 4 0)
(.br 4 8
(.deg 4 0)
(.br 4 9
(.deg 4 0)
(.br 5 6
(.deg 5 0)
(.br 5 7
(.deg 5 0)
(.br 5 8
(.deg 5 0)
(.br 5 9
(.deg 5 0)
(.br 6 7
(.deg 6 0)
(.br 6 8
(.deg 6 0)
(.br 6 9
(.deg 6 0)
(.br 7 8
(.deg 7 0)
(.br 7 9
(.deg 7 0)
(.br 8 9
(.deg 8 0)
(.leaf [(0,1,2),(0,3,4),(0,5,6),(0,7,8),(1,3,5),(1,4,7),(1,6,8),(2,3,8),(3,6,7),(2,4,6)] 619877748105933164839464990)))))))))))))))))))))))))))))))))))))

theorem c9 : check 9 t9 (rY 9) (rN 9) = true := by decide +kernel


theorem good10 : ∀ (n : ℕ) (G : SimpleGraph F), G.edgeSet.ncard = n → Good G := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G hn
    have IH : ∀ G' : SimpleGraph F, G'.edgeSet.ncard < G.edgeSet.ncard → Good G' :=
      fun G' h => ih _ (hn ▸ h) G' rfl
    by_cases hE : ∃ v w, G.Adj v w
    · let S : Finset F := univ.filter (fun v => ∃ w, G.Adj v w)
      have hSne : S.Nonempty := by
        obtain ⟨v, w, h⟩ := hE
        exact ⟨v, by simpa [S] using ⟨w, h⟩⟩
      obtain ⟨v, hv, hmin⟩ := S.exists_min_image (fun v => {u | G.Adj v u}.ncard) hSne
      have hH : Hyp {u | G.Adj v u}.ncard G :=
        ⟨IH, fun x w hxw => hmin x (by simpa [S] using ⟨w, hxw⟩)⟩
      have hpos : 0 < {u | G.Adj v u}.ncard := by
        rw [Set.ncard_pos (Set.toFinite _)]
        obtain ⟨w, hw⟩ := (Finset.mem_filter.1 hv).2
        exact ⟨w, hw⟩
      have hle : {u | G.Adj v u}.ncard ≤ 9 := by
        have h1 : {u | G.Adj v u} ⊆ ((univ.erase v : Finset F) : Set F) := by
          intro u hu
          simpa using (hu : G.Adj v u).ne'
        have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
        rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _)] at h2
        simpa using h2
      generalize hD : {u | G.Adj v u}.ncard = D at hH hpos hle
      have hr := fun t h => root (t := t) h G hH v hD hle
      interval_cases D
      · exact hr _ c1
      · exact hr _ c2
      · exact hr _ c3
      · exact hr _ c4
      · exact hr _ c5
      · exact hr _ c6
      · exact hr _ c7
      · exact hr _ c8
      · exact hr _ c9
    · push Not at hE
      refine ⟨∅, ∅, by simp, by simp, by simp, ?_, by simp⟩
      intro t ht
      obtain ⟨a, b, c, hab, -⟩ := SimpleGraph.is3Clique_iff.1 ht
      exact absurd hab (hE a b)

end Tuza10

theorem OMA.solution : OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro V _ G hV
  intros
  classical
  obtain ⟨f⟩ : Nonempty (V ↪ Fin 10) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hV)
  exact (Tuza10.Good.of_map f (Tuza10.good10 _ (G.map f) rfl)).ineq
