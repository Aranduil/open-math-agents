import OMAReductions.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Zify

/-
Contractible edges in the residual Brandt lower bound.
Credit: @qtyan0721. AI-assisted (OpenAI Codex).
The parent split is by the host. Here we minimize over connected graphs
with bounded excess, so that arbitrary edge contractions are allowed.
The proof now settles the full range 8 times the red maximum degree
at most n for sufficiently large n. The remaining steps retain the
contraction data and the endpoint constraints.
The reservoir proof improves our PR #326004 and does not import it.
Up to n/12 use a fixed threshold. From n/12 to n/8 contract stars
to reduce the order of the minimal obstruction. Track the load by
four thresholds and prioritize the few rows with very little room.
-/
namespace OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1_H2_R3
open SimpleGraph Filter

/-- The subdivision case. The degree-two vertices are independent.
Their neighbours each obey the stronger external-degree bound. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop, ∀ C : SimpleGraph (Fin (2*n-1)),
  C.CliqueFree 3 → ¬ Nonempty (C →g cycleGraph 5) →
  ∀ D : ℕ, (∀ v, (C.neighborSet v).ncard ≤ D) → (∃ v, (C.neighborSet v).ncard = D) →
  n ≤ 2*D → D+2 ≤ n →
  ∀ (W : Type) [Fintype W] (J : SimpleGraph W), J.Connected →
  D < Fintype.card W → Fintype.card W ≤ n → J.edgeSet.ncard ≤ n + Fintype.card W + 1 →
  (∀ x, 2*n ≤ Fintype.card W + (J.neighborSet x).ncard * D) →
  (∀ x y, J.Adj x y →
    Fintype.card W + ((J.neighborSet x).ncard - 1) * D < 2*n-1 →
    2*n ≤ Fintype.card W + ((J.neighborSet y).ncard - 1) * D) →
  (∀ x y, J.Adj x y → ∃ f : W → Fin (2*n-1), f x = f y ∧
    (∀ a b, a ≠ x → b ≠ x → f a = f b → a = b) ∧
    ∀ a b, J.Adj a b → f a ≠ f b → Cᶜ.Adj (f a) (f b)) →
  (∀ x, 2 ≤ (J.neighborSet x).ncard) → (∃ x, (J.neighborSet x).ncard = 2) →
  (∀ x y, J.Adj x y → (J.neighborSet x).ncard = 2 → 3 ≤ (J.neighborSet y).ncard) →
  J.IsContained Cᶜ

/-- The remaining connected cores have minimum degree at least three.
For example when the order plus twice D is below 2n-1, vertices of
degree three must already be independent by the edge condition. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop, ∀ C : SimpleGraph (Fin (2*n-1)),
  C.CliqueFree 3 → ¬ Nonempty (C →g cycleGraph 5) →
  ∀ D : ℕ, (∀ v, (C.neighborSet v).ncard ≤ D) → (∃ v, (C.neighborSet v).ncard = D) →
  n < 8*D → D+2 ≤ n →
  ∀ (W : Type) [Fintype W] (J : SimpleGraph W), J.Connected →
  D < Fintype.card W → Fintype.card W ≤ n → J.edgeSet.ncard ≤ n + Fintype.card W + 1 →
  (∀ x, 2*n ≤ Fintype.card W + (J.neighborSet x).ncard * D) →
  (∀ x y, J.Adj x y →
    Fintype.card W + ((J.neighborSet x).ncard - 1) * D < 2*n-1 →
    2*n ≤ Fintype.card W + ((J.neighborSet y).ncard - 1) * D) →
  (∀ x y, J.Adj x y → ∃ f : W → Fin (2*n-1), f x = f y ∧
    (∀ a b, a ≠ x → b ≠ x → f a = f b → a = b) ∧
    ∀ a b, J.Adj a b → f a ≠ f b → Cᶜ.Adj (f a) (f b)) →
  (∀ x, 3 ≤ (J.neighborSet x).ncard) → J.IsContained Cᶜ

/-- A blue clique with one spare vertex suffices as soon as that vertex
can accommodate the neighbourhood of one guest vertex. -/
lemma one_outside {W V : Type} [Fintype W] [Fintype V] (J : SimpleGraph W)
    (B : SimpleGraph V) (Q : Finset V) (x : W) (y : V)
    (size : Q.card + 1 = Fintype.card W) (out : y ∉ Q)
    (cl : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → B.Adj a b)
    (R : Finset V) (sub : R ⊆ Q) (good : ∀ b ∈ R, B.Adj y b)
    (room : (J.neighborSet x).ncard ≤ R.card) : J.IsContained B := by
  classical
  let S := J.neighborFinset x
  have hs : Fintype.card ↥S ≤ Fintype.card ↥R := by
    rw [Fintype.card_coe, Fintype.card_coe]
    simpa [S, ← Set.ncard_coe_finset] using room
  let f : ↥S ↪ ↥R := (Fintype.equivFin ↥S).toEmbedding.trans
    ((Fin.castLEEmb hs).trans (Fintype.equivFin ↥R).symm.toEmbedding)
  let k (a : W) : V := if h : a ∈ S then (f ⟨a,h⟩).val else y
  have fmem (a : W) (ha : a ∈ S) : k a ∈ R := by
    simp only [k, dif_pos ha]
    exact (f ⟨a,ha⟩).property
  have kx : k x = y := by simp [k,S]
  have kn (a : W) (ha : a ∈ S) : k a ≠ y :=
    fun h => out (h ▸ sub (fmem a ha))
  have hi : Set.InjOn k (↑(insert x S : Finset W)) := by
    intro a ha b hb h
    simp only [Finset.mem_coe,Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact (kn b hb (h.symm.trans kx)).elim
    · exact (kn a ha (h.trans kx)).elim
    · simp only [k,dif_pos ha,dif_pos hb] at h
      exact congrArg Subtype.val (f.injective (Subtype.ext h))
  have hsub : (insert x S : Finset W).image k ⊆ insert y Q := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp [kx]
    exact Finset.mem_insert_of_mem (sub (fmem a ha))
  obtain ⟨g,hg⟩ := Finset.exists_equiv_extend_of_card_eq
    (show Fintype.card W = (insert y Q).card by rw [Finset.card_insert_of_notMem out,size]) hsub hi
  let t : W ↪ V := g.toEmbedding.trans (Function.Embedding.subtype _)
  have tx : t x = y := (hg x (Finset.mem_insert_self _ _)).trans kx
  have tq (a : W) (ha : a ≠ x) : t a ∈ Q := by
    have ht : t a ∈ insert y Q := (g a).property
    exact (Finset.mem_insert.mp ht).resolve_left (fun h => ha (t.injective (h.trans tx.symm)))
  have star (a : W) (ha : J.Adj x a) : B.Adj (t x) (t a) := by
    have m : a ∈ S := (mem_neighborFinset J _ _).mpr ha
    rw [tx, show t a = k a from hg a (Finset.mem_insert_of_mem m)]
    exact good _ (fmem _ m)
  refine isContained_iff_exists_le_comap.mpr ⟨t, ?_⟩
  intro a b ab
  by_cases ax : a = x
  · subst a; exact star b ab
  by_cases bx : b = x
  · subst b; exact (star a ab.symm).symm
  exact cl _ (tq a ax) _ (tq b bx) (t.injective.ne ab.ne)

/-- The endpoint D = n-1 is harmless. If no outside vertex sees four
blue neighbours in Q, every outside pair has a common red neighbour in Q. -/
lemma endpoint {n : ℕ} (hn : 8 ≤ n) (G : SimpleGraph (Fin n))
    (edges : G.edgeSet.ncard ≤ 2*n+1) (C : SimpleGraph (Fin (2*n-1)))
    (hc : C.CliqueFree 3) (v : Fin (2*n-1)) (hv : (C.neighborSet v).ncard + 1 = n) :
    G.IsContained Cᶜ := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨x, hx⟩ := G.exists_minimal_degree_vertex
  have small : (G.neighborSet x).ncard ≤ 4 := by
    have he : G.edgeFinset.card = G.edgeSet.ncard := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset]
    have hd : G.degree x * n ≤ 2 * G.edgeSet.ncard := calc
      _ = ∑ _ : Fin n, G.degree x := by simp [Nat.mul_comm]
      _ ≤ ∑ u : Fin n, G.degree u := Finset.sum_le_sum fun u _ => hx ▸ G.minDegree_le_degree u
      _ = _ := G.sum_degrees_eq_twice_card_edges.trans (by rw [he])
    have eq : (G.neighborSet x).ncard = G.degree x := by
      rw [← card_neighborFinset_eq_degree]
      simp [← Set.ncard_coe_finset]
    by_contra! big
    have := Nat.mul_le_mul_right n (show 5 ≤ G.degree x by omega)
    omega
  let Q := C.neighborFinset v
  have size : Q.card + 1 = n := by simpa [Q,← Set.ncard_coe_finset] using hv
  let R (a : Fin (2*n-1)) := Q.filter (fun b => ¬ C.Adj a b)
  by_cases ht : ∃ a, a ∉ Q ∧ 4 ≤ (R a).card
  · obtain ⟨a,ha,hr⟩ := ht
    apply one_outside G Cᶜ Q x a (by simpa using size) ha _ (R a)
      (Finset.filter_subset _ _) _ (small.trans hr)
    · intro i hi j hj ne
      exact (compl_adj C _ _).mpr ⟨ne,fun red => hc _
        (is3Clique_triple_iff.mpr ⟨(mem_neighborFinset C _ _).mp hi,
          (mem_neighborFinset C _ _).mp hj,red⟩)⟩
    · intro b hb
      obtain ⟨hbq,hbr⟩ := Finset.mem_filter.mp hb
      exact (compl_adj C _ _).mpr ⟨fun eq => ha (eq ▸ hbq), hbr⟩
  have few (a) (ha : a ∉ Q) : (R a).card < 4 :=
    lt_of_not_ge (fun h => ht ⟨a,ha,h⟩)
  have room : n ≤ Qᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin]; omega
  let f := Qᶜ.orderEmbOfCardLe room
  have out (i) : f i ∉ Q := Finset.mem_compl.mp (Qᶜ.orderEmbOfCardLe_mem room i)
  refine isContained_iff_exists_le_comap.mpr ⟨f.toEmbedding, ?_⟩
  intro i j ij
  have aux : (R (f i) ∪ R (f j)).card < Q.card := by
    have := Finset.card_union_le (R (f i)) (R (f j))
    have := few _ (out i)
    have := few _ (out j)
    omega
  obtain ⟨z,hz,no⟩ := Finset.exists_mem_notMem_of_card_lt_card aux
  have ai : C.Adj (f i) z := by
    by_contra h; exact no (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,h⟩))
  have aj : C.Adj (f j) z := by
    by_contra h; exact no (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,h⟩))
  exact (compl_adj C _ _).mpr ⟨f.injective.ne ij.ne,fun r => hc _
    (is3Clique_triple_iff.mpr ⟨ai.symm,aj.symm,r⟩)⟩

/-- Contract one edge. The cost in edges is at least one and the cost
in vertices is exactly one, even in the presence of common neighbours.
The output is a placement with exactly the specified collision. -/
lemma fold_edge {W V : Type} [Fintype W] (J : SimpleGraph W) (B : SimpleGraph V)
    (conn : J.Connected) {x y : W} (e : J.Adj x y)
    (ih : ∀ (U : Type) [Fintype U] (K : SimpleGraph U), K.Connected →
      Fintype.card U + 1 = Fintype.card W → K.edgeSet.ncard + 1 ≤ J.edgeSet.ncard →
      K.IsContained B) :
    ∃ f : W → V, f x = f y ∧
      (∀ a b, a ≠ x → b ≠ x → f a = f b → a = b) ∧
      (∀ a b, J.Adj a b → f a ≠ f b → B.Adj (f a) (f b)) := by
  classical
  let U := {w : W // w ≠ x}
  let p (a : W) : U := if h : a ≠ x then ⟨a,h⟩ else ⟨y,e.ne.symm⟩
  have px : p x = p y := by simp [p, e.ne.symm]
  have back (w : U) : p w.val = w := by simp [p,w.property]
  let S := J.edgeSet \ {s(x,y)}
  let K := fromEdgeSet (Sym2.map p '' S)
  have step (a b : W) (ab : J.Adj a b) (ne : p a ≠ p b) : K.Adj (p a) (p b) := by
    refine (fromEdgeSet_adj _).mpr ⟨⟨s(a,b), ⟨ab, ?_⟩, rfl⟩, ne⟩
    intro bad
    have eq := congrArg (Sym2.map p) (show s(a,b) = s(x,y) from bad)
    rw [Sym2.map_mk, Sym2.map_mk, px, Sym2.eq_iff] at eq
    rcases eq with h | h <;> exact ne (h.1.trans h.2.symm)
  have lift {a b : W} (q : J.Walk a b) : K.Reachable (p a) (p b) := by
    induction q with
    | nil => exact Reachable.rfl
    | @cons a b c ab _ rest =>
      by_cases h : p a = p b
      · rw [h]; exact rest
      exact (step a b ab h).reachable.trans rest
  have kc : K.Connected := by
    refine (connected_iff K).mpr ⟨?_, ⟨p y⟩⟩
    intro a b
    obtain ⟨q⟩ := conn a.val b.val
    simpa only [back] using lift q
  have edge : K.edgeSet.ncard + 1 ≤ J.edgeSet.ncard := by
    have hl : K.edgeSet ⊆ Sym2.map p '' S := by
      unfold K
      rw [edgeSet_fromEdgeSet]
      exact Set.sdiff_subset
    have bound : K.edgeSet.ncard ≤ S.ncard := (Set.ncard_le_ncard hl).trans
      (Set.ncard_image_le (f := Sym2.map p) (s := S))
    exact (Nat.add_le_add_right bound 1).trans_eq
      (Set.ncard_sdiff_singleton_add_one (show s(x,y) ∈ J.edgeSet from e))
  have size : Fintype.card U + 1 = Fintype.card W := by
    have pos := Fintype.card_pos_iff.mpr (show Nonempty W from ⟨x⟩)
    change Fintype.card {a // ¬ a = x} + 1 = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  obtain ⟨f,hf⟩ := isContained_iff_exists_le_comap.mp (ih U K kc size edge)
  refine ⟨fun a => f (p a), congrArg f px, ?_, ?_⟩
  · intro a b ha hb h
    have t := congrArg Subtype.val (f.injective h)
    simpa only [p, dif_pos ha, dif_pos hb] using t
  · intro a b h ne
    exact hf (step a b h (fun eq => ne (congrArg f eq)))

/-- Choose a fresh position for one end, optionally avoiding a position
already chosen for the other end. Only external neighbours matter. -/
lemma fresh {W V : Type} [Fintype W] [Fintype V]
    (J : SimpleGraph W) (C : SimpleGraph V) (f : W → V) {x y : W}
    (e : J.Adj x y) (same : f x = f y) (T : Finset V) (D : ℕ)
    (deg : ∀ v, (C.neighborSet v).ncard ≤ D)
    (room : Fintype.card W + ((J.neighborSet x).ncard - 1) * D + T.card ≤ Fintype.card V) :
    ∃ p, p ∉ T ∧ (∀ w, p ≠ f w) ∧
      ∀ w, w ≠ y → J.Adj x w → Cᶜ.Adj p (f w) := by
  classical
  let A := (Finset.univ.erase x).image f
  let L := (J.neighborFinset x).erase y
  let B := L.biUnion (fun w => C.neighborFinset (f w))
  have la : A.card ≤ Fintype.card W - 1 := by
    apply Finset.card_image_le.trans
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  have ll : L.card = (J.neighborSet x).ncard - 1 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset J x y).mpr e)]
    simp [← Set.ncard_coe_finset]
  have lb : B.card ≤ L.card * D := by
    apply Finset.card_biUnion_le_card_mul
    intro w _
    simpa [← Set.ncard_coe_finset] using deg (f w)
  have total : (A ∪ B ∪ T).card < (Finset.univ : Finset V).card := by
    have pos := Fintype.card_pos_iff.mpr (show Nonempty W from ⟨x⟩)
    have := Finset.card_union_le A B
    have := Finset.card_union_le (A ∪ B) T
    rw [ll] at lb
    rw [Finset.card_univ]
    omega
  obtain ⟨p,_,hp⟩ := Finset.exists_mem_notMem_of_card_lt_card total
  simp only [Finset.mem_union, not_or] at hp
  have free (w : W) : p ≠ f w := by
    intro h
    apply hp.1.1
    by_cases hw : w = x
    · exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨e.ne.symm,Finset.mem_univ _⟩,
        by rw [← same, ← hw, ← h]⟩
    exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hw,Finset.mem_univ _⟩, h.symm⟩
  refine ⟨p,hp.2,free,fun w ne adj => (compl_adj C _ _).mpr ⟨free w, fun red => ?_⟩⟩
  exact hp.1.2 (Finset.mem_biUnion.mpr ⟨w, Finset.mem_erase.mpr
    ⟨ne,(mem_neighborFinset J _ _).mpr adj⟩,(mem_neighborFinset C _ _).mpr red.symm⟩)

/-- Unfold a single collision. The red neighbourhood of the old image
is a blue clique, so two fresh positions and that image suffice. -/
lemma unfold_edge {W V : Type} (J : SimpleGraph W) (C : SimpleGraph V)
    (hc : C.CliqueFree 3) {x y : W} (e : J.Adj x y)
    (f : W → V) (same : f x = f y)
    (inj : ∀ a b, a ≠ x → b ≠ x → f a = f b → a = b)
    (blue : ∀ a b, J.Adj a b → f a ≠ f b → Cᶜ.Adj (f a) (f b))
    (p q : V) (pq : p ≠ q) (fp : ∀ w, p ≠ f w) (fq : ∀ w, q ≠ f w)
    (lp : ∀ w, w ≠ y → J.Adj x w → Cᶜ.Adj p (f w))
    (lq : ∀ w, w ≠ x → J.Adj y w → Cᶜ.Adj q (f w)) : J.IsContained Cᶜ := by
  classical
  have away (w : W) (a : w ≠ x) (b : w ≠ y) : f y ≠ f w :=
    fun h => b (inj _ _ e.ne.symm a h).symm
  have put (u v : V) (uv : Cᶜ.Adj u v)
      (hu : ∀ w, w ≠ x → w ≠ y → u ≠ f w)
      (hv : ∀ w, w ≠ x → w ≠ y → v ≠ f w)
      (ux : ∀ w, w ≠ x → w ≠ y → J.Adj x w → Cᶜ.Adj u (f w))
      (vy : ∀ w, w ≠ x → w ≠ y → J.Adj y w → Cᶜ.Adj v (f w)) :
      J.IsContained Cᶜ := by
    let g (a : W) := if a = x then u else if a = y then v else f a
    have one : Function.Injective g := by
      intro a b h
      dsimp [g] at h
      have uvne := uv.ne
      split_ifs at h <;> grind
    refine isContained_iff_exists_le_comap.mpr ⟨⟨g,one⟩, ?_⟩
    intro a b h
    change Cᶜ.Adj (g a) (g b)
    have gx (w : W) (hw : J.Adj x w) : Cᶜ.Adj u (g w) := by
      by_cases hy : w = y
      · simpa [g, hy, e.ne.symm] using uv
      simpa [g, hw.ne.symm, hy] using ux w hw.ne.symm hy hw
    have gy (w : W) (hw : J.Adj y w) : Cᶜ.Adj v (g w) := by
      by_cases hx : w = x
      · simpa [g, hx] using uv.symm
      simpa [g, hx, hw.ne.symm] using vy w hx hw.ne.symm hw
    by_cases ax : a = x
    · subst a; rw [show g x = u by simp [g]]; exact gx _ h
    by_cases ay : a = y
    · subst a; rw [show g y = v by simp [g,e.ne.symm]]; exact gy _ h
    by_cases bx : b = x
    · subst b; rw [show g x = u by simp [g]]; exact (gx _ h.symm).symm
    by_cases by' : b = y
    · subst b; rw [show g y = v by simp [g,e.ne.symm]]; exact (gy _ h.symm).symm
    simpa only [g, if_neg ax, if_neg ay, if_neg bx, if_neg by'] using
      blue a b h (fun he => h.ne (inj _ _ ax bx he))
  by_cases hp : C.Adj (f y) p
  · by_cases hq : C.Adj (f y) q
    · have h : Cᶜ.Adj p q := (compl_adj C _ _).mpr
        ⟨pq,fun red => hc _ (is3Clique_triple_iff.mpr ⟨hp,hq,red⟩)⟩
      exact put p q h (fun w _ _ => fp w) (fun w _ _ => fq w)
        (fun w _ b => lp w b) (fun w a _ => lq w a)
    exact put (f y) q ((compl_adj C _ _).mpr ⟨(fq y).symm,hq⟩)
      away (fun w _ _ => fq w) (fun w a b hw => by
        rw [← same]; exact blue _ _ hw (by rw [same]; exact away w a b)) (fun w a _ => lq w a)
  exact put p (f y) ((compl_adj C _ _).mpr ⟨fp y,fun r => hp r.symm⟩)
    (fun w _ _ => fp w) away (fun w _ b => lp w b) (fun w a b hw => blue _ _ hw (away w a b))

/-- One endpoint alone can be moved if its entire neighbourhood
does not have enough red capacity. -/
lemma single {W V : Type} [Fintype W] [Fintype V] (J : SimpleGraph W)
    (C : SimpleGraph V) {x y : W} (e : J.Adj x y) (D : ℕ)
    (deg : ∀ v, (C.neighborSet v).ncard ≤ D)
    (f : W → V) (same : f x = f y)
    (inj : ∀ a b, a ≠ x → b ≠ x → f a = f b → a = b)
    (blue : ∀ a b, J.Adj a b → f a ≠ f b → Cᶜ.Adj (f a) (f b))
    (room : Fintype.card W + (J.neighborSet x).ncard * D ≤ Fintype.card V) :
    J.IsContained Cᶜ := by
  classical
  have cap : (C.neighborFinset (f y)).card ≤ D := by
    simpa [← Set.ncard_coe_finset] using deg (f y)
  have pos := Set.ncard_sdiff_singleton_add_one (show y ∈ J.neighborSet x from e)
  rw [Set.ncard_sdiff_singleton_of_mem (show y ∈ J.neighborSet x from e)] at pos
  have m := congrArg (fun i => i * D) pos
  simp only [Nat.add_mul, one_mul] at m
  obtain ⟨p,hp,fp,lp⟩ := fresh J C f e same (C.neighborFinset (f y)) D deg (by omega)
  have ok (w : W) (hw : J.Adj x w) : Cᶜ.Adj p (f w) := by
    by_cases h : w = y
    · subst w
      exact (compl_adj C _ _).mpr ⟨fp _,fun r => hp ((mem_neighborFinset C _ _).mpr r.symm)⟩
    exact lp w h hw
  let g (a : W) := if a = x then p else f a
  have one : Function.Injective g := by
    intro a b h
    dsimp [g] at h
    split_ifs at h <;> grind
  refine isContained_iff_exists_le_comap.mpr ⟨⟨g,one⟩, ?_⟩
  intro a b ab
  change Cᶜ.Adj (g a) (g b)
  by_cases ax : a = x
  · subst a; simpa [g,ab.ne.symm] using ok _ ab
  by_cases bx : b = x
  · subst b; simpa [g,ab.ne] using (ok _ ab.symm).symm
  simpa only [g,if_neg ax,if_neg bx] using blue _ _ ab (fun h => ab.ne (inj _ _ ax bx h))

section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] (C : SimpleGraph V)

lemma double (A : Finset (Finset V)) (f : Finset V → Finset V) :
    ∑ v : V, (A.filter fun I => v ∈ f I).card = ∑ I ∈ A, (f I).card := by
  have h (S : Finset (Finset V)) (p : Finset V → Prop) [DecidablePred p] :
      (S.filter p).card = ∑ I ∈ S, if p I then 1 else 0 := by simp
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun I _ => by simp

/- Uniform independent sets in a triangle-free graph. The counting argument
is classical. See also the local estimates of Davies et al., Coloring
triangle-free graphs with local list sizes. -/
set_option maxHeartbeats 1200000 in
lemma count_bound (tri : C.CliqueFree 3) (d k : ℕ)
    (deg : ∀ v, (C.neighborFinset v).card ≤ d)
    (family : Finset (Finset V)) (free : Finset V → Finset V)
    (valid : ∀ I, I ∈ family ↔ ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)
    (available : ∀ I v, v ∈ free I ↔ ∀ y ∈ I, ¬ C.Adj v y)
    (sm : ∀ I ∈ family, I.card ≤ d) :
    Fintype.card V*k ≤ k*(2^k+1)*d + d*(2*d) := by
  let seen (v : V) := family.filter (fun I => v ∈ I)
  have toggle (v : V) :
      ((family).filter fun I => v ∈ free I).card ≤ 2*(seen v).card := by
    let S := (family).filter fun I => v ∈ free I
    have h : (S.filter fun I => v ∉ I).card ≤ (seen v).card := by
      apply card_le_card_of_injOn (fun I => insert v I)
      · intro I hI
        obtain ⟨s,_⟩ := mem_filter.mp hI
        obtain ⟨a,b⟩ := mem_filter.mp s
        have f := (available I v).mp b
        refine mem_filter.mpr ⟨(valid _).mpr ?_,mem_insert_self _ _⟩
        intro x hx y hy
        rcases mem_insert.mp hx with rfl|xm <;> rcases mem_insert.mp hy with rfl|ym
        · simp
        · exact f _ ym
        · exact fun e => f x xm e.symm
        · exact (valid _).mp a _ xm _ ym
      intro I hi J hj h
      simpa [(mem_filter.mp hi).2,(mem_filter.mp hj).2] using congrArg (fun T : Finset V => T.erase v) h
    have h' : (S.filter fun I => v ∈ I).card ≤ (seen v).card :=
      card_le_card fun I hi => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
    have t := card_filter_add_card_filter_not (s := S) (fun I => v ∈ I)
    change S.card ≤ _
    omega

  have local_bound (tri : C.CliqueFree 3) (v : V) (k : ℕ) :
      k*(family).card ≤ k*(2^k+1)*(seen v).card +
        ∑ I ∈ family, (C.neighborFinset v ∩ free I).card := by
    let N := C.neighborFinset v
    let score (I : Finset V) := (N ∩ free I).card
    let L := (family).filter fun I => score I < k
    let S := L.filter fun I => v ∉ I
    let f (I : Finset V) := insert v (I \ N)
    have mem (I) (hi : I ∈ S) : f I ∈ seen v := by
      have a := (valid I).mp (mem_filter.mp (mem_filter.mp hi).1).1
      refine mem_filter.mpr ⟨(valid _).mpr ?_,mem_insert_self _ _⟩
      intro x hx y hy
      rcases mem_insert.mp hx with rfl|xm <;> rcases mem_insert.mp hy with rfl|ym
      · simp
      · exact fun e => (mem_sdiff.mp ym).2 ((mem_neighborFinset C _ _).mpr e)
      · exact fun e => (mem_sdiff.mp xm).2 ((mem_neighborFinset C _ _).mpr e.symm)
      · exact a x (mem_sdiff.mp xm).1 y (mem_sdiff.mp ym).1
    have fiber (J) : (S.filter fun I => f I = J).card ≤ 2^k := by
      let A := S.filter fun I => f I = J
      by_cases empty : A = ∅
      · change A.card ≤ _; simp [empty]
      obtain ⟨I,hi⟩ := nonempty_iff_ne_empty.mpr empty
      have base (T) (ht : T ∈ A) : T \ N = J.erase v := by
        obtain ⟨s,e⟩ := mem_filter.mp ht
        have m : v ∉ T \ N := fun h => (mem_filter.mp s).2 (mem_sdiff.mp h).1
        rw [← e]
        simp [f,m]
      have le : A.card ≤ (N ∩ free I).powerset.card := by
        apply card_le_card_of_injOn (fun T => T ∩ N)
        · intro T ht
          apply mem_powerset.mpr
          intro x hx
          obtain ⟨tx,nx⟩ := mem_inter.mp hx
          refine mem_inter.mpr ⟨nx,(available _ _).mpr ?_⟩
          intro y iy e
          by_cases ny : y ∈ N
          · exact tri _ (is3Clique_triple_iff.mpr ⟨(mem_neighborFinset C _ _).mp nx,
              (mem_neighborFinset C _ _).mp ny,e⟩)
          have yt : y ∈ T \ N := by rw [base T ht,← base I hi]; exact mem_sdiff.mpr ⟨iy,ny⟩
          have ti := (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).1
          exact (valid T).mp ti x tx y (mem_sdiff.mp yt).1 e
        intro T ht U hu h
        have same := (base T ht).trans (base U hu).symm
        ext x
        by_cases hx : x ∈ N
        · simpa [hx] using (Finset.ext_iff.mp h x)
        · constructor
          · intro hxT
            exact (Finset.mem_sdiff.mp (show x ∈ U \ N by rw [← same]; exact mem_sdiff.mpr ⟨hxT,hx⟩)).1
          · intro hxU
            exact (Finset.mem_sdiff.mp (show x ∈ T \ N by rw [same]; exact mem_sdiff.mpr ⟨hxU,hx⟩)).1
      rw [card_powerset] at le
      exact le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
        (le_of_lt (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2))
    have bound : S.card ≤ (seen v).card * 2^k := by
      rw [card_eq_sum_card_fiberwise (f := f) (t := seen v) mem]
      exact (sum_le_sum (fun J _ => fiber J)).trans_eq (by simp)
    have h : (L.filter fun I => v ∈ I).card ≤ (seen v).card :=
      card_le_card fun I hi => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
    have l : L.card ≤ (seen v).card * (2^k+1) := by
      have a := card_filter_add_card_filter_not (s := L) (fun I => v ∈ I)
      change (L.filter fun I => v ∈ I).card + S.card = L.card at a
      rw [mul_add,mul_one]
      omega
    have g : k*(family).card ≤ k*L.card + ∑ I ∈ family, score I := by
      have z := sum_le_sum (s := family) (f := fun _ => k)
        (g := fun I => (if score I < k then k else 0) + score I)
        (by intro I _; split <;> omega)
      rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at z
      rw [mul_comm k,mul_comm k L.card]
      exact z
    refine g.trans (Nat.add_le_add_right ?_ _)
    exact (Nat.mul_le_mul_left k l).trans_eq (by ring)

  let A := family
  have ne : 0 < A.card := card_pos.mpr ⟨∅,(valid _).mpr (by simp)⟩
  have i : (∑ v, (seen v).card) ≤ A.card*d := calc
    _ = ∑ I ∈ A, I.card := double A (fun I => I)
    _ ≤ ∑ _I ∈ A, d := sum_le_sum sm
    _ = _ := by simp
  have av : (∑ I ∈ A, (free I).card) ≤ 2*(A.card*d) := by
    rw [← double]
    exact (sum_le_sum fun v _ => toggle v).trans (by rw [← mul_sum]; exact Nat.mul_le_mul_left _ i)
  have cr (S : Finset V) : ∑ v, (C.neighborFinset v ∩ S).card ≤ d*S.card := by
    have eq (v) : (C.neighborFinset v ∩ S).card =
        ∑ y ∈ S, if v ∈ C.neighborFinset y then 1 else 0 := by
      rw [sum_boole]; congr 1; ext y; simp [adj_comm,and_comm]
    simp_rw [eq]
    rw [sum_comm]
    refine le_trans (b := ∑ _b ∈ S, d) (sum_le_sum fun b _ => ?_) (by simp [mul_comm])
    rw [sum_boole]
    exact (card_le_card (show univ.filter (fun v => v ∈ C.neighborFinset b) ⊆
      C.neighborFinset b by exact fun a ha => (mem_filter.mp ha).2)).trans (deg b)
  have e := sum_le_sum (s := univ) (fun v _ => local_bound tri v k)
  rw [sum_const,smul_eq_mul,card_univ,sum_add_distrib,← mul_sum,
    sum_comm (t := family)] at e
  apply Nat.le_of_mul_le_mul_left _ ne
  calc
    _ = Fintype.card V*(k*(family).card) := by dsimp [A]; ring
    _ ≤ _ := e
    _ ≤ k*(2^k+1)*(A.card*d) + ∑ I ∈ A, d*(free I).card :=
      Nat.add_le_add (Nat.mul_le_mul_left _ i) (sum_le_sum fun I _ => cr (free I))
    _ ≤ k*(2^k+1)*(A.card*d) + d*(2*(A.card*d)) := by
      rw [← mul_sum]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ av) _
    _ = _ := by ring

theorem ramsey : ∀ᶠ n : ℕ in atTop, ∀ C : SimpleGraph (Fin (2*n-1)),
  C.CliqueFree 3 → (∀ y, (C.neighborSet y).ncard ^ 2 < 32*n) →
  ∃ Q : Finset (Fin (2*n-1)), (∀ b ∈ Q, ∀ c ∈ Q, ¬ C.Adj b c) ∧
    32*n ≤ Q.card ^ 2 ∧ 12*Q.card ≤ n := by
  filter_upwards [eventually_ge_atTop (2^160)] with n hn
  intro G tri deg
  let d := Nat.sqrt (32*n)
  have h1 : d^2 ≤ 32*n := Nat.sqrt_le' _
  have h2 : 32*n < (d+1)^2 := Nat.lt_succ_sqrt' _
  have large : 2^80 ≤ d := Nat.le_sqrt'.mpr (by norm_num at hn ⊢; omega)
  have room : 12*(d+1) ≤ n := by nlinarith
  let family := (univ : Finset (Finset (Fin (2*n-1)))).filter fun I =>
    ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y
  let free (I : Finset (Fin (2*n-1))) := univ.filter fun v => ∀ y ∈ I, ¬ G.Adj v y
  have valid (I) : I ∈ family ↔ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
    simp only [family,mem_filter,mem_univ,true_and]
  have available (I v) : v ∈ free I ↔ ∀ y ∈ I, ¬ G.Adj v y := by
    simp only [free,mem_filter,mem_univ,true_and]
  by_cases small : ∀ I ∈ family, I.card ≤ d
  · have bad := count_bound G tri d 64 (fun v => Nat.le_sqrt'.mpr (by
      simpa [← Set.ncard_coe_finset] using (deg v).le)) family free valid available small
    rw [Fintype.card_fin] at bad
    have prod : (2^64+1)*d*64 ≤ 32*n := by
      nlinarith [Nat.mul_le_mul_right d large]
    have sq : d*(2*d) ≤ 64*n := by nlinarith
    norm_num at bad prod hn
    omega
  push Not at small
  obtain ⟨I,mem,lt⟩ := small
  obtain ⟨Q,sub,sz⟩ := Finset.exists_subset_card_eq (show d+1 ≤ I.card by omega)
  exact ⟨Q,fun b hb c hc => (valid I).mp mem b (sub hb) c (sub hc),
    by rw [sz]; exact h2.le,by rw [sz]; exact room⟩

end

section
open Finset SimpleGraph
open scoped Classical
variable {W V : Type} [Fintype W] [Fintype V]

omit [Fintype V] in
lemma zero_in {S : Finset V} (w : V → ℕ) (h : ∑ b ∈ S, w b < S.card) :
    ∃ b ∈ S, w b = 0 := by
  by_contra! bad
  have := Finset.sum_le_sum (s := S) (f := fun _ => 1) (g := w)
    (fun b hb => Nat.one_le_iff_ne_zero.mpr (bad b hb))
  simp at this
  omega

/- A total-load version of Hall. The line cap is allowed to be larger
than half the size of the remaining square. -/
omit [Fintype V] in
lemma complete_inside (U : Finset W) (S : Finset V) (F : W → V → ℕ) {D : ℕ}
    (size : U.card = S.card) (row : ∀ a ∈ U, 2*(∑ b ∈ S, F a b) < D)
    (col : ∀ b ∈ S, 2*(∑ a ∈ U, F a b) < D)
    (mass : 4*(∑ a ∈ U, ∑ b ∈ S, F a b) + D*D ≤ 2*S.card*D) :
    ∃ f : ↥U → V, Function.Injective f ∧ ∀ a, f a ∈ S ∧ F a (f a) = 0 := by
  let T (a : ↥U) := S.filter fun b => F a b = 0
  have hall : ∀ A : Finset ↥U, A.card ≤ (A.biUnion T).card := by
    intro A
    by_contra! bad
    let B := S \ A.biUnion T
    have sub : A.biUnion T ⊆ S := by
      intro b hb
      obtain ⟨a,_,ht⟩ := mem_biUnion.mp hb
      exact (mem_filter.mp ht).1
    have sz : S.card < A.card + B.card := by
      have := card_sdiff_add_card_eq_card sub
      dsimp [B]
      omega
    have hb (b : V) (h : b ∈ B) : b ∈ S := (mem_sdiff.mp h).1
    have g (a : ↥U) (ha : a ∈ A) (b : V) (h : b ∈ B) : 1 ≤ F a b := by
      apply Nat.one_le_iff_ne_zero.mpr
      exact fun z => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hb b h,z⟩⟩)
    have c (b : V) (h : b ∈ B) : A.card ≤ ∑ a ∈ U, F a b := calc
      _ = ∑ _a ∈ A, 1 := by simp
      _ ≤ ∑ a ∈ A, F a b := sum_le_sum fun a ha => g a ha b h
      _ = ∑ a ∈ A.image Subtype.val, F a b :=
        (sum_image (f := fun a => F a b) Subtype.val_injective.injOn).symm
      _ ≤ _ := sum_le_sum_of_subset (by
        intro a ha; obtain ⟨u,_,rfl⟩ := mem_image.mp ha; exact u.property)
    have ta := card_le_univ A
    rw [Fintype.card_coe] at ta
    have ca : 2*A.card < D := by
      obtain ⟨b,h⟩ := card_pos.mp (show 0 < B.card by omega)
      have := c b h
      have := col b (hb b h)
      omega
    have cb : 2*B.card < D := by
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
      have r : B.card ≤ ∑ b ∈ S, F a b := calc
        _ = ∑ _b ∈ B, 1 := by simp
        _ ≤ ∑ b ∈ B, F a b := sum_le_sum (g a ha)
        _ ≤ _ := sum_le_sum_of_subset sdiff_subset
      have := row _ a.property
      omega
    have rect : A.card*B.card ≤ ∑ a ∈ U, ∑ b ∈ S, F a b := calc
      _ = ∑ _b ∈ B, A.card := by simp [mul_comm]
      _ ≤ ∑ b ∈ B, ∑ a ∈ U, F a b := sum_le_sum c
      _ ≤ ∑ b ∈ S, ∑ a ∈ U, F a b := sum_le_sum_of_subset sdiff_subset
      _ = _ := sum_comm
    have dp : 0 < D := by omega
    nlinarith only [mass,rect,Nat.mul_lt_mul_of_pos_right sz dp,

      Nat.mul_le_mul_left (D-2*A.card) cb.le, Nat.sub_add_cancel ca.le,
      congrArg (· * (2*B.card)) (Nat.sub_add_cancel ca.le),
      congrArg (· * D) (Nat.sub_add_cancel ca.le)]
  obtain ⟨f,hi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  exact ⟨f,hi,fun a => mem_filter.mp (hf a)⟩

omit [Fintype W] in
lemma pick_cost {U : Finset W} (w : W → ℕ) {k : ℕ}
    (hu : 0 < U.card) (h : ∑ a ∈ U, w a ≤ U.card*k) : ∃ a ∈ U, w a ≤ k := by
  by_contra! bad
  have := sum_lt_sum_of_nonempty (card_pos.mp hu) bad
  simp only [sum_const,smul_eq_mul] at this
  omega

lemma cross_sum (S : Finset V) (C : SimpleGraph V) (D : ℕ)
    (deg : ∀ y, (C.neighborFinset y).card ≤ D) :
    ∑ y : V, (S ∩ C.neighborFinset y).card ≤ S.card*D := by
  have eq (y : V) : (S ∩ C.neighborFinset y).card =
      ∑ b ∈ S, if y ∈ C.neighborFinset b then 1 else 0 := by
    rw [sum_boole]
    congr 1
    ext b
    simp [adj_comm]
  simp_rw [eq]
  rw [sum_comm]
  refine le_trans (b := ∑ _b ∈ S, D) (sum_le_sum fun b _ => ?_) (by simp)
  rw [sum_boole]
  exact (card_le_card (show univ.filter (fun y => y ∈ C.neighborFinset b) ⊆
    C.neighborFinset b by exact fun a ha => (mem_filter.mp ha).2)).trans (deg b)

/-- Charge each edge between a remaining and a placed vertex to both ends. -/
lemma boundary_score (J : SimpleGraph W) (U : Finset W) :
    ∑ x ∈ U, (J.degree x + (J.neighborFinset x \ U).card) ≤ ∑ x, J.degree x := by
  have eq (x : W) : (J.neighborFinset x \ U).card =
      ∑ y ∈ Uᶜ, if x ∈ J.neighborFinset y then 1 else 0 := by
    rw [sum_boole]
    congr 1
    ext y
    simp [adj_comm, and_comm]
  rw [sum_add_distrib]
  refine le_trans ?_ (sum_add_sum_compl U (fun x => J.degree x)).le
  refine Nat.add_le_add_left ?_ _
  simp_rw [eq]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [sum_boole,← card_neighborFinset_eq_degree]
  exact card_le_card (fun x hx => (mem_filter.mp hx).2)

lemma charge_step (J : SimpleGraph W) (U : Finset W) (x : W) (hx : x ∈ U)
    (D : ℕ) (F : W → V → ℕ) (y : V) (B : Finset V) (hb : B.card ≤ D)
    (old : ∀ a ∈ U, (∑ b, F a b) + U.card ≤ D*(J.neighborFinset a \ U).card + Fintype.card W) :
    ∀ a ∈ U.erase x, (∑ b, (F a b + (if a ∈ J.neighborFinset x ∧ b ∈ B then 1 else 0) +
        if b = y then 1 else 0)) + (U.erase x).card ≤
      D*(J.neighborFinset a \ U.erase x).card + Fintype.card W := by
  intro a ha
  have prev := old a (mem_erase.mp ha).2
  have := card_erase_add_one hx
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  by_cases e : a ∈ J.neighborFinset x
  · have eq : J.neighborFinset a \ U.erase x = insert x (J.neighborFinset a \ U) := by
      ext z
      by_cases az : z = x
      · subst z
        simp [show x ∈ J.neighborFinset a by simpa [adj_comm] using e]
      · simp [az]
    rw [eq,card_insert_of_notMem (by simp [hx]),mul_add,mul_one]
    simp only [e,true_and,sum_boole,Nat.cast_id]
    have h : (univ.filter fun b => b ∈ B).card ≤ D :=
      (card_le_card (fun b hb => (mem_filter.mp hb).2) :
        (univ.filter fun b => b ∈ B).card ≤ B.card).trans hb
    omega
  · have h : D*(J.neighborFinset a \ U).card ≤ D*(J.neighborFinset a \ U.erase x).card :=
      Nat.mul_le_mul_left _ (card_le_card (sdiff_subset_sdiff (by rfl) (erase_subset _ _)))
    simp only [e,false_and,if_false,sum_const_zero]
    omega

lemma outside_bounds {n D q d j g Y : ℕ}
    (big : 12*D ≤ n) (scale : 32*n ≤ D*D) (dp : 0 < D)
    (wide : 129*D ≤ 200*q) (cap : q ≤ D)
    (low : 19*n ≤ 10*D*d)
    (score : 5*q*(d+j) ≤ 11*n)
    (free : 19*n ≤ 10*Y+10*D*j) (split : g+j=d) :
    50*g ≤ 7*D ∧ 50*q ≤ 7*Y ∧ 6*g*q ≤ 7*Y := by
  have le : 7*D ≤ 12*q := by omega
  have cg : 50*g ≤ 7*D := by
    apply Nat.le_of_mul_le_mul_left _ dp
    nlinarith only [score,scale,Nat.mul_le_mul_right g wide,Nat.zero_le (q*j),
      Nat.mul_le_mul_left q (show g ≤ d by omega)]
  have lhs : 38*n*q ≤ 10*Y*q + 22*n*D := by
    nlinarith only [Nat.mul_le_mul_right q low, Nat.mul_le_mul_right q free,
      Nat.mul_le_mul_left D score]
  have hy : 50*q ≤ 7*Y := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q by omega)
    have lin : 38*(12*D)*q + 22*n*D ≤ 38*n*q + 22*(12*D)*D := by
      have h := Nat.sub_add_cancel (show 22*D ≤ 38*q by omega)
      nlinarith only [Nat.mul_le_mul_left (38*q-22*D) big,
        congrArg (· * n) h, congrArg (· * (12*D)) h]
    have par : 200*q*q+129*D*D ≤ 329*q*D := by
      nlinarith [Nat.mul_le_mul_left (D-q) wide,
        congrArg (· * D) (Nat.sub_add_cancel cap),congrArg (· * q) (Nat.sub_add_cancel cap)]
    nlinarith only [lin,lhs,par,Nat.mul_le_mul_left D wide]
  refine ⟨cg,hy,?_⟩
  nlinarith only [free,score,congrArg (q * ·) split,Nat.mul_le_mul_right j le,
    Nat.zero_le n]

lemma outside (J : SimpleGraph W) (C : SimpleGraph V) (U : Finset W)
    (S : Finset V) (F : W → V → ℕ) {n D : ℕ}
    (size : Fintype.card V = 2*n-1) (big : 12*D ≤ n)
    (scale : 32*n ≤ D*D) (dp : 0 < D) (cap : S.card ≤ D)
    (deg : ∀ y, (C.neighborFinset y).card ≤ D)
    (low : ∀ x, 19*n ≤ 10*D*J.degree x)
    (small : 10*Fintype.card W ≤ n)
    (total : 5*(∑ a, J.degree a) ≤ 11*n)
    (old : ∀ a ∈ U, (∑ b, F a b) + U.card ≤ D*(J.neighborFinset a \ U).card + Fintype.card W)
    (wide : 129*D ≤ 200*S.card) (lt : S.card < U.card) :
    ∃ x ∈ U, ∃ y, y ∉ S ∧ F x y = 0 ∧
      50*(U ∩ J.neighborFinset x).card ≤ 7*D ∧ 50*(S ∩ C.neighborFinset y).card ≤ 7*D ∧
      6*(U ∩ J.neighborFinset x).card*(S ∩ C.neighborFinset y).card ≤ 7*D := by
  have av : ∑ x ∈ U, 5*S.card*(J.degree x+(J.neighborFinset x \ U).card) ≤ U.card*(11*n) := by
    rw [← mul_sum,mul_comm 5,mul_assoc]
    exact Nat.mul_le_mul lt.le ((Nat.mul_le_mul_left 5 (boundary_score J U)).trans total)
  obtain ⟨x,hx,score⟩ := pick_cost _ (by omega) av
  let B := univ.filter fun y => F x y ≠ 0
  have hb : B.card ≤ ∑ y, F x y := by
    unfold B
    have h := sum_le_sum (s := univ) (f := fun y => if F x y ≠ 0 then 1 else 0)
      (g := F x) (by intro y _; split <;> omega)
    simpa only [sum_boole,Nat.cast_id] using h
  let Y := (S ∪ B)ᶜ
  have room : 19*n ≤ 10*Y.card + 10*D*(J.neighborFinset x \ U).card := by
    dsimp [Y]
    rw [card_compl, size,mul_assoc 10]
    have := card_union_le S B
    have := old x hx
    omega
  have split : (U ∩ J.neighborFinset x).card + (J.neighborFinset x \ U).card = J.degree x := by
    rw [inter_comm,add_comm,card_sdiff_add_card_inter,card_neighborFinset_eq_degree]
  obtain ⟨cx,cy,prod⟩ := outside_bounds big scale dp wide cap (low x) score room split
  have av' : ∑ y ∈ Y, Y.card * (S ∩ C.neighborFinset y).card ≤ Y.card * (S.card*D) := by
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (subset_univ Y)).trans (cross_sum S C D deg))
  have pos : 0 < Y.card := by omega
  obtain ⟨y,hy,l⟩ := pick_cost _ pos av'
  obtain ⟨a,b⟩ := not_or.mp (mt mem_union.mpr (mem_compl.mp hy))
  have z : F x y = 0 := by simpa [B] using b
  refine ⟨x,hx,y,a,z,cx,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ pos
    nlinarith only [l,Nat.mul_le_mul_right D cy]
  · apply Nat.le_of_mul_le_mul_left _ pos
    nlinarith only [Nat.mul_le_mul_left (U ∩ J.neighborFinset x).card l,
      Nat.mul_le_mul_right D prod]

omit [Fintype W] [Fintype V] in
lemma inc_cost (U : Finset W) (S : Finset V) (A : Finset W) (B : Finset V)
    (F : W → V → ℕ) :
    (∑ a ∈ U, ∑ b ∈ S, (F a b + if a ∈ A ∧ b ∈ B then 1 else 0)) ≤
      (∑ a ∈ U, ∑ b ∈ S, F a b) + (U ∩ A).card * (S ∩ B).card := by
  have eq (a : W) : (∑ b ∈ S, (F a b + if a ∈ A ∧ b ∈ B then 1 else 0)) =
      (∑ b ∈ S, F a b) + if a ∈ A then (S ∩ B).card else 0 := by
    by_cases ha : a ∈ A
    · simp only [ha,true_and,if_true,sum_add_distrib,sum_boole]
      congr 2
    simp [ha]
  simp_rw [eq]
  rw [sum_add_distrib]
  apply Nat.add_le_add_left
  rw [← sum_filter, sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_card (fun a ha => mem_inter.mpr (mem_filter.mp ha)))

omit [Fintype W] [Fintype V] in
lemma inc_line (S : Finset V) (A : Finset W) (B : Finset V) (F : W → V → ℕ)
    (a : W) :
    (∑ b ∈ S, (F a b + if a ∈ A ∧ b ∈ B then 1 else 0)) ≤
      (∑ b ∈ S, F a b) + (S ∩ B).card := by
  rw [sum_add_distrib, sum_boole]
  exact Nat.add_le_add_left (card_le_card (by
    intro v h
    obtain ⟨a,_,b⟩ := mem_filter.mp h
    exact mem_inter.mpr ⟨a,b⟩)) _

omit [Fintype W] [Fintype V] in
lemma pay (F : W → V → ℕ) (U : Finset W) (S : Finset V) (x : W) (y : V) (D : ℕ)
    (hx : x ∈ U) (hy : y ∈ S)
    (high : D ≤ 2*(∑ b ∈ S, F x b) ∨ D ≤ 2*(∑ a ∈ U, F a y)) :
    2*(∑ a ∈ U.erase x, ∑ b ∈ S.erase y, F a b) + D ≤
      2*(∑ a ∈ U, ∑ b ∈ S, F a b) := by
  rcases high with r | c
  · have h : (∑ a ∈ U.erase x, ∑ b ∈ S.erase y, F a b) ≤ ∑ a ∈ U.erase x, ∑ b ∈ S, F a b :=
      sum_le_sum fun a _ => sum_le_sum_of_subset (erase_subset _ _)
    rw [← sum_erase_add U (fun a => ∑ b ∈ S, F a b) hx]
    omega
  · rw [sum_comm, sum_comm (s := U)]
    have h : (∑ b ∈ S.erase y, ∑ a ∈ U.erase x, F a b) ≤ ∑ b ∈ S.erase y, ∑ a ∈ U, F a b :=
      sum_le_sum fun b _ => sum_le_sum_of_subset (erase_subset _ _)
    rw [← sum_erase_add S (fun b => ∑ a ∈ U, F a b) hy]
    omega

lemma choose_cell (J : SimpleGraph W) (C : SimpleGraph V) (U : Finset W)
    (S : Finset V) (F : W → V → ℕ) {n D : ℕ}
    (size : Fintype.card V = 2*n-1) (big : 12*D ≤ n)
    (scale : 32*n ≤ D*D) (dp : 0 < D) (cap : S.card ≤ D)
    (deg : ∀ y, (C.neighborFinset y).card ≤ D)
    (low : ∀ x, 19*n ≤ 10*D*J.degree x)
    (few : 10*Fintype.card W ≤ n)
    (total : 5*(∑ a, J.degree a) ≤ 11*n)
    (old : ∀ a ∈ U, (∑ b, F a b) + U.card ≤ D*(J.neighborFinset a \ U).card + Fintype.card W)
    (wide : 129*D ≤ 200*S.card) (le : S.card ≤ U.card)
    (row : ∀ a ∈ U, 25*(∑ b ∈ S, F a b) ≤ 16*D)
    (col : ∀ b ∈ S, 25*(∑ a ∈ U, F a b) ≤ 16*D)
    (unfinished : ¬ (U.card = S.card ∧ (∀ a ∈ U, 2*(∑ b ∈ S, F a b) < D) ∧
      (∀ b ∈ S, 2*(∑ a ∈ U, F a b) < D))) :
    ∃ x ∈ U, ∃ y, F x y = 0 ∧
      ((y ∈ S ∧ (D ≤ 2*(∑ b ∈ S, F x b) ∨ D ≤ 2*(∑ a ∈ U, F a y))) ∨
       (y ∉ S ∧ S.card < U.card ∧ (∀ a ∈ U, 2*(∑ b ∈ S, F a b) < D) ∧
       (∀ b ∈ S, 2*(∑ a ∈ U, F a b) < D) ∧ 50*(U ∩ J.neighborFinset x).card ≤ 7*D ∧
       50*(S ∩ C.neighborFinset y).card ≤ 7*D ∧
       6*(U ∩ J.neighborFinset x).card*(S ∩ C.neighborFinset y).card ≤ 7*D)) := by
  by_cases r : ∀ a ∈ U, 2*(∑ b ∈ S, F a b) < D
  · by_cases c : ∀ b ∈ S, 2*(∑ a ∈ U, F a b) < D
    · have lt : S.card < U.card := lt_of_le_of_ne le fun eq => unfinished ⟨eq.symm,r,c⟩
      obtain ⟨x,hx,y,hy,z,p,q,f⟩ := outside J C U S F size big scale dp cap deg low
        few total old wide lt
      exact ⟨x,hx,y,z,.inr ⟨hy,lt,r,c,p,q,f⟩⟩
    push Not at c
    obtain ⟨y,hy,l⟩ := c
    obtain ⟨x,hx,z⟩ := zero_in (S := U) (fun a => F a y) (by have := col _ hy; omega)
    exact ⟨x,hx,y,z,.inl ⟨hy,.inr l⟩⟩
  push Not at r
  obtain ⟨x,hx,l⟩ := r
  obtain ⟨y,hy,z⟩ := zero_in (S := S) (F x) (by have := row _ hx; omega)
  exact ⟨x,hx,y,z,.inl ⟨hy,.inl l⟩⟩

lemma reservoir (J : SimpleGraph W) (C : SimpleGraph V) {n D k : ℕ}
    (size : Fintype.card V = 2*n-1) (big : 12*D ≤ n)
    (scale : 32*n ≤ D*D) (dp : 0 < D) (gap : 125*k ≤ 19*D)
    (deg : ∀ y, (C.neighborFinset y).card ≤ D)
    (low : ∀ x, 19*n ≤ 10*D*J.degree x)
    (few : 10*Fintype.card W ≤ n)
    (total : 5*(∑ a, J.degree a) ≤ 11*n)
    (m : ℕ) (U : Finset W) (S : Finset V) (F : W → V → ℕ) (t : ℕ)
    (hu : U.card = m) (le : S.card ≤ U.card) (cap : S.card ≤ D)
    (bal : U.card + t = S.card + k)
    (cl : ∀ b ∈ S, ∀ c ∈ S, ¬ C.Adj b c)
    (mass : 6*(∑ a ∈ U, ∑ b ∈ S, F a b) + 3*(D-S.card)*D ≤ 7*t*D)
    (old : ∀ a ∈ U, (∑ b, F a b) + U.card ≤ D*(J.neighborFinset a \ U).card + Fintype.card W)
    (row : ∀ a ∈ U, 25*(∑ b ∈ S, F a b) ≤ 16*D)
    (col : ∀ b ∈ S, 25*(∑ a ∈ U, F a b) ≤ 16*D) :
    ∃ f : W → V, (∀ a ∈ U, F a (f a) = 0) ∧ Set.InjOn f (↑U) ∧
      ∀ a ∈ U, ∀ b ∈ U, J.Adj a b → ¬ C.Adj (f a) (f b) := by
  induction m using Nat.strong_induction_on generalizing U S F t with
  | _ m ih =>
    have wide : 129*D ≤ 200*S.card := by
      have h : 3*(D-S.card) ≤ 7*t := Nat.le_of_mul_le_mul_right (by omega) dp
      omega
    by_cases endgame : U.card = S.card ∧ (∀ a ∈ U, 2*(∑ b ∈ S, F a b) < D) ∧
      (∀ b ∈ S, 2*(∑ a ∈ U, F a b) < D)
    · obtain ⟨sz,r,c⟩ := endgame
      have hm : 4*(∑ a ∈ U, ∑ b ∈ S, F a b) + D*D ≤ 2*S.card*D := by
        have hh := Nat.mul_le_mul_right D (show 14*t ≤ 3*D by omega)
        nlinarith only [mass, hh, congrArg (· * D) (Nat.sub_add_cancel cap)]
      obtain ⟨g,gi,gok⟩ := complete_inside U S F sz r c hm
      obtain ⟨v,_⟩ := card_pos.mp (show S.card > 0 by omega)
      let f (a : W) := if h : a ∈ U then g ⟨a,h⟩ else v
      have ok (a : W) (h : a ∈ U) : f a ∈ S ∧ F a (f a) = 0 := by
        simp only [f,dif_pos h]
        exact gok ⟨a,h⟩
      refine ⟨f,fun a ha => (ok a ha).2,?_, fun a ha b hb _ => cl _ (ok a ha).1 _ (ok b hb).1⟩
      intro a ha b hb eq
      change a ∈ U at ha
      change b ∈ U at hb
      simp only [f,dif_pos ha,dif_pos hb] at eq
      exact congrArg Subtype.val (gi eq)
    obtain ⟨x,hx,y,z,hcase⟩ := choose_cell J C U S F size big scale dp cap deg low
      few total old wide le row col endgame
    let A := J.neighborFinset x
    let B := C.neighborFinset y
    let G (a : W) (b : V) := F a b + (if a ∈ A ∧ b ∈ B then 1 else 0)
    let H (a : W) (b : V) := G a b + if b = y then 1 else 0
    let T := U.erase x
    let R := S.erase y
    let u := if y ∈ S then t else t+1
    have sub : T ⊆ U := erase_subset _ _
    have sr : R ⊆ S := erase_subset _ _
    have cnt : T.card + 1 = U.card := card_erase_add_one hx
    have sz : R.card ≤ T.card ∧ T.card + u = R.card+k := by
      dsimp [R,u]
      rcases hcase with h|h
      · rw [card_erase_of_mem h.1,if_pos h.1]; omega
      · rw [erase_eq_of_notMem h.1,if_neg h.1]; omega
    have small : R.card ≤ D := (card_le_card sr).trans cap
    have tot := charge_step J U x hx D F y B (deg _) old
    have split (b) (hb : b ∈ R) (a) : H a b = G a b := by
      simp [H,(mem_erase.mp hb).1]
    have upd : 6*(∑ a ∈ T, ∑ b ∈ R, H a b) + 3*(D-R.card)*D ≤ 7*u*D ∧
        (∀ a ∈ T, 25*(∑ b ∈ R, H a b) ≤ 16*D) ∧
        (∀ b ∈ R, 25*(∑ a ∈ T, H a b) ≤ 16*D) := by
      rcases hcase with h|h
      · obtain ⟨hy,high⟩ := h
        have eq (a) (b) (hb : b ∈ R) : H a b = F a b := by
          rw [split b hb]
          have nb : b ∉ B := fun hb' => cl _ hy _ (sr hb) ((mem_neighborFinset C _ _).mp hb')
          simp [G,nb]
        refine ⟨?_,?_,?_⟩
        · have he : (∑ a ∈ T, ∑ b ∈ R, H a b) = ∑ a ∈ T, ∑ b ∈ R, F a b :=
            sum_congr rfl fun a _ => sum_congr rfl (eq a)
          rw [he, show u = t by simp [u,hy]]
          have pp := pay F U S x y D hx hy high
          have hh : (D-R.card)*D = (D-S.card)*D + D := by
            rw [show D-R.card = D-S.card+1 by
              have : R.card + 1 = S.card := card_erase_add_one hy
              omega,add_mul,one_mul]
          rw [mul_assoc 3,hh]
          rw [mul_assoc 3] at mass
          change 2*(∑ a ∈ T, ∑ b ∈ R, F a b) + D ≤ _ at pp
          omega
        · intro a ha
          rw [sum_congr rfl (eq a)]
          exact (Nat.mul_le_mul_left 25 (sum_le_sum_of_subset sr)).trans (row _ (sub ha))
        · intro b hb
          rw [sum_congr rfl (fun a _ => eq a b hb)]
          exact (Nat.mul_le_mul_left 25 (sum_le_sum_of_subset sub)).trans (col _ (sr hb))
      · obtain ⟨hy,_,r,c,da,db,prod⟩ := h
        have rs : R = S := erase_eq_of_notMem hy
        have hG (b) (hb : b ∈ S) (a) : H a b = G a b := split b (rs.symm ▸ hb) a
        change 50*(U ∩ A).card ≤ 7*D at da
        change 50*(S ∩ B).card ≤ 7*D at db
        rw [rs]
        refine ⟨?_,?_,?_⟩
        · have he : (∑ a ∈ T, ∑ b ∈ S, H a b) = ∑ a ∈ T, ∑ b ∈ S, G a b :=
            sum_congr rfl fun a _ => sum_congr rfl (fun b hb => hG b hb a)
          rw [he, show u = t+1 by simp [u,hy],mul_add,mul_one,add_mul]
          have ii : (∑ a ∈ T, ∑ b ∈ S, G a b) ≤
              (∑ a ∈ U, ∑ b ∈ S, F a b) + (U ∩ A).card*(S ∩ B).card :=
            (sum_le_sum_of_subset sub).trans (inc_cost U S A B F)
          change 6*(U ∩ A).card*(S ∩ B).card ≤ 7*D at prod
          rw [mul_assoc] at prod
          omega
        · intro a ha
          rw [sum_congr rfl (fun b hb => hG b hb a)]
          have ii : S.sum (G a) ≤ (∑ b ∈ S, F a b) + (S ∩ B).card := inc_line S A B F a
          have := r a (sub ha)
          omega
        · intro b hb
          rw [sum_congr rfl (fun a _ => hG b hb a)]
          have ii : (∑ a ∈ T, G a b) ≤ (∑ a ∈ U, F a b) + (U ∩ A).card := by
            dsimp [G]
            rw [sum_add_distrib,sum_boole]
            exact Nat.add_le_add (sum_le_sum_of_subset sub) (card_le_card fun a ha =>
              mem_inter.mpr ⟨sub (mem_filter.mp ha).1,(mem_filter.mp ha).2.1⟩)
          have := c b hb
          omega
    obtain ⟨f,hf,fi,fb⟩ := ih T.card (by omega) T R H u rfl sz.1 small sz.2
      (fun _ ha _ hb => cl _ (sr ha) _ (sr hb)) upd.1 tot upd.2.1 upd.2.2
    let g (a) := if a = x then y else f a
    have rest (a) (ha : a ∈ T) :
        F a (g a) = 0 ∧ g a ≠ y ∧ (J.Adj x a → ¬ C.Adj y (g a)) := by
      have hg : g a = f a := if_neg (mem_erase.mp ha).1
      rw [hg]
      have hz := hf a ha
      simp only [H,G,A,B,mem_neighborFinset] at hz
      split_ifs at hz; grind
    refine ⟨g,?_,?_,?_⟩
    · intro a ha
      by_cases e : a = x
      · simpa [g,e] using z
      exact (rest _ (mem_erase.mpr ⟨e,ha⟩)).1
    · intro a ha b hb eq
      by_cases ax : a = x
      · by_contra ne
        subst a
        exact (rest b (mem_erase.mpr ⟨Ne.symm ne,hb⟩)).2.1 (eq.symm.trans (if_pos rfl))
      by_cases bx : b = x
      · subst b
        exact ((rest a (mem_erase.mpr ⟨ax,ha⟩)).2.1 (eq.trans (if_pos rfl))).elim
      exact fi (show a ∈ T from mem_erase.mpr ⟨ax,ha⟩) (show b ∈ T from mem_erase.mpr ⟨bx,hb⟩)
        (by simpa [g,ax,bx] using eq)
    intro a ha b hb e
    by_cases ax : a = x
    · subst a
      rw [show g x = y from if_pos rfl]
      exact (rest b (mem_erase.mpr ⟨e.ne.symm,hb⟩)).2.2 e
    by_cases bx : b = x
    · subst b
      rw [show g x = y from if_pos rfl]
      exact fun h => (rest a (mem_erase.mpr ⟨e.ne,ha⟩)).2.2 e.symm h.symm
    simpa only [g, if_neg ax, if_neg bx] using
      fb _ (mem_erase.mpr ⟨ax,ha⟩) _ (mem_erase.mpr ⟨bx,hb⟩) e

lemma short_gap {n s D : ℕ} (big : 12*D ≤ n) (dp : 0 < D) (scale : 32*n ≤ D*D)
    (le : s ≤ n) (ds : D ≤ s) (tight : 2*n*s ≤ s*s + D*(2*n+2*s+2)) :
    125*(s-D) ≤ 19*D := by
  have hp : 0 < n := by omega
  have dt : 384 ≤ D := by
    by_contra! h
    nlinarith
  have first : s ≤ 5*D := by
    apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith [Nat.mul_le_mul_left s le,Nat.mul_le_mul_left D le]
  have sq : 20*D*(s-D) ≤ (s-D)*(s-D)+3*D*D+2*D := by
    have add := Nat.sub_add_cancel ds
    nlinarith only [tight, Nat.mul_le_mul_right (s-D) big,
      congrArg (n * ·) add,congrArg (s * ·) add,congrArg (D * ·) add,congrArg ((s-D) * ·) add]
  by_contra! bad
  let k := s-D
  have high : 125*k ≤ 500*D := by dsimp [k]; omega
  have aux : 125*k*k+76*D*D ≤ 519*k*D := by
    have add := Nat.sub_add_cancel (show 19*D ≤ 125*k by omega)
    nlinarith only [Nat.mul_le_mul_left (125*k-19*D) high,congrArg (· * k) add,
      congrArg (· * D) add]
  change 20*D*k ≤ k*k+3*D*D+2*D at sq
  change 19*D < 125*k at bad
  nlinarith only [sq,aux,Nat.mul_le_mul_left D dt, Nat.mul_lt_mul_of_pos_right bad dp,
    Nat.zero_le D]

lemma embed_tight (J : SimpleGraph W) (C : SimpleGraph V) (Q : Finset V) {n D : ℕ}
    (size : Fintype.card V = 2*n-1) (big : 12*D ≤ n)
    (scale : 32*n ≤ D*D) (dp : 0 < D) (q : Q.card = D)
    (deg : ∀ y, (C.neighborFinset y).card ≤ D)
    (cl : ∀ b ∈ Q, ∀ c ∈ Q, ¬ C.Adj b c)
    (ds : D ≤ Fintype.card W) (le : Fintype.card W ≤ n)
    (edges : J.edgeSet.ncard ≤ n+Fintype.card W+1)
    (low : ∀ x, 2*n ≤ Fintype.card W + D*J.degree x) :
    J.IsContained Cᶜ := by
  let s := Fintype.card W
  have dsum : (∑ a, J.degree a) ≤ 2*n+2*s+2 := by
    rw [sum_degrees_eq_twice_card_edges,show J.edgeFinset.card = J.edgeSet.ncard by
      rw [← coe_edgeFinset,Set.ncard_coe_finset]]
    dsimp [s]; omega
  have tight : 2*n*s ≤ s*s + D*(2*n+2*s+2) := calc
    _ = ∑ _ : W, 2*n := by simp [s,mul_comm]
    _ ≤ ∑ x : W, (s + D*J.degree x) := sum_le_sum fun a _ => low a
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ dsum) _
  have gap := short_gap big dp scale le ds tight
  have dt : 384 ≤ D := by
    by_contra! h
    nlinarith
  have few : 10*s+10 ≤ n := by omega
  have sum : 5*(∑ a, J.degree a) ≤ 11*n := by omega
  obtain ⟨f,_,inj,ok⟩ := reservoir J C size big scale dp gap deg
    (fun x => by have := low x; rw [mul_assoc]; omega) (by omega) sum s univ Q
    (fun _ _ => 0) 0 card_univ (by rw [q,card_univ]; exact ds) q.le
    (by rw [q,card_univ]; omega) cl (by simp [q]) (by simp) (by simp) (by simp)
  refine isContained_iff_exists_le_comap.mpr ⟨⟨f,fun a b h => inj (mem_univ a) (mem_univ b) h⟩,?_⟩
  intro a b e
  exact (compl_adj C _ _).mpr ⟨fun h => e.ne (inj (mem_univ a) (mem_univ b) h),
    ok _ (mem_univ _) _ (mem_univ _) e⟩

/-- A linear upper bound on the maximum red degree suffices once the host
has a blue clique of order D with D² at least 32n. -/
theorem sparse {n D : ℕ} (C : SimpleGraph V) (Q : Finset V)
    (size : Fintype.card V = 2*n-1) (big : 12*D ≤ n)
    (scale : 32*n ≤ D*D) (dp : 0 < D) (q : Q.card = D)
    (deg : ∀ y, (C.neighborFinset y).card ≤ D)
    (cl : ∀ b ∈ Q, ∀ c ∈ Q, ¬ C.Adj b c)
    (G : SimpleGraph (Fin n)) (gc : G.Connected) (ge : G.edgeSet.ncard ≤ 2*n+1) :
    G.IsContained Cᶜ := by
  have all : ∀ s (X : Type) [Fintype X] (J : SimpleGraph X),
      Fintype.card X = s → s ≤ n → J.Connected → J.edgeSet.ncard ≤ n+s+1 →
      J.IsContained Cᶜ := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro X _ J card le jc budget
      by_cases sm : Fintype.card X ≤ D
      · have hh : Fintype.card X ≤ Fintype.card ↥Q := by simpa [q] using sm
        let f := (Fintype.equivFin X).toEmbedding.trans
          ((Fin.castLEEmb hh).trans (Fintype.equivFin ↥Q).symm.toEmbedding)
        let g := f.trans (Function.Embedding.subtype _)
        refine isContained_iff_exists_le_comap.mpr ⟨g,?_⟩
        intro a b e
        exact (compl_adj C _ _).mpr ⟨g.injective.ne e.ne,cl _ (f a).property _ (f b).property⟩
      by_contra bad
      apply bad
      apply embed_tight J C Q size big scale dp q deg cl (by omega) (by omega) (by omega)
      intro x
      by_contra! few
      have ne : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨y,e⟩ := jc.preconnected.exists_adj_of_nontrivial x
      obtain ⟨f,eq,inj,blue⟩ := fold_edge J Cᶜ jc e (by
        intro Y _ K kc s' b'
        exact ih (Fintype.card Y) (by omega) Y K rfl (by omega) kc (by omega))
      apply bad
      refine single J C e D ?_ f eq inj blue ?_
      · intro v
        simpa [← Set.ncard_coe_finset] using deg v
      · have d : (J.neighborSet x).ncard = J.degree x := by
          rw [← card_neighborFinset_eq_degree]
          simp [← Set.ncard_coe_finset]
        rw [d,mul_comm,size]
        omega
  exact all n (Fin n) G (Fintype.card_fin n) le_rfl gc (by omega)

open Filter

/-- The small red degree case of the Brandt lower bound.
The guest is only required to be connected and have at most 2n+1 edges. -/
theorem linear : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    G.Connected → G.edgeSet.ncard ≤ 2*n+1 →
    ∀ C : SimpleGraph (Fin (2*n-1)), C.CliqueFree 3 →
    (∀ v, 12*(C.neighborSet v).ncard ≤ n) → G.IsContained Cᶜ := by
  filter_upwards [ramsey,eventually_ge_atTop 6] with n ram hn
  intro G hG he C hc hsmall
  let _ : Nonempty (Fin (2*n-1)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨v,_,hv⟩ := Finset.exists_max_image univ
    (fun w => (C.neighborSet w).ncard) univ_nonempty
  let D := (C.neighborSet v).ncard
  have deg (y) : (C.neighborSet y).ncard ≤ D := hv _ (mem_univ y)
  have lin : 12*D ≤ n := hsmall v
  have bound (y) : (C.neighborFinset y).card ≤ D := by
    simpa [← Set.ncard_coe_finset] using deg y
  by_cases sq : 32*n ≤ D*D
  · have pos : 0 < D := Nat.pos_of_ne_zero (fun h => by rw [h] at sq; omega)
    apply sparse C (C.neighborFinset v) (Fintype.card_fin _) (by omega) sq pos
      (by simp [D,← Set.ncard_coe_finset]) bound _ G hG he
    intro b hb c hcc red
    exact hc _ (is3Clique_triple_iff.mpr ⟨(mem_neighborFinset C _ _).mp hb,
      (mem_neighborFinset C _ _).mp hcc,red⟩)
  obtain ⟨Q,blue,hq,qsmall⟩ := ram C hc (fun y => by
    rw [pow_two]
    exact (Nat.mul_le_mul (deg y) (deg y)).trans_lt (by omega))
  rw [pow_two] at hq
  have d : D ≤ Q.card := by nlinarith
  have pos : 0 < Q.card := Nat.pos_of_ne_zero (fun h => by rw [h] at hq; omega)
  exact sparse C Q (Fintype.card_fin _) qsmall hq pos rfl
    (fun y => (bound y).trans d) blue G hG he

end

/- An extension criterion for a contracted independent star.
   Y is the set of possible new centres. Each leaf i may use a
   fresh position from L i or the former common position o.
   The proof allows arbitrary overlaps of the lists. -/

section
open SimpleGraph Finset
open scoped Classical

variable {I V : Type} [Fintype I] [Fintype V]

lemma few_blocked (C : SimpleGraph V) (L Y : Finset V) (D t : ℕ)
    (deg : ∀ y, (C.neighborFinset y).card ≤ D)
    (dp : 100000 ≤ D) (size : D ≤ 2*L.card) (ts : t ≤ 48) :
    1000*(Y.filter fun y => (L.filter (fun z => Cᶜ.Adj y z)).card < t).card ≤ 1001*D := by
  let B := Y.filter fun y => (L.filter (fun z => Cᶜ.Adj y z)).card < t
  have line (y) (hy : y ∈ B) : 1000*L.card ≤ 1001*(L ∩ C.neighborFinset y).card := by
    have sub : L ⊆ insert y ((L.filter (fun z => Cᶜ.Adj y z)) ∪ (L ∩ C.neighborFinset y)) := by
      intro z hz
      by_cases eq : z = y
      · exact mem_insert.mpr (.inl eq)
      refine mem_insert.mpr (.inr (mem_union.mpr ?_))
      by_cases r : C.Adj y z
      · exact .inr (mem_inter.mpr ⟨hz,(mem_neighborFinset C _ _).mpr r⟩)
      exact .inl (mem_filter.mpr ⟨hz,(compl_adj C _ _).mpr ⟨Ne.symm eq,r⟩⟩)
    have h := (card_le_card sub).trans (card_insert_le _ _)
    have c := card_union_le (L.filter (fun z => Cᶜ.Adj y z)) (L ∩ C.neighborFinset y)
    have := (mem_filter.mp hy).2
    omega
  have avg := sum_le_sum line
  rw [sum_const,smul_eq_mul,← mul_sum] at avg
  have b : ∑ y ∈ B, (L ∩ C.neighborFinset y).card ≤ L.card*D :=
    (sum_le_sum_of_subset (subset_univ B)).trans (cross_sum L C D deg)
  change 1000*B.card ≤ _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < L.card by omega)
  nlinarith only [avg,b]

theorem star_lists (C : SimpleGraph V) (L : I → Finset V) (Y : Finset V) (o : V)
    (D : ℕ) (deg : ∀ y, (C.neighborFinset y).card ≤ D)
    (dp : 100000 ≤ D) (small : Fintype.card I ≤ 48) (large : ∀ i, D ≤ 2*(L i).card)
    (space : (1000+1001*Fintype.card I)*D < 2000*Y.card)
    (fresh : o ∉ Y) :
    ∃ y ∈ Y, ∃ f : I → V, Function.Injective f ∧
      ∀ i, f i ∈ insert o (L i) ∧ Cᶜ.Adj y (f i) := by
  let t := Fintype.card I
  let good (i : I) (y : V) := (L i).filter fun z => Cᶜ.Adj y z
  let bad (y : V) := univ.filter fun i => (good i y).card < t
  have allbad : 1000*(∑ y ∈ Y, (bad y).card) ≤ t*(1001*D) := by
    have eq (y) : (bad y).card = ∑ i, if (good i y).card < t then 1 else 0 := by
      simp [bad]
    simp_rw [eq]
    rw [sum_comm,mul_sum]
    calc
      _ ≤ ∑ _i : I, 1001*D := by
        apply sum_le_sum
        intro i _
        rw [sum_boole]
        exact few_blocked C (L i) Y D t deg dp (large i) small
      _ = _ := by simp [t]
  have ex : ∃ y ∈ Y, (bad y).card + (if y ∈ C.neighborFinset o then 1 else 0) < 2 := by
    by_contra! h
    have cnt := sum_le_sum h
    rw [sum_const,smul_eq_mul,sum_add_distrib,sum_boole] at cnt
    have cap : (Y.filter fun y => y ∈ C.neighborFinset o).card ≤ D :=
      (card_le_card (fun y hy => (mem_filter.mp hy).2) :
        (Y.filter fun y => y ∈ C.neighborFinset o).card ≤ (C.neighborFinset o).card).trans (deg o)
    change (1000+1001*t)*D < 2000*Y.card at space
    simp only [Nat.cast_id] at cnt
    nlinarith only [cnt,cap,allbad,space]
  obtain ⟨y,hy,ok⟩ := ex
  let A (i : I) := (insert o (L i)).filter fun z => Cᶜ.Adj y z
  have hall : ∀ S : Finset I, S.card ≤ (S.biUnion A).card := by
    intro S
    by_cases h : S ⊆ bad y
    · by_cases emp : S = ∅
      · simp [emp]
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr emp
      have sz := card_le_card h
      have pos : 0 < S.card := card_pos.mpr ⟨i,hi⟩
      have no : y ∉ C.neighborFinset o := by
        intro red
        rw [if_pos red] at ok
        omega
      have blue : Cᶜ.Adj y o := (compl_adj C _ _).mpr
        ⟨fun eq => fresh (eq ▸ hy), fun e => no ((mem_neighborFinset C _ _).mpr e.symm)⟩
      have a : 0 < (S.biUnion A).card := card_pos.mpr
        ⟨o,mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_insert_self _ _,blue⟩⟩⟩
      omega
    obtain ⟨i,hi,nb⟩ := not_subset.mp h
    have plenty : t ≤ (good i y).card := le_of_not_gt
      (fun low => nb (mem_filter.mpr ⟨mem_univ _,low⟩))
    have sub : good i y ⊆ S.biUnion A := by
      intro z hz
      obtain ⟨l,e⟩ := mem_filter.mp hz
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_insert_of_mem l,e⟩⟩
    exact (card_le_univ S).trans (plenty.trans (card_le_card sub))
  obtain ⟨f,inj,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  exact ⟨y,hy,f,inj,fun i => mem_filter.mp (h i)⟩

variable {W : Type} [Fintype W]

omit [Fintype V] in
/-- Collapse an entire star in one step, dropping at least one edge
per leaf, and apply the induction hypothesis to the quotient. -/
lemma contractStar (J : SimpleGraph W) (B : SimpleGraph V)
    (conn : J.Connected) (T : Finset W) (y : W) (adj : ∀ x ∈ T, J.Adj x y)
    (ih : ∀ (U : Type) [Fintype U] (K : SimpleGraph U), K.Connected →
      Fintype.card U + T.card = Fintype.card W → K.edgeSet.ncard + T.card ≤ J.edgeSet.ncard →
      K.IsContained B) :
    ∃ f : W → V, (∀ x ∈ T, f x = f y) ∧
      (∀ a b, a ∉ T → b ∉ T → f a = f b → a = b) ∧
      (∀ a b, J.Adj a b → f a ≠ f b → B.Adj (f a) (f b)) := by
  have ny : y ∉ T := fun h => (adj y h).ne rfl
  let U := ↥(Tᶜ : Finset W)
  let p (a : W) : U := if h : a ∈ Tᶜ then ⟨a,h⟩ else ⟨y,mem_compl.mpr ny⟩
  have px (x : W) (h : x ∈ T) : p x = p y := by simp [p,h,ny]
  have back (w : U) : p w.val = w := by unfold p; rw [dif_pos w.property]
  let E := T.image (fun x => s(x,y))
  have ec : E.card = T.card := by
    apply card_image_of_injective
    intro a b h
    rcases Sym2.eq_iff.mp h with h|h
    · exact h.1
    · exact h.1.trans h.2
  have sub : E ⊆ J.edgeFinset := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact mem_edgeFinset.mpr (adj x hx)
  let S : Set (Sym2 W) := ↑(J.edgeFinset \ E)
  let K := fromEdgeSet (Sym2.map p '' S)
  have step (a b : W) (ab : J.Adj a b) (ne : p a ≠ p b) : K.Adj (p a) (p b) := by
    refine (fromEdgeSet_adj _).mpr ⟨⟨s(a,b), mem_sdiff.mpr ⟨mem_edgeFinset.mpr ab,?_⟩,rfl⟩,ne⟩
    intro bad
    obtain ⟨x,hx,eq⟩ := mem_image.mp bad
    rcases Sym2.eq_iff.mp eq with h | h
    · exact ne (by rw [← h.1, ← h.2, px _ hx])
    · exact ne (by rw [← h.1, ← h.2, px _ hx])
  have lift {a b : W} (q : J.Walk a b) : K.Reachable (p a) (p b) := by
    induction q with
    | nil => exact Reachable.rfl
    | @cons a b c ab _ rest =>
      by_cases h : p a = p b
      · rw [h]; exact rest
      exact (step a b ab h).reachable.trans rest
  have kc : K.Connected := by
    refine (connected_iff K).mpr ⟨?_, ⟨p y⟩⟩
    intro a b
    obtain ⟨q⟩ := conn a.val b.val
    simpa only [back] using lift q
  have edge : K.edgeSet.ncard + T.card ≤ J.edgeSet.ncard := by
    have hl : K.edgeSet ⊆ Sym2.map p '' S := by
      unfold K
      rw [edgeSet_fromEdgeSet]
      exact Set.sdiff_subset
    have bound : K.edgeSet.ncard ≤ S.ncard := (Set.ncard_le_ncard hl).trans
      (Set.ncard_image_le (f := Sym2.map p) (s := S))
    refine (Nat.add_le_add_right bound _).trans_eq ?_
    unfold S
    rw [Set.ncard_coe_finset,← ec,card_sdiff_add_card_eq_card sub,
      ← coe_edgeFinset,Set.ncard_coe_finset]
  have size : Fintype.card U + T.card = Fintype.card W := by
    unfold U
    rw [Fintype.card_coe,card_compl,Nat.sub_add_cancel (card_le_univ T)]
  obtain ⟨f,hf⟩ := isContained_iff_exists_le_comap.mp (ih U K kc size edge)
  refine ⟨fun a => f (p a), fun x hx => congrArg f (px x hx), ?_, ?_⟩
  · intro a b ha hb h
    have t := congrArg Subtype.val (f.injective h)
    simpa only [p,dif_pos (mem_compl.mpr ha),dif_pos (mem_compl.mpr hb)] using t
  · intro a b h ne
    exact hf (step a b h (fun eq => ne (congrArg f eq)))

/-- Choose a new centre and separate all the leaves. The original joint
image can be used by one leaf if necessary. -/
lemma extendStar (J : SimpleGraph W) (C : SimpleGraph V)
    (T : Finset W) (y : W) (adj : ∀ x ∈ T, J.Adj x y)
    (ind : ∀ x ∈ T, ∀ z ∈ T, ¬J.Adj x z)
    (f : W → V) (same : ∀ x ∈ T, f x = f y)
    (fi : ∀ a b, a ∉ T → b ∉ T → f a = f b → a = b)
    (blue : ∀ a b, J.Adj a b → f a ≠ f b → Cᶜ.Adj (f a) (f b))
    (D : ℕ) (deg : ∀ v, (C.neighborFinset v).card ≤ D)
    (dp : 100000 ≤ D) (small : T.card ≤ 48)
    (leaves : ∀ x ∈ T, 2*(Fintype.card W + (J.degree x - 1)*D) + D ≤ 2*Fintype.card V)
    (centre : (1000+1001*T.card)*D + 2000*(Fintype.card W +
      (J.degree y - T.card)*D) < 2000*(Fintype.card V + T.card)) :
    J.IsContained Cᶜ := by
  have ny : y ∉ T := fun h => (adj y h).ne rfl
  let used := Tᶜ.image f
  let ext (x : W) := J.neighborFinset x \ insert y T
  let R (x : W) := (ext x).biUnion fun w => C.neighborFinset (f w)
  let P (x : W) := (used ∪ R x)ᶜ
  have sizes (x : W) : Fintype.card V + T.card ≤
      (P x).card + Fintype.card W + (ext x).card*D := by
    have a : used.card ≤ Fintype.card W - T.card := by
      unfold used
      exact card_image_le.trans_eq (card_compl T)
    have b : (R x).card ≤ (ext x).card*D := card_biUnion_le_card_mul _ _ _ (fun _ _ => deg _)
    have := card_union_le used (R x)
    have := card_le_univ T
    unfold P
    rw [card_compl]
    omega
  have fresh (x : W) (v : V) (hv : v ∈ P x) (w : W) (hw : w ∉ T) : v ≠ f w := by
    intro eq
    exact (mem_compl.mp hv) (mem_union.mpr (.inl (mem_image.mpr ⟨w,mem_compl.mpr hw,eq.symm⟩)))
  have fits (x : W) (v : V) (hv : v ∈ P x) (w : W) (hw : w ∉ T) (ne : w ≠ y)
      (e : J.Adj x w) : Cᶜ.Adj v (f w) := by
    refine (compl_adj C _ _).mpr ⟨fresh x v hv w hw, fun h => ?_⟩
    exact (mem_compl.mp hv) (mem_union.mpr (.inr (mem_biUnion.mpr ⟨w,
      mem_sdiff.mpr ⟨(mem_neighborFinset J _ _).mpr e,by simp [ne,hw]⟩,
      (mem_neighborFinset C _ _).mpr h.symm⟩)))
  have many (i : ↥T) : D ≤ 2*(P i).card := by
    have e : (ext i).card ≤ J.degree i - 1 := by
      have s : ext i ⊆ (J.neighborFinset i).erase y := fun w hw =>
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp hw).2 (mem_insert.mpr (.inl h)),(mem_sdiff.mp hw).1⟩
      apply (card_le_card s).trans
      rw [card_erase_of_mem ((mem_neighborFinset J _ _).mpr (adj _ i.property)),
        card_neighborFinset_eq_degree]
    have := Nat.mul_le_mul_right D e
    have := sizes i
    have := leaves _ i.property
    omega
  have space : (1000+1001*Fintype.card ↥T)*D < 2000*(P y).card := by
    have e : (ext y).card ≤ J.degree y - T.card := by
      have h : T ⊆ J.neighborFinset y := fun x hx => (mem_neighborFinset J _ _).mpr (adj x hx).symm
      have s : ext y ⊆ J.neighborFinset y \ T :=
        sdiff_subset_sdiff (by rfl) (subset_insert _ _)
      have := card_le_card s
      have cnt := card_sdiff_add_card_eq_card h
      rw [card_neighborFinset_eq_degree] at cnt
      omega
    rw [Fintype.card_coe]
    have := Nat.mul_le_mul_right D e
    have := sizes y
    omega
  obtain ⟨r,hr,g,gi,gg⟩ := star_lists C (fun i : ↥T => P i) (P y) (f y)
    D deg dp (by simpa using small) many space (fun h => fresh y _ h y ny rfl)
  have clean (i : ↥T) (w : W) (hw : w ∉ T) (ne : w ≠ y) : g i ≠ f w := by
    rcases mem_insert.mp (gg i).1 with h|h
    · exact fun eq => ne (fi w y hw ny (eq.symm.trans h))
    exact fresh _ _ h w hw
  let u (a : W) := if h : a ∈ T then g ⟨a,h⟩ else f a
  have inj (a b : W) (ax : a ≠ y) (bx : b ≠ y) (h : u a = u b) : a = b := by
    dsimp only [u] at h
    split_ifs at h with ha hb hb
    · exact congrArg Subtype.val (gi h)
    · exact (clean _ b hb bx h).elim
    · exact (clean _ a ha ax h.symm).elim
    · exact fi a b ha hb h
  have ry (b) (bx : b ≠ y) : r ≠ u b := by
    dsimp only [u]
    split_ifs with hb
    · exact (gg ⟨b,hb⟩).2.ne
    · exact fresh y r hr b hb
  have cy (b) (bx : b ≠ y) (e : J.Adj y b) : Cᶜ.Adj r (u b) := by
    dsimp only [u]
    split_ifs with hb
    · exact (gg ⟨b,hb⟩).2
    · exact fits y r hr b hb bx e
  have leaf (i : ↥T) (w : W) (hw : w ∉ T) (ne : w ≠ y) (e : J.Adj i w) :
      Cᶜ.Adj (g i) (f w) := by
    rcases mem_insert.mp (gg i).1 with h|h
    · rw [h,← same _ i.property]
      apply blue _ _ e
      rw [same _ i.property]
      exact fun eq => ne (fi w y hw ny eq.symm)
    exact fits _ _ h w hw ne e
  let b (a : W) := if a = y then r else u a
  have bi : Function.Injective b := by
    intro a c e
    dsimp only [b] at e
    split_ifs at e with ha hc hc
    · exact ha.trans hc.symm
    · exact (ry c hc e).elim
    · exact (ry a ha e.symm).elim
    · exact inj a c ha hc e
  refine isContained_iff_exists_le_comap.mpr ⟨⟨b,bi⟩,?_⟩
  intro a c e
  change Cᶜ.Adj (b a) (b c)
  by_cases ha : a = y
  · subst a
    simpa only [b,if_pos rfl,if_neg e.ne.symm] using cy c e.ne.symm e
  by_cases hc : c = y
  · subst c
    simpa only [b,if_pos rfl,if_neg ha] using (cy a ha e.symm).symm
  simp only [b,if_neg ha,if_neg hc,u]
  split_ifs with h k k
  · exact (ind _ h _ k e).elim
  · exact leaf ⟨a,h⟩ c k hc e
  · exact (leaf ⟨c,k⟩ a h ha e.symm).symm
  · exact blue a c e (fun eq => e.ne (fi a c h k eq))

/-- In a minimum non-embeddable guest, the number of independent
degree-k neighbours of a degree-(k+c) centre is at most 2c+1,
provided they would have enough space after removing the centre.
Here the host order is arbitrary. No triangle-freeness is needed. -/
theorem star_cap (J : SimpleGraph W) (C : SimpleGraph V) (T : Finset W) (y : W)
    (conn : J.Connected) (bad : ¬J.IsContained Cᶜ)
    (adj : ∀ x ∈ T, J.Adj x y) (ind : ∀ x ∈ T, ∀ z ∈ T, ¬J.Adj x z)
    {D k c : ℕ} (deg : ∀ v, (C.neighborFinset v).card ≤ D)
    (dp : 100000 ≤ D) (kp : 1 ≤ k) (ks : k ≤ 24)
    (leaf : ∀ x ∈ T, J.degree x = k) (yc : J.degree y = k+c)
    (capacity : 100*(Fintype.card W + k*D) ≤ 100*Fintype.card V + 41*D)
    (minimal : ∀ (U : Type) [Fintype U] (K : SimpleGraph U), K.Connected →
      Fintype.card U < Fintype.card W →
      K.edgeSet.ncard + Fintype.card W ≤ J.edgeSet.ncard + Fintype.card U →
      K.IsContained Cᶜ) : T.card ≤ 2*c+1 := by
  by_contra! many
  have ty : T.card ≤ J.degree y := by
    rw [← card_neighborFinset_eq_degree]
    exact card_le_card fun x hx => (mem_neighborFinset J _ _).mpr (adj _ hx).symm
  have small : T.card ≤ 48 := by omega
  obtain ⟨f,same,fi,blue⟩ := contractStar J Cᶜ conn T y adj
    (fun U _ K kc sz ed => minimal U K kc (by omega) (by omega))
  apply bad
  refine extendStar J C T y adj ind f same fi blue D deg dp small ?_ ?_
  · intro x hx
    rw [leaf _ hx]
    have h : (k-1)*D+D = k*D := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel kp]
    omega
  · have tt := Nat.mul_le_mul_right D (show 2*c+2 ≤ T.card by omega)
    have rr := congrArg (· * D) (Nat.sub_add_cancel ty)
    have eq := congrArg (· * D) yc
    nlinarith only [capacity,tt,rr,eq,Nat.mul_le_mul_right D small,dp,Nat.zero_le T.card]

end

section
open Finset
open scoped Classical
variable {W V : Type} [Fintype W] [Fintype V]

lemma adjacent_low (J : SimpleGraph W) (C : SimpleGraph V) (hc : C.CliqueFree 3)
    (conn : J.Connected) (bad : ¬ J.IsContained Cᶜ)
    {D k : ℕ} (deg : ∀ v, (C.neighborFinset v).card ≤ D)
    (slack : Fintype.card W + (k-1)*D + 1 ≤ Fintype.card V)
    (minimal : ∀ (U : Type) [Fintype U] (K : SimpleGraph U), K.Connected →
      Fintype.card U < Fintype.card W →
      K.edgeSet.ncard + Fintype.card W ≤ J.edgeSet.ncard + Fintype.card U →
      K.IsContained Cᶜ) (x y : W) (dx : J.degree x = k) (dy : J.degree y = k) :
    ¬ J.Adj x y := by
  intro e
  obtain ⟨f,eq,inj,blue⟩ := fold_edge J Cᶜ conn e
    (fun U _ K kc sz ed => minimal U K kc (by omega) (by omega))
  have bound (v) : (C.neighborSet v).ncard ≤ D := by
    simpa [← Set.ncard_coe_finset] using deg v
  have card (v) : (J.neighborSet v).ncard = J.degree v := by
    simp [← card_neighborFinset_eq_degree,← Set.ncard_coe_finset]
  obtain ⟨q,_,fq,lq⟩ := fresh J C f e.symm eq.symm ∅ D bound (by
    rw [card,dy,card_empty]; omega)
  obtain ⟨p,pq,fp,lp⟩ := fresh J C f e eq {q} D bound (by
    rw [card,dx,card_singleton]; omega)
  exact bad (unfold_edge J C hc e f eq inj blue p q (by simpa using pq) fp fq lp lq)

lemma excess (J : SimpleGraph W) (C : SimpleGraph V) (hc : C.CliqueFree 3)
    (conn : J.Connected) (bad : ¬ J.IsContained Cᶜ)
    {D k : ℕ} (deg : ∀ v, (C.neighborFinset v).card ≤ D)
    (dp : 100000 ≤ D) (kp : 15 ≤ k) (ks : k ≤ 24) (low : ∀ x, k ≤ J.degree x)
    (slack : Fintype.card W + (k-1)*D + 1 ≤ Fintype.card V)
    (minimal : ∀ (U : Type) [Fintype U] (K : SimpleGraph U), K.Connected →
      Fintype.card U < Fintype.card W →
      K.edgeSet.ncard + Fintype.card W ≤ J.edgeSet.ncard + Fintype.card U →
      K.IsContained Cᶜ) :
    9*Fintype.card W + 20*(Fintype.card W*k) ≤ 20*(∑ v, J.degree v) ∧
    (100*(Fintype.card W + k*D) ≤ 100*Fintype.card V + 41*D →
     83*Fintype.card W + 100*(Fintype.card W*k) ≤ 100*(∑ v, J.degree v)) := by
  let L := univ.filter fun x => J.degree x = k
  let N (v) := L ∩ J.neighborFinset v
  have lo (x) (hx : x ∈ L) : J.degree x = k := (mem_filter.mp hx).2
  have independent (x) (hx : x ∈ L) (z) (hz : z ∈ L) : ¬ J.Adj x z :=
    adjacent_low J C hc conn bad deg slack minimal x z (lo _ hx) (lo _ hz)
  have inc (x y) (h : x ∈ N y) : J.Adj x y :=
    ((mem_neighborFinset J y x).mp (mem_inter.mp h).2).symm
  have noLowLow (v : W) : J.degree v = k → (N v).card = 0 := by
    intro h
    rw [card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr fun x hx =>
      independent x (mem_inter.mp hx).1 v (mem_filter.mpr ⟨mem_univ _,h⟩) (inc _ _ hx)
  have count : ∑ v, (N v).card = L.card*k := by
    have eq (v : W) : (N v).card = ∑ x ∈ L, if v ∈ J.neighborFinset x then 1 else 0 := by
      rw [sum_boole]; congr 1; ext x; simp [N,adj_comm]
    simp_rw [eq]
    rw [sum_comm]
    refine Eq.trans (b := ∑ _x ∈ L, k) (sum_congr rfl fun x hx => ?_) (by simp)
    rw [sum_boole]
    have e : univ.filter (fun v => v ∈ J.neighborFinset x) = J.neighborFinset x := by ext; simp
    rw [e,card_neighborFinset_eq_degree,lo _ hx,Nat.cast_id]
  let E := ∑ v, (J.degree v - k)
  have budget : E + Fintype.card W*k = ∑ v, J.degree v := by
    have h := sum_congr (s₁ := univ) rfl (fun v _ => Nat.sub_add_cancel (low v))
    simpa only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,E] using h
  have high : Fintype.card W ≤ L.card + E := by
    have a : ∑ _v : W, 1 ≤ ∑ v, ((if J.degree v = k then 1 else 0) + (J.degree v-k)) :=
      sum_le_sum (fun v _ => by have := low v; split <;> omega)
    rw [sum_add_distrib,sum_boole] at a
    simpa only [L,E,sum_const,card_univ,smul_eq_mul,mul_one,Nat.cast_id] using a
  constructor
  · have general : L.card*k ≤ (k+1)*E := by
      unfold E
      rw [← count,mul_sum]
      refine sum_le_sum fun v _ => ?_
      by_cases h : J.degree v = k
      · rw [noLowLow v h]; omega
      have b : (N v).card ≤ J.degree v := by
        rw [← card_neighborFinset_eq_degree]
        exact card_le_card inter_subset_right
      have e : 1 ≤ J.degree v-k := by have := low v; omega
      nlinarith only [b,Nat.mul_le_mul_left k e,Nat.sub_add_cancel (low v)]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k by omega)
    nlinarith only [Nat.mul_le_mul_right k high, general, Nat.mul_le_mul_right E kp,
      congrArg (· * k) budget,Nat.zero_le E]
  · intro capacity
    have sharp : L.card*k ≤ 3*E := by
      unfold E
      rw [← count,mul_sum]
      refine sum_le_sum fun v _ => ?_
      by_cases h : J.degree v = k
      · rw [noLowLow v h]; omega
      have e := star_cap J C (N v) v conn bad (fun x hx => inc x v hx)
        (fun x hx z hz => independent x (mem_inter.mp hx).1 z (mem_inter.mp hz).1)
        deg dp (by omega) ks (fun x hx => lo x (mem_inter.mp hx).1)
        (show J.degree v = k+(J.degree v-k) by have := low v; omega) capacity minimal
      have := low v
      omega
    nlinarith only [sharp,high,budget,Nat.mul_le_mul_left L.card kp]

/-- A smaller core from the star cap. The strict positive difference
between the two orders is required only to rule out trivial clique embeddings. -/
theorem narrow (J : SimpleGraph W) (C : SimpleGraph V) (hc : C.CliqueFree 3)
    (conn : J.Connected) (bad : ¬ J.IsContained Cᶜ)
    {D n : ℕ} (deg : ∀ v, (C.neighborFinset v).card ≤ D)
    (dp : 100000 ≤ D) (big : 8*D ≤ n) (band : n ≤ 12*D)
    (host : Fintype.card V = 2*n-1)
    (lo : D < Fintype.card W) (hi : Fintype.card W ≤ n)
    (budget : J.edgeSet.ncard ≤ n + Fintype.card W + 1)
    (vertex : ∀ x, 2*n ≤ Fintype.card W + D*J.degree x)
    (minimal : ∀ (U : Type) [Fintype U] (K : SimpleGraph U), K.Connected →
      Fintype.card U < Fintype.card W →
      K.edgeSet.ncard + Fintype.card W ≤ J.edgeSet.ncard + Fintype.card U →
      K.IsContained Cᶜ) : 1000*(Fintype.card W-D) ≤ 172*D := by
  let s := Fintype.card W
  let p := s-D
  have add : p+D = s := Nat.sub_add_cancel lo.le
  have dsum : (∑ x, J.degree x) ≤ 2*n+2*s+2 := by
    rw [sum_degrees_eq_twice_card_edges,show J.edgeFinset.card = J.edgeSet.ncard by
      rw [← coe_edgeFinset,Set.ncard_coe_finset]]
    dsimp [s]; omega
  have ne := Fintype.card_pos_iff.mp (show 0 < Fintype.card W by omega)
  obtain ⟨x,_,hx⟩ := exists_min_image (univ : Finset W) (fun x => J.degree x) univ_nonempty
  let k := J.degree x
  have low (v : W) : k ≤ J.degree v := hx v (mem_univ _)
  have ksum : s*k ≤ ∑ x, J.degree x := by
    simpa only [sum_const,smul_eq_mul,card_univ,s] using
      (sum_le_sum (s := univ) (fun i _ => low i))
  have z : 2*n ≤ s+k*D := by rw [mul_comm k]; exact vertex x
  have tight : 2*n*s ≤ s*s+D*(2*n+2*s+2) := by
    nlinarith only [Nat.mul_le_mul_left D (ksum.trans dsum),Nat.mul_le_mul_right s z]
  change s ≤ n at hi
  have first : s ≤ 5*D := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    nlinarith [Nat.mul_le_mul_left s hi,Nat.mul_le_mul_left D hi]
  have sq : 12*D*p ≤ p*p+3*D*D+2*D := by
    nlinarith only [tight,Nat.mul_le_mul_right p big,congrArg (n * ·) add,
      congrArg (s * ·) add,congrArg (D * ·) add,congrArg (p * ·) add]
  have limit : 100*p ≤ 39*D := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < D by omega)
    nlinarith only [sq,Nat.mul_le_mul_right p (show p ≤ 4*D by omega),
      Nat.mul_le_mul_left D dp,Nat.zero_le D]
  have kp : 15 ≤ k := by
    by_contra! h
    have := Nat.mul_le_mul_right D (show k ≤ 14 by omega)
    omega
  have improved : 200*n*s + 83*D*s ≤ 100*s*s + 100*D*(∑ x, J.degree x) := by
    by_cases h : 100*(s+k*D) ≥ 200*n+83*D
    · nlinarith only [Nat.mul_le_mul_right s h,Nat.mul_le_mul_left D ksum]
    have ks : k ≤ 24 := by
      by_contra! badk
      have := Nat.mul_le_mul_right D (show 25 ≤ k by omega)
      omega
    have sl : Fintype.card W + (k-1)*D + 1 ≤ Fintype.card V := by
      have eq : (k-1)*D+D = k*D := by
        rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ k by omega)]
      omega
    obtain ⟨e,f⟩ := excess J C hc conn bad deg dp kp ks low sl minimal
    by_cases ss : 100*(s+k*D) ≤ 100*Fintype.card V+41*D
    · have sharp : 83*s+100*(s*k) ≤ 100*(∑ v, J.degree v) := f ss
      nlinarith only [Nat.mul_le_mul_right s z,Nat.mul_le_mul_left D sharp]
    · have larger : 20*(s+k*D) ≥ 40*n+8*D := by omega
      change 9*s+20*(s*k) ≤ 20*(∑ v, J.degree v) at e
      nlinarith only [Nat.mul_le_mul_right s larger,Nat.mul_le_mul_left D e]
  have fine : 1283*D*p ≤ 100*p*p+217*D*D+200*D := by
    nlinarith only [improved,Nat.mul_le_mul_left D dsum,Nat.mul_le_mul_right p big,
      congrArg (n * ·) add,congrArg (s * ·) add,congrArg (D * ·) add,congrArg (p * ·) add]
  have limit' : 1000*p ≤ 175*D := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < D by omega)
    nlinarith only [fine,Nat.mul_le_mul_right p limit,Nat.mul_le_mul_left D dp,Nat.zero_le D]
  change 1000*p ≤ 172*D
  apply Nat.le_of_mul_le_mul_left _ (show 0 < D by omega)
  nlinarith only [fine,Nat.mul_le_mul_right p limit',Nat.mul_le_mul_left D dp,Nat.zero_le D]

/- Four thresholds for handling heavy rows and columns, and the
integrated cost. The latter is scaled by 10000. -/
lemma limits (threshold : ℕ → ℕ → ℕ)
    (th : ∀ D q, threshold D q =
      if 80*D ≤ 100*q then 66 else if 75*D ≤ 100*q then 58 else if 71*D ≤ 100*q then 48 else 35)
    (penalty : ℕ → ℕ → ℕ)
    (pe : ∀ D q, penalty D q =
      if 80*D ≤ 100*q then 6600*D - 6600*q else if 75*D ≤ 100*q then 5960*D - 5800*q
      else if 71*D ≤ 100*q then 5210*D - 4800*q else 4287*D - 3500*q)
    {D q : ℕ} (dp : 0 < D) (cap : q ≤ D) (cost : penalty D q ≤ 1900*D) :
    68*D ≤ 100*q ∧ threshold D q ≤ 66 ∧
    1900*D + threshold D q * threshold D q * D ≤ penalty D q + 100*threshold D q*q := by
  simp only [pe,th] at *
  split_ifs at * <;> omega

lemma pay_step (threshold : ℕ → ℕ → ℕ)
    (th : ∀ D q, threshold D q =
      if 80*D ≤ 100*q then 66 else if 75*D ≤ 100*q then 58 else if 71*D ≤ 100*q then 48 else 35)
    (penalty : ℕ → ℕ → ℕ)
    (pe : ∀ D q, penalty D q =
      if 80*D ≤ 100*q then 6600*D - 6600*q else if 75*D ≤ 100*q then 5960*D - 5800*q
      else if 71*D ≤ 100*q then 5210*D - 4800*q else 4287*D - 3500*q)
    {D q r : ℕ} (er : r+1=q) :
    penalty D r ≤ penalty D q + 100*threshold D q := by
  simp only [pe,th]
  split_ifs <;> omega

/- Integer certificates on the four rectangles. For each polynomial
the coordinates x,y and l,r are nonnegative multiples of the two
pairs of affine coordinates. The identity is checked by ring. -/
set_option maxHeartbeats 2000000 in
lemma cert68 {D q k E B M H : ℕ} (dp : 0 < D)
    (gap : 1000*k ≤ 172*D) (lb : 68*D ≤ 100*q) (ub : 100*q ≤ 71*D)
    (he : E+1853*k = 441*D) (hb : B + 380*q*q + 2294*D*D = 3706*D*q)
    (hm : M + 380*q = 1853*D) (hh : H = 1853*(E*D+B)+E*M) :
    100*q*k*H ≤ 19*D*D*1853*(E*D+B) := by
  zify at *
  let x := 172*D - 1000*(k : ℤ)
  let y := 1000*(k : ℤ)
  let l := 100*q - 68*(D : ℤ)
  let r := 71*D-100*(q : ℤ)
  have xp : 0 ≤ x := by dsimp [x]; omega
  have yp : 0 ≤ y := by dsimp [y]; omega
  have lp : 0 ≤ l := by dsimp [l]; omega
  have rp : 0 ≤ r := by dsimp [r]; omega
  let Z := x^2*(12910010821250*l^3 + 36639792873750*l^2*r + 34542027787500*l*r^2 + 10812245735000*r^3) +
    x*y*(5180191339205*l^3 + 13240972577370*l^2*r + 10876011888060*l*r^2 + 2815026273260*r^3) +
    y^2*(629080191249*l^3 + 1352417418078*l^2*r + 758588750220*l*r^2 + 35047146756*r^3)
  have zp : 0 ≤ Z := by dsimp only [Z]; positivity
  have e : (E : ℤ) = 441*D - 1853*k := by omega
  have b : (B : ℤ) = 3706*D*q - 380*q*q - 2294*D*D := by linarith only [hb]
  have m : (M : ℤ) = 1853*D-380*q := by omega
  apply le_of_mul_le_mul_left _ (show 0 < 625000*172^2*3^3*(D : ℤ) by positivity)
  refine le_trans (le_add_of_nonneg_right zp) (le_of_eq ?_)
  rw [hh,e,b,m]
  dsimp only [Z,x,y,l,r]
  ring

set_option maxHeartbeats 2000000 in
lemma cert71 {D q k E B M H : ℕ} (dp : 0 < D)
    (gap : 1000*k ≤ 172*D) (lb : 71*D ≤ 100*q) (ub : 100*q ≤ 75*D)
    (he : E+1853*k = 441*D) (hb : B + 546*q*q + 2294*D*D = 3706*D*q)
    (hm : M + 546*q = 1853*D) (hh : H = 1853*(E*D+B)+E*M) :
    100*q*k*H ≤ 19*D*D*1853*(E*D+B) := by
  zify at *
  let x := 172*D - 1000*(k : ℤ)
  let y := 1000*(k : ℤ)
  let l := 100*q - 71*(D : ℤ)
  let r := 75*D-100*(q : ℤ)
  have xp : 0 ≤ x := by dsimp [x]; omega
  have yp : 0 ≤ y := by dsimp [y]; omega
  have lp : 0 ≤ l := by dsimp [l]; omega
  have rp : 0 ≤ r := by dsimp [r]; omega
  let Z := x^2*(136289597656250*l^3 + 383458140718750*l^2*r + 357855258248750*l*r^2 + 110686715186250*r^3) +
    x*y*(58589723128125*l^3 + 149096252621875*l^2*r + 121290671721375*l*r^2 + 30777181470185*r^3) +
    y^2*(7008563550625*l^3 + 15806853843775*l^2*r + 9617651860683*l*r^2 + 812400810093*r^3)
  have zp : 0 ≤ Z := by dsimp only [Z]; positivity
  have e : (E : ℤ) = 441*D - 1853*k := by omega
  have b : (B : ℤ) = 3706*D*q - 546*q*q - 2294*D*D := by linarith only [hb]
  have m : (M : ℤ) = 1853*D-546*q := by omega
  apply le_of_mul_le_mul_left _ (show 0 < 6250000*172^2*4^3*(D : ℤ) by positivity)
  refine le_trans (le_add_of_nonneg_right zp) (le_of_eq ?_)
  rw [hh,e,b,m]
  dsimp only [Z,x,y,l,r]
  ring

set_option maxHeartbeats 2000000 in
lemma cert75 {D q k E B M H : ℕ} (dp : 0 < D)
    (gap : 1000*k ≤ 172*D) (lb : 75*D ≤ 100*q) (ub : 100*q ≤ 80*D)
    (he : E+1853*k = 441*D) (hb : B + 740*q*q + 2294*D*D = 3706*D*q)
    (hm : M + 740*q = 1853*D) (hh : H = 1853*(E*D+B)+E*M) :
    100*q*k*H ≤ 19*D*D*1853*(E*D+B) := by
  zify at *
  let x := 172*D - 1000*(k : ℤ)
  let y := 1000*(k : ℤ)
  let l := 100*q - 75*(D : ℤ)
  let r := 80*D-100*(q : ℤ)
  have xp : 0 ≤ x := by dsimp [x]; omega
  have yp : 0 ≤ y := by dsimp [y]; omega
  have lp : 0 ≤ l := by dsimp [l]; omega
  have rp : 0 ≤ r := by dsimp [r]; omega
  let Z := x^2*(561727685000*l^3 + 1574192987500*l^2*r + 1461574596250*l*r^2 + 449109293750*r^3) +
    x*y*(244821668300*l^3 + 624633737500*l^2*r + 508052126350*l*r^2 + 128166354075*r^3) +
    y^2*(24507661956*l^3 + 57400048300*l^2*r + 35901552154*l*r^2 + 2935462735*r^3)
  have zp : 0 ≤ Z := by dsimp only [Z]; positivity
  have e : (E : ℤ) = 441*D - 1853*k := by omega
  have b : (B : ℤ) = 3706*D*q - 740*q*q - 2294*D*D := by linarith only [hb]
  have m : (M : ℤ) = 1853*D-740*q := by omega
  apply le_of_mul_le_mul_left _ (show 0 < 25000*172^2*5^3*(D : ℤ) by positivity)
  refine le_trans (le_add_of_nonneg_right zp) (le_of_eq ?_)
  rw [hh,e,b,m]
  dsimp only [Z,x,y,l,r]
  ring

set_option maxHeartbeats 2000000 in
lemma cert80 {D q k E B M H : ℕ} (dp : 0 < D)
    (gap : 1000*k ≤ 172*D) (lb : 80*D ≤ 100*q) (ub : 100*q ≤ 100*D)
    (he : E+1853*k = 441*D) (hb : B + 900*q*q + 2294*D*D = 3706*D*q)
    (hm : M + 900*q = 1853*D) (hh : H = 1853*(E*D+B)+E*M) :
    100*q*k*H ≤ 19*D*D*1853*(E*D+B) := by
  zify at *
  let x := 172*D - 1000*(k : ℤ)
  let y := 1000*(k : ℤ)
  let l := 100*q - 80*(D : ℤ)
  let r := 100*D-100*(q : ℤ)
  have xp : 0 ≤ x := by dsimp [x]; omega
  have yp : 0 ≤ y := by dsimp [y]; omega
  have lp : 0 ≤ l := by dsimp [l]; omega
  have rp : 0 ≤ r := by dsimp [r]; omega
  let Z := x^2*(209701693750*l^3 + 545224403750*l^2*r + 453422151250*l*r^2 + 117899441250*r^3) +
    x*y*(114257358675*l^3 + 289414371025*l^2*r + 213904478625*l*r^2 + 37313244275*r^3) +
    y^2*(694752745*l^3 + 19546567771*l^2*r + 21544833987*l*r^2 + 1258796961*r^3)
  have zp : 0 ≤ Z := by dsimp only [Z]; positivity
  have e : (E : ℤ) = 441*D - 1853*k := by omega
  have b : (B : ℤ) = 3706*D*q - 900*q*q - 2294*D*D := by linarith only [hb]
  have m : (M : ℤ) = 1853*D-900*q := by omega
  apply le_of_mul_le_mul_left _ (show 0 < 6250*172^2*20^3*(D : ℤ) by positivity)
  refine le_trans (le_add_of_nonneg_right zp) (le_of_eq ?_)
  rw [hh,e,b,m]
  dsimp only [Z,x,y,l,r]
  ring

set_option maxHeartbeats 1000000 in
lemma weights (threshold : ℕ → ℕ → ℕ)
    (th : ∀ D q, threshold D q =
      if 80*D ≤ 100*q then 66 else if 75*D ≤ 100*q then 58 else if 71*D ≤ 100*q then 48 else 35)
    {D q k : ℕ} (dp : 0 < D)
    (gap : 1000*k ≤ 172*D) (wide : 68*D ≤ 100*q) (cap : q ≤ D) :
    ∃ E B M H w h : ℕ, 0 < E ∧ E+1853*k = 441*D ∧ B+w*q*q+2294*D*D = 3706*D*q ∧
      M+w*q = 1853*D ∧ H = 1853*(E*D+B)+E*M ∧
      100*q*k*H ≤ 19*D*D*1853*(E*D+B) ∧ 125000 ≤ w*h ∧
      10*threshold D q*D + h*D + D ≤ 1000*q := by
  let E := 441*D-1853*k
  have e : E+1853*k = 441*D := by unfold E; omega
  have ep : 0 < E := by unfold E; omega
  rw [th]
  split
  · have lb : 80*D ≤ 100*q := by omega
    have ub : 100*q ≤ 100*D := by omega
    let B := 3706*D*q-(900*q*q+2294*D*D)
    let M := 1853*D-900*q
    have m : M+900*q = 1853*D := by unfold M; omega
    have bv : B+900*q*q+2294*D*D = 3706*D*q := by
      unfold B
      rw [add_assoc]
      apply Nat.sub_add_cancel
      nlinarith only [Nat.mul_le_mul_left D lb,Nat.mul_le_mul_right q ub,Nat.zero_le (D*D)]
    exact ⟨E,B,M,_,900,139,ep,e,bv,m,rfl,cert80 dp gap lb ub e bv m rfl,by decide,by omega⟩
  split
  · have lb : 75*D ≤ 100*q := by omega
    have ub : 100*q ≤ 80*D := by omega
    let B := 3706*D*q-(740*q*q+2294*D*D)
    let M := 1853*D-740*q
    have m : M+740*q = 1853*D := by unfold M; omega
    have bv : B+740*q*q+2294*D*D = 3706*D*q := by
      unfold B
      rw [add_assoc]
      apply Nat.sub_add_cancel
      nlinarith only [Nat.mul_le_mul_left D lb,Nat.mul_le_mul_right q ub,Nat.zero_le (D*D)]
    exact ⟨E,B,M,_,740,169,ep,e,bv,m,rfl,cert75 dp gap lb ub e bv m rfl,by decide,by omega⟩
  split
  · have lb : 71*D ≤ 100*q := by omega
    have ub : 100*q ≤ 75*D := by omega
    let B := 3706*D*q-(546*q*q+2294*D*D)
    let M := 1853*D-546*q
    have m : M+546*q = 1853*D := by unfold M; omega
    have bv : B+546*q*q+2294*D*D = 3706*D*q := by
      unfold B
      rw [add_assoc]
      apply Nat.sub_add_cancel
      nlinarith only [Nat.mul_le_mul_left D lb,Nat.mul_le_mul_right q ub,Nat.zero_le (D*D)]
    exact ⟨E,B,M,_,546,229,ep,e,bv,m,rfl,cert71 dp gap lb ub e bv m rfl,by decide,by omega⟩
  have lb : 68*D ≤ 100*q := by omega
  have ub : 100*q ≤ 71*D := by omega
  let B := 3706*D*q-(380*q*q+2294*D*D)
  let M := 1853*D-380*q
  have m : M+380*q = 1853*D := by unfold M; omega
  have bv : B+380*q*q+2294*D*D = 3706*D*q := by
    unfold B
    rw [add_assoc]
    apply Nat.sub_add_cancel
    nlinarith only [Nat.mul_le_mul_left D lb,Nat.mul_le_mul_right q ub,Nat.zero_le (D*D)]
  exact ⟨E,B,M,_,380,329,ep,e,bv,m,rfl,cert68 dp gap lb ub e bv m rfl,by decide,by omega⟩

/-- Average the full degree with one coefficient and the degree into
the already placed vertices with a smaller one. -/
lemma weighted_pick (J : SimpleGraph W) (U : Finset W) {n D k q E B M H w : ℕ}
    (lt : q < U.card)
    (sz : Fintype.card W = D+k)
    (low : ∀ a, 1853*n ≤ 1000*D*J.degree a)
    (total : 1000*(∑ a, J.degree a) ≤ 2294*n)
    (he : E+1853*k = 441*D) (hb : B+w*q*q+2294*D*D = 3706*D*q)
    (hm : M+w*q = 1853*D) (hh : H = 1853*(E*D+B)+E*M) :
    ∃ x ∈ U, 1000*D*(E*D*(J.degree x+(J.neighborFinset x \ U).card) + B*J.degree x) ≤ H*n := by
  have av := sum_le_sum (s := Uᶜ) (fun x _ => low x)
  rw [sum_const,smul_eq_mul,← mul_sum] at av
  have rem : 1000*D*(∑ a ∈ U, J.degree a) ≤ E*n + 1853*n*U.card := by
    have cc : Uᶜ.card + U.card = D+k := by
      rw [card_compl,Nat.sub_add_cancel (card_le_univ _),sz]
    have sum := sum_add_sum_compl U (fun x => J.degree x)
    nlinarith only [av,congrArg (· * n) he,congrArg (· * n) cc,
      Nat.mul_le_mul_left D total,congrArg (· * D) sum]
  have bnd : 1000*D*(∑ x ∈ U, (J.degree x + (J.neighborFinset x \ U).card)) ≤ 2294*D*n := by
    nlinarith only [Nat.mul_le_mul_left D total,Nat.mul_le_mul_left D (boundary_score J U)]
  have base : E*(2294*D*D+B) + 1853*U.card*B ≤ U.card*H := by
    have eq : 2294*D*D+B = (1853*D+M)*q := by
      nlinarith only [hb,congrArg (· * q) hm]
    rw [eq,hh]
    nlinarith only [Nat.mul_le_mul_left (E*(1853*D+M)) lt.le]
  apply pick_cost _ (by omega)
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
  nlinarith only [Nat.mul_le_mul_left (E*D) bnd,Nat.mul_le_mul_left B rem,
    Nat.mul_le_mul_right n base]

lemma numerical {n D q k E B M H w h g j d Y : ℕ}
    (big : 8*D ≤ n) (band : n ≤ 12*D) (dp : 100000 ≤ D)
    (ep : 0 < E) (hm : M+w*q = 1853*D) (hh : H = 1853*(E*D+B)+E*M)
    (cert : 100*q*k*H ≤ 19*D*D*1853*(E*D+B))
    (wh : 125000 ≤ w*h)
    (low : 1853*n ≤ 1000*D*d) (score : 1000*D*(E*D*(d+j)+B*d) ≤ H*n)
    (free : 1853*n ≤ 1000*Y + 1000*D*j) (split : g+j=d) :
    g ≤ 45 ∧ 1000*q ≤ h*Y ∧ 100*q*k*g ≤ 19*D*Y := by
  have pos : 0 < D := by omega
  have wz : 0 < E*D+B := by positivity
  have jlim : 1000*D*D*j ≤ M*n := by
    apply Nat.le_of_mul_le_mul_left _ ep
    nlinarith only [score,Nat.mul_le_mul_left (E*D+B) low,congrArg (· * n) hh]
  have room : 1000*q ≤ h*Y := by
    apply Nat.le_of_mul_le_mul_left _ pos
    have b : w*q*n ≤ 1000*D*Y := by
      nlinarith only [Nat.mul_le_mul_right D free,jlim,congrArg (· * n) hm]
    nlinarith only [Nat.mul_le_mul_left h b,Nat.mul_le_mul_left (q*n) wh,Nat.mul_le_mul_right q big]
  have hm' : H ≤ 3706*(E*D+B) := by
    nlinarith only [hh,congrArg (E * ·) hm,Nat.zero_le (E*q), Nat.zero_le B]
  have col : g ≤ 45 := by
    have sd : 1000*D*d ≤ 3706*n := by
      apply Nat.le_of_mul_le_mul_left _ wz
      nlinarith only [score,Nat.mul_le_mul_right n hm',Nat.zero_le (E*D*D*j)]
    have ds : d ≤ 45 := by
      apply Nat.le_of_mul_le_mul_left _ pos
      nlinarith only [sd,band,Nat.zero_le D]
    omega
  have hm2 : H ≤ 1853*(2*E*D+B) := by
    nlinarith only [hh,congrArg (E * ·) hm,Nat.zero_le (E*q)]
  have cost : 1853*(E*D+B)*D*g ≤ H*Y := by
    nlinarith only [score,Nat.mul_le_mul_left H free,
      congrArg ((1000*D*(E*D+B)) * ·) split,Nat.mul_le_mul_left (D*j) hm2]
  refine ⟨col,room,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 1853*(E*D+B)*D by positivity)
  nlinarith only [Nat.mul_le_mul_left (100*q*k) cost,Nat.mul_le_mul_right Y cert]

lemma outside8 (threshold : ℕ → ℕ → ℕ)
    (th : ∀ D q, threshold D q =
      if 80*D ≤ 100*q then 66 else if 75*D ≤ 100*q then 58 else if 71*D ≤ 100*q then 48 else 35)
    (J : SimpleGraph W) (C : SimpleGraph V) (U : Finset W)
    (S : Finset V) (F : W → V → ℕ) {n D k : ℕ}
    (size : Fintype.card V = 2*n-1) (big : 8*D ≤ n)
    (band : n ≤ 12*D) (dp : 100000 ≤ D) (gap : 1000*k ≤ 172*D)
    (sz : Fintype.card W = D+k) (cap : S.card ≤ D)
    (deg : ∀ y, (C.neighborFinset y).card ≤ D)
    (low : ∀ x, 1853*n ≤ 1000*D*J.degree x)
    (small : 1000*Fintype.card W ≤ 147*n)
    (total : 1000*(∑ a, J.degree a) ≤ 2294*n)
    (old : ∀ a ∈ U, (∑ b, F a b) + U.card ≤ D*(J.neighborFinset a \ U).card + Fintype.card W)
    (wide : 68*D ≤ 100*S.card) (lt : S.card < U.card) :
    ∃ x ∈ U, ∃ y, y ∉ S ∧ F x y = 0 ∧
      (U ∩ J.neighborFinset x).card ≤ 45 ∧
      10*threshold D S.card*D + 1000*(S ∩ C.neighborFinset y).card + D ≤ 1000*S.card ∧
      100*k*(U ∩ J.neighborFinset x).card*(S ∩ C.neighborFinset y).card ≤ 19*D*D := by
  obtain ⟨E,B',M,H,w,h,ep,he,hb',hm,hh,cert,wh,headroom⟩ := weights threshold th (by omega) gap wide cap
  obtain ⟨x,hx,score⟩ := weighted_pick J U lt sz low total he hb' hm hh
  let B := univ.filter fun y => F x y ≠ 0
  have hb : B.card ≤ ∑ y, F x y := by
    unfold B
    have h := sum_le_sum (s := univ) (f := fun y => if F x y ≠ 0 then 1 else 0)
      (g := F x) (by intro y _; split <;> omega)
    simpa only [sum_boole,Nat.cast_id] using h
  let Y := (S ∪ B)ᶜ
  have room : 1853*n ≤ 1000*Y.card + 1000*D*(J.neighborFinset x \ U).card := by
    dsimp [Y]
    rw [card_compl, size,mul_assoc 1000]
    have := card_union_le S B
    have := old x hx
    omega
  have split : (U ∩ J.neighborFinset x).card + (J.neighborFinset x \ U).card = J.degree x := by
    rw [inter_comm,add_comm,card_sdiff_add_card_inter,card_neighborFinset_eq_degree]
  obtain ⟨cx,cy,prod⟩ := numerical big band dp ep hm hh cert wh (low x) score room split
  have av' : ∑ y ∈ Y, Y.card * (S ∩ C.neighborFinset y).card ≤ Y.card * (S.card*D) := by
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (subset_univ Y)).trans (cross_sum S C D deg))
  have pos : 0 < Y.card := by by_contra! z; rw [show Y.card = 0 by omega,mul_zero] at cy; omega
  obtain ⟨y,hy,l⟩ := pick_cost _ pos av'
  obtain ⟨a,b⟩ := not_or.mp (mt mem_union.mpr (mem_compl.mp hy))
  have z : F x y = 0 := by simpa [B] using b
  refine ⟨x,hx,y,a,z,cx,?_,?_⟩
  · have r : 1000*(S ∩ C.neighborFinset y).card ≤ h*D := by
      apply Nat.le_of_mul_le_mul_left _ pos
      nlinarith only [l,Nat.mul_le_mul_right D cy]
    omega
  · apply Nat.le_of_mul_le_mul_left _ pos
    nlinarith only [Nat.mul_le_mul_left (k*(U ∩ J.neighborFinset x).card) l,
      Nat.mul_le_mul_right D prod]

/- A total-load version of Hall. The line cap is allowed to be larger
than half the size of the remaining square. -/
omit [Fintype V] in
lemma complete_inside8 (U : Finset W) (S : Finset V) (F : W → V → ℕ) {D A0 : ℕ}
    (size : U.card = S.card) (row : ∀ a ∈ U, 100*(∑ b ∈ S, F a b) < A0*D)
    (col : ∀ b ∈ S, 100*(∑ a ∈ U, F a b) < A0*D)
    (mass : 10000*(∑ a ∈ U, ∑ b ∈ S, F a b) + A0*A0*D*D ≤ 100*A0*S.card*D) :
    ∃ f : ↥U → V, Function.Injective f ∧ ∀ a, f a ∈ S ∧ F a (f a) = 0 := by
  let T (a : ↥U) := S.filter fun b => F a b = 0
  have hall : ∀ A : Finset ↥U, A.card ≤ (A.biUnion T).card := by
    intro A
    by_contra! bad
    let B := S \ A.biUnion T
    have sub : A.biUnion T ⊆ S := by
      intro b hb
      obtain ⟨a,_,ht⟩ := mem_biUnion.mp hb
      exact (mem_filter.mp ht).1
    have sz : S.card < A.card + B.card := by
      have := card_sdiff_add_card_eq_card sub
      dsimp [B]
      omega
    have hb (b : V) (h : b ∈ B) : b ∈ S := (mem_sdiff.mp h).1
    have g (a : ↥U) (ha : a ∈ A) (b : V) (h : b ∈ B) : 1 ≤ F a b := by
      apply Nat.one_le_iff_ne_zero.mpr
      exact fun z => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hb b h,z⟩⟩)
    have c (b : V) (h : b ∈ B) : A.card ≤ ∑ a ∈ U, F a b := calc
      _ = ∑ _a ∈ A, 1 := by simp
      _ ≤ ∑ a ∈ A, F a b := sum_le_sum fun a ha => g a ha b h
      _ = ∑ a ∈ A.image Subtype.val, F a b :=
        (sum_image (f := fun a => F a b) Subtype.val_injective.injOn).symm
      _ ≤ _ := sum_le_sum_of_subset (by
        intro a ha; obtain ⟨u,_,rfl⟩ := mem_image.mp ha; exact u.property)
    have ta := card_le_univ A
    rw [Fintype.card_coe] at ta
    have ca : 100*A.card < A0*D := by
      obtain ⟨b,h⟩ := card_pos.mp (show 0 < B.card by omega)
      have := c b h
      have := col b (hb b h)
      omega
    have cb : 100*B.card < A0*D := by
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
      have r : B.card ≤ ∑ b ∈ S, F a b := calc
        _ = ∑ _b ∈ B, 1 := by simp
        _ ≤ ∑ b ∈ B, F a b := sum_le_sum (g a ha)
        _ ≤ _ := sum_le_sum_of_subset sdiff_subset
      have := row _ a.property
      omega
    have rect : A.card*B.card ≤ ∑ a ∈ U, ∑ b ∈ S, F a b := calc
      _ = ∑ _b ∈ B, A.card := by simp [mul_comm]
      _ ≤ ∑ b ∈ B, ∑ a ∈ U, F a b := sum_le_sum c
      _ ≤ ∑ b ∈ S, ∑ a ∈ U, F a b := sum_le_sum_of_subset sdiff_subset
      _ = _ := sum_comm
    have dp : 0 < A0*D := by omega
    have eq := Nat.sub_add_cancel ca.le
    nlinarith only [mass,rect,Nat.mul_lt_mul_of_pos_right sz dp,
      Nat.mul_le_mul_left (A0*D-100*A.card) cb.le,
      congrArg (· * B.card) eq,congrArg (· * D) eq]
  obtain ⟨f,hi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  exact ⟨f,hi,fun a => mem_filter.mp (hf a)⟩

omit [Fintype W] [Fintype V] in
lemma pay8 (F : W → V → ℕ) (U : Finset W) (S : Finset V) (x : W) (y : V) (D A0 : ℕ)
    (hx : x ∈ U) (hy : y ∈ S)
    (high : A0*D ≤ 100*(∑ b ∈ S, F x b) ∨ A0*D ≤ 100*(∑ a ∈ U, F a y)) :
    100*(∑ a ∈ U.erase x, ∑ b ∈ S.erase y, F a b) + A0*D ≤
      100*(∑ a ∈ U, ∑ b ∈ S, F a b) := by
  rcases high with r | c
  · have h : (∑ a ∈ U.erase x, ∑ b ∈ S.erase y, F a b) ≤ ∑ a ∈ U.erase x, ∑ b ∈ S, F a b :=
      sum_le_sum fun a _ => sum_le_sum_of_subset (erase_subset _ _)
    rw [← sum_erase_add U (fun a => ∑ b ∈ S, F a b) hx]
    omega
  · rw [sum_comm, sum_comm (s := U)]
    have h : (∑ b ∈ S.erase y, ∑ a ∈ U.erase x, F a b) ≤ ∑ b ∈ S.erase y, ∑ a ∈ U, F a b :=
      sum_le_sum fun b _ => sum_le_sum_of_subset (erase_subset _ _)
    rw [← sum_erase_add S (fun b => ∑ a ∈ U, F a b) hy]
    omega

/- Only a bounded number of rows may have to be processed immediately.
Each has at least as many available cells as there are urgent rows. -/
omit [Fintype W] [Fintype V] in
lemma safe_erase (U : Finset W) (S : Finset V) (F H : W → V → ℕ)
    (x : W) (y : V) (D : ℕ) (hy : y ∈ S)
    (eq : ∀ a, ∀ b ∈ S.erase y, H a b = F a b)
    (row : (∀ a ∈ U, a ∈ (U.filter fun a => 665*D < 1000*(∑ b ∈ S, F a b)) →
      (∑ b ∈ S, F a b) +
      (U.filter fun a => 665*D < 1000*(∑ b ∈ S, F a b)).card ≤ S.card)) (priority : x ∈ (U.filter fun a => 665*D < 1000*(∑ b ∈ S, F a b)) ∨ (U.filter fun a => 665*D < 1000*(∑ b ∈ S, F a b)) = ∅) :
    (∀ a ∈ (U.erase x), a ∈ ((U.erase x).filter fun a => 665*D < 1000*(∑ b ∈ (S.erase y), H a b)) →
      (∑ b ∈ (S.erase y), H a b) +
      ((U.erase x).filter fun a => 665*D < 1000*(∑ b ∈ (S.erase y), H a b)).card ≤ (S.erase y).card) := by
  have dec (a : W) : (∑ b ∈ S.erase y, H a b) ≤ (∑ b ∈ S, F a b) := by
    rw [sum_congr rfl (eq a)]
    exact sum_le_sum_of_subset (erase_subset _ _)
  have sub : ((U.erase x).filter fun a => 665*D < 1000*(∑ b ∈ (S.erase y), H a b)) ⊆ ((U.filter fun a => 665*D < 1000*(∑ b ∈ S, F a b))).erase x := by
    intro a h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨ne,ha⟩ := mem_erase.mp h1
    exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨ha,by have := dec a; omega⟩⟩
  intro a _ h
  have ht := (mem_erase.mp (sub h)).2
  have r := row a (mem_filter.mp ht).1 ht
  rcases priority with e|e
  · have := card_le_card sub
    have := card_erase_add_one e
    have := card_erase_add_one hy
    have := dec a
    omega
  · rw [e] at ht
    simp at ht

omit [Fintype W] [Fintype V] in
lemma safe_add (threshold : ℕ → ℕ → ℕ) (U T A : Finset W) (S B : Finset V) (F H : W → V → ℕ)
    (D : ℕ) (dp : 100000 ≤ D) (sub : T ⊆ U)
    (eq : ∀ b ∈ S, ∀ a, H a b = F a b + (if a ∈ A ∧ b ∈ B then 1 else 0))
    (top : threshold D S.card*D ≤ 66*D)
    (light : ∀ a ∈ U, 100*(∑ b ∈ S, F a b) < threshold D S.card*D)
    (da : (U ∩ A).card ≤ 45)
    (db : 10*threshold D S.card*D + 1000*(S ∩ B).card + D ≤ 1000*S.card) :
    (∀ a ∈ T, a ∈ (T.filter fun a => 665*D < 1000*(∑ b ∈ S, H a b)) →
      (∑ b ∈ S, H a b) +
      (T.filter fun a => 665*D < 1000*(∑ b ∈ S, H a b)).card ≤ S.card) := by
  have small : (T.filter fun a => 665*D < 1000*(∑ b ∈ S, H a b)) ⊆ U ∩ A := by
    intro a ha
    obtain ⟨t,v⟩ := mem_filter.mp ha
    refine mem_inter.mpr ⟨sub t,?_⟩
    by_contra notin
    have same (b) (hb : b ∈ S) : H a b = F a b := by rw [eq b hb]; simp [notin]
    rw [sum_congr rfl same] at v
    change 665*D < 1000*(∑ b ∈ S, F a b) at v
    have := light a (sub t)
    omega
  intro a ha _
  rw [sum_congr rfl (fun b hb => eq b hb a)]
  have i := inc_line S A B F a
  have := light a (sub ha)
  have := card_le_card small
  rw [mul_assoc 10] at db
  omega

lemma choose_cell8 (threshold : ℕ → ℕ → ℕ)
    (th : ∀ D q, threshold D q =
      if 80*D ≤ 100*q then 66 else if 75*D ≤ 100*q then 58 else if 71*D ≤ 100*q then 48 else 35)
    (J : SimpleGraph W) (C : SimpleGraph V) (U : Finset W)
    (S : Finset V) (F : W → V → ℕ) {n D k : ℕ}
    (size : Fintype.card V = 2*n-1) (big : 8*D ≤ n)
    (band : n ≤ 12*D) (dp : 100000 ≤ D) (gap : 1000*k ≤ 172*D)
    (sz : Fintype.card W = D+k) (cap : S.card ≤ D)
    (deg : ∀ y, (C.neighborFinset y).card ≤ D)
    (low : ∀ x, 1853*n ≤ 1000*D*J.degree x)
    (few : 1000*Fintype.card W ≤ 147*n)
    (total : 1000*(∑ a, J.degree a) ≤ 2294*n)
    (old : ∀ a ∈ U, (∑ b, F a b) + U.card ≤ D*(J.neighborFinset a \ U).card + Fintype.card W)
    (wide : 68*D ≤ 100*S.card) (le : S.card ≤ U.card)
    (row : (∀ a ∈ U, a ∈ (U.filter fun a => 665*D < 1000*(∑ b ∈ S, F a b)) →
      (∑ b ∈ S, F a b) +
      (U.filter fun a => 665*D < 1000*(∑ b ∈ S, F a b)).card ≤ S.card)) (top : threshold D S.card*D ≤ 66*D)
    (col : ∀ b ∈ S, 1000*(∑ a ∈ U, F a b) ≤ 665*D)
    (unfinished : ¬ (U.card = S.card ∧ (∀ a ∈ U, 100*(∑ b ∈ S, F a b) < threshold D S.card*D) ∧
      (∀ b ∈ S, 100*(∑ a ∈ U, F a b) < threshold D S.card*D))) :
    ∃ x ∈ U, ∃ y, F x y = 0 ∧
      ((y ∈ S ∧ (x ∈ (U.filter fun a => 665*D < 1000*(∑ b ∈ S, F a b)) ∨ (U.filter fun a => 665*D < 1000*(∑ b ∈ S, F a b)) = ∅) ∧ (threshold D S.card*D ≤ 100*(∑ b ∈ S, F x b) ∨ threshold D S.card*D ≤ 100*(∑ a ∈ U, F a y))) ∨
       (y ∉ S ∧ S.card < U.card ∧ (∀ a ∈ U, 100*(∑ b ∈ S, F a b) < threshold D S.card*D) ∧
       (∀ b ∈ S, 100*(∑ a ∈ U, F a b) < threshold D S.card*D) ∧ (U ∩ J.neighborFinset x).card ≤ 45 ∧
       10*threshold D S.card*D + 1000*(S ∩ C.neighborFinset y).card + D ≤ 1000*S.card ∧
       100*k*(U ∩ J.neighborFinset x).card*(S ∩ C.neighborFinset y).card ≤ 19*D*D)) := by
  by_cases empty : (U.filter fun a => 665*D < 1000*(∑ b ∈ S, F a b)) = ∅
  case neg =>
    obtain ⟨x,hit⟩ := nonempty_iff_ne_empty.mpr empty
    have ⟨hx,hr⟩ := mem_filter.mp hit
    have v := row x hx hit
    have t := card_pos.mpr (show ((U.filter fun a => 665*D < 1000*(∑ b ∈ S, F a b))).Nonempty from ⟨x,hit⟩)
    obtain ⟨y,hy,z⟩ := zero_in (S := S) (F x) (by omega)
    exact ⟨x,hx,y,z,.inl ⟨hy,.inl hit,.inl (by omega)⟩⟩
  by_cases r : ∀ a ∈ U, 100*(∑ b ∈ S, F a b) < threshold D S.card*D
  · by_cases c : ∀ b ∈ S, 100*(∑ a ∈ U, F a b) < threshold D S.card*D
    · have lt : S.card < U.card := lt_of_le_of_ne le fun eq => unfinished ⟨eq.symm,r,c⟩
      obtain ⟨x,hx,y,hy,z,p,q,f⟩ := outside8 threshold th J C U S F size big band dp gap sz cap deg low
        few total old wide lt
      exact ⟨x,hx,y,z,.inr ⟨hy,lt,r,c,p,q,f⟩⟩
    push Not at c
    obtain ⟨y,hy,l⟩ := c
    obtain ⟨x,hx,z⟩ := zero_in (S := U) (fun a => F a y) (by have := col _ hy; omega)
    exact ⟨x,hx,y,z,.inl ⟨hy,.inr empty,.inr l⟩⟩
  push Not at r
  obtain ⟨x,hx,l⟩ := r
  obtain ⟨y,hy,z⟩ := zero_in (S := S) (F x) (by
    have h : ¬ 665*D < 1000*(∑ b ∈ S, F x b) := fun e =>
      (notMem_empty x) (empty ▸ (show x ∈ (U.filter fun a => 665*D < 1000*(∑ b ∈ S, F a b)) from mem_filter.mpr ⟨hx,e⟩))
    omega)
  exact ⟨x,hx,y,z,.inl ⟨hy,.inr empty,.inl l⟩⟩

/- A single integer budget accounts for all outside placements.
   Multiplication by k avoids division by the number of spare vertices. -/
set_option maxHeartbeats 2500000 in
lemma reservoir8 (threshold : ℕ → ℕ → ℕ)
    (th : ∀ D q, threshold D q =
      if 80*D ≤ 100*q then 66 else if 75*D ≤ 100*q then 58 else if 71*D ≤ 100*q then 48 else 35)
    (penalty : ℕ → ℕ → ℕ)
    (pe : ∀ D q, penalty D q =
      if 80*D ≤ 100*q then 6600*D - 6600*q else if 75*D ≤ 100*q then 5960*D - 5800*q
      else if 71*D ≤ 100*q then 5210*D - 4800*q else 4287*D - 3500*q)
    (J : SimpleGraph W) (C : SimpleGraph V) {n D k : ℕ}
    (size : Fintype.card V = 2*n-1) (big : 8*D ≤ n)
    (band : n ≤ 12*D) (dp : 100000 ≤ D) (gap : 1000*k ≤ 172*D)
    (order : Fintype.card W = D+k) (kp : 0 < k)
    (deg : ∀ y, (C.neighborFinset y).card ≤ D)
    (low : ∀ x, 1853*n ≤ 1000*D*J.degree x)
    (few : 1000*Fintype.card W ≤ 147*n)
    (total : 1000*(∑ a, J.degree a) ≤ 2294*n)
    (m : ℕ) (U : Finset W) (S : Finset V) (F : W → V → ℕ) (t : ℕ)
    (hu : U.card = m) (le : S.card ≤ U.card) (cap : S.card ≤ D)
    (bal : U.card + t = S.card + k)
    (cl : ∀ b ∈ S, ∀ c ∈ S, ¬ C.Adj b c)
    (mass : 10000*k*(∑ a ∈ U, ∑ b ∈ S, F a b) + k*penalty D S.card*D ≤ 1900*t*D*D)
    (old : ∀ a ∈ U, (∑ b, F a b) + U.card ≤ D*(J.neighborFinset a \ U).card + Fintype.card W)
    (row : (∀ a ∈ U, a ∈ (U.filter fun a => 665*D < 1000*(∑ b ∈ S, F a b)) →
      (∑ b ∈ S, F a b) +
      (U.filter fun a => 665*D < 1000*(∑ b ∈ S, F a b)).card ≤ S.card))
    (col : ∀ b ∈ S, 1000*(∑ a ∈ U, F a b) ≤ 665*D) :
    ∃ f : W → V, (∀ a ∈ U, F a (f a) = 0) ∧ Set.InjOn f (↑U) ∧
      ∀ a ∈ U, ∀ b ∈ U, J.Adj a b → ¬ C.Adj (f a) (f b) := by
  induction m using Nat.strong_induction_on generalizing U S F t with
  | _ m ih =>
    have account : 10000*(∑ a ∈ U, ∑ b ∈ S, F a b) + penalty D S.card*D ≤ 1900*D*D := by
      apply Nat.le_of_mul_le_mul_left _ kp
      have mult := Nat.mul_le_mul_right (D*D) (show t ≤ k by omega)
      nlinarith only [mass,mult]
    have coeff : penalty D S.card ≤ 1900*D := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < D by omega)
      nlinarith only [account,Nat.zero_le (∑ a ∈ U, ∑ b ∈ S, F a b)]
    obtain ⟨wide,lim,credit⟩ := limits threshold th penalty pe (by omega) cap coeff
    have top := Nat.mul_le_mul_right D lim
    by_cases endgame : U.card = S.card ∧ (∀ a ∈ U, 100*(∑ b ∈ S, F a b) < threshold D S.card*D) ∧
      (∀ b ∈ S, 100*(∑ a ∈ U, F a b) < threshold D S.card*D)
    · obtain ⟨sz,r,c⟩ := endgame
      have hm : 10000*(∑ a ∈ U, ∑ b ∈ S, F a b) +
          threshold D S.card * threshold D S.card * D * D ≤ 100*threshold D S.card*S.card*D := by
        nlinarith only [account,Nat.mul_le_mul_right D credit]
      obtain ⟨g,gi,gok⟩ := complete_inside8 U S F sz r c hm
      obtain ⟨v,_⟩ := card_pos.mp (show S.card > 0 by omega)
      let f (a : W) := if h : a ∈ U then g ⟨a,h⟩ else v
      have ok (a : W) (h : a ∈ U) : f a ∈ S ∧ F a (f a) = 0 := by
        simp only [f,dif_pos h]
        exact gok ⟨a,h⟩
      refine ⟨f,fun a ha => (ok a ha).2,?_, fun a ha b hb _ => cl _ (ok a ha).1 _ (ok b hb).1⟩
      intro a ha b hb eq
      change a ∈ U at ha
      change b ∈ U at hb
      simp only [f,dif_pos ha,dif_pos hb] at eq
      exact congrArg Subtype.val (gi eq)
    obtain ⟨x,hx,y,z,hcase⟩ := choose_cell8 threshold th J C U S F size big band dp gap order cap deg low
      few total old wide le row top col endgame
    let A := J.neighborFinset x
    let B := C.neighborFinset y
    let G (a : W) (b : V) := F a b + (if a ∈ A ∧ b ∈ B then 1 else 0)
    let H (a : W) (b : V) := G a b + if b = y then 1 else 0
    let T := U.erase x
    let R := S.erase y
    let u := if y ∈ S then t else t+1
    have sub : T ⊆ U := erase_subset _ _
    have sr : R ⊆ S := erase_subset _ _
    have cnt : T.card + 1 = U.card := card_erase_add_one hx
    have sz : R.card ≤ T.card ∧ T.card + u = R.card+k := by
      dsimp [R,u]
      rcases hcase with h|h
      · rw [card_erase_of_mem h.1,if_pos h.1]; omega
      · rw [erase_eq_of_notMem h.1,if_neg h.1]; omega
    have small : R.card ≤ D := (card_le_card sr).trans cap
    have tot := charge_step J U x hx D F y B (deg _) old
    have split (b) (hb : b ∈ R) (a) : H a b = G a b := by
      simp [H,(mem_erase.mp hb).1]
    have upd : 10000*k*(∑ a ∈ T, ∑ b ∈ R, H a b) + k*penalty D R.card*D ≤ 1900*u*D*D ∧
        (∀ a ∈ T, a ∈ (T.filter fun a => 665*D < 1000*(∑ b ∈ R, H a b)) →
      (∑ b ∈ R, H a b) +
      (T.filter fun a => 665*D < 1000*(∑ b ∈ R, H a b)).card ≤ R.card) ∧
        (∀ b ∈ R, 1000*(∑ a ∈ T, H a b) ≤ 665*D) := by
      rcases hcase with h|h
      · obtain ⟨hy,priority,high⟩ := h
        have eq (a) (b) (hb : b ∈ R) : H a b = F a b := by
          rw [split b hb]
          have nb : b ∉ B := fun hb' => cl _ hy _ (sr hb) ((mem_neighborFinset C _ _).mp hb')
          simp [G,nb]
        refine ⟨?_,?_,?_⟩
        · have he : (∑ a ∈ T, ∑ b ∈ R, H a b) = ∑ a ∈ T, ∑ b ∈ R, F a b :=
            sum_congr rfl fun a _ => sum_congr rfl (eq a)
          rw [he, show u = t by simp [u,hy]]
          have pp := pay8 F U S x y D (threshold D S.card) hx hy high
          have hh := pay_step threshold th penalty pe (D := D) (q := S.card) (r := R.card) (card_erase_add_one hy)
          change 100*(∑ a ∈ T, ∑ b ∈ R, F a b) + threshold D S.card*D ≤ _ at pp
          nlinarith only [mass,Nat.mul_le_mul_left k pp,Nat.mul_le_mul_left (k*D) hh]
        · exact safe_erase U S F H x y D hy eq row priority
        · intro b hb
          rw [sum_congr rfl (fun a _ => eq a b hb)]
          exact (Nat.mul_le_mul_left 1000 (sum_le_sum_of_subset sub)).trans (col _ (sr hb))
      · obtain ⟨hy,_,r,c,da,db,prod⟩ := h
        have rs : R = S := erase_eq_of_notMem hy
        have hG (b) (hb : b ∈ S) (a) : H a b = G a b := split b (rs.symm ▸ hb) a
        change (U ∩ A).card ≤ 45 at da
        change 10*threshold D S.card*D + 1000*(S ∩ B).card + D ≤ 1000*S.card at db
        rw [rs]
        refine ⟨?_,?_,?_⟩
        · have he : (∑ a ∈ T, ∑ b ∈ S, H a b) = ∑ a ∈ T, ∑ b ∈ S, G a b :=
            sum_congr rfl fun a _ => sum_congr rfl (fun b hb => hG b hb a)
          rw [he, show u = t+1 by simp [u,hy]]
          have ii : (∑ a ∈ T, ∑ b ∈ S, G a b) ≤
              (∑ a ∈ U, ∑ b ∈ S, F a b) + (U ∩ A).card*(S ∩ B).card :=
            (sum_le_sum_of_subset sub).trans (inc_cost U S A B F)
          change 100*k*(U ∩ A).card*(S ∩ B).card ≤ 19*D*D at prod
          nlinarith only [mass,prod,Nat.mul_le_mul_left k ii]
        · exact safe_add threshold U T A S B F H D dp sub hG top r da db
        · intro b hb
          rw [sum_congr rfl (fun a _ => hG b hb a)]
          have ii : (∑ a ∈ T, G a b) ≤ (∑ a ∈ U, F a b) + (U ∩ A).card := by
            dsimp [G]
            rw [sum_add_distrib,sum_boole]
            exact Nat.add_le_add (sum_le_sum_of_subset sub) (card_le_card fun a ha =>
              mem_inter.mpr ⟨sub (mem_filter.mp ha).1,(mem_filter.mp ha).2.1⟩)
          have := c b hb
          omega
    obtain ⟨f,hf,fi,fb⟩ := ih T.card (by omega) T R H u rfl sz.1 small sz.2
      (fun _ ha _ hb => cl _ (sr ha) _ (sr hb)) upd.1 tot upd.2.1 upd.2.2
    let g (a) := if a = x then y else f a
    have rest (a) (ha : a ∈ T) :
        F a (g a) = 0 ∧ g a ≠ y ∧ (J.Adj x a → ¬ C.Adj y (g a)) := by
      have hg : g a = f a := if_neg (mem_erase.mp ha).1
      rw [hg]
      have hz := hf a ha
      simp only [H,G,A,B,mem_neighborFinset] at hz
      split_ifs at hz; grind
    refine ⟨g,?_,?_,?_⟩
    · intro a ha
      by_cases e : a = x
      · simpa [g,e] using z
      exact (rest _ (mem_erase.mpr ⟨e,ha⟩)).1
    · intro a ha b hb eq
      by_cases ax : a = x
      · by_contra ne
        subst a
        exact (rest b (mem_erase.mpr ⟨Ne.symm ne,hb⟩)).2.1 (eq.symm.trans (if_pos rfl))
      by_cases bx : b = x
      · subst b
        exact ((rest a (mem_erase.mpr ⟨ax,ha⟩)).2.1 (eq.trans (if_pos rfl))).elim
      exact fi (show a ∈ T from mem_erase.mpr ⟨ax,ha⟩) (show b ∈ T from mem_erase.mpr ⟨bx,hb⟩)
        (by simpa [g,ax,bx] using eq)
    intro a ha b hb e
    by_cases ax : a = x
    · subst a
      rw [show g x = y from if_pos rfl]
      exact (rest b (mem_erase.mpr ⟨e.ne.symm,hb⟩)).2.2 e
    by_cases bx : b = x
    · subst b
      rw [show g x = y from if_pos rfl]
      exact fun h => (rest a (mem_erase.mpr ⟨e.ne,ha⟩)).2.2 e.symm h.symm
    simpa only [g, if_neg ax, if_neg bx] using
      fb _ (mem_erase.mpr ⟨ax,ha⟩) _ (mem_erase.mpr ⟨bx,hb⟩) e

/-- The genuinely new interval. The upper and lower endpoints of this
finite statement are both inclusive. -/
theorem interval8 {n D : ℕ} (C : SimpleGraph V) (Q : Finset V)
    (size : Fintype.card V = 2*n-1) (big : 8*D ≤ n) (band : n ≤ 12*D)
    (dp : 100000 ≤ D) (q : Q.card = D) (hc : C.CliqueFree 3)
    (deg : ∀ y, (C.neighborFinset y).card ≤ D)
    (cl : ∀ b ∈ Q, ∀ c ∈ Q, ¬ C.Adj b c)
    (G : SimpleGraph (Fin n)) (gc : G.Connected) (ge : G.edgeSet.ncard ≤ 2*n+1) :
    G.IsContained Cᶜ := by
  have all : ∀ s (X : Type) [Fintype X] (J : SimpleGraph X),
      Fintype.card X = s → s ≤ n → J.Connected → J.edgeSet.ncard ≤ n+s+1 →
      J.IsContained Cᶜ := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro X _ J card le jc budget
      by_cases sm : Fintype.card X ≤ D
      · have hh : Fintype.card X ≤ Fintype.card ↥Q := by simpa [q] using sm
        let f := (Fintype.equivFin X).toEmbedding.trans
          ((Fin.castLEEmb hh).trans (Fintype.equivFin ↥Q).symm.toEmbedding)
        let g := f.trans (Function.Embedding.subtype _)
        refine isContained_iff_exists_le_comap.mpr ⟨g,?_⟩
        intro a b e
        exact (compl_adj C _ _).mpr ⟨g.injective.ne e.ne,cl _ (f a).property _ (f b).property⟩
      by_contra bad
      have minimal : ∀ (U : Type) [Fintype U] (K : SimpleGraph U), K.Connected →
          Fintype.card U < Fintype.card X →
          K.edgeSet.ncard + Fintype.card X ≤ J.edgeSet.ncard + Fintype.card U →
          K.IsContained Cᶜ := by
        intro U _ K kc sz ed
        exact ih (Fintype.card U) (by omega) U K rfl (by omega) kc (by omega)
      have vertex (x : X) : 2*n ≤ Fintype.card X + D*J.degree x := by
        by_contra! few
        have ne : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨y,e⟩ := jc.preconnected.exists_adj_of_nontrivial x
        obtain ⟨f,eq,inj,blue⟩ := fold_edge J Cᶜ jc e
          (fun U _ K kc sz ed => minimal U K kc (by omega) (by omega))
        apply bad
        refine single J C e D ?_ f eq inj blue ?_
        · intro v
          simpa [← Set.ncard_coe_finset] using deg v
        · have d : (J.neighborSet x).ncard = J.degree x := by
            rw [← card_neighborFinset_eq_degree]
            simp [← Set.ncard_coe_finset]
          rw [d,mul_comm,size]
          omega
      have gap := narrow J C hc jc bad deg dp big band size (by omega) (by omega)
        (by omega) vertex minimal
      have few : 1000*Fintype.card X ≤ 147*n := by omega
      have total : 1000*(∑ a, J.degree a) ≤ 2294*n := by
        rw [sum_degrees_eq_twice_card_edges,show J.edgeFinset.card = J.edgeSet.ncard by
          rw [← coe_edgeFinset,Set.ncard_coe_finset]]
        omega
      have low (x : X) : 1853*n ≤ 1000*D*J.degree x := by
        rw [mul_assoc]
        have := vertex x
        omega
      let threshold (D q : ℕ) : ℕ :=
        if 80*D ≤ 100*q then 66 else if 75*D ≤ 100*q then 58 else if 71*D ≤ 100*q then 48 else 35
      let penalty (D q : ℕ) : ℕ :=
        if 80*D ≤ 100*q then 6600*D - 6600*q else if 75*D ≤ 100*q then 5960*D - 5800*q
        else if 71*D ≤ 100*q then 5210*D - 4800*q else 4287*D - 3500*q
      obtain ⟨f,_,inj,ok⟩ := reservoir8 threshold (fun _ _ => rfl) penalty
        (fun _ _ => rfl) J C size big band dp gap (by omega)
        (by omega) deg low few total s univ Q (fun _ _ => 0) 0 (by simpa using card)
        (by rw [q,card_univ]; omega) q.le (by rw [q,card_univ]; omega) cl
        (by simp [q,penalty,show 80*D ≤ 100*D by omega]) (by simp) (by
          intro a _ hit
          have := (mem_filter.mp hit).2
          simp at this) (by simp)
      apply bad
      refine isContained_iff_exists_le_comap.mpr ⟨⟨f,fun a b h => inj (mem_univ a) (mem_univ b) h⟩,?_⟩
      intro a b e
      exact (compl_adj C _ _).mpr ⟨fun h => e.ne (inj (mem_univ a) (mem_univ b) h),
        ok _ (mem_univ _) _ (mem_univ _) e⟩
  exact all n (Fin n) G (Fintype.card_fin n) le_rfl gc (by omega)

/-- Brandt lower bound in the entire range of red maximum degree at most n/8. -/
theorem linear8 : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    G.Connected → G.edgeSet.ncard ≤ 2*n+1 →
    ∀ C : SimpleGraph (Fin (2*n-1)), C.CliqueFree 3 →
    (∀ v, 8*(C.neighborSet v).ncard ≤ n) → G.IsContained Cᶜ := by
  filter_upwards [linear,eventually_ge_atTop 1200000] with n base hn
  intro G hG he C hc hsmall
  let _ : Nonempty (Fin (2*n-1)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨v,_,hv⟩ := Finset.exists_max_image univ
    (fun w => (C.neighborSet w).ncard) univ_nonempty
  let D := (C.neighborSet v).ncard
  have deg (y) : (C.neighborSet y).ncard ≤ D := hv _ (mem_univ y)
  have lin : 8*D ≤ n := hsmall v
  by_cases sm : 12*D ≤ n
  · exact base G hG he C hc (fun w => by have := deg w; omega)
  have bound (y) : (C.neighborFinset y).card ≤ D := by
    simpa [← Set.ncard_coe_finset] using deg y
  apply interval8 C (C.neighborFinset v) (Fintype.card_fin _) lin (by omega) (by omega)
    (by simp [D,← Set.ncard_coe_finset]) hc bound _ G hG he
  intro b hb c hcc red
  exact hc _ (is3Clique_triple_iff.mpr ⟨(mem_neighborFinset C _ _).mp hb,
    (mem_neighborFinset C _ _).mp hcc,red⟩)

end

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1.H2 := by
  classical
  intro h1 h2
  filter_upwards [h1,h2,linear8,eventually_ge_atTop 8] with n two three lin hn
  intro G conn edges C hc cycle below _scale
  let _ : Nonempty (Fin (2*n-1)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨v,_,hv⟩ := Finset.exists_max_image Finset.univ
    (fun a => (C.neighborSet a).ncard) Finset.univ_nonempty
  let D := (C.neighborSet v).ncard
  have deg (a) : (C.neighborSet a).ncard ≤ D := hv a (Finset.mem_univ _)
  by_cases lowD : 8*D ≤ n
  · exact lin G conn edges C hc (fun a => by have := deg a; omega)
  have mid : n < 8*D := by omega
  by_cases big : D+1 = n
  · exact endpoint hn G edges C hc v big
  have bound : D + 2 ≤ n := by have : D < n := below v; omega
  have dp : 0 < D := by
    by_contra! z
    have : D = 0 := by omega
    rw [this] at mid
    omega
  have all : ∀ l (W : Type) [Fintype W] (J : SimpleGraph W),
      Fintype.card W = l → l ≤ n → J.Connected → J.edgeSet.ncard ≤ n+l+1 →
      J.IsContained Cᶜ := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro W _ J size le jc budget
      by_contra bad
      have large : D < Fintype.card W := by
        by_contra! sm
        apply bad
        apply IsContained.trans _
          (OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1.embed_large_neighborhood
            (⊤ : SimpleGraph (Fin (Fintype.card W))) C hc v sm)
        let k := Fintype.equivFin W
        refine isContained_iff_exists_le_comap.mpr ⟨k.toEmbedding, ?_⟩
        intro x y e
        exact k.injective.ne (J.ne_of_adj e)
      have shrink (x y : W) (e : J.Adj x y) :
          ∃ f : W → Fin (2*n-1), f x = f y ∧
            (∀ a b, a ≠ x → b ≠ x → f a = f b → a = b) ∧
            ∀ a b, J.Adj a b → f a ≠ f b → Cᶜ.Adj (f a) (f b) := by
        apply fold_edge J Cᶜ jc e
        intro U _ K kc s b
        exact ih (Fintype.card U) (by omega) U K rfl (by omega) kc (by omega)
      have vertex (x : W) : 2*n ≤ Fintype.card W + (J.neighborSet x).ncard * D := by
        by_contra! small
        let _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨y,e⟩ := jc.preconnected.exists_adj_of_nontrivial x
        obtain ⟨f,eq,inj,blue⟩ := shrink x y e
        apply bad
        apply single J C e D deg f eq inj blue
        rw [Fintype.card_fin]
        omega
      have pair (x y : W) (e : J.Adj x y)
          (slack : Fintype.card W + ((J.neighborSet x).ncard - 1) * D < 2*n-1) :
          2*n ≤ Fintype.card W + ((J.neighborSet y).ncard - 1) * D := by
        by_contra! small
        obtain ⟨f,eq,inj,blue⟩ := shrink x y e
        obtain ⟨q,_,fq,lq⟩ := fresh J C f e.symm eq.symm ∅ D deg (by
          rw [Fintype.card_fin,Finset.card_empty]; omega)
        obtain ⟨p,pq,fp,lp⟩ := fresh J C f e eq {q} D deg (by
          rw [Fintype.card_fin,Finset.card_singleton]; omega)
        exact bad (unfold_edge J C hc e f eq inj blue p q (by simpa using pq) fp fq lp lq)
      have low (x : W) : 2 ≤ (J.neighborSet x).ncard := by
        by_contra! s
        have k := Nat.mul_le_mul_right D (show (J.neighborSet x).ncard ≤ 1 by omega)
        rw [one_mul] at k
        have := vertex x
        omega
      by_cases d : ∃ x, (J.neighborSet x).ncard = 2
      · have half : n ≤ 2*D := by
          obtain ⟨w,hw⟩ := d
          have h := vertex w
          rw [hw] at h
          omega
        apply bad
        apply two C hc cycle D deg ⟨v,rfl⟩ half bound W J jc large (size.trans_le le)
          (by omega) vertex pair shrink low d
        intro x y e dx
        have b := pair x y e (by rw [dx]; simp only [Nat.reduceSub,one_mul]; omega)
        by_contra! s
        have k := Nat.mul_le_mul_right D (show (J.neighborSet y).ncard - 1 ≤ 1 by omega)
        rw [one_mul] at k
        omega
      · apply bad
        apply three C hc cycle D deg ⟨v,rfl⟩ mid bound W J jc large (size.trans_le le)
          (by omega) vertex pair shrink
        intro x
        have := low x
        have ne : (J.neighborSet x).ncard ≠ 2 := fun h => d ⟨x,h⟩
        omega
  exact all n (Fin n) G (Fintype.card_fin n) le_rfl conn (by omega)

end OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1_H2_R3
