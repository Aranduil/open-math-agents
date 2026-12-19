import OMAReductions.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1

/-!
Contractible edges in the residual Brandt lower bound.
Credit: @qtyan0721. AI-assisted (OpenAI Codex).
The parent split is by the host. Here we minimize over connected graphs
with bounded excess, so that arbitrary edge contractions are allowed.
This differs from minimizing over induced subgraphs of the input.
-/
namespace OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1_H2_R3
open SimpleGraph Filter

/-- The subdivision case. The degree-two vertices are independent.
Their neighbours each obey the stronger external-degree bound. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop, ∀ C : SimpleGraph (Fin (2*n-1)),
  C.CliqueFree 3 → ¬ Nonempty (C →g cycleGraph 5) →
  ∀ D : ℕ, (∀ v, (C.neighborSet v).ncard ≤ D) → (∃ v, (C.neighborSet v).ncard = D) →
  n < (D+2)^2 → D+2 ≤ n →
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
  n < (D+2)^2 → D+2 ≤ n →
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


theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1.H2 := by
  classical
  intro h1 h2
  filter_upwards [h1,h2,eventually_ge_atTop 8] with n two three hn
  intro G conn edges C hc cycle below scale
  let _ : Nonempty (Fin (2*n-1)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨v,_,hv⟩ := Finset.exists_max_image Finset.univ
    (fun a => (C.neighborSet a).ncard) Finset.univ_nonempty
  let D := (C.neighborSet v).ncard
  have deg (a) : (C.neighborSet a).ncard ≤ D := hv a (Finset.mem_univ _)
  have mid := scale D deg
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
      · apply bad
        apply two C hc cycle D deg ⟨v,rfl⟩ mid bound W J jc large (size.trans_le le)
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
