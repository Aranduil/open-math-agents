import OMAReductions.R_gillibert_fair_traversal_R2

-- Reduction gillibert-fair-traversal.R2.H1.R1 of step gillibert-fair-traversal.R2.H1
-- Credit: @GTXFerrari

/-!
# Fair traversal and Cartesian products

Source https://github.com/Gillibert/ConjecturesGillibert/blob/main/fair_traversal_conjecture.tex

A family in the first factor traverses the rows in alternately
opposite directions along a path in the second factor. Thus the
only edges crossing between rows occur at endpoints. The endpoint
counts determine all crossing counts, even before averaging over
the second path. Mixing the two orders then balances every edge.
-/

namespace OMA.R_gillibert_fair_traversal_R2_H1_R1
open SimpleGraph SimpleGraph.Walk Finset OMA.S_gillibert_fair_traversal

variable {V W : Type} [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- The unweighted existence problem, restricted to graphs admitting
neither a smaller connected vertex-transitive spanning graph nor a
nontrivial connected vertex-transitive Cartesian factorization. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → IsVertexTransitive G → 2 ≤ Fintype.card V →
    (¬ ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
        (X : SimpleGraph A) (Y : SimpleGraph B),
      2 ≤ Fintype.card A ∧ 2 ≤ Fintype.card B ∧ X.Connected ∧ Y.Connected ∧
      IsVertexTransitive X ∧ IsVertexTransitive Y ∧ Nonempty ((X □ Y) ≃g G)) →
    (∀ K : SimpleGraph V, K < G → K.Connected → ¬ IsVertexTransitive K) →
    ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian

/-- A strict improvement for positive-cost paths. Prices are
invariant under all graph automorphisms and only the case of
strictly positive total price on every proper connected
vertex-transitive spanning subgraph is required. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet],
    G.Connected → IsVertexTransitive G → 2 ≤ Fintype.card V →
    (¬ ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
        (X : SimpleGraph A) (Y : SimpleGraph B),
      2 ≤ Fintype.card A ∧ 2 ≤ Fintype.card B ∧ X.Connected ∧ Y.Connected ∧
      IsVertexTransitive X ∧ IsVertexTransitive Y ∧ Nonempty ((X □ Y) ≃g G)) →
    ∀ w : Sym2 V → ℚ, (∑ e ∈ G.edgeFinset, w e) = 0 →
    (∀ φ : G ≃g G, ∀ e, w (Sym2.map φ e) = w e) →
    (∀ K : SimpleGraph V, K < G → K.Connected → IsVertexTransitive K →
      ∀ [Fintype K.edgeSet], 0 < ∑ e ∈ K.edgeFinset, w e) →
    ∀ (a b : V) (p : G.Walk a b), p.IsHamiltonian →
      0 < (∑ e ∈ p.edges.toFinset, w e) →
      ∃ (c d : V) (q : G.Walk c d), q.IsHamiltonian ∧
        (∑ e ∈ q.edges.toFinset, w e) < ∑ e ∈ p.edges.toFinset, w e

lemma row_support {a b : V} (p : G.Walk a b) (hp : p.IsHamiltonian)
    (H : SimpleGraph W) (z : W) (x : V) (y : W) :
    (p.boxProdLeft H z).support.count (x,y) = if z = y then 1 else 0 := by
  unfold Walk.boxProdLeft
  erw [Walk.support_map]
  by_cases h : z = y
  · subst z
    rw [if_pos rfl]
    exact (List.count_map_of_injective p.support (fun x => (x,y))
      (fun _ _ e => congrArg Prod.fst e) x).trans (hp x)
  rw [if_neg h]
  apply List.count_eq_zero_of_not_mem
  rintro he
  obtain ⟨u,_,e⟩ := List.mem_map.mp he
  exact h (congrArg Prod.snd e)

lemma row_across {a b : V} (p : G.Walk a b)
    (H : SimpleGraph W) (z : W) (x x' : V) (y : W) :
    (p.boxProdLeft H z).edges.count s((x,y),(x',y)) =
      if z = y then p.edges.count s(x,x') else 0 := by
  unfold Walk.boxProdLeft
  erw [Walk.edges_map]
  by_cases h : z = y
  · subst z
    rw [if_pos rfl]
    exact List.count_map_of_injective p.edges (Sym2.map (fun x => (x,y)))
      (Sym2.map.injective (fun _ _ e => congrArg Prod.fst e)) s(x,x')
  rw [if_neg h]
  apply List.count_eq_zero_of_not_mem
  intro he
  obtain ⟨e,_,he⟩ := List.mem_map.mp he
  induction e using Sym2.inductionOn with
  | _ u v =>
    change s((u,z),(v,z)) = s((x,y),(x',y)) at he
    rcases Sym2.eq_iff.mp he with ha|ha <;> exact h (congrArg Prod.snd ha.1)

lemma row_along {a b : V} (p : G.Walk a b) (z : W) (x : V)
    {y y' : W} (hy : H.Adj y y') :
    (p.boxProdLeft H z).edges.count s((x,y),(x,y')) = 0 := by
  unfold Walk.boxProdLeft
  erw [Walk.edges_map]
  apply List.count_eq_zero_of_not_mem
  intro he
  obtain ⟨e,_,he⟩ := List.mem_map.mp he
  induction e using Sym2.inductionOn with
  | _ u v =>
    change s((u,z),(v,z)) = s((x,y),(x,y')) at he
    simp only [Sym2.eq_iff,Prod.mk.injEq] at he
    exact hy.ne (by grind)

lemma cross_eq (b x : V) (y z w w' : W) :
    s((b,y),(b,z)) = s((x,w),(x,w')) ↔ b = x ∧ s(y,z) = s(w,w') := by
  simp only [Sym2.eq_iff,Prod.mk.injEq]
  tauto

/-- Run a whole family along a walk, reversing every other row.
The second walk need not even be a path. Multiplicities on its
vertices control the horizontal counts and multiplicities on its
edges control the vertical counts. -/
theorem snake_path {I : Type} [Fintype I] {k l : ℕ}
    (a b : I → V) (p : ∀ i, G.Walk (a i) (b i))
    (hp : ∀ i, (p i).IsHamiltonian)
    (he : ∀ x x', G.Adj x x' → ∑ i, (p i).edges.count s(x,x') = k)
    (hs : ∀ x, (∑ i, if a i = x then 1 else 0) = l)
    (ht : ∀ x, (∑ i, if b i = x then 1 else 0) = l)
    {u v : W} (q : H.Walk u v) :
    ∃ (c : I → V) (P : ∀ i, (G □ H).Walk (a i,u) (c i,v)),
      (∀ i x y, (P i).support.count (x,y) = q.support.count y) ∧
      (∀ x x' y, G.Adj x x' →
        ∑ i, (P i).edges.count s((x,y),(x',y)) = q.support.count y * k) ∧
      (∀ x y y', H.Adj y y' →
        ∑ i, (P i).edges.count s((x,y),(x,y')) = q.edges.count s(y,y') * l) := by
  induction q generalizing a b with
  | @nil z =>
    refine ⟨b,fun i => (p i).boxProdLeft H z,?_,?_,?_⟩
    · intro i x y
      simp [row_support _ (hp i),List.count_singleton]
    · intro x x' y h
      by_cases e : z = y <;> simp [row_across,e,he x x' h]
    · intro x y y' h
      simp [row_along _ _ _ h]
  | @cons z w t h q ih =>
    have hr (i) : (p i).reverse.IsHamiltonian := by
      intro x
      rw [support_reverse,List.count_reverse,hp i]
    have hr' (x x') (h : G.Adj x x') :
        ∑ i, (p i).reverse.edges.count s(x,x') = k := by
      simpa only [edges_reverse,List.count_reverse] using he x x' h
    obtain ⟨c,P,vs,ac,al⟩ := ih b a (fun i => (p i).reverse) hr hr' ht hs
    have step (i : I) : (G □ H).Adj (b i,z) (b i,w) := boxProd_adj_right.mpr h
    refine ⟨c,fun i => ((p i).boxProdLeft H z).append (.cons (step i) (P i)),?_,?_,?_⟩
    · intro i x y
      simp only [support_append,support_cons,List.tail_cons,List.count_append,
        row_support _ (hp i),vs,List.count_cons,beq_iff_eq]
      exact Nat.add_comm _ _
    · intro x x' y e
      have diff (i) : s((b i,z),(b i,w)) ≠ s((x,y),(x',y)) := by
        simp only [Ne,Sym2.eq_iff,Prod.mk.injEq]
        have := e.ne
        grind
      simp only [edges_append,edges_cons,List.count_append,row_across,
        List.count_cons,beq_iff_eq,if_neg (diff _),Nat.add_zero,
        sum_add_distrib,ac x x' y e,support_cons]
      by_cases hzy : z = y <;> simp [hzy,he x x' e,add_mul,add_comm]
    · intro x y y' e
      simp only [edges_append,edges_cons,List.count_append,row_along _ _ _ e,
        Nat.zero_add,List.count_cons,beq_iff_eq,cross_eq,sum_add_distrib,al x y y' e]
      by_cases hzw : s(z,w) = s(y,y') <;> simp [hzw,ht,add_mul]

lemma prod_count (u : V × W) (xs : List (V × W)) :
    @List.count _ instBEqOfDecidableEq u xs = xs.count u := by
  induction xs with
  | nil => rfl
  | cons a l ih => simp only [List.count_cons,beq_iff_eq,ih]

/-- The horizontal coverage multiplies by the size of the second
family. The vertical coverage multiplies by the first family's
common number of starts at a vertex. -/
theorem snake_counts {I J : Type} [Fintype I] [Fintype J] {k l d : ℕ}
    (a b : I → V) (p : ∀ i, G.Walk (a i) (b i))
    (hp : ∀ i, (p i).IsHamiltonian)
    (he : ∀ x x', G.Adj x x' → ∑ i, (p i).edges.count s(x,x') = k)
    (hs : ∀ x, (∑ i, if a i = x then 1 else 0) = l)
    (ht : ∀ x, (∑ i, if b i = x then 1 else 0) = l)
    (u v : J → W) (q : ∀ j, H.Walk (u j) (v j))
    (hq : ∀ j, (q j).IsHamiltonian)
    (hf : ∀ y y', H.Adj y y' → ∑ j, (q j).edges.count s(y,y') = d) :
    ∃ (A B : J × I → V × W) (P : ∀ i, (G □ H).Walk (A i) (B i)),
      (∀ i, (P i).IsHamiltonian) ∧
      (∀ x x' y, G.Adj x x' →
        ∑ i, (P i).edges.count s((x,y),(x',y)) = Fintype.card J * k) ∧
      (∀ x y y', H.Adj y y' →
        ∑ i, (P i).edges.count s((x,y),(x,y')) = d * l) := by
  choose c P spec using fun j => snake_path a b p hp he hs ht (q j)
  refine ⟨fun ji => (a ji.2,u ji.1),fun ji => (c ji.1 ji.2,v ji.1),
    fun ji => P ji.1 ji.2,?_,?_,?_⟩
  · rintro ⟨j,i⟩ ⟨x,y⟩
    rw [prod_count]
    exact ((spec j).1 i x y).trans (hq j y)
  · intro x x' y e
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ _j : J, k := sum_congr rfl (fun j _ => by
        simpa only [hq j y,one_mul] using (spec j).2.1 x x' y e)
      _ = _ := by simp
  · intro x y y' e
    rw [Fintype.sum_prod_type,← hf y y' e,sum_mul]
    exact sum_congr rfl (fun j _ => (spec j).2.2 x y y' e)

lemma iso_count {a b : V} (p : G.Walk a b) (φ : G ≃g H) (x y : V) :
    (p.map φ.toHom).edges.count s(φ x, φ y) = p.edges.count s(x,y) := by
  rw [edges_map]
  exact List.count_map_of_injective p.edges (Sym2.map (φ : V → W))
    (Sym2.map.injective φ.injective) s(x,y)

/-- Transport a family back through the coordinate transposition. -/
lemma swap_family {I : Type} [Fintype I] {m n : ℕ}
    (a b : I → W × V) (p : ∀ i, (H □ G).Walk (a i) (b i))
    (hp : ∀ i, (p i).IsHamiltonian)
    (ha : ∀ y y' x, H.Adj y y' →
      ∑ i, (p i).edges.count s((y,x),(y',x)) = n)
    (hb : ∀ y x x', G.Adj x x' →
      ∑ i, (p i).edges.count s((y,x),(y,x')) = m) :
    ∃ (A B : I → V × W) (P : ∀ i, (G □ H).Walk (A i) (B i)),
      (∀ i, (P i).IsHamiltonian) ∧
      (∀ x x' y, G.Adj x x' →
        ∑ i, (P i).edges.count s((x,y),(x',y)) = m) ∧
      (∀ x y y', H.Adj y y' →
        ∑ i, (P i).edges.count s((x,y),(x,y')) = n) := by
  let f := H.boxProdComm G
  refine ⟨fun i => f (a i),fun i => f (b i),fun i => (p i).map f.toHom,
    fun i => (hp i).map (f := f.toHom) f.bijective,?_,?_⟩
  · intro x x' y e
    rw [← hb y x x' e]
    exact sum_congr rfl fun i _ => iso_count (p i) f (y,x) (y,x')
  · intro x y y' e
    rw [← ha y y' x e]
    exact sum_congr rfl fun i _ => iso_count (p i) f (y,x) (y',x)

/-- Positive integral mixtures of families with possibly unequal
coverage. The resulting index type permits repetitions. -/
lemma mix_families {I J : Type} [Fintype I] [Fintype J]
    (a b : I → V) (p : ∀ i, G.Walk (a i) (b i)) (hp : ∀ i, (p i).IsHamiltonian)
    (u v : J → V) (q : ∀ j, G.Walk (u j) (v j)) (hq : ∀ j, (q j).IsHamiltonian)
    {s t k : ℕ} (hs : 0 < s) (hi : 0 < Fintype.card I) (hk : 0 < k)
    (he : ∀ x y, G.Adj x y →
      s * (∑ i, (p i).edges.count s(x,y)) + t * (∑ j, (q j).edges.count s(x,y)) = k) :
    ∃ (I : Type) (_ : Fintype I) (k : ℕ), 0 < Fintype.card I ∧ 0 < k ∧
      ∃ (a b : I → V) (p : ∀ i, G.Walk (a i) (b i)),
        (∀ i, (p i).IsHamiltonian) ∧
        ∀ x y, G.Adj x y → ∑ i, (p i).edges.count s(x,y) = k := by
  let K := (Fin s × I) ⊕ (Fin t × J)
  let A : K → V := Sum.elim (fun z => a z.2) (fun z => u z.2)
  let B : K → V := Sum.elim (fun z => b z.2) (fun z => v z.2)
  let P : ∀ z, G.Walk (A z) (B z) := fun z =>
    match z with
    | .inl i => p i.2
    | .inr j => q j.2
  have nonempty : Nonempty K := ⟨Sum.inl (⟨0,hs⟩,(Fintype.card_pos_iff.mp hi).some)⟩
  refine ⟨K,inferInstance,k,Fintype.card_pos_iff.mpr nonempty,hk,A,B,P,?_,?_⟩
  · rintro (i|j)
    · exact hp i.2
    · exact hq j.2
  · intro x y e
    change (∑ z : (Fin s × I) ⊕ (Fin t × J), (P z).edges.count s(x,y)) = k
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
    change (∑ _ : Fin s, ∑ i, (p i).edges.count s(x,y)) +
      (∑ _ : Fin t, ∑ j, (q j).edges.count s(x,y)) = k
    simpa using he x y e

lemma mix_eq {a b c d : ℕ} (h : b < a) (h' : c < d) :
    (d-c) * a + (a-b) * c = (d-c) * b + (a-b) * d := by
  have e := Nat.sub_add_cancel h.le
  have f := Nat.sub_add_cancel h'.le
  calc
    _ = (d-c) * ((a-b)+b) + (a-b) * c := by rw [e]
    _ = (d-c) * b + (a-b) * ((d-c)+c) := by ring
    _ = _ := by rw [f]

/-- Given uniform endpoint distributions, each direction of
traversal covers its own edges more heavily. Use the two excesses,
interchanged, as multiplicities. -/
theorem mix_snakes {I J : Type} [Fintype I] [Fintype J] {k l d f : ℕ}
    (hl : l < k) (hk : k ≤ Fintype.card I) (hf : f < d) (hd : d ≤ Fintype.card J)
    (a b : I → V) (p : ∀ i, G.Walk (a i) (b i))
    (hp : ∀ i, (p i).IsHamiltonian)
    (he : ∀ x x', G.Adj x x' → ∑ i, (p i).edges.count s(x,x') = k)
    (hs : ∀ x, (∑ i, if a i = x then 1 else 0) = l)
    (ht : ∀ x, (∑ i, if b i = x then 1 else 0) = l)
    (u v : J → W) (q : ∀ j, H.Walk (u j) (v j))
    (hq : ∀ j, (q j).IsHamiltonian)
    (hd' : ∀ y y', H.Adj y y' → ∑ j, (q j).edges.count s(y,y') = d)
    (hu : ∀ y, (∑ j, if u j = y then 1 else 0) = f)
    (hv : ∀ y, (∑ j, if v j = y then 1 else 0) = f) :
    ∃ (I : Type) (_ : Fintype I) (k : ℕ), 0 < Fintype.card I ∧ 0 < k ∧
      ∃ (a b : I → V × W) (p : ∀ i, (G □ H).Walk (a i) (b i)),
        (∀ i, (p i).IsHamiltonian) ∧
        ∀ x y, (G □ H).Adj x y → ∑ i, (p i).edges.count s(x,y) = k := by
  obtain ⟨A,B,P,hP,hx,hy⟩ := snake_counts a b p hp he hs ht u v q hq hd'
  obtain ⟨C,D,Q,hQ,hy',hx'⟩ := snake_counts u v q hq hd' hu hv a b p hp he
  obtain ⟨U,T,R,hR,hx'',hy''⟩ := swap_family C D Q hQ hy' hx'
  have kp : 0 < k := by omega
  have dp : 0 < d := by omega
  have e : d*l < Fintype.card J * k :=
    (Nat.mul_lt_mul_of_pos_left hl dp).trans_le (Nat.mul_le_mul_right _ hd)
  have e' : k*f < Fintype.card I * d :=
    (Nat.mul_lt_mul_of_pos_left hf kp).trans_le (Nat.mul_le_mul_right _ hk)
  have hji : 0 < Fintype.card (J × I) := by
    rw [Fintype.card_prod]
    exact Nat.mul_pos (dp.trans_le hd) (kp.trans_le hk)
  have pos : 0 < (Fintype.card I*d-k*f) * (Fintype.card J*k) +
      (Fintype.card J*k-d*l) * (k*f) :=
    Nat.add_pos_left (Nat.mul_pos (Nat.sub_pos_of_lt e') (by omega)) _
  refine mix_families A B P hP U T R hR (t := Fintype.card J*k-d*l)
    (Nat.sub_pos_of_lt e') hji pos ?_
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  change G.Adj x x' ∧ y = y' ∨ H.Adj y y' ∧ x = x' at h
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
  · rw [hx x x' y h,hx'' x x' y h]
  · rw [hy x y y' h,hy'' x y y' h]
    exact (mix_eq e e').symm

lemma count_edges {a b : V} (p : G.Walk a b) (hp : p.IsHamiltonian) (e : Sym2 V) :
    p.edges.count e = if e ∈ p.edges then 1 else 0 := by
  split
  · exact List.count_eq_one_of_mem hp.isPath.isTrail.edges_nodup (by assumption)
  · exact List.count_eq_zero_of_not_mem (by assumption)

/-- Two double counts bound the endpoint multiplicity strictly
below the edge multiplicity. The strict inequality uses simplicity. -/
theorem size_bounds [Fintype V] {I : Type} [Fintype I] {k l : ℕ}
    (hn : 2 ≤ Fintype.card V) (hi : 0 < Fintype.card I) (hk : 0 < k)
    (hc : Fintype.card V * l = Fintype.card I)
    (a b : I → V) (p : ∀ i, G.Walk (a i) (b i))
    (hp : ∀ i, (p i).IsHamiltonian)
    (he : ∀ x x', G.Adj x x' → ∑ i, (p i).edges.count s(x,x') = k) :
    l < k ∧ k ≤ Fintype.card I := by
  classical
  let _ := Fintype.ofFinite G.edgeSet
  have used (e : Sym2 V) (h : e ∈ G.edgeFinset) :
      ∑ i, (p i).edges.count e = k := by
    induction e using Sym2.inductionOn with
    | _ x y => exact he x y ((G.mem_edgeSet).mp (mem_edgeFinset.mp h))
  have row (i : I) : ∑ e ∈ G.edgeFinset, (p i).edges.count e = Fintype.card V - 1 := by
    rw [← (hp i).length_eq,← length_edges,← List.sum_toFinset_count_eq_length]
    symm
    apply sum_subset
    · intro e h
      exact mem_edgeFinset.mpr ((p i).edges_subset_edgeSet (List.mem_toFinset.mp h))
    · intro e _ h
      exact List.count_eq_zero_of_not_mem (by simpa using h)
  have eq : Fintype.card I * (Fintype.card V - 1) = G.edgeFinset.card * k := by
    calc
      _ = ∑ i, ∑ e ∈ G.edgeFinset, (p i).edges.count e := by simp [row]
      _ = ∑ _e ∈ G.edgeFinset, k := by rw [sum_comm]; exact sum_congr rfl used
      _ = _ := by simp
  have np : 0 < Fintype.card V - 1 := by omega
  constructor
  · have lt : G.edgeFinset.card < Fintype.card V * (Fintype.card V - 1) := by
      apply lt_of_le_of_lt card_edgeFinset_le_card_choose_two
      rw [Nat.choose_two_right]
      exact Nat.div_lt_self (Nat.mul_pos (by omega) np) (by decide)
    apply Nat.lt_of_mul_lt_mul_left (a := Fintype.card V * (Fintype.card V - 1))
    calc
      _ = Fintype.card V * l * (Fintype.card V - 1) := by ring
      _ = G.edgeFinset.card * k := by rw [hc,eq]
      _ < _ := Nat.mul_lt_mul_of_pos_right lt hk
  · have pos : 0 < G.edgeFinset.card * k := eq ▸ Nat.mul_pos hi np
    have epos : 0 < G.edgeFinset.card := Nat.pos_of_mul_pos_right pos
    obtain ⟨e,he'⟩ := Finset.card_pos.mp epos
    rw [← used e he']
    calc
      _ ≤ ∑ _i : I, 1 := by
        refine sum_le_sum fun i _ => ?_
        rw [count_edges _ (hp i)]
        split <;> omega
      _ = _ := by simp

lemma endpoints [Fintype V] (vt : IsVertexTransitive G)
    [Fintype (G ≃g G)] {I : Type} [Fintype I] (a : I → V) (v : V) :
    ∃ l : ℕ, Fintype.card V * l = Fintype.card ((G ≃g G) × I) ∧
      ∀ x, (∑ t : (G ≃g G) × I, if t.1 (a t.2) = x then 1 else 0) = l := by
  let f := fun (t : (G ≃g G) × I) => t.1 (a t.2)
  let l : ℕ := ∑ t, if f t = v then 1 else 0
  have const (x) : (∑ t, if f t = x then 1 else 0) = l := by
    obtain ⟨ψ,hψ⟩ := vt x v
    let σ : (G ≃g G) ≃ (G ≃g G) :=
      { toFun := fun φ => φ.trans ψ
        invFun := fun φ => φ.trans ψ.symm
        left_inv := fun φ => RelIso.ext fun y => ψ.symm_apply_apply (φ y)
        right_inv := fun φ => RelIso.ext fun y => ψ.apply_symm_apply (φ y) }
    unfold l
    apply Fintype.sum_equiv (σ.prodCongr (Equiv.refl I))
    intro t
    change (if f t = x then 1 else 0) = if ψ (f t) = v then 1 else 0
    rw [← hψ]
    simp only [ψ.injective.eq_iff]
  refine ⟨l,?_,const⟩
  calc
    _ = ∑ x : V, ∑ t, if f t = x then 1 else 0 := by simp_rw [const]; simp
    _ = _ := by rw [sum_comm]; simp

/-- Translate the entire family under every automorphism. The
edge weights stay uniform and both endpoint counts become uniform. -/
lemma normalize_family [Fintype V] (hn : 2 ≤ Fintype.card V)
    (vt : IsVertexTransitive G)
    (fair :
      ∃ (I : Type) (_ : Fintype I) (k : ℕ), 0 < Fintype.card I ∧ 0 < k ∧
        ∃ (a b : I → V) (p : ∀ i, G.Walk (a i) (b i)),
          (∀ i, (p i).IsHamiltonian) ∧
          ∀ x y, G.Adj x y → ∑ i, (p i).edges.count s(x,y) = k) :
    ∃ (I : Type) (_ : Fintype I) (k l : ℕ), l < k ∧ k ≤ Fintype.card I ∧
      ∃ (a b : I → V) (p : ∀ i, G.Walk (a i) (b i)),
        (∀ i, (p i).IsHamiltonian) ∧
        (∀ x x', G.Adj x x' → ∑ i, (p i).edges.count s(x,x') = k) ∧
        (∀ x, (∑ i, if a i = x then 1 else 0) = l) ∧
         ∀ x, (∑ i, if b i = x then 1 else 0) = l := by
  classical
  obtain ⟨I,fi,k,hi,hk,a,b,p,hp,he⟩ := fair
  let _ : Fintype (G ≃g G) := Fintype.ofInjective (fun φ : G ≃g G => (φ : V → V))
    (fun _ _ e => RelIso.ext (congrFun e))
  have ap : 0 < Fintype.card (G ≃g G) := Fintype.card_pos_iff.mpr ⟨RelIso.refl _⟩
  let K := (G ≃g G) × I
  let A := fun t : K => t.1 (a t.2)
  let B := fun t : K => t.1 (b t.2)
  let P : ∀ t, G.Walk (A t) (B t) := fun t => (p t.2).map t.1.toHom
  have hP (t) : (P t).IsHamiltonian := (hp t.2).map (f := t.1.toHom) t.1.bijective
  have hE (x y : V) (e : G.Adj x y) :
      ∑ t, (P t).edges.count s(x,y) = Fintype.card (G ≃g G) * k := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ _φ : G ≃g G, k := by
        refine sum_congr rfl fun φ _ => ?_
        rw [← he _ _ (φ.symm.map_adj_iff.mpr e)]
        apply sum_congr rfl
        intro i _
        simpa only [RelIso.apply_symm_apply] using iso_count (p i) φ (φ.symm x) (φ.symm y)
      _ = _ := by simp
  have nv : 0 < Fintype.card V := by omega
  let v := (Fintype.card_pos_iff.mp nv).some
  obtain ⟨l,hl,hs⟩ := endpoints vt a v
  obtain ⟨l',hl',ht⟩ := endpoints vt b v
  have eq := Nat.eq_of_mul_eq_mul_left nv (hl'.trans hl.symm)
  subst l'
  have pos : 0 < Fintype.card K := by rw [Fintype.card_prod]; exact Nat.mul_pos ap hi
  obtain ⟨h1,h2⟩ := size_bounds hn pos (Nat.mul_pos ap hk) hl A B P hP hE
  exact ⟨K,inferInstance,_,_,h1,h2,A,B,P,hP,hE,hs,ht⟩

/-- Unconditional product closure for two nontrivial finite
vertex-transitive factors admitting fair traversals. -/
theorem product_fair [Fintype V] [Fintype W] (vg : IsVertexTransitive G)
    (vh : IsVertexTransitive H) (ng : 2 ≤ Fintype.card V) (nh : 2 ≤ Fintype.card W)
    (fg :
      ∃ (I : Type) (_ : Fintype I) (k : ℕ), 0 < Fintype.card I ∧ 0 < k ∧
        ∃ (a b : I → V) (p : ∀ i, G.Walk (a i) (b i)),
          (∀ i, (p i).IsHamiltonian) ∧
          ∀ x y, G.Adj x y → ∑ i, (p i).edges.count s(x,y) = k)
    (fh :
      ∃ (I : Type) (_ : Fintype I) (k : ℕ), 0 < Fintype.card I ∧ 0 < k ∧
        ∃ (a b : I → W) (p : ∀ i, H.Walk (a i) (b i)),
          (∀ i, (p i).IsHamiltonian) ∧
          ∀ x y, H.Adj x y → ∑ i, (p i).edges.count s(x,y) = k) :
    ∃ (I : Type) (_ : Fintype I) (k : ℕ), 0 < Fintype.card I ∧ 0 < k ∧
      ∃ (a b : I → V × W) (p : ∀ i, (G □ H).Walk (a i) (b i)),
        (∀ i, (p i).IsHamiltonian) ∧
        ∀ x y, (G □ H).Adj x y → ∑ i, (p i).edges.count s(x,y) = k := by
  obtain ⟨I,fi,k,l,lk,ki,a,b,p,hp,he,hs,ht⟩ := normalize_family ng vg fg
  obtain ⟨J,fj,d,f,fd,dj,u,v,q,hq,hg,hu,hv⟩ := normalize_family nh vh fh
  exact mix_snakes lk ki fd dj a b p hp he hs ht u v q hq hg hu hv

lemma fair_iso (φ : G ≃g H)
    (fg :
      ∃ (I : Type) (_ : Fintype I) (k : ℕ), 0 < Fintype.card I ∧ 0 < k ∧
        ∃ (a b : I → V) (p : ∀ i, G.Walk (a i) (b i)),
          (∀ i, (p i).IsHamiltonian) ∧
          ∀ x y, G.Adj x y → ∑ i, (p i).edges.count s(x,y) = k) :
    ∃ (I : Type) (_ : Fintype I) (k : ℕ), 0 < Fintype.card I ∧ 0 < k ∧
      ∃ (a b : I → W) (p : ∀ i, H.Walk (a i) (b i)),
        (∀ i, (p i).IsHamiltonian) ∧
        ∀ x y, H.Adj x y → ∑ i, (p i).edges.count s(x,y) = k := by
  obtain ⟨I,fi,k,hi,hk,a,b,p,hp,he⟩ := fg
  refine ⟨I,fi,k,hi,hk,fun i => φ (a i),fun i => φ (b i),
    fun i => (p i).map φ.toHom,fun i => (hp i).map (f := φ.toHom) φ.bijective,?_⟩
  intro x y e
  rw [← he _ _ (φ.symm.map_adj_iff.mpr e)]
  apply sum_congr rfl
  intro i _
  simpa only [RelIso.apply_symm_apply] using iso_count (p i) φ (φ.symm x) (φ.symm y)

theorem indexed_iff :
    (∃ (I : Type) (_ : Fintype I) (k : ℕ), 0 < Fintype.card I ∧ 0 < k ∧
      ∃ (a b : I → V) (p : ∀ i, G.Walk (a i) (b i)),
        (∀ i, (p i).IsHamiltonian) ∧
        ∀ x y, G.Adj x y → ∑ i, (p i).edges.count s(x,y) = k) ↔
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
      ∃ (a b : Fin r → V) (p : ∀ i, G.Walk (a i) (b i)),
        (∀ i, (p i).IsHamiltonian) ∧
        ∀ e ∈ G.edgeSet, (univ.filter fun i => e ∈ (p i).edges).card = k := by
  constructor
  · rintro ⟨I,fi,k,hi,hk,a,b,p,hp,he⟩
    let g := (Fintype.equivFin I).symm
    refine ⟨Fintype.card I,k,hi,hk,a ∘ g,b ∘ g,fun i => p (g i),fun i => hp (g i),?_⟩
    intro e ee
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [card_filter,← he x y ((G.mem_edgeSet).mp ee),
        ← Equiv.sum_comp g (fun i => (p i).edges.count s(x,y))]
      exact sum_congr rfl (fun i _ => (count_edges _ (hp (g i)) _).symm)
  · rintro ⟨r,k,hr,hk,a,b,p,hp,he⟩
    refine ⟨Fin r,inferInstance,k,by simpa,hk,a,b,p,hp,?_⟩
    intro x y e
    rw [← he s(x,y) ((G.mem_edgeSet).mpr e),card_filter]
    exact sum_congr rfl (fun i _ => count_edges _ (hp i) _)

-- The following three lemmas are from the earlier rational
-- separation reduction by @marksbuild.
-- Credit: @marksbuild
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/reductions/gillibert-fair-traversal.R1.H2.R3.lean#L11-L26 (via LTS Wiki)
lemma between {ι : Type} (L U : Finset ι) (q : ι → ℚ)
    (h : ∀ i ∈ L, ∀ j ∈ U, q i < q j) :
    ∃ t : ℚ, (∀ i ∈ L, q i < t) ∧ (∀ j ∈ U, t < q j) := by
  by_cases hl : L.Nonempty
  · obtain ⟨i,hi,hm⟩ := L.exists_max_image q hl
    by_cases hu : U.Nonempty
    · obtain ⟨j,hj,hn⟩ := U.exists_min_image q hu
      obtain ⟨t,a,b⟩ := exists_between (h i hi j hj)
      exact ⟨t, fun x hx => (hm x hx).trans_lt a, fun x hx => b.trans_le (hn x hx)⟩
    exact ⟨q i + 1, fun x hx => (hm x hx).trans_lt (by linarith),
      fun x hx => (hu ⟨x,hx⟩).elim⟩
  by_cases hu : U.Nonempty
  · obtain ⟨j,hj,hn⟩ := U.exists_min_image q hu
    exact ⟨q j - 1, fun x hx => (hl ⟨x,hx⟩).elim,
      fun x hx => lt_of_lt_of_le (by linarith) (hn x hx)⟩
  exact ⟨0,fun x hx => (hl ⟨x,hx⟩).elim, fun x hx => (hu ⟨x,hx⟩).elim⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/reductions/gillibert-fair-traversal.R1.H2.R3.lean#L30-L105 (via LTS Wiki)
set_option maxHeartbeats 1500000 in
lemma separate {E : Type} (C : Set (E → ℤ))
    (mix : ∀ x ∈ C, ∀ y ∈ C, ∀ m n : ℕ, 0 < m → 0 < n →
      (fun i => (m : ℤ)*x i + (n : ℤ)*y i) ∈ C)
    (s : Finset E) (avoid : ∀ x ∈ C, ¬∀ i ∈ s, x i = 0)
    (A : Finset (E → ℤ)) (ha : ∀ x ∈ A, x ∈ C) :
    ∃ w : E → ℚ, ∀ x ∈ A, 0 < ∑ i ∈ s, w i * x i := by
  classical
  induction s using Finset.induction_on generalizing C A with
  | empty =>
    exact ⟨0, fun x hx => (avoid x (ha x hx) (by simp)).elim⟩
  | @insert e s he ih =>
    let Z := {x ∈ A | x e = 0}
    let P := {x ∈ A | 0 < x e}
    let N := {x ∈ A | x e < 0}
    let pair (x y : E → ℤ) := fun i => -(y e)*x i + x e*y i
    let B := Z ∪ (P ×ˢ N).image (fun z => pair z.1 z.2)
    let D := {x ∈ C | x e = 0}
    have dm : ∀ x ∈ D, ∀ y ∈ D, ∀ m n : ℕ, 0 < m → 0 < n →
        (fun i => (m : ℤ)*x i + (n : ℤ)*y i) ∈ D := by
      intro x hx y hy m n hm hn
      exact ⟨mix x hx.1 y hy.1 m n hm hn,by simp [hx.2,hy.2]⟩
    have da : ∀ x ∈ D, ¬∀ i ∈ s, x i = 0 := by
      intro x hx hz
      exact avoid x hx.1 (by simpa using And.intro hx.2 hz)
    have db : ∀ x ∈ B, x ∈ D := by
      intro x hx
      rcases mem_union.mp hx with hz | hp
      · exact ⟨ha x (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
      obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hp
      obtain ⟨hu,hv⟩ := mem_product.mp huv
      obtain ⟨au,pu⟩ := mem_filter.mp hu
      obtain ⟨av,nv⟩ := mem_filter.mp hv
      change 0 < u e at pu
      change v e < 0 at nv
      have hh := mix u (ha u au) v (ha v av) (-v e).toNat (u e).toNat (by omega) (by omega)
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ -v e), Int.toNat_of_nonneg pu.le] at hh
      exact ⟨hh,by dsimp [pair]; ring⟩
    obtain ⟨w,hw⟩ := ih D dm da B db
    let c (x : E → ℤ) := ∑ i ∈ s, w i * x i
    let q (x : E → ℤ) := -c x / x e
    have ord : ∀ x ∈ P, ∀ y ∈ N, q x < q y := by
      intro x px y ny
      have h := hw (pair x y) (mem_union_right _ (mem_image.mpr
        ⟨(x,y),mem_product.mpr ⟨px,ny⟩,rfl⟩))
      have hpos : (0 : ℚ) < x e := by exact_mod_cast (mem_filter.mp px).2
      have hneg : (y e : ℚ) < 0 := by exact_mod_cast (mem_filter.mp ny).2
      have hlin : 0 < -(y e : ℚ)*c x + (x e : ℚ)*c y := by
        unfold c
        rw [mul_sum,mul_sum,← sum_add_distrib]
        convert h using 1
        apply sum_congr rfl
        intro i _
        dsimp [pair]
        push_cast
        ring
      unfold q
      rw [div_lt_iff₀ hpos, mul_comm, ← mul_div_assoc, lt_div_iff_of_neg hneg]
      linarith
    obtain ⟨t,lo,up⟩ := between P N q ord
    refine ⟨Function.update w e t, fun x hx => ?_⟩
    rw [sum_insert he, Function.update_self]
    have eq : ∑ i ∈ s, Function.update w e t i * (x i : ℚ) = c x := by
      apply sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (show i ≠ e from fun h => he (h ▸ hi))]
    rw [eq]
    rcases lt_trichotomy (x e) 0 with hn | hz | hp
    · have h := (lt_div_iff_of_neg (by exact_mod_cast hn : (x e : ℚ) < 0)).mp
        (up x (mem_filter.mpr ⟨hx,hn⟩))
      linarith
    · rw [hz,Int.cast_zero,mul_zero,zero_add]
      exact hw x (mem_union_left _ (mem_filter.mpr ⟨hx,hz⟩))
    · have h := (div_lt_iff₀ (by exact_mod_cast hp : (0 : ℚ) < x e)).mp
        (lo x (mem_filter.mpr ⟨hx,hp⟩))
      linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/reductions/gillibert-fair-traversal.R1.H2.R3.lean#L107-L133 (via LTS Wiki)
lemma balance {E T : Type} [Fintype E] (v : T → E → ℤ)
    (fin : (Set.range v).Finite)
    (cheap : ∀ w : E → ℚ, ∃ t, ∑ e, w e * (v t e : ℚ) ≤ 0) :
    ∃ (r : ℕ) (_ : 0 < r) (p : Fin r → T), ∀ e, ∑ i, v (p i) e = 0 := by
  classical
  let C : Set (E → ℤ) := {x | ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (p : I → T),
    ∀ e, x e = ∑ i, v (p i) e}
  have mix : ∀ x ∈ C, ∀ y ∈ C, ∀ m n : ℕ, 0 < m → 0 < n →
      (fun i => (m : ℤ)*x i + (n : ℤ)*y i) ∈ C := by
    rintro x ⟨I,fi,ni,p,hp⟩ y ⟨J,fj,nj,q,hq⟩ m n hm hn
    let K := (Fin m × I) ⊕ (Fin n × J)
    refine ⟨K,inferInstance,⟨Sum.inl (⟨0,hm⟩,ni.some)⟩,
      Sum.elim (fun a => p a.2) (fun b => q b.2),fun e => ?_⟩
    simp [Fintype.sum_sum_type,Fintype.sum_prod_type,hp,hq,K]
  have z : ∃ x ∈ C, ∀ e ∈ (univ : Finset E), x e = 0 := by
    by_contra hn
    have ha : ∀ x ∈ fin.toFinset, x ∈ C := by
      intro x hx
      obtain ⟨t,rfl⟩ := fin.mem_toFinset.mp hx
      exact ⟨Unit,inferInstance,inferInstance,fun _ => t,by simp⟩
    obtain ⟨w,hw⟩ := separate C mix univ (fun x hx he => hn ⟨x,hx,he⟩) _ ha
    obtain ⟨t,ht⟩ := cheap w
    exact (hw (v t) (fin.mem_toFinset.mpr ⟨t,rfl⟩)).not_ge ht
  obtain ⟨x,⟨I,fi,ni,p,hp⟩,hx⟩ := z
  let g := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I,Fintype.card_pos,p ∘ g,fun e => ?_⟩
  exact (Equiv.sum_comp g (fun i => v (p i) e)).trans ((hp e).symm.trans (hx e (mem_univ _)))

lemma path_cost [Fintype G.edgeSet] {a b : V} (p : G.Walk a b) (w : Sym2 V → ℚ) :
    (∑ e ∈ p.edges.toFinset, w e) =
      ∑ e ∈ G.edgeFinset, if e ∈ p.edges then w e else 0 := by
  rw [← sum_filter]
  have h : G.edgeFinset.filter (fun e => e ∈ p.edges) = p.edges.toFinset := by
    ext e
    simp only [mem_filter,mem_edgeFinset,List.mem_toFinset]
    exact ⟨And.right,fun he => ⟨p.edges_subset_edgeSet he,he⟩⟩
  rw [h]

/- Zero-total rational costs detect fair coverage. The reduction
to centered incidence vectors is adapted from the cited proof. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/reductions/gillibert-fair-traversal.R1.H2.R3.lean#L154-L213 (adapted from the LTS proof)
-- Credit: @marksbuild
set_option maxHeartbeats 1800000 in
lemma of_cheap [Fintype V] [Fintype G.edgeSet] (hn : 2 ≤ Fintype.card V)
    (low : ∀ w : Sym2 V → ℚ, (∑ e ∈ G.edgeFinset, w e) = 0 →
      ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian ∧ (∑ e ∈ p.edges.toFinset, w e) ≤ 0) :
    ∃ (I : Type) (_ : Fintype I) (k : ℕ), 0 < Fintype.card I ∧ 0 < k ∧
      ∃ (a b : I → V) (p : ∀ i, G.Walk (a i) (b i)),
        (∀ i, (p i).IsHamiltonian) ∧
        ∀ x y, G.Adj x y → ∑ i, (p i).edges.count s(x,y) = k := by
  classical
  apply indexed_iff.mpr
  obtain ⟨a,b,p,hp,_⟩ := low (fun _ => 0) (by simp)
  have someEdge {x y : V} (q : G.Walk x y) (hq : q.IsHamiltonian) :
      ∃ e : G.edgeSet, e.val ∈ q.edges := by
    have hl : 0 < q.edges.length := by rw [q.length_edges,hq.length_eq]; omega
    obtain ⟨e,he⟩ := List.length_pos_iff_exists_mem.mp hl
    exact ⟨⟨e,q.edges_subset_edgeSet he⟩,he⟩
  obtain ⟨d,_⟩ := someEdge p hp
  let T := Σ x y : V, {q : G.Walk x y // q.IsHamiltonian}
  let edges (t : T) := t.2.2.val.edges
  let hit (t : T) (e : G.edgeSet) : ℤ := if e.val ∈ edges t then 1 else 0
  let v (t : T) (e : G.edgeSet) : ℤ := hit t e - hit t d
  have fin : (Set.range v).Finite := by
    let f (s : Finset (Sym2 V)) (e : G.edgeSet) : ℤ :=
      (if e.val ∈ s then 1 else 0) - (if d.val ∈ s then 1 else 0)
    apply (Set.finite_range f).subset
    rintro _ ⟨t,rfl⟩
    exact ⟨(edges t).toFinset,by funext e; simp [f,v,hit]⟩
  have cheap (w : G.edgeSet → ℚ) : ∃ t, ∑ e, w e * (v t e : ℚ) ≤ 0 := by
    let u (e : G.edgeSet) := w e - if d = e then ∑ j, w j else 0
    have hu : ∑ e, u e = 0 := by simp [u,sum_sub_distrib]
    let cost (z : G.edgeSet → ℤ) := ∑ e, w e * (z e : ℚ)
    have price (t : T) : cost (v t) = ∑ e, if e.val ∈ edges t then u e else 0 := by
      have step : (∑ e, if e.val ∈ edges t then u e else 0) =
          ∑ e, u e * (hit t e : ℚ) := by
        apply sum_congr rfl
        intro e _
        by_cases h : e.val ∈ edges t <;> simp [hit,h]
      rw [step]
      simp only [cost,v,u,Int.cast_sub,mul_sub,sub_mul,sum_sub_distrib,← sum_mul,ite_mul,
        zero_mul,sum_ite_eq,mem_univ,if_true]
    let w' := fun e : Sym2 V => if he : e ∈ G.edgeSet then u ⟨e,he⟩ else 0
    have h' : (∑ e ∈ G.edgeFinset, w' e) = 0 := by
      rw [sum_subtype G.edgeFinset (p := fun e => e ∈ G.edgeSet)
        (fun _ => mem_edgeFinset) w']
      simpa [w'] using hu
    obtain ⟨x,y,q,hq,hcost⟩ := low w' h'
    rw [path_cost q w',sum_subtype G.edgeFinset (p := fun e => e ∈ G.edgeSet)
      (fun _ => mem_edgeFinset) (fun e => if e ∈ q.edges then w' e else 0)] at hcost
    let r : T := ⟨x,y,q,hq⟩
    refine ⟨r,?_⟩
    change cost (v r) ≤ 0
    rw [price]
    simpa [edges,w',r] using hcost
  obtain ⟨r,hr,P,hP⟩ := balance v fin cheap
  let cnt (e : G.edgeSet) := #{i | e.val ∈ edges (P i)}
  have equal (e : G.edgeSet) : cnt e = cnt d := by
    have h := hP e
    simp only [v,sum_sub_distrib,hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
    exact_mod_cast sub_eq_zero.mp h
  have pos : 0 < cnt d := by
    let i : Fin r := ⟨0,hr⟩
    obtain ⟨e,he⟩ := someEdge (P i).2.2.val (P i).2.2.property
    rw [← equal e]
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  exact ⟨r,cnt d,hr,pos,fun i => (P i).1,fun i => (P i).2.1,
    fun i => (P i).2.2.val,fun i => (P i).2.2.property,fun e he => equal ⟨e,he⟩⟩

/-- A strict separating cost stays strictly positive on every
fair connected spanning subgraph, with its original edge weights. -/
theorem positive_subgraph [Fintype G.edgeSet] (w : Sym2 V → ℚ)
    (pos : ∀ (a b : V) (p : G.Walk a b), p.IsHamiltonian →
      0 < ∑ e ∈ p.edges.toFinset, w e)
    (fair :
      ∃ (I : Type) (_ : Fintype I) (k : ℕ), 0 < Fintype.card I ∧ 0 < k ∧
        ∃ (a b : I → V) (p : ∀ i, G.Walk (a i) (b i)),
          (∀ i, (p i).IsHamiltonian) ∧
          ∀ x y, G.Adj x y → ∑ i, (p i).edges.count s(x,y) = k) :
    0 < ∑ e ∈ G.edgeFinset, w e := by
  obtain ⟨I,fi,k,hi,hk,a,b,p,hp,he⟩ := fair
  have total : 0 < ∑ i, ∑ e ∈ (p i).edges.toFinset, w e := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hi
    exact sum_pos (fun j _ => pos _ _ _ (hp j)) ⟨i,mem_univ _⟩
  have one (e : Sym2 V) (ee : e ∈ G.edgeFinset) :
      (∑ i, if e ∈ (p i).edges then w e else 0) = (k : ℚ) * w e := by
    have count : ∑ i, (p i).edges.count e = k := by
      induction e using Sym2.inductionOn with
      | _ x y => exact he x y (G.mem_edgeSet.mp (mem_edgeFinset.mp ee))
    rw [← count,Nat.cast_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [count_edges _ (hp i)]
    split <;> simp
  simp_rw [path_cost _ w] at total
  rw [sum_comm,sum_congr rfl one,← mul_sum] at total
  exact pos_of_mul_pos_right total (by positivity)

lemma price_map (φ : G ≃g G) (w : Sym2 V → ℚ)
    {a b : V} (p : G.Walk a b) :
    (∑ e ∈ (p.map φ.toHom).edges.toFinset, w e) =
      ∑ e ∈ p.edges.toFinset, w (Sym2.map φ e) := by
  rw [edges_map]
  symm
  refine sum_bij (fun e _ => Sym2.map φ e) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,List.mem_toFinset.mp he,rfl⟩)
  · exact fun _ _ _ _ h => Sym2.map.injective φ.injective h
  · intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact ⟨f,List.mem_toFinset.mpr hf,rfl⟩

omit [DecidableEq V] in
lemma total_map [Fintype G.edgeSet] (φ : G ≃g G) (w : Sym2 V → ℚ) :
    (∑ e ∈ G.edgeFinset, w (Sym2.map φ e)) = ∑ e ∈ G.edgeFinset, w e := by
  refine sum_bij (fun e _ => Sym2.map φ e) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he
    exact mem_edgeFinset.mpr (φ.map_mem_edgeSet_iff.mpr (mem_edgeFinset.mp he))
  · exact fun _ _ _ _ h => Sym2.map.injective φ.injective h
  · intro e he
    refine ⟨Sym2.map φ.symm e,mem_edgeFinset.mpr
      (φ.symm.map_mem_edgeSet_iff.mpr (mem_edgeFinset.mp he)),?_⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      change s(φ (φ.symm x),φ (φ.symm y)) = s(x,y)
      simp

/-- Sum over the automorphism group to obtain invariant prices.
A strict obstruction remains strict on every Hamiltonian path. -/
theorem invariant_price [Fintype V] [Fintype G.edgeSet] (w : Sym2 V → ℚ)
    (hw : (∑ e ∈ G.edgeFinset, w e) = 0)
    (pos : ∀ (a b : V) (p : G.Walk a b), p.IsHamiltonian →
      0 < ∑ e ∈ p.edges.toFinset, w e) :
    ∃ u : Sym2 V → ℚ, (∑ e ∈ G.edgeFinset, u e) = 0 ∧
      (∀ φ : G ≃g G, ∀ e, u (Sym2.map φ e) = u e) ∧
      ∀ (a b : V) (p : G.Walk a b), p.IsHamiltonian →
        0 < ∑ e ∈ p.edges.toFinset, u e := by
  classical
  let _ : Fintype (G ≃g G) := Fintype.ofInjective (fun φ : G ≃g G => (φ : V → V))
    (fun _ _ e => RelIso.ext (congrFun e))
  refine ⟨fun e => ∑ φ : G ≃g G, w (Sym2.map φ e),?_,?_,?_⟩
  · rw [sum_comm]
    exact sum_eq_zero (fun φ _ => (total_map φ w).trans hw)
  · intro ψ e
    let σ : (G ≃g G) ≃ (G ≃g G) :=
      { toFun := fun φ => ψ.trans φ
        invFun := fun φ => ψ.symm.trans φ
        left_inv := fun φ => RelIso.ext fun y => congrArg φ (ψ.apply_symm_apply y)
        right_inv := fun φ => RelIso.ext fun y => congrArg φ (ψ.symm_apply_apply y) }
    refine Fintype.sum_equiv σ _ _ (fun φ => ?_)
    rw [Sym2.map_map]
    rfl
  · intro a b p hp
    rw [sum_comm]
    refine sum_pos (fun φ _ => ?_) ⟨RelIso.refl _,mem_univ _⟩
    rw [← price_map φ w p]
    exact pos _ _ _ (hp.map (f := φ.toHom) φ.bijective)

/-- The fixed-graph invariant test is both necessary and sufficient.
The vertex set need not be transitive for this equivalence. -/
theorem fair_iff [Fintype V] [Fintype G.edgeSet] (hn : 2 ≤ Fintype.card V) :
    (∃ (I : Type) (_ : Fintype I) (k : ℕ), 0 < Fintype.card I ∧ 0 < k ∧
      ∃ (a b : I → V) (p : ∀ i, G.Walk (a i) (b i)),
        (∀ i, (p i).IsHamiltonian) ∧
        ∀ x y, G.Adj x y → ∑ i, (p i).edges.count s(x,y) = k) ↔
    ∀ w : Sym2 V → ℚ, (∑ e ∈ G.edgeFinset, w e) = 0 →
      (∀ φ : G ≃g G, ∀ e, w (Sym2.map φ e) = w e) →
      ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian ∧ (∑ e ∈ p.edges.toFinset, w e) ≤ 0 := by
  constructor
  · intro fair w hw _
    by_contra! pos
    exact hw.not_gt (positive_subgraph w pos fair)
  intro good
  apply of_cheap hn
  intro w hw
  by_contra! pos
  obtain ⟨u,zero,inv,strict⟩ := invariant_price w hw pos
  obtain ⟨a,b,p,hp,bound⟩ := good u zero inv
  exact (strict a b p hp).not_ge bound

lemma spanning_path {K : SimpleGraph V} (h : K ≤ G)
    (fair :
      ∃ (I : Type) (_ : Fintype I) (k : ℕ), 0 < Fintype.card I ∧ 0 < k ∧
        ∃ (a b : I → V) (p : ∀ i, K.Walk (a i) (b i)),
          (∀ i, (p i).IsHamiltonian) ∧
          ∀ x y, K.Adj x y → ∑ i, (p i).edges.count s(x,y) = k) :
    ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian := by
  obtain ⟨I,fi,k,hi,_,a,b,p,hp,_⟩ := fair
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hi
  refine ⟨a i,b i,(p i).mapLe h,fun x => ?_⟩
  rw [support_mapLe_eq_support,hp i]

lemma minimum_cost [Fintype V] (w : Sym2 V → ℚ)
    (ex : ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian) :
    ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian ∧
      ∀ (c d : V) (q : G.Walk c d), q.IsHamiltonian →
        (∑ e ∈ p.edges.toFinset, w e) ≤ ∑ e ∈ q.edges.toFinset, w e := by
  classical
  let S : Set (Finset (Sym2 V)) :=
    {s | ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian ∧ p.edges.toFinset = s}
  have f := S.toFinite
  have hs : f.toFinset.Nonempty := by
    obtain ⟨a,b,p,hp⟩ := ex
    exact ⟨_,f.mem_toFinset.mpr ⟨a,b,p,hp,rfl⟩⟩
  obtain ⟨s,h,min⟩ := f.toFinset.exists_min_image (fun s => ∑ e ∈ s, w e) hs
  obtain ⟨a,b,p,hp,rfl⟩ := f.mem_toFinset.mp h
  exact ⟨a,b,p,hp,fun c d q hq => min _ (f.mem_toFinset.mpr ⟨c,d,q,hq,rfl⟩)⟩

/-- At a product-indecomposable graph, recurse only to proper
connected vertex-transitive graphs on the same vertex set. -/
lemma prime_step [Fintype V] [Fintype G.edgeSet] (existence : H1) (descent : H2)
    (gc : G.Connected) (vt : IsVertexTransitive G) (hn : 2 ≤ Fintype.card V)
    (prime : (¬ ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
        (X : SimpleGraph A) (Y : SimpleGraph B),
      2 ≤ Fintype.card A ∧ 2 ≤ Fintype.card B ∧ X.Connected ∧ Y.Connected ∧
      IsVertexTransitive X ∧ IsVertexTransitive Y ∧ Nonempty ((X □ Y) ≃g G)))
    (smaller : ∀ K : SimpleGraph V, K < G → K.Connected → IsVertexTransitive K →
      ∃ (I : Type) (_ : Fintype I) (k : ℕ), 0 < Fintype.card I ∧ 0 < k ∧
        ∃ (a b : I → V) (p : ∀ i, K.Walk (a i) (b i)),
          (∀ i, (p i).IsHamiltonian) ∧
          ∀ x y, K.Adj x y → ∑ i, (p i).edges.count s(x,y) = k) :
    ∃ (I : Type) (_ : Fintype I) (k : ℕ), 0 < Fintype.card I ∧ 0 < k ∧
      ∃ (a b : I → V) (p : ∀ i, G.Walk (a i) (b i)),
        (∀ i, (p i).IsHamiltonian) ∧
        ∀ x y, G.Adj x y → ∑ i, (p i).edges.count s(x,y) = k := by
  classical
  have ex : ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian := by
    by_cases minimal : ∀ K : SimpleGraph V, K < G → K.Connected → ¬ IsVertexTransitive K
    · exact existence G gc vt hn prime minimal
    push Not at minimal
    obtain ⟨K,hK,kc,kt⟩ := minimal
    exact spanning_path hK.le (smaller K hK kc kt)
  apply (fair_iff hn).mpr
  intro w hw inv
  by_contra! pos
  have strict (K : SimpleGraph V) (lt : K < G) (kc : K.Connected)
      (kt : IsVertexTransitive K) [Fintype K.edgeSet] : 0 < ∑ e ∈ K.edgeFinset, w e := by
    apply positive_subgraph w _ (smaller K lt kc kt)
    intro a b p hp
    have h : (p.mapLe lt.le).IsHamiltonian := by
      intro x
      rw [support_mapLe_eq_support,hp x]
    simpa only [edges_mapLe_eq_edges] using pos a b (p.mapLe lt.le) h
  obtain ⟨a,b,p,hp,low⟩ := minimum_cost w ex
  obtain ⟨c,d,q,hq,lt⟩ := descent G gc vt hn prime w hw inv strict a b p hp (pos a b p hp)
  exact lt.not_ge (low c d q hq)

/-- Induct on vertex count and then edge count. Each factor of
a nontrivial product has strictly fewer vertices. -/
theorem prime_reduction (existence : H1) (descent : H2) (n : ℕ) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    Fintype.card V = n → G.Connected → IsVertexTransitive G → 2 ≤ Fintype.card V →
    ∃ (I : Type) (_ : Fintype I) (k : ℕ), 0 < Fintype.card I ∧ 0 < k ∧
      ∃ (a b : I → V) (p : ∀ i, G.Walk (a i) (b i)),
        (∀ i, (p i).IsHamiltonian) ∧
        ∀ x y, G.Adj x y → ∑ i, (p i).edges.count s(x,y) = k := by
  classical
  induction n using Nat.strong_induction_on with
  | h n small =>
    intro V fv dv G hn gc vt nv
    have allEdges (m : ℕ) : ∀ (K : SimpleGraph V) [Fintype K.edgeSet],
        K.edgeFinset.card = m → K.Connected → IsVertexTransitive K →
        ∃ (I : Type) (_ : Fintype I) (k : ℕ), 0 < Fintype.card I ∧ 0 < k ∧
          ∃ (a b : I → V) (p : ∀ i, K.Walk (a i) (b i)),
            (∀ i, (p i).IsHamiltonian) ∧
            ∀ x y, K.Adj x y → ∑ i, (p i).edges.count s(x,y) = k := by
      induction m using Nat.strong_induction_on with
      | h m sub =>
        intro K fk km kc kt
        by_cases prod : ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
            (X : SimpleGraph A) (Y : SimpleGraph B),
            2 ≤ Fintype.card A ∧ 2 ≤ Fintype.card B ∧ X.Connected ∧ Y.Connected ∧
            IsVertexTransitive X ∧ IsVertexTransitive Y ∧ Nonempty ((X □ Y) ≃g K)
        · obtain ⟨A,B,fa,fb,X,Y,na,nb,xc,yc,xt,yt,⟨φ⟩⟩ := prod
          have eq : Fintype.card A * Fintype.card B = n := by
            rw [← Fintype.card_prod,Fintype.card_congr φ.toEquiv,hn]
          have ax : Fintype.card A < n := by
            rw [← eq]
            simpa using Nat.mul_lt_mul_of_pos_left (show 1 < Fintype.card B from nb)
              (show 0 < Fintype.card A by omega)
          have by' : Fintype.card B < n := by
            rw [← eq,mul_comm]
            simpa using Nat.mul_lt_mul_of_pos_left (show 1 < Fintype.card A from na)
              (show 0 < Fintype.card B by omega)
          exact fair_iso φ (product_fair xt yt na nb
            (small _ ax X rfl xc xt na) (small _ by' Y rfl yc yt nb))
        refine prime_step existence descent kc kt nv prod (fun J hj jc jt => ?_)
        let _ := Fintype.ofFinite J.edgeSet
        have less : J.edgeFinset.card < m := by
          rw [← km]
          exact card_lt_card (edgeFinset_strict_mono hj)
        exact sub _ less J rfl jc jt
    let _ := Fintype.ofFinite G.edgeSet
    exact allEdges _ G rfl gc vt

/-- Conversely both restricted tasks are necessary. For H2 any
nonpositive path gives a strict improvement. -/
theorem necessary (full : OMA.R_gillibert_fair_traversal_R2.H1) : H1 ∧ H2 := by
  constructor
  · intro V fv dv G gc vt nv _ _
    have ne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨r,k,hr,_,a,b,p,hp,_⟩ := full G ne gc vt nv
    exact ⟨_,_,_,hp ⟨0,hr⟩⟩
  intro V fv dv G fe gc vt nv _ w hw inv _ a b p hp pos
  have ne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have fg := (indexed_iff (G := G)).mpr (full G ne gc vt nv)
  obtain ⟨c,d,q,hq,le⟩ := (fair_iff nv).mp fg w hw inv
  exact ⟨c,d,q,hq,le.trans_lt pos⟩

theorem main : H1 → H2 → OMA.R_gillibert_fair_traversal_R2.H1 := by
  intro existence descent V fv dv G _ gc vt nv
  exact indexed_iff.mp (prime_reduction existence descent _ G rfl gc vt nv)

end OMA.R_gillibert_fair_traversal_R2_H1_R1
