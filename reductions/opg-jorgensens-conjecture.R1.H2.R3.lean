import OMAReductions.R_opg_jorgensens_conjecture_R1

-- Reduction opg-jorgensens-conjecture.R1.H2.R3 of step opg-jorgensens-conjecture.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_opg_jorgensens_conjecture_R1_H2_R3

open SimpleGraph OMA.S_opg_jorgensens_conjecture

/-!
# Saturation and a facial cycle through four roots

Extend the graph on the same vertex set until every new edge would create a K₆ minor.
Connectivity is preserved and any planar deletion restricts to the original graph.

If each edge lies in at most three triangles, a vertex missing at most two other vertices
forces a K₆ minor. The three vertices outside its open neighborhood are complete to
that neighborhood. After choosing an edge inside, trim a connecting path so two spare
vertices can be paired with two of the three outside vertices. H1 handles the remaining
case by asking for one edge that can be added. The lemmas blocked_pair and safe_at
below give a necessary obstruction and a sufficient condition for this step.

For an edge in four triangles we follow Robertson, Seymour and Thomas,
Hadwiger's conjecture for K₆-free graphs, (2.6) and (2.7),
https://thomas.math.gatech.edu/PAP/hadwiger.pdf .
Deleting its ends leaves a 4-connected graph. A K₄ minor rooted at the four common
neighbors would lift to K₆. H2 supplies a facial cycle instead. Three disjoint arcs
and the connected interior then force one endpoint to have no interior neighbor,
allowing it to be drawn in the face.
-/

/-- A local edge extension when all edges lie in at most three triangles and
every vertex has at least three distinct nonneighbors other than itself. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj],
    IsKConnected J 6 → ¬ HasK6Minor J →
    (∀ x y, J.Adj x y → (J.neighborFinset x ∩ J.neighborFinset y).card ≤ 3) →
    (∀ v, J.degree v + 4 ≤ Fintype.card W) →
    ∃ a b, a ≠ b ∧ ¬ J.Adj a b ∧ ¬ HasK6Minor (J ⊔ SimpleGraph.edge a b)

/-- The 4-connected rooted K₄ alternative in the form used here.
See also Fabila-Monroy and Wood, Rooted K₄-Minors, https://arxiv.org/abs/1102.3760 .
The complementary vertices of a facial cycle are connected. A new vertex attached
only to that cycle can be placed in the face. -/
def H2 : Prop :=
  ∀ (W : Type) (J : SimpleGraph W) (U : Set W) [Fintype U],
    IsKConnected (J.induce U) 4 →
    ∀ Z : Finset W, Z.card = 4 → (Z : Set W) ⊆ U →
      (¬ ∃ B : Fin 4 → Set W,
        (∀ i, B i ⊆ U ∧ (J.induce (B i)).Connected ∧ ∃ z ∈ B i, z ∈ Z) ∧
        ∀ i j, i ≠ j → Disjoint (B i) (B j) ∧
          ∃ u ∈ B i, ∃ v ∈ B j, J.Adj u v) →
      ∃ (n : ℕ) (f : ℕ → W),
        Set.InjOn f (Set.Iic n) ∧
        (∀ k < n, J.Adj (f k) (f (k+1))) ∧ J.Adj (f n) (f 0) ∧
        f 0 ∈ Z ∧ (Z : Set W) ⊆ f '' Set.Iic n ∧ f '' Set.Iic n ⊆ U ∧
        (J.induce (U \ f '' Set.Iic n)).Connected ∧
        (∀ z ∈ Z, ∃ w ∈ U \ f '' Set.Iic n, J.Adj z w) ∧
        ∀ x ∉ U, (∀ w ∈ U \ f '' Set.Iic n, ¬ J.Adj x w) →
          IsPlanar (J.induce (insert x U))

lemma complete_extension {V : Type} [Fintype V] {G : SimpleGraph V} (h : ¬ HasK6Minor G) :
    ∃ F : SimpleGraph V, G ≤ F ∧ ¬ HasK6Minor F ∧
      ∀ J : SimpleGraph V, F < J → HasK6Minor J := by
  classical
  obtain ⟨F, hF, hmax⟩ :=
    (Set.toFinite {J : SimpleGraph V | G ≤ J ∧ ¬ HasK6Minor J}).exists_maximal ⟨G, le_rfl, h⟩
  refine ⟨F, hF.1, hF.2, ?_⟩
  intro J hJ
  by_contra hno
  exact hJ.not_ge (hmax ⟨hF.1.trans hJ.le, hno⟩ hJ.le)

lemma planar_subgraph {W : Type} {A B : SimpleGraph W} (h : A ≤ B)
    (hp : IsPlanar B) : IsPlanar A := by
  obtain ⟨pos, arc, hin, hgood, hcross⟩ := hp
  exact ⟨pos, arc, hin, fun u v e => hgood u v (h e),
    fun u v x y e f => hcross u v x y (h e) (h f)⟩

lemma conn_extension {V : Type} [Fintype V] {G F : SimpleGraph V}
    (h : G ≤ F) (hc : IsKConnected G 6) : IsKConnected F 6 := by
  refine ⟨hc.1, fun S hs => ?_⟩
  exact (hc.2 S hs).mono (fun _ _ e => h e)

lemma no_added {V : Type} {G : SimpleGraph V}
    {x y u v : V} (h : (G ⊔ edge x y).Adj u v)
    (hu : u ≠ x) (hv : v ≠ x) : G.Adj u v := by
  rcases (sup_adj ..).mp h with h | h
  · exact h
  rcases ((edge_adj ..).mp h).1 with k | k
  · exact False.elim (hu k.1)
  exact False.elim (hv k.2)

lemma old_connected {V : Type} {G : SimpleGraph V}
    {x y : V} {A : Set V} (h : ((G ⊔ edge x y).induce A).Connected)
    (hx : x ∉ A ∨ y ∉ A) : (G.induce A).Connected := by
  apply h.mono
  intro u v e
  have hh : (G ⊔ edge x y).Adj u v := e
  rcases (sup_adj ..).mp hh with g|g
  · exact g
  rcases ((edge_adj ..).mp g).1 with k | k
  · exact False.elim (hx.elim (fun h' => h' (k.1 ▸ u.property)) (fun h' => h' (k.2 ▸ v.property)))
  exact False.elim (hx.elim (fun h' => h' (k.2 ▸ v.property)) (fun h' => h' (k.1 ▸ u.property)))

/-- An added edge either lies inside one branch or supplies a missing contact.
Remove the branch containing x and retain the contact information in the second case. -/
lemma blocked_pair {V : Type} {G : SimpleGraph V} (hno : ¬ HasK6Minor G) {x y : V}
    (h : HasK6Minor (G ⊔ edge x y)) :
    ∃ B : Fin 5 → Set V, (∀ i, x ∉ B i ∧ (G.induce (B i)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j) ∧ ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v) ∧
      ((∀ i, y ∉ B i) ∨ ∃ A : Set V, x ∈ A ∧ (G.induce A).Connected ∧
        (∀ i, Disjoint A (B i)) ∧ (∀ i, y ∉ B i → ∃ u ∈ A, ∃ v ∈ B i, G.Adj u v)) := by
  classical
  obtain ⟨C, ne, d, c, a⟩ := h
  have old : ∀ i j, i ≠ j → x ∉ C i → x ∉ C j → ∃ u ∈ C i, ∃ v ∈ C j, G.Adj u v := by
    intro i j ij xi xj
    obtain ⟨u,hu,v,hv,e⟩ := a i j ij
    exact ⟨u,hu,v,hv,no_added e (by rintro rfl; contradiction) (by rintro rfl; contradiction)⟩
  obtain ⟨k,hk⟩ : ∃ k, x ∈ C k := by
    by_contra! hn
    exact hno ⟨C,ne,d,fun i => old_connected (c i) (.inl (hn i)),
      fun i j hij => old i j hij (hn i) (hn j)⟩
  let B := fun i : Fin 5 => C (k.succAbove i)
  have apart : ∀ i, Disjoint (C k) (B i) := fun i => d _ _ (Fin.succAbove_ne k i).symm
  have avoid : ∀ i, x ∉ B i := fun i => Set.disjoint_left.mp (apart i) hk
  refine ⟨B, fun i => ⟨avoid i, old_connected (c _) (.inl (avoid i))⟩,
    fun i j h' => ?_, ?_⟩
  · have sn := (Fin.succAbove_right_injective (p := k)).ne h'
    exact ⟨d _ _ sn, old _ _ sn (avoid i) (avoid j)⟩
  by_cases hy : y ∈ C k
  · exact Or.inl (fun i => Set.disjoint_left.mp (apart i) hy)
  right
  refine ⟨C k, hk, old_connected (c k) (.inr hy), apart, ?_⟩
  intro i yi
  obtain ⟨u,hu,v,hv,e⟩ := a _ _ (Fin.succAbove_ne k i).symm
  refine ⟨u,hu,v,hv,?_⟩
  rcases (sup_adj ..).mp e with g|g
  · exact g
  rcases ((edge_adj ..).mp g).1 with t | t
  · exact False.elim (yi (t.2 ▸ hv))
  exact False.elim (hy (t.1 ▸ hu))

/-- All edges at x can be added individually if deleting x kills every K₅ minor. -/
lemma safe_at {V : Type} {G : SimpleGraph V} (hno : ¬ HasK6Minor G) {x : V} (hx :
    ¬ ∃ B : Fin 5 → Set V, (∀ i, x ∉ B i ∧ (G.induce (B i)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j) ∧ ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v))
    (y : V) : ¬ HasK6Minor (G ⊔ edge x y) := by
  intro h
  obtain ⟨B,c,a,_⟩ := blocked_pair hno h
  exact hx ⟨B,c,a⟩

lemma single_conn {V : Type} (G : SimpleGraph V) (x : V) :
    (G.induce ({x} : Set V)).Connected := by
  rw [G.induce_singleton_eq_top]
  exact connected_top

lemma pair_conn {V : Type} {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    (G.induce ({x, y} : Set V)).Connected :=
  connected_induce_union (single_conn G x).preconnected (single_conn G y).preconnected
    (Set.mem_singleton x) (Set.mem_singleton y) h

lemma prepend {V : Type} {G : SimpleGraph V}
    {n : ℕ} {B : Fin n → Set V} {X : Set V}
    (hx : ∀ i, Disjoint X (B i) ∧ ∃ u ∈ X, ∃ v ∈ B i, G.Adj u v)
    (hb : ∀ i j, i ≠ j → Disjoint (B i) (B j) ∧
      ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v) :
    ∀ i j : Fin (n+1), i ≠ j → Disjoint (Fin.cons (α := fun _ => Set V) X B i) (Fin.cons (α := fun _ => Set V) X B j) ∧
      ∃ u ∈ Fin.cons (α := fun _ => Set V) X B i, ∃ v ∈ Fin.cons (α := fun _ => Set V) X B j, G.Adj u v := by
  intro i j h
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact False.elim (h rfl)
    | succ j => exact hx j
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      obtain ⟨d, u, hu, v, hv, a⟩ := hx i
      exact ⟨d.symm, v, hv, u, hu, a.symm⟩
    | succ j => exact hb i j (fun eq => h (by rw [eq]))

lemma cones {V : Type} {G : SimpleGraph V}
    {x y : V} (e : G.Adj x y) (B : Fin 4 → Set V)
    (c : ∀ i, (G.induce (B i)).Connected)
    (d : ∀ i j, i ≠ j → Disjoint (B i) (B j) ∧
      ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v)
    (ex : ∀ i, x ∉ B i) (ey : ∀ i, y ∉ B i)
    (ax : ∀ i, ∃ u ∈ B i, G.Adj x u) (ay : ∀ i, ∃ u ∈ B i, G.Adj y u) :
    HasK6Minor G := by
  let C : Fin 6 → Set V := Fin.cons {x} (Fin.cons {y} B)
  have conn : ∀ i, (G.induce (C i)).Connected := by
    intro i
    refine Fin.cases (single_conn G x) (fun j => ?_) i
    exact Fin.cases (single_conn G y) c j
  have rel : ∀ i j, i ≠ j → Disjoint (C i) (C j) ∧
      ∃ u ∈ C i, ∃ v ∈ C j, G.Adj u v := by
    apply prepend (X := {x}) (B := Fin.cons {y} B)
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨Set.disjoint_singleton.mpr e.ne, x, Set.mem_singleton x,
          y, Set.mem_singleton y, e⟩
      | succ i => exact ⟨Set.disjoint_singleton_left.mpr (ex i), x, Set.mem_singleton x, ax i⟩
    · exact prepend (X := {y}) (fun i =>
        ⟨Set.disjoint_singleton_left.mpr (ey i), y, Set.mem_singleton y, ay i⟩) d
  refine ⟨C, fun i => ?_, fun i j h => (rel i j h).1, conn, fun i j h => (rel i j h).2⟩
  obtain ⟨u⟩ := (conn i).nonempty
  exact ⟨u.val, u.property⟩

/-- Follow a walk starting at P, restarting at each new P and stopping upon reaching Q. -/
lemma short_link {V : Type} {G : SimpleGraph V}
    {U : Set V} (h : (G.induce U).Connected) (P Q : V → Prop)
    (hp : ∃ p ∈ U, P p) (hq : ∃ q ∈ U, Q q) (sep : ∀ z ∈ U, P z → Q z → False) :
    ∃ X ⊆ U, (G.induce X).Connected ∧
      (∃! p, p ∈ X ∧ P p) ∧ (∃! q, q ∈ X ∧ Q q) := by
  obtain ⟨p, pu, pp⟩ := hp
  obtain ⟨q, qu, qq⟩ := hq
  by_contra bad
  let R : U → Prop := fun z =>
    ∃ X ⊆ U, z.val ∈ X ∧ (G.induce X).Connected ∧ (∃! t, t ∈ X ∧ P t) ∧
      ∀ t ∈ X, ¬ Q t
  have start : ∀ z : U, P z → R z := by
    intro z hz
    exact ⟨{z.val}, Set.singleton_subset_iff.mpr z.property, Set.mem_singleton _,
      single_conn _ _, ⟨z.val, ⟨rfl, hz⟩, fun _ h' => h'.1⟩,
      fun t he => by rw [Set.mem_singleton_iff.mp he]; exact sep _ z.property hz⟩
  have step : ∀ y z : U, R y → (G.induce U).Adj y z → R z := by
    intro y z ry e
    by_cases pz : P z
    · exact start z pz
    obtain ⟨X, xu, yx, cx, ⟨a, ha, ua⟩, noQ⟩ := ry
    have sub : insert z.val X ⊆ U := Set.insert_subset z.property xu
    have cn : (G.induce (insert z.val X)).Connected :=
      connected_induce_union (single_conn G z.val).preconnected cx.preconnected
        (Set.mem_singleton _) yx (show G.Adj z y from e.symm)
    have up : ∃! t, t ∈ insert z.val X ∧ P t := by
      refine ⟨a, ⟨Set.mem_insert_of_mem _ ha.1, ha.2⟩, fun b hb => ?_⟩
      rcases Set.mem_insert_iff.mp hb.1 with he | hx
      · exact False.elim (pz (he ▸ hb.2))
      exact ua b ⟨hx, hb.2⟩
    have nq : ¬ Q z := by
      intro qz
      apply bad
      refine ⟨_, sub, cn, up, z.val, ⟨Set.mem_insert _ _, qz⟩, fun b hb => ?_⟩
      exact (Set.mem_insert_iff.mp hb.1).resolve_right (fun hx => noQ _ hx hb.2)
    refine ⟨_, sub, Set.mem_insert _ _, cn, up, fun t ht => ?_⟩
    rcases Set.mem_insert_iff.mp ht with rfl | hx
    · exact nq
    exact noQ _ hx
  have r : R ⟨q, qu⟩ := by
    have hr := (reachable_iff_reflTransGen _ _).mp
      (h.preconnected ⟨p, pu⟩ ⟨q, qu⟩)
    generalize hz : (⟨q, qu⟩ : U) = z at hr ⊢
    clear hz
    induction hr with
    | refl => exact start _ pp
    | tail _ e ih => exact step _ _ ih e
  obtain ⟨X, _, hx, _, _, qfree⟩ := r
  exact qfree q hx qq

lemma outside_neighbor {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hc : IsKConnected G 6)
    (x : V) (S : Finset V) (hs : S.card < 6) :
    ∃ y, y ∉ S ∧ G.Adj x y := by
  classical
  have hd : 6 ≤ (G.neighborFinset x).card := by
    rw [G.card_neighborFinset_eq_degree]
    exact OMA.R_opg_jorgensens_conjecture_R1.isKConnected_le_degree G hc x
  obtain ⟨y, hy, ho⟩ := Finset.exists_mem_notMem_of_card_lt_card (hs.trans_le hd)
  exact ⟨y, ho, (G.mem_neighborFinset _ _).mp hy⟩

/-- Degree six and at most three common neighbors force equality on the outside. -/
lemma full_outside {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] (hc : IsKConnected G 6)
    (light : ∀ x y, G.Adj x y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 3)
    (v : V) (small : (Finset.univ \ G.neighborFinset v).card ≤ 3) :
    (Finset.univ \ G.neighborFinset v).card = 3 ∧
    ∀ b, G.Adj v b → ∀ z, ¬ G.Adj v z → G.Adj b z := by
  have aux : ∀ b, G.Adj v b →
      G.neighborFinset b \ G.neighborFinset v = Finset.univ \ G.neighborFinset v ∧
      (Finset.univ \ G.neighborFinset v).card = 3 := by
    intro b e
    have h := Finset.card_sdiff_add_card_inter (G.neighborFinset b) (G.neighborFinset v)
    rw [G.card_neighborFinset_eq_degree] at h
    have hl := light b v e.symm
    have hd := OMA.R_opg_jorgensens_conjecture_R1.isKConnected_le_degree G hc b
    have sub : G.neighborFinset b \ G.neighborFinset v ⊆ Finset.univ \ G.neighborFinset v :=
      fun _ hz => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hz).2⟩
    have := Finset.card_le_card sub
    exact ⟨Finset.eq_of_subset_of_card_le sub (by omega), by omega⟩
  obtain ⟨b, _, e⟩ := outside_neighbor hc v ∅ (by simp)
  refine ⟨(aux b e).2, fun t ht z hz => ?_⟩
  have hm : z ∈ G.neighborFinset t \ G.neighborFinset v := by
    rw [(aux t ht).1]
    simp [hz]
  exact (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hm).1

/- A connected link X between adjacent b,c leaves two spare vertices a,d.
Pair them with two of the three vertices complete to the rest. -/
lemma triple_minor {V : Type} {G : SimpleGraph V}
    [DecidableEq V] {D : Finset V} (hd : D.card = 3)
    (join : ∀ z ∉ D, ∀ r ∈ D, G.Adj z r)
    {b c : V} (bc : G.Adj b c) (bo : b ∉ D) (co : c ∉ D)
    {X : Set V} (cx : (G.induce X).Connected)
    (xo : ∀ z ∈ X, z ∉ D) (bx : b ∉ X) (cy : c ∉ X)
    (xb : ∃ z ∈ X, G.Adj b z) (xc : ∃ z ∈ X, G.Adj c z)
    {a d : V} (ao : a ∉ D) (do' : d ∉ D) (ax : a ∉ X) (dx : d ∉ X)
    (ad : a ≠ d) (ab : a ≠ b) (ac : a ≠ c) (db : d ≠ b) (dc : d ≠ c) :
    HasK6Minor G := by
  obtain ⟨r, s, t, rs, rt, st, hd'⟩ := Finset.card_eq_three.mp hd
  have hr : r ∈ D := by simp [hd']
  have hs : s ∈ D := by simp [hd']
  have ht : t ∈ D := by simp [hd']
  have ra : r ≠ a := by rintro rfl; contradiction
  have rd : r ≠ d := by rintro rfl; contradiction
  have sd : s ≠ d := by rintro rfl; contradiction
  have at' : a ≠ t := by rintro rfl; contradiction
  let B : Fin 3 → Set V := ![{r}, {s,a}, {t,d}]
  have hit : ∀ z ∉ D, ∀ i, ∃ u ∈ B i, G.Adj z u := by
    intro z ho i
    fin_cases i
    · exact ⟨r, Set.mem_singleton _, join z ho r hr⟩
    · exact ⟨s, Set.mem_insert _ _, join z ho s hs⟩
    · exact ⟨t, Set.mem_insert _ _, join z ho t ht⟩
  have away : ∀ z ∉ D, z ≠ a → z ≠ d → ∀ i, z ∉ B i := by
    intro z ho za zd i
    have hz : z ≠ r ∧ z ≠ s ∧ z ≠ t := by simpa [hd'] using ho
    fin_cases i <;> simp [B, hz, za, zd]
  have connB : ∀ i, (G.induce (B i)).Connected := by
    intro i
    fin_cases i
    · exact single_conn G r
    · exact pair_conn (join a ao s hs).symm
    · exact pair_conn (join d do' t ht).symm
  have rel : ∀ i j, i ≠ j → Disjoint (B i) (B j) ∧
      ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v := by
    have h01 : Disjoint (B 0) (B 1) ∧ ∃ u ∈ B 0, ∃ v ∈ B 1, G.Adj u v :=
      ⟨by simp [B, rs, ra], r, Set.mem_singleton _, a, by simp [B], (join a ao r hr).symm⟩
    have h02 : Disjoint (B 0) (B 2) ∧ ∃ u ∈ B 0, ∃ v ∈ B 2, G.Adj u v :=
      ⟨by simp [B, rt, rd], r, Set.mem_singleton _, d, by simp [B], (join d do' r hr).symm⟩
    have h12 : Disjoint (B 1) (B 2) ∧ ∃ u ∈ B 1, ∃ v ∈ B 2, G.Adj u v :=
      ⟨by simp [B, Set.disjoint_left, st, sd, at', ad], a, by simp [B], t,
        Set.mem_insert _ _, join a ao t ht⟩
    have rev : ∀ {A E : Set V}, (Disjoint A E ∧ ∃ u ∈ A, ∃ v ∈ E, G.Adj u v) →
        Disjoint E A ∧ ∃ u ∈ E, ∃ v ∈ A, G.Adj u v := by
      rintro A E ⟨h, u, hu, w, hw, he⟩
      exact ⟨h.symm, w, hw, u, hu, he.symm⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact False.elim (hij rfl)
      | exact h01 | exact h02 | exact h12
      | exact rev h01 | exact rev h02 | exact rev h12
  apply cones bc (Fin.cons X B)
  · exact Fin.cases cx connB
  · apply prepend (X := X) _ rel
    intro i
    obtain ⟨z, hz, _⟩ := xb
    refine ⟨Set.disjoint_left.mpr ?_, z, hz, hit z (xo z hz) i⟩
    intro w hw
    exact away w (xo w hw) (by rintro rfl; contradiction) (by rintro rfl; contradiction) i
  · exact Fin.cases bx (away b bo ab.symm db.symm)
  · exact Fin.cases cy (away c co ac.symm dc.symm)
  · exact Fin.cases xb (hit b bo)
  · exact Fin.cases xc (hit c co)

/-- The small complement-degree case, with no upper bound on the graph order. -/
lemma few_missing {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] (hc : IsKConnected G 6)
    (light : ∀ x y, G.Adj x y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 3)
    (v : V) (small : (Finset.univ \ G.neighborFinset v).card ≤ 3) :
    HasK6Minor G := by
  let D := Finset.univ \ G.neighborFinset v
  obtain ⟨hd, hall⟩ := full_outside hc light v small
  change D.card = 3 at hd
  have join : ∀ z ∉ D, ∀ r ∈ D, G.Adj z r := by
    intro z hz r hr
    exact hall z (by simpa [D] using hz) r (by simpa [D] using hr)
  obtain ⟨b, bo, _⟩ := outside_neighbor hc v D (by omega)
  obtain ⟨c, hc', bc⟩ := outside_neighbor hc b D (by omega)
  let S := insert b (insert c D)
  let U := {z : V | z ∉ S}
  have smallS : ∀ x y : V, (insert x (insert y D)).card < 6 := by
    intro x y
    have := Finset.card_insert_le x (insert y D)
    have := Finset.card_insert_le y D
    omega
  have ud : ∀ z ∈ U, z ∉ D := fun _ hz h => hz (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem h))
  have sep : ∀ z ∈ U, G.Adj b z → G.Adj c z → False := by
    intro z hz bz cz
    have sub : insert z D ⊆ G.neighborFinset b ∩ G.neighborFinset c := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · simp [bz, cz]
      simp [join b bo w hw, join c hc' w hw]
    have h := (Finset.card_le_card sub).trans (light b c bc)
    rw [Finset.card_insert_of_notMem (ud _ hz), hd] at h
    omega
  have touches : ∀ z, ∃ u ∈ U, G.Adj z u := fun z => outside_neighbor hc z S (smallS b c)
  obtain ⟨X, xu, cx, ⟨p, hp, up⟩, ⟨q, hq, uq⟩⟩ := short_link
    (hc.2 S (smallS b c)) (G.Adj b) (G.Adj c) (touches b) (touches c) sep
  obtain ⟨a, ha, ba⟩ := outside_neighbor hc b _ (smallS p c)
  obtain ⟨d, hdd, cd⟩ := outside_neighbor hc c _ (smallS q b)
  simp only [Finset.mem_insert, not_or] at ha hdd
  have au : a ∈ U := by simp [U, S, ba.ne.symm, ha]
  have ad : a ≠ d := by rintro rfl; exact sep _ au ba cd
  have ax : a ∉ X := fun h => ha.1 (up a ⟨h, ba⟩)
  have dx : d ∉ X := fun h => hdd.1 (uq d ⟨h, cd⟩)
  exact triple_minor hd join bc bo hc' cx (fun z hz => ud z (xu hz))
    (fun hz => xu hz (by simp [S])) (fun hz => xu hz (by simp [S]))
    ⟨p, hp⟩ ⟨q, hq⟩ ha.2.2 hdd.2.2 ax dx ad ba.ne.symm ha.2.1 hdd.2.1 cd.ne.symm

lemma segment {V : Type} {G : SimpleGraph V}
    {f : ℕ → V} {n : ℕ} (e : ∀ k < n, G.Adj (f k) (f (k+1)))
    (a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    (G.induce (f '' Set.Icc a b)).Connected := by
  induction b, hab using Nat.le_induction with
  | base =>
    have h : Set.Icc a a = {a} := by
      ext z
      simp only [Set.mem_Icc, Set.mem_singleton_iff]
      omega
    rw [h, Set.image_singleton]
    exact single_conn G (f a)
  | succ b hab ih =>
    have hs : Set.Icc a (b+1) = insert (b+1) (Set.Icc a b) := by
      ext t
      simp only [Set.mem_Icc, Set.mem_insert_iff]
      omega
    rw [hs, Set.image_insert_eq]
    exact connected_induce_union (single_conn G _).preconnected
      (ih (by omega)).preconnected (Set.mem_singleton _)
      (Set.mem_image_of_mem f (show b ∈ Set.Icc a b from ⟨hab, le_rfl⟩)) (e b hbn).symm

lemma intervals_apart {V : Type}
    {f : ℕ → V} {n : ℕ} (inj : Set.InjOn f (Set.Iic n))
    {a b c d : ℕ} (bc : b < c) (_cd : c ≤ d) (dn : d ≤ n) :
    Disjoint (f '' Set.Icc a b) (f '' Set.Icc c d) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u, ⟨_, ub⟩, rfl⟩ ⟨v, ⟨cv, vd⟩, h⟩
  have he := inj (show v ≤ n by omega) (show u ≤ n by omega) h
  omega

/-- Three marked points split a rim into three pairwise adjacent connected arcs. -/
lemma rim_triangle {V : Type} {G : SimpleGraph V} {f : ℕ → V} {n : ℕ} {Z : Finset V}
    (inj : Set.InjOn f (Set.Iic n)) (e : ∀ k < n, G.Adj (f k) (f (k+1)))
    (close : G.Adj (f n) (f 0))
    {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j ≤ n)
    (z0 : f 0 ∈ Z) (zi : f i ∈ Z) (zj : f j ∈ Z) :
    ∃ A : Fin 3 → Set V,
      (∀ k, A k ⊆ f '' Set.Iic n ∧ (G.induce (A k)).Connected ∧ ∃ z ∈ A k, z ∈ Z) ∧
      ∀ k l, k ≠ l → Disjoint (A k) (A l) ∧ ∃ u ∈ A k, ∃ v ∈ A l, G.Adj u v := by
  let P := f '' Set.Icc 0 (i-1)
  let Q := f '' Set.Icc i (j-1)
  let R := f '' Set.Icc j n
  have core : ∀ a b, a ≤ b → b ≤ n → f a ∈ Z →
      f '' Set.Icc a b ⊆ f '' Set.Iic n ∧ (G.induce (f '' Set.Icc a b)).Connected ∧
        ∃ z ∈ f '' Set.Icc a b, z ∈ Z := by
    intro a b h t z
    exact ⟨Set.image_mono (fun _ h' => h'.2.trans t), segment e a b h t,
      f a, ⟨a, ⟨le_rfl,h⟩, rfl⟩, z⟩
  have on_arc : ∀ {a b k : ℕ}, a ≤ k → k ≤ b → f k ∈ f '' Set.Icc a b :=
    fun {_ _ k} h g => ⟨k, ⟨h,g⟩, rfl⟩
  have end_edge : ∀ k, 0 < k → k ≤ n → G.Adj (f (k-1)) (f k) := by
    intro k hk kn
    simpa [Nat.sub_add_cancel hk] using e (k-1) (by omega)
  let A : Fin 3 → Set V := Fin.cons P (Fin.cons Q (fun _ => R))
  refine ⟨A, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact core 0 (i-1) (by omega) (by omega) z0
    · exact core i (j-1) (by omega) (by omega) zi
    · exact core j n hj le_rfl zj
  · apply prepend (X := P) (B := Fin.cons Q (fun _ : Fin 1 => R))
    · intro l
      fin_cases l
      · change Disjoint P Q ∧ ∃ u ∈ P, ∃ v ∈ Q, G.Adj u v
        exact ⟨intervals_apart inj (by omega) (by omega) (by omega),
          f (i-1), on_arc (by omega) le_rfl, f i, on_arc le_rfl (by omega),
          end_edge i hi (by omega)⟩
      · change Disjoint P R ∧ ∃ u ∈ P, ∃ v ∈ R, G.Adj u v
        exact ⟨intervals_apart inj (by omega) hj le_rfl,
          f 0, on_arc le_rfl (by omega), f n, on_arc hj le_rfl, close.symm⟩
    · apply prepend (X := Q) (B := fun _ : Fin 1 => R)
      · intro _
        exact ⟨intervals_apart inj (by omega) hj le_rfl,
          f (j-1), on_arc (by omega) le_rfl, f j, on_arc le_rfl hj,
          end_edge j (by omega) hj⟩
      · exact fun k l h => False.elim (h (Subsingleton.elim k l))

lemma two_deleted {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableEq V] (hc : IsKConnected G 6) (x y : V) :
    IsKConnected (G.induce {w | w ≠ x ∧ w ≠ y}) 4 := by
  classical
  let U := {w : V | w ≠ x ∧ w ≠ y}
  let e : U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  constructor
  · let S : Finset V := Finset.univ \ {x, y}
    have h : 4 < S.card := by
      have := hc.1
      have hxy : ({x,y} : Finset V).card ≤ 2 := Finset.card_le_two
      rw [show S = Finset.univ \ {x,y} from rfl, Finset.card_univ_sdiff]
      omega
    let f : S → U := fun z => ⟨z.val, by
      have hz := z.property
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      exact hz.2⟩
    have hf : Function.Injective f := fun _ _ he =>
      Subtype.ext (congrArg (fun z : U => z.val) he)
    exact lt_of_lt_of_le (by simpa using h) (Fintype.card_le_of_injective f hf)
  intro S hs
  let T := insert x (insert y (S.map e))
  have ht : T.card < 6 := by
    have h₁ := Finset.card_insert_le x (insert y (S.map e))
    have h₂ := Finset.card_insert_le y (S.map e)
    rw [Finset.card_map] at h₂
    unfold T
    omega
  have hu : ∀ z : {w : V // w ∉ T}, z.val ∈ U := by
    intro z
    have h := z.property
    simp only [T, Finset.mem_insert, not_or] at h
    exact ⟨h.1, h.2.1⟩
  let f : {w : V // w ∉ T} → {w : U // w ∉ S} := fun z =>
    ⟨⟨z.val, hu z⟩, fun h => z.property (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨z.val, hu z⟩, h, rfl⟩)))⟩
  let g : G.induce {w | w ∉ T} →g (G.induce U).induce {w | w ∉ S} :=
    ⟨f, fun {_ _} h => h⟩
  apply (hc.2 T ht).map g
  intro z
  have hz : z.val.val ∉ T := by
    simp only [T, Finset.mem_insert, not_or]
    refine ⟨z.val.property.1, z.val.property.2, ?_⟩
    intro hm
    obtain ⟨u, h, he⟩ := Finset.mem_map.mp hm
    have he' : u = z.val := Subtype.ext he
    exact z.property (he' ▸ h)
  exact ⟨⟨z.val.val, hz⟩, rfl⟩

lemma two_marks {V : Type}
    {Z : Finset V} (hz : Z.card = 4) {n : ℕ} {f : ℕ → V} (z0 : f 0 ∈ Z)
    (cover : (Z : Set V) ⊆ f '' Set.Iic n) :
    ∃ i j : ℕ, 0 < i ∧ i < j ∧ j ≤ n ∧ f i ∈ Z ∧ f j ∈ Z := by
  classical
  have h : 1 < (Z.erase (f 0)).card := by rw [Finset.card_erase_of_mem z0, hz]; decide
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h
  rw [Finset.mem_erase] at hu hv
  obtain ⟨i, iu, rfl⟩ := cover hu.2
  obtain ⟨j, jv, rfl⟩ := cover hv.2
  have i0 : i ≠ 0 := fun he => hu.1 (congrArg f he)
  have j0 : j ≠ 0 := fun he => hv.1 (congrArg f he)
  have ij : i ≠ j := fun he => huv (congrArg f he)
  rcases lt_or_gt_of_ne ij with hlt | hgt
  · exact ⟨i,j, by omega, hlt, jv, hu.2, hv.2⟩
  exact ⟨j,i, by omega, hgt, iu, hv.2, hu.2⟩

/-- The argument of Robertson, Seymour and Thomas (2.7) using the four-root input. -/
lemma four_triangles {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableEq V] (hdisk : H2) (hc : IsKConnected G 6)
    (hno : ¬ HasK6Minor G) {x y : V} (e : G.Adj x y)
    (Z : Finset V) (hz : Z.card = 4) (hzadj : ∀ z ∈ Z, G.Adj x z ∧ G.Adj y z) :
    IsApex G := by
  classical
  let U := {z : V | z ≠ x ∧ z ≠ y}
  have zu : (Z : Set V) ⊆ U := fun z h => ⟨(hzadj z h).1.ne.symm, (hzadj z h).2.ne.symm⟩
  have xu : x ∉ U := fun h => h.1 rfl
  have yu : y ∉ U := fun h => h.2 rfl
  have both : ∀ A : Set V, (∃ z ∈ A, z ∈ Z) →
      (∃ z ∈ A, G.Adj x z) ∧ (∃ z ∈ A, G.Adj y z) := by
    rintro A ⟨z, h, h'⟩
    exact ⟨⟨z,h,(hzadj z h').1⟩, ⟨z,h,(hzadj z h').2⟩⟩
  have disk := hdisk V G U (two_deleted hc x y) Z hz zu
  have nr : ¬ ∃ B : Fin 4 → Set V,
      (∀ i, B i ⊆ U ∧ (G.induce (B i)).Connected ∧ ∃ z ∈ B i, z ∈ Z) ∧
        ∀ i j, i ≠ j → Disjoint (B i) (B j) ∧
          ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v := by
    rintro ⟨B, hB, hrel⟩
    exact hno (cones e B (fun i => (hB i).2.1) hrel
      (fun i h => xu ((hB i).1 h)) (fun i h => yu ((hB i).1 h))
      (fun i => (both _ (hB i).2.2).1) (fun i => (both _ (hB i).2.2).2))
  obtain ⟨n, f, inj, step, close, z0, cover, cu, cx, meetX, plan⟩ := disk nr
  obtain ⟨i,j,hi,hij,hj,zi,zj⟩ := two_marks hz z0 cover
  obtain ⟨A, hA, adjA⟩ := rim_triangle inj step close hi hij hj z0 zi zj
  let X := U \ f '' Set.Iic n
  by_cases hx : ∃ z ∈ X, G.Adj x z
  · by_cases hy : ∃ z ∈ X, G.Adj y z
    · exfalso
      apply hno
      have sub : ∀ k, A k ⊆ U := fun k => (hA k).1.trans cu
      apply cones e (Fin.cons X A)
      · exact Fin.cases cx (fun k => (hA k).2.1)
      · apply prepend (X := X) _ adjA
        intro k
        obtain ⟨z,hz',hz''⟩ := (hA k).2.2
        obtain ⟨u,hu,he⟩ := meetX z hz''
        exact ⟨Set.disjoint_left.mpr (fun _ hw hw' => hw.2 ((hA k).1 hw')),
          u,hu,z,hz',he.symm⟩
      · exact Fin.cases (show x ∉ X from fun h => xu h.1) (fun k h => xu (sub k h))
      · exact Fin.cases (show y ∉ X from fun h => yu h.1) (fun k h => yu (sub k h))
      · exact Fin.cases hx (fun k => (both _ (hA k).2.2).1)
      · exact Fin.cases hy (fun k => (both _ (hA k).2.2).2)
    · refine ⟨x, ?_⟩
      have eq : {w : V | w ≠ x} = insert y U := by
        ext w
        by_cases h : w = y
        · subst w; simp [e.ne.symm]
        · simp [h, U]
      rw [eq]
      exact plan y yu (fun z h g => hy ⟨z,h,g⟩)
  · refine ⟨y, ?_⟩
    have eq : {w : V | w ≠ y} = insert x U := by
      ext w
      by_cases h : w = x
      · subst w; simp [e.ne]
      · simp [h, U]
    rw [eq]
    exact plan x xu (fun z h g => hx ⟨z,h,g⟩)

/-- A saturated graph must have an edge in four triangles, hence a planar deletion. -/
lemma saturated_apex {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] (hedge : H1) (hdisk : H2)
    (hc : IsKConnected G 6) (hno : ¬ HasK6Minor G)
    (sat : ∀ J : SimpleGraph V, G < J → HasK6Minor J) : IsApex G := by
  classical
  by_cases light : ∀ x y, G.Adj x y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 3
  · have ceiling : ∀ v, G.degree v + 4 ≤ Fintype.card V := by
      intro v
      by_contra h
      apply hno
      apply few_missing hc light v
      rw [Finset.card_univ_sdiff, G.card_neighborFinset_eq_degree]
      omega
    obtain ⟨a,b,ab,hn,hs⟩ := hedge V G hc hno light ceiling
    apply False.elim
    apply hs
    refine sat _ (lt_of_le_not_ge le_sup_left ?_)
    intro h
    exact hn (h ((SimpleGraph.sup_adj _ _ a b).mpr
      (.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,ab⟩))))
  · push Not at light
    obtain ⟨x,y,e,hxy⟩ := light
    obtain ⟨a,ha,b,hb,c,hc',d,hd,ab,ac,ad,bc,bd,cd⟩ := Finset.three_lt_card.mp hxy
    apply four_triangles hdisk hc hno e {a,b,c,d}
    · simp [ab,ac,ad,bc,bd,cd]
    · intro z hz
      have hm : z ∈ G.neighborFinset x ∩ G.neighborFinset y := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl|rfl|rfl|rfl <;> assumption
      simpa only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] using hm

theorem main : H1 → H2 → OMA.R_opg_jorgensens_conjecture_R1.H2 := by
  classical
  intro h1 h2 W _ J _ hc hn
  obtain ⟨F, jf, hf, sat⟩ := complete_extension hn
  obtain ⟨v, pv⟩ := saturated_apex h1 h2 (conn_extension jf hc) hf sat
  exact ⟨v, planar_subgraph (fun _ _ e => jf e) pv⟩

end OMA.R_opg_jorgensens_conjecture_R1_H2_R3
