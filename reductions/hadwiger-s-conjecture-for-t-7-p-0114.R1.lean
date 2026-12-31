import OMAStatements.S_hadwiger_s_conjecture_for_t_7_p_0114

-- Reduction hadwiger-s-conjecture-for-t-7-p-0114.R1 of Hadwiger's conjecture for t = 7
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_hadwiger_s_conjecture_for_t_7_p_0114_R1

open SimpleGraph
open OMA.S_hadwiger_s_conjecture_for_t_7_p_0114 (HasCliqueMinor)

/- Mader's connectivity theorem in the form needed for a counterexample of
   minimum order. An edge-minimal non-six-colourable spanning subgraph
   still has the smaller-minor property, and connectivity passes back up. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ G.Colorable 6 →
    (∀ (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card W < Fintype.card V →
      ∀ B : W → Set V, (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i, (G.induce (B i)).Connected) →
      (∀ ⦃i j⦄, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y) →
      H.Colorable 6) →
    ∀ T : Set V, T.ncard < 7 → (G.induce Tᶜ).Preconnected

/- The four-colour theorem in its K5-minor formulation (Wagner). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ HasCliqueMinor G 5 → G.Colorable 4

/- A rooted K4 statement. The route via Fabila-Monroy and Wood, Rooted
   K4-Minors (arXiv 1102.3760), applies to the graph on S minus v.
   If there is no such model, every four neighbours must be cofacial in
   a planar embedding. Four-connectivity then puts all the neighbours
   on one face, so one could insert v without creating a K5 minor. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S : Set V) (v : V), v ∈ S →
    (∀ T : Set V, T.ncard < 4 → (G.induce (S \ insert v T)).Preconnected) →
    4 ≤ (G.neighborSet v ∩ S).ncard →
    HasCliqueMinor (G.induce S) 5 →
    ∃ B : Fin 4 → Set V,
      (∀ i, B i ⊆ S \ {v}) ∧
      (∀ i, (G.induce (B i)).Connected) ∧
      (∀ i, ∃ x ∈ B i, G.Adj v x) ∧
      ∀ i j, i ≠ j → Disjoint (B i) (B j) ∧ ∃ u ∈ B i, ∃ w ∈ B j, G.Adj u w

/- Remaining structural problem. Seek an edge in a neighbourhood whose
   ends see every other neighbour, or a bipartite set meeting every K5
   model. A planarising pair would suffice in the second alternative.
   The local exclusions below are proved in this reduction for a minimum
   counterexample, including a seven-neighbour pattern ruled out by
   truncating two-colour paths. No colouring of the remaining graph is
   required here. -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ HasCliqueMinor G 7 →
    (∀ T : Set V, T.ncard < 7 → (G.induce Tᶜ).Preconnected) →
    (∀ v, 7 ≤ (G.neighborSet v).ncard) →
    (∀ S : Set V, S.ncard ≤ 7 → ¬ HasCliqueMinor (G.induce S) 6) →
    (∀ v I, I ⊆ G.neighborSet v → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.Nonempty → I.ncard + 5 ≤ (G.neighborSet v).ncard) →
    (∀ x y, x ≠ y → ¬ G.neighborSet x ⊆ G.neighborSet y) →
    (∀ (v : V) (f : Fin 7 ↪ V), G.neighborSet v = Set.range f →
      ¬ G.Adj (f 0) (f 1) → G.Adj (f 0) (f 2) → (∀ i, 2 ≤ i → G.Adj (f 1) (f i)) →
      (∀ i, 4 ≤ i → G.Adj (f 2) (f i) ∨ G.Adj (f 0) (f i)) →
      G.Adj (f 3) (f 5) → G.Adj (f 3) (f 6) → G.Adj (f 4) (f 6) → False) →
    (∃ v a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧
      ∀ x, G.Adj v x → x ≠ a → x ≠ b → G.Adj a x ∧ G.Adj b x) ∨
    ∃ A : Set V, (G.induce A).Colorable 2 ∧ ¬ HasCliqueMinor (G.induce Aᶜ) 5

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Join the branch sets indexed by a connected set, by lifting walks one edge at a time. -/
lemma join_connected (B : W → Set V)
    (hc : ∀ i, (G.induce (B i)).Connected)
    (he : ∀ ⦃i j⦄, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y)
    (S : Set W) (hs : (H.induce S).Connected) :
    (G.induce {x | ∃ i ∈ S, x ∈ B i}).Connected := by
  let T : Set V := {x | ∃ i ∈ S, x ∈ B i}
  let inc (i : S) : G.induce (B i) →g G.induce T :=
    ⟨fun x => ⟨x, i, i.property, x.property⟩, fun {_ _} h => h⟩
  have go (i j : S) (p : (H.induce S).Walk i j) :
      ∀ (x : B i) (y : B j), (G.induce T).Reachable (inc i x) (inc j y) := by
    induction p with
    | nil =>
      intro x y
      exact ((hc _).preconnected x y).map (inc _)
    | @cons i b j e p ih =>
      intro x y
      obtain ⟨u, hu, v, hv, huv⟩ := he (induce_adj.mp e)
      have a : (G.induce T).Adj (inc i ⟨u, hu⟩) (inc b ⟨v, hv⟩) := huv
      exact (((hc _).preconnected x ⟨u, hu⟩).map (inc i)).trans
        (a.reachable.trans (ih ⟨v, hv⟩ y))
  refine (connected_iff _).mpr ⟨?_, ?_⟩
  · rintro ⟨x, i, hi, hx⟩ ⟨y, j, hj, hy⟩
    obtain ⟨p⟩ := hs.preconnected ⟨i, hi⟩ ⟨j, hj⟩
    exact go ⟨i, hi⟩ ⟨j, hj⟩ p ⟨x, hx⟩ ⟨y, hy⟩
  · obtain ⟨i⟩ := hs.nonempty
    obtain ⟨x⟩ := (hc i).nonempty
    exact ⟨inc i x⟩

lemma lift_model {t : ℕ} (B : W → Set V)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hc : ∀ i, (G.induce (B i)).Connected)
    (he : ∀ ⦃i j⦄, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y)
    (hm : HasCliqueMinor H t) : HasCliqueMinor G t := by
  obtain ⟨A, ha, da, ca, ea⟩ := hm
  refine ⟨fun k => {x | ∃ i ∈ A k, x ∈ B i}, ?_, ?_, fun k =>
    join_connected B hc he _ (ca k), ?_⟩
  · intro k
    obtain ⟨i, hi⟩ := ha k
    obtain ⟨x⟩ := (hc i).nonempty
    exact ⟨x, i, hi, x.property⟩
  · intro k l hkl
    apply Set.disjoint_left.mpr
    rintro x ⟨i, hi, hx⟩ ⟨j, hj, hy⟩
    exact Set.disjoint_left.mp (hd i j (fun h => Set.disjoint_left.mp (da k l hkl)
      (h ▸ hi) hj)) hx hy
  · intro k l hkl
    obtain ⟨i, hi, j, hj, e⟩ := ea k l hkl
    obtain ⟨x, hx, y, hy, h⟩ := he e
    exact ⟨x, ⟨i, hi, hx⟩, y, ⟨j, hj, hy⟩, h⟩

lemma singleton_conn (G : SimpleGraph V) (x : V) :
    (G.induce {x}).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨x, rfl⟩, ?_⟩
  rintro ⟨y, hy⟩
  change y = x at hy
  subst y
  exact Reachable.refl _

lemma clique_model [Fintype V] (S : Set V) (hsize : 7 ≤ S.ncard)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) : HasCliqueMinor G 7 := by
  classical
  have hcard : Fintype.card (Fin 7) ≤ Fintype.card S := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hsize
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have ne (i j : Fin 7) (hij : i ≠ j) : (e i : V) ≠ e j :=
    fun hh => hij (e.injective (Subtype.ext hh))
  refine ⟨fun i => {(e i : V)}, fun i => ⟨_, rfl⟩, ?_, fun i => singleton_conn G _, ?_⟩
  · intro i j hij
    exact Set.disjoint_singleton.mpr (ne i j hij)
  · intro i j hij
    exact ⟨_, rfl, _, rfl, h _ (e i).property _ (e j).property (ne i j hij)⟩

/-- Any colouring off v must see all six colours on its neighbours. -/
lemma all_six (bad : ¬ G.Colorable 6) (v : V) (c : V → Fin 6)
    (proper : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y) :
    c '' G.neighborSet v = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro a
  by_contra ha
  apply bad
  refine ⟨Coloring.mk (fun x => if x = v then a else c x) ?_⟩
  intro x y e
  by_cases hx : x = v
  · subst x
    simp only [if_neg e.ne.symm]
    exact fun h => ha ⟨y, e, h.symm⟩
  by_cases hy : y = v
  · subst y
    simp only [if_neg hx]
    exact fun h => ha ⟨x, e.symm, h⟩
  · simp only [if_neg hx, if_neg hy]
    exact proper _ _ hx hy e

/-- Colour after contracting v and an independent set of neighbours, leaving v free. -/
lemma star_coloring [Fintype V] (hm : ¬ HasCliqueMinor G 7)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → ¬ HasCliqueMinor H 7 → H.Colorable 6)
    (v : V) (I : Set V) (hi : I ⊆ G.neighborSet v)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) (hne : I.Nonempty) :
    ∃ c : V → Fin 6, (∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y) ∧
      (∀ x ∈ I, c x = c v) ∧ ∀ x ∈ G.neighborSet v \ I, c x ≠ c v := by
  classical
  have hv : v ∉ I := fun h => (show G.Adj v v from hi h).ne rfl
  let U := {x : V // x ∉ I}
  let center : U := ⟨v, hv⟩
  let f : V → U := fun x => if h : x ∉ I then ⟨x, h⟩ else center
  have self (x : U) : f x = x := dif_pos x.property
  have foldI {x} (h : x ∈ I) : f x = center := dif_neg (not_not.mpr h)
  have root {x} (h : x ∉ I) : (f x : V) = x := by simp [f, h]
  have hfiber (i : U) : (G.induce {x | f x = i}).Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨i, self i⟩, ?_⟩
    rintro ⟨x, hx⟩
    change f x = i at hx
    subst i
    by_cases h : x ∈ I
    · apply Adj.reachable
      apply induce_adj.mpr
      change G.Adj (f x : V) x
      rw [foldI h]
      exact hi h
    · have he : (⟨(f x : V), self (f x)⟩ : {u | f u = f x}) = ⟨x, rfl⟩ :=
        Subtype.ext (root h)
      rw [he]
  have hfree : ¬ HasCliqueMinor (G.map f) 7 := by
    intro h
    apply hm
    refine lift_model (fun i => {x | f x = i}) ?_ hfiber ?_ h
    · intro i j hij
      exact Set.disjoint_left.mpr fun _ a b => hij (Eq.trans (Eq.symm a) b)
    · intro i j e
      obtain ⟨_, x, y, exy, hx, hy⟩ := (map_adj' f G i j).mp e
      exact ⟨x, hx, y, hy, exy⟩
  obtain ⟨a, ha⟩ := hne
  have lt : Fintype.card U < Fintype.card V :=
    Fintype.card_subtype_lt (p := fun x => x ∉ I) (x := a) (not_not.mpr ha)
  obtain ⟨C⟩ := small U (G.map f) lt hfree
  have diff (x y : V) (h : G.Adj x y) (hxy : f x ≠ f y) : C (f x) ≠ C (f y) :=
    C.valid ((map_adj' f G _ _).mpr ⟨hxy, x, y, h, rfl, rfl⟩)
  have fv : f v = center := self center
  refine ⟨fun x => C (f x), ?_, fun x hx => congrArg C ((foldI hx).trans fv.symm), ?_⟩
  · intro x y hx hy h
    apply diff _ _ h
    intro he
    have he' : (f x : V) = f y := congrArg Subtype.val he
    by_cases xi : x ∈ I <;> by_cases yi : y ∈ I
    · exact hind x xi y yi h
    · rw [foldI xi, root yi] at he'
      exact hy he'.symm
    · rw [root xi, foldI yi] at he'
      exact hx he'
    · rw [root xi, root yi] at he'
      exact h.ne he'
  · rintro x ⟨h, hx⟩
    have e : G.Adj v x := h
    apply diff _ _ e.symm
    intro he
    exact e.ne ((root hv).symm.trans ((congrArg Subtype.val he.symm).trans (root hx)))

lemma remove_color [Fintype V] (bad : ¬ G.Colorable 6)
    (v : V) (I : Set V) (c : V → Fin 6)
    (proper : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y)
    (same : ∀ x ∈ I, c x = c v) :
    5 ≤ (c '' (G.neighborSet v \ I)).ncard := by
  let A := c '' (G.neighborSet v \ I)
  have sub : Set.univ ⊆ insert (c v) A := by
    rw [← all_six bad v c proper]
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : x ∈ I
    · exact Set.mem_insert_iff.mpr (Or.inl (same x h))
    · exact Set.mem_insert_of_mem _ ⟨x, ⟨hx, h⟩, rfl⟩
  have h := Set.ncard_le_ncard sub
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  have u : (insert (c v) A).ncard ≤ A.ncard + 1 := Set.ncard_insert_le _ _
  change 5 ≤ A.ncard
  omega

lemma local_bound [Fintype V] (hm : ¬ HasCliqueMinor G 7)
    (bad : ¬ G.Colorable 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → ¬ HasCliqueMinor H 7 → H.Colorable 6)
    (v : V) (I : Set V) (hi : I ⊆ G.neighborSet v)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) (hne : I.Nonempty) :
    I.ncard + 5 ≤ (G.neighborSet v).ncard := by
  obtain ⟨c, hp, hc, _⟩ := star_coloring hm small v I hi hind hne
  have h : 5 ≤ (G.neighborSet v \ I).ncard :=
    (remove_color bad v I c hp hc).trans Set.ncard_image_le
  have := Set.ncard_sdiff_add_ncard_of_subset hi
  omega

lemma delete_coloring [Fintype V] (hm : ¬ HasCliqueMinor G 7)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → ¬ HasCliqueMinor H 7 → H.Colorable 6)
    (v : V) :
    ∃ c : V → Fin 6, ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y := by
  classical
  let S : Set V := {x | x ≠ v}
  have lt : Fintype.card S < Fintype.card V :=
    Fintype.card_subtype_lt (p := (· ∈ S)) (x := v) (fun h => h rfl)
  have free : ¬ HasCliqueMinor (G.induce S) 7 := by
    intro h
    apply hm
    refine lift_model (fun i : S => {(i : V)}) ?_ (fun i => singleton_conn G _) ?_ h
    · intro i j hij
      exact Set.disjoint_singleton.mpr fun he => hij (Subtype.ext he)
    · exact fun {_ _} e => ⟨_, rfl, _, rfl, induce_adj.mp e⟩
  obtain ⟨C⟩ := small S (G.induce S) lt free
  refine ⟨fun x => if h : x ≠ v then C ⟨x, h⟩ else 0, ?_⟩
  intro x y hx hy e
  simp only [dif_pos hx, dif_pos hy]
  exact C.valid (induce_adj.mpr e)

lemma degree_bound [Fintype V] (hm : ¬ HasCliqueMinor G 7)
    (bad : ¬ G.Colorable 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → ¬ HasCliqueMinor H 7 → H.Colorable 6)
    (v : V) : 7 ≤ (G.neighborSet v).ncard := by
  obtain ⟨c, hp⟩ := delete_coloring hm small v
  have six : 6 ≤ (G.neighborSet v).ncard := by
    have a : (c '' G.neighborSet v).ncard ≤ (G.neighborSet v).ncard :=
      Set.ncard_image_le
    rw [all_six bad v c hp, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin] at a
    exact a
  by_contra! lt
  apply hm
  apply clique_model (insert v (G.neighborSet v))
  · rw [Set.ncard_insert_of_notMem G.notMem_neighborSet_self]
    omega
  intro x hx y hy hxy
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact (Set.mem_insert_iff.mp hy).resolve_left (Ne.symm hxy)
  rcases Set.mem_insert_iff.mp hy with rfl | hy
  · exact Adj.symm hx
  by_contra hn
  have b := local_bound hm bad small v {x, y} (by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption) (by
    intro i hi j hj e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact e.ne rfl
    · exact hn e
    · exact hn e.symm
    · exact e.ne rfl) ⟨x, by simp⟩
  rw [Set.ncard_pair hxy] at b
  omega

/-- If x and y are the unique neighbours with their colours, they are linked by a
    two-colour walk avoiding v. Otherwise interchange the colours in x's component.
    This is the Kempe path argument used for contraction-critical graphs, e.g.
    Rolek and Song, Coloring graphs with forbidden minors. -/
lemma kempe_path (bad : ¬ G.Colorable 6) (v : V) (c : V → Fin 6)
    (proper : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y)
    (x y : V) (hx : G.Adj v x) (hy : G.Adj v y) (hxy : c x ≠ c y)
    (ux : ∀ z ∈ G.neighborSet v, c z = c x → z = x)
    (uy : ∀ z ∈ G.neighborSet v, c z = c y → z = y) :
    let S : Set V := {z | z ≠ v ∧ (c z = c x ∨ c z = c y)}
    (G.induce S).Reachable ⟨x, hx.ne.symm, Or.inl rfl⟩ ⟨y, hy.ne.symm, Or.inr rfl⟩ := by
  classical
  intro S
  let X : S := ⟨x, hx.ne.symm, Or.inl rfl⟩
  let R (z : V) := ∃ hz : z ∈ S, (G.induce S).Reachable X ⟨z, hz⟩
  let p := Equiv.swap (c x) (c y)
  let d (z : V) := if R z then p (c z) else c z
  have outside (a b : V) (hb : b ≠ v) (e : G.Adj a b) (ra : R a) (rb : ¬ R b) :
      p (c b) = c b := by
    have h : ¬ (c b = c x ∨ c b = c y) := by
      intro h
      obtain ⟨ha, walk⟩ := ra
      exact rb ⟨⟨hb, h⟩, walk.trans (Adj.reachable (induce_adj.mpr e))⟩
    exact Equiv.swap_apply_of_ne_of_ne (fun he => h (.inl he)) (fun he => h (.inr he))
  have valid : ∀ a b, a ≠ v → b ≠ v → G.Adj a b → d a ≠ d b := by
    intro a b ha hb e
    have ne := proper a b ha hb e
    have ne' := p.injective.ne ne
    unfold d
    split_ifs with ra rb rb
    · exact ne'
    · rwa [outside a b hb e ra rb] at ne'
    · rwa [outside b a ha e.symm rb ra] at ne'
    · exact ne
  obtain ⟨z, hz, eq⟩ := (show c x ∈ d '' G.neighborSet v by
    rw [all_six bad v d valid]
    exact Set.mem_univ _)
  by_cases rz : R z
  · simp only [d, if_pos rz, p, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at eq
    obtain rfl := uy z hz eq
    exact rz.choose_spec
  · simp only [d, if_neg rz] at eq
    obtain rfl := ux z hz eq
    exact False.elim (rz ⟨X.property, Reachable.refl X⟩)

lemma tight_star [Fintype V] (hm : ¬ HasCliqueMinor G 7)
    (bad : ¬ G.Colorable 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → ¬ HasCliqueMinor H 7 → H.Colorable 6)
    (v : V) (I : Set V) (hi : I ⊆ G.neighborSet v)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) (hne : I.Nonempty)
    (size : (G.neighborSet v \ I).ncard = 5) :
    ∃ c : V → Fin 6, (∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y) ∧
      (∀ x ∈ I, c x = c v) ∧
      ∀ x ∈ G.neighborSet v \ I, ∀ z ∈ G.neighborSet v, c z = c x → z = x := by
  obtain ⟨c, hp, hc, hd⟩ := star_coloring hm small v I hi hind hne
  have inj : Set.InjOn c (G.neighborSet v \ I) := by
    apply (Set.ncard_image_iff (Set.toFinite _)).mp
    apply le_antisymm Set.ncard_image_le
    rw [size]
    exact remove_color bad v I c hp hc
  refine ⟨c, hp, hc, ?_⟩
  intro x hx z hz eq
  have hzi : z ∉ I := fun h => hd x hx (eq.symm.trans (hc z h))
  exact inj ⟨hz, hzi⟩ hx eq

/-- Stop immediately before the first vertex in A. -/
lemma first_contact {S : Set V} {x y : S} (r : (G.induce S).Reachable x y)
    (A : Set V) (hx : (x : V) ∉ A) (hy : (y : V) ∈ A) :
    ∃ B : Set V, (x : V) ∈ B ∧ (G.induce B).Connected ∧ B ⊆ S ∧ Disjoint B A ∧
      ∃ u ∈ B, ∃ w ∈ A, G.Adj u w := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => exact False.elim (hx hy)
  | @cons x b y e p ih =>
    have h : G.Adj x b := e
    by_cases hb : (b : V) ∈ A
    · refine ⟨{x.val}, rfl, singleton_conn G _, Set.singleton_subset_iff.mpr x.property,
        ?_, x, rfl, b, hb, h⟩
      exact Set.disjoint_singleton_left.mpr hx
    · obtain ⟨B, hB, conn, sub, dis, u, hu, w, hw, huw⟩ := ih hb hy
      refine ⟨{x.val} ∪ B, Or.inl rfl, ?_, ?_, ?_, u, Or.inr hu, w, hw, huw⟩
      · exact connected_induce_union (singleton_conn G _).preconnected conn.preconnected
          rfl hB h
      · exact Set.union_subset (Set.singleton_subset_iff.mpr x.property) sub
      · exact Disjoint.union_left (Set.disjoint_singleton_left.mpr hx) dis

/-- Build a model one branch at a time. P keeps the incidences to earlier branches. -/
lemma add_branch {n : ℕ} {P : Set V → Prop} (A : Set V)
    (conn : (G.induce A).Connected) (pa : P A)
    (more : ∃ B : Fin n → Set V,
      (∀ i, (G.induce (B i)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j) ∧ ∃ u ∈ B i, ∃ w ∈ B j, G.Adj u w) ∧
      ∀ s ∈ Set.range B, P s ∧ Disjoint A s ∧ ∃ u ∈ A, ∃ w ∈ s, G.Adj u w) :
    ∃ B : Fin (n+1) → Set V,
      (∀ i, (G.induce (B i)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j) ∧ ∃ u ∈ B i, ∃ w ∈ B j, G.Adj u w) ∧
      ∀ s ∈ Set.range B, P s := by
  obtain ⟨B, hc, he, hp'⟩ := more
  have hp (i : Fin n) := hp' _ ⟨i, rfl⟩
  refine ⟨Fin.cons A B, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact conn
    | succ i => exact hc i
  · intro i j h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact False.elim (h rfl)
      | succ j => exact (hp j).2
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        obtain ⟨_, d, u, hu, w, hw, e⟩ := hp i
        exact ⟨d.symm, w, hw, u, hu, e.symm⟩
      | succ j => exact he i j fun e => h (congrArg Fin.succ e)
  · rintro _ ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => exact pa
    | succ i => exact (hp i).1

lemma pack_model {n : ℕ} (m : ∃ B : Fin n → Set V,
      (∀ i, (G.induce (B i)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j) ∧ ∃ u ∈ B i, ∃ w ∈ B j, G.Adj u w) ∧
      ∀ _s ∈ Set.range B, True) : HasCliqueMinor G n := by
  obtain ⟨B, hc, he, _⟩ := m
  refine ⟨B, ?_, fun i j hij => (he i j hij).1, hc, fun i j hij => (he i j hij).2⟩
  intro i
  obtain ⟨x⟩ := (hc i).nonempty
  exact ⟨x, x.property⟩

/-- The five remaining neighbours are ordered 2,3,4,5,6. Grow branches at
    3 and 5 first. Stop each walk from 4 at its first contact with those branches. -/
lemma path_branches (bad : ¬ G.Colorable 6) (v : V) (f : Fin 7 ↪ V)
    (adj : ∀ i, G.Adj v (f i)) (c : V → Fin 6)
    (proper : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y)
    (uniq : ∀ i : Fin 7, 2 ≤ i → ∀ z ∈ G.neighborSet v, c z = c (f i) → z = f i) :
    ∃ B C D : Set V,
      (G.induce B).Connected ∧ (G.induce C).Connected ∧ (G.induce D).Connected ∧
      f 3 ∈ B ∧ f 4 ∈ C ∧ f 5 ∈ D ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D ∧
      (∀ i, f i ∈ B → i = 3) ∧ (∀ i, f i ∈ C → i = 4) ∧ (∀ i, f i ∈ D → i = 5) ∧
      Disjoint B C ∧ Disjoint B D ∧ Disjoint C D ∧
      (∃ b ∈ B, G.Adj (f 2) b) ∧ (∃ d ∈ D, G.Adj (f 6) d) ∧
      (∃ b ∈ B, ∃ z ∈ C, G.Adj b z) ∧ ∃ d ∈ D, ∃ z ∈ C, G.Adj d z := by
  let S (i j : Fin 7) : Set V := {z | z ≠ v ∧ (c z = c (f i) ∨ c z = c (f j))}
  have idx (i j : Fin 7) (hi : 2 ≤ i) (e : c (f i) = c (f j)) : i = j :=
    (f.injective (uniq i hi _ (adj j) e.symm)).symm
  have reach (i j : Fin 7) (hi : 2 ≤ i) (hj : 2 ≤ j) (ne : i ≠ j) :
      (G.induce (S i j)).Reachable ⟨f i, (adj i).ne.symm, Or.inl rfl⟩
        ⟨f j, (adj j).ne.symm, Or.inr rfl⟩ :=
    kempe_path bad v c proper _ _ (adj i) (adj j)
      (fun h => ne (idx i j hi h)) (uniq i hi) (uniq j hj)
  have which (i j : Fin 7) (hi : 2 ≤ i) (hj : 2 ≤ j) {k : Fin 7} (h : f k ∈ S i j) :
      k = i ∨ k = j :=
    h.2.imp (fun e => (idx i k hi e.symm).symm) (fun e => (idx j k hj e.symm).symm)
  have sep (i j l m : Fin 7) (hi : 2 ≤ i) (hj : 2 ≤ j)
      (ne : i ≠ l ∧ i ≠ m ∧ j ≠ l ∧ j ≠ m) : Disjoint (S i j) (S l m) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨_, a|a⟩ ⟨_, b|b⟩
    · exact ne.1 (idx i l hi (a.symm.trans b))
    · exact ne.2.1 (idx i m hi (a.symm.trans b))
    · exact ne.2.2.1 (idx j l hj (a.symm.trans b))
    · exact ne.2.2.2 (idx j m hj (a.symm.trans b))
  obtain ⟨B, b, bc, bs, ba, u, hu, a, ha, eba⟩ :=
    first_contact (reach 3 2 (by decide) (by decide) (by decide)) {f 2}
      (f.injective.ne (by decide : (3 : Fin 7) ≠ 2)) rfl
  obtain ⟨D, d, dc, ds, de, w, hw, e, he, ede⟩ :=
    first_contact (reach 5 6 (by decide) (by decide) (by decide)) {f 6}
      (f.injective.ne (by decide : (5 : Fin 7) ≠ 6)) rfl
  have ob (i) (h : f i ∈ B) : i = 3 := by
    refine (which 3 2 (by decide) (by decide) (bs h)).resolve_right ?_
    rintro rfl
    exact Set.disjoint_left.mp ba h rfl
  have od (i) (h : f i ∈ D) : i = 5 := by
    refine (which 5 6 (by decide) (by decide) (ds h)).resolve_right ?_
    rintro rfl
    exact Set.disjoint_left.mp de h rfl
  obtain ⟨L, l, lc, ls, lb, z, hz, t, ht, zt⟩ :=
    first_contact (reach 4 3 (by decide) (by decide) (by decide)) B
      (fun h => (by decide : (4 : Fin 7) ≠ 3) (ob 4 h)) b
  obtain ⟨R, r, rc, rs, rd, z', hz', t', ht', zt'⟩ :=
    first_contact (reach 4 5 (by decide) (by decide) (by decide)) D
      (fun h => (by decide : (4 : Fin 7) ≠ 5) (od 4 h)) d
  have oc (i) (h : f i ∈ L ∪ R) : i = 4 := by
    rcases h with h|h
    · refine (which 4 3 (by decide) (by decide) (ls h)).resolve_right ?_
      rintro rfl
      exact Set.disjoint_left.mp lb h b
    · refine (which 4 5 (by decide) (by decide) (rs h)).resolve_right ?_
      rintro rfl
      exact Set.disjoint_left.mp rd h d
  have br := (sep 3 2 4 5 (by decide) (by decide) (by decide)).mono bs rs
  have bd := (sep 3 2 5 6 (by decide) (by decide) (by decide)).mono bs ds
  have ld := (sep 4 3 5 6 (by decide) (by decide) (by decide)).mono ls ds
  change a = f 2 at ha
  change e = f 6 at he
  subst a e
  refine ⟨B, L ∪ R, D, bc, induce_union_connected lc.preconnected rc.preconnected
    ⟨_, l, r⟩, dc, b, Or.inl l, d, fun h => (bs h).1 rfl, ?_, fun h => (ds h).1 rfl,
    ob, oc, od, lb.symm.union_right br, bd, ld.union_left rd, ⟨u, hu, eba.symm⟩,
    ⟨w, hw, ede.symm⟩, ⟨t, ht, z, Or.inl hz, zt.symm⟩, t', ht', z', Or.inr hz', zt'.symm⟩
  rintro (h | h)
  · exact (ls h).1 rfl
  · exact (rs h).1 rfl

/- Any extra edge needed from branch 2 can also come from 0. The other
    four possible missing links follow from the two-colour paths. -/
set_option maxHeartbeats 700000 in
lemma complete_pattern (bad : ¬ G.Colorable 6) (v : V) (f : Fin 7 ↪ V)
    (adj : ∀ i, G.Adj v (f i)) (c : V → Fin 6)
    (proper : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y)
    (uniq : ∀ i : Fin 7, 2 ≤ i → ∀ z ∈ G.neighborSet v, c z = c (f i) → z = f i)
    (h02 : G.Adj (f 0) (f 2)) (h1 : ∀ i, 2 ≤ i → G.Adj (f 1) (f i))
    (h2 : ∀ i, 4 ≤ i → G.Adj (f 2) (f i) ∨ G.Adj (f 0) (f i))
    (h35 : G.Adj (f 3) (f 5)) (h36 : G.Adj (f 3) (f 6)) (h46 : G.Adj (f 4) (f 6)) :
    HasCliqueMinor G 7 := by
  obtain ⟨B, C, D, bc, cc, dc, b, k, d, vb, vc, vd, ob, oc, od, bC, bD, cD,
      ⟨u, hu, eu⟩, ⟨w, hw, ew⟩, eBC, eDC⟩ := path_branches bad v f adj c proper uniq
  let A : Set V := {f 0} ∪ {f 2}
  have ac : (G.induce A).Connected :=
    connected_induce_union (singleton_conn G _).preconnected (singleton_conn G _).preconnected
      rfl rfl h02
  have av : v ∉ A := by
    rintro (h | h)
    · exact (adj 0).ne h
    · exact (adj 2).ne h
  have an (i : Fin 7) (n0 : i ≠ 0) (n2 : i ≠ 2) : f i ∉ A := by
    rintro (h | h)
    · exact n0 (f.injective h)
    · exact n2 (f.injective h)
  have ax (i : Fin 7) (hi : 4 ≤ i) (T : Set V) (ht : f i ∈ T) :
      ∃ z ∈ A, ∃ t ∈ T, G.Adj z t := by
    rcases h2 i hi with e | e
    · exact ⟨_, Or.inr rfl, _, ht, e⟩
    · exact ⟨_, Or.inl rfl, _, ht, e⟩
  have away {T : Set V} {j : Fin 7} (onlyT : ∀ i, f i ∈ T → i = j)
      (hi : 2 < j) (hj : j < 6) :
      Disjoint {f 1} T ∧ Disjoint A T ∧ Disjoint {f 6} T := by
    simp only [A, Set.disjoint_union_left, Set.disjoint_singleton_left]
    exact ⟨fun h => by have := onlyT 1 h; omega,
      ⟨fun h => by have := onlyT 0 h; omega, fun h => by have := onlyT 2 h; omega⟩,
      fun h => by have := onlyT 6 h; omega⟩
  obtain ⟨yb, ab, eb⟩ := away ob (by decide) (by decide)
  obtain ⟨yc, ac', ec⟩ := away oc (by decide) (by decide)
  obtain ⟨yd, ad, ed⟩ := away od (by decide) (by decide)
  apply pack_model
  refine add_branch (P := fun _ => True) {v} (singleton_conn G v) trivial ?_
  refine add_branch {f 1} (singleton_conn G _)
    ⟨trivial, Set.disjoint_singleton.mpr (adj 1).ne, _, rfl, _, rfl, adj 1⟩ ?_
  refine add_branch A ac
    ⟨⟨trivial, Set.disjoint_singleton_left.mpr av, v, rfl, f 0, Or.inl rfl, adj 0⟩,
      Set.disjoint_singleton_left.mpr (an 1 (by decide) (by decide)), f 1, rfl, f 2, Or.inr rfl,
      h1 2 (by decide)⟩ ?_
  refine add_branch {f 6} (singleton_conn G _)
    ⟨⟨⟨trivial, Set.disjoint_singleton.mpr (adj 6).ne, _, rfl, _, rfl, adj 6⟩,
      Set.disjoint_singleton.mpr (h1 6 (by decide)).ne, _, rfl, _, rfl, h1 6 (by decide)⟩,
      Set.disjoint_singleton_right.mpr (an 6 (by decide) (by decide)), ax 6 (by decide) _ rfl⟩ ?_
  refine add_branch B bc
    ⟨⟨⟨⟨trivial, Set.disjoint_singleton_left.mpr vb, _, rfl, _, b, adj 3⟩,
      yb, _, rfl, _, b, h1 3 (by decide)⟩, ab, f 2, Or.inr rfl, u, hu, eu⟩,
      eb, _, rfl, _, b, h36.symm⟩ ?_
  refine add_branch D dc
    ⟨⟨⟨⟨⟨trivial, Set.disjoint_singleton_left.mpr vd, _, rfl, _, d, adj 5⟩,
      yd, _, rfl, _, d, h1 5 (by decide)⟩, ad, ax 5 (by decide) D d⟩,
      ed, _, rfl, _, hw, ew⟩, bD, _, b, _, d, h35⟩ ?_
  refine add_branch C cc
    ⟨⟨⟨⟨⟨⟨trivial, Set.disjoint_singleton_left.mpr vc, _, rfl, _, k, adj 4⟩,
      yc, _, rfl, _, k, h1 4 (by decide)⟩, ac', ax 4 (by decide) C k⟩,
      ec, _, rfl, _, k, h46.symm⟩, bC, eBC⟩, cD.symm, eDC⟩ ?_
  exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ ⟨i, _⟩ => Fin.elim0 i⟩

lemma no_pattern [Fintype V] (hm : ¬ HasCliqueMinor G 7)
    (bad : ¬ G.Colorable 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → ¬ HasCliqueMinor H 7 → H.Colorable 6)
    (v : V) (f : Fin 7 ↪ V)
    (adj : G.neighborSet v = Set.range f)
    (h01 : ¬ G.Adj (f 0) (f 1))
    (h02 : G.Adj (f 0) (f 2)) (h1 : ∀ i, 2 ≤ i → G.Adj (f 1) (f i))
    (h2 : ∀ i, 4 ≤ i → G.Adj (f 2) (f i) ∨ G.Adj (f 0) (f i))
    (h35 : G.Adj (f 3) (f 5)) (h36 : G.Adj (f 3) (f 6)) (h46 : G.Adj (f 4) (f 6)) :
    False := by
  let I : Set V := {f 0, f 1}
  have ha (i) : G.Adj v (f i) := by
    rw [← mem_neighborSet, adj]
    exact ⟨i, rfl⟩
  have hi : I ⊆ G.neighborSet v := by
    intro z hz
    simp only [I, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> exact ha _
  have hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
    intro x hx y hy e
    simp only [I, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact e.ne rfl
    · exact h01 e
    · exact h01 e.symm
    · exact e.ne rfl
  have size : (G.neighborSet v \ I).ncard = 5 := by
    have s := Set.ncard_sdiff_add_ncard_of_subset hi
    have n : (G.neighborSet v).ncard = 7 := by
      rw [adj, Set.ncard_range_of_injective f.injective, Nat.card_fin]
    have two : I.ncard = 2 := Set.ncard_pair (f.injective.ne (by decide : (0 : Fin 7) ≠ 1))
    omega
  obtain ⟨c, hp, _, hu⟩ := tight_star hm bad small v I hi hind ⟨f 0, Or.inl rfl⟩ size
  apply hm
  refine complete_pattern bad v f ha c hp ?_ h02 h1 h2 h35 h36 h46
  intro i h
  apply hu
  refine ⟨ha i, ?_⟩
  simp only [I, Set.mem_insert_iff, Set.mem_singleton_iff, f.injective.eq_iff]
  omega

/-- Put the colours on the two induced parts into disjoint intervals. -/
lemma join_palettes (A : Set V) (p q : ℕ) (hp : (G.induce A).Colorable p)
    (hq : (G.induce Aᶜ).Colorable q) : G.Colorable (p+q) := by
  classical
  obtain ⟨a⟩ := hp
  obtain ⟨b⟩ := hq
  let c (v : V) : Fin (p+q) :=
    if h : v ∈ A then (a ⟨v, h⟩).castAdd q else (b ⟨v, h⟩).natAdd p
  refine ⟨Coloring.mk c ?_⟩
  intro v w e he
  have eq := congrArg Fin.val he
  unfold c at eq
  split_ifs at eq with hv hw hw
  · exact a.valid (induce_adj.mpr e) (Fin.ext eq)
  · change (a ⟨v, hv⟩).val = p + (b ⟨w, hw⟩).val at eq
    omega
  · change p + (b ⟨v, hv⟩).val = (a ⟨w, hw⟩).val at eq
    omega
  · change p + (b ⟨v, hv⟩).val = p + (b ⟨w, hw⟩).val at eq
    exact b.valid (induce_adj.mpr e) (Fin.ext (Nat.add_left_cancel eq))

lemma smaller_models [Fintype V] (hm : ¬ HasCliqueMinor G 7)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → ¬ HasCliqueMinor H 7 → H.Colorable 6)
    (W : Type) [Fintype W] (H : SimpleGraph W)
    (lt : Fintype.card W < Fintype.card V)
    (B : W → Set V) (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hc : ∀ i, (G.induce (B i)).Connected)
    (he : ∀ ⦃i j⦄, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y) :
    H.Colorable 6 :=
  small W H lt (fun h => hm (lift_model B hd hc he h))

lemma eliminate_dominated [Fintype V] (hm : ¬ HasCliqueMinor G 7)
    (bad : ¬ G.Colorable 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → ¬ HasCliqueMinor H 7 → H.Colorable 6)
    (x y : V) (ne : x ≠ y) : ¬ G.neighborSet x ⊆ G.neighborSet y := by
  intro sub
  obtain ⟨c, hp⟩ := delete_coloring hm small x
  obtain ⟨z, hz, eq⟩ := (show c y ∈ c '' G.neighborSet x by
    rw [all_six bad x c hp]
    exact Set.mem_univ _)
  exact hp z y (show G.Adj x z from hz).ne.symm ne.symm (Adj.symm (sub hz)) eq

/-- From a fixed vertex outside S, reach each s in S while avoiding S minus s.
    The union of the truncated paths is a single external branch. -/
lemma outside_branch [Fintype V]
    (conn : ∀ T : Set V, T.ncard < 7 → (G.induce Tᶜ).Preconnected)
    (S : Set V) (size : S.ncard ≤ 7) (z : V) (hz : z ∉ S) :
    ∃ A : Set V, (G.induce A).Connected ∧ Disjoint A S ∧
      ∀ x ∈ S, ∃ a ∈ A, G.Adj a x := by
  classical
  have paths (x : S) : ∃ C : Set V, z ∈ C ∧ (G.induce C).Connected ∧
      Disjoint C S ∧ ∃ u ∈ C, G.Adj u x := by
    let T := S \ {x.val}
    have lt : T.ncard < 7 := by
      have h : T.ncard + 1 = S.ncard := by
        simpa only [T, Set.ncard_singleton] using
          Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr x.property)
      omega
    have a : z ∈ Tᶜ := fun h => hz h.1
    have b : x.val ∈ Tᶜ := fun h => h.2 rfl
    have h := conn T lt ⟨z, a⟩ ⟨x, b⟩
    obtain ⟨C, hc, cc, sub, d, u, hu, w, hw, e⟩ :=
      first_contact h {x.val} (fun eq => hz ((show z = x.val from eq).symm ▸ x.property)) rfl
    refine ⟨C, hc, cc, ?_, u, hu, ?_⟩
    · exact Set.disjoint_left.mpr fun y hy hys =>
        sub hy ⟨hys, Set.disjoint_left.mp d hy⟩
    · exact (show w = x.val from hw) ▸ e
  choose C zc cc ds edge using paths
  let A : Set V := insert z {y | ∃ i : S, y ∈ C i}
  have za : z ∈ A := Or.inl rfl
  have sub (i : S) : C i ⊆ A := fun y h => Or.inr ⟨i, h⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨z, za⟩, ?_⟩
    rintro ⟨y, hy⟩
    rcases Set.mem_insert_iff.mp hy with rfl | ⟨i, hi⟩
    · exact Reachable.refl _
    · let inc : G.induce (C i) →g G.induce A :=
        ⟨fun w => ⟨w, sub i w.property⟩, fun {_ _} e => e⟩
      exact ((cc i).preconnected ⟨_, zc i⟩ ⟨_, hi⟩).map inc
  · apply Set.disjoint_left.mpr
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | ⟨i, hi⟩
    · exact hz
    · exact Set.disjoint_left.mp (ds i) hi
  · intro x hx
    obtain ⟨a, ha, h⟩ := edge ⟨x, hx⟩
    exact ⟨a, sub _ ha, h⟩

lemma no_small_six [Fintype V] (hm : ¬ HasCliqueMinor G 7)
    (conn : ∀ T : Set V, T.ncard < 7 → (G.induce Tᶜ).Preconnected)
    (deg : ∀ v, 7 ≤ (G.neighborSet v).ncard)
    (S : Set V) (size : S.ncard ≤ 7) : ¬ HasCliqueMinor (G.induce S) 6 := by
  classical
  rintro ⟨B, ne, dis, bc, edges⟩
  obtain ⟨u, _⟩ := ne 0
  obtain ⟨z, hz⟩ : ∃ z, z ∉ S := by
    by_contra! h
    have sub : insert u.val (G.neighborSet u) ⊆ S := fun x _ => h x
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_insert_of_notMem G.notMem_neighborSet_self] at le
    have d := deg u
    omega
  obtain ⟨A, ac, ad, ae⟩ := outside_branch conn S size z hz
  let D (i : Fin 6) : Set V := {x | ∃ y ∈ B i, x = (y : V)}
  have sub (i) : D i ⊆ S := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  apply hm
  apply pack_model
  refine add_branch (P := fun _ => True) A ac trivial ?_
  refine ⟨D, ?_, ?_, ?_⟩
  · intro i
    exact join_connected (fun y : S => {(y : V)}) (fun _ => singleton_conn G _)
      (fun {_ _} h => ⟨_, rfl, _, rfl, induce_adj.mp h⟩) (B i) (bc i)
  · intro i j hij
    obtain ⟨x, hx, y, hy, e⟩ := edges i j hij
    refine ⟨?_, x, ⟨x, hx, rfl⟩, y, ⟨y, hy, rfl⟩, induce_adj.mp e⟩
    apply Set.disjoint_left.mpr
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, eq⟩
    exact Set.disjoint_left.mp (dis i j hij) hp ((Subtype.ext eq : p = q).symm ▸ hq)
  · rintro _ ⟨i, rfl⟩
    obtain ⟨x, hx⟩ := ne i
    obtain ⟨a, ha, h⟩ := ae _ x.property
    exact ⟨trivial, ad.mono_right (sub i), a, ha, x, ⟨x, hx, rfl⟩, h⟩

lemma extend_triangle (v a b : V) (va : G.Adj v a) (vb : G.Adj v b) (ab : G.Adj a b)
    (hub : ∀ x, G.Adj v x → x ≠ a → x ≠ b → G.Adj a x ∧ G.Adj b x)
    (B : Fin 4 → Set V)
    (outside : ∀ i, B i ⊆ ({a,b} : Set V)ᶜ \ {v})
    (conn : ∀ i, (G.induce (B i)).Connected)
    (touch : ∀ i, ∃ x ∈ B i, G.Adj v x)
    (pair : ∀ i j, i ≠ j → Disjoint (B i) (B j) ∧ ∃ u ∈ B i, ∃ w ∈ B j, G.Adj u w) :
    HasCliqueMinor G 7 := by
  apply pack_model
  refine add_branch (P := fun _ => True) {v} (singleton_conn G v) trivial ?_
  refine add_branch {a} (singleton_conn G _)
    ⟨trivial, Set.disjoint_singleton.mpr va.ne, _, rfl, _, rfl, va⟩ ?_
  refine add_branch {b} (singleton_conn G _)
    ⟨⟨trivial, Set.disjoint_singleton.mpr vb.ne, _, rfl, _, rfl, vb⟩,
      Set.disjoint_singleton.mpr ab.ne, _, rfl, _, rfl, ab⟩ ?_
  refine ⟨B, conn, pair, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨x, hx, e⟩ := touch i
  have nv : v ∉ B i := fun h => (outside i h).2 rfl
  have na : a ∉ B i := fun h => (outside i h).1 (Or.inl rfl)
  have nb : b ∉ B i := fun h => (outside i h).1 (Or.inr rfl)
  obtain ⟨ax, bx⟩ := hub x e (fun eq => na (eq ▸ hx)) (fun eq => nb (eq ▸ hx))
  exact ⟨⟨⟨trivial, Set.disjoint_singleton_left.mpr nv, v, rfl, x, hx, e⟩,
    Set.disjoint_singleton_left.mpr na, a, rfl, x, hx, ax⟩,
    Set.disjoint_singleton_left.mpr nb, b, rfl, x, hx, bx⟩

lemma delete_hubs [Fintype V] (roots : H3) (hm : ¬ HasCliqueMinor G 7)
    (conn : ∀ T : Set V, T.ncard < 7 → (G.induce Tᶜ).Preconnected)
    (deg : ∀ v, 7 ≤ (G.neighborSet v).ncard)
    (v a b : V) (va : G.Adj v a) (vb : G.Adj v b) (ab : G.Adj a b)
    (hub : ∀ x, G.Adj v x → x ≠ a → x ≠ b → G.Adj a x ∧ G.Adj b x) :
    ¬ HasCliqueMinor (G.induce ({a,b} : Set V)ᶜ) 5 := by
  intro h
  let A : Set V := {a,b}
  have size : A.ncard = 2 := Set.ncard_pair ab.ne
  have hv : v ∈ Aᶜ := by
    simp only [A, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact fun he => he.elim va.ne vb.ne
  have four (T : Set V) (ht : T.ncard < 4) :
      (G.induce (Aᶜ \ insert v T)).Preconnected := by
    rw [Set.sdiff_eq, ← Set.compl_union]
    apply conn
    have u := Set.ncard_union_le A (insert v T)
    have z := Set.ncard_insert_le v T
    omega
  have count : 4 ≤ (G.neighborSet v ∩ Aᶜ).ncard := by
    rw [← Set.sdiff_eq]
    have sub : A ⊆ G.neighborSet v := by
      intro z hz
      simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact va
      · exact vb
    have eq := Set.ncard_sdiff_add_ncard_of_subset sub
    have d := deg v
    omega
  obtain ⟨B, out, hc, touch, pair⟩ := roots V G Aᶜ v hv four count h
  exact hm (extend_triangle v a b va vb ab hub B out hc touch pair)

lemma bipartite_removal [Fintype V] (roots : H3) (structureStep : H4)
    (hm : ¬ HasCliqueMinor G 7) (bad : ¬ G.Colorable 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → ¬ HasCliqueMinor H 7 → H.Colorable 6)
    (conn : ∀ T : Set V, T.ncard < 7 → (G.induce Tᶜ).Preconnected) :
    ∃ A : Set V, (G.induce A).Colorable 2 ∧ ¬ HasCliqueMinor (G.induce Aᶜ) 5 := by
  classical
  have deg := degree_bound hm bad small
  rcases structureStep V G hm conn deg (no_small_six hm conn deg)
      (local_bound hm bad small)
      (eliminate_dominated hm bad small) (no_pattern hm bad small) with
    ⟨v, a, b, va, vb, ab, hub⟩ | h
  · refine ⟨{a,b}, ?_, delete_hubs roots hm conn deg v a b va vb ab hub⟩
    apply Colorable.mono _ (colorable_of_fintype _)
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_pair ab.ne]
  · exact h

lemma inductive_step (connectivity : H1) (four : H2) (roots : H3) (structureStep : H4)
    [Fintype V] (hm : ¬ HasCliqueMinor G 7)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → ¬ HasCliqueMinor H 7 → H.Colorable 6) :
    G.Colorable 6 := by
  classical
  by_contra bad
  have conn := connectivity V G bad (smaller_models hm small)
  obtain ⟨A, hp, hq⟩ := bipartite_removal roots structureStep hm bad small conn
  exact bad (join_palettes A 2 4 hp (four _ _ hq))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_hadwiger_s_conjecture_for_t_7_p_0114.main := by
  intro h1 h2 h3 h4
  suffices aux : ∀ n : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → ¬ HasCliqueMinor G 7 → G.Colorable 6 by
    intro V inst G
    exact aux _ V G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V inst G eq hm
    apply inductive_step h1 h2 h3 h4 hm
    intro W iw H lt
    rw [eq] at lt
    exact ih _ lt W H rfl

end OMA.R_hadwiger_s_conjecture_for_t_7_p_0114_R1
