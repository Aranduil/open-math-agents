import OMAReductions.R_Erdos544_erdos_544_parts_ii_R1_H2_R1

-- Reduction Erdos544.erdos_544.parts.ii.R1.H2.R1.H2.R2 of step Erdos544.erdos_544.parts.ii.R1.H2.R1.H2
-- Credit: @kumagi

/-!
# Testing only the minimal failures of Hall's condition

Reserve a maximum independent set as labels. Outside it, give each vertex the
list of its neighbouring labels. A subfamily with fewer labels than vertices
would give an improving exchange unless two of its vertices conflict.
Only very special subfamilies need checking: the excess is one, every proper
subfamily passes Hall's test, and no label occurs just once.

The converse constructs the graph from these local tests. Thus H2 is a
shortening problem for lists with one chosen pair per minimal obstruction.
For every d labels at most d(d+1)/2 outside lists lie entirely in those
labels. This pruning bound needs no triangle condition on the chosen pairs.
The asymptotic shortening step is open.
-/

namespace OMA.R_Erdos544_erdos_544_parts_ii_R1_H2_R1_H2_R2

open Classical Finset

def H1 : Prop :=
  ∀ {N : ℕ} (L : Fin N → Finset (Fin N)) (U : Finset (Fin N)),
    (U.biUnion L).card < U.card → ∃ T ⊆ U,
      (T.biUnion L).card + 1 = T.card ∧
      (∀ A ⊂ T, A.card ≤ (A.biUnion L).card) ∧
      ∀ v ∈ T, (T.erase v).biUnion L = T.biUnion L

theorem obstruction : H1 := by
  intro N L U h
  let bad := U.powerset.filter fun A => (A.biUnion L).card < A.card
  have hu : U ∈ bad := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl), h⟩
  obtain ⟨T, ht, hmin⟩ := exists_min_image bad card ⟨U, hu⟩
  obtain ⟨htu, hd⟩ := mem_filter.mp ht
  have hs := mem_powerset.mp htu
  have proper : ∀ A ⊂ T, A.card ≤ (A.biUnion L).card := by
    intro A ha
    by_contra! hh
    exact (card_lt_card ha).not_ge (hmin A (mem_filter.mpr
      ⟨mem_powerset.mpr (ha.1.trans hs), hh⟩))
  have erase_bound (v) (hv : v ∈ T) :
      (T.erase v).biUnion L = T.biUnion L ∧ (T.biUnion L).card + 1 = T.card := by
    have le := proper _ (erase_ssubset hv)
    rw [card_erase_of_mem hv] at le
    have sub : (T.erase v).biUnion L ⊆ T.biUnion L := by
      intro s hmem
      obtain ⟨u, hu', hsu⟩ := mem_biUnion.mp hmem
      exact mem_biUnion.mpr ⟨u, (mem_erase.mp hu').2, hsu⟩
    have := card_le_card sub
    exact ⟨eq_of_subset_of_card_le sub (by omega), by omega⟩
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < T.card by omega)
  exact ⟨T, hs, (erase_bound v hv).2, proper, fun w hw => (erase_bound w hw).1⟩

def H2 : Prop :=
  let fits := fun (N b : ℕ) =>
    ∃ (S : Finset (Fin N)) (L : Fin N → Finset (Fin N)),
      S.card = b ∧ (∀ x, L x ⊆ S) ∧
      (∀ B X : Finset (Fin N), Disjoint X S → (∀ x ∈ X, L x ⊆ B) →
        2 * X.card ≤ B.card * (B.card + 1)) ∧
      let C := {T : Finset (Fin N) // Disjoint T S ∧
        (T.biUnion L).card + 1 = T.card ∧
        (∀ A ⊂ T, A.card ≤ (A.biUnion L).card) ∧
        ∀ v ∈ T, (T.erase v).biUnion L = T.biUnion L}
      ∃ f g : C → Fin N,
        (∀ t, f t ∈ t.val ∧ g t ∈ t.val ∧ f t ≠ g t ∧ Disjoint (L (f t)) (L (g t))) ∧
        let used := fun x y => ∃ t, (f t = x ∧ g t = y) ∨ (f t = y ∧ g t = x)
        ∀ x y z, ¬ (used x y ∧ used y z ∧ used x z)
  ∀ m : ℕ, 2 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ n : ℕ, k ≤ n →
    fits (n + k / m) k → fits n (k - 1)

/-- A maximum independent set gives the labels. A conflict-free deficient
family could replace its labels and strictly increase the independent set. -/
theorem encode {N b : ℕ} (G : SimpleGraph (Fin N))
    (tf : ∀ x y z, ¬ (G.Adj x y ∧ G.Adj y z ∧ G.Adj x z))
    (S : Finset (Fin N)) (hs : S.card = b)
    (hi : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (upper : ∀ A : Finset (Fin N), (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) → A.card ≤ b) :
    ∃ (S : Finset (Fin N)) (L : Fin N → Finset (Fin N)) (G : SimpleGraph (Fin N)),
      S.card = b ∧ (∀ x, L x ⊆ S) ∧
      (∀ x y z, ¬ (G.Adj x y ∧ G.Adj y z ∧ G.Adj x z)) ∧
      (∀ x y, G.Adj x y → Disjoint (L x) (L y)) ∧
      ∀ T : Finset (Fin N), Disjoint T S →
        (T.biUnion L).card + 1 = T.card →
        (∀ A ⊂ T, A.card ≤ (A.biUnion L).card) →
        (∀ v ∈ T, (T.erase v).biUnion L = T.biUnion L) →
        ∃ x ∈ T, ∃ y ∈ T, G.Adj x y := by
  let L := fun x => S.filter (G.Adj x)
  refine ⟨S, L, G, hs, fun _ => filter_subset _ _, tf, ?_, ?_⟩
  · intro x y hxy
    exact disjoint_left.mpr fun z hx hy =>
      tf x y z ⟨hxy, (mem_filter.mp hy).2, (mem_filter.mp hx).2⟩
  intro T dis hcard _ _
  by_contra! hind
  let D := T.biUnion L
  have sub : D ⊆ S := by
    intro s h
    obtain ⟨x, _, hx⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hx).1
  have cross (x) (hx : x ∈ T) (y) (hy : y ∈ S \ D) : ¬ G.Adj x y := by
    obtain ⟨hyS, hn⟩ := mem_sdiff.mp hy
    exact fun h => hn (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hyS, h⟩⟩)
  have le : (T ∪ (S \ D)).card ≤ b := by
    apply upper
    intro x hx y hy
    rcases mem_union.mp hx with h | h <;> rcases mem_union.mp hy with g | g
    · exact hind x h y g
    · exact cross x h y g
    · exact fun e => cross y g x h e.symm
    · exact hi x (mem_sdiff.mp h).1 y (mem_sdiff.mp g).1
  rw [card_union_of_disjoint (Disjoint.mono_right sdiff_subset dis)] at le
  have sum := card_sdiff_add_card_eq_card sub
  change D.card + 1 = T.card at hcard
  omega

/-- Rebuild a triangle-free graph. Intersecting lists cannot conflict.
For any independent set, the outside part must satisfy Hall's inequality
by H1 and all its labels are unavailable to the inside part. -/
theorem decode (small : H1) {N b : ℕ}
    (data : ∃ (S : Finset (Fin N)) (L : Fin N → Finset (Fin N)) (G : SimpleGraph (Fin N)),
      S.card = b ∧ (∀ x, L x ⊆ S) ∧
      (∀ x y z, ¬ (G.Adj x y ∧ G.Adj y z ∧ G.Adj x z)) ∧
      (∀ x y, G.Adj x y → Disjoint (L x) (L y)) ∧
      ∀ T : Finset (Fin N), Disjoint T S →
        (T.biUnion L).card + 1 = T.card →
        (∀ A ⊂ T, A.card ≤ (A.biUnion L).card) →
        (∀ v ∈ T, (T.erase v).biUnion L = T.biUnion L) →
        ∃ x ∈ T, ∃ y ∈ T, G.Adj x y) :
    ∃ H : SimpleGraph (Fin N), (∀ x y z, ¬ (H.Adj x y ∧ H.Adj y z ∧ H.Adj x z)) ∧
      (∃ S : Finset (Fin N), S.card = b ∧ ∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y) ∧
      ∀ A : Finset (Fin N), (∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y) → A.card ≤ b := by
  obtain ⟨S, L, G, hs, sub, tf, sep, test⟩ := data
  let H : SimpleGraph (Fin N) := {
    Adj := fun x y => (x ∉ S ∧ y ∉ S ∧ G.Adj x y) ∨
        (x ∉ S ∧ y ∈ S ∧ y ∈ L x) ∨ (y ∉ S ∧ x ∈ S ∧ x ∈ L y)
    symm := ⟨by
      rintro x y (⟨hx, hy, e⟩ | h | h)
      · exact Or.inl ⟨hy, hx, e.symm⟩
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)⟩
    loopless := ⟨by
      rintro x (⟨_, _, h⟩ | ⟨a, b', _⟩ | ⟨a, b', _⟩)
      · exact G.loopless.irrefl x h
      · exact a b'
      · exact a b'⟩ }
  refine ⟨H, ?_, ⟨S, hs, ?_⟩, ?_⟩
  · intro x y z
    have no (u v w) (e : G.Adj u v) (a : w ∈ L u) (c : w ∈ L v) : False :=
      disjoint_left.mp (sep u v e) a c
    have ht := tf x y z
    simp only [H]
    grind
  · intro x hx y hy
    simp [H, hx, hy]
  intro A hA
  let U := A \ S
  have hall : U.card ≤ (U.biUnion L).card := by
    by_contra! hd
    obtain ⟨T, hT, eq, pr, er⟩ := small L U hd
    have dis : Disjoint T S :=
      disjoint_left.mpr fun _ h => (mem_sdiff.mp (hT h)).2
    obtain ⟨x, hx, y, hy, e⟩ := test T dis eq pr er
    obtain ⟨ax, sx⟩ := mem_sdiff.mp (hT hx)
    obtain ⟨ay, sy⟩ := mem_sdiff.mp (hT hy)
    exact hA x ax y ay (Or.inl ⟨sx, sy, e⟩)
  have sub' : U.biUnion L ⊆ S \ (A ∩ S) := by
    intro s h
    obtain ⟨x, hx, hxs⟩ := mem_biUnion.mp h
    obtain ⟨ax, sx⟩ := mem_sdiff.mp hx
    have ss := sub x hxs
    exact mem_sdiff.mpr ⟨ss, fun ha =>
      hA x ax s (mem_inter.mp ha).1 (Or.inr (Or.inl ⟨sx, ss, hxs⟩))⟩
  have le : (A \ S).card ≤ (S \ (A ∩ S)).card := hall.trans (card_le_card sub')
  have sum := card_sdiff_add_card_eq_card (inter_subset_right (s₁ := A) (s₂ := S))
  have := card_sdiff_add_card_inter A S
  omega

/-- Local capacity. For any set of labels B, count *all* outside vertices
whose lists lie in B, whether or not they conflict. Peeling one label s
costs at most |B| vertices because vertices using s cannot conflict. -/
theorem capacity (small : H1) {N : ℕ} (S : Finset (Fin N)) (L : Fin N → Finset (Fin N))
    (witness : ∀ T : Finset (Fin N), Disjoint T S →
        (T.biUnion L).card + 1 = T.card →
        (∀ A ⊂ T, A.card ≤ (A.biUnion L).card) →
        (∀ v ∈ T, (T.erase v).biUnion L = T.biUnion L) →
        ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ Disjoint (L x) (L y))
    (B X : Finset (Fin N)) (out : Disjoint X S) (lists : ∀ x ∈ X, L x ⊆ B) :
    2 * X.card ≤ B.card * (B.card + 1) := by
  have cap (D Y : Finset (Fin N)) (hy : Disjoint Y S) (ly : ∀ y ∈ Y, L y ⊆ D)
      (inter : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ¬ Disjoint (L x) (L y)) : Y.card ≤ D.card := by
    have sub : Y.biUnion L ⊆ D := by
      intro a ha
      obtain ⟨x, hx, he⟩ := mem_biUnion.mp ha
      exact ly x hx he
    by_contra! h
    obtain ⟨T, ht, he, hp, her⟩ := small L Y ((card_le_card sub).trans_lt h)
    obtain ⟨x, hx, y, hy', ne, hd⟩ := witness T (hy.mono_left ht) he hp her
    exact inter x (ht hx) y (ht hy') ne hd
  induction B using Finset.induction_on generalizing X with
  | empty =>
    by_cases h : X.Nonempty
    · obtain ⟨x, hx⟩ := h
      have le := cap ∅ {x} (out.mono_left (singleton_subset_iff.mpr hx))
        (fun y hy => lists y ((singleton_subset_iff.mpr hx) hy)) (by simp)
      simp at le
    · simp [not_nonempty_iff_eq_empty.mp h]
  | @insert a B ha ih =>
    let Y := X.filter fun x => a ∈ L x
    have sub : Y ⊆ X := filter_subset _ _
    have top := cap (insert a B) Y (out.mono_left sub) (fun y hy => lists y (sub hy))
      (fun _ hx _ hy _ hd => disjoint_left.mp hd (mem_filter.mp hx).2 (mem_filter.mp hy).2)
    have low := ih (X \ Y) (out.mono_left sdiff_subset) (by
      intro x hx s h
      obtain ⟨hx', hn⟩ := mem_sdiff.mp hx
      rcases mem_insert.mp (lists x hx' h) with rfl | hs
      · exact False.elim (hn (mem_filter.mpr ⟨hx', h⟩))
      · exact hs)
    have split := card_sdiff_add_card_eq_card sub
    rw [card_insert_of_notMem ha] at top ⊢
    nlinarith

/-- The only decisions needed beyond the lists are *one pair per obstruction*.
The pairs can be reused but may never form the three sides of a triangle. -/
theorem pair_test (small : H1) (N b : ℕ) :
    (∃ (S : Finset (Fin N)) (L : Fin N → Finset (Fin N)),
      S.card = b ∧ (∀ x, L x ⊆ S) ∧
      (∀ B X : Finset (Fin N), Disjoint X S → (∀ x ∈ X, L x ⊆ B) →
        2 * X.card ≤ B.card * (B.card + 1)) ∧
      let C := {T : Finset (Fin N) // Disjoint T S ∧
        (T.biUnion L).card + 1 = T.card ∧
        (∀ A ⊂ T, A.card ≤ (A.biUnion L).card) ∧
        ∀ v ∈ T, (T.erase v).biUnion L = T.biUnion L}
      ∃ f g : C → Fin N,
        (∀ t, f t ∈ t.val ∧ g t ∈ t.val ∧ f t ≠ g t ∧ Disjoint (L (f t)) (L (g t))) ∧
        let used := fun x y => ∃ t, (f t = x ∧ g t = y) ∨ (f t = y ∧ g t = x)
        ∀ x y z, ¬ (used x y ∧ used y z ∧ used x z)) ↔
    ∃ H : SimpleGraph (Fin N), (∀ x y z, ¬ (H.Adj x y ∧ H.Adj y z ∧ H.Adj x z)) ∧
      (∃ S : Finset (Fin N), S.card = b ∧ ∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y) ∧
      ∀ A : Finset (Fin N), (∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y) → A.card ≤ b := by
  constructor
  · rintro ⟨S, L, hs, sub, _, f, g, ok, tf⟩
    let G : SimpleGraph (Fin N) := {
      Adj := fun x y => ∃ t, (f t = x ∧ g t = y) ∨ (f t = y ∧ g t = x)
      symm := ⟨by
        rintro x y ⟨t, h⟩
        exact ⟨t, h.symm⟩⟩
      loopless := ⟨by
        rintro x ⟨t, h | h⟩ <;> exact (ok t).2.2.1 (h.1.trans h.2.symm)⟩ }
    apply decode small
    refine ⟨S, L, G, hs, sub, tf, ?_, ?_⟩
    · rintro x y ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact (ok t).2.2.2
      · exact (ok t).2.2.2.symm
    intro T dis eq pr er
    let t := (⟨T, dis, eq, pr, er⟩ : {U : Finset (Fin N) // Disjoint U S ∧
      (U.biUnion L).card + 1 = U.card ∧
      (∀ A ⊂ U, A.card ≤ (A.biUnion L).card) ∧
      ∀ v ∈ U, (U.erase v).biUnion L = U.biUnion L})
    exact ⟨f t, (ok t).1, g t, (ok t).2.1, t, Or.inl ⟨rfl, rfl⟩⟩
  · rintro ⟨H, tf, ⟨I, sz, ind⟩, bound⟩
    obtain ⟨S, L, G, hs, sub, ht, sep, hit⟩ := encode H tf I sz ind bound
    refine ⟨S, L, hs, sub, capacity small S L ?_, ?_⟩
    · intro T dis eq pr er
      obtain ⟨x, hx, y, hy, e⟩ := hit T dis eq pr er
      exact ⟨x, hx, y, hy, e.ne, sep _ _ e⟩
    intro C
    have pick : ∀ t : C, ∃ x, ∃ y, x ∈ t.val ∧ y ∈ t.val ∧ G.Adj x y := by
      rintro ⟨T, dis, eq, pr, er⟩
      obtain ⟨x, hx, y, hy, e⟩ := hit T dis eq pr er
      exact ⟨x, y, hx, hy, e⟩
    choose f g h using pick
    refine ⟨f, g, fun t => ⟨(h t).1, (h t).2.1, (h t).2.2.ne, sep _ _ (h t).2.2⟩, ?_⟩
    intro used x y z htri
    have adj (u v) (e : used u v) : G.Adj u v := by
      obtain ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := e
      · exact (h t).2.2
      · exact (h t).2.2.symm
    exact ht x y z ⟨adj _ _ htri.1, adj _ _ htri.2.1, adj _ _ htri.2.2⟩

theorem main : H1 → H2 → OMA.R_Erdos544_erdos_544_parts_ii_R1_H2_R1.H2 := by
  intro small shorten m hm
  obtain ⟨K, hK⟩ := shorten m hm
  refine ⟨max K 1, ?_⟩
  intro k hk n ram H tf _
  have e := Fin.castLEEmb (Nat.le_add_right n (k / m))
  obtain ⟨S, hs, hi⟩ := ram (H.comap e) (fun x y z => tf (e x) (e y) (e z))
  have kn : k ≤ n := by simpa [hs] using card_le_univ S
  have ind : ∀ x ∈ S.map e, ∀ y ∈ S.map e, ¬ H.Adj x y := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hi a ha b hb
  by_contra h
  have bound : ∀ A : Finset (Fin (n + k / m)),
      (∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y) → A.card ≤ k := by
    intro A hA
    by_contra! lt
    obtain ⟨B, sub, sz⟩ := exists_subset_card_eq (show k + 1 ≤ A.card from lt)
    exact h ⟨B, sz, fun x hx y hy => hA x (sub hx) y (sub hy)⟩
  have big := (pair_test small _ k).mpr
    ⟨H, tf, ⟨S.map e, by rw [card_map, hs], ind⟩, bound⟩
  obtain ⟨G, gt, _, ub⟩ := (pair_test small n (k - 1)).mp
    (hK k (by omega) n kn big)
  obtain ⟨A, sz, ia⟩ := ram G gt
  have := ub A ia
  omega

end OMA.R_Erdos544_erdos_544_parts_ii_R1_H2_R1_H2_R2
