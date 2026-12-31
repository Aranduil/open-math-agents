import OMAStatements.S_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs

/-!
# Reduction to sparse cuts or bounded order with dense cuts

The first hypothesis allows one exceptional vertex outside the two shores.
The second concerns tournaments with at most 36k vertices in which every
vertex has a direction of degree less than 9k and all specified cuts are dense.
Both regimes have proposed asymptotic treatments. This file proves only the
reduction. Its main construction removes a vertex and reverses a matching
of arcs to pay for every tight degree simultaneously.
-/

namespace OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R3
open OMA.S_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs Finset Relation

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V) (k : ℕ), 2 ≤ k →
    IsTournament G → IsKArcStrong G k →
    (∃ (A B : Finset V) (E : Finset (V × V)), Disjoint A B ∧ k ≤ A.card ∧ k ≤ B.card ∧
      Fintype.card V ≤ A.card + B.card + 1 ∧
      E.card ≤ max (6*k) (k^2 / 100000000000000000) ∧
      ∀ x ∈ A, ∀ y ∈ B, G.Adj x y → (x,y) ∈ E) →
    ∃ col : V → V → Fin k, ∀ i : Fin k,
      IsStrong ({ Adj := fun u v => G.Adj u v ∧ col u v = i } : Digraph V)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ), 2 ≤ k →
    IsTournament G → IsKArcStrong G k →
    Fintype.card V ≤ 36*k →
    (∀ v, (univ.filter (G.Adj v)).card < 9*k ∨
      (univ.filter (fun x => G.Adj x v)).card < 9*k) →
    (¬ (∃ (A B : Finset V) (E : Finset (V × V)), Disjoint A B ∧ k ≤ A.card ∧ k ≤ B.card ∧
      Fintype.card V ≤ A.card + B.card + 1 ∧
      E.card ≤ max (6*k) (k^2 / 100000000000000000) ∧
      ∀ x ∈ A, ∀ y ∈ B, G.Adj x y → (x,y) ∈ E)) →
    ∃ col : V → V → Fin k, ∀ i : Fin k,
      IsStrong ({ Adj := fun u v => G.Adj u v ∧ col u v = i } : Digraph V)

variable {V : Type} [Fintype V] {G : Digraph V} {k : ℕ}

private theorem few [DecidableRel G.Adj] (ht : IsTournament G) (d : ℕ) :
    (univ.filter fun x => (univ.filter (G.Adj x)).card ≤ d).card ≤ 2*d+1 := by
  classical
  let s := univ.filter fun x => (univ.filter (G.Adj x)).card ≤ d
  let w (x y : V) : ℕ := if G.Adj x y then 1 else 0
  have summand (x y) : w x y + w y x + (if x = y then 1 else 0) = 1 := by
    by_cases h : x = y
    · subst y; simp [w,ht.1]
    by_cases e : G.Adj y x <;> simp [w,ht.2 x y h,h,e]
  have sum : (∑ x ∈ s, ∑ y ∈ s, (w x y + w y x + (if x = y then 1 else 0))) =
      s.card ^ 2 := by simp [summand, pow_two]
  simp only [Finset.sum_add_distrib] at sum
  have flip : (∑ x ∈ s, ∑ y ∈ s, w y x) = ∑ x ∈ s, ∑ y ∈ s, w x y :=
    Finset.sum_comm
  have diag : (∑ x ∈ s, ∑ y ∈ s, (if x = y then 1 else 0 : ℕ)) = s.card := by
    simp [Finset.sum_ite_eq]
  rw [flip,diag,← two_mul] at sum
  have cost : (∑ x ∈ s, ∑ y ∈ s, w x y) ≤ s.card*d := by
    have h : ∀ x ∈ s, (∑ y ∈ s, w x y) ≤ d := by
      intro x hx
      simp only [w,sum_boole]
      exact (card_le_card (filter_subset_filter _ (subset_univ s))).trans (mem_filter.mp hx).2
    simpa using sum_le_sum h
  change s.card ≤ _
  by_contra! bad
  nlinarith

omit [Fintype V] in
private theorem dual (ht : IsTournament G) :
    IsTournament (⟨fun x y => G.Adj y x⟩ : Digraph V) :=
  ⟨ht.1, fun x y h => ht.2 y x h.symm⟩

private theorem base [DecidableRel G.Adj] (hs : IsKArcStrong G k) {x v : V} (ne : x ≠ v) :
    k ≤ (univ.filter (G.Adj x)).card ∧ k ≤ (univ.filter (fun z => G.Adj z x)).card := by
  classical
  constructor
  · by_contra! bad
    let F := (univ.filter (G.Adj x)).image fun z => (x,z)
    obtain e|⟨z,h,_⟩ := (hs F (lt_of_le_of_lt card_image_le bad) x v).cases_head
    · exact ne e
    exact h.2 (mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,h.1⟩,rfl⟩)
  · by_contra! bad
    let F := (univ.filter (fun z => G.Adj z x)).image fun z => (z,x)
    obtain e|⟨z,_,h⟩ := (hs F (lt_of_le_of_lt card_image_le bad) v x).cases_tail
    · exact ne e
    exact h.2 (mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,h.1⟩,rfl⟩)


omit [Fintype V] in
private theorem pairs [DecidableEq V] (X : Finset V) (choices : V → Finset V)
    (big : ∀ x ∈ X, X.card ≤ (choices x).card) :
    ∃ D : Finset (V × V), Set.InjOn Prod.fst (D : Set (V × V)) ∧ Set.InjOn Prod.snd (D : Set (V × V)) ∧
      D.image Prod.fst = X ∧ (∀ p ∈ D, p.2 ∈ choices p.1) := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp,by simp,by simp⟩
  | @insert a X ha ih =>
    rw [card_insert_of_notMem ha] at big
    obtain ⟨D,f,s,e,legal⟩ := ih fun x m =>
      (Nat.le_succ _).trans (big x (mem_insert_of_mem m))
    have count := card_image_iff.mpr f
    rw [e] at count
    have size := big a (mem_insert_self _ _)
    obtain ⟨b,mb,unused⟩ := not_subset.mp (show ¬ choices a ⊆ D.image Prod.snd from by
      intro h
      have := (card_le_card h).trans card_image_le
      omega)
    have fresh {p : V × V} (h : p ∈ D) : p.1 ≠ a ∧ p.2 ≠ b :=
      ⟨fun q => ha (by rw [← e]; exact mem_image.mpr ⟨p,h,q⟩),fun q => unused (mem_image.mpr ⟨p,h,q⟩)⟩
    refine ⟨insert (a,b) D,?_,?_,by simp [e],?_⟩
    · intro p hp q hq eq
      rcases mem_insert.mp hp with rfl|h <;> rcases mem_insert.mp hq with rfl|t
      · rfl
      · exact ((fresh t).1 eq.symm).elim
      · exact ((fresh h).1 eq).elim
      · exact f h t eq
    · intro p hp q hq eq
      rcases mem_insert.mp hp with rfl|h <;> rcases mem_insert.mp hq with rfl|t
      · rfl
      · exact ((fresh t).2 eq.symm).elim
      · exact ((fresh h).2 eq).elim
      · exact s h t eq
    · intro p h
      rcases mem_insert.mp h with rfl|h
      · exact mb
      exact legal _ h

private theorem chooseSide [DecidableRel G.Adj] [DecidableEq V]
    (ht : IsTournament G) (hk : 2 ≤ k) {v : V}
    (dv : 9*k ≤ (univ.filter (G.Adj v)).card) :
    let L := univ.filter fun x => (univ.filter (G.Adj x)).card ≤ k
    let U := univ.filter fun x => (univ.filter fun y => G.Adj y x).card ≤ k
    ∃ D : Finset (V × V), Set.InjOn Prod.fst (D : Set (V × V)) ∧ Set.InjOn Prod.snd (D : Set (V × V)) ∧
      D.image Prod.fst = L.filter (fun x => G.Adj x v) ∧ D.card ≤ 2*k+1 ∧
      ∀ p ∈ D, G.Adj p.1 v ∧ G.Adj v p.2 ∧ G.Adj p.2 p.1 ∧
        p.1 ∈ L ∧ p.2 ∉ L ∧ p.2 ∉ U := by
  classical
  intro L U
  have l : L.card ≤ 2*k+1 := few ht k
  have u : U.card ≤ 2*k+1 := few (dual ht) k
  let X := L.filter (fun x => G.Adj x v)
  have x : X.card ≤ 2*k+1 := (card_filter_le _ _).trans l
  let B := univ.filter (G.Adj v)
  let C := fun a => B \ ((L ∪ U) ∪ univ.filter (G.Adj a))
  have many : ∀ a ∈ X, X.card ≤ (C a).card := by
    intro a ma
    have low : (univ.filter (G.Adj a)).card ≤ k := (mem_filter.mp (mem_filter.mp ma).1).2
    have sup : B ⊆ C a ∪ ((L ∪ U) ∪ univ.filter (G.Adj a)) := by
      intro z m
      by_cases t : z ∈ (L ∪ U) ∪ univ.filter (G.Adj a)
      · exact mem_union_right _ t
      exact mem_union_left _ (mem_sdiff.mpr ⟨m,t⟩)
    have w := (card_le_card sup).trans (card_union_le _ _)
    have := card_union_le L U
    have := card_union_le (L ∪ U) (univ.filter (G.Adj a))
    change 9*k ≤ B.card at dv
    omega
  obtain ⟨D,f,s,e,z⟩ := pairs X C many
  refine ⟨D,f,s,e,?_,?_⟩
  · rwa [← card_image_iff.mpr f,e]
  intro p h
  have m : p.1 ∈ X := e ▸ (mem_image.mpr ⟨p,h,rfl⟩ : p.1 ∈ D.image Prod.fst)
  obtain ⟨a,av⟩ := mem_filter.mp m
  obtain ⟨b,out⟩ := mem_sdiff.mp (z p h)
  have la : p.2 ∉ L := fun q => out (mem_union_left _ (mem_union_left _ q))
  refine ⟨av,(mem_filter.mp b).2,?_,a,la,fun q => out (mem_union_left _ (mem_union_right _ q))⟩
  exact (ht.2 _ _ (show p.2 ≠ p.1 from fun eq => la (eq.symm ▸ a))).mpr
    (fun q => out (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,q⟩)))


private theorem chooseBoth [DecidableRel G.Adj] [DecidableEq V]
    (ht : IsTournament G) (hk : 2 ≤ k) {v : V}
    (dv : 9*k ≤ (univ.filter (G.Adj v)).card)
    (iv : 9*k ≤ (univ.filter (fun x => G.Adj x v)).card) :
    let L := univ.filter fun x => (univ.filter (G.Adj x)).card ≤ k
    let U := univ.filter fun x => (univ.filter fun y => G.Adj y x).card ≤ k
    ∃ D : Finset (V × V), Set.InjOn Prod.fst (D : Set (V × V)) ∧
      Set.InjOn Prod.snd (D : Set (V × V)) ∧ D.card ≤ 5*k ∧
      (∀ p ∈ D, G.Adj p.1 v ∧ G.Adj v p.2 ∧ G.Adj p.2 p.1) ∧
      (∀ p ∈ D, p.1 ∉ U ∧ p.2 ∉ L) ∧
      (L.filter fun x => G.Adj x v) ⊆ D.image Prod.fst ∧
      (U.filter (G.Adj v)) ⊆ D.image Prod.snd := by
  classical
  intro L U
  have sep (x : V) (l : x ∈ L) (u : x ∈ U) : False := by
    let Y := univ.filter (G.Adj x)
    let Z := univ.filter (fun y => G.Adj y x)
    have sub : univ.filter (G.Adj v) ⊆ insert x (Y ∪ Z) := by
      intro y _
      by_cases h : y = x
      · exact mem_insert.mpr (.inl h)
      apply mem_insert_of_mem
      by_cases e : G.Adj x y
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,(ht.2 y x h).mpr e⟩)
    have : Y.card ≤ k := (mem_filter.mp l).2
    have : Z.card ≤ k := (mem_filter.mp u).2
    have := (card_le_card sub).trans (card_insert_le _ _)
    have := card_union_le Y Z
    omega
  obtain ⟨M,mf,ms,me,mc,mp⟩ := chooseSide ht hk dv
  obtain ⟨N,nf,ns,ne,nc,np⟩ := chooseSide (dual ht) hk iv
  let D := M ∪ N.image Prod.swap
  have split (p : V × V) (h : p ∈ D) : p ∈ M ∨ p.swap ∈ N := by
    rcases mem_union.mp h with m|q
    · exact .inl m
    obtain ⟨z,w,rfl⟩ := mem_image.mp q
    exact .inr w
  have left (p : V × V) (h : p ∈ M) : p.1 ∈ L ∧ p.2 ∉ U :=
    ⟨(mp p h).2.2.2.1,(mp p h).2.2.2.2.2⟩
  have right (p : V × V) (h : p.swap ∈ N) : p.1 ∉ L ∧ p.2 ∈ U :=
    ⟨(np p.swap h).2.2.2.2.2,(np p.swap h).2.2.2.1⟩
  refine ⟨D,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp q hq eq
    rcases split _ hp with m|m <;> rcases split _ hq with n|n
    · exact mf m n eq
    · exact ((right q n).1 (eq ▸ (left p m).1)).elim
    · exact ((right p m).1 (eq.symm ▸ (left q n).1)).elim
    exact Prod.swap_injective (ns m n eq)
  · intro p hp q hq eq
    rcases split _ hp with m|m <;> rcases split _ hq with n|n
    · exact ms m n eq
    · exact ((left p m).2 (eq.symm ▸ (right q n).2)).elim
    · exact ((left q n).2 (eq ▸ (right p m).2)).elim
    exact Prod.swap_injective (nf m n eq)
  · have := card_union_le M (N.image Prod.swap)
    have sz : (N.image Prod.swap).card ≤ N.card := card_image_le
    unfold D
    omega
  · intro p h
    rcases split p h with m|n
    · exact ⟨(mp p m).1,(mp p m).2.1,(mp p m).2.2.1⟩
    exact ⟨(np _ n).2.1,(np _ n).1,(np _ n).2.2.1⟩
  · intro p h
    rcases split p h with m|n
    · exact ⟨sep _ (left p m).1,(mp p m).2.2.2.2.1⟩
    exact ⟨(np _ n).2.2.2.2.1,fun t => sep _ t (right p n).2⟩
  · intro x hx
    obtain ⟨p,m,e⟩ := mem_image.mp (show x ∈ M.image Prod.fst by rw [me]; exact hx)
    exact mem_image.mpr ⟨p,mem_union_left _ m,e⟩
  · intro x hx
    obtain ⟨p,m,e⟩ := mem_image.mp (show x ∈ N.image Prod.fst by rw [ne]; exact hx)
    exact mem_image.mpr ⟨p.swap,mem_union_right _ (mem_image.mpr ⟨p,m,rfl⟩),e⟩


private theorem survives [DecidableRel G.Adj] [DecidableEq V] {v : V}
    (ht : IsTournament G)
    (base' : ∀ x, x ≠ v → k ≤ (univ.filter (G.Adj x)).card)
    {D : Finset (V × V)} (inj : Set.InjOn Prod.snd (D : Set (V × V)))
    (tri : ∀ p ∈ D, G.Adj p.1 v ∧ G.Adj v p.2 ∧ G.Adj p.2 p.1)
    (spare : ∀ p ∈ D, p.2 ∉ (univ.filter fun z => (univ.filter (G.Adj z)).card ≤ k))
    (hit : ((univ.filter fun z => (univ.filter (G.Adj z)).card ≤ k).filter
        (fun z => G.Adj z v)) ⊆ D.image Prod.fst)
    (H : Digraph V) [DecidableRel H.Adj]
    (rule : ∀ x y, H.Adj x y ↔ (x,y) ∈ D ∨ (G.Adj x y ∧ (y,x) ∉ D))
    (a : V) (ne : a ≠ v) :
    k ≤ ((univ.filter fun z => z ≠ v).filter (H.Adj a)).card := by
  classical
  let S := univ.filter (G.Adj a)
  let T := (univ.filter fun z => z ≠ v).filter (H.Adj a)
  change k ≤ T.card
  have base : k ≤ S.card := base' a ne
  have keep : ∀ y ∈ S, y ≠ v → (y,a) ∉ D → y ∈ T :=
    fun y m nv out => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,nv⟩,(rule _ _).mpr (.inr ⟨(mem_filter.mp m).2,out⟩)⟩
  by_cases endpt : a ∈ D.image Prod.snd
  · obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp endpt
    have sub : S ⊆ insert x T := by
      intro b mb
      by_cases eq : b = x
      · exact mem_insert.mpr (.inl eq)
      have nv : b ≠ v := by
        intro e
        subst b
        exact (ht.2 v y ne.symm).mp (tri _ m).2.1 (mem_filter.mp mb).2
      exact mem_insert_of_mem (keep b mb nv fun h =>
        eq (congrArg Prod.fst (inj h m rfl)))
    have hi : k < S.card := lt_of_not_ge fun h => spare _ m (mem_filter.mpr ⟨mem_univ _,h⟩)
    have := (card_le_card sub).trans (card_insert_le _ _)
    omega
  have keep' : ∀ b ∈ S, b ≠ v → b ∈ T := fun b mb nv =>
    keep b mb nv (fun h => endpt (mem_image.mpr ⟨_,h,rfl⟩))
  by_cases adj : G.Adj a v
  case neg =>
    exact base.trans (card_le_card fun b mb => keep' b mb fun h => adj (h ▸ (mem_filter.mp mb).2))
  have sub : S ⊆ insert v T := by
    intro b mb
    by_cases eq : b = v
    · exact mem_insert.mpr (.inl eq)
    exact mem_insert_of_mem (keep' b mb eq)
  have up := card_insert_le v T
  by_cases la : a ∈ (univ.filter fun z => (univ.filter (G.Adj z)).card ≤ k)
  · obtain ⟨⟨x,y⟩,m,eq⟩ := mem_image.mp (hit (mem_filter.mpr ⟨la,adj⟩))
    change x = a at eq
    subst x
    have e : G.Adj y a := (tri _ m).2.2
    have ny : y ≠ v := fun h => ht.1 v (h ▸ (tri _ m).2.1)
    have ya : y ≠ a := fun h => ht.1 a (h ▸ e)
    have gain : y ∈ T := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ny⟩,(rule _ _).mpr (.inl m)⟩
    have out : y ∉ S := fun h => (ht.2 _ _ ya).mp e (mem_filter.mp h).2
    have := card_lt_card (show S ⊂ insert v T from ⟨sub,fun b => out (b (mem_insert_of_mem gain))⟩)
    omega
  have hi : k < S.card := lt_of_not_ge fun h => la (mem_filter.mpr ⟨mem_univ _,h⟩)
  have := card_le_card sub
  omega



omit [Fintype V] in
private theorem shore [DecidableEq V] (H : Digraph V) [DecidableRel H.Adj]
    (ht : IsTournament H) (W A : Finset V) (sub : A ⊆ W) (pos : A.Nonempty)
    (deg : ∀ x ∈ W, k ≤ (W.filter (H.Adj x)).card)
    (E : Finset (V × V)) (few : E.card < k)
    (bounds : ∀ x ∈ A, ∀ y ∈ W, y ∉ A → H.Adj x y → (x,y) ∈ E) :
    k ≤ A.card := by
  classical
  by_contra! bad
  have each : ∀ x ∈ A, k+1-A.card ≤ (E.filter fun p => p.1=x).card := by
    intro x hx
    let Y := (E.filter fun p => p.1=x).image Prod.snd
    have sup : W.filter (H.Adj x) ⊆ A.erase x ∪ Y := by
      intro y hy
      obtain ⟨m,a⟩ := mem_filter.mp hy
      by_cases h : y ∈ A
      · exact mem_union_left _ (mem_erase.mpr ⟨fun eq => ht.1 x (eq ▸ a),h⟩)
      exact mem_union_right _ (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨bounds x hx y m h a,rfl⟩,rfl⟩)
    have b : Y.card ≤ (E.filter fun p => p.1=x).card := card_image_le
    have := card_erase_add_one hx
    have := (deg x (sub hx)).trans ((card_le_card sup).trans (card_union_le _ _))
    omega
  have high : (∑ x ∈ A, (E.filter fun p => p.1=x).card) ≤ E.card := by
    calc
      _ = ∑ x ∈ A, ∑ p ∈ E, (if p.1=x then 1 else 0 : ℕ) := by simp
      _ = ∑ p ∈ E, ∑ x ∈ A, (if p.1=x then 1 else 0 : ℕ) := sum_comm
      _ ≤ ∑ _p ∈ E, (1 : ℕ) := sum_le_sum fun p _ => by
        rw [sum_ite_eq]
        split <;> simp
      _ = E.card := by simp
  have cost : A.card*(k+1-A.card) ≤ E.card := by simpa using (sum_le_sum each).trans high
  have lo := card_pos.mpr pos
  have prod := Nat.mul_le_mul_right (k-A.card) lo
  have ar : k+1-A.card = k-A.card+1 := by omega
  rw [ar,Nat.mul_add,Nat.mul_one] at cost
  omega


private theorem inherit [DecidableEq V] {v : V} (H : Digraph V) [DecidableRel H.Adj]
    (ht : IsTournament H)
    (out : ∀ x, x ≠ v → k ≤ ((univ.filter fun z => z ≠ v).filter (H.Adj x)).card)
    (inc : ∀ x, x ≠ v → k ≤ ((univ.filter fun z => z ≠ v).filter (fun y => H.Adj y x)).card)
    (D : Finset (V × V)) (small : D.card ≤ 5*k)
    (keep : ∀ x y, G.Adj x y → H.Adj x y ∨ (y,x) ∈ D)
    (dense : ¬ (∃ (A B : Finset V) (E : Finset (V × V)), Disjoint A B ∧ k ≤ A.card ∧ k ≤ B.card ∧
      Fintype.card V ≤ A.card + B.card + 1 ∧
      E.card ≤ max (6*k) (k^2 / 100000000000000000) ∧
      ∀ x ∈ A, ∀ y ∈ B, G.Adj x y → (x,y) ∈ E)) :
    IsKArcStrong (⟨fun x y : {z : V // z ≠ v} => H.Adj x.val y.val⟩ :
      Digraph {z : V // z ≠ v}) k := by
  classical
  intro F few s t
  by_contra bad
  let T := {z : V // z ≠ v}
  let J : Digraph T := ⟨fun x y => H.Adj x.val y.val⟩
  let R := (deleteArcs J F).Adj
  let W := univ.filter fun z => z ≠ v
  let A := W.filter fun x => ∃ u : T, u.val=x ∧ ReflTransGen R s u
  let B := W \ A
  let E := F.image fun p => (p.1.val,p.2.val)
  have asub : A ⊆ W := filter_subset _ _
  have bsub : B ⊆ W := sdiff_subset
  have pa : A.Nonempty := ⟨s.val,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,s.property⟩,s,rfl,.refl⟩⟩
  have pb : B.Nonempty := by
    refine ⟨t.val,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,t.property⟩,?_⟩⟩
    intro m
    obtain ⟨u,e,p⟩ := (mem_filter.mp m).2
    exact bad (Subtype.ext e ▸ p)
  have cut (x : V) (a : x ∈ A) (y : V) (b : y ∈ B) (e : H.Adj x y) : (x,y) ∈ E := by
    obtain ⟨u,rfl,path⟩ := (mem_filter.mp a).2
    let w : T := ⟨y,(mem_filter.mp (bsub b)).2⟩
    by_cases m : (u,w) ∈ F
    · exact mem_image.mpr ⟨(u,w),m,rfl⟩
    exact ((mem_sdiff.mp b).2 (mem_filter.mpr ⟨bsub b,w,rfl,path.tail ⟨e,m⟩⟩)).elim
  have hE : E.card < k := lt_of_le_of_lt card_image_le few
  have la := shore H ht W A asub pa (fun x m => out x (mem_filter.mp m).2) E hE
    (fun x a y m h => cut x a y (mem_sdiff.mpr ⟨m,h⟩))
  have lb := shore _ (dual ht) W B bsub pb (fun x m => inc x (mem_filter.mp m).2)
    (E.image Prod.swap) (lt_of_le_of_lt card_image_le hE) (by
      intro x b y m h e
      have a : y ∈ A := by_contra fun t => h (mem_sdiff.mpr ⟨m,t⟩)
      exact mem_image.mpr ⟨(y,x),cut y a x b e,rfl⟩)
  apply dense
  refine ⟨A,B,E ∪ D.image Prod.swap,disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a),
    la,lb,?_,?_,?_⟩
  · have w : W = univ.erase v := by ext; simp [W]
    have cw : W.card + 1 = Fintype.card V := by
      rw [w,card_erase_add_one (mem_univ v),card_univ]
    have b : B.card = W.card-A.card := card_sdiff_of_subset asub
    omega
  · apply le_trans (card_union_le _ _)
    have h : (D.image Prod.swap).card ≤ D.card := card_image_le
    exact le_trans (by omega : E.card + (D.image Prod.swap).card ≤ 6*k) (le_max_left _ _)
  intro x a y b e
  rcases keep x y e with z|z
  · exact mem_union_left _ (cut x a y b z)
  exact mem_union_right _ (mem_image.mpr ⟨(y,x),z,rfl⟩)


omit [Fintype V] in
private theorem attach [DecidableEq V] {S : Finset V} {D : Finset (V × V)}
    (hk : 2 ≤ k) (big : 9*k ≤ S.card)
    (size : D.card ≤ 5*k) (u : V × V → V) (inj : Set.InjOn u (D : Set (V × V)))
    (sub : ∀ p ∈ D, u p ∈ S) (f : V × V → Fin k) :
    ∃ g : V → Fin k, (∀ p ∈ D, g (u p) = f p) ∧ ∀ i, ∃ a ∈ S, g a = i := by
  classical
  let I := D.image u
  have st : I ⊆ S := by
    intro x m
    obtain ⟨q,h,rfl⟩ := mem_image.mp m
    exact sub q h
  let _ : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  have many : k ≤ (S \ I).card := by
    have h : I.card ≤ D.card := card_image_le
    rw [card_sdiff_of_subset st]
    omega
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card (S \ I : Finset V) by simpa using many)
  let b := a.trans (Function.Embedding.subtype _)
  let g : V → Fin k := fun z => if m : z ∈ D.image u then
    f (Classical.choose (mem_image.mp m)) else Function.invFun b z
  refine ⟨g,?_,?_⟩
  · intro q m
    have hit : u q ∈ D.image u := mem_image.mpr ⟨q,m,rfl⟩
    unfold g
    rw [dif_pos hit]
    obtain ⟨md,me⟩ := Classical.choose_spec (mem_image.mp hit)
    rw [inj md m me]
  intro i
  have mb : b i ∈ S \ I := (a i).property
  refine ⟨b i,(mem_sdiff.mp mb).1,?_⟩
  unfold g
  rw [dif_neg (mem_sdiff.mp mb).2]
  exact Function.leftInverse_invFun b.injective i

private theorem lift [DecidableEq V] [DecidableRel G.Adj] {v : V} {D : Finset (V × V)}
    (hk : 2 ≤ k) (ht : IsTournament G)
    (da : 9*k ≤ (univ.filter (G.Adj v)).card)
    (db : 9*k ≤ (univ.filter (fun x => G.Adj x v)).card)
    (fst : Set.InjOn Prod.fst (D : Set (V × V))) (snd : Set.InjOn Prod.snd (D : Set (V × V)))
    (small : D.card ≤ 5*k)
    (tri : ∀ p ∈ D, G.Adj p.1 v ∧ G.Adj v p.2 ∧ G.Adj p.2 p.1)
    (pack : ∃ c : {z : V // z ≠ v} → {z : V // z ≠ v} → Fin k, ∀ i,
      IsStrong (⟨fun x y : {z : V // z ≠ v} =>
        ((x.val,y.val) ∈ D ∨ G.Adj x.val y.val ∧ (y.val,x.val) ∉ D) ∧ c x y = i⟩ :
          Digraph {z : V // z ≠ v})) :
    ∃ col : V → V → Fin k, ∀ i : Fin k,
      IsStrong ({ Adj := fun u v => G.Adj u v ∧ col u v = i } : Digraph V) := by
  classical
  let W := {z : V // z ≠ v}
  obtain ⟨c,hc⟩ := pack
  let lab := fun q : V × V => if a : q.1 = v then (⟨0,by omega⟩ : Fin k) else
    if b : q.2 = v then ⟨0,by omega⟩ else c ⟨q.1,a⟩ ⟨q.2,b⟩
  obtain ⟨f,hf,arr⟩ := attach hk db small Prod.fst fst
    (fun q m => mem_filter.mpr ⟨mem_univ _,(tri q m).1⟩) lab
  obtain ⟨g,hg,dep⟩ := attach hk da small Prod.snd snd
    (fun q m => mem_filter.mpr ⟨mem_univ _,(tri q m).2.1⟩) lab
  let col := fun a b : V => if hb : b = v then f a else
    if ha : a = v then g b else c ⟨a,ha⟩ ⟨b,hb⟩
  refine ⟨col,?_⟩
  intro i
  let R := fun a b => G.Adj a b ∧ col a b = i
  have inner (a b : W) : ReflTransGen R a.val b.val := by
    have path := hc i a b
    induction path with
    | refl => exact .refl
    | @tail u w _ edge ih =>
      obtain ⟨ad,color⟩ := edge
      rcases ad with m|⟨ad,_⟩
      · have fx : f u.val = i := (hf (u.val,w.val) m).trans (by simp [lab,u.property,w.property,color])
        have gy : g w.val = i := (hg (u.val,w.val) m).trans (by simp [lab,u.property,w.property,color])
        obtain ⟨tail,head,_⟩ := tri (u.val,w.val) m
        exact (ih.tail (c := v) ⟨tail,by simp [col,fx]⟩).tail
          ⟨head,by simp [col,w.property,gy]⟩
      exact ih.tail ⟨ad,by simp [col,u.property,w.property,color]⟩
  intro a b
  have start : ∃ z : W, ReflTransGen R a z.val := by
    by_cases h : a = v
    · subst a
      obtain ⟨u,m,e⟩ := dep i
      have edge : G.Adj v u := (mem_filter.mp m).2
      have ne : u ≠ v := fun h => ht.1 v (h ▸ edge)
      exact ⟨⟨u,ne⟩,.single ⟨edge,by simp [col,ne,e]⟩⟩
    exact ⟨⟨a,h⟩,.refl⟩
  have finish : ∃ z : W, ReflTransGen R z.val b := by
    by_cases h : b = v
    · subst b
      obtain ⟨u,m,e⟩ := arr i
      have edge : G.Adj u v := (mem_filter.mp m).2
      have ne : u ≠ v := fun h => ht.1 v (h ▸ edge)
      exact ⟨⟨u,ne⟩,.single ⟨edge,by simp [col,e]⟩⟩
    exact ⟨⟨b,h⟩,.refl⟩
  obtain ⟨u,s⟩ := start
  obtain ⟨w,q⟩ := finish
  exact s.trans ((inner u w).trans q)



private theorem shrink [DecidableRel G.Adj] (ht : IsTournament G) (hk : 2 ≤ k)
    (hs : IsKArcStrong G k)
    (dense : ¬ (∃ (A B : Finset V) (E : Finset (V × V)), Disjoint A B ∧ k ≤ A.card ∧ k ≤ B.card ∧
      Fintype.card V ≤ A.card + B.card + 1 ∧
      E.card ≤ max (6*k) (k^2 / 100000000000000000) ∧
      ∀ x ∈ A, ∀ y ∈ B, G.Adj x y → (x,y) ∈ E))
    (v : V) (da : 9*k ≤ (univ.filter (G.Adj v)).card)
    (db : 9*k ≤ (univ.filter (fun x => G.Adj x v)).card)
    (ih : ∀ (W : Type) [Fintype W] (J : Digraph W),
      Fintype.card W < Fintype.card V → IsTournament J → IsKArcStrong J k →
        ∃ col : W → W → Fin k, ∀ i : Fin k,
          IsStrong ({ Adj := fun u w => J.Adj u w ∧ col u w = i } : Digraph W)) :
    ∃ col : V → V → Fin k, ∀ i : Fin k,
      IsStrong ({ Adj := fun u v => G.Adj u v ∧ col u v = i } : Digraph V) := by
  classical
  obtain ⟨D,f,s,small,tri,spare,l,u⟩ := chooseBoth ht hk da db
  let H : Digraph V := ⟨fun x y => (x,y) ∈ D ∨ G.Adj x y ∧ (y,x) ∉ D⟩
  have tour : IsTournament H := by
    constructor
    · intro a e
      rcases e with h|h
      · exact ht.1 a (tri _ h).2.2
      exact ht.1 a h.1
    intro a b ne
    have t := ht.2 _ _ ne
    have p : (a,b) ∈ D → G.Adj b a := fun h => (tri _ h).2.2
    have q : (b,a) ∈ D → G.Adj a b := fun h => (tri _ h).2.2
    simp only [H]
    tauto
  have out := survives ht (fun x h => (base hs h).1) s tri
    (fun p m => (spare p m).2) l H (fun _ _ => Iff.rfl)
  let B : Digraph V := ⟨fun x y => H.Adj y x⟩
  let Q := D.image Prod.swap
  have rev (p : V × V) : p ∈ Q ↔ p.swap ∈ D := by simp [Q,Prod.swap_eq_iff_eq_swap]
  have back : Set.InjOn Prod.snd (Q : Set (V × V)) := by
    intro a ma b mb e
    exact Prod.swap_injective (f ((rev a).mp ma) ((rev b).mp mb) e)
  have eq : Q.image Prod.fst = D.image Prod.snd := by unfold Q; rw [image_image]; rfl
  have inc := survives (v := v) (dual ht) (fun x h => (base hs h).2) back
    (fun p m => ⟨(tri p.swap ((rev p).mp m)).2.1,(tri p.swap ((rev p).mp m)).1,
      (tri p.swap ((rev p).mp m)).2.2⟩)
    (fun p m => (spare p.swap ((rev p).mp m)).1)
    (by rw [eq]; exact u) B (by intro a b; rw [rev,rev]; rfl)
  have strong := inherit (G := G) H tour out inc D small (by
    intro a b h
    by_cases m : (b,a) ∈ D
    · exact .inr m
    exact .inl (.inr ⟨h,m⟩)) dense
  apply lift hk ht da db f s small tri
  let W := {z : V // z ≠ v}
  have less : Fintype.card W < Fintype.card V :=
    Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
      (fun surj => by obtain ⟨z,hz⟩ := surj v; exact z.property hz)
  exact ih W (⟨fun x y => H.Adj x.val y.val⟩ : Digraph W) less
    ⟨fun x => tour.1 _,fun x y h => tour.2 _ _ (fun e => h (Subtype.ext e))⟩ strong

private theorem limit [DecidableRel G.Adj] (ht : IsTournament G) (hk : 2 ≤ k)
    (no : ∀ v, (univ.filter (G.Adj v)).card < 9*k ∨
      (univ.filter (fun x => G.Adj x v)).card < 9*k) : Fintype.card V ≤ 36*k := by
  classical
  let L := univ.filter fun x => (univ.filter (G.Adj x)).card ≤ 9*k-1
  let U := univ.filter fun x => (univ.filter fun y => G.Adj y x).card ≤ 9*k-1
  have l : L.card ≤ 2*(9*k-1)+1 := few ht _
  have u : U.card ≤ 2*(9*k-1)+1 := few (dual ht) _
  have sub : univ ⊆ L ∪ U := by
    intro x _
    rcases no x with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,Nat.le_sub_one_of_lt h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,Nat.le_sub_one_of_lt h⟩)
  have z := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ] at z
  omega

theorem main : H1 → H2 → type_of% @OMA.S_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs.main := by
  classical
  intro first second W fw J k pos tj sj
  by_cases one : k=1
  · subst k
    refine ⟨fun _ _ => 0, ?_⟩
    intro i x y
    induction sj ∅ (by simp) x y with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail ⟨e.1, Subsingleton.elim _ _⟩
  have hk : 2 ≤ k := by omega
  suffices result : ∀ n : ℕ, ∀ (V : Type) [Fintype V] (G : Digraph V),
      Fintype.card V = n → IsTournament G → IsKArcStrong G k →
      ∃ col : V → V → Fin k, ∀ i : Fin k,
      IsStrong ({ Adj := fun u v => G.Adj u v ∧ col u v = i } : Digraph V) from result _ W J rfl tj sj
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V fv G size ht hs
    by_cases sparse : ∃ (A B : Finset V) (E : Finset (V × V)), Disjoint A B ∧ k ≤ A.card ∧ k ≤ B.card ∧
      Fintype.card V ≤ A.card + B.card + 1 ∧
      E.card ≤ max (6*k) (k^2 / 100000000000000000) ∧
      ∀ x ∈ A, ∀ y ∈ B, G.Adj x y → (x,y) ∈ E
    · exact first V G k hk ht hs sparse
    by_cases no : ∀ v, (univ.filter (G.Adj v)).card < 9*k ∨
        (univ.filter (fun x => G.Adj x v)).card < 9*k
    · exact second V G k hk ht hs (limit ht hk no) no sparse
    push Not at no
    obtain ⟨v,da,db⟩ := no
    apply shrink ht hk hs sparse v da db
    intro T ft H less
    exact ih _ (less.trans_eq size) T H rfl

end OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R3

