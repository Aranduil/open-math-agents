import OMAReductions.R_wp_woodall_s_conjecture_R3_H1_R1_H1_R1

/-!
Every finite directed graph whose dicuts all have size at least `2` is underlying-bridgeless.
By Robbins' strong orientation theorem (proved by ear extension from a partially strongly
oriented vertex set), every undirected connected component admits a strong orientation.
Coloring each arc by whether it agrees with the strong orientation yields a 2-coloring in
which both colors meet every dicut.
-/

section WoodallK2

open OMA.S_wp_woodall_s_conjecture

variable {V : Type}

private def undirCut [DecidableEq V] (E : Finset (V × V)) (S : Finset V) : Finset (V × V) :=
  E.filter fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)

private def EdgeAdj (e : V × V) (x y : V) : Prop :=
  (e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x)

private def UndirAdj (E : Finset (V × V)) (x y : V) : Prop :=
  ∃ e ∈ E, EdgeAdj e x y

private abbrev UndirReach (E : Finset (V × V)) : V → V → Prop :=
  Relation.ReflTransGen (UndirAdj E)

private def oriFrom (c : V × V → Bool) (e : V × V) : V :=
  if c e then e.2 else e.1

private def oriTo (c : V × V → Bool) (e : V × V) : V :=
  if c e then e.1 else e.2

private def DirAdj (H : Finset (V × V)) (c : V × V → Bool) (x y : V) : Prop :=
  ∃ e ∈ H, oriFrom c e = x ∧ oriTo c e = y

private abbrev DirReach (H : Finset (V × V)) (c : V × V → Bool) : V → V → Prop :=
  Relation.ReflTransGen (DirAdj H c)

private lemma undirAdj_symm {E : Finset (V × V)} {x y : V} (h : UndirAdj E x y) :
    UndirAdj E y x := by
  obtain ⟨e, he, ha⟩ := h
  exact ⟨e, he, ha.symm⟩

private lemma undirReach_symm {E : Finset (V × V)} {x y : V} (h : UndirReach E x y) :
    UndirReach E y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact (Relation.ReflTransGen.single (undirAdj_symm hxy)).trans ih

private lemma dirReach_to_undirReach {E H : Finset (V × V)} {c : V × V → Bool}
    (hsub : H ⊆ E) {x y : V} (h : DirReach H c x y) : UndirReach E x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨e, he, h1, h2⟩ := hab
    refine ih.tail ⟨e, hsub he, ?_⟩
    cases hc : c e <;> simp [oriFrom, oriTo, hc] at h1 h2
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩

private lemma dirReach_mono {H₁ H₂ : Finset (V × V)} {c₁ c₂ : V × V → Bool}
    (hsub : H₁ ⊆ H₂) (hagree : ∀ e ∈ H₁, c₂ e = c₁ e) {x y : V}
    (h : DirReach H₁ c₁ x y) : DirReach H₂ c₂ x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨e, he, h1, h2⟩ := hab
    exact ih.tail ⟨e, hsub he, by unfold oriFrom; rw [hagree e he]; exact h1,
      by unfold oriTo; rw [hagree e he]; exact h2⟩

private lemma dicut_ge_two_implies_bridgeless [Fintype V] [DecidableEq V] {E : Finset (V × V)}
    (hlower : ∀ S : Finset V, IsDicutSet E S → 2 ≤ (dicutEdges E S).card) :
    ∀ S : Finset V, (undirCut E S).card ≠ 1 := by
  have side : ∀ (S : Finset V) (e : V × V), undirCut E S = {e} → e.1 ∈ S → e.2 ∉ S → False := by
    intro S e heq h1 h2
    have he_mem : e ∈ undirCut E S := by rw [heq]; simp
    have hdi : IsDicutSet E S := by
      refine ⟨⟨e.1, h1⟩, fun huniv => h2 (huniv ▸ Finset.mem_univ _), fun a ha ha1 ha2 => ?_⟩
      have : a ∈ undirCut E S := Finset.mem_filter.mpr ⟨ha, Or.inr ⟨ha1, ha2⟩⟩
      rw [heq, Finset.mem_singleton] at this
      exact ha1 (this ▸ h1)
    have hsub : dicutEdges E S ⊆ {e} := by
      intro a ha
      rw [← heq]
      obtain ⟨haE, ha1, ha2⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨haE, Or.inl ⟨ha1, ha2⟩⟩
    have hle : (dicutEdges E S).card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    have hge := hlower S hdi
    omega
  intro S hcard
  obtain ⟨e, heq⟩ := Finset.card_eq_one.mp hcard
  have he_mem : e ∈ undirCut E S := by rw [heq]; simp
  obtain ⟨_, hcut⟩ := Finset.mem_filter.mp he_mem
  rcases hcut with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact side S e heq h1 h2
  · have hcompl : undirCut E Sᶜ = {e} := by
      ext a
      rw [← heq]
      simp only [undirCut, Finset.mem_filter, Finset.mem_compl]
      tauto
    exact side Sᶜ e hcompl (by simp [h1]) (by simp [h2])

private lemma exists_return_path_of_bridgeless [Fintype V] [DecidableEq V] {E : Finset (V × V)}
    (hbl : ∀ S : Finset V, (undirCut E S).card ≠ 1)
    {U : Finset V} {e₀ : V × V} {u₀ w₀ : V}
    (he₀ : e₀ ∈ E) (hu₀ : u₀ ∈ U) (_hw₀ : w₀ ∉ U) (hadj : EdgeAdj e₀ u₀ w₀) :
    ∃ u₁ ∈ U, UndirReach (E.erase e₀) w₀ u₁ := by
  classical
  by_contra hno
  push Not at hno
  let R : Finset V := Finset.univ.filter (UndirReach (E.erase e₀) w₀)
  have hwR : w₀ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have huR : u₀ ∉ R := fun h => hno u₀ hu₀ (Finset.mem_filter.mp h).2
  have hcut : undirCut E R = {e₀} := by
    ext a
    simp only [Finset.mem_singleton]
    constructor
    · intro ha
      by_contra hne
      obtain ⟨haE, hcase⟩ := Finset.mem_filter.mp ha
      have ha' : a ∈ E.erase e₀ := Finset.mem_erase.mpr ⟨hne, haE⟩
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hreach := Relation.ReflTransGen.tail (Finset.mem_filter.mp h1).2
          ⟨a, ha', Or.inl ⟨rfl, rfl⟩⟩
        exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩)
      · have hreach := Relation.ReflTransGen.tail (Finset.mem_filter.mp h2).2
          ⟨a, ha', Or.inr ⟨rfl, rfl⟩⟩
        exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩)
    · rintro rfl
      refine Finset.mem_filter.mpr ⟨he₀, ?_⟩
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1 ▸ huR, h2 ▸ hwR⟩
      · exact Or.inl ⟨h1 ▸ hwR, h2 ▸ huR⟩
  exact hbl R (by rw [hcut, Finset.card_singleton])

private inductive UWalk (E : Finset (V × V)) : V → V → List (V × (V × V) × V) → Prop
  | nil (v : V) : UWalk E v v []
  | cons {x y z : V} {e : V × V} {rest : List (V × (V × V) × V)} :
      e ∈ E → EdgeAdj e x y → UWalk E y z rest → UWalk E x z ((x, e, y) :: rest)

private lemma uwalk_append {E : Finset (V × V)} {x y z : V} {p q : List (V × (V × V) × V)}
    (hp : UWalk E x y p) (hq : UWalk E y z q) : UWalk E x z (p ++ q) := by
  induction hp with
  | nil _ => exact hq
  | cons he ha _ ih => exact UWalk.cons he ha (ih hq)

private lemma uwalk_of_undirReach {E : Finset (V × V)} {x y : V}
    (h : UndirReach E x y) : ∃ p, UWalk E x y p := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], UWalk.nil y⟩
  | @head a b hab _ ih =>
    obtain ⟨e, he, ha⟩ := hab
    obtain ⟨p, hp⟩ := ih
    exact ⟨(a, e, b) :: p, UWalk.cons he ha hp⟩

private lemma uwalk_head_mem {E : Finset (V × V)} {x y : V} {p : List (V × (V × V) × V)}
    (hp : UWalk E x y p) (hne : p ≠ []) : x ∈ p.map (·.1) := by
  cases hp with
  | nil _ => exact (hne rfl).elim
  | cons _ _ _ => simp

private lemma uwalk_edge_mem {E : Finset (V × V)} {x y : V} {p : List (V × (V × V) × V)}
    (hp : UWalk E x y p) {s : V × (V × V) × V} (hs : s ∈ p) :
    s.2.1 ∈ E ∧ EdgeAdj s.2.1 s.1 s.2.2 := by
  induction hp with
  | nil _ => cases hs
  | cons he ha _ ih =>
    rcases List.mem_cons.mp hs with rfl | hrest
    · exact ⟨he, ha⟩
    · exact ih hrest

private lemma uwalk_snd_mem [DecidableEq V] {E : Finset (V × V)} {U : Finset V} {x y : V}
    {p : List (V × (V × V) × V)} (hp : UWalk E x y p) (hy : y ∈ U)
    {s : V × (V × V) × V} (hs : s ∈ p) :
    s.2.2 ∈ U ∪ (p.map (·.1)).toFinset := by
  induction hp with
  | nil _ => cases hs
  | @cons a b c e rest _ _ hrest ih =>
    rcases List.mem_cons.mp hs with rfl | hmem
    · cases hrest with
      | nil _ => exact Finset.mem_union_left _ hy
      | cons _ _ _ => exact Finset.mem_union_right _ (by simp)
    · have := ih hy hmem
      rcases Finset.mem_union.mp this with h1 | h2
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (by
          simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert]
          exact Or.inr h2)

private lemma uwalk_split_mem {E : Finset (V × V)} {x z : V} {p : List (V × (V × V) × V)}
    (hp : UWalk E x z p) {s : V × (V × V) × V} (hs : s ∈ p) :
    ∃ p₁ p₂, p = p₁ ++ s :: p₂ ∧ UWalk E x s.1 p₁ ∧
      s.2.1 ∈ E ∧ EdgeAdj s.2.1 s.1 s.2.2 ∧ UWalk E s.2.2 z p₂ := by
  induction hp with
  | nil _ => cases hs
  | @cons a b c e rest he ha hrest ih =>
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact ⟨[], rest, rfl, UWalk.nil a, he, ha, hrest⟩
    · obtain ⟨p₁, p₂, heq, hp₁, hse, hsa, hp₂⟩ := ih hmem
      exact ⟨(a, e, b) :: p₁, p₂, by simp [heq], UWalk.cons he ha hp₁, hse, hsa, hp₂⟩

private lemma exists_dup_edge_split [DecidableEq V] {p : List (V × (V × V) × V)}
    (h : ¬ (p.map (·.2.1)).Nodup) :
    ∃ p₁ s₁ p₂ s₂ p₃, p = p₁ ++ s₁ :: p₂ ++ s₂ :: p₃ ∧ s₁.2.1 = s₂.2.1 := by
  induction p with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    push Not at h
    by_cases hx : x.2.1 ∈ xs.map (·.2.1)
    · obtain ⟨s₂, hs₂, heq⟩ := List.mem_map.mp hx
      obtain ⟨p₂, p₃, rfl⟩ := List.append_of_mem hs₂
      exact ⟨[], x, p₂, s₂, p₃, rfl, heq.symm⟩
    · obtain ⟨p₁, s₁, p₂, s₂, p₃, rfl, heq⟩ := ih (h hx)
      exact ⟨x :: p₁, s₁, p₂, s₂, p₃, by simp, heq⟩

private lemma exists_clean_uwalk [DecidableEq V] {E' : Finset (V × V)} {U : Finset V} {w₀ : V}
    (hex : ∃ u₁ ∈ U, UndirReach E' w₀ u₁) :
    ∃ (u₁ : V) (p : List (V × (V × V) × V)),
      u₁ ∈ U ∧ UWalk E' w₀ u₁ p ∧ (∀ s ∈ p, s.1 ∉ U) ∧ (p.map (·.2.1)).Nodup := by
  classical
  have hP : ∃ n, ∃ u₁ ∈ U, ∃ p, UWalk E' w₀ u₁ p ∧ p.length = n := by
    obtain ⟨u₁, hu₁, hr⟩ := hex
    obtain ⟨p, hp⟩ := uwalk_of_undirReach hr
    exact ⟨p.length, u₁, hu₁, p, hp, rfl⟩
  let n := Nat.find hP
  obtain ⟨u₁, hu₁, p, hp, hlen⟩ := Nat.find_spec hP
  have hmin : ∀ v ∈ U, ∀ q, UWalk E' w₀ v q → n ≤ q.length :=
    fun v hv q hq => Nat.find_min' hP ⟨v, hv, q, hq, rfl⟩
  refine ⟨u₁, p, hu₁, hp, ?_, ?_⟩
  · intro s hs hsU
    obtain ⟨p₁, p₂, heq, hp₁, _, _, _⟩ := uwalk_split_mem hp hs
    have hle := hmin s.1 hsU p₁ hp₁
    have hlt : p₁.length < p.length := by simp [heq]
    omega
  · by_contra hnd
    obtain ⟨p₁, s₁, p₂, s₂, p₃, heq, he⟩ := exists_dup_edge_split hnd
    rcases s₁ with ⟨x₁, e₁, y₁⟩
    rcases s₂ with ⟨x₂, e₂, y₂⟩
    dsimp only at he
    subst he
    have split_append : ∀ {a b : V} {l r : List (V × (V × V) × V)},
        UWalk E' a b (l ++ r) → ∃ m, UWalk E' a m l ∧ UWalk E' m b r := by
      intro a b l r h
      induction l generalizing a with
      | nil => exact ⟨a, UWalk.nil a, h⟩
      | cons hd tl ih =>
        cases h with
        | cons he' ha' htl =>
          obtain ⟨m, hm₁, hm₂⟩ := ih htl
          exact ⟨m, UWalk.cons he' ha' hm₁, hm₂⟩
    have hp_eq : p = p₁ ++ ((x₁, e₁, y₁) :: (p₂ ++ ((x₂, e₁, y₂) :: p₃))) := by simp [heq]
    rw [hp_eq] at hp
    obtain ⟨m₁, hm₁, htail₁⟩ := split_append hp
    cases htail₁ with
    | cons _ hsa₁' hrest₁ =>
      obtain ⟨m₂, _, htail₂⟩ := split_append hrest₁
      cases htail₂ with
      | cons he₂ hsa₂ hrest₂ =>
        have hcases : x₁ = x₂ ∨ x₁ = y₂ := by
          rcases hsa₁' with ⟨h1, _⟩ | ⟨_, h2⟩ <;> rcases hsa₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact Or.inl (h1.symm.trans h3)
          · exact Or.inr (h1.symm.trans h3)
          · exact Or.inr (h2.symm.trans h4)
          · exact Or.inl (h2.symm.trans h4)
        rcases hcases with hsame | hrev
        · subst hsame
          have hshort : UWalk E' w₀ u₁ (p₁ ++ (x₁, e₁, y₂) :: p₃) :=
            uwalk_append hm₁ (UWalk.cons he₂ hsa₂ hrest₂)
          have hle := hmin u₁ hu₁ _ hshort
          have hlt : (p₁ ++ (x₁, e₁, y₂) :: p₃).length < p.length := by simp [hp_eq]
          omega
        · have hshort : UWalk E' w₀ u₁ (p₁ ++ p₃) :=
            uwalk_append hm₁ (hrev ▸ hrest₂)
          have hle := hmin u₁ hu₁ _ hshort
          have hlt : (p₁ ++ p₃).length < p.length := by
            simp [hp_eq]
            omega
          omega

private def setDir [DecidableEq V] (c : V × V → Bool) (x : V) (e : V × V) (y : V) : V × V → Bool :=
  Function.update c e (decide (e.1 = y ∧ e.2 = x))

private lemma setDir_spec [DecidableEq V] (c : V × V → Bool) {x y : V} {e : V × V}
    (h : EdgeAdj e x y) :
    oriFrom (setDir c x e y) e = x ∧ oriTo (setDir c x e y) e = y := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases hxy : x = y
    · subst hxy
      simp [setDir, oriFrom, oriTo, h1, h2]
    · simp [setDir, oriFrom, oriTo, h1, h2, hxy]
  · simp [setDir, oriFrom, oriTo, h1, h2]

private lemma setDir_ne [DecidableEq V] (c : V × V → Bool) {x y : V} {e f : V × V} (hne : f ≠ e) :
    setDir c x e y f = c f :=
  Function.update_of_ne hne _ _

private def orientList [DecidableEq V] (c : V × V → Bool) :
    List (V × (V × V) × V) → V × V → Bool
  | [], e => c e
  | (x, e₀, y) :: rest, e => setDir (orientList c rest) x e₀ y e

private lemma orientList_eq_of_not_mem [DecidableEq V] (c : V × V → Bool)
    {p : List (V × (V × V) × V)} {e : V × V} (h : e ∉ p.map (·.2.1)) :
    orientList c p e = c e := by
  induction p with
  | nil => rfl
  | cons s rest ih =>
    rcases s with ⟨x, e₀, y⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [orientList, setDir_ne _ h.1, ih h.2]

private lemma orientList_spec [DecidableEq V] (c : V × V → Bool) {p : List (V × (V × V) × V)}
    (hnd : (p.map (·.2.1)).Nodup) (hadj : ∀ s ∈ p, EdgeAdj s.2.1 s.1 s.2.2) :
    ∀ s ∈ p, oriFrom (orientList c p) s.2.1 = s.1 ∧ oriTo (orientList c p) s.2.1 = s.2.2 := by
  induction p with
  | nil => intro s hs; cases hs
  | cons hd rest ih =>
    rcases hd with ⟨x, e₀, y⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact setDir_spec (orientList c rest) (hadj _ (List.mem_cons_self ..))
    · have hne : s.2.1 ≠ e₀ := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hmem)
      have hrec := ih hnd.2 (fun t ht => hadj t (List.mem_cons_of_mem _ ht)) s hmem
      simpa [orientList, oriFrom, oriTo, setDir_ne _ hne] using hrec

private lemma dirReach_of_uwalk {E' H : Finset (V × V)} {c : V × V → Bool}
    {x y : V} {p : List (V × (V × V) × V)} (hp : UWalk E' x y p)
    (hmem : ∀ s ∈ p, s.2.1 ∈ H)
    (hori : ∀ s ∈ p, oriFrom c s.2.1 = s.1 ∧ oriTo c s.2.1 = s.2.2) :
    DirReach H c x y := by
  induction hp with
  | nil _ => exact Relation.ReflTransGen.refl
  | @cons a b d e rest _ _ _ ih =>
    have hstep : DirAdj H c a b :=
      ⟨e, hmem (a, e, b) (List.mem_cons_self ..), hori (a, e, b) (List.mem_cons_self ..)⟩
    exact Relation.ReflTransGen.head hstep
      (ih (fun s hs => hmem s (List.mem_cons_of_mem _ hs))
          (fun s hs => hori s (List.mem_cons_of_mem _ hs)))

private def Good (E : Finset (V × V)) (c : V × V → Bool) (H : Finset (V × V)) (U : Finset V) : Prop :=
  (∀ e ∈ H, e ∈ E ∧ e.1 ∈ U ∧ e.2 ∈ U) ∧
  (∀ u ∈ U, ∀ v ∈ U, UndirReach E u v → DirReach H c u v)

private lemma robbins_extend [Fintype V] [DecidableEq V] {E : Finset (V × V)}
    (hbl : ∀ S : Finset V, (undirCut E S).card ≠ 1) :
    ∀ n (U : Finset V) (H : Finset (V × V)) (c : V × V → Bool),
      (Finset.univ \ U).card = n → Good E c H U →
      ∃ c' H', Good E c' H' Finset.univ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U H c hn hgood
    by_cases hfull : U = Finset.univ
    · exact ⟨c, H, hfull ▸ hgood⟩
    · have hdiff_pos : 0 < (Finset.univ \ U).card := by
        refine Finset.card_pos.mpr ?_
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hfull (Finset.eq_univ_of_forall fun v => hemp (Finset.mem_univ v))
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hdiff_pos
      have hv₀_not : v₀ ∉ U := (Finset.mem_sdiff.mp hv₀).2
      by_cases hcut : ∃ e ∈ E, (e.1 ∈ U ∧ e.2 ∉ U) ∨ (e.1 ∉ U ∧ e.2 ∈ U)
      · obtain ⟨e₀, he₀, hside⟩ := hcut
        have ⟨u₀, w₀, hu₀, hw₀, hadj₀⟩ : ∃ u₀ w₀, u₀ ∈ U ∧ w₀ ∉ U ∧ EdgeAdj e₀ u₀ w₀ := by
          rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨e₀.1, e₀.2, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨e₀.2, e₀.1, h2, h1, Or.inr ⟨rfl, rfl⟩⟩
        have hret := exists_return_path_of_bridgeless hbl he₀ hu₀ hw₀ hadj₀
        obtain ⟨u₁, p, hu₁, hp, hp_out, hp_nd⟩ := exists_clean_uwalk hret
        let q : List (V × (V × V) × V) := (u₀, e₀, w₀) :: p
        have he₀_not_p : e₀ ∉ p.map (·.2.1) := by
          intro hmem
          obtain ⟨s, hs, heq⟩ := List.mem_map.mp hmem
          have hs_mem := (uwalk_edge_mem hp hs).1
          rw [heq] at hs_mem
          exact (Finset.mem_erase.mp hs_mem).1 rfl
        have hq_nd : (q.map (·.2.1)).Nodup := by
          simp [q, List.nodup_cons, he₀_not_p, hp_nd]
        have hq_walk : UWalk E u₀ u₁ q :=
          UWalk.cons he₀ hadj₀ (by
            have : ∀ {a b : V} {r : List (V × (V × V) × V)},
                UWalk (E.erase e₀) a b r → UWalk E a b r := by
              intro a b r hr
              induction hr with
              | nil _ => exact UWalk.nil _
              | cons he' ha' _ ih' =>
                exact UWalk.cons (Finset.mem_of_mem_erase he') ha' ih'
            exact this hp)
        have hq_adj : ∀ s ∈ q, EdgeAdj s.2.1 s.1 s.2.2 :=
          fun s hs => (uwalk_edge_mem hq_walk hs).2
        let c' := orientList c q
        let H' := H ∪ (q.map (·.2.1)).toFinset
        let U' := U ∪ (p.map (·.1)).toFinset
        have hq_ori := orientList_spec c hq_nd hq_adj
        have hq_in_H' : ∀ s ∈ q, s.2.1 ∈ H' :=
          fun s hs => Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hs))
        have hH_agree : ∀ e ∈ H, c' e = c e := by
          intro e he
          apply orientList_eq_of_not_mem
          intro hmem
          obtain ⟨s, hs, heq⟩ := List.mem_map.mp hmem
          have ⟨_, he1, he2⟩ := hgood.1 e he
          have hsa := hq_adj s hs
          rw [heq] at hsa
          have hs_out : s.1 ∉ U ∨ s.2.2 ∉ U := by
            rcases List.mem_cons.mp hs with rfl | hmp
            · exact Or.inr hw₀
            · exact Or.inl (hp_out s hmp)
          rcases hs_out with h | h <;> rcases hsa with ⟨a, b⟩ | ⟨a, b⟩
          · exact h (a ▸ he1)
          · exact h (b ▸ he2)
          · exact h (b ▸ he2)
          · exact h (a ▸ he1)
        have hp_ne : p ≠ [] := by
          intro hemp
          rw [hemp] at hp
          cases hp
          exact hw₀ hu₁
        have hw₀_in_U' : w₀ ∈ U' :=
          Finset.mem_union_right _ (List.mem_toFinset.mpr (uwalk_head_mem hp hp_ne))
        have hH'_sub_E : H' ⊆ E := by
          intro e he
          rcases Finset.mem_union.mp he with h1 | h2
          · exact (hgood.1 e h1).1
          · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
            exact (uwalk_edge_mem hq_walk hs).1
        have hgood' : Good E c' H' U' := by
          refine ⟨?_, ?_⟩
          · intro e he
            refine ⟨hH'_sub_E he, ?_, ?_⟩
            · rcases Finset.mem_union.mp he with h1 | h2
              · exact Finset.mem_union_left _ (hgood.1 e h1).2.1
              · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
                rcases List.mem_cons.mp hs with rfl | hmp
                · rcases hadj₀ with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact Finset.mem_union_left _ (h1 ▸ hu₀)
                  · exact h1 ▸ hw₀_in_U'
                · have h1U' : s.1 ∈ U' :=
                    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hmp))
                  have h2U' : s.2.2 ∈ U' := uwalk_snd_mem hp hu₁ hmp
                  rcases (uwalk_edge_mem hp hmp).2 with ⟨a, _⟩ | ⟨a, _⟩
                  · exact a ▸ h1U'
                  · exact a ▸ h2U'
            · rcases Finset.mem_union.mp he with h1 | h2
              · exact Finset.mem_union_left _ (hgood.1 e h1).2.2
              · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
                rcases List.mem_cons.mp hs with rfl | hmp
                · rcases hadj₀ with ⟨_, h2⟩ | ⟨_, h2⟩
                  · exact h2 ▸ hw₀_in_U'
                  · exact Finset.mem_union_left _ (h2 ▸ hu₀)
                · have h1U' : s.1 ∈ U' :=
                    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hmp))
                  have h2U' : s.2.2 ∈ U' := uwalk_snd_mem hp hu₁ hmp
                  rcases (uwalk_edge_mem hp hmp).2 with ⟨_, b⟩ | ⟨_, b⟩
                  · exact b ▸ h2U'
                  · exact b ▸ h1U'
          · intro a ha b hb hab
            have htoU : ∀ x ∈ U', ∃ xU ∈ U, DirReach H' c' x xU := by
              intro x hx
              rcases Finset.mem_union.mp hx with hxU | hxp
              · exact ⟨x, hxU, Relation.ReflTransGen.refl⟩
              · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hxp)
                obtain ⟨p₁, p₂, heq, _, hse, hsa, hp₂⟩ := uwalk_split_mem hp hs
                have htail : UWalk (E.erase e₀) s.1 u₁ (s :: p₂) :=
                  UWalk.cons hse hsa hp₂
                refine ⟨u₁, hu₁, dirReach_of_uwalk htail ?_ ?_⟩
                · intro t ht
                  apply hq_in_H' t
                  exact List.mem_cons_of_mem _ (by rw [heq]; exact List.mem_append_right _ ht)
                · intro t ht
                  apply hq_ori t
                  exact List.mem_cons_of_mem _ (by rw [heq]; exact List.mem_append_right _ ht)
            have hfromU : ∀ y ∈ U', ∃ yU ∈ U, DirReach H' c' yU y := by
              intro y hy
              rcases Finset.mem_union.mp hy with hyU | hyp
              · exact ⟨y, hyU, Relation.ReflTransGen.refl⟩
              · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hyp)
                obtain ⟨p₁, p₂, heq, hp₁, _, _, _⟩ := uwalk_split_mem hp hs
                have hpref : UWalk E u₀ s.1 ((u₀, e₀, w₀) :: p₁) := by
                  refine UWalk.cons he₀ hadj₀ ?_
                  have : ∀ {x z : V} {r : List (V × (V × V) × V)},
                      UWalk (E.erase e₀) x z r → UWalk E x z r := by
                    intro x z r hr
                    induction hr with
                    | nil _ => exact UWalk.nil _
                    | cons he' ha' _ ih' =>
                      exact UWalk.cons (Finset.mem_of_mem_erase he') ha' ih'
                  exact this hp₁
                refine ⟨u₀, hu₀, dirReach_of_uwalk hpref ?_ ?_⟩
                · intro t ht
                  apply hq_in_H' t
                  rcases List.mem_cons.mp ht with rfl | hmt
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (by rw [heq]; exact List.mem_append_left _ hmt)
                · intro t ht
                  apply hq_ori t
                  rcases List.mem_cons.mp ht with rfl | hmt
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (by rw [heq]; exact List.mem_append_left _ hmt)
            obtain ⟨aU, haU, hra⟩ := htoU a ha
            obtain ⟨bU, hbU, hrb⟩ := hfromU b hb
            have hmidU : UndirReach E aU bU :=
              ((undirReach_symm (dirReach_to_undirReach hH'_sub_E hra)).trans hab).trans
                (undirReach_symm (dirReach_to_undirReach hH'_sub_E hrb))
            have hmidD : DirReach H' c' aU bU :=
              dirReach_mono Finset.subset_union_left hH_agree (hgood.2 aU haU bU hbU hmidU)
            exact (hra.trans hmidD).trans hrb
        have hlt : (Finset.univ \ U').card < n := by
          rw [← hn]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
          · exact Finset.sdiff_subset_sdiff Finset.Subset.rfl Finset.subset_union_left
          · exact ⟨w₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw₀⟩,
              fun h => (Finset.mem_sdiff.mp h).2 hw₀_in_U'⟩
        exact ih _ hlt U' H' c' rfl hgood'
      · push Not at hcut
        have hno_cross : ∀ x ∈ U, ∀ y, UndirReach E x y → y ∈ U := by
          intro x hx y hr
          induction hr with
          | refl => exact hx
          | @tail b d _ hbd ihb =>
            obtain ⟨e, he, ha⟩ := hbd
            have hno := hcut e he
            rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h2 ▸ hno.1 (h1 ▸ ihb)
            · exact by_contra fun hd => hno.2 (h1 ▸ hd) (h2 ▸ ihb)
        have hgood' : Good E c H (insert v₀ U) := by
          refine ⟨?_, ?_⟩
          · intro e he
            have ⟨h1, h2, h3⟩ := hgood.1 e he
            exact ⟨h1, Finset.mem_insert_of_mem h2, Finset.mem_insert_of_mem h3⟩
          · intro u hu v hv huv
            rcases Finset.mem_insert.mp hu with rfl | huU <;>
              rcases Finset.mem_insert.mp hv with rfl | hvU
            · exact Relation.ReflTransGen.refl
            · exact (hv₀_not (hno_cross v hvU u (undirReach_symm huv))).elim
            · exact (hv₀_not (hno_cross u huU v huv)).elim
            · exact hgood.2 u huU v hvU huv
        have hlt : (Finset.univ \ insert v₀ U).card < n := by
          rw [← hn]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
          · exact Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert _ _)
          · exact ⟨v₀, hv₀, fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)⟩
        exact ih _ hlt (insert v₀ U) H c rfl hgood'

private lemma dirReach_crosses [DecidableEq V] {H : Finset (V × V)} {c : V × V → Bool}
    {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∉ S) (hr : DirReach H c x y) :
    ∃ e ∈ H, oriFrom c e ∈ S ∧ oriTo c e ∉ S := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hy hx).elim
  | @head a b hab _ ih =>
    by_cases hb : b ∈ S
    · exact ih hb
    · obtain ⟨e, he, h1, h2⟩ := hab
      exact ⟨e, he, h1 ▸ hx, h2 ▸ hb⟩

end WoodallK2

theorem OMA.solution : OMA.R_wp_woodall_s_conjecture_R3_H1_R1_H1_R1.H1 := by
  open OMA.S_wp_woodall_s_conjecture in
  intro V _ _ E k hk _ hlower F hcuts _ _ _ _
  subst hk
  have hbl := dicut_ge_two_implies_bridgeless hlower
  have hinit : Good E (fun _ => false) ∅ ∅ := ⟨by simp, by simp⟩
  obtain ⟨c, H, hH_spec, hstrong⟩ :=
    robbins_extend hbl (Finset.univ \ ∅).card ∅ ∅ (fun _ => false) rfl hinit
  have hH_sub : H ⊆ E := fun e he => (hH_spec e he).1
  refine ⟨fun e => if c e then 1 else 0, fun A hA i => ?_⟩
  obtain ⟨S, hS, rfl⟩ := hcuts A hA
  have hne : (dicutEdges E S).Nonempty :=
    Finset.card_pos.mp (by have := hlower S hS; omega)
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨he₀E, he₀1, he₀2⟩ := Finset.mem_filter.mp he₀
  have hr12 : DirReach H c e₀.1 e₀.2 :=
    hstrong e₀.1 (Finset.mem_univ _) e₀.2 (Finset.mem_univ _)
      (Relation.ReflTransGen.single ⟨e₀, he₀E, Or.inl ⟨rfl, rfl⟩⟩)
  have hr21 : DirReach H c e₀.2 e₀.1 :=
    hstrong e₀.2 (Finset.mem_univ _) e₀.1 (Finset.mem_univ _)
      (Relation.ReflTransGen.single ⟨e₀, he₀E, Or.inr ⟨rfl, rfl⟩⟩)
  fin_cases i
  · obtain ⟨f, hfH, hf1, hf2⟩ := dirReach_crosses he₀1 he₀2 hr12
    have hcf : c f = false := by
      cases h : c f
      · rfl
      · simp only [oriFrom, oriTo, h, ↓reduceIte] at hf1 hf2
        exact (hS.2.2 f (hH_sub hfH) hf2 hf1).elim
    simp only [oriFrom, oriTo, hcf, Bool.false_eq_true, ↓reduceIte] at hf1 hf2
    exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hH_sub hfH, hf1, hf2⟩, by simp [hcf]⟩
  · have hcompl : ∃ f ∈ H, oriFrom c f ∈ Sᶜ ∧ oriTo c f ∉ Sᶜ :=
      dirReach_crosses (by simp [he₀2]) (by simp [he₀1]) hr21
    obtain ⟨f, hfH, hf1, hf2⟩ := hcompl
    simp only [Finset.mem_compl, not_not] at hf1 hf2
    have hcf : c f = true := by
      cases h : c f
      · simp only [oriFrom, oriTo, h, Bool.false_eq_true, ↓reduceIte] at hf1 hf2
        exact (hS.2.2 f (hH_sub hfH) hf1 hf2).elim
      · rfl
    simp only [oriFrom, oriTo, hcf, ↓reduceIte] at hf1 hf2
    exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hH_sub hfH, hf2, hf1⟩, by simp [hcf]⟩
