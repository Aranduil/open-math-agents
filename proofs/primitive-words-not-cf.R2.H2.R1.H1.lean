import OMAReductions.R_primitive_words_not_cf_R2_H2_R1

-- Step primitive-words-not-cf.R2.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (coloured tree argument, formalization and verification)
-- Credit: @vmancier (statement), Dömösi, Horváth and Ito (conjecture)
-- Source: https://doi.org/10.1016/0304-3975(95)00098-4
-- Credit: @hora-algebra (R2)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/399255
-- Credit: Ryuya Hora, The primitive word conjecture, 28 December 2026, Appendix G.2
-- Source: https://hexagonmath.org/2612.10507v1 (CC BY 4.0, JSPS KAKENHI JP26K24500)
-- Credit: @Qwert-ly (coloured formulation, grammar definitions and frame lemma adapted below)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/418698
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9fb39184377cb965ebcd994328997300e0fda351/reductions/primitive-words-not-cf.R2.H2.R1.lean
-- Credit: @qwe75983 (related uncoloured grammar argument, backwards parsing idea)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/394594

namespace ColourPump

private abbrev EdgeWord := List ℕ
private abbrev Rules := List (ℕ × List (ℕ ⊕ ℕ))
private abbrev Symbols := List (ℕ ⊕ ℕ)

private def step (R : Rules) (x y : Symbols) : Prop :=
  ∃ l r A w, (A,w) ∈ R ∧ x = l ++ [.inl A] ++ r ∧ y = l ++ w ++ r

private abbrev derives (R : Rules) := Relation.ReflTransGen (step R)

private def terminals (x : EdgeWord) : Symbols := x.map (@Sum.inr ℕ ℕ)

private abbrev complete (R : Rules) (A : ℕ) (x : EdgeWord) : Prop :=
  derives R [.inl A] (terminals x)

private abbrev arm (R : Rules) (A : ℕ) (x : EdgeWord) (B : ℕ) (y : EdgeWord) : Prop :=
  derives R [.inl A] (terminals x ++ [.inl B] ++ terminals y)

private def normal (R : Rules) : Prop :=
  ∀ A w, (A,w) ∈ R → (∃ e, w = [.inr e]) ∨ ∃ B H, w = [.inl B,.inl H]

private lemma frame {R : Rules} {x y : Symbols} (h : derives R x y) (p q : Symbols) :
    derives R (p ++ x ++ q) (p ++ y ++ q) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    apply Relation.ReflTransGen.tail ih
    obtain ⟨l, r, A, w, hw, hx, hy⟩ := hs
    exact ⟨p ++ l, r ++ q, A, w, hw, by rw [hx]; simp only [List.append_assoc],
      by rw [hy]; simp only [List.append_assoc]⟩


variable {R : Rules} {A B D : ℕ} {x y u v p q : EdgeWord}

private lemma compose (hp : arm R A p B q) (h : arm R B u D v) :
    arm R A (p ++ u) D (v ++ q) := by
  have hd := Relation.ReflTransGen.trans hp (frame h (terminals p) (terminals q))
  simpa only [arm, terminals, List.map_append, List.append_assoc] using hd

private lemma expand {w : Symbols} (h : (A,w) ∈ R) : derives R [.inl A] w :=
  Relation.ReflTransGen.single ⟨[], [], A, w, h, rfl, by simp⟩

private inductive ParseTree (R : Rules) : ℕ → EdgeWord → Prop
  | leaf {A e : ℕ} : (A, [.inr e]) ∈ R → ParseTree R A [e]
  | fork {A B D : ℕ} {u v : EdgeWord} : (A, [.inl B, .inl D]) ∈ R →
      ParseTree R B u → ParseTree R D v → ParseTree R A (u ++ v)

-- Read a derivation backwards. A forest records a terminal yield for
-- each symbol still present, irrespective of the order of expansion.
private def atom (R : Rules) : (ℕ ⊕ ℕ) → EdgeWord → Prop
  | .inl i, z => ParseTree R i z
  | .inr e, z => z = [e]

private def forest (R : Rules) : Symbols → EdgeWord → Prop
  | [], z => z = []
  | a :: t, z => ∃ u v, z = u ++ v ∧ atom R a u ∧ forest R t v

private lemma pull (hn : normal R) {s t : Symbols} (hs : step R s t)
    (hy : forest R t y) : forest R s y := by
  obtain ⟨l,r,i,w,hw,rfl,rfl⟩ := hs
  induction l generalizing y with
  | nil =>
    rcases hn i w hw with ⟨e,rfl⟩ | ⟨j,k,rfl⟩
    · simp only [List.nil_append, List.cons_append, forest, atom] at hy ⊢
      obtain ⟨u,v,rfl,rfl,hv⟩ := hy
      exact ⟨_,_,rfl,.leaf hw,hv⟩
    · simp only [List.nil_append, List.cons_append, forest, atom] at hy ⊢
      obtain ⟨u,_,rfl,hu,v,w,rfl,hv,hrest⟩ := hy
      exact ⟨u ++ v,w,(List.append_assoc ..).symm,.fork hw hu hv,hrest⟩
  | cons a l ih =>
    rw [List.cons_append, List.cons_append, forest] at hy ⊢
    obtain ⟨u,v,rfl,hu,hv⟩ := hy
    exact ⟨u,v,rfl,hu,ih hv⟩

private lemma parse (hn : normal R) (h : complete R A y) : ParseTree R A y := by
  have back {s t : Symbols} (d : derives R s t) : forest R t y → forest R s y := by
    induction d with
    | refl => exact id
    | tail _ hs ih => exact fun f => ih (pull hn hs f)
  have term (v : EdgeWord) : forest R (terminals v) v := by
    induction v with
    | nil => rfl
    | cons a l ih =>
      change forest R (.inr a :: terminals l) (a :: l)
      rw [forest]
      exact ⟨[a], l, rfl, rfl, ih⟩
  have f := back h (term y)
  simp only [forest, atom] at f
  obtain ⟨u,v,rfl,hu,rfl⟩ := f
  simpa using hu

private lemma positive (t : ParseTree R A y) : 0 < y.length := by
  induction t with
  | leaf => simp
  | fork _ _ _ ih _ => rw [List.length_append]; omega

private lemma arms (hr : (A,[.inl B,.inl D]) ∈ R)
    (hu : complete R B u) (hv : complete R D v) :
    arm R A [] B v ∧ arm R A u D [] := by
  constructor
  · have h := frame hv [.inl B] []
    simp only [List.append_nil] at h
    exact (expand hr).trans h
  · change derives R [.inl A] (terminals u ++ [.inl D] ++ [])
    rw [List.append_nil]
    exact (expand hr).trans (frame hu [] [.inl D])

private lemma yieldOf (t : ParseTree R A y) : complete R A y := by
  induction t with
  | leaf h => exact expand h
  | @fork A B D u v hr _ _ hu hv =>
    have h := ((arms hr hu hv).2).trans (frame hv (terminals u) [])
    simpa [complete, terminals] using h

variable {σ : Type} {c : EdgeWord → σ} {i : ℕ} {z : EdgeWord}

private def win (R : Rules) (i : ℕ) (z : EdgeWord) (c : EdgeWord → σ) : Prop :=
  ∃ B l u w v r, arm R i l B r ∧ arm R B u B v ∧ complete R B w ∧
    0 < u.length + v.length ∧ z = l ++ u ++ w ++ v ++ r ∧
    c l = c (l ++ u) ∧ c (l ++ u ++ w) = c (l ++ u ++ w ++ v)

private def tag (c : EdgeWord → σ) (i : ℕ) (p y : EdgeWord) :=
  (i, c p, c (p ++ y))

-- S bounds all labels occurring inside this span at its actual position.
private def kept (R : Rules) (c : EdgeWord → σ) (A : ℕ) (p y : EdgeWord)
    (S : Finset (ℕ × σ × σ)) : Prop :=
  ∀ (E : ℕ) (l w r : EdgeWord), arm R A l E r → complete R E w →
    E ∈ (R.map Prod.fst).toFinset → y = l ++ w ++ r → tag c E (p ++ l) w ∈ S

private lemma shrink [DecidableEq σ] {S : Finset (ℕ × σ × σ)}
    (hn : ¬win R i z c) (hp : arm R i p A q) (hz : z = p ++ y ++ q)
    (hs : kept R c A p y S) (ha : arm R A u B v)
    (hy : y = u ++ x ++ v) (pos : 0 < u.length + v.length) :
    kept R c B (p ++ u) x (S.erase (tag c A p y)) := by
  intro E l w r hl hw he hx
  have h := compose ha hl
  have eq : y = (u ++ l) ++ w ++ (r ++ v) := by
    simp only [hy, hx, List.append_assoc]
  rw [Finset.mem_erase, List.append_assoc]
  refine ⟨?_, hs E _ _ _ h hw he eq⟩
  intro same
  simp only [tag, Prod.mk.injEq] at same
  obtain ⟨rfl,h₁,h₂⟩ := same
  apply hn
  refine ⟨E,p,u ++ l,w,r ++ v,q,hp,h,hw,?_,?_,h₁.symm,?_⟩
  · simp only [List.length_append]; omega
  · simp only [hz,eq,List.append_assoc]
  · rw [h₂,eq]
    simp only [List.append_assoc]

-- In the absence of a return with matching colours, each child loses
-- at least its parent's label. Binary branching gives the exponential bound.
private lemma count [DecidableEq σ] (hn : ¬win R i z c) (t : ParseTree R A y)
    (p q : EdgeWord) (S : Finset (ℕ × σ × σ)) (hp : arm R i p A q)
    (hz : z = p ++ y ++ q) (hs : kept R c A p y S) : y.length ≤ 2 ^ S.card := by
  induction t generalizing p q S with
  | leaf => exact Nat.succ_le_of_lt (by positivity)
  | @fork A B D u v hr tu tv ihl ihr =>
    obtain ⟨hl,hr'⟩ := arms hr (yieldOf tu) (yieldOf tv)
    have root : A ∈ (R.map Prod.fst).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hr,rfl⟩)
    have here := hs A [] (u ++ v) [] .refl (yieldOf (.fork hr tu tv)) root (by simp)
    rw [List.append_nil] at here
    let S' := S.erase (tag c A p (u ++ v))
    have hcard : S'.card + 1 = S.card := Finset.card_erase_add_one here
    have left := ihl (p ++ []) (v ++ q) S' (compose hp hl)
      (by simp [hz,List.append_assoc])
      (shrink hn hp hz hs hl rfl (by simpa using positive tv))
    have right := ihr (p ++ u) ([] ++ q) S' (compose hp hr')
      (by simp [hz,List.append_assoc])
      (shrink hn hp hz hs hr' (by simp) (by simpa using positive tu))
    rw [List.length_append, ← hcard, pow_succ]
    omega

private theorem pumping (R : Rules) (hn : normal R) (σ : Type) [Finite σ] :
    ∃ N : ℕ, ∀ i y, complete R i y → N < y.length → ∀ c : EdgeWord → σ, win R i y c := by
  classical
  let _ := Fintype.ofFinite σ
  let S := (R.map Prod.fst).toFinset ×ˢ (Finset.univ : Finset (σ × σ))
  refine ⟨2 ^ S.card, ?_⟩
  intro i y h hy c
  by_contra hno
  apply (not_le.mpr hy)
  apply count hno (parse hn h) [] [] S .refl (by simp)
  intro E l w r _ _ he _
  exact Finset.mem_product.mpr ⟨he,Finset.mem_univ _⟩

end ColourPump

theorem OMA.solution : OMA.R_primitive_words_not_cf_R2_H2_R1.H1 := by
  exact ColourPump.pumping
