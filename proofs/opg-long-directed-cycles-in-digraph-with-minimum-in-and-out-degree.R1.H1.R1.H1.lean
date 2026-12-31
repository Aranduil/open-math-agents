import OMAReductions.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R1_H1_R1
import Mathlib

/-! Adapted from @Qwert-ly's degree-three proof in the sibling H2.
Here the initial cycle has at least four vertices. The bound on exterior paths drops
to three, so the local cases concern at most six vertices. -/
-- Credit: @Qwert-ly

section
open Classical
open OMA.S_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree
namespace FiveArc

variable {V : Type} {R : V → V → Prop} {A B : Set V} {x y z : V} {l k : List V}

def Inside (A : Set V) (l : List V) := ∀ x ∈ l, x ∈ A
def Seg (R : V → V → Prop) (l : List V) (x y : V) :=
  l.head? = some x ∧ l.getLast? = some y ∧ l.IsChain R
def Join (R : V → V → Prop) (A : Set V) (x y : V) :=
  ∃ l, Inside A l ∧ Seg R l x y
def Simple (R : V → V → Prop) (A : Set V) (l : List V) :=
  Inside A l ∧ l.Nodup ∧ l.IsChain R
def RingPath (R : V → V → Prop) (A : Set V) (l : List V) :=
  Simple R A l ∧ ∃ x y, l.head? = some x ∧ l.getLast? = some y ∧ R y x
def Long (R : V → V → Prop) (A : Set V) :=
  ∃ l, RingPath R A l ∧ 4 ≤ l.length
def Solid (R : V → V → Prop) (A : Set V) :=
  A.Nonempty ∧ ∀ x ∈ A, ∀ y ∈ A, Join R A x y

lemma front (h : l.head? = some x) : x ∈ l := by
  cases l <;> simp_all
lemma back (h : l.getLast? = some x) : x ∈ l := by
  rw [List.getLast?_eq_getElem?] at h
  exact List.mem_of_getElem? h
lemma ends (h : l ≠ []) : ∃ a b, l.head? = some a ∧ l.getLast? = some b :=
  ⟨_, _, List.head?_eq_some_head h, List.getLast?_eq_getLast_of_ne_nil h⟩

lemma Inside.cat (h : Inside A l) (g : Inside A k) : Inside A (l ++ k) := by
  intro v hv
  exact (List.mem_append.mp hv).elim (h v) (g v)

lemma Seg.cat {w : V} (h : Seg R l x y) (g : Seg R k z w) (e : R y z) :
    Seg R (l ++ k) x w := by
  refine ⟨by simp [List.head?_append,h.1], by simp [List.getLast?_append,g.2.1],
    h.2.2.append g.2.2 ?_⟩
  simpa [h.2.1,g.1] using e

lemma unitSeg (R : V → V → Prop) (x : V) : Seg R [x] x x := by simp [Seg]
lemma unitIn (h : x ∈ A) : Inside A [x] := by simpa [Inside] using h
lemma one (R : V → V → Prop) (h : x ∈ A) : Join R A x x :=
  ⟨_, unitIn h, unitSeg R x⟩
lemma Join.left (h : Join R A x y) : x ∈ A := by
  obtain ⟨_,a,b⟩ := h
  exact a _ (front b.1)
lemma Join.right (h : Join R A x y) : y ∈ A := by
  obtain ⟨_,a,b⟩ := h
  exact a _ (back b.2.1)
lemma Join.step (h : Join R A x y) (e : R y z) (a : z ∈ A) : Join R A x z := by
  obtain ⟨_,b,c⟩ := h
  exact ⟨_,b.cat (unitIn a),c.cat (unitSeg R z) e⟩
lemma Join.pre (h : Join R A y z) (a : x ∈ A) (e : R x y) : Join R A x z := by
  obtain ⟨_,b,c⟩ := h
  exact ⟨_,(unitIn a).cat b,(unitSeg R x).cat c e⟩
lemma Join.mono (h : Join R A x y) (s : A ⊆ B) : Join R B x y := by
  obtain ⟨l,a,b⟩ := h
  exact ⟨l,fun _ t => s (a _ t),b⟩

lemma Join.pass (h : Join R A z x) (i : Inside A l) (s : Seg R l x y) :
    Join R A z y := by
  induction l generalizing x with
  | nil => simp [Seg] at s
  | cons a l ih =>
    have : a = x := by simpa using s.1
    subst a
    cases l with
    | nil =>
      have : x = y := by simpa using s.2.1
      exact this ▸ h
    | cons b l =>
      exact ih (h.step s.2.2.rel (i b (by simp))) (fun _ u => i _ (List.mem_cons_of_mem _ u))
        ⟨rfl,by simpa using s.2.1,s.2.2.tail⟩

lemma Join.tr (h : Join R A x y) (g : Join R A y z) : Join R A x z := by
  obtain ⟨_,a,b⟩ := g
  exact h.pass a b

lemma splitSeg (s : Seg R l x y) (i : Inside A l) (a : z ∈ l) :
    Join R A x z ∧ Join R A z y := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem a
  refine ⟨⟨p ++ [z],fun v hv => i v (by simp at hv ⊢; tauto),?_,by simp,?_⟩,
    ⟨z :: q,fun v hv => i v (List.mem_append_right _ hv),rfl,?_,s.2.2.right_of_append⟩⟩
  · simpa [List.head?_append] using s.1
  · have e : ((p ++ [z]) ++ q).IsChain R := by simpa using s.2.2
    exact e.left_of_append
  · simpa only [List.getLast?_append_of_ne_nil p (List.cons_ne_nil z q)] using s.2.1

lemma shorter (h : Join R A x y) : ∃ l, Inside A l ∧ Seg R l x y ∧ l.Nodup := by
  have e : ∃ n, ∃ l, Inside A l ∧ Seg R l x y ∧ l.length = n := by
    obtain ⟨l,a,b⟩ := h
    exact ⟨_,l,a,b,rfl⟩
  obtain ⟨l,a,b,c⟩ := Nat.find_spec e
  refine ⟨l,a,b,?_⟩
  have cut : ∀ p q r : List V, ∀ v, l ≠ p ++ v :: (q ++ v :: r) := by
    rintro p q r v rfl
    have d : Seg R (p ++ v :: r) x y := by
      refine ⟨by simpa [List.head?_append] using b.1,?_,?_⟩
      · have last := b.2.1
        rw [List.getLast?_append_cons,List.getLast?_cons_of_ne_nil (by simp),
          List.getLast?_append_cons] at last
        rw [List.getLast?_append_cons]
        exact last
      · obtain ⟨u,w,f⟩ := List.isChain_append.mp b.2.2
        have w' : ((v :: q) ++ v :: r).IsChain R := w
        exact u.append w'.right_of_append (by simpa using f)
    have hlen : (p ++ v :: r).length < Nat.find e := by
      rw [← c]
      simp only [List.length_append, List.length_cons]
      omega
    exact Nat.find_min e (m := (p ++ v :: r).length) hlen
      ⟨_,fun z hz => a z (by simp at hz ⊢; tauto),d,rfl⟩
  clear a b c
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.nodup_cons]
    refine ⟨fun hv => ?_, ih fun p q r w hh => cut (v :: p) q r w (by simp [hh])⟩
    obtain ⟨p,q,he⟩ := List.append_of_mem hv
    exact cut [] p q v (by simp [he])

lemma buildCycle {G : Digraph V} (c : RingPath G.Adj A l) :
    HasDirectedCycleOfLength G l.length := by
  obtain ⟨⟨_,d,h⟩,x,y,a,b,f⟩ := c
  refine ⟨l.get, List.nodup_iff_injective_get.mp d, ?_⟩
  have step := List.isChain_iff_getElem.mp h
  have hl : l ≠ [] := by intro e; simp [e] at a
  have pos : 0 < l.length := List.length_pos_iff.mpr hl
  have ha : l[0] = x := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem pos] at a
    exact Option.some.inj a
  have hb : l[l.length - 1] = y := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at b
    exact Option.some.inj b
  have rot : ∀ n (i : Fin (n+1)), (finRotate _ i).val =
      if i.val + 1 < n+1 then i.val + 1 else 0 := by
    intro n i
    rw [coe_finRotate]
    by_cases h : i = Fin.last n
    · subst i
      simp
    · have j : i.val + 1 < n+1 := by
        by_contra w
        apply h
        apply Fin.ext
        simp only [Fin.val_last]
        omega
      rw [if_neg h,if_pos j]
  have rot' : ∀ n, 0 < n → ∀ i : Fin n, (finRotate n i).val =
      if i.val + 1 < n then i.val + 1 else 0 := by
    rintro (_|n) hn
    · omega
    · exact rot n
  intro i
  simp only [List.get_eq_getElem]
  by_cases u : i.val + 1 < l.length
  · have w := rot' _ pos i
    rw [if_pos u] at w
    simpa only [w] using step i.val u
  · have w := rot' _ pos i
    rw [if_neg u] at w
    have v : i.val = l.length - 1 := by omega
    simpa only [v,w,ha,hb] using f


def Plenty (R : V → V → Prop) :=
  ∀ x (l : List V), l.length ≤ 1 → ∃ y, R y x ∧ y ∉ l

lemma plentyOf [Fintype V] [DecidableRel R]
    (h : ∀ x, 2 ≤ (Finset.univ.filter (fun y => R y x)).card) : Plenty R := by
  intro x l hl
  by_contra! a
  have t : (Finset.univ.filter (fun y => R y x)) ⊆ l.toFinset :=
    fun y hy => List.mem_toFinset.mpr (a y (Finset.mem_filter.mp hy).2)
  have := (h x).trans ((Finset.card_le_card t).trans (List.toFinset_card_le _))
  omega

lemma Simple.rev (h : Simple R A l) : Simple (flip R) A l.reverse := by
  exact ⟨fun _ a => h.1 _ (List.mem_reverse.mp a), by simpa using h.2.1,
    List.isChain_reverse.mpr h.2.2⟩
lemma noRev (h : ¬ Long R A) : ¬ Long (flip R) A := by
  rintro ⟨l,⟨p,x,y,a,b,e⟩,d⟩
  exact h ⟨l.reverse,⟨p.rev,y,x,by simpa using b,by simpa using a,e⟩,by simpa using d⟩

def MaxPath (R : V → V → Prop) (A : Set V) (l : List V) :=
  Simple R A l ∧ ∀ k, Simple R A k → k.length ≤ l.length

lemma longest [Fintype V] (R : V → V → Prop) (A : Set V) : ∃ l, MaxPath R A l := by
  let s := (Finset.range (Fintype.card V + 1)).filter
    (fun i => ∃ l, Simple R A l ∧ l.length = i)
  have m : ∀ l, Simple R A l → l.length ∈ s := by
    intro l h
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,l,h,rfl⟩
    have := Finset.card_le_univ l.toFinset
    rw [List.toFinset_card_of_nodup h.2.1] at this
    omega
  have nz : s.Nonempty := ⟨_,m [] (by simp [Simple,Inside])⟩
  obtain ⟨l,a,b⟩ := (Finset.mem_filter.mp (s.max'_mem nz)).2
  exact ⟨l,a,fun k d => by rw [b]; exact s.le_max' _ (m k d)⟩

lemma MaxPath.rev (h : MaxPath R A l) : MaxPath (flip R) A l.reverse :=
  ⟨h.1.rev,fun k a => by simpa using h.2 k.reverse a.rev⟩

lemma MaxPath.trap (h : MaxPath R A l) (a : l.head? = some x)
    (i : y ∈ A) (e : R y x) : y ∈ l := by
  by_contra f
  have w := h.2 (y :: l) ⟨by simpa [Inside,i] using h.1.1,
    List.nodup_cons.mpr ⟨f,h.1.2.1⟩,h.1.2.2.cons (by simpa [a] using e)⟩
  simp at w

lemma escape [Inhabited V] (o : ∀ u v, R u v → ¬ R v u) (d : Plenty R)
    (h : MaxPath R A l) (a : l.head? = some x) (no : ¬ Long R A) :
    ∃ y, R y x ∧ y ∉ A := by
  obtain ⟨y,e,m⟩ := d x [l[2]?.getD default] (by simp)
  refine ⟨y,e,fun i => ?_⟩
  obtain ⟨p,q,rfl⟩ := List.append_of_mem (h.trap a i e)
  have s : ((p ++ [y]) ++ q).IsChain R := by simpa using h.1.2.2
  have w : (p ++ [y]).head? = some x := by simpa [List.head?_append] using a
  have u : 2 ≤ p.length := by
    rcases p with _ | ⟨z,_ | ⟨t,p⟩⟩
    · simp at w
      subst y
      exact (o _ _ e e).elim
    · simp at w
      subst z
      exact (o _ _ e s.left_of_append.rel).elim
    · simp
  have v : p.length < 3 := by
    by_contra! g
    have b : ((p ++ [y]) ++ q).Nodup := by simpa using h.1.2.1
    exact no ⟨_,⟨⟨fun z hz => h.1.1 z (by simp at hz ⊢; tauto),
      (List.nodup_append'.mp b).1,s.left_of_append⟩,x,y,w,by simp,e⟩,by simp; omega⟩
  have w' : (p ++ y :: q)[p.length]? = some y := by
    rw [List.getElem?_append_right le_rfl]; simp
  have b : p.length = 2 := by omega
  rw [b] at w'
  simp [w'] at m

lemma firstLong [Fintype V] [Inhabited V] (o : ∀ u v, R u v → ¬ R v u)
    (d : Plenty R) : Long R Set.univ := by
  obtain ⟨l,h⟩ := longest R Set.univ
  have p := h.2 [default] (by simp [Simple,Inside])
  obtain ⟨x,y,a,_⟩ := ends (List.length_pos_iff.mp p)
  by_contra e
  obtain ⟨_,_,m⟩ := escape o d h a e
  exact m trivial

def Entry (R : V → V → Prop) (B : Set V) (x : V) := ∃ u, u ∉ B ∧ R u x
def Ear (R : V → V → Prop) (B : Set V) (l : List V) :=
  Simple R B l ∧ ∃ x y, l.head? = some x ∧ l.getLast? = some y ∧
    Entry R B x ∧ Entry (flip R) B y
def Off (B : Set V) (l : List V) : Set V := {x | x ∈ B ∧ x ∉ l}

structure Core (R : V → V → Prop) (B : Set V) : Prop where
  ori : ∀ u v, R u v → ¬ R v u
  din : Plenty R
  dout : Plenty (flip R)
  near : ∀ x ∈ B, (∃ y ∈ B, R y x) ∧ (∃ y ∈ B, R x y)
  big : Long R B
  someEar : ∃ l, Ear R B l
  hit : ∀ l, Ear R B l → ¬ Long R (Off B l)
  limit : ∀ l, RingPath R B l → l.length ≤ 4
  cap : ∀ l, Ear R B l → l.length ≤ 3
  tight : ∀ l x y u v, Simple R B l → l.head? = some x → l.getLast? = some y →
    u ∉ B → v ∉ B → R u x → R y v → l.length = 3 → u = v

lemma chainAll (s : ∀ x y, Relation.ReflTransGen R x y) (x y : V) :
    Join R Set.univ x y := by
  have w := s x y
  induction w with
  | refl => exact one _ trivial
  | tail _ e ih => exact ih.step e trivial

lemma cross {A : Set V} (s : ∀ x y, Relation.ReflTransGen R x y)
    (i : x ∈ A) (j : y ∉ A) : ∃ u ∈ A, ∃ v ∉ A, R u v := by
  by_contra! h
  apply j
  have w := s x y
  clear j
  induction w with
  | refl => exact i
  | tail _ e ih =>
    by_contra b
    exact h _ ih _ b e

lemma firstEdge (h : Join R A x y) (ne : x ≠ y) :
    (∃ v ∈ A, R x v ∧ Join R A v y) ∧ (∃ u ∈ A, R u y ∧ Join R A x u) := by
  obtain ⟨l,a,b⟩ := h
  constructor
  · rcases l with _ | ⟨z,_ | ⟨v,k⟩⟩
    · simp [Seg] at b
    · simp [Seg] at b
      exact (ne (b.1.symm.trans b.2)).elim
    · have : z = x := by simpa using b.1
      subst z
      exact ⟨v,a _ (by simp),b.2.2.rel,(splitSeg b a (show v ∈ x :: v :: k by simp)).2⟩
  · induction l using List.reverseRecOn with
    | nil => simp [Seg] at b
    | append_singleton l z =>
      have : z = y := by simpa using b.2.1
      subst z
      by_cases w : l = []
      · simp [w,Seg] at b
        exact (ne b.symm).elim
      obtain ⟨v,u,hv,hu⟩ := ends w
      refine ⟨u,a _ (List.mem_append_left _ (back hu)),?_,⟨l,fun _ m => a _ (List.mem_append_left _ m),
        by have hh := b.1; simp [List.head?_append,hv] at hh; exact hv.trans (congrArg some hh),hu,b.2.2.left_of_append⟩⟩
      exact (List.isChain_append.mp b.2.2).2.2 u hu y rfl


lemma Join.rev (h : Join R A x y) : Join (flip R) A y x := by
  obtain ⟨l,a,b⟩ := h
  exact ⟨l.reverse,fun _ i => a _ (List.mem_reverse.mp i),by simpa using b.2.1,
    by simpa using b.1,List.isChain_reverse.mpr b.2.2⟩

def ClassOf (R : V → V → Prop) (A : Set V) (x : V) : Set V :=
  {y | Join R A x y ∧ Join R A y x}
lemma classSolid (i : x ∈ A) : Solid R (ClassOf R A x) := by
  refine ⟨⟨x,one _ i,one _ i⟩,?_⟩
  rintro y ⟨byx,b⟩ z ⟨c,bzx⟩
  obtain ⟨l,a,h⟩ := b
  obtain ⟨k,d,g⟩ := c
  have u : Join R (ClassOf R A x) y x := by
    refine ⟨l,fun v m => ?_,h⟩
    obtain ⟨s,t⟩ := splitSeg h a m
    exact ⟨(show Join R A x y from by assumption).tr s,t⟩
  apply u.tr
  refine ⟨k,fun v m => ?_,g⟩
  obtain ⟨s,t⟩ := splitSeg g d m
  exact ⟨s,t.tr (by assumption)⟩

lemma bypass {S : Set V} (a : x ∈ S) (hs : Solid R S)
    (all : ∀ z, Join R Set.univ x z)
    (sub : ∀ z ∈ B, Join R Sᶜ y z) (no : ¬ Join R Sᶜ y z) :
    Join R Bᶜ x z := by
  have sb : S ⊆ Bᶜ := fun u i j => (sub u j).right i
  have move : ∀ v, Join R Set.univ x v → Join R Sᶜ y v ∨ Join R Bᶜ x v := by
    intro v w
    obtain ⟨l,d,h⟩ := w
    suffices ∀ p q, Seg R l p q → (Join R Sᶜ y p ∨ Join R Bᶜ x p) →
        Join R Sᶜ y q ∨ Join R Bᶜ x q from this _ _ h (.inr (one R (sb a)))
    clear d h
    induction l with
    | nil => simp [Seg]
    | cons u l ih =>
      intro p q s f
      have : u = p := by simpa using s.1
      subst u
      cases l with
      | nil =>
        have : p = q := by simpa using s.2.1
        exact this ▸ f
      | cons w l =>
        apply ih w q ⟨rfl,by simpa using s.2.1,s.2.2.tail⟩
        by_cases i : w ∈ S
        · exact .inr ((hs.2 x a w i).mono sb)
        by_cases j : w ∈ B
        · exact .inl (sub w j)
        exact f.imp (fun b => b.step s.2.2.rel i) (fun b => b.step s.2.2.rel j)
  exact (move z (all z)).resolve_left no

lemma makeCore [Fintype V] [Inhabited V] (n : 5 ≤ Fintype.card V)
    (o : ∀ u v, R u v → ¬ R v u) (d : Plenty R) (f : Plenty (flip R))
    (s : ∀ x y, Relation.ReflTransGen R x y)
    (lim : ∀ l, RingPath R Set.univ l → l.length ≤ 4) : ∃ B, Core R B := by
  let good : Set (Set V) := {S | Solid R S ∧ Long R Sᶜ}
  have nz : good.Nonempty := by
    obtain ⟨l,h,b⟩ := firstLong o d
    have z := lim l h
    obtain ⟨u,hu⟩ : ∃ u, u ∉ l := by
      by_contra! w
      have e : Finset.univ ⊆ l.toFinset := fun v _ => List.mem_toFinset.mpr (w v)
      have g := (Finset.card_le_card e).trans (List.toFinset_card_le _)
      rw [Finset.card_univ] at g
      omega
    refine ⟨{u},⟨⟨u,rfl⟩,?_⟩,l,⟨⟨?_,h.1.2⟩,h.2⟩,b⟩
    · intro v hv w hw
      change v = u at hv
      change w = u at hw
      subst v w
      exact one R rfl
    · intro v hv he
      exact hu ((show v = u from he) ▸ hv)
  obtain ⟨S,⟨hs,l,c,len⟩,maxi⟩ := (Set.toFinite good).exists_maximal nz
  obtain ⟨a,ha⟩ := hs.1
  obtain ⟨⟨il,nd,ch⟩,x,y,hx,hy,edge⟩ := c
  have ix := il x (front hx)
  let B := ClassOf R Sᶜ x
  have so : Solid R B := classSolid ix
  have inB : Inside B l := by
    intro v m
    obtain ⟨p,q⟩ := splitSeg (R:=R) (x:=x) (y:=y) ⟨hx,hy,ch⟩ il m
    exact ⟨p,q.step edge ix⟩
  have bs : B ⊆ Sᶜ := fun _ t => t.1.right
  have sb : S ⊆ Bᶜ := fun _ i j => bs j i
  have go : ∀ u v, u ∈ B → v ∉ B → R v u → Join R Bᶜ a v := by
    intro u v i j e
    apply bypass (B:=B) ha hs (chainAll s a) (y:=x) (fun _ t => t.1)
    intro w
    exact j ⟨w,i.2.pre w.right e⟩
  have ret : ∀ u v, u ∈ B → v ∉ B → R u v → Join R Bᶜ v a := by
    intro u v i j e
    have sr : Solid (flip R) S := ⟨hs.1,fun p hp q hq => (hs.2 q hq p hp).rev⟩
    apply Join.rev (R:=flip R)
    apply bypass (B:=B) ha sr (fun z => (chainAll s z a).rev) (y:=x) (fun _ t => t.2.rev)
    intro w
    exact j ⟨i.1.step e w.right,w.rev⟩
  have cap : ∀ k u v p q, Simple R B k → k.head? = some u → k.getLast? = some v →
      p ∉ B → q ∉ B → R p u → R v q → k.length ≤ 3 ∧ (k.length = 3 → p = q) := by
    intro k u v p q h i j ip iq b e
    obtain ⟨m,g,r,t⟩ := shorter ((ret v q (h.1 _ (back j)) iq e).tr
      (go u p (h.1 _ (front i)) ip b))
    have dis : List.Disjoint k m := fun _ w z => g _ z (h.1 _ w)
    have w := lim (k ++ m) ⟨⟨fun _ _ => trivial,List.nodup_append'.mpr ⟨h.2.1,t,dis⟩,
      ((show Seg R k u v from ⟨i,j,h.2.2⟩).cat r e).2.2⟩,u,p,
      by simp [List.head?_append,i],by simp [List.getLast?_append,r.2.1],b⟩
    rw [List.length_append] at w
    have pos := List.length_pos_of_mem (front r.1)
    refine ⟨by omega,fun eq => ?_⟩
    obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp (show m.length = 1 by omega)
    subst m
    simp [Seg] at r
    exact r.2.symm.trans r.1
  have xy : x ≠ y := by rintro rfl; exact o _ _ edge edge
  refine ⟨B,o,d,f,?_,⟨l,⟨⟨inB,nd,ch⟩,x,y,hx,hy,edge⟩,len⟩,?_,?_,?_,?_,?_⟩
  · intro z iz
    obtain ⟨w,iw,ne⟩ : ∃ w ∈ B, z ≠ w := by
      by_cases h : z = x
      · exact ⟨y,inB _ (back hy),h.symm ▸ xy⟩
      · exact ⟨x,inB _ (front hx),h⟩
    obtain ⟨v,iv,b,_⟩ := (firstEdge (so.2 z iz w iw) ne).1
    obtain ⟨u,iu,e,_⟩ := (firstEdge (so.2 w iw z iz) ne.symm).2
    exact ⟨⟨u,iu,e⟩,v,iv,b⟩
  · have i := inB _ (front hx)
    obtain ⟨u,iu,v,iv,b⟩ := cross (A:=Bᶜ) s (sb ha) (show x ∉ Bᶜ from fun h => h i)
    obtain ⟨w,iw,z,iz,e⟩ := cross s i (sb ha)
    have j : v ∈ B := by simpa using iv
    obtain ⟨k,g,r,t⟩ := shorter (so.2 v j w iw)
    exact ⟨k,⟨g,t,r.2.2⟩,v,w,r.1,r.2.1,⟨u,iu,b⟩,z,iz,e⟩
  · rintro k ⟨h,u,v,i,j,⟨p,ip,b⟩,q,iq,e⟩ ⟨m,⟨⟨im,dm,cm⟩,close⟩,lm⟩
    let D : Set V := {z | z ∉ m}
    have sub : Bᶜ ⊆ D := fun z iz zm => iz (im _ zm).1
    have aa := sub (sb ha)
    let T := ClassOf R D a
    have st : S ⊆ T := fun z iz => ⟨(hs.2 a ha z iz).mono (sb.trans sub),
      (hs.2 z iz a ha).mono (sb.trans sub)⟩
    have g : T ∈ good := ⟨classSolid aa,m,⟨⟨fun z zm t => t.1.right zm,dm,cm⟩,close⟩,lm⟩
    have iu := h.1 _ (front i)
    have ik : Inside D k := fun z zk zm => (im _ zm).2 zk
    have ut : u ∈ T := ⟨((go u p iu ip b).mono sub).step b (ik _ (front i)),
      (show Join R D u v from ⟨k,ik,i,j,h.2.2⟩).tr
        (((ret v q (h.1 _ (back j)) iq e).mono sub).pre (ik _ (back j)) e)⟩
    exact bs iu (maxi g st ut)
  · rintro k ⟨h,w⟩
    exact lim k ⟨⟨fun _ _ => trivial,h.2⟩,w⟩
  · rintro k ⟨h,u,v,i,j,⟨p,ip,b⟩,q,iq,e⟩
    exact (cap k u v p q h i j ip iq b e).1
  · intro k u v p q h i j ip iq b e
    exact (cap k u v p q h i j ip iq b e).2


def Stem (R : V → V → Prop) (B : Set V) (p : List V) (x : V) (l : List V) :=
  l.Nodup ∧ l ⊆ p ∧ (l ++ [x]).IsChain R ∧ ∃ a, (l ++ [x]).head? = some a ∧ Entry R B a

lemma stem (e : Ear R B l) (b : R y x) (m : y ∉ Off B l) : ∃ k, Stem R B l x k := by
  by_cases w : y ∈ l
  · obtain ⟨p,q,rfl⟩ := List.append_of_mem w
    have a : Simple R B ((p ++ [y]) ++ q) := by simpa using e.1
    obtain ⟨u,v,i,_,g,_⟩ := e.2
    refine ⟨p ++ [y],(List.nodup_append'.mp a.2.1).1,?_,
      a.2.2.left_of_append.append (List.isChain_singleton _) (by simpa using b),
      u,by simpa [List.head?_append] using i,g⟩
    intro z hz
    simp at hz ⊢
    tauto
  · exact ⟨[],by simp,by simp,by simp,x,rfl,y,fun t => m ⟨t,w⟩,b⟩

lemma Ear.rev (e : Ear R B l) : Ear (flip R) B l.reverse := by
  obtain ⟨a,b,i,j,f,g⟩ := e.2
  exact ⟨e.1.rev,b,a,by simpa using j,by simpa using i,g,f⟩

lemma wide [Inhabited V] (c : Core R B) (p : Ear R B l) (h : MaxPath R (Off B l) k) :
    k.length ≤ 3 := by
  by_contra! w
  obtain ⟨a,b,i,j⟩ := ends (List.length_pos_iff.mp (by omega : 0 < k.length))
  obtain ⟨u,d,g⟩ := escape c.ori c.din h i (c.hit l p)
  obtain ⟨v,f,t⟩ := escape (R:=flip R) (fun x y => c.ori y x) c.dout h.rev
    (by simpa using j : k.reverse.head? = some b) (noRev (c.hit l p))
  obtain ⟨s,nds,ss,cs,x,hx,ex⟩ := stem p d g
  obtain ⟨r,ndr,sr,cr,y,hy,ey⟩ := stem p.rev f
    (show v ∉ Off B l.reverse by simpa [Off] using t)
  let m := r.reverse
  have sm : m ⊆ l := fun z zt => List.mem_reverse.mp (sr (List.mem_reverse.mp zt))
  have cm : (b :: m).IsChain R := by
    have : (r ++ [b]).reverse.IsChain R := List.isChain_reverse.mpr cr
    simpa [m] using this
  have ly : (b :: m).getLast? = some y := by
    have h1 : b :: m = (r ++ [b]).reverse := by simp [m]
    rw [h1, List.getLast?_reverse]
    exact hy
  have u1 : (s ++ k).IsChain R := by
    obtain ⟨h1,_,h2⟩ := List.isChain_append.mp cs
    exact h1.append h.1.2.2 (by simpa [i] using h2)
  have u2 : ((s ++ k) ++ m).IsChain R :=
    u1.append cm.tail (by
      intro t ht z hz
      have : b = t := by simpa [List.getLast?_append,j] using ht
      subst t
      exact cm.rel_head? hz)
  have sub : Inside B k := fun z hz => (h.1.1 z hz).1
  have ad : List.Disjoint s k := fun z zs zk => (h.1.1 z zk).2 (ss zs)
  have bd : List.Disjoint k m := fun z zk zm => (h.1.1 z zk).2 (sm zm)
  by_cases no : List.Disjoint s m
  · have ne : (s ++ k ++ m).Nodup := List.nodup_append'.mpr
      ⟨List.nodup_append'.mpr ⟨nds,h.1.2.1,ad⟩,by simpa [m] using ndr,
        fun z zz => (List.mem_append.mp zz).elim (fun hs => no hs) (fun hk => bd hk)⟩
    have lim := c.cap _ ⟨⟨Inside.cat (Inside.cat (fun z hz => p.1.1 z (ss hz)) sub)
      (fun z hz => p.1.1 z (sm hz)),ne,u2⟩,x,y,
      by simpa [List.head?_append,i] using hx,
      by simpa only [List.getLast?_append,j,Option.some_or,List.getLast?_singleton] using
        (show ([b] ++ m).getLast? = some y from ly),ex,ey⟩
    simp only [List.length_append] at lim
    omega
  · unfold List.Disjoint at no
    push Not at no
    obtain ⟨z,zs,zm⟩ := no
    have ns : s ≠ [] := by rintro rfl; simp at zs
    have nm : m ≠ [] := by intro eq; simp [eq] at zm
    obtain ⟨u0,u1,ua,ub⟩ := ends ns
    obtain ⟨v0,v1,va,vb⟩ := ends nm
    let D : Set V := {z | z ∈ l}
    have l1 := (splitSeg (A:=D) (R:=R) (x:=u0) (y:=u1)
      (l:=s) ⟨ua,ub,cs.left_of_append⟩ (fun _ hz => ss hz) zs).2
    have l2 := (splitSeg (A:=D) (R:=R) (x:=v0) (y:=v1)
      (l:=m) ⟨va,vb,cm.tail⟩ (fun _ hz => sm hz) zm.1).1
    obtain ⟨q,aq,bq,nq⟩ := shorter (l2.tr l1)
    have arc : R b v0 := cm.rel_head? va
    have arc' : R u1 a := (List.isChain_append.mp cs).2.2 _ ub _ rfl
    have zq := (show Seg R k a b from ⟨i,j,h.1.2.2⟩).cat bq arc
    have lim := c.limit (k ++ q) ⟨⟨sub.cat (fun z hz => p.1.1 z (aq z hz)),
      List.nodup_append'.mpr ⟨h.1.2.1,nq,fun z zk zq => (h.1.1 z zk).2 (aq z zq)⟩,
      zq.2.2⟩,a,u1,zq.1,zq.2.1,arc'⟩
    have := List.length_pos_of_mem (front bq.1)
    rw [List.length_append] at lim
    omega


-- Finite implications used by the local path arguments.
abbrev Ix := List ℕ
def fstI (q : Ix) := q.head?.getD 0
def lstI (q : Ix) := q.getLast?.getD 0
def Valid (n : ℕ) (q : Ix) : Prop := q ≠ [] ∧ q.Nodup ∧ ∀ i ∈ q, i < n
instance (n : ℕ) (q : Ix) : Decidable (Valid n q) := by unfold Valid; infer_instance

def Follow (g : ℕ → ℕ → Prop) : Ix → Prop → Prop
  | a :: b :: q, T => g a b → Follow g (b :: q) T
  | _, T => T
def Through (g : ℕ → ℕ → Prop) (e f : ℕ → Prop) (q : Ix) (T : Prop) :=
  e (fstI q) → Follow g q (f (lstI q) → T)
def Block (P : ℕ → Prop) (ex : Ix) : Ix → Prop
  | [] => False
  | i :: l => if i ∈ ex then Block P ex l else (¬ P i) → Block P ex l
def maybeEar (g : ℕ → ℕ → Prop) (e f : ℕ → Prop) (q : Ix) (T : Prop) :=
  if q = [] then T else Through g e f q T
def side (q : Ix) (d : ℕ) := if d = 0 then fstI q else lstI q
def incident {α : Type} (g : α → α → Prop) (x : α) (d : ℕ) :=
  if d = 0 then fun i => g i x else fun i => g x i
def tag (e f : ℕ → Prop) (x d : ℕ) := if d = 0 then e x else f x
def Forbidden (m n : ℕ) : Prop :=
  3 < n ∨ (m ≠ 0 ∧ n = 1)
instance (m n : ℕ) : Decidable (Forbidden m n) := by unfold Forbidden; infer_instance

def TestD (t r : ℕ) (q s : Ix) (_d : ℕ) (ex _l : Ix) : Prop :=
  Valid (r+t) q ∧
  ((s = [] ∧ t ≠ 0 ∧ ((q.length = r ∧ ∀ i ∈ q, i < r) ∨ r = 0)) ∨
    (Valid (r+t) s ∧ (∀ i ∈ q, i ∉ s) ∧
      ((t = 0 ∧ s.length = 1 ∧ q.length = 3) ∨
       (t = 3 ∧ r = 1 ∧ s.length = 3 ∧ q.length = 1)))) ∧
  (ex.length = 0 ∨ ex.length = 1)
instance (t r : ℕ) (q s : Ix) (d : ℕ) (ex l : Ix) : Decidable (TestD t r q s d ex l) := by
  unfold TestD
  infer_instance

def Miss (g : ℕ → ℕ → Prop) (e f : ℕ → Prop) (n : ℕ)
    (q s : Ix) (d : ℕ) (ex _l : Ix) :=
  let T := Block (incident g (side q d) d) ex (List.range n)
  maybeEar g e f s (Follow g q
    (if ex.length = 1 then (¬ tag e f (side q d) d) → T else T))
structure Rules (t r m : ℕ) (g : ℕ → ℕ → Prop) (e f : ℕ → Prop) : Prop where
  o : ∀ i j, g i j → g j i → False
  a : ∀ l, Valid (r+t) l ∧ Forbidden m l.length → Through g e f l False
  j : ∀ l, (t = 3 ∧ r ≤ 2) ∧ Valid r l → Through g e f l False
  c : ∀ l, Valid (r+t) l ∧ (5 ≤ l.length ∨ (t ≠ 0 ∧ 4 ≤ l.length ∧ ∀ i ∈ l, i < r)) →
    Follow g l (g (lstI l) (fstI l) → False)
  d : ∀ q s w ex l, TestD t r q s w ex l → Miss g e f (r+t) q s w ex l
  h : ∀ l k q, Valid (r+t) l ∧ Valid (r+t) k ∧ Valid (r+t) q ∧
    l.length = 3 ∧ k.length = 3 ∧ q.length = 3 ∧
    fstI l = fstI k ∧ lstI l = lstI q ∧ lstI k = fstI q →
    Through g e f l (Through g e f k (Through g e f q False))

def TestJ (t r : ℕ) := t = 3 ∧ r ≤ 2
instance (t r : ℕ) : Decidable (TestJ t r) := by unfold TestJ; infer_instance

-- Only enable the disjoint ear rule after proving the preceding length bound.
structure Setup (R : V → V → Prop) (B : Set V) (t r m : ℕ) (v : ℕ → V) : Prop where
  core : Core R B
  mem : ∀ i, i < r+t → v i ∈ B
  inj : ∀ i, i < r+t → ∀ j, j < r+t → v i = v j → i = j
  ban : ∀ l, Ear R B l → ¬ Forbidden m l.length
  apart : TestJ t r → ∀ l, Valid r l → ¬ Ear R B (l.map v)
  small : t ≠ 0 → ∀ l, Valid r l → 4 ≤ l.length → ¬ RingPath R B (l.map v)
  cover : ∀ q s, Valid (r+t) q →
    ((s = [] ∧ t ≠ 0 ∧ ((q.length = r ∧ ∀ i ∈ q, i < r) ∨ r = 0)) ∨
    (Valid (r+t) s ∧ (∀ i ∈ q, i ∉ s) ∧
      ((t = 0 ∧ s.length = 1 ∧ q.length = 3) ∨
       (t = 3 ∧ r = 1 ∧ s.length = 3 ∧ q.length = 1)))) →
    (s ≠ [] → Ear R B (s.map v)) → (q.map v).IsChain R →
    ∀ x ∈ B, (R x (v (fstI q)) ∨ R (v (lstI q)) x) → ∃ i, i < r+t ∧ v i = x

variable {t r m : ℕ} {v : ℕ → V} {q s : Ix} {T : Prop}
abbrev arcs (R : V → V → Prop) (v : ℕ → V) := fun i j => R (v i) (v j)
abbrev ins (R : V → V → Prop) (B : Set V) (v : ℕ → V) := fun i => Entry R B (v i)
lemma follow (h : (q.map v).IsChain R → T) : Follow (arcs R v) q T := by
  induction q with
  | nil => exact h (by simp)
  | cons a q ih =>
    cases q with
    | nil => exact h (by simp)
    | cons b q =>
      intro e
      exact ih (fun w => h (List.IsChain.cons_cons e w))

lemma takeSteps (h : (q.map v).IsChain R) (a : Follow (arcs R v) q T) : T := by
  induction q with
  | nil => exact a
  | cons x q ih =>
    cases q with
    | nil => exact a
    | cons y q => exact ih h.tail (a h.rel)

lemma hdMap (v : ℕ → V) (a : q ≠ []) : (q.map v).head? = some (v (fstI q)) := by
  cases q <;> simp_all [fstI]
lemma tlMap (v : ℕ → V) (a : q ≠ []) : (q.map v).getLast? = some (v (lstI q)) := by
  obtain ⟨_,_,_,h⟩ := ends a
  simp [lstI,List.getLast?_map,h]

lemma Setup.basic (u : Setup R B t r m v) (a : Valid (r+t) q) (h : (q.map v).IsChain R) :
    Simple R B (q.map v) := by
  refine ⟨?_,(List.nodup_map_iff_inj_on a.2.1).mpr ?_,h⟩
  · intro x hx
    obtain ⟨i,b,rfl⟩ := List.mem_map.mp hx
    exact u.mem i (a.2.2 i b)
  · intro i hi j hj
    exact u.inj i (a.2.2 _ hi) j (a.2.2 _ hj)

lemma Setup.thru (u : Setup R B t r m v) (a : Valid (r+t) q)
    (h : Ear R B (q.map v) → T) :
    Through (arcs R v) (ins R B v) (ins (flip R) B v) q T := by
  intro e
  apply follow
  intro w f
  exact h ⟨u.basic a w,_,_,hdMap v a.1,tlMap v a.1,e,f⟩

lemma earData (a : q ≠ []) (h : Ear R B (q.map v)) :
    Entry R B (v (fstI q)) ∧ Entry (flip R) B (v (lstI q)) := by
  obtain ⟨x,y,i,j,e,f⟩ := h.2
  rw [hdMap v a] at i
  rw [tlMap v a] at j
  cases i
  cases j
  exact ⟨e,f⟩

lemma blocked {P : ℕ → Prop} {ex : Ix} (h : ∃ i ∈ q, i ∉ ex ∧ P i) :
    Block P ex q := by
  induction q with
  | nil => simp at h
  | cons a q ih =>
    obtain ⟨i,hi,b,c⟩ := h
    rw [Block]
    split
    · exact ih ⟨i,(List.mem_cons.mp hi).resolve_left (by intro w; subst i; contradiction),b,c⟩
    · intro w
      exact ih ⟨i,(List.mem_cons.mp hi).resolve_left (by intro eq; subst i; contradiction),b,c⟩

lemma Setup.degree (u : Setup R B t r m v) {ex p : Ix} {w : ℕ}
    (test : TestD t r q s w ex p) :
    Miss (arcs R v) (ins R B v) (ins (flip R) B v) (r+t) q s w ex p := by
  obtain ⟨a,b,d⟩ := test
  let x := v (side q w)
  have ix : x ∈ B := by
    have a1 : fstI q ∈ q := front (by simpa using hdMap id a.1)
    have a2 : lstI q ∈ q := back (by simpa using tlMap id a.1)
    exact u.mem (side q w) (a.2.2 _ (by unfold side; split <;> assumption))
  simp only [Miss,maybeEar]
  suffices ∀ h : s ≠ [] → Ear R B (s.map v), Follow (arcs R v) q
      (if ex.length = 1 then (¬ tag (ins R B v) (ins (flip R) B v) (side q w) w) →
        Block (incident (arcs R v) (side q w) w) ex (List.range (r+t))
       else Block (incident (arcs R v) (side q w) w) ex (List.range (r+t))) by
    split
    · exact this (fun j => (j (by assumption)).elim)
    · rename_i ns
      apply u.thru (b.resolve_left (fun z => ns z.1)).1
      exact fun h => this (fun _ => h)
  intro h
  apply follow
  intro ch
  have finish : (∃ y ∈ B, incident R x w y ∧ y ∉ ex.map v) →
      Block (incident (arcs R v) (side q w) w) ex (List.range (r+t)) := by
    rintro ⟨y,iy,e,f⟩
    obtain ⟨i,g,rfl⟩ := u.cover q s a b h ch y iy (by
      by_cases g : w = 0
      · exact Or.inl (by simpa [incident,x,side,g] using e)
      · exact Or.inr (by simpa [incident,x,side,g] using e))
    apply blocked
    exact ⟨i,List.mem_range.mpr g,fun k => f (List.mem_map_of_mem k),
      by by_cases hh : w = 0 <;> simpa [incident,arcs,x,hh] using e⟩
  split
  · rename_i hl
    intro no
    apply finish
    have sz : (ex.map v).length ≤ 1 := by simp [hl]
    by_cases g : w = 0
    · obtain ⟨y,e,f⟩ := u.core.din x _ sz
      exact ⟨y,by by_contra hy; exact no (by simpa [tag,g,ins,x] using (show Entry R B x from ⟨y,hy,e⟩)),
        by simpa [incident,g] using e,f⟩
    · obtain ⟨y,e,f⟩ := u.core.dout x _ sz
      exact ⟨y,by by_contra hy; exact no (by simpa [tag,g,ins,x] using (show Entry (flip R) B x from ⟨y,hy,e⟩)),
        by simpa [incident,g,flip] using e,f⟩
  · apply finish
    have hz : ex.length = 0 := by omega
    have emp := List.length_eq_zero_iff.mp hz
    by_cases g : w = 0
    · simpa [emp,incident,g] using (u.core.near x ix).1
    · simpa [emp,incident,g] using (u.core.near x ix).2


lemma Setup.rules (u : Setup R B t r m v) :
    Rules t r m (arcs R v) (ins R B v) (ins (flip R) B v) := by
  refine ⟨fun i j => u.core.ori _ _,?_,?_,?_,fun _ _ _ _ _ h => u.degree h,?_⟩
  · rintro l ⟨a,b⟩
    exact u.thru a (fun h => u.ban _ h (by simpa using b))
  · rintro l ⟨a,b⟩
    exact u.thru ⟨b.1,b.2.1,fun i hi => (b.2.2 _ hi).trans_le (Nat.le_add_right _ _)⟩
      (u.apart a _ b)
  · rintro l ⟨a,b⟩
    apply follow
    intro w z
    have h : RingPath R B (l.map v) :=
      ⟨u.basic a w,_,_,hdMap v a.1,tlMap v a.1,z⟩
    rcases b with b|⟨i,j,k⟩
    · have := u.core.limit _ h
      simp only [List.length_map] at this
      omega
    · exact u.small i _ ⟨a.1,a.2.1,k⟩ j h
  · rintro l k q ⟨a,b,c,d,e,f,ab,ac,bc⟩
    apply u.thru a
    intro al
    apply u.thru b
    intro ak
    apply u.thru c
    intro aq
    obtain ⟨⟨x,ix,ex⟩,y,iy,ey⟩ := earData a.1 al
    obtain ⟨z,iz,ez⟩ := (earData b.1 ak).2
    obtain ⟨w,iw,ew⟩ := (earData c.1 aq).1
    have xy := u.core.tight _ _ _ _ _ al.1 (hdMap v a.1) (tlMap v a.1) ix iy ex ey
      (by simpa using d)
    rw [ab] at ex
    have xz := u.core.tight _ _ _ _ _ ak.1 (hdMap v b.1) (tlMap v b.1) ix iz ex ez
      (by simpa using e)
    change R (v (lstI l)) y at ey
    rw [ac] at ey
    have wy := u.core.tight _ _ _ _ _ aq.1 (hdMap v c.1) (tlMap v c.1) iw iy ew ey
      (by simpa using f)
    have wz := wy.trans (xy.symm.trans xz)
    rw [wz,← bc] at ew
    exact u.core.ori _ _ ew ez

def row (r t : ℕ) := (List.range t).map (r + ·)
def Start (t r : ℕ) (g : ℕ → ℕ → Prop) (e f : ℕ → Prop) :=
  if t = 0 then Follow g (List.range r) (g (r-1) 0 → e 0 → f 0 → False)
  else Through g e f (row r t) (Follow g (List.range r) False)

private theorem bc {p : Prop} (h : (¬ p) → False) : p := Classical.byContradiction h
lemma splitP (p : Prop) (a : p → False) (b : (¬ p) → False) : False := b a

section
variable {g : ℕ → ℕ → Prop} {e f : ℕ → Prop}

private theorem case04 (H : Rules 0 4 0 g e f) : Start 0 4 g e f :=
  fun v2 v13 v24 v31 v101 v111 =>
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  let u22 : ¬ g 2 1 := fun v22 => (H.o 1 2) v13 v22;
  let u23 : ¬ g 2 2 := fun v23 => (H.o 2 2) v23 v23;
  let u33 : ¬ g 3 2 := fun v33 => (H.o 2 3) v24 v33;
  let u102 : ¬ e 1 := fun v102 => (H.a [1,2,3,0] (by decide)) v102 v13 v24 v31 v111;
  let v32 : g 3 1 := bc (fun u32 => (H.d [1,2,3] [0] 0 [0] [] (by decide)) v101 v111 v13 v24 u102 u12 u22 u32);
  let u14 : ¬ g 1 3 := fun v14 => (H.o 1 3) v14 v32;
  let v112 : f 1 := bc (fun u112 => (H.d [2,3,1] [0] 1 [2] [] (by decide)) v101 v111 v24 v32 u112 u11 u12 u14);
  let u3 : ¬ g 0 2 := fun v3 => (H.a [0,2,3,1] (by decide)) v101 v3 v24 v32 v112;
  let u103 : ¬ e 2 := fun v103 => (H.a [2,3,0,1] (by decide)) v103 v24 v31 v2 v112;
  (H.d [2,3,1] [0] 0 [1] [] (by decide)) v101 v111 v24 v32 u103 u3 u23 u33

private theorem case23 (H : Rules 2 3 1 g e f) : Start 2 3 g e f :=
  fun v104 v35 v115 v2 v13 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  let u22 : ¬ g 2 1 := fun v22 => (H.o 1 2) v13 v22;
  let u23 : ¬ g 2 2 := fun v23 => (H.o 2 2) v23 v23;
  splitP (g 3 0) (fun v31 =>
  let u4 : ¬ g 0 3 := fun v4 => (H.o 0 3) v4 v31;
  let u113 : ¬ f 2 := fun v113 => (H.a [3,0,1,2] (by decide)) v104 v31 v2 v13 v113;
  let u25 : ¬ g 2 4 := fun v25 => (H.a [3,0,1,2,4] (by decide)) v104 v31 v2 v13 v25 v115;
  let v24 : g 2 3 := bc (fun u24 => (H.d [0,1,2] [] 1 [0] [] (by decide)) v2 v13 u113 u22 u23 u24 u25);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2] [] 1 [3] [] (by decide)) v2 v13 u113 u21 u22 u23 u25);
  let u102 : ¬ e 1 := fun v102 => (H.a [1,2,3,4] (by decide)) v102 v13 v24 v35 v115;
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  splitP (g 3 1) (fun v32 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [3,1,2,0] (by decide)) v104 v32 v13 v21 v111;
  let u5 : ¬ g 0 4 := fun v5 => (H.a [3,1,2,0,4] (by decide)) v104 v32 v13 v21 v5 v115;
  (H.d [1,2,0] [] 1 [1] [] (by decide)) v13 v21 u111 u1 u3 u4 u5) (fun u32 =>
  let v42 : g 4 1 := bc (fun u42 => (H.d [1,2,0] [] 0 [0] [] (by decide)) v13 v21 u102 u12 u22 u32 u42);
  let u5 : ¬ g 0 4 := fun v5 => (H.c [0,4,1,2,3] (by decide)) v5 v42 v13 v24 v31;
  let u111 : ¬ f 0 := fun v111 => (H.a [3,4,1,2,0] (by decide)) v104 v35 v42 v13 v21 v111;
  (H.d [1,2,0] [] 1 [1] [] (by decide)) v13 v21 u111 u1 u3 u4 u5)) (fun u31 =>
  splitP (g 4 0) (fun v41 =>
  let u5 : ¬ g 0 4 := fun v5 => (H.o 0 4) v5 v41;
  let u24 : ¬ g 2 3 := fun v24 => (H.c [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v41;
  let u113 : ¬ f 2 := fun v113 => (H.a [3,4,0,1,2] (by decide)) v104 v35 v41 v2 v13 v113;
  let v25 : g 2 4 := bc (fun u25 => (H.d [0,1,2] [] 1 [0] [] (by decide)) v2 v13 u113 u22 u23 u24 u25);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2] [] 1 [4] [] (by decide)) v2 v13 u113 u21 u22 u23 u24);
  let u32 : ¬ g 3 1 := fun v32 => (H.a [3,1,2,4] (by decide)) v104 v32 v13 v25 v115;
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  splitP (g 4 1) (fun v42 =>
  let u4 : ¬ g 0 3 := fun v4 => (H.c [0,3,4,1,2] (by decide)) v4 v35 v42 v13 v21;
  let u111 : ¬ f 0 := fun v111 => (H.a [3,4,1,2,0] (by decide)) v104 v35 v42 v13 v21 v111;
  (H.d [1,2,0] [] 1 [1] [] (by decide)) v13 v21 u111 u1 u3 u4 u5) (fun u42 =>
  let v102 : e 1 := bc (fun u102 => (H.d [1,2,0] [] 0 [0] [] (by decide)) v13 v21 u102 u12 u22 u32 u42);
  let u111 : ¬ f 0 := fun v111 => (H.a [1,2,4,0] (by decide)) v102 v13 v25 v41 v111;
  let u4 : ¬ g 0 3 := fun v4 => (H.a [1,2,0,3,4] (by decide)) v102 v13 v21 v4 v35 v115;
  (H.d [1,2,0] [] 1 [1] [] (by decide)) v13 v21 u111 u1 u3 u4 u5)) (fun u41 =>
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2] [] 0 [] [] (by decide)) v2 v13 u1 u11 u21 u31 u41);
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2] [] 0 [2] [] (by decide)) v2 v13 u101 u1 u11 u31 u41);
  let u25 : ¬ g 2 4 := fun v25 => (H.a [0,1,2,4] (by decide)) v101 v2 v13 v25 v115;
  let u14 : ¬ g 1 3 := fun v14 => (H.a [0,1,3,4] (by decide)) v101 v2 v14 v35 v115;
  let u24 : ¬ g 2 3 := fun v24 => (H.a [0,1,2,3,4] (by decide)) v101 v2 v13 v24 v35 v115;
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  let u111 : ¬ f 0 := fun v111 => (H.a [0] (by decide)) v101 v111;
  let v113 : f 2 := bc (fun u113 => (H.d [0,1,2] [] 1 [0] [] (by decide)) v2 v13 u113 u22 u23 u24 u25);
  let u42 : ¬ g 4 1 := fun v42 => (H.a [3,4,1,2] (by decide)) v104 v35 v42 v13 v113;
  let u103 : ¬ e 2 := fun v103 => (H.a [2] (by decide)) v103 v113;
  splitP (f 1) (fun v112 =>
  let u102 : ¬ e 1 := fun v102 => (H.a [1] (by decide)) v102 v112;
  let v32 : g 3 1 := bc (fun u32 => (H.d [1,2,0] [] 0 [0] [] (by decide)) v13 v21 u102 u12 u22 u32 u42);
  let u4 : ¬ g 0 3 := fun v4 => (H.a [0,3,1,2] (by decide)) v101 v4 v32 v13 v113;
  let u5 : ¬ g 0 4 := fun v5 => (H.a [3,1,2,0,4] (by decide)) v104 v32 v13 v21 v5 v115;
  (H.d [1,2,0] [] 1 [1] [] (by decide)) v13 v21 u111 u1 u3 u4 u5) (fun u112 =>
  let v15 : g 1 4 := bc (fun u15 => (H.d [2,0,1] [] 1 [2] [] (by decide)) v21 v2 u112 u11 u12 u14 u15);
  let u43 : ¬ g 4 2 := fun v43 => (H.a [0,1,4,2] (by decide)) v101 v2 v15 v43 v113;
  let u33 : ¬ g 3 2 := fun v33 => (H.a [3,2,0,1,4] (by decide)) v104 v33 v21 v2 v15 v115;
  (H.d [2,0,1] [] 0 [1] [] (by decide)) v21 v2 u103 u3 u23 u33 u43)))

private theorem case33 (H : Rules 3 3 1 g e f) : Start 3 3 g e f :=
  fun v104 v35 v46 v116 v2 v13 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  let u22 : ¬ g 2 1 := fun v22 => (H.o 1 2) v13 v22;
  let u23 : ¬ g 2 2 := fun v23 => (H.o 2 2) v23 v23;
  splitP (g 3 0) (fun v31 =>
  let u4 : ¬ g 0 3 := fun v4 => (H.o 0 3) v4 v31;
  let u113 : ¬ f 2 := fun v113 => (H.a [3,0,1,2] (by decide)) v104 v31 v2 v13 v113;
  let u5 : ¬ g 0 4 := fun v5 => (H.a [3,0,4,5] (by decide)) v104 v31 v5 v46 v116;
  let u26 : ¬ g 2 5 := fun v26 => (H.a [3,0,1,2,5] (by decide)) v104 v31 v2 v13 v26 v116;
  let u25 : ¬ g 2 4 := fun v25 => (H.a [3,0,1,2,4,5] (by decide)) v104 v31 v2 v13 v25 v46 v116;
  let v24 : g 2 3 := bc (fun u24 => (H.d [0,1,2] [] 1 [0] [] (by decide)) v2 v13 u113 u22 u23 u24 u25 u26);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2] [] 1 [3] [] (by decide)) v2 v13 u113 u21 u22 u23 u25 u26);
  let u102 : ¬ e 1 := fun v102 => (H.a [1,2,3,4,5] (by decide)) v102 v13 v24 v35 v46 v116;
  let u52 : ¬ g 5 1 := fun v52 => (H.c [1,2,3,4,5] (by decide)) v13 v24 v35 v46 v52;
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  splitP (f 0) (fun v111 =>
  let u32 : ¬ g 3 1 := fun v32 => (H.a [3,1,2,0] (by decide)) v104 v32 v13 v21 v111;
  let u42 : ¬ g 4 1 := fun v42 => (H.a [3,4,1,2,0] (by decide)) v104 v35 v42 v13 v21 v111;
  (H.d [1,2,0] [] 0 [0] [] (by decide)) v13 v21 u102 u12 u22 u32 u42 u52) (fun u111 =>
  let v6 : g 0 5 := bc (fun u6 => (H.d [1,2,0] [] 1 [1] [] (by decide)) v13 v21 u111 u1 u3 u4 u5 u6);
  let u32 : ¬ g 3 1 := fun v32 => (H.a [3,1,2,0,5] (by decide)) v104 v32 v13 v21 v6 v116;
  let u42 : ¬ g 4 1 := fun v42 => (H.a [3,4,1,2,0,5] (by decide)) v104 v35 v42 v13 v21 v6 v116;
  (H.d [1,2,0] [] 0 [0] [] (by decide)) v13 v21 u102 u12 u22 u32 u42 u52)) (fun u31 =>
  splitP (g 4 0) (fun v41 =>
  let u5 : ¬ g 0 4 := fun v5 => (H.o 0 4) v5 v41;
  let u6 : ¬ g 0 5 := fun v6 => (H.a [3,4,0,5] (by decide)) v104 v35 v41 v6 v116;
  let u24 : ¬ g 2 3 := fun v24 => (H.c [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v41;
  let u113 : ¬ f 2 := fun v113 => (H.a [3,4,0,1,2] (by decide)) v104 v35 v41 v2 v13 v113;
  let u26 : ¬ g 2 5 := fun v26 => (H.a [3,4,0,1,2,5] (by decide)) v104 v35 v41 v2 v13 v26 v116;
  let v25 : g 2 4 := bc (fun u25 => (H.d [0,1,2] [] 1 [0] [] (by decide)) v2 v13 u113 u22 u23 u24 u25 u26);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2] [] 1 [4] [] (by decide)) v2 v13 u113 u21 u22 u23 u24 u26);
  let u102 : ¬ e 1 := fun v102 => (H.a [1,2,4,5] (by decide)) v102 v13 v25 v46 v116;
  let u32 : ¬ g 3 1 := fun v32 => (H.a [3,1,2,4,5] (by decide)) v104 v32 v13 v25 v46 v116;
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  splitP (g 0 3) (fun v4 =>
  let u42 : ¬ g 4 1 := fun v42 => (H.c [0,3,4,1,2] (by decide)) v4 v35 v42 v13 v21;
  let u52 : ¬ g 5 1 := fun v52 => (H.c [0,3,4,5,1,2] (by decide)) v4 v35 v46 v52 v13 v21;
  (H.d [1,2,0] [] 0 [0] [] (by decide)) v13 v21 u102 u12 u22 u32 u42 u52) (fun u4 =>
  let v111 : f 0 := bc (fun u111 => (H.d [1,2,0] [] 1 [1] [] (by decide)) v13 v21 u111 u1 u3 u4 u5 u6);
  let u42 : ¬ g 4 1 := fun v42 => (H.a [3,4,1,2,0] (by decide)) v104 v35 v42 v13 v21 v111;
  let u52 : ¬ g 5 1 := fun v52 => (H.a [3,4,5,1,2,0] (by decide)) v104 v35 v46 v52 v13 v21 v111;
  (H.d [1,2,0] [] 0 [0] [] (by decide)) v13 v21 u102 u12 u22 u32 u42 u52)) (fun u41 =>
  splitP (g 5 0) (fun v51 =>
  let u6 : ¬ g 0 5 := fun v6 => (H.o 0 5) v6 v51;
  let u111 : ¬ f 0 := fun v111 => (H.a [3,4,5,0] (by decide)) v104 v35 v46 v51 v111;
  let u25 : ¬ g 2 4 := fun v25 => (H.c [0,1,2,4,5] (by decide)) v2 v13 v25 v46 v51;
  let u24 : ¬ g 2 3 := fun v24 => (H.c [0,1,2,3,4,5] (by decide)) v2 v13 v24 v35 v46 v51;
  let u113 : ¬ f 2 := fun v113 => (H.a [3,4,5,0,1,2] (by decide)) v104 v35 v46 v51 v2 v13 v113;
  let v26 : g 2 5 := bc (fun u26 => (H.d [0,1,2] [] 1 [0] [] (by decide)) v2 v13 u113 u22 u23 u24 u25 u26);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2] [] 1 [5] [] (by decide)) v2 v13 u113 u21 u22 u23 u24 u25);
  let u32 : ¬ g 3 1 := fun v32 => (H.a [3,1,2,5] (by decide)) v104 v32 v13 v26 v116;
  let u42 : ¬ g 4 1 := fun v42 => (H.a [3,4,1,2,5] (by decide)) v104 v35 v42 v13 v26 v116;
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  splitP (g 0 4) (fun v5 =>
  let u52 : ¬ g 5 1 := fun v52 => (H.c [0,4,5,1,2] (by decide)) v5 v46 v52 v13 v21;
  let u102 : ¬ e 1 := fun v102 => (H.a [1,2,0,4,5] (by decide)) v102 v13 v21 v5 v46 v116;
  (H.d [1,2,0] [] 0 [0] [] (by decide)) v13 v21 u102 u12 u22 u32 u42 u52) (fun u5 =>
  let v4 : g 0 3 := bc (fun u4 => (H.d [1,2,0] [] 1 [1] [] (by decide)) v13 v21 u111 u1 u3 u4 u5 u6);
  let u52 : ¬ g 5 1 := fun v52 => (H.c [0,3,4,5,1,2] (by decide)) v4 v35 v46 v52 v13 v21;
  let u102 : ¬ e 1 := fun v102 => (H.a [1,2,0,3,4,5] (by decide)) v102 v13 v21 v4 v35 v46 v116;
  (H.d [1,2,0] [] 0 [0] [] (by decide)) v13 v21 u102 u12 u22 u32 u42 u52)) (fun u51 =>
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2] [] 0 [] [] (by decide)) v2 v13 u1 u11 u21 u31 u41 u51);
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2] [] 0 [2] [] (by decide)) v2 v13 u101 u1 u11 u31 u41 u51);
  let u26 : ¬ g 2 5 := fun v26 => (H.a [0,1,2,5] (by decide)) v101 v2 v13 v26 v116;
  let u4 : ¬ g 0 3 := fun v4 => (H.a [0,3,4,5] (by decide)) v101 v4 v35 v46 v116;
  let u25 : ¬ g 2 4 := fun v25 => (H.a [0,1,2,4,5] (by decide)) v101 v2 v13 v25 v46 v116;
  let u24 : ¬ g 2 3 := fun v24 => (H.a [0,1,2,3,4,5] (by decide)) v101 v2 v13 v24 v35 v46 v116;
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  let u111 : ¬ f 0 := fun v111 => (H.a [0] (by decide)) v101 v111;
  let v113 : f 2 := bc (fun u113 => (H.d [0,1,2] [] 1 [0] [] (by decide)) v2 v13 u113 u22 u23 u24 u25 u26);
  let u42 : ¬ g 4 1 := fun v42 => (H.a [3,4,1,2] (by decide)) v104 v35 v42 v13 v113;
  let u52 : ¬ g 5 1 := fun v52 => (H.a [3,4,5,1,2] (by decide)) v104 v35 v46 v52 v13 v113;
  splitP (g 0 5) (fun v6 =>
  let u102 : ¬ e 1 := fun v102 => (H.a [1,2,0,5] (by decide)) v102 v13 v21 v6 v116;
  let u32 : ¬ g 3 1 := fun v32 => (H.a [3,1,2,0,5] (by decide)) v104 v32 v13 v21 v6 v116;
  (H.d [1,2,0] [] 0 [0] [] (by decide)) v13 v21 u102 u12 u22 u32 u42 u52) (fun u6 =>
  let v5 : g 0 4 := bc (fun u5 => (H.d [1,2,0] [] 1 [1] [] (by decide)) v13 v21 u111 u1 u3 u4 u5 u6);
  let u102 : ¬ e 1 := fun v102 => (H.a [1,2,0,4,5] (by decide)) v102 v13 v21 v5 v46 v116;
  let u32 : ¬ g 3 1 := fun v32 => (H.a [3,1,2,0,4,5] (by decide)) v104 v32 v13 v21 v5 v46 v116;
  (H.d [1,2,0] [] 0 [0] [] (by decide)) v13 v21 u102 u12 u22 u32 u42 u52))))

private theorem case22 (H : Rules 2 2 1 g e f) : Start 2 2 g e f :=
  fun v103 v24 v114 v2 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  splitP (g 2 0) (fun v21 =>
  let u14 : ¬ g 1 3 := fun v14 => (H.a [2,0,1,3] (by decide)) v103 v21 v2 v14 v114;
  let v13 : g 1 2 := bc (fun u13 => (H.d [0,1] [] 1 [] [] (by decide)) v2 u11 u12 u13 u14);
  let v112 : f 1 := bc (fun u112 => (H.d [0,1] [] 1 [2] [] (by decide)) v2 u112 u11 u12 u14);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3] (by decide)) v101 v2 v13 v24 v114;
  let u31 : ¬ g 3 0 := fun v31 => (H.a [2,3,0,1] (by decide)) v103 v24 v31 v2 v112;
  (H.d [0,1] [] 0 [2] [] (by decide)) v2 u101 u1 u11 u31) (fun u21 =>
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1] [] 0 [] [] (by decide)) v2 u1 u11 u21 u31);
  let v101 : e 0 := bc (fun u101 => (H.d [0,1] [] 0 [3] [] (by decide)) v2 u101 u1 u11 u21);
  let u13 : ¬ g 1 2 := fun v13 => (H.a [0,1,2,3] (by decide)) v101 v2 v13 v24 v114;
  let u112 : ¬ f 1 := fun v112 => (H.a [2,3,0,1] (by decide)) v103 v24 v31 v2 v112;
  (H.d [0,1] [] 1 [3] [] (by decide)) v2 u112 u11 u12 u13)

private theorem case32 (H : Rules 3 2 1 g e f) : Start 3 2 g e f :=
  fun v103 v24 v35 v115 v2 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  splitP (e 0) (fun v101 =>
  let u112 : ¬ f 1 := fun v112 => (H.j [0,1] (by decide)) v101 v2 v112;
  let u14 : ¬ g 1 3 := fun v14 => (H.a [0,1,3,4] (by decide)) v101 v2 v14 v35 v115;
  let u13 : ¬ g 1 2 := fun v13 => (H.a [0,1,2,3,4] (by decide)) v101 v2 v13 v24 v35 v115;
  (H.d [0,1] [] 1 [4] [] (by decide)) v2 u112 u11 u12 u13 u14) (fun u101 =>
  splitP (g 2 0) (fun v21 =>
  let u15 : ¬ g 1 4 := fun v15 => (H.a [2,0,1,4] (by decide)) v103 v21 v2 v15 v115;
  let u14 : ¬ g 1 3 := fun v14 => (H.a [2,0,1,3,4] (by decide)) v103 v21 v2 v14 v35 v115;
  let v13 : g 1 2 := bc (fun u13 => (H.d [0,1] [] 1 [] [] (by decide)) v2 u11 u12 u13 u14 u15);
  let v112 : f 1 := bc (fun u112 => (H.d [0,1] [] 1 [2] [] (by decide)) v2 u112 u11 u12 u14 u15);
  let u31 : ¬ g 3 0 := fun v31 => (H.a [2,3,0,1] (by decide)) v103 v24 v31 v2 v112;
  let u41 : ¬ g 4 0 := fun v41 => (H.c [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v41;
  (H.d [0,1] [] 0 [2] [] (by decide)) v2 u101 u1 u11 u31 u41) (fun u21 =>
  let v41 : g 4 0 := bc (fun u41 => (H.d [0,1] [] 0 [3] [] (by decide)) v2 u101 u1 u11 u21 u41);
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1] [] 0 [4] [] (by decide)) v2 u101 u1 u11 u21 u31);
  let u112 : ¬ f 1 := fun v112 => (H.a [2,3,0,1] (by decide)) v103 v24 v31 v2 v112;
  let u13 : ¬ g 1 2 := fun v13 => (H.c [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v41;
  let u15 : ¬ g 1 4 := fun v15 => (H.a [2,3,0,1,4] (by decide)) v103 v24 v31 v2 v15 v115;
  (H.d [0,1] [] 1 [3] [] (by decide)) v2 u112 u11 u12 u13 u15))

private theorem case31 (H : Rules 3 1 1 g e f) : Start 3 1 g e f :=
  fun v102 v13 v24 v114 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  let u22 : ¬ g 2 1 := fun v22 => (H.o 1 2) v13 v22;
  let u112 : ¬ f 1 := fun v112 => (H.a [1] (by decide)) v102 v112;
  splitP (g 0 1) (fun v2 =>
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3] (by decide)) v101 v2 v13 v24 v114;
  let v31 : g 3 0 := bc (fun u31 => (H.d [0] [] 0 [2] [] (by decide)) u101 u1 u11 u31);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0] [] 0 [3] [] (by decide)) u101 u1 u11 u21);
  let u4 : ¬ g 0 3 := fun v4 => (H.a [1,2,0,3] (by decide)) v102 v13 v21 v4 v114;
  let u111 : ¬ f 0 := fun v111 => (H.a [1,2,3,0] (by decide)) v102 v13 v24 v31 v111;
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  (H.d [0] [] 1 [1] [] (by decide)) u111 u1 u3 u4) (fun u2 =>
  splitP (g 0 2) (fun v3 =>
  let u21 : ¬ g 2 0 := fun v21 => (H.o 0 2) v3 v21;
  let u11 : ¬ g 1 0 := fun v11 => (H.a [1,0,2,3] (by decide)) v102 v11 v3 v24 v114;
  let v101 : e 0 := bc (fun u101 => (H.d [0] [] 0 [3] [] (by decide)) u101 u1 u11 u21);
  let v32 : g 3 1 := bc (fun u32 => (H.d [1] [0,2,3] 0 [] [] (by decide)) v101 v3 v24 v114 u2 u12 u22 u32);
  let v14 : g 1 3 := bc (fun u14 => (H.d [1] [0,2,3] 1 [2] [] (by decide)) v101 v3 v24 v114 u112 u11 u12 u14);
  (H.o 1 3) v14 v32) (fun u3 =>
  let v4 : g 0 3 := bc (fun u4 => (H.d [0] [] 1 [] [] (by decide)) u1 u2 u3 u4);
  let v111 : f 0 := bc (fun u111 => (H.d [0] [] 1 [3] [] (by decide)) u111 u1 u2 u3);
  let u21 : ¬ g 2 0 := fun v21 => (H.a [1,2,0,3] (by decide)) v102 v13 v21 v4 v114;
  let u31 : ¬ g 3 0 := fun v31 => (H.a [1,2,3,0] (by decide)) v102 v13 v24 v31 v111;
  let u101 : ¬ e 0 := fun v101 => (H.a [0] (by decide)) v101 v111;
  (H.d [0] [] 0 [1] [] (by decide)) u101 u1 u21 u31))

private theorem case21 (H : Rules 2 1 1 g e f) : Start 2 1 g e f :=
  fun _ _ _ =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  splitP (g 0 1) (fun v2 =>
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let v21 : g 2 0 := bc (fun u21 => (H.d [0] [] 0 [] [] (by decide)) u1 u11 u21);
  let v101 : e 0 := bc (fun u101 => (H.d [0] [] 0 [2] [] (by decide)) u101 u1 u11);
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  let u111 : ¬ f 0 := fun v111 => (H.a [0] (by decide)) v101 v111;
  (H.d [0] [] 1 [1] [] (by decide)) u111 u1 u3) (fun u2 =>
  let v3 : g 0 2 := bc (fun u3 => (H.d [0] [] 1 [] [] (by decide)) u1 u2 u3);
  let v111 : f 0 := bc (fun u111 => (H.d [0] [] 1 [2] [] (by decide)) u111 u1 u2);
  let u21 : ¬ g 2 0 := fun v21 => (H.o 0 2) v3 v21;
  let u101 : ¬ e 0 := fun v101 => (H.a [0] (by decide)) v101 v111;
  (H.d [0] [] 0 [1] [] (by decide)) u101 u1 u21)

end

def Bound (R : V → V → Prop) (B : Set V) (n : ℕ) :=
  ∀ l, Ear R B l → ∀ k, Simple R (Off B l) k → k.length ≤ n
def Ban (R : V → V → Prop) (B : Set V) (m : ℕ) :=
  ∀ l, Ear R B l → ¬ Forbidden m l.length
def Reject (t r m : ℕ) :=
  ∀ {g e f}, Rules t r m g e f → Start t r g e f

lemma number [Inhabited V] (d : (k ++ l).Nodup) (a : Inside B (k ++ l))
    (hk : k.length = r) (hl : l.length = t) :
    ∃ v : ℕ → V, (List.range r).map v = k ∧ (row r t).map v = l ∧
      (∀ i, i < r+t → v i ∈ B) ∧ (∀ i, i < r+t → ∀ j, j < r+t → v i = v j → i = j) := by
  subst r t
  let v := fun i : ℕ => (k ++ l)[i]?.getD default
  have eq : ∀ i (hi : i < k.length + l.length),
      v i = (k ++ l)[i]'(by simpa using hi) := by
    intro i hi
    simp [v,List.getElem?_eq_getElem (show i < (k ++ l).length by simpa using hi)]
  refine ⟨v,?_,?_,fun i hi => by rw [eq i hi]; exact a _ (List.getElem_mem _),?_⟩
  · apply List.ext_getElem (by simp)
    intro i hi hj
    simp only [List.getElem_map,List.getElem_range]
    rw [eq i (by omega),List.getElem_append_left hj]
  · apply List.ext_getElem (by simp [row])
    intro i hi hj
    simp only [row,List.getElem_map,List.getElem_range]
    rw [eq (k.length + i) (by omega),List.getElem_append_right (by omega)]
    simp
  · intro i hi j hj w
    rw [eq _ hi,eq _ hj] at w
    exact Fin.val_eq_of_eq (@List.Nodup.injective_get _ _ d ⟨i,by simpa using hi⟩ ⟨j,by simpa using hj⟩ w)

lemma offInside (a : Valid r q) (kq : (List.range r).map v = k) :
    q.map v ⊆ k := by
  intro z hz
  obtain ⟨i,b,rfl⟩ := List.mem_map.mp hz
  rw [← kq]
  exact List.mem_map_of_mem (List.mem_range.mpr (a.2.2 _ b))

lemma coverBy {p : List V} (a : Valid (r+t) q)
    (mem : ∀ i, i < r+t → v i ∈ B)
    (inj : ∀ i, i < r+t → ∀ j, j < r+t → v i = v j → i = j)
    (ch : (q.map v).IsChain R)
    (sub : ∀ z ∈ q.map v, z ∉ p)
    (full : ∀ k, Simple R (Off B p) k → k.length ≤ q.length)
    (old : ∀ z ∈ p, ∃ i, i < r+t ∧ v i = z)
    (x : V) (i : x ∈ B) (e : R x (v (fstI q)) ∨ R (v (lstI q)) x) :
    ∃ i, i < r+t ∧ v i = x := by
  by_cases w : x ∈ p
  · exact old x w
  have h : MaxPath R (Off B p) (q.map v) := by
    refine ⟨⟨?_,(List.nodup_map_iff_inj_on a.2.1).mpr
      (fun i ii j jj => inj i (a.2.2 _ ii) j (a.2.2 _ jj)),ch⟩,by simpa using full⟩
    intro y hy
    refine ⟨?_,sub y hy⟩
    obtain ⟨j,b,rfl⟩ := List.mem_map.mp hy
    exact mem j (a.2.2 _ b)
  have z : x ∈ q.map v := by
    rcases e with e|e
    · exact h.trap (hdMap v a.1) ⟨i,w⟩ e
    · exact List.mem_reverse.mp (h.rev.trap
        (by simpa using tlMap v a.1 : (q.map v).reverse.head? = some (v (lstI q))) ⟨i,w⟩ e)
  obtain ⟨u,b,d⟩ := List.mem_map.mp z
  exact ⟨u,a.2.2 _ b,d⟩

lemma coverOther {p : Ix} (a : Valid (r+t) q) (b : Valid (r+t) p)
    (dis : ∀ i ∈ q, i ∉ p)
    (mem : ∀ i, i < r+t → v i ∈ B)
    (inj : ∀ i, i < r+t → ∀ j, j < r+t → v i = v j → i = j)
    (ch : (q.map v).IsChain R)
    (full : ∀ k, Simple R (Off B (p.map v)) k → k.length ≤ q.length) :
    ∀ x ∈ B, (R x (v (fstI q)) ∨ R (v (lstI q)) x) → ∃ i, i < r+t ∧ v i = x := by
  refine coverBy a mem inj ch ?_ full ?_
  · intro z hz hp
    obtain ⟨i,g,rfl⟩ := List.mem_map.mp hz
    obtain ⟨j,f,e⟩ := List.mem_map.mp hp
    exact dis i g ((inj _ (b.2.2 _ f) _ (a.2.2 _ g) e) ▸ f)
  · intro z h
    obtain ⟨i,g,e⟩ := List.mem_map.mp h
    exact ⟨i,b.2.2 _ g,e⟩

lemma rejectPath [Inhabited V] (c : Core R B) (p : Ear R B l)
    (h : MaxPath R (Off B l) k) (bad : Reject l.length k.length m) (ban : Ban R B m)
    (bound : TestJ l.length k.length → Bound R B (l.length - 1))
    (four : l.length = 3 → k.length = 1 →
      ∀ p, Ear R B p → p.length = 3 → ∀ w, Simple R (Off B p) w → w.length ≤ 1) :
    False := by
  have nd : (k ++ l).Nodup := List.nodup_append'.mpr
    ⟨h.1.2.1,p.1.2.1,fun _ a => (h.1.1 _ a).2⟩
  obtain ⟨v,vk,vl,mem,inj⟩ := number nd
    (Inside.cat (fun _ a => (h.1.1 _ a).1) p.1.1) (r:=k.length) (t:=l.length) rfl rfl
  have lp : l ≠ [] := by
    obtain ⟨_,_,i,_⟩ := p.2
    rintro rfl
    simp at i
  have pos := List.length_pos_iff.mpr lp
  have u : Setup R B l.length k.length m v := by
    refine ⟨c,mem,inj,ban,?_,?_,?_⟩
    · intro test q a e
      have w := bound test _ e l ⟨fun z hz => ⟨p.1.1 _ hz,fun m =>
        (h.1.1 z (offInside a vk m)).2 hz⟩,p.1.2⟩
      omega
    · intro _ q a b e
      exact c.hit _ p ⟨_,⟨⟨fun z hz => h.1.1 z (offInside a vk hz),e.1.2⟩,e.2⟩,by simpa using b⟩
    · intro q s a w es ch
      rcases w with ⟨_,_,w⟩|⟨b,g,w⟩
      · have old : ∀ z ∈ l, ∃ i, i < k.length + l.length ∧ v i = z := by
          intro z hz
          rw [← vl] at hz
          obtain ⟨i,hi,e⟩ := List.mem_map.mp hz
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
          exact ⟨_,Nat.add_lt_add_left (List.mem_range.mp hj) _,e⟩
        rcases w with ⟨eq,sm⟩|eq
        · exact coverBy a mem inj ch
            (fun z hz => (h.1.1 _ (offInside ⟨a.1,a.2.1,sm⟩ vk hz)).2)
            (fun w hw => by rw [eq]; exact h.2 w hw) old
        · intro x ix _
          apply old
          by_contra no
          have lim := h.2 [x] ⟨unitIn ⟨ix,no⟩,by simp,by simp⟩
          simp [eq] at lim
      · have ear := es b.1
        apply coverOther a b g mem inj ch
        rcases w with ⟨z,_⟩|⟨z,o,s4,q1⟩
        · omega
        · rw [q1]
          exact four z o _ ear (by simpa using s4)
  have z := bad u.rules
  unfold Start at z
  rw [if_neg (by omega)] at z
  have a : row k.length l.length ≠ [] := by simpa [row] using lp
  have g : Ear R B ((row k.length l.length).map v) := by rw [vl]; exact p
  obtain ⟨i,j⟩ := earData a g
  exact takeSteps (q:=List.range k.length) (v:=v) (R:=R) (by rw [vk]; exact h.1.2.2)
    (takeSteps g.1.2.2 (z i) j)


lemma rotateRing (h : RingPath R B (k ++ l)) : RingPath R B (l ++ k) := by
  by_cases a : k = []
  · simpa [a] using h
  by_cases b : l = []
  · simpa [b] using h
  obtain ⟨u,v,i,j⟩ := ends a
  obtain ⟨x,y,m,n⟩ := ends b
  obtain ⟨⟨old,nd,ch⟩,p,q,hp,hq,e⟩ := h
  simp [List.head?_append,i] at hp
  simp [List.getLast?_append,n] at hq
  subst p q
  have z := (show Seg R l x y from ⟨m,n,ch.right_of_append⟩).cat
    (show Seg R k u v from ⟨i,j,ch.left_of_append⟩) e
  exact ⟨⟨fun w hw => old w (by simpa [or_comm] using hw),
    List.nodup_append_comm.mp nd,z.2.2⟩,x,v,z.1,z.2.1,
    (List.isChain_append.mp ch).2.2 _ j _ m⟩

lemma noSingle [Inhabited V] (c : Core R B) (bd : Bound R B 3)
    (p : Ear R B [x]) : False := by
  obtain ⟨w,h,len⟩ := c.big
  have i : x ∈ w := by
    by_contra no
    exact c.hit [x] p ⟨w,⟨⟨fun z hz => ⟨h.1.1 z hz,by
      simp only [List.mem_singleton]; intro e; subst z; contradiction⟩,h.1.2⟩,h.2⟩,len⟩
  obtain ⟨a,b,rfl⟩ := List.append_of_mem i
  have d : RingPath R B (x :: (b ++ a)) := rotateRing h
  have sub : Simple R (Off B [x]) (b ++ a) := by
    obtain ⟨nn,nu⟩ := List.nodup_cons.mp d.1.2.1
    refine ⟨fun z hz => ⟨d.1.1 _ (List.mem_cons_of_mem _ hz),?_⟩,nu,d.1.2.2.tail⟩
    simp only [List.mem_singleton]
    rintro rfl
    contradiction
  have ub := bd _ p _ sub
  have sz : (x :: (b ++ a)).length = 4 := by simp at ub len ⊢; omega
  obtain ⟨v,vk,_,mem,inj⟩ := number (B:=B) (k:=x :: (b ++ a)) (l:=[]) (t:=0) (r:=4) (by simpa using d.1.2.1)
    (by simpa using d.1.1) sz rfl
  have u : Setup R B 0 4 0 v := by
    refine ⟨c,mem,inj,?_,?_,?_,?_⟩
    · intro l hl
      have := c.cap l hl
      simp [Forbidden]; omega
    · simp [TestJ]
    · simp
    · intro q s valid opt ear ch
      rcases opt with ⟨_,no,_⟩|⟨vs,dis,g⟩
      · contradiction
      apply coverOther (t:=0) (r:=4) valid vs dis mem inj ch
      rcases g with ⟨_,_,h4⟩|⟨no,_⟩
      · rw [h4]
        exact bd _ (ear vs.1)
      · contradiction
  have e : RingPath R B ((List.range 4).map v) := by rw [vk]; exact d
  have ee := earData (q:=[0]) (v:=v) (R:=R) (B:=B) (by simp) (by
    have ht : v 0 = x := by
      have hh := hdMap v (show List.range 4 ≠ [] by decide)
      rw [vk] at hh
      exact (Option.some.inj hh).symm
    simpa [ht] using p)
  obtain ⟨y,z,j,k,r⟩ := e.2
  rw [hdMap (q:=List.range 4) v (by decide)] at j
  rw [tlMap (q:=List.range 4) v (by decide)] at k
  cases j
  cases k
  have o : Follow (arcs R v) (List.range 4)
      (R (v 3) (v 0) → Entry R B (v 0) → Entry (flip R) B (v 0) → False) := case04 u.rules
  exact takeSteps e.1.2.2 o r ee.1 ee.2


lemma Ear.pos (h : Ear R B l) : 0 < l.length := by
  obtain ⟨_,_,i,_⟩ := h.2
  exact List.length_pos_of_mem (front i)

lemma leftOver (c : Core R B) (h : MaxPath R (Off B l) k)
    (sm : l.length < 4) : 0 < k.length := by
  obtain ⟨w,b,sz⟩ := c.big
  by_contra! a
  have sub : w.toFinset ⊆ l.toFinset := by
    intro x i
    by_contra n
    have z := h.2 [x] ⟨unitIn ⟨b.1.1 _ (List.mem_toFinset.mp i),
      fun f => n (List.mem_toFinset.mpr f)⟩,by simp,by simp⟩
    simp at z
    omega
  have f := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup b.1.2.1] at f
  omega

lemma boundThree [Fintype V] [Inhabited V] (c : Core R B) : Bound R B 3 := by
  intro l e w sw
  obtain ⟨k,h⟩ := longest R (Off B l)
  exact (h.2 w sw).trans (wide c e h)

lemma banOne [Inhabited V] (c : Core R B) (b : Bound R B 3) : Ban R B 1 := by
  intro l e
  have ne : l.length ≠ 1 := by
    intro eq
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp eq
    exact noSingle c b e
  have := c.cap _ e
  simp [Forbidden]; omega

lemma finishCore [Fintype V] [Inhabited V] (c : Core R B) : False := by
  have b := boundThree c
  have ban := banOne c b
  have lens : ∀ l, Ear R B l → l.length = 2 ∨ l.length = 3 := by
    intro l e
    have ne := ban l e
    have pos := e.pos
    simp [Forbidden] at ne
    omega
  have two : Bound R B 2 := by
    intro l e w sw
    obtain ⟨k,h⟩ := longest R (Off B l)
    apply (h.2 w sw).trans
    have ub := b _ e _ h.1
    by_contra! ge
    have eq : k.length = 3 := by omega
    refine rejectPath c e h ?_ ban (by simp [TestJ,eq]) (by simp [eq])
    rw [eq]
    rcases lens l e with t|t
    · rw [t]; exact @case23
    · rw [t]; exact @case33
  have short : ∀ l, Ear R B l → l.length = 3 →
      ∀ w, Simple R (Off B l) w → w.length ≤ 1 := by
    intro l e eq w sw
    obtain ⟨k,h⟩ := longest R (Off B l)
    apply (h.2 w sw).trans
    have ub := two _ e _ h.1
    by_contra! ge
    have size : k.length = 2 := by omega
    refine rejectPath c e h ?_ ban (fun _ => ?_) (by simp [size])
    · rw [eq,size]; exact @case32
    · rw [eq]; exact two
  obtain ⟨l,e⟩ := c.someEar
  obtain ⟨k,h⟩ := longest R (Off B l)
  have ub := two _ e _ h.1
  have lb := leftOver c h (by have := c.cap _ e; omega)
  rcases lens l e with t|t
  · refine rejectPath c e h ?_ ban (by simp [TestJ,t]) (by simp [t])
    rw [t]
    rcases (show k.length = 1 ∨ k.length = 2 by omega) with z|z
    · rw [z]; exact @case21
    · rw [z]; exact @case22
  · have size : k.length = 1 := le_antisymm (short _ e t _ h.1) lb
    refine rejectPath c e h ?_ ban (fun _ => ?_) (fun _ _ => short)
    · rw [t,size]; exact @case31
    · rw [t]; exact two

theorem solve (n : ℕ) (hn : 5 ≤ n) (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (o : IsOriented G) (s : IsStrong G)
    (d : ∀ v, 2 ≤ indegree G v ∧ 2 ≤ outdegree G v) :
    ∃ k, 5 ≤ k ∧ HasDirectedCycleOfLength G k := by
  let _ : Inhabited (Fin n) := ⟨⟨0,by omega⟩⟩
  let _ : DecidableRel (flip G.Adj) := fun x y => inferInstanceAs (Decidable (G.Adj y x))
  have di : Plenty G.Adj := plentyOf (R:=G.Adj) (fun x => (d x).1)
  have du : Plenty (flip G.Adj) := plentyOf (R:=flip G.Adj) (fun x => (d x).2)
  by_contra no
  have lim : ∀ l, RingPath G.Adj Set.univ l → l.length ≤ 4 := by
    intro l h
    by_contra! u
    exact no ⟨_,u,buildCycle h⟩
  obtain ⟨_,c⟩ := makeCore (R:=G.Adj) (by simpa using hn) o di du s lim
  exact finishCore c

end FiveArc
end

theorem OMA.solution : OMA.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R1_H1_R1.H1 := by
  intro n hn G inst o s d
  exact FiveArc.solve n hn G o s d
