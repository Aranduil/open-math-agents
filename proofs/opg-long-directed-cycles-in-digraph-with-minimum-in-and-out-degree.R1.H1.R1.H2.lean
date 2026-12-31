import OMAReductions.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R1_H1_R1
import Mathlib

-- Credit: @Qwert-ly

section
open Classical
open OMA.S_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree
namespace SevenArc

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
  ∃ l, RingPath R A l ∧ 5 ≤ l.length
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
  ∀ x (l : List V), l.length ≤ 2 → ∃ y, R y x ∧ y ∉ l

lemma plentyOf [Fintype V] [DecidableRel R]
    (h : ∀ x, 3 ≤ (Finset.univ.filter (fun y => R y x)).card) : Plenty R := by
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
  obtain ⟨y,e,m⟩ := d x [l[2]?.getD default,l[3]?.getD default] (by simp)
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
  have v : p.length < 4 := by
    by_contra! g
    have b : ((p ++ [y]) ++ q).Nodup := by simpa using h.1.2.1
    exact no ⟨_,⟨⟨fun z hz => h.1.1 z (by simp at hz ⊢; tauto),
      (List.nodup_append'.mp b).1,s.left_of_append⟩,x,y,w,by simp,e⟩,by simp; omega⟩
  have w' : (p ++ y :: q)[p.length]? = some y := by
    rw [List.getElem?_append_right le_rfl]; simp
  rcases (show p.length = 2 ∨ p.length = 3 by omega) with b | b <;>
    rw [b] at w' <;> simp [w'] at m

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
  limit : ∀ l, RingPath R B l → l.length ≤ 6
  cap : ∀ l, Ear R B l → l.length ≤ 5
  tight : ∀ l x y u v, Simple R B l → l.head? = some x → l.getLast? = some y →
    u ∉ B → v ∉ B → R u x → R y v → l.length = 5 → u = v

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

lemma makeCore [Fintype V] [Inhabited V] (n : 7 ≤ Fintype.card V)
    (o : ∀ u v, R u v → ¬ R v u) (d : Plenty R) (f : Plenty (flip R))
    (s : ∀ x y, Relation.ReflTransGen R x y)
    (lim : ∀ l, RingPath R Set.univ l → l.length ≤ 6) : ∃ B, Core R B := by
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
      p ∉ B → q ∉ B → R p u → R v q → k.length ≤ 5 ∧ (k.length = 5 → p = q) := by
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
    k.length ≤ 5 := by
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
  5 < n ∨ (m ≠ 0 ∧ n = 1) ∨ (m = 3 ∧ n < 5) ∨
    (m = 2 ∧ (n = 3 ∨ n = 4)) ∨ (m = 4 ∧ n = 4)
instance (m n : ℕ) : Decidable (Forbidden m n) := by unfold Forbidden; infer_instance

def TestD (t r : ℕ) (q s : Ix) (d : ℕ) (ex l : Ix) : Prop :=
  Valid (r+t) q ∧
  ((s = [] ∧ t ≠ 0 ∧ ((q.length = r ∧ ∀ i ∈ q, i < r) ∨ r = 0)) ∨
    (Valid (r+t) s ∧ (∀ i ∈ q, i ∉ s) ∧
      ((t = 0 ∧ s.length = 1 ∧ q.length = 4) ∨
       (t = 4 ∧ r = 1 ∧ s.length = 4 ∧ q.length = 1)))) ∧
  (ex.length = 0 ∨ ex.length = 2 ∨
    (ex.length = 1 ∧ Valid (r+t) l ∧ l.length = 5 ∧ side l d = side q d))
instance (t r : ℕ) (q s : Ix) (d : ℕ) (ex l : Ix) : Decidable (TestD t r q s d ex l) := by
  unfold TestD
  infer_instance

def Miss (g : ℕ → ℕ → Prop) (e f : ℕ → Prop) (n : ℕ)
    (q s : Ix) (d : ℕ) (ex l : Ix) :=
  let T := Block (incident g (side q d) d) ex (List.range n)
  maybeEar g e f s (Follow g q
    (if ex.length = 2 then (¬ tag e f (side q d) d) → T
     else if ex.length = 1 then Through g e f l T else T))

structure Rules (t r m : ℕ) (g : ℕ → ℕ → Prop) (e f : ℕ → Prop) : Prop where
  o : ∀ i j, g i j → g j i → False
  a : ∀ l, Valid (r+t) l ∧ Forbidden m l.length → Through g e f l False
  j : ∀ l, ((t = 5 ∧ r = 4) ∨ (4 ≤ t ∧ r ≤ 3)) ∧ Valid r l → Through g e f l False
  c : ∀ l, Valid (r+t) l ∧ (7 ≤ l.length ∨ (t ≠ 0 ∧ 5 ≤ l.length ∧ ∀ i ∈ l, i < r)) →
    Follow g l (g (lstI l) (fstI l) → False)
  d : ∀ q s w ex l, TestD t r q s w ex l → Miss g e f (r+t) q s w ex l
  h : ∀ l k q, Valid (r+t) l ∧ Valid (r+t) k ∧ Valid (r+t) q ∧
    l.length = 5 ∧ k.length = 5 ∧ q.length = 5 ∧
    fstI l = fstI k ∧ lstI l = lstI q ∧ lstI k = fstI q →
    Through g e f l (Through g e f k (Through g e f q False))

def TestJ (t r : ℕ) := (t = 5 ∧ r = 4) ∨ (4 ≤ t ∧ r ≤ 3)
instance (t r : ℕ) : Decidable (TestJ t r) := by unfold TestJ; infer_instance

-- Only enable the disjoint ear rule after proving the preceding length bound.
structure Setup (R : V → V → Prop) (B : Set V) (t r m : ℕ) (v : ℕ → V) : Prop where
  core : Core R B
  mem : ∀ i, i < r+t → v i ∈ B
  inj : ∀ i, i < r+t → ∀ j, j < r+t → v i = v j → i = j
  ban : ∀ l, Ear R B l → ¬ Forbidden m l.length
  apart : TestJ t r → ∀ l, Valid r l → ¬ Ear R B (l.map v)
  small : t ≠ 0 → ∀ l, Valid r l → 5 ≤ l.length → ¬ RingPath R B (l.map v)
  cover : ∀ q s, Valid (r+t) q →
    ((s = [] ∧ t ≠ 0 ∧ ((q.length = r ∧ ∀ i ∈ q, i < r) ∨ r = 0)) ∨
    (Valid (r+t) s ∧ (∀ i ∈ q, i ∉ s) ∧
      ((t = 0 ∧ s.length = 1 ∧ q.length = 4) ∨
       (t = 4 ∧ r = 1 ∧ s.length = 4 ∧ q.length = 1)))) →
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

lemma tightNbr (c : Core R B) (h : Ear R B l) (len : l.length = 5) :
    (∀ x, l.head? = some x → ∀ y, ∃ z ∈ B, R z x ∧ z ≠ y) ∧
    (∀ x, l.getLast? = some x → ∀ y, ∃ z ∈ B, R x z ∧ z ≠ y) := by
  obtain ⟨a,b,i,j,⟨u,iu,e⟩,v,iv,f⟩ := h.2
  constructor
  · intro x ix y
    rw [i] at ix
    cases ix
    obtain ⟨z,g,m⟩ := c.din a [y,v] (by simp)
    simp at m
    exact ⟨z,by by_contra w; exact m.2 (c.tight l a b z v h.1 i j w iv g f len),g,m.1⟩
  · intro x ix y
    rw [j] at ix
    cases ix
    obtain ⟨z,g,m⟩ := c.dout b [y,u] (by simp)
    simp at m
    exact ⟨z,by by_contra w; exact m.2 (c.tight l a b u z h.1 i j iu w e g len).symm,g,m.1⟩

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
      (if ex.length = 2 then (¬ tag (ins R B v) (ins (flip R) B v) (side q w) w) →
        Block (incident (arcs R v) (side q w) w) ex (List.range (r+t))
       else if ex.length = 1 then Through (arcs R v) (ins R B v) (ins (flip R) B v) p
        (Block (incident (arcs R v) (side q w) w) ex (List.range (r+t)))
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
    have sz : (ex.map v).length ≤ 2 := by simp [hl]
    by_cases g : w = 0
    · obtain ⟨y,e,f⟩ := u.core.din x _ sz
      exact ⟨y,by by_contra hy; exact no (by simpa [tag,g,ins,x] using (show Entry R B x from ⟨y,hy,e⟩)),
        by simpa [incident,g] using e,f⟩
    · obtain ⟨y,e,f⟩ := u.core.dout x _ sz
      exact ⟨y,by by_contra hy; exact no (by simpa [tag,g,ins,x] using (show Entry (flip R) B x from ⟨y,hy,e⟩)),
        by simpa [incident,g,flip] using e,f⟩
  · split
    · rename_i hl
      obtain ⟨_,hp,sz,eq⟩ := (d.resolve_left (by omega)).resolve_left (by omega)
      apply u.thru hp
      intro ep
      apply finish
      have z := tightNbr u.core ep (by simpa using sz)
      obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp hl
      have eqx : x = v (side p w) := congrArg v eq.symm
      rw [hi,eqx]
      by_cases g : w = 0
      · simpa [side,incident,g] using z.1 _ (hdMap v hp.1) (v i)
      · simpa [side,incident,g] using z.2 _ (tlMap v hp.1) (v i)
    · apply finish
      have hz : ex.length = 0 := by rcases d with h|h|⟨h,_⟩ <;> omega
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


-- A singleton ear on a five-cycle.
private theorem case05x1 (H : Rules 0 5 0 g e f)
    (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (v41 : g 4 0) (v101 : e 0) (v111 : f 0) (u11 : ¬ g 1 0) (u5 : ¬ g 0 4) (u12 : ¬ g 1 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u45 : ¬ g 4 4) (v42 : g 4 1) : False :=
  let u15 : ¬ g 1 4 := fun v15 => (H.o 1 4) v15 v42;
  let v112 : f 1 := bc (fun u112 => (H.d [2,3,4,1] [0] 1 [2,3] [] (by decide)) v101 v111 v24 v35 v42 u112 u11 u12 u15);
  let v105 : e 4 := bc (fun u105 => (H.d [4,1,2,3] [0] 0 [2,3] [] (by decide)) v101 v111 v42 v13 v24 u105 u5 u15 u45);
  splitP (g 2 4) (fun v25 =>
  let u43 : ¬ g 4 2 := fun v43 => (H.o 2 4) v25 v43;
  let v103 : e 2 := bc (fun u103 => (H.d [2,3,4,1] [0] 0 [0,1] [] (by decide)) v101 v111 v24 v35 v42 u103 u23 u33 u43);
  let v3 : g 0 2 := bc (fun u3 => (H.d [2,3,4,1] [0] 0 [1] [2,3,4,0,1] (by decide)) v101 v111 v24 v35 v42 v103 v24 v35 v41 v2 v112 u3 u23 u33 u43);
  let v14 : g 1 3 := bc (fun u14 => (H.d [2,3,4,1] [0] 1 [2] [0,2,3,4,1] (by decide)) v101 v111 v24 v35 v42 v101 v3 v24 v35 v42 v112 u11 u12 u14 u15);
  let u31 : ¬ g 3 0 := fun v31 => (H.h [2,3,4,0,1] [2,4,1,3,0] [0,2,3,4,1] (by decide)) v103 v24 v35 v41 v2 v112 v103 v25 v42 v14 v31 v111 v101 v3 v24 v35 v42 v112;
  let u32 : ¬ g 3 1 := fun v32 => (H.o 1 3) v14 v32;
  let v114 : f 3 := bc (fun u114 => (H.d [2,4,1,3] [0] 1 [0,4] [] (by decide)) v101 v111 v25 v42 v14 u114 u32 u33 u34);
  (H.d [2,4,1,3] [0] 1 [4] [0,2,4,1,3] (by decide)) v101 v111 v25 v42 v14 v101 v3 v25 v42 v14 v114 u31 u32 u33 u34) (fun u25 =>
  let u114 : ¬ f 3 := fun v114 => (H.d [4,1,2,3] [0] 0 [3] [4,0,1,2,3] (by decide)) v101 v111 v42 v13 v24 v105 v41 v2 v13 v24 v114 u5 u15 u25 u45;
  let u31 : ¬ g 3 0 := fun v31 => (H.d [4,1,2,3] [0] 0 [3] [4,1,2,3,0] (by decide)) v101 v111 v42 v13 v24 v105 v42 v13 v24 v31 v111 u5 u15 u25 u45;
  (H.d [4,1,2,3] [0] 1 [1,4] [] (by decide)) v101 v111 v42 v13 v24 u114 u31 u33 u34)

private theorem case05x2 (H : Rules 0 5 0 g e f)
    (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (v41 : g 4 0) (v101 : e 0) (v111 : f 0) (u11 : ¬ g 1 0) (u5 : ¬ g 0 4) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u42 : ¬ g 4 1) : False :=
  let v102 : e 1 := bc (fun u102 => (H.d [1,2,3,4] [0] 0 [0,3] [] (by decide)) v101 v111 v13 v24 v35 u102 u12 u22 u42);
  let v32 : g 3 1 := bc (fun u32 => (H.d [1,2,3,4] [0] 0 [0] [1,2,3,4,0] (by decide)) v101 v111 v13 v24 v35 v102 v13 v24 v35 v41 v111 u12 u22 u32 u42);
  let v115 : f 4 := bc (fun u115 => (H.d [1,2,3,4] [0] 1 [0,2] [] (by decide)) v101 v111 v13 v24 v35 u115 u42 u44 u45);
  let v43 : g 4 2 := bc (fun u43 => (H.d [1,2,3,4] [0] 1 [0] [0,1,2,3,4] (by decide)) v101 v111 v13 v24 v35 v101 v2 v13 v24 v35 v115 u42 u43 u44 u45);
  let u14 : ¬ g 1 3 := fun v14 => (H.o 1 3) v14 v32;
  let u25 : ¬ g 2 4 := fun v25 => (H.o 2 4) v25 v43;
  let v105 : e 4 := bc (fun u105 => (H.d [4,2,3,1] [0] 0 [1,3] [] (by decide)) v101 v111 v43 v24 v32 u105 u5 u25 u45);
  let v112 : f 1 := bc (fun u112 => (H.d [4,2,3,1] [0] 1 [2,4] [] (by decide)) v101 v111 v43 v24 v32 u112 u11 u12 u14);
  splitP (g 1 4) (fun v15 =>
  let v104 : e 3 := bc (fun u104 => (H.d [3,1,4,2] [0] 0 [0,2] [] (by decide)) v101 v111 v32 v15 v43 u104 u14 u34 u44);
  let v113 : f 2 := bc (fun u113 => (H.d [3,1,4,2] [0] 1 [0,3] [] (by decide)) v101 v111 v32 v15 v43 u113 u22 u23 u25);
  let v21 : g 2 0 := bc (fun u21 => (H.d [3,1,4,2] [0] 1 [3] [3,4,0,1,2] (by decide)) v101 v111 v32 v15 v43 v104 v35 v41 v2 v13 v113 u21 u22 u23 u25);
  let v4 : g 0 3 := bc (fun u4 => (H.d [3,4,2,0] [1] 0 [2] [3,1,4,2,0] (by decide)) v102 v112 v35 v43 v21 v104 v32 v15 v43 v21 v111 u4 u14 u34 u44);
  (H.h [3,4,0,1,2] [3,1,4,2,0] [0,3,1,4,2] (by decide)) v104 v35 v41 v2 v13 v113 v104 v32 v15 v43 v21 v111 v101 v4 v32 v15 v43 v113) (fun u15 =>
  let u3 : ¬ g 0 2 := fun v3 => (H.d [4,2,3,1] [0] 0 [3] [4,0,2,3,1] (by decide)) v101 v111 v43 v24 v32 v105 v41 v3 v24 v32 v112 u5 u15 u25 u45;
  let u103 : ¬ e 2 := fun v103 => (H.d [4,2,3,1] [0] 1 [2] [2,3,4,0,1] (by decide)) v101 v111 v43 v24 v32 v103 v24 v35 v41 v2 v112 u11 u12 u14 u15;
  (H.d [2,3,4,0] [1] 0 [1,4] [] (by decide)) v102 v112 v24 v35 v41 u103 u3 u23 u33)

private theorem case05 (H : Rules 0 5 0 g e f) : Start 0 5 g e f :=
  fun v2 v13 v24 v35 v41 v101 v111 =>
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u5 : ¬ g 0 4 := fun v5 => (H.o 0 4) v5 v41;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  let u22 : ¬ g 2 1 := fun v22 => (H.o 1 2) v13 v22;
  let u23 : ¬ g 2 2 := fun v23 => (H.o 2 2) v23 v23;
  let u33 : ¬ g 3 2 := fun v33 => (H.o 2 3) v24 v33;
  let u34 : ¬ g 3 3 := fun v34 => (H.o 3 3) v34 v34;
  let u44 : ¬ g 4 3 := fun v44 => (H.o 3 4) v35 v44;
  let u45 : ¬ g 4 4 := fun v45 => (H.o 4 4) v45 v45;
  splitP (g 4 1) (fun v42 => case05x1 H v2 v13 v24 v35 v41 v101 v111 u11 u5 u12 u23 u33 u34 u45 v42) (fun u42 => case05x2 H v2 v13 v24 v35 v41 v101 v111 u11 u5 u12 u22 u23 u33 u34 u44 u45 u42)

-- Ear of size 1, longest remaining path of size 5.
private theorem case15x1 (H : Rules 1 5 0 g e f)
    (v106 : e 5) (v116 : f 5) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (v42 : g 4 1) (v21 : g 2 0) : False :=
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  let u4 : ¬ g 0 3 := fun v4 => (H.c [0,3,4,1,2] (by decide)) v4 v35 v42 v13 v21;
  splitP (g 1 3) (fun v14 =>
  let u43 : ¬ g 4 2 := fun v43 => (H.c [0,1,3,4,2] (by decide)) v2 v14 v35 v43 v21;
  let v103 : e 2 := bc (fun u103 => (H.d [2,0,1,3,4] [] 0 [1,5] [] (by decide)) v21 v2 v14 v35 u103 u3 u23 u33 u43);
  let v115 : f 4 := bc (fun u115 => (H.d [2,0,1,3,4] [] 1 [1,5] [] (by decide)) v21 v2 v14 v35 u115 u41 u43 u44 u45);
  let v46 : g 4 5 := bc (fun u46 => (H.d [2,0,1,3,4] [] 1 [1] [2,0,1,3,4] (by decide)) v21 v2 v14 v35 v103 v21 v2 v14 v35 v115 u41 u43 u44 u45 u46);
  let u51 : ¬ g 5 0 := fun v51 => (H.a [5,0,1,2,3,4] (by decide)) v106 v51 v2 v13 v24 v35 v115;
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5] (by decide)) v101 v2 v13 v24 v35 v46 v116;
  (H.d [0,1,2,3,4] [] 0 [2,3] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u41 u51) (fun u14 =>
  let v104 : e 3 := bc (fun u104 => (H.d [3,4,1,2,0] [] 0 [2,5] [] (by decide)) v35 v42 v13 v21 u104 u4 u14 u34 u44);
  let u6 : ¬ g 0 5 := fun v6 => (H.a [3,4,1,2,0,5] (by decide)) v104 v35 v42 v13 v21 v6 v116;
  let v111 : f 0 := bc (fun u111 => (H.d [3,4,1,2,0] [] 1 [1,4] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u4 u6);
  let u54 : ¬ g 5 3 := fun v54 => (H.a [5,3,4,1,2,0] (by decide)) v106 v54 v35 v42 v13 v21 v111;
  (H.d [3,4,1,2,0] [] 0 [2] [3,4,1,2,0] (by decide)) v35 v42 v13 v21 v104 v35 v42 v13 v21 v111 u4 u14 u34 u44 u54)

private theorem case15 (H : Rules 1 5 0 g e f) : Start 1 5 g e f :=
  fun v106 v116 v2 v13 v24 v35 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u23 : ¬ g 2 2 := fun v23 => (H.o 2 2) v23 v23;
  let u33 : ¬ g 3 2 := fun v33 => (H.o 2 3) v24 v33;
  let u34 : ¬ g 3 3 := fun v34 => (H.o 3 3) v34 v34;
  let u44 : ¬ g 4 3 := fun v44 => (H.o 3 4) v35 v44;
  let u45 : ¬ g 4 4 := fun v45 => (H.o 4 4) v45 v45;
  let u41 : ¬ g 4 0 := fun v41 => (H.c [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v41;
  splitP (g 4 1) (fun v42 =>
  splitP (g 2 0) (fun v21 => case15x1 H v106 v116 v2 v13 v24 v35 u1 u11 u23 u33 u34 u44 u45 u41 v42 v21) (fun u21 =>
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3,4] [] 0 [3,5] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u21 u41);
  let u46 : ¬ g 4 5 := fun v46 => (H.a [0,1,2,3,4,5] (by decide)) v101 v2 v13 v24 v35 v46 v116;
  let v115 : f 4 := bc (fun u115 => (H.d [0,1,2,3,4] [] 1 [1,2] [] (by decide)) v2 v13 v24 v35 u115 u41 u44 u45 u46);
  let u51 : ¬ g 5 0 := fun v51 => (H.a [5,0,1,2,3,4] (by decide)) v106 v51 v2 v13 v24 v35 v115;
  (H.d [0,1,2,3,4] [] 0 [3] [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v101 v2 v13 v24 v35 v115 u1 u11 u21 u41 u51)) (fun u42 =>
  let v115 : f 4 := bc (fun u115 => (H.d [0,1,2,3,4] [] 1 [2,5] [] (by decide)) v2 v13 v24 v35 u115 u41 u42 u44 u45);
  let u51 : ¬ g 5 0 := fun v51 => (H.a [5,0,1,2,3,4] (by decide)) v106 v51 v2 v13 v24 v35 v115;
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3,4] [] 0 [2,3] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u41 u51);
  let v46 : g 4 5 := bc (fun u46 => (H.d [0,1,2,3,4] [] 1 [2] [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v101 v2 v13 v24 v35 v115 u41 u42 u44 u45 u46);
  (H.a [0,1,2,3,4,5] (by decide)) v101 v2 v13 v24 v35 v46 v116)

-- Ear of size 2, longest remaining path of size 5.
private theorem case25x1 (H : Rules 2 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u41 : ¬ g 4 0) (v43 : g 4 2) (u25 : ¬ g 2 4) (v14 : g 1 3) : False :=
  let u21 : ¬ g 2 0 := fun v21 => (H.c [0,1,3,4,2] (by decide)) v2 v14 v35 v43 v21;
  splitP (e 0) (fun v101 =>
  let u26 : ¬ g 2 5 := fun v26 => (H.a [0,1,3,4,2,5,6] (by decide)) v101 v2 v14 v35 v43 v26 v57 v117;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [0,1,3,4,2,6] (by decide)) v101 v2 v14 v35 v43 v27 v117;
  let v113 : f 2 := bc (fun u113 => (H.d [0,1,3,4,2] [] 1 [0,3] [] (by decide)) v2 v14 v35 v43 u113 u22 u23 u25 u26 u27);
  (H.d [0,1,3,4,2] [] 1 [3] [0,1,3,4,2] (by decide)) v2 v14 v35 v43 v101 v2 v14 v35 v43 v113 u21 u22 u23 u25 u26 u27) (fun u101 =>
  let v61 : g 6 0 := bc (fun u61 => (H.d [0,1,2,3,4] [] 0 [3,5] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u21 u41 u61);
  let v51 : g 5 0 := bc (fun u51 => (H.d [0,1,2,3,4] [] 0 [3,6] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u21 u41 u51);
  let u113 : ¬ f 2 := fun v113 => (H.a [5,0,1,3,4,2] (by decide)) v106 v51 v2 v14 v35 v43 v113;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [5,0,1,3,4,2,6] (by decide)) v106 v51 v2 v14 v35 v43 v27 v117;
  let u26 : ¬ g 2 5 := fun v26 => (H.c [5,6,0,1,3,4,2] (by decide)) v57 v61 v2 v14 v35 v43 v26;
  (H.d [0,1,3,4,2] [] 1 [0,3] [] (by decide)) v2 v14 v35 v43 u113 u22 u23 u25 u26 u27)

private theorem case25x2 (H : Rules 2 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v24 : g 2 3) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u45 : ¬ g 4 4) (v31 : g 3 0) (v43 : g 4 2) (u25 : ¬ g 2 4) (u15 : ¬ g 1 4) (u14 : ¬ g 1 3) : False :=
  splitP (f 1) (fun v112 =>
  let u55 : ¬ g 5 4 := fun v55 => (H.a [5,4,2,3,0,1] (by decide)) v106 v55 v43 v24 v31 v2 v112;
  let u65 : ¬ g 6 4 := fun v65 => (H.a [5,6,4,2,3,0,1] (by decide)) v106 v57 v65 v43 v24 v31 v2 v112;
  let v105 : e 4 := bc (fun u105 => (H.d [4,2,3,0,1] [] 0 [0,3] [] (by decide)) v43 v24 v31 v2 u105 u15 u25 u45 u55 u65);
  let u16 : ¬ g 1 5 := fun v16 => (H.a [4,2,3,0,1,5,6] (by decide)) v105 v43 v24 v31 v2 v16 v57 v117;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,2,3,0,1,6] (by decide)) v105 v43 v24 v31 v2 v17 v117;
  (H.d [4,2,3,0,1] [] 1 [2] [4,2,3,0,1] (by decide)) v43 v24 v31 v2 v105 v43 v24 v31 v2 v112 u11 u12 u14 u15 u16 u17) (fun u112 =>
  let v17 : g 1 6 := bc (fun u17 => (H.d [4,2,3,0,1] [] 1 [2,5] [] (by decide)) v43 v24 v31 v2 u112 u11 u12 u14 u15 u17);
  let v16 : g 1 5 := bc (fun u16 => (H.d [4,2,3,0,1] [] 1 [2,6] [] (by decide)) v43 v24 v31 v2 u112 u11 u12 u14 u15 u16);
  let u105 : ¬ e 4 := fun v105 => (H.a [4,2,3,0,1,5,6] (by decide)) v105 v43 v24 v31 v2 v16 v57 v117;
  let u55 : ¬ g 5 4 := fun v55 => (H.a [5,4,2,3,0,1,6] (by decide)) v106 v55 v43 v24 v31 v2 v17 v117;
  let u65 : ¬ g 6 4 := fun v65 => (H.c [5,6,4,2,3,0,1] (by decide)) v57 v65 v43 v24 v31 v2 v16;
  (H.d [4,2,3,0,1] [] 0 [0,3] [] (by decide)) v43 v24 v31 v2 u105 u15 u25 u45 u55 u65)

private theorem case25x3 (H : Rules 2 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (u43 : ¬ g 4 2) : False :=
  splitP (f 4) (fun v115 =>
  let u51 : ¬ g 5 0 := fun v51 => (H.a [5,0,1,2,3,4] (by decide)) v106 v51 v2 v13 v24 v35 v115;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [5,6,0,1,2,3,4] (by decide)) v106 v57 v61 v2 v13 v24 v35 v115;
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3,4] [] 0 [2,3] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u41 u51 u61);
  let u46 : ¬ g 4 5 := fun v46 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u47 : ¬ g 4 6 := fun v47 => (H.a [0,1,2,3,4,6] (by decide)) v101 v2 v13 v24 v35 v47 v117;
  (H.d [0,1,2,3,4] [] 1 [1] [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v101 v2 v13 v24 v35 v115 u41 u43 u44 u45 u46 u47) (fun u115 =>
  let v47 : g 4 6 := bc (fun u47 => (H.d [0,1,2,3,4] [] 1 [1,5] [] (by decide)) v2 v13 v24 v35 u115 u41 u43 u44 u45 u47);
  let v46 : g 4 5 := bc (fun u46 => (H.d [0,1,2,3,4] [] 1 [1,6] [] (by decide)) v2 v13 v24 v35 u115 u41 u43 u44 u45 u46);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [5,0,1,2,3,4,6] (by decide)) v106 v51 v2 v13 v24 v35 v47 v117;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [5,6,0,1,2,3,4] (by decide)) v57 v61 v2 v13 v24 v35 v46;
  (H.d [0,1,2,3,4] [] 0 [2,3] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u41 u51 u61)

private theorem case25x4 (H : Rules 2 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (u31 : ¬ g 3 0) : False :=
  splitP (e 0) (fun v101 =>
  let u46 : ¬ g 4 5 := fun v46 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u47 : ¬ g 4 6 := fun v47 => (H.a [0,1,2,3,4,6] (by decide)) v101 v2 v13 v24 v35 v47 v117;
  let v115 : f 4 := bc (fun u115 => (H.d [0,1,2,3,4] [] 1 [1,2] [] (by decide)) v2 v13 v24 v35 u115 u41 u44 u45 u46 u47);
  let u51 : ¬ g 5 0 := fun v51 => (H.a [5,0,1,2,3,4] (by decide)) v106 v51 v2 v13 v24 v35 v115;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [5,6,0,1,2,3,4] (by decide)) v106 v57 v61 v2 v13 v24 v35 v115;
  (H.d [0,1,2,3,4] [] 0 [2] [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v101 v2 v13 v24 v35 v115 u1 u11 u31 u41 u51 u61) (fun u101 =>
  let v61 : g 6 0 := bc (fun u61 => (H.d [0,1,2,3,4] [] 0 [2,5] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u31 u41 u61);
  let v51 : g 5 0 := bc (fun u51 => (H.d [0,1,2,3,4] [] 0 [2,6] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u31 u41 u51);
  let u115 : ¬ f 4 := fun v115 => (H.a [5,0,1,2,3,4] (by decide)) v106 v51 v2 v13 v24 v35 v115;
  let u47 : ¬ g 4 6 := fun v47 => (H.a [5,0,1,2,3,4,6] (by decide)) v106 v51 v2 v13 v24 v35 v47 v117;
  let u46 : ¬ g 4 5 := fun v46 => (H.c [5,6,0,1,2,3,4] (by decide)) v57 v61 v2 v13 v24 v35 v46;
  (H.d [0,1,2,3,4] [] 1 [1,2] [] (by decide)) v2 v13 v24 v35 u115 u41 u44 u45 u46 u47)

private theorem case25 (H : Rules 2 5 0 g e f) : Start 2 5 g e f :=
  fun v106 v57 v117 v2 v13 v24 v35 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  let u22 : ¬ g 2 1 := fun v22 => (H.o 1 2) v13 v22;
  let u23 : ¬ g 2 2 := fun v23 => (H.o 2 2) v23 v23;
  let u44 : ¬ g 4 3 := fun v44 => (H.o 3 4) v35 v44;
  let u45 : ¬ g 4 4 := fun v45 => (H.o 4 4) v45 v45;
  let u41 : ¬ g 4 0 := fun v41 => (H.c [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v41;
  splitP (g 3 0) (fun v31 =>
  splitP (g 4 2) (fun v43 =>
  let u25 : ¬ g 2 4 := fun v25 => (H.o 2 4) v25 v43;
  let u15 : ¬ g 1 4 := fun v15 => (H.c [0,1,4,2,3] (by decide)) v2 v15 v43 v24 v31;
  splitP (g 1 3) (fun v14 => case25x1 H v106 v57 v117 v2 v13 v24 v35 u1 u11 u22 u23 u41 v43 u25 v14) (fun u14 => case25x2 H v106 v57 v117 v2 v24 u11 u12 u45 v31 v43 u25 u15 u14)) (fun u43 => case25x3 H v106 v57 v117 v2 v13 v24 v35 u1 u11 u44 u45 u41 u43)) (fun u31 => case25x4 H v106 v57 v117 v2 v13 v24 v35 u1 u11 u44 u45 u41 u31)

-- Ear of size 3, longest remaining path of size 5.
private theorem case35x1 (H : Rules 3 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (v21 : g 2 0) (u3 : ¬ g 0 2) (v14 : g 1 3) (u43 : ¬ g 4 2) (u46 : ¬ g 4 5) : False :=
  splitP (f 4) (fun v115 =>
  let u53 : ¬ g 5 2 := fun v53 => (H.a [5,2,0,1,3,4] (by decide)) v106 v53 v21 v2 v14 v35 v115;
  let u63 : ¬ g 6 2 := fun v63 => (H.a [5,6,2,0,1,3,4] (by decide)) v106 v57 v63 v21 v2 v14 v35 v115;
  let u73 : ¬ g 7 2 := fun v73 => (H.a [5,6,7,2,0,1,3,4] (by decide)) v106 v57 v68 v73 v21 v2 v14 v35 v115;
  let v103 : e 2 := bc (fun u103 => (H.d [2,0,1,3,4] [] 0 [1,3] [] (by decide)) v21 v2 v14 v35 u103 u3 u23 u43 u53 u63 u73);
  (H.d [2,0,1,3,4] [] 0 [1] [2,0,1,3,4] (by decide)) v21 v2 v14 v35 v103 v21 v2 v14 v35 v115 u3 u23 u33 u43 u53 u63 u73) (fun u115 =>
  let v48 : g 4 7 := bc (fun u48 => (H.d [0,1,2,3,4] [] 1 [1,6] [] (by decide)) v2 v13 v24 v35 u115 u41 u43 u44 u45 u46 u48);
  let v47 : g 4 6 := bc (fun u47 => (H.d [0,1,2,3,4] [] 1 [1,7] [] (by decide)) v2 v13 v24 v35 u115 u41 u43 u44 u45 u46 u47);
  let u53 : ¬ g 5 2 := fun v53 => (H.a [5,2,0,1,3,4,6,7] (by decide)) v106 v53 v21 v2 v14 v35 v47 v68 v118;
  let u103 : ¬ e 2 := fun v103 => (H.a [2,0,1,3,4,6,7] (by decide)) v103 v21 v2 v14 v35 v47 v68 v118;
  let u63 : ¬ g 6 2 := fun v63 => (H.a [5,6,2,0,1,3,4,7] (by decide)) v106 v57 v63 v21 v2 v14 v35 v48 v118;
  let u73 : ¬ g 7 2 := fun v73 => (H.c [6,7,2,0,1,3,4] (by decide)) v68 v73 v21 v2 v14 v35 v47;
  (H.d [2,0,1,3,4] [] 0 [1,3] [] (by decide)) v21 v2 v14 v35 u103 u3 u23 u43 u53 u63 u73)

private theorem case35x2 (H : Rules 3 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v13 : g 1 2) (v35 : g 3 4) (u1 : ¬ g 0 0) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (v42 : g 4 1) (v21 : g 2 0) (u3 : ¬ g 0 2) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u54 : ¬ g 5 3) : False :=
  splitP (e 3) (fun v104 =>
  let u6 : ¬ g 0 5 := fun v6 => (H.a [3,4,1,2,0,5,6,7] (by decide)) v104 v35 v42 v13 v21 v6 v57 v68 v118;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [3,4,1,2,0,6,7] (by decide)) v104 v35 v42 v13 v21 v7 v68 v118;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [3,4,1,2,0,7] (by decide)) v104 v35 v42 v13 v21 v8 v118;
  let v111 : f 0 := bc (fun u111 => (H.d [3,4,1,2,0] [] 1 [1,4] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u4 u6 u7 u8);
  let u64 : ¬ g 6 3 := fun v64 => (H.a [5,6,3,4,1,2,0] (by decide)) v106 v57 v64 v35 v42 v13 v21 v111;
  let u74 : ¬ g 7 3 := fun v74 => (H.a [5,6,7,3,4,1,2,0] (by decide)) v106 v57 v68 v74 v35 v42 v13 v21 v111;
  (H.d [3,4,1,2,0] [] 0 [2] [3,4,1,2,0] (by decide)) v35 v42 v13 v21 v104 v35 v42 v13 v21 v111 u4 u14 u34 u44 u54 u64 u74) (fun u104 =>
  let v74 : g 7 3 := bc (fun u74 => (H.d [3,4,1,2,0] [] 0 [2,6] [] (by decide)) v35 v42 v13 v21 u104 u4 u14 u34 u44 u54 u74);
  let v64 : g 6 3 := bc (fun u64 => (H.d [3,4,1,2,0] [] 0 [2,7] [] (by decide)) v35 v42 v13 v21 u104 u4 u14 u34 u44 u54 u64);
  let u111 : ¬ f 0 := fun v111 => (H.a [5,6,3,4,1,2,0] (by decide)) v106 v57 v64 v35 v42 v13 v21 v111;
  let u6 : ¬ g 0 5 := fun v6 => (H.c [5,6,3,4,1,2,0] (by decide)) v57 v64 v35 v42 v13 v21 v6;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [5,6,3,4,1,2,0,7] (by decide)) v106 v57 v64 v35 v42 v13 v21 v8 v118;
  let u7 : ¬ g 0 6 := fun v7 => (H.c [6,7,3,4,1,2,0] (by decide)) v68 v74 v35 v42 v13 v21 v7;
  (H.d [3,4,1,2,0] [] 1 [1,4] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u4 u6 u7 u8)

private theorem case35x3 (H : Rules 3 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (v42 : g 4 1) (v21 : g 2 0) : False :=
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  let u4 : ¬ g 0 3 := fun v4 => (H.c [0,3,4,1,2] (by decide)) v4 v35 v42 v13 v21;
  splitP (g 1 3) (fun v14 =>
  let u43 : ¬ g 4 2 := fun v43 => (H.c [0,1,3,4,2] (by decide)) v2 v14 v35 v43 v21;
  splitP (g 4 5) (fun v46 =>
  let u103 : ¬ e 2 := fun v103 => (H.a [2,0,1,3,4,5,6,7] (by decide)) v103 v21 v2 v14 v35 v46 v57 v68 v118;
  let u63 : ¬ g 6 2 := fun v63 => (H.c [5,6,2,0,1,3,4] (by decide)) v57 v63 v21 v2 v14 v35 v46;
  let u73 : ¬ g 7 2 := fun v73 => (H.c [5,6,7,2,0,1,3,4] (by decide)) v57 v68 v73 v21 v2 v14 v35 v46;
  (H.d [2,0,1,3,4] [] 0 [1,5] [] (by decide)) v21 v2 v14 v35 u103 u3 u23 u33 u43 u63 u73) (fun u46 => case35x1 H v106 v57 v68 v118 v2 v13 v24 v35 u23 u33 u44 u45 u41 v21 u3 v14 u43 u46)) (fun u14 =>
  splitP (g 5 3) (fun v54 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,3,4,1,2,0] (by decide)) v106 v54 v35 v42 v13 v21 v111;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [5,3,4,1,2,0,6,7] (by decide)) v106 v54 v35 v42 v13 v21 v7 v68 v118;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [5,3,4,1,2,0,7] (by decide)) v106 v54 v35 v42 v13 v21 v8 v118;
  let v6 : g 0 5 := bc (fun u6 => (H.d [3,4,1,2,0] [] 1 [1,4] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u4 u6 u7 u8);
  let u104 : ¬ e 3 := fun v104 => (H.a [3,4,1,2,0,5,6,7] (by decide)) v104 v35 v42 v13 v21 v6 v57 v68 v118;
  let u64 : ¬ g 6 3 := fun v64 => (H.c [5,6,3,4,1,2,0] (by decide)) v57 v64 v35 v42 v13 v21 v6;
  let u74 : ¬ g 7 3 := fun v74 => (H.c [5,6,7,3,4,1,2,0] (by decide)) v57 v68 v74 v35 v42 v13 v21 v6;
  (H.d [3,4,1,2,0] [] 0 [2,5] [] (by decide)) v35 v42 v13 v21 u104 u4 u14 u34 u44 u64 u74) (fun u54 => case35x2 H v106 v57 v68 v118 v13 v35 u1 u34 u44 v42 v21 u3 u4 u14 u54))

private theorem case35x4 (H : Rules 3 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (u21 : ¬ g 2 0) (u51 : ¬ g 5 0) : False :=
  splitP (e 0) (fun v101 =>
  let u46 : ¬ g 4 5 := fun v46 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u47 : ¬ g 4 6 := fun v47 => (H.a [0,1,2,3,4,6,7] (by decide)) v101 v2 v13 v24 v35 v47 v68 v118;
  let u48 : ¬ g 4 7 := fun v48 => (H.a [0,1,2,3,4,7] (by decide)) v101 v2 v13 v24 v35 v48 v118;
  let v115 : f 4 := bc (fun u115 => (H.d [0,1,2,3,4] [] 1 [1,2] [] (by decide)) v2 v13 v24 v35 u115 u41 u44 u45 u46 u47 u48);
  let u61 : ¬ g 6 0 := fun v61 => (H.a [5,6,0,1,2,3,4] (by decide)) v106 v57 v61 v2 v13 v24 v35 v115;
  let u71 : ¬ g 7 0 := fun v71 => (H.a [5,6,7,0,1,2,3,4] (by decide)) v106 v57 v68 v71 v2 v13 v24 v35 v115;
  (H.d [0,1,2,3,4] [] 0 [3] [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v101 v2 v13 v24 v35 v115 u1 u11 u21 u41 u51 u61 u71) (fun u101 =>
  let v71 : g 7 0 := bc (fun u71 => (H.d [0,1,2,3,4] [] 0 [3,6] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u21 u41 u51 u71);
  let v61 : g 6 0 := bc (fun u61 => (H.d [0,1,2,3,4] [] 0 [3,7] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u21 u41 u51 u61);
  let u115 : ¬ f 4 := fun v115 => (H.a [5,6,0,1,2,3,4] (by decide)) v106 v57 v61 v2 v13 v24 v35 v115;
  let u46 : ¬ g 4 5 := fun v46 => (H.c [5,6,0,1,2,3,4] (by decide)) v57 v61 v2 v13 v24 v35 v46;
  let u48 : ¬ g 4 7 := fun v48 => (H.a [5,6,0,1,2,3,4,7] (by decide)) v106 v57 v61 v2 v13 v24 v35 v48 v118;
  let u47 : ¬ g 4 6 := fun v47 => (H.c [6,7,0,1,2,3,4] (by decide)) v68 v71 v2 v13 v24 v35 v47;
  (H.d [0,1,2,3,4] [] 1 [1,2] [] (by decide)) v2 v13 v24 v35 u115 u41 u44 u45 u46 u47 u48)

private theorem case35x5 (H : Rules 3 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (u42 : ¬ g 4 1) (u46 : ¬ g 4 5) : False :=
  splitP (f 4) (fun v115 =>
  let u51 : ¬ g 5 0 := fun v51 => (H.a [5,0,1,2,3,4] (by decide)) v106 v51 v2 v13 v24 v35 v115;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [5,6,0,1,2,3,4] (by decide)) v106 v57 v61 v2 v13 v24 v35 v115;
  let u71 : ¬ g 7 0 := fun v71 => (H.a [5,6,7,0,1,2,3,4] (by decide)) v106 v57 v68 v71 v2 v13 v24 v35 v115;
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3,4] [] 0 [2,3] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u41 u51 u61 u71);
  let u47 : ¬ g 4 6 := fun v47 => (H.a [0,1,2,3,4,6,7] (by decide)) v101 v2 v13 v24 v35 v47 v68 v118;
  let u48 : ¬ g 4 7 := fun v48 => (H.a [0,1,2,3,4,7] (by decide)) v101 v2 v13 v24 v35 v48 v118;
  (H.d [0,1,2,3,4] [] 1 [2] [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v101 v2 v13 v24 v35 v115 u41 u42 u44 u45 u46 u47 u48) (fun u115 =>
  let v48 : g 4 7 := bc (fun u48 => (H.d [0,1,2,3,4] [] 1 [2,6] [] (by decide)) v2 v13 v24 v35 u115 u41 u42 u44 u45 u46 u48);
  let v47 : g 4 6 := bc (fun u47 => (H.d [0,1,2,3,4] [] 1 [2,7] [] (by decide)) v2 v13 v24 v35 u115 u41 u42 u44 u45 u46 u47);
  let u51 : ¬ g 5 0 := fun v51 => (H.a [5,0,1,2,3,4,6,7] (by decide)) v106 v51 v2 v13 v24 v35 v47 v68 v118;
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,6,7] (by decide)) v101 v2 v13 v24 v35 v47 v68 v118;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [5,6,0,1,2,3,4,7] (by decide)) v106 v57 v61 v2 v13 v24 v35 v48 v118;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [6,7,0,1,2,3,4] (by decide)) v68 v71 v2 v13 v24 v35 v47;
  (H.d [0,1,2,3,4] [] 0 [2,3] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u41 u51 u61 u71)

private theorem case35 (H : Rules 3 5 0 g e f) : Start 3 5 g e f :=
  fun v106 v57 v68 v118 v2 v13 v24 v35 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u23 : ¬ g 2 2 := fun v23 => (H.o 2 2) v23 v23;
  let u33 : ¬ g 3 2 := fun v33 => (H.o 2 3) v24 v33;
  let u34 : ¬ g 3 3 := fun v34 => (H.o 3 3) v34 v34;
  let u44 : ¬ g 4 3 := fun v44 => (H.o 3 4) v35 v44;
  let u45 : ¬ g 4 4 := fun v45 => (H.o 4 4) v45 v45;
  let u41 : ¬ g 4 0 := fun v41 => (H.c [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v41;
  splitP (g 4 1) (fun v42 =>
  splitP (g 2 0) (fun v21 => case35x3 H v106 v57 v68 v118 v2 v13 v24 v35 u1 u23 u33 u34 u44 u45 u41 v42 v21) (fun u21 =>
  splitP (g 5 0) (fun v51 =>
  let u115 : ¬ f 4 := fun v115 => (H.a [5,0,1,2,3,4] (by decide)) v106 v51 v2 v13 v24 v35 v115;
  let u47 : ¬ g 4 6 := fun v47 => (H.a [5,0,1,2,3,4,6,7] (by decide)) v106 v51 v2 v13 v24 v35 v47 v68 v118;
  let u48 : ¬ g 4 7 := fun v48 => (H.a [5,0,1,2,3,4,7] (by decide)) v106 v51 v2 v13 v24 v35 v48 v118;
  let v46 : g 4 5 := bc (fun u46 => (H.d [0,1,2,3,4] [] 1 [1,2] [] (by decide)) v2 v13 v24 v35 u115 u41 u44 u45 u46 u47 u48);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [5,6,0,1,2,3,4] (by decide)) v57 v61 v2 v13 v24 v35 v46;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [5,6,7,0,1,2,3,4] (by decide)) v57 v68 v71 v2 v13 v24 v35 v46;
  (H.d [0,1,2,3,4] [] 0 [3,5] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u21 u41 u61 u71) (fun u51 => case35x4 H v106 v57 v68 v118 v2 v13 v24 v35 u1 u11 u44 u45 u41 u21 u51))) (fun u42 =>
  splitP (g 4 5) (fun v46 =>
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [5,6,0,1,2,3,4] (by decide)) v57 v61 v2 v13 v24 v35 v46;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [5,6,7,0,1,2,3,4] (by decide)) v57 v68 v71 v2 v13 v24 v35 v46;
  let v51 : g 5 0 := bc (fun u51 => (H.d [0,1,2,3,4] [] 0 [2,3] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u41 u51 u61 u71);
  let u115 : ¬ f 4 := fun v115 => (H.a [5,0,1,2,3,4] (by decide)) v106 v51 v2 v13 v24 v35 v115;
  let u47 : ¬ g 4 6 := fun v47 => (H.a [5,0,1,2,3,4,6,7] (by decide)) v106 v51 v2 v13 v24 v35 v47 v68 v118;
  let u48 : ¬ g 4 7 := fun v48 => (H.a [5,0,1,2,3,4,7] (by decide)) v106 v51 v2 v13 v24 v35 v48 v118;
  (H.d [0,1,2,3,4] [] 1 [2,5] [] (by decide)) v2 v13 v24 v35 u115 u41 u42 u44 u45 u47 u48) (fun u46 => case35x5 H v106 v57 v68 v118 v2 v13 v24 v35 u1 u11 u44 u45 u41 u42 u46))

-- Ear of size 4, longest remaining path of size 5.
private theorem case45x1 (H : Rules 4 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (v21 : g 2 0) (u3 : ¬ g 0 2) (u4 : ¬ g 0 3) (u9 : ¬ g 0 8) (v43 : g 4 2) (v42 : g 4 1) (u14 : ¬ g 1 3) (u15 : ¬ g 1 4) (u5 : ¬ g 0 4) (u84 : ¬ g 8 3) (u54 : ¬ g 5 3) : False :=
  splitP (g 6 3) (fun v64 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,6,3,4,1,2,0] (by decide)) v106 v57 v64 v35 v42 v13 v21 v111;
  let u6 : ¬ g 0 5 := fun v6 => (H.c [5,6,3,4,1,2,0] (by decide)) v57 v64 v35 v42 v13 v21 v6;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [5,6,3,4,1,2,0,7,8] (by decide)) v106 v57 v64 v35 v42 v13 v21 v8 v79 v119;
  (H.d [3,4,1,2,0] [] 1 [1,6] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u4 u5 u6 u8 u9) (fun u64 =>
  let v104 : e 3 := bc (fun u104 => (H.d [3,4,1,2,0] [] 0 [2,7] [] (by decide)) v35 v42 v13 v21 u104 u4 u14 u34 u44 u54 u64 u84);
  let u16 : ¬ g 1 5 := fun v16 => (H.a [3,4,2,0,1,5,6,7,8] (by decide)) v104 v35 v43 v21 v2 v16 v57 v68 v79 v119;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [3,4,2,0,1,6,7,8] (by decide)) v104 v35 v43 v21 v2 v17 v68 v79 v119;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [3,4,2,0,1,7,8] (by decide)) v104 v35 v43 v21 v2 v18 v79 v119;
  let u19 : ¬ g 1 8 := fun v19 => (H.a [3,4,2,0,1,8] (by decide)) v104 v35 v43 v21 v2 v19 v119;
  let v112 : f 1 := bc (fun u112 => (H.d [3,4,2,0,1] [] 1 [2,3] [] (by decide)) v35 v43 v21 v2 u112 u11 u12 u15 u16 u17 u18 u19);
  (H.d [3,4,2,0,1] [] 1 [2] [3,4,2,0,1] (by decide)) v35 v43 v21 v2 v104 v35 v43 v21 v2 v112 u11 u12 u14 u15 u16 u17 u18 u19)

private theorem case45x2 (H : Rules 4 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (v31 : g 3 0) (v21 : g 2 0) (u3 : ¬ g 0 2) (u4 : ¬ g 0 3) (u9 : ¬ g 0 8) (u115 : ¬ f 4) (u46 : ¬ g 4 5) (u47 : ¬ g 4 6) (u48 : ¬ g 4 7) (v43 : g 4 2) : False :=
  let v42 : g 4 1 := bc (fun u42 => (H.d [0,1,2,3,4] [] 1 [2,8] [] (by decide)) v2 v13 v24 v35 u115 u41 u42 u44 u45 u46 u47 u48);
  let u14 : ¬ g 1 3 := fun v14 => (H.c [0,1,3,4,2] (by decide)) v2 v14 v35 v43 v21;
  let u15 : ¬ g 1 4 := fun v15 => (H.c [0,1,4,2,3] (by decide)) v2 v15 v43 v24 v31;
  let u5 : ¬ g 0 4 := fun v5 => (H.c [0,4,1,2,3] (by decide)) v5 v42 v13 v24 v31;
  splitP (g 8 3) (fun v84 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,6,7,8,3,4,1,2,0] (by decide)) v106 v57 v68 v79 v84 v35 v42 v13 v21 v111;
  let u6 : ¬ g 0 5 := fun v6 => (H.c [5,6,7,8,3,4,1,2,0] (by decide)) v57 v68 v79 v84 v35 v42 v13 v21 v6;
  let u7 : ¬ g 0 6 := fun v7 => (H.c [6,7,8,3,4,1,2,0] (by decide)) v68 v79 v84 v35 v42 v13 v21 v7;
  let u8 : ¬ g 0 7 := fun v8 => (H.c [7,8,3,4,1,2,0] (by decide)) v79 v84 v35 v42 v13 v21 v8;
  (H.d [3,4,1,2,0] [] 1 [1,3] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u5 u6 u7 u8 u9) (fun u84 =>
  splitP (g 5 3) (fun v54 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,3,4,1,2,0] (by decide)) v106 v54 v35 v42 v13 v21 v111;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [5,3,4,1,2,0,6,7,8] (by decide)) v106 v54 v35 v42 v13 v21 v7 v68 v79 v119;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [5,3,4,1,2,0,7,8] (by decide)) v106 v54 v35 v42 v13 v21 v8 v79 v119;
  (H.d [3,4,1,2,0] [] 1 [1,5] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u4 u5 u7 u8 u9) (fun u54 => case45x1 H v106 v57 v68 v79 v119 v2 v13 v35 u1 u11 u12 u34 u44 v21 u3 u4 u9 v43 v42 u14 u15 u5 u84 u54))

private theorem case45x3 (H : Rules 4 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (v49 : g 4 8) : False :=
  let u51 : ¬ g 5 0 := fun v51 => (H.a [5,0,1,2,3,4,8] (by decide)) v106 v51 v2 v13 v24 v35 v49 v119;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [5,6,0,1,2,3,4,8] (by decide)) v106 v57 v61 v2 v13 v24 v35 v49 v119;
  let u71 : ¬ g 7 0 := fun v71 => (H.a [5,6,7,0,1,2,3,4,8] (by decide)) v106 v57 v68 v71 v2 v13 v24 v35 v49 v119;
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,8] (by decide)) v101 v2 v13 v24 v35 v49 v119;
  let v81 : g 8 0 := bc (fun u81 => (H.d [0,1,2,3,4] [] 0 [2,3] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u41 u51 u61 u71 u81);
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1,2,3,4] [] 0 [2,8] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u31 u41 u51 u61 u71);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2,3,4] [] 0 [3,8] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u21 u41 u51 u61 u71);
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  let u4 : ¬ g 0 3 := fun v4 => (H.o 0 3) v4 v31;
  let u9 : ¬ g 0 8 := fun v9 => (H.o 0 8) v9 v81;
  let u115 : ¬ f 4 := fun v115 => (H.a [5,6,7,8,0,1,2,3,4] (by decide)) v106 v57 v68 v79 v81 v2 v13 v24 v35 v115;
  let u46 : ¬ g 4 5 := fun v46 => (H.c [5,6,7,8,0,1,2,3,4] (by decide)) v57 v68 v79 v81 v2 v13 v24 v35 v46;
  let u47 : ¬ g 4 6 := fun v47 => (H.c [6,7,8,0,1,2,3,4] (by decide)) v68 v79 v81 v2 v13 v24 v35 v47;
  let u48 : ¬ g 4 7 := fun v48 => (H.c [7,8,0,1,2,3,4] (by decide)) v79 v81 v2 v13 v24 v35 v48;
  let v43 : g 4 2 := bc (fun u43 => (H.d [0,1,2,3,4] [] 1 [1,8] [] (by decide)) v2 v13 v24 v35 u115 u41 u43 u44 u45 u46 u47 u48);
  case45x2 H v106 v57 v68 v79 v119 v2 v13 v24 v35 u1 u11 u12 u34 u44 u45 u41 v31 v21 u3 u4 u9 u115 u46 u47 u48 v43

private theorem case45x4 (H : Rules 4 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (v21 : g 2 0) (u3 : ¬ g 0 2) (u4 : ¬ g 0 3) (u6 : ¬ g 0 5) (v43 : g 4 2) (v42 : g 4 1) (u14 : ¬ g 1 3) (u15 : ¬ g 1 4) (u5 : ¬ g 0 4) (u54 : ¬ g 5 3) (u64 : ¬ g 6 3) : False :=
  splitP (g 7 3) (fun v74 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,6,7,3,4,1,2,0] (by decide)) v106 v57 v68 v74 v35 v42 v13 v21 v111;
  let u7 : ¬ g 0 6 := fun v7 => (H.c [6,7,3,4,1,2,0] (by decide)) v68 v74 v35 v42 v13 v21 v7;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [5,6,7,3,4,1,2,0,8] (by decide)) v106 v57 v68 v74 v35 v42 v13 v21 v9 v119;
  (H.d [3,4,1,2,0] [] 1 [1,7] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u4 u5 u6 u7 u9) (fun u74 =>
  let v104 : e 3 := bc (fun u104 => (H.d [3,4,1,2,0] [] 0 [2,8] [] (by decide)) v35 v42 v13 v21 u104 u4 u14 u34 u44 u54 u64 u74);
  let u16 : ¬ g 1 5 := fun v16 => (H.a [3,4,2,0,1,5,6,7,8] (by decide)) v104 v35 v43 v21 v2 v16 v57 v68 v79 v119;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [3,4,2,0,1,6,7,8] (by decide)) v104 v35 v43 v21 v2 v17 v68 v79 v119;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [3,4,2,0,1,7,8] (by decide)) v104 v35 v43 v21 v2 v18 v79 v119;
  let u19 : ¬ g 1 8 := fun v19 => (H.a [3,4,2,0,1,8] (by decide)) v104 v35 v43 v21 v2 v19 v119;
  let v112 : f 1 := bc (fun u112 => (H.d [3,4,2,0,1] [] 1 [2,3] [] (by decide)) v35 v43 v21 v2 u112 u11 u12 u15 u16 u17 u18 u19);
  (H.d [3,4,2,0,1] [] 1 [2] [3,4,2,0,1] (by decide)) v35 v43 v21 v2 v104 v35 v43 v21 v2 v112 u11 u12 u14 u15 u16 u17 u18 u19)

private theorem case45x5 (H : Rules 4 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (u49 : ¬ g 4 8) (v31 : g 3 0) (v21 : g 2 0) (u3 : ¬ g 0 2) (u4 : ¬ g 0 3) (u6 : ¬ g 0 5) (u115 : ¬ f 4) (u47 : ¬ g 4 6) (u48 : ¬ g 4 7) (v43 : g 4 2) : False :=
  let v42 : g 4 1 := bc (fun u42 => (H.d [0,1,2,3,4] [] 1 [2,5] [] (by decide)) v2 v13 v24 v35 u115 u41 u42 u44 u45 u47 u48 u49);
  let u14 : ¬ g 1 3 := fun v14 => (H.c [0,1,3,4,2] (by decide)) v2 v14 v35 v43 v21;
  let u15 : ¬ g 1 4 := fun v15 => (H.c [0,1,4,2,3] (by decide)) v2 v15 v43 v24 v31;
  let u5 : ¬ g 0 4 := fun v5 => (H.c [0,4,1,2,3] (by decide)) v5 v42 v13 v24 v31;
  splitP (g 5 3) (fun v54 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,3,4,1,2,0] (by decide)) v106 v54 v35 v42 v13 v21 v111;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [5,3,4,1,2,0,6,7,8] (by decide)) v106 v54 v35 v42 v13 v21 v7 v68 v79 v119;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [5,3,4,1,2,0,7,8] (by decide)) v106 v54 v35 v42 v13 v21 v8 v79 v119;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [5,3,4,1,2,0,8] (by decide)) v106 v54 v35 v42 v13 v21 v9 v119;
  (H.d [3,4,1,2,0] [] 1 [1,3] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u5 u6 u7 u8 u9) (fun u54 =>
  splitP (g 6 3) (fun v64 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,6,3,4,1,2,0] (by decide)) v106 v57 v64 v35 v42 v13 v21 v111;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [5,6,3,4,1,2,0,7,8] (by decide)) v106 v57 v64 v35 v42 v13 v21 v8 v79 v119;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [5,6,3,4,1,2,0,8] (by decide)) v106 v57 v64 v35 v42 v13 v21 v9 v119;
  (H.d [3,4,1,2,0] [] 1 [1,6] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u4 u5 u6 u8 u9) (fun u64 => case45x4 H v106 v57 v68 v79 v119 v2 v13 v35 u1 u11 u12 u34 u44 v21 u3 u4 u6 v43 v42 u14 u15 u5 u54 u64))

private theorem case45x6 (H : Rules 4 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (u49 : ¬ g 4 8) (v46 : g 4 5) : False :=
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6,7,8] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v79 v119;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [5,6,0,1,2,3,4] (by decide)) v57 v61 v2 v13 v24 v35 v46;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [5,6,7,0,1,2,3,4] (by decide)) v57 v68 v71 v2 v13 v24 v35 v46;
  let u81 : ¬ g 8 0 := fun v81 => (H.c [5,6,7,8,0,1,2,3,4] (by decide)) v57 v68 v79 v81 v2 v13 v24 v35 v46;
  let v51 : g 5 0 := bc (fun u51 => (H.d [0,1,2,3,4] [] 0 [2,3] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u41 u51 u61 u71 u81);
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1,2,3,4] [] 0 [2,5] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u31 u41 u61 u71 u81);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2,3,4] [] 0 [3,5] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u21 u41 u61 u71 u81);
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  let u4 : ¬ g 0 3 := fun v4 => (H.o 0 3) v4 v31;
  let u6 : ¬ g 0 5 := fun v6 => (H.o 0 5) v6 v51;
  let u115 : ¬ f 4 := fun v115 => (H.a [5,0,1,2,3,4] (by decide)) v106 v51 v2 v13 v24 v35 v115;
  let u47 : ¬ g 4 6 := fun v47 => (H.a [5,0,1,2,3,4,6,7,8] (by decide)) v106 v51 v2 v13 v24 v35 v47 v68 v79 v119;
  let u48 : ¬ g 4 7 := fun v48 => (H.a [5,0,1,2,3,4,7,8] (by decide)) v106 v51 v2 v13 v24 v35 v48 v79 v119;
  let v43 : g 4 2 := bc (fun u43 => (H.d [0,1,2,3,4] [] 1 [1,5] [] (by decide)) v2 v13 v24 v35 u115 u41 u43 u44 u45 u47 u48 u49);
  case45x5 H v106 v57 v68 v79 v119 v2 v13 v24 v35 u1 u11 u12 u34 u44 u45 u41 u49 v31 v21 u3 u4 u6 u115 u47 u48 v43

private theorem case45x7 (H : Rules 4 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (v21 : g 2 0) (u3 : ¬ g 0 2) (u4 : ¬ g 0 3) (u7 : ¬ g 0 6) (v43 : g 4 2) (v42 : g 4 1) (u14 : ¬ g 1 3) (u15 : ¬ g 1 4) (u5 : ¬ g 0 4) (u64 : ¬ g 6 3) (u54 : ¬ g 5 3) : False :=
  splitP (g 7 3) (fun v74 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,6,7,3,4,1,2,0] (by decide)) v106 v57 v68 v74 v35 v42 v13 v21 v111;
  let u6 : ¬ g 0 5 := fun v6 => (H.c [5,6,7,3,4,1,2,0] (by decide)) v57 v68 v74 v35 v42 v13 v21 v6;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [5,6,7,3,4,1,2,0,8] (by decide)) v106 v57 v68 v74 v35 v42 v13 v21 v9 v119;
  (H.d [3,4,1,2,0] [] 1 [1,7] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u4 u5 u6 u7 u9) (fun u74 =>
  let v104 : e 3 := bc (fun u104 => (H.d [3,4,1,2,0] [] 0 [2,8] [] (by decide)) v35 v42 v13 v21 u104 u4 u14 u34 u44 u54 u64 u74);
  let u16 : ¬ g 1 5 := fun v16 => (H.a [3,4,2,0,1,5,6,7,8] (by decide)) v104 v35 v43 v21 v2 v16 v57 v68 v79 v119;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [3,4,2,0,1,6,7,8] (by decide)) v104 v35 v43 v21 v2 v17 v68 v79 v119;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [3,4,2,0,1,7,8] (by decide)) v104 v35 v43 v21 v2 v18 v79 v119;
  let u19 : ¬ g 1 8 := fun v19 => (H.a [3,4,2,0,1,8] (by decide)) v104 v35 v43 v21 v2 v19 v119;
  let v112 : f 1 := bc (fun u112 => (H.d [3,4,2,0,1] [] 1 [2,3] [] (by decide)) v35 v43 v21 v2 u112 u11 u12 u15 u16 u17 u18 u19);
  (H.d [3,4,2,0,1] [] 1 [2] [3,4,2,0,1] (by decide)) v35 v43 v21 v2 v104 v35 v43 v21 v2 v112 u11 u12 u14 u15 u16 u17 u18 u19)

private theorem case45x8 (H : Rules 4 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (v31 : g 3 0) (v21 : g 2 0) (u3 : ¬ g 0 2) (u4 : ¬ g 0 3) (u7 : ¬ g 0 6) (v43 : g 4 2) (v42 : g 4 1) : False :=
  let u14 : ¬ g 1 3 := fun v14 => (H.c [0,1,3,4,2] (by decide)) v2 v14 v35 v43 v21;
  let u15 : ¬ g 1 4 := fun v15 => (H.c [0,1,4,2,3] (by decide)) v2 v15 v43 v24 v31;
  let u5 : ¬ g 0 4 := fun v5 => (H.c [0,4,1,2,3] (by decide)) v5 v42 v13 v24 v31;
  splitP (g 6 3) (fun v64 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,6,3,4,1,2,0] (by decide)) v106 v57 v64 v35 v42 v13 v21 v111;
  let u6 : ¬ g 0 5 := fun v6 => (H.c [5,6,3,4,1,2,0] (by decide)) v57 v64 v35 v42 v13 v21 v6;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [5,6,3,4,1,2,0,7,8] (by decide)) v106 v57 v64 v35 v42 v13 v21 v8 v79 v119;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [5,6,3,4,1,2,0,8] (by decide)) v106 v57 v64 v35 v42 v13 v21 v9 v119;
  (H.d [3,4,1,2,0] [] 1 [1,3] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u5 u6 u7 u8 u9) (fun u64 =>
  splitP (g 5 3) (fun v54 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,3,4,1,2,0] (by decide)) v106 v54 v35 v42 v13 v21 v111;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [5,3,4,1,2,0,7,8] (by decide)) v106 v54 v35 v42 v13 v21 v8 v79 v119;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [5,3,4,1,2,0,8] (by decide)) v106 v54 v35 v42 v13 v21 v9 v119;
  (H.d [3,4,1,2,0] [] 1 [1,5] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u4 u5 u7 u8 u9) (fun u54 => case45x7 H v106 v57 v68 v79 v119 v2 v13 v35 u1 u11 u12 u34 u44 v21 u3 u4 u7 v43 v42 u14 u15 u5 u64 u54))

private theorem case45x9 (H : Rules 4 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (u49 : ¬ g 4 8) (u46 : ¬ g 4 5) (v47 : g 4 6) : False :=
  let u51 : ¬ g 5 0 := fun v51 => (H.a [5,0,1,2,3,4,6,7,8] (by decide)) v106 v51 v2 v13 v24 v35 v47 v68 v79 v119;
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,6,7,8] (by decide)) v101 v2 v13 v24 v35 v47 v68 v79 v119;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [6,7,0,1,2,3,4] (by decide)) v68 v71 v2 v13 v24 v35 v47;
  let u81 : ¬ g 8 0 := fun v81 => (H.c [6,7,8,0,1,2,3,4] (by decide)) v68 v79 v81 v2 v13 v24 v35 v47;
  let v61 : g 6 0 := bc (fun u61 => (H.d [0,1,2,3,4] [] 0 [2,3] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u41 u51 u61 u71 u81);
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1,2,3,4] [] 0 [2,6] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u31 u41 u51 u71 u81);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2,3,4] [] 0 [3,6] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u21 u41 u51 u71 u81);
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  let u4 : ¬ g 0 3 := fun v4 => (H.o 0 3) v4 v31;
  let u7 : ¬ g 0 6 := fun v7 => (H.o 0 6) v7 v61;
  let u115 : ¬ f 4 := fun v115 => (H.a [5,6,0,1,2,3,4] (by decide)) v106 v57 v61 v2 v13 v24 v35 v115;
  let u48 : ¬ g 4 7 := fun v48 => (H.a [5,6,0,1,2,3,4,7,8] (by decide)) v106 v57 v61 v2 v13 v24 v35 v48 v79 v119;
  let v43 : g 4 2 := bc (fun u43 => (H.d [0,1,2,3,4] [] 1 [1,6] [] (by decide)) v2 v13 v24 v35 u115 u41 u43 u44 u45 u46 u48 u49);
  let v42 : g 4 1 := bc (fun u42 => (H.d [0,1,2,3,4] [] 1 [2,6] [] (by decide)) v2 v13 v24 v35 u115 u41 u42 u44 u45 u46 u48 u49);
  case45x8 H v106 v57 v68 v79 v119 v2 v13 v24 v35 u1 u11 u12 u34 u44 v31 v21 u3 u4 u7 v43 v42

private theorem case45x10 (H : Rules 4 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (v21 : g 2 0) (u3 : ¬ g 0 2) (u4 : ¬ g 0 3) (u8 : ¬ g 0 7) (v43 : g 4 2) (v42 : g 4 1) (u14 : ¬ g 1 3) (u15 : ¬ g 1 4) (u5 : ¬ g 0 4) (u74 : ¬ g 7 3) (u54 : ¬ g 5 3) : False :=
  splitP (g 6 3) (fun v64 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,6,3,4,1,2,0] (by decide)) v106 v57 v64 v35 v42 v13 v21 v111;
  let u6 : ¬ g 0 5 := fun v6 => (H.c [5,6,3,4,1,2,0] (by decide)) v57 v64 v35 v42 v13 v21 v6;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [5,6,3,4,1,2,0,8] (by decide)) v106 v57 v64 v35 v42 v13 v21 v9 v119;
  (H.d [3,4,1,2,0] [] 1 [1,6] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u4 u5 u6 u8 u9) (fun u64 =>
  let v104 : e 3 := bc (fun u104 => (H.d [3,4,1,2,0] [] 0 [2,8] [] (by decide)) v35 v42 v13 v21 u104 u4 u14 u34 u44 u54 u64 u74);
  let u16 : ¬ g 1 5 := fun v16 => (H.a [3,4,2,0,1,5,6,7,8] (by decide)) v104 v35 v43 v21 v2 v16 v57 v68 v79 v119;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [3,4,2,0,1,6,7,8] (by decide)) v104 v35 v43 v21 v2 v17 v68 v79 v119;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [3,4,2,0,1,7,8] (by decide)) v104 v35 v43 v21 v2 v18 v79 v119;
  let u19 : ¬ g 1 8 := fun v19 => (H.a [3,4,2,0,1,8] (by decide)) v104 v35 v43 v21 v2 v19 v119;
  let v112 : f 1 := bc (fun u112 => (H.d [3,4,2,0,1] [] 1 [2,3] [] (by decide)) v35 v43 v21 v2 u112 u11 u12 u15 u16 u17 u18 u19);
  (H.d [3,4,2,0,1] [] 1 [2] [3,4,2,0,1] (by decide)) v35 v43 v21 v2 v104 v35 v43 v21 v2 v112 u11 u12 u14 u15 u16 u17 u18 u19)

private theorem case45x11 (H : Rules 4 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (v31 : g 3 0) (v21 : g 2 0) (u3 : ¬ g 0 2) (u4 : ¬ g 0 3) (u8 : ¬ g 0 7) (v43 : g 4 2) (v42 : g 4 1) (u14 : ¬ g 1 3) : False :=
  let u15 : ¬ g 1 4 := fun v15 => (H.c [0,1,4,2,3] (by decide)) v2 v15 v43 v24 v31;
  let u5 : ¬ g 0 4 := fun v5 => (H.c [0,4,1,2,3] (by decide)) v5 v42 v13 v24 v31;
  splitP (g 7 3) (fun v74 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,6,7,3,4,1,2,0] (by decide)) v106 v57 v68 v74 v35 v42 v13 v21 v111;
  let u6 : ¬ g 0 5 := fun v6 => (H.c [5,6,7,3,4,1,2,0] (by decide)) v57 v68 v74 v35 v42 v13 v21 v6;
  let u7 : ¬ g 0 6 := fun v7 => (H.c [6,7,3,4,1,2,0] (by decide)) v68 v74 v35 v42 v13 v21 v7;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [5,6,7,3,4,1,2,0,8] (by decide)) v106 v57 v68 v74 v35 v42 v13 v21 v9 v119;
  (H.d [3,4,1,2,0] [] 1 [1,3] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u5 u6 u7 u8 u9) (fun u74 =>
  splitP (g 5 3) (fun v54 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,3,4,1,2,0] (by decide)) v106 v54 v35 v42 v13 v21 v111;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [5,3,4,1,2,0,6,7,8] (by decide)) v106 v54 v35 v42 v13 v21 v7 v68 v79 v119;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [5,3,4,1,2,0,8] (by decide)) v106 v54 v35 v42 v13 v21 v9 v119;
  (H.d [3,4,1,2,0] [] 1 [1,5] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u4 u5 u7 u8 u9) (fun u54 => case45x10 H v106 v57 v68 v79 v119 v2 v13 v35 u1 u11 u12 u34 u44 v21 u3 u4 u8 v43 v42 u14 u15 u5 u74 u54))

private theorem case45x12 (H : Rules 4 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (u49 : ¬ g 4 8) (u46 : ¬ g 4 5) (u47 : ¬ g 4 6) (v48 : g 4 7) : False :=
  let u51 : ¬ g 5 0 := fun v51 => (H.a [5,0,1,2,3,4,7,8] (by decide)) v106 v51 v2 v13 v24 v35 v48 v79 v119;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [5,6,0,1,2,3,4,7,8] (by decide)) v106 v57 v61 v2 v13 v24 v35 v48 v79 v119;
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,7,8] (by decide)) v101 v2 v13 v24 v35 v48 v79 v119;
  let u81 : ¬ g 8 0 := fun v81 => (H.c [7,8,0,1,2,3,4] (by decide)) v79 v81 v2 v13 v24 v35 v48;
  let v71 : g 7 0 := bc (fun u71 => (H.d [0,1,2,3,4] [] 0 [2,3] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u41 u51 u61 u71 u81);
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1,2,3,4] [] 0 [2,7] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u31 u41 u51 u61 u81);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2,3,4] [] 0 [3,7] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u21 u41 u51 u61 u81);
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  let u4 : ¬ g 0 3 := fun v4 => (H.o 0 3) v4 v31;
  let u8 : ¬ g 0 7 := fun v8 => (H.o 0 7) v8 v71;
  let u115 : ¬ f 4 := fun v115 => (H.a [5,6,7,0,1,2,3,4] (by decide)) v106 v57 v68 v71 v2 v13 v24 v35 v115;
  let v43 : g 4 2 := bc (fun u43 => (H.d [0,1,2,3,4] [] 1 [1,7] [] (by decide)) v2 v13 v24 v35 u115 u41 u43 u44 u45 u46 u47 u49);
  let v42 : g 4 1 := bc (fun u42 => (H.d [0,1,2,3,4] [] 1 [2,7] [] (by decide)) v2 v13 v24 v35 u115 u41 u42 u44 u45 u46 u47 u49);
  let u14 : ¬ g 1 3 := fun v14 => (H.c [0,1,3,4,2] (by decide)) v2 v14 v35 v43 v21;
  case45x11 H v106 v57 v68 v79 v119 v2 v13 v24 v35 u1 u11 u12 u34 u44 v31 v21 u3 u4 u8 v43 v42 u14

private theorem case45x13 (H : Rules 4 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (v21 : g 2 0) (v43 : g 4 2) (v42 : g 4 1) (u14 : ¬ g 1 3) (u15 : ¬ g 1 4) (u4 : ¬ g 0 3) (u5 : ¬ g 0 4) (u3 : ¬ g 0 2) (u54 : ¬ g 5 3) (u64 : ¬ g 6 3) : False :=
  splitP (g 7 3) (fun v74 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,6,7,3,4,1,2,0] (by decide)) v106 v57 v68 v74 v35 v42 v13 v21 v111;
  let u6 : ¬ g 0 5 := fun v6 => (H.c [5,6,7,3,4,1,2,0] (by decide)) v57 v68 v74 v35 v42 v13 v21 v6;
  let u7 : ¬ g 0 6 := fun v7 => (H.c [6,7,3,4,1,2,0] (by decide)) v68 v74 v35 v42 v13 v21 v7;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [5,6,7,3,4,1,2,0,8] (by decide)) v106 v57 v68 v74 v35 v42 v13 v21 v9 v119;
  (H.d [3,4,1,2,0] [] 1 [1,7] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u4 u5 u6 u7 u9) (fun u74 =>
  let v104 : e 3 := bc (fun u104 => (H.d [3,4,1,2,0] [] 0 [2,8] [] (by decide)) v35 v42 v13 v21 u104 u4 u14 u34 u44 u54 u64 u74);
  let u16 : ¬ g 1 5 := fun v16 => (H.a [3,4,2,0,1,5,6,7,8] (by decide)) v104 v35 v43 v21 v2 v16 v57 v68 v79 v119;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [3,4,2,0,1,6,7,8] (by decide)) v104 v35 v43 v21 v2 v17 v68 v79 v119;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [3,4,2,0,1,7,8] (by decide)) v104 v35 v43 v21 v2 v18 v79 v119;
  let u19 : ¬ g 1 8 := fun v19 => (H.a [3,4,2,0,1,8] (by decide)) v104 v35 v43 v21 v2 v19 v119;
  let v112 : f 1 := bc (fun u112 => (H.d [3,4,2,0,1] [] 1 [2,3] [] (by decide)) v35 v43 v21 v2 u112 u11 u12 u15 u16 u17 u18 u19);
  (H.d [3,4,2,0,1] [] 1 [2] [3,4,2,0,1] (by decide)) v35 v43 v21 v2 v104 v35 v43 v21 v2 v112 u11 u12 u14 u15 u16 u17 u18 u19)

private theorem case45x14 (H : Rules 4 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (v31 : g 3 0) (v21 : g 2 0) (v43 : g 4 2) (v42 : g 4 1) : False :=
  let u14 : ¬ g 1 3 := fun v14 => (H.c [0,1,3,4,2] (by decide)) v2 v14 v35 v43 v21;
  let u15 : ¬ g 1 4 := fun v15 => (H.c [0,1,4,2,3] (by decide)) v2 v15 v43 v24 v31;
  let u4 : ¬ g 0 3 := fun v4 => (H.c [0,3,4,1,2] (by decide)) v4 v35 v42 v13 v21;
  let u5 : ¬ g 0 4 := fun v5 => (H.c [0,4,1,2,3] (by decide)) v5 v42 v13 v24 v31;
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  splitP (g 5 3) (fun v54 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,3,4,1,2,0] (by decide)) v106 v54 v35 v42 v13 v21 v111;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [5,3,4,1,2,0,6,7,8] (by decide)) v106 v54 v35 v42 v13 v21 v7 v68 v79 v119;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [5,3,4,1,2,0,7,8] (by decide)) v106 v54 v35 v42 v13 v21 v8 v79 v119;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [5,3,4,1,2,0,8] (by decide)) v106 v54 v35 v42 v13 v21 v9 v119;
  (H.d [3,4,1,2,0] [] 1 [1,5] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u4 u5 u7 u8 u9) (fun u54 =>
  splitP (g 6 3) (fun v64 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,6,3,4,1,2,0] (by decide)) v106 v57 v64 v35 v42 v13 v21 v111;
  let u6 : ¬ g 0 5 := fun v6 => (H.c [5,6,3,4,1,2,0] (by decide)) v57 v64 v35 v42 v13 v21 v6;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [5,6,3,4,1,2,0,7,8] (by decide)) v106 v57 v64 v35 v42 v13 v21 v8 v79 v119;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [5,6,3,4,1,2,0,8] (by decide)) v106 v57 v64 v35 v42 v13 v21 v9 v119;
  (H.d [3,4,1,2,0] [] 1 [1,6] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u4 u5 u6 u8 u9) (fun u64 => case45x13 H v106 v57 v68 v79 v119 v2 v13 v35 u1 u11 u12 u34 u44 v21 v43 v42 u14 u15 u4 u5 u3 u54 u64))

private theorem case45x15 (H : Rules 4 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (u49 : ¬ g 4 8) (u46 : ¬ g 4 5) (u47 : ¬ g 4 6) (u48 : ¬ g 4 7) : False :=
  let v115 : f 4 := bc (fun u115 => (H.d [0,1,2,3,4] [] 1 [1,2] [] (by decide)) v2 v13 v24 v35 u115 u41 u44 u45 u46 u47 u48 u49);
  let u51 : ¬ g 5 0 := fun v51 => (H.a [5,0,1,2,3,4] (by decide)) v106 v51 v2 v13 v24 v35 v115;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [5,6,0,1,2,3,4] (by decide)) v106 v57 v61 v2 v13 v24 v35 v115;
  let u71 : ¬ g 7 0 := fun v71 => (H.a [5,6,7,0,1,2,3,4] (by decide)) v106 v57 v68 v71 v2 v13 v24 v35 v115;
  let u81 : ¬ g 8 0 := fun v81 => (H.a [5,6,7,8,0,1,2,3,4] (by decide)) v106 v57 v68 v79 v81 v2 v13 v24 v35 v115;
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3,4] [] 0 [2,3] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u41 u51 u61 u71 u81);
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1,2,3,4] [] 0 [2] [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v101 v2 v13 v24 v35 v115 u1 u11 u31 u41 u51 u61 u71 u81);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2,3,4] [] 0 [3] [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v101 v2 v13 v24 v35 v115 u1 u11 u21 u41 u51 u61 u71 u81);
  let v43 : g 4 2 := bc (fun u43 => (H.d [0,1,2,3,4] [] 1 [1] [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v101 v2 v13 v24 v35 v115 u41 u43 u44 u45 u46 u47 u48 u49);
  let v42 : g 4 1 := bc (fun u42 => (H.d [0,1,2,3,4] [] 1 [2] [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v101 v2 v13 v24 v35 v115 u41 u42 u44 u45 u46 u47 u48 u49);
  case45x14 H v106 v57 v68 v79 v119 v2 v13 v24 v35 u1 u11 u12 u34 u44 v31 v21 v43 v42

private theorem case45 (H : Rules 4 5 0 g e f) : Start 4 5 g e f :=
  fun v106 v57 v68 v79 v119 v2 v13 v24 v35 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  let u34 : ¬ g 3 3 := fun v34 => (H.o 3 3) v34 v34;
  let u44 : ¬ g 4 3 := fun v44 => (H.o 3 4) v35 v44;
  let u45 : ¬ g 4 4 := fun v45 => (H.o 4 4) v45 v45;
  let u41 : ¬ g 4 0 := fun v41 => (H.c [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v41;
  splitP (g 4 8) (fun v49 => case45x3 H v106 v57 v68 v79 v119 v2 v13 v24 v35 u1 u11 u12 u34 u44 u45 u41 v49) (fun u49 =>
  splitP (g 4 5) (fun v46 => case45x6 H v106 v57 v68 v79 v119 v2 v13 v24 v35 u1 u11 u12 u34 u44 u45 u41 u49 v46) (fun u46 =>
  splitP (g 4 6) (fun v47 => case45x9 H v106 v57 v68 v79 v119 v2 v13 v24 v35 u1 u11 u12 u34 u44 u45 u41 u49 u46 v47) (fun u47 =>
  splitP (g 4 7) (fun v48 => case45x12 H v106 v57 v68 v79 v119 v2 v13 v24 v35 u1 u11 u12 u34 u44 u45 u41 u49 u46 u47 v48) (fun u48 => case45x15 H v106 v57 v68 v79 v119 v2 v13 v24 v35 u1 u11 u12 u34 u44 u45 u41 u49 u46 u47 u48))))

-- Ear of size 5, longest remaining path of size 5.
private theorem case55x1 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v13 : g 1 2) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (v21 : g 2 0) (u8 : ¬ g 0 7) (u3 : ¬ g 0 2) (u4 : ¬ g 0 3) (u7 : ¬ g 0 6) (v43 : g 4 2) (v42 : g 4 1) (u14 : ¬ g 1 3) (u15 : ¬ g 1 4) (u5 : ¬ g 0 4) (u17 : ¬ g 1 6) (u64 : ¬ g 6 3) (u74 : ¬ g 7 3) (u54 : ¬ g 5 3) : False :=
  splitP (g 8 3) (fun v84 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,6,7,8,3,4,1,2,0] (by decide)) v106 v57 v68 v79 v84 v35 v42 v13 v21 v111;
  let u6 : ¬ g 0 5 := fun v6 => (H.c [5,6,7,8,3,4,1,2,0] (by decide)) v57 v68 v79 v84 v35 v42 v13 v21 v6;
  let u10 : ¬ g 0 9 := fun v10 => (H.a [5,6,7,8,3,4,1,2,0,9] (by decide)) v106 v57 v68 v79 v84 v35 v42 v13 v21 v10 v120;
  (H.d [3,4,1,2,0] [] 1 [1,8] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u4 u5 u6 u7 u8 u10) (fun u84 =>
  let v104 : e 3 := bc (fun u104 => (H.d [3,4,1,2,0] [] 0 [2,9] [] (by decide)) v35 v42 v13 v21 u104 u4 u14 u34 u44 u54 u64 u74 u84);
  let u16 : ¬ g 1 5 := fun v16 => (H.a [3,4,2,0,1,5,6,7,8,9] (by decide)) v104 v35 v43 v21 v2 v16 v57 v68 v79 v90 v120;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [3,4,2,0,1,7,8,9] (by decide)) v104 v35 v43 v21 v2 v18 v79 v90 v120;
  let u19 : ¬ g 1 8 := fun v19 => (H.a [3,4,2,0,1,8,9] (by decide)) v104 v35 v43 v21 v2 v19 v90 v120;
  let u20 : ¬ g 1 9 := fun v20 => (H.a [3,4,2,0,1,9] (by decide)) v104 v35 v43 v21 v2 v20 v120;
  let v112 : f 1 := bc (fun u112 => (H.d [3,4,2,0,1] [] 1 [2,3] [] (by decide)) v35 v43 v21 v2 u112 u11 u12 u15 u16 u17 u18 u19 u20);
  (H.d [3,4,2,0,1] [] 1 [2] [3,4,2,0,1] (by decide)) v35 v43 v21 v2 v104 v35 v43 v21 v2 v112 u11 u12 u14 u15 u16 u17 u18 u19 u20)

private theorem case55x2 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v13 : g 1 2) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (v21 : g 2 0) (u8 : ¬ g 0 7) (u3 : ¬ g 0 2) (u4 : ¬ g 0 3) (u7 : ¬ g 0 6) (v43 : g 4 2) (v42 : g 4 1) (u14 : ¬ g 1 3) (u15 : ¬ g 1 4) (u5 : ¬ g 0 4) (u17 : ¬ g 1 6) : False :=
  splitP (g 6 3) (fun v64 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,6,3,4,1,2,0] (by decide)) v106 v57 v64 v35 v42 v13 v21 v111;
  let u6 : ¬ g 0 5 := fun v6 => (H.c [5,6,3,4,1,2,0] (by decide)) v57 v64 v35 v42 v13 v21 v6;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [5,6,3,4,1,2,0,8,9] (by decide)) v106 v57 v64 v35 v42 v13 v21 v9 v90 v120;
  let u10 : ¬ g 0 9 := fun v10 => (H.a [5,6,3,4,1,2,0,9] (by decide)) v106 v57 v64 v35 v42 v13 v21 v10 v120;
  (H.d [3,4,1,2,0] [] 1 [1,3] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u5 u6 u7 u8 u9 u10) (fun u64 =>
  splitP (g 7 3) (fun v74 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,6,7,3,4,1,2,0] (by decide)) v106 v57 v68 v74 v35 v42 v13 v21 v111;
  let u6 : ¬ g 0 5 := fun v6 => (H.c [5,6,7,3,4,1,2,0] (by decide)) v57 v68 v74 v35 v42 v13 v21 v6;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [5,6,7,3,4,1,2,0,8,9] (by decide)) v106 v57 v68 v74 v35 v42 v13 v21 v9 v90 v120;
  let u10 : ¬ g 0 9 := fun v10 => (H.a [5,6,7,3,4,1,2,0,9] (by decide)) v106 v57 v68 v74 v35 v42 v13 v21 v10 v120;
  (H.d [3,4,1,2,0] [] 1 [1,3] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u5 u6 u7 u8 u9 u10) (fun u74 =>
  splitP (g 5 3) (fun v54 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,3,4,1,2,0] (by decide)) v106 v54 v35 v42 v13 v21 v111;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [5,3,4,1,2,0,8,9] (by decide)) v106 v54 v35 v42 v13 v21 v9 v90 v120;
  let u10 : ¬ g 0 9 := fun v10 => (H.a [5,3,4,1,2,0,9] (by decide)) v106 v54 v35 v42 v13 v21 v10 v120;
  (H.d [3,4,1,2,0] [] 1 [1,5] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u4 u5 u7 u8 u9 u10) (fun u54 => case55x1 H v106 v57 v68 v79 v90 v120 v2 v13 v35 u1 u11 u12 u34 u44 v21 u8 u3 u4 u7 v43 v42 u14 u15 u5 u17 u64 u74 u54)))

private theorem case55x3 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (v61 : g 6 0) (v31 : g 3 0) (v21 : g 2 0) (u8 : ¬ g 0 7) (u3 : ¬ g 0 2) (u4 : ¬ g 0 3) (u7 : ¬ g 0 6) (u115 : ¬ f 4) (u46 : ¬ g 4 5) (u48 : ¬ g 4 7) : False :=
  let u49 : ¬ g 4 8 := fun v49 => (H.a [5,6,0,1,2,3,4,8,9] (by decide)) v106 v57 v61 v2 v13 v24 v35 v49 v90 v120;
  let u50 : ¬ g 4 9 := fun v50 => (H.a [5,6,0,1,2,3,4,9] (by decide)) v106 v57 v61 v2 v13 v24 v35 v50 v120;
  let v43 : g 4 2 := bc (fun u43 => (H.d [0,1,2,3,4] [] 1 [1,6] [] (by decide)) v2 v13 v24 v35 u115 u41 u43 u44 u45 u46 u48 u49 u50);
  let v42 : g 4 1 := bc (fun u42 => (H.d [0,1,2,3,4] [] 1 [2,6] [] (by decide)) v2 v13 v24 v35 u115 u41 u42 u44 u45 u46 u48 u49 u50);
  let u14 : ¬ g 1 3 := fun v14 => (H.c [0,1,3,4,2] (by decide)) v2 v14 v35 v43 v21;
  let u15 : ¬ g 1 4 := fun v15 => (H.c [0,1,4,2,3] (by decide)) v2 v15 v43 v24 v31;
  let u5 : ¬ g 0 4 := fun v5 => (H.c [0,4,1,2,3] (by decide)) v5 v42 v13 v24 v31;
  splitP (g 1 6) (fun v17 =>
  let u54 : ¬ g 5 3 := fun v54 => (H.a [5,3,4,2,0,1,6,7,8,9] (by decide)) v106 v54 v35 v43 v21 v2 v17 v68 v79 v90 v120;
  let u104 : ¬ e 3 := fun v104 => (H.a [3,4,2,0,1,6,7,8,9] (by decide)) v104 v35 v43 v21 v2 v17 v68 v79 v90 v120;
  let u74 : ¬ g 7 3 := fun v74 => (H.c [6,7,3,4,2,0,1] (by decide)) v68 v74 v35 v43 v21 v2 v17;
  let u84 : ¬ g 8 3 := fun v84 => (H.c [6,7,8,3,4,2,0,1] (by decide)) v68 v79 v84 v35 v43 v21 v2 v17;
  let u94 : ¬ g 9 3 := fun v94 => (H.c [6,7,8,9,3,4,2,0,1] (by decide)) v68 v79 v90 v94 v35 v43 v21 v2 v17;
  (H.d [3,4,2,0,1] [] 0 [2,6] [] (by decide)) v35 v43 v21 v2 u104 u4 u14 u34 u44 u54 u74 u84 u94) (fun u17 => case55x2 H v106 v57 v68 v79 v90 v120 v2 v13 v35 u1 u11 u12 u34 u44 v21 u8 u3 u4 u7 v43 v42 u14 u15 u5 u17)

private theorem case55x4 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (v47 : g 4 6) : False :=
  let u51 : ¬ g 5 0 := fun v51 => (H.a [5,0,1,2,3,4,6,7,8,9] (by decide)) v106 v51 v2 v13 v24 v35 v47 v68 v79 v90 v120;
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,6,7,8,9] (by decide)) v101 v2 v13 v24 v35 v47 v68 v79 v90 v120;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [6,7,0,1,2,3,4] (by decide)) v68 v71 v2 v13 v24 v35 v47;
  let u81 : ¬ g 8 0 := fun v81 => (H.c [6,7,8,0,1,2,3,4] (by decide)) v68 v79 v81 v2 v13 v24 v35 v47;
  let u91 : ¬ g 9 0 := fun v91 => (H.c [6,7,8,9,0,1,2,3,4] (by decide)) v68 v79 v90 v91 v2 v13 v24 v35 v47;
  let v61 : g 6 0 := bc (fun u61 => (H.d [0,1,2,3,4] [] 0 [2,3] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u41 u51 u61 u71 u81 u91);
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1,2,3,4] [] 0 [2,6] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u31 u41 u51 u71 u81 u91);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2,3,4] [] 0 [3,6] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u21 u41 u51 u71 u81 u91);
  let u8 : ¬ g 0 7 := fun v8 => (H.a [5,6,0,7,8,9] (by decide)) v106 v57 v61 v8 v79 v90 v120;
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  let u4 : ¬ g 0 3 := fun v4 => (H.o 0 3) v4 v31;
  let u7 : ¬ g 0 6 := fun v7 => (H.o 0 6) v7 v61;
  let u115 : ¬ f 4 := fun v115 => (H.a [5,6,0,1,2,3,4] (by decide)) v106 v57 v61 v2 v13 v24 v35 v115;
  let u46 : ¬ g 4 5 := fun v46 => (H.c [5,6,0,1,2,3,4] (by decide)) v57 v61 v2 v13 v24 v35 v46;
  let u48 : ¬ g 4 7 := fun v48 => (H.a [5,6,0,1,2,3,4,7,8,9] (by decide)) v106 v57 v61 v2 v13 v24 v35 v48 v79 v90 v120;
  case55x3 H v106 v57 v68 v79 v90 v120 v2 v13 v24 v35 u1 u11 u12 u34 u44 u45 u41 v61 v31 v21 u8 u3 u4 u7 u115 u46 u48

private theorem case55x5 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v24 : g 2 3) (v35 : g 3 4) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u75 : ¬ g 7 4) (v31 : g 3 0) (v21 : g 2 0) (u65 : ¬ g 6 4) (u4 : ¬ g 0 3) (v43 : g 4 2) (u14 : ¬ g 1 3) (u15 : ¬ g 1 4) (u5 : ¬ g 0 4) (u25 : ¬ g 2 4) (u17 : ¬ g 1 6) (u18 : ¬ g 1 7) (u19 : ¬ g 1 8) : False :=
  splitP (g 1 5) (fun v16 =>
  let u104 : ¬ e 3 := fun v104 => (H.a [3,4,2,0,1,5,6,7,8,9] (by decide)) v104 v35 v43 v21 v2 v16 v57 v68 v79 v90 v120;
  let u64 : ¬ g 6 3 := fun v64 => (H.c [5,6,3,4,2,0,1] (by decide)) v57 v64 v35 v43 v21 v2 v16;
  let u74 : ¬ g 7 3 := fun v74 => (H.c [5,6,7,3,4,2,0,1] (by decide)) v57 v68 v74 v35 v43 v21 v2 v16;
  let u84 : ¬ g 8 3 := fun v84 => (H.c [5,6,7,8,3,4,2,0,1] (by decide)) v57 v68 v79 v84 v35 v43 v21 v2 v16;
  let u94 : ¬ g 9 3 := fun v94 => (H.c [5,6,7,8,9,3,4,2,0,1] (by decide)) v57 v68 v79 v90 v94 v35 v43 v21 v2 v16;
  (H.d [3,4,2,0,1] [] 0 [2,5] [] (by decide)) v35 v43 v21 v2 u104 u4 u14 u34 u44 u64 u74 u84 u94) (fun u16 =>
  let v112 : f 1 := bc (fun u112 => (H.d [3,4,2,0,1] [] 1 [2,9] [] (by decide)) v35 v43 v21 v2 u112 u11 u12 u14 u15 u16 u17 u18 u19);
  let u55 : ¬ g 5 4 := fun v55 => (H.a [5,4,2,3,0,1] (by decide)) v106 v55 v43 v24 v31 v2 v112;
  let u85 : ¬ g 8 4 := fun v85 => (H.a [5,6,7,8,4,2,3,0,1] (by decide)) v106 v57 v68 v79 v85 v43 v24 v31 v2 v112;
  let u95 : ¬ g 9 4 := fun v95 => (H.a [5,6,7,8,9,4,2,3,0,1] (by decide)) v106 v57 v68 v79 v90 v95 v43 v24 v31 v2 v112;
  let v105 : e 4 := bc (fun u105 => (H.d [4,2,3,0,1] [] 0 [0,3] [] (by decide)) v43 v24 v31 v2 u105 u15 u25 u45 u55 u65 u75 u85 u95);
  (H.d [4,2,3,0,1] [] 0 [3] [4,2,3,0,1] (by decide)) v43 v24 v31 v2 v105 v43 v24 v31 v2 v112 u5 u15 u25 u45 u55 u65 u75 u85 u95)

private theorem case55x6 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v24 : g 2 3) (v35 : g 3 4) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u75 : ¬ g 7 4) (v31 : g 3 0) (v21 : g 2 0) (u65 : ¬ g 6 4) (u4 : ¬ g 0 3) (v43 : g 4 2) (u14 : ¬ g 1 3) (u15 : ¬ g 1 4) (u5 : ¬ g 0 4) (u25 : ¬ g 2 4) (u17 : ¬ g 1 6) : False :=
  splitP (g 1 7) (fun v18 =>
  let u54 : ¬ g 5 3 := fun v54 => (H.a [5,3,4,2,0,1,7,8,9] (by decide)) v106 v54 v35 v43 v21 v2 v18 v79 v90 v120;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [5,6,3,4,2,0,1,7,8,9] (by decide)) v106 v57 v64 v35 v43 v21 v2 v18 v79 v90 v120;
  let u104 : ¬ e 3 := fun v104 => (H.a [3,4,2,0,1,7,8,9] (by decide)) v104 v35 v43 v21 v2 v18 v79 v90 v120;
  let u84 : ¬ g 8 3 := fun v84 => (H.c [7,8,3,4,2,0,1] (by decide)) v79 v84 v35 v43 v21 v2 v18;
  let u94 : ¬ g 9 3 := fun v94 => (H.c [7,8,9,3,4,2,0,1] (by decide)) v79 v90 v94 v35 v43 v21 v2 v18;
  (H.d [3,4,2,0,1] [] 0 [2,7] [] (by decide)) v35 v43 v21 v2 u104 u4 u14 u34 u44 u54 u64 u84 u94) (fun u18 =>
  splitP (g 1 8) (fun v19 =>
  let u54 : ¬ g 5 3 := fun v54 => (H.a [5,3,4,2,0,1,8,9] (by decide)) v106 v54 v35 v43 v21 v2 v19 v90 v120;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [5,6,3,4,2,0,1,8,9] (by decide)) v106 v57 v64 v35 v43 v21 v2 v19 v90 v120;
  let u74 : ¬ g 7 3 := fun v74 => (H.a [5,6,7,3,4,2,0,1,8,9] (by decide)) v106 v57 v68 v74 v35 v43 v21 v2 v19 v90 v120;
  let u104 : ¬ e 3 := fun v104 => (H.a [3,4,2,0,1,8,9] (by decide)) v104 v35 v43 v21 v2 v19 v90 v120;
  let u94 : ¬ g 9 3 := fun v94 => (H.c [8,9,3,4,2,0,1] (by decide)) v90 v94 v35 v43 v21 v2 v19;
  (H.d [3,4,2,0,1] [] 0 [2,8] [] (by decide)) v35 v43 v21 v2 u104 u4 u14 u34 u44 u54 u64 u74 u94) (fun u19 => case55x5 H v106 v57 v68 v79 v90 v120 v2 v24 v35 u11 u12 u34 u44 u45 u75 v31 v21 u65 u4 v43 u14 u15 u5 u25 u17 u18 u19))

private theorem case55x7 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (u47 : ¬ g 4 6) (u75 : ¬ g 7 4) (v71 : g 7 0) (v31 : g 3 0) (v21 : g 2 0) (u65 : ¬ g 6 4) (u4 : ¬ g 0 3) (u115 : ¬ f 4) (u46 : ¬ g 4 5) (u49 : ¬ g 4 8) : False :=
  let u50 : ¬ g 4 9 := fun v50 => (H.a [5,6,7,0,1,2,3,4,9] (by decide)) v106 v57 v68 v71 v2 v13 v24 v35 v50 v120;
  let v43 : g 4 2 := bc (fun u43 => (H.d [0,1,2,3,4] [] 1 [1,7] [] (by decide)) v2 v13 v24 v35 u115 u41 u43 u44 u45 u46 u47 u49 u50);
  let v42 : g 4 1 := bc (fun u42 => (H.d [0,1,2,3,4] [] 1 [2,7] [] (by decide)) v2 v13 v24 v35 u115 u41 u42 u44 u45 u46 u47 u49 u50);
  let u14 : ¬ g 1 3 := fun v14 => (H.c [0,1,3,4,2] (by decide)) v2 v14 v35 v43 v21;
  let u15 : ¬ g 1 4 := fun v15 => (H.c [0,1,4,2,3] (by decide)) v2 v15 v43 v24 v31;
  let u5 : ¬ g 0 4 := fun v5 => (H.c [0,4,1,2,3] (by decide)) v5 v42 v13 v24 v31;
  let u25 : ¬ g 2 4 := fun v25 => (H.o 2 4) v25 v43;
  splitP (g 1 6) (fun v17 =>
  let u54 : ¬ g 5 3 := fun v54 => (H.a [5,3,4,2,0,1,6,7,8,9] (by decide)) v106 v54 v35 v43 v21 v2 v17 v68 v79 v90 v120;
  let u104 : ¬ e 3 := fun v104 => (H.a [3,4,2,0,1,6,7,8,9] (by decide)) v104 v35 v43 v21 v2 v17 v68 v79 v90 v120;
  let u74 : ¬ g 7 3 := fun v74 => (H.c [6,7,3,4,2,0,1] (by decide)) v68 v74 v35 v43 v21 v2 v17;
  let u84 : ¬ g 8 3 := fun v84 => (H.c [6,7,8,3,4,2,0,1] (by decide)) v68 v79 v84 v35 v43 v21 v2 v17;
  let u94 : ¬ g 9 3 := fun v94 => (H.c [6,7,8,9,3,4,2,0,1] (by decide)) v68 v79 v90 v94 v35 v43 v21 v2 v17;
  (H.d [3,4,2,0,1] [] 0 [2,6] [] (by decide)) v35 v43 v21 v2 u104 u4 u14 u34 u44 u54 u74 u84 u94) (fun u17 => case55x6 H v106 v57 v68 v79 v90 v120 v2 v24 v35 u11 u12 u34 u44 u45 u75 v31 v21 u65 u4 v43 u14 u15 u5 u25 u17)

private theorem case55x8 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (u47 : ¬ g 4 6) (v48 : g 4 7) : False :=
  let u75 : ¬ g 7 4 := fun v75 => (H.o 4 7) v48 v75;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [5,0,1,2,3,4,7,8,9] (by decide)) v106 v51 v2 v13 v24 v35 v48 v79 v90 v120;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [5,6,0,1,2,3,4,7,8,9] (by decide)) v106 v57 v61 v2 v13 v24 v35 v48 v79 v90 v120;
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,7,8,9] (by decide)) v101 v2 v13 v24 v35 v48 v79 v90 v120;
  let u81 : ¬ g 8 0 := fun v81 => (H.c [7,8,0,1,2,3,4] (by decide)) v79 v81 v2 v13 v24 v35 v48;
  let u91 : ¬ g 9 0 := fun v91 => (H.c [7,8,9,0,1,2,3,4] (by decide)) v79 v90 v91 v2 v13 v24 v35 v48;
  let v71 : g 7 0 := bc (fun u71 => (H.d [0,1,2,3,4] [] 0 [2,3] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u41 u51 u61 u71 u81 u91);
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1,2,3,4] [] 0 [2,7] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u31 u41 u51 u61 u81 u91);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2,3,4] [] 0 [3,7] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u21 u41 u51 u61 u81 u91);
  let u65 : ¬ g 6 4 := fun v65 => (H.a [5,6,4,7,8,9] (by decide)) v106 v57 v65 v48 v79 v90 v120;
  let u4 : ¬ g 0 3 := fun v4 => (H.o 0 3) v4 v31;
  let u115 : ¬ f 4 := fun v115 => (H.a [5,6,7,0,1,2,3,4] (by decide)) v106 v57 v68 v71 v2 v13 v24 v35 v115;
  let u46 : ¬ g 4 5 := fun v46 => (H.c [5,6,7,0,1,2,3,4] (by decide)) v57 v68 v71 v2 v13 v24 v35 v46;
  let u49 : ¬ g 4 8 := fun v49 => (H.a [5,6,7,0,1,2,3,4,8,9] (by decide)) v106 v57 v68 v71 v2 v13 v24 v35 v49 v90 v120;
  case55x7 H v106 v57 v68 v79 v90 v120 v2 v13 v24 v35 u11 u12 u34 u44 u45 u41 u47 u75 v71 v31 v21 u65 u4 u115 u46 u49

private theorem case55x9 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v24 : g 2 3) (v35 : g 3 4) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u85 : ¬ g 8 4) (v31 : g 3 0) (v21 : g 2 0) (u75 : ¬ g 7 4) (u4 : ¬ g 0 3) (v43 : g 4 2) (u14 : ¬ g 1 3) (u15 : ¬ g 1 4) (u5 : ¬ g 0 4) (u25 : ¬ g 2 4) (u18 : ¬ g 1 7) (u19 : ¬ g 1 8) (u17 : ¬ g 1 6) : False :=
  splitP (g 1 5) (fun v16 =>
  let u104 : ¬ e 3 := fun v104 => (H.a [3,4,2,0,1,5,6,7,8,9] (by decide)) v104 v35 v43 v21 v2 v16 v57 v68 v79 v90 v120;
  let u64 : ¬ g 6 3 := fun v64 => (H.c [5,6,3,4,2,0,1] (by decide)) v57 v64 v35 v43 v21 v2 v16;
  let u74 : ¬ g 7 3 := fun v74 => (H.c [5,6,7,3,4,2,0,1] (by decide)) v57 v68 v74 v35 v43 v21 v2 v16;
  let u84 : ¬ g 8 3 := fun v84 => (H.c [5,6,7,8,3,4,2,0,1] (by decide)) v57 v68 v79 v84 v35 v43 v21 v2 v16;
  let u94 : ¬ g 9 3 := fun v94 => (H.c [5,6,7,8,9,3,4,2,0,1] (by decide)) v57 v68 v79 v90 v94 v35 v43 v21 v2 v16;
  (H.d [3,4,2,0,1] [] 0 [2,5] [] (by decide)) v35 v43 v21 v2 u104 u4 u14 u34 u44 u64 u74 u84 u94) (fun u16 =>
  let v112 : f 1 := bc (fun u112 => (H.d [3,4,2,0,1] [] 1 [2,9] [] (by decide)) v35 v43 v21 v2 u112 u11 u12 u14 u15 u16 u17 u18 u19);
  let u55 : ¬ g 5 4 := fun v55 => (H.a [5,4,2,3,0,1] (by decide)) v106 v55 v43 v24 v31 v2 v112;
  let u65 : ¬ g 6 4 := fun v65 => (H.a [5,6,4,2,3,0,1] (by decide)) v106 v57 v65 v43 v24 v31 v2 v112;
  let u95 : ¬ g 9 4 := fun v95 => (H.a [5,6,7,8,9,4,2,3,0,1] (by decide)) v106 v57 v68 v79 v90 v95 v43 v24 v31 v2 v112;
  let v105 : e 4 := bc (fun u105 => (H.d [4,2,3,0,1] [] 0 [0,3] [] (by decide)) v43 v24 v31 v2 u105 u15 u25 u45 u55 u65 u75 u85 u95);
  (H.d [4,2,3,0,1] [] 0 [3] [4,2,3,0,1] (by decide)) v43 v24 v31 v2 v105 v43 v24 v31 v2 v112 u5 u15 u25 u45 u55 u65 u75 u85 u95)

private theorem case55x10 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v24 : g 2 3) (v35 : g 3 4) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u85 : ¬ g 8 4) (v31 : g 3 0) (v21 : g 2 0) (u75 : ¬ g 7 4) (u4 : ¬ g 0 3) (v43 : g 4 2) (u14 : ¬ g 1 3) (u15 : ¬ g 1 4) (u5 : ¬ g 0 4) (u25 : ¬ g 2 4) (u18 : ¬ g 1 7) : False :=
  splitP (g 1 8) (fun v19 =>
  let u54 : ¬ g 5 3 := fun v54 => (H.a [5,3,4,2,0,1,8,9] (by decide)) v106 v54 v35 v43 v21 v2 v19 v90 v120;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [5,6,3,4,2,0,1,8,9] (by decide)) v106 v57 v64 v35 v43 v21 v2 v19 v90 v120;
  let u74 : ¬ g 7 3 := fun v74 => (H.a [5,6,7,3,4,2,0,1,8,9] (by decide)) v106 v57 v68 v74 v35 v43 v21 v2 v19 v90 v120;
  let u104 : ¬ e 3 := fun v104 => (H.a [3,4,2,0,1,8,9] (by decide)) v104 v35 v43 v21 v2 v19 v90 v120;
  let u94 : ¬ g 9 3 := fun v94 => (H.c [8,9,3,4,2,0,1] (by decide)) v90 v94 v35 v43 v21 v2 v19;
  (H.d [3,4,2,0,1] [] 0 [2,8] [] (by decide)) v35 v43 v21 v2 u104 u4 u14 u34 u44 u54 u64 u74 u94) (fun u19 =>
  splitP (g 1 6) (fun v17 =>
  let u54 : ¬ g 5 3 := fun v54 => (H.a [5,3,4,2,0,1,6,7,8,9] (by decide)) v106 v54 v35 v43 v21 v2 v17 v68 v79 v90 v120;
  let u104 : ¬ e 3 := fun v104 => (H.a [3,4,2,0,1,6,7,8,9] (by decide)) v104 v35 v43 v21 v2 v17 v68 v79 v90 v120;
  let u74 : ¬ g 7 3 := fun v74 => (H.c [6,7,3,4,2,0,1] (by decide)) v68 v74 v35 v43 v21 v2 v17;
  let u84 : ¬ g 8 3 := fun v84 => (H.c [6,7,8,3,4,2,0,1] (by decide)) v68 v79 v84 v35 v43 v21 v2 v17;
  let u94 : ¬ g 9 3 := fun v94 => (H.c [6,7,8,9,3,4,2,0,1] (by decide)) v68 v79 v90 v94 v35 v43 v21 v2 v17;
  (H.d [3,4,2,0,1] [] 0 [2,6] [] (by decide)) v35 v43 v21 v2 u104 u4 u14 u34 u44 u54 u74 u84 u94) (fun u17 => case55x9 H v106 v57 v68 v79 v90 v120 v2 v24 v35 u11 u12 u34 u44 u45 u85 v31 v21 u75 u4 v43 u14 u15 u5 u25 u18 u19 u17))

private theorem case55x11 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (u47 : ¬ g 4 6) (u48 : ¬ g 4 7) (u85 : ¬ g 8 4) (v31 : g 3 0) (v21 : g 2 0) (u75 : ¬ g 7 4) (u4 : ¬ g 0 3) (u115 : ¬ f 4) (u46 : ¬ g 4 5) (u50 : ¬ g 4 9) : False :=
  let v43 : g 4 2 := bc (fun u43 => (H.d [0,1,2,3,4] [] 1 [1,8] [] (by decide)) v2 v13 v24 v35 u115 u41 u43 u44 u45 u46 u47 u48 u50);
  let v42 : g 4 1 := bc (fun u42 => (H.d [0,1,2,3,4] [] 1 [2,8] [] (by decide)) v2 v13 v24 v35 u115 u41 u42 u44 u45 u46 u47 u48 u50);
  let u14 : ¬ g 1 3 := fun v14 => (H.c [0,1,3,4,2] (by decide)) v2 v14 v35 v43 v21;
  let u15 : ¬ g 1 4 := fun v15 => (H.c [0,1,4,2,3] (by decide)) v2 v15 v43 v24 v31;
  let u5 : ¬ g 0 4 := fun v5 => (H.c [0,4,1,2,3] (by decide)) v5 v42 v13 v24 v31;
  let u25 : ¬ g 2 4 := fun v25 => (H.o 2 4) v25 v43;
  splitP (g 1 7) (fun v18 =>
  let u54 : ¬ g 5 3 := fun v54 => (H.a [5,3,4,2,0,1,7,8,9] (by decide)) v106 v54 v35 v43 v21 v2 v18 v79 v90 v120;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [5,6,3,4,2,0,1,7,8,9] (by decide)) v106 v57 v64 v35 v43 v21 v2 v18 v79 v90 v120;
  let u104 : ¬ e 3 := fun v104 => (H.a [3,4,2,0,1,7,8,9] (by decide)) v104 v35 v43 v21 v2 v18 v79 v90 v120;
  let u84 : ¬ g 8 3 := fun v84 => (H.c [7,8,3,4,2,0,1] (by decide)) v79 v84 v35 v43 v21 v2 v18;
  let u94 : ¬ g 9 3 := fun v94 => (H.c [7,8,9,3,4,2,0,1] (by decide)) v79 v90 v94 v35 v43 v21 v2 v18;
  (H.d [3,4,2,0,1] [] 0 [2,7] [] (by decide)) v35 v43 v21 v2 u104 u4 u14 u34 u44 u54 u64 u84 u94) (fun u18 => case55x10 H v106 v57 v68 v79 v90 v120 v2 v24 v35 u11 u12 u34 u44 u45 u85 v31 v21 u75 u4 v43 u14 u15 u5 u25 u18)

private theorem case55x12 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (u47 : ¬ g 4 6) (u48 : ¬ g 4 7) (v49 : g 4 8) : False :=
  let u85 : ¬ g 8 4 := fun v85 => (H.o 4 8) v49 v85;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [5,0,1,2,3,4,8,9] (by decide)) v106 v51 v2 v13 v24 v35 v49 v90 v120;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [5,6,0,1,2,3,4,8,9] (by decide)) v106 v57 v61 v2 v13 v24 v35 v49 v90 v120;
  let u71 : ¬ g 7 0 := fun v71 => (H.a [5,6,7,0,1,2,3,4,8,9] (by decide)) v106 v57 v68 v71 v2 v13 v24 v35 v49 v90 v120;
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,8,9] (by decide)) v101 v2 v13 v24 v35 v49 v90 v120;
  let u91 : ¬ g 9 0 := fun v91 => (H.c [8,9,0,1,2,3,4] (by decide)) v90 v91 v2 v13 v24 v35 v49;
  let v81 : g 8 0 := bc (fun u81 => (H.d [0,1,2,3,4] [] 0 [2,3] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u41 u51 u61 u71 u81 u91);
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1,2,3,4] [] 0 [2,8] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u31 u41 u51 u61 u71 u91);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2,3,4] [] 0 [3,8] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u21 u41 u51 u61 u71 u91);
  let u75 : ¬ g 7 4 := fun v75 => (H.a [5,6,7,4,8,9] (by decide)) v106 v57 v68 v75 v49 v90 v120;
  let u4 : ¬ g 0 3 := fun v4 => (H.o 0 3) v4 v31;
  let u115 : ¬ f 4 := fun v115 => (H.a [5,6,7,8,0,1,2,3,4] (by decide)) v106 v57 v68 v79 v81 v2 v13 v24 v35 v115;
  let u46 : ¬ g 4 5 := fun v46 => (H.c [5,6,7,8,0,1,2,3,4] (by decide)) v57 v68 v79 v81 v2 v13 v24 v35 v46;
  let u50 : ¬ g 4 9 := fun v50 => (H.a [5,6,7,8,0,1,2,3,4,9] (by decide)) v106 v57 v68 v79 v81 v2 v13 v24 v35 v50 v120;
  case55x11 H v106 v57 v68 v79 v90 v120 v2 v13 v24 v35 u11 u12 u34 u44 u45 u41 u47 u48 u85 v31 v21 u75 u4 u115 u46 u50

private theorem case55x13 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v24 : g 2 3) (v35 : g 3 4) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u55 : ¬ g 5 4) (v31 : g 3 0) (v21 : g 2 0) (u4 : ¬ g 0 3) (v43 : g 4 2) (u14 : ¬ g 1 3) (u15 : ¬ g 1 4) (u5 : ¬ g 0 4) (u25 : ¬ g 2 4) (u16 : ¬ g 1 5) (u17 : ¬ g 1 6) (u18 : ¬ g 1 7) : False :=
  splitP (g 1 8) (fun v19 =>
  let u54 : ¬ g 5 3 := fun v54 => (H.a [5,3,4,2,0,1,8,9] (by decide)) v106 v54 v35 v43 v21 v2 v19 v90 v120;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [5,6,3,4,2,0,1,8,9] (by decide)) v106 v57 v64 v35 v43 v21 v2 v19 v90 v120;
  let u74 : ¬ g 7 3 := fun v74 => (H.a [5,6,7,3,4,2,0,1,8,9] (by decide)) v106 v57 v68 v74 v35 v43 v21 v2 v19 v90 v120;
  let u104 : ¬ e 3 := fun v104 => (H.a [3,4,2,0,1,8,9] (by decide)) v104 v35 v43 v21 v2 v19 v90 v120;
  let u94 : ¬ g 9 3 := fun v94 => (H.c [8,9,3,4,2,0,1] (by decide)) v90 v94 v35 v43 v21 v2 v19;
  (H.d [3,4,2,0,1] [] 0 [2,8] [] (by decide)) v35 v43 v21 v2 u104 u4 u14 u34 u44 u54 u64 u74 u94) (fun u19 =>
  let v112 : f 1 := bc (fun u112 => (H.d [3,4,2,0,1] [] 1 [2,9] [] (by decide)) v35 v43 v21 v2 u112 u11 u12 u14 u15 u16 u17 u18 u19);
  let u65 : ¬ g 6 4 := fun v65 => (H.a [5,6,4,2,3,0,1] (by decide)) v106 v57 v65 v43 v24 v31 v2 v112;
  let u75 : ¬ g 7 4 := fun v75 => (H.a [5,6,7,4,2,3,0,1] (by decide)) v106 v57 v68 v75 v43 v24 v31 v2 v112;
  let u85 : ¬ g 8 4 := fun v85 => (H.a [5,6,7,8,4,2,3,0,1] (by decide)) v106 v57 v68 v79 v85 v43 v24 v31 v2 v112;
  let u95 : ¬ g 9 4 := fun v95 => (H.a [5,6,7,8,9,4,2,3,0,1] (by decide)) v106 v57 v68 v79 v90 v95 v43 v24 v31 v2 v112;
  let v105 : e 4 := bc (fun u105 => (H.d [4,2,3,0,1] [] 0 [0,3] [] (by decide)) v43 v24 v31 v2 u105 u15 u25 u45 u55 u65 u75 u85 u95);
  (H.d [4,2,3,0,1] [] 0 [3] [4,2,3,0,1] (by decide)) v43 v24 v31 v2 v105 v43 v24 v31 v2 v112 u5 u15 u25 u45 u55 u65 u75 u85 u95)

private theorem case55x14 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v24 : g 2 3) (v35 : g 3 4) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u55 : ¬ g 5 4) (v31 : g 3 0) (v21 : g 2 0) (u4 : ¬ g 0 3) (v43 : g 4 2) (u14 : ¬ g 1 3) (u15 : ¬ g 1 4) (u5 : ¬ g 0 4) (u25 : ¬ g 2 4) (u16 : ¬ g 1 5) : False :=
  splitP (g 1 6) (fun v17 =>
  let u54 : ¬ g 5 3 := fun v54 => (H.a [5,3,4,2,0,1,6,7,8,9] (by decide)) v106 v54 v35 v43 v21 v2 v17 v68 v79 v90 v120;
  let u104 : ¬ e 3 := fun v104 => (H.a [3,4,2,0,1,6,7,8,9] (by decide)) v104 v35 v43 v21 v2 v17 v68 v79 v90 v120;
  let u74 : ¬ g 7 3 := fun v74 => (H.c [6,7,3,4,2,0,1] (by decide)) v68 v74 v35 v43 v21 v2 v17;
  let u84 : ¬ g 8 3 := fun v84 => (H.c [6,7,8,3,4,2,0,1] (by decide)) v68 v79 v84 v35 v43 v21 v2 v17;
  let u94 : ¬ g 9 3 := fun v94 => (H.c [6,7,8,9,3,4,2,0,1] (by decide)) v68 v79 v90 v94 v35 v43 v21 v2 v17;
  (H.d [3,4,2,0,1] [] 0 [2,6] [] (by decide)) v35 v43 v21 v2 u104 u4 u14 u34 u44 u54 u74 u84 u94) (fun u17 =>
  splitP (g 1 7) (fun v18 =>
  let u54 : ¬ g 5 3 := fun v54 => (H.a [5,3,4,2,0,1,7,8,9] (by decide)) v106 v54 v35 v43 v21 v2 v18 v79 v90 v120;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [5,6,3,4,2,0,1,7,8,9] (by decide)) v106 v57 v64 v35 v43 v21 v2 v18 v79 v90 v120;
  let u104 : ¬ e 3 := fun v104 => (H.a [3,4,2,0,1,7,8,9] (by decide)) v104 v35 v43 v21 v2 v18 v79 v90 v120;
  let u84 : ¬ g 8 3 := fun v84 => (H.c [7,8,3,4,2,0,1] (by decide)) v79 v84 v35 v43 v21 v2 v18;
  let u94 : ¬ g 9 3 := fun v94 => (H.c [7,8,9,3,4,2,0,1] (by decide)) v79 v90 v94 v35 v43 v21 v2 v18;
  (H.d [3,4,2,0,1] [] 0 [2,7] [] (by decide)) v35 v43 v21 v2 u104 u4 u14 u34 u44 u54 u64 u84 u94) (fun u18 => case55x13 H v106 v57 v68 v79 v90 v120 v2 v24 v35 u11 u12 u34 u44 u45 u55 v31 v21 u4 v43 u14 u15 u5 u25 u16 u17 u18))

private theorem case55x15 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (u47 : ¬ g 4 6) (u48 : ¬ g 4 7) (u49 : ¬ g 4 8) (v46 : g 4 5) : False :=
  let u55 : ¬ g 5 4 := fun v55 => (H.o 4 5) v46 v55;
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6,7,8,9] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v79 v90 v120;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [5,6,0,1,2,3,4] (by decide)) v57 v61 v2 v13 v24 v35 v46;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [5,6,7,0,1,2,3,4] (by decide)) v57 v68 v71 v2 v13 v24 v35 v46;
  let u81 : ¬ g 8 0 := fun v81 => (H.c [5,6,7,8,0,1,2,3,4] (by decide)) v57 v68 v79 v81 v2 v13 v24 v35 v46;
  let u91 : ¬ g 9 0 := fun v91 => (H.c [5,6,7,8,9,0,1,2,3,4] (by decide)) v57 v68 v79 v90 v91 v2 v13 v24 v35 v46;
  let v51 : g 5 0 := bc (fun u51 => (H.d [0,1,2,3,4] [] 0 [2,3] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u41 u51 u61 u71 u81 u91);
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1,2,3,4] [] 0 [2,5] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u31 u41 u61 u71 u81 u91);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2,3,4] [] 0 [3,5] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u21 u41 u61 u71 u81 u91);
  let u4 : ¬ g 0 3 := fun v4 => (H.o 0 3) v4 v31;
  let u115 : ¬ f 4 := fun v115 => (H.a [5,0,1,2,3,4] (by decide)) v106 v51 v2 v13 v24 v35 v115;
  let u50 : ¬ g 4 9 := fun v50 => (H.a [5,0,1,2,3,4,9] (by decide)) v106 v51 v2 v13 v24 v35 v50 v120;
  let v43 : g 4 2 := bc (fun u43 => (H.d [0,1,2,3,4] [] 1 [1,5] [] (by decide)) v2 v13 v24 v35 u115 u41 u43 u44 u45 u47 u48 u49 u50);
  let v42 : g 4 1 := bc (fun u42 => (H.d [0,1,2,3,4] [] 1 [2,5] [] (by decide)) v2 v13 v24 v35 u115 u41 u42 u44 u45 u47 u48 u49 u50);
  let u14 : ¬ g 1 3 := fun v14 => (H.c [0,1,3,4,2] (by decide)) v2 v14 v35 v43 v21;
  let u15 : ¬ g 1 4 := fun v15 => (H.c [0,1,4,2,3] (by decide)) v2 v15 v43 v24 v31;
  let u5 : ¬ g 0 4 := fun v5 => (H.c [0,4,1,2,3] (by decide)) v5 v42 v13 v24 v31;
  let u25 : ¬ g 2 4 := fun v25 => (H.o 2 4) v25 v43;
  splitP (g 1 5) (fun v16 =>
  let u104 : ¬ e 3 := fun v104 => (H.a [3,4,2,0,1,5,6,7,8,9] (by decide)) v104 v35 v43 v21 v2 v16 v57 v68 v79 v90 v120;
  let u64 : ¬ g 6 3 := fun v64 => (H.c [5,6,3,4,2,0,1] (by decide)) v57 v64 v35 v43 v21 v2 v16;
  let u74 : ¬ g 7 3 := fun v74 => (H.c [5,6,7,3,4,2,0,1] (by decide)) v57 v68 v74 v35 v43 v21 v2 v16;
  let u84 : ¬ g 8 3 := fun v84 => (H.c [5,6,7,8,3,4,2,0,1] (by decide)) v57 v68 v79 v84 v35 v43 v21 v2 v16;
  let u94 : ¬ g 9 3 := fun v94 => (H.c [5,6,7,8,9,3,4,2,0,1] (by decide)) v57 v68 v79 v90 v94 v35 v43 v21 v2 v16;
  (H.d [3,4,2,0,1] [] 0 [2,5] [] (by decide)) v35 v43 v21 v2 u104 u4 u14 u34 u44 u64 u74 u84 u94) (fun u16 => case55x14 H v106 v57 v68 v79 v90 v120 v2 v24 v35 u11 u12 u34 u44 u45 u55 v31 v21 u4 v43 u14 u15 u5 u25 u16)

private theorem case55x16 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v13 : g 1 2) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u10 : ¬ g 0 9) (v43 : g 4 2) (v42 : g 4 1) (u15 : ¬ g 1 4) (v21 : g 2 0) (u14 : ¬ g 1 3) (u4 : ¬ g 0 3) (u5 : ¬ g 0 4) (u3 : ¬ g 0 2) (u94 : ¬ g 9 3) (u54 : ¬ g 5 3) (u64 : ¬ g 6 3) : False :=
  splitP (g 7 3) (fun v74 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,6,7,3,4,1,2,0] (by decide)) v106 v57 v68 v74 v35 v42 v13 v21 v111;
  let u6 : ¬ g 0 5 := fun v6 => (H.c [5,6,7,3,4,1,2,0] (by decide)) v57 v68 v74 v35 v42 v13 v21 v6;
  let u7 : ¬ g 0 6 := fun v7 => (H.c [6,7,3,4,1,2,0] (by decide)) v68 v74 v35 v42 v13 v21 v7;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [5,6,7,3,4,1,2,0,8,9] (by decide)) v106 v57 v68 v74 v35 v42 v13 v21 v9 v90 v120;
  (H.d [3,4,1,2,0] [] 1 [1,7] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u4 u5 u6 u7 u9 u10) (fun u74 =>
  let v104 : e 3 := bc (fun u104 => (H.d [3,4,1,2,0] [] 0 [2,8] [] (by decide)) v35 v42 v13 v21 u104 u4 u14 u34 u44 u54 u64 u74 u94);
  let u16 : ¬ g 1 5 := fun v16 => (H.a [3,4,2,0,1,5,6,7,8,9] (by decide)) v104 v35 v43 v21 v2 v16 v57 v68 v79 v90 v120;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [3,4,2,0,1,6,7,8,9] (by decide)) v104 v35 v43 v21 v2 v17 v68 v79 v90 v120;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [3,4,2,0,1,7,8,9] (by decide)) v104 v35 v43 v21 v2 v18 v79 v90 v120;
  let u19 : ¬ g 1 8 := fun v19 => (H.a [3,4,2,0,1,8,9] (by decide)) v104 v35 v43 v21 v2 v19 v90 v120;
  let u20 : ¬ g 1 9 := fun v20 => (H.a [3,4,2,0,1,9] (by decide)) v104 v35 v43 v21 v2 v20 v120;
  let v112 : f 1 := bc (fun u112 => (H.d [3,4,2,0,1] [] 1 [2,3] [] (by decide)) v35 v43 v21 v2 u112 u11 u12 u15 u16 u17 u18 u19 u20);
  (H.d [3,4,2,0,1] [] 1 [2] [3,4,2,0,1] (by decide)) v35 v43 v21 v2 v104 v35 v43 v21 v2 v112 u11 u12 u14 u15 u16 u17 u18 u19 u20)

private theorem case55x17 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v13 : g 1 2) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u10 : ¬ g 0 9) (v43 : g 4 2) (v42 : g 4 1) (u15 : ¬ g 1 4) (v21 : g 2 0) (u14 : ¬ g 1 3) (u4 : ¬ g 0 3) (u5 : ¬ g 0 4) (u3 : ¬ g 0 2) (u94 : ¬ g 9 3) : False :=
  splitP (g 5 3) (fun v54 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,3,4,1,2,0] (by decide)) v106 v54 v35 v42 v13 v21 v111;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [5,3,4,1,2,0,6,7,8,9] (by decide)) v106 v54 v35 v42 v13 v21 v7 v68 v79 v90 v120;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [5,3,4,1,2,0,7,8,9] (by decide)) v106 v54 v35 v42 v13 v21 v8 v79 v90 v120;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [5,3,4,1,2,0,8,9] (by decide)) v106 v54 v35 v42 v13 v21 v9 v90 v120;
  (H.d [3,4,1,2,0] [] 1 [1,5] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u4 u5 u7 u8 u9 u10) (fun u54 =>
  splitP (g 6 3) (fun v64 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,6,3,4,1,2,0] (by decide)) v106 v57 v64 v35 v42 v13 v21 v111;
  let u6 : ¬ g 0 5 := fun v6 => (H.c [5,6,3,4,1,2,0] (by decide)) v57 v64 v35 v42 v13 v21 v6;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [5,6,3,4,1,2,0,7,8,9] (by decide)) v106 v57 v64 v35 v42 v13 v21 v8 v79 v90 v120;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [5,6,3,4,1,2,0,8,9] (by decide)) v106 v57 v64 v35 v42 v13 v21 v9 v90 v120;
  (H.d [3,4,1,2,0] [] 1 [1,6] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u4 u5 u6 u8 u9 u10) (fun u64 => case55x16 H v106 v57 v68 v79 v90 v120 v2 v13 v35 u1 u11 u12 u34 u44 u10 v43 v42 u15 v21 u14 u4 u5 u3 u94 u54 u64))

private theorem case55x18 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (u47 : ¬ g 4 6) (u48 : ¬ g 4 7) (u49 : ¬ g 4 8) (u46 : ¬ g 4 5) (u51 : ¬ g 5 0) (u61 : ¬ g 6 0) (u71 : ¬ g 7 0) (u81 : ¬ g 8 0) (v91 : g 9 0) : False :=
  let u10 : ¬ g 0 9 := fun v10 => (H.o 0 9) v10 v91;
  let u115 : ¬ f 4 := fun v115 => (H.a [5,6,7,8,9,0,1,2,3,4] (by decide)) v106 v57 v68 v79 v90 v91 v2 v13 v24 v35 v115;
  let v50 : g 4 9 := bc (fun u50 => (H.d [0,1,2,3,4] [] 1 [1,2] [] (by decide)) v2 v13 v24 v35 u115 u41 u44 u45 u46 u47 u48 u49 u50);
  let v43 : g 4 2 := bc (fun u43 => (H.d [0,1,2,3,4] [] 1 [1,9] [] (by decide)) v2 v13 v24 v35 u115 u41 u43 u44 u45 u46 u47 u48 u49);
  let v42 : g 4 1 := bc (fun u42 => (H.d [0,1,2,3,4] [] 1 [2,9] [] (by decide)) v2 v13 v24 v35 u115 u41 u42 u44 u45 u46 u47 u48 u49);
  let u15 : ¬ g 1 4 := fun v15 => (H.o 1 4) v15 v42;
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,9] (by decide)) v101 v2 v13 v24 v35 v50 v120;
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1,2,3,4] [] 0 [2,9] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u31 u41 u51 u61 u71 u81);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2,3,4] [] 0 [3,9] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u21 u41 u51 u61 u71 u81);
  let u14 : ¬ g 1 3 := fun v14 => (H.c [0,1,3,4,2] (by decide)) v2 v14 v35 v43 v21;
  let u4 : ¬ g 0 3 := fun v4 => (H.c [0,3,4,1,2] (by decide)) v4 v35 v42 v13 v21;
  let u5 : ¬ g 0 4 := fun v5 => (H.c [0,4,1,2,3] (by decide)) v5 v42 v13 v24 v31;
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  splitP (g 9 3) (fun v94 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [5,6,7,8,9,3,4,1,2,0] (by decide)) v106 v57 v68 v79 v90 v94 v35 v42 v13 v21 v111;
  let u6 : ¬ g 0 5 := fun v6 => (H.c [5,6,7,8,9,3,4,1,2,0] (by decide)) v57 v68 v79 v90 v94 v35 v42 v13 v21 v6;
  let u7 : ¬ g 0 6 := fun v7 => (H.c [6,7,8,9,3,4,1,2,0] (by decide)) v68 v79 v90 v94 v35 v42 v13 v21 v7;
  let u8 : ¬ g 0 7 := fun v8 => (H.c [7,8,9,3,4,1,2,0] (by decide)) v79 v90 v94 v35 v42 v13 v21 v8;
  let u9 : ¬ g 0 8 := fun v9 => (H.c [8,9,3,4,1,2,0] (by decide)) v90 v94 v35 v42 v13 v21 v9;
  (H.d [3,4,1,2,0] [] 1 [1,3] [] (by decide)) v35 v42 v13 v21 u111 u1 u3 u5 u6 u7 u8 u9 u10) (fun u94 => case55x17 H v106 v57 v68 v79 v90 v120 v2 v13 v35 u1 u11 u12 u34 u44 u10 v43 v42 u15 v21 u14 u4 u5 u3 u94)

private theorem case55x19 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v24 : g 2 3) (v35 : g 3 4) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (v43 : g 4 2) (u15 : ¬ g 1 4) (u25 : ¬ g 2 4) (v31 : g 3 0) (v21 : g 2 0) (u14 : ¬ g 1 3) (u4 : ¬ g 0 3) (u5 : ¬ g 0 4) (u17 : ¬ g 1 6) (u18 : ¬ g 1 7) (u19 : ¬ g 1 8) : False :=
  splitP (g 1 5) (fun v16 =>
  let u104 : ¬ e 3 := fun v104 => (H.a [3,4,2,0,1,5,6,7,8,9] (by decide)) v104 v35 v43 v21 v2 v16 v57 v68 v79 v90 v120;
  let u64 : ¬ g 6 3 := fun v64 => (H.c [5,6,3,4,2,0,1] (by decide)) v57 v64 v35 v43 v21 v2 v16;
  let u74 : ¬ g 7 3 := fun v74 => (H.c [5,6,7,3,4,2,0,1] (by decide)) v57 v68 v74 v35 v43 v21 v2 v16;
  let u84 : ¬ g 8 3 := fun v84 => (H.c [5,6,7,8,3,4,2,0,1] (by decide)) v57 v68 v79 v84 v35 v43 v21 v2 v16;
  let u94 : ¬ g 9 3 := fun v94 => (H.c [5,6,7,8,9,3,4,2,0,1] (by decide)) v57 v68 v79 v90 v94 v35 v43 v21 v2 v16;
  (H.d [3,4,2,0,1] [] 0 [2,5] [] (by decide)) v35 v43 v21 v2 u104 u4 u14 u34 u44 u64 u74 u84 u94) (fun u16 =>
  let v112 : f 1 := bc (fun u112 => (H.d [3,4,2,0,1] [] 1 [2,9] [] (by decide)) v35 v43 v21 v2 u112 u11 u12 u14 u15 u16 u17 u18 u19);
  let u55 : ¬ g 5 4 := fun v55 => (H.a [5,4,2,3,0,1] (by decide)) v106 v55 v43 v24 v31 v2 v112;
  let u65 : ¬ g 6 4 := fun v65 => (H.a [5,6,4,2,3,0,1] (by decide)) v106 v57 v65 v43 v24 v31 v2 v112;
  let u75 : ¬ g 7 4 := fun v75 => (H.a [5,6,7,4,2,3,0,1] (by decide)) v106 v57 v68 v75 v43 v24 v31 v2 v112;
  let u85 : ¬ g 8 4 := fun v85 => (H.a [5,6,7,8,4,2,3,0,1] (by decide)) v106 v57 v68 v79 v85 v43 v24 v31 v2 v112;
  let u95 : ¬ g 9 4 := fun v95 => (H.a [5,6,7,8,9,4,2,3,0,1] (by decide)) v106 v57 v68 v79 v90 v95 v43 v24 v31 v2 v112;
  let v105 : e 4 := bc (fun u105 => (H.d [4,2,3,0,1] [] 0 [0,3] [] (by decide)) v43 v24 v31 v2 u105 u15 u25 u45 u55 u65 u75 u85 u95);
  (H.d [4,2,3,0,1] [] 0 [3] [4,2,3,0,1] (by decide)) v43 v24 v31 v2 v105 v43 v24 v31 v2 v112 u5 u15 u25 u45 u55 u65 u75 u85 u95)

private theorem case55x20 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v24 : g 2 3) (v35 : g 3 4) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (v43 : g 4 2) (u15 : ¬ g 1 4) (u25 : ¬ g 2 4) (v31 : g 3 0) (v21 : g 2 0) (u14 : ¬ g 1 3) (u4 : ¬ g 0 3) (u5 : ¬ g 0 4) (u17 : ¬ g 1 6) : False :=
  splitP (g 1 7) (fun v18 =>
  let u54 : ¬ g 5 3 := fun v54 => (H.a [5,3,4,2,0,1,7,8,9] (by decide)) v106 v54 v35 v43 v21 v2 v18 v79 v90 v120;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [5,6,3,4,2,0,1,7,8,9] (by decide)) v106 v57 v64 v35 v43 v21 v2 v18 v79 v90 v120;
  let u104 : ¬ e 3 := fun v104 => (H.a [3,4,2,0,1,7,8,9] (by decide)) v104 v35 v43 v21 v2 v18 v79 v90 v120;
  let u84 : ¬ g 8 3 := fun v84 => (H.c [7,8,3,4,2,0,1] (by decide)) v79 v84 v35 v43 v21 v2 v18;
  let u94 : ¬ g 9 3 := fun v94 => (H.c [7,8,9,3,4,2,0,1] (by decide)) v79 v90 v94 v35 v43 v21 v2 v18;
  (H.d [3,4,2,0,1] [] 0 [2,7] [] (by decide)) v35 v43 v21 v2 u104 u4 u14 u34 u44 u54 u64 u84 u94) (fun u18 =>
  splitP (g 1 8) (fun v19 =>
  let u54 : ¬ g 5 3 := fun v54 => (H.a [5,3,4,2,0,1,8,9] (by decide)) v106 v54 v35 v43 v21 v2 v19 v90 v120;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [5,6,3,4,2,0,1,8,9] (by decide)) v106 v57 v64 v35 v43 v21 v2 v19 v90 v120;
  let u74 : ¬ g 7 3 := fun v74 => (H.a [5,6,7,3,4,2,0,1,8,9] (by decide)) v106 v57 v68 v74 v35 v43 v21 v2 v19 v90 v120;
  let u104 : ¬ e 3 := fun v104 => (H.a [3,4,2,0,1,8,9] (by decide)) v104 v35 v43 v21 v2 v19 v90 v120;
  let u94 : ¬ g 9 3 := fun v94 => (H.c [8,9,3,4,2,0,1] (by decide)) v90 v94 v35 v43 v21 v2 v19;
  (H.d [3,4,2,0,1] [] 0 [2,8] [] (by decide)) v35 v43 v21 v2 u104 u4 u14 u34 u44 u54 u64 u74 u94) (fun u19 => case55x19 H v106 v57 v68 v79 v90 v120 v2 v24 v35 u11 u12 u34 u44 u45 v43 u15 u25 v31 v21 u14 u4 u5 u17 u18 u19))

private theorem case55x21 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (u47 : ¬ g 4 6) (u48 : ¬ g 4 7) (u49 : ¬ g 4 8) (u46 : ¬ g 4 5) (u51 : ¬ g 5 0) (u61 : ¬ g 6 0) (u71 : ¬ g 7 0) (u81 : ¬ g 8 0) (u91 : ¬ g 9 0) : False :=
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3,4] [] 0 [2,3] [] (by decide)) v2 v13 v24 v35 u101 u1 u11 u41 u51 u61 u71 u81 u91);
  let u50 : ¬ g 4 9 := fun v50 => (H.a [0,1,2,3,4,9] (by decide)) v101 v2 v13 v24 v35 v50 v120;
  let v115 : f 4 := bc (fun u115 => (H.d [0,1,2,3,4] [] 1 [1,2] [] (by decide)) v2 v13 v24 v35 u115 u41 u44 u45 u46 u47 u48 u49 u50);
  let v43 : g 4 2 := bc (fun u43 => (H.d [0,1,2,3,4] [] 1 [1] [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v101 v2 v13 v24 v35 v115 u41 u43 u44 u45 u46 u47 u48 u49 u50);
  let v42 : g 4 1 := bc (fun u42 => (H.d [0,1,2,3,4] [] 1 [2] [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v101 v2 v13 v24 v35 v115 u41 u42 u44 u45 u46 u47 u48 u49 u50);
  let u15 : ¬ g 1 4 := fun v15 => (H.o 1 4) v15 v42;
  let u25 : ¬ g 2 4 := fun v25 => (H.o 2 4) v25 v43;
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1,2,3,4] [] 0 [2] [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v101 v2 v13 v24 v35 v115 u1 u11 u31 u41 u51 u61 u71 u81 u91);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2,3,4] [] 0 [3] [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v101 v2 v13 v24 v35 v115 u1 u11 u21 u41 u51 u61 u71 u81 u91);
  let u14 : ¬ g 1 3 := fun v14 => (H.c [0,1,3,4,2] (by decide)) v2 v14 v35 v43 v21;
  let u4 : ¬ g 0 3 := fun v4 => (H.c [0,3,4,1,2] (by decide)) v4 v35 v42 v13 v21;
  let u5 : ¬ g 0 4 := fun v5 => (H.c [0,4,1,2,3] (by decide)) v5 v42 v13 v24 v31;
  splitP (g 1 6) (fun v17 =>
  let u54 : ¬ g 5 3 := fun v54 => (H.a [5,3,4,2,0,1,6,7,8,9] (by decide)) v106 v54 v35 v43 v21 v2 v17 v68 v79 v90 v120;
  let u104 : ¬ e 3 := fun v104 => (H.a [3,4,2,0,1,6,7,8,9] (by decide)) v104 v35 v43 v21 v2 v17 v68 v79 v90 v120;
  let u74 : ¬ g 7 3 := fun v74 => (H.c [6,7,3,4,2,0,1] (by decide)) v68 v74 v35 v43 v21 v2 v17;
  let u84 : ¬ g 8 3 := fun v84 => (H.c [6,7,8,3,4,2,0,1] (by decide)) v68 v79 v84 v35 v43 v21 v2 v17;
  let u94 : ¬ g 9 3 := fun v94 => (H.c [6,7,8,9,3,4,2,0,1] (by decide)) v68 v79 v90 v94 v35 v43 v21 v2 v17;
  (H.d [3,4,2,0,1] [] 0 [2,6] [] (by decide)) v35 v43 v21 v2 u104 u4 u14 u34 u44 u54 u74 u84 u94) (fun u17 => case55x20 H v106 v57 v68 v79 v90 v120 v2 v24 v35 u11 u12 u34 u44 u45 v43 u15 u25 v31 v21 u14 u4 u5 u17)

private theorem case55x22 (H : Rules 5 5 0 g e f)
    (v106 : e 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v90 : g 8 9) (v120 : f 9) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u34 : ¬ g 3 3) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u41 : ¬ g 4 0) (u47 : ¬ g 4 6) (u48 : ¬ g 4 7) (u49 : ¬ g 4 8) (u46 : ¬ g 4 5) (u51 : ¬ g 5 0) : False :=
  splitP (g 6 0) (fun v61 =>
  let u115 : ¬ f 4 := fun v115 => (H.a [5,6,0,1,2,3,4] (by decide)) v106 v57 v61 v2 v13 v24 v35 v115;
  let u50 : ¬ g 4 9 := fun v50 => (H.a [5,6,0,1,2,3,4,9] (by decide)) v106 v57 v61 v2 v13 v24 v35 v50 v120;
  (H.d [0,1,2,3,4] [] 1 [1,2] [] (by decide)) v2 v13 v24 v35 u115 u41 u44 u45 u46 u47 u48 u49 u50) (fun u61 =>
  splitP (g 7 0) (fun v71 =>
  let u115 : ¬ f 4 := fun v115 => (H.a [5,6,7,0,1,2,3,4] (by decide)) v106 v57 v68 v71 v2 v13 v24 v35 v115;
  let u50 : ¬ g 4 9 := fun v50 => (H.a [5,6,7,0,1,2,3,4,9] (by decide)) v106 v57 v68 v71 v2 v13 v24 v35 v50 v120;
  (H.d [0,1,2,3,4] [] 1 [1,2] [] (by decide)) v2 v13 v24 v35 u115 u41 u44 u45 u46 u47 u48 u49 u50) (fun u71 =>
  splitP (g 8 0) (fun v81 =>
  let u115 : ¬ f 4 := fun v115 => (H.a [5,6,7,8,0,1,2,3,4] (by decide)) v106 v57 v68 v79 v81 v2 v13 v24 v35 v115;
  let u50 : ¬ g 4 9 := fun v50 => (H.a [5,6,7,8,0,1,2,3,4,9] (by decide)) v106 v57 v68 v79 v81 v2 v13 v24 v35 v50 v120;
  (H.d [0,1,2,3,4] [] 1 [1,2] [] (by decide)) v2 v13 v24 v35 u115 u41 u44 u45 u46 u47 u48 u49 u50) (fun u81 =>
  splitP (g 9 0) (fun v91 => case55x18 H v106 v57 v68 v79 v90 v120 v2 v13 v24 v35 u1 u11 u12 u34 u44 u45 u41 u47 u48 u49 u46 u51 u61 u71 u81 v91) (fun u91 => case55x21 H v106 v57 v68 v79 v90 v120 v2 v13 v24 v35 u1 u11 u12 u34 u44 u45 u41 u47 u48 u49 u46 u51 u61 u71 u81 u91))))

private theorem case55 (H : Rules 5 5 0 g e f) : Start 5 5 g e f :=
  fun v106 v57 v68 v79 v90 v120 v2 v13 v24 v35 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  let u34 : ¬ g 3 3 := fun v34 => (H.o 3 3) v34 v34;
  let u44 : ¬ g 4 3 := fun v44 => (H.o 3 4) v35 v44;
  let u45 : ¬ g 4 4 := fun v45 => (H.o 4 4) v45 v45;
  let u41 : ¬ g 4 0 := fun v41 => (H.c [0,1,2,3,4] (by decide)) v2 v13 v24 v35 v41;
  splitP (g 4 6) (fun v47 => case55x4 H v106 v57 v68 v79 v90 v120 v2 v13 v24 v35 u1 u11 u12 u34 u44 u45 u41 v47) (fun u47 =>
  splitP (g 4 7) (fun v48 => case55x8 H v106 v57 v68 v79 v90 v120 v2 v13 v24 v35 u1 u11 u12 u34 u44 u45 u41 u47 v48) (fun u48 =>
  splitP (g 4 8) (fun v49 => case55x12 H v106 v57 v68 v79 v90 v120 v2 v13 v24 v35 u1 u11 u12 u34 u44 u45 u41 u47 u48 v49) (fun u49 =>
  splitP (g 4 5) (fun v46 => case55x15 H v106 v57 v68 v79 v90 v120 v2 v13 v24 v35 u1 u11 u12 u34 u44 u45 u41 u47 u48 u49 v46) (fun u46 =>
  splitP (g 5 0) (fun v51 =>
  let u115 : ¬ f 4 := fun v115 => (H.a [5,0,1,2,3,4] (by decide)) v106 v51 v2 v13 v24 v35 v115;
  let u50 : ¬ g 4 9 := fun v50 => (H.a [5,0,1,2,3,4,9] (by decide)) v106 v51 v2 v13 v24 v35 v50 v120;
  (H.d [0,1,2,3,4] [] 1 [1,2] [] (by decide)) v2 v13 v24 v35 u115 u41 u44 u45 u46 u47 u48 u49 u50) (fun u51 => case55x22 H v106 v57 v68 v79 v90 v120 v2 v13 v24 v35 u1 u11 u12 u34 u44 u45 u41 u47 u48 u49 u46 u51)))))

-- Ear of size 2, longest remaining path of size 4.
private theorem case24x1 (H : Rules 2 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v116 : f 5) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (v103 : e 2) (u15 : ¬ g 1 4) (v21 : g 2 0) (u3 : ¬ g 0 2) (v111 : f 0) : False :=
  let u101 : ¬ e 0 := fun v101 => (H.a [0] (by decide)) v101 v111;
  let u52 : ¬ g 5 1 := fun v52 => (H.a [4,5,1,2,3,0] (by decide)) v105 v46 v52 v13 v24 v31 v111;
  splitP (g 1 3) (fun v14 =>
  let u32 : ¬ g 3 1 := fun v32 => (H.o 1 3) v14 v32;
  let u35 : ¬ g 3 4 := fun v35 => (H.a [2,0,1,3,4,5] (by decide)) v103 v21 v2 v14 v35 v46 v116;
  let v114 : f 3 := bc (fun u114 => (H.d [2,0,1,3] [] 1 [0,5] [] (by decide)) v21 v2 v14 u114 u32 u33 u34 u35);
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let v41 : g 4 0 := bc (fun u41 => (H.d [0,1,2,3] [] 0 [2,3] [] (by decide)) v2 v13 v24 u101 u1 u11 u41 u51);
  let v36 : g 3 5 := bc (fun u36 => (H.d [0,1,2,3] [] 1 [0] [4,0,1,2,3] (by decide)) v2 v13 v24 v105 v41 v2 v13 v24 v114 u32 u33 u34 u35 u36);
  let u43 : ¬ g 4 2 := fun v43 => (H.a [4,2,0,1,3,5] (by decide)) v105 v43 v21 v2 v14 v36 v116;
  let u53 : ¬ g 5 2 := fun v53 => (H.a [4,5,2,0,1,3] (by decide)) v105 v46 v53 v21 v2 v14 v114;
  (H.d [2,0,1,3] [] 0 [1] [2,0,1,3,5] (by decide)) v21 v2 v14 v103 v21 v2 v14 v36 v116 u3 u23 u33 u43 u53) (fun u14 =>
  let v112 : f 1 := bc (fun u112 => (H.d [2,3,0,1] [] 1 [2,5] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u15);
  let u102 : ¬ e 1 := fun v102 => (H.a [1] (by decide)) v102 v112;
  let v42 : g 4 1 := bc (fun u42 => (H.d [1,2,3,0] [] 0 [0,3] [] (by decide)) v13 v24 v31 u102 u12 u22 u42 u52);
  let v32 : g 3 1 := bc (fun u32 => (H.d [1,2,3,0] [] 0 [0,4] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u52);
  let u54 : ¬ g 5 3 := fun v54 => (H.a [4,5,3,1,2,0] (by decide)) v105 v46 v54 v32 v13 v21 v111;
  let v104 : e 3 := bc (fun u104 => (H.d [3,1,2,0] [] 0 [2,4] [] (by decide)) v32 v13 v21 u104 u4 u14 u34 u54);
  let u6 : ¬ g 0 5 := fun v6 => (H.a [4,1,2,3,0,5] (by decide)) v105 v42 v13 v24 v31 v6 v116;
  let v5 : g 0 4 := bc (fun u5 => (H.d [1,2,3,0] [] 1 [1] [4,1,2,3,0] (by decide)) v13 v24 v31 v105 v42 v13 v24 v31 v111 u1 u3 u4 u5 u6);
  (H.a [3,1,2,0,4,5] (by decide)) v104 v32 v13 v21 v5 v46 v116)

private theorem case24x2 (H : Rules 2 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v116 : f 5) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u113 : ¬ f 2) (u21 : ¬ g 2 0) : False :=
  let v26 : g 2 5 := bc (fun u26 => (H.d [3,0,1,2] [] 1 [3,4] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u26);
  let v25 : g 2 4 := bc (fun u25 => (H.d [3,0,1,2] [] 1 [3,5] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u25);
  let u104 : ¬ e 3 := fun v104 => (H.a [3,0,1,2,4,5] (by decide)) v104 v31 v2 v13 v25 v46 v116;
  let u44 : ¬ g 4 3 := fun v44 => (H.a [4,3,0,1,2,5] (by decide)) v105 v44 v31 v2 v13 v26 v116;
  let v54 : g 5 3 := bc (fun u54 => (H.d [3,0,1,2] [] 0 [1,2] [] (by decide)) v31 v2 v13 u104 u4 u34 u44 u54);
  let v14 : g 1 3 := bc (fun u14 => (H.d [3,0,1,2] [] 0 [2,5] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44);
  let u32 : ¬ g 3 1 := fun v32 => (H.o 1 3) v14 v32;
  let u36 : ¬ g 3 5 := fun v36 => (H.o 3 5) v36 v54;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [0,4] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u36);
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [3,4] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u51);
  let u111 : ¬ f 0 := fun v111 => (H.a [0] (by decide)) v101 v111;
  splitP (e 1) (fun v102 =>
  let u5 : ¬ g 0 4 := fun v5 => (H.a [1,2,3,0,4,5] (by decide)) v102 v13 v24 v31 v5 v46 v116;
  let v3 : g 0 2 := bc (fun u3 => (H.d [1,2,3,0] [] 1 [1,5] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u5);
  (H.a [1,3,0,2,4,5] (by decide)) v102 v14 v31 v3 v25 v46 v116) (fun u102 =>
  let v42 : g 4 1 := bc (fun u42 => (H.d [1,2,3,0] [] 0 [0,5] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42);
  let u3 : ¬ g 0 2 := fun v3 => (H.a [4,1,3,0,2,5] (by decide)) v105 v42 v14 v31 v3 v26 v116;
  let u6 : ¬ g 0 5 := fun v6 => (H.a [4,1,2,3,0,5] (by decide)) v105 v42 v13 v24 v31 v6 v116;
  (H.d [1,2,3,0] [] 1 [1,4] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u6)

private theorem case24x3 (H : Rules 2 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v116 : f 5) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (v103 : e 2) : False :=
  let u113 : ¬ f 2 := fun v113 => (H.a [2] (by decide)) v103 v113;
  let u15 : ¬ g 1 4 := fun v15 => (H.a [2,3,0,1,4,5] (by decide)) v103 v24 v31 v2 v15 v46 v116;
  splitP (g 2 0) (fun v21 =>
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  splitP (f 0) (fun v111 => case24x1 H v105 v46 v116 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 v103 u15 v21 u3 v111) (fun u111 =>
  let v6 : g 0 5 := bc (fun u6 => (H.d [1,2,3,0] [] 1 [1,4] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u6);
  let v5 : g 0 4 := bc (fun u5 => (H.d [1,2,3,0] [] 1 [1,5] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u5);
  let u102 : ¬ e 1 := fun v102 => (H.a [1,2,3,0,4,5] (by decide)) v102 v13 v24 v31 v5 v46 v116;
  let u42 : ¬ g 4 1 := fun v42 => (H.a [4,1,2,3,0,5] (by decide)) v105 v42 v13 v24 v31 v6 v116;
  let v32 : g 3 1 := bc (fun u32 => (H.d [1,2,3,0] [] 0 [0,5] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42);
  let u104 : ¬ e 3 := fun v104 => (H.a [3,1,2,0,4,5] (by decide)) v104 v32 v13 v21 v5 v46 v116;
  let u44 : ¬ g 4 3 := fun v44 => (H.a [4,3,1,2,0,5] (by decide)) v105 v44 v32 v13 v21 v6 v116;
  let v14 : g 1 3 := bc (fun u14 => (H.d [3,1,2,0] [] 0 [2,5] [] (by decide)) v32 v13 v21 u104 u4 u14 u34 u44);
  (H.o 1 3) v14 v32)) (fun u21 => case24x2 H v105 v46 v116 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 u113 u21)

private theorem case24x4 (H : Rules 2 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v116 : f 5) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (v31 : g 3 0) (u103 : ¬ e 2) (v3 : g 0 2) (u21 : ¬ g 2 0) (u32 : ¬ g 3 1) (u102 : ¬ e 1) : False :=
  let v52 : g 5 1 := bc (fun u52 => (H.d [1,2,3,0] [] 0 [0,4] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u52);
  let v42 : g 4 1 := bc (fun u42 => (H.d [1,2,3,0] [] 0 [0,5] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42);
  let u15 : ¬ g 1 4 := fun v15 => (H.o 1 4) v15 v42;
  let u16 : ¬ g 1 5 := fun v16 => (H.o 1 5) v16 v52;
  let v112 : f 1 := bc (fun u112 => (H.d [2,3,0,1] [] 1 [2,3] [] (by decide)) v24 v31 v2 u112 u11 u12 u15 u16);
  let u53 : ¬ g 5 2 := fun v53 => (H.a [4,5,2,3,0,1] (by decide)) v105 v46 v53 v24 v31 v2 v112;
  let v43 : g 4 2 := bc (fun u43 => (H.d [2,3,0,1] [] 0 [0,1] [] (by decide)) v24 v31 v2 u103 u23 u33 u43 u53);
  let v14 : g 1 3 := bc (fun u14 => (H.d [2,3,0,1] [] 1 [2] [4,2,3,0,1] (by decide)) v24 v31 v2 v105 v43 v24 v31 v2 v112 u11 u12 u14 u15 u16);
  let u25 : ¬ g 2 4 := fun v25 => (H.o 2 4) v25 v43;
  let u26 : ¬ g 2 5 := fun v26 => (H.a [4,1,3,0,2,5] (by decide)) v105 v42 v14 v31 v3 v26 v116;
  let u113 : ¬ f 2 := fun v113 => (H.a [4,5,1,3,0,2] (by decide)) v105 v46 v52 v14 v31 v3 v113;
  (H.d [1,3,0,2] [] 1 [1,3] [] (by decide)) v14 v31 v3 u113 u21 u23 u25 u26

private theorem case24x5 (H : Rules 2 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v116 : f 5) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (v31 : g 3 0) (u4 : ¬ g 0 3) (u103 : ¬ e 2) (v3 : g 0 2) (u21 : ¬ g 2 0) (v101 : e 0) : False :=
  let u111 : ¬ f 0 := fun v111 => (H.a [0] (by decide)) v101 v111;
  splitP (g 3 1) (fun v32 =>
  let u14 : ¬ g 1 3 := fun v14 => (H.o 1 3) v14 v32;
  let u15 : ¬ g 1 4 := fun v15 => (H.a [0,2,3,1,4,5] (by decide)) v101 v3 v24 v32 v15 v46 v116;
  let v112 : f 1 := bc (fun u112 => (H.d [0,2,3,1] [] 1 [2,5] [] (by decide)) v3 v24 v32 u112 u11 u12 u14 u15);
  let u53 : ¬ g 5 2 := fun v53 => (H.a [4,5,2,3,0,1] (by decide)) v105 v46 v53 v24 v31 v2 v112;
  let v43 : g 4 2 := bc (fun u43 => (H.d [2,3,0,1] [] 0 [0,1] [] (by decide)) v24 v31 v2 u103 u23 u33 u43 u53);
  let v16 : g 1 5 := bc (fun u16 => (H.d [2,3,0,1] [] 1 [2] [4,2,3,0,1] (by decide)) v24 v31 v2 v105 v43 v24 v31 v2 v112 u11 u12 u14 u15 u16);
  let u41 : ¬ g 4 0 := fun v41 => (H.a [4,0,2,3,1,5] (by decide)) v105 v41 v3 v24 v32 v16 v116;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,2,3,1] (by decide)) v105 v46 v51 v3 v24 v32 v112;
  (H.d [0,2,3,1] [] 0 [3] [0,2,3,1,5] (by decide)) v3 v24 v32 v101 v3 v24 v32 v16 v116 u1 u11 u21 u41 u51) (fun u32 =>
  splitP (e 1) (fun v102 =>
  let u112 : ¬ f 1 := fun v112 => (H.a [1] (by decide)) v102 v112;
  let u5 : ¬ g 0 4 := fun v5 => (H.a [1,2,3,0,4,5] (by decide)) v102 v13 v24 v31 v5 v46 v116;
  let v6 : g 0 5 := bc (fun u6 => (H.d [1,2,3,0] [] 1 [1,2] [] (by decide)) v13 v24 v31 u111 u1 u4 u5 u6);
  let u42 : ¬ g 4 1 := fun v42 => (H.a [4,1,2,3,0,5] (by decide)) v105 v42 v13 v24 v31 v6 v116;
  let v52 : g 5 1 := bc (fun u52 => (H.d [1,2,3,0] [] 0 [0] [1,2,3,0,5] (by decide)) v13 v24 v31 v102 v13 v24 v31 v6 v116 u12 u22 u32 u42 u52);
  let u16 : ¬ g 1 5 := fun v16 => (H.o 1 5) v16 v52;
  let v14 : g 1 3 := bc (fun u14 => (H.d [2,3,0,1] [] 1 [2,4] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u16);
  let u25 : ¬ g 2 4 := fun v25 => (H.a [1,3,0,2,4,5] (by decide)) v102 v14 v31 v3 v25 v46 v116;
  let u113 : ¬ f 2 := fun v113 => (H.a [4,5,1,3,0,2] (by decide)) v105 v46 v52 v14 v31 v3 v113;
  (H.d [1,3,0,2] [] 1 [3,5] [] (by decide)) v14 v31 v3 u113 u21 u22 u23 u25) (fun u102 => case24x4 H v105 v46 v116 v2 v13 v24 u11 u12 u22 u23 u33 v31 u103 v3 u21 u32 u102))

private theorem case24x6 (H : Rules 2 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v116 : f 5) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u103 : ¬ e 2) (u3 : ¬ g 0 2) : False :=
  let v53 : g 5 2 := bc (fun u53 => (H.d [2,3,0,1] [] 0 [1,4] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u53);
  let v43 : g 4 2 := bc (fun u43 => (H.d [2,3,0,1] [] 0 [1,5] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u43);
  let u16 : ¬ g 1 5 := fun v16 => (H.a [4,2,3,0,1,5] (by decide)) v105 v43 v24 v31 v2 v16 v116;
  let u112 : ¬ f 1 := fun v112 => (H.a [4,5,2,3,0,1] (by decide)) v105 v46 v53 v24 v31 v2 v112;
  let v15 : g 1 4 := bc (fun u15 => (H.d [2,3,0,1] [] 1 [2,3] [] (by decide)) v24 v31 v2 u112 u11 u12 u15 u16);
  let v14 : g 1 3 := bc (fun u14 => (H.d [2,3,0,1] [] 1 [2,4] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u16);
  let u32 : ¬ g 3 1 := fun v32 => (H.o 1 3) v14 v32;
  let u42 : ¬ g 4 1 := fun v42 => (H.o 1 4) v15 v42;
  let v102 : e 1 := bc (fun u102 => (H.d [1,2,3,0] [] 0 [0,5] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42);
  let u5 : ¬ g 0 4 := fun v5 => (H.a [1,2,3,0,4,5] (by decide)) v102 v13 v24 v31 v5 v46 v116;
  let v111 : f 0 := bc (fun u111 => (H.d [1,2,3,0] [] 1 [1,5] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u5);
  let u101 : ¬ e 0 := fun v101 => (H.a [0] (by decide)) v101 v111;
  splitP (f 3) (fun v114 =>
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2,3] [] 0 [3,4] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u51);
  (H.a [4,5,2,0,1,3] (by decide)) v105 v46 v53 v21 v2 v14 v114) (fun u114 =>
  let v36 : g 3 5 := bc (fun u36 => (H.d [0,1,2,3] [] 1 [0,4] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u36);
  let u21 : ¬ g 2 0 := fun v21 => (H.a [4,2,0,1,3,5] (by decide)) v105 v43 v21 v2 v14 v36 v116;
  let u41 : ¬ g 4 0 := fun v41 => (H.a [4,0,1,2,3,5] (by decide)) v105 v41 v2 v13 v24 v36 v116;
  (H.d [0,1,2,3] [] 0 [3,5] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41)

private theorem case24x7 (H : Rules 2 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v116 : f 5) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u103 : ¬ e 2) : False :=
  splitP (g 0 2) (fun v3 =>
  let u21 : ¬ g 2 0 := fun v21 => (H.o 0 2) v3 v21;
  splitP (e 0) (fun v101 => case24x5 H v105 v46 v116 v2 v13 v24 u1 u11 u12 u22 u23 u33 v31 u4 u103 v3 u21 v101) (fun u101 =>
  let v51 : g 5 0 := bc (fun u51 => (H.d [0,1,2,3] [] 0 [3,4] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u51);
  let v41 : g 4 0 := bc (fun u41 => (H.d [0,1,2,3] [] 0 [3,5] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41);
  let u36 : ¬ g 3 5 := fun v36 => (H.a [4,0,1,2,3,5] (by decide)) v105 v41 v2 v13 v24 v36 v116;
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let v32 : g 3 1 := bc (fun u32 => (H.d [0,1,2,3] [] 1 [0,4] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u36);
  let u16 : ¬ g 1 5 := fun v16 => (H.a [4,0,2,3,1,5] (by decide)) v105 v41 v3 v24 v32 v16 v116;
  let u112 : ¬ f 1 := fun v112 => (H.a [4,5,0,2,3,1] (by decide)) v105 v46 v51 v3 v24 v32 v112;
  let v14 : g 1 3 := bc (fun u14 => (H.d [0,2,3,1] [] 1 [2,4] [] (by decide)) v3 v24 v32 u112 u11 u12 u14 u16);
  (H.o 1 3) v14 v32)) (fun u3 => case24x6 H v105 v46 v116 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 u103 u3)

private theorem case24x8 (H : Rules 2 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v116 : f 5) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u31 : ¬ g 3 0) (v114 : f 3) (u104 : ¬ e 3) (u51 : ¬ g 5 0) (v101 : e 0) (u111 : ¬ f 0) (u35 : ¬ g 3 4) (u41 : ¬ g 4 0) : False :=
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2,3] [] 0 [] [] (by decide)) v2 v13 v24 u1 u11 u21 u31 u41 u51);
  let u36 : ¬ g 3 5 := fun v36 => (H.d [0,1,2,3] [] 0 [2] [0,1,2,3,5] (by decide)) v2 v13 v24 v101 v2 v13 v24 v36 v116 u1 u11 u31 u41 u51;
  let v32 : g 3 1 := bc (fun u32 => (H.d [0,1,2,3] [] 1 [] [] (by decide)) v2 v13 v24 u31 u32 u33 u34 u35 u36);
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  let u14 : ¬ g 1 3 := fun v14 => (H.o 1 3) v14 v32;
  splitP (g 0 3) (fun v4 =>
  let u25 : ¬ g 2 4 := fun v25 => (H.a [0,3,1,2,4,5] (by decide)) v101 v4 v32 v13 v25 v46 v116;
  let u26 : ¬ g 2 5 := fun v26 => (H.d [0,3,1,2] [] 0 [2] [0,3,1,2,5] (by decide)) v4 v32 v13 v101 v4 v32 v13 v26 v116 u1 u11 u31 u41 u51;
  let v113 : f 2 := bc (fun u113 => (H.d [0,3,1,2] [] 1 [0,3] [] (by decide)) v4 v32 v13 u113 u22 u23 u25 u26);
  let u52 : ¬ g 5 1 := fun v52 => (H.a [4,5,1,2,0,3] (by decide)) v105 v46 v52 v13 v21 v4 v114;
  let u42 : ¬ g 4 1 := fun v42 => (H.d [1,2,0,3] [] 1 [1] [4,1,2,0,3] (by decide)) v13 v21 v4 v105 v42 v13 v21 v4 v114 u31 u33 u34 u35 u36;
  let u103 : ¬ e 2 := fun v103 => (H.a [2] (by decide)) v103 v113;
  let v102 : e 1 := bc (fun u102 => (H.d [1,2,0,3] [] 0 [0,3] [] (by decide)) v13 v21 v4 u102 u12 u22 u42 u52);
  let v43 : g 4 2 := bc (fun u43 => (H.d [2,0,3,1] [] 0 [1,5] [] (by decide)) v21 v4 v32 u103 u3 u23 u33 u43);
  let u112 : ¬ f 1 := fun v112 => (H.a [1] (by decide)) v102 v112;
  let u16 : ¬ g 1 5 := fun v16 => (H.a [4,2,0,3,1,5] (by decide)) v105 v43 v21 v4 v32 v16 v116;
  (H.d [2,0,3,1] [] 1 [2,4] [] (by decide)) v21 v4 v32 u112 u11 u12 u14 u16) (fun u4 =>
  let v44 : g 4 3 := bc (fun u44 => (H.d [3,1,2,0] [] 0 [2,5] [] (by decide)) v32 v13 v21 u104 u4 u14 u34 u44);
  let v6 : g 0 5 := bc (fun u6 => (H.d [3,1,2,0] [] 1 [1,4] [] (by decide)) v32 v13 v21 u111 u1 u3 u4 u6);
  (H.a [4,3,1,2,0,5] (by decide)) v105 v44 v32 v13 v21 v6 v116)

private theorem case24x9 (H : Rules 2 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v116 : f 5) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u31 : ¬ g 3 0) : False :=
  splitP (f 3) (fun v114 =>
  let u104 : ¬ e 3 := fun v104 => (H.a [3] (by decide)) v104 v114;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [2,4] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u51);
  let u111 : ¬ f 0 := fun v111 => (H.a [0] (by decide)) v101 v111;
  let u35 : ¬ g 3 4 := fun v35 => (H.a [0,1,2,3,4,5] (by decide)) v101 v2 v13 v24 v35 v46 v116;
  splitP (g 4 0) (fun v41 =>
  let u36 : ¬ g 3 5 := fun v36 => (H.a [4,0,1,2,3,5] (by decide)) v105 v41 v2 v13 v24 v36 v116;
  (H.d [0,1,2,3] [] 1 [1] [4,0,1,2,3] (by decide)) v2 v13 v24 v105 v41 v2 v13 v24 v114 u31 u33 u34 u35 u36) (fun u41 => case24x8 H v105 v46 v116 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 u31 v114 u104 u51 v101 u111 u35 u41)) (fun u114 =>
  let v36 : g 3 5 := bc (fun u36 => (H.d [0,1,2,3] [] 1 [1,4] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u36);
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [1,5] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u35);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5] (by decide)) v101 v2 v13 v24 v35 v46 v116;
  let u41 : ¬ g 4 0 := fun v41 => (H.a [4,0,1,2,3,5] (by decide)) v105 v41 v2 v13 v24 v36 v116;
  (H.d [0,1,2,3] [] 0 [2,5] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u41)

private theorem case24 (H : Rules 2 4 1 g e f) : Start 2 4 g e f :=
  fun v105 v46 v116 v2 v13 v24 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  let u22 : ¬ g 2 1 := fun v22 => (H.o 1 2) v13 v22;
  let u23 : ¬ g 2 2 := fun v23 => (H.o 2 2) v23 v23;
  let u33 : ¬ g 3 2 := fun v33 => (H.o 2 3) v24 v33;
  let u34 : ¬ g 3 3 := fun v34 => (H.o 3 3) v34 v34;
  splitP (g 3 0) (fun v31 =>
  let u4 : ¬ g 0 3 := fun v4 => (H.o 0 3) v4 v31;
  splitP (e 2) (fun v103 => case24x3 H v105 v46 v116 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 v103) (fun u103 => case24x7 H v105 v46 v116 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 u103)) (fun u31 => case24x9 H v105 v46 v116 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 u31)

-- Ear of size 3, longest remaining path of size 4.
private theorem case34x1 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (v14 : g 1 3) (u32 : ¬ g 3 1) (v3 : g 0 2) (u21 : ¬ g 2 0) (u42 : ¬ g 4 1) (u52 : ¬ g 5 1) : False :=
  let v102 : e 1 := bc (fun u102 => (H.d [1,2,3,0] [] 0 [0,6] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42 u52);
  let u25 : ¬ g 2 4 := fun v25 => (H.a [1,3,0,2,4,5,6] (by decide)) v102 v14 v31 v3 v25 v46 v57 v117;
  let u26 : ¬ g 2 5 := fun v26 => (H.a [1,3,0,2,5,6] (by decide)) v102 v14 v31 v3 v26 v57 v117;
  let v113 : f 2 := bc (fun u113 => (H.d [1,3,0,2] [] 1 [3,6] [] (by decide)) v14 v31 v3 u113 u21 u22 u23 u25 u26);
  let u54 : ¬ g 5 3 := fun v54 => (H.a [4,5,3,0,1,2] (by decide)) v105 v46 v54 v31 v2 v13 v113;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [4,5,6,3,0,1,2] (by decide)) v105 v46 v57 v64 v31 v2 v13 v113;
  let u5 : ¬ g 0 4 := fun v5 => (H.a [1,2,3,0,4,5,6] (by decide)) v102 v13 v24 v31 v5 v46 v57 v117;
  let u6 : ¬ g 0 5 := fun v6 => (H.a [1,2,3,0,5,6] (by decide)) v102 v13 v24 v31 v6 v57 v117;
  let u62 : ¬ g 6 1 := fun v62 => (H.a [4,5,6,1,3,0,2] (by decide)) v105 v46 v57 v62 v14 v31 v3 v113;
  let u27 : ¬ g 2 6 := fun v27 => (H.d [1,3,0,2] [] 0 [0] [1,3,0,2,6] (by decide)) v14 v31 v3 v102 v14 v31 v3 v27 v117 u12 u22 u32 u42 u52 u62;
  let u44 : ¬ g 4 3 := fun v44 => (H.d [3,0,1,2] [] 1 [3] [4,3,0,1,2] (by decide)) v31 v2 v13 v105 v44 v31 v2 v13 v113 u21 u22 u23 u25 u26 u27;
  let u7 : ¬ g 0 6 := fun v7 => (H.d [1,2,3,0] [] 0 [0] [1,2,3,0,6] (by decide)) v13 v24 v31 v102 v13 v24 v31 v7 v117 u12 u22 u32 u42 u52 u62;
  let v111 : f 0 := bc (fun u111 => (H.d [1,2,3,0] [] 1 [1,2] [] (by decide)) v13 v24 v31 u111 u1 u4 u5 u6 u7);
  let v104 : e 3 := bc (fun u104 => (H.d [3,0,1,2] [] 0 [1,2] [] (by decide)) v31 v2 v13 u104 u4 u34 u44 u54 u64);
  let u101 : ¬ e 0 := fun v101 => (H.a [0] (by decide)) v101 v111;
  let u114 : ¬ f 3 := fun v114 => (H.a [3] (by decide)) v104 v114;
  splitP (g 4 0) (fun v41 =>
  let u36 : ¬ g 3 5 := fun v36 => (H.a [4,0,1,2,3,5,6] (by decide)) v105 v41 v2 v13 v24 v36 v57 v117;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,0,1,2,3,6] (by decide)) v105 v41 v2 v13 v24 v37 v117;
  (H.d [0,1,2,3] [] 1 [0,4] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u36 u37) (fun u41 =>
  let v61 : g 6 0 := bc (fun u61 => (H.d [0,1,2,3] [] 0 [3,5] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u61);
  let v51 : g 5 0 := bc (fun u51 => (H.d [0,1,2,3] [] 0 [3,6] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u51);
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,5,0,1,2,3,6] (by decide)) v105 v46 v51 v2 v13 v24 v37 v117;
  let u35 : ¬ g 3 4 := fun v35 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  (H.d [0,1,2,3] [] 1 [0,5] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u37)

private theorem case34x2 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (v14 : g 1 3) (u32 : ¬ g 3 1) (v3 : g 0 2) : False :=
  let u21 : ¬ g 2 0 := fun v21 => (H.o 0 2) v3 v21;
  splitP (g 4 1) (fun v42 =>
  let u26 : ¬ g 2 5 := fun v26 => (H.a [4,1,3,0,2,5,6] (by decide)) v105 v42 v14 v31 v3 v26 v57 v117;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [4,1,3,0,2,6] (by decide)) v105 v42 v14 v31 v3 v27 v117;
  let v113 : f 2 := bc (fun u113 => (H.d [1,3,0,2] [] 1 [3,4] [] (by decide)) v14 v31 v3 u113 u21 u22 u23 u26 u27);
  let v25 : g 2 4 := bc (fun u25 => (H.d [1,3,0,2] [] 1 [3] [4,1,3,0,2] (by decide)) v14 v31 v3 v105 v42 v14 v31 v3 v113 u21 u22 u23 u25 u26 u27);
  let u102 : ¬ e 1 := fun v102 => (H.a [1,3,0,2,4,5,6] (by decide)) v102 v14 v31 v3 v25 v46 v57 v117;
  let u52 : ¬ g 5 1 := fun v52 => (H.a [4,5,1,3,0,2] (by decide)) v105 v46 v52 v14 v31 v3 v113;
  let u62 : ¬ g 6 1 := fun v62 => (H.a [4,5,6,1,3,0,2] (by decide)) v105 v46 v57 v62 v14 v31 v3 v113;
  (H.d [1,3,0,2] [] 0 [0,4] [] (by decide)) v14 v31 v3 u102 u12 u22 u32 u52 u62) (fun u42 =>
  splitP (g 5 1) (fun v52 =>
  let u113 : ¬ f 2 := fun v113 => (H.a [4,5,1,3,0,2] (by decide)) v105 v46 v52 v14 v31 v3 v113;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [4,5,1,3,0,2,6] (by decide)) v105 v46 v52 v14 v31 v3 v27 v117;
  let v25 : g 2 4 := bc (fun u25 => (H.d [1,3,0,2] [] 1 [3,5] [] (by decide)) v14 v31 v3 u113 u21 u22 u23 u25 u27);
  let u102 : ¬ e 1 := fun v102 => (H.a [1,3,0,2,4,5,6] (by decide)) v102 v14 v31 v3 v25 v46 v57 v117;
  let u62 : ¬ g 6 1 := fun v62 => (H.c [4,5,6,1,3,0,2] (by decide)) v46 v57 v62 v14 v31 v3 v25;
  (H.d [1,3,0,2] [] 0 [0,5] [] (by decide)) v14 v31 v3 u102 u12 u22 u32 u42 u62) (fun u52 => case34x1 H v105 v46 v57 v117 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 v14 u32 v3 u21 u42 u52))

private theorem case34x3 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (v14 : g 1 3) (u32 : ¬ g 3 1) (u3 : ¬ g 0 2) (v21 : g 2 0) (u37 : ¬ g 3 6) (u35 : ¬ g 3 4) : False :=
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [0,5] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u37);
  let u53 : ¬ g 5 2 := fun v53 => (H.a [4,5,2,0,1,3] (by decide)) v105 v46 v53 v21 v2 v14 v114;
  let u63 : ¬ g 6 2 := fun v63 => (H.a [4,5,6,2,0,1,3] (by decide)) v105 v46 v57 v63 v21 v2 v14 v114;
  let v103 : e 2 := bc (fun u103 => (H.d [2,0,1,3] [] 0 [1,4] [] (by decide)) v21 v2 v14 u103 u3 u23 u33 u53 u63);
  let u15 : ¬ g 1 4 := fun v15 => (H.a [2,3,0,1,4,5,6] (by decide)) v103 v24 v31 v2 v15 v46 v57 v117;
  let u16 : ¬ g 1 5 := fun v16 => (H.a [2,3,0,1,5,6] (by decide)) v103 v24 v31 v2 v16 v57 v117;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  let u36 : ¬ g 3 5 := fun v36 => (H.a [2,0,1,3,5,6] (by decide)) v103 v21 v2 v14 v36 v57 v117;
  let u43 : ¬ g 4 2 := fun v43 => (H.d [2,0,1,3] [] 1 [0] [4,2,0,1,3] (by decide)) v21 v2 v14 v105 v43 v21 v2 v14 v114 u32 u33 u34 u35 u36 u37;
  let u17 : ¬ g 1 6 := fun v17 => (H.d [2,3,0,1] [] 0 [1] [2,3,0,1,6] (by decide)) v24 v31 v2 v103 v24 v31 v2 v17 v117 u3 u23 u33 u43 u53 u63;
  let v112 : f 1 := bc (fun u112 => (H.d [2,3,0,1] [] 1 [2,3] [] (by decide)) v24 v31 v2 u112 u11 u12 u15 u16 u17);
  let u102 : ¬ e 1 := fun v102 => (H.a [1] (by decide)) v102 v112;
  let u41 : ¬ g 4 0 := fun v41 => (H.d [0,1,2,3] [] 1 [0] [4,0,1,2,3] (by decide)) v2 v13 v24 v105 v41 v2 v13 v24 v114 u32 u33 u34 u35 u36 u37;
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [2,3] [] (by decide)) v2 v13 v24 u101 u1 u11 u41 u51 u61);
  let u111 : ¬ f 0 := fun v111 => (H.a [0] (by decide)) v101 v111;
  splitP (g 4 1) (fun v42 =>
  let u6 : ¬ g 0 5 := fun v6 => (H.a [4,1,2,3,0,5,6] (by decide)) v105 v42 v13 v24 v31 v6 v57 v117;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [4,1,2,3,0,6] (by decide)) v105 v42 v13 v24 v31 v7 v117;
  (H.d [1,2,3,0] [] 1 [1,4] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u6 u7) (fun u42 =>
  let v62 : g 6 1 := bc (fun u62 => (H.d [1,2,3,0] [] 0 [0,5] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42 u62);
  let v52 : g 5 1 := bc (fun u52 => (H.d [1,2,3,0] [] 0 [0,6] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42 u52);
  let u7 : ¬ g 0 6 := fun v7 => (H.a [4,5,1,2,3,0,6] (by decide)) v105 v46 v52 v13 v24 v31 v7 v117;
  let u5 : ¬ g 0 4 := fun v5 => (H.c [4,5,6,1,2,3,0] (by decide)) v46 v57 v62 v13 v24 v31 v5;
  (H.d [1,2,3,0] [] 1 [1,5] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u5 u7)

private theorem case34x4 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (v14 : g 1 3) (u32 : ¬ g 3 1) (u3 : ¬ g 0 2) (v21 : g 2 0) : False :=
  splitP (g 3 6) (fun v37 =>
  let u43 : ¬ g 4 2 := fun v43 => (H.a [4,2,0,1,3,6] (by decide)) v105 v43 v21 v2 v14 v37 v117;
  let u53 : ¬ g 5 2 := fun v53 => (H.a [4,5,2,0,1,3,6] (by decide)) v105 v46 v53 v21 v2 v14 v37 v117;
  let v103 : e 2 := bc (fun u103 => (H.d [2,0,1,3] [] 0 [1,6] [] (by decide)) v21 v2 v14 u103 u3 u23 u33 u43 u53);
  let v63 : g 6 2 := bc (fun u63 => (H.d [2,0,1,3] [] 0 [1] [2,0,1,3,6] (by decide)) v21 v2 v14 v103 v21 v2 v14 v37 v117 u3 u23 u33 u43 u53 u63);
  let u35 : ¬ g 3 4 := fun v35 => (H.a [2,0,1,3,4,5,6] (by decide)) v103 v21 v2 v14 v35 v46 v57 v117;
  let u36 : ¬ g 3 5 := fun v36 => (H.a [2,0,1,3,5,6] (by decide)) v103 v21 v2 v14 v36 v57 v117;
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,6,2,0,1,3] (by decide)) v105 v46 v57 v63 v21 v2 v14 v114;
  (H.d [2,0,1,3] [] 1 [0,6] [] (by decide)) v21 v2 v14 u114 u32 u33 u34 u35 u36) (fun u37 =>
  splitP (g 3 4) (fun v35 =>
  let u103 : ¬ e 2 := fun v103 => (H.a [2,0,1,3,4,5,6] (by decide)) v103 v21 v2 v14 v35 v46 v57 v117;
  let u63 : ¬ g 6 2 := fun v63 => (H.c [4,5,6,2,0,1,3] (by decide)) v46 v57 v63 v21 v2 v14 v35;
  let v53 : g 5 2 := bc (fun u53 => (H.d [2,0,1,3] [] 0 [1,4] [] (by decide)) v21 v2 v14 u103 u3 u23 u33 u53 u63);
  let v43 : g 4 2 := bc (fun u43 => (H.d [2,0,1,3] [] 0 [1,5] [] (by decide)) v21 v2 v14 u103 u3 u23 u33 u43 u63);
  let u36 : ¬ g 3 5 := fun v36 => (H.a [4,2,0,1,3,5,6] (by decide)) v105 v43 v21 v2 v14 v36 v57 v117;
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,2,0,1,3] (by decide)) v105 v46 v53 v21 v2 v14 v114;
  (H.d [2,0,1,3] [] 1 [0,4] [] (by decide)) v21 v2 v14 u114 u32 u33 u34 u36 u37) (fun u35 => case34x3 H v105 v46 v57 v117 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 v14 u32 u3 v21 u37 u35))

private theorem case34x5 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (v31 : g 3 0) (u4 : ¬ g 0 3) (u32 : ¬ g 3 1) (u3 : ¬ g 0 2) (u21 : ¬ g 2 0) (u41 : ¬ g 4 0) (u51 : ¬ g 5 0) : False :=
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [3,6] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u51);
  let u111 : ¬ f 0 := fun v111 => (H.a [0] (by decide)) v101 v111;
  splitP (g 0 6) (fun v7 =>
  let u42 : ¬ g 4 1 := fun v42 => (H.a [4,1,2,3,0,6] (by decide)) v105 v42 v13 v24 v31 v7 v117;
  let u52 : ¬ g 5 1 := fun v52 => (H.a [4,5,1,2,3,0,6] (by decide)) v105 v46 v52 v13 v24 v31 v7 v117;
  let v102 : e 1 := bc (fun u102 => (H.d [1,2,3,0] [] 0 [0,6] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42 u52);
  let u5 : ¬ g 0 4 := fun v5 => (H.a [1,2,3,0,4,5,6] (by decide)) v102 v13 v24 v31 v5 v46 v57 v117;
  let u6 : ¬ g 0 5 := fun v6 => (H.a [1,2,3,0,5,6] (by decide)) v102 v13 v24 v31 v6 v57 v117;
  (H.d [1,2,3,0] [] 1 [1,6] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u5 u6) (fun u7 =>
  let v6 : g 0 5 := bc (fun u6 => (H.d [1,2,3,0] [] 1 [1,4] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u6 u7);
  let v5 : g 0 4 := bc (fun u5 => (H.d [1,2,3,0] [] 1 [1,5] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u5 u7);
  let u102 : ¬ e 1 := fun v102 => (H.a [1,2,3,0,4,5,6] (by decide)) v102 v13 v24 v31 v5 v46 v57 v117;
  let u42 : ¬ g 4 1 := fun v42 => (H.a [4,1,2,3,0,5,6] (by decide)) v105 v42 v13 v24 v31 v6 v57 v117;
  let u62 : ¬ g 6 1 := fun v62 => (H.c [4,5,6,1,2,3,0] (by decide)) v46 v57 v62 v13 v24 v31 v5;
  (H.d [1,2,3,0] [] 0 [0,5] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42 u62)

private theorem case34x6 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u32 : ¬ g 3 1) (u3 : ¬ g 0 2) (u21 : ¬ g 2 0) : False :=
  splitP (g 4 0) (fun v41 =>
  let u36 : ¬ g 3 5 := fun v36 => (H.a [4,0,1,2,3,5,6] (by decide)) v105 v41 v2 v13 v24 v36 v57 v117;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,0,1,2,3,6] (by decide)) v105 v41 v2 v13 v24 v37 v117;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [0,4] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u36 u37);
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [0] [4,0,1,2,3] (by decide)) v2 v13 v24 v105 v41 v2 v13 v24 v114 u32 u33 u34 u35 u36 u37);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  (H.d [0,1,2,3] [] 0 [3,4] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u51 u61) (fun u41 =>
  splitP (g 5 0) (fun v51 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,5,0,1,2,3,6] (by decide)) v105 v46 v51 v2 v13 v24 v37 v117;
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [0,5] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u37);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  (H.d [0,1,2,3] [] 0 [3,5] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u61) (fun u51 => case34x5 H v105 v46 v57 v117 v2 v13 v24 u1 u11 u12 u22 v31 u4 u32 u3 u21 u41 u51))

private theorem case34x7 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (v21 : g 2 0) (u3 : ¬ g 0 2) (v32 : g 3 1) (u44 : ¬ g 4 3) (u54 : ¬ g 5 3) : False :=
  let v104 : e 3 := bc (fun u104 => (H.d [3,0,1,2] [] 0 [2,6] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u54);
  let u5 : ¬ g 0 4 := fun v5 => (H.a [3,1,2,0,4,5,6] (by decide)) v104 v32 v13 v21 v5 v46 v57 v117;
  let u6 : ¬ g 0 5 := fun v6 => (H.a [3,1,2,0,5,6] (by decide)) v104 v32 v13 v21 v6 v57 v117;
  let v111 : f 0 := bc (fun u111 => (H.d [3,1,2,0] [] 1 [1,6] [] (by decide)) v32 v13 v21 u111 u1 u3 u4 u5 u6);
  let u52 : ¬ g 5 1 := fun v52 => (H.a [4,5,1,2,3,0] (by decide)) v105 v46 v52 v13 v24 v31 v111;
  let u62 : ¬ g 6 1 := fun v62 => (H.a [4,5,6,1,2,3,0] (by decide)) v105 v46 v57 v62 v13 v24 v31 v111;
  let u25 : ¬ g 2 4 := fun v25 => (H.a [3,0,1,2,4,5,6] (by decide)) v104 v31 v2 v13 v25 v46 v57 v117;
  let u26 : ¬ g 2 5 := fun v26 => (H.a [3,0,1,2,5,6] (by decide)) v104 v31 v2 v13 v26 v57 v117;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [4,5,6,3,1,2,0] (by decide)) v105 v46 v57 v64 v32 v13 v21 v111;
  let u7 : ¬ g 0 6 := fun v7 => (H.d [3,1,2,0] [] 0 [2] [3,1,2,0,6] (by decide)) v32 v13 v21 v104 v32 v13 v21 v7 v117 u4 u14 u34 u44 u54 u64;
  let u42 : ¬ g 4 1 := fun v42 => (H.d [1,2,3,0] [] 1 [1] [4,1,2,3,0] (by decide)) v13 v24 v31 v105 v42 v13 v24 v31 v111 u1 u3 u4 u5 u6 u7;
  let u27 : ¬ g 2 6 := fun v27 => (H.d [3,0,1,2] [] 0 [2] [3,0,1,2,6] (by decide)) v31 v2 v13 v104 v31 v2 v13 v27 v117 u4 u14 u34 u44 u54 u64;
  let v113 : f 2 := bc (fun u113 => (H.d [3,0,1,2] [] 1 [0,3] [] (by decide)) v31 v2 v13 u113 u22 u23 u25 u26 u27);
  let u103 : ¬ e 2 := fun v103 => (H.a [2] (by decide)) v103 v113;
  let v102 : e 1 := bc (fun u102 => (H.d [1,2,3,0] [] 0 [0,3] [] (by decide)) v13 v24 v31 u102 u12 u22 u42 u52 u62);
  let u112 : ¬ f 1 := fun v112 => (H.a [1] (by decide)) v102 v112;
  splitP (g 4 2) (fun v43 =>
  let u16 : ¬ g 1 5 := fun v16 => (H.a [4,2,3,0,1,5,6] (by decide)) v105 v43 v24 v31 v2 v16 v57 v117;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,2,3,0,1,6] (by decide)) v105 v43 v24 v31 v2 v17 v117;
  (H.d [2,3,0,1] [] 1 [2,4] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u16 u17) (fun u43 =>
  let v63 : g 6 2 := bc (fun u63 => (H.d [2,3,0,1] [] 0 [1,5] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u43 u63);
  let v53 : g 5 2 := bc (fun u53 => (H.d [2,3,0,1] [] 0 [1,6] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u43 u53);
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,5,2,3,0,1,6] (by decide)) v105 v46 v53 v24 v31 v2 v17 v117;
  let u15 : ¬ g 1 4 := fun v15 => (H.c [4,5,6,2,3,0,1] (by decide)) v46 v57 v63 v24 v31 v2 v15;
  (H.d [2,3,0,1] [] 1 [2,5] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u15 u17)

private theorem case34x8 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (v21 : g 2 0) (u3 : ¬ g 0 2) (v32 : g 3 1) : False :=
  splitP (g 4 3) (fun v44 =>
  let u6 : ¬ g 0 5 := fun v6 => (H.a [4,3,1,2,0,5,6] (by decide)) v105 v44 v32 v13 v21 v6 v57 v117;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [4,3,1,2,0,6] (by decide)) v105 v44 v32 v13 v21 v7 v117;
  let v111 : f 0 := bc (fun u111 => (H.d [3,1,2,0] [] 1 [1,4] [] (by decide)) v32 v13 v21 u111 u1 u3 u4 u6 u7);
  let v5 : g 0 4 := bc (fun u5 => (H.d [3,1,2,0] [] 1 [1] [4,3,1,2,0] (by decide)) v32 v13 v21 v105 v44 v32 v13 v21 v111 u1 u3 u4 u5 u6 u7);
  let u104 : ¬ e 3 := fun v104 => (H.a [3,1,2,0,4,5,6] (by decide)) v104 v32 v13 v21 v5 v46 v57 v117;
  let u54 : ¬ g 5 3 := fun v54 => (H.a [4,5,3,1,2,0] (by decide)) v105 v46 v54 v32 v13 v21 v111;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [4,5,6,3,1,2,0] (by decide)) v105 v46 v57 v64 v32 v13 v21 v111;
  (H.d [3,1,2,0] [] 0 [2,4] [] (by decide)) v32 v13 v21 u104 u4 u14 u34 u54 u64) (fun u44 =>
  splitP (g 5 3) (fun v54 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [4,5,3,1,2,0] (by decide)) v105 v46 v54 v32 v13 v21 v111;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [4,5,3,1,2,0,6] (by decide)) v105 v46 v54 v32 v13 v21 v7 v117;
  let v5 : g 0 4 := bc (fun u5 => (H.d [3,1,2,0] [] 1 [1,5] [] (by decide)) v32 v13 v21 u111 u1 u3 u4 u5 u7);
  let u104 : ¬ e 3 := fun v104 => (H.a [3,1,2,0,4,5,6] (by decide)) v104 v32 v13 v21 v5 v46 v57 v117;
  let u64 : ¬ g 6 3 := fun v64 => (H.c [4,5,6,3,1,2,0] (by decide)) v46 v57 v64 v32 v13 v21 v5;
  (H.d [3,1,2,0] [] 0 [2,5] [] (by decide)) v32 v13 v21 u104 u4 u14 u34 u44 u64) (fun u54 => case34x7 H v105 v46 v57 v117 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 u14 v21 u3 v32 u44 u54))

private theorem case34x9 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (v31 : g 3 0) (u14 : ¬ g 1 3) (u3 : ¬ g 0 2) (u32 : ¬ g 3 1) (u42 : ¬ g 4 1) (u52 : ¬ g 5 1) : False :=
  let v102 : e 1 := bc (fun u102 => (H.d [1,2,3,0] [] 0 [0,6] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42 u52);
  let u112 : ¬ f 1 := fun v112 => (H.a [1] (by decide)) v102 v112;
  splitP (g 1 6) (fun v17 =>
  let u43 : ¬ g 4 2 := fun v43 => (H.a [4,2,3,0,1,6] (by decide)) v105 v43 v24 v31 v2 v17 v117;
  let u53 : ¬ g 5 2 := fun v53 => (H.a [4,5,2,3,0,1,6] (by decide)) v105 v46 v53 v24 v31 v2 v17 v117;
  let v103 : e 2 := bc (fun u103 => (H.d [2,3,0,1] [] 0 [1,6] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u43 u53);
  let u15 : ¬ g 1 4 := fun v15 => (H.a [2,3,0,1,4,5,6] (by decide)) v103 v24 v31 v2 v15 v46 v57 v117;
  let u16 : ¬ g 1 5 := fun v16 => (H.a [2,3,0,1,5,6] (by decide)) v103 v24 v31 v2 v16 v57 v117;
  (H.d [2,3,0,1] [] 1 [2,6] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u15 u16) (fun u17 =>
  let v16 : g 1 5 := bc (fun u16 => (H.d [2,3,0,1] [] 1 [2,4] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u16 u17);
  let v15 : g 1 4 := bc (fun u15 => (H.d [2,3,0,1] [] 1 [2,5] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u15 u17);
  let u103 : ¬ e 2 := fun v103 => (H.a [2,3,0,1,4,5,6] (by decide)) v103 v24 v31 v2 v15 v46 v57 v117;
  let u43 : ¬ g 4 2 := fun v43 => (H.a [4,2,3,0,1,5,6] (by decide)) v105 v43 v24 v31 v2 v16 v57 v117;
  let u63 : ¬ g 6 2 := fun v63 => (H.c [4,5,6,2,3,0,1] (by decide)) v46 v57 v63 v24 v31 v2 v15;
  (H.d [2,3,0,1] [] 0 [1,5] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u43 u63)

private theorem case34x10 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u3 : ¬ g 0 2) (u32 : ¬ g 3 1) : False :=
  splitP (g 4 1) (fun v42 =>
  let u6 : ¬ g 0 5 := fun v6 => (H.a [4,1,2,3,0,5,6] (by decide)) v105 v42 v13 v24 v31 v6 v57 v117;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [4,1,2,3,0,6] (by decide)) v105 v42 v13 v24 v31 v7 v117;
  let v111 : f 0 := bc (fun u111 => (H.d [1,2,3,0] [] 1 [1,4] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u6 u7);
  let v5 : g 0 4 := bc (fun u5 => (H.d [1,2,3,0] [] 1 [1] [4,1,2,3,0] (by decide)) v13 v24 v31 v105 v42 v13 v24 v31 v111 u1 u3 u4 u5 u6 u7);
  let u102 : ¬ e 1 := fun v102 => (H.a [1,2,3,0,4,5,6] (by decide)) v102 v13 v24 v31 v5 v46 v57 v117;
  let u52 : ¬ g 5 1 := fun v52 => (H.a [4,5,1,2,3,0] (by decide)) v105 v46 v52 v13 v24 v31 v111;
  let u62 : ¬ g 6 1 := fun v62 => (H.a [4,5,6,1,2,3,0] (by decide)) v105 v46 v57 v62 v13 v24 v31 v111;
  (H.d [1,2,3,0] [] 0 [0,4] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u52 u62) (fun u42 =>
  splitP (g 5 1) (fun v52 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [4,5,1,2,3,0] (by decide)) v105 v46 v52 v13 v24 v31 v111;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [4,5,1,2,3,0,6] (by decide)) v105 v46 v52 v13 v24 v31 v7 v117;
  let v5 : g 0 4 := bc (fun u5 => (H.d [1,2,3,0] [] 1 [1,5] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u5 u7);
  let u102 : ¬ e 1 := fun v102 => (H.a [1,2,3,0,4,5,6] (by decide)) v102 v13 v24 v31 v5 v46 v57 v117;
  let u62 : ¬ g 6 1 := fun v62 => (H.c [4,5,6,1,2,3,0] (by decide)) v46 v57 v62 v13 v24 v31 v5;
  (H.d [1,2,3,0] [] 0 [0,5] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42 u62) (fun u52 => case34x9 H v105 v46 v57 v117 v2 v13 v24 u11 u12 u22 u23 u33 v31 u14 u3 u32 u42 u52))

private theorem case34x11 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u21 : ¬ g 2 0) (v32 : g 3 1) (v3 : g 0 2) (u41 : ¬ g 4 0) (u51 : ¬ g 5 0) : False :=
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [3,6] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u51);
  let u15 : ¬ g 1 4 := fun v15 => (H.a [0,2,3,1,4,5,6] (by decide)) v101 v3 v24 v32 v15 v46 v57 v117;
  let u16 : ¬ g 1 5 := fun v16 => (H.a [0,2,3,1,5,6] (by decide)) v101 v3 v24 v32 v16 v57 v117;
  let v112 : f 1 := bc (fun u112 => (H.d [0,2,3,1] [] 1 [2,6] [] (by decide)) v3 v24 v32 u112 u11 u12 u14 u15 u16);
  let u53 : ¬ g 5 2 := fun v53 => (H.a [4,5,2,3,0,1] (by decide)) v105 v46 v53 v24 v31 v2 v112;
  let u63 : ¬ g 6 2 := fun v63 => (H.a [4,5,6,2,3,0,1] (by decide)) v105 v46 v57 v63 v24 v31 v2 v112;
  let u35 : ¬ g 3 4 := fun v35 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u36 : ¬ g 3 5 := fun v36 => (H.a [0,1,2,3,5,6] (by decide)) v101 v2 v13 v24 v36 v57 v117;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,2,3,1] (by decide)) v105 v46 v57 v61 v3 v24 v32 v112;
  let u17 : ¬ g 1 6 := fun v17 => (H.d [0,2,3,1] [] 0 [3] [0,2,3,1,6] (by decide)) v3 v24 v32 v101 v3 v24 v32 v17 v117 u1 u11 u21 u41 u51 u61;
  let u43 : ¬ g 4 2 := fun v43 => (H.d [2,3,0,1] [] 1 [2] [4,2,3,0,1] (by decide)) v24 v31 v2 v105 v43 v24 v31 v2 v112 u11 u12 u14 u15 u16 u17;
  let u37 : ¬ g 3 6 := fun v37 => (H.d [0,1,2,3] [] 0 [3] [0,1,2,3,6] (by decide)) v2 v13 v24 v101 v2 v13 v24 v37 v117 u1 u11 u21 u41 u51 u61;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [0,1] [] (by decide)) v2 v13 v24 u114 u33 u34 u35 u36 u37);
  let v103 : e 2 := bc (fun u103 => (H.d [2,3,0,1] [] 0 [0,1] [] (by decide)) v24 v31 v2 u103 u23 u33 u43 u53 u63);
  let u113 : ¬ f 2 := fun v113 => (H.a [2] (by decide)) v103 v113;
  let u104 : ¬ e 3 := fun v104 => (H.a [3] (by decide)) v104 v114;
  splitP (g 4 3) (fun v44 =>
  let u26 : ¬ g 2 5 := fun v26 => (H.a [4,3,0,1,2,5,6] (by decide)) v105 v44 v31 v2 v13 v26 v57 v117;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [4,3,0,1,2,6] (by decide)) v105 v44 v31 v2 v13 v27 v117;
  (H.d [3,0,1,2] [] 1 [3,4] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u26 u27) (fun u44 =>
  let v64 : g 6 3 := bc (fun u64 => (H.d [3,0,1,2] [] 0 [2,5] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u64);
  let v54 : g 5 3 := bc (fun u54 => (H.d [3,0,1,2] [] 0 [2,6] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u54);
  let u27 : ¬ g 2 6 := fun v27 => (H.a [4,5,3,0,1,2,6] (by decide)) v105 v46 v54 v31 v2 v13 v27 v117;
  let u25 : ¬ g 2 4 := fun v25 => (H.c [4,5,6,3,0,1,2] (by decide)) v46 v57 v64 v31 v2 v13 v25;
  (H.d [3,0,1,2] [] 1 [3,5] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u25 u27)

private theorem case34x12 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u21 : ¬ g 2 0) (v32 : g 3 1) (v3 : g 0 2) : False :=
  splitP (g 4 0) (fun v41 =>
  let u16 : ¬ g 1 5 := fun v16 => (H.a [4,0,2,3,1,5,6] (by decide)) v105 v41 v3 v24 v32 v16 v57 v117;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,0,2,3,1,6] (by decide)) v105 v41 v3 v24 v32 v17 v117;
  let v112 : f 1 := bc (fun u112 => (H.d [0,2,3,1] [] 1 [2,4] [] (by decide)) v3 v24 v32 u112 u11 u12 u14 u16 u17);
  let v15 : g 1 4 := bc (fun u15 => (H.d [0,2,3,1] [] 1 [2] [4,0,2,3,1] (by decide)) v3 v24 v32 v105 v41 v3 v24 v32 v112 u11 u12 u14 u15 u16 u17);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,2,3,1,4,5,6] (by decide)) v101 v3 v24 v32 v15 v46 v57 v117;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,2,3,1] (by decide)) v105 v46 v51 v3 v24 v32 v112;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,2,3,1] (by decide)) v105 v46 v57 v61 v3 v24 v32 v112;
  (H.d [0,2,3,1] [] 0 [3,4] [] (by decide)) v3 v24 v32 u101 u1 u11 u21 u51 u61) (fun u41 =>
  splitP (g 5 0) (fun v51 =>
  let u112 : ¬ f 1 := fun v112 => (H.a [4,5,0,2,3,1] (by decide)) v105 v46 v51 v3 v24 v32 v112;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,5,0,2,3,1,6] (by decide)) v105 v46 v51 v3 v24 v32 v17 v117;
  let v15 : g 1 4 := bc (fun u15 => (H.d [0,2,3,1] [] 1 [2,5] [] (by decide)) v3 v24 v32 u112 u11 u12 u14 u15 u17);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,2,3,1,4,5,6] (by decide)) v101 v3 v24 v32 v15 v46 v57 v117;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [4,5,6,0,2,3,1] (by decide)) v46 v57 v61 v3 v24 v32 v15;
  (H.d [0,2,3,1] [] 0 [3,5] [] (by decide)) v3 v24 v32 u101 u1 u11 u21 u41 u61) (fun u51 => case34x11 H v105 v46 v57 v117 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 u14 u21 v32 v3 u41 u51))

private theorem case34x13 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u21 : ¬ g 2 0) (u3 : ¬ g 0 2) (u43 : ¬ g 4 2) (u53 : ¬ g 5 2) : False :=
  let v103 : e 2 := bc (fun u103 => (H.d [2,3,0,1] [] 0 [1,6] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u43 u53);
  let u113 : ¬ f 2 := fun v113 => (H.a [2] (by decide)) v103 v113;
  splitP (g 2 6) (fun v27 =>
  let u44 : ¬ g 4 3 := fun v44 => (H.a [4,3,0,1,2,6] (by decide)) v105 v44 v31 v2 v13 v27 v117;
  let u54 : ¬ g 5 3 := fun v54 => (H.a [4,5,3,0,1,2,6] (by decide)) v105 v46 v54 v31 v2 v13 v27 v117;
  let v104 : e 3 := bc (fun u104 => (H.d [3,0,1,2] [] 0 [2,6] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u54);
  let u25 : ¬ g 2 4 := fun v25 => (H.a [3,0,1,2,4,5,6] (by decide)) v104 v31 v2 v13 v25 v46 v57 v117;
  let u26 : ¬ g 2 5 := fun v26 => (H.a [3,0,1,2,5,6] (by decide)) v104 v31 v2 v13 v26 v57 v117;
  (H.d [3,0,1,2] [] 1 [3,6] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u25 u26) (fun u27 =>
  let v26 : g 2 5 := bc (fun u26 => (H.d [3,0,1,2] [] 1 [3,4] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u26 u27);
  let v25 : g 2 4 := bc (fun u25 => (H.d [3,0,1,2] [] 1 [3,5] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u25 u27);
  let u104 : ¬ e 3 := fun v104 => (H.a [3,0,1,2,4,5,6] (by decide)) v104 v31 v2 v13 v25 v46 v57 v117;
  let u44 : ¬ g 4 3 := fun v44 => (H.a [4,3,0,1,2,5,6] (by decide)) v105 v44 v31 v2 v13 v26 v57 v117;
  let u64 : ¬ g 6 3 := fun v64 => (H.c [4,5,6,3,0,1,2] (by decide)) v46 v57 v64 v31 v2 v13 v25;
  (H.d [3,0,1,2] [] 0 [2,5] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u64)

private theorem case34x14 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u21 : ¬ g 2 0) (u3 : ¬ g 0 2) : False :=
  splitP (g 4 2) (fun v43 =>
  let u16 : ¬ g 1 5 := fun v16 => (H.a [4,2,3,0,1,5,6] (by decide)) v105 v43 v24 v31 v2 v16 v57 v117;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,2,3,0,1,6] (by decide)) v105 v43 v24 v31 v2 v17 v117;
  let v112 : f 1 := bc (fun u112 => (H.d [2,3,0,1] [] 1 [2,4] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u16 u17);
  let v15 : g 1 4 := bc (fun u15 => (H.d [2,3,0,1] [] 1 [2] [4,2,3,0,1] (by decide)) v24 v31 v2 v105 v43 v24 v31 v2 v112 u11 u12 u14 u15 u16 u17);
  let u103 : ¬ e 2 := fun v103 => (H.a [2,3,0,1,4,5,6] (by decide)) v103 v24 v31 v2 v15 v46 v57 v117;
  let u53 : ¬ g 5 2 := fun v53 => (H.a [4,5,2,3,0,1] (by decide)) v105 v46 v53 v24 v31 v2 v112;
  let u63 : ¬ g 6 2 := fun v63 => (H.a [4,5,6,2,3,0,1] (by decide)) v105 v46 v57 v63 v24 v31 v2 v112;
  (H.d [2,3,0,1] [] 0 [1,4] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u53 u63) (fun u43 =>
  splitP (g 5 2) (fun v53 =>
  let u112 : ¬ f 1 := fun v112 => (H.a [4,5,2,3,0,1] (by decide)) v105 v46 v53 v24 v31 v2 v112;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,5,2,3,0,1,6] (by decide)) v105 v46 v53 v24 v31 v2 v17 v117;
  let v15 : g 1 4 := bc (fun u15 => (H.d [2,3,0,1] [] 1 [2,5] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u15 u17);
  let u103 : ¬ e 2 := fun v103 => (H.a [2,3,0,1,4,5,6] (by decide)) v103 v24 v31 v2 v15 v46 v57 v117;
  let u63 : ¬ g 6 2 := fun v63 => (H.c [4,5,6,2,3,0,1] (by decide)) v46 v57 v63 v24 v31 v2 v15;
  (H.d [2,3,0,1] [] 0 [1,5] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u43 u63) (fun u53 => case34x13 H v105 v46 v57 v117 v2 v13 v24 u22 u23 u33 u34 v31 u4 u14 u21 u3 u43 u53))

private theorem case34x15 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u21 : ¬ g 2 0) (u32 : ¬ g 3 1) (u41 : ¬ g 4 0) (u51 : ¬ g 5 0) : False :=
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [3,6] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u51);
  let u35 : ¬ g 3 4 := fun v35 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u36 : ¬ g 3 5 := fun v36 => (H.a [0,1,2,3,5,6] (by decide)) v101 v2 v13 v24 v36 v57 v117;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [0,6] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u36);
  let u104 : ¬ e 3 := fun v104 => (H.a [3] (by decide)) v104 v114;
  splitP (g 4 3) (fun v44 =>
  let u26 : ¬ g 2 5 := fun v26 => (H.a [4,3,0,1,2,5,6] (by decide)) v105 v44 v31 v2 v13 v26 v57 v117;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [4,3,0,1,2,6] (by decide)) v105 v44 v31 v2 v13 v27 v117;
  let v113 : f 2 := bc (fun u113 => (H.d [3,0,1,2] [] 1 [3,4] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u26 u27);
  let u54 : ¬ g 5 3 := fun v54 => (H.a [4,5,3,0,1,2] (by decide)) v105 v46 v54 v31 v2 v13 v113;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [4,5,6,3,0,1,2] (by decide)) v105 v46 v57 v64 v31 v2 v13 v113;
  (H.d [3,0,1,2] [] 0 [2,4] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u54 u64) (fun u44 =>
  let v64 : g 6 3 := bc (fun u64 => (H.d [3,0,1,2] [] 0 [2,5] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u64);
  let v54 : g 5 3 := bc (fun u54 => (H.d [3,0,1,2] [] 0 [2,6] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u54);
  let u113 : ¬ f 2 := fun v113 => (H.a [4,5,3,0,1,2] (by decide)) v105 v46 v54 v31 v2 v13 v113;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [4,5,3,0,1,2,6] (by decide)) v105 v46 v54 v31 v2 v13 v27 v117;
  let u25 : ¬ g 2 4 := fun v25 => (H.c [4,5,6,3,0,1,2] (by decide)) v46 v57 v64 v31 v2 v13 v25;
  (H.d [3,0,1,2] [] 1 [3,5] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u25 u27)

private theorem case34x16 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u21 : ¬ g 2 0) (u32 : ¬ g 3 1) : False :=
  splitP (g 4 0) (fun v41 =>
  let u36 : ¬ g 3 5 := fun v36 => (H.a [4,0,1,2,3,5,6] (by decide)) v105 v41 v2 v13 v24 v36 v57 v117;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,0,1,2,3,6] (by decide)) v105 v41 v2 v13 v24 v37 v117;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [0,4] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u36 u37);
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [0] [4,0,1,2,3] (by decide)) v2 v13 v24 v105 v41 v2 v13 v24 v114 u32 u33 u34 u35 u36 u37);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  (H.d [0,1,2,3] [] 0 [3,4] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u51 u61) (fun u41 =>
  splitP (g 5 0) (fun v51 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,5,0,1,2,3,6] (by decide)) v105 v46 v51 v2 v13 v24 v37 v117;
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [0,5] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u37);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  (H.d [0,1,2,3] [] 0 [3,5] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u61) (fun u51 => case34x15 H v105 v46 v57 v117 v2 v13 v24 u1 u11 u22 u23 u33 u34 v31 u4 u14 u21 u32 u41 u51))

private theorem case34x17 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) : False :=
  let u4 : ¬ g 0 3 := fun v4 => (H.o 0 3) v4 v31;
  splitP (g 1 3) (fun v14 =>
  let u32 : ¬ g 3 1 := fun v32 => (H.o 1 3) v14 v32;
  splitP (g 0 2) (fun v3 => case34x2 H v105 v46 v57 v117 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 v14 u32 v3) (fun u3 =>
  splitP (g 2 0) (fun v21 => case34x4 H v105 v46 v57 v117 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 v14 u32 u3 v21) (fun u21 => case34x6 H v105 v46 v57 v117 v2 v13 v24 u1 u11 u12 u22 u33 u34 v31 u4 u32 u3 u21))) (fun u14 =>
  splitP (g 2 0) (fun v21 =>
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  splitP (g 3 1) (fun v32 => case34x8 H v105 v46 v57 v117 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 u14 v21 u3 v32) (fun u32 => case34x10 H v105 v46 v57 v117 v2 v13 v24 u1 u11 u12 u22 u23 u33 v31 u4 u14 u3 u32)) (fun u21 =>
  splitP (g 3 1) (fun v32 =>
  splitP (g 0 2) (fun v3 => case34x12 H v105 v46 v57 v117 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 u14 u21 v32 v3) (fun u3 => case34x14 H v105 v46 v57 v117 v2 v13 v24 u11 u12 u22 u23 u33 u34 v31 u4 u14 u21 u3)) (fun u32 => case34x16 H v105 v46 v57 v117 v2 v13 v24 u1 u11 u22 u23 u33 u34 v31 u4 u14 u21 u32)))

private theorem case34x18 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u31 : ¬ g 3 0) (v21 : g 2 0) (u3 : ¬ g 0 2) (v32 : g 3 1) (u14 : ¬ g 1 3) (v4 : g 0 3) (u41 : ¬ g 4 0) (u51 : ¬ g 5 0) : False :=
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [2,6] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u41 u51);
  let u25 : ¬ g 2 4 := fun v25 => (H.a [0,3,1,2,4,5,6] (by decide)) v101 v4 v32 v13 v25 v46 v57 v117;
  let u26 : ¬ g 2 5 := fun v26 => (H.a [0,3,1,2,5,6] (by decide)) v101 v4 v32 v13 v26 v57 v117;
  let u35 : ¬ g 3 4 := fun v35 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u36 : ¬ g 3 5 := fun v36 => (H.a [0,1,2,3,5,6] (by decide)) v101 v2 v13 v24 v36 v57 v117;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [1,6] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u35 u36);
  let u52 : ¬ g 5 1 := fun v52 => (H.a [4,5,1,2,0,3] (by decide)) v105 v46 v52 v13 v21 v4 v114;
  let u62 : ¬ g 6 1 := fun v62 => (H.a [4,5,6,1,2,0,3] (by decide)) v105 v46 v57 v62 v13 v21 v4 v114;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  let u37 : ¬ g 3 6 := fun v37 => (H.d [0,1,2,3] [] 0 [2] [0,1,2,3,6] (by decide)) v2 v13 v24 v101 v2 v13 v24 v37 v117 u1 u11 u31 u41 u51 u61;
  let u27 : ¬ g 2 6 := fun v27 => (H.d [0,3,1,2] [] 0 [2] [0,3,1,2,6] (by decide)) v4 v32 v13 v101 v4 v32 v13 v27 v117 u1 u11 u31 u41 u51 u61;
  let v113 : f 2 := bc (fun u113 => (H.d [0,3,1,2] [] 1 [0,3] [] (by decide)) v4 v32 v13 u113 u22 u23 u25 u26 u27);
  let u42 : ¬ g 4 1 := fun v42 => (H.d [1,2,0,3] [] 1 [1] [4,1,2,0,3] (by decide)) v13 v21 v4 v105 v42 v13 v21 v4 v114 u31 u33 u34 u35 u36 u37;
  let u103 : ¬ e 2 := fun v103 => (H.a [2] (by decide)) v103 v113;
  let v102 : e 1 := bc (fun u102 => (H.d [1,2,0,3] [] 0 [0,3] [] (by decide)) v13 v21 v4 u102 u12 u22 u42 u52 u62);
  let u112 : ¬ f 1 := fun v112 => (H.a [1] (by decide)) v102 v112;
  splitP (g 4 2) (fun v43 =>
  let u16 : ¬ g 1 5 := fun v16 => (H.a [4,2,0,3,1,5,6] (by decide)) v105 v43 v21 v4 v32 v16 v57 v117;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,2,0,3,1,6] (by decide)) v105 v43 v21 v4 v32 v17 v117;
  (H.d [2,0,3,1] [] 1 [2,4] [] (by decide)) v21 v4 v32 u112 u11 u12 u14 u16 u17) (fun u43 =>
  let v63 : g 6 2 := bc (fun u63 => (H.d [2,0,3,1] [] 0 [1,5] [] (by decide)) v21 v4 v32 u103 u3 u23 u33 u43 u63);
  let v53 : g 5 2 := bc (fun u53 => (H.d [2,0,3,1] [] 0 [1,6] [] (by decide)) v21 v4 v32 u103 u3 u23 u33 u43 u53);
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,5,2,0,3,1,6] (by decide)) v105 v46 v53 v21 v4 v32 v17 v117;
  let u15 : ¬ g 1 4 := fun v15 => (H.c [4,5,6,2,0,3,1] (by decide)) v46 v57 v63 v21 v4 v32 v15;
  (H.d [2,0,3,1] [] 1 [2,5] [] (by decide)) v21 v4 v32 u112 u11 u12 u14 u15 u17)

private theorem case34x19 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u31 : ¬ g 3 0) (v21 : g 2 0) (u3 : ¬ g 0 2) (v32 : g 3 1) (u14 : ¬ g 1 3) (v4 : g 0 3) : False :=
  splitP (g 4 0) (fun v41 =>
  let u36 : ¬ g 3 5 := fun v36 => (H.a [4,0,1,2,3,5,6] (by decide)) v105 v41 v2 v13 v24 v36 v57 v117;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,0,1,2,3,6] (by decide)) v105 v41 v2 v13 v24 v37 v117;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [1,4] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u36 u37);
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [1] [4,0,1,2,3] (by decide)) v2 v13 v24 v105 v41 v2 v13 v24 v114 u31 u33 u34 u35 u36 u37);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  (H.d [0,1,2,3] [] 0 [2,4] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u51 u61) (fun u41 =>
  splitP (g 5 0) (fun v51 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,5,0,1,2,3,6] (by decide)) v105 v46 v51 v2 v13 v24 v37 v117;
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [1,5] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u35 u37);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  (H.d [0,1,2,3] [] 0 [2,5] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u41 u61) (fun u51 => case34x18 H v105 v46 v57 v117 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 u31 v21 u3 v32 u14 v4 u41 u51))

private theorem case34x20 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u31 : ¬ g 3 0) (v21 : g 2 0) (u3 : ¬ g 0 2) (v32 : g 3 1) (u14 : ¬ g 1 3) (u4 : ¬ g 0 3) (u41 : ¬ g 4 0) (u51 : ¬ g 5 0) : False :=
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [2,6] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u41 u51);
  let u111 : ¬ f 0 := fun v111 => (H.a [0] (by decide)) v101 v111;
  let u35 : ¬ g 3 4 := fun v35 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u36 : ¬ g 3 5 := fun v36 => (H.a [0,1,2,3,5,6] (by decide)) v101 v2 v13 v24 v36 v57 v117;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [1,6] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u35 u36);
  let u104 : ¬ e 3 := fun v104 => (H.a [3] (by decide)) v104 v114;
  splitP (g 4 3) (fun v44 =>
  let u6 : ¬ g 0 5 := fun v6 => (H.a [4,3,1,2,0,5,6] (by decide)) v105 v44 v32 v13 v21 v6 v57 v117;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [4,3,1,2,0,6] (by decide)) v105 v44 v32 v13 v21 v7 v117;
  (H.d [3,1,2,0] [] 1 [1,4] [] (by decide)) v32 v13 v21 u111 u1 u3 u4 u6 u7) (fun u44 =>
  let v64 : g 6 3 := bc (fun u64 => (H.d [3,1,2,0] [] 0 [2,5] [] (by decide)) v32 v13 v21 u104 u4 u14 u34 u44 u64);
  let v54 : g 5 3 := bc (fun u54 => (H.d [3,1,2,0] [] 0 [2,6] [] (by decide)) v32 v13 v21 u104 u4 u14 u34 u44 u54);
  let u7 : ¬ g 0 6 := fun v7 => (H.a [4,5,3,1,2,0,6] (by decide)) v105 v46 v54 v32 v13 v21 v7 v117;
  let u5 : ¬ g 0 4 := fun v5 => (H.c [4,5,6,3,1,2,0] (by decide)) v46 v57 v64 v32 v13 v21 v5;
  (H.d [3,1,2,0] [] 1 [1,5] [] (by decide)) v32 v13 v21 u111 u1 u3 u4 u5 u7)

private theorem case34x21 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u31 : ¬ g 3 0) (v21 : g 2 0) (u3 : ¬ g 0 2) (v32 : g 3 1) (u14 : ¬ g 1 3) (u4 : ¬ g 0 3) : False :=
  splitP (g 4 0) (fun v41 =>
  let u36 : ¬ g 3 5 := fun v36 => (H.a [4,0,1,2,3,5,6] (by decide)) v105 v41 v2 v13 v24 v36 v57 v117;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,0,1,2,3,6] (by decide)) v105 v41 v2 v13 v24 v37 v117;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [1,4] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u36 u37);
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [1] [4,0,1,2,3] (by decide)) v2 v13 v24 v105 v41 v2 v13 v24 v114 u31 u33 u34 u35 u36 u37);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  (H.d [0,1,2,3] [] 0 [2,4] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u51 u61) (fun u41 =>
  splitP (g 5 0) (fun v51 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,5,0,1,2,3,6] (by decide)) v105 v46 v51 v2 v13 v24 v37 v117;
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [1,5] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u35 u37);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  (H.d [0,1,2,3] [] 0 [2,5] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u41 u61) (fun u51 => case34x20 H v105 v46 v57 v117 v2 v13 v24 u1 u11 u33 u34 u31 v21 u3 v32 u14 u4 u41 u51))

private theorem case34x22 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u31 : ¬ g 3 0) (u32 : ¬ g 3 1) : False :=
  splitP (g 3 6) (fun v37 =>
  let u41 : ¬ g 4 0 := fun v41 => (H.a [4,0,1,2,3,6] (by decide)) v105 v41 v2 v13 v24 v37 v117;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3,6] (by decide)) v105 v46 v51 v2 v13 v24 v37 v117;
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [2,6] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u41 u51);
  let v61 : g 6 0 := bc (fun u61 => (H.d [0,1,2,3] [] 0 [2] [0,1,2,3,6] (by decide)) v2 v13 v24 v101 v2 v13 v24 v37 v117 u1 u11 u31 u41 u51 u61);
  let u35 : ¬ g 3 4 := fun v35 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u36 : ¬ g 3 5 := fun v36 => (H.a [0,1,2,3,5,6] (by decide)) v101 v2 v13 v24 v36 v57 v117;
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  (H.d [0,1,2,3] [] 1 [0,6] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u36) (fun u37 =>
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [4,5] [] (by decide)) v2 v13 v24 u114 u31 u32 u33 u34 u37);
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [2,4] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u51 u61);
  let u35 : ¬ g 3 4 := fun v35 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u36 : ¬ g 3 5 := fun v36 => (H.a [0,1,2,3,5,6] (by decide)) v101 v2 v13 v24 v36 v57 v117;
  (H.d [0,1,2,3] [] 1 [] [] (by decide)) v2 v13 v24 u31 u32 u33 u34 u35 u36 u37)

private theorem case34x23 (H : Rules 3 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u31 : ¬ g 3 0) (u21 : ¬ g 2 0) : False :=
  splitP (g 4 0) (fun v41 =>
  let u36 : ¬ g 3 5 := fun v36 => (H.a [4,0,1,2,3,5,6] (by decide)) v105 v41 v2 v13 v24 v36 v57 v117;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,0,1,2,3,6] (by decide)) v105 v41 v2 v13 v24 v37 v117;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [1,4] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u36 u37);
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [1] [4,0,1,2,3] (by decide)) v2 v13 v24 v105 v41 v2 v13 v24 v114 u31 u33 u34 u35 u36 u37);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  (H.d [0,1,2,3] [] 0 [2,4] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u51 u61) (fun u41 =>
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [5,6] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u31 u41);
  let u35 : ¬ g 3 4 := fun v35 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u36 : ¬ g 3 5 := fun v36 => (H.a [0,1,2,3,5,6] (by decide)) v101 v2 v13 v24 v36 v57 v117;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [1,6] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u35 u36);
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  (H.d [0,1,2,3] [] 0 [] [] (by decide)) v2 v13 v24 u1 u11 u21 u31 u41 u51 u61)

private theorem case34 (H : Rules 3 4 1 g e f) : Start 3 4 g e f :=
  fun v105 v46 v57 v117 v2 v13 v24 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  let u22 : ¬ g 2 1 := fun v22 => (H.o 1 2) v13 v22;
  let u23 : ¬ g 2 2 := fun v23 => (H.o 2 2) v23 v23;
  let u33 : ¬ g 3 2 := fun v33 => (H.o 2 3) v24 v33;
  let u34 : ¬ g 3 3 := fun v34 => (H.o 3 3) v34 v34;
  splitP (g 3 0) (fun v31 => case34x17 H v105 v46 v57 v117 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31) (fun u31 =>
  splitP (g 2 0) (fun v21 =>
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  splitP (g 3 1) (fun v32 =>
  let u14 : ¬ g 1 3 := fun v14 => (H.o 1 3) v14 v32;
  splitP (g 0 3) (fun v4 => case34x19 H v105 v46 v57 v117 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 u31 v21 u3 v32 u14 v4) (fun u4 => case34x21 H v105 v46 v57 v117 v2 v13 v24 u1 u11 u33 u34 u31 v21 u3 v32 u14 u4)) (fun u32 => case34x22 H v105 v46 v57 v117 v2 v13 v24 u1 u11 u33 u34 u31 u32)) (fun u21 => case34x23 H v105 v46 v57 v117 v2 v13 v24 u1 u11 u33 u34 u31 u21))

-- Ear of size 4, longest remaining path of size 4.
private theorem case44x1 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (v31 : g 3 0) (u4 : ¬ g 0 3) (u32 : ¬ g 3 1) (u3 : ¬ g 0 2) (u102 : ¬ e 1) (u111 : ¬ f 0) (u42 : ¬ g 4 1) : False :=
  splitP (g 7 1) (fun v72 =>
  let u5 : ¬ g 0 4 := fun v5 => (H.c [4,5,6,7,1,2,3,0] (by decide)) v46 v57 v68 v72 v13 v24 v31 v5;
  let u6 : ¬ g 0 5 := fun v6 => (H.c [5,6,7,1,2,3,0] (by decide)) v57 v68 v72 v13 v24 v31 v6;
  let v8 : g 0 7 := bc (fun u8 => (H.d [1,2,3,0] [] 1 [1,6] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u5 u6 u8);
  let v7 : g 0 6 := bc (fun u7 => (H.d [1,2,3,0] [] 1 [1,7] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u5 u6 u7);
  let u52 : ¬ g 5 1 := fun v52 => (H.a [4,5,1,2,3,0,6,7] (by decide)) v105 v46 v52 v13 v24 v31 v7 v68 v118;
  let u62 : ¬ g 6 1 := fun v62 => (H.a [4,5,6,1,2,3,0,7] (by decide)) v105 v46 v57 v62 v13 v24 v31 v8 v118;
  (H.d [1,2,3,0] [] 0 [0,7] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42 u52 u62) (fun u72 =>
  let v62 : g 6 1 := bc (fun u62 => (H.d [1,2,3,0] [] 0 [0,5] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42 u62 u72);
  let v52 : g 5 1 := bc (fun u52 => (H.d [1,2,3,0] [] 0 [0,6] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42 u52 u72);
  let u7 : ¬ g 0 6 := fun v7 => (H.a [4,5,1,2,3,0,6,7] (by decide)) v105 v46 v52 v13 v24 v31 v7 v68 v118;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [4,5,1,2,3,0,7] (by decide)) v105 v46 v52 v13 v24 v31 v8 v118;
  let u5 : ¬ g 0 4 := fun v5 => (H.c [4,5,6,1,2,3,0] (by decide)) v46 v57 v62 v13 v24 v31 v5;
  (H.d [1,2,3,0] [] 1 [1,5] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u5 u7 u8)

private theorem case44x2 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (v14 : g 1 3) (u32 : ¬ g 3 1) (v21 : g 2 0) (u3 : ¬ g 0 2) (u38 : ¬ g 3 7) (u35 : ¬ g 3 4) (u36 : ¬ g 3 5) : False :=
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [0,6] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u36 u38);
  let u53 : ¬ g 5 2 := fun v53 => (H.a [4,5,2,0,1,3] (by decide)) v105 v46 v53 v21 v2 v14 v114;
  let u63 : ¬ g 6 2 := fun v63 => (H.a [4,5,6,2,0,1,3] (by decide)) v105 v46 v57 v63 v21 v2 v14 v114;
  let u73 : ¬ g 7 2 := fun v73 => (H.a [4,5,6,7,2,0,1,3] (by decide)) v105 v46 v57 v68 v73 v21 v2 v14 v114;
  let v103 : e 2 := bc (fun u103 => (H.d [2,0,1,3] [] 0 [1,4] [] (by decide)) v21 v2 v14 u103 u3 u23 u33 u53 u63 u73);
  let u15 : ¬ g 1 4 := fun v15 => (H.a [2,3,0,1,4,5,6,7] (by decide)) v103 v24 v31 v2 v15 v46 v57 v68 v118;
  let u16 : ¬ g 1 5 := fun v16 => (H.a [2,3,0,1,5,6,7] (by decide)) v103 v24 v31 v2 v16 v57 v68 v118;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [2,3,0,1,6,7] (by decide)) v103 v24 v31 v2 v17 v68 v118;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  let u71 : ¬ g 7 0 := fun v71 => (H.a [4,5,6,7,0,1,2,3] (by decide)) v105 v46 v57 v68 v71 v2 v13 v24 v114;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [2,0,1,3,6,7] (by decide)) v103 v21 v2 v14 v37 v68 v118;
  let u43 : ¬ g 4 2 := fun v43 => (H.d [2,0,1,3] [] 1 [0] [4,2,0,1,3] (by decide)) v21 v2 v14 v105 v43 v21 v2 v14 v114 u32 u33 u34 u35 u36 u37 u38;
  let u18 : ¬ g 1 7 := fun v18 => (H.d [2,3,0,1] [] 0 [1] [2,3,0,1,7] (by decide)) v24 v31 v2 v103 v24 v31 v2 v18 v118 u3 u23 u33 u43 u53 u63 u73;
  let v112 : f 1 := bc (fun u112 => (H.d [2,3,0,1] [] 1 [2,3] [] (by decide)) v24 v31 v2 u112 u11 u12 u15 u16 u17 u18);
  let u102 : ¬ e 1 := fun v102 => (H.a [1] (by decide)) v102 v112;
  let u41 : ¬ g 4 0 := fun v41 => (H.d [0,1,2,3] [] 1 [0] [4,0,1,2,3] (by decide)) v2 v13 v24 v105 v41 v2 v13 v24 v114 u32 u33 u34 u35 u36 u37 u38;
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [2,3] [] (by decide)) v2 v13 v24 u101 u1 u11 u41 u51 u61 u71);
  let u111 : ¬ f 0 := fun v111 => (H.a [0] (by decide)) v101 v111;
  splitP (g 4 1) (fun v42 =>
  let u6 : ¬ g 0 5 := fun v6 => (H.a [4,1,2,3,0,5,6,7] (by decide)) v105 v42 v13 v24 v31 v6 v57 v68 v118;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [4,1,2,3,0,6,7] (by decide)) v105 v42 v13 v24 v31 v7 v68 v118;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [4,1,2,3,0,7] (by decide)) v105 v42 v13 v24 v31 v8 v118;
  (H.d [1,2,3,0] [] 1 [1,4] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u6 u7 u8) (fun u42 => case44x1 H v105 v46 v57 v68 v118 v13 v24 u1 u12 u22 v31 u4 u32 u3 u102 u111 u42)

private theorem case44x3 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (v14 : g 1 3) (u32 : ¬ g 3 1) (v21 : g 2 0) (u3 : ¬ g 0 2) (u38 : ¬ g 3 7) : False :=
  splitP (g 3 4) (fun v35 =>
  let u103 : ¬ e 2 := fun v103 => (H.a [2,0,1,3,4,5,6,7] (by decide)) v103 v21 v2 v14 v35 v46 v57 v68 v118;
  let u63 : ¬ g 6 2 := fun v63 => (H.c [4,5,6,2,0,1,3] (by decide)) v46 v57 v63 v21 v2 v14 v35;
  let u73 : ¬ g 7 2 := fun v73 => (H.c [4,5,6,7,2,0,1,3] (by decide)) v46 v57 v68 v73 v21 v2 v14 v35;
  let v53 : g 5 2 := bc (fun u53 => (H.d [2,0,1,3] [] 0 [1,4] [] (by decide)) v21 v2 v14 u103 u3 u23 u33 u53 u63 u73);
  let v43 : g 4 2 := bc (fun u43 => (H.d [2,0,1,3] [] 0 [1,5] [] (by decide)) v21 v2 v14 u103 u3 u23 u33 u43 u63 u73);
  let u36 : ¬ g 3 5 := fun v36 => (H.a [4,2,0,1,3,5,6,7] (by decide)) v105 v43 v21 v2 v14 v36 v57 v68 v118;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,2,0,1,3,6,7] (by decide)) v105 v43 v21 v2 v14 v37 v68 v118;
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,2,0,1,3] (by decide)) v105 v46 v53 v21 v2 v14 v114;
  (H.d [2,0,1,3] [] 1 [0,4] [] (by decide)) v21 v2 v14 u114 u32 u33 u34 u36 u37 u38) (fun u35 =>
  splitP (g 3 5) (fun v36 =>
  let u43 : ¬ g 4 2 := fun v43 => (H.a [4,2,0,1,3,5,6,7] (by decide)) v105 v43 v21 v2 v14 v36 v57 v68 v118;
  let u103 : ¬ e 2 := fun v103 => (H.a [2,0,1,3,5,6,7] (by decide)) v103 v21 v2 v14 v36 v57 v68 v118;
  let u73 : ¬ g 7 2 := fun v73 => (H.c [5,6,7,2,0,1,3] (by decide)) v57 v68 v73 v21 v2 v14 v36;
  let v53 : g 5 2 := bc (fun u53 => (H.d [2,0,1,3] [] 0 [1,6] [] (by decide)) v21 v2 v14 u103 u3 u23 u33 u43 u53 u73);
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,2,0,1,3] (by decide)) v105 v46 v53 v21 v2 v14 v114;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,5,2,0,1,3,6,7] (by decide)) v105 v46 v53 v21 v2 v14 v37 v68 v118;
  (H.d [2,0,1,3] [] 1 [0,5] [] (by decide)) v21 v2 v14 u114 u32 u33 u34 u35 u37 u38) (fun u36 => case44x2 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 v14 u32 v21 u3 u38 u35 u36))

private theorem case44x4 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (v14 : g 1 3) (u32 : ¬ g 3 1) (v21 : g 2 0) : False :=
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  splitP (g 3 7) (fun v38 =>
  let u43 : ¬ g 4 2 := fun v43 => (H.a [4,2,0,1,3,7] (by decide)) v105 v43 v21 v2 v14 v38 v118;
  let u53 : ¬ g 5 2 := fun v53 => (H.a [4,5,2,0,1,3,7] (by decide)) v105 v46 v53 v21 v2 v14 v38 v118;
  let u63 : ¬ g 6 2 := fun v63 => (H.a [4,5,6,2,0,1,3,7] (by decide)) v105 v46 v57 v63 v21 v2 v14 v38 v118;
  let v103 : e 2 := bc (fun u103 => (H.d [2,0,1,3] [] 0 [1,7] [] (by decide)) v21 v2 v14 u103 u3 u23 u33 u43 u53 u63);
  let v73 : g 7 2 := bc (fun u73 => (H.d [2,0,1,3] [] 0 [1] [2,0,1,3,7] (by decide)) v21 v2 v14 v103 v21 v2 v14 v38 v118 u3 u23 u33 u43 u53 u63 u73);
  let u35 : ¬ g 3 4 := fun v35 => (H.a [2,0,1,3,4,5,6,7] (by decide)) v103 v21 v2 v14 v35 v46 v57 v68 v118;
  let u36 : ¬ g 3 5 := fun v36 => (H.a [2,0,1,3,5,6,7] (by decide)) v103 v21 v2 v14 v36 v57 v68 v118;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [2,0,1,3,6,7] (by decide)) v103 v21 v2 v14 v37 v68 v118;
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,6,7,2,0,1,3] (by decide)) v105 v46 v57 v68 v73 v21 v2 v14 v114;
  (H.d [2,0,1,3] [] 1 [0,7] [] (by decide)) v21 v2 v14 u114 u32 u33 u34 u35 u36 u37) (fun u38 => case44x3 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 v14 u32 v21 u3 u38)

private theorem case44x5 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u32 : ¬ g 3 1) (u21 : ¬ g 2 0) (u101 : ¬ e 0) (u114 : ¬ f 3) (u41 : ¬ g 4 0) : False :=
  splitP (g 7 0) (fun v71 =>
  let u35 : ¬ g 3 4 := fun v35 => (H.c [4,5,6,7,0,1,2,3] (by decide)) v46 v57 v68 v71 v2 v13 v24 v35;
  let u36 : ¬ g 3 5 := fun v36 => (H.c [5,6,7,0,1,2,3] (by decide)) v57 v68 v71 v2 v13 v24 v36;
  let v38 : g 3 7 := bc (fun u38 => (H.d [0,1,2,3] [] 1 [0,6] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u36 u38);
  let v37 : g 3 6 := bc (fun u37 => (H.d [0,1,2,3] [] 1 [0,7] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u36 u37);
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3,6,7] (by decide)) v105 v46 v51 v2 v13 v24 v37 v68 v118;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3,7] (by decide)) v105 v46 v57 v61 v2 v13 v24 v38 v118;
  (H.d [0,1,2,3] [] 0 [3,7] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u51 u61) (fun u71 =>
  let v61 : g 6 0 := bc (fun u61 => (H.d [0,1,2,3] [] 0 [3,5] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u61 u71);
  let v51 : g 5 0 := bc (fun u51 => (H.d [0,1,2,3] [] 0 [3,6] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u51 u71);
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,5,0,1,2,3,6,7] (by decide)) v105 v46 v51 v2 v13 v24 v37 v68 v118;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,5,0,1,2,3,7] (by decide)) v105 v46 v51 v2 v13 v24 v38 v118;
  let u35 : ¬ g 3 4 := fun v35 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  (H.d [0,1,2,3] [] 1 [0,5] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u37 u38)

private theorem case44x6 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (v14 : g 1 3) (u32 : ¬ g 3 1) (u21 : ¬ g 2 0) (v3 : g 0 2) (u42 : ¬ g 4 1) (u52 : ¬ g 5 1) (u62 : ¬ g 6 1) : False :=
  let v102 : e 1 := bc (fun u102 => (H.d [1,2,3,0] [] 0 [0,7] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42 u52 u62);
  let u25 : ¬ g 2 4 := fun v25 => (H.a [1,3,0,2,4,5,6,7] (by decide)) v102 v14 v31 v3 v25 v46 v57 v68 v118;
  let u26 : ¬ g 2 5 := fun v26 => (H.a [1,3,0,2,5,6,7] (by decide)) v102 v14 v31 v3 v26 v57 v68 v118;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [1,3,0,2,6,7] (by decide)) v102 v14 v31 v3 v27 v68 v118;
  let v113 : f 2 := bc (fun u113 => (H.d [1,3,0,2] [] 1 [3,7] [] (by decide)) v14 v31 v3 u113 u21 u22 u23 u25 u26 u27);
  let u54 : ¬ g 5 3 := fun v54 => (H.a [4,5,3,0,1,2] (by decide)) v105 v46 v54 v31 v2 v13 v113;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [4,5,6,3,0,1,2] (by decide)) v105 v46 v57 v64 v31 v2 v13 v113;
  let u74 : ¬ g 7 3 := fun v74 => (H.a [4,5,6,7,3,0,1,2] (by decide)) v105 v46 v57 v68 v74 v31 v2 v13 v113;
  let u5 : ¬ g 0 4 := fun v5 => (H.a [1,2,3,0,4,5,6,7] (by decide)) v102 v13 v24 v31 v5 v46 v57 v68 v118;
  let u6 : ¬ g 0 5 := fun v6 => (H.a [1,2,3,0,5,6,7] (by decide)) v102 v13 v24 v31 v6 v57 v68 v118;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [1,2,3,0,6,7] (by decide)) v102 v13 v24 v31 v7 v68 v118;
  let u72 : ¬ g 7 1 := fun v72 => (H.a [4,5,6,7,1,3,0,2] (by decide)) v105 v46 v57 v68 v72 v14 v31 v3 v113;
  let u28 : ¬ g 2 7 := fun v28 => (H.d [1,3,0,2] [] 0 [0] [1,3,0,2,7] (by decide)) v14 v31 v3 v102 v14 v31 v3 v28 v118 u12 u22 u32 u42 u52 u62 u72;
  let u44 : ¬ g 4 3 := fun v44 => (H.d [3,0,1,2] [] 1 [3] [4,3,0,1,2] (by decide)) v31 v2 v13 v105 v44 v31 v2 v13 v113 u21 u22 u23 u25 u26 u27 u28;
  let u8 : ¬ g 0 7 := fun v8 => (H.d [1,2,3,0] [] 0 [0] [1,2,3,0,7] (by decide)) v13 v24 v31 v102 v13 v24 v31 v8 v118 u12 u22 u32 u42 u52 u62 u72;
  let v111 : f 0 := bc (fun u111 => (H.d [1,2,3,0] [] 1 [1,2] [] (by decide)) v13 v24 v31 u111 u1 u4 u5 u6 u7 u8);
  let v104 : e 3 := bc (fun u104 => (H.d [3,0,1,2] [] 0 [1,2] [] (by decide)) v31 v2 v13 u104 u4 u34 u44 u54 u64 u74);
  let u101 : ¬ e 0 := fun v101 => (H.a [0] (by decide)) v101 v111;
  let u114 : ¬ f 3 := fun v114 => (H.a [3] (by decide)) v104 v114;
  splitP (g 4 0) (fun v41 =>
  let u36 : ¬ g 3 5 := fun v36 => (H.a [4,0,1,2,3,5,6,7] (by decide)) v105 v41 v2 v13 v24 v36 v57 v68 v118;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,0,1,2,3,6,7] (by decide)) v105 v41 v2 v13 v24 v37 v68 v118;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,0,1,2,3,7] (by decide)) v105 v41 v2 v13 v24 v38 v118;
  (H.d [0,1,2,3] [] 1 [0,4] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u36 u37 u38) (fun u41 => case44x5 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u33 u34 u32 u21 u101 u114 u41)

private theorem case44x7 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (v14 : g 1 3) (u32 : ¬ g 3 1) (u21 : ¬ g 2 0) (v3 : g 0 2) (u42 : ¬ g 4 1) : False :=
  splitP (g 5 1) (fun v52 =>
  let u113 : ¬ f 2 := fun v113 => (H.a [4,5,1,3,0,2] (by decide)) v105 v46 v52 v14 v31 v3 v113;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [4,5,1,3,0,2,6,7] (by decide)) v105 v46 v52 v14 v31 v3 v27 v68 v118;
  let u28 : ¬ g 2 7 := fun v28 => (H.a [4,5,1,3,0,2,7] (by decide)) v105 v46 v52 v14 v31 v3 v28 v118;
  let v25 : g 2 4 := bc (fun u25 => (H.d [1,3,0,2] [] 1 [3,5] [] (by decide)) v14 v31 v3 u113 u21 u22 u23 u25 u27 u28);
  let u102 : ¬ e 1 := fun v102 => (H.a [1,3,0,2,4,5,6,7] (by decide)) v102 v14 v31 v3 v25 v46 v57 v68 v118;
  let u62 : ¬ g 6 1 := fun v62 => (H.c [4,5,6,1,3,0,2] (by decide)) v46 v57 v62 v14 v31 v3 v25;
  let u72 : ¬ g 7 1 := fun v72 => (H.c [4,5,6,7,1,3,0,2] (by decide)) v46 v57 v68 v72 v14 v31 v3 v25;
  (H.d [1,3,0,2] [] 0 [0,5] [] (by decide)) v14 v31 v3 u102 u12 u22 u32 u42 u62 u72) (fun u52 =>
  splitP (g 6 1) (fun v62 =>
  let u113 : ¬ f 2 := fun v113 => (H.a [4,5,6,1,3,0,2] (by decide)) v105 v46 v57 v62 v14 v31 v3 v113;
  let u25 : ¬ g 2 4 := fun v25 => (H.c [4,5,6,1,3,0,2] (by decide)) v46 v57 v62 v14 v31 v3 v25;
  let u28 : ¬ g 2 7 := fun v28 => (H.a [4,5,6,1,3,0,2,7] (by decide)) v105 v46 v57 v62 v14 v31 v3 v28 v118;
  let v26 : g 2 5 := bc (fun u26 => (H.d [1,3,0,2] [] 1 [3,6] [] (by decide)) v14 v31 v3 u113 u21 u22 u23 u25 u26 u28);
  let u102 : ¬ e 1 := fun v102 => (H.a [1,3,0,2,5,6,7] (by decide)) v102 v14 v31 v3 v26 v57 v68 v118;
  let u72 : ¬ g 7 1 := fun v72 => (H.c [5,6,7,1,3,0,2] (by decide)) v57 v68 v72 v14 v31 v3 v26;
  (H.d [1,3,0,2] [] 0 [0,6] [] (by decide)) v14 v31 v3 u102 u12 u22 u32 u42 u52 u72) (fun u62 => case44x6 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 v14 u32 u21 v3 u42 u52 u62))

private theorem case44x8 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (v14 : g 1 3) (u32 : ¬ g 3 1) (u21 : ¬ g 2 0) (v3 : g 0 2) : False :=
  splitP (g 4 1) (fun v42 =>
  let u26 : ¬ g 2 5 := fun v26 => (H.a [4,1,3,0,2,5,6,7] (by decide)) v105 v42 v14 v31 v3 v26 v57 v68 v118;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [4,1,3,0,2,6,7] (by decide)) v105 v42 v14 v31 v3 v27 v68 v118;
  let u28 : ¬ g 2 7 := fun v28 => (H.a [4,1,3,0,2,7] (by decide)) v105 v42 v14 v31 v3 v28 v118;
  let v113 : f 2 := bc (fun u113 => (H.d [1,3,0,2] [] 1 [3,4] [] (by decide)) v14 v31 v3 u113 u21 u22 u23 u26 u27 u28);
  let v25 : g 2 4 := bc (fun u25 => (H.d [1,3,0,2] [] 1 [3] [4,1,3,0,2] (by decide)) v14 v31 v3 v105 v42 v14 v31 v3 v113 u21 u22 u23 u25 u26 u27 u28);
  let u102 : ¬ e 1 := fun v102 => (H.a [1,3,0,2,4,5,6,7] (by decide)) v102 v14 v31 v3 v25 v46 v57 v68 v118;
  let u52 : ¬ g 5 1 := fun v52 => (H.a [4,5,1,3,0,2] (by decide)) v105 v46 v52 v14 v31 v3 v113;
  let u62 : ¬ g 6 1 := fun v62 => (H.a [4,5,6,1,3,0,2] (by decide)) v105 v46 v57 v62 v14 v31 v3 v113;
  let u72 : ¬ g 7 1 := fun v72 => (H.a [4,5,6,7,1,3,0,2] (by decide)) v105 v46 v57 v68 v72 v14 v31 v3 v113;
  (H.d [1,3,0,2] [] 0 [0,4] [] (by decide)) v14 v31 v3 u102 u12 u22 u32 u52 u62 u72) (fun u42 => case44x7 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 v14 u32 u21 v3 u42)

private theorem case44x9 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (v31 : g 3 0) (u4 : ¬ g 0 3) (u32 : ¬ g 3 1) (u3 : ¬ g 0 2) (u111 : ¬ f 0) (u42 : ¬ g 4 1) (u5 : ¬ g 0 4) : False :=
  splitP (g 0 7) (fun v8 =>
  let u52 : ¬ g 5 1 := fun v52 => (H.a [4,5,1,2,3,0,7] (by decide)) v105 v46 v52 v13 v24 v31 v8 v118;
  let u62 : ¬ g 6 1 := fun v62 => (H.a [4,5,6,1,2,3,0,7] (by decide)) v105 v46 v57 v62 v13 v24 v31 v8 v118;
  let v102 : e 1 := bc (fun u102 => (H.d [1,2,3,0] [] 0 [0,7] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42 u52 u62);
  let u6 : ¬ g 0 5 := fun v6 => (H.a [1,2,3,0,5,6,7] (by decide)) v102 v13 v24 v31 v6 v57 v68 v118;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [1,2,3,0,6,7] (by decide)) v102 v13 v24 v31 v7 v68 v118;
  (H.d [1,2,3,0] [] 1 [1,7] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u5 u6 u7) (fun u8 =>
  let v7 : g 0 6 := bc (fun u7 => (H.d [1,2,3,0] [] 1 [1,5] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u5 u7 u8);
  let v6 : g 0 5 := bc (fun u6 => (H.d [1,2,3,0] [] 1 [1,6] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u5 u6 u8);
  let u102 : ¬ e 1 := fun v102 => (H.a [1,2,3,0,5,6,7] (by decide)) v102 v13 v24 v31 v6 v57 v68 v118;
  let u52 : ¬ g 5 1 := fun v52 => (H.a [4,5,1,2,3,0,6,7] (by decide)) v105 v46 v52 v13 v24 v31 v7 v68 v118;
  let u72 : ¬ g 7 1 := fun v72 => (H.c [5,6,7,1,2,3,0] (by decide)) v57 v68 v72 v13 v24 v31 v6;
  (H.d [1,2,3,0] [] 0 [0,6] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42 u52 u72)

private theorem case44x10 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u32 : ¬ g 3 1) (u21 : ¬ g 2 0) (u3 : ¬ g 0 2) (u41 : ¬ g 4 0) (u51 : ¬ g 5 0) : False :=
  splitP (g 6 0) (fun v61 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  let u35 : ¬ g 3 4 := fun v35 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,5,6,0,1,2,3,7] (by decide)) v105 v46 v57 v61 v2 v13 v24 v38 v118;
  let v36 : g 3 5 := bc (fun u36 => (H.d [0,1,2,3] [] 1 [0,6] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u36 u38);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,5,6,7] (by decide)) v101 v2 v13 v24 v36 v57 v68 v118;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [5,6,7,0,1,2,3] (by decide)) v57 v68 v71 v2 v13 v24 v36;
  (H.d [0,1,2,3] [] 0 [3,6] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u51 u71) (fun u61 =>
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [3,7] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u51 u61);
  let u111 : ¬ f 0 := fun v111 => (H.a [0] (by decide)) v101 v111;
  splitP (g 4 1) (fun v42 =>
  let u6 : ¬ g 0 5 := fun v6 => (H.a [4,1,2,3,0,5,6,7] (by decide)) v105 v42 v13 v24 v31 v6 v57 v68 v118;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [4,1,2,3,0,6,7] (by decide)) v105 v42 v13 v24 v31 v7 v68 v118;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [4,1,2,3,0,7] (by decide)) v105 v42 v13 v24 v31 v8 v118;
  (H.d [1,2,3,0] [] 1 [1,4] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u6 u7 u8) (fun u42 =>
  splitP (g 0 4) (fun v5 =>
  let u102 : ¬ e 1 := fun v102 => (H.a [1,2,3,0,4,5,6,7] (by decide)) v102 v13 v24 v31 v5 v46 v57 v68 v118;
  let u62 : ¬ g 6 1 := fun v62 => (H.c [4,5,6,1,2,3,0] (by decide)) v46 v57 v62 v13 v24 v31 v5;
  let u72 : ¬ g 7 1 := fun v72 => (H.c [4,5,6,7,1,2,3,0] (by decide)) v46 v57 v68 v72 v13 v24 v31 v5;
  (H.d [1,2,3,0] [] 0 [0,5] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42 u62 u72) (fun u5 => case44x9 H v105 v46 v57 v68 v118 v13 v24 u1 u12 u22 v31 u4 u32 u3 u111 u42 u5)))

private theorem case44x11 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u32 : ¬ g 3 1) (u21 : ¬ g 2 0) (u3 : ¬ g 0 2) : False :=
  splitP (g 4 0) (fun v41 =>
  let u36 : ¬ g 3 5 := fun v36 => (H.a [4,0,1,2,3,5,6,7] (by decide)) v105 v41 v2 v13 v24 v36 v57 v68 v118;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,0,1,2,3,6,7] (by decide)) v105 v41 v2 v13 v24 v37 v68 v118;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,0,1,2,3,7] (by decide)) v105 v41 v2 v13 v24 v38 v118;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [0,4] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u36 u37 u38);
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [0] [4,0,1,2,3] (by decide)) v2 v13 v24 v105 v41 v2 v13 v24 v114 u32 u33 u34 u35 u36 u37 u38);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  let u71 : ¬ g 7 0 := fun v71 => (H.a [4,5,6,7,0,1,2,3] (by decide)) v105 v46 v57 v68 v71 v2 v13 v24 v114;
  (H.d [0,1,2,3] [] 0 [3,4] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u51 u61 u71) (fun u41 =>
  splitP (g 5 0) (fun v51 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,5,0,1,2,3,6,7] (by decide)) v105 v46 v51 v2 v13 v24 v37 v68 v118;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,5,0,1,2,3,7] (by decide)) v105 v46 v51 v2 v13 v24 v38 v118;
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [0,5] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u37 u38);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [4,5,6,7,0,1,2,3] (by decide)) v46 v57 v68 v71 v2 v13 v24 v35;
  (H.d [0,1,2,3] [] 0 [3,5] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u61 u71) (fun u51 => case44x10 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u33 u34 v31 u4 u32 u21 u3 u41 u51))

private theorem case44x12 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v24 : g 2 3) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (v31 : g 3 0) (u14 : ¬ g 1 3) (u3 : ¬ g 0 2) (u103 : ¬ e 2) (u112 : ¬ f 1) (u43 : ¬ g 4 2) : False :=
  splitP (g 7 2) (fun v73 =>
  let u15 : ¬ g 1 4 := fun v15 => (H.c [4,5,6,7,2,3,0,1] (by decide)) v46 v57 v68 v73 v24 v31 v2 v15;
  let u16 : ¬ g 1 5 := fun v16 => (H.c [5,6,7,2,3,0,1] (by decide)) v57 v68 v73 v24 v31 v2 v16;
  let v18 : g 1 7 := bc (fun u18 => (H.d [2,3,0,1] [] 1 [2,6] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u15 u16 u18);
  let v17 : g 1 6 := bc (fun u17 => (H.d [2,3,0,1] [] 1 [2,7] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u15 u16 u17);
  let u53 : ¬ g 5 2 := fun v53 => (H.a [4,5,2,3,0,1,6,7] (by decide)) v105 v46 v53 v24 v31 v2 v17 v68 v118;
  let u63 : ¬ g 6 2 := fun v63 => (H.a [4,5,6,2,3,0,1,7] (by decide)) v105 v46 v57 v63 v24 v31 v2 v18 v118;
  (H.d [2,3,0,1] [] 0 [1,7] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u43 u53 u63) (fun u73 =>
  let v63 : g 6 2 := bc (fun u63 => (H.d [2,3,0,1] [] 0 [1,5] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u43 u63 u73);
  let v53 : g 5 2 := bc (fun u53 => (H.d [2,3,0,1] [] 0 [1,6] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u43 u53 u73);
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,5,2,3,0,1,6,7] (by decide)) v105 v46 v53 v24 v31 v2 v17 v68 v118;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [4,5,2,3,0,1,7] (by decide)) v105 v46 v53 v24 v31 v2 v18 v118;
  let u15 : ¬ g 1 4 := fun v15 => (H.c [4,5,6,2,3,0,1] (by decide)) v46 v57 v63 v24 v31 v2 v15;
  (H.d [2,3,0,1] [] 1 [2,5] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u15 u17 u18)

private theorem case44x13 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (v32 : g 3 1) (v21 : g 2 0) (u3 : ¬ g 0 2) (u44 : ¬ g 4 3) (u54 : ¬ g 5 3) (u64 : ¬ g 6 3) : False :=
  let v104 : e 3 := bc (fun u104 => (H.d [3,0,1,2] [] 0 [2,7] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u54 u64);
  let u5 : ¬ g 0 4 := fun v5 => (H.a [3,1,2,0,4,5,6,7] (by decide)) v104 v32 v13 v21 v5 v46 v57 v68 v118;
  let u6 : ¬ g 0 5 := fun v6 => (H.a [3,1,2,0,5,6,7] (by decide)) v104 v32 v13 v21 v6 v57 v68 v118;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [3,1,2,0,6,7] (by decide)) v104 v32 v13 v21 v7 v68 v118;
  let v111 : f 0 := bc (fun u111 => (H.d [3,1,2,0] [] 1 [1,7] [] (by decide)) v32 v13 v21 u111 u1 u3 u4 u5 u6 u7);
  let u52 : ¬ g 5 1 := fun v52 => (H.a [4,5,1,2,3,0] (by decide)) v105 v46 v52 v13 v24 v31 v111;
  let u62 : ¬ g 6 1 := fun v62 => (H.a [4,5,6,1,2,3,0] (by decide)) v105 v46 v57 v62 v13 v24 v31 v111;
  let u72 : ¬ g 7 1 := fun v72 => (H.a [4,5,6,7,1,2,3,0] (by decide)) v105 v46 v57 v68 v72 v13 v24 v31 v111;
  let u25 : ¬ g 2 4 := fun v25 => (H.a [3,0,1,2,4,5,6,7] (by decide)) v104 v31 v2 v13 v25 v46 v57 v68 v118;
  let u26 : ¬ g 2 5 := fun v26 => (H.a [3,0,1,2,5,6,7] (by decide)) v104 v31 v2 v13 v26 v57 v68 v118;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [3,0,1,2,6,7] (by decide)) v104 v31 v2 v13 v27 v68 v118;
  let u74 : ¬ g 7 3 := fun v74 => (H.a [4,5,6,7,3,1,2,0] (by decide)) v105 v46 v57 v68 v74 v32 v13 v21 v111;
  let u8 : ¬ g 0 7 := fun v8 => (H.d [3,1,2,0] [] 0 [2] [3,1,2,0,7] (by decide)) v32 v13 v21 v104 v32 v13 v21 v8 v118 u4 u14 u34 u44 u54 u64 u74;
  let u42 : ¬ g 4 1 := fun v42 => (H.d [1,2,3,0] [] 1 [1] [4,1,2,3,0] (by decide)) v13 v24 v31 v105 v42 v13 v24 v31 v111 u1 u3 u4 u5 u6 u7 u8;
  let u28 : ¬ g 2 7 := fun v28 => (H.d [3,0,1,2] [] 0 [2] [3,0,1,2,7] (by decide)) v31 v2 v13 v104 v31 v2 v13 v28 v118 u4 u14 u34 u44 u54 u64 u74;
  let v113 : f 2 := bc (fun u113 => (H.d [3,0,1,2] [] 1 [0,3] [] (by decide)) v31 v2 v13 u113 u22 u23 u25 u26 u27 u28);
  let u103 : ¬ e 2 := fun v103 => (H.a [2] (by decide)) v103 v113;
  let v102 : e 1 := bc (fun u102 => (H.d [1,2,3,0] [] 0 [0,3] [] (by decide)) v13 v24 v31 u102 u12 u22 u42 u52 u62 u72);
  let u112 : ¬ f 1 := fun v112 => (H.a [1] (by decide)) v102 v112;
  splitP (g 4 2) (fun v43 =>
  let u16 : ¬ g 1 5 := fun v16 => (H.a [4,2,3,0,1,5,6,7] (by decide)) v105 v43 v24 v31 v2 v16 v57 v68 v118;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,2,3,0,1,6,7] (by decide)) v105 v43 v24 v31 v2 v17 v68 v118;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [4,2,3,0,1,7] (by decide)) v105 v43 v24 v31 v2 v18 v118;
  (H.d [2,3,0,1] [] 1 [2,4] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u16 u17 u18) (fun u43 => case44x12 H v105 v46 v57 v68 v118 v2 v24 u11 u12 u23 u33 v31 u14 u3 u103 u112 u43)

private theorem case44x14 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (v32 : g 3 1) (v21 : g 2 0) (u3 : ¬ g 0 2) (u44 : ¬ g 4 3) : False :=
  splitP (g 5 3) (fun v54 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [4,5,3,1,2,0] (by decide)) v105 v46 v54 v32 v13 v21 v111;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [4,5,3,1,2,0,6,7] (by decide)) v105 v46 v54 v32 v13 v21 v7 v68 v118;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [4,5,3,1,2,0,7] (by decide)) v105 v46 v54 v32 v13 v21 v8 v118;
  let v5 : g 0 4 := bc (fun u5 => (H.d [3,1,2,0] [] 1 [1,5] [] (by decide)) v32 v13 v21 u111 u1 u3 u4 u5 u7 u8);
  let u104 : ¬ e 3 := fun v104 => (H.a [3,1,2,0,4,5,6,7] (by decide)) v104 v32 v13 v21 v5 v46 v57 v68 v118;
  let u64 : ¬ g 6 3 := fun v64 => (H.c [4,5,6,3,1,2,0] (by decide)) v46 v57 v64 v32 v13 v21 v5;
  let u74 : ¬ g 7 3 := fun v74 => (H.c [4,5,6,7,3,1,2,0] (by decide)) v46 v57 v68 v74 v32 v13 v21 v5;
  (H.d [3,1,2,0] [] 0 [2,5] [] (by decide)) v32 v13 v21 u104 u4 u14 u34 u44 u64 u74) (fun u54 =>
  splitP (g 6 3) (fun v64 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [4,5,6,3,1,2,0] (by decide)) v105 v46 v57 v64 v32 v13 v21 v111;
  let u5 : ¬ g 0 4 := fun v5 => (H.c [4,5,6,3,1,2,0] (by decide)) v46 v57 v64 v32 v13 v21 v5;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [4,5,6,3,1,2,0,7] (by decide)) v105 v46 v57 v64 v32 v13 v21 v8 v118;
  let v6 : g 0 5 := bc (fun u6 => (H.d [3,1,2,0] [] 1 [1,6] [] (by decide)) v32 v13 v21 u111 u1 u3 u4 u5 u6 u8);
  let u104 : ¬ e 3 := fun v104 => (H.a [3,1,2,0,5,6,7] (by decide)) v104 v32 v13 v21 v6 v57 v68 v118;
  let u74 : ¬ g 7 3 := fun v74 => (H.c [5,6,7,3,1,2,0] (by decide)) v57 v68 v74 v32 v13 v21 v6;
  (H.d [3,1,2,0] [] 0 [2,6] [] (by decide)) v32 v13 v21 u104 u4 u14 u34 u44 u54 u74) (fun u64 => case44x13 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 u14 v32 v21 u3 u44 u54 u64))

private theorem case44x15 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (v32 : g 3 1) (v21 : g 2 0) : False :=
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  splitP (g 4 3) (fun v44 =>
  let u6 : ¬ g 0 5 := fun v6 => (H.a [4,3,1,2,0,5,6,7] (by decide)) v105 v44 v32 v13 v21 v6 v57 v68 v118;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [4,3,1,2,0,6,7] (by decide)) v105 v44 v32 v13 v21 v7 v68 v118;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [4,3,1,2,0,7] (by decide)) v105 v44 v32 v13 v21 v8 v118;
  let v111 : f 0 := bc (fun u111 => (H.d [3,1,2,0] [] 1 [1,4] [] (by decide)) v32 v13 v21 u111 u1 u3 u4 u6 u7 u8);
  let v5 : g 0 4 := bc (fun u5 => (H.d [3,1,2,0] [] 1 [1] [4,3,1,2,0] (by decide)) v32 v13 v21 v105 v44 v32 v13 v21 v111 u1 u3 u4 u5 u6 u7 u8);
  let u104 : ¬ e 3 := fun v104 => (H.a [3,1,2,0,4,5,6,7] (by decide)) v104 v32 v13 v21 v5 v46 v57 v68 v118;
  let u54 : ¬ g 5 3 := fun v54 => (H.a [4,5,3,1,2,0] (by decide)) v105 v46 v54 v32 v13 v21 v111;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [4,5,6,3,1,2,0] (by decide)) v105 v46 v57 v64 v32 v13 v21 v111;
  let u74 : ¬ g 7 3 := fun v74 => (H.a [4,5,6,7,3,1,2,0] (by decide)) v105 v46 v57 v68 v74 v32 v13 v21 v111;
  (H.d [3,1,2,0] [] 0 [2,4] [] (by decide)) v32 v13 v21 u104 u4 u14 u34 u54 u64 u74) (fun u44 => case44x14 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 u14 v32 v21 u3 u44)

private theorem case44x16 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u21 : ¬ g 2 0) (u113 : ¬ f 2) (u104 : ¬ e 3) (u44 : ¬ g 4 3) : False :=
  splitP (g 7 3) (fun v74 =>
  let u25 : ¬ g 2 4 := fun v25 => (H.c [4,5,6,7,3,0,1,2] (by decide)) v46 v57 v68 v74 v31 v2 v13 v25;
  let u26 : ¬ g 2 5 := fun v26 => (H.c [5,6,7,3,0,1,2] (by decide)) v57 v68 v74 v31 v2 v13 v26;
  let v28 : g 2 7 := bc (fun u28 => (H.d [3,0,1,2] [] 1 [3,6] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u25 u26 u28);
  let v27 : g 2 6 := bc (fun u27 => (H.d [3,0,1,2] [] 1 [3,7] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u25 u26 u27);
  let u54 : ¬ g 5 3 := fun v54 => (H.a [4,5,3,0,1,2,6,7] (by decide)) v105 v46 v54 v31 v2 v13 v27 v68 v118;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [4,5,6,3,0,1,2,7] (by decide)) v105 v46 v57 v64 v31 v2 v13 v28 v118;
  (H.d [3,0,1,2] [] 0 [2,7] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u54 u64) (fun u74 =>
  let v64 : g 6 3 := bc (fun u64 => (H.d [3,0,1,2] [] 0 [2,5] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u64 u74);
  let v54 : g 5 3 := bc (fun u54 => (H.d [3,0,1,2] [] 0 [2,6] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u54 u74);
  let u27 : ¬ g 2 6 := fun v27 => (H.a [4,5,3,0,1,2,6,7] (by decide)) v105 v46 v54 v31 v2 v13 v27 v68 v118;
  let u28 : ¬ g 2 7 := fun v28 => (H.a [4,5,3,0,1,2,7] (by decide)) v105 v46 v54 v31 v2 v13 v28 v118;
  let u25 : ¬ g 2 4 := fun v25 => (H.c [4,5,6,3,0,1,2] (by decide)) v46 v57 v64 v31 v2 v13 v25;
  (H.d [3,0,1,2] [] 1 [3,5] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u25 u27 u28)

private theorem case44x17 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (v32 : g 3 1) (u21 : ¬ g 2 0) (v3 : g 0 2) (u41 : ¬ g 4 0) (u51 : ¬ g 5 0) (u61 : ¬ g 6 0) : False :=
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [3,7] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u51 u61);
  let u15 : ¬ g 1 4 := fun v15 => (H.a [0,2,3,1,4,5,6,7] (by decide)) v101 v3 v24 v32 v15 v46 v57 v68 v118;
  let u16 : ¬ g 1 5 := fun v16 => (H.a [0,2,3,1,5,6,7] (by decide)) v101 v3 v24 v32 v16 v57 v68 v118;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [0,2,3,1,6,7] (by decide)) v101 v3 v24 v32 v17 v68 v118;
  let v112 : f 1 := bc (fun u112 => (H.d [0,2,3,1] [] 1 [2,7] [] (by decide)) v3 v24 v32 u112 u11 u12 u14 u15 u16 u17);
  let u53 : ¬ g 5 2 := fun v53 => (H.a [4,5,2,3,0,1] (by decide)) v105 v46 v53 v24 v31 v2 v112;
  let u63 : ¬ g 6 2 := fun v63 => (H.a [4,5,6,2,3,0,1] (by decide)) v105 v46 v57 v63 v24 v31 v2 v112;
  let u73 : ¬ g 7 2 := fun v73 => (H.a [4,5,6,7,2,3,0,1] (by decide)) v105 v46 v57 v68 v73 v24 v31 v2 v112;
  let u35 : ¬ g 3 4 := fun v35 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u36 : ¬ g 3 5 := fun v36 => (H.a [0,1,2,3,5,6,7] (by decide)) v101 v2 v13 v24 v36 v57 v68 v118;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [0,1,2,3,6,7] (by decide)) v101 v2 v13 v24 v37 v68 v118;
  let u71 : ¬ g 7 0 := fun v71 => (H.a [4,5,6,7,0,2,3,1] (by decide)) v105 v46 v57 v68 v71 v3 v24 v32 v112;
  let u18 : ¬ g 1 7 := fun v18 => (H.d [0,2,3,1] [] 0 [3] [0,2,3,1,7] (by decide)) v3 v24 v32 v101 v3 v24 v32 v18 v118 u1 u11 u21 u41 u51 u61 u71;
  let u43 : ¬ g 4 2 := fun v43 => (H.d [2,3,0,1] [] 1 [2] [4,2,3,0,1] (by decide)) v24 v31 v2 v105 v43 v24 v31 v2 v112 u11 u12 u14 u15 u16 u17 u18;
  let u38 : ¬ g 3 7 := fun v38 => (H.d [0,1,2,3] [] 0 [3] [0,1,2,3,7] (by decide)) v2 v13 v24 v101 v2 v13 v24 v38 v118 u1 u11 u21 u41 u51 u61 u71;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [0,1] [] (by decide)) v2 v13 v24 u114 u33 u34 u35 u36 u37 u38);
  let v103 : e 2 := bc (fun u103 => (H.d [2,3,0,1] [] 0 [0,1] [] (by decide)) v24 v31 v2 u103 u23 u33 u43 u53 u63 u73);
  let u113 : ¬ f 2 := fun v113 => (H.a [2] (by decide)) v103 v113;
  let u104 : ¬ e 3 := fun v104 => (H.a [3] (by decide)) v104 v114;
  splitP (g 4 3) (fun v44 =>
  let u26 : ¬ g 2 5 := fun v26 => (H.a [4,3,0,1,2,5,6,7] (by decide)) v105 v44 v31 v2 v13 v26 v57 v68 v118;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [4,3,0,1,2,6,7] (by decide)) v105 v44 v31 v2 v13 v27 v68 v118;
  let u28 : ¬ g 2 7 := fun v28 => (H.a [4,3,0,1,2,7] (by decide)) v105 v44 v31 v2 v13 v28 v118;
  (H.d [3,0,1,2] [] 1 [3,4] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u26 u27 u28) (fun u44 => case44x16 H v105 v46 v57 v68 v118 v2 v13 u22 u23 u34 v31 u4 u14 u21 u113 u104 u44)

private theorem case44x18 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (v32 : g 3 1) (u21 : ¬ g 2 0) (v3 : g 0 2) (u41 : ¬ g 4 0) : False :=
  splitP (g 5 0) (fun v51 =>
  let u112 : ¬ f 1 := fun v112 => (H.a [4,5,0,2,3,1] (by decide)) v105 v46 v51 v3 v24 v32 v112;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,5,0,2,3,1,6,7] (by decide)) v105 v46 v51 v3 v24 v32 v17 v68 v118;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [4,5,0,2,3,1,7] (by decide)) v105 v46 v51 v3 v24 v32 v18 v118;
  let v15 : g 1 4 := bc (fun u15 => (H.d [0,2,3,1] [] 1 [2,5] [] (by decide)) v3 v24 v32 u112 u11 u12 u14 u15 u17 u18);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,2,3,1,4,5,6,7] (by decide)) v101 v3 v24 v32 v15 v46 v57 v68 v118;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [4,5,6,0,2,3,1] (by decide)) v46 v57 v61 v3 v24 v32 v15;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [4,5,6,7,0,2,3,1] (by decide)) v46 v57 v68 v71 v3 v24 v32 v15;
  (H.d [0,2,3,1] [] 0 [3,5] [] (by decide)) v3 v24 v32 u101 u1 u11 u21 u41 u61 u71) (fun u51 =>
  splitP (g 6 0) (fun v61 =>
  let u112 : ¬ f 1 := fun v112 => (H.a [4,5,6,0,2,3,1] (by decide)) v105 v46 v57 v61 v3 v24 v32 v112;
  let u15 : ¬ g 1 4 := fun v15 => (H.c [4,5,6,0,2,3,1] (by decide)) v46 v57 v61 v3 v24 v32 v15;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [4,5,6,0,2,3,1,7] (by decide)) v105 v46 v57 v61 v3 v24 v32 v18 v118;
  let v16 : g 1 5 := bc (fun u16 => (H.d [0,2,3,1] [] 1 [2,6] [] (by decide)) v3 v24 v32 u112 u11 u12 u14 u15 u16 u18);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,2,3,1,5,6,7] (by decide)) v101 v3 v24 v32 v16 v57 v68 v118;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [5,6,7,0,2,3,1] (by decide)) v57 v68 v71 v3 v24 v32 v16;
  (H.d [0,2,3,1] [] 0 [3,6] [] (by decide)) v3 v24 v32 u101 u1 u11 u21 u41 u51 u71) (fun u61 => case44x17 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 u14 v32 u21 v3 u41 u51 u61))

private theorem case44x19 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (v32 : g 3 1) (u21 : ¬ g 2 0) (v3 : g 0 2) : False :=
  splitP (g 4 0) (fun v41 =>
  let u16 : ¬ g 1 5 := fun v16 => (H.a [4,0,2,3,1,5,6,7] (by decide)) v105 v41 v3 v24 v32 v16 v57 v68 v118;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,0,2,3,1,6,7] (by decide)) v105 v41 v3 v24 v32 v17 v68 v118;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [4,0,2,3,1,7] (by decide)) v105 v41 v3 v24 v32 v18 v118;
  let v112 : f 1 := bc (fun u112 => (H.d [0,2,3,1] [] 1 [2,4] [] (by decide)) v3 v24 v32 u112 u11 u12 u14 u16 u17 u18);
  let v15 : g 1 4 := bc (fun u15 => (H.d [0,2,3,1] [] 1 [2] [4,0,2,3,1] (by decide)) v3 v24 v32 v105 v41 v3 v24 v32 v112 u11 u12 u14 u15 u16 u17 u18);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,2,3,1,4,5,6,7] (by decide)) v101 v3 v24 v32 v15 v46 v57 v68 v118;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,2,3,1] (by decide)) v105 v46 v51 v3 v24 v32 v112;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,2,3,1] (by decide)) v105 v46 v57 v61 v3 v24 v32 v112;
  let u71 : ¬ g 7 0 := fun v71 => (H.a [4,5,6,7,0,2,3,1] (by decide)) v105 v46 v57 v68 v71 v3 v24 v32 v112;
  (H.d [0,2,3,1] [] 0 [3,4] [] (by decide)) v3 v24 v32 u101 u1 u11 u21 u51 u61 u71) (fun u41 => case44x18 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 u14 v32 u21 v3 u41)

private theorem case44x20 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u21 : ¬ g 2 0) (u113 : ¬ f 2) (u44 : ¬ g 4 3) (u25 : ¬ g 2 4) : False :=
  splitP (g 2 7) (fun v28 =>
  let u54 : ¬ g 5 3 := fun v54 => (H.a [4,5,3,0,1,2,7] (by decide)) v105 v46 v54 v31 v2 v13 v28 v118;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [4,5,6,3,0,1,2,7] (by decide)) v105 v46 v57 v64 v31 v2 v13 v28 v118;
  let v104 : e 3 := bc (fun u104 => (H.d [3,0,1,2] [] 0 [2,7] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u54 u64);
  let u26 : ¬ g 2 5 := fun v26 => (H.a [3,0,1,2,5,6,7] (by decide)) v104 v31 v2 v13 v26 v57 v68 v118;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [3,0,1,2,6,7] (by decide)) v104 v31 v2 v13 v27 v68 v118;
  (H.d [3,0,1,2] [] 1 [3,7] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u25 u26 u27) (fun u28 =>
  let v27 : g 2 6 := bc (fun u27 => (H.d [3,0,1,2] [] 1 [3,5] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u25 u27 u28);
  let v26 : g 2 5 := bc (fun u26 => (H.d [3,0,1,2] [] 1 [3,6] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u25 u26 u28);
  let u104 : ¬ e 3 := fun v104 => (H.a [3,0,1,2,5,6,7] (by decide)) v104 v31 v2 v13 v26 v57 v68 v118;
  let u54 : ¬ g 5 3 := fun v54 => (H.a [4,5,3,0,1,2,6,7] (by decide)) v105 v46 v54 v31 v2 v13 v27 v68 v118;
  let u74 : ¬ g 7 3 := fun v74 => (H.c [5,6,7,3,0,1,2] (by decide)) v57 v68 v74 v31 v2 v13 v26;
  (H.d [3,0,1,2] [] 0 [2,6] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u54 u74)

private theorem case44x21 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u21 : ¬ g 2 0) (u113 : ¬ f 2) (u104 : ¬ e 3) (u44 : ¬ g 4 3) : False :=
  splitP (g 7 3) (fun v74 =>
  let u25 : ¬ g 2 4 := fun v25 => (H.c [4,5,6,7,3,0,1,2] (by decide)) v46 v57 v68 v74 v31 v2 v13 v25;
  let u26 : ¬ g 2 5 := fun v26 => (H.c [5,6,7,3,0,1,2] (by decide)) v57 v68 v74 v31 v2 v13 v26;
  let v28 : g 2 7 := bc (fun u28 => (H.d [3,0,1,2] [] 1 [3,6] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u25 u26 u28);
  let v27 : g 2 6 := bc (fun u27 => (H.d [3,0,1,2] [] 1 [3,7] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u25 u26 u27);
  let u54 : ¬ g 5 3 := fun v54 => (H.a [4,5,3,0,1,2,6,7] (by decide)) v105 v46 v54 v31 v2 v13 v27 v68 v118;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [4,5,6,3,0,1,2,7] (by decide)) v105 v46 v57 v64 v31 v2 v13 v28 v118;
  (H.d [3,0,1,2] [] 0 [2,7] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u54 u64) (fun u74 =>
  let v64 : g 6 3 := bc (fun u64 => (H.d [3,0,1,2] [] 0 [2,5] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u64 u74);
  let v54 : g 5 3 := bc (fun u54 => (H.d [3,0,1,2] [] 0 [2,6] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u54 u74);
  let u27 : ¬ g 2 6 := fun v27 => (H.a [4,5,3,0,1,2,6,7] (by decide)) v105 v46 v54 v31 v2 v13 v27 v68 v118;
  let u28 : ¬ g 2 7 := fun v28 => (H.a [4,5,3,0,1,2,7] (by decide)) v105 v46 v54 v31 v2 v13 v28 v118;
  let u25 : ¬ g 2 4 := fun v25 => (H.c [4,5,6,3,0,1,2] (by decide)) v46 v57 v64 v31 v2 v13 v25;
  (H.d [3,0,1,2] [] 1 [3,5] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u25 u27 u28)

private theorem case44x22 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u21 : ¬ g 2 0) (u113 : ¬ f 2) (v41 : g 4 0) : False :=
  let u36 : ¬ g 3 5 := fun v36 => (H.a [4,0,1,2,3,5,6,7] (by decide)) v105 v41 v2 v13 v24 v36 v57 v68 v118;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,0,1,2,3,6,7] (by decide)) v105 v41 v2 v13 v24 v37 v68 v118;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,0,1,2,3,7] (by decide)) v105 v41 v2 v13 v24 v38 v118;
  splitP (g 3 4) (fun v35 =>
  let u44 : ¬ g 4 3 := fun v44 => (H.o 3 4) v35 v44;
  splitP (g 2 4) (fun v25 =>
  let u104 : ¬ e 3 := fun v104 => (H.a [3,0,1,2,4,5,6,7] (by decide)) v104 v31 v2 v13 v25 v46 v57 v68 v118;
  let u64 : ¬ g 6 3 := fun v64 => (H.c [4,5,6,3,0,1,2] (by decide)) v46 v57 v64 v31 v2 v13 v25;
  let u74 : ¬ g 7 3 := fun v74 => (H.c [4,5,6,7,3,0,1,2] (by decide)) v46 v57 v68 v74 v31 v2 v13 v25;
  (H.d [3,0,1,2] [] 0 [2,5] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u64 u74) (fun u25 => case44x20 H v105 v46 v57 v68 v118 v2 v13 u22 u23 u34 v31 u4 u14 u21 u113 u44 u25)) (fun u35 =>
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [0,1] [] (by decide)) v2 v13 v24 u114 u33 u34 u35 u36 u37 u38);
  let u104 : ¬ e 3 := fun v104 => (H.a [3] (by decide)) v104 v114;
  splitP (g 4 3) (fun v44 =>
  let u26 : ¬ g 2 5 := fun v26 => (H.a [4,3,0,1,2,5,6,7] (by decide)) v105 v44 v31 v2 v13 v26 v57 v68 v118;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [4,3,0,1,2,6,7] (by decide)) v105 v44 v31 v2 v13 v27 v68 v118;
  let u28 : ¬ g 2 7 := fun v28 => (H.a [4,3,0,1,2,7] (by decide)) v105 v44 v31 v2 v13 v28 v118;
  (H.d [3,0,1,2] [] 1 [3,4] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u26 u27 u28) (fun u44 => case44x21 H v105 v46 v57 v68 v118 v2 v13 u22 u23 u34 v31 u4 u14 u21 u113 u104 u44))

private theorem case44x23 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u21 : ¬ g 2 0) (u113 : ¬ f 2) (u114 : ¬ f 3) (u37 : ¬ g 3 6) (u38 : ¬ g 3 7) (u35 : ¬ g 3 4) : False :=
  let v36 : g 3 5 := bc (fun u36 => (H.d [0,1,2,3] [] 1 [0,1] [] (by decide)) v2 v13 v24 u114 u33 u34 u35 u36 u37 u38);
  let u54 : ¬ g 5 3 := fun v54 => (H.o 3 5) v36 v54;
  splitP (g 2 4) (fun v25 =>
  let u104 : ¬ e 3 := fun v104 => (H.a [3,0,1,2,4,5,6,7] (by decide)) v104 v31 v2 v13 v25 v46 v57 v68 v118;
  let u64 : ¬ g 6 3 := fun v64 => (H.c [4,5,6,3,0,1,2] (by decide)) v46 v57 v64 v31 v2 v13 v25;
  let u74 : ¬ g 7 3 := fun v74 => (H.c [4,5,6,7,3,0,1,2] (by decide)) v46 v57 v68 v74 v31 v2 v13 v25;
  (H.d [3,0,1,2] [] 0 [2,4] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u54 u64 u74) (fun u25 =>
  splitP (g 2 5) (fun v26 =>
  let u44 : ¬ g 4 3 := fun v44 => (H.a [4,3,0,1,2,5,6,7] (by decide)) v105 v44 v31 v2 v13 v26 v57 v68 v118;
  let u104 : ¬ e 3 := fun v104 => (H.a [3,0,1,2,5,6,7] (by decide)) v104 v31 v2 v13 v26 v57 v68 v118;
  let u74 : ¬ g 7 3 := fun v74 => (H.c [5,6,7,3,0,1,2] (by decide)) v57 v68 v74 v31 v2 v13 v26;
  (H.d [3,0,1,2] [] 0 [2,6] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u54 u74) (fun u26 =>
  let v28 : g 2 7 := bc (fun u28 => (H.d [3,0,1,2] [] 1 [3,6] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u25 u26 u28);
  let v27 : g 2 6 := bc (fun u27 => (H.d [3,0,1,2] [] 1 [3,7] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u25 u26 u27);
  let u44 : ¬ g 4 3 := fun v44 => (H.a [4,3,0,1,2,6,7] (by decide)) v105 v44 v31 v2 v13 v27 v68 v118;
  let u104 : ¬ e 3 := fun v104 => (H.a [3,0,1,2,6,7] (by decide)) v104 v31 v2 v13 v27 v68 v118;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [4,5,6,3,0,1,2,7] (by decide)) v105 v46 v57 v64 v31 v2 v13 v28 v118;
  (H.d [3,0,1,2] [] 0 [2,7] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u54 u64))

private theorem case44x24 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u21 : ¬ g 2 0) (u113 : ¬ f 2) (u114 : ¬ f 3) (u35 : ¬ g 3 4) (u38 : ¬ g 3 7) (u36 : ¬ g 3 5) : False :=
  let v37 : g 3 6 := bc (fun u37 => (H.d [0,1,2,3] [] 1 [0,1] [] (by decide)) v2 v13 v24 u114 u33 u34 u35 u36 u37 u38);
  let u64 : ¬ g 6 3 := fun v64 => (H.o 3 6) v37 v64;
  splitP (g 2 5) (fun v26 =>
  let u44 : ¬ g 4 3 := fun v44 => (H.a [4,3,0,1,2,5,6,7] (by decide)) v105 v44 v31 v2 v13 v26 v57 v68 v118;
  let u104 : ¬ e 3 := fun v104 => (H.a [3,0,1,2,5,6,7] (by decide)) v104 v31 v2 v13 v26 v57 v68 v118;
  let u74 : ¬ g 7 3 := fun v74 => (H.c [5,6,7,3,0,1,2] (by decide)) v57 v68 v74 v31 v2 v13 v26;
  (H.d [3,0,1,2] [] 0 [2,5] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u64 u74) (fun u26 =>
  splitP (g 2 6) (fun v27 =>
  let u44 : ¬ g 4 3 := fun v44 => (H.a [4,3,0,1,2,6,7] (by decide)) v105 v44 v31 v2 v13 v27 v68 v118;
  let u54 : ¬ g 5 3 := fun v54 => (H.a [4,5,3,0,1,2,6,7] (by decide)) v105 v46 v54 v31 v2 v13 v27 v68 v118;
  let u104 : ¬ e 3 := fun v104 => (H.a [3,0,1,2,6,7] (by decide)) v104 v31 v2 v13 v27 v68 v118;
  (H.d [3,0,1,2] [] 0 [2,7] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u54 u64) (fun u27 =>
  let v28 : g 2 7 := bc (fun u28 => (H.d [3,0,1,2] [] 1 [3,4] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u26 u27 u28);
  let v25 : g 2 4 := bc (fun u25 => (H.d [3,0,1,2] [] 1 [3,7] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u25 u26 u27);
  let u104 : ¬ e 3 := fun v104 => (H.a [3,0,1,2,4,5,6,7] (by decide)) v104 v31 v2 v13 v25 v46 v57 v68 v118;
  let u44 : ¬ g 4 3 := fun v44 => (H.a [4,3,0,1,2,7] (by decide)) v105 v44 v31 v2 v13 v28 v118;
  let u54 : ¬ g 5 3 := fun v54 => (H.a [4,5,3,0,1,2,7] (by decide)) v105 v46 v54 v31 v2 v13 v28 v118;
  let u74 : ¬ g 7 3 := fun v74 => (H.c [4,5,6,7,3,0,1,2] (by decide)) v46 v57 v68 v74 v31 v2 v13 v25;
  (H.d [3,0,1,2] [] 0 [1,2] [] (by decide)) v31 v2 v13 u104 u4 u34 u44 u54 u64 u74))

private theorem case44x25 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u21 : ¬ g 2 0) (u113 : ¬ f 2) (u28 : ¬ g 2 7) : False :=
  splitP (g 2 4) (fun v25 =>
  let u104 : ¬ e 3 := fun v104 => (H.a [3,0,1,2,4,5,6,7] (by decide)) v104 v31 v2 v13 v25 v46 v57 v68 v118;
  let u64 : ¬ g 6 3 := fun v64 => (H.c [4,5,6,3,0,1,2] (by decide)) v46 v57 v64 v31 v2 v13 v25;
  let u74 : ¬ g 7 3 := fun v74 => (H.c [4,5,6,7,3,0,1,2] (by decide)) v46 v57 v68 v74 v31 v2 v13 v25;
  let v44 : g 4 3 := bc (fun u44 => (H.d [3,0,1,2] [] 0 [2,5] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u64 u74);
  let u26 : ¬ g 2 5 := fun v26 => (H.a [4,3,0,1,2,5,6,7] (by decide)) v105 v44 v31 v2 v13 v26 v57 v68 v118;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [4,3,0,1,2,6,7] (by decide)) v105 v44 v31 v2 v13 v27 v68 v118;
  (H.d [3,0,1,2] [] 1 [3,4] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u26 u27 u28) (fun u25 =>
  let v27 : g 2 6 := bc (fun u27 => (H.d [3,0,1,2] [] 1 [3,5] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u25 u27 u28);
  let v26 : g 2 5 := bc (fun u26 => (H.d [3,0,1,2] [] 1 [3,6] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u25 u26 u28);
  let u44 : ¬ g 4 3 := fun v44 => (H.a [4,3,0,1,2,5,6,7] (by decide)) v105 v44 v31 v2 v13 v26 v57 v68 v118;
  let u104 : ¬ e 3 := fun v104 => (H.a [3,0,1,2,5,6,7] (by decide)) v104 v31 v2 v13 v26 v57 v68 v118;
  let u54 : ¬ g 5 3 := fun v54 => (H.a [4,5,3,0,1,2,6,7] (by decide)) v105 v46 v54 v31 v2 v13 v27 v68 v118;
  let u74 : ¬ g 7 3 := fun v74 => (H.c [5,6,7,3,0,1,2] (by decide)) v57 v68 v74 v31 v2 v13 v26;
  (H.d [3,0,1,2] [] 0 [2,6] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u54 u74)

private theorem case44x26 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u21 : ¬ g 2 0) (u113 : ¬ f 2) (u41 : ¬ g 4 0) (u51 : ¬ g 5 0) (u61 : ¬ g 6 0) : False :=
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [3,7] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u51 u61);
  let u35 : ¬ g 3 4 := fun v35 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u36 : ¬ g 3 5 := fun v36 => (H.a [0,1,2,3,5,6,7] (by decide)) v101 v2 v13 v24 v36 v57 v68 v118;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [0,1,2,3,6,7] (by decide)) v101 v2 v13 v24 v37 v68 v118;
  splitP (g 2 7) (fun v28 =>
  let u44 : ¬ g 4 3 := fun v44 => (H.a [4,3,0,1,2,7] (by decide)) v105 v44 v31 v2 v13 v28 v118;
  let u54 : ¬ g 5 3 := fun v54 => (H.a [4,5,3,0,1,2,7] (by decide)) v105 v46 v54 v31 v2 v13 v28 v118;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [4,5,6,3,0,1,2,7] (by decide)) v105 v46 v57 v64 v31 v2 v13 v28 v118;
  let v104 : e 3 := bc (fun u104 => (H.d [3,0,1,2] [] 0 [2,7] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u54 u64);
  let v74 : g 7 3 := bc (fun u74 => (H.d [3,0,1,2] [] 0 [2] [3,0,1,2,7] (by decide)) v31 v2 v13 v104 v31 v2 v13 v28 v118 u4 u14 u34 u44 u54 u64 u74);
  let u38 : ¬ g 3 7 := fun v38 => (H.o 3 7) v38 v74;
  let u114 : ¬ f 3 := fun v114 => (H.a [3] (by decide)) v104 v114;
  (H.d [0,1,2,3] [] 1 [0,1] [] (by decide)) v2 v13 v24 u114 u33 u34 u35 u36 u37 u38) (fun u28 => case44x25 H v105 v46 v57 v68 v118 v2 v13 u22 u23 u34 v31 u4 u14 u21 u113 u28)

private theorem case44x27 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u21 : ¬ g 2 0) (u113 : ¬ f 2) (u41 : ¬ g 4 0) : False :=
  splitP (g 5 0) (fun v51 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,5,0,1,2,3,6,7] (by decide)) v105 v46 v51 v2 v13 v24 v37 v68 v118;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,5,0,1,2,3,7] (by decide)) v105 v46 v51 v2 v13 v24 v38 v118;
  splitP (g 3 4) (fun v35 =>
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [4,5,6,7,0,1,2,3] (by decide)) v46 v57 v68 v71 v2 v13 v24 v35;
  (H.d [0,1,2,3] [] 0 [3,5] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u61 u71) (fun u35 => case44x23 H v105 v46 v57 v68 v118 v2 v13 v24 u22 u23 u33 u34 v31 u4 u14 u21 u113 u114 u37 u38 u35)) (fun u51 =>
  splitP (g 6 0) (fun v61 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  let u35 : ¬ g 3 4 := fun v35 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,5,6,0,1,2,3,7] (by decide)) v105 v46 v57 v61 v2 v13 v24 v38 v118;
  splitP (g 3 5) (fun v36 =>
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,5,6,7] (by decide)) v101 v2 v13 v24 v36 v57 v68 v118;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [5,6,7,0,1,2,3] (by decide)) v57 v68 v71 v2 v13 v24 v36;
  (H.d [0,1,2,3] [] 0 [3,6] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u51 u71) (fun u36 => case44x24 H v105 v46 v57 v68 v118 v2 v13 v24 u22 u23 u33 u34 v31 u4 u14 u21 u113 u114 u35 u38 u36)) (fun u61 => case44x26 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u22 u23 u33 u34 v31 u4 u14 u21 u113 u41 u51 u61))

private theorem case44x28 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u21 : ¬ g 2 0) (u3 : ¬ g 0 2) (u43 : ¬ g 4 2) (u53 : ¬ g 5 2) : False :=
  splitP (g 6 2) (fun v63 =>
  let u112 : ¬ f 1 := fun v112 => (H.a [4,5,6,2,3,0,1] (by decide)) v105 v46 v57 v63 v24 v31 v2 v112;
  let u15 : ¬ g 1 4 := fun v15 => (H.c [4,5,6,2,3,0,1] (by decide)) v46 v57 v63 v24 v31 v2 v15;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [4,5,6,2,3,0,1,7] (by decide)) v105 v46 v57 v63 v24 v31 v2 v18 v118;
  let v16 : g 1 5 := bc (fun u16 => (H.d [2,3,0,1] [] 1 [2,6] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u15 u16 u18);
  let u103 : ¬ e 2 := fun v103 => (H.a [2,3,0,1,5,6,7] (by decide)) v103 v24 v31 v2 v16 v57 v68 v118;
  let u73 : ¬ g 7 2 := fun v73 => (H.c [5,6,7,2,3,0,1] (by decide)) v57 v68 v73 v24 v31 v2 v16;
  (H.d [2,3,0,1] [] 0 [1,6] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u43 u53 u73) (fun u63 =>
  let v103 : e 2 := bc (fun u103 => (H.d [2,3,0,1] [] 0 [1,7] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u43 u53 u63);
  let u113 : ¬ f 2 := fun v113 => (H.a [2] (by decide)) v103 v113;
  splitP (g 4 0) (fun v41 => case44x22 H v105 v46 v57 v68 v118 v2 v13 v24 u22 u23 u33 u34 v31 u4 u14 u21 u113 v41) (fun u41 => case44x27 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u22 u23 u33 u34 v31 u4 u14 u21 u113 u41))

private theorem case44x29 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u21 : ¬ g 2 0) (u3 : ¬ g 0 2) : False :=
  splitP (g 4 2) (fun v43 =>
  let u16 : ¬ g 1 5 := fun v16 => (H.a [4,2,3,0,1,5,6,7] (by decide)) v105 v43 v24 v31 v2 v16 v57 v68 v118;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,2,3,0,1,6,7] (by decide)) v105 v43 v24 v31 v2 v17 v68 v118;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [4,2,3,0,1,7] (by decide)) v105 v43 v24 v31 v2 v18 v118;
  let v112 : f 1 := bc (fun u112 => (H.d [2,3,0,1] [] 1 [2,4] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u16 u17 u18);
  let v15 : g 1 4 := bc (fun u15 => (H.d [2,3,0,1] [] 1 [2] [4,2,3,0,1] (by decide)) v24 v31 v2 v105 v43 v24 v31 v2 v112 u11 u12 u14 u15 u16 u17 u18);
  let u103 : ¬ e 2 := fun v103 => (H.a [2,3,0,1,4,5,6,7] (by decide)) v103 v24 v31 v2 v15 v46 v57 v68 v118;
  let u53 : ¬ g 5 2 := fun v53 => (H.a [4,5,2,3,0,1] (by decide)) v105 v46 v53 v24 v31 v2 v112;
  let u63 : ¬ g 6 2 := fun v63 => (H.a [4,5,6,2,3,0,1] (by decide)) v105 v46 v57 v63 v24 v31 v2 v112;
  let u73 : ¬ g 7 2 := fun v73 => (H.a [4,5,6,7,2,3,0,1] (by decide)) v105 v46 v57 v68 v73 v24 v31 v2 v112;
  (H.d [2,3,0,1] [] 0 [1,4] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u53 u63 u73) (fun u43 =>
  splitP (g 5 2) (fun v53 =>
  let u112 : ¬ f 1 := fun v112 => (H.a [4,5,2,3,0,1] (by decide)) v105 v46 v53 v24 v31 v2 v112;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,5,2,3,0,1,6,7] (by decide)) v105 v46 v53 v24 v31 v2 v17 v68 v118;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [4,5,2,3,0,1,7] (by decide)) v105 v46 v53 v24 v31 v2 v18 v118;
  let v15 : g 1 4 := bc (fun u15 => (H.d [2,3,0,1] [] 1 [2,5] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u15 u17 u18);
  let u103 : ¬ e 2 := fun v103 => (H.a [2,3,0,1,4,5,6,7] (by decide)) v103 v24 v31 v2 v15 v46 v57 v68 v118;
  let u63 : ¬ g 6 2 := fun v63 => (H.c [4,5,6,2,3,0,1] (by decide)) v46 v57 v63 v24 v31 v2 v15;
  let u73 : ¬ g 7 2 := fun v73 => (H.c [4,5,6,7,2,3,0,1] (by decide)) v46 v57 v68 v73 v24 v31 v2 v15;
  (H.d [2,3,0,1] [] 0 [1,5] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u43 u63 u73) (fun u53 => case44x28 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 u14 u21 u3 u43 u53))

private theorem case44x30 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u21 : ¬ g 2 0) (u104 : ¬ e 3) (u28 : ¬ g 2 7) (u74 : ¬ g 7 3) : False :=
  splitP (g 4 3) (fun v44 =>
  let u26 : ¬ g 2 5 := fun v26 => (H.a [4,3,0,1,2,5,6,7] (by decide)) v105 v44 v31 v2 v13 v26 v57 v68 v118;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [4,3,0,1,2,6,7] (by decide)) v105 v44 v31 v2 v13 v27 v68 v118;
  let v113 : f 2 := bc (fun u113 => (H.d [3,0,1,2] [] 1 [3,4] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u26 u27 u28);
  let u54 : ¬ g 5 3 := fun v54 => (H.a [4,5,3,0,1,2] (by decide)) v105 v46 v54 v31 v2 v13 v113;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [4,5,6,3,0,1,2] (by decide)) v105 v46 v57 v64 v31 v2 v13 v113;
  (H.d [3,0,1,2] [] 0 [2,4] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u54 u64 u74) (fun u44 =>
  let v64 : g 6 3 := bc (fun u64 => (H.d [3,0,1,2] [] 0 [2,5] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u64 u74);
  let v54 : g 5 3 := bc (fun u54 => (H.d [3,0,1,2] [] 0 [2,6] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u54 u74);
  let u113 : ¬ f 2 := fun v113 => (H.a [4,5,3,0,1,2] (by decide)) v105 v46 v54 v31 v2 v13 v113;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [4,5,3,0,1,2,6,7] (by decide)) v105 v46 v54 v31 v2 v13 v27 v68 v118;
  let u25 : ¬ g 2 4 := fun v25 => (H.c [4,5,6,3,0,1,2] (by decide)) v46 v57 v64 v31 v2 v13 v25;
  (H.d [3,0,1,2] [] 1 [3,5] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u25 u27 u28)

private theorem case44x31 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u32 : ¬ g 3 1) (u21 : ¬ g 2 0) (u41 : ¬ g 4 0) (u51 : ¬ g 5 0) (u61 : ¬ g 6 0) : False :=
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [3,7] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u51 u61);
  let u35 : ¬ g 3 4 := fun v35 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u36 : ¬ g 3 5 := fun v36 => (H.a [0,1,2,3,5,6,7] (by decide)) v101 v2 v13 v24 v36 v57 v68 v118;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [0,1,2,3,6,7] (by decide)) v101 v2 v13 v24 v37 v68 v118;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [0,7] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u36 u37);
  let u104 : ¬ e 3 := fun v104 => (H.a [3] (by decide)) v104 v114;
  splitP (g 2 7) (fun v28 =>
  let u44 : ¬ g 4 3 := fun v44 => (H.a [4,3,0,1,2,7] (by decide)) v105 v44 v31 v2 v13 v28 v118;
  let u54 : ¬ g 5 3 := fun v54 => (H.a [4,5,3,0,1,2,7] (by decide)) v105 v46 v54 v31 v2 v13 v28 v118;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [4,5,6,3,0,1,2,7] (by decide)) v105 v46 v57 v64 v31 v2 v13 v28 v118;
  (H.d [3,0,1,2] [] 0 [2,7] [] (by decide)) v31 v2 v13 u104 u4 u14 u34 u44 u54 u64) (fun u28 =>
  splitP (g 7 3) (fun v74 =>
  let u113 : ¬ f 2 := fun v113 => (H.a [4,5,6,7,3,0,1,2] (by decide)) v105 v46 v57 v68 v74 v31 v2 v13 v113;
  let u25 : ¬ g 2 4 := fun v25 => (H.c [4,5,6,7,3,0,1,2] (by decide)) v46 v57 v68 v74 v31 v2 v13 v25;
  let u26 : ¬ g 2 5 := fun v26 => (H.c [5,6,7,3,0,1,2] (by decide)) v57 v68 v74 v31 v2 v13 v26;
  (H.d [3,0,1,2] [] 1 [3,6] [] (by decide)) v31 v2 v13 u113 u21 u22 u23 u25 u26 u28) (fun u74 => case44x30 H v105 v46 v57 v68 v118 v2 v13 u22 u23 u34 v31 u4 u14 u21 u104 u28 u74))

private theorem case44x32 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u32 : ¬ g 3 1) (u21 : ¬ g 2 0) (u41 : ¬ g 4 0) : False :=
  splitP (g 5 0) (fun v51 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,5,0,1,2,3,6,7] (by decide)) v105 v46 v51 v2 v13 v24 v37 v68 v118;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,5,0,1,2,3,7] (by decide)) v105 v46 v51 v2 v13 v24 v38 v118;
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [0,5] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u37 u38);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [4,5,6,7,0,1,2,3] (by decide)) v46 v57 v68 v71 v2 v13 v24 v35;
  (H.d [0,1,2,3] [] 0 [3,5] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u61 u71) (fun u51 =>
  splitP (g 6 0) (fun v61 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  let u35 : ¬ g 3 4 := fun v35 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,5,6,0,1,2,3,7] (by decide)) v105 v46 v57 v61 v2 v13 v24 v38 v118;
  let v36 : g 3 5 := bc (fun u36 => (H.d [0,1,2,3] [] 1 [0,6] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u36 u38);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,5,6,7] (by decide)) v101 v2 v13 v24 v36 v57 v68 v118;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [5,6,7,0,1,2,3] (by decide)) v57 v68 v71 v2 v13 v24 v36;
  (H.d [0,1,2,3] [] 0 [3,6] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u51 u71) (fun u61 => case44x31 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u22 u23 u33 u34 v31 u4 u14 u32 u21 u41 u51 u61))

private theorem case44x33 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u32 : ¬ g 3 1) (v3 : g 0 2) : False :=
  let u21 : ¬ g 2 0 := fun v21 => (H.o 0 2) v3 v21;
  splitP (g 4 0) (fun v41 =>
  let u36 : ¬ g 3 5 := fun v36 => (H.a [4,0,1,2,3,5,6,7] (by decide)) v105 v41 v2 v13 v24 v36 v57 v68 v118;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,0,1,2,3,6,7] (by decide)) v105 v41 v2 v13 v24 v37 v68 v118;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,0,1,2,3,7] (by decide)) v105 v41 v2 v13 v24 v38 v118;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [0,4] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u36 u37 u38);
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [0] [4,0,1,2,3] (by decide)) v2 v13 v24 v105 v41 v2 v13 v24 v114 u32 u33 u34 u35 u36 u37 u38);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  let u71 : ¬ g 7 0 := fun v71 => (H.a [4,5,6,7,0,1,2,3] (by decide)) v105 v46 v57 v68 v71 v2 v13 v24 v114;
  (H.d [0,1,2,3] [] 0 [3,4] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u51 u61 u71) (fun u41 => case44x32 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u22 u23 u33 u34 v31 u4 u14 u32 u21 u41)

private theorem case44x34 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v24 : g 2 3) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (v31 : g 3 0) (u14 : ¬ g 1 3) (u3 : ¬ g 0 2) (u112 : ¬ f 1) (u18 : ¬ g 1 7) : False :=
  splitP (g 1 4) (fun v15 =>
  let u103 : ¬ e 2 := fun v103 => (H.a [2,3,0,1,4,5,6,7] (by decide)) v103 v24 v31 v2 v15 v46 v57 v68 v118;
  let u63 : ¬ g 6 2 := fun v63 => (H.c [4,5,6,2,3,0,1] (by decide)) v46 v57 v63 v24 v31 v2 v15;
  let u73 : ¬ g 7 2 := fun v73 => (H.c [4,5,6,7,2,3,0,1] (by decide)) v46 v57 v68 v73 v24 v31 v2 v15;
  let v43 : g 4 2 := bc (fun u43 => (H.d [2,3,0,1] [] 0 [1,5] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u43 u63 u73);
  let u16 : ¬ g 1 5 := fun v16 => (H.a [4,2,3,0,1,5,6,7] (by decide)) v105 v43 v24 v31 v2 v16 v57 v68 v118;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,2,3,0,1,6,7] (by decide)) v105 v43 v24 v31 v2 v17 v68 v118;
  (H.d [2,3,0,1] [] 1 [2,4] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u16 u17 u18) (fun u15 =>
  let v17 : g 1 6 := bc (fun u17 => (H.d [2,3,0,1] [] 1 [2,5] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u15 u17 u18);
  let v16 : g 1 5 := bc (fun u16 => (H.d [2,3,0,1] [] 1 [2,6] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u15 u16 u18);
  let u43 : ¬ g 4 2 := fun v43 => (H.a [4,2,3,0,1,5,6,7] (by decide)) v105 v43 v24 v31 v2 v16 v57 v68 v118;
  let u103 : ¬ e 2 := fun v103 => (H.a [2,3,0,1,5,6,7] (by decide)) v103 v24 v31 v2 v16 v57 v68 v118;
  let u53 : ¬ g 5 2 := fun v53 => (H.a [4,5,2,3,0,1,6,7] (by decide)) v105 v46 v53 v24 v31 v2 v17 v68 v118;
  let u73 : ¬ g 7 2 := fun v73 => (H.c [5,6,7,2,3,0,1] (by decide)) v57 v68 v73 v24 v31 v2 v16;
  (H.d [2,3,0,1] [] 0 [1,6] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u43 u53 u73)

private theorem case44x35 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u32 : ¬ g 3 1) (u3 : ¬ g 0 2) (u42 : ¬ g 4 1) (u52 : ¬ g 5 1) : False :=
  splitP (g 6 1) (fun v62 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [4,5,6,1,2,3,0] (by decide)) v105 v46 v57 v62 v13 v24 v31 v111;
  let u5 : ¬ g 0 4 := fun v5 => (H.c [4,5,6,1,2,3,0] (by decide)) v46 v57 v62 v13 v24 v31 v5;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [4,5,6,1,2,3,0,7] (by decide)) v105 v46 v57 v62 v13 v24 v31 v8 v118;
  let v6 : g 0 5 := bc (fun u6 => (H.d [1,2,3,0] [] 1 [1,6] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u5 u6 u8);
  let u102 : ¬ e 1 := fun v102 => (H.a [1,2,3,0,5,6,7] (by decide)) v102 v13 v24 v31 v6 v57 v68 v118;
  let u72 : ¬ g 7 1 := fun v72 => (H.c [5,6,7,1,2,3,0] (by decide)) v57 v68 v72 v13 v24 v31 v6;
  (H.d [1,2,3,0] [] 0 [0,6] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42 u52 u72) (fun u62 =>
  let v102 : e 1 := bc (fun u102 => (H.d [1,2,3,0] [] 0 [0,7] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42 u52 u62);
  let u112 : ¬ f 1 := fun v112 => (H.a [1] (by decide)) v102 v112;
  splitP (g 1 7) (fun v18 =>
  let u43 : ¬ g 4 2 := fun v43 => (H.a [4,2,3,0,1,7] (by decide)) v105 v43 v24 v31 v2 v18 v118;
  let u53 : ¬ g 5 2 := fun v53 => (H.a [4,5,2,3,0,1,7] (by decide)) v105 v46 v53 v24 v31 v2 v18 v118;
  let u63 : ¬ g 6 2 := fun v63 => (H.a [4,5,6,2,3,0,1,7] (by decide)) v105 v46 v57 v63 v24 v31 v2 v18 v118;
  let v103 : e 2 := bc (fun u103 => (H.d [2,3,0,1] [] 0 [1,7] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u43 u53 u63);
  let u15 : ¬ g 1 4 := fun v15 => (H.a [2,3,0,1,4,5,6,7] (by decide)) v103 v24 v31 v2 v15 v46 v57 v68 v118;
  let u16 : ¬ g 1 5 := fun v16 => (H.a [2,3,0,1,5,6,7] (by decide)) v103 v24 v31 v2 v16 v57 v68 v118;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [2,3,0,1,6,7] (by decide)) v103 v24 v31 v2 v17 v68 v118;
  (H.d [2,3,0,1] [] 1 [2,7] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u15 u16 u17) (fun u18 => case44x34 H v105 v46 v57 v68 v118 v2 v24 u11 u12 u23 u33 v31 u14 u3 u112 u18))

private theorem case44x36 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (v31 : g 3 0) (u4 : ¬ g 0 3) (u14 : ¬ g 1 3) (u32 : ¬ g 3 1) (u3 : ¬ g 0 2) : False :=
  splitP (g 4 1) (fun v42 =>
  let u6 : ¬ g 0 5 := fun v6 => (H.a [4,1,2,3,0,5,6,7] (by decide)) v105 v42 v13 v24 v31 v6 v57 v68 v118;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [4,1,2,3,0,6,7] (by decide)) v105 v42 v13 v24 v31 v7 v68 v118;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [4,1,2,3,0,7] (by decide)) v105 v42 v13 v24 v31 v8 v118;
  let v111 : f 0 := bc (fun u111 => (H.d [1,2,3,0] [] 1 [1,4] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u6 u7 u8);
  let v5 : g 0 4 := bc (fun u5 => (H.d [1,2,3,0] [] 1 [1] [4,1,2,3,0] (by decide)) v13 v24 v31 v105 v42 v13 v24 v31 v111 u1 u3 u4 u5 u6 u7 u8);
  let u102 : ¬ e 1 := fun v102 => (H.a [1,2,3,0,4,5,6,7] (by decide)) v102 v13 v24 v31 v5 v46 v57 v68 v118;
  let u52 : ¬ g 5 1 := fun v52 => (H.a [4,5,1,2,3,0] (by decide)) v105 v46 v52 v13 v24 v31 v111;
  let u62 : ¬ g 6 1 := fun v62 => (H.a [4,5,6,1,2,3,0] (by decide)) v105 v46 v57 v62 v13 v24 v31 v111;
  let u72 : ¬ g 7 1 := fun v72 => (H.a [4,5,6,7,1,2,3,0] (by decide)) v105 v46 v57 v68 v72 v13 v24 v31 v111;
  (H.d [1,2,3,0] [] 0 [0,4] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u52 u62 u72) (fun u42 =>
  splitP (g 5 1) (fun v52 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [4,5,1,2,3,0] (by decide)) v105 v46 v52 v13 v24 v31 v111;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [4,5,1,2,3,0,6,7] (by decide)) v105 v46 v52 v13 v24 v31 v7 v68 v118;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [4,5,1,2,3,0,7] (by decide)) v105 v46 v52 v13 v24 v31 v8 v118;
  let v5 : g 0 4 := bc (fun u5 => (H.d [1,2,3,0] [] 1 [1,5] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u5 u7 u8);
  let u102 : ¬ e 1 := fun v102 => (H.a [1,2,3,0,4,5,6,7] (by decide)) v102 v13 v24 v31 v5 v46 v57 v68 v118;
  let u62 : ¬ g 6 1 := fun v62 => (H.c [4,5,6,1,2,3,0] (by decide)) v46 v57 v62 v13 v24 v31 v5;
  let u72 : ¬ g 7 1 := fun v72 => (H.c [4,5,6,7,1,2,3,0] (by decide)) v46 v57 v68 v72 v13 v24 v31 v5;
  (H.d [1,2,3,0] [] 0 [0,5] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42 u62 u72) (fun u52 => case44x35 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u23 u33 v31 u4 u14 u32 u3 u42 u52))

private theorem case44x37 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (v31 : g 3 0) : False :=
  let u4 : ¬ g 0 3 := fun v4 => (H.o 0 3) v4 v31;
  splitP (g 1 3) (fun v14 =>
  let u32 : ¬ g 3 1 := fun v32 => (H.o 1 3) v14 v32;
  splitP (g 2 0) (fun v21 => case44x4 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 v14 u32 v21) (fun u21 =>
  splitP (g 0 2) (fun v3 => case44x8 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 v14 u32 u21 v3) (fun u3 => case44x11 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u33 u34 v31 u4 u32 u21 u3))) (fun u14 =>
  splitP (g 3 1) (fun v32 =>
  splitP (g 2 0) (fun v21 => case44x15 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 u14 v32 v21) (fun u21 =>
  splitP (g 0 2) (fun v3 => case44x19 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 u14 v32 u21 v3) (fun u3 => case44x29 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31 u4 u14 u21 u3))) (fun u32 =>
  splitP (g 0 2) (fun v3 => case44x33 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u22 u23 u33 u34 v31 u4 u14 u32 v3) (fun u3 => case44x36 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u23 u33 v31 u4 u14 u32 u3)))

private theorem case44x38 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (v21 : g 2 0) (u3 : ¬ g 0 2) (v32 : g 3 1) (u14 : ¬ g 1 3) (v4 : g 0 3) (u103 : ¬ e 2) (u112 : ¬ f 1) (u43 : ¬ g 4 2) : False :=
  splitP (g 7 2) (fun v73 =>
  let u15 : ¬ g 1 4 := fun v15 => (H.c [4,5,6,7,2,0,3,1] (by decide)) v46 v57 v68 v73 v21 v4 v32 v15;
  let u16 : ¬ g 1 5 := fun v16 => (H.c [5,6,7,2,0,3,1] (by decide)) v57 v68 v73 v21 v4 v32 v16;
  let v18 : g 1 7 := bc (fun u18 => (H.d [2,0,3,1] [] 1 [2,6] [] (by decide)) v21 v4 v32 u112 u11 u12 u14 u15 u16 u18);
  let v17 : g 1 6 := bc (fun u17 => (H.d [2,0,3,1] [] 1 [2,7] [] (by decide)) v21 v4 v32 u112 u11 u12 u14 u15 u16 u17);
  let u53 : ¬ g 5 2 := fun v53 => (H.a [4,5,2,0,3,1,6,7] (by decide)) v105 v46 v53 v21 v4 v32 v17 v68 v118;
  let u63 : ¬ g 6 2 := fun v63 => (H.a [4,5,6,2,0,3,1,7] (by decide)) v105 v46 v57 v63 v21 v4 v32 v18 v118;
  (H.d [2,0,3,1] [] 0 [1,7] [] (by decide)) v21 v4 v32 u103 u3 u23 u33 u43 u53 u63) (fun u73 =>
  let v63 : g 6 2 := bc (fun u63 => (H.d [2,0,3,1] [] 0 [1,5] [] (by decide)) v21 v4 v32 u103 u3 u23 u33 u43 u63 u73);
  let v53 : g 5 2 := bc (fun u53 => (H.d [2,0,3,1] [] 0 [1,6] [] (by decide)) v21 v4 v32 u103 u3 u23 u33 u43 u53 u73);
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,5,2,0,3,1,6,7] (by decide)) v105 v46 v53 v21 v4 v32 v17 v68 v118;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [4,5,2,0,3,1,7] (by decide)) v105 v46 v53 v21 v4 v32 v18 v118;
  let u15 : ¬ g 1 4 := fun v15 => (H.c [4,5,6,2,0,3,1] (by decide)) v46 v57 v63 v21 v4 v32 v15;
  (H.d [2,0,3,1] [] 1 [2,5] [] (by decide)) v21 v4 v32 u112 u11 u12 u14 u15 u17 u18)

private theorem case44x39 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u31 : ¬ g 3 0) (v21 : g 2 0) (u3 : ¬ g 0 2) (v32 : g 3 1) (u14 : ¬ g 1 3) (v4 : g 0 3) (u41 : ¬ g 4 0) (u51 : ¬ g 5 0) (u61 : ¬ g 6 0) : False :=
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [2,7] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u41 u51 u61);
  let u25 : ¬ g 2 4 := fun v25 => (H.a [0,3,1,2,4,5,6,7] (by decide)) v101 v4 v32 v13 v25 v46 v57 v68 v118;
  let u26 : ¬ g 2 5 := fun v26 => (H.a [0,3,1,2,5,6,7] (by decide)) v101 v4 v32 v13 v26 v57 v68 v118;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [0,3,1,2,6,7] (by decide)) v101 v4 v32 v13 v27 v68 v118;
  let u35 : ¬ g 3 4 := fun v35 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u36 : ¬ g 3 5 := fun v36 => (H.a [0,1,2,3,5,6,7] (by decide)) v101 v2 v13 v24 v36 v57 v68 v118;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [0,1,2,3,6,7] (by decide)) v101 v2 v13 v24 v37 v68 v118;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [1,7] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u35 u36 u37);
  let u52 : ¬ g 5 1 := fun v52 => (H.a [4,5,1,2,0,3] (by decide)) v105 v46 v52 v13 v21 v4 v114;
  let u62 : ¬ g 6 1 := fun v62 => (H.a [4,5,6,1,2,0,3] (by decide)) v105 v46 v57 v62 v13 v21 v4 v114;
  let u72 : ¬ g 7 1 := fun v72 => (H.a [4,5,6,7,1,2,0,3] (by decide)) v105 v46 v57 v68 v72 v13 v21 v4 v114;
  let u71 : ¬ g 7 0 := fun v71 => (H.a [4,5,6,7,0,1,2,3] (by decide)) v105 v46 v57 v68 v71 v2 v13 v24 v114;
  let u38 : ¬ g 3 7 := fun v38 => (H.d [0,1,2,3] [] 0 [2] [0,1,2,3,7] (by decide)) v2 v13 v24 v101 v2 v13 v24 v38 v118 u1 u11 u31 u41 u51 u61 u71;
  let u28 : ¬ g 2 7 := fun v28 => (H.d [0,3,1,2] [] 0 [2] [0,3,1,2,7] (by decide)) v4 v32 v13 v101 v4 v32 v13 v28 v118 u1 u11 u31 u41 u51 u61 u71;
  let v113 : f 2 := bc (fun u113 => (H.d [0,3,1,2] [] 1 [0,3] [] (by decide)) v4 v32 v13 u113 u22 u23 u25 u26 u27 u28);
  let u42 : ¬ g 4 1 := fun v42 => (H.d [1,2,0,3] [] 1 [1] [4,1,2,0,3] (by decide)) v13 v21 v4 v105 v42 v13 v21 v4 v114 u31 u33 u34 u35 u36 u37 u38;
  let u103 : ¬ e 2 := fun v103 => (H.a [2] (by decide)) v103 v113;
  let v102 : e 1 := bc (fun u102 => (H.d [1,2,0,3] [] 0 [0,3] [] (by decide)) v13 v21 v4 u102 u12 u22 u42 u52 u62 u72);
  let u112 : ¬ f 1 := fun v112 => (H.a [1] (by decide)) v102 v112;
  splitP (g 4 2) (fun v43 =>
  let u16 : ¬ g 1 5 := fun v16 => (H.a [4,2,0,3,1,5,6,7] (by decide)) v105 v43 v21 v4 v32 v16 v57 v68 v118;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,2,0,3,1,6,7] (by decide)) v105 v43 v21 v4 v32 v17 v68 v118;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [4,2,0,3,1,7] (by decide)) v105 v43 v21 v4 v32 v18 v118;
  (H.d [2,0,3,1] [] 1 [2,4] [] (by decide)) v21 v4 v32 u112 u11 u12 u14 u16 u17 u18) (fun u43 => case44x38 H v105 v46 v57 v68 v118 u11 u12 u23 u33 v21 u3 v32 u14 v4 u103 u112 u43)

private theorem case44x40 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u31 : ¬ g 3 0) (v21 : g 2 0) (u3 : ¬ g 0 2) (v32 : g 3 1) (u14 : ¬ g 1 3) (v4 : g 0 3) (u41 : ¬ g 4 0) : False :=
  splitP (g 5 0) (fun v51 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,5,0,1,2,3,6,7] (by decide)) v105 v46 v51 v2 v13 v24 v37 v68 v118;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,5,0,1,2,3,7] (by decide)) v105 v46 v51 v2 v13 v24 v38 v118;
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [1,5] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u35 u37 u38);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [4,5,6,7,0,1,2,3] (by decide)) v46 v57 v68 v71 v2 v13 v24 v35;
  (H.d [0,1,2,3] [] 0 [2,5] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u41 u61 u71) (fun u51 =>
  splitP (g 6 0) (fun v61 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  let u35 : ¬ g 3 4 := fun v35 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,5,6,0,1,2,3,7] (by decide)) v105 v46 v57 v61 v2 v13 v24 v38 v118;
  let v36 : g 3 5 := bc (fun u36 => (H.d [0,1,2,3] [] 1 [1,6] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u35 u36 u38);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,5,6,7] (by decide)) v101 v2 v13 v24 v36 v57 v68 v118;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [5,6,7,0,1,2,3] (by decide)) v57 v68 v71 v2 v13 v24 v36;
  (H.d [0,1,2,3] [] 0 [2,6] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u41 u51 u71) (fun u61 => case44x39 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 u31 v21 u3 v32 u14 v4 u41 u51 u61))

private theorem case44x41 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u31 : ¬ g 3 0) (v21 : g 2 0) (u3 : ¬ g 0 2) (v32 : g 3 1) (u14 : ¬ g 1 3) (v4 : g 0 3) : False :=
  splitP (g 4 0) (fun v41 =>
  let u36 : ¬ g 3 5 := fun v36 => (H.a [4,0,1,2,3,5,6,7] (by decide)) v105 v41 v2 v13 v24 v36 v57 v68 v118;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,0,1,2,3,6,7] (by decide)) v105 v41 v2 v13 v24 v37 v68 v118;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,0,1,2,3,7] (by decide)) v105 v41 v2 v13 v24 v38 v118;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [1,4] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u36 u37 u38);
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [1] [4,0,1,2,3] (by decide)) v2 v13 v24 v105 v41 v2 v13 v24 v114 u31 u33 u34 u35 u36 u37 u38);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  let u71 : ¬ g 7 0 := fun v71 => (H.a [4,5,6,7,0,1,2,3] (by decide)) v105 v46 v57 v68 v71 v2 v13 v24 v114;
  (H.d [0,1,2,3] [] 0 [2,4] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u51 u61 u71) (fun u41 => case44x40 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 u31 v21 u3 v32 u14 v4 u41)

private theorem case44x42 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v13 : g 1 2) (u1 : ¬ g 0 0) (u34 : ¬ g 3 3) (v21 : g 2 0) (u3 : ¬ g 0 2) (v32 : g 3 1) (u14 : ¬ g 1 3) (u4 : ¬ g 0 3) (u111 : ¬ f 0) (u104 : ¬ e 3) (u44 : ¬ g 4 3) : False :=
  splitP (g 7 3) (fun v74 =>
  let u5 : ¬ g 0 4 := fun v5 => (H.c [4,5,6,7,3,1,2,0] (by decide)) v46 v57 v68 v74 v32 v13 v21 v5;
  let u6 : ¬ g 0 5 := fun v6 => (H.c [5,6,7,3,1,2,0] (by decide)) v57 v68 v74 v32 v13 v21 v6;
  let v8 : g 0 7 := bc (fun u8 => (H.d [3,1,2,0] [] 1 [1,6] [] (by decide)) v32 v13 v21 u111 u1 u3 u4 u5 u6 u8);
  let v7 : g 0 6 := bc (fun u7 => (H.d [3,1,2,0] [] 1 [1,7] [] (by decide)) v32 v13 v21 u111 u1 u3 u4 u5 u6 u7);
  let u54 : ¬ g 5 3 := fun v54 => (H.a [4,5,3,1,2,0,6,7] (by decide)) v105 v46 v54 v32 v13 v21 v7 v68 v118;
  let u64 : ¬ g 6 3 := fun v64 => (H.a [4,5,6,3,1,2,0,7] (by decide)) v105 v46 v57 v64 v32 v13 v21 v8 v118;
  (H.d [3,1,2,0] [] 0 [2,7] [] (by decide)) v32 v13 v21 u104 u4 u14 u34 u44 u54 u64) (fun u74 =>
  let v64 : g 6 3 := bc (fun u64 => (H.d [3,1,2,0] [] 0 [2,5] [] (by decide)) v32 v13 v21 u104 u4 u14 u34 u44 u64 u74);
  let v54 : g 5 3 := bc (fun u54 => (H.d [3,1,2,0] [] 0 [2,6] [] (by decide)) v32 v13 v21 u104 u4 u14 u34 u44 u54 u74);
  let u7 : ¬ g 0 6 := fun v7 => (H.a [4,5,3,1,2,0,6,7] (by decide)) v105 v46 v54 v32 v13 v21 v7 v68 v118;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [4,5,3,1,2,0,7] (by decide)) v105 v46 v54 v32 v13 v21 v8 v118;
  let u5 : ¬ g 0 4 := fun v5 => (H.c [4,5,6,3,1,2,0] (by decide)) v46 v57 v64 v32 v13 v21 v5;
  (H.d [3,1,2,0] [] 1 [1,5] [] (by decide)) v32 v13 v21 u111 u1 u3 u4 u5 u7 u8)

private theorem case44x43 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u31 : ¬ g 3 0) (v21 : g 2 0) (u3 : ¬ g 0 2) (v32 : g 3 1) (u14 : ¬ g 1 3) (u4 : ¬ g 0 3) (u41 : ¬ g 4 0) (u51 : ¬ g 5 0) : False :=
  splitP (g 6 0) (fun v61 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  let u35 : ¬ g 3 4 := fun v35 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,5,6,0,1,2,3,7] (by decide)) v105 v46 v57 v61 v2 v13 v24 v38 v118;
  let v36 : g 3 5 := bc (fun u36 => (H.d [0,1,2,3] [] 1 [1,6] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u35 u36 u38);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,5,6,7] (by decide)) v101 v2 v13 v24 v36 v57 v68 v118;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [5,6,7,0,1,2,3] (by decide)) v57 v68 v71 v2 v13 v24 v36;
  (H.d [0,1,2,3] [] 0 [2,6] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u41 u51 u71) (fun u61 =>
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [2,7] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u41 u51 u61);
  let u111 : ¬ f 0 := fun v111 => (H.a [0] (by decide)) v101 v111;
  let u35 : ¬ g 3 4 := fun v35 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u36 : ¬ g 3 5 := fun v36 => (H.a [0,1,2,3,5,6,7] (by decide)) v101 v2 v13 v24 v36 v57 v68 v118;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [0,1,2,3,6,7] (by decide)) v101 v2 v13 v24 v37 v68 v118;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [1,7] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u35 u36 u37);
  let u104 : ¬ e 3 := fun v104 => (H.a [3] (by decide)) v104 v114;
  splitP (g 4 3) (fun v44 =>
  let u6 : ¬ g 0 5 := fun v6 => (H.a [4,3,1,2,0,5,6,7] (by decide)) v105 v44 v32 v13 v21 v6 v57 v68 v118;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [4,3,1,2,0,6,7] (by decide)) v105 v44 v32 v13 v21 v7 v68 v118;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [4,3,1,2,0,7] (by decide)) v105 v44 v32 v13 v21 v8 v118;
  (H.d [3,1,2,0] [] 1 [1,4] [] (by decide)) v32 v13 v21 u111 u1 u3 u4 u6 u7 u8) (fun u44 => case44x42 H v105 v46 v57 v68 v118 v13 u1 u34 v21 u3 v32 u14 u4 u111 u104 u44))

private theorem case44x44 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u31 : ¬ g 3 0) (v21 : g 2 0) (u3 : ¬ g 0 2) (v32 : g 3 1) (u14 : ¬ g 1 3) (u4 : ¬ g 0 3) : False :=
  splitP (g 4 0) (fun v41 =>
  let u36 : ¬ g 3 5 := fun v36 => (H.a [4,0,1,2,3,5,6,7] (by decide)) v105 v41 v2 v13 v24 v36 v57 v68 v118;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,0,1,2,3,6,7] (by decide)) v105 v41 v2 v13 v24 v37 v68 v118;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,0,1,2,3,7] (by decide)) v105 v41 v2 v13 v24 v38 v118;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [1,4] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u36 u37 u38);
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [1] [4,0,1,2,3] (by decide)) v2 v13 v24 v105 v41 v2 v13 v24 v114 u31 u33 u34 u35 u36 u37 u38);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  let u71 : ¬ g 7 0 := fun v71 => (H.a [4,5,6,7,0,1,2,3] (by decide)) v105 v46 v57 v68 v71 v2 v13 v24 v114;
  (H.d [0,1,2,3] [] 0 [2,4] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u51 u61 u71) (fun u41 =>
  splitP (g 5 0) (fun v51 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,5,0,1,2,3,6,7] (by decide)) v105 v46 v51 v2 v13 v24 v37 v68 v118;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,5,0,1,2,3,7] (by decide)) v105 v46 v51 v2 v13 v24 v38 v118;
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [1,5] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u35 u37 u38);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [4,5,6,7,0,1,2,3] (by decide)) v46 v57 v68 v71 v2 v13 v24 v35;
  (H.d [0,1,2,3] [] 0 [2,5] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u41 u61 u71) (fun u51 => case44x43 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u33 u34 u31 v21 u3 v32 u14 u4 u41 u51))

private theorem case44x45 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u31 : ¬ g 3 0) (u32 : ¬ g 3 1) (u38 : ¬ g 3 7) : False :=
  splitP (g 3 4) (fun v35 =>
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [4,5,6,7,0,1,2,3] (by decide)) v46 v57 v68 v71 v2 v13 v24 v35;
  let v51 : g 5 0 := bc (fun u51 => (H.d [0,1,2,3] [] 0 [2,4] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u51 u61 u71);
  let v41 : g 4 0 := bc (fun u41 => (H.d [0,1,2,3] [] 0 [2,5] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u41 u61 u71);
  let u36 : ¬ g 3 5 := fun v36 => (H.a [4,0,1,2,3,5,6,7] (by decide)) v105 v41 v2 v13 v24 v36 v57 v68 v118;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,0,1,2,3,6,7] (by decide)) v105 v41 v2 v13 v24 v37 v68 v118;
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  (H.d [0,1,2,3] [] 1 [0,4] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u36 u37 u38) (fun u35 =>
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [5,6] [] (by decide)) v2 v13 v24 u114 u31 u32 u33 u34 u35 u38);
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  let u71 : ¬ g 7 0 := fun v71 => (H.a [4,5,6,7,0,1,2,3] (by decide)) v105 v46 v57 v68 v71 v2 v13 v24 v114;
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [2,4] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u51 u61 u71);
  let u36 : ¬ g 3 5 := fun v36 => (H.a [0,1,2,3,5,6,7] (by decide)) v101 v2 v13 v24 v36 v57 v68 v118;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [0,1,2,3,6,7] (by decide)) v101 v2 v13 v24 v37 v68 v118;
  (H.d [0,1,2,3] [] 1 [] [] (by decide)) v2 v13 v24 u31 u32 u33 u34 u35 u36 u37 u38)

private theorem case44x46 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u31 : ¬ g 3 0) (u32 : ¬ g 3 1) : False :=
  splitP (g 3 7) (fun v38 =>
  let u41 : ¬ g 4 0 := fun v41 => (H.a [4,0,1,2,3,7] (by decide)) v105 v41 v2 v13 v24 v38 v118;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3,7] (by decide)) v105 v46 v51 v2 v13 v24 v38 v118;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3,7] (by decide)) v105 v46 v57 v61 v2 v13 v24 v38 v118;
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [2,7] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u41 u51 u61);
  let v71 : g 7 0 := bc (fun u71 => (H.d [0,1,2,3] [] 0 [2] [0,1,2,3,7] (by decide)) v2 v13 v24 v101 v2 v13 v24 v38 v118 u1 u11 u31 u41 u51 u61 u71);
  let u35 : ¬ g 3 4 := fun v35 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u36 : ¬ g 3 5 := fun v36 => (H.a [0,1,2,3,5,6,7] (by decide)) v101 v2 v13 v24 v36 v57 v68 v118;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [0,1,2,3,6,7] (by decide)) v101 v2 v13 v24 v37 v68 v118;
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,6,7,0,1,2,3] (by decide)) v105 v46 v57 v68 v71 v2 v13 v24 v114;
  (H.d [0,1,2,3] [] 1 [0,7] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u36 u37) (fun u38 => case44x45 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u33 u34 u31 u32 u38)

private theorem case44x47 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u31 : ¬ g 3 0) (u21 : ¬ g 2 0) (u41 : ¬ g 4 0) : False :=
  splitP (g 7 0) (fun v71 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,6,7,0,1,2,3] (by decide)) v105 v46 v57 v68 v71 v2 v13 v24 v114;
  let u35 : ¬ g 3 4 := fun v35 => (H.c [4,5,6,7,0,1,2,3] (by decide)) v46 v57 v68 v71 v2 v13 v24 v35;
  let u36 : ¬ g 3 5 := fun v36 => (H.c [5,6,7,0,1,2,3] (by decide)) v57 v68 v71 v2 v13 v24 v36;
  let v38 : g 3 7 := bc (fun u38 => (H.d [0,1,2,3] [] 1 [1,6] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u35 u36 u38);
  let v37 : g 3 6 := bc (fun u37 => (H.d [0,1,2,3] [] 1 [1,7] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u35 u36 u37);
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3,6,7] (by decide)) v105 v46 v51 v2 v13 v24 v37 v68 v118;
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,6,7] (by decide)) v101 v2 v13 v24 v37 v68 v118;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3,7] (by decide)) v105 v46 v57 v61 v2 v13 v24 v38 v118;
  (H.d [0,1,2,3] [] 0 [2,7] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u41 u51 u61) (fun u71 =>
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [5,6] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u31 u41 u71);
  let u35 : ¬ g 3 4 := fun v35 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u36 : ¬ g 3 5 := fun v36 => (H.a [0,1,2,3,5,6,7] (by decide)) v101 v2 v13 v24 v36 v57 v68 v118;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [0,1,2,3,6,7] (by decide)) v101 v2 v13 v24 v37 v68 v118;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [1,7] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u35 u36 u37);
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  (H.d [0,1,2,3] [] 0 [] [] (by decide)) v2 v13 v24 u1 u11 u21 u31 u41 u51 u61 u71)

private theorem case44x48 (H : Rules 4 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u31 : ¬ g 3 0) (u21 : ¬ g 2 0) : False :=
  splitP (g 4 0) (fun v41 =>
  let u36 : ¬ g 3 5 := fun v36 => (H.a [4,0,1,2,3,5,6,7] (by decide)) v105 v41 v2 v13 v24 v36 v57 v68 v118;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,0,1,2,3,6,7] (by decide)) v105 v41 v2 v13 v24 v37 v68 v118;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,0,1,2,3,7] (by decide)) v105 v41 v2 v13 v24 v38 v118;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [1,4] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u36 u37 u38);
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [1] [4,0,1,2,3] (by decide)) v2 v13 v24 v105 v41 v2 v13 v24 v114 u31 u33 u34 u35 u36 u37 u38);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  let u71 : ¬ g 7 0 := fun v71 => (H.a [4,5,6,7,0,1,2,3] (by decide)) v105 v46 v57 v68 v71 v2 v13 v24 v114;
  (H.d [0,1,2,3] [] 0 [2,4] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u51 u61 u71) (fun u41 => case44x47 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u33 u34 u31 u21 u41)

private theorem case44 (H : Rules 4 4 1 g e f) : Start 4 4 g e f :=
  fun v105 v46 v57 v68 v118 v2 v13 v24 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  let u22 : ¬ g 2 1 := fun v22 => (H.o 1 2) v13 v22;
  let u23 : ¬ g 2 2 := fun v23 => (H.o 2 2) v23 v23;
  let u33 : ¬ g 3 2 := fun v33 => (H.o 2 3) v24 v33;
  let u34 : ¬ g 3 3 := fun v34 => (H.o 3 3) v34 v34;
  splitP (g 3 0) (fun v31 => case44x37 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 v31) (fun u31 =>
  splitP (g 2 0) (fun v21 =>
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  splitP (g 3 1) (fun v32 =>
  let u14 : ¬ g 1 3 := fun v14 => (H.o 1 3) v14 v32;
  splitP (g 0 3) (fun v4 => case44x41 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u12 u22 u23 u33 u34 u31 v21 u3 v32 u14 v4) (fun u4 => case44x44 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u33 u34 u31 v21 u3 v32 u14 u4)) (fun u32 => case44x46 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u33 u34 u31 u32)) (fun u21 => case44x48 H v105 v46 v57 v68 v118 v2 v13 v24 u1 u11 u33 u34 u31 u21))

-- Ear of size 5, longest remaining path of size 4.
private theorem case54x1 (H : Rules 5 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (v32 : g 3 1) (u14 : ¬ g 1 3) (v3 : g 0 2) (u21 : ¬ g 2 0) (u41 : ¬ g 4 0) (u51 : ¬ g 5 0) (u61 : ¬ g 6 0) : False :=
  splitP (g 7 0) (fun v71 =>
  let u112 : ¬ f 1 := fun v112 => (H.a [4,5,6,7,0,2,3,1] (by decide)) v105 v46 v57 v68 v71 v3 v24 v32 v112;
  let u15 : ¬ g 1 4 := fun v15 => (H.c [4,5,6,7,0,2,3,1] (by decide)) v46 v57 v68 v71 v3 v24 v32 v15;
  let u16 : ¬ g 1 5 := fun v16 => (H.c [5,6,7,0,2,3,1] (by decide)) v57 v68 v71 v3 v24 v32 v16;
  let u19 : ¬ g 1 8 := fun v19 => (H.a [4,5,6,7,0,2,3,1,8] (by decide)) v105 v46 v57 v68 v71 v3 v24 v32 v19 v119;
  let v17 : g 1 6 := bc (fun u17 => (H.d [0,2,3,1] [] 1 [2,7] [] (by decide)) v3 v24 v32 u112 u11 u12 u14 u15 u16 u17 u19);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,2,3,1,6,7,8] (by decide)) v101 v3 v24 v32 v17 v68 v79 v119;
  let u81 : ¬ g 8 0 := fun v81 => (H.c [6,7,8,0,2,3,1] (by decide)) v68 v79 v81 v3 v24 v32 v17;
  (H.d [0,2,3,1] [] 0 [3,7] [] (by decide)) v3 v24 v32 u101 u1 u11 u21 u41 u51 u61 u81) (fun u71 =>
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [3,8] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u51 u61 u71);
  let u112 : ¬ f 1 := fun v112 => (H.j [0,1] (by decide)) v101 v2 v112;
  let u15 : ¬ g 1 4 := fun v15 => (H.a [0,2,3,1,4,5,6,7,8] (by decide)) v101 v3 v24 v32 v15 v46 v57 v68 v79 v119;
  let u16 : ¬ g 1 5 := fun v16 => (H.a [0,2,3,1,5,6,7,8] (by decide)) v101 v3 v24 v32 v16 v57 v68 v79 v119;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [0,2,3,1,6,7,8] (by decide)) v101 v3 v24 v32 v17 v68 v79 v119;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [0,2,3,1,7,8] (by decide)) v101 v3 v24 v32 v18 v79 v119;
  (H.d [0,2,3,1] [] 1 [2,8] [] (by decide)) v3 v24 v32 u112 u11 u12 u14 u15 u16 u17 u18)

private theorem case54x2 (H : Rules 5 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (v32 : g 3 1) (u14 : ¬ g 1 3) (v3 : g 0 2) (u21 : ¬ g 2 0) (u41 : ¬ g 4 0) : False :=
  splitP (g 5 0) (fun v51 =>
  let u112 : ¬ f 1 := fun v112 => (H.a [4,5,0,2,3,1] (by decide)) v105 v46 v51 v3 v24 v32 v112;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,5,0,2,3,1,6,7,8] (by decide)) v105 v46 v51 v3 v24 v32 v17 v68 v79 v119;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [4,5,0,2,3,1,7,8] (by decide)) v105 v46 v51 v3 v24 v32 v18 v79 v119;
  let u19 : ¬ g 1 8 := fun v19 => (H.a [4,5,0,2,3,1,8] (by decide)) v105 v46 v51 v3 v24 v32 v19 v119;
  let v15 : g 1 4 := bc (fun u15 => (H.d [0,2,3,1] [] 1 [2,5] [] (by decide)) v3 v24 v32 u112 u11 u12 u14 u15 u17 u18 u19);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,2,3,1,4,5,6,7,8] (by decide)) v101 v3 v24 v32 v15 v46 v57 v68 v79 v119;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [4,5,6,0,2,3,1] (by decide)) v46 v57 v61 v3 v24 v32 v15;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [4,5,6,7,0,2,3,1] (by decide)) v46 v57 v68 v71 v3 v24 v32 v15;
  let u81 : ¬ g 8 0 := fun v81 => (H.c [4,5,6,7,8,0,2,3,1] (by decide)) v46 v57 v68 v79 v81 v3 v24 v32 v15;
  (H.d [0,2,3,1] [] 0 [3,5] [] (by decide)) v3 v24 v32 u101 u1 u11 u21 u41 u61 u71 u81) (fun u51 =>
  splitP (g 6 0) (fun v61 =>
  let u112 : ¬ f 1 := fun v112 => (H.a [4,5,6,0,2,3,1] (by decide)) v105 v46 v57 v61 v3 v24 v32 v112;
  let u15 : ¬ g 1 4 := fun v15 => (H.c [4,5,6,0,2,3,1] (by decide)) v46 v57 v61 v3 v24 v32 v15;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [4,5,6,0,2,3,1,7,8] (by decide)) v105 v46 v57 v61 v3 v24 v32 v18 v79 v119;
  let u19 : ¬ g 1 8 := fun v19 => (H.a [4,5,6,0,2,3,1,8] (by decide)) v105 v46 v57 v61 v3 v24 v32 v19 v119;
  let v16 : g 1 5 := bc (fun u16 => (H.d [0,2,3,1] [] 1 [2,6] [] (by decide)) v3 v24 v32 u112 u11 u12 u14 u15 u16 u18 u19);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,2,3,1,5,6,7,8] (by decide)) v101 v3 v24 v32 v16 v57 v68 v79 v119;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [5,6,7,0,2,3,1] (by decide)) v57 v68 v71 v3 v24 v32 v16;
  let u81 : ¬ g 8 0 := fun v81 => (H.c [5,6,7,8,0,2,3,1] (by decide)) v57 v68 v79 v81 v3 v24 v32 v16;
  (H.d [0,2,3,1] [] 0 [3,6] [] (by decide)) v3 v24 v32 u101 u1 u11 u21 u41 u51 u71 u81) (fun u61 => case54x1 H v105 v46 v57 v68 v79 v119 v2 v13 v24 u1 u11 u12 v32 u14 v3 u21 u41 u51 u61))

private theorem case54x3 (H : Rules 5 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (v32 : g 3 1) (u14 : ¬ g 1 3) (v3 : g 0 2) : False :=
  let u21 : ¬ g 2 0 := fun v21 => (H.o 0 2) v3 v21;
  splitP (g 4 0) (fun v41 =>
  let u16 : ¬ g 1 5 := fun v16 => (H.a [4,0,2,3,1,5,6,7,8] (by decide)) v105 v41 v3 v24 v32 v16 v57 v68 v79 v119;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,0,2,3,1,6,7,8] (by decide)) v105 v41 v3 v24 v32 v17 v68 v79 v119;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [4,0,2,3,1,7,8] (by decide)) v105 v41 v3 v24 v32 v18 v79 v119;
  let u19 : ¬ g 1 8 := fun v19 => (H.a [4,0,2,3,1,8] (by decide)) v105 v41 v3 v24 v32 v19 v119;
  let v112 : f 1 := bc (fun u112 => (H.d [0,2,3,1] [] 1 [2,4] [] (by decide)) v3 v24 v32 u112 u11 u12 u14 u16 u17 u18 u19);
  let u101 : ¬ e 0 := fun v101 => (H.j [0,1] (by decide)) v101 v2 v112;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,2,3,1] (by decide)) v105 v46 v51 v3 v24 v32 v112;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,2,3,1] (by decide)) v105 v46 v57 v61 v3 v24 v32 v112;
  let u71 : ¬ g 7 0 := fun v71 => (H.a [4,5,6,7,0,2,3,1] (by decide)) v105 v46 v57 v68 v71 v3 v24 v32 v112;
  let u81 : ¬ g 8 0 := fun v81 => (H.a [4,5,6,7,8,0,2,3,1] (by decide)) v105 v46 v57 v68 v79 v81 v3 v24 v32 v112;
  (H.d [0,2,3,1] [] 0 [3,4] [] (by decide)) v3 v24 v32 u101 u1 u11 u21 u51 u61 u71 u81) (fun u41 => case54x2 H v105 v46 v57 v68 v79 v119 v2 v13 v24 u1 u11 u12 v32 u14 v3 u21 u41)

private theorem case54x4 (H : Rules 5 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v24 : g 2 3) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (v31 : g 3 0) (v32 : g 3 1) (u14 : ¬ g 1 3) (u3 : ¬ g 0 2) (u43 : ¬ g 4 2) (u53 : ¬ g 5 2) (u63 : ¬ g 6 2) : False :=
  splitP (g 7 2) (fun v73 =>
  let u112 : ¬ f 1 := fun v112 => (H.a [4,5,6,7,2,3,0,1] (by decide)) v105 v46 v57 v68 v73 v24 v31 v2 v112;
  let u15 : ¬ g 1 4 := fun v15 => (H.c [4,5,6,7,2,3,0,1] (by decide)) v46 v57 v68 v73 v24 v31 v2 v15;
  let u16 : ¬ g 1 5 := fun v16 => (H.c [5,6,7,2,3,0,1] (by decide)) v57 v68 v73 v24 v31 v2 v16;
  let u19 : ¬ g 1 8 := fun v19 => (H.a [4,5,6,7,2,3,0,1,8] (by decide)) v105 v46 v57 v68 v73 v24 v31 v2 v19 v119;
  let v17 : g 1 6 := bc (fun u17 => (H.d [2,3,0,1] [] 1 [2,7] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u15 u16 u17 u19);
  let u103 : ¬ e 2 := fun v103 => (H.a [2,3,0,1,6,7,8] (by decide)) v103 v24 v31 v2 v17 v68 v79 v119;
  let u83 : ¬ g 8 2 := fun v83 => (H.c [6,7,8,2,3,0,1] (by decide)) v68 v79 v83 v24 v31 v2 v17;
  (H.d [2,3,0,1] [] 0 [1,7] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u43 u53 u63 u83) (fun u73 =>
  let v103 : e 2 := bc (fun u103 => (H.d [2,3,0,1] [] 0 [1,8] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u43 u53 u63 u73);
  let u112 : ¬ f 1 := fun v112 => (H.j [2,3,1] (by decide)) v103 v24 v32 v112;
  let u15 : ¬ g 1 4 := fun v15 => (H.a [2,3,0,1,4,5,6,7,8] (by decide)) v103 v24 v31 v2 v15 v46 v57 v68 v79 v119;
  let u16 : ¬ g 1 5 := fun v16 => (H.a [2,3,0,1,5,6,7,8] (by decide)) v103 v24 v31 v2 v16 v57 v68 v79 v119;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [2,3,0,1,6,7,8] (by decide)) v103 v24 v31 v2 v17 v68 v79 v119;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [2,3,0,1,7,8] (by decide)) v103 v24 v31 v2 v18 v79 v119;
  (H.d [2,3,0,1] [] 1 [2,8] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u15 u16 u17 u18)

private theorem case54x5 (H : Rules 5 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v24 : g 2 3) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (v31 : g 3 0) (v32 : g 3 1) (u14 : ¬ g 1 3) (u3 : ¬ g 0 2) (u43 : ¬ g 4 2) : False :=
  splitP (g 5 2) (fun v53 =>
  let u112 : ¬ f 1 := fun v112 => (H.a [4,5,2,3,0,1] (by decide)) v105 v46 v53 v24 v31 v2 v112;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,5,2,3,0,1,6,7,8] (by decide)) v105 v46 v53 v24 v31 v2 v17 v68 v79 v119;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [4,5,2,3,0,1,7,8] (by decide)) v105 v46 v53 v24 v31 v2 v18 v79 v119;
  let u19 : ¬ g 1 8 := fun v19 => (H.a [4,5,2,3,0,1,8] (by decide)) v105 v46 v53 v24 v31 v2 v19 v119;
  let v15 : g 1 4 := bc (fun u15 => (H.d [2,3,0,1] [] 1 [2,5] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u15 u17 u18 u19);
  let u103 : ¬ e 2 := fun v103 => (H.a [2,3,0,1,4,5,6,7,8] (by decide)) v103 v24 v31 v2 v15 v46 v57 v68 v79 v119;
  let u63 : ¬ g 6 2 := fun v63 => (H.c [4,5,6,2,3,0,1] (by decide)) v46 v57 v63 v24 v31 v2 v15;
  let u73 : ¬ g 7 2 := fun v73 => (H.c [4,5,6,7,2,3,0,1] (by decide)) v46 v57 v68 v73 v24 v31 v2 v15;
  let u83 : ¬ g 8 2 := fun v83 => (H.c [4,5,6,7,8,2,3,0,1] (by decide)) v46 v57 v68 v79 v83 v24 v31 v2 v15;
  (H.d [2,3,0,1] [] 0 [1,5] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u43 u63 u73 u83) (fun u53 =>
  splitP (g 6 2) (fun v63 =>
  let u112 : ¬ f 1 := fun v112 => (H.a [4,5,6,2,3,0,1] (by decide)) v105 v46 v57 v63 v24 v31 v2 v112;
  let u15 : ¬ g 1 4 := fun v15 => (H.c [4,5,6,2,3,0,1] (by decide)) v46 v57 v63 v24 v31 v2 v15;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [4,5,6,2,3,0,1,7,8] (by decide)) v105 v46 v57 v63 v24 v31 v2 v18 v79 v119;
  let u19 : ¬ g 1 8 := fun v19 => (H.a [4,5,6,2,3,0,1,8] (by decide)) v105 v46 v57 v63 v24 v31 v2 v19 v119;
  let v16 : g 1 5 := bc (fun u16 => (H.d [2,3,0,1] [] 1 [2,6] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u15 u16 u18 u19);
  let u103 : ¬ e 2 := fun v103 => (H.a [2,3,0,1,5,6,7,8] (by decide)) v103 v24 v31 v2 v16 v57 v68 v79 v119;
  let u73 : ¬ g 7 2 := fun v73 => (H.c [5,6,7,2,3,0,1] (by decide)) v57 v68 v73 v24 v31 v2 v16;
  let u83 : ¬ g 8 2 := fun v83 => (H.c [5,6,7,8,2,3,0,1] (by decide)) v57 v68 v79 v83 v24 v31 v2 v16;
  (H.d [2,3,0,1] [] 0 [1,6] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u43 u53 u73 u83) (fun u63 => case54x4 H v105 v46 v57 v68 v79 v119 v2 v24 u11 u12 u23 u33 v31 v32 u14 u3 u43 u53 u63))

private theorem case54x6 (H : Rules 5 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v24 : g 2 3) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u23 : ¬ g 2 2) (u33 : ¬ g 3 2) (v31 : g 3 0) (v32 : g 3 1) (u14 : ¬ g 1 3) (u3 : ¬ g 0 2) : False :=
  splitP (g 4 2) (fun v43 =>
  let u16 : ¬ g 1 5 := fun v16 => (H.a [4,2,3,0,1,5,6,7,8] (by decide)) v105 v43 v24 v31 v2 v16 v57 v68 v79 v119;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [4,2,3,0,1,6,7,8] (by decide)) v105 v43 v24 v31 v2 v17 v68 v79 v119;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [4,2,3,0,1,7,8] (by decide)) v105 v43 v24 v31 v2 v18 v79 v119;
  let u19 : ¬ g 1 8 := fun v19 => (H.a [4,2,3,0,1,8] (by decide)) v105 v43 v24 v31 v2 v19 v119;
  let v112 : f 1 := bc (fun u112 => (H.d [2,3,0,1] [] 1 [2,4] [] (by decide)) v24 v31 v2 u112 u11 u12 u14 u16 u17 u18 u19);
  let u103 : ¬ e 2 := fun v103 => (H.j [2,3,1] (by decide)) v103 v24 v32 v112;
  let u53 : ¬ g 5 2 := fun v53 => (H.a [4,5,2,3,0,1] (by decide)) v105 v46 v53 v24 v31 v2 v112;
  let u63 : ¬ g 6 2 := fun v63 => (H.a [4,5,6,2,3,0,1] (by decide)) v105 v46 v57 v63 v24 v31 v2 v112;
  let u73 : ¬ g 7 2 := fun v73 => (H.a [4,5,6,7,2,3,0,1] (by decide)) v105 v46 v57 v68 v73 v24 v31 v2 v112;
  let u83 : ¬ g 8 2 := fun v83 => (H.a [4,5,6,7,8,2,3,0,1] (by decide)) v105 v46 v57 v68 v79 v83 v24 v31 v2 v112;
  (H.d [2,3,0,1] [] 0 [1,4] [] (by decide)) v24 v31 v2 u103 u3 u23 u33 u53 u63 u73 u83) (fun u43 => case54x5 H v105 v46 v57 v68 v79 v119 v2 v24 u11 u12 u23 u33 v31 v32 u14 u3 u43)

private theorem case54x7 (H : Rules 5 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u32 : ¬ g 3 1) (v3 : g 0 2) (u21 : ¬ g 2 0) (u41 : ¬ g 4 0) (u51 : ¬ g 5 0) (u61 : ¬ g 6 0) : False :=
  splitP (g 7 0) (fun v71 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,6,7,0,1,2,3] (by decide)) v105 v46 v57 v68 v71 v2 v13 v24 v114;
  let u35 : ¬ g 3 4 := fun v35 => (H.c [4,5,6,7,0,1,2,3] (by decide)) v46 v57 v68 v71 v2 v13 v24 v35;
  let u36 : ¬ g 3 5 := fun v36 => (H.c [5,6,7,0,1,2,3] (by decide)) v57 v68 v71 v2 v13 v24 v36;
  let u39 : ¬ g 3 8 := fun v39 => (H.a [4,5,6,7,0,1,2,3,8] (by decide)) v105 v46 v57 v68 v71 v2 v13 v24 v39 v119;
  let v37 : g 3 6 := bc (fun u37 => (H.d [0,1,2,3] [] 1 [0,7] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u36 u37 u39);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,6,7,8] (by decide)) v101 v2 v13 v24 v37 v68 v79 v119;
  let u81 : ¬ g 8 0 := fun v81 => (H.c [6,7,8,0,1,2,3] (by decide)) v68 v79 v81 v2 v13 v24 v37;
  (H.d [0,1,2,3] [] 0 [3,7] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u51 u61 u81) (fun u71 =>
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [3,8] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u51 u61 u71);
  let u114 : ¬ f 3 := fun v114 => (H.j [0,2,3] (by decide)) v101 v3 v24 v114;
  let u35 : ¬ g 3 4 := fun v35 => (H.a [0,1,2,3,4,5,6,7,8] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v79 v119;
  let u36 : ¬ g 3 5 := fun v36 => (H.a [0,1,2,3,5,6,7,8] (by decide)) v101 v2 v13 v24 v36 v57 v68 v79 v119;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [0,1,2,3,6,7,8] (by decide)) v101 v2 v13 v24 v37 v68 v79 v119;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [0,1,2,3,7,8] (by decide)) v101 v2 v13 v24 v38 v79 v119;
  (H.d [0,1,2,3] [] 1 [0,8] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u36 u37 u38)

private theorem case54x8 (H : Rules 5 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u32 : ¬ g 3 1) (v3 : g 0 2) (u21 : ¬ g 2 0) (u41 : ¬ g 4 0) : False :=
  splitP (g 5 0) (fun v51 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,5,0,1,2,3,6,7,8] (by decide)) v105 v46 v51 v2 v13 v24 v37 v68 v79 v119;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,5,0,1,2,3,7,8] (by decide)) v105 v46 v51 v2 v13 v24 v38 v79 v119;
  let u39 : ¬ g 3 8 := fun v39 => (H.a [4,5,0,1,2,3,8] (by decide)) v105 v46 v51 v2 v13 v24 v39 v119;
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [0,5] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u37 u38 u39);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6,7,8] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v79 v119;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [4,5,6,7,0,1,2,3] (by decide)) v46 v57 v68 v71 v2 v13 v24 v35;
  let u81 : ¬ g 8 0 := fun v81 => (H.c [4,5,6,7,8,0,1,2,3] (by decide)) v46 v57 v68 v79 v81 v2 v13 v24 v35;
  (H.d [0,1,2,3] [] 0 [3,5] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u61 u71 u81) (fun u51 =>
  splitP (g 6 0) (fun v61 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  let u35 : ¬ g 3 4 := fun v35 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,5,6,0,1,2,3,7,8] (by decide)) v105 v46 v57 v61 v2 v13 v24 v38 v79 v119;
  let u39 : ¬ g 3 8 := fun v39 => (H.a [4,5,6,0,1,2,3,8] (by decide)) v105 v46 v57 v61 v2 v13 v24 v39 v119;
  let v36 : g 3 5 := bc (fun u36 => (H.d [0,1,2,3] [] 1 [0,6] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u36 u38 u39);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,5,6,7,8] (by decide)) v101 v2 v13 v24 v36 v57 v68 v79 v119;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [5,6,7,0,1,2,3] (by decide)) v57 v68 v71 v2 v13 v24 v36;
  let u81 : ¬ g 8 0 := fun v81 => (H.c [5,6,7,8,0,1,2,3] (by decide)) v57 v68 v79 v81 v2 v13 v24 v36;
  (H.d [0,1,2,3] [] 0 [3,6] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u51 u71 u81) (fun u61 => case54x7 H v105 v46 v57 v68 v79 v119 v2 v13 v24 u1 u11 u33 u34 u32 v3 u21 u41 u51 u61))

private theorem case54x9 (H : Rules 5 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u32 : ¬ g 3 1) (v3 : g 0 2) : False :=
  let u21 : ¬ g 2 0 := fun v21 => (H.o 0 2) v3 v21;
  splitP (g 4 0) (fun v41 =>
  let u36 : ¬ g 3 5 := fun v36 => (H.a [4,0,1,2,3,5,6,7,8] (by decide)) v105 v41 v2 v13 v24 v36 v57 v68 v79 v119;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,0,1,2,3,6,7,8] (by decide)) v105 v41 v2 v13 v24 v37 v68 v79 v119;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,0,1,2,3,7,8] (by decide)) v105 v41 v2 v13 v24 v38 v79 v119;
  let u39 : ¬ g 3 8 := fun v39 => (H.a [4,0,1,2,3,8] (by decide)) v105 v41 v2 v13 v24 v39 v119;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [0,4] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u36 u37 u38 u39);
  let u101 : ¬ e 0 := fun v101 => (H.j [0,2,3] (by decide)) v101 v3 v24 v114;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  let u71 : ¬ g 7 0 := fun v71 => (H.a [4,5,6,7,0,1,2,3] (by decide)) v105 v46 v57 v68 v71 v2 v13 v24 v114;
  let u81 : ¬ g 8 0 := fun v81 => (H.a [4,5,6,7,8,0,1,2,3] (by decide)) v105 v46 v57 v68 v79 v81 v2 v13 v24 v114;
  (H.d [0,1,2,3] [] 0 [3,4] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u51 u61 u71 u81) (fun u41 => case54x8 H v105 v46 v57 v68 v79 v119 v2 v13 v24 u1 u11 u33 u34 u32 v3 u21 u41)

private theorem case54x10 (H : Rules 5 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (v31 : g 3 0) (u4 : ¬ g 0 3) (u32 : ¬ g 3 1) (u3 : ¬ g 0 2) (v21 : g 2 0) (u42 : ¬ g 4 1) (u52 : ¬ g 5 1) (u62 : ¬ g 6 1) : False :=
  splitP (g 7 1) (fun v72 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [4,5,6,7,1,2,3,0] (by decide)) v105 v46 v57 v68 v72 v13 v24 v31 v111;
  let u5 : ¬ g 0 4 := fun v5 => (H.c [4,5,6,7,1,2,3,0] (by decide)) v46 v57 v68 v72 v13 v24 v31 v5;
  let u6 : ¬ g 0 5 := fun v6 => (H.c [5,6,7,1,2,3,0] (by decide)) v57 v68 v72 v13 v24 v31 v6;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [4,5,6,7,1,2,3,0,8] (by decide)) v105 v46 v57 v68 v72 v13 v24 v31 v9 v119;
  let v7 : g 0 6 := bc (fun u7 => (H.d [1,2,3,0] [] 1 [1,7] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u5 u6 u7 u9);
  let u102 : ¬ e 1 := fun v102 => (H.a [1,2,3,0,6,7,8] (by decide)) v102 v13 v24 v31 v7 v68 v79 v119;
  let u82 : ¬ g 8 1 := fun v82 => (H.c [6,7,8,1,2,3,0] (by decide)) v68 v79 v82 v13 v24 v31 v7;
  (H.d [1,2,3,0] [] 0 [0,7] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42 u52 u62 u82) (fun u72 =>
  let v102 : e 1 := bc (fun u102 => (H.d [1,2,3,0] [] 0 [0,8] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42 u52 u62 u72);
  let u111 : ¬ f 0 := fun v111 => (H.j [1,2,0] (by decide)) v102 v13 v21 v111;
  let u5 : ¬ g 0 4 := fun v5 => (H.a [1,2,3,0,4,5,6,7,8] (by decide)) v102 v13 v24 v31 v5 v46 v57 v68 v79 v119;
  let u6 : ¬ g 0 5 := fun v6 => (H.a [1,2,3,0,5,6,7,8] (by decide)) v102 v13 v24 v31 v6 v57 v68 v79 v119;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [1,2,3,0,6,7,8] (by decide)) v102 v13 v24 v31 v7 v68 v79 v119;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [1,2,3,0,7,8] (by decide)) v102 v13 v24 v31 v8 v79 v119;
  (H.d [1,2,3,0] [] 1 [1,8] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u5 u6 u7 u8)

private theorem case54x11 (H : Rules 5 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (v31 : g 3 0) (u4 : ¬ g 0 3) (u32 : ¬ g 3 1) (u3 : ¬ g 0 2) (v21 : g 2 0) (u42 : ¬ g 4 1) : False :=
  splitP (g 5 1) (fun v52 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [4,5,1,2,3,0] (by decide)) v105 v46 v52 v13 v24 v31 v111;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [4,5,1,2,3,0,6,7,8] (by decide)) v105 v46 v52 v13 v24 v31 v7 v68 v79 v119;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [4,5,1,2,3,0,7,8] (by decide)) v105 v46 v52 v13 v24 v31 v8 v79 v119;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [4,5,1,2,3,0,8] (by decide)) v105 v46 v52 v13 v24 v31 v9 v119;
  let v5 : g 0 4 := bc (fun u5 => (H.d [1,2,3,0] [] 1 [1,5] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u5 u7 u8 u9);
  let u102 : ¬ e 1 := fun v102 => (H.a [1,2,3,0,4,5,6,7,8] (by decide)) v102 v13 v24 v31 v5 v46 v57 v68 v79 v119;
  let u62 : ¬ g 6 1 := fun v62 => (H.c [4,5,6,1,2,3,0] (by decide)) v46 v57 v62 v13 v24 v31 v5;
  let u72 : ¬ g 7 1 := fun v72 => (H.c [4,5,6,7,1,2,3,0] (by decide)) v46 v57 v68 v72 v13 v24 v31 v5;
  let u82 : ¬ g 8 1 := fun v82 => (H.c [4,5,6,7,8,1,2,3,0] (by decide)) v46 v57 v68 v79 v82 v13 v24 v31 v5;
  (H.d [1,2,3,0] [] 0 [0,5] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42 u62 u72 u82) (fun u52 =>
  splitP (g 6 1) (fun v62 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [4,5,6,1,2,3,0] (by decide)) v105 v46 v57 v62 v13 v24 v31 v111;
  let u5 : ¬ g 0 4 := fun v5 => (H.c [4,5,6,1,2,3,0] (by decide)) v46 v57 v62 v13 v24 v31 v5;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [4,5,6,1,2,3,0,7,8] (by decide)) v105 v46 v57 v62 v13 v24 v31 v8 v79 v119;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [4,5,6,1,2,3,0,8] (by decide)) v105 v46 v57 v62 v13 v24 v31 v9 v119;
  let v6 : g 0 5 := bc (fun u6 => (H.d [1,2,3,0] [] 1 [1,6] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u5 u6 u8 u9);
  let u102 : ¬ e 1 := fun v102 => (H.a [1,2,3,0,5,6,7,8] (by decide)) v102 v13 v24 v31 v6 v57 v68 v79 v119;
  let u72 : ¬ g 7 1 := fun v72 => (H.c [5,6,7,1,2,3,0] (by decide)) v57 v68 v72 v13 v24 v31 v6;
  let u82 : ¬ g 8 1 := fun v82 => (H.c [5,6,7,8,1,2,3,0] (by decide)) v57 v68 v79 v82 v13 v24 v31 v6;
  (H.d [1,2,3,0] [] 0 [0,6] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u42 u52 u72 u82) (fun u62 => case54x10 H v105 v46 v57 v68 v79 v119 v13 v24 u1 u12 u22 v31 u4 u32 u3 v21 u42 u52 u62))

private theorem case54x12 (H : Rules 5 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (v31 : g 3 0) (u4 : ¬ g 0 3) (u32 : ¬ g 3 1) (u3 : ¬ g 0 2) (v21 : g 2 0) : False :=
  splitP (g 4 1) (fun v42 =>
  let u6 : ¬ g 0 5 := fun v6 => (H.a [4,1,2,3,0,5,6,7,8] (by decide)) v105 v42 v13 v24 v31 v6 v57 v68 v79 v119;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [4,1,2,3,0,6,7,8] (by decide)) v105 v42 v13 v24 v31 v7 v68 v79 v119;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [4,1,2,3,0,7,8] (by decide)) v105 v42 v13 v24 v31 v8 v79 v119;
  let u9 : ¬ g 0 8 := fun v9 => (H.a [4,1,2,3,0,8] (by decide)) v105 v42 v13 v24 v31 v9 v119;
  let v111 : f 0 := bc (fun u111 => (H.d [1,2,3,0] [] 1 [1,4] [] (by decide)) v13 v24 v31 u111 u1 u3 u4 u6 u7 u8 u9);
  let u102 : ¬ e 1 := fun v102 => (H.j [1,2,0] (by decide)) v102 v13 v21 v111;
  let u52 : ¬ g 5 1 := fun v52 => (H.a [4,5,1,2,3,0] (by decide)) v105 v46 v52 v13 v24 v31 v111;
  let u62 : ¬ g 6 1 := fun v62 => (H.a [4,5,6,1,2,3,0] (by decide)) v105 v46 v57 v62 v13 v24 v31 v111;
  let u72 : ¬ g 7 1 := fun v72 => (H.a [4,5,6,7,1,2,3,0] (by decide)) v105 v46 v57 v68 v72 v13 v24 v31 v111;
  let u82 : ¬ g 8 1 := fun v82 => (H.a [4,5,6,7,8,1,2,3,0] (by decide)) v105 v46 v57 v68 v79 v82 v13 v24 v31 v111;
  (H.d [1,2,3,0] [] 0 [0,4] [] (by decide)) v13 v24 v31 u102 u12 u22 u32 u52 u62 u72 u82) (fun u42 => case54x11 H v105 v46 v57 v68 v79 v119 v13 v24 u1 u12 u22 v31 u4 u32 u3 v21 u42)

private theorem case54x13 (H : Rules 5 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u32 : ¬ g 3 1) (u21 : ¬ g 2 0) (u41 : ¬ g 4 0) (u51 : ¬ g 5 0) (u61 : ¬ g 6 0) : False :=
  splitP (g 7 0) (fun v71 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,6,7,0,1,2,3] (by decide)) v105 v46 v57 v68 v71 v2 v13 v24 v114;
  let u35 : ¬ g 3 4 := fun v35 => (H.c [4,5,6,7,0,1,2,3] (by decide)) v46 v57 v68 v71 v2 v13 v24 v35;
  let u36 : ¬ g 3 5 := fun v36 => (H.c [5,6,7,0,1,2,3] (by decide)) v57 v68 v71 v2 v13 v24 v36;
  let u39 : ¬ g 3 8 := fun v39 => (H.a [4,5,6,7,0,1,2,3,8] (by decide)) v105 v46 v57 v68 v71 v2 v13 v24 v39 v119;
  let v37 : g 3 6 := bc (fun u37 => (H.d [0,1,2,3] [] 1 [0,7] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u36 u37 u39);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,6,7,8] (by decide)) v101 v2 v13 v24 v37 v68 v79 v119;
  let u81 : ¬ g 8 0 := fun v81 => (H.c [6,7,8,0,1,2,3] (by decide)) v68 v79 v81 v2 v13 v24 v37;
  (H.d [0,1,2,3] [] 0 [3,7] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u51 u61 u81) (fun u71 =>
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [3,8] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u51 u61 u71);
  let u114 : ¬ f 3 := fun v114 => (H.j [0,1,2,3] (by decide)) v101 v2 v13 v24 v114;
  let u35 : ¬ g 3 4 := fun v35 => (H.a [0,1,2,3,4,5,6,7,8] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v79 v119;
  let u36 : ¬ g 3 5 := fun v36 => (H.a [0,1,2,3,5,6,7,8] (by decide)) v101 v2 v13 v24 v36 v57 v68 v79 v119;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [0,1,2,3,6,7,8] (by decide)) v101 v2 v13 v24 v37 v68 v79 v119;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [0,1,2,3,7,8] (by decide)) v101 v2 v13 v24 v38 v79 v119;
  (H.d [0,1,2,3] [] 1 [0,8] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u36 u37 u38)

private theorem case54x14 (H : Rules 5 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u32 : ¬ g 3 1) (u21 : ¬ g 2 0) (u41 : ¬ g 4 0) : False :=
  splitP (g 5 0) (fun v51 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,5,0,1,2,3,6,7,8] (by decide)) v105 v46 v51 v2 v13 v24 v37 v68 v79 v119;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,5,0,1,2,3,7,8] (by decide)) v105 v46 v51 v2 v13 v24 v38 v79 v119;
  let u39 : ¬ g 3 8 := fun v39 => (H.a [4,5,0,1,2,3,8] (by decide)) v105 v46 v51 v2 v13 v24 v39 v119;
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [0,5] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u37 u38 u39);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6,7,8] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v79 v119;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [4,5,6,7,0,1,2,3] (by decide)) v46 v57 v68 v71 v2 v13 v24 v35;
  let u81 : ¬ g 8 0 := fun v81 => (H.c [4,5,6,7,8,0,1,2,3] (by decide)) v46 v57 v68 v79 v81 v2 v13 v24 v35;
  (H.d [0,1,2,3] [] 0 [3,5] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u61 u71 u81) (fun u51 =>
  splitP (g 6 0) (fun v61 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  let u35 : ¬ g 3 4 := fun v35 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,5,6,0,1,2,3,7,8] (by decide)) v105 v46 v57 v61 v2 v13 v24 v38 v79 v119;
  let u39 : ¬ g 3 8 := fun v39 => (H.a [4,5,6,0,1,2,3,8] (by decide)) v105 v46 v57 v61 v2 v13 v24 v39 v119;
  let v36 : g 3 5 := bc (fun u36 => (H.d [0,1,2,3] [] 1 [0,6] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u35 u36 u38 u39);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,5,6,7,8] (by decide)) v101 v2 v13 v24 v36 v57 v68 v79 v119;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [5,6,7,0,1,2,3] (by decide)) v57 v68 v71 v2 v13 v24 v36;
  let u81 : ¬ g 8 0 := fun v81 => (H.c [5,6,7,8,0,1,2,3] (by decide)) v57 v68 v79 v81 v2 v13 v24 v36;
  (H.d [0,1,2,3] [] 0 [3,6] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u41 u51 u71 u81) (fun u61 => case54x13 H v105 v46 v57 v68 v79 v119 v2 v13 v24 u1 u11 u33 u34 u32 u21 u41 u51 u61))

private theorem case54x15 (H : Rules 5 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u32 : ¬ g 3 1) (u21 : ¬ g 2 0) : False :=
  splitP (g 4 0) (fun v41 =>
  let u36 : ¬ g 3 5 := fun v36 => (H.a [4,0,1,2,3,5,6,7,8] (by decide)) v105 v41 v2 v13 v24 v36 v57 v68 v79 v119;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,0,1,2,3,6,7,8] (by decide)) v105 v41 v2 v13 v24 v37 v68 v79 v119;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,0,1,2,3,7,8] (by decide)) v105 v41 v2 v13 v24 v38 v79 v119;
  let u39 : ¬ g 3 8 := fun v39 => (H.a [4,0,1,2,3,8] (by decide)) v105 v41 v2 v13 v24 v39 v119;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [0,4] [] (by decide)) v2 v13 v24 u114 u32 u33 u34 u36 u37 u38 u39);
  let u101 : ¬ e 0 := fun v101 => (H.j [0,1,2,3] (by decide)) v101 v2 v13 v24 v114;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  let u71 : ¬ g 7 0 := fun v71 => (H.a [4,5,6,7,0,1,2,3] (by decide)) v105 v46 v57 v68 v71 v2 v13 v24 v114;
  let u81 : ¬ g 8 0 := fun v81 => (H.a [4,5,6,7,8,0,1,2,3] (by decide)) v105 v46 v57 v68 v79 v81 v2 v13 v24 v114;
  (H.d [0,1,2,3] [] 0 [3,4] [] (by decide)) v2 v13 v24 u101 u1 u11 u21 u51 u61 u71 u81) (fun u41 => case54x14 H v105 v46 v57 v68 v79 v119 v2 v13 v24 u1 u11 u33 u34 u32 u21 u41)

private theorem case54x16 (H : Rules 5 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u31 : ¬ g 3 0) (u41 : ¬ g 4 0) (u51 : ¬ g 5 0) (u61 : ¬ g 6 0) : False :=
  splitP (g 7 0) (fun v71 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,6,7,0,1,2,3] (by decide)) v105 v46 v57 v68 v71 v2 v13 v24 v114;
  let u35 : ¬ g 3 4 := fun v35 => (H.c [4,5,6,7,0,1,2,3] (by decide)) v46 v57 v68 v71 v2 v13 v24 v35;
  let u36 : ¬ g 3 5 := fun v36 => (H.c [5,6,7,0,1,2,3] (by decide)) v57 v68 v71 v2 v13 v24 v36;
  let u39 : ¬ g 3 8 := fun v39 => (H.a [4,5,6,7,0,1,2,3,8] (by decide)) v105 v46 v57 v68 v71 v2 v13 v24 v39 v119;
  let v37 : g 3 6 := bc (fun u37 => (H.d [0,1,2,3] [] 1 [1,7] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u35 u36 u37 u39);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,6,7,8] (by decide)) v101 v2 v13 v24 v37 v68 v79 v119;
  let u81 : ¬ g 8 0 := fun v81 => (H.c [6,7,8,0,1,2,3] (by decide)) v68 v79 v81 v2 v13 v24 v37;
  (H.d [0,1,2,3] [] 0 [2,7] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u41 u51 u61 u81) (fun u71 =>
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2,3] [] 0 [2,8] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u41 u51 u61 u71);
  let u114 : ¬ f 3 := fun v114 => (H.j [0,1,2,3] (by decide)) v101 v2 v13 v24 v114;
  let u35 : ¬ g 3 4 := fun v35 => (H.a [0,1,2,3,4,5,6,7,8] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v79 v119;
  let u36 : ¬ g 3 5 := fun v36 => (H.a [0,1,2,3,5,6,7,8] (by decide)) v101 v2 v13 v24 v36 v57 v68 v79 v119;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [0,1,2,3,6,7,8] (by decide)) v101 v2 v13 v24 v37 v68 v79 v119;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [0,1,2,3,7,8] (by decide)) v101 v2 v13 v24 v38 v79 v119;
  (H.d [0,1,2,3] [] 1 [1,8] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u35 u36 u37 u38)

private theorem case54x17 (H : Rules 5 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u31 : ¬ g 3 0) (u41 : ¬ g 4 0) : False :=
  splitP (g 5 0) (fun v51 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,5,0,1,2,3,6,7,8] (by decide)) v105 v46 v51 v2 v13 v24 v37 v68 v79 v119;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,5,0,1,2,3,7,8] (by decide)) v105 v46 v51 v2 v13 v24 v38 v79 v119;
  let u39 : ¬ g 3 8 := fun v39 => (H.a [4,5,0,1,2,3,8] (by decide)) v105 v46 v51 v2 v13 v24 v39 v119;
  let v35 : g 3 4 := bc (fun u35 => (H.d [0,1,2,3] [] 1 [1,5] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u35 u37 u38 u39);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,4,5,6,7,8] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v79 v119;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [4,5,6,7,0,1,2,3] (by decide)) v46 v57 v68 v71 v2 v13 v24 v35;
  let u81 : ¬ g 8 0 := fun v81 => (H.c [4,5,6,7,8,0,1,2,3] (by decide)) v46 v57 v68 v79 v81 v2 v13 v24 v35;
  (H.d [0,1,2,3] [] 0 [2,5] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u41 u61 u71 u81) (fun u51 =>
  splitP (g 6 0) (fun v61 =>
  let u114 : ¬ f 3 := fun v114 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  let u35 : ¬ g 3 4 := fun v35 => (H.c [4,5,6,0,1,2,3] (by decide)) v46 v57 v61 v2 v13 v24 v35;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,5,6,0,1,2,3,7,8] (by decide)) v105 v46 v57 v61 v2 v13 v24 v38 v79 v119;
  let u39 : ¬ g 3 8 := fun v39 => (H.a [4,5,6,0,1,2,3,8] (by decide)) v105 v46 v57 v61 v2 v13 v24 v39 v119;
  let v36 : g 3 5 := bc (fun u36 => (H.d [0,1,2,3] [] 1 [1,6] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u35 u36 u38 u39);
  let u101 : ¬ e 0 := fun v101 => (H.a [0,1,2,3,5,6,7,8] (by decide)) v101 v2 v13 v24 v36 v57 v68 v79 v119;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [5,6,7,0,1,2,3] (by decide)) v57 v68 v71 v2 v13 v24 v36;
  let u81 : ¬ g 8 0 := fun v81 => (H.c [5,6,7,8,0,1,2,3] (by decide)) v57 v68 v79 v81 v2 v13 v24 v36;
  (H.d [0,1,2,3] [] 0 [2,6] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u41 u51 u71 u81) (fun u61 => case54x16 H v105 v46 v57 v68 v79 v119 v2 v13 v24 u1 u11 u33 u34 u31 u41 u51 u61))

private theorem case54x18 (H : Rules 5 4 1 g e f)
    (v105 : e 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v79 : g 7 8) (v119 : f 8) (v2 : g 0 1) (v13 : g 1 2) (v24 : g 2 3) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u33 : ¬ g 3 2) (u34 : ¬ g 3 3) (u31 : ¬ g 3 0) : False :=
  splitP (g 4 0) (fun v41 =>
  let u36 : ¬ g 3 5 := fun v36 => (H.a [4,0,1,2,3,5,6,7,8] (by decide)) v105 v41 v2 v13 v24 v36 v57 v68 v79 v119;
  let u37 : ¬ g 3 6 := fun v37 => (H.a [4,0,1,2,3,6,7,8] (by decide)) v105 v41 v2 v13 v24 v37 v68 v79 v119;
  let u38 : ¬ g 3 7 := fun v38 => (H.a [4,0,1,2,3,7,8] (by decide)) v105 v41 v2 v13 v24 v38 v79 v119;
  let u39 : ¬ g 3 8 := fun v39 => (H.a [4,0,1,2,3,8] (by decide)) v105 v41 v2 v13 v24 v39 v119;
  let v114 : f 3 := bc (fun u114 => (H.d [0,1,2,3] [] 1 [1,4] [] (by decide)) v2 v13 v24 u114 u31 u33 u34 u36 u37 u38 u39);
  let u101 : ¬ e 0 := fun v101 => (H.j [0,1,2,3] (by decide)) v101 v2 v13 v24 v114;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [4,5,0,1,2,3] (by decide)) v105 v46 v51 v2 v13 v24 v114;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [4,5,6,0,1,2,3] (by decide)) v105 v46 v57 v61 v2 v13 v24 v114;
  let u71 : ¬ g 7 0 := fun v71 => (H.a [4,5,6,7,0,1,2,3] (by decide)) v105 v46 v57 v68 v71 v2 v13 v24 v114;
  let u81 : ¬ g 8 0 := fun v81 => (H.a [4,5,6,7,8,0,1,2,3] (by decide)) v105 v46 v57 v68 v79 v81 v2 v13 v24 v114;
  (H.d [0,1,2,3] [] 0 [2,4] [] (by decide)) v2 v13 v24 u101 u1 u11 u31 u51 u61 u71 u81) (fun u41 => case54x17 H v105 v46 v57 v68 v79 v119 v2 v13 v24 u1 u11 u33 u34 u31 u41)

private theorem case54 (H : Rules 5 4 1 g e f) : Start 5 4 g e f :=
  fun v105 v46 v57 v68 v79 v119 v2 v13 v24 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  let u22 : ¬ g 2 1 := fun v22 => (H.o 1 2) v13 v22;
  let u23 : ¬ g 2 2 := fun v23 => (H.o 2 2) v23 v23;
  let u33 : ¬ g 3 2 := fun v33 => (H.o 2 3) v24 v33;
  let u34 : ¬ g 3 3 := fun v34 => (H.o 3 3) v34 v34;
  splitP (g 3 0) (fun v31 =>
  let u4 : ¬ g 0 3 := fun v4 => (H.o 0 3) v4 v31;
  splitP (g 3 1) (fun v32 =>
  let u14 : ¬ g 1 3 := fun v14 => (H.o 1 3) v14 v32;
  splitP (g 0 2) (fun v3 => case54x3 H v105 v46 v57 v68 v79 v119 v2 v13 v24 u1 u11 u12 v32 u14 v3) (fun u3 => case54x6 H v105 v46 v57 v68 v79 v119 v2 v24 u11 u12 u23 u33 v31 v32 u14 u3)) (fun u32 =>
  splitP (g 0 2) (fun v3 => case54x9 H v105 v46 v57 v68 v79 v119 v2 v13 v24 u1 u11 u33 u34 u32 v3) (fun u3 =>
  splitP (g 2 0) (fun v21 => case54x12 H v105 v46 v57 v68 v79 v119 v13 v24 u1 u12 u22 v31 u4 u32 u3 v21) (fun u21 => case54x15 H v105 v46 v57 v68 v79 v119 v2 v13 v24 u1 u11 u33 u34 u32 u21)))) (fun u31 => case54x18 H v105 v46 v57 v68 v79 v119 v2 v13 v24 u1 u11 u33 u34 u31)

-- Ear of size 2, longest remaining path of size 3.
private theorem case23 (H : Rules 2 3 2 g e f) : Start 2 3 g e f :=
  fun v104 v35 v115 v2 v13 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  let u22 : ¬ g 2 1 := fun v22 => (H.o 1 2) v13 v22;
  let u23 : ¬ g 2 2 := fun v23 => (H.o 2 2) v23 v23;
  splitP (e 0) (fun v101 =>
  let u113 : ¬ f 2 := fun v113 => (H.a [0,1,2] (by decide)) v101 v2 v13 v113;
  let u25 : ¬ g 2 4 := fun v25 => (H.a [0,1,2,4] (by decide)) v101 v2 v13 v25 v115;
  (H.d [0,1,2] [] 1 [0,3] [] (by decide)) v2 v13 u113 u22 u23 u25) (fun u101 =>
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1,2] [] 0 [2,4] [] (by decide)) v2 v13 u101 u1 u11 u31);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2] [] 0 [3,4] [] (by decide)) v2 v13 u101 u1 u11 u21);
  let u5 : ¬ g 0 4 := fun v5 => (H.a [3,0,4] (by decide)) v104 v31 v5 v115;
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  let u4 : ¬ g 0 3 := fun v4 => (H.o 0 3) v4 v31;
  let v111 : f 0 := bc (fun u111 => (H.d [1,2,0] [] 1 [1,3] [] (by decide)) v13 v21 u111 u1 u3 u5);
  let u42 : ¬ g 4 1 := fun v42 => (H.d [1,2,0] [] 1 [1] [3,4,1,2,0] (by decide)) v13 v21 v104 v35 v42 v13 v21 v111 u1 u3 u4 u5;
  let u102 : ¬ e 1 := fun v102 => (H.a [1,2,0] (by decide)) v102 v13 v21 v111;
  (H.d [1,2,0] [] 0 [0,3] [] (by decide)) v13 v21 u102 u12 u22 u42)

-- Ear of size 3, longest remaining path of size 3.
private theorem case33x1 (H : Rules 3 3 4 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v116 : f 5) (v2 : g 0 1) (v13 : g 1 2) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (v101 : e 0) : False :=
  let u111 : ¬ f 0 := fun v111 => (H.a [0] (by decide)) v101 v111;
  let u24 : ¬ g 2 3 := fun v24 => (H.a [0,1,2,3,4,5] (by decide)) v101 v2 v13 v24 v35 v46 v116;
  let u26 : ¬ g 2 5 := fun v26 => (H.a [0,1,2,5] (by decide)) v101 v2 v13 v26 v116;
  let v113 : f 2 := bc (fun u113 => (H.d [0,1,2] [] 1 [0,4] [] (by decide)) v2 v13 u113 u22 u23 u24 u26);
  let u103 : ¬ e 2 := fun v103 => (H.a [2] (by decide)) v103 v113;
  let u31 : ¬ g 3 0 := fun v31 => (H.a [3,0,1,2] (by decide)) v104 v31 v2 v13 v113;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [3,4,5,0,1,2] (by decide)) v104 v35 v46 v51 v2 v13 v113;
  splitP (g 2 0) (fun v21 =>
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  splitP (e 1) (fun v102 =>
  let u4 : ¬ g 0 3 := fun v4 => (H.a [1,2,0,3,4,5] (by decide)) v102 v13 v21 v4 v35 v46 v116;
  let u6 : ¬ g 0 5 := fun v6 => (H.a [1,2,0,5] (by decide)) v102 v13 v21 v6 v116;
  (H.d [1,2,0] [] 1 [1,4] [] (by decide)) v13 v21 u111 u1 u3 u4 u6) (fun u102 =>
  splitP (f 1) (fun v112 =>
  let u33 : ¬ g 3 2 := fun v33 => (H.a [3,2,0,1] (by decide)) v104 v33 v21 v2 v112;
  let u53 : ¬ g 5 2 := fun v53 => (H.a [3,4,5,2,0,1] (by decide)) v104 v35 v46 v53 v21 v2 v112;
  (H.d [2,0,1] [] 0 [1,4] [] (by decide)) v21 v2 u103 u3 u23 u33 u53) (fun u112 =>
  splitP (g 3 1) (fun v32 =>
  let u14 : ¬ g 1 3 := fun v14 => (H.o 1 3) v14 v32;
  let v15 : g 1 4 := bc (fun u15 => (H.d [2,0,1] [] 1 [2,5] [] (by decide)) v21 v2 u112 u11 u12 u14 u15);
  (H.a [3,1,4,5] (by decide)) v104 v32 v15 v46 v116) (fun u32 =>
  let v42 : g 4 1 := bc (fun u42 => (H.d [1,2,0] [] 0 [0,5] [] (by decide)) v13 v21 u102 u12 u22 u32 u42);
  let u16 : ¬ g 1 5 := fun v16 => (H.a [3,4,1,5] (by decide)) v104 v35 v42 v16 v116;
  let u15 : ¬ g 1 4 := fun v15 => (H.o 1 4) v15 v42;
  (H.d [2,0,1] [] 1 [2,3] [] (by decide)) v21 v2 u112 u11 u12 u15 u16)))) (fun u21 =>
  let u25 : ¬ g 2 4 := fun v25 => (H.d [0,1,2] [] 0 [4] [0,1,2,4,5] (by decide)) v2 v13 v101 v2 v13 v25 v46 v116 u1 u11 u21 u31 u51;
  (H.d [0,1,2] [] 1 [] [] (by decide)) v2 v13 u21 u22 u23 u24 u25 u26)

private theorem case33x2 (H : Rules 3 3 4 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v116 : f 5) (v2 : g 0 1) (v13 : g 1 2) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u101 : ¬ e 0) (u113 : ¬ f 2) (v21 : g 2 0) : False :=
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  splitP (e 1) (fun v102 =>
  let u112 : ¬ f 1 := fun v112 => (H.a [1] (by decide)) v102 v112;
  splitP (e 2) (fun v103 =>
  let u14 : ¬ g 1 3 := fun v14 => (H.a [2,0,1,3,4,5] (by decide)) v103 v21 v2 v14 v35 v46 v116;
  let u16 : ¬ g 1 5 := fun v16 => (H.a [2,0,1,5] (by decide)) v103 v21 v2 v16 v116;
  (H.d [2,0,1] [] 1 [2,4] [] (by decide)) v21 v2 u112 u11 u12 u14 u16) (fun u103 =>
  splitP (g 3 2) (fun v33 =>
  let u24 : ¬ g 2 3 := fun v24 => (H.o 2 3) v24 v33;
  let v25 : g 2 4 := bc (fun u25 => (H.d [0,1,2] [] 1 [0,5] [] (by decide)) v2 v13 u113 u22 u23 u24 u25);
  (H.a [3,2,4,5] (by decide)) v104 v33 v25 v46 v116) (fun u33 =>
  let v43 : g 4 2 := bc (fun u43 => (H.d [2,0,1] [] 0 [1,5] [] (by decide)) v21 v2 u103 u3 u23 u33 u43);
  let u26 : ¬ g 2 5 := fun v26 => (H.a [3,4,2,5] (by decide)) v104 v35 v43 v26 v116;
  let u25 : ¬ g 2 4 := fun v25 => (H.o 2 4) v25 v43;
  (H.d [0,1,2] [] 1 [0,3] [] (by decide)) v2 v13 u113 u22 u23 u25 u26))) (fun u102 =>
  splitP (f 0) (fun v111 =>
  let u32 : ¬ g 3 1 := fun v32 => (H.a [3,1,2,0] (by decide)) v104 v32 v13 v21 v111;
  let u52 : ¬ g 5 1 := fun v52 => (H.a [3,4,5,1,2,0] (by decide)) v104 v35 v46 v52 v13 v21 v111;
  (H.d [1,2,0] [] 0 [0,4] [] (by decide)) v13 v21 u102 u12 u22 u32 u52) (fun u111 =>
  splitP (g 3 0) (fun v31 =>
  let u4 : ¬ g 0 3 := fun v4 => (H.o 0 3) v4 v31;
  let v5 : g 0 4 := bc (fun u5 => (H.d [1,2,0] [] 1 [1,5] [] (by decide)) v13 v21 u111 u1 u3 u4 u5);
  (H.a [3,0,4,5] (by decide)) v104 v31 v5 v46 v116) (fun u31 =>
  let v41 : g 4 0 := bc (fun u41 => (H.d [0,1,2] [] 0 [2,5] [] (by decide)) v2 v13 u101 u1 u11 u31 u41);
  let u6 : ¬ g 0 5 := fun v6 => (H.a [3,4,0,5] (by decide)) v104 v35 v41 v6 v116;
  let u5 : ¬ g 0 4 := fun v5 => (H.o 0 4) v5 v41;
  (H.d [1,2,0] [] 1 [1,3] [] (by decide)) v13 v21 u111 u1 u3 u5 u6)))

private theorem case33 (H : Rules 3 3 4 g e f) : Start 3 3 g e f :=
  fun v104 v35 v46 v116 v2 v13 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  let u22 : ¬ g 2 1 := fun v22 => (H.o 1 2) v13 v22;
  let u23 : ¬ g 2 2 := fun v23 => (H.o 2 2) v23 v23;
  splitP (e 0) (fun v101 => case33x1 H v104 v35 v46 v116 v2 v13 u1 u11 u12 u22 u23 v101) (fun u101 =>
  splitP (f 2) (fun v113 =>
  let u31 : ¬ g 3 0 := fun v31 => (H.a [3,0,1,2] (by decide)) v104 v31 v2 v13 v113;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [3,4,5,0,1,2] (by decide)) v104 v35 v46 v51 v2 v13 v113;
  (H.d [0,1,2] [] 0 [2,4] [] (by decide)) v2 v13 u101 u1 u11 u31 u51) (fun u113 =>
  splitP (g 2 0) (fun v21 => case33x2 H v104 v35 v46 v116 v2 v13 u1 u11 u12 u22 u23 u101 u113 v21) (fun u21 =>
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1,2] [] 0 [4,5] [] (by decide)) v2 v13 u101 u1 u11 u21 u31);
  let v25 : g 2 4 := bc (fun u25 => (H.d [0,1,2] [] 1 [3,5] [] (by decide)) v2 v13 u113 u21 u22 u23 u25);
  (H.a [3,0,1,2,4,5] (by decide)) v104 v31 v2 v13 v25 v46 v116)))

-- Ear of size 4, longest remaining path of size 3.
private theorem case43x1 (H : Rules 4 3 1 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (v21 : g 2 0) (u3 : ¬ g 0 2) (v101 : e 0) : False :=
  let u112 : ¬ f 1 := fun v112 => (H.j [0,1] (by decide)) v101 v2 v112;
  let u113 : ¬ f 2 := fun v113 => (H.j [0,1,2] (by decide)) v101 v2 v13 v113;
  let u24 : ¬ g 2 3 := fun v24 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u25 : ¬ g 2 4 := fun v25 => (H.a [0,1,2,4,5,6] (by decide)) v101 v2 v13 v25 v46 v57 v117;
  let v27 : g 2 6 := bc (fun u27 => (H.d [0,1,2] [] 1 [0,5] [] (by decide)) v2 v13 u113 u22 u23 u24 u25 u27);
  let v26 : g 2 5 := bc (fun u26 => (H.d [0,1,2] [] 1 [0,6] [] (by decide)) v2 v13 u113 u22 u23 u24 u25 u26);
  let u53 : ¬ g 5 2 := fun v53 => (H.o 2 5) v26 v53;
  let u63 : ¬ g 6 2 := fun v63 => (H.o 2 6) v27 v63;
  splitP (e 2) (fun v103 =>
  let u14 : ¬ g 1 3 := fun v14 => (H.a [2,0,1,3,4,5,6] (by decide)) v103 v21 v2 v14 v35 v46 v57 v117;
  let u15 : ¬ g 1 4 := fun v15 => (H.a [2,0,1,4,5,6] (by decide)) v103 v21 v2 v15 v46 v57 v117;
  let v16 : g 1 5 := bc (fun u16 => (H.d [2,0,1] [] 1 [2,6] [] (by decide)) v21 v2 u112 u11 u12 u14 u15 u16);
  let u33 : ¬ g 3 2 := fun v33 => (H.a [3,2,0,1,5,6] (by decide)) v104 v33 v21 v2 v16 v57 v117;
  let u43 : ¬ g 4 2 := fun v43 => (H.a [3,4,2,0,1,5,6] (by decide)) v104 v35 v43 v21 v2 v16 v57 v117;
  (H.d [2,0,1] [] 0 [1] [2,0,1,5,6] (by decide)) v21 v2 v103 v21 v2 v16 v57 v117 u3 u23 u33 u43 u53 u63) (fun u103 =>
  let v43 : g 4 2 := bc (fun u43 => (H.d [2,0,1] [] 0 [1,3] [] (by decide)) v21 v2 u103 u3 u23 u43 u53 u63);
  let v33 : g 3 2 := bc (fun u33 => (H.d [2,0,1] [] 0 [1,4] [] (by decide)) v21 v2 u103 u3 u23 u33 u53 u63);
  let u15 : ¬ g 1 4 := fun v15 => (H.a [3,2,0,1,4,5,6] (by decide)) v104 v33 v21 v2 v15 v46 v57 v117;
  let u16 : ¬ g 1 5 := fun v16 => (H.a [3,2,0,1,5,6] (by decide)) v104 v33 v21 v2 v16 v57 v117;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [3,4,2,0,1,6] (by decide)) v104 v35 v43 v21 v2 v17 v117;
  (H.d [2,0,1] [] 1 [2,3] [] (by decide)) v21 v2 u112 u11 u12 u15 u16 u17)

private theorem case43x2 (H : Rules 4 3 1 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (v21 : g 2 0) (u3 : ¬ g 0 2) (u101 : ¬ e 0) (v102 : e 1) : False :=
  let u113 : ¬ f 2 := fun v113 => (H.j [1,2] (by decide)) v102 v13 v113;
  let u111 : ¬ f 0 := fun v111 => (H.j [1,2,0] (by decide)) v102 v13 v21 v111;
  let u4 : ¬ g 0 3 := fun v4 => (H.a [1,2,0,3,4,5,6] (by decide)) v102 v13 v21 v4 v35 v46 v57 v117;
  let u5 : ¬ g 0 4 := fun v5 => (H.a [1,2,0,4,5,6] (by decide)) v102 v13 v21 v5 v46 v57 v117;
  let v7 : g 0 6 := bc (fun u7 => (H.d [1,2,0] [] 1 [1,5] [] (by decide)) v13 v21 u111 u1 u3 u4 u5 u7);
  let v6 : g 0 5 := bc (fun u6 => (H.d [1,2,0] [] 1 [1,6] [] (by decide)) v13 v21 u111 u1 u3 u4 u5 u6);
  let u51 : ¬ g 5 0 := fun v51 => (H.o 0 5) v6 v51;
  let u61 : ¬ g 6 0 := fun v61 => (H.o 0 6) v7 v61;
  let v41 : g 4 0 := bc (fun u41 => (H.d [0,1,2] [] 0 [2,3] [] (by decide)) v2 v13 u101 u1 u11 u41 u51 u61);
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1,2] [] 0 [2,4] [] (by decide)) v2 v13 u101 u1 u11 u31 u51 u61);
  let u25 : ¬ g 2 4 := fun v25 => (H.a [3,0,1,2,4,5,6] (by decide)) v104 v31 v2 v13 v25 v46 v57 v117;
  let u26 : ¬ g 2 5 := fun v26 => (H.a [3,0,1,2,5,6] (by decide)) v104 v31 v2 v13 v26 v57 v117;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [3,4,0,1,2,6] (by decide)) v104 v35 v41 v2 v13 v27 v117;
  (H.d [0,1,2] [] 1 [0,3] [] (by decide)) v2 v13 u113 u22 u23 u25 u26 u27

private theorem case43x3 (H : Rules 4 3 1 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (v21 : g 2 0) (u3 : ¬ g 0 2) (u102 : ¬ e 1) (v103 : e 2) : False :=
  let u111 : ¬ f 0 := fun v111 => (H.j [2,0] (by decide)) v103 v21 v111;
  let u112 : ¬ f 1 := fun v112 => (H.j [2,0,1] (by decide)) v103 v21 v2 v112;
  let u14 : ¬ g 1 3 := fun v14 => (H.a [2,0,1,3,4,5,6] (by decide)) v103 v21 v2 v14 v35 v46 v57 v117;
  let u15 : ¬ g 1 4 := fun v15 => (H.a [2,0,1,4,5,6] (by decide)) v103 v21 v2 v15 v46 v57 v117;
  let v17 : g 1 6 := bc (fun u17 => (H.d [2,0,1] [] 1 [2,5] [] (by decide)) v21 v2 u112 u11 u12 u14 u15 u17);
  let v16 : g 1 5 := bc (fun u16 => (H.d [2,0,1] [] 1 [2,6] [] (by decide)) v21 v2 u112 u11 u12 u14 u15 u16);
  let u52 : ¬ g 5 1 := fun v52 => (H.o 1 5) v16 v52;
  let u62 : ¬ g 6 1 := fun v62 => (H.o 1 6) v17 v62;
  let v42 : g 4 1 := bc (fun u42 => (H.d [1,2,0] [] 0 [0,3] [] (by decide)) v13 v21 u102 u12 u22 u42 u52 u62);
  let v32 : g 3 1 := bc (fun u32 => (H.d [1,2,0] [] 0 [0,4] [] (by decide)) v13 v21 u102 u12 u22 u32 u52 u62);
  let u5 : ¬ g 0 4 := fun v5 => (H.a [3,1,2,0,4,5,6] (by decide)) v104 v32 v13 v21 v5 v46 v57 v117;
  let u6 : ¬ g 0 5 := fun v6 => (H.a [3,1,2,0,5,6] (by decide)) v104 v32 v13 v21 v6 v57 v117;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [3,4,1,2,0,6] (by decide)) v104 v35 v42 v13 v21 v7 v117;
  (H.d [1,2,0] [] 1 [1,3] [] (by decide)) v13 v21 u111 u1 u3 u5 u6 u7

private theorem case43x4 (H : Rules 4 3 1 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (v21 : g 2 0) (u3 : ¬ g 0 2) (u101 : ¬ e 0) (u102 : ¬ e 1) (u5 : ¬ g 0 4) (v113 : f 2) : False :=
  let u51 : ¬ g 5 0 := fun v51 => (H.a [3,4,5,0,1,2] (by decide)) v104 v35 v46 v51 v2 v13 v113;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [3,4,5,6,0,1,2] (by decide)) v104 v35 v46 v57 v61 v2 v13 v113;
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1,2] [] 0 [2,4] [] (by decide)) v2 v13 u101 u1 u11 u31 u51 u61);
  let u4 : ¬ g 0 3 := fun v4 => (H.o 0 3) v4 v31;
  splitP (f 0) (fun v111 =>
  let u52 : ¬ g 5 1 := fun v52 => (H.a [3,4,5,1,2,0] (by decide)) v104 v35 v46 v52 v13 v21 v111;
  let u62 : ¬ g 6 1 := fun v62 => (H.a [3,4,5,6,1,2,0] (by decide)) v104 v35 v46 v57 v62 v13 v21 v111;
  let v42 : g 4 1 := bc (fun u42 => (H.d [1,2,0] [] 0 [0,3] [] (by decide)) v13 v21 u102 u12 u22 u42 u52 u62);
  let v32 : g 3 1 := bc (fun u32 => (H.d [1,2,0] [] 0 [0,4] [] (by decide)) v13 v21 u102 u12 u22 u32 u52 u62);
  let u6 : ¬ g 0 5 := fun v6 => (H.a [3,1,2,0,5,6] (by decide)) v104 v32 v13 v21 v6 v57 v117;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [3,4,1,2,0,6] (by decide)) v104 v35 v42 v13 v21 v7 v117;
  (H.d [1,2,0] [] 1 [1] [3,4,1,2,0] (by decide)) v13 v21 v104 v35 v42 v13 v21 v111 u1 u3 u4 u5 u6 u7) (fun u111 =>
  let v7 : g 0 6 := bc (fun u7 => (H.d [1,2,0] [] 1 [1,5] [] (by decide)) v13 v21 u111 u1 u3 u4 u5 u7);
  let v6 : g 0 5 := bc (fun u6 => (H.d [1,2,0] [] 1 [1,6] [] (by decide)) v13 v21 u111 u1 u3 u4 u5 u6);
  let u32 : ¬ g 3 1 := fun v32 => (H.a [3,1,2,0,5,6] (by decide)) v104 v32 v13 v21 v6 v57 v117;
  let u42 : ¬ g 4 1 := fun v42 => (H.a [3,4,1,2,0,5,6] (by decide)) v104 v35 v42 v13 v21 v6 v57 v117;
  let u52 : ¬ g 5 1 := fun v52 => (H.a [3,4,5,1,2,0,6] (by decide)) v104 v35 v46 v52 v13 v21 v7 v117;
  (H.d [1,2,0] [] 0 [0,6] [] (by decide)) v13 v21 u102 u12 u22 u32 u42 u52)

private theorem case43x5 (H : Rules 4 3 1 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (v21 : g 2 0) (u3 : ¬ g 0 2) (u101 : ¬ e 0) (u102 : ¬ e 1) (u103 : ¬ e 2) (u5 : ¬ g 0 4) (u26 : ¬ g 2 5) (u27 : ¬ g 2 6) (u113 : ¬ f 2) : False :=
  let v25 : g 2 4 := bc (fun u25 => (H.d [0,1,2] [] 1 [0,3] [] (by decide)) v2 v13 u113 u22 u23 u25 u26 u27);
  let v24 : g 2 3 := bc (fun u24 => (H.d [0,1,2] [] 1 [0,4] [] (by decide)) v2 v13 u113 u22 u23 u24 u26 u27);
  let u33 : ¬ g 3 2 := fun v33 => (H.o 2 3) v24 v33;
  let u43 : ¬ g 4 2 := fun v43 => (H.o 2 4) v25 v43;
  let u31 : ¬ g 3 0 := fun v31 => (H.a [3,0,1,2,4,5,6] (by decide)) v104 v31 v2 v13 v25 v46 v57 v117;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [3,4,5,6,0,1,2] (by decide)) v35 v46 v57 v61 v2 v13 v24;
  let v51 : g 5 0 := bc (fun u51 => (H.d [0,1,2] [] 0 [2,4] [] (by decide)) v2 v13 u101 u1 u11 u31 u51 u61);
  let v63 : g 6 2 := bc (fun u63 => (H.d [2,0,1] [] 0 [1,5] [] (by decide)) v21 v2 u103 u3 u23 u33 u43 u63);
  let v53 : g 5 2 := bc (fun u53 => (H.d [2,0,1] [] 0 [1,6] [] (by decide)) v21 v2 u103 u3 u23 u33 u43 u53);
  let u6 : ¬ g 0 5 := fun v6 => (H.o 0 5) v6 v51;
  let u112 : ¬ f 1 := fun v112 => (H.a [3,4,5,2,0,1] (by decide)) v104 v35 v46 v53 v21 v2 v112;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [3,4,5,2,0,1,6] (by decide)) v104 v35 v46 v53 v21 v2 v17 v117;
  let u14 : ¬ g 1 3 := fun v14 => (H.c [3,4,5,6,2,0,1] (by decide)) v35 v46 v57 v63 v21 v2 v14;
  let v16 : g 1 5 := bc (fun u16 => (H.d [2,0,1] [] 1 [2,4] [] (by decide)) v21 v2 u112 u11 u12 u14 u16 u17);
  let v15 : g 1 4 := bc (fun u15 => (H.d [2,0,1] [] 1 [2,5] [] (by decide)) v21 v2 u112 u11 u12 u14 u15 u17);
  let u42 : ¬ g 4 1 := fun v42 => (H.o 1 4) v15 v42;
  let u52 : ¬ g 5 1 := fun v52 => (H.o 1 5) v16 v52;
  let v62 : g 6 1 := bc (fun u62 => (H.d [1,2,0] [] 0 [0,3] [] (by decide)) v13 v21 u102 u12 u22 u42 u52 u62);
  let u111 : ¬ f 0 := fun v111 => (H.a [3,4,5,6,1,2,0] (by decide)) v104 v35 v46 v57 v62 v13 v21 v111;
  let u4 : ¬ g 0 3 := fun v4 => (H.c [3,4,5,6,1,2,0] (by decide)) v35 v46 v57 v62 v13 v21 v4;
  (H.d [1,2,0] [] 1 [1,6] [] (by decide)) v13 v21 u111 u1 u3 u4 u5 u6

private theorem case43x6 (H : Rules 4 3 1 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (v21 : g 2 0) (u3 : ¬ g 0 2) (u101 : ¬ e 0) (u103 : ¬ e 2) (u41 : ¬ g 4 0) (v61 : g 6 0) : False :=
  let u113 : ¬ f 2 := fun v113 => (H.a [3,4,5,6,0,1,2] (by decide)) v104 v35 v46 v57 v61 v2 v13 v113;
  let u24 : ¬ g 2 3 := fun v24 => (H.c [3,4,5,6,0,1,2] (by decide)) v35 v46 v57 v61 v2 v13 v24;
  splitP (g 2 6) (fun v27 =>
  let u51 : ¬ g 5 0 := fun v51 => (H.a [3,4,5,0,1,2,6] (by decide)) v104 v35 v46 v51 v2 v13 v27 v117;
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1,2] [] 0 [2,6] [] (by decide)) v2 v13 u101 u1 u11 u31 u41 u51);
  let u25 : ¬ g 2 4 := fun v25 => (H.a [3,0,1,2,4,5,6] (by decide)) v104 v31 v2 v13 v25 v46 v57 v117;
  let u26 : ¬ g 2 5 := fun v26 => (H.a [3,0,1,2,5,6] (by decide)) v104 v31 v2 v13 v26 v57 v117;
  (H.d [0,1,2] [] 1 [0,6] [] (by decide)) v2 v13 u113 u22 u23 u24 u25 u26) (fun u27 =>
  let v26 : g 2 5 := bc (fun u26 => (H.d [0,1,2] [] 1 [0,4] [] (by decide)) v2 v13 u113 u22 u23 u24 u26 u27);
  let v25 : g 2 4 := bc (fun u25 => (H.d [0,1,2] [] 1 [0,5] [] (by decide)) v2 v13 u113 u22 u23 u24 u25 u27);
  let u43 : ¬ g 4 2 := fun v43 => (H.o 2 4) v25 v43;
  let u53 : ¬ g 5 2 := fun v53 => (H.o 2 5) v26 v53;
  let v63 : g 6 2 := bc (fun u63 => (H.d [2,0,1] [] 0 [1,3] [] (by decide)) v21 v2 u103 u3 u23 u43 u53 u63);
  let v33 : g 3 2 := bc (fun u33 => (H.d [2,0,1] [] 0 [1,6] [] (by decide)) v21 v2 u103 u3 u23 u33 u43 u53);
  let u15 : ¬ g 1 4 := fun v15 => (H.a [3,2,0,1,4,5,6] (by decide)) v104 v33 v21 v2 v15 v46 v57 v117;
  let u16 : ¬ g 1 5 := fun v16 => (H.a [3,2,0,1,5,6] (by decide)) v104 v33 v21 v2 v16 v57 v117;
  let u112 : ¬ f 1 := fun v112 => (H.a [3,4,5,6,2,0,1] (by decide)) v104 v35 v46 v57 v63 v21 v2 v112;
  let u14 : ¬ g 1 3 := fun v14 => (H.c [3,4,5,6,2,0,1] (by decide)) v35 v46 v57 v63 v21 v2 v14;
  (H.d [2,0,1] [] 1 [2,6] [] (by decide)) v21 v2 u112 u11 u12 u14 u15 u16)

private theorem case43x7 (H : Rules 4 3 1 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (v21 : g 2 0) (u3 : ¬ g 0 2) (u101 : ¬ e 0) (u102 : ¬ e 1) (u103 : ¬ e 2) : False :=
  splitP (g 4 0) (fun v41 =>
  let u5 : ¬ g 0 4 := fun v5 => (H.o 0 4) v5 v41;
  let u26 : ¬ g 2 5 := fun v26 => (H.a [3,4,0,1,2,5,6] (by decide)) v104 v35 v41 v2 v13 v26 v57 v117;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [3,4,0,1,2,6] (by decide)) v104 v35 v41 v2 v13 v27 v117;
  splitP (f 2) (fun v113 => case43x4 H v104 v35 v46 v57 v117 v2 v13 u1 u11 u12 u22 v21 u3 u101 u102 u5 v113) (fun u113 => case43x5 H v104 v35 v46 v57 v117 v2 v13 u1 u11 u12 u22 u23 v21 u3 u101 u102 u103 u5 u26 u27 u113)) (fun u41 =>
  splitP (g 6 0) (fun v61 => case43x6 H v104 v35 v46 v57 v117 v2 v13 u1 u11 u12 u22 u23 v21 u3 u101 u103 u41 v61) (fun u61 =>
  let v51 : g 5 0 := bc (fun u51 => (H.d [0,1,2] [] 0 [2,3] [] (by decide)) v2 v13 u101 u1 u11 u41 u51 u61);
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1,2] [] 0 [2,5] [] (by decide)) v2 v13 u101 u1 u11 u31 u41 u61);
  let u25 : ¬ g 2 4 := fun v25 => (H.a [3,0,1,2,4,5,6] (by decide)) v104 v31 v2 v13 v25 v46 v57 v117;
  let u26 : ¬ g 2 5 := fun v26 => (H.a [3,0,1,2,5,6] (by decide)) v104 v31 v2 v13 v26 v57 v117;
  let u113 : ¬ f 2 := fun v113 => (H.a [3,4,5,0,1,2] (by decide)) v104 v35 v46 v51 v2 v13 v113;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [3,4,5,0,1,2,6] (by decide)) v104 v35 v46 v51 v2 v13 v27 v117;
  (H.d [0,1,2] [] 1 [0,3] [] (by decide)) v2 v13 u113 u22 u23 u25 u26 u27))

private theorem case43x8 (H : Rules 4 3 1 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (v13 : g 1 2) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u21 : ¬ g 2 0) (u113 : ¬ f 2) : False :=
  splitP (g 2 5) (fun v26 =>
  let u31 : ¬ g 3 0 := fun v31 => (H.a [3,0,1,2,5,6] (by decide)) v104 v31 v2 v13 v26 v57 v117;
  let u41 : ¬ g 4 0 := fun v41 => (H.a [3,4,0,1,2,5,6] (by decide)) v104 v35 v41 v2 v13 v26 v57 v117;
  let v101 : e 0 := bc (fun u101 => (H.d [0,1,2] [] 0 [5,6] [] (by decide)) v2 v13 u101 u1 u11 u21 u31 u41);
  let v51 : g 5 0 := bc (fun u51 => (H.d [0,1,2] [] 0 [6] [0,1,2,5,6] (by decide)) v2 v13 v101 v2 v13 v26 v57 v117 u1 u11 u21 u31 u41 u51);
  let u24 : ¬ g 2 3 := fun v24 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u25 : ¬ g 2 4 := fun v25 => (H.a [0,1,2,4,5,6] (by decide)) v101 v2 v13 v25 v46 v57 v117;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [3,4,5,0,1,2,6] (by decide)) v104 v35 v46 v51 v2 v13 v27 v117;
  (H.d [0,1,2] [] 1 [0,5] [] (by decide)) v2 v13 u113 u22 u23 u24 u25 u27) (fun u26 =>
  let v27 : g 2 6 := bc (fun u27 => (H.d [0,1,2] [] 1 [3,4] [] (by decide)) v2 v13 u113 u21 u22 u23 u26 u27);
  let v25 : g 2 4 := bc (fun u25 => (H.d [0,1,2] [] 1 [3,6] [] (by decide)) v2 v13 u113 u21 u22 u23 u25 u26);
  let v24 : g 2 3 := bc (fun u24 => (H.d [0,1,2] [] 1 [4,6] [] (by decide)) v2 v13 u113 u21 u22 u23 u24 u26);
  let u31 : ¬ g 3 0 := fun v31 => (H.a [3,0,1,2,4,5,6] (by decide)) v104 v31 v2 v13 v25 v46 v57 v117;
  let u41 : ¬ g 4 0 := fun v41 => (H.a [3,4,0,1,2,6] (by decide)) v104 v35 v41 v2 v13 v27 v117;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [3,4,5,0,1,2,6] (by decide)) v104 v35 v46 v51 v2 v13 v27 v117;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [3,4,5,6,0,1,2] (by decide)) v35 v46 v57 v61 v2 v13 v24;
  (H.d [0,1,2] [] 0 [] [] (by decide)) v2 v13 u1 u11 u21 u31 u41 u51 u61)

private theorem case43 (H : Rules 4 3 1 g e f) : Start 4 3 g e f :=
  fun v104 v35 v46 v57 v117 v2 v13 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  let u22 : ¬ g 2 1 := fun v22 => (H.o 1 2) v13 v22;
  let u23 : ¬ g 2 2 := fun v23 => (H.o 2 2) v23 v23;
  splitP (g 2 0) (fun v21 =>
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  splitP (e 0) (fun v101 => case43x1 H v104 v35 v46 v57 v117 v2 v13 u11 u12 u22 u23 v21 u3 v101) (fun u101 =>
  splitP (e 1) (fun v102 => case43x2 H v104 v35 v46 v57 v117 v2 v13 u1 u11 u22 u23 v21 u3 u101 v102) (fun u102 =>
  splitP (e 2) (fun v103 => case43x3 H v104 v35 v46 v57 v117 v2 v13 u1 u11 u12 u22 v21 u3 u102 v103) (fun u103 => case43x7 H v104 v35 v46 v57 v117 v2 v13 u1 u11 u12 u22 u23 v21 u3 u101 u102 u103)))) (fun u21 =>
  splitP (f 2) (fun v113 =>
  let u101 : ¬ e 0 := fun v101 => (H.j [0,1,2] (by decide)) v101 v2 v13 v113;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [3,4,5,0,1,2] (by decide)) v104 v35 v46 v51 v2 v13 v113;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [3,4,5,6,0,1,2] (by decide)) v104 v35 v46 v57 v61 v2 v13 v113;
  (H.d [0,1,2] [] 0 [3,4] [] (by decide)) v2 v13 u101 u1 u11 u21 u51 u61) (fun u113 => case43x8 H v104 v35 v46 v57 v117 v2 v13 u1 u11 u22 u23 u21 u113))

-- Ear of size 5, longest remaining path of size 3.
private theorem case53x1 (H : Rules 5 3 1 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (v101 : e 0) : False :=
  let u112 : ¬ f 1 := fun v112 => (H.j [0,1] (by decide)) v101 v2 v112;
  let u113 : ¬ f 2 := fun v113 => (H.j [0,1,2] (by decide)) v101 v2 v13 v113;
  let u24 : ¬ g 2 3 := fun v24 => (H.a [0,1,2,3,4,5,6,7] (by decide)) v101 v2 v13 v24 v35 v46 v57 v68 v118;
  let u25 : ¬ g 2 4 := fun v25 => (H.a [0,1,2,4,5,6,7] (by decide)) v101 v2 v13 v25 v46 v57 v68 v118;
  let u26 : ¬ g 2 5 := fun v26 => (H.a [0,1,2,5,6,7] (by decide)) v101 v2 v13 v26 v57 v68 v118;
  let v28 : g 2 7 := bc (fun u28 => (H.d [0,1,2] [] 1 [0,6] [] (by decide)) v2 v13 u113 u22 u23 u24 u25 u26 u28);
  let v27 : g 2 6 := bc (fun u27 => (H.d [0,1,2] [] 1 [0,7] [] (by decide)) v2 v13 u113 u22 u23 u24 u25 u26 u27);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2] [] 1 [6,7] [] (by decide)) v2 v13 u113 u21 u22 u23 u24 u25 u26);
  let u53 : ¬ g 5 2 := fun v53 => (H.a [3,4,5,2,6,7] (by decide)) v104 v35 v46 v53 v27 v68 v118;
  let u63 : ¬ g 6 2 := fun v63 => (H.a [3,4,5,6,2,7] (by decide)) v104 v35 v46 v57 v63 v28 v118;
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  let u73 : ¬ g 7 2 := fun v73 => (H.o 2 7) v28 v73;
  splitP (e 2) (fun v103 =>
  let u14 : ¬ g 1 3 := fun v14 => (H.a [2,0,1,3,4,5,6,7] (by decide)) v103 v21 v2 v14 v35 v46 v57 v68 v118;
  let u15 : ¬ g 1 4 := fun v15 => (H.a [2,0,1,4,5,6,7] (by decide)) v103 v21 v2 v15 v46 v57 v68 v118;
  let u16 : ¬ g 1 5 := fun v16 => (H.a [2,0,1,5,6,7] (by decide)) v103 v21 v2 v16 v57 v68 v118;
  let v17 : g 1 6 := bc (fun u17 => (H.d [2,0,1] [] 1 [2,7] [] (by decide)) v21 v2 u112 u11 u12 u14 u15 u16 u17);
  let u33 : ¬ g 3 2 := fun v33 => (H.a [3,2,0,1,6,7] (by decide)) v104 v33 v21 v2 v17 v68 v118;
  let u43 : ¬ g 4 2 := fun v43 => (H.a [3,4,2,0,1,6,7] (by decide)) v104 v35 v43 v21 v2 v17 v68 v118;
  (H.d [2,0,1] [] 0 [1] [2,0,1,6,7] (by decide)) v21 v2 v103 v21 v2 v17 v68 v118 u3 u23 u33 u43 u53 u63 u73) (fun u103 =>
  let v43 : g 4 2 := bc (fun u43 => (H.d [2,0,1] [] 0 [1,3] [] (by decide)) v21 v2 u103 u3 u23 u43 u53 u63 u73);
  let v33 : g 3 2 := bc (fun u33 => (H.d [2,0,1] [] 0 [1,4] [] (by decide)) v21 v2 u103 u3 u23 u33 u53 u63 u73);
  let u15 : ¬ g 1 4 := fun v15 => (H.a [3,2,0,1,4,5,6,7] (by decide)) v104 v33 v21 v2 v15 v46 v57 v68 v118;
  let u16 : ¬ g 1 5 := fun v16 => (H.a [3,2,0,1,5,6,7] (by decide)) v104 v33 v21 v2 v16 v57 v68 v118;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [3,2,0,1,6,7] (by decide)) v104 v33 v21 v2 v17 v68 v118;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [3,4,2,0,1,7] (by decide)) v104 v35 v43 v21 v2 v18 v118;
  (H.d [2,0,1] [] 1 [2,3] [] (by decide)) v21 v2 u112 u11 u12 u15 u16 u17 u18)

private theorem case53x2 (H : Rules 5 3 1 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u101 : ¬ e 0) (v113 : f 2) : False :=
  let u51 : ¬ g 5 0 := fun v51 => (H.a [3,4,5,0,1,2] (by decide)) v104 v35 v46 v51 v2 v13 v113;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [3,4,5,6,0,1,2] (by decide)) v104 v35 v46 v57 v61 v2 v13 v113;
  let u71 : ¬ g 7 0 := fun v71 => (H.a [3,4,5,6,7,0,1,2] (by decide)) v104 v35 v46 v57 v68 v71 v2 v13 v113;
  let v41 : g 4 0 := bc (fun u41 => (H.d [0,1,2] [] 0 [2,3] [] (by decide)) v2 v13 u101 u1 u11 u41 u51 u61 u71);
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1,2] [] 0 [2,4] [] (by decide)) v2 v13 u101 u1 u11 u31 u51 u61 u71);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1,2] [] 0 [3,4] [] (by decide)) v2 v13 u101 u1 u11 u21 u51 u61 u71);
  let u102 : ¬ e 1 := fun v102 => (H.j [1,2] (by decide)) v102 v13 v113;
  let u5 : ¬ g 0 4 := fun v5 => (H.a [3,0,4,5,6,7] (by decide)) v104 v31 v5 v46 v57 v68 v118;
  let u6 : ¬ g 0 5 := fun v6 => (H.a [3,4,0,5,6,7] (by decide)) v104 v35 v41 v6 v57 v68 v118;
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  let u4 : ¬ g 0 3 := fun v4 => (H.o 0 3) v4 v31;
  splitP (f 0) (fun v111 =>
  let u52 : ¬ g 5 1 := fun v52 => (H.a [3,4,5,1,2,0] (by decide)) v104 v35 v46 v52 v13 v21 v111;
  let u62 : ¬ g 6 1 := fun v62 => (H.a [3,4,5,6,1,2,0] (by decide)) v104 v35 v46 v57 v62 v13 v21 v111;
  let u72 : ¬ g 7 1 := fun v72 => (H.a [3,4,5,6,7,1,2,0] (by decide)) v104 v35 v46 v57 v68 v72 v13 v21 v111;
  let v42 : g 4 1 := bc (fun u42 => (H.d [1,2,0] [] 0 [0,3] [] (by decide)) v13 v21 u102 u12 u22 u42 u52 u62 u72);
  let v32 : g 3 1 := bc (fun u32 => (H.d [1,2,0] [] 0 [0,4] [] (by decide)) v13 v21 u102 u12 u22 u32 u52 u62 u72);
  let u7 : ¬ g 0 6 := fun v7 => (H.a [3,1,2,0,6,7] (by decide)) v104 v32 v13 v21 v7 v68 v118;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [3,4,1,2,0,7] (by decide)) v104 v35 v42 v13 v21 v8 v118;
  (H.d [1,2,0] [] 1 [1] [3,4,1,2,0] (by decide)) v13 v21 v104 v35 v42 v13 v21 v111 u1 u3 u4 u5 u6 u7 u8) (fun u111 =>
  let v8 : g 0 7 := bc (fun u8 => (H.d [1,2,0] [] 1 [1,6] [] (by decide)) v13 v21 u111 u1 u3 u4 u5 u6 u8);
  let v7 : g 0 6 := bc (fun u7 => (H.d [1,2,0] [] 1 [1,7] [] (by decide)) v13 v21 u111 u1 u3 u4 u5 u6 u7);
  let u32 : ¬ g 3 1 := fun v32 => (H.a [3,1,2,0,6,7] (by decide)) v104 v32 v13 v21 v7 v68 v118;
  let u42 : ¬ g 4 1 := fun v42 => (H.a [3,4,1,2,0,6,7] (by decide)) v104 v35 v42 v13 v21 v7 v68 v118;
  let u52 : ¬ g 5 1 := fun v52 => (H.a [3,4,5,1,2,0,6,7] (by decide)) v104 v35 v46 v52 v13 v21 v7 v68 v118;
  let u62 : ¬ g 6 1 := fun v62 => (H.a [3,4,5,6,1,2,0,7] (by decide)) v104 v35 v46 v57 v62 v13 v21 v8 v118;
  (H.d [1,2,0] [] 0 [0,7] [] (by decide)) v13 v21 u102 u12 u22 u32 u42 u52 u62)

private theorem case53x3 (H : Rules 5 3 1 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u101 : ¬ e 0) (u113 : ¬ f 2) (v21 : g 2 0) (u3 : ¬ g 0 2) (v102 : e 1) : False :=
  let u111 : ¬ f 0 := fun v111 => (H.j [1,2,0] (by decide)) v102 v13 v21 v111;
  let u4 : ¬ g 0 3 := fun v4 => (H.a [1,2,0,3,4,5,6,7] (by decide)) v102 v13 v21 v4 v35 v46 v57 v68 v118;
  let u5 : ¬ g 0 4 := fun v5 => (H.a [1,2,0,4,5,6,7] (by decide)) v102 v13 v21 v5 v46 v57 v68 v118;
  let u6 : ¬ g 0 5 := fun v6 => (H.a [1,2,0,5,6,7] (by decide)) v102 v13 v21 v6 v57 v68 v118;
  let v8 : g 0 7 := bc (fun u8 => (H.d [1,2,0] [] 1 [1,6] [] (by decide)) v13 v21 u111 u1 u3 u4 u5 u6 u8);
  let v7 : g 0 6 := bc (fun u7 => (H.d [1,2,0] [] 1 [1,7] [] (by decide)) v13 v21 u111 u1 u3 u4 u5 u6 u7);
  let u51 : ¬ g 5 0 := fun v51 => (H.a [3,4,5,0,6,7] (by decide)) v104 v35 v46 v51 v7 v68 v118;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [3,4,5,6,0,7] (by decide)) v104 v35 v46 v57 v61 v8 v118;
  let u71 : ¬ g 7 0 := fun v71 => (H.o 0 7) v8 v71;
  let v41 : g 4 0 := bc (fun u41 => (H.d [0,1,2] [] 0 [2,3] [] (by decide)) v2 v13 u101 u1 u11 u41 u51 u61 u71);
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1,2] [] 0 [2,4] [] (by decide)) v2 v13 u101 u1 u11 u31 u51 u61 u71);
  let u25 : ¬ g 2 4 := fun v25 => (H.a [3,0,1,2,4,5,6,7] (by decide)) v104 v31 v2 v13 v25 v46 v57 v68 v118;
  let u26 : ¬ g 2 5 := fun v26 => (H.a [3,0,1,2,5,6,7] (by decide)) v104 v31 v2 v13 v26 v57 v68 v118;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [3,0,1,2,6,7] (by decide)) v104 v31 v2 v13 v27 v68 v118;
  let u28 : ¬ g 2 7 := fun v28 => (H.a [3,4,0,1,2,7] (by decide)) v104 v35 v41 v2 v13 v28 v118;
  (H.d [0,1,2] [] 1 [0,3] [] (by decide)) v2 v13 u113 u22 u23 u25 u26 u27 u28

private theorem case53x4 (H : Rules 5 3 1 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (v21 : g 2 0) (u3 : ¬ g 0 2) (u102 : ¬ e 1) (v103 : e 2) : False :=
  let u111 : ¬ f 0 := fun v111 => (H.j [2,0] (by decide)) v103 v21 v111;
  let u112 : ¬ f 1 := fun v112 => (H.j [2,0,1] (by decide)) v103 v21 v2 v112;
  let u14 : ¬ g 1 3 := fun v14 => (H.a [2,0,1,3,4,5,6,7] (by decide)) v103 v21 v2 v14 v35 v46 v57 v68 v118;
  let u15 : ¬ g 1 4 := fun v15 => (H.a [2,0,1,4,5,6,7] (by decide)) v103 v21 v2 v15 v46 v57 v68 v118;
  let u16 : ¬ g 1 5 := fun v16 => (H.a [2,0,1,5,6,7] (by decide)) v103 v21 v2 v16 v57 v68 v118;
  let v18 : g 1 7 := bc (fun u18 => (H.d [2,0,1] [] 1 [2,6] [] (by decide)) v21 v2 u112 u11 u12 u14 u15 u16 u18);
  let v17 : g 1 6 := bc (fun u17 => (H.d [2,0,1] [] 1 [2,7] [] (by decide)) v21 v2 u112 u11 u12 u14 u15 u16 u17);
  let u52 : ¬ g 5 1 := fun v52 => (H.a [3,4,5,1,6,7] (by decide)) v104 v35 v46 v52 v17 v68 v118;
  let u62 : ¬ g 6 1 := fun v62 => (H.a [3,4,5,6,1,7] (by decide)) v104 v35 v46 v57 v62 v18 v118;
  let u72 : ¬ g 7 1 := fun v72 => (H.o 1 7) v18 v72;
  let v42 : g 4 1 := bc (fun u42 => (H.d [1,2,0] [] 0 [0,3] [] (by decide)) v13 v21 u102 u12 u22 u42 u52 u62 u72);
  let v32 : g 3 1 := bc (fun u32 => (H.d [1,2,0] [] 0 [0,4] [] (by decide)) v13 v21 u102 u12 u22 u32 u52 u62 u72);
  let u5 : ¬ g 0 4 := fun v5 => (H.a [3,1,2,0,4,5,6,7] (by decide)) v104 v32 v13 v21 v5 v46 v57 v68 v118;
  let u6 : ¬ g 0 5 := fun v6 => (H.a [3,1,2,0,5,6,7] (by decide)) v104 v32 v13 v21 v6 v57 v68 v118;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [3,1,2,0,6,7] (by decide)) v104 v32 v13 v21 v7 v68 v118;
  let u8 : ¬ g 0 7 := fun v8 => (H.a [3,4,1,2,0,7] (by decide)) v104 v35 v42 v13 v21 v8 v118;
  (H.d [1,2,0] [] 1 [1,3] [] (by decide)) v13 v21 u111 u1 u3 u5 u6 u7 u8

private theorem case53x5 (H : Rules 5 3 1 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (v21 : g 2 0) (u3 : ¬ g 0 2) (u102 : ¬ e 1) (u103 : ¬ e 2) (v111 : f 0) : False :=
  let u52 : ¬ g 5 1 := fun v52 => (H.a [3,4,5,1,2,0] (by decide)) v104 v35 v46 v52 v13 v21 v111;
  let u62 : ¬ g 6 1 := fun v62 => (H.a [3,4,5,6,1,2,0] (by decide)) v104 v35 v46 v57 v62 v13 v21 v111;
  let u72 : ¬ g 7 1 := fun v72 => (H.a [3,4,5,6,7,1,2,0] (by decide)) v104 v35 v46 v57 v68 v72 v13 v21 v111;
  let v42 : g 4 1 := bc (fun u42 => (H.d [1,2,0] [] 0 [0,3] [] (by decide)) v13 v21 u102 u12 u22 u42 u52 u62 u72);
  let v32 : g 3 1 := bc (fun u32 => (H.d [1,2,0] [] 0 [0,4] [] (by decide)) v13 v21 u102 u12 u22 u32 u52 u62 u72);
  let u15 : ¬ g 1 4 := fun v15 => (H.a [3,1,4,5,6,7] (by decide)) v104 v32 v15 v46 v57 v68 v118;
  let u16 : ¬ g 1 5 := fun v16 => (H.a [3,4,1,5,6,7] (by decide)) v104 v35 v42 v16 v57 v68 v118;
  let u14 : ¬ g 1 3 := fun v14 => (H.o 1 3) v14 v32;
  splitP (f 1) (fun v112 =>
  let u53 : ¬ g 5 2 := fun v53 => (H.a [3,4,5,2,0,1] (by decide)) v104 v35 v46 v53 v21 v2 v112;
  let u63 : ¬ g 6 2 := fun v63 => (H.a [3,4,5,6,2,0,1] (by decide)) v104 v35 v46 v57 v63 v21 v2 v112;
  let u73 : ¬ g 7 2 := fun v73 => (H.a [3,4,5,6,7,2,0,1] (by decide)) v104 v35 v46 v57 v68 v73 v21 v2 v112;
  let v43 : g 4 2 := bc (fun u43 => (H.d [2,0,1] [] 0 [1,3] [] (by decide)) v21 v2 u103 u3 u23 u43 u53 u63 u73);
  let v33 : g 3 2 := bc (fun u33 => (H.d [2,0,1] [] 0 [1,4] [] (by decide)) v21 v2 u103 u3 u23 u33 u53 u63 u73);
  let u17 : ¬ g 1 6 := fun v17 => (H.a [3,2,0,1,6,7] (by decide)) v104 v33 v21 v2 v17 v68 v118;
  let u18 : ¬ g 1 7 := fun v18 => (H.a [3,4,2,0,1,7] (by decide)) v104 v35 v43 v21 v2 v18 v118;
  (H.d [2,0,1] [] 1 [2] [3,4,2,0,1] (by decide)) v21 v2 v104 v35 v43 v21 v2 v112 u11 u12 u14 u15 u16 u17 u18) (fun u112 =>
  let v18 : g 1 7 := bc (fun u18 => (H.d [2,0,1] [] 1 [2,6] [] (by decide)) v21 v2 u112 u11 u12 u14 u15 u16 u18);
  let v17 : g 1 6 := bc (fun u17 => (H.d [2,0,1] [] 1 [2,7] [] (by decide)) v21 v2 u112 u11 u12 u14 u15 u16 u17);
  let u33 : ¬ g 3 2 := fun v33 => (H.a [3,2,0,1,6,7] (by decide)) v104 v33 v21 v2 v17 v68 v118;
  let u43 : ¬ g 4 2 := fun v43 => (H.a [3,4,2,0,1,6,7] (by decide)) v104 v35 v43 v21 v2 v17 v68 v118;
  let u53 : ¬ g 5 2 := fun v53 => (H.a [3,4,5,2,0,1,6,7] (by decide)) v104 v35 v46 v53 v21 v2 v17 v68 v118;
  let u63 : ¬ g 6 2 := fun v63 => (H.a [3,4,5,6,2,0,1,7] (by decide)) v104 v35 v46 v57 v63 v21 v2 v18 v118;
  (H.d [2,0,1] [] 0 [1,7] [] (by decide)) v21 v2 u103 u3 u23 u33 u43 u53 u63)

private theorem case53x6 (H : Rules 5 3 1 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u101 : ¬ e 0) (u113 : ¬ f 2) (v21 : g 2 0) (u3 : ¬ g 0 2) (u103 : ¬ e 2) (v112 : f 1) : False :=
  let u53 : ¬ g 5 2 := fun v53 => (H.a [3,4,5,2,0,1] (by decide)) v104 v35 v46 v53 v21 v2 v112;
  let u63 : ¬ g 6 2 := fun v63 => (H.a [3,4,5,6,2,0,1] (by decide)) v104 v35 v46 v57 v63 v21 v2 v112;
  let u73 : ¬ g 7 2 := fun v73 => (H.a [3,4,5,6,7,2,0,1] (by decide)) v104 v35 v46 v57 v68 v73 v21 v2 v112;
  let v43 : g 4 2 := bc (fun u43 => (H.d [2,0,1] [] 0 [1,3] [] (by decide)) v21 v2 u103 u3 u23 u43 u53 u63 u73);
  let v33 : g 3 2 := bc (fun u33 => (H.d [2,0,1] [] 0 [1,4] [] (by decide)) v21 v2 u103 u3 u23 u33 u53 u63 u73);
  let u25 : ¬ g 2 4 := fun v25 => (H.a [3,2,4,5,6,7] (by decide)) v104 v33 v25 v46 v57 v68 v118;
  let u26 : ¬ g 2 5 := fun v26 => (H.a [3,4,2,5,6,7] (by decide)) v104 v35 v43 v26 v57 v68 v118;
  let u24 : ¬ g 2 3 := fun v24 => (H.o 2 3) v24 v33;
  let v28 : g 2 7 := bc (fun u28 => (H.d [0,1,2] [] 1 [0,6] [] (by decide)) v2 v13 u113 u22 u23 u24 u25 u26 u28);
  let v27 : g 2 6 := bc (fun u27 => (H.d [0,1,2] [] 1 [0,7] [] (by decide)) v2 v13 u113 u22 u23 u24 u25 u26 u27);
  let u31 : ¬ g 3 0 := fun v31 => (H.a [3,0,1,2,6,7] (by decide)) v104 v31 v2 v13 v27 v68 v118;
  let u41 : ¬ g 4 0 := fun v41 => (H.a [3,4,0,1,2,6,7] (by decide)) v104 v35 v41 v2 v13 v27 v68 v118;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [3,4,5,0,1,2,6,7] (by decide)) v104 v35 v46 v51 v2 v13 v27 v68 v118;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [3,4,5,6,0,1,2,7] (by decide)) v104 v35 v46 v57 v61 v2 v13 v28 v118;
  (H.d [0,1,2] [] 0 [2,7] [] (by decide)) v2 v13 u101 u1 u11 u31 u41 u51 u61

private theorem case53x7 (H : Rules 5 3 1 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u101 : ¬ e 0) (u113 : ¬ f 2) (v21 : g 2 0) (u3 : ¬ g 0 2) (u102 : ¬ e 1) (u111 : ¬ f 0) (u31 : ¬ g 3 0) (v41 : g 4 0) : False :=
  let u5 : ¬ g 0 4 := fun v5 => (H.o 0 4) v5 v41;
  let u26 : ¬ g 2 5 := fun v26 => (H.a [3,4,0,1,2,5,6,7] (by decide)) v104 v35 v41 v2 v13 v26 v57 v68 v118;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [3,4,0,1,2,6,7] (by decide)) v104 v35 v41 v2 v13 v27 v68 v118;
  let u28 : ¬ g 2 7 := fun v28 => (H.a [3,4,0,1,2,7] (by decide)) v104 v35 v41 v2 v13 v28 v118;
  let v24 : g 2 3 := bc (fun u24 => (H.d [0,1,2] [] 1 [0,4] [] (by decide)) v2 v13 u113 u22 u23 u24 u26 u27 u28);
  let u6 : ¬ g 0 5 := fun v6 => (H.a [3,4,0,5,6,7] (by decide)) v104 v35 v41 v6 v57 v68 v118;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [3,4,5,6,0,1,2] (by decide)) v35 v46 v57 v61 v2 v13 v24;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [3,4,5,6,7,0,1,2] (by decide)) v35 v46 v57 v68 v71 v2 v13 v24;
  let v51 : g 5 0 := bc (fun u51 => (H.d [0,1,2] [] 0 [2,4] [] (by decide)) v2 v13 u101 u1 u11 u31 u51 u61 u71);
  let u7 : ¬ g 0 6 := fun v7 => (H.a [3,4,5,0,6,7] (by decide)) v104 v35 v46 v51 v7 v68 v118;
  let v8 : g 0 7 := bc (fun u8 => (H.d [1,2,0] [] 1 [1,3] [] (by decide)) v13 v21 u111 u1 u3 u5 u6 u7 u8);
  let v4 : g 0 3 := bc (fun u4 => (H.d [1,2,0] [] 1 [1,7] [] (by decide)) v13 v21 u111 u1 u3 u4 u5 u6 u7);
  let u42 : ¬ g 4 1 := fun v42 => (H.a [3,4,1,2,0,7] (by decide)) v104 v35 v42 v13 v21 v8 v118;
  let u52 : ¬ g 5 1 := fun v52 => (H.a [3,4,5,1,2,0,7] (by decide)) v104 v35 v46 v52 v13 v21 v8 v118;
  let u62 : ¬ g 6 1 := fun v62 => (H.c [3,4,5,6,1,2,0] (by decide)) v35 v46 v57 v62 v13 v21 v4;
  let u72 : ¬ g 7 1 := fun v72 => (H.c [3,4,5,6,7,1,2,0] (by decide)) v35 v46 v57 v68 v72 v13 v21 v4;
  (H.d [1,2,0] [] 0 [0,3] [] (by decide)) v13 v21 u102 u12 u22 u42 u52 u62 u72

private theorem case53x8 (H : Rules 5 3 1 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (v21 : g 2 0) (u3 : ¬ g 0 2) (u102 : ¬ e 1) (u103 : ¬ e 2) (u111 : ¬ f 0) (u112 : ¬ f 1) (u6 : ¬ g 0 5) (u7 : ¬ g 0 6) (u8 : ¬ g 0 7) : False :=
  let v5 : g 0 4 := bc (fun u5 => (H.d [1,2,0] [] 1 [1,3] [] (by decide)) v13 v21 u111 u1 u3 u5 u6 u7 u8);
  let v4 : g 0 3 := bc (fun u4 => (H.d [1,2,0] [] 1 [1,4] [] (by decide)) v13 v21 u111 u1 u3 u4 u6 u7 u8);
  let u32 : ¬ g 3 1 := fun v32 => (H.a [3,1,2,0,4,5,6,7] (by decide)) v104 v32 v13 v21 v5 v46 v57 v68 v118;
  let u62 : ¬ g 6 1 := fun v62 => (H.c [3,4,5,6,1,2,0] (by decide)) v35 v46 v57 v62 v13 v21 v4;
  let u72 : ¬ g 7 1 := fun v72 => (H.c [3,4,5,6,7,1,2,0] (by decide)) v35 v46 v57 v68 v72 v13 v21 v4;
  let v52 : g 5 1 := bc (fun u52 => (H.d [1,2,0] [] 0 [0,4] [] (by decide)) v13 v21 u102 u12 u22 u32 u52 u62 u72);
  let v42 : g 4 1 := bc (fun u42 => (H.d [1,2,0] [] 0 [0,5] [] (by decide)) v13 v21 u102 u12 u22 u32 u42 u62 u72);
  let u16 : ¬ g 1 5 := fun v16 => (H.a [3,4,1,5,6,7] (by decide)) v104 v35 v42 v16 v57 v68 v118;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [3,4,5,1,6,7] (by decide)) v104 v35 v46 v52 v17 v68 v118;
  let u15 : ¬ g 1 4 := fun v15 => (H.o 1 4) v15 v42;
  let v18 : g 1 7 := bc (fun u18 => (H.d [2,0,1] [] 1 [2,3] [] (by decide)) v21 v2 u112 u11 u12 u15 u16 u17 u18);
  let v14 : g 1 3 := bc (fun u14 => (H.d [2,0,1] [] 1 [2,7] [] (by decide)) v21 v2 u112 u11 u12 u14 u15 u16 u17);
  let u43 : ¬ g 4 2 := fun v43 => (H.a [3,4,2,0,1,7] (by decide)) v104 v35 v43 v21 v2 v18 v118;
  let u53 : ¬ g 5 2 := fun v53 => (H.a [3,4,5,2,0,1,7] (by decide)) v104 v35 v46 v53 v21 v2 v18 v118;
  let u63 : ¬ g 6 2 := fun v63 => (H.c [3,4,5,6,2,0,1] (by decide)) v35 v46 v57 v63 v21 v2 v14;
  let u73 : ¬ g 7 2 := fun v73 => (H.c [3,4,5,6,7,2,0,1] (by decide)) v35 v46 v57 v68 v73 v21 v2 v14;
  (H.d [2,0,1] [] 0 [1,3] [] (by decide)) v21 v2 u103 u3 u23 u43 u53 u63 u73

private theorem case53x9 (H : Rules 5 3 1 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u101 : ¬ e 0) (u113 : ¬ f 2) (v21 : g 2 0) (u3 : ¬ g 0 2) (u103 : ¬ e 2) (u112 : ¬ f 1) (u31 : ¬ g 3 0) (u41 : ¬ g 4 0) (u51 : ¬ g 5 0) : False :=
  let v71 : g 7 0 := bc (fun u71 => (H.d [0,1,2] [] 0 [2,6] [] (by decide)) v2 v13 u101 u1 u11 u31 u41 u51 u71);
  let v61 : g 6 0 := bc (fun u61 => (H.d [0,1,2] [] 0 [2,7] [] (by decide)) v2 v13 u101 u1 u11 u31 u41 u51 u61);
  let u24 : ¬ g 2 3 := fun v24 => (H.c [3,4,5,6,0,1,2] (by decide)) v35 v46 v57 v61 v2 v13 v24;
  let u28 : ¬ g 2 7 := fun v28 => (H.a [3,4,5,6,0,1,2,7] (by decide)) v104 v35 v46 v57 v61 v2 v13 v28 v118;
  let u25 : ¬ g 2 4 := fun v25 => (H.c [4,5,6,7,0,1,2] (by decide)) v46 v57 v68 v71 v2 v13 v25;
  let v27 : g 2 6 := bc (fun u27 => (H.d [0,1,2] [] 1 [0,5] [] (by decide)) v2 v13 u113 u22 u23 u24 u25 u27 u28);
  let v26 : g 2 5 := bc (fun u26 => (H.d [0,1,2] [] 1 [0,6] [] (by decide)) v2 v13 u113 u22 u23 u24 u25 u26 u28);
  let u43 : ¬ g 4 2 := fun v43 => (H.a [3,4,2,5,6,7] (by decide)) v104 v35 v43 v26 v57 v68 v118;
  let u53 : ¬ g 5 2 := fun v53 => (H.a [3,4,5,2,6,7] (by decide)) v104 v35 v46 v53 v27 v68 v118;
  let u63 : ¬ g 6 2 := fun v63 => (H.o 2 6) v27 v63;
  let v73 : g 7 2 := bc (fun u73 => (H.d [2,0,1] [] 0 [1,3] [] (by decide)) v21 v2 u103 u3 u23 u43 u53 u63 u73);
  let v33 : g 3 2 := bc (fun u33 => (H.d [2,0,1] [] 0 [1,7] [] (by decide)) v21 v2 u103 u3 u23 u33 u43 u53 u63);
  let u15 : ¬ g 1 4 := fun v15 => (H.a [3,2,0,1,4,5,6,7] (by decide)) v104 v33 v21 v2 v15 v46 v57 v68 v118;
  let u16 : ¬ g 1 5 := fun v16 => (H.a [3,2,0,1,5,6,7] (by decide)) v104 v33 v21 v2 v16 v57 v68 v118;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [3,2,0,1,6,7] (by decide)) v104 v33 v21 v2 v17 v68 v118;
  let u14 : ¬ g 1 3 := fun v14 => (H.c [3,4,5,6,7,2,0,1] (by decide)) v35 v46 v57 v68 v73 v21 v2 v14;
  (H.d [2,0,1] [] 1 [2,7] [] (by decide)) v21 v2 u112 u11 u12 u14 u15 u16 u17

private theorem case53x10 (H : Rules 5 3 1 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u101 : ¬ e 0) (u113 : ¬ f 2) (v21 : g 2 0) (u3 : ¬ g 0 2) (u102 : ¬ e 1) (u103 : ¬ e 2) (u111 : ¬ f 0) (u112 : ¬ f 1) : False :=
  splitP (g 3 0) (fun v31 =>
  let u25 : ¬ g 2 4 := fun v25 => (H.a [3,0,1,2,4,5,6,7] (by decide)) v104 v31 v2 v13 v25 v46 v57 v68 v118;
  let u26 : ¬ g 2 5 := fun v26 => (H.a [3,0,1,2,5,6,7] (by decide)) v104 v31 v2 v13 v26 v57 v68 v118;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [3,0,1,2,6,7] (by decide)) v104 v31 v2 v13 v27 v68 v118;
  let v28 : g 2 7 := bc (fun u28 => (H.d [0,1,2] [] 1 [0,3] [] (by decide)) v2 v13 u113 u22 u23 u25 u26 u27 u28);
  let v24 : g 2 3 := bc (fun u24 => (H.d [0,1,2] [] 1 [0,7] [] (by decide)) v2 v13 u113 u22 u23 u24 u25 u26 u27);
  let u41 : ¬ g 4 0 := fun v41 => (H.a [3,4,0,1,2,7] (by decide)) v104 v35 v41 v2 v13 v28 v118;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [3,4,5,0,1,2,7] (by decide)) v104 v35 v46 v51 v2 v13 v28 v118;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [3,4,5,6,0,1,2] (by decide)) v35 v46 v57 v61 v2 v13 v24;
  let u71 : ¬ g 7 0 := fun v71 => (H.c [3,4,5,6,7,0,1,2] (by decide)) v35 v46 v57 v68 v71 v2 v13 v24;
  (H.d [0,1,2] [] 0 [2,3] [] (by decide)) v2 v13 u101 u1 u11 u41 u51 u61 u71) (fun u31 =>
  splitP (g 4 0) (fun v41 => case53x7 H v104 v35 v46 v57 v68 v118 v2 v13 u1 u11 u12 u22 u23 u101 u113 v21 u3 u102 u111 u31 v41) (fun u41 =>
  splitP (g 5 0) (fun v51 =>
  let u6 : ¬ g 0 5 := fun v6 => (H.o 0 5) v6 v51;
  let u7 : ¬ g 0 6 := fun v7 => (H.a [3,4,5,0,6,7] (by decide)) v104 v35 v46 v51 v7 v68 v118;
  splitP (g 0 7) (fun v8 =>
  let u71 : ¬ g 7 0 := fun v71 => (H.o 0 7) v8 v71;
  let v61 : g 6 0 := bc (fun u61 => (H.d [0,1,2] [] 0 [2,5] [] (by decide)) v2 v13 u101 u1 u11 u31 u41 u61 u71);
  (H.a [3,4,5,6,0,7] (by decide)) v104 v35 v46 v57 v61 v8 v118) (fun u8 => case53x8 H v104 v35 v46 v57 v68 v118 v2 v13 u1 u11 u12 u22 u23 v21 u3 u102 u103 u111 u112 u6 u7 u8)) (fun u51 => case53x9 H v104 v35 v46 v57 v68 v118 v2 v13 u1 u11 u12 u22 u23 u101 u113 v21 u3 u103 u112 u31 u41 u51)))

private theorem case53x11 (H : Rules 5 3 1 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u101 : ¬ e 0) (u113 : ¬ f 2) (u21 : ¬ g 2 0) (u31 : ¬ g 3 0) : False :=
  splitP (g 4 0) (fun v41 =>
  let u26 : ¬ g 2 5 := fun v26 => (H.a [3,4,0,1,2,5,6,7] (by decide)) v104 v35 v41 v2 v13 v26 v57 v68 v118;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [3,4,0,1,2,6,7] (by decide)) v104 v35 v41 v2 v13 v27 v68 v118;
  let u28 : ¬ g 2 7 := fun v28 => (H.a [3,4,0,1,2,7] (by decide)) v104 v35 v41 v2 v13 v28 v118;
  (H.d [0,1,2] [] 1 [3,4] [] (by decide)) v2 v13 u113 u21 u22 u23 u26 u27 u28) (fun u41 =>
  let v71 : g 7 0 := bc (fun u71 => (H.d [0,1,2] [] 0 [5,6] [] (by decide)) v2 v13 u101 u1 u11 u21 u31 u41 u71);
  let v61 : g 6 0 := bc (fun u61 => (H.d [0,1,2] [] 0 [5,7] [] (by decide)) v2 v13 u101 u1 u11 u21 u31 u41 u61);
  let v51 : g 5 0 := bc (fun u51 => (H.d [0,1,2] [] 0 [6,7] [] (by decide)) v2 v13 u101 u1 u11 u21 u31 u41 u51);
  let u27 : ¬ g 2 6 := fun v27 => (H.a [3,4,5,0,1,2,6,7] (by decide)) v104 v35 v46 v51 v2 v13 v27 v68 v118;
  let u28 : ¬ g 2 7 := fun v28 => (H.a [3,4,5,0,1,2,7] (by decide)) v104 v35 v46 v51 v2 v13 v28 v118;
  let u24 : ¬ g 2 3 := fun v24 => (H.c [3,4,5,6,0,1,2] (by decide)) v35 v46 v57 v61 v2 v13 v24;
  let u25 : ¬ g 2 4 := fun v25 => (H.c [4,5,6,7,0,1,2] (by decide)) v46 v57 v68 v71 v2 v13 v25;
  (H.d [0,1,2] [] 1 [0,5] [] (by decide)) v2 v13 u113 u22 u23 u24 u25 u27 u28)

private theorem case53x12 (H : Rules 5 3 1 g e f)
    (v104 : e 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v68 : g 6 7) (v118 : f 7) (v2 : g 0 1) (v13 : g 1 2) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u23 : ¬ g 2 2) (u101 : ¬ e 0) (u113 : ¬ f 2) : False :=
  splitP (g 2 0) (fun v21 =>
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  splitP (e 1) (fun v102 => case53x3 H v104 v35 v46 v57 v68 v118 v2 v13 u1 u11 u22 u23 u101 u113 v21 u3 v102) (fun u102 =>
  splitP (e 2) (fun v103 => case53x4 H v104 v35 v46 v57 v68 v118 v2 v13 u1 u11 u12 u22 v21 u3 u102 v103) (fun u103 =>
  splitP (f 0) (fun v111 => case53x5 H v104 v35 v46 v57 v68 v118 v2 v13 u11 u12 u22 u23 v21 u3 u102 u103 v111) (fun u111 =>
  splitP (f 1) (fun v112 => case53x6 H v104 v35 v46 v57 v68 v118 v2 v13 u1 u11 u22 u23 u101 u113 v21 u3 u103 v112) (fun u112 => case53x10 H v104 v35 v46 v57 v68 v118 v2 v13 u1 u11 u12 u22 u23 u101 u113 v21 u3 u102 u103 u111 u112))))) (fun u21 =>
  splitP (g 3 0) (fun v31 =>
  let u25 : ¬ g 2 4 := fun v25 => (H.a [3,0,1,2,4,5,6,7] (by decide)) v104 v31 v2 v13 v25 v46 v57 v68 v118;
  let u26 : ¬ g 2 5 := fun v26 => (H.a [3,0,1,2,5,6,7] (by decide)) v104 v31 v2 v13 v26 v57 v68 v118;
  let u27 : ¬ g 2 6 := fun v27 => (H.a [3,0,1,2,6,7] (by decide)) v104 v31 v2 v13 v27 v68 v118;
  (H.d [0,1,2] [] 1 [3,7] [] (by decide)) v2 v13 u113 u21 u22 u23 u25 u26 u27) (fun u31 => case53x11 H v104 v35 v46 v57 v68 v118 v2 v13 u1 u11 u22 u23 u101 u113 u21 u31))

private theorem case53 (H : Rules 5 3 1 g e f) : Start 5 3 g e f :=
  fun v104 v35 v46 v57 v68 v118 v2 v13 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  let u22 : ¬ g 2 1 := fun v22 => (H.o 1 2) v13 v22;
  let u23 : ¬ g 2 2 := fun v23 => (H.o 2 2) v23 v23;
  splitP (e 0) (fun v101 => case53x1 H v104 v35 v46 v57 v68 v118 v2 v13 u11 u12 u22 u23 v101) (fun u101 =>
  splitP (f 2) (fun v113 => case53x2 H v104 v35 v46 v57 v68 v118 v2 v13 u1 u11 u12 u22 u101 v113) (fun u113 => case53x12 H v104 v35 v46 v57 v68 v118 v2 v13 u1 u11 u12 u22 u23 u101 u113))

-- Ear of size 2, longest remaining path of size 2.
private theorem case22 (H : Rules 2 2 2 g e f) : Start 2 2 g e f :=
  fun v103 v24 v114 v2 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  let v112 : f 1 := bc (fun u112 => (H.d [0,1] [] 1 [2,3] [] (by decide)) v2 u112 u11 u12);
  let u21 : ¬ g 2 0 := fun v21 => (H.a [2,0,1] (by decide)) v103 v21 v2 v112;
  let u31 : ¬ g 3 0 := fun v31 => (H.a [2,3,0,1] (by decide)) v103 v24 v31 v2 v112;
  (H.d [0,1] [] 0 [] [] (by decide)) v2 u1 u11 u21 u31

-- Ear of size 3, longest remaining path of size 2.
private theorem case32 (H : Rules 3 2 4 g e f) : Start 3 2 g e f :=
  fun v103 v24 v35 v115 v2 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  splitP (e 0) (fun v101 =>
  let u14 : ¬ g 1 3 := fun v14 => (H.a [0,1,3,4] (by decide)) v101 v2 v14 v35 v115;
  let v112 : f 1 := bc (fun u112 => (H.d [0,1] [] 1 [2,4] [] (by decide)) v2 u112 u11 u12 u14);
  let u31 : ¬ g 3 0 := fun v31 => (H.a [2,3,0,1] (by decide)) v103 v24 v31 v2 v112;
  splitP (g 4 0) (fun v41 =>
  let v15 : g 1 4 := bc (fun u15 => (H.d [0,1] [] 1 [2] [2,3,4,0,1] (by decide)) v2 v103 v24 v35 v41 v2 v112 u11 u12 u14 u15);
  let v13 : g 1 2 := bc (fun u13 => (H.d [0,1] [] 1 [4] [2,3,4,0,1] (by decide)) v2 v103 v24 v35 v41 v2 v112 u11 u12 u13 u14);
  let u21 : ¬ g 2 0 := fun v21 => (H.a [2,0,1,4] (by decide)) v103 v21 v2 v15 v115;
  (H.d [0,1] [] 0 [4] [0,1,2,3,4] (by decide)) v2 v101 v2 v13 v24 v35 v115 u1 u11 u21 u31) (fun u41 =>
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1] [] 0 [] [] (by decide)) v2 u1 u11 u21 u31 u41);
  let u13 : ¬ g 1 2 := fun v13 => (H.d [0,1] [] 0 [2] [0,1,2,3,4] (by decide)) v2 v101 v2 v13 v24 v35 v115 u1 u11 u31 u41;
  let v15 : g 1 4 := bc (fun u15 => (H.d [0,1] [] 1 [] [] (by decide)) v2 u11 u12 u13 u14 u15);
  (H.a [2,0,1,4] (by decide)) v103 v21 v2 v15 v115)) (fun u101 =>
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1] [] 0 [2,4] [] (by decide)) v2 u101 u1 u11 u31);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1] [] 0 [3,4] [] (by decide)) v2 u101 u1 u11 u21);
  let u15 : ¬ g 1 4 := fun v15 => (H.a [2,0,1,4] (by decide)) v103 v21 v2 v15 v115;
  let u112 : ¬ f 1 := fun v112 => (H.a [2,3,0,1] (by decide)) v103 v24 v31 v2 v112;
  (H.d [0,1] [] 1 [2,3] [] (by decide)) v2 u112 u11 u12 u15)

-- Ear of size 4, longest remaining path of size 2.
private theorem case42x1 (H : Rules 4 2 1 g e f)
    (v103 : e 2) (v24 : g 2 3) (v35 : g 3 4) (v46 : g 4 5) (v116 : f 5) (v2 : g 0 1) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u101 : ¬ e 0) (v41 : g 4 0) : False :=
  let u16 : ¬ g 1 5 := fun v16 => (H.a [2,3,4,0,1,5] (by decide)) v103 v24 v35 v41 v2 v16 v116;
  splitP (f 1) (fun v112 =>
  let u51 : ¬ g 5 0 := fun v51 => (H.a [2,3,4,5,0,1] (by decide)) v103 v24 v35 v46 v51 v2 v112;
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1] [] 0 [2,4] [] (by decide)) v2 u101 u1 u11 u31 u51);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1] [] 0 [3,4] [] (by decide)) v2 u101 u1 u11 u21 u51);
  let u14 : ¬ g 1 3 := fun v14 => (H.a [2,0,1,3,4,5] (by decide)) v103 v21 v2 v14 v35 v46 v116;
  let u15 : ¬ g 1 4 := fun v15 => (H.a [2,3,0,1,4,5] (by decide)) v103 v24 v31 v2 v15 v46 v116;
  (H.d [0,1] [] 1 [2] [2,3,4,0,1] (by decide)) v2 v103 v24 v35 v41 v2 v112 u11 u12 u14 u15 u16) (fun u112 =>
  let v15 : g 1 4 := bc (fun u15 => (H.d [0,1] [] 1 [2,3] [] (by decide)) v2 u112 u11 u12 u15 u16);
  let v14 : g 1 3 := bc (fun u14 => (H.d [0,1] [] 1 [2,4] [] (by decide)) v2 u112 u11 u12 u14 u16);
  let u21 : ¬ g 2 0 := fun v21 => (H.a [2,0,1,3,4,5] (by decide)) v103 v21 v2 v14 v35 v46 v116;
  let u31 : ¬ g 3 0 := fun v31 => (H.a [2,3,0,1,4,5] (by decide)) v103 v24 v31 v2 v15 v46 v116;
  (H.d [0,1] [] 0 [4,5] [] (by decide)) v2 u101 u1 u11 u21 u31)

private theorem case42 (H : Rules 4 2 1 g e f) : Start 4 2 g e f :=
  fun v103 v24 v35 v46 v116 v2 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  splitP (e 0) (fun v101 =>
  let u112 : ¬ f 1 := fun v112 => (H.j [0,1] (by decide)) v101 v2 v112;
  let u13 : ¬ g 1 2 := fun v13 => (H.a [0,1,2,3,4,5] (by decide)) v101 v2 v13 v24 v35 v46 v116;
  let v16 : g 1 5 := bc (fun u16 => (H.d [0,1] [] 1 [3,4] [] (by decide)) v2 u112 u11 u12 u13 u16);
  let v15 : g 1 4 := bc (fun u15 => (H.d [0,1] [] 1 [3,5] [] (by decide)) v2 u112 u11 u12 u13 u15);
  let v14 : g 1 3 := bc (fun u14 => (H.d [0,1] [] 1 [4,5] [] (by decide)) v2 u112 u11 u12 u13 u14);
  let u21 : ¬ g 2 0 := fun v21 => (H.a [2,0,1,3,4,5] (by decide)) v103 v21 v2 v14 v35 v46 v116;
  let u31 : ¬ g 3 0 := fun v31 => (H.a [2,3,0,1,4,5] (by decide)) v103 v24 v31 v2 v15 v46 v116;
  let u41 : ¬ g 4 0 := fun v41 => (H.a [2,3,4,0,1,5] (by decide)) v103 v24 v35 v41 v2 v16 v116;
  (H.d [0,1] [] 0 [5] [0,1,3,4,5] (by decide)) v2 v101 v2 v14 v35 v46 v116 u1 u11 u21 u31 u41) (fun u101 =>
  splitP (g 4 0) (fun v41 => case42x1 H v103 v24 v35 v46 v116 v2 u1 u11 u12 u101 v41) (fun u41 =>
  let v51 : g 5 0 := bc (fun u51 => (H.d [0,1] [] 0 [2,3] [] (by decide)) v2 u101 u1 u11 u41 u51);
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1] [] 0 [2,5] [] (by decide)) v2 u101 u1 u11 u31 u41);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1] [] 0 [3,5] [] (by decide)) v2 u101 u1 u11 u21 u41);
  let u14 : ¬ g 1 3 := fun v14 => (H.a [2,0,1,3,4,5] (by decide)) v103 v21 v2 v14 v35 v46 v116;
  let u15 : ¬ g 1 4 := fun v15 => (H.a [2,3,0,1,4,5] (by decide)) v103 v24 v31 v2 v15 v46 v116;
  let u112 : ¬ f 1 := fun v112 => (H.a [2,3,4,5,0,1] (by decide)) v103 v24 v35 v46 v51 v2 v112;
  (H.d [0,1] [] 1 [2,5] [] (by decide)) v2 u112 u11 u12 u14 u15))

-- Ear of size 5, longest remaining path of size 2.
private theorem case52x1 (H : Rules 5 2 1 g e f)
    (v103 : e 2) (v24 : g 2 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u101 : ¬ e 0) (v41 : g 4 0) : False :=
  let u16 : ¬ g 1 5 := fun v16 => (H.a [2,3,4,0,1,5,6] (by decide)) v103 v24 v35 v41 v2 v16 v57 v117;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [2,3,4,0,1,6] (by decide)) v103 v24 v35 v41 v2 v17 v117;
  splitP (f 1) (fun v112 =>
  let u51 : ¬ g 5 0 := fun v51 => (H.a [2,3,4,5,0,1] (by decide)) v103 v24 v35 v46 v51 v2 v112;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [2,3,4,5,6,0,1] (by decide)) v103 v24 v35 v46 v57 v61 v2 v112;
  let v21 : g 2 0 := bc (fun u21 => (H.d [0,1] [] 0 [3,4] [] (by decide)) v2 u101 u1 u11 u21 u51 u61);
  let u14 : ¬ g 1 3 := fun v14 => (H.a [2,0,1,3,4,5,6] (by decide)) v103 v21 v2 v14 v35 v46 v57 v117;
  let u15 : ¬ g 1 4 := fun v15 => (H.a [2,0,1,4,5,6] (by decide)) v103 v21 v2 v15 v46 v57 v117;
  (H.d [0,1] [] 1 [2] [2,3,4,0,1] (by decide)) v2 v103 v24 v35 v41 v2 v112 u11 u12 u14 u15 u16 u17) (fun u112 =>
  let v15 : g 1 4 := bc (fun u15 => (H.d [0,1] [] 1 [2,3] [] (by decide)) v2 u112 u11 u12 u15 u16 u17);
  let v14 : g 1 3 := bc (fun u14 => (H.d [0,1] [] 1 [2,4] [] (by decide)) v2 u112 u11 u12 u14 u16 u17);
  let v13 : g 1 2 := bc (fun u13 => (H.d [0,1] [] 1 [3,4] [] (by decide)) v2 u112 u11 u12 u13 u16 u17);
  let u21 : ¬ g 2 0 := fun v21 => (H.a [2,0,1,3,4,5,6] (by decide)) v103 v21 v2 v14 v35 v46 v57 v117;
  let u31 : ¬ g 3 0 := fun v31 => (H.a [2,3,0,1,4,5,6] (by decide)) v103 v24 v31 v2 v15 v46 v57 v117;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [2,3,4,5,6,0,1] (by decide)) v24 v35 v46 v57 v61 v2 v13;
  (H.d [0,1] [] 0 [4,5] [] (by decide)) v2 u101 u1 u11 u21 u31 u61)

private theorem case52x2 (H : Rules 5 2 1 g e f)
    (v103 : e 2) (v24 : g 2 3) (v35 : g 3 4) (v46 : g 4 5) (v57 : g 5 6) (v117 : f 6) (v2 : g 0 1) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) (u12 : ¬ g 1 1) (u101 : ¬ e 0) (u41 : ¬ g 4 0) : False :=
  splitP (g 2 0) (fun v21 =>
  let u14 : ¬ g 1 3 := fun v14 => (H.a [2,0,1,3,4,5,6] (by decide)) v103 v21 v2 v14 v35 v46 v57 v117;
  let u15 : ¬ g 1 4 := fun v15 => (H.a [2,0,1,4,5,6] (by decide)) v103 v21 v2 v15 v46 v57 v117;
  splitP (f 1) (fun v112 =>
  let u51 : ¬ g 5 0 := fun v51 => (H.a [2,3,4,5,0,1] (by decide)) v103 v24 v35 v46 v51 v2 v112;
  let u61 : ¬ g 6 0 := fun v61 => (H.a [2,3,4,5,6,0,1] (by decide)) v103 v24 v35 v46 v57 v61 v2 v112;
  (H.d [0,1] [] 0 [2,3] [] (by decide)) v2 u101 u1 u11 u41 u51 u61) (fun u112 =>
  let v17 : g 1 6 := bc (fun u17 => (H.d [0,1] [] 1 [2,5] [] (by decide)) v2 u112 u11 u12 u14 u15 u17);
  let v13 : g 1 2 := bc (fun u13 => (H.d [0,1] [] 1 [5,6] [] (by decide)) v2 u112 u11 u12 u13 u14 u15);
  let u51 : ¬ g 5 0 := fun v51 => (H.a [2,3,4,5,0,1,6] (by decide)) v103 v24 v35 v46 v51 v2 v17 v117;
  let u61 : ¬ g 6 0 := fun v61 => (H.c [2,3,4,5,6,0,1] (by decide)) v24 v35 v46 v57 v61 v2 v13;
  (H.d [0,1] [] 0 [2,3] [] (by decide)) v2 u101 u1 u11 u41 u51 u61)) (fun u21 =>
  let v51 : g 5 0 := bc (fun u51 => (H.d [0,1] [] 0 [3,6] [] (by decide)) v2 u101 u1 u11 u21 u41 u51);
  let v31 : g 3 0 := bc (fun u31 => (H.d [0,1] [] 0 [5,6] [] (by decide)) v2 u101 u1 u11 u21 u31 u41);
  let u15 : ¬ g 1 4 := fun v15 => (H.a [2,3,0,1,4,5,6] (by decide)) v103 v24 v31 v2 v15 v46 v57 v117;
  let u16 : ¬ g 1 5 := fun v16 => (H.a [2,3,0,1,5,6] (by decide)) v103 v24 v31 v2 v16 v57 v117;
  let u112 : ¬ f 1 := fun v112 => (H.a [2,3,4,5,0,1] (by decide)) v103 v24 v35 v46 v51 v2 v112;
  let u17 : ¬ g 1 6 := fun v17 => (H.a [2,3,4,5,0,1,6] (by decide)) v103 v24 v35 v46 v51 v2 v17 v117;
  (H.d [0,1] [] 1 [2,3] [] (by decide)) v2 u112 u11 u12 u15 u16 u17)

private theorem case52 (H : Rules 5 2 1 g e f) : Start 5 2 g e f :=
  fun v103 v24 v35 v46 v57 v117 v2 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  splitP (e 0) (fun v101 =>
  let u112 : ¬ f 1 := fun v112 => (H.j [0,1] (by decide)) v101 v2 v112;
  let u13 : ¬ g 1 2 := fun v13 => (H.a [0,1,2,3,4,5,6] (by decide)) v101 v2 v13 v24 v35 v46 v57 v117;
  let u14 : ¬ g 1 3 := fun v14 => (H.a [0,1,3,4,5,6] (by decide)) v101 v2 v14 v35 v46 v57 v117;
  let v17 : g 1 6 := bc (fun u17 => (H.d [0,1] [] 1 [4,5] [] (by decide)) v2 u112 u11 u12 u13 u14 u17);
  let v16 : g 1 5 := bc (fun u16 => (H.d [0,1] [] 1 [4,6] [] (by decide)) v2 u112 u11 u12 u13 u14 u16);
  let v15 : g 1 4 := bc (fun u15 => (H.d [0,1] [] 1 [5,6] [] (by decide)) v2 u112 u11 u12 u13 u14 u15);
  let u21 : ¬ g 2 0 := fun v21 => (H.a [2,0,1,4,5,6] (by decide)) v103 v21 v2 v15 v46 v57 v117;
  let u31 : ¬ g 3 0 := fun v31 => (H.a [2,3,0,1,4,5,6] (by decide)) v103 v24 v31 v2 v15 v46 v57 v117;
  let u41 : ¬ g 4 0 := fun v41 => (H.a [2,3,4,0,1,5,6] (by decide)) v103 v24 v35 v41 v2 v16 v57 v117;
  let u51 : ¬ g 5 0 := fun v51 => (H.a [2,3,4,5,0,1,6] (by decide)) v103 v24 v35 v46 v51 v2 v17 v117;
  (H.d [0,1] [] 0 [6] [0,1,4,5,6] (by decide)) v2 v101 v2 v15 v46 v57 v117 u1 u11 u21 u31 u41 u51) (fun u101 =>
  splitP (g 4 0) (fun v41 => case52x1 H v103 v24 v35 v46 v57 v117 v2 u1 u11 u12 u101 v41) (fun u41 => case52x2 H v103 v24 v35 v46 v57 v117 v2 u1 u11 u12 u101 u41))

-- Ear of size 2, longest remaining path of size 1.
private theorem case21 (H : Rules 2 1 2 g e f) : Start 2 1 g e f :=
  fun v102 v13 v113 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let v101 : e 0 := bc (fun u101 => (H.d [0] [] 0 [1,2] [] (by decide)) u101 u1);
  let v111 : f 0 := bc (fun u111 => (H.d [0] [] 1 [1,2] [] (by decide)) u111 u1);
  (H.a [0] (by decide)) v101 v111

-- Ear of size 3, longest remaining path of size 1.
private theorem case31 (H : Rules 3 1 4 g e f) : Start 3 1 g e f :=
  fun v102 v13 v24 v114 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  splitP (e 0) (fun v101 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [0] (by decide)) v101 v111;
  let u2 : ¬ g 0 1 := fun v2 => (H.a [0,1,2,3] (by decide)) v101 v2 v13 v24 v114;
  (H.d [0] [] 1 [2,3] [] (by decide)) u111 u1 u2) (fun u101 =>
  let v21 : g 2 0 := bc (fun u21 => (H.d [0] [] 0 [1,3] [] (by decide)) u101 u1 u21);
  let v11 : g 1 0 := bc (fun u11 => (H.d [0] [] 0 [2,3] [] (by decide)) u101 u1 u11);
  let u3 : ¬ g 0 2 := fun v3 => (H.a [1,0,2,3] (by decide)) v102 v11 v3 v24 v114;
  let u4 : ¬ g 0 3 := fun v4 => (H.a [1,2,0,3] (by decide)) v102 v13 v21 v4 v114;
  let u2 : ¬ g 0 1 := fun v2 => (H.o 0 1) v2 v11;
  (H.d [0] [] 1 [] [] (by decide)) u1 u2 u3 u4)

-- Ear of size 4, longest remaining path of size 1.
private theorem case41x1 (H : Rules 4 1 1 g e f)
    (v102 : e 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (v115 : f 4) (u1 : ¬ g 0 0) (u12 : ¬ g 1 1) (u22 : ¬ g 2 1) (u112 : ¬ f 1) (v101 : e 0) (u111 : ¬ f 0) (v3 : g 0 2) : False :=
  let u21 : ¬ g 2 0 := fun v21 => (H.o 0 2) v3 v21;
  splitP (g 0 1) (fun v2 =>
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let v41 : g 4 0 := bc (fun u41 => (H.d [0] [1,2,3,4] 0 [3] [0,1,2,3,4] (by decide)) v102 v13 v24 v35 v115 v101 v2 v13 v24 v35 v115 u1 u11 u21 u41);
  let v31 : g 3 0 := bc (fun u31 => (H.d [0] [1,2,3,4] 0 [4] [0,1,2,3,4] (by decide)) v102 v13 v24 v35 v115 v101 v2 v13 v24 v35 v115 u1 u11 u21 u31);
  let u4 : ¬ g 0 3 := fun v4 => (H.o 0 3) v4 v31;
  let u5 : ¬ g 0 4 := fun v5 => (H.o 0 4) v5 v41;
  (H.d [0] [1,2,3,4] 1 [1,2] [] (by decide)) v102 v13 v24 v35 v115 u111 u1 u4 u5) (fun u2 =>
  let v5 : g 0 4 := bc (fun u5 => (H.d [0] [1,2,3,4] 1 [2,3] [] (by decide)) v102 v13 v24 v35 v115 u111 u1 u2 u5);
  let v4 : g 0 3 := bc (fun u4 => (H.d [0] [1,2,3,4] 1 [2,4] [] (by decide)) v102 v13 v24 v35 v115 u111 u1 u2 u4);
  let u31 : ¬ g 3 0 := fun v31 => (H.o 0 3) v4 v31;
  let u41 : ¬ g 4 0 := fun v41 => (H.o 0 4) v5 v41;
  let v11 : g 1 0 := bc (fun u11 => (H.d [0] [1,2,3,4] 0 [] [] (by decide)) v102 v13 v24 v35 v115 u1 u11 u21 u31 u41);
  let v42 : g 4 1 := bc (fun u42 => (H.d [1] [0,2,3,4] 0 [3] [1,0,2,3,4] (by decide)) v101 v3 v24 v35 v115 v102 v11 v3 v24 v35 v115 u2 u12 u22 u42);
  let v32 : g 3 1 := bc (fun u32 => (H.d [1] [0,2,3,4] 0 [4] [1,0,2,3,4] (by decide)) v101 v3 v24 v35 v115 v102 v11 v3 v24 v35 v115 u2 u12 u22 u32);
  let u14 : ¬ g 1 3 := fun v14 => (H.o 1 3) v14 v32;
  let u15 : ¬ g 1 4 := fun v15 => (H.o 1 4) v15 v42;
  (H.d [1] [0,2,3,4] 1 [0,2] [] (by decide)) v101 v3 v24 v35 v115 u112 u12 u14 u15)

private theorem case41x2 (H : Rules 4 1 1 g e f)
    (v102 : e 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (v115 : f 4) (u1 : ¬ g 0 0) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u105 : ¬ e 4) (u101 : ¬ e 0) (v31 : g 3 0) (u4 : ¬ g 0 3) (v111 : f 0) : False :=
  splitP (g 4 0) (fun v41 =>
  let u5 : ¬ g 0 4 := fun v5 => (H.o 0 4) v5 v41;
  let v3 : g 0 2 := bc (fun u3 => (H.d [0] [1,2,3,4] 1 [1] [1,2,3,4,0] (by decide)) v102 v13 v24 v35 v115 v102 v13 v24 v35 v41 v111 u1 u3 u4 u5);
  let v2 : g 0 1 := bc (fun u2 => (H.d [0] [1,2,3,4] 1 [2] [1,2,3,4,0] (by decide)) v102 v13 v24 v35 v115 v102 v13 v24 v35 v41 v111 u1 u2 u4 u5);
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u21 : ¬ g 2 0 := fun v21 => (H.o 0 2) v3 v21;
  (H.d [0] [1,2,3,4] 0 [3,4] [] (by decide)) v102 v13 v24 v35 v115 u101 u1 u11 u21) (fun u41 =>
  let v21 : g 2 0 := bc (fun u21 => (H.d [0] [1,2,3,4] 0 [1,3] [] (by decide)) v102 v13 v24 v35 v115 u101 u1 u21 u41);
  let v11 : g 1 0 := bc (fun u11 => (H.d [0] [1,2,3,4] 0 [2,3] [] (by decide)) v102 v13 v24 v35 v115 u101 u1 u11 u41);
  let u2 : ¬ g 0 1 := fun v2 => (H.o 0 1) v2 v11;
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  let v5 : g 0 4 := bc (fun u5 => (H.d [0] [1,2,3,4] 1 [] [] (by decide)) v102 v13 v24 v35 v115 u1 u2 u3 u4 u5);
  let v43 : g 4 2 := bc (fun u43 => (H.d [4] [1,2,3,0] 1 [1] [1,2,3,0,4] (by decide)) v102 v13 v24 v31 v111 v102 v13 v24 v31 v5 v115 u41 u43 u44 u45);
  let v42 : g 4 1 := bc (fun u42 => (H.d [4] [1,2,3,0] 1 [2] [1,2,3,0,4] (by decide)) v102 v13 v24 v31 v111 v102 v13 v24 v31 v5 v115 u41 u42 u44 u45);
  let u15 : ¬ g 1 4 := fun v15 => (H.o 1 4) v15 v42;
  let u25 : ¬ g 2 4 := fun v25 => (H.o 2 4) v25 v43;
  (H.d [4] [1,2,3,0] 0 [0,3] [] (by decide)) v102 v13 v24 v31 v111 u105 u15 u25 u45)

private theorem case41x3 (H : Rules 4 1 1 g e f)
    (v102 : e 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (v115 : f 4) (u1 : ¬ g 0 0) (u44 : ¬ g 4 3) (u45 : ¬ g 4 4) (u105 : ¬ e 4) (u101 : ¬ e 0) : False :=
  splitP (g 3 0) (fun v31 =>
  let u4 : ¬ g 0 3 := fun v4 => (H.o 0 3) v4 v31;
  splitP (f 0) (fun v111 => case41x2 H v102 v13 v24 v35 v115 u1 u44 u45 u105 u101 v31 u4 v111) (fun u111 =>
  let v5 : g 0 4 := bc (fun u5 => (H.d [0] [1,2,3,4] 1 [1,2] [] (by decide)) v102 v13 v24 v35 v115 u111 u1 u4 u5);
  let v3 : g 0 2 := bc (fun u3 => (H.d [0] [1,2,3,4] 1 [1,4] [] (by decide)) v102 v13 v24 v35 v115 u111 u1 u3 u4);
  let u21 : ¬ g 2 0 := fun v21 => (H.o 0 2) v3 v21;
  let u41 : ¬ g 4 0 := fun v41 => (H.o 0 4) v5 v41;
  (H.d [0] [1,2,3,4] 0 [1,3] [] (by decide)) v102 v13 v24 v35 v115 u101 u1 u21 u41)) (fun u31 =>
  let v41 : g 4 0 := bc (fun u41 => (H.d [0] [1,2,3,4] 0 [1,2] [] (by decide)) v102 v13 v24 v35 v115 u101 u1 u31 u41);
  let v21 : g 2 0 := bc (fun u21 => (H.d [0] [1,2,3,4] 0 [1,4] [] (by decide)) v102 v13 v24 v35 v115 u101 u1 u21 u31);
  let v11 : g 1 0 := bc (fun u11 => (H.d [0] [1,2,3,4] 0 [2,4] [] (by decide)) v102 v13 v24 v35 v115 u101 u1 u11 u31);
  let u2 : ¬ g 0 1 := fun v2 => (H.o 0 1) v2 v11;
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  let u5 : ¬ g 0 4 := fun v5 => (H.o 0 4) v5 v41;
  let v111 : f 0 := bc (fun u111 => (H.d [0] [1,2,3,4] 1 [1,3] [] (by decide)) v102 v13 v24 v35 v115 u111 u1 u3 u5);
  (H.d [0] [1,2,3,4] 1 [3] [1,2,3,4,0] (by decide)) v102 v13 v24 v35 v115 v102 v13 v24 v35 v41 v111 u1 u2 u3 u5)

private theorem case41 (H : Rules 4 1 1 g e f) : Start 4 1 g e f :=
  fun v102 v13 v24 v35 v115 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  let u12 : ¬ g 1 1 := fun v12 => (H.o 1 1) v12 v12;
  let u22 : ¬ g 2 1 := fun v22 => (H.o 1 2) v13 v22;
  let u44 : ¬ g 4 3 := fun v44 => (H.o 3 4) v35 v44;
  let u45 : ¬ g 4 4 := fun v45 => (H.o 4 4) v45 v45;
  let u112 : ¬ f 1 := fun v112 => (H.a [1] (by decide)) v102 v112;
  let u105 : ¬ e 4 := fun v105 => (H.a [4] (by decide)) v105 v115;
  splitP (e 0) (fun v101 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [0] (by decide)) v101 v111;
  splitP (g 0 2) (fun v3 => case41x1 H v102 v13 v24 v35 v115 u1 u12 u22 u112 v101 u111 v3) (fun u3 =>
  let v5 : g 0 4 := bc (fun u5 => (H.d [0] [1,2,3,4] 1 [1,3] [] (by decide)) v102 v13 v24 v35 v115 u111 u1 u3 u5);
  let v4 : g 0 3 := bc (fun u4 => (H.d [0] [1,2,3,4] 1 [1,4] [] (by decide)) v102 v13 v24 v35 v115 u111 u1 u3 u4);
  let v2 : g 0 1 := bc (fun u2 => (H.d [0] [1,2,3,4] 1 [3,4] [] (by decide)) v102 v13 v24 v35 v115 u111 u1 u2 u3);
  let u11 : ¬ g 1 0 := fun v11 => (H.o 0 1) v2 v11;
  let u31 : ¬ g 3 0 := fun v31 => (H.o 0 3) v4 v31;
  let u41 : ¬ g 4 0 := fun v41 => (H.o 0 4) v5 v41;
  (H.d [0] [1,2,3,4] 0 [2] [0,1,2,3,4] (by decide)) v102 v13 v24 v35 v115 v101 v2 v13 v24 v35 v115 u1 u11 u31 u41)) (fun u101 => case41x3 H v102 v13 v24 v35 v115 u1 u44 u45 u105 u101)

-- Ear of size 5, longest remaining path of size 1.
private theorem case51x1 (H : Rules 5 1 3 g e f)
    (v102 : e 1) (v13 : g 1 2) (v24 : g 2 3) (v35 : g 3 4) (v46 : g 4 5) (v116 : f 5) (u1 : ¬ g 0 0) (u11 : ¬ g 1 0) : False :=
  splitP (e 0) (fun v101 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [0] (by decide)) v101 v111;
  let u4 : ¬ g 0 3 := fun v4 => (H.a [0,3,4,5] (by decide)) v101 v4 v35 v46 v116;
  let u5 : ¬ g 0 4 := fun v5 => (H.a [0,4,5] (by decide)) v101 v5 v46 v116;
  let u6 : ¬ g 0 5 := fun v6 => (H.a [0,5] (by decide)) v101 v6 v116;
  (H.d [0] [] 1 [1,2] [] (by decide)) u111 u1 u4 u5 u6) (fun u101 =>
  splitP (g 2 0) (fun v21 =>
  let u3 : ¬ g 0 2 := fun v3 => (H.o 0 2) v3 v21;
  let u111 : ¬ f 0 := fun v111 => (H.a [1,2,0] (by decide)) v102 v13 v21 v111;
  let u4 : ¬ g 0 3 := fun v4 => (H.a [1,2,0,3,4,5] (by decide)) v102 v13 v21 v4 v35 v46 v116;
  let u6 : ¬ g 0 5 := fun v6 => (H.a [1,2,0,5] (by decide)) v102 v13 v21 v6 v116;
  (H.d [0] [] 1 [1,4] [] (by decide)) u111 u1 u3 u4 u6) (fun u21 =>
  let v41 : g 4 0 := bc (fun u41 => (H.d [0] [] 0 [3,5] [] (by decide)) u101 u1 u11 u21 u41);
  let v31 : g 3 0 := bc (fun u31 => (H.d [0] [] 0 [4,5] [] (by decide)) u101 u1 u11 u21 u31);
  let u5 : ¬ g 0 4 := fun v5 => (H.a [1,2,3,0,4,5] (by decide)) v102 v13 v24 v31 v5 v46 v116;
  let u6 : ¬ g 0 5 := fun v6 => (H.a [1,2,3,4,0,5] (by decide)) v102 v13 v24 v35 v41 v6 v116;
  let u4 : ¬ g 0 3 := fun v4 => (H.o 0 3) v4 v31;
  let u111 : ¬ f 0 := fun v111 => (H.a [1,2,3,0] (by decide)) v102 v13 v24 v31 v111;
  (H.d [0] [] 1 [1,2] [] (by decide)) u111 u1 u4 u5 u6))

private theorem case51 (H : Rules 5 1 3 g e f) : Start 5 1 g e f :=
  fun v102 v13 v24 v35 v46 v116 =>
  let u1 : ¬ g 0 0 := fun v1 => (H.o 0 0) v1 v1;
  splitP (g 1 0) (fun v11 =>
  let u111 : ¬ f 0 := fun v111 => (H.a [1,0] (by decide)) v102 v11 v111;
  let u3 : ¬ g 0 2 := fun v3 => (H.a [1,0,2,3,4,5] (by decide)) v102 v11 v3 v24 v35 v46 v116;
  let u5 : ¬ g 0 4 := fun v5 => (H.a [1,0,4,5] (by decide)) v102 v11 v5 v46 v116;
  let u6 : ¬ g 0 5 := fun v6 => (H.a [1,0,5] (by decide)) v102 v11 v6 v116;
  (H.d [0] [] 1 [1,3] [] (by decide)) u111 u1 u3 u5 u6) (fun u11 => case51x1 H v102 v13 v24 v35 v46 v116 u1 u11)

-- Ear of size 5, longest remaining path of size 0.
private theorem case50 (H : Rules 5 0 3 g e f) : Start 5 0 g e f :=
  fun v101 v2 v13 v24 v35 v115 =>
  let u22 : ¬ g 2 1 := fun v22 => (H.o 1 2) v13 v22;
  let u23 : ¬ g 2 2 := fun v23 => (H.o 2 2) v23 v23;
  let u33 : ¬ g 3 2 := fun v33 => (H.o 2 3) v24 v33;
  let u103 : ¬ e 2 := fun v103 => (H.a [2,3,4] (by decide)) v103 v24 v35 v115;
  let u113 : ¬ f 2 := fun v113 => (H.a [0,1,2] (by decide)) v101 v2 v13 v113;
  let v3 : g 0 2 := bc (fun u3 => (H.d [2] [] 0 [1,4] [] (by decide)) u103 u3 u23 u33);
  let v21 : g 2 0 := bc (fun u21 => (H.d [2] [] 1 [3,4] [] (by decide)) u113 u21 u22 u23);
  (H.o 0 2) v3 v21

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
    (four : l.length = 4 → k.length = 1 →
      ∀ p, Ear R B p → p.length = 4 → ∀ w, Simple R (Off B p) w → w.length ≤ 1) :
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

lemma noSingle [Inhabited V] (c : Core R B) (bd : Bound R B 4)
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
  have sz : (x :: (b ++ a)).length = 5 := by simp at ub len ⊢; omega
  obtain ⟨v,vk,_,mem,inj⟩ := number (B:=B) (k:=x :: (b ++ a)) (l:=[]) (t:=0) (r:=5) (by simpa using d.1.2.1)
    (by simpa using d.1.1) sz rfl
  have u : Setup R B 0 5 0 v := by
    refine ⟨c,mem,inj,?_,?_,?_,?_⟩
    · intro l hl
      have := c.cap l hl
      simp [Forbidden]; omega
    · simp [TestJ]
    · simp
    · intro q s valid opt ear ch
      rcases opt with ⟨_,no,_⟩|⟨vs,dis,g⟩
      · contradiction
      apply coverOther (t:=0) (r:=5) valid vs dis mem inj ch
      rcases g with ⟨_,_,h4⟩|⟨no,_⟩
      · rw [h4]
        exact bd _ (ear vs.1)
      · contradiction
  have e : RingPath R B ((List.range 5).map v) := by rw [vk]; exact d
  have ee := earData (q:=[0]) (v:=v) (R:=R) (B:=B) (by simp) (by
    have ht : v 0 = x := by
      have hh := hdMap v (show List.range 5 ≠ [] by decide)
      rw [vk] at hh
      exact (Option.some.inj hh).symm
    simpa [ht] using p)
  obtain ⟨y,z,j,k,r⟩ := e.2
  rw [hdMap (q:=List.range 5) v (by decide)] at j
  rw [tlMap (q:=List.range 5) v (by decide)] at k
  cases j
  cases k
  have o : Follow (arcs R v) (List.range 5)
      (R (v 4) (v 0) → Entry R B (v 0) → Entry (flip R) B (v 0) → False) := case05 u.rules
  exact takeSteps e.1.2.2 o r ee.1 ee.2


lemma Ear.pos (h : Ear R B l) : 0 < l.length := by
  obtain ⟨_,_,i,_⟩ := h.2
  exact List.length_pos_of_mem (front i)

lemma leftOver (c : Core R B) (h : MaxPath R (Off B l) k)
    (sm : l.length < 5) : 0 < k.length := by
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

lemma Bound.up {a b : ℕ} (h : Bound R B a) (w : a ≤ b) : Bound R B b :=
  fun _ p _ k => (h _ p _ k).trans w

lemma boundFour [Fintype V] [Inhabited V] (c : Core R B) : Bound R B 4 := by
  intro l e w sw
  obtain ⟨k,h⟩ := longest R (Off B l)
  apply (h.2 w sw).trans
  have z := wide c e h
  by_contra! v
  have b : k.length = 5 := by omega
  have lb := e.pos
  have ub := c.cap _ e
  refine rejectPath (m:=0) c e h ?_ ?_ ?_ ?_
  · rw [b]
    interval_cases l.length
    · exact @case15
    · exact @case25
    · exact @case35
    · exact @case45
    · exact @case55
  · intro p a
    have := c.cap _ a
    simp [Forbidden]; omega
  · simp [TestJ,b]
  · simp [b]

lemma banOne [Inhabited V] (c : Core R B) (b : Bound R B 4) : Ban R B 1 := by
  intro l e
  have ne : l.length ≠ 1 := by
    intro eq
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp eq
    exact noSingle c b e
  have := c.cap _ e
  simp [Forbidden]; omega

lemma boundThree [Fintype V] [Inhabited V] (c : Core R B)
    (b : Bound R B 4) (no : Ban R B 1) : Bound R B 3 := by
  intro l e w sw
  obtain ⟨k,h⟩ := longest R (Off B l)
  apply (h.2 w sw).trans
  have z := b l e k h.1
  by_contra! v
  have eq : k.length = 4 := by omega
  have lo := e.pos
  have ne := no _ e
  simp [Forbidden] at ne
  have lb : 2 ≤ l.length := by omega
  have ub := c.cap _ e
  refine rejectPath c e h ?_ no ?_ ?_
  · rw [eq]
    interval_cases l.length
    · exact @case24
    · exact @case34
    · exact @case44
    · exact @case54
  · intro j
    exact b.up (by unfold TestJ at j; omega)
  · simp [eq]

lemma fourLeft [Fintype V] [Inhabited V] (c : Core R B)
    (b : Bound R B 3) (no : Ban R B 1) :
    ∀ p, Ear R B p → p.length = 4 → ∀ w, Simple R (Off B p) w → w.length ≤ 1 := by
  intro p e eq w sw
  obtain ⟨k,h⟩ := longest R (Off B p)
  apply (h.2 w sw).trans
  have z := b p e k h.1
  by_contra! v
  refine rejectPath c e h ?_ no (fun _ => b.up (by omega)) (by intro _ _; omega)
  rw [eq]
  interval_cases k.length
  · exact @case42
  · exact @case43

lemma finishCore [Fintype V] [Inhabited V] (c : Core R B) : False := by
  have b4 := boundFour c
  have no := banOne c b4
  have b := boundThree c b4 no
  have fl := fourLeft c b no
  have n4 : ∀ p, Ear R B p → p.length ≠ 4 := by
    intro p e eq
    obtain ⟨k,h⟩ := longest R (Off B p)
    have u := fl p e eq k h.1
    have z := leftOver c h (by omega)
    have w : k.length = 1 := by omega
    exact rejectPath c e h (by rw [eq,w]; exact @case41) no
      (fun _ => b.up (by omega)) (fun _ _ => fl)
  have ban4 : Ban R B 4 := by
    intro p e
    have t := no p e
    have y := n4 p e
    simp [Forbidden] at t ⊢; omega
  have n3 : ∀ p, Ear R B p → p.length ≠ 3 := by
    intro p e eq
    obtain ⟨k,h⟩ := longest R (Off B p)
    have u := b p e k h.1
    have z := leftOver c h (by omega)
    refine rejectPath c e h ?_ ban4 (by simp [TestJ,eq]) (by simp [eq])
    rw [eq]
    interval_cases k.length
    · exact @case31
    · exact @case32
    · exact @case33
  have ban2 : Ban R B 2 := by
    intro p e
    have t := ban4 p e
    have y := n3 p e
    simp [Forbidden] at t ⊢; omega
  have n2 : ∀ p, Ear R B p → p.length ≠ 2 := by
    intro p e eq
    obtain ⟨k,h⟩ := longest R (Off B p)
    have u := b p e k h.1
    have z := leftOver c h (by omega)
    refine rejectPath c e h ?_ ban2 (by simp [TestJ,eq]) (by simp [eq])
    rw [eq]
    interval_cases k.length
    · exact @case21
    · exact @case22
    · exact @case23
  have all5 : ∀ p, Ear R B p → p.length = 5 := by
    intro p e
    have t := ban2 p e
    have y := n2 p e
    have u := e.pos
    simp [Forbidden] at t
    omega
  obtain ⟨p,e⟩ := c.someEar
  have eq := all5 p e
  obtain ⟨k,h⟩ := longest R (Off B p)
  have u := b p e k h.1
  by_cases sm : k.length ≤ 1
  · have ban3 : Ban R B 3 := by
      intro q a
      simp [Forbidden,all5 q a]
    refine rejectPath c e h ?_ ban3 (fun _ => b.up (by omega)) (by simp [eq])
    rw [eq]
    interval_cases k.length
    · exact @case50
    · exact @case51
  · have ge : 2 ≤ k.length := by omega
    refine rejectPath c e h ?_ no (fun _ => b.up (by omega)) (by simp [eq])
    rw [eq]
    interval_cases k.length
    · exact @case52
    · exact @case53

theorem solve (n : ℕ) (hn : 7 ≤ n) (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (o : IsOriented G) (s : IsStrong G)
    (d : ∀ v, 3 ≤ indegree G v ∧ 3 ≤ outdegree G v) :
    ∃ k, 7 ≤ k ∧ HasDirectedCycleOfLength G k := by
  let _ : Inhabited (Fin n) := ⟨⟨0,by omega⟩⟩
  let _ : DecidableRel (flip G.Adj) := fun x y => inferInstanceAs (Decidable (G.Adj y x))
  have di : Plenty G.Adj := plentyOf (R:=G.Adj) (fun x => (d x).1)
  have du : Plenty (flip G.Adj) := plentyOf (R:=flip G.Adj) (fun x => (d x).2)
  by_contra no
  have lim : ∀ l, RingPath G.Adj Set.univ l → l.length ≤ 6 := by
    intro l h
    by_contra! u
    exact no ⟨_,u,buildCycle h⟩
  obtain ⟨_,c⟩ := makeCore (R:=G.Adj) (by simpa using hn) o di du s lim
  exact finishCore c

end SevenArc
end

theorem OMA.solution : OMA.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R1_H1_R1.H2 := by
  intro n hn G inst o s d
  exact SevenArc.solve n hn G o s d
