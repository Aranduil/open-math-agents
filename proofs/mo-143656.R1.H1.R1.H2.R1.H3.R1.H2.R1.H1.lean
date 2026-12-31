import OMAReductions.R_mo_143656_R1_H1_R1_H2_R1_H3_R1_H2_R1

-- Credit: @sashaMSU
-- Source: the separation criterion in the parent reduction by @KirAnRumyantsev1.
open Finset
namespace ExposedClub
abbrev V (k : ℕ) := Fin (4*k)
abbrev Col := Fin 6
variable {k : ℕ}

structure Board (k : ℕ) where
  L : Fin 3 → V k → Fin k
  T : Finset (V k)
  four : ∀ i a, Nat.card {v // L i v = a} = 4
  deg : ∀ v ∈ T, (T.filter fun w => w ≠ v ∧ ∃ i, L i v = L i w).card = 9

namespace Board
variable (G : Board k)
abbrev E (x y) := ∃ i, G.L i x = G.L i y
def N (v) := G.T.filter fun w => w ≠ v ∧ G.E v w
def line (i) (v) := G.T.filter fun w => G.L i v = G.L i w
def K (C : Finset (V k)) := C ⊆ G.T ∧ C.card = 4 ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.E x y
def Row (C : Finset (V k)) := ∃ i a, ∀ x ∈ C, G.L i x = a
def P (v) (c : V k → Col) :=
  ((G.T.erase v : Finset _) : Set _).Pairwise (fun x y => G.E x y → c x ≠ c y)
def count (v) (c : V k → Col) (a : Col) := ((G.N v).filter (fun x => c x = a)).card
def S (v) (c : V k → Col) := univ.filter (fun a => G.count v c a = 1)
def X (v) (c : V k → Col) (C : Finset (V k)) :=
  v ∈ C ∧ G.K C ∧
  (∀ x ∈ C, ∀ y ∈ G.T, y ∉ C → G.E x y → c y ∉ G.S v c) ∧
  (∀ x ∈ C, x = v ∨ c x ∈ G.S v c) ∧
  (∀ x ∈ C, ∀ a ∉ G.S v c, ((G.N x).filter (fun z => z ∉ C ∧ c z = a)).card = 2)
variable {G} {C Q : Finset (V k)} {v x y z : V k} {i j : Fin 3} {c : V k → Col}
lemma sym (h : G.E x y) : G.E y x := by obtain ⟨i,h⟩ := h; exact ⟨i,h.symm⟩
lemma mem : y ∈ G.N x ↔ y ∈ G.T ∧ y ≠ x ∧ G.E x y := mem_filter
lemma ln : y ∈ G.line i x ↔ y ∈ G.T ∧ G.L i x = G.L i y := mem_filter
lemma P.ne (h : G.P v c) (xT : x ∈ G.T) (xv : x ≠ v) (yT : y ∈ G.T) (yv : y ≠ v)
    (xy : x ≠ y) (e : G.E x y) : c x ≠ c y :=
  h (mem_erase.mpr ⟨xv,xT⟩) (mem_erase.mpr ⟨yv,yT⟩) xy e
lemma lineBound (G : Board k) (v : V k) (i : Fin 3) : (G.line i v).card ≤ 4 := by
  have H := G.four i (G.L i v)
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at H
  rw [← H]
  exact card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _,(ln.mp hz).2.symm⟩

lemma swapSum {α β : Type} (U : Finset α) (W : Finset β)
    (r : α → β → Prop) [DecidableRel r] :
    ∑ x ∈ U, (W.filter (r x)).card = ∑ y ∈ W, (U.filter (fun x => r x y)).card := by
  have a (x) : (W.filter (r x)).card = ∑ y ∈ W, if r x y then 1 else 0 := by
    rw [← sum_filter]; simp
  have b (y) : (U.filter fun x => r x y).card = ∑ x ∈ U, if r x y then 1 else 0 := by
    rw [← sum_filter]; simp
  simp only [a,b]
  rw [sum_comm]

lemma uniform {α : Type} {D : Finset α} {g : α → ℕ} {m : ℕ}
    (l : ∀ i ∈ D, g i ≤ m) (tot : D.card*m ≤ ∑ i ∈ D, g i) (x) (hx : x ∈ D) :
    g x = m := by
  by_contra ne
  have t := sum_lt_sum (g:=fun _ => m) l ⟨x,hx,lt_of_le_of_ne (l x hx) ne⟩
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at t
  omega

lemma regular (tv : v ∈ G.T) :
    (∀ i, (G.line i v).card = 4) ∧
    ∀ x ∈ G.T, x ≠ v → ∀ i j, G.L i v = G.L i x → G.L j v = G.L j x → i = j := by
  let L := fun i => (G.N v).filter (fun x => G.L i v = G.L i x)
  have link (i) : (G.line i v).card = (L i).card + 1 := by
    have e : G.line i v = insert v (L i) := by
      ext x
      simp only [ln,mem_insert,L,mem_filter,mem]
      by_cases h : x = v
      · simp [h,tv]
      exact ⟨fun z => .inr ⟨⟨z.1,h,i,z.2⟩,z.2⟩,fun z =>
        ⟨(z.resolve_left h).1.1,(z.resolve_left h).2⟩⟩
    rw [e,card_insert_of_notMem (by simp [L,N])]
  have l (i) (_ : i ∈ (univ : Finset (Fin 3))) : (L i).card ≤ 3 := by
    have := G.lineBound v i
    rw [link] at this; omega
  let f := fun x => (univ.filter (fun i => G.L i v = G.L i x)).card
  have low (x) (hx : x ∈ G.N v) : 1 ≤ f x := by
    obtain ⟨i,hi⟩ := (mem.mp hx).2.2
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have eq : ∑ i, (L i).card = ∑ x ∈ G.N v, f x := swapSum univ _ (fun i x => G.L i v = G.L i x)
  have ct : (G.N v).card = 9 := G.deg v tv
  have t := sum_le_sum low
  simp only [sum_const,nsmul_eq_mul,mul_one,ct] at t
  have u := sum_le_sum l
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
  constructor
  · intro i
    rw [link,uniform (g:=fun j => (L j).card) l
      (by rw [card_univ,Fintype.card_fin,eq]; exact t) i (mem_univ _)]
  intro x xt xv i j hi hj
  have nx := mem.mpr ⟨xt,xv,show G.E v x from ⟨i,hi⟩⟩
  have le : f x ≤ 1 := by
    by_contra! h
    have s := sum_lt_sum low ⟨x,nx,h⟩
    simp only [sum_const,nsmul_eq_mul,mul_one,ct] at s
    omega
  exact card_le_one.mp le _ (mem_filter.mpr ⟨mem_univ _,hi⟩) _ (mem_filter.mpr ⟨mem_univ _,hj⟩)

/-- A vertex off a line can see at most two points of it. -/
lemma offLine {D : Finset (V k)} (_yt : y ∈ G.T) (away : G.L i x ≠ G.L i y)
    (sub : D ⊆ G.line i x) (all : ∀ z ∈ D, G.E y z) : D.card ≤ 2 := by
  let f (z) := (univ.filter (fun j => G.L j y = G.L j z)).card
  have lower (z) (hz : z ∈ D) : 1 ≤ f z := by
    obtain ⟨j,hj⟩ := all _ hz
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have upper (j) (_ : j ∈ (univ : Finset (Fin 3))) :
      (D.filter (fun z => G.L j y = G.L j z)).card ≤ if j = i then 0 else 1 := by
    by_cases h : j = i
    · subst j
      rw [if_pos rfl]
      suffices D.filter (fun z => G.L i y = G.L i z) = ∅ by simp [this]
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨zd,a⟩ := mem_filter.mp hz
      exact away ((ln.mp (sub zd)).2.trans a.symm)
    rw [if_neg h]
    apply card_le_one.mpr
    intro z hz t ht
    obtain ⟨zd,a⟩ := mem_filter.mp hz
    obtain ⟨td,b⟩ := mem_filter.mp ht
    obtain ⟨zt,lz⟩ := ln.mp (sub zd)
    obtain ⟨tt,lt⟩ := ln.mp (sub td)
    by_contra ne
    exact h ((regular zt).2 t tt (Ne.symm ne) j i (a.symm.trans b) (lz.symm.trans lt))
  have a := sum_le_sum lower
  have b := sum_le_sum upper
  have tot : ∑ j : Fin 3, (if j = i then (0:ℕ) else 1) = 2 := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    rw [sum_congr rfl (g:=fun _ => 1) (fun j hj => if_neg (mem_erase.mp hj).1)]
    simp [card_erase_of_mem]
  rw [tot,swapSum univ D (fun j z => G.L j y = G.L j z)] at b
  simpa using a.trans b

lemma K.limit (h : G.K C) (nr : ¬ G.Row C) (x) (i) :
    (C ∩ G.line i x).card ≤ 2 := by
  have e : ∃ y ∈ C, G.L i x ≠ G.L i y := by
    by_contra! e
    exact nr ⟨i,G.L i x,fun y hy => (e y hy).symm⟩
  obtain ⟨y,hy,l⟩ := e
  apply offLine (h.1 hy) l inter_subset_right
  intro z hz
  obtain ⟨zc,zl⟩ := mem_inter.mp hz
  exact h.2.2 _ hy _ zc fun e => l (e.symm ▸ (ln.mp zl).2)

lemma K.pair (h : G.K C) (nr : ¬ G.Row C) (xc : x ∈ C) (i : Fin 3) :
    (C ∩ G.line i x).card = 2 := by
  let D := fun j => C.filter (fun z => G.L j x = G.L j z)
  have link (j) : C ∩ G.line j x = D j := by
    ext z
    simp only [mem_inter,ln,D,mem_filter]
    exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,h.1 a.1,a.2⟩⟩
  have up (j) (_ : j ∈ (univ : Finset (Fin 3))) : (D j).card ≤ 2 :=
    (link j) ▸ h.limit nr x j
  rw [link]
  apply uniform up _ i (mem_univ _)
  rw [card_univ,Fintype.card_fin]
  unfold D
  rw [swapSum univ C (fun j z => G.L j x = G.L j z),
    ← sum_erase_add _ _ xc]
  have l (z) (hz : z ∈ C.erase x) :
      1 ≤ (univ.filter (fun j => G.L j x = G.L j z)).card := by
    obtain ⟨ne,zc⟩ := mem_erase.mp hz
    obtain ⟨j,hj⟩ := h.2.2 _ xc _ zc ne.symm
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have s := sum_le_sum l
  simp [card_erase_of_mem xc,h.2.1] at s
  simpa using s

lemma K.seen (h : G.K C) (nr : ¬ G.Row C) (xc : x ∈ C)
    (yt : y ∈ G.T) (yc : y ∉ C) (e : G.L i x = G.L i y) :
    C.filter (G.E y) = C ∩ G.line i x := by
  ext z
  rw [mem_filter,mem_inter]
  constructor
  · rintro ⟨zc,yz⟩
    refine ⟨zc,ln.mpr ⟨h.1 zc,?_⟩⟩
    by_contra away
    have d := offLine (h.1 zc) away (D:=insert y (C ∩ G.line i x))
      (insert_subset (ln.mpr ⟨yt,e⟩) inter_subset_right) (by
        intro t ht
        rcases mem_insert.mp ht with rfl | l
        · exact sym yz
        obtain ⟨tc,tl⟩ := mem_inter.mp l
        exact h.2.2 z zc t tc fun he => away (he.symm ▸ (ln.mp tl).2))
    rw [card_insert_of_notMem (by simp [yc]),h.pair nr xc] at d
    omega
  · rintro ⟨zc,l⟩
    exact ⟨zc,i,e.symm.trans (ln.mp l).2⟩

lemma K.hits (h : G.K C) (yt : y ∈ G.T) (yc : y ∉ C) : (C.filter (G.E y)).card ≤ 2 := by
  by_cases r : G.Row C
  · obtain ⟨i,a,l⟩ := r
    obtain ⟨x,xc⟩ := card_pos.mp (show 0 < C.card by rw [h.2.1]; decide)
    have sub : C ⊆ G.line i x :=
      fun z zc => ln.mpr ⟨h.1 zc,(l x xc).trans (l z zc).symm⟩
    have eq := eq_of_subset_of_card_le sub (by rw [h.2.1]; exact G.lineBound x i)
    have away : G.L i x ≠ G.L i y := fun e => yc (eq.symm ▸ ln.mpr ⟨yt,e⟩)
    exact offLine yt away (Subset.trans (filter_subset _ _) sub) fun _ hz => (mem_filter.mp hz).2
  by_contra! a
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (C.filter (G.E y)).card by omega)
  obtain ⟨wc,e⟩ := mem_filter.mp hw
  obtain ⟨i,l⟩ := sym e
  rw [h.seen r wc yt yc l,h.pair r wc] at a
  omega

lemma K.mate (h : G.K C) (nr : ¬ G.Row C) (xc : x ∈ C)
    (yt : y ∈ G.T) (yc : y ∉ C) (e : G.E x y) :
    ∃ z ∈ C, z ≠ x ∧ G.E z y := by
  obtain ⟨i,l⟩ := e
  obtain ⟨z,hz,ne⟩ := exists_mem_ne (s:=C.filter (G.E y))
    (by rw [h.seen nr xc yt yc l,h.pair nr xc]; decide) x
  exact ⟨z,(mem_filter.mp hz).1,ne,sym (mem_filter.mp hz).2⟩

lemma X.inj (h : G.X v c C) (p : G.P v c) : Set.InjOn c ↑(C.erase v) := by
  intro x hx y hy e
  obtain ⟨xv,xc⟩ := mem_erase.mp hx
  obtain ⟨yv,yc⟩ := mem_erase.mp hy
  have K := h.2.1
  by_contra ne
  exact p.ne (K.1 xc) xv (K.1 yc) yv ne (K.2.2 _ xc _ yc ne) e

lemma X.palette (h : G.X v c C) : G.S v c = (C.erase v).image c := by
  ext a
  constructor
  · intro l
    have r := (mem_filter.mp l).2
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((G.N v).filter fun z => c z = a).card from
      by change 0 < G.count v c a; omega)
    obtain ⟨nx,rfl⟩ := mem_filter.mp hx
    obtain ⟨xt,xv,e⟩ := mem.mp nx
    exact mem_image.mpr ⟨x,mem_erase.mpr ⟨xv,by
      by_contra xc; exact h.2.2.1 _ h.1 _ xt xc e l⟩,rfl⟩
  intro l
  obtain ⟨x,hx,rfl⟩ := mem_image.mp l
  obtain ⟨xv,xc⟩ := mem_erase.mp hx
  exact (h.2.2.2.1 _ xc).resolve_left xv

lemma X.three (h : G.X v c C) (p : G.P v c) : (G.S v c).card = 3 := by
  rw [h.palette,card_image_of_injOn (h.inj p),card_erase_of_mem h.1,h.2.1.2.1]

def Rigid (G : Board k) :=
  ∀ v ∈ G.T, ∀ c, G.P v c → ∃ C, G.X v c C

/-- With one vertex left uncoloured we can assign the three internal
colours in any order. -/
lemma X.place (h : G.X v c C) (p : G.P v c) (xc : x ∈ C) (yc : y ∈ C)
    (yx : y ≠ x) {a} (aS : a ∈ G.S v c) :
    ∃ b : V k → Col, Set.InjOn b ↑(C.erase x) ∧ (∀ t ∈ C.erase x, b t ∈ G.S v c) ∧ b y = a := by
  let e := Equiv.swap v x
  have move (t) (ht : t ∈ C.erase x) : e t ∈ C.erase v := by
    obtain ⟨tx,tc⟩ := mem_erase.mp ht
    by_cases tv : t = v
    · subst t
      simp [e,xc,tx.symm]
    rw [show e t = t from Equiv.swap_apply_of_ne_of_ne tv tx]
    exact mem_erase.mpr ⟨tv,tc⟩
  have inside (t) (ht : t ∈ C.erase x) : c (e t) ∈ G.S v c := by
    rw [h.palette]; exact mem_image_of_mem _ (move _ ht)
  let r := Equiv.swap (c (e y)) a
  refine ⟨fun t => r (c (e t)),?_,?_,by simp [r]⟩
  · intro l hl m hm E
    exact e.injective (h.inj p (move _ hl) (move _ hm) (r.injective E))
  intro t ht
  by_cases z : c (e t) = c (e y)
  · simpa [r,z] using aS
  by_cases g : c (e t) = a
  · simpa [r,g] using inside y (mem_erase.mpr ⟨yx,yc⟩)
  change r (c (e t)) ∈ G.S v c
  rw [show r (c (e t)) = c (e t) from Equiv.swap_apply_of_ne_of_ne z g]
  exact inside t ht

lemma X.fixed (h : G.X v c C) (rig : G.Rigid) (xc : x ∈ C)
    {d : V k → Col} (p : G.P x d) (inside : ∀ t ∈ C.erase x, d t ∈ G.S v c)
    (outside : ∀ t ∈ G.N x, t ∉ C → d t ∉ G.S v c) : G.X x d C := by
  obtain ⟨D,g⟩ := rig x (h.2.1.1 xc) d p
  have sub : C ⊆ D := by
    intro t tc
    by_cases tx : t = x
    · exact tx.symm ▸ g.1
    have nt := mem.mpr ⟨h.2.1.1 tc,tx,h.2.1.2.2 x xc t tc (Ne.symm tx)⟩
    have dt : d t ∈ G.S x d := by
      refine mem_filter.mpr ⟨mem_univ _,card_eq_one.mpr ⟨t,?_⟩⟩
      ext z
      rw [mem_singleton,mem_filter]
      refine ⟨fun l => ?_,by rintro rfl; exact ⟨nt,rfl⟩⟩
      obtain ⟨nz,col⟩ := l
      have zc : z ∈ C := by
        by_contra zz
        exact outside z nz zz (col.symm ▸ inside t (mem_erase.mpr ⟨tx,tc⟩))
      by_contra ne
      exact p.ne (h.2.1.1 zc) (mem.mp nz).2.1 (h.2.1.1 tc) tx ne
        (h.2.1.2.2 _ zc _ tc ne) col
    by_contra td
    exact g.2.2.1 _ g.1 _ (h.2.1.1 tc) td (mem.mp nt).2.2 dt
  rwa [eq_of_subset_of_card_le sub (by rw [h.2.1.2.1,g.2.1.2.1])]

lemma patch {b d : V k → Col} (_K : G.K C) (_xc : x ∈ C)
    (inj : Set.InjOn b ↑(C.erase x))
    (cross : ∀ t ∈ C.erase x, ∀ z ∈ G.T, z ∉ C → G.E t z → b t ≠ d z)
    (outer : ∀ t ∈ G.T, t ∉ C → ∀ z ∈ G.T, z ∉ C → t ≠ z → G.E t z → d t ≠ d z) :
    G.P x (fun y => if y ∈ C then b y else d y) := by
  intro t ht z hz ne e
  obtain ⟨tx,tt⟩ := mem_erase.mp ht
  obtain ⟨zx,zt⟩ := mem_erase.mp hz
  dsimp only
  split_ifs with tc zc zc
  · exact fun E => ne (inj (mem_erase.mpr ⟨tx,tc⟩) (mem_erase.mpr ⟨zx,zc⟩) E)
  · exact cross t (mem_erase.mpr ⟨tx,tc⟩) z zt zc e
  · exact (cross z (mem_erase.mpr ⟨zx,zc⟩) t tt tc (sym e)).symm
  exact outer t tt tc z zt zc ne e

lemma X.lock (h : G.X v c C) (p : G.P v c) (rig : G.Rigid)
    {w} (wt : w ∈ G.T) (wc : w ∉ C) (xc : x ∈ C) (e : G.E x w)
    (a) (aS : a ∈ G.S v c) :
    ∃ z ∈ G.N w, z ∉ C ∧ c z = a := by
  by_contra miss
  have two : 1 < (C.filter (fun y => ¬ G.E w y)).card := by
    have l := h.2.1.hits wt wc
    have f := card_filter_add_card_filter_not (s:=C) (G.E w)
    rw [h.2.1.2.1] at f
    omega
  obtain ⟨y,hy⟩ := card_pos.mp (lt_trans (by decide : 0 < 1) two)
  obtain ⟨z,hz,zy⟩ := exists_mem_ne two y
  obtain ⟨yc,ny⟩ := mem_filter.mp hy
  obtain ⟨zc,nz⟩ := mem_filter.mp hz
  obtain ⟨b,inj,sub,bz⟩ := h.place p yc zc zy aS
  let d := fun t => if t=w then a else c t
  let m := fun t => if t ∈ C then b t else d t
  have wdiff (t) (tt : t ∈ G.T) (tc : t ∉ C) (tw : t ≠ w) (et : G.E w t) : a ≠ c t :=
    fun r => miss ⟨t,mem.mpr ⟨tt,tw,et⟩,tc,r.symm⟩
  have proper : G.P y m := by
    apply patch h.2.1 yc inj
    · intro t ht r rt rc tr
      by_cases rw' : r = w
      · subst r
        rw [show d w = a from if_pos rfl,← bz]
        exact fun l => nz ((inj ht (mem_erase.mpr ⟨zy,zc⟩) l) ▸ sym tr)
      rw [show d r = c r from if_neg rw']
      exact fun l => h.2.2.1 _ (mem_erase.mp ht).2 r rt rc tr (l ▸ sub t ht)
    intro t tt tc r rt rc ne tr
    unfold d
    split_ifs with tw rw' rw'
    · exact (ne (tw.trans rw'.symm)).elim
    · subst t; exact wdiff _ rt rc rw' tr
    · subst r; exact (wdiff _ tt tc tw (sym tr)).symm
    exact p.ne tt (fun l => tc (l.symm ▸ h.1)) rt (fun l => rc (l.symm ▸ h.1)) ne tr
  have ins (t) (ht : t ∈ C.erase y) : m t ∈ G.S v c := by
    simpa [m,(mem_erase.mp ht).2] using sub t ht
  have out (t) (ht : t ∈ G.N y) (tc : t ∉ C) : m t ∉ G.S v c := by
    obtain ⟨tt,_,l⟩ := mem.mp ht
    have tw : t ≠ w := fun r => ny (r ▸ sym l)
    simpa [m,tc,d,tw] using h.2.2.1 _ yc t tt tc l
  have g := h.fixed rig yc proper ins out
  have bad := g.2.2.1 _ xc w wt wc e
  apply bad
  rw [g.palette]
  exact mem_image.mpr ⟨z,mem_erase.mpr ⟨zy,zc⟩,by simp [m,zc,bz,wc,d]⟩

def Far (G : Board k) (v) (Q : Finset (V k)) (w) :=
  (G.N w).filter (fun z => z ∉ Q ∧ ¬ G.E v z)

lemma K.farCap (h : G.K Q) (nr : ¬ G.Row Q) (vq : v ∈ Q) (wq : x ∈ Q)
    (wv : x ≠ v) : (G.Far v Q x).card ≤ 4 := by
  obtain ⟨i,l⟩ := h.2.2 _ vq _ wq wv.symm
  let D := G.line i v \ Q
  have ct : D.card = 2 := by
    unfold D
    rw [card_sdiff,h.pair nr vq,(regular (h.1 vq)).1]
  have sub : Q.erase x ∪ D ⊆ G.N x := by
    intro z hz
    rcases mem_union.mp hz with t|t
    · obtain ⟨ne,zq⟩ := mem_erase.mp t
      exact mem.mpr ⟨h.1 zq,ne,h.2.2 _ wq _ zq ne.symm⟩
    obtain ⟨zl,zq⟩ := mem_sdiff.mp t
    obtain ⟨zt,e⟩ := ln.mp zl
    exact mem.mpr ⟨zt,fun a => zq (a.symm ▸ wq),i,l.symm.trans e⟩
  have d : Disjoint (Q.erase x) D := disjoint_left.mpr fun z hz zd =>
    (mem_sdiff.mp zd).2 (mem_erase.mp hz).2
  have f : G.Far v Q x ⊆ G.N x \ (Q.erase x ∪ D) := by
    intro z hz
    obtain ⟨nz,zq,ne⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨nz,fun a => (mem_union.mp a).elim (fun t => zq (mem_erase.mp t).2)
      (fun t => ne ⟨i,(ln.mp (mem_sdiff.mp t).1).2⟩)⟩
  have u := card_le_card f
  rwa [card_sdiff_of_subset sub,card_union_of_disjoint d,ct,card_erase_of_mem wq,h.2.1,
    show (G.N x).card = 9 from G.deg _ (h.1 wq)] at u

/-- Count incidences with the external occurrences of each internal
colour. Each occurrence that meets the second clique hits it twice. -/
lemma saturation (h : G.X v c C) (p : G.P v c) (rig : G.Rigid)
    (q : G.K Q) (nr : ¬ G.Row Q) (xq : x ∈ Q) (xc : x ∈ C)
    (wc : (Q \ C).Nonempty) :
    (Q \ C).card = 3 ∧ ∀ w ∈ Q \ C, ∀ z ∈ G.Far x Q w, c z ∈ G.S v c := by
  let W := Q \ C
  let D := G.T.filter (fun z => z ∉ C ∧ c z ∈ G.S v c ∧ ∃ w ∈ W, G.E w z)
  have miss (z) (zd : z ∈ D) (y) (yc : y ∈ C) : ¬ G.E y z := by
    obtain ⟨zt,zc,a,_⟩ := mem_filter.mp zd
    exact fun e => h.2.2.1 _ yc _ zt zc e a
  have outside (z) (zd : z ∈ D) : z ∉ Q := by
    intro zq
    have zc := (mem_filter.mp zd).2.1
    exact miss z zd x xc (q.2.2 _ xq _ zq fun e => zc (e ▸ xc))
  have see (w) (hw : w ∈ W) (a) (ha : a ∈ G.S v c) :
      ∃ z ∈ D, G.E w z ∧ c z = a := by
    obtain ⟨wq,wc⟩ := mem_sdiff.mp hw
    obtain ⟨z,nz,zc,col⟩ := h.lock p rig (q.1 wq) wc xc
      (q.2.2 _ xq _ wq fun e => wc (e ▸ xc)) a ha
    obtain ⟨zt,_,e⟩ := mem.mp nz
    exact ⟨z,mem_filter.mpr ⟨zt,zc,col.symm ▸ ha,w,hw,e⟩,e,col⟩
  have twice (z) (zd : z ∈ D) : (W.filter (fun w => G.E w z)).card = 2 := by
    obtain ⟨zt,_,_,w,hw,⟨i,l⟩⟩ := mem_filter.mp zd
    have wq := (mem_sdiff.mp hw).1
    have e : W.filter (fun w => G.E w z) = Q.filter (G.E z) := by
      ext t
      simp only [W,mem_filter,mem_sdiff]
      exact ⟨fun a => ⟨a.1.1,sym a.2⟩,fun a =>
        ⟨⟨a.1,fun tc => miss z zd t tc (sym a.2)⟩,sym a.2⟩⟩
    rw [e,q.seen nr wq zt (outside z zd) l,q.pair nr wq]
  have low (a) (ha : a ∈ G.S v c) : 2 ≤ (D.filter (fun z => c z = a)).card := by
    obtain ⟨w,hw⟩ := wc
    obtain ⟨z,zd,_,za⟩ := see w hw a ha
    by_contra! l
    have sub : W ⊆ W.filter (fun t => G.E t z) := by
      intro t ht
      obtain ⟨r,rd,tr,ra⟩ := see t ht a ha
      have e : r = z := card_le_one.mp (by omega : (D.filter (fun y => c y = a)).card ≤ 1)
        _ (mem_filter.mpr ⟨rd,ra⟩) _ (mem_filter.mpr ⟨zd,za⟩)
      exact mem_filter.mpr ⟨ht,e ▸ tr⟩
    have small : W.card ≤ 2 := (card_le_card sub).trans_eq (twice z zd)
    have pair : ∀ t ∈ D, ∀ b ∈ W, G.E b t := by
      intro t td b bw
      have eq := eq_of_subset_of_card_le (filter_subset (fun b => G.E b t) W)
        (small.trans_eq (twice t td).symm)
      exact (mem_filter.mp (show b ∈ W.filter (fun b => G.E b t) by rwa [eq])).2
    have wh := (mem_sdiff.mp hw).1
    obtain ⟨b,bw,bn⟩ := exists_mem_ne (s:=W)
      (by have := card_filter_le W (fun t => G.E t z); rw [twice z zd] at this; omega) w
    have bq := (mem_sdiff.mp bw).1
    obtain ⟨i,li⟩ := q.2.2 _ wh _ bq bn.symm
    have dl : D ⊆ G.line i w \ Q := by
      intro t td
      have tt := (mem_filter.mp td).1
      obtain ⟨j,lj⟩ := pair t td w hw
      have hit : b ∈ Q.filter (G.E t) := mem_filter.mpr ⟨bq,sym (pair _ td _ bw)⟩
      rw [q.seen nr wh tt (outside _ td) lj] at hit
      have e := (regular (q.1 wh)).2 b (q.1 bq) bn i j li (ln.mp (mem_inter.mp hit).2).2
      exact mem_sdiff.mpr ⟨ln.mpr ⟨tt,e.symm ▸ lj⟩,outside t td⟩
    have du := card_le_card dl
    rw [card_sdiff,q.pair nr wh,(regular (q.1 wh)).1] at du
    have images : G.S v c ⊆ D.image c := by
      intro r hr
      obtain ⟨t,td,_,tr⟩ := see w hw r hr
      exact mem_image.mpr ⟨t,td,tr⟩
    have bnd := (card_le_card images).trans card_image_le
    rw [h.three p] at bnd
    omega
  have lower := sum_le_sum low
  rw [sum_card_fiberwise_eq_card_filter, sum_const,h.three p] at lower
  have six : 6 ≤ D.card := lower.trans (card_filter_le _ _)
  let cnt := fun w => (D.filter (G.E w)).card
  have link (w) (hw : w ∈ W) : D.filter (G.E w) ⊆ G.Far x Q w := by
    intro z hz
    obtain ⟨zd,e⟩ := mem_filter.mp hz
    have zq := outside z zd
    exact mem_filter.mpr ⟨mem.mpr ⟨(mem_filter.mp zd).1,
      fun r => zq (r.symm ▸ (mem_sdiff.mp hw).1),e⟩,zq,miss z zd x xc⟩
  have cap (w) (hw : w ∈ W) := q.farCap nr xq (mem_sdiff.mp hw).1
    (fun r => (mem_sdiff.mp hw).2 (r.symm ▸ xc))
  have up (w) (hw : w ∈ W) : cnt w ≤ 4 := (card_le_card (link w hw)).trans (cap w hw)
  have eq : ∑ w ∈ W, cnt w = D.card*2 := by
    unfold cnt
    rw [swapSum W D G.E,sum_congr rfl (g:=fun _ => 2) twice]; simp
  have l := sum_le_sum up
  rw [eq,sum_const,nsmul_eq_mul,Nat.cast_id] at l
  have sw : W ⊆ Q.erase x := fun w hw => mem_erase.mpr
    ⟨fun r => (mem_sdiff.mp hw).2 (r.symm ▸ xc),(mem_sdiff.mp hw).1⟩
  have ub := card_le_card sw
  rw [card_erase_of_mem xq,q.2.1] at ub
  refine ⟨show W.card = 3 by omega,fun w hw z hz => ?_⟩
  have ct := uniform up (by rw [eq]; omega) w hw
  have dz : z ∈ D.filter (G.E w) := by
    rw [eq_of_subset_of_card_le (link w hw) ((cap w hw).trans_eq ct.symm)]
    exact hz
  exact (mem_filter.mp (mem_filter.mp dz).1).2.2.1

lemma K.common (q : G.K Q) (nr : ¬ G.Row Q) (vq : v ∈ Q) (xq : x ∈ Q)
    (xv : x ≠ v) (yt : y ∈ G.T) (yq : y ∉ Q) (vy : G.E v y) (xy : G.E x y)
    (l : G.L i v = G.L i x) : G.L i v = G.L i y := by
  obtain ⟨j,e⟩ := vy
  have t : x ∈ Q.filter (G.E y) := mem_filter.mpr ⟨xq,sym xy⟩
  rw [q.seen nr vq yt yq e] at t
  have ij := (regular (q.1 vq)).2 x (q.1 xq) xv i j l (ln.mp (mem_inter.mp t).2).2
  exact ij.symm ▸ e

lemma K.unique (q : G.K Q) (_nr : ¬ G.Row Q) (vq : v ∈ Q)
    (yt : y ∈ G.T) (yq : y ∉ Q) (vy : G.E v y)
    {w z} (wq : w ∈ Q) (wv : w ≠ v) (wy : G.E w y)
    (zq : z ∈ Q) (zv : z ≠ v) (zy : G.E z y) : w = z := by
  have l := q.hits yt yq
  let D := Q.filter (G.E y)
  have vd : v ∈ D := mem_filter.mpr ⟨vq,sym vy⟩
  have s : (D.erase v).card ≤ 1 := by rw [card_erase_of_mem vd]; unfold D; omega
  exact card_le_one.mp s w (mem_erase.mpr ⟨wv,mem_filter.mpr ⟨wq,sym wy⟩⟩)
    z (mem_erase.mpr ⟨zv,mem_filter.mpr ⟨zq,sym zy⟩⟩)

lemma lonely (h : G.K C) (nc : ¬ G.Row C) (q : G.K Q) (nq : ¬ G.Row Q)
    (vc : v ∈ C) (vq : v ∈ Q) (meet : C ∩ Q = {v})
    (xq : x ∈ Q) (xv : x ≠ v)
    {y z} (yt : y ∈ G.T) (yc : y ∉ C) (yq : y ∉ Q) (vy : G.E v y) (xy : G.E x y)
    (zt : z ∈ G.T) (zc : z ∉ C) (zq : z ∉ Q) (vz : G.E v z) (xz : G.E x z) : y = z := by
  obtain ⟨i,l⟩ := q.2.2 _ vq _ xq xv.symm
  let R := G.line i v
  have one : (C ∩ R) ∩ (Q ∩ R) = {v} := by
    rw [show (C ∩ R) ∩ (Q ∩ R) = (C ∩ Q) ∩ R by ext; simp,meet]
    exact inter_eq_left.mpr (singleton_subset_iff.mpr (ln.mpr ⟨h.1 vc,rfl⟩))
  have ct := card_union_add_card_inter (C ∩ R) (Q ∩ R)
  have c1 : (C ∩ R).card = 2 := h.pair nc vc i
  have c2 : (Q ∩ R).card = 2 := q.pair nq vq i
  rw [one,card_singleton,c1,c2] at ct
  have b : (R \ ((C ∩ R) ∪ (Q ∩ R))).card ≤ 1 := by
    rw [card_sdiff_of_subset (union_subset inter_subset_right inter_subset_right)]
    have u : R.card ≤ 4 := G.lineBound v i
    omega
  apply card_le_one.mp b
  · exact mem_sdiff.mpr ⟨ln.mpr ⟨yt,q.common nq vq xq xv yt yq vy xy l⟩,by simp [yc,yq]⟩
  · exact mem_sdiff.mpr ⟨ln.mpr ⟨zt,q.common nq vq xq xv zt zq vz xz l⟩,by simp [zc,zq]⟩

lemma X.balance (h : G.X v c C) (x) (xc : x ∈ C) (a) (ha : a ∉ G.S v c) :
    ((G.N x).filter (fun z => z ∉ C ∧ c z = a)).card = 2 := h.2.2.2.2 _ xc _ ha

lemma X.preserve (h : G.X v c C) (rig : G.Rigid)
    {d : V k → Col} (p' : G.P v d)
    (agree : ∀ t ∈ C, d t = c t)
    (out : ∀ t ∈ G.N v, t ∉ C → d t ∉ G.S v c)
    (xc : x ∈ C) (wt : y ∈ G.T) (wc : y ∉ C) (xy : G.E x y)
    (l : ∀ z ∈ G.N x, z ∉ C → z ≠ y → d z = c z) : d y = c y := by
  have H := h.fixed rig h.1 p' (fun t ht => by
    obtain ⟨ne,tc⟩ := mem_erase.mp ht
    rw [agree _ tc]
    exact (h.2.2.2.1 _ tc).resolve_left ne) out
  have eq : G.S v d = G.S v c := by
    rw [H.palette,h.palette]
    exact image_congr (fun t ht => agree t (mem_erase.mp ht).2)
  have a := h.2.2.1 _ xc _ wt wc xy
  have b := H.balance _ xc _ (show c y ∉ G.S v d by rwa [eq])
  by_contra ne
  have sub : (G.N x).filter (fun z => z ∉ C ∧ d z = c y) ⊆
      (G.N x).filter (fun z => z ∉ C ∧ c z = c y) := by
    intro z hz
    obtain ⟨nz,zc,e⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨nz,zc,(l z nz zc fun r => ne (r ▸ e)).symm.trans e⟩
  have e := eq_of_subset_of_card_le sub (by rw [b,h.balance _ xc _ a])
  have ny := mem.mpr ⟨wt,show y ≠ x from fun r => wc (r.symm ▸ xc),xy⟩
  exact ne (mem_filter.mp (e.symm ▸ (show y ∈ (G.N x).filter (fun z => z ∉ C ∧ c z = c y)
    from mem_filter.mpr ⟨ny,wc,rfl⟩))).2.2

lemma threeCycle {W : Finset (V k)} (size : W.card = 3) {f : V k → V k}
    (maps : ∀ t ∈ W, f t ∈ W) (ne : ∀ t ∈ W, f t ≠ t)
    (inj : Set.InjOn f ↑W) (x) (hx : x ∈ W) : f (f x) ≠ x := by
  intro l
  have fx := maps _ hx
  have card : ((W.erase x).erase (f x)).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne x hx,fx⟩),card_erase_of_mem hx,size]
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((W.erase x).erase (f x)).card by omega)
  obtain ⟨a,h⟩ := mem_erase.mp hz
  obtain ⟨b,zw⟩ := mem_erase.mp h
  have n1 : f z ≠ f x := fun e => b (inj zw hx e)
  have n2 : f z ≠ x := fun e => a (inj zw fx (e.trans l.symm))
  exact ne _ zw (card_le_one.mp card.le _ (mem_erase.mpr ⟨n1,mem_erase.mpr ⟨n2,maps _ zw⟩⟩) _ hz)

lemma X.two (h : G.X v c C) (xc : x ∈ C) (wt : y ∈ G.T) (wc : y ∉ C)
    (xy : G.E x y) : ∃ t ∈ G.N x, t ∉ C ∧ c t = c y ∧ t ≠ y ∧
      ∀ z ∈ G.N x, z ∉ C → z ≠ y → c z = c y → z = t := by
  let D := (G.N x).filter (fun z => z ∉ C ∧ c z = c y)
  have ct : D.card = 2 := h.balance _ xc _ (h.2.2.1 _ xc _ wt wc xy)
  have yd : y ∈ D := mem_filter.mpr ⟨mem.mpr ⟨wt,fun l => wc (l.symm ▸ xc),xy⟩,wc,rfl⟩
  have one : (D.erase y).card = 1 := by rw [card_erase_of_mem yd,ct]
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (D.erase y).card by omega)
  obtain ⟨ty,td⟩ := mem_erase.mp ht
  obtain ⟨nt,tc,e⟩ := mem_filter.mp td
  exact ⟨t,nt,tc,e,ty,fun z nz zc zy col =>
    card_le_one.mp one.le _ (mem_erase.mpr ⟨zy,mem_filter.mpr ⟨nz,zc,col⟩⟩) _ ht⟩

/-- Each of the three external colours has a second occurrence at v,
blocking exactly one other vertex of the second clique. These blocks
form a fixed-point-free permutation on three points. -/
lemma rotate (h : G.X v c C) (p : G.P v c) (rig : G.Rigid)
    (nc : ¬ G.Row C) (q : G.K Q) (nq : ¬ G.Row Q)
    (meet : C ∩ Q = {v}) : False := by
  classical
  let W := Q \ C
  have vc := h.1
  have K := h.2.1
  have vq : v ∈ Q := (mem_inter.mp (show v ∈ C ∩ Q by rw [meet]; simp)).2
  have size : W.card = 3 := by
    unfold W
    rw [card_sdiff,meet,card_singleton,q.2.1]
  have wn : W.Nonempty := card_pos.mp (by omega)
  have far := (saturation h p rig q nq vq vc wn).2
  have wq (w) (hw : w ∈ W) := (mem_sdiff.mp hw).1
  have wc (w) (hw : w ∈ W) := (mem_sdiff.mp hw).2
  have wt (w) (hw : w ∈ W) := q.1 (wq w hw)
  have wv (w) (hw : w ∈ W) : w ≠ v := fun e => wc w hw (e.symm ▸ vc)
  have vw (w) (hw : w ∈ W) := q.2.2 _ vq _ (wq w hw) (wv w hw).symm
  have notS (w) (hw : w ∈ W) := h.2.2.1 _ vc _ (wt w hw) (wc w hw) (vw w hw)
  have inj : Set.InjOn c ↑W := by
    intro w hw z hz e
    by_contra l
    exact p.ne (wt _ hw) (wv _ hw) (wt _ hz) (wv _ hz) l (q.2.2 _ (wq _ hw) _ (wq _ hz) l) e
  have part (z) (zq : z ∈ Q) (zv : z ≠ v) : z ∈ W := by
    exact mem_sdiff.mpr ⟨zq,fun zc => zv (mem_singleton.mp
      (meet ▸ (show z ∈ C ∩ Q from mem_inter.mpr ⟨zc,zq⟩)))⟩
  have next (w) : ∃ b, w ∈ W → b ∈ W ∧ b ≠ w ∧
      ∃ t ∈ G.N v, t ∉ C ∧ t ∉ Q ∧ G.E b t ∧ c t = c w ∧
        ∀ z ∈ G.N v, z ∉ C → z ≠ w → c z = c w → z = t := by
    by_cases hw : w ∈ W
    · obtain ⟨t,nt,tc,col,tw,un⟩ := h.two vc (wt w hw) (wc w hw) (vw w hw)
      obtain ⟨tt,tv,vt⟩ := mem.mp nt
      have tq : t ∉ Q := fun j => tw (inj (part _ j tv) hw col)
      obtain ⟨b,bq,bv,bt⟩ := q.mate nq vq tt tq vt
      have bw : b ≠ w := by
        rintro rfl
        exact p.ne tt tv (wt _ hw) (wv _ hw) tw (sym bt) col
      exact ⟨b,fun _ => ⟨part _ bq bv,bw,t,nt,tc,tq,bt,col,un⟩⟩
    exact ⟨w,fun r => (hw r).elim⟩
  let f := fun w => (next w).choose
  have prop (w) (hw : w ∈ W) := (next w).choose_spec hw
  have maps (w) (hw : w ∈ W) : f w ∈ W := (prop w hw).1
  have ne (w) (hw : w ∈ W) : f w ≠ w := (prop w hw).2.1
  have fi : Set.InjOn f ↑W := by
    intro w hw z hz eq
    obtain ⟨a,na,ac,aq,fa,ca,_⟩ := (prop w hw).2.2
    obtain ⟨b,nb,bc,bq,fb,cb,_⟩ := (prop z hz).2.2
    change G.E (f z) b at fb
    rw [← eq] at fb
    obtain ⟨at',_,va⟩ := mem.mp na
    obtain ⟨bt,_,vb⟩ := mem.mp nb
    have e := lonely K nc q nq vc vq meet (wq _ (maps w hw)) (wv _ (maps w hw))
      at' ac aq va fa bt bc bq vb fb
    exact inj hw hz (ca.symm.trans ((congrArg c e).trans cb))

  let d := fun w => if w ∈ W then c (f w) else c w
  have cross (w) (hw : w ∈ W) (z) (zt : z ∈ G.T) (zv : z ≠ v)
      (zw : z ∉ W) (wz : G.E w z) : c (f w) ≠ c z := by
    intro col
    have zq : z ∉ Q := fun l => zw (part z l zv)
    have zc : z ∉ C := fun l => notS _ (maps w hw)
      (col.symm ▸ (h.2.2.2.1 z l).resolve_left zv)
    by_cases e : G.E v z
    · obtain ⟨t,nt,tc,tq,edge,ct,un⟩ := (prop (f w) (maps w hw)).2.2
      have nz := mem.mpr ⟨zt,zv,e⟩
      have l : z = t := un z nz zc (fun r => zw (r.symm ▸ maps w hw)) col.symm
      change G.E (f (f w)) t at edge
      rw [← l] at edge
      exact threeCycle size maps ne fi w hw (q.unique nq vq zt zq e
        (wq _ (maps _ (maps w hw))) (wv _ (maps _ (maps w hw))) edge
        (wq _ hw) (wv _ hw) wz)
    · have nz : z ∈ G.N w := mem.mpr ⟨zt,fun r => zw (r.symm ▸ hw),wz⟩
      exact notS _ (maps w hw) (col.symm ▸ far w hw z (mem_filter.mpr ⟨nz,zq,e⟩))
  have p' : G.P v d := by
    intro w hw z hz l wz
    obtain ⟨a,b⟩ := mem_erase.mp hw
    obtain ⟨i,j⟩ := mem_erase.mp hz
    unfold d
    split_ifs with m n n
    · exact fun r => l (fi m n (inj (maps _ m) (maps _ n) r))
    · exact cross w m z j i n wz
    · exact (cross z n w b a m (sym wz)).symm
    · exact p.ne b a j i l wz
  have agree (z) (zc : z ∈ C) : d z = c z := if_neg fun l => wc z l zc
  have out (z) (nz : z ∈ G.N v) (zc : z ∉ C) : d z ∉ G.S v c := by
    unfold d
    split
    · exact notS _ (maps _ ‹_›)
    · exact h.2.2.1 _ vc _ (mem.mp nz).1 zc (mem.mp nz).2.2
  obtain ⟨w,hw⟩ := wn
  obtain ⟨x,xc,xv,xw⟩ := K.mate nc vc (wt w hw) (wc w hw) (vw w hw)
  have xq : x ∉ Q := fun l => xv (mem_singleton.mp
    (meet ▸ (show x ∈ C ∩ Q from mem_inter.mpr ⟨xc,l⟩)))
  have l : d w = c w := by
    apply h.preserve rig p' agree out xc (wt w hw) (wc w hw) xw
    intro z nz zc zw
    apply if_neg
    intro hz
    exact zw (q.unique nq vq (K.1 xc) xq (K.2.2 _ vc _ xc xv.symm)
      (wq _ hz) (wv _ hz) (sym (mem.mp nz).2.2) (wq _ hw) (wv _ hw) (sym xw))
  rw [show d w = c (f w) from if_pos hw] at l
  exact ne w hw (inj (maps w hw) hw l)

lemma separate (h : G.X v c C) (p : G.P v c) (rig : G.Rigid)
    (q : G.K Q) (diff : C ≠ Q) :
    (G.Row C → (C ∩ Q).card ≤ 1) ∧ (¬ G.Row C → ¬ G.Row Q → C ∩ Q ≠ {v}) := by
  refine ⟨?_,fun a b r => rotate h p rig a q b r⟩
  intro row
  by_contra! big
  obtain ⟨x,hx⟩ := card_pos.mp (lt_trans (by decide : 0 < 1) big)
  obtain ⟨xc,xq⟩ := mem_inter.mp hx
  by_cases r : G.Row Q
  · obtain ⟨y,hy,ne⟩ := exists_mem_ne big x
    obtain ⟨yc,yq⟩ := mem_inter.mp hy
    obtain ⟨i,a,A⟩ := row
    obtain ⟨j,b,B⟩ := r
    have ij := (regular (q.1 xq)).2 y (q.1 yq) ne i j
      ((A x xc).trans (A y yc).symm) ((B x xq).trans (B y yq).symm)
    subst j
    have eq : C = G.line i x := eq_of_subset_of_card_le
      (fun z hz => ln.mpr ⟨h.2.1.1 hz,(A x xc).trans (A z hz).symm⟩)
      (by rw [h.2.1.2.1]; exact G.lineBound x i)
    have eqQ : Q = G.line i x := eq_of_subset_of_card_le
      (fun z hz => ln.mpr ⟨q.1 hz,(B x xq).trans (B z hz).symm⟩)
      (by rw [q.2.1]; exact G.lineBound x i)
    exact diff (eq.trans eqQ.symm)
  · have wc : (Q \ C).Nonempty := by
      by_contra empty
      have sub : Q ⊆ C := by
        intro z hz
        by_contra a
        exact empty ⟨z,mem_sdiff.mpr ⟨hz,a⟩⟩
      exact diff (eq_of_subset_of_card_le sub (by rw [q.2.1,h.2.1.2.1])).symm
    have l := (saturation h p rig q r xq xc wc).1
    rw [card_sdiff,q.2.1] at l
    omega
end Board
end ExposedClub

open ExposedClub
theorem OMA.solution : OMA.R_mo_143656_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro k L four _ T
  dsimp only
  intro deg _ ex
  let G : Board k := ⟨L,T,four,deg⟩
  have rig : G.Rigid := ex
  intro v hv c p C Q h q ne
  exact Board.separate (G:=G) (v:=v) (c:=c) (C:=C) (Q:=Q) h p rig q ne


