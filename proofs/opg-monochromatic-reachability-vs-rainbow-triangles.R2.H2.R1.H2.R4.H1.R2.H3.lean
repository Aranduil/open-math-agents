import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2

-- Proof opg-monochromatic-reachability-vs-rainbow-triangles.R2.H2.R1.H2.R4.H1.R2.H3
-- Credit: @Dirac-sea1
-- Source: https://openproblemgarden.org/op/monochromatic_reachability_vs_rainbow_triangles
-- SPDX-License-Identifier: Apache-2.0

/-!
# Unique path colours force a monochromatic source

This proves the third premise of the reduction of the two-arc case.
The first two premises allow multiple path colours and remain separate.
The main lemma uses only the tournament, the directed triangle condition,
and uniqueness of the colour of positive walks for each distinct pair.

* Minimise among tournaments with those properties and no source.
  Reverse outgoing arcs of one vertex in a monochromatic component.
  No new rainbow triangle is possible, and deletion then shows that
  every colour relation is strict.
* Compare by a-reach or reversed b-reach. A shortest comparison return
  to a dual arrow has two parity strings on the spanning cycle.
  An interval argument would force opposite tournament arcs.
  This makes each comparison component a chain in the remaining colour.
* Take the highest pair of levels where that chain property fails.
  The upper vertices incomparable with a fixed lower vertex form a
  consecutive block on the cycle. At the first such block, interval
  containment and a final crossing force a rainbow triangle.

The spanning cycle and minimality argument use ideas of Shen Minggang
and Georgakopoulos and Sprüssel, On 3-coloured tournaments,
arXiv:0904.1967, §2. Original formalization by @LAPRAI. We use crossing
from @zxcipo753 in R4. Minimality is internal to this proof. The marked
configuration need not survive passage to the smaller tournament.
-/

namespace RainbowUnique

open Relation
open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles
open OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4 (crossing)

variable {V : Type}

section

/-- A tournament with unique path colours. -/
structure Frame (V : Type) where
  E : Fin 3 → V → V → Prop
  loop : ∀ {i x}, E i x x → False
  opp : ∀ {i j x y}, E i x y → E j y x → False
  total : ∀ {x y : V}, x ≠ y → (∃ i, E i x y) ∨ ∃ i, E i y x
  nr : ∀ {x y z i j k}, E i x y → E j y z → E k z x → i ≠ j → j ≠ k → i = k
  one : ∀ {i j x y}, x ≠ y → TransGen (E i) x y → TransGen (E j) x y → i = j

variable {F : Frame V} {f : V → V} {x y z t u v w : V} {a b k i j : Fin 3}

abbrev Frame.R (F : Frame V) (i : Fin 3) := TransGen (F.E i)

def Frame.Source (F : Frame V) : Prop :=
  ∃ v, ∀ w, w ≠ v → ∃ i, F.R i v w

lemma Frame.ne (F : Frame V) (e : F.E i x y) : x ≠ y := by
  rintro rfl
  exact F.loop e

lemma Frame.orient (F : Frame V) (h : x ≠ y) (no : ∀ i, F.E i y x → False) :
    ∃ i, F.E i x y := by
  rcases F.total h with e | ⟨i,e⟩
  · exact e
  · exact (no i e).elim

lemma Frame.adj (F : Frame V) (xy : x ≠ y) : (∃ i, F.R i x y) ∨ ∃ i, F.R i y x := by
  rcases F.total xy with ⟨i,e⟩ | ⟨i,e⟩
  · exact .inl ⟨i,.single e⟩
  · exact .inr ⟨i,.single e⟩

def Frame.sub (F : Frame V) (S : Set V) : Frame S where
  E i x y := F.E i x.val y.val
  loop h := F.loop h
  opp h g := F.opp h g
  total h := F.total (fun eq => h (Subtype.ext eq))
  nr h g r := F.nr h g r
  one h p q := F.one (fun eq => h (Subtype.ext eq))
    (TransGen.lift (p := F.E _) (fun x : S => x.val) (fun _ _ h => h) _ _ p)
    (TransGen.lift (p := F.E _) (fun x : S => x.val) (fun _ _ h => h) _ _ q)

structure Cycle (F : Frame V) (f : V → V) : Prop where
  orbit : ∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ
  edge : ∀ v, ∃ i, F.E i (f v) v
  hit : ∀ {v w}, v ≠ w → ((∃ i, F.R i v w) ↔ w ≠ f v)

structure Strict (F : Frame V) (f : V → V) : Prop extends Cycle F f where
  irr : ∀ {i x}, F.R i x x → False

lemma Cycle.perm [Fintype V] (C : Cycle F f) : Function.Bijective f := by
  have su : Function.Surjective f := by
    intro x
    have h := C.orbit (Set.range f) ⟨f x, x, rfl⟩ (fun v _ => ⟨v, rfl⟩)
    exact (show x ∈ Set.range f from h.symm ▸ Set.mem_univ x)
  exact ⟨Finite.injective_iff_surjective.mpr su, su⟩

lemma Cycle.diff (C : Cycle F f) (v) : f v ≠ v := by
  obtain ⟨_,e⟩ := C.edge v
  exact F.ne e

lemma Cycle.miss (C : Cycle F f) (p : F.R i x (f x)) : False :=
  ((C.hit (C.diff x).symm).mp ⟨i,p⟩) rfl

lemma Cycle.not_back (C : Cycle F f) (h : f x = y) (p : F.R i x y) : False :=
  C.miss (h.symm ▸ p)

lemma Strict.ne (C : Strict F f) (p : F.R i x y) : x ≠ y := by
  rintro rfl
  exact C.irr p

lemma Strict.asym (C : Strict F f) (p : F.R i x y) (q : F.R i y x) : False :=
  C.irr (p.trans q)

lemma Strict.uniq (C : Strict F f) (p : F.R i x y) (q : F.R j x y) : i = j :=
  F.one (C.ne p) p q

lemma Strict.clash (C : Strict F f) (ij : i ≠ j) (p : F.R i x y) (q : F.R j x y) : False :=
  ij (C.uniq p q)

lemma Strict.arc (C : Strict F f) (p : F.R i x y) (e : F.E j x y) : F.E i x y :=
  C.uniq (TransGen.single e) p ▸ e

lemma third (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (ia : i ≠ a) (ib : i ≠ b) : i = k := by omega

lemma colours (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k) (i : Fin 3) :
    i = a ∨ i = b ∨ i = k := by omega

lemma Frame.cover (F : Frame V) (p : F.R i x y)
    (empty : ∀ r, F.R i x r → F.R i r y → False) : F.E i x y := by
  cases p with
  | single e => exact e
  | tail g e => exact (empty _ g (.single e)).elim

/-- In a minimal example proper nonempty sets have induced sources. -/
def Frame.Small (F : Frame V) : Prop :=
  ∀ S : Set V, S.Nonempty → S ≠ Set.univ → (F.sub S).Source

lemma Frame.lift (F : Frame V) {S : Set V} {s t : S} (p : (F.sub S).R i s t) :
    F.R i s.val t.val :=
  TransGen.lift (p := F.E i) (fun a : S => a.val) (fun _ _ h => h) _ _ p


lemma Frame.minimal (F : Frame V) [Fintype V] (small : F.Small) (bad : ¬ F.Source) :
    ∃ f, Cycle F f := by
  classical
  have fail (v : V) : ∃ w, v ≠ w ∧ ¬ ∃ i, F.R i v w := by
    by_contra no
    exact bad ⟨v, fun w h => Classical.byContradiction fun hn => no ⟨w,h.symm,hn⟩⟩
  choose g miss using fail
  have base (S : Set V) (hne : S.Nonempty) (hs : S ≠ Set.univ) :
      ∃ v ∈ S, ∀ w ∈ S, w ≠ v → ∃ i, F.R i v w := by
    obtain ⟨v,h⟩ := small S hne hs
    refine ⟨v.val,v.property,fun w hw nw => ?_⟩
    obtain ⟨i,p⟩ := h ⟨w,hw⟩ (fun e => nw (congrArg Subtype.val e))
    exact ⟨i,F.lift p⟩
  have orb (S : Set V) (hne : S.Nonempty) (hc : ∀ v ∈ S, g v ∈ S) : S = Set.univ := by
    by_contra ns
    obtain ⟨v,hv,p⟩ := base S hne ns
    exact (miss v).2 (p (g v) (hc v hv) (miss v).1.symm)
  have del (w : V) : ∃ v, g v = w ∧ ∀ t, t ≠ w → t ≠ v → ∃ i, F.R i v t := by
    obtain ⟨v,_,p⟩ := base {t | t ≠ w} ⟨g w,(miss w).1.symm⟩
      (fun e => (show w ∈ {t | t ≠ w} from e.symm ▸ Set.mem_univ w) rfl)
    exact ⟨v,Classical.byContradiction fun h => (miss v).2 (p _ h (miss v).1.symm),p⟩
  have inj : Function.Injective g := Finite.injective_iff_surjective.mpr
    (fun w => (del w).imp fun _ h => h.1)
  refine ⟨g,orb,fun v => F.orient (miss v).1.symm
    (fun i e => (miss v).2 ⟨i,.single e⟩),?_⟩
  intro v w vw
  refine ⟨fun h eq => (miss v).2 (eq ▸ h), fun nw => ?_⟩
  obtain ⟨u,gu,hu⟩ := del (g v)
  have uv := inj gu
  subst u
  exact hu w nw vw.symm

end

section

variable {F : Frame V} {f : V → V} {x y z t u v w : V} {a b k i j : Fin 3}

/-- A switched arc cannot participate in a new rainbow. -/
lemma Frame.no_rain (F : Frame V) (vu : F.E k v u) (uv : F.R k u v)
    (vt : F.E a v t) (tu : F.E b t u) (ak : a ≠ k) (bk : b ≠ k) : False := by
  obtain ⟨p,q,h,pq,g,⟨j,tp⟩,nq⟩ :=
    crossing (P := fun x => ∃ j, F.E j t x) uv ⟨_,tu⟩ (by
      rintro ⟨_,tv⟩
      exact F.opp vt tv)
  have vu' : F.R k v u := .single vu
  have vq : F.R k v q := TransGen.trans_left vu' (h.tail pq)
  have qt : q ≠ t := fun e => ak (F.one (F.ne vt) (.single vt) (e ▸ vq))
  obtain ⟨i,e⟩ := F.orient qt (fun i h => nq ⟨i,h⟩)
  have ik : i ≠ k := fun he =>
    ak (F.one (F.ne vt) (.single vt) (vq.tail (he ▸ e)))
  have jk : j ≠ k := fun he =>
    bk (F.one (F.ne tu) (.single tu) ((TransGen.head' (he ▸ tp) (g.head pq)).tail vu))
  have eq := F.nr tp pq e jk ik.symm
  have back : F.R k q p := TransGen.trans_left (TransGen.trans_right g vu') h
  exact ik (F.one (F.ne pq).symm (TransGen.tail (.single e) (eq ▸ tp)) back)

def Frame.Turn (F : Frame V) (k : Fin 3) (v : V) (i : Fin 3) (x y : V) : Prop :=
  (F.E i x y ∧ ¬ (x = v ∧ i = k ∧ F.R k y v)) ∨
  (y = v ∧ i = k ∧ F.E k v x ∧ F.R k x v)

lemma Frame.old (F : Frame V) (p : TransGen (F.Turn k v i) x y) : F.R i x y := by
  have edge {s t} (e : F.Turn k v i s t) : F.R i s t := by
    rcases e with ⟨h,_⟩ | ⟨rfl,rfl,_,h⟩
    · exact .single h
    · exact h
  induction p with
  | single e => exact edge e
  | tail _ e ih => exact ih.trans (edge e)

lemma Frame.turn_ne (F : Frame V) (e : F.Turn k v i x y) : x ≠ y := by
  rcases e with ⟨h,_⟩ | ⟨rfl,_,h,_⟩
  · exact F.ne h
  · exact (F.ne h).symm

def Frame.flip (F : Frame V) (k : Fin 3) (v : V) : Frame V where
  E := F.Turn k v
  loop h := F.turn_ne h rfl
  opp := by
    intro i j x y p q
    rcases p with ⟨e,ne⟩ | ⟨rfl,rfl,e,g⟩ <;> rcases q with ⟨h,nh⟩ | ⟨z,_,h,gh⟩
    · exact F.opp e h
    · subst x
      exact ne ⟨rfl,F.one (F.ne e) (.single e) (.single h),gh⟩
    · exact nh ⟨rfl,F.one (F.ne h) (.single h) (.single e),g⟩
    · exact F.ne e z.symm
  total := by
    intro x y ne
    rcases F.total ne with ⟨l,e⟩ | ⟨l,e⟩
    · by_cases h : x = v ∧ l = k ∧ F.R k y v
      · obtain ⟨rfl,rfl,g⟩ := h
        exact .inr ⟨_,.inr ⟨rfl,rfl,e,g⟩⟩
      · exact .inl ⟨_,.inl ⟨e,h⟩⟩
    · by_cases h : y = v ∧ l = k ∧ F.R k x v
      · obtain ⟨rfl,rfl,g⟩ := h
        exact .inl ⟨_,.inr ⟨rfl,rfl,e,g⟩⟩
      · exact .inr ⟨_,.inl ⟨e,h⟩⟩
  nr := by
    intro x y z l m n p q r lm mn
    by_contra ln
    rcases p with ⟨e,_⟩ | ⟨yv,lk,e,g⟩ <;>
      rcases q with ⟨b,_⟩ | ⟨zv,mk,b,h⟩ <;>
      rcases r with ⟨d,_⟩ | ⟨xv,nk,d,i⟩
    · exact ln (F.nr e b d lm mn)
    · exact F.no_rain d i (xv ▸ e : F.E l v y) b (by omega) (by omega)
    · exact F.no_rain b h (zv ▸ d : F.E n v x) e (by omega) (by omega)
    · exact mn (mk.trans nk.symm)
    · exact F.no_rain e g (yv ▸ b : F.E m v z) d (by omega) (by omega)
    · exact ln (lk.trans nk.symm)
    · exact lm (lk.trans mk.symm)
    · exact lm (lk.trans mk.symm)
  one h p q := F.one h (F.old p) (F.old q)



lemma Frame.cut (F : Frame V) (h : F.E k v u) (p : F.R k u v)
    (q : (F.flip k v).R i v u) : False := by
  have eq : i = k := F.one (F.ne h) (F.old q) (.single h)
  subst i
  obtain ⟨w,e,g⟩ := TransGen.head'_iff.mp q
  have back : F.R k w v := F.old (TransGen.trans_right g
    (.single (show F.Turn k v k u v from .inr ⟨rfl,rfl,h,p⟩)))
  change F.Turn k v k v w at e
  rcases e with ⟨_,n⟩ | ⟨_,_,bad,_⟩
  · exact n ⟨rfl,rfl,back⟩
  · exact F.loop bad

lemma Cycle.strict [Fintype V] (C : Cycle F f) (all : ∀ G : Frame V, G.Small) :
    Strict F f := by
  refine ⟨C,?_⟩
  intro k v h
  obtain ⟨u,e,g⟩ := TransGen.head'_iff.mp h
  have p : F.R k u v := by
    rcases g.cases_head with eq | ⟨w,d,r⟩
    · exact ((F.ne e) eq.symm).elim
    · exact .head' d r
  let S : Set V := {w | w ≠ f v}
  have hv : v ∈ S := (C.diff v).symm
  have hu : u ∈ S := fun eq => C.miss (eq ▸ (TransGen.single e))
  obtain ⟨s,src⟩ := all (F.flip k v) S ⟨v,hv⟩
    (fun eq => (show f v ∈ S from eq.symm ▸ Set.mem_univ _) rfl)
  by_cases sv : s.val = v
  · obtain ⟨i,path⟩ := src ⟨u,hu⟩ (fun eq => F.ne e (sv.symm.trans
      (congrArg Subtype.val eq).symm))
    have mid : (F.flip k v).R i s.val u := (F.flip k v).lift path
    rw [sv] at mid
    exact F.cut e p mid
  · have hs : f s.val ∈ S := fun eq => sv (C.perm.1 eq)
    obtain ⟨i,path⟩ := src ⟨f s.val,hs⟩ (fun eq => C.diff s.val (congrArg Subtype.val eq))
    exact C.miss (F.old ((F.flip k v).lift path))

end

section

variable {F : Frame V} {f : V → V} {x y z t u v w : V} {a b k i j : Fin 3}

/-- Membership conditions on a proper forward interval from x to y. -/
structure Segment (f : V → V) (S : Set V) (x y : V) : Prop where
  left : x ∈ S
  right : y ∈ S
  before : f x ∉ S
  after : ∀ {t}, f t = y → t ∉ S
  prev : ∀ {t}, t ∈ S → t ≠ x → f t ∈ S
  next : ∀ {t}, f t ∈ S → f t ≠ y → t ∈ S

lemma Cycle.segment [Fintype V] (C : Cycle F f) (n : f x ≠ y) :
    ∃ S, Segment f S x y := by
  let L := fun u v => u ≠ x ∧ f u = v
  let S : Set V := {t | ReflTransGen L y t}
  have r : y ∈ S := ReflTransGen.refl
  have prev (t) (ht : t ∈ S) (ne : t ≠ x) : f t ∈ S :=
    ReflTransGen.tail (r := L) ht ⟨ne,rfl⟩
  have l : x ∈ S := by
    by_contra hn
    exact hn ((C.orbit S ⟨y,r⟩ (fun t h => prev t h
      (fun eq => hn (eq ▸ h)))).symm ▸ Set.mem_univ x)
  have nxt (t) (ht : f t ∈ S) (ne : f t ≠ y) : t ∈ S ∧ t ≠ x := by
    change ReflTransGen L y (f t) at ht
    rcases ht.cases_tail with e | ⟨u,d,h⟩
    · exact (ne e).elim
    · have ut : u = t := C.perm.1 h.2
      exact ut ▸ (show u ∈ S ∧ u ≠ x from ⟨d,h.1⟩)
  have out : f x ∉ S := fun h => (nxt x h n).2 rfl
  refine ⟨S,l,r,out,?_,fun {t} => prev t,fun {t} h ne => (nxt t h ne).1⟩
  intro t e ht
  have full := C.orbit Sᶜ ⟨f x,out⟩ (by
    intro u hu hv
    by_cases up : f u = y
    · exact hu ((C.perm.1 (e.trans up.symm)) ▸ ht)
    · exact hu (nxt u hv up).1)
  exact (show y ∈ Sᶜ from full.symm ▸ Set.mem_univ _) r

lemma Strict.last [Fintype V] (C : Strict F f) (small : F.Small) (p : F.R i x y) :
    ∃ S, Segment f S x y ∧ ∃ r ∈ S, (r = x ∨ F.R i x r) ∧ F.E i r y := by
  obtain ⟨S,A⟩ := C.segment (x := x) (y := y) (fun h => C.not_back h p)
  obtain ⟨s,src⟩ := small S ⟨x,A.left⟩
    (fun e => A.before (e.symm ▸ Set.mem_univ _))
  have sx : s.val = x := by
    by_contra ne
    obtain ⟨j,q⟩ := src ⟨f s.val,A.prev s.property ne⟩
      (fun e => C.diff s.val (congrArg Subtype.val e))
    exact C.miss (F.lift q)
  obtain ⟨j,q⟩ := src ⟨y,A.right⟩ (fun eq =>
    C.ne p (sx.symm.trans (congrArg Subtype.val eq).symm))
  have reach : F.R j x y := sx ▸ (show F.R j s.val y from F.lift q)
  have eq := C.uniq reach p
  subst j
  obtain ⟨d,h,e⟩ := TransGen.tail'_iff.mp q
  refine ⟨S,A,d.val,d.property,?_,e⟩
  rcases h.cases_tail with e' | ⟨u,g,b⟩
  · exact .inl ((congrArg Subtype.val e').trans sx)
  · have h' := F.lift (TransGen.tail' g b)
    rw [sx] at h'
    exact .inr h'

end

section

variable {F : Frame V} {f : V → V} {x y z t u v w : V} {a b k i j : Fin 3}

lemma Strict.witness [Fintype V] (C : Strict F f) (h : f y = x) (l : f z = y)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k) (xy : F.E a x y) (yz : F.E b y z) :
    ∃ w, F.R a y w ∧ F.R b w y ∧ F.R k z w ∧ F.R k w x := by
  have xz : x ≠ z := by
    rintro rfl
    exact F.opp xy yz
  obtain ⟨i,g⟩ := (C.hit xz.symm).mpr (fun e => F.ne xy (e.trans l))
  have ik := third ab ak bk (i := i)
    (fun e => C.not_back l ((e ▸ g : F.R a z x).tail xy))
    (fun e => C.not_back h ((e ▸ g : F.R b z x).head yz))
  subst i
  obtain ⟨p,q,zp,pq,qx,⟨j,yp⟩,nq⟩ :=
    crossing (P := fun t => ∃ j, F.E j y t) g ⟨_,yz⟩ (by
      rintro ⟨_,yx⟩
      exact F.opp xy yx)
  have kpx := TransGen.head' pq qx
  have kzq := TransGen.tail' zp pq
  have yq : y ≠ q := fun eq => C.not_back l (eq.symm ▸ kzq)
  obtain ⟨r,qy⟩ := F.orient yq.symm (fun i hq => nq ⟨i,hq⟩)
  have jk : j ≠ k := fun e => C.not_back h (kpx.head (e ▸ yp))
  have rk : r ≠ k := fun e => C.not_back l (kzq.tail (e ▸ qy))
  have jr := F.nr yp pq qy jk rk.symm
  subst r
  rcases colours ab ak bk j with e | e | e
  · subst j
    have pz : p ≠ z := fun he => ab (F.one (F.ne yz) (.single (he ▸ yp)) (.single yz))
    have kzp : F.R k z p := (reflTransGen_iff_eq_or_transGen.mp zp).resolve_left pz
    obtain ⟨i,r⟩ := (C.hit (F.ne yp).symm).mpr (fun he =>
      pz (C.perm.1 (he.symm.trans l.symm)))
    have ib := third ak ab bk.symm (i := i)
      (fun he => C.asym (.single yp) (he ▸ r))
      (fun he => C.not_back l (kzp.trans (he ▸ r)))
    exact ⟨p,.single yp,ib ▸ r,kzp,kpx⟩
  · subst j
    have xq : x ≠ q := fun he => ab (F.one (F.ne xy) (.single xy) (.single (he.symm ▸ qy)))
    have kqx : F.R k q x := (reflTransGen_iff_eq_or_transGen.mp qx).resolve_left xq
    obtain ⟨i,r⟩ := (C.hit yq).mpr (fun he => xq (h.symm.trans he.symm))
    have ia := third bk ab.symm ak.symm (i := i)
      (fun he => C.asym (.single qy) (he ▸ r))
      (fun he => C.not_back h ((he ▸ r : F.R k y q).trans kqx))
    exact ⟨q,ia ▸ r,.single qy,kzq,kqx⟩
  · exact (jk e).elim



def Frame.rev (F : Frame V) : Frame V where
  E i x y := F.E i y x
  loop e := F.loop e
  opp e g := F.opp g e
  total h := F.total h.symm
  nr e d c h l := (F.nr c d e l.symm h.symm).symm
  one h p q := F.one h.symm (TransGen.swap _ _ p) (TransGen.swap _ _ q)

lemma Frame.back (F : Frame V) (p : F.R i x y) : F.rev.R i y x :=
  TransGen.swap _ _ p

lemma Frame.fwd (F : Frame V) (p : F.rev.R i x y) : F.R i y x :=
  TransGen.swap _ _ p

lemma Strict.reverse (C : Strict F f) {g : V → V} (gf : Function.LeftInverse g f)
    (fg : Function.RightInverse g f) : Strict F.rev g := by
  refine ⟨⟨?_,?_,?_⟩,fun h => C.irr (F.fwd h)⟩
  · intro S hne cl
    by_contra ns
    have h : Sᶜ.Nonempty := Set.nonempty_compl.mpr ns
    have full := C.orbit Sᶜ h (by
      intro u hu hs
      exact hu (gf u ▸ cl _ hs))
    obtain ⟨x,hx⟩ := hne
    exact (show x ∈ Sᶜ from full.symm ▸ Set.mem_univ x) hx
  · intro v
    obtain ⟨i,e⟩ := C.edge (g v)
    rw [fg v] at e
    exact ⟨i,e⟩
  · intro v w vw
    constructor
    · rintro ⟨i,p⟩ rfl
      exact C.not_back (fg v) (F.fwd p)
    · intro h
      obtain ⟨i,p⟩ := (C.hit vw.symm).mpr
        (fun e => h ((gf w).symm.trans (congrArg g e.symm)))
      exact ⟨i,F.back p⟩

end

section

variable {F : Frame V} {f : V → V} {x y z t u v w : V} {a b k i j : Fin 3}

abbrev Frame.D (F : Frame V) (a b : Fin 3) (x y : V) := F.R a x y ∨ F.R b y x

lemma Frame.swap (F : Frame V) (d : F.D a b x y) : F.D b a y x := d.symm

lemma Strict.dne (C : Strict F f) (d : F.D a b x y) : x ≠ y :=
  d.elim (fun r => C.ne r) (fun r => (C.ne r).symm)

lemma Strict.dopp (C : Strict F f) (ab : a ≠ b) (d : F.D a b x y) (r : F.D a b y x) :
    False := by
  rcases d with a1 | b1 <;> rcases r with a2 | b2
  · exact C.asym a1 a2
  · exact C.clash ab a1 b2
  · exact C.clash ab a2 b1
  · exact C.asym b1 b2

lemma Strict.tri (C : Strict F f) (ab : a ≠ b)
    (d : F.D a b x y) (e : F.D a b y z) (g : F.D a b z x) : False := by
  rcases d with d|d <;> rcases e with e|e <;> rcases g with g|g
  · exact C.irr ((d.trans e).trans g)
  · exact C.clash ab (d.trans e) g
  · exact C.clash ab (g.trans d) e
  · exact C.clash ab d (g.trans e)
  · exact C.clash ab (e.trans g) d
  · exact C.clash ab e (d.trans g)
  · exact C.clash ab g (e.trans d)
  · exact C.irr ((g.trans e).trans d)

lemma Strict.dgap (C : Strict F f) (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (n : x ≠ y) (h : ¬ F.D a b x y) (l : ¬ F.D a b y x) :
    (f y = x ∧ F.R k x y) ∨ (f x = y ∧ F.R k y x) := by
  have xy (i) (p : F.R i x y) : F.R k x y := by
    rcases colours ab ak bk i with e|e|e
    · exact (h (.inl (e ▸ p))).elim
    · exact (l (.inr (e ▸ p))).elim
    · exact e ▸ p
  have yx (i) (p : F.R i y x) : F.R k y x := by
    rcases colours ab ak bk i with e|e|e
    · exact (l (.inl (e ▸ p))).elim
    · exact (h (.inr (e ▸ p))).elim
    · exact e ▸ p
  rcases F.adj n with ⟨i,p⟩ | ⟨i,p⟩
  · refine .inl ⟨?_,xy i p⟩
    by_contra ne
    obtain ⟨j,d⟩ := (C.hit n.symm).mpr (Ne.symm ne)
    exact C.asym (xy _ p) (yx _ d)
  · refine .inr ⟨?_,yx i p⟩
    by_contra ne
    obtain ⟨j,d⟩ := (C.hit n).mpr (Ne.symm ne)
    exact C.asym (yx _ p) (xy _ d)

lemma numbered {E : V → V → Prop} {x y : V} (h : TransGen E x y) :
    ∃ (n : ℕ) (p : ℕ → V), p 0 = x ∧ p n = y ∧ ∀ i, i < n → E (p i) (p (i+1)) := by
  induction h with
  | @single v g =>
    refine ⟨1, fun i => if i = 0 then x else v, rfl, rfl, ?_⟩
    intro i hi
    have e : i = 0 := by omega
    subst i
    exact g
  | @tail u v _ g ih =>
    obtain ⟨n,p,p0,pn,steps⟩ := ih
    refine ⟨n+1, fun i => if i ≤ n then p i else v, by simpa using p0, by simp, ?_⟩
    intro i hi
    by_cases e : i = n
    · subst i
      simpa only [le_refl, if_true, Nat.not_succ_le_self, if_false, pn] using g
    · simpa only [if_pos (by omega : i ≤ n), if_pos (by omega : i+1 ≤ n)]
        using steps i (by omega)

structure Route (F : Frame V) (a b : Fin 3) (p : ℕ → V) (n : ℕ) : Prop where
  step : ∀ i, i < n → F.D a b (p i) (p (i+1))
  simple : ∀ i j, i < j → j ≤ n → p i ≠ p j
  skip : ∀ i j, i+1 < j → j ≤ n → ¬ F.D a b (p i) (p j)

lemma route (h : TransGen (F.D a b) x y) :
    ∃ (n : ℕ) (p : ℕ → V), p 0 = x ∧ p n = y ∧ Route F a b p n := by
  classical
  have en := numbered h
  let n := Nat.find en
  obtain ⟨p,h0,hn,st⟩ := Nat.find_spec en
  have cut (i j) (ij : i < j) (jn : j ≤ n)
      (link : p i = p j ∨ (i+1 < j ∧ F.D a b (p i) (p j))) : False := by
    let r := if p i = p j then i else i+1
    have ri : r = i ∨ r = i+1 := by simp [r]; exact Classical.em _
    have rj : r < j := by
      rcases link with e|e
      · simpa [r,e]
      · omega
    have rn : i ≤ r := by omega
    let L := n - j + r
    let q := fun l => if l < r then p l else p (l-r+j)
    have atj (l) (le : r ≤ l) : q l = p (l-r+j) := if_neg (not_lt.mpr le)
    have ati : q i = p i := by
      by_cases e : p i = p j
      · simp [q,r,e]
      · simp [q,r,e]
    have q0 : q 0 = x := by
      by_cases i0 : i = 0
      · subst i
        exact ati.trans h0
      · exact (if_pos (show 0 < r by omega) : q 0 = p 0).trans h0
    have qn : q L = y := by
      rw [atj _ (by omega),show L-r+j = n by omega]
      exact hn
    have walk (l) (hl : l < L) : F.D a b (q l) (q (l+1)) := by
      by_cases lr : l < i
      · rw [show q l = p l from if_pos (by omega)]
        by_cases li : l+1 = i
        · rw [li,ati,← li]
          exact st l (by omega)
        · rw [show q (l+1) = p (l+1) from if_pos (by omega)]
          exact st l (by omega)
      by_cases rl : r ≤ l
      · rw [atj l rl,atj _ (by omega),show l+1-r+j=l-r+j+1 by omega]
        exact st _ (by omega)
      have il : i = l := by omega
      subst i
      have ne : p l ≠ p j := by
        intro eq
        simp [r,eq] at rl
      rw [ati,atj _ (by omega),show l+1-r+j=j by omega]
      exact (link.resolve_left ne).2
    have sm : n ≤ L := Nat.find_min' en ⟨q,q0,qn,walk⟩
    omega
  exact ⟨n,p,h0,hn,st,fun i j ij jn e => cut i j ij jn (.inl e),
    fun i j ij jn e => cut i j (by omega) jn (.inr ⟨ij,e⟩)⟩



variable {p : ℕ → V} {n : ℕ}

lemma Route.reverse (P : Route F a b p n) : Route F b a (fun i => p (n-i)) n := by
  constructor
  · intro i hi
    rw [show n-i=n-(i+1)+1 by omega]
    exact F.swap (P.step _ (by omega))
  · intro i j ij jn
    exact (P.simple (n-j) (n-i) (by omega) (by omega)).symm
  · intro i j ij jn e
    exact P.skip (n-j) (n-i) (by omega) (by omega) (F.swap e)

lemma Route.long (P : Route F a b p n) (C : Strict F f) (ab : a ≠ b)
    (d : F.D a b (p n) (p 0)) : 3 ≤ n := by
  by_contra short
  have bound : n ≤ 2 := by omega
  interval_cases n
  · exact C.dne d rfl
  · exact C.dopp ab (P.step 0 (by omega)) d
  · exact C.tri ab (P.step 0 (by omega)) (P.step 1 (by omega)) d

lemma Route.gap (P : Route F a b p n) (C : Strict F f) (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (r : ℕ) (rn : r+2 ≤ n) :
    (f (p (r+2)) = p r ∧ F.R k (p r) (p (r+2))) ∨
    (f (p r) = p (r+2) ∧ F.R k (p (r+2)) (p r)) :=
  C.dgap ab ak bk (P.simple _ _ (by omega) rn) (P.skip _ _ (by omega) rn)
    (C.tri ab (P.step r (by omega)) (P.step (r+1) (by omega)))

lemma Route.fence (P : Route F a b p n) (C : Strict F f) (ab : a ≠ b)
    (ak : a ≠ k) (bk : b ≠ k) (d : F.D a b (p n) t) (e : F.D a b t (p 0)) :
    ∃ r, 0 < r ∧ r < n ∧ (t = p r ∨
      (f (p r) = t ∧ F.R k t (p r)) ∨ (f t = p r ∧ F.R k (p r) t)) := by
  by_contra no
  have all (r) (rn : r ≤ n) : F.D a b t (p r) := by
    induction r with
    | zero => exact e
    | succ r ih =>
      have u := ih (by omega)
      have back := C.tri ab u (P.step r rn)
      by_cases last : r+1 = n
      · exact (back (last.symm ▸ d)).elim
      by_contra notd
      have ne : t ≠ p (r+1) := fun eq => no ⟨r+1,by omega,by omega,.inl eq⟩
      exact no ⟨r+1,by omega,by omega,.inr (C.dgap ab ak bk ne notd back)⟩
  exact C.dopp ab d (all n le_rfl)

end

section

variable {F : Frame V} {f : V → V} {x y z t u v w : V} {a b k i j : Fin 3}
variable {p : ℕ → V} {n : ℕ}

/-- A parity subsequence of a shortest comparison path follows
consecutive forward steps in one direction. -/
lemma Route.string [Fintype V] (P : Route F a b p n) (C : Strict F f)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (r s : ℕ) (rs : r < s) (sn : s ≤ n) (same : r%2 = s%2) :
    (F.R k (p r) (p s) ∧ ∀ t, r ≤ t → t+2 ≤ s → r%2 = t%2 → f (p (t+2)) = p t) ∨
    (F.R k (p s) (p r) ∧ ∀ t, r ≤ t → t+2 ≤ s → r%2 = t%2 → f (p t) = p (t+2)) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have d := P.gap C ab ak bk (s-2) (by omega)
    rw [show s-2+2=s by omega] at d
    by_cases adj : s-2 = r
    · rw [adj] at d
      rcases d with ⟨e,g⟩ | ⟨e,g⟩
      · refine .inl ⟨g,fun t rt ts _ => ?_⟩
        rw [show t = r by omega,show r+2=s by omega]
        exact e
      · refine .inr ⟨g,fun t rt ts _ => ?_⟩
        rw [show t = r by omega,show r+2=s by omega]
        exact e
    have sub := ih (s-2) (by omega) (by omega) (by omega) (by omega)
    rcases sub with ⟨q,next⟩|⟨q,prev⟩ <;> rcases d with ⟨e,g⟩|⟨e,g⟩
    · refine .inl ⟨q.trans g,fun t rt ts par => ?_⟩
      by_cases eq : t+2 = s
      · rwa [eq,show t = s-2 by omega]
      exact next t rt (by omega) par
    · have back := next (s-4) (by omega) (by omega) (by omega)
      rw [show s-4+2=s-2 by omega,e] at back
      exact (P.simple (s-4) s (by omega) sn back.symm).elim
    · have back := prev (s-4) (by omega) (by omega) (by omega)
      rw [show s-4+2=s-2 by omega] at back
      exact (P.simple (s-4) s (by omega) sn (C.perm.1 (back.trans e.symm))).elim
    · refine .inr ⟨g.trans q,fun t rt ts par => ?_⟩
      by_cases eq : t+2 = s
      · rwa [eq,show t = s-2 by omega]
      exact prev t rt (by omega) par



lemma Route.alternate (P : Route F a b p n) (t : ℕ) (tn : t < n) (par : t%2 = 0) :
    (F.R a (p 0) (p 1) → F.R a (p t) (p (t+1))) ∧
    (F.R b (p 1) (p 0) → F.R b (p (t+1)) (p t)) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases tz : t = 0
    · subst t
      exact ⟨id,id⟩
    have recu := ih (t-2) (by omega) (by omega) (by omega)
    rw [show t-2+1=t-1 by omega] at recu
    have prev := P.step (t-1) (by omega)
    rw [show t-1+1=t by omega] at prev
    have e := P.step t tn
    constructor
    · intro h
      have m := prev.resolve_left (fun r =>
        P.skip (t-2) t (by omega) (by omega) (.inl ((recu.1 h).trans r)))
      exact e.resolve_right (fun r =>
        P.skip (t-1) (t+1) (by omega) (by omega) (.inr (r.trans m)))
    · intro h
      have m := prev.resolve_right (fun r =>
        P.skip (t-2) t (by omega) (by omega) (.inr (r.trans (recu.2 h))))
      exact e.resolve_left (fun r =>
        P.skip (t-1) (t+1) (by omega) (by omega) (.inl (m.trans r)))

lemma Route.odd [Fintype V] (P : Route F a b p n) (C : Strict F f)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (A : F.R a (p n) (p 0)) (B : F.R b (p 0) (p n)) : n%2 = 1 := by
  have lo := P.long C ab (.inl A)
  by_contra ne
  rcases P.string C ab ak bk 0 n (by omega) le_rfl (by omega) with ⟨h,_⟩|⟨h,_⟩
  · exact C.clash bk B h
  · exact C.clash ak A h



/-- Starting and ending in mode B fixes the orientation of both strings. -/
lemma Route.down [Fintype V] (P : Route F a b p n) (C : Strict F f)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (A : F.R a (p n) (p 0)) (B : F.R b (p 0) (p n)) (first : F.R b (p 1) (p 0)) :
    ∀ i, i+2 ≤ n → f (p i) = p (i+2) ∧ F.R k (p (i+2)) (p i) := by
  have lo := P.long C ab (.inl A)
  have odd := P.odd C ab ak bk A B
  have last := (P.alternate (n-1) (by omega) (by omega)).2 first
  rw [show n-1+1=n by omega] at last
  have g := (P.string C ab ak bk 1 n (by omega) le_rfl (by omega)).resolve_left
    (fun h => C.clash bk (first.trans B) h.1)
  have h := (P.string C ab ak bk 0 (n-1) (by omega) (by omega) (by omega)).resolve_left
    (fun h => C.clash bk (B.trans last) h.1)
  intro i hi
  have prev : f (p i) = p (i+2) := by
    by_cases e : i%2 = 0
    · exact h.2 i (by omega) (by omega) (by omega)
    · exact g.2 i (by omega) hi (by omega)
  exact (P.gap C ab ak bk i hi).resolve_left (fun w => C.not_back prev w.2)

lemma Route.backward [Fintype V] (P : Route F a b p n) (C : Strict F f)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (down : ∀ i, i+2 ≤ n → f (p i) = p (i+2) ∧ F.R k (p (i+2)) (p i))
    (r s : ℕ) (rs : r < s) (sn : s ≤ n) (same : r%2 = s%2) :
    F.R k (p s) (p r) :=
  ((P.string C ab ak bk r s rs sn same).resolve_left (fun h =>
    C.not_back (h.2 r le_rfl (by omega) rfl) (down r (by omega)).2)).1

end

section

variable {F : Frame V} {f : V → V} {x y z t u v w : V} {a b k i j : Fin 3}
variable {p : ℕ → V} {n : ℕ}
/-- Internal vertices of a shortest comparison return are on the
other part of the spanning cycle. -/
lemma Route.outside (P : Route F a b p n) {S : Set V} (seg : Segment f S (p 0) (p n))
    (odd : n%2 = 1) (down : ∀ i, i+2 ≤ n → f (p i) = p (i+2))
    (i : ℕ) (pos : 0 < i) (lt : i < n) : p i ∉ S := by
  have even (r : ℕ) (hr : 0 < r) (rn : r < n) (par : r%2 = 0) : p r ∉ S := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro e
      have q := down (r-2) (by omega)
      rw [show r-2+2=r by omega] at q
      by_cases two : r = 2
      · subst r
        exact seg.before (q.symm ▸ e)
      have e' := seg.next (t := p (r-2)) (q.symm ▸ e)
        (fun eq => P.simple _ _ rn le_rfl (q.symm.trans eq))
      exact ih (r-2) (by omega) (by omega) (by omega) (by omega) e'
  have other (r : ℕ) (hr : 0 < r) (rn : r < n) (par : r%2 = 0) : p (n-r) ∉ S := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro e
      have q := down (n-r) (by omega)
      rw [show n-r+2=n-(r-2) by omega] at q
      by_cases two : r = 2
      · subst r
        rw [show n-(2-2)=n by omega] at q
        exact seg.after q e
      have e' := seg.prev e (P.simple 0 _ (by omega) (by omega)).symm
      rw [q] at e'
      exact ih (r-2) (by omega) (by omega) (by omega) (by omega) e'
  by_cases par : i%2 = 0
  · exact even i pos lt par
  · have h := other (n-i) (by omega) (by omega) (by omega)
    rwa [show n-(n-i)=i by omega] at h

lemma Route.blockB [Fintype V] (P : Route F a b p n) (C : Strict F f)
    (small : F.Small) (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (B : F.R b (p 0) (p n)) (odd : n%2 = 1)
    (down : ∀ i, i+2 ≤ n → f (p i) = p (i+2)) : F.E b (p 0) (p n) := by
  obtain ⟨S,seg,t,ts,h,e⟩ := C.last small B
  rcases h with eq | h
  · exact eq ▸ e
  obtain ⟨i,hi,ine,q⟩ := P.fence C ab ak bk (.inr (.single e)) (.inr h)
  apply (P.outside seg odd down i hi ine _).elim
  rcases q with eq | ⟨eq,_⟩ | ⟨eq,_⟩
  · exact eq ▸ ts
  · exact seg.next (eq.symm ▸ ts) (fun en => F.ne e (eq.symm.trans en))
  · exact eq ▸ seg.prev ts (C.ne h).symm



lemma Route.blockA [Fintype V] (P : Route F a b p n) (C : Strict F f)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k) (A : F.R a (p n) (p 0)) (odd : n%2 = 1)
    (down : ∀ i, i+2 ≤ n → f (p i) = p (i+2) ∧ F.R k (p (i+2)) (p i)) :
    F.E a (p n) (p 0) := by
  apply F.cover A
  intro t nt t0
  have avoid (j : ℕ) (jn : j ≤ n) : t ≠ p j := by
    intro eq
    by_cases j0 : j = 0
    · exact C.ne t0 (j0 ▸ eq)
    by_cases en : j = n
    · exact C.ne nt (en ▸ eq.symm)
    by_cases par : j%2 = 0
    · exact C.clash ak (eq ▸ t0) (P.backward C ab ak bk down 0 j (by omega) jn (by omega))
    · exact C.clash ak (eq ▸ nt) (P.backward C ab ak bk down j n (by omega) le_rfl (by omega))
  obtain ⟨i,hi,ine,q⟩ := P.fence C ab ak bk (.inl nt) (.inl t0)
  rcases q with eq | ⟨eq,g⟩ | ⟨eq,g⟩
  · exact avoid i ine.le eq
  · by_cases l : i+2 ≤ n
    · exact avoid (i+2) l (eq.symm.trans (down i l).1)
    exact C.clash ak t0 (g.trans (P.backward C ab ak bk down 0 i hi ine.le (by omega)))
  · by_cases l : 2 ≤ i
    · have r := (down (i-2) (by omega)).1
      rw [show i-2+2=i by omega] at r
      exact avoid (i-2) (by omega) (C.perm.1 (eq.trans r.symm))
    exact C.clash ak nt ((P.backward C ab ak bk down i n ine le_rfl (by omega)).trans g)

lemma Route.forbid [Fintype V] (P : Route F a b p n) (C : Strict F f)
    (small : F.Small) (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (A : F.R a (p n) (p 0)) (B : F.R b (p 0) (p n)) (first : F.R b (p 1) (p 0)) :
    False := by
  have odd := P.odd C ab ak bk A B
  have down := P.down C ab ak bk A B first
  exact F.opp (P.blockA C ab ak bk A odd down)
    (P.blockB C small ab ak bk B odd (fun i h => (down i h).1))

lemma Strict.no_dual [Fintype V] (C : Strict F f) (small : F.Small)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (A : F.R a u v) (B : F.R b v u) (ret : TransGen (F.D a b) v u) : False := by
  obtain ⟨n,p,h0,hn,P⟩ := route ret
  subst v
  subst u
  have odd := P.odd C ab ak bk A B
  have lo := P.long C ab (.inl A)
  rcases P.step 0 (by omega) with first|first
  · have last := (P.alternate (n-1) (by omega) (by omega)).1 first
    rw [show n-1+1=n by omega] at last
    apply P.reverse.forbid C small ab.symm bk ak
    · simpa using B
    · simpa using A
    · exact last
  · exact P.forbid C small ab ak bk A B first



lemma Route.subpath (P : Route F a b p n) (r s : ℕ) (rs : r < s) (sn : s ≤ n) :
    TransGen (F.D a b) (p r) (p s) := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ rs) with eq|lt
    · subst s
      exact .single (P.step _ sn)
    exact (ih lt (by omega)).tail (P.step _ sn)

lemma Strict.no_step [Fintype V] (C : Strict F f) (small : F.Small)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (A : F.R a x y) (fy : f y = x) (ret : TransGen (F.D a b) y x) : False := by
  obtain ⟨n,p,h0,hn,P⟩ := route ret
  subst hn
  subst h0
  have lo := P.long C ab (.inl A)
  have gap := P.gap C ab ak bk 0 (by omega)
  rcases gap with ⟨fq,g⟩|⟨fq,g⟩
  · obtain ⟨_,xy⟩ := C.edge (p 0)
    obtain ⟨_,yz⟩ := C.edge (p 2)
    rw [fy] at xy
    rw [fq] at yz
    obtain ⟨w,aw,_,zw,wx⟩ := C.witness fy fq ak ab bk.symm (C.arc A xy) (C.arc g yz)
    exact C.no_dual small ab ak bk (A.trans aw) wx
      ((P.subpath 2 n (by omega) le_rfl).head (.inr zw))
  · exact P.simple 2 n (by omega) le_rfl (fq.symm.trans fy)



lemma Strict.strong [Fintype V] (C : Strict F f) (small : F.Small)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (A : F.R a x y) (ret : TransGen (F.D a b) y x) : F.R k y x := by
  by_cases fy : f y = x
  · exact (C.no_step small ab ak bk A fy ret).elim
  obtain ⟨i,h⟩ := (C.hit (C.ne A).symm).mpr (Ne.symm fy)
  rcases colours ab ak bk i with e|e|e
  · exact (C.asym A (e ▸ h)).elim
  · exact (C.no_dual small ab ak bk A (e ▸ h) ret).elim
  · exact e ▸ h

end

section

variable {F : Frame V} {f : V → V} {x y z t u v w : V} {a b k i j : Fin 3}

abbrev Frame.Comp (F : Frame V) (k : Fin 3) (x y : V) := F.R k x y ∨ F.R k y x

structure Scale (F : Frame V) (a b k : Fin 3) (X : V → ℕ) : Prop where
  ab : a ≠ b
  ak : a ≠ k
  bk : b ≠ k
  up : ∀ {x y}, F.R a x y → X x ≤ X y
  dn : ∀ {x y}, F.R b x y → X y ≤ X x
  tie : ∀ {x y}, x ≠ y → X x = X y → F.Comp k x y

lemma swapPath (d : TransGen (F.D a b) x y) : TransGen (F.D b a) y x := by
  induction d with
  | single e => exact .single (F.swap e)
  | tail _ e ih => exact ih.head (F.swap e)

/-- The number of weak D-predecessors suffices as a rank.
Even different components with equal rank are comparable in colour k. -/
lemma Strict.scale [Fintype V] (C : Strict F f) (small : F.Small)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k) : ∃ X, Scale F a b k X := by
  let I := fun u => {v | ReflTransGen (F.D a b) v u}
  let X := fun u => (I u).ncard
  have incl {x y} (d : F.D a b x y) : I x ⊆ I y :=
    fun z hz => (show ReflTransGen (F.D a b) z x from hz).tail d
  have le {x y} (d : F.D a b x y) : X x ≤ X y := Set.ncard_le_ncard (incl d)
  have eq {x y} (d : F.D a b x y) (h : X x = X y) : TransGen (F.D a b) y x := by
    have back : I y ⊆ I x := by
      by_contra no
      exact (Set.ncard_lt_ncard (show I x ⊂ I y from ⟨incl d,no⟩) (Set.toFinite _)).ne h
    have r : ReflTransGen (F.D a b) y x := back (show y ∈ I y from ReflTransGen.refl)
    exact (reflTransGen_iff_eq_or_transGen.mp r).resolve_left (C.dne d)
  have compare {x y} (h : X x = X y) (r : ∃ i, F.R i x y) : F.Comp k x y := by
    obtain ⟨i,p⟩ := r
    rcases colours ab ak bk i with e|e|e
    · subst i
      exact .inr (C.strong small ab ak bk p (eq (.inl p) h))
    · subst i
      exact .inr (C.strong small ab.symm bk ak p (swapPath (eq (.inr p) h.symm)))
    · exact .inl (e ▸ p)
  refine ⟨X,ab,ak,bk,fun r => le (.inl r),fun r => le (.inr r),?_⟩
  intro x y xy h
  rcases F.adj xy with e | e
  · exact compare h e
  · exact (compare h.symm e).symm

variable {X : V → ℕ} {L : ℕ}

abbrev Frame.J (F : Frame V) (k : Fin 3) (X : V → ℕ) (L : ℕ) (t h : V) :=
  L < X h ∧ ¬ F.R k t h ∧ ¬ F.R k h t

structure Top (F : Frame V) (a b k : Fin 3) (X : V → ℕ) (L : ℕ) : Prop
    extends Scale F a b k X where
  chain : ∀ {u v}, L < X u → L < X v → u ≠ v → F.Comp k u v

lemma Scale.top [Fintype V] (D : Scale F a b k X)
    (gap : ∃ x y, x ≠ y ∧ ¬ F.R k x y ∧ ¬ F.R k y x) :
    ∃ L, Top F a b k X L ∧ ∃ t h, X t = L ∧ F.J k X L t h := by
  let T := {t | ∃ h, F.J k X (X t) t h}
  have sep {u v} (uv : u ≠ v) (p : ¬ F.R k u v) (q : ¬ F.R k v u) : X u ≠ X v :=
    fun e => (D.tie uv e).elim p q
  have ne : T.Nonempty := by
    obtain ⟨x,y,xy,p,q⟩ := gap
    rcases lt_or_gt_of_ne (sep xy p q) with h|h
    · exact ⟨x,y,h,p,q⟩
    · exact ⟨y,x,h,q,p⟩
  obtain ⟨t,⟨u,ju⟩,hi⟩ := Set.exists_max_image T X (Set.toFinite _) ne
  refine ⟨X t,⟨D,?_⟩,t,u,rfl,ju⟩
  intro x y hx hy xy
  by_contra no
  have p : ¬ F.R k x y := fun h => no (.inl h)
  have q : ¬ F.R k y x := fun h => no (.inr h)
  rcases lt_or_gt_of_ne (sep xy p q) with h|h
  · exact (not_le.mpr hx) (hi x ⟨y,h,p,q⟩)
  · exact (not_le.mpr hy) (hi y ⟨x,h,q,p⟩)

lemma Top.reverse (D : Top F a b k X L) : Top F.rev b a k X L := by
  refine ⟨⟨D.ab.symm,D.bk,D.ak,fun h => D.dn (F.fwd h),fun h => D.up (F.fwd h),?_⟩,?_⟩
  · intro x y xy h
    exact (D.tie xy h).elim (fun r => .inr (F.back r)) (fun r => .inl (F.back r))
  intro x y hx hy xy
  exact (D.chain hx hy xy).elim (fun r => .inr (F.back r)) (fun r => .inl (F.back r))

lemma Top.high (D : Top F a b k X L) (ht : X t = L) (jh : F.J k X L t x)
    (r : ∃ i, F.R i t x) : F.R a t x := by
  obtain ⟨i,p⟩ := r
  rcases colours D.ab D.ak D.bk i with e|e|e
  · exact e ▸ p
  · exact (not_le.mpr (ht.symm ▸ jh.1 : X t < X x) (D.dn (e ▸ p))).elim
  · exact (jh.2.1 (e ▸ p)).elim

lemma Top.low (D : Top F a b k X L) (ht : X t = L) (jh : F.J k X L t x)
    (r : ∃ i, F.R i x t) : F.R b x t := by
  obtain ⟨i,p⟩ := r
  rcases colours D.ab D.ak D.bk i with e|e|e
  · exact (not_le.mpr (ht.symm ▸ jh.1 : X t < X x) (D.up (e ▸ p))).elim
  · exact e ▸ p
  · exact (jh.2.2 (e ▸ p)).elim

end

section

variable {F : Frame V} {f : V → V} {x y z t u v w : V} {a b k i j : Fin 3}
variable {X : V → ℕ} {L : ℕ}

lemma Strict.height [Fintype V] (C : Strict F f) (p : F.R k x y) :
    {v | F.R k v x}.ncard < {v | F.R k v y}.ncard := by
  apply Set.ncard_lt_ncard _ (Set.toFinite _)
  constructor
  · intro t h
    exact (show F.R k t x from h).trans p
  · exact fun h => C.irr (h (show x ∈ {v | F.R k v y} from p))

/-- Take the greatest element of J_t strictly below the chosen upper vertex.
The open interval to that vertex misses the whole upper region. -/
lemma Strict.prior [Fintype V] (C : Strict F f)
    (jx : F.J k X L t x) (ex : ∃ w, F.J k X L t w ∧ F.R k w x) :
    ∃ u, F.J k X L t u ∧ F.R k u x ∧
      ∀ s, F.R k u s → F.R k s x → X s ≤ L := by
  let A := {w | F.J k X L t w ∧ F.R k w x}
  obtain ⟨u,⟨ju,h⟩,hi⟩ := Set.exists_max_image A
    (fun w => {v | F.R k v w}.ncard) (Set.toFinite _) ex
  refine ⟨u,ju,h,?_⟩
  intro s us sx
  by_contra! hs
  have js : F.J k X L t s :=
    ⟨hs,fun r => jx.2.1 (r.trans sx), fun r => ju.2.2 (us.trans r)⟩
  exact not_le.mpr (C.height us) (hi s ⟨js,sx⟩)

/-- A genuine gap between two consecutive points of the upper region
would force a path through an even lower level. -/
lemma Top.gap (D : Top F a b k X L) (C : Strict F f)
    (ht : X t = L) (ju : F.J k X L t u) (jv : F.J k X L t v)
    (uv : F.R k u v) (consec : ∀ s, F.R k u s → F.R k s v → X s ≤ L)
    (ut : F.R b u t) (tv : F.R a t v) : f v = u := by
  by_contra no
  obtain ⟨i,vu⟩ := (C.hit (C.ne uv).symm).mpr (Ne.symm no)
  have ik : i ≠ k := fun h => C.asym uv (h ▸ vu)
  have direct : F.E i v u := by
    apply F.cover vu
    intro s vs su
    have hs : L < X s := by
      rcases colours D.ab D.ak D.bk i with e|e|e
      · exact lt_of_lt_of_le jv.1 (D.up (e ▸ vs))
      · exact lt_of_lt_of_le ju.1 (D.dn (e ▸ su))
      · exact (ik e).elim
    have us := (D.chain hs ju.1 (C.ne su)).resolve_left (C.clash ik su)
    have sv := (D.chain jv.1 hs (C.ne vs)).resolve_left (C.clash ik vs)
    exact not_le.mpr hs (consec s us sv)
  cases uv with
  | single e => exact F.opp e direct
  | @tail s v rs e =>
    have sv : F.R k s v := .single e
    have st : s ≠ t := fun eq => ju.2.2 (eq ▸ rs)
    have ns : ¬ F.R k s t := fun h => ju.2.2 (rs.trans h)
    have nt : ¬ F.R k t s := fun h => jv.2.1 (h.trans sv)
    have lo : X s < X t := lt_of_le_of_ne ((consec s rs sv).trans ht.ge)
      (fun eq => (D.tie st eq).elim ns nt)
    rcases F.adj st with ⟨j,r⟩|⟨j,r⟩
    · rcases colours D.ab D.ak D.bk j with h|h|h
      · exact C.clash D.ak ((h ▸ r : F.R a s t).trans tv) sv
      · exact not_le.mpr lo (D.dn (h ▸ r))
      · exact ns (h ▸ r)
    · rcases colours D.ab D.ak D.bk j with h|h|h
      · exact not_le.mpr lo (D.up (h ▸ r))
      · exact C.clash D.bk (ut.trans (h ▸ r)) rs
      · exact nt (h ▸ r)

lemma Top.entry [Fintype V] (D : Top F a b k X L) (C : Strict F f)
    (hx : L < X x) (fx : f x = u) (e : F.E a u x) :
    ∃ w, L < X w ∧ F.R k w x ∧ F.R b w u := by
  obtain ⟨s,fs⟩ := C.perm.2 x
  obtain ⟨i,d⟩ := C.edge s
  rw [fs] at d
  rcases colours D.ab D.ak D.bk i with h|h|h
  · subst i
    have hs := lt_of_lt_of_le hx (D.up (TransGen.single d))
    rcases D.chain hx hs (F.ne d) with p|p
    · exact (C.clash D.ak (.single d) p).elim
    · exact (C.not_back fs p).elim
  · subst i
    obtain ⟨w,r,l,_⟩ := C.witness fx fs D.ab D.ak D.bk e d
    rcases D.chain hx (lt_of_lt_of_le hx (D.up r)) (C.ne r) with p|p
    · exact (C.clash D.ak r p).elim
    · exact (C.clash D.bk l p).elim
  · subst i
    obtain ⟨w,r,l,_,p⟩ := C.witness fx fs D.ak D.ab D.bk.symm e d
    exact ⟨w,lt_of_lt_of_le hx (D.up r),l,p⟩



lemma Top.not_first [Fintype V] (D : Top F a b k X L) (C : Strict F f)
    (ht : X t = L) (jx : F.J k X L t x) (e : f x = t) : False := by
  obtain ⟨i,h⟩ := C.edge x
  rw [e] at h
  have ta := D.high ht jx ⟨i,.single h⟩
  obtain ⟨w,hw,r,l⟩ := D.entry C jx.1 e (C.arc ta h)
  have jw : F.J k X L t w :=
    ⟨hw,fun d => jx.2.1 (d.trans r),C.clash D.bk l⟩
  obtain ⟨u,ju,ux,consec⟩ := C.prior jx ⟨w,jw,r⟩
  have ut : u ≠ t := fun eq => jx.2.1 (eq ▸ ux)
  have hne : t ≠ f u := fun he => C.ne ux (C.perm.1 (he.symm.trans e.symm))
  have ub := D.low ht ju ((C.hit ut).mpr hne)
  exact ut ((D.gap C ht ju jx ux consec ub ta).symm.trans e)

/-- Both directions across an incomparable pair are available. -/
lemma Top.both [Fintype V] (D : Top F a b k X L) (C : Strict F f)
    (ht : X t = L) (jx : F.J k X L t x) : F.R a t x ∧ F.R b x t := by
  let _ : Nonempty V := ⟨t⟩
  let g := Function.invFun f
  have gf : Function.LeftInverse g f := Function.leftInverse_invFun C.perm.1
  have fg : Function.RightInverse g f := Function.rightInverse_invFun C.perm.2
  have tx : t ≠ x := fun e => ne_of_gt jx.1 ((congrArg X e).symm.trans ht)
  have j' : F.rev.J k X L t x :=
    ⟨jx.1,fun r => jx.2.2 (F.fwd r),fun r => jx.2.1 (F.fwd r)⟩
  have ne : x ≠ f t := fun eq =>
    D.reverse.not_first (C.reverse gf fg) ht j' ((congrArg g eq).trans (gf t))
  exact ⟨D.high ht jx ((C.hit tx).mpr ne),
    D.low ht jx ((C.hit tx.symm).mpr (Ne.symm (D.not_first C ht jx)))⟩



/-- All the incomparable upper vertices for t form a block beginning at x.
The forward interval from t to f x therefore avoids the block. -/
lemma Top.avoid [Fintype V] (D : Top F a b k X L) (C : Strict F f)
    (ht : X t = L) (jx : F.J k X L t x) {S : Set V} (seg : Segment f S t (f x))
    (low : ∀ u, F.J k X L t u → ¬ F.R k u x)
    {r : V} (hr : r ∈ S) (jr : F.J k X L t r) : False := by
  let A := {v | v ∈ S ∧ F.J k X L t v}
  obtain ⟨v,⟨hv,jv⟩,least⟩ := Set.exists_min_image A
    (fun s => {w | F.R k w s}.ncard) (Set.toFinite _) ⟨r,hr,jr⟩
  have xv : x ≠ v := fun e => seg.after (congrArg f e.symm) hv
  have p := (D.chain jx.1 jv.1 xv).resolve_right (low v jv)
  obtain ⟨u,ju,uv,consec⟩ := C.prior jv ⟨x,jx,p⟩
  have step := D.gap C ht ju jv uv consec (D.both C ht ju).2 (D.both C ht jv).1
  have vt : v ≠ t := fun e => jx.2.2 (e ▸ p)
  have hu : u ∈ S := step ▸ seg.prev hv vt
  exact not_le.mpr (C.height uv) (least u ⟨hu,ju⟩)

end

section

variable {F : Frame V} {f : V → V} {x y z t u v w : V} {a b k i j : Fin 3}
variable {X : V → ℕ} {L : ℕ}
variable {h r s : V}

structure First (F : Frame V) (k : Fin 3) (X : V → ℕ) (L : ℕ) (t h : V) : Prop where
  level : X t = L
  j : F.J k X L t h
  lo : ∀ u v, X u = L → F.J k X L u v → ¬ F.R k v h

lemma Top.first [Fintype V] (C : Strict F f)
    (ex : ∃ t h, X t = L ∧ F.J k X L t h) : ∃ t h, First F k X L t h := by
  let A := {h | ∃ t, X t = L ∧ F.J k X L t h}
  have ne : A.Nonempty := by
    obtain ⟨t,h,d⟩ := ex
    exact ⟨h,t,d⟩
  obtain ⟨h,⟨t,ht,j⟩,lo⟩ := Set.exists_min_image A
    (fun x => {v | F.R k v x}.ncard) (Set.toFinite _) ne
  exact ⟨t,h,ht,j,fun u v hu jv d => not_le.mpr (C.height d) (lo v ⟨u,hu,jv⟩)⟩

/-- The predecessor of the first incomparable upper vertex is
in one of the two levels under consideration. -/
lemma Top.pred [Fintype V] (D : Top F a b k X L) (C : Strict F f)
    (M : First F k X L t h) :
    L ≤ X (f h) ∧ F.E k (f h) h ∧ F.R k (f h) t ∧ F.R a t (f h) := by
  have ht := M.level
  have j := M.j
  obtain ⟨_,bt⟩ := D.both C ht j
  have tp := Ne.symm (D.not_first C ht j)
  obtain ⟨i,d⟩ := (C.hit tp).mpr (fun e => C.ne bt (C.perm.1 e))
  have ib : i ≠ b := fun e => C.miss (bt.trans (e ▸ d))
  obtain ⟨l,eh⟩ := C.edge h
  have top : L ≤ X (f h) := by
    by_contra! below
    have ia : i ≠ a := fun e => not_le.mpr below (ht ▸ D.up (e ▸ d))
    have tk : F.R k t (f h) := third D.ab D.ak D.bk ia ib ▸ d
    have la : l = a := third D.bk D.ab.symm D.ak.symm
      (fun e => not_le.mpr (lt_trans below j.1) (D.dn (e ▸ (TransGen.single eh))))
      (fun e => j.2.1 (tk.tail (e ▸ eh)))
    obtain ⟨w,hw,r,u⟩ := D.entry C j.1 rfl (la ▸ eh)
    have jw : F.J k X L t w :=
      ⟨hw,fun h' => j.2.1 (h'.trans r),fun h' => C.clash D.bk u (h'.trans tk)⟩
    exact M.lo t w ht jw r
  have kh : F.R k (f h) h := by
    rcases top.eq_or_lt with eq|gt
    · by_contra no
      exact D.not_first C eq.symm ⟨j.1,no,fun e => C.miss e⟩ rfl
    exact (D.chain gt j.1 (C.diff h)).resolve_right (fun e => C.miss e)
  have kt : F.R k (f h) t := by
    have back : ¬ F.R k t (f h) := fun e => j.2.1 (e.trans kh)
    rcases top.eq_or_lt with eq|gt
    · exact (D.tie tp.symm (eq.symm.trans ht.symm)).resolve_right back
    by_contra no
    exact M.lo t (f h) ht ⟨gt,back,no⟩ kh
  have ia := third D.bk D.ab.symm D.ak.symm ib (fun e => C.asym kt (e ▸ d))
  exact ⟨top,C.arc kh eh,kt,ia ▸ d⟩

lemma Top.range (D : Top F a b k X L) (C : Strict F f)
    (M : First F k X L t h) (ph : F.E k (f h) h)
    (ls : L ≤ X s) (sp : F.R a s (f h)) : F.Comp k (f h) s := by
  rcases ls.eq_or_lt with eq|gt
  · rcases (D.up sp).eq_or_lt with e|e
    · exact D.tie (C.ne sp).symm e.symm
    · by_contra no
      exact M.lo s (f h) eq.symm ⟨eq ▸ e,fun r => no (.inr r),fun r => no (.inl r)⟩
        (.single ph)
  exact D.chain (lt_of_lt_of_le gt (D.up sp)) gt (C.ne sp).symm



/-- Force the last arc using the proper forward interval. -/
lemma Top.final_arc [Fintype V] (D : Top F a b k X L) (C : Strict F f)
    (small : F.Small) (M : First F k X L t h) (ph : F.E k (f h) h)
    (ta : F.R a t (f h)) :
    ∃ r, F.E a r (f h) ∧ F.R k (f h) r ∧ F.R b h r ∧ L ≤ X r := by
  obtain ⟨S,seg,r,rs,g,rp⟩ := C.last small ta
  have limits : L ≤ X r ∧ (r = t ∨ F.R k r t) := by
    rcases g with e|g
    · exact ⟨le_of_eq ((congrArg X e).trans M.level).symm,.inl e⟩
    have lr := le_trans M.level.ge (D.up g)
    refine ⟨lr,.inr ?_⟩
    rcases lr.eq_or_lt with eq|lt
    · exact (D.tie (C.ne g) (M.level.trans eq)).resolve_left (C.clash D.ak g)
    by_contra no
    exact D.avoid C M.level M.j seg (fun u => M.lo t u M.level) rs
      ⟨lt,C.clash D.ak g,no⟩
  have pr := (D.range C M ph limits.1 (.single rp)).resolve_right (C.clash D.ak (.single rp))
  have n : ¬ F.R k h r := by
    intro kr
    rcases limits.2 with e|g'
    · exact M.j.2.2 (e ▸ kr)
    · exact M.j.2.2 (kr.trans g')
  have hr : h ≠ r := by
    intro eq
    exact F.opp ph (eq.symm ▸ rp)
  obtain ⟨i,ir⟩ := (C.hit hr).mpr (F.ne rp)
  have ib := third D.ak D.ab D.bk.symm (i := i)
    (fun e => C.miss ((e ▸ ir : F.R a h r).tail rp)) (fun e => n (e ▸ ir))
  exact ⟨r,rp,pr,ib ▸ ir,limits.1⟩

/-- A path in b leaving the k-outneighbourhood of f h is impossible.
The gap at h and the rank bounds determine the colour of the new arc. -/
lemma Top.finish [Fintype V] (D : Top F a b k X L) (C : Strict F f)
    (M : First F k X L t h) (ph : F.E k (f h) h)
    (rp : F.E a r (f h)) (pr : F.R k (f h) r) (hr : F.R b h r) (lr : L ≤ X r) :
    False := by
  obtain ⟨u,v,start,e,g,pu,nv⟩ :=
    crossing (P := F.E k (f h)) hr ph (fun e => F.opp e rp)
  have hv : F.R b h v := .tail' start e
  have rest := reflTransGen_iff_eq_or_transGen.mp g
  have lv : L ≤ X v := rest.elim (fun eq => eq ▸ lr) (fun d => lr.trans (D.dn d))
  have ne : v ≠ f h := fun eq => C.miss (eq ▸ hv)
  have n : ¬ F.R k v (f h) := by
    intro vp
    rcases rest with eq|d
    · exact C.asym (eq ▸ pr) vp
    · exact C.clash D.bk d (vp.trans pr)
  obtain ⟨i,z⟩ := (C.hit ne).mpr (fun eq => C.ne hv (C.perm.1 eq))
  have ia := third D.bk D.ab.symm D.ak.symm (i := i)
    (fun eq => C.miss (hv.trans (eq ▸ z))) (fun eq => n (eq ▸ z))
  have vp : F.R a v (f h) := ia ▸ z
  have pv := (D.range C M ph lv vp).resolve_right n
  obtain ⟨_,w⟩ := F.orient ne (fun _ d => nv (C.arc pv d))
  exact D.ak (F.nr pu e (C.arc vp w) D.bk.symm D.ab.symm).symm

end

section

variable {F : Frame V} {f : V → V} {x y z t u v w : V} {a b k i j : Fin 3}

lemma palette (a : Fin 3) : ∃ b k : Fin 3, a ≠ b ∧ a ≠ k ∧ b ≠ k := by
  by_cases e : a = 0
  · exact ⟨1,2,by omega⟩
  by_cases h : a = 1
  · exact ⟨0,2,by omega⟩
  exact ⟨0,1,by omega⟩

lemma Strict.contradiction [Fintype V] [Nonempty V] (C : Strict F f) (small : F.Small) : False := by
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  obtain ⟨a,e⟩ := C.edge x
  obtain ⟨b,k,ab,ak,bk⟩ := palette a
  obtain ⟨X,D⟩ := C.scale small ab ak bk
  obtain ⟨L,T,ex⟩ := D.top
    ⟨f x,x,C.diff x,C.clash ak (.single e),fun r => C.miss r⟩
  obtain ⟨t,h,M⟩ := Top.first C ex
  obtain ⟨_,ph,_,ta⟩ := T.pred C M
  obtain ⟨_,rp,pr,hr,lr⟩ := T.final_arc C small M ph ta
  exact T.finish C M ph rp pr hr lr

lemma source_by_order (n : ℕ) :
    ∀ (V : Type) [Fintype V] [Nonempty V] (F : Frame V), Fintype.card V = n → F.Source := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V inst ne F card
    have small (G : Frame V) : G.Small := by
      intro S h ns
      let _ : Nonempty S := h.to_subtype
      obtain ⟨t,nt⟩ : ∃ t, t ∉ S := by
        by_contra! all
        exact ns (Set.eq_univ_of_forall all)
      have lt : Fintype.card S < n :=
        card ▸ Fintype.card_subtype_lt (p := fun v => v ∈ S) nt
      exact ih _ lt S (G.sub S) rfl
    by_contra fail
    obtain ⟨g,C⟩ := F.minimal (small F) fail
    exact (C.strict small).contradiction (small F)

/-- Unique path colours suffice for existence of a source.
No prescribed missed pairs or marked configuration are needed here. -/
theorem unique_source [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → Fin 3)
    (ht : IsTournament G)
    (nr : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (one : ∀ (i j : Fin 3) u v, u ≠ v →
      TransGen (fun x y => G.Adj x y ∧ c x y = i) u v →
      TransGen (fun x y => G.Adj x y ∧ c x y = j) u v → i = j) :
    ∃ v, ∀ w, w ≠ v → ∃ i, TransGen (fun x y => G.Adj x y ∧ c x y = i) v w := by
  let F : Frame V := {
    E := fun i x y => G.Adj x y ∧ c x y = i
    loop := fun h => ht.1 _ h.1
    opp := fun {i j x y} h g => (ht.2 _ _ (show x ≠ y by
      rintro rfl
      exact ht.1 _ h.1)).mp h.1 g.1
    total := by
      intro x y xy
      by_cases e : G.Adj x y
      · exact .inl ⟨_,e,rfl⟩
      · exact .inr ⟨_,(ht.2 _ _ xy.symm).mpr e,rfl⟩
    nr := by
      rintro x y z i j l ⟨e,rfl⟩ ⟨d,rfl⟩ ⟨g,rfl⟩
      exact nr x y z e d g
    one := fun h => one _ _ _ _ h }
  exact source_by_order _ V F rfl

end

end RainbowUnique

theorem OMA.solution : OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2.H3 := by
  intro V inst ne G c f R ht nr _ adj hit z y x a b _ _ k _ _ w _ _ _ _ _ _ one
  obtain ⟨v,src⟩ := RainbowUnique.unique_source G c ht nr one
  have diff : f v ≠ v := by
    have e := adj v
    intro eq
    rw [eq] at e
    exact ht.1 _ e
  exact (((hit v (f v) diff).mp (src _ diff)) rfl).elim
