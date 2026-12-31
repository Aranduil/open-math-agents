import OMAReductions.R_mse_23945_c2_R1_H2_R1
import Mathlib
-- Credit: @Qwert-ly

open private Boundary Boundary.mk Boundary.ne Boundary.sub Boundary.left Boundary.right Boundary.ends
  Card Card.mk Joint Joint.mk Summit Summit.mk Summit.net Summit.link Summit.pos Summit.size Summit.top
  Net Net.mk core from OMAReductions.R_mse_23945_c2_R1_H2_R1

section
open Classical
open OMA.SP OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
open Set renaming ncard_le_ncard → monoCard, ncard_sdiff_singleton_add_one → eraseCard,
  toFinite → finS, mem_image_of_mem → im, ncard_image_of_injective → imCard,
  sdiff_subset → subDel, subset_union_left → subL, subset_union_right → subR
namespace LastTriangle
noncomputable section

variable {V : Type} {G H : SimpleGraph V} {S T U W : Set V}
  {a b c d x y z v w : V} {e : V ≃ V} {k : ℕ}

-- Recover the argument types of the public interface.
private abbrev argTy {α : Type} {β : α → Prop} (_ : ∀ a, β a) := α
private abbrev lhs {α : Type} {x y : α} (_ : x = y) := x
private abbrev rhs {α : Type} {x y : α} (_ : x = y) := y
private abbrev premise {p q : Prop} (_ : p → q) := p
private abbrev Ink (V : Type) := argTy (@OMA.SP.Color.flip_flip V)
private abbrev mark (G : SimpleGraph V) (a b : V) (S : Set V) : Ink V :=
  rhs (tag_rev G b a S)
private abbrev innerS [Fintype V] (G : SimpleGraph V) (a b : V) :=
  lhs (inside_flip (G:=G) (a:=a) (b:=b))
private abbrev blockS [Fintype V] (G : SimpleGraph V) (a b : V) :=
  ({a,b} : Set V) ∪ innerS G a b
private abbrev Peak [Fintype V] (G : SimpleGraph V) (a b : V) (k : ℕ) :=
  premise (Summit.count (G:=G) (a:=a) (b:=b) (k:=k))
private def Agree (G H : SimpleGraph V) (e : V ≃ V) (S : Set V) :=
  ∀ x ∈ S, ∀ y ∈ S, H.Adj (e x) (e y) ↔ G.Adj x y
private def StrongSet (G : SimpleGraph V) (S : Set V) :=
  (G.induce S).Connected ∧ ∀ v, (G.induce (S \ {v})).Connected
private def contacts (G : SimpleGraph V) (a : V) (S : Set V) :=
  {x | x ∈ S ∧ G.Adj a x}
private abbrev deg (G : SimpleGraph V) (a : V) (S : Set V) :=
  (contacts G a S).ncard

private structure K (V : Type) where
  first : Ink V
  last : Ink V
  left : ℕ
  right : ℕ
  edge : Prop
  tri : Prop

private def K.turn (u : K V) : K V := ⟨u.last,u.first,u.right,u.left,u.edge,u.tri⟩
private lemma K.twice (u : K V) : u.turn.turn = u := rfl
private def key (G : SimpleGraph V) (a b : V) (S : Set V) : K V :=
  ⟨mark G a b S,mark G b a S,deg G a S,deg G b S,G.Adj a b,
    ∃ x ∈ S, G.Adj a x ∧ G.Adj b x⟩
private lemma turn_key : (key G a b S).turn = key G b a S := by
  have t : (∃ x ∈ S, G.Adj a x ∧ G.Adj b x) = (∃ x ∈ S, G.Adj b x ∧ G.Adj a x) :=
    propext ⟨fun ⟨x,i,p,q⟩ => ⟨x,i,q,p⟩,fun ⟨x,i,p,q⟩ => ⟨x,i,q,p⟩⟩
  unfold K.turn key
  simp only [t,G.adj_comm b a]

private lemma map_deg (m : Agree G H e S) (i : a ∈ S) :
    deg G a S = deg H (e a) (e '' S) := by
  have h : e '' contacts G a S = contacts H (e a) (e '' S) := by
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    exact ⟨fun ⟨x,u,t⟩ => by
      obtain rfl := e.injective t
      exact ⟨im e u.1,(m a i _ u.1).mpr u.2⟩,fun ⟨u,t⟩ => by
        have j : z ∈ S := by simpa using u
        exact ⟨z,⟨j,(m a i z j).mp t⟩,rfl⟩⟩
  rw [deg,deg,← h,imCard _ e.injective]

private lemma key_map (i : a ∈ S) (j : b ∈ S) (m : Agree G H e S)
    (p : e a = c) (q : e b = d) (r : e '' S = T) :
    key G a b S = key H c d T := by
  subst c d T
  have s : mark G a b S = mark H (e a) (e b) (e '' S) :=
    (tag_eq i j).mpr ⟨e,rfl,rfl,rfl,m⟩
  have t : mark G b a S = mark H (e b) (e a) (e '' S) :=
    (tag_eq j i).mpr ⟨e,rfl,rfl,rfl,m⟩
  unfold key
  rw [s,t,map_deg m i,map_deg m j, m a i b j]
  congr 1
  apply propext
  constructor
  · rintro ⟨x,l,f,g⟩
    exact ⟨_,im e l,(m _ i _ l).mpr f,(m _ j _ l).mpr g⟩
  rintro ⟨_,⟨x,l,rfl⟩,f,g⟩
  exact ⟨_,l,(m _ i _ l).mp f,(m _ j _ l).mp g⟩

private lemma key_get (i : a ∈ S) (j : b ∈ S) (h : key G a b S = key H c d T) :
    ∃ e : V ≃ V, e a = c ∧ e b = d ∧ e '' S = T ∧ Agree G H e S :=
  (tag_eq i j).mp (congrArg K.first h)

variable [Fintype V]

private lemma minTwo (s : StrongSet G S) (i : a ∈ S) (n : 3 ≤ S.ncard) :
    2 ≤ deg G a S := by
  obtain ⟨x,hx,f⟩ := conn_neighbor s.1 i (by omega)
  have := eraseCard hx (finS S)
  obtain ⟨y,hy,g⟩ := conn_neighbor (s.2 x) ⟨i,f.ne⟩ (by omega)
  have m := monoCard (show ({y,x} : Set V) ⊆ contacts G a S from
    Set.insert_subset ⟨hy.1,g⟩ (Set.singleton_subset_iff.mpr ⟨hx,f⟩))
  rwa [Set.ncard_pair (show y ≠ x from hy.2)] at m

private lemma twoOnly (i : x ∈ S) (j : y ∈ S) (n : x ≠ y)
    (f : G.Adj a x) (g : G.Adj a y) (l : deg G a S = 2) :
    contacts G a S = {x,y} :=
  (Set.eq_of_subset_of_ncard_le (show ({x,y} : Set V) ⊆ contacts G a S from
    Set.insert_subset ⟨i,f⟩ (Set.singleton_subset_iff.mpr ⟨j,g⟩))
    (by rw [Set.ncard_pair n];exact l.le)).symm

private lemma lop (h : (G.induce S).Connected) (i : b ∈ S) (n : b ≠ a)
    (f : ∀ z ∈ S, G.Adj a z → z = b) : (G.induce (S \ {a})).Connected := by
  apply connected_of_part (show b ∈ S \ {a} from ⟨i,n⟩)
  intro x hx
  by_contra t
  obtain ⟨p,hp,hps,q,hq,nq,g⟩ := part_cross_both h hx.1 i
    (self_part G hx) (fun j => t (part_rev j))
  by_cases u : q = a
  · subst q
    exact t (f p hps g.symm ▸ part_rev hp)
  exact nq (part_edge hp ⟨hq,u⟩ g)

private lemma triBound (s : StrongSet G S) (i : a ∈ S) (j : b ∈ S)
    (n : 4 ≤ S.ncard) (m : G.Adj a b) (t : (key G a b S).tri)
    (l : deg G a S = 2) : 3 ≤ deg G b S := by
  obtain ⟨x,hx,f,g⟩ := t
  by_contra! u
  have := minTwo s j (by omega)
  have p := twoOnly j hx g.ne m f l
  have q := twoOnly i hx f.ne m.symm g (show deg G b S = 2 by omega)
  have r : ¬ S \ {x} ⊆ ({a,b} : Set V) := by
    intro r
    have h := monoCard r
    rw [Set.ncard_pair m.ne] at h
    have := eraseCard hx (finS _)
    omega
  obtain ⟨z,hz,d⟩ := Set.not_subset.mp r
  obtain ⟨w,hw,_,v,hv,o,e⟩ := part_cross_both (s.2 x) ⟨i,f.ne⟩ hz
    (show a ∈ ({a,b} : Set V) from Or.inl rfl) d
  rcases hw with rfl|hw
  · exact (p.subset ⟨hv.1,e⟩).elim (fun h => o (Or.inr h)) hv.2
  change w = b at hw
  subst w
  exact (q.subset ⟨hv.1,e⟩).elim (fun h => o (Or.inl h)) hv.2

private def Safe (G : SimpleGraph V) (a : V) (S : Set V) (v : V) :=
  (G.induce ((S \ {v}) \ {a})).Connected
private def Good (G : SimpleGraph V) (a : V) (S : Set V) (v : V) :=
  Safe G a S v ∧ 2 ≤ deg G a (S \ {v})

private lemma growOne (s : (G.induce S).Connected) (t : (G.induce T).Connected)
    (l : T ⊂ S) : ∃ v ∈ S, v ∉ T ∧ (G.induce (S \ {v})).Connected := by
  let F := {U | T ⊆ U ∧ U ⊂ S ∧ (G.induce U).Connected}
  obtain ⟨U,⟨j,u,c⟩,p⟩ := Set.exists_max_image F Set.ncard (finS _)
    ⟨T,Set.Subset.rfl,l,t⟩
  obtain ⟨v,m,o,h,_⟩ := conn_extend c s u.1 u.2
  have r : S ⊆ U ∪ {v} := by
    by_contra g
    have q := p _ ⟨j.trans subL,⟨Set.union_subset u.1 (Set.singleton_subset_iff.mpr m),g⟩,h⟩
    exact (Set.ncard_lt_ncard (show U ⊂ U ∪ {v} from
      ⟨subL,fun f => o (f (Or.inr rfl))⟩)).not_ge q
  have e : S \ {v} = U := Set.Subset.antisymm
    (fun _ i => (r i.1).resolve_right i.2) (Set.subset_sdiff_singleton u.1 o)
  exact ⟨v,m,fun i => o (j i),e.symm ▸ c⟩

private lemma Peak.ends (h : Peak G a b k) : premise (Link.symm (G:=G) (a:=a) (b:=b)) := by
  obtain ⟨_,i,_⟩ := h
  exact i

private lemma Peak.weight (h : Peak G a b k) : (innerS G a b).ncard = k := by
  obtain ⟨_,_,_,i,_⟩ := h
  exact i

private lemma Peak.connected (h : Peak G a b k) (v : V) :
    (G.induce {x | x ≠ v}).Connected := by
  obtain ⟨⟨_,c,_⟩,_⟩ := h
  exact c v

private lemma good_exists (h : Peak G a b k) (k5 : 5 ≤ k) :
    ∃ v ∈ innerS G a b, Good G a (blockS G a b) v := by
  have copy := h
  obtain ⟨⟨free,connG,_,many,_,high⟩,link,pos,size,_⟩ := copy
  have r : ∃ U, StrongSet G U ∧ a ∈ U ∧ b ∈ U ∧ U ⊂ blockS G a b := by
    by_contra n
    obtain ⟨x,i⟩ := (Set.ncard_pos (finS (innerS G a b))).mp (size.symm ▸ pos)
    let C0 : Set V := {x | ∀ S : Set V, StrongSet G S ∧ Fintype.card V + 1 < 2*S.ncard → x ∈ S}
    have q := part_piece G (U := C0ᶜ) (show x ∈ C0ᶜ from i.1)
    obtain ⟨u,Y,p,t,_,e⟩ := Link.minimal link free connG many n q i.2
    have w := (Link.minimal link free connG many n p t).1
    have l := Narrow.one_two u high
    have m := Narrow.one_two w high
    have g := size
    rw [e] at g
    have bnd := g.symm.le.trans (Set.ncard_union_le _ _)
    omega
  obtain ⟨X,sub,s,c,d,i,j,_,t⟩ := Reducible.ear (G:=G) (a:=a) (b:=b) free connG r
  have sz := Narrow.one_two t high
  let S := blockS G a b
  have m : X ⊆ S := sub.trans subR
  have q : 3 ≤ (S \ X).ncard := by
    rw [Set.ncard_sdiff m]
    have b : S.ncard = k+2 := Summit.count h
    omega
  have ax : a ∈ S \ X := ⟨band_a _ _ _,fun p => (inside_sub (sub p)).1 rfl⟩
  have bx : b ∈ S \ X := ⟨band_b _ _ _,fun p => (inside_sub (sub p)).2 rfl⟩
  obtain ⟨z,hz⟩ := conn_nonempty (show (G.induce X).Connected from by obtain ⟨_,hX,_⟩ := t;exact hX)
  obtain ⟨v,hv,nv,conn⟩ := growOne ((Summit.solid h).2 a) (s.2 a)
    ⟨fun _ u => ⟨u.1.1,u.2⟩,fun f => (f ⟨m hz,(inside_sub (sub hz)).1⟩).1.2 hz⟩
  have vX : v ∈ X := by by_contra l;exact nv ⟨⟨hv.1,l⟩,hv.2⟩
  refine ⟨v,sub vX,?_,(minTwo s ax q).trans (monoCard ?_)⟩
  · unfold Safe
    rwa [Set.sdiff_sdiff_comm]
  exact fun y p => ⟨⟨p.1.1,fun e => p.1.2 ((show y=v from e).symm ▸ vX)⟩,p.2⟩


-- A new terminal c with one contact b besides the common terminal.
private structure Tip (G : SimpleGraph V) (a b c : V) (S : Set V) : Prop where
  ha : a ∈ S
  hb : b ∈ S
  ab : a ≠ b
  out : c ∉ S
  next : G.Adj c b
  only : ∀ x ∈ S, G.Adj c x → x = a ∨ x = b

omit [Fintype V] in
private lemma Tip.ac (p : Tip G a b c S) : a ≠ c := fun h => p.out (h ▸ p.ha)

omit [Fintype V] in
private lemma Tip.count (p : Tip G a b c S) (f : G.Adj a c) :
    deg G c (insert c S) = 2 := by
  have l : contacts G c (insert c S) = {a,b} := by
    refine Set.Subset.antisymm ?_ (Set.insert_subset ⟨Or.inr p.ha,f.symm⟩
      (Set.singleton_subset_iff.mpr ⟨Or.inr p.hb,p.next⟩))
    intro x i
    exact p.only _ (i.1.resolve_left i.2.ne.symm) i.2
  rw [deg,l,Set.ncard_pair p.ab]

private lemma Tip.inc (p : Tip G a b c S) (f : G.Adj a c) :
    deg G a (insert c S) = deg G a S + 1 := by
  have l : contacts G a (insert c S) = insert c (contacts G a S) := by
    ext x
    simp only [contacts,Set.mem_ofPred_eq,Set.mem_insert_iff]
    grind
  unfold deg
  rw [l,Set.ncard_insert_of_notMem (show c ∉ contacts G a S from fun i => p.out i.1) (finS _)]

private lemma Tip.force (p : Tip G a b c S) (s : StrongSet G (insert c S))
    (l : 4 ≤ (insert c S).ncard) :
    G.Adj a c ∧ deg G c (insert c S) = 2 ∧ (G.induce (S \ {a})).Connected ∧
    (G.Adj a b → (key G a c (insert c S)).tri ∧ 2 ≤ deg G a S) := by
  have e : G.Adj a c := by
    by_contra n
    have u : contacts G c (insert c S) ⊆ {b} := by
      intro x i
      exact (p.only _ (i.1.resolve_left i.2.ne.symm) i.2).resolve_left
        (fun h => n (h ▸ i.2.symm))
    have q := (minTwo s (Set.mem_insert _ _) (by omega)).trans (monoCard u)
    simp at q
  refine ⟨e,p.count e,?_,?_⟩
  · have t := lop (s.2 a) (b:=b) (a:=c) ⟨Or.inr p.hb,p.ab.symm⟩ p.next.ne.symm
      (fun x i g => (p.only _ (i.1.resolve_left g.ne.symm) g).resolve_left i.2)
    rwa [Set.sdiff_sdiff_comm,Set.insert_sdiff_self_of_notMem p.out] at t
  intro f
  have q := triBound s (Set.mem_insert c S) (Or.inr p.ha) l e.symm
    ⟨b,Or.inr p.hb,p.next,f⟩ (p.count e)
  rw [p.inc e] at q
  exact ⟨⟨b,Or.inr p.hb,f,p.next⟩,by omega⟩

omit [Fintype V] in
private lemma plusMap (m : Agree G H e S) (r : e '' S = T) (i : c ∉ S) (j : d ∉ T)
    (l : ∀ x ∈ S, H.Adj d (e x) ↔ G.Adj c x) :
    ∃ f : V ≃ V, Set.EqOn f e S ∧ f c = d ∧ f '' insert c S = insert d T ∧
      Agree G H f (insert c S) := by
  let f := e.trans (Equiv.swap (e c) d)
  have h : Set.EqOn f e S := by
    intro x hx
    exact Equiv.swap_apply_of_ne_of_ne (e.injective.ne (fun u => i (u ▸ hx)))
      (fun u => j (r.subset ⟨x,hx,u⟩))
  have g : f c = d := Equiv.swap_apply_left _ _
  refine ⟨f,h,g,by rw [Set.image_insert_eq,g,Set.image_congr h,r],?_⟩
  rintro x (rfl|u) y (rfl|v)
  · simp
  · rw [g,h v];exact l _ v
  · rw [h u,g]
    exact ⟨fun z => ((l _ u).mp z.symm).symm,fun z => ((l _ u).mpr z.symm).symm⟩
  rw [h u,h v];exact m _ u _ v

omit [Fintype V] in
private lemma Tip.lift {a' b' c' : V} (h : Tip G a b c S) (g : Tip H a' b' c' T)
    (p : G.Adj a c) (q : H.Adj a' c') (l : key G a b S = key H a' b' T) :
    key G a c (insert c S) = key H a' c' (insert c' T) := by
  obtain ⟨e,i,j,r,m⟩ := key_get h.ha h.hb l
  obtain ⟨f,k,t,u,o⟩ := plusMap m r h.out g.out (by
    intro x hx
    constructor
    · intro z
      rcases g.only _ (r.subset (im e hx)) z with s|s
      · rw [e.injective (s.trans i.symm)];exact p.symm
      rw [e.injective (s.trans j.symm)];exact h.next
    intro z
    rcases h.only x hx z with rfl|rfl
    · rw [i];exact q.symm
    rw [j];exact g.next)
  exact key_map (Or.inr h.ha) (Set.mem_insert _ _) o ((k h.ha).trans i) t u

private def Step (A B : K V) :=
  ∃ (G : SimpleGraph V) (a b c v : V) (S : Set V),
    v ∈ S ∧ Tip G a b c (S \ {v}) ∧ c ∉ S ∧ G.Adj a c ∧ Good G a S v ∧
    key G a b S = A ∧ key G a c (insert c (S \ {v})) = B

omit [Fintype V] in
private lemma Step.move {A B : K V} (h : Step A B) (e0 : key H x y T = A)
    (o : z ∉ T) (p : H.Adj x z)
    (u : ∀ w ∈ T, w ≠ x → w ≠ y → ¬ H.Adj z w) (f : H.Adj z y) :
    ∃ w ∈ T, w ≠ x ∧ w ≠ y ∧ Good H x T w ∧ key H x z (insert z (T \ {w})) = B := by
  obtain ⟨G,a,b,c,v,S,i,t,_,j,g,l,rfl⟩ := h
  obtain ⟨e,rfl,rfl,rfl,m⟩ := key_get t.ha.1 t.hb.1 (l.trans e0.symm)
  have av : a ≠ v := t.ha.2
  have bv : b ≠ v := t.hb.2
  have d := e.injective.ne t.ab
  have s : e '' (S \ {v}) = (e '' S) \ {e v} := by rw [Set.image_sdiff e.injective,Set.image_singleton]
  have n : Agree G H e (S \ {v}) := fun _ h _ k => m _ h.1 _ k.1
  refine ⟨e v,im e i,e.injective.ne av.symm,e.injective.ne bv.symm,⟨?_,?_⟩,?_⟩
  · have a' : Agree G H e ((S \ {v}) \ {a}) := fun _ h _ k => n _ h.1 _ k.1
    have h' := (OnSet.iso (G:=G) (H:=H) (e:=e) (S:=(S \ {v}) \ {a}) a').some.connected_iff.mp g.1
    rwa [Set.image_sdiff e.injective,Set.image_singleton,s] at h'
  · rw [← s,← map_deg n t.ha];exact g.2
  have t' : Tip H (e a) (e b) z ((e '' S) \ {e v}) := by
    refine ⟨⟨im e t.ha.1,e.injective.ne av⟩,⟨im e t.hb.1,e.injective.ne bv⟩,d,
      fun h => o h.1,f,?_⟩
    intro w hw l'
    by_contra! k
    exact u w hw.1 k.1 k.2 l'
  exact (t.lift t' j p (key_map t.ha t.hb n rfl rfl s)).symm

-- Peel a path starting at the second terminal.
private def Stem (G : SimpleGraph V) (a b : V) (S : Set V) : ℕ → Prop
  | 0 => G.Adj a b
  | n+1 => G.Adj a b ∧ ∃ x, Tip G a x b (S \ {b}) ∧ Stem G a x (S \ {b}) n

omit [Fintype V] in
private lemma stem_map {n : ℕ} (l : Stem G a b S n) (m : Agree G H e S)
    (i : a ∈ S) (j : b ∈ S) : Stem H (e a) (e b) (e '' S) n := by
  induction n generalizing b S with
  | zero => exact (m a i b j).mpr l
  | succ n ih =>
    obtain ⟨p,x,t,h⟩ := l
    have d : Agree G H e (S \ {b}) := fun _ u _ v => m _ u.1 _ v.1
    refine ⟨(m _ i _ j).mpr p,e x,?_,?_⟩
    · rw [← Set.image_singleton,← Set.image_sdiff e.injective]
      refine ⟨im e t.ha,im e t.hb,e.injective.ne t.ab,by simp,(m _ j _ t.hb.1).mpr t.next,?_⟩
      rintro _ ⟨y,hy,rfl⟩ f
      exact (t.only y hy ((m _ j _ hy.1).mp f)).imp (congrArg e) (congrArg e)
    rw [← Set.image_singleton,← Set.image_sdiff e.injective]
    exact ih h d t.ha t.hb

private lemma stem_keep {n : ℕ} (l : Stem G a b S n) (s : Safe G a S v)
    (i : a ∈ S) (j : b ∈ S) (u : v ∈ S) (av : a ≠ v) (bv : b ≠ v)
    (k : n+3 ≤ S.ncard) : Stem G a b (S \ {v}) n := by
  induction n generalizing b S with
  | zero => exact l
  | succ n ih =>
    obtain ⟨p,x,t,r⟩ := l
    have xv : x ≠ v := by
      intro eq
      have q := eraseCard u (finS _)
      have z := eraseCard (show a ∈ S \ {v} from ⟨i,av⟩) (finS _)
      obtain ⟨y,hy,f⟩ := conn_neighbor s (show b ∈ (S \ {v}) \ {a} from ⟨⟨j,bv⟩,p.ne.symm⟩)
        (by omega)
      exact (t.only y ⟨hy.1.1,f.ne.symm⟩ f).elim hy.2 (fun d => hy.1.2 (d.trans eq))
    have g := lop s (b:=x) (a:=b) ⟨⟨t.hb.1,xv⟩,t.ab.symm⟩ t.next.ne.symm
      (fun y hy f => (t.only _ ⟨hy.1.1,f.ne.symm⟩ f).resolve_left hy.2)
    have g' : Safe G a (S \ {b}) v := by
      unfold Safe
      rw [Set.sdiff_sdiff_comm (s:=S) (t:={b}),Set.sdiff_sdiff_comm (s:=S \ {v})]
      exact g
    refine ⟨p,x,?_,?_⟩
    · rw [Set.sdiff_sdiff_comm]
      exact ⟨⟨t.ha,av⟩,⟨t.hb,xv⟩,t.ab,fun h => t.out h.1,t.next,fun _ h => t.only _ h.1⟩
    rw [Set.sdiff_sdiff_comm]
    exact ih r g' t.ha t.hb ⟨u,bv.symm⟩ xv (by have := eraseCard j (finS _);omega)

private lemma stem_iso {n : ℕ} (l : Stem G a b S n) (r : Stem H c d T n)
    (i : a ∈ S) (j : b ∈ S) (p : c ∈ T) (q : d ∈ T)
    (s : S.ncard = n+2) (t : T.ncard = n+2) : key G a b S = key H c d T := by
  induction n generalizing b d S T with
  | zero =>
    change G.Adj a b at l
    change H.Adj c d at r
    have h : ({a,b}:Set V) = S := Set.eq_of_subset_of_ncard_le
      (Set.insert_subset i (Set.singleton_subset_iff.mpr j)) (by rw [Set.ncard_pair l.ne,s])
    have g : ({c,d}:Set V) = T := Set.eq_of_subset_of_ncard_le
      (Set.insert_subset p (Set.singleton_subset_iff.mpr q)) (by rw [Set.ncard_pair r.ne,t])
    subst S T
    obtain ⟨e,_,u,m,w⟩ := plusMap (G:=G) (H:=H) (e:=Equiv.swap a c)
      (S:={a}) (T:={c}) (by rintro _ rfl _ rfl;simp) (by simp)
      (show b ∉ ({a}:Set V) from l.ne.symm) (show d ∉ ({c}:Set V) from r.ne.symm)
      (by rintro _ rfl; simp [l.symm,r.symm])
    rw [Set.pair_comm b a,Set.pair_comm d c] at m
    rw [Set.pair_comm b a] at w
    have ea : e a = c := by
      have v := m.subset (im e (show a ∈ ({a,b}:Set V) from Or.inl rfl))
      exact v.resolve_right (by rw [← u];exact e.injective.ne l.ne)
    exact key_map (Or.inl rfl) (Or.inr rfl) w ea u m
  | succ n ih =>
    obtain ⟨f,x,h,o⟩ := l
    obtain ⟨g,y,m,z⟩ := r
    have k := ih o z h.ha h.hb m.ha m.hb (by have := eraseCard j (finS _);omega)
      (by have := eraseCard q (finS _);omega)
    simpa only [Set.insert_sdiff_self_of_mem j,Set.insert_sdiff_self_of_mem q] using h.lift m f g k

private def Tall (k : ℕ) (A : K V) (n : ℕ) :=
  ∃ (G : SimpleGraph V) (a b : V) (S : Set V),
    a ∈ S ∧ b ∈ S ∧ S.ncard = k+2 ∧ key G a b S = A ∧ Stem G a b S n

private lemma advance {A B : K V} {n : ℕ} (h : Tall k A n) (m : Step A B) (l : n < k) :
    Tall k B (n+1) := by
  obtain ⟨G,a,b,S,i,j,s,rfl,p⟩ := h
  obtain ⟨H,x,y,z,v,T,u,t,o,f,g,e,rfl⟩ := m
  obtain ⟨d,rfl,rfl,rfl,w⟩ := key_get i j e.symm
  have r := stem_map p w i j
  have h := imCard S d.injective
  have q := eraseCard u (finS _)
  refine ⟨H,d a,z,insert z ((d '' S) \ {v}),Or.inr t.ha,Set.mem_insert _ _,?_,rfl,?_⟩
  · rw [Set.ncard_insert_of_notMem t.out (finS _)]
    omega
  refine ⟨f,d b,?_,?_⟩ <;> rw [Set.insert_sdiff_self_of_notMem t.out]
  · exact t
  exact stem_keep r g.1 t.ha.1 t.hb.1 u t.ha.2 t.hb.2 (by omega)

private lemma tall_unique {A B : K V} (p : Tall k A k) (q : Tall k B k) : A = B := by
  obtain ⟨_,_,_,_,i,j,s,rfl,l⟩ := p
  obtain ⟨_,_,_,_,x,y,t,rfl,r⟩ := q
  exact stem_iso l r i j x y s t


private abbrev Ctr (G : SimpleGraph V) :=
  {x | ∀ S : Set V, StrongSet G S ∧ Fintype.card V + 1 < 2*S.ncard → x ∈ S}
private abbrev side (G : SimpleGraph V) (a b : V) := key G a b (blockS G a b)
private abbrev cutG (G : SimpleGraph V) (b c : V) :=
  lhs (snip_rev (G:=G) (a:=b) (b:=c))

private structure Pairing (G : SimpleGraph V) (a b c : V) (k : ℕ) : Prop where
  one : Peak G a b k
  two : Peak G a c k
  diff : b ≠ c
  size : Fintype.card V = 2*k+3
  core : (Ctr G).ncard = 3
  low : 2 ≤ k

variable {A B D E F X Y Z : K V} {a' b' c' : V}

private def Duo (G : SimpleGraph V) (k : ℕ) (A B : K V) :=
  ∃ a b c, Pairing G a b c k ∧ side G a b = A ∧ side G a c = B

namespace Pairing
variable (h : Pairing G a b c k)
include h
private lemma sw : Pairing G a c b k := ⟨h.two,h.one,h.diff.symm,h.size,h.core,h.low⟩
private lemma duo : Duo G k (side G a b) (side G a c) := ⟨_,_,_,h,rfl,rfl⟩
private lemma ab : a ≠ b := (Peak.ends h.one).2.2.1
private lemma ac : a ≠ c := (Peak.ends h.two).2.2.1
private lemma out : c ∉ blockS G a b := by
  rintro (u|u)
  · exact u.elim h.ac.symm h.diff.symm
  exact u.1 (Peak.ends h.two).2.1

private lemma apart : Disjoint (innerS G a b) (innerS G a c) := by
  apply Set.disjoint_left.mpr
  intro x i j
  exact (inside_unique i j).elim (fun u => h.diff u.2) (fun u => h.ac u.1)

private lemma outside : (Ctr G)ᶜ = innerS G a b ∪ innerS G a c := by
  symm
  apply Set.eq_of_subset_of_ncard_le (fun _ i => i.elim (fun q => q.1) (fun q => q.1))
  rw [Set.ncard_union_eq h.apart]
  have i : (innerS G a b).ncard = k := Peak.weight h.one
  have j : (innerS G a c).ncard = k := Peak.weight h.two
  have s := Set.ncard_add_ncard_compl (Ctr G)
  rw [Nat.card_eq_fintype_card,h.size,h.core] at s
  omega

private lemma peaks (p : Peak G x y k) :
    ((x=a ∧ y=b) ∨ (x=b ∧ y=a)) ∨ ((x=a ∧ y=c) ∨ (x=c ∧ y=a)) := by
  obtain ⟨z,i⟩ := (Set.ncard_pos (finS (innerS G x y))).mp (by rw [Peak.weight p];have := h.low;omega)
  exact (h.outside.subset i.1).imp (inside_unique i) (inside_unique i)

private lemma far : (blockS G a c)ᶜ = blockS G a b \ {a} := by
  have m : blockS G a b \ {a} ⊆ (blockS G a c)ᶜ := by
    rintro x ⟨u,o⟩ v
    rcases u with (l|l)|l
    · exact o l
    · exact h.sw.out ((show x=b from l) ▸ v)
    exact v.elim (fun q => q.elim o (fun t => h.out ((show x=c from t) ▸ (Or.inr l : x ∈ blockS G a b))))
      (Set.disjoint_left.mp h.apart l)
  symm
  apply Set.eq_of_subset_of_ncard_le m
  have l := Set.ncard_add_ncard_compl (blockS G a c)
  rw [Nat.card_eq_fintype_card,h.size] at l
  have i := eraseCard (show a ∈ blockS G a b from band_a _ _ _) (finS _)
  have j : (blockS G a b).ncard = k+2 := Summit.count h.one
  have u : (blockS G a c).ncard = k+2 := (Summit.count h.two)
  omega

private lemma cover : blockS G a b ∪ blockS G a c = Set.univ :=
  Set.eq_univ_of_forall fun _ => or_iff_not_imp_right.mpr fun n => (h.far.subset n).1

private lemma only (i : x ∈ blockS G a b) (f : G.Adj c x) : x = a ∨ x = b :=
  i.resolve_right (fun j => h.out (inside_neighbor j f.symm))

private lemma gap (i : x ∈ blockS G a b) (u : x ≠ a) (j : y ∈ blockS G a c)
    (t : y ≠ a) (f : G.Adj x y) : x=b ∧ y=c := by
  have l := h.far.symm.subset ⟨i,u⟩
  have r := h.sw.far.symm.subset ⟨j,t⟩
  exact ⟨(i.resolve_right (fun w => r (inside_neighbor w f))).resolve_left u,
    (j.resolve_right (fun w => l (inside_neighbor w f.symm))).resolve_left t⟩

private lemma edge : G.Adj b c := by
  obtain ⟨x,i,u,y,t,n,f⟩ := part_cross_both (Peak.connected h.one a)
    (show b ∈ {z | z ≠ a} from h.ab.symm) (show c ∈ {z | z ≠ a} from h.ac.symm)
    (show b ∈ blockS G a b from band_b _ _ _) h.out
  obtain ⟨rfl,rfl⟩ := h.gap i u ((h.cover.symm.subset (Set.mem_univ y)).resolve_left n) t f
  exact f

private lemma joined : premise (Joint.rev (G:=cutG G b c) (b:=a)
    (U:=blockS G a b) (W:=blockS G a c)) := by
  refine Joint.mk (band_a _ _ _) (band_a _ _ _) ?_
  intro x i u y j t
  exact ⟨fun l => h.far.symm.subset ⟨i,u⟩ (l.symm ▸ j),fun f => f.2 (Or.inl (h.gap i u j t f.1))⟩

private lemma glue (g : Pairing H a' b' c' k) (p : side G a b = side H a' b')
    (q : side G a c = side H a' c') : Nonempty (G ≃g H) := by
  obtain ⟨e,i,j,r,m⟩ := key_get (band_a _ _ _) (band_b _ _ _) p
  obtain ⟨f,u,v,s,n⟩ := key_get (band_a _ _ _) (band_b _ _ _) q
  have l : Agree (cutG G b c) (cutG H b' c') e (blockS G a b) := by
    intro x hx y hy
    exact (unchanged (a:=b') (b:=c') (G:=H) (fun t => g.out t.2) _
      (r.subset (im e hx)) _ (r.subset (im e hy))).symm.trans
      ((m _ hx _ hy).trans (unchanged (a:=b) (b:=c) (fun t => h.out t.2) _ hx _ hy))
  have l' : Agree (cutG G b c) (cutG H b' c') f (blockS G a c) := by
    intro x hx y hy
    exact (unchanged (a:=b') (b:=c') (G:=H) (fun t => g.sw.out t.1) _
      (s.subset (im f hx)) _ (s.subset (im f hy))).symm.trans
      ((n _ hx _ hy).trans (unchanged (a:=b) (b:=c) (fun t => h.sw.out t.1) _ hx _ hy))
  obtain ⟨d,t,w,o⟩ := Joint.glue (e:=e) (f:=f) (H:=cutG H b' c') h.joined
    (by
      have hr : e '' blockS G a b = blockS H a' b' := r
      have hs : f '' blockS G a c = blockS H a' c' := s
      rw [i,hr,hs]
      exact g.joined) (u.trans i.symm) l l'
  rw [h.cover] at o
  have z := unsnip (G:=G) (H:=H) (a:=b) (b:=c) (c:=b') (d:=c') o
    ((t (band_b _ _ _)).trans j) ((w (band_b _ _ _)).trans v) (iff_of_true h.edge g.edge)
  exact ⟨⟨d,fun {x y} => z x (Set.mem_univ _) y (Set.mem_univ _)⟩⟩

private lemma tip (i : v ∈ innerS G a b) : Tip G a b c (blockS G a b \ {v}) :=
  ⟨⟨band_a _ _ _,(inside_sub i).1.symm⟩,⟨band_b _ _ _,(inside_sub i).2.symm⟩,
    h.ab,fun u => h.out u.1,h.edge.symm,fun _ u => h.only u.1⟩

private lemma locate (i : v ∉ Ctr G) (j : v ∉ blockS G a c) : v ∈ innerS G a b :=
  (h.outside.subset i).resolve_right (fun t => j (Or.inr t))

private lemma total : (G.neighborSet a).ncard = (side G a b).left + (side G a c).left := by
  have r : G.neighborSet a = contacts G a (blockS G a b) ∪ contacts G a (blockS G a c) := by
    ext x
    exact ⟨fun f => (h.cover.symm.subset (Set.mem_univ x)).imp (fun i => ⟨i,f⟩) (fun i => ⟨i,f⟩),
      fun u => u.elim (fun i => i.2) (fun i => i.2)⟩
  rw [r,Set.ncard_union_eq (Set.disjoint_left.mpr fun _ i j =>
    h.far.symm.subset ⟨i.1,i.2.ne.symm⟩ j.1)]
  rfl
end Pairing

private lemma Duo.swap (p : Duo G k A B) : Duo G k B A := by
  obtain ⟨_,_,_,h,rfl,rfl⟩ := p
  exact h.sw.duo

private lemma Duo.iso (p : Duo G k A B) (q : Duo H k A B) : Nonempty (G ≃g H) := by
  obtain ⟨_,_,_,h,rfl,rfl⟩ := p
  obtain ⟨_,_,_,g,i,j⟩ := q
  exact h.glue g i.symm j.symm

private lemma Duo.start (p : Duo G k A B) (f : A.edge) : Tall k A 0 := by
  obtain ⟨_,_,_,h,rfl,rfl⟩ := p
  exact ⟨G,_,_,_,band_a _ _ _,band_b _ _ _,Summit.count h.one,rfl,f⟩


private def Hard (A : K V) :=
  ∃ (G : SimpleGraph V) (a b : V) (S : Set V), a ∈ S ∧ b ∈ S ∧ StrongSet G S ∧ 4 ≤ S.ncard ∧
    key G a b S = A

omit [Fintype V] in
private lemma Hard.turn (p : Hard A) : Hard A.turn := by
  obtain ⟨G,a,b,S,i,j,s,l,rfl⟩ := p
  exact ⟨G,b,a,S,j,i,s,l,turn_key.symm⟩

omit [Fintype V] in
private lemma Hard.get (p : Hard (key G a b S)) : StrongSet G S ∧ 4 ≤ S.ncard := by
  obtain ⟨_,_,_,_,i,j,s,l,q⟩ := p
  obtain ⟨e,_,_,rfl,m⟩ := key_get i j q
  exact ⟨Solid.image (e:=e) s m,by rwa [imCard _ e.injective]⟩

private lemma Duo.hard (p : Duo G k A B) : Hard A := by
  obtain ⟨a,b,c,h,rfl,rfl⟩ := p
  exact ⟨G,a,b,blockS G a b,band_a _ _ _,band_b _ _ _,(Summit.solid h.one),
    (Summit.count h.one).symm ▸ Nat.add_le_add_right h.low 2,rfl⟩

private abbrev extS (G : SimpleGraph V) (a b c v : V) :=
  insert c (blockS G a b \ {v})
private abbrev extK (G : SimpleGraph V) (a b c v : V) := key G a c (extS G a b c v)

private structure Hit (A B Z : K V) : Prop where
  edge : Z.edge ↔ B.edge
  rear : Z.right = if B.edge then 2 else 1
  bound : A.left ≤ Z.left + (if B.edge then 0 else 1)
  force : Hard Z → B.edge ∧ (A.edge → Z.tri ∧ 3 ≤ Z.left ∧ Step A Z)

private lemma Pairing.hit (h : Pairing G a b c k) (i : v ∈ innerS G a b) :
    Hit (side G a b) (side G a c) (extK G a b c v) := by
  have p := h.tip i
  let S := blockS G a b \ {v}
  have j : v ∈ blockS G a b := Or.inr i
  refine ⟨Iff.rfl,?_,?_,?_⟩
  · change deg G c (insert c S) = if G.Adj a c then 2 else 1
    split
    · exact p.count ‹G.Adj a c›
    next n =>
      have r : contacts G c (insert c S) = {b} := by
        refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨Or.inr p.hb,p.next⟩)
        intro x u
        exact (p.only _ (u.1.resolve_left u.2.ne.symm) u.2).resolve_left (fun q => n (q ▸ u.2.symm))
      rw [deg,r,Set.ncard_singleton]
  · have l : deg G a (blockS G a b) ≤ deg G a S + 1 := by
      have u : contacts G a (blockS G a b) ⊆ insert v (contacts G a S) := by
        intro x t
        by_cases q : x=v
        · exact Or.inl q
        exact Or.inr ⟨⟨t.1,q⟩,t.2⟩
      exact (monoCard u).trans (Set.ncard_insert_le _ _)
    change deg G a (blockS G a b) ≤ deg G a (insert c S) + (if G.Adj a c then 0 else 1)
    split
    · rw [p.inc ‹G.Adj a c›,Nat.add_zero];exact l
    exact l.trans (Nat.add_le_add_right
      (monoCard (show contacts G a S ⊆ contacts G a (insert c S) from
        fun _ t => ⟨Or.inr t.1,t.2⟩)) _)
  intro r
  obtain ⟨s,n⟩ := Hard.get r
  obtain ⟨f,_,g,u⟩ := p.force s n
  refine ⟨f,fun l => ?_⟩
  obtain ⟨t,d⟩ := u l
  exact ⟨t,by change 3 ≤ deg G a (insert c S);rw [p.inc f];exact Nat.succ_le_succ d,
    G,a,b,c,v,_,j,p,h.out,f,⟨g,d⟩,rfl,rfl⟩

private def Alts (X Y D E : K V) := (D=X ∧ E=Y) ∨ (D=Y ∧ E=X)
private def MatchUp (B Z E W : K V) :=
  (B=E ∧ Z=W) ∨ (B=E.turn ∧ Z=W.turn) ∨ (Z=E ∧ B=W) ∨ (Z=E.turn ∧ B=W.turn)
private def Reply (A B X Y Z : K V) :=
  Hit A B Z ∧ ∃ D E W, Alts X Y D E ∧ Hit D E W ∧ MatchUp B Z E W

private lemma Pairing.extEq (h : Pairing G a b c k) (i : v ∈ innerS G a b) :
    extS G a b c v = ({a,c} : Set V) ∪ ((blockS G a c)ᶜ \ {v}) := by
  rw [h.far]
  have q : a ∈ blockS G a b := band_a _ _ _
  have u := (inside_sub i).1
  ext x
  simp only [extS,Set.mem_insert_iff,Set.mem_union,Set.mem_sdiff,Set.mem_singleton_iff]
  grind

private lemma Pairing.display {r₁ r₂ : V} (h : Pairing G a b c k) (g : Pairing H x y z k)
    (i : v ∈ innerS G a b) (j : w ∈ innerS H x y)
    (m : Agree G H e {r | r ≠ v}) (f : e a = r₁) (l : e c = r₂)
    (o : ({r₁,r₂}:Set V) = {x,z})
    (r : (e '' innerS G a c = innerS H x z ∧
          e '' ((blockS G a c)ᶜ \ {v}) = (blockS H x z)ᶜ \ {w}) ∨
         (e '' ((blockS G a c)ᶜ \ {v}) = innerS H x z ∧
          e '' innerS G a c = (blockS H x z)ᶜ \ {w})) :
    (side G a c = key H r₁ r₂ (blockS H x z) ∧ extK G a b c v = key H r₁ r₂ (extS H x y z w)) ∨
    (extK G a b c v = key H r₁ r₂ (blockS H x z) ∧ side G a c = key H r₁ r₂ (extS H x y z w)) := by
  have p := h.tip i
  have q : v ∉ blockS G a c := h.far.symm.subset ⟨Or.inr i,(inside_sub i).1⟩
  have n : v ∉ extS G a b c v := fun t => t.elim (fun d => h.out (d ▸ (Or.inr i : v ∈ blockS G a b)))
    (fun d => d.2 rfl)
  have a0 : Agree G H e (blockS G a c) := fun _ i _ j => m _ (fun t => q (t ▸ i)) _ (fun t => q (t ▸ j))
  have b0 : Agree G H e (extS G a b c v) := by
    intro x ix y iy
    refine m x ?_ y ?_
    · intro t; subst x; exact n ix
    · intro t; subst y; exact n iy
  have ai : a ∈ extS G a b c v := Or.inr p.ha
  have ci : c ∈ extS G a b c v := Or.inl rfl
  rcases r with ⟨s,t⟩|⟨s,t⟩
  · refine Or.inl ⟨key_map (band_a _ _ _) (band_b _ _ _) a0 f l ?_,key_map ai ci b0 f l ?_⟩
    · rw [blockS,blockS,Set.image_union,Set.image_insert_eq,Set.image_singleton,f,l,o,s]
    rw [h.extEq i,g.extEq j,Set.image_union,Set.image_insert_eq,Set.image_singleton,f,l,o,t]
  refine Or.inr ⟨key_map ai ci b0 f l ?_,key_map (band_a _ _ _) (band_b _ _ _) a0 f l ?_⟩
  · rw [h.extEq i,blockS,Set.image_union,Set.image_insert_eq,Set.image_singleton,f,l,o,s]
  rw [g.extEq j,blockS,Set.image_union,Set.image_insert_eq,Set.image_singleton,f,l,o,t]


private def SplitAt (G H : SimpleGraph V) (a c x z v w : V) (e : V ≃ V) :=
  (e '' innerS G a c = innerS H x z ∧
    e '' ((blockS G a c)ᶜ \ {v}) = (blockS H x z)ᶜ \ {w}) ∨
  (e '' ((blockS G a c)ᶜ \ {v}) = innerS H x z ∧
    e '' innerS G a c = (blockS H x z)ᶜ \ {w})

private lemma Pairing.answer (h : Pairing G a b c k) (g : Pairing H x y z k)
    (i : v ∈ innerS G a b) (l : Safe G a (blockS G a b) v) (d : SameDeck G H) :
    Reply (side G a b) (side G a c) (side H x y) (side H x z) (extK G a b c v) := by
  obtain ⟨σ,f⟩ := d
  obtain ⟨e,o,m⟩ := extendCard (f v)
  have r : v ∈ (blockS G a c)ᶜ := h.far.symm.subset ⟨Or.inr i,(inside_sub i).1⟩
  have p := h.tip i
  have s : (G.induce ((blockS G a c)ᶜ \ {v})).Connected := by
    rw [h.far,Set.sdiff_sdiff_comm]
    exact l
  have n : 2 ≤ (blockS G a b \ {v}).ncard := by
    have t := eraseCard (show v ∈ blockS G a b from Or.inr i) (finS _)
    have q : (blockS G a b).ncard = k+2 := (Summit.count h.one)
    have := h.low
    omega
  obtain ⟨u,j,t⟩ := conn_neighbor ((Summit.solid h.one).2 v) p.ha n
  have iu : u ∈ (blockS G a c)ᶜ \ {v} := ⟨h.far.symm.subset ⟨j.1,t.ne.symm⟩,j.2⟩
  have ib : b ∈ (blockS G a c)ᶜ \ {v} := ⟨h.far.symm.subset ⟨p.hb.1,h.ab.symm⟩,p.hb.2⟩
  obtain ⟨q,iw,spl⟩ := Summit.place h.two g.one (e:=e) (w:=σ v) (Card.mk o m) r
    ⟨fun _ l => (Summit.away h.two).1.1 l.1,s,⟨u,iu,t⟩,b,ib,h.edge.symm⟩
  have w0 : σ v ∉ Ctr H := by rw [← o];exact mt (core_match m).mpr i.1
  have aux {y' z' : V} (g' : Pairing H x y' z' k)
      (p' : (e a=x ∧ e c=z') ∨ (e a=z' ∧ e c=x)) :
      ∃ W, Hit (side H x y') (side H x z') W ∧
        MatchUp (side G a c) (extK G a b c v) (side H x z') W := by
    have q' : innerS H (e a) (e c) = innerS H x z' := SamePair.eq_inside p' H
    have u' : blockS H (e a) (e c) = blockS H x z' := SamePair.eq_band p' H
    change σ v ∉ blockS H (e a) (e c) at iw
    have j' := g'.locate w0 (fun w => iw (u'.symm.subset w))
    change SplitAt G H a c (e a) (e c) v (σ v) e at spl
    unfold SplitAt at spl
    rw [u',q'] at spl
    refine ⟨_,g'.hit j',?_⟩
    rcases p' with ⟨i',l'⟩|⟨i',l'⟩
    · rcases h.display g' i j' m i' l' rfl spl with t'|t'
      · exact Or.inl t'
      exact Or.inr (Or.inr (Or.inl t'))
    have aa := h.display g' i j' m i' l' (Set.pair_comm _ _) spl
    rw [← turn_key (G:=H) (a:=x) (b:=z') (S:=blockS H x z'),
        ← turn_key (G:=H) (a:=x) (b:=z') (S:=extS H x y' z' (σ v))] at aa
    exact Or.inr (aa.imp (fun p => p) Or.inr)
  refine ⟨h.hit i,?_⟩
  rcases g.peaks q with j'|j'
  · obtain ⟨_,d',r'⟩ := aux g.sw j'
    exact ⟨_,_,_,Or.inr ⟨rfl,rfl⟩,d',r'⟩
  obtain ⟨_,d',r'⟩ := aux g j'
  exact ⟨_,_,_,Or.inl ⟨rfl,rfl⟩,d',r'⟩

private lemma Duo.test (p : Duo G k A B) (q : Duo H k X Y) (d : SameDeck G H)
    (l : 5 ≤ k) : ∃ Z, Reply A B X Y Z ∧ Z.right < Z.left ∧ (B.edge → Step A Z) := by
  obtain ⟨a,b,c,h,rfl,rfl⟩ := p
  obtain ⟨_,_,_,g,rfl,rfl⟩ := q
  obtain ⟨v,i,s⟩ := good_exists h.one l
  have r := h.answer g i s.1 d
  have t := h.tip i
  refine ⟨_,r,?_,fun f => ⟨_,_,_,_,_,_,Or.inr i,t,h.out,f,s,rfl,rfl⟩⟩
  rw [r.1.rear]
  split
  next f =>
    change 2 < deg G a (insert c (blockS G a b \ {v}))
    rw [t.inc f]
    exact Nat.succ_le_succ s.2
  change 1 < deg G a (insert c (blockS G a b \ {v}))
  exact s.2.trans (monoCard (fun _ u => ⟨Or.inr u.1,u.2⟩))

private lemma Duo.replay (p : Duo G k A B) (q : Duo H k X Y) (d : SameDeck G H)
    (f : B.edge) (m : Step A Z) : Reply A B X Y Z := by
  obtain ⟨a,b,c,h,rfl,rfl⟩ := p
  obtain ⟨_,_,_,g,rfl,rfl⟩ := q
  obtain ⟨w,i,u,v,t,rfl⟩ := m.move (H:=G) (x:=a) (y:=b) rfl h.out f
    (fun _ j x y g => (h.only j g).elim x y) h.edge.symm
  exact h.answer g (i.resolve_left fun o => o.elim u v) t.1 d

private lemma Duo.bad (p : Duo G k A B) (q : Duo H k X Y) (d : SameDeck G H)
    (e : A.edge) (t : A.tri) (u : A.left = 2) :
    ∃ Z, Reply A B X Y Z ∧ Z.left = Z.right ∧ ¬ Hard Z := by
  obtain ⟨a,b,c,h,rfl,rfl⟩ := p
  obtain ⟨_,_,_,g,rfl,rfl⟩ := q
  change G.Adj a b at e
  obtain ⟨v,i,m,n⟩ := t
  have j : v ∈ innerS G a b := i.resolve_left fun l => l.elim m.ne.symm n.ne.symm
  have z := twoOnly (band_b G a b) i n.ne e m u
  have safe : Safe G a (blockS G a b) v :=
    lop ((Summit.solid h.one).2 v) (h.tip j).hb h.ab.symm
      (fun _ l f => (z.subset ⟨l.1,f⟩).resolve_right l.2)
  have r := h.answer g j safe d
  have eq : contacts G a (blockS G a b \ {v}) = {b} :=
    Set.Subset.antisymm (fun _ l => (z.subset ⟨l.1.1,l.2⟩).resolve_right l.1.2)
      (Set.singleton_subset_iff.mpr ⟨(h.tip j).hb,e⟩)
  have l : (extK G a b c v).left = (extK G a b c v).right := by
    rw [r.1.rear]
    change deg G a (insert c (blockS G a b \ {v})) = if G.Adj a c then 2 else 1
    split
    · rw [(h.tip j).inc ‹G.Adj a c›,deg,eq,Set.ncard_singleton]
    next nn =>
      have s : contacts G a (insert c (blockS G a b \ {v})) = contacts G a (blockS G a b \ {v}) :=
        Set.Subset.antisymm (fun _ o => ⟨o.1.resolve_left (fun k' => nn (k' ▸ o.2)),o.2⟩)
          (fun _ o => ⟨Or.inr o.1,o.2⟩)
      rw [deg,s,eq,Set.ncard_singleton]
  refine ⟨_,r,l,fun w => ?_⟩
  obtain ⟨f,y⟩ := r.1.force w
  have m' := (y e).2.1
  rw [l,r.1.rear,if_pos f] at m'
  omega


private def Rooted (G H : SimpleGraph V) (a x : V) (S T : Set V) :=
  ∃ e : V ≃ V, e a=x ∧ e '' S=T ∧ Agree G H e S

namespace Pairing
variable (h : Pairing G a b c k) (g : Pairing H x y z k)
include h
private lemma coreList : Ctr G = {a,b,c} := by
  symm
  exact Set.eq_of_subset_of_ncard_le
    (Set.insert_subset (Peak.ends h.one).1 (Set.insert_subset (Peak.ends h.one).2.1
      (Set.singleton_subset_iff.mpr (Peak.ends h.two).2.1)))
    (by rw [h.core,Set.ncard_eq_three.mpr ⟨a,b,c,h.ab,h.ac,h.diff,rfl⟩])

include g
private lemma outer (m : Agree G H e {u | u ≠ c}) :
    (e c = z ∧ e '' blockS G a b = blockS H x y) ∨
    (e c = y ∧ e '' blockS G a b = blockS H x z) := by
  obtain ⟨r,t,p,q⟩ := Summit.uncut h.one g.one (e:=e) (w:=e c) (Card.mk rfl m) (Peak.ends h.two).2.1 h.out
  have n : e c ∉ e '' blockS G a b := by simpa using h.out
  have u : e c ∈ Ctr H := (core_match m).mp (Peak.ends h.two).2.1
  rw [g.coreList] at u
  rcases g.peaks p with f|f
  · have l : e '' blockS G a b = blockS H x y := q.trans (SamePair.eq_band f H)
    rw [l] at n
    exact Or.inl ⟨(u.resolve_left (fun i => n (Or.inl (Or.inl i)))).resolve_left
      (fun i => n (Or.inl (Or.inr i))),l⟩
  have l : e '' blockS G a b = blockS H x z := q.trans (SamePair.eq_band f H)
  rw [l] at n
  exact Or.inr ⟨(u.resolve_left (fun i => n (Or.inl (Or.inl i)))).resolve_right
    (fun i => n (Or.inl (Or.inr i))),l⟩

private lemma views (m : Agree G H e {u | u ≠ c}) (l : e c = z) :
    Rooted G H a x (blockS G a b) (blockS H x y) ∧
    Rooted G H a x (blockS G a c \ {c}) (blockS H x z \ {z}) := by
  have r := ((h.outer g m).resolve_right (fun f => g.diff (f.1.symm.trans l))).2
  obtain ⟨v,i,j⟩ := Summit.route h.two
  obtain ⟨t,u,f⟩ := j.2.2.1
  have k' := i u
  have n : t ∉ blockS G a b := h.sw.far.symm.subset ⟨Or.inr k',(inside_sub k').1⟩
  have t' : e t ∉ blockS H x y := by rw [← r];simpa using n
  have q : e t ∈ innerS H x z := by
    have v' : e t ∈ blockS H x z := (g.cover.symm.subset (Set.mem_univ _)).resolve_left t'
    exact v'.resolve_left (fun p => p.elim (fun d => t' (Or.inl (Or.inl d)))
      (fun d => (inside_sub k').2 (e.injective (d.trans l.symm))))
  have w : e a = x := by
    have u' := inside_neighbor q ((m _ h.ac _ (inside_sub k').2).mpr f).symm
    by_contra o
    exact g.sw.far.symm.subset ⟨u',o⟩ (r.subset (im e (band_a _ _ _)))
  refine ⟨⟨e,w,r,fun _ i _ j => m _ (fun u => h.out (u ▸ i)) _ (fun u => h.out (u ▸ j))⟩,
    e,w,?_,fun _ i _ j => m _ i.2 _ j.2⟩
  have eq : e '' (blockS G a c \ {a}) = blockS H x z \ {x} := by
    rw [← h.sw.far,← g.sw.far,Equiv.image_compl,r]
  have r' : e '' blockS G a c = blockS H x z := by
    have i : a ∈ blockS G a c := band_a _ _ _
    have j : x ∈ blockS H x z := band_a _ _ _
    calc
      _ = e '' insert a (blockS G a c \ {a}) := by rw [Set.insert_sdiff_self_of_mem i]
      _ = _ := by rw [Set.image_insert_eq,eq,w,Set.insert_sdiff_self_of_mem j]
  rw [Set.image_sdiff e.injective,Set.image_singleton,r',l]

private lemma align (d : SameDeck G H) :
    ∃ y' z', Pairing H x y' z' k ∧
      (G.neighborSet a).ncard = (H.neighborSet x).ncard ∧
      (Rooted G H a x (blockS G a b) (blockS H x y') ∧
       Rooted G H a x (blockS G a c \ {c}) (blockS H x z' \ {z'})) ∧
      (Rooted G H a x (blockS G a c) (blockS H x z') ∧
       Rooted G H a x (blockS G a b \ {b}) (blockS H x y' \ {y'})) := by
  obtain ⟨σ,o⟩ := d
  obtain ⟨e,p,m⟩ := extendCard (o c)
  obtain ⟨f,q,n⟩ := extendCard (o b)
  obtain ⟨u,r,t⟩ := extendCard (o a)
  have s : σ a ∈ Ctr H := r ▸ (core_match t).mp (Peak.ends h.one).1
  rw [g.coreList] at s
  have j : σ c = z ∨ σ c = y := p ▸ (h.outer g m).imp And.left And.left
  have i : σ b = z ∨ σ b = y := q ▸ (h.sw.outer g n).imp And.left And.left
  have ab := σ.injective.ne h.ab
  have ac := σ.injective.ne h.ac
  have bc := σ.injective.ne h.diff
  have a' : σ a = x := by simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at s;grind
  have w := deg_eq (show 3 ≤ Fintype.card V by have := h.size;omega) σ o a
  rw [a'] at w
  rcases j with l|l
  · exact ⟨_,_,g,w,h.views g m (p.trans l),h.sw.views g.sw n (q.trans
      (i.resolve_left (fun d' => bc (d'.trans l.symm))))⟩
  exact ⟨_,_,g.sw,w,h.views g.sw m (p.trans l),h.sw.views g n (q.trans
    (i.resolve_right (fun d' => bc (d'.trans l.symm))))⟩
end Pairing

private lemma Duo.sum (p : Duo G k A B) (q : Duo H k X Y) (d : SameDeck G H) :
    A.left + B.left = X.left + Y.left := by
  obtain ⟨_,_,_,h,rfl,rfl⟩ := p
  obtain ⟨_,_,_,g,rfl,rfl⟩ := q
  obtain ⟨_,_,_,w,_⟩ := h.align g d
  exact h.total.symm.trans (w.trans g.total)

private lemma Alts.pair (h : Alts X Y D E) (q : Duo H k X Y) : Duo H k D E := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact q
  exact q.swap

omit [Fintype V] in
private lemma Alts.mem (h : Alts X Y D E) : E=X ∨ E=Y :=
  h.elim (fun t => Or.inr t.2) (fun t => Or.inl t.2)

private lemma Duo.low (q : Duo H k X Y) : 2 ≤ X.left := by
  obtain ⟨a,b,c,h,rfl,rfl⟩ := q
  exact minTwo (Summit.solid h.one) (band_a _ _ _) (by
    have hc : (blockS H a b).ncard = k + 2 := Summit.count h.one
    have := h.low
    omega)

private lemma Duo.reverseHit (p : Duo G k A B) (q : Duo H k X Y) (d : SameDeck G H)
    (e : A.edge) (t : A.tri) (u : A.left=2) (n : B≠X) (m : B≠Y) :
    B.left = B.right ∧ (B=X.turn ∨ B=Y.turn) := by
  obtain ⟨Z,⟨r,D,E,W,i,j,o⟩,eq,no⟩ := p.bad q d e t u
  have l := i.pair q
  rcases o with ⟨f,_⟩|⟨f,g⟩|⟨f,_⟩|⟨f,_⟩
  · exact (i.mem.elim (fun a => n (f.trans a)) (fun a => m (f.trans a))).elim
  · have a := p.sum l d
    have b := j.bound
    have c := j.rear
    have k' := l.low
    rw [g] at eq
    change W.right = W.left at eq
    have z : D.left = 2 := by
      by_cases o : E.edge
      · rw [if_pos o] at b c
        omega
      rw [if_neg o] at b c
      omega
    refine ⟨?_,by rw [f];exact i.mem.imp (congrArg K.turn) (congrArg K.turn)⟩
    rw [f] at a ⊢
    change A.left + E.right = _ at a
    change E.right = E.left
    omega
  · exact (no (f.symm ▸ l.swap.hard)).elim
  exact (no (f.symm ▸ l.swap.hard.turn)).elim

private def Missing (B X Y : K V) := B ≠ X ∧ B ≠ Y

private structure Trade (A B X Y Z : K V) : Prop where
  result : ∃ D E W, Alts X Y D E ∧ Hit D E W ∧
    ((Z=E ∧ B=W) ∨ (Z=E.turn ∧ B=W.turn))
  hit : Hit A B Z
  gap : Z.right < Z.left
  move : Step A Z
  edge : B.edge

private lemma Reply.trade (r : Reply A B X Y Z) (_p : Duo G k A B) (q : Duo H k X Y)
    (n : Missing B X Y) (s : Z.right < Z.left) (m : B.edge → Step A Z) :
    Trade A B X Y Z := by
  obtain ⟨h,D,E,W,i,j,o⟩ := r
  have g := (i.pair q).swap.hard
  have a : (Z=E ∧ B=W) ∨ (Z=E.turn ∧ B=W.turn) := by
    rcases o with ⟨f,_⟩|⟨f,t⟩|l|l
    · exact (i.mem.elim (fun u => n.1 (f.trans u)) (fun u => n.2 (f.trans u))).elim
    · rw [t] at s
      change W.left < W.right at s
      -- The opposite common pole still has at least one contact.
      have l := (i.pair q).low
      have b := j.bound
      have c := j.rear
      by_cases x : E.edge
      · rw [if_pos x] at b c
        omega
      rw [if_neg x] at b c
      omega
    · exact Or.inl l
    exact Or.inr l
  have z : Hard Z := a.elim (fun f => f.1.symm ▸ g) (fun f => f.1.symm ▸ g.turn)
  have f := (h.force z).1
  exact ⟨⟨D,E,W,i,j,a⟩,h,s,m f,f⟩

private lemma Duo.trading (p : Duo G k A B) (q : Duo H k X Y) (d : SameDeck G H)
    (l : 5 ≤ k) (n : Missing B X Y) : ∃ Z, Trade A B X Y Z := by
  obtain ⟨Z,r,g,m⟩ := p.test q d l
  exact ⟨Z,r.trade p q n g m⟩


private lemma Step.gap (s : Step A Z) : Z.right < Z.left := by
  obtain ⟨G,a,b,c,v,S,_,t,_,f,g,_,rfl⟩ := s
  change deg G c (insert c (S \ {v})) < deg G a (insert c (S \ {v}))
  rw [t.count f,t.inc f]
  exact Nat.succ_le_succ g.2

omit [Fintype V] in
private lemma Trade.options (t : Trade A B X Y Z) :
    (Z=X ∨ Z=X.turn) ∨ (Z=Y ∨ Z=Y.turn) := by
  obtain ⟨_,_,_,i,_,h⟩ := t.result
  rcases i.mem with rfl|rfl <;> rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp

-- The intact band is itself an extension on the other card. Either
-- orientation gives unequal pole degrees, without reversing a Step.
private lemma Trade.unequal (t : Trade A B X Y Z) (p : Hard B)
    (x : X.edge) (y : Y.edge) : B.left ≠ B.right := by
  obtain ⟨D,E,W,i,j,r⟩ := t.result
  have f : D.edge := i.elim (fun u => u.1.symm ▸ x) (fun u => u.1.symm ▸ y)
  have hard : Hard W := by
    rcases r with ⟨_,h⟩|⟨_,h⟩
    · rw [← h]
      exact p
    have w : W = B.turn := by rw [h]; rfl
    rw [w]
    exact p.turn
  have gap : W.right < W.left := Step.gap (((j.force hard).2 f).2.2)
  intro eq
  rcases r with ⟨_,h⟩|⟨_,h⟩
  · rw [h] at eq
    exact gap.ne eq.symm
  rw [h] at eq
  change W.right = W.left at eq
  exact gap.ne eq

private lemma Trade.outer (t : Trade A B X Y Z) (p : Duo G k A B) (q : Duo H k X Y)
    (d : SameDeck G H) (opposite : Trade B A X Y F) (missingA : Missing A X Y)
    (x : X.edge) (y : Y.edge) :
    (Z=X ∨ Z=Y) ∧ (∃ D, (D=X ∨ D=Y) ∧ Step D B) := by
  obtain ⟨D,E,W,i,j,r⟩ := t.result
  have f : D.edge := i.elim (fun u => u.1.symm ▸ x) (fun u => u.1.symm ▸ y)
  have l : D=X ∨ D=Y := i.imp (fun u => u.1) (fun u => u.1)
  rcases r with ⟨g,h⟩|⟨_,h⟩
  · subst W
    exact ⟨g.symm ▸ i.mem,D,l,((j.force p.swap.hard).2 f).2.2⟩
  have w : W=B.turn := by rw [h];rfl
  subst W
  obtain ⟨e,force⟩ := j.force p.swap.hard.turn
  have tri : B.tri := (force f).1
  have a : B.left = 2 := by
    have l' := j.rear
    rw [if_pos e] at l'
    exact l'
  have eq : A.left = A.right :=
    (p.swap.reverseHit q d t.edge tri a missingA.1 missingA.2).1
  exact (opposite.unequal p.hard x y eq).elim

private lemma absent (p : Duo G k A B) (q : Duo H k X Y) (d : SameDeck G H)
    (l : 5 ≤ k) (m : Missing A X Y) (n : Missing B X Y) : False := by
  have u : Missing X A B := ⟨m.1.symm,n.1.symm⟩
  have v : Missing Y A B := ⟨m.2.symm,n.2.symm⟩
  have d' := SameDeck_reverse d
  obtain ⟨_,ta⟩ := p.trading q d l n
  obtain ⟨_,tb⟩ := p.swap.trading q d l m
  obtain ⟨_,tx⟩ := q.trading p d' l v
  obtain ⟨_,ty⟩ := q.swap.trading p d' l u
  have a := ta.outer p q d tb m ty.edge tx.edge
  have b := tb.outer p.swap q d ta n ty.edge tx.edge
  have x := tx.outer q p d' ty u tb.edge ta.edge
  have y := ty.outer q.swap p d' tx v tb.edge ta.edge
  have move {R S T : K V} {j : ℕ} (i : j < k)
      (h : Tall k R j) (g : Tall k S j) (z : ∃ D, (D=R ∨ D=S) ∧ Step D T) :
      Tall k T (j+1) := by
    obtain ⟨_,rfl|rfl,s⟩ := z
    · exact advance h s i
    exact advance g s i
  have all (j : ℕ) (i : j ≤ k) : Tall k A j ∧ Tall k B j ∧ Tall k X j ∧ Tall k Y j := by
    induction j with
    | zero => exact ⟨p.start tb.edge,p.swap.start ta.edge,q.start ty.edge,q.swap.start tx.edge⟩
    | succ j ih =>
      obtain ⟨r,s,t,w⟩ := ih (by omega)
      exact ⟨move i t w b.2,move i t w a.2,move i r s y.2,move i r s x.2⟩
  obtain ⟨r,_,t,_⟩ := all k le_rfl
  exact m.1 (tall_unique r t)

private lemma common_moves (p : Duo G k A B) (q : Duo H k A Y) (d : SameDeck G H)
    (l : 5 ≤ k) (n : Missing B A Y) : B.edge ∧ A.edge ∧ Step Y B ∧ Y≠A := by
  obtain ⟨Z,t⟩ := p.trading q d l n
  have f := t.edge
  have all {R : K V} (s : Step A R) : Trade A B A Y R :=
    (p.replay q d f s).trade p q n s.gap (fun _ => s)
  have fixed {R : K V} (s : Step A R) : R=A ∨ R=A.turn := by
    rcases (all s).options with i|j
    · exact i
    by_cases y : Y=A
    · rwa [y] at j
    have m : Missing Y A B := ⟨y,n.2.symm⟩
    have d' := SameDeck_reverse d
    obtain ⟨_,u⟩ := q.trading p d' l m
    have w := (q.replay p d' u.edge s).trade q p m s.gap (fun _ => s)
    rcases w.options with i|i
    · exact i
    have eq := Nat.add_left_cancel (p.sum q d)
    have r := s.gap
    rcases j with j|j <;> rcases i with i|i
    · exact (n.2 (i.symm.trans j)).elim
    · rw [j] at r i
      have z := congrArg K.right i
      change Y.right = B.left at z
      omega
    · rw [i] at r j
      have z := congrArg K.right j
      change B.right = Y.left at z
      omega
    have z := congrArg K.turn (i.symm.trans j)
    exact (n.2 z).elim
  have unique {R T : K V} (s : Step A R) (v : Step A T) : R=T := by
    have a := s.gap
    have b := v.gap
    rcases fixed s with i|i <;> rcases fixed v with j|j
    · exact i.trans j.symm
    · rw [i] at a
      rw [j] at b
      change A.left < A.right at b
      omega
    · rw [i] at a
      rw [j] at b
      change A.left < A.right at a
      omega
    exact i.trans j.symm
  have ae : A.edge := by
    have j := t.hit.edge.mpr f
    rcases fixed t.move with i|i <;> rw [i] at j <;> exact j
  obtain ⟨D,E,W,i,j,r⟩ := t.result
  have hard : Hard W := by
    rcases r with ⟨_,e⟩|⟨_,e⟩
    · rw [← e];exact p.swap.hard
    have w : W=B.turn := by rw [e];rfl
    rw [w];exact p.swap.hard.turn
  obtain ⟨edge,big⟩ := j.force hard
  have na : D≠A := by
    intro eq
    subst D
    have z := unique t.move (big ae).2.2
    subst W
    have b : B=E := by
      rcases r with ⟨p',q'⟩|⟨p',q'⟩
      · exact q'.trans p'
      rw [q',p'];rfl
    exact i.mem.elim (fun h => n.1 (b.trans h)) (fun h => n.2 (b.trans h))
  obtain ⟨i1,i2⟩ := i.resolve_left (fun h => na h.1)
  subst Y E
  -- D is the remaining band and E is the shared band.
  have de : D.edge := (q.trading p (SameDeck_reverse d) l ⟨na,n.2.symm⟩).choose_spec.edge
  obtain ⟨tri,gt,move⟩ := big de
  rcases r with ⟨_,o⟩|⟨z,o⟩
  · exact ⟨f,ae,o.symm ▸ move,na⟩
  have a2 : A.left = 2 := by
    have h := t.hit.rear
    rw [if_pos f,z] at h
    exact h
  have at' : A.tri := by
    have h := ((t.hit.force (z.symm ▸ p.hard.turn)).2 ae).1
    rw [z] at h
    exact h
  have r' := (p.reverseHit q d ae at' a2 n.1 n.2).1
  have b2 := j.rear
  rw [if_pos edge] at b2
  rw [o] at r'
  change W.right = W.left at r'
  omega

private lemma common (p : Duo G k A B) (q : Duo H k A Y) (d : SameDeck G H)
    (l : 5 ≤ k) : Nonempty (G ≃g H) := by
  by_cases h : B=Y
  · subst Y;exact p.iso q
  have aux {G H : SimpleGraph V} {B Y : K V} (p : Duo G k A B) (q : Duo H k A Y)
      (d : SameDeck G H) (n : B≠A) (m : B≠Y) : B.edge ∧ Step Y B ∧ Y≠A := by
    obtain ⟨f,_,s,t⟩ := common_moves p q d l ⟨n,m⟩
    exact ⟨f,s,t⟩
  have n : B≠A := by
    intro e
    exact (aux q p (SameDeck_reverse d) (by rw [← e]; exact fun t => h t.symm)
      (fun t => h t.symm)).2.2 e
  obtain ⟨f,u,m⟩ := aux p q d n h
  obtain ⟨g,v,_⟩ := aux q p (SameDeck_reverse d) m (fun t => h t.symm)
  have all (j : ℕ) (i : j ≤ k) : Tall k B j ∧ Tall k Y j := by
    induction j with
    | zero => exact ⟨p.swap.start f,q.swap.start g⟩
    | succ j ih =>
      obtain ⟨x,y⟩ := ih (by omega)
      exact ⟨advance y u i,advance x v i⟩
  exact (h (tall_unique (all k le_rfl).1 (all k le_rfl).2)).elim

private lemma large (p : Duo G k A B) (q : Duo H k X Y) (d : SameDeck G H)
    (l : 5 ≤ k) : Nonempty (G ≃g H) := by
  by_cases a : A=X
  · subst X;exact common p q d l
  by_cases b : A=Y
  · subst Y;exact common p q.swap d l
  by_cases c : B=X
  · subst X;exact common p.swap q d l
  by_cases f : B=Y
  · subst Y;exact common p.swap q.swap d l
  exact (absent p q d l ⟨a,b⟩ ⟨c,f⟩).elim


-- Small rooted cards. A partial symmetry with one exceptional point
-- can be replaced by a reflection on at most five moving points.
private def Sol (G : SimpleGraph V) (S : Set V) (a b d : V) :=
  key G a b S = key G a d S

private lemma swIn (i : x ∈ S) (j : y ∈ S) :
    Equiv.swap x y '' S = S := by
  apply Set.eq_of_subset_of_ncard_le _ (by rw [imCard _ (Equiv.swap _ _).injective])
  rintro _ ⟨z,u,rfl⟩
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

private lemma reflectTwo (i : a ∈ S) (j : b ∈ S) (l : d ∈ S) (r : x ∈ S) (t : y ∈ S)
    (ab : a≠b) (ad : a≠d) (ax : a≠x) (ay : a≠y)
    (bx : b≠x) (by' : b≠y) (dx : d≠x) (dy : d≠y)
    (m : G.Adj b x ↔ G.Adj d y) (n : G.Adj b y ↔ G.Adj d x)
    (q : ∀ u ∈ S, u≠b → u≠d → u≠x → u≠y →
      (G.Adj b u ↔ G.Adj d u) ∧ (G.Adj x u ↔ G.Adj y u)) :
    Sol G S a b d := by
  let f := (Equiv.swap b d).trans (Equiv.swap x y)
  have z (u : V) (ub : u≠b) (ud : u≠d) (ux : u≠x) (uy : u≠y) : f u=u := by
    simp only [f,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ub ud,
      Equiv.swap_apply_of_ne_of_ne ux uy]
  have fb : f b=d := by simp [f,Equiv.swap_apply_of_ne_of_ne dx dy]
  have fd : f d=b := by simp [f,Equiv.swap_apply_of_ne_of_ne bx by']
  have fx : f x=y := by simp [f,Equiv.swap_apply_of_ne_of_ne bx.symm dx.symm]
  have fy : f y=x := by simp [f,Equiv.swap_apply_of_ne_of_ne by'.symm dy.symm]
  have g (u : V) (hu : u ∈ S) :
      (G.Adj (f b) (f u) ↔ G.Adj b u) ∧ (G.Adj (f d) (f u) ↔ G.Adj d u) ∧
      (G.Adj (f x) (f u) ↔ G.Adj x u) ∧ (G.Adj (f y) (f u) ↔ G.Adj y u) := by
    rw [fb,fd,fx,fy]
    have s1 := G.adj_comm b d
    have s2 := G.adj_comm b x
    have s3 := G.adj_comm b y
    have s4 := G.adj_comm d x
    have s5 := G.adj_comm d y
    have s6 := G.adj_comm x y
    by_cases u1 : u=b
    · subst u;rw [fb];simp only [SimpleGraph.irrefl];grind
    by_cases u2 : u=d
    · subst u;rw [fd];simp only [SimpleGraph.irrefl];grind
    by_cases u3 : u=x
    · subst u;rw [fx];simp only [SimpleGraph.irrefl];grind
    by_cases u4 : u=y
    · subst u;rw [fy];simp only [SimpleGraph.irrefl];grind
    rw [z _ u1 u2 u3 u4]
    obtain ⟨p,o⟩ := q u hu u1 u2 u3 u4
    exact ⟨p.symm,p,o.symm,o⟩
  have eq : f '' S = S := by rw [show ⇑f = (Equiv.swap x y) ∘ (Equiv.swap b d) from rfl,
    Set.image_comp,swIn j l,swIn r t]
  apply key_map i j _ (z _ ab ad ax ay) fb eq
  intro v hv w hw
  have aux (u : V) (hu : u ∈ S) (s : V) (h : s=b ∨ s=d ∨ s=x ∨ s=y) :
      G.Adj (f s) (f u) ↔ G.Adj s u := by
    obtain ⟨h1,h2,h3,h4⟩ := g u hu
    rcases h with rfl|rfl|rfl|rfl <;> assumption
  by_cases a1 : v=b ∨ v=d ∨ v=x ∨ v=y
  · exact aux w hw v a1
  by_cases a2 : w=b ∨ w=d ∨ w=x ∨ w=y
  · have t' := aux v hv w a2
    exact ⟨fun o => (t'.mp o.symm).symm,fun o => (t'.mpr o.symm).symm⟩
  push Not at a1 a2
  rw [z v a1.1 a1.2.1 a1.2.2.1 a1.2.2.2,z w a2.1 a2.2.1 a2.2.2.1 a2.2.2.2]

private lemma fiveOnly (k : S.ncard ≤ 6)
    (i : a ∈ S) (j : b ∈ S) (l : d ∈ S) (r : x ∈ S) (s : y ∈ S) (t : z ∈ S)
    (n : a≠b ∧ a≠d ∧ a≠x ∧ a≠y ∧ a≠z ∧ b≠d ∧ b≠x ∧ b≠y ∧ b≠z ∧
      d≠x ∧ d≠y ∧ d≠z ∧ x≠y ∧ x≠z ∧ y≠z) :
    ∀ u ∈ S, u=a ∨ u=b ∨ u=d ∨ u=x ∨ u=y ∨ u=z := by
  have g : ({a,b,d,x,y,z}:Set V) ⊆ S := by
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨i,j,l,r,s,t⟩
  have o : ({a,b,d,x,y,z}:Set V).ncard = 6 := by
    rw [Set.ncard_insert_of_notMem (by simp;grind), Set.ncard_insert_of_notMem (by simp;grind),
      Set.ncard_insert_of_notMem (by simp;grind),Set.ncard_insert_of_notMem (by simp;grind),
      Set.ncard_pair n.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  exact fun _ h => (Set.eq_of_subset_of_ncard_le g (by omega)).symm.subset h

private structure Orbit (G : SimpleGraph V) (S : Set V) (a b d : V) (f : V ≃ V) : Prop where
  size : S.ncard ≤ 6
  ha : a ∈ S
  hb : b ∈ S
  hd : d ∈ S
  ab : a≠b
  ad : a≠d
  bd : b≠d
  fa : f a=a
  fb : f b=d
  fs : f '' S=S
  ok : Agree G G f (S \ {b})

namespace Orbit
variable {f : V ≃ V} (h : Orbit G S a b d f)
include h
omit [Fintype V] in
private lemma maps (i : x ∈ S) : f x ∈ S := h.fs.subset (im _ i)

private lemma trio (ix : x ∈ S) (iy : y ∈ S) (iz : z ∈ S)
    (fd : f d=b) (fx : f x=y) (fy : f y=z) (fz : f z=x)
    (n : a≠x ∧ a≠y ∧ a≠z ∧ b≠x ∧ b≠y ∧ b≠z ∧ d≠x ∧ d≠y ∧ d≠z ∧
      x≠y ∧ x≠z ∧ y≠z) (same : G.Adj b x ↔ G.Adj b y) : Sol G S a b d := by
  obtain ⟨ax,ay,az,bx,by',bz,dx,dy,dz,xy,xz,yz⟩ := n
  have all := fiveOnly h.size h.ha h.hb h.hd ix iy iz
    ⟨h.ab,h.ad,ax,ay,az,h.bd,bx,by',bz,dx,dy,dz,xy,xz,yz⟩
  have r (u : V) (i : u ∈ S) (k : u≠b) : G.Adj b (f u) ↔ G.Adj d u := by
    have w := h.ok d ⟨h.hd,h.bd.symm⟩ u ⟨i,k⟩
    rwa [fd] at w
  have r1 := r x ix bx.symm
  have r2 := r y iy by'.symm
  have r3 := r z iz bz.symm
  rw [fx] at r1
  rw [fy] at r2
  rw [fz] at r3
  apply reflectTwo h.ha h.hb h.hd iy iz h.ab h.ad ay az by' bz dy dz (same.symm.trans r3) r2
  intro u i ub ud uy uz
  rcases all u i with e|e|e|e|e|e
  · subst u
    have p := r a h.ha h.ab
    have m := h.ok y ⟨iy,by'.symm⟩ a ⟨h.ha,h.ab⟩
    rw [h.fa] at p
    rw [fy,h.fa] at m
    exact ⟨p,m.symm⟩
  · exact (ub e).elim
  · exact (ud e).elim
  · subst u
    have p := h.ok x ⟨ix,bx.symm⟩ z ⟨iz,bz.symm⟩
    rw [fx,fz] at p
    exact ⟨same.trans r1,p.trans ⟨fun t => t.symm,fun t => t.symm⟩⟩
  · exact (uy e).elim
  exact (uz e).elim

private lemma short (fd : f d=b) : Sol G S a b d := by
  by_cases q : ∀ x ∈ S, f (f x) = x
  · refine key_map h.ha h.hb ?_ h.fa h.fb h.fs
    have u (y : V) (i : y ∈ S) : G.Adj (f b) (f y) ↔ G.Adj b y := by
      rw [h.fb]
      by_cases o : y=b
      · subst y;simp [h.fb]
      by_cases l : f y=b
      · have e : y=d := f.injective (l.trans fd.symm)
        rw [l,e];exact ⟨fun t => t.symm,fun t => t.symm⟩
      have w := h.ok d ⟨h.hd,h.bd.symm⟩ (f y) ⟨h.maps i,l⟩
      rw [fd,q y i] at w
      exact w.symm
    intro x i y j
    by_cases l : x=b
    · subst x;exact u y j
    by_cases m : y=b
    · subst y;exact ⟨fun t => ((u x i).mp t.symm).symm,fun t => ((u x i).mpr t.symm).symm⟩
    exact h.ok _ ⟨i,l⟩ _ ⟨j,m⟩
  push Not at q
  obtain ⟨x,i,o⟩ := q
  have j := h.maps i
  have l := h.maps j
  have fa := h.fa
  have fb := h.fb
  have n : a≠x ∧ a≠f x ∧ a≠f (f x) ∧ b≠x ∧ b≠f x ∧ b≠f (f x) ∧
      d≠x ∧ d≠f x ∧ d≠f (f x) ∧ x≠f x ∧ x≠f (f x) ∧ f x≠f (f x) := by
    have inj {u v : V} (hu : f u = f v) : u = v := f.injective hu
    have inv (u : V) : f.symm (f u) = u := f.symm_apply_apply u
    grind (splits := 30)
  have all := fiveOnly h.size h.ha h.hb h.hd i j l (by
    have m1 := h.ab;have m2 := h.ad;have m3 := h.bd;grind)
  have m : f (f (f x))=x := by
    have r := all _ (h.maps l)
    have inj {u v : V} (hu : f u = f v) : u = v := f.injective hu
    have inv (u : V) : f.symm (f u) = u := f.symm_apply_apply u
    grind (splits := 30)
  by_cases s : G.Adj b x ↔ G.Adj b (f x)
  · exact h.trio i j l fd rfl rfl m n s
  by_cases t : G.Adj b (f x) ↔ G.Adj b (f (f x))
  · exact h.trio j l i fd rfl m rfl (by grind) t
  exact h.trio l i j fd m rfl rfl (by grind) (by grind)


private lemma longer (ix : x ∈ S) (fd : f d=x) (xb : x≠b) : Sol G S a b d := by
  have fa := h.fa
  have fb := h.fb
  have ab := h.ab
  have ad := h.ad
  have bd := h.bd
  have inj {u v : V} (hu : f u = f v) : u = v := f.injective hu

  have inv (u : V) : f.symm (f u) = u := f.symm_apply_apply u
  have ax : a≠x := by grind
  have dx : d≠x := by grind
  have free (u : V) (hu : u ∈ S) (ub : u≠b) (ud : u≠d) (ux : u≠x) (fx : f x=b) :
      f (f u) = u := by
    by_contra n
    have all := fiveOnly h.size h.ha h.hb h.hd ix hu (h.maps hu) (by grind)
    have l := all _ (h.maps (h.maps hu))
    -- Only used when the marked cycle has length three.
    grind
  have dd : G.Adj x (f x) ↔ G.Adj d x := by
    have l := h.ok d ⟨h.hd,bd.symm⟩ x ⟨ix,xb⟩
    rwa [fd] at l
  by_cases fx : f x=b
  · rw [fx] at dd
    have t : G.Adj b x ↔ G.Adj d x := (G.adj_comm b x).trans dd
    apply reflectTwo h.ha h.hb h.hd ix ix ab ad ax ax xb.symm xb.symm dx dx t t
    intro u hu ub ud ux _
    have p := h.ok x ⟨ix,xb⟩ (f u) ⟨h.maps hu,by grind⟩
    have q := h.ok d ⟨h.hd,bd.symm⟩ u ⟨hu,ub⟩
    rw [fx,free u hu ub ud ux fx] at p
    rw [fd] at q
    exact ⟨p.trans q,Iff.rfl⟩
  generalize hy : f x = y at dd fx
  have iy : y ∈ S := hy ▸ h.maps ix
  have ay : a≠y := by grind
  have dy : d≠y := by grind
  have xy : x≠y := by grind
  have s (u : V) (hu : u ∈ S) (ub : u≠b) (ud : u≠d) (ux : u≠x) (uy : u≠y)
      (fy : f y=b) : f u=u := by
    by_cases e : u=a
    · rw [e,fa]
    have all := fiveOnly h.size h.ha h.hb h.hd ix iy hu (by grind)
    have l := all _ (h.maps hu)
    grind
  have p := h.ok d ⟨h.hd,bd.symm⟩ y ⟨iy,fx⟩
  have q := h.ok x ⟨ix,xb⟩ y ⟨iy,fx⟩
  rw [fd] at p
  rw [hy] at q
  by_cases fy : f y=b
  · rw [fy] at p q
    apply reflectTwo h.ha h.hb h.hd ix iy ab ad ax ay xb.symm (fun h => fx h.symm) dx dy
      ((G.adj_comm b x).trans p)
      ((G.adj_comm b y).trans (q.trans dd))
    intro u hu ub ud ux uy
    have w := s u hu ub ud ux uy fy
    have p1 := h.ok d ⟨h.hd,bd.symm⟩ u ⟨hu,ub⟩
    have p2 := h.ok x ⟨ix,xb⟩ u ⟨hu,ub⟩
    have p3 := h.ok y ⟨iy,fx⟩ u ⟨hu,ub⟩
    rw [fd,w] at p1
    rw [hy,w] at p2
    rw [fy,w] at p3
    exact ⟨p3.trans (p2.trans p1),p2.symm⟩
  generalize hz : f y = z at p q fy
  have iz : z ∈ S := hz ▸ h.maps iy
  have all := fiveOnly h.size h.ha h.hb h.hd ix iy iz (by grind)
  have fz : f z=b := by
    have w := all _ (h.maps iz)
    grind
  have r := h.ok d ⟨h.hd,bd.symm⟩ z ⟨iz,fy⟩
  have u := h.ok x ⟨ix,xb⟩ z ⟨iz,fy⟩
  have v := h.ok y ⟨iy,fx⟩ z ⟨iz,fy⟩
  rw [fd,fz] at r
  rw [hy,fz] at u
  rw [hz,fz] at v
  apply reflectTwo h.ha h.hb h.hd ix iz ab ad ax (by grind) xb.symm (fun h => fy h.symm) dx (by grind)
    ((G.adj_comm b x).trans r)
    ((G.adj_comm b z).trans (v.trans (q.trans dd)))
  intro w hw wb wd wx wz
  rcases all w hw with e|e|e|e|e|e
  · subst w
    have p1 := h.ok d ⟨h.hd,bd.symm⟩ a ⟨h.ha,ab⟩
    have p2 := h.ok x ⟨ix,xb⟩ a ⟨h.ha,ab⟩
    have p3 := h.ok y ⟨iy,fx⟩ a ⟨h.ha,ab⟩
    have p4 := h.ok z ⟨iz,fy⟩ a ⟨h.ha,ab⟩
    rw [fd,fa] at p1
    rw [hy,fa] at p2
    rw [hz,fa] at p3
    rw [fz,fa] at p4
    exact ⟨p4.trans (p3.trans (p2.trans p1)),(p3.trans p2).symm⟩
  · exact (wb e).elim
  · exact (wd e).elim
  · exact (wx e).elim
  · subst w
    exact ⟨(G.adj_comm b y).trans (u.trans p),
      q.symm.trans ⟨fun t => t.symm,fun t => t.symm⟩⟩
  exact (wz e).elim
end Orbit

private lemma recoverSmall (s : S.ncard ≤ 6) (i : a ∈ S) (j : b ∈ S) (n : a≠b)
    (p : c ∈ T) (q : d ∈ T) (r : c≠d)
    (h : Rooted G H a c S T) (g : Rooted G H a c (S \ {b}) (T \ {d})) :
    key G a b S = key H c d T := by
  obtain ⟨e,rfl,rfl,m⟩ := h
  obtain ⟨x,hx,rfl⟩ := q
  have ax : a ≠ x := mt (congrArg e) r
  suffices z : Sol G S a b x from Eq.trans z (key_map i hx m rfl rfl rfl)
  by_cases u : b=x
  · subst x;rfl
  obtain ⟨f,l,w,o⟩ := g
  let t := f.trans e.symm
  have ta : t a=a := e.symm_apply_eq.mpr l
  have ts : t '' (S \ {b}) = S \ {x} := by
    rw [show ⇑t = e.symm ∘ f from rfl,Set.image_comp,w,← Set.image_singleton,← Set.image_sdiff e.injective,
      Equiv.symm_image_image]
  have z : Agree G G t (S \ {b}) := by
    intro y hy v hv
    have k := m _ (ts.subset (im t hy)).1 _ (ts.subset (im t hv)).1
    simp only [t,Equiv.trans_apply,Equiv.apply_symm_apply] at k
    exact k.symm.trans (o _ hy _ hv)
  let f' := t.trans (Equiv.swap (t b) x)
  have k' : Set.EqOn f' t (S \ {b}) := by
    intro y hy
    exact Equiv.swap_apply_of_ne_of_ne (t.injective.ne hy.2) (ts.subset (im t hy)).2
  have u' : f' b=x := Equiv.swap_apply_left _ _
  have v' : f' '' insert b (S \ {b}) = insert x (S \ {x}) := by
    rw [Set.image_insert_eq,u',Set.image_congr k',ts]
  rw [Set.insert_sdiff_self_of_mem j,Set.insert_sdiff_self_of_mem hx] at v'
  have h' : Orbit G S a b x f' := by
    refine ⟨s,i,j,hx,n,ax,u,(k' ⟨i,n⟩).trans ta,u',v',?_⟩
    intro y hy v hv
    rw [k' hy,k' hv]
    exact z y hy v hv
  by_cases l' : f' x=b
  · exact h'.short l'
  exact h'.longer (h'.maps hx) rfl l'


private lemma solvePair (h : Pairing G a b c k) (g : Pairing H x y z k)
    (d : SameDeck G H) : Nonempty (G ≃g H) := by
  by_cases l : 5 ≤ k
  · exact large h.duo g.duo d l
  obtain ⟨u,v,p,_,⟨i,j⟩,m,n⟩ := h.align g d
  apply h.glue p
  · exact recoverSmall (by have s : (blockS G a b).ncard=k+2 := Summit.count h.one;omega)
      (band_a _ _ _) (band_b _ _ _) h.ab (band_a _ _ _) (band_b _ _ _) p.ab i n
  exact recoverSmall (by have s : (blockS G a c).ncard=k+2 := Summit.count h.two;omega)
    (band_a _ _ _) (band_b _ _ _) h.ac (band_a _ _ _) (band_b _ _ _) p.ac m j

private def Eligible (G : SimpleGraph V) :=
  ¬ HasK4Minor G ∧ G.Connected ∧ (∀ v, (G.induce {x | x ≠ v}).Connected) ∧
  (∀ v, ∃ u w, G.Adj v u ∧ w ≠ v ∧ ¬ G.Adj v w ∧
    (G.neighborSet w).ncard + 1 = (G.neighborSet u).ncard) ∧
  (∀ v, 2 ≤ (G.neighborSet v).ncard) ∧ (∃ v, (G.neighborSet v).ncard = 2)

private def region (G : SimpleGraph V) (a b : V) := {x | x ∉ Ctr G ∧
  let S := {y | ∃ R ⊆ (Ctr G)ᶜ, (G.induce R).Connected ∧ x ∈ R ∧ y ∈ R}
  let touches := fun z => ∃ y ∈ S, G.Adj z y
  a ≠ b ∧ S ⊆ {y | y ≠ a ∧ y ≠ b} ∧ touches a ∧ touches b ∧
  ∀ z ∉ S, touches z → z = a ∨ z = b}

private lemma region_eq : region G a b = innerS G a b := by
  ext v
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact Boundary.mk h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  · intro h
    exact ⟨Boundary.ne h,Boundary.sub h,Boundary.left h,Boundary.right h,Boundary.ends h⟩

private def Ties (G : SimpleGraph V) (k : ℕ) :=
  ∃ a ∈ Ctr G, ∃ b ∈ Ctr G, ∃ c ∈ Ctr G, ∃ d ∈ Ctr G,
  a ≠ b ∧ c ≠ d ∧ ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
  (region G a b).ncard = k ∧ (region G c d).ncard = k ∧
  ∀ x ∈ Ctr G, ∀ y ∈ Ctr G, x ≠ y → (region G x y).ncard ≤ k

private lemma paired (p : Eligible G) (l : 2 ≤ k) (s : Fintype.card V=2*k+3)
    (n : (Ctr G).ncard=3) (t : Ties G k) : ∃ a b c, Pairing G a b c k := by
  obtain ⟨a,i,b,j,c,u,d,v,m,r,o,f,g,w⟩ := t
  obtain ⟨free,cg,conn,loose,low,two⟩ := p
  have make {x y : V} (hx : x ∈ Ctr G) (hy : y ∈ Ctr G) (xy : x≠y)
      (e : (region G x y).ncard=k) : Peak G x y k := by
    rw [region_eq] at e
    obtain ⟨z,hz⟩ := (Set.ncard_pos (finS (innerS G x y))).mp (by omega)
    refine Summit.mk (Net.mk free conn cg n.ge low ?_)
      ⟨hx,hy,xy,Or.inr ⟨_,part_piece G hz.1,hz.2⟩⟩ (by omega) e ?_
    · intro z
      obtain ⟨y',x',a',_,_,e'⟩ := loose z
      have := low x'
      exact ⟨y',a',by omega⟩
    intro a' b' m'
    change (innerS G a' b').ncard ≤ k
    rw [← region_eq]
    exact w a' m'.1 b' m'.2.1 m'.2.2.1
  have h := make i j m f
  have q := make u v r g
  by_cases ac : a=c
  · subst c
    exact ⟨a,b,d,h,q,fun e => o (Or.inl ⟨rfl,e⟩),s,n,l⟩
  by_cases ad : a=d
  · subst d
    exact ⟨a,b,c,h,Summit.rev q,fun e => o (Or.inr ⟨rfl,e⟩),s,n,l⟩
  by_cases bc : b=c
  · subst c
    exact ⟨b,a,d,Summit.rev h,q,ad,s,n,l⟩
  by_cases bd : b=d
  · subst d
    exact ⟨b,a,c,Summit.rev h,Summit.rev q,ac,s,n,l⟩
  have bnd := monoCard (show ({a,b,c,d}:Set V) ⊆ Ctr G from
    Set.insert_subset i (Set.insert_subset j (Set.insert_subset u (Set.singleton_subset_iff.mpr v))))
  rw [Set.ncard_insert_of_notMem (by simp [m,ac,ad]),Set.ncard_eq_three.mpr
    ⟨b,c,d,bc,bd,r,rfl⟩,n] at bnd
  omega

private theorem finish : OMA.R_mse_23945_c2_R1_H2_R1.H2 := by
  intro V _ G H admissible C W tied _ left right deck k l s i j t u
  obtain ⟨_,_,_,h⟩ := paired (G:=G) left l s i t
  obtain ⟨_,_,_,g⟩ := paired (G:=H) right l s j u
  exact solvePair h g deck

end
end LastTriangle
end

theorem OMA.solution : OMA.R_mse_23945_c2_R1_H2_R1.H2 := by
  exact LastTriangle.finish

