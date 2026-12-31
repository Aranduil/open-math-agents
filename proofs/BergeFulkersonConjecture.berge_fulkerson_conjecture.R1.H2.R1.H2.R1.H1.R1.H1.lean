import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H1
open SimpleGraph BergeFulkersonConjecture

variable {V : Type} {G : SimpleGraph V} {S : Set V} {a b c : V}

structure Arm (G : SimpleGraph V) (S : Set V) (a : V) where
  p : V
  pin : p ∈ S
  out : a ∉ S
  R : SimpleGraph V
  sub : R ≤ G
  one : ∀ x ∈ S, ∃! y, R.Adj x y
  away : ∀ x y, x ∉ S → (R.Adj x y ↔ x = a ∧ y = p)

lemma Arm.exit (A : Arm G S a) : G.Adj a A.p :=
  A.sub ((A.away a A.p A.out).mpr ⟨rfl, rfl⟩)

lemma Arm.full (A : Arm G S a) : ∀ x ∈ insert a S, ∃! y, A.R.Adj x y := by
  rintro x (rfl | hx)
  · exact ⟨A.p,(A.away _ _ A.out).2 ⟨rfl,rfl⟩,fun y h => ((A.away _ _ A.out).1 h).2⟩
  · exact A.one x hx

structure Trio (G : SimpleGraph V) (S : Set V) (a b c : V) where
  A : Arm G S a
  B : Arm G S b
  C : Arm G S c
  ab : a = b → A.p ≠ B.p
  ac : a = c → A.p ≠ C.p
  bc : b = c → B.p ≠ C.p
  covers : ∀ x y, x ∈ S → G.Adj x y → A.R.Adj x y ∨ B.R.Adj x y ∨ C.R.Adj x y
  big : ∃ x ∈ S, ∃ y ∈ S, x ≠ y

def Trio.flip (T : Trio G S a b c) : Trio G S a c b :=
  ⟨T.A, T.C, T.B, T.ac, T.ab, fun h => (T.bc h.symm).symm,
    fun x y hx h => (T.covers x y hx h).imp_right Or.symm, T.big⟩

def Trio.rot (T : Trio G S a b c) : Trio G S b c a :=
  ⟨T.B, T.C, T.A, T.bc, fun h => (T.ab h.symm).symm, fun h => (T.ac h.symm).symm,
    fun x y hx h => by have := T.covers x y hx h; tauto, T.big⟩

lemma Trio.cut (T : Trio G S a b c) {x y : V} (hx : x ∉ S) (hy : y ∈ S)
    (h : G.Adj x y) :
    (x = a ∧ y = T.A.p) ∨ (x = b ∧ y = T.B.p) ∨ (x = c ∧ y = T.C.p) := by
  have := T.covers y x hy h.symm
  rwa [adj_comm,T.A.away x y hx,adj_comm,T.B.away x y hx,adj_comm,T.C.away x y hx] at this

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

lemma other (d : IsCubic G) {x y : V} (h : G.Adj x y) :
    ∃ z w, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ ∀ t, G.Adj x t ↔ t = y ∨ t = z ∨ t = w := by
  have hy := (G.mem_neighborFinset x y).2 h
  obtain ⟨z,w,zw,e⟩ := Finset.card_eq_two.mp
    (show ((G.neighborFinset x).erase y).card = 2 by simp [hy,d x])
  have n := Finset.notMem_erase y (G.neighborFinset x)
  simp only [e,Finset.mem_insert,Finset.mem_singleton,not_or] at n
  exact ⟨z,w,n.1,n.2,zw,fun t => by
    rw [← G.mem_neighborFinset,← Finset.insert_erase hy,e]; simp⟩

lemma lastNbr (d : IsCubic G) {x y z : V} (hy : G.Adj x y) (hz : G.Adj x z) (ne : y ≠ z) :
    ∃ w, G.Adj x w ∧ y ≠ w ∧ z ≠ w ∧ ∀ t, G.Adj x t → t = y ∨ t = z ∨ t = w := by
  obtain ⟨u,v,hu,hv,h,hn⟩ := other d hy
  rcases (hn z).mp hz with he | rfl | rfl
  · exact (ne he.symm).elim
  · exact ⟨v,(hn v).mpr (by tauto),hv,h,fun t => (hn t).mp⟩
  · exact ⟨u,(hn u).mpr (by tauto),hu,h.symm,fun t ht => by have := (hn t).mp ht; tauto⟩

def startArm {x y z : V} (xy : x ≠ y) (xz : x ≠ z) (yz : G.Adj y z)
    (xa : G.Adj x a) (ha : a ∉ S) (hs : ∀ t, t ∈ S ↔ t = x ∨ t = y ∨ t = z) :
    Arm G S a where
  p := x
  pin := (hs x).mpr (.inl rfl)
  out := ha
  R := edge x a ⊔ edge y z
  sub := sup_le ((edge_le_iff _).2 (.inr xa)) ((edge_le_iff _).2 (.inr yz))
  one u hu := by
    rw [hs] at hu ha
    have := yz.ne
    refine ⟨if u = x then a else if u = y then z else y,?_,fun w => ?_⟩ <;>
      simp only [sup_adj,edge_adj] <;> grind
  away u v hu := by
    rw [hs] at hu
    have := xa.ne
    simp only [sup_adj,edge_adj]
    grind

lemma start (d : IsCubic G) {x y z : V} (xy : G.Adj x y) (yz : G.Adj y z) (zx : G.Adj z x) :
    ∃ S a b c, Nonempty (Trio G S a b c) := by
  obtain ⟨a,xa,ya,za,nx⟩ := lastNbr d xy zx.symm yz.ne
  obtain ⟨b,yb,zb,xb,ny⟩ := lastNbr d yz xy.symm zx.ne
  obtain ⟨c,zc,xc,yc,nz⟩ := lastNbr d zx yz.symm xy.ne
  let S : Set V := {x,y,z}
  have ha : a ∉ S := by simp [S,xa.ne.symm,ya.symm,za.symm]
  have hb : b ∉ S := by simp [S,xb.symm,yb.ne.symm,zb.symm]
  have hc : c ∉ S := by simp [S,xc.symm,yc.symm,zc.ne.symm]
  let A := startArm xy.ne zx.ne.symm yz xa ha fun _ => .rfl
  let B := startArm yz.ne xy.ne.symm zx yb hb fun _ => or_rotate
  let C := startArm zx.ne yz.ne.symm xy zc hc fun _ => or_rotate.symm
  refine ⟨S,a,b,c,⟨⟨A,B,C,fun _ => xy.ne,fun _ => zx.ne.symm,fun _ => yz.ne,fun u v hu h => ?_,
    x,.inl rfl,y,.inr (.inl rfl),xy.ne⟩⟩⟩
  have := h.ne
  simp only [A,B,C,startArm,sup_adj,edge_adj]
  rcases hu with rfl | rfl | rfl
  · rcases nx v h with rfl | rfl | rfl <;> simp [*]
  · rcases ny v h with rfl | rfl | rfl <;> simp [*]
  · rcases nz v h with rfl | rfl | rfl <;> simp [*]

def growSet (S : Set V) (a b : V) : Set V := insert b (insert a S)

lemma extend {R : SimpleGraph V} {u v : V} (ne : u ≠ v) (hu : ∀ y, ¬R.Adj u y)
    (hv : ∀ y, ¬R.Adj v y) (one : ∀ x ∈ S, ∃! y, R.Adj x y) :
    ∀ x ∈ insert u (insert v S), ∃! y, (R ⊔ edge u v).Adj x y := by
  simp only [sup_adj,edge_adj]
  rintro x (rfl | rfl | hx)
  · exact ⟨v,by grind,fun y e => by have := hu y; grind⟩
  · exact ⟨u,by grind,fun y e => by have := hv y; grind⟩
  · obtain ⟨y,h,k⟩ := one x hx
    have := hu y
    have := hv y
    exact ⟨y,.inl h,fun w e => e.elim (k w) (by grind)⟩

-- When two exits meet at a, extend each of their matchings across b.
def reroute (A : Arm G S a) {u : V} (ab : a ≠ b) (hb : b ∉ S)
    (hu : u ∉ growSet S a b) (e : G.Adj b u) : Arm G (growSet S a b) u where
  p := b
  pin := .inl rfl
  out := hu
  R := A.R ⊔ edge u b
  sub := sup_le A.sub ((edge_le_iff _).2 (.inr e.symm))
  one x hx := extend e.ne.symm
    (fun _ h => hu (.inr (.inl ((A.away _ _ fun h => hu (.inr (.inr h))).1 h).1)))
    (fun _ h => ab ((A.away _ _ hb).1 h).1.symm) A.full x (.inr hx)
  away x y hx := by
    simp only [growSet,Set.mem_insert_iff,not_or] at hx
    have := e.ne
    rw [sup_adj,A.away _ _ hx.2.2,edge_adj]
    grind

-- The third matching keeps its exit and pairs a with b.
def keep (C : Arm G S c) (ha : a ∉ S) (hb : b ∉ S)
    (hc : c ∉ growSet S a b) (e : G.Adj a b) : Arm G (growSet S a b) c where
  p := C.p
  pin := .inr (.inr C.pin)
  out := hc
  R := C.R ⊔ edge b a
  sub := sup_le C.sub ((edge_le_iff _).2 (.inr e.symm))
  one := extend e.ne.symm (fun _ h => hc (.inl ((C.away _ _ hb).1 h).1.symm))
    (fun _ h => hc (.inr (.inl ((C.away _ _ ha).1 h).1.symm))) C.one
  away x y hx := by
    simp only [growSet,Set.mem_insert_iff,not_or] at hx
    rw [sup_adj,C.away _ _ hx.2.2,edge_adj]
    grind

lemma grow (d : IsCubic G) (br : G.IsBridgeless) (T : Trio G S a a c) (ne : a ≠ c) :
    ∃ D : Set V, S ⊂ D ∧ ∃ i j k, Nonempty (Trio G D i j k) := by
  have ha := T.A.out
  obtain ⟨b,ab,n₁,n₂,na⟩ := lastNbr d T.A.exit T.B.exit (T.ab rfl)
  have hb : b ∉ S := fun h => by
    have := T.cut ha h ab
    grind
  obtain ⟨u,v,au,av,uv,nb⟩ := other d ab.symm
  have bu : G.Adj b u := (nb u).2 (.inr (.inl rfl))
  have bv : G.Adj b v := (nb v).2 (.inr (.inr rfl))
  have outside : ∀ x, G.Adj b x → x ≠ T.C.p → x ∉ S := fun x e h hx => by
    have := T.cut hb hx e
    have := ab.ne
    grind
  have bc : b ≠ c := fun h => by
    have bp : G.Adj b T.C.p := h ▸ T.C.exit
    have ap : a ≠ T.C.p := fun he => ha (he ▸ T.C.pin)
    obtain ⟨w,bw,aw,pw,nw⟩ := lastNbr d ab.symm bp ap
    have wo := outside w bw pw.symm
    have r : (G.deleteEdges {s(b,w)}).Reachable b w :=
      by_contra fun h => br _ bw (isBridge_iff.2 h)
    obtain ⟨⟨⟨x,y⟩,h'⟩,-,hx,hy⟩ := r.some.exists_boundary_dart (growSet S a b) (.inl rfl)
      (by rintro (h|h|h); exacts [bw.ne h.symm,aw h.symm,wo h])
    obtain ⟨e,h₂⟩ := deleteEdges_adj.1 h'
    simp only [growSet,Set.mem_insert_iff,not_or] at hy
    refine h₂ (show s(x,y) = s(b,w) from ?_)
    have := T.A.pin
    have := T.B.pin
    have := T.C.pin
    rcases hx with hx | hx | hx
    · have := nw y (hx ▸ e)
      grind
    · have := na y (hx ▸ e)
      grind
    · have := T.cut hy.2.2 hx e.symm
      grind
  have out : ∀ x, G.Adj b x → x ≠ a → x ∉ growSet S a b := by
    rintro x e h (rfl | rfl | hx)
    · exact e.ne rfl
    · exact h rfl
    · have := T.cut hb hx e
      have := ab.ne
      grind
  have co : c ∉ growSet S a b := by
    rintro (h|h|h)
    exacts [bc h.symm,ne h.symm,T.C.out h]
  let A := reroute T.A ab.ne hb (out u bu au.symm) bu
  let B := reroute T.B ab.ne hb (out v bv av.symm) bv
  let C := keep T.C ha hb co ab
  have bp : b ≠ T.C.p := fun he => hb (he ▸ T.C.pin)
  refine ⟨growSet S a b,⟨fun _ h => .inr (.inr h),fun h => ha (h (.inr (.inl rfl)))⟩,
    u,v,c,⟨⟨A,B,C,fun h => (uv h).elim,fun _ => bp,fun _ => bp,fun x y hx e => ?_,
      a,.inr (.inl rfl),b,.inl rfl,ab.ne⟩⟩⟩
  simp only [A,B,C,reroute,keep,sup_adj]
  rcases hx with rfl | rfl | hx
  · rcases (nb y).1 e with rfl | rfl | rfl <;> simp [edge_adj,e.ne]
  · have h₁ := (T.A.away _ _ ha).2 ⟨rfl,rfl⟩
    have h₂ := (T.B.away _ _ ha).2 ⟨rfl,rfl⟩
    rcases na y e with rfl | rfl | rfl <;> simp [h₁,h₂,edge_adj,e.ne]
  · rcases T.covers x y hx e with h | h | h <;> simp [h]

lemma complete (d : IsCubic G) (conn : G.Connected) (T : Trio G S a a a) :
    ∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet := by
  have all : ∀ x, x ∈ insert a S := by
    intro x
    by_contra hx
    obtain ⟨⟨⟨u,v⟩,h⟩,-,hu,hv⟩ :=
      (conn.preconnected a x).some.exists_boundary_dart (insert a S) (.inl rfl) hx
    apply hv
    rcases hu with rfl | hu
    · obtain ⟨w,-,-,-,nw⟩ := lastNbr d T.A.exit T.B.exit (T.ab rfl)
      have := nw _ T.C.exit
      have := nw v h
      have := T.ac rfl
      have := T.bc rfl
      have := T.A.pin
      have := T.B.pin
      have := T.C.pin
      right
      grind
    · by_cases hv : v ∈ S
      · exact .inr hv
      · have := T.cut hv hu h.symm
        exact .inl (by tauto)
  let N := ![T.A,T.B,T.C,T.A,T.B]
  refine ⟨fun i => toSubgraph _ (N i).sub,
    fun i => Subgraph.isPerfectMatching_iff.2 fun x => (N i).full x (all x),
    Sym2.ind fun x y (h : G.Adj x y) => ?_⟩
  have key : ∀ x y, x ∈ S → G.Adj x y → ∃ i, (N i).R.Adj x y := fun x y hx h => by
    rcases T.covers x y hx h with e | e | e
    exacts [⟨0,e⟩,⟨1,e⟩,⟨2,e⟩]
  rcases all x with rfl | hx
  · rw [Sym2.eq_swap]
    exact key y _ ((all y).resolve_left h.ne') h.symm
  · exact key x y hx h

end OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H1

open OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro V _ _ G _ conn d br ⟨x,y,z,xy,yz,zx⟩
  obtain ⟨S,⟨a,b,c,⟨T⟩⟩,m⟩ := (Set.toFinite {S | ∃ a b c, Nonempty (Trio G S a b c)}).exists_maximal
    (start d xy yz zx)
  have same : ∀ u v, Trio G S u u v → u = v := fun u v R => by
    by_contra ne
    obtain ⟨D,lt,t⟩ := grow d br R ne
    exact lt.2 (m t lt.1)
  by_cases ab : a = b
  · subst b
    obtain rfl := same _ _ T
    exact .inl (complete d conn T)
  by_cases ac : a = c
  · subst c
    exact (ab (same _ _ T.flip)).elim
  by_cases bc : b = c
  · subst c
    exact (ab (same _ _ T.rot).symm).elim
  let A : ∀ i, Arm G S (![a,b,c] i) := Fin.cons T.A (Fin.cons T.B (Fin.cons T.C finZeroElim))
  refine .inr ⟨S,fun i => (A i).p,![a,b,c],fun i => (A i).R.Adj,T.big,fun i j => ?_,
    fun i => (A i).pin,fun i => (A i).out,fun i _ _ h => (A i).sub h,fun _ _ _ h => h.symm,
    fun i => (A i).one,fun i => (A i).away,fun x y hx e => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [ab,ac,bc,eq_comm]
  · rcases T.covers x y hx e with r | r | r
    exacts [⟨0,r⟩,⟨1,r⟩,⟨2,r⟩]
