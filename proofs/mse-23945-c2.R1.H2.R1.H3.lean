import OMAReductions.R_mse_23945_c2_R1_H2_R1
-- Credit: @Qwert-ly
import Mathlib
open OMA.SP OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1

namespace Rebuild
open Set
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {a b c d x y z : V} {k : ℕ}
  {e σ : V ≃ V}

private def premise {P Q : Prop} (_ : P → Q) := P
private def lhsEq {α : Type} {a b : α} (_ : a = b) := a
private def C (G : SimpleGraph V) := {x | ∀ S : Set V, ((G.induce S).Connected ∧
    ∀ v, (G.induce (S \ {v})).Connected) ∧ Fintype.card V + 1 < 2*S.ncard → x ∈ S}
private def I (G : SimpleGraph V) (a b : V) :=
  lhsEq (inside_flip (G := G) (a := a) (b := b))
private def B (G : SimpleGraph V) (a b : V) := ({a,b} : Set V) ∪ I G a b
private def L (G : SimpleGraph V) (a b : V) :=
  premise (Link.symm (G := G) (a := a) (b := b))
private def N (G : SimpleGraph V) := premise (Net.summit (G := G))
private noncomputable def Marked (G : SimpleGraph V) (a b : V) := lhsEq (raw_flip G b a)


private lemma flipI (G : SimpleGraph V) (a b : V) : I G a b = I G b a := inside_flip
private lemma flipB (G : SimpleGraph V) (a b : V) : B G a b = B G b a := band_flip
private lemma out {v : V} (h : v ∈ I G a b) : v ∉ C G := h.1
private lemma nb {v : V} (h : v ∈ I G a b) : G.neighborSet v ⊆ B G a b :=
  inside_neighbor h
private lemma uniq {v : V} (h : v ∈ I G a b) (g : v ∈ I G c d) :
    a = c ∧ b = d ∨ a = d ∧ b = c := inside_unique h g
private lemma first (G : SimpleGraph V) (a b : V) : a ∈ B G a b := Or.inl (Or.inl rfl)
private lemma second (G : SimpleGraph V) (a b : V) : b ∈ B G a b := Or.inl (Or.inr rfl)
private lemma bs (G : SimpleGraph V) (h : a ≠ b) :
    (B G a b).ncard = 2 + (I G a b).ncard := band_size h

private structure Tri (G : SimpleGraph V) (a b c : V) : Prop where
  free : ¬ HasK4Minor G
  conn : ∀ v, (G.induce {x | x ≠ v}).Connected
  cg : G.Connected
  net : N G
  low : ∀ v, 2 ≤ (G.neighborSet v).ncard
  ab : a ≠ b
  bc : b ≠ c
  ca : c ≠ a
  core : C G = {a,b,c}

private lemma Tri.rot (t : Tri G a b c) : Tri G b c a :=
  ⟨t.free,t.conn,t.cg,t.net,t.low,t.bc,t.ca,t.ab,by rw [t.core]; ext; simp; tauto⟩
private lemma Tri.rev (t : Tri G a b c) : Tri G b a c :=
  ⟨t.free,t.conn,t.cg,t.net,t.low,t.ab.symm,t.ca.symm,t.bc.symm,by rw [t.core]; ext; simp; tauto⟩
private lemma Tri.mem (t : Tri G a b c) : a ∈ C G := by rw [t.core]; exact Or.inl rfl
private lemma Tri.many (t : Tri G a b c) : (C G).ncard = 3 :=
  ncard_eq_three.mpr ⟨_,_,_,t.ab,t.ca.symm,t.bc,t.core⟩
private lemma Tri.avoid (t : Tri G a b c) : c ∉ B G a b := by
  rintro ((u|u)|u)
  · exact t.ca u
  · exact t.bc.symm u
  exact out u t.rot.rot.mem

private lemma Tri.link (t : Tri G a b c) : L G a b := by
  obtain ⟨p,q,h,j⟩ := two_links t.free t.conn t.many.ge t.mem
  have h₁ : L G a p := j.symm.subset (Or.inl rfl)
  have h₂ : L G a q := j.symm.subset (Or.inr rfl)
  have u : p ∈ C G := h₁.2.1
  have v : q ∈ C G := h₂.2.1
  rw [t.core] at u v
  have m : a ≠ p := h₁.2.2.1
  have n : a ≠ q := h₂.2.2.1
  rcases u with rfl|rfl|u
  · exact (m rfl).elim
  · exact h₁
  rcases v with rfl|rfl|v
  · exact (n rfl).elim
  · exact h₂
  exact (h ((show p = c from u).trans (show q = c from v).symm)).elim

private lemma Tri.casesPair (t : Tri G a b c) (l : L G x y) :
    (x = a ∧ y = b ∨ x = b ∧ y = a) ∨ (x = b ∧ y = c ∨ x = c ∧ y = b) ∨
      (x = c ∧ y = a ∨ x = a ∧ y = c) := by
  have i : x ∈ C G := l.1
  have j : y ∈ C G := l.2.1
  have n : x ≠ y := l.2.2.1
  rw [t.core] at i j
  simp only [mem_insert_iff,mem_singleton_iff] at i j
  grind

private lemma Tri.cover (t : Tri G a b c) :
    (C G)ᶜ = I G a b ∪ I G b c ∪ I G c a := by
  ext v
  constructor
  · intro hv
    obtain ⟨x,y,l,h⟩ := in_some_inside t.free t.conn hv
    change v ∈ I G x y at h
    rcases t.casesPair l with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact Or.inl (Or.inl h)
    · rw [flipI] at h; exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · rw [flipI] at h; exact Or.inl (Or.inr h)
    · exact Or.inr h
    · rw [flipI] at h; exact Or.inr h
  rintro ((h|h)|h) <;> exact out h

private lemma Tri.disj (t : Tri G a b c) : Disjoint (I G a b) (I G b c) :=
  disjoint_left.mpr fun _ i j => (uniq i j).elim (fun u => t.ab u.1) (fun u => t.ca u.1.symm)

private lemma Tri.sum (t : Tri G a b c) :
    3 + ((I G a b).ncard + (I G b c).ncard + (I G c a).ncard) = Fintype.card V := by
  have h := ncard_add_ncard_compl (C G)
  rw [t.many,t.cover,ncard_union_eq (disjoint_union_left.mpr ⟨t.rot.rot.disj.symm,t.rot.disj⟩),
    ncard_union_eq t.disj,Nat.card_eq_fintype_card] at h
  exact h


private lemma Tri.mark (t : Tri G a b c) (u : Tri H x y z)
    (hd : SameDeck G H) (σ : V ≃ V) (ha : σ a = x) (hb : σ b = y) (hc : σ c = z)
    (p : Marked G a b = Marked H x y) (q : Marked G b c = Marked H y z)
    (r : Marked G c a = Marked H z x) : Nonempty (G ≃g H) := by
  subst x y z
  obtain ⟨_,_,⟨s⟩⟩ := get_circuit t.free t.conn t.cg t.many.ge
  have sz : 3 ≤ Fintype.card V := by have := t.sum; omega
  refine Circuit.assemble (b := σ) s t.net ?_ hd sz
  constructor
  · change MapsTo σ (C G) (C H)
    rw [t.core,u.core]
    rintro w (rfl|rfl|rfl) <;> simp
  · exact σ.injective.injOn
  intro i j l
  have rev (v w : V) (m : Marked G v w = Marked H (σ v) (σ w)) :
      Marked G w v = Marked H (σ w) (σ v) := by
    exact (raw_flip G v w).trans ((congrArg _ m).trans (raw_flip H (σ v) (σ w)).symm)
  rcases t.casesPair l with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨u.link,p⟩
  · exact ⟨u.rev.link,rev _ _ p⟩
  · exact ⟨u.rot.link,q⟩
  · exact ⟨u.rot.rev.link,rev _ _ q⟩
  · exact ⟨u.rot.rot.link,r⟩
  exact ⟨u.rot.rot.rev.link,rev _ _ r⟩

private def Agree (G H : SimpleGraph V) (e : V ≃ V) (S : Set V) :=
  ∀ i ∈ S, ∀ j ∈ S, H.Adj (e i) (e j) ↔ G.Adj i j

private def View (G : SimpleGraph V) (a b : V) (H : SimpleGraph V) (x y : V) :=
  ∃ e : V ≃ V, e '' I G a b = I H x y ∧ Agree G H e (I G a b) ∧
    ∀ v ∈ I G a b, H.Adj x (e v) ↔ G.Adj a v

private def Full (G : SimpleGraph V) (a b : V) (H : SimpleGraph V) (x y : V) :=
  ∃ e : V ≃ V, e a = x ∧ e b = y ∧ e '' I G a b = I H x y ∧ Agree G H e (B G a b)

private lemma Full.mark (h : Full G a b H x y) : Marked G a b = Marked H x y := by
  obtain ⟨f,i,j,s,m⟩ := h
  exact Tile.Matches.mark (e := f) (A := lhsEq (tile_flip G b a).symm)
    (B := lhsEq (tile_flip H y x).symm) ⟨i,j,s,m⟩

private lemma Full.rev (h : Full G a b H x y) : Full G b a H y x := by
  obtain ⟨f,i,j,s,m⟩ := h
  exact ⟨f,j,i,by rw [flipI,flipI H]; exact s,by rw [flipB]; exact m⟩

private lemma Full.view (h : Full G a b H x y) : View G a b H x y := by
  obtain ⟨f,rfl,_,s,m⟩ := h
  exact ⟨f,s,fun i hi j hj => m i (Or.inr hi) j (Or.inr hj),
    fun i hi => m a (first _ _ _) i (Or.inr hi)⟩

private lemma Full.edge (h : Full G a b H x y) : H.Adj x y ↔ G.Adj a b := by
  obtain ⟨f,rfl,rfl,_,m⟩ := h
  exact m _ (first _ _ _) _ (second _ _ _)

private lemma View.symm (h : View G a b H x y) : View H x y G a b := by
  obtain ⟨f,s,m,n⟩ := h
  refine ⟨f.symm,by rw [← s]; simp,?_,?_⟩
  · rw [← s]
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    simpa using (m i hi j hj).symm
  rw [← s]
  rintro _ ⟨i,hi,rfl⟩
  simpa using (n i hi).symm

private lemma View.trans {J : SimpleGraph V} (h : View G a b H x y) (u : View H x y J c d) :
    View G a b J c d := by
  obtain ⟨f,s,m,n⟩ := h
  obtain ⟨g,r,l,o⟩ := u
  have i : MapsTo f (I G a b) (I H x y) := mapsTo_iff_image_subset.mpr s.subset
  exact ⟨f.trans g,by rw [← r,← s,image_image]; rfl,
    fun v hv w hw => (l _ (i hv) _ (i hw)).trans (m _ hv _ hw),
    fun v hv => (o _ (i hv)).trans (n _ hv)⟩

private lemma View.size (h : View G a b H x y) : (I G a b).ncard = (I H x y).ncard := by
  obtain ⟨f,s,_⟩ := h
  rw [← s,ncard_image_of_injective _ f.injective]


private def AllAt (G : SimpleGraph V) (a b : V) := ∀ v ∈ I G a b, G.Adj a v

private lemma View.allAt (h : View G a b H x y) (i : AllAt G a b) : AllAt H x y := by
  obtain ⟨f,s,_,l⟩ := h
  intro v hv
  obtain ⟨w,hw,rfl⟩ := s.symm.subset hv
  exact (l w hw).mpr (i w hw)

private lemma Tri.eitherEnd (t : Tri G a b c) (m : (I G a b).ncard ≤ 2)
    {v : V} (hv : v ∈ I G a b) : G.Adj a v ∨ G.Adj b v := by
  by_contra! n
  have sub : G.neighborSet v ⊆ I G a b := by
    intro w hw
    rcases nb hv hw with (rfl|rfl)|i
    · exact (n.1 ((show G.Adj v _ from hw).symm)).elim
    · exact (n.2 ((show G.Adj v _ from hw).symm)).elim
    exact i
  have j := eq_of_subset_of_ncard_le sub (m.trans (t.low v))
  exact G.loopless.irrefl v (j.symm.subset hv)

private lemma Tri.complement (t : Tri G a b c) (m : (I G a b).ncard ≤ 2)
    (p : ¬ AllAt G a b) (q : ¬ AllAt G b a) {v : V} (hv : v ∈ I G a b) :
    G.Adj b v ↔ ¬ G.Adj a v := by
  refine ⟨?_,fun n => (t.eitherEnd m hv).resolve_left n⟩
  intro i j
  unfold AllAt at p q
  rw [flipI] at q
  push Not at p q
  obtain ⟨w,hw,f⟩ := p
  obtain ⟨u,hu,g⟩ := q
  have vw : v ≠ w := fun e => f (e ▸ j)
  have vu : v ≠ u := fun e => g (e ▸ i)
  have wu : w ≠ u := fun e => g (e ▸ (t.eitherEnd m hw).resolve_left f)
  have l : ({v,w,u} : Set V) ⊆ I G a b :=
    insert_subset hv (insert_subset hw (singleton_subset_iff.mpr hu))
  have s := ncard_le_ncard l
  rw [ncard_eq_three.mpr ⟨_,_,_,vw,vu,wu,rfl⟩] at s
  omega

private lemma makeFull (t : Tri G a b c) (u : Tri H x y z) (edge : H.Adj x y ↔ G.Adj a b)
    (s : e '' I G a b = I H x y) (m : Agree G H e (I G a b))
    (p : ∀ v ∈ I G a b, H.Adj x (e v) ↔ G.Adj a v)
    (q : ∀ v ∈ I G a b, H.Adj y (e v) ↔ G.Adj b v) : Full G a b H x y := by
  obtain ⟨f,fa,fe⟩ := extend_point e a x (S := I G a b)
    (fun h => out h t.mem) (by rw [s]; exact fun h => out h u.mem)
  obtain ⟨g,gb,gf⟩ := extend_point f b y (S := insert a (I G a b))
    (fun h => h.elim t.ab.symm (fun i => out i t.rot.mem))
    (by rw [image_insert_eq,fa,image_congr fe,s]
        exact fun h => h.elim u.ab.symm (fun i => out i u.rot.mem))
  have ga := (gf (mem_insert a _)).trans fa
  have ge : EqOn g e (I G a b) := fun _ h => (gf (Or.inr h)).trans (fe h)
  refine ⟨g,ga,gb,(image_congr ge).trans s,?_⟩
  have l : ∀ i ∈ ({a,b} : Set V), ∀ j ∈ B G a b, H.Adj (g i) (g j) ↔ G.Adj i j := by
    rintro i (rfl|rfl) j ((rfl|rfl)|h)
    · simp
    · rw [ga,gb]; exact edge
    · rw [ga,ge h]; exact p _ h
    · rw [gb,ga,H.adj_comm,G.adj_comm]; exact edge
    · simp
    rw [gb,ge h]; exact q _ h
  rintro i (hi|hi) j hj
  · exact l _ hi _ hj
  rcases hj with hj|hj
  · rw [H.adj_comm,G.adj_comm]; exact l _ hj _ (Or.inr hi)
  rw [ge hi,ge hj]
  exact m _ hi _ hj

private lemma small (t : Tri G a b c) (u : Tri H x y z) (m : (I G a b).ncard ≤ 2)
    (edge : H.Adj x y ↔ G.Adj a b) (l : View G a b H x y) (r : View G b a H y x) :
    Full G a b H x y := by
  have n := l.size.symm.trans_le m
  by_cases ha : AllAt G a b
  · have hx := l.allAt ha
    obtain ⟨f,s,j,q⟩ := r
    rw [flipI G b,flipI H y] at s
    rw [flipI G b] at j q
    exact makeFull t u edge s j (fun v hv => iff_of_true
      (hx _ (s.subset (mem_image_of_mem _ hv))) (ha _ hv)) q
  have nx : ¬ AllAt H x y := fun h => ha (l.symm.allAt h)
  have bp := r.allAt
  have bq := r.symm.allAt
  obtain ⟨f,s,j,p⟩ := l
  apply makeFull t u edge s j p
  intro v hv
  have i := s.subset (mem_image_of_mem f hv)
  by_cases hb : AllAt G b a
  · exact iff_of_true (bp hb _ (by rw [flipI]; exact i)) (hb _ (by rw [flipI]; exact hv))
  rw [t.complement m ha hb hv,u.complement n nx (fun h => hb (bq h)) i,p v hv]


private def Top (G : SimpleGraph V) (k : ℕ) :=
  ∀ x ∈ C G, ∀ y ∈ C G, x ≠ y → (I G x y).ncard ≤ k

private lemma Tri.lodge (t : Tri G a b c) (u : Tri H x y z)
    (top : Top H k) (hk : 0 < k) (w : (I G a b).ncard = k)
    (ec : e c = z) (m : Agree G H e {v | v ≠ c}) :
    e '' B G a b = B H x y := by
  have h := (Link.block t.link t.free t.conn t.many.ge).1
  have g := Solid.image (H := H) (e := e) h
    (fun i hi j hj => m i (fun f => t.avoid (f ▸ hi)) j (fun f => t.avoid (f ▸ hj)))
  have sz : (e '' B G a b).ncard = 2+k := by rw [ncard_image_of_injective _ e.injective,bs G t.ab,w]
  have no : z ∉ e '' B G a b := by rw [← ec]; simpa using t.avoid
  obtain ⟨i,j,l,s⟩ := Solid.lodged g u.net u.rot.rot.mem no (show 3 ≤ (e '' B G a b).ncard by omega)
  change e '' B G a b ⊆ B H i j at s
  have bnd := top i l.1 j l.2.1 l.2.2.1
  have eq := eq_of_subset_of_ncard_le s (by rw [bs H l.2.2.1]; omega)
  rw [eq] at no ⊢
  rcases u.casesPair l with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · rfl
  · exact flipB _ _ _
  · exact (no (second _ _ _)).elim
  · exact (no (first _ _ _)).elim
  · exact (no (first _ _ _)).elim
  exact (no (second _ _ _)).elim

private lemma Tri.exit (t : Tri G a b c) (w : 0 < (I G a c).ncard) :
    ∃ v ∈ I G a c, G.Adj a v := by
  obtain ⟨i,hi⟩ := (ncard_pos (toFinite _)).mp w
  have h : (G.induce (B G a c \ {c})).Connected :=
    (Link.block t.rot.rot.rev.link t.free t.conn t.many.ge).1.2 c
  have f : i ≠ a := fun j => out hi (j.symm ▸ t.mem)
  obtain ⟨_,rfl,v,hv,n,p⟩ := part_cross h ⟨first _ _ _,t.ca.symm⟩
    ⟨Or.inr hi,fun j => out hi ((show i = c from j).symm ▸ t.rot.rot.mem)⟩
    (mem_singleton a) f
  exact ⟨_,hv.1.resolve_left (fun j => j.elim n hv.2),p⟩

private lemma Tri.pin (t : Tri G a b c) (w : 0 < (I G a c).ncard)
    (m : Agree G H e {v | v ≠ c}) (s : e '' B G a b = B H x y) : e a ∈ ({x,y} : Set V) := by
  obtain ⟨v,i,h⟩ := t.exit w
  have n : v ∉ B G a b := by
    rintro ((rfl|rfl)|j)
    · exact out i t.mem
    · exact out i t.rot.mem
    exact (uniq i j).elim (fun r => t.bc r.2.symm) (fun r => t.ab r.1)
  have l := s.subset (mem_image_of_mem e (first G a b))
  rcases l with l|l
  · exact l
  have k := (m a t.ca.symm v (fun j => out i ((show v = c from j).symm ▸ t.rot.rot.mem))).mpr h
  have f := nb l k
  rw [← s] at f
  exact (n (by simpa using f)).elim

private lemma Tri.side (t : Tri G a b c) (u : Tri H (e a) (e b) (e c))
    (m : Agree G H e {v | v ≠ c}) (s : e '' B G a b = B H (e a) (e b)) :
    e '' I G a c ⊆ I H (e a) (e c) := by
  have f : B G a c \ {c} ⊆ {v | v ≠ c} := fun _ h => h.2
  have h : (G.induce (B G a c \ {c})).Connected :=
    (Link.block t.rot.rot.rev.link t.free t.conn t.many.ge).1.2 c
  have conn : (H.induce (e '' (B G a c \ {c}))).Connected :=
    (OnSet.iso (G := G) (H := H) (e := e) (S := B G a c \ {c})
      (fun i hi j hj => m i (f hi) j (f hj))).some.connected_iff.mp h
  rintro _ ⟨v,hv,rfl⟩
  have vn : v ∉ B G a b := by
    rintro ((rfl|rfl)|j)
    · exact out hv t.mem
    · exact out hv t.rot.mem
    exact (uniq hv j).elim (fun r => t.bc r.2.symm) (fun r => t.ab r.1)
  have en : e v ∉ B H (e a) (e b) := by rw [← s]; simpa using vn
  have vc : v ≠ c := fun j => out hv (j.symm ▸ t.rot.rot.mem)
  have o : e v ∈ (C H)ᶜ := by
    rw [u.core]
    exact fun i => i.elim (fun j => en (Or.inl (Or.inl j))) (fun j =>
      j.elim (fun k => en (Or.inl (Or.inr k))) (e.injective.ne vc))
  rw [u.cover] at o
  rw [flipI H (e a)]
  rcases o with (i|i)|i
  · exact (en (Or.inr i)).elim
  · have na : e a ∉ B H (e b) (e c) := u.rot.avoid
    have ev : e v ∈ e '' (B G a c \ {c}) := ⟨_,⟨Or.inr hv,vc⟩,rfl⟩
    have ea : e a ∈ e '' (B G a c \ {c}) := ⟨_,⟨first _ _ _,t.ca.symm⟩,rfl⟩
    obtain ⟨w,hw,_,⟨j,hj,rfl⟩,n,p⟩ := part_cross conn ev ea i (fun i => na (Or.inr i))
    have b : e j ∈ ({e b,e c} : Set V) := (nb hw p).resolve_right n
    rcases b with b|b
    · exact (t.rot.rot.rev.avoid (e.injective b ▸ hj.1)).elim
    exact (hj.2 (e.injective b)).elim
  exact i


private structure Read (G : SimpleGraph V) (a b c : V) (H : SimpleGraph V) (x y z : V) : Prop where
  full : Full G a b H x y
  left : View G a c H x z
  right : View G b c H y z

private lemma Tri.read (t : Tri G a b c) (u : Tri H x y z)
    (m : Agree G H e {v | v ≠ c}) (s : e '' B G a b = B H x y)
    (ea : e a = x) (eb : e b = y) (ec : e c = z) : Read G a b c H x y z := by
  subst x y z
  have q : e '' B G b a = B H (e b) (e a) := by rw [flipB,flipB H]; exact s
  have i := t.side u m s
  have j := t.rev.side u.rev m q
  have l : e '' I G a b = I H (e a) (e b) := inside_of_band s rfl rfl
  have h := t.sum
  have g := u.sum
  rw [← l,ncard_image_of_injective _ e.injective,flipI H (e c)] at g
  rw [flipI G c] at h
  have li := ncard_le_ncard i
  have lj := ncard_le_ncard j
  rw [ncard_image_of_injective _ e.injective] at li lj
  have n {p q v : V} (hv : v ∈ I G p q) : v ≠ c := fun k => out hv (k.symm ▸ t.rot.rot.mem)
  exact ⟨⟨e,rfl,rfl,l,fun _ hi _ hj => m _ (fun f => t.avoid (f ▸ hi)) _
    (fun f => t.avoid (f ▸ hj))⟩,
    ⟨e,eq_of_subset_of_ncard_le i (by rw [ncard_image_of_injective _ e.injective]; omega),
      fun _ hi _ hj => m _ (n hi) _ (n hj),fun _ hi => m _ t.ca.symm _ (n hi)⟩,
    ⟨e,eq_of_subset_of_ncard_le j (by rw [ncard_image_of_injective _ e.injective]; omega),
      fun _ hi _ hj => m _ (n hi) _ (n hj),fun _ hi => m _ t.bc _ (n hi)⟩⟩

private def Cards (G H : SimpleGraph V) (σ : V ≃ V) :=
  ∀ v, Nonempty ((G.induce {w | w ≠ v}) ≃g (H.induce {w | w ≠ σ v}))

private structure Straight (G : SimpleGraph V) (a b c : V) (H : SimpleGraph V) (x y z : V) : Prop
    extends Read G a b c H x y z where
  leftEdge : H.Adj x z ↔ G.Adj a c
  rightEdge : H.Adj y z ↔ G.Adj b c

private lemma observe (t : Tri G a b c) (u : Tri H (σ a) (σ b) (σ c))
    (hd : Cards G H σ) (top : Top H k) (hk : 0 < k) (w : (I G a b).ncard = k)
    (p : 0 < (I G a c).ncard) (q : 0 < (I G b c).ncard) :
    Straight G a b c H (σ a) (σ b) (σ c) ∨ Read G a b c H (σ b) (σ a) (σ c) := by
  obtain ⟨f,hf,m⟩ := extendCard (hd c)
  have s := t.lodge u top hk w hf m
  have r : f '' B G b a = B H (σ a) (σ b) := by rw [flipB]; exact s
  rcases pair_mem (f.injective.ne t.ab) (t.pin p m s) (t.rev.pin q m r) with ⟨ha,hb⟩|⟨ha,hb⟩
  · have sz : 3 ≤ Fintype.card V := by have := t.sum; omega
    have edge (v : V) (n : c ≠ v) (i : f v = σ v) : H.Adj (σ v) (σ c) ↔ G.Adj v c := by
      have g := degree_marks n m (by rw [i]; exact deg_eq sz σ hd v)
      rw [hf,i] at g
      rw [H.adj_comm,G.adj_comm]
      exact g
    exact Or.inl ⟨t.read u m s ha hb hf,edge a t.ca ha,edge b t.bc.symm hb⟩
  exact Or.inr (t.read u.rev m (s.trans (flipB _ _ _)) ha hb hf)


private def Choice (G : SimpleGraph V) (a b c : V) (H : SimpleGraph V) (x y z : V) :=
  Straight G a b c H x y z ∨ Read G a b c H y x z

private lemma Choice.weight (h : Choice G a b c H x y z) :
    (I G a b).ncard = (I H x y).ncard := by
  rcases h with h|h
  · exact h.full.view.size
  rw [flipI H]
  exact h.full.view.size

private lemma Choice.right (h : Choice G a b c H x y z) (t : Tri G a b c) (u : Tri H x y z)
    (m : (I G a b).ncard ≤ 2) (v : View G a b H x y) : Full G a b H x y := by
  rcases h with h|h
  · exact h.full
  have j := h.full.rev.view.trans (v.symm.trans h.full.view)
  exact small t u m ((H.adj_comm _ _).trans h.full.edge) v j

private lemma Choice.left (h : Choice G a b c H x y z) (t : Tri G a b c) (u : Tri H x y z)
    (m : (I G a b).ncard ≤ 2) (v : View G b a H y x) : Full G a b H x y := by
  rcases h with h|h
  · exact h.full
  have j := h.full.view.trans (v.symm.trans h.full.rev.view)
  exact small t u m ((H.adj_comm _ _).trans h.full.edge) j v

private lemma fixed (t : Tri G a b c) (u : Tri H (σ a) (σ b) (σ c)) (hd : Cards G H σ)
    (i : Straight G a b c H (σ a) (σ b) (σ c))
    (j : Choice G b c a H (σ b) (σ c) (σ a))
    (l : Choice G c a b H (σ c) (σ a) (σ b))
    (m : (I G b c).ncard ≤ 2) (n : (I G c a).ncard ≤ 2) : Nonempty (G ≃g H) :=
  t.mark u ⟨σ,hd⟩ σ rfl rfl rfl i.full.mark (j.right t.rot u.rot m i.right).mark
    (l.left t.rot.rot u.rot.rot n i.left).mark

private lemma reflect (t : Tri G a b c) (u : Tri H (σ a) (σ b) (σ c)) (hd : Cards G H σ)
    (i : Read G a b c H (σ b) (σ a) (σ c))
    (j : Read G b c a H (σ c) (σ b) (σ a))
    (l : Read G c a b H (σ a) (σ c) (σ b))
    (m : (I G b c).ncard ≤ 2) (n : (I G c a).ncard ≤ 2)
    (eq : G.Adj b c ↔ G.Adj c a) : Nonempty (G ≃g H) := by
  classical
  have w := l.left.trans (i.full.rev.view.symm.trans j.left)
  have p := small t.rot u.rev.rot m (l.full.edge.trans eq.symm) i.right w
  have q := small t.rot.rot u.rev.rot.rot n (j.full.edge.trans eq)
    (j.right.trans (i.full.view.symm.trans l.right)) i.left
  exact t.mark u.rev ⟨σ,hd⟩ ((Equiv.swap a b).trans σ)
    (by simp) (by simp) (by simp [Equiv.swap_apply_of_ne_of_ne t.ca t.bc.symm])
    i.full.mark p.mark q.mark

private lemma aligned (t : Tri G a b c) (u : Tri H (σ a) (σ b) (σ c)) (hd : Cards G H σ)
    (i : Choice G a b c H (σ a) (σ b) (σ c))
    (j : Choice G b c a H (σ b) (σ c) (σ a))
    (l : Choice G c a b H (σ c) (σ a) (σ b))
    (r : (I G a b).ncard ≤ 2) (m : (I G b c).ncard ≤ 2) (n : (I G c a).ncard ≤ 2) :
    Nonempty (G ≃g H) := by
  rcases i with i|i
  · exact fixed t u hd i j l m n
  rcases j with j|j
  · exact fixed t.rot u.rot hd j l (Or.inr i) n r
  rcases l with l|l
  · exact fixed t.rot.rot u.rot.rot hd l (Or.inr i) (Or.inr j) r m
  by_cases v : G.Adj b c ↔ G.Adj c a
  · exact reflect t u hd i j l m n v
  by_cases w : G.Adj c a ↔ G.Adj a b
  · exact reflect t.rot u.rot hd j l i n r w
  exact reflect t.rot.rot u.rot.rot hd l i j r m (by tauto)

private lemma solveTri (t : Tri G a b c) (u : Tri H (σ a) (σ b) (σ c)) (hd : Cards G H σ)
    (p : 0 < k) (size : Fintype.card V = 2*k+4 ∨ Fintype.card V = 2*k+5)
    (top : Top H k) (w : (I G a b).ncard = k) (v : (I G b c).ncard = k) :
    Nonempty (G ≃g H) := by
  have s := t.sum
  have l : 0 < (I G c a).ncard := by omega
  have m : (I G c a).ncard ≤ 2 := by omega
  have i : Choice G a b c H (σ a) (σ b) (σ c) :=
    observe t u hd top p w (by rw [flipI]; exact l) (by omega)
  have j : Choice G b c a H (σ b) (σ c) (σ a) :=
    observe t.rot u.rot hd top p v (by rw [flipI]; omega) l
  by_cases g : (I G c a).ncard = k
  · have f := observe t.rot.rot u.rot.rot hd top p g (by rw [flipI]; omega) (by omega)
    exact aligned t u hd i j f (by omega) (by omega) m
  have ni := i.weight
  have nj := j.weight
  rcases i with i|i
  · rcases j with j|j
    · have h := small t.rot.rot u.rot.rot m j.rightEdge j.right i.left
      exact t.mark u ⟨σ,hd⟩ σ rfl rfl rfl i.full.mark j.full.mark h.mark
    have h := j.right.size
    rw [flipI H (σ b)] at h
    omega
  have h := i.left.size
  rw [flipI G a] at h
  omega


private def Ad (G : SimpleGraph V) :=
  ¬ HasK4Minor G ∧ G.Connected ∧ (∀ v, (G.induce {x | x ≠ v}).Connected) ∧
    (∀ v, ∃ u w, G.Adj v u ∧ w ≠ v ∧ ¬ G.Adj v w ∧
      (G.neighborSet w).ncard + 1 = (G.neighborSet u).ncard) ∧
    (∀ v, 2 ≤ (G.neighborSet v).ncard) ∧ (∃ v, (G.neighborSet v).ncard = 2)

private def W (G : SimpleGraph V) (a b : V) := {x | x ∉ C G ∧
    let S := {y | ∃ R ⊆ (C G)ᶜ, (G.induce R).Connected ∧ x ∈ R ∧ y ∈ R}
    let touches := fun z => ∃ y ∈ S, G.Adj z y
    a ≠ b ∧ S ⊆ {y | y ≠ a ∧ y ≠ b} ∧ touches a ∧ touches b ∧
    ∀ z ∉ S, touches z → z = a ∨ z = b}

private lemma WI (G : SimpleGraph V) (a b : V) : W G a b = I G a b := by
  ext v
  change v ∉ C G ∧ _ ↔ v ∉ C G ∧ _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨p,q,r,s,t⟩
    constructor
    · exact p
    · exact q
    · exact r
    · exact s
    exact t
  rintro ⟨p,q,r,s,t⟩
  exact ⟨p,q,r,s,t⟩

private def Tie (G : SimpleGraph V) (k : ℕ) :=
    ∃ a ∈ C G, ∃ b ∈ C G, ∃ c ∈ C G, ∃ d ∈ C G,
    a ≠ b ∧ c ≠ d ∧ ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
    (W G a b).ncard = k ∧ (W G c d).ncard = k ∧
    ∀ x ∈ C G, ∀ y ∈ C G, x ≠ y → (W G x y).ncard ≤ k

private lemma triOf (h : Ad G) (n : (C G).ncard = 3)
    (i : a ∈ C G) (j : b ∈ C G) (l : c ∈ C G) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    Tri G a b c := by
  obtain ⟨fr,cg,co,f,m,_⟩ := h
  have s : ({a,b,c} : Set V) ⊆ C G :=
    insert_subset i (insert_subset j (singleton_subset_iff.mpr l))
  have eq := eq_of_subset_of_ncard_le s (by
    rw [n,ncard_eq_three.mpr ⟨_,_,_,ab,ca.symm,bc,rfl⟩])
  refine ⟨fr,co,cg,?_,m,ab,bc,ca,eq.symm⟩
  constructor
  · exact fr
  · exact co
  · exact cg
  · exact n.ge
  · exact m
  intro v
  obtain ⟨w,z,p,_,_,r⟩ := f v
  exact ⟨w,p,by have := m z; omega⟩

private lemma arrange (h : Ad G) (n : (C G).ncard = 3) (r : Tie G k) :
    ∃ a b c, Tri G a b c ∧ (I G a b).ncard = k ∧ (I G b c).ncard = k := by
  obtain ⟨a,i,b,j,x,hx,y,hy,ab,xy,d,w,v,_⟩ := r
  rw [WI] at w v
  obtain ⟨c,l,o⟩ := spare_core (G := G) n.ge ab
  have t := triOf h n i j l ab o.2.symm o.1
  have cases' : (x = b ∧ y = c ∨ x = c ∧ y = b) ∨ (x = c ∧ y = a ∨ x = a ∧ y = c) := by
    rw [show C G = {a,b,c} from t.core] at hx hy
    simp only [mem_insert_iff,mem_singleton_iff] at hx hy
    grind
  rcases cases' with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨_,_,_,t,w,v⟩
  · exact ⟨_,_,_,t,w,(congrArg Set.ncard (flipI _ _ _)).trans v⟩
  · exact ⟨_,_,_,t.rot.rot,v,w⟩
  exact ⟨_,_,_,t.rot.rot,(congrArg Set.ncard (flipI _ _ _)).trans v,w⟩

private lemma main (h : Ad G) (g : Ad H) (deck : SameDeck G H) (p : 0 < k)
    (size : Fintype.card V = 2*k+4 ∨ Fintype.card V = 2*k+5)
    (n : (C G).ncard = 3) (m : (C H).ncard = 3) (r : Tie G k) (s : Tie H k) :
    Nonempty (G ≃g H) := by
  obtain ⟨a,b,c,t,w,v⟩ := arrange h n r
  obtain ⟨σ,hd⟩ := deck
  have f : MapsTo σ (C G) (C H) := by
    intro i hi
    obtain ⟨e,eq,hc⟩ := extendCard (hd i)
    rw [← eq]
    exact (core_match hc).mp hi
  have u := triOf g m (f t.mem) (f t.rot.mem) (f t.rot.rot.mem)
    (σ.injective.ne t.ab) (σ.injective.ne t.bc) (σ.injective.ne t.ca)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,top⟩ := s
  exact solveTri t u hd p size (fun i hi j hj ne => by rw [← WI]; exact top i hi j hj ne) w v

end Rebuild

theorem OMA.solution : OMA.R_mse_23945_c2_R1_H2_R1.H3 := by
  intro V _ G H adm core inside tied _ g h deck k p size n m _ r s
  exact Rebuild.main g h deck p size n m r s

