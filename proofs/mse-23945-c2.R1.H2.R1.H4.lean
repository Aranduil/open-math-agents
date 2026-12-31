import OMAReductions.R_mse_23945_c2_R1_H2_R1
import Mathlib
-- Credit: @Qwert-ly

namespace OMA
open SP S_mse_23945_c2
open private Stage Color Color.size Color.flip Problem core Summit Tick SP.mirror spanLen inside
  Profile Link imprint Damage Scar SP.Record SP.Faces Summit.net Summit.link Summit.mk Profile.mk Problem.mk Dent.hit Net Printed
  Boundary.mk Boundary.ne Boundary.sub Boundary.left Boundary.right Boundary.ends
  from OMAReductions.R_mse_23945_c2_R1_H2_R1

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {k : ℕ}
  {u r t b x y z w : Color V} {L M : List (Color V)}

omit [Fintype V] in
private lemma splitThree {α : Type} {a b c d : α} {P Q : List α}
    (h : [a,b,c] = P ++ d :: Q) :
    (P = [] ∧ d = a ∧ Q = [b,c]) ∨
    (P = [a] ∧ d = b ∧ Q = [c]) ∨
    (P = [a,b] ∧ d = c ∧ Q = []) := by
  cases P with
  | nil => simp at h; grind
  | cons e P =>
    cases P with
    | nil => simp at h; grind
    | cons f P =>
      cases P with
      | nil => simp at h; grind
      | cons g P => simp at h

omit [Fintype V] in
private lemma reversals (a b c : Color V) :
    SP.mirror [a,b,c] = [(Color.flip c),(Color.flip b),(Color.flip a)] := rfl

omit [Fintype V] in
private lemma spanThree (a b c : Color V) :
    spanLen [a,b,c] = (Color.size a) - 1 + ((Color.size b) - 1 + ((Color.size c) - 1 + 0)) := rfl

omit [Fintype V] in
private lemma readCut {i : ℕ} (h : Tick [x,y,z] i) (lo : 0 < i)
    (hi : i < spanLen [x,y,z]) :
    (Color.size x) - 1 = i ∨ (Color.size x) - 1 + ((Color.size y) - 1) = i := by
  obtain ⟨P,Q,e,rfl⟩ := h
  cases Q with
  | nil => rw [List.append_nil] at e; rw [e] at hi; omega
  | cons a Q =>
    rcases splitThree e with ⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩
    · exact (Nat.lt_irrefl 0 lo).elim
    · left
      simp [spanLen]
    · right
      simp [spanLen]

private def TwoBands (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ a ∈ core G, ∃ b ∈ core G, ∃ c ∈ core G, ∃ d ∈ core G,
    a ≠ b ∧ c ≠ d ∧ ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
    (inside G a b).ncard = k ∧ (inside G c d).ncard = k ∧
    ∀ x ∈ core G, ∀ y ∈ core G, x ≠ y → (inside G x y).ncard ≤ k

private lemma bandsOf (G : SimpleGraph V) (k : ℕ) :
  let W := fun (F : SimpleGraph V) (a b : V) => {x | x ∉ core F ∧
    let S := {y | ∃ R ⊆ (core F)ᶜ, (F.induce R).Connected ∧ x ∈ R ∧ y ∈ R}
    let touches := fun z => ∃ y ∈ S, F.Adj z y
    a ≠ b ∧ S ⊆ {y | y ≠ a ∧ y ≠ b} ∧ touches a ∧ touches b ∧
    ∀ z ∉ S, touches z → z = a ∨ z = b}
  (∃ a ∈ core G, ∃ b ∈ core G, ∃ c ∈ core G, ∃ d ∈ core G,
    a ≠ b ∧ c ≠ d ∧ ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
    (W G a b).ncard = k ∧ (W G c d).ncard = k ∧
    ∀ x ∈ core G, ∀ y ∈ core G, x ≠ y → (W G x y).ncard ≤ k) → TwoBands G k := by
  intro W
  have eq (x y : V) : W G x y = inside G x y := by
    ext v
    change v ∉ core G ∧ _ ↔ v ∉ core G ∧ _
    apply and_congr_right
    intro _
    exact ⟨fun ⟨u,v,w,z,j⟩ => Boundary.mk u v w z j,fun h => ⟨Boundary.ne h,Boundary.sub h,Boundary.left h,Boundary.right h,Boundary.ends h⟩⟩
  simp only [eq,TwoBands,imp_self]

private lemma getStage (p : Profile G) (c : (core G).ncard = 4)
    (pos : 0 < k) (h : TwoBands G k) : ∃ u L, Stage G k u L := by
  obtain ⟨a,i,b,j,_,_,_,_,ab,_,_,s,_,m⟩ := h
  obtain ⟨v,hv⟩ := (Set.ncard_pos (Set.toFinite _)).mp (s.symm ▸ pos :
    0 < (inside G a b).ncard)
  have l : Link G a b := ⟨i,j,ab,Or.inr ⟨_,part_piece G hv.1,hv.2⟩⟩
  have f : Summit G a b k := Summit.mk (Profile.net p (by omega)) l pos s
    (fun x y t => m x t.1 y t.2.1 t.2.2.1)
  obtain ⟨L,q⟩ := Strand.chain (Summit.rail f) (Summit.bicon f)
  exact ⟨_,L,a,b,f,rfl,q⟩

private def Actual (u : Color V) := ∃ (G : SimpleGraph V) (a b : V),
  Net G ∧ Link G a b ∧ imprint G a b = u

private lemma realHead (h : Stage G k u L) : Actual u := by
  obtain ⟨a,b,m,e,_⟩ := h
  exact ⟨_,_,_,Summit.net m,Summit.link m,e⟩

private lemma realItem (h : Stage G k u L) (i : x ∈ L) : Actual x := by
  obtain ⟨P,Q,rfl⟩ := List.append_of_mem i
  obtain ⟨a,b,m,_,l⟩ := h
  obtain ⟨_,_,_,o,rfl⟩ := Chain.panel l
  obtain ⟨f,_,_,e⟩ := Summit.panel m o
  exact ⟨_,_,_,Summit.net m,f,e.symm⟩

private lemma smallEq (a : Actual x) (b : Actual y) (i : (Color.size x) = 3)
    (j : (Color.size y) = 3) : x = y := by
  obtain ⟨_,_,_,p,l,rfl⟩ := a
  obtain ⟨_,_,_,q,f,rfl⟩ := b
  exact Link.triangle l f p q i j

private lemma smallFlip (a : Actual x) (i : (Color.size x) = 3) : (Color.flip x) = x := by
  apply smallEq _ a (by rw [Color.size_flip,i]) i
  obtain ⟨G,d,e,p,l,rfl⟩ := a
  exact ⟨G,e,d,p,Link.symm l,imprint_rev⟩

private lemma smallHit (a : Actual x) (i : (Color.size x) = 3) : ∃ y, Damage x y := by
  obtain ⟨_,_,_,_,l,rfl⟩ := a
  exact hit_exists l i.ge

private lemma edgeEq (p : Printed [x]) (q : Printed [y]) (i : (Color.size x) = 2)
    (j : (Color.size y) = 2) : x = y := by
  obtain ⟨_,_,_,a,rfl⟩ := Printed.pair p i
  obtain ⟨_,_,_,b,rfl⟩ := Printed.pair q j
  exact edge_iff a b

private lemma edgeFlip (p : Printed [x]) (i : (Color.size x) = 2) : (Color.flip x) = x :=
  edgeEq (Printed.rev p) p ((Color.size_flip x).trans i) i

-- Orient the strip from the triangle. Its remaining links are either
-- the bare edge and the other maximum, or the same two in reverse order.
private def Form (G : SimpleGraph V) (k : ℕ) (u r t b : Color V) : Prop :=
  (Color.size r) = k+2 ∧ (Color.size t) = 3 ∧ (Color.size b) = 2 ∧
  (Stage G k u [t,b,r] ∨ Stage G k u [t,r,b])

private lemma corner (h : Stage G k u [x,y,r]) (s : (Color.size r) = k+2)
    (n : Fintype.card V = 2*k+5) : ∃ u r t b, Form G k u r t b := by
  have a := Stage.span h
  rw [spanThree] at a
  have i := Printed.lower (Stage.print h) (u := x) (by simp)
  have j := Printed.lower (Stage.print h) (u := y) (by simp)
  by_cases e : (Color.size x) = 3
  · exact ⟨u,r,x,y,s,e,by omega,Or.inl h⟩
  have g : Stage G k r [(Color.flip y),(Color.flip x),u] := Stage.turn (L := [x,y]) (M := []) h s
  exact ⟨r,u,(Color.flip y),(Color.flip x),Stage.size h,by rw [Color.size_flip]; omega,
    by rw [Color.size_flip]; omega,Or.inl g⟩

private lemma normal (h : Stage G k u L) (p : Problem G H)
    (no : ¬ Nonempty (G ≃g H)) (n : Fintype.card V = 2*k+5)
    (c : (core G).ncard = 4) : ∃ u r t b, Form G k u r t b := by
  have len := Stage.length h
  rw [c] at len
  obtain ⟨x,y,z,rfl⟩ : ∃ x y z, L = [x,y,z] := by
    cases L with
    | nil => simp at len
    | cons x L =>
      cases L with
      | nil => simp at len
      | cons y L =>
        cases L with
        | nil => simp at len
        | cons z L =>
          simp only [List.length_cons] at len
          exact ⟨x,y,z,by rw [List.eq_nil_of_length_eq_zero (by omega : L.length = 0)]⟩
  obtain ⟨P,r,Q,e,s⟩ := Stage.another h p no
  rcases splitThree e with ⟨_,f,_⟩|⟨_,f,_⟩|⟨_,f,_⟩ <;> subst r
  · exact corner (x := (Color.flip z)) (y := (Color.flip y)) (r := (Color.flip x)) (Stage.rev h)
      ((Color.size_flip x).trans s) n
  · have a := Stage.span h
    rw [spanThree] at a
    have i := Printed.lower (Stage.print h) (u := x) (by simp)
    have j := Printed.lower (Stage.print h) (u := z) (by simp)
    by_cases f : (Color.size x) = 3
    · exact ⟨u,y,x,z,s,f,by omega,Or.inr h⟩
    exact ⟨(Color.flip u),(Color.flip y),(Color.flip z),(Color.flip x),(Color.size_flip y).trans s,
      by rw [Color.size_flip]; omega,by rw [Color.size_flip]; omega,Or.inr (Stage.rev h)⟩
  · exact corner h s n

private lemma details (h : Form G k u r t b) :
    Actual t ∧ Printed [b] ∧ Actual r ∧ Actual u := by
  rcases h.2.2.2 with a|a
  · exact ⟨realItem a (by simp), (Printed.mid (L := [t]) (M := [r]) (Stage.print a)).2.1,
      realItem a (by simp),realHead a⟩
  exact ⟨realItem a (by simp),(Printed.mid (L := [t,r]) (M := []) (Stage.print a)).2.1,
    realItem a (by simp),realHead a⟩

private lemma single (h : Form G 1 u r t b) :
    u = t ∧ r = t ∧ Stage G 1 t [t,b,t] := by
  obtain ⟨a,_,f,g⟩ := details h
  obtain ⟨s,i,ib,l|l⟩ := h
  · have e := smallEq g a (Stage.size l) i
    have j := smallEq f a s i
    exact ⟨e,j,by rw [e,j] at l; exact l⟩
  have e := smallEq g a (Stage.size l) i
  have j := smallEq f a s i
  have m : Stage G 1 t [u,(Color.flip b),(Color.flip r)] := Stage.turn (L := []) (M := [r,b]) l i
  have q := (Printed.mid (L := [t,r]) (M := []) (Stage.print l)).2.1
  refine ⟨e,j,?_⟩
  rw [e,j,smallFlip a i,edgeFlip q ib] at m
  exact m

-- The four possible readings start at either maximum in either direction.
private lemma readings (a : Stage G k u [x,y,z]) (g : Stage G k w L) :
    SP.Faces u [x,y,z] w L ∨
    ((Color.size x) = k+2 ∧ SP.Faces x [u,(Color.flip z),(Color.flip y)] w L) ∨
    ((Color.size y) = k+2 ∧ SP.Faces y [(Color.flip x),u,(Color.flip z)] w L) ∨
    ((Color.size z) = k+2 ∧ SP.Faces z [(Color.flip y),(Color.flip x),u] w L) := by
  rcases Stage.list a g with f|⟨P,o,Q,e,s,f⟩
  · exact Or.inl f
  right
  rcases splitThree e with ⟨rfl,d,rfl⟩|⟨rfl,d,rfl⟩|⟨rfl,d,rfl⟩ <;> subst o
  · exact Or.inl ⟨s,f⟩
  · exact Or.inr (Or.inl ⟨s,f⟩)
  exact Or.inr (Or.inr ⟨s,f⟩)

private lemma adjacentViews (a : Stage G k u [t,b,r]) (g : Stage G k w L)
    (i : (Color.size t) = 3) (j : (Color.size b) = 2) (m : 2 ≤ k) :
    (w = u ∧ L = [t,b,r]) ∨ (w = (Color.flip u) ∧ L = [(Color.flip r),b,t]) ∨
    (w = r ∧ L = [b,t,u]) ∨ (w = (Color.flip r) ∧ L = [(Color.flip u),t,b]) := by
  have e := smallFlip (realItem a (x := t) (by simp)) i
  have d := edgeFlip (Printed.mid (L := [t]) (M := [r]) (Stage.print a)).2.1 j
  rcases readings a g with f|⟨s,_⟩|⟨s,_⟩|⟨_,f⟩
  · rcases f with h|⟨p,q⟩
    · exact Or.inl h
    rw [reversals,d,e] at q
    exact Or.inr (Or.inl ⟨p,q⟩)
  · omega
  · omega
  rw [d,e] at f
  rcases f with h|⟨p,q⟩
  · exact Or.inr (Or.inr (Or.inl h))
  rw [reversals,d,e] at q
  exact Or.inr (Or.inr (Or.inr ⟨p,q⟩))

private lemma oppositeViews (a : Stage G k u [t,r,b]) (g : Stage G k w L)
    (i : (Color.size t) = 3) (j : (Color.size b) = 2) (m : 2 ≤ k) :
    (w = u ∧ L = [t,r,b]) ∨ (w = (Color.flip u) ∧ L = [b,(Color.flip r),t]) ∨
    (w = r ∧ L = [t,u,b]) ∨ (w = (Color.flip r) ∧ L = [b,(Color.flip u),t]) := by
  have e := smallFlip (realItem a (x := t) (by simp)) i
  have d := edgeFlip (Printed.mid (L := [t,r]) (M := []) (Stage.print a)).2.1 j
  rcases readings a g with f|⟨s,_⟩|⟨_,f⟩|⟨s,_⟩
  · rcases f with h|⟨p,q⟩
    · exact Or.inl h
    rw [reversals,d,e] at q
    exact Or.inr (Or.inl ⟨p,q⟩)
  · omega
  · rw [d,e] at f
    rcases f with h|⟨p,q⟩
    · exact Or.inr (Or.inr (Or.inl h))
    rw [reversals,d,e] at q
    exact Or.inr (Or.inr (Or.inr ⟨p,q⟩))
  omega

private lemma cutTwo (a : Stage G k u [t,x,y]) (p : Problem G H)
    (n : Fintype.card V = 2*k+5) (i : (Color.size t) = 3) :
    ∃ L, Stage H k u L ∧ Tick L 2 := by
  have q : Tick [t,x,y] 2 := ⟨[t],[x,y],rfl,by simp [spanLen,i]⟩
  exact Stage.tick a p q (by decide) (by have := Stage.span a; omega)

private lemma noMix (a : Stage G k u [t,b,r]) (g : Stage H k x [t,y,b])
    (p : Problem G H) (n : Fintype.card V = 2*k+5) (i : (Color.size t) = 3)
    (j : (Color.size b) = 2) (s : (Color.size y) = k+2) (m : 2 ≤ k) : False := by
  have q : Tick [t,b,r] 3 := ⟨[t,b],[r],rfl,by simp [spanLen,i,j]⟩
  obtain ⟨L,f,d⟩ := Stage.tick a p q (by decide) (by have := Stage.span a; omega)
  have hi : 3 < spanLen L := by have := Stage.span f; omega
  have sx := Stage.size g
  rcases oppositeViews g f i j m with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;>
    have cut := readCut d (by decide) hi <;>
    (try simp only [Color.size_flip] at cut) <;> omega

private lemma oppositeSwap (a : Stage G k u [t,r,b]) (s : (Color.size r) = k+2)
    (i : (Color.size t) = 3) (j : (Color.size b) = 2) : Stage G k r [t,u,b] := by
  have e := smallFlip (realItem a (x := t) (by simp)) i
  have d := edgeFlip (Printed.mid (L := [t,r]) (M := []) (Stage.print a)).2.1 j
  have h : Stage G k r [(Color.flip t),u,(Color.flip b)] := Stage.turn (L := [t]) (M := [b]) a s
  rwa [e,d] at h

private lemma enters (a : Stage G k u [t,r,b]) (g : Stage H k x [t,y,b])
    (p : Problem G H) (n : Fintype.card V = 2*k+5)
    (i : (Color.size t) = 3) (j : (Color.size b) = 2) (m : 2 ≤ k) (s : (Color.size y) = k+2) : u = x ∨ u = y := by
  obtain ⟨L,f,d⟩ := cutTwo a p n i
  have hi : 2 < spanLen L := by have := Stage.span f; omega
  rcases oppositeViews g f i j m with ⟨e,_⟩|⟨_,rfl⟩|⟨e,_⟩|⟨_,rfl⟩
  · exact Or.inl e
  · have cut := readCut d (by decide) hi
    rw [Color.size_flip] at cut
    omega
  · exact Or.inr e
  have cut := readCut d (by decide) hi
  rw [Color.size_flip] at cut
  have := Stage.size g
  omega

private lemma oppositeIso (a : Stage G k u [t,r,b]) (g : Stage H k x [t,y,b])
    (p : Problem G H) (n : Fintype.card V = 2*k+5)
    (i : (Color.size t) = 3) (j : (Color.size b) = 2) (m : 2 ≤ k)
    (s : (Color.size r) = k+2) (v : (Color.size y) = k+2) : Nonempty (G ≃g H) := by
  have c := oppositeSwap a s i j
  have d := oppositeSwap g v i j
  have h₁ := enters a g p n i j m v
  have h₂ := enters c g p n i j m v
  have h₃ := enters g a (Problem.symm p) n i j m s
  have h₄ := enters d a (Problem.symm p) n i j m s
  have h : (u = x ∧ r = y) ∨ (u = y ∧ r = x) := by grind
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Stage.iso a g
  exact Stage.iso a d

private lemma firstFixed (a : Stage G k u [t,b,r]) (g : Stage H k x [t,b,y])
    (p : Problem G H) (n : Fintype.card V = 2*k+5)
    (i : (Color.size t) = 3) (j : (Color.size b) = 2) (m : 2 ≤ k) (s : (Color.size y) = k+2) : u = x := by
  obtain ⟨L,f,d⟩ := cutTwo a p n i
  have hi : 2 < spanLen L := by have := Stage.span f; omega
  have sx := Stage.size g
  rcases adjacentViews g f i j m with ⟨e,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact e
  · have cut := readCut d (by decide) hi
    rw [Color.size_flip] at cut
    omega
  · have cut := readCut d (by decide) hi
    omega
  have cut := readCut d (by decide) hi
  rw [Color.size_flip] at cut
  omega

-- Deleting the triangle's interior in [edge, triangle, maximum] leaves
-- a record at each end. The other deletion cannot be at the last link,
-- since that would require both initial links to have size at most two.
private lemma tailFixed {j : ℕ} (a : Scar [b,t,u] 1 w) (g : Scar [x,y,z] j w)
    (i : (Color.size t) = 3) (d : (Color.size b) = 2) (big : 3 ≤ (Color.size x) ∨ 3 ≤ (Color.size y)) : z = u := by
  obtain ⟨l,r⟩ := Scar.where_at (L := [b]) (M := [u]) (u := t) a
  obtain ⟨P,o,Q,e,_,v,q⟩ := g
  have same : (Color.flip z) = (Color.flip u) → z = u := by
    intro h
    simpa only [Color.flip_flip] using congrArg Color.flip h
  rcases splitThree e with ⟨rfl,s,rfl⟩|⟨rfl,s,rfl⟩|⟨rfl,s,rfl⟩ <;> subst o
  · obtain ⟨c,N,h,_⟩ := SP.Record.lt r q (by change 1 < 2; decide)
    change [(Color.flip z),(Color.flip y)] = (Color.flip u) :: c :: N at h
    exact same (List.cons.inj h).1
  · have h : [(Color.flip z)] = [(Color.flip u)] := SP.Record.eq q r rfl
    exact same (List.cons.inj h).1
  obtain ⟨c,N,h,f⟩ := SP.Record.lt l v (by change 1 < 2; decide)
  change [x,y] = b :: c :: N at h
  rw [(List.cons.inj h).1,(List.cons.inj (List.cons.inj h).2).1] at big
  omega

private lemma adjacentIso (a : Stage G k u [t,b,r]) (g : Stage H k x [t,b,y])
    (p : Problem G H) (n : Fintype.card V = 2*k+5)
    (i : (Color.size t) = 3) (j : (Color.size b) = 2) (m : 2 ≤ k)
    (s : (Color.size r) = k+2) (v : (Color.size y) = k+2) : Nonempty (G ≃g H) := by
  have ex := firstFixed a g p n i j m v
  subst x
  have h := realItem a (x := t) (by simp)
  have d := edgeFlip (Printed.mid (L := [t]) (M := [r]) (Stage.print a)).2.1 j
  have f : Stage G k r [(Color.flip b),(Color.flip t),u] := Stage.turn (L := [t,b]) (M := []) a s
  rw [d,smallFlip h i] at f
  obtain ⟨o,hit⟩ := smallHit h i
  have l : k+3 ≤ spanLen [b,t,u] := by have := Stage.span f; omega
  obtain ⟨L,w,q,damage,P,c,Q,_,eq,hurt⟩ :=
    Stage.wound (P := [b]) (Q := [u]) f p l hit rfl (by simp) (by simp)
  have scar : Scar L P.length w := eq.symm ▸ Dent.hit hurt
  have src : Scar [b,t,u] 1 w := Dent.hit damage
  have su := Stage.size a
  have same : r = y := by
    rcases adjacentViews g q i j m with ⟨e,e'⟩|⟨_,e'⟩|⟨e,_⟩|⟨_,e'⟩
    · rw [e'] at scar
      exact e.trans (tailFixed src scar i j (Or.inl i.ge)).symm
    · rw [e'] at scar
      have z := tailFixed src scar i j (Or.inl (by rw [Color.size_flip]; omega))
      have := congrArg Color.size z
      omega
    · exact e
    rw [e'] at scar
    have z := tailFixed src scar i j (Or.inr i.ge)
    have := congrArg Color.size z
    omega
  subst y
  exact Stage.iso a g

private lemma compareForms (a : Form G k u r t b) (g : Form H k x y z w)
    (p : Problem G H) (n : Fintype.card V = 2*k+5) (pos : 0 < k) :
    Nonempty (G ≃g H) := by
  have e := smallEq (details a).1 (details g).1 a.2.1 g.2.1
  have f := edgeEq (details a).2.1 (details g).2.1 a.2.2.1 g.2.2.1
  subst z w
  by_cases h : k = 1
  · subst k
    exact Stage.iso (single a).2.2 (single g).2.2
  have m : 2 ≤ k := by omega
  obtain ⟨s,i,j,l⟩ := a
  obtain ⟨v,_,_,q⟩ := g
  rcases l with l|l <;> rcases q with q|q
  · exact adjacentIso l q p n i j m s v
  · exact (noMix l q p n i j v m).elim
  · exact (noMix q l (Problem.symm p) n i j s m).elim
  exact oppositeIso l q p n i j m s v

end OMA

open OMA OMA.SP
open private Profile Profile.mk Problem Problem.mk from OMAReductions.R_mse_23945_c2_R1_H2_R1

theorem OMA.solution : OMA.R_mse_23945_c2_R1_H2_R1.H4 := by
  intro V _ G H admissible C W tied sz a g deck k pos n c d _ l q
  have pg : Profile G := Profile.mk a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2
  have ph : Profile H := Profile.mk g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2
  have p : Problem G H := Problem.mk sz pg ph deck
  obtain ⟨_,_,s⟩ := getStage pg c pos (bandsOf G k l)
  obtain ⟨_,_,v⟩ := getStage ph d pos (bandsOf H k q)
  by_contra no
  obtain ⟨_,_,_,_,i⟩ := normal s p no n c
  obtain ⟨_,_,_,_,j⟩ := normal v (Problem.symm p) (fun f => no ⟨f.some.symm⟩) n d
  exact no (compareForms i j p n pos)
