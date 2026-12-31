import OMAReductions.R_primitive_words_not_cf_R2
import Mathlib

-- Credit: @Qwert-ly
/-
Ryuya Hora, The primitive word conjecture, 28 December 2026.
https://hexagonmath.org/2612.10507v1 (CC BY 4.0)
Supported by JSPS KAKENHI Grant Number JP26K24500.
Hora chose the problem and oversaw the project. The source credits OpenAI
Codex with the argument, formalization and exposition. This adaptation uses
the graph strategy of Section 3 and Appendices A, G and H. It expresses
the lift by relations on endpoints and selects representatives only after
minimization. The finite tests here are exactly those of the parent.
-/

namespace OMA.R_primitive_words_not_cf_R2_H1_R1

/- H1 gives binary normal form with no nonempty unilateral return.

H2 is the insertion and minimization step, including orbit pruning. If
every two-block semigroup meets the language, take a minimal obstruction.
Index the selected bottom components by actual splitting rules. The
incomplete return can be based there by going to it and back inside the
component. Persistence makes the two arms jointly unbounded on every orbit.

H3 is the simultaneous restriction problem for the finite tests alone.
Q reads old edge names on a finite set of new vertices. The singleton
transitions determine its entire path relation. The vertex map f projects
paths and two loops retain distinct Boolean readings. J is descent between
decorated variables. B tests a productive split with a return from each
child. The last implication reflects a reverse descent between such splits,
so a strict comparison of branching components cannot collapse.
-/

def H1 : Prop :=
  ∀ Y : Language Bool, Y.IsContextFree →
  ∃ G : ContextFreeGrammar Bool,
    (∀ r ∈ G.rules, (∃ e, r.output = [.terminal e]) ∨
      ∃ A B, r.output = [.nonterminal A, .nonterminal B]) ∧
    (∀ (A : G.NT) (x y : List Bool), G.Derives [.nonterminal A]
      (x.map Symbol.terminal ++ [.nonterminal A] ++ y.map Symbol.terminal) →
      (x = [] ↔ y = [])) ∧
    ∀ w, w ∈ G.language ↔ w ∈ Y ∧ w ≠ []

def H2 : Prop :=
∀G:ContextFreeGrammar Bool,
(∀r∈G.rules,(∃e,r.output=[.terminal e])∨∃A B,r.output=[.nonterminal A,.nonterminal B])→
(∀(A:G.NT)(x y:List Bool),G.Derives [.nonterminal A]
(x.map Symbol.terminal++[.nonterminal A]++y.map Symbol.terminal)→(x=[]↔y=[]))→
(∀w∈G.language,∀u k,2≤k→w≠(List.replicate k u).flatten)→
(∀u v:List Bool,u.length=v.length→u≠v→∃l:List (List Bool),l≠[]∧(∀x∈l,x=u∨x=v)∧l.flatten∈G.language)→
let W:=List ℕ
∃(V E I:W)(s t a b:ℕ→ℕ)(h:ℕ→Bool)(P:ℕ→W→ℕ→Prop)(R:List (ℕ×List (ℕ⊕ℕ))),
let D:=Relation.ReflTransGen (fun x y=>∃ l r A w,(A,w)∈R∧x=l++[.inl A]++r∧y=l++w++r)
let m (x:W):=x.map (@Sum.inr ℕ ℕ)
let K A x:=D [.inl A] (m x)
let C A x B y:=D [.inl A] (m x++[.inl B]++m y)
let L A B:=∃x y,C A x B y
let T A B:=L A B∧L B A
let F A B H:=(A,[.inl B,.inl H])∈R
((∀e∈E,s e∈V∧t e∈V)∧
(∀p q,P p [] q↔p=q∧p∈V)∧
(∀p e w q,P p (e::w) q↔e∈E∧p=s e∧P (t e) w q)∧
(∀p∈V,∀q∈V,∃w,P p w q)∧
(∃p u v,P p u p∧P p v p∧u.length=v.length∧u.map h≠v.map h)∧
(∀A w,(A,w)∈R→(∃x,K A x)∧((∃e,w=[.inr e])∨∃B H,w=[.inl B,.inl H]))∧
(∀A x y,C A x A y→(x=[]↔y=[]))∧
(∀A x,K A x→P (a A) x (b A))∧
∀i∈I,
(∀j,L i j→(∃x y,C j x j y∧0<x.length+y.length)→L j i)∧
(∃B H,T i B∧T i H∧F i B H)∧
(∃x y,C i x i y∧¬∃u v w,C i u i v∧K i w∧K i (x++u++w)))∧
(∀o z,P o z o→z≠[]→
let O x:=∃n,x<:+:(List.replicate n z).flatten
∀i∈I,∀N,∃A B x y,T i A∧T i B∧C A x B y∧O x∧O y∧N<x.length+y.length)∧
¬∃(n:ℕ)(Q:Fin n→W→Fin n→Prop)(f:Fin n→ℕ),
(∀p q,Q p [] q↔p=q)∧
(∀p e w q,Q p (e::w) q↔∃r,Q p [e] r∧Q r w q)∧
(∀p q,∃w,Q p w q)∧
(∀p w q,Q p w q→P (f p) w (f q))∧
(∃p u v,Q p u p∧Q p v p∧u.length=v.length∧u.map h≠v.map h)∧
(∀i∈I,∃N,∀A w p q,L i A→K A w→Q p w q→w.length≤N)∧
let J A p q B r s:=∃x y,C A x B y∧Q p x r∧Q s y q
let B A p q:=(∃w,K A w∧Q p w q)∧∃X Y t,F A X Y∧J X p t A p q∧J Y t q A p q
∀A p q D r s,B A p q→B D r s→J A p q D r s→L D A→J D r s A p q

def H3 : Prop :=
let W:=List ℕ
let f (w:W)n:=(List.replicate n w).flatten
∀(V E I:W)(s t a b:ℕ→ℕ)(h:ℕ→Bool)(P:ℕ→W→ℕ→Prop)(R:List (ℕ×List (ℕ⊕ℕ))),
let D:=Relation.ReflTransGen (fun x y=>∃ l r A w,(A,w)∈R∧x=l++[.inl A]++r∧y=l++w++r)
let m (x:W):=x.map (@Sum.inr ℕ ℕ)
let K A x:=D [.inl A] (m x)
let C A x B y:=D [.inl A] (m x++[.inl B]++m y)
let L A B:=∃x y,C A x B y
let T A B:=L A B∧L B A
let F A B H:=(A,[.inl B,.inl H])∈R
((∀e∈E,s e∈V∧t e∈V)∧
(∀p q,P p [] q↔p=q∧p∈V)∧
(∀p e w q,P p (e::w) q↔e∈E∧p=s e∧P (t e) w q)∧
(∀p∈V,∀q∈V,∃w,P p w q)∧
(∃p u v,P p u p∧P p v p∧u.length=v.length∧u.map h≠v.map h)∧
(∀A w,(A,w)∈R→(∃x,K A x)∧((∃e,w=[.inr e])∨∃B H,w=[.inl B,.inl H]))∧
(∀A x y,C A x A y→(x=[]↔y=[]))∧
(∀A x,K A x→P (a A) x (b A))∧
∀i∈I,
(∀j,L i j→(∃x y,C j x j y∧0<x.length+y.length)→L j i)∧
(∃B H,T i B∧T i H∧F i B H)∧
(∃x y,C i x i y∧¬∃u v w,C i u i v∧K i w∧K i (x++u++w)))→
(∃o z,P o z o∧z≠[]∧
let g:=f z
∀i∈I,
let U x:=∃N,∀A w j k,L i A→K A w→w<:+:g j++x++g k→w.length≤N
U []∧∃(S:W→Prop)(d:Bool)(r h:ℕ),
(∀w:W,∃c:ℕ→Fin h,
(∀l q,w=l++z++q→c l.length=c (l.length+z.length))∧
∀l x q,w=l++x++q→
let u:=r*(1+x.length)+1
g (if d then u else 1)<:+l→ g (if d then 1 else u)<+:q→
(c l.length=c (l.length+x.length)↔S x))∧
(∀x,P o x o→S x→U x)∧
((∀l q n k,S (l++g (n+1)++q)↔S (l++g (k+1)++q))∨∀x,P o x o→U x→S x))→
∃(n:ℕ)(Q:Fin n→W→Fin n→Prop)(f:Fin n→ℕ),
(∀p q,Q p [] q↔p=q)∧
(∀p e w q,Q p (e::w) q↔∃r,Q p [e] r∧Q r w q)∧
(∀p q,∃w,Q p w q)∧
(∀p w q,Q p w q→P (f p) w (f q))∧
(∃p u v,Q p u p∧Q p v p∧u.length=v.length∧u.map h≠v.map h)∧
(∀i∈I,∃N,∀A w p q,L i A→K A w→Q p w q→w.length≤N)∧
let J A p q B r s:=∃x y,C A x B y∧Q p x r∧Q s y q
let B A p q:=(∃w,K A w∧Q p w q)∧∃X Y t,F A X Y∧J X p t A p q∧J Y t q A p q
∀A p q D r s,B A p q→B D r s→J A p q D r s→L D A→J D r s A p q

section Helpers

/- The elementary calculus of derivations used in both changes of index. -/

private abbrev EdgeWord := List ℕ
private abbrev Sent := List (ℕ ⊕ ℕ)
private abbrev Rules := List (ℕ × Sent)
private abbrev Paths := ℕ → EdgeWord → ℕ → Prop

private def step (R : Rules) (x y : Sent) : Prop :=
  ∃ l r A w, (A,w) ∈ R ∧ x = l ++ [.inl A] ++ r ∧ y = l ++ w ++ r

private abbrev derives (R : Rules) := Relation.ReflTransGen (step R)
private def letters (x : EdgeWord) := x.map (@Sum.inr ℕ ℕ)
private def generates (R : Rules) (A : ℕ) (x : EdgeWord) := derives R [.inl A] (letters x)
private def contextOf (R : Rules) (A : ℕ) (x : EdgeWord) (B : ℕ) (y : EdgeWord) :=
  derives R [.inl A] (letters x ++ [.inl B] ++ letters y)
private def reaches (R : Rules) (A B : ℕ) := ∃ x y, contextOf R A x B y
private def related (R : Rules) (A B : ℕ) := reaches R A B ∧ reaches R B A
private def forkRule (R : Rules) (A B H : ℕ) := (A, [.inl B,.inl H]) ∈ R
private def binary (R : Rules) : Prop :=
  ∀ A w, (A,w) ∈ R → (∃ x, generates R A x) ∧
    ((∃ e, w = [.inr e]) ∨ ∃ B H, w = [.inl B,.inl H])

variable {R : Rules} {A B D : ℕ} {x y u v : EdgeWord}

private lemma frame (l r : Sent) {s t : Sent} (d : derives R s t) :
    derives R (l ++ s ++ r) (l ++ t ++ r) := by
  induction d with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih =>
    obtain ⟨p,q,i,w,hw,rfl,rfl⟩ := h
    exact Relation.ReflTransGen.tail ih ⟨l ++ p, q ++ r, i, w, hw, by simp [List.append_assoc],
      by simp [List.append_assoc]⟩

private lemma fill (c : contextOf R A x B y) (k : generates R B u) : generates R A ((x ++ u) ++ y) := by
  unfold generates
  apply Relation.ReflTransGen.trans c
  simpa only [letters, List.map_append, List.append_assoc] using frame (letters x) (letters y) k

private lemma splice (c : contextOf R A x B y) (d : contextOf R B u D v) :
    contextOf R A (x ++ u) D (v ++ y) := by
  unfold contextOf
  apply Relation.ReflTransGen.trans c
  simpa only [letters, List.map_append, List.append_assoc] using
    frame (letters x) (letters y) d

private lemma stationary (R : Rules) (i : ℕ) : contextOf R i [] i [] := by
  exact Relation.ReflTransGen.refl

private lemma below (h : reaches R A B) (g : reaches R B D) : reaches R A D := by
  obtain ⟨_,_,c⟩ := h
  obtain ⟨_,_,d⟩ := g
  exact ⟨_,_,splice c d⟩

private lemma across (h : related R A B) (g : related R B D) : related R A D :=
  ⟨below h.1 g.1, below g.2 h.2⟩

private lemma preserves_nonempty (rules : binary R) {s t : Sent}
    (d : derives R s t) (hs : s ≠ []) : t ≠ [] := by
  cases d with
  | refl => exact hs
  | tail _ h =>
    obtain ⟨l,r,i,w,hw,_,rfl⟩ := h
    rcases (rules i w hw).2 with ⟨e,rfl⟩ | ⟨j,k,rfl⟩ <;> simp

private lemma positive (rules : binary R) (k : generates R A x) : x ≠ [] := by
  intro e
  subst x
  exact preserves_nonempty rules k (by simp) rfl

/- A nonempty edge word pins down both endpoints. This is why path typing
of complete words suffices even for a context with an empty arm. -/

private def pathRules (V E : EdgeWord) (s t : ℕ → ℕ) (P : Paths) : Prop :=
  (∀ e ∈ E, s e ∈ V ∧ t e ∈ V) ∧
  (∀ p q, P p [] q ↔ p = q ∧ p ∈ V) ∧
  (∀ p e w q, P p (e :: w) q ↔ e ∈ E ∧ p = s e ∧ P (t e) w q)

variable {V E I : EdgeWord} {s t a b : ℕ → ℕ} {h : ℕ → Bool} {P : Paths}

private lemma source_mem (g : pathRules V E s t P) {p q : ℕ} (d : P p x q) :
    p ∈ V := by
  cases x with
  | nil => exact ((g.2.1 p q).mp d).2
  | cons e w =>
    obtain ⟨he,rfl,_⟩ := (g.2.2 p e w q).mp d
    exact (g.1 e he).1

private lemma cut (g : pathRules V E s t P) {p q : ℕ} (d : P p (x ++ y) q) :
    ∃ r, P p x r ∧ P r y q := by
  induction x generalizing p with
  | nil => exact ⟨p, (g.2.1 p p).mpr ⟨rfl,source_mem g d⟩, d⟩
  | cons e w ih =>
    obtain ⟨he,hp,hq⟩ := (g.2.2 p e (w ++ y) q).mp d
    obtain ⟨r,hr,hy⟩ := ih (p := t e) hq
    exact ⟨r, (g.2.2 p e w r).mpr ⟨he,hp,hr⟩, hy⟩

private lemma unique_end (g : pathRules V E s t P) {p q r : ℕ}
    (d : P p x q) (e : P p x r) : q = r := by
  induction x generalizing p with
  | nil => exact ((g.2.1 p q).mp d).1.symm.trans ((g.2.1 p r).mp e).1
  | cons i w ih =>
    exact ih (p := t i) ((g.2.2 p i w q).mp d).2.2 ((g.2.2 p i w r).mp e).2.2

private lemma endpoints (g : pathRules V E s t P) {p q r j : ℕ}
    (hx : x ≠ []) (d : P p x q) (e : P r x j) : p = r ∧ q = j := by
  cases x with
  | nil => exact (hx rfl).elim
  | cons i w =>
    obtain ⟨_,hp,hq⟩ := (g.2.2 p i w q).mp d
    obtain ⟨_,hr,hj⟩ := (g.2.2 r i w j).mp e
    exact ⟨hp.trans hr.symm,unique_end g hq hj⟩

private lemma context_paths (g : pathRules V E s t P) (rules : binary R)
    (typed : ∀ i w, generates R i w → P (a i) w (b i))
    (c : contextOf R A x B y) (live : ∃ w, generates R B w) :
    P (a A) x (a B) ∧ P (b B) y (b A) := by
  obtain ⟨w,k⟩ := live
  obtain ⟨q,left,right⟩ := cut (x := x ++ w) (y := y) g (typed A _ (fill c k))
  obtain ⟨p,pre,mid⟩ := cut (x := x) (y := w) g left
  obtain ⟨ep,eq⟩ := endpoints g (positive rules k) mid (typed B w k)
  subst p
  subst q
  exact ⟨pre,right⟩

/- Passing from a splitting variable to the least variable of its component. -/

private def cyclic (R : Rules) (i : ℕ) : Prop :=
  ∃ x y, contextOf R i x i y ∧ 0 < x.length + y.length

private def incomplete (R : Rules) (i : ℕ) : Prop :=
  ∃ x y, contextOf R i x i y ∧
    ¬ ∃ u v w, contextOf R i u i v ∧ generates R i w ∧ generates R i (x ++ u ++ w)

private def selected (R : Rules) (i : ℕ) : Prop :=
  (∀ j, reaches R i j → cyclic R j → reaches R j i) ∧
  (∃ j k, related R i j ∧ related R i k ∧ forkRule R i j k) ∧ incomplete R i

private def canonical (R : Rules) (i : ℕ) : Prop :=
  cyclic R i ∧ (∀ j, related R i j → i ≤ j) ∧
  (∀ j, reaches R i j → cyclic R j → reaches R j i) ∧
  (∃ A B H, related R i A ∧ related R i B ∧ related R i H ∧ forkRule R A B H) ∧
  ∃ A x y, related R i A ∧ contextOf R A x A y ∧
    ¬ ∃ u v w, contextOf R A u A v ∧ generates R A w ∧ generates R A (x ++ u ++ w)

private lemma has_least (R : Rules) (i : ℕ) :
    ∃ j, related R i j ∧ ∀ k, related R j k → j ≤ k := by
  classical
  have self : reaches R i i := ⟨[],[],stationary R i⟩
  have ex : ∃ j, related R i j := ⟨i,self,self⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, fun _ hk =>
    Nat.find_min' ex (across (Nat.find_spec ex) hk)⟩

private lemma nontrivial_return (rules : binary R) (sel : selected R A) :
    cyclic R A := by
  obtain ⟨j,k,_,_,rule⟩ := sel.2.1
  obtain ⟨w,kw⟩ := (rules A _ rule).1
  obtain ⟨l,r,c,miss⟩ := sel.2.2
  have hn : l ≠ [] := by
    intro e
    subst l
    exact miss ⟨[],[],w,stationary R A,kw,kw⟩
  exact ⟨l,r,c, Nat.add_pos_left (List.length_pos_iff_ne_nil.mpr hn) _⟩

private lemma move_cycle (rel : related R A B) (hc : cyclic R A) : cyclic R B := by
  obtain ⟨l,r,d⟩ := rel.2
  obtain ⟨p,q,e⟩ := rel.1
  obtain ⟨x,y,c,hxy⟩ := hc
  refine ⟨_,_,splice (splice d c) e,?_⟩
  simp only [List.length_append]
  omega

private lemma change_base (rules : binary R) (sel : selected R A)
    (rel : related R A B) (least : ∀ j, related R B j → B ≤ j) : canonical R B := by
  have rev : related R B A := ⟨rel.2,rel.1⟩
  obtain ⟨x,y,c,miss⟩ := sel.2.2
  refine ⟨move_cycle rel (nontrivial_return rules sel), least, ?_, ?_, A, x, y, rev, c, miss⟩
  · exact fun j hj cj => below (sel.1 j (below rel.1 hj) cj) rel.1
  · obtain ⟨j,k,hj,hk,f⟩ := sel.2.1
    exact ⟨A,j,k,rev,across rev hj,across rev hk,f⟩

private lemma reindex (rules : binary R) (sel : ∀ i ∈ I, selected R i) :
    ∃ J : EdgeWord, (∀ j ∈ J, canonical R j) ∧
      (∀ i ∈ I, ∃ j ∈ J, related R i j) ∧ (∀ j ∈ J, ∃ i ∈ I, related R i j) := by
  choose rep hr hm using has_least R
  refine ⟨I.map rep, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact change_base rules (sel i hi) (hr i) (hm i)
  · exact fun i hi => ⟨rep i, List.mem_map.mpr ⟨i,hi,rfl⟩, hr i⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact ⟨i,hi,hr i⟩

/- The two predicates below keep the conjunctions in the order used by
the public statements. Raw variables need no canonical numbering. -/

private def raw (V E I : EdgeWord) (s t a b : ℕ → ℕ) (h : ℕ → Bool) (P : Paths)
    (R : Rules) : Prop :=
  (∀ e ∈ E, s e ∈ V ∧ t e ∈ V) ∧
  (∀ p q, P p [] q ↔ p = q ∧ p ∈ V) ∧
  (∀ p e w q, P p (e :: w) q ↔ e ∈ E ∧ p = s e ∧ P (t e) w q) ∧
  (∀ p ∈ V, ∀ q ∈ V, ∃ w, P p w q) ∧
  (∃ p u v, P p u p ∧ P p v p ∧ u.length = v.length ∧ u.map h ≠ v.map h) ∧
  binary R ∧ (∀ A x y, contextOf R A x A y → (x = [] ↔ y = [])) ∧
  (∀ A x, generates R A x → P (a A) x (b A)) ∧ ∀ i ∈ I, selected R i

private def ready (V E I : EdgeWord) (s t a b : ℕ → ℕ) (h : ℕ → Bool) (P : Paths)
    (R : Rules) : Prop :=
  (∀ e ∈ E, s e ∈ V ∧ t e ∈ V) ∧
  (∀ p q, P p [] q ↔ p = q ∧ p ∈ V) ∧
  (∀ p e w q, P p (e :: w) q ↔ e ∈ E ∧ p = s e ∧ P (t e) w q) ∧
  (∀ p ∈ V, ∀ q ∈ V, ∃ w, P p w q) ∧
  (∃ p u v, P p u p ∧ P p v p ∧ u.length = v.length ∧ u.map h ≠ v.map h) ∧
  binary R ∧
  (∀ A x y, contextOf R A x A y → 0 < x.length + y.length → 0 < x.length ∧ 0 < y.length) ∧
  (∀ A x, generates R A x → P (a A) x (b A)) ∧
  (∀ A x B y, contextOf R A x B y → (∃ w, generates R B w) →
    P (a A) x (a B) ∧ P (b B) y (b A)) ∧ ∀ i ∈ I, canonical R i

private lemma prepare (g : raw V E I s t a b h P R) :
    ∃ J : EdgeWord, ready V E J s t a b h P R ∧
      (∀ i ∈ I, ∃ j ∈ J, related R i j) ∧ (∀ j ∈ J, ∃ i ∈ I, related R i j) := by
  obtain ⟨edges,nil,cons,conn,pair,rules,arms,typed,sel⟩ := g
  obtain ⟨J,canon,toJ,fromJ⟩ := reindex rules sel
  have paths : pathRules V E s t P := ⟨edges,nil,cons⟩
  refine ⟨J, ⟨edges,nil,cons,conn,pair,rules,?_,typed,?_,canon⟩,toJ,fromJ⟩
  · intro i l r c pos
    have balance := arms i l r c
    have hl : l ≠ [] := by
      intro el
      have er := balance.mp el
      simp [el,er] at pos
    exact ⟨List.length_pos_iff_ne_nil.mpr hl,
      List.length_pos_iff_ne_nil.mpr (fun er => hl (balance.mpr er))⟩
  · exact fun _ _ _ _ c live => context_paths paths rules typed c live

private def turns (z : EdgeWord) (n : ℕ) := (List.replicate n z).flatten
private def onOrbit (z x : EdgeWord) := ∃ n, x <:+: turns z n

private def persistent (I : EdgeWord) (P : Paths) (R : Rules) : Prop :=
  ∀ o z, P o z o → z ≠ [] → ∀ i ∈ I, ∀ N, ∃ A B x y,
    related R i A ∧ related R i B ∧ contextOf R A x B y ∧ onOrbit z x ∧ onOrbit z y ∧
    N < x.length + y.length

private def tests (P : Paths) (R : Rules) (o : ℕ) (z : EdgeWord) (lower : ℕ → Prop) : Prop :=
  let g := turns z
  let U x := ∃ N, ∀ A w j k, lower A → generates R A w →
    w <:+: g j ++ x ++ g k → w.length ≤ N
  U [] ∧ ∃ (S : EdgeWord → Prop) (d : Bool) (r m : ℕ),
    (∀ w : EdgeWord, ∃ c : ℕ → Fin m,
      (∀ l q, w = l ++ z ++ q → c l.length = c (l.length + z.length)) ∧
      ∀ l x q, w = l ++ x ++ q →
        let u := r * (1 + x.length) + 1
        g (if d then u else 1) <:+ l → g (if d then 1 else u) <+: q →
        (c l.length = c (l.length + x.length) ↔ S x)) ∧
    (∀ x, P o x o → S x → U x) ∧
    ((∀ l q n k, S (l ++ g (n+1) ++ q) ↔ S (l ++ g (k+1) ++ q)) ∨
      ∀ x, P o x o → U x → S x)

private def answer (I : EdgeWord) (P : Paths) (R : Rules) : Prop :=
  ∃ o z, P o z o ∧ z ≠ [] ∧
    ((∃ i ∈ I, ∃ N, ∀ A B x y, related R i A → related R i B → contextOf R A x B y →
      onOrbit z x → onOrbit z y → x.length + y.length ≤ N) ∨
      ∀ i ∈ I, tests P R o z (reaches R i))

private lemma signed_period (oracle : OMA.R_primitive_words_not_cf_R2.H2)
    (g : raw V E I s t a b h P R) (pers : persistent I P R) :
    ∃ o z, P o z o ∧ z ≠ [] ∧ ∀ i ∈ I, tests P R o z (reaches R i) := by
  obtain ⟨J,ok,toJ,fromJ⟩ := prepare g
  have res : answer J P R := oracle V E J s t a b h P R ok
  obtain ⟨o,z,loop,nz,short | allTests⟩ := res
  · obtain ⟨j,hj,N,bound⟩ := short
    obtain ⟨i,hi,rel⟩ := fromJ j hj
    obtain ⟨A,B,x,y,ha,hb,c,hx,hy,big⟩ := pers o z loop nz i hi N
    have rev : related R j i := ⟨rel.2,rel.1⟩
    exact (Nat.not_le_of_gt big
      (bound A B x y (across rev ha) (across rev hb) c hx hy)).elim
  · refine ⟨o,z,loop,nz,?_⟩
    intro i hi
    obtain ⟨j,hj,rel⟩ := toJ i hi
    have eq : reaches R i = reaches R j := by
      funext k
      exact propext ⟨fun hk => below rel.2 hk, fun hk => below rel.1 hk⟩
    rw [eq]
    exact allTests j hj

/- The positive closure uses a nonempty list of factors. -/

private def powerFree (Y : Language Bool) : Prop :=
  ∀ w ∈ Y, ∀ u k, 2 ≤ k → w ≠ (List.replicate k u).flatten

private def blocks (u v w : List Bool) : Prop :=
  ∃ l : List (List Bool), l ≠ [] ∧ (∀ x ∈ l, x = u ∨ x = v) ∧ w = l.flatten

private def avoids (Y : Language Bool) (u v : List Bool) : Prop :=
  ∀ w, blocks u v w → w ∉ Y

private lemma avoidance (normal : H1) (minimal : H2) (restrict : H3)
    (oracle : OMA.R_primitive_words_not_cf_R2.H2)
    (Y : Language Bool) (cf : Y.IsContextFree) (free : powerFree Y) :
    ∃ u v : List Bool, u.length = v.length ∧ u ≠ v ∧ avoids Y u v := by
  classical
  obtain ⟨G,shape,arms,lang⟩ := normal Y cf
  have clean : powerFree G.language :=
    fun w hw => free w ((lang w).mp hw).1
  by_contra no
  have dense : ∀ u v : List Bool, u.length = v.length → u ≠ v →
      ∃ l : List (List Bool), l ≠ [] ∧ (∀ x ∈ l, x = u ∨ x = v) ∧ l.flatten ∈ G.language := by
    intro u v len diff
    by_contra miss
    apply no
    refine ⟨u,v,len,diff,?_⟩
    rintro w ⟨l,ne,lettersIn,rfl⟩ hw
    have nonempty : l.flatten ≠ [] := free _ hw [] 2 (by decide)
    exact miss ⟨l,ne,lettersIn,(lang _).mpr ⟨hw,nonempty⟩⟩
  obtain ⟨V',E',I',s',t',a',b',h',P',R',g,pers,stuck⟩ :=
    minimal G shape arms clean dense
  have input : raw V' E' I' s' t' a' b' h' P' R' := g
  have period := signed_period oracle input pers
  exact stuck (restrict V' E' I' s' t' a' b' h' P' R' g period)

private lemma singleton_blocks (w : List Bool) (hw : w ≠ []) :
    blocks [false] [true] w := by
  refine ⟨w.map (fun b => [b]), by simp [hw], ?_, ?_⟩
  · intro x hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    cases b <;> simp
  · clear hw
    induction w with
    | nil => rfl
    | cons b w ih => exact congrArg (List.cons b) ih

private lemma refinement (Y : Language Bool)
    (av : ∃ u v : List Bool, u.length = v.length ∧ u ≠ v ∧ avoids Y u v) :
    ∃ u v : List Bool, blocks [false] [true] u ∧ blocks [false] [true] v ∧
      u.length = v.length ∧ u ≠ v ∧ avoids Y u v := by
  obtain ⟨u,v,len,diff,avoid⟩ := av
  have hu : u ≠ [] := by
    intro eu
    subst u
    cases v <;> simp_all
  have hv : v ≠ [] := by
    intro ev
    subst v
    cases u <;> simp_all
  exact ⟨u,v,singleton_blocks u hu,singleton_blocks v hv,len,diff,avoid⟩

private def Bad : Prop :=
  ∃ Y : Language Bool, Y.IsContextFree ∧ powerFree Y ∧
    ∀ u v : List Bool, u.length = v.length → u ≠ v → u ++ u ++ v ∈ Y

private lemma exclude_bad (normal : H1) (minimal : H2) (restrict : H3)
    (oracle : OMA.R_primitive_words_not_cf_R2.H2) : ¬ Bad := by
  rintro ⟨Y,cf,free,contains⟩
  obtain ⟨u,v,_,_,len,diff,avoid⟩ :=
    refinement Y (avoidance normal minimal restrict oracle Y cf free)
  have member : blocks u v (u ++ u ++ v) := by
    refine ⟨[u,u,v], by simp, ?_, by simp [List.append_assoc]⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact hx.elim Or.inl id
  exact avoid _ member (contains u v len diff)

/- Only this final logical conversion uses the target. The graph witness
in the parent is independent of the language, even in the reverse direction. -/

private def failure : Prop :=
  ∃ (V E I : EdgeWord) (s t a b : ℕ → ℕ) (h : ℕ → Bool) (P : Paths) (R : Rules),
    ready V E I s t a b h P R ∧ ¬ answer I P R

private lemma failure_iff : failure ↔ ¬ OMA.R_primitive_words_not_cf_R2.H2 := by
  constructor
  · rintro ⟨v,e,i,s₀,t₀,a₀,b₀,h₀,p,r,ok,miss⟩ oracle
    exact miss (oracle v e i s₀ t₀ a₀ b₀ h₀ p r ok)
  · intro neg
    by_contra none
    apply neg
    change ∀ (V E I : EdgeWord) (s t a b : ℕ → ℕ) (h : ℕ → Bool) (P : Paths) (R : Rules),
      ready V E I s t a b h P R → answer I P R
    intro v e i s₀ t₀ a₀ b₀ h₀ p r ok
    by_contra miss
    exact none ⟨v,e,i,s₀,t₀,a₀,b₀,h₀,p,r,ok,miss⟩

private lemma reduction_iff : OMA.R_primitive_words_not_cf_R2.H1 ↔
    (OMA.R_primitive_words_not_cf_R2.H2 → ¬ Bad) := by
  constructor
  · rintro target oracle ⟨Y,cf,free,contains⟩
    exact failure_iff.mp (target Y cf free contains) oracle
  · intro prevent Y cf free contains
    have neg : ¬ OMA.R_primitive_words_not_cf_R2.H2 :=
      fun oracle => prevent oracle ⟨Y,cf,free,contains⟩
    exact failure_iff.mpr neg

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_primitive_words_not_cf_R2.H1 := by
  intro normal minimal restrict
  exact reduction_iff.mpr (exclude_bad normal minimal restrict)

end OMA.R_primitive_words_not_cf_R2_H1_R1
