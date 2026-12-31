import OMAReductions.R_primitive_words_not_cf_R2
import Mathlib

-- Credit: @Qwert-ly
/-
Ryuya Hora, The primitive word conjecture, 28 December 2026,
https://hexagonmath.org/2612.10507v1, CC BY 4.0, JSPS KAKENHI JP26K24500.
This reduction uses the distinction between the two tests in Appendix G.2.
It replaces the marked subtree bound by a finite colouring of prefixes.

H1 is a parse tree question alone. Along a tall branch one seeks a repeated
variable with the same two boundary colours. No condition on returns is
needed for this step.

H2 is the persistent case of period selection. The obstruction B asks for
one return and one filling whose two arms can be repeated independently
in the periodic text. Only equal repetition counts need be grammatical.
Components covered by the parity test need no further data.
The test and even the choice of the stability alternative are local to
one finite host word. All constraints on the test involve its factors.

The distinction matters for phase dependent grammars. A change of phase
can reverse the drift of a periodic tail. In that case even a two colour
test can carry information lost by bounding just the pure arms.
-/

namespace OMA.R_primitive_words_not_cf_R2_H2_R1

def H1 : Prop :=
let W:=List ℕ
∀R:List (ℕ×List (ℕ⊕ℕ)),
let D:=Relation.ReflTransGen (fun x y=>∃ l r A w,(A,w)∈R∧x=l++[.inl A]++r∧y=l++w++r)
let m (x:W):=x.map (@Sum.inr ℕ ℕ)
let K A x:=D [.inl A] (m x)
let C A x B y:=D [.inl A] (m x++[.inl B]++m y)
(∀A w,(A,w)∈R→(∃e,w=[.inr e])∨∃B H,w=[.inl B,.inl H])→
∀(σ:Type) [Finite σ],∃N:ℕ,∀(A:ℕ)(y:W),K A y→N<y.length→∀c:W→σ,
∃B l u w v r,C A l B r∧C B u B v∧K B w∧0<u.length+v.length∧
y=l++u++w++v++r∧c l=c (l++u)∧c (l++u++w)=c (l++u++w++v)

def H2 : Prop :=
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
(∀A x y,C A x A y→0<x.length+y.length→0<x.length∧0<y.length)∧
(∀A x,K A x→P (a A) x (b A))∧
(∀A x B y,C A x B y→(∃w,K B w)→P (a A) x (a B)∧P (b B) y (b A))∧
∀i∈I,(∃x y,C i x i y∧0<x.length+y.length)∧(∀j,T i j→i≤j)∧
(∀j,L i j→(∃x y,C j x j y∧0<x.length+y.length)→L j i)∧
(∃A B H,T i A∧T i B∧T i H∧F A B H)∧
(∃A x y,T i A∧C A x A y∧¬∃u v w,C A u A v∧K A w∧K A (x++u++w)))→
(∀o z,P o z o→z≠[]→∀i∈I,
let O x:=∃n,x<:+:f z n
∀N:ℕ,∃A B x y,T i A∧T i B∧C A x B y∧O x∧O y∧N<x.length+y.length)→
∃o z,P o z o∧z≠[]∧
let g:=f z
∀i∈I,
let B x:=∃A u v w,L i A∧C A u A v∧0<u.length+v.length∧K A w∧
∀n m,∃j k,f u n++w++f v m<:+:g j++x++g k
¬B []∧(¬(z.length%2=0∧∀x,P o x o→x.length%2=0→¬B x)→
∃(d:Bool)(r h:ℕ),∀w:W,∃(S:W→Prop)(c:ℕ→Fin h),
((∀l q,w=l++z++q→c l.length=c (l.length+z.length))∧
∀l x q,w=l++x++q→
let u:=r*(1+x.length)+1
g (if d then u else 1)<:+l→ g (if d then 1 else u)<+:q→
(c l.length=c (l.length+x.length)↔S x))∧
(∀x,x<:+:w→P o x o→S x→¬B x)∧
((∀l q n k,l++g (n+1)++q<:+:w→l++g (k+1)++q<:+:w→(S (l++g (n+1)++q)↔S (l++g (k+1)++q)))∨∀x,x<:+:w→P o x o→¬B x→S x))


section Helpers

private abbrev EdgeWord := List ℕ
private abbrev Rules := List (ℕ × List (ℕ ⊕ ℕ))

private def turn (z : EdgeWord) (n : ℕ) : EdgeWord := (List.replicate n z).flatten

private lemma turn_succ (z : EdgeWord) (n : ℕ) :
    turn z (n+1) = z ++ turn z n := by
  simp [turn, List.replicate_succ]

private lemma turn_add (z : EdgeWord) (n m : ℕ) :
    turn z (n+m) = turn z n ++ turn z m := by
  simp only [turn, List.replicate_add, List.flatten_append]

private lemma turn_last (z : EdgeWord) (n : ℕ) :
    turn z (n+1) = turn z n ++ z := by
  rw [turn_add]
  simp [turn]

/- A cut in a text has a finite description if its two sides can
be checked independently after guessing one of finitely many indices. -/
private def Boxes (P : EdgeWord → Prop) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (L R : ι → EdgeWord → Prop),
    ∀ a b, P (a ++ b) ↔ ∃ i, L i a ∧ R i b

private def cat (P Q : EdgeWord → Prop) (x : EdgeWord) : Prop :=
  ∃ u v, x = u ++ v ∧ P u ∧ Q v

private lemma boxes_cat {P Q : EdgeWord → Prop} (hp : Boxes P) (hq : Boxes Q) :
    Boxes (cat P Q) := by
  obtain ⟨ι, fi, L, R, p⟩ := hp
  obtain ⟨κ, fk, M, N, q⟩ := hq
  let : Finite ι := fi
  let : Finite κ := fk
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim L (fun j => cat P (M j)),
    Sum.elim (fun i => cat (R i) Q) N, ?_⟩
  intro a b
  constructor
  · rintro ⟨u, v, e, hu, hv⟩
    rcases List.append_eq_append_iff.mp e with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
    · obtain ⟨i, ha, ht⟩ := (p a t).mp hu
      exact ⟨.inl i, ha, t, v, rfl, ht, hv⟩
    · obtain ⟨j, ht, hb⟩ := (q t b).mp hv
      exact ⟨.inr j, ⟨u, t, rfl, hu, ht⟩, hb⟩
  · rintro ⟨i | j, ha, hb⟩
    · change cat (R i) Q b at hb
      obtain ⟨t, v, rfl, ht, hv⟩ := hb
      exact ⟨a ++ t, v, (List.append_assoc _ _ _).symm, (p a t).mpr ⟨i, ha, ht⟩, hv⟩
    · change cat P (M j) a at ha
      obtain ⟨u, t, rfl, hu, ht⟩ := ha
      exact ⟨u, t ++ b, List.append_assoc _ _ _, hu, (q t b).mpr ⟨j, ht, hb⟩⟩

private lemma boxes_word (z : EdgeWord) : Boxes (fun w => w = z) := by
  refine ⟨Fin (z.length+1), inferInstance,
    fun i a => a = z.take i.val, fun i b => b = z.drop i.val, ?_⟩
  intro a b
  constructor
  · intro e
    subst z
    refine ⟨⟨a.length, by rw [List.length_append]; omega⟩, ?_, ?_⟩
    · exact List.take_left.symm
    · exact List.drop_left.symm
  · rintro ⟨i, rfl, rfl⟩
    exact List.take_append_drop _ _

private def orbit (z w : EdgeWord) : Prop := ∃ n, w = turn z n

private lemma orbit_cut (z : EdgeWord) (n : ℕ) (a b : EdgeWord) (e : a ++ b = turn z n) :
    (a = [] ∧ b = []) ∨
    ∃ l r j k, l ++ r = z ∧ a = turn z j ++ l ∧ b = r ++ turn z k := by
  induction n generalizing a b with
  | zero =>
    left
    simpa [turn] using e
  | succ n ih =>
    rw [turn_succ] at e
    rcases List.append_eq_append_iff.mp e with ⟨t, ht, hb⟩ | ⟨t, ha, ht⟩
    · exact Or.inr ⟨a, t, 0, n, ht.symm, rfl, hb⟩
    · rcases ih t b ht.symm with ⟨rfl, rfl⟩ | ⟨l, r, j, k, hl, he, hb⟩
      · exact Or.inr ⟨z, [], 0, 0, by simp, by simpa [turn] using ha, rfl⟩
      · exact Or.inr ⟨l, r, j+1, k, hl, by rw [ha, he, turn_succ, List.append_assoc], hb⟩

private lemma boxes_orbit (z : EdgeWord) : Boxes (orbit z) := by
  obtain ⟨ι, fi, L, R, h⟩ := boxes_word z
  let : Finite ι := fi
  let left : Option ι → EdgeWord → Prop
    | none => fun a => a = []
    | some i => fun a => ∃ j l, a = turn z j ++ l ∧ L i l
  let right : Option ι → EdgeWord → Prop
    | none => fun b => b = []
    | some i => fun b => ∃ r k, b = r ++ turn z k ∧ R i r
  refine ⟨Option ι, inferInstance, left, right, ?_⟩
  intro a b
  constructor
  · rintro ⟨n, e⟩
    rcases orbit_cut z n a b e with h0 | ⟨l, r, j, k, hl, ha, hb⟩
    · exact ⟨none, h0⟩
    · obtain ⟨i, il, ir⟩ := (h l r).mp hl
      exact ⟨some i, ⟨j, l, ha, il⟩, r, k, hb, ir⟩
  · rintro ⟨i, ha, hb⟩
    cases i with
    | none =>
      change a = [] at ha
      change b = [] at hb
      exact ⟨0, by simp [ha, hb, turn]⟩
    | some i =>
      change ∃ j l, a = turn z j ++ l ∧ L i l at ha
      change ∃ r k, b = r ++ turn z k ∧ R i r at hb
      obtain ⟨j, l, rfl, il⟩ := ha
      obtain ⟨r, k, rfl, ir⟩ := hb
      have e : l ++ r = z := (h l r).mpr ⟨i, il, ir⟩
      refine ⟨j + (k+1), ?_⟩
      rw [turn_add, turn_succ, List.append_assoc, ← List.append_assoc l, e]

private def textAt (z x : EdgeWord) := cat (cat (orbit z) (fun w => w = x)) (orbit z)

private lemma mem_textAt {z x y : EdgeWord} :
    textAt z x y ↔ ∃ j k, y = turn z j ++ x ++ turn z k := by
  constructor
  · rintro ⟨u, v, rfl, ⟨a, b, rfl, ⟨j, rfl⟩, rfl⟩, ⟨k, rfl⟩⟩
    exact ⟨j, k, rfl⟩
  · rintro ⟨j, k, rfl⟩
    exact ⟨turn z j ++ x, turn z k, rfl, ⟨turn z j, x, rfl, ⟨j, rfl⟩, rfl⟩, ⟨k, rfl⟩⟩

private lemma colour_prefix (P : EdgeWord → Prop) (hp : Boxes P) :
    ∃ (σ : Type) (_ : Finite σ) (c : EdgeWord → σ),
      ∀ a b, c a = c b → ∀ t, P (a ++ t) ↔ P (b ++ t) := by
  classical
  obtain ⟨ι, fi, L, R, h⟩ := hp
  let : Finite ι := fi
  let c (a : EdgeWord) : Set ι := {i | L i a}
  refine ⟨Set ι, inferInstance, c, ?_⟩
  intro a b e t
  rw [h, h]
  change (∃ i, i ∈ c a ∧ R i t) ↔ ∃ i, i ∈ c b ∧ R i t
  rw [e]

private lemma repeat_cut {P : EdgeWord → Prop} {a u : EdgeWord}
    (he : ∀ t, P (a ++ t) ↔ P (a ++ u ++ t)) (n : ℕ) (t : EdgeWord) :
    P (a ++ turn u n ++ t) ↔ P (a ++ u ++ t) := by
  induction n with
  | zero => simpa [turn] using he t
  | succ n ih =>
    rw [turn_succ, ← List.append_assoc a u, List.append_assoc (a ++ u),
      ← he, ← List.append_assoc a]
    exact ih

/- Put the grammar back into the cut argument. -/
private abbrev Symbols := List (ℕ ⊕ ℕ)

private def step (R : Rules) (x y : Symbols) : Prop :=
  ∃ l r A w, (A,w) ∈ R ∧ x = l ++ [.inl A] ++ r ∧ y = l ++ w ++ r

private abbrev derives (R : Rules) := Relation.ReflTransGen (step R)

private def terminals (x : EdgeWord) : Symbols := x.map (@Sum.inr ℕ ℕ)

private abbrev complete (R : Rules) (A : ℕ) (x : EdgeWord) : Prop :=
  derives R [.inl A] (terminals x)

private abbrev arm (R : Rules) (A : ℕ) (x : EdgeWord) (B : ℕ) (y : EdgeWord) : Prop :=
  derives R [.inl A] (terminals x ++ [.inl B] ++ terminals y)

private def below (R : Rules) (A B : ℕ) : Prop := ∃ x y, arm R A x B y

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

private lemma descend {R : Rules} {i A B : ℕ} {l r : EdgeWord}
    (hi : below R i A) (h : arm R A l B r) : below R i B := by
  obtain ⟨p, q, hp⟩ := hi
  refine ⟨p ++ l, r ++ q, ?_⟩
  have hd := Relation.ReflTransGen.trans hp (frame h (terminals p) (terminals q))
  simpa only [arm, terminals, List.map_append, List.append_assoc] using hd

private lemma plug {R : Rules} {A : ℕ} {u v w : EdgeWord}
    (h : arm R A u A v) (hw : complete R A w) : complete R A (u ++ w ++ v) := by
  have hd := Relation.ReflTransGen.trans h (frame hw (terminals u) (terminals v))
  simpa only [complete, terminals, List.map_append] using hd

private lemma iterate_arm {R : Rules} {A : ℕ} {u v w : EdgeWord}
    (h : arm R A u A v) (hw : complete R A w) (n : ℕ) :
    complete R A (turn u n ++ w ++ turn v n) := by
  induction n with
  | zero => simpa [turn] using hw
  | succ n ih =>
    rw [turn_succ u, turn_last v]
    simpa only [List.append_assoc] using plug h ih

private def pump (R : Rules) (i : ℕ) (z x : EdgeWord) : Prop :=
  ∃ A u v w, below R i A ∧ arm R A u A v ∧ 0 < u.length + v.length ∧ complete R A w ∧
    ∀ n m, ∃ j k, turn u n ++ w ++ turn v m <:+: turn z j ++ x ++ turn z k

private def bounded (R : Rules) (i : ℕ) (z x : EdgeWord) : Prop :=
  ∃ N, ∀ A w j k, below R i A → complete R A w →
    w <:+: turn z j ++ x ++ turn z k → w.length ≤ N

private lemma diagonal_growth (u v w : EdgeWord) (hp : 0 < u.length + v.length) (n : ℕ) :
    n ≤ (turn u n ++ w ++ turn v n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [turn_succ u, turn_succ v]
    simp only [List.length_append] at ih ⊢
    omega

private lemma exclude_pump {R : Rules} {i : ℕ} {z x : EdgeWord}
    (b : bounded R i z x) : ¬ pump R i z x := by
  obtain ⟨N, hb⟩ := b
  rintro ⟨A, u, v, w, hi, ha, hpos, hw, hall⟩
  obtain ⟨j, k, he⟩ := hall (N+1) (N+1)
  exact Nat.not_succ_le_self N
    ((diagonal_growth u v w hpos (N+1)).trans (hb A _ j k hi (iterate_arm ha hw _) he))

/- Two equalities of prefix colours allow independent changes in the two
arms. Change the right one first so that the left cut remains fixed. -/
private lemma vary_arms {P : EdgeWord → Prop} {σ : Type} {c : EdgeWord → σ}
    (hc : ∀ a b, c a = c b → ∀ t, P (a ++ t) ↔ P (b ++ t))
    {p u w v q : EdgeWord} (hy : P (p ++ u ++ w ++ v ++ q))
    (hl : c p = c (p ++ u)) (hr : c (p ++ u ++ w) = c (p ++ u ++ w ++ v))
    (n m : ℕ) : P (p ++ (turn u n ++ w ++ turn v m) ++ q) := by
  have hright := (repeat_cut (hc _ _ hr) m q).mpr hy
  have hleft := repeat_cut (hc _ _ hl) n (w ++ turn v m ++ q)
  simp only [List.append_assoc] at hright hleft ⊢
  exact hleft.mpr hright

private lemma bound_of_exclusion (hp : H1) {R : Rules} (hn : normal R)
    (i : ℕ) (z x : EdgeWord) (no : ¬ pump R i z x) : bounded R i z x := by
  have bx : Boxes (textAt z x) :=
    boxes_cat (boxes_cat (boxes_orbit z) (boxes_word x)) (boxes_orbit z)
  obtain ⟨σ, fs, c, hc⟩ := colour_prefix _ bx
  obtain ⟨N, large⟩ := @hp R hn σ fs
  refine ⟨N, ?_⟩
  intro A y j k hi hy hsub
  apply le_of_not_gt
  intro hlen
  obtain ⟨a, b, he⟩ := hsub
  obtain ⟨B, l, u, w, v, r, hctx, ha, hw, hpos, ey, hl, hr⟩ :=
    large A y hy hlen (fun t => c (a ++ t))
  apply no
  refine ⟨B, u, v, w, descend hi hctx, ha, hpos, hw, ?_⟩
  intro n m
  have hy' : textAt z x (a ++ y ++ b) := mem_textAt.mpr ⟨j, k, he⟩
  rw [ey] at hy'
  have ht : textAt z x (a ++ l ++ u ++ w ++ v ++ (r ++ b)) := by
    simpa only [List.append_assoc] using hy'
  have hh := vary_arms hc ht (by simpa only [List.append_assoc] using hl)
    (by simpa only [List.append_assoc] using hr) n m
  obtain ⟨j', k', eq⟩ := mem_textAt.mp hh
  exact ⟨j', k', a ++ l, r ++ b, eq⟩

/- Passing from finite hosts to a single test. The same ultrafilter
selects the values of the test and the stability alternative. Colours
at cuts are taken after translating the origin of the smaller word. -/
open Filter

private lemma host_filter : ∃ F : Ultrafilter EdgeWord, ∀ x : EdgeWord, ∀ᶠ w in F, x <:+: w := by
  classical
  let G := Ultrafilter.of (atTop : Filter (Finset EdgeWord))
  let host (s : Finset EdgeWord) := s.toList.flatten
  refine ⟨G.map host, ?_⟩
  intro x
  change ∀ᶠ s in G, x <:+: host s
  have he : ∀ᶠ s in G, ({x} : Finset EdgeWord) ≤ s :=
    (eventually_ge_atTop ({x} : Finset EdgeWord)).filter_mono (Ultrafilter.of_le _)
  apply he.mono
  intro s hs
  have hxs : x ∈ s := Finset.singleton_subset_iff.mp hs
  exact List.infix_of_mem_flatten (Finset.mem_toList.mpr hxs)

private def checks (z : EdgeWord) (d : Bool) (r h : ℕ) (w : EdgeWord) (S : EdgeWord → Prop)
    (c : ℕ → Fin h) : Prop :=
  (∀ l q, w = l ++ z ++ q → c l.length = c (l.length + z.length)) ∧
  ∀ l x q, w = l ++ x ++ q →
    turn z (if d then r * (1 + x.length) + 1 else 1) <:+ l →
    turn z (if d then 1 else r * (1 + x.length) + 1) <+: q →
    (c l.length = c (l.length + x.length) ↔ S x)

private lemma restrict_checks {z : EdgeWord} {d : Bool} {r h : ℕ} {w : EdgeWord} {S : EdgeWord → Prop}
    {c : ℕ → Fin h} (hc : checks z d r h w S c) {v : EdgeWord} (hv : v <:+: w) :
    ∃ b, checks z d r h v S b := by
  obtain ⟨a, b, rfl⟩ := hv
  refine ⟨fun i => c (a.length + i), ?_, ?_⟩
  · intro l q e
    have he := hc.1 (a ++ l) (q ++ b) (by rw [e]; simp only [List.append_assoc])
    simpa only [List.length_append, Nat.add_assoc] using he
  · intro l x q e hl hr
    have he := hc.2 (a ++ l) x (q ++ b) (by rw [e]; simp only [List.append_assoc])
      (hl.trans (List.suffix_append a l)) (hr.trans (List.prefix_append q b))
    simpa only [List.length_append, Nat.add_assoc] using he

private lemma limit_iff {F : Ultrafilter EdgeWord} {p q : EdgeWord → Prop}
    (he : ∀ᶠ w in F, p w ↔ q w) :
    (∀ᶠ w in F, p w) ↔ ∀ᶠ w in F, q w :=
  ⟨fun hp => (he.and hp).mono fun _ h => h.1.mp h.2,
   fun hq => (he.and hq).mono fun _ h => h.1.mpr h.2⟩

private lemma limit_checks {z : EdgeWord} {d : Bool} {r h : ℕ}
    (F : Ultrafilter EdgeWord) (big : ∀ x : EdgeWord, ∀ᶠ w in F, x <:+: w)
    (S : EdgeWord → EdgeWord → Prop) (hc : ∀ w, ∃ c, checks z d r h w (S w) c) (v : EdgeWord) :
    ∃ c, checks z d r h v (fun x => ∀ᶠ w in F, S w x) c := by
  classical
  obtain ⟨c₀, _⟩ := hc v
  have one (w : EdgeWord) : ∃ c, v <:+: w → checks z d r h v (S w) c := by
    by_cases hw : v <:+: w
    · obtain ⟨c, hcw⟩ := hc w
      obtain ⟨b, hb⟩ := restrict_checks hcw hw
      exact ⟨b, fun _ => hb⟩
    · exact ⟨c₀, fun h' => (hw h').elim⟩
  choose b hb using one
  have good : ∀ᶠ w in F, checks z d r h v (S w) (b w) :=
    (big v).mono fun w hw => hb w hw
  have pick (i : ℕ) : ∃ a : Fin h, ∀ᶠ w in F, b w i = a := by
    apply (Ultrafilter.eventually_exists_iff (f := F)
      (P := fun a w => b w i = a)).mp
    exact Eventually.of_forall fun w => ⟨b w i, rfl⟩
  choose c hlim using pick
  have compare (i j : ℕ) : ∀ᶠ w in F, (c i = c j ↔ b w i = b w j) := by
    apply ((hlim i).and (hlim j)).mono
    intro w hw
    rw [hw.1, hw.2]
  refine ⟨c, ?_, ?_⟩
  · intro l q e
    obtain ⟨w, hbw, heq⟩ := (good.and (compare l.length (l.length + z.length))).exists
    exact heq.mpr (hbw.1 l q e)
  · intro l x q e hl hr
    have eqs : ∀ᶠ w in F, (c l.length = c (l.length + x.length) ↔ S w x) :=
      (good.and (compare l.length (l.length + x.length))).mono fun w hw =>
        hw.2.trans (hw.1.2 l x q e hl hr)
    constructor
    · exact fun heq => eqs.mono fun _ hw => hw.mp heq
    · intro hs
      obtain ⟨w, hw, hx⟩ := (eqs.and hs).exists
      exact hw.mpr hx

private def stableOn (z w : EdgeWord) (S : EdgeWord → Prop) : Prop :=
  ∀ l q n k, l ++ turn z (n+1) ++ q <:+: w → l ++ turn z (k+1) ++ q <:+: w →
    (S (l ++ turn z (n+1) ++ q) ↔ S (l ++ turn z (k+1) ++ q))

private def exactOn (P B : EdgeWord → Prop) (w : EdgeWord) (S : EdgeWord → Prop) : Prop :=
  ∀ x, x <:+: w → P x → ¬ B x → S x

private lemma assemble (z : EdgeWord) (P B U : EdgeWord → Prop)
    (iffU : ∀ x, U x ↔ ¬ B x) (d : Bool) (r h : ℕ)
    (loc : ∀ w, ∃ S c, checks z d r h w S c ∧
      (∀ x, x <:+: w → P x → S x → ¬ B x) ∧
      (stableOn z w S ∨ exactOn P B w S)) :
    ∃ S, (∀ w, ∃ c, checks z d r h w S c) ∧
      (∀ x, P x → S x → U x) ∧
      ((∀ l q n k, S (l ++ turn z (n+1) ++ q) ↔ S (l ++ turn z (k+1) ++ q)) ∨
        ∀ x, P x → U x → S x) := by
  classical
  obtain ⟨F, big⟩ := host_filter
  choose S c hc using loc
  refine ⟨fun x => ∀ᶠ w in F, S w x,
    limit_checks F big S (fun w => ⟨c w, (hc w).1⟩), ?_, ?_⟩
  · intro x hx hs
    obtain ⟨w, hw, hsw⟩ := ((big x).and hs).exists
    exact (iffU x).mpr ((hc w).2.1 x hw hx hsw)
  · have alt : (∀ᶠ w in F, stableOn z w (S w)) ∨ (∀ᶠ w in F, exactOn P B w (S w)) :=
      Ultrafilter.eventually_or.mp (Eventually.of_forall fun w => (hc w).2.2)
    rcases alt with ha | ha
    · left
      intro l q n k
      apply limit_iff
      exact (ha.and ((big (l ++ turn z (n+1) ++ q)).and
        (big (l ++ turn z (k+1) ++ q)))).mono fun w hw => hw.1 l q n k hw.2.1 hw.2.2
    · right
      intro x hx hu
      exact (ha.and (big x)).mono fun w hw => hw.1 x hw.2 hx ((iffU x).mp hu)


/- The even middle test from the phase example. In particular, no
transport construction is needed for a component whose only possible
pumps on loops have odd middles, when the period has even length. -/
private lemma even_turn {z : EdgeWord} (hz : z.length % 2 = 0) (n : ℕ) :
    (turn z n).length % 2 = 0 := by
  induction n with
  | zero => simp [turn]
  | succ n ih =>
    rw [turn_succ, List.length_append]
    omega

private lemma parity_checks {z : EdgeWord} (hz : z.length % 2 = 0) (w : EdgeWord) :
    ∃ c, checks z false 0 2 w (fun x => x.length % 2 = 0) c := by
  let c (i : ℕ) : Fin 2 := ⟨i % 2, Nat.mod_lt _ (by decide)⟩
  have eqc (i j : ℕ) : c i = c (i + j) ↔ j % 2 = 0 := by
    rw [Fin.ext_iff]
    change i % 2 = (i + j) % 2 ↔ j % 2 = 0
    omega
  exact ⟨c, fun l _ _ => (eqc l.length z.length).mpr hz,
    fun l x _ _ _ _ => eqc l.length x.length⟩

private lemma parity_stable {z : EdgeWord} (hz : z.length % 2 = 0)
    (l q : EdgeWord) (n k : ℕ) :
    (l ++ turn z (n+1) ++ q).length % 2 = 0 ↔
    (l ++ turn z (k+1) ++ q).length % 2 = 0 := by
  have hn := even_turn hz (n+1)
  have hk := even_turn hz (k+1)
  simp only [List.length_append]
  omega

private def rare (R : Rules) (i : ℕ) (z : EdgeWord) : Prop :=
  ∃ N, ∀ A B x y, (below R i A ∧ below R A i) → (below R i B ∧ below R B i) →
    arm R A x B y → (∃ n, x <:+: turn z n) → (∃ n, y <:+: turn z n) →
      x.length + y.length ≤ N

private lemma persistent {R : Rules} {i : ℕ} {z : EdgeWord} (h : ¬ rare R i z) (N : ℕ) :
    ∃ A B x y, (below R i A ∧ below R A i) ∧ (below R i B ∧ below R B i) ∧
      arm R A x B y ∧ (∃ n, x <:+: turn z n) ∧ (∃ n, y <:+: turn z n) ∧
      N < x.length + y.length := by
  by_contra no
  apply h
  refine ⟨N, ?_⟩
  intro A B x y hA hB hc hx hy
  exact le_of_not_gt fun hg => no ⟨A, B, x, y, hA, hB, hc, hx, hy, hg⟩

theorem main : H1 → H2 → OMA.R_primitive_words_not_cf_R2.H2 := by
  intro hp hs
  dsimp only [OMA.R_primitive_words_not_cf_R2.H2]
  intro V E I s t a b h P R ok
  by_cases early : ∃ o z, P o z o ∧ z ≠ [] ∧ ∃ i ∈ I, rare R i z
  · obtain ⟨o, z, ho, hz, hr⟩ := early
    exact ⟨o, z, ho, hz, Or.inl hr⟩
  have hn : normal R := fun A w hw => (ok.2.2.2.2.2.1 A w hw).2
  obtain ⟨o, z, ho, hz, family⟩ :=
    hs V E I s t a b h P R ok (fun o z ho hz i hi =>
      persistent (R := R) (i := i) (z := z) (fun hr => early ⟨o, z, ho, hz, i, hi, hr⟩))
  refine ⟨o, z, ho, hz, Or.inr ?_⟩
  intro i hi
  obtain ⟨pureBound, tests⟩ := family i hi
  have eqv (x : EdgeWord) : bounded R i z x ↔ ¬ pump R i z x :=
    ⟨exclude_pump, bound_of_exclusion hp hn i z x⟩
  refine ⟨(eqv []).mpr pureBound, ?_⟩
  by_cases parity : z.length % 2 = 0 ∧
      ∀ x, P o x o → x.length % 2 = 0 → ¬ pump R i z x
  · exact ⟨fun x => x.length % 2 = 0, false, 0, 2, parity_checks parity.1,
      fun x hx he => (eqv x).mpr (parity.2 x hx he), Or.inl (parity_stable parity.1)⟩
  obtain ⟨d, r, k, loc⟩ := tests parity
  obtain ⟨S, colours, sound, alt⟩ :=
    assemble z (fun x => P o x o) (pump R i z) (bounded R i z) eqv d r k loc
  exact ⟨S, d, r, k, colours, sound, alt⟩

end Helpers

end OMA.R_primitive_words_not_cf_R2_H2_R1
