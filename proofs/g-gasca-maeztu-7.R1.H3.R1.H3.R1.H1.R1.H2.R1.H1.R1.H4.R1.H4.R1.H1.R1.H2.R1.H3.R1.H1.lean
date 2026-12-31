import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
# Disconnected degree-seven matchings with a three-row block

The original problem is by @thatoneguy006.

Order both blocks on the row and column axes and rank the seven sums,
keeping a possible repeated level. The distinct restrictions on the
four-row block give a clique of at least five vertices. Incidence and
compatibility masks certify the list of allowed large blocks. Their
complements determine the levels available on the three remaining rows.
Each compatible completion with distinct matchings must occur among
3,374 ordered tables.

The orbit calculation relabels the rows, columns, levels and matchings
to one of 1,510 representatives. A projected class is a set of cells
of one specified value. Such a class meets all but one matching and
can meet at most one matching more than once. Enumerate the possibilities
for six disjoint classes, retaining all cells shared by two matchings.
The last checks propagate forced differences until two distinct values
coincide. All finite checks are proved by kernel reduction.

Leaf `H1` of `g-gasca-maeztu-7.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H3.R1` (`|image large| = 5`, `Injective U`).
-/

section
namespace J
open Finset Function
open scoped Classical

structure Match (P S : Fin 6 → Equiv.Perm (Fin 7)) (X Y Z W : Fin 7 → ℚ)
    (c : Fin 6 → ℚ) : Prop where
  add : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)
  dual : ∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i)
  xi : Injective X
  yi : Injective Y
  zi : Injective Z
  wi : Injective W
  diff : Injective (fun i => X i - Z i)
  sz : 6 ≤ (univ.image fun i => X i + Y i).card
  ci : Injective c
  cover : ∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h
  apart :
    let u := fun h i => Z i + Y (P h i)
    ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False

theorem cut_total {T : Finset (Fin 7)} {p : Equiv.Perm (Fin 7)} (Y : Fin 7 → ℚ)
    (st : ∀ l, p l ∈ T ↔ l ∈ T) :
    (∑ l ∈ T, Y (p l)) = ∑ l ∈ T, Y l := by
  have im : T.image p = T := by
    ext l
    constructor
    · intro ht
      obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
      exact (st m).mpr hm
    · intro hl
      exact mem_image.mpr ⟨p.symm l,(st _).mp (by rwa [Equiv.apply_symm_apply]),
        p.apply_symm_apply l⟩
  have a := sum_image (f := Y) (show Set.InjOn p ↑T from p.injective.injOn)
  rw [im] at a
  exact a.symm

end J
end

section
namespace J.Projection
open Function
open scoped Classical

abbrev H := Fin 6
abbrev I := Fin 7
end J.Projection
end

section
namespace J.Cut
open Finset Function Projection
abbrev Fam := H → Equiv.Perm I
abbrev Seq := I → ℚ
def stable (S : Fam) (T : Finset I) : Prop := ∀ h i, S h i ∈ T ↔ i ∈ T
end J.Cut
end

section
namespace J.Cut.Exchange
open Finset Function Projection
open scoped Classical
def Collision (f : Seq) := ∃ i j, i ≠ j ∧ f i = f j

theorem collision_iff {f : Seq} : Collision f ↔ ¬Injective f := by
  constructor
  · rintro ⟨i,j,ne,e⟩ h
    exact ne (h e)
  · intro h
    by_contra n
    exact h fun i j e => Classical.byContradiction fun ne => n ⟨i,j,ne,e⟩

end J.Cut.Exchange
end

section
namespace J.Cut.Marked
open Finset Function Projection
open scoped Classical

variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ}

abbrev Picks := H → H → I
theorem choose_marks (m : Match P S X Y Z W c) :
    ∃ d : Picks, (∀ h, d h h = 0) ∧ (∀ h, Set.InjOn (d h) ↑(univ.erase h)) ∧
      ∀ h j, j ≠ h → Z (d h j) + Y (P h (d h j)) = c j := by
  have ex (h j : H) : ∃ i : I, (h = j → i = 0) ∧ (j ≠ h → Z i + Y (P h i) = c j) := by
    by_cases e : j = h
    · exact ⟨0,fun _ => rfl,fun ne => (ne e).elim⟩
    obtain ⟨i,hi⟩ := (m.cover h j).mpr e
    exact ⟨i,fun v => (e v.symm).elim,fun _ => hi⟩
  choose d z fit using ex
  refine ⟨d,fun h => z h h rfl,?_,fit⟩
  intro h i hi j hj eq
  apply m.ci
  rw [← fit h i (mem_erase.mp hi).1,← fit h j (mem_erase.mp hj).1,eq]

def marked_at (d : Picks) (h : H) (i : I) : Prop := ∃ j, j ≠ h ∧ d h j = i

/- Cheap combinatorial tests before constructing the linear system. -/
def placement (P S : Fam) (d : Picks) : Prop :=
  (∀ h, d h h = 0) ∧
  (∀ h, Set.InjOn (d h) ↑(univ.erase h)) ∧
  (∀ h k j, j ≠ h → j ≠ k →
    (d h j = d k j ↔ P h (d h j) = P k (d k j)) ∧
    (S h (d h j) = S k (d k j) → d h j = d k j)) ∧
  (∀ h k i, h ≠ k → P h i = P k i → marked_at d h i ∨ marked_at d k i) ∧
  (∀ h k i j l, j ≠ h → l ≠ k → d h j = i → d k l = i → P h i = P k i → j = l)

theorem placements (m : Match P S X Y Z W c) (d : Picks)
    (diag : ∀ h, d h h = 0) (inj : ∀ h, Set.InjOn (d h) ↑(univ.erase h))
    (fit : ∀ h j, j ≠ h → Z (d h j) + Y (P h (d h j)) = c j) :
    placement P S d := by
  refine ⟨diag,inj,?_,?_,?_⟩
  · intro h k j jh jk
    have e := (fit h j jh).trans (fit k j jk).symm
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro v
      exact m.yi (add_left_cancel ((congrArg (fun a => Z a + Y (P h (d h j))) v.symm).trans e))
    · intro v
      rw [v] at e
      exact m.zi (add_right_cancel e)
    · intro v
      have w := m.add h (d h j)
      rw [v,← m.add k (d k j)] at w
      apply m.diff
      dsimp only
      linarith only [e,w]
  · intro h k i ne same
    have eq : Z i + Y (P k i) = Z i + Y (P h i) := by rw [same]
    by_contra! no
    have bad (g) (n : ¬marked_at d g i) (e : Z i + Y (P g i) = Z i + Y (P h i)) :
        (∀ j, c j ≠ Z i + Y (P h i)) ∨
        ∃ a b, a ≠ b ∧ Z a + Y (P g a) = Z i + Y (P h i) ∧
          Z b + Y (P g b) = Z i + Y (P h i) := by
      by_cases miss : ∀ j, c j ≠ Z i + Y (P h i)
      · exact .inl miss
      push Not at miss
      obtain ⟨j,hj⟩ := miss
      have ng := (m.cover g j).mp ⟨i,e.trans hj.symm⟩
      exact .inr ⟨d g j,i,fun w => n ⟨j,ng,w⟩,(fit g j ng).trans hj,e⟩
    exact m.apart h k ne i (bad h no.1 rfl) ⟨i,eq⟩ (bad k no.2 eq)
  intro h k i j l jh lk a b e
  apply m.ci
  rw [← fit h j jh,← fit k l lk,a,b,e]

end J.Cut.Marked
end

section
/- Finite difference certificates for superimposed addition tables.
Each occupied cell stores its symbol, a selected projected label, and a bit
indicating an unrepeated primary symbol. Seven is the absent marker.
A word names two cells and the common coordinate of their addition laws.
This design intentionally needs no division or torsion assumption on the
ambient abelian group. -/
namespace DiffWalk
abbrev Link := Nat × Nat
def d (a i j : Nat) := a * 49 + 7*i + j
def rev (x : Nat) := d (x/49) (x%7) (x/7%7)
def turn (x y : Nat) : Link :=
  (x/7*7+y/7%7, x/49*49+x%7*7+y%7)
def clash (x y : Nat) : Bool :=
  x != y && x/49 == y/49 && (x%7 == y%7 || x/7 == y/7)

/- A+B=C. When a coordinate agrees, the other two differences agree up to sign. -/
def pair (mode A B C a b c x y z : Nat) : Link :=
  if mode == 0 then
    if a == x then (d B b y,d C c z) else (0,0)
  else if mode == 1 then
    if b == y then (d A a x,d C c z) else (0,0)
  else if c == z then (d A a x,d B y b) else (0,0)
def code (m e : Nat) := (m >>> (7*e)) % 128
def tag (m e : Nat) := code m e % 8
def target (m e : Nat) := code m e / 8 % 8
def unique (m e : Nat) := code m e / 64

def base (m t e f : Nat) : Link :=
  let i := e/7
  let j := e%7
  let k := tag m e
  let h := target m e
  let a := f/7
  let b := f%7
  let c := tag m f
  let g := target m f
  if e < 49 ∧ f < 49 ∧ k < 7 ∧ c < 7 then
    if t < 3 then pair t 0 1 4 i j k a b c
    else if t == 11 then
      if k == c && unique m e == 1 && unique m f == 1 then
        (d 2 i a, d 6 b j)
      else (0,0)
    else if h < 6 ∧ g < 6 then
      if t < 6 then pair (t-3) 2 1 5 i j h a b g
      else pair (t-6) 5 3 4 h i k g a c
    else (0,0)
  else (0,0)

def readLink (m w : Nat) : Link :=
  let a := (w - 16)/2
  let p := base m (a%12) (a/12/49) (a/12%49)
  if w%2 == 0 then p else (p.2,p.1)

def step (m w : Nat) (s : List Link) : List Link :=
  match w,s with
  | 1, a::b::r => if b.2 == a.1 then (b.1,a.2)::r else []
  | 2, a::r => if a.1/49 == a.2/49 then turn a.1 a.2::r else []
  | 3, a::r => (a.2,a.1)::r
  | 4, a::r => (rev a.1,rev a.2)::r
  | _, _ => readLink m w :: s

def run (m : Nat) : Nat → Nat → List Link → Bool
  | 0, _, _ => false
  | n+1, w, s =>
    if w == 0 then
      match s with
      | [] => false
      | p::_ => clash p.1 p.2
    else run m n (w >>> 16) (step m (w%65536) s)

def test (m v : Nat) := run m 70 v []

structure Model (m : Nat) (V : Type) where
  val : Nat → V
  law : ∀ t e f, val (base m t e f).1 = val (base m t e f).2
  inv : ∀ i j, val i = val j → val (rev i) = val (rev j)
  rect : ∀ i j, i/49 = j/49 → val i = val j →
    val (turn i j).1 = val (turn i j).2
  sep : ∀ i j, clash i j = true → val i ≠ val j

namespace Model
variable {m : Nat} {V : Type} (a : Model m V)
def Good (p : Link) := a.val p.1 = a.val p.2
def Stack : List Link → Prop
  | [] => True
  | p::r => a.Good p ∧ Stack r

theorem start (w : Nat) : a.Good (readLink m w) := by
  unfold readLink
  dsimp only
  split
  · exact a.law _ _ _
  · exact (a.law _ _ _).symm

theorem advance (s : List Link) (h : a.Stack s) (w : Nat) :
    a.Stack (step m w s) := by
  unfold step
  split
  · simp only [Stack,Good] at h
    split
    · exact ⟨h.2.1.trans ((congrArg a.val (eq_of_beq (by assumption))).trans h.1),h.2.2⟩
    · exact True.intro
  · simp only [Stack,Good] at h
    split
    · exact ⟨a.rect _ _ (eq_of_beq (by assumption)) h.1,h.2⟩
    · exact True.intro
  · simp only [Stack,Good] at h
    exact ⟨h.1.symm,h.2⟩
  · simp only [Stack,Good] at h
    exact ⟨a.inv _ _ h.1,h.2⟩
  · exact ⟨a.start _,h⟩

theorem safe (n w : Nat) (s : List Link) (h : a.Stack s) :
    run m n w s = true → False := by
  induction n generalizing w s with
  | zero => intro b; contradiction
  | succ n ih =>
    rw [run.eq_def]
    dsimp only
    split
    · cases s with
      | nil => intro b; contradiction
      | cons p r =>
        simp only [Stack,Good] at h
        exact fun b => a.sep _ _ b h.1
    · exact ih _ _ (a.advance s h _)

include a in
theorem sound (v : Nat) (h : test m v = true) : False :=
  a.safe 70 v [] True.intro h
end Model
end DiffWalk
end

section
namespace DiffWalk

/- Only cancellation and transport of differences are required. -/
structure Arithmetic (V : Type) where
  sum : V → V → V
  sub : V → V → V
  reverse : ∀ a b c d, sub a b = sub c d → sub b a = sub d c
  swap : ∀ a b c d, sub a b = sub c d → sub a c = sub b d
  cancel : ∀ a b c, sub a b = sub a c → b = c
  sameL : ∀ a b c, sub (sum a b) (sum a c) = sub b c
  sameR : ∀ a b c, sub (sum b a) (sum c a) = sub b c
  cross : ∀ a b c d, sum a b = sum c d → sub a c = sub d b

variable {V : Type} {m : Nat} {A : Arithmetic V}

structure Labelling (m : Nat) (A : Arithmetic V) where
  f : Nat → Nat → V
  inj : ∀ a i j, i < 7 → j < 7 → f a i = f a j → i = j
  first : ∀ e, e < 49 → tag m e < 7 →
    A.sum (f 0 (e/7)) (f 1 (e%7)) = f 4 (tag m e)
  second : ∀ e, e < 49 → tag m e < 7 → target m e < 6 →
    A.sum (f 2 (e/7)) (f 1 (e%7)) = f 5 (target m e)
  third : ∀ e, e < 49 → tag m e < 7 → target m e < 6 →
    A.sum (f 5 (target m e)) (f 3 (e/7)) = f 4 (tag m e)
  extra : ∀ e g, e < 49 → g < 49 → tag m e < 7 → tag m e = tag m g →
    unique m e = 1 → unique m g = 1 →
    A.sum (f 2 (e/7)) (f 6 (e%7)) = A.sum (f 2 (g/7)) (f 6 (g%7))

namespace Labelling
variable (L : Labelling m A)
def val (n : Nat) := A.sub (L.f (n/49) (n/7%7)) (L.f (n/49) (n%7))
def Good (p : Link) := L.val p.1 = L.val p.2

theorem digit {i j : Nat} (a : Nat) (hi : i < 7) (hj : j < 7) :
    L.val (d a i j) = A.sub (L.f a i) (L.f a j) := by
  unfold val d
  have h : (a * 49 + 7 * i + j) / 49 = a := by omega
  have k : (a * 49 + 7 * i + j) / 7 % 7 = i := by omega
  have l : (a * 49 + 7 * i + j) % 7 = j := by omega
  rw [h,k,l]

theorem pair_ok (t i j k : Nat) {a b c x y z : Nat}
    (aa : a < 7) (ab : b < 7) (ac : c < 7) (ax : x < 7) (ay : y < 7) (az : z < 7)
    (p : A.sum (L.f i a) (L.f j b) = L.f k c)
    (q : A.sum (L.f i x) (L.f j y) = L.f k z) :
    L.Good (pair t i j k a b c x y z) := by
  unfold pair
  split
  · split
    · next e =>
        simp only [Good,L.digit j ab ay,L.digit k ac az,←p,←q,eq_of_beq e,A.sameL]
    · rfl
  · split
    · split
      · next e =>
          simp only [Good,L.digit i aa ax,L.digit k ac az,←p,←q,eq_of_beq e,A.sameR]
      · rfl
    · split
      · next e =>
          simp only [Good,L.digit i aa ax,L.digit j ay ab]
          apply A.cross
          rw [p,q,eq_of_beq e]
      · rfl

theorem decode (t e g : Nat) : L.Good (base m t e g) := by
  unfold base
  dsimp only
  split
  · next cond =>
    obtain ⟨he,hg,ht,hu⟩ := cond
    have ie : e/7 < 7 := by omega
    have ig : g/7 < 7 := by omega
    have je : e%7 < 7 := by omega
    have jg : g%7 < 7 := by omega
    split
    · exact L.pair_ok t 0 1 4 ie je ht ig jg hu (L.first e he ht) (L.first g hg hu)
    · split
      · split
        · next r =>
          simp only [Bool.and_eq_true, beq_iff_eq] at r
          simp only [Good,L.digit 2 ie ig,L.digit 6 jg je]
          exact A.cross _ _ _ _ (L.extra e g he hg ht r.1.1 r.1.2 r.2)
        · rfl
      · split
        · next h =>
          obtain ⟨p,q⟩ := h
          have u : target m e < 7 := by omega
          have v : target m g < 7 := by omega
          split
          · exact L.pair_ok _ 2 1 5 ie je u ig jg v (L.second e he ht p) (L.second g hg hu q)
          · exact L.pair_ok _ 5 3 4 u ie ht v ig hu (L.third e he ht p) (L.third g hg hu q)
        · rfl
  · rfl

theorem reverse (i j : Nat) (h : L.val i = L.val j) : L.val (rev i) = L.val (rev j) := by
  unfold rev
  rw [L.digit _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      L.digit _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  exact A.reverse _ _ _ _ h

theorem rect (i j : Nat) (h : i/49 = j/49) (e : L.val i = L.val j) :
    L.Good (turn i j) := by
  have key : i/7*7 + j/7%7 = d (i/49) (i/7%7) (j/7%7) := by unfold d; omega
  simp only [Good,turn,Nat.mul_comm (i%7) 7]
  change L.val (i/7*7+j/7%7) = L.val (d (i/49) (i%7) (j%7))
  rw [key,L.digit _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      L.digit _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  unfold val at e
  rw [←h] at e
  exact A.swap _ _ _ _ e

theorem sep (i j : Nat) (bad : clash i j = true) : L.val i ≠ L.val j := by
  simp only [clash, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,bne_iff_ne] at bad
  obtain ⟨⟨ne,axis⟩,ov⟩ := bad
  intro h
  unfold val at h
  rw [←axis] at h
  rcases ov with q|q
  · rw [←q] at h
    have k : i/7%7 = j/7%7 := L.inj _ _ _ (by omega) (by omega)
      (A.cancel _ _ _ (A.reverse _ _ _ _ h))
    omega
  · rw [←q] at h
    have k : i%7 = j%7 := L.inj _ _ _ (by omega) (by omega) (A.cancel _ _ _ h)
    omega

def model : Model m V := ⟨L.val,L.decode,L.reverse,L.rect,L.sep⟩

include L in
theorem exclude (v : Nat) (h : test m v = true) : False :=
  L.model.sound v h
end Labelling
end DiffWalk
end

section
namespace J.Cut.Projected
open Finset Function Projection Marked
open scoped Classical

def tags (tag : I → I) (X Y : Seq) :=
  ∀ i j, tag i = tag j ↔ X i + Y i = X j + Y j

def merge (a b : I) : I → I := fun i => if i = b then a else i

variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ}

theorem labels (m : Match P S X Y Z W c) :
    tags id X Y ∨ ∃ a b, a < b ∧ tags (merge a b) X Y := by
  let u := fun i => X i + Y i
  by_cases ok : Injective u
  · exact .inl fun _ _ => ok.eq_iff.symm
  right
  obtain ⟨i,j,ne,e⟩ := Exchange.collision_iff.mpr ok
  have orient : ∃ a b, a < b ∧ u a = u b :=
    (lt_or_gt_of_ne ne).elim (fun h => ⟨i,j,h,e⟩) (fun h => ⟨j,i,h,e.symm⟩)
  obtain ⟨a,b,ab,tie⟩ := orient
  let s := univ.erase b
  have mem (i) : merge a b i ∈ s := by
    by_cases h : i = b
    · simp [merge,s,h,ab.ne]
    simp [merge,s,h]
  have same (i) : u (merge a b i) = u i := by
    by_cases h : i = b
    · rw [merge,if_pos h,h]; exact tie
    simp [merge,h]
  have sub : univ.image u ⊆ s.image u := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨_,mem i,same i⟩
  have sz : s.card = 6 := by
    rw [show s = univ.erase b from rfl,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have inj := card_image_iff.mp (le_antisymm (card_image_le (s := s) (f := u))
    (sz.le.trans (m.sz.trans (card_le_card sub))))
  refine ⟨a,b,ab,fun i j => ?_⟩
  change merge a b i = merge a b j ↔ u i = u j
  exact ⟨fun e => (same i).symm.trans ((congrArg u e).trans (same j)),
    fun e => inj (mem i) (mem j) ((same i).trans (e.trans (same j).symm))⟩

abbrev Point := I × I
def atRow (P : Fam) (h : H) (i : I) : Point := (i,P h i)
def chosen (P : Fam) (r : Picks) (j : H) :=
  (univ.erase j).image fun h => atRow P h (r h j)
def many (P : Fam) (r : Picks) (j h : H) :=
  ∃ i l, i ≠ l ∧ atRow P h i ∈ chosen P r j ∧ atRow P h l ∈ chosen P r j

/- The thirty marks generate at most thirty cells. Every repeated cell
is among them, even when the first choice of witness skipped that cell. -/
structure Cover (P S : Fam) (tag : I → I) (r : Picks) : Prop where
  place : placement P S r
  constant : ∀ h k i, P h i = P k i → tag (S h i) = tag (S k i)
  hit : ∀ h j, (∃ i, atRow P h i ∈ chosen P r j) ↔ j ≠ h
  different : ∀ i j, i ≠ j → Disjoint (chosen P r i) (chosen P r j)
  required : ∀ h k i, h ≠ k → P h i = P k i → ∃ j, atRow P h i ∈ chosen P r j
  row : ∀ j, Set.InjOn (fun p : Point => p.1) ↑(chosen P r j)
  col : ∀ j, Set.InjOn (fun p : Point => p.2) ↑(chosen P r j)
  sym : ∀ j h k i l, atRow P h i ∈ chosen P r j → atRow P k l ∈ chosen P r j →
    tag (S h i) = tag (S k l) → i = l
  single : ∀ j h k, many P r j h → many P r j k → h = k

set_option maxHeartbeats 800000 in
theorem coverage (m : Match P S X Y Z W c) {tag : I → I} (t : tags tag X Y)
    {r : Picks} (pl : placement P S r)
    (fit : ∀ h j, j ≠ h → Z (r h j) + Y (P h (r h j)) = c j) :
    Cover P S tag r := by
  have val (j) (p : Point) (hp : p ∈ chosen P r j) : Z p.1 + Y p.2 = c j := by
    obtain ⟨h,hj,rfl⟩ := mem_image.mp hp
    exact fit h j (Ne.symm (mem_erase.mp hj).1)
  have occurs (h j) (ne : j ≠ h) : atRow P h (r h j) ∈ chosen P r j :=
    mem_image.mpr ⟨h,mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩,rfl⟩
  refine ⟨pl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h k i e
    rw [t _ _,← m.add h i,← m.add k i,e]
  · intro h j
    constructor
    · rintro ⟨i,hi⟩
      exact (m.cover h j).mp ⟨i,val _ _ hi⟩
    exact fun ne => ⟨_,occurs _ _ ne⟩
  · intro i j ne
    exact disjoint_left.mpr fun p hp hq => ne (m.ci ((val _ p hp).symm.trans (val _ p hq)))
  · intro h k i ne same
    rcases pl.2.2.2.1 h k i ne same with ⟨j,n,e⟩|⟨j,n,e⟩
    · exact ⟨j,e ▸ occurs _ _ n⟩
    have z : atRow P h i = atRow P k (r k j) := by simp [atRow,e,same]
    exact ⟨j,z.symm ▸ occurs _ _ n⟩
  · intro j a ha b hb eq
    have e := (val _ _ ha).trans (val _ _ hb).symm
    change a.1 = b.1 at eq
    rw [eq] at e
    exact Prod.ext eq (m.yi (add_left_cancel e))
  · intro j a ha b hb eq
    have e := (val _ _ ha).trans (val _ _ hb).symm
    change a.2 = b.2 at eq
    rw [eq] at e
    exact Prod.ext (m.zi (add_right_cancel e)) eq
  · intro j h k i l hi hl e
    have w := (t _ _).mp e
    rw [← m.add h i,← m.add k l] at w
    have u : Z i + Y (P h i) = Z l + Y (P k l) := (val _ _ hi).trans (val _ _ hl).symm
    apply m.diff
    dsimp only
    linarith only [u,w]
  rintro j h k ⟨a,b,ab,ha,hb⟩ ⟨d,e,de,hd,he⟩
  by_contra ne
  have g := (val j _ ha).symm
  exact m.apart h k ne a (.inr ⟨a,b,ab,rfl,(val j _ hb).trans g⟩)
    ⟨d,(val j _ hd).trans g⟩ (.inr ⟨d,e,de,(val j _ hd).trans g,(val j _ he).trans g⟩)

theorem produces (m : Match P S X Y Z W c) {tag : I → I} (t : tags tag X Y) :
    ∃ r, Cover P S tag r ∧
      ∀ j, ∀ p ∈ chosen P r j, Z p.1 + Y p.2 = c j := by
  obtain ⟨r,diag,inj,fit⟩ := choose_marks m
  refine ⟨r,coverage m t (placements m r diag inj fit) fit,?_⟩
  intro j p hp
  obtain ⟨h,hj,rfl⟩ := mem_image.mp hp
  exact fit h j (Ne.symm (mem_erase.mp hj).1)

end J.Cut.Projected

namespace J.Cut.Projected
open Finset Function Projection Marked
open scoped Classical

abbrev Block := Finset Point
def touches (P : Fam) (A : Block) (h : H) :=
  ∃ i, atRow P h i ∈ A
def twice (P : Fam) (A : Block) (h : H) :=
  ∃ i k, i ≠ k ∧ atRow P h i ∈ A ∧ atRow P h k ∈ A

/- The guard on an intermediate target class in the support search.
The tag is tested on the actual matching entries to avoid adding a
preferred representative for cells in several matchings. -/
structure Guard (P S : Fam) (tag : I → I) (j : H) (A : Block) : Prop where
  miss : ¬touches P A j
  rows : Set.InjOn (fun p : Point => p.1) ↑A
  columns : Set.InjOn (fun p : Point => p.2) ↑A
  primary : ∀ h k i l, atRow P h i ∈ A → atRow P k l ∈ A →
    tag (S h i) = tag (S k l) → i = l
  single : ∀ h k, twice P A h → twice P A k → h = k

def firstMissing (P : Fam) (j : H) (A : Block) (h : H) :=
  h ≠ j ∧ ¬touches P A h ∧ ∀ k, k < h → k ≠ j → touches P A k

/- Start with the omitted matching already accounted for. Add a cell
on the least missing matching. Each step must pass the guard. -/
inductive Route (P S : Fam) (tag : I → I) (j : H) : Block → Prop
  | start : Route P S tag j ∅
  | step {A : Block} (h : H) (i : I) (before : Route P S tag j A)
      (least : firstMissing P j A h) (ok : Guard P S tag j (insert (atRow P h i) A)) :
      Route P S tag j (insert (atRow P h i) A)

variable {P S : Fam} {tag : I → I} {r : Picks} {j : H} {A : Block}

theorem Cover.guard (a : Cover P S tag r) (sub : A ⊆ chosen P r j) :
    Guard P S tag j A := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨i,hi⟩
    exact (a.hit j j).mp ⟨i,sub hi⟩ rfl
  · exact fun _ hx _ hy => a.row j (sub hx) (sub hy)
  · exact fun _ hx _ hy => a.col j (sub hx) (sub hy)
  · exact fun h k i l hi hl => a.sym j h k i l (sub hi) (sub hl)
  rintro h k ⟨i,l,il,hi,hl⟩ ⟨b,c,bc,hb,hc⟩
  exact a.single j h k ⟨i,l,il,sub hi,sub hl⟩ ⟨b,c,bc,sub hb,sub hc⟩

theorem Cover.route (a : Cover P S tag r) (j : H) :
    ∃ A, A ⊆ chosen P r j ∧ Route P S tag j A ∧ ∀ h, touches P A h ↔ j ≠ h := by
  let s := (chosen P r j).powerset.filter (Route P S tag j)
  have non : s.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),.start⟩⟩
  obtain ⟨A,ha,maximal⟩ := exists_max_image s Finset.card non
  obtain ⟨sub,walk⟩ := mem_filter.mp ha
  have small := mem_powerset.mp sub
  refine ⟨A,small,walk,?_⟩
  have hit (h) : touches P A h → j ≠ h := by
    rintro ⟨i,hi⟩
    exact (a.hit h j).mp ⟨i,small hi⟩
  intro h
  refine ⟨hit h,?_⟩
  intro ne
  by_contra missing
  let rest := univ.filter fun k => k ≠ j ∧ ¬touches P A k
  have hr : rest.Nonempty := ⟨h,mem_filter.mpr ⟨mem_univ _,Ne.symm ne,missing⟩⟩
  let k := rest.min' hr
  obtain ⟨kj,new⟩ := (mem_filter.mp (min'_mem rest hr)).2
  have least : firstMissing P j A k := by
    refine ⟨kj,new,?_⟩
    intro l lt lj
    by_contra no
    exact lt.not_ge (min'_le rest l (mem_filter.mpr ⟨mem_univ _,lj,no⟩))
  obtain ⟨i,hi⟩ := (a.hit k j).mpr (Ne.symm kj)
  have incl : insert (atRow P k i) A ⊆ chosen P r j := insert_subset hi small
  have step := Route.step k i walk least (a.guard incl)
  have inc := maximal _ (mem_filter.mpr ⟨mem_powerset.mpr incl,step⟩)
  have fresh : atRow P k i ∉ A := fun e => new ⟨i,e⟩
  rw [card_insert_of_notMem fresh] at inc
  omega

/- A cell appearing twice cannot be lost by taking any subcover.
If lost, it and each replacement would give two distinct entries in
each of two matchings for the same target. -/
theorem Cover.retain (a : Cover P S tag r) (sub : A ⊆ chosen P r j)
    (full : ∀ h, touches P A h ↔ j ≠ h) {h k : H} {i : I}
    (ne : h ≠ k) (e : P h i = P k i) (hi : atRow P h i ∈ chosen P r j) :
    atRow P h i ∈ A := by
  by_contra no
  have same : atRow P h i = atRow P k i := by simp [atRow,e]
  have dup (g) (eq : atRow P h i = atRow P g i) : many P r j g := by
    have hg : atRow P g i ∈ chosen P r j := eq ▸ hi
    obtain ⟨l,hl⟩ := (full g).mpr ((a.hit g j).mp ⟨i,hg⟩)
    refine ⟨i,l,?_,hg,sub hl⟩
    intro il
    apply no
    rwa [eq,il]
  exact ne (a.single j h k (dup h rfl) (dup k same))

structure Selection (P S : Fam) (tag : I → I) (F : H → Block) : Prop where
  route : ∀ j, Route P S tag j (F j)
  guarded : ∀ j, Guard P S tag j (F j)
  full : ∀ j h, touches P (F j) h ↔ j ≠ h
  separate : ∀ i j, i ≠ j → Disjoint (F i) (F j)
  required : ∀ h k i, h ≠ k → P h i = P k i → ∃ j, atRow P h i ∈ F j

theorem Cover.select (a : Cover P S tag r) :
    ∃ F : H → Block, Selection P S tag F ∧ ∀ j, F j ⊆ chosen P r j := by
  choose F sub paths full using a.route
  refine ⟨F,⟨paths,fun j => a.guard (sub j),full,?_,?_⟩,sub⟩
  · intro i j ne
    exact disjoint_left.mpr fun _ x y =>
      disjoint_left.mp (a.different _ _ ne) (sub i x) (sub j y)
  intro h k i ne eq
  obtain ⟨j,hj⟩ := a.required h k i ne eq
  exact ⟨j,a.retain (sub j) (full j) ne eq hj⟩

theorem selection {X Y Z W : Seq} {c : H → ℚ}
    (m : Match P S X Y Z W c) (t : tags tag X Y) :
    ∃ F, Selection P S tag F ∧ ∀ j, ∀ p ∈ F j, Z p.1 + Y p.2 = c j := by
  obtain ⟨_,a,val⟩ := produces m t
  obtain ⟨F,ok,sub⟩ := a.select
  exact ⟨F,ok,fun j p hp => val j p (sub _ hp)⟩

end J.Cut.Projected
namespace J.Cut.Projected
open Finset Function Projection
open scoped Classical

def slots (S : Fam) (tag : I → I) (t : I) :=
  (univ.filter fun p : H × I => tag (S p.1 p.2) = t).card

def fibre (tag : I → I) (t : I) := univ.filter fun i => tag i = t

theorem slots_eq (S : Fam) (tag : I → I) (t : I) :
    slots S tag t = 6 * (fibre tag t).card := by
  have eq : slots S tag t = ((univ : Finset H) ×ˢ fibre tag t).card := by
    unfold slots
    refine card_bij (fun p _ => (p.1,S p.1 p.2)) ?_ ?_ ?_
    · intro p hp
      exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩⟩
    · rintro ⟨h,i⟩ _ ⟨k,j⟩ _ e
      change (h,S h i) = (k,S k j) at e
      obtain ⟨rfl,r⟩ := Prod.mk.inj e
      exact Prod.ext rfl ((S h).injective r)
    rintro ⟨h,i⟩ hi
    obtain ⟨j,rfl⟩ := (S h).surjective i
    exact ⟨(h,j),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_product.mp hi).2).2⟩,rfl⟩
  rw [eq,card_product,card_univ,Fintype.card_fin]

variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {tag : I → I}

theorem secondary (m : Match P S X Y Z W c) (h k : H) (i j : I)
    (e : tag (S h i) = tag (S k j)) (six : slots S tag (tag (S h i)) = 6) :
    Z i + W (P h i) = Z j + W (P k j) := by
  rw [slots_eq] at six
  have one : (fibre tag (tag (S h i))).card ≤ 1 := by omega
  have same : S h i = S k j := card_le_one.mp one _
    (mem_filter.mpr ⟨mem_univ _,rfl⟩) _ (mem_filter.mpr ⟨mem_univ _,e.symm⟩)
  rw [m.dual h i,m.dual k j,same]

theorem idempotent (a b i : I) :
    merge a b (merge a b i) = merge a b i := by
  unfold merge
  split_ifs <;> simp_all

theorem first_chart (m : Match P S X Y Z W c) (t : tags tag X Y)
    (fix : ∀ i, tag (tag i) = tag i) (h : H) (i : I) :
    X i + Y (P h i) = X (tag (S h i)) + Y (tag (S h i)) :=
  (m.add h i).trans ((t _ _).mp (fix _).symm)

theorem marked_chart (m : Match P S X Y Z W c) (t : tags tag X Y)
    (fix : ∀ i, tag (tag i) = tag i) (h : H) (i : I) (j : H)
    (mark : Z i + Y (P h i) = c j) :
    c j + (X i - Z i) = X (tag (S h i)) + Y (tag (S h i)) := by
  linarith only [mark,first_chart m t fix h i]

end J.Cut.Projected

namespace J.Cut.Projected
open Finset Function Projection

/- Unused seventh labels get their own coordinate. Every occupied
label still has zero in that coordinate. -/
abbrev Value := ℚ × ℚ

def arithmetic : DiffWalk.Arithmetic Value where
  sum := (· + ·)
  sub := (· - ·)
  reverse a b c d e := by
    change a - b = c - d at e
    simpa only [neg_sub] using congrArg Neg.neg e
  swap a b c d e := by
    change a - b = c - d at e
    calc
      a - c = (a - b) + (b - c) := by abel
      _ = b - d := by rw [e]; abel
  cancel a b c e := by
    change a - b = a - c at e
    exact sub_right_inj.mp e
  sameL a b c := by abel
  sameR a b c := by abel
  cross a b c d e := by
    change a + b = c + d at e
    calc
      a - c = (a + b) - (c + b) := by abel
      _ = d - b := by rw [e]; abel

def plain (x : Seq) : I → Value := fun i => (x i,0)
def symbolAxis (tag : I → I) (X Y : Seq) (i : I) : Value :=
  (X i + Y i, ((if tag i = i then 0 else i.val + 1 : ℕ) : ℚ))
def levelAxis (c : H → ℚ) (i : I) : Value :=
  if u : i.val < 6 then (c ⟨i.val,u⟩,0) else (0,1)
/- All permutations map original indices to new ranks. The symbol
permutation acts after collapsing a possible tied pair. -/
structure Relabel where
  row : Equiv.Perm I
  col : Equiv.Perm I
  sym : Equiv.Perm I
  lab : Equiv.Perm H

def axis (r : Relabel) (tag : I → I) (X Y Z W : Seq) (c : H → ℚ) (a : ℕ) : I → Value :=
  if a = 1 then plain Y ∘ r.col.symm else if a = 2 then plain Z ∘ r.row.symm else
  if a = 3 then plain (fun i => X i - Z i) ∘ r.row.symm else
  if a = 4 then symbolAxis tag X Y ∘ r.sym.symm else if a = 5 then levelAxis (c ∘ r.lab.symm) else
  if a = 6 then plain W ∘ r.col.symm else plain X ∘ r.row.symm
def readAxis (f : I → Value) (n : ℕ) : Value :=
  if u : n < 7 then f ⟨n,u⟩ else 0

theorem read_fin (f : I → Value) (i : I) : readAxis f i.val = f i := by
  exact dif_pos i.isLt

theorem plain_inj {x : Seq} (h : Injective x) : Injective (plain x) :=
  fun _ _ eq => h (congrArg Prod.fst eq)

variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {tag : I → I}

theorem sym_inj (t : tags tag X Y) : Injective (symbolAxis tag X Y) := by
  intro i j e
  unfold symbolAxis at e
  obtain ⟨x,y⟩ := Prod.mk.inj e
  have same := (t _ _).mpr x
  have p := Nat.cast_inj.mp y
  split_ifs at p with hi hj
  · exact hi.symm.trans (same.trans hj)
  exact Fin.ext (Nat.succ.inj p)

theorem level_inj (ci : Injective c) : Injective (levelAxis c) := by
  intro i j e
  unfold levelAxis at e
  split_ifs at e with hi hj hj
  · exact Fin.ext (congrArg (fun a : H => a.val) (ci (congrArg Prod.fst e)))
  · exact (zero_ne_one (congrArg Prod.snd e : (0:ℚ) = 1)).elim
  · exact (one_ne_zero (congrArg Prod.snd e : (1:ℚ) = 0)).elim
  · exact (show ∀ i j : I, ¬i.val < 6 → ¬j.val < 6 → i = j by decide) i j hi hj

theorem injective (r : Relabel) (m : Match P S X Y Z W c) (t : tags tag X Y) (a : ℕ) :
    Injective (axis r tag X Y Z W c a) := by
  unfold axis
  split_ifs
  · exact (plain_inj m.yi).comp r.col.symm.injective
  · exact (plain_inj m.zi).comp r.row.symm.injective
  · exact (plain_inj m.diff).comp r.row.symm.injective
  · exact (sym_inj t).comp r.sym.symm.injective
  · exact level_inj (m.ci.comp r.lab.symm.injective)
  · exact (plain_inj m.wi).comp r.col.symm.injective
  · exact (plain_inj m.xi).comp r.row.symm.injective

/- A table may leave cells blank. Each entry that it uses must come
from a real matching. A selected target must be supported by that cell,
and any set singleton bit must be correct. -/
def Encodes (n : ℕ) (r : Relabel) (P S : Fam) (tag : I → I) (F : H → Block) : Prop :=
  ∀ e, e < 49 → DiffWalk.tag n e < 7 → ∃ (h : H) (i : I),
    e/7 = (r.row i).val ∧ e%7 = (r.col (P h i)).val ∧ DiffWalk.tag n e = (r.sym (tag (S h i))).val ∧
    (DiffWalk.target n e < 6 → ∃ j : H, DiffWalk.target n e = (r.lab j).val ∧ atRow P h i ∈ F j) ∧
    (DiffWalk.unique n e = 1 → slots S tag (tag (S h i)) = 6)

variable {r : Relabel} {F : H → Block} {n : ℕ}

set_option maxHeartbeats 1500000 in
theorem labelling (m : Match P S X Y Z W c) (t : tags tag X Y)
    (fix : ∀ i, tag (tag i) = tag i)
    (fit : ∀ j, ∀ p ∈ F j, Z p.1 + Y p.2 = c j) (tab : Encodes n r P S tag F) :
    Nonempty (DiffWalk.Labelling n arithmetic) := by
  let f := fun a => readAxis (axis r tag X Y Z W c a)
  have r0 (i : I) : f 0 (r.row i).val = (X i,0) := by
    change readAxis (plain X ∘ r.row.symm) _ = _
    simp only [read_fin,comp_apply,Equiv.symm_apply_apply,plain]
  have r1 (i : I) : f 1 (r.col i).val = (Y i,0) := by
    change readAxis (plain Y ∘ r.col.symm) _ = _
    simp only [read_fin,comp_apply,Equiv.symm_apply_apply,plain]
  have r2 (i : I) : f 2 (r.row i).val = (Z i,0) := by
    change readAxis (plain Z ∘ r.row.symm) _ = _
    simp only [read_fin,comp_apply,Equiv.symm_apply_apply,plain]
  have r3 (i : I) : f 3 (r.row i).val = (X i - Z i,0) := by
    change readAxis (plain (fun i => X i - Z i) ∘ r.row.symm) _ = _
    simp only [read_fin,comp_apply,Equiv.symm_apply_apply,plain]
  have r4 (i : I) : f 4 (r.sym (tag i)).val = (X (tag i) + Y (tag i),0) := by
    change readAxis (symbolAxis tag X Y ∘ r.sym.symm) _ = _
    rw [read_fin,comp_apply,Equiv.symm_apply_apply,symbolAxis,if_pos (fix i),Nat.cast_zero]
  have r5 (j : H) : f 5 (r.lab j).val = (c j,0) := by
    change readAxis (levelAxis (c ∘ r.lab.symm)) (r.lab j).castSucc.val = _
    rw [read_fin,levelAxis,dif_pos (show (r.lab j).castSucc.val < 6 from (r.lab j).isLt)]
    change (c (r.lab.symm (r.lab j)),(0:ℚ)) = _
    rw [Equiv.symm_apply_apply]
  have r6 (i : I) : f 6 (r.col i).val = (W i,0) := by
    change readAxis (plain W ∘ r.col.symm) _ = _
    simp only [read_fin,comp_apply,Equiv.symm_apply_apply,plain]
  refine ⟨⟨f,?_,?_,?_,?_,?_⟩⟩
  · intro a i j hi hj e
    simp only [f,readAxis,dif_pos hi,dif_pos hj] at e
    exact congrArg Fin.val (injective r m t a e)
  · intro e he ht
    obtain ⟨h,i,ri,ci,ti,_,_⟩ := tab e he ht
    rw [ri,ci,ti,r0,r1,r4]
    exact Prod.ext (first_chart m t fix h i) (zero_add (0:ℚ))
  · intro e he ht hu
    obtain ⟨h,i,ri,ci,_,label,_⟩ := tab e he ht
    obtain ⟨j,jj,p⟩ := label hu
    rw [ri,ci,jj,r2,r1,r5]
    exact Prod.ext (fit j _ p) (zero_add (0:ℚ))
  · intro e he ht hu
    obtain ⟨h,i,ri,_,ti,label,_⟩ := tab e he ht
    obtain ⟨j,jj,p⟩ := label hu
    rw [ri,ti,jj,r5,r3,r4]
    exact Prod.ext (marked_chart m t fix h i j (fit j _ p)) (zero_add (0:ℚ))
  · intro e g he hg ht eq u _
    obtain ⟨h,i,ri,ci,ti,_,single⟩ := tab e he ht
    obtain ⟨k,j,rj,cj,tj,_,_⟩ := tab g hg (eq ▸ ht)
    have same : tag (S h i) = tag (S k j) := r.sym.injective (Fin.ext (ti.symm.trans (eq.trans tj)))
    rw [ri,ci,rj,cj,r2,r2,r6,r6]
    exact Prod.ext (secondary m h k i j same (single u)) rfl

theorem excludes (m : Match P S X Y Z W c) (t : tags tag X Y)
    (fix : ∀ i, tag (tag i) = tag i)
    (fit : ∀ j, ∀ p ∈ F j, Z p.1 + Y p.2 = c j) (tab : Encodes n r P S tag F)
    (proof : ℕ) (ok : DiffWalk.test n proof = true) : False := by
  obtain ⟨L⟩ := labelling m t fix fit tab
  exact L.exclude proof ok

end J.Cut.Projected

namespace J.Cut.Projected
open Finset Function Projection
open scoped Classical

theorem initial (a : Equiv.Perm I) (T : Finset I)
    (down : ∀ {i j}, i ≤ j → a j ∈ T → a i ∈ T) (i : I) :
    a i ∈ T ↔ i.val < T.card := by
    constructor
    · intro yes
      have sub : (Iic i).image a ⊆ T := by
        intro u hu
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
        exact down (mem_Iic.mp hj) yes
      have le := card_le_card sub
      rw [card_image_of_injective _ a.injective,Fin.card_Iic] at le
      exact le
    intro lt
    by_contra no
    have sub : T.image a.symm ⊆ Iio i := by
      intro u hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      apply mem_Iio.mpr
      by_contra! ge
      exact no (down ge (by rwa [a.apply_symm_apply]))
    have le := card_le_card sub
    rw [card_image_of_injective _ a.symm.injective,Fin.card_Iio] at le
    exact lt.not_ge le

/- The inverse of a sorted enumeration is a permutation of ranks. -/
structure Sorted (T : Finset I) (x : Seq) (r : Equiv.Perm I) : Prop where
  first : ∀ i, (r i).val < T.card ↔ i ∈ T
  less : ∀ i j, (i ∈ T ↔ j ∈ T) → (r i < r j ↔ x i < x j)

theorem sort (T : Finset I) (x : Seq)
    (xi : ∀ i j, (i ∈ T ↔ j ∈ T) → x i = x j → i = j) :
    ∃ r, Sorted T x r := by
  let part := fun i : I => if i ∈ T then (0:ℕ) else 1
  let key := fun i => toLex (part i,x i)
  let a := Tuple.sort key
  have mono {i j : I} (le : i ≤ j) :
      part (a i) ≤ part (a j) ∧ (part (a i) = part (a j) → x (a i) ≤ x (a j)) :=
    Prod.Lex.toLex_le_toLex'.mp (Tuple.monotone_sort key le)
  have ord (i) : a i ∈ T ↔ i.val < T.card := by
    apply initial
    intro j k le hk
    by_contra no
    have v := (mono le).1
    simp [part,no,hk] at v
  have same (i j) (mem : i ∈ T ↔ j ∈ T) (le : a.symm i ≤ a.symm j) : x i ≤ x j := by
    have u := (mono le).2
    rw [a.apply_symm_apply,a.apply_symm_apply] at u
    exact u (by simp only [part,mem])
  refine ⟨a.symm,⟨?_,?_⟩⟩
  · intro i
    rw [← ord,a.apply_symm_apply]
  intro i j mem
  constructor
  · intro lt
    exact lt_of_le_of_ne (same _ _ mem lt.le) (fun e => lt.ne (congrArg a.symm (xi _ _ mem e)))
  exact fun lt => lt_of_not_ge (fun ge => lt.not_ge (same _ _ mem.symm ge))

variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {tag : I → I}

structure Ordered (T : Finset I) (r : Relabel) (tag : I → I) (X Y : Seq) : Prop where
  rows : Sorted T X r.row
  cols : Sorted T Y r.col
  tags_lt : ∀ i j, r.sym (tag i) < r.sym (tag j) ↔ X i + Y i < X j + Y j
  compressed : univ.image (fun i => r.sym (tag i)) =
    univ.filter fun i : I => i.val < (univ.image tag).card

theorem ranked (m : Match P S X Y Z W c) (t : tags tag X Y)
    (fix : ∀ i, tag (tag i) = tag i) (T : Finset I) (g : Equiv.Perm H) :
    ∃ r, Ordered T r tag X Y ∧ r.lab = g := by
  obtain ⟨x,hx⟩ := sort T X (fun _ _ _ e => m.xi e)
  obtain ⟨y,hy⟩ := sort T Y (fun _ _ _ e => m.yi e)
  let u := fun i => X i + Y i
  let kept := univ.image tag
  have inK (i) : tag i ∈ kept := mem_image_of_mem _ (mem_univ i)
  have eq (i) : u (tag i) = u i := (t _ _).mp (fix i)
  have bound : 6 ≤ kept.card := by
    have sub : univ.image u ⊆ kept.image u := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨tag i,inK i,eq i⟩
    exact m.sz.trans ((card_le_card sub).trans card_image_le)
  have uniq (i j) (mem : i ∈ kept ↔ j ∈ kept) (e : u i = u j) : i = j := by
    by_cases hi : i ∈ kept
    · have hi' (k) (hk : k ∈ kept) : tag k = k := by
        obtain ⟨l,_,rfl⟩ := mem_image.mp hk
        exact fix l
      exact (hi' i hi).symm.trans (((t i j).mpr e).trans (hi' j (mem.mp hi)))
    have small : (univ \ kept).card ≤ 1 := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega
    exact card_le_one.mp small _ (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
      _ (mem_sdiff.mpr ⟨mem_univ _,mt mem.mpr hi⟩)
  obtain ⟨z,hz⟩ := sort kept u uniq
  refine ⟨⟨x,y,z,g⟩,⟨hx,hy,?_,?_⟩,rfl⟩
  · intro i j
    have le := hz.less (tag i) (tag j) (iff_of_true (inK i) (inK j))
    rw [eq,eq] at le
    exact le
  change univ.image (z ∘ tag) = univ.filter fun i : I => i.val < kept.card
  rw [← image_image]
  ext i
  obtain ⟨k,rfl⟩ := z.surjective i
  simp only [mem_filter,mem_univ,true_and,hz.first]
  constructor
  · rintro h
    obtain ⟨l,hl,e⟩ := mem_image.mp h
    exact z.injective e ▸ hl
  exact mem_image_of_mem _

theorem increasing {T : Finset I} {r : Relabel} (m : Match P S X Y Z W c)
    (o : Ordered T r tag X Y) (st : stable P T)
    (h k : H) (i j : I) (same : i ∈ T ↔ j ∈ T)
    (ri : r.row i ≤ r.row j) (ci : r.col (P h i) ≤ r.col (P k j))
    (ne : i ≠ j ∨ P h i ≠ P k j) :
    r.sym (tag (S h i)) < r.sym (tag (S k j)) := by
  have cols := (st h i).trans (same.trans (st k j).symm)
  have x := (o.rows.less i j same).mp
  have y := (o.cols.less (P h i) (P k j) cols).mp
  have xi := le_of_not_gt (mt (o.rows.less j i same.symm).mpr ri.not_gt)
  have yi := le_of_not_gt (mt (o.cols.less _ _ cols.symm).mpr ci.not_gt)
  rw [o.tags_lt,← m.add h i,← m.add k j]
  rcases ne with a|a
  · exact add_lt_add_of_lt_of_le (x (lt_of_le_of_ne ri (r.row.injective.ne a))) yi
  exact add_lt_add_of_le_of_lt xi (y (lt_of_le_of_ne ci (r.col.injective.ne a)))

end J.Cut.Projected
namespace J.Cut.Projected
open Finset Function Projection

def simple (tag : I → I) := tag = id ∨ ∃ i j, i < j ∧ tag = merge i j
def point (r : Relabel) (e : ℕ) : Point :=
  (r.row.symm ⟨e/7%7,Nat.mod_lt _ (by decide)⟩,r.col.symm ⟨e%7,Nat.mod_lt _ (by decide)⟩)
end J.Cut.Projected
namespace J.Cut.Projected
open Finset Function Projection

def rankedP (r : Relabel) (P : Fam) : Fam :=
  fun h => (r.row.symm.trans (P (r.lab.symm h))).trans r.col

def rankedS (r : Relabel) (S : Fam) (tag : I → I) : H → I → I :=
  fun h i => r.sym (tag (S (r.lab.symm h) (r.row.symm i)))

def symbolPerm (r : Relabel) (S : Fam) : Fam :=
  fun h => (r.row.symm.trans (S (r.lab.symm h))).trans r.sym

def symbolTag (r : Relabel) (tag : I → I) : I → I :=
  fun i => r.sym (tag (r.sym.symm i))

/- The seven sorted labels are 0 through 6 if d=6. Otherwise the
first six labels occur, and d occurs twice. -/
def level (d i : I) : I :=
  ⟨i.val - (if d < i then 1 else 0),by omega⟩

structure Profile (n : ℕ) (p : Fam) (s : H → I → I) : Prop where
  cut : ∀ h i, (p h i).val < n ↔ i.val < n
  same : ∀ h k i, p h i = p k i → s h i = s k i
  increasing : ∀ (h k : H) (i j : I), (i.val < n ↔ j.val < n) → i ≤ j →
    p h i ≤ p k j → i ≠ j ∨ p h i ≠ p k j → s h i < s k j
  levels : ∃ d : I, ∀ h, ∃ q : Equiv.Perm I, ∀ i, s h i = level d (q i)

def liftRank (d i : I) : I := if i = 6 then d else if i < d then i else i+1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem level_perm (d : I) :
    ∃ q : Equiv.Perm I, ∀ i, level d (q i) = if i = 6 then d else i := by
  have distinct : ∀ a i j : I, liftRank a i = liftRank a j → i = j := by decide
  have order : ∀ a i : I, level a (liftRank a i) = if i = 6 then a else i := by decide
  have inj : Injective (liftRank d) := fun i j => distinct d i j
  exact ⟨Equiv.ofBijective _ ⟨inj,Finite.injective_iff_surjective.mp inj⟩,order d⟩

variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {tag : I → I}
  {r : Relabel} {T : Finset I}

theorem duplicate (a : simple tag) (o : Ordered T r tag X Y) :
    ∃ d : I, ∀ i, r.sym (tag i) = if r.sym i = 6 then d else r.sym i := by
  rcases a with rfl|⟨x,y,xy,rfl⟩
  · refine ⟨6,fun i => ?_⟩
    dsimp only [id_eq]
    split <;> first | assumption | rfl
  have low : 6 ≤ (univ.image (merge x y)).card := by
    have sz : (univ.erase y).card = 6 := by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    rw [← sz]
    apply card_le_card
    intro i hi
    exact mem_image.mpr ⟨i,mem_univ _,by rw [merge,if_neg (mem_erase.mp hi).1]⟩
  have endY : r.sym y = 6 := by
    have no : ¬(r.sym y).val < (univ.image (merge x y)).card := by
      intro small
      have mem : r.sym y ∈ univ.filter (fun i : I => i.val < (univ.image (merge x y)).card) :=
        mem_filter.mpr ⟨mem_univ _,small⟩
      rw [← o.compressed] at mem
      obtain ⟨i,_,e⟩ := mem_image.mp mem
      have v := r.sym.injective e
      unfold merge at v
      split at v <;> grind only
    exact (show ∀ i : I, ¬i.val < 6 → i = 6 by decide) _ (fun e => no (e.trans_le low))
  refine ⟨r.sym x,fun i => ?_⟩
  by_cases yi : i = y
  · simp [yi,endY,merge]
  have ne : r.sym i ≠ 6 := endY ▸ r.sym.injective.ne yi
  simp [merge,yi,ne]

theorem histogram (S : Fam) (a : simple tag) (o : Ordered T r tag X Y) :
    ∃ d : I, ∀ h, ∃ q : Equiv.Perm I, ∀ i, rankedS r S tag h i = level d (q i) := by
  obtain ⟨d,du⟩ := duplicate a o
  obtain ⟨q,eq⟩ := level_perm d
  refine ⟨d,fun h => ⟨(symbolPerm r S h).trans q,fun i => ?_⟩⟩
  rw [Equiv.trans_apply,eq]
  exact du _

theorem profile (m : Match P S X Y Z W c) (t : tags tag X Y)
    (a : simple tag) (o : Ordered T r tag X Y) (st : stable P T) :
    Profile T.card (rankedP r P) (rankedS r S tag) := by
  have raw (h i) : rankedP r P h i = r.col (P (r.lab.symm h) (r.row.symm i)) := rfl
  have start (i : I) : i.val < T.card ↔ r.row.symm i ∈ T := by
    rw [← o.rows.first,r.row.apply_symm_apply]
  refine ⟨?_,?_,?_,histogram S a o⟩
  · intro h i
    rw [raw,o.cols.first,st (r.lab.symm h) (r.row.symm i),start i]
  · intro h k i e
    simp only [raw,r.col.injective.eq_iff] at e
    unfold rankedS
    apply congrArg r.sym
    rw [t _ _,← m.add,← m.add,e]
  intro h k i j same ri ci ne
  have block := (start i).symm.trans (same.trans (start j))
  have row : r.row (r.row.symm i) ≤ r.row (r.row.symm j) := by simpa using ri
  have diff : r.row.symm i ≠ r.row.symm j ∨
      P (r.lab.symm h) (r.row.symm i) ≠ P (r.lab.symm k) (r.row.symm j) := by
    rcases ne with e|e
    · exact .inl (r.row.symm.injective.ne e)
    exact .inr fun eq => e (congrArg r.col eq)
  exact increasing m o st _ _ _ _ block row ci diff

theorem changeLab (o : Ordered T r tag X Y) (g : Equiv.Perm H) :
    Ordered T {r with lab := g} tag X Y :=
  ⟨o.rows,o.cols,o.tags_lt,o.compressed⟩

end J.Cut.Projected
namespace J.Cut.Projected
open Finset Function Projection
open scoped Classical

variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {tag : I → I}
  {r : Relabel} {F : H → Block} {n : ℕ} {T : Finset I}

theorem rename_matchings (m : Match P S X Y Z W c) (f : Equiv.Perm H) :
    Match (P ∘ f) (S ∘ f) X Y Z W (c ∘ f) := by
  refine ⟨fun h => m.add (f h),fun h => m.dual (f h),m.xi,m.yi,m.zi,m.wi,
    m.diff,m.sz,m.ci.comp f.injective,?_,?_⟩
  · intro h j
    exact (m.cover (f h) (f j)).trans (not_congr f.injective.eq_iff)
  have omitted (x : ℚ) (no : ∀ j, (c ∘ f) j ≠ x) : ∀ j, c j ≠ x := by
    intro j
    obtain ⟨k,rfl⟩ := f.surjective j
    exact no k
  intro u h k ne i lh common rh
  exact m.apart (f h) (f k) (f.injective.ne ne) i
    (lh.imp_left (omitted _)) common (rh.imp_left (omitted _))

theorem sorted_missing (m : Match P S X Y Z W c) (st : stable P T)
    :
    ∃ tag r, simple tag ∧ tags tag X Y ∧ Ordered T r tag X Y ∧
      ∀ g : Equiv.Perm H,
        let u := {r with lab := g}
        Profile T.card (rankedP u P) (rankedS u S tag) := by
  have names : ∃ tag, simple tag ∧ tags tag X Y := by
    rcases labels m with yes|⟨i,j,ij,yes⟩
    · exact ⟨id,.inl rfl,yes⟩
    exact ⟨_,.inr ⟨i,j,ij,rfl⟩,yes⟩
  obtain ⟨tag,sh,t⟩ := names
  have idem : ∀ i, tag (tag i) = tag i := by
    rcases sh with rfl|⟨i,j,_,rfl⟩
    · exact fun _ => rfl
    exact idempotent i j
  obtain ⟨r,ord,_⟩ := ranked m t idem T (Equiv.refl _)
  refine ⟨tag,r,sh,t,ord,?_⟩
  intro g u
  exact profile m t sh (changeLab ord g) st

structure Regular (p : Fam) : Prop where
  distinct : Injective p

theorem regular (m : Match P S X Y Z W c) (r : Relabel) : Regular (rankedP r P) := by
  constructor
  intro h k same
  by_contra ne
  have neq : r.lab.symm h ≠ r.lab.symm k := r.lab.symm.injective.ne ne
  obtain ⟨i,hi⟩ := (m.cover (r.lab.symm h) (r.lab.symm k)).mpr (Ne.symm neq)
  have u := Equiv.congr_fun same (r.row i)
  simp only [rankedP, Equiv.trans_apply, Equiv.symm_apply_apply] at u
  have eq := r.col.injective u
  rw [eq] at hi
  exact (m.cover (r.lab.symm k) (r.lab.symm k)).mp ⟨_,hi⟩ rfl
end J.Cut.Projected
namespace J.Cut.Projected
open Finset Function Projection

/- Equal totals on a block rule out strict componentwise domination
under any reordering of its positions. -/
def Balanced (n : ℕ) (s : H → I → I) :=
  ∀ h k (b : Equiv.Perm I),
    (∀ i, (b i).val < n ↔ i.val < n) →
    (∀ i, n ≤ i.val → s h i ≤ s k (b i)) →
    ∀ i, n ≤ i.val → s h i = s k (b i)

theorem balanced {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {tag : I → I}
    {T : Finset I} {r : Relabel}
    (m : Match P S X Y Z W c) (st : stable P T) (o : Ordered T r tag X Y) :
    Balanced T.card (rankedS r S tag) := by
  let p := rankedP r P
  let s := rankedS r S tag
  let D := univ.filter fun i : I => ¬i.val < T.card
  let x := X ∘ r.row.symm
  let y := Y ∘ r.col.symm
  let z := fun h i => x i + y (p h i)
  have order (h k : H) (i j) : s h i < s k j ↔ z h i < z k j := by
    simp only [s,rankedS,o.tags_lt,← m.add,z,x,y,comp_apply,p,rankedP,
      Equiv.trans_apply,Equiv.symm_apply_apply]
  have cut (h) (i) : p h i ∈ D ↔ i ∈ D := by
    have a : (p h i).val < T.card ↔ i.val < T.card := by
      change (r.col (P (r.lab.symm h) (r.row.symm i))).val < T.card ↔ _
      rw [o.cols.first,st,← o.rows.first,r.row.apply_symm_apply]
    simp only [D,mem_filter,mem_univ,true_and,a]
  have total (h) : (∑ i ∈ D, z h i) = (∑ i ∈ D, x i) + ∑ i ∈ D, y i := by
    simp only [z,sum_add_distrib,cut_total y (cut h)]
  intro h k b stays le i hi
  have bb (j) : b j ∈ D ↔ j ∈ D := by simp only [D,mem_filter,mem_univ,true_and,stays]
  have small (j) (hj : j ∈ D) : z h j ≤ z k (b j) :=
    le_of_not_gt (mt (order k h (b j) j).mpr (le j (not_lt.mp (mem_filter.mp hj).2)).not_gt)
  have eq : (∑ j ∈ D, z h j) = ∑ j ∈ D, z k (b j) := by
    rw [cut_total (z k) bb,total,total]
  have same := (sum_eq_sum_iff_of_le small).mp eq i (mem_filter.mpr ⟨mem_univ _,hi.not_gt⟩)
  exact le_antisymm (le i hi) (le_of_not_gt (mt (order h k i (b i)).mp same.not_lt))

end J.Cut.Projected
end

section
namespace J.Cut.Projected
open Finset Function Projection
open scoped Classical

/- Equality of the restrictions within each block is preserved by
independent rank permutations of the row and column names. -/
def part (p : Fam) (T : Finset I) (h : H) := fun i : ↥T => p h i

structure TripleCounts (p : Fam) (T : Finset I) : Prop where
  large : 5 ≤ (univ.image (part p (univ \ T))).card
  lower : 3 ≤ (univ.image (part p T)).card
  upper : (univ.image (part p T)).card ≤ 5
  repeats : ∀ A : Finset H, (∀ i ∈ A, ∀ j ∈ A, part p T i = part p T j) → A.card ≤ 3

theorem image_kernel {A B : Type} [DecidableEq A] [DecidableEq B]
    (f : H → A) (g : H → B)
    (e : ∀ h k, f h = f k ↔ g h = g k) :
    (univ.image f).card = (univ.image g).card := by
  have pick : ∀ x ∈ univ.image f, ∃ h, f h = x := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_image.mp hx
    exact ⟨i,hi⟩
  choose q hq using pick
  refine card_bij (fun x hx => g (q x hx)) ?_ ?_ ?_
  · exact fun _ _ => mem_image_of_mem _ (mem_univ _)
  · intro x hx y hy eq
    exact (hq x hx).symm.trans (((e _ _).mpr eq).trans (hq y hy))
  intro y hy
  obtain ⟨h,_,rfl⟩ := mem_image.mp hy
  have mem := mem_image_of_mem f (mem_univ h)
  exact ⟨f h,mem,(e _ _).mp (hq _ mem)⟩

theorem same_part {T U : Finset I} {r : Relabel} (P : Fam) (idLab : r.lab = Equiv.refl _)
    (maps : ∀ i, r.row i ∈ U ↔ i ∈ T) (h k : H) :
    part P T h = part P T k ↔ part (rankedP r P) U h = part (rankedP r P) U k := by
  have eq (a : H) (i : I) : rankedP r P a (r.row i) = r.col (P a i) := by
    simp [rankedP,idLab]
  constructor
  · intro same
    funext i
    obtain ⟨i,hi⟩ := i
    obtain ⟨j,rfl⟩ := r.row.surjective i
    have u : P h j = P k j := congrFun same ⟨j,(maps _).mp hi⟩
    exact (eq h j).trans ((congrArg r.col u).trans (eq k j).symm)
  intro same
  funext i
  have u : rankedP r P h (r.row i) = rankedP r P k (r.row i) :=
    congrFun same ⟨r.row i,(maps _).mpr i.property⟩
  rw [eq,eq] at u
  exact r.col.injective u

theorem TripleCounts.transfer {P : Fam} {T U : Finset I} {r : Relabel}
    (a : TripleCounts P T) (idLab : r.lab = Equiv.refl _)
    (maps : ∀ i, r.row i ∈ U ↔ i ∈ T) :
    TripleCounts (rankedP r P) U := by
  have e := same_part P idLab maps
  have e' := same_part P idLab (T:=univ \ T) (U:=univ \ U)
    (fun i => by simp only [mem_sdiff,mem_univ,true_and,maps])
  have big := image_kernel _ _ e'
  have small := image_kernel _ _ e
  exact ⟨a.large.trans big.le,a.lower.trans small.le,small.ge.trans a.upper,
    fun A h => a.repeats A (fun i hi j hj => (e i j).mpr (h i hi j hj))⟩

def triple := univ.filter fun i : I => ¬i.val < 4

end J.Cut.Projected
end

section
namespace DiffWalk.Fill
def perms (a b c : Nat) : List (Nat × Nat × Nat) :=
  [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]
def put (x y : Nat × Nat × Nat) : Nat :=
  4+x.1+8*y.1 + 64*(4+x.2.1+8*y.2.1) + 4096*(4+x.2.2+8*y.2.2)
def col (a i : Nat) := (a >>> (6*i))%8
def sym (a i : Nat) := (a >>> (6*i+3))%8
def mono (a i b j : Nat) :=
  if i > j || col a i > col b j then true
  else if i == j && col a i == col b j then sym a i == sym b j
  else decide (sym a i < sym b j)
def cell (a i b j : Nat) := mono a i b j && mono b j a i
def pair (a b : Nat) :=
  cell a 0 b 0 && cell a 0 b 1 && cell a 0 b 2 &&
  cell a 1 b 0 && cell a 1 b 1 && cell a 1 b 2 &&
  cell a 2 b 0 && cell a 2 b 1 && cell a 2 b 2
def options (d : Nat) :=
  (((perms 0 1 2).flatMap fun x =>
    (perms (d%8) ((d >>> 3)%8) ((d >>> 6)%8)).map (put x)).filter fun a => pair a a).eraseDups
def big (w i : Nat) := (w >>> (33*i))%16777216
def trip (w i : Nat) := (w >>> (33*i+24))%512
def row (w i a : Nat) := big w i + 16777216*a
def pack (z : List Nat) := z.foldr (fun x y => x + 4398046511104*y) 0
def Fills (C S : List Nat) : Prop :=
  ∀ w ∈ S, ∀ a b c d e f : Nat,
    a ∈ options (trip w 0) → b ∈ options (trip w 1) →
    c ∈ options (trip w 2) → d ∈ options (trip w 3) →
    e ∈ options (trip w 4) → f ∈ options (trip w 5) →
    [a,b,c,d,e,f].Pairwise (fun i j => pair i j = true) →
    [row w 0 a,row w 1 b,row w 2 c,row w 3 d,row w 4 e,row w 5 f].Nodup →
    pack [row w 0 a,row w 1 b,row w 2 c,row w 3 d,row w 4 e,row w 5 f] ∈ C
theorem merge {C S T : List Nat} (p : Fills C S) (q : Fills C T) : Fills C (S ++ T) :=
  fun w hw => (List.mem_append.mp hw).elim (p w) (q w)
end DiffWalk.Fill
end

section
namespace DiffWalk.Fill

theorem chunkIndex (L : List Nat) (k r : Nat) (bound : ∀ x ∈ L, x < 4398046511104)
    (e : L[k]? = some r) : (pack L >>> (42*k)) % 4398046511104 = r := by
  induction L generalizing k with
  | nil => simp at e
  | cons x xs ih =>
    have hx := bound x List.mem_cons_self
    have p : pack (x :: xs) = x + 4398046511104 * pack xs := rfl
    cases k with
    | zero =>
      have eq : x = r := Option.some.inj e
      rw [Nat.mul_zero,Nat.shiftRight_zero,p,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,eq]
    | succ k =>
      have q : pack (x :: xs) >>> 42 = pack xs := by
        rw [p,Nat.shiftRight_eq_div_pow,show (2:Nat)^42 = 4398046511104 by decide,
          Nat.add_comm,Nat.mul_add_div (by decide),Nat.div_eq_of_lt hx,Nat.add_zero]
      rw [Nat.mul_succ,Nat.add_comm,Nat.shiftRight_add,q]
      exact ih k (fun t h => bound t (List.mem_cons_of_mem _ h)) e

theorem chunk (r : Fin 6 → Nat) (hr : ∀ h, r h < 4398046511104) (h : Fin 6) :
    (pack [r 0,r 1,r 2,r 3,r 4,r 5] >>> (42*h.val)) % 4398046511104 = r h := by
  apply chunkIndex
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> exact hr _
  have all : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
  rcases all h with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end DiffWalk.Fill
end

section
namespace DiffWalk.Orbit
inductive Tree where
| leaf (xs : List Nat)
| fork (a b : Tree)
def Tree.items : Tree → List Nat
| .leaf l => l
| .fork a b => a.items ++ b.items
def Tree.lookup : Tree → Nat → Option Nat
| .leaf l, n => l[n]?
| .fork a b, n => if n % 2 = 0 then a.lookup (n/2) else b.lookup (n/2)
theorem Tree.found {t : Tree} {k x : Nat} (h : t.lookup k = some x) : x ∈ t.items := by
  induction t generalizing k with
  | leaf l => exact List.mem_of_getElem? h
  | fork a b i j =>
    rw [Tree.items, List.mem_append]
    rw [lookup] at h
    split at h
    · exact .inl (i h)
    · exact .inr (j h)

def num (f i : Nat) := (f >>> (3*i)) % 8
def atCell (n h i : Nat) := (n >>> (6*(7*h+i))) % 64
def every (p : Nat → Bool) : Nat → Bool
| 0 => true
| n+1 => p n && every p n
theorem all_of {p : Nat → Bool} {n : Nat} (h : every p n = true) (i : Nat) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e ▸ h.1
    exact ih h.2 (by omega)
def perm (n f inv : Nat) := every (fun i => decide (num f i < n) && num inv (num f i) == i) n
theorem good {n f inv : Nat} (h : perm n f inv = true) :
    ∃ a : Fin n → Fin n, (∀ i j, a i = a j → i = j) ∧ (∀ i, (a i).val = num f i.val) := by
  have ok (i : Fin n) : num f i.val < n ∧ num inv (num f i.val) = i.val := by
    have e := all_of h i.val i.isLt
    simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using e
  refine ⟨fun i => ⟨num f i.val,(ok i).1⟩,?_,fun i => rfl⟩
  intro i j e
  have z : num f i.val = num f j.val := congrArg Fin.val e
  exact Fin.ext ((ok i).2.symm.trans ((congrArg (num inv) z).trans (ok j).2))
def test (a b g r c t : Nat) :=
  every (fun h => every (fun i =>
    let v := atCell a h i
    atCell b (num g h) (num r i) == num c (v%8) + 8*num t (v/8)) 7) 6
def verify (a b w : Nat) :=
  if a == b then true else
  perm 6 w (w >>> 81) && perm 7 (w >>> 18) (w >>> 99) &&
  perm 7 (w >>> 39) (w >>> 120) && perm 7 (w >>> 60) (w >>> 141) &&
  test a b w (w >>> 18) (w >>> 39) (w >>> 60)
def Same (a b : Nat) : Prop :=
  ∃ (g : Fin 6 → Fin 6) (r c t : Fin 7 → Fin 7),
    (∀ i j, g i = g j → i = j) ∧ (∀ i j, r i = r j → i = j) ∧
    (∀ i j, c i = c j → i = j) ∧ (∀ i j, t i = t j → i = j) ∧
    ∀ (h : Fin 6) (i j u : Fin 7), atCell a h.val i.val = j.val + 8*u.val →
       atCell b (g h).val (r i).val = (c j).val + 8*(t u).val
theorem valid {a b w : Nat} (h : verify a b w = true) : Same a b := by
  unfold verify at h
  split at h
  · rename_i e
    have : a = b := by simpa using e
    subst b
    exact ⟨id,id,id,id,fun _ _ x => x,fun _ _ x => x,fun _ _ x => x,fun _ _ x => x,fun _ _ _ _ x => x⟩
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hg,hr⟩,hc⟩,ht⟩,hh⟩ := h
  obtain ⟨g,ig,eg⟩ := good hg
  obtain ⟨r,ir,er⟩ := good hr
  obtain ⟨c,ic,ec⟩ := good hc
  obtain ⟨t,it,et⟩ := good ht
  refine ⟨g,r,c,t,ig,ir,ic,it,?_⟩
  intro k i j u e
  rw [eg,er,ec,et]
  have q := all_of (all_of hh k.val k.isLt) i.val i.isLt
  have z := beq_iff_eq.mp q
  have ej : atCell a k.val i.val % 8 = j.val := by omega
  have eu : atCell a k.val i.val / 8 = u.val := by omega
  rw [ej,eu] at z
  exact z
def check (d : Tree) : List Nat → List Nat → Bool
| [], [] => true
| a::l, w::ws => match d.lookup (w >>> 162) with
   | some b => verify a b w && check d l ws
   | none => false
| _, _ => false
def Covers (C L : List Nat) := ∀ a ∈ L, ∃ b ∈ C, Same a b
theorem sound {d : Tree} {L W : List Nat} (ok : check d L W = true) : Covers d.items L := by
  induction L generalizing W with
  | nil => intro a ha; contradiction
  | cons x l ih =>
    cases W with
    | nil => contradiction
    | cons w ws =>
      rw [check] at ok
      cases e : d.lookup (w >>> 162) with
      | none => simp [e] at ok
      | some b =>
        simp only [e,Bool.and_eq_true] at ok
        intro a ha
        rcases List.mem_cons.mp ha with rfl|m
        · exact ⟨b,Tree.found e,valid ok.1⟩
        exact ih ok.2 a m
theorem join {C L R : List Nat} (a : Covers C L) (b : Covers C R) : Covers C (L ++ R) := by
  intro x h
  exact (List.mem_append.mp h).elim (a x) (b x)
theorem joinGroups {C : List Nat} {L : List (List Nat)} {R : List Nat}
    (a : Covers C R) (b : Covers C L.flatten) : Covers C (R :: L).flatten := join a b
end DiffWalk.Orbit
end

section
namespace J.Cut.Projected.Batch3.Geometry

set_option maxHeartbeats 2000000 in
abbrev Labels := Fin 6
set_option maxHeartbeats 2000000 in
abbrev Slots := Fin 7
set_option maxHeartbeats 2000000 in
abbrev Short := Fin 3
set_option maxHeartbeats 2000000 in
abbrev Tables := Labels → Slots → Slots

set_option maxHeartbeats 2000000 in
def tail (i : Short) : Slots := ⟨4+i.val, by omega⟩

set_option maxHeartbeats 2000000 in
def Coherent (x : Labels → Short → Short) (y : Labels → Short → Slots) :=
  ∀ (h k : Labels) (i j : Short), i ≤ j → x h i ≤ x k j →
    if i = j ∧ x h i = x k j then y h i = y k j else y h i < y k j

set_option maxHeartbeats 2000000 in
def Sorted (p s : Tables) : Prop :=
  ∀ (h k : Labels) (i j : Slots), 4 ≤ i.val → 4 ≤ j.val → i ≤ j → p h i ≤ p k j →
    if i = j ∧ p h i = p k j then s h i = s k j else s h i < s k j

set_option maxHeartbeats 2000000 in
def Large (p s : Tables) (w : Nat) :=
  ∀ h : Labels, (∀ i : Slots, i.val < 4 →
    (w >>> (33*h.val+6*i.val)) % 64 = (p h i).val + 8*(s h i).val) ∧
    [(s h 4).val,(s h 5).val,(s h 6).val].Perm
      [(w >>> (33*h.val+24))%8,(w >>> (33*h.val+27))%8,(w >>> (33*h.val+30))%8]

set_option maxHeartbeats 2000000 in
def Unique (w : Nat) (x : Labels → Short → Short) :=
  ∀ h k : Labels, (w >>> (33*h.val))%16777216 = (w >>> (33*k.val))%16777216 →
    x h = x k → h = k

set_option maxHeartbeats 2000000 in
def Fill (candidates : List Nat) (w : Nat) :=
  ∀ (x : Labels → Short → Short) (y : Labels → Short → Slots),
    (∀ h, [x h 0, x h 1, x h 2].Perm [0,1,2]) →
    (∀ h, [(y h 0).val, (y h 1).val,(y h 2).val].Perm
      [(w >>> (33*h.val+24))%8,(w >>> (33*h.val+27))%8,(w >>> (33*h.val+30))%8]) →
    Coherent x y → Unique w x →
    ∃ b ∈ candidates, ∀ h : Labels,
      (b >>> (42*h.val))%16777216 = (w >>> (33*h.val))%16777216 ∧
        ∀ i : Short, (b >>> (42*h.val+24+6*i.val))%64 = 4+(x h i).val+8*(y h i).val

/- Four packed cells can be transported separately. Only the low 24 bits matter. -/
set_option maxHeartbeats 2000000 in
theorem slice (a b u v j : Nat) (e : (a >>> u)%16777216 = (b >>> v)%16777216)
    (hj : j < 4) :
    (a >>> (u+6*j))%64 = (b >>> (v+6*j))%64 := by
  rw [Nat.shiftRight_add,Nat.shiftRight_add]
  generalize a >>> u = x at e ⊢
  generalize b >>> v = y at e ⊢
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl
  · change x%64 = y%64
    omega
  · rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    change x/64%64 = y/64%64
    omega
  · rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    change x/4096%64 = y/4096%64
    omega
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  change x/262144%64 = y/262144%64
  omega

set_option maxHeartbeats 2000000 in
theorem truncated {p s : Tables} {w : Nat} (law : Large p s w)
    (inj : ∀ h k, (∀ i, p h i = p k i) → h = k)
    {x : Labels → Short → Short} (code : ∀ h i, (p h (tail i)).val = 4+(x h i).val) :
    Unique w x := by
  intro h k e eq
  apply inj h k
  intro i
  by_cases hi : i.val < 4
  · have u := slice w w _ _ _ e hi
    rw [(law h).1 i hi,(law k).1 i hi] at u
    exact Fin.ext (by omega)
  let j : Short := ⟨i.val-4,by omega⟩
  have q : i = tail j := Fin.ext (by dsimp [tail,j];omega)
  apply Fin.ext
  rw [q,code,code,eq]

set_option maxHeartbeats 2000000 in
theorem coherent {p s : Tables} {x : Labels → Short → Short}
    (order : Sorted p s)
    (code : ∀ h i, (p h (tail i)).val = 4+(x h i).val) :
    Coherent x (fun h i => s h (tail i)) := by
  intro h k i j ij a
  have row : tail i ≤ tail j := Nat.add_le_add_left ij 4
  have column : p h (tail i) ≤ p k (tail j) := by
    change (p h (tail i)).val ≤ (p k (tail j)).val
    rw [code,code]
    exact Nat.add_le_add_left a 4
  have law := order h k (tail i) (tail j)
    (by change 4 ≤ 4+i.val;omega) (by change 4 ≤ 4+j.val;omega) row column
  have equiv : tail i = tail j ∧ p h (tail i) = p k (tail j) ↔ i = j ∧ x h i = x k j := by
    simp only [Fin.ext_iff,code,show (tail i).val = 4+i.val from rfl,show (tail j).val = 4+j.val from rfl,Nat.add_right_inj]
  simp only [equiv] at law
  exact law

set_option maxHeartbeats 2000000 in
def out (C : List Nat) (p s : Tables) :=
  ∃ b ∈ C, ∀ (h : Labels) (i : Slots),
    DiffWalk.Orbit.atCell b h.val i.val = (p h i).val + 8*(s h i).val

set_option maxHeartbeats 2000000 in
theorem short_perm (x : Short → Short) (inj : ∀ i j, x i = x j → i = j) :
    [x 0,x 1,x 2].Perm [0,1,2] := by
  have finite : ∀ a b c : Short, a ≠ b → a ≠ c → b ≠ c → [a,b,c].Perm [0,1,2] := by
    decide +kernel
  exact finite _ _ _ (fun h => (show (0 : Short) ≠ 1 by decide) (inj _ _ h))
    (fun h => (show (0 : Short) ≠ 2 by decide) (inj _ _ h))
    (fun h => (show (1 : Short) ≠ 2 by decide) (inj _ _ h))

set_option maxHeartbeats 2000000 in
theorem encode {p s : Tables} {w : Nat} {C : List Nat}
    (cut : ∀ h i, (p h i).val < 4 ↔ i.val < 4)
    (perm : ∀ h i j, p h i = p h j → i = j)
    (one : ∀ h k, (∀ i, p h i = p k i) → h = k)
    (order : Sorted p s) (l : Large p s w) (full : Fill C w) : out C p s := by
  have lower (h : Labels) (i : Short) : 4 ≤ (p h (tail i)).val := by
    have a := cut h (tail i)
    have b : (tail i).val = 4+i.val := rfl
    omega
  let x := fun h i => (⟨(p h (tail i)).val - 4,by omega⟩ : Short)
  let y := fun h i => s h (tail i)
  have code (h i) : (p h (tail i)).val = 4 + (x h i).val := by
    have := lower h i
    dsimp only [x]
    omega
  have inj (h i j) (e : x h i = x h j) : i = j := by
    have r : tail i = tail j := perm h _ _ (Fin.ext (by rw [code,code,e]))
    have a : 4+i.val = 4+j.val := congrArg Fin.val r
    exact Fin.ext (Nat.add_left_cancel a)
  obtain ⟨b,hb,e⟩ := full x y (fun h => short_perm _ (inj h))
    (fun h => (l h).2) (coherent order code) (truncated l one code)
  refine ⟨b,hb,?_⟩
  intro h i
  unfold DiffWalk.Orbit.atCell
  by_cases hi : i.val < 4
  · have q := slice _ _ _ _ _ (e h).1 hi
    rw [show 6 * (7*h.val + i.val) = 42*h.val+6*i.val by omega,q,(l h).1 _ hi]
  let j : Short := ⟨i.val-4,by omega⟩
  have eq : i = tail j := Fin.ext (by dsimp [tail,j];omega)
  rw [show 6 * (7*h.val + i.val) = 42*h.val+24+6*j.val by dsimp [j];omega,(e h).2 j,eq,code]

end J.Cut.Projected.Batch3.Geometry
end

section
namespace DiffWalk.Fill
open J.Cut.Projected.Batch3.Geometry

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem pair_order {x y a b : Nat} (h : [x,y].Perm [a,b]) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have m := h.subset (show x ∈ [x,y] by simp)
  simp at m
  rcases m with rfl|rfl
  · exact Or.inl ⟨rfl,by simpa using h.cons_inv⟩
  have yx := h.trans (List.Perm.swap _ _ [])
  exact Or.inr ⟨rfl,by simpa using yx.cons_inv⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem in_perms {x y z a b c : Nat} (h : [x,y,z].Perm [a,b,c]) :
    (x,y,z) ∈ perms a b c := by
  have m := h.subset (show x ∈ [x,y,z] by simp)
  simp at m
  rcases m with rfl|rfl|rfl
  · rcases pair_order h.cons_inv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [perms]
  · have q : [x,y,z].Perm [x,a,c] := h.trans (List.Perm.swap _ _ [_])
    rcases pair_order q.cons_inv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [perms]
  have q : [x,y,z].Perm [x,a,b] :=
    h.trans (List.perm_append_singleton x [a,b])
  rcases pair_order q.cons_inv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [perms]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def enc (x : Short → Short) (y : Short → Slots) :=
  put ((x 0).val,(x 1).val,(x 2).val) ((y 0).val,(y 1).val,(y 2).val)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem enc_eq (x : Short → Short) (y : Short → Slots) :
    enc x y =
    4+(x 0).val+8*(y 0).val + 64*(4+(x 1).val+8*(y 1).val) +
    4096*(4+(x 2).val+8*(y 2).val) := rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem enc_small (x : Short → Short) (y : Short → Slots) : enc x y < 262144 := by
  rw [enc_eq]
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem reads (x : Short → Short) (y : Short → Slots) (i : Short) :
    (enc x y >>> (6*i.val)) % 64 = 4+(x i).val+8*(y i).val := by
  have e := enc_eq x y
  rcases (show ∀ k : Short, k = 0 ∨ k = 1 ∨ k = 2 by decide) i with rfl|rfl|rfl
  · change (enc x y)%64 = _
    omega
  · rw [Nat.shiftRight_eq_div_pow]
    change ((enc x y)/64)%64 = _
    omega
  rw [Nat.shiftRight_eq_div_pow]
  change ((enc x y)/4096)%64 = _
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem columns (x : Short → Short) (y : Short → Slots) (i : Short) :
    col (enc x y) i.val = 4+(x i).val := by
  have := reads x y i
  unfold col
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem symbols (x : Short → Short) (y : Short → Slots) (i : Short) :
    sym (enc x y) i.val = (y i).val := by
  have := reads x y i
  unfold sym
  rw [Nat.shiftRight_add,Nat.shiftRight_eq_div_pow (enc x y >>> (6*i.val))]
  change ((enc x y >>> (6*i.val))/8)%8 = _
  omega

variable {x : Labels → Short → Short} {y : Labels → Short → Slots}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem mono_of (hxy : Coherent x y) (h k : Labels) (i j : Short) :
    mono (enc (x h) (y h)) i.val (enc (x k) (y k)) j.val = true := by
  unfold mono
  rw [columns,columns,symbols,symbols]
  split
  · rfl
  rename_i no
  simp only [Bool.or_eq_true,decide_eq_true_eq] at no
  have prop := hxy h k i j (show i.val ≤ j.val by omega) (show (x h i).val ≤ (x k j).val by omega)
  split
  · rename_i both
    simp only [Bool.and_eq_true,beq_iff_eq] at both
    rw [if_pos (show i = j ∧ x h i = x k j by simp only [Fin.ext_iff];omega)] at prop
    exact beq_iff_eq.mpr (congrArg Fin.val prop)
  rename_i n
  simp only [Bool.and_eq_true,beq_iff_eq] at n
  rw [if_neg (show ¬(i = j ∧ x h i = x k j) by simp only [Fin.ext_iff];omega)] at prop
  exact decide_eq_true prop

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem pair_of (hxy : Coherent x y) (h k : Labels) :
    pair (enc (x h) (y h)) (enc (x k) (y k)) = true := by
  have e (i j : Short) :
      cell (enc (x h) (y h)) i.val (enc (x k) (y k)) j.val = true := by
    rw [cell,mono_of hxy h k i j,mono_of hxy k h j i]
    rfl
  simp only [pair,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨e 0 0,e 0 1⟩,e 0 2⟩,e 1 0⟩,e 1 1⟩,e 1 2⟩,e 2 0⟩,e 2 1⟩,e 2 2⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem three (w h : Nat) :
    (trip w h)%8 = (w >>> (33*h+24))%8 ∧
    ((trip w h) >>> 3)%8 = (w >>> (33*h+27))%8 ∧
    ((trip w h) >>> 6)%8 = (w >>> (33*h+30))%8 := by
  rw [show 33*h+27 = (33*h+24)+3 by omega,
      show 33*h+30 = (33*h+24)+6 by omega,
      Nat.shiftRight_add w (33*h+24) 3,Nat.shiftRight_add w (33*h+24) 6]
  unfold trip
  generalize w >>> (33*h+24) = a
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  change a%512%8 = a%8 ∧ a%512/8%8 = a/8%8 ∧ a%512/64%8 = a/64%8
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem available (hxy : Coherent x y) (h : Labels) (w : Nat)
    (a : [x h 0,x h 1,x h 2].Perm [0,1,2])
    (b : [(y h 0).val,(y h 1).val,(y h 2).val].Perm
      [(w >>> (33*h.val+24))%8,(w >>> (33*h.val+27))%8,(w >>> (33*h.val+30))%8]) :
    enc (x h) (y h) ∈ options (trip w h.val) := by
  have u : [(x h 0).val,(x h 1).val,(x h 2).val].Perm [0,1,2] := a.map Fin.val
  obtain ⟨r,s,t⟩ := three w h.val
  unfold options
  rw [r,s,t]
  apply List.mem_eraseDups.mpr
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,in_perms u,
    List.mem_map.mpr ⟨_,in_perms b,rfl⟩⟩,pair_of hxy h h⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem row_inj {w : Nat} (one : Unique w x) (h k : Labels)
    (e : row w h.val (enc (x h) (y h)) = row w k.val (enc (x k) (y k))) : h = k := by
  unfold row big at e
  have code : enc (x h) (y h) = enc (x k) (y k) := by omega
  apply one h k (by omega)
  funext i
  have eq := columns (x h) (y h) i
  rw [code,columns] at eq
  exact Fin.ext (Nat.add_left_cancel eq.symm)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem bounds (w h : Nat) (a : Short → Short) (b : Short → Slots) :
    row w h (enc a b) < 4398046511104 := by
  have := enc_small a b
  unfold row big
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem hi_lemma (u v : Nat) (i : Short) (h : u % 262144 = v) :
    (u >>> (6*i.val))%64 = (v >>> (6*i.val))%64 := by
  rcases (show ∀ k : Short, k = 0 ∨ k = 1 ∨ k = 2 by decide) i with rfl|rfl|rfl
  · change u%64 = v%64
    omega
  · rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    change u/64%64 = v/64%64
    omega
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  change u/4096%64 = v/4096%64
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem split_row (w b : Nat) (h : Labels) (a : Short → Short) (d : Short → Slots)
    (eq : (b >>> (42*h.val)) % 4398046511104 = row w h.val (enc a d)) :
    (b >>> (42*h.val))%16777216 = (w >>> (33*h.val))%16777216 ∧
      ∀ i : Short, (b >>> (42*h.val+24+6*i.val))%64 = 4+(a i).val+8*(d i).val := by
  unfold row big at eq
  constructor
  · omega
  intro i
  rw [Nat.shiftRight_add b (42*h.val+24),Nat.shiftRight_add b (42*h.val) 24]
  refine (hi_lemma _ _ i ?_).trans (reads a d i)
  rw [Nat.shiftRight_eq_div_pow]
  change ((b >>> (42*h.val))/16777216)%262144 = _
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem materialise {C S : List Nat} (test : Fills C S) {w : Nat} (hw : w ∈ S) :
    J.Cut.Projected.Batch3.Geometry.Fill C w := by
  intro x y colperm tagperm coh one
  let a := fun h => enc (x h) (y h)
  let r := fun h : Labels => row w h.val (a h)
  let labels : List Labels := [0,1,2,3,4,5]
  have mem (h : Labels) : a h ∈ options (trip w h.val) :=
    available coh h w (colperm h) (tagperm h)
  have compatible : (labels.map a).Pairwise (fun i j => pair i j = true) :=
    List.pairwise_map.mpr (List.pairwise_of_forall (fun i j => pair_of coh i j))
  have distinct : (labels.map r).Nodup := by
    apply List.pairwise_map.mpr
    exact (show labels.Nodup by decide).imp (fun {i j} ne eq => ne (row_inj one i j eq))
  have listed : pack (labels.map r) ∈ C :=
    test w hw (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
      (mem 0) (mem 1) (mem 2) (mem 3) (mem 4) (mem 5) compatible distinct
  refine ⟨_,listed,?_⟩
  intro h
  exact split_row w _ h _ _ (chunk r (fun j => bounds w j.val (x j) (y j)) h)
end DiffWalk.Fill
end

section
namespace DiffWalk.Orbit.Batch3
/- Six complete matching rows share a dictionary. Each row packs
seven pairs of three-bit coordinates. -/
def rowBook : Nat := 0xdad3216804f6b4c41a8c1dad12121a4f6b4484849bdad1188894f6b446118cadad1108896f6b444198cada532a6404f694ca9101bda5318ad207694c42b681da512a4096f6944a88653da512a2116f6944a506cada512921a4f6944a4849bda511922b4b694462b44ada5118ac94b694462a253da511846b2b694442b64ada5110a896f6944419acad9d3298804f674c86a013d9d310aa307674c422ac1d9d12a423276744a90263d9d12a2118f6744a62213d9d1294232b6744a488d2d9d1292224f6744a484a3d9d121ac84b674486a213d9d12142b2b6744848ad2d9d120ad12b674482b252d9d120a894f6744811acad9d110aa327674442a263d9d1108ab276744421acad9c56a22307671586b00ad9c36a8404f670da908c1d9c3698804f670d86b012d9c361a804f670d42b881d9c350aa307670d422ac1d9c1692224f6705421acad953298806f654c622ac1d951298886f6544a5a223d951296232b6544a4889bd9512921a8f654486a21bd9512122b6b654482a25bd951206ab276544819acad95118aa327654462a263d951188ab276544621acad9476a22307651d86b00ad9436a8406f650da998c0d9436a6408f650da988c1d9436989b03650da6201bd943696808f650d86b680d94361ac06b650d86a6c0d94361a806f650d82b681d94360a9b07650d81aac1d94359aa303650d66a023d943598ab03650d62b881d94358aa307650d622ac1d941698886f6505a5a223d941692226f6505a486a3d94161a886f650582a25bd941606ab276505819acad94158aa327650562a263d941588ab276505621acad8d1294226f6344a506a3d8d120a916f6344819ad2d8d118a918f6344621ad2d8c76a8404f631da908c1d8c7698804f631d86b012d8c761a804f631d42b881d8c750aa307631d422ac1d8c56a8406f6315a998c0d8c56a6408f6315a988c1d8c56989b036315a6201bd8c5696808f631586b680d8c561ac06b631586a6c0d8c561a806f631582b681d8c560a9b07631581aac1d8c559aa303631566a023d8c5598ab03631562b881d8c558aa3076315622ac1d8c1696234b6305a5089bd8c16941a8f6305850adad8c160a916f6305819ad2d8c158a918f6305621ad2d847692224f611d421acad845698886f6115a5a223d845692226f6115a486a3d84561a886f611582a25bd845606ab276115819acad84558aa327611562a263d845588ab276115621acad843696234b610da5089bd8436941a8f610d850adad84360a916f610d819ad2d84358a918f610d621ad2d6e3216804f5b8c662013d6e31089b075b8c41a8c1d6e12141b2b5b84848693d6e1212126f5b846488d2d6e1188894f5b846118cad6e1108896f5b844198cad6632a6404f598c42b681d6612a4096f5984a88653d6612a2116f5984a48693d661292126f598462b44ad66118ac94b598462a253d6611846b2b598442b64ad66110a896f5984419acad5e1292128f5784811acad5c5aa22307571686b00ad5c3aa42307570ea62013d5c3a1ac04b570e86a013d5c390aa307570e422ac1d549aa21b07552666b00ad547aa22307551e86b00ad543aa8406f550ea6201bd543a96808f550e86a01bd543a06ab07550e62b881d54398aa307550e622ac1d4cba16804f532e662013d4cb9089b07532e41a8c1d4c9aa6404f5326a9101bd4c9aa41b07532666b012d4c998ad207532642b681d4c7aa8404f531ea908c1d4c7a98804f531e86b012d4c7a1a804f531e42b881d4c790aa307531e422ac1d4c5aa8406f5316a998c0d4c5a98806f5316a5a023d4c5a1ada03531686a01bd4c5a06ab07531662b881d4c598aa3075316622ac1d44ba141b2b512e848693d44ba12126f512e6488d2d44b988894f512e6118cad44b908896f512e4198cad449aa4096f5126a8845bd449a921a4f5126a4849bd44998ad12b512662b252d4499846b2b5126419acad447a92224f511ea484a3d447a046b2b511e421acad445a98886f5116a4889bd445a921a8f511686a21bd445a066b2b511662a8c9d445988ab275116621acad443a96234b510ea5089bd443a941a8f510e850adad443a0a916f510e819ad2d44398a918f510e621ad2ba51322116ee944848693ba51212126ee944648493ba5118cd12ae944622253ba51184632ae94442225bba51106632ae9444116cab9d3224404ee74c862013b9d3210124ee74c462013b9d3108d206e74c4228c1b9d31089306e74c4118c2b9d1324098ee744c88463b9d1224096ee744890253b9d1222116ee744888453b9d1222094ee744862213b9d1214232ae7448506cab9d1212234ae744848693b9d1212126ee744848493b9d1212122ee74483344ab9d120cc94ae7446488d2b9d1188d12ae744623252b9d1188894ee7446118cab9d1108d12ae744423252b9d1108c92ae7444228c9b9d1108896ee744422253b9d1108892ee7444198cab9d1104632ae744222253b9d1084632ae70d862013b9c3508a306e54c85a013b953106a306e544ca121bb951326488ee54488825bb951218886ee54485a21bb951216884ee5448506cab9512121b2ae5448486a3b9512121a6ee544848693b951212126ee544833689b951208896ee5448198cab951198886ee544662213b951192234ae5446488cab95118ce226e54462324ab951188a326e5446226c9b951188898ee54462225bb951188894ee54461a8c9b951186632ae5446118cab9511089b26e54442225bb951106a326e5444198cab9456221b06e5158406cab945598c02ae51566200bb945592230ae5152226c1b943728406ee50dc99023b943626406ee50d899013b943624406ee50d8906c1b9436221b06e50d8626c0b943618806ee50d85a01bb943616804ee50d833681b943598c04ae50d66300ab943598a302e50d66201bb943598804ee50d633881b943588da06e50d623481b943588a306e50d6226c1b943586a306e50d423681b9435089b06e50d41a8c1b941726488ee50586221bb941616886ee5058506cab9416121a6ee505848693b94160cda26e50566221bb941598884ee5056488d2b941588a326e5056226c9b941588896ee505622253b941586a326e5056198cab9415089b26e50542225bb941506632ae344c90663b8d12141a6ee344848693b8d1212126ee344833652b8d1188894ee3446198d2b8d1184632ae34442225bb8d1106632ae31d862013b8c7508a306e315ca101bb8c5726408ee31589901bb8c5626404ee31589101bb8c56241b06e3158886c1b8c56189b02e31586201bb8c5616806ee31585a013b8c560cda06e315663012b8c5598c02ae3156628c0b8c5598806ee315662013b8c558ce206e315623681b8c5588d206e3156228c1b8c55889b06e31561a8c1b8c5508da06e3154226c1b8c5506a306e30d899013b8c36245b02e30d89101bb8c36241b06e30d85a013b8c3614806ee30d663480b8c3598c04ae30d662013b8c3588d206e30d6128c1b8c3508da06e30d4226c1b8c3506a306e305c98463b8c1724198ee3058506cab8c16141a6ee305850693b8c16121a4ee30584849bb8c160cd94ae30583345ab8c1592234ae30562245bb8c1588914ee305622253b8c1586634ae3056118cab8c1508916ee30542225bb8c1506634ae3054198cab845726488ee11586221bb845616886ee1158506cab8456121a6ee115848693b84560cda26e11566221bb845598884ee1156488d2b845588a326e1156226c9b845588896ee115622253b845586a326e1156198cab8455089b26e11542225bb845506632ae10dc98463b843724198ee10d8506cab8436141a6ee10d850693b8436121a4ee10d84849bb84360cd94ae10d83345ab843592234ae10d62245bb843588914ee10d622253b843586634ae10d6118cab843508916ee10d42225bb843506634ae10d4198cab8416141b2ae105848693b841612126ee1056488d2b841588894ee1056118cab841508896ee1054198cab763216804edd8c662013b7631089b06dd8c41a8c1b7612141b2add84848693b761212126edd846488d2b761188894edd846118cab761108896edd844198cab6e12141b2adb84848693b6e1212126edb846488d2b6e1188894edb846118cab6e1108896edb844198cab663326404ed98cc9101bb663196804ed98c633481b66310cda06d98c41a6c1b661336484ad984cd844ab661336094ad984cd0689b661334096ad984cc845ab661326484ed984c98253b661324486ed984c906c9b661324096ed984c88653b661322116ed9848506cab6612121a4ed98484849bb66119cc84ad9846488d2b661192126ed984648493b66118cd226d98463344ab66118cc94ad984622253b661186894ed9846118cab6611845b2ad984433689b66110cd92ad98443325ab661108896ed98441a25bb661106894ed9844198cab6611045b2ad784c91223b5e13242326d784c90263b5e1322118ed78489025bb5e1224094ed784888453b5e1222094ed784873212b5e12141b2ad78484849bb5e1212124ed784833489b5e120cd12ad784833252b5e1192234ad784623252b5e1188894ed7846118cab5e1108d12ad784423252b5e1108c92ad78442225bb5e1108894ed7844118cab5c9b34402ad726cc8481b5c5b38402ad716cc8881b5c5b222306d716a888c1b5c5a1cc02ad71686b00ab5c3b28404ed70e862013b5c390ce206d70e4228c1b549b36402ad526cc8681b547b388806d51ece2009b547b38402ad51ecc8881b547b222306d51ea888c1b547a221b06d51e87300ab547a1ac02ad51e66300ab545a221b06d51666300ab543b28406ed50ec998c0b543b26408ed50ec988c1b543a26406ed50e8916c0b543a221b06d50e873680b543a1cc06ad50e86201bb543a16806ed50e85a013b543a0cda06d50e663480b543998c02ad50e66201bb543998804ed50e633881b543988da06d50e6228c1b5439889b06d50e61a8c1b5439089b06d50e41a8c1b4c9b36404ad326cd0681b4c9b26404ed326c9101bb4c9b241b06d326a99013b4c9aa4406ed326a906c1b4c999cc04ad32666b012b4c9996804ed326633481b4c998ad206d326433681b4c990ada06d32641a6c1b4c7b389102d31ece1012b4c7b342206d31eca1013b4c7b246302d31ec91023b4c7b242306d31e89101bb4c7a24404ed31e873480b4c7a1cc04ad31e862013b4c7a16804ed31e833481b4c7988d206d31e433881b4c7908d206d31e4228c1b4c7906a306d316ca101bb4c5b266302d316c99023b4c5b262306d31689901bb4c5a26404ed3168916c0b4c5a24406ed3168906c1b4c5a221b06d316873680b4c5a1cc06ad31686201bb4c5a16806ed31685a013b4c5a0cda06d316663480b4c5998c04ad31666300ab4c5998806ed316662013b4c598ce206d316623681b4c5988d206d3166228c1b4c59889b06d31661a8c1b4c5908da06d3164226c1b4c5906a306d30e899013b4c3a16804ed30e85201bb4c3998804ed30e6128c1b4c3908da06d30e4226c1b4c3906a306d126cd9212b449b341a26d126c9121bb449b24096ed126c88653b449b22116ed1268506cab449a121a4ed12684849bb449992234ad12664849bb449992124ed126633489b44998cd12ad126633252b449988894ed12661a253b449984632ad1266116cab44990cd92ad12642225bb449906896ed12641a253b449906632ad1264116cab447b24488ed11ec908c9b447b24098ed11ec88463b447a24096ed11e88845bb447a22094ed11e873212b447a141b2ad11e848693b447a12126ed11e848493b447a0cd226d11e83344ab447a0cc94ad11e6488d2b447988d12ad11e623252b447988894ed11e6118cab447908c92ad11e42225bb447906632ad11e4118cab445b28486ed116c99223b445b262326d11687321ab445a18886ed11685a213b445a141b2ad11684869bb445a121a4ed11684849bb445a0cda26d116662213b445992234ad116633889b445988a326d116622253b445986632ad1166118cab4459089b26d11642225bb445906a326d1164198cab443b26118ed10ec90663b443a141b2ad10e85069bb443a141a4ed10e848693b443a12126ed10e833652b443a0cd16ad10e6488d2b443988916ed10e622453b443988894ed10e6198d2b443984632ad10e42245bb443908896ed10e4198d2b443906632acd8d85a013b363598804ecd8d4226c1b363506a306cd858506cab3616121a4ecd8584849bb361592234acd85622253b361584632acd8542225bb361506632ac995cd900ab2657321a06c98dcd9012b2637341a06c98dc99013b263724406ec98dc906c1b26359cc04ac98d633481b26350cda06c985c9121bb261724096ec985c88653b261722116ec985633489b26158cd12ac985633252b26150cd92ac95ecd100ab257b321206c956cd900ab255b321a06c94ec99013b253b24406ec94e633481b25390cda06c78dc91023b1e360cd206c785c908c9b1e1724098ec785c88463b1e161cc84ac78583344ab1e160cc94ac766cd100ab1d9b321206c756ce2201b1d5b388026c756ce100ab1d5b322206c756c888c1b1d5a1cc02ac74ece1012b1d3b342206c74ec918c0b1d3b242306c74e873480b1d3a1cc04ac566cd900ab159b321a06c55ece100ab157b322206c55ec888c1b157a1cc02ac54eca101bb153b26408ec54e833681b15398ce206c35eca1013b0d790ce206c356ca101bb0d5b266302c356c99023b0d5a1cda02c356833681b0d598ce2066744a8845b99d118ad12a6544a9921b99512a6096e6544a8825b99512921a6e654462b689995118ac96a654462b24a99511866b2a650da9901b994358ada066315a9901b98c558ada06630da9901398c36a4406e630da906c198c359ac04a630d62b48198c350ada066305a9045b98c158ad14a610da9045b984358ad14a5d8ca99013976310ada065d84a9025b97612a2194e5d84a8845b97612921a4e5d84a4849b976118ad12a5d8462b252976118a894e5d84611aca976110ad92a5d8442a25b97611066b2a5b8cc9901396e3324406e5b8c65a01396e318cd2065b8c43368196e31069b065b84cd921296e1336112a5b84cd825296e13341a265b84cd025a96e1332116a5b84c9921396e1326094e5b84c9121b96e13241b265b84c9025b96e1322194e5b84c8845b96e12141b2a5b8484869396e1212126e5b8467321296e1192234a5b8464849b96e1192124e5b8463348996e118cd12a5b8463325296e1188894e5b8461a25396e1184632a5b846116ca96e110cda265b8443364a96e110cc96a5b8442225b96e1106896e5b8441a25396e1106632a5b844116ca96632a6404e598ca9101b96632a41b06598c66b012966318ad206598c42b68196612b6484a5984ad068996612a6484e5984a9121b96612a41b265984a9025b96612a2194e5984a8845b966119ac84a598462b489966118ad12a598462b252966110ada26598442b64a95e32a4404e578c42b48195e13242b265784ad024a95e12b2094a5784a9921395e12a4486e5784a9121395e12a423265784a906c995e12a4096e5784a9025395e12a2116e5784a8845395e12a2094e5784a7321295e121ac84a578466b21295e118ad226578462b44a95e118ac94a578442b68995e110ad226578442b44a95e110ac94a578442b24a95c5b222b065716a888c195c5a9cc02a571686b00a95612a2096e558462b24a954bb36402a552ecc86819549ab6402a5526ac86819547b2ac806551ec88ac19547ab6402a551ead100a9547ab21a06551eac84819547aacc026551ea9100b9547aa2404e551ea888c19547aa21306551ea802539547a9cc02a551e86b00a954791ac02a551e42b281954790ac90a551e22b4819545ab6402a5516ac86819545aa21b06551666b00a9543b266b02550ea998c09543aa65b02550ea9901b9543aa6404e550ea916c09543aa4406e550ea906c19543a9cda02550e86b680954399ada02550e66b480954399ac04a550e62b681954398ad206550e42b68194cbb36404a532ecd068194cbb26404e532ec9101b94cbb241b06532e67301294cb98cd206532e43368194c9aa6404e5326a9101b94c9aa41b06532666b01294c998ad206532642b68194c7b2ad102531ec91ac094c7b242b06531eae244094c7ab6404a531ead148094c7ab4404a531ead100a94c7ab41a06531ead048194c7ab21206531eab344094c7aa6404e531ea918c094c7aa4408e531ea9101b94c7aa4404e531ea908c194c7aa41b06531ea7348094c7a9cc04a531ea4049b94c7a1ad202531e86b01294c7a0ad206531e66b01294c798ad206531e611ac294c790ada06531e42b48194c5b266b025316ada24094c5ab65a025316ad900a94c5ab21a065316a998c094c5aa65b025316a9901b94c5aa6404e5316a9900b94c5aa45b025316a9101b94c5aa41b065316a886c194c5a9cda025316a4069394c5a1ada02531666b68094c599ad202531666b01294c599ac02a531662b68194c598ad206531642b68194c59066b0a531622b68194c3aa6404e530ea9101b94c3aa41b06530e66b01294c398ad206530e42b681944bb24486e512ec9025b944bb22194e512ec8845b944b98cd226512e63344a944b98cc94a512e43364a9449aa4486e5126a9025b9449aa2194e5126a8845b944998ad226512662b44a944998ac94a512642b64a9447b242b26511ead92129447ab41a26511ea992139447aa4486e511ea912139447aa42326511ea906c99447aa4096e511ea902539447aa2116e511ea884539447aa2094e511ea732129447a1ac84a511e66b212944798ad226511e62b44a944798ac94a511e42b689944790ad226511e42b44a944790ac94a511e42b24a9445b262b265116a9921b9445aa6484e5116a8845b9445aa2096e5116a7321a944598ada26511662b44a944598ac92a511642b6899443aa6404e510ea9101b9443aa41b06510ea9045b944399ac04a510e62b481944398ad14a510e42b68193656a21b064d9566b00a93636a6404e4d8da9101b93636a41b064d8d66b012936358ad2064d8d42b68193616a4096e4d85a8845b93616921a4e4d85a4849b936158ad12a4d8562b25293615846b2a4d85419aca92e7734402a4b9dcc848192e5736402a4b95cc868192e3736404a4b8dcd068192e3726404e4b8dc9101b92e37241b064b8da9901392e36a4406e4b8da906c192e359cc04a4b8d66b01292e3596804e4b8d63348192e358ad2064b8d43368192e350ada064b8d41a6c192e1736484a4b85cd068992e1724486e4b85c9025b92e1722194e4b85c8845b92e16141b2a4b8584869392e1612126e4b856488d292e1592126e4b8564849392e158cd2264b8563344a92e158cc94a4b8562225392e1586894e4b856118ca92e15845b2a4b8543364a92e1508896e4b8541a25b92e1506894e4b854198ca92e15045b2a4b5ecd100a92d7b3212064b56cd900a92d5b321a064b4ecd901292d3b341a064b4ec9901392d3b24406e4b4e63348192d390cda064995ad900a92656b21a06498da9901392636a4406e498da906c1926359ac04a498d62b481926350ada064985a9121b92616a4096e4985a8865392616a2116e498562b489926158ad12a498562b252926150ad92a495ead100a9257ab212064956ad900a9255ab21a06494ea990139253aa4406e494ea906c1925399ac04a494e62b481925390ada064795c88ac191e569cc02a478dc91ac091e37242b06478dad901291e36b4404a478dad100a91e36b41a06478dad048191e36b21206478da9901391e36a4406e478da9101391e36a41b06478da7348091e369cc04a478d66b01291e358ad206478d42b68191e350ad2064785c90ac991e16b6484a4785ad068991e16a4484e4785a908c991e16a4096e4785a9025391e16a2116e4785a8845391e16a2094e4785a7321291e161ac84a478562b44a91e158ac94a478542b48991e150ad12a478542b25291e150ac92a476ecd100a91dbb321206475ead100a91d7ab212064756cab20191d5b222b064756ad900a91d5ab4402a4756ac868191d5ab212064756ab300991d5aa223064756a7300a91d5a1ac02a474ecab44091d3b246b02474ec90ac191d3ab45202474eab344091d3aa46302474ea9101391d3aa42306474ea7348091d3a9cc04a474e86b48091d3a1ac04a474e42b48191616a2096e458562b24a915bb36402a456ecc86819157b3a8806455ecea0099157b222b06455ead100a9157ab21206455ea888c19157a9cc02a455e86b00a9155ab689024556ad900a9155ab21a064556a886c1915599ac02a454ec99ac09153ab65a02454ead900a9153ab21a06454ea9901b9153aa21b06454ea73680915399ac02a454e62b68190d9aa6404e4366a9101b90d9aa41b06436666b01290d998ad206436642b68190d7b242b06435ea7301290d5b266b024356a998c090d5aa6406e4356a9901390d5aa45b024356a9101b90d5aa41b064356a7368090d5a1ada02435666b48090d599ac04a435662b68190d598ad206435642b68190d3aa6404e434ea9101b90d3aa41b06434e66b01290d398ad206434e42b6817761292128ddd84811aca76e1324488ddb84c908c976e1324098ddb84c8846376e1224096ddb8489025376e1222114ddb8488825376e121cc849db848506ca76e1212126ddb8484849376e120cd225db8483344a76e120cc949db846488d276e1188c949db8462225376e11846329db8442344a76e1108c949db8442324a76e1108896ddb8442225376e11046329d98ca91013766310ad205d984c90ac976612b40929d984ac825276612a6484dd984a9121b76612a4484dd984a908c976612a41b25d984a9025b76612a4094dd984a8845b76612a2114dd984a88253766129cc849d98486b212766119ac849d98462b489766118ad129d98462b252766110ada25d98442b489766110ad129d98442b252766110ac929d784a908c975e12a4098dd784a488d275e121ac849d784850aca75e120ac949d526c88ac17549a9cc029d51ea888c17547a1ac029d516a888c17545a1ac029d32ec9102374cba0cd205d326c91ac074c9b242b05d326ad901274c9ab44049d326ad100a74c9ab41a05d326ad048174c9ab21205d326a9901374c9aa4406dd326a9101374c9aa41b05d326a7348074c9a9cc049d32666b01274c998ad205d32642b68174c990ad205d31ea918c074c7aa42305d31e86b48074c7a1ac049d316ca1ac074c5aa8406dd316a998c074c5aa6408dd316a988c174c5aa46301d316a888c174c5a9ce201d316a6201b74c5a1ada01d31686b48074c5a1ac069d31686b00a74c5a0ada05d31662b88174c5988ab05d30ea918c074c3a1ad201d12ec908c9744bb24098dd12ec88463744ba1cc849d12e83344a744ba0cc949d126c90ac97449ab64849d126ad06897449aa4484dd126a908c97449aa4096dd126a902537449aa2116dd126a884537449aa2094dd126a732127449a1ac849d12662b44a744998ac949d12642b489744990ad129d12642b252744990ac929d11ea908c97447a1ac849d116a908c97445aa22305d11686b2127445a1ac029cd95a888c1736561ac029cd8daa101373636a42305cd8da62013736361ac049cd8d86a013736350ae205cd8d42a8c17363508ab05cd85a488937361692128dcd85811aca73615086b29cb95ce220172e57388025cb95ce100a72e57322205cb95c888c172e56a22305cb958886c172e561cc029cb9586b00a72e5598c029cb8dce244072e37384049cb8dcd088172e3728404dcb8dc918c072e3724408dcb8dc908c172e3624406dcb8d89101372e361cd201cb8d87301272e3618804dcb8d85a01372e360cd205cb8d62348172e350ce205cb8d42348172e3508a305cb8d41a8c172e1724488dcb85c908c972e1724098dcb85c8846372e1624096dcb8588845b72e1622094dcb8587321272e16141b29cb8584869372e1612126dcb8584849372e160cd225cb8583344a72e160cc949cb856488d272e1588d129cb8562325272e1588894dcb856118ca72e1508c929cb8542225b72e15066329cb854118ca72d9b344029cb66cc848172d5b222305cb5687300a72d3b24408dcb4e833481726572ac805c995c88ac172656b64029c995ad100a72656b21a05c995ac848172656acc025c995a9100b72656a2404dc995a888c172656a21305c995a80253726569cc029c99586b00a726551ac029c99542b281726550ac909c99522b481726372ad101c98dc91ac072637242b05c98dae244072636b64049c98dad148072636b44049c98dad100a72636b41a05c98dad048172636b21205c98dab344072636a6404dc98da918c072636a4408dc98da9101b72636a4404dc98da908c172636a41b05c98da73480726369cc049c98da4049b726361ad201c98d86b012726360ad205c98d66b012726358ad205c98d611ac2726350ada05c98d42b48172617242b25c985ad921272616b41a25c985a9921372616a4486dc985a9121372616a42325c985a906c972616a4096dc985a9025372616a2116dc985a8845372616a2094dc985a73212726161ac849c98566b212726158ad225c98562b44a726158ac949c98542b689726150ad225c98542b44a726150ac949c98542b24a725bb344029c96ecc84817259ab44029c966ac84817255b2ac901c956c88ac17255ab64029c956ad100a7255ab21a05c956ac84817255aacc901c956a888c17255a9cc029c95686b00a7253b246b01c94ec90ac17253ab64049c94ead100a7253ab41a05c94eac84817253aa6404dc94ea9101b7253aa4404dc94ea906c17253a9cd201c94ea73012725399ac049c94e62b481725390ada05c94e42b48171e56a22305c79586b00a71e36a46301c78da908c171e361ad201c78d86b01271e16a42325c78586b21271d9ab44029c766ac848171d5aa22305c75686b00a71d3ab89101c74ea918c071d3aa42305c74e86b48071d3a1ac049c58da888c1716361ac029c585a888c1716161ac029c56ece100a715bb322205c56ec888c1715ba1cc029c566cea2017159b3a8025c566c88ac17159ab44029c566ac84817159aa22305c566a7300a7159a1ac029c55ea888c17157a902329c55e86b00a7157a122b09c556a888c17155a1ac029c54eca1ac07153aa66301c54ea918c07153aa22305c54ea738807153a1ada01c54e86b4807153a1ac029c36eca101370db90ce205c366c90ac170d9a9cc049c356ca1ac070d5aa66301c356a918c070d5aa22305c356a7388070d5a1ada01c35686b48070d5a1ac029c34ea918c070d3a1ad2015984a8825b566118ac929531ea888c154c7a1ac0295126a8825b544998ac929511ea888c15447a1ac0294d9da888c1536761ac0294d8daa101b53636a663014d8da6201b5363696808d4d8d86b680536361a806d4d8d81aac1536358ae2054d8d62a8c15363588ab054d85a6221b5361692226d4d85a486a3536161a886d4d85819aca536158aa3254d85622ac953615886b294b9dce100a52e773222054b9dc888c152e76a223054b9d87300a52e761ac0294b958886c152e5598c0294b8dca101b52e372663014b8dc9902352e372623054b8d89901b52e3626404d4b8d8916c052e3624406d4b8d8906c152e36221b054b8d87368052e361cc0694b8d86201b52e3616806d4b8d85a01352e360cda054b8d66348052e3598c0494b8d66300a52e3598806d4b8d66201352e358ce2054b8d62368152e3588d2054b8d6228c152e35889b054b8d61a8c152e3508da054b8d4226c152e3506a3054b85ca121b52e1726488d4b85c988c952e161cc8694b8586221b52e1616884d4b858506ca52e16121a6d4b8584869352e1612126d4b8583368952e1598884d4b856488d252e158ce2254b856228c952e1588894d4b856198ca52e158463294b854226c952e1508896d4b8541a8c952e150663294b66cd900a52d9b321a054b5ec888c152d7a1cc029499dc88ac152676a22305499da7300a526761ac0294995ad900a52656b21a054995a886c1526559ac029498dc99ac052636b68901498dad968052636b64029498dac868152636a66301498da996c052636a6406d498da9901352636a6402d498da916c052636a4406d498da906c152636a21b05498da7368052636901a4d498d86b680526359ada01498d66b480526359ac049498d66b00a526358ada05498d62b481526350ada05498d419ac2526348ada054985c98ac952616a6486d4985a9921352616a2116d4985a8825b526169cc869498562b689526158ad129498562b24a526150ada25496ecd900a525bb321a054966ad900a5259ab21a05495ecab2405257b222b05495ead900a5257ab44029495eac86815257ab21205495eab32405257aa22305495ea7300a5257a1ac029494ec99ac05253a9cda014795a888c151e561ac029478dca1ac051e36a8406d478da998c051e36a6408d478da988c151e36a46301478da888c151e369ce201478da6201b51e361ada01478d86b48051e361ac069478d86b00a51e360ada05478d62b88151e3588ab054785a908c951e16a22305478586b21251e161ac029476ece220151dbb388025476ece100a51dbb322205476ec888c151dba1cc0294766cab20151d9b222b054766ad900a51d9ab440294766ac868151d9ab212054766ab300951d9aa223054766a7300a51d9a1ac029475ea888c151d7a1ac0294756a888c151d5a902329475686b00a51d5a122b09474eca1ac051d3aa66301474ea888c151d3a9ce201474e86b68051d3a1ac0294566ada2405159ab640294566ac86815159aa21b05456666b00a5157aa22305455e86b00a5153aa66301454e86b68050dbb28406d436ec998c050dbb26408d436e87368050dba0cda05436e63388150d9b266b014366a998c050d9aa6406d4366a9901350d9aa45b014366a9101b50d9aa41b054366a7368050d9a1ada01436666b48050d999ac049436662b68150d998ad205436642b68150d7b286b01435ea998c050d7aa46301435ea888c150d7a9ce201435e86b68050d7a1ad201435e86b00a50d3aa66301434e86b68033676a42304cd9da62013336761ac048cd9d86a013336750aa304cd9d422ac133656a8406ccd95a6201b3365696808ccd9586a01b3365606ab04cd9562b881336558aa304cd95622ac133616962348cd85a5089b33616941a8ccd85850ada336160a916ccd85819ad2336158a918ccd85621ad232e7728404ccb9d86201332e750ce204cb9d4228c132e5728406ccb95c998c032e5726408ccb95c988c132e5626406ccb958916c032e56221b04cb9587368032e561cc068cb9586201b32e5616806ccb9585a01332e560cda04cb9566348032e5598c028cb9566201b32e5598804ccb9563388132e5588da04cb956228c132e55889b04cb9561a8c132e55089b04cb9541a8c132e3626404ccb8d85a01332e3614806ccb8d66201332e3584a304cb8d42368132e35089b04cb8d41a8c132e1726118ccb85c9066332e16141b28cb8585069b32e16141a4ccb8584869332e1612126ccb8583365232e160cd168cb856488d232e1588916ccb8562245332e1588894ccb856198d232e15846328cb8542245b32e1508896ccb854198d232e15066328cb66cd901232d9b341a04cb66c9901332d9b24406ccb6663348132d990cda04cb5ec9102332d7a0cd204c995c99ac032656a66300c995a996c032656a6406cc995a9901332656a45b00c995a9101b32656a41b04c995a73680326561ada00c99566b680326559ad200c99566b012326558ada04c99562b481326550ada04c98da9901332636a4406cc98da906c1326359ac048c98d62b481326350ada04c985a9901332616a4406cc985a906c132616a4116cc98566b012326158ad204c98562b452326150ada04c96ec99013325bb24406cc96e633481325b90cda04c966a990133259aa4406cc966a906c1325999ac048c96662b481325990ada04c95ec91ac03257b242b04c95ead90123257ab44028c95ead06813257ab21204c95ea990133257aa4406cc95ea910133257aa41b04c95ea734803257a9cc048c95e66b012325798ad204c95e42b681325790ad204c956c99ac03255a9cda00c94ea990133253aa4406cc94ea906c1325399ac048c94e62b481325390ada04c78da918c031e361ad200c76ece101231dbb342204c76ec918c031dbb242304c76e87348031dba1cc048c766cab44031d9b246b00c766c90ac131d9ab45200c766ab344031d9aa46300c766a9101331d9aa42304c766a7348031d9a9cc048c76686b48031d9a1ac048c76642b48131d7ab89100c75ea918c031d7aa42304c75e86b48031d7a1ac048c756ca1ac031d5aa66300c756a888c131d5a9ce200c75686b68031d5a1ac028c56eca101b315bb26408cc56e833681315b98ce204c566c99ac03159ab65a00c566ad900a3159ab21a04c566a9901b3159aa21b04c566a73680315999ac028c56662b6813157b286b00c55ea998c03157aa46300c55ea888c13157a9ce200c55e86b6803157a1ad200c55e86b00a3155aa66300c55686b68030d9aa6404cc366a9101b30d9aa41b04c36666b01230d998ad204c36642b68130d7aa46300c35e86b48030d5aa66300c35686b680
def readRow (v : Nat) := (rowBook >>> (42 * (v % 4096))) % 4398046511104
def readTable (v : Nat) :=
  readRow (v >>> 0) * 1 +
  readRow (v >>> 12) * 4398046511104 +
  readRow (v >>> 24) * 19342813113834066795298816 +
  readRow (v >>> 36) * 85070591730234615865843651857942052864 +
  readRow (v >>> 48) * 374144419156711147060143317175368453031918731001856 +
  readRow (v >>> 60) * 1645504557321206042154969182557350504982735865633579863348609024
def readTables (n v : Nat) :=
  (List.range n).map fun i => readTable ((v >>> (72*i)) % 4722366482869645213696)
def part0 : List Nat := readTables 32 0x3fb8ca8d063563362c3fb8ca8d03fd63362c6338ca8d06353fb62c6338ca8d03fd3fb62c3fb8ca8d06356333f43fb8ca8d03fd6333f46338ca8d06353fb3f46338ca8d03fd3fb3f43f48ca8d063563362c3f48ca8d03fd63362c3f48ca8d06353fb62c3f48ca8d03fd3fb62c62c8ca8d06356333f462c8ca8d03fd6333f462c8ca8d06353fb3f462c8ca8d03fd3fb3f425d8ba8b08ae4b34be4b38ba8b08ae25d4be25d8ba8b08ae4b32684b38ba8b08ae25d2682688ba8b08ae4b34be2688ba8b08ae25d4be4be8ba8b08ae4b32684be8ba8b08ae25d26825d8bb8b38b24b34be4b38bb8b38b225d4be25d8bb8b38b24b32684b38bb8b38b225d2682688bb8b38b24b34be2688bb8b38b225d4be4be8bb8b38b24b32684be8bb8b38b225d268
def part1 : List Nat := readTables 55 0x6248b38bd29762161a2978b38bd62429461a6248b38bd29729461a2978b38bd62462128d6248b38bd29762128d2978b38bd62429428d6248b38bd29729428d2948b38bd62462161a2948b38bd29762161a6218b38bd62429461a6218b38bd29729461a2948b38bd62462128d2948b38bd29762128d6218b38bd62429428d6218b38bd29729428d28d8b38bd62462161a28d8b38bd29762161a28d8b38bd62429461a28d8b38bd29729461a61a8b38bd62462128d61a8b38bd29762128d61a8b38bd62429428d61a8b38bd29729428d3fc8c78cd63462f62a6348c78cd3fc62f62a3fc8c78cd6343f762a6348c78cd3fc3f762a3fc8c78cd63462f3f26348c78cd3fc62f3f23fc8c78cd6343f73f26348c78cd3fc3f73f23f78c78cd63462f62a3f78c78cd3fc62f62a62f8c78cd6343f762a62f8c78cd3fc3f762a3f78c78cd63462f3f23f78c78cd3fc62f3f262f8c78cd6343f73f262f8c78cd3fc3f73f23f28c78cd63462f62a3f28c78cd3fc62f62a3f28c78cd6343f762a3f28c78cd3fc3f762a62a8c78cd63462f3f262a8c78cd3fc62f3f262a8c78cd6343f73f262a8c78cd3fc3f73f23fd8ca8d063563362c6358ca8d03fd63362c3fd8ca8d06353fb62c6358ca8d03fd3fb62c3fd8ca8d06356333f46358ca8d03fd6333f43fd8ca8d06353fb3f46358ca8d03fd3fb3f4
def part2 : List Nat := readTables 55 0x18d8948996121975ff18d8948991a01975ff5ff89489961260918d5ff8948991a060918d5ff89489961219718d5ff8948991a019718d1a289889d61461160561489889d1a26116051a289889d61419f60561489889d1a219f6051a289889d61461119361489889d1a26111931a289889d61419f19361489889d1a219f19319f89889d61461160519f89889d1a261160561189889d61419f60561189889d1a219f60519f89889d61461119319f89889d1a261119361189889d61419f19361189889d1a219f19319389889d61461160519389889d1a261160519389889d61419f60519389889d1a219f60560589889d61461119360589889d1a261119360589889d61419f19360589889d1a219f1932958b08b662261d6186228b08b629561d6182958b08b66222906186228b08b62952906182958b08b662261d28b6228b08b629561d28b2958b08b662229028b6228b08b629529028b2908b08b662261d6182908b08b629561d61861d8b08b662229061861d8b08b62952906182908b08b662261d28b2908b08b629561d28b61d8b08b662229028b61d8b08b629529028b28b8b08b662261d61828b8b08b629561d61828b8b08b662229061828b8b08b62952906186188b08b662261d28b6188b08b629561d28b6188b08b662229028b6188b08b629529028b2978b38bd62462161a
def part3 : List Nat := readTables 18 0x1a08948996126095ff6128948991a06095ff1a08948996121975ff6128948991a01975ff1a089489961260918d6128948991a060918d1a089489961219718d6128948991a019718d1978948996126095ff1978948991a06095ff6098948996121975ff6098948991a01975ff19789489961260918d1978948991a060918d60989489961219718d6098948991a019718d18d8948996126095ff18d8948991a06095ff
def groups : List (List Nat) := [part0,part1,part2,part3]
def candidates := groups.flatten
end DiffWalk.Orbit.Batch3
end

section
namespace J.Cut.Graph

def bits : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, m =>
    if m = 0 then [] else
    let i := m.log2
    i :: bits n (m &&& (2^i-1))

theorem mem_bits {n m i : Nat} (b : m < 2^n) :
    i ∈ bits n m ↔ m.testBit i = true := by
  induction n generalizing m with
  | zero =>
    have : m = 0 := by simp at b; exact b
    simp [bits,this]
  | succ n ih =>
    by_cases h : m = 0
    · simp [bits,h]
    have t : m.log2 < n+1 := (Nat.log2_lt h).mpr b
    have p : 2^m.log2 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
    have a : m &&& (2^m.log2 - 1) < 2^n := by
      have q : 0 < 2^m.log2 := Nat.pow_pos (by decide)
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
    simp only [bits, if_neg h, List.mem_cons, ih a, Nat.testBit_and,
      Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨e,_⟩)
      · exact Nat.testBit_log2 h
      · exact e
    intro e
    have l : i ≤ m.log2 := (Nat.le_log2 h).mpr (Nat.le_of_not_gt fun d => by
      rw [Nat.testBit_lt_two_pow d] at e
      contradiction)
    by_cases f : i = m.log2
    · exact Or.inl f
    · exact Or.inr ⟨e,by omega⟩

def walk (n : Nat) (G : Nat → Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, m => (bits n m).flatMap fun i =>
    (walk n G k (m &&& G i &&& (2^i-1))).map (i :: ·)

theorem mem_walk {n m : Nat} {G : Nat → Nat} (b : m < 2^n) (xs : List Nat)
    (ord : xs.Pairwise (· > ·))
    (v : ∀ i ∈ xs, m.testBit i = true)
    (e : ∀ i ∈ xs, ∀ j ∈ xs, j < i → (G i).testBit j = true) :
    xs ∈ walk n G xs.length m := by
  induction xs generalizing m with
  | nil => simp [walk]
  | cons i xs ih =>
    obtain ⟨l,o⟩ := List.pairwise_cons.mp ord
    rw [List.length_cons, walk]
    refine List.mem_flatMap.mpr ⟨i,(mem_bits b).mpr (v i (by simp)),List.mem_map.mpr ⟨xs,?_,rfl⟩⟩
    refine ih (Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_left Nat.and_le_left) b) o ?_ ?_
    · intro j hj
      have u := List.mem_cons_of_mem i hj
      simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨v j u,e i (by simp) j u (l j hj)⟩,l j hj⟩
    · exact fun a ha c hc => e a (List.mem_cons_of_mem i ha) c (List.mem_cons_of_mem i hc)

end J.Cut.Graph
end

section
namespace J.Cut.Graph.Low
def look (table m : Nat) :=
  (table >>> (13*((m ^^^ (m-1))%5309))) &&& 8191

def scan (table n : Nat) : Nat → Nat → List Nat
  | 0, m => bits n m
  | k+1, m =>
    if m = 0 then [] else
    let i := look table m
    let r := m &&& (m-1)
    if (r ||| 2^i) = m then i :: scan table n k r
    else bits n m

theorem mem_scan {table n m j : Nat} (k : Nat) (b : m < 2^n) :
    j ∈ scan table n k m ↔ m.testBit j = true := by
  induction k generalizing m with
  | zero => exact mem_bits b
  | succ k ih =>
    by_cases h : m = 0
    · simp [scan,h]
    let r := m &&& (m-1)
    let i := look table m
    have b' : r < 2^n := Nat.lt_of_le_of_lt Nat.and_le_left b
    simp only [scan, if_neg h]
    by_cases e : r ||| 2^i = m
    · rw [if_pos e, List.mem_cons, ih b']
      have u := congrArg (fun a : Nat => a.testBit j) e
      change (r ||| 2^i).testBit j = m.testBit j at u
      rw [← u,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
      exact or_comm.trans (or_congr Iff.rfl eq_comm)
    · rw [if_neg e]; exact mem_bits b

def visit (table n : Nat) (G : Nat → Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, m => (scan table n 180 m).flatMap fun i =>
    (visit table n G k (m &&& G i)).map (i :: ·)

theorem mem_visit {table n m : Nat} {G : Nat → Nat} (b : m < 2^n) (xs : List Nat)
    (ord : xs.Pairwise (· > ·)) (v : ∀ i ∈ xs, m.testBit i = true)
    (e : ∀ i ∈ xs, ∀ j ∈ xs, j < i → (G i).testBit j = true) :
    xs ∈ visit table n G xs.length m := by
  induction xs generalizing m with
  | nil => simp [visit]
  | cons i xs ih =>
    obtain ⟨l,o⟩ := List.pairwise_cons.mp ord
    rw [List.length_cons, visit]
    refine List.mem_flatMap.mpr ⟨i,(mem_scan _ b).mpr (v i (by simp)),List.mem_map.mpr ⟨xs,?_,rfl⟩⟩
    refine ih (Nat.lt_of_le_of_lt Nat.and_le_left b) o ?_ ?_
    · intro j hj
      have u := List.mem_cons_of_mem i hj
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨v j u,e i (by simp) j u (l j hj)⟩
    · exact fun a ha c hc => e a (List.mem_cons_of_mem i ha) c (List.mem_cons_of_mem i hc)

end J.Cut.Graph.Low
end

section
namespace J.Cut.Ordered.Two.Local
def coord (x i : Nat) := (x >>> (3*i)) % 8
def compatible (i p s j q t : Nat) : Bool :=
  if i = j ∧ p = q then s == t
  else if i ≤ j ∧ p ≤ q then decide (s < t)
  else if j ≤ i ∧ q ≤ p then decide (t < s)
  else true

namespace GraphTable
def union (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => union f n ||| f n

theorem union_mem {i n j : Nat} {f : Nat → Nat} (b : i < n)
    (h : (f i).testBit j = true) : (union f n).testBit j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [union,Nat.testBit_or,Bool.or_eq_true]
    by_cases eq : i = n
    · subst i; exact Or.inr h
    exact Or.inl (ih (by omega))

end GraphTable
def digits (w : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => x + 2^w * digits w xs

end J.Cut.Ordered.Two.Local
end

section
namespace J.Cut.Projected.Batch3
open J.Cut.Ordered.Two.Local J.Cut.Graph
open J.Cut.Ordered.Two.Local.GraphTable

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def key4 (a b c d : Nat) := a + 8*b + 64*c + 512*d
set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def seed (i j x : Nat) :=
  if coord x i < coord x j then 2^(4*i+j) else 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def asc4 (x : Nat) :=
  seed 0 1 x ||| seed 0 2 x ||| seed 0 3 x ||| seed 1 2 x ||| seed 1 3 x ||| seed 2 3 x

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def cols : List Nat := [1672,1224,1616,720,1112,664,1665,1217,1553,209,1049,153,1602,706,1546,202,538,90,1091,643,1035,139,531,83]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def levels (d : Nat) := (List.range 7).map (fun i => if d < i then i-1 else i)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def leftover (d a b c e : Nat) := ((((levels d).erase a).erase b).erase c).erase e
set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def named (p s i : Nat) := coord p i + 8*coord s i
set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def weave (p s : Nat) :=
  named p s 0 + 64 * named p s 1 + 4096 * named p s 2 + 262144 * named p s 3 +
  16777216 * (s >>> 12)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def column (v i : Nat) := (v >>> (6*i)) % 8
set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def symbol (v i : Nat) := (v >>> (6*i+3)) % 8
set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def tail (v : Nat) := v >>> 24
set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def triple (w : Nat) := [coord w 0,coord w 1,coord w 2]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
structure Cards where
  n : Nat
  bands : List (List (Nat × Nat))
  bank : Nat
  indices : Nat

namespace Cards
variable (C : Cards)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def desc (i : Nat) := (C.bank >>> (21*i)) % 2097152
set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def pick (k : Nat) := (C.indices >>> (10*k)) % 1024
set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def test (d a b c e : Nat) :=
  let r := leftover d a b c e
  if r.length = 3 then
    let k := key4 a b c e
    let j := C.pick k
    let s := C.desc j
    decide (j < C.n) && (s % 4096 == k) && (triple (s >>> 12) == r)
  else true

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def valid (d : Nat) :=
  (List.range 7).all fun a => (List.range 7).all fun b =>
    (List.range 7).all fun c => (List.range 7).all fun e => C.test d a b c e

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def sorted :=
  C.bands.flatten.all fun y => y.2 == asc4 y.1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def expand :=
  C.bands.flatMap fun L =>
    cols.flatMap fun p => L.filterMap fun y =>
      if asc4 p &&& y.2 = asc4 p then some (weave p y.1) else none
end Cards

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def ordered (l r : Nat) :=
  decide (coord l 0 ≤ coord r 0 ∧ coord l 1 ≤ coord r 1 ∧ coord l 2 ≤ coord r 2)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def equalSizes (l r : Nat) :=
  (l == r) || (!(ordered l r) && !(ordered r l))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
structure Net where
  n : Nat
  rows : Nat
  raw : Nat
  first : Nat
  second : Nat
  third : Nat
  fourth : Nat
  k : Nat
  names : Nat
  position : Nat
  typeInc : Nat
  typeAdj : Nat
  lookup : Nat

namespace Net
variable (G : Net)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def get (i : Nat) := (G.rows >>> (33*i)) % 8589934592

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def owns (i p s : Nat) :=
  (G.raw >>> (G.n * (28*i+7*p+s))) &&& (2^G.n-1)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def mask (i p s : Nat) :=
  let block := if i = 0 then G.first else if i = 1 then G.second else
    if i = 2 then G.third else G.fourth
  (block >>> (G.n * (7*p+s))) &&& (2^G.n-1)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def accept (i p s j : Nat) :=
  union (fun q => union (fun t =>
    if compatible i p s j q t then G.owns j q t else 0) 7) 4

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def expected (i p s : Nat) :=
  G.accept i p s 0 &&& G.accept i p s 1 &&& G.accept i p s 2 &&& G.accept i p s 3

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def checkCells :=
  (List.range G.n).all fun j => (List.range 4).all fun i =>
    let w := G.get j
    decide (column w i < 4) && decide (symbol w i < 7) &&
    (G.owns i (column w i) (symbol w i)).testBit j

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def checkMasks :=
  (List.range 4).all fun i => (List.range 4).all fun p =>
    (List.range 7).all fun s => G.mask i p s == G.expected i p s

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def name (i : Nat) := (G.names >>> (9*i)) % 512

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def pos (t : Nat) := (G.position >>> (6*t)) % 64

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def inc (i : Nat) := (G.typeInc >>> (G.n*i)) &&& (2^G.n-1)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def like (i : Nat) := (G.typeAdj >>> (G.n*i)) &&& (2^G.n-1)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def allLike (i : Nat) :=
  union (fun j => if equalSizes (G.name i) (G.name j) then G.inc j else 0) G.k
set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def checkColors :=
  (List.range G.n).all fun j =>
    let d := tail (G.get j)
    let i := G.pos d
    decide (i < G.k) && (G.name i == d) && (G.inc i).testBit j
set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def checkLike :=
  (List.range G.k).all fun i => G.like i == G.allLike i

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def atRow (v i : Nat) := G.mask i (column v i) (symbol v i)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def above (i : Nat) :=
  let v := G.get i
  (G.atRow v 0 &&& G.atRow v 1 &&& G.atRow v 2 &&& G.atRow v 3 &&&
   G.like (G.pos (tail v))) &&& ((2^G.n-1) ^^^ (2^(i+1)-1)) &&& (2^G.n-1)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def climb (L n : Nat) (f : Nat → Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, M => (Low.scan L n 256 M).flatMap fun i =>
    (climb L n f k (M &&& f i)).map (i :: ·)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def five :=
  (List.range G.n).flatMap fun i =>
    (climb G.lookup G.n G.above 4 (G.above i)).map (i :: ·)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def commonAbove : List Nat → Nat
  | [] => 2^G.n - 1
  | i::is => G.above i &&& commonAbove is

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def many (B : List (List Nat)) :=
  B.flatMap fun L =>
    (Low.scan G.lookup G.n 180 (G.commonAbove L)).map (fun i => L ++ [i])

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def dup (B : List (List Nat)) :=
  B.flatMap fun L => L.map fun i => L ++ [i]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def packed (L : List Nat) := digits 33 (L.map G.get)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
def result (B S : List (List Nat)) :=
  ((dup B).map G.packed) ++ S.map G.packed

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
structure Sound : Prop where
  cells : G.checkCells = true
  masks : G.checkMasks = true
  colors : G.checkColors = true
  like : G.checkLike = true

end Net

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
structure Certified (d : Nat) (C : Cards) (G : Net) (B S : List (List Nat)) (out : List Nat) : Prop where
  valid : C.valid d = true
  incidence : (List.range C.n).map C.desc = C.bands.flatten.map Prod.fst
  sorted : C.sorted = true
  count : (List.range G.n).map G.get = C.expand
  ok : G.Sound
  all5 : G.five = B
  output : (Net.dup B).map G.packed = out

end J.Cut.Projected.Batch3
end

section
namespace J.Cut.Projected.Batch3
open J.Cut.Ordered.Two.Local J.Cut.Graph
open J.Cut.Ordered.Two.Local.GraphTable

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def Near (u v : Nat) : Prop :=
  (∀ i < 4, ∀ j < 4,
    compatible i (column u i) (symbol u i) j (column v j) (symbol v j) = true) ∧
  equalSizes (tail u) (tail v) = true

namespace Net
variable {G : Net} {x y : Nat}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem Sound.cell_mask (ok : G.Sound) (hx : x < G.n) (hy : y < G.n)
    (h : Near (G.get x) (G.get y)) (i : Nat) (hi : i < 4) :
    (G.atRow (G.get x) i).testBit y = true := by
  have rows := ok.cells
  have masks := ok.masks
  simp only [checkCells,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq] at rows
  simp only [checkMasks,List.all_eq_true,List.mem_range,beq_iff_eq] at masks
  have acc (j : Nat) (hj : j < 4) :
      (G.accept i (column (G.get x) i) (symbol (G.get x) i) j).testBit y = true := by
    obtain ⟨⟨hc,hs⟩,hr⟩ := rows y hy j hj
    unfold accept
    apply union_mem hc
    apply union_mem hs
    rw [if_pos (h.1 i hi j hj)]
    exact hr
  unfold atRow
  have pr := (rows x hx i hi).1
  rw [masks _ hi _ pr.1 _ pr.2]
  simp only [expected,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨⟨⟨acc 0 (by decide),acc 1 (by decide)⟩,acc 2 (by decide)⟩,acc 3 (by decide)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem Sound.like_mask (ok : G.Sound) (hx : x < G.n) (hy : y < G.n)
    (h : Near (G.get x) (G.get y)) :
    (G.like (G.pos (tail (G.get x)))).testBit y = true := by
  have r := ok.colors
  have m := ok.like
  simp only [checkColors,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq] at r
  simp only [checkLike,List.all_eq_true,List.mem_range,beq_iff_eq] at m
  obtain ⟨⟨bx,ex⟩,_⟩ := r x hx
  obtain ⟨⟨by',ey⟩,v⟩ := r y hy
  rw [m _ bx,allLike]
  apply union_mem by'
  rw [ex,ey,if_pos h.2]
  exact v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem Sound.adjacent (ok : G.Sound) (hx : x < G.n) (hy : y < G.n)
    (lt : x < y) (h : Near (G.get x) (G.get y)) : (G.above x).testBit y = true := by
  have eq : (((2^G.n-1) ^^^ (2^(x+1)-1)) : Nat).testBit y = true := by
    simp only [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      decide_eq_true hy,decide_eq_false (show ¬ y < x+1 by omega)]
    rfl
  simp only [above,Nat.testBit_and,Bool.and_eq_true]
  have rows := ok.cell_mask hx hy h
  exact ⟨⟨⟨⟨⟨⟨rows 0 (by decide),rows 1 (by decide)⟩,rows 2 (by decide)⟩,
    rows 3 (by decide)⟩,ok.like_mask hx hy h⟩,eq⟩,by
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; exact hy⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem above_bound (G : Net) (x : Nat) : G.above x < 2^G.n := by
  have p : 0 < 2^G.n := Nat.pow_pos (by decide)
  unfold above
  exact Nat.lt_of_le_of_lt Nat.and_le_right (show 2^G.n-1 < 2^G.n by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem common_bound (G : Net) (L : List Nat) : G.commonAbove L < 2^G.n := by
  induction L with
  | nil =>
    have p : 0 < 2^G.n := Nat.pow_pos (by decide)
    rw [commonAbove]; omega
  | cons i L ih =>
    rw [commonAbove]; exact Nat.lt_of_le_of_lt Nat.and_le_right ih

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem climb_mem {table n m : Nat} {f : Nat → Nat} (b : m < 2^n) (xs : List Nat)
    (ord : xs.Pairwise (· < ·)) (v : ∀ i ∈ xs, m.testBit i = true)
    (e : ∀ i ∈ xs, ∀ j ∈ xs, i < j → (f i).testBit j = true) :
    xs ∈ climb table n f xs.length m := by
  induction xs generalizing m with
  | nil => simp [climb]
  | cons i xs ih =>
    obtain ⟨l,o⟩ := List.pairwise_cons.mp ord
    rw [List.length_cons,climb]
    refine List.mem_flatMap.mpr ⟨i,(Low.mem_scan _ b).mpr (v i (by simp)),List.mem_map.mpr ⟨xs,?_,rfl⟩⟩
    refine ih (Nat.lt_of_le_of_lt Nat.and_le_left b) o ?_ ?_
    · intro j hj
      have u := List.mem_cons_of_mem i hj
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨v j u,e i (by simp) j u (l j hj)⟩
    · exact fun a ha c hc => e a (List.mem_cons_of_mem i ha) c (List.mem_cons_of_mem i hc)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
structure Clique (G : Net) (L : List Nat) : Prop where
  ord : L.Pairwise (· < ·)
  bound : ∀ i ∈ L, i < G.n
  edges : ∀ i ∈ L, ∀ j ∈ L, i < j → (G.above i).testBit j = true

variable {L : List Nat}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem Clique.mem (q : G.Clique L) (len : L.length = 5) : L ∈ G.five := by
  cases L with
  | nil => contradiction
  | cons i xs =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp q.ord
    have size : xs.length = 4 := Nat.succ.inj len
    refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (q.bound i (by simp)),
      List.mem_map.mpr ⟨xs,?_,rfl⟩⟩
    rw [← size]
    apply climb_mem (above_bound G i) xs b
    · intro j hj
      exact q.edges i (by simp) j (List.mem_cons_of_mem _ hj) (a j hj)
    intro j hj k hk
    exact q.edges j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem Clique.extend (q : G.Clique L) (len : L.length = 6) : L ∈ G.many G.five := by
  have end' : ∃ (xs : List Nat) (i : Nat), L = xs ++ [i] := by
    cases e : L.reverse with
    | nil =>
      have := List.reverse_eq_nil_iff.mp e
      rw [this] at len
      contradiction
    | cons i xs =>
      refine ⟨xs.reverse,i,?_⟩
      rw [← List.reverse_reverse L,e,List.reverse_cons]
  obtain ⟨xs,i,rfl⟩ := end'
  have size : xs.length = 5 := by simp only [List.length_append,List.length_cons,List.length_nil] at len; omega
  obtain ⟨ord,_,lt⟩ := List.pairwise_append.mp q.ord
  have inner (j : Nat) (hj : j ∈ xs) : j ∈ xs ++ [i] := List.mem_append.mpr (.inl hj)
  have sub : G.Clique xs := ⟨ord,fun j hj => q.bound j (inner j hj),
    fun a ha b hb => q.edges a (inner a ha) b (inner b hb)⟩
  refine List.mem_flatMap.mpr ⟨xs,sub.mem size,List.mem_map.mpr ⟨i,?_,rfl⟩⟩
  apply (Low.mem_scan _ (G.common_bound xs)).mpr
  have last : i ∈ xs ++ [i] := by simp
  have aux (l : List Nat) (hl : ∀ j ∈ l, j ∈ xs) :
      (G.commonAbove l).testBit i = true := by
    induction l with
    | nil =>
      rw [commonAbove,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      exact q.bound _ last
    | cons j t ih =>
      have hj := hl j (by simp)
      rw [commonAbove,Nat.testBit_and,Bool.and_eq_true]
      exact ⟨q.edges j (inner j hj) i last (lt j hj i (by simp)),
        ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))⟩
  exact aux xs (fun _ h => h)

end Net
end J.Cut.Projected.Batch3
end

section
namespace J.Cut.Projected.Batch3.Net

variable {G : Net} {i k l : Nat} {x y u v : List (List Nat)}

def part (G : Net) (i k : Nat) :=
  (List.range' i k).flatMap fun j =>
    (climb G.lookup G.n G.above 4 (G.above j)).map (j :: ·)

theorem part_def : G.five = G.part 0 G.n := by
  rw [five,List.range_eq_range',part]

theorem bind (p : G.part i k = x) (q : G.part (i+k) l = y) :
    G.part i (k+l) = x ++ y := by
  rw [← p,← q,part,part,part,← List.flatMap_append,List.range'_append_1]

theorem bind6 (p : G.many x = u) (q : G.many y = v) :
    G.many (x ++ y) = u ++ v := by
  rw [← p,← q,many,many,many,List.flatMap_append]

end J.Cut.Projected.Batch3.Net
end

section
namespace J.Cut.Projected.Batch3.Net

variable {G : Net} {i k l : Nat} {x y : List (List Nat)} {u v : List Nat}

def inspect (G : Net) (i k : Nat) :=
  (List.range' i k).all fun j => (List.range 4).all fun r =>
    let w := G.get j
    decide (column w r < 4) && decide (symbol w r < 7) &&
    (G.owns r (column w r) (symbol w r)).testBit j

theorem inspect_main : G.checkCells = G.inspect 0 G.n := by
  rw [checkCells,List.range_eq_range',inspect]

theorem inspect_bind (p : G.inspect i k = true) (q : G.inspect (i+k) l = true) :
    G.inspect i (k+l) = true := by
  rw [inspect,← List.range'_append_1,List.all_append,Bool.and_eq_true]
  exact ⟨p,q⟩

def pack5 (G : Net) (B : List (List Nat)) := (dup B).map G.packed

theorem pack5_bind (p : G.pack5 x = u) (q : G.pack5 y = v) :
    G.pack5 (x ++ y) = u ++ v := by
  rw [← p,← q,pack5,pack5,pack5,dup,List.flatMap_append,List.map_append]
  rfl

theorem pack6_bind (p : x.map G.packed = u) (q : y.map G.packed = v) :
    (x ++ y).map G.packed = u ++ v := by
  rw [List.map_append,p,q]

theorem split_result {L : List Nat} (p : G.pack5 x = u) (q : y.map G.packed = v)
    (r : u ++ v = L) : G.result x y = L := by
  rw [← r,← p,← q]
  rfl

end J.Cut.Projected.Batch3.Net
end

section
namespace DiffWalk.Fill
def grow (d : Nat) (ys : List Nat) : List (List Nat) :=
  ((options d).filter fun a => ys.all (fun b => pair a b)).map fun a => a :: ys
def solve : List Nat → List (List Nat)
  | [] => [[]]
  | d::ds => (solve ds).flatMap (grow d)
def layout (w : Nat) := [trip w 0,trip w 1,trip w 2,trip w 3,trip w 4,trip w 5]
def liftRows (w : Nat) : List Nat → List Nat
  | [a,b,c,d,e,f] => [row w 0 a,row w 1 b,row w 2 c,row w 3 d,row w 4 e,row w 5 f]
  | _ => []
def distinct : List Nat → Bool
  | [] => true
  | a::as => !as.contains a && distinct as
def use (w : Nat) (ys : List (List Nat)) :=
  ((ys.map (liftRows w)).filter distinct).map pack
def solutions (w : Nat) := use w (solve (layout w))
theorem okdistinct {xs : List Nat} (h : xs.Nodup) : distinct xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    simp [distinct,a,ih b]
theorem more {x d : Nat} {l ds : List Nat} (h : x ∈ options d)
    (p : ∀ j ∈ l, pair x j = true) (t : l ∈ solve ds) : x::l ∈ solve (d::ds) := by
  rw [solve]
  exact List.mem_flatMap.mpr ⟨l,t,List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨h,List.all_eq_true.mpr p⟩,rfl⟩⟩
theorem incl {C S : List Nat} (sub : ∀ n ∈ S.flatMap solutions, n ∈ C) : Fills C S := by
  intro w hw a b c d e f ha hb hc hd he hf h q
  obtain ⟨pa,t⟩ := List.pairwise_cons.mp h
  obtain ⟨pb,t⟩ := List.pairwise_cons.mp t
  obtain ⟨pc,t⟩ := List.pairwise_cons.mp t
  obtain ⟨pd,t⟩ := List.pairwise_cons.mp t
  obtain ⟨pe,t⟩ := List.pairwise_cons.mp t
  have ok : [a,b,c,d,e,f] ∈ solve (layout w) :=
    more ha pa (more hb pb (more hc pc (more hd pd (more he pe
      (more hf (List.pairwise_cons.mp t).1 (show [] ∈ solve [] by simp [solve]))))))
  apply sub
  apply List.mem_flatMap.mpr
  refine ⟨w,hw,?_⟩
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨_,ok,rfl⟩,okdistinct q⟩,rfl⟩
end DiffWalk.Fill
end

section
namespace DiffWalk.Fill
abbrev Mat := List (List Nat)
def next (xs : List Nat) (Y : Mat) :=
  Y.flatMap fun ys => ((xs.filter fun a => ys.all (fun b => pair a b)).map fun a => a :: ys)
structure Plan where
  key : List Nat
  data : Mat
  ok : solve key = data
def nilPlan : Plan := ⟨[],[[]],rfl⟩
theorem step {d : Nat} {xs : List Nat} (p : Plan) (hd : options d = xs)
    {Y : Mat} (h : next xs p.data = Y) : solve (d::p.key) = Y := by
  rw [solve,p.ok]
  unfold grow
  rw [hd]
  exact h
def add (d : Nat) (xs : List Nat) (hd : options d = xs)
    (p : Plan) (Y : Mat) (h : next xs p.data = Y) : Plan :=
  ⟨d :: p.key, Y, step p hd h⟩
end DiffWalk.Fill
end

section
namespace DiffWalk.Fill
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x328 : List Nat := [189252,185220,56196,189189,188685,181125,52101,19341,185094,184590,53550,181062,52038,180558,19278,49518,17262]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox328 : options 328 = x328 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x392 : List Nat := [222020,217988,56708,221957,221453,213893,52613,19853,217862,217358,53558,213830,52550,213326,19790,49526,17270]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox392 : options 392 = x392 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x272 : List Nat := [156996,152964,88452,156933,155925,148869,84357,18837,152838,151830,86310,148806,84294,147798,18774,82278,17766]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox272 : options 272 = x272 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x336 : List Nat := [189764,185732,88964,189701,188693,181637,84869,19349,185606,184598,86318,181574,84806,180566,19286,82286,17774]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox336 : options 336 = x336 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x400 : List Nat := [222532,218500,89476,222469,221461,214405,85381,19861,218374,217366,86326,214342,85318,213334,19798,82294,17782]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox400 : options 400 = x400 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x280 : List Nat := [157508,153476,121220,157445,155933,149381,117125,18845,153350,151838,119078,149318,117062,147806,18782,115046,18278]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox280 : options 280 = x280 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x344 : List Nat := [190276,186244,121732,190213,188701,182149,117637,19357,186118,184606,119086,182086,117574,180574,19294,115054,18286]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox344 : options 344 = x344 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x408 : List Nat := [223044,219012,122244,222981,221469,214917,118149,19869,218886,217374,119094,214854,118086,213342,19806,115062,18294]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox408 : options 408 = x408 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x352 : List Nat := [190788,186756,154500,190725,188709,182661,150405,19365,186630,184614,151854,182598,150342,180582,19302,147822,18798]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox352 : options 352 = x352 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x416 : List Nat := [223556,219524,155012,223493,221477,215429,150917,19877,219398,217382,151862,215366,150854,213350,19814,147830,18806]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox416 : options 416 = x416 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x424 : List Nat := [224068,220036,187780,224005,221485,215941,183685,19885,219910,217390,184630,215878,183622,213358,19822,180598,19318]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox424 : options 424 = x424 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x209 : List Nat := [124236,120204,87948,124173,123669,116109,83853,51093,120078,119574,86814,116046,83790,115542,51030,82782,50526]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox209 : options 209 = x209 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x273 : List Nat := [157004,152972,88460,156941,156437,148877,84365,51605,152846,152342,86822,148814,84302,148310,51542,82790,50534]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox273 : options 273 = x273 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x337 : List Nat := [189772,185740,88972,189709,189205,181645,84877,52117,185614,185110,86830,181582,84814,181078,52054,82798,50542]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox337 : options 337 = x337 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x401 : List Nat := [222540,218508,89484,222477,221973,214413,85389,52629,218382,217878,86838,214350,85326,213846,52566,82806,50550]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox401 : options 401 = x401 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x281 : List Nat := [157516,153484,121228,157453,156445,149389,117133,51613,153358,152350,119590,149326,117070,148318,51550,115558,51046]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox281 : options 281 = x281 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x345 : List Nat := [190284,186252,121740,190221,189213,182157,117645,52125,186126,185118,119598,182094,117582,181086,52062,115566,51054]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox345 : options 345 = x345 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x409 : List Nat := [223052,219020,122252,222989,221981,214925,118157,52637,218894,217886,119606,214862,118094,213854,52574,115574,51062]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox409 : options 409 = x409 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x353 : List Nat := [190796,186764,154508,190733,189221,182669,150413,52133,186638,185126,152366,182606,150350,181094,52070,148334,51566]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox353 : options 353 = x353 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x417 : List Nat := [223564,219532,155020,223501,221989,215437,150925,52645,219406,217894,152374,215374,150862,213862,52582,148342,51574]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox417 : options 417 = x417 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x425 : List Nat := [224076,220044,187788,224013,221997,215949,183693,52653,219918,217902,185142,215886,183630,213870,52590,181110,52086]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox425 : options 425 = x425 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x282 : List Nat := [157524,153492,121236,157461,156957,149397,117141,84381,153366,152862,120102,149334,117078,148830,84318,116070,83814]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox282 : options 282 = x282 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x346 : List Nat := [190292,186260,121748,190229,189725,182165,117653,84893,186134,185630,120110,182102,117590,181598,84830,116078,83822]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox346 : options 346 = x346 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x410 : List Nat := [223060,219028,122260,222997,222493,214933,118165,85405,218902,218398,120118,214870,118102,214366,85342,116086,83830]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox410 : options 410 = x410 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x354 : List Nat := [190804,186772,154516,190741,189733,182677,150421,84901,186646,185638,152878,182614,150358,181606,84838,148846,84334]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox354 : options 354 = x354 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x418 : List Nat := [223572,219540,155028,223509,222501,215445,150933,85413,219414,218406,152886,215382,150870,214374,85350,148854,84342]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox418 : options 418 = x418 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x355 : List Nat := [190812,186780,154524,190749,190245,182685,150429,117669,186654,186150,153390,182622,150366,182118,117606,149358,117102]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox355 : options 355 = x355 := by decide +kernel
end DiffWalk.Fill
end

section
namespace DiffWalk
abbrev Valid (n : Nat) (xs : List (Nat × Nat)) :=
  xs.all (fun z => run z.1 n z.2 []) = true

theorem join {n : Nat} {xs ys : List (Nat × Nat)}
    (a : Valid n xs) (b : Valid n ys) : Valid n (xs ++ ys) := by
  simp only [Valid,List.all_append,Bool.and_eq_true]
  exact ⟨a,b⟩

theorem noMember {n m : Nat} {V : Type} {A : Arithmetic V}
    {xs : List (Nat × Nat)} (v : Valid n xs) (L : Labelling m A) :
    m ∉ xs.map Prod.fst := by
  intro h
  obtain ⟨⟨x,w⟩,mem,eq⟩ := List.mem_map.mp h
  change x = m at eq
  subst x
  exact L.model.safe n w [] True.intro (List.all_eq_true.mp v _ mem)
end DiffWalk
end

section
namespace DiffWalk.Pruned

abbrev Menu := Nat × List Nat
abbrev Batch := Nat × Nat × List Menu

/- Masks are spaced seven bits apart, with one bit per occupied cell.
    Multiplying by 8*(7-j) toggles target 7 to j in all chosen cells. -/
def union : List Nat → Nat
  | [] => 0
  | x::xs => x ||| union xs
def pool : List Menu → Nat
  | [] => 0
  | (_,xs)::rest => union xs ||| pool rest

theorem includes {i x : Nat} {L : List Nat} (h : x ∈ L) (b : x.testBit i = true) :
    (union L).testBit i = true := by
  induction L with
  | nil => contradiction
  | cons a t ih =>
    rw [union,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl|h
    · exact .inl b
    exact .inr (ih h)

def outputs (must : Nat) : List Menu → Nat → Nat → List Nat
  | [], seen, m => if seen &&& must == must then [m] else []
  | (d,xs)::rest, seen, m =>
    if (seen ||| pool ((d,xs)::rest)) &&& must == must then
      xs.flatMap fun x => if seen &&& x == 0 then outputs must rest (seen ||| x) (m ^^^ (x*d)) else []
    else []

def available (must m : Nat) : List Menu → Nat → Nat → Prop
  | [], seen, a => seen &&& must = must ∧ a = m
  | (d,xs)::rest, seen, a => ∃ x ∈ xs, seen &&& x = 0 ∧
      available must m rest (seen ||| x) (a ^^^ (x*d))

theorem possible {must m b a : Nat} {xs : List Menu}
    (h : available must m xs b a) : (b ||| pool xs) &&& must = must := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases e : must.testBit i with
  | false => simp
  | true =>
    rw [Bool.and_true,Nat.testBit_or,Bool.or_eq_true]
    induction xs generalizing b a with
    | nil =>
      rw [available] at h
      have z := congrArg (fun n : Nat => n.testBit i) h.1
      exact Or.inl (by simpa only [Nat.testBit_and,e,Bool.and_true] using z)
    | cons r t ih =>
      obtain ⟨d,L⟩ := r
      rw [available] at h
      obtain ⟨x,hx,_,k⟩ := h
      rw [pool,Nat.testBit_or,Bool.or_eq_true]
      rcases ih k with y|y
      · rw [Nat.testBit_or,Bool.or_eq_true] at y
        exact y.elim Or.inl (fun j => .inr (.inl (includes hx j)))
      exact .inr (.inr y)

theorem mem {must m : Nat} (xs : List Menu) (b a : Nat)
    (h : available must m xs b a) : m ∈ outputs must xs b a := by
  induction xs generalizing b a with
  | nil =>
    simp only [available] at h
    simp [outputs,h.1,h.2]
  | cons v vs ih =>
    obtain ⟨d,z⟩ := v
    have f := possible h
    rw [available] at h
    obtain ⟨x,hx,e,t⟩ := h
    simp only [outputs, f, beq_self_eq_true, if_true]
    exact List.mem_flatMap.mpr ⟨x,hx,by simpa only [e, beq_self_eq_true, if_true] using ih _ _ t⟩

def collect (b : Batch) := outputs b.2.1 b.2.2 0 b.1

def replay : List Nat → List Nat → Bool
  | [], [] => true
  | m::ms, w::ws => run m 80 w [] && replay ms ws
  | _, _ => false

theorem checked {m : Nat} {V : Type} {A : Arithmetic V} (L : Labelling m A)
    {ms ws : List Nat} (ok : replay ms ws = true) : m ∉ ms := by
  induction ms generalizing ws with
  | nil => simp
  | cons a t ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [replay,Bool.and_eq_true] at ok
      intro h
      rcases List.mem_cons.mp h with e|mem'
      · subst a
        exact L.model.safe 80 w [] True.intro ok.1
      exact ih ok.2 mem'

def verify (D : List Batch) (w : List Nat) := replay (D.flatMap collect) w

theorem excluded {m : Nat} {V : Type} {A : Arithmetic V} (L : Labelling m A)
    {D : List Batch} {w : List Nat} (ok : verify D w = true) (b : Batch) (hb : b ∈ D) :
    ¬available b.2.1 m b.2.2 0 b.1 := by
  intro h
  exact checked L ok (List.mem_flatMap.mpr ⟨b,hb,mem _ _ _ h⟩)
end DiffWalk.Pruned
end

section
namespace DiffWalk

structure Rename where
  atIndex : Nat → Nat
  bound : ∀ i, i < 7 → atIndex i < 7
  inj : ∀ i j, i < 7 → j < 7 → atIndex i = atIndex j → i = j

structure Map4 where
  row : Rename
  col : Rename
  sym : Rename
  mark : Rename

namespace Map4
variable (p : Map4)
def axis (a : Nat) : Rename :=
  match a with
  | 1 | 6 => p.col
  | 4 => p.sym
  | 5 => p.mark
  | _ => p.row

def cell (e : Nat) := 7 * p.row.atIndex (e/7) + p.col.atIndex (e%7)

theorem coordinates {e : Nat} (h : e < 49) :
    p.cell e < 49 ∧ p.cell e / 7 = p.row.atIndex (e / 7) ∧
    p.cell e % 7 = p.col.atIndex (e % 7) := by
  have a := p.row.bound (e / 7) (by omega)
  have b := p.col.bound (e % 7) (by omega)
  unfold cell
  omega

structure Fits (m M : Nat) : Prop where
  first : ∀ e, e < 49 → tag m e < 7 →
    tag M (p.cell e) = p.sym.atIndex (tag m e)
  marked : ∀ e, e < 49 → tag m e < 7 → target m e < 6 →
    target M (p.cell e) < 6 ∧ target M (p.cell e) = p.mark.atIndex (target m e)
  single : ∀ e, e < 49 → tag m e < 7 → unique m e = 1 → unique M (p.cell e) = 1

variable {p} {m M : Nat} {V : Type} {A : Arithmetic V}

theorem Fits.bound (h : p.Fits m M) {e : Nat} (a : e < 49) (b : tag m e < 7) :
    tag M (p.cell e) < 7 := by
  rw [h.first e a b]
  exact p.sym.bound _ b

def pull (h : p.Fits m M) (L : Labelling M A) : Labelling m A where
  f a i := L.f a ((p.axis a).atIndex i)
  inj a i j hi hj eq := (p.axis a).inj i j hi hj
    (L.inj _ _ _ ((p.axis a).bound i hi) ((p.axis a).bound j hj) eq)
  first e a b := by
    obtain ⟨c,r,s⟩ := p.coordinates a
    have eq := L.first _ c (h.bound a b)
    rw [r,s,h.first e a b] at eq
    exact eq
  second e a b d := by
    obtain ⟨c,r,s⟩ := p.coordinates a
    obtain ⟨f,g⟩ := h.marked e a b d
    have eq := L.second _ c (h.bound a b) f
    rw [r,s,g] at eq
    exact eq
  third e a b d := by
    obtain ⟨c,r,_⟩ := p.coordinates a
    obtain ⟨f,g⟩ := h.marked e a b d
    have eq := L.third _ c (h.bound a b) f
    rw [r,g,h.first e a b] at eq
    exact eq
  extra e f a c b d u v := by
    obtain ⟨i,r,s⟩ := p.coordinates a
    obtain ⟨j,t,w⟩ := p.coordinates c
    have k : tag m f < 7 := d ▸ b
    have g : tag M (p.cell e) = tag M (p.cell f) := by
      rw [h.first e a b,h.first f c k,d]
    have eq := L.extra _ _ i j (h.bound a b) g (h.single _ a b u) (h.single _ c k v)
    rw [r,s,t,w] at eq
    exact eq

theorem forbidden {xs : List (Nat × Nat)} {n : Nat} (ok : Valid n xs)
    (L : Labelling M A) (mem : m ∈ xs.map Prod.fst) (h : p.Fits m M) : False :=
  noMember ok (pull h L) mem

end Map4
end DiffWalk
end

section
namespace DiffWalk.Pruned
def Closed (D : List Batch) : Prop :=
  ∀ b ∈ D, ∀ {m : Nat} {V : Type} {A : Arithmetic V}, Labelling m A →
    ¬available b.2.1 m b.2.2 0 b.1
theorem close {D : List Batch} {w : List Nat} (h : verify D w = true) : Closed D := by
  intro b hb m V A L
  exact excluded L h b hb

theorem combine {D E : List Batch} (a : Closed D) (b : Closed E) : Closed (D ++ E) := by
  intro x hx m V A L
  rcases List.mem_append.mp hx with k|k
  · exact a x k L
  exact b x k L

/- An obstruction may omit projected values and even whole classes. -/
theorem smaller {D : List Batch} (h : Closed D) (b : Batch) (hb : b ∈ D)
    {m M : Nat} {V : Type} {A : Arithmetic V} (L : Labelling M A)
    {p : Map4} (k : p.Fits m M) : ¬available b.2.1 m b.2.2 0 b.1 :=
  h b hb (Map4.pull k L)
end DiffWalk.Pruned
end

section
/- Exhaustive coverage of a list of projected classes.

The profile has 42 six-bit entries.  Row i of matching h gives a
three-bit column followed by a three-bit primary rank.  A choice for
one omitted matching is an independent set on the three axes
(row, column, primary).  Owners are named by six bits. -/
namespace DiffWalk.Cat
open Pruned

def flag (i : Nat) : Nat := 1 <<< i
def entry (n h i : Nat) : Nat := (n >>> (6*(7*h+i))) % 64
def col (n h i : Nat) := entry n h i % 8
def rank (n h i : Nat) := entry n h i / 8
def loc (n h i : Nat) := 7*i + col n h i
def axes (n h i : Nat) : Nat := flag i ||| flag (7+col n h i) ||| flag (14+rank n h i)
def flags (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => (if f k then flag k else 0) ||| flags f k
def own (n e : Nat) : Nat := flags (fun h => col n h (e/7) == e%7) 6

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => f k && every f k

def someAt (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | k+1 => f k || someAt f k

def single (x : Nat) : Bool := x &&& (x-1) == 0

/- The first not-yet-covered matching is visited once. Mark its owners,
and disallow repetition in more than one matching. -/
def visit (n j : Nat) (xs : List Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, x => xs.contains x
  | k+1, busy, seen, rep, x =>
    let h := 5-k
    if seen &&& flag h != 0 then visit n j xs k busy seen rep x
    else every (fun i =>
      let a := axes n h i
      if busy &&& a != 0 then true else
      let e := loc n h i
      let o := own n e
      if o &&& flag j != 0 then true else
      let r := rep ||| (seen &&& o)
      if single r then visit n j xs k (busy ||| a) (seen ||| o) r (x ||| flag (7*e))
      else true) 7

def menus (n must : Nat) : List Menu → Nat → Bool
  | [], used => must == 0 || used == 63
  | (d,xs)::rest, used =>
    let j := 7-d/8
    j < 6 && d == 8*(7-j) && used &&& flag j == 0 &&
      visit n j xs 6 0 (flag j) 0 0 && (xs.isEmpty || menus n must rest (used ||| flag j))

def primary (n b e : Nat) : Bool :=
  let t := tag b e
  t == 7 || (target b e == 7 &&
    someAt (fun h => col n h (e/7) == e%7 && rank n h (e/7) == t) 6 &&
    (unique b e != 1 || single (flags (fun i => rank n 0 i == t) 7)))

def mandatory (n m e : Nat) : Bool :=
  let v := code m e
  v == 0 || (v == 1 && !(single (own n e)))

def valid (n : Nat) (b : Batch) : Bool :=
  menus n b.2.1 b.2.2 0 && (b.2.1 >>> 343 == 0) &&
  every (fun e => primary n b.1 e && mandatory n b.2.1 e) 49

def zip : List Nat → List Batch → Bool
  | [], [] => true
  | n::ns, b::bs => valid n b && zip ns bs
  | _, _ => false
end DiffWalk.Cat
end

section
namespace DiffWalk.Cat.Fast
open Pruned

def rows (f : Nat → Bool) : Bool := f 6 && (f 5 && (f 4 && (f 3 && (f 2 && (f 1 && f 0)))))

def visit (n j : Nat) (xs : List Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, x => xs.contains x
  | k+1, busy, seen, rep, x =>
    let h := 5-k
    bif Nat.beq (Nat.land seen (flag h)) 0 then
      rows (fun i =>
        let a := axes n h i
        bif Nat.beq (Nat.land busy a) 0 then
          let e := loc n h i
          let o := own n e
          bif Nat.beq (Nat.land o (flag j)) 0 then
            let r := Nat.lor rep (Nat.land seen o)
            bif Nat.beq (Nat.land r (Nat.sub r 1)) 0 then
              visit n j xs k (Nat.lor busy a) (Nat.lor seen o) r (Nat.lor x (flag (7*e)))
            else true
          else true
        else true)
    else visit n j xs k busy seen rep x

def menus (n must : Nat) : List Menu → Nat → Bool
  | [], used => must == 0 || used == 63
  | (d,xs)::rest, used =>
    let j := 7-d/8
    j < 6 && d == 8*(7-j) && used &&& flag j == 0 &&
      visit n j xs 6 0 (flag j) 0 0 && (xs.isEmpty || menus n must rest (used ||| flag j))

def valid (n : Nat) (b : Batch) : Bool :=
  menus n b.2.1 b.2.2 0 && (b.2.1 >>> 343 == 0) &&
  every (fun e => primary n b.1 e && mandatory n b.2.1 e) 49
def zip : List Nat → List Batch → Bool
  | [], [] => true
  | n::ns, b::bs => valid n b && zip ns bs
  | _, _ => false
end DiffWalk.Cat.Fast
end

section
namespace DiffWalk.Cat.Fast
open Pruned

theorem append {ns ms : List Nat} {bs cs : List Batch} (a : zip ns bs = true)
    (b : zip ms cs = true) : zip (ns ++ ms) (bs ++ cs) = true := by
  induction ns generalizing bs with
  | nil =>
    cases bs with
    | nil => exact b
    | cons => contradiction
  | cons n ns ih =>
    cases bs with
    | nil => contradiction
    | cons c cs =>
      rw [zip,Bool.and_eq_true] at a
      rw [List.cons_append,List.cons_append,zip,Bool.and_eq_true]
      exact ⟨a.1,ih a.2⟩

theorem split (k : Nat) (ns : List Nat) (bs : List Batch)
    (a : zip (ns.take k) (bs.take k) = true)
    (b : zip (ns.drop k) (bs.drop k) = true) : zip ns bs = true := by
  simpa only [List.take_append_drop] using append a b

end DiffWalk.Cat.Fast
end

section
namespace DiffWalk.Cat
open Pruned

theorem bitFlag (i j : Nat) : (flag i).testBit j = true ↔ i = j := by
  simp only [flag,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq]

theorem bitFlags (f : Nat → Bool) (k j : Nat) :
    (flags f k).testBit j = true ↔ j < k ∧ f j = true := by
  induction k with
  | zero => simp [flags]
  | succ k ih =>
    simp only [flags,Nat.testBit_or,Bool.or_eq_true,ih]
    by_cases e : k = j
    · subst k
      cases v : f j <;> simp [bitFlag]
    cases v : f k <;> simp [bitFlag,e] <;> omega

theorem bitOwn (n e j : Nat) :
    (own n e).testBit j = true ↔ j < 6 ∧ col n j (e/7) = e%7 := by
  rw [own,bitFlags,beq_iff_eq]

theorem bitAxes (n h i j : Nat) :
    (axes n h i).testBit j = true ↔
      (i = j ∨ 7+col n h i = j) ∨ 14+rank n h i = j := by
  simp only [axes,Nat.testBit_or,Bool.or_eq_true,bitFlag]

theorem disjoint {x y : Nat} :
    x &&& y = 0 ↔ ∀ i, x.testBit i = true → y.testBit i = true → False := by
  constructor
  · intro h i a b
    have z := congrArg (fun n : Nat => n.testBit i) h
    simp [a,b] at z
  intro h
  apply Nat.eq_of_testBit_eq
  intro i
  cases hx : x.testBit i <;> cases hy : y.testBit i
    <;> first | exact (h i hx hy).elim | simp [hx,hy]

theorem andFlag (x j : Nat) :
    x &&& flag j = 0 ↔ x.testBit j = false := by
  simp only [disjoint, bitFlag]
  constructor
  · intro h
    cases t : x.testBit j
    · rfl
    exact (h j t rfl).elim
  rintro t i b rfl
  rw [t] at b
  contradiction

theorem ofEvery {f : Nat → Bool} {k : Nat}
    (p : every f k = true) (i) (hi : i < k) : f i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [every,Bool.and_eq_true] at p
    by_cases h : i = k
    · exact h.symm ▸ p.1
    exact ih p.2 (by omega)

theorem ofSome {f : Nat → Bool} {k : Nat}
    (p : someAt f k = true) : ∃ i, i < k ∧ f i = true := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [someAt,Bool.or_eq_true] at p
    rcases p with a|a
    · exact ⟨k,Nat.lt_succ_self k,a⟩
    obtain ⟨i,hi,b⟩ := ih a
    exact ⟨i,Nat.lt_succ_of_lt hi,b⟩

theorem single_of_unique {x : Nat}
    (h : ∀ i k, x.testBit i = true → x.testBit k = true → i = k) : single x = true := by
  by_cases hx : x = 0
  · rw [hx]; rfl
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero hx
  have eq : x = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases e : i = k
    · rw [← e,hi,Nat.testBit_two_pow_self]
    rw [Nat.testBit_two_pow_of_ne e]
    cases q : x.testBit k with
    | false => rfl
    | true => exact (e (h i k hi q)).elim
  rw [single,eq,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self,beq_self_eq_true]

theorem flags_single {f : Nat → Bool} {i j : Nat}
    (h : single (flags f 7) = true)
    (hi : i < 7) (hj : j < 7) (a : f i = true) (b : f j = true) : i = j := by
  have small : flags f 7 < 2^7 := by
    apply Nat.lt_pow_two_of_testBit
    intro k hk
    cases q : (flags f 7).testBit k with
    | false => rfl
    | true => exact (Nat.not_lt_of_ge hk ((bitFlags f 7 k).mp q).1).elim
  have table : ∀ x : Fin 128, single x.val = true → ∀ a b : Fin 7,
      x.val.testBit a.val = true → x.val.testBit b.val = true → a = b := by decide +kernel
  exact congrArg Fin.val (table ⟨_,small⟩ h ⟨i,hi⟩ ⟨j,hj⟩
    ((bitFlags _ _ _).mpr ⟨hi,a⟩) ((bitFlags _ _ _).mpr ⟨hj,b⟩))

end DiffWalk.Cat
end

section
namespace DiffWalk.Cat
open Pruned

abbrev Colour := Nat → Nat → Prop

/- An allowed cell is named by a matching label j and its row-major
index e.  The same relation is used for each choice of matching order. -/
def Duplicates (n : Nat) (A : Colour) (j h : Nat) : Prop :=
  ∃ e f, e ≠ f ∧ A j e ∧ A j f ∧
     (own n e).testBit h = true ∧ (own n f).testBit h = true

structure Source (n : Nat) (A : Colour) : Prop where
  column : ∀ h, h < 6 → ∀ i, i < 7 → col n h i < 7
  symbol : ∀ h, h < 6 → ∀ i, i < 7 → rank n h i < 7
  reach : ∀ j, j < 6 → ∀ h, h < 6 → h ≠ j → ∃ i, i < 7 ∧ A j (loc n h i)
  omits : ∀ j, j < 6 → ∀ e, A j e → (own n e).testBit j = false
  distinct : ∀ j k e, j < 6 → k < 6 → A j e → A k e → j = k
  disjoint : ∀ j, j < 6 → ∀ h i k l, h < 6 → i < 7 → k < 6 → l < 7 →
    A j (loc n h i) → A j (loc n k l) → loc n h i ≠ loc n k l →
    axes n h i &&& axes n k l = 0
  apart : ∀ j, j < 6 → ∀ h k, Duplicates n A j h → Duplicates n A j k → h = k
  repeated : ∀ e, e < 49 → ∀ h k, h ≠ k →
    (own n e).testBit h = true → (own n e).testBit k = true → ∃ j, j < 6 ∧ A j e

def Has (n x h : Nat) := ∃ e, x.testBit (7*e) = true ∧ (own n e).testBit h = true
def Exact (A : Colour) (j x : Nat) :=
  ∀ i, x.testBit i = true → ∃ e, i = 7*e ∧ A j e

structure Choice (n : Nat) (A : Colour) (j x : Nat) : Prop where
  support : Exact A j x
  covers : ∀ h, h < 6 → h ≠ j → Has n x h

/- reached, busy, rep and x are the four accumulated masks at a search node.
Only an upper bound on repeated matchings is needed. -/
structure State (n : Nat) (A : Colour) (j h busy seen rep x : Nat) : Prop where
  processed : ∀ k, k < h → seen.testBit k = true
  history : ∀ k, seen.testBit k = true ↔ k = j ∨ Has n x k
  support : Exact A j x
  free : ∀ k i, k < 6 → i < 7 → seen.testBit k = false →
    A j (loc n k i) → busy &&& axes n k i = 0
  twice : ∀ k, rep.testBit k = true → Duplicates n A j k

variable {A : Colour} {n j h busy seen rep x : Nat}

theorem Source.member (a : Source n A) (hh : h < 6) {i : Nat} (hi : i < 7) :
    (own n (loc n h i)).testBit h = true := by
  rw [bitOwn]
  have b := a.column h hh i hi
  have d : loc n h i / 7 = i := by unfold loc; omega
  rw [d]
  exact ⟨hh,by unfold loc; omega⟩

theorem Exact.at (s : Exact A j x) {e : Nat} (he : x.testBit (7*e) = true) : A j e := by
  obtain ⟨t,eq,ht⟩ := s _ he
  rwa [show e = t by omega]

theorem Choice.retains (a : Source n A) (hj : j < 6) (c : Choice n A j x)
    {e k : Nat} (he : A j e) (ne : h ≠ k) (u : (own n e).testBit h = true)
    (v : (own n e).testBit k = true) : x.testBit (7*e) = true := by
  cases q : x.testBit (7*e) with
  | true => rfl
  | false =>
    have twice (l) (hl : (own n e).testBit l = true) : Duplicates n A j l := by
      have nlj : l ≠ j := by
        rintro rfl
        rw [a.omits _ hj _ he] at hl
        contradiction
      obtain ⟨f,hf,of'⟩ := c.covers l ((bitOwn _ _ _).mp hl).1 nlj
      refine ⟨e,f,?_,he,c.support.at hf,hl,of'⟩
      rintro rfl
      rw [q] at hf
      contradiction
    exact (ne (a.apart j hj h k (twice _ u) (twice _ v))).elim

theorem start (n : Nat) (A : Colour) (j : Nat) :
    State n A j 0 0 (flag j) 0 0 := by
  refine ⟨fun k hk => (Nat.not_lt_zero _ hk).elim,?_,?_,?_,?_⟩
  · intro k
    rw [bitFlag]
    simp [Has]
    exact eq_comm
  · simp [Exact]
  · simp
  simp

theorem State.skip (s : State n A j h busy seen rep x) (e : seen.testBit h = true) :
    State n A j (h+1) busy seen rep x := by
  refine {s with processed := ?_}
  intro k hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with q|q
  · exact s.processed k q
  exact q.symm ▸ e

theorem State.fresh (s : State n A j h busy seen rep x) (a : Source n A)
    (hh : h < 6) (unseen : seen.testBit h = false) {i : Nat} (hi : i < 7) :
    x.testBit (7 * loc n h i) = false := by
  cases q : x.testBit (7 * loc n h i) with
  | false => rfl
  | true =>
    have p := (s.history h).mpr (.inr ⟨_,q,a.member hh hi⟩)
    rw [unseen] at p
    contradiction

theorem State.repeat (s : State n A j h busy seen rep x) (a : Source n A)
    (hj : j < 6) (hh : h < 6) (unseen : seen.testBit h = false)
    {i : Nat} (hi : i < 7) (coloured : A j (loc n h i)) :
    ∀ k, (rep ||| (seen &&& own n (loc n h i))).testBit k = true → Duplicates n A j k := by
  intro k w
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at w
  rcases w with v|⟨b,o⟩
  · exact s.twice _ v
  rcases (s.history k).mp b with rfl|⟨e,use,p⟩
  · rw [a.omits _ hj _ coloured] at o
    contradiction
  refine ⟨e,_,?_,s.support.at use,coloured,p,o⟩
  rintro rfl
  rw [s.fresh a hh unseen hi] at use
  contradiction

theorem State.add (s : State n A j h busy seen rep x) (a : Source n A)
    (hj : j < 6) (hh : h < 6) (unseen : seen.testBit h = false)
    {i : Nat} (hi : i < 7) (coloured : A j (loc n h i)) :
    State n A j (h+1) (busy ||| axes n h i) (seen ||| own n (loc n h i))
      (rep ||| (seen &&& own n (loc n h i))) (x ||| flag (7*loc n h i)) := by
  refine ⟨?_,?_,?_,?_,s.repeat a hj hh unseen hi coloured⟩
  · intro k hk
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with q|rfl
    · exact .inl (s.processed _ q)
    exact .inr (a.member hh hi)
  · intro k
    rw [Nat.testBit_or,Bool.or_eq_true,s.history]
    constructor
    · rintro ((hkj|⟨e,b,p⟩)|o)
      · exact .inl hkj
      · exact .inr ⟨e,by simp [b],p⟩
      exact .inr ⟨_,by simp [Bool.or_eq_true,bitFlag],o⟩
    rintro (hkj|⟨e,b,p⟩)
    · exact .inl (.inl hkj)
    rw [Nat.testBit_or,Bool.or_eq_true,bitFlag] at b
    rcases b with f|f
    · exact .inl (.inr ⟨e,f,p⟩)
    exact .inr (by rwa [show loc n h i = e by omega])
  · intro k hk
    rw [Nat.testBit_or,Bool.or_eq_true,bitFlag] at hk
    exact hk.elim (s.support k) (fun e => ⟨_,e.symm,coloured⟩)
  intro k l hk hl missing c
  rw [Nat.testBit_or,Bool.or_eq_false_iff] at missing
  have ne : loc n h i ≠ loc n k l := by
    intro e
    have q := missing.2
    rw [e,a.member hk hl] at q
    contradiction
  rw [Nat.and_or_distrib_right,s.free _ _ hk hl missing.1 c,
    a.disjoint j hj h i k l hh hi hk hl coloured c ne]
  rfl

end DiffWalk.Cat
end

section
namespace DiffWalk.Cat.Fast
open Pruned

theorem rows_mem {f : Nat → Bool} (ok : rows f = true) (i : Nat) (h : i < 7) : f i = true := by
  simp only [rows,Bool.and_eq_true] at ok
  have a : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all

theorem flag_eq (x i : Nat) : Nat.beq (Nat.land x (flag i)) 0 = !x.testBit i := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.beq_eq,Bool.not_eq_true']
  exact andFlag x i

variable {A : Colour} {n j : Nat}

theorem exists_choice (a : Source n A) (hj : j < 6)
    {xs : List Nat} {k busy seen rep x : Nat} (hk : k ≤ 6)
    (s : State n A j (6-k) busy seen rep x)
    (ok : visit n j xs k busy seen rep x = true) :
    ∃ y ∈ xs, Choice n A j y := by
  induction k generalizing busy seen rep x with
  | zero =>
    rw [visit,List.contains_iff_mem] at ok
    refine ⟨x,ok,s.support,?_⟩
    intro h hh ne
    exact ((s.history h).mp (s.processed h hh)).resolve_left ne
  | succ k ih =>
    let h := 5-k
    have hh : h < 6 := by unfold h; omega
    have pred : 6-(k+1) = h := by unfold h; omega
    have next : 6-k = h+1 := by unfold h; omega
    rw [pred] at s
    rw [visit] at ok
    dsimp only at ok
    rw [flag_eq] at ok
    cases q : seen.testBit h with
    | true =>
      rw [show seen.testBit (5-k) = true from q] at ok
      have sc := s.skip q
      rw [← next] at sc
      exact ih (by omega) sc ok
    | false =>
      rw [show seen.testBit (5-k) = false from q] at ok
      have ne : h ≠ j := by
        intro eq
        have yes := (s.history h).mpr (.inl eq)
        rw [q] at yes
        contradiction
      obtain ⟨i,hi,coloured⟩ := a.reach j hj h hh ne
      rw [Bool.not_false,cond_true] at ok
      have row := rows_mem ok i hi
      have free : Nat.beq (Nat.land busy (axes n (5-k) i)) 0 = true := by
        rw [Nat.beq_eq]
        exact s.free _ _ hh hi q coloured
      rw [free,cond_true,flag_eq,a.omits j hj _ coloured,Bool.not_false,cond_true] at row
      have one : Nat.beq (Nat.land
          (Nat.lor rep (Nat.land seen (own n (loc n (5-k) i))))
          (Nat.sub (Nat.lor rep (Nat.land seen (own n (loc n (5-k) i)))) 1)) 0 = true := by
        simp only [Nat.beq_eq,Nat.land_eq,Nat.lor_eq,Nat.sub_eq]
        apply eq_of_beq
        apply single_of_unique
        intro u v hu hv
        exact a.apart j hj u v (s.repeat a hj hh q hi coloured u hu)
          (s.repeat a hj hh q hi coloured v hv)
      rw [one,cond_true] at row
      have sc := s.add a hj hh q hi coloured
      rw [← next] at sc
      exact ih (by omega) sc row

theorem menu_choice (a : Source n A) (hj : j < 6)
    {xs : List Nat} (ok : visit n j xs 6 0 (flag j) 0 0 = true) :
    ∃ y ∈ xs, Choice n A j y :=
  exists_choice a hj (Nat.le_refl _) (start _ _ _) ok

end DiffWalk.Cat.Fast
end

section
namespace DiffWalk.Cat
open Pruned

variable {A : Colour} {n b m j x e : Nat}

theorem bitCode (z e i : Nat) :
    (code z e).testBit i = true ↔ i < 7 ∧ z.testBit (7*e+i) = true := by
  change (((z >>> (7*e)) % 2^7).testBit i = true) ↔ _
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq]

theorem Exact.digit (s : Exact A j x) (e : Nat) :
    code x e = if x.testBit (7*e) then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [bitCode]
  cases h : x.testBit (7*e)
  · simp only [Bool.false_eq_true,if_false,Nat.zero_testBit,iff_false]
    rintro ⟨hi,t⟩
    obtain ⟨_,eq,_⟩ := s _ t
    have : i = 0 := by omega
    rw [this,Nat.add_zero,h] at t
    contradiction
  simp only [if_true,Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨hi,t⟩
    obtain ⟨_,eq,_⟩ := s _ t
    omega
  rintro rfl
  exact ⟨by decide,h⟩

theorem Exact.scale (s : Exact A j x) (d : Nat) (hd : d < 128) (e : Nat) :
    code (x*d) e = if x.testBit (7*e) then d else 0 := by
  have aligned (k) : (x*d) >>> (7*k) = (x >>> (7*k))*d := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,Nat.shiftRight_add,Nat.shiftRight_add x,ih]
      have noCarry : (x >>> (7*k)) % 128 * d < 128 := by
        change code x k * d < 128
        rw [s.digit]
        split <;> simp only [Nat.one_mul,Nat.zero_mul] <;> omega
      let y := x >>> (7*k)
      have write : y*d = 128*(y/128*d)+(y%128)*d := by
        rw [← Nat.mul_assoc,← Nat.add_mul,Nat.div_add_mod]
      change (y*d) >>> 7 = (y >>> 7)*d
      rw [write,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
        show (2:Nat)^7 = 128 by decide,Nat.mul_add_div (by decide),
        Nat.div_eq_of_lt noCarry,Nat.add_zero]
  rw [code,aligned,← Nat.mod_mul_mod]
  change (code x e * d) % 128 = _
  rw [s.digit]
  split <;> simp [Nat.mod_eq_of_lt hd]

theorem changeCode (s : Exact A j x) {d : Nat} (hd : d < 128) (u e : Nat) :
    code (u ^^^ (x*d)) e = code u e ^^^ (if x.testBit (7*e) then d else 0) := by
  have t : code (u ^^^ (x*d)) e = code u e ^^^ code (x*d) e := by
    change ((u ^^^ (x*d)) >>> (7*e)) % 2^7 =
      (u >>> (7*e)) % 2^7 ^^^ ((x*d) >>> (7*e)) % 2^7
    rw [Nat.shiftRight_xor_distrib,Nat.xor_mod_two_pow]
  rw [t,s.scale d hd]

theorem toggle (hj : j < 6) {a : Nat} (ha : a < 128) (q : a / 8 % 8 = 7) :
    let z := a ^^^ (8*(7-j))
    z%8 = a%8 ∧ z/8%8 = j ∧ z/64 = a/64 := by
  have t : ∀ i : Fin 6, ∀ a : Fin 128, a.val/8%8 = 7 →
      let z := a.val ^^^ (8*(7-i.val))
      z%8 = a.val%8 ∧ z/8%8 = i.val ∧ z/64 = a.val/64 := by decide +kernel
  exact t ⟨j,hj⟩ ⟨a,ha⟩ q

theorem specPrimary (ok : primary n b e = true) (ht : tag b e < 7) :
    target b e = 7 ∧
    (∃ h, h < 6 ∧ col n h (e/7) = e%7 ∧ rank n h (e/7) = tag b e) ∧
    (unique b e = 1 → ∀ i k, i < 7 → k < 7 →
       rank n 0 i = tag b e → rank n 0 k = tag b e → i = k) := by
  simp only [primary,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
  obtain ⟨⟨t,w⟩,u⟩ := ok.resolve_left (Nat.ne_of_lt ht)
  obtain ⟨h,hh,hit⟩ := ofSome w
  rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at hit
  refine ⟨t,⟨h,hh,hit⟩,?_⟩
  intro eq i k hi hk a b'
  exact flags_single (u.resolve_left (fun q => q eq)) hi hk (beq_iff_eq.mpr a) (beq_iff_eq.mpr b')

def Compulsory (n m : Nat) : Prop :=
  ∀ i, m.testBit i = true → ∃ e, e < 49 ∧ i = 7*e ∧ ∃ h k, h ≠ k ∧
    (own n e).testBit h = true ∧ (own n e).testBit k = true

theorem specMandatory (bound : m >>> 343 = 0)
    (rows : ∀ e, e < 49 → mandatory n m e = true) : Compulsory n m := by
  intro i bit
  have li : i < 343 := by
    apply Nat.lt_of_not_ge
    intro g
    have a := congrArg (fun u : Nat => u.testBit (i-343)) bound
    simp only [Nat.testBit_shiftRight,Nat.add_sub_of_le g,bit,Nat.zero_testBit] at a
    contradiction
  let e := i/7
  have le : e < 49 := by unfold e; omega
  have eq : i = 7*e + i%7 := by unfold e; omega
  have c := (bitCode m e (i%7)).mpr ⟨by omega,by rwa [←eq]⟩
  have v := rows _ le
  simp only [mandatory,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at v
  rcases v with zero|⟨one,f⟩
  · rw [zero,Nat.zero_testBit] at c
    contradiction
  rw [one,Nat.testBit_one_eq_true_iff_self_eq_zero] at c
  refine ⟨e,le,by omega,?_⟩
  apply Classical.byContradiction
  intro no
  have r : single (own n e) = true := by
    apply single_of_unique
    intro h k a b
    exact Classical.byContradiction fun ne => no ⟨h,k,ne,a,b⟩
  rw [f] at r
  contradiction

end DiffWalk.Cat
end

section
namespace DiffWalk.Cat
open Pruned

def Shared (n e : Nat) := ∃ h k, h ≠ k ∧
   (own n e).testBit h = true ∧ (own n e).testBit k = true

/- Semantic interpretation of a generated table. The high bit of a
cell says that its rank appears only once in the first matching. -/
def Realises (n : Nat) (A : Colour) (m : Nat) : Prop :=
  ∀ e, e < 49 → tag m e < 7 →
    (∃ h, h < 6 ∧ col n h (e/7) = e%7 ∧ rank n h (e/7) = tag m e) ∧
    (unique m e = 1 → ∀ i k, i < 7 → k < 7 →
        rank n 0 i = tag m e → rank n 0 k = tag m e → i = k) ∧
    (target m e < 6 → A (target m e) e)

structure Frontier (n : Nat) (A : Colour) (m used seen : Nat) : Prop where
  placed : Realises n A m
  unused : ∀ e, e < 49 → tag m e < 7 → seen.testBit (7*e) = false → target m e = 7
  marked : ∀ i, seen.testBit i = true → ∃ e j, i = 7*e ∧ j < 6 ∧ used.testBit j = true ∧ A j e
  covered : ∀ e, Shared n e → ∀ j, j < 6 → used.testBit j = true → A j e → seen.testBit (7*e) = true

variable {n m j x used seen must : Nat} {A : Colour}

theorem freshBoard (A : Colour) (ok : ∀ e, e < 49 → primary n m e = true) :
    Frontier n A m 0 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e he ht
    obtain ⟨t,h,u⟩ := specPrimary (ok e he) ht
    exact ⟨h,u,fun a => by omega⟩
  · intro e he ht _
    exact (specPrimary (ok e he) ht).1
  · simp
  simp

theorem Frontier.apart (f : Frontier n A m used seen) (a : Source n A)
    (hj : j < 6) (z : used.testBit j = false) (c : Choice n A j x) : seen &&& x = 0 := by
  apply disjoint.mpr
  intro i b p
  obtain ⟨e,k,rfl,hk,u,mk⟩ := f.marked _ b
  have eq := a.distinct k j e hk hj mk (c.support.at p)
  rw [eq,z] at u
  contradiction

theorem Frontier.finish (f : Frontier n A m used seen) (a : Source n A)
    (r : Compulsory n must) (all : used = 63) : seen &&& must = must := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases b : must.testBit i with
  | false => simp
  | true =>
    obtain ⟨e,he,rfl,h,k,ne,p,q⟩ := r _ b
    obtain ⟨j,hj,c⟩ := a.repeated e he h k ne p q
    have t : used.testBit j = true := by
      rw [all,show 63 = (2:Nat)^6 - 1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      exact hj
    rw [f.covered _ ⟨h,k,ne,p,q⟩ _ hj t c]
    rfl

theorem ProjectionDigit (hj : j < 6) {p : Nat} (hp : p < 128) :
    (p ^^^ (8*(7-j)))%8 = p%8 := by
  have t : ∀ i : Fin 6, ∀ a : Fin 128,
      (a.val ^^^ (8*(7-i.val)))%8 = a.val%8 := by decide +kernel
  exact t ⟨j,hj⟩ ⟨p,hp⟩

theorem Frontier.extend (f : Frontier n A m used seen) (a : Source n A) (hj : j < 6)
    (c : Choice n A j x) (dis : seen &&& x = 0) :
    Frontier n A (m ^^^ x*(8*(7-j))) (used ||| flag j) (seen ||| x) := by
  let m' := m ^^^ x*(8*(7-j))
  have digit (e : Nat) : code m' e =
      code m e ^^^ (if x.testBit (7*e) then 8*(7-j) else 0) :=
    changeCode c.support (by omega) m e
  have preserve (e : Nat) : tag m' e = tag m e := by
    unfold tag
    rw [digit]
    split
    · exact ProjectionDigit hj (Nat.mod_lt _ (by decide))
    simp
  refine ⟨?_,?_,?_,?_⟩
  · intro e he ht
    change tag m' e < 7 at ht
    rw [preserve] at ht
    obtain ⟨w,u,t⟩ := f.placed e he ht
    change (∃ h, h < 6 ∧ col n h (e/7) = e%7 ∧ rank n h (e/7) = tag m' e) ∧
      (unique m' e = 1 → ∀ i k, i < 7 → k < 7 →
        rank n 0 i = tag m' e → rank n 0 k = tag m' e → i = k) ∧
      (target m' e < 6 → A (target m' e) e)
    rw [preserve]
    refine ⟨w,?_⟩
    cases b : x.testBit (7*e) with
    | false =>
      have eq : code m' e = code m e := by simp [digit,b]
      unfold unique target
      rw [eq]
      exact ⟨u,t⟩
    | true =>
      have p : seen.testBit (7*e) = false := by
        cases h : seen.testBit (7*e)
        · rfl
        exact (disjoint.mp dis _ h b).elim
      obtain ⟨_,tv,sv⟩ := toggle hj (show code m e < 128 from Nat.mod_lt _ (by decide))
        (f.unused e he ht p)
      unfold unique target
      rw [digit,if_pos b,tv,sv]
      exact ⟨u,fun _ => c.support.at b⟩
  · intro e he ht free
    rw [Nat.testBit_or,Bool.or_eq_false_iff] at free
    change tag m' e < 7 at ht
    rw [preserve] at ht
    change target m' e = 7
    have eq : code m' e = code m e := by simp [digit,free.2]
    rw [target,eq]
    exact f.unused e he ht free.1
  · intro i hi
    rw [Nat.testBit_or,Bool.or_eq_true] at hi
    rcases hi with b|b
    · obtain ⟨e,k,eq,hk,u,v⟩ := f.marked _ b
      exact ⟨e,k,eq,hk,by simp [u],v⟩
    obtain ⟨e,eq,p⟩ := c.support _ b
    exact ⟨e,j,eq,hj,by simp [Bool.or_eq_true,bitFlag],p⟩
  intro e sh k hk u p
  rw [Nat.testBit_or,Bool.or_eq_true,bitFlag] at u
  rw [Nat.testBit_or,Bool.or_eq_true]
  rcases u with b|rfl
  · exact .inl (f.covered _ sh _ hk b p)
  obtain ⟨h,l,ne,v,w⟩ := sh
  exact .inr (Choice.retains a hj c p ne v w)

namespace Fast

theorem combine_classes (a : Source n A) (r : Compulsory n must) {gs : List Menu}
    (f : Frontier n A m used seen) (ok : menus n must gs used = true) :
    ∃ t, Realises n A t ∧ available must t gs seen m := by
  induction gs generalizing used seen m with
  | nil =>
    simp only [menus,Bool.or_eq_true,beq_iff_eq] at ok
    refine ⟨m,f.placed,?_⟩
    rw [available]
    refine ⟨?_,rfl⟩
    rcases ok with z|all
    · simp [z]
    exact f.finish a r all
  | cons p gs ih =>
    obtain ⟨d,xs⟩ := p
    simp only [menus,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨hj,eq⟩,fresh⟩,pass⟩,tail⟩ := ok
    obtain ⟨x,mem,c⟩ := menu_choice a hj pass
    have dis := f.apart a hj ((andFlag _ _).mp fresh) c
    have fresh' := f.extend a hj c dis
    have checked := tail.resolve_left (fun e => by
      have z := List.isEmpty_iff.mp e
      rw [z] at mem
      contradiction)
    obtain ⟨t,b,v⟩ := ih fresh' checked
    refine ⟨t,b,?_⟩
    rw [available]
    exact ⟨x,mem,dis,by rw [eq]; exact v⟩

theorem cover (a : Source n A) {b : Batch} (ok : valid n b = true) :
    ∃ m, Realises n A m ∧ available b.2.1 m b.2.2 0 b.1 := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨pass,bound⟩,h⟩ := ok
  have good (e) (he : e < 49) : primary n b.1 e = true ∧ mandatory n b.2.1 e = true := by
    rw [← Bool.and_eq_true]
    exact ofEvery h e he
  have r := specMandatory (eq_of_beq bound) (n:=n) (fun e he => (good e he).2)
  have f := freshBoard A (n:=n) (fun e he => (good e he).1)
  exact combine_classes a r f pass

theorem zip_mem {L : List Nat} {D : List Batch} (checked : zip L D = true) (mem : n ∈ L) :
    ∃ b ∈ D, valid n b = true := by
  induction L generalizing D with
  | nil => contradiction
  | cons x xs ih =>
    cases D with
    | nil => contradiction
    | cons b bs =>
      rw [zip,Bool.and_eq_true] at checked
      rcases List.mem_cons.mp mem with rfl|h
      · exact ⟨b,List.mem_cons_self,checked.1⟩
      obtain ⟨c,m,hc⟩ := ih checked.2 h
      exact ⟨c,List.mem_cons_of_mem _ m,hc⟩

/- Exhaustive coverage and exclusion of the projected classes, given a
packed primary profile and a validated packet for that profile. -/
theorem contradiction_of_mem (a : Source n A)
    {V : Type} {arith : Arithmetic V}
    (semantics : ∀ m, Realises n A m → Nonempty (Labelling m arith))
    {L : List Nat} {D : List Batch} (checked : zip L D = true) (closed : Closed D)
    (mem : n ∈ L) : False := by
  obtain ⟨b,hb,ok⟩ := zip_mem checked mem
  obtain ⟨m,r,s⟩ := cover a ok
  obtain ⟨lab⟩ := semantics m r
  exact closed b hb lab s

end Fast
end DiffWalk.Cat
end

section
/- Coordinates are named independently for rows, columns, symbols
and matchings. Compressed symbols survive arbitrary renaming. -/
namespace J.Cut.Projected.Cert
open Finset Function Projection
open DiffWalk.Cat

def spot (r : Relabel) (p : Point) : ℕ := 7*(r.row p.1).val + (r.col p.2).val

theorem spot_injective (r : Relabel) : Injective (spot r) := by
  intro x y eq
  unfold spot at eq
  have rx : (r.row x.1).val = (r.row y.1).val := by omega
  have cx : (r.col x.2).val = (r.col y.2).val := by omega
  exact Prod.ext (r.row.injective (Fin.ext rx)) (r.col.injective (Fin.ext cx))

def allowed (r : Relabel) (F : H → Block) (j e : ℕ) : Prop :=
  ∃ (k : H) (p : Point), j = (r.lab k).val ∧ e = spot r p ∧ p ∈ F k

theorem allowed_iff (r : Relabel) (F : H → Block) (j : H) (p : Point) :
    allowed r F (r.lab j).val (spot r p) ↔ p ∈ F j := by
  constructor
  · rintro ⟨k,q,b,c,d⟩
    obtain rfl := r.lab.injective (Fin.ext b)
    obtain rfl := spot_injective r c
    exact d
  exact fun u => ⟨j,p,rfl,rfl,u⟩

def Maps (n : ℕ) (r : Relabel) (P S : Fam) (t : I → I) : Prop :=
  ∀ h i, entry n (r.lab h).val (r.row i).val =
    (r.col (P h i)).val + 8*(r.sym (t (S h i))).val

variable {P S : Fam} {t : I → I} {r : Relabel} {F : H → Block} {n : ℕ}

theorem Maps.c (u : Maps n r P S t) (h i) :
    col n (r.lab h).val (r.row i).val = (r.col (P h i)).val := by
  rw [col,u h i]
  omega

theorem Maps.s (u : Maps n r P S t) (h i) :
    DiffWalk.Cat.rank n (r.lab h).val (r.row i).val = (r.sym (t (S h i))).val := by
  rw [DiffWalk.Cat.rank,u h i]
  omega

theorem Maps.loc (u : Maps n r P S t) (h i) :
    DiffWalk.Cat.loc n (r.lab h).val (r.row i).val = spot r (atRow P h i) := by
  rw [DiffWalk.Cat.loc,u.c]
  rfl

theorem Maps.owner (u : Maps n r P S t) (h : H) (p : Point) :
    (own n (spot r p)).testBit (r.lab h).val = true ↔ atRow P h p.1 = p := by
  have d : spot r p / 7 = (r.row p.1).val := by unfold spot; omega
  have m : spot r p % 7 = (r.col p.2).val := by unfold spot; omega
  rw [bitOwn,d,m,u.c,and_iff_right (r.lab h).isLt]
  constructor
  · intro eq
    exact Prod.ext rfl (r.col.injective (Fin.ext eq))
  intro eq
  have f : P h p.1 = p.2 := congrArg Prod.snd eq
  rw [f]

theorem Maps.twice (u : Maps n r P S t) (j : H) {h : ℕ}
    (d : Duplicates n (allowed r F) (r.lab j).val h) :
    ∃ g : H, h = (r.lab g).val ∧ J.Cut.Projected.twice P (F j) g := by
  obtain ⟨e,f,ne,⟨j₁,p,e₁,rfl,hp⟩,⟨j₂,q,e₂,rfl,hq⟩,a,b⟩ := d
  obtain rfl := r.lab.injective (Fin.ext e₁)
  obtain rfl := r.lab.injective (Fin.ext e₂)
  have hh := ((bitOwn _ _ _).mp a).1
  obtain ⟨g,w⟩ := r.lab.surjective ⟨h,hh⟩
  have eq : (r.lab g).val = h := congrArg Fin.val w
  rw [←eq] at a b
  have i := (u.owner g p).mp a
  have k := (u.owner g q).mp b
  refine ⟨g,eq.symm,p.1,q.1,?_,by rwa [i],by rwa [k]⟩
  intro e
  apply ne
  exact congrArg (spot r) (i.symm.trans (by rw [e,k]))

theorem Maps.separate (u : Maps n r P S t) (s : Selection P S t F)
    (j h k : H) (i l : I)
    (a : atRow P h i ∈ F j) (b : atRow P k l ∈ F j)
    (ne : spot r (atRow P h i) ≠ spot r (atRow P k l)) :
    axes n (r.lab h).val (r.row i).val &&& axes n (r.lab k).val (r.row l).val = 0 := by
  have g := s.guarded j
  have diff : atRow P h i ≠ atRow P k l := fun e => ne (congrArg (spot r) e)
  have row : (r.row i).val ≠ (r.row l).val :=
    fun e => diff (g.rows a b (r.row.injective (Fin.ext e)))
  have c : (r.col (P h i)).val ≠ (r.col (P k l)).val :=
    fun e => diff (g.columns a b (r.col.injective (Fin.ext e)))
  have y : (r.sym (t (S h i))).val ≠ (r.sym (t (S k l))).val := by
    intro eq
    have z := g.primary h k i l a b (r.sym.injective (Fin.ext eq))
    exact row (congrArg (fun v => (r.row v).val) z)
  apply DiffWalk.Cat.disjoint.mpr
  intro m v w
  rw [bitAxes,u.c,u.s] at v w
  omega

theorem num {d : ℕ} (g : Equiv.Perm (Fin d)) (i : ℕ) (hi : i < d) :
    ∃ l, i = (g l).val := by
  obtain ⟨l,e⟩ := g.surjective ⟨i,hi⟩
  exact ⟨l,(congrArg Fin.val e).symm⟩

set_option maxHeartbeats 800000 in
theorem Maps.source (u : Maps n r P S t) (s : Selection P S t F) :
    Source n (allowed r F) := by
  constructor
  · intro h hh i hi
    obtain ⟨g,rfl⟩ := num r.lab h hh
    obtain ⟨v,rfl⟩ := num r.row i hi
    rw [u.c]
    exact Fin.isLt _
  · intro h hh i hi
    obtain ⟨g,rfl⟩ := num r.lab h hh
    obtain ⟨v,rfl⟩ := num r.row i hi
    rw [u.s]
    exact Fin.isLt _
  · intro j hj h hh ne
    obtain ⟨k,rfl⟩ := num r.lab j hj
    obtain ⟨g,rfl⟩ := num r.lab h hh
    have d : k ≠ g := by rintro rfl; exact ne rfl
    obtain ⟨i,hi⟩ := (s.full k g).mpr d
    exact ⟨_,(r.row i).isLt,k,_,rfl,u.loc g i,hi⟩
  · rintro _ _ _ ⟨j,p,rfl,rfl,hp⟩
    cases a : (own n (spot r p)).testBit (r.lab j).val with
    | false => rfl
    | true =>
      have g := (u.owner _ _).mp a
      exact ((s.full j j).mp ⟨p.1,by rwa [g]⟩ rfl).elim
  · rintro _ _ _ _ _ ⟨j,p,rfl,rfl,hp⟩ ⟨k,q,rfl,e,hq⟩
    obtain rfl := spot_injective _ e
    by_cases d : j = k
    · rw [d]
    exact (disjoint_left.mp (s.separate _ _ d) hp hq).elim
  · intro j hj h i k l hh hi hk hl a b ne
    obtain ⟨v,rfl⟩ := num r.lab j hj
    obtain ⟨g,rfl⟩ := num r.lab h hh
    obtain ⟨w,rfl⟩ := num r.lab k hk
    obtain ⟨x,rfl⟩ := num r.row i hi
    obtain ⟨y,rfl⟩ := num r.row l hl
    rw [u.loc,allowed_iff] at a b
    rw [u.loc,u.loc] at ne
    exact u.separate s v g w x y a b ne
  · intro j hj h k p q
    obtain ⟨v,rfl⟩ := num r.lab j hj
    obtain ⟨g,rfl,m⟩ := u.twice _ p
    obtain ⟨w,rfl,o⟩ := u.twice _ q
    rw [(s.guarded v).single _ _ m o]
  intro e he h k ne a b
  obtain ⟨g,rfl⟩ := num r.lab h ((bitOwn _ _ _).mp a).1
  obtain ⟨w,rfl⟩ := num r.lab k ((bitOwn _ _ _).mp b).1
  let p := point r e
  have eq : e = spot r p := by
    simp only [spot,p,point,Equiv.apply_symm_apply]
    omega
  have og := (u.owner g p).mp (by rwa [←eq])
  have ow := (u.owner w p).mp (by rwa [←eq])
  have neq : g ≠ w := by rintro rfl; exact ne rfl
  have same : P g p.1 = P w p.1 := congrArg Prod.snd (og.trans ow.symm)
  obtain ⟨j,c⟩ := s.required g w p.1 neq same
  exact ⟨_,(r.lab j).isLt,j,p,rfl,eq,by rwa [og] at c⟩

end J.Cut.Projected.Cert

namespace J.Cut.Projected.Cert
open Finset Function Projection
open DiffWalk.Cat DiffWalk.Pruned

variable {P S : Fam} {t : I → I} {r : Relabel} {F : H → Block} {n : ℕ}
    {X Y Z W : Seq} {c : H → ℚ}

theorem Maps.six (u : Maps n r P S t) {z : ℕ} {a : I}
    (za : z = (r.sym (t a)).val)
    (only : ∀ i k, i < 7 → k < 7 → DiffWalk.Cat.rank n 0 i = z →
      DiffWalk.Cat.rank n 0 k = z → i = k) : slots S t (t a) = 6 := by
  obtain ⟨h,b⟩ := num r.lab 0 (by decide)
  rw [slots_eq]
  have eq : fibre t (t a) = {a} := by
    ext x
    simp only [fibre,mem_filter,mem_univ,true_and,mem_singleton]
    refine ⟨?_,fun e => congrArg t e⟩
    intro e
    obtain ⟨i,hi⟩ := (S h).surjective x
    obtain ⟨k,hk⟩ := (S h).surjective a
    have same := only _ _ (r.row i).isLt (r.row k).isLt
      (by rw [b,u.s,hi,e,za]) (by rw [b,u.s,hk,za])
    have ik := r.row.injective (Fin.ext same)
    rw [← hi,← hk,ik]
  rw [eq,card_singleton,Nat.mul_one]

theorem Maps.encodes (u : Maps n r P S t) {m : ℕ} (r0 : Realises n (allowed r F) m) :
    Encodes m r P S t F := by
  intro e he ht
  obtain ⟨⟨h,hh,p,q⟩,one,selected⟩ := r0 e he ht
  obtain ⟨g,eq⟩ := num r.lab h hh
  obtain ⟨i,ei⟩ := num r.row (e/7) (by omega)
  rw [eq,ei,u.c] at p
  rw [eq,ei,u.s] at q
  refine ⟨g,i,ei,p.symm,q.symm,?_,fun b => u.six q.symm (one b)⟩
  intro small
  obtain ⟨j,y,yj,ey,mem⟩ := selected small
  have es : e = spot r (atRow P g i) := by
    change e = 7*(r.row i).val + (r.col (P g i)).val
    omega
  have eq' := spot_injective r (es.symm.trans ey)
  exact ⟨j,yj,by rwa [eq']⟩

theorem Maps.impossible (u : Maps n r P S t)
    (m : Match P S X Y Z W c) (names : tags t X Y) (simpleName : simple t)
    {L : List ℕ} {D : List Batch}
    (checked : Fast.zip L D = true) (closed : Closed D) (mem : n ∈ L) : False := by
  obtain ⟨F,s,fit⟩ := selection m names
  have keep : ∀ i, t (t i) = t i := by
    rcases simpleName with rfl|⟨a,b,_,rfl⟩
    · exact fun _ => rfl
    exact idempotent a b
  exact Fast.contradiction_of_mem (u.source s) (arith:=arithmetic)
    (fun _ r0 => labelling m names keep fit (u.encodes r0)) checked closed mem

def OrderedCode (a : ℕ) (P S : Fam) (t : I → I) (r : Relabel) (g : Equiv.Perm H) :=
  ∀ (h : H) (i : I), DiffWalk.Orbit.atCell a h.val i.val =
    (rankedP r P (g h) i).val + 8 * (rankedS r S t (g h) i).val

theorem sameMaps {a b : ℕ} {g : Equiv.Perm H}
    (code : OrderedCode a P S t r g) (same : DiffWalk.Orbit.Same a b) :
    ∃ v : Relabel, Maps b v P S t := by
  obtain ⟨G,R,C,T,gi,ri,ci,ti,shift⟩ := same
  have perm {d : ℕ} (f : Fin d → Fin d) (inj : ∀ i j, f i = f j → i = j) :
      ∃ e : Equiv.Perm (Fin d), ∀ i, f i = e i := by
    have u : Injective f := fun _ _ => inj _ _
    exact ⟨Equiv.ofBijective f ⟨u,Finite.injective_iff_surjective.mp u⟩,fun _ => rfl⟩
  obtain ⟨G',eg⟩ := perm G gi
  obtain ⟨R',er⟩ := perm R ri
  obtain ⟨C',ec⟩ := perm C ci
  obtain ⟨T',et⟩ := perm T ti
  refine ⟨⟨r.row.trans R',r.col.trans C',r.sym.trans T',(r.lab.trans g.symm).trans G'⟩,?_⟩
  intro h i
  have q := shift _ _ _ _ (code (g.symm (r.lab h)) (r.row i))
  simp only [eg,er,ec,et,Equiv.apply_symm_apply,rankedP,rankedS,Equiv.trans_apply,
    Equiv.symm_apply_apply] at q
  exact q

theorem via_catalogue (m : Match P S X Y Z W c) (names : tags t X Y) (kind : simple t)
    {C L : List ℕ} {D : List Batch}
    (covers : DiffWalk.Orbit.Covers C L)
    (checked : Fast.zip C D = true) (closed : Closed D)
    (r : Relabel) (g : Equiv.Perm H) (a : ℕ) (ha : a ∈ L)
    (code : OrderedCode a P S t r g) : False := by
  obtain ⟨b,hb,e⟩ := covers a ha
  obtain ⟨v,u⟩ := sameMaps code e
  exact u.impossible m names kind checked closed hb

end J.Cut.Projected.Cert
end

section
namespace J.Cut.Projected.Batch3
namespace Net
def memoN (f : Nat → Nat) (x : Nat) : Nat :=
  Nat.casesOn (motive := fun _ => Nat) (1+x) 0 f
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem memoN_eq (f : Nat → Nat) : memoN f = f := by
  funext x
  unfold memoN
  rw [Nat.add_comm]
def fastPart (G : Net) (i k : Nat) :=
  (List.range' i k).flatMap fun j =>
    (climb G.lookup G.n (memoN G.above) 4 (G.above j)).map (j :: ·)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem fastBack {G : Net} {i k : Nat} {T : List (List Nat)}
    (h : G.fastPart i k = T) : G.part i k = T := by
  rw [fastPart,memoN_eq] at h
  exact h
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem fl5 (G : Net) (A : List (List (List Nat))) :
    G.pack5 A.flatten = (A.map G.pack5).flatten := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [List.flatten_cons,List.map_cons,List.flatten_cons]
    exact pack5_bind rfl ih
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem fl6 (G : Net) (A : List (List (List Nat))) :
    A.flatten.map G.packed = (A.map (fun l => l.map G.packed)).flatten := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [List.flatten_cons,List.map_cons,List.flatten_cons]
    exact pack6_bind rfl ih
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem seriesN {G : Net} {B S : List (List Nat)} (A D : List (List (List Nat)))
    (L M : List (List Nat)) (p : B = A.flatten ++ L) (q : S = M ++ D.flatten) :
    G.result B S = ((A.map G.pack5) ++ ((G.pack5 L ++ M.map G.packed) ::
      (D.map (fun l => l.map G.packed)))).flatten := by
  rw [p,q,List.flatten_append,List.flatten_cons]
  apply split_result (pack5_bind (fl5 G A) (Eq.refl (G.pack5 L)))
    (pack6_bind (Eq.refl (M.map G.packed)) (fl6 G D))
  rw [List.append_assoc,List.append_assoc]
end Net
def bk (s i : Nat) := (s >>> (21*i)) % 2097152
def ncard (n s m a : Nat) : Cards :=
  ⟨n, (List.range m).map (fun j =>
      let start := ((a >>> (10*j)) % 1024)
      (List.range' start (((a >>> (10*(j+1))) % 1024)-start)).map fun i =>
        let a := bk s i
        (a,asc4 a)), s,
    ((List.range n).map fun i => i <<< (10*(bk s i % 4096))).sum⟩
def nseq (r n m w : Nat) := (List.range m).map fun i =>
  (List.range n).map fun j => (w >>> (13*(r+i*n+j))) % 8192

def lutN : Nat := 0x52ea97894ca5f31a929da0ca609d598d8e244a817f341c0fca614754eb111c6373a79c4e1704a91068bfdbe8d083cb01fda7ea620ada3ad1bd3ad9fc223e40663896a9d41ba87147c1c2e44f04aa7d788386663008cdb7d45d4d0916b9e5ca6c08043f3500330a639c90570eae8ec580a37c7593ae9544fe62248904ddc81061263941ecb5894075126137543be7151303e10b4f0ba3c409e48cc4ab5393ec20c020fa490cd13aa301193c670cd0df62880badc82d0a9218b6192079862614dd7260811e3a1fda3cd419508664a34a6440ece4c99015d59b9d613988ed0a2ac08ac88e08be8eb68df3af1b74aa53f13fa72b444e10c89191c26f122f2054840c297c863a9b0a0fa3c32d78f792851b275282d930e3b8dd6589878096c716a1d89864b8f856d296a058f0bb7e81e24b3e27a84e919deb04ac0dda9cdbb6fb114fc184d982100d0524d47e335756a758a943022a18ca0dbb19d95899a5358df77f414459e22ec0c5b90a710d0b5adc9116302d95a9b244808799837b1366185389072e521b60822f90f2050c8805c3b47c25ed429d2ca8827e19a6b6946e78ea65511a0783cb39487213252ee15e6b9ace22ca7593e927364ce8ee000051a6fcb0341515943a28e112745f95763ae9b5d1c01853b03bb8dbc9772aa4f6a7e421d3fb554b95d2b311483ec21ddb689222b48e4d329bd20f24625c920630da42645830b3d62f9489663b058cd88e3683f7b5478a82b2d8290c7c1ab04a2445236865e75324e41719184c44fa47764b0dd736cac505041e19bd12dcd2a71764450f28802622ee49764def8635fb69a5985a97400b209a90bc3b3bf4688878a4c996819d427b01bc2798b4468a0fbd65de24ad2c986f04cca749abb771e8afb29e68a8273b06287d9b34b002110d60684bc149420aa90215a3368dfbaba0949d73ef952c0f0303a3495124c23292bd1b7978d19e04d4ac964e66a75c26b62b0df86cd3fa64e6512774b3c9c582ed2208632576e4397a4e2513ed0c45f2d71f15245567ac642fe2da535ad51902c922409014dc879a1b041c0d86c4e5004c346a2539544c83c07cb95316c3727c208364c97cdb543c93250a1cfea8816152e2280ad2031184c1870d4332ace9a5a12a319105020ac19b83535b954851c35d4f2012aa66612a890b5a81f9f48798ab9395514c39631c4ca9dda5e179815f12bb5d1d08b395bb459848075a6529f4d8c89ce1fec9a0fdc8ef07400005981478e64dfcb8eb042d920ad4325660278748cea8e2a52093c9b117f70daaf15cc3af1c54db0ba74714d0830d0d13b14541de21803703a492f1ca12ab41227b881e9fa5b8043e3493fc1dd2aa8ed6e5808aa5693111156bec1fa14b088a2dbb700dc893244115dfab23a7381a691ec9be9f7107e06e919a27cb94a1320773c987289090a942c8b4d0630c0931eb41e4be642811319f463c1a202c8f1d3631fa9c701ac8400f5bdad4631e378ed0581412d939d148932f1f18d535661204a3387a22dbe28db6e88cc0a667548879274b4905d332b235a364c52b0a7d52291de8ecc964b38dd851e1b699dcb159848a0c2781e28b14ded5704b84ab1a5a4527186aab2244ff43d964d1058ae2639cd177608f25e59249c2570f8763f1b00076da7a014b355425aa8c5ba058c22c950b1354ba10bd2061da2144fd281a51141de78b5172651bdc5a1488b3ad56a27c82200e18bd09f6f5b16cf6c469881d080f72f5a7083bca5264ae8a816508d81bd045899c9dea758754d6220cddd030bd1965afb32704f3a8462a11e04e7806106308fc3f0f786ce392160420a2125d706b5eba1a279c97844374958c99059c26a4165842b9b72337602c701deaeaf524c12df389d86e39f8252c54c9a181e44e630471e51a896254586b4989dac32a26795ee2a66df619af1cce119f282026cb2f2b35582ca1b6866b218bae48de9ae7e3c564040df9375b66c380feaa3d49d00005139e03ba811ccf394638b486c2ee60811084d418d809caf1168e443e1cbd49e538a054a281c68d0d1d122fd4f0b5d8143e2d58d2464beab421dab1a4920601d7c2db0aaa9b26b6b553b8b20a8c6c93071120a2124065d41b9664679b9948d85bc10716969b102eec4f5e8a8040c930e5290d488e853a63aaa29e932105a480fc3eab9615c98b96610dd9a84f887dc084810b269f6c5f4927b6ad7b23ca0b2192c9c62884069fd93668825b430ae7a2b8972f501a24cd21999989284c131a17b0e5c0cd443d099585493a7104cb445a72a412e0c8c78614191a415df9819c7f241ae742d6f1252a94c2e51d36a9aec0673c98dd825887aa67542b09a0cca2565096b870c8206bccfa82441e738595762bd3968c3a8aa1ff0e608dc63db864cb216cef0f7e97906f2f3456a1609978960da2d75214ba1519eb3a744addce4f16718c890404a75b898b298b087d465c31963fa9cf4698ff82112695e01fbcb828f068a83a442a0000b88b3519214859f47357633809ec9721bfcb0590f96cc36082c4b0286a28e5677468141ec01d379599d87b88e31b3800034a250399936429d1805bdb871e78abd3452b9cde03b03518e2cbc936da451751cd1472395a68843c0c449d21a45eb3b238122a69307797dec304d5e3718b59d2a32c4bd623b945b412ac5c120948329ef4c71041dc89fb18eadc5c2c11094046966093fd6f30eed488aab8071db1688e59122845996695ba42a62438b11630535fa16307f0e54298473089014d171b78edd00581be63489474e922467445857b3f5941323b3afb9c581069b4b6a3ddfde9bf549cfbe38642088dc0e045091a89ad141df12e67be942961b20883bb9e9d6461d024d1263a690b6554a1949922e1899a128fe30d4a2849e09c7ae30783cc1f6be72c42145f3e44d5fe33ed82e63d2b80d153b60b32fd9e3d2033643ec0fd9b9471d5d0835e4f284171187b0fc6f6c6c1a8c80251e465e3c7a53341742402852652da6999ceca9e52343aa66176f1f2634c6ae68cd5a4a5c2440004a46821c400f888c85b37c9a7a8dc900b7484ec33117414d032c7551d5444060e49e0ee96948c905e4e99999c7ec8e5c8b470a304c64e5158a8da9f684224557c51df46bc76896925a1629675eacdd936528f4a906db4d533be70cb162014c2a1b228409684f678a1e34bac58e4cb37c0e7aae41804b9086255ddb269797148a8892719a09b55865ac8a92b0a00d2743e936cb289a54426743161dde2647a1ce6cafc5de855c1200ed25f5e22c962ad2717154ae513af880beb1fcdc46c11a780f27beda83f9d00d86d2ce82a2a881265ab2ad4631794e8211f3188fd82ca2e2a85cce64d657217450cd0be72710363447694c3428c0d8fd347a40d4a0f44634083c19f078c06a28bc13c99584737bca625a268ca448b34cec09d2ada44e27d62ac11656c03954fb17cb9d0a0076b7b1566c5c3da1ede52246a276c4116574210171ee8206f5b10cb845b6eef37cd4a504e24af76a4544cdc5956d911b403c1be000023086826845913c1c64a7656243add79359a30c41e642dde0ba81888e4f470f9acb87d8fb45eb93853633cf8925091c082a21688f05f9539f30a80c48770641c204822b90fd6e09ef45666cf4669c940465828fd8418b7e213463aebdbf81ae8a2bd787b41a30a63ce8ddc5e273308705e7496356c651b3c4177713852604a425a132c43870af11bb6ea630338503b019fdb1c11133bd9616eb08e8a92a8fb04c07cbe7582a9d947fb7224ee7e10084a5d26054d5dacd1000007a69d89d032830523138f4a2d46b5f012c9ea85469c2435e78726305f3b5c88e32b3489341dda57c03a45511366e09eeb0d0122bc83f519c50c91a003514159ec09c297966244b2b42e62ac651eb29080b6d44de66c00e10c9c60eba98f91c07d49af7013f2087315a1588084b7adfa1ec1bb05e2d9c980070662cfeb584d1ed82727549700003245147a94f0488aeeb44c823d0c4cf4911ca344dae2e1f410dcb762ef98a304432044343009acb7218e2dbc05202d2bd5f6a2d6030e456651f1257f2f675113cd7df38b0da02a916e8a16a738d6034d0e74b0e8dc8e8c01e8a9e5998b5e41840a4f8cf8c14bab1e58324757725fa5f0ad124743b9d48b1b4b224949ea1817b9bafd7e22dc52c055a71aa6d40c4d7036cb5650f1dc8158c832c75191172c94610038d14648319fc429aa04078a5aea5c6e6e61cecc9203879c5404ca9a2036237eb785d310722b5b4b874a6c5a0705e1c92c50767af49184a0222e81947a730f748a94d4f635386591d599c53b1ac31d96c0a8b0663d2906521102a2d2a05604042b87d8f90b977fb8ae9f1c62f57dacc45330de7b24d455933e33a18fbe586085868408a492c9b0b5bedd5e05f50ebc941300dac89faf6a5f43cb37b85955a664c7ed9390920289797a03a1e07f76c526d1d4c88323d2da563ac2c4034f492ccb8a33d397d24f4077d2c49c9eed22788ccd0306625507509deea1321f050c1d82c3a6b2381d7e6d456699e885bc65756c8a954b53a847388282b12d27d60b5271f2a541d09754de3249200f110341421b5c8d66bd058a1c3f3437019d2a03f956b106c2f7ce89440d70000092cee8aa6229986015c51e24c9b5990a6bc3b200d0b213ca0d4c6f28cc0976cb90f9176a681aeaa1992cc27329419d844a2612a32881ca5afa508e1d14a8211dbb5e890b3eb73b048c6821e839b9c3221855e51cc57daa539763dc620812a2b820c40229b0e726e84717571906013711c724cc28090b8dd13bd6069f0073e97a0a9037e64cbce6390ada03c1615b2ccc0f3c2597f09b49504d768c210aa658e868972341a24b3b90e3a286c8b783501ca0dff1685bf8c69bc62423038099d3475c54844ca0e8ca74a11614ada7d571032e5a60c66680c7f874e9d04e3a350d8e3ff4b9042682126a7a02f042f47f02ab9709c968f1068b4598a40ea2750859da200056085c97a82ce1c0a3291881493552cfd4091ce47e2ec88bf3813474f680ce5c900cb7fc7aab067a7c8826225b466386c5d2682d575a5854aaa1b60ec5214fa5687663a386aa0517fa3d8619a1d437a3cb08ee6777870f759a08e441b8da0a7a00024b06986b42511da1cd18f04da27f053d6c518190cadf151ae1d4e23cf419cabe3539a2de98ae87649bc50683b190b1a9242638c0ff97940ad36e1c7d22d6985d5321b9a605b4731011cb00849a354c087d0b20c52f424ec3f086a66e0bd8f953b302c9c0d7328aa147d265ff277a9b8bef85790c28009ac1f203721c945b0c6274b9fa465d5fa4bea473121666e528f5b6845372ad5a7ae0e1c08264f49069ecc9f02ec263e6a64112bb3b955969fc3230c7a7cab728e4385ce8a1117364a047e31a6330cc1658b3fe818379c10e3bc79aa9161a4aaca3b403e04876d694ad16496e5a102891993a117212b2d02da95c397d219f7298a80507195e5117022982cbeed7f438c2c83b30804d3072e4a50a71a588e930508a54d80a9b5d45d89036f6282ede11100317b8070295cc6e5f889542e3a7879a48a40a0cecdf24590642bdc2cefd740128295ab23c2f59d80c9ce7281eb025fba69c49f25b89cc8f8661bfc09249c00fdaa505173f04f2c711e62421436c4710210394f088a61e491b66fc4d8ff3451116bbe5b192e717cbdf936c50b8bc2c39d512093e6c1e110ae7b87b3acc8f861e9db01296d744a78c475163e90c02e32ad85d28748fa93501122f3830c527a868562152012d030e5ce2519718128671c13ccf87af4569841cc20f405c83f1252be8149162681285289d3e81f4e44ea4e2ff6252cfc1be30609f263e7fe15c5a483463fea771e260b43be97f266c7903c1240830b3659ba1f64c4e3f7a2ab72d42071e7e0ae8a8520d8792c9e9eee84215fb8902681ed1189f907c4f6d862b612864a33300804dd871e580232f5878f1f77eca69acd418359a125c120a28da24cd7eb2db7c9b4d1a8e73c6c815419aa5241baa1d8f4899999daee05c11f31cab1a8cb31ac975cd1d5b6d5b8b7a53054f09278180014b84a531a341675471117e81f51d288d3a742dc418df33cab4f82b48dd9fbc80a5a8dd37c109ddf5c3328cd0ba45ac53543e865e7227565800eae54f1114dd0c2107849f26087784be5a63c391954e305fa48a75064c667287b902484c8f625ae4878cd1d95014650384c759b272c2885638be51b86da9f772ac21646e916483af8e6c11e08f723620b51db58912d687525b6d20b19f9e59e84e3d5c374dda14f1b2c33ea3e7561524a846dc95826adfcecf00c54e1d6b4b175a9100e0dd30b906c368be22855c304ba74813e6b64f194441e4871a5d9ae51643e8c99800137d414874049aaba9b50304eec4ba4f6043555095883e3b688aa69820ecb8cc3522b3d5912816071a7b4d050a40d574448cb8936c8b4f9c95cdb02819bc9a5190f43f2edc9b8d7d2cb73f934cecd4434c933a406cc59a0f3bc0b242659ab3d1279939c87d15fc3565df20a42b237d0493ef01de8d12602bcaf14132b2675bc55db3327277438ac8812ba979a27917af8956705f94d4c802401b8c6be6c24ff8d4151003d3164f81930da93249fd185340431130dcca92cf190c1560d2aa335c82518485ac9f4156d45118d9dd2f2c4ace835ba88fd948c631fe1fb41ce2cb8e59718b62a1802719d29464d770d2b947125d24d0219d14f0bf3a4393d04640e5b7c68c77276a08a261daf90a4a2d01b490efd4737a3d67db036a271421cf14479421a0824a0f1427b3e468678d1fa03543d4a3078e027ce729968d4c23ce1cdf06e814ca21c5a33323468ac09138ec166d476ced98404ee2c2ab74aac8a1aa827e964315a733046591cadd8fa03aa00aa82314c6050a973c8170a181983b945aded4882ad2086c5d6f51ed62047b8707ca4a29e46b04513ba1d31050302cb09bf4221df80bc23c7bb391841175af5c79c086a324e12657b6e1808ef45243e6db8d2959a109c9c764b086abb5499d15261919bca06596557b6cc86046e7e3007cdd41bfa3c800277e08d94590d581e26980922ccf844f105438cc742a77813ab152f90ec491baf42a935a3b851881c31085d3cc8a650ddf69605d97a006352891cd8e8f485a407d0570b2f9a78fb6040fb59272f602c64e240626c96cf3d072ec496665425a173814f402a31040b484b63c2919bf2dfc73a01249858da80328dd10f15090656500e15af0121385457630d0fe08d37088587be06e8ad265c6d02142339d1072618c009226058365bc7f11a41075df9701a282140b8232167abb09ec37f643c1af4afc519d18f5f7950f6c6cc1a439905356f4f3b3449bbcd445e3a44b99ce5421d49c8bd0e034977de1aba2d5195623367d7024184c6bb8c638e1593fcc0dbcaa43806ad0c488cb2a420710c130b00e488e0050dbb0054c65d3833957aa820ebcc074b63fb95251c288d089e268ef77be2c320eceb10244749952a4b18951f928904d30703e8b0ef9e5fdb058ade9da2fd2400faedc95d049e1c447e26c10045977298423a4c5a6454e43a2ed98d13454a50001a0607b85ab4f240027517386547523060ee118d3a4e3e5c8145d39346c841af851ac4b31623d54d925474d4ce148030d80964f112e92640e702fc216ed8970912282432c92a9a4a4d84d1673bbb9e8457d85501d5787155714a2702f86e11a74f78fe4c358298248ab2bc911e9facb88672571a195c9b1a14c281ad1e650634033dc1a609d84694c1a3059909cc8998a92b554f17341d8ab23d9ca409d8b2a0168408430db67cc89c1da666d6d88074000433458b8c5586ebba304c802e84710f90fad7ac9b0891b80c5a0fc930a10e870715b6e00ac91980228fd16f918cdfb8a20f642966ed7328bc8d58d9d770cc056821c211b4c5d40cfec112ac2a3a147c07c30511fd276007a4bd76800069d064c8c25155efbd4e7073c205e9118d20eec039a26a7b80903f4a18c0d2cf52974890b9728e08009b8036e2f98f0fa5c0243815816f07ae2f097fcc55610c124968645ea244444c218644426c1f396ea62618f42f96e0b6d0155f6405d9932be750afb83668b66a6c065d2ae461e8332d05e7c514b4b015db2f7246ba8d2c64f47b92fc14af38c40b86d543a0ab2c6a2e183e8a219f353e294e361ce406d4fed0f37e3a5cad43a4a06b921d9c8c122e0f49d20a7a86533346aeb5f065a0c40a702a42b1f1dfecf8d57d0a61ec6ac83a14b0a19f2480b52bbc3ac97f89f4be4decad27ed123de5d0ef6c4ba948f2b1c402a594cf29267d213d9e20182506bdd07beec06b1afc99a42dd56c29651cc1577d5ce39072a6e91fa0646d535da1b86dca7eb572f7287c00077322902b4930c843b1963c3514656cb22e86b8c95328b0844a60e4a50229076c48473a8d00e6d10b51c35458f440882045309b8baa600b8e0a006e76060e782a3325638c0756c879d7f02a0630732b896b44643636334f9bf96fcde23033a6551f0734a095b1c3ed2f6800e9938c6c64b8d03de7e1792ab39281a0c51274bb41580bd31c0230cd52a0347d9178d1a06600c0f51e9d3106633a495d4a5460e29f1d963547f9c330de6476786b33d06c53c24a8d64766c7727ead86430a8c4e18334d4cf4b76420ce42b2120ff015471cb4b32140b040204154ba160bce1f766d9f240b0b981473fe26e02bb8003e3c7226309f9abf291ab328f50a6969d0df4f43d94baf3522baab28c8b3e48e39d11cd63f03304b1205e08679a43468eb0236944928408c9c21205b0e5cfb8804abc40885f6438076134b2511a52605534dad88fc500442bdb2954bed0b63cc4099be018e166400ab50bd464d81e3f7127a4e566112443f428a4f23cc10d880f4f043c59bc7f8116362c5f09b58bbba9cf9888487a91ee76ab6a78bac780b6c2d48f201ce0b3d3620a59d736b8b67119ed158e6005c24a052340889cbe9a9371281bd93e1ff6d233fe3c48ef93353c086126e6626a2a283df814287923dd857c1331180f861894313003b0a006c3b77e3594d64e088d9afd1f24d466c7b3506e87a399d0b7c7286589752b6a2dc2a6781296cc673a917e23a0e9a20b3ca05667ed2d37c0beb63322d543e4e415ff2a64dca0ec98025e3c329c292032528749058943c594fa06d66a1438bd8db1ca92364834d7e3db059588d0e5b46fce84d86e453a19e755950655efe60c4ad656a306d90617c170b3a36b5a8861c4d713e8000105024c9b49dd53d6aa783d91508386193d502bded051f44412693e46d79bc3218bb46bd73f1d95322035a0e96466ab3cb87c86a88271bd3eed19caf009875b3661dce43f97922f159aa6923f8d793fca87315b25cc90c28310994c64106835c308e7cea279dc89556e8ca31fd839a3945b0026d289c323884cfa298e8e8225b70ee0226d7ba2c9219cdd3eca26b9de5061244270d087e61e978d9ce235070d6e7c434cc655f8eba8ea60f1604aa354e58f39859131f280118950a102a064a2c487c109bd310170745381130e802f937877c11d3912eb1e6f191657300d48edc59a0b8ea1a84cd618940955c42f7e29ba68f13be945303a0227c10538e8204c97b491054cede0e05d34c9da56bcf52831cd68e2b79a7407e49a162405ad99cb9331a169e7c40e25a9193f884906d38dcaa0d93ed77384c61423242b06e4cb484ee8718bc4bd96c8d15df344c2deb3c9ebc8752bce8b7948d94e62b793441a8691072949c1c01f77169622ae0131831b93f3792018243a419820390027004ba6d5e875d4b5aa462331337bdc1d408eca8188a50cc1a5865fd15b8bf27d65cfb885b02cba42334c50e6c674a4b40a1691ff1730ea03b69d15c7a7221048d51619b21350400095a5cc39a10a97050464a926b6733d06152bc271405ec69a7f182915604785c357139313088f233f834a118d1709c314d53a0eb3d913ac0582177cc3b49b600004582b0a8be1730f8af562442cf3098e09b7e8cb8fca31628614a7321aaddc0b4011aa8144491cf07ba3f401cbb369c91817bd38205e1a3c0e53db3f401a0a5a5ca07f806a63ae001578f5a5fcb074963d4112f2211f34c490bc5b55f5b321d401b26a63a5079e82e14aabb09189627b8a95902ca1c2c6307867b1491cda9f8df6569a063b348b6e8f8648d5819405242abfd55f2f623a0c3382d21d589e9bd5fb2f2d6c411e10086787d1bc3d4183de6b133455ae8e57d520e247c369a1b14f8bda000228925cec41a76ca8d6cca0252a4f8ed5ce873551bb1e607e4db60013fd8161506382d8dfbf1828964868d3cb7d302aa39280e1e67fa7152e0f3e2aa833c9d0abf1bf9aa11f468c00bbd3598aae960dbb29fe46f278620d49283b227e485d3846a5763c8503fa38d320880152c5e666d015c51b36f7ff8e427e548c8f4ad353ce5d62ba191238ce6a32fc0b9e67474693880c84672d804010d0de9a41a4aa6623c220294a1690240c640017a607693c66087e53c686b4efb3744562f78bb1f2e1e93b478b016923a7046202e699c28ab05b8a4227149a1bd3fe8ff677b3c04dca8a6fbf7918af445f0c32ffc009df66b18d93e45b1c37399c8e4e5d316d78098c85f674c3c9cfd5f0119843dabf93704bf3c2d23ca1ac4994f2cd22f4e53482c7b1620da284d0a71d552ae0c42d42416b846b54384f9e8279b427aa0f441b3d4bd9d10e9f19bb9765cfa990a0e4d521f04123ee15ddd6aee6978ab308fc9fd315191cc4031f35bcf9a770b731fd4724098e184cf1d196da112a2c39b68992824268fc9e351a76e7198a3ad3064a9cb196433ff509c0c521cde870682200bc3bd390bcd995aa469a0434d860aad7e251de513010053409524276e5d2b4a949eb469a6c931014e5ba16081a4622478dc3278e1011806d909862ccb55de85ba7ac95d7941cc0d0f48749bbee988898b93ec02e9041c70042bcd2d51187bd011862060c5fc97e173cd80422a1c92910b3172876971d081161269c2541cc96fc94d9cb0a87138d320a223b570a60ccfd08b09baa70f6202b7cbb6bd15f45e0f84484c24dbe8fc4509cc6edf11a088c1ec00d69c2f741760713f394b01fd31c1574bf52568961f2a1757d4e9f6a58f3852848b7b82054b1633c1cd1bea81645a86403250a8af83a005a2278fd86c3a00df44a0b6b0ab59f5323da1a97b08a07616ca193e93ce7351b40f97fec0a637bf7a25669d30224fd9fc96f2aa139c6fc8f900b3311834ff1785924c9f69c176307f0c80a9566c8a31ffd3f18f42798ae71c532f3cc9a4c422803a1b869111d2942044fff03a66027893bc22a8bac3cde2a91c61fb38016d1371bc9fe8eff45279108b8bfcefa8d8b6366712e87800be8f24f7f43d26dcf0850c94ec5e5208b0f84cbaa430f20a6b49f3a6cf0793d4221a6ece7ca0dc3dcfb6eb497811f4c5261f35b4edc7f204b4ceadb28af44b4263c65b9b1d54a92c8142490d7060174e40cac99fb0bdf87288052a481748a4e9a620268572308db9c1c1b43155de4f55e4e68649b310e4f9481003a5a5ef230f5fc2e750889471722e3458212996f3391c4d05057019f426c7b07cb22b83de6118fbb9884660f569b82e8fcc0fd156a4a87c8be96a50a4dede58a1ccd02a18e85339fc4edb0cfa16b03ea286844f6c9d27546abfe63744a8c06cfd2a98df402ac1978513e9d8a63f66c3ff63ce57232eb49600c3472939ff997e9dd8ba3c5187c0b51bc1df9e425fd8d84cdddfe79143c9e0e53890384c0619ad13663d3cdd68347da97798a0d6a3f84ce5159096dcc4a8a845c1671f99f3f08148ba39a5d0aa36c0d95ddbc9926b27b0033de17ee8431718b025bae2556f84d5f2a1ee8fb08c9a6c7e51560f8da92f6e1cc4318e7cd856afd0cdb24a346369808aa4014784bb119af1e632e4014a4ccbe8b9b0f46eef208d7bbf90f129b84bb59cf4d4199771ad133684a4a8382a67a0a39a546d5774934002afd85c52dc56f3e523ead35155b52072e73d6af36458d85517843358cb65258b90dda35c87784b1e965da99a4a7ccf2692bb90020b855bb1f41550e59abac6b783996a2e31ad84acbb129d348001ab70552d5c78345c212894d0010aa1e0b093000bc10000000
def nn0 (a b c e r : Nat) := 0x420c00002106000010830000084180000420c00002106000010830000084180000420c00002106000010830000084180010020c00080106000400830002004180010020c00004086000020430000102180000810c00004086000800430004002180020010c00100086000420030002100180020400c00002184000010c20000086100000430800002184000400c20002006100000c10800006084000030420000182100030010800180084000c00420002180100010c00800182004000020c10000106080020030400100182000030810006004080020c00400106002000c2001 + 0x8200000040040000008200001040000008008000001040000200008000040040008000200001001000000208000001040000208000001040000008008000040040000008200040040000200200001000040000008200000041000008200000041000000200200000041000000208000001040000008200041000000200008000040040008000200001001000008008000040040008008000040001000000208000001040000208000001001000000208000001040000008200000041000200008001000040000200200001001000200008000040040000008200000041000000208*a + 0x8000001000000200000000000040000000200000001000008000001000000000008000000040000200000000040000008000000000001000200000000001000000200000001000000000008000001000008000000001000000200000000000040000008000001000000200000000040000000200000000001000008000001000000000008000000040000200000000001000000000200000040000200000000040000000000200000040000008000001000000000200000001000000008000000001000008000000000040000000200000001000008000000001000000008000*b + 0x200000001000000008000001000000200000040000000000200000001000000200000040000000008000001000000000000200040000000000200001000000008000000000001000008000000040000000200000040000000000008001000000008000000040000000008000001000000008000000000040000000200000001000000200000040000000000200001000000000200000001000000008000001000000008000000040000000200000000040000008000000040000000000200000040000000008000040000000008000001000000000200000040000000200000*c + 0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000*e + (r <<< 1815)
def nn1 (a b c d e r : Nat) := 0x420c00002106000010830000084180000420c00002106000010830000084180000420c00002106000010830000084180000420c00002106000010830000084180000420c00002106000010830000084180000420c00002106000010830000084180010020c00080106000400830002004180010020c00080106000400830002004180010020c00080106000400830002004180000810c00004086000020430000102180000810c00004086000020430000102180000810c00004086000020430000102180020010c00100086000800430004002180020010c00100086000800430004002180010800c00084006000420030002100180010800c00084006000420030002100180020400c00102006000810030004080180000430800002184000010c20000086100000430800002184000010c20000086100000430800002184000010c20000086100010030800080184000400c20002006100010030800080184000030420000182100000c10800006084000030420000182100000c10800006084000c00420006002100030010800180084000c00420006002100010c00800086004000430020002180100010c00800182004000c10020006080100000830400004182000020c10000106080000830400004182000020c10000106080020030400100182000800c10004006080020030400006102000030810000184080000c20400180102000c00810006004080020c00400106002000830010004180080030800400184002000420c00002106000010830000084180000420c00002106000020430000102180000810c00002184000010c20000086100000c10800006084000020c10000106080000c2040 + 0x8000000001000000200000000040000000008000000040000200000000040000008000000001000000000200000001000008000000001000000200000000040000000008000000040000000008000000040000000200000001000000008000000040000200000001000000000200000040000000200000000040000008000000040000000008000000001000000008000000040008000000000040000000200001000000000008000000040000200000000001000000008000000001000000008000000040000200000000040000008000000001000000200000000040000000008000000040000008000000040000000200000001000000008000000040000000008000000040000008000000040000000200000000040008000000001000000200000000040000008000000001000000000008000000040000000200000001000000008000000040000200000001000000008000000000040000000200000001000200000000001000008000000000040000000200000000040000000200000001000008000000001000000200000000040000000008000000040000008000000040000000200000000040000000200000040000000200000000040008000000040000000000008000000040000000200000001000000008000000040000200000001000000000008000000040000000200040000000000008000000040000000200001000000000008000000040000008000000040000000008000000040000008000000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008*a + 0x200000040000000000200000001000008000000001000000008000001000000000008000000040000200000000040000000000200000001000000008000000040000000200000001000200000000040000008000000001000000000200000001000008000000000040000008000001000000000008000001000000000008000000040000000200001000000008000000001000000008000040000000008000000001000008000000001000000000008000000040000000200040000000000200000001000000008000001000000000200000040000000000200000001000008000000001000008000000001000000200000000040000000000200000001000000200000001000000200000001000000000008000001000000200000040000000000008000000040000000200000001000200000000040000008000000001000000000200000001000008000000000001000000008000040000000200000000040000000200001000000000000200000001000000008001000000000008000000040000000200000040000000000200000001000008000000001000008000000000001000000008000001000000008000001000000000008000001000000000200000001000200000000040000008000000001000000000200000001000000000200000001000008000000040000000008000000001000200000000001000000008000000001000008000000001000000000200000001000000200000001000000000200000040000200000000040000008000000001000000000200000001000000200000001000000000200001000000000008000000040000008000000001000000008000000040000000200*b + 0x8000000040000008000001000000000200000040000000000008000000040000000200000001000000008000000040000200000040000000000200000001000008000000001000000008000001000000000008000000040000200000000040000000008000040000000200000000000040000000200000001000200000000001000000200000040000000000200000040000000200000001000000200000000000040000000200000001000000200001000000000200000000040000200000000040000008000000040000000000008000000040000008000001000000000200000040000000200000040000000000008000000040008000000001000000200000000040000008000000000001000008000000040000000000200000001000008000001000000000008000000040000008000001000000000008000000040000200000000040000000000200040000000000200001000000000008000001000000000008000000040000008000040000000008000000001000008000000001000000000008000000040000008000001000000000200000040000000000200040000000008000001000000000200000000001000008000000040000000200000000040000008000001000000000008000000040000200000000040000008000000000040000200000000001000000200000000040000000200001000000000200000000040000000200000040000008000000001000000200000000040000000200000001000000008000001000000000008000000040000200000000040000008000000000040000008000000001000008000000001000000000200000040000008000000001000000008000*c + 0x200000001000000008000000040000000200000001000000200000001000000200000040000000008000001000000000008000000040000008000001000000000200000040000000000200000001000000200000040000000008000001000000000000200000001000000008000001000008000000040000000000200001000000008000000000040000200000001000000000000200000001000000008000040000000200000040000000008000000040000008000000001000000008000001000000000000200000001000200000001000000008000000040000000200000001000000000000200000001000008000001000000000200000040000000008000001000000000000200040000000200000001000000000008000000040000000200000001000000200000040000000000200000001000000200000040000000008000001000000000008000000040000200000000001000008000000040000000008000000040000000200000001000000200000000040000000200000040000000200000001000000008000000040000000200000001000000000200000001000000200000000040000008000000040000000200000001000000000008000001000000000200000001000000200000040000000008000001000000000008000040000000000200001000000008000000001000000008000000040000008000000040000000200000001000000000200000040000000008000001000000008000000040000000000200000001000000200000040000000008000001000000000008000040000000200000000040000000200000040000000200000001000000000200000040000000200000*d + 0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000*e + (r <<< 4983)
def nn2 (a b c e r : Nat) := 0x84180000420c00002106000010830000084180000420c00002106000010830000084180000420c00002106000010830002004180010020c00080106000400830002004180000810c00004086000020430000102180000810c00100086000800430004002180010800c00084006000420030004080180000430800002184000010c20000086100000430800080184000400c20000182100000c10800006084000c00420006002100030010800086004000c10020000106080000830400004182000800c10000184080030020400084180000420c00002106000020430000086100000c1080 + 0x1000000000200000000040000200000000040000008000000001000000000200000001000000000200000001000000008000040000000200000001000000000200000000040000008000040000000000200000001000000000200001000000000200000000040000008000000040000000200000001000008000000001000000000008000000040000000200001000000000008001000000000008000000001000008000000001000000000200000040000000200000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008*a + 0x41000008008000041000000008008001000040000008200000041000200008000040040008200000040040000008200001001000008000200000041000008008000041000008200000000041000200008000040040008008000000041000008008000041000008200000040001000008008000040040000200200040001000208000001001000000208000040001000008200000001040008000200040040000000208000040040000208000040001000008008001040000008008000001040000008200001001000000208000041000000200200000041000000208000040040000008200*b + 0x40000000200000001000000200000001000000200000040000000008000001000000000008000001000000200000000000040000008000040000000200000001000000000000200001000000008000001000000000200000040000000200000001000000000000200001000000200000001000000000008000000040000000200000040000008000000000040000200000000040000000200000001000000200000001000000008000000001000000200000000001000000200000040000000200000000040000008000000000040000008000001000000008000000001000000200000*c + 0x8000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000*e + (r <<< 1848)
def nn3 (a b c e r : Nat) := 0x420c00002106000010830000084180000420c00002106000010830000084180000420c00002106000010830000084180010020c00080106000400830002004180010020c00004086000020430000102180000810c00004086000800430004002180010800c00084006000420030002100180020400c00002184000010c20000086100000430800002184000400c20002006100000c10800006084000430020002180100000830400004182000020c10000106080020030400100182000030810004180080020c00400084180000420c0000210600002043000008610000083040 + 0x8000000001000000200000000040000000008000000040000200000000040000000008000000001000000008000000040000200000001000000000200000040000000000200040000000000200000001000000008000000001000008000000001000000008000000040000000200000000040000008000040000000008000000000040000000200000001000008000000000040000008000000001000000200000000040008000000000001000000008000000040000200000000001000000008000001000000000200000001000000008000000040000000200000001000000008*a + 0x200000040000000000200000001000008000000001000000000008000000040000000200040000000008000000001000008000000000040000008000000000040000200000000040000200000000040000000000200000040000000200000040000008000000001000000000008000001000000200000000001000000008001000000000200000000040000000008000040000000000200000040000000008000001000000000200040000000008000000001000000000200001000000000200000000040000008000040000000008000000001000000200000000040000000200*b + 0x8200000041000008008001000040000200200040001000008200001001000008200000001040000200200001040000000008200040001000200008001001000008008000001001000008008001000040008200000041000000200008001000040000200200040001000208000001040000008000200001040000200200000041000008008000041000000200200001001000008200000041000000208000001040000000208000001040000200200001040000008008000040040000208000001040000008200000001040000200200001040000008008000041000000208000*c + 0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000*e + (r <<< 1815)
def wordN : Nat := 0xa1503d0af32852e142b35a175fd092e284f5742cfaa11c5509c52858c742fed00210ccffb671fdb1925c8c8973dc4ba4238b36fed8e92e4744b9f025d241c583af341c972084b9174b89c979cac9725625cee12e8f8e2c2579a124b90825c94a5c4e8bce07799014219e503cf19f6284b91412e7389742c7165ebcd2f25c9712e4c52e27a5e727bcc93210d0281e80cfa004b8a0ff6d0718db8970dca076e7f6babfb5d6714eb8427512e3affb5edfdafd25c7b12e3f4bcdf4842fdf56867f6c80716184b9184219033ec965c1ba714dd8426f12e000bcdbbfdaedfed7792e3b4971de5e6f342177fab43ffb64638b0f25c8e210c8d9f6452e0f5fed7a9c53e5799f24b8f52f37f25c3d5085f2cfafe9706f92e398971be5e6e24216ffab44bfb63c38b1225c95210c799f62b2e0ecfed761c53c9799e44b8ec2f37825c3b1085e4cfaf0970747f6ba1799d3798e84b874d4f3a19f5d32e10a1c59a12e44d08614cfb0297072ff6b94e29c6bcce325c72979b812e1ca842e367d704b800281c91fda485e61e5e61212e07953c4867d1e4b8003afc01fda0054f04ff6d090be84ad74226aa134cd0874d7effd424d4a1301509ffa8498cbf2ca5fb982fcc057edf342aff5fd34002b21b8278dc43d6e57fad7e39d674cb1f8e23052a34595ba74cb3f8e13852a4c594bbf1c5d1652d8b29d0ca9623f80d0a5418b298be38c42ca611654e9952cc7f0b2d84572335b2fa2d8fe0cc2caa2f8e510b2a845955e654b81fc4db612688cd76be8bb3f85f57fafa7e97cdf2dcc3b6e0ce3715adb860200ca912fc7094339d620aeb43d759353ae74487f1c430ce230b29181b88c4f04613c233ba9ebe38f419c8c1654c8672301b9320dc8c13c4c8b9a30ce1328e80bb3605867374415ba87add26a6ece88c7e386219c271651383709c9e04e2782777540fc7204339242ca8e0ce490372381b9242788e1734919c2391d075f1c3a165249950e81b8924663a13c248b98e8ce0928e81ab360d0670345941a0dc0d2780689e035dd547f1ca30ce410b29c0339040dc7006e4109e1c05cd0467070474177c70b8594546542e06e151198b84f0542e62e3381523a07fe383e20a1f30110b6107c1b83e4d42162b0f89e0854d03e670214745859b2c0338ca2ca580ce328371601b8ca278581733299c1611d02ff1c171650819505c1b8204661713c080b985cce0208e8006a702fc70144140a602046c2028370149a808c560513c0229a014ce0088e8001aa007fe007e380366cbf1d5a1302d089ae84d38bf1d4a1400d09bed7ec0abf1066d8ceafe0057e4d8db26ba13c95088d5b60dedb3026db7dd0ac0d7f596dba6c00565b71101b9606d4f9375883bacea5a5f26a51666e883b74ea5a7f26c6166459b13487f5902ccc4362698fe983e4cbe468d55f56a9fca18599946c4d61fd617c9b048d1b2bead93f96d581b6a7f5b4df60806f6e2b7370c0801a2026f9313037bad101d64d6eb16575cea903e4c800de4f1667e867be8595fa5b6fd19d7ebec9afe4cd60dea416660067c8033e302cac0070900ceb005da40732c04780659d8301bdba880dd26b6e8b2b7675461f263006f1b8b33bc33de62caef2db778cebbdf64dff266f06f628b326033e4619f1c1654c03848c675302ed233994c23c0efe4c760de3b19d7a867140d89f219e502357c8ce9405d9f2732504780ed9d8741bc1e2ccdf0cf710b2b7cb6dbe33adf7d9427c9a101bd8e2cc890cf8f067ca8595120e11e19d448bb478e65128f02ff93178378bc675d819c38362790678e08d5e433a38176791cc8e11e045f26e80cf741658898b5d033a22537741cc8891e197676cb06f428b317833e1419f131652f038428674bc2ed0a3992f23c001aac39f261c06f0e0ceb94338246c4e30cf0911ab8c674242ece33990923c00fe4c9019e482cb01b1692067406a6e4839901a3c00083401f4201f9300d9dafd1057e3f8db1d55f981b6ce657e9b1422cca1401509285b620edb8026d93636d0c2842cadb234a10fe508fe28560a00ace6e582ad3f2dd66e6b2fcb7e86727c0dcfc2caf70ce2201b9280ddba6e6b3fcb778671e00dd102caf80ce2281b92c0dcac6c3070ce820672c88ccb606e710376f8671680dd222caee0ce1a81b8ac0dcc86c3090ce840672cc8ccc206e9c0375bb322dcfe0ae06eb60373e0b2b9c3383606e110374a9b0cbc33a5c19cb82335081bab80dd7acc8bd3f84d01baec0dd7ff96bf9fe5fb7daf80dc0d678dc0cf041360204f9b83f8dc1650066d08ff2c4c070ea0cf120b2ba8595d6814eb2351efe59000e1ec19e471657b0b2bf4b71fa33cfa293347e5c3033cfa2cb0c1655306748067a30527251d5901cd495360156780c0386f06781c595bc2cadd40a6e91a8a7f2c60070ed0cf168b2bb4595de5b8ef19e799499bbf2e1e19e87165878b2a7833a4633d1c293910eac8ce6a449b036fcb7a883bd47f0986c2f90ce7a8b2bf8b29f233cf52937f0eabe4e69fc9b018b3c0e81c39833c1c2cae61656f96e37c679c452677fcb89067a40596242ca8f0ce8f0cf4a8a4e2a3ab1e39a8aa6c0a3f2dd820eec1fc191b0bc8339d82caf02ca790cf3b0a4de03aaf239a7826c083f2dd020ee830374b7dba0679d2b2ce839a74a6c2a6cf26819e7b1659a0b299c33a1433d13293810eac28e6a049b0006760b7e5b9441dca3f81436171867394595c0594e319e72949b80755c6734e04d8000ea803e9805f9648107241818f1bec9033c3c596241cd0f136001a9400fcd04fe5b6d1ddb6609422f35f90536d4d5b6528bf3986da8736cb31b6b98bf6656da6b50833e8427f425945f950d087597e85ebf6fca1083afc9aa844dabf3f8a1362afec15b74dcdbacda1566d0a9b97f4dcbfacea15670029b8108813bfcd12082ad40ddd734139fcd5881bbf49a94006f191fc8c867c84594a20708d03703882ae80ddbb3413afcd779351e40de3a3f91d0cf920b29480e12606f073c18389fc104fe2e527390ce4501c1740dce806edf26a2e01bcac7f25619f1f1651c81c20c0de127830913f8409fca4a4e7419cc30383101ba740de06d8b0113f9e28017c0e1aa070590378a0fe45033e162ca130383301bcbcf065e27f2e13f98949cf433992070a20375781bc9db164c27f405006081c3640e13606f41b05a0bae3680e1b9738dc0ce04067b7041c0c542dc2946e0fe82143810608dc38a006d33abf35d419c260cf75083bac7f04c0e0eb0cf120e9bae75c4a06ef6fcd7b06710033dec20efa1fc200383e833dfa2cafd2a12181bbf5f6c8c06f0cfcd860671ac33e1820f181fc3583846033e402ca7a037928e9c80e6d1806f254d74c81bb7ae71bc19c0c0cf6f083b747f0180e0dd0cf038e9b7675c1606eedfcd768670c033dda20ef31fc180383cc33dde2caef2a11881bbbdf6c4e06f0ffcd878671bc33e1e20f1c1fc3783847033e462ca81037910e9c8ce6d2406f224d74701bbd7f35ea20af526d7c9e0be44fdea3acfe2937c9cd8e80ddfc9ae49037735ce3983383a19ee6107710fe0741c1c419edf1656f9508680ddbefb60d037897e6c483390819f12107950fe2101c25419f1e1655181bc5474e3c736820378aa6b9c00ddd9f9aec10576136bc8f05e427eec1d678149bc8e6c5c06ef04d71501bba3f35d0278e830474b62ba0759d2c78e839b0f81bba535c4206f34b9c9a06732c33e6820f131fc6583844c33e142cab0037810e9c28e6cca06f024d72c01b801b51cbf9ae510572936b8cf05c627ee51d670149b8ce6c2e06ee04d70801b8009a891f9a4813c241820f1b14903ac3c63c241cd8140dc789ae04037006b7803dbc13f9a09c4104dce0040dd7e8eb425e66d838508d8d7e95b4254f5faeed090857edfadb0cf6d81c2fd1da8419cbf63da11cdd085ce84c5f421056d8b3508c128435542598a1187d09d75b7606dbacba1565afe9b17f59942acca15360029b010070080700321eb600e0116073bf6d6a01c090f3d98070cd0389cfb6b480e1a0070d10388c89fc643388219f211072081c1ac0e14a070d7038039e79b00e0da0713af6d6981c3380e19e0711d13f8e86710833e4820e420383781c3180e20e8d50713c8b99e4e45dd16070d60383a81c1d80e25627f2b0ce19867c7c41c66070840386401c4251aa122792933c9d0bbb100e206d8d011e19e280cf05dd6e06e600388a09fc503383c19f0b1070f01c32c0e10c0712f46a9789e4c4cf27a2eeca03893b6349878680a03401775e81bb080e283607418a76e5cd018339b820a081666e1cdb70a4c1020e064ad6e2f30202a011676eaf6d118673a84144c2cceb13f7586709841dd6598260a812203bad2e04c1c0f6f6d1e8673d8414802ccfa13f7d06710041dfa20e400a87e8fe900381fae604f038867b69a033a1820a6b1668c09fc60338d620f201073585449433cd61c0a403892a6a3000e1bd7340a0ce6f082830599ba27edd0ce06083b74b3018150074076ea5c030381dbeda290ce768828c0599e627ef30ce18083bbc41c60150ef1fd180703bdcc06e0710ff6d3706743c414de2cd1c13f8e0671bc41e4620e6f0a8910679bc3818a071224d44c01c3d7db46c2caf51aa7ca350d81b9f2278fe33c7f1070ec0e1fc9a850038735cd060339cc20a1d1667109fb883383a20edf1070e85437c7f43a1c0df7300781c44bdb4ee19d12105420b34a84fe5419c841078f083a102a22a19e840e06381c45535112070ecf6d140b2bb06a9e48d42806e7909e3c0cf1e041c2f0387826a0e00e1d1edae83a674b633a09e1d2b30e95b41101c4d2e695219d34105658b344c4fe2619ccb10785083b2c2a20419ecb0e04281c409350bc0700073072fb6858595ca354e346a0b03738c4f1c0678e020e0e01c3813502407048f6d241d30f1b18904f03c5981e2da00c0e001abe00fd704fb6826e68139c801038a14882fc52a846c3429475f889d0a3d684829428b05f86750a256844b8bf293a11cc50912d7e2cabf0375f8372fc296846034212ea104bafccaa84769421c5a1451afebfd7f59142ac8a15340029a1b85e73f0976e46caf00dc0d5ff3bf819d84bbac9726412f330975a01bbadead4e06ea80379cdcb4dc25e7012eb20377e8e2cb025e5a12eac0375681ba580dd2e06f1913c3f0670f81ba4220af70977d84bc6425c7c06eff0979084b9340dcfc06f3e0976e92e43425e1c12eb90376ebd59a40dcd406f3ab969a84bcd825d6606eef1c58d04bc6c25d5406eab0373f81ba000de3a278880ce1f837490415f012efc0978e84b8fc0de0012f240972701ba200de0e50c531fc8b90c41025e722e7160978384b94c0de7212f170972b01bc4025e2212eb80376f8e2c1425e0c12e720373981b9500dcaa06f2b13c488670b01ba3e20aee0977a04bcac25c5806ef10978f84b8d00dd2206f09286318fe4a48621012f3a1739404bc2425cc606f3a0979484b9900de070193c6478084bcf0af67812f030978a09e1f0338320dd0b1057384bb9025e2812e190377084bc2c25c2a06e7c037979432507f2624312e0979e8b9cc025e5e12e940379e84bcc425d2a06f2780ca0323c9825e8057b400979384bd06bfe83147410976e5cb37025c0c2ca060376e1cc370971b838adc12e0309e0181b9b928e0614a0305281acd9d5f02ea097118b288c0ddd6278ea12e1206708c1b9d6594eb1c5758973a8714480dc230a575bf13ac25c481b8230dc1252d0900ddedf02f60971e8b28f40ddf4278f612e238670f41b9fa20afa12e7b0e291c1b87a14afd1fc7e8973e8971f412e470dc1e86e3f5799fa12e471812381bc33e061812e681653401bc604f21825c7d0ce340374804163025d0c1c53e8371a02964a19d2012e8c12e46025cfa1b8680dc92897480bce4012e7d1813e81bc94e2a4a12ea60376f5cb37825c142ca0a0376e89e3784b80e19c0a06e6e965374715ba25cde1c503837028295bafc4dd0970386e0283700f4b40703776fc0bb425c522ca290377989e3b44b85a19c2906e77882bcc4b9da38a2d06e14852bbc7f1de25cf325c7984b8b4370521b8ef5e67784b8b46045a06f0ff818784b9b8594dc06f1c13c8789721c338dc0dd231058e09743c7150e0dc6e0a59106748c4ba384b91c0974386e1b83724425d232f39184ba1c6050e06f2238a9104ba780ddebf02f51c51b1953e4a19ea25c362337f10c3e44b9ea4b8f50971b06e3f8829f25e6f90971b0c08d80ddfc714fe0972601bb9ae59cc12e181650c01bb884f1cc25c0e0ce0c03737c415c425ce61c507037060295be3f8df12e7112e38825c1c1b8180dc6faf337c25c1c3020e037897c0c4825cee2ca770379509e4484b92019c7706e8f082ca84ba2438a9006e3b852c5433a3c25d2a25c9504ba40370ee1b91512e8f179c7825d20302900378a9c545425d1e06eecf81760e28a0ca9e450cec12e14119bc0861e425cec25c7604b8a0371e0414f22f37904b8a06045006ef038a7804b8c80ddd1f02e825c74c063a04b9d2dbce82f37404bba56c1d212e200379a5cb4d025d522caa90378989e4d04b8f619ca906e85082c4c4ba6838a7b06e54852c0833a1425d1325c8984b9ec371521b90212e85179c2825cf63027b037811c540825cce06e0071472fc0b947142c654e3286728970588cdc0430e312e7292e39425c2c1b8e020a71979b8c25c2c30216037701c538025c2806e0025c247c0920970790184812e1e36f120bcc9012e3c5b01e04b8080dc01ab600fb704fc0826e581212e00226
def spanN : Nat := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00007ffffffffffffffffffffffffff80000000000fffffffffffffffffffffffc0f8ffff8f3ffcdfffffffffffffffffffff800001fff0007fc03ffffffffffffffffc000000000000000000007fffffffffffff8007fffffff807ffff800000ffffffffffff00ff0ffffffc0f8ff07803f1c1ffffffffe00000001ffff80000000000000003fffffc003ffc00003ffc0ff0003fc1e0000007f861806dfdb000a879817ec0147d038002820ff0c30000fb63f007f3003dbf07fa5f75c0637f8a28bdb636c00541eebf80000094000014003f14517b6c000fc01fdd7ff6ff5c017dc001ec7e000070070060604000000000000000000000fc0000e00e003fc07f30d3d80d0b05f0530785f80001c01c0001801e61a7b7faf600ee1e0367cf3c036c3fe3f3f380fc7070c64000000000079e7806d87fc7e7e700000000001f9dd9bffffc30000900d80f0a0c3c060e0c6228322368d2f860001201b01e14180000000001d1ecdfd1a5f0c0001893600c12930014c0c153a159974929e180000006c0780066000181802747b37e0617c0030c812192352a7330504855300066000121800619024000000000000000000000cc0002428a28ff6ddb6150002afff585000000000000051451fedb800007e755ffe000731f9dd81fff8a28a00db0920a8fcea80e2828e63f3bb340001451401b6124151f9d501c5051cc0000007fffe8a280000248000002a000a00003001000000043080a25824c0006640a30b00321581c001e708610140000000000c814000000400000000c20a28a0000000000000a800000000000000000012480a12c1212a17390a1844a198a309325fbfa490140002420000021400880001401000000030c00348149854ace03c180000028319028cd0618006902000000000000000000000320001a0a02184348648c000c884ad2c00d295d800084140430800000000019108000001800000001081450006c0c09308541547848050a15100e148228a000d80001e00182a8f0d80f001e31e01998501248348848e855c448a12e8bc494597159d8a0249000109000000890024000090080000000c30ffdb06dfa800003fe17e8003fc3c0000001861fe000dbe01f9c07e02f81cc7e07197fffc30c300920000000000000000000000000000001f8000e00e018182198286c7a9d853bd784dd03f0001c01c0303040000000000000000000000618602480000000000000000000000000000003cf3c36c7fcfcfdfcc34000002c28000c2000079e786d8ff9f9fb80001edfeb8003bd600dd00a28a0000000000008a00000000000000000000a28a1b60927e2ae08a5fb01a00abe140af1001451436c124fc55c114b00fc1c1561c3158c8028a280002480000022801200002804000000000fc00380380c0c203c181c3193c33b37cdfe001f80070070181840000000000000000000000028a00da40e84308aa1e838588a0c880000380051401b000000799543c0003df47b37e00000000c324601b520c2003186d2620331ac832de0001860120360a1e61985090aa698a2359893400030c02406c143cc00001b15ec00067f003780006180000d80079801803603d8180c7e196f00003f00700703fce03f1c1c3e63f3bbc8000000007e00e00e060620000000000000000000000000fc01c01c0c0000fc7070c00fceec0ffff8000006d836c007e000070b00701f81c01f8e0000000db0000a8fce000e0028e600c04cbfffe000001b6000150000001c00500001808000000000002400000028000020000200000000a04000000037b6cdf80780003db783c75fbf7e18670000006f6000fa5ff0007803a7f00f06fd7efe000000c4800000940000a0000a00000002410000000091800148000000600480000c080000000000006d8db1f80000017edf80252fb8000000000000db0003f1570002c03f2f005875c56760000001b6000002a000058000500000000a08000000002400014000000100140000204000000000000006cdfad7f9fe3c362bdf47807f4607000000000c09008500000000000a10000e100200000000120742000000041c2000000000001c000000001b6153f380fc7000000fce000ff8000000000036c2a00000000b0a00000000000000000000002400050000000000001400001400000000000036c7e54fe61a7b7fae000000000000000000006d800a800000000001280000280000000000001205000000004850000000000000000000000000c0008000000000000a00a008080000000000007e00e000000000000b00a00c0800000000000003f380000000398000032000000000000000000018800000000c800001a000000000000000000000f30d3dbfd7b0a77af09ba00000000000000001e61a00000161400061000000000000000000030020c0c2100000000000000000000000000001fe3c7e7bdfe7bfffe6ff000000000000000003c060e0c620000000000000000000000000000198500000098a00018800000000000000000000fc7070c64fceecdffff8000000000000000001f8e0e18c80000000000000000000000000000030400000030800032000000000000000000000007b01a0000e14003100000000000000000000000900a00002140011000000000000000000000001f8380003860019000000000000000000000001fffffffffffffe000000000000000000000003ffffffffffff00000000000000000000000007ffffffffff800000000000000000000000000fffffffffe2fbe000000000000000000000001ffffffffe01e78000000000000000000000003ffffffe0000000000000000000000000000007fffffc3ffe7e0000000000000000000000000fffffc77fe2eba000000000000000000000001ffff000fe00000000000000000000000000003ffc1f01f383a00000000000000000000000007c21fa0b8f0644000000000000000000000000f840778f0fddc5000000000000000000000001c537684ee008200000000000000000000000038a6e0e3dffc71c00000000000000000000000700421e79714d3000000000000000000000000e00840472ff8e3000000000000000000000001c01080800000000000000000000000000000037839ede7490000000000000000000000000006f073dbc0007ff800000000000000000000000c63a91290000c30000000000000000000000018c750000000186000000000000000000000002c34840351052140000000000000000000000058680006a00802800000000000000000000000947ed905f4800000000000000000000000000128fd00fbe07ffe000000000000000000000002503889f0a4ff00000000000000000000000004a07113e14981f80000000000000000000000094002004080000000000000000000000000000fffffffffffffe000000000000000000000001ffffffffffff00000000000000000000000003fffffffffff000000000000000000000000007fffffffff8df6000000000000000000000000ffffffffff0000000000000000000000000001ffffffffe1f8f0000000000000000000000003ffffffffc00f00000000000000000000000007ffffffc000000000000000000000000000000ffffffc7ffe3f0000000000000000000000001fffffe0ff9fc00000000000000000000000003fffff3dfffc9d0000000000000000000000007ffffe1bff8d90000000000000000000000000ffff8007f00000000000000000000000000001ffe0f80f9e0640000000000000000000000003ffc1f01f33c800000000000000000000000007e0739e4000000000000000000000000000000f30d7be9d50000000000000000000000000001e61af7d000edfc000000000000000000000003cc17e05c782c800000000000000000000000079803ce78773bb000000000000000000000000e45db827700100000000000000000000000001c8bb039efde8e00000000000000000000000038021080000000000000000000000000000000700420e7970932000000000000000000000000e00840072ef632000000000000000000000001b500e00d1806400000000000000000000000034b12b0dc38e4680000000000000000000000069605403860c80000000000000000000000000c36980000000000000000000000000000000018010c71c54899400000000000000000000000300218e20033728000000000000000000000006003f03819e01a000000000000000000000000c000630800cd8a0000000000000000000000016a80000a80000000000000000000000000000289f6e417e0000000000000000000000000000513ec076f93b3e000000000000000000000000a20d42ec227680000000000000000000000001441a85d84400fc00000000000000000000000288010010020000000000000000000000000004a000002000000000000000000000000000000900a61242893760000000000000000000000012000c6081107fc00000000000000000000000240018c0fddf00000000000000000000000000480031800001ff00000000000000000000000084252828aa521c000000000000000000000001084000110000100000000000000000000000020304a5ac88d0c000000000000000000000000406080000000180000000000000000000000006c3c8000000000000000000000000000000000a2000004000000000000000000000000000001211489a48924f8000000000000000000000002420100080200000000000000000000000000043fcbc03ce1d0000000000000000000000000087c171e718fafc0000000000000000000000010c08000000000000000000000000000000000210a94850d42b80000000000000000000000004210000a0004000000000000000000000000007e1cece409238c000000000000000000000000fc39d9c00000000000000000000000000000018440000000000000000000000000000000000301429a990464c00000000000000000000000060280000000408000000000000000000000000ab4000150000000000000000000000000000012062288b90921000000000000000000000000240c03017318cc000000000000000000000000424a13322598ac00000000000000000000000084802004080000000000000000000000000000e021081933b5d0000000000000000000000001c0421000000000000000000000000000000002b6038059864000000000000000000000000005019b2cac34140000000000000000000000000a0301855f87c7000000000000000000000000130200000000000000000000000000000000001ecefefc8020800000000000000000000000003d9dfdc07f861800000000000000000000000067e9f00f63d000000000000000000000000000cf5bdff20028000000000000000000000000019eb7bf01de87400000000000000000000000033c0f3a739cdf800000000000000000000000064100000000000000000000000000000000000a40000100000000000000000000000000000011400001000000000000000000000000000000149c5cc2f11c700000000000000000000000002938b9851d34d0000000000000000000000000520100080040000000000000000000000000008ab0bb0bc20d000000000000000000000000011561761439148000000000000000000000000228020020800000000000000000000000000003f39cf8000000000000000000000000000000070210432acddc0000000000000000000000000e042080000000000000000000000000000000141b7a15dd0000000000000000000000000000283003ab01ffe00000000000000000000000004838c4a6c8804000000000000000000000000090600d4cf360000000000000000000000000007084f9d27fc000000000000000000000000000e10903a49ffe00000000000000000000000001c21200000000000000000000000000000000024a3481785c58000000000000000000000000048061bd8763400000000000000000000000000900c304f1396000000000000000000000000012018601e070c00000000000000000000000001c213a759dc00000000000000000000000000038420800000000000000000000000000000000708401d4767e000000000000000000000000007e1f006781a000000000000000000000000000c231e348d528000000000000000000000000018463c019e0700000000000000000000000000300c38031c0e000000000000000000000000003961c090bae8000000000000000000000000007013c10981f800000000000000000000000000e0200210000000000000000000000000000001800c0404064000000000000000000000000001ede607737fc000000000000000000000000003c0ee0c3737800000000000000000000000000781c0186068000000000000000000000000000d38e02a7274000000000000000000000000001a05d04412fc000000000000000000000000003408008020000000000000000000000000000060622640000000000000000000000000000000a002020100000000000000000000000000000100100000080000000000000000000000000001fbcc0ff7e58000000000000000000000000003c1bc1986df00000000000000000000000000078070330034000000000000000000000000000ede007f1700000000000000000000000000001c1cc08e8a6800000000000000000000000000380101000080000000000000000000000000005b9c01ee170000000000000000000000000000b03b021d8ac00000000000000000000000000160040402000000000000000000000000000001f9dd9a000000000000000000000000000000030300218280000000000000000000000000000502002008000000000000000000000000000002cbce8079e00000000000000000000000000005900048000000000000000000000000000000090a0001450000000000000000000000000000100800040000000000000000000000000000001befeff372800000000000000000000000000037bdf99fe700000000000000000000000000006f5e5fe0000000000000000000000000000000de801740000000000000000000000000000001b2c0034140000000000000000000000000000342000041000000000000000000000000000004d0016800000000000000000000000000000008c00080004000000000000000000000000000110400008080000000000000000000000000001cf7977a00000000000000000000000000000039e9d07478000000000000000000000000000072001000000000000000000000000000000000e08000040000000000000000000000000000008400220000000000000000000000000000000104000202000000000000000000000000000000e2000041000000000000000000000000000000c200036280000000000000000000000000000100000044000000000000000000000000000001c8000044000000000000000000000000000001e000c000000000000000000000000000000003a0080400000000000000000000000000000001c000e07000000000000000000000000000000100100800000000000000000000000000000001cbfe38c0000000000000000000000000000003900410000000000000000000000000000000062db00000000000000000000000000000000007bfefee0000000000000000000000000000000f61d8d00000000000000000000000000000001cbbdae80000000000000000000000000000003900140000000000000000000000000000000062a0000000000000000000000000000000000081100000000000000000000000000000000000fddfff80000000000000000000000000000001fbbe0000000000000000000000000000000003a49ffe000000000000000000000000000000074900000000000000000000000000000000000755dbf80000000000000000000000000000000ea800000000000000000000000000000000001a00e3800000000000000000000000000000001a002800000000000000000000000000000000100404000000000000000000000000000000000e2082000000000000000000000000000000000f0386000000000000000000000000000000001c2050000000000000000000000000000000000ffff8000000000000000000000000000000001d041000000000000000000000000000000000108040000000000000000000000000000000001c824000000000000000000000000000000000224000000000000000000000000000000000003b4000000000000000000000000000000000001f80000000000000000000000000000000000007fc000000000000000000000000000000000001f80000000000000000000000000000000000000
def expandN : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x =>
    let h := (wordN >>> (21*(x % 2048))) % 2097152
    ((spanN >>> (151*(h >>> 12))) % 2854495385411919762116571938898990272765493248) + (expandN n (x >>> 11) <<< (h % 4096))

def cards6 : Cards := ncard 840 0x443972223b910ecc88ae6444af222c7910e6a888f5443d2a233951133a88d1d443ba222bd110f5888cec445ce223571112e688b33444d5a234ad1174688d63642973222b990accc8aa6644ab322c5990a6ac88b5642d2b232959132ac8d15642ba322ad190b58c8cac645ca323551912e4c8b32644d53234a991744c8d6284277421aba10abd08a9e843ab422b5a109eb086b5842cec2327610f2b08cd5842b9c22ace10b5708cab845c9c2354e10ee508af2843d54233aa1173508d5aa4273521a9a90a3d4889ea438b52235a909e9486b4a42ce52327290f2948cd4a4299d222ce90b4748ca3a44c9d2344e90e65488f2a43d152338a9133548d1ac4272e21a9710a3b8889dc438ae22357109d9886acc42ae622a7310ea988ad4c4295e222af10ac788aa3c44a9e22c4f10e55888eac43b1622b8b112b588b1a681973421b9a06ccd0a66684a7342c39a066ad0875681d2b43195a131ad0d0d681ba3429d1a0758d0c6c685c6343531a12e2d0b31684d4b434a5a1742d0d61881774419ba206bd10a5e883a7442b3a205eb10675881cec4317620f1b10ccd881b9c429ce2075710c6b885c5c4352e20ee310af1883d4c433a62173310d59a817354199aa063d5085ea838754233aa05e950674a81ce543172a0f1950ccca8199d421cea074750c63a84c5d4342ea0e63508f1a83d0d43386a133350d19c8172e419972063b9085dc8386e42337205d99066cc81ae64297320e9990accc8195e421af206c790a63c84a5e42c2f20e53908e9c83b0e42b87212b390b198c1574611ba306ad18a568c2a7462a3a3056b184758c1cac6315630b1b18c8d8c1b94629ca3075518c6a8c5c546352a30ae318ab18c2d4c632a63172318d51ac15356119ab062d58856ac28756223ab056958474ac1ca563152b0b1958c8cac1995621cab074558c62ac4c556342ab0a63588b1ac2d0d63286b132358d11cc152e611973062b98855cc286e62237305599846ccc1aa66295330a9998a8ccc1956621ab306c598a62cc4a5662c2b30a53988a9cc2b0e62a87312a398b11b014f58117ac05ad60656b0267581a3ac056760473b01c9d8314ec0b1760c8bb01795819cac073560c5ab03c558332ac09e3606b1b02ccd83266c0f2360cd1d014ee81177405aba0655d0266e81a3740557a046bd01a9e8294f40a97a0a8bd01756819ab406b5a0a5ad03a5682b2b409d3a06a9d02ace82a6740ea3a0ad1d414e6a1173505a9a8654d42666a1a3350547a8463d4189ea214f50a17a888bd41716a198b50635a885ad43856a232b509c3a86a1d428cea226750e23a88d1688973460b9a22ccd1a2668ca3346c19a226ad1835688d2b47095a330ad1d05688ba3468d1a2358d1c2c68dc2347511a32e0d1b3068cd43474a1a3740d1d60888774458ba222bd11a1e88ba3446b1a221eb11635888cec4707622f0b11cc5888b9c468ce2235711c2b88dc1c4750e22ee111af088bd44473a22373111d58a887354589aa223d5181ea8b8354631aa21e951634a88ce547072a2f0951cc4a8899d460cea234751c23a8cc1d4740ea2e61518f0a8bd0547382a333151d18c8872e458972223b9181dc8b82e46317221d99162cc88ae64687322e8991ac4c8895e460af222c791a23c8ca1e46c0f22e51918e8c8bb0646b83232b191b188c8574650ba322ad19a168caa3466a1a3216b194358c8cac6705632b0b19c858c8b94668ca3235519c2a8cdc146750a32ae119ab08cad44672a23372119d50ac85356509ab222d59816aca8356621ab216959434ac8ca567052b2b0959c84ac8995660cab234559c22accc156740ab2a61598b0acad0567282b332159d10cc852e650973222b99815cca82e66217321599942ccc8aa66685332a8999a84cc8956660ab322c599a22ccca1666c0b32a51998a8ccab0666a83332a199b10b084f58507ac21ad61616b0a63585a1ac216761433b08c9d8704ec2b0761c83b08795858cac233561c1ab0bc158730ac29e1616b0b0acc587262c2f2161cd0d084ee85077421aba1615d0a62e85a1742157a142bd08a9e8684f42a87a1a83d08756858ab422b5a1a1ad0ba1686b0b429d1a16a8d0aac686a6342ea1a1ad0d484e6a5073521a9a9614d4a626a5a1352147a9423d4889ea604f52a07a9883d48716a588b52235a981ad4b816a630b529c1a96a0d4a8c6a626352e21a98d08d0374688ba3429d1aa0e8d1a346a91a340eb1a2358d0c6c6b0363470b1ac458d0b8c6a8c6343531ac298d5c0c6b506346e11aa708d1d446b1a2357111ad48ad03356889ab421d5a80ead18356a11ab40e95a234ad0c656b032b47095ac44ad098d6a0c6b43435ac21ad4c0d6b406b46615a870ad1d056b182b53115ad08cd032e688973421b9a80dcd182e6a117340d99a22ccd0a666a833346899aa44cd094e6a0a7342c39aa21cd4a0e6ac07346519a868cd1b066a983352919ab08b102f58887ac419d6260eb116358991ac40e762233b10c5d8b02ec470762c43b1078d898c6c433362c19b13c0d8b306c45e162670b11cc58b162c4f1162cc8d102ee888774419ba260dd1162e89917440d7a222bd10a5e8a82f44687a2a43d1074e898a7442b3a2a19d13a0e8ab07445d1a2668d11ac68a96344e91a2ac8d502e6a887354199aa60cd51626a9913540c7aa223d5085eaa02f54607aa843d5070ea988754233aa819d5380eaa307545c1aa660d518c6aa16354e11aa8c8b182b58c85ac611d6340eb194358d11ac60e563232b18c558f02ac670563c42b1858d8d0c6c632363c11b1ac0d8f206c656163470b19c858f142c6b1163c88d182ae8c8574611ba340dd1942e8d117460d5a322ad18a568e82b46685a3a42d1854e8d0a7462a3a3a11d1aa0e8ea0746551a3468d19a868e94346a91a3a88d582a6ac85356119ab40cd59426ad113560c5ab222d58856ae02b56605ab842d5850ead08756223ab811d5a80eae20756541ab460d59886ae14356a11ab888d6029eb084f58117ac40bd6141eb110f580b5ac21ad60656b182b58585ac642d604ceb1067581a3ac611d6260eb1a0758531ac458d61686b194358991ac688 35 0xd2330c6300ba2d0ae2a0a2270962408a2107e1e0721b0661805a1504e120420f0360c02a0901e0601203006000
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
def net6 : Net := ⟨5285,
nn1 0 1 2 3 428 (nn1 0 1 2 4 427 (nn1 0 1 2 5 419 (nn1 0 1 2 6 355 (nn1 0 1 3 4 426 (nn1 0 1 3 5 418 (nn1 0 1 3 6 354 (nn1 0 1 4 5 410 (nn1 0 1 4 6 346 (nn1 0 1 5 6 282 (nn1 0 2 3 4 425 (nn1 0 2 3 5 417 (nn1 0 2 3 6 353 (nn1 0 2 4 5 409 (nn1 0 2 4 6 345 (nn1 0 2 5 6 281 (nn1 0 3 4 5 401 (nn1 0 3 4 6 337 (nn1 0 3 5 6 273 (nn1 0 4 5 6 209 (nn1 1 2 3 4 424 (nn1 1 2 3 5 416 (nn1 1 2 3 6 352 (nn1 1 2 4 5 408 (nn1 1 2 4 6 344 (nn1 1 2 5 6 280 (nn1 1 3 4 5 400 (nn1 1 3 4 6 336 (nn1 1 3 5 6 272 (nn1 1 4 5 6 208 (nn1 2 3 4 5 392 (nn1 2 3 4 6 328 (nn1 2 3 5 6 264 (nn1 2 4 5 6 200 (nn1 3 4 5 6 136 (0))))))))))))))))))))))))))))))))))),
expandN 1566 0x9d13a2744e89a13a2744d09d13426a4e89d1342744d09a93a2684d77c93626a4d0e89352684d89a135df0a7de4135d31bdf4d699d33bd89612c2584a09612c2504b0941222584b09412c250488961282447288f11e2504788f12823c4a09412323c4a08f12825048c94128245bd48f12423c48c8f1222484789191e24448c8f122245bd08f11e5244788f1ca23c47b79ee2de44788f11ed45a67789182304608a1182304508c11421e4608c1142304508791822843c85109212450849092284248a1142204248a1092284508811422843cdf905220424829102124408490f20a4408491021243c8810921e43f7810520a42c829052144248490b20a4148510921242884909dde4188290520a41482eee20a4148290520bbb484909213bb08290520a4148290520a41482e98dd6404809011fa404808fd2023f47c1012023f4808fd1f04047e8f81e63c8790fd1e43c87e8f21fa3f47c8f21fa3c87e8fd1f23f47e8f8dd43b47c8f21da3e4790f91e43e0768f91e43e4790f81f23c87c0f81de3d0768ed1e83b4768f31e43c87a0ed1da3cc790f21e63c8796e91de3a4748e91dc3b4768ed1da3b4770ed1da3b4768eddd03c8790f21d43a4748e91d23a4748e91d23a7738ed1da3b4768ed1da3b4768eddcc3a4748e91d23a4748e91d23a4748e91d23a4748e91d23a4748e91cc398730e61c4398730e21cc3886e0e61cc388730e21b8398710dc3563606c0e21b0360710d81c43886e8d81c4360710e21ba388710dcdca3606f0d81ba3606e0de1b03746c0dc1ba3606e0dcdc83606c26b1b0360d58d81b1b8f716e11b03606c6a2d33b80690d21a4338690d219c348670c91a4348670d219c324690ce192310618c319c30c618ce186338670ca186338618ce19c328670ce1926805f8ca1862fc650c319430c648bf19430c650c3192328618c9193b7c5f8bf18a2fc5f8c418630c628bf17e310618c318830c61ede1802fc5f8bf17e2ff6e8bf17e2fc5f8bfdb830c618c3db62fc5f8bf17e2fc5f8bf17e2ff4c6da1762ec5d8b71762ec5b8bb16e2c85d8bb16e2ec5b8b21762dc590ad1582b05b8ac1582dc560b716e2cc560b71582dc5b8b316e2dc596d914e2cc560a71662b0598ac16429c598ac1662b0590b31582c8590a915c29c538ae14e29c568ac1582b8538a715a2b0560ad1582b36c0a914628c518a814e29c538a714e2a0538a714e29c53ed71582b0560a414628c518a314628c518a3147b58538a714e29c538a714e29c53ed514628c518a314628c518a314628c518a314628c518a314628c51e98da82604c0a013028369898141b4f6909413a2604a09d1302744c6d113a2604e898da02636789a1282504d0941282644c0981342504a0991302604c898130244480901202544a0941282504a0951282504a094129b384c0981302444809012024048090120240486cd1282504a0941282504a094129b3048090120240480901202404809012024048090120240480901202344688d11a2244688d1122344488411a2344488d112210468891081fc3f07e1121f83f0890fc224448850fc2243f089112214448891085fc3d0850fc1e84287e10a1f84207a10a1f84287e1082143f084109b2c3d07a1001e83d07f0fc1f84007a0f41fc3f07e0fe1f83f6ca0f61e83d07a0f41eb6487a0f41e83d07ad901f83f07ed8e1e83d07a0f41e83d07a0f41eb4c6c60ec1d83b0720ec1d8390760e41b43b0760e41d83906d0ec1c8368680ce19c390670ce1c8338720e41b8338720ce1c83906e0e41c836ec50c41b8338620dc19c370670da188370670dc19c3686e0ce1b4368640d2188310690c4188340670ce1a4310620d019c338680ce19f620640bc1782f0630c4188310620c418c310620c4188316c30ce19c3385f0bc1782f05e0bc1782f05e0bdb08310620c4188310620c4188316c10bc1782f05e0bc1782f05e0bc1782f05e0bc1782f05e0bc1782f698d8014c2985b0a616f5f8530b7aff5f04f0b014c278580a616029ebd0b014c2c053d7814f5d85509e13c2a84f09e150298530aa13c278540a614c2a0530a61302584b0961402784f09e13c2785009e13c2784f09fae8298530a61302584b09612c2584b09612c25eb909e13c2784f09e13c2784f09fae02584b09612c2584b09612c2584b09612c2584b09612c2584b097a8b4ceb70861235b6b508c10c2184608610f5a043087acc208410821102184308610c2184408610c21843087ac4208410821042084108210420eb208610c2184308610c21843087ac420841082104208410821042084108210420841082104208410820f81f03e07c0e81f03e0740f81d03507c0f81d03e0740d41f03a06a0c01782f0740bc1783a05e0e81d03605e0e81783a0740d81d03a06bac01503605e0a81b02f06c0bc1a82a06c0bc1b02f06a0d81783506a0b01882a0540c41502a0600bc178310540a81802f05e0c01782fd5e0b01302604c0ac1502a0540a81502b0540a81502a055ab81782f05e09c1302604c0981302604c098136ad0540a81502a0540a81502a055ab01302604c0981302604c0981302604c0981302604c0981302604da635581a0340880d022d54068116aad520580f81a02c07c0d01f035aa00f81a03e06b5381ad4c0700b0160380580b01b0340680e01602c06c0d01a0360680d0130240480901702c0580b01602c05c0b01602c0580b6a50340680d0130240480901202404809012025a900b01602c0580b01602c0580b6a302404809012024048090120240480901202404809012024048096a2d33a840480ed41a7c0600901203004809d3c02404e9d00e01c0380a012024048090120280480901202404e9b00e01c0380700e01c0380700fa70048090120240480901202404e9b00e01c0380700e01c0380700e01c0380700e01c0380700e01c03e9ad33a674be98d2e00400801d31a5c008010020040080100200400e98d2e0040080100200400801002004008010020040080100200400801,
expandN 547 0xf81f03e07c0e81f03e0740f81d03507c0f81d03e0740d41f03a06bc24aa9552ae0f8aa9552ae0f8aa95707c55c1f7082aa55c1f1552ae0f8ab83ee1055c1f15707dc1c1f7062a4558aa9552a4558aa9552ac554aa9572ae0f8a91562aa554ab1552aa55cab83e2ac554aa9572ae0f8ab95707c0b0a99522a4548a99522a4548ab1562ac554aa9552a6548a91522ac558ab1552aa554ab1562ac554aa9552ae55cab83e058098130262a654ca99532a4548a91522a4548a99532a654ca91522a4548a91522ac558ab1562ac558aa9552aa5541382604c0981302604c098130262a654ca99532a654ca99532a654ca91522a4548a91522a4548a9152d580981302604c0981302604c0981302604c0981302604c09813026d31aac0d01a044068116aa03408b557052925300d01a2925300d01a2980680d7042980680d14c03406b8181a035c08a5149292524a5149292524a614c2980680d01a294524a4949298530a601a034068a614c2980680d01ae02518a314628c528a514a294524a4949292524a494a294528a5149292524a4949292530a614c298530a601a0340680d14728e51ca394728c518a314628c518a314628c518a514a294528a514a294528a514a292524a4949292524a4949292524a394728e51ca394728e51ca394728e51ca394728e518a314628c518a314628c518a314628c518a314628c518a314628da8b4cea101203b507002840240480928402404809dfe02404809dfc4fc9f93f27e508a11422840240480901202404942284508a100901202404809013bf4a01402805009f93f27e4fc9f93f27e4fc9f93f284508a1142284508a1142284508048090120240480901202404809280500a0140280500a0140280500a0140280500a013f27e4fc9f93f27e4fc9f93f27e4fc9f93f27e4fc9f93f27e4fc9fe9ad33a674befcdf6004008010020437d93c2784f09e0010020040080100200400801003be89e13c2784f09e13c2784f09e13c2784f09e13c0020040080100200400801002004008010020040080100200400801,
expandN 655 0x604c098130251cc098130251cc098128e604a3947302604c0947302604a398128e51cc098128e604a394730251ca39472fa5f4be9823025f4be9823025f4c1181304604a397d2fa608c097d304604c118128e5f4c1181304604a398230251ca387a0f45f8be97d0f45f8be97d2fc5f4be9823046043d17e2fa5f4bf17d2fa608c11812fc5f4be982304604c118230251cbf87a0f42003d07a2fc5f8bf17d2fa5f44007a0f45f8bf17e2fa5f4be97e2fc5f8be97d2fa608c11823021ec3d07a0f41e83d6c90f41e83d07a0f45f8bf17e2fc5f8bf17d2fa5f4beec70f41e83d07a0f41e83d07a0f5a63630760ec1d8390760ec1c83b0720da1d83b0720ec1c8368760e41b78b1722e45d03b1722e45d03b1722e81d8ba076e2a5c8ba0762e45d03b1740edc54ba0762e81db8a076e265bcb99722e45bcb99722e45ccb91722e85d03b16f2e65c8b91732e45c8ba1740ec5ccb91722e85d03b1742e81d8321702de5bcb79702de5bcb79732e65ccb91722e45c0b796f2de5ccb99732e45c8b91732e65ccb91722e45d0ba1740ec1902f05e0bc5c0b81702e05bcb796f2de5bcb79702e05c0b816f2de5bcb796f2de5ccb99732e65ccb99722e45c8b905f0bc1782f05e0bc1782f05e0bc5c0b81702e05c0b81702e05c0b816f2de5bcb796f2de5bcb796f2dfb042f05e0bc1782f05e0bc1782f05e0bc1782f05e0bc1782f05e0bda63600530a616c2985bd7e14c2debfe24598b48530a6598b48530a65a429853e225a4298532d214c29f100a614f879672cc598b31672cc598b31692d25a4298530a659cb31662cc5a4b49690a614c299692d25a4298530a7c38b19632c658cb39672ce59cb31662cc598b31662ce59cb39672cc598b31662cc598b49692d25a4b49690a614c298532c8590b21642c858cb19632c658cb19632c658cb19672ce59cb39672ce59cb39672ce598b31662cc598b31662cc598b31642c8590b21642c8590b21642c8590b21642c8590b19632c658cb19632c658cb19632c658cb19632c658cb19632c658f51699d6e10c246b6e1a57c2184308657c21843087c3021843087c2cae15c2b8570af95f2be57c2184308610c218432be57caf95f08610c2184308610f8515d2ba574ae95c2b8570ae15c2b8570ae15c2b857caf95f2be57caf95f2be57caf84308610c2184308610c21843086574ae95d2ba574ae95d2ba574ae95d2ba574ae95d2b8570ae15c2b8570ae15c2b8570ae15c2b8570ae15c2b8570ae15c,
expandN 656 0x3526a4d49a93586a4d49a93586a4d49ac3526b0d61a93526a4d61a93526b0d49ac3586a4d49ac3526b0d61a93586b0d60d81b0360d51a91b0360d51a91b06a8d49aa3526b06c0d83546a46c1aa3526a8d49ac1b06a8d49aa3526b0d51a93586b0d58d81bc3606e8d83546a8d48de1b03746c1aa3546a46e8d83546a8d49aa3546a4d61a71b0361358d81b06ac6c0d83546a8d51a9dc5b846c0d81b1a8b4cf20344688d1164344688d1164344688b21a22c8590d11a2344590d11a22c8688b2164344688b21a22c8590d11642c8590cf19e33c68cd119e33c68cd119e346688d19a22c8678cf1a3344678d19a2346688b219e346688d19a22c868cd11642c82fc5f99f33c6785f99f33c678cf99e33c68cd19a217e67ccf19e33e678cf1a3346688cf99e33c68cd19a234668cd11643402fc5f8c517e2fccf99f33e678cf19e18a2fc5f99f33e67ccf19e33c67ccf99f33c678cf1a334668cd10c017e2fc5f8bf17fb745f8bf17e2fc5f99f33e67ccf99f33e678cf19e33db6c5f8bf17e2fc5f8bf17e2fc5fe98db42ec5d8bb16e2ec5d8b71762dc590bb1762dc5d8b71642ec5b8b2e3e64cc999517664cc999517664cca8bb32a2ef8f19332a2ecc99951766545df1e32a2ecca8bbe3a2ef8e19032864cc999032864cc999432664cca995176640ca193326650c999332a6545d99432664cca995176654ca8bb152644c8190320644c8190320650ca19432664cc9991320640c8194328650c9993326650ca19432664cc999532a6545d8a914628c51991322644c8990320640c8190320644c8991322640c8190320640c8194328650ca19432864cc9993326290518a314628c518a314628c51991322644c8991322644c8991322640c8190320640c8190320640c86d514628c518a314628c518a314628c518a314628c518a314628c51e98da82604c0a013028369898141b4f8d9873142604c1873142604c18a1302638d18a130260c5098131c644c098e30620c398730e620c398730e628c518a1302604c18830e61cc398a3146284c098130628c518a1302604c717308610c2184310620c418830e61cc398730e61cc4188310620c398730e61cc3987314628c518a3146284c098130260c298530a614c2984308610c2184308610c2184308620c4188310620c4188310620c418730e61cc398730e61cc398730e614c298530a614c298530a614c298530a614c2985308610c2184308610c2184308610c2184308610c2184308610c2184,
expandN 547 0x4e89d13a2747409d13a2747409d13a3a04e8e81d02744e89d1d02744e8e813a3a07409d13a3a04e8e81d0274740e81d03a24d89a9343a04d89a9343a04d49a1d0268740e81cf53ef209a9d0df9bdf4d699d33c98e41c839072ce41c839072ce41c8396720e59cb390720e41cb390720e59c839672ce41c8396720e59cb39072ce59cb23c4788f1c93904788f1c9390478e49c8392720e591e23c724e411e392720e49c8396478e49c8392720e59c939072ce59ca23c4908f12323c724e49c82484789191e392724e412323c724e49c8392724e41cb38c4788f29223c478e511e23c724e49c9391b8b7911e23c47b51699e4a704e09c130a704e09c130a704e0985382614c29c1382704c29c1382614e098530a704e0985382614c29c130a614c29bd37a6f4e11c137a6f4e11c137a708e09c2382614de9bd384704de9c2382708e098537a708e09c2382614e11c130a6148290537c6f4de90537c6f4de9be37a6f4e11c2382414df1bd37a6f8de9bd384708e09be37a6f4e11c2382708e11c130a6fc82905216414829be37c6f8de9bd37a42c8290537c6f8df1bd37a6f4df1be37c6f4de9bd384708e11c120c4148290520a4177710520a4148290537c6f8df1be37c6f8de9bd37a6f77610520a4148290520a41482905d31bac809012023f4809011fa4047e8f82024047e9011fa3e0808fd1f1c90d91b2368404d91b2368404d91b42026d080f233646d0809b2368404da101e466d0809b4203c8880f2135e6ccd91b235e6ccd91b23666c8d91b4368404d79b33646c8d99b23646d0da1013666c8d91b4368404da1b42023bcd81af35e6bcd81af35e6bcd99b33666c8d91b23606bcd79af3666ccd99b23646c8d99b33666c8d91b23686d0da1011de3a4748e93606c0d81b035e6bcd79af35e6bcd81b03606c0d79af35e6bcd79af3666ccd99b33666ccd91b23646c8750e91d23a4748e91d23a4748e93606c0d81b03606c0d81b03606c0d79af35e6bcd79af35e6bcd79afdcc3a4748e91d23a4748e91d23a4748e91d23a4748e91d23a4748e9,
35,
0x6b357a3b1eab4562cd56a35a9d0d8733598ce46a31168ea34160cc5623190a8441a188a44219088,
0x2285e60e00000081d5cd00000001b54b0000000004880000000000040000000000000000000000000000000000000000000000000000007dc58c00000001a50a0000000004470000000000030000000000000000000000000000000000000000000000000000000000000000000194c90000000004060000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000003c5000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
expandN 71 0x1ca393f28e4fca393f28e4fca393f28e4fca393f28e4fca393f28e4fca393f28e4fca393f28e4fca393f28e4fca393f28e4fca393f28e4fca393f28e4fca393f28e4fca393f28e4fca393f28e4fca393f28e4fca393f28e4fca393f28e4fca393e99,
expandN 323 0x1ca393f28e62c63959dc624794ec1dc3b6794ec1dc3b6760ee1db3b7c9f941db3b7ccd8c43c3b9cb8f29d83b876cf29d83b876cec1dbe6076cedf2e3b676cec1db3b1cb8f29d83b676ced9e53b076ced9db3b9ca8ed9d83b6770ed9db3b676cec1db3b876ced9db3b676f93f283b676ced9db3b6770edf33628770ed9db3b6763971e53b0770ed9e53b076cec1db3b7cc8ed9db62476cec1db3b8763971e53b076ced9db3ca7721e72d3b6760ed9dc3b676ced9db3b076cedf2f3b676ced9db3b6794ed9db3b8760ed9dc3b1cb8f29db3b676ced9db3b6760ee72be5a76cec1db3b676ced9db3b676cee7293b676cee1db3b676ced9db3b676ced9dbe4fca0ed9db3b676ced9db3b676ced9dc3b676ced9db3b876f989dc3b676ced9db3b676ced9d83b676ced9d8e5c794ec1db3b076ced9db3b676ced9e53b676f981db3b076ced9db3b676cee1d83b6770ec72e3ca7721e1db3b676cedf2be5a76cec1db3b7caced9db3b7cbced9db3b8760ed9db3b876cee1d83b6770ec72e3b0773959db3b1caf969db3b8c53961db3b676f93f283b676ced9dc3b6770ec1db3b6770ed9dc3b076cee1d8624770ed9d8e5676cec72be547618c729e4fca393e99,
lutN⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem good6 : cards6.valid 6 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem rises6 : cards6.sorted = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem lookup6 : (List.range cards6.n).map cards6.desc = cards6.bands.flatten.map Prod.fst := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem enum6 : (List.range net6.n).map net6.get = cards6.expand := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okCells6 : net6.checkCells = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okMasks6 : net6.checkMasks = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okColors6 : net6.checkColors = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okLike6 : net6.checkLike = true := by decide +kernel
def seqfives6 : Nat := 0x48823ef04280f402643b1f4820c03201121d8fa4106018ef0914c7fa08300977848b23fb0428043bc243b1f4820c021de121d8fa4032010ef090ec10601900877847d208300c8043bc24411f78214079dbd2208fbc10a012ede914c7fa08300976f48823ef01e804bb7a44104280f4025dbd1f7821407a012ede91647f608500876f48b24411fe7783b7a45321d8febbc1dbd22c9104109de0ede91647f6084ef076f48a643b0417783b7a4531fe820bbc1dbd2298ff4025de0ede91047fa012ef076f48820850097783b7a453041804bbc1dbd1fe820c025de0ede91647f6010ef076f48763fb0087783b7a4590428043bc1dbd1fd8214021de0ede90ec106010ef076f485a3ef1da80f3b564171f48f64031da522990ec7f5fe2ebf91648823fcff075fc8b20b70397812e3e4411fe833bc0d71d2208ff4025e06b8e8fec19e010f035c748fe0cef0377e2e3a4890397913c09715246791bc11dceb8a914c876082f025aec8a643b0387812d7645904281c3c096bb24381c3c89e04b5d8fec1920b0f035adc8e60c8f0377e2d42466f18780bbe56a1221828c0c9dceb4592440c9e46ee75a2c88e02af237822d1245904281c3c0968924381c3c89e04b448fec19e010f035a148fe0cef0377e2d0a439046780bbe568521a817c09de30b40918c0bde30ef95a04ab250d0b5851acfa4531fe820c02567d22c91047f9de0b3e914c876082ef059f48a63fd0417782cfa4531fe804bbc167d2208ff4025de0b3e914c106012ef059f47fa0830097782cfa43b0418043bc167d22690d409dddcb3e910c80a0a2ee059f48b24411fe76f2cfa45321d820bb7967d2298ff4105dbcb3e914c7fa012ede59f48823fd00976f2cfa453041804bb7967d1fe820c025dbcb3e90ec106010ede59f4ab6506ef076f2cfa4592207783b7967d22990ebbc1dbcb3e91647f9de0ede59f48a63fcef076f2cfa4411fe7783b7967d229820bbc1dbcb3e90ec105de0ede59f47fa082ef076f2cfa4530097783b7967d220804bbc1dbcb3e8ff4025de0ede59f4106012ef076f2cfa4590087783b7967d21d8043bc1dbcb3e820c021de0ede59f48de082ede76d2cfa4531fe6aeb4dd67ce086eeb571a6ab3e7e6be89abcd3459f48ca019008789acf648504280f3b6d6792ac94342d6146b3b914c7fa08300959dc8a643b1fd7782cee45321d820bbc16772298ff4105de0b3b914c7fa012ef059dc8823fd0097782cee441042804bbc1677229820c025de0b3b8ff4106012ef059dc91e012f147782cee44d21a813bbb96772219014145dc0b3b914c8763faede59dc8a643b04176f2cee4531fe820bb796772298ff4025dbcb3b91047fa012ede59dc88208500976f2cee453041804bb796771fe820c025dbcb3b956ca0dde0ede59dc8a643aef076f2cee4531fe7783b796772208ff3bc1dbcb3b914c7f5de0ede59dc8763faef076f2cee4410427783b796771fd8213bc1dbcb3b914c105de0ede59dc876082ef076f2cee3fd0417783b79677229804bbc1dbcb3b9104025de0ede59dc7fa012ef076f2cee0850097783b79677041804bbc1dbcb3b914c7f9abad3759db821bbad5c69aacedf9afa26af34d16772ac94342d567cb3b956c99616ab3e59dc8864050b559f2cee559286851acf967729d941c28d67cb3b913486a146b3e59dcab216b0a359f2cee50d0b5851acf9677221901414567cb3b914c876082b3e59dc8a63fd04159f2cee44d21a813acf9677229820c09d67cb3b914c7fa012b3e59dc8823fd00959f2cee3fd051804acf9677229820c02567cb3b8ff4106012b3e59dcab6506ef059f2cee45321d7782cf96772298ff3bc167cb3b91047f9de0b3e59dc8a6082ef059f2cee43b0417782cf96771fe820bbc167cb3b914c025de0b3e59dc882012ef059f2cee3fd0097782cf9677041804bbc167cb3b9134869ddcb3e59dc89a04eeee59f2cee4350277772cf96772219013b8167cb3b910c145dc0b3e59dc80a0a2ee059f2cee55b28376f2cf967722990ebb7967cb3b914c7f9dbcb3e59dc8823fcede59f2cee45304176f2cf967721d820bb7967cb3b8ff4105dbcb3e59dc8a6012ede59f2cee44100976f2cf96771fe804bb7967cb3b820c025dbcb3e59dcab5de0ede59f2cee506ef076f2cf96772297783b7967cb3b9103bc1dbcb3e59dc875de0ede59f2cee3fcef076f2cf96770417783b7967cb3b804bbc1dbcb3e59dc8823fce8c59f2cedf88fa2745acf967722690d39f167cb3b7e53ef9cf6b3e59dbf35f82e6559f2cee45321d7312cf967722673e398967cb3b7e2be99c8ab3e59dc886404e4459f2cee404e8c7222cf9676fcd7d1357967cb3b914c7f9abab3e59db821bbad5c59f2cee4531fe69bacf96772296aeb4dd67cb3b8ff3575a6eb3e59db821bbad3559f2cedc10d5c69aacf9676ddd6ae34d567cb3b7e6be89a68b3e59dbf35abcd3459f2cedf44d5e69a2cf967722982c40e1e04af890ec7f60c8f0357bc7fa0c9009781abde43b1fd8043c0d5ef2398323c0ddf8af7911c0ca02af23579c88e02af237822bce4870387913c095e72488193c8ddceaf39243c8de08ee7579c8864050517702b3e4592208213c0958d22c91040e5e04ac6914c106072f025634912072f227812b1a3fd06782dbc0d58922690d409dddcabd91fc19de06efc55cc87208d02f77caae646302f78c3be557321c8233c05df2ab9918bc61e02ef955cc88a028f237822ab643f048780bbe555722f911c055dbeaa891047de08501e553c7de3b504280f2a9e4411f7821402554f2208fbc07a012aa7910410a03d009553c7de08501e804aa9e4591fd821402154f22990ec7f5de0aa79164882084ef0553c8b23fb0427782a9e441042804bbc154f22c8fec021de0aa790ec7f6010ef0553c8b20850087782a9e3fb0428043bc154f22990ec7f5dbcaa79164882084ede553c8b23fb04276f2a9e4411f78213b7954f2208fbc079dbcaa7910410a03cede553c7de08501e76f2a9e4411f7804bb7954f2208214025dbcaa78fbc10a012ede553c88203d00976f2a9e3ef01e804bb7954f04280f4025dbcaa791647f6010ede553c8763fb00876f2a9e4590428043b7954f1fd8214021dbcaa79164881de0ede553c8a643aef076f2a9e4591fd7783b7954f2298febbc1dbcaa790ec7f5de0ede553c8b2084ef076f2a9e4410427783b7954f1fd8213bc1dbcaa7914c025de0ede553c882012ef076f2a9e0850097783b7954f22c8043bc1dbcaa790ec021de0ede553c7f6010ef076f2a9e0850087783b7954efaf7bf3bc1dbcaa791ec109dbceda553c8b23fae8b732aa9dfa0fa1746398954edeb6ea3539a68aa76eb36e5abcd16553b7a9b72d4e68b2a9e43b1f4820c03154922c8fec10a010aa490ec7d208300855248763e900c8042a924171f4806402154921d820c032010aa48fa410601900855248b24411fe7782a924592208213bc154922c8fec109de0aa490ec7d2082ef055248763e900c7782a9243b0418063bc15491f4820c031de0aa491647f6010ef055248763fb0087782a9243b1f48043bc154922c8214021de0aa48fec10a010ef055248760830087782a923e90418043bc154921d8064021de0aa48fa4032010ef055241060190087782a9248b00878a3bc154922c91047f9dbcaa49164882084ede55248b23fb04276f2a924591fd8043b7954921d8fec021dbcaa4916410a010ede55247f608500876f2a9243b0418043b7954922c9103bc1dbcaa491647f9de0ede55248823fcef076f2a924591fd7783b7954921d8febbc1dbcaa49164109de0ede5524882084ef076f2a923fb0427783b7954921d820bbc1dbcaa48ff4105de0ede55248b2010ef076f2a9243b0087783b795491fd8043bc1dbcaa48214021de0ede5524106010ef076f2a91f5ef7e7783b7954922c8feba2dccaaa47e83e85d18e6255237a9ba6d4e69a2a91baadb76af3459548dea6dcb539a2caa49164882084aa755248b23fb042553aa924591da8212a9d54922c8fec02154eaa490ec7f6010aa7552482e3fb008553aa924590428042a9d5491fd821402154eaa49164881de0aa755248b23faef0553aa9243b1fd7782a9d54922c8213bc154eaa49104109de0aa755247f6084ef0553aa924590087782a9d54921d8043bc154eaa48fec021de0aa7552410a010ef0553aa91f5ef7e7782a9d54922c9103b7954eaa491647f5dbcaa755248763faede553aa9245904276f2a9d5492208213b7954eaa48fec109dbcaa755248b2010ede553aa9243b00876f2a9d5491fd8043b7954eaa48214021dbcaa75523ebdefcede553aa92458ef076f2a9d5492207783b7954eaa490ebbc1dbcaa755247f5de0ede553aa92084ef076f2a9d5490087783b7954eaa47d7bbc1dbcaa75523df9de0ede553aa91fa0fa17462a9d548fd07bf3a3154eaa491647f5d16aa755248b23fae65553aa92458e8b732aa9d5491fd745b99554eaa47e83e85cc4aa75523ebdf42e62553aa91fa0e8c7312a9d548fa1746398954eaa490ec7f5abcaa75523f05f42d5d553aa91bd4db96a72a9d548fd07e234dd54eaa49164881a68aa755237a9a9cd34553aa91bd4db968b2a9d548db96af345954eaa46f53539a2caa755236e5a9cd16553aa924391fb8233bbd5472168fbc76a03caa090b47de03d009550485a3ef1da76aaa8242d1f780f3b555412168ed4079daaaa08fbc76a03ced5550481a3fd009769aa824171f48f6403153f1f48f64106018a9f914c73a082ed454fc82e3e91ec7692a7e4171f48063b4953f20b8f64031da4a9f8fa47b2018ed254fc886405019768aa7a3ed1d880cbb4553d22690d4015da0a9e90647d600aed054f48a63fce547202a7a4591fd745b9954b8fd07d0ba31cc4a5c914c7f9abad3752dbf35f44d5e69a296dbaadb76af34594b72208fbbb794b8a387cdbdf9d18a5c51c3e6dd18e4452e28e24531fe6aeb4dd446fcd7d13579a68a236f5b751a9cd34511bf35f44d5e52da88e4531fe6aea96d4472298ff34dd4b6a23914b575a6ea5b511c7f9abad3752da88df9afa269a296d446fcd6af34d14b6a237d13579a68a5b511c8823eea5c51c288df88f9b52e28e14472207462971470a237cdba314b8a38511c7ddd16a5c51c288df88e8b52e28e144722c8feba2dccaa227e83e85d18e625113f41f42e8c52e288a4591fd745a97144522c8feb9954b8a229163a2dccaa5c51147f5d16e6552e2889fa0fa17312971444fd074639894b8a227d0ba31cc4a5c51148763e8ef05132889f5ef987312899444f9873e398944ca2290ec7d14b6a265113f05f30a5b513288a3e8e6552da899444fc1732a96d44ca2290eb9894b6a265113e61cc4a5b5132889f60f7c72cb91d420dea6e9b72da9ca106f5374da9cd345083755b6ed5e68b2841bd6db76a73459420fb07be3965c8ea0d6f5b751a9cd34506b7d5bacdb968b2835bacdb96af345941adeb6dbb539a2ca0d7d83df1cb2a10506bec1ef8e475082835f60e59723a84141af7c72cb91d420a0d6f5b6dda9ca10506b7ada9cd345082835bd6db768b284141adb76af3459420a0d6f5b539a2ca10506b6dda9cd16508283645321d8feb901416fab7c3bdc9c80a0b914c8763fad26505c8b24411fe72a2829f54f757b8b95141522c91047f9a24a0a90b47de3b4e3a503c82e3e91ec71ca81dbeadd66dcb45938adf56d6b4c938a9a16fab4c938a9a14c637d1a629c54d0a631bd4dd36e5b539316de56e5b4b531e98b6e734bd38898f4c5b72da5a9c44c7a62dbccdb9695b459300db96a7b4ada2c9806dbb53da56d164bf37ada9cd1968aa5f1bd4dac6a734652f6dea6a73465a2a97b6e136c1a4cd124bcb709b60d2668925d9b84db069325e52ecdc26d834492f29766e13499a249794bb36c1a4cd124bca5d9bf8ddc6b8a889264fd37e3b9b545e92e7e9bf1da8aa2f49748c9cc4a2651124b6464d5b513288925b1fe69ba9f944691d8feb995502a2248ec8a5abaa5b529a472458e8b52e29492392366b2a94d26691c91aba4d4a493348e48763e900c804242a4591fd745b9952152298ff3575a6e90a6eab6ddabcd164853f41efce8c52e242a4591fd745a97121522c8feb9954b890a9163a2dccaa5c48547f5d16e6552e2429fa0fc469ba971214fcd7e0b9954b690a6eab6ddabca5b48548a63fcd5d52da42a4531fe69ba96d2152296aeb4dd4b690a8ff3575a6ea5b4853755b6ed1652da429baad5e68b296d214db76af34594b690a90ec7d14b6a2648547d1ccaa5b5132429f82e6552da8992152208ff3a3144690a914c7f9abaa2348548a63fcd37511a42a452d5d69ba88d2151fe6aeb4dd44690a9103a314b8a234853f11d16a5c511a429f88d3752e288d2152298ff296d44690a8ff35794b6a234853f35abca5b511a42a452d5d52da88d2151fe6aea96d44690a914b4dd4b6a2348547f9a6ea5b511a429f9ad3752da88d214d5d69ba96d44690a91647f5d16a2248548b23fae65511242a458e8b732a8892151fd745b99544490a90ec7f5abca2248548b23faa5c511242a3fae8c52e2889214fd0746297144490a9163a2d4b8a2248547f5d16a5c511242a458e6552e28892151fd732a97144490a7e839954b8a224853a2dccaa5c511242a43b1f452da8892151f4732a96d44490a7e0b9954b6a224854875abca5b5112429baad5e52da889214fc16aea96d44490a90ec7d144ca2248547d1ccaa265112429f82e65513288921521d52da89944490a8fa296d44ca224853f054b6a265112429ccaa5b5132889214dd56af345939290a6dcb579a2c9c94853575a6e9c94cc2429d16e654e5a65d21524769ba88d25c90a922b99544492e48548723f6e6c5302425f94fbe73da905210e0b6ffb5194b89019203a5950291d47fc8e9ad0a7e48ea3fdf8afa6722a9ad1f522f911b9ad45e8f991047de08501e47c48b23fae8b732a3e24531fe6aeb4dd1f0deb6ea3539a688f891647f5d16a5c47c48b23fae6552e23e2458e8b732a9711f11fd745b9954b88f89164881a68a5c47c48a643ae6252da3e24531fe6aea96d1f12298ff34dd4b68f8914b575a6ea5b47c47f9abad3752da3e24411f752e28e11f11f7745a9714708f87e23a2d4b8a3847c3f11f44e8b511a3e24531fe6aea88d1f0deb6ea35394468f8914c7f9a6ea2347c48a5abad37511a3e23fcd5d69ba88d1f0deb6ea34d14468f86f5b539a68a2347c3751a9cd34511a3e24411f752e288d1f11f7745a9714468f87e23a2d4b8a2347c3f11a6ea5c511a3e2440d3452e288d1f0dd469a29714468f8914c7f94b6a2347c48a5abaa5b511a3e23fcd5d52da88d1f0fa26aea96d4468f8914b4dd4b6a2347c47f9a6ea5b511a3e1abad3752da88d1f122969a296d4468f87d134d14b6a2347c48823eea38511a3e23eee8b51c288d1f0fc4745a8e14468f89102971470a2347c47dd4b8a38511a3e1f88a5c51c288d1f0e8b52e28e14468f891647f5d16a2247c48b23fae6551123e2458e8b732a8891f11fd745b9954448f87d7be85cc4a2247c3f05f42d5d51123e24591fd52e28891f122c745a9714448f88feba2d4b8a2247c3e85d16a5c51123e2458e6552e28891f11fd732a9714448f8745b9954b8a2247c48b1cc4a5c51123e1f42e6252e28891f0fc1732a96d4448f890eb9894b6a2247c3f05abaa5b51123e1bd4d4e69a26611f0dd46a734d13308f86aeb4dd39299847c3a2dcca9cb4cba3e2468d34511a4b51f1232731288925a8f891648823fc90a47c48a643b1fd48523e24591fe745a4291f122c8feba2d2148f891647f5cca90a47c48a63fae6548523e2458e8b732a4291f11fd745b9952148f8914c7f9aba90a47c48a63fad5d48523e24591fe69ba4291f12298ff34dd2148f8914b575a6e90a47c47f9abad3748523e245922052e24291f122c8fea9712148f89163a2d4b890a47c47f5d16a5c48523e1f88e8b52e24291f122c732a9712148f88feb9954b890a47c3a2dccaa5c48523e2458d3752e24291f0fc469ba9712148f8914c8754b690a47c48a63fca5b48523e2452e6552da4291f0fc1732a96d2148f8914b5754b690a47c47f9abaa5b48523e1f82d5d52da4291f122969ba96d2148f88ff34dd4b690a47c3575a6ea5b48523e24531fe511a4291f12208ff288d2148f88ff3a2d44690a47c3f11d16a2348523e2452d5d511a4291f11fe6aea88d2148f8914b4dd44690a47c47f9a6ea2348523e1f88d37511a4291f0d5d69ba88d2148f8910297144690a47c3f114b8a2348523e1d16a5c511a4291f0d3752e288d2148f8914a96d44690a47c47f94b6a2348523e1abaa5b511a4291f0d3752da88d2148f891647f544490a47c48763faa2248523e2458e8b51124291f11fd745a8892148f8916399544490a47c47f5ccaa2248523e1f82e6551124291f0e8b732a8892148f88feb57544490a47c3f05abaa2248523e2458a5c51124291f11fd52e28892148f8745a97144490a47c39954b8a2248523e243aa5b51124291f0fc152da8892148f8732a96d44490a47c35754b6a2248523e1d16e654e5a4291f0d5d69ba7252148f86aeb4dd33090a47c357539299848523e1a6e9c94cc24291f0e8b732a65d2148f8745a72d32e90a47c399539699748523e2484e8c52e28e11eb24269ca9714708f59213a314b890a47ac8f1abca5b48523d5f80f9f73529811e8fc07cfb5d14c08f491eba2d4b88f847a48ddabaa5b47c23d242d1f78ed28e11df20b8fa47b144c8ec910c809c82a33475c89a434e5350fa3a9f62f7d73eb90d1c4db96a7b4ada2c8e27d7bdf9a9ed154713ec9cfae445072389efce7d72ca8351c4dd66dcb45941a8e27d8353da2ca0d47136e5a9ed16506a389b72d4f695a6011c4db96a7b4593008e26dcb4ada2c980471353da56d164c02389f62f7d73eb90d1befaf7bf353da2a8df6f53539a32d1546fbebdc8ee43508237dbd4dd36a728411bef7c6a734554208df6f53539a2aa1046fbde9cf8e43507a37dbd4d4e68ca5ed1bedea6a734552f68df6f53465a2a97b46fb539a32d154bda37df62f7d73ea3891befb17beb90d1c48df7d8b9f5c868e246fbdf5cfae43471237df5ef7e6a7a3891befaf7bf34551c48df7d7b53da2a8e246fbdf9a9ed15471237dbeadd66dcb4591b722f911b96541a8db90ac7d5cb2a0d46dbeadefce59506a36dbeadd66dca8351b722f911b4d141a8db6fab759a2ca0d46db7d5b72d16506a36dbacdb968b28351b6df56dcb4593008db6dcb4ada2c98046db7a9ba6dcb6a7236a4391fb723a8411b51f68f7b91d4208da7d7bdc5c8ea1046d37a9ba6dcb508236a4391fb6af28411b4dea6e9b5394208da6f5372da9ca1046d374db96d4e5082369bd4dcb6a725ed1b4dea6a734652f68da91648823fce5446cc8a643b1fd720236645321d72a39011b32298ff3951c808d991047f9ca8e4046cc8a643b1fd69323664592208ff34491b322c9103499a248d991647f5a4cd1246cc8763fad266892365f60f7c69334491b322990ec7f54168d9914c875c80a0b46cc8a63fae40505a36643b1fd720282d1b32208fbb9014168d9914c875a4ca0b46cc8a63fad26505a36643b1fd693282d1b322c91047f94148d99164881ca8a0a46cc8b23fce5450523664411fe72a28291b321d8fa39514148d99164881a24a0a46cc8b23fcd1250523664411fe68928291b2e0b6ee272d32e8977043775ab8d3544b37d5bacdb968b21cdbacdb96af34590e6dd66af34593948736dbb579a2c9ca439b7d5bacdb94e2a1cdbeadd668b27150e6df56dcb45938a8736eb36e5a2c9c5439b7d5bac9c54cc21cdbe8d374e2a6610e6dd669ba7153308736aeb4dd394996439b759b72d1644ba1cdbacd374cc225d0e722c91047f9a2486e6e734bd38898f43733199409c44c621b9b9cd2f4e2262d0dcdce697a63d31686e6e7271131e98b43734bd38898f4c5a1b9bd4dd36e5b5390c2dea6e9b539a688616f5b539a68996430b74da9cd344cb2185abad374e526590c2dea6e9b72d3168616f5374da9c98b430b7a9b96d4e4c5a185ba6dcb6a7262d0c2dd36e5a7253168616e9b57539298b430b739aba9c94c5a185ba6d344cb22590c2dd36e5a62d12c8616aeb4dd394873430b575a6e996439a185aba9ca4cb21cd0c2d374e526590e68617043775ab8d3542f37fda729cc44ba179c10ddd6ae22590bce086eeb4d512c85e7043571a6a89642f3775ab8d3544b2179bacd5e4e521cd0bcdf56eb27150e685e6ffb75912e87342f382dbb89cb4cba175c16ddc4e5a25d0bae0b6ee265d12e85d705a72d32e89742eb77139699744ba175bf8d5b4ca22590badea6e9b5390c285d6e9b57539286142eb7f1ba6896430a17645321d8feb4990b4df4698a71534285a6fa34c538a98c42d33199409c44c62169be8d314d0a6310b4df44e2a68531885a698a71534298c42d33199409c4437216998cca04c621b90b4cc64e226310dc85a650271131886e42d36dda9ed2b68b212df60f7c6a7b455096db76a7b4ad2fc84b6dbb53da2c97e425b6dda56d164bf212da9ed2b68b25f9096c4361bb05d2ec84b7d83df1a9ed1542437ada9cd1968aa121bd6d4e68ca5f1090deb6a734552f88486f5b465a2a97c4243539a32d154be212188cc3a60c25e5090fb07be353d0968487d83df1a2a84b4243ec1a9ed15425a121ef8d4f68aa12d090de66d6b49d2ee8466f2b6b1a22978422c8be446d26689210a4591fd693344908521c8fdb499a248427d7bdf9a4cd124213eadefcd266892109f5ef716933449084fab7b8b499a248426e136c1a4cd1242137d5b72d324c02109bd4dcb696a5ed084dc26d834992f28426e136c1a249794213709a4cd124bca109b60d2668925e5084dc26d834992ec8426e136c1a249764213709a4cd124bb2109b60d2668925d9084dc26d825e52ec8426e134992f297642136c1a4c9794bb2109b84d124bca5d9084db068925e52ec84269334492f2976421331d93a9794bb210996ec9d4bca5d9084cc763fa5e52ec84265bb1fd2f297642131018689794bb2109876c1c4bca5d9084c4360c25e52ec84266eb2b93929983b4b11982e9ca4cb1da5baadce4e4a62ced2cda657a010fa6768621b06100a7d13b437d5bacdb94e29d01beadd64e2a660e80dd56e727253167406fa373938a98b3a033199407dc3e51d0194ac9d4021da0e66ca54021f18ed073366d32bd0087d3398310d8308053e89cc1886c184029da0e60cda657a010ed073066d32bcfa676839833690087d33b41cc195e8043e99da0e60c4360c1f44ed0730621a014fa2768398306100a7d13b41cc198eca83e99d14e60ca84001f4ce8a730668b2a0ed274539830e98227693a29cc19507d33b49d14e60c3a3e99da4e8a7306689f44ed27453983044fa27693a29cc19bacae4e4a660e5edf46ea271533072f623305d394996397b11982e9ca3b49cbd9bacae4e49da4e5ecdd6572660ed272f66ea725330769397b2b93929983b49cbd88cc174cb1da4e5ec464e52658ed272f60ba72932c769397b33994a7683999cbd86ec0e3b41ccce5ecce4029da0e6672f6072014ed0733397b2950087683999cbd86e8043b41ccce5edf46ea271533072c6f5374db9698b396374db969c94c59cb1be8dce4e2a62ce58cc66501f70f9472c6fa373938a74039637d138a9983a01cb1be8dce4c59d00e58dce4e4a62ce8072c6fa2715316740396373938a98b3a01cb198cca03ee1d00e58cc66501f28e8072c6631f70f947403963280fb87ca3a01cb1886c3760ba5d8e30cb864a31fcf68718621b0dd82e7b438c3119874c184bc9c5d96ec8263f1ec4e2ec4661d3060f6271761830457e87ad38a309581cc063d61c51874c113691ab8d32c376071b44d3869870135193da86a2d9b8093da88743516cdbf2d6e4dda1f0b50df96b722110f85a867c2738e8a7302d23f59ab2a26511168da8c9ea45321a8b28fc76a2a8bcb665947e339cd45c5b32ca3809a8c86a2d99651f44d3453f288cb26fa17312a054445936eeb4d517285e2c9b77132e8bc42e964d95e7d33c59cc0b26cae4cc1e38e5e5937e6b5794b6a532c93f41d18a5c5291649c10d5c44b2238b24e0b4e5a25d11a59266d2010ed07602c933753927693af9649c449e044696c8b24cf540e1d80b6459267a2784ebe5b22c93f69ac4a532d49649fb2e9052916a4b24e156b1a238b525926b8a6ed13687c2c8b7e537687c2d416459987f73a796a0b22ccb4de1d38b5059170f27751785932c633c13b478e2c996319d48153c5964cb18dfb6b8a6e51365896fda6e51368842c4b841adaa492d41625c20d6d4db96a0b12fd56b72210b505896b726e51085a82c4b3893728842d41625c209b73ab16a0b12fc37512988b225897e035d14c05912c4b7edae289b2c89625fa0fa17463988b00e086eeb571a6a5807e6be89abcd342c03f41f42e8c52e1601fa0fa17312970b00fd074639894b85807d0ba31cc4a5c2c048b2440d3452e160245321d731296cb00fcd7d135794b65807e6be89a68a5b2c03f35abcd3452d9601f44d5e69a296cb00fc17cc296d44c58090eb9894b6a262c03e61cc4a5b5131601f88fa2745a88cb00fcd7d135794465807e6be89a68a232c03f35abcd345119601f44d5e69a288cb0122074629714465807e23a2d4b8a232c04881a68a5c5119601f9afa252da88cb00fcd6af296d4465807d135794b6a232c048a5abaa5b5119601f44d5d52da88cb0122969a296d4465807e6b4d14b6a232c03e89a68a5b5119601abcd3452da88cb00fd07d0ba314445807e83e85cc4a222c03f41d18e625111601f42e8c7312888b00fc17d0b5754445807e83e854b8a222c03f41d18a5c5111601f42e8c52e2888b0122c745a9714445807d0ba2d4b8a222c048b1cc4a5c5111601fa0e6252e2888b00fa1731297144458074639894b8a222c03f05f30a5b511160243ae6252da888b00f98731296d44458090eb5794b6a222c03f05abaa5b5111601ba6d5d52da888b00fc17cc289944458090eb98944ca222c03e61cc4a265111601f30d5b5132888b00dfc6ada89944458090ea96d44ca222c03f054b6a265111601f30a5b5132888b00e6252da8994445806af34d13929982c0337595c9c94cc1601d18e624e5a65cb00e0b6ee272d32e580705b7713968972c0382dbb899744b9601c169cb4cba25cb00ddc4e5a65d12e5807043775ab88962c03821bbad3544b1601c10d5c69aa258b00ddd6ae34d512c5806e9b4d132c8962c0336999c99644b1601bf8d5b4ca2258b00dd36aea7250c25806e9b4d13928612c0374daba9964309601ba6d344cb2184b00dfc6e9a2590c25806e9b4d112c8612c0374d32c8964309601a6899644b2184b00cce4cb22590c25807043775ab885e2c03821bbad3542f1601c10d5c69aa178b00ddd6ae34d50bc580704377512c85e2c03821ab889642f1601bbad5c44b2178b00e0869aa2590bc5806eeb4d512c85e2c03571a6a89642f1601f82fa16aea174b00e0b6ee272d0ba5806e9b57539285d2c0382dbb899742e9601c169cb4cba174b00ddc4e5a65d0ba5806fe356d32885d2c0382dbb889742e9601c169cb44ba174b00ddc4e5a25d0ba580705a65d12e85d2c0377132e89742e960139699744ba174b00dfc6e9a2590ba5807cc356d12c85d2c037f1ab689642e9601bf899444b2174b00d5b4ca22590ba580652a65112c85d2c037f1ba686142e9601f82d5d430a174b00dd36aea1850ba5806e9a7250c285d2c0357539286142e9601bf8896430a174b00dd344b21850ba5806ae34d50087d32c0336995e8043e996019bacae4e49da4b00cdd6572660ed258066ea7253307692c032b93929983b496019bacd13e89da4b00cda6672658ed058066d32bd0087682c0336995e7d33b416019b48043e99da0b00caf4021f4ced05806673294ed07332c037f1328768399960194a9943b41cccb00ca54021da0e6658061ba010ed07332c030e98309c939816019b4caf4021cc0b00cda6579f4ce6058066d2010fa67302c032bd0087d339816018749c93b49cc0b00c3a3e99da4e605806689f44ed27302c0336995e76839816019b48043b41cc0b00caf4021da0e6058060c2010ed07302c03368fa6768398160195e7d33b41cc0b008043e99da0e6058066d1f44ed07302c03060fa276839816019bacae4e49cbcb00cdd6572660e5e58066ea72533072f2c032b9392998397960186ec174021cbcb00cdd6571da4e5e58066ea724ed272f2c032b9392769397960182e9c93b49cbcb00cdd4cc1da4e5e5806572660ed272f2c0272533076939796019ba9963b49cbcb00c174cb1da4e5e5806673294ed072f2c030dd3307683979601ba69963b41cbcb00cce4cb1da0e5e580652a010ed072f2c030dd008768397960199cca53999cbcb00ca54021ccce5e58061ba010e6672f2c03338ed0733397960194a7683999cbcb00c373b41ccce5e5804021da0e6672f2c03f01f3ee6a53015fdf80f9f6ba2980afedfb6ed35c513657f6fdb4f132689b2bfb72dae298b44d95fd86cc153e31db4aff22690d39f148257e702b7e537687c2bf37a9a9c9bb43e15f9bf2d594d921f0afccd7665a6f0e9c57e66bb32cfda74e2bf37e1adc9b944215f5c00d4a4f52298aeee006a5229910e577713b5314985b32bbb89da989ee2d995ddfd8d4a44396ccaeed4a4f6a21cb6657767ca7b510e5b32bbb89d3dc7592d995ddc009ea4531650aeecd24f39de0b28577667a088eec5942bbbf91d2ea812c995d5fbcd6953f164caeae196b322e4b26575701b5293da8872b8c886404e4453595c1c00de14f52298ae0db968b27a914c57070034e936a8a62b833499669e73bc15c19a4cb33f81de0ae0fd37e3b9b545e56f7e9bf1da8aa2f2b7b839c04d4643515bdc04d3f4e721a8adedf56a327150d456f624b0f500073c2b7bf41f42e8c73115b9c10ddd6ae34d4adcfcd7d13579a6856e7e83e85d18a5c2b73f41f42e6252e15b9fa0e8c7312970adcfa174639894b856e7e83f11a6ea5c2b73f35f82e6552d95b9f9afa26af296cadcfcd7d134d14b656e7e6b579a68a5b2b73e89abcd3452d95b9f88f9b52e28e0add220746297147056e7cdba314b8a382b73e6da72a5c51c15b9bfed3952e28e0add2208ff3a3144656e7e6be89abca232b73f35f44d3451195b9f9ad5e69a288cadcfa26af34d144656e7e23e6d4b8a232b74881d18a5c51195b9f36e8c52e288cadcfc469ba97144656e6eb34dd4b8a232b74881a68a5c51195b9f9afa252da88cadd1fe6af296d44656e7e6b5794b6a232b73e89abca5b51195ba3fcd3752da88cadcfcd69ba96d44656e7e6b4d14b6a232b73e89a68a5b51195b9abcd3452da88cadcfc47cda8e144656e9103a31470a232b73e6dd18a3851195ba440a5c51c288cadcfc452e28e144656e7cda971470a232b73a314b8a3851195b9fa0fa17462888adcfd07d0b98944456e7e83a31cc4a222b73e85d18e6251115ba43b1fd6af2888adcfd07d0a97144456e8feba314b8a222b73f41d18a5c51115b9f42e8c52e2888add1fd732a97144456e7e839954b8a222b73f41cc4a5c51115b9f42e6252e2888adce8c731297144456e7e0b9954b6a222b74875cc4a5b51115ba43ad5e52da888adcd5e69a272533056e66eb2b93929982b73a31cc49cb4cb95b9c16ddc4e5a65cadcfd07e234dd12e56e6ffb4e53988972b7382dbb89cb44b95b9bacd374cc225cadce0b6ee265d12e56e705a72d32e8972b7377139699744b95b9c10ddd6ae2258adce086eeb4d512c56e7043571a6a8962b73775ab8d3544b15b9bacd5e4e521ccadcdd669ba7290e656e6eb35793308732b73759a6e99843995b9bfedd644ba1ccadcfc469ba25d0e656e6eb34dd12e8732b7375933089743995b9a6e99844ba1ccadce086eeb5710bc56e7043775a6a85e2b73821ab8d3542f15b9bbad5c69aa178adcdff69ca7310bc56e6eb357939485e2b7334595e9ca42f15b9bfedd644ba178adcf9b69ca25d0bc56e6ffb4e512e85e2b737fd39889742f15b9a729cc44ba178adcca84e6225d0bc56e704377512c85e2b73821ab889642f15b9bbad5c44b2178adce0869aa2590bc56e6eeb4d512c85e2b73571a6a89642f15b9bfedd6439a178adcdd66af21cd0bc56e6eb27290e685e2b7357939487342f15b99a29ca439a178adcdff44ba1cd0bc56e6eb225d0e685e2b7382dbb89cb42e95b9c16ddc4cba174adce0b4e5a65d0ba56e6ee272d32e85d2b7382dbb889742e95b9c169cb44ba174adcddc4e5a25d0ba56e705a65d12e85d2b7377132e89742e95b939699744ba174adcd5c69aa010fa656e66d32bd0087d32b7337595c9c93b495b99bacae4cc1da4adccdd4e4a660ed256e65727253307692b731198747d33b495b9886c374cc1da0adccda657a010ed056e66d32bcfa67682b733690087d33b415b995e8043e99da0adccd16541da4e8a56e6541f4ced27452b730e8fa67693a295b99a2caf4e51cc0adccda657a010e6056e66d32bcfa67302b733690087d339815b995e8043e99cc0adccd16541da4e6056e6eb2728ed27302b7334539476939815b98749c93b49cc0adcca83e99da4e6056e61d1f4ced27302b7336995e76839815b995e8053b41cc0adcc434029da0e6056e66d2010ed07302b732bd00876839815b99b47d33b41cc0adccaf3e99da0e6056e6219f4ced07302b72010fa676839815b99a2ca83a29cc0adcdff4e61d14e6056e6542730e8a7302b732a0fa674539815b98747d33a29cc0adccd13b49d14e6056e6541da4e8a7302b730e8ed274539815b8fa67693a29cc0adccdd6572724e5e56e66eb2b933072f2b7337539299839795b995c9c94cc1cbcadccce6572014e5e56e66eb2b8ed272f2b732b939476939795b988c9ca3b49cbcadccdd4e49da4e5e56e6572724ed272f2b7337533076939795b995c9983b49cbcadcc464cc1da4e5e56e4e4a660ed272f2b730dd33076839795b999c8053b41cbcadcc374021da0e5e56e7e83f11f445802b73f35f82fa12c015b9fa0fa27461600adcfd07d0ba30b0056e7e83e85cc45802b73f35f42e622c015b9fa0e8c7311600adcfa17463988b0056e705b7fdbba5802b73821bf8ddc2c015b9f9afa26af1600adcfcd7d0b578b0056e7043775ab85802b73821bbad352c015b9c10d5c69a9600adcddd6ae34d4b0056e7e83e89a685802b73f35f44d342c015b9f9ad5e69a1600adcfa26af34d0b0056e66eb34595e5802b7336999ccae2c015b9fa0fc452e1600adcfd07d0a970b0056e9103a314b85802b73f41d18a5c2c015b9f42e8c52e1600adcfd07312970b0056e7d0b9894b85802b73a31cc4a5c2c015b9c16dff52e1600add22069a2970b0056e7e834d14b85802b73f35f82a5b2c015b9f9afa252d9600add21d731296cb0056e7e6b9894b65802b74875abca5b2c015b9f9ad5e52d9600adcfa26af296cb0056e6eeb5794b65802b73f35a6aa5b2c015b9bbad3552d9600adcfcd69a296cb0056e7d134d14b65802b73579a68a5b2c015b99bacd152d9600adcfcd7d1288cb0056e7e23e894465802b74881d18a232c015b9f44e8c5119600adcfcd6af288cb0056e7d135794465802b73e89ab8a232c015b9c10d5c5119600add22069a288cb0056e7e6b4d14465802b73e89a68a232c015b9c10d345119600adcd5e69a288cb0056e66732b94465802b748814b8a232c015b9f88a5c5119600adce8c52e288cb0056e69a29714465802b73f354b6a232c015b9f44a5b5119600adcd5e52da88cb0056e69a296d4465802b73f41f42a222c015b9f82fa15111600adcfd07462888b0056e7d0ba314445802b74875cc4a222c015b9fa0e625111600adcfa17312888b0056e74639894445802b737f1bb8a222c015ba43ad5e5111600adcfa16af2888b0056e7e829714445802b73e854b8a222c015b9d18a5c5111600adce6252e2888b0056e90ea96d4445802b73f054b6a222c015b9cc4a5b5111600adcd5e52da888b0056e74639893965802b7382dbb89cb2c015b9abcd344e49600adccdd657a724b0056e66eb2b93925802b73579a689982c015b99bacae4cc1600adccda6572660b0056e6af27253305802b734d13929982c015b99ba9c94cc1600adccae4e4a660b0056e746398932e5802b7382dbb89972c015b9d189cb4cb9600adce624e5a65cb0056e705a72d32e5802b737713969972c015b9fa0fc444b9600adce0b6ffa25cb0056e705b77112e5802b7382d3968972c015b9bb89cb44b9600adccae4e5a25cb0056e61ea72d12e5802b7382d3308972c015b995c99844b9600adce0b4cba25cb0056e6ee265d12e5802b7272d32e8972c015b9c10dfc44b1600adce086eea258b0056e90d357112c5802b73e89ab88962c015b9c10d5c44b1600adcddd6ae2258b0056e70434d512c5802b73775a6a8962c015b9ab8d3544b1600adcfa269a2258b0056e70434d112c5802b7336999c8962c015b9c10ddd42f1600adcdff6eea178b0056e7e6b5790bc5802b73775abc85e2c015b9c10d5c42f1600adcddd6ae2178b0056e910b4d50bc5802b73f35a6a85e2c015b9c10d3542f1600adcddd69aa178b0056e6ae34d50bc5802b7334595e85e2c015b9bfe89742f1600adce0844b2178b0056e6eea2590bc5802b7357112c85e2c015b9a6a89642f1600adcfc17d0a174b0056e705b7710ba5802b737f1bb885d2c015b9c169cb42e9600adcddc4e5a174b0056e6ee27250ba5802b7337539285d2c015b9c1699742e9600adcddc4cba174b0056e66ea65d0ba5802b730d932e85d2c015b939699742e9600adce0b44ba174b0056e6ee225d0ba5802b7272d12e85d2c015b932e89742e9600adcdfc44b2174b0056e6ae34d50085802b7336995e8042c015b99b4cae4021600adcd5c69a9f4cb0056e66eb2bcfa65802b7336995e7d32c015b9ab88043e99600adcd354021f4cb0056e66d2010fa65802b732bd0087d32c015b9f9afc13b49600adccdd6689da4b0056e66eb2b8ed25802b737713927692c015b99ba9c93b49600adccae4e49da4b0056e61d2724ed25802b733753307692c015b995c9983b49600adc9c94cc1da4b0056e6ee265ced25802b7337532e7692c015b99ba7d33b49600adcc3a3e99da4b0056e70437f0ed05802b7336999c7682c015b99b4caf3b41600adccda4cc1da0b0056e61ba660ed05802b733690087682c015b995e8043b41600adcc374021da0b0056e66d1f4ced05802b732bcfa67682c015b90087d33b41600adcdff6ee9cc0b0056e66d32bce605802b7334595e7302c015b995e9c93981600adcc3a4e49cc0b0056e66d2010e605802b732bd0087302c015b99b47d33981600adccaf3e99cc0b0056e61d1f4ce605802b72010fa67302c015b99a27693981600adcc3a3b49cc0b0056e4e49da4e605802b71f4ced27302c015b99b47683981600adccaf3b41cc0b0056e4021da0e605802b71f4ced07302c015b9f88fa23979600adccdd6571cbcb0056e66732b8e5e5802b7382d39672f2c015b995c9cb3979600adccdd4e49cbcb0056e6572724e5e5802b7382d33072f2c015b99ba9983979600adccae4cc1cbcb0056e61ba660e5e5802b7272533072f2c015b995c8043979600adcc374021cbcb0056e66e9da4e5e5802b732b8ed272f2c015b93927693979600adc9983b49cbcb0056e6671da0e5e5802b730dced072f2c015b93307683979600adc8043b41cbcb0056e7f334e94b8a382b5b3a132676839995a9beadd66dcb458acafba7cdbdf94705657dd3e6dc88a382b2b7d5bacdb94e29595beadd668b2714acadf56dcb45938a5656eb36e5a2c9c52b2b7d5bacdb94399595beadd668b21ccacadf56dcb4590e65656eb36e5a2c8732b2b7d5bac9c54399595beadb94e2a1ccacadd66dca7150e65656fab45938a8732b2b759a2c9c54399595b72d164e2a1ccacacc7654322ce8a565654322d0007452b2bf41ee2e8c52e1591f9af726af296cac8e0b6d6272d12e56470436b5ab88962b233758fc9c93b495919b4c7f4021da0ac8faa7d134d14465637d5be85cc4a222b1b795bbad3542f158dbccddc4cba174ac6cb76579f4ce6056365c32b933072f2b1b7a9ba6dcb6a71589f5ef987c82898ac4f987c839f144c5626f5374db9698b2b137a9ba6d4e4c59589bd4dcb6a7262cac4dd36e5b5393165626f5374db968612b137a9ba6d4e4309589bd4dcb6a72184ac4dd36e5b5390c25626f5374d3168612b137a9b9698b4309589ba6dcb4c5a184ac4dea6a7262d0c25626e9b5393168612b1372da9c98b4309589978ca564e9cccac4cbc6529f18e66562914c8763fae402b0c8b24411fe6891585f34f7c69928ccac322c91047f90dc5616eab6dda6086e2b0c8b2440d1243715864591fe68921b8ac32208ff34490dc561914c8763fa7402b0b3499669ca3a015864592208ff3950ac122990ec7f5a4c5607d83e65a5aa1f2b048a643b1fd42d1581bd6dd46972168ac122990eb4990b4560914c7f5a4c85a2b048763fad2642d15824592208ff1cb0ac0cd7665a658e585607e9bf1da6ea0d2a8b10d86ec17506954588cc3a60c25e4aa2c4661d30610905516fa37512fe8482a8b119874979424154588cc184bca120aa2c3a60c25e5090551621b0dd82e7b42a8b31994c98038d1545f80f9f6aea840aa0c4661d3061420550621b0dd82e9762a8310d86ec174259541baadce4bea12caa0c4361ba5d9096550621b05d2ec84b2a830dd82e976425954188cc3a60c1ec4aa0ca765025ece3a5507e6bf05f42a0b2a7bf41f88fa2505153dc10dfc6ee2118a9ee0b6ffb77508a54f66d333995c7182a7b3759a2caf38b953dbfeddd4f51cc0a38c614e61d14e6050d6309f4ce8a730286b35d9969bc3a714319aeccb3f69d38a18c183e89e2ce604fc60ba658f1c72f27e310d00a7683b013ed88c9ca3b49d7c9f6c5e40c9d80a364fb62ea778ebe51b27db1653b678e27e13d58a68163c593f09eae086fe26eced04f26fa375138a998274b7d5a689c54cc13a5ba8d344e2a6609d2d5e69a272932c4e9623305d394996274b571a6a8053e893a5886c184029f449d2c4660ba728ed24e9623305d32c769274b1193949963b493a582e9ca4cb1da49d2c4661d1f4ced24e9621b0dd330768274b10d8308053b413a5886c183e89da09d2c434029f44ed04e960c2014fa2768274b0dd81c76839993a599c8053b41ccc9d2c0e4029da0e664e9668b2bd394730274b10d83080539813a598ecaf3e99cc09d2c4360c1f44e604e9621a014fa2730274b06100a7d139813a59a29ca3b49cc09d2c3a3e99da4e604e96689f44ed2730274b10d83076839813a595e8053b41cc09d2c434029da0e604e960c2014ed0730274b2bcfa676839813a58867d33b41cc09d2c433e89da0e604e960c1f44ed0730274a014fa276839813a588cc174e51cbc9d2df46ea2714e5e4e96fa375133072f274b7d138a99839793a5ba89c54cc1cbc9d2c4660ba658e5e4e9623272932c72f274b05d39499639793a599ccae4029cbc9d2c4660b9da4e5e4e96572728ed272f274b11939476939793a582e9ca3b49cbc9d2cae4cc1da4e5e4e96232660ed272f274b11932c76939793a582e9963b49cbc9d29ca4cb1da4e5e4e961bb038ed072f274b75133076839793a586e9983b41cbc9d2cce4cb1da0e5e4e96672014ed072f274b03900a76839793a586ec0e3999cbc9d2cce4029ccce5e4e96072014e6672f274b338ed073339793a586e7683999cbc9d2c0e3b41ccce5e4e94029da0e6672f274b0dd81c6d134e13a58c27d339814349d2c5f4cc1cbca1a4e9666b2b0f8a76d27431018687ee3a7139db96d2d4e2263c9c8cc764ea7113184e46e5b4b538898b272372da5a98f4c59391b969c44c7a62c9c8d2d4e2263d3164e4662b278ffe7c7272374db9698b3961391b969c44c59cb09c8cc64e2262ce584e464e9ffcf9472c2723310ffe7c63959391876c1c3f79de09b2ce066a2004e784d86af34d139499626bb11982e9ca4cb135dbaadce4e4a62c9aedd56af27253164d76e5b57939298b26bb571a6a8053e8935d886c184029f449aec4660ba728ed24d76eab73939276926bb11982e9963b4935d88c9ca4cb1da49aec174e52658ed24d76eab73931676926bb75539298b3b4935db9c9c94c59da49aecdd6689f44ed24d766d333932c76826bb10d8308053b4135d9b4c9d4021da09aec4360c1f44ed04d7621a014fa276826bb06100a7d13b4135d874c113b49d149aecd13e89da4e8a4d76089f44ed274526bb0e98309c9398135d886c184029cc09aec4360c1f44e604d7621a014fa273026bb06100a7d1398135d874c113b49cc09aecd14e51da4e604d76eaa724ed273026bb0e9392769398135d9a27d13b49cc09aec113e89da4e604d7621b060ed073026bb10d00a768398135d8308053b41cc09aecda4021da0e604d760c2010ed073026bb368fa2768398135d8867d13b41cc09aec183e89da0e604d74029f44ed073026bb0e9822745398135d9a27d13a29cc09aec113e89d14e604d76689da4e8a73026bb0e8ed2745398135d8227693a29cc09ae7d13b49d14e604d7623305d39472f26bb11982e996397935d88c9ca4cb1cbc9aec174e52658e5e4d761bb05d00872f26bb11982e769397935d88c9ca3b49cbc9aec174e51da4e5e4d766ea724ed272f26bb05d392769397935d9ba9963b49cbc9aec464cb1da4e5e4d760ba658ed272f26ba72932c769397935d99c9963b41cbc9aecce4029da0e5e4d761ba010ed072f26bb0e98226ae34c935d89c7d139814309aec4c4cb1cbca184d762330e98304e926bb10d86ec17274935dabcd344e513a49aec4660c27289d24d7623305d3944e926bb579a68996274935d88cc174cb13a49aec4360ba6589d24d76af272932c4e926bb4d1394996274935d88c9ca4cb13a49aec174e526589d24d76ae34d500a4e926bb10d830805274935d886c1740293a49aed5c69a9f449d24d76233060fa24e926bb10d8307d1274935dab88053e893a49aed354029f449d24d7621a014fa24e926bb06100a7d1274935d88cc3a3b493a49aec4660b9da49d24d7668a728ed24e926bb119394769274935d82e9ca3b493a49aec464cb1da49d24d760ba658ed24e926ba72932c769274935d9a27d13b493a49aec463e89da49d24d7621b0dced04e926bb10d830768274935d99c9963b413a49aec434cb1da09d24d76672014ed04e926bb10d00a768274935d8308053b413a49aec433e89da09d24d760c1f44ed04e926ba014fa2768274935d886c1839813a49aec3a60c1cc09d24d7668a728e604e926bb061394730274935d88680539813a49aec184029cc09d24d76689f44e604e926bb10cfa2730274935d8307d139813a49ae8053e89cc09d24d76689da4e604e926bb0e8ed2730274935d39476939813a49ae7d13b49cc09d24d76219da0e604e926bb060ed0730274935d00a76839813a49ae7d13b41cc09d24d7623305ce5e4e926bb0dd82e72f274935d88c9ca39793a49aec174e51cbc9d24d76672658e5e4e926bb11932c72f274935d82e99639793a49ae9ca4cb1cbc9d24d76672014e5e4e926bb05d00a72f274935d88c76939793a49aec173b49cbc9d24d74e51da4e5e4e926ba658ed272f274935d99c76839793a49aec373b41cbc9d24d74cb1da0e5e4e926ba014ed072f274935d9a4cb34f39de09a8cd26599fc0ef04d462e2728ed24e926a315900a76827493518a29943b41ccc9a6c514021da0e664d362ba724ed24d7269b14500876826b934dbead324e2a6849a0df569927153184d0663b27538898c26837d5a649a14c61341bea9c54d0a6309a0d324e2a6853184d0662b278ffe7c726832890007c73a09341beadd64e29d009a0df54e2a630e804d06502715318740268331cfb87c73a0134198ec9d4e213909a0cc764ea6309c84d0663a7113184e4268327538898c272134198ac9e3ff93909a0cc564f1f1c9c84d06629ffcf8e4e42683278ffe7c72721341860c115fa1d1499cc256073018e664cb6fab759b729c526537d5b72d324e29329bead324e2a684994df56eb36e4e804ca61db07139274026537d5bac9c53a01329beadb94e29d00994dd66dca714e804ca663b1fcfb874026530ed8387dc3a01329820bf23ee1d00994dea6e9b72d3164c96f5372da5a98b264b72da5a98f4c59325bd4dd36e59cb0992c4061a2660e584c96f5374d31672c264b7a9b9698b3961325ba6dcb4c59cb0992cb764e9f28e584c962030d0f9472c264b09981e7ca3961325892c3d3da9c68974c3660a9ec0e3a4b962330e983097925c310d86ec174bb12e198cca04bca5d8970c4361ba5e52ec4b8621b0612f297625c30e98309794bb12e1886c3760b9ed0970c4661d3060f624b862330e8f687b125c311982e7b43d892e186ec173da1ec4970c4361bb05ce304b8621b0dd2ec71825c310d82e97638c12e186ec174bb1c60970c4361b9ed0e304b8621b05cf6871825c30dd82e7b438c12e1874c113da1c60970c4661d3060e2e4b862330e92f271725c311983097938b92e1874c184bc9c5c970c4661d1ec4e2e4b86233060f6271725c30e98307b138b92e186ec0e3d89c5c970c376071da0e6645261bb038da269c229310d8306d134c914988cc173691a608a4c376071b44d3045261bb038d3869822930dcda269c34c114981c6d134e1a608a4c3a6089d14e6044061d3044da46ae22030e98226d234c9101886c183689a64880c3a6089ab8d3244061d1b48d5c6992203044da46ae34c910188cc173691a60880c4661d30608a4440621b0dd82e45222031198746d2229110188cc173691148880c4361b9b448a4440621b060da2452220310d8306992291101874c1834c9148880c3a3691a648a44406219b44d324522203060da2699229110188cc1734c1148880c3760b9a608a44406231b48d30452220305cda4698229110186e6d134c1148880c30608afd0d5c437612b03980c69c21a310d86ec17340908588cc3a60c1a00842c3a60c1bdc8ca3ee61d3060d324651f7305cdee6982328fb98b46f7232911c7dcc463759b248c83ed61a1afcd6e47a1ef3140d9247b2320f798686b723d118c7bcc4b35f91e88b63de62591e88c645b1ef305cde86e82328f1d886c373689190788c4361b9b208c83c46231b48d904641e2313cd9047b2320f118706df2331124780c3535c11e88c63be624b0f4d4a4411ddb7d1ba89c54cc0ed9ba6dcb4e4a62c76cdf56e5a7153163b666d32bd0087d31db310d8308053e88ed986ec0e3689a7076cc0e6031b44d383b6621b060da26991db30dd81c6d134c0ed986ec0e34e1a6076cc373689a70d303b66071b44d386981db3119874c182290ed9886c37368914876cc4360c1b448a43b661bb038da24521db30dd81c69c2290ed986e6d134e114876cc0e3689a708a43b6621b060d324521db30e98306992290ed98866d134c914876cc183689a648a43b661bb038d304521db30dcda26982290ed981c6d134c114876cc3734e1a608a43b66071a70d304521db1b44d386982290ed988cc3a60c110076cc4361b9b448803b6621b060da24401db310d8306992200ed9874c1834c910076cc433689a648803b660c1b44d324401db30dcda26982200ed998ec9d229110076cc4661d11488803b6621b0dc8a44401db31198304522200ed9886c18229110076cc3a60c11488803b66219b448a44401db30dcda24522200ed98306d1229110076cc4334c91488803b661d1a648a44401db3060d324522200ed8da2699229110076cc4634c11488803b661b9a608a44401db1b44d304522200ed98ac6d122910f476cc4061a1adc8a03b561b3054dac4511d4b0ecdc26c22248e998c46c2242912474cc3b37091988923a663112148cc4491d33150de84652238e99876c1c3709108746df56eb27153303a26eab73939298b1d137d5b969c54c58e899b4caf4021f4c744c4360c2014fa23a261d3044da46ae1d130e98226d234c8e89886c183689a64744c3a6089ab8d323a26183044d5c6991d130e8da46ae34c8e898226d23571a64744c4361bb05c8a43a2621b0dcda24521d1310d8306d12290e89886c1834c9148744c3a60c1a648a43a261d1b48d324521d1310cda26992290e898306d134c9148744c4361bb05c8803a261d3044da44401d1310d86e6d12200e89886c183689100744c3a6089ab88803a261d1b48d5c4401d13044da46ae2200e89886c1834c9100744c3a60c1a648803a261d3044d324401d130e8da46992200e898226d234c9100744c433689a648803a260c1b44d324401d130e8d5c6992200e898226ae34c91007446d23571a648803a26271a648ea4401d1331d93a4522200e89886c372291100744c4360c11488803a261d30608a44401d1310d82e4522200e8986ec172291100744c3a36911488803a260b9b488a44401d1310cda24522200e8986e6d12291100744c1836891488803a26219a648a44401d130e8d324522200e8983069922911007446d234c91488803a23689a648a44401d1334595e9ca1db0e89874c184e48ed8744df56e5a71476c3a2621b0dd3303b61d137d538a9981db0e899b4cce4cb0ed8744df56e5a62c76c3a26e5a7253163b61d137d538a98b1db0e89b969c54c58ed8744c4360c201476c3a266d32bd0083b61d1336993a8041db0e899b4caf3e98ed8744cc76579f4c76c3a266d2010fa63b61d132bd0087d31db0e89886c183e88ed8744c434029f4476c3a260c2014fa23b61d1310d86e6d11db0e89886c183688ed8744c436031b4476c3a2621b060d323b61d130e98306991db0e89860c1834c8ed8744c433689a6476c3a260c1b44d323b61d1331d93a4521db0e89886c372290ed8744c4360c114876c3a261d30608a43b61d1310cda24521db0e8986e6d12290ed8744c18368914876c3a26219a648a43b61d130e8d324521db0e898306992290ed87446d134c914876c3a2663b2748803b61d1310d86e4401db0e89886c182200ed8744c3a60c110076c3a26219b448803b61d130dcda24401db0e898306d12200ed8744c4334c910076c3a261d1a648803b61d13060d324401db0e88da26992200ed8744cc7229110076c3a264e91488803b61d1310c8a44401db0e898744522200ed8744c37229110076c3a260c11488803b61d11b448a44401db0e88d324522200ed8744c30608afd0d5c39c608afd0da46ae1ce30c1822bf421b8e71860c1135710dc738c305fa1ab886e39c608afd0d5c4371ce31197ce6d221b0e7184ac0e6031a70736c256071a70d3039b610b05cd304351cdb09581cc0621a0e6d84ac0e34e10d0736c256031a7086839b6073018d384341cdb11982e7b43d88e29892c3d341908c714c2f6079a0c84638a61b3054d0c4221c530418126862110e2986ec1737a1194452c1837a1a648ca22961bb05cd30465114b150de846522388a58866e83641190450c4f36411ec8c821962691e88c645b10cb060dee6eb232880988cc3a36911903fec4661d1b248c81ff6219b44d924640ffb140d9247b23207fd87a6c235292143fac6236112148921fd60c1bd0d324650fdb0ecdc246622487ed8a86f4232911c3f6c433689b248c81f96281b248f64640fcb0d0d6e47a23187e586c6d635f916c3f0c4b35f91e88b61f86309ab8d324760f9337595c9c94cc07c5c16ddc4e5a65c3e2c4660ba72932c1f1623305cda46980f8b10d86ec1722907c588cc3a36911483e2c4660b9b488a41f161d1b48d324520f8b11982e69822907c586ec1734c11483e2c463691a608a41f160b9b48d304520f8b0d982a6d622887c5892c3d35291043e2c4361bb05c8801f162330e8da44400f8b11982e6d222007c58746d234c91003e2c4660b9a608801f161bb05cd304400f8b118da469822007c582e6d234c11003e2c4661d11488801f1621b0dc8a44400f8b11982e45222007c5886c1722911003e2c3760b91488801f16231b488a44400f8b0e8da445222007c582e6d222911003e2c4334c91488801f161d1a648a44400f89b48d3245222007c588c69822911003e2c3734c11488801f160b9a608a44400f89b48d3045222007c4c7e60e22911003e2c5c369114887a1f132018306483120f8b18090a46622487858b46f7232911c3c2cdd65727253301dd705b7713969970eeb11982e9ca4cb077588cc173691a603bac4661d30608a41dd62330e8da44520eeb11982e6d2229077588cc1734c11483bac3760b9a608a41dd6231b48d304520eeb05cda4698229077586e6d134c11483bac3660a9b588a21dd624b0f4d4a4410eeb119874c18220077588cc3a36911003bac4660b9b488801dd623305cd304400eeb0dd82e698220077588c6d234c11003bac173691a608801dd61b9b44d304400eeb130d30475220077588cc3a22911003bac4660c11488801dd61d30608a44400eeb11982e452220077586ec1722911003bac4636911488801dd61d1b488a44400eeb05cda4452220077586e6d122911003bac1836891488801dd6231a608a44400eeb0dcd30452220077582e69822911003ba6d234c11488801dd3689a608a44400ee98fcc1c4522200774c8060c1920c483bae0b6ee272c3e21dd623305d3941f10eeb37595c9c90f887759bacae4cc07c43bacdd4e4a6603e21dd65727253301f10eeb82dbb89970f88775c169cb4cb87c43baddc4e5a65c3e21dd623305d32c1f10eeb1193949960f8877582e9ca4cb07c43bacce65720143e21dd61bb05d0081f10eeb3819a88010f88775892c3d40007c43bac4661d1f4c3e21dd624a000fa61f10eeb3759a27d10f8877586cc153e307c43bac154021f183e21dd666b2b0f8a1f10eeb0d982a6d60f8877588cc3a36907c43bac4660b9b483e21dd624b0f4d4a1f10eeb118da46a50f8877588cc1734c07c43bac3760b9a603e21dd60b9b58d301f10eeb118da46980f8877582e6d234c07c43bac4661d11483e21dd623305c8a41f10eeb0dd82e4520f8877588c6d222907c43bac3a36911483e21dd60b9b488a41f10eeb118d304520f8877586e69822907c43bac1734c11483e21dd3691a608a41f10ee98fcc1c4520f8877586cc1522887c43bac3636b11443e21dd60a9b588a21f10eeb12587a4410f887758926a522087c43bac3d35291043e21dd62330e88801f10eeb11982e4400f8877586ec1722007c43bac4636911003e21dd61d1b488801f10eeb05cda44400f8877588c69822007c43bac3734c11003e21dd60b9a608801f10ee9b48d304400f88774c7e60e22007c43bac4622911003e21dd61d11488801f10eeb0dc8a44400f8877582e45222007c43ba6d222911003e21dd34c11488801f10ee98fc8a44400f88774c1c45222007c43bac4961e8c903e21dd31d98386481f10ee9900c183240f8877586cc1518907c43ba6403060c483e21dd31f98046241f10ee99006483120f88774c1832418907c43bac513689a708781dc
def fives6 : List (List Nat) := nseq 0 5 2599 seqfives6
def v6_0 := nseq 0 5 194 seqfives6
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_6_0 : net6.part 0 924 = v6_0 := by apply Net.fastBack; decide +kernel
def v6_1 := nseq 970 5 288 seqfives6
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_6_1 : net6.part 924 308 = v6_1 := by apply Net.fastBack; decide +kernel
def v6_2 := nseq 2410 5 357 seqfives6
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_6_2 : net6.part 1232 149 = v6_2 := by apply Net.fastBack; decide +kernel
def v6_3 := nseq 4195 5 713 seqfives6
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_6_3 : net6.part 1381 89 = v6_3 := by apply Net.fastBack; decide +kernel
def v6_4 := nseq 7760 5 191 seqfives6
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_6_4 : net6.part 1470 702 = v6_4 := by apply Net.fastBack; decide +kernel
def v6_5 := nseq 8715 5 343 seqfives6
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_6_5 : net6.part 2172 256 = v6_5 := by apply Net.fastBack; decide +kernel
def v6_6 := nseq 10430 5 273 seqfives6
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_6_6 : net6.part 2428 315 = v6_6 := by apply Net.fastBack; decide +kernel
def v6_7 := nseq 11795 5 204 seqfives6
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_6_7 : net6.part 2743 329 = v6_7 := by apply Net.fastBack; decide +kernel
def v6_8 := nseq 12815 5 36 seqfives6
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_6_8 : net6.part 3072 2213 = v6_8 := by apply Net.fastBack; decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem all5_6 : net6.five = fives6 := by
  rw [Net.part_def]
  exact Eq.trans (Net.bind five_6_0 (Net.bind five_6_1 (Net.bind five_6_2 (Net.bind five_6_3 (Net.bind five_6_4 (Net.bind five_6_5 (Net.bind five_6_6 (Net.bind five_6_7 (five_6_8))))))))) (show v6_0 ++ (v6_1 ++ (v6_2 ++ (v6_3 ++ (v6_4 ++ (v6_5 ++ (v6_6 ++ (v6_7 ++ (v6_8)))))))) = fives6 by decide +kernel)
def l6chunk0p5 : List Nat := net6.pack5 (nseq 0 5 20 seqfives6)
def l6chunk1p5 : List Nat := net6.pack5 (nseq 100 5 20 seqfives6)
def l6chunk2p5 : List Nat := net6.pack5 (nseq 200 5 20 seqfives6)
def l6chunk3p5 : List Nat := net6.pack5 (nseq 300 5 20 seqfives6)
def l6chunk4p5 : List Nat := net6.pack5 (nseq 400 5 20 seqfives6)
def l6chunk5p5 : List Nat := net6.pack5 (nseq 500 5 20 seqfives6)
def l6chunk6p5 : List Nat := net6.pack5 (nseq 600 5 20 seqfives6)
def l6chunk7p5 : List Nat := net6.pack5 (nseq 700 5 20 seqfives6)
def l6chunk8p5 : List Nat := net6.pack5 (nseq 800 5 20 seqfives6)
def l6chunk9p5 : List Nat := net6.pack5 (nseq 900 5 20 seqfives6)
def l6chunk10p5 : List Nat := net6.pack5 (nseq 1000 5 20 seqfives6)
def l6chunk11p5 : List Nat := net6.pack5 (nseq 1100 5 20 seqfives6)
def l6chunk12p5 : List Nat := net6.pack5 (nseq 1200 5 20 seqfives6)
def l6chunk13p5 : List Nat := net6.pack5 (nseq 1300 5 20 seqfives6)
def l6chunk14p5 : List Nat := net6.pack5 (nseq 1400 5 20 seqfives6)
def l6chunk15p5 : List Nat := net6.pack5 (nseq 1500 5 20 seqfives6)
def l6chunk16p5 : List Nat := net6.pack5 (nseq 1600 5 20 seqfives6)
def l6chunk17p5 : List Nat := net6.pack5 (nseq 1700 5 20 seqfives6)
def l6chunk18p5 : List Nat := net6.pack5 (nseq 1800 5 20 seqfives6)
def l6chunk19p5 : List Nat := net6.pack5 (nseq 1900 5 20 seqfives6)
def l6chunk20p5 : List Nat := net6.pack5 (nseq 2000 5 20 seqfives6)
def l6chunk21p5 : List Nat := net6.pack5 (nseq 2100 5 20 seqfives6)
def l6chunk22p5 : List Nat := net6.pack5 (nseq 2200 5 20 seqfives6)
def l6chunk23p5 : List Nat := net6.pack5 (nseq 2300 5 20 seqfives6)
def l6chunk24p5 : List Nat := net6.pack5 (nseq 2400 5 20 seqfives6)
def l6chunk25p5 : List Nat := net6.pack5 (nseq 2500 5 20 seqfives6)
def l6chunk26p5 : List Nat := net6.pack5 (nseq 2600 5 20 seqfives6)
def l6chunk27p5 : List Nat := net6.pack5 (nseq 2700 5 20 seqfives6)
def l6chunk28p5 : List Nat := net6.pack5 (nseq 2800 5 20 seqfives6)
def l6chunk29p5 : List Nat := net6.pack5 (nseq 2900 5 20 seqfives6)
def l6chunk30p5 : List Nat := net6.pack5 (nseq 3000 5 20 seqfives6)
def l6chunk31p5 : List Nat := net6.pack5 (nseq 3100 5 20 seqfives6)
def l6chunk32p5 : List Nat := net6.pack5 (nseq 3200 5 20 seqfives6)
def l6chunk33p5 : List Nat := net6.pack5 (nseq 3300 5 20 seqfives6)
def l6chunk34p5 : List Nat := net6.pack5 (nseq 3400 5 20 seqfives6)
def l6chunk35p5 : List Nat := net6.pack5 (nseq 3500 5 20 seqfives6)
def l6chunk36p5 : List Nat := net6.pack5 (nseq 3600 5 20 seqfives6)
def l6chunk37p5 : List Nat := net6.pack5 (nseq 3700 5 20 seqfives6)
def l6chunk38p5 : List Nat := net6.pack5 (nseq 3800 5 20 seqfives6)
def l6chunk39p5 : List Nat := net6.pack5 (nseq 3900 5 20 seqfives6)
def l6chunk40p5 : List Nat := net6.pack5 (nseq 4000 5 20 seqfives6)
def l6chunk41p5 : List Nat := net6.pack5 (nseq 4100 5 20 seqfives6)
def l6chunk42p5 : List Nat := net6.pack5 (nseq 4200 5 20 seqfives6)
def l6chunk43p5 : List Nat := net6.pack5 (nseq 4300 5 20 seqfives6)
def l6chunk44p5 : List Nat := net6.pack5 (nseq 4400 5 20 seqfives6)
def l6chunk45p5 : List Nat := net6.pack5 (nseq 4500 5 20 seqfives6)
def l6chunk46p5 : List Nat := net6.pack5 (nseq 4600 5 20 seqfives6)
def l6chunk47p5 : List Nat := net6.pack5 (nseq 4700 5 20 seqfives6)
def l6chunk48p5 : List Nat := net6.pack5 (nseq 4800 5 20 seqfives6)
def l6chunk49p5 : List Nat := net6.pack5 (nseq 4900 5 20 seqfives6)
def l6chunk50p5 : List Nat := net6.pack5 (nseq 5000 5 20 seqfives6)
def l6chunk51p5 : List Nat := net6.pack5 (nseq 5100 5 20 seqfives6)
def l6chunk52p5 : List Nat := net6.pack5 (nseq 5200 5 20 seqfives6)
def l6chunk53p5 : List Nat := net6.pack5 (nseq 5300 5 20 seqfives6)
def l6chunk54p5 : List Nat := net6.pack5 (nseq 5400 5 20 seqfives6)
def l6chunk55p5 : List Nat := net6.pack5 (nseq 5500 5 20 seqfives6)
def l6chunk56p5 : List Nat := net6.pack5 (nseq 5600 5 20 seqfives6)
def l6chunk57p5 : List Nat := net6.pack5 (nseq 5700 5 20 seqfives6)
def l6chunk58p5 : List Nat := net6.pack5 (nseq 5800 5 20 seqfives6)
def l6chunk59p5 : List Nat := net6.pack5 (nseq 5900 5 20 seqfives6)
def l6chunk60p5 : List Nat := net6.pack5 (nseq 6000 5 20 seqfives6)
def l6chunk61p5 : List Nat := net6.pack5 (nseq 6100 5 20 seqfives6)
def l6chunk62p5 : List Nat := net6.pack5 (nseq 6200 5 20 seqfives6)
def l6chunk63p5 : List Nat := net6.pack5 (nseq 6300 5 20 seqfives6)
def l6chunk64p5 : List Nat := net6.pack5 (nseq 6400 5 20 seqfives6)
def l6chunk65p5 : List Nat := net6.pack5 (nseq 6500 5 20 seqfives6)
def l6chunk66p5 : List Nat := net6.pack5 (nseq 6600 5 20 seqfives6)
def l6chunk67p5 : List Nat := net6.pack5 (nseq 6700 5 20 seqfives6)
def l6chunk68p5 : List Nat := net6.pack5 (nseq 6800 5 20 seqfives6)
def l6chunk69p5 : List Nat := net6.pack5 (nseq 6900 5 20 seqfives6)
def l6chunk70p5 : List Nat := net6.pack5 (nseq 7000 5 20 seqfives6)
def l6chunk71p5 : List Nat := net6.pack5 (nseq 7100 5 20 seqfives6)
def l6chunk72p5 : List Nat := net6.pack5 (nseq 7200 5 20 seqfives6)
def l6chunk73p5 : List Nat := net6.pack5 (nseq 7300 5 20 seqfives6)
def l6chunk74p5 : List Nat := net6.pack5 (nseq 7400 5 20 seqfives6)
def l6chunk75p5 : List Nat := net6.pack5 (nseq 7500 5 20 seqfives6)
def l6chunk76p5 : List Nat := net6.pack5 (nseq 7600 5 20 seqfives6)
def l6chunk77p5 : List Nat := net6.pack5 (nseq 7700 5 20 seqfives6)
def l6chunk78p5 : List Nat := net6.pack5 (nseq 7800 5 20 seqfives6)
def l6chunk79p5 : List Nat := net6.pack5 (nseq 7900 5 20 seqfives6)
def l6chunk80p5 : List Nat := net6.pack5 (nseq 8000 5 20 seqfives6)
def l6chunk81p5 : List Nat := net6.pack5 (nseq 8100 5 20 seqfives6)
def l6chunk82p5 : List Nat := net6.pack5 (nseq 8200 5 20 seqfives6)
def l6chunk83p5 : List Nat := net6.pack5 (nseq 8300 5 20 seqfives6)
def l6chunk84p5 : List Nat := net6.pack5 (nseq 8400 5 20 seqfives6)
def l6chunk85p5 : List Nat := net6.pack5 (nseq 8500 5 20 seqfives6)
def l6chunk86p5 : List Nat := net6.pack5 (nseq 8600 5 20 seqfives6)
def l6chunk87p5 : List Nat := net6.pack5 (nseq 8700 5 20 seqfives6)
def l6chunk88p5 : List Nat := net6.pack5 (nseq 8800 5 20 seqfives6)
def l6chunk89p5 : List Nat := net6.pack5 (nseq 8900 5 20 seqfives6)
def l6chunk90p5 : List Nat := net6.pack5 (nseq 9000 5 20 seqfives6)
def l6chunk91p5 : List Nat := net6.pack5 (nseq 9100 5 20 seqfives6)
def l6chunk92p5 : List Nat := net6.pack5 (nseq 9200 5 20 seqfives6)
def l6chunk93p5 : List Nat := net6.pack5 (nseq 9300 5 20 seqfives6)
def l6chunk94p5 : List Nat := net6.pack5 (nseq 9400 5 20 seqfives6)
def l6chunk95p5 : List Nat := net6.pack5 (nseq 9500 5 20 seqfives6)
def l6chunk96p5 : List Nat := net6.pack5 (nseq 9600 5 20 seqfives6)
def l6chunk97p5 : List Nat := net6.pack5 (nseq 9700 5 20 seqfives6)
def l6chunk98p5 : List Nat := net6.pack5 (nseq 9800 5 20 seqfives6)
def l6chunk99p5 : List Nat := net6.pack5 (nseq 9900 5 20 seqfives6)
def l6chunk100p5 : List Nat := net6.pack5 (nseq 10000 5 20 seqfives6)
def l6chunk101p5 : List Nat := net6.pack5 (nseq 10100 5 20 seqfives6)
def l6chunk102p5 : List Nat := net6.pack5 (nseq 10200 5 20 seqfives6)
def l6chunk103p5 : List Nat := net6.pack5 (nseq 10300 5 20 seqfives6)
def l6chunk104p5 : List Nat := net6.pack5 (nseq 10400 5 20 seqfives6)
def l6chunk105p5 : List Nat := net6.pack5 (nseq 10500 5 20 seqfives6)
def l6chunk106p5 : List Nat := net6.pack5 (nseq 10600 5 20 seqfives6)
def l6chunk107p5 : List Nat := net6.pack5 (nseq 10700 5 20 seqfives6)
def l6chunk108p5 : List Nat := net6.pack5 (nseq 10800 5 20 seqfives6)
def l6chunk109p5 : List Nat := net6.pack5 (nseq 10900 5 20 seqfives6)
def l6chunk110p5 : List Nat := net6.pack5 (nseq 11000 5 20 seqfives6)
def l6chunk111p5 : List Nat := net6.pack5 (nseq 11100 5 20 seqfives6)
def l6chunk112p5 : List Nat := net6.pack5 (nseq 11200 5 20 seqfives6)
def l6chunk113p5 : List Nat := net6.pack5 (nseq 11300 5 20 seqfives6)
def l6chunk114p5 : List Nat := net6.pack5 (nseq 11400 5 20 seqfives6)
def l6chunk115p5 : List Nat := net6.pack5 (nseq 11500 5 20 seqfives6)
def l6chunk116p5 : List Nat := net6.pack5 (nseq 11600 5 20 seqfives6)
def l6chunk117p5 : List Nat := net6.pack5 (nseq 11700 5 20 seqfives6)
def l6chunk118p5 : List Nat := net6.pack5 (nseq 11800 5 20 seqfives6)
def l6chunk119p5 : List Nat := net6.pack5 (nseq 11900 5 20 seqfives6)
def l6chunk120p5 : List Nat := net6.pack5 (nseq 12000 5 20 seqfives6)
def l6chunk121p5 : List Nat := net6.pack5 (nseq 12100 5 20 seqfives6)
def l6chunk122p5 : List Nat := net6.pack5 (nseq 12200 5 20 seqfives6)
def l6chunk123p5 : List Nat := net6.pack5 (nseq 12300 5 20 seqfives6)
def l6chunk124p5 : List Nat := net6.pack5 (nseq 12400 5 20 seqfives6)
def l6chunk125p5 : List Nat := net6.pack5 (nseq 12500 5 20 seqfives6)
def l6chunk126p5 : List Nat := net6.pack5 (nseq 12600 5 20 seqfives6)
def l6chunk127p5 : List Nat := net6.pack5 (nseq 12700 5 20 seqfives6)
def l6chunk128p5 : List Nat := net6.pack5 (nseq 12800 5 20 seqfives6)
def l6chunk129p5 : List Nat := net6.pack5 (nseq 12900 5 19 seqfives6)
def layer6 : List Nat := [l6chunk0p5,l6chunk1p5,l6chunk2p5,l6chunk3p5,l6chunk4p5,l6chunk5p5,l6chunk6p5,l6chunk7p5,l6chunk8p5,l6chunk9p5,l6chunk10p5,l6chunk11p5,l6chunk12p5,l6chunk13p5,l6chunk14p5,l6chunk15p5,l6chunk16p5,l6chunk17p5,l6chunk18p5,l6chunk19p5,l6chunk20p5,l6chunk21p5,l6chunk22p5,l6chunk23p5,l6chunk24p5,l6chunk25p5,l6chunk26p5,l6chunk27p5,l6chunk28p5,l6chunk29p5,l6chunk30p5,l6chunk31p5,l6chunk32p5,l6chunk33p5,l6chunk34p5,l6chunk35p5,l6chunk36p5,l6chunk37p5,l6chunk38p5,l6chunk39p5,l6chunk40p5,l6chunk41p5,l6chunk42p5,l6chunk43p5,l6chunk44p5,l6chunk45p5,l6chunk46p5,l6chunk47p5,l6chunk48p5,l6chunk49p5,l6chunk50p5,l6chunk51p5,l6chunk52p5,l6chunk53p5,l6chunk54p5,l6chunk55p5,l6chunk56p5,l6chunk57p5,l6chunk58p5,l6chunk59p5,l6chunk60p5,l6chunk61p5,l6chunk62p5,l6chunk63p5,l6chunk64p5,l6chunk65p5,l6chunk66p5,l6chunk67p5,l6chunk68p5,l6chunk69p5,l6chunk70p5,l6chunk71p5,l6chunk72p5,l6chunk73p5,l6chunk74p5,l6chunk75p5,l6chunk76p5,l6chunk77p5,l6chunk78p5,l6chunk79p5,l6chunk80p5,l6chunk81p5,l6chunk82p5,l6chunk83p5,l6chunk84p5,l6chunk85p5,l6chunk86p5,l6chunk87p5,l6chunk88p5,l6chunk89p5,l6chunk90p5,l6chunk91p5,l6chunk92p5,l6chunk93p5,l6chunk94p5,l6chunk95p5,l6chunk96p5,l6chunk97p5,l6chunk98p5,l6chunk99p5,l6chunk100p5,l6chunk101p5,l6chunk102p5,l6chunk103p5,l6chunk104p5,l6chunk105p5,l6chunk106p5,l6chunk107p5,l6chunk108p5,l6chunk109p5,l6chunk110p5,l6chunk111p5,l6chunk112p5,l6chunk113p5,l6chunk114p5,l6chunk115p5,l6chunk116p5,l6chunk117p5,l6chunk118p5,l6chunk119p5,l6chunk120p5,l6chunk121p5,l6chunk122p5,l6chunk123p5,l6chunk124p5,l6chunk125p5,l6chunk126p5,l6chunk127p5,l6chunk128p5,l6chunk129p5].flatten
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem matches6 : net6.pack5 fives6 = layer6 := by
  have hsplit : fives6 = [nseq 0 5 20 seqfives6,nseq 100 5 20 seqfives6,nseq 200 5 20 seqfives6,nseq 300 5 20 seqfives6,nseq 400 5 20 seqfives6,nseq 500 5 20 seqfives6,nseq 600 5 20 seqfives6,nseq 700 5 20 seqfives6,nseq 800 5 20 seqfives6,nseq 900 5 20 seqfives6,nseq 1000 5 20 seqfives6,nseq 1100 5 20 seqfives6,nseq 1200 5 20 seqfives6,nseq 1300 5 20 seqfives6,nseq 1400 5 20 seqfives6,nseq 1500 5 20 seqfives6,nseq 1600 5 20 seqfives6,nseq 1700 5 20 seqfives6,nseq 1800 5 20 seqfives6,nseq 1900 5 20 seqfives6,nseq 2000 5 20 seqfives6,nseq 2100 5 20 seqfives6,nseq 2200 5 20 seqfives6,nseq 2300 5 20 seqfives6,nseq 2400 5 20 seqfives6,nseq 2500 5 20 seqfives6,nseq 2600 5 20 seqfives6,nseq 2700 5 20 seqfives6,nseq 2800 5 20 seqfives6,nseq 2900 5 20 seqfives6,nseq 3000 5 20 seqfives6,nseq 3100 5 20 seqfives6,nseq 3200 5 20 seqfives6,nseq 3300 5 20 seqfives6,nseq 3400 5 20 seqfives6,nseq 3500 5 20 seqfives6,nseq 3600 5 20 seqfives6,nseq 3700 5 20 seqfives6,nseq 3800 5 20 seqfives6,nseq 3900 5 20 seqfives6,nseq 4000 5 20 seqfives6,nseq 4100 5 20 seqfives6,nseq 4200 5 20 seqfives6,nseq 4300 5 20 seqfives6,nseq 4400 5 20 seqfives6,nseq 4500 5 20 seqfives6,nseq 4600 5 20 seqfives6,nseq 4700 5 20 seqfives6,nseq 4800 5 20 seqfives6,nseq 4900 5 20 seqfives6,nseq 5000 5 20 seqfives6,nseq 5100 5 20 seqfives6,nseq 5200 5 20 seqfives6,nseq 5300 5 20 seqfives6,nseq 5400 5 20 seqfives6,nseq 5500 5 20 seqfives6,nseq 5600 5 20 seqfives6,nseq 5700 5 20 seqfives6,nseq 5800 5 20 seqfives6,nseq 5900 5 20 seqfives6,nseq 6000 5 20 seqfives6,nseq 6100 5 20 seqfives6,nseq 6200 5 20 seqfives6,nseq 6300 5 20 seqfives6,nseq 6400 5 20 seqfives6,nseq 6500 5 20 seqfives6,nseq 6600 5 20 seqfives6,nseq 6700 5 20 seqfives6,nseq 6800 5 20 seqfives6,nseq 6900 5 20 seqfives6,nseq 7000 5 20 seqfives6,nseq 7100 5 20 seqfives6,nseq 7200 5 20 seqfives6,nseq 7300 5 20 seqfives6,nseq 7400 5 20 seqfives6,nseq 7500 5 20 seqfives6,nseq 7600 5 20 seqfives6,nseq 7700 5 20 seqfives6,nseq 7800 5 20 seqfives6,nseq 7900 5 20 seqfives6,nseq 8000 5 20 seqfives6,nseq 8100 5 20 seqfives6,nseq 8200 5 20 seqfives6,nseq 8300 5 20 seqfives6,nseq 8400 5 20 seqfives6,nseq 8500 5 20 seqfives6,nseq 8600 5 20 seqfives6,nseq 8700 5 20 seqfives6,nseq 8800 5 20 seqfives6,nseq 8900 5 20 seqfives6,nseq 9000 5 20 seqfives6,nseq 9100 5 20 seqfives6,nseq 9200 5 20 seqfives6,nseq 9300 5 20 seqfives6,nseq 9400 5 20 seqfives6,nseq 9500 5 20 seqfives6,nseq 9600 5 20 seqfives6,nseq 9700 5 20 seqfives6,nseq 9800 5 20 seqfives6,nseq 9900 5 20 seqfives6,nseq 10000 5 20 seqfives6,nseq 10100 5 20 seqfives6,nseq 10200 5 20 seqfives6,nseq 10300 5 20 seqfives6,nseq 10400 5 20 seqfives6,nseq 10500 5 20 seqfives6,nseq 10600 5 20 seqfives6,nseq 10700 5 20 seqfives6,nseq 10800 5 20 seqfives6,nseq 10900 5 20 seqfives6,nseq 11000 5 20 seqfives6,nseq 11100 5 20 seqfives6,nseq 11200 5 20 seqfives6,nseq 11300 5 20 seqfives6,nseq 11400 5 20 seqfives6,nseq 11500 5 20 seqfives6,nseq 11600 5 20 seqfives6,nseq 11700 5 20 seqfives6,nseq 11800 5 20 seqfives6,nseq 11900 5 20 seqfives6,nseq 12000 5 20 seqfives6,nseq 12100 5 20 seqfives6,nseq 12200 5 20 seqfives6,nseq 12300 5 20 seqfives6,nseq 12400 5 20 seqfives6,nseq 12500 5 20 seqfives6,nseq 12600 5 20 seqfives6,nseq 12700 5 20 seqfives6,nseq 12800 5 20 seqfives6,nseq 12900 5 19 seqfives6].flatten := by decide +kernel
  rw [hsplit, Net.fl5 net6]
  simp only [layer6, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem verified6 : Certified 6 cards6 net6 fives6 [] layer6 :=
  ⟨good6, lookup6, rises6, enum6, ⟨okCells6,okMasks6,okColors6,okLike6⟩, all5_6, matches6⟩
def groups : List (List Nat) := [layer6]
def layers : List Nat := groups.flatten
end J.Cut.Projected.Batch3
end

section
namespace J.Cut.Projected.Batch3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem all_layers : ∀ d : Fin 7, d = 6 → ∃ C G B S out, out ∈ groups ∧ Certified d.val C G B S out := by
  rintro d rfl
  exact ⟨_,_,_,_,_,List.mem_cons_self,verified6⟩
end J.Cut.Projected.Batch3
end

section
namespace DiffWalk.Fill
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def combo (a b : Nat) : Bool :=
  cell a 0 b 0 && (cell a 2 b 2 && (cell a 1 b 1 &&
    (mono b 1 a 2 && (mono a 0 b 1 && (mono b 0 a 1 &&
      (mono a 1 b 2 && (mono a 0 b 2 && mono b 0 a 2)))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem combo_eq (a b : Nat) : combo a b = pair a b := by
  have h10 : ∀ x y, mono x 1 y 0 = true := by intros; simp [mono]
  have h20 : ∀ x y, mono x 2 y 0 = true := by intros; simp [mono]
  have h21 : ∀ x y, mono x 2 y 1 = true := by intros; simp [mono]
  have t01 : cell a 0 b 1 = mono a 0 b 1 := by simp [cell,h10]
  have t02 : cell a 0 b 2 = mono a 0 b 2 := by simp [cell,h20]
  have t12 : cell a 1 b 2 = mono a 1 b 2 := by simp [cell,h21]
  have t10 : cell a 1 b 0 = mono b 0 a 1 := by simp [cell,h10]
  have t20 : cell a 2 b 0 = mono b 0 a 2 := by simp [cell,h20]
  have t21 : cell a 2 b 1 = mono b 1 a 2 := by simp [cell,h21]
  simp only [combo,pair,t01,t02,t12,t10,t20,t21]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨p,q,r,s,t,u,v,w,y⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨p,t⟩,w⟩,u⟩,r⟩,v⟩,y⟩,s⟩,q⟩
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨p,t⟩,w⟩,u⟩,r⟩,v⟩,y⟩,s⟩,q⟩
    exact ⟨p,q,r,s,t,u,v,w,y⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def evolve (xs : List Nat) (Y : Mat) :=
  Y.flatMap fun ys => ((xs.filter fun a => ys.all (fun b => combo a b)).map fun a => a :: ys)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem evolve_eq (xs : List Nat) (Y : Mat) : evolve xs Y = next xs Y := by
  simp only [evolve,next,combo_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def collect (d : Nat) (xs : List Nat) (hd : options d = xs)
    (p : Plan) (Y : Mat) (h : evolve xs p.data = Y) : Plan :=
  add d xs hd p Y ((evolve_eq xs p.data).symm.trans h)
def ybase : Mat := [[]]
def y15 : Mat := [[190276],[186244],[121732],[190213],[188701],[182149],[117637],[19357],[186118],[184606],[119086],[182086],[117574],[180574],[19294],[115054],[18286]]
def y20 : Mat := [[222532],[218500],[89476],[222469],[221461],[214405],[85381],[19861],[218374],[217366],[86326],[214342],[85318],[213334],[19798],[82294],[17782]]
def y22 : Mat := [[223044],[219012],[122244],[222981],[221469],[214917],[118149],[19869],[218886],[217374],[119094],[214854],[118086],[213342],[19806],[115062],[18294]]
def y23 : Mat := [[223556],[219524],[155012],[223493],[221477],[215429],[150917],[19877],[219398],[217382],[151862],[215366],[150854],[213350],[19814],[147830],[18806]]
def y41 : Mat := [[84365,190276],[51605,190276],[152846,190276],[152342,190276],[148814,186244],[148310,186244],[82790,121732],[50534,121732],[152846,117637],[152342,117637],[84365,184606],[51605,184606]]
def y53 : Mat := [[117133,190276],[152350,190276],[149326,190276],[51046,190276],[149389,186244],[119590,121732],[153358,190213],[51613,188701],[152350,117637],[117070,117637],[115558,117637],[117133,184606],[148318,184606],[51550,184606]]
def y57 : Mat := [[117141,223044],[152862,223044],[149334,223044],[83814,223044],[149397,219012],[120102,122244],[153366,222981],[84381,221469],[152862,118149],[117078,118149],[116070,118149],[117141,217374],[148830,217374],[84318,217374]]
def y73 : Mat := [[84877,222532],[185110,222532],[181582,222532],[50542,222532],[181645,218500],[86830,89476],[185614,222469],[52117,221461],[185110,85381],[84814,85381],[82798,85381],[84877,217366],[181078,217366],[52054,217366]]
def y84 : Mat := [[117645,223044],[185118,223044],[182094,223044],[51054,223044],[182157,219012],[119598,122244],[186126,222981],[52125,221469],[185118,118149],[117582,118149],[115566,118149],[117645,217374],[181086,217374],[52062,217374]]
def y86 : Mat := [[117653,223556],[84893,223556],[186134,223556],[185630,223556],[182102,219524],[181598,219524],[116078,155012],[83822,155012],[186134,150917],[185630,150917],[117653,217382],[84893,217382]]
def y95 : Mat := [[150413,223556],[185126,223556],[182606,223556],[51566,223556],[182669,219524],[152366,155012],[186638,223493],[52133,221477],[185126,150917],[150350,150917],[148334,150917],[150413,217382],[181094,217382],[52070,217382]]
def y104 : Mat := [[222989,223556],[221981,223556],[218894,219524],[217886,219524],[118157,155012],[52637,155012],[214862,215429],[213854,215429],[218894,150917],[217886,150917],[118157,217382],[52637,217382],[115574,151862],[51062,151862]]
def y182 : Mat := [[152862,117645,223044],[117141,185118,223044]]
def y249 : Mat := [[182614,222989,223556],[84334,221981,223556],[182677,217886,219524],[152878,118157,155012]]
def y268 : Mat := [[222532,148814,186244],[222532,50534,121732],[222469,152846,117637],[221461,51605,184606]]
def y269 : Mat := [[222532,149389,186244],[222532,119590,121732],[222469,117070,117637],[221461,51550,184606]]
def y270 : Mat := [[222532,84877,222532],[222532,185110,222532],[222532,181582,222532],[222532,50542,222532],[218500,181645,218500],[89476,86830,89476],[222469,185614,222469],[221461,52117,221461],[85381,185110,85381],[85381,84814,85381],[85381,82798,85381],[217366,84877,217366],[217366,181078,217366],[217366,52054,217366]]
def y280 : Mat := [[223044,117141,223044],[223044,152862,223044],[223044,149334,223044],[223044,83814,223044],[219012,149397,219012],[122244,120102,122244],[222981,153366,222981],[221469,84381,221469],[118149,152862,118149],[118149,117078,118149],[118149,116070,118149],[217374,117141,217374],[217374,148830,217374],[217374,84318,217374]]
def y281 : Mat := [[223044,117645,223044],[223044,185118,223044],[223044,182094,223044],[223044,51054,223044],[219012,182157,219012],[122244,119598,122244],[222981,186126,222981],[221469,52125,221469],[118149,185118,118149],[118149,117582,118149],[118149,115566,118149],[217374,117645,217374],[217374,181086,217374],[217374,52062,217374]]
def y285 : Mat := [[221981,84893,223556],[222989,186134,223556],[217886,181598,219524],[118157,116078,155012]]
def y291 : Mat := [[223556,150413,223556],[223556,185126,223556],[223556,182606,223556],[223556,51566,223556],[219524,182669,219524],[155012,152366,155012],[223493,186638,223493],[221477,52133,221477],[150917,185126,150917],[150917,150350,150917],[150917,148334,150917],[217382,150413,217382],[217382,181094,217382],[217382,52070,217382]]
def y336 : Mat := [[148814,222532,148814,186244],[50534,222532,50534,121732],[152846,222469,152846,117637],[51605,221461,51605,184606]]
def y364 : Mat := [[149389,222532,149389,186244],[119590,222532,119590,121732],[117070,222469,117070,117637],[51550,221461,51550,184606]]
def y375 : Mat := [[152862,152862,117645,223044],[117141,117141,185118,223044]]
def y431 : Mat := [[84877,222532,84877,222532],[185110,222532,84877,222532],[84877,222532,185110,222532],[185110,222532,185110,222532],[181582,222532,181582,222532],[50542,222532,50542,222532],[181645,218500,181645,218500],[86830,89476,86830,89476],[185614,222469,185614,222469],[52117,221461,52117,221461],[185110,85381,185110,85381],[84814,85381,84814,85381],[82798,85381,82798,85381],[84877,217366,84877,217366],[181078,217366,181078,217366],[52054,217366,52054,217366]]
def y445 : Mat := [[186244,222532,148814,186244],[121732,222532,50534,121732],[117637,222469,152846,117637],[184606,221461,51605,184606]]
def y446 : Mat := [[186244,222532,149389,186244],[121732,222532,119590,121732],[117637,222469,117070,117637],[184606,221461,51550,184606]]
def y456 : Mat := [[117645,223044,117645,223044],[185118,223044,117645,223044],[117645,223044,185118,223044],[185118,223044,185118,223044],[182094,223044,182094,223044],[51054,223044,51054,223044],[182157,219012,182157,219012],[119598,122244,119598,122244],[186126,222981,186126,222981],[52125,221469,52125,221469],[185118,118149,185118,118149],[117582,118149,117582,118149],[115566,118149,115566,118149],[117645,217374,117645,217374],[181086,217374,181086,217374],[52062,217374,52062,217374]]
def y463 : Mat := [[84893,221981,84893,223556],[186134,222989,186134,223556],[181598,217886,181598,219524],[116078,118157,116078,155012]]
def y489 : Mat := [[150413,223556,150413,223556],[185126,223556,150413,223556],[150413,223556,185126,223556],[185126,223556,185126,223556],[182606,223556,182606,223556],[51566,223556,51566,223556],[182669,219524,182669,219524],[152366,155012,152366,155012],[186638,223493,186638,223493],[52133,221477,52133,221477],[185126,150917,185126,150917],[150350,150917,150350,150917],[148334,150917,148334,150917],[150413,217382,150413,217382],[181094,217382,181094,217382],[52070,217382,52070,217382]]
def y491 : Mat := [[182614,182614,222989,223556],[84334,84334,221981,223556],[182677,182677,217886,219524],[152878,152878,118157,155012]]
def y521 : Mat := [[223044,223044,117141,223044],[223044,223044,152862,223044],[223044,223044,149334,223044],[223044,223044,83814,223044],[219012,219012,149397,219012],[122244,122244,120102,122244],[222981,222981,153366,222981],[221469,221469,84381,221469],[118149,118149,152862,118149],[118149,118149,117078,118149],[118149,118149,116070,118149],[217374,217374,117141,217374],[217374,217374,148830,217374],[217374,217374,84318,217374]]
def y524 : Mat := [[222989,182614,222989,223556],[221981,84334,221981,223556],[217886,182677,217886,219524],[118157,152878,118157,155012]]
def y586 : Mat := [[148814,148814,222532,148814,186244],[50534,50534,222532,50534,121732],[152846,152846,222469,152846,117637],[51605,51605,221461,51605,184606]]
def y601 : Mat := [[148814,186244,222532,148814,186244],[50534,121732,222532,50534,121732],[152846,117637,222469,152846,117637],[51605,184606,221461,51605,184606]]
def y622 : Mat := [[149389,149389,222532,149389,186244],[119590,119590,222532,119590,121732],[117070,117070,222469,117070,117637],[51550,51550,221461,51550,184606]]
def y635 : Mat := [[149389,186244,222532,149389,186244],[119590,121732,222532,119590,121732],[117070,117637,222469,117070,117637],[51550,184606,221461,51550,184606]]
def y657 : Mat := [[117141,223044,223044,117141,223044],[152862,223044,223044,117141,223044],[117141,223044,223044,152862,223044],[152862,223044,223044,152862,223044],[149334,223044,223044,149334,223044],[83814,223044,223044,83814,223044],[149397,219012,219012,149397,219012],[120102,122244,122244,120102,122244],[153366,222981,222981,153366,222981],[84381,221469,221469,84381,221469],[152862,118149,118149,152862,118149],[117078,118149,118149,117078,118149],[116070,118149,118149,116070,118149],[117141,217374,217374,117141,217374],[148830,217374,217374,148830,217374],[84318,217374,217374,84318,217374]]
def y708 : Mat := [[84877,84877,222532,84877,222532],[185110,84877,222532,84877,222532],[84877,185110,222532,84877,222532],[185110,185110,222532,84877,222532],[84877,84877,222532,185110,222532],[185110,84877,222532,185110,222532],[84877,185110,222532,185110,222532],[185110,185110,222532,185110,222532],[181582,181582,222532,181582,222532],[50542,50542,222532,50542,222532],[181645,181645,218500,181645,218500],[86830,86830,89476,86830,89476],[185614,185614,222469,185614,222469],[52117,52117,221461,52117,221461],[185110,185110,85381,185110,85381],[84814,84814,85381,84814,85381],[82798,82798,85381,82798,85381],[84877,84877,217366,84877,217366],[181078,181078,217366,181078,217366],[52054,52054,217366,52054,217366]]
def y735 : Mat := [[117645,152862,152862,117645,223044],[185118,117141,117141,185118,223044]]
def y737 : Mat := [[117645,117645,223044,117645,223044],[185118,117645,223044,117645,223044],[117645,185118,223044,117645,223044],[185118,185118,223044,117645,223044],[117645,117645,223044,185118,223044],[185118,117645,223044,185118,223044],[117645,185118,223044,185118,223044],[185118,185118,223044,185118,223044],[182094,182094,223044,182094,223044],[51054,51054,223044,51054,223044],[182157,182157,219012,182157,219012],[119598,119598,122244,119598,122244],[186126,186126,222981,186126,222981],[52125,52125,221469,52125,221469],[185118,185118,118149,185118,118149],[117582,117582,118149,117582,118149],[115566,115566,118149,115566,118149],[117645,117645,217374,117645,217374],[181086,181086,217374,181086,217374],[52062,52062,217374,52062,217374]]
def y745 : Mat := [[84893,84893,221981,84893,223556],[186134,186134,222989,186134,223556],[181598,181598,217886,181598,219524],[116078,116078,118157,116078,155012]]
def y780 : Mat := [[150413,150413,223556,150413,223556],[185126,150413,223556,150413,223556],[150413,185126,223556,150413,223556],[185126,185126,223556,150413,223556],[150413,150413,223556,185126,223556],[185126,150413,223556,185126,223556],[150413,185126,223556,185126,223556],[185126,185126,223556,185126,223556],[182606,182606,223556,182606,223556],[51566,51566,223556,51566,223556],[182669,182669,219524,182669,219524],[152366,152366,155012,152366,155012],[186638,186638,223493,186638,223493],[52133,52133,221477,52133,221477],[185126,185126,150917,185126,150917],[150350,150350,150917,150350,150917],[148334,148334,150917,148334,150917],[150413,150413,217382,150413,217382],[181094,181094,217382,181094,217382],[52070,52070,217382,52070,217382]]
def y788 : Mat := [[182614,182614,182614,222989,223556],[84334,84334,84334,221981,223556],[182677,182677,182677,217886,219524],[152878,152878,152878,118157,155012]]
def y789 : Mat := [[182614,222989,182614,222989,223556],[84334,221981,84334,221981,223556],[182677,217886,182677,217886,219524],[152878,118157,152878,118157,155012]]
def y826 : Mat := [[223044,152862,152862,117645,223044],[223044,117141,117141,185118,223044]]
def y838 : Mat := [[221981,84893,221981,84893,223556],[222989,186134,222989,186134,223556],[217886,181598,217886,181598,219524],[118157,116078,118157,116078,155012]]
def y947 : Mat := [[148814,148814,186244,222532,148814,186244],[50534,50534,121732,222532,50534,121732],[152846,152846,117637,222469,152846,117637],[51605,51605,184606,221461,51605,184606]]
def y1011 : Mat := [[149389,149389,186244,222532,149389,186244],[119590,119590,121732,222532,119590,121732],[117070,117070,117637,222469,117070,117637],[51550,51550,184606,221461,51550,184606]]
def y1042 : Mat := [[117141,117141,223044,223044,117141,223044],[152862,117141,223044,223044,117141,223044],[117141,152862,223044,223044,117141,223044],[152862,152862,223044,223044,117141,223044],[117141,117141,223044,223044,152862,223044],[152862,117141,223044,223044,152862,223044],[117141,152862,223044,223044,152862,223044],[152862,152862,223044,223044,152862,223044],[149334,149334,223044,223044,149334,223044],[83814,83814,223044,223044,83814,223044],[149397,149397,219012,219012,149397,219012],[120102,120102,122244,122244,120102,122244],[153366,153366,222981,222981,153366,222981],[84381,84381,221469,221469,84381,221469],[152862,152862,118149,118149,152862,118149],[117078,117078,118149,118149,117078,118149],[116070,116070,118149,118149,116070,118149],[117141,117141,217374,217374,117141,217374],[148830,148830,217374,217374,148830,217374],[84318,84318,217374,217374,84318,217374]]
def y1050 : Mat := [[152862,117645,152862,152862,117645,223044],[117141,185118,117141,117141,185118,223044]]
def y1061 : Mat := [[152862,223044,152862,152862,117645,223044],[117141,223044,117141,117141,185118,223044]]
def y1136 : Mat := [[84877,84877,84877,222532,84877,222532],[185110,84877,84877,222532,84877,222532],[84877,185110,84877,222532,84877,222532],[185110,185110,84877,222532,84877,222532],[84877,84877,185110,222532,84877,222532],[185110,84877,185110,222532,84877,222532],[84877,185110,185110,222532,84877,222532],[185110,185110,185110,222532,84877,222532],[84877,84877,84877,222532,185110,222532],[185110,84877,84877,222532,185110,222532],[84877,185110,84877,222532,185110,222532],[185110,185110,84877,222532,185110,222532],[84877,84877,185110,222532,185110,222532],[185110,84877,185110,222532,185110,222532],[84877,185110,185110,222532,185110,222532],[185110,185110,185110,222532,185110,222532],[181582,181582,181582,222532,181582,222532],[50542,50542,50542,222532,50542,222532],[181645,181645,181645,218500,181645,218500],[86830,86830,86830,89476,86830,89476],[185614,185614,185614,222469,185614,222469],[52117,52117,52117,221461,52117,221461],[185110,185110,185110,85381,185110,85381],[84814,84814,84814,85381,84814,85381],[82798,82798,82798,85381,82798,85381],[84877,84877,84877,217366,84877,217366],[181078,181078,181078,217366,181078,217366],[52054,52054,52054,217366,52054,217366]]
def y1183 : Mat := [[117645,117645,152862,152862,117645,223044],[185118,185118,117141,117141,185118,223044]]
def y1184 : Mat := [[117645,117645,117645,223044,117645,223044],[185118,117645,117645,223044,117645,223044],[117645,185118,117645,223044,117645,223044],[185118,185118,117645,223044,117645,223044],[117645,117645,185118,223044,117645,223044],[185118,117645,185118,223044,117645,223044],[117645,185118,185118,223044,117645,223044],[185118,185118,185118,223044,117645,223044],[117645,117645,117645,223044,185118,223044],[185118,117645,117645,223044,185118,223044],[117645,185118,117645,223044,185118,223044],[185118,185118,117645,223044,185118,223044],[117645,117645,185118,223044,185118,223044],[185118,117645,185118,223044,185118,223044],[117645,185118,185118,223044,185118,223044],[185118,185118,185118,223044,185118,223044],[182094,182094,182094,223044,182094,223044],[51054,51054,51054,223044,51054,223044],[182157,182157,182157,219012,182157,219012],[119598,119598,119598,122244,119598,122244],[186126,186126,186126,222981,186126,222981],[52125,52125,52125,221469,52125,221469],[185118,185118,185118,118149,185118,118149],[117582,117582,117582,118149,117582,118149],[115566,115566,115566,118149,115566,118149],[117645,117645,117645,217374,117645,217374],[181086,181086,181086,217374,181086,217374],[52062,52062,52062,217374,52062,217374]]
def y1247 : Mat := [[150413,150413,150413,223556,150413,223556],[185126,150413,150413,223556,150413,223556],[150413,185126,150413,223556,150413,223556],[185126,185126,150413,223556,150413,223556],[150413,150413,185126,223556,150413,223556],[185126,150413,185126,223556,150413,223556],[150413,185126,185126,223556,150413,223556],[185126,185126,185126,223556,150413,223556],[150413,150413,150413,223556,185126,223556],[185126,150413,150413,223556,185126,223556],[150413,185126,150413,223556,185126,223556],[185126,185126,150413,223556,185126,223556],[150413,150413,185126,223556,185126,223556],[185126,150413,185126,223556,185126,223556],[150413,185126,185126,223556,185126,223556],[185126,185126,185126,223556,185126,223556],[182606,182606,182606,223556,182606,223556],[51566,51566,51566,223556,51566,223556],[182669,182669,182669,219524,182669,219524],[152366,152366,152366,155012,152366,155012],[186638,186638,186638,223493,186638,223493],[52133,52133,52133,221477,52133,221477],[185126,185126,185126,150917,185126,150917],[150350,150350,150350,150917,150350,150917],[148334,148334,148334,150917,148334,150917],[150413,150413,150413,217382,150413,217382],[181094,181094,181094,217382,181094,217382],[52070,52070,52070,217382,52070,217382]]
def y1262 : Mat := [[182614,182614,222989,182614,222989,223556],[84334,84334,221981,84334,221981,223556],[182677,182677,217886,182677,217886,219524],[152878,152878,118157,152878,118157,155012]]
def y1278 : Mat := [[222532,148814,148814,222532,148814,186244],[222532,50534,50534,222532,50534,121732],[222469,152846,152846,222469,152846,117637],[221461,51605,51605,221461,51605,184606]]
def y1279 : Mat := [[222532,148814,186244,222532,148814,186244],[222532,50534,121732,222532,50534,121732],[222469,152846,117637,222469,152846,117637],[221461,51605,184606,221461,51605,184606]]
def y1280 : Mat := [[222532,149389,149389,222532,149389,186244],[222532,119590,119590,222532,119590,121732],[222469,117070,117070,222469,117070,117637],[221461,51550,51550,221461,51550,184606]]
def y1281 : Mat := [[222532,149389,186244,222532,149389,186244],[222532,119590,121732,222532,119590,121732],[222469,117070,117637,222469,117070,117637],[221461,51550,184606,221461,51550,184606]]
def y1305 : Mat := [[223044,117645,152862,152862,117645,223044],[223044,185118,117141,117141,185118,223044]]
def y1320 : Mat := [[223044,223044,152862,152862,117645,223044],[223044,223044,117141,117141,185118,223044]]
def y1326 : Mat := [[221981,84893,84893,221981,84893,223556],[222989,186134,186134,222989,186134,223556],[217886,181598,181598,217886,181598,219524],[118157,116078,116078,118157,116078,155012]]
def y1347 : Mat := [[223556,84893,84893,221981,84893,223556],[223556,186134,186134,222989,186134,223556],[219524,181598,181598,217886,181598,219524],[155012,116078,116078,118157,116078,155012]]
def y1348 : Mat := [[223556,182614,182614,182614,222989,223556],[223556,84334,84334,84334,221981,223556],[219524,182677,182677,182677,217886,219524],[155012,152878,152878,152878,118157,155012]]
def y1349 : Mat := [[223556,182614,222989,182614,222989,223556],[223556,84334,221981,84334,221981,223556],[219524,182677,217886,182677,217886,219524],[155012,152878,118157,152878,118157,155012]]
def y1351 : Mat := [[223556,221981,84893,221981,84893,223556],[223556,222989,186134,222989,186134,223556],[219524,217886,181598,217886,181598,219524],[155012,118157,116078,118157,116078,155012]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s0 : (((((evolve x344 ybase=y15 ∧ evolve x400 ybase=y20) ∧ (evolve x408 ybase=y22 ∧ evolve x416 ybase=y23)) ∧ ((evolve x273 y15=y41 ∧ evolve x281 y15=y53) ∧ (evolve x282 y22=y57 ∧ evolve x337 y20=y73))) ∧ (((evolve x345 y22=y84 ∧ evolve x346 y23=y86) ∧ (evolve x353 y23=y95 ∧ evolve x409 y23=y104)) ∧ ((evolve x282 y84=y182 ∧ evolve x354 y104=y249) ∧ (evolve x400 y41=y268 ∧ evolve x400 y53=y269)))) ∧ ((((evolve x400 y73=y270 ∧ evolve x408 y57=y280) ∧ (evolve x408 y84=y281 ∧ evolve x409 y86=y285)) ∧ ((evolve x416 y95=y291 ∧ evolve x273 y268=y336) ∧ (evolve x281 y269=y364 ∧ evolve x282 y182=y375))) ∧ (((evolve x337 y270=y431 ∧ evolve x344 y268=y445) ∧ (evolve x344 y269=y446 ∧ evolve x345 y281=y456)) ∧ ((evolve x346 y285=y463 ∧ evolve x353 y291=y489) ∧ (evolve x354 y249=y491 ∧ evolve x408 y280=y521))))) := by
  have h : ((((((evolve x344 ybase==y15 && evolve x400 ybase==y20) && (evolve x408 ybase==y22 && evolve x416 ybase==y23)) && ((evolve x273 y15==y41 && evolve x281 y15==y53) && (evolve x282 y22==y57 && evolve x337 y20==y73))) && (((evolve x345 y22==y84 && evolve x346 y23==y86) && (evolve x353 y23==y95 && evolve x409 y23==y104)) && ((evolve x282 y84==y182 && evolve x354 y104==y249) && (evolve x400 y41==y268 && evolve x400 y53==y269)))) && ((((evolve x400 y73==y270 && evolve x408 y57==y280) && (evolve x408 y84==y281 && evolve x409 y86==y285)) && ((evolve x416 y95==y291 && evolve x273 y268==y336) && (evolve x281 y269==y364 && evolve x282 y182==y375))) && (((evolve x337 y270==y431 && evolve x344 y268==y445) && (evolve x344 y269==y446 && evolve x345 y281==y456)) && ((evolve x346 y285==y463 && evolve x353 y291==y489) && (evolve x354 y249==y491 && evolve x408 y280==y521)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s1 : (((((evolve x409 y249=y524 ∧ evolve x273 y336=y586) ∧ (evolve x273 y445=y601 ∧ evolve x281 y364=y622)) ∧ ((evolve x281 y446=y635 ∧ evolve x282 y521=y657) ∧ (evolve x337 y431=y708 ∧ evolve x345 y375=y735))) ∧ (((evolve x345 y456=y737 ∧ evolve x346 y463=y745) ∧ (evolve x353 y489=y780 ∧ evolve x354 y491=y788)) ∧ ((evolve x354 y524=y789 ∧ evolve x408 y375=y826) ∧ (evolve x409 y463=y838 ∧ evolve x273 y601=y947)))) ∧ ((((evolve x281 y635=y1011 ∧ evolve x282 y657=y1042) ∧ (evolve x282 y735=y1050 ∧ evolve x282 y826=y1061)) ∧ ((evolve x337 y708=y1136 ∧ evolve x345 y735=y1183) ∧ (evolve x345 y737=y1184 ∧ evolve x353 y780=y1247))) ∧ (((evolve x354 y789=y1262 ∧ evolve x400 y586=y1278) ∧ (evolve x400 y601=y1279 ∧ evolve x400 y622=y1280)) ∧ ((evolve x400 y635=y1281 ∧ evolve x408 y735=y1305) ∧ (evolve x408 y826=y1320 ∧ evolve x409 y745=y1326))))) := by
  have h : ((((((evolve x409 y249==y524 && evolve x273 y336==y586) && (evolve x273 y445==y601 && evolve x281 y364==y622)) && ((evolve x281 y446==y635 && evolve x282 y521==y657) && (evolve x337 y431==y708 && evolve x345 y375==y735))) && (((evolve x345 y456==y737 && evolve x346 y463==y745) && (evolve x353 y489==y780 && evolve x354 y491==y788)) && ((evolve x354 y524==y789 && evolve x408 y375==y826) && (evolve x409 y463==y838 && evolve x273 y601==y947)))) && ((((evolve x281 y635==y1011 && evolve x282 y657==y1042) && (evolve x282 y735==y1050 && evolve x282 y826==y1061)) && ((evolve x337 y708==y1136 && evolve x345 y735==y1183) && (evolve x345 y737==y1184 && evolve x353 y780==y1247))) && (((evolve x354 y789==y1262 && evolve x400 y586==y1278) && (evolve x400 y601==y1279 && evolve x400 y622==y1280)) && ((evolve x400 y635==y1281 && evolve x408 y735==y1305) && (evolve x408 y826==y1320 && evolve x409 y745==y1326)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s2 : ((evolve x416 y745=y1347 ∧ evolve x416 y788=y1348) ∧ (evolve x416 y789=y1349 ∧ evolve x416 y838=y1351)) := by
  have h : (((evolve x416 y745==y1347 && evolve x416 y788==y1348) && (evolve x416 y789==y1349 && evolve x416 y838==y1351))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
def z15:=collect 344 x344 ox344 nilPlan y15 checkM_s0.1.1.1.1.1
def z20:=collect 400 x400 ox400 nilPlan y20 checkM_s0.1.1.1.1.2
def z22:=collect 408 x408 ox408 nilPlan y22 checkM_s0.1.1.1.2.1
def z23:=collect 416 x416 ox416 nilPlan y23 checkM_s0.1.1.1.2.2
def z41:=collect 273 x273 ox273 z15 y41 checkM_s0.1.1.2.1.1
def z53:=collect 281 x281 ox281 z15 y53 checkM_s0.1.1.2.1.2
def z57:=collect 282 x282 ox282 z22 y57 checkM_s0.1.1.2.2.1
def z73:=collect 337 x337 ox337 z20 y73 checkM_s0.1.1.2.2.2
def z84:=collect 345 x345 ox345 z22 y84 checkM_s0.1.2.1.1.1
def z86:=collect 346 x346 ox346 z23 y86 checkM_s0.1.2.1.1.2
def z95:=collect 353 x353 ox353 z23 y95 checkM_s0.1.2.1.2.1
def z104:=collect 409 x409 ox409 z23 y104 checkM_s0.1.2.1.2.2
def z182:=collect 282 x282 ox282 z84 y182 checkM_s0.1.2.2.1.1
def z249:=collect 354 x354 ox354 z104 y249 checkM_s0.1.2.2.1.2
def z268:=collect 400 x400 ox400 z41 y268 checkM_s0.1.2.2.2.1
def z269:=collect 400 x400 ox400 z53 y269 checkM_s0.1.2.2.2.2
def z270:=collect 400 x400 ox400 z73 y270 checkM_s0.2.1.1.1.1
def z280:=collect 408 x408 ox408 z57 y280 checkM_s0.2.1.1.1.2
def z281:=collect 408 x408 ox408 z84 y281 checkM_s0.2.1.1.2.1
def z285:=collect 409 x409 ox409 z86 y285 checkM_s0.2.1.1.2.2
def z291:=collect 416 x416 ox416 z95 y291 checkM_s0.2.1.2.1.1
def z336:=collect 273 x273 ox273 z268 y336 checkM_s0.2.1.2.1.2
def z364:=collect 281 x281 ox281 z269 y364 checkM_s0.2.1.2.2.1
def z375:=collect 282 x282 ox282 z182 y375 checkM_s0.2.1.2.2.2
def z431:=collect 337 x337 ox337 z270 y431 checkM_s0.2.2.1.1.1
def z445:=collect 344 x344 ox344 z268 y445 checkM_s0.2.2.1.1.2
def z446:=collect 344 x344 ox344 z269 y446 checkM_s0.2.2.1.2.1
def z456:=collect 345 x345 ox345 z281 y456 checkM_s0.2.2.1.2.2
def z463:=collect 346 x346 ox346 z285 y463 checkM_s0.2.2.2.1.1
def z489:=collect 353 x353 ox353 z291 y489 checkM_s0.2.2.2.1.2
def z491:=collect 354 x354 ox354 z249 y491 checkM_s0.2.2.2.2.1
def z521:=collect 408 x408 ox408 z280 y521 checkM_s0.2.2.2.2.2
def z524:=collect 409 x409 ox409 z249 y524 checkM_s1.1.1.1.1.1
def z586:=collect 273 x273 ox273 z336 y586 checkM_s1.1.1.1.1.2
def z601:=collect 273 x273 ox273 z445 y601 checkM_s1.1.1.1.2.1
def z622:=collect 281 x281 ox281 z364 y622 checkM_s1.1.1.1.2.2
def z635:=collect 281 x281 ox281 z446 y635 checkM_s1.1.1.2.1.1
def z657:=collect 282 x282 ox282 z521 y657 checkM_s1.1.1.2.1.2
def z708:=collect 337 x337 ox337 z431 y708 checkM_s1.1.1.2.2.1
def z735:=collect 345 x345 ox345 z375 y735 checkM_s1.1.1.2.2.2
def z737:=collect 345 x345 ox345 z456 y737 checkM_s1.1.2.1.1.1
def z745:=collect 346 x346 ox346 z463 y745 checkM_s1.1.2.1.1.2
def z780:=collect 353 x353 ox353 z489 y780 checkM_s1.1.2.1.2.1
def z788:=collect 354 x354 ox354 z491 y788 checkM_s1.1.2.1.2.2
def z789:=collect 354 x354 ox354 z524 y789 checkM_s1.1.2.2.1.1
def z826:=collect 408 x408 ox408 z375 y826 checkM_s1.1.2.2.1.2
def z838:=collect 409 x409 ox409 z463 y838 checkM_s1.1.2.2.2.1
def z947:=collect 273 x273 ox273 z601 y947 checkM_s1.1.2.2.2.2
def z1011:=collect 281 x281 ox281 z635 y1011 checkM_s1.2.1.1.1.1
def z1042:=collect 282 x282 ox282 z657 y1042 checkM_s1.2.1.1.1.2
def z1050:=collect 282 x282 ox282 z735 y1050 checkM_s1.2.1.1.2.1
def z1061:=collect 282 x282 ox282 z826 y1061 checkM_s1.2.1.1.2.2
def z1136:=collect 337 x337 ox337 z708 y1136 checkM_s1.2.1.2.1.1
def z1183:=collect 345 x345 ox345 z735 y1183 checkM_s1.2.1.2.1.2
def z1184:=collect 345 x345 ox345 z737 y1184 checkM_s1.2.1.2.2.1
def z1247:=collect 353 x353 ox353 z780 y1247 checkM_s1.2.1.2.2.2
def z1262:=collect 354 x354 ox354 z789 y1262 checkM_s1.2.2.1.1.1
def z1278:=collect 400 x400 ox400 z586 y1278 checkM_s1.2.2.1.1.2
def z1279:=collect 400 x400 ox400 z601 y1279 checkM_s1.2.2.1.2.1
def z1280:=collect 400 x400 ox400 z622 y1280 checkM_s1.2.2.1.2.2
def z1281:=collect 400 x400 ox400 z635 y1281 checkM_s1.2.2.2.1.1
def z1305:=collect 408 x408 ox408 z735 y1305 checkM_s1.2.2.2.1.2
def z1320:=collect 408 x408 ox408 z826 y1320 checkM_s1.2.2.2.2.1
def z1326:=collect 409 x409 ox409 z745 y1326 checkM_s1.2.2.2.2.2
def z1347:=collect 416 x416 ox416 z745 y1347 checkM_s2.1.1
def z1348:=collect 416 x416 ox416 z788 y1348 checkM_s2.1.2
def z1349:=collect 416 x416 ox416 z789 y1349 checkM_s2.2.1
def z1351:=collect 416 x416 ox416 z838 y1351 checkM_s2.2.2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def stop (xs ys : List Nat) := xs.all fun a =>
  xs.all fun b => (!(a != b && pair a b)) ||
    ys.all (fun c => !(pair c b && (pair c a || pair a c)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem illegal {xs ys : List Nat} {a b c : Nat} (t : stop xs ys = true)
    (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ ys)
    (ne : a ≠ b) (ab : pair a b = true) (cb : pair c b = true)
    (ac : pair c a = true ∨ pair a c = true) : False := by
  have p := List.all_eq_true.mp (List.all_eq_true.mp t a ha) b hb
  have v : (a != b && pair a b) = true := by simp [ne, ab]
  have u : (pair c b && (pair c a || pair a c)) = true := by
    rw [Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨cb,ac⟩
  simp only [v,Bool.not_true,Bool.false_or] at p
  have h := List.all_eq_true.mp p c hc
  simp [u] at h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def reject (w d k i j : Nat) : Bool :=
  i < 5 && j < 5 && i != j && big w i == big w 5 &&
  trip w i == d && trip w 5 == d && trip w j == k
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem five {P : Nat → Prop} (p0 : P 0) (p1 : P 1) (p2 : P 2)
    (p3 : P 3) (p4 : P 4) : ∀ i, i < 5 → P i := by
  intro i hi
  cases i with
  | zero => exact p0
  | succ i =>
    cases i with
    | zero => exact p1
    | succ i =>
      cases i with
      | zero => exact p2
      | succ i =>
        cases i with
        | zero => exact p3
        | succ i =>
          cases i with
          | zero => exact p4
          | succ i => omega
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem ban {w m n i j : Nat} (t : stop (options m) (options n) = true)
    (r : reject w m n i j = true) : Fills [] [w] := by
  intro w' hw a b c d e f ha hb hc hd he hf h q
  obtain rfl := List.mem_singleton.mp hw
  simp only [reject,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq] at r
  rcases r with ⟨⟨⟨⟨⟨⟨hi,hj⟩,ne⟩,bigEq⟩,rfl⟩,hm⟩,rfl⟩
  let l := [a,b,c,d,e,f]
  let z := [row w' 0 a,row w' 1 b,row w' 2 c,row w' 3 d,row w' 4 e,row w' 5 f]
  have ok : ∀ x, x < 5 → ∀ h' : x < l.length, l[x] ∈ options (trip w' x) :=
    five (fun _ => ha) (fun _ => hb) (fun _ => hc) (fun _ => hd) (fun _ => he)
  have eq : ∀ x, x < 5 → ∀ h' : x < z.length, z[x] = row w' x (l[x]'h') :=
    five (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have u : i < l.length := Nat.lt_succ_of_lt hi
  have v : j < l.length := Nat.lt_succ_of_lt hj
  have p := List.pairwise_iff_getElem.mp h
  have s : l[i] ≠ f := by
    intro heq
    apply List.pairwise_iff_getElem.mp q i 5 u (Nat.lt_succ_self 5) hi
    change z[i]'u = row w' 5 f
    rw [eq i hi u,heq]
    exact congrArg (fun x => x + 16777216*f) bigEq
  rw [hm] at hf
  apply False.elim
  apply illegal t (ok i hi u) hf (ok j hj v) s (p i 5 u (Nat.lt_succ_self 5) hi) (p j 5 v (Nat.lt_succ_self 5) hj)
  rcases Nat.lt_or_gt_of_ne ne with hlt|hgt
  · exact Or.inr (p i j u v hlt)
  · exact Or.inl (p j i v u hgt)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def admissible (u v : List Nat) : Bool :=
  (u.all fun i => i < 6) &&
  u[v[0]?.getD 7]? == some 0 && u[v[1]?.getD 7]? == some 1 &&
  u[v[2]?.getD 7]? == some 2 && u[v[3]?.getD 7]? == some 3 &&
  u[v[4]?.getD 7]? == some 4 && u[v[5]?.getD 7]? == some 5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
structure Move where
  u : List Nat
  v : List Nat
  ok : admissible u v = true
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def recon (v l : List Nat) := (List.range 6).map fun i => l[v[i]?.getD 7]?.getD 7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def select (w : Nat) (v : List Nat) (Y : Mat) := use w (Y.map (recon v))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem flipPair {x y : Nat} (h : pair x y = true) : pair y x = true := by
  simp only [pair,cell,Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,j⟩,k⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨a.symm,d.symm⟩,g.symm⟩,b.symm⟩,e.symm⟩,j.symm⟩,c.symm⟩,f.symm⟩,k.symm⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem reflectPair {x d : Nat} (h : x ∈ options d) : pair x x = true :=
  (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem frame {w : Nat} {f : Nat → Nat} {u : List Nat}
    (h : ∀ i ∈ u, f i ∈ options (trip w i))
    (p : ∀ i ∈ u, ∀ j ∈ u, pair (f i) (f j) = true) :
    u.map f ∈ solve (u.map (trip w)) := by
  induction u with
  | nil => simp [solve]
  | cons x xs ih =>
    apply more (h x List.mem_cons_self)
    · intro y hy
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      exact p x List.mem_cons_self j (List.mem_cons_of_mem _ hj)
    · exact ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
        (fun i hi j hj => p i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem reorder {w : Nat} (t : Move) (p : Plan) (hs : p.key = t.u.map (trip w)) :
    Fills (select w t.v p.data) [w] := by
  intro x hx a b c d e f ha hb hc hd he hf h q
  obtain rfl := List.mem_singleton.mp hx
  let l := [a,b,c,d,e,f]
  let g := fun i : Nat => l[i]?.getD 7
  have valid := t.ok
  simp only [admissible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at valid
  rcases valid with ⟨⟨⟨⟨⟨⟨bound,h0⟩,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩
  have val : ∀ i ∈ t.u, g i ∈ options (trip x i) := by
    intro i hi
    have aux : ∀ i, i < 5 → g i ∈ options (trip x i) :=
      five ha hb hc hd he
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (bound i hi)) with lt|rfl
    · exact aux i lt
    · exact hf
  have compat : ∀ i ∈ t.u, ∀ j ∈ t.u, pair (g i) (g j) = true := by
    intro i hi j hj
    have u : i < l.length := bound i hi
    have v : j < l.length := bound j hj
    rcases Nat.lt_trichotomy i j with lt|rfl|gt
    · simp only [g,List.getElem?_eq_getElem u,List.getElem?_eq_getElem v,Option.getD_some]
      exact List.pairwise_iff_getElem.mp h i j u v lt
    · exact reflectPair (val i hi)
    · simp only [g,List.getElem?_eq_getElem u,List.getElem?_eq_getElem v,Option.getD_some]
      exact flipPair (List.pairwise_iff_getElem.mp h j i v u gt)
  have sol := frame val compat
  rw [← hs,p.ok] at sol
  have eq : recon t.v (t.u.map g) = l := by
    unfold recon
    rw [show List.range 6 = [0,1,2,3,4,5] from rfl]
    simp only [List.map_cons,List.map_nil,List.getElem?_map,h0,h1,h2,h3,h4,h5]
    rfl
  have m : l ∈ p.data.map (recon t.v) := List.mem_map.mpr ⟨_,sol,eq⟩
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨l,m,rfl⟩,okdistinct q⟩,rfl⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
inductive Entry
| good (p : Plan) (s : Move)
| bad (d k : Nat) (t : stop (options d) (options k) = true)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def veto {d k : Nat} {xs ys : List Nat} (hd : options d = xs)
    (hk : options k = ys) (t : stop xs ys = true) : Entry :=
  .bad d k (hd.symm ▸ hk.symm ▸ t)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def Entry.check (w c : Nat) : Entry → Bool
| .good p s => p.key == s.u.map (trip w)
| .bad d k _ => reject w d k (c%5) (c/5%5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def Entry.out (w : Nat) : Entry → List Nat
| .good p s => select w s.v p.data
| .bad .. => []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem Entry.correct (t : Entry) {w c : Nat}
    (h : t.check w c = true) : Fills (t.out w) [w] := by
  cases t with
  | good p s => exact reorder s p (beq_iff_eq.mp h)
  | bad d k x => exact ban (i := c%5) (j := c/5%5) x h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
inductive Index
| one (p : Entry)
| two (a b : Index)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def Index.atN : Index → Nat → Entry
| .one p, _ => p
| .two a b, n => if n % 2 = 0 then a.atN (n / 2) else b.atN (n / 2)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def leftTag (s i : Nat) := (s >>> (18*i))%512
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def rightTag (s i : Nat) := (s >>> (18*i+9))%512
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def isVeto (d k : Nat) : Entry → Bool
| .good .. => false
| .bad x y _ => d == x && k == y
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def connects (b : Index) (s : Nat) := (List.range 256).all fun i =>
  isVeto (leftTag s i) (rightTag s i) (b.atN i)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem proofTag {b : Index} {s : Nat} (u : connects b s = true) (i : Nat) (hi : i < 256) :
    stop (options (leftTag s i)) (options (rightTag s i)) = true := by
  have h := List.all_eq_true.mp u i (List.mem_range.mpr hi)
  cases eq : b.atN i with
  | good p t => simp [eq,isVeto] at h
  | bad d k t =>
    simp only [eq,isVeto,Bool.and_eq_true,beq_iff_eq] at h
    rw [h.1,h.2]
    exact t
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def approve (g : Index) (s w k : Nat) : Bool :=
  if k%8192 < 1024 then (g.atN (k%8192)).check w 0
  else
    let i := ((k%8192-1024)/25)%256
    reject w (leftTag s i) (rightTag s i) ((k%8192-1024)%5) ((k%8192-1024)/5%5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def supply (g : Index) (w k : Nat) : List Nat :=
  if k%8192 < 1024 then (g.atN (k%8192)).out w else []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem slot {g b : Index} {s w k : Nat} (u : connects b s = true)
    (a : approve g s w k = true) : Fills (supply g w k) [w] := by
  unfold approve at a
  unfold supply
  split at a
  next h =>
    rw [if_pos h]
    exact Entry.correct _ a
  next h =>
    rw [if_neg h]
    exact ban (i := (k%8192-1024)%5) (j := (k%8192-1024)/5%5)
      (proofTag u (((k%8192-1024)/25)%256) (Nat.mod_lt _ (by decide))) a
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def reuse {α : Type} (f : Nat → α) (x : Nat) : α :=
  Nat.casesOn (motive := fun _ => α) (1+x) (f 0) f
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem reuse_eq {α : Type} (f : Nat → α) (x : Nat) : reuse f x = f x := by
  unfold reuse
  rw [Nat.add_comm]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def accept (g : Index) (s : Nat) : List Nat → Nat → Bool
| [], _ => true
| w::ws, k => reuse (fun i => reuse (fun j => approve g s j i) w && accept g s ws (i >>> 13)) k
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def output (g : Index) : List Nat → Nat → List Nat
| [], _ => []
| w::ws, k => reuse (fun i => reuse (fun j => supply g j i) w ++ output g ws (i >>> 13)) k
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem feed {g b : Index} {s : Nat} {S C : List Nat} {k : Nat}
    (u : connects b s = true)
    (h : accept g s S k = true) (z : ∀ n ∈ output g S k, n ∈ C) : Fills C S := by
  induction S generalizing k with
  | nil => intro x hx; contradiction
  | cons w ws ih =>
    rw [accept,reuse_eq,reuse_eq,Bool.and_eq_true] at h
    rw [output,reuse_eq,reuse_eq] at z
    have first : Fills C [w] := by
      intro v hv a y c d e f ha hb hc hd he hf p q
      exact z _ (List.mem_append.mpr (.inl (slot u h.1 v hv a y c d e f ha hb hc hd he hf p q)))
    exact merge first (ih h.2 fun n hn => z n (List.mem_append.mpr (.inr hn)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def inside (G : List (List Nat)) : List Nat → List Nat → Bool
| [], [] => true
| x::xs, k::ks =>
  match G[k/64]? with
  | some z => z[k%64]? == some x && inside G xs ks
  | none => false
| _,_ => false
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem isIn {G : List (List Nat)} {L K : List Nat} (h : inside G L K = true) :
    ∀ n ∈ L, n ∈ G.flatten := by
  induction L generalizing K with
  | nil => intro n hn; contradiction
  | cons x xs ih =>
    cases K with
    | nil => contradiction
    | cons k ks =>
      rw [inside] at h
      cases e : G[k/64]? with
      | none => simp [e] at h
      | some z =>
        simp only [e,Bool.and_eq_true,beq_iff_eq] at h
        intro n hn
        rcases List.mem_cons.mp hn with rfl|m
        · exact List.mem_flatten.mpr ⟨z,List.mem_of_getElem? e,List.mem_of_getElem? h.1⟩
        exact ih h.2 n m
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem joinGroups {C : List Nat} {L : List (List Nat)} {R : List Nat}
    (a : Fills C R) (b : Fills C L.flatten) : Fills C (R :: L).flatten := merge a b
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def narrow (xs : List Nat) : List (Nat × Nat) :=
  xs.flatMap fun a => (xs.filter fun b => a != b && pair a b).map fun b => (a,b)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
structure Prune where
  d : Nat
  ps : List (Nat × Nat)
  eq : narrow (options d) = ps
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def prune {d : Nat} {xs : List Nat} (h : options d = xs) (ps : List (Nat × Nat))
    (q : narrow xs = ps) : Prune := ⟨d,ps,(congrArg narrow h).trans q⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def checkPairs (ps : List (Nat × Nat)) (ys : List Nat) := ps.all fun t =>
    ys.all (fun c => !(pair c t.2 && (pair c t.1 || pair t.1 c)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem fromPairs {xs ys : List Nat} (h : checkPairs (narrow xs) ys = true) :
    stop xs ys = true := by
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  rw [Bool.or_eq_true]
  by_cases p : (a != b && pair a b) = true
  · right
    have ex : (a,b) ∈ narrow xs :=
      List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,p⟩,rfl⟩⟩
    exact List.all_eq_true.mp h (a,b) ex
  · left
    simp [p]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def block (u : Prune) {k : Nat} {ys : List Nat} (hk : options k = ys)
    (h : checkPairs u.ps ys = true) : Entry :=
  .bad u.d k (fromPairs (by rw [u.eq,hk]; exact h))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair209 := prune ox209 [(83853,119574),(119574,83853)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair272 := prune ox272 [(84357,151830),(151830,84357)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair273 := prune ox273 [(84365,152342),(152342,84365)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair280 := prune ox280 [(117125,151838),(151838,117125)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair281 := prune ox281 [(117133,152350),(152350,117133)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair282 := prune ox282 [(117141,152862),(152862,117141)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair328 := prune ox328 [(52101,184590),(184590,52101)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair336 := prune ox336 [(84869,184598),(184598,84869)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair337 := prune ox337 [(84877,185110),(185110,84877)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair344 := prune ox344 [(117637,184606),(184606,117637)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair345 := prune ox345 [(117645,185118),(185118,117645)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair346 := prune ox346 [(117653,185630),(185630,117653)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair352 := prune ox352 [(150405,184614),(184614,150405)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair353 := prune ox353 [(150413,185126),(185126,150413)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair354 := prune ox354 [(150421,185638),(185638,150421)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair355 := prune ox355 [(150429,186150),(186150,150429)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair392 := prune ox392 [(52613,217358),(217358,52613)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair400 := prune ox400 [(85381,217366),(217366,85381)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair401 := prune ox401 [(85389,217878),(217878,85389)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair408 := prune ox408 [(118149,217374),(217374,118149)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair409 := prune ox409 [(118157,217886),(217886,118157)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair410 := prune ox410 [(118165,218398),(218398,118165)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair416 := prune ox416 [(150917,217382),(217382,150917)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair417 := prune ox417 [(150925,217894),(217894,150925)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair418 := prune ox418 [(150933,218406),(218406,150933)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair424 := prune ox424 [(183685,217390),(217390,183685)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair425 := prune ox425 [(183693,217902),(217902,183693)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v0:=block pair352 ox282 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v1:=block pair337 ox281 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v2:=block pair281 ox337 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v3:=block pair282 ox352 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v4:=block pair336 ox280 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v5:=block pair280 ox336 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v6:=block pair273 ox280 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v7:=block pair344 ox337 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v8:=block pair345 ox282 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v9:=block pair328 ox209 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v10:=block pair337 ox282 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v11:=block pair209 ox328 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v12:=block pair424 ox410 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v13:=block pair392 ox280 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v14:=block pair352 ox281 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v15:=block pair353 ox346 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v16:=block pair408 ox401 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v17:=block pair410 ox424 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v18:=block pair401 ox408 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v19:=block pair346 ox353 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v20:=block pair417 ox424 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v21:=block pair272 ox328 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v22:=block pair353 ox282 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v23:=block pair280 ox328 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v24:=block pair416 ox353 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v25:=block pair400 ox337 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v26:=block pair424 ox353 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v27:=block pair392 ox337 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v28:=block pair282 ox353 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v31:=block pair409 ox353 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v32:=block pair352 ox345 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v33:=block pair282 ox337 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v34:=block pair209 ox280 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v35:=block pair408 ox352 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v37:=block pair401 ox353 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v38:=block pair354 ox424 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v39:=block pair345 ox352 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v40:=block pair355 ox424 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v45:=block pair336 ox273 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v46:=block pair344 ox281 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v49:=block pair282 ox401 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v51:=block pair337 ox344 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v52:=block pair352 ox337 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v53:=block pair280 ox273 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v56:=block pair281 ox352 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v57:=block pair344 ox273 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v58:=block pair337 ox352 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v61:=block pair401 ox345 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v62:=block pair336 ox281 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v65:=block pair352 ox408 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v66:=block pair280 ox209 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v67:=block pair424 ox417 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v68:=block pair392 ox336 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v72:=block pair424 ox401 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v73:=block pair416 ox401 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v74:=block pair408 ox282 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v75:=block pair400 ox352 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v76:=block pair392 ox352 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v78:=block pair353 ox409 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v79:=block pair346 ox401 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v81:=block pair424 ox409 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v82:=block pair392 ox344 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v84:=block pair273 ox392 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v85:=block pair272 ox209 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v86:=block pair401 ox346 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v87:=block pair209 ox392 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v88:=block pair416 ox409 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v89:=block pair400 ox344 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v91:=block pair337 ox280 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v95:=block pair353 ox401 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v97:=block pair280 ox337 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v98:=block pair409 ox424 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v99:=block pair345 ox401 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v101:=block pair409 ox416 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v102:=block pair352 ox346 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v105:=block pair417 ox410 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v106:=block pair401 ox282 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v107:=block pair410 ox417 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v108:=block pair273 ox352 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v109:=block pair344 ox282 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v116:=block pair346 ox424 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v117:=block pair281 ox392 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v118:=block pair355 ox425 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v119:=block pair425 ox355 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v120:=block pair354 ox410 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v121:=block pair336 ox392 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v124:=block pair354 ox401 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v125:=block pair282 ox416 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v126:=block pair282 ox400 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v127:=block pair401 ox281 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v128:=block pair355 ox401 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v129:=block pair401 ox355 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v130:=block pair409 ox352 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v131:=block pair209 ox352 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v132:=block pair352 ox209 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v133:=block pair346 ox352 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v134:=block pair352 ox273 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v136:=block pair344 ox209 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v137:=block pair418 ox355 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v138:=block pair416 ox282 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v139:=block pair400 ox282 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v142:=block pair355 ox410 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v143:=block pair424 ox282 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v144:=block pair392 ox282 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v146:=block pair209 ox344 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v148:=block pair410 ox355 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v149:=block pair410 ox354 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v150:=block pair416 ox354 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v151:=block pair353 ox424 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v152:=block pair281 ox401 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v153:=block pair400 ox273 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v156:=block pair355 ox409 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v163:=block pair424 ox346 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v164:=block pair408 ox346 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v165:=block pair337 ox392 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v166:=block pair408 ox337 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v167:=block pair392 ox281 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v181:=block pair424 ox355 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v182:=block pair401 ox354 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v183:=block pair408 ox345 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v184:=block pair282 ox424 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v185:=block pair282 ox392 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v186:=block pair280 ox392 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v187:=block pair392 ox209 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov1 : Move := ⟨[0,1,2,3,5,4],[0,1,2,3,5,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov82 : Move := ⟨[2,3,0,5,1,4],[2,4,0,1,5,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov88 : Move := ⟨[2,0,1,3,5,4],[1,2,0,3,5,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov92 : Move := ⟨[3,0,1,5,2,4],[1,2,4,0,5,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov93 : Move := ⟨[3,1,0,5,2,4],[2,1,4,0,5,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov95 : Move := ⟨[0,1,2,5,3,4],[0,1,2,4,5,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov98 : Move := ⟨[3,0,1,2,5,4],[1,2,3,0,5,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov99 : Move := ⟨[3,1,0,2,5,4],[2,1,3,0,5,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov100 : Move := ⟨[0,2,1,5,3,4],[0,2,1,4,5,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov101 : Move := ⟨[0,3,1,5,2,4],[0,2,4,1,5,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov102 : Move := ⟨[1,2,0,5,3,4],[2,0,1,4,5,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov103 : Move := ⟨[0,1,2,4,5,3],[0,1,2,5,3,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov104 : Move := ⟨[3,0,1,4,5,2],[1,2,5,0,3,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def fails : Index := (.two (.two (.two (.two (.two (.two (.two (.one v0) (.one v4)) (.two (.one v142) (.one v39))) (.two (.two (.one v132) (.one v73)) (.two (.one v76) (.one v67)))) (.two (.two (.two (.one v164) (.one v66)) (.two (.one v148) (.one v121))) (.two (.two (.one v28) (.one v149)) (.two (.one v32) (.one v125))))) (.two (.two (.two (.two (.one v126) (.one v79)) (.two (.one v84) (.one v33))) (.two (.two (.one v119) (.one v85)) (.two (.one v89) (.one v163)))) (.two (.two (.two (.one v6) (.one v137)) (.two (.one v51) (.one v131))) (.two (.two (.one v116) (.one v27)) (.one v19))))) (.two (.two (.two (.two (.two (.one v152) (.one v156)) (.two (.one v9) (.one v109))) (.two (.two (.one v183) (.one v99)) (.two (.one v165) (.one v11)))) (.two (.two (.two (.one v139) (.one v10)) (.two (.one v1) (.one v5))) (.two (.two (.one v78) (.one v2)) (.two (.one v82) (.one v49))))) (.two (.two (.two (.two (.one v12) (.one v16)) (.two (.one v21) (.one v185))) (.two (.two (.one v3) (.one v22)) (.two (.one v108) (.one v87)))) (.two (.two (.two (.one v56) (.one v23)) (.two (.one v26) (.one v17))) (.two (.two (.one v167) (.one v14)) (.one v146)))))) (.two (.two (.two (.two (.two (.two (.one v101) (.one v105)) (.two (.one v91) (.one v8))) (.two (.two (.one v81) (.one v150)) (.two (.one v13) (.one v144)))) (.two (.two (.two (.one v37) (.one v143)) (.two (.one v97) (.one v45))) (.two (.two (.one v129) (.one v98)) (.two (.one v133) (.one v74))))) (.two (.two (.two (.two (.one v75) (.one v181)) (.two (.one v186) (.one v134))) (.two (.two (.one v68) (.one v187)) (.two (.one v7) (.one v138)))) (.two (.two (.two (.one v107) (.one v86)) (.two (.one v153) (.one v182))) (.two (.two (.one v65) (.one v128)) (.one v120))))) (.two (.two (.two (.two (.two (.one v25) (.one v130)) (.two (.one v34) (.one v58))) (.two (.two (.one v18) (.one v136)) (.two (.one v38) (.one v61)))) (.two (.two (.two (.one v88) (.one v35)) (.two (.one v102) (.one v106))) (.two (.two (.one v15) (.one v52)) (.two (.one v184) (.one v151))))) (.two (.two (.two (.two (.one v62) (.one v117)) (.two (.one v46) (.one v20))) (.two (.two (.one v53) (.one v72)) (.two (.one v57) (.one v24)))) (.two (.two (.two (.one v31) (.one v124)) (.two (.one v127) (.one v118))) (.two (.two (.one v40) (.one v166)) (.one v95)))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def book : Nat := 10986058518929202820316090440910301888014697059130164504328235665458328164045444343617638766611637650771900151109822015749387350959652640834638432666384632164262266541365015995071821955650911573495467952229466650092278386598208633137436607833445694054864218298702642793363474239220890032331693936155725194357812651461354328409749706923072188561091214365480311643601786582307809655158005888882993721885983225909257243590756492006409713872738717176905939998474793691134127740563552800463352950990564440675200001791566910880129004494493723628236210958209741915614506268452578891584012780629607941142381980066872838737707944045501189878515869737402724902906432543733576039982847476473199312166199453719749071412226336936201035934951396443287270015835650281399852823286384061905146920765469381220154467016600627624098666990997737121369161244550383373287855935037799429896202306923852471220925624110001950610610716121517790364015799126934362388731983148597814186685606492891759004993486299092863323155101291633584186840686491833508197836203196716385796678514591154352230838004297278636618469701478395999948248954910492194612881964854103290145959028362589357418278500255029502653350922146363567885670907382634986374010001952316993515578275814669789493503437009159548821502396892887647181287148823303570362431239545098148757807575779820091156071397860308326619204647954260788278233755571429193056
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem goodBook : connects fails book = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def viable : Index := (.two (.two (.two (.two (.two (.one (.good z1262 mov95)) (.one (.good z1281 mov104))) (.one (.good z1061 mov101))) (.two (.two (.one (.good z1347 mov98)) (.one (.good z1279 mov104))) (.one (.good z1247 mov1)))) (.two (.two (.two (.one (.good z1349 mov92)) (.one (.good z947 mov103))) (.one (.good z1305 mov93))) (.two (.one (.good z1320 mov82)) (.one (.good z1011 mov103))))) (.two (.two (.two (.two (.one (.good z1348 mov92)) (.one (.good z1136 mov1))) (.one (.good z1042 mov1))) (.two (.one (.good z1351 mov99)) (.one (.good z1184 mov1)))) (.two (.two (.two (.one (.good z1326 mov88)) (.one (.good z1278 mov104))) (.one (.good z1183 mov102))) (.two (.one (.good z1050 mov100)) (.one (.good z1280 mov104))))))
open J.Cut.Projected.Batch3
open DiffWalk.Orbit.Batch3 (candidates)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem fi {S : List Nat} (x : Nat) (K : List Nat)
    (h : (accept viable book S x &&
      inside DiffWalk.Orbit.Batch3.groups (output viable S x) K) = true) : Fills candidates S := by
  rw [Bool.and_eq_true] at h
  exact feed goodBook h.1 (isIn h.2)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_0 : Fills candidates l6chunk0p5 := fi 3166521801046007172913895202123276919513087789706633221800946148260667024861611901776997022683746465499210274470053864120595301986357886756861332093017660405653966144399821209686920444394897468114287825208644729556325949051578684269034421642016088346149060705117479176544055741385099841579512626792577366479782471337864803837221890024171275539440853965270969164226580147762633157520031115035 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_1 : Fills candidates l6chunk1p5 := fi 3166521801046007172807379850504664189549353023135967499958757469539353460940064573426219346204431377552619253493735998042709552557997442510778419224198949277487067305537633866892838358860081477260685861487238787964074433490699168662838020309576462461016839653732199218534855401594707228170465664713200486816790827039518216889226401826975322381120477350914390586988295895125590248932465936155 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_2 : Fills candidates l6chunk2p5 := fi 3912448523157039153150568188453002891008333026347632978013338171874142305509169586203938553059823362359454485745924039831802905904659622509927605182489709192849106621415846864533357980312480205903514530503590243237672871406827957985409926971271888459847831894877697920846216708754587646735838552470503692809954346952196636258805120696776240448535017363640402412204296838162359670416636872475 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_3 : Fills candidates l6chunk3p5 := fi 7096244663503220462865005809652851456504551234622925370826489193415996273182207805712635511298962307788047811965220750037750339936082299563101209373431442094357841062296716310075288328751271072461935885119781803249147349683729114687456012560141932961870276347640342856448727415821011391357109185951479222945606855561079778598406481915131003051625174913888369183504984978156259340309852555035 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_4 : Fills candidates l6chunk4p5 := fi 3152406036068521224818074364750935510702897639288398224561928342904482551967120546121575390387431261967645442510605799119322830321038829181900475603852205418225155626411014893708878706278100507283503498743465185702229333485192864106483357280030099327474822481975805846428814620623074012900820796137549945014231880586894249781223487640072682462721995511881213840237308583767448819995463337770 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_5 : Fills candidates l6chunk5p5 := fi 4071746790422377557432797039201682655365304648315718944776321727102243057503880807408595200570754037523319757070485995365368505493791801454713635381715165027226157514218640087766200750354484588708219302798257330408931152000143992234248221966633701110277182702395367636856451666531612915450408702994975280379324742779480153668369543418937342074746580559628605095407350948725059110485607737115 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_6 : Fills candidates l6chunk6p5 := fi 3152406036068521224818095875452950784293429778502006349198385519154504784274343075107240721990923842668871274700946106810026611280973160801384900858985051301937825828928280012535096706324984385294545678516946416973953296389313382134184294341158355009823374272442004559936660902209879495622511819970733587670895919208396181283655534357484555846546881896987163507551638799333501947602676639515 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_7 : Fills candidates l6chunk7p5 := fi 3153199640898364385382054757241925334201131674064740400372469754885240000197026811895528520247038575397559256772974201725545688771262844460243470962051875901394791861961786275928019591903262705823059905522883351898986329642604215142648620786246174076293752312617854754566380149880155560063308553427660117798575957685489127149466994229705849999473773295528424483877648931949930989993303107355 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_8 : Fills candidates l6chunk8p5 := fi 3152406036068521224818456973327567086244450738259818614515057841590741460992998937812168922144677208933311136496549371540884574923779720565406384574234920717697868623801905905849059547092796704511550325664771133799530389623598623587801642972306465353366004348029888631690500816329171619609427140099848937726777072094383166277379922320740380482540148137397364696629799215527538401716653942555 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_9 : Fills candidates l6chunk9p5 := fi 10227332923261448200550378460320738149373241329276727824453171381112648073443456847838743155805195330970065389140733532860197971912089182373496181018901276019864306644385350802623472026416541612497294325983302909653743360630090630187578921857518890060875819108445315584750678978825058994351769096519371285221022915756865659719264099609736647556082402872223638930745115775923221059699501328155 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_10 : Fills candidates l6chunk10p5 := fi 8148823313794265735082747194253706992716874183143599673556239144432760641683414980746647876056056393331987289651196164635087621872460667598507967908257807128778915699375021982947481275577060764934923336764133383678718979374338984875237229772827594369038402283020783423446493881454277527744014715512562688479437066893713289676268527520880579558150649029972135692381135651329710227871366416655 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_11 : Fills candidates l6chunk11p5 := fi 3912448523159462734696158934891317624297507760963060555678614165085447491101458634826572595008328672015415568713058737490979775319707735337870839440546874132394771059332550139942214566560292705811069472282710840743051214917264041339344720835388962841233346759858962480899266072945166715212356289090163890973791729714420157567313524587190083579808103778550493127451490798873997156617180678655 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_12 : Fills candidates l6chunk12p5 := fi 7096244663503220891900346306467911623665312794178107895828092341521397090366983229414721411245107390816272895297467137426519578931335773314881304331288893537031064270883188559815745630770634093473197764211325884251365784475615780894578296065404605172229595530364396900093815604300064827810217916492009354410962221052841321578935548177034051241931035094532093962676509845942852295840357288207 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_13 : Fills candidates l6chunk13p5 := fi 3153199640898364681059317283126541363878424217494402311835113916624298255866061914576070122672924773712028708565208220909384979826564460740740981784383701471119988922546546686763313694828603440122983815985985199724362620099773490456149695170344727377308383933853756377747760588503031689833805902018718794728243078755251648342237549436258372551448454845919520682052015268252929082367060691455 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_14 : Fills candidates l6chunk14p5 := fi 3152406036068521520629298972849564578765572081485693684758542231376788977326247154622436707093553461620916008917707838549284793181524918020404580443261925898523293300234492365668201173925023566539494137615637913205048238211682055184244177555813696336852653407000561685565999207505812690832943000805200740660449944668667587727212509677868522537532281124059763272154575242780586947928282261775 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_15 : Fills candidates l6chunk15p5 := fi 3152406036068521520629320483551579852356114591325551697915158885610900418085813461085834560016942869127945045660052570193565430965775487256787632988245174051566123112724521594597298603879997053956102524215621404592480863987431622066024931455383859902990027806974956106220727713356894616939754126866094891601184422394254200246670859222897169666762975868371318243532165437327451313380934707471 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_16 : Fills candidates l6chunk16p5 := fi 3153199640898364681059317283126541363882084633356039968359409584280035772780555195007565920201986122494676789724659937993479999286437314539785659348427509921180073507138838946463229740477574353005237615046580144528142451443291913669388227582418280159807498738318500191640011978201420614974016291435494551319161725415496303339518870716579743807801532450169225542580777833064415863801397274895 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_17 : Fills candidates l6chunk17p5 := fi 3152406036068521520629298972849564578765572664534440100957173152489109551740643884732641553785321530824948189816202228895884733495181830449808447548262736919094249826129322710598562308117027264816862682970148150675526137670420314158930723138794698319858700765285963442045512439622619529484358910896713813511116656057997452647081399762401085431874271862856854414697361598673794189464925006095 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_18 : Fills candidates l6chunk18p5 := fi 3153199640898364681059678381001157665829454964829718049473236774592671792213376012997447464159871029831701430605114626790282117245841992668850483812438588752051382725724636936750579723684481991503146650345919926676391662876377799986944845985708906873079498215817693841054974638470078324975022743174549614499150667927336202782201439213738037528814191474039685056194230531442790446083268569359 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_19 : Fills candidates l6chunk19p5 := fi 3153199640898365553702429877017497114663315541970225847201007568678296600068671390535191245251077043873080415663623015798604448384000241265455531089388428890916681436757161984197389673510614389944661995630898471922351364814379288279655370817534376141031738361833158433278299776957930040853995719889946244394175261068752351630696136572508227226470765184875340704996817031162770007875445745935 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_20 : Fills candidates l6chunk20p5 := fi 3139082256619098396191633226147832608876504892806663601568533523527384908441698752583226505868628472208408049536549853465298005866931221466014296923241123888203796450719179546124855535570742391901936108539197115736044991469639058541989111149402499068483707818119869195616896138246946159314346269503904315682073902653036820495796560156694551590485394173590806269864163914433248507253810163410 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_21 : Fills candidates l6chunk21p5 := fi 5817161837831147784313912368256531854117201540208271510617629986273092106263522320763549562742560633714485600999319042923901298937138194838080858233529351402497660840899276807944451759395302290602004088540789595915296574125183692795190004035731160121589339472069530117828419456225810053136146125174234246815534648621473992038011725844351877627057349660344675635190085820110535808216757112530 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_22 : Fills candidates l6chunk22p5 := fi 5817161837831147784313912368256531854117201540208271510617629986272479365066987991422128749318973297657046484780393015224324153772818949773887741376960930997345794087357932131450655318856258200488940170863917286605065622423161265148021843343080807637562179096594341954874964274681925564461927247147109439674157677073082326833778253354021976243112417364320900010175098653464472366503207143905 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_23 : Fills candidates l6chunk23p5 := fi 7416015426251154091569972539957390530116836734314749564570685590521846654926986625895850260849886423936386854030475990201261900708006566131727951344111292245558867744185244945210994644257325087196780187192707710763212490032437546519891805844824968102269233430252149923318650927316040699028699575924664837240505319091996848680486363536037334889461871878311296247085604925582477357703557843425 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_24 : Fills candidates l6chunk24p5 := fi 8095528184884981677450827882216975925256972977754940438696453325347210088737780809593527354101324552996134229577821414568332379590242035754782321511675869456058359619647035622191568662130287876980214804136616301008456028364404706857268816305746299258985337046010451020100461811720447655460495228684153421424284416872011097647698592897550716699231389800069766958803768235115546314360982112737 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_25 : Fills candidates l6chunk25p5 := fi 10692819483434071389080635742736428619000248321946709936938319331423300698535171432669462301761284601787651131220001694038332325057155034604015148047755523111507411848375026458330981205223486901330467893963559814508042325840779693793884867662333442897250852582774575587379955107088176223709023309672443753261470646048674172288627250826021932314471910236281419287629010558800665898220768856750 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_26 : Fills candidates l6chunk26p5 := fi 10692819483434071389080635742736428619000238463882761804266008449156403459567236379310738501841570798819591634453131598025588275327418978233631739576966415093232174054740532802704264488404781923968911660400363805032849080767247510761107550694998014534145370950285285893739367918546151053459194101104443103746899595995183862554067388589383621034742122427569853227587380563606215902508892350950 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_27 : Fills candidates l6chunk27p5 := fi 5830184774904701648567662542885172249877815390319388941829074777200732599389775125239623517260040461784466200857188247179754720997645465560973717696716795681489866804983775158819107203337874285369483586403144696820485081131114396874920375667232559473903161314086129237473336080408636749729611075598319451403130614738208498488612614644279868956992886967023925645808856566600172505112107608550 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_28 : Fills candidates l6chunk28p5 := fi 5617581668346292658424523094557952589557755698210008913522807166790723782935821663137662614479214355576081708950193253636868293841668081491519133138107681501148875981072225081616298971731619639667001113440568617528446763869056651674245195808739807790031653202782502310234699197683547542151272518118086728899171269478030426908623169748878727493531662762515011720819680191204081808957784254950 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_29 : Fills candidates l6chunk29p5 := fi 10692770696049346460419131915397247500455289451430243292478273417167652638695509311547227860936705876841523418539083408124958688801557786598641987796282044743569684626939558557519894429091801196331614219988839737023085898689723950128517018970923613746437402673094080188682900242752329941813221868700412035341327464655841006538213144585822166827646320983781450898688266834913838018787339004590 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_30 : Fills candidates l6chunk30p5 := fi 5830233561884301698846158136891555263719937744076825743062538490423910136893433821413218221905328414963512607091229431145266485893837578134647484021183625054931799243547200167489319515521253606846885399708363543230732241666536161752870541111152681840438951289902467109780962723584615693013251988273898570845433484065056648693245038030883315181914610518237338851944474866562750222139642907110 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_31 : Fills candidates l6chunk31p5 := fi 5816909770723308255898640159049705211304727741466026528749617726928173873105575102679979351245495993054123300969087359494537300382938700086675461622298202040851885577253291239382979447532462328728154141986448619526649613926066428364420532581819083939776935948522533553606399766629789564458700034357312044266557221953520188915680172404304460491530309337269211377697077312386696605751657662950 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_32 : Fills candidates l6chunk32p5 := fi 5603981428001298262821233354057496847287920523729522125191470996639079193671008206518864822621797162945588262015734048551741349949904288008754523083776731057161311130214194552496159621820245082705718497937611247693260593298191345668881636826139907518555127942317968060133213852002282158607403639385879007875955378573674345987893610155549324977220238800336312109314517458962373758579784321505 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_33 : Fills candidates l6chunk33p5 := fi 3778716289557569500879229918643441143051686533649381578664369814437551602695735618646954634329473662458150864884482822887007002015530995875617812109237081192528442740977368861234653521139831329301276295280813964056619573627925585021838030529878024795250177681782654105457369209171274168243987668637940668995471964027695257837493927477544660287048699280771196378611895175037349284596854065633 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_34 : Fills candidates l6chunk34p5 := fi 10692770696049346460419131915397247500451716987504661023621203557203182083983251528710421686314008539816615832938229289716223837866145637467505944528179755162359101216749823448998717025404931174303371784541763395358845445445231234786457293496198359957260013434252596917951152626644240465976114564231416700529111636745533330766473255949068510125328561627115631578083979073408896162049922730475 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_35 : Fills candidates l6chunk35p5 := fi 10692819483231508949789836594633152563897744463025264846025293143699666110830032483630907965778236449392399284639476071644859456397980795939251102788152723218354294645933661149932603263162631329753238362161911115102451517127376295950462397276932200516837540090614070802943584369379948832576444408125082891967683731790029614118713258247317054144886006908151647228443213248862023255262997285350 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_36 : Fills candidates l6chunk36p5 := fi 5817161831875681211744400954570141869302078645218976723073703533132632074845792511313793792555928484475358650816477375434976902226567484077812500418618132291373009612074866661103786291225670421072386502498280901281776821942449311557538887822904291748721735137852856268817037242676374932901277088531463230902699155352949514133740451550156358032644053478668592341580568140931635390628421208550 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_37 : Fills candidates l6chunk37p5 := fi 5830233561884301698845819915886922053229491935019661617360766226343606986343533941222395675107143765348763324234496774819567817029280611200388088403773666646671045987567463204610183083809236782867042581261644881410607835353433459730208705967349608052051603351262366780696086241641635642874380251257288386499182728030978236042154544505416147106306055826273017203263329050757223011465968257505 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_38 : Fills candidates l6chunk38p5 := fi 3885213819780414584455561734572319239297342140760529899900059161962040449064344240558485854746977741236438255181080022327537760227482730980368430780416117016942800056910738836669452840078100458424050921060713306323368429254469614449939295940704581014641218424923607491778333441422454751135184299705202742977054311601274702352372711534032430410275159646573035676870663950544876891203504998886 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_39 : Fills candidates l6chunk39p5 := fi 10267304270736734021078563810209588671998190739593836369764677600299656299117427360225832602884863662858690604532676855237627687488096775649125062559114494544880637897826321383535624372876839042911463242393133859085698369734019266738341696323431563975697116143585547153371093936543889730818756678327965297423056091080887084341022016787794286864374038572025485538793572395068516963752243843060 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_40 : Fills candidates l6chunk40p5 := fi 10800255456621721850098004950575280813473626467794520880952658651443282515226830314638892927996423760278439615424685851061104075253076718329661919979774439575609181480063852091669742249739503726603954683990471580445596176288929884785136868333677351499721475258702058641184760091205543610521676372076700585748109692274823779872146165751683190731404914107300060162329845880513097024106847487536 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_41 : Fills candidates l6chunk41p5 := fi 10680341336568480149240045079614471428766231865655232690325684304912233266916068696794956317231850011185135459725131426256667442172290364766484853941049702299402823841681601699654889064302149563589254732897984161352441550279066987107918966840605543353108461068395315316635326746034769185648631110457951867700260457113423999804391063865259089240689668847706943264318697254782045192437396014640 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_42 : Fills candidates l6chunk42p5 := fi 2965845448135290995873946044998842408048152885047265822469856144346890209544515647799405550486667062251328982848743620908734793636575674507755653461046748602088245515640607816743446352654696105332185095009749055637308668647519873406829523043797056454069080012440823713515729665589470870693303815940703591675972040110154397724642910969318843297051266480216707984593328934024308495393298900573 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_43 : Fills candidates l6chunk43p5 := fi 10693665186482613388696065864885903882767678088119130894508186259810845718830990391567382183512525586233121114994254980189384005188597888089740003134029163066123487458074142310202071968364799022707262179252804282403293088297594023930713963601819625663766146869527096103552670208696658177335965382869648957056529027675411566063736902899746533674702479221893658702400081825377098133868693489255 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_44 : Fills candidates l6chunk44p5 := fi 10693665186482613388784195651835553866653068268796486549019586613825606131482254252753469112563964134324915572895860794923424922102434093409869546028704100240699928732775845994845225273626537852227000851358004396644583049601555447564788662948866608912378626575431545676337944640654907870943410468497546636933526711204912756129781328356103545160536219000623778382520460823444887707105014605410 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_45 : Fills candidates l6chunk45p5 := fi 5830184833462427165912596176931345660774172758906311539419480252819316876917688495395256944849384216486534016564598753137779968107378242063879102434053592354538274517736859653462630305676120690170175294594684889046558608887572461252032475907986475398571799830690058145293437408422983118797715631892955262127644016554626774494580640816844042499553209342360312093109800060195352586071057393250 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_46 : Fills candidates l6chunk46p5 := fi 10813384063701610258246618008954003301081999877958994562764081464168738417818074154131492003231331630381571620880177975505267752444323437150592328543606043944077534527425794991187094331308118124039722933061511035424535413096853457338847244345118552885416059522217962449695113031318781703527464707285572108812822332838272648265162672292975564759321101193014973422113223346301842445937396180578 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_47 : Fills candidates l6chunk47p5 := fi 2752692646049569991531623639497163164153225478869080195917505833239424199343042373218226383290442541943831333971890897130699266562779743682494749948464967662507245330358396513906333350183213617481292239021008099367155357331458961643491645729226892397965048333509522713535290242576635102920891298471286583258186643594909570089400075896283231886960890016490205683564571520518460861901269164039 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_48 : Fills candidates l6chunk48p5 := fi 5976653722668790015133635646436262927110004186432505512634811646664404355779194348056611257649703285919349136129664781249403846036347897641388801564278975426665268703191255056347695152840351924496206017523848707813440902146208116742080295993782695165048967115865166665314837155112441453459291896617272474972711875455907071054894892867094996661748633823755906700608471062118616687509261174325 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_49 : Fills candidates l6chunk49p5 := fi 9281344585789582144823315674187105083049534391810649551223835380886474183076136251632833568995444408970432930410519173155785827285417255673080022789632780334947627143847277102305599995168026959614434093361142502457571963823286111695198425053872626562125724027876647811654313490069893772812543203936192605634404793325089813317834827678420850243527814424605938761149531977310563642501618532360 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_50 : Fills candidates l6chunk50p5 := fi 2979770936365610554240934934435379852026931982621042513614480818763382520750823485411847888922796094581762330373037298454560213250140472248243232200783574762312627683548286121721905975838788171993695538389085963554509622026285590676608658924579975023331614004921287536239123407744058502496557174857557672308499342402816781591667531309540013879050437034187766114231020439550813607805759475705 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_51 : Fills candidates l6chunk51p5 := fi 10547103600646555534267576416962419488882774695724682869461783352285284768553590613081924788175452951868664491541202193000420121370970603627778311350916895208156978633584567367335225879803384155636536760552354433342984864022699232404911952293351586444261521405994350592745747779712492296638099039874750953845049002569337430614965106908686962136865589565102485293780012824031875095684593403445 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_52 : Fills candidates l6chunk52p5 := fi 7775144383077509648303249274233271374310653397215978275267707099167459375539219826539885897276722607523435387248798607449666828012238432466127354319687069503391577451454038584466501780853419258225165571163874533482715767629581619284983045091303157587440110127421917042472157867304977143074024411557489377823172165396953122214308299248602048090660002188396672064326906547871986071751474243130 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_53 : Fills candidates l6chunk53p5 := fi 10547103643329871357383919367473784176992575631160774141213780821981862040256824786634283932025642462971227871102608274568675206040385879323223076666739903389256386934871140767297638227827086145615485891396655587943341548104278107393397369527149859627869288236771981265373992881769842435764603282652470625191189238079056236711575087227351205352271035177027382541897390247346838269733265393205 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_54 : Fills candidates l6chunk54p5 := fi 3418881532121915822714765724222332906095070300574916188675576565749301787365445151618111237700222517938954046264382189099361583537056412687836974973173217264351193241850986709582250320705445492277356030467165255071625767813771906239613870603389814814922216280335717097026966087302743036503322693022641821549645335982330196897101532346032351957017162720062080960891630775422354880226419721781 [2,3,0,1,5,7,4,6,10,11,8,9,13,15,12,14] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_55 : Fills candidates l6chunk55p5 := fi 10706715757520027465353325653200546367577726740483577420415785466808430444155884701565766960647105903415194833716994153782040526973280557346502436503275953862423858490312594142696024355129219328027435679497667479788585713853234391825991251555790997398954099212410659481557372651038577452043466339606279153653911578759651350225313308239467073639640119756585352734545973433731137080215345096290 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_56 : Fills candidates l6chunk56p5 := fi 7442249936030079111044862394869527168025004020906100823769174366466915862540579271978241346364641150590497530271147008122405924043000339664359045157175307377381393285537770600687454364660710527051521052119845762248833679809373674742428819269983812203217404883077918603472750483333924300890795999140685174738751045347769941863447578500465783937194514925058389710839590353036838380164015253095 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_57 : Fills candidates l6chunk57p5 := fi 3498824200475355927009912870055125914260496931433592109197331429513378321291868133817963529450104276588991812247400502330098982213447416755528683493273967350525187150174541616477869077260448040702999372952998765189329177155810993390948252293808985342718459617254874008602596621578504496036304417391918582367612484067458733903122550407437633490795768905685263252793456136841461067848866391650 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_58 : Fills candidates l6chunk58p5 := fi 7775142779477891830002267506489311698445093081136613850264889564615622690761939541016806379813830765729711415915728514035630510623280014915886222386205353614493834648212980189013326790407163496279877862224942978357562189061349558302335438575445950031987621711763451304848606967219834006120207821087682626273163843427244184389315470184516794738315094298072875615723391281777688719584805520954 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_59 : Fills candidates l6chunk59p5 := fi 7775142779477891830129739353600826727424564729561937466282555964303279670687377636371834560893472307429558190491306559844275618268537582544623111635738449628468701945355304104677799313203005993182328155238603553132507641206923582569856516410705943915944654247684522906398843243504463311212313755051534479664012542875125154918164479935663460633414210298493640674108711441281725383478338340405 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_60 : Fills candidates l6chunk60p5 := fi 8095528214665950267366481448400682907672423602800971318118020500924679083355415776706444075915608372106010542159438442473875235946834805440323770241309307923195434535380147990674044141947178811589634108301822205673388236404536960471855873019662542740666087436026658314397113603075023955208816598120007491533428581247901296366788058575983990667875396834509067750257644169657450830974392682037 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_61 : Fills candidates l6chunk61p5 := fi 2979769309924466615815723225663213361874613795882131207804676292219186172167960221270677937410922276667378356687168849429425543161054685920159266988356284292615859307837785367481210555516966778616415468638580670084676457182691601709703709341237722453870541090404910685561282320188311316931264422475550050952894735485589102438599579994789808403423308125928325432458174518412458256927896274490 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_62 : Fills candidates l6chunk62p5 := fi 2965873094205184223840932643897833288546408977667899347391504588551520579786430463355956073628164485064362244071455435930046187662682093823591822716248099853752325317163678534352141540890659630824585353211259473210079104231261376100417952054949550603098378885013342770209490022684285078551426804777696933975140928900913375772769128264360608610713107382972264861022745932109997771761520176595 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_63 : Fills candidates l6chunk63p5 := fi 2952549294110990922010260942804217356721203512284318824977744649645706842663198100248889443529518120209713910304361077381557520429409583653163791090075630947023613957216277884046649529893253058257804449895751074030266958215192098843409231597815455353404831219427613785054206153421667713906499760070312450332892835829861480617001358196710446942707301582543177874910343448015832768215943439925 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_64 : Fills candidates l6chunk64p5 := fi 10692819541991796906149338021517187837019996043790428795604309187679860186915773327585854357017820311522437749376142537058697608235860258082846965884534765017139528190985153349757807548314519529214264401225910993364050234031171529420343614189004784034315120102868207256547115281342649432130904401576095401263079912807570020036659599132412174743106587833702610368430205824347786207026189706800 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_65 : Fills candidates l6chunk65p5 := fi 7428766719412457394955293294648277176573002200151133957109194235394352232245384592170940762281897541180663040520568085189677681723462540435775778278286899416081192040028907211667936936992700844644255160070935082528074778536343264777481151767676540444755816630845287370435762222363755908809907819916184009821876602645011804204553288673921132060599864295774363766853903924084144034862783555170 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_66 : Fills candidates l6chunk66p5 := fi 10692770754618582583870609083875167937012897135907084324093832842081343780942362898226317097456116424989114024831707266438511310189043571785152507300718929019097586338810616325086724756753931579796551887700909179642736865465179832368148140808584839238359052827658364245388161764494746394244374398922338021684196313286285260526519093365469867196023635125880067809429862233056991923404173952560 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_67 : Fills candidates l6chunk67p5 := fi 10692819541800745073439933579517327640541726474645002040576678592392490120383226917225469851938167558193564858458795555669002845824293584249094892349551413493872781998026996476973080440187022665096789673098538304015563279439420423938720255873189678574897505291401166559002510637608486658526968487284661046071925101221552604806440551824623573721126230158129113836939490746992360353657919432290 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_68 : Fills candidates l6chunk68p5 := fi 10679446898940034605083876849663959629498678267311359334336747612651301588340090595822063445609627609214089186432708100647376748065892590177871210818342200726345604840968699931058306529669197825796595114203396341490611541299457455223674104285067107324531489087207966424272389382916832475811991148975990961256884744377710366164209576552113832768594300003001358782294786459135451833342425359970 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_69 : Fills candidates l6chunk69p5 := fi 7442249946949768753487553234679635203616177802279383893591094673919084686557490188809610430290694833440578006361872634559332657838105155771352623330544467203808987596233835329878260852908423663879417717008042384723243129977707431304799619759202912219531030906379608812720076317210968734662877840802049815642257207095260292009109031518233004437874771334497171959882225583326467768774764062301 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_70 : Fills candidates l6chunk70p5 := fi 7762433622244520422906891703039183779500964353848581317780356164872432317208766611251095419490888902625368464593897715825196786871358257241996700664745089573359331911203418447836041997454373021740442204678493024888378324145930444766993683219268336894167658621814795450461434698907655369435678636958695884498207534513794947952057347401751573909701969470187696433318772063825792092805534797817 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_71 : Fills candidates l6chunk71p5 := fi 7429339155683165413002825493194648989239165294553981054975394640872026485611498456759761751354468815570200125819012754541762597700357530737702273032473744604605077161798796097986327143630298425809631542136264918585311968843200973815349162971363457868262440544271449220919294579408065744053087987886263458132248751009806532146642816684964130778614460360486600446648788111693018691199197728761 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_72 : Fills candidates l6chunk72p5 := fi 6296817956349146007985447763129089844541798456218900792496787844222493332918217258930022721763375423160883002861423021054943513034512041679985844731244398838772322033603305761685718293549756934878256334615984678194548697812206996291326751287238672424697510261937308651610883269568025983804611917032329961883206000961553887138883762027336116047920043984046611942411317195670991966131011325940 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_73 : Fills candidates l6chunk73p5 := fi 2965845448135290995825195785299468624142128402252319641105365527024298054265944309193124744278313233033438881788644047463576210943993456794248916638147247602400825992703632689447588518006076700921324778713578216898679565859033530291509795108291317645751740869548943702513587812937671625493480721401582489829826296497973114650747054852280653309309020706518946858925130088657159433495100485070 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_74 : Fills candidates l6chunk74p5 := fi 2952955853962345000260106731763701984038816949181216572811372542492666167437969954672445675404504324503127566595561612944566023542899199815789136096114962340662329306941587913304702845071738706210446702140537654142672971785878356289192080562141105872319540342069103130286799808388398063970119485480053252730568663639147025483070689116705279868052442041468815210453981365292044148160435021365 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_75 : Fills candidates l6chunk75p5 := fi 7442249947151386111501188835961832813295994027099390460946068466607515801880169228747775172527945629114430157695435217005134644538559482553659760188361499095459552943284364523836651122217600759159645678466149791750509602568141642068845989538729642264747759786563894536958361454439693075301263975979014573927909283782749074937859777719182011336643694794507785286500913940493444487059643788745 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_76 : Fills candidates l6chunk76p5 := fi 7775142779477891830129739353600826727430407312890021026178680838012189489899815934740057344388690923846101048227809901653562037977684180351971944336289656929017358607672930200259579152248440141559619958235486195303109866077055618771309444623988454915884773161667145389643962573799736438995239245223517559121771065874902350436394778712106320882354549220889307200734385973889114757892395525730 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_77 : Fills candidates l6chunk77p5 := fi 5803838088952512535489504870845023429917095367602546367997645954468482523610404070410367318673536060742348802882321837941868249503835977684254403809279620062989244000287135488171983771464314414713263971428438641089421803688561390957407184688274709135496020414033005512716041811798538735513887291502810407893371255779518653568239676467472995124836457739421756706069319338117007031303215214030 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_78 : Fills candidates l6chunk78p5 := fi 5830233561487221628376181874391184331270432151283087677474234591311571592570725045018679311241128443535366705467503037892606868647698410068762632646853750975955199674583427996098913631522710710385554507447293726399993611561228769422667214223827732776224296738106464850868909570755308499226022804844340371356619118863009294696047720197201608675652850547721724333871216575401477330020217063055 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_79 : Fills candidates l6chunk79p5 := fi 10693665060655589320987302704638794328969654690299391396873898758889268745872262956032818609250124549927818958778784298752549272036076807404291937104449740927669702754865682428155197960975436695830805671982085113236635975240106099777642822035712384794044632761136869885800814629031507208829830652912712675302529613145115254287836932299672410672614579308839399126793971788541661593818461587097 [20,22,21,23,16,18,17,19,26,30,27,31,24,28,25,29,65,69,67,71,64,68,66,70,76,78,77,79,72,74,73,75,82,86,83,87,80,84,81,85,89,93,91,95,88,92,90,94] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_80 : Fills candidates l6chunk80p5 := fi 5803838058182601913548881767139976140460854216252292949434479555615887782058081643655677841434618029421336974138577028062317481271162554811522664550183617491405147417725064564969290243295550138917568533465595267436520792483848495977608270720108312875541137031735407649096052266749465131241226498056549607347922771524782749542392000796395318053747419474947860290282518359514572054274128430745 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_81 : Fills candidates l6chunk81p5 := fi 7416015412156550286915971729164852029936439284338383046371367171177096693401967161823224729413519477513184178309409672533407363306527220529627621609749466854938192142224336572168371919689523550535567075735837118019498012121685288093570493641789114811539879178950883840357287457797639181057498583315005789418861224123546581399039216708618235506031442769433969851418040776519887454738523817620 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_82 : Fills candidates l6chunk82p5 := fi 3099110871025772550422882482086415236990699569191145415419757849673890605964169794581235534765737219473478218829144592955301504017683979720227827451034327790132933133824197898721562264219798661049351677210531570653104856269126862228910549084096127204772017813986516373231863055804357886768356304014077165659486498038412992437074741023012538795180854794018104004369156958331828923963054886250 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_83 : Fills candidates l6chunk83p5 := fi 6470506870505885761080704733072390987551162263426720924825922416674805161156935270293870362602341265255509397929607446713287193783268921418866090225793197350103424827424207501006855038484468349239337073183968982604118834552436238164300410309837702945075324223231063077592768782689104944327838450292577576754142707209449180292900493100092256338467465534984289246561647547568011374250639060330 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_84 : Fills candidates l6chunk84p5 := fi 7775599712253593749228834696061936753270303909106559875416151613876355857482377332708526856354232499013715794502675534428361752377284967483294589857115577602452798591514710089843203991349096083502076422998291099043820863895061504939640185840052923646228480090325750896548856868974842643238833122995798107302348619836215372874831675223320025490948995030305107940094036838019271260388137503761 [100,102,101,103,96,98,97,99,106,110,107,111,104,108,105,109,113,117,115,128,112,116,114,118,133,135,134,136,129,131,130,132,139,143,140,144,137,141,138,142,146,150,148,152,145,149,147,151] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_85 : Fills candidates l6chunk85p5 := fi 7415899949158765731696768867110956625212247310836577698216250351228949631606886113266304333941282203397001368970024969321354455790122295574767426336894764384400415751642791066238177134210968925182537681730593362381949469234814806239679421567802677132417155903753526926335711339010986197826448927348282449609275211249727092694845196910917715006098009578653783252069479652351961140119682772330 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_86 : Fills candidates l6chunk86p5 := fi 7415899949158765731696771997123817625052588392445052047172346420470444529852210877176356446959473566528136633211636660304081359884167936166435408738907554521802654355765608093851119480533686484232445793109697023165649579243160321296553566839545643460224701656852398913818723484249053139441253939924627833441371343398880656545041042962908051796005363185761233528291099163361912557693435850090 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_87 : Fills candidates l6chunk87p5 := fi 8881631148723365493445455458927560172191901624143810321837993154002504890694117780095897224029289253177648455472649896943639332857750591289418893060292102614102356454122572331806822782360276291614413429302017611088799297873177264952735832492490331229396790319354668767057602494813711953990411136915397848139513824400161666043689261299894785340013349865621145638300451627416314228662010252655 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_88 : Fills candidates l6chunk88p5 := fi 2952549294107113517387590581708376598314207209365797641454222784184091741920563443823773101564385647477779022733760573494591110482461624954702293333653775362267440774687295217185983826301852053294998469690150796739151902808790003014578132405392045818697972973548874158994509445348373117744958338132237335207284672543207051764700495531258998432238888832902920747774453816608142355234168204495 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_89 : Fills candidates l6chunk89p5 := fi 6243413845959105483254889031650226815576966958146435326156902325567922418508752789764346903605531663083445656050057924231026626257204504758845250894231724702320611845502115133919320716621934833037524986797313425421444042445216331898750021161459570485903943830309904322346782047620941731657541301773734721513606917862262308566056414560761118181515095928975496775825589189136266810943454014671 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_90 : Fills candidates l6chunk90p5 := fi 2953287647294345216634698975880684095394687826216037120782073315564046005333350616109770912923930543848292938305850704750784345593735662053830745183990324666128938299528507350054045256959942047377466621232551992307431907317937044707362017326400477293225920421358650405737276196594213509874071577100763120003433050076865837320642440344657160934603270114671421479059167237644166684596557176847 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_91 : Fills candidates l6chunk91p5 := fi 5350894638466740913720402756838516987593815002758354885653248055655732347470560048504721831076017183092753084175880866749094578569072269285835529447563543684020503886360686716429170323617404564456644794236772820316461739263390185276186236926805868820689694884035443942688821021059933575963999804759289399971660639151279392166840604331707596490412098216720312128194223670938937516858986949839 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_92 : Fills candidates l6chunk92p5 := fi 8894637800575394130623339088293283469062159815135181356698204582937609471529639329925803858774314969995842633379779942828880783042912229260323909030527628730872884577472847655409734565365126419049515726987084106736146376875171334077326771142271190227378195866054670914796324542702657920100970557569840317438865704745377234108284710715029017780903285932853911722370490857688583639456677340220 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_93 : Fills candidates l6chunk93p5 := fi 8894637800575394130462650617894597079989709022734521236444217757466814820231250079967810286023729714333951442206871103549905487011979009666367835119544757184531248648858673801809873615204220408027651960443070098269814388287477239838551389885160057646094725595629163995371631711774623052458122261559734653277133917709078917631014093498432201707591987736864971676421408868202262125867624475860 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_94 : Fills candidates l6chunk94p5 := fi 8894637800575394130623339088293283469062159815135181356698256315010493188373508291373402795930964739100021184941441037859335171212277452135616101325828487289622564062476826950041322077039381497121317728317846381955055388353992817359999807668583632249510762544085180230444855880745737764366022856029049002159207254455478935374837389298142944284636430382755386809579499460668418630058247892180 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_95 : Fills candidates l6chunk95p5 := fi 9001545157607170698775573387698141234601960350054937297272931785219761543687328033890441741479864642757330181719743598581259360893215314374120969127012254845871581320305798902973728974991285452256578821630405599531233766695004406119287770516873740512083777261457217955314223357285493272703186103112540216006204114917307561888792533538637703094512314813155172600667276364743734836662476909780 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_96 : Fills candidates l6chunk96p5 := fi 8881631148723365493445455458927560172191901391163266159627474650689180070999837197731525334570325436643061640193563431511513459800158226702774357940665283322980322963704115473399584564901555202607010644266846839491577806566123925002442470150761236290222657618441745367436440873425671893114328837037263662422804564568509383061103295122542681593529562881455228969175892400916621345643590190445 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_97 : Fills candidates l6chunk97p5 := fi 2966279622290172509943244537154499325694070017151637649455574769170962033105154043708275689671206865569602402134306454385607903482845243624009272424834451610359312000502789948802999465689497622842127373329628824560902218961907141667922522415547474086310269751777264759926336648450945307968417843797965235436212957370740815262240319212065285902011635313807561217403297550963333560741818232025 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_98 : Fills candidates l6chunk98p5 := fi 8881631189220538186918077619128614302407993731517494113827803726754084681635025719364848933989751041814802062831973701231990658962586717999008686761244507463439407078745502919513482873658266574849966670825217898885704145366661336462152264350628762623422350402532654202905305534948399861472973855040158746261609578460222013477788962765211792922027793986528089047478207226386293544545159441620 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_99 : Fills candidates l6chunk99p5 := fi 7416208972363748577868325601709846785780206570745075053646062486464456241659943764949099575815824642118676865999935102534083688386805839782803798170232706374728585942130762753507394800085806173278819274122628408059142112026197781235323769712360623755098670083553232422271694161919710295892359932689977800537309583765007624024638038905561155547985082991172493337095074201857256374993579896015 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_100 : Fills candidates l6chunk100p5 := fi 8894637800371014227168540949920364943019248459252834474876871931365310551854983281809988623953563726507258372887079069032875862869710438334480336661013237166708311728890096693081200826197531294654594995943513463687979373764322747118195043196458812245657979935124047572631415060695245470450361236739585502375538568557957163544807476869277093333244449933423336816543360960382091711946914923885 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_101 : Fills candidates l6chunk101p5 := fi 8894637800371014227007852479521678553938086726222420910585346635038925353624343188251705257881070529767199391652264071037183128787513822062617351619664798651578456150693979132977367854244147628957607611791342796248107188007830424208720836722449782000496057339724077958995618354375698531570750660622240377093731368407096555170931988586352305257354258356268298194157877937667625932711644064980 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_102 : Fills candidates l6chunk102p5 := fi 8881314032039309312535919453796391169939582399775980458804353297482813478646363727953692894676456739976989039221298786393649896311184721119813316954958358154460316295249776343230340563405487952947869083870426083872024846660687253285641398370088571533189351446697972266772010663281745255036708464324735532942981569219320688422182750304368546158047044426530846398643030522368536762666358893775 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_103 : Fills candidates l6chunk103p5 := fi 7415686885791117691976121542663264886414811438110309149400046334715656344709717948249405661995934520138228964299038526700541878374695406076172610949673455075899196193401561069091938728362388608399930193214091630327957936969905340735838465240862502733605882676930543917221216220142261066595066629616324990214705139470120798285045976900004211867561712643497008581601840540728060319925211983055 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_104 : Fills candidates l6chunk104p5 := fi 8868307407788138942278438850907644322849280312729112861982039216031307632736409659905936442961679582447897238345799911354400733148979795252625608710431419585370459479089591471125522842155230925580256981980104911673607436395941270606650167936780201879547016389238861933215496275134320704594074877771527448412540101752688049691400828934696725147398942765523357087030863468271659640180501775855 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_105 : Fills candidates l6chunk105p5 := fi 7762433712568370926751614533890975065749806431366805671412625035593991128529846765612022280192227768729603696690606538267135415908522192441448689160592309816975671310230309924735374580704625364048516916233046278404257759415350285759405834910333829622270819607959139879179179708670762563570788821670319243648177698801831254658227554000250451652726402823659315428153905488462747686829190581680 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_106 : Fills candidates l6chunk106p5 := fi 8881314032039623665208085988047529218783078228210009025119036504590924320206283509886485180579097606277580438002907969429083389914866361229327884307178128251509052627258681523638695648436850524028628401135872625472125522977024211785523355114597926264401517772940228988364052067214193754452237395914823754004890938673426218452654660663561934609637023768620883178367708235852984376232969095254 [157,159,158,160,153,155,154,156,163,167,164,168,161,165,162,166,170,174,172,176,169,173,171,175] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_107 : Fills candidates l6chunk107p5 := fi 7762433712568370926621603498706691791264360389167932099322601126901393416410068779098447597569991963857383605122800816503069743213312622814527074080047517964104664381136082679823683468914259369681297259739834502716019690986419063911633615678570861833614125621132827667908211595144268141092021014149367546250634099332486387978279136417485023420275943348485019586821000071177705010655946008662 [181,192,182,193,177,179,178,180,196,200,197,201,194,198,195,199,203,207,205,209,202,206,204,208] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_108 : Fills candidates l6chunk108p5 := fi 6017018578205715567723045082977477924713449676425375289949275394699863610812560632971239883879814256683110692540664185789075832485582060860882386048754839850563418731050012230065038357079768248759426980412632804125239583329730994228388174548618237344177436421921284320892038270756831981455096176384956121067458487012290789955204727091293917230311677708477891260251421135179223096634053004725 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_109 : Fills candidates l6chunk109p5 := fi 5963723497128356706733891021835336196924921092283582006063875354542269142887034370731221789065243251403417900979468365390828163242723350847853569425823300469447200968192656748855254088510948795277269569534495081547814614712678738704669641365085196939938622787899895261573513822430461203975222550515280551270452645882304398132983639529155119124244736787116735713583606767449132241771387439000 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_110 : Fills candidates l6chunk110p5 := fi 7029625858569903176251842015523324064172131804443809936990842152766152106205009124101510589021484129029706556525669392838697103755658723931853846232604538117738380738740888323487263827751533193378981255838173120635604025560418982311163845620002748848763916994672817403620264073069791938533183102999351869025271024966396251989077381392104500624470882091300383169348186141056835168213712125970 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_111 : Fills candidates l6chunk111p5 := fi 6030342316947213729832782869744006978412920574086339089676048341424428625689155712561208734787430040935099861995338575936664573605959484670216188119835657474379715804269875426221499158795055358726870610645491745933055661546068785605159617876774568582635668361815821500614224060980231745786499293936018160450435856317671141434395642365913504519827906237917037756136680103528147933783168312630 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_112 : Fills candidates l6chunk112p5 := fi 6030464367695018986925493539499492557666131487318587160603322322697146845009205430309877950404563435665168609552093611820106684736699579371636464316772444637814328288355505257291984746515184851038391967918121022120926837149305119688211200994743940132195329413453241481599344774522826303602569353442289776604268483818077800703655264532951090093539767882337788510192500596458629008978827487128 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_113 : Fills candidates l6chunk113p5 := fi 6017140546161146024032391922650834490006070966521564622095790752961432544394898386008549108876792374083294628258657489346317779983695411357235248494968773052993173181602974429780416059038071671642710874022564103258060345154463862982737002007802961769701089749615847599388277952894296448159893445568690118202499873809292423763505770452725785847762592027135623861280169561315604822042979681590 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_114 : Fills candidates l6chunk114p5 := fi 4165013275350676242930936216287598874969073532956183136822083892995621361541578197722736545094961299574520552164716625570387057398062233012267454489072411775364556972100072801568363810698285597225363343255505255194295558703470465607436741608667220406271954122900379021920377796277633632453767091514649111192797107510442055491095273491699391024306987292020153711189114095600515365359860925745 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_115 : Fills candidates l6chunk115p5 := fi 6030342316749982518756357194278092943387463356453335670989434619044478412183017027963188933157652966994628791337948073129928429911090685853925036993325712790275879422356829267175050694509007640506128315859414772870876100024019462618927360034636001378299378382616254520222274119063633202737505442950809921653254344700121534838828370524141996241564696638924463078018081393472152379718376114072 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_116 : Fills candidates l6chunk116p5 := fi 6017018578205715567723045083381309936277197770516727026130686878087168244610111871730702197324324152592751666570437015301328451614379948792814842832722187630525663867366562256647547395685769190771453115703699610734046283535179948943964667304870320794176725806305017123644753037005268927849772295231530746334932885472760520154924529910489760188617459408273848262412222513452467685370572047670 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_117 : Fills candidates l6chunk117p5 := fi 6043449806357637999308269039896353379213103909507023085217029979759766950990934357306554052150862537531253818758942471421098931174945284632158453158157177169750336264164690353967234859311590789932871047317914380834318088456736157853257449317940923386251310179144945840115052789967999673863457862880819119189367822007199894083572331093847991027131504507615489468931337642000505941183009654065 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_118 : Fills candidates l6chunk118p5 := fi 6017018578205715567723048389329366219174181444402837947784494184648459651118256842967725532850643917264811509567283059243614281545393850592955779148527624079577431473660916378792925484428077558774040958148157166452007121874265813044889051854035908997123431154598618755613098380708487785266165761133402103325842456163538039802328552789501149362259033636175728972712585259401386768518395807030 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_119 : Fills candidates l6chunk119p5 := fi 6230199068236576115999580843110444547972610327171927836918898769044173682541675820100629069614659170905790830525343355755183251243037824123654185503636234555028403964893152261969526542042225620116480044481563089429062800594069630960671005584687240054515504493261999043618824947920118389667004741854992827951827941213548642729278984668055863497127914951004140737914832634957069236441359140145 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_120 : Fills candidates l6chunk120p5 := fi 6030342365586311191051422426574063575810186098175801108797256650501254464879449778527701804871153016848351009839057317712209268873021945289407196839413235234326290887662280244409279352697686242021068425677002836420391394930097964361983983192538659858120408557431010818053786826287677264944784484654100102268565195575316687755502737122225662895195864562507907325301366301254050278396791058330 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_121 : Fills candidates l6chunk121p5 := fi 4179013570195063003469505524221435868067217047373608731572535599745297828439396394659928098970159130716798489915956506846551868015484777878521784330539952318501354528140842859835711266645482568330052562018907172082252829483390328670803947153009497539321608007176993246952651217749566140268210747842974191676092383166662281224719509383950590279013942112455704564994859861086615833676193122165 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_122 : Fills candidates l6chunk122p5 := fi 5963723412558212372225296129635508636073657885913666472478446799630261286457163782860158793342012785526487346625647322615759159996007148019398843722855713007154590737996313767098647481546971293689290311858001810277076355588504036905894989310443311757551741299362538598288146657731365495431859783997639606401925764400013344749429269965647962772405462324589453788100358804245578818868978347930 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_123 : Fills candidates l6chunk123p5 := fi 6017018578205715907905956688642789647446257813043687724292715352223438754306169782835573845140686137854928552609890213150317720416845834878988834709555903402079963853687063136871196209430089024087350924916056508981515042824121364196486559597682483087917732350912774786926746574283582865096804108489166024295655225137818959066183773199770710816724246774047180184562187233573639933241647294325 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_124 : Fills candidates l6chunk124p5 := fi 3099110831114405083853668504872025435689922614219924870126528165215798469111893917638766236424320659452670426520970388033719104628978314426713086084582554119907563759127594894421878224156818892670381344530356096133611245988340582541538985652943879741410222611676374851133390166501939554916729061232834956961121900543913842239008927390220917470084405322270580806201092805905912169225083725680 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_125 : Fills candidates l6chunk125p5 := fi 6017140546161146364160767815751877278294571460936664189301037550564136853086902007123988817285930747626404780640655780635297563621905171233414015849651750890239285638777120368399336577494978462982774991794535031123077191495685678359492594076578975281670911480206709009833567789010464612630032493638417920155965704158866748723938532512701111803944565323340394976915894855797325877858501742230 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_126 : Fills candidates l6chunk126p5 := fi 6030464367695019327080590615089617532139092917544360551215519032359929217723232458841245400852605640363633622176660585200904845119991079608249934977327757905627428517564589249521686114492695083195524914349119527743596989772290008358777906479185103934124790940822276522016936542335500146403639389335602204182464453031706746976591711311616692526840708909178163520191095905056777321652362758000 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_127 : Fills candidates l6chunk127p5 := fi 6017140546161146364188579038398889399495205478815970874867996015956361987862329546115772909438136826224499684319411911421886553383427987717321587192356557438495723222263293523647901454972620599957101441618500648695555354924299144517153703720129667079053052520974578363102706784918303330409600107956613203139936179831892204645734227528093125316876102766024767062961253863080285939332352395120 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_128 : Fills candidates l6chunk128p5 := fi 6017018578205716960993912987525852846852397139425584263952289931230761413543406798540549770032329926982121444981914871141245200483723748490931288067648522628784079663620661638211236201974944023865027615724060657389738524757408726991032329978175016356929166136550869248185712319255414117238895618407616111421830943642650594541286431618424827357694790145218962397469415493811615859216697042800 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_129 : Fills candidates l6chunk129p5 := fi 112892911033772837026573547243842493675070283870559850018555847784321881023983496556295700318041729280666944458480816565640445981714543086150405433924827380360309705281201313281369510277142716333542701297050738232979452673251956478617497969633232206727175106771193057093027895668472326881196613255650121916288154229580865869589437285090327962009114084552148561865556668004 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem layerDone6 : Fills DiffWalk.Orbit.Batch3.candidates layer6 := by
  unfold layer6
  refine joinGroups filled6_0 ?_
  refine joinGroups filled6_1 ?_
  refine joinGroups filled6_2 ?_
  refine joinGroups filled6_3 ?_
  refine joinGroups filled6_4 ?_
  refine joinGroups filled6_5 ?_
  refine joinGroups filled6_6 ?_
  refine joinGroups filled6_7 ?_
  refine joinGroups filled6_8 ?_
  refine joinGroups filled6_9 ?_
  refine joinGroups filled6_10 ?_
  refine joinGroups filled6_11 ?_
  refine joinGroups filled6_12 ?_
  refine joinGroups filled6_13 ?_
  refine joinGroups filled6_14 ?_
  refine joinGroups filled6_15 ?_
  refine joinGroups filled6_16 ?_
  refine joinGroups filled6_17 ?_
  refine joinGroups filled6_18 ?_
  refine joinGroups filled6_19 ?_
  refine joinGroups filled6_20 ?_
  refine joinGroups filled6_21 ?_
  refine joinGroups filled6_22 ?_
  refine joinGroups filled6_23 ?_
  refine joinGroups filled6_24 ?_
  refine joinGroups filled6_25 ?_
  refine joinGroups filled6_26 ?_
  refine joinGroups filled6_27 ?_
  refine joinGroups filled6_28 ?_
  refine joinGroups filled6_29 ?_
  refine joinGroups filled6_30 ?_
  refine joinGroups filled6_31 ?_
  refine joinGroups filled6_32 ?_
  refine joinGroups filled6_33 ?_
  refine joinGroups filled6_34 ?_
  refine joinGroups filled6_35 ?_
  refine joinGroups filled6_36 ?_
  refine joinGroups filled6_37 ?_
  refine joinGroups filled6_38 ?_
  refine joinGroups filled6_39 ?_
  refine joinGroups filled6_40 ?_
  refine joinGroups filled6_41 ?_
  refine joinGroups filled6_42 ?_
  refine joinGroups filled6_43 ?_
  refine joinGroups filled6_44 ?_
  refine joinGroups filled6_45 ?_
  refine joinGroups filled6_46 ?_
  refine joinGroups filled6_47 ?_
  refine joinGroups filled6_48 ?_
  refine joinGroups filled6_49 ?_
  refine joinGroups filled6_50 ?_
  refine joinGroups filled6_51 ?_
  refine joinGroups filled6_52 ?_
  refine joinGroups filled6_53 ?_
  refine joinGroups filled6_54 ?_
  refine joinGroups filled6_55 ?_
  refine joinGroups filled6_56 ?_
  refine joinGroups filled6_57 ?_
  refine joinGroups filled6_58 ?_
  refine joinGroups filled6_59 ?_
  refine joinGroups filled6_60 ?_
  refine joinGroups filled6_61 ?_
  refine joinGroups filled6_62 ?_
  refine joinGroups filled6_63 ?_
  refine joinGroups filled6_64 ?_
  refine joinGroups filled6_65 ?_
  refine joinGroups filled6_66 ?_
  refine joinGroups filled6_67 ?_
  refine joinGroups filled6_68 ?_
  refine joinGroups filled6_69 ?_
  refine joinGroups filled6_70 ?_
  refine joinGroups filled6_71 ?_
  refine joinGroups filled6_72 ?_
  refine joinGroups filled6_73 ?_
  refine joinGroups filled6_74 ?_
  refine joinGroups filled6_75 ?_
  refine joinGroups filled6_76 ?_
  refine joinGroups filled6_77 ?_
  refine joinGroups filled6_78 ?_
  refine joinGroups filled6_79 ?_
  refine joinGroups filled6_80 ?_
  refine joinGroups filled6_81 ?_
  refine joinGroups filled6_82 ?_
  refine joinGroups filled6_83 ?_
  refine joinGroups filled6_84 ?_
  refine joinGroups filled6_85 ?_
  refine joinGroups filled6_86 ?_
  refine joinGroups filled6_87 ?_
  refine joinGroups filled6_88 ?_
  refine joinGroups filled6_89 ?_
  refine joinGroups filled6_90 ?_
  refine joinGroups filled6_91 ?_
  refine joinGroups filled6_92 ?_
  refine joinGroups filled6_93 ?_
  refine joinGroups filled6_94 ?_
  refine joinGroups filled6_95 ?_
  refine joinGroups filled6_96 ?_
  refine joinGroups filled6_97 ?_
  refine joinGroups filled6_98 ?_
  refine joinGroups filled6_99 ?_
  refine joinGroups filled6_100 ?_
  refine joinGroups filled6_101 ?_
  refine joinGroups filled6_102 ?_
  refine joinGroups filled6_103 ?_
  refine joinGroups filled6_104 ?_
  refine joinGroups filled6_105 ?_
  refine joinGroups filled6_106 ?_
  refine joinGroups filled6_107 ?_
  refine joinGroups filled6_108 ?_
  refine joinGroups filled6_109 ?_
  refine joinGroups filled6_110 ?_
  refine joinGroups filled6_111 ?_
  refine joinGroups filled6_112 ?_
  refine joinGroups filled6_113 ?_
  refine joinGroups filled6_114 ?_
  refine joinGroups filled6_115 ?_
  refine joinGroups filled6_116 ?_
  refine joinGroups filled6_117 ?_
  refine joinGroups filled6_118 ?_
  refine joinGroups filled6_119 ?_
  refine joinGroups filled6_120 ?_
  refine joinGroups filled6_121 ?_
  refine joinGroups filled6_122 ?_
  refine joinGroups filled6_123 ?_
  refine joinGroups filled6_124 ?_
  refine joinGroups filled6_125 ?_
  refine joinGroups filled6_126 ?_
  refine joinGroups filled6_127 ?_
  refine joinGroups filled6_128 ?_
  refine joinGroups filled6_129 ?_
  intro x h; contradiction
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem covered : Fills DiffWalk.Orbit.Batch3.candidates layers := by
  unfold layers groups
  refine joinGroups layerDone6 ?_
  intro x h; contradiction
end DiffWalk.Fill
end

section
section
namespace DiffWalk.Pruned

/- A selected cell occupies the low bit of its seven-bit field. -/
namespace TripleMasks
def u1 (a : Nat) := Nat.shiftLeft 1 (7*a)
def u2 (a b : Nat) := Nat.lor (u1 a) (u1 b)
def u3 (a b c : Nat) := Nat.lor (u2 a b) (u1 c)
def u4 (a b c d : Nat) := Nat.lor (u2 a b) (u2 c d)
def u5 (a b c d e : Nat) := Nat.lor (u3 a b c) (u2 d e)
def b00 := 0x7efbf1fbf7effefcf2fdfbf7ff3cf87efdfbf7efdfbffdf7dbf7efff7df7e9fbf7fefd79f0fdfbff5e7c3f
def b01 := 0x7efbf1fbf7effefcf2fdfbf7ff3cf87efdfbf7efdfbffdefd3f7efff7df5e5fbf7ff7df9f0fdfbff7ebc3f
def b02 := 0x7efbedfbf7effefbf2fdfbf7fefcf87efdfbf7efdfbffdf7e3f7efff7df9e9fbf7ff3d79f0fdfbff5e7c3f
def b03 := 0x7efbedfbf7effefbf2fdfbf7fefcf87efdfbf7efdfbffdf3d3f7efff7df5e5fbf7ff7e79f0fdfbff9ebc3f
def b04 := 0x7efbe9fbf7effefaf2fdfbf7febcf87efdfbf7efdfbffdf7e3f7efff7df9edfbf7ff3df9f0fdfbff7e7c3f
def b05 := 0x7efbe9fbf7effefaf2fdfbf7febcf87efdfbf7efdfbffdf3dbf7efff7df7e5fbf7ff7e79f0fdfbff9efc3f
def b0L := 0x7ef9edfbf7effe7bf4fdfbf7fefd787efdfbf7efdfbffdf7e3f7efff7df5e5fbf7ff7e79f0fdfbff5e7c3f
def b0M := 0x7ef9edfbf7effe7bf4fdfbf7fefd787efdfbf7efdfbffdf7d3f7efff7df9e5fbf7ff7d79f0fdfbff9e7c3f
def v00 : Nat × List Menu := (0,[])
end TripleMasks
open TripleMasks
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3105 : List Batch := [
(b0L,v00),
(b0L,v00),
(b0L,v00),
(b0L,v00),
(b0L,v00),
(b0L,v00),
(b0L,v00),
(b0L,v00),
(b0M,v00),
(b0M,v00),
(b0M,v00),
(b0M,v00),
(b0M,v00),
(b0M,v00),
(b0M,v00),
(b0M,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b00,v00),
(b01,v00),
(b01,v00),
(b01,v00),
(b01,v00),
(b01,v00),
(b01,v00)
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3105 : List Nat := [0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3105 : verify sample3105 cert3105 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3106 : List Batch := [
(b01,v00),
(b01,v00),
(b01,v00),
(b01,v00),
(b01,v00),
(b01,v00),
(b01,v00),
(b01,v00),
(b01,v00),
(b01,v00),
(b01,v00),
(b01,v00),
(b01,v00),
(b01,v00),
(b01,v00),
(b01,v00),
(b01,v00),
(b01,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b02,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b03,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b04,v00),
(b05,v00),
(b05,v00),
(b05,v00),
(b05,v00),
(b05,v00)
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3106 : List Nat := [0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3106 : verify sample3106 cert3106 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3107 : List Batch := [
(b05,v00),
(b05,v00),
(b05,v00),
(b05,v00),
(b05,v00),
(b05,v00),
(b05,v00),
(b05,v00),
(b05,v00),
(b05,v00),
(b05,v00),
(b05,v00),
(b05,v00),
(b05,v00),
(b05,v00),
(b05,v00),
(b05,v00),
(b05,v00),
(b05,v00)
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3107 : List Nat := [0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1,0x1976200019c13000125c004f1]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3107 : verify sample3107 cert3107 = true := by decide +kernel
end DiffWalk.Pruned
namespace DiffWalk.Cat
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3105 : List Nat := [0x9547b222b076744a48893d9d120a894f6744811aca726569cc029c995c88ac1,0x9547b222b076744a48893d9d120a894f6744811aca9547a9cc029c995c88ac1,0x72657222b076744a48893d9d120a894f6744811aca726569cc02a551ec88ac1,0x72657222b076744a48893d9d120a894f6744811aca9547a9cc02a551ec88ac1,0x9547a9cc02b6744a48893d9d120a894f6744811aca726569cc029c995c88ac1,0x726569cc02b6744a48893d9d120a894f6744811aca9547a9cc029c995c88ac1,0x9547a9cc02b6744a48893d9d120a894f6744811aca726569cc02a551ec88ac1,0x726569cc02b6744a48893d9d120a894f6744811aca9547a9cc02a551ec88ac1,0x9547b222b076744a484a3d9d110a898f6744421aca726569cc029c995c88ac1,0x9547b222b076744a484a3d9d110a898f6744421aca9547a9cc029c995c88ac1,0x72657222b076744a484a3d9d110a898f6744421aca726569cc02a551ec88ac1,0x72657222b076744a484a3d9d110a898f6744421aca9547a9cc02a551ec88ac1,0x9547a9cc02b6744a484a3d9d110a898f6744421aca726569cc029c995c88ac1,0x726569cc02b6744a484a3d9d110a898f6744421aca9547a9cc029c995c88ac1,0x9547a9cc02b6744a484a3d9d110a898f6744421aca726569cc02a551ec88ac1,0x726569cc02b6744a484a3d9d110a898f6744421aca9547a9cc02a551ec88ac1,0xb4c998cd207694462a253da512941b2a4b8dc9901392e37241b064b8d633481,0xb4c998cd207694462a253da512941b2ad326c9901392e37241b064b8d633481,0xb4c998cd207694462a253da512941b2a4b8dc99013b4c9b241b064b8d633481,0xb4c998cd207694462a253da512941b2ad326c99013b4c9b241b064b8d633481,0x92e358cd207694462a253da512941b2a4b8dc9901392e37241b06d326633481,0x92e358cd207694462a253da512941b2ad326c9901392e37241b06d326633481,0x92e358cd207694462a253da512941b2a4b8dc99013b4c9b241b06d326633481,0x92e358cd207694462a253da512941b2ad326c99013b4c9b241b06d326633481,0xb4c9b241b07694462a253da512941b2a4b8dc9901392e37241b064b8d633481,0xb4c9b241b07694462a253da512941b2ad326c9901392e37241b064b8d633481,0x92e37241b07694462a253da512941b2a4b8dc99013b4c9b241b064b8d633481,0x92e37241b07694462a253da512941b2ad326c99013b4c9b241b064b8d633481,0xb4c9b241b07694462a253da512941b2a4b8dc9901392e37241b06d326633481,0xb4c9b241b07694462a253da512941b2ad326c9901392e37241b06d326633481,0x92e37241b07694462a253da512941b2a4b8dc99013b4c9b241b06d326633481,0x92e37241b07694462a253da512941b2ad326c99013b4c9b241b06d326633481,0xb4c9b26404f694462a253da512941b2a4b8dc9901392e37241b064b8d633481,0x92e3726404f694462a253da512941b2ad326c9901392e37241b064b8d633481,0xb4c9b26404f694462a253da512941b2a4b8dc99013b4c9b241b064b8d633481,0x92e3726404f694462a253da512941b2ad326c99013b4c9b241b064b8d633481,0xb4c9b26404f694462a253da512941b2a4b8dc9901392e37241b06d326633481,0x92e3726404f694462a253da512941b2ad326c9901392e37241b06d326633481,0xb4c9b26404f694462a253da512941b2a4b8dc99013b4c9b241b06d326633481,0x92e3726404f694462a253da512941b2ad326c99013b4c9b241b06d326633481,0xb4c990cda07694442a25bda511922b4a4b8dc9101b92e359cc04a4b8d433681,0xb4c990cda07694442a25bda511922b4ad326c9101b92e359cc04a4b8d433681,0xb4c990cda07694442a25bda511922b4a4b8dc9101bb4c999cc04a4b8d433681,0xb4c990cda07694442a25bda511922b4ad326c9101bb4c999cc04a4b8d433681,0x92e350cda07694442a25bda511922b4a4b8dc9101b92e359cc04ad326433681,0x92e350cda07694442a25bda511922b4ad326c9101b92e359cc04ad326433681]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3106 : List Nat := [0x92e350cda07694442a25bda511922b4a4b8dc9101bb4c999cc04ad326433681,0x92e350cda07694442a25bda511922b4ad326c9101bb4c999cc04ad326433681,0xb4c999cc04b694442a25bda511922b4a4b8dc9101b92e359cc04a4b8d433681,0xb4c999cc04b694442a25bda511922b4ad326c9101b92e359cc04a4b8d433681,0x92e359cc04b694442a25bda511922b4a4b8dc9101bb4c999cc04a4b8d433681,0x92e359cc04b694442a25bda511922b4ad326c9101bb4c999cc04a4b8d433681,0xb4c999cc04b694442a25bda511922b4a4b8dc9101b92e359cc04ad326433681,0xb4c999cc04b694442a25bda511922b4ad326c9101b92e359cc04ad326433681,0x92e359cc04b694442a25bda511922b4a4b8dc9101bb4c999cc04ad326433681,0x92e359cc04b694442a25bda511922b4ad326c9101bb4c999cc04ad326433681,0xb4c9b24406f694442a25bda511922b4a4b8dc9101b92e359cc04a4b8d433681,0x92e3724406f694442a25bda511922b4ad326c9101b92e359cc04a4b8d433681,0xb4c9b24406f694442a25bda511922b4a4b8dc9101bb4c999cc04a4b8d433681,0x92e3724406f694442a25bda511922b4ad326c9101bb4c999cc04a4b8d433681,0xb4c9b24406f694442a25bda511922b4a4b8dc9101b92e359cc04ad326433681,0x92e3724406f694442a25bda511922b4ad326c9101b92e359cc04ad326433681,0xb4c9b24406f694442a25bda511922b4a4b8dc9101bb4c999cc04ad326433681,0x92e3724406f694442a25bda511922b4ad326c9101bb4c999cc04ad326433681,0xb4c7a0cd207674482a253d9d12942329cb8dca101372e37242305cb8d833481,0xb4c7a0cd207674482a253d9d1294232ad31eca101372e37242305cb8d833481,0xb4c7a0cd207674482a253d9d12942329cb8dca1013b4c7b242305cb8d833481,0xb4c7a0cd207674482a253d9d1294232ad31eca1013b4c7b242305cb8d833481,0x72e360cd207674482a253d9d12942329cb8dca101372e37242306d31e833481,0x72e360cd207674482a253d9d1294232ad31eca101372e37242306d31e833481,0x72e360cd207674482a253d9d12942329cb8dca1013b4c7b242306d31e833481,0x72e360cd207674482a253d9d1294232ad31eca1013b4c7b242306d31e833481,0xb4c7b242307674482a253d9d12942329cb8dca101372e37242305cb8d833481,0xb4c7b242307674482a253d9d1294232ad31eca101372e37242305cb8d833481,0x72e37242307674482a253d9d12942329cb8dca1013b4c7b242305cb8d833481,0x72e37242307674482a253d9d1294232ad31eca1013b4c7b242305cb8d833481,0xb4c7b242307674482a253d9d12942329cb8dca101372e37242306d31e833481,0xb4c7b242307674482a253d9d1294232ad31eca101372e37242306d31e833481,0x72e37242307674482a253d9d12942329cb8dca1013b4c7b242306d31e833481,0x72e37242307674482a253d9d1294232ad31eca1013b4c7b242306d31e833481,0xb4c7b28404f674482a253d9d12942329cb8dca101372e37242305cb8d833481,0x72e3728404f674482a253d9d1294232ad31eca101372e37242305cb8d833481,0xb4c7b28404f674482a253d9d12942329cb8dca1013b4c7b242305cb8d833481,0x72e3728404f674482a253d9d1294232ad31eca1013b4c7b242305cb8d833481,0xb4c7b28404f674482a253d9d12942329cb8dca101372e37242306d31e833481,0x72e3728404f674482a253d9d1294232ad31eca101372e37242306d31e833481,0xb4c7b28404f674482a253d9d12942329cb8dca1013b4c7b242306d31e833481,0x72e3728404f674482a253d9d1294232ad31eca1013b4c7b242306d31e833481,0xb4c790ce207674442a263d9d12122b49cb8dc9102372e361cc049cb8d433881,0xb4c790ce207674442a263d9d12122b4ad31ec9102372e361cc049cb8d433881,0xb4c790ce207674442a263d9d12122b49cb8dc91023b4c7a1cc049cb8d433881,0xb4c790ce207674442a263d9d12122b4ad31ec91023b4c7a1cc049cb8d433881,0x72e350ce207674442a263d9d12122b49cb8dc9102372e361cc04ad31e433881,0x72e350ce207674442a263d9d12122b4ad31ec9102372e361cc04ad31e433881,0x72e350ce207674442a263d9d12122b49cb8dc91023b4c7a1cc04ad31e433881,0x72e350ce207674442a263d9d12122b4ad31ec91023b4c7a1cc04ad31e433881,0xb4c7a1cc04b674442a263d9d12122b49cb8dc9102372e361cc049cb8d433881,0xb4c7a1cc04b674442a263d9d12122b4ad31ec9102372e361cc049cb8d433881,0x72e361cc04b674442a263d9d12122b49cb8dc91023b4c7a1cc049cb8d433881,0x72e361cc04b674442a263d9d12122b4ad31ec91023b4c7a1cc049cb8d433881,0xb4c7a1cc04b674442a263d9d12122b49cb8dc9102372e361cc04ad31e433881,0xb4c7a1cc04b674442a263d9d12122b4ad31ec9102372e361cc04ad31e433881,0x72e361cc04b674442a263d9d12122b49cb8dc91023b4c7a1cc04ad31e433881,0x72e361cc04b674442a263d9d12122b4ad31ec91023b4c7a1cc04ad31e433881,0xb4c7b24408f674442a263d9d12122b49cb8dc9102372e361cc049cb8d433881,0x72e3724408f674442a263d9d12122b4ad31ec9102372e361cc049cb8d433881,0xb4c7b24408f674442a263d9d12122b49cb8dc91023b4c7a1cc049cb8d433881,0x72e3724408f674442a263d9d12122b4ad31ec91023b4c7a1cc049cb8d433881,0xb4c7b24408f674442a263d9d12122b49cb8dc9102372e361cc04ad31e433881,0x72e3724408f674442a263d9d12122b4ad31ec9102372e361cc04ad31e433881,0xb4c7b24408f674442a263d9d12122b49cb8dc91023b4c7a1cc04ad31e433881,0x72e3724408f674442a263d9d12122b4ad31ec91023b4c7a1cc04ad31e433881,0xb4c5a0cda07654482a25bd95129623294b8dca101b52e372623054b8d833681,0xb4c5a0cda07654482a25bd951296232ad316ca101b52e372623054b8d833681,0xb4c5a0cda07654482a25bd95129623294b8dca101bb4c5b2623054b8d833681,0xb4c5a0cda07654482a25bd951296232ad316ca101bb4c5b2623054b8d833681,0x52e360cda07654482a25bd95129623294b8dca101b52e37262306d316833681,0x52e360cda07654482a25bd951296232ad316ca101b52e37262306d316833681,0x52e360cda07654482a25bd95129623294b8dca101bb4c5b262306d316833681,0x52e360cda07654482a25bd951296232ad316ca101bb4c5b262306d316833681,0xb4c5b262307654482a25bd95129623294b8dca101b52e372623054b8d833681,0xb4c5b262307654482a25bd951296232ad316ca101b52e372623054b8d833681,0x52e37262307654482a25bd95129623294b8dca101bb4c5b2623054b8d833681,0x52e37262307654482a25bd951296232ad316ca101bb4c5b2623054b8d833681,0xb4c5b262307654482a25bd95129623294b8dca101b52e37262306d316833681,0xb4c5b262307654482a25bd951296232ad316ca101b52e37262306d316833681,0x52e37262307654482a25bd95129623294b8dca101bb4c5b262306d316833681,0x52e37262307654482a25bd951296232ad316ca101bb4c5b262306d316833681,0xb4c5b28406f654482a25bd95129623294b8dca101b52e372623054b8d833681,0x52e3728406f654482a25bd951296232ad316ca101b52e372623054b8d833681,0xb4c5b28406f654482a25bd95129623294b8dca101bb4c5b2623054b8d833681,0x52e3728406f654482a25bd951296232ad316ca101bb4c5b2623054b8d833681,0xb4c5b28406f654482a25bd95129623294b8dca101b52e37262306d316833681,0x52e3728406f654482a25bd951296232ad316ca101b52e37262306d316833681,0xb4c5b28406f654482a25bd95129623294b8dca101bb4c5b262306d316833681,0x52e3728406f654482a25bd951296232ad316ca101bb4c5b262306d316833681,0xb4c598ce207654462a263d9512122b694b8dc9902352e361cc0694b8d633881,0xb4c598ce207654462a263d9512122b6ad316c9902352e361cc0694b8d633881,0xb4c598ce207654462a263d9512122b694b8dc99023b4c5a1cc0694b8d633881,0xb4c598ce207654462a263d9512122b6ad316c99023b4c5a1cc0694b8d633881,0x52e358ce207654462a263d9512122b694b8dc9902352e361cc06ad316633881]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3107 : List Nat := [0x52e358ce207654462a263d9512122b6ad316c9902352e361cc06ad316633881,0x52e358ce207654462a263d9512122b694b8dc99023b4c5a1cc06ad316633881,0x52e358ce207654462a263d9512122b6ad316c99023b4c5a1cc06ad316633881,0xb4c5a1cc06b654462a263d9512122b694b8dc9902352e361cc0694b8d633881,0xb4c5a1cc06b654462a263d9512122b6ad316c9902352e361cc0694b8d633881,0x52e361cc06b654462a263d9512122b694b8dc99023b4c5a1cc0694b8d633881,0x52e361cc06b654462a263d9512122b6ad316c99023b4c5a1cc0694b8d633881,0xb4c5a1cc06b654462a263d9512122b694b8dc9902352e361cc06ad316633881,0xb4c5a1cc06b654462a263d9512122b6ad316c9902352e361cc06ad316633881,0x52e361cc06b654462a263d9512122b694b8dc99023b4c5a1cc06ad316633881,0x52e361cc06b654462a263d9512122b6ad316c99023b4c5a1cc06ad316633881,0xb4c5b26408f654462a263d9512122b694b8dc9902352e361cc0694b8d633881,0x52e3726408f654462a263d9512122b6ad316c9902352e361cc0694b8d633881,0xb4c5b26408f654462a263d9512122b694b8dc99023b4c5a1cc0694b8d633881,0x52e3726408f654462a263d9512122b6ad316c99023b4c5a1cc0694b8d633881,0xb4c5b26408f654462a263d9512122b694b8dc9902352e361cc06ad316633881,0x52e3726408f654462a263d9512122b6ad316c9902352e361cc06ad316633881,0xb4c5b26408f654462a263d9512122b694b8dc99023b4c5a1cc06ad316633881,0x52e3726408f654462a263d9512122b6ad316c99023b4c5a1cc06ad316633881]
def TriplesCodes := ((codes3105 ++ codes3107) ++ codes3106)
end DiffWalk.Cat
namespace DiffWalk.Cat.Fast
open Pruned
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3105_1 : zip (codes3105.take 23) (sample3105.take 23) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3105_2 : zip (codes3105.drop 23) (sample3105.drop 23) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3105 : zip codes3105 sample3105 = true :=
  (split 23 codes3105 sample3105 pass3105_1 pass3105_2)
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3106_1 : zip ((codes3106.take 47).take 23) ((sample3106.take 47).take 23) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3106_2 : zip ((codes3106.take 47).drop 23) ((sample3106.take 47).drop 23) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3106_3 : zip ((codes3106.drop 47).take 24) ((sample3106.drop 47).take 24) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3106_4 : zip ((codes3106.drop 47).drop 24) ((sample3106.drop 47).drop 24) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3106 : zip codes3106 sample3106 = true :=
  (split 47 codes3106 sample3106 (split 23 (codes3106.take 47) (sample3106.take 47) pass3106_1 pass3106_2) (split 24 (codes3106.drop 47) (sample3106.drop 47) pass3106_3 pass3106_4))
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3107_1 : zip codes3107 sample3107 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3107 : zip codes3107 sample3107 = true :=
  pass3107_1
end DiffWalk.Cat.Fast
end
end

section
namespace DiffWalk.Pruned
def TriplesData : List Batch := ((sample3105 ++ sample3107) ++ sample3106)

theorem TriplesVerified : Closed TriplesData :=
  (combine (combine (close pass3105)
  (close pass3107))
  (close pass3106))
end DiffWalk.Pruned
end

section
namespace DiffWalk.Cat.Fast
open Pruned

theorem coversTriples : zip TriplesCodes TriplesData = true :=
  (append (append success3105
  success3107)
  success3106)
end DiffWalk.Cat.Fast
end

section
namespace DiffWalk.Orbit
/- The row, column, symbol and matching permutations and their inverses
share one lookup table. High bits select the representative. -/
def relBook : Nat := 0xd63446b1a2358d1163446b1a2358d11ac688b1a2358d11ac688d63444ad11ac688d63446b1a225688d63446b1a2358d10e5446b1a2358d11ac68872a2358d11ac688d634428e91ac688d63446b1a214748d63446b1a2358d1063546b1a2358d11ac68831aa358d11ac688d634408d1bac688d63446b1a20468dd62646b1a2358d1163446b132358d11ac688b1a2358991ac688d63444ad11ac4c8d63446b1a225688d62646b1a2358d10e5446b132358d11ac68872a2358991ac688d634428e91ac4c8d63446b1a214748d62646b1a2358d1063546b132358d11ac68831aa358991ac688d634408d1bac4c8d63446b1a20468dd62646b1a234ad1163446b132358d11a5688b1a2358991ac688ba34458d11ac4c8d63445d1a22c688d62646b132358d1163446b132358991ac688b1a2358991ac4c8d634418d51ac4c8d62646b1a20c6a8d62646b132358d102346eb132358991ac68811a3758991a5688d634458d11ac4c8d2b446b1a22c688d6264695a234ad1163446b13234ad11a5688b1a2358991a5688d2b4418d51ac4c8d2b44695a20c6a8d6264695a234ad102346eb13234ad11a568811a375899174688d634458d11ac4c8ba3446b1a22c688d5c446b1a2358d1163446ae22358d11ac688b1a2357111ac688ba34458d11ab888d63445d1a22c688d5c445d1a2358d1163446ae222e8d11ac688b1a2357103ac650d632858983ab881d63286b1942c4c1d5c40eb194358ca0d580eae20758ca1ac6506ac0757103ac650d2b2835603ab881d6328695941ab01d5c40eb1942e8ca16260eae20758ca174650b130757103a5650d632835603ab881d2b286b1941ab01d5c40dd194358ca16260eae206e8ca1ac650b1307570a1ac681d6340ca0a7ab850d6340eb1a065053d5c286b1323589912a646ae14358991ac4c895323570a1ac4c8d2a6457023ab850d6264695322b842d5c286b13234a9912a646ae14358991a54c895323570a1a54c8d626457023ab850d2a646b1322b842d5c28695323589912a646ae1434a991ac4c89532357015a560ad2b0558983ab80ad2b0569582ac4c1d5c0569582b4ac155c40eae02b4ac15a560aae20757015a560ad2b05570a1ab80ad2b0569582ab850d5c0569582b4ac152a60eae02b4ac15a560a9530757015a560ad2b05089d3ab80ad2b05695828c4c5d5c0569582b4ac141c54eae02b4ac15a560a2e21757015a560ad2b051898bab80ad2b0569582844e9d5c0569582b4ac145c42eae02b4ac15a560a0e2a757015a560ad2b05070abab80ad2b056958283855d54646b1a2358d1163446ad42358d11ac688b1a2355183a5650d632835603ab501d2b286b1941ab01d5460e95942e8ca0d580ead4074aca1746506ac075518374650d2b2835603ab501ba328695941ab01d4c6169594358ca0d580ead0874aca1ac6506ac075318574650b332835603ab421ba3284d5941ab01d4c61599942e8ca0d580ead0866aca1746506ac07550b1ac681d6340ca0a7ab310d6340eb1a065053d5405e9582b4ac156260eac42b4ac15a560ab130755017a560ad2b0557103ab10ad2b0569582ab881d5405e9582b4ac155c286ac42b4ac15a560aae14355017a560ad2b054a983ab10ad2b0569582a54c1d5405e9582b4ac142274eac42b4ac15a560a3131755017a560ad2b0507153ab10ad2b05695828b885d5405e9582b4ac146262eac42b4ac15a560a113a755017a560ad2b051710bab10ad2b0569582838a9d5405e9582b4ac141c2aeac42b4ac15a560a0e15755017a560ad2a05d7103ab10ad2b0569432ab881d5405e9582b4a8161c54eac42b4ac15a50ca2e21755017a560ad2a059710bab10ad2b0569432838a9d5405e9582accc152a60eac42b4ac153560a9530756621ac4c8d62644a435aa858d62646b1322521ad59886b13234a991610d6aa16358991a54c8b086b56621ac4c8d2a6457023aa858d6264695322b842d59886b13234a9915c216aa16358991a54c8ae04756621ac4c8d2a644ac23aa858d62646953225642d59886b13234a991290d6aa16358991a54c89486b56621ac4c89aa644a435aa858d6264599322521ad598869532358991610d6aa1634a991ac4c8b086b56621a54c8d626457023aa858d2a646b1322b842d5988695323589915c216aa1634a991ac4c8ae04756621a54c8d62644ac23aa858d2a646b13225642d598869532358991290d6aa1634a991ac4c89486b56621354c8d62644a435aa858b32646b1322521ad518c6b132358991290d6a8c6358991ac4c89486b4aca1ac4c8d2a644a435a5650d6264695322521ad2b286b1322e8991290d69594358991744c89486b4aca1a54c8d62644a435a5650d2a646b1322521ad2b285d132358991290d695942e8991ac4c89486b4a5a1ac4c8ba2644a435a5458d62645d1322521ad29684d532358991290d695162cc991ac4c89486b4a833ac2d09a968260d9a52c2d622c5991608953d2a0ce94b42cc5a09836694b0b4a8b1354582254f4a833352d0d6168260d9a52c2b322c6b11608953d2a0cd98b434a5a09836694b0a6a8b1a54582254f4a531ac4c1d2a60d80a7a5298d6260e95306c053d294c695307589836029e94a634a983ac4c1b014f4a531a54c197260a60cba5298d2a60cb93041953d294c5d1306e89836029e94a62e8983744c1b014f4a531744c1ba260a60cba5298ba260dd13041953d294c4b93074a9829832e94a625c983a54c10654f3b08574611ba308832b5a3a11ba3215d19093225cac21dd1846e8c220cad68c546e8c85746424c8973a621ac4c8ba2644a435a2a58d62645d1322521ace9884d532358991290d68a962cc991ac4c89486b3a60574458ba22c112a7a2a19ba1685d0b41306cca981dd1162e88b044a9e88566e85a1742d04c1b33a541ac4c1d2a60d80a7a1a98d6260e95306c053ce950695307589836029e86a634a983ac4c1b014f3a541a54c197260a60cba1a98d2a60cb93041953ce9505d1306e89836029e86a62e8983744c1b014f3a541744c19aa60a60cba1a98ba260d993041953ce9504d5306e89829832e86a62cc983744c10654f3a541664c1d6260d80a7a1a989aa60eb1306c053ce9504b93074a9829832e86a625c983a54c10654f3a445ac0d19a868b444ba1a1ad6221d9910c1b1ace911694346cc1a2d112e8686b4a8873544306c6b3a445350d1d6068b444ba1a1ab3221eb110c1b1ace9115983474a1a2d112e8686a6a887a544306c6b2a1c3ac2c2d29613444ba1543d620ce950641b1aca870e94b0b58584d112e8550f4a833ac41906c6b2a1c3742c29a9613444ba1543ba20cd990641b1ac68716b0b0b4a584d112e850af58833a541906c6b1a1c5a52c2d61613444ba142bd2a0ceb10641b1ac68715d0b0a6a584d112e850aee88336641906c6b2a447ac0d19a868b444ba115ad6221d9910c1b1aca911cd4347581a2d112e8456acc887ac44306c6b2a447660d1b3068b444ba115a9aa21cd510c1b1ac6b424d5066e88329d84681aa6cc585742c26a5231a98935419ba20ca7611a04e9b31615d0b09a948d1d08d9990b4ac849912e7610a6ac23a56110656b45433a52d0d2968029d99d302d2a2c69516084e5d150ce94b42cc5a05316674c0b4a8b13545821cab45433742d0b3168029d99d302ba22c4d516084e5d150cd9990b4ac849912e74c0a6ac23a56110656b45433662d0d296814c599d3029aa2c695160872ad150cd98b434a5a00a76674c0a6a8b1a54582139743507ac419d2a0cd84359d0a1d6161694b0ac21ad0d41eb10674a8320d8d67428758585a52c26889743507ac4199aa0cd84359d0a1d6161598b0ac21ad0d41e9506758833610d6742874a585ac2c2b086b43507a5419d2a0c836359d0a1d2961694b09a225d0d41cd506758833610d674286cc585ac2c2b086b41517354199720ca60d99d08cb31614b8b088953d0545d990674a83298366742326a585a52c22254f415172e4199aa0ca60d99d08c97161598b088953d0d09e9502e5c8176029e7418b4a1952e0cab014f434276640bd2a05d80a79d0629a86569432ac053ce50569582a5cc14983667282b4ac152e60a2254f394157460aba305260d99ca0aba3055d18288953ce5055d182ae8c14195667282ae8c157460a22277394157460aba30504cd99ca0aba3055d18288715ce5055d182ae8c14435667282ae8c157460a21ab3394157460aba305070ab9ca0aba3055d18283855ce5054b982b4ac14983667282a5cc15a560a2254f394152e60ad2b05109d99ca0a9730569582884ecca505e9582a5cc14983667052b4ac152e60a2254f294177460aba305260d99c14aba3055d18288953ca505dd182ae8c14195667052ae8c157460a22277294177460aba30504cd99c14aba3055d18288715ca505dd182ae8c14435667052ae8c157460a21ab3294177460aba305070ab9c14aba3055d18283855ca505cb982b4ac14983667052a5cc15a560a2254f294172e60ad2b05109d99c14a9730569582884ecccd116b110e6a8860b5666688b581a3660d121a9733445740d1b306890d4b99a22ba221cd510c16acccd115983474a1a24352e6688a6a887a544305ab333445660d1b3068868cb99a229aa21cd510c18d5ccd11598346cc1a24352e6688a6a8873544305ab323447ac4439aa2182d5999162d6068d9834486a5c8d11dd0346cc1a24352e6458ae88873544305ab323447660d1b3068868cb991629aa21cd510c18d5c8d11d98346cc1a24352e6458a6a8873544305ab333509ac419d2a0cd843598aa1d6161694b0ac21accd426b10666a833610d662a8758585662c2b086b33509ac419b320c8363598aa1d61614d4b09a225ccd4269506758833610d662a874a585ac2c2b086b33509a5419d2a0c8363598aa1d2961694b09a225ccd424d506758833610d662a86cc585ac2c2b086b31519354199720ca60d998a8cb31614b8b088953cc5465990674a8329836662a326a585a52c22254f315192e4199aa0ca60d998a8c97161598b088953ccd0a69502e5c8176029e6298b4a1952e0cab014f334296640bd2a05d80a798a629a86569432ac053c5d0a69502e5c816d032e621ab4a1952e0ca06c4f174297440b9aa05a8c1b9886aba065598328474ac5d0a5d102e6a816d032e621aae8195660ca06c4f174297440b9aa05a60cb9886aba0655983281953c5d0a5d102e6a8165a12e621aae8195660ca063ab174297440b9aa05a2c4b9886aba0655983281762c5d0a4d502ee8816a306e621aacc195740ca11d2b174293540bba205b40cb9886ab30655d03281b13c5d0a4d502ee88169832e621aacc195740ca0654f174293540bba2059684b9886ab30655d032818eac5d0a4d502ee88168b12e621aacc195740ca05d8b174292e40bd2a05b40cb9886a970656943281b13c550e5d102e6a816d032e60caae8195660ca06c4f462a3662d0d2968260d9958439aa2c6951608953d10aceb0b426a5a09836654c0f588b1664582254f442b3a52d0b3168260d995303d2a2c4d51608953d10ace94b42cc5a05316654c0f4a8b13545821cab442b3a52d0b31682701b95303d2a2c4d5160394ad10accd4b43585a09836654c0ecc8b1ac4582254f442b3662d0d2968260d9953039aa2c6951608953d10acd98b434a5a05316654c0e6a8b1a545821cab442b3662d0d29682701b953039aa2c695160394ace1a85d0b42e89915c08e52962e88b1744c8ae10b386a1742d0ba2642705394a58ba22c5d1320b942ce1a85d0b42e89905c0ae52962e88b1744c80e1ab382957460aba30504cd994a0bba3055d18288715ce0a55d182ae8c14427665282ee8c157460a213b3382956660aba305109d994a0b9ab055d182884ecce0a54b8a634a5300a72e5282e5c531a529805397286b1742d0ba2645702394358ba22c5d1322b842ca1ac5d0b42e89909c14e50d62e88b1744c82e50b286b1742d0ba2641702b94358ba22c5d1320386aca0acdd0b426a5a09836650d0ee88b1664582254f282b3352d0d6168260d994343b322c6b11608953c60ad5d0b426a5a098366508aee88b1664582254f182b5352d0d6168260d99422bb322c6b11608953ca0a5dd182ae8c14133665052ee8c157460a21c57282977460aba305109d99414bba3055d182884ecca0a5dd182a6ac14427665052ee8c156660a213b3282976660aba305109d99414b9ab055d182884ecca0a5cb8a634a5300a72e5052e5c531a52980539731295a560a97305260d993a0cd2b054b98288953cc4a55d182ae8c14983664e832e8c157460a2254f312952e60ad2b05260d993a0c973056958288953c84a5e9582a5cc14983664c5334ac152e60a2254f212977460a9ab05260d99314cba3055998288953c84a5cd582ae8c14983664c532ccc157460a2254f212972e60ad2b05260d99314c973056958288953cc8b16b03466a1a2d112e4688f588876644306c6b322c5ac0d19a86890d4b91a23d6221d9910c16accc8b14d4347581a2d112e4688ecc887ac44306c6b322c5660d1b306888d1b91a239aa21cd510c468dcc8b1598346cc1a2d112e4688e6a8873544306c6b322c5660d1b3068868cb91a239aa21cd510c18d5cc8b1598346cc1a24352e4688e6a8873544305ab3066c5350d1ba068d8d119181db3221dd110ec688c19b14d43466a5a16344646076cc88766458b1a23066c5350d19a96818d519181db3221d99160c6a8c19b14d43466a5a02346e46076cc8876645811a37066c5350d19a868d8d119181db3221d9910ec688c19b14d43466a1a26354646076cc8876644331aa3066c5350d19a86888d1b9181db3221d9910c468dc88b1eb03466a1a2d112e4458f588876644306c6b222c7ac0d19a86890d4b91163d6221d9910c16acc88b1cd4347581a2d112e4458ecc887ac44306c6b222c7660d1b306888d1b911639aa21cd510c468dc88b1d98346cc1a2d112e4458e6a8873544306c6b222c7660d1b3068868cb911639aa21cd510c18d5c88b1d98346cc1a24352e4458e6a8873544305ab3046c7350d19a868d8d119111db3221d9910ec688c11b1cd43466a1a26354644476cc8876644331aa3046c7350d19a86888d1b9111db3221d9910c468dc58aa5d02666a132d1166421aee85076628322c6b162a97440b9aa059684b9086bba06559832818eac58aa5d102e6a8164352e421aee8195660ca05ab3162a93540bba2059684b9086bb30655d032818eac58aa4d502e6a8164352e421aecc195660ca05ab3162a96640bba20590d4b9086b9a8655d032816acc43aa69502e5c816d112e419b34a1952e0ca06c6b10ea97440b9aa05b444b9066cba0655983281b1ac43aa4d502ee8816d112e419b2cc195740ca06c6b10ea92e40bd2a05b444b9066c970656943281b1ac50ae5d02666a132d116640caee85076628322c6b40d53a52c2b3161352918d684d2a0ccd50653b08d0274e94b0acc584d4a46353134a833354194ec23281d3a52c2971614a4278c543d2a0ccb9066505aca074cd4b0a6a58444a9e3150ecc833664194c1b3281d3352c2971614a4278c543b320ccb9066505aca074cb8b0b4a5852909e3150e5c833a54199416b281d32e2c2ba161112a78c5439720cdd1065306cca074cb8b0a6a5852909e3150e5c833664199416b181d5a52c2971614a4278c42bd2a0ccb9066505ac60754d4b0a6a58444a9e310aecc833664194c1b3181d5352c2971614a4278c42bb320ccb9066505ac60754b8b0b4a5852909e310ae5c833a54199416b181d52e2c29a9614a4278c42b9720cd99066505ac60754b8b0a6a58444a9e310ae5c833664194c1b3085577408bb3045a72918c09dba045cd422d3948c2155cd422e5c1169ca4630276cc1172e08b4e523085576608bba045a72918c09d9a845dd022d3948cc435598a0ecc506458d62e8526a13335099688b3210d766283b3141916358b1549a84ccd4265a22ccc19559832acc1940d89e2a8726a8173540b6819720657660cab3065036278a15c9aa05cd502da065c19564d422ecc1169ca4622276cc1173508b4e523065593508b97045a72918889db3045cb822d3948c195659822e6a1169ca46222766a1176608b4e523045d93508b97045a72918851db3045cb822d3948c117659822e5c1172a646214766a1172e08b95323045d92e08b9a845a72918851d97045d9822d3948c11764b822ecc1172a646214765c1173508b95323045d92e08b97045ca9918851d97045cb822e54c8c11764b822e5c1169ca46214765c1172e08b4e5233302b6640bb3109d8c1583a629a8654d416ac60accc0ad9902ecc426631560e98a6a1953505a318ab3302b6640bb3109a8c1b83a629a8654d4168474ac1c2acb884e5c4276109e0e1565c0b52e05ab016b2119bac21a9a90d340d98354cd610d5988688b13c8466e9486acc434d03660d5334a4353521a22c4f2119b7421a9710d4a4358354cba10d4b886a521ac8466cd486b58434d03660d532cc435ac21a22c4f2119b3521a9710d4a4358354cb310d4b886a521ac8466d9886b4a434d03660d5326a435a521a22c4f2119b6621ab310d4a4358354c9a90d4d486a521ac8466cb886a6a435290d60d5325c4356621a9486b111abac21a9a90d340d98346cd610d5988688b13c446acd486b58434d03660d1b2cc435ac21a22c4f111ab3521a9710d4a4358346cb310d4b886a521ac446ad9886acc435290d60d1b26a4353521a9486b111ab6621ab310d340d98346c9a90d4d48688b13c446acb886a6a435290d60d1b25c4356621a9486b2303b6640bb3109d8c15833629a8654d416ac60ac8c0ed9902ecc426631560cd8a6a1953505a318ab2303b6640bb3109a8c1b833629a8654d4168474ac842ee9484e5c426d112e0cd534a0b52e05a06c6b210bb2e213b3109b444b833549702d4d41681b1ac142ee9484e5c4276109e0cc574a0b52e05ab016b050bb3521397109d8c8583315b302d4b816ac611c142ecd484e5c427630560cc56cc0b52e05ab182b050bb3521397109d842783315b302d4b816ac05ac142ecb884f4a4276109e0cc565c0b5a505ab016b050bb2e2139a909d8c85833159702d59816ac611c142ecb884e6a427630560cc565c0b56605ab182b050bb2e2139a909d8427833159702d59816ac05ac142ecb884e5c4276109e0cc565c0b52e05ab016b1113ba521397109b444b832acd282d4b81681b1ac444ecb884ecc426d112e0cab25c0b53505a06c6b0662b2e05a9702d580b58285d97109cb884ec213c118ecd484e5c4276340e08c76cc0b52e05ab1a070463b3521397109d8c158231db302d4b816ac60ac118ecb816a5c0b5602d608c765c4272e213b084f0463b2e2139a909d8d038231d9702d59816ac681c118ecb884e6a4276305608c765c0b56605ab182b0463b2e21397109d8d038231d9702d4b816ac681c428ecd484e5c4276029e08bb2cc0b52e05ab014f10a3b6621397109d80a7822ec9a82d4b816ac053c428ecb884e6a4276029e08bb25c0b56605ab014f10a3b2e213b3109d80a7822ec9702d4d416ac053c1952cb814e5c0a69ca46062765c0a72e0534e52302d4b350539a829d4e11816a5b3029d9814ea708c0b52cd414e6a0a65394605a96cc0a76605329ca302d4b350539a82984e1b816a5b3029d9814c270dc0b52cd414e5c0a72a64605a96cc0a72e0539532302d4b3505397029b9511816a5b3029cb814dca88c0b52d9814e5c0a72a64605a966a0a72e0539532302d4b6605397029ca983816a59a829cb814e54c1c0b52cb884e5c0a75c40e05a965c0b52e053ae20702d4b2e2139702987153816a59702d4b814cb885c0b52cb884e5c0a65c42e05a965c0b52e0530e2a702d4b2e0539a829b9511816a597029d9814dca88c0b52cb814ecc0a72a64605a965c0a7350539532302d4b2e05397029d8991816a597029cb814ec4c8c0b52cb814e5c0a76260e05a965c0a72e053b130702d4b2e05397029d7111816a597029cb814eb888c0b52cb814e5c0a75c40e05a965c0a72e053ae20702d4b2e05397029d70a1816a597029cb814eb850c0b52cb814e5c0a75384605a965c0a72e053a9c2302d4b2e05397029d4e03816a597029cb814ea701c0b52cb814e5c0a72b44605a965c0a72e05395a2302d4b2e05397029ca991816a597029cb814e54c8c0b52cb814e5c0a72a60e05a965c0a72e0539530702d4b2e05397029aae11816a597029cb814e2748c0b52cb814e5c0a6e544605a965c0a72e05372a2302d4b2e05397029a9591816a597029cb814dc548c0b52cb814e5c0a6d584605a965c0a72e0536ac2302d4b2e05397029c4e91816a597029cb814d5708c0b52cb814e5c0a6e2a4605a965c0a72e05352b2302d4b2e05397029a7291816a597029cb814d3948c0b52cb814e5c0a62274e05a965c0a72e0533131702d4b2e0539702987153816a597029cb814cb885c0b52cb814e5c0a66262e05a965c0a72e053113a702d4b2e053970299710b816a597029cb814c38a9c0b52cb814e5c0a61c2ae05a965c0a72e0530e15702d4b2e0539702994e0b816a597029cb814c2729c1172d9814e5c0a72a60e054766a0a72e05395307045cb2e053b3029ca9838151d97029cd414e54c1c1172cb814e5c0a762646054765c0a72e053b1323045cb2e05397029d71118151d97029cb814eb888c1172cb814e5c0a75c286054765c0a72e053ae143045cb2e05397029caca18151d97029cb814e5650c1172cb814e5c0a72a60e054765c0a72e05395307045cb2e05397029a72918151d97029cb814d3948c0a72cb814e5c0a76340e053965c0a72e053b1a07029cb2e05397029d8ca1814e597029cb814ec650c0a72cb814e5c0a763056053965c0a72e053b182b029cb2e05397029d8991814e597029cb814ec4c8c0a72cb814e5c0a76260e053965c0a72e053b1307029cb2e05397029d8531814e597029cb814ec298c0a72cb814e5c0a75c446053965c0a72e053ae223029cb2e05397029d7103814e597029cb814eb881c0a72cb814e5c0a75c286053965c0a72e053ae143029cb2e05397029d4e11814e597029cb814ea708c0a72cb814e5c0a75380e053965c0a72e053a9c07029cb2e05397029d29c1814e597029cb814e94e0c0a72cb814e5c0a72b446053965c0a72e05395a23029cb2e05397029cad03814e597029cb814e5681c0a72cb814e5c0a72b286053965c0a72e05395943029cb2e05397029cac15814e597029cb814e560ac0a72cb814e5c0a72a646053965c0a72e05395323029cb2e05397029ca983814e597029cb814e54c1c0a72cb814e5c0a7294c6053965c0a72e05394a63029cb2e05397029aae11814e597029cb814e2748c0a72cb814e5c0a6e5446053965c0a72e05372a23029cb2e05397029b9503814e597029cb814dca81c0a72cb814e5c0a6e5286053965c0a72e05372943029cb2e05397029b9415814e597029cb814dca0ac0a72cb814e5c0a6a5646053965c0a72e05371523029cb2e05397029b5611814e597029cb814dab08c0a72cb814e5c0a713a46053965c0a72e05355c23029cb2e05397029b8a91814e597029cb814d4ac8c0a72cb814e5c0a623a56053965c0a72e05351837029cb2e05397029a7291814e597029cb814d3948c0a72cb814e5c0a62354e053965c0a72e05331a17029cb2e0539702998c55814e597029cb814cc62ac0a72cb814e5c0a662746053965c0a72e053313a3029cb2e05397029889d3814e597029cb814cc4c5c0a72cb814e5c0a65c546053965c0a72e0532e2a3029cb2e0539702987153814e597029cb814cb885c0a72cb814e5c0a653946053965c0a72e05329ca3029cb2e0539702984e53814e597029cb814ca705c0a72cb814e5c0a6a306e053965c0a72e05311d2b029cb2e0539702998d0b814e597029cb814c46a9c0a72cb814e5c0a66262e053965c0a72e053113a7029cb2e053970298899b814e597029cb814c44cdc0a72cb814e5c0a6214ee053965c0a72e05310a77029cb2e053970299710b814e597029cb814c38a9c0a72cb814e5c0a61c46e053965c0a72e0530e237029cb2e05397029870ab814e597029cb814c3855c0a72cb814e5c0a65382e053965c0a72e05309ca7029cb2e0539702984e1b814e597029cb814c270d
def readRelabel (v : Nat) :=
  ((relBook >>> (162 * (v % 512))) % 5846006549323611672814739330865132078623730171904) + (v >>> 9) * 5846006549323611672814739330865132078623730171904
def readRelabels (n v : Nat) :=
  (List.range n).map fun i => readRelabel ((v >>> (22*i)) % 4194304)
def w3x0 : List Nat := readRelabels 32 0x3e6b40f1ad03a6b40e1ad0366b40d1ad0326b40c1ad02e6b40b1ad02a6b40a1ad0266b4091ad0226b4081ad01e6b4071ad01a6b4061ad0166b4051ad0126b4041ad00e6b4031ad00a6b4021ad0066b4011ad0026b4001ad
def w3x1 : List Nat := readRelabels 55 0xa3ad027eb409bad025eb4093ad023eb408bad021eb4083ad01feb407bad01deb4073ad01beb406bad019eb4063ad017eb405bad015eb4053ad013eb404bad011eb4043ad00feb403bad00deb4033ad00beb402bad009eb4023ad007eb401bad005eb4013ad003eb400bad001eb4003ad05a6b4161ad0566b4151ad0526b4141ad04e6b4131ad04a6b4121ad0466b4111ad0426b4101ad
def w3x2 : List Nat := readRelabels 55 0x5ad05eeb4177ad05ceb416fad05aeb4167ad058eb415fad056eb4157ad054eb414fad052eb4147ad050eb413fad04eeb4137ad04ceb412fad04aeb4127ad048eb411fad046eb4117ad044eb410fad042eb4107ad040eb40ffad03eeb40f7ad03ceb40efad03aeb40e7ad038eb40dfad036eb40d7ad034eb40cfad032eb40c7ad030eb40bfad02eeb40b7ad02ceb40afad02aeb40a7ad
def w3x3 : List Nat := readRelabels 18 0x256b408dad0216b407dad01d6b406dad0196b405dad0156b404dad0116b403dad00d6b402dad0096b401dad0056b400dad
end DiffWalk.Orbit
end

section
namespace DiffWalk.Orbit.Right
open DiffWalk.Cat
def dict3 : Tree := (.fork (.fork (.leaf codes3105) (.leaf codes3107)) (.leaf codes3106))
theorem items : dict3.items = TriplesCodes := by rfl
theorem prove3 {L W : List Nat} (ok : check dict3 L W = true) : Covers TriplesCodes L := by
  rw [← items]
  exact sound ok
end DiffWalk.Orbit.Right
end

section
namespace DiffWalk.Orbit.Right
open DiffWalk.Cat
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x0 : Covers TriplesCodes Batch3.part0 := prove3 (W := w3x0) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x1 : Covers TriplesCodes Batch3.part1 := prove3 (W := w3x1) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x2 : Covers TriplesCodes Batch3.part2 := prove3 (W := w3x2) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x3 : Covers TriplesCodes Batch3.part3 := prove3 (W := w3x3) (by decide +kernel)
theorem covered3 : Covers TriplesCodes Batch3.candidates := by
  unfold Batch3.candidates Batch3.groups
  refine joinGroups pass3x0 ?_
  refine joinGroups pass3x1 ?_
  refine joinGroups pass3x2 ?_
  refine joinGroups pass3x3 ?_
  intro x hx; contradiction
end DiffWalk.Orbit.Right
end

section
section

namespace J.Cut.Projected.Batch3
open Finset Function Projection
open scoped Classical

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def CompleteLarge : Prop :=
  ∀ {p : Fam} {s : H → I → I}, Profile 4 p s → Balanced 4 s → TripleCounts p J.Cut.Projected.triple →
    (univ.image (fun h (i : ↥(univ \ (univ.filter fun j : I => ¬j.val < 4))) => p h i)).card = 5 →
    (∀ h, Injective (s h)) →
    ∃ g : Equiv.Perm H, ∃ w ∈ layers,
      Geometry.Large (fun h i => p (g h) i) (fun h => s (g h)) w

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
abbrev C := DiffWalk.Orbit.Batch3.candidates

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def Entry : Prop :=
  ∀ {p : Fam} {s : H → I → I}, Profile 4 p s → Regular p → TripleCounts p J.Cut.Projected.triple → Balanced 4 s →
    (univ.image (fun h (i : ↥(univ \ (univ.filter fun j : I => ¬j.val < 4))) => p h i)).card = 5 →
    (∀ h, Injective (s h)) →
    ∃ g : Equiv.Perm H, ∃ b ∈ C, ∀ (h : H) (i : I),
      DiffWalk.Orbit.atCell b h.val i.val = (p (g h) i).val + 8*(s (g h) i).val

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem entry_of (large_ok : CompleteLarge)
    (fill_ok : DiffWalk.Fill.Fills C layers) : Entry := by
  intro p s f reg t bal hbig hsu
  obtain ⟨g,w,hw,l⟩ := large_ok f bal t hbig hsu
  refine ⟨g,Geometry.encode (p := fun h i => p (g h) i) (s := fun h => s (g h))
    (fun h => f.cut (g h)) (fun h _ _ e => (p (g h)).injective e)
    (fun _ _ e => g.injective (reg.distinct (Equiv.ext e))) ?_ l
      (DiffWalk.Fill.materialise fill_ok hw)⟩
  intro h k i j hi hj ij le
  split
  · rename_i a
    obtain ⟨rfl,e⟩ := a
    exact f.same _ _ _ e
  rename_i bad
  apply f.increasing _ _ _ _ (by omega) ij le
  by_cases e : i = j
  · exact Or.inr (fun q => bad ⟨e,q⟩)
  exact Or.inl e

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def Exclude : Prop :=
  ∀ {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {t : I → I},
    Match P S X Y Z W c → tags t X Y → simple t →
    ∀ (r : Relabel) (g : Equiv.Perm H) (a : ℕ), a ∈ C →
      (∀ (h : H) (i : I), DiffWalk.Orbit.atCell a h.val i.val =
        (rankedP r P (g h) i).val + 8*(rankedS r S t (g h) i).val) → False

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem impossible (entry : Entry) (reject : Exclude)
    {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {T : Finset I}
    (m : Match P S X Y Z W c) (st : stable P T) (size : T.card = 3)
    (counts : TripleCounts P T)
    (hbig : (univ.image (fun h (i : ↥(univ \ T)) => P h i)).card = 5)
    (hu : Injective (fun i => X i + Y i)) : False := by
  have cut : stable P (univ \ T) := by
    intro h i
    simp only [mem_sdiff,mem_univ,true_and,st h i]
  have card : (univ \ T).card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,size]
  obtain ⟨tag,r,kind,names,ord,each⟩ := sorted_missing m cut
  rw [card] at each
  let u := {r with lab := Equiv.refl H}
  have f : Profile 4 (rankedP u P) (rankedS u S tag) := each (Equiv.refl _)
  have maps (i) : u.row i ∈ J.Cut.Projected.triple ↔ i ∈ T := by
    have first := ord.rows.first i
    rw [card] at first
    simp only [u,J.Cut.Projected.triple,mem_filter,mem_univ,true_and,first,mem_sdiff,not_not]
  have b := balanced m cut (changeLab ord (Equiv.refl _))
  rw [card] at b
  have hfirst (j : I) : (u.row j).val < 4 ↔ j ∈ univ \ T := by
    have := ord.rows.first j; rwa [card] at this
  have hbig' : (univ.image (fun h (i : ↥(univ \ (univ.filter fun j : I => ¬j.val < 4))) => rankedP u P h i)).card = 5 := by
    let e : ↥(univ \ T) ≃ ↥(univ \ (univ.filter fun j : I => ¬j.val < 4)) :=
      { toFun := fun i => ⟨u.row i.val, mem_sdiff.mpr ⟨mem_univ _, by
          simp only [mem_filter, mem_univ, true_and, not_not]
          exact (hfirst i.val).mpr i.property⟩⟩
        invFun := fun i => ⟨u.row.symm i.val, (hfirst (u.row.symm i.val)).mp (by
          have hi : (i.val).val < 4 := by
            have := (mem_sdiff.mp i.property).2
            simpa only [mem_filter, mem_univ, true_and, not_not] using this
          rwa [Equiv.apply_symm_apply])⟩
        left_inv := fun i => Subtype.ext (u.row.symm_apply_apply i.val)
        right_inv := fun i => Subtype.ext (u.row.apply_symm_apply i.val) }
    let φ : (↥(univ \ T) → I) → (↥(univ \ (univ.filter fun j : I => ¬j.val < 4)) → I) :=
      fun q i => u.col (q (e.symm i))
    have φinj : Injective φ := fun q1 q2 eq => funext fun i =>
      u.col.injective (by simpa only [φ, Equiv.symm_apply_apply] using congrFun eq (e i))
    have heq : (fun h (i : ↥(univ \ (univ.filter fun j : I => ¬j.val < 4))) => rankedP u P h i) =
        φ ∘ (fun h (i : ↥(univ \ T)) => P h i) ∘ u.lab.symm := by
      funext h i; rfl
    rw [heq, ← image_image, card_image_of_injective _ φinj]
    have hsurj : univ.image ((fun h (i : ↥(univ \ T)) => P h i) ∘ u.lab.symm) =
        univ.image (fun h (i : ↥(univ \ T)) => P h i) := by
      ext y; simp only [mem_image, mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨h, hh⟩ => ⟨u.lab.symm h, hh⟩, fun ⟨h, hh⟩ => ⟨u.lab h, by simpa using hh⟩⟩
    rw [hsurj, hbig]
  have hsu : ∀ h, Injective (rankedS u S tag h) := by
    intro h i j eq
    have ht : tag (S (u.lab.symm h) (u.row.symm i)) = tag (S (u.lab.symm h) (u.row.symm j)) :=
      u.sym.injective eq
    have hsum := (names _ _).mp ht
    exact u.row.symm.injective ((S (u.lab.symm h)).injective (hu hsum))
  obtain ⟨g,a,ha,code⟩ := entry f (regular m u) (counts.transfer (r:=u) rfl maps) b hbig' hsu
  exact reject m names kind u g a ha code

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def H3 : Prop :=
  ¬∃ (P S:Fin 6→Equiv.Perm (Fin 7)) (X Y Z W:Fin 7→ℚ) (c:Fin 6→ℚ), let u := fun h i => Z i + Y (P h i); let U := fun i => X i + Y i; (∀ h i,X i + Y (P h i)=U (S h i))∧(∀ h i,Z i + W (P h i)=Z (S h i) + W (S h i))∧Injective X∧Injective Y∧Injective Z∧Injective W∧Injective (fun i => X i - Z i)∧6 ≤ (univ.image U).card∧Injective c∧(∀ h j,(∃ i,u h i=c j)↔j≠h)∧(∀ h g,h≠g→∀ i, ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u h a=u h i∧u h b=u h i)→(∃ b,u g b=u h i)→((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u g a=u h i∧u g b=u h i)→False)∧P 0=Equiv.refl _∧S 0=Equiv.refl _∧(∀ h i,(P h i).val < 3↔i.val < 3)∧(∀ i,P 1 i=i↔i.val < 3)∧(∀ i j:Fin 7,i < j→(i.val < 3↔j.val < 3)→(i.val < 3↔j.val < 3)→X i < X j)∧18 ≤ (univ.image (fun p:Fin 6 × Fin 7 => (p.2,P p.1 p.2))).card∧(∀ t:Fin 6→ℚ,∑ h,t h=0→(∀ i j,(∑ h,if P h i=j then t h else 0)=0)→∀ h,t h=0)∧let F := fun h g => univ.filter fun i => P h i=P g i; let D := fun h g => univ.filter fun i => P h i≠P g i; (∀ h g,h≠g→let C := ((univ.erase h).erase g).image c; Set.InjOn (u h) ↑(F h g)∧(F h g).image (u h) ⊆ C∧(F h g).card ≤ 4∧(C \ (F h g).image (u h)).card=(D h g).card - 3)∧(∃! p:Fin 7 × Fin 7,p.1 ∈ D 0 1∧p.2 ∈ D 0 1∧u 0 p.1=u 1 p.2)∧let T := ({0,1,2}:Finset (Fin 7)); let small := fun h (i:T) => P h i; let large := fun h (i:↥(univ \ T)) => P h i; let n := (univ.image small).card; 5 ≤ (univ.image large).card∧3 ≤ n∧n ≤ 5∧(∀ A:Finset (Fin 6),(∀ i ∈ A,∀ j ∈ A,small i=small j)→A.card ≤ 3)∧(n=5→∃ a b:Fin 3→Fin 7,Injective a∧Injective b∧(∀ i,a i ∈ T)∧(∀ i,b i ∈ T)∧(∀ σ:Equiv.Perm (Fin 3),σ≠Equiv.refl _→∃ h,∀ i,P h (a i)=b (σ i))∧(∀ i j,X (a i) + Y (b i)=X (a j) + Y (b j))∧Injective U∧univ.image U = (univ.filter (fun p:Fin 3 × Fin 3 => p.1≠p.2 ∨ p=(0,0))).image (fun p => X (a p.1) + Y (b p.2)))∧(univ.image large).card=5∧Injective U

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem close_H3 (entry : Entry) (reject : Exclude) : H3 := by
  rintro ⟨P,S,X,Y,Z,W,c,a,d,xi,yi,zi,wi,di,sz,ci,cover,apart,_,_,stable0,
    _,_,_,_,_,_,big,lo,hi,rep,_,hbig,hu⟩
  let m : Match P S X Y Z W c := ⟨a,d,xi,yi,zi,wi,di,sz,ci,cover,apart⟩
  let T : Finset I := {0,1,2}
  have top : ∀ i : I, i ∈ T ↔ i.val < 3 := by unfold T;decide
  have st : stable P T := fun h i => by rw [top,top,stable0]
  exact impossible entry reject m st (by unfold T;decide) ⟨big,lo,hi,rep⟩ hbig hu

end J.Cut.Projected.Batch3
end

section

namespace J.Cut.Projected.Batch3
open J.Cut.Ordered.Two.Local
open Projection Finset
open scoped Classical
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem digits_get {L : List ℕ} {w k : ℕ} (h : ∀ x ∈ L, x < 2^w) (hk : k < L.length) :
    digits w L / 2^(w*k) % 2^w = L[k] := by
  induction L generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    have a := h x (by simp)
    cases k with
    | zero => simp [digits,Nat.mod_eq_of_lt a]
    | succ k =>
      rw [List.getElem_cons_succ,digits,Nat.mul_succ,pow_add,Nat.mul_comm _ (2^w),
        ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt a,zero_add]
      exact ih (fun u hu => h _ (List.mem_cons_of_mem _ hu)) (by simpa using hk)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def smallBlock := univ.filter fun i : I => ¬i.val < 4
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def major (p : Fam) (h : H) := fun i : ↥(univ \ smallBlock) => p h i
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def Large (p : Fam) := 5 ≤ (univ.image (major p)).card
end J.Cut.Projected.Batch3

-- Perm
namespace J.Cut.Projected.Batch3
open J.Cut.Ordered.Two.Local J.Cut.Graph
open Projection Function Finset
open scoped Classical

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
abbrev Markers := H → I → I
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
def st (i : Fin 4) : I := ⟨i.val,by omega⟩
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem st_inj : Injective st := fun i j e => Fin.ext (show (st i).val = (st j).val from congrArg Fin.val e)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
def rests (f : I → I) := [(f 4).val,(f 5).val,(f 6).val]
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
def histogram (d : I) (s : Markers) :=
  ∀ h, ∃ q : Equiv.Perm I, ∀ i, s h i = J.Cut.Projected.level d (q i)

variable {p : Fam} {s : Markers} {d : I} {h k : H}

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem remainder_perm (hs : histogram d s) (h : H) :
    (rests (s h)).Perm
      (leftover d.val (s h 0).val (s h 1).val (s h 2).val (s h 3).val) := by
  obtain ⟨q,eq⟩ := hs h
  let f (i : I) := (J.Cut.Projected.level d i).val
  have hist_eq : List.ofFn f = levels d.val := by
    unfold f
    fin_cases d <;> decide
  have perm : (List.ofFn (fun i : I => (s h i).val)).Perm (levels d.val) := by
    have e : (fun i : I => (s h i).val) = f ∘ q := funext fun i => congrArg Fin.val (eq i)
    rw [e,← hist_eq]
    exact q.ofFn_comp_perm f
  change ((s h 0).val :: (s h 1).val :: (s h 2).val :: (s h 3).val :: rests (s h)).Perm _ at perm
  exact (List.cons_perm_iff_perm_erase.mp (List.cons_perm_iff_perm_erase.mp
    (List.cons_perm_iff_perm_erase.mp (List.cons_perm_iff_perm_erase.mp perm).2).2).2).2

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem col_perm (f : Profile 4 p s) (h : H) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, (σ i).val = (p h (st i)).val := by
  let g (i : Fin 4) : Fin 4 := ⟨(p h (st i)).val,(f.cut h _).mpr i.isLt⟩
  have inj : Injective g := by
    intro i j eq
    apply st_inj
    apply (p h).injective
    exact Fin.ext (show (g i).val = (g j).val from congrArg Fin.val eq)
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj),fun _ => rfl⟩

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
def orbit (i j k : I) (r : I) : I :=
  if r = 4 then i else if r = 5 then j else if r = 6 then k else r

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem reindex (f : I → I) (t : Nat) (h : (rests f).Perm (triple t)) :
    ∃ g : Equiv.Perm I, (∀ i, (g i).val < 4 ↔ i.val < 4) ∧
      (f (g 4)).val = coord t 0 ∧ (f (g 5)).val = coord t 1 ∧ (f (g 6)).val = coord t 2 := by
  let v (i : I) := (f i).val
  have eq := congrFun (congrFun (List.eq_map_comp_perm v) (triple t)) [4,5,6]
  have h' : (triple t).Perm ([4,5,6].map v) := h.symm
  have rep : ∃ L : List I, triple t = L.map v ∧ L.Perm [4,5,6] := Eq.mpr eq h'
  obtain ⟨L,ht,hL⟩ := rep
  have len : L.length = 3 := hL.length_eq
  obtain ⟨i,j,k,rfl⟩ := List.length_eq_three.mp len
  have check : ∀ i j k : I, [i,j,k].Perm [4,5,6] →
      (∀ a b, orbit i j k a = orbit i j k b → a = b) ∧
      ∀ a, (orbit i j k a).val < 4 ↔ a.val < 4 := by decide +kernel
  obtain ⟨u,b⟩ := check i j k hL
  have inj : Injective (orbit i j k) := fun {_ _} e => u _ _ e
  simp only [triple,List.map_cons,List.map_nil,List.cons.injEq,and_true] at ht
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj),b,
    ht.1.symm,ht.2.1.symm,ht.2.2.symm⟩

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem compressed (t : Nat) (lim : t < 512) :
    t = coord t 0 + 8*coord t 1 + 64*coord t 2 := by
  simp only [coord,Nat.shiftRight_eq_div_pow]
  omega

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem balance_le (b : Balanced 4 s) (h k : H) (x y : Nat)
    (hx : x < 512) (hy : y < 512) (u : (rests (s h)).Perm (triple x))
    (v : (rests (s k)).Perm (triple y)) (ord : ordered x y = true) : x = y := by
  obtain ⟨g,gs,g4,g5,g6⟩ := reindex _ _ u
  obtain ⟨r,rs,r4,r5,r6⟩ := reindex _ _ v
  have small : ∀ i : I, 4 ≤ i.val → i = 4 ∨ i = 5 ∨ i = 6 := by decide
  simp only [ordered,decide_eq_true_eq] at ord
  have stays (i) : ((g.symm.trans r) i).val < 4 ↔ i.val < 4 := by
    rw [Equiv.trans_apply,rs,← gs (g.symm i),g.apply_symm_apply]
  have less (i : I) (hi : 4 ≤ i.val) : s h i ≤ s k ((g.symm.trans r) i) := by
    obtain ⟨j,rfl⟩ := g.surjective i
    have p : 4 ≤ j.val := not_lt.mp (mt (gs j).mpr hi.not_gt)
    rw [Equiv.trans_apply,g.symm_apply_apply,Fin.le_def]
    rcases small _ p with rfl|rfl|rfl
    · rw [g4,r4]; exact ord.1
    · rw [g5,r5]; exact ord.2.1
    rw [g6,r6]; exact ord.2.2
  have eq (i : I) (hi : 4 ≤ i.val) : (s h (g i)).val = (s k (r i)).val := by
    have w := b h k _ stays less (g i) (not_lt.mp (mt (gs i).mp hi.not_gt))
    rw [Equiv.trans_apply,g.symm_apply_apply] at w
    exact congrArg Fin.val w
  have m := eq 4 (by decide)
  have n := eq 5 (by decide)
  have l := eq 6 (by decide)
  rw [g4,r4] at m
  rw [g5,r5] at n
  rw [g6,r6] at l
  exact (compressed _ hx).trans (by rw [m,n,l];exact (compressed _ hy).symm)

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem balance_ok (b : Balanced 4 s) (h k : H) (x y : Nat)
    (hx : x < 512) (hy : y < 512) (u : (rests (s h)).Perm (triple x))
    (v : (rests (s k)).Perm (triple y)) : equalSizes x y = true := by
  by_cases e : x = y
  · simp [equalSizes,e]
  have p := mt (balance_le b h k x y hx hy u v) e
  have q := mt (balance_le b k h y x hy hx v u) (Ne.symm e)
  simp [equalSizes,p,q]

end J.Cut.Projected.Batch3

-- Pick
namespace J.Cut.Projected.Batch3
open J.Cut.Ordered.Two.Local J.Cut.Graph
open Projection Function Finset
open scoped Classical

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
def cp (σ : Equiv.Perm (Fin 4)) := key4 (σ 0).val (σ 1).val (σ 2).val (σ 3).val

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem cp_mem (σ : Equiv.Perm (Fin 4)) : cp σ ∈ cols := by
  have test : ∀ a b c e : Fin 4, a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
      key4 a.val b.val c.val e.val ∈ cols := by decide +kernel
  exact test (σ 0) (σ 1) (σ 2) (σ 3) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem key_digits {v a b c e : Nat} (ha : a < 8) (hb : b < 8) (hc : c < 8)
    (_he : e < 8) (eq : v % 4096 = key4 a b c e) :
    coord v 0 = a ∧ coord v 1 = b ∧ coord v 2 = c ∧ coord v 3 = e := by
  unfold key4 at eq
  simp only [coord,Nat.shiftRight_eq_div_pow]
  omega

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem cp_digit (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    coord (cp σ) i.val = (σ i).val := by
  have h := key_digits (v:=cp σ) (a:=(σ 0).val) (b:=(σ 1).val) (c:=(σ 2).val) (e:=(σ 3).val)
    (by omega) (by omega) (by omega) (by omega)
    (Nat.mod_eq_of_lt (by unfold cp key4;omega))
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  exact h.2.2.2

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem weave_digits (p s : Nat) :
    tail (weave p s) = s >>> 12 ∧ ∀ i : Fin 4,
      column (weave p s) i.val = coord p i.val ∧ symbol (weave p s) i.val = coord s i.val := by
  have bd (x i : Nat) : coord x i < 8 := Nat.mod_lt _ (by decide)
  have lim (i : Nat) : named p s i < 64 := by
    unfold named
    have := bd p i
    have := bd s i
    omega
  have a := lim 0
  have b := lim 1
  have c := lim 2
  have e := lim 3
  constructor
  · rw [tail,weave,Nat.shiftRight_eq_div_pow]
    omega
  intro i
  have piece : (weave p s / (2^(6*i.val))) % 64 = named p s i.val := by
    have e : ∀ i : Fin 4, i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by decide
    rcases e i with h|h|h|h <;> rw [h] <;> unfold weave <;> omega
  have hb := bd p i.val
  have hc := bd s i.val
  unfold named at piece
  simp only [column,symbol,Nat.shiftRight_eq_div_pow,pow_add]
  rw [← Nat.div_div_eq_div_mul]
  omega

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem up_mask {p s : Nat} (lt : ∀ i < 4, ∀ j < 4, i < j →
    coord p i < coord p j → coord s i < coord s j) :
    asc4 p &&& asc4 s = asc4 p := by
  apply Nat.eq_of_testBit_eq
  intro z
  rw [Nat.testBit_and]
  by_cases b : (asc4 p).testBit z = true
  · have step (i j : Nat) (hi : i < 4) (hj : j < 4) (ij : i < j)
        (u : (seed i j p).testBit z = true) : (seed i j s).testBit z = true := by
      unfold seed at u ⊢
      split at u
      · rename_i h
        rw [if_pos (lt i hi j hj ij h)]
        exact u
      simp at u
    have a01 := step 0 1 (by decide) (by decide) (by decide)
    have a02 := step 0 2 (by decide) (by decide) (by decide)
    have a03 := step 0 3 (by decide) (by decide) (by decide)
    have a12 := step 1 2 (by decide) (by decide) (by decide)
    have a13 := step 1 3 (by decide) (by decide) (by decide)
    have a23 := step 2 3 (by decide) (by decide) (by decide)
    have pass : (asc4 s).testBit z = true := by
      simp only [asc4,Nat.testBit_or,Bool.or_eq_true] at b ⊢
      grind only
    rw [b,pass];decide
  simp [b]

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
structure Placed (p : Fam) (s : Markers) (h : H) (v : Nat) : Prop where
  col : ∀ i : Fin 4, column v i.val = (p h (st i)).val
  sym : ∀ i : Fin 4, symbol v i.val = (s h (st i)).val
  last : (rests (s h)).Perm (triple (tail v))

variable {p : Fam} {s : Markers} {d : I} {C : Cards} {G : Net}
  {B S : List (List Nat)} {out : List Nat}

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem Certified.identify (ok : Certified d.val C G B S out)
    (hs : histogram d s) (h : H) :
    ∃ L ∈ C.bands, ∃ x ∈ L,
      (∀ i : Fin 4, coord x.1 i.val = (s h (st i)).val) ∧ x.2 = asc4 x.1 ∧
      (rests (s h)).Perm (triple (x.1 >>> 12)) := by
  let v := s h
  have perm := remainder_perm hs h
  have len : (leftover d.val (v 0).val (v 1).val (v 2).val (v 3).val).length = 3 :=
    perm.length_eq.symm
  have vld := ok.valid
  simp only [Cards.valid,List.all_eq_true,List.mem_range] at vld
  have u := vld _ (v 0).isLt _ (v 1).isLt _ (v 2).isLt _ (v 3).isLt
  simp only [Cards.test,len,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at u
  have m := List.mem_map_of_mem (f:=C.desc) (List.mem_range.mpr u.1.1)
  rw [ok.incidence] at m
  obtain ⟨x,mx,q⟩ := List.mem_map.mp m
  have asc := List.all_eq_true.mp ok.sorted x mx
  obtain ⟨L,hL,hx⟩ := List.mem_flatten.mp mx
  refine ⟨L,hL,x,hx,?_,beq_iff_eq.mp asc,?_⟩
  · intro i
    rw [q]
    have z := key_digits (by omega) (by omega) (by omega) (by omega) u.1.2
    fin_cases i
    · exact z.1
    · exact z.2.1
    · exact z.2.2.1
    exact z.2.2.2
  rw [q,u.2]
  exact perm

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem Certified.place (ok : Certified d.val C G B S out)
    (f : Profile 4 p s) (hs : histogram d s) (h : H) :
    ∃ i < G.n, Placed p s h (G.get i) := by
  obtain ⟨σ,colsσ⟩ := col_perm f h
  obtain ⟨L,hL,x,hx,sym,asc,r⟩ := ok.identify hs h
  have keep : asc4 (cp σ) &&& x.2 = asc4 (cp σ) := by
    rw [asc]
    apply up_mask
    intro i hi j hj ij lt
    let a : Fin 4 := ⟨i,hi⟩
    let b : Fin 4 := ⟨j,hj⟩
    rw [cp_digit σ a,cp_digit σ b,colsσ,colsσ] at lt
    rw [sym a,sym b]
    have pc : p h (st a) < p h (st b) := lt
    exact f.increasing h h _ _ (iff_of_true hi hj) (Nat.le_of_lt ij) pc.le (.inr pc.ne)
  have member : weave (cp σ) x.1 ∈ C.expand :=
    List.mem_flatMap.mpr ⟨L,hL,List.mem_flatMap.mpr ⟨_,cp_mem σ,
      List.mem_filterMap.mpr ⟨x,hx,if_pos keep⟩⟩⟩
  rw [← ok.count] at member
  obtain ⟨i,hi,q⟩ := List.mem_map.mp member
  have a := weave_digits (cp σ) x.1
  refine ⟨i,List.mem_range.mp hi,?_,?_,?_⟩
  · intro j; rw [q,(a.2 j).1,cp_digit,colsσ]
  · intro j; rw [q,(a.2 j).2,sym]
  rw [q,a.1]
  exact r

end J.Cut.Projected.Batch3

-- Group
namespace J.Cut.Projected.Batch3
open J.Cut.Ordered.Two.Local J.Cut.Graph
open Projection Function Finset
open scoped Classical

variable {p : Fam} {s : Markers} {h k : H} {G : Net} {f : H → Nat}

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem compatible_old (f : Profile 4 p s) (h k : H) (i j : Fin 4) :
    compatible i.val (p h (st i)).val (s h (st i)).val
      j.val (p k (st j)).val (s k (st j)).val = true := by
  rw [compatible]
  split
  · rename_i e
    have same : i = j := Fin.ext e.1
    subst j
    exact beq_iff_eq.mpr (congrArg Fin.val (f.same h k _ (Fin.ext e.2)))
  rename_i ne
  split
  · rename_i g
    have different : st i ≠ st j ∨ p h (st i) ≠ p k (st j) := by
      by_contra! he
      exact ne ⟨congrArg Fin.val (st_inj he.1),congrArg Fin.val he.2⟩
    exact decide_eq_true (f.increasing h k (st i) (st j) (iff_of_true i.isLt j.isLt)
      g.1 g.2 different)
  split
  · rename_i g
    have different : st j ≠ st i ∨ p k (st j) ≠ p h (st i) := by
      by_contra! he
      exact ne ⟨congrArg Fin.val (st_inj he.1.symm),congrArg Fin.val he.2.symm⟩
    exact decide_eq_true (f.increasing k h (st j) (st i) (iff_of_true j.isLt i.isLt)
      g.1 g.2 different)
  rfl

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem row_lt (G : Net) (x : Nat) : G.get x < 2^33 :=
  Nat.mod_lt _ (by decide)

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem tail_limit (G : Net) (x : Nat) : tail (G.get x) < 512 := by
  have h := row_lt G x
  rw [tail,Nat.shiftRight_eq_div_pow]
  omega

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem placed_near {i j : Nat} (pr : Profile 4 p s) (b : Balanced 4 s)
    (x : Placed p s h (G.get i)) (y : Placed p s k (G.get j)) :
    Near (G.get i) (G.get j) := by
  refine ⟨?_,balance_ok b h k _ _ (tail_limit _ _) (tail_limit _ _) x.last y.last⟩
  intro r hr t ht
  rw [x.col ⟨r,hr⟩,x.sym ⟨r,hr⟩,y.col ⟨t,ht⟩,y.sym ⟨t,ht⟩]
  exact compatible_old pr h k ⟨r,hr⟩ ⟨t,ht⟩

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem large_eq {v : Nat}
    (x : Placed p s h v) (y : Placed p s k v) :
    major p h = major p k := by
  funext i
  have sm : i.val.val < 4 := by
    have z := (mem_sdiff.mp i.property).2
    simpa only [smallBlock,mem_filter,mem_univ,true_and,not_not] using z
  exact Fin.ext ((x.col ⟨_,sm⟩).symm.trans (y.col ⟨_,sm⟩))

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
structure Realized (p : Fam) (s : Markers) (G : Net) (f : H → Nat) : Prop where
  bound : ∀ h, f h < G.n
  row : ∀ h, Placed p s h (G.get (f h))

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem Realized.sort (r : Realized p s G f) (ok : G.Sound)
    (pr : Profile 4 p s) (b : Balanced 4 s) (t : Large p) :
    ∃ xs : List H, xs.Nodup ∧ G.Clique (xs.map f) ∧
      5 ≤ xs.length ∧ xs.length ≤ 6 ∧ ∀ h, f h ∈ xs.map f := by
  let U := univ.image f
  have rep (i) (hi : i ∈ U) : ∃ h, f h = i := by
    obtain ⟨h,_,eq⟩ := mem_image.mp hi
    exact ⟨h,eq⟩
  choose g get using rep
  let back (i : Nat) := if hi : i ∈ U then g i hi else 0
  have undo (i) (hi : i ∈ U) : f (back i) = i := by
    rw [show back i = g i hi from dif_pos hi]
    exact get i hi
  let A := major p
  have subset : (univ.image A) ⊆ U.image (A ∘ back) := by
    intro x hx
    obtain ⟨h,_,rfl⟩ := mem_image.mp hx
    have hu : f h ∈ U := mem_image_of_mem _ (mem_univ _)
    refine mem_image.mpr ⟨f h,hu,?_⟩
    have a := r.row (back (f h))
    rw [undo _ hu] at a
    exact large_eq a (r.row h)
  have high : 5 ≤ U.card := (show 5 ≤ (univ.image (major p)).card from t).trans ((card_le_card subset).trans card_image_le)
  have low : U.card ≤ 6 := card_image_le.trans (by rw [card_univ,Fintype.card_fin])
  let L := U.sort (· ≤ ·)
  have ord : L.Pairwise (· < ·) := (sortedLT_sort U).pairwise
  let xs := L.map back
  have rows : xs.map f = L := by
    rw [show xs = L.map back from rfl,List.map_map]
    refine (List.map_congr_left ?_).trans (List.map_id _)
    intro i hi
    exact undo i ((mem_sort _).mp hi)
  have nd : xs.Nodup := List.Nodup.of_map f (by rw [rows]; exact sort_nodup _ _)
  have len : xs.length = U.card := by rw [← List.length_map (f:=f),rows]; exact length_sort _
  refine ⟨xs,nd,?_,by omega,by omega,?_⟩
  · rw [rows]
    have bound (i) (hi : i ∈ L) : i < G.n := by
      rw [← undo _ ((mem_sort _).mp hi)]
      exact r.bound _
    refine ⟨ord,bound,?_⟩
    intro i hi j hj lt
    have x := r.row (back i)
    have y := r.row (back j)
    rw [undo _ ((mem_sort _).mp hi)] at x
    rw [undo _ ((mem_sort _).mp hj)] at y
    exact ok.adjacent (bound i hi) (bound j hj) lt (placed_near pr b x y)
  intro h
  rw [rows]
  exact (mem_sort _).mpr (mem_image_of_mem _ (mem_univ _))

variable {d : Nat} {C : Cards} {B S : List (List Nat)} {out : List Nat}

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem Realized.enter (r : Realized p s G f) (ok : Certified d C G B S out)
    (pr : Profile 4 p s) (b : Balanced 4 s) (_t : Large p)
    (h5 : (univ.image f).card = 5) :
    ∃ xs : List H, xs.Nodup ∧ xs.length = 6 ∧ G.packed (xs.map f) ∈ out := by
  let U := univ.image f
  have rep (i) (hi : i ∈ U) : ∃ h, f h = i := by
    obtain ⟨h,_,eq⟩ := mem_image.mp hi; exact ⟨h,eq⟩
  choose g get using rep
  let back (i : Nat) := if hi : i ∈ U then g i hi else 0
  have undo (i) (hi : i ∈ U) : f (back i) = i := by
    rw [show back i = g i hi from dif_pos hi]; exact get i hi
  let L := U.sort (· ≤ ·)
  have ord : L.Pairwise (· < ·) := (sortedLT_sort U).pairwise
  let xs := L.map back
  have rows : xs.map f = L := by
    rw [show xs = L.map back from rfl, List.map_map]
    refine (List.map_congr_left ?_).trans (List.map_id _)
    intro i hi; exact undo i ((mem_sort _).mp hi)
  have nd : xs.Nodup := List.Nodup.of_map f (by rw [rows]; exact sort_nodup _ _)
  have len : xs.length = 5 := by rw [← List.length_map (f:=f), rows, length_sort, h5]
  have cl : G.Clique (xs.map f) := by
    rw [rows]
    have bound (i) (hi : i ∈ L) : i < G.n := by
      rw [← undo _ ((mem_sort _).mp hi)]; exact r.bound _
    refine ⟨ord, bound, ?_⟩
    intro i hi j hj lt
    have x := r.row (back i); have y := r.row (back j)
    rw [undo _ ((mem_sort _).mp hi)] at x; rw [undo _ ((mem_sort _).mp hj)] at y
    exact ok.ok.adjacent (bound i hi) (bound j hj) lt (placed_near pr b x y)
  have all : ∀ h, f h ∈ xs.map f := fun h => by rw [rows]; exact (mem_sort _).mpr (mem_image_of_mem _ (mem_univ _))
  have card : xs.toFinset.card = 5 := (List.toFinset_card_of_nodup nd).trans len
  have pos : 0 < (univ \ xs.toFinset).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card]; decide
  obtain ⟨j,hj⟩ := card_pos.mp pos
  have miss : j ∉ xs := fun hj' => (mem_sdiff.mp hj).2 (List.mem_toFinset.mpr hj')
  refine ⟨xs ++ [j], ?_, by simp [len], ?_⟩
  · exact List.nodup_append_comm.mp (show ([j] ++ xs).Nodup from List.nodup_cons.mpr ⟨miss,nd⟩)
  rw [← ok.output]
  have hB : xs.map f ∈ B := by rw [← ok.all5]; exact cl.mem (by rw [List.length_map, len])
  have hd : (xs.map f ++ [f j]) ∈ Net.dup B :=
    List.mem_flatMap.mpr ⟨_, hB, List.mem_map.mpr ⟨f j, all _, rfl⟩⟩
  rw [List.map_append, List.map_singleton]
  exact List.mem_map.mpr ⟨_, hd, rfl⟩

end J.Cut.Projected.Batch3

-- Out
namespace J.Cut.Projected.Batch3
open J.Cut.Ordered.Two.Local J.Cut.Graph
open Projection Function Finset
open scoped Classical

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
def lookup (w : Nat) (h : H) := w / 2^(33*h.val) % 2^33

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem digit_lookup (w : Nat) (h : H) (k b : Nat) (bound : k+b ≤ 33) :
    (w >>> (33*h.val+k)) % 2^b = (lookup w h >>> k) % 2^b := by
  simp only [lookup,Nat.shiftRight_eq_div_pow]
  rw [pow_add,← Nat.div_div_eq_div_mul]
  have div : 2^k * 2^b ∣ (2^33 : Nat) := by
    rw [← pow_add]
    exact pow_dvd_pow _ bound
  rw [← Nat.mod_mul_right_div_self (w / 2^(33*h.val)),
    ← Nat.mod_mul_right_div_self ((w / 2^(33*h.val)) % 2^33),Nat.mod_mod_of_dvd _ div]

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem cell_lookup (w : Nat) (h : H) (i : I) (hi : i.val < 4) :
    (w >>> (33*h.val+6*i.val)) % 64 =
      column (lookup w h) i.val + 8 * symbol (lookup w h) i.val := by
  have e := digit_lookup w h (6*i.val) 6 (by omega)
  change (w >>> (33*h.val+6*i.val)) % 64 = (lookup w h >>> (6*i.val)) % 64 at e
  rw [e,column,symbol]
  simp only [Nat.shiftRight_eq_div_pow,pow_add]
  rw [← Nat.div_div_eq_div_mul]
  omega

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem tail_lookup (w : Nat) (h : H) (j : Nat) (hj : j < 3) :
    (w >>> (33*h.val+(24+3*j))) % 8 = coord (tail (lookup w h)) j := by
  have e := digit_lookup w h (24+3*j) 3 (by omega)
  change (w >>> (33*h.val+(24+3*j))) % 8 = (lookup w h >>> (24+3*j)) % 8 at e
  rw [e,coord,tail]
  simp only [Nat.shiftRight_eq_div_pow,pow_add,Nat.div_div_eq_div_mul]

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
def CoveredRow (w : Nat) (h : H) (p : Fam) (s : Markers) :=
  (∀ i : I, i.val < 4 →
    (w >>> (33*h.val+6*i.val)) % 64 = (p h i).val + 8*(s h i).val) ∧
  [(s h 4).val,(s h 5).val,(s h 6).val].Perm
    [(w >>> (33*h.val+24))%8,(w >>> (33*h.val+27))%8,(w >>> (33*h.val+30))%8]

variable {p : Fam} {s : Markers} {G : Net} {f : H → Nat}

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem lift_order (r : Realized p s G f)
    (xs : List H) (nd : xs.Nodup) (len : xs.length = 6) :
    ∃ g : Equiv.Perm H, ∀ h, CoveredRow (G.packed (xs.map f)) h (p ∘ g) (s ∘ g) := by
  let u (h : H) := xs.get ⟨h.val,by omega⟩
  have inj : Injective u := by
    intro i j e
    have z : (⟨i.val,by omega⟩ : Fin xs.length) = ⟨j.val,by omega⟩ := nd.get_inj_iff.mp e
    have same := congrArg Fin.val z
    exact Fin.ext same
  let g := Equiv.ofBijective u (Finite.injective_iff_bijective.mp inj)
  let w := G.packed (xs.map f)
  have bound : ∀ y ∈ (xs.map f).map G.get, y < 2^33 := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact row_lt _ _
  refine ⟨g,fun h => ?_⟩
  have eq : lookup w h = G.get (f (g h)) := by
    have e := digits_get bound (k:=h.val) (by rw [List.length_map,List.length_map,len];exact h.isLt)
    simp only [List.getElem_map] at e
    exact e
  have real := r.row (g h)
  constructor
  · intro i hi
    rw [cell_lookup _ _ _ hi,eq,real.col ⟨_,hi⟩,real.sym ⟨_,hi⟩]
    rfl
  have perm := real.last
  rw [← eq,triple,← tail_lookup _ _ 0 (by decide),← tail_lookup _ _ 1 (by decide),
    ← tail_lookup _ _ 2 (by decide)] at perm
  exact perm

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
def Inventory (pool : List (List Nat)) :=
  ∀ d : I, d = 6 → ∃ C G B S out, out ∈ pool ∧ Certified d.val C G B S out

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem large_from {pool : List (List Nat)} (v : Inventory pool)
    (f : Profile 4 p s) (b : Balanced 4 s) (t : Large p)
    (hbig : (univ.image (major p)).card = 5)
    (hsu : (∀ h, Injective (s h))) :
    ∃ g : Equiv.Perm H, ∃ w ∈ pool.flatten, ∀ h,
      CoveredRow w h (p ∘ g) (s ∘ g) := by
  obtain ⟨d,hs⟩ := f.levels
  have hd : d = 6 := by
    by_contra hne
    have hlt : d.val < 6 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ d.isLt) (fun e => hne (Fin.ext e))
    obtain ⟨q,hq⟩ := hs 0
    let d1 : I := ⟨d.val + 1, by omega⟩
    have hlt1 : d < d1 := Nat.lt_succ_self d.val
    have hlev : J.Cut.Projected.level d d = J.Cut.Projected.level d d1 := by
      apply Fin.ext
      change d.val - (if d < d then 1 else 0) = (d.val + 1) - (if d < d1 then 1 else 0)
      rw [if_neg (lt_irrefl d), if_pos hlt1]
      omega
    have heq : s 0 (q.symm d) = s 0 (q.symm d1) := by
      rw [hq, hq, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hlev]
    have := congrArg Fin.val (q.symm.injective (hsu 0 heq))
    simp [d1] at this
  obtain ⟨C,G,B,S,out,mem,ok⟩ := v d hd
  choose u0 bound0 rows0 using ok.place f hs
  let cls (h : H) : Finset H := univ.filter fun k => major p k = major p h
  let rep (h : H) : H := (cls h).min' ⟨h, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hrep_eq {h k : H} (e : major p h = major p k) : rep h = rep k := by
    simp only [rep, cls, e]
  have hrep_maj (h : H) : major p (rep h) = major p h :=
    (mem_filter.mp (min'_mem (cls h) _)).2
  let u (h : H) := u0 (rep h)
  have hcol_eq (h : H) (i : Fin 4) : p (rep h) (st i) = p h (st i) :=
    congrFun (hrep_maj h) ⟨st i, mem_sdiff.mpr ⟨mem_univ _, by simp [smallBlock, st, i.isLt]⟩⟩
  have hsym_eq (h : H) (i : Fin 4) : s (rep h) (st i) = s h (st i) :=
    f.same (rep h) h (st i) (hcol_eq h i)
  have r : Realized p s G u := ⟨fun h => bound0 (rep h), fun h => ⟨
    fun i => (rows0 (rep h)).col i |>.trans (congrArg Fin.val (hcol_eq h i)),
    fun i => (rows0 (rep h)).sym i |>.trans (congrArg Fin.val (hsym_eq h i)),
    ((remainder_perm hs h).trans (by
      have s0 : (s h 0).val = (s (rep h) 0).val := congrArg Fin.val (hsym_eq h 0).symm
      have s1 : (s h 1).val = (s (rep h) 1).val := congrArg Fin.val (hsym_eq h 1).symm
      have s2 : (s h 2).val = (s (rep h) 2).val := congrArg Fin.val (hsym_eq h 2).symm
      have s3 : (s h 3).val = (s (rep h) 3).val := congrArg Fin.val (hsym_eq h 3).symm
      have hlo : leftover d.val (s h 0).val (s h 1).val (s h 2).val (s h 3).val =
        leftover d.val (s (rep h) 0).val (s (rep h) 1).val (s (rep h) 2).val (s (rep h) 3).val := by
        rw [s0, s1, s2, s3]
      exact hlo ▸ (remainder_perm hs (rep h)).symm)).trans (rows0 (rep h)).last⟩⟩
  have hcard5 : (univ.image u).card ≤ 5 := by
    have hsub : univ.image u ⊆ (univ.image (major p)).image (fun m =>
      if hm : ∃ h, major p h = m then u (Classical.choose hm) else 0) := by
      intro x hx; obtain ⟨h,_,rfl⟩ := mem_image.mp hx
      have hex : ∃ k, major p k = major p h := ⟨h, rfl⟩
      refine mem_image.mpr ⟨major p h, mem_image_of_mem _ (mem_univ _), ?_⟩
      rw [dif_pos hex]; exact congrArg u0 (hrep_eq (Classical.choose_spec hex))
    exact (card_le_card hsub).trans (card_image_le.trans (le_of_eq hbig))
  have hcard_ge5 : 5 ≤ (univ.image u).card := by
    have hsub : univ.image (major p) ⊆ (univ.image u).image (fun i =>
      if hi : ∃ h, u h = i then major p (Classical.choose hi) else major p 0) := by
      intro x hx; obtain ⟨h,_,rfl⟩ := mem_image.mp hx
      have hex : ∃ k, u k = u h := ⟨h, rfl⟩
      refine mem_image.mpr ⟨u h, mem_image_of_mem _ (mem_univ _), ?_⟩
      rw [dif_pos hex]
      have := r.row (Classical.choose hex); rw [Classical.choose_spec hex] at this
      exact large_eq this (r.row h)
    exact hbig ▸ (card_le_card hsub).trans card_image_le
  obtain ⟨xs,nd,len,hit⟩ := r.enter ok f b t (le_antisymm hcard5 hcard_ge5)
  obtain ⟨g,re⟩ := lift_order r xs nd len
  exact ⟨g,_,List.mem_flatten.mpr ⟨_,mem,hit⟩,re⟩

end J.Cut.Projected.Batch3
end

section

namespace J.Cut.Projected.Batch3
open Projection Function Finset
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem inventory : Inventory groups := all_layers

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem large_coverage {p : Fam} {s : H → I → I}
    (f : Profile 4 p s) (b : Balanced 4 s) (t : TripleCounts p J.Cut.Projected.triple)
    (hbig : (univ.image (major p)).card = 5)
    (hsu : (∀ h, Injective (s h))) :
    ∃ g : Equiv.Perm H, ∃ w ∈ layers, ∀ h : H,
      (∀ i : I, i.val < 4 → (w >>> (33*h.val+6*i.val)) % 64 =
        (p (g h) i).val + 8*(s (g h) i).val) ∧
      [(s (g h) 4).val,(s (g h) 5).val,(s (g h) 6).val].Perm
        [(w >>> (33*h.val+24))%8,(w >>> (33*h.val+27))%8,(w >>> (33*h.val+30))%8] :=
  large_from inventory f b t.large hbig hsu

end J.Cut.Projected.Batch3
end

section

namespace J.Cut.Projected.Cert
open Finset Function Projection
open DiffWalk.Cat DiffWalk.Pruned
variable {P S : Fam} {t : I → I} {X Y Z W : Seq} {c : H → ℚ}

/- The same assertion for the three-small-row profiles. -/
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem projected_only_three (m : Match P S X Y Z W c) (names : tags t X Y) (kind : simple t)
    (r : Relabel) (g : Equiv.Perm H) (a : ℕ) (ha : a ∈ DiffWalk.Orbit.Batch3.candidates)
    (code : ∀ (h : H) (i : I), DiffWalk.Orbit.atCell a h.val i.val =
       (rankedP r P (g h) i).val + 8 * (rankedS r S t (g h) i).val) : False :=
  via_catalogue m names kind DiffWalk.Orbit.Right.covered3 Fast.coversTriples TriplesVerified r g a ha code

end J.Cut.Projected.Cert
end

section

namespace J.Cut.Projected.Batch3
open Finset Function Projection

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem profile_entry {p : Fam} {s : H → I → I}
    (f : Profile 4 p s) (r : Regular p) (t : TripleCounts p J.Cut.Projected.triple)
    (b : Balanced 4 s)
    (hbig : (univ.image (major p)).card = 5)
    (hsu : (∀ h, Injective (s h))) :
    ∃ g : Equiv.Perm H, ∃ a ∈ DiffWalk.Orbit.Batch3.candidates,
      ∀ (h : H) (i : I), DiffWalk.Orbit.atCell a h.val i.val =
        (p (g h) i).val + 8*(s (g h) i).val := by
  have complete : CompleteLarge := by
    intro p' s' f' b' t' hbig' hsu'
    exact large_coverage f' b' t' hbig' hsu'
  exact entry_of complete DiffWalk.Fill.covered f r t b hbig hsu

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem forbidden : Exclude := by
  intro P S X Y Z W c t m names kind r g a ha code
  exact J.Cut.Projected.Cert.projected_only_three m names kind r g a ha code

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem all_entries : Entry := by
  intro p s f r t b hbig hsu
  exact profile_entry f r t b hbig hsu

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem proved_three : H3 := close_H3 all_entries forbidden

end J.Cut.Projected.Batch3
end
end

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := J.Cut.Projected.Batch3.proved_three
