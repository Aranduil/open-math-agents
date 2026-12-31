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

Leaf `H3` of `g-gasca-maeztu-7.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H3.R1` (`|image large| = 6`, `Injective U`).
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
def part0 : List Nat := readTables 37 0x8298267fa7f74034027e17dd2b12b22212206b96b52b12b22212208dc8d989089126f26e8dc8d98ac8ad3d63d558e58a8088095765758298258088095765757e17de2b12b22212206b96b62b12b22212208dc8da89089126f26e8dc8da8ac8ad3d63d558e58b8088095765758298268088095765757df7de2b12b22212206b76b62b12b22212208db8da89089126f26e8db8da8ac8ad3d63d558c58b8088095765758278268088095765758d68d58908912212207fa7f72b12b226f26e41040d8088093d63d58d68d58ac8ad5765758d68d58ac8ad6696688d68d58908914034027ff7fc2b12b22212206bf6bc2b12b22212208df8de89089126f26e8df8de8ac8ad3d63d559459180880957657582f82c8088095765757fe7fd41241338c38b6be6bd41241338c38b59359280a80b56656582e82d80a80b5665656be6bd41241366966882e82d80a80b403402
def part1 : List Nat := readTables 55 0x8d18cc8ac8ad40140081f81c8088095885877e27df1bd1be13e13d6ba6b71bd1be13e13d58f58c81281357457382a8278128135745736ba6b72b12b265d65c82a8278088094014007e27dc1bd1be13e13d6ba6b41bd1be13e13d58f58981281357457382a8248128135745736ba6b42b12b265d65c82a8248088094014007dd7dc1bd1be13e13d6b56b41bd1be13e13d58a5898128135745738258248128135745736b56b42b12b265d65c8258248088094014007fb7f61bd1be16e16d41140c8128133d43d352e52d2b12b24c34c28d78d489089165d65c8d78d48ac8ad4014008238228088095885877e27df7de2b12b22216ba6b76b62b12b22218dd8db8da89089126f8dd8db8da8ac8ad3d658f58c58b80880957682a8278268088095767e17dd7dc2b12b22206b96b56b42b12b22208dc8d98d889089126e8dc8d98d88ac8ad3d558e58a5898088095758298258248088095758ce8c985c84e2212208ce8c988a87c2212208ce8c985c84e5765758ce8c988a87c5765758ba8b285b85438c38b8ba8b288988238c38b8ba8b285b8545665658ba8b28898825665658dc8da85784f26f26e8dc8da88587d26f26e8dc8da85784f3d63d58dc8da88587d3d63d57e17de41040d38c38b6b96b641040d38c38b58e58b7fa7f75665658298267fa7f75665656b96b641040d669668
def part2 : List Nat := readTables 55 0x8d28c88698641aa1a98bf8b68af85f4991178bf8b68af88d5865638bf8b68af88d3ff65a8bf8b68af85f6372a38be8bd8b58564981188be8bd8b58845855648be8bd8b58843fe65b8be8bd8b58566362a47df7e341140f40d36f6b76bb41140f40d36f58c5907fb7f97f755882782b7fb7f97f75586b76bb41140f40d65d82782b7fb7f97f74017e17dd7dc1bd1be13e6b96b56b41bd1be13e58e58a5898128135748298258248128135746b96b56b42b12b265d8298258248088094017dd7e041040e40c36e6b56b841040e40c36e58a58d7fa7f87f65578258287fa7f87f65576b56b841040e40c65c8258287fa7f87f64007e27df7de1bd1be13d6ba6b76b61bd1be13d58f58c58b81281357382a8278268128135736ba6b76b62b12b265c82a8278268088094008bf8b588d8844c34c28bf8b588d88465d65c8bf8b585f8564014008bf8b585f8565885878cf8c686786213e13d8cf8c68a98a45745735295212ae2a94c34c281e8167f37ee5885878dd8d886586316e16d8dd8d88a78a53d43d36ba6b42ac2aa65d65c82a8247f17ef4014007e27dc41140c36f36e6ba6b441140c36f36e58f5897fb7f655855782a8247fb7f65585576ba6b441140c65d65c82a8247fb7f64014007da7d71bd1be16e16d40a4078128133d43d352a5272b12b24c34c28d18cc89089165d65c
def part3 : List Nat := readTables 55 0x69969088587d65465750e50585784f29d2a07e17de1b71b41131146b96b61b71b41131148dc8da85784f16b16c8dc8da88587d26c26d58e58b7e87e555f5608298267e87e555f56044b4462ac2aa1eb1ec57c5777f17ef55355469a6898a78a566366550f4fe8658631a61a87e27dc2ac2aa1eb1ec6ba6b42ac2aa1eb1ec58f5897f17ef55355482a8247f17ef5535546ba6b42ac2aa65465782a8247f17ef29d2a05221b74964921131148177e858357f55f5608c78853fc3f26546578c785763462a29d2a05222aa4964921eb1ec8177ef58357f5535548c78a53fc3f26636658c786363462a1a61a82ac2aa4974921eb1ec7f17ef58457f5535548c48c36ab6a76546578a78a53fd3f266366586586363562a1a61a88c48c352051c29d2a01b71b449649311311485784f4964931131147e87e558358055f56088587d58358055f56088587d3fc3f465465785784f63462c29d2a05251b449749311311481a7e558458055f5608ca87d3fd3f46546578ca84f63562c29d2a05252ac4974931eb1ec81a7f15845805535548ca8a73fd3f46636658ca86563562c1a61a88bf6a088d88787e6588bf51585f8598502a152a5271bc1b511611581f81c7ed7e65625618d18cc88f87e6596588d18cc8618502a22a152b5232b02ab1ee1ed8208187f57f05565558d28c88ab8a6667666
def part4 : List Nat := readTables 55 0x8bf8b68af68a88d3828bf8b68af4ff88d4b98bf8b68af68a85f2638bf8b68af4ff2904b98bf8b68af68a61d2638bf8b68af88d2904b98bf8b68af85f61d2638bf8b64ff88d2904b98bf8b668a85f61d2638bf8af4ff88d2904b98bf8af68a85f61d2638b68af4ff88d2904b98b68af68a85f61d2638be8bd8b55148561128be8bd8b569f8843888be8bd8b55148844bf8be8bd8b569f8562698be8bd8b55142944bf8be8bd8b569f6212698be8bd8b58842944bf8be8bd8b58566212698be8bd5148842944bf8be8bd69f8566212698be8b55148842944bf8be8b569f8566212698bd8b55148842944bf8bd8b569f8566212698358318305ed2991e984b8478463ee62636c8368338325ee2981ea84c8498483ef62536d6b96b56b41bb61e1348298258247ec2912176ba6b76b61b862313a82a8278267e929621d8c08b785f84e4931138c08b788d87c58055f8c08b788d87c3f46548c08b785f84e62c29d5252ac4974954931eb81a7f15845825805538ca8a73fd3fb3f46638ca86563563362c1a68b56a488f88c8846598b551986185e8562a28bc8b485c8564961148bc8b488a8845835608bc8b488a8843fc6578bc8b485c8566342a05222aa4964944921ec8177ef58358157f5548c78a53fc3f73f26658c786363462f62a1a844a4481b71b411311457b5797e87e555f560
def part5 : List Nat := readTables 55 0x8ba8b288928d4b34be8ba8b285b61a25d2688ba8b288228d4b34be8ba8b285461a25d2688ba88988228d4b34be8ba85b85461a25d2688b288988228d4b34be8b285b85461a25d2688ba8b229528d4b34be8ba8b262261a25d2688ba88929528d4b34be8ba85b62261a25d2688b288929528d4b34be8b285b62261a25d2688ba88229528d4b34be8ba85462261a25d2688b288229528d4b34be8b285462261a25d2681b91b662261a13213985b85462261a1321397ea7e729528d21521c88988229528d21521c88988229528d4b34be85b85462261a25d2685ea5db2ae2a91e41e83eb3dc7f37ee36736b50f4fe8a98a44c74c969a68986786216816a7d97d42ae2a91e41e85295212ae2a91e41e84094047f37ee36736b81e8167f37ee36736b5295212ae2a94b34be81e8167f37ee25d2686b51ba63462a10a1118257eb3fc3f23803876b52a963462a1e41e88257ee3fc3f236736b8c58c252051c10a1112ae2a963562a1e41e87f37ee3fd3f236736b8c58c26ab6a73803878c58c252051c4b34be8c58c26ab6a725d2681ba1b363462c10a11185c84e63462c10a1118a18a051f51d1e41e88a18a06aa6a836736b7eb7e43fc3f438038788a87c3fc3f43803876b71b363562c10a1118277e43fd3f43803876b72ae63562c1e41e88277f33fd3f436736b8bf8b68af4ff85f10c
def part6 : List Nat := readTables 55 0x5285241ba1b310a1118ce8c985c84e1321398ce8c988a87c21521c4084057eb7e438038781d8197eb7e43803875d25c81b91b613213928427a7ea7e721521c33632c8898822ff30067f67585b8543b13b28ba8b285b85410a1117d27d11b91b61321392a72a67ea7e721521c8ba8b28898823803878ba8b28898824b34be8ba8b285b85425d2688ba8b28892954b34be8ba8b285b62225d2688ba8b28822954b34be8ba8b285462225d2688ba8898822954b34be8ba85b85462225d2688b28898822954b34be8b285b85462225d2688bb8ae50f2974b34be8bb8ae69a62425d2688bb8ae4fe2974b34be8bb8ae68962425d2688bb50f4fe2974b34be8bb69a68962425d2688ae50f4fe2974b34be8ae69a68962425d2688bb8ae50f28b4b34be8bb8ae69a61825d2688bb8ae4fe28b4b34be8bb8ae68961825d2688bb50f4fe28b4b34be8bb69a68961825d2688ae50f4fe28b4b34be8ae69a68961825d2688bb8ae29728b4b34be8bb8ae62461825d2688bb50f29728b4b34be8bb69a62461825d2688ae50f29728b4b34be8ae69a62461825d2688bb4fe29728b4b34be8bb68962461825d2688ae4fe29728b4b34be8ae68962461825d2685ea5db29728b1e41e850f4fe29728b1e41e83eb3dc62461836736b69a68962461836736b50f4fe29728b4b34be69a68962461825d268
def part7 : List Nat := readTables 55 0x8ba8b288929528d4be8ba8b285b62261a2688ba8b288229528d4be8ba8b285462261a2688ba88988229528d4be8ba85b85462261a2688b288988229528d4be8b285b85462261a2686b52a963462f62a1e88257ee3fc3f73f236b1b01ae5d25c813213984083c5d25c81321397cd7cb28427a21521c87887428427a21521c87887428427a4b34be84083c5d25c825d2688bb8ae50f4fe10a1112a82a55ea5db1e41e87d37d03eb3dc36736b8bb8ae69a6893803878bb8ae50f4fe4b34be8bb8ae69a68925d2681b11ab5e95e110a1118418385e95e110a11189c89250e5051e41e889c89269969036736b7ce7c83ea3e23803878798703ea3e23803878315d21a018d1321398472846125ff21521c8315e11a018d10a1118473e26125ff3803875e95e11a218d10a11150e5051a218d10a1117bf7bb7287171321397bf7bb76175021521c3ea3e26145ff3803876996906145ff3803877ac79e72771d10a1115d25c81a019313213928427a61260521521c7ac79e7607563803877ac79e7607564b34be7ac79e72771d25d2688335c81a219313213984927a61460521521c8335e91a219310a1118493ea6146053803875e95e11ba1b310a11150e50585c84e10a1113ea3e27eb7e438038769969088a87c38038750e50588a87c4b34be69969085c84e25d2687d87d51ba1b310a111
def part8 : List Nat := readTables 55 0x8bd69084f62462125d8bb8ae50f4fe28b4b38bb8ae69a68961825d8bb8ae50f29728b4b38bb8ae69a62461825d8bb8ae4fe29728b4b38bb8ae68962461825d8bb50f4fe29728b4b38bb69a68962461825d8ae50f4fe29728b4b38ae69a68962461825d8ba8b288988228d4b38ba8b285b85461a25d8ba8b288929528d4b38ba8b285b62261a25d8ba8b288229528d4b38ba8b285462261a25d8ba88988229528d4b38ba85b85462261a25d8b288988229528d4b38b285b85462261a25d8b351388329728d4b38b369e85562461a25d8bd51088a29428d4b38bd69b85c62161a25d8b38bd29729428d4b38b38bd62462161a25d6b72ae63563362c1e48277f33fd3fb3f43678315d21a019718d1398472846126095ff21c8ba8b28898822954be8ba8b285b8546222688bb8ae50f4fe2974be8bb8ae69a6896242688b650487c2952904be8b668f84e62261d2688bb8ae50f4fe28b4be8bb8ae69a6896182688b04fd88029528b4be8b06888526226182688bb8ae50f29728b4be8bb8ae69a6246182688bb8ae4fe29728b4be8bb8ae6896246182688bb50f4fe29728b4be8bb69a6896246182688ae50f4fe29728b4be8ae69a6896246182688b650e88529028b4be8b669985761d6182688b08b629529028b4be8b08b662261d6182688ba8b288988228d4be8ba8b285b85461a268
def part9 : List Nat := readTables 55 0x89a89569d69162361e89a8955125062962918b98c16a56a28606278b98c151a51788e29a8b98c16a56a285a6278b98c151a51788829a8b98c16a586085a6278b98c151a88e88829a8b98c16a286085a6278b98c151788e88829a8b96a56a286085a6278b951a51788e88829a8c16a56a286085a6278c151a51788e88829a7d97d40d40d008608340940481080c3d03cd5295212ae2a94974928cf8c686786263562a8cf8c68a98a43fd3f281e8167f37ee58457f7e27dc0d20d106205f6ba6b40d20d106205f58f58980e80d57256f82a82480e80d57256f6ba6b42ac2aa63562a82a8247f17ef3fd3f27d87d50ce0c80850844084058068003cf3ce5285241ba1b34964938ce8c985c84e63462c8ce8c988a87c3fc3f481d8197eb7e45835807e17de0cc0c90610606b96b60cc0c906106058e58b8048015715708298268048015715706b96b61b71b463462c8298267e87e53fc3f48c08b485f8564994988c08b485f8566376368c08b488d8843ff3fe8c08b488d8845865857db7d60d30d508808740b40680f8113d23d152c5262ad2af4994988d38cb8668686376368d38cb8a88aa3ff3fe82181b7f27f45865858335c81a219f19313284927a6146116052158ba8b28898822954b38ba8b285b85462225d8bb8ae50f4fe2974b38bb8ae69a68962425d8bd50587d2972944b3
def part10 : List Nat := readTables 55 0x6806748898823a33af8af51250a4ff85148a8af69d69568a87f2568be51451150685d4788be69f69c69188b24484283d5d55c905804e87a87528727b21320989e89733932d2f82ec89e8976826763b03a48438395ec5e203703087b8713ed3e337d37689f89351250648a47889f89369d6912562448bf8b68af4ff0b40348bf8b68af68a64837a8bf8b68af4ff1984808bf8b68af68a60a24c8be8bd8b55140ba0388be8bd8b569f64e37e8be8bd8b55141a148b8be8bd8b569f6132578bf8b68af68a85f61d8bf8b68af4ff88d2908b46a386185e8566268b451888f88c8842998be8bd8b569f8566218be8bd8b551488429444c4470cc0c903903b57d57880480155955b69b68f85784f61d62151050488587d2902942a82a544b4461d41d37d37d057c57754e54d8bb8ae69a6896246188a38a23eb3dc66165f8458445ea5db0bf0bd8bb8ae50f4fe29728b7d27d10cd0cb0820812a72a680580326b26a33b33a1b91b62fa2f98ba8b285b85462261a8ba8b288988229528d8158147ea7e756e56d8c06a185f8598506258c051688d88787e29852c5260cf0ca03e03d82181b80780255e55d8d38cb8618506266258d38cb88f87e2992988b169d69568a8536238b151250a4ff8812968b869f69c69185861e8b851451150688629183f83b44d44903c03a87787357e57a55c55a
def part11 : List Nat := readTables 55 0x8b88b75145050aa0368b88b769f69063e37c8b88b751450518d4898b88b769f6905ff25583a5d30b90b30aa05787228564d64763e2128943371a019718d2f78946806126095ff3af0c50c25d35c704d0578358325d35c704d0577c57c228527920821284b84828527920821284b8482852794774898358325d35c72432550c60c05eb5e002f0368368305eb5e002f03686f86a5105041d11d286f86a69b68f3503517c67c03ec3e137537c84c8463ec3e137537c83a5d30b90aa04d05787228564d63e2082128943371a018d2eb2f78946806125ff3a33af83a5e00b90aa02f0368723e164d63e37537c8945041a018d47748989468f6125ff2432555eb5e00bb0aa02f0365105040bb0aa02f0363ec3e164f63e37537c69b68f64f63e37537c5105041a218d47748969b68f6145ff2432555d35c70b90af04d05728527964d64320821233732b1a01932eb2f77ad79d72771d4774897ad79d7607562432556806746126053a33af83e5c70bb0af04d05787627964f64320821289832b1a21932eb2f78986746146053a33af83e5eb0bb0af02f0368763ec64f64337537c8985101a219347748989869b6146052432555eb5e00ce0c802f0363ec3e180680037537c51050485c84e47748969b68f88a87c2432555d35c70cd0cb04d05728527980580320821233732b85b8542eb2f7
def part12 : List Nat := readTables 55 0x8358325d35c716215489b89633632c01c01689b89667f67536035a87887428427a4a94a184083c5d25c80800788be8af5144ff46d45f8be8af5144ff4a94a18be8af69f68a0800788be8af69f68a1621540c60c044c44702001d83683044c44702001d7c67c057d57855254f84c84657d57855254f84c8463ec3e16145ff8368305eb5e01a218d1b11ab44a4480f30ee7ce7c857b57954c54789c8926996906145ff8798703ea3e264f63e8418385e95e10bb0aa89c89250e5051a218d0c50c22cf2cb01f01e8358322cf2cb01f01e7c57c256b56755155084b84856b56755155084b8482852796126058358325d35c71a01931b01ae2ce2cc0f10ef7cd7cb56a56854a54889b89667f67561260587887428427a64d64384083c5d25c80b90af89b89633632c1a01931af1ad2cd2d00f20f07cc7ca56956c54b54989a89567a68161360a87787328028664e64883f83b5ce5d40ba0b489a8953313381a11988b88b169f68a61360a8b88b169f68a64e6488b88b15144ff0ba0b48b88b15144ff1a11988b98c151a51786085a8b98c16a56a286085a8b98c151a51788e8888b98c16a56a288e8888bc8b150e4ff0bb02f8bc8b169968a64f3758bc8b150e4ff1a24778bc8b169968a61424383e5c70bb0b80af04d87627964f64c64320889832b1a219f1932eb8986746146116053a3
def part13 : List Nat := readTables 55 0x7c67c37c239439e36084c84984839439e36084c84984822c23946d83683383243043d1620c30c75bd5bb5b30478338375bd5bb5b30477c37c718418217a12f84984d18418217a12f84984d18418217a45f8338375bd5bb5b31540c50c10c02c02ca0168358318302c02ca0167c57c17c039439e35a84b84784639439e35a84b84784622c23945f83583183043043d1540c50c25bc5b30480478358325bc5b30480477c57c218317a13012f84b84818317a13012f84b84818317a46d45f8358325bc5b31621540c50c12c02ca01c0168358312c02ca01c0167c57c139439e36035a84b84739439e36035a84b84722c23946d45f83583143043d1621540c50c22c02ca01c0168358322c02ca01c0167c57c239439e36035a84b84839439e36035a84b84822c23946d45f83583243043d1621540c30c22c02ca01c0168338322c02ca01c0167c37c239439e36035a84984839439e36035a84984822c23946d45f83383243043d16215418317a2c02ca0ed0e65bc5b339439e34f34878777c4d44e146d45f74774122c2394a94a16ed6e743043d08007878777c31131e1621541b21ac2c02ca0ed0e67cf7c939439e34f34889f8934d44e146d45f87b87122c2394a94a184383943043d08007889f89331131e16215486e86c33732b0ed0e686e86c68067434f34884b84828527946d45f
def part14 : List Nat := readTables 55 0x8368305bd5b00260237c67c01841771020ff84c8461841771020ff84c8461841772e22db8368305bd5b012c12509a09443043d01300f6d96d343043d01300f73473031131e0df0db7347304d44e11d01cc5a65a022c2391dc1d86ff6f922c2391dc1d80c60c343043d01300f83683343043d01300f86f86d31131e0df0db86f86d4d44e11d01cc7c67c322c2391dc1d884c84922c2391dc1d80c60c043043d01300f83683043043d01300f86f86a31131e0df0db86f86a4d44e11d01cc7c67c022c2391dc1d884c84622c2391dc1d80c10c043043d01300f83183043043d01300f86b86a31131e0df0db86b86a4d44e11d01cc7c17c022c2391dc1d884784622c2391dc1d878877531131e01300f18417743043d0df0db5bd5b022c2391d01cc7887754d44e11dc1d878877531131e2e22db7887754d44e112c12586f86a5105040df0db86f86a69b68f0df0db86f86a5105041d01cc86f86a69b68f1d01cc8bb8ae50f4fe0260238bb8ae69a6890260238bb8ae50f4fe1020ff8bb8ae69a6891020ff89c89250e50501300f89c89269969001300f89c89250e5051dc1d889c8926996901dc1d80c10c45bc5ba5b00488318345bc5ba5b00487c17c418318117713084784a18318117713084784a18318117746d8318345bc5ba5b01620c60c30c22c02ca01c8368338322c02ca01c
def part15 : List Nat := readTables 19 0xc50c10c043043d01383583183043043d01386e86b86a31131e0df86e86b86a4d44e11d07c57c17c022c2391dc84b84784622c2391dc0c60c30c243043d00f83683383243043d00f86f86d86c31131e0db86f86d86c4d44e11cc7c67c37c222c2391d884c84984822c2391d809b0934204250260236da6d24204250260235a759f1431481020ff7006f81431481020ff7006f81431482e22db6da6d242042512c1250c60c05bd5b0026023
def groups : List (List Nat) := [part0,part1,part2,part3,part4,part5,part6,part7,part8,part9,part10,part11,part12,part13,part14,part15]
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
  all6 : G.many B = S
  output : S.map G.packed = out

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
def seqsixes6 : Nat := 0x243b1f4820c032010ef091047de08501e804bb7a4531fe820c025de0ede91647f60850087783b7a4531fe820c025de0b3e914c7fa08300976f2cfa4592208ff3bc1dbcb3e914c876082ef076f2cfa4531fe820bbc1dbcb3e914c7fa012ef076f2cfa4411fe804bbc1dbcb3e914c106012ef076f2cfa3fd041804bbc1dbcb3e90ec106010ef076f2cfa4531fe820c025de0b3b914c7fa08300976f2cee45321d8febbc1dbcb3b914c876082ef076f2cee4531fe820bbc1dbcb3b914c7fa012ef076f2cee4411fe804bbc1dbcb3b910410a012ef076f2cee453041804bbc1dbcb3b8ff4106012ef076f2cee55928685ac28d67cb3b914c7fa08300959f2cee45321d820bbc167cb3b914c7fa082ef059f2cee4531fe804bbc167cb3b91047fa012ef059f2cee453041804bbc167cb3b8ff4106012ef059f2cee44d21a813bbb967cb3b910c80a0a2ee059f2cee45321d820bb7967cb3b914c7fa082ede59f2cee4531fe804bb7967cb3b91047fa012ede59f2cee453041804bb7967cb3b8ff4106012ede59f2cee55b2837783b7967cb3b914c875de0ede59f2cee4531fe7783b7967cb3b91047f9de0ede59f2cee4530417783b7967cb3b90ec105de0ede59f2cee3fd0417783b7967cb3b914c025de0ede59f2cee4410097783b7967cb3b8ff4025de0ede59f2cee0830097783b7967cb3b914c7f9abad3759f2cedc10ddd6ae34d567cb3b7e6be89abcd3459f2cee4411f7821407a012aa791647f60850087782a9e4411f78214079dbcaa791047de08500976f2a9e4411f780f4025dbcaa7910410a03d00976f2a9e3ef04280f4025dbcaa791647f608500876f2a9e45321d8febbc1dbcaa79164882084ef076f2a9e4591fd8213bc1dbcaa7910410a012ef076f2a9e4591fd8043bc1dbcaa790ec7f6010ef076f2a9e4590428043bc1dbcaa78fec10a010ef076f2a9e43b1f4820c032010aa490ec7d208300c7782a924591fd8214021de0aa490ec7d20830087782a9243b1f48064021de0aa490ec1060190087782a923e90418064021de0aa491647f608500876f2a924592208ff3bc1dbcaa49164882084ef076f2a924591fd8213bc1dbcaa491647f6010ef076f2a9243b1fd8043bc1dbcaa4916410a010ef076f2a923fb0428043bc1dbcaa490ec106010ef076f2a924591fd821402154eaa49164882084ef0553aa924591fd8213bc154eaa491647f6010ef0553aa9243b1fd8043bc154eaa4916410a010ef0553aa923fb0428043bc154eaa49164882084ede553aa924591fd8213b7954eaa491647f6010ede553aa9243b1fd8043b7954eaa4916410a010ede553aa923fb0428043b7954eaa49164881de0ede553aa924591fd7783b7954eaa490ec7f5de0ede553aa924590427783b7954eaa49104109de0ede553aa923fb0427783b7954eaa49164021de0ede553aa9243b0087783b7954eaa48fec021de0ede553aa920850087783b7954eaa47d7bdf9de0ede553aa924591fd745b99554eaa47e83e85d18e62553aa91bd4db96a7345954eaa490b47de3b501e76aaa824171f48f64031da4a9f914c7f9abad3752da88df9afa26af34d14b6a2391647f5d16e6552e2889fa0fa174639894b8a227d83df1cb2e475082835bd6db76a73459420a0d6e136c1a4cd124bca5da4591fd745b9954b890a914c7f9abad3752da429baadb76af34594b690a914c7f9abad37511a42a4531fe6aea96d44690a914c7f9a6ea5b511a42a452d5d69ba96d44690a8ff3575a6ea5b511a42a4591fd745b99544490a91647f5d16a5c511242a4591fd732a97144490a9163a2dccaa5c511242a3fae8b732a97144490a90ec7d14b6a26511242a3e8e6552da89944490a7e0b9954b6a26511242a4591fd745b9954b88f8914c7f9abad3752da3e24531fe6aeb4dd4468f86f5b751a9cd34511a3e24531fe6aea96d4468f8914c7f9a6ea5b511a3e2452d5d69ba96d4468f88ff3575a6ea5b511a3e24411f752e28e14468f88fbba2d4b8a38511a3e1f88e8b52e28e14468f891647f5d16e6551123e24591fd745a9714448f891647f5ccaa5c51123e2458e8b732a9714448f88feba2dccaa5c51123e24591fd745b9952148f8914c7f9abad3748523e24591fd745a9712148f891647f5ccaa5c48523e2458e8b732a9712148f88feba2dccaa5c48523e24531fe6aea96d2148f8914c7f9a6ea5b48523e2452d5d69ba96d2148f88ff3575a6ea5b48523e24531fe6aea88d2148f8914c7f9a6ea2348523e2452d5d69ba88d2148f88ff3575a6ea2348523e1f88e8b52e288d2148f87e234dd4b8a2348523e24531fe52da88d2148f8914b5754b6a2348523e23fcd5d52da88d2148f8914b4dd4b6a2348523e23fcd3752da88d2148f86aeb4dd4b6a2348523e24591fd745a8892148f891647f5ccaa2248523e2458e8b732a8892148f88feba2dccaa2248523e24591fd52e28892148f89163a2d4b8a2248523e23fae8b52e28892148f891639954b8a2248523e23fae6552e28892148f8745b9954b8a2248523e1f82e6552da8892148f87e0b5754b6a2248523e1abad374e4a6612148f8745b99539699748523e1b72d4f695b4593008e26f53539a32d154bda37df62f7d73eb90d1c48df7d7bdf9a9ed15471237dbeadd66dcb45941a8db6f5374db96d4e508236a45321d8feb9014168d9914c8763fad26505a3664592208ff39514148d991648823fcd125052365beadd66dcb45938a8736e734bd38898f4c5a1b9bd4dd36e5b5393168616aeb4dd394996439a185c10ddd6ae34d512c85e705b77139699744ba175be8d314e2a68531885a663328138898c4372169b6ed4f695b4592fc84b6f5b539a32d154be2121f60f7c6a7b4550968486e136c1a4cd124bca109b84db069334492ec8426e136c1a4c9794bb2109b84db068925e52ec8426e13499a249794bb2109b60d2668925e52ec84266d32bd0087d33b41cc1886c184029f44ed073066eb2b93929983b49cbd88cc174e52658ed272f6fa373938a98b3a01cb198cca03ee1f28e8072c7e83e85d18e6252e1601f9afa26af34d14b65807e6be89abcd345119601f9afa26af296d4465807e6be89a68a5b5119601f9ad5e69a296d4465807d13579a68a5b5119601fa0fa174639894445807e83e85d18a5c5111601fa0fa173129714445807e83a31cc4a5c5111601f42e8c73129714445807e0be614b6a26511160243ae6252da8994445807cc39894b6a265111601c16ddc4e5a65d12e5807043775ab8d3544b1601ba6d344cb22590c25807043775ab8d3542f1601c10ddd6ae22590bc5807043775a6a89642f1601c10d5c69aa2590bc5806eeb571a6a89642f1601c16ddc4e5a65d0ba580705b77139689742e9601c16ddc4cba25d0ba580705a72d32e89742e9601bb89cb4cba25d0ba5806fe356d32889642e9601ba6d5d4e4a1850ba5806fe374d12c86142e96019bacae4e4a660ed258066d32bd0087d33b416019b4caf4021f4ce6058066d32bd00876839816019b4caf3e99da0e6058066d2010fa6768398160195e8043e99da0e6058066eb2b939299839796019bacae4e49da4e5e58066eb2b933076939796019ba9c94cc1da4e5e5806572725330769397960199cca53b41ccce5e580652a010ed0733397960186e8043b41ccce5e5807e83e85d18e6252e15b9f9afa26af34d14b656e7e6be89abcd3451195b9f9afa26af296d44656e7e6be89a68a5b51195b9f9ad5e69a296d44656e7d13579a68a5b51195b9f88f9b52e28e144656e9103a314b8a3851195b9f36e8c52e28e144656e7e83e85d18e6251115b9fa0fa1746297144456e7e83e85cc4a5c51115b9fa0e8c731297144456e7d0ba31cc4a5c51115b9c16ddc4e5a65d12e56e7043775ab8d3544b15b9bacd374cc225d0e656e7043775ab8d3542f15b9bfed394e6225d0bc56e7043775ab889642f15b9c10ddd69aa2590bc56e7043571a6a89642f15b9bbad5c69aa2590bc56e6eb357939487342f15b9bfedd644ba1cd0bc56e705b77139699742e95b9c16ddc4e5a25d0ba56e705b77132e89742e95b9c169cb4cba25d0ba56e6ee272d32e89742e95b99bacae4e4a660ed256e66d32bd0087d33b415b99b4caf4021f4ce6056e66d32bd00876839815b99b4caf3e99da0e6056e66d2010fa676839815b995e8043e99da0e6056e668b2a0ed274539815b99507d33b49d14e6056e61d1f4ced274539815b99bacae4e4a660e5e56e66eb2b939276939795b99bacae4cc1da4e5e56e66ea72533076939795b995c9c94cc1da4e5e56e7e83e85d18e622c015b9c10ddd6ae34d4b0056e7e6be89abcd342c015b9fa0fa17462970b0056e7e83e85cc4a5c2c015b9fa0e8c7312970b0056e7d0ba31cc4a5c2c015b9f9afa26af296cb0056e7e6be89a68a5b2c015b9f9ad5e69a296cb0056e7d13579a68a5b2c015b9f9afa26af288cb0056e7e6be89a68a232c015b9f9ad5e69a288cb0056e7d13579a68a232c015ba440e8c52e288cb0056e91034d14b8a232c015b9f9afa252da88cb0056e7e6b5794b6a232c015b9f44d5e52da88cb0056e7e6b4d14b6a232c015b9f44d3452da88cb0056e6af34d14b6a232c015b9fa0fa17462888b0056e7e83e85cc4a222c015b9fa0e8c7312888b0056e7d0ba31cc4a222c015b9fa0fa152e2888b0056e7e83a314b8a222c015b9f42e8c52e2888b0056e7e839894b8a222c015b9f42e6252e2888b0056e74639894b8a222c015ba43ae6252da888b0056e90eb5794b6a222c015b9abcd344e4a660b0056e66eb2b93929982c015b9d18e624e5a65cb0056e705b7713969972c015b9c16ddc4e5a25cb0056e705b77132e8972c015b9c169cb4cba25cb0056e6ee272d32e8972c015b9c10ddd6ae2258b0056e7043775a6a8962c015b9c10d5c69aa258b0056e6eeb571a6a8962c015b9c10ddd6ae2178b0056e7043775a6a85e2c015b9c10d5c69aa178b0056e6eeb571a6a85e2c015b9c10ddd44b2178b0056e704357112c85e2c015b9bbad5c44b2178b0056e70434d512c85e2c015b9bbad3544b2178b0056e6ae34d512c85e2c015b9c16ddc4e5a174b0056e705b77132e85d2c015b9c169cb4cba174b0056e6ee272d32e85d2c015b9c16ddc44ba174b0056e705a72d12e85d2c015b9bb89cb44ba174b0056e705a65d12e85d2c015b9bb899744ba174b0056e4e5a65d12e85d2c015b9ab8d354021f4cb0056e66d32bd0087d32c015b99bacae4e49da4b0056e66eb2b93307692c015b99ba9c94cc1da4b0056e65727253307692c015b99b4caf4021da0b0056e66d32bcfa67682c015b99b48043e99da0b0056e657a010fa67682c015b99b4caf4021cc0b0056e66d32bcfa67302c015b99b48043e99cc0b0056e657a010fa67302c015b98749c93b49cc0b0056e61d1f4ced27302c015b99b4caf3b41cc0b0056e66d2010ed07302c015b995e8043b41cc0b0056e66d1f4ced07302c015b995e7d33b41cc0b0056e4021f4ced07302c015b99bacae4e49cbcb0056e66eb2b933072f2c015b99ba9c94cc1cbcb0056e657272533072f2c015b99bacae3b49cbcb0056e66ea724ed272f2c015b995c9c93b49cbcb0056e66ea660ed272f2c015b995c9983b49cbcb0056e4e4a660ed272f2c015b986e9983b41cbcb0056e61ba010ed072f2c015b9beadd66dcb45938a5656fab759b72d164399595beadd66dca7150e65656fab759a2c9c54399595beadb968b27150e65656eb36e5a2c9c54399595bd4dd36e5b5393165626f5374db96d4e4309589bd4dd36e5a62d0c25626f5374da9c98b4309589bd4dcb6a7262d0c25626e9b72da9c98b430958a4592208ff34490dc561914c8763fad2642d158188cc3a60c25e5090551621b0dd82e976425954188cc174e52658ed24e9621b06100a7d13b413a5886c184029f44e604e9621b06100a76839813a5886c183e89da0e604e9621a014fa276839813a58308053e89da0e604e96fa375138a99839793a588cc174e52658e5e4e9623305d39476939793a588cc174cb1da4e5e4e9623272932c76939793a582e9ca4cb1da4e5e4e961bb038ed073339793a599c8053b41ccce5e4e96072014ed073339793a5b96d2d4e2263d3164e4623305d3949963b4935dbaadce4e4a62ced24d7621b06100a7d13b4135d886c184029f44e604d7621b06100a768398135d886c183e89da0e604d7621a014fa2768398135d8308053e89da0e604d761d3044ed2745398135d9a27d13b49d14e604d76089f44ed2745398135d88cc174e52658e5e4d7623305d394769397935d88cc174cb1da4e5e4d7623272932c769397935d82e9ca4cb1da4e5e4d76af34d1394996274935d88cc174e526589d24d76ae34d500a7d1274935d886c184029f449d24d7623305d394769274935d88cc174cb1da49d24d7623272932c769274935d82e9ca4cb1da49d24d7621b06100a768274935d886c183e89da09d24d7621a014fa2768274935d8308053e89da09d24d7621b06100a730274935d886c183e89cc09d24d7621a014fa2730274935d8308053e89cc09d24d7668a728ed2730274935d9a27d13b49cc09d24d7621b060ed0730274935d8868053b41cc09d24d760c2014ed0730274935d8867d13b41cc09d24d760c1f44ed0730274935d00a7d13b41cc09d24d7623305d39472f274935d88cc174cb1cbc9d24d7623272932c72f274935d82e9ca4cb1cbc9d24d7623305ced272f274935d88c9ca3b49cbc9d24d760ba728ed272f274935d88c9963b49cbc9d24d760ba658ed272f274935d3949963b49cbc9d24d76672658ed072f274935d99c8053b41cbc9d24d76fab4c938a9a14c6134198ec9d4e226309c84d0662b278ffe7c72721341beadd66dca714e804ca6f5374db9698b3961325886c3760ba5d8e304b8621b0dd82e7b438c12e188cc3a60c25e4e2e4b862330e98307b138b92e186ec0e3689a70d3045261d3044da46ae34c9101886c183689a648a4440623305cda4698229110186ec0e3689a70d303b661bb038da269c2290ed9886c183689a648a43b661bb038da26982290ed986ec0e34e1a608a43b661b9b44d386982290ed981c6d134e1a608a43b6621b060da26992200ed988cc3a60c11488803b6621b0dcda24522200ed9886c1836891488803b6621b060d324522200ed9874c1834c91488803b66219b44d324522200ed98306d134c91488803b661b9b44d304522200ed9874c113691ab8d323a2621b060da26992290e89874c113691ab88803a261d3044da46992200e89886c183689a648803a261d3044d5c6992200e898746d23571a648803a26089b48d5c6992200e89886c3760b91488803a2621b0dcda24522200e89886c1836891488803a2621b060d324522200e89874c1834c91488803a261d1b48d324522200e898866d134c91488803a260c1b44d324522200e89beadcb4e2a62c76c3a266d32bd0087d31db0e89886c184029f4476c3a2621b060da26991db0e89886c37368914876c3a2621b060da24521db0e89886c1834c914876c3a261d3060d324521db0e898866d134c914876c3a260c1b44d324521db0e89886c37368910076c3a2621b060da24401db0e89886c1834c910076c3a261d3060d324401db0e898866d134c910076c3a260c1b44d324401db0e8998ec9d229110076c3a2621b0dc8a44401db0e89886c18229110076c3a261d30608a44401db0e898866d1229110076c3a261b9b448a44401db0e898306d1229110076c3a26219a648a44401db0e89874699229110076c3a260c1a648a44401db0e88da2699229110076c3a261830457e86ae21b8e7184ac0e6031a7086839b623305cda469822907c588cc173691a608801f1621b0dd82e45222007c588cc3a36911488801f1623305cda445222007c58746d234c91488801f1623305cd3045222007c586ec1734c11488801f16231b48d3045222007c582e6d234c11488801f1623305cda4698229077588cc173691a608801dd62330e9830452220077588cc3a36911488801dd623305cda4452220077588cc1734c11488801dd61bb05cd30452220077588c6d234c11488801dd60b9b48d30452220077586e6d134c11488801dd66eb2b93929980f88775c16ddc4e5a65c3e21dd623305d3949960f8877588cc173691a603e21dd62330e8da44520f8877588cc1736911483e21dd623305cd304520f8877586ec1734c11483e21dd6231b48d304520f8877582e6d234c11483e21dd61b3054dac4510f88775892c3d35291043e21dd62330e8da44400f8877588cc1736911003e21dd623305cd304400f8877586ec1734c11003e21dd6231b48d304400f8877582e6d234c11003e21dd62330e88a44400f8877588cc1722911003e21dd61bb05c8a44400f8877588c6d222911003e21dd61d1b488a44400f8877582e6d222911003e21dd6231a608a44400f8877586e69822911003e21dd60b9a608a44400f88774da469822911003e21dd31f98388a44400f88774c8060c1920c483e21dd
def sixes6 : List (List Nat) := nseq 0 6 625 seqsixes6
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
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem all6_6 : net6.many fives6 = sixes6 := by decide +kernel
def l6chunk129p6 : List Nat := (nseq 0 6 5 seqsixes6).map net6.packed
def l6chunk130p6 : List Nat := (nseq 30 6 100 seqsixes6).map net6.packed
def l6chunk131p6 : List Nat := (nseq 630 6 100 seqsixes6).map net6.packed
def l6chunk132p6 : List Nat := (nseq 1230 6 100 seqsixes6).map net6.packed
def l6chunk133p6 : List Nat := (nseq 1830 6 100 seqsixes6).map net6.packed
def l6chunk134p6 : List Nat := (nseq 2430 6 100 seqsixes6).map net6.packed
def l6chunk135p6 : List Nat := (nseq 3030 6 100 seqsixes6).map net6.packed
def l6chunk136p6 : List Nat := (nseq 3630 6 20 seqsixes6).map net6.packed
def layer6 : List Nat := [l6chunk129p6,l6chunk130p6,l6chunk131p6,l6chunk132p6,l6chunk133p6,l6chunk134p6,l6chunk135p6,l6chunk136p6].flatten
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem matches6 : sixes6.map net6.packed = layer6 := by
  have hsplit : sixes6 = [nseq 0 6 5 seqsixes6,nseq 30 6 100 seqsixes6,nseq 630 6 100 seqsixes6,nseq 1230 6 100 seqsixes6,nseq 1830 6 100 seqsixes6,nseq 2430 6 100 seqsixes6,nseq 3030 6 100 seqsixes6,nseq 3630 6 20 seqsixes6].flatten := by decide +kernel
  rw [hsplit, Net.fl6 net6]
  simp only [layer6, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem verified6 : Certified 6 cards6 net6 fives6 sixes6 layer6 :=
  ⟨good6, lookup6, rises6, enum6, ⟨okCells6,okMasks6,okColors6,okLike6⟩, all5_6, all6_6, matches6⟩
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
def y11 : Mat := [[189252],[185220],[56196],[189189],[188685],[181125],[52101],[19341],[185094],[184590],[53550],[181062],[52038],[180558],[19278],[49518],[17262]]
def y13 : Mat := [[189764],[185732],[88964],[189701],[188693],[181637],[84869],[19349],[185606],[184598],[86318],[181574],[84806],[180566],[19286],[82286],[17774]]
def y15 : Mat := [[190276],[186244],[121732],[190213],[188701],[182149],[117637],[19357],[186118],[184606],[119086],[182086],[117574],[180574],[19294],[115054],[18286]]
def y16 : Mat := [[190788],[186756],[154500],[190725],[188709],[182661],[150405],[19365],[186630],[184614],[151854],[182598],[150342],[180582],[19302],[147822],[18798]]
def y17 : Mat := [[190796],[186764],[154508],[190733],[189221],[182669],[150413],[52133],[186638],[185126],[152366],[182606],[150350],[181094],[52070],[148334],[51566]]
def y19 : Mat := [[222020],[217988],[56708],[221957],[221453],[213893],[52613],[19853],[217862],[217358],[53558],[213830],[52550],[213326],[19790],[49526],[17270]]
def y20 : Mat := [[222532],[218500],[89476],[222469],[221461],[214405],[85381],[19861],[218374],[217366],[86326],[214342],[85318],[213334],[19798],[82294],[17782]]
def y21 : Mat := [[222540],[218508],[89484],[222477],[221973],[214413],[85389],[52629],[218382],[217878],[86838],[214350],[85326],[213846],[52566],[82806],[50550]]
def y22 : Mat := [[223044],[219012],[122244],[222981],[221469],[214917],[118149],[19869],[218886],[217374],[119094],[214854],[118086],[213342],[19806],[115062],[18294]]
def y23 : Mat := [[223556],[219524],[155012],[223493],[221477],[215429],[150917],[19877],[219398],[217382],[151862],[215366],[150854],[213350],[19814],[147830],[18806]]
def y24 : Mat := [[223564],[219532],[155020],[223501],[221989],[215437],[150925],[52645],[219406],[217894],[152374],[215374],[150862],[213862],[52582],[148342],[51574]]
def y25 : Mat := [[224068],[220036],[187780],[224005],[221485],[215941],[183685],[19885],[219910],[217390],[184630],[215878],[183622],[213358],[19822],[180598],[19318]]
def y26 : Mat := [[224076],[220044],[187788],[224013],[221997],[215949],[183693],[52653],[219918],[217902],[185142],[215886],[183630],[213870],[52590],[181110],[52086]]
def y35 : Mat := [[152964,189252],[88452,189252],[148869,189189],[84357,189189],[151830,188685],[86310,188685],[151830,52101],[86310,52101],[18774,19341],[17766,19341],[148806,185094],[84294,185094],[148869,184590],[84357,184590]]
def y40 : Mat := [[84365,189764],[152342,189764],[148814,189764],[50534,189764],[148877,185732],[86822,88964],[152846,189701],[51605,188693],[152342,84869],[84302,84869],[82790,84869],[84365,184598],[148310,184598],[51542,184598]]
def y41 : Mat := [[84365,190276],[51605,190276],[152846,190276],[152342,190276],[148814,186244],[148310,186244],[82790,121732],[50534,121732],[152846,117637],[152342,117637],[84365,184606],[51605,184606]]
def y42 : Mat := [[148310,222020],[82790,222020],[152342,221957],[86822,221957],[148814,221957],[84302,221957],[148877,221453],[84365,221453],[51542,221453],[50534,221453],[51542,52613],[50534,52613],[148814,217358],[84302,217358]]
def y43 : Mat := [[84365,222532],[152342,222532],[148814,222532],[50534,222532],[148877,218500],[86822,89476],[152846,222469],[51605,221461],[152342,85381],[84302,85381],[82790,85381],[84365,217366],[148310,217366],[51542,217366]]
def y47 : Mat := [[153476,189252],[121220,189252],[149381,189189],[117125,189189],[151838,188685],[119078,188685],[151838,52101],[119078,52101],[18782,19341],[18278,19341],[149318,185094],[117062,185094],[149381,184590],[117125,184590]]
def y49 : Mat := [[153476,189764],[121220,189764],[149381,189701],[117125,189701],[151838,188693],[119078,188693],[151838,84869],[119078,84869],[18782,19349],[18278,19349],[149318,185606],[117062,185606],[149381,184598],[117125,184598]]
def y50 : Mat := [[153476,222020],[121220,222020],[149381,221957],[117125,221957],[151838,221453],[119078,221453],[151838,52613],[119078,52613],[18782,19853],[18278,19853],[149318,217862],[117062,217862],[149381,217358],[117125,217358]]
def y53 : Mat := [[117133,190276],[152350,190276],[149326,190276],[51046,190276],[149389,186244],[119590,121732],[153358,190213],[51613,188701],[152350,117637],[117070,117637],[115558,117637],[117133,184606],[148318,184606],[51550,184606]]
def y55 : Mat := [[117078,190796],[84318,190796],[117141,186764],[84381,186764],[149334,186764],[148830,186764],[153366,154508],[152862,154508],[116070,154508],[83814,154508],[149334,150413],[148830,150413],[116070,185126],[83814,185126]]
def y56 : Mat := [[149334,221957],[117078,221957],[148830,221957],[84318,221957],[116070,221957],[83814,221957],[149334,221453],[117078,221453],[148830,221453],[84318,221453],[116070,221453],[83814,221453]]
def y58 : Mat := [[149334,220036],[117078,220036],[148830,220036],[84318,220036],[116070,220036],[83814,220036],[149334,187780],[117078,187780],[148830,187780],[84318,187780],[116070,187780],[83814,187780]]
def y65 : Mat := [[185732,222020],[88964,222020],[181637,221957],[84869,221957],[184598,221453],[86318,221453],[184598,52613],[86318,52613],[19286,19853],[17774,19853],[181574,217862],[84806,217862],[181637,217358],[84869,217358]]
def y70 : Mat := [[189709,190276],[189205,190276],[185614,186244],[185110,186244],[84877,121732],[52117,121732],[181582,182149],[181078,182149],[185614,117637],[185110,117637],[84877,184606],[52117,184606],[82798,119086],[50542,119086]]
def y71 : Mat := [[189709,190788],[189205,190788],[185614,186756],[185110,186756],[84877,154500],[52117,154500],[181582,182661],[181078,182661],[185614,150405],[185110,150405],[84877,184614],[52117,184614],[82798,151854],[50542,151854]]
def y72 : Mat := [[181078,222020],[82798,222020],[185110,221957],[86830,221957],[181582,221957],[84814,221957],[181645,221453],[84877,221453],[52054,221453],[50542,221453],[52054,52613],[50542,52613],[181582,217358],[84814,217358]]
def y73 : Mat := [[84877,222532],[185110,222532],[181582,222532],[50542,222532],[181645,218500],[86830,89476],[185614,222469],[52117,221461],[185110,85381],[84814,85381],[82798,85381],[84877,217366],[181078,217366],[52054,217366]]
def y74 : Mat := [[84877,223044],[52117,223044],[185614,223044],[185110,223044],[181582,219012],[181078,219012],[82798,122244],[50542,122244],[185614,118149],[185110,118149],[84877,217374],[52117,217374]]
def y77 : Mat := [[186244,222532],[121732,222532],[182149,222469],[117637,222469],[184606,221461],[119086,221461],[184606,85381],[119086,85381],[19294,19861],[18286,19861],[182086,218374],[117574,218374],[182149,217366],[117637,217366]]
def y78 : Mat := [[186244,222477],[121732,222477],[186244,221973],[121732,221973],[184606,85389],[119086,85389],[184606,52629],[119086,52629],[182149,218382],[117637,218382],[182149,217878],[117637,217878]]
def y82 : Mat := [[190221,190788],[189213,190788],[186126,186756],[185118,186756],[117645,154500],[52125,154500],[182094,182661],[181086,182661],[186126,150405],[185118,150405],[117645,184614],[52125,184614],[115566,151854],[51054,151854]]
def y83 : Mat := [[186252,222540],[121740,222540],[182157,222477],[117645,222477],[185118,221973],[119598,221973],[185118,85389],[119598,85389],[52062,52629],[51054,52629],[182094,218382],[117582,218382],[182157,217878],[117645,217878]]
def y84 : Mat := [[117645,223044],[185118,223044],[182094,223044],[51054,223044],[182157,219012],[119598,122244],[186126,222981],[52125,221469],[185118,118149],[117582,118149],[115566,118149],[117645,217374],[181086,217374],[52062,217374]]
def y85 : Mat := [[190229,190796],[189725,190796],[186134,186764],[185630,186764],[117653,154508],[84893,154508],[182102,182669],[181598,182669],[186134,150413],[185630,150413],[117653,185126],[84893,185126],[116078,152366],[83822,152366]]
def y86 : Mat := [[117653,223556],[84893,223556],[186134,223556],[185630,223556],[182102,219524],[181598,219524],[116078,155012],[83822,155012],[186134,150917],[185630,150917],[117653,217382],[84893,217382]]
def y89 : Mat := [[186756,222020],[154500,222020],[182661,221957],[150405,221957],[184614,221453],[151854,221453],[184614,52613],[151854,52613],[19302,19853],[18798,19853],[182598,217862],[150342,217862],[182661,217358],[150405,217358]]
def y90 : Mat := [[186756,222532],[154500,222532],[182661,222469],[150405,222469],[184614,221461],[151854,221461],[184614,85381],[151854,85381],[19302,19861],[18798,19861],[182598,218374],[150342,218374],[182661,217366],[150405,217366]]
def y91 : Mat := [[186756,223044],[154500,223044],[182661,222981],[150405,222981],[184614,221469],[151854,221469],[184614,118149],[151854,118149],[19302,19869],[18798,19869],[182598,218886],[150342,218886],[182661,217374],[150405,217374]]
def y94 : Mat := [[182669,223044],[150413,223044],[185126,223044],[152366,223044],[182606,222981],[150350,222981],[52070,221469],[51566,221469],[185126,118149],[152366,118149],[182669,217374],[150413,217374]]
def y95 : Mat := [[150413,223556],[185126,223556],[182606,223556],[51566,223556],[182669,219524],[152366,155012],[186638,223493],[52133,221477],[185126,150917],[150350,150917],[148334,150917],[150413,217382],[181094,217382],[52070,217382]]
def y96 : Mat := [[150350,224068],[52070,224068],[150413,220036],[52133,220036],[182606,220036],[181094,220036],[186638,187780],[185126,187780],[148334,187780],[51566,187780],[182606,183685],[181094,183685],[148334,217390],[51566,217390]]
def y97 : Mat := [[150421,223556],[185638,223556],[182614,223556],[84334,223556],[182677,219524],[152878,155012],[186646,223493],[84901,221477],[185638,150917],[150358,150917],[148846,150917],[150421,217382],[181606,217382],[84838,217382]]
def y99 : Mat := [[222477,186756],[221973,186756],[222477,154500],[221973,154500],[218382,182661],[217878,182661],[218382,150405],[217878,150405],[85389,184614],[52629,184614],[85389,151854],[52629,151854]]
def y100 : Mat := [[222477,223044],[221973,223044],[218382,219012],[217878,219012],[85389,122244],[52629,122244],[214350,214917],[213846,214917],[218382,118149],[217878,118149],[85389,217374],[52629,217374],[82806,119094],[50550,119094]]
def y101 : Mat := [[222477,223556],[221973,223556],[218382,219524],[217878,219524],[85389,155012],[52629,155012],[214350,215429],[213846,215429],[218382,150917],[217878,150917],[85389,217382],[52629,217382],[82806,151862],[50550,151862]]
def y102 : Mat := [[222477,224068],[221973,224068],[218382,220036],[217878,220036],[85389,187780],[52629,187780],[214350,215941],[213846,215941],[218382,183685],[217878,183685],[85389,217390],[52629,217390],[82806,184630],[50550,184630]]
def y103 : Mat := [[222989,186756],[221981,186756],[222989,154500],[221981,154500],[218894,182661],[217886,182661],[218894,150405],[217886,150405],[118157,184614],[52637,184614],[118157,151854],[52637,151854]]
def y104 : Mat := [[222989,223556],[221981,223556],[218894,219524],[217886,219524],[118157,155012],[52637,155012],[214862,215429],[213854,215429],[218894,150917],[217886,150917],[118157,217382],[52637,217382],[115574,151862],[51062,151862]]
def y105 : Mat := [[222989,224068],[221981,224068],[218894,220036],[217886,220036],[118157,187780],[52637,187780],[214862,215941],[213854,215941],[218894,183685],[217886,183685],[118157,217390],[52637,217390],[115574,184630],[51062,184630]]
def y106 : Mat := [[222997,223564],[222493,223564],[218902,219532],[218398,219532],[118165,155020],[85405,155020],[214870,215437],[214366,215437],[218902,150925],[218398,150925],[118165,217894],[85405,217894],[116086,152374],[83830,152374]]
def y107 : Mat := [[222997,224068],[222493,224068],[218902,220036],[218398,220036],[118165,187780],[85405,187780],[214870,215941],[214366,215941],[218902,183685],[218398,183685],[118165,217390],[85405,217390],[116086,184630],[83830,184630]]
def y108 : Mat := [[222997,224076],[222493,224076],[218902,220044],[218398,220044],[118165,187788],[85405,187788],[214870,215949],[214366,215949],[218902,183693],[218398,183693],[118165,217902],[85405,217902],[116086,185142],[83830,185142]]
def y109 : Mat := [[223501,224068],[221989,224068],[219406,220036],[217894,220036],[150925,187780],[52645,187780],[215374,215941],[213862,215941],[219406,183685],[217894,183685],[150925,217390],[52645,217390],[148342,184630],[51574,184630]]
def y110 : Mat := [[223509,224076],[222501,224076],[219414,220044],[218406,220044],[150933,187788],[85413,187788],[215382,215949],[214374,215949],[219414,183693],[218406,183693],[150933,217902],[85413,217902],[148854,185142],[84342,185142]]
def y119 : Mat := [[119574,84357,189189],[83790,84357,189189],[83853,151830,188685],[51030,151830,188685],[51030,151830,52101],[83790,84357,184590]]
def y122 : Mat := [[115542,153476,189252],[82782,121220,189252],[116046,117125,189189],[50526,151838,188685],[50526,151838,52101],[116046,117125,184590]]
def y124 : Mat := [[83853,153476,189764],[116046,153476,189764],[119574,121220,189764],[50526,121220,189764],[82782,151838,84869],[115542,117125,184598]]
def y125 : Mat := [[115542,153476,222020],[82782,121220,222020],[116046,117125,221957],[50526,151838,221453],[50526,151838,52613],[116046,117125,217358]]
def y128 : Mat := [[119574,84869,221957],[83790,84869,221957],[83853,184598,221453],[51030,184598,221453],[51030,184598,52613],[83790,84869,217358]]
def y129 : Mat := [[115542,186756,222020],[82782,186756,222020],[115542,154500,222020],[82782,154500,222020]]
def y130 : Mat := [[116046,186756,222532],[50526,186756,222532],[116046,154500,222532],[50526,154500,222532]]
def y131 : Mat := [[83790,186756,223044],[51030,186756,223044],[83790,154500,223044],[51030,154500,223044]]
def y143 : Mat := [[152342,84869,221957],[84302,84869,221957],[84365,184598,221453],[51542,184598,221453],[51542,184598,52613],[84302,84869,217358]]
def y146 : Mat := [[84365,186756,223044],[51605,186756,223044],[152846,154500,223044],[152342,154500,223044]]
def y151 : Mat := [[121220,84365,189764],[153476,152342,189764],[117125,152846,189701],[151838,51605,188693],[119078,82790,84869],[149381,148310,184598]]
def y152 : Mat := [[117125,152342,221957],[149381,148814,221957],[151838,84365,221453],[119078,50534,221453],[119078,50534,52613],[149381,148814,217358]]
def y153 : Mat := [[121220,84365,222532],[153476,152342,222532],[117125,152846,222469],[151838,51605,221461],[119078,82790,85381],[149381,148310,217366]]
def y154 : Mat := []
def y162 : Mat := [[149326,185614,186756],[117133,185110,186756],[152350,84877,154500],[51046,52117,154500],[149326,185614,150405],[51046,52117,184614]]
def y163 : Mat := []
def y164 : Mat := [[149389,186244,222477],[119590,121732,221973],[51550,184606,52629],[117070,117637,218382]]
def y166 : Mat := [[148318,186756,222020],[115558,154500,222020],[149326,150405,221957],[51046,184614,221453],[51046,184614,52613],[149326,150405,217358]]
def y167 : Mat := [[117133,186756,222532],[152350,154500,222532],[149326,150405,222469],[51046,184614,221461]]
def y168 : Mat := [[117133,222477,186756],[152350,221973,154500],[149326,218382,150405],[51046,52629,184614]]
def y172 : Mat := [[152862,189709,190276],[149334,189709,190276],[117141,189205,190276],[83814,189205,190276],[117078,185110,117637],[84318,84877,184606]]
def y173 : Mat := [[117078,189709,190788],[84318,189205,190788],[149334,185110,186756],[83814,84877,154500],[149334,185110,150405],[83814,84877,184614]]
def y174 : Mat := []
def y175 : Mat := [[152862,117637,222469],[117078,117637,222469],[117141,184606,221461],[84318,184606,221461],[84318,184606,85381],[117078,117637,217366]]
def y176 : Mat := [[120102,121732,222477],[149397,186244,221973],[84318,184606,85389],[117078,117637,217878]]
def y180 : Mat := [[117141,185118,186756],[148830,185118,186756],[152862,117645,154500],[116070,117645,154500],[148830,185118,150405],[116070,117645,184614]]
def y181 : Mat := [[152862,117645,222477],[117078,117645,222477],[117141,185118,221973],[84318,185118,221973],[84318,185118,85389],[117078,117645,217878]]
def y182 : Mat := [[152862,117645,223044],[117141,185118,223044]]
def y184 : Mat := [[148830,186756,222532],[116070,154500,222532],[149334,150405,222469],[83814,184614,221461],[83814,184614,85381],[149334,150405,217366]]
def y185 : Mat := [[117141,186756,223044],[149334,186756,223044],[152862,154500,223044],[83814,154500,223044],[116070,184614,118149],[148830,150405,217374]]
def y186 : Mat := []
def y187 : Mat := [[149334,222477,186756],[117141,221973,186756],[152862,222477,154500],[83814,221973,154500],[149334,217878,150405],[83814,85389,184614]]
def y188 : Mat := [[152862,222477,223044],[149334,222477,223044],[117141,221973,223044],[83814,221973,223044],[117078,217878,118149],[84318,85389,217374]]
def y189 : Mat := [[117078,222477,223556],[84318,221973,223556],[149334,217878,219524],[83814,85389,155012],[149334,217878,150917],[83814,85389,217382]]
def y190 : Mat := [[84381,221981,186756],[153366,222989,154500],[148830,217886,150405],[116070,118157,184614]]
def y191 : Mat := [[117141,217886,219524],[148830,217886,219524],[152862,118157,155012],[116070,118157,155012],[148830,217886,150917],[116070,118157,217382]]
def y218 : Mat := [[189709,117133,190276],[189205,152350,190276],[185110,149389,186244],[84877,119590,121732],[185614,117070,117637],[52117,51550,184606]]
def y226 : Mat := [[117637,117078,221957],[117637,116070,221957],[184606,148830,221453],[184606,84318,221453]]
def y229 : Mat := [[121732,84877,222532],[186244,185110,222532],[117637,185614,222469],[184606,52117,221461],[119086,82798,85381],[182149,181078,217366]]
def y230 : Mat := [[185118,148830,221957],[185118,84318,221957],[117645,117078,221453],[117645,116070,221453]]
def y231 : Mat := [[117645,117078,220036],[117645,116070,220036],[185118,148830,187780],[185118,84318,187780]]
def y232 : Mat := [[185118,221973,186756],[117645,222477,154500],[182094,218382,182661],[51054,52629,151854]]
def y235 : Mat := []
def y236 : Mat := [[185630,222477,186756],[117653,221973,154500],[182102,217878,182661],[83822,85389,151854]]
def y237 : Mat := [[117590,222477,224068],[84830,221973,224068],[182102,217878,220036],[83822,85389,187780],[182102,217878,183685],[83822,85389,217390]]
def y238 : Mat := [[186134,222989,186756],[84893,221981,154500],[181598,217886,182661],[116078,118157,151854]]
def y239 : Mat := [[117653,217886,220036],[181598,217886,220036],[185630,118157,187780],[116078,118157,187780],[181598,217886,183685],[116078,118157,217390]]
def y241 : Mat := [[150405,149334,221957],[150405,148830,221957],[184614,116070,221453],[184614,83814,221453]]
def y243 : Mat := [[154500,84877,222532],[186756,185110,222532],[150405,185614,222469],[184614,52117,221461],[151854,82798,85381],[182661,181078,217366]]
def y244 : Mat := [[154500,84877,223044],[154500,52117,223044],[186756,185614,223044],[186756,185110,223044]]
def y246 : Mat := [[154500,117645,223044],[186756,185118,223044],[150405,186126,222981],[184614,52125,221469],[151854,115566,118149],[182661,181086,217374]]
def y247 : Mat := [[186756,222477,223044],[154500,222477,223044],[186756,221973,223044],[154500,221973,223044]]
def y248 : Mat := [[185638,222477,223044],[152878,222477,223044],[182677,221973,223044],[150421,221973,223044]]
def y249 : Mat := [[182614,222989,223556],[84334,221981,223556],[182677,217886,219524],[152878,118157,155012]]
def y250 : Mat := [[150358,222989,224068],[84838,221981,224068],[150421,217886,220036],[185638,118157,187780]]
def y251 : Mat := [[150421,222997,223564],[185638,222493,223564],[182677,218398,219532],[152878,118165,155020],[150358,218902,150925],[84838,85405,217894]]
def y252 : Mat := [[182614,218902,220036],[150421,218398,220036],[185638,118165,187780],[84334,85405,187780],[182614,218902,183685],[84334,85405,217390]]
def y253 : Mat := [[150421,217894,220036],[181606,217894,220036],[185638,150925,187780],[148846,150925,187780],[181606,217894,183685],[148846,150925,217390]]
def y254 : Mat := [[182118,222477,223044],[149358,222477,223044],[182118,221973,223044],[149358,221973,223044]]
def y255 : Mat := [[182622,222477,223556],[117102,222477,223556],[182622,221973,223556],[117102,221973,223556]]
def y256 : Mat := [[150366,222477,224068],[117606,222477,224068],[150366,221973,224068],[117606,221973,224068]]
def y257 : Mat := [[186150,222997,223564],[182622,222997,223564],[150429,222493,223564],[117102,222493,223564],[150366,218398,150925],[117606,118165,217894]]
def y258 : Mat := [[150366,222997,224068],[117606,222493,224068],[182622,218398,220036],[117102,118165,187780],[182622,218398,183685],[117102,118165,217390]]
def y259 : Mat := [[150366,222997,224076],[117606,222493,224076],[182622,218398,220044],[117102,118165,187788],[182622,218398,183693],[117102,118165,217902]]
def y260 : Mat := [[150429,217894,220036],[182118,217894,220036],[186150,150925,187780],[149358,150925,187780],[182118,217894,183685],[149358,150925,217390]]
def y261 : Mat := [[150429,218406,220044],[182118,218406,220044],[186150,150933,187788],[149358,150933,187788],[182118,218406,183693],[149358,150933,217902]]
def y264 : Mat := [[222020,148310,186244],[222020,82790,121732],[221957,152342,117637],[221453,84365,184606]]
def y265 : Mat := [[221957,152350,117637],[221957,117070,117637],[217358,117070,117637],[221453,117133,184606],[221453,51550,184606],[52613,51550,184606]]
def y266 : Mat := [[221957,181582,182149],[217358,181582,182149],[221957,185110,117637],[221453,84877,184606],[221453,50542,119086],[52613,50542,119086]]
def y267 : Mat := [[221957,181582,182661],[217358,181582,182661],[221957,185110,150405],[221453,84877,184614],[221453,50542,151854],[52613,50542,151854]]
def y268 : Mat := [[222532,148814,186244],[222532,50534,121732],[222469,152846,117637],[221461,51605,184606]]
def y269 : Mat := [[222532,149389,186244],[222532,119590,121732],[222469,117070,117637],[221461,51550,184606]]
def y271 : Mat := [[222532,185118,186756],[222532,117645,154500],[222469,182094,182661],[221461,51054,151854]]
def y272 : Mat := [[222540,148830,186764],[222540,116070,154508],[222477,149334,150413],[217878,149334,150413],[221973,83814,185126],[85389,83814,185126]]
def y273 : Mat := [[217878,149334,220036],[217878,117078,220036],[85389,84318,187780],[85389,83814,187780]]
def y274 : Mat := [[222477,117645,223044],[221973,185118,223044],[217878,182157,219012],[85389,119598,122244],[218382,117582,118149],[52629,52062,217374]]
def y275 : Mat := [[222477,182102,182669],[217878,182102,182669],[222477,185630,150413],[221973,117653,185126],[221973,83822,152366],[85389,83822,152366]]
def y276 : Mat := [[221973,117653,223556],[222477,185630,223556],[217878,182102,219524],[85389,83822,155012]]
def y277 : Mat := [[222477,182669,223044],[222477,150413,223044],[221973,185126,223044],[221973,152366,223044]]
def y278 : Mat := [[222477,150413,223556],[221973,185126,223556],[217878,182669,219524],[85389,152366,155012],[218382,150350,150917],[52629,52070,217382]]
def y279 : Mat := [[217878,150413,220036],[218382,182606,220036],[85389,185126,187780],[52629,51566,187780],[218382,182606,183685],[52629,51566,217390]]
def y282 : Mat := [[223052,117141,186764],[223052,149334,186764],[223052,152862,154508],[223052,83814,154508],[217886,148830,150413],[118157,116070,185126]]
def y283 : Mat := [[217886,148830,220036],[217886,84318,220036],[118157,117078,187780],[118157,116070,187780]]
def y284 : Mat := [[223052,185630,186764],[223052,117653,154508],[217886,181598,182669],[222989,186134,150413],[221981,84893,185126],[118157,116078,152366]]
def y285 : Mat := [[221981,84893,223556],[222989,186134,223556],[217886,181598,219524],[118157,116078,155012]]
def y286 : Mat := [[222989,150413,223556],[221981,185126,223556],[217886,182669,219524],[118157,152366,155012],[218894,150350,150917],[52637,52070,217382]]
def y287 : Mat := [[217886,150413,220036],[218894,182606,220036],[118157,185126,187780],[52637,51566,187780],[218894,182606,183685],[52637,51566,217390]]
def y288 : Mat := [[222997,150421,223556],[222493,185638,223556],[218398,182677,219524],[118165,152878,155012],[218902,150358,150917],[85405,84838,217382]]
def y289 : Mat := []
def y290 : Mat := [[223556,117645,222477],[223556,185118,221973],[155012,51054,52629],[219524,182094,218382]]
def y296 : Mat := [[119574,119574,84357,189189],[83790,83790,84357,189189],[83853,83853,151830,188685],[51030,51030,151830,188685],[51030,51030,151830,52101],[83790,83790,84357,184590]]
def y298 : Mat := [[115542,115542,153476,189252],[82782,82782,121220,189252],[116046,116046,117125,189189],[50526,50526,151838,188685],[50526,50526,151838,52101],[116046,116046,117125,184590]]
def y300 : Mat := [[83853,83853,153476,189764],[116046,116046,153476,189764],[119574,119574,121220,189764],[50526,50526,121220,189764],[82782,82782,151838,84869],[115542,115542,117125,184598]]
def y301 : Mat := [[115542,115542,153476,222020],[82782,82782,121220,222020],[116046,116046,117125,221957],[50526,50526,151838,221453],[50526,50526,151838,52613],[116046,116046,117125,217358]]
def y303 : Mat := [[119574,119574,84869,221957],[83790,83790,84869,221957],[83853,83853,184598,221453],[51030,51030,184598,221453],[51030,51030,184598,52613],[83790,83790,84869,217358]]
def y304 : Mat := [[115542,115542,186756,222020],[82782,82782,186756,222020],[115542,115542,154500,222020],[82782,82782,154500,222020]]
def y305 : Mat := [[116046,116046,186756,222532],[50526,50526,186756,222532],[116046,116046,154500,222532],[50526,50526,154500,222532]]
def y306 : Mat := [[83790,83790,186756,223044],[51030,51030,186756,223044],[83790,83790,154500,223044],[51030,51030,154500,223044]]
def y326 : Mat := [[152342,152342,84869,221957],[84302,84302,84869,221957],[84365,84365,184598,221453],[51542,51542,184598,221453],[51542,51542,184598,52613],[84302,84302,84869,217358]]
def y327 : Mat := [[84365,84365,186756,223044],[51605,51605,186756,223044],[152846,152846,154500,223044],[152342,152342,154500,223044]]
def y330 : Mat := [[84365,121220,84365,189764],[152342,153476,152342,189764],[152846,117125,152846,189701],[51605,151838,51605,188693],[82790,119078,82790,84869],[148310,149381,148310,184598]]
def y331 : Mat := [[84365,121220,84365,222532],[152342,153476,152342,222532],[152846,117125,152846,222469],[51605,151838,51605,221461],[82790,119078,82790,85381],[148310,149381,148310,217366]]
def y341 : Mat := []
def y350 : Mat := [[149389,149389,186244,222477],[119590,119590,121732,221973],[51550,51550,184606,52629],[117070,117070,117637,218382]]
def y351 : Mat := [[148318,148318,186756,222020],[115558,115558,154500,222020],[149326,149326,150405,221957],[51046,51046,184614,221453],[51046,51046,184614,52613],[149326,149326,150405,217358]]
def y352 : Mat := [[117133,117133,186756,222532],[152350,152350,154500,222532],[149326,149326,150405,222469],[51046,51046,184614,221461]]
def y355 : Mat := [[117133,189709,117133,190276],[152350,189205,152350,190276],[149389,185110,149389,186244],[119590,84877,119590,121732],[117070,185614,117070,117637],[51550,52117,51550,184606]]
def y359 : Mat := [[119590,121732,84877,222532],[149389,186244,185110,222532],[117070,117637,185614,222469],[51550,184606,52117,221461]]
def y360 : Mat := [[152350,154500,84877,222532],[117133,186756,185110,222532],[149326,150405,185614,222469],[51046,184614,52117,221461]]
def y361 : Mat := [[152350,154500,84877,223044],[51046,154500,52117,223044],[149326,186756,185614,223044],[117133,186756,185110,223044]]
def y362 : Mat := [[117133,186756,222477,223044],[152350,154500,221973,223044]]
def y363 : Mat := [[152350,221957,152350,117637],[117070,221957,117070,117637],[117070,217358,117070,117637],[117133,221453,117133,184606],[51550,221453,51550,184606],[51550,52613,51550,184606]]
def y367 : Mat := [[152862,152862,189709,190276],[149334,149334,189709,190276],[117141,117141,189205,190276],[83814,83814,189205,190276],[117078,117078,185110,117637],[84318,84318,84877,184606]]
def y368 : Mat := [[117078,117078,189709,190788],[84318,84318,189205,190788],[149334,149334,185110,186756],[83814,83814,84877,154500],[149334,149334,185110,150405],[83814,83814,84877,184614]]
def y369 : Mat := [[152862,152862,117637,222469],[117078,117078,117637,222469],[117141,117141,184606,221461],[84318,84318,184606,221461],[84318,84318,184606,85381],[117078,117078,117637,217366]]
def y370 : Mat := [[120102,120102,121732,222477],[149397,149397,186244,221973],[84318,84318,184606,85389],[117078,117078,117637,217878]]
def y373 : Mat := [[117141,117141,185118,186756],[148830,148830,185118,186756],[152862,152862,117645,154500],[116070,116070,117645,154500],[148830,148830,185118,150405],[116070,116070,117645,184614]]
def y374 : Mat := [[152862,152862,117645,222477],[117078,117078,117645,222477],[117141,117141,185118,221973],[84318,84318,185118,221973],[84318,84318,185118,85389],[117078,117078,117645,217878]]
def y375 : Mat := [[152862,152862,117645,223044],[117141,117141,185118,223044]]
def y376 : Mat := [[148830,148830,186756,222532],[116070,116070,154500,222532],[149334,149334,150405,222469],[83814,83814,184614,221461],[83814,83814,184614,85381],[149334,149334,150405,217366]]
def y377 : Mat := [[117141,117141,186756,223044],[149334,149334,186756,223044],[152862,152862,154500,223044],[83814,83814,154500,223044],[116070,116070,184614,118149],[148830,148830,150405,217374]]
def y378 : Mat := [[149334,149334,222477,186756],[117141,117141,221973,186756],[152862,152862,222477,154500],[83814,83814,221973,154500],[149334,149334,217878,150405],[83814,83814,85389,184614]]
def y379 : Mat := [[152862,152862,222477,223044],[149334,149334,222477,223044],[117141,117141,221973,223044],[83814,83814,221973,223044],[117078,117078,217878,118149],[84318,84318,85389,217374]]
def y380 : Mat := [[117078,117078,222477,223556],[84318,84318,221973,223556],[149334,149334,217878,219524],[83814,83814,85389,155012],[149334,149334,217878,150917],[83814,83814,85389,217382]]
def y381 : Mat := [[84381,84381,221981,186756],[153366,153366,222989,154500],[148830,148830,217886,150405],[116070,116070,118157,184614]]
def y382 : Mat := [[117141,117141,217886,219524],[148830,148830,217886,219524],[152862,152862,118157,155012],[116070,116070,118157,155012],[148830,148830,217886,150917],[116070,116070,118157,217382]]
def y384 : Mat := [[149334,186756,222477,223044],[152862,154500,222477,223044],[117141,186756,221973,223044],[83814,154500,221973,223044]]
def y385 : Mat := [[117141,223052,117141,186764],[149334,223052,149334,186764],[152862,223052,152862,154508],[83814,223052,83814,154508],[148830,217886,148830,150413],[116070,118157,116070,185126]]
def y405 : Mat := []
def y417 : Mat := [[185614,149326,185614,186756],[185110,117133,185110,186756],[84877,152350,84877,154500],[52117,51046,52117,154500],[185614,149326,185614,150405],[52117,51046,52117,184614]]
def y423 : Mat := [[185110,117637,117078,221957],[84877,184606,84318,221453]]
def y425 : Mat := [[84877,121732,84877,222532],[185110,186244,185110,222532],[185614,117637,185614,222469],[52117,184606,52117,221461],[82798,119086,82798,85381],[181078,182149,181078,217366]]
def y427 : Mat := [[185110,150405,149334,221957],[84877,184614,83814,221453]]
def y429 : Mat := [[84877,154500,84877,222532],[185110,186756,185110,222532],[185614,150405,185614,222469],[52117,184614,52117,221461],[82798,151854,82798,85381],[181078,182661,181078,217366]]
def y430 : Mat := [[84877,154500,84877,223044],[52117,154500,52117,223044],[185614,186756,185614,223044],[185110,186756,185110,223044]]
def y437 : Mat := []
def y438 : Mat := []
def y444 : Mat := [[186244,222020,148310,186244],[121732,222020,82790,121732],[117637,221957,152342,117637],[184606,221453,84365,184606]]
def y445 : Mat := [[186244,222532,148814,186244],[121732,222532,50534,121732],[117637,222469,152846,117637],[184606,221461,51605,184606]]
def y446 : Mat := [[186244,222532,149389,186244],[121732,222532,119590,121732],[117637,222469,117070,117637],[184606,221461,51550,184606]]
def y450 : Mat := [[117645,152862,117645,223044],[185118,117141,185118,223044]]
def y453 : Mat := [[117645,154500,117645,223044],[185118,186756,185118,223044],[186126,150405,186126,222981],[52125,184614,52125,221469],[115566,151854,115566,118149],[181086,182661,181086,217374]]
def y454 : Mat := [[117645,154500,222477,223044],[185118,186756,221973,223044]]
def y455 : Mat := [[117645,222477,117645,223044],[185118,221973,185118,223044],[182157,217878,182157,219012],[119598,85389,119598,122244],[117582,218382,117582,118149],[52062,52629,52062,217374]]
def y457 : Mat := [[117590,117590,222477,224068],[84830,84830,221973,224068],[182102,182102,217878,220036],[83822,83822,85389,187780],[182102,182102,217878,183685],[83822,83822,85389,217390]]
def y458 : Mat := [[186134,186134,222989,186756],[84893,84893,221981,154500],[181598,181598,217886,182661],[116078,116078,118157,151854]]
def y459 : Mat := [[117653,117653,217886,220036],[181598,181598,217886,220036],[185630,185630,118157,187780],[116078,116078,118157,187780],[181598,181598,217886,183685],[116078,116078,118157,217390]]
def y460 : Mat := [[185630,186756,222477,223044],[117653,154500,221973,223044]]
def y462 : Mat := [[182102,222477,182669,223044],[185630,222477,150413,223044],[117653,221973,185126,223044],[83822,221973,152366,223044]]
def y463 : Mat := [[84893,221981,84893,223556],[186134,222989,186134,223556],[181598,217886,181598,219524],[116078,118157,116078,155012]]
def y465 : Mat := []
def y466 : Mat := []
def y468 : Mat := [[154500,152862,117645,223044],[186756,117141,185118,223044]]
def y472 : Mat := [[150405,185118,148830,221957],[184614,117645,116070,221453]]
def y473 : Mat := [[186756,185630,222477,186756],[154500,117653,221973,154500],[182661,182102,217878,182661],[151854,83822,85389,151854]]
def y476 : Mat := [[186756,222532,185118,186756],[154500,222532,117645,154500],[182661,222469,182094,182661],[151854,221461,51054,151854]]
def y480 : Mat := [[186764,222540,148830,186764],[154508,222540,116070,154508],[150413,222477,149334,150413],[150413,217878,149334,150413],[185126,221973,83814,185126],[185126,85389,83814,185126]]
def y481 : Mat := [[150413,217878,149334,220036],[185126,85389,83814,187780]]
def y482 : Mat := [[185126,221973,117653,223556],[150413,222477,185630,223556],[182669,217878,182102,219524],[152366,85389,83822,155012]]
def y483 : Mat := [[182669,222477,182669,223044],[150413,222477,150413,223044],[185126,221973,185126,223044],[152366,221973,152366,223044]]
def y484 : Mat := [[150413,222477,150413,223556],[185126,221973,185126,223556],[182669,217878,182669,219524],[152366,85389,152366,155012],[150350,218382,150350,150917],[52070,52629,52070,217382]]
def y485 : Mat := [[150413,217886,148830,220036],[185126,118157,116070,187780]]
def y486 : Mat := [[186764,223052,185630,186764],[154508,223052,117653,154508],[182669,217886,181598,182669],[150413,222989,186134,150413],[185126,221981,84893,185126],[152366,118157,116078,152366]]
def y487 : Mat := [[185126,221981,84893,223556],[150413,222989,186134,223556],[182669,217886,181598,219524],[152366,118157,116078,155012]]
def y488 : Mat := [[150413,222989,150413,223556],[185126,221981,185126,223556],[182669,217886,182669,219524],[152366,118157,152366,155012],[150350,218894,150350,150917],[52070,52637,52070,217382]]
def y490 : Mat := [[185638,185638,222477,223044],[152878,152878,222477,223044],[182677,182677,221973,223044],[150421,150421,221973,223044]]
def y492 : Mat := [[150358,150358,222989,224068],[84838,84838,221981,224068],[150421,150421,217886,220036],[185638,185638,118157,187780]]
def y493 : Mat := [[150421,150421,222997,223564],[185638,185638,222493,223564],[182677,182677,218398,219532],[152878,152878,118165,155020],[150358,150358,218902,150925],[84838,84838,85405,217894]]
def y494 : Mat := [[150421,150421,217894,220036],[181606,181606,217894,220036],[185638,185638,150925,187780],[148846,148846,150925,187780],[181606,181606,217894,183685],[148846,148846,150925,217390]]
def y495 : Mat := [[150421,222997,150421,223556],[185638,222493,185638,223556],[182677,218398,182677,219524],[152878,118165,152878,155012],[150358,218902,150358,150917],[84838,85405,84838,217382]]
def y496 : Mat := [[182118,182118,222477,223044],[149358,149358,222477,223044],[182118,182118,221973,223044],[149358,149358,221973,223044]]
def y497 : Mat := [[182622,182622,222477,223556],[117102,117102,222477,223556],[182622,182622,221973,223556],[117102,117102,221973,223556]]
def y498 : Mat := [[150366,150366,222477,224068],[117606,117606,222477,224068],[150366,150366,221973,224068],[117606,117606,221973,224068]]
def y499 : Mat := [[186150,186150,222997,223564],[182622,182622,222997,223564],[150429,150429,222493,223564],[117102,117102,222493,223564],[150366,150366,218398,150925],[117606,117606,118165,217894]]
def y500 : Mat := [[150366,150366,222997,224068],[117606,117606,222493,224068],[182622,182622,218398,220036],[117102,117102,118165,187780],[182622,182622,218398,183685],[117102,117102,118165,217390]]
def y501 : Mat := [[150366,150366,222997,224076],[117606,117606,222493,224076],[182622,182622,218398,220044],[117102,117102,118165,187788],[182622,182622,218398,183693],[117102,117102,118165,217902]]
def y502 : Mat := [[150429,150429,217894,220036],[182118,182118,217894,220036],[186150,186150,150925,187780],[149358,149358,150925,187780],[182118,182118,217894,183685],[149358,149358,150925,217390]]
def y503 : Mat := [[150429,150429,218406,220044],[182118,182118,218406,220044],[186150,186150,150933,187788],[149358,149358,150933,187788],[182118,182118,218406,183693],[149358,149358,150933,217902]]
def y504 : Mat := [[222020,115542,153476,222020],[222020,82782,121220,222020],[221957,116046,117125,221957],[221453,50526,151838,221453],[52613,50526,151838,52613],[217358,116046,117125,217358]]
def y505 : Mat := [[221957,152342,84869,221957],[221957,84302,84869,221957],[221453,84365,184598,221453],[221453,51542,184598,221453],[52613,51542,184598,52613],[217358,84302,84869,217358]]
def y506 : Mat := [[221957,117125,152342,221957],[221957,149381,148814,221957],[221453,151838,84365,221453],[221453,119078,50534,221453],[52613,119078,50534,52613],[217358,149381,148814,217358]]
def y507 : Mat := []
def y508 : Mat := []
def y509 : Mat := [[221957,221957,181582,182149],[217358,217358,181582,182149],[221957,221957,185110,117637],[221453,221453,84877,184606],[221453,221453,50542,119086],[52613,52613,50542,119086]]
def y510 : Mat := [[221957,221957,181582,182661],[217358,217358,181582,182661],[221957,221957,185110,150405],[221453,221453,84877,184614],[221453,221453,50542,151854],[52613,52613,50542,151854]]
def y511 : Mat := []
def y512 : Mat := [[222477,117133,222477,186756],[221973,152350,221973,154500],[218382,149326,218382,150405],[52629,51046,52629,184614]]
def y513 : Mat := [[222477,152862,117645,223044],[221973,117141,185118,223044]]
def y514 : Mat := []
def y515 : Mat := [[217878,117645,117078,220036],[85389,185118,84318,187780]]
def y516 : Mat := [[221973,185118,221973,186756],[222477,117645,222477,154500],[218382,182094,218382,182661],[52629,51054,52629,151854]]
def y517 : Mat := []
def y518 : Mat := [[222477,186756,222477,223044],[222477,154500,222477,223044],[221973,186756,221973,223044],[221973,154500,221973,223044]]
def y519 : Mat := [[222477,222477,182102,182669],[217878,217878,182102,182669],[222477,222477,185630,150413],[221973,221973,117653,185126],[221973,221973,83822,152366],[85389,85389,83822,152366]]
def y520 : Mat := [[222477,223556,117645,222477],[221973,223556,185118,221973],[52629,155012,51054,52629],[218382,219524,182094,218382]]
def y522 : Mat := []
def y523 : Mat := []
def y524 : Mat := [[222989,182614,222989,223556],[221981,84334,221981,223556],[217886,182677,217886,219524],[118157,152878,118157,155012]]
def y525 : Mat := []
def y526 : Mat := []
def y527 : Mat := [[223556,221973,117653,223556],[223556,222477,185630,223556],[219524,217878,182102,219524],[155012,85389,83822,155012]]
def y528 : Mat := []
def y529 : Mat := []
def y530 : Mat := [[220036,182614,218902,220036],[220036,150421,218398,220036],[187780,185638,118165,187780],[187780,84334,85405,187780],[183685,182614,218902,183685],[217390,84334,85405,217390]]
def y531 : Mat := [[220036,150421,217894,220036],[220036,181606,217894,220036],[187780,185638,150925,187780],[187780,148846,150925,187780],[183685,181606,217894,183685],[217390,148846,150925,217390]]
def y532 : Mat := [[224068,150366,222997,224068],[224068,117606,222493,224068],[220036,182622,218398,220036],[187780,117102,118165,187780],[183685,182622,218398,183685],[217390,117102,118165,217390]]
def y533 : Mat := [[220036,217878,150413,220036],[220036,218382,182606,220036],[187780,85389,185126,187780],[187780,52629,51566,187780],[183685,218382,182606,183685],[217390,52629,51566,217390]]
def y534 : Mat := [[220036,217886,150413,220036],[220036,218894,182606,220036],[187780,118157,185126,187780],[187780,52637,51566,187780],[183685,218894,182606,183685],[217390,52637,51566,217390]]
def y535 : Mat := []
def y550 : Mat := []
def y554 : Mat := []
def y556 : Mat := []
def y587 : Mat := []
def y595 : Mat := []
def y600 : Mat := [[148310,186244,222020,148310,186244],[82790,121732,222020,82790,121732],[152342,117637,221957,152342,117637],[84365,184606,221453,84365,184606]]
def y601 : Mat := [[148814,186244,222532,148814,186244],[50534,121732,222532,50534,121732],[152846,117637,222469,152846,117637],[51605,184606,221461,51605,184606]]
def y602 : Mat := []
def y615 : Mat := [[153476,222020,115542,153476,222020],[121220,222020,82782,121220,222020],[117125,221957,116046,117125,221957],[151838,221453,50526,151838,221453],[151838,52613,50526,151838,52613],[117125,217358,116046,117125,217358]]
def y616 : Mat := [[117125,221957,117125,152342,221957],[149381,221957,149381,148814,221957],[151838,221453,151838,84365,221453],[119078,221453,119078,50534,221453],[119078,52613,119078,50534,52613],[149381,217358,149381,148814,217358]]
def y621 : Mat := [[119590,119590,121732,84877,222532],[149389,149389,186244,185110,222532],[117070,117070,117637,185614,222469],[51550,51550,184606,52117,221461]]
def y635 : Mat := [[149389,186244,222532,149389,186244],[119590,121732,222532,119590,121732],[117070,117637,222469,117070,117637],[51550,184606,221461,51550,184606]]
def y637 : Mat := [[117133,222477,117133,222477,186756],[152350,221973,152350,221973,154500],[149326,218382,149326,218382,150405],[51046,52629,51046,52629,184614]]
def y642 : Mat := [[117078,185110,117637,117078,221957],[84318,84877,184606,84318,221453]]
def y643 : Mat := [[149334,185110,150405,149334,221957],[83814,84877,184614,83814,221453]]
def y651 : Mat := [[152862,154500,152862,117645,223044],[117141,186756,117141,185118,223044]]
def y654 : Mat := [[149334,150413,217878,149334,220036],[83814,185126,85389,83814,187780]]
def y655 : Mat := [[148830,150413,217886,148830,220036],[116070,185126,118157,116070,187780]]
def y656 : Mat := [[152862,222477,152862,117645,223044],[117141,221973,117141,185118,223044]]
def y670 : Mat := [[189189,119574,119574,84357,189189],[189189,83790,83790,84357,189189],[188685,83853,83853,151830,188685],[188685,51030,51030,151830,188685],[52101,51030,51030,151830,52101],[184590,83790,83790,84357,184590]]
def y671 : Mat := [[189252,115542,115542,153476,189252],[189252,82782,82782,121220,189252],[189189,116046,116046,117125,189189],[188685,50526,50526,151838,188685],[52101,50526,50526,151838,52101],[184590,116046,116046,117125,184590]]
def y684 : Mat := [[189764,83853,83853,153476,189764],[189764,116046,116046,153476,189764],[189764,119574,119574,121220,189764],[189764,50526,50526,121220,189764],[84869,82782,82782,151838,84869],[184598,115542,115542,117125,184598]]
def y686 : Mat := [[189764,84365,121220,84365,189764],[189764,152342,153476,152342,189764],[189701,152846,117125,152846,189701],[188693,51605,151838,51605,188693],[84869,82790,119078,82790,84869],[184598,148310,149381,148310,184598]]
def y694 : Mat := [[84869,221957,152342,84869,221957],[84869,221957,84302,84869,221957],[184598,221453,84365,184598,221453],[184598,221453,51542,184598,221453],[184598,52613,51542,184598,52613],[84869,217358,84302,84869,217358]]
def y695 : Mat := []
def y698 : Mat := [[84877,119590,121732,84877,222532],[185110,149389,186244,185110,222532],[185614,117070,117637,185614,222469],[52117,51550,184606,52117,221461]]
def y699 : Mat := [[84877,152350,154500,84877,222532],[185110,117133,186756,185110,222532],[185614,149326,150405,185614,222469],[52117,51046,184614,52117,221461]]
def y706 : Mat := [[185110,185110,117637,117078,221957],[84877,84877,184606,84318,221453]]
def y709 : Mat := []
def y710 : Mat := []
def y712 : Mat := []
def y713 : Mat := []
def y715 : Mat := []
def y716 : Mat := []
def y720 : Mat := [[186244,149389,149389,186244,222477],[121732,119590,119590,121732,221973],[184606,51550,51550,184606,52629],[117637,117070,117070,117637,218382]]
def y721 : Mat := [[190276,117133,189709,117133,190276],[190276,152350,189205,152350,190276],[186244,149389,185110,149389,186244],[121732,119590,84877,119590,121732],[117637,117070,185614,117070,117637],[184606,51550,52117,51550,184606]]
def y722 : Mat := [[190276,152862,152862,189709,190276],[190276,149334,149334,189709,190276],[190276,117141,117141,189205,190276],[190276,83814,83814,189205,190276],[117637,117078,117078,185110,117637],[184606,84318,84318,84877,184606]]
def y723 : Mat := [[121732,120102,120102,121732,222477],[186244,149397,149397,186244,221973],[184606,84318,84318,184606,85389],[117637,117078,117078,117637,217878]]
def y728 : Mat := []
def y729 : Mat := []
def y732 : Mat := []
def y733 : Mat := [[182149,221957,221957,181582,182149],[182149,217358,217358,181582,182149],[117637,221957,221957,185110,117637],[184606,221453,221453,84877,184606],[119086,221453,221453,50542,119086],[119086,52613,52613,50542,119086]]
def y735 : Mat := [[117645,152862,152862,117645,223044],[185118,117141,117141,185118,223044]]
def y736 : Mat := [[117645,117645,152862,117645,223044],[185118,185118,117141,185118,223044]]
def y738 : Mat := [[117645,154500,152862,117645,223044],[185118,186756,117141,185118,223044]]
def y740 : Mat := [[185118,186756,222532,185118,186756],[117645,154500,222532,117645,154500],[182094,182661,222469,182094,182661],[51054,151854,221461,51054,151854]]
def y741 : Mat := [[117645,222477,152862,117645,223044],[185118,221973,117141,185118,223044]]
def y742 : Mat := [[185118,221973,185118,221973,186756],[117645,222477,117645,222477,154500],[182094,218382,182094,218382,182661],[51054,52629,51054,52629,151854]]
def y743 : Mat := [[117645,222477,223556,117645,222477],[185118,221973,223556,185118,221973],[51054,52629,155012,51054,52629],[182094,218382,219524,182094,218382]]
def y746 : Mat := [[185630,186756,185630,222477,186756],[117653,154500,117653,221973,154500],[182102,182661,182102,217878,182661],[83822,151854,83822,85389,151854]]
def y748 : Mat := [[117653,185126,221973,117653,223556],[185630,150413,222477,185630,223556],[182102,182669,217878,182102,219524],[83822,152366,85389,83822,155012]]
def y749 : Mat := [[185630,186764,223052,185630,186764],[117653,154508,223052,117653,154508],[181598,182669,217886,181598,182669],[186134,150413,222989,186134,150413],[84893,185126,221981,84893,185126],[116078,152366,118157,116078,152366]]
def y750 : Mat := [[117653,223556,221973,117653,223556],[185630,223556,222477,185630,223556],[182102,219524,217878,182102,219524],[83822,155012,85389,83822,155012]]
def y751 : Mat := [[186756,115542,115542,186756,222020],[186756,82782,82782,186756,222020],[154500,115542,115542,154500,222020],[154500,82782,82782,154500,222020]]
def y752 : Mat := [[186756,116046,116046,186756,222532],[186756,50526,50526,186756,222532],[154500,116046,116046,154500,222532],[154500,50526,50526,154500,222532]]
def y753 : Mat := [[186756,83790,83790,186756,223044],[186756,51030,51030,186756,223044],[154500,83790,83790,154500,223044],[154500,51030,51030,154500,223044]]
def y754 : Mat := [[186756,84365,84365,186756,223044],[186756,51605,51605,186756,223044],[154500,152846,152846,154500,223044],[154500,152342,152342,154500,223044]]
def y755 : Mat := [[186756,117133,117133,186756,222532],[154500,152350,152350,154500,222532],[150405,149326,149326,150405,222469],[184614,51046,51046,184614,221461]]
def y756 : Mat := [[186756,117133,186756,222477,223044],[154500,152350,154500,221973,223044]]
def y757 : Mat := [[190788,117078,117078,189709,190788],[190788,84318,84318,189205,190788],[186756,149334,149334,185110,186756],[154500,83814,83814,84877,154500],[150405,149334,149334,185110,150405],[184614,83814,83814,84877,184614]]
def y758 : Mat := [[186756,117141,117141,185118,186756],[186756,148830,148830,185118,186756],[154500,152862,152862,117645,154500],[154500,116070,116070,117645,154500],[150405,148830,148830,185118,150405],[184614,116070,116070,117645,184614]]
def y761 : Mat := [[186756,185614,149326,185614,186756],[186756,185110,117133,185110,186756],[154500,84877,152350,84877,154500],[154500,52117,51046,52117,154500],[150405,185614,149326,185614,150405],[184614,52117,51046,52117,184614]]
def y762 : Mat := [[154500,84877,154500,84877,223044],[154500,52117,154500,52117,223044],[186756,185614,186756,185614,223044],[186756,185110,186756,185110,223044]]
def y764 : Mat := [[154500,117645,154500,222477,223044],[186756,185118,186756,221973,223044]]
def y765 : Mat := []
def y766 : Mat := []
def y770 : Mat := []
def y771 : Mat := [[182661,221957,221957,181582,182661],[182661,217358,217358,181582,182661],[150405,221957,221957,185110,150405],[184614,221453,221453,84877,184614],[151854,221453,221453,50542,151854],[151854,52613,52613,50542,151854]]
def y772 : Mat := [[154500,222477,152862,117645,223044],[186756,221973,117141,185118,223044]]
def y773 : Mat := [[186756,222477,186756,222477,223044],[154500,222477,154500,222477,223044],[186756,221973,186756,221973,223044],[154500,221973,154500,221973,223044]]
def y774 : Mat := [[186764,117141,223052,117141,186764],[186764,149334,223052,149334,186764],[154508,152862,223052,152862,154508],[154508,83814,223052,83814,154508],[150413,148830,217886,148830,150413],[185126,116070,118157,116070,185126]]
def y775 : Mat := [[185126,84893,221981,84893,223556],[150413,186134,222989,186134,223556],[182669,181598,217886,181598,219524],[152366,116078,118157,116078,155012]]
def y778 : Mat := [[150413,150413,217886,148830,220036],[185126,185126,118157,116070,187780]]
def y779 : Mat := [[185126,185126,221981,84893,223556],[150413,150413,222989,186134,223556],[182669,182669,217886,181598,219524],[152366,152366,118157,116078,155012]]
def y781 : Mat := []
def y782 : Mat := []
def y783 : Mat := [[182669,222477,222477,182102,182669],[182669,217878,217878,182102,182669],[150413,222477,222477,185630,150413],[185126,221973,221973,117653,185126],[152366,221973,221973,83822,152366],[152366,85389,85389,83822,152366]]
def y784 : Mat := []
def y785 : Mat := []
def y786 : Mat := []
def y787 : Mat := []
def y789 : Mat := [[182614,222989,182614,222989,223556],[84334,221981,84334,221981,223556],[182677,217886,182677,217886,219524],[152878,118157,152878,118157,155012]]
def y790 : Mat := []
def y791 : Mat := []
def y792 : Mat := []
def y793 : Mat := []
def y794 : Mat := []
def y795 : Mat := []
def y796 : Mat := [[222020,115542,115542,153476,222020],[222020,82782,82782,121220,222020],[221957,116046,116046,117125,221957],[221453,50526,50526,151838,221453],[52613,50526,50526,151838,52613],[217358,116046,116046,117125,217358]]
def y797 : Mat := [[221957,119574,119574,84869,221957],[221957,83790,83790,84869,221957],[221453,83853,83853,184598,221453],[221453,51030,51030,184598,221453],[52613,51030,51030,184598,52613],[217358,83790,83790,84869,217358]]
def y798 : Mat := [[221957,152342,152342,84869,221957],[221957,84302,84302,84869,221957],[221453,84365,84365,184598,221453],[221453,51542,51542,184598,221453],[52613,51542,51542,184598,52613],[217358,84302,84302,84869,217358]]
def y799 : Mat := [[222020,148318,148318,186756,222020],[222020,115558,115558,154500,222020],[221957,149326,149326,150405,221957],[221453,51046,51046,184614,221453],[52613,51046,51046,184614,52613],[217358,149326,149326,150405,217358]]
def y800 : Mat := [[221957,152350,221957,152350,117637],[221957,117070,221957,117070,117637],[217358,117070,217358,117070,117637],[221453,117133,221453,117133,184606],[221453,51550,221453,51550,184606],[52613,51550,52613,51550,184606]]
def y801 : Mat := [[221957,150405,185118,148830,221957],[221453,184614,117645,116070,221453]]
def y802 : Mat := []
def y803 : Mat := []
def y804 : Mat := [[222532,84365,121220,84365,222532],[222532,152342,153476,152342,222532],[222469,152846,117125,152846,222469],[221461,51605,151838,51605,221461],[85381,82790,119078,82790,85381],[217366,148310,149381,148310,217366]]
def y805 : Mat := [[222469,152862,152862,117637,222469],[222469,117078,117078,117637,222469],[221461,117141,117141,184606,221461],[221461,84318,84318,184606,221461],[85381,84318,84318,184606,85381],[217366,117078,117078,117637,217366]]
def y806 : Mat := [[222532,148830,148830,186756,222532],[222532,116070,116070,154500,222532],[222469,149334,149334,150405,222469],[221461,83814,83814,184614,221461],[85381,83814,83814,184614,85381],[217366,149334,149334,150405,217366]]
def y807 : Mat := [[222532,84877,121732,84877,222532],[222532,185110,186244,185110,222532],[222469,185614,117637,185614,222469],[221461,52117,184606,52117,221461],[85381,82798,119086,82798,85381],[217366,181078,182149,181078,217366]]
def y808 : Mat := [[222532,84877,154500,84877,222532],[222532,185110,186756,185110,222532],[222469,185614,150405,185614,222469],[221461,52117,184614,52117,221461],[85381,82798,151854,82798,85381],[217366,181078,182661,181078,217366]]
def y809 : Mat := []
def y810 : Mat := []
def y811 : Mat := [[222477,152862,152862,117645,222477],[222477,117078,117078,117645,222477],[221973,117141,117141,185118,221973],[221973,84318,84318,185118,221973],[85389,84318,84318,185118,85389],[217878,117078,117078,117645,217878]]
def y812 : Mat := [[222477,149334,149334,222477,186756],[221973,117141,117141,221973,186756],[222477,152862,152862,222477,154500],[221973,83814,83814,221973,154500],[217878,149334,149334,217878,150405],[85389,83814,83814,85389,184614]]
def y813 : Mat := [[222477,117645,154500,222477,223044],[221973,185118,186756,221973,223044]]
def y814 : Mat := [[222477,185630,186756,222477,223044],[221973,117653,154500,221973,223044]]
def y815 : Mat := [[222540,186764,222540,148830,186764],[222540,154508,222540,116070,154508],[222477,150413,222477,149334,150413],[217878,150413,217878,149334,150413],[221973,185126,221973,83814,185126],[85389,185126,85389,83814,185126]]
def y816 : Mat := [[222477,182669,222477,182669,223044],[222477,150413,222477,150413,223044],[221973,185126,221973,185126,223044],[221973,152366,221973,152366,223044]]
def y817 : Mat := [[222477,185638,185638,222477,223044],[222477,152878,152878,222477,223044],[221973,182677,182677,221973,223044],[221973,150421,150421,221973,223044]]
def y818 : Mat := [[222477,182118,182118,222477,223044],[222477,149358,149358,222477,223044],[221973,182118,182118,221973,223044],[221973,149358,149358,221973,223044]]
def y819 : Mat := [[222477,182622,182622,222477,223556],[222477,117102,117102,222477,223556],[221973,182622,182622,221973,223556],[221973,117102,117102,221973,223556]]
def y820 : Mat := [[222477,150366,150366,222477,224068],[222477,117606,117606,222477,224068],[221973,150366,150366,221973,224068],[221973,117606,117606,221973,224068]]
def y821 : Mat := []
def y822 : Mat := []
def y823 : Mat := []
def y824 : Mat := [[217878,220036,217878,150413,220036],[218382,220036,218382,182606,220036],[85389,187780,85389,185126,187780],[52629,187780,52629,51566,187780],[218382,183685,218382,182606,183685],[52629,217390,52629,51566,217390]]
def y825 : Mat := [[223044,152350,154500,84877,223044],[223044,51046,154500,52117,223044],[223044,149326,186756,185614,223044],[223044,117133,186756,185110,223044]]
def y827 : Mat := [[223044,117141,117141,186756,223044],[223044,149334,149334,186756,223044],[223044,152862,152862,154500,223044],[223044,83814,83814,154500,223044],[118149,116070,116070,184614,118149],[217374,148830,148830,150405,217374]]
def y828 : Mat := [[223044,152862,152862,222477,223044],[223044,149334,149334,222477,223044],[223044,117141,117141,221973,223044],[223044,83814,83814,221973,223044],[118149,117078,117078,217878,118149],[217374,84318,84318,85389,217374]]
def y829 : Mat := [[223044,149334,186756,222477,223044],[223044,152862,154500,222477,223044],[223044,117141,186756,221973,223044],[223044,83814,154500,221973,223044]]
def y830 : Mat := [[223044,117645,154500,117645,223044],[223044,185118,186756,185118,223044],[222981,186126,150405,186126,222981],[221469,52125,184614,52125,221469],[118149,115566,151854,115566,118149],[217374,181086,182661,181086,217374]]
def y831 : Mat := [[223044,117645,154500,222477,223044],[223044,185118,186756,221973,223044]]
def y832 : Mat := [[223044,117645,222477,117645,223044],[223044,185118,221973,185118,223044],[219012,182157,217878,182157,219012],[122244,119598,85389,119598,122244],[118149,117582,218382,117582,118149],[217374,52062,52629,52062,217374]]
def y833 : Mat := [[223044,182102,222477,182669,223044],[223044,185630,222477,150413,223044],[223044,117653,221973,185126,223044],[223044,83822,221973,152366,223044]]
def y834 : Mat := [[223044,154500,152862,117645,223044],[223044,186756,117141,185118,223044]]
def y835 : Mat := [[223044,222477,152862,117645,223044],[223044,221973,117141,185118,223044]]
def y836 : Mat := [[221981,84381,84381,221981,186756],[222989,153366,153366,222989,154500],[217886,148830,148830,217886,150405],[118157,116070,116070,118157,184614]]
def y837 : Mat := [[222989,186134,186134,222989,186756],[221981,84893,84893,221981,154500],[217886,181598,181598,217886,182661],[118157,116078,116078,118157,151854]]
def y838 : Mat := [[221981,84893,221981,84893,223556],[222989,186134,222989,186134,223556],[217886,181598,217886,181598,219524],[118157,116078,118157,116078,155012]]
def y839 : Mat := []
def y840 : Mat := []
def y841 : Mat := []
def y842 : Mat := [[217886,220036,217886,150413,220036],[218894,220036,218894,182606,220036],[118157,187780,118157,185126,187780],[52637,187780,52637,51566,187780],[218894,183685,218894,182606,183685],[52637,217390,52637,51566,217390]]
def y843 : Mat := [[218902,220036,182614,218902,220036],[218398,220036,150421,218398,220036],[118165,187780,185638,118165,187780],[85405,187780,84334,85405,187780],[218902,183685,182614,218902,183685],[85405,217390,84334,85405,217390]]
def y844 : Mat := [[222997,224068,150366,222997,224068],[222493,224068,117606,222493,224068],[218398,220036,182622,218398,220036],[118165,187780,117102,118165,187780],[218398,183685,182622,218398,183685],[118165,217390,117102,118165,217390]]
def y845 : Mat := [[223556,117078,117078,222477,223556],[223556,84318,84318,221973,223556],[219524,149334,149334,217878,219524],[155012,83814,83814,85389,155012],[150917,149334,149334,217878,150917],[217382,83814,83814,85389,217382]]
def y846 : Mat := [[219524,117141,117141,217886,219524],[219524,148830,148830,217886,219524],[155012,152862,152862,118157,155012],[155012,116070,116070,118157,155012],[150917,148830,148830,217886,150917],[217382,116070,116070,118157,217382]]
def y847 : Mat := [[223556,150413,222477,150413,223556],[223556,185126,221973,185126,223556],[219524,182669,217878,182669,219524],[155012,152366,85389,152366,155012],[150917,150350,218382,150350,150917],[217382,52070,52629,52070,217382]]
def y848 : Mat := [[223556,150413,222989,150413,223556],[223556,185126,221981,185126,223556],[219524,182669,217886,182669,219524],[155012,152366,118157,152366,155012],[150917,150350,218894,150350,150917],[217382,52070,52637,52070,217382]]
def y849 : Mat := [[223556,150421,222997,150421,223556],[223556,185638,222493,185638,223556],[219524,182677,218398,182677,219524],[155012,152878,118165,152878,155012],[150917,150358,218902,150358,150917],[217382,84838,85405,84838,217382]]
def y850 : Mat := []
def y851 : Mat := []
def y852 : Mat := [[223564,150421,150421,222997,223564],[223564,185638,185638,222493,223564],[219532,182677,182677,218398,219532],[155020,152878,152878,118165,155020],[150925,150358,150358,218902,150925],[217894,84838,84838,85405,217894]]
def y853 : Mat := [[223564,186150,186150,222997,223564],[223564,182622,182622,222997,223564],[223564,150429,150429,222493,223564],[223564,117102,117102,222493,223564],[150925,150366,150366,218398,150925],[217894,117606,117606,118165,217894]]
def y854 : Mat := [[217894,220036,150421,217894,220036],[217894,220036,181606,217894,220036],[150925,187780,185638,150925,187780],[150925,187780,148846,150925,187780],[217894,183685,181606,217894,183685],[150925,217390,148846,150925,217390]]
def y855 : Mat := []
def y856 : Mat := [[224068,117590,117590,222477,224068],[224068,84830,84830,221973,224068],[220036,182102,182102,217878,220036],[187780,83822,83822,85389,187780],[183685,182102,182102,217878,183685],[217390,83822,83822,85389,217390]]
def y857 : Mat := [[220036,117653,117653,217886,220036],[220036,181598,181598,217886,220036],[187780,185630,185630,118157,187780],[187780,116078,116078,118157,187780],[183685,181598,181598,217886,183685],[217390,116078,116078,118157,217390]]
def y858 : Mat := [[224068,150358,150358,222989,224068],[224068,84838,84838,221981,224068],[220036,150421,150421,217886,220036],[187780,185638,185638,118157,187780]]
def y859 : Mat := [[220036,150421,150421,217894,220036],[220036,181606,181606,217894,220036],[187780,185638,185638,150925,187780],[187780,148846,148846,150925,187780],[183685,181606,181606,217894,183685],[217390,148846,148846,150925,217390]]
def y860 : Mat := [[224068,150366,150366,222997,224068],[224068,117606,117606,222493,224068],[220036,182622,182622,218398,220036],[187780,117102,117102,118165,187780],[183685,182622,182622,218398,183685],[217390,117102,117102,118165,217390]]
def y861 : Mat := [[220036,150429,150429,217894,220036],[220036,182118,182118,217894,220036],[187780,186150,186150,150925,187780],[187780,149358,149358,150925,187780],[183685,182118,182118,217894,183685],[217390,149358,149358,150925,217390]]
def y862 : Mat := [[220036,217878,117645,117078,220036],[187780,85389,185118,84318,187780]]
def y863 : Mat := []
def y864 : Mat := []
def y865 : Mat := [[224076,150366,150366,222997,224076],[224076,117606,117606,222493,224076],[220044,182622,182622,218398,220044],[187788,117102,117102,118165,187788],[183693,182622,182622,218398,183693],[217902,117102,117102,118165,217902]]
def y866 : Mat := [[220044,150429,150429,218406,220044],[220044,182118,182118,218406,220044],[187788,186150,186150,150933,187788],[187788,149358,149358,150933,187788],[183693,182118,182118,218406,183693],[217902,149358,149358,150933,217902]]
def y876 : Mat := []
def y878 : Mat := []
def y880 : Mat := []
def y930 : Mat := [[84357,189189,119574,119574,84357,189189],[84357,189189,83790,83790,84357,189189],[151830,188685,83853,83853,151830,188685],[151830,188685,51030,51030,151830,188685],[151830,52101,51030,51030,151830,52101],[84357,184590,83790,83790,84357,184590]]
def y940 : Mat := []
def y943 : Mat := []
def y948 : Mat := []
def y952 : Mat := [[152342,117125,221957,117125,152342,221957],[148814,149381,221957,149381,148814,221957],[84365,151838,221453,151838,84365,221453],[50534,119078,221453,119078,50534,221453],[50534,119078,52613,119078,50534,52613],[148814,149381,217358,149381,148814,217358]]
def y962 : Mat := []
def y973 : Mat := []
def y974 : Mat := []
def y985 : Mat := []
def y986 : Mat := []
def y989 : Mat := [[153476,189252,115542,115542,153476,189252],[121220,189252,82782,82782,121220,189252],[117125,189189,116046,116046,117125,189189],[151838,188685,50526,50526,151838,188685],[151838,52101,50526,50526,151838,52101],[117125,184590,116046,116046,117125,184590]]
def y992 : Mat := [[153476,189764,83853,83853,153476,189764],[153476,189764,116046,116046,153476,189764],[121220,189764,119574,119574,121220,189764],[121220,189764,50526,50526,121220,189764],[151838,84869,82782,82782,151838,84869],[117125,184598,115542,115542,117125,184598]]
def y993 : Mat := [[121220,189764,84365,121220,84365,189764],[153476,189764,152342,153476,152342,189764],[117125,189701,152846,117125,152846,189701],[151838,188693,51605,151838,51605,188693],[119078,84869,82790,119078,82790,84869],[149381,184598,148310,149381,148310,184598]]
def y995 : Mat := []
def y996 : Mat := [[153476,222020,115542,115542,153476,222020],[121220,222020,82782,82782,121220,222020],[117125,221957,116046,116046,117125,221957],[151838,221453,50526,50526,151838,221453],[151838,52613,50526,50526,151838,52613],[117125,217358,116046,116046,117125,217358]]
def y997 : Mat := [[121220,222532,84365,121220,84365,222532],[153476,222532,152342,153476,152342,222532],[117125,222469,152846,117125,152846,222469],[151838,221461,51605,151838,51605,221461],[119078,85381,82790,119078,82790,85381],[149381,217366,148310,149381,148310,217366]]
def y1015 : Mat := [[152350,84877,152350,154500,84877,222532],[117133,185110,117133,186756,185110,222532],[149326,185614,149326,150405,185614,222469],[51046,52117,51046,184614,52117,221461]]
def y1018 : Mat := []
def y1019 : Mat := []
def y1021 : Mat := []
def y1026 : Mat := []
def y1028 : Mat := []
def y1029 : Mat := [[149326,186756,185614,149326,185614,186756],[117133,186756,185110,117133,185110,186756],[152350,154500,84877,152350,84877,154500],[51046,154500,52117,51046,52117,154500],[149326,150405,185614,149326,185614,150405],[51046,184614,52117,51046,52117,184614]]
def y1030 : Mat := []
def y1032 : Mat := []
def y1045 : Mat := []
def y1046 : Mat := []
def y1047 : Mat := []
def y1049 : Mat := []
def y1051 : Mat := [[152862,117645,154500,152862,117645,223044],[117141,185118,186756,117141,185118,223044]]
def y1052 : Mat := [[152862,117645,222477,152862,117645,223044],[117141,185118,221973,117141,185118,223044]]
def y1053 : Mat := []
def y1054 : Mat := []
def y1055 : Mat := []
def y1056 : Mat := []
def y1057 : Mat := []
def y1058 : Mat := []
def y1059 : Mat := [[148830,222540,186764,222540,148830,186764],[116070,222540,154508,222540,116070,154508],[149334,222477,150413,222477,149334,150413],[149334,217878,150413,217878,149334,150413],[83814,221973,185126,221973,83814,185126],[83814,85389,185126,85389,83814,185126]]
def y1060 : Mat := []
def y1062 : Mat := []
def y1063 : Mat := []
def y1064 : Mat := []
def y1104 : Mat := []
def y1109 : Mat := []
def y1110 : Mat := []
def y1118 : Mat := [[84869,84869,221957,152342,84869,221957],[84869,84869,221957,84302,84869,221957],[184598,184598,221453,84365,184598,221453],[184598,184598,221453,51542,184598,221453],[184598,184598,52613,51542,184598,52613],[84869,84869,217358,84302,84869,217358]]
def y1119 : Mat := []
def y1120 : Mat := [[84869,221957,119574,119574,84869,221957],[84869,221957,83790,83790,84869,221957],[184598,221453,83853,83853,184598,221453],[184598,221453,51030,51030,184598,221453],[184598,52613,51030,51030,184598,52613],[84869,217358,83790,83790,84869,217358]]
def y1121 : Mat := [[84869,221957,152342,152342,84869,221957],[84869,221957,84302,84302,84869,221957],[184598,221453,84365,84365,184598,221453],[184598,221453,51542,51542,184598,221453],[184598,52613,51542,51542,184598,52613],[84869,217358,84302,84302,84869,217358]]
def y1127 : Mat := [[84877,119590,119590,121732,84877,222532],[185110,149389,149389,186244,185110,222532],[185614,117070,117070,117637,185614,222469],[52117,51550,51550,184606,52117,221461]]
def y1131 : Mat := [[185110,117078,185110,117637,117078,221957],[84877,84318,84877,184606,84318,221453]]
def y1132 : Mat := [[185110,149334,185110,150405,149334,221957],[84877,83814,84877,184614,83814,221453]]
def y1133 : Mat := [[84877,84877,119590,121732,84877,222532],[185110,185110,149389,186244,185110,222532],[185614,185614,117070,117637,185614,222469],[52117,52117,51550,184606,52117,221461]]
def y1135 : Mat := [[185110,185110,185110,117637,117078,221957],[84877,84877,84877,184606,84318,221453]]
def y1137 : Mat := []
def y1138 : Mat := []
def y1140 : Mat := []
def y1141 : Mat := []
def y1142 : Mat := [[189709,190276,117133,189709,117133,190276],[189205,190276,152350,189205,152350,190276],[185110,186244,149389,185110,149389,186244],[84877,121732,119590,84877,119590,121732],[185614,117637,117070,185614,117070,117637],[52117,184606,51550,52117,51550,184606]]
def y1143 : Mat := [[189709,190276,152862,152862,189709,190276],[189709,190276,149334,149334,189709,190276],[189205,190276,117141,117141,189205,190276],[189205,190276,83814,83814,189205,190276],[185110,117637,117078,117078,185110,117637],[84877,184606,84318,84318,84877,184606]]
def y1145 : Mat := []
def y1146 : Mat := []
def y1147 : Mat := []
def y1148 : Mat := [[181582,182149,221957,221957,181582,182149],[181582,182149,217358,217358,181582,182149],[185110,117637,221957,221957,185110,117637],[84877,184606,221453,221453,84877,184606],[50542,119086,221453,221453,50542,119086],[50542,119086,52613,52613,50542,119086]]
def y1149 : Mat := [[189709,190788,117078,117078,189709,190788],[189205,190788,84318,84318,189205,190788],[185110,186756,149334,149334,185110,186756],[84877,154500,83814,83814,84877,154500],[185110,150405,149334,149334,185110,150405],[84877,184614,83814,83814,84877,184614]]
def y1150 : Mat := []
def y1151 : Mat := []
def y1152 : Mat := []
def y1153 : Mat := [[181582,182661,221957,221957,181582,182661],[181582,182661,217358,217358,181582,182661],[185110,150405,221957,221957,185110,150405],[84877,184614,221453,221453,84877,184614],[50542,151854,221453,221453,50542,151854],[50542,151854,52613,52613,50542,151854]]
def y1154 : Mat := []
def y1155 : Mat := []
def y1171 : Mat := []
def y1172 : Mat := [[117637,221957,152350,221957,152350,117637],[117637,221957,117070,221957,117070,117637],[117637,217358,117070,217358,117070,117637],[184606,221453,117133,221453,117133,184606],[184606,221453,51550,221453,51550,184606],[184606,52613,51550,52613,51550,184606]]
def y1173 : Mat := []
def y1174 : Mat := [[117637,222469,152862,152862,117637,222469],[117637,222469,117078,117078,117637,222469],[184606,221461,117141,117141,184606,221461],[184606,221461,84318,84318,184606,221461],[184606,85381,84318,84318,184606,85381],[117637,217366,117078,117078,117637,217366]]
def y1175 : Mat := [[121732,222532,84877,121732,84877,222532],[186244,222532,185110,186244,185110,222532],[117637,222469,185614,117637,185614,222469],[184606,221461,52117,184606,52117,221461],[119086,85381,82798,119086,82798,85381],[182149,217366,181078,182149,181078,217366]]
def y1176 : Mat := []
def y1185 : Mat := [[185118,186756,117141,117141,185118,186756],[185118,186756,148830,148830,185118,186756],[117645,154500,152862,152862,117645,154500],[117645,154500,116070,116070,117645,154500],[185118,150405,148830,148830,185118,150405],[117645,184614,116070,116070,117645,184614]]
def y1188 : Mat := [[117645,154500,222477,152862,117645,223044],[185118,186756,221973,117141,185118,223044]]
def y1189 : Mat := [[117645,222477,152862,152862,117645,222477],[117645,222477,117078,117078,117645,222477],[185118,221973,117141,117141,185118,221973],[185118,221973,84318,84318,185118,221973],[185118,85389,84318,84318,185118,85389],[117645,217878,117078,117078,117645,217878]]
def y1192 : Mat := []
def y1193 : Mat := [[182102,182669,222477,222477,182102,182669],[182102,182669,217878,217878,182102,182669],[185630,150413,222477,222477,185630,150413],[117653,185126,221973,221973,117653,185126],[83822,152366,221973,221973,83822,152366],[83822,152366,85389,85389,83822,152366]]
def y1194 : Mat := []
def y1195 : Mat := []
def y1196 : Mat := []
def y1197 : Mat := []
def y1198 : Mat := []
def y1199 : Mat := []
def y1201 : Mat := [[186756,117133,222477,117133,222477,186756],[154500,152350,221973,152350,221973,154500],[150405,149326,218382,149326,218382,150405],[184614,51046,52629,51046,52629,184614]]
def y1204 : Mat := [[154500,152862,154500,152862,117645,223044],[186756,117141,186756,117141,185118,223044]]
def y1217 : Mat := [[154500,117645,154500,152862,117645,223044],[186756,185118,186756,117141,185118,223044]]
def y1218 : Mat := [[186756,185118,221973,185118,221973,186756],[154500,117645,222477,117645,222477,154500],[182661,182094,218382,182094,218382,182661],[151854,51054,52629,51054,52629,151854]]
def y1219 : Mat := [[186756,186756,117133,186756,222477,223044],[154500,154500,152350,154500,221973,223044]]
def y1225 : Mat := [[154500,154500,117645,154500,222477,223044],[186756,186756,185118,186756,221973,223044]]
def y1226 : Mat := []
def y1227 : Mat := [[186756,222020,148318,148318,186756,222020],[154500,222020,115558,115558,154500,222020],[150405,221957,149326,149326,150405,221957],[184614,221453,51046,51046,184614,221453],[184614,52613,51046,51046,184614,52613],[150405,217358,149326,149326,150405,217358]]
def y1228 : Mat := []
def y1229 : Mat := [[186756,222532,148830,148830,186756,222532],[154500,222532,116070,116070,154500,222532],[150405,222469,149334,149334,150405,222469],[184614,221461,83814,83814,184614,221461],[184614,85381,83814,83814,184614,85381],[150405,217366,149334,149334,150405,217366]]
def y1230 : Mat := [[154500,222532,84877,154500,84877,222532],[186756,222532,185110,186756,185110,222532],[150405,222469,185614,150405,185614,222469],[184614,221461,52117,184614,52117,221461],[151854,85381,82798,151854,82798,85381],[182661,217366,181078,182661,181078,217366]]
def y1231 : Mat := []
def y1232 : Mat := [[186756,222477,149334,149334,222477,186756],[186756,221973,117141,117141,221973,186756],[154500,222477,152862,152862,222477,154500],[154500,221973,83814,83814,221973,154500],[150405,217878,149334,149334,217878,150405],[184614,85389,83814,83814,85389,184614]]
def y1233 : Mat := [[154500,222477,117645,154500,222477,223044],[186756,221973,185118,186756,221973,223044]]
def y1234 : Mat := [[154500,223044,152350,154500,84877,223044],[154500,223044,51046,154500,52117,223044],[186756,223044,149326,186756,185614,223044],[186756,223044,117133,186756,185110,223044]]
def y1235 : Mat := [[186756,223044,117141,117141,186756,223044],[186756,223044,149334,149334,186756,223044],[154500,223044,152862,152862,154500,223044],[154500,223044,83814,83814,154500,223044],[184614,118149,116070,116070,184614,118149],[150405,217374,148830,148830,150405,217374]]
def y1236 : Mat := [[154500,223044,117645,154500,117645,223044],[186756,223044,185118,186756,185118,223044],[150405,222981,186126,150405,186126,222981],[184614,221469,52125,184614,52125,221469],[151854,118149,115566,151854,115566,118149],[182661,217374,181086,182661,181086,217374]]
def y1237 : Mat := [[154500,223044,154500,152862,117645,223044],[186756,223044,186756,117141,185118,223044]]
def y1238 : Mat := [[186756,221981,84381,84381,221981,186756],[154500,222989,153366,153366,222989,154500],[150405,217886,148830,148830,217886,150405],[184614,118157,116070,116070,118157,184614]]
def y1239 : Mat := [[186756,222989,186134,186134,222989,186756],[154500,221981,84893,84893,221981,154500],[182661,217886,181598,181598,217886,182661],[151854,118157,116078,116078,118157,151854]]
def y1240 : Mat := [[150413,149334,150413,217878,149334,220036],[185126,83814,185126,85389,83814,187780]]
def y1241 : Mat := [[150413,148830,150413,217886,148830,220036],[185126,116070,185126,118157,116070,187780]]
def y1242 : Mat := [[185126,117653,185126,221973,117653,223556],[150413,185630,150413,222477,185630,223556],[182669,182102,182669,217878,182102,219524],[152366,83822,152366,85389,83822,155012]]
def y1243 : Mat := [[185126,185126,84893,221981,84893,223556],[150413,150413,186134,222989,186134,223556],[182669,182669,181598,217886,181598,219524],[152366,152366,116078,118157,116078,155012]]
def y1245 : Mat := [[150413,150413,150413,217886,148830,220036],[185126,185126,185126,118157,116070,187780]]
def y1246 : Mat := [[185126,185126,185126,221981,84893,223556],[150413,150413,150413,222989,186134,223556],[182669,182669,182669,217886,181598,219524],[152366,152366,152366,118157,116078,155012]]
def y1248 : Mat := []
def y1249 : Mat := []
def y1250 : Mat := []
def y1251 : Mat := []
def y1252 : Mat := []
def y1253 : Mat := []
def y1254 : Mat := []
def y1255 : Mat := [[150413,217878,220036,217878,150413,220036],[182606,218382,220036,218382,182606,220036],[185126,85389,187780,85389,185126,187780],[51566,52629,187780,52629,51566,187780],[182606,218382,183685,218382,182606,183685],[51566,52629,217390,52629,51566,217390]]
def y1256 : Mat := []
def y1257 : Mat := []
def y1258 : Mat := []
def y1259 : Mat := [[150413,217886,220036,217886,150413,220036],[182606,218894,220036,218894,182606,220036],[185126,118157,187780,118157,185126,187780],[51566,52637,187780,52637,51566,187780],[182606,218894,183685,218894,182606,183685],[51566,52637,217390,52637,51566,217390]]
def y1260 : Mat := []
def y1261 : Mat := []
def y1263 : Mat := []
def y1264 : Mat := []
def y1265 : Mat := []
def y1266 : Mat := [[182614,218902,220036,182614,218902,220036],[150421,218398,220036,150421,218398,220036],[185638,118165,187780,185638,118165,187780],[84334,85405,187780,84334,85405,187780],[182614,218902,183685,182614,218902,183685],[84334,85405,217390,84334,85405,217390]]
def y1267 : Mat := []
def y1268 : Mat := []
def y1269 : Mat := []
def y1270 : Mat := []
def y1273 : Mat := [[222020,148310,186244,222020,148310,186244],[222020,82790,121732,222020,82790,121732],[221957,152342,117637,221957,152342,117637],[221453,84365,184606,221453,84365,184606]]
def y1274 : Mat := [[222020,153476,222020,115542,153476,222020],[222020,121220,222020,82782,121220,222020],[221957,117125,221957,116046,117125,221957],[221453,151838,221453,50526,151838,221453],[52613,151838,52613,50526,151838,52613],[217358,117125,217358,116046,117125,217358]]
def y1275 : Mat := [[221957,117125,221957,117125,152342,221957],[221957,149381,221957,149381,148814,221957],[221453,151838,221453,151838,84365,221453],[221453,119078,221453,119078,50534,221453],[52613,119078,52613,119078,50534,52613],[217358,149381,217358,149381,148814,217358]]
def y1276 : Mat := [[222020,186756,115542,115542,186756,222020],[222020,186756,82782,82782,186756,222020],[222020,154500,115542,115542,154500,222020],[222020,154500,82782,82782,154500,222020]]
def y1277 : Mat := [[221957,221957,150405,185118,148830,221957],[221453,221453,184614,117645,116070,221453]]
def y1279 : Mat := [[222532,148814,186244,222532,148814,186244],[222532,50534,121732,222532,50534,121732],[222469,152846,117637,222469,152846,117637],[221461,51605,184606,221461,51605,184606]]
def y1281 : Mat := [[222532,149389,186244,222532,149389,186244],[222532,119590,121732,222532,119590,121732],[222469,117070,117637,222469,117070,117637],[221461,51550,184606,221461,51550,184606]]
def y1282 : Mat := [[222532,185118,186756,222532,185118,186756],[222532,117645,154500,222532,117645,154500],[222469,182094,182661,222469,182094,182661],[221461,51054,151854,221461,51054,151854]]
def y1283 : Mat := [[222532,186756,116046,116046,186756,222532],[222532,186756,50526,50526,186756,222532],[222532,154500,116046,116046,154500,222532],[222532,154500,50526,50526,154500,222532]]
def y1284 : Mat := [[222532,186756,117133,117133,186756,222532],[222532,154500,152350,152350,154500,222532],[222469,150405,149326,149326,150405,222469],[221461,184614,51046,51046,184614,221461]]
def y1285 : Mat := [[222477,152862,222477,152862,117645,223044],[221973,117141,221973,117141,185118,223044]]
def y1286 : Mat := [[222477,186244,149389,149389,186244,222477],[221973,121732,119590,119590,121732,221973],[52629,184606,51550,51550,184606,52629],[218382,117637,117070,117070,117637,218382]]
def y1287 : Mat := [[222477,121732,120102,120102,121732,222477],[221973,186244,149397,149397,186244,221973],[85389,184606,84318,84318,184606,85389],[217878,117637,117078,117078,117637,217878]]
def y1288 : Mat := [[222477,117645,222477,152862,117645,223044],[221973,185118,221973,117141,185118,223044]]
def y1289 : Mat := [[222477,185630,186756,185630,222477,186756],[221973,117653,154500,117653,221973,154500],[217878,182102,182661,182102,217878,182661],[85389,83822,151854,83822,85389,151854]]
def y1290 : Mat := [[221973,117653,223556,221973,117653,223556],[222477,185630,223556,222477,185630,223556],[217878,182102,219524,217878,182102,219524],[85389,83822,155012,85389,83822,155012]]
def y1291 : Mat := [[222477,222477,117645,154500,222477,223044],[221973,221973,185118,186756,221973,223044]]
def y1292 : Mat := [[222477,222477,185630,186756,222477,223044],[221973,221973,117653,154500,221973,223044]]
def y1293 : Mat := []
def y1294 : Mat := [[222477,223044,152862,152862,222477,223044],[222477,223044,149334,149334,222477,223044],[221973,223044,117141,117141,221973,223044],[221973,223044,83814,83814,221973,223044],[217878,118149,117078,117078,217878,118149],[85389,217374,84318,84318,85389,217374]]
def y1295 : Mat := [[222477,223044,117645,222477,117645,223044],[221973,223044,185118,221973,185118,223044],[217878,219012,182157,217878,182157,219012],[85389,122244,119598,85389,119598,122244],[218382,118149,117582,218382,117582,118149],[52629,217374,52062,52629,52062,217374]]
def y1296 : Mat := [[222477,223044,182102,222477,182669,223044],[222477,223044,185630,222477,150413,223044],[221973,223044,117653,221973,185126,223044],[221973,223044,83822,221973,152366,223044]]
def y1297 : Mat := [[222477,223044,222477,152862,117645,223044],[221973,223044,221973,117141,185118,223044]]
def y1298 : Mat := [[222477,223556,117078,117078,222477,223556],[221973,223556,84318,84318,221973,223556],[217878,219524,149334,149334,217878,219524],[85389,155012,83814,83814,85389,155012],[217878,150917,149334,149334,217878,150917],[85389,217382,83814,83814,85389,217382]]
def y1299 : Mat := [[222477,223556,150413,222477,150413,223556],[221973,223556,185126,221973,185126,223556],[217878,219524,182669,217878,182669,219524],[85389,155012,152366,85389,152366,155012],[218382,150917,150350,218382,150350,150917],[52629,217382,52070,52629,52070,217382]]
def y1300 : Mat := []
def y1301 : Mat := [[222477,224068,117590,117590,222477,224068],[221973,224068,84830,84830,221973,224068],[217878,220036,182102,182102,217878,220036],[85389,187780,83822,83822,85389,187780],[217878,183685,182102,182102,217878,183685],[85389,217390,83822,83822,85389,217390]]
def y1302 : Mat := []
def y1303 : Mat := [[223044,152862,154500,152862,117645,223044],[223044,117141,186756,117141,185118,223044]]
def y1304 : Mat := [[223044,152862,222477,152862,117645,223044],[223044,117141,221973,117141,185118,223044]]
def y1305 : Mat := [[223044,117645,152862,152862,117645,223044],[223044,185118,117141,117141,185118,223044]]
def y1306 : Mat := [[223044,117645,117645,152862,117645,223044],[223044,185118,185118,117141,185118,223044]]
def y1307 : Mat := [[223044,117645,154500,152862,117645,223044],[223044,185118,186756,117141,185118,223044]]
def y1308 : Mat := [[223044,117645,222477,152862,117645,223044],[223044,185118,221973,117141,185118,223044]]
def y1309 : Mat := [[223044,186756,83790,83790,186756,223044],[223044,186756,51030,51030,186756,223044],[223044,154500,83790,83790,154500,223044],[223044,154500,51030,51030,154500,223044]]
def y1310 : Mat := [[223044,186756,84365,84365,186756,223044],[223044,186756,51605,51605,186756,223044],[223044,154500,152846,152846,154500,223044],[223044,154500,152342,152342,154500,223044]]
def y1311 : Mat := [[223044,154500,84877,154500,84877,223044],[223044,154500,52117,154500,52117,223044],[223044,186756,185614,186756,185614,223044],[223044,186756,185110,186756,185110,223044]]
def y1312 : Mat := [[223044,154500,117645,154500,222477,223044],[223044,186756,185118,186756,221973,223044]]
def y1313 : Mat := [[223044,154500,222477,152862,117645,223044],[223044,186756,221973,117141,185118,223044]]
def y1314 : Mat := [[223044,186756,222477,186756,222477,223044],[223044,154500,222477,154500,222477,223044],[223044,186756,221973,186756,221973,223044],[223044,154500,221973,154500,221973,223044]]
def y1315 : Mat := [[223044,222477,117645,154500,222477,223044],[223044,221973,185118,186756,221973,223044]]
def y1316 : Mat := [[223044,222477,182669,222477,182669,223044],[223044,222477,150413,222477,150413,223044],[223044,221973,185126,221973,185126,223044],[223044,221973,152366,221973,152366,223044]]
def y1317 : Mat := [[223044,222477,185638,185638,222477,223044],[223044,222477,152878,152878,222477,223044],[223044,221973,182677,182677,221973,223044],[223044,221973,150421,150421,221973,223044]]
def y1318 : Mat := [[223044,222477,182118,182118,222477,223044],[223044,222477,149358,149358,222477,223044],[223044,221973,182118,182118,221973,223044],[223044,221973,149358,149358,221973,223044]]
def y1319 : Mat := [[223044,223044,152350,154500,84877,223044],[223044,223044,51046,154500,52117,223044],[223044,223044,149326,186756,185614,223044],[223044,223044,117133,186756,185110,223044]]
def y1321 : Mat := [[223044,223044,149334,186756,222477,223044],[223044,223044,152862,154500,222477,223044],[223044,223044,117141,186756,221973,223044],[223044,223044,83814,154500,221973,223044]]
def y1322 : Mat := [[223044,223044,117645,154500,222477,223044],[223044,223044,185118,186756,221973,223044]]
def y1323 : Mat := [[223044,223044,182102,222477,182669,223044],[223044,223044,185630,222477,150413,223044],[223044,223044,117653,221973,185126,223044],[223044,223044,83822,221973,152366,223044]]
def y1324 : Mat := [[223044,223044,154500,152862,117645,223044],[223044,223044,186756,117141,185118,223044]]
def y1325 : Mat := [[223044,223044,222477,152862,117645,223044],[223044,223044,221973,117141,185118,223044]]
def y1327 : Mat := [[223052,185630,186764,223052,185630,186764],[223052,117653,154508,223052,117653,154508],[217886,181598,182669,217886,181598,182669],[222989,186134,150413,222989,186134,150413],[221981,84893,185126,221981,84893,185126],[118157,116078,152366,118157,116078,152366]]
def y1328 : Mat := [[223052,186764,117141,223052,117141,186764],[223052,186764,149334,223052,149334,186764],[223052,154508,152862,223052,152862,154508],[223052,154508,83814,223052,83814,154508],[217886,150413,148830,217886,148830,150413],[118157,185126,116070,118157,116070,185126]]
def y1329 : Mat := []
def y1330 : Mat := [[217886,219524,117141,117141,217886,219524],[217886,219524,148830,148830,217886,219524],[118157,155012,152862,152862,118157,155012],[118157,155012,116070,116070,118157,155012],[217886,150917,148830,148830,217886,150917],[118157,217382,116070,116070,118157,217382]]
def y1331 : Mat := [[222989,223556,150413,222989,150413,223556],[221981,223556,185126,221981,185126,223556],[217886,219524,182669,217886,182669,219524],[118157,155012,152366,118157,152366,155012],[218894,150917,150350,218894,150350,150917],[52637,217382,52070,52637,52070,217382]]
def y1332 : Mat := []
def y1333 : Mat := [[217886,220036,117653,117653,217886,220036],[217886,220036,181598,181598,217886,220036],[118157,187780,185630,185630,118157,187780],[118157,187780,116078,116078,118157,187780],[217886,183685,181598,181598,217886,183685],[118157,217390,116078,116078,118157,217390]]
def y1334 : Mat := [[222989,224068,150358,150358,222989,224068],[221981,224068,84838,84838,221981,224068],[217886,220036,150421,150421,217886,220036],[118157,187780,185638,185638,118157,187780]]
def y1335 : Mat := []
def y1336 : Mat := []
def y1337 : Mat := []
def y1338 : Mat := []
def y1339 : Mat := []
def y1340 : Mat := [[222997,223556,150421,222997,150421,223556],[222493,223556,185638,222493,185638,223556],[218398,219524,182677,218398,182677,219524],[118165,155012,152878,118165,152878,155012],[218902,150917,150358,218902,150358,150917],[85405,217382,84838,85405,84838,217382]]
def y1341 : Mat := [[222997,223564,150421,150421,222997,223564],[222493,223564,185638,185638,222493,223564],[218398,219532,182677,182677,218398,219532],[118165,155020,152878,152878,118165,155020],[218902,150925,150358,150358,218902,150925],[85405,217894,84838,84838,85405,217894]]
def y1342 : Mat := [[222997,223564,186150,186150,222997,223564],[222997,223564,182622,182622,222997,223564],[222493,223564,150429,150429,222493,223564],[222493,223564,117102,117102,222493,223564],[218398,150925,150366,150366,218398,150925],[118165,217894,117606,117606,118165,217894]]
def y1343 : Mat := []
def y1344 : Mat := [[222997,224068,150366,150366,222997,224068],[222493,224068,117606,117606,222493,224068],[218398,220036,182622,182622,218398,220036],[118165,187780,117102,117102,118165,187780],[218398,183685,182622,182622,218398,183685],[118165,217390,117102,117102,118165,217390]]
def y1345 : Mat := [[222997,224076,150366,150366,222997,224076],[222493,224076,117606,117606,222493,224076],[218398,220044,182622,182622,218398,220044],[118165,187788,117102,117102,118165,187788],[218398,183693,182622,182622,218398,183693],[118165,217902,117102,117102,118165,217902]]
def y1346 : Mat := [[223556,117645,222477,223556,117645,222477],[223556,185118,221973,223556,185118,221973],[155012,51054,52629,155012,51054,52629],[219524,182094,218382,219524,182094,218382]]
def y1349 : Mat := [[223556,182614,222989,182614,222989,223556],[223556,84334,221981,84334,221981,223556],[219524,182677,217886,182677,217886,219524],[155012,152878,118157,152878,118157,155012]]
def y1350 : Mat := [[223556,222477,182622,182622,222477,223556],[223556,222477,117102,117102,222477,223556],[223556,221973,182622,182622,221973,223556],[223556,221973,117102,117102,221973,223556]]
def y1351 : Mat := [[223556,221981,84893,221981,84893,223556],[223556,222989,186134,222989,186134,223556],[219524,217886,181598,217886,181598,219524],[155012,118157,116078,118157,116078,155012]]
def y1352 : Mat := []
def y1353 : Mat := []
def y1354 : Mat := []
def y1355 : Mat := [[217894,217894,220036,150421,217894,220036],[217894,217894,220036,181606,217894,220036],[150925,150925,187780,185638,150925,187780],[150925,150925,187780,148846,150925,187780],[217894,217894,183685,181606,217894,183685],[150925,150925,217390,148846,150925,217390]]
def y1356 : Mat := []
def y1357 : Mat := [[217894,220036,150421,150421,217894,220036],[217894,220036,181606,181606,217894,220036],[150925,187780,185638,185638,150925,187780],[150925,187780,148846,148846,150925,187780],[217894,183685,181606,181606,217894,183685],[150925,217390,148846,148846,150925,217390]]
def y1358 : Mat := [[217894,220036,150429,150429,217894,220036],[217894,220036,182118,182118,217894,220036],[150925,187780,186150,186150,150925,187780],[150925,187780,149358,149358,150925,187780],[217894,183685,182118,182118,217894,183685],[150925,217390,149358,149358,150925,217390]]
def y1359 : Mat := [[218406,220044,150429,150429,218406,220044],[218406,220044,182118,182118,218406,220044],[150933,187788,186150,186150,150933,187788],[150933,187788,149358,149358,150933,187788],[218406,183693,182118,182118,218406,183693],[150933,217902,149358,149358,150933,217902]]
def y1360 : Mat := [[224068,222477,150366,150366,222477,224068],[224068,222477,117606,117606,222477,224068],[224068,221973,150366,150366,221973,224068],[224068,221973,117606,117606,221973,224068]]
def y1361 : Mat := [[220036,218902,220036,182614,218902,220036],[220036,218398,220036,150421,218398,220036],[187780,118165,187780,185638,118165,187780],[187780,85405,187780,84334,85405,187780],[183685,218902,183685,182614,218902,183685],[217390,85405,217390,84334,85405,217390]]
def y1362 : Mat := [[224068,222997,224068,150366,222997,224068],[224068,222493,224068,117606,222493,224068],[220036,218398,220036,182622,218398,220036],[187780,118165,187780,117102,118165,187780],[183685,218398,183685,182622,218398,183685],[217390,118165,217390,117102,118165,217390]]
def y1363 : Mat := [[220036,220036,217878,117645,117078,220036],[187780,187780,85389,185118,84318,187780]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s0 : (((((evolve x328 ybase=y11 ∧ evolve x336 ybase=y13) ∧ (evolve x344 ybase=y15 ∧ evolve x352 ybase=y16)) ∧ ((evolve x353 ybase=y17 ∧ evolve x392 ybase=y19) ∧ (evolve x400 ybase=y20 ∧ evolve x401 ybase=y21))) ∧ (((evolve x408 ybase=y22 ∧ evolve x416 ybase=y23) ∧ (evolve x417 ybase=y24 ∧ evolve x424 ybase=y25)) ∧ ((evolve x425 ybase=y26 ∧ evolve x272 y11=y35) ∧ (evolve x273 y13=y40 ∧ evolve x273 y15=y41)))) ∧ ((((evolve x273 y19=y42 ∧ evolve x273 y20=y43) ∧ (evolve x280 y11=y47 ∧ evolve x280 y13=y49)) ∧ ((evolve x280 y19=y50 ∧ evolve x281 y15=y53) ∧ (evolve x282 y17=y55 ∧ evolve x282 y19=y56))) ∧ (((evolve x282 y25=y58 ∧ evolve x336 y19=y65) ∧ (evolve x337 y15=y70 ∧ evolve x337 y16=y71)) ∧ ((evolve x337 y19=y72 ∧ evolve x337 y20=y73) ∧ (evolve x337 y22=y74 ∧ evolve x344 y20=y77))))) := by
  have h : ((((((evolve x328 ybase==y11 && evolve x336 ybase==y13) && (evolve x344 ybase==y15 && evolve x352 ybase==y16)) && ((evolve x353 ybase==y17 && evolve x392 ybase==y19) && (evolve x400 ybase==y20 && evolve x401 ybase==y21))) && (((evolve x408 ybase==y22 && evolve x416 ybase==y23) && (evolve x417 ybase==y24 && evolve x424 ybase==y25)) && ((evolve x425 ybase==y26 && evolve x272 y11==y35) && (evolve x273 y13==y40 && evolve x273 y15==y41)))) && ((((evolve x273 y19==y42 && evolve x273 y20==y43) && (evolve x280 y11==y47 && evolve x280 y13==y49)) && ((evolve x280 y19==y50 && evolve x281 y15==y53) && (evolve x282 y17==y55 && evolve x282 y19==y56))) && (((evolve x282 y25==y58 && evolve x336 y19==y65) && (evolve x337 y15==y70 && evolve x337 y16==y71)) && ((evolve x337 y19==y72 && evolve x337 y20==y73) && (evolve x337 y22==y74 && evolve x344 y20==y77)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s1 : (((((evolve x344 y21=y78 ∧ evolve x345 y16=y82) ∧ (evolve x345 y21=y83 ∧ evolve x345 y22=y84)) ∧ ((evolve x346 y17=y85 ∧ evolve x346 y23=y86) ∧ (evolve x352 y19=y89 ∧ evolve x352 y20=y90))) ∧ (((evolve x352 y22=y91 ∧ evolve x353 y22=y94) ∧ (evolve x353 y23=y95 ∧ evolve x353 y25=y96)) ∧ ((evolve x354 y23=y97 ∧ evolve x401 y16=y99) ∧ (evolve x401 y22=y100 ∧ evolve x401 y23=y101)))) ∧ ((((evolve x401 y25=y102 ∧ evolve x409 y16=y103) ∧ (evolve x409 y23=y104 ∧ evolve x409 y25=y105)) ∧ ((evolve x410 y24=y106 ∧ evolve x410 y25=y107) ∧ (evolve x410 y26=y108 ∧ evolve x417 y25=y109))) ∧ (((evolve x418 y26=y110 ∧ evolve x209 y35=y119) ∧ (evolve x209 y47=y122 ∧ evolve x209 y49=y124)) ∧ ((evolve x209 y50=y125 ∧ evolve x209 y65=y128) ∧ (evolve x209 y89=y129 ∧ evolve x209 y90=y130))))) := by
  have h : ((((((evolve x344 y21==y78 && evolve x345 y16==y82) && (evolve x345 y21==y83 && evolve x345 y22==y84)) && ((evolve x346 y17==y85 && evolve x346 y23==y86) && (evolve x352 y19==y89 && evolve x352 y20==y90))) && (((evolve x352 y22==y91 && evolve x353 y22==y94) && (evolve x353 y23==y95 && evolve x353 y25==y96)) && ((evolve x354 y23==y97 && evolve x401 y16==y99) && (evolve x401 y22==y100 && evolve x401 y23==y101)))) && ((((evolve x401 y25==y102 && evolve x409 y16==y103) && (evolve x409 y23==y104 && evolve x409 y25==y105)) && ((evolve x410 y24==y106 && evolve x410 y25==y107) && (evolve x410 y26==y108 && evolve x417 y25==y109))) && (((evolve x418 y26==y110 && evolve x209 y35==y119) && (evolve x209 y47==y122 && evolve x209 y49==y124)) && ((evolve x209 y50==y125 && evolve x209 y65==y128) && (evolve x209 y89==y129 && evolve x209 y90==y130)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s2 : (((((evolve x209 y91=y131 ∧ evolve x273 y65=y143) ∧ (evolve x273 y91=y146 ∧ evolve x280 y40=y151)) ∧ ((evolve x280 y42=y152 ∧ evolve x280 y43=y153) ∧ (evolve x280 y65=y154 ∧ evolve x281 y71=y162))) ∧ (((evolve x281 y72=y163 ∧ evolve x281 y78=y164) ∧ (evolve x281 y89=y166 ∧ evolve x281 y90=y167)) ∧ ((evolve x281 y99=y168 ∧ evolve x282 y70=y172) ∧ (evolve x282 y71=y173 ∧ evolve x282 y73=y174)))) ∧ ((((evolve x282 y77=y175 ∧ evolve x282 y78=y176) ∧ (evolve x282 y82=y180 ∧ evolve x282 y83=y181)) ∧ ((evolve x282 y84=y182 ∧ evolve x282 y90=y184) ∧ (evolve x282 y91=y185 ∧ evolve x282 y95=y186))) ∧ (((evolve x282 y99=y187 ∧ evolve x282 y100=y188) ∧ (evolve x282 y101=y189 ∧ evolve x282 y103=y190)) ∧ ((evolve x282 y104=y191 ∧ evolve x337 y53=y218) ∧ (evolve x344 y56=y226 ∧ evolve x344 y73=y229))))) := by
  have h : ((((((evolve x209 y91==y131 && evolve x273 y65==y143) && (evolve x273 y91==y146 && evolve x280 y40==y151)) && ((evolve x280 y42==y152 && evolve x280 y43==y153) && (evolve x280 y65==y154 && evolve x281 y71==y162))) && (((evolve x281 y72==y163 && evolve x281 y78==y164) && (evolve x281 y89==y166 && evolve x281 y90==y167)) && ((evolve x281 y99==y168 && evolve x282 y70==y172) && (evolve x282 y71==y173 && evolve x282 y73==y174)))) && ((((evolve x282 y77==y175 && evolve x282 y78==y176) && (evolve x282 y82==y180 && evolve x282 y83==y181)) && ((evolve x282 y84==y182 && evolve x282 y90==y184) && (evolve x282 y91==y185 && evolve x282 y95==y186))) && (((evolve x282 y99==y187 && evolve x282 y100==y188) && (evolve x282 y101==y189 && evolve x282 y103==y190)) && ((evolve x282 y104==y191 && evolve x337 y53==y218) && (evolve x344 y56==y226 && evolve x344 y73==y229)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s3 : (((((evolve x345 y56=y230 ∧ evolve x345 y58=y231) ∧ (evolve x345 y99=y232 ∧ evolve x346 y96=y235)) ∧ ((evolve x346 y99=y236 ∧ evolve x346 y102=y237) ∧ (evolve x346 y103=y238 ∧ evolve x346 y105=y239))) ∧ (((evolve x352 y56=y241 ∧ evolve x352 y73=y243) ∧ (evolve x352 y74=y244 ∧ evolve x352 y84=y246)) ∧ ((evolve x352 y100=y247 ∧ evolve x354 y100=y248) ∧ (evolve x354 y104=y249 ∧ evolve x354 y105=y250)))) ∧ ((((evolve x354 y106=y251 ∧ evolve x354 y107=y252) ∧ (evolve x354 y109=y253 ∧ evolve x355 y100=y254)) ∧ ((evolve x355 y101=y255 ∧ evolve x355 y102=y256) ∧ (evolve x355 y106=y257 ∧ evolve x355 y107=y258))) ∧ (((evolve x355 y108=y259 ∧ evolve x355 y109=y260) ∧ (evolve x355 y110=y261 ∧ evolve x392 y41=y264)) ∧ ((evolve x392 y53=y265 ∧ evolve x392 y70=y266) ∧ (evolve x392 y71=y267 ∧ evolve x400 y41=y268))))) := by
  have h : ((((((evolve x345 y56==y230 && evolve x345 y58==y231) && (evolve x345 y99==y232 && evolve x346 y96==y235)) && ((evolve x346 y99==y236 && evolve x346 y102==y237) && (evolve x346 y103==y238 && evolve x346 y105==y239))) && (((evolve x352 y56==y241 && evolve x352 y73==y243) && (evolve x352 y74==y244 && evolve x352 y84==y246)) && ((evolve x352 y100==y247 && evolve x354 y100==y248) && (evolve x354 y104==y249 && evolve x354 y105==y250)))) && ((((evolve x354 y106==y251 && evolve x354 y107==y252) && (evolve x354 y109==y253 && evolve x355 y100==y254)) && ((evolve x355 y101==y255 && evolve x355 y102==y256) && (evolve x355 y106==y257 && evolve x355 y107==y258))) && (((evolve x355 y108==y259 && evolve x355 y109==y260) && (evolve x355 y110==y261 && evolve x392 y41==y264)) && ((evolve x392 y53==y265 && evolve x392 y70==y266) && (evolve x392 y71==y267 && evolve x400 y41==y268)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s4 : (((((evolve x400 y53=y269 ∧ evolve x400 y82=y271) ∧ (evolve x401 y55=y272 ∧ evolve x401 y58=y273)) ∧ ((evolve x401 y84=y274 ∧ evolve x401 y85=y275) ∧ (evolve x401 y86=y276 ∧ evolve x401 y94=y277))) ∧ (((evolve x401 y95=y278 ∧ evolve x401 y96=y279) ∧ (evolve x409 y55=y282 ∧ evolve x409 y58=y283)) ∧ ((evolve x409 y85=y284 ∧ evolve x409 y86=y285) ∧ (evolve x409 y95=y286 ∧ evolve x409 y96=y287)))) ∧ ((((evolve x410 y97=y288 ∧ evolve x410 y109=y289) ∧ (evolve x416 y83=y290 ∧ evolve x209 y119=y296)) ∧ ((evolve x209 y122=y298 ∧ evolve x209 y124=y300) ∧ (evolve x209 y125=y301 ∧ evolve x209 y128=y303))) ∧ (((evolve x209 y129=y304 ∧ evolve x209 y130=y305) ∧ (evolve x209 y131=y306 ∧ evolve x273 y143=y326)) ∧ ((evolve x273 y146=y327 ∧ evolve x273 y151=y330) ∧ (evolve x273 y153=y331 ∧ evolve x280 y154=y341))))) := by
  have h : ((((((evolve x400 y53==y269 && evolve x400 y82==y271) && (evolve x401 y55==y272 && evolve x401 y58==y273)) && ((evolve x401 y84==y274 && evolve x401 y85==y275) && (evolve x401 y86==y276 && evolve x401 y94==y277))) && (((evolve x401 y95==y278 && evolve x401 y96==y279) && (evolve x409 y55==y282 && evolve x409 y58==y283)) && ((evolve x409 y85==y284 && evolve x409 y86==y285) && (evolve x409 y95==y286 && evolve x409 y96==y287)))) && ((((evolve x410 y97==y288 && evolve x410 y109==y289) && (evolve x416 y83==y290 && evolve x209 y119==y296)) && ((evolve x209 y122==y298 && evolve x209 y124==y300) && (evolve x209 y125==y301 && evolve x209 y128==y303))) && (((evolve x209 y129==y304 && evolve x209 y130==y305) && (evolve x209 y131==y306 && evolve x273 y143==y326)) && ((evolve x273 y146==y327 && evolve x273 y151==y330) && (evolve x273 y153==y331 && evolve x280 y154==y341)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s5 : (((((evolve x281 y164=y350 ∧ evolve x281 y166=y351) ∧ (evolve x281 y167=y352 ∧ evolve x281 y218=y355)) ∧ ((evolve x281 y229=y359 ∧ evolve x281 y243=y360) ∧ (evolve x281 y244=y361 ∧ evolve x281 y247=y362))) ∧ (((evolve x281 y265=y363 ∧ evolve x282 y172=y367) ∧ (evolve x282 y173=y368 ∧ evolve x282 y175=y369)) ∧ ((evolve x282 y176=y370 ∧ evolve x282 y180=y373) ∧ (evolve x282 y181=y374 ∧ evolve x282 y182=y375)))) ∧ ((((evolve x282 y184=y376 ∧ evolve x282 y185=y377) ∧ (evolve x282 y187=y378 ∧ evolve x282 y188=y379)) ∧ ((evolve x282 y189=y380 ∧ evolve x282 y190=y381) ∧ (evolve x282 y191=y382 ∧ evolve x282 y247=y384))) ∧ (((evolve x282 y282=y385 ∧ evolve x336 y154=y405) ∧ (evolve x337 y162=y417 ∧ evolve x337 y226=y423)) ∧ ((evolve x337 y229=y425 ∧ evolve x337 y241=y427) ∧ (evolve x337 y243=y429 ∧ evolve x337 y244=y430))))) := by
  have h : ((((((evolve x281 y164==y350 && evolve x281 y166==y351) && (evolve x281 y167==y352 && evolve x281 y218==y355)) && ((evolve x281 y229==y359 && evolve x281 y243==y360) && (evolve x281 y244==y361 && evolve x281 y247==y362))) && (((evolve x281 y265==y363 && evolve x282 y172==y367) && (evolve x282 y173==y368 && evolve x282 y175==y369)) && ((evolve x282 y176==y370 && evolve x282 y180==y373) && (evolve x282 y181==y374 && evolve x282 y182==y375)))) && ((((evolve x282 y184==y376 && evolve x282 y185==y377) && (evolve x282 y187==y378 && evolve x282 y188==y379)) && ((evolve x282 y189==y380 && evolve x282 y190==y381) && (evolve x282 y191==y382 && evolve x282 y247==y384))) && (((evolve x282 y282==y385 && evolve x336 y154==y405) && (evolve x337 y162==y417 && evolve x337 y226==y423)) && ((evolve x337 y229==y425 && evolve x337 y241==y427) && (evolve x337 y243==y429 && evolve x337 y244==y430)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s6 : (((((evolve x344 y163=y437 ∧ evolve x344 y174=y438) ∧ (evolve x344 y264=y444 ∧ evolve x344 y268=y445)) ∧ ((evolve x344 y269=y446 ∧ evolve x345 y182=y450) ∧ (evolve x345 y246=y453 ∧ evolve x345 y247=y454))) ∧ (((evolve x345 y274=y455 ∧ evolve x346 y237=y457) ∧ (evolve x346 y238=y458 ∧ evolve x346 y239=y459)) ∧ ((evolve x346 y247=y460 ∧ evolve x346 y277=y462) ∧ (evolve x346 y285=y463 ∧ evolve x352 y163=y465)))) ∧ ((((evolve x352 y174=y466 ∧ evolve x352 y182=y468) ∧ (evolve x352 y230=y472 ∧ evolve x352 y236=y473)) ∧ ((evolve x352 y271=y476 ∧ evolve x353 y272=y480) ∧ (evolve x353 y273=y481 ∧ evolve x353 y276=y482))) ∧ (((evolve x353 y277=y483 ∧ evolve x353 y278=y484) ∧ (evolve x353 y283=y485 ∧ evolve x353 y284=y486)) ∧ ((evolve x353 y285=y487 ∧ evolve x353 y286=y488) ∧ (evolve x354 y248=y490 ∧ evolve x354 y250=y492))))) := by
  have h : ((((((evolve x344 y163==y437 && evolve x344 y174==y438) && (evolve x344 y264==y444 && evolve x344 y268==y445)) && ((evolve x344 y269==y446 && evolve x345 y182==y450) && (evolve x345 y246==y453 && evolve x345 y247==y454))) && (((evolve x345 y274==y455 && evolve x346 y237==y457) && (evolve x346 y238==y458 && evolve x346 y239==y459)) && ((evolve x346 y247==y460 && evolve x346 y277==y462) && (evolve x346 y285==y463 && evolve x352 y163==y465)))) && ((((evolve x352 y174==y466 && evolve x352 y182==y468) && (evolve x352 y230==y472 && evolve x352 y236==y473)) && ((evolve x352 y271==y476 && evolve x353 y272==y480) && (evolve x353 y273==y481 && evolve x353 y276==y482))) && (((evolve x353 y277==y483 && evolve x353 y278==y484) && (evolve x353 y283==y485 && evolve x353 y284==y486)) && ((evolve x353 y285==y487 && evolve x353 y286==y488) && (evolve x354 y248==y490 && evolve x354 y250==y492)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s7 : (((((evolve x354 y251=y493 ∧ evolve x354 y253=y494) ∧ (evolve x354 y288=y495 ∧ evolve x355 y254=y496)) ∧ ((evolve x355 y255=y497 ∧ evolve x355 y256=y498) ∧ (evolve x355 y257=y499 ∧ evolve x355 y258=y500))) ∧ (((evolve x355 y259=y501 ∧ evolve x355 y260=y502) ∧ (evolve x355 y261=y503 ∧ evolve x392 y125=y504)) ∧ ((evolve x392 y143=y505 ∧ evolve x392 y152=y506) ∧ (evolve x392 y154=y507 ∧ evolve x392 y163=y508)))) ∧ ((((evolve x392 y266=y509 ∧ evolve x392 y267=y510) ∧ (evolve x400 y174=y511 ∧ evolve x401 y168=y512)) ∧ ((evolve x401 y182=y513 ∧ evolve x401 y186=y514) ∧ (evolve x401 y231=y515 ∧ evolve x401 y232=y516))) ∧ (((evolve x401 y235=y517 ∧ evolve x401 y247=y518) ∧ (evolve x401 y275=y519 ∧ evolve x401 y290=y520)) ∧ ((evolve x409 y186=y522 ∧ evolve x409 y235=y523) ∧ (evolve x409 y249=y524 ∧ evolve x410 y289=y525))))) := by
  have h : ((((((evolve x354 y251==y493 && evolve x354 y253==y494) && (evolve x354 y288==y495 && evolve x355 y254==y496)) && ((evolve x355 y255==y497 && evolve x355 y256==y498) && (evolve x355 y257==y499 && evolve x355 y258==y500))) && (((evolve x355 y259==y501 && evolve x355 y260==y502) && (evolve x355 y261==y503 && evolve x392 y125==y504)) && ((evolve x392 y143==y505 && evolve x392 y152==y506) && (evolve x392 y154==y507 && evolve x392 y163==y508)))) && ((((evolve x392 y266==y509 && evolve x392 y267==y510) && (evolve x400 y174==y511 && evolve x401 y168==y512)) && ((evolve x401 y182==y513 && evolve x401 y186==y514) && (evolve x401 y231==y515 && evolve x401 y232==y516))) && (((evolve x401 y235==y517 && evolve x401 y247==y518) && (evolve x401 y275==y519 && evolve x401 y290==y520)) && ((evolve x409 y186==y522 && evolve x409 y235==y523) && (evolve x409 y249==y524 && evolve x410 y289==y525)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s8 : (((((evolve x416 y186=y526 ∧ evolve x416 y276=y527) ∧ (evolve x417 y289=y528 ∧ evolve x424 y235=y529)) ∧ ((evolve x424 y252=y530 ∧ evolve x424 y253=y531) ∧ (evolve x424 y258=y532 ∧ evolve x424 y279=y533))) ∧ (((evolve x424 y287=y534 ∧ evolve x424 y289=y535) ∧ (evolve x209 y341=y550 ∧ evolve x209 y405=y554)) ∧ ((evolve x209 y507=y556 ∧ evolve x273 y341=y587) ∧ (evolve x273 y405=y595 ∧ evolve x273 y444=y600)))) ∧ ((((evolve x273 y445=y601 ∧ evolve x273 y507=y602) ∧ (evolve x280 y504=y615 ∧ evolve x280 y506=y616)) ∧ ((evolve x281 y359=y621 ∧ evolve x281 y446=y635) ∧ (evolve x281 y512=y637 ∧ evolve x282 y423=y642))) ∧ (((evolve x282 y427=y643 ∧ evolve x282 y468=y651) ∧ (evolve x282 y481=y654 ∧ evolve x282 y485=y655)) ∧ ((evolve x282 y513=y656 ∧ evolve x328 y296=y670) ∧ (evolve x328 y298=y671 ∧ evolve x336 y300=y684))))) := by
  have h : ((((((evolve x416 y186==y526 && evolve x416 y276==y527) && (evolve x417 y289==y528 && evolve x424 y235==y529)) && ((evolve x424 y252==y530 && evolve x424 y253==y531) && (evolve x424 y258==y532 && evolve x424 y279==y533))) && (((evolve x424 y287==y534 && evolve x424 y289==y535) && (evolve x209 y341==y550 && evolve x209 y405==y554)) && ((evolve x209 y507==y556 && evolve x273 y341==y587) && (evolve x273 y405==y595 && evolve x273 y444==y600)))) && ((((evolve x273 y445==y601 && evolve x273 y507==y602) && (evolve x280 y504==y615 && evolve x280 y506==y616)) && ((evolve x281 y359==y621 && evolve x281 y446==y635) && (evolve x281 y512==y637 && evolve x282 y423==y642))) && (((evolve x282 y427==y643 && evolve x282 y468==y651) && (evolve x282 y481==y654 && evolve x282 y485==y655)) && ((evolve x282 y513==y656 && evolve x328 y296==y670) && (evolve x328 y298==y671 && evolve x336 y300==y684)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s9 : (((((evolve x336 y330=y686 ∧ evolve x336 y505=y694) ∧ (evolve x336 y507=y695 ∧ evolve x337 y359=y698)) ∧ ((evolve x337 y360=y699 ∧ evolve x337 y423=y706) ∧ (evolve x337 y437=y709 ∧ evolve x337 y438=y710))) ∧ (((evolve x337 y465=y712 ∧ evolve x337 y466=y713) ∧ (evolve x337 y508=y715 ∧ evolve x337 y511=y716)) ∧ ((evolve x344 y350=y720 ∧ evolve x344 y355=y721) ∧ (evolve x344 y367=y722 ∧ evolve x344 y370=y723)))) ∧ ((((evolve x344 y437=y728 ∧ evolve x344 y438=y729) ∧ (evolve x344 y508=y732 ∧ evolve x344 y509=y733)) ∧ ((evolve x345 y375=y735 ∧ evolve x345 y450=y736) ∧ (evolve x345 y468=y738 ∧ evolve x345 y476=y740))) ∧ (((evolve x345 y513=y741 ∧ evolve x345 y516=y742) ∧ (evolve x345 y520=y743 ∧ evolve x346 y473=y746)) ∧ ((evolve x346 y482=y748 ∧ evolve x346 y486=y749) ∧ (evolve x346 y527=y750 ∧ evolve x352 y304=y751))))) := by
  have h : ((((((evolve x336 y330==y686 && evolve x336 y505==y694) && (evolve x336 y507==y695 && evolve x337 y359==y698)) && ((evolve x337 y360==y699 && evolve x337 y423==y706) && (evolve x337 y437==y709 && evolve x337 y438==y710))) && (((evolve x337 y465==y712 && evolve x337 y466==y713) && (evolve x337 y508==y715 && evolve x337 y511==y716)) && ((evolve x344 y350==y720 && evolve x344 y355==y721) && (evolve x344 y367==y722 && evolve x344 y370==y723)))) && ((((evolve x344 y437==y728 && evolve x344 y438==y729) && (evolve x344 y508==y732 && evolve x344 y509==y733)) && ((evolve x345 y375==y735 && evolve x345 y450==y736) && (evolve x345 y468==y738 && evolve x345 y476==y740))) && (((evolve x345 y513==y741 && evolve x345 y516==y742) && (evolve x345 y520==y743 && evolve x346 y473==y746)) && ((evolve x346 y482==y748 && evolve x346 y486==y749) && (evolve x346 y527==y750 && evolve x352 y304==y751)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s10 : (((((evolve x352 y305=y752 ∧ evolve x352 y306=y753) ∧ (evolve x352 y327=y754 ∧ evolve x352 y352=y755)) ∧ ((evolve x352 y362=y756 ∧ evolve x352 y368=y757) ∧ (evolve x352 y373=y758 ∧ evolve x352 y417=y761))) ∧ (((evolve x352 y430=y762 ∧ evolve x352 y454=y764) ∧ (evolve x352 y465=y765 ∧ evolve x352 y466=y766)) ∧ ((evolve x352 y508=y770 ∧ evolve x352 y510=y771) ∧ (evolve x352 y513=y772 ∧ evolve x352 y518=y773)))) ∧ ((((evolve x353 y385=y774 ∧ evolve x353 y463=y775) ∧ (evolve x353 y485=y778 ∧ evolve x353 y487=y779)) ∧ ((evolve x353 y514=y781 ∧ evolve x353 y517=y782) ∧ (evolve x353 y519=y783 ∧ evolve x353 y522=y784))) ∧ (((evolve x353 y523=y785 ∧ evolve x353 y526=y786) ∧ (evolve x353 y529=y787 ∧ evolve x354 y524=y789)) ∧ ((evolve x354 y525=y790 ∧ evolve x354 y528=y791) ∧ (evolve x354 y535=y792 ∧ evolve x355 y525=y793))))) := by
  have h : ((((((evolve x352 y305==y752 && evolve x352 y306==y753) && (evolve x352 y327==y754 && evolve x352 y352==y755)) && ((evolve x352 y362==y756 && evolve x352 y368==y757) && (evolve x352 y373==y758 && evolve x352 y417==y761))) && (((evolve x352 y430==y762 && evolve x352 y454==y764) && (evolve x352 y465==y765 && evolve x352 y466==y766)) && ((evolve x352 y508==y770 && evolve x352 y510==y771) && (evolve x352 y513==y772 && evolve x352 y518==y773)))) && ((((evolve x353 y385==y774 && evolve x353 y463==y775) && (evolve x353 y485==y778 && evolve x353 y487==y779)) && ((evolve x353 y514==y781 && evolve x353 y517==y782) && (evolve x353 y519==y783 && evolve x353 y522==y784))) && (((evolve x353 y523==y785 && evolve x353 y526==y786) && (evolve x353 y529==y787 && evolve x354 y524==y789)) && ((evolve x354 y525==y790 && evolve x354 y528==y791) && (evolve x354 y535==y792 && evolve x355 y525==y793)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s11 : (((((evolve x355 y528=y794 ∧ evolve x355 y535=y795) ∧ (evolve x392 y301=y796 ∧ evolve x392 y303=y797)) ∧ ((evolve x392 y326=y798 ∧ evolve x392 y351=y799) ∧ (evolve x392 y363=y800 ∧ evolve x392 y472=y801))) ∧ (((evolve x392 y507=y802 ∧ evolve x392 y508=y803) ∧ (evolve x400 y331=y804 ∧ evolve x400 y369=y805)) ∧ ((evolve x400 y376=y806 ∧ evolve x400 y425=y807) ∧ (evolve x400 y429=y808 ∧ evolve x400 y438=y809)))) ∧ ((((evolve x400 y466=y810 ∧ evolve x401 y374=y811) ∧ (evolve x401 y378=y812 ∧ evolve x401 y454=y813)) ∧ ((evolve x401 y460=y814 ∧ evolve x401 y480=y815) ∧ (evolve x401 y483=y816 ∧ evolve x401 y490=y817))) ∧ (((evolve x401 y496=y818 ∧ evolve x401 y497=y819) ∧ (evolve x401 y498=y820 ∧ evolve x401 y514=y821)) ∧ ((evolve x401 y517=y822 ∧ evolve x401 y529=y823) ∧ (evolve x401 y533=y824 ∧ evolve x408 y361=y825))))) := by
  have h : ((((((evolve x355 y528==y794 && evolve x355 y535==y795) && (evolve x392 y301==y796 && evolve x392 y303==y797)) && ((evolve x392 y326==y798 && evolve x392 y351==y799) && (evolve x392 y363==y800 && evolve x392 y472==y801))) && (((evolve x392 y507==y802 && evolve x392 y508==y803) && (evolve x400 y331==y804 && evolve x400 y369==y805)) && ((evolve x400 y376==y806 && evolve x400 y425==y807) && (evolve x400 y429==y808 && evolve x400 y438==y809)))) && ((((evolve x400 y466==y810 && evolve x401 y374==y811) && (evolve x401 y378==y812 && evolve x401 y454==y813)) && ((evolve x401 y460==y814 && evolve x401 y480==y815) && (evolve x401 y483==y816 && evolve x401 y490==y817))) && (((evolve x401 y496==y818 && evolve x401 y497==y819) && (evolve x401 y498==y820 && evolve x401 y514==y821)) && ((evolve x401 y517==y822 && evolve x401 y529==y823) && (evolve x401 y533==y824 && evolve x408 y361==y825)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s12 : (((((evolve x408 y377=y827 ∧ evolve x408 y379=y828) ∧ (evolve x408 y384=y829 ∧ evolve x408 y453=y830)) ∧ ((evolve x408 y454=y831 ∧ evolve x408 y455=y832) ∧ (evolve x408 y462=y833 ∧ evolve x408 y468=y834))) ∧ (((evolve x408 y513=y835 ∧ evolve x409 y381=y836) ∧ (evolve x409 y458=y837 ∧ evolve x409 y463=y838)) ∧ ((evolve x409 y522=y839 ∧ evolve x409 y523=y840) ∧ (evolve x409 y529=y841 ∧ evolve x409 y534=y842)))) ∧ ((((evolve x410 y530=y843 ∧ evolve x410 y532=y844) ∧ (evolve x416 y380=y845 ∧ evolve x416 y382=y846)) ∧ ((evolve x416 y484=y847 ∧ evolve x416 y488=y848) ∧ (evolve x416 y495=y849 ∧ evolve x416 y514=y850))) ∧ (((evolve x416 y522=y851 ∧ evolve x417 y493=y852) ∧ (evolve x417 y499=y853 ∧ evolve x417 y531=y854)) ∧ ((evolve x417 y535=y855 ∧ evolve x424 y457=y856) ∧ (evolve x424 y459=y857 ∧ evolve x424 y492=y858))))) := by
  have h : ((((((evolve x408 y377==y827 && evolve x408 y379==y828) && (evolve x408 y384==y829 && evolve x408 y453==y830)) && ((evolve x408 y454==y831 && evolve x408 y455==y832) && (evolve x408 y462==y833 && evolve x408 y468==y834))) && (((evolve x408 y513==y835 && evolve x409 y381==y836) && (evolve x409 y458==y837 && evolve x409 y463==y838)) && ((evolve x409 y522==y839 && evolve x409 y523==y840) && (evolve x409 y529==y841 && evolve x409 y534==y842)))) && ((((evolve x410 y530==y843 && evolve x410 y532==y844) && (evolve x416 y380==y845 && evolve x416 y382==y846)) && ((evolve x416 y484==y847 && evolve x416 y488==y848) && (evolve x416 y495==y849 && evolve x416 y514==y850))) && (((evolve x416 y522==y851 && evolve x417 y493==y852) && (evolve x417 y499==y853 && evolve x417 y531==y854)) && ((evolve x417 y535==y855 && evolve x424 y457==y856) && (evolve x424 y459==y857 && evolve x424 y492==y858)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s13 : (((((evolve x424 y494=y859 ∧ evolve x424 y500=y860) ∧ (evolve x424 y502=y861 ∧ evolve x424 y515=y862)) ∧ ((evolve x424 y529=y863 ∧ evolve x424 y535=y864) ∧ (evolve x425 y501=y865 ∧ evolve x425 y503=y866))) ∧ (((evolve x209 y550=y876 ∧ evolve x209 y554=y878) ∧ (evolve x209 y556=y880 ∧ evolve x272 y670=y930)) ∧ ((evolve x273 y587=y940 ∧ evolve x273 y595=y943) ∧ (evolve x273 y602=y948 ∧ evolve x273 y616=y952)))) ∧ ((((evolve x273 y802=y962 ∧ evolve x280 y554=y973) ∧ (evolve x280 y556=y974 ∧ evolve x280 y595=y985)) ∧ ((evolve x280 y602=y986 ∧ evolve x280 y671=y989) ∧ (evolve x280 y684=y992 ∧ evolve x280 y686=y993))) ∧ (((evolve x280 y695=y995 ∧ evolve x280 y796=y996) ∧ (evolve x280 y804=y997 ∧ evolve x281 y699=y1015)) ∧ ((evolve x281 y709=y1018 ∧ evolve x281 y712=y1019) ∧ (evolve x281 y715=y1021 ∧ evolve x281 y728=y1026))))) := by
  have h : ((((((evolve x424 y494==y859 && evolve x424 y500==y860) && (evolve x424 y502==y861 && evolve x424 y515==y862)) && ((evolve x424 y529==y863 && evolve x424 y535==y864) && (evolve x425 y501==y865 && evolve x425 y503==y866))) && (((evolve x209 y550==y876 && evolve x209 y554==y878) && (evolve x209 y556==y880 && evolve x272 y670==y930)) && ((evolve x273 y587==y940 && evolve x273 y595==y943) && (evolve x273 y602==y948 && evolve x273 y616==y952)))) && ((((evolve x273 y802==y962 && evolve x280 y554==y973) && (evolve x280 y556==y974 && evolve x280 y595==y985)) && ((evolve x280 y602==y986 && evolve x280 y671==y989) && (evolve x280 y684==y992 && evolve x280 y686==y993))) && (((evolve x280 y695==y995 && evolve x280 y796==y996) && (evolve x280 y804==y997 && evolve x281 y699==y1015)) && ((evolve x281 y709==y1018 && evolve x281 y712==y1019) && (evolve x281 y715==y1021 && evolve x281 y728==y1026)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s14 : (((((evolve x281 y732=y1028 ∧ evolve x281 y761=y1029) ∧ (evolve x281 y765=y1030 ∧ evolve x281 y770=y1032)) ∧ ((evolve x282 y710=y1045 ∧ evolve x282 y713=y1046) ∧ (evolve x282 y716=y1047 ∧ evolve x282 y729=y1049))) ∧ (((evolve x282 y738=y1051 ∧ evolve x282 y741=y1052) ∧ (evolve x282 y766=y1053 ∧ evolve x282 y781=y1054)) ∧ ((evolve x282 y784=y1055 ∧ evolve x282 y786=y1056) ∧ (evolve x282 y809=y1057 ∧ evolve x282 y810=y1058)))) ∧ ((((evolve x282 y815=y1059 ∧ evolve x282 y821=y1060) ∧ (evolve x282 y839=y1062 ∧ evolve x282 y850=y1063)) ∧ ((evolve x282 y851=y1064 ∧ evolve x336 y556=y1104) ∧ (evolve x336 y595=y1109 ∧ evolve x336 y602=y1110))) ∧ (((evolve x336 y694=y1118 ∧ evolve x336 y695=y1119) ∧ (evolve x336 y797=y1120 ∧ evolve x336 y798=y1121)) ∧ ((evolve x337 y621=y1127 ∧ evolve x337 y642=y1131) ∧ (evolve x337 y643=y1132 ∧ evolve x337 y698=y1133))))) := by
  have h : ((((((evolve x281 y732==y1028 && evolve x281 y761==y1029) && (evolve x281 y765==y1030 && evolve x281 y770==y1032)) && ((evolve x282 y710==y1045 && evolve x282 y713==y1046) && (evolve x282 y716==y1047 && evolve x282 y729==y1049))) && (((evolve x282 y738==y1051 && evolve x282 y741==y1052) && (evolve x282 y766==y1053 && evolve x282 y781==y1054)) && ((evolve x282 y784==y1055 && evolve x282 y786==y1056) && (evolve x282 y809==y1057 && evolve x282 y810==y1058)))) && ((((evolve x282 y815==y1059 && evolve x282 y821==y1060) && (evolve x282 y839==y1062 && evolve x282 y850==y1063)) && ((evolve x282 y851==y1064 && evolve x336 y556==y1104) && (evolve x336 y595==y1109 && evolve x336 y602==y1110))) && (((evolve x336 y694==y1118 && evolve x336 y695==y1119) && (evolve x336 y797==y1120 && evolve x336 y798==y1121)) && ((evolve x337 y621==y1127 && evolve x337 y642==y1131) && (evolve x337 y643==y1132 && evolve x337 y698==y1133)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s15 : (((((evolve x337 y706=y1135 ∧ evolve x337 y709=y1137) ∧ (evolve x337 y710=y1138 ∧ evolve x337 y715=y1140)) ∧ ((evolve x337 y716=y1141 ∧ evolve x337 y721=y1142) ∧ (evolve x337 y722=y1143 ∧ evolve x337 y728=y1145))) ∧ (((evolve x337 y729=y1146 ∧ evolve x337 y732=y1147) ∧ (evolve x337 y733=y1148 ∧ evolve x337 y757=y1149)) ∧ ((evolve x337 y765=y1150 ∧ evolve x337 y766=y1151) ∧ (evolve x337 y770=y1152 ∧ evolve x337 y771=y1153)))) ∧ ((((evolve x337 y809=y1154 ∧ evolve x337 y810=y1155) ∧ (evolve x344 y732=y1171 ∧ evolve x344 y800=y1172)) ∧ ((evolve x344 y803=y1173 ∧ evolve x344 y805=y1174) ∧ (evolve x344 y807=y1175 ∧ evolve x344 y809=y1176))) ∧ (((evolve x345 y758=y1185 ∧ evolve x345 y772=y1188) ∧ (evolve x345 y811=y1189 ∧ evolve x346 y782=y1192)) ∧ ((evolve x346 y783=y1193 ∧ evolve x346 y785=y1194) ∧ (evolve x346 y787=y1195 ∧ evolve x346 y822=y1196))))) := by
  have h : ((((((evolve x337 y706==y1135 && evolve x337 y709==y1137) && (evolve x337 y710==y1138 && evolve x337 y715==y1140)) && ((evolve x337 y716==y1141 && evolve x337 y721==y1142) && (evolve x337 y722==y1143 && evolve x337 y728==y1145))) && (((evolve x337 y729==y1146 && evolve x337 y732==y1147) && (evolve x337 y733==y1148 && evolve x337 y757==y1149)) && ((evolve x337 y765==y1150 && evolve x337 y766==y1151) && (evolve x337 y770==y1152 && evolve x337 y771==y1153)))) && ((((evolve x337 y809==y1154 && evolve x337 y810==y1155) && (evolve x344 y732==y1171 && evolve x344 y800==y1172)) && ((evolve x344 y803==y1173 && evolve x344 y805==y1174) && (evolve x344 y807==y1175 && evolve x344 y809==y1176))) && (((evolve x345 y758==y1185 && evolve x345 y772==y1188) && (evolve x345 y811==y1189 && evolve x346 y782==y1192)) && ((evolve x346 y783==y1193 && evolve x346 y785==y1194) && (evolve x346 y787==y1195 && evolve x346 y822==y1196)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s16 : (((((evolve x346 y823=y1197 ∧ evolve x346 y840=y1198) ∧ (evolve x346 y841=y1199 ∧ evolve x352 y637=y1201)) ∧ ((evolve x352 y651=y1204 ∧ evolve x352 y738=y1217) ∧ (evolve x352 y742=y1218 ∧ evolve x352 y756=y1219))) ∧ (((evolve x352 y764=y1225 ∧ evolve x352 y770=y1226) ∧ (evolve x352 y799=y1227 ∧ evolve x352 y803=y1228)) ∧ ((evolve x352 y806=y1229 ∧ evolve x352 y808=y1230) ∧ (evolve x352 y810=y1231 ∧ evolve x352 y812=y1232)))) ∧ ((((evolve x352 y813=y1233 ∧ evolve x352 y825=y1234) ∧ (evolve x352 y827=y1235 ∧ evolve x352 y830=y1236)) ∧ ((evolve x352 y834=y1237 ∧ evolve x352 y836=y1238) ∧ (evolve x352 y837=y1239 ∧ evolve x353 y654=y1240))) ∧ (((evolve x353 y655=y1241 ∧ evolve x353 y748=y1242) ∧ (evolve x353 y775=y1243 ∧ evolve x353 y778=y1245)) ∧ ((evolve x353 y779=y1246 ∧ evolve x353 y784=y1248) ∧ (evolve x353 y785=y1249 ∧ evolve x353 y786=y1250))))) := by
  have h : ((((((evolve x346 y823==y1197 && evolve x346 y840==y1198) && (evolve x346 y841==y1199 && evolve x352 y637==y1201)) && ((evolve x352 y651==y1204 && evolve x352 y738==y1217) && (evolve x352 y742==y1218 && evolve x352 y756==y1219))) && (((evolve x352 y764==y1225 && evolve x352 y770==y1226) && (evolve x352 y799==y1227 && evolve x352 y803==y1228)) && ((evolve x352 y806==y1229 && evolve x352 y808==y1230) && (evolve x352 y810==y1231 && evolve x352 y812==y1232)))) && ((((evolve x352 y813==y1233 && evolve x352 y825==y1234) && (evolve x352 y827==y1235 && evolve x352 y830==y1236)) && ((evolve x352 y834==y1237 && evolve x352 y836==y1238) && (evolve x352 y837==y1239 && evolve x353 y654==y1240))) && (((evolve x353 y655==y1241 && evolve x353 y748==y1242) && (evolve x353 y775==y1243 && evolve x353 y778==y1245)) && ((evolve x353 y779==y1246 && evolve x353 y784==y1248) && (evolve x353 y785==y1249 && evolve x353 y786==y1250)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s17 : (((((evolve x353 y787=y1251 ∧ evolve x353 y821=y1252) ∧ (evolve x353 y822=y1253 ∧ evolve x353 y823=y1254)) ∧ ((evolve x353 y824=y1255 ∧ evolve x353 y839=y1256) ∧ (evolve x353 y840=y1257 ∧ evolve x353 y841=y1258))) ∧ (((evolve x353 y842=y1259 ∧ evolve x353 y850=y1260) ∧ (evolve x353 y851=y1261 ∧ evolve x354 y790=y1263)) ∧ ((evolve x354 y791=y1264 ∧ evolve x354 y792=y1265) ∧ (evolve x354 y843=y1266 ∧ evolve x354 y864=y1267)))) ∧ ((((evolve x355 y793=y1268 ∧ evolve x355 y794=y1269) ∧ (evolve x355 y795=y1270 ∧ evolve x392 y600=y1273)) ∧ ((evolve x392 y615=y1274 ∧ evolve x392 y616=y1275) ∧ (evolve x392 y751=y1276 ∧ evolve x392 y801=y1277))) ∧ (((evolve x400 y601=y1279 ∧ evolve x400 y635=y1281) ∧ (evolve x400 y740=y1282 ∧ evolve x400 y752=y1283)) ∧ ((evolve x400 y755=y1284 ∧ evolve x401 y656=y1285) ∧ (evolve x401 y720=y1286 ∧ evolve x401 y723=y1287))))) := by
  have h : ((((((evolve x353 y787==y1251 && evolve x353 y821==y1252) && (evolve x353 y822==y1253 && evolve x353 y823==y1254)) && ((evolve x353 y824==y1255 && evolve x353 y839==y1256) && (evolve x353 y840==y1257 && evolve x353 y841==y1258))) && (((evolve x353 y842==y1259 && evolve x353 y850==y1260) && (evolve x353 y851==y1261 && evolve x354 y790==y1263)) && ((evolve x354 y791==y1264 && evolve x354 y792==y1265) && (evolve x354 y843==y1266 && evolve x354 y864==y1267)))) && ((((evolve x355 y793==y1268 && evolve x355 y794==y1269) && (evolve x355 y795==y1270 && evolve x392 y600==y1273)) && ((evolve x392 y615==y1274 && evolve x392 y616==y1275) && (evolve x392 y751==y1276 && evolve x392 y801==y1277))) && (((evolve x400 y601==y1279 && evolve x400 y635==y1281) && (evolve x400 y740==y1282 && evolve x400 y752==y1283)) && ((evolve x400 y755==y1284 && evolve x401 y656==y1285) && (evolve x401 y720==y1286 && evolve x401 y723==y1287)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s18 : (((((evolve x401 y741=y1288 ∧ evolve x401 y746=y1289) ∧ (evolve x401 y750=y1290 ∧ evolve x401 y813=y1291)) ∧ ((evolve x401 y814=y1292 ∧ evolve x401 y823=y1293) ∧ (evolve x401 y828=y1294 ∧ evolve x401 y832=y1295))) ∧ (((evolve x401 y833=y1296 ∧ evolve x401 y835=y1297) ∧ (evolve x401 y845=y1298 ∧ evolve x401 y847=y1299)) ∧ ((evolve x401 y850=y1300 ∧ evolve x401 y856=y1301) ∧ (evolve x401 y863=y1302 ∧ evolve x408 y651=y1303)))) ∧ ((((evolve x408 y656=y1304 ∧ evolve x408 y735=y1305) ∧ (evolve x408 y736=y1306 ∧ evolve x408 y738=y1307)) ∧ ((evolve x408 y741=y1308 ∧ evolve x408 y753=y1309) ∧ (evolve x408 y754=y1310 ∧ evolve x408 y762=y1311))) ∧ (((evolve x408 y764=y1312 ∧ evolve x408 y772=y1313) ∧ (evolve x408 y773=y1314 ∧ evolve x408 y813=y1315)) ∧ ((evolve x408 y816=y1316 ∧ evolve x408 y817=y1317) ∧ (evolve x408 y818=y1318 ∧ evolve x408 y825=y1319))))) := by
  have h : ((((((evolve x401 y741==y1288 && evolve x401 y746==y1289) && (evolve x401 y750==y1290 && evolve x401 y813==y1291)) && ((evolve x401 y814==y1292 && evolve x401 y823==y1293) && (evolve x401 y828==y1294 && evolve x401 y832==y1295))) && (((evolve x401 y833==y1296 && evolve x401 y835==y1297) && (evolve x401 y845==y1298 && evolve x401 y847==y1299)) && ((evolve x401 y850==y1300 && evolve x401 y856==y1301) && (evolve x401 y863==y1302 && evolve x408 y651==y1303)))) && ((((evolve x408 y656==y1304 && evolve x408 y735==y1305) && (evolve x408 y736==y1306 && evolve x408 y738==y1307)) && ((evolve x408 y741==y1308 && evolve x408 y753==y1309) && (evolve x408 y754==y1310 && evolve x408 y762==y1311))) && (((evolve x408 y764==y1312 && evolve x408 y772==y1313) && (evolve x408 y773==y1314 && evolve x408 y813==y1315)) && ((evolve x408 y816==y1316 && evolve x408 y817==y1317) && (evolve x408 y818==y1318 && evolve x408 y825==y1319)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s19 : (((((evolve x408 y829=y1321 ∧ evolve x408 y831=y1322) ∧ (evolve x408 y833=y1323 ∧ evolve x408 y834=y1324)) ∧ ((evolve x408 y835=y1325 ∧ evolve x409 y749=y1327) ∧ (evolve x409 y774=y1328 ∧ evolve x409 y841=y1329))) ∧ (((evolve x409 y846=y1330 ∧ evolve x409 y848=y1331) ∧ (evolve x409 y851=y1332 ∧ evolve x409 y857=y1333)) ∧ ((evolve x409 y858=y1334 ∧ evolve x409 y863=y1335) ∧ (evolve x410 y791=y1336 ∧ evolve x410 y792=y1337)))) ∧ ((((evolve x410 y794=y1338 ∧ evolve x410 y795=y1339) ∧ (evolve x410 y849=y1340 ∧ evolve x410 y852=y1341)) ∧ ((evolve x410 y853=y1342 ∧ evolve x410 y855=y1343) ∧ (evolve x410 y860=y1344 ∧ evolve x410 y865=y1345))) ∧ (((evolve x416 y743=y1346 ∧ evolve x416 y789=y1349) ∧ (evolve x416 y819=y1350 ∧ evolve x416 y838=y1351)) ∧ ((evolve x417 y791=y1352 ∧ evolve x417 y792=y1353) ∧ (evolve x417 y795=y1354 ∧ evolve x417 y854=y1355))))) := by
  have h : ((((((evolve x408 y829==y1321 && evolve x408 y831==y1322) && (evolve x408 y833==y1323 && evolve x408 y834==y1324)) && ((evolve x408 y835==y1325 && evolve x409 y749==y1327) && (evolve x409 y774==y1328 && evolve x409 y841==y1329))) && (((evolve x409 y846==y1330 && evolve x409 y848==y1331) && (evolve x409 y851==y1332 && evolve x409 y857==y1333)) && ((evolve x409 y858==y1334 && evolve x409 y863==y1335) && (evolve x410 y791==y1336 && evolve x410 y792==y1337)))) && ((((evolve x410 y794==y1338 && evolve x410 y795==y1339) && (evolve x410 y849==y1340 && evolve x410 y852==y1341)) && ((evolve x410 y853==y1342 && evolve x410 y855==y1343) && (evolve x410 y860==y1344 && evolve x410 y865==y1345))) && (((evolve x416 y743==y1346 && evolve x416 y789==y1349) && (evolve x416 y819==y1350 && evolve x416 y838==y1351)) && ((evolve x417 y791==y1352 && evolve x417 y792==y1353) && (evolve x417 y795==y1354 && evolve x417 y854==y1355)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s20 : (((evolve x417 y855=y1356 ∧ evolve x417 y859=y1357) ∧ (evolve x417 y861=y1358 ∧ evolve x418 y866=y1359)) ∧ ((evolve x424 y820=y1360 ∧ evolve x424 y843=y1361) ∧ (evolve x424 y844=y1362 ∧ evolve x424 y862=y1363))) := by
  have h : ((((evolve x417 y855==y1356 && evolve x417 y859==y1357) && (evolve x417 y861==y1358 && evolve x418 y866==y1359)) && ((evolve x424 y820==y1360 && evolve x424 y843==y1361) && (evolve x424 y844==y1362 && evolve x424 y862==y1363)))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
def z11:=collect 328 x328 ox328 nilPlan y11 checkM_s0.1.1.1.1.1
def z13:=collect 336 x336 ox336 nilPlan y13 checkM_s0.1.1.1.1.2
def z15:=collect 344 x344 ox344 nilPlan y15 checkM_s0.1.1.1.2.1
def z16:=collect 352 x352 ox352 nilPlan y16 checkM_s0.1.1.1.2.2
def z17:=collect 353 x353 ox353 nilPlan y17 checkM_s0.1.1.2.1.1
def z19:=collect 392 x392 ox392 nilPlan y19 checkM_s0.1.1.2.1.2
def z20:=collect 400 x400 ox400 nilPlan y20 checkM_s0.1.1.2.2.1
def z21:=collect 401 x401 ox401 nilPlan y21 checkM_s0.1.1.2.2.2
def z22:=collect 408 x408 ox408 nilPlan y22 checkM_s0.1.2.1.1.1
def z23:=collect 416 x416 ox416 nilPlan y23 checkM_s0.1.2.1.1.2
def z24:=collect 417 x417 ox417 nilPlan y24 checkM_s0.1.2.1.2.1
def z25:=collect 424 x424 ox424 nilPlan y25 checkM_s0.1.2.1.2.2
def z26:=collect 425 x425 ox425 nilPlan y26 checkM_s0.1.2.2.1.1
def z35:=collect 272 x272 ox272 z11 y35 checkM_s0.1.2.2.1.2
def z40:=collect 273 x273 ox273 z13 y40 checkM_s0.1.2.2.2.1
def z41:=collect 273 x273 ox273 z15 y41 checkM_s0.1.2.2.2.2
def z42:=collect 273 x273 ox273 z19 y42 checkM_s0.2.1.1.1.1
def z43:=collect 273 x273 ox273 z20 y43 checkM_s0.2.1.1.1.2
def z47:=collect 280 x280 ox280 z11 y47 checkM_s0.2.1.1.2.1
def z49:=collect 280 x280 ox280 z13 y49 checkM_s0.2.1.1.2.2
def z50:=collect 280 x280 ox280 z19 y50 checkM_s0.2.1.2.1.1
def z53:=collect 281 x281 ox281 z15 y53 checkM_s0.2.1.2.1.2
def z55:=collect 282 x282 ox282 z17 y55 checkM_s0.2.1.2.2.1
def z56:=collect 282 x282 ox282 z19 y56 checkM_s0.2.1.2.2.2
def z58:=collect 282 x282 ox282 z25 y58 checkM_s0.2.2.1.1.1
def z65:=collect 336 x336 ox336 z19 y65 checkM_s0.2.2.1.1.2
def z70:=collect 337 x337 ox337 z15 y70 checkM_s0.2.2.1.2.1
def z71:=collect 337 x337 ox337 z16 y71 checkM_s0.2.2.1.2.2
def z72:=collect 337 x337 ox337 z19 y72 checkM_s0.2.2.2.1.1
def z73:=collect 337 x337 ox337 z20 y73 checkM_s0.2.2.2.1.2
def z74:=collect 337 x337 ox337 z22 y74 checkM_s0.2.2.2.2.1
def z77:=collect 344 x344 ox344 z20 y77 checkM_s0.2.2.2.2.2
def z78:=collect 344 x344 ox344 z21 y78 checkM_s1.1.1.1.1.1
def z82:=collect 345 x345 ox345 z16 y82 checkM_s1.1.1.1.1.2
def z83:=collect 345 x345 ox345 z21 y83 checkM_s1.1.1.1.2.1
def z84:=collect 345 x345 ox345 z22 y84 checkM_s1.1.1.1.2.2
def z85:=collect 346 x346 ox346 z17 y85 checkM_s1.1.1.2.1.1
def z86:=collect 346 x346 ox346 z23 y86 checkM_s1.1.1.2.1.2
def z89:=collect 352 x352 ox352 z19 y89 checkM_s1.1.1.2.2.1
def z90:=collect 352 x352 ox352 z20 y90 checkM_s1.1.1.2.2.2
def z91:=collect 352 x352 ox352 z22 y91 checkM_s1.1.2.1.1.1
def z94:=collect 353 x353 ox353 z22 y94 checkM_s1.1.2.1.1.2
def z95:=collect 353 x353 ox353 z23 y95 checkM_s1.1.2.1.2.1
def z96:=collect 353 x353 ox353 z25 y96 checkM_s1.1.2.1.2.2
def z97:=collect 354 x354 ox354 z23 y97 checkM_s1.1.2.2.1.1
def z99:=collect 401 x401 ox401 z16 y99 checkM_s1.1.2.2.1.2
def z100:=collect 401 x401 ox401 z22 y100 checkM_s1.1.2.2.2.1
def z101:=collect 401 x401 ox401 z23 y101 checkM_s1.1.2.2.2.2
def z102:=collect 401 x401 ox401 z25 y102 checkM_s1.2.1.1.1.1
def z103:=collect 409 x409 ox409 z16 y103 checkM_s1.2.1.1.1.2
def z104:=collect 409 x409 ox409 z23 y104 checkM_s1.2.1.1.2.1
def z105:=collect 409 x409 ox409 z25 y105 checkM_s1.2.1.1.2.2
def z106:=collect 410 x410 ox410 z24 y106 checkM_s1.2.1.2.1.1
def z107:=collect 410 x410 ox410 z25 y107 checkM_s1.2.1.2.1.2
def z108:=collect 410 x410 ox410 z26 y108 checkM_s1.2.1.2.2.1
def z109:=collect 417 x417 ox417 z25 y109 checkM_s1.2.1.2.2.2
def z110:=collect 418 x418 ox418 z26 y110 checkM_s1.2.2.1.1.1
def z119:=collect 209 x209 ox209 z35 y119 checkM_s1.2.2.1.1.2
def z122:=collect 209 x209 ox209 z47 y122 checkM_s1.2.2.1.2.1
def z124:=collect 209 x209 ox209 z49 y124 checkM_s1.2.2.1.2.2
def z125:=collect 209 x209 ox209 z50 y125 checkM_s1.2.2.2.1.1
def z128:=collect 209 x209 ox209 z65 y128 checkM_s1.2.2.2.1.2
def z129:=collect 209 x209 ox209 z89 y129 checkM_s1.2.2.2.2.1
def z130:=collect 209 x209 ox209 z90 y130 checkM_s1.2.2.2.2.2
def z131:=collect 209 x209 ox209 z91 y131 checkM_s2.1.1.1.1.1
def z143:=collect 273 x273 ox273 z65 y143 checkM_s2.1.1.1.1.2
def z146:=collect 273 x273 ox273 z91 y146 checkM_s2.1.1.1.2.1
def z151:=collect 280 x280 ox280 z40 y151 checkM_s2.1.1.1.2.2
def z152:=collect 280 x280 ox280 z42 y152 checkM_s2.1.1.2.1.1
def z153:=collect 280 x280 ox280 z43 y153 checkM_s2.1.1.2.1.2
def z154:=collect 280 x280 ox280 z65 y154 checkM_s2.1.1.2.2.1
def z162:=collect 281 x281 ox281 z71 y162 checkM_s2.1.1.2.2.2
def z163:=collect 281 x281 ox281 z72 y163 checkM_s2.1.2.1.1.1
def z164:=collect 281 x281 ox281 z78 y164 checkM_s2.1.2.1.1.2
def z166:=collect 281 x281 ox281 z89 y166 checkM_s2.1.2.1.2.1
def z167:=collect 281 x281 ox281 z90 y167 checkM_s2.1.2.1.2.2
def z168:=collect 281 x281 ox281 z99 y168 checkM_s2.1.2.2.1.1
def z172:=collect 282 x282 ox282 z70 y172 checkM_s2.1.2.2.1.2
def z173:=collect 282 x282 ox282 z71 y173 checkM_s2.1.2.2.2.1
def z174:=collect 282 x282 ox282 z73 y174 checkM_s2.1.2.2.2.2
def z175:=collect 282 x282 ox282 z77 y175 checkM_s2.2.1.1.1.1
def z176:=collect 282 x282 ox282 z78 y176 checkM_s2.2.1.1.1.2
def z180:=collect 282 x282 ox282 z82 y180 checkM_s2.2.1.1.2.1
def z181:=collect 282 x282 ox282 z83 y181 checkM_s2.2.1.1.2.2
def z182:=collect 282 x282 ox282 z84 y182 checkM_s2.2.1.2.1.1
def z184:=collect 282 x282 ox282 z90 y184 checkM_s2.2.1.2.1.2
def z185:=collect 282 x282 ox282 z91 y185 checkM_s2.2.1.2.2.1
def z186:=collect 282 x282 ox282 z95 y186 checkM_s2.2.1.2.2.2
def z187:=collect 282 x282 ox282 z99 y187 checkM_s2.2.2.1.1.1
def z188:=collect 282 x282 ox282 z100 y188 checkM_s2.2.2.1.1.2
def z189:=collect 282 x282 ox282 z101 y189 checkM_s2.2.2.1.2.1
def z190:=collect 282 x282 ox282 z103 y190 checkM_s2.2.2.1.2.2
def z191:=collect 282 x282 ox282 z104 y191 checkM_s2.2.2.2.1.1
def z218:=collect 337 x337 ox337 z53 y218 checkM_s2.2.2.2.1.2
def z226:=collect 344 x344 ox344 z56 y226 checkM_s2.2.2.2.2.1
def z229:=collect 344 x344 ox344 z73 y229 checkM_s2.2.2.2.2.2
def z230:=collect 345 x345 ox345 z56 y230 checkM_s3.1.1.1.1.1
def z231:=collect 345 x345 ox345 z58 y231 checkM_s3.1.1.1.1.2
def z232:=collect 345 x345 ox345 z99 y232 checkM_s3.1.1.1.2.1
def z235:=collect 346 x346 ox346 z96 y235 checkM_s3.1.1.1.2.2
def z236:=collect 346 x346 ox346 z99 y236 checkM_s3.1.1.2.1.1
def z237:=collect 346 x346 ox346 z102 y237 checkM_s3.1.1.2.1.2
def z238:=collect 346 x346 ox346 z103 y238 checkM_s3.1.1.2.2.1
def z239:=collect 346 x346 ox346 z105 y239 checkM_s3.1.1.2.2.2
def z241:=collect 352 x352 ox352 z56 y241 checkM_s3.1.2.1.1.1
def z243:=collect 352 x352 ox352 z73 y243 checkM_s3.1.2.1.1.2
def z244:=collect 352 x352 ox352 z74 y244 checkM_s3.1.2.1.2.1
def z246:=collect 352 x352 ox352 z84 y246 checkM_s3.1.2.1.2.2
def z247:=collect 352 x352 ox352 z100 y247 checkM_s3.1.2.2.1.1
def z248:=collect 354 x354 ox354 z100 y248 checkM_s3.1.2.2.1.2
def z249:=collect 354 x354 ox354 z104 y249 checkM_s3.1.2.2.2.1
def z250:=collect 354 x354 ox354 z105 y250 checkM_s3.1.2.2.2.2
def z251:=collect 354 x354 ox354 z106 y251 checkM_s3.2.1.1.1.1
def z252:=collect 354 x354 ox354 z107 y252 checkM_s3.2.1.1.1.2
def z253:=collect 354 x354 ox354 z109 y253 checkM_s3.2.1.1.2.1
def z254:=collect 355 x355 ox355 z100 y254 checkM_s3.2.1.1.2.2
def z255:=collect 355 x355 ox355 z101 y255 checkM_s3.2.1.2.1.1
def z256:=collect 355 x355 ox355 z102 y256 checkM_s3.2.1.2.1.2
def z257:=collect 355 x355 ox355 z106 y257 checkM_s3.2.1.2.2.1
def z258:=collect 355 x355 ox355 z107 y258 checkM_s3.2.1.2.2.2
def z259:=collect 355 x355 ox355 z108 y259 checkM_s3.2.2.1.1.1
def z260:=collect 355 x355 ox355 z109 y260 checkM_s3.2.2.1.1.2
def z261:=collect 355 x355 ox355 z110 y261 checkM_s3.2.2.1.2.1
def z264:=collect 392 x392 ox392 z41 y264 checkM_s3.2.2.1.2.2
def z265:=collect 392 x392 ox392 z53 y265 checkM_s3.2.2.2.1.1
def z266:=collect 392 x392 ox392 z70 y266 checkM_s3.2.2.2.1.2
def z267:=collect 392 x392 ox392 z71 y267 checkM_s3.2.2.2.2.1
def z268:=collect 400 x400 ox400 z41 y268 checkM_s3.2.2.2.2.2
def z269:=collect 400 x400 ox400 z53 y269 checkM_s4.1.1.1.1.1
def z271:=collect 400 x400 ox400 z82 y271 checkM_s4.1.1.1.1.2
def z272:=collect 401 x401 ox401 z55 y272 checkM_s4.1.1.1.2.1
def z273:=collect 401 x401 ox401 z58 y273 checkM_s4.1.1.1.2.2
def z274:=collect 401 x401 ox401 z84 y274 checkM_s4.1.1.2.1.1
def z275:=collect 401 x401 ox401 z85 y275 checkM_s4.1.1.2.1.2
def z276:=collect 401 x401 ox401 z86 y276 checkM_s4.1.1.2.2.1
def z277:=collect 401 x401 ox401 z94 y277 checkM_s4.1.1.2.2.2
def z278:=collect 401 x401 ox401 z95 y278 checkM_s4.1.2.1.1.1
def z279:=collect 401 x401 ox401 z96 y279 checkM_s4.1.2.1.1.2
def z282:=collect 409 x409 ox409 z55 y282 checkM_s4.1.2.1.2.1
def z283:=collect 409 x409 ox409 z58 y283 checkM_s4.1.2.1.2.2
def z284:=collect 409 x409 ox409 z85 y284 checkM_s4.1.2.2.1.1
def z285:=collect 409 x409 ox409 z86 y285 checkM_s4.1.2.2.1.2
def z286:=collect 409 x409 ox409 z95 y286 checkM_s4.1.2.2.2.1
def z287:=collect 409 x409 ox409 z96 y287 checkM_s4.1.2.2.2.2
def z288:=collect 410 x410 ox410 z97 y288 checkM_s4.2.1.1.1.1
def z289:=collect 410 x410 ox410 z109 y289 checkM_s4.2.1.1.1.2
def z290:=collect 416 x416 ox416 z83 y290 checkM_s4.2.1.1.2.1
def z296:=collect 209 x209 ox209 z119 y296 checkM_s4.2.1.1.2.2
def z298:=collect 209 x209 ox209 z122 y298 checkM_s4.2.1.2.1.1
def z300:=collect 209 x209 ox209 z124 y300 checkM_s4.2.1.2.1.2
def z301:=collect 209 x209 ox209 z125 y301 checkM_s4.2.1.2.2.1
def z303:=collect 209 x209 ox209 z128 y303 checkM_s4.2.1.2.2.2
def z304:=collect 209 x209 ox209 z129 y304 checkM_s4.2.2.1.1.1
def z305:=collect 209 x209 ox209 z130 y305 checkM_s4.2.2.1.1.2
def z306:=collect 209 x209 ox209 z131 y306 checkM_s4.2.2.1.2.1
def z326:=collect 273 x273 ox273 z143 y326 checkM_s4.2.2.1.2.2
def z327:=collect 273 x273 ox273 z146 y327 checkM_s4.2.2.2.1.1
def z330:=collect 273 x273 ox273 z151 y330 checkM_s4.2.2.2.1.2
def z331:=collect 273 x273 ox273 z153 y331 checkM_s4.2.2.2.2.1
def z341:=collect 280 x280 ox280 z154 y341 checkM_s4.2.2.2.2.2
def z350:=collect 281 x281 ox281 z164 y350 checkM_s5.1.1.1.1.1
def z351:=collect 281 x281 ox281 z166 y351 checkM_s5.1.1.1.1.2
def z352:=collect 281 x281 ox281 z167 y352 checkM_s5.1.1.1.2.1
def z355:=collect 281 x281 ox281 z218 y355 checkM_s5.1.1.1.2.2
def z359:=collect 281 x281 ox281 z229 y359 checkM_s5.1.1.2.1.1
def z360:=collect 281 x281 ox281 z243 y360 checkM_s5.1.1.2.1.2
def z361:=collect 281 x281 ox281 z244 y361 checkM_s5.1.1.2.2.1
def z362:=collect 281 x281 ox281 z247 y362 checkM_s5.1.1.2.2.2
def z363:=collect 281 x281 ox281 z265 y363 checkM_s5.1.2.1.1.1
def z367:=collect 282 x282 ox282 z172 y367 checkM_s5.1.2.1.1.2
def z368:=collect 282 x282 ox282 z173 y368 checkM_s5.1.2.1.2.1
def z369:=collect 282 x282 ox282 z175 y369 checkM_s5.1.2.1.2.2
def z370:=collect 282 x282 ox282 z176 y370 checkM_s5.1.2.2.1.1
def z373:=collect 282 x282 ox282 z180 y373 checkM_s5.1.2.2.1.2
def z374:=collect 282 x282 ox282 z181 y374 checkM_s5.1.2.2.2.1
def z375:=collect 282 x282 ox282 z182 y375 checkM_s5.1.2.2.2.2
def z376:=collect 282 x282 ox282 z184 y376 checkM_s5.2.1.1.1.1
def z377:=collect 282 x282 ox282 z185 y377 checkM_s5.2.1.1.1.2
def z378:=collect 282 x282 ox282 z187 y378 checkM_s5.2.1.1.2.1
def z379:=collect 282 x282 ox282 z188 y379 checkM_s5.2.1.1.2.2
def z380:=collect 282 x282 ox282 z189 y380 checkM_s5.2.1.2.1.1
def z381:=collect 282 x282 ox282 z190 y381 checkM_s5.2.1.2.1.2
def z382:=collect 282 x282 ox282 z191 y382 checkM_s5.2.1.2.2.1
def z384:=collect 282 x282 ox282 z247 y384 checkM_s5.2.1.2.2.2
def z385:=collect 282 x282 ox282 z282 y385 checkM_s5.2.2.1.1.1
def z405:=collect 336 x336 ox336 z154 y405 checkM_s5.2.2.1.1.2
def z417:=collect 337 x337 ox337 z162 y417 checkM_s5.2.2.1.2.1
def z423:=collect 337 x337 ox337 z226 y423 checkM_s5.2.2.1.2.2
def z425:=collect 337 x337 ox337 z229 y425 checkM_s5.2.2.2.1.1
def z427:=collect 337 x337 ox337 z241 y427 checkM_s5.2.2.2.1.2
def z429:=collect 337 x337 ox337 z243 y429 checkM_s5.2.2.2.2.1
def z430:=collect 337 x337 ox337 z244 y430 checkM_s5.2.2.2.2.2
def z437:=collect 344 x344 ox344 z163 y437 checkM_s6.1.1.1.1.1
def z438:=collect 344 x344 ox344 z174 y438 checkM_s6.1.1.1.1.2
def z444:=collect 344 x344 ox344 z264 y444 checkM_s6.1.1.1.2.1
def z445:=collect 344 x344 ox344 z268 y445 checkM_s6.1.1.1.2.2
def z446:=collect 344 x344 ox344 z269 y446 checkM_s6.1.1.2.1.1
def z450:=collect 345 x345 ox345 z182 y450 checkM_s6.1.1.2.1.2
def z453:=collect 345 x345 ox345 z246 y453 checkM_s6.1.1.2.2.1
def z454:=collect 345 x345 ox345 z247 y454 checkM_s6.1.1.2.2.2
def z455:=collect 345 x345 ox345 z274 y455 checkM_s6.1.2.1.1.1
def z457:=collect 346 x346 ox346 z237 y457 checkM_s6.1.2.1.1.2
def z458:=collect 346 x346 ox346 z238 y458 checkM_s6.1.2.1.2.1
def z459:=collect 346 x346 ox346 z239 y459 checkM_s6.1.2.1.2.2
def z460:=collect 346 x346 ox346 z247 y460 checkM_s6.1.2.2.1.1
def z462:=collect 346 x346 ox346 z277 y462 checkM_s6.1.2.2.1.2
def z463:=collect 346 x346 ox346 z285 y463 checkM_s6.1.2.2.2.1
def z465:=collect 352 x352 ox352 z163 y465 checkM_s6.1.2.2.2.2
def z466:=collect 352 x352 ox352 z174 y466 checkM_s6.2.1.1.1.1
def z468:=collect 352 x352 ox352 z182 y468 checkM_s6.2.1.1.1.2
def z472:=collect 352 x352 ox352 z230 y472 checkM_s6.2.1.1.2.1
def z473:=collect 352 x352 ox352 z236 y473 checkM_s6.2.1.1.2.2
def z476:=collect 352 x352 ox352 z271 y476 checkM_s6.2.1.2.1.1
def z480:=collect 353 x353 ox353 z272 y480 checkM_s6.2.1.2.1.2
def z481:=collect 353 x353 ox353 z273 y481 checkM_s6.2.1.2.2.1
def z482:=collect 353 x353 ox353 z276 y482 checkM_s6.2.1.2.2.2
def z483:=collect 353 x353 ox353 z277 y483 checkM_s6.2.2.1.1.1
def z484:=collect 353 x353 ox353 z278 y484 checkM_s6.2.2.1.1.2
def z485:=collect 353 x353 ox353 z283 y485 checkM_s6.2.2.1.2.1
def z486:=collect 353 x353 ox353 z284 y486 checkM_s6.2.2.1.2.2
def z487:=collect 353 x353 ox353 z285 y487 checkM_s6.2.2.2.1.1
def z488:=collect 353 x353 ox353 z286 y488 checkM_s6.2.2.2.1.2
def z490:=collect 354 x354 ox354 z248 y490 checkM_s6.2.2.2.2.1
def z492:=collect 354 x354 ox354 z250 y492 checkM_s6.2.2.2.2.2
def z493:=collect 354 x354 ox354 z251 y493 checkM_s7.1.1.1.1.1
def z494:=collect 354 x354 ox354 z253 y494 checkM_s7.1.1.1.1.2
def z495:=collect 354 x354 ox354 z288 y495 checkM_s7.1.1.1.2.1
def z496:=collect 355 x355 ox355 z254 y496 checkM_s7.1.1.1.2.2
def z497:=collect 355 x355 ox355 z255 y497 checkM_s7.1.1.2.1.1
def z498:=collect 355 x355 ox355 z256 y498 checkM_s7.1.1.2.1.2
def z499:=collect 355 x355 ox355 z257 y499 checkM_s7.1.1.2.2.1
def z500:=collect 355 x355 ox355 z258 y500 checkM_s7.1.1.2.2.2
def z501:=collect 355 x355 ox355 z259 y501 checkM_s7.1.2.1.1.1
def z502:=collect 355 x355 ox355 z260 y502 checkM_s7.1.2.1.1.2
def z503:=collect 355 x355 ox355 z261 y503 checkM_s7.1.2.1.2.1
def z504:=collect 392 x392 ox392 z125 y504 checkM_s7.1.2.1.2.2
def z505:=collect 392 x392 ox392 z143 y505 checkM_s7.1.2.2.1.1
def z506:=collect 392 x392 ox392 z152 y506 checkM_s7.1.2.2.1.2
def z507:=collect 392 x392 ox392 z154 y507 checkM_s7.1.2.2.2.1
def z508:=collect 392 x392 ox392 z163 y508 checkM_s7.1.2.2.2.2
def z509:=collect 392 x392 ox392 z266 y509 checkM_s7.2.1.1.1.1
def z510:=collect 392 x392 ox392 z267 y510 checkM_s7.2.1.1.1.2
def z511:=collect 400 x400 ox400 z174 y511 checkM_s7.2.1.1.2.1
def z512:=collect 401 x401 ox401 z168 y512 checkM_s7.2.1.1.2.2
def z513:=collect 401 x401 ox401 z182 y513 checkM_s7.2.1.2.1.1
def z514:=collect 401 x401 ox401 z186 y514 checkM_s7.2.1.2.1.2
def z515:=collect 401 x401 ox401 z231 y515 checkM_s7.2.1.2.2.1
def z516:=collect 401 x401 ox401 z232 y516 checkM_s7.2.1.2.2.2
def z517:=collect 401 x401 ox401 z235 y517 checkM_s7.2.2.1.1.1
def z518:=collect 401 x401 ox401 z247 y518 checkM_s7.2.2.1.1.2
def z519:=collect 401 x401 ox401 z275 y519 checkM_s7.2.2.1.2.1
def z520:=collect 401 x401 ox401 z290 y520 checkM_s7.2.2.1.2.2
def z522:=collect 409 x409 ox409 z186 y522 checkM_s7.2.2.2.1.1
def z523:=collect 409 x409 ox409 z235 y523 checkM_s7.2.2.2.1.2
def z524:=collect 409 x409 ox409 z249 y524 checkM_s7.2.2.2.2.1
def z525:=collect 410 x410 ox410 z289 y525 checkM_s7.2.2.2.2.2
def z526:=collect 416 x416 ox416 z186 y526 checkM_s8.1.1.1.1.1
def z527:=collect 416 x416 ox416 z276 y527 checkM_s8.1.1.1.1.2
def z528:=collect 417 x417 ox417 z289 y528 checkM_s8.1.1.1.2.1
def z529:=collect 424 x424 ox424 z235 y529 checkM_s8.1.1.1.2.2
def z530:=collect 424 x424 ox424 z252 y530 checkM_s8.1.1.2.1.1
def z531:=collect 424 x424 ox424 z253 y531 checkM_s8.1.1.2.1.2
def z532:=collect 424 x424 ox424 z258 y532 checkM_s8.1.1.2.2.1
def z533:=collect 424 x424 ox424 z279 y533 checkM_s8.1.1.2.2.2
def z534:=collect 424 x424 ox424 z287 y534 checkM_s8.1.2.1.1.1
def z535:=collect 424 x424 ox424 z289 y535 checkM_s8.1.2.1.1.2
def z550:=collect 209 x209 ox209 z341 y550 checkM_s8.1.2.1.2.1
def z554:=collect 209 x209 ox209 z405 y554 checkM_s8.1.2.1.2.2
def z556:=collect 209 x209 ox209 z507 y556 checkM_s8.1.2.2.1.1
def z587:=collect 273 x273 ox273 z341 y587 checkM_s8.1.2.2.1.2
def z595:=collect 273 x273 ox273 z405 y595 checkM_s8.1.2.2.2.1
def z600:=collect 273 x273 ox273 z444 y600 checkM_s8.1.2.2.2.2
def z601:=collect 273 x273 ox273 z445 y601 checkM_s8.2.1.1.1.1
def z602:=collect 273 x273 ox273 z507 y602 checkM_s8.2.1.1.1.2
def z615:=collect 280 x280 ox280 z504 y615 checkM_s8.2.1.1.2.1
def z616:=collect 280 x280 ox280 z506 y616 checkM_s8.2.1.1.2.2
def z621:=collect 281 x281 ox281 z359 y621 checkM_s8.2.1.2.1.1
def z635:=collect 281 x281 ox281 z446 y635 checkM_s8.2.1.2.1.2
def z637:=collect 281 x281 ox281 z512 y637 checkM_s8.2.1.2.2.1
def z642:=collect 282 x282 ox282 z423 y642 checkM_s8.2.1.2.2.2
def z643:=collect 282 x282 ox282 z427 y643 checkM_s8.2.2.1.1.1
def z651:=collect 282 x282 ox282 z468 y651 checkM_s8.2.2.1.1.2
def z654:=collect 282 x282 ox282 z481 y654 checkM_s8.2.2.1.2.1
def z655:=collect 282 x282 ox282 z485 y655 checkM_s8.2.2.1.2.2
def z656:=collect 282 x282 ox282 z513 y656 checkM_s8.2.2.2.1.1
def z670:=collect 328 x328 ox328 z296 y670 checkM_s8.2.2.2.1.2
def z671:=collect 328 x328 ox328 z298 y671 checkM_s8.2.2.2.2.1
def z684:=collect 336 x336 ox336 z300 y684 checkM_s8.2.2.2.2.2
def z686:=collect 336 x336 ox336 z330 y686 checkM_s9.1.1.1.1.1
def z694:=collect 336 x336 ox336 z505 y694 checkM_s9.1.1.1.1.2
def z695:=collect 336 x336 ox336 z507 y695 checkM_s9.1.1.1.2.1
def z698:=collect 337 x337 ox337 z359 y698 checkM_s9.1.1.1.2.2
def z699:=collect 337 x337 ox337 z360 y699 checkM_s9.1.1.2.1.1
def z706:=collect 337 x337 ox337 z423 y706 checkM_s9.1.1.2.1.2
def z709:=collect 337 x337 ox337 z437 y709 checkM_s9.1.1.2.2.1
def z710:=collect 337 x337 ox337 z438 y710 checkM_s9.1.1.2.2.2
def z712:=collect 337 x337 ox337 z465 y712 checkM_s9.1.2.1.1.1
def z713:=collect 337 x337 ox337 z466 y713 checkM_s9.1.2.1.1.2
def z715:=collect 337 x337 ox337 z508 y715 checkM_s9.1.2.1.2.1
def z716:=collect 337 x337 ox337 z511 y716 checkM_s9.1.2.1.2.2
def z720:=collect 344 x344 ox344 z350 y720 checkM_s9.1.2.2.1.1
def z721:=collect 344 x344 ox344 z355 y721 checkM_s9.1.2.2.1.2
def z722:=collect 344 x344 ox344 z367 y722 checkM_s9.1.2.2.2.1
def z723:=collect 344 x344 ox344 z370 y723 checkM_s9.1.2.2.2.2
def z728:=collect 344 x344 ox344 z437 y728 checkM_s9.2.1.1.1.1
def z729:=collect 344 x344 ox344 z438 y729 checkM_s9.2.1.1.1.2
def z732:=collect 344 x344 ox344 z508 y732 checkM_s9.2.1.1.2.1
def z733:=collect 344 x344 ox344 z509 y733 checkM_s9.2.1.1.2.2
def z735:=collect 345 x345 ox345 z375 y735 checkM_s9.2.1.2.1.1
def z736:=collect 345 x345 ox345 z450 y736 checkM_s9.2.1.2.1.2
def z738:=collect 345 x345 ox345 z468 y738 checkM_s9.2.1.2.2.1
def z740:=collect 345 x345 ox345 z476 y740 checkM_s9.2.1.2.2.2
def z741:=collect 345 x345 ox345 z513 y741 checkM_s9.2.2.1.1.1
def z742:=collect 345 x345 ox345 z516 y742 checkM_s9.2.2.1.1.2
def z743:=collect 345 x345 ox345 z520 y743 checkM_s9.2.2.1.2.1
def z746:=collect 346 x346 ox346 z473 y746 checkM_s9.2.2.1.2.2
def z748:=collect 346 x346 ox346 z482 y748 checkM_s9.2.2.2.1.1
def z749:=collect 346 x346 ox346 z486 y749 checkM_s9.2.2.2.1.2
def z750:=collect 346 x346 ox346 z527 y750 checkM_s9.2.2.2.2.1
def z751:=collect 352 x352 ox352 z304 y751 checkM_s9.2.2.2.2.2
def z752:=collect 352 x352 ox352 z305 y752 checkM_s10.1.1.1.1.1
def z753:=collect 352 x352 ox352 z306 y753 checkM_s10.1.1.1.1.2
def z754:=collect 352 x352 ox352 z327 y754 checkM_s10.1.1.1.2.1
def z755:=collect 352 x352 ox352 z352 y755 checkM_s10.1.1.1.2.2
def z756:=collect 352 x352 ox352 z362 y756 checkM_s10.1.1.2.1.1
def z757:=collect 352 x352 ox352 z368 y757 checkM_s10.1.1.2.1.2
def z758:=collect 352 x352 ox352 z373 y758 checkM_s10.1.1.2.2.1
def z761:=collect 352 x352 ox352 z417 y761 checkM_s10.1.1.2.2.2
def z762:=collect 352 x352 ox352 z430 y762 checkM_s10.1.2.1.1.1
def z764:=collect 352 x352 ox352 z454 y764 checkM_s10.1.2.1.1.2
def z765:=collect 352 x352 ox352 z465 y765 checkM_s10.1.2.1.2.1
def z766:=collect 352 x352 ox352 z466 y766 checkM_s10.1.2.1.2.2
def z770:=collect 352 x352 ox352 z508 y770 checkM_s10.1.2.2.1.1
def z771:=collect 352 x352 ox352 z510 y771 checkM_s10.1.2.2.1.2
def z772:=collect 352 x352 ox352 z513 y772 checkM_s10.1.2.2.2.1
def z773:=collect 352 x352 ox352 z518 y773 checkM_s10.1.2.2.2.2
def z774:=collect 353 x353 ox353 z385 y774 checkM_s10.2.1.1.1.1
def z775:=collect 353 x353 ox353 z463 y775 checkM_s10.2.1.1.1.2
def z778:=collect 353 x353 ox353 z485 y778 checkM_s10.2.1.1.2.1
def z779:=collect 353 x353 ox353 z487 y779 checkM_s10.2.1.1.2.2
def z781:=collect 353 x353 ox353 z514 y781 checkM_s10.2.1.2.1.1
def z782:=collect 353 x353 ox353 z517 y782 checkM_s10.2.1.2.1.2
def z783:=collect 353 x353 ox353 z519 y783 checkM_s10.2.1.2.2.1
def z784:=collect 353 x353 ox353 z522 y784 checkM_s10.2.1.2.2.2
def z785:=collect 353 x353 ox353 z523 y785 checkM_s10.2.2.1.1.1
def z786:=collect 353 x353 ox353 z526 y786 checkM_s10.2.2.1.1.2
def z787:=collect 353 x353 ox353 z529 y787 checkM_s10.2.2.1.2.1
def z789:=collect 354 x354 ox354 z524 y789 checkM_s10.2.2.1.2.2
def z790:=collect 354 x354 ox354 z525 y790 checkM_s10.2.2.2.1.1
def z791:=collect 354 x354 ox354 z528 y791 checkM_s10.2.2.2.1.2
def z792:=collect 354 x354 ox354 z535 y792 checkM_s10.2.2.2.2.1
def z793:=collect 355 x355 ox355 z525 y793 checkM_s10.2.2.2.2.2
def z794:=collect 355 x355 ox355 z528 y794 checkM_s11.1.1.1.1.1
def z795:=collect 355 x355 ox355 z535 y795 checkM_s11.1.1.1.1.2
def z796:=collect 392 x392 ox392 z301 y796 checkM_s11.1.1.1.2.1
def z797:=collect 392 x392 ox392 z303 y797 checkM_s11.1.1.1.2.2
def z798:=collect 392 x392 ox392 z326 y798 checkM_s11.1.1.2.1.1
def z799:=collect 392 x392 ox392 z351 y799 checkM_s11.1.1.2.1.2
def z800:=collect 392 x392 ox392 z363 y800 checkM_s11.1.1.2.2.1
def z801:=collect 392 x392 ox392 z472 y801 checkM_s11.1.1.2.2.2
def z802:=collect 392 x392 ox392 z507 y802 checkM_s11.1.2.1.1.1
def z803:=collect 392 x392 ox392 z508 y803 checkM_s11.1.2.1.1.2
def z804:=collect 400 x400 ox400 z331 y804 checkM_s11.1.2.1.2.1
def z805:=collect 400 x400 ox400 z369 y805 checkM_s11.1.2.1.2.2
def z806:=collect 400 x400 ox400 z376 y806 checkM_s11.1.2.2.1.1
def z807:=collect 400 x400 ox400 z425 y807 checkM_s11.1.2.2.1.2
def z808:=collect 400 x400 ox400 z429 y808 checkM_s11.1.2.2.2.1
def z809:=collect 400 x400 ox400 z438 y809 checkM_s11.1.2.2.2.2
def z810:=collect 400 x400 ox400 z466 y810 checkM_s11.2.1.1.1.1
def z811:=collect 401 x401 ox401 z374 y811 checkM_s11.2.1.1.1.2
def z812:=collect 401 x401 ox401 z378 y812 checkM_s11.2.1.1.2.1
def z813:=collect 401 x401 ox401 z454 y813 checkM_s11.2.1.1.2.2
def z814:=collect 401 x401 ox401 z460 y814 checkM_s11.2.1.2.1.1
def z815:=collect 401 x401 ox401 z480 y815 checkM_s11.2.1.2.1.2
def z816:=collect 401 x401 ox401 z483 y816 checkM_s11.2.1.2.2.1
def z817:=collect 401 x401 ox401 z490 y817 checkM_s11.2.1.2.2.2
def z818:=collect 401 x401 ox401 z496 y818 checkM_s11.2.2.1.1.1
def z819:=collect 401 x401 ox401 z497 y819 checkM_s11.2.2.1.1.2
def z820:=collect 401 x401 ox401 z498 y820 checkM_s11.2.2.1.2.1
def z821:=collect 401 x401 ox401 z514 y821 checkM_s11.2.2.1.2.2
def z822:=collect 401 x401 ox401 z517 y822 checkM_s11.2.2.2.1.1
def z823:=collect 401 x401 ox401 z529 y823 checkM_s11.2.2.2.1.2
def z824:=collect 401 x401 ox401 z533 y824 checkM_s11.2.2.2.2.1
def z825:=collect 408 x408 ox408 z361 y825 checkM_s11.2.2.2.2.2
def z827:=collect 408 x408 ox408 z377 y827 checkM_s12.1.1.1.1.1
def z828:=collect 408 x408 ox408 z379 y828 checkM_s12.1.1.1.1.2
def z829:=collect 408 x408 ox408 z384 y829 checkM_s12.1.1.1.2.1
def z830:=collect 408 x408 ox408 z453 y830 checkM_s12.1.1.1.2.2
def z831:=collect 408 x408 ox408 z454 y831 checkM_s12.1.1.2.1.1
def z832:=collect 408 x408 ox408 z455 y832 checkM_s12.1.1.2.1.2
def z833:=collect 408 x408 ox408 z462 y833 checkM_s12.1.1.2.2.1
def z834:=collect 408 x408 ox408 z468 y834 checkM_s12.1.1.2.2.2
def z835:=collect 408 x408 ox408 z513 y835 checkM_s12.1.2.1.1.1
def z836:=collect 409 x409 ox409 z381 y836 checkM_s12.1.2.1.1.2
def z837:=collect 409 x409 ox409 z458 y837 checkM_s12.1.2.1.2.1
def z838:=collect 409 x409 ox409 z463 y838 checkM_s12.1.2.1.2.2
def z839:=collect 409 x409 ox409 z522 y839 checkM_s12.1.2.2.1.1
def z840:=collect 409 x409 ox409 z523 y840 checkM_s12.1.2.2.1.2
def z841:=collect 409 x409 ox409 z529 y841 checkM_s12.1.2.2.2.1
def z842:=collect 409 x409 ox409 z534 y842 checkM_s12.1.2.2.2.2
def z843:=collect 410 x410 ox410 z530 y843 checkM_s12.2.1.1.1.1
def z844:=collect 410 x410 ox410 z532 y844 checkM_s12.2.1.1.1.2
def z845:=collect 416 x416 ox416 z380 y845 checkM_s12.2.1.1.2.1
def z846:=collect 416 x416 ox416 z382 y846 checkM_s12.2.1.1.2.2
def z847:=collect 416 x416 ox416 z484 y847 checkM_s12.2.1.2.1.1
def z848:=collect 416 x416 ox416 z488 y848 checkM_s12.2.1.2.1.2
def z849:=collect 416 x416 ox416 z495 y849 checkM_s12.2.1.2.2.1
def z850:=collect 416 x416 ox416 z514 y850 checkM_s12.2.1.2.2.2
def z851:=collect 416 x416 ox416 z522 y851 checkM_s12.2.2.1.1.1
def z852:=collect 417 x417 ox417 z493 y852 checkM_s12.2.2.1.1.2
def z853:=collect 417 x417 ox417 z499 y853 checkM_s12.2.2.1.2.1
def z854:=collect 417 x417 ox417 z531 y854 checkM_s12.2.2.1.2.2
def z855:=collect 417 x417 ox417 z535 y855 checkM_s12.2.2.2.1.1
def z856:=collect 424 x424 ox424 z457 y856 checkM_s12.2.2.2.1.2
def z857:=collect 424 x424 ox424 z459 y857 checkM_s12.2.2.2.2.1
def z858:=collect 424 x424 ox424 z492 y858 checkM_s12.2.2.2.2.2
def z859:=collect 424 x424 ox424 z494 y859 checkM_s13.1.1.1.1.1
def z860:=collect 424 x424 ox424 z500 y860 checkM_s13.1.1.1.1.2
def z861:=collect 424 x424 ox424 z502 y861 checkM_s13.1.1.1.2.1
def z862:=collect 424 x424 ox424 z515 y862 checkM_s13.1.1.1.2.2
def z863:=collect 424 x424 ox424 z529 y863 checkM_s13.1.1.2.1.1
def z864:=collect 424 x424 ox424 z535 y864 checkM_s13.1.1.2.1.2
def z865:=collect 425 x425 ox425 z501 y865 checkM_s13.1.1.2.2.1
def z866:=collect 425 x425 ox425 z503 y866 checkM_s13.1.1.2.2.2
def z876:=collect 209 x209 ox209 z550 y876 checkM_s13.1.2.1.1.1
def z878:=collect 209 x209 ox209 z554 y878 checkM_s13.1.2.1.1.2
def z880:=collect 209 x209 ox209 z556 y880 checkM_s13.1.2.1.2.1
def z930:=collect 272 x272 ox272 z670 y930 checkM_s13.1.2.1.2.2
def z940:=collect 273 x273 ox273 z587 y940 checkM_s13.1.2.2.1.1
def z943:=collect 273 x273 ox273 z595 y943 checkM_s13.1.2.2.1.2
def z948:=collect 273 x273 ox273 z602 y948 checkM_s13.1.2.2.2.1
def z952:=collect 273 x273 ox273 z616 y952 checkM_s13.1.2.2.2.2
def z962:=collect 273 x273 ox273 z802 y962 checkM_s13.2.1.1.1.1
def z973:=collect 280 x280 ox280 z554 y973 checkM_s13.2.1.1.1.2
def z974:=collect 280 x280 ox280 z556 y974 checkM_s13.2.1.1.2.1
def z985:=collect 280 x280 ox280 z595 y985 checkM_s13.2.1.1.2.2
def z986:=collect 280 x280 ox280 z602 y986 checkM_s13.2.1.2.1.1
def z989:=collect 280 x280 ox280 z671 y989 checkM_s13.2.1.2.1.2
def z992:=collect 280 x280 ox280 z684 y992 checkM_s13.2.1.2.2.1
def z993:=collect 280 x280 ox280 z686 y993 checkM_s13.2.1.2.2.2
def z995:=collect 280 x280 ox280 z695 y995 checkM_s13.2.2.1.1.1
def z996:=collect 280 x280 ox280 z796 y996 checkM_s13.2.2.1.1.2
def z997:=collect 280 x280 ox280 z804 y997 checkM_s13.2.2.1.2.1
def z1015:=collect 281 x281 ox281 z699 y1015 checkM_s13.2.2.1.2.2
def z1018:=collect 281 x281 ox281 z709 y1018 checkM_s13.2.2.2.1.1
def z1019:=collect 281 x281 ox281 z712 y1019 checkM_s13.2.2.2.1.2
def z1021:=collect 281 x281 ox281 z715 y1021 checkM_s13.2.2.2.2.1
def z1026:=collect 281 x281 ox281 z728 y1026 checkM_s13.2.2.2.2.2
def z1028:=collect 281 x281 ox281 z732 y1028 checkM_s14.1.1.1.1.1
def z1029:=collect 281 x281 ox281 z761 y1029 checkM_s14.1.1.1.1.2
def z1030:=collect 281 x281 ox281 z765 y1030 checkM_s14.1.1.1.2.1
def z1032:=collect 281 x281 ox281 z770 y1032 checkM_s14.1.1.1.2.2
def z1045:=collect 282 x282 ox282 z710 y1045 checkM_s14.1.1.2.1.1
def z1046:=collect 282 x282 ox282 z713 y1046 checkM_s14.1.1.2.1.2
def z1047:=collect 282 x282 ox282 z716 y1047 checkM_s14.1.1.2.2.1
def z1049:=collect 282 x282 ox282 z729 y1049 checkM_s14.1.1.2.2.2
def z1051:=collect 282 x282 ox282 z738 y1051 checkM_s14.1.2.1.1.1
def z1052:=collect 282 x282 ox282 z741 y1052 checkM_s14.1.2.1.1.2
def z1053:=collect 282 x282 ox282 z766 y1053 checkM_s14.1.2.1.2.1
def z1054:=collect 282 x282 ox282 z781 y1054 checkM_s14.1.2.1.2.2
def z1055:=collect 282 x282 ox282 z784 y1055 checkM_s14.1.2.2.1.1
def z1056:=collect 282 x282 ox282 z786 y1056 checkM_s14.1.2.2.1.2
def z1057:=collect 282 x282 ox282 z809 y1057 checkM_s14.1.2.2.2.1
def z1058:=collect 282 x282 ox282 z810 y1058 checkM_s14.1.2.2.2.2
def z1059:=collect 282 x282 ox282 z815 y1059 checkM_s14.2.1.1.1.1
def z1060:=collect 282 x282 ox282 z821 y1060 checkM_s14.2.1.1.1.2
def z1062:=collect 282 x282 ox282 z839 y1062 checkM_s14.2.1.1.2.1
def z1063:=collect 282 x282 ox282 z850 y1063 checkM_s14.2.1.1.2.2
def z1064:=collect 282 x282 ox282 z851 y1064 checkM_s14.2.1.2.1.1
def z1104:=collect 336 x336 ox336 z556 y1104 checkM_s14.2.1.2.1.2
def z1109:=collect 336 x336 ox336 z595 y1109 checkM_s14.2.1.2.2.1
def z1110:=collect 336 x336 ox336 z602 y1110 checkM_s14.2.1.2.2.2
def z1118:=collect 336 x336 ox336 z694 y1118 checkM_s14.2.2.1.1.1
def z1119:=collect 336 x336 ox336 z695 y1119 checkM_s14.2.2.1.1.2
def z1120:=collect 336 x336 ox336 z797 y1120 checkM_s14.2.2.1.2.1
def z1121:=collect 336 x336 ox336 z798 y1121 checkM_s14.2.2.1.2.2
def z1127:=collect 337 x337 ox337 z621 y1127 checkM_s14.2.2.2.1.1
def z1131:=collect 337 x337 ox337 z642 y1131 checkM_s14.2.2.2.1.2
def z1132:=collect 337 x337 ox337 z643 y1132 checkM_s14.2.2.2.2.1
def z1133:=collect 337 x337 ox337 z698 y1133 checkM_s14.2.2.2.2.2
def z1135:=collect 337 x337 ox337 z706 y1135 checkM_s15.1.1.1.1.1
def z1137:=collect 337 x337 ox337 z709 y1137 checkM_s15.1.1.1.1.2
def z1138:=collect 337 x337 ox337 z710 y1138 checkM_s15.1.1.1.2.1
def z1140:=collect 337 x337 ox337 z715 y1140 checkM_s15.1.1.1.2.2
def z1141:=collect 337 x337 ox337 z716 y1141 checkM_s15.1.1.2.1.1
def z1142:=collect 337 x337 ox337 z721 y1142 checkM_s15.1.1.2.1.2
def z1143:=collect 337 x337 ox337 z722 y1143 checkM_s15.1.1.2.2.1
def z1145:=collect 337 x337 ox337 z728 y1145 checkM_s15.1.1.2.2.2
def z1146:=collect 337 x337 ox337 z729 y1146 checkM_s15.1.2.1.1.1
def z1147:=collect 337 x337 ox337 z732 y1147 checkM_s15.1.2.1.1.2
def z1148:=collect 337 x337 ox337 z733 y1148 checkM_s15.1.2.1.2.1
def z1149:=collect 337 x337 ox337 z757 y1149 checkM_s15.1.2.1.2.2
def z1150:=collect 337 x337 ox337 z765 y1150 checkM_s15.1.2.2.1.1
def z1151:=collect 337 x337 ox337 z766 y1151 checkM_s15.1.2.2.1.2
def z1152:=collect 337 x337 ox337 z770 y1152 checkM_s15.1.2.2.2.1
def z1153:=collect 337 x337 ox337 z771 y1153 checkM_s15.1.2.2.2.2
def z1154:=collect 337 x337 ox337 z809 y1154 checkM_s15.2.1.1.1.1
def z1155:=collect 337 x337 ox337 z810 y1155 checkM_s15.2.1.1.1.2
def z1171:=collect 344 x344 ox344 z732 y1171 checkM_s15.2.1.1.2.1
def z1172:=collect 344 x344 ox344 z800 y1172 checkM_s15.2.1.1.2.2
def z1173:=collect 344 x344 ox344 z803 y1173 checkM_s15.2.1.2.1.1
def z1174:=collect 344 x344 ox344 z805 y1174 checkM_s15.2.1.2.1.2
def z1175:=collect 344 x344 ox344 z807 y1175 checkM_s15.2.1.2.2.1
def z1176:=collect 344 x344 ox344 z809 y1176 checkM_s15.2.1.2.2.2
def z1185:=collect 345 x345 ox345 z758 y1185 checkM_s15.2.2.1.1.1
def z1188:=collect 345 x345 ox345 z772 y1188 checkM_s15.2.2.1.1.2
def z1189:=collect 345 x345 ox345 z811 y1189 checkM_s15.2.2.1.2.1
def z1192:=collect 346 x346 ox346 z782 y1192 checkM_s15.2.2.1.2.2
def z1193:=collect 346 x346 ox346 z783 y1193 checkM_s15.2.2.2.1.1
def z1194:=collect 346 x346 ox346 z785 y1194 checkM_s15.2.2.2.1.2
def z1195:=collect 346 x346 ox346 z787 y1195 checkM_s15.2.2.2.2.1
def z1196:=collect 346 x346 ox346 z822 y1196 checkM_s15.2.2.2.2.2
def z1197:=collect 346 x346 ox346 z823 y1197 checkM_s16.1.1.1.1.1
def z1198:=collect 346 x346 ox346 z840 y1198 checkM_s16.1.1.1.1.2
def z1199:=collect 346 x346 ox346 z841 y1199 checkM_s16.1.1.1.2.1
def z1201:=collect 352 x352 ox352 z637 y1201 checkM_s16.1.1.1.2.2
def z1204:=collect 352 x352 ox352 z651 y1204 checkM_s16.1.1.2.1.1
def z1217:=collect 352 x352 ox352 z738 y1217 checkM_s16.1.1.2.1.2
def z1218:=collect 352 x352 ox352 z742 y1218 checkM_s16.1.1.2.2.1
def z1219:=collect 352 x352 ox352 z756 y1219 checkM_s16.1.1.2.2.2
def z1225:=collect 352 x352 ox352 z764 y1225 checkM_s16.1.2.1.1.1
def z1226:=collect 352 x352 ox352 z770 y1226 checkM_s16.1.2.1.1.2
def z1227:=collect 352 x352 ox352 z799 y1227 checkM_s16.1.2.1.2.1
def z1228:=collect 352 x352 ox352 z803 y1228 checkM_s16.1.2.1.2.2
def z1229:=collect 352 x352 ox352 z806 y1229 checkM_s16.1.2.2.1.1
def z1230:=collect 352 x352 ox352 z808 y1230 checkM_s16.1.2.2.1.2
def z1231:=collect 352 x352 ox352 z810 y1231 checkM_s16.1.2.2.2.1
def z1232:=collect 352 x352 ox352 z812 y1232 checkM_s16.1.2.2.2.2
def z1233:=collect 352 x352 ox352 z813 y1233 checkM_s16.2.1.1.1.1
def z1234:=collect 352 x352 ox352 z825 y1234 checkM_s16.2.1.1.1.2
def z1235:=collect 352 x352 ox352 z827 y1235 checkM_s16.2.1.1.2.1
def z1236:=collect 352 x352 ox352 z830 y1236 checkM_s16.2.1.1.2.2
def z1237:=collect 352 x352 ox352 z834 y1237 checkM_s16.2.1.2.1.1
def z1238:=collect 352 x352 ox352 z836 y1238 checkM_s16.2.1.2.1.2
def z1239:=collect 352 x352 ox352 z837 y1239 checkM_s16.2.1.2.2.1
def z1240:=collect 353 x353 ox353 z654 y1240 checkM_s16.2.1.2.2.2
def z1241:=collect 353 x353 ox353 z655 y1241 checkM_s16.2.2.1.1.1
def z1242:=collect 353 x353 ox353 z748 y1242 checkM_s16.2.2.1.1.2
def z1243:=collect 353 x353 ox353 z775 y1243 checkM_s16.2.2.1.2.1
def z1245:=collect 353 x353 ox353 z778 y1245 checkM_s16.2.2.1.2.2
def z1246:=collect 353 x353 ox353 z779 y1246 checkM_s16.2.2.2.1.1
def z1248:=collect 353 x353 ox353 z784 y1248 checkM_s16.2.2.2.1.2
def z1249:=collect 353 x353 ox353 z785 y1249 checkM_s16.2.2.2.2.1
def z1250:=collect 353 x353 ox353 z786 y1250 checkM_s16.2.2.2.2.2
def z1251:=collect 353 x353 ox353 z787 y1251 checkM_s17.1.1.1.1.1
def z1252:=collect 353 x353 ox353 z821 y1252 checkM_s17.1.1.1.1.2
def z1253:=collect 353 x353 ox353 z822 y1253 checkM_s17.1.1.1.2.1
def z1254:=collect 353 x353 ox353 z823 y1254 checkM_s17.1.1.1.2.2
def z1255:=collect 353 x353 ox353 z824 y1255 checkM_s17.1.1.2.1.1
def z1256:=collect 353 x353 ox353 z839 y1256 checkM_s17.1.1.2.1.2
def z1257:=collect 353 x353 ox353 z840 y1257 checkM_s17.1.1.2.2.1
def z1258:=collect 353 x353 ox353 z841 y1258 checkM_s17.1.1.2.2.2
def z1259:=collect 353 x353 ox353 z842 y1259 checkM_s17.1.2.1.1.1
def z1260:=collect 353 x353 ox353 z850 y1260 checkM_s17.1.2.1.1.2
def z1261:=collect 353 x353 ox353 z851 y1261 checkM_s17.1.2.1.2.1
def z1263:=collect 354 x354 ox354 z790 y1263 checkM_s17.1.2.1.2.2
def z1264:=collect 354 x354 ox354 z791 y1264 checkM_s17.1.2.2.1.1
def z1265:=collect 354 x354 ox354 z792 y1265 checkM_s17.1.2.2.1.2
def z1266:=collect 354 x354 ox354 z843 y1266 checkM_s17.1.2.2.2.1
def z1267:=collect 354 x354 ox354 z864 y1267 checkM_s17.1.2.2.2.2
def z1268:=collect 355 x355 ox355 z793 y1268 checkM_s17.2.1.1.1.1
def z1269:=collect 355 x355 ox355 z794 y1269 checkM_s17.2.1.1.1.2
def z1270:=collect 355 x355 ox355 z795 y1270 checkM_s17.2.1.1.2.1
def z1273:=collect 392 x392 ox392 z600 y1273 checkM_s17.2.1.1.2.2
def z1274:=collect 392 x392 ox392 z615 y1274 checkM_s17.2.1.2.1.1
def z1275:=collect 392 x392 ox392 z616 y1275 checkM_s17.2.1.2.1.2
def z1276:=collect 392 x392 ox392 z751 y1276 checkM_s17.2.1.2.2.1
def z1277:=collect 392 x392 ox392 z801 y1277 checkM_s17.2.1.2.2.2
def z1279:=collect 400 x400 ox400 z601 y1279 checkM_s17.2.2.1.1.1
def z1281:=collect 400 x400 ox400 z635 y1281 checkM_s17.2.2.1.1.2
def z1282:=collect 400 x400 ox400 z740 y1282 checkM_s17.2.2.1.2.1
def z1283:=collect 400 x400 ox400 z752 y1283 checkM_s17.2.2.1.2.2
def z1284:=collect 400 x400 ox400 z755 y1284 checkM_s17.2.2.2.1.1
def z1285:=collect 401 x401 ox401 z656 y1285 checkM_s17.2.2.2.1.2
def z1286:=collect 401 x401 ox401 z720 y1286 checkM_s17.2.2.2.2.1
def z1287:=collect 401 x401 ox401 z723 y1287 checkM_s17.2.2.2.2.2
def z1288:=collect 401 x401 ox401 z741 y1288 checkM_s18.1.1.1.1.1
def z1289:=collect 401 x401 ox401 z746 y1289 checkM_s18.1.1.1.1.2
def z1290:=collect 401 x401 ox401 z750 y1290 checkM_s18.1.1.1.2.1
def z1291:=collect 401 x401 ox401 z813 y1291 checkM_s18.1.1.1.2.2
def z1292:=collect 401 x401 ox401 z814 y1292 checkM_s18.1.1.2.1.1
def z1293:=collect 401 x401 ox401 z823 y1293 checkM_s18.1.1.2.1.2
def z1294:=collect 401 x401 ox401 z828 y1294 checkM_s18.1.1.2.2.1
def z1295:=collect 401 x401 ox401 z832 y1295 checkM_s18.1.1.2.2.2
def z1296:=collect 401 x401 ox401 z833 y1296 checkM_s18.1.2.1.1.1
def z1297:=collect 401 x401 ox401 z835 y1297 checkM_s18.1.2.1.1.2
def z1298:=collect 401 x401 ox401 z845 y1298 checkM_s18.1.2.1.2.1
def z1299:=collect 401 x401 ox401 z847 y1299 checkM_s18.1.2.1.2.2
def z1300:=collect 401 x401 ox401 z850 y1300 checkM_s18.1.2.2.1.1
def z1301:=collect 401 x401 ox401 z856 y1301 checkM_s18.1.2.2.1.2
def z1302:=collect 401 x401 ox401 z863 y1302 checkM_s18.1.2.2.2.1
def z1303:=collect 408 x408 ox408 z651 y1303 checkM_s18.1.2.2.2.2
def z1304:=collect 408 x408 ox408 z656 y1304 checkM_s18.2.1.1.1.1
def z1305:=collect 408 x408 ox408 z735 y1305 checkM_s18.2.1.1.1.2
def z1306:=collect 408 x408 ox408 z736 y1306 checkM_s18.2.1.1.2.1
def z1307:=collect 408 x408 ox408 z738 y1307 checkM_s18.2.1.1.2.2
def z1308:=collect 408 x408 ox408 z741 y1308 checkM_s18.2.1.2.1.1
def z1309:=collect 408 x408 ox408 z753 y1309 checkM_s18.2.1.2.1.2
def z1310:=collect 408 x408 ox408 z754 y1310 checkM_s18.2.1.2.2.1
def z1311:=collect 408 x408 ox408 z762 y1311 checkM_s18.2.1.2.2.2
def z1312:=collect 408 x408 ox408 z764 y1312 checkM_s18.2.2.1.1.1
def z1313:=collect 408 x408 ox408 z772 y1313 checkM_s18.2.2.1.1.2
def z1314:=collect 408 x408 ox408 z773 y1314 checkM_s18.2.2.1.2.1
def z1315:=collect 408 x408 ox408 z813 y1315 checkM_s18.2.2.1.2.2
def z1316:=collect 408 x408 ox408 z816 y1316 checkM_s18.2.2.2.1.1
def z1317:=collect 408 x408 ox408 z817 y1317 checkM_s18.2.2.2.1.2
def z1318:=collect 408 x408 ox408 z818 y1318 checkM_s18.2.2.2.2.1
def z1319:=collect 408 x408 ox408 z825 y1319 checkM_s18.2.2.2.2.2
def z1321:=collect 408 x408 ox408 z829 y1321 checkM_s19.1.1.1.1.1
def z1322:=collect 408 x408 ox408 z831 y1322 checkM_s19.1.1.1.1.2
def z1323:=collect 408 x408 ox408 z833 y1323 checkM_s19.1.1.1.2.1
def z1324:=collect 408 x408 ox408 z834 y1324 checkM_s19.1.1.1.2.2
def z1325:=collect 408 x408 ox408 z835 y1325 checkM_s19.1.1.2.1.1
def z1327:=collect 409 x409 ox409 z749 y1327 checkM_s19.1.1.2.1.2
def z1328:=collect 409 x409 ox409 z774 y1328 checkM_s19.1.1.2.2.1
def z1329:=collect 409 x409 ox409 z841 y1329 checkM_s19.1.1.2.2.2
def z1330:=collect 409 x409 ox409 z846 y1330 checkM_s19.1.2.1.1.1
def z1331:=collect 409 x409 ox409 z848 y1331 checkM_s19.1.2.1.1.2
def z1332:=collect 409 x409 ox409 z851 y1332 checkM_s19.1.2.1.2.1
def z1333:=collect 409 x409 ox409 z857 y1333 checkM_s19.1.2.1.2.2
def z1334:=collect 409 x409 ox409 z858 y1334 checkM_s19.1.2.2.1.1
def z1335:=collect 409 x409 ox409 z863 y1335 checkM_s19.1.2.2.1.2
def z1336:=collect 410 x410 ox410 z791 y1336 checkM_s19.1.2.2.2.1
def z1337:=collect 410 x410 ox410 z792 y1337 checkM_s19.1.2.2.2.2
def z1338:=collect 410 x410 ox410 z794 y1338 checkM_s19.2.1.1.1.1
def z1339:=collect 410 x410 ox410 z795 y1339 checkM_s19.2.1.1.1.2
def z1340:=collect 410 x410 ox410 z849 y1340 checkM_s19.2.1.1.2.1
def z1341:=collect 410 x410 ox410 z852 y1341 checkM_s19.2.1.1.2.2
def z1342:=collect 410 x410 ox410 z853 y1342 checkM_s19.2.1.2.1.1
def z1343:=collect 410 x410 ox410 z855 y1343 checkM_s19.2.1.2.1.2
def z1344:=collect 410 x410 ox410 z860 y1344 checkM_s19.2.1.2.2.1
def z1345:=collect 410 x410 ox410 z865 y1345 checkM_s19.2.1.2.2.2
def z1346:=collect 416 x416 ox416 z743 y1346 checkM_s19.2.2.1.1.1
def z1349:=collect 416 x416 ox416 z789 y1349 checkM_s19.2.2.1.1.2
def z1350:=collect 416 x416 ox416 z819 y1350 checkM_s19.2.2.1.2.1
def z1351:=collect 416 x416 ox416 z838 y1351 checkM_s19.2.2.1.2.2
def z1352:=collect 417 x417 ox417 z791 y1352 checkM_s19.2.2.2.1.1
def z1353:=collect 417 x417 ox417 z792 y1353 checkM_s19.2.2.2.1.2
def z1354:=collect 417 x417 ox417 z795 y1354 checkM_s19.2.2.2.2.1
def z1355:=collect 417 x417 ox417 z854 y1355 checkM_s19.2.2.2.2.2
def z1356:=collect 417 x417 ox417 z855 y1356 checkM_s20.1.1.1
def z1357:=collect 417 x417 ox417 z859 y1357 checkM_s20.1.1.2
def z1358:=collect 417 x417 ox417 z861 y1358 checkM_s20.1.2.1
def z1359:=collect 418 x418 ox418 z866 y1359 checkM_s20.1.2.2
def z1360:=collect 424 x424 ox424 z820 y1360 checkM_s20.2.1.1
def z1361:=collect 424 x424 ox424 z843 y1361 checkM_s20.2.1.2
def z1362:=collect 424 x424 ox424 z844 y1362 checkM_s20.2.2.1
def z1363:=collect 424 x424 ox424 z862 y1363 checkM_s20.2.2.2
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
def mov2 : Move := ⟨[4,0,2,1,3,5],[1,3,2,4,0,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov3 : Move := ⟨[4,1,2,0,3,5],[3,1,2,4,0,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov13 : Move := ⟨[2,4,0,3,1,5],[2,4,0,3,1,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov19 : Move := ⟨[2,4,0,1,5,3],[2,3,0,5,1,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov24 : Move := ⟨[2,4,0,1,3,5],[2,3,0,4,1,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov32 : Move := ⟨[0,1,4,2,3,5],[0,1,3,4,2,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov33 : Move := ⟨[2,0,4,1,3,5],[1,3,0,4,2,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov35 : Move := ⟨[4,2,0,1,3,5],[2,3,1,4,0,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov56 : Move := ⟨[3,1,4,0,2,5],[3,1,4,0,2,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov57 : Move := ⟨[0,4,2,1,3,5],[0,3,2,4,1,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov58 : Move := ⟨[0,2,4,1,3,5],[0,3,1,4,2,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov97 : Move := ⟨[4,2,0,5,1,3],[2,4,1,5,0,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov105 : Move := ⟨[0,1,2,3,4,5],[0,1,2,3,4,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov106 : Move := ⟨[0,1,3,2,4,5],[0,1,3,2,4,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov107 : Move := ⟨[1,0,3,2,4,5],[1,0,3,2,4,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov108 : Move := ⟨[1,0,4,2,3,5],[1,0,3,4,2,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov109 : Move := ⟨[0,3,4,1,2,5],[0,3,4,1,2,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov110 : Move := ⟨[2,0,3,1,4,5],[1,3,0,2,4,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov111 : Move := ⟨[1,2,4,0,3,5],[3,0,1,4,2,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov112 : Move := ⟨[2,3,4,0,1,5],[3,4,0,1,2,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov113 : Move := ⟨[3,4,0,2,1,5],[2,4,3,0,1,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov114 : Move := ⟨[4,2,0,3,1,5],[2,4,1,3,0,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov115 : Move := ⟨[2,0,4,3,1,5],[1,4,0,3,2,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov116 : Move := ⟨[1,2,0,4,3,5],[2,0,1,4,3,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov117 : Move := ⟨[2,3,0,4,1,5],[2,4,0,1,3,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov118 : Move := ⟨[2,0,3,4,1,5],[1,4,0,2,3,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov119 : Move := ⟨[0,2,4,5,1,3],[0,4,1,5,2,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov120 : Move := ⟨[4,0,2,5,1,3],[1,4,2,5,0,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov121 : Move := ⟨[1,3,4,0,2,5],[3,0,4,1,2,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov122 : Move := ⟨[1,2,3,4,0,5],[4,0,1,2,3,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov123 : Move := ⟨[3,4,2,1,0,5],[4,3,2,0,1,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov124 : Move := ⟨[4,3,2,0,1,5],[3,4,2,1,0,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov125 : Move := ⟨[3,4,2,0,1,5],[3,4,2,0,1,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov126 : Move := ⟨[0,4,2,5,1,3],[0,4,2,5,1,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov127 : Move := ⟨[0,4,3,1,2,5],[0,3,4,2,1,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov128 : Move := ⟨[3,0,4,1,2,5],[1,3,4,0,2,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov129 : Move := ⟨[4,0,3,1,2,5],[1,3,4,2,0,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov130 : Move := ⟨[1,4,3,0,2,5],[3,0,4,2,1,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov131 : Move := ⟨[2,4,3,0,1,5],[3,4,0,2,1,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov132 : Move := ⟨[4,1,3,0,2,5],[3,1,4,2,0,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov133 : Move := ⟨[0,2,4,3,1,5],[0,4,1,3,2,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov134 : Move := ⟨[3,1,0,4,2,5],[2,1,4,0,3,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov135 : Move := ⟨[4,1,0,3,2,5],[2,1,4,3,0,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov136 : Move := ⟨[0,2,1,4,3,5],[0,2,1,4,3,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov137 : Move := ⟨[2,0,1,4,3,5],[1,2,0,4,3,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov138 : Move := ⟨[2,4,0,5,1,3],[2,4,0,5,1,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov139 : Move := ⟨[3,1,4,2,0,5],[4,1,3,0,2,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def viable : Index := (.two (.two (.two (.two (.two (.two (.two (.two (.one (.good z1359 mov24)) (.one (.good z1146 mov121))) (.two (.one (.good z1296 mov13)) (.one (.good z1279 mov120)))) (.two (.two (.one (.good z1343 mov58)) (.one (.good z1201 mov2))) (.one (.good z1232 mov35)))) (.two (.two (.two (.one (.good z1341 mov24)) (.one (.good z1312 mov114))) (.two (.one (.good z1062 mov109)) (.one (.good z1309 mov35)))) (.two (.two (.one (.good z1194 mov58)) (.one (.good z1171 mov112))) (.one (.good z1260 mov130))))) (.two (.two (.two (.two (.one (.good z1360 mov35)) (.one (.good z1231 mov131))) (.two (.one (.good z1240 mov118)) (.one (.good z1121 mov24)))) (.two (.two (.one (.good z1243 mov117)) (.one (.good z1029 mov57))) (.one (.good z1149 mov24)))) (.two (.two (.two (.one (.good z1349 mov2)) (.one (.good z1322 mov113))) (.two (.one (.good z1304 mov129)) (.one (.good z1120 mov24)))) (.two (.two (.one (.good z1254 mov121)) (.one (.good z1314 mov114))) (.one (.good z1288 mov56)))))) (.two (.two (.two (.two (.two (.one (.good z1344 mov24)) (.one (.good z1135 mov122))) (.two (.one (.good z1325 mov125)) (.one (.good z940 mov105)))) (.two (.two (.one (.good z1323 mov113)) (.one (.good z1018 mov58))) (.one (.good z1045 mov58)))) (.two (.two (.two (.one (.good z1264 mov106)) (.one (.good z1291 mov116))) (.two (.one (.good z1189 mov24)) (.one (.good z996 mov24)))) (.two (.two (.one (.good z1239 mov35)) (.one (.good z1150 mov121))) (.one (.good z1250 mov111))))) (.two (.two (.two (.two (.one (.good z1339 mov108)) (.one (.good z1299 mov13))) (.two (.one (.good z1060 mov109)) (.one (.good z1110 mov33)))) (.two (.two (.one (.good z1195 mov58)) (.one (.good z1227 mov24))) (.one (.good z1229 mov24)))) (.two (.two (.two (.one (.good z1361 mov56)) (.one (.good z1284 mov35))) (.two (.one (.good z1303 mov129)) (.one (.good z1274 mov56)))) (.two (.two (.one (.good z1251 mov111)) (.one (.good z1230 mov13))) (.one (.good z1188 mov130))))))) (.two (.two (.two (.two (.two (.two (.one (.good z1342 mov24)) (.one (.good z1176 mov131))) (.two (.one (.good z1277 mov123)) (.one (.good z997 mov13)))) (.two (.two (.one (.good z1335 mov112)) (.one (.good z1127 mov137))) (.one (.good z1131 mov118)))) (.two (.two (.two (.one (.good z1266 mov58)) (.one (.good z1225 mov117))) (.two (.one (.good z1330 mov24)) (.one (.good z992 mov24)))) (.two (.two (.one (.good z1199 mov109)) (.one (.good z1137 mov111))) (.one (.good z1245 mov122))))) (.two (.two (.two (.two (.one (.good z1350 mov35)) (.one (.good z1316 mov114))) (.two (.one (.good z1054 mov58)) (.one (.good z986 mov108)))) (.two (.two (.one (.good z1193 mov119)) (.one (.good z1030 mov109))) (.one (.good z1053 mov109)))) (.two (.two (.two (.one (.good z1336 mov107)) (.one (.good z1173 mov112))) (.two (.one (.good z1051 mov58)) (.one (.good z973 mov107)))) (.two (.two (.one (.good z1249 mov111)) (.one (.good z1175 mov13))) (.one (.good z1297 mov131)))))) (.two (.two (.two (.two (.two (.one (.good z1270 mov32)) (.one (.good z1151 mov121))) (.two (.one (.good z1321 mov113)) (.one (.good z943 mov106)))) (.two (.two (.one (.good z1290 mov115)) (.one (.good z1026 mov109))) (.one (.good z1049 mov109)))) (.two (.two (.two (.one (.good z1357 mov24)) (.one (.good z1236 mov13))) (.two (.one (.good z1305 mov35)) (.one (.good z878 mov106)))) (.two (.two (.one (.good z1289 mov33)) (.one (.good z1234 mov13))) (.one (.good z1261 mov130))))) (.two (.two (.two (.two (.one (.good z1354 mov33)) (.one (.good z1233 mov134))) (.two (.one (.good z1328 mov97)) (.one (.good z1118 mov111)))) (.two (.two (.one (.good z1197 mov109)) (.one (.good z1145 mov121))) (.one (.good z1174 mov24)))) (.two (.two (.two (.one (.good z1353 mov33)) (.one (.good z1219 mov117))) (.two (.one (.good z1287 mov19)) (.one (.good z995 mov58)))) (.two (.two (.one (.good z1258 mov121)) (.one (.good z962 mov109))) (.one (.good z1307 mov132)))))))) (.two (.two (.two (.two (.two (.two (.two (.one (.good z1345 mov24)) (.one (.good z1154 mov130))) (.two (.one (.good z1363 mov123)) (.one (.good z1273 mov120)))) (.two (.two (.one (.good z1356 mov111)) (.one (.good z1015 mov136))) (.one (.good z1132 mov118)))) (.two (.two (.two (.one (.good z1263 mov105)) (.one (.good z1282 mov120))) (.two (.one (.good z1064 mov127)) (.one (.good z1276 mov35)))) (.two (.two (.one (.good z1198 mov109)) (.one (.good z1133 mov116))) (.one (.good z1300 mov131))))) (.two (.two (.two (.two (.one (.good z1318 mov35)) (.one (.good z1331 mov13))) (.two (.one (.good z1059 mov126)) (.one (.good z985 mov107)))) (.two (.two (.one (.good z1242 mov118)) (.one (.good z1019 mov58))) (.one (.good z1046 mov58)))) (.two (.two (.two (.one (.good z1317 mov35)) (.one (.good z1228 mov112))) (.two (.one (.good z1185 mov24)) (.one (.good z930 mov24)))) (.two (.two (.one (.good z1293 mov112)) (.one (.good z1311 mov114))) (.one (.good z1308 mov132)))))) (.two (.two (.two (.two (.two (.one (.good z1269 mov106)) (.one (.good z1141 mov111))) (.two (.one (.good z1324 mov125)) (.one (.good z952 mov133)))) (.two (.two (.one (.good z1351 mov114)) (.one (.good z1021 mov58))) (.one (.good z1047 mov58)))) (.two (.two (.two (.one (.good z1265 mov32)) (.one (.good z1295 mov13))) (.two (.one (.good z1052 mov58)) (.one (.good z989 mov24)))) (.two (.two (.one (.good z1301 mov24)) (.one (.good z1152 mov121))) (.one (.good z1256 mov121))))) (.two (.two (.two (.two (.one (.good z1362 mov56)) (.one (.good z1259 mov133))) (.two (.one (.good z1063 mov127)) (.one (.good z1109 mov110)))) (.two (.two (.one (.good z1196 mov109)) (.one (.good z1172 mov138))) (.one (.good z1235 mov24)))) (.two (.two (.two (.one (.good z1352 mov110)) (.one (.good z1281 mov120))) (.two (.one (.good z1294 mov24)) (.one (.good z1104 mov33)))) (.two (.two (.one (.good z1257 mov121)) (.one (.good z1153 mov119))) (.one (.good z1217 mov56))))))) (.two (.two (.two (.two (.two (.two (.one (.good z1268 mov105)) (.one (.good z1138 mov111))) (.two (.one (.good z1313 mov124)) (.one (.good z993 mov13)))) (.two (.two (.one (.good z1302 mov112)) (.one (.good z1142 mov13))) (.one (.good z1143 mov24)))) (.two (.two (.two (.one (.good z1340 mov13)) (.one (.good z1346 mov120))) (.two (.one (.good z1238 mov35)) (.one (.good z876 mov105)))) (.two (.two (.one (.good z1333 mov24)) (.one (.good z1140 mov111))) (.one (.good z1248 mov111))))) (.two (.two (.two (.two (.one (.good z1338 mov107)) (.one (.good z1255 mov133))) (.two (.one (.good z1056 mov58)) (.one (.good z1275 mov139)))) (.two (.two (.one (.good z1192 mov58)) (.one (.good z1032 mov109))) (.one (.good z1058 mov127)))) (.two (.two (.two (.one (.good z1337 mov108)) (.one (.good z1319 mov113))) (.two (.one (.good z1204 mov128)) (.one (.good z974 mov108)))) (.two (.two (.one (.good z1246 mov122)) (.one (.good z1148 mov119))) (.one (.good z1306 mov3)))))) (.two (.two (.two (.two (.two (.one (.good z1358 mov24)) (.one (.good z1155 mov130))) (.two (.one (.good z1241 mov118)) (.one (.good z948 mov32)))) (.two (.two (.one (.good z1292 mov116)) (.one (.good z1028 mov109))) (.one (.good z1057 mov127)))) (.two (.two (.two (.one (.good z1334 mov24)) (.one (.good z1218 mov2))) (.two (.one (.good z1285 mov128)) (.one (.good z880 mov32)))) (.two (.two (.one (.good z1253 mov121)) (.one (.good z1226 mov112))) (.one (.good z1332 mov131))))) (.two (.two (.two (.two (.one (.good z1267 mov109)) (.one (.good z1315 mov135))) (.two (.one (.good z1055 mov58)) (.one (.good z1283 mov35)))) (.two (.two (.one (.good z1327 mov120)) (.one (.good z1147 mov121))) (.one (.good z1252 mov121)))) (.two (.two (.two (.one (.good z1355 mov111)) (.one (.good z1286 mov19))) (.two (.one (.good z1298 mov24)) (.one (.good z1119 mov111)))) (.two (.two (.one (.good z1329 mov112)) (.one (.good z1310 mov35))) (.one (.good z1237 mov131)))))))))
open J.Cut.Projected.Batch3
open DiffWalk.Orbit.Batch3 (candidates)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def approve6 (g : Index) (w k : Nat) : Bool :=
  if k%8192 < 1024 then (g.atN (k%8192)).check w 0 else false
theorem slot6 {g : Index} {w k : Nat} (a : approve6 g w k = true) : Fills (supply g w k) [w] := by
  unfold approve6 at a; unfold supply; split at a
  next h => rw [if_pos h]; exact Entry.correct _ a
  next => contradiction
def accept6 (g : Index) : List Nat → Nat → Bool
  | [], _ => true
  | w::ws, k => reuse (fun i => reuse (fun j => approve6 g j i) w && accept6 g ws (i >>> 13)) k
theorem feed6 {g : Index} {S C : List Nat} {k : Nat}
    (h : accept6 g S k = true) (z : ∀ n ∈ output g S k, n ∈ C) : Fills C S := by
  induction S generalizing k with
  | nil => intro x hx; contradiction
  | cons w ws ih =>
    rw [accept6,reuse_eq,reuse_eq,Bool.and_eq_true] at h
    rw [output,reuse_eq,reuse_eq] at z
    have first : Fills C [w] := by
      intro v hv a y c d e f ha hb hc hd he hf p q
      exact z _ (List.mem_append.mpr (.inl (slot6 h.1 v hv a y c d e f ha hb hc hd he hf p q)))
    exact merge first (ih h.2 fun n hn => z n (List.mem_append.mpr (.inr hn)))
theorem fi6 {S : List Nat} (x : Nat) (K : List Nat)
    (h : (accept6 viable S x &&
      inside DiffWalk.Orbit.Batch3.groups (output viable S x) K) = true) : Fills candidates S := by
  rw [Bool.and_eq_true] at h
  exact feed6 h.1 (isIn h.2)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_129 : Fills candidates l6chunk129p6 := fi6 13512448283779072 [0,2,1,4,3,5,8,9,6,10,7,11,13,14,12,17,15,16] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_130 : Fills candidates l6chunk130p6 := fi6 77278247161438963600223293862940205596176279480509821010387474857112562856685455932424562684531497113238916446627554244767259053447325100144605063642219627517567695097607470640823978817062241041748635013719717127272437112309290270386191383826877513884557358070992722069544765856840167630748301489414568601050241852088344084207177336896396442505724487103694991243748518691346201260708618243 [20,21,18,22,19,23,26,27,24,28,25,29,32,33,30,34,31,35,36,65,64,67,66,68,69,71,70,72,73,75,74,76,77,79,78,80,83,84,81,85,82,86,89,90,87,91,88,92,94,95,93,96,97,98,101,99,100,103,102,104,107,105,106,109,108,110,113,111,112,115,114,116,118,128,117,129,130,131,132,134,133,136,135,137,140,141,138,139,144,145,142,143,148,149,146,147,152,150,151,154,153,155,156,158,157,160,159,161,164,162,163,166,165,167] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_131 : Fills candidates l6chunk131p6 := fi6 178538647390468539145868094031939231439372737971388958740362652460139070445560829092854315852586476917875565557225580387879598913779064038137476863723026720003665201823997535395076590483809524082241259807684333859657579104319484724809539087296289661170653512035982759371614199083420869648311688552058188326796160785732899302784916428194564217285554206871461254643218914960540594290414567453 [168,170,169,172,171,173,176,175,174,177,180,179,178,181,182,192,193,194,195,196,197,198,200,199,201,202,203,204,205,206,207,208,211,212,210,209,213,214,218,215,219,217,216,220,221,222,223,224,225,226,227,228,229,231,230,233,232,234,236,235,237,238,241,242,239,243,240,244,246,245,256,257,258,259,260,261,264,263,262,265,267,266,268,269,270,271,274,273,272,275,276,277,278,279,280,281,282,283,285,284,287,286,289,288,291,290,293,292,296,295,294,297,299,298,301,300] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_132 : Fills candidates l6chunk132p6 := fi6 271805104999698749193312763801552461151399671781991913254913393059337491871111454821666662000197546061160216697903998292515931492027543645146816827986305245894553356935883116540995844752341712284914693615355218459613573289668106623729428807441380410188882921578647878317628709156854536091568960797941417132060228539823135576526223430068422336040271316177581363157017351932893230716737323075 [303,302,305,304,307,306,310,309,308,320,321,322,323,324,327,328,325,326,329,330,331,333,332,336,334,335,337,338,339,340,341,343,342,345,344,346,347,348,349,350,352,353,351,355,356,354,358,357,360,359,362,361,364,363,366,365,368,367,370,369,372,371,374,373,384,386,385,388,387,389,391,390,393,392,395,394,397,396,399,398,401,400,403,402,405,404,407,406,409,408,411,410,413,412,415,414,417,416,419,418,421,420,423,422,425,426,424,429,427,428,431,430,433,432,436,437,434,438,435,448,451,449,450,453,452,454,455,456,457,458,460,461,459,464,462,463,467,468,465,469,466,470,471,472,473,474] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_133 : Fills candidates l6chunk133p6 := fi6 370400748862483738146408286348828903347575236284352899928769864473720813721772304621165243922146534113983526886602663285573253442213918514281621651846850465888486239484220033162006855492817498895025583629110136058625353242493442148258982741871088154613799264431469570224722969561400829991457560219619093730308395201047359552422591016776583720011481716836243435578348971155888911052507504743 [477,478,475,479,480,476,481,483,482,486,485,484,488,489,487,491,492,490,493,494,496,495,498,497,500,499,502,501,513,512,515,514,517,516,519,518,521,520,523,522,525,524,527,526,529,528,531,530,533,532,535,534,536,537,538,539,541,540,543,542,545,544,547,546,549,548,551,550,553,552,555,554,557,556,559,558,561,560,563,562,565,564,576,566,578,577,580,579,581,582,584,585,583,586,587,588,589,590,591,592,593,595,594,597,596,598] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_134 : Fills candidates l6chunk134p6 := fi6 492979521338059736163449310714715040904547146255712438153895285150847506794146245681011201683734813553477603342512810969334481737078278030744819129018898551873887509524102230807850485835460797727289650829050994232003391402670989981516314563838859962626739503133823351660306952878038616820294400740822248423357357284653186226701145090289323093477860988739967421790381136980732571995685888140 [600,601,599,602,603,604,605,607,606,609,608,610,612,613,611,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,630,629,640,641,642,643,644,645,646,647,649,648,650,651,653,654,652,655,656,657,658,661,660,659,663,662,665,664,666,667,668,669,670,671,672,673,675,677,676,674,679,681,680,678,682,683,684,685,686,687,688,689,690,691,692,693,694,704,706,705,707,708,709,710,712,711,713,714,716,715,717,718,720,721,719,722,723,724,727,725,726,729,728,730,732,731,733,734,736,735,737,738,741,742,739,743,744,740,746,747,748,745,749,750,752,751,753,754,756,758,757,755,769,768,770,771,773,775,774,772,776,777,778,779,780,781,782,783] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_135 : Fills candidates l6chunk135p6 := fi6 583581223256075787713820595720951877898829524995620524907223579384621435238614744361742595074503957031115243149227778143312276676949049794167546735518768596611275854063021415100433556776199005242850166264004073965757570402584480310295770010861702102815008259178473439679322125855302876686713742536172091458357604713091752346478870297574892376626309137631335535652809390891279895699020791994 [784,787,786,785,789,788,790,793,792,791,795,794,798,799,797,796,800,801,802,805,804,803,807,806,810,811,809,808,812,813,814,815,816,817,820,821,819,818,833,834,832,822,835,838,837,836,840,839,841,844,843,842,846,845,848,849,847,851,852,850,854,855,853,857,858,856,860,861,859,863,864,862,866,867,865,869,870,868,872,873,871,875,876,874,878,879,877,881,882,880,884,885,883,896,897,886,899,900,898,902,903,901,904,906,905,907,908,910,909,911,912,914,913,915,916,918,917,921,920,919,924,925,922,926,927,923,930,931,928,932,933,929,936,937,934,938,939,935,942,943,940,944,945,941,947,948,946,950,960,949,962,963,961,965,966,964] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled6_136 : Fills candidates l6chunk136p6 := fi6 50439039723005396102156375766112497732968874611671538963572687825344841605339 [969,970,967,971,972,968,975,976,973,977,978,974] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem layerDone6 : Fills DiffWalk.Orbit.Batch3.candidates layer6 := by
  unfold layer6
  refine joinGroups filled6_129 ?_
  refine joinGroups filled6_130 ?_
  refine joinGroups filled6_131 ?_
  refine joinGroups filled6_132 ?_
  refine joinGroups filled6_133 ?_
  refine joinGroups filled6_134 ?_
  refine joinGroups filled6_135 ?_
  refine joinGroups filled6_136 ?_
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
def q00 := u2 7 48
def q01 := u2 1 48
def q02 := u3 1 23 40
def q03 := u3 7 17 40
def q04 := u2 21 46
def q05 := u2 3 46
def q06 := u2 21 34
def q07 := u2 3 34
def q08 := u2 17 32
def q09 := u2 23 32
def q0A := u2 15 48
def q0B := u2 9 48
def q0C := u2 17 33
def q0D := u2 14 48
def q0E := u2 2 48
def q0F := u2 23 33
def q0G := u2 17 39
def q0H := u2 23 39
def q0I := u3 10 14 34
def q0J := u3 10 14 46
def q0K := u4 3 9 14 22
def q0L := u4 2 10 15 21
def q0M := u2 1 47
def q0N := u2 1 41
def q0O := u3 7 23 40
def q0P := u3 1 17 40
def q0Q := u2 7 41
def q0R := u2 7 47
def q0S := u4 2 7 17 22
def q0T := u4 1 10 14 23
def q0U := u4 3 7 15 23
def q0V := u4 1 9 17 21
def q0W := u2 10 46
def q0X := u2 22 46
def q0Y := u3 1 17 39
def q0Z := u3 2 22 34
def q0a := u2 10 34
def q0b := u2 22 34
def q0c := u3 2 22 46
def q0d := u3 1 17 33
def q0e := u3 7 23 39
def q0f := u3 2 10 32
def q0g := u3 14 22 32
def q0h := u3 7 23 33
def q0i := u3 9 21 34
def q0j := u3 1 23 46
def q0k := u3 1 17 41
def q0l := u3 1 17 47
def q0m := u2 2 34
def q0n := u3 9 21 46
def q0o := u2 2 46
def q0p := u2 14 34
def q0q := u3 1 23 34
def q0r := u2 14 46
def q0s := u3 3 15 34
def q0t := u3 10 33 39
def q0u := u2 9 32
def q0v := u2 15 32
def q0w := u3 7 23 41
def q0x := u3 7 23 47
def q0y := u3 3 15 46
def q0z := u3 2 10 48
def q10 := u3 7 17 46
def q11 := u3 14 22 48
def q12 := u3 22 33 39
def q13 := u2 22 32
def q14 := u2 10 32
def q15 := u3 7 17 34
def q16 := u2 14 47
def q17 := u2 14 41
def q18 := u2 2 47
def q19 := u2 2 41
def q1A := u4 1 10 23 40
def q1B := u3 14 22 47
def q1C := u3 2 10 47
def q1D := u3 2 10 39
def q1E := u2 10 39
def q1F := u2 22 39
def q1G := u2 1 40
def q1H := u2 7 40
def q1I := u3 14 22 41
def q1J := u3 2 10 41
def q1K := u3 2 10 33
def q1L := u3 14 22 39
def q1M := u2 10 33
def q1N := u2 22 33
def q1O := u3 14 22 33
def q1P := u3 15 21 32
def q1Q := u2 17 40
def q1R := u2 23 40
def q1S := u3 14 41 47
def q1T := u3 2 41 47
def q1U := u3 15 21 48
def q1V := u2 21 40
def q1W := u2 3 40
def q1X := u2 1 46
def q1Y := u3 3 9 32
def q1Z := u2 1 34
def q1a := u2 3 33
def q1b := u2 21 33
def q1c := u2 7 46
def q1d := u3 3 9 48
def q1e := u2 7 34
def q1f := u4 2 10 15 32
def q1g := u2 9 33
def q1h := u2 3 39
def q1i := u2 21 39
def q1j := u4 1 10 23 46
def q1k := u4 2 10 15 48
def q1l := u4 9 14 22 48
def q1m := u4 1 10 14 46
def q1n := u4 9 14 22 32
def q1o := u3 1 23 41
def q1p := u2 9 39
def q1q := u4 1 14 23 41
def q1r := u4 1 10 23 34
def q1s := u4 1 14 23 46
def q1t := u3 1 24 40
def q1u := u4 1 10 14 34
def q1v := u3 7 17 41
def q1w := u2 17 34
def q1x := u3 1 23 47
def q1y := u4 1 14 23 34
def q1z := u3 7 24 40
def q20 := u2 17 46
def q21 := u2 23 34
def q22 := u4 1 14 23 40
def q23 := u3 33 39 48
def q24 := u3 32 41 47
def q25 := u4 1 14 23 47
def q26 := u3 7 17 47
def q27 := u2 23 46
def q28 := u4 1 10 14 40
def q29 := u2 21 41
def q2A := u2 14 39
def q2B := u2 21 47
def q2C := u2 3 41
def q2D := u2 3 47
def q2E := u2 2 39
def q2F := u3 9 22 32
def q2G := u3 9 24 32
def q2H := u3 10 15 32
def q2I := u3 9 15 48
def q2J := u4 2 7 17 41
def q2K := u2 9 47
def q2L := u2 9 41
def q2M := u2 14 33
def q2N := u2 2 33
def q2O := u4 10 14 23 46
def q2P := u3 1 23 39
def q2Q := u3 1 23 33
def q2R := u2 15 33
def q2S := u4 3 9 22 48
def q2T := u4 10 15 21 48
def q2U := u3 1 40 46
def q2V := u4 3 9 14 32
def q2W := u4 10 15 21 32
def q2X := u4 2 10 21 32
def q2Y := u4 2 15 21 32
def q2Z := u2 15 47
def q2a := u2 15 41
def q2b := u3 17 33 39
def q2c := u4 2 7 17 47
def q2d := u3 9 32 41
def q2e := u3 9 21 39
def q2f := u3 7 40 46
def q2g := u3 9 21 33
def q2h := u3 15 24 32
def q2i := u3 1 41 47
def q2j := u4 10 14 23 34
def q2k := u3 7 17 39
def q2l := u3 7 17 33
def q2m := u4 1 10 23 39
def q2n := u2 15 39
def q2o := u4 2 10 21 48
def q2p := u4 1 10 23 41
def q2q := u4 3 14 22 32
def q2r := u4 9 14 22 40
def q2s := u4 2 7 17 40
def q2t := u4 7 17 22 40
def q2u := u4 1 9 17 40
def q2v := u4 1 10 23 33
def q2w := u4 2 15 21 48
def q2x := u3 9 32 47
def q2y := u3 3 15 39
def q2z := u3 3 15 33
def q30 := u3 7 41 47
def q31 := u4 1 9 21 41
def q32 := u4 1 9 21 47
def q33 := u4 3 14 22 48
def q34 := u3 10 34 46
def q35 := u3 1 34 40
def q36 := u3 15 32 41
def q37 := u4 3 14 22 40
def q38 := u4 3 9 22 32
def q39 := u4 2 10 21 40
def q3A := u3 23 33 39
def q3B := u3 8 17 39
def q3C := u3 9 21 41
def q3D := u3 9 21 47
def q3E := u3 17 32 40
def q3F := u3 23 32 40
def q3G := u4 3 9 14 48
def q3H := u4 1 10 23 47
def q3I := u3 7 34 40
def q3J := u2 33 48
def q3K := u2 39 48
def q3L := u2 22 41
def q3M := u2 10 41
def q3N := u2 22 47
def q3O := u2 10 47
def q3P := u3 8 17 33
def q3Q := u3 8 23 39
def q3R := u3 22 34 46
def q3S := u3 15 32 47
def q3T := u3 3 21 46
def q3U := u4 7 15 23 41
def q3V := u3 2 22 40
def q3W := u3 10 14 40
def q3X := u3 8 23 33
def q3Y := u3 3 15 41
def q3Z := u3 3 15 47
def q3a := u3 8 14 41
def q3b := u3 8 14 47
def q3c := u3 2 8 41
def q3d := u3 2 8 47
def q3e := u4 1 9 21 34
def q3f := u4 7 15 23 47
def q3g := u4 1 17 21 47
def q3h := u4 1 17 21 41
def q3i := u4 1 9 17 41
def q3j := u3 10 14 47
def q3k := u4 10 14 23 40
def q3l := u4 1 9 17 47
def q3m := u3 3 21 41
def q3n := u3 1 16 41
def q3o := u3 1 16 47
def q3p := u3 7 16 41
def q3q := u3 7 16 47
def q3r := u3 1 17 46
def q3s := u3 1 17 34
def q3t := u3 10 14 41
def q3u := u3 10 14 39
def q3v := u4 7 17 22 46
def q3w := u4 2 7 17 46
def q3x := u2 9 34
def q3y := u2 9 46
def q3z := u4 9 17 21 33
def q40 := u3 2 22 47
def q41 := u3 10 14 33
def q42 := u3 3 21 48
def q43 := u4 7 17 22 34
def q44 := u3 16 32 41
def q45 := u3 16 32 47
def q46 := u3 14 22 46
def q47 := u3 2 10 46
def q48 := u3 14 22 34
def q49 := u3 2 10 34
def q4A := u4 1 9 21 46
def q4B := u3 2 22 41
def q4C := u3 2 22 39
def q4D := u4 9 17 21 39
def q4E := u4 3 7 23 47
def q4F := u4 2 7 17 34
def q4G := u3 9 39 48
def q4H := u3 9 33 48
def q4I := u4 9 14 22 41
def q4J := u3 3 9 46
def q4K := u3 15 21 46
def q4L := u4 3 7 23 41
def q4M := u3 2 22 33
def q4N := u3 9 17 39
def q4O := u3 9 17 33
def q4P := u4 2 17 22 46
def q4Q := u2 24 39
def q4R := u3 16 24 40
def q4S := u2 24 33
def q4T := u2 24 32
def q4U := u3 7 16 40
def q4V := u3 2 10 40
def q4W := u3 14 22 40
def q4X := u3 9 14 48
def q4Y := u3 3 21 34
def q4Z := u2 15 34
def q4a := u2 15 46
def q4b := u3 1 40 48
def q4c := u4 9 17 21 41
def q4d := u2 33 39
def q4e := u4 9 17 21 40
def q4f := u4 2 10 15 40
def q4g := u4 1 10 14 33
def q4h := u4 1 10 14 39
def q4i := u3 3 9 34
def q4j := u3 15 21 34
def q4k := u3 1 10 23
def q4l := u3 7 17 22
def q4m := u4 9 17 21 47
def q4n := u4 10 14 23 41
def q4o := u3 1 21 39
def q4p := u3 1 21 33
def q4q := u3 3 7 39
def q4r := u3 3 7 33
def q4s := u3 3 8 46
def q4t := u3 3 8 34
def q4u := u4 3 7 15 41
def q4v := u3 3 16 46
def q4w := u3 16 21 46
def q4x := u4 7 17 22 33
def q4y := u4 7 17 22 39
def q4z := u4 3 7 15 47
def q50 := u4 1 10 14 41
def q51 := u3 16 34 46
def q52 := u3 15 21 33
def q53 := u3 3 21 47
def q54 := u3 15 39 48
def q55 := u3 15 33 48
def q56 := u3 9 15 32
def q57 := u3 9 21 40
def q58 := u2 8 46
def q59 := u2 8 34
def q5A := u3 3 16 34
def q5B := u3 16 21 34
def q5C := u4 10 14 23 39
def q5D := u4 1 17 21 40
def q5E := u2 32 47
def q5F := u2 32 41
def q5G := u4 1 9 21 39
def q5H := u4 1 9 21 33
def q5I := u4 2 17 22 34
def q5J := u4 9 17 21 34
def q5K := u4 1 9 17 34
def q5L := u4 7 17 22 41
def q5M := u3 15 21 39
def q5N := u3 3 9 33
def q5O := u3 8 21 46
def q5P := u3 8 21 34
def q5Q := u4 9 14 22 47
def q5R := u4 3 15 23 41
def q5S := u4 7 15 23 39
def q5T := u2 14 40
def q5U := u4 1 14 23 39
def q5V := u2 2 40
def q5W := u4 10 14 23 33
def q5X := u4 10 14 23 47
def q5Y := u3 1 10 46
def q5Z := u4 3 15 23 47
def q5a := u4 7 17 22 47
def q5c := u3 15 21 41
def q5d := u2 24 40
def q5e := u3 3 9 39
def q5f := u4 1 9 17 33
def q5g := u4 1 9 17 39
def q5h := u3 7 40 48
def q5i := u3 2 15 48
def q5j := u4 1 14 23 33
def q5k := u4 1 9 21 40
def q5l := u4 7 15 23 33
def q5m := u4 1 10 14 47
def q5n := u3 10 16 34
def q5o := u3 16 22 34
def q5p := u4 2 7 22 46
def q5q := u4 2 17 22 41
def q5r := u3 15 21 47
def q5s := u3 1 39 48
def q5t := u3 1 33 48
def q5u := u3 3 9 41
def q5v := u4 1 9 17 46
def q5w := u3 16 22 33
def q5x := u3 10 16 33
def q5y := u3 16 22 39
def q5z := u3 10 16 39
def q60 := u4 9 14 22 33
def q61 := u4 9 14 22 39
def q62 := u4 3 15 23 33
def q63 := u4 9 17 21 46
def q64 := u3 10 16 46
def q65 := u3 16 22 46
def q66 := u3 17 33 41
def q67 := u3 17 40 46
def q68 := u3 9 22 33
def q69 := u3 3 9 47
def q6A := u3 7 39 48
def q6B := u3 7 33 48
def q6C := u3 23 32 41
def q6D := u3 9 14 22
def q6E := u3 17 32 41
def q6F := u3 7 23 46
def q6G := u3 7 23 34
def q6H := u3 7 23 32
def q6I := u3 1 17 32
def q6J := u4 7 15 23 40
def q6K := u4 3 7 23 40
def q6L := u4 2 17 22 47
def q6M := u4 3 9 22 40
def q6N := u4 2 15 21 40
def q6O := u4 3 9 14 40
def q6P := u4 10 15 21 40
def q6Q := u4 3 15 23 39
def q6R := u4 1 17 21 39
def q6S := u4 1 17 21 33
def q6T := u3 8 33 48
def q6U := u3 8 39 48
def q6V := u3 3 15 40
def q6W := u3 23 33 41
def q6X := u3 1 10 34
def q6Y := u4 3 15 23 34
def q6Z := u4 2 7 22 41
def q6a := u3 17 34 40
def q6b := u3 9 22 39
def q6c := u3 23 32 47
def q6d := u3 17 32 47
def q6e := u3 23 40 46
def q6f := u4 2 7 17 39
def q6g := u4 2 7 22 34
def q6h := u2 22 40
def q6i := u2 10 40
def q6j := u3 17 39 47
def q6k := u3 23 39 47
def q6l := u3 2 10 15
def q6m := u3 9 14 32
def q6n := u4 9 14 22 46
def q6o := u4 9 14 22 34
def q6p := u3 23 34 40
def q6q := u4 2 7 17 33
def q6r := u4 2 17 22 33
def q6s := u4 2 17 22 39
def q6t := u3 0 9 48
def q6u := u3 0 15 48
def q6v := u4 3 7 23 39
def q6w := u4 3 7 23 33
def q6x := u3 1 14 41
def q6y := u3 1 14 47
def q6z := u3 9 41 47
def q70 := u4 2 7 22 40
def q71 := u4 3 15 23 46
def q72 := u4 2 7 22 33
def q73 := u4 2 7 22 39
def q74 := u4 3 7 15 39
def q75 := u4 3 7 15 33
def q76 := u4 2 7 22 47
def q77 := u3 17 22 46
def q78 := u3 17 22 34
def q79 := u3 2 34 46
def q7A := u3 14 34 46
def q7B := u3 1 16 40
def q7C := u3 1 10 41
def q7D := u3 1 10 47
def q7E := u3 2 21 32
def q7F := u3 3 14 32
def q7G := u4 2 10 15 41
def q7H := u3 1 9 41
def q7I := u3 10 15 48
def q7J := u3 1 9 47
def q7K := u2 32 48
def q7L := u2 8 48
def q7M := u3 1 33 41
def q7N := u3 7 33 41
def q7O := u3 2 14 48
def q7P := u3 14 23 39
def q7Q := u3 14 23 33
def q7R := u2 3 21
def q7S := u3 9 33 39
def q7T := u3 8 34 46
def q7U := u3 15 21 40
def q7V := u3 3 9 40
def q7W := u3 16 41 47
def q7X := u3 8 33 39
def q7Y := u3 2 7 41
def q7Z := u3 2 7 47
def q7a := u3 3 23 47
def q7b := u3 3 23 41
def q7c := u3 17 21 47
def q7d := u3 17 21 41
def q7e := u3 21 32 41
def q7f := u3 1 39 47
def q7g := u3 7 39 47
def q7h := u4 2 17 22 40
def q7i := u3 9 14 41
def q7j := u3 9 14 47
def q7k := u3 21 32 47
def q7l := u3 1 14 46
def q7m := u3 3 32 41
def q7n := u3 2 15 32
def q7o := u3 9 24 33
def q7q := u3 10 21 48
def q7r := u3 9 40 48
def q7s := u3 8 23 40
def q7t := u4 2 10 21 41
def q7u := u4 15 23 33 39
def q7v := u3 0 23 40
def q7w := u3 0 17 40
def q7x := u3 10 23 46
def q7y := u3 10 23 34
def q7z := u3 3 34 46
def q80 := u3 21 34 46
def q81 := u3 1 21 47
def q82 := u3 3 7 47
def q83 := u3 10 15 39
def q84 := u3 10 15 33
def q85 := u3 1 14 34
def q86 := u3 3 32 47
def q87 := u3 9 24 39
def q88 := u3 1 24 41
def q89 := u3 1 24 47
def q8A := u3 9 15 39
def q8B := u3 8 17 41
def q8C := u3 2 21 41
def q8D := u3 2 21 47
def q8E := u3 9 15 33
def q8F := u3 8 23 41
def q8G := u4 3 7 15 34
def q8H := u4 7 15 23 34
def q8I := u3 3 21 33
def q8J := u3 3 21 39
def q8K := u3 1 21 41
def q8L := u3 3 7 41
def q8M := u2 7 17
def q8N := u3 14 23 46
def q8O := u3 15 23 39
def q8P := u2 1 23
def q8Q := u3 15 23 33
def q8R := u3 8 23 46
def q8S := u3 8 17 46
def q8T := u3 22 32 48
def q8U := u3 2 32 48
def q8V := u3 16 22 32
def q8W := u3 14 32 48
def q8X := u3 10 32 48
def q8Y := u3 10 16 32
def q8Z := u3 10 22 32
def q8a := u4 2 10 15 33
def q8b := u4 2 10 15 39
def q8c := u4 2 10 21 47
def q8d := u4 2 10 15 47
def q8e := u2 16 46
def q8f := u2 16 34
def q8g := u3 16 24 39
def q8h := u3 16 24 33
def q8i := u2 41 47
def q8j := u3 3 22 48
def q8k := u3 8 17 47
def q8l := u3 8 23 47
def q8m := u3 15 41 47
def q8n := u3 14 23 34
def q8o := u3 2 7 46
def q8q := u3 8 23 34
def q8s := u3 8 17 34
def q8t := u4 10 15 21 33
def q8u := u4 10 15 21 39
def q8v := u4 7 15 41 47
def q8w := u2 1 39
def q8x := u2 1 33
def q8y := u3 3 33 48
def q8z := u3 3 39 48
def q90 := u3 21 39 48
def q91 := u3 21 33 48
def q92 := u3 7 24 41
def q93 := u3 7 24 47
def q94 := u3 14 24 39
def q95 := u3 2 24 39
def q96 := u3 15 24 33
def q97 := u3 0 9 47
def q98 := u3 0 9 41
def q99 := u3 2 17 41
def q9A := u3 1 14 23
def q9B := u3 2 17 47
def q9C := u3 3 14 41
def q9D := u3 2 7 17
def q9E := u3 3 14 47
def q9F := u4 3 7 23 34
def q9G := u4 1 17 21 34
def q9H := u3 2 7 34
def q9I := u3 1 9 17
def q9J := u4 1 10 34 46
def q9K := u3 2 17 39
def q9L := u3 2 17 33
def q9M := u3 14 24 33
def q9N := u3 2 24 33
def q9O := u4 17 22 33 39
def q9P := u3 15 33 39
def q9Q := u3 15 24 39
def q9R := u3 15 40 48
def q9S := u3 7 23 48
def q9T := u3 1 17 48
def q9U := u4 3 7 15 46
def q9V := u4 7 15 23 46
def q9W := u3 2 8 48
def q9X := u3 8 14 48
def q9Y := u3 3 22 46
def q9Z := u3 9 22 46
def q9a := u3 1 16 34
def q9b := u3 1 16 46
def q9c := u3 3 22 34
def q9d := u3 7 16 46
def q9e := u3 7 16 34
def q9f := u3 10 21 46
def q9g := u3 10 21 34
def q9h := u3 3 41 47
def q9i := u3 21 41 47
def q9j := u4 10 15 32 41
def q9k := u3 10 21 39
def q9l := u3 10 21 33
def q9m := u3 9 17 32
def q9n := u3 10 23 39
def q9o := u3 10 23 33
def q9p := u3 15 23 32
def q9q := u3 17 22 39
def q9r := u3 17 22 33
def q9s := u4 3 9 14 41
def q9t := u4 2 10 21 33
def q9u := u4 2 10 21 39
def q9v := u3 3 33 46
def q9w := u3 21 33 46
def q9x := u4 3 14 22 41
def q9y := u3 0 15 41
def q9z := u3 0 15 47
def qA0 := u3 9 22 34
def qA1 := u3 8 41 47
def qA3 := u3 7 22 39
def qA4 := u3 7 22 33
def qA5 := u3 1 10 39
def qA6 := u3 1 10 33
def qA7 := u3 7 16 48
def qA8 := u4 10 15 32 47
def qA9 := u4 9 22 32 41
def qAA := u4 9 22 32 47
def qAB := u3 10 32 41
def qAC := u3 10 32 47
def qAD := u3 22 32 41
def qAE := u3 22 32 47
def qAF := u2 3 48
def qAG := u2 21 48
def qAH := u4 3 9 22 33
def qAI := u4 3 9 14 47
def qAJ := u4 3 9 22 39
def qAK := u3 3 34 39
def qAL := u3 21 34 39
def qAM := u3 7 15 23
def qAN := u3 9 17 34
def qAO := u3 9 17 46
def qAP := u3 34 40 46
def qAQ := u4 16 34 40 46
def qAR := u2 7 39
def qAS := u2 7 33
def qAT := u3 8 23 32
def qAU := u3 0 8 41
def qAV := u3 0 8 47
def qAW := u4 3 15 23 40
def qAX := u4 3 7 15 40
def qAY := u4 1 17 21 46
def qAZ := u4 3 7 23 46
def qAa := u3 15 32 40
def qAb := u3 9 32 40
def qAc := u3 9 22 48
def qAd := u3 0 10 41
def qAe := u3 0 10 47
def qAf := u3 0 22 41
def qAg := u3 0 22 47
def qAh := u2 17 41
def qAi := u2 17 47
def qAj := u3 10 15 47
def qAk := u3 10 15 41
def qAl := u3 1 9 46
def qAm := u3 1 9 34
def qAn := u4 2 15 21 41
def qAo := u3 7 15 41
def qAp := u3 7 15 47
def qAq := u3 14 24 40
def qAr := u4 3 14 22 47
def qAs := u1 33
def qAt := u1 39
def qAu := u3 14 23 41
def qAv := u3 14 23 47
def qAw := u3 1 21 34
def qAx := u3 1 21 46
def qAy := u3 24 33 46
def qAz := u4 3 21 32 41
def qB0 := u4 3 21 32 47
def qB1 := u3 9 14 24
def qB3 := u3 7 22 41
def qB4 := u3 7 22 47
def qB5 := u3 1 16 48
def qB6 := u3 3 22 39
def qB7 := u3 3 22 33
def qB8 := u4 3 14 22 33
def qB9 := u4 3 14 22 39
def qBA := u4 2 15 21 47
def qBB := u3 9 33 46
def qBC := u3 15 33 46
def qBD := u3 7 32 41
def qBE := u3 7 32 47
def qBF := u3 1 32 41
def qBG := u3 1 32 47
def qBH := u3 17 21 40
def qBI := u3 8 17 32
def qBJ := u4 1 9 41 47
def qBK := u4 2 17 34 46
def qBL := u3 3 41 46
def qBM := u3 21 41 46
def qBN := u3 3 34 47
def qBO := u3 21 34 47
def qBP := u5 1 10 14 23 46
def qBQ := u5 1 10 14 23 34
def qBR := u4 1 14 41 47
def qBS := u3 17 33 46
def qBT := u3 10 15 21
def qBU := u3 3 9 22
def qBV := u4 3 9 14 33
def qBW := u4 3 9 14 39
def qBX := u3 15 23 47
def qBY := u3 9 34 39
def qBZ := u3 15 34 39
def qBa := u3 2 24 40
def qBb := u4 17 22 32 41
def qBc := u3 2 8 46
def qBd := u3 10 39 48
def qBe := u3 2 8 34
def qBf := u3 10 33 48
def qBg := u3 8 14 46
def qBh := u3 22 39 48
def qBi := u3 8 14 34
def qBj := u3 22 33 48
def qBk := u3 23 33 46
def qBm := u3 8 24 40
def qBn := u3 2 21 48
def qBo := u2 23 41
def qBp := u2 23 47
def qBq := u3 33 41 46
def qBr := u2 33 41
def qBs := u3 34 39 47
def qBt := u2 39 47
def qBu := u4 9 22 33 39
def qBv := u3 15 23 41
def qBx := u3 15 41 46
def qBy := u3 9 41 46
def qC0 := u4 2 8 17 40
def qC1 := u3 8 17 40
def qC2 := u4 8 14 23 40
def qC3 := u4 17 22 32 47
def qC5 := u3 1 21 40
def qC6 := u2 14 32
def qC7 := u2 2 32
def qC8 := u3 16 33 39
def qC9 := u3 3 23 39
def qCA := u3 3 23 33
def qCB := u3 17 21 39
def qCC := u3 17 21 33
def qCD := u3 3 33 39
def qCE := u3 21 33 39
def qCF := u2 16 48
def qCG := u2 0 47
def qCH := u2 0 41
def qCI := u2 0 40
def qCJ := u2 16 32
def qCK := u2 8 32
def qCL := u3 2 15 41
def qCM := u3 2 15 47
def qCN := u3 17 34 39
def qCO := u3 23 34 39
def qCR := u3 2 21 40
def qCS := u3 9 22 41
def qCT := u3 9 22 47
def qCU := u4 2 15 21 33
def qCV := u4 2 15 21 39
def qCW := u3 9 17 40
def qCX := u3 7 16 33
def qCY := u3 7 16 39
def qCZ := u4 10 23 32 41
def qCa := u4 10 23 32 47
def qCb := u3 1 16 39
def qCc := u3 1 16 33
def qCd := u3 2 24 34
def qCe := u3 2 24 46
def qCf := u3 14 24 34
def qCg := u3 14 24 46
def qCh := u3 0 23 39
def qCi := u3 0 17 39
def qCj := u3 0 23 33
def qCk := u3 0 17 33
def qCl := u4 3 9 14 46
def qCm := u4 3 9 14 34
def qCn := u4 10 15 21 46
def qCo := u4 10 15 21 34
def qCp := u3 14 34 39
def qCq := u3 2 34 39
def qCr := u3 14 33 46
def qCs := u3 2 33 46
def qCt := u3 15 34 47
def qCu := u3 9 34 47
def qCv := u3 10 41 46
def qCw := u3 10 34 47
def qCx := u3 22 41 46
def qCy := u3 22 34 47
def qD1 := u3 3 7 34
def qD2 := u3 3 7 46
def qD3 := u3 3 14 46
def qD4 := u3 3 14 34
def qD5 := u3 8 24 32
def qD6 := u3 2 15 24
def qD7 := u3 2 21 46
def qD9 := u3 2 21 34
def qDA := u3 2 15 21
def qDB := u3 3 9 14
def qDC := u3 10 21 40
def qDD := u3 10 21 32
def qDE := u3 3 22 40
def qDF := u3 3 22 32
def qDG := u3 16 40 46
def qDH := u3 16 34 40
def qDI := u2 10 48
def qDJ := u3 7 17 23
def qDK := u3 10 33 41
def qDL := u3 10 39 47
def qDM := u2 22 48
def qDN := u3 1 17 23
def qDO := u3 22 33 41
def qDP := u3 22 39 47
def qDQ := u4 9 14 40 48
def qDR := u3 2 39 48
def qDS := u3 2 33 48
def qDT := u3 14 39 48
def qDU := u3 14 33 48
def qDW := u3 17 22 41
def qDZ := u3 17 22 47
def qDa := u3 1 9 33
def qDb := u3 1 9 39
def qDd := u3 10 23 41
def qDe := u3 10 23 47
def qDf := u4 17 21 32 40
def qDg := u4 10 23 32 40
def qDh := u4 1 21 40 48
def qDi := u3 14 32 41
def qDj := u3 14 32 47
def qDk := u3 2 32 41
def qDl := u3 2 32 47
def qDm := u4 9 14 41 47
def qDn := u2 21 32
def qDo := u2 3 32
def qDp := u4 2 17 33 39
def qDq := u4 1 10 41 47
def qDr := u3 7 22 46
def qDs := u3 10 15 46
def qDt := u3 17 21 34
def qDu := u3 17 21 46
def qDv := u4 7 17 40 46
def qDw := u3 2 17 46
def qDx := u3 9 17 47
def qDy := u3 9 14 33
def qDz := u3 3 16 33
def qE0 := u3 3 16 39
def qE1 := u3 2 7 39
def qE2 := u3 16 21 39
def qE3 := u3 16 21 33
def qE4 := u1 47
def qE5 := u1 41
def qE6 := u4 10 15 21 41
def qE7 := u4 10 15 21 47
def qE8 := u4 9 14 33 48
def qE9 := u4 9 14 39 48
def qEA := u3 2 39 47
def qEB := u3 2 33 41
def qEC := u3 14 39 47
def qED := u3 14 33 41
def qEF := u4 1 10 16 34
def qEG := u4 1 10 16 46
def qEH := u3 7 22 34
def qEI := u4 7 16 22 34
def qEJ := u4 7 16 22 46
def qEK := u3 10 15 34
def qEL := u3 3 23 34
def qEM := u3 3 23 46
def qEP := u4 7 17 34 40
def qEQ := u3 2 17 34
def qER := u4 1 23 40 46
def qES := u4 7 23 33 41
def qET := u3 3 14 40
def qEU := u4 10 21 32 41
def qEV := u4 1 9 24 40
def qEW := u4 10 21 32 47
def qEX := u3 24 34 39
def qEY := u3 17 23 40
def qEZ := u3 1 21 48
def qEa := u3 17 21 32
def qEc := u4 2 7 40 48
def qEd := u3 9 17 41
def qEe := u3 9 14 39
def qEf := u3 1 9 21
def qEg := u3 1 10 14
def qEh := u3 10 22 33
def qEi := u3 10 22 39
def qEj := u4 1 9 40 48
def qEn := u2 16 33
def qEo := u2 16 39
def qEv := u3 8 24 34
def qEw := u5 1 10 14 23 33
def qEx := u3 8 24 46
def qEy := u5 1 10 14 23 39
def qEz := u3 2 17 32
def qF0 := u3 10 32 40
def qF2 := u3 8 40 46
def qF3 := u3 8 34 40
def qF4 := u3 9 14 40
def qF5 := u4 2 10 15 46
def qF6 := u4 2 10 15 34
def qF7 := u3 22 34 39
def qF8 := u3 10 34 39
def qF9 := u3 22 33 46
def qFA := u3 10 33 46
def qFB := u4 9 15 24 32
def qFC := u3 9 15 41
def qFD := u3 9 15 47
def qFE := u4 8 16 39 47
def qFF := u4 7 17 34 46
def qFG := u4 2 22 34 46
def qFH := u4 8 16 33 41
def qFI := u4 1 23 34 46
def qFJ := u4 10 14 34 46
def qFK := u3 3 21 32
def qFL := u3 17 23 32
def qFM := u3 9 15 40
def qFN := u2 17 23
def qFO := u2 1 7
def qFP := u3 1 7 17
def qFQ := u3 1 7 23
def qFR := u3 2 7 33
def qFS := u3 1 14 33
def qFT := u3 1 14 39
def qFU := u4 2 7 41 47
def qFV := u4 10 16 21 32
def qFW := u3 9 22 40
def qFX := u4 10 33 39 48
def qFY := u4 10 23 33 39
def qFZ := u4 2 8 21 48
def qFa := u4 3 8 14 48
def qFb := u4 9 17 33 39
def qFc := u4 1 33 39 48
def qFd := u3 3 14 48
def qFe := u4 3 16 22 32
def qFf := u3 1 9 48
def qFg := u3 7 15 48
def qFh := u2 0 48
def qFi := u3 1 7 48
def qFj := u3 0 22 34
def qFk := u3 0 10 34
def qFl := u3 0 22 46
def qFm := u3 0 10 46
def qFn := u3 14 41 46
def qFo := u3 2 41 46
def qFp := u3 14 34 47
def qFq := u3 2 34 47
def qFr := u4 0 9 15 48
def qFs := u4 3 14 32 41
def qFt := u4 3 14 32 47
def qFv := u4 1 23 34 40
def qFw := u4 2 21 32 41
def qFx := u4 2 21 32 47
def qFy := u3 10 40 46
def qFz := u3 10 34 40
def qG0 := u3 22 40 46
def qG1 := u3 22 34 40
def qG4 := u4 1 17 33 41
def qG5 := u3 3 8 41
def qG6 := u3 8 21 41
def qG7 := u3 15 23 40
def qG8 := u3 9 14 46
def qG9 := u3 9 14 34
def qGA := u4 3 9 22 41
def qGB := u4 2 15 21 46
def qGC := u4 3 9 22 47
def qGD := u4 2 15 21 34
def qGE := u4 3 9 22 46
def qGF := u4 3 9 22 34
def qGG := u5 1 10 14 23 41
def qGH := u5 1 10 14 23 47
def qGI := u4 9 15 33 46
def qGJ := u4 2 8 17 47
def qGK := u4 2 8 17 41
def qGL := u4 7 16 22 41
def qGM := u4 7 16 22 47
def qGN := u4 1 10 16 41
def qGO := u4 1 10 16 47
def qGQ := u4 15 21 32 41
def qGR := u4 15 21 32 47
def qGS := u3 24 32 41
def qGT := u3 3 40 46
def qGU := u3 21 40 46
def qGV := u3 3 23 32
def qGW := u4 7 23 39 47
def qGZ := u2 33 46
def qGa := u2 34 39
def qGb := u3 2 15 33
def qGc := u4 1 9 41 46
def qGf := u4 7 22 34 46
def qGg := u2 8 41
def qGh := u2 8 47
def qGj := u2 8 33
def qGk := u2 8 39
def qGl := u3 8 24 39
def qGm := u4 3 14 22 46
def qGn := u4 9 17 32 40
def qGo := u3 14 33 39
def qGp := u3 8 24 33
def qGq := u4 3 14 22 34
def qGr := u4 2 10 21 46
def qGs := u3 2 33 39
def qGt := u4 2 10 21 34
def qGu := u3 3 8 47
def qGv := u3 8 21 47
def qGw := u3 7 41 46
def qGx := u3 7 34 47
def qGy := u3 1 41 46
def qGz := u3 1 34 47
def qH0 := u3 8 39 47
def qH1 := u3 8 33 41
def qH2 := u4 14 23 33 41
def qH3 := u4 14 23 39 47
def qH4 := u4 2 17 33 41
def qH5 := u4 2 17 39 47
def qH6 := u3 9 17 21
def qH7 := u3 2 17 22
def qH8 := u4 10 15 32 40
def qH9 := u3 2 15 40
def qHA := u3 2 7 22
def qHB := u3 3 7 15
def qHC := u3 10 15 40
def qHD := u3 10 14 23
def qHE := u3 3 15 23
def qHF := u5 2 7 17 22 46
def qHG := u5 2 7 17 22 34
def qHH := u4 1 10 33 41
def qHI := u4 1 10 39 47
def qHJ := u4 7 22 33 41
def qHK := u4 7 22 39 47
def qHL := u3 0 41 46
def qHM := u3 16 33 41
def qHN := u3 0 34 47
def qHO := u3 16 39 47
def qHP := u3 0 16 40
def qHQ := u3 0 23 47
def qHR := u3 1 24 39
def qHS := u3 7 24 39
def qHT := u3 0 17 47
def qHU := u3 0 23 41
def qHV := u3 1 24 33
def qHW := u3 7 24 33
def qHX := u3 0 17 41
def qHY := u3 0 16 34
def qHZ := u3 0 16 46
def qHa := u4 2 8 17 46
def qHb := u4 2 8 17 34
def qHc := u4 8 14 23 46
def qHd := u4 8 14 23 34
def qHe := u4 14 22 40 46
def qHf := u4 14 22 34 40
def qHg := u4 2 10 40 46
def qHh := u4 2 10 34 40
def qHn := u4 3 8 32 41
def qHo := u4 3 8 32 47
def qHr := u4 9 14 32 41
def qHs := u4 9 14 32 47
def qHt := u4 2 15 32 41
def qHu := u4 2 15 32 47
def qHv := u3 21 34 40
def qHw := u3 3 34 40
def qHx := u4 1 17 39 47
def qHy := u4 9 17 39 47
def qHz := u4 9 17 33 41
def qI0 := u3 15 23 34
def qI1 := u3 15 23 46
def qI2 := u3 2 21 33
def qI3 := u3 2 15 39
def qI5 := u3 1 24 46
def qI6 := u3 7 24 46
def qI7 := u3 1 24 34
def qI8 := u3 7 24 34
def qI9 := u4 15 23 33 46
def qIA := u4 15 23 34 39
def qIB := u4 14 23 33 46
def qIC := u4 14 23 34 39
def qID := u4 2 17 33 46
def qIE := u4 2 17 34 39
def qIF := u3 7 15 39
def qIG := u3 7 15 33
def qIH := u4 17 21 32 47
def qII := u4 17 21 32 41
def qIJ := u4 3 23 32 47
def qIK := u4 3 23 32 41
def qIL := u4 1 21 39 48
def qIM := u4 2 15 33 48
def qIN := u4 2 7 33 48
def qIO := u4 1 21 33 48
def qIP := u4 2 15 39 48
def qIQ := u4 2 7 39 48
def qIR := u4 1 14 33 48
def qIS := u4 3 7 39 48
def qIT := u4 1 14 39 48
def qIU := u4 3 7 33 48
def qIV := u4 1 9 34 47
def qIW := u5 2 7 17 33 41
def qIX := u5 7 17 22 33 41
def qIY := u5 2 7 17 39 47
def qIZ := u5 7 17 22 39 47
def qIa := u5 1 14 23 33 41
def qIb := u5 1 10 23 33 41
def qIc := u5 1 14 23 39 47
def qId := u5 1 10 23 39 47
def qIe := u4 1 10 41 46
def qIf := u4 1 10 34 47
def qIg := u4 7 22 41 46
def qIh := u4 7 22 34 47
def qIi := u4 8 14 23 47
def qIk := u4 8 14 23 41
def qIo := u3 22 41 47
def qIp := u3 10 41 47
def qIt := u4 3 9 32 41
def qIv := u4 3 9 32 47
def qIx := u3 24 40 46
def qJ0 := u3 17 23 39
def qJ1 := u4 10 33 41 46
def qJ2 := u3 17 23 33
def qJ3 := u4 10 34 39 47
def qJ4 := u4 22 33 41 46
def qJ5 := u4 22 34 39 47
def qJ6 := u5 3 9 14 22 48
def qJA := u5 2 10 15 21 48
def qJB := u3 2 21 39
def qJC := u5 3 7 15 23 41
def qJD := u5 3 7 15 23 47
def qJE := u3 3 14 33
def qJO := u3 15 23 48
def qJU := u4 8 17 33 46
def qJW := u4 8 23 33 46
def qJX := u4 9 14 24 41
def qJY := u3 14 24 41
def qJb := u4 9 14 24 47
def qJc := u3 14 24 47
def qJf := u3 2 24 41
def qJi := u3 2 24 47
def qJn := u3 22 32 40
def qJo := u3 16 21 47
def qJp := u3 16 21 41
def qJu := u3 14 40 48
def qJx := u4 0 9 22 39
def qJy := u4 0 9 22 33
def qJz := u3 2 40 48
def qK1 := u4 9 15 24 41
def qK2 := u4 9 15 24 47
def qK3 := u4 7 16 22 40
def qK4 := u3 9 15 46
def qK5 := u3 9 15 34
def qK6 := u4 1 10 16 40
def qK7 := u3 8 16 39
def qK8 := u4 2 14 22 46
def qK9 := u3 8 16 33
def qKA := u4 2 14 22 34
def qKB := u2 40 46
def qKC := u2 34 40
def qKD := u4 14 23 34 46
def qKE := u4 2 10 14 46
def qKF := u4 2 10 14 34
def qKG := u4 2 14 22 41
def qKH := u4 2 14 22 47
def qKI := u4 2 10 14 41
def qKJ := u4 2 10 14 47
def qKK := u2 41 46
def qKL := u2 34 47
def qKM := u3 1 10 48
def qKN := u4 15 21 33 39
def qKO := u3 17 23 46
def qKP := u3 2 14 41
def qKQ := u3 17 23 34
def qKR := u3 2 14 47
def qKS := u4 3 9 41 47
def qKT := u3 1 7 46
def qKU := u4 2 10 22 33
def qKV := u5 8 16 34 39 47
def qKW := u3 1 7 34
def qKX := u4 2 10 22 39
def qKY := u5 8 16 33 41 46
def qKZ := u3 17 39 48
def qKa := u3 17 33 48
def qKb := u4 2 10 22 46
def qKc := u4 2 10 22 34
def qKd := u4 15 21 39 48
def qKe := u4 15 21 33 48
def qKf := u4 15 21 41 47
def qKg := u3 23 39 48
def qKh := u3 23 33 48
def qKi := u4 3 9 33 39
def qKj := u4 10 14 22 33
def qKk := u4 10 14 22 39
def qKl := u4 10 14 22 46
def qKm := u4 10 14 22 34
def qKn := u3 14 23 40
def qKo := u5 3 9 14 22 40
def qKp := u4 9 32 41 47
def qKq := u4 14 32 41 47
def qKr := u4 3 7 16 47
def qKs := u4 3 7 16 41
def qKt := u4 1 16 21 47
def qKu := u4 1 16 21 41
def qKv := u5 2 10 15 21 40
def qKw := u5 3 7 15 23 34
def qKx := u4 15 32 41 47
def qKy := u4 23 32 41 47
def qKz := u5 3 7 15 23 46
def qL0 := u4 9 33 39 48
def qL1 := u4 10 21 39 48
def qL2 := u4 3 8 23 39
def qL3 := u4 8 14 23 33
def qL4 := u4 10 21 33 48
def qL5 := u4 3 8 23 33
def qL6 := u4 8 14 23 39
def qL7 := u4 2 8 17 33
def qL8 := u4 3 22 39 48
def qL9 := u4 8 17 21 39
def qLA := u4 2 8 17 39
def qLB := u4 3 22 33 48
def qLC := u4 8 17 21 33
def qLD := u4 15 33 39 48
def qLE := u4 1 9 39 47
def qLF := u4 1 9 33 41
def qLG := u5 1 9 17 39 47
def qLH := u5 1 9 17 21 34
def qLI := u5 1 9 17 33 41
def qLJ := u5 1 9 17 21 46
def qLK := u3 1 10 40
def qLL := u5 2 7 22 33 41
def qLM := u5 2 17 22 33 41
def qLN := u4 2 32 41 47
def qLO := u4 17 32 41 47
def qLP := u5 2 7 22 39 47
def qLQ := u5 2 17 22 39 47
def qLR := u5 10 14 23 33 41
def qLS := u5 1 10 14 33 41
def qLT := u5 10 14 23 39 47
def qLU := u5 1 10 14 39 47
def qLV := u4 2 10 32 48
def qLW := u2 14 22
def qLX := u4 9 15 32 48
def qLY := u4 14 22 32 48
def qLZ := u2 2 10
def qLa := u3 1 9 24
def qLb := u3 0 15 23
def qLc := u3 0 10 15
def qLd := u3 0 16 24
def qLe := u3 0 8 24
def qLf := u2 0 24
def qLg := u3 7 15 24
def qLh := u3 0 9 22
def qLi := u3 0 9 17
def qLj := u3 0 8 40
def qLk := u2 16 47
def qLl := u2 16 41
def qLm := u3 8 16 47
def qLn := u3 8 16 41
def qLo := u3 0 16 48
def qLp := u3 1 7 40
def qLq := u4 8 34 40 46
def qLr := u3 3 7 48
def qLs := u4 2 21 33 48
def qLt := u4 0 9 17 40
def qLu := u4 2 21 39 48
def qLv := u3 0 10 40
def qLw := u3 0 22 40
def qLx := u4 0 9 15 33
def qLy := u4 0 9 15 39
def qM5 := u3 3 14 39
def qME := u4 8 17 33 41
def qMF := u4 8 23 33 41
def qMK := u3 14 40 46
def qML := u3 14 34 40
def qMM := u3 2 40 46
def qMN := u3 2 34 40
def qMO := u3 0 22 39
def qMP := u3 0 10 39
def qMQ := u3 0 22 33
def qMR := u3 0 10 33
def qMS := u3 8 21 39
def qMT := u3 8 21 33
def qMU := u4 2 33 41 46
def qMV := u4 2 34 39 47
def qMW := u4 14 33 41 46
def qMX := u4 14 34 39 47
def qMY := u3 7 15 34
def qMZ := u3 7 15 46
def qMa := u5 7 17 22 33 46
def qMb := u5 2 7 17 22 41
def qMc := u5 7 17 22 34 39
def qMd := u5 2 7 17 22 47
def qMe := u5 1 10 23 33 46
def qMf := u5 1 10 23 34 39
def qMg := u5 1 14 23 41 46
def qMh := u5 1 14 23 34 47
def qMi := u5 2 7 17 22 33
def qMj := u5 2 7 17 41 46
def qMk := u5 2 7 17 22 39
def qMl := u5 2 7 17 34 47
def qN8 := u4 7 17 23 46
def qN9 := u4 10 23 33 46
def qNA := u4 2 7 41 46
def qNB := u4 7 17 23 34
def qNC := u4 10 23 34 39
def qND := u4 2 7 34 47
def qNF := u4 1 17 23 46
def qNG := u4 17 22 33 46
def qNH := u4 1 14 41 46
def qNI := u4 1 17 23 34
def qNJ := u4 17 22 34 39
def qNK := u4 1 14 34 47
def qNQ := u4 7 16 40 46
def qNR := u4 7 16 34 40
def qNS := u4 1 16 40 46
def qNU := u4 1 16 34 40
def qNY := u4 2 10 39 48
def qNb := u4 14 22 39 48
def qNs := u4 1 9 24 41
def qNv := u4 1 9 24 47
def qO3 := u3 3 16 47
def qO4 := u3 3 16 41
def qO5 := u4 1 23 33 41
def qO7 := u4 1 23 39 47
def qO9 := u4 7 17 33 41
def qOA := u4 7 17 39 47
def qOB := u4 9 21 39 48
def qOC := u4 9 21 33 48
def qOL := u4 10 21 33 46
def qOM := u4 10 21 34 39
def qON := u4 10 21 34 46
def qOO := u4 3 23 34 46
def qOP := u4 9 15 41 46
def qOQ := u4 9 15 34 47
def qOR := u4 9 15 24 33
def qOS := u4 9 15 24 46
def qOT := u3 10 21 47
def qOU := u4 9 15 24 39
def qOV := u4 9 15 24 34
def qOW := u3 10 21 41
def qOX := u4 17 21 33 39
def qOY := u3 3 22 47
def qOZ := u3 3 22 41
def qOa := u4 2 24 33 46
def qOb := u4 3 9 21 41
def qOc := u4 2 24 34 39
def qOd := u4 3 9 21 47
def qOe := u3 24 32 47
def qOf := u3 24 34 40
def qOg := u4 14 24 33 46
def qOh := u4 3 15 21 41
def qOi := u4 14 24 34 39
def qOj := u4 3 15 21 47
def qOk := u4 9 15 32 41
def qOl := u4 2 7 34 46
def qOm := u4 9 15 32 47
def qOn := u4 8 23 34 39
def qOo := u4 1 34 40 46
def qOp := u3 7 15 40
def qOq := u4 1 14 34 46
def qOr := u4 8 17 34 39
def qOs := u4 7 34 40 46
def qOt := u3 1 9 40
def qOu := u4 2 22 33 41
def qOv := u4 2 22 39 47
def qOw := u4 8 32 41 47
def qOx := u4 21 33 39 48
def qOy := u4 10 14 33 41
def qOz := u4 10 14 39 47
def qP0 := u4 21 32 41 47
def qP1 := u4 16 33 39 48
def qP2 := u4 3 14 34 47
def qP3 := u4 3 14 41 46
def qP4 := u5 3 9 14 22 32
def qP5 := u5 2 10 15 21 32
def qP6 := u4 15 23 39 47
def qP7 := u4 15 23 33 41
def qP8 := u5 7 15 23 39 47
def qP9 := u5 3 7 15 39 47
def qPA := u5 3 15 23 39 47
def qPB := u5 3 7 23 39 47
def qPC := u5 7 15 23 33 41
def qPD := u5 3 7 15 33 41
def qPE := u5 3 15 23 33 41
def qPF := u5 3 7 23 33 41
def qPG := u4 7 15 39 47
def qPH := u4 7 15 34 47
def qPI := u4 7 15 41 46
def qPJ := u4 7 15 33 41
def qPK := u5 3 7 15 23 39
def qPL := u5 3 7 15 23 33
def qPM := u5 9 17 21 39 47
def qPN := u5 1 9 17 21 39
def qPO := u5 1 17 21 39 47
def qPP := u5 1 9 21 39 47
def qPQ := u5 9 17 21 33 41
def qPR := u5 1 9 17 21 33
def qPS := u5 1 17 21 33 41
def qPT := u5 1 9 21 33 41
def qPU := u4 9 17 34 39
def qPV := u4 9 17 33 46
def qPW := u5 1 9 17 21 47
def qPX := u5 1 9 17 21 41
def qPY := u5 2 7 17 33 46
def qPZ := u5 2 7 22 33 46
def qPa := u5 2 17 22 33 46
def qPb := u5 2 7 17 34 39
def qPc := u5 2 7 22 34 39
def qPd := u5 2 17 22 34 39
def qPe := u5 10 14 23 33 46
def qPf := u5 1 14 23 33 46
def qPg := u5 1 10 14 33 46
def qPh := u5 10 14 23 34 39
def qPi := u5 1 14 23 34 39
def qPj := u5 1 10 14 34 39
def qPk := u4 10 21 32 48
def qPl := u4 3 9 33 48
def qPm := u4 3 9 39 48
def qPn := u5 1 10 23 41 46
def qPo := u5 10 14 23 41 46
def qPp := u5 1 10 14 41 46
def qPq := u5 1 10 23 34 47
def qPr := u5 10 14 23 34 47
def qPs := u5 1 10 14 34 47
def qPt := u5 7 17 22 41 46
def qPu := u5 2 17 22 41 46
def qPv := u5 2 7 22 41 46
def qPw := u5 7 17 22 34 47
def qPx := u5 2 17 22 34 47
def qPy := u5 2 7 22 34 47
def qPz := u4 10 15 32 48
def qQ0 := u4 9 14 32 48
def qQ1 := u4 1 16 41 46
def qQ2 := u3 8 16 34
def qQ3 := u4 1 16 34 47
def qQ4 := u3 8 16 46
def qQ5 := u4 3 14 32 48
def qQ6 := u4 3 21 33 48
def qQ7 := u4 3 21 39 48
def qQ8 := u4 2 21 32 48
def qQ9 := u4 2 15 32 48
def qQA := u4 7 16 41 46
def qQB := u4 9 22 32 48
def qQC := u4 7 16 34 47
def qQD := u4 3 22 32 48
def qQE := u3 0 24 46
def qQF := u3 0 16 41
def qQG := u3 0 24 34
def qQH := u3 0 16 47
def qQI := u4 0 10 41 46
def qQJ := u4 0 10 34 47
def qQK := u4 0 22 41 46
def qQL := u4 0 22 34 47
def qQM := u4 3 15 21 33
def qQN := u3 0 33 48
def qQO := u4 3 15 21 39
def qQP := u3 0 39 48
def qQQ := u3 0 40 46
def qQR := u3 0 34 40
def qQS := u4 3 9 21 33
def qQT := u4 3 9 21 39
def qQU := u4 10 15 39 48
def qQV := u4 9 15 33 48
def qQW := u4 17 22 34 46
def qQX := u4 10 15 33 48
def qQY := u4 9 15 39 48
def qQZ := u3 1 7 41
def qQa := u4 23 34 40 46
def qQb := u3 1 7 47
def qQc := u4 9 22 39 48
def qQd := u4 10 23 34 46
def qQe := u4 9 22 33 48
def qQf := u4 17 34 40 46
def qQg := u4 3 14 34 46
def qQh := u4 1 21 34 46
def qQi := u4 9 15 34 39
def qQj := u4 0 9 15 47
def qQk := u4 0 9 15 34
def qQl := u4 0 9 15 41
def qQm := u4 0 9 15 46
def qQn := u4 1 21 41 47
def qQo := u3 1 9 32
def qRj := u4 3 23 33 46
def qRk := u4 3 23 34 39
def qRl := u4 7 16 22 33
def qRm := u4 7 16 22 39
def qRn := u3 16 22 47
def qRo := u3 16 22 41
def qRp := u4 1 10 16 33
def qRq := u4 1 10 16 39
def qRr := u3 10 16 47
def qRs := u3 10 16 41
def qRt := u4 2 24 33 41
def qRu := u4 2 24 39 47
def qRv := u4 14 24 33 41
def qRw := u4 14 24 39 47
def qRx := u3 3 8 33
def qRy := u4 10 23 33 41
def qRz := u4 3 15 32 41
def qS0 := u4 8 23 39 47
def qS1 := u3 3 8 39
def qS2 := u4 10 23 39 47
def qS3 := u4 3 15 32 47
def qS4 := u4 14 22 32 41
def qS5 := u4 14 22 32 47
def qS6 := u4 17 22 33 41
def qS7 := u4 9 21 32 41
def qS8 := u4 8 17 39 47
def qS9 := u4 17 22 39 47
def qSA := u4 9 21 32 47
def qSB := u4 2 10 32 41
def qSC := u4 2 10 32 47
def qSD := u5 2 10 22 33 46
def qSE := u5 2 14 22 41 46
def qSF := u5 2 22 33 41 46
def qSG := u5 2 10 22 34 39
def qSH := u5 2 14 22 34 47
def qSI := u5 2 22 34 39 47
def qSJ := u4 7 17 23 41
def qSK := u4 7 17 23 47
def qSL := u4 1 7 17 46
def qSM := u4 1 7 17 33
def qSN := u4 1 7 17 39
def qSO := u4 1 7 17 34
def qSP := u4 3 22 33 46
def qSQ := u4 2 21 34 47
def qSR := u4 3 22 34 39
def qSS := u4 2 21 41 46
def qST := u5 2 10 14 41 46
def qSU := u5 10 14 22 33 46
def qSV := u5 10 14 33 41 46
def qSW := u5 2 10 14 34 47
def qSX := u5 10 14 22 34 39
def qSY := u5 10 14 34 39 47
def qSZ := u4 1 17 23 41
def qSa := u4 1 17 23 47
def qSb := u4 1 7 23 46
def qSc := u4 1 7 23 33
def qSd := u4 1 7 23 39
def qSe := u4 1 7 23 34
def qSf := u5 7 15 23 34 39
def qSg := u5 3 7 15 34 39
def qSh := u5 3 15 23 34 39
def qSi := u5 3 7 23 34 39
def qSj := u5 7 15 23 33 46
def qSk := u5 3 7 15 33 46
def qSl := u5 3 15 23 33 46
def qSm := u5 3 7 23 33 46
def qSn := u5 3 15 23 34 47
def qSo := u5 7 15 23 34 47
def qSp := u5 3 7 23 34 47
def qSq := u5 3 7 15 34 47
def qSr := u5 3 15 23 41 46
def qSs := u5 7 15 23 41 46
def qSt := u5 3 7 23 41 46
def qSu := u5 3 7 15 41 46
def qSv := u5 1 9 17 34 47
def qSw := u5 9 17 21 34 47
def qSx := u5 1 17 21 34 47
def qSy := u5 1 9 21 34 47
def qSz := u5 1 9 17 41 46
def qT0 := u5 9 17 21 41 46
def qT1 := u5 1 17 21 41 46
def qT2 := u5 1 9 21 41 46
def qT3 := u5 1 9 21 34 39
def qT4 := u5 1 9 17 34 39
def qT5 := u5 1 17 21 34 39
def qT6 := u5 9 17 21 34 39
def qT7 := u5 1 9 21 33 46
def qT8 := u5 1 9 17 33 46
def qT9 := u5 1 17 21 33 46
def qTA := u5 9 17 21 33 46
def qTB := u4 16 21 32 41
def qTC := u4 9 14 33 46
def qTD := u5 1 10 33 41 46
def qTE := u4 1 14 33 46
def qTF := u4 17 33 41 46
def qTG := u4 16 21 32 47
def qTH := u4 9 14 34 39
def qTI := u5 1 10 34 39 47
def qTJ := u4 1 14 34 39
def qTK := u4 17 34 39 47
def qTL := u5 1 23 33 41 46
def qTM := u5 1 23 34 39 47
def qTN := u4 3 8 33 48
def qTO := u4 10 15 41 46
def qTP := u5 14 23 33 41 46
def qTQ := u4 10 23 41 46
def qTR := u4 7 33 41 46
def qTS := u4 3 8 39 48
def qTT := u4 10 15 34 47
def qTU := u5 14 23 34 39 47
def qTV := u4 10 23 34 47
def qTW := u4 7 34 39 47
def qTX := u4 8 21 33 48
def qTY := u4 9 22 41 46
def qTZ := u5 2 17 33 41 46
def qTa := u4 17 22 41 46
def qTb := u4 1 33 41 46
def qTc := u4 8 21 39 48
def qTd := u4 9 22 34 47
def qTe := u5 2 17 34 39 47
def qTf := u4 17 22 34 47
def qTg := u4 1 34 39 47
def qTh := u5 7 17 33 41 46
def qTi := u5 7 17 34 39 47
def qTj := u4 3 16 32 41
def qTk := u4 2 15 33 46
def qTl := u5 7 22 33 41 46
def qTm := u4 2 7 33 46
def qTn := u4 23 33 41 46
def qTo := u4 3 16 32 47
def qTp := u4 2 15 34 39
def qTq := u5 7 22 34 39 47
def qTr := u4 2 7 34 39
def qTs := u4 23 34 39 47
def qTt := u4 2 10 41 46
def qTu := u4 7 16 24 39
def qTv := u4 2 10 34 47
def qTw := u4 7 16 24 33
def qTx := u4 14 22 41 46
def qTy := u4 1 9 24 39
def qTz := u4 1 16 24 39
def qU0 := u4 14 22 34 47
def qU1 := u4 1 9 24 33
def qU2 := u4 1 16 24 33
def qU3 := u4 2 10 33 46
def qU4 := u4 0 8 23 47
def qU5 := u4 2 10 34 39
def qU6 := u4 0 8 23 41
def qU7 := u4 14 22 33 46
def qU8 := u4 0 9 17 47
def qU9 := u4 0 8 17 47
def qUA := u4 14 22 34 39
def qUB := u4 0 9 17 41
def qUC := u4 0 8 17 41
def qUD := u4 0 22 33 41
def qUE := u4 0 22 39 47
def qUF := u3 2 15 46
def qUG := u3 2 15 34
def qUH := u4 0 10 33 41
def qUI := u4 0 10 39 47
def qUJ := u4 1 16 33 41
def qUK := u4 1 14 33 41
def qUL := u4 1 16 39 47
def qUM := u4 1 14 39 47
def qUN := u4 8 23 40 46
def qUO := u4 8 23 34 40
def qUP := u4 2 10 33 48
def qUQ := u4 7 16 33 41
def qUR := u4 2 7 33 41
def qUS := u4 3 16 33 48
def qUT := u4 3 15 33 48
def qUU := u4 7 16 39 47
def qUV := u4 2 7 39 47
def qUW := u4 3 16 39 48
def qUX := u4 3 15 39 48
def qUY := u4 8 17 40 46
def qUZ := u4 8 17 34 40
def qUa := u4 14 22 33 48
def qUb := u3 0 23 34
def qUc := u3 8 14 33
def qUd := u3 0 23 46
def qUe := u3 8 14 39
def qUf := u4 0 9 17 39
def qUg := u3 0 17 34
def qUh := u3 2 8 33
def qUi := u4 0 9 17 33
def qUj := u3 0 17 46
def qUk := u3 2 8 39
def qUl := u4 1 21 34 47
def qUm := u4 1 21 41 46
def b06 := 0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f
def b07 := 0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f
def b08 := 0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f
def b09 := 0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f
def b0P := 0x7ef9edfbf7effefbf4fdfbf7effcf87efdfbf7efdffefbf1fbf7effefcf7e9fbf7ff3dfaf2fdfbf7febcf8
def b0Q := 0x7efafdfbf7effe7bf2fdfbf7fefd787efdfbf7efdffefbf1fbf7effefcf7e9fbf7ff3dfaf2fdfbf7febcf8
def m01 := 0x20400000000810200000000408000000000000000020408000000810004000000400102000000204080
def m02 := 0x1000400000000010200000000408100000000000001000408000000010204000000408002000000204080
def m03 := 0x1020400000000810000000000400100000000000000020408000000800204000000408100000000204001
def m04 := 0x20400000000810200000000408000000000000000020008000000800004000000000102000000204080
def m05 := 0x20400000000810200000000408000000000000000020408000000800004000000400100000000204000
def m06 := 0x20400000000810200000000408000000000000000020408000000810000000000400002000000200080
def m07 := 0x20400000000810200000000408000000000000000000408000000010004000000400002000000204080
def m08 := 0x20400000000800200000000408100000000000000000408000000010200000000408002000000200080
def m09 := 0x20400000000810200000000408000000000000000000408000000010200000000408002000000200080
def m0A := 0x1020400000000800200000000408000000000000000020008000000800204000000008100000000204000
def m0B := 0x20400000000810200000000408000000000000000020008000000800204000000008100000000204000
def m0C := 0x1000400000000810200000000008100000000000001020008000000800204000000008102000000204080
def m0D := 0x1020400000000800200000000008100000000000000020408000000810004000000400102000000204080
def m0E := 0x1020000000000800200000000408100000000000000020408000000810004000000400102000000204080
def m0H := 0x1020400000000810000000000400100000000000000020408000000800004000000400100000000204000
def m0I := 0x1020000000000010200000000408100000000000001020008000000800204000000008102000000204080
def m0J := 0x1020400000000810000000000008100000000000000020408000000810200000000408002000000200081
def m0K := 0x1020000000000810200000000400100000000000000020408000000810200000000408002000000200081
def m0L := 0x20400000000800200000000408100000000000001020000000000800004000000000102000000004080
def m0M := 0x20400000000810200000000408000000000000001020000000000800004000000000102000000004080
def m0N := 0x20400000000810200000000408000000000000001020000000000800204000000008002000000004080
def m0O := 0x20400000000800200000000408100000000000001000008000000000204000000008002000000204080
def m0P := 0x20400000000810200000000408000000000000000020400000000800004000000400100000000004001
def m0Q := 0x1020400000000800200000000408000000000000000020408000000810000000000400002000000200080
def m0R := 0x1000400000000010200000000408100000000000000000408000000010004000000400002000000204080
def m0S := 0x20400000000800200000000408100000000000000020008000000800004000000000102000000204080
def m0T := 0x1000400000000810200000000408000000000000000020408000000800004000000400100000000204000
def m0U := 0x20400000000810200000000408000000000000001000008000000000204000000008002000000204080
def m0W := 0x20400000000810200000000408000000000000001000400000000010004000000400002000000004080
def m0X := 0x20400000000810200000000408000000000000001000400000000000204000000408002000000004080
def m0Y := 0x20400000000800200000000408100000000000001000408000000010204000000408002000000204080
def m0Z := 0x20400000000800200000000408100000000000000000408000000010004000000400002000000204080
def m0a := 0x20400000000810200000000400100000000000000000408000000010004000000400002000000204080
def m0b := 0x20400000000810000000000408100000000000000000408000000010004000000400002000000204080
def m0c := 0x1000000000000010200000000008100000000000000020408000000800004000000400002000000204080
def m0d := 0x20400000000800000000000400100000000000000020408000000800200000000408100000000200001
def m0e := 0x1000400000000000200000000408000000000000001000008000000010204000000008002000000204080
def m0f := 0x1020000000000810200000000008100000000000000020008000000800000000000000002000000200080
def m0g := 0x1020400000000810000000000400100000000000000020408000000810000000000400002000000200080
def m0h := 0x1020400000000810200000000408100000000000000020408000000800204000000408002000000204080
def m0i := 0x1000400000000010200000000408100000000000000020008000000800004000000000102000000204080
def m0j := 0x1020400000000010200000000408000000000000000020408000000800004000000400100000000204000
def m0k := 0x1020400000000800200000000408000000000000000020408000000800004000000400100000000204000
def m0l := 0x1020000000000810000000000000100000000000000020408000000800004000000400002000000204080
def m0m := 0x1020000000000810200000000008100000000000001020400000000800204000000408002000000004081
def m0n := 0x1020400000000800200000000408000000000000000020400000000810000000000400002000000000081
def m0o := 0x20400000000810200000000408000000000000000020400000000810000000000400002000000000081
def m0p := 0x1020400000000800200000000408000000000000000020408000000800204000000408100000000204001
def m0q := 0x20400000000810200000000408000000000000000020400000000800200000000408002000000000081
def m0r := 0x20400000000810200000000408000000000000000020400000000800204000000408000000000004001
def m0s := 0x1020400000000800200000000408000000000000000020408000000800200000000408000000000200001
def m0t := 0x20400000000810200000000408000000000000000020408000000800200000000408000000000200001
def m0u := 0x1000400000000810200000000008100000000000001020000000000800004000000000102000000004080
def m0v := 0x1020000000000010200000000408100000000000001020000000000800004000000000102000000004080
def m0w := 0x1000000000000800200000000008100000000000001020000000000800004000000008102000000204080
def m0x := 0x1020000000000000200000000008100000000000001020000000000800004000000008102000000204080
def m0y := 0x1000000000000800200000000008100000000000001020008000000800204000000000102000000004080
def m0z := 0x1020000000000000200000000008100000000000001020008000000800204000000000102000000004080
def m10 := 0x1000400000000810200000000008100000000000000020008000000800004000000000102000000204080
def m11 := 0x1020000000000010200000000408100000000000000020008000000800004000000000102000000204080
def m12 := 0x1000400000000810200000000008100000000000001020000000000800204000000008002000000004080
def m13 := 0x1020000000000010200000000408100000000000001020000000000800204000000008002000000004080
def m14 := 0x1000400000000810200000000408000000000000000020400000000800004000000400100000000004001
def m15 := 0x1020400000000010200000000408000000000000000020400000000800004000000400100000000004001
def m16 := 0x20400000000810200000000400100000000000001020008000000800204000000008102000000204080
def m17 := 0x20400000000810000000000408100000000000001020008000000800204000000008102000000204080
def m18 := 0x1000400000000810200000000408000000000000000020408000000810000000000400002000000200080
def m19 := 0x1020400000000010200000000408000000000000000020408000000810000000000400002000000200080
def m1A := 0x20400000000810200000000400100000000000000020008000000800004000000000102000000204080
def m1B := 0x20400000000810000000000408100000000000000020008000000800004000000000102000000204080
def m1C := 0x1000400000000810200000000008100000000000000000408000000010200000000408002000000200080
def m1D := 0x1020000000000010200000000408100000000000000000408000000010200000000408002000000200080
def m1E := 0x1000400000000810200000000408000000000000000020408000000810200000000408002000000200081
def m1F := 0x1020400000000010200000000408000000000000000020408000000810200000000408002000000200081
def m1G := 0x1020400000000810000000000008100000000000000020008000000800204000000008100000000204000
def m1H := 0x1020000000000810200000000400100000000000000020008000000800204000000008100000000204000
def m1b := 0x1000400000000800200000000008000000000000000020008000000010200000000400002000000200080
def m1d := 0x1020000000000000200000000408000000000000000020008000000010200000000400002000000200080
def m1e := 0x1000400000000800200000000008000000000000000000408000000810000000000008002000000200080
def m1g := 0x1020000000000000200000000408000000000000000000408000000810000000000008002000000200080
def m2A := 0x20400000000800200000000408100000000000001000400000000010004000000400002000000004080
def m2B := 0x20400000000810200000000400100000000000001000400000000010004000000400002000000004080
def m2C := 0x20400000000810000000000408100000000000001000400000000010004000000400002000000004080
def m2D := 0x1000400000000010200000000408100000000000001000400000000010004000000400002000000004080
def m2E := 0x1000400000000010200000000408100000000000001020000000000800204000000008002000000004080
def m2F := 0x20400000000810200000000400100000000000001000400000000000204000000408002000000004080
def m2G := 0x1000400000000010200000000408100000000000001000400000000000204000000408002000000004080
def m2H := 0x20400000000810000000000408100000000000001000400000000000204000000408002000000004080
def m2I := 0x20400000000810200000000400100000000000001000008000000000204000000008002000000204080
def m2J := 0x20400000000810000000000408100000000000001000008000000000204000000008002000000204080
def m2K := 0x20400000000800200000000408100000000000001020000000000800204000000008002000000004080
def m2L := 0x20400000000800200000000408100000000000001000400000000000204000000408002000000004080
def m2M := 0x20000000000800200000000400100000000000000000408000000800004000000008002000000204080
def m2N := 0x20400000000800000000000008100000000000000000408000000800004000000008002000000204080
def m2O := 0x20400000000800200000000408000000000000000000408000000800004000000008002000000204080
def m2P := 0x20000000000800200000000400100000000000000020008000000000204000000400002000000204080
def m2Q := 0x20400000000800000000000008100000000000000020008000000000204000000400002000000204080
def m2R := 0x20400000000800200000000408000000000000000020008000000000204000000400002000000204080
def m2S := 0x1000000000000010200000000008100000000000001000408000000810004000000008002000000004080
def m2T := 0x1000000000000010200000000008100000000000001020000000000010204000000400002000000204080
def m2U := 0x1020400000000810000000000008100000000000000020408000000810000000000400002000000200080
def m2V := 0x1020000000000810200000000400100000000000000020408000000810000000000400002000000200080
def m2W := 0x1000400000000010200000000008100000000000000020408000000800004000000400002000000204080
def m2X := 0x1000000000000010200000000408100000000000000020408000000800004000000400002000000204080
def m2Y := 0x1020000000000810200000000008100000000000000020008000000800004000000400002000000004080
def m2Z := 0x1020000000000810200000000008100000000000000020400000000800004000000400002000000200080
def m2a := 0x1000000000000010200000000008100000000000000020408000000800004000000400002000000004080
def m2b := 0x1020000000000810000000000000100000000000000020400000000800004000000400002000000204080
def m2c := 0x1000000000000010000000000000100000000000000020408000000800000000000000002000000204080
def m2d := 0x1020000000000810200000000008100000000000000020408000000800000000000400002000000004080
def m2e := 0x1020000000000810200000000008100000000000000020400000000800004000000000002000000204080
def m2f := 0x1000000000000010200000000008100000000000000020400000000800004000000400002000000204080
def m2g := 0x1020000000000810000000000000100000000000000020408000000800004000000400002000000004080
def m2h := 0x1000000000000010000000000000100000000000000020008000000800004000000400002000000200080
def m2i := 0x1020400000000800200000000408000000000000000020008000000800200000000400002000000004080
def m2j := 0x1020400000000800200000000408000000000000000020408000000800004000000408002000000200080
def m2k := 0x1020400000000800200000000408000000000000000020408000000800200000000400002000000204080
def m2l := 0x1020400000000800200000000408000000000000000020400000000800004000000008002000000200080
def m2m := 0x20400000000800200000000408100000000000000020008000000800200000000400002000000004080
def m2n := 0x20400000000800200000000408100000000000000020408000000800004000000008002000000204080
def m2o := 0x20400000000800200000000408100000000000000020008000000800204000000400002000000204080
def m2p := 0x20400000000800200000000408100000000000000020400000000800004000000008002000000200080
def m2q := 0x1020400000000810200000000408100000000000000020408000000810004000000400102000000204080
def m2r := 0x1000000000000010200000000008100000000000000000408000000010004000000408000000000200080
def m2s := 0x1020000000000800200000000408100000000000000020400000000800004000000400002000000204080
def m2t := 0x1020400000000800200000000008100000000000000020400000000800004000000400002000000204080
def m2u := 0x1020000000000800200000000408100000000000000020008000000810000000000000102000000200080
def m2v := 0x1020400000000800200000000008100000000000000020008000000810000000000000102000000200080
def m2w := 0x1020000000000810000000000000100000000000000020008000000800004000000408100000000204080
def m2x := 0x1020000000000800200000000408100000000000000020408000000800004000000400002000000004080
def m2y := 0x1020400000000800200000000008100000000000000020408000000800004000000400002000000004080
def m2z := 0x1020000000000810000000000000100000000000000020008000000000204000000400100000000204000
def m30 := 0x1000000000000010200000000008100000000000000020408000000010204000000400002000000200080
def m31 := 0x1000000000000010200000000008100000000000000000408000000810000000000408002000000204080
def m32 := 0x1020000000000810000000000000100000000000000000408000000800004000000008100000000204000
def m33 := 0x1020000000000810000000000000100000000000000020408000000800204000000000102000000204000
def m34 := 0x1000000000000010200000000008100000000000000000408000000010200000000400002000000204000
def m35 := 0x20400000000810200000000400100000000000000000408000000010200000000408002000000200080
def m36 := 0x20400000000810000000000408100000000000000000408000000010200000000408002000000200080
def m37 := 0x1020000000000800200000000008100000000000001020000000000000204000000408000000000000081
def m38 := 0x1020000000000800200000000008100000000000001000400000000800200000000008002000000004001
def m39 := 0x1020000000000800000000000008100000000000000020400000000810000000000408002000000200081
def m3A := 0x1020000000000800200000000000100000000000000020400000000810000000000408002000000200081
def m3B := 0x1020000000000800000000000008100000000000000020408000000810200000000400002000000000081
def m3C := 0x1020000000000800200000000000100000000000000020408000000810200000000400002000000000081
def m3D := 0x1000000000000810000000000008100000000000000020408000000800004000000400002000000204080
def m3E := 0x1020000000000010200000000000100000000000000020408000000800004000000400002000000204080
def m3F := 0x1020000000000810000000000000100000000000000020400000000800200000000400102000000204001
def m3G := 0x1020000000000810000000000000100000000000000020408000000800004000000408100000000000081
def m3H := 0x1020000000000810000000000400100000000000000020408000000800004000000400002000000204080
def m3I := 0x1020400000000810000000000000100000000000000020408000000800004000000400002000000204080
def m3J := 0x1020400000000810000000000008100000000000000020400000000810000000000400002000000000081
def m3K := 0x1020000000000810200000000400100000000000000020400000000810000000000400002000000000081
def m3L := 0x1000400000000810200000000408000000000000000020008000000800204000000008100000000204000
def m3M := 0x1020400000000010200000000408000000000000000020008000000800204000000008100000000204000
def m3N := 0x1020400000000810000000000008100000000000000020400000000800200000000408002000000000081
def m3O := 0x1020400000000800200000000408000000000000000020400000000800200000000408002000000000081
def m3P := 0x1020000000000810200000000400100000000000000020400000000800200000000408002000000000081
def m3Q := 0x1020400000000800200000000408000000000000000020400000000800204000000408000000000004001
def m3R := 0x1000400000000810200000000408000000000000000020400000000800204000000408000000000004001
def m3S := 0x1020400000000010200000000408000000000000000020400000000800204000000408000000000004001
def m3T := 0x1000400000000810200000000408000000000000000020408000000800200000000408000000000200001
def m3U := 0x1020400000000010200000000408000000000000000020408000000800200000000408000000000200001
def m3V := 0x1020000000000000200000000408000000000000000020408000000800004000000408000000000200080
def m3W := 0x1000400000000800200000000008000000000000000020408000000800004000000408000000000200080
def m3X := 0x20400000000800200000000408000000000000000020408000000800004000000408000000000200080
def m3Y := 0x1020000000000000200000000408000000000000000020408000000800200000000400002000000204000
def m3Z := 0x1000400000000800200000000008000000000000000020408000000800200000000400002000000204000
def m3a := 0x20400000000800200000000408000000000000000020408000000800200000000400002000000204000
def m3b := 0x1020400000000810000000000400100000000000000020400000000800200000000408002000000000081
def m3c := 0x1020400000000810000000000400100000000000000020400000000800204000000408000000000004001
def m3d := 0x1020400000000810000000000400100000000000000020400000000800004000000400100000000004001
def m3e := 0x1020400000000800200000000408000000000000000020400000000800004000000400100000000004001
def v00 : Nat × List Menu := (0,[])
def v01 : Nat × List Menu := (m0D,[(40,[q0x,q0g,q2C,q3L,q0Q]),(32,[q0l,q0f,q29,q3M,q0N]),(24,[q1a,q11,q0e,q0F,q2M]),(16,[q0z,q0Y,q1b,q0C,q2N]),(56,[q6j,q7g,q3q,q8T,q8U,q8V,q9W,q3B]),(48,[q6k,q7f,q3o,q8W,q8X,q8Y,q9X,q3Q])])
def v02 : Nat × List Menu := (m0E,[(40,[q0w,q0g,q2D,q3N,q0R]),(32,[q0k,q0f,q2B,q3O,q0M]),(24,[q1h,q11,q0h,q0H,q2A]),(16,[q0z,q0d,q1i,q0G,q2E]),(56,[q66,q7N,q3p,q8T,q8U,q8V,q9W,q3P]),(48,[q6W,q7M,q3n,q8W,q8X,q8Y,q9X,q3X])])
def v03 : Nat × List Menu := (m01,[(40,[q0w,q1O,q05,q0X,q1c]),(32,[q0k,q1K,q04,q0W,q1X]),(24,[q07,q1B,q0e,q21,q0p]),(16,[q1C,q0Y,q06,q1w,q0m]),(56,[q30,q1T,q3p,q12,q2b,q5w,q3d,q3B]),(48,[q1S,q2i,q3n,q3A,q0t,q5x,q3b,q3Q])])
def v04 : Nat × List Menu := (m01,[(40,[q0x,q1L,q07,q0b,q1e]),(32,[q0l,q1D,q06,q0a,q1Z]),(24,[q05,q1I,q0h,q27,q0r]),(16,[q1J,q0d,q04,q20,q0o]),(56,[q30,q1T,q3q,q12,q2b,q5y,q3c,q3P]),(48,[q1S,q2i,q3o,q3A,q0t,q5z,q3a,q3X])])
def v05 : Nat × List Menu := (m05,[(24,[q3i,q4L,q05,q0X]),(16,[q3U,q3h,q5Y,q04,q0W]),(48,[q31,q5R,q62,q2i,q3Q]),(56,[q4c,q3z,q8v,q4u,q30,q3B]),(32,[q0V,q1C,q1D,q06,q3V,q1w]),(40,[q0U,q28,q0q,q1B,q1L,q07,q3W,q21])])
def v06 : Nat × List Menu := (m02,[(56,[q4C,q2z,q0A,q00,q0E]),(48,[q3u,q2g,q0D,q0B,q01]),(40,[q0Z,q6h,q0y,q1W,q1H]),(32,[q0n,q1V,q0I,q6i,q1G]),(24,[qF7,q5o,q9v,q4v,qCp,q94,qBB,q7o]),(16,[qF8,qCq,q95,q9w,qBC,q96,q4w,q5n])])
def v07 : Nat × List Menu := (m02,[(56,[q4M,q2y,q0A,q00,q0E]),(48,[q2e,q41,q0D,q0B,q01]),(40,[q0c,q6h,q0s,q1W,q1H]),(32,[q0i,q1V,q0J,q6i,q1G]),(24,[qF9,q65,qAK,q5A,qBY,q87,qCr,q9M]),(16,[qAL,qBZ,q9Q,qFA,qCs,q9N,q5B,q64])])
def v08 : Nat × List Menu := (m0C,[(56,[q03,q1P,q0A,q00,q0E]),(48,[q02,q1Y,q0D,q0B,q01]),(24,[q0j,q0F,q5u,q1a,q2M]),(16,[q5c,q1b,q10,q0C,q2N]),(40,[q6e,q2f,q1z,q7m,q36,q2h,q8R,qG5]),(32,[q67,q2U,q1t,q7e,q2d,q2G,qG6,q8S])])
def v09 : Nat × List Menu := (m0I,[(56,[q03,q1P,q0A,q00,q0E]),(48,[q02,q1Y,q0D,q0B,q01]),(24,[q0q,q0H,q69,q1h,q2A]),(16,[q5r,q1i,q15,q0G,q2E]),(40,[q6p,q3I,q1z,q86,q3S,q2h,q8q,qGu]),(32,[q6a,q35,q1t,q7k,q2x,q2G,qGv,q8s])])
def v0A : Nat × List Menu := (m06,[(32,[q5Q,q8c,q06,q1w]),(40,[q8d,qAr,q8n,q07,q21]),(48,[qE7,q8u,qAI,qDm,q1S,q5x]),(56,[qBA,qGC,qAJ,q1T,q5w]),(24,[q0K,q05,q0w,q0h,q0X,q03]),(16,[q0L,q22,q0J,q0k,q0d,q04,q02,q0W])])
def v0B : Nat × List Menu := (m06,[(32,[q4I,q7t,q04,q20]),(40,[q7G,q9x,q8N,q05,q27]),(48,[qE6,q8t,q9s,qDm,q1S,q5z]),(56,[qAn,qGA,qAH,q1T,q5y]),(24,[q0K,q07,q0x,q0e,q0b,q03]),(16,[q0L,q22,q0I,q0l,q0Y,q06,q02,q0a])])
def v0C : Nat × List Menu := (m07,[(16,[q5S,q6R,q06,q0m]),(24,[q5g,q6v,q8n,q07,q0p]),(48,[q32,q5G,q7u,q6Q,q3A,q3n]),(56,[q4D,q4z,q74,q2b,q3p]),(40,[q0U,q1I,q1O,q05,q1c,q3V]),(32,[q0V,q3k,q0j,q1J,q1K,q04,q3W,q1X])])
def v0D : Nat × List Menu := (m07,[(16,[q5l,q6S,q04,q0o]),(24,[q5f,q6w,q8N,q05,q0r]),(48,[q31,q5H,q7u,q62,q3A,q3o]),(56,[q3z,q4u,q75,q2b,q3q]),(40,[q0U,q1B,q1L,q07,q1e,q3V]),(32,[q0V,q3k,q0q,q1C,q1D,q06,q3W,q1Z])])
def v0E : Nat × List Menu := (m04,[(40,[q8a,qB8,q05,q1c]),(32,[q60,q9t,q5Y,q04,q1X]),(48,[q8t,q9s,qBV,q0t,q3b]),(56,[qAn,qCU,qAH,qBu,q12,q3d]),(16,[q0L,q0l,q0Y,q06,q03,q0m]),(24,[q0K,q1A,q0I,q07,q0x,q0e,q02,q0p])])
def v0F : Nat × List Menu := (m04,[(40,[q8b,qB9,q07,q1e]),(32,[q61,q9u,q6X,q06,q1Z]),(48,[q8u,qAI,qBW,q0t,q3a]),(56,[qBA,qCV,qAJ,qBu,q12,q3c]),(16,[q0L,q0k,q0d,q04,q03,q0o]),(24,[q0K,q1A,q0J,q05,q0w,q0h,q02,q0r])])
def v0G : Nat × List Menu := (m05,[(24,[q3l,q4E,q07,q0b]),(16,[q3f,q3g,q6X,q06,q0a]),(48,[q32,q5Z,q6Q,q2i,q3X]),(56,[q4m,q4D,q8v,q4z,q30,q3P]),(32,[q0V,q1J,q1K,q04,q3V,q20]),(40,[q0U,q28,q0j,q1I,q1O,q05,q3W,q27])])
def v0H : Nat × List Menu := (m08,[(56,[q2j,q6g,q2Z,q0R]),(48,[q1u,q5I,q2K,q0M]),(24,[q1y,q7A,q4y,q43,q5w]),(16,[q4F,qBK,q79,q2m,q1r,q5x]),(40,[q0S,q1Y,q3L,q0y,q2z,q0Q]),(32,[q0T,q63,q3z,q0k,q1P,q3M,q0n,q2g,q0N])])
def v0I : Nat × List Menu := (m08,[(56,[q2O,q5p,q2a,q0Q]),(48,[q1m,q4P,q2L,q0N]),(24,[q1s,q7A,q3v,q4x,q5y]),(16,[q3w,qBK,q79,q1j,q2v,q5z]),(40,[q0S,q1Y,q3N,q2y,q0s,q0R]),(32,[q0T,q4D,q5J,q0l,q1P,q3O,q2e,q0i,q0M])])
def v0J : Nat × List Menu := (m09,[(16,[q6f,q2m,q0a,q4Z]),(24,[q5U,q4y,qAN,q0b,q3x]),(48,[q5m,q4h,qDp,q6s,q2b,q3n]),(56,[q5C,q76,q73,q3A,q3p]),(40,[q0S,q5u,q5N,q0X,q6V,q1c]),(32,[q0T,q4e,q3r,q5c,q52,q0W,q57,q1X])])
def v0K : Nat × List Menu := (m09,[(16,[q6q,q2v,q0W,q4a]),(24,[q5j,q4x,qAO,q0X,q3y]),(48,[q50,q4g,qDp,q6r,q2b,q3o]),(56,[q5W,q6Z,q72,q3A,q3q]),(40,[q0S,q69,q5e,q0b,q6V,q1e]),(32,[q0T,q4e,q3s,q5r,q5M,q0a,q57,q1Z])])
def v0L : Nat × List Menu := (m0J,[(56,[q1U,q02,q09,q0v,q14]),(48,[q1d,q03,q13,q08,q0u]),(24,[q10,q0Q,q5N,q2C,q3L]),(16,[q52,q29,q0j,q0N,q3M]),(40,[q8y,q55,q6u,q2f,q6e,q7v,q9d,qDz]),(32,[q91,q4H,q6t,q2U,q67,q7w,qE3,q9b])])
def v0M : Nat × List Menu := (m0K,[(56,[q1U,q02,q09,q0v,q14]),(48,[q1d,q03,q13,q08,q0u]),(24,[q15,q0R,q5e,q2D,q3N]),(16,[q5M,q2B,q0q,q0M,q3O]),(40,[q8z,q54,q6u,q3I,q6p,q7v,q9e,qE0]),(32,[q90,q4G,q6t,q35,q6a,q7w,qE2,q9a])])
def v0N : Nat × List Menu := (m0A,[(56,[q6g,q2j,q0H,q2n]),(48,[q5I,q1u,q0G,q1p]),(24,[q43,q3R,q25,q1y,q3a]),(16,[q1r,q9J,q34,q2c,q4F,q3c]),(40,[q0T,q1d,q2M,q0F,q0y,q3Y]),(32,[q0S,q4A,q31,q0d,q1U,q2N,q0n,q3C,q0C])])
def v0O : Nat × List Menu := (m0A,[(56,[q5p,q2O,q0F,q2R]),(48,[q4P,q1m,q0C,q1g]),(24,[q3v,q3R,q1s,q1q,q3b]),(16,[q1j,q9J,q34,q3w,q2J,q3d]),(40,[q0T,q1d,q2A,q0H,q3Z,q0s]),(32,[q0S,q32,q3e,q0Y,q1U,q2E,q3D,q0i,q0G])])
def v0P : Nat × List Menu := (m0B,[(16,[q2p,q2J,q0o,q4a]),(24,[q5L,q1q,qAl,q0r,q3y]),(48,[q5q,q6r,qDq,q50,q2i,q3B]),(56,[q6Z,q4n,q5W,q30,q3Q]),(40,[q0T,q69,q5e,q0p,q21,q6V]),(32,[q0S,q5k,q3s,q5r,q5M,q0m,q57,q1w])])
def v0Q : Nat × List Menu := (m0B,[(16,[q3H,q2c,q0m,q4Z]),(24,[q5a,q25,qAm,q0p,q3x]),(48,[q6L,q6s,qDq,q5m,q2i,q3P]),(56,[q76,q5X,q5C,q30,q3X]),(40,[q0T,q5u,q5N,q0r,q27,q6V]),(32,[q0S,q5k,q3r,q5c,q52,q0o,q57,q20])])
def v0R : Nat × List Menu := (m03,[(56,[q3t,q3Z,q09,q0v,q14]),(48,[q3D,q4B,q13,q08,q0u]),(40,[q0J,q5T,q0s,q1W,q1R]),(32,[q0i,q1V,q0c,q5V,q1Q]),(24,[qFn,qBg,qBN,q4t,qCu,q97,qCx,qAf]),(16,[qBO,qCt,q9z,qFo,qCv,qAd,q5P,qBc])])
def v0S : Nat × List Menu := (m03,[(56,[q3j,q3Y,q09,q0v,q14]),(48,[q40,q3C,q13,q08,q0u]),(40,[q0I,q5T,q0y,q1W,q1R]),(32,[q0n,q1V,q0Z,q5V,q1Q]),(24,[qFp,qBi,qBL,q4s,qCy,qAg,qBy,q98]),(16,[qFq,qCw,qAe,qBM,qBx,q9y,q5O,qBe])])
def v0T : Nat × List Menu := (m0H,[(56,[q4c,q4u,q13,q08]),(48,[q31,q5R,q09,q14]),(16,[q3U,qBx,q3g,q3h,q5P]),(24,[q3i,qGc,qBy,q4E,q4L,q4t]),(32,[q0V,q0z,q1V,q0c,q0Z,q1Q]),(40,[q0U,q1m,q1u,q02,q11,q1W,q0J,q0I,q1R])])
def v0W : Nat × List Menu := (m0a,[(56,[q4D,q74,q0R,q18]),(48,[q5G,q6Q,q16,q0M]),(16,[q5S,q6R,q06,q0m]),(24,[q5g,q6v,q8n,q07,q0p]),(40,[q3U,q0U,q71,q0y,q0w,q1I,q0g,q0c,q3V]),(32,[q0V,q0n,q0k,q2O,q3k,q1J,q0f,q0J,q3W])])
def v0X : Nat × List Menu := (m0b,[(56,[q3z,q75,q0Q,q19]),(48,[q5H,q62,q17,q0N]),(16,[q5l,q6S,q04,q0o]),(24,[q5f,q6w,q8N,q05,q0r]),(40,[q3f,q0U,q6Y,q0s,q0x,q1B,q0g,q3V,q0Z]),(32,[q0V,q0i,q0l,q3k,q2j,q1C,q0f,q3W,q0I])])
def v0Y : Nat × List Menu := (m0T,[(56,[q4c,q4u,q1N,q0C]),(48,[q31,q5R,q0F,q1M]),(24,[q3i,q4L,q05,q0X]),(16,[q3U,q3h,q5Y,q04,q0W]),(32,[q0V,q3e,q0i,q0Y,q0z,q1D,q3V,q0Z]),(40,[q5S,q0U,q0s,q0e,q28,q1u,q11,q1L,q3W,q0I])])
def v0Z : Nat × List Menu := (m0j,[(56,[q4m,q4z,q1F,q0G]),(48,[q32,q5Z,q0H,q1E]),(24,[q3l,q4E,q07,q0b]),(16,[q3f,q3g,q6X,q06,q0a]),(32,[q0V,q4A,q0n,q0d,q0z,q1K,q0c,q3V]),(40,[q5l,q0U,q0y,q0h,q1m,q28,q11,q1O,q0J,q3W])])
def v0a : Nat × List Menu := (m0u,[(48,[q0g,q0B,q0P,q01]),(40,[qA9,qAD,q1z,q8S]),(56,[q7I,q0f,q0A,q0O,q00]),(32,[qEU,qAB,qEV,q1t,q8R]),(24,[q1a,q4I,q1I,q6F,q0F]),(16,[q1b,q1J,q5v,q3r,q0C])])
def v0b : Nat × List Menu := (m0v,[(48,[q0g,q0B,q0P,q01]),(40,[qAA,qAE,q1z,q8s]),(56,[q7I,q0f,q0A,q0O,q00]),(32,[qEW,qAC,qEV,q1t,q8q]),(24,[q1h,q5Q,q1B,q6G,q0H]),(16,[q1i,q1C,q5K,q3s,q0G])])
def v0c : Nat × List Menu := (m0M,[(40,[q20,q1c]),(56,[q1J,q1K,q0w]),(48,[q1I,q1O,q0k]),(32,[qAl,q27,q1X]),(16,[q06,q4V,q1w]),(24,[q07,q2r,q4W,q21])])
def v0d : Nat × List Menu := (m0M,[(40,[q1w,q1e]),(56,[q1C,q1D,q0x]),(48,[q1B,q1L,q0l]),(32,[qAm,q21,q1Z]),(16,[q04,q4V,q20]),(24,[q05,q2r,q4W,q27])])
def v0e : Nat × List Menu := (m02,[(56,[q4M,q2y,q0A,q00,q0E]),(48,[q2e,q41,q0D,q0B,q01]),(40,[q0Z,q6h,q0y,q1W,q1H]),(32,[q0n,q1V,q0I,q6i,q1G]),(24,[qF7,q5o,q9v,q4v,qBY,q87,qCr,q9M]),(16,[qF8,qBZ,q9Q,q9w,qCs,q9N,q4w,q5n])])
def v0f : Nat × List Menu := (m02,[(56,[q4C,q2z,q0A,q00,q0E]),(48,[q3u,q2g,q0D,q0B,q01]),(40,[q0c,q6h,q0s,q1W,q1H]),(32,[q0i,q1V,q0J,q6i,q1G]),(24,[qF9,q65,qAK,q5A,qCp,q94,qBB,q7o]),(16,[qAL,qCq,q95,qFA,qBC,q96,q5B,q64])])
def v0g : Nat × List Menu := (m16,[(56,[q1v,q1P,q2Z,q0R,q18]),(48,[q1o,q1Y,q16,q2K,q0M]),(24,[q02,q21,q4J,q07,q0p]),(16,[q4K,q06,q03,q1w,q0m]),(40,[qBL,qGw,q92,q3F,qAa,q2h,q7s,q4s]),(32,[qBM,qGy,q88,q3E,qAb,q2G,q5O,qC1])])
def v0h : Nat × List Menu := (m17,[(56,[q26,q1P,q2a,q0Q,q19]),(48,[q1x,q1Y,q17,q2L,q0N]),(24,[q02,q27,q4i,q05,q0r]),(16,[q4j,q04,q03,q20,q0o]),(40,[qBN,qGx,q93,q3F,qAa,q2h,q7s,q4t]),(32,[qBO,qGz,q89,q3E,qAb,q2G,q5P,qC1])])
def v0i : Nat × List Menu := (m18,[(56,[q2w,q2S,q1N,q0C]),(48,[q2T,q3G,q0F,q1M]),(40,[q1k,q9R,q33,qB9,q5A]),(32,[q1l,qDQ,q7r,q2o,q9u,q5B]),(24,[q0K,q05,q0w,q0X,q03,q15]),(16,[q0L,q22,q1y,q0J,q0k,q04,q02,q0q,q0W])])
def v0j : Nat × List Menu := (m19,[(56,[q2w,q2S,q1F,q0G]),(48,[q2T,q3G,q0H,q1E]),(40,[q1k,q9R,q33,qB8,q4v]),(32,[q1l,qDQ,q7r,q2o,q9t,q4w]),(24,[q0K,q07,q0x,q0b,q10,q03]),(16,[q0L,q1s,q22,q0I,q0l,q06,q0j,q02,q0a])])
def v0k : Nat × List Menu := (m0R,[(56,[q3z,q75,q00,q0E]),(48,[q5H,q62,q0D,q01]),(24,[q5f,qBB,q6v,q6w,q5A]),(16,[q5l,qI9,qBC,q6R,q6S,q5B]),(40,[q0U,q0g,q1W,q1H,q0c,q0Z]),(32,[q0V,q2O,q2j,q02,q0f,q1V,q0J,q0I,q1G])])
def v0l : Nat × List Menu := (m0R,[(56,[q4D,q74,q00,q0E]),(48,[q5G,q6Q,q0D,q01]),(24,[q5g,qBY,q6v,q6w,q4v]),(16,[q5S,qIA,qBZ,q6R,q6S,q4w]),(40,[q0U,q0g,q1W,q1H,q0c,q0Z]),(32,[q0V,q2O,q2j,q02,q0f,q1V,q0J,q0I,q1G])])
def v0m : Nat × List Menu := (m1A,[(56,[q2Y,q38,q0R,q18]),(48,[q2W,q2V,q16,q0M]),(32,[q1n,qAb,q7t,q2X,q5O]),(40,[q1f,qH8,qAa,q9x,q2q,q4s]),(16,[q0L,q0Y,q06,q10,q03,q0m]),(24,[q0K,q1j,q1A,q0I,q07,q0e,q0j,q02,q0p])])
def v0n : Nat × List Menu := (m1B,[(56,[q2Y,q38,q0Q,q19]),(48,[q2W,q2V,q17,q0N]),(32,[q1n,qAb,q8c,q2X,q5P]),(40,[q1f,qH8,qAa,qAr,q2q,q4t]),(16,[q0L,q0d,q04,q03,q15,q0o]),(24,[q0K,q1A,q1r,q0J,q05,q0h,q02,q0q,q0r])])
def v0o : Nat × List Menu := (m0H,[(56,[q4m,q4z,q13,q08]),(48,[q32,q5Z,q09,q14]),(16,[q3f,qCt,q3g,q3h,q5O]),(24,[q3l,qIV,qCu,q4E,q4L,q4s]),(32,[q0V,q0z,q1V,q0c,q0Z,q1Q]),(40,[q0U,q1m,q1u,q02,q11,q1W,q0J,q0I,q1R])])
def v0p : Nat × List Menu := (m1C,[(56,[q5C,q73,q0A,q00]),(48,[q4h,q6s,q0B,q01]),(16,[q6f,q2m,q1M,q2R]),(24,[q5U,q4y,q4O,q1N,q1g]),(40,[q2s,q0S,q4P,q0c,q03,q7V,q1Y,q0y,q3Y]),(32,[q0T,q0J,q02,q63,q4c,q7U,q1P,q0n,q3C])])
def v0q : Nat × List Menu := (m1D,[(56,[q5W,q72,q0A,q00]),(48,[q4g,q6r,q0B,q01]),(16,[q6q,q2v,q1E,q2n]),(24,[q5j,q4x,q4N,q1F,q1p]),(40,[q2s,q0S,q5I,q0Z,q03,q7V,q1Y,q3Z,q0s]),(32,[q0T,q0I,q02,q4m,q5J,q7U,q1P,q3D,q0i])])
def v0r : Nat × List Menu := (m1E,[(56,[q1U,q2P,q0F,q2R,q1M]),(48,[q1d,q2k,q1N,q0C,q1g]),(24,[q03,q1c,q4i,q05,q0X]),(16,[q4j,q04,q02,q1X,q0W]),(40,[q5h,q9R,q6u,qAK,qCO,qCh,q4U,q5A]),(32,[q4b,q7r,q6t,qAL,qCN,qCi,q5B,q7B])])
def v0s : Nat × List Menu := (m1F,[(56,[q1U,q2Q,q0H,q2n,q1E]),(48,[q1d,q2l,q1F,q0G,q1p]),(24,[q03,q1e,q4J,q07,q0b]),(16,[q4K,q06,q02,q1Z,q0a]),(40,[q5h,q9R,q6u,q9v,qBk,qCj,q4U,q4v]),(32,[q4b,q7r,q6t,q9w,qBS,qCk,q4w,q7B])])
def v0t : Nat × List Menu := (m1G,[(56,[q76,q5X,q09,q0v]),(48,[q6L,q5m,q08,q0u]),(16,[q3H,q2c,q19,q2a]),(24,[q5a,q25,q7H,q17,q2L]),(40,[q1A,q0T,q1m,q0J,q02,q1d,q7V,q0y,q2z]),(32,[q0S,q0c,q03,q4A,q5H,q1U,q7U,q0n,q2g])])
def v0u : Nat × List Menu := (m1H,[(56,[q6Z,q4n,q09,q0v]),(48,[q5q,q50,q08,q0u]),(16,[q2p,q2J,q18,q2Z]),(24,[q5L,q1q,q7J,q16,q2K]),(40,[q1A,q0T,q1u,q0I,q02,q1d,q7V,q2y,q0s]),(32,[q0S,q0Z,q03,q5G,q3e,q1U,q7U,q2e,q0i])])
def v0v : Nat × List Menu := (m03,[(56,[q3j,q3Y,q09,q0v,q14]),(48,[q40,q3C,q13,q08,q0u]),(40,[q0J,q5T,q0s,q1W,q1R]),(32,[q0i,q1V,q0c,q5V,q1Q]),(24,[qFn,qBg,qBN,q4t,qCy,qAg,qBy,q98]),(16,[qBO,qCw,qAe,qFo,qBx,q9y,q5P,qBc])])
def v0w : Nat × List Menu := (m03,[(56,[q3t,q3Z,q09,q0v,q14]),(48,[q3D,q4B,q13,q08,q0u]),(40,[q0I,q5T,q0y,q1W,q1R]),(32,[q0n,q1V,q0Z,q5V,q1Q]),(24,[qFp,qBi,qBL,q4s,qCu,q97,qCx,qAf]),(16,[qFq,qCt,q9z,qBM,qCv,qAd,q5O,qBe])])
def v10 : Nat × List Menu := (m2B,[(48,[q6I,q2K,q1I,q16]),(32,[q3F,qJX,qJY,q64]),(56,[qBX,q6H,q2Z,q1J,q18]),(40,[qDf,qGn,q3E,qJf,q65]),(24,[q07,q0O,q6n,q46,q0b]),(16,[q06,q2u,q0P,q47,q0a])])
def v11 : Nat × List Menu := (m0W,[(40,[q0X,q0o]),(56,[q0w,q0h,q1J]),(48,[q0k,q0d,q1I]),(32,[qG8,q0W,q0r]),(24,[q07,q0O,q0b]),(16,[q06,q2u,q0P,q0a])])
def v12 : Nat × List Menu := (m2C,[(48,[q6I,q2L,q1B,q17]),(32,[q3F,qJb,qJc,q5n]),(56,[qBv,q6H,q2a,q1C,q19]),(40,[qDf,qGn,q3E,qJi,q5o]),(24,[q05,q0O,q6o,q48,q0X]),(16,[q04,q2u,q0P,q49,q0W])])
def v13 : Nat × List Menu := (m0W,[(40,[q0b,q0m]),(56,[q0x,q0e,q1C]),(48,[q0l,q0Y,q1B]),(32,[qG9,q0a,q0p]),(24,[q05,q0O,q0X]),(16,[q04,q2u,q0P,q0W])])
def v14 : Nat × List Menu := (m12,[(24,[q9x,q7G,q0F,q2R]),(16,[q7t,q4I,q0C,q1g]),(40,[qGA,qGB,qAn,qAD,qBa]),(32,[qCl,q9s,qEU,qE6,qAB,qAq]),(56,[q0L,q0O,q6H,q2k,q0A,q0E]),(48,[q0K,q0P,q6I,q2P,q0D,q0B])])
def v15 : Nat × List Menu := (m13,[(24,[qAr,q8d,q0H,q2n]),(16,[q8c,q5Q,q0G,q1p]),(40,[qGC,qBA,qGD,qAE,qBa]),(32,[qAI,qCm,qEW,qE7,qAC,qAq]),(56,[q0L,q0O,q6H,q2l,q0A,q0E]),(48,[q0K,q0P,q6I,q2Q,q0D,q0B])])
def v16 : Nat × List Menu := (m0N,[(40,[q6M,q6N,q20,q0o]),(32,[q6O,q6P,q27,q0r]),(24,[q37,q4f,q21,q4Z]),(16,[q39,q2r,q1w,q3x]),(48,[q0K,q69,q1I,q0k,q0d,q1x,q2P]),(56,[q7t,qE7,q0L,q5r,q1J,q0w,q0h,q26,q2k])])
def v17 : Nat × List Menu := (m0N,[(40,[q6M,q6N,q1w,q0m]),(32,[q6O,q6P,q21,q0p]),(24,[q37,q4f,q27,q4a]),(16,[q39,q2r,q20,q3y]),(48,[q0K,q5u,q1B,q0l,q0Y,q1o,q2Q]),(56,[q8c,qE6,q0L,q5c,q1C,q0x,q0e,q1v,q2l])])
def v18 : Nat × List Menu := (m2F,[(24,[q6K,q2u,q0b,q3x]),(16,[q5D,q6J,q0a,q4Z]),(32,[qAW,q4A,q5k,q3F,q88]),(40,[q9U,qAX,qDf,q4e,q3E,q92]),(56,[q0U,q1J,q0f,q4C,q2Z,q0R]),(48,[q0V,q1I,q0g,q3u,q2K,q0M])])
def v19 : Nat × List Menu := (m0X,[(40,[qAX,q4e,q0X,q1c]),(32,[qAW,q5k,q0W,q1X]),(24,[q6K,q2u,q0b,q3x]),(16,[q5D,q6J,q0a,q4Z]),(56,[q5Z,q0U,q3Z,q0w,q1J,q1K,q40,q4C]),(48,[q3h,q0V,q3D,q0k,q1I,q1O,q3j,q3u])])
def v1A : Nat × List Menu := (m2H,[(24,[q6K,q2u,q0X,q3y]),(16,[q5D,q6J,q0W,q4a]),(32,[qAW,q5k,q3e,q3F,q89]),(40,[qAX,q8G,qDf,q4e,q3E,q93]),(56,[q0U,q1C,q0f,q4M,q2a,q0Q]),(48,[q0V,q1B,q0g,q41,q2L,q0N])])
def v1B : Nat × List Menu := (m0X,[(40,[qAX,q4e,q0b,q1e]),(32,[qAW,q5k,q0a,q1Z]),(24,[q6K,q2u,q0X,q3y]),(16,[q5D,q6J,q0W,q4a]),(56,[q5R,q0U,q3Y,q0x,q1C,q1D,q4B,q4M]),(48,[q3g,q0V,q3C,q0l,q1B,q1L,q3t,q41])])
def v1C : Nat × List Menu := (m0O,[(40,[q72,q5W,q2C,q0Q]),(32,[q6r,q4g,q29,q0N]),(16,[q2v,q0t,q3w,q6q,qCd]),(24,[q9O,q4x,q12,q1s,q5j,qCf]),(56,[q0S,q1P,q2y,q0s,q0R,q18]),(48,[q0T,q1Y,q2e,q0i,q16,q0M])])
def v1D : Nat × List Menu := (m0O,[(40,[q73,q5C,q2D,q0R]),(32,[q6s,q4h,q2B,q0M]),(16,[q2m,q0t,q6f,q4F,qCe]),(24,[q9O,q4y,q12,q5U,q1y,qCg]),(56,[q0S,q1P,q0y,q2z,q0Q,q19]),(48,[q0T,q1Y,q0n,q2g,q17,q0N])])
def v1E : Nat × List Menu := (m2I,[(24,[q2t,q22,q07,q0p]),(16,[q1A,q2s,q06,q0m]),(32,[q7h,q1m,q28,q3E,q88]),(40,[q5p,q70,qDg,q3k,q3F,q92]),(56,[q0S,q5c,q1P,q2y,q0R,q18]),(48,[q0T,q5u,q1Y,q2e,q16,q0M])])
def v1F : Nat × List Menu := (m0U,[(40,[q70,q3k,q05,q1c]),(32,[q7h,q28,q04,q1X]),(24,[q2t,q22,q07,q0p]),(16,[q1A,q2s,q06,q0m]),(56,[q6L,q0S,q40,q1v,q5c,q52,q3Z,q2y]),(48,[q2p,q0T,q3j,q1o,q5u,q5N,q3D,q2e])])
def v1G : Nat × List Menu := (m2J,[(24,[q2t,q22,q05,q0r]),(16,[q1A,q2s,q04,q0o]),(32,[q7h,q28,q1u,q3E,q89]),(40,[q70,q6g,qDg,q3k,q3F,q93]),(56,[q0S,q5r,q1P,q2z,q0Q,q19]),(48,[q0T,q69,q1Y,q2g,q17,q0N])])
def v1H : Nat × List Menu := (m0U,[(40,[q70,q3k,q07,q1e]),(32,[q7h,q28,q06,q1Z]),(24,[q2t,q22,q05,q0r]),(16,[q1A,q2s,q04,q0o]),(56,[q5q,q0S,q4B,q26,q5r,q5M,q3Y,q2z]),(48,[q3H,q0T,q3t,q1x,q69,q5e,q3C,q2g])])
def v1I : Nat × List Menu := (m0L,[(40,[qAh,q0Q]),(48,[q0g,q2K,q0M]),(32,[q7H,qBo,q0N]),(56,[qAj,q0f,q2Z,q0R]),(16,[q47,q1K,q5f,q0d]),(24,[q6n,q60,q46,q1O,q0h])])
def v1J : Nat × List Menu := (m0L,[(40,[qAi,q0R]),(48,[q0g,q2L,q0N]),(32,[q7J,qBp,q0M]),(56,[qAk,q0f,q2a,q0Q]),(16,[q1D,q49,q5g,q0Y]),(24,[q61,q6o,q1L,q48,q0e])])
def v1K : Nat × List Menu := (m0Y,[(56,[q0Z,q2y,q2Z,q0R,q18]),(48,[q2e,q0I,q16,q2K,q0M]),(40,[q4M,q3L,q0y,q2C,q0Q]),(32,[q0n,q29,q41,q3M,q0N]),(24,[q12,q5w,q7z,q4v,q7S,q87,q7A,qCf]),(16,[q0t,q9P,q9Q,q80,q79,qCd,q4w,q5x])])
def v1L : Nat × List Menu := (m0Y,[(56,[q0c,q2z,q2a,q0Q,q19]),(48,[q0J,q2g,q17,q2L,q0N]),(40,[q4C,q3N,q0s,q2D,q0R]),(32,[q0i,q2B,q3u,q3O,q0M]),(24,[q12,q5y,q7z,q5A,q7A,qCg,q7S,q7o]),(16,[q80,q79,qCe,q0t,q9P,q96,q5B,q5z])])
def v1M : Nat × List Menu := (m0C,[(56,[q03,q1P,q0A,q00,q0E]),(48,[q02,q1Y,q0D,q0B,q01]),(24,[q1o,q0F,q4J,q1a,q2M]),(16,[q4K,q1b,q1v,q0C,q2N]),(40,[qGT,q2f,q1z,q6C,q36,q2h,q8F,q4s]),(32,[qGU,q2U,q1t,q6E,q2d,q2G,q5O,q8B])])
def v1N : Nat × List Menu := (m0I,[(56,[q03,q1P,q0A,q00,q0E]),(48,[q02,q1Y,q0D,q0B,q01]),(24,[q1x,q0H,q4i,q1h,q2A]),(16,[q4j,q1i,q26,q0G,q2E]),(40,[qHw,q3I,q1z,q6c,q3S,q2h,q8l,q4t]),(32,[qHv,q35,q1t,q6d,q2x,q2G,q5P,q8k])])
def v1O : Nat × List Menu := (m0w,[(48,[q1z,q8L]),(32,[q8S,q9m]),(40,[q1x,q56,q3m]),(24,[q0F,q1a,q0B,q01]),(56,[qH0,q6k,qMS,q7K,qGk,q7L,q0E]),(16,[q7f,qBq,qAy,q2N,qBr,q4Q,q4S])])
def v1P : Nat × List Menu := (m0x,[(48,[q1z,q82]),(32,[q8s,q9m]),(40,[q1o,q56,q53]),(24,[q0H,q1h,q0B,q01]),(56,[qH1,q6W,qMT,q7K,qGj,q7L,q0E]),(16,[q7M,qBs,qEX,q2E,qBt,q4S,q4Q])])
def v1Q : Nat × List Menu := (m0Q,[(56,[q2w,q2S,q1F,q0G]),(48,[q2T,q3G,q0H,q1E]),(32,[q1l,q2o,q1b,q0C]),(40,[q1k,q33,q7Q,q1a,q0F]),(24,[q0K,q9s,q5Q,q5u,q1B,q0x,q6G,q10,q1v]),(16,[q0L,q5c,q1C,q1s,q1q,q0l,q3s,q0j,q1o])])
def v1R : Nat × List Menu := (m0Q,[(56,[q2w,q2S,q1N,q0C]),(48,[q2T,q3G,q0F,q1M]),(32,[q1l,q2o,q1i,q0G]),(40,[q1k,q33,q7P,q1h,q0H]),(24,[q0K,qAI,q4I,q69,q1I,q6F,q0w,q26,q15]),(16,[q0L,q5r,q1J,q25,q1y,q3r,q0k,q1x,q0q])])
def v1S : Nat × List Menu := (m2U,[(56,[q2w,q2S,q13,q08]),(48,[q2T,q3G,q09,q14]),(40,[q1k,q55,q33,q37,q4v]),(32,[q1l,qE8,q4H,q2o,q39,q4w]),(24,[q0K,q2C,q0x,q3L,q10,q2l]),(16,[q0L,q1s,q5j,q3t,q0l,q29,q0j,q2Q,q3M])])
def v1T : Nat × List Menu := (m2V,[(56,[q2w,q2S,q13,q08]),(48,[q2T,q3G,q09,q14]),(40,[q1k,q54,q33,q37,q5A]),(32,[q1l,qE9,q4G,q2o,q39,q5B]),(24,[q0K,q2D,q0w,q3N,q2k,q15]),(16,[q0L,q5U,q1y,q3j,q0k,q2B,q2P,q0q,q3O])])
def v1U : Nat × List Menu := (m0Z,[(56,[q4D,q74,q0R,q18]),(48,[q5G,q6Q,q16,q0M]),(24,[q5g,q7S,q6v,q9F,q4v]),(16,[q5S,q7u,q9P,q6R,q9G,q4w]),(40,[q0U,q0g,q2C,q0Q,q0c,q4M]),(32,[q0V,q2O,q5W,q1o,q0f,q29,q0J,q41,q0N])])
def v1V : Nat × List Menu := (m0Z,[(56,[q3z,q75,q0Q,q19]),(48,[q5H,q62,q17,q0N]),(24,[q5f,q7S,qAZ,q6w,q5A]),(16,[q5l,q7u,q9P,qAY,q6S,q5B]),(40,[q0U,q0g,q2D,q0R,q4C,q0Z]),(32,[q0V,q5C,q2j,q1x,q0f,q2B,q3u,q0I,q0M])])
def v1W : Nat × List Menu := (m0y,[(48,[q8R,q9p]),(40,[q26,q3m,q56]),(32,[q1t,q31,q8K]),(24,[q1b,q0C,q0A,q00]),(56,[qHy,qH0,q6j,q7K,qGk,q7L,q0D]),(16,[q7g,q87,qBq,qAy,q2M,qBr,q4Q,q4S])])
def v1X : Nat × List Menu := (m0z,[(48,[q8q,q9p]),(40,[q1v,q53,q56]),(32,[q1t,q32,q81]),(24,[q1i,q0G,q0A,q00]),(56,[qHz,qH1,q66,q7K,qGj,q7L,q0D]),(16,[q7N,q7o,qBs,qEX,q2A,qBt,q4S,q4Q])])
def v1Y : Nat × List Menu := (m0g,[(56,[q2w,q2S,q13,q08]),(48,[q2T,q3G,q09,q14]),(32,[q1l,q2o,q1V,q1Q]),(40,[q1k,q33,qKn,q1W,q1R]),(24,[q0K,qCl,q4I,q4J,q1I,q0x,q0w,q10,q15]),(16,[q0L,q4K,q1J,q1s,q1y,q0l,q0k,q0j,q0q])])
def v1Z : Nat × List Menu := (m0g,[(56,[q2w,q2S,q13,q08]),(48,[q2T,q3G,q09,q14]),(32,[q1l,q2o,q1V,q1Q]),(40,[q1k,q33,qKn,q1W,q1R]),(24,[q0K,qCm,q5Q,q4i,q1B,q0x,q0w,q10,q15]),(16,[q0L,q4j,q1C,q1s,q1y,q0l,q0k,q0j,q0q])])
def v1a : Nat × List Menu := (m10,[(56,[q2Y,q38,q00,q0E]),(48,[q2W,q2V,q0D,q01]),(32,[q1n,q2d,q39,q2X,q5O]),(40,[q1f,q9j,q36,q37,q2q,q4s]),(16,[q0L,q0Y,q1b,q10,q1v,q2N]),(24,[q0K,q1j,q2p,q41,q1a,q0e,q0j,q1o,q2M])])
def v1b : Nat × List Menu := (m11,[(56,[q2Y,q38,q00,q0E]),(48,[q2W,q2V,q0D,q01]),(32,[q1n,q2x,q39,q2X,q5P]),(40,[q1f,qA8,q3S,q37,q2q,q4t]),(16,[q0L,q0d,q1i,q26,q15,q2E]),(24,[q0K,q3H,q1r,q3u,q1h,q0h,q1x,q0q,q2A])])
def v1c : Nat × List Menu := (m0i,[(56,[q2Y,q38,q00,q0E]),(48,[q2W,q2V,q0D,q01]),(40,[q1f,q2q,q1W,q1H]),(32,[q1n,q2X,qLK,q1V,q1G]),(16,[q0L,qCo,q4j,q1D,q0Y,q0d,q10,q15]),(24,[q0K,q61,q4i,q1L,q1j,q1r,q0e,q0h,q0j,q0q])])
def v1d : Nat × List Menu := (m0i,[(56,[q2Y,q38,q00,q0E]),(48,[q2W,q2V,q0D,q01]),(40,[q1f,q2q,q1W,q1H]),(32,[q1n,q2X,qLK,q1V,q1G]),(16,[q0L,qCn,q4K,q1K,q0Y,q0d,q10,q15]),(24,[q0K,q60,q4J,q1O,q1j,q1r,q0e,q0h,q0j,q0q])])
def v1e : Nat × List Menu := (m0k,[(56,[q4m,q4z,q1F,q0G]),(48,[q32,q5Z,q0H,q1E]),(16,[q3f,q8m,q3g,q9G,q5O]),(24,[q3l,qBJ,q6z,q4E,q9F,q4s]),(32,[q0V,q0z,q1b,q0c,q4B,q0C]),(40,[q0U,q1m,q50,q2Q,q11,q1a,q0J,q3t,q0F])])
def v1f : Nat × List Menu := (m0k,[(56,[q4c,q4u,q1N,q0C]),(48,[q31,q5R,q0F,q1M]),(16,[q3U,q8m,qAY,q3h,q5P]),(24,[q3i,qBJ,q6z,qAZ,q4L,q4t]),(32,[q0V,q0z,q1i,q40,q0Z,q0G]),(40,[q0U,q5m,q1u,q2P,q11,q1h,q3j,q0I,q0H])])
def v1g : Nat × List Menu := (m35,[(56,[q5C,q73,q2Z,q0R]),(48,[q4h,q6s,q2K,q0M]),(16,[q6f,q2m,q0a,q4Z]),(24,[q5U,q4y,qAN,q0b,q3x]),(40,[q2J,q0S,q4P,q0c,q1v,q5u,q1Y,q0y,q6V]),(32,[q0T,q0J,q1o,q63,q4e,q5c,q1P,q0n,q57])])
def v1h : Nat × List Menu := (m36,[(56,[q5W,q72,q2a,q0Q]),(48,[q4g,q6r,q2L,q0N]),(16,[q6q,q2v,q0W,q4a]),(24,[q5j,q4x,qAO,q0X,q3y]),(40,[q2c,q0S,q5I,q0Z,q26,q69,q1Y,q6V,q0s]),(32,[q0T,q0I,q1x,q4e,q5J,q5r,q1P,q57,q0i])])
def v1i : Nat × List Menu := (m39,[(40,[q7v,qCA]),(24,[q9b,qFf]),(32,[q2I,q8I,q2k]),(48,[q0Q,q2C,q08,q0u]),(56,[qJo,q7g,qHO,q7K,qLk,qCJ,q14]),(16,[q6j,qBq,qHL,q3M,qBr,qCG,qCH])])
def v1j : Nat × List Menu := (m3A,[(40,[q7v,qC9]),(24,[q9a,qFf]),(32,[q2I,q8J,q2l]),(48,[q0R,q2D,q08,q0u]),(56,[qJp,q7N,qHM,q7K,qLl,qCJ,q14]),(16,[q66,qBs,qHN,q3O,qBt,qCH,qCG])])
def v1k : Nat × List Menu := (m3B,[(40,[q9d,qFg]),(32,[q8I,q2I,q2P]),(24,[q7w,q3z,qCC]),(48,[q29,q0N,q09,q0v]),(56,[qLE,q7f,qHO,q7K,q13,qLk,qCJ]),(16,[q97,q6k,qBq,qHL,q3L,qBr,qCG,qCH])])
def v1l : Nat × List Menu := (m3C,[(40,[q9e,qFg]),(32,[q8J,q2I,q2Q]),(24,[q7w,q4D,qCB]),(48,[q2B,q0M,q09,q0v]),(56,[qLF,q7M,qHM,q7K,q13,qLl,qCJ]),(16,[q98,q6W,qBs,qHN,q3N,qBt,qCH,qCG])])
def v1m : Nat × List Menu := (m0S,[(56,[q2Y,q38,q0R,q18]),(48,[q2W,q2V,q16,q0M]),(40,[q1f,q2q,q2C,q0Q]),(32,[q1n,q2X,q7C,q29,q0N]),(16,[q0L,q8t,q52,q1D,q0Y,q3s,q10,q2l]),(24,[q0K,q61,q5N,q1L,q1j,q2v,q0e,q6G,q0j,q2Q])])
def v1n : Nat × List Menu := (m0S,[(56,[q2Y,q38,q0Q,q19]),(48,[q2W,q2V,q17,q0N]),(40,[q1f,q2q,q2D,q0R]),(32,[q1n,q2X,q7D,q2B,q0M]),(16,[q0L,q8u,q5M,q1K,q3r,q0d,q2k,q15]),(24,[q0K,q60,q5e,q1O,q2m,q1r,q6F,q0h,q2P,q0q])])
def v1o : Nat × List Menu := (m0J,[(56,[q1U,q02,q09,q0v,q14]),(48,[q1d,q03,q13,q08,q0u]),(24,[q2l,q0Q,q4J,q2C,q3L]),(16,[q4K,q29,q2Q,q0N,q3M]),(40,[q6B,q55,q6u,qGT,q6e,q7v,qCX,q4v]),(32,[q5t,q4H,q6t,qGU,q67,q7w,q4w,qCc])])
def v1p : Nat × List Menu := (m0K,[(56,[q1U,q02,q09,q0v,q14]),(48,[q1d,q03,q13,q08,q0u]),(24,[q2k,q0R,q4i,q2D,q3N]),(16,[q4j,q2B,q2P,q0M,q3O]),(40,[q6A,q54,q6u,qHw,q6p,q7v,qCY,q5A]),(32,[q5s,q4G,q6t,qHv,q6a,q7w,q5B,qCb])])
def v1q : Nat × List Menu := (m3J,[(56,[q0z,q0v,q0O,q09]),(32,[qE8,qDU,q7v,q9b]),(48,[q6m,q11,q0u,q0P,q08]),(40,[qLs,qDS,qLt,q7w,q9d]),(24,[q2C,q60,q1O,q6F,q0Q]),(16,[q29,q1K,q5v,q3r,q0N])])
def v1r : Nat × List Menu := (m0n,[(32,[q8x,q0F]),(56,[q0z,q2n,q0H]),(40,[q4O,qAS,q0C]),(48,[qEe,q11,q1p,q0G]),(16,[q47,q1J,q3i,q0k]),(24,[q6n,q4I,q46,q1I,q0w])])
def v1s : Nat × List Menu := (m0n,[(32,[q8w,q0H]),(56,[q0z,q2R,q0F]),(40,[q4N,qAR,q0G]),(48,[qDy,q11,q1g,q0C]),(16,[q1C,q49,q3l,q0l]),(24,[q5Q,q6o,q1B,q48,q0x])])
def v1t : Nat × List Menu := (m3K,[(56,[q0z,q0v,q0O,q09]),(32,[qE9,qDT,q7v,q9a]),(48,[q6m,q11,q0u,q0P,q08]),(40,[qLu,qDR,qLt,q7w,q9e]),(24,[q2D,q61,q1L,q6G,q0R]),(16,[q2B,q1D,q5K,q3s,q0M])])
def v1u : Nat × List Menu := (m0o,[(32,[q1Z,q21]),(56,[q1C,q1D,q0e]),(48,[q1B,q1L,q0Y]),(40,[qAN,q1e,q1w]),(16,[q04,q4V,q1X]),(24,[q05,q2r,q4W,q1c])])
def v1v : Nat × List Menu := (m0o,[(32,[q1X,q27]),(56,[q1J,q1K,q0h]),(48,[q1I,q1O,q0d]),(40,[qAO,q1c,q20]),(16,[q06,q4V,q1Z]),(24,[q07,q2r,q4W,q1e])])
def v1w : Nat × List Menu := (m3L,[(56,[q6Z,q4n,q0F,q2R]),(48,[q5q,q50,q0C,q1g]),(16,[q2p,q2J,q0o,q4a]),(24,[q5L,q1q,qAl,q0r,q3y]),(40,[q2m,q0T,q1u,q0I,q2P,q1d,q5e,q6V,q0s]),(32,[q0S,q0Z,q2k,q5k,q3e,q1U,q5M,q57,q0i])])
def v1x : Nat × List Menu := (m3M,[(56,[q76,q5X,q0H,q2n]),(48,[q6L,q5m,q0G,q1p]),(16,[q3H,q2c,q0m,q4Z]),(24,[q5a,q25,qAm,q0p,q3x]),(40,[q2v,q0T,q1m,q0J,q2Q,q1d,q5N,q0y,q6V]),(32,[q0S,q0c,q2l,q4A,q5k,q1U,q52,q0n,q57])])
def v1y : Nat × List Menu := (m0p,[(56,[q0I,q3Z,q0H,q2n,q1E]),(48,[q3D,q0Z,q1F,q0G,q1p]),(40,[q3t,q2M,q0y,q1a,q0F]),(32,[q0n,q1b,q4B,q2N,q0C]),(24,[q1S,q3a,q7z,q4s,q6z,q97,q3R,qFj]),(16,[q1T,q8m,q9z,q80,q34,qFk,q5O,q3c])])
def v1z : Nat × List Menu := (m0p,[(56,[q0J,q3Y,q0F,q2R,q1M]),(48,[q0c,q3C,q1N,q0C,q1g]),(40,[q3j,q2A,q0s,q1h,q0H]),(32,[q0i,q1i,q40,q2E,q0G]),(24,[q1S,q3b,q7z,q4t,q3R,qFl,q6z,q98]),(16,[q80,q34,qFm,q1T,q8m,q9y,q5P,q3d])])
def v20 : Nat × List Menu := (m3N,[(24,[qB8,q8a,q0Q,q2a]),(16,[q9t,q60,q0N,q2L]),(32,[qBV,qCn,q8t,qDU,qLv]),(40,[qGE,qAH,qLs,qCU,qDS,qLw]),(56,[q0L,q9S,q0O,q1x,q0v,q14]),(48,[q0K,q9T,q0P,q26,q13,q0u])])
def v21 : Nat × List Menu := (m3P,[(24,[qB9,q8b,q0R,q2Z]),(16,[q9u,q61,q0M,q2K]),(32,[qBW,q8u,qCo,qDT,qLv]),(40,[qAJ,qGF,qLu,qCV,qDR,qLw]),(56,[q0L,q9S,q0O,q1o,q0v,q14]),(48,[q0K,q9T,q0P,q1v,q13,q0u])])
def v22 : Nat × List Menu := (m0q,[(40,[q6M,q6N,q1e,q0b]),(32,[q6O,q6P,q1Z,q0a]),(24,[q37,q4f,q1c,q4a]),(16,[q39,q2r,q1X,q3y]),(56,[q9u,q0L,q52,q1D,q0x,q0e,q1o,q2Q]),(48,[qBV,q0K,q5N,q1L,q0l,q0Y,q1v,q2l])])
def v23 : Nat × List Menu := (m0q,[(40,[q6M,q6N,q1c,q0X]),(32,[q6O,q6P,q1X,q0W]),(24,[q37,q4f,q1e,q4Z]),(16,[q39,q2r,q1Z,q3x]),(56,[q9t,q0L,q5M,q1K,q0w,q0h,q1x,q2P]),(48,[qBW,q0K,q5e,q1O,q0k,q0d,q26,q2k])])
def v24 : Nat × List Menu := (m3R,[(24,[q6K,q2u,q0r,q3y]),(16,[q5D,q6J,q0o,q4a]),(40,[qAX,q4e,q5J,q5h,qCi]),(32,[qAW,q6Y,qDh,q5k,q4b,qCh]),(56,[q0U,q0z,q1D,q3t,q0F,q2R]),(48,[q0V,q11,q1L,q4B,q0C,q1g])])
def v25 : Nat × List Menu := (m0r,[(40,[qAX,q4e,q0m,q1w]),(32,[qAW,q5k,q0p,q21]),(24,[q6K,q2u,q0r,q3y]),(16,[q5D,q6J,q0o,q4a]),(56,[q0U,q2z,q0e,q1C,q1D,q3t,q41]),(48,[q6R,q5H,q0V,q2g,q0Y,q1B,q1L,q4B,q4M])])
def v26 : Nat × List Menu := (m3S,[(24,[q6K,q2u,q0p,q3x]),(16,[q5D,q6J,q0m,q4Z]),(40,[qAX,q63,q4e,q5h,qCk]),(32,[q71,qAW,qDh,q5k,q4b,qCj]),(56,[q0U,q0z,q1K,q3j,q0H,q2n]),(48,[q0V,q11,q1O,q40,q0G,q1p])])
def v27 : Nat × List Menu := (m0r,[(40,[qAX,q4e,q0o,q20]),(32,[qAW,q5k,q0r,q27]),(24,[q6K,q2u,q0p,q3x]),(16,[q5D,q6J,q0m,q4Z]),(56,[q0U,q2y,q0h,q1J,q1K,q3j,q3u]),(48,[q6S,q5G,q0V,q2e,q0d,q1I,q1O,q40,q4C])])
def v28 : Nat × List Menu := (m0s,[(40,[q4n,q6Z,q1a,q0F]),(32,[q50,q5q,q1b,q0C]),(16,[q2J,q1T,q1j,q2p,qFk]),(24,[qBR,q1q,q1S,q3v,q5L,qFj]),(56,[q0T,q1U,q3Z,q0s,q0H,q1E]),(48,[q0S,q1d,q3D,q0i,q1F,q0G])])
def v29 : Nat × List Menu := (m0s,[(40,[q5X,q76,q1h,q0H]),(32,[q5m,q6L,q1i,q0G]),(16,[q2c,q1T,q3H,q1r,qFm]),(24,[qBR,q25,q1S,q5a,q43,qFl]),(56,[q0T,q1U,q0y,q3Y,q0F,q1M]),(48,[q0S,q1d,q0n,q3C,q1N,q0C])])
def v2A : Nat × List Menu := (m3T,[(24,[q22,q2t,q05,q0X]),(16,[q2s,q1A,q04,q0W]),(32,[q28,q7h,q5I,q4b,qCi]),(40,[q3k,q2j,qEc,q70,q5h,qCh]),(56,[q0T,q1U,q5M,q3Y,q0F,q1M]),(48,[q0S,q1d,q5e,q3C,q1N,q0C])])
def v2B : Nat × List Menu := (m0t,[(40,[q3k,q70,q07,q21]),(32,[q28,q7h,q06,q1w]),(24,[q22,q2t,q05,q0X]),(16,[q2s,q1A,q04,q0W]),(56,[q4g,q0T,q41,q2P,q5r,q5M,q3Y,q2z]),(48,[q6f,q0S,q4M,q2k,q69,q5e,q3C,q2g])])
def v2C : Nat × List Menu := (m3U,[(24,[q22,q2t,q07,q0b]),(16,[q2s,q1A,q06,q0a]),(32,[q28,q4P,q7h,q4b,qCk]),(40,[q2O,q3k,qEc,q70,q5h,qCj]),(56,[q0T,q1U,q52,q3Z,q0H,q1E]),(48,[q0S,q1d,q5N,q3D,q1F,q0G])])
def v2D : Nat × List Menu := (m0t,[(40,[q3k,q70,q05,q27]),(32,[q28,q7h,q04,q20]),(24,[q22,q2t,q07,q0b]),(16,[q2s,q1A,q06,q0a]),(56,[q4h,q0T,q3u,q2Q,q5c,q52,q3Z,q2y]),(48,[q6q,q0S,q4C,q2l,q5u,q5N,q3D,q2e])])
def v2E : Nat × List Menu := (m14,[(56,[q9S,q2R,q1D,q1M]),(40,[q5h,qJx,qMO,qBe]),(48,[qDa,q9T,q1g,q1L,q1N]),(32,[qDh,qEj,q4b,qMP,qBi]),(24,[q05,q0O,q6o,q48,q0r]),(16,[q04,q2u,q0P,q49,q0o])])
def v2F : Nat × List Menu := (m0P,[(32,[q0p,q0a]),(56,[q0x,q0e,q1D]),(48,[q0l,q0Y,q1L]),(40,[qA0,q0m,q0b]),(24,[q05,q0O,q0r]),(16,[q04,q2u,q0P,q0o])])
def v2G : Nat × List Menu := (m15,[(56,[q9S,q2n,q1K,q1E]),(40,[q5h,qJy,qMQ,qBc]),(48,[qDb,q9T,q1p,q1O,q1F]),(32,[qDh,qEj,q4b,qMR,qBg]),(24,[q07,q0O,q6n,q46,q0p]),(16,[q06,q2u,q0P,q47,q0m])])
def v2H : Nat × List Menu := (m0P,[(32,[q0r,q0W]),(56,[q0w,q0h,q1K]),(48,[q0k,q0d,q1O]),(40,[q9Z,q0o,q0X]),(24,[q07,q0O,q0p]),(16,[q06,q2u,q0P,q0m])])
end TripleMasks
open TripleMasks
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3107 : List Batch := [
(0x3ffdf1fbf7effebff4fdfbf7ff3df97efdfbf7efdffefbefd3f7effefcf5e5fbf7fefd3ff0fdfbff5e7c3f,(m2A,[(40,[q3L,q19]),(48,[q6I,q2K,q16]),(32,[q7i,q3M,q17]),(56,[qBX,q6H,q2Z,q18]),(24,[q6F,q0h,q6n,q46]),(16,[q5v,q5f,q3r,q0d,q47])])),
(0x3ffbf1fbf7efff3ff6fdfbf7ff3d797efdfbf7efdffefbefd3f7effefcf5e5fbf7fefd3ff0fdfbff5e7c3f,(m2A,[(40,[q3N,q18]),(48,[q6I,q2L,q17]),(32,[q7j,q3O,q16]),(56,[qBv,q6H,q2a,q19]),(24,[q0e,q6G,q6o,q48]),(16,[q5g,q5K,q0Y,q3s,q49])])),
(0x3ffdf5fbf7effefbf4fdfbf7ff1ff97efdfbf7efdffefbefd3f7effefcf5e5fbf7fefd3ff0fdfbff5e7c3f,v10),
(0x3ffdf5fbf7efff7bf4fdfbf7ff3cbf7efdfbf7efdffefbefd3f7effefcf5e5fbf7fefd3ff0fdfbff5e7c3f,v11),
(0x3ffbf1fbf7efff7b7efdfbf7ff7d797efdfbf7efdffefbefd3f7effefcf5e5fbf7fefd3ff0fdfbff5e7c3f,v12),
(0x3ffdf1fbf7efff7bf2fdfbf7ff7d3f7efdfbf7efdffefbefd3f7effefcf5e5fbf7fefd3ff0fdfbff5e7c3f,v13),
(0x3ffdf5fbf7effefcf4fdfbf7fedff97efdfbf7efdffefbf3d3f7effefbf5e5fbf7ff3d3ff0fdfbff5e7c3f,v10),
(0x3ffdf5fbf7efff7cf4fdfbf7fefcbf7efdfbf7efdffefbf3d3f7effefbf5e5fbf7ff3d3ff0fdfbff5e7c3f,v11),
(0x7e7ff1fbf7efdffdf6fdfbf7fefd797efdfbf7efdffefbf3d3f7effefbf5e5fbf7ff3d3ff0fdfbff5e7c3f,(m2D,[(40,[q6h,q5V]),(48,[q6I,q0B,q0D]),(32,[qF4,q6i,q5T]),(56,[qJO,q6H,q0A,q0E]),(24,[q6F,q6G,q6o,q48]),(16,[q5v,q5K,q3r,q3s,q49])])),
(0x7e7fedfbf7efdffdf4fdfbf7ff3df97efdfbf7efdffefbf3d3f7effefbf5e5fbf7ff3d3ff0fdfbff5e7c3f,(m2D,[(40,[q6h,q5V]),(48,[q6I,q0B,q0D]),(32,[qF4,q6i,q5T]),(56,[qJO,q6H,q0A,q0E]),(24,[q6F,q6G,q6n,q46]),(16,[q5v,q5K,q3r,q3s,q47])])),
(0x3ffbedfbf7efff7c7efdfbf7ff7d797efdfbf7efdffefbf3d3f7effefbf5e5fbf7ff3d3ff0fdfbff5e7c3f,v12),
(0x3ffdedfbf7efff7cf2fdfbf7ff7d3f7efdfbf7efdffefbf3d3f7effefbf5e5fbf7ff3d3ff0fdfbff5e7c3f,v13),
(0x7e7ff1fbf7effefcf4fdfbf7effdf97efdfbf7efdffefbf3dbf7effebff5e5fbf7ff3d3ff0fdfbff7e7c3f,v14),
(0x7efafdfbf7efdffcf6fdfbf7ff3d797efdfbf7efdffefbf3dbf7effebff5e5fbf7ff3d3ff0fdfbff7e7c3f,v15),
(0x7e7ff5fbf7efdffcf6fdfbf7fefd797efdfbf7efdffefbf3dbf7effebff5e5fbf7ff3d3ff0fdfbff7e7c3f,(m2E,[(40,[qGE,qGB,q1Q,q5V]),(32,[qCl,qCn,q1R,q5T]),(24,[qGm,q9v,qF5,qF6,q9Q]),(16,[qOL,qGr,q9w,q6n,q6o,q87]),(56,[q0L,q6H,q2k,q2l,q0A,q0E]),(48,[q0K,q6I,q2P,q2Q,q0D,q0B])])),
(0x3ffdf1fbf7efff7df4fdfbf7fefcbf7efdfbf7efdffefbf3dbf7effebff5e5fbf7ff3d3ff0fdfbff7e7c3f,v16),
(0x3ffdedfbf7efff7df2fdfbf7ff3d3f7efdfbf7efdffefbf3dbf7effebff5e5fbf7ff3d3ff0fdfbff7e7c3f,v17),
(0x7e7fedfbf7efdffcf4fdfbf7ff7df97efdfbf7efdffefbf3dbf7effebff5e5fbf7ff3d3ff0fdfbff7e7c3f,(m2E,[(40,[qGF,qGD,q1Q,q5V]),(32,[qCm,qCo,q1R,q5T]),(24,[qGq,qAK,qF5,qF6,q96]),(16,[qOM,qGt,qAL,q6n,q6o,q7o]),(56,[q0L,q6H,q2k,q2l,q0A,q0E]),(48,[q0K,q6I,q2P,q2Q,q0D,q0B])])),
(0x3ffdf5fbf7effefcf4fdfbf7fedff87efdfbf7efdffefbf3dbf7effefcf5e5fbf7ff3d79f0fdfbff5e7c3f,v00),
(0x3ffdf5fbf7efff7cf4fdfbf7fefc3f7efdfbf7efdffefbf3dbf7effefcf5e5fbf7ff3d79f0fdfbff5e7c3f,v00),
(0x7e7ff1fbf7efdffdf6fdfbf7fefd787efdfbf7efdffefbf3dbf7effefcf5e5fbf7ff3d79f0fdfbff5e7c3f,v00),
(0x7e7fedfbf7efdffdf4fdfbf7ff3df87efdfbf7efdffefbf3dbf7effefcf5e5fbf7ff3d79f0fdfbff5e7c3f,v00),
(0x3ffbedfbf7efff7c7efdfbf7ff7d787efdfbf7efdffefbf3dbf7effefcf5e5fbf7ff3d79f0fdfbff5e7c3f,v00),
(0x3ffdedfbf7efff7cf0fdfbf7ff7d3f7efdfbf7efdffefbf3dbf7effefcf5e5fbf7ff3d79f0fdfbff5e7c3f,v00),
(0x3ffdf5fbf7effefcf4fdfbf7fedff87efdfbf7efdffefbf3dbf7effebff5e5fbf7ff3d3ff0fdfbff7e7c3f,v18),
(0x3ffdf5fbf7efff7cf4fdfbf7fefc3f7efdfbf7efdffefbf3dbf7effebff5e5fbf7ff3d3ff0fdfbff7e7c3f,v19),
(0x7e7ff1fbf7efdffdf6fdfbf7fefd787efdfbf7efdffefbf3dbf7effebff5e5fbf7ff3d3ff0fdfbff7e7c3f,(m2G,[(40,[q9U,q63,q6h,q1H]),(32,[q71,q4A,q6i,q1G]),(16,[qAY,q9w,q9V,q8H,q9Q]),(24,[qRj,qAZ,q9v,q5v,q5K,q87]),(56,[q0U,q0f,q4C,q4M,q0A,q00]),(48,[q0V,q0g,q3u,q41,q0B,q01])])),
(0x7e7fedfbf7efdffdf4fdfbf7ff3df87efdfbf7efdffefbf3dbf7effebff5e5fbf7ff3d3ff0fdfbff7e7c3f,(m2G,[(40,[q8G,q5J,q6h,q1H]),(32,[q6Y,q3e,q6i,q1G]),(16,[q9G,qAL,q9V,q8H,q96]),(24,[qRk,q9F,qAK,q5v,q5K,q7o]),(56,[q0U,q0f,q4C,q4M,q0A,q00]),(48,[q0V,q0g,q3u,q41,q0B,q01])])),
(0x3ffbedfbf7efff7c7efdfbf7ff7d787efdfbf7efdffefbf3dbf7effebff5e5fbf7ff3d3ff0fdfbff7e7c3f,v1A),
(0x3ffdedfbf7efff7cf0fdfbf7ff7d3f7efdfbf7efdffefbf3dbf7effebff5e5fbf7ff3d3ff0fdfbff7e7c3f,v1B),
(0x3ffdf5fbf7effefcf4fdfbf7fedff87efdfbf7efdffefbf3d3f7effefcf5e5fbf7ff3d79f0fdfbff7e7c3f,v00),
(0x3ffdf5fbf7efff7cf4fdfbf7fefc3f7efdfbf7efdffefbf3d3f7effefcf5e5fbf7ff3d79f0fdfbff7e7c3f,v00),
(0x7e7ff1fbf7efdffdf6fdfbf7fefd787efdfbf7efdffefbf3d3f7effefcf5e5fbf7ff3d79f0fdfbff7e7c3f,v00),
(0x7e7fedfbf7efdffdf4fdfbf7ff3df87efdfbf7efdffefbf3d3f7effefcf5e5fbf7ff3d79f0fdfbff7e7c3f,v00),
(0x3ffbedfbf7efff7c7efdfbf7ff7d787efdfbf7efdffefbf3d3f7effefcf5e5fbf7ff3d79f0fdfbff7e7c3f,v00),
(0x3ffdedfbf7efff7cf0fdfbf7ff7d3f7efdfbf7efdffefbf3d3f7effefcf5e5fbf7ff3d79f0fdfbff7e7c3f,v00),
(0x3ffdf1fbf7effebff2fdfbf7ff3df87efdfbf7efdffefbf3dbf7effebff5e5fbf7ff3d3ff0fdfbff7e7c3f,v1C),
(0x3ffbf1fbf7efff3ff6fdfbf7ff3cf87efdfbf7efdffefbf3dbf7effebff5e5fbf7ff3d3ff0fdfbff7e7c3f,v1D),
(0x3ffdf5fbf7effefbf2fdfbf7ff1ff87efdfbf7efdffefbf3dbf7effebff5e5fbf7ff3d3ff0fdfbff7e7c3f,v1E),
(0x3ffdf5fbf7efff7bf2fdfbf7ff3c3f7efdfbf7efdffefbf3dbf7effebff5e5fbf7ff3d3ff0fdfbff7e7c3f,v1F),
(0x3ffbf1fbf7efff7b7efdfbf7ff7cf87efdfbf7efdffefbf3dbf7effebff5e5fbf7ff3d3ff0fdfbff7e7c3f,v1G),
(0x3ffdf1fbf7efff7bf0fdfbf7ff7cbf7efdfbf7efdffefbf3dbf7effebff5e5fbf7ff3d3ff0fdfbff7e7c3f,v1H),
(0x7e7ff1fbf7efdffdf4fdfbf7fefcf87efdfbf7efdffe7ff3dbf7efdffdf5e5fbf7ff3d3ff0fdfbff7e7c3f,v06),
(0x7e7ff1fbf7efdffdf2fdfbf7fefd787efdfbf7efdffe7ff3dbf7efdffdf5e5fbf7ff3d3ff0fdfbff7e7c3f,v0e),
(0x7e7fedfbf7efdffdf4fdfbf7ff3cf87efdfbf7efdffe7ff3dbf7efdffdf5e5fbf7ff3d3ff0fdfbff7e7c3f,v0f),
(0x7e7fedfbf7efdffdf2fdfbf7ff3d787efdfbf7efdffe7ff3dbf7efdffdf5e5fbf7ff3d3ff0fdfbff7e7c3f,v07),
(0x7e7ff5fbf7efdffbf4fdfbf7ff3cf87efdfbf7efdffe7ff7e3f7efdffbf5e5fbf7ff7d3ff0fdfbff9e7c3f,v06),
(0x7e7ff5fbf7efdffbf2fdfbf7ff3d787efdfbf7efdffe7ff7e3f7efdffbf5e5fbf7ff7d3ff0fdfbff9e7c3f,v0e),
(0x7e7ff1fbf7efdffbf4fdfbf7ff7cf87efdfbf7efdffe7ff7e3f7efdffbf5e5fbf7ff7d3ff0fdfbff9e7c3f,v0f),
(0x7e7ff1fbf7efdffbf2fdfbf7ff7d787efdfbf7efdffe7ff7e3f7efdffbf5e5fbf7ff7d3ff0fdfbff9e7c3f,v07),
(0x7e7ff5fbf7efdffcf4fdfbf7fefcf87efdfbf7efdffe7ff7dbf7efdffcf5e5fbf7ff7d3ff0fdfbff7e7c3f,v06),
(0x7e7ff5fbf7efdffcf2fdfbf7fefd787efdfbf7efdffe7ff7dbf7efdffcf5e5fbf7ff7d3ff0fdfbff7e7c3f,v0e),
(0x7e7fedfbf7efdffcf4fdfbf7ff7cf87efdfbf7efdffe7ff7dbf7efdffcf5e5fbf7ff7d3ff0fdfbff7e7c3f,v0f),
(0x7e7fedfbf7efdffcf2fdfbf7ff7d787efdfbf7efdffe7ff7dbf7efdffcf5e5fbf7ff7d3ff0fdfbff7e7c3f,v07),
(0x3ffdf5fbf7effefcf4fdfbf7fedff87efdfbf7efdffefbf3d3f7effefcf7e5fbf7ff3d79f0fdfbff7e7c3f,v00),
(0x3ffdf5fbf7efff7cf4fdfbf7fefc3f7efdfbf7efdffefbf3d3f7effefcf7e5fbf7ff3d79f0fdfbff7e7c3f,v00),
(0x7e7ff1fbf7efdffdf6fdfbf7fefd787efdfbf7efdffefbf3d3f7effefcf7e5fbf7ff3d79f0fdfbff7e7c3f,v00),
(0x7e7fedfbf7efdffdf4fdfbf7ff3df87efdfbf7efdffefbf3d3f7effefcf7e5fbf7ff3d79f0fdfbff7e7c3f,v00),
(0x3ffbedfbf7efff7c7efdfbf7ff7d787efdfbf7efdffefbf3d3f7effefcf7e5fbf7ff3d79f0fdfbff7e7c3f,v00),
(0x3ffdedfbf7efff7cf0fdfbf7ff7d3f7efdfbf7efdffefbf3d3f7effefcf7e5fbf7ff3d79f0fdfbff7e7c3f,v00),
(0x3ffdf5fbf7effefcf4fdfbf7fedff87efdfbf7efdffefbf3dbf7effefcf5e5fbf7ff3df9f0fdfbff5e7c3f,v00),
(0x3ffdf5fbf7efff7cf4fdfbf7fefc3f7efdfbf7efdffefbf3dbf7effefcf5e5fbf7ff3df9f0fdfbff5e7c3f,v00),
(0x7e7ff1fbf7efdffdf6fdfbf7fefd787efdfbf7efdffefbf3dbf7effefcf5e5fbf7ff3df9f0fdfbff5e7c3f,v00),
(0x7e7fedfbf7efdffdf4fdfbf7ff3df87efdfbf7efdffefbf3dbf7effefcf5e5fbf7ff3df9f0fdfbff5e7c3f,v00),
(0x3ffbedfbf7efff7c7efdfbf7ff7d787efdfbf7efdffefbf3dbf7effefcf5e5fbf7ff3df9f0fdfbff5e7c3f,v00),
(0x3ffdedfbf7efff7cf0fdfbf7ff7d3f7efdfbf7efdffefbf3dbf7effefcf5e5fbf7ff3df9f0fdfbff5e7c3f,v00),
(0x3ffdf5fbf7effe3ff4fdfbf7fefd797efdfbf7efdffefbf3d3f7effebff7e5fbf7ff3dbff0fdfbff5e7c3f,(m2K,[(40,[qGE,qGB,qAh,q19]),(32,[qCl,qCn,qBo,q17]),(24,[qGm,q7z,qF5,q8a,q9Q]),(16,[qON,qGr,q80,q6n,q60,q87]),(56,[q0L,q6H,q2k,q15,q2Z,q18]),(48,[q0K,q6I,q2P,q0q,q16,q2K])])),
(0x7e7ff1fbf7effefcf6fdfbf7effd797efdfbf7efdffefbf3d3f7effebff7e5fbf7ff3dbff0fdfbff5e7c3f,v14),
(0x7efafdfbf7efdffcf4fdfbf7ff3df97efdfbf7efdffefbf3d3f7effebff7e5fbf7ff3dbff0fdfbff5e7c3f,v15),
(0x3ff9edfbf7efff3ff4fdfbf7ff7d797efdfbf7efdffefbf3d3f7effebff7e5fbf7ff3dbff0fdfbff5e7c3f,(m2K,[(40,[qGF,qGD,qAi,q18]),(32,[qCm,qCo,qBp,q16]),(24,[qGq,q7z,q8b,qF6,q96]),(16,[qON,qGt,q80,q61,q6o,q7o]),(56,[q0L,q6H,q10,q2l,q2a,q19]),(48,[q0K,q6I,q0j,q2Q,q17,q2L])])),
(0x3ffdf1fbf7efff7df6fdfbf7febcbf7efdfbf7efdffefbf3d3f7effebff7e5fbf7ff3dbff0fdfbff5e7c3f,v16),
(0x3ffde9fbf7efff7df2fdfbf7ff3dbf7efdfbf7efdffefbf3d3f7effebff7e5fbf7ff3dbff0fdfbff5e7c3f,v17),
(0x3ffdf1fbf7effebff4fdfbf7fefd787efdfbf7efdffefbf3d3f7effefcf7e5fbf7ff3df9f0fdfbff7e7c3f,v00),
(0x3ffbedfbf7efff3ff4fdfbf7ff3d787efdfbf7efdffefbf3d3f7effefcf7e5fbf7ff3df9f0fdfbff7e7c3f,v00),
(0x3ffdf5fbf7effefcf6fdfbf7fe9ff87efdfbf7efdffefbf3d3f7effefcf7e5fbf7ff3df9f0fdfbff7e7c3f,v00),
(0x3ffdf5fbf7efff7cf6fdfbf7febc3f7efdfbf7efdffefbf3d3f7effefcf7e5fbf7ff3df9f0fdfbff7e7c3f,v00)
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3107 : List Nat := [0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3107 : verify sample3107 cert3107 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3108 : List Batch := [
(0x3ffbe9fbf7efff7c7efdfbf7ff7df87efdfbf7efdffefbf3d3f7effefcf7e5fbf7ff3df9f0fdfbff7e7c3f,v00),
(0x3ffde9fbf7efff7cf0fdfbf7ff7dbf7efdfbf7efdffefbf3d3f7effefcf7e5fbf7ff3df9f0fdfbff7e7c3f,v00),
(0x3ffdf1fbf7effebff4fdfbf7fefd787efdfbf7efdffefbf3d3f7effebff7e5fbf7ff3dbff0fdfbff5e7c3f,(m2L,[(40,[q9U,q63,q3L,q0Q]),(32,[q71,q4A,q3M,q0N]),(16,[qAY,q80,q9V,q5l,q9Q]),(24,[qOO,qAZ,q7z,q5v,q5f,q87]),(56,[q0U,q0f,q4C,q0Z,q2Z,q0R]),(48,[q0V,q0g,q3u,q0I,q2K,q0M])])),
(0x3ffbedfbf7efff3ff4fdfbf7ff3d787efdfbf7efdffefbf3d3f7effebff7e5fbf7ff3dbff0fdfbff5e7c3f,(m2L,[(40,[q8G,q5J,q3N,q0R]),(32,[q6Y,q3e,q3O,q0M]),(16,[q9G,q80,q5S,q8H,q96]),(24,[qOO,q9F,q7z,q5g,q5K,q7o]),(56,[q0U,q0f,q0c,q4M,q2a,q0Q]),(48,[q0V,q0g,q0J,q41,q2L,q0N])])),
(0x3ffdf5fbf7effefcf6fdfbf7fe9ff87efdfbf7efdffefbf3d3f7effebff7e5fbf7ff3dbff0fdfbff5e7c3f,v18),
(0x3ffdf5fbf7efff7cf6fdfbf7febc3f7efdfbf7efdffefbf3d3f7effebff7e5fbf7ff3dbff0fdfbff5e7c3f,v19),
(0x3ffbe9fbf7efff7c7efdfbf7ff7df87efdfbf7efdffefbf3d3f7effebff7e5fbf7ff3dbff0fdfbff5e7c3f,v1A),
(0x3ffde9fbf7efff7cf0fdfbf7ff7dbf7efdfbf7efdffefbf3d3f7effebff7e5fbf7ff3dbff0fdfbff5e7c3f,v1B),
(0x3ffdf1fbf7effebff4fdfbf7fefd787efdfbf7efdffefbf3dbf7effefcf7e5fbf7ff3df9f0fdfbff5e7c3f,v00),
(0x3ffbedfbf7efff3ff4fdfbf7ff3d787efdfbf7efdffefbf3dbf7effefcf7e5fbf7ff3df9f0fdfbff5e7c3f,v00),
(0x3ffdf5fbf7effefcf6fdfbf7fe9ff87efdfbf7efdffefbf3dbf7effefcf7e5fbf7ff3df9f0fdfbff5e7c3f,v00),
(0x3ffdf5fbf7efff7cf6fdfbf7febc3f7efdfbf7efdffefbf3dbf7effefcf7e5fbf7ff3df9f0fdfbff5e7c3f,v00),
(0x3ffbe9fbf7efff7c7efdfbf7ff7df87efdfbf7efdffefbf3dbf7effefcf7e5fbf7ff3df9f0fdfbff5e7c3f,v00),
(0x3ffde9fbf7efff7cf0fdfbf7ff7dbf7efdfbf7efdffefbf3dbf7effefcf7e5fbf7ff3df9f0fdfbff5e7c3f,v00),
(0x3ffdf5fbf7effe3ff4fdfbf7fefd787efdfbf7efdffefbf3dbf7effebff7e5fbf7ff3dfaf0fdfbff7e7c3f,v1I),
(0x7e7ff1fbf7effefcf6fdfbf7effd787efdfbf7efdffefbf3dbf7effebff7e5fbf7ff3dfaf0fdfbff7e7c3f,v0a),
(0x7efafdfbf7efdffcf4fdfbf7ff3df87efdfbf7efdffefbf3dbf7effebff7e5fbf7ff3dfaf0fdfbff7e7c3f,v0b),
(0x3ff9edfbf7efff3ff4fdfbf7ff7d787efdfbf7efdffefbf3dbf7effebff7e5fbf7ff3dfaf0fdfbff7e7c3f,v1J),
(0x3ffdf1fbf7efff7df6fdfbf7febc3f7efdfbf7efdffefbf3dbf7effebff7e5fbf7ff3dfaf0fdfbff7e7c3f,v0c),
(0x3ffde9fbf7efff7df0fdfbf7ff3dbf7efdfbf7efdffefbf3dbf7effebff7e5fbf7ff3dfaf0fdfbff7e7c3f,v0d),
(0x3ffdf1fbf7effebff2fdfbf7ff3d787efdfbf7efdffefbf3d3f7effebff7e5fbf7ff3dbff0fdfbff5e7c3f,v1C),
(0x3ffbf1fbf7efff3ff4fdfbf7ff3cf87efdfbf7efdffefbf3d3f7effebff7e5fbf7ff3dbff0fdfbff5e7c3f,v1D),
(0x3ffdf5fbf7effefaf2fdfbf7ff1ff87efdfbf7efdffefbf3d3f7effebff7e5fbf7ff3dbff0fdfbff5e7c3f,v1E),
(0x3ffdf5fbf7efff7af2fdfbf7ff3c3f7efdfbf7efdffefbf3d3f7effebff7e5fbf7ff3dbff0fdfbff5e7c3f,v1F),
(0x3ffbf1fbf7efff7a7efdfbf7ff7cf87efdfbf7efdffefbf3d3f7effebff7e5fbf7ff3dbff0fdfbff5e7c3f,v1G),
(0x3ffdf1fbf7efff7af0fdfbf7ff7cbf7efdfbf7efdffefbf3d3f7effebff7e5fbf7ff3dbff0fdfbff5e7c3f,v1H),
(0x3ffdf1fbf7effebff2fdfbf7fefd787efdfbf7efdffe7ff3d3f7efdffdf7e5fbf7ff3dbff0fdfbff5e7c3f,v1K),
(0x3ffbedfbf7efff3ff4fdfbf7ff3cf87efdfbf7efdffe7ff3d3f7efdffdf7e5fbf7ff3dbff0fdfbff5e7c3f,v1L),
(0x7e7ff1fbf7efdffdf6fdfbf7febcf87efdfbf7efdffe7ff3d3f7efdffdf7e5fbf7ff3dbff0fdfbff5e7c3f,v06),
(0x7e7fe9fbf7efdffdf2fdfbf7ff3df87efdfbf7efdffe7ff3d3f7efdffdf7e5fbf7ff3dbff0fdfbff5e7c3f,v07),
(0x3ffdf5fbf7effe3ff2fdfbf7fefd787efdfbf7efdffe7ff7d3f7efdffcf7e5fbf7ff7dbff0fdfbff5e7c3f,v1K),
(0x3ff9edfbf7efff3ff4fdfbf7ff7cf87efdfbf7efdffe7ff7d3f7efdffcf7e5fbf7ff7dbff0fdfbff5e7c3f,v1L),
(0x7e7ff5fbf7efdffcf6fdfbf7febcf87efdfbf7efdffe7ff7d3f7efdffcf7e5fbf7ff7dbff0fdfbff5e7c3f,v06),
(0x7e7fe9fbf7efdffcf2fdfbf7ff7df87efdfbf7efdffe7ff7d3f7efdffcf7e5fbf7ff7dbff0fdfbff5e7c3f,v07),
(0x7e7ff5fbf7effe7bf2fdfbf7effd787efdfbf7efdffefaffe3f7effebff7e5fbf7effdfaf0fdfbff9e7c3f,v1M),
(0x7e7ff1fbf7effefbf2fdfbf7effd787efdfbf7efdffefaffe3f7effebff7e5fbf7effdfaf0fdfbff9e7c3f,v08),
(0x7efafdfbf7efdffbf4fdfbf7ff3cf87efdfbf7efdffefaffe3f7effebff7e5fbf7effdfaf0fdfbff9e7c3f,v09),
(0x7ef8fdfbf7efdffbf4fdfbf7ff7cf87efdfbf7efdffefaffe3f7effebff7e5fbf7effdfaf0fdfbff9e7c3f,v1N),
(0x3ffdf1fbf7effebff4fdfbf7fefd787efdfbf7efdffefbf3dbf7effefcf5e5fbf7ff3df9f0fdfbff5e7c3f,v00),
(0x3ffbedfbf7efff3ff4fdfbf7ff3d787efdfbf7efdffefbf3dbf7effefcf5e5fbf7ff3df9f0fdfbff5e7c3f,v00),
(0x3ffdf5fbf7effefcf6fdfbf7fe9ff87efdfbf7efdffefbf3dbf7effefcf5e5fbf7ff3df9f0fdfbff5e7c3f,v00),
(0x3ffdf5fbf7efff7cf6fdfbf7febc3f7efdfbf7efdffefbf3dbf7effefcf5e5fbf7ff3df9f0fdfbff5e7c3f,v00),
(0x3ffbe9fbf7efff7c7efdfbf7ff7df87efdfbf7efdffefbf3dbf7effefcf5e5fbf7ff3df9f0fdfbff5e7c3f,v00),
(0x3ffde9fbf7efff7cf0fdfbf7ff7dbf7efdfbf7efdffefbf3dbf7effefcf5e5fbf7ff3df9f0fdfbff5e7c3f,v00),
(0x3ffdf1fbf7effebff2fdfbf7ff3d787efdfbf7efdffefbefd3f7effefcf5e5fbf7ff3df9f0fdfbff7ebc3f,(m2M,[(32,[qHa,q9m]),(56,[q5y,qBe,q9k,qE4]),(40,[qOP,qFB,qK1,q56,qFC,q3m]),(16,[q0t,qA5,q3v,q3w,q4x,q12,q95,qCd,qCf,q0p]),(48,[qRl,qGw,q7N,q92,q0Q]),(24,[qC8,q8g,qCb,qEv,qCD,q2e,q0i,q4o,qAw])])),
(0x3ffbf1fbf7efff3ff4fdfbf7ff3cf87efdfbf7efdffefbefd3f7effefcf5e5fbf7ff3df9f0fdfbff7ebc3f,(m2N,[(32,[qHb,q9m]),(56,[q5w,qBc,q9l,qE5]),(40,[qOQ,qFB,qK2,q56,qFD,q53]),(16,[q0t,qA6,q4y,q12,q43,q4F,qCe,q9N,qCg,q0r]),(48,[qRm,q7g,qGx,q93,q0R]),(24,[qC8,q8h,qCc,qEx,qCD,q0n,q2g,qAx,q4p])])),
(0x3ffdf5fbf7effefaf2fdfbf7ff1ff87efdfbf7efdffefbefd3f7effefcf5e5fbf7ff3df9f0fdfbff7ebc3f,(m2M,[(56,[q5y,q9k,qE4]),(32,[q3E,q9m]),(40,[qK1,qFB,qFC,q56]),(48,[qEJ,qK3,q92]),(16,[qA5,q7A,q2t,qML,q95,qCf,q0b,q0m,q0p]),(24,[q8g,qCb,q7T,qF3,qEv,q59,q07,q2e,q4o,q06])])),
(0x3ffdf5fbf7efff7af2fdfbf7ff3c3f7efdfbf7efdffefbefd3f7effefcf5e5fbf7ff3df9f0fdfbff7ebc3f,(m2O,[(32,[qEd,q0k,q4O]),(40,[q2p,q1o,qOR,qOS,qFC,q8E,qK4,q3T]),(48,[qK3,q2f,qI6,q1c]),(24,[q8g,q3o,qCb,qF3,qEv,q59,q07,q3D,q2e,q81,q4o,q06]),(16,[q7D,qA5,q2t,qML,q95,qCf,q0b,q0m,q16,q0p]),(56,[qRn,q5y,q3d,q0t,qOT,q9k,q1v,q4d])])),
(0x3ffbf1fbf7efff7a7efdfbf7ff7cf87efdfbf7efdffefbefd3f7effefcf5e5fbf7ff3df9f0fdfbff7ebc3f,(m2N,[(56,[q5w,q9l,qE5]),(32,[q3E,q9m]),(40,[qK2,qFB,qFD,q56]),(48,[qK3,qEI,q93]),(16,[qA6,q2t,qMK,q7A,q9N,qCg,q0X,q0o,q0r]),(24,[q8h,qCc,qF2,q7T,qEx,q58,q05,q2g,q4p,q04])])),
(0x3ffdf1fbf7efff7af0fdfbf7ff7cbf7efdfbf7efdffefbefd3f7effefcf5e5fbf7ff3df9f0fdfbff7ebc3f,(m2O,[(32,[qDx,q0l,q4N]),(40,[q3H,q1x,qOU,qOV,qFD,q8A,qK5,q4Y]),(48,[qK3,q3I,qI8,q1e]),(24,[q8h,q3n,qCc,qF2,qEx,q58,q05,q3C,q2g,q8K,q4p,q04]),(16,[q7C,qA6,q2t,qMK,q9N,qCg,q0X,q0o,q17,q0r]),(56,[qRo,q5w,q3c,q0t,qOW,q9l,q26,q4d])])),
(0x3ffdf1fbf7effebff4fdfbf7fefd787efdfbf7efdffefbf3d3f7effefcf7e5fbf7ff3d79f0fdfbff7e7c3f,v00),
(0x3ffbedfbf7efff3ff4fdfbf7ff3d787efdfbf7efdffefbf3d3f7effefcf7e5fbf7ff3d79f0fdfbff7e7c3f,v00),
(0x3ffdf5fbf7effefcf6fdfbf7fe9ff87efdfbf7efdffefbf3d3f7effefcf7e5fbf7ff3d79f0fdfbff7e7c3f,v00),
(0x3ffdf5fbf7efff7cf6fdfbf7febc3f7efdfbf7efdffefbf3d3f7effefcf7e5fbf7ff3d79f0fdfbff7e7c3f,v00),
(0x3ffbe9fbf7efff7c7efdfbf7ff7df87efdfbf7efdffefbf3d3f7effefcf7e5fbf7ff3d79f0fdfbff7e7c3f,v00),
(0x3ffde9fbf7efff7cf0fdfbf7ff7dbf7efdfbf7efdffefbf3d3f7effefcf7e5fbf7ff3d79f0fdfbff7e7c3f,v00),
(0x3ffdf1fbf7effebff2fdfbf7ff3d787efdfbf7efdffefbf3dbf7effefcf7e9fbf7fefd79f0fdfbff5e7c3f,(m2P,[(48,[qHc,q9p]),(40,[qOP,qFB,qK1,q56,qFC,q3m]),(32,[qRp,q7H,qGy,q7M,q88,q0N]),(24,[qC8,q8g,qCY,qEv,qOX,qCE,q2y,q0s,q4q,qD1]),(56,[q5z,qBi,qB6,qAi,q2K,qE4]),(16,[q9O,q12,qA3,qEQ,q1s,q1j,q2v,q0t,q94,qCf,qCd,q0m])])),
(0x3ffbf1fbf7efff3ff4fdfbf7ff3cf87efdfbf7efdffefbf3dbf7effefcf7e9fbf7fefd79f0fdfbff5e7c3f,(m2Q,[(48,[qHd,q9p]),(40,[qOQ,qFB,qK2,q56,qFD,q53]),(32,[qRq,q7J,q7f,qGz,q89,q0M]),(24,[qC8,q8h,qCX,qEx,qOX,qCE,q0y,q2z,qD2,q4r]),(56,[q5x,qBg,qB7,qAh,q2L,qE5]),(16,[q9O,q12,qA4,qDw,q2m,q0t,q1y,q1r,qCg,q9M,qCe,q0o])])),
(0x3ffdf5fbf7effefaf2fdfbf7ff1ff87efdfbf7efdffefbf3dbf7effefcf7e9fbf7fefd79f0fdfbff5e7c3f,(m2P,[(48,[q3F,q9p]),(40,[qK1,qFB,qFC,q56]),(32,[qEG,qK6,qNs,q88]),(16,[qA3,q79,q1A,qMN,q94,qCd,q0p,q0a,q0m]),(56,[q5z,qB6,qAi,q2K,qE4]),(24,[q8g,qCY,q7T,qF3,qEv,q59,q2y,q4q,q07,q06])])),
(0x3ffdf5fbf7efff7af2fdfbf7ff3c3f7efdfbf7efdffefbf3dbf7effefcf7e9fbf7fefd79f0fdfbff5e7c3f,(m2R,[(48,[qBv,q0w,q8Q]),(40,[q5L,q1v,qOR,qOS,qFC,q8E,qK4,q3T]),(32,[qK6,qAl,q2U,qI5,q1X]),(24,[q8g,q3q,qCY,qF3,qEv,q59,q3Z,q2y,q82,q4q,q07,q06]),(16,[qB4,qA3,q9B,q1A,qMN,q94,qCd,q0p,q0a,q18,q0m]),(56,[qRr,q5z,q3b,q12,qOY,qB6,q2b,q7S,q1o,q4d])])),
(0x3ffbf1fbf7efff7a7efdfbf7ff7cf87efdfbf7efdffefbf3dbf7effefcf7e9fbf7fefd79f0fdfbff5e7c3f,(m2Q,[(48,[q3F,q9p]),(40,[qK2,qFB,qFD,q56]),(32,[qK6,qEF,qNv,q89]),(16,[qA4,q1A,qMM,q79,q9M,qCe,q0r,q0W,q0o]),(56,[q5x,qB7,qAh,q2L,qE5]),(24,[q8h,qCX,qF2,q7T,qEx,q58,q2z,q4r,q05,q04])])),
(0x3ffdf1fbf7efff7af0fdfbf7ff7cbf7efdfbf7efdffefbf3dbf7effefcf7e9fbf7fefd79f0fdfbff5e7c3f,(m2R,[(48,[qBX,q0x,q8O]),(40,[q5a,q26,qOU,qOV,qFD,q8A,qK5,q4Y]),(32,[qK6,qAm,q35,qI7,q1Z]),(24,[q8h,q3p,qCX,qF2,qEx,q58,q3Y,q2z,q8L,q4r,q05,q04]),(16,[qB3,qA4,q99,q1A,qMM,q9M,qCe,q0r,q0W,q19,q0o]),(56,[qRs,q5x,q3a,q12,qOZ,qB7,q2b,q7S,q1x,q4d])])),
(0x7efbedfbf7effefbf2fdfbf7ff3d787efdfbf7efdffe7ff7e3f7effefc7fe9fbf7ff3dfaf2fdfbff5e7c3f,(m2S,[(32,[q12,q5y,q68]),(16,[qBK,qOa,qRt,q9N]),(48,[q7e,q4M,q3J,qCF,q00]),(24,[qOb,qFE,qK7,qFF,q15]),(56,[q7k,q2x,q6a,q3K,q0D,q0u,q0B]),(40,[qBm,qD5,q45,qBE,qFG,q3I,qK8,qDi,qGS,q5d,q4T])])),
(0x7efbf1fbf7effefbf4fdfbf7fefcf87efdfbf7efdffe7ff7e3f7effefc7fe9fbf7ff3dfaf2fdfbff5e7c3f,(m2S,[(32,[q12,q5w,q6b]),(16,[qBK,qRu,qOc,q95]),(48,[q7k,q4C,q3K,qCF,q00]),(24,[qOd,qFH,qK9,qFF,q10]),(56,[q67,q7e,q2d,q3J,q0D,q0u,q0B]),(40,[qBm,qD5,qFG,q2f,q44,qBD,qDj,qOe,qKA,q5d,q4T])])),
(0x7e7ff5fbf7effe7bf4fdfbf7febcf87efdfbf7efdffe7ff7e3f7effefc7fe9fbf7ff3dfaf2fdfbff5e7c3f,(0x1000400000000010000000000008100000000000001000408000000810004000000008002000000004080,[(32,[qA0,q5w]),(16,[q95,qD7]),(24,[q3T,qK9,q1v]),(48,[q1V,q1Q,qCF,q00]),(56,[q6E,q2d,q3J,q0D,q0u,q0B]),(40,[qD5,qBD,qAP,qOf,q5T,qKB,q4T,q5d])])),
(0x7ef9e9fbf7efdffbf2fdfbf7ff7d787efdfbf7efdffe7ff7e3f7effefc7fe9fbf7ff3dfaf2fdfbff5e7c3f,(0x1000000000000010200000000400100000000000001000408000000810004000000008002000000004080,[(32,[q9Z,q5y]),(16,[q9N,qD9]),(24,[q4Y,qK7,q26]),(48,[q1V,q1Q,qCF,q00]),(56,[q6d,q2x,q3K,q0D,q0u,q0B]),(40,[qD5,qBE,qAP,qIx,q5T,qKC,q4T,q5d])])),
(0x7efbedfbf7effefbf2fdfbf7ff3d787efdfbf7efdffefbf3d3f7efdffcf7e5fbf7ff5ffaf0fdfbff9ebcbf,(m2T,[(16,[q0t,q5z,q84]),(32,[qKD,qOg,qRv,q9M]),(48,[q7m,q41,q3J,qCF,q01]),(24,[qFE,qK7,qOh,qFI,q0q]),(56,[q1P,q86,q3S,q6p,q3K,q0v,q0A,q0E]),(40,[q45,qBG,qFJ,q35,qKE,qDk,qGS,q5d,q4T])])),
(0x7efbf1fbf7effefbf4fdfbf7fefcf87efdfbf7efdffefbf3d3f7efdffcf7e5fbf7ff5ffaf0fdfbff9ebcbf,(m2T,[(16,[q0t,q5x,q83]),(32,[qKD,qRw,qOi,q94]),(48,[q86,q3u,q3K,qCF,q01]),(24,[qFH,qK9,qOj,qFI,q0j]),(56,[q1P,q6e,q7m,q36,q3J,q0v,q0A,q0E]),(40,[qFJ,q2U,q44,qBF,qDl,qOe,qKF,q5d,q4T])])),
(0x7e7ff5fbf7effe7bf4fdfbf7febcf87efdfbf7efdffefbf3d3f7efdffcf7e5fbf7ff5ffaf0fdfbff9ebcbf,(0x1000400000000010000000000008100000000000001020000000000010204000000400002000000204080,[(32,[q94,qD3]),(16,[qEK,q5x]),(24,[qK9,q3T,q1o]),(48,[q1R,q1W,qCF,q01]),(56,[q1P,q6C,q36,q3J,q0v,q0A,q0E]),(40,[qBF,qAP,qOf,q5V,qKB,q4T,q5d])])),
(0x7ef9e9fbf7efdffbf2fdfbf7ff7d787efdfbf7efdffefbf3d3f7efdffcf7e5fbf7ff5ffaf0fdfbff9ebcbf,(0x1000000000000010200000000400100000000000001020000000000010204000000400002000000204080,[(32,[q9M,qD4]),(16,[qDs,q5z]),(24,[qK7,q4Y,q1x]),(48,[q1R,q1W,qCF,q01]),(56,[q1P,q6c,q3S,q3K,q0v,q0A,q0E]),(40,[qBG,qAP,qIx,q5V,qKC,q4T,q5d])])),
(0x7e7fe9fbf7effefcf2fdfbf7effdf87efdfbf7efdffefaffd3f7effebff9e5fbf7effe7bf0fdfbff5e7c3f,v08),
(0x7efafdfbf7efdffcf6fdfbf7febcf87efdfbf7efdffefaffd3f7effebff9e5fbf7effe7bf0fdfbff5e7c3f,v09),
(0x3ffdf5fbf7effe7af2fdfbf7fedff87efdfbf7efdffefaffd3f7effebff9e5fbf7effe7bf0fdfbff5e7c3f,v0g),
(0x3ff9edfbf7efff7a7efdfbf7ff7cf87efdfbf7efdffefaffd3f7effebff9e5fbf7effe7bf0fdfbff5e7c3f,v0h),
(0x7e7fedfbf7effefcf2fdfbf7effd787efdfbf7efdffefaffdbf7effebff9e5fbf7effe7af0fdfbff7e7c3f,v08),
(0x7efafdfbf7efdffcf4fdfbf7fefcf87efdfbf7efdffefaffdbf7effebff9e5fbf7effe7af0fdfbff7e7c3f,v09),
(0x3ffdf5fbf7effe7bf2fdfbf7fe9ff87efdfbf7efdffefaffdbf7effebff9e5fbf7effe7af0fdfbff7e7c3f,v0g),
(0x3ff9e9fbf7efff7b7efdfbf7ff7cf87efdfbf7efdffefaffdbf7effebff9e5fbf7effe7af0fdfbff7e7c3f,v0h),
(0x7ef9edfbf7effefbf2fdfbf7effd787efdfbf7efdffefbf3dbf7effebff7e5fbf7effe7af0fdfbff9efc3f,v1O),
(0x7efafdfbf7effe7bf4fdfbf7fefcf87efdfbf7efdffefbf3dbf7effebff7e5fbf7effe7af0fdfbff9efc3f,v1P),
(0x7efbe9fbf7effefcf2fdfbf7ff3df87efdfbf7efdfbffdf3dbf7efff7df7e5fbf7ff3d79f0fdfbff5e7c3f,v00),
(0x7efbf1fbf7effefcf6fdfbf7febcf87efdfbf7efdfbffdf3dbf7efff7df7e5fbf7ff3d79f0fdfbff5e7c3f,v00),
(0x3ffdf5fbf7effe7af2fdfbf7fefcf87efdfbf7efdfbffdf3dbf7efff7df7e5fbf7ff3d79f0fdfbff5e7c3f,v00),
(0x3ff9edfbf7efff7af2fdfbf7ff7cf87efdfbf7efdfbffdf3dbf7efff7df7e5fbf7ff3d79f0fdfbff5e7c3f,v00),
(0x7efbedfbf7effefcf2fdfbf7ff3d787efdfbf7efdfbffdf3dbf7efff7df7e5fbf7ff3d79f0fdfbff5e7c3f,v00),
(0x7efbf1fbf7effefcf4fdfbf7fefcf87efdfbf7efdfbffdf3dbf7efff7df7e5fbf7ff3d79f0fdfbff5e7c3f,v00),
(0x3ffdf5fbf7effe7bf2fdfbf7febcf87efdfbf7efdfbffdf3dbf7efff7df7e5fbf7ff3d79f0fdfbff5e7c3f,v00),
(0x3ff9e9fbf7efff7bf2fdfbf7ff7cf87efdfbf7efdfbffdf3dbf7efff7df7e5fbf7ff3d79f0fdfbff5e7c3f,v00),
(0x7efbedfbf7effebff2fdfbf7ff3d3f7efdfbf7efdfbffdf3dbf7efff7df5e5fbf7ff3d3ff0fdfbff7e7c3f,v1Q),
(0x7efbf1fbf7effebff4fdfbf7fefcbf7efdfbf7efdfbffdf3dbf7efff7df5e5fbf7ff3d3ff0fdfbff7e7c3f,v1R),
(0x7e7ff5fbf7effe7bf4fdfbf7febcbf7efdfbf7efdfbffdf3dbf7efff7df5e5fbf7ff3d3ff0fdfbff7e7c3f,v0i),
(0x3ffdf5fbf7effe7bf2fdfbf7febcbf7efdfbf7efdfbffdf3dbf7efff7df5e5fbf7ff3d3ff0fdfbff7e7c3f,v0A),
(0x7ef9e9fbf7efdffbf2fdfbf7ff7d3f7efdfbf7efdfbffdf3dbf7efff7df5e5fbf7ff3d3ff0fdfbff7e7c3f,v0j),
(0x3ff9e9fbf7efff7bf2fdfbf7ff7cbf7efdfbf7efdfbffdf3dbf7efff7df5e5fbf7ff3d3ff0fdfbff7e7c3f,v0B),
(0x7ef9edfbf7effefb7efdfbf7effd797efdfbf7efdfbffdf3d3f7efff7df7e5fbf7ff3dbff0fdfbff5e7c3f,v1S)
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3108 : List Nat := [0x1425a000150550989,0x1425a000150550989,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x122320001301504f1,0x122320001301504f1,0x1425a000150550989,0x1425a000150550989,0x122320001301504f1,0x122320001301504f1,0x1425a000150550989,0x1425a000150550989]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3108 : verify sample3108 cert3108 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3109 : List Batch := [
(0x7efbe9fbf7effebff2fdfbf7ff3dbf7efdfbf7efdfbffdf3d3f7efff7df7e5fbf7ff3dbff0fdfbff5e7c3f,v1Q),
(0x7efbf1fbf7effebff6fdfbf7febcbf7efdfbf7efdfbffdf3d3f7efff7df7e5fbf7ff3dbff0fdfbff5e7c3f,v1R),
(0x7efafdfbf7effe7bf4fdfbf7fedff97efdfbf7efdfbffdf3d3f7efff7df7e5fbf7ff3dbff0fdfbff5e7c3f,v1T),
(0x3ffdf5fbf7effe7af2fdfbf7fefcbf7efdfbf7efdfbffdf3d3f7efff7df7e5fbf7ff3dbff0fdfbff5e7c3f,v0A),
(0x3ff9edfbf7efff7af2fdfbf7ff7cbf7efdfbf7efdfbffdf3d3f7efff7df7e5fbf7ff3dbff0fdfbff5e7c3f,v0B),
(0x7efbe9fbf7effefcf2fdfbf7ff3df87efdfbf7efdfbffdf3d3f7efff7df5e5fbf7ff3df9f0fdfbff7e7c3f,v00),
(0x7efbf1fbf7effefcf6fdfbf7febcf87efdfbf7efdfbffdf3d3f7efff7df5e5fbf7ff3df9f0fdfbff7e7c3f,v00),
(0x3ffdf5fbf7effe7af2fdfbf7fefcf87efdfbf7efdfbffdf3d3f7efff7df5e5fbf7ff3df9f0fdfbff7e7c3f,v00),
(0x3ff9edfbf7efff7af2fdfbf7ff7cf87efdfbf7efdfbffdf3d3f7efff7df5e5fbf7ff3df9f0fdfbff7e7c3f,v00),
(0x7efbedfbf7effefcf2fdfbf7ff3d787efdfbf7efdfbffdf3d3f7efff7df5e5fbf7ff3df9f0fdfbff7e7c3f,v00),
(0x7efbf1fbf7effefcf4fdfbf7fefcf87efdfbf7efdfbffdf3d3f7efff7df5e5fbf7ff3df9f0fdfbff7e7c3f,v00),
(0x3ffdf5fbf7effe7bf2fdfbf7febcf87efdfbf7efdfbffdf3d3f7efff7df5e5fbf7ff3df9f0fdfbff7e7c3f,v00),
(0x3ff9e9fbf7efff7bf2fdfbf7ff7cf87efdfbf7efdfbffdf3d3f7efff7df5e5fbf7ff3df9f0fdfbff7e7c3f,v00),
(0x3ffdedfbf7effebff2fdfbf7fefd787efdfbf7efdfbffdf3d3f7efff7df7e5fbf7ff3dbff0fdfbff5e7c3f,v1U),
(0x3ffbedfbf7efff3ff4fdfbf7fefcf87efdfbf7efdfbffdf3d3f7efff7df7e5fbf7ff3dbff0fdfbff5e7c3f,v1V),
(0x3ffdf5fbf7effefaf2fdfbf7fedff87efdfbf7efdfbffdf3d3f7efff7df7e5fbf7ff3dbff0fdfbff5e7c3f,v0W),
(0x3ffdf5fbf7efff7af2fdfbf7fefc3f7efdfbf7efdfbffdf3d3f7efff7df7e5fbf7ff3dbff0fdfbff5e7c3f,v0C),
(0x3ffbedfbf7efff7a7efdfbf7ff7cf87efdfbf7efdfbffdf3d3f7efff7df7e5fbf7ff3dbff0fdfbff5e7c3f,v0X),
(0x3ffdedfbf7efff7af0fdfbf7ff7cbf7efdfbf7efdfbffdf3d3f7efff7df7e5fbf7ff3dbff0fdfbff5e7c3f,v0D),
(0x7ef9e9fbf7effebff2fdfbf7effdf87efdfbf7efdfbffdf3d3f7efff7d7fe5fbf7ff1ffbf0fdfbff5e7c3f,v01),
(0x7efafdfbf7effe3ff6fdfbf7febcf87efdfbf7efdfbffdf3d3f7efff7d7fe5fbf7ff1ffbf0fdfbff5e7c3f,v02),
(0x3ffdf5fbf7effe7af2fdfbf7fefc3f7efdfbf7efdfbffdf3d3f7efff7d7fe5fbf7ff1ffbf0fdfbff5e7c3f,v03),
(0x3ff9edfbf7efff7af0fdfbf7ff7cbf7efdfbf7efdfbffdf3d3f7efff7d7fe5fbf7ff1ffbf0fdfbff5e7c3f,v04),
(0x3ffdf5fbf7effefbf2fdfbf7fe9ff87efdfbf7efdfbffdf3dbf7efff7df5e5fbf7ff3d3ff0fdfbff7e7c3f,v0W),
(0x3ffdf5fbf7efff7bf2fdfbf7febc3f7efdfbf7efdfbffdf3dbf7efff7df5e5fbf7ff3d3ff0fdfbff7e7c3f,v0C),
(0x7e7fedfbf7efdffdf4fdfbf7febcf87efdfbf7efdfbffdf3dbf7efff7df5e5fbf7ff3d3ff0fdfbff7e7c3f,v0k),
(0x7e7fe9fbf7efdffdf2fdfbf7fefd787efdfbf7efdfbffdf3dbf7efff7df5e5fbf7ff3d3ff0fdfbff7e7c3f,v0l),
(0x3ffbe9fbf7efff7b7efdfbf7ff7cf87efdfbf7efdfbffdf3dbf7efff7df5e5fbf7ff3d3ff0fdfbff7e7c3f,v0X),
(0x3ffde9fbf7efff7bf0fdfbf7ff7cbf7efdfbf7efdfbffdf3dbf7efff7df5e5fbf7ff3d3ff0fdfbff7e7c3f,v0D),
(0x7ef9edfbf7effebff2fdfbf7effd787efdfbf7efdfbffdf3dbf7efff7d7fe5fbf7ff1ffaf0fdfbff7e7c3f,v01),
(0x7efafdfbf7effe3ff4fdfbf7fefcf87efdfbf7efdfbffdf3dbf7efff7d7fe5fbf7ff1ffaf0fdfbff7e7c3f,v02),
(0x3ffdf5fbf7effe7bf2fdfbf7febc3f7efdfbf7efdfbffdf3dbf7efff7d7fe5fbf7ff1ffaf0fdfbff7e7c3f,v03),
(0x3ff9e9fbf7efff7bf0fdfbf7ff7cbf7efdfbf7efdfbffdf3dbf7efff7d7fe5fbf7ff1ffaf0fdfbff7e7c3f,v04),
(0x7efbe9fbf7effefcf2fdfbf7ff3df87efdfbf7efdfbffdefd3f7efff7df5e5fbf7ff3df9f0fdfbff7ebc3f,v00),
(0x7efbf1fbf7effefcf6fdfbf7febcf87efdfbf7efdfbffdefd3f7efff7df5e5fbf7ff3df9f0fdfbff7ebc3f,v00),
(0x3ffdf5fbf7effe7af2fdfbf7fefcf87efdfbf7efdfbffdefd3f7efff7df5e5fbf7ff3df9f0fdfbff7ebc3f,v00),
(0x3ff9edfbf7efff7af2fdfbf7ff7cf87efdfbf7efdfbffdefd3f7efff7df5e5fbf7ff3df9f0fdfbff7ebc3f,v00),
(0x7efbedfbf7effefbf2fdfbf7ff3d787efdfbf7efdfbffdf7e3f7effefcf5e5fbf7ff3df9f0fdfbff7ebc3f,(m0c,[(48,[q7B,q1n,q0D,qDI,q01]),(56,[q2I,qEA,qCq,q0A,q03,qFK,q9D,q2E,q00,qAF]),(32,[qHs,qOk,qBK,q35,qGQ,qEY,q02,qFL]),(16,[qJW,qMF,qRx,q3X,qFF,qOh,q10,q3m,q4o,qDJ,q0Y]),(24,[q6o,qDL,q83,qIB,qN9,qH2,qRy,qA4,qB7,q7Q,q9o,q1E]),(40,[qHn,qFG,qOl,qHf,qKA,qRz,q8o,q7m,q7Y,q0O,qGV,q7F])])),
(0x7efbf1fbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7e3f7effefcf5e5fbf7ff3df9f0fdfbff7ebc3f,(m0c,[(48,[q7B,q1n,q0D,qDI,q01]),(56,[q2I,qCs,qEB,q0A,q03,qFK,q9D,q2N,q00,qAF]),(32,[qHr,qOm,qBK,q2U,qGR,qEY,q02,qFL]),(16,[qS0,qOn,qS1,q3Q,qFF,qOj,q53,q15,q4p,qDJ,q0d]),(24,[q6n,qDK,q84,qH3,qS2,qIC,qNC,qA3,qB6,q7P,q9n,q1M]),(40,[qHo,qFG,qOl,qHe,qK8,qS3,q86,q7Z,q9H,q0O,qGV,q7F])])),
(0x7e7ff5fbf7effe7bf4fdfbf7febcf87efdfbf7efdfbffdf7e3f7effefcf5e5fbf7ff3df9f0fdfbff7ebc3f,(m2W,[(48,[qNU,q7B,q1n,q0D,qDI,q01]),(24,[q4I,q84,qM5,q7P,q9n,q1M]),(16,[q3Q,q4Y,q15,qJ0,q3T,q4p,qDJ,q0d]),(32,[qHr,q7U,qOo,qFv,qFL,qD7,q2U,q02]),(56,[qA9,q2I,qEB,q0A,qFK,q9D,q2N,q00,qAF]),(40,[qAQ,qDG,qS4,qKG,qOp,q3I,qGV,q7F,q8o,q1H])])),
(0x7ef9e9fbf7efdffbf2fdfbf7ff7d787efdfbf7efdfbffdf7e3f7effefcf5e5fbf7ff3df9f0fdfbff7ebc3f,(m2X,[(48,[qNS,q7B,q1n,q0D,qDI,q01]),(24,[q5Q,q83,qJE,q7Q,q9o,q1E]),(16,[q3X,q3T,q10,qJ2,q4Y,q4o,qDJ,q0Y]),(32,[qHs,q7U,qOo,qER,qFL,qD9,q35,q02]),(56,[qAA,q2I,qEA,q0A,qFK,q9D,q2E,q00,qAF]),(40,[qAQ,qDH,qS5,qKH,qOp,q2f,qGV,q7F,q9H,q1H])])),
(0x7ef9edfbf7effefbf2fdfbf7effd787efdfbf7efdffefaffe3f7effebff9edfbf7ff3dfaf0fdfbff7e7c3f,v1W),
(0x7efafdfbf7effe7bf4fdfbf7fefcf87efdfbf7efdffefaffe3f7effebff9edfbf7ff3dfaf0fdfbff7e7c3f,v1X),
(0x7efbe9fbf7effefcf2fdfbf7ff3df87efdfbf7efdfbffdf3dbf7efff7df7e9fbf7fefd79f0fdfbff5e7c3f,v00),
(0x7efbf1fbf7effefcf6fdfbf7febcf87efdfbf7efdfbffdf3dbf7efff7df7e9fbf7fefd79f0fdfbff5e7c3f,v00),
(0x3ffdf5fbf7effe7af2fdfbf7fefcf87efdfbf7efdfbffdf3dbf7efff7df7e9fbf7fefd79f0fdfbff5e7c3f,v00),
(0x3ff9edfbf7efff7af2fdfbf7ff7cf87efdfbf7efdfbffdf3dbf7efff7df7e9fbf7fefd79f0fdfbff5e7c3f,v00),
(0x7efbedfbf7effefbf2fdfbf7ff3d787efdfbf7efdfbffbf3dbf7efff7cf7e9fbf7ff7d79f0fdfbff9e7c3f,(m0c,[(48,[q1f,q4U,qDM,q00,q0E]),(56,[qEC,qCp,q0B,q02,qFK,q9A,q2A,qAG,q01]),(40,[qHu,qOk,qKD,q3I,qIt,qEY,q03,qFL]),(24,[qJU,qME,qMT,q3P,qFI,qOb,q0j,q3m,qDN,q0e,q4q]),(16,[qF6,qDP,q6b,qNG,qID,qS6,qH4,q9l,qA6,q9r,q1F,q9L]),(32,[qFJ,qOq,qHh,qKF,qS7,q7l,q7e,q6x,q0P,qEa,q7E])])),
(0x7efbf1fbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffbf3dbf7efff7cf7e9fbf7ff7d79f0fdfbff9e7c3f,(m0c,[(48,[q1f,q4U,qDM,q00,q0E]),(56,[qCr,qED,q0B,q02,qFK,q9A,q2M,qAG,q01]),(40,[qHt,qOm,qKD,q2f,qIv,qEY,q03,qFL]),(24,[qS8,qOr,qMS,q3B,qFI,qOd,q53,q0q,qDN,q0h,q4r]),(16,[qF5,qDO,q68,qS9,qH5,qNJ,qIE,q9k,qA5,q9q,q1N,q9K]),(32,[qFJ,qOq,qHg,qKE,qSA,q7k,q6y,q85,q0P,qEa,q7E])])),
(0x7e7ff5fbf7effe7bf4fdfbf7febcf87efdfbf7efdfbffbf3dbf7efff7cf7e9fbf7ff7d79f0fdfbff9e7c3f,(m2W,[(48,[q1f,qNR,q4U,qDM,q00,q0E]),(16,[q7G,q68,qJB,q9q,q9K,q1N]),(24,[q3B,q0q,q4Y,qJ0,qDN,q0h,q3T,q4r]),(40,[qHt,q7V,qOs,qEP,qFL,qD3,q2f,q03]),(56,[q9j,qED,q0B,qFK,q9A,q2M,qAG,q01]),(32,[qAQ,qDG,qSB,qKI,qOt,q35,qEa,q7E,q7l,q1G])])),
(0x7ef9e9fbf7efdffbf2fdfbf7ff7d787efdfbf7efdfbffbf3dbf7efff7cf7e9fbf7ff7d79f0fdfbff9e7c3f,(m2X,[(48,[q1f,qNQ,q4U,qDM,q00,q0E]),(16,[q8d,q6b,qI2,q9r,q9L,q1F]),(24,[q3P,q0j,q3T,qJ2,qDN,q0e,q4Y,q4q]),(40,[qHu,q7V,qOs,qDv,qFL,qD4,q3I,q03]),(56,[qA8,qEC,q0B,qFK,q9A,q2A,qAG,q01]),(32,[qAQ,qDH,qSC,qKJ,qOt,q2U,qEa,q7E,q85,q1G])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3109 : List Nat := [0x122320001301504f1,0x122320001301504f1,0x1425a000150550989,0x1425a000150550989,0x122320001301504f1,0x122320001301504f1,0x1425a000150550989,0x1425a000150550989,0x19c1200019763000106120f73,0x1b71000019641000106120f73,0x1bba800019ad9000125a84679,0x1bc3a0001b78b000125a84679,0x19637000120f841cf,0x1211f000104f04697,0x1964f000104d8674f,0x1098e00014b2962a6,0x1b707000125a804df,0x1b707000125a804df,0x1b707000125a804df,0x1b707000125a804df,0x19c1300014678000104d996ba,0x1b71100014678000104d99628,0x16298000120f9000104d84679,0x16298000120f9000104d84679,0x19637000104d8674f,0x19637000104d8674f,0x19637000104d8674f,0x19637000104d8674f,0x10cf800012eb79c64,0x12ee60001095e6bc9,0x1b948000104e723ec,0x1b948000104e723ec]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3109 : verify sample3109 cert3109 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3110 : List Batch := [
(0x3ffdedfbf7effefcf2fdfbf7febcf87efdfbf7efdfbffdf3dbf7effefcf5e5fbf7ff3df97efdfbff5e5ff8,(m0d,[(32,[qC9,q9Y]),(16,[qCC,q9g]),(24,[q0I,q0c,qFM]),(56,[q3L,q2L,q2Z,q3O]),(40,[qAa,q3F,qKK,q09,qBo,qGg]),(48,[qEz,qAb,q3E,qKL,q08,qAi,qGh])])),
(0x3ffbe9fbf7efff7cf2fdfbf7fefcf87efdfbf7efdfbffdf3dbf7effefcf5e5fbf7ff3df97efdfbff5e5ff8,(m0d,[(32,[qCA,q9c]),(16,[qCB,q9f]),(24,[q0J,q0Z,qFM]),(56,[q3N,q2K,q2a,q3M]),(40,[qAa,q3F,qKL,q09,qBp,qGh]),(48,[qEz,qAb,q3E,qKK,q08,qAh,qGg])])),
(0x3ffdedfbf7effefcf2fdfbf7febcf87efdfbf7efdfbffbf3d3f7efff7cf7e5fbf7ff3d797efdfbff7e5ff8,(m0d,[(32,[qCA,q9c]),(16,[qCB,q9f]),(24,[q0J,q0Z,qFM]),(56,[q2a,q3M,q3N,q2K]),(48,[qAa,q3F,qKL,q09,qBp,qGh]),(40,[qEz,qAb,q3E,qKK,q08,qAh,qGg])])),
(0x3ffbe9fbf7efff7cf2fdfbf7fefcf87efdfbf7efdfbffbf3d3f7efff7cf7e5fbf7ff3d797efdfbff7e5ff8,(m0d,[(32,[qC9,q9Y]),(16,[qCC,q9g]),(24,[q0I,q0c,qFM]),(56,[q2Z,q3O,q3L,q2L]),(48,[qAa,q3F,qKK,q09,qBo,qGg]),(40,[qEz,qAb,q3E,qKL,q08,qAi,qGh])])),
(0x7efbf1fbf7effefaf2fdfbf7fefc3f7efdfbf7efdffe7ff7e3f7efdffdf7e9fbf7ff7e7af2fdfbff7ebc3f,(m0e,[(32,[q82,qD3]),(16,[q8K,qD9]),(24,[q0Z,q0J,qFM]),(56,[q2n,q2E,q2M,q1g]),(48,[q9R,q5h,qGZ,qEn,q00,qAS]),(40,[qKM,q7r,q4b,qGa,qEo,q01,q8w])])),
(0x7efbedfbf7effefaf0fdfbf7ff3cbf7efdfbf7efdffe7ff7e3f7efdffdf7e9fbf7ff7e7af2fdfbff7ebc3f,(m0e,[(32,[q8L,qD4]),(16,[q81,qD7]),(24,[q0c,q0I,qFM]),(56,[q2R,q2N,q2A,q1p]),(48,[q9R,q5h,qGa,qEo,q00,qAR]),(40,[qKM,q7r,q4b,qGZ,qEn,q01,q8x])])),
(0x7efbf1fbf7effefaf2fdfbf7fefc3f7efdfbf7efdffe7ff7dbf7efdffdf9e9fbf7ff7dfaf0fdfbff9ebcbf,(m0e,[(32,[q8L,qD4]),(16,[q81,qD7]),(24,[q0c,q0I,qFM]),(56,[q2A,q1p,q2R,q2N]),(40,[q9R,q5h,qGa,qEo,q00,qAR]),(48,[qKM,q7r,q4b,qGZ,qEn,q01,q8x])])),
(0x7efbedfbf7effefaf0fdfbf7ff3cbf7efdfbf7efdffe7ff7dbf7efdffdf9e9fbf7ff7dfaf0fdfbff9ebcbf,(m0e,[(32,[q82,qD3]),(16,[q8K,qD9]),(24,[q0Z,q0J,qFM]),(56,[q2M,q1g,q2n,q2E]),(40,[q9R,q5h,qGZ,qEn,q00,qAS]),(48,[qKM,q7r,q4b,qGa,qEo,q01,q8w])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7e3f7effebff7e9fbf7ff3dfaf2fdfbff5e7c3f,(m2Y,[(32,[qEQ,q1G,q1K,q23,q01]),(24,[q84,q7i,q6y,q7D,q7P,q9n]),(56,[q54,q7I,q8z,q2x,q6m,q8D]),(16,[q3Q,qKN,q15,qKO,qFN]),(40,[q7s,q1R,q1T,qKP,q24,qBE,q09]),(48,[qGb,q55,q2d,qMU,qEB,q00,q08])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7e3f7effebff7e9fbf7ff3dfaf2fdfbff5e7c3f,(m2Y,[(32,[qDw,q1G,q1D,q23,q01]),(24,[q83,q7j,q6x,q7C,q7Q,q9o]),(56,[q55,q7I,q8y,q2d,q6m,q8C]),(16,[q3X,qKN,q10,qKQ,qFN]),(40,[q7s,q1R,q1T,qKR,q24,qBD,q09]),(48,[qI3,q54,q2x,qMV,qEA,q00,q08])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7e3f7effefcf7e9fbf7ff3dfaf2fdfbff5e7c3f,(m0f,[(24,[q4I,q3o,qKS,qKT,qFO]),(32,[qSD,qKU,qBf,q1G,q23,q01]),(40,[qSE,qKG,q7s,qDi,q1R,q24,q09]),(16,[q3Q,q8a,qKN,qKO,qFN]),(56,[qKV,qFE,q7I,q54,q6m,q2x,q4Y,q53,q8J]),(48,[qSF,qOu,q55,q2d,q3T,q10,q08,q00,q8M])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7e3f7effefcf7e9fbf7ff3dfaf2fdfbff5e7c3f,(m0f,[(24,[q5Q,q3n,qKS,qKW,qFO]),(32,[qSG,qKX,qBd,q1G,q23,q01]),(40,[qSH,qKH,q7s,qDj,q1R,q24,q09]),(16,[q3X,q8b,qKN,qKQ,qFN]),(56,[qKY,qFH,q7I,q55,q6m,q2d,q3T,q3m,q8I]),(48,[qSI,qOv,q54,q2x,q4Y,q15,q08,q00,q8M])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7e3f7effefcf7e9fbf7ff3dbff2fdfbff5e7c3f,(m2Z,[(40,[qEH,q1R,q1I,q24,q09]),(32,[q1G,q12,qEh,q23,qKZ,q01]),(16,[q84,q7i,q6y,q7D,q7P,q9n]),(56,[q54,q7I,q7k,q2x,q6m,qB6]),(24,[q3o,qKS,q15,qKT,qFO]),(48,[q55,qCS,q2d,qJ4,qDO,q08,q00])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7e3f7effefcf7e9fbf7ff3dbff2fdfbff5e7c3f,(m2Z,[(40,[qDr,q1R,q1B,q24,q09]),(32,[q1G,q12,qEi,q23,qKa,q01]),(16,[q83,q7j,q6x,q7C,q7Q,q9o]),(56,[q55,q7I,q7e,q2d,q6m,qB7]),(24,[q3n,qKS,q10,qKW,qFO]),(48,[q54,qCT,q2x,qJ5,qDP,q08,q00])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7e3f7effefc7fe9fbf7ff3dfaf2fdfbff5e7c3f,(m2a,[(16,[qEQ,q1K]),(32,[q4I,q12,qEh]),(24,[q15,qN8,qSJ,qDJ]),(56,[q2x,q6m,q7k,q3K,q0D,qDI]),(48,[q2d,q4M,q3J,q00,q1Q,q08]),(40,[qOw,q7s,qAT,q24,qBE,qK8,qKb,qKG,qDi,q6C,q1R,q09])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7e3f7effefc7fe9fbf7ff3dfaf2fdfbff5e7c3f,(m2a,[(16,[qDw,q1D]),(32,[q5Q,q12,qEi]),(24,[q10,qSK,qNB,qDJ]),(56,[q2d,q6m,q7e,q3J,q0D,qDI]),(48,[q2x,q4C,q3K,q00,q1Q,q08]),(40,[qOw,q7s,qAT,q24,qBD,qKH,qDj,q6c,qKA,qKc,q1R,q09])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7e3f7effefcf7e9fbf7ff1ffaf2fdfbff5e7c3f,(m2b,[(32,[qEH,q1I]),(16,[q8a,q1T,qKP]),(24,[q15,qSL,qSM,qFP]),(56,[qKd,q54,q7I,q8z,q5E,qC6,q14]),(48,[qKe,q55,q4B,q5F,q08,q00,q1H]),(40,[qOx,qEZ,qC5,q23,qKZ,qK8,qKb,qKU,qBf,q5t,q01,q1G])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7e3f7effefcf7e9fbf7ff1ffaf2fdfbff5e7c3f,(m2b,[(32,[qDr,q1B]),(16,[q8b,q1T,qKR]),(24,[q10,qSN,qSO,qFP]),(56,[qKe,q55,q7I,q8y,q5F,qC6,q14]),(48,[qKd,q54,q40,q5E,q08,q00,q1H]),(40,[qOx,qEZ,qC5,q23,qKa,qKX,qBd,q5s,qKA,qKc,q01,q1G])])),
(0x7efbedfbf7effe7bf2fdfbf7effd787efdfbf7efdfbffdf7e3f7effefcf7e9fbf7ff3dfaf2fdfbff5e7c3f,(0x1000000000000810000000000008100000000000000020408000000800000000000000002000000204080,[(24,[q3T,q10,q8M]),(40,[q4M,q3J,q1G,q01,q1Q]),(56,[q2x,q54,q0A,q0u,qAF,qDn]),(16,[qGb,qMU,qEB]),(32,[q4I,qCS,qJ4,qDO]),(48,[q7s,q4B,q5F,q1R,q09,q1H])])),
(0x7ef8fdfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7e3f7effefcf7e9fbf7ff3dfaf2fdfbff5e7c3f,(0x1020000000000010200000000000100000000000000020408000000800000000000000002000000204080,[(24,[q4Y,q15,q8M]),(40,[q4C,q3K,q1G,q01,q1Q]),(56,[q2d,q55,q0A,q0u,qAF,qDn]),(16,[qI3,qMV,qEA]),(32,[q5Q,qCT,qJ5,qDP]),(48,[q7s,q40,q5E,q1R,q09,q1H])])),
(0x7efbf1fbf7effe7bf4fdfbf7febcf87efdfbf7efdfbffdf7e3f7effefcf7e9fbf7ff3dfaf2fdfbff5e7c3f,(m2c,[(32,[qA3,qSP,qGE]),(24,[q10,q15,q8M]),(16,[qSQ,q99,qGD]),(48,[q6e,q6p,q1W,q09,q1R]),(40,[q2U,q35,q1V,q01,q1G]),(56,[q2x,q2d,q54,q55,q0A,q0u,qAF,qDn])])),
(0x7ef9e9fbf7effefbf2fdfbf7ff3d787efdfbf7efdfbffdf7e3f7effefcf7e9fbf7ff3dfaf2fdfbff5e7c3f,(m2c,[(32,[qSR,qA4,qGF]),(24,[q10,q15,q8M]),(16,[q9B,qSS,qGB]),(48,[q6e,q6p,q1W,q09,q1R]),(40,[q2U,q35,q1V,q01,q1G]),(56,[q2x,q2d,q54,q55,q0A,q0u,qAF,qDn])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffbf3d3f7efff7cf7e5fbf7ff7dbff0fdfbff9ebcbf,(m2d,[(40,[q6X,q1Q,q1J,q24,q08]),(24,[q68,qCL,qB4,q7Z,q9q,q9K]),(56,[q4G,qAc,q3S,q7n,q86,q9k]),(16,[q3q,qKf,q0q,qKT,qFO]),(32,[q4U,q1H,q0t,qEh,q23,qKg,q00]),(48,[q4H,qAk,q36,qJ1,qDK,q09,q01])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffbf3d3f7efff7cf7e5fbf7ff7dbff0fdfbff9ebcbf,(m2d,[(40,[q5Y,q1Q,q1C,q24,q08]),(24,[q6b,qCM,qB3,q7Y,q9r,q9L]),(56,[q4H,qAc,q36,q7n,q7m,q9l]),(16,[q3p,qKf,q0j,qKW,qFO]),(32,[q4U,q1H,q0t,qEi,q23,qKh,q00]),(48,[q4G,qAj,q3S,qJ3,qDL,q09,q01])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffbf3d3f7efff7cf7e5fbf7ff7dfaf0fdfbff9ebcbf,(m0f,[(24,[q60,q3B,qKi,qKO,qFN]),(40,[qST,qKI,qDk,q1Q,q24,q08]),(32,[qSU,qKj,q4U,qBj,q1H,q23,q00]),(16,[q3q,q7G,qKf,qKT,qFO]),(56,[qKV,qFE,qAc,q4G,q7n,q3S,q4Y,q53,q8J]),(48,[qSV,qOy,q4H,q36,q3T,q0j,q09,q01,q8P])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffbf3d3f7efff7cf7e5fbf7ff7dfaf0fdfbff9ebcbf,(m0f,[(24,[q61,q3P,qKi,qKQ,qFN]),(40,[qSW,qKJ,qDl,q1Q,q24,q08]),(32,[qSX,qKk,q4U,qBh,q1H,q23,q00]),(16,[q3p,q8d,qKf,qKW,qFO]),(56,[qKY,qFH,qAc,q4H,q7n,q36,q3T,q3m,q8I]),(48,[qSY,qOz,q4G,q3S,q4Y,q0q,q09,q01,q8P])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffbf3d3f7efff3ff7e5fbf7ff7dfaf0fdfbff9ebcbf,(m2e,[(32,[q8n,q1H,q1O,q23,q00]),(40,[q1Q,q1S,qKP,q24,qBG,q08]),(16,[q68,qCL,qB4,q7Z,q9q,q9K]),(56,[q90,q4G,qAc,q3S,q7n,q9E]),(24,[q3B,qKi,q0q,qKO,qFN]),(48,[qDy,q4H,q36,qMW,qED,q01,q09])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffbf3d3f7efff3ff7e5fbf7ff7dfaf0fdfbff9ebcbf,(m2e,[(32,[q8N,q1H,q1L,q23,q00]),(40,[q1Q,q1S,qKR,q24,qBF,q08]),(16,[q6b,qCM,qB3,q7Y,q9r,q9L]),(56,[q91,q4H,qAc,q36,q7n,q9C]),(24,[q3P,qKi,q0j,qKQ,qFN]),(48,[qEe,q4G,q3S,qMX,qEC,q01,q09])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffbf3d3f7efff7cf7e5fbf7ff5ffaf0fdfbff9ebcbf,(m2f,[(32,[q8n,q1O]),(16,[q7G,q0t,qEh]),(24,[q0q,qNF,qSZ,qDN]),(56,[qGR,q3S,q7n,q86,q3K,qDM,q0E]),(48,[qGQ,q36,q41,q3J,q01,q1R,q09]),(40,[qP0,qBH,qEa,q24,qBG,qKl,qKE,qKI,qDk,q6E,q1Q,q08])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffbf3d3f7efff7cf7e5fbf7ff5ffaf0fdfbff9ebcbf,(m2f,[(32,[q8N,q1L]),(16,[q8d,q0t,qEi]),(24,[q0j,qSa,qNI,qDN]),(56,[qGQ,q36,q7n,q7m,q3J,qDM,q0E]),(48,[qGR,q3S,q3u,q3K,q01,q1R,q09]),(40,[qP0,qBH,qEa,q24,qBF,qKJ,qDl,q6d,qKm,qKF,q1Q,q08])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffbf3d3f7efff7c7fe5fbf7ff7dfaf0fdfbff9ebcbf,(m2g,[(16,[q6X,q1J]),(32,[q60,q1S,qKP]),(24,[q0q,qSb,qSc,qFQ]),(56,[q4G,qAc,q90,q5E,q13,qC7]),(48,[q4H,q3t,q5F,q09,q01,q1G]),(40,[qP1,qA7,q4U,q23,qKg,qKl,qKE,qKj,qBj,q6B,q00,q1H])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffbf3d3f7efff7c7fe5fbf7ff7dfaf0fdfbff9ebcbf,(m2g,[(16,[q5Y,q1C]),(32,[q61,q1S,qKR]),(24,[q0j,qSd,qSe,qFQ]),(56,[q4H,qAc,q91,q5F,q13,qC7]),(48,[q4G,q3j,q5E,q09,q01,q1G]),(40,[qP1,qA7,q4U,q23,qKh,qKk,qBh,q6A,qKm,qKF,q00,q1H])])),
(0x7efbedfbf7effe7bf2fdfbf7effd787efdfbf7efdfbffbf3d3f7efff7cf7e5fbf7ff7dfaf0fdfbff9ebcbf,(0x1000000000000810000000000008100000000000000020008000000800004000000400002000000200080,[(24,[q3T,q0j,q8P]),(48,[q3t,q5F,q1Q,q08,q1G]),(56,[q3S,q4G,q0B,q0v,qAG,qDo]),(16,[qAk,qJ1,qDK]),(32,[q60,qDy,qMW,qED]),(40,[q4U,q41,q3J,q1H,q00,q1R])])),
(0x7ef8fdfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffbf3d3f7efff7cf7e5fbf7ff7dfaf0fdfbff9ebcbf,(0x1020000000000010200000000000100000000000000020008000000800004000000400002000000200080,[(24,[q4Y,q0q,q8P]),(48,[q3j,q5E,q1Q,q08,q1G]),(56,[q36,q4H,q0B,q0v,qAG,qDo]),(16,[qAj,qJ3,qDL]),(32,[q61,qEe,qMX,qEC]),(40,[q4U,q3u,q3K,q1H,q00,q1R])])),
(0x7efbf1fbf7effe7bf4fdfbf7febcf87efdfbf7efdfbffbf3d3f7efff7cf7e5fbf7ff7dfaf0fdfbff9ebcbf,(m2h,[(32,[qP2,qAu,qCm]),(24,[q0j,q0q,q8P]),(16,[qA5,qOL,qCn]),(48,[q67,q6a,q1V,q08,q1Q]),(40,[q2f,q3I,q1W,q00,q1H]),(56,[q3S,q36,q4G,q4H,q0B,q0v,qAG,qDo])])),
(0x7ef9e9fbf7effefbf2fdfbf7ff3d787efdfbf7efdfbffbf3d3f7efff7cf7e5fbf7ff7dfaf0fdfbff9ebcbf,(m2h,[(32,[qAv,qP3,qCl]),(24,[q0j,q0q,q8P]),(16,[qOM,qA6,qCo]),(48,[q67,q6a,q1V,q08,q1Q]),(40,[q2f,q3I,q1W,q00,q1H]),(56,[q3S,q36,q4G,q4H,q0B,q0v,qAG,qDo])])),
(0x3ffdf1fbf7effefaf2fdfbf7fefcf87efdfbf7efdfbffdf7dbf7efff7cf7e5fbf7ff7d79f0fdfbff5e7c3f,v00),
(0x3ffbedfbf7efff7af2fdfbf7ff3cf87efdfbf7efdfbffdf7dbf7efff7cf7e5fbf7ff7d79f0fdfbff5e7c3f,v00),
(0x3ffdf1fbf7effefbf2fdfbf7febcf87efdfbf7efdfbffdf7dbf7efff7cf7e5fbf7ff7d79f0fdfbff5e7c3f,v00),
(0x3ffbe9fbf7efff7bf2fdfbf7ff3cf87efdfbf7efdfbffdf7dbf7efff7cf7e5fbf7ff7d79f0fdfbff5e7c3f,v00),
(0x7e7ff1fbf7effefbf4fdfbf7febcbf7efdfbf7efdfbffdf7dbf7efff7cf5e5fbf7ff7d3ff0fdfbff7e7c3f,v0i),
(0x3ffdf1fbf7effefbf2fdfbf7febcbf7efdfbf7efdfbffdf7dbf7efff7cf5e5fbf7ff7d3ff0fdfbff7e7c3f,v0A),
(0x7efbf1fbf7effe7a7efdfbf7fedff97efdfbf7efdfbffdf7dbf7efff7cf5e5fbf7ff7d3ff0fdfbff7e7c3f,v1Y),
(0x7ef9edfbf7effefa7efdfbf7ff1ff97efdfbf7efdfbffdf7dbf7efff7cf5e5fbf7ff7d3ff0fdfbff7e7c3f,v1Z),
(0x7efbe9fbf7efdffbf2fdfbf7ff3d3f7efdfbf7efdfbffdf7dbf7efff7cf5e5fbf7ff7d3ff0fdfbff7e7c3f,v0j),
(0x3ffbe9fbf7efff7bf2fdfbf7ff3cbf7efdfbf7efdfbffdf7dbf7efff7cf5e5fbf7ff7d3ff0fdfbff7e7c3f,v0B),
(0x7efbedfbf7effe7b7efdfbf7effd797efdfbf7efdfbffdf7d3f7efff7cf7e5fbf7ff7dbff0fdfbff5e7c3f,v1S),
(0x7ef8fdfbf7effefbf4fdfbf7fedff97efdfbf7efdfbffdf7d3f7efff7cf7e5fbf7ff7dbff0fdfbff5e7c3f,v1T),
(0x7efbf1fbf7effe7b7efdfbf7fe9ff97efdfbf7efdfbffdf7d3f7efff7cf7e5fbf7ff7dbff0fdfbff5e7c3f,v1Y),
(0x3ffdf1fbf7effefaf2fdfbf7fefcbf7efdfbf7efdfbffdf7d3f7efff7cf7e5fbf7ff7dbff0fdfbff5e7c3f,v0A),
(0x3ffbedfbf7efff7af2fdfbf7ff3cbf7efdfbf7efdfbffdf7d3f7efff7cf7e5fbf7ff7dbff0fdfbff5e7c3f,v0B),
(0x7ef9e9fbf7effefb7efdfbf7ff1ff97efdfbf7efdfbffdf7d3f7efff7cf7e5fbf7ff7dbff0fdfbff5e7c3f,v1Z),
(0x3ffdf1fbf7effefaf2fdfbf7fefcf87efdfbf7efdfbffdf7d3f7efff7cf5e5fbf7ff7df9f0fdfbff7e7c3f,v00),
(0x3ffbedfbf7efff7af2fdfbf7ff3cf87efdfbf7efdfbffdf7d3f7efff7cf5e5fbf7ff7df9f0fdfbff7e7c3f,v00),
(0x3ffdf1fbf7effefbf2fdfbf7febcf87efdfbf7efdfbffdf7d3f7efff7cf5e5fbf7ff7df9f0fdfbff7e7c3f,v00),
(0x3ffbe9fbf7efff7bf2fdfbf7ff3cf87efdfbf7efdfbffdf7d3f7efff7cf5e5fbf7ff7df9f0fdfbff7e7c3f,v00),
(0x3ffdedfbf7effe3ff2fdfbf7fefd787efdfbf7efdfbffdf7d3f7efff7cf7e5fbf7ff7dbff0fdfbff5e7c3f,v1U),
(0x3ff9edfbf7efff3ff4fdfbf7fefcf87efdfbf7efdfbffdf7d3f7efff7cf7e5fbf7ff7dbff0fdfbff5e7c3f,v1V),
(0x3ffdf1fbf7effe7af2fdfbf7fedff87efdfbf7efdfbffdf7d3f7efff7cf7e5fbf7ff7dbff0fdfbff5e7c3f,v0W),
(0x3ffdf1fbf7efff7af2fdfbf7fefc3f7efdfbf7efdfbffdf7d3f7efff7cf7e5fbf7ff7dbff0fdfbff5e7c3f,v0C),
(0x3ff9edfbf7efff7a7efdfbf7ff3cf87efdfbf7efdfbffdf7d3f7efff7cf7e5fbf7ff7dbff0fdfbff5e7c3f,v0X),
(0x3ffdedfbf7efff7af0fdfbf7ff3cbf7efdfbf7efdfbffdf7d3f7efff7cf7e5fbf7ff7dbff0fdfbff5e7c3f,v0D),
(0x7efbe9fbf7effe3ff2fdfbf7effdf87efdfbf7efdfbffdf7d3f7efff7c7fe5fbf7ff5ffbf0fdfbff5e7c3f,v01),
(0x7ef8fdfbf7effebff6fdfbf7febcf87efdfbf7efdfbffdf7d3f7efff7c7fe5fbf7ff5ffbf0fdfbff5e7c3f,v02),
(0x3ffdf1fbf7effefaf2fdfbf7fefc3f7efdfbf7efdfbffdf7d3f7efff7c7fe5fbf7ff5ffbf0fdfbff5e7c3f,v03),
(0x3ffbedfbf7efff7af0fdfbf7ff3cbf7efdfbf7efdfbffdf7d3f7efff7c7fe5fbf7ff5ffbf0fdfbff5e7c3f,v04),
(0x7efbedfbf7effe3ff2fdfbf7fefd3f7efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f,(m0Q,[(56,[q2w,q2S,q1F,q0G]),(48,[q2T,q3G,q0H,q1E]),(32,[q1l,q2o,q1b,q0C]),(40,[q1k,q33,q7Q,q1a,q0F]),(24,[q0K,qCl,q6o,q4J,q48,q0x,q6G,q10,q1v]),(16,[q0L,q4K,q49,q1s,q1q,q0l,q3s,q0j,q1o])])),
(0x7ef9edfbf7effebff4fdfbf7fefcbf7efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f,(m0Q,[(56,[q2w,q2S,q1N,q0C]),(48,[q2T,q3G,q0F,q1M]),(32,[q1l,q2o,q1i,q0G]),(40,[q1k,q33,q7P,q1h,q0H]),(24,[q0K,qCm,q6n,q4i,q46,q6F,q0w,q26,q15]),(16,[q0L,q4j,q47,q25,q1y,q3r,q0k,q1x,q0q])])),
(0x7e7fedfbf7effefcf4fdfbf7febcbf7efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f,v0i),
(0x3ffdedfbf7effefcf2fdfbf7febcbf7efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f,v0A),
(0x7efbe9fbf7efdffcf2fdfbf7fefd3f7efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f,v0j),
(0x3ffbe9fbf7efff7cf2fdfbf7fefcbf7efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f,v0B),
(b06,(m2i,[(56,[q2S,qBh,qIF,qDA,q7c,qDt]),(32,[q0P,q1l,q0n,q9L,q04,q1b]),(40,[q33,q8y,q2O,q4n,q6l,qFR,q7x,qDd]),(48,[q22,q02,q3G,q0I,q8O,q0a,q1E]),(24,[qKo,qP4,qKp,qKq,q24,q3f,q8m,q8H,q1T,q3w,q2J]),(16,[q7W,q1s,q1q,q0l,q3s,q2l,q0e,q0j,q1o,q4d])])),
(b07,(m2i,[(56,[q2S,qBj,qIG,qDA,qDu,q7d]),(32,[q0P,q1l,q0i,q9K,q06,q1i]),(40,[q33,q8z,q5X,q2j,q6l,qE1,qDe,q7y]),(48,[q22,q02,q3G,q0J,q8Q,q0W,q1M]),(24,[qKo,qP4,qKp,qKq,q24,q9V,q3U,q8m,q1T,q2c,q4F]),(16,[q7W,q25,q1y,q3r,q0k,q2k,q0h,q1x,q0q,q4d])])),
(b06,(m2j,[(24,[q24,q4E,q9F,q0K,q4J,q6z,q1S,q48,q3v,q5L]),(56,[q6N,q2Y,qFx,qIH,qKr,q2w,q2S,q4q,q4m,q5J,q4N,q1F]),(40,[q4f,q1f,q9j,qCZ,qGL,q1k,q33,q1a,qA4,q2O,q4n,q7Q]),(16,[q7W,q0L,q4K,q49,q0l,q3s,q2l,q0e,q0j,q1o,q4d]),(48,[q6P,q02,q2W,q2T,q3G,qBd,qC9,q7J,qAm,q0I,q9A]),(32,[q39,q0P,q2X,q2o,q91,q1l,q0n,q9I,q9r,q7l,q6x])])),
(b07,(m2j,[(24,[q24,qAZ,q4L,q0K,q4i,q46,q6z,q1S,q5a,q43]),(56,[q6N,q2Y,qFw,qII,qKs,q2w,q2S,q4r,q63,q4c,q4O,q1N]),(40,[q4f,q1f,qA8,qCa,qGM,q1k,q33,q1h,qA3,q5X,q2j,q7P]),(16,[q7W,q0L,q4j,q47,q3r,q0k,q2k,q0h,q1x,q0q,q4d]),(48,[q6P,q02,q2W,q2T,q3G,qBf,qCA,qAl,q0J,q7H,q9A]),(32,[q39,q0P,q2X,q2o,q90,q1l,q0i,q9I,q9q,q6y,q85])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3110 : List Nat := [0x1dc4f000109979ad8,0x1dc4f000109979ad8,0x1e0ff000104e79628,0x1e0ff000104e79628,0x1e0ee000104f625c1,0x10f7800010ab3674f,0x10f7800010ab3674f,0x1223800012b8304df,0x1d7cf00010e179f58,0x1223800012b8304df,0x1bbb6000104de4679,0x1bbb6000104de4679,0x1e0e00001c0170997,0x1e0e00001c0170997,0x1d7d7000125c04697,0x10b7000010ff34697,0x10b7000010ff34697,0x1bbb6000104de4679,0x1bbb6000104de4679,0x1bbb6000104de4679,0x1d45d00010eca00010a1bb41c,0x12e5100019ae7000104d869da,0x148dd0001bba800019adf9909,0x19f4e000141ce6299,0x162bf000125c04697,0x162bf000125c04697,0x162bf000125c04697,0x12116000141e104fe,0x12b980001300341ff,0x12116000141e104fe,0x16da0000104ffb674,0x16da0000104ffb674,0x16da0000104ffb674,0x16da0000104ffb674,0x162bf000125c04697,0x162bf000125c04697,0x162bf000125c04697,0x12a5e00010989d7d6,0x12b980001300341ff,0x12b980001300341ff,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1d7ef00014b28098f,0x1e0ee0001674e4679,0x1d7ee000104f64691,0x1da000001469f2df4]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3110 : verify sample3110 cert3110 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3111 : List Batch := [
(b06,(m2k,[(56,[q6M,q03,q38,q2S,q2w,qBh,qAp,qMY,q0Z,qCB,q9D]),(40,[q37,q0O,q2q,q33,q5W,q1k,q8y,q0y,qAM,q8o,q7Y,q9o]),(48,[q6O,q2V,qFt,qIJ,qKt,q3G,q2T,q5Z,q6Y,q8O,q4o,q1E]),(32,[q2r,q1n,qA9,qBb,qGN,q1l,q4g,q2o,q1b,q4P,q5q,q9L,qA6]),(24,[qKp,qKq,q24,qBP,qGG,q8m,q0L,q4K,q3g,q1T,q9G,q49,q1j,q2p]),(16,[q7W,q0K,qCl,q6o,q4J,q48,q5j,q0x,q6G,q10,q1v,q0Y,q2Q,q4d])])),
(b07,(m2k,[(56,[q6M,q03,q38,q2S,q2w,qBj,qMZ,qAo,q0c,qCC,q9D]),(40,[q37,q0O,q2q,q33,q5C,q1k,q8z,q0s,qAM,q7Z,q9H,q9n]),(48,[q6O,q2V,qFs,qIK,qKu,q3G,q2T,q71,q5R,q8Q,q4p,q1M]),(32,[q2r,q1n,qAA,qC3,qGO,q1l,q4h,q2o,q1i,q6L,q5I,q9K,qA5]),(24,[qKp,qKq,q24,qGH,qBQ,q8m,q0L,q4j,qAY,q47,q3h,q1T,q3H,q1r]),(16,[q7W,q0K,qCm,q6n,q4i,q46,q5U,q6F,q0w,q26,q15,q0d,q2P,q4d])])),
(b06,(m2l,[(48,[q2T,qBd,q7a,qEL,qDB,qDb]),(40,[q0O,q1k,q0y,q5W,q05,q7Q,q1a]),(32,[q2o,q91,q4g,q6D,q77,qDW,qFS]),(24,[qKv,qP5,q24,qBP,qGG,q3l,q6z,q1S,q5K,q1s,q1q]),(16,[q7W,q2v,q0x,q6G,q10,q1v,q0Y,q2Q,q4d]),(56,[q2s,q03,q2w,q0Z,q0b,q4N,q1F])])),
(b07,(m2l,[(48,[q2T,qBf,qEM,q7b,qDB,qDa]),(40,[q0O,q1k,q0s,q5C,q07,q7P,q1h]),(32,[q2o,q90,q4h,q6D,qDZ,q78,qFT]),(24,[qKv,qP5,q24,qGH,qBQ,q5v,q3i,q6z,q1S,q25,q1y]),(16,[q7W,q2m,q6F,q0w,q26,q15,q0d,q2P,q4d]),(56,[q2s,q03,q2w,q0c,q0X,q4O,q1N])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7e3f7efff3ff5e5fbf7ff7d3ff0fdfbff9e7c3f,(m0h,[(56,[q2w,q2S,qBh,q6A,q6N,q6M,q03,q2Y,q38,q6d,qDl,q4z,q74,q8G,q4m,q4D,q5J,q0Z,q0S]),(40,[q1k,q33,q8y,q6B,q4f,q37,q0O,q1f,q36,q2q,q6C,q0U,q0y,q5p,q6Z,q72,q2O,q4n,q5W]),(48,[q2T,q3G,qBd,q5s,q6P,q6O,q02,q2W,q2V,q6c,qDj,q5Z,q6Q,q6Y,q32,q5G,q3e,q0I,q0T]),(32,[q2o,q91,q1l,q5t,q39,q2r,q0P,q2X,q1n,q2d,q6E,q0V,q0n,q4P,q5q,q6r,q1m,q50,q4g]),(24,[q4E,q6v,qCD,q9F,q0K,q4J,q3l,q6z,q1S,q5g,q12,q5K,q48,q3v,q5L,q4x,q1s,q1q,q5j]),(16,[q3f,q8m,q5S,q8H,q0L,q4K,q3g,q1T,q6R,qCE,q0t,q9G,q49,q3w,q2J,q6q,q1j,q2p,q2v])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3111 : List Nat := [0x19ae70001467804df,0x19ae700014678674f,0x1c01100012ee6e0fe,0x1e0ee000162b641e1]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3111 : verify sample3111 cert3111 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3112 : List Batch := [
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7e3f7efff3ff5e5fbf7ff7d3ff0fdfbff9e7c3f,(m0h,[(56,[q2w,q2S,qBj,q6B,q6N,q6M,q03,q2Y,q38,q6E,qDk,q9U,q4u,q75,q63,q0c,q4c,q3z,q0S]),(40,[q1k,q33,q8z,q6A,q4f,q37,q0O,q1f,q3S,q2q,q6c,q0U,q0s,q76,q73,q6g,q5X,q5C,q2j]),(48,[q2T,q3G,qBf,q5t,q6P,q6O,q02,q2W,q2V,q6C,qDi,q71,q5R,q62,q4A,q0J,q31,q5H,q0T]),(32,[q2o,q90,q1l,q5s,q39,q2r,q0P,q2X,q1n,q2x,q6d,q0V,q0i,q6L,q6s,q5I,q5m,q4h,q1u]),(24,[qAZ,q4L,q6w,qCD,q0K,q4i,q5v,q46,q3i,q6z,q1S,q5f,q12,q5a,q4y,q43,q25,q5U,q1y]),(16,[q9V,q3U,q8m,q5l,q0L,q4j,qAY,q47,q3h,q1T,q6S,qCE,q0t,q2c,q6f,q4F,q3H,q2m,q1r])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3112 : List Nat := []
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3112 : verify sample3112 cert3112 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3113 : List Batch := [
(b06,(0x1000400000000800200000000008000000000000000000408000000810000000000400002000000004080,[(56,[qIF,qAc]),(24,[q0P,q49,q0n,q04]),(48,[qP6,qIA,q8O,q4X,q01,q1E]),(40,[q44,q11,q2N]),(16,[q7W,q0e,q0C]),(32,[q2r,q1n,qA9,qBb,q3f,q8v,q8H,qFU,q4P,q5q,q3w,q2J])])),
(b07,(0x1020000000000000200000000408000000000000000000408000000810000000000400002000000004080,[(56,[qIG,qAc]),(24,[q0P,q47,q0i,q06]),(48,[qI9,qP7,q8Q,q4X,q01,q1M]),(40,[q45,q11,q2E]),(16,[q7W,q0h,q0G]),(32,[q2r,q1n,qAA,qC3,q9V,q3U,q8v,qFU,q6L,q5I,q2c,q4F])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7e3f7efff7b7fe5fbf7ff7d3ff0fdfbff9e7c3f,(0x1000400000000800200000000008000000000000000000408000000810004000000408002000000200080,[(16,[q7W,q0e,q1b,q0C]),(40,[q44,q0z,q7Q,q1a,q2M]),(48,[qFV,qC9,q7q,q4X,q01]),(56,[qKr,qBn,q4q,q4N,q1F]),(32,[q4E,q9F,q48,q4J,q6D,q77,qDW]),(24,[q39,q0P,q2X,q1s,q1q,q0n,q9I,q7l,q6x])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7e3f7efff7b7fe5fbf7ff7d3ff0fdfbff9e7c3f,(0x1020000000000000200000000408000000000000000000408000000810004000000408002000000200080,[(16,[q7W,q0h,q1i,q0G]),(40,[q45,q0z,q7P,q1h,q2A]),(48,[qFV,qCA,q7q,q4X,q01]),(56,[qKs,qBn,q4r,q4O,q1N]),(32,[qAZ,q46,q4L,q4i,q6D,qDZ,q78]),(24,[q39,q0P,q2X,q25,q1y,q0i,q9I,q6y,q85])])),
(b06,(0x1000400000000810200000000008100000000000000000408000000800004000000408000000000004080,[(16,[qP8,qSf,q5S,q49,q9L,q04,q1b]),(56,[qP9,qSg,q74,q6A,qCR,q7E,qAc,qH6]),(48,[qPA,qSh,q6Q,q2j,q0I,q02,q1G,q4X,q01]),(24,[qPB,qSi,q6v,qCD,q1s,q1q,q9I,q9r,q7l,q6x]),(32,[qJD,qKw,qKx,qKy,q24,q2r,q1n,q2d,q6E,q4P,q5q]),(40,[q44,q2O,q4n,q4V,q0f,q4M,q11,q0J,q3t,q3J])])),
(b07,(0x1020000000000010200000000408100000000000000000408000000800004000000408000000000004080,[(16,[qSj,qPC,q5l,q47,q9K,q06,q1i]),(56,[qSk,qPD,q75,q6B,qCR,q7E,qAc,qH6]),(48,[qSl,qPE,q62,q2O,q0J,q02,q1G,q4X,q01]),(24,[qSm,qPF,q6w,qCD,q25,q1y,q9I,q9q,q6y,q85]),(32,[qKz,qJC,qKx,qKy,q24,q2r,q1n,q2x,q6d,q6L,q5I]),(40,[q45,q5X,q2j,q4V,q0f,q4C,q11,q3j,q0I,q3K])])),
(b06,(0x1000400000000810200000000008100000000000000000408000000800004000000408002000000204080,[(56,[q4z,q8G,q74,q0Z,qFW,q03,q2F,q4D,q6A,qBn,qH7]),(24,[q4E,q9F,q48,q6v,q5j,qCD,q4J,q5g,q6D,q77,qDW,qFS]),(40,[q6J,q0U,q71,q0y,q44,q0O,q5W,q4W,q0g,q0c,q4B,q0z,q41,q3J]),(16,[q3f,q8v,q8H,q5S,qGN,qFU,q2v,q6R,q1b,q3w,q2J,q9L,qA6]),(48,[q5Z,q6Y,q6Q,qFV,qB5,qIJ,qFt,q6O,q2V,q5G,q7q,q4X,q01]),(32,[qKx,qKy,q24,qBP,qGG,q39,q0P,q2X,q2d,q6E,q0V,q0n,q1m,q50])])),
(b07,(0x1020000000000010200000000408100000000000000000408000000800004000000408002000000204080,[(56,[q9U,q4u,q75,q0c,qFW,q03,q2F,q3z,q6B,qBn,qH7]),(24,[qAZ,q46,q4L,q6w,q5U,qCD,q4i,q5f,q6D,qDZ,q78,qFT]),(40,[q6J,q0U,q6Y,q0s,q45,q0O,q5C,q4W,q0g,q40,q0Z,q0z,q3u,q3K]),(16,[q9V,q3U,q8v,q5l,qGO,qFU,q2m,q6S,q1i,q2c,q4F,q9K,qA5]),(48,[q71,q5R,q62,qFV,qB5,qIK,qFs,q6O,q2V,q5H,q7q,q4X,q01]),(32,[qKx,qKy,q24,qGH,qBQ,q39,q0P,q2X,q2x,q6d,q0V,q0i,q5m,q1u])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3113 : List Nat := [0x1d7d6000141ce6299,0x1b707000141e02117,0x1b707000141e02117,0x164710001b56d4206,0x19ae700014678674f,0x164710001b56d4206,0x19637000104d8674f,0x19637000104d8674f,0x19637000104d8674f,0x19637000104d8674f,0x19637000104d8674f,0x19637000104d8674f]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3113 : verify sample3113 cert3113 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3114 : List Batch := [
(0x3ffbedfbf7effe3ff2fdfbf7fefd787efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f,(m0S,[(56,[q2Y,q38,q0R,q18]),(48,[q2W,q2V,q16,q0M]),(40,[q1f,q2q,q2C,q0Q]),(32,[q1n,q2X,q7C,q29,q0N]),(16,[q0L,qCn,q4K,q49,q0Y,q3s,q10,q2l]),(24,[q0K,q6o,q4J,q48,q1j,q2v,q0e,q6G,q0j,q2Q])])),
(0x3ff9edfbf7effebff4fdfbf7fefcf87efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f,(m0S,[(56,[q2Y,q38,q0Q,q19]),(48,[q2W,q2V,q17,q0N]),(40,[q1f,q2q,q2D,q0R]),(32,[q1n,q2X,q7D,q2B,q0M]),(16,[q0L,qCo,q4j,q47,q3r,q0d,q2k,q15]),(24,[q0K,q6n,q4i,q46,q2m,q1r,q6F,q0h,q2P,q0q])])),
(0x3ffbf1fbf7effe7af2fdfbf7fedff87efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f,v0m),
(0x3ffbf1fbf7effefaf2fdfbf7fefc3f7efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f,v0E),
(0x3ff9edfbf7effefa7efdfbf7ff3cf87efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f,v0n),
(0x3ffbedfbf7effefaf0fdfbf7ff3cbf7efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f,v0F),
(b08,(m2m,[(48,[q2V,qDj,qBX,qBT,q4o,qAw]),(32,[q0P,q1n,q0n,q50,q04,q7C,q29]),(40,[q2q,q7m,q4n,q6l,q8o,qFR,qDd]),(56,[q2t,q03,q38,q0Z,qAp,q0m,q18]),(24,[qJ6,qL0,q23,qKo,qBP,qEw,q5S,q9P,q8H,q0t,q1j,q2v]),(16,[q7X,q1q,q0Y,q3s,q10,q2l,q0x,q1o,q8i])])),
(b09,(m2m,[(48,[q2V,qDi,qBv,qBT,qAx,q4p]),(32,[q0P,q1n,q0i,q5m,q06,q7D,q2B]),(40,[q2q,q86,q5X,q6l,qE1,q9H,qDe]),(56,[q2t,q03,q38,q0c,qAo,q0o,q19]),(24,[qJ6,qL0,q23,qKo,qEy,qBQ,q9V,q5l,q9P,q0t,q2m,q1r]),(16,[q7X,q25,q3r,q0d,q2k,q15,q0w,q1x,q8i])])),
(b08,(m2n,[(56,[q2w,q6N,q03,q2Y,q38,qDl,q82,q4N,qAN,q0Z,q4l]),(32,[q2o,q39,q0P,q2X,q50,q7e,q1n,q0n,q9I,q77,q9r,q6x]),(48,[q2T,qL1,qIL,q6P,qL2,q2W,q2V,q7a,q5G,q3e,q7J,q16]),(40,[q1k,qIM,qIN,q4f,qL3,q1f,q4n,q2q,q2C,q5p,q72,qB3,qAu]),(24,[qFX,q23,qBP,qEw,q6v,q9F,q0K,q4J,q7S,q12,q48,q1s,q5j]),(16,[q7X,q0L,qCn,q4K,q49,q2p,q0Y,q3s,q10,q2l,q0x,q1o,q8i])])),
(b09,(m2n,[(56,[q2w,q6N,q03,q2Y,q38,qDk,q8L,qAO,q0c,q4O,q4l]),(32,[q2o,q39,q0P,q2X,q5m,q7k,q1n,q0i,q9I,q9q,q78,q6y]),(48,[q2T,qL4,qIO,q6P,qL5,q2W,q2V,q7b,q4A,q5H,q7H,q17]),(40,[q1k,qIP,qIQ,q4f,qL6,q1f,q5X,q2q,q2D,q73,q6g,qB4,qAv]),(24,[qFX,q23,qEy,qBQ,qAZ,q6w,q0K,q4i,q46,q7S,q12,q5U,q1y]),(16,[q7X,q0L,qCo,q4j,q47,q3H,q3r,q0d,q2k,q15,q0w,q1x,q8i])])),
(b08,(m2o,[(48,[q3G,q6O,q02,q2V,q2W,qDj,q8O,qI0,q0I,q81,q4k]),(40,[q33,q37,q0O,q2q,q1f,q7m,q0y,qAM,q7Y,q7x,q9o]),(16,[q7X,q0K,q6o,q4J,q48,q0e,q6G,q1v,q0l,q0j,q2Q,q8i]),(32,[q1l,qE8,qIR,q2r,qL7,q1n,q2X,q29,q99,q1m,q4g,q7C]),(56,[q2S,qL8,qIS,q6M,qL9,q38,q2Y,q74,q8G,qAp,q7c,q18]),(24,[qL0,q23,q9P,q0L,q4K,q6R,q0t,q9G,q49,q3w,q6q])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3114 : List Nat := [0x19f4e000104f625c1,0x1964f000120f841cf,0x19637000104d8674f,0x19637000104d8674f]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3114 : verify sample3114 cert3114 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3115 : List Batch := [
(b09,(m2o,[(48,[q3G,q6O,q02,q2V,q2W,qDi,qI1,q8Q,q0J,q8K,q4k]),(40,[q33,q37,q0O,q2q,q1f,q86,q0s,qAM,q7Z,q9n,q7y]),(16,[q7X,q0K,q6n,q4i,q46,q6F,q0h,q26,q0k,q2P,q0q,q8i]),(32,[q1l,qE9,qIT,q2r,qLA,q1n,q2X,q2B,q9B,q4h,q1u,q7D]),(56,[q2S,qLB,qIU,q6M,qLC,q38,q2Y,q9U,q75,qAo,q7d,q19]),(24,[qL0,q23,q9P,q0L,q4j,qAY,q47,q6S,q0t,q6f,q4F])])),
(b08,(m2p,[(56,[q2Y,qDl,q4q,qD1,qBU,qDx]),(40,[q0O,q1f,q0y,qB3,q05,q2C]),(32,[q2X,q7e,q1m,q4g,q6D,qDW,q7l,qFS]),(48,[q1A,q02,q2W,q0I,q0p,q7J,q16]),(24,[qJA,qFX,q23,qKv,q5g,q7S,q12,q5K,q3v,q4x]),(16,[q7X,q1j,q2v,q0e,q6G,q1v,q0l,q0j,q2Q,q8i])])),
(b09,(m2p,[(56,[q2Y,qDk,qD2,q4r,qBU,qEd]),(40,[q0O,q1f,q0s,qB4,q07,q2D]),(32,[q2X,q7k,q4h,q1u,q6D,qDZ,qFT,q85]),(48,[q1A,q02,q2W,q0J,q0r,q7H,q17]),(24,[qJA,qFX,q23,qKv,q5v,q5f,q7S,q12,q4y,q43]),(16,[q7X,q2m,q1r,q6F,q0h,q26,q0k,q2P,q0q,q8i])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e3ff0fdfbff5e7c3f,(m0h,[(56,[q2w,q2S,qBh,q6A,q6N,q6M,q03,q2Y,q38,q6d,qDl,q4z,q74,q8G,q4m,q4D,q5J,q0Z,q0S]),(40,[q1k,q55,q33,q6B,q4f,q37,q0O,q1f,q2q,q7m,q6C,q0U,q0y,q5p,q6Z,q72,q2O,q4n,q5W]),(48,[q2T,q3G,qBd,q5s,q6P,q6O,q02,q2W,q2V,q6c,qDj,q5Z,q6Q,q6Y,q32,q5G,q3e,q0I,q0T]),(32,[q2o,q1l,q4H,q5t,q39,q2r,q0P,q2X,q7e,q1n,q6E,q0V,q0n,q4P,q5q,q6r,q1m,q50,q4g]),(24,[q4E,q9h,q6v,q9F,q0K,q4J,q3l,q1S,q5g,q7S,q12,q5K,q48,q3v,q5L,q4x,q1s,q1q,q5j]),(16,[q3f,q5S,q9P,q8H,q0L,q4K,q3g,q9i,q1T,q6R,q0t,q9G,q49,q3w,q2J,q6q,q1j,q2p,q2v])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3115 : List Nat := [0x19637000104f04697,0x19637000104f04697,0x19f4e000104de25a9,0x1964f000120f8629f]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3115 : verify sample3115 cert3115 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3116 : List Batch := [
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e3ff0fdfbff5e7c3f,(m0h,[(56,[q2w,q2S,qBj,q6B,q6N,q6M,q03,q2Y,q38,q6E,qDk,q9U,q4u,q75,q63,q0c,q4c,q3z,q0S]),(40,[q1k,q54,q33,q6A,q4f,q37,q0O,q1f,q2q,q86,q6c,q0U,q0s,q76,q73,q6g,q5X,q5C,q2j]),(48,[q2T,q3G,qBf,q5t,q6P,q6O,q02,q2W,q2V,q6C,qDi,q71,q5R,q62,q4A,q0J,q31,q5H,q0T]),(32,[q2o,q1l,q4G,q5s,q39,q2r,q0P,q2X,q7k,q1n,q6d,q0V,q0i,q6L,q6s,q5I,q5m,q4h,q1u]),(24,[qAZ,q4L,q9h,q6w,q0K,q4i,q5v,q46,q3i,q1S,q5f,q7S,q12,q5a,q4y,q43,q25,q5U,q1y]),(16,[q9V,q3U,q5l,q9P,q0L,q4j,qAY,q47,q3h,q9i,q1T,q6S,q0t,q2c,q6f,q4F,q3H,q2m,q1r])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3116 : List Nat := []
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3116 : verify sample3116 cert3116 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3117 : List Batch := [
(b08,(0x20400000000800000000000008100000000000000020008000000800004000000400100000000004080,[(48,[qBX,q6m]),(24,[q0P,q49,q0n,q04]),(56,[qPG,qPH,qAp,q2F,q08,q18]),(40,[q6T,q0g,q3M]),(16,[q7X,q0x,q0N]),(32,[q1l,qE8,qIR,q2r,q5S,q7u,q8H,qFY,q1j,q1m,q2v,q4g])])),
(b09,(0x20000000000800200000000400100000000000000020008000000800004000000400100000000004080,[(48,[qBv,q6m]),(24,[q0P,q47,q0i,q06]),(56,[qPI,qPJ,qAo,q2F,q08,q19]),(40,[q6U,q0g,q3O]),(16,[q7X,q0w,q0M]),(32,[q1l,qE9,qIT,q2r,q9V,q5l,q7u,qFY,q2m,q4h,q1r,q1u])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7d3f7efff3f7fe5fbf7ff7e7bf0fdfbff5e7c3f,(0x20400000000800000000000008100000000000000020408000000800004000000008100000000204080,[(40,[q6T,q0f,q2C,q3L]),(16,[q7X,q0x,q7C,q29,q0N]),(48,[qL2,qDD,q7a,q7J,q16]),(56,[qFZ,q82,q7E,q2F,q08]),(24,[q2o,q39,q0P,q0n,q9I,q77,q9r]),(32,[q6v,q9F,q48,q1m,q4g,q4J,q6D,q7l,qFS])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7d3f7efff3f7fe5fbf7ff7e7bf0fdfbff5e7c3f,(0x20000000000800200000000400100000000000000020408000000800004000000008100000000204080,[(40,[q6U,q0f,q2D,q3N]),(16,[q7X,q0w,q7D,q2B,q0M]),(48,[qL5,qDD,q7b,q7H,q17]),(56,[qFZ,q8L,q7E,q2F,q08]),(24,[q2o,q39,q0P,q0i,q9I,q9q,q78]),(32,[qAZ,q46,q6w,q4h,q1u,q4i,q6D,qFT,q85])])),
(b08,(0x1020400000000810000000000008100000000000000000408000000800004000000408000000000004080,[(48,[qPA,qSn,q5Z,q6c,q7q,qDC,q6m,qEf]),(16,[qP8,qSo,q3f,q49,q2p,q04,q7C,q29]),(24,[qPB,qSp,q4E,q9h,q1q,q9I,q77,q9r,q6x]),(32,[qPK,qKw,qLD,q23,qBP,qEw,q1l,q4H,q5t,q2r,q1m,q4g]),(40,[q6T,q4n,q0z,q4V,q0c,q4M,q0g,q3t,q5F]),(56,[qP9,qSq,q4z,q6g,q0Z,q03,q1Q,q2F,q08])])),
(b09,(0x1020000000000810200000000400100000000000000000408000000800004000000408000000000004080,[(48,[qSr,qPE,q5R,q6C,q7q,qDC,q6m,qEf]),(16,[qSs,qPC,q3U,q47,q3H,q06,q7D,q2B]),(24,[qSt,qPF,q4L,q9h,q25,q9I,q9q,q78,q6y]),(32,[qKz,qPL,qLD,q23,qEy,qBQ,q1l,q4G,q5s,q2r,q4h,q1u]),(40,[q6U,q5X,q0z,q4V,q4C,q0Z,q0g,q3j,q5E]),(56,[qSu,qPD,q4u,q5p,q0c,q03,q1Q,q2F,q08])])),
(b08,(0x1020400000000810000000000008100000000000000020408000000800004000000408000000000204080,[(48,[q6Q,q6Y,q5Z,q0I,q4X,qF4,q02,q32,q6c,qDD,qEg]),(24,[q6v,q9F,q48,q4E,q9h,q4J,q3l,q6D,qDW,q7l,qFS]),(40,[q6J,q0U,q0y,q6T,q0O,q11,q4W,q4B,q0f,q0J,q41,q5F]),(16,[q5S,q7u,q8H,q3f,qL7,qFY,q3g,q29,q99,q1j,q2v,q7C]),(56,[q74,q8G,q4z,qFZ,qBI,qIS,qL8,q2S,q6M,q4m,q7E,q2F,q08]),(32,[qLD,q23,q2o,q4H,q5t,q39,q0P,q0V,q0n,q4P,q6r])])),
(b09,(0x1020000000000810200000000400100000000000000020408000000800004000000408000000000204080,[(48,[q71,q62,q5R,q0J,q4X,qF4,q02,q31,q6C,qDD,qEg]),(24,[qAZ,q46,q6w,q4L,q9h,q4i,q3i,q6D,qDZ,qFT,q85]),(40,[q6J,q0U,q0s,q6U,q0O,q11,q4W,q40,q0f,q3u,q0I,q5E]),(16,[q9V,q5l,q7u,q3U,qLA,qFY,q3h,q2B,q9B,q2m,q1r,q7D]),(56,[q9U,q75,q4u,qFZ,qBI,qIU,qLB,q2S,q6M,q4c,q7E,q2F,q08]),(32,[qLD,q23,q2o,q4G,q5s,q39,q0P,q0V,q0i,q6s,q5I])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3117 : List Nat := [0x1d7d60001674e25a9,0x1964f000120f841cf,0x1d7d60001674e25a9,0x1d7d7000125c004f7,0x1d7d7000125c004f7,0x1d7d7000125c004f7,0x1964f000120f8629f,0x19637000104d8674f,0x1964f000120f8629f,0x1bbb7000125c004f7,0x1bbb7000125c004f7,0x1bbb7000125c004f7]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3117 : verify sample3117 cert3117 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3118 : List Batch := [
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff5ffbf0fdfbff5e7c3f,(0x20400000000800000000000008100000000000000020008000000800204000000400102000000204000,[(16,[q7X,q0l,q2C,q0Q]),(40,[q6T,q0g,q7C,q29,q3M]),(48,[qFa,q81,q2H,q7F,q09]),(56,[qL9,qDF,q7c,qAp,q18]),(24,[q6R,q9G,q49,q4K,q6l,q8o,qFR]),(32,[q33,q37,q0O,q1j,q2v,q0y,qAM,q7x,q9o])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff5ffbf0fdfbff5e7c3f,(0x20000000000800200000000400100000000000000020008000000800204000000400102000000204000,[(16,[q7X,q0k,q2D,q0R]),(40,[q6U,q0g,q7D,q2B,q3O]),(48,[qFa,q8K,q2H,q7F,q09]),(56,[qLC,qDF,q7d,qAo,q19]),(24,[qAY,q47,q6S,q4j,q6l,qE1,q9H]),(32,[q33,q37,q0O,q2m,q1r,q0s,qAM,q9n,q7y])])),
(b08,(0x20400000000800000000000008100000000000000020400000000800004000000000102000000204000,[(56,[qDx,q7n]),(32,[q0O,q48,q0y,q05]),(48,[qLE,qIV,q7J,q2W,q2H,q09,q16]),(40,[q6T,q0f,q3L]),(16,[q7X,q0l,q0Q]),(24,[q1k,qIM,qIN,q4f,q5g,qFb,q5K,q9O,q3v,q4x,q5p,q72])])),
(b09,(0x20000000000800200000000400100000000000000020400000000800004000000000102000000204000,[(56,[qEd,q7n]),(32,[q0O,q46,q0s,q07]),(48,[qGc,qLF,q7H,q2W,q2H,q09,q17]),(40,[q6U,q0f,q3N]),(16,[q7X,q0k,q0R]),(24,[q1k,qIP,qIQ,q4f,q5v,q5f,qFb,q9O,q4y,q43,q73,q6g])])),
(b08,(0x1020400000000810000000000008100000000000000020408000000800204000000400002000000204000,[(56,[q4D,q5J,q4m,q0Z,q5i,qH9,q03,q4z,q6d,qDF,qHA]),(16,[q6R,q9G,q49,q3g,q2p,q9i,q4K,q3f,q6l,q8o,qFR,qDd]),(40,[q0V,q4A,q0n,q6T,q0P,q50,q0z,q4V,q0c,q4M,q0g,q3t,q5F]),(24,[q5g,qFb,q5K,q3l,qL3,q9O,q1q,q4E,q2C,q3v,q4x,qB3,qAu]),(48,[q5G,q3e,q32,qFa,qAT,qIL,qL1,q2T,q6P,q5Z,q2H,q7F,q09]),(32,[qFc,q23,qBP,qEw,q55,q33,q6B,q37,q0O,q0U,q0y,q2O,q5W])])),
(b09,(0x1020000000000810200000000400100000000000000020408000000800204000000400002000000204000,[(56,[q63,q3z,q4c,q0c,q5i,qH9,q03,q4u,q6E,qDF,qHA]),(16,[qAY,q47,q6S,q3h,q3H,q9i,q4j,q3U,q6l,qE1,q9H,qDe]),(40,[q0V,q3e,q0i,q6U,q0P,q5m,q0z,q4V,q4C,q0Z,q0g,q3j,q5E]),(24,[q5v,q5f,qFb,q3i,qL6,q9O,q25,q4L,q2D,q4y,q43,qB4,qAv]),(48,[q4A,q5H,q31,qFa,qAT,qIO,qL4,q2T,q6P,q5R,q2H,q7F,q09]),(32,[qFc,q23,qEy,qBQ,q54,q33,q6A,q37,q0O,q0U,q0s,q5C,q2j])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3118 : List Nat := []
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3118 : verify sample3118 cert3118 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3119 : List Batch := [
(b08,(0x1020400000000810000000000008100000000000000020400000000000204000000400002000000204000,[(24,[qLG,qSv,q3l,q48,qB3,q05,q2C]),(56,[qPM,qSw,q4m,q6d,q8j,qDE,qHB,q7n]),(32,[qPN,qLH,qFc,q23,q1k,q55,q6B,q4f,q5p,q72]),(16,[qPO,qSx,q3g,q9i,q1j,q2v,qAM,q7Y,q7x,q9o]),(40,[q6T,q1m,q4g,q11,q4W,q4B,q0f,q0J,q41,q5F]),(48,[qPP,qSy,q32,q1u,q0I,q02,q1R,q2H,q09])])),
(b09,(0x1020000000000810200000000400100000000000000020400000000000204000000400002000000204000,[(24,[qSz,qLI,q3i,q46,qB4,q07,q2D]),(56,[qT0,qPQ,q4c,q6E,q8j,qDE,qHB,q7n]),(32,[qLJ,qPR,qFc,q23,q1k,q54,q6A,q4f,q73,q6g]),(16,[qT1,qPS,q3h,q9i,q2m,q1r,qAM,q7Z,q9n,q7y]),(40,[q6U,q4h,q1u,q11,q4W,q40,q0f,q3u,q0I,q5E]),(48,[qT2,qPT,q31,q1m,q0J,q02,q1R,q2H,q09])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff5fbff0fdfbff9e7c3f,(0x1000400000000800200000000008000000000000000020408000000010200000000400002000000204080,[(40,[q44,q11,q1b,q2N]),(16,[q7W,q0Y,q7Q,q1a,q0F]),(48,[qKt,qFd,q4o,q8O,q1E]),(56,[qFe,qCB,q5i,q8j,q00]),(32,[q37,q0O,q2q,q0y,qAM,q8o,q7Y]),(24,[q3g,q9G,q49,q2O,q4n,q4K,q6l,q7x,qDd])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff5fbff0fdfbff9e7c3f,(0x1020000000000000200000000408000000000000000020408000000010200000000400002000000204080,[(40,[q45,q11,q1i,q2E]),(16,[q7W,q0d,q7P,q1h,q0H]),(48,[qKu,qFd,q4p,q8Q,q1M]),(56,[qFe,qCC,q5i,q8j,q00]),(32,[q37,q0O,q2q,q0s,qAM,q7Z,q9H]),(24,[qAY,q47,q3h,q5X,q2j,q4j,q6l,qDe,q7y])])),
(b06,(0x1000400000000800200000000008000000000000000020400000000010004000000400002000000200080,[(48,[qDb,q7I]),(32,[q0O,q48,q0y,q05]),(56,[qHy,qPU,q4N,q2w,q5i,q00,q1F]),(40,[q44,q0z,q2M]),(16,[q7W,q0Y,q0F]),(24,[q4f,q1f,q9j,qCZ,q3l,qBJ,q5K,qBR,q2O,q1s,q4n,q1q])])),
(b07,(0x1020000000000000200000000408000000000000000020400000000010004000000400002000000200080,[(48,[qDa,q7I]),(32,[q0O,q46,q0s,q07]),(56,[qPV,qHz,q4O,q2w,q5i,q00,q1N]),(40,[q45,q0z,q2A]),(16,[q7W,q0d,q0H]),(24,[q4f,q1f,qA8,qCa,q5v,q3i,qBJ,qBR,q5X,q25,q2j,q1y])])),
(b06,(0x1000400000000810200000000008100000000000000020408000000000204000000400002000000204080,[(32,[q24,q37,q0O,q36,q2q,q6C,q0U,q0y,q5p,q6Z]),(24,[q3l,qBJ,q5K,q5g,qGL,qBR,q6v,q1a,qA4,q1s,q1q,q7Q]),(48,[q32,q3e,q5G,q0I,qHC,q02,q2H,q6Q,q5s,qFd,qHD]),(16,[q3g,q9G,q49,q6R,qCE,q4K,q5S,q6l,qFR,q7x,qDd]),(56,[q4m,q5J,q4D,qFe,qA7,qIH,qFx,q6N,q2Y,q74,q5i,q8j,q00]),(40,[q0V,q0n,q44,q0P,q4V,q0f,q4M,q11,q0J,q3t,q3J])])),
(b07,(0x1020000000000010200000000408100000000000000020408000000000204000000400002000000204080,[(32,[q24,q37,q0O,q3S,q2q,q6c,q0U,q0s,q76,q6g]),(24,[q5v,q3i,qBJ,q5f,qGM,qBR,q6w,q1h,qA3,q25,q1y,q7P]),(48,[q4A,q31,q5H,q0J,qHC,q02,q2H,q62,q5t,qFd,qHD]),(16,[qAY,q47,q3h,q6S,qCE,q4j,q5l,q6l,qE1,qDe,q7y]),(56,[q63,q4c,q3z,qFe,qA7,qII,qFw,q6N,q2Y,q75,q5i,q8j,q00]),(40,[q0V,q0i,q45,q0P,q4V,q0f,q4C,q11,q3j,q0I,q3K])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3119 : List Nat := [0x1bbb7000125a8674f,0x1bbb7000125a8674f,0x1bbb7000125a8674f,0x1bbb7000125a8674f,0x1dec800012137091c,0x1bbb7000125a8674f,0x1bbb7000125c04697,0x1bbb7000125c04697,0x1bbb7000125c04697,0x1d7d7000125a804df,0x1c0360001629e20f9,0x1c0360001629e20f9]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3119 : verify sample3119 cert3119 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3120 : List Batch := [
(b06,(0x1000400000000810200000000008100000000000000020400000000000204000000400002000000204000,[(48,[qPP,qT3,q5G,q5s,qET,q7F,qHE,q7I]),(24,[qLG,qT4,q5g,q48,q5j,q05,q7Q,q1a]),(16,[qPO,qT5,q6R,qCE,q2v,qAM,q8o,q7Y,q9o]),(32,[qPW,qLH,q24,qBP,qGG,q4f,q1f,q36,q6C,q2O,q4n]),(40,[q44,q4g,q4W,q0g,q0c,q4B,q0z,q41,q3J]),(56,[qPM,qT6,q4D,q5I,q0Z,q03,q1H,q5i,q00])])),
(b07,(0x1020000000000010200000000408100000000000000020400000000000204000000400002000000204000,[(48,[qT7,qPT,q5H,q5t,qET,q7F,qHE,q7I]),(24,[qT8,qLI,q5f,q46,q5U,q07,q7P,q1h]),(16,[qT9,qPS,q6S,qCE,q2m,qAM,q7Z,q9H,q9n]),(32,[qLJ,qPX,q24,qGH,qBQ,q4f,q1f,q3S,q6c,q5X,q2j]),(40,[q45,q4h,q4W,q0g,q40,q0Z,q0z,q3u,q3K]),(56,[qTA,qPQ,q3z,q4P,q0c,q03,q1H,q5i,q00])])),
(0x7e7fedfbf7effe7bf2fdfbf7effd787efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f,(0x1000400000000810200000000008100000000000000000408000000010004000000400002000000204080,[(56,[q4D,q74,q00,q0E]),(48,[q5G,q6Q,q0D,q01]),(16,[q5S,q6R,q1b,q2N]),(24,[q5g,q6v,q7Q,q1a,q2M]),(40,[q6J,q0U,q71,q0y,q0O,q4W,q0g,q0c,q4B]),(32,[q0V,q0n,q0P,q2O,q4n,q4V,q0f,q0J,q3t])])),
(0x7ef8fdfbf7efdffbf4fdfbf7fefcf87efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f,(0x1020000000000010200000000408100000000000000000408000000010004000000400002000000204080,[(56,[q3z,q75,q00,q0E]),(48,[q5H,q62,q0D,q01]),(16,[q5l,q6S,q1i,q2E]),(24,[q5f,q6w,q7P,q1h,q2A]),(40,[q6J,q0U,q6Y,q0s,q0O,q4W,q0g,q40,q0Z]),(32,[q0V,q0i,q0P,q5X,q2j,q4V,q0f,q3j,q0I])])),
(0x7e7ff1fbf7efdffbf4fdfbf7febcf87efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f,v0k),
(0x3ffdedfbf7efff7cf2fdfbf7febc3f7efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f,v0C),
(0x3ffde9fbf7efff7cf0fdfbf7fefcbf7efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f,v0D),
(0x7e7fe9fbf7efdffbf2fdfbf7ff3d787efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f,v0l),
(0x7efbf1fbf7effdbff2fdfbf7effd787efdfbf7efdfbffdf7e3f7efff7b7fe5fbf7ff5ffaf0fdfbff9e7c3f,v01),
(0x7ef6fdfbf7effebff4fdfbf7ff3cf87efdfbf7efdfbffdf7e3f7efff7b7fe5fbf7ff5ffaf0fdfbff9e7c3f,v02),
(0x3ffdedfbf7effefcf2fdfbf7febc3f7efdfbf7efdfbffdf7e3f7efff7b7fe5fbf7ff5ffaf0fdfbff9e7c3f,v03),
(0x3ffbe9fbf7efff7cf0fdfbf7fefcbf7efdfbf7efdfbffdf7e3f7efff7b7fe5fbf7ff5ffaf0fdfbff9e7c3f,v04),
(0x3ffdf1fbf7effe7bf2fdfbf7fe9ff87efdfbf7efdfbffdf7dbf7efff7cf5e5fbf7ff7d3ff0fdfbff7e7c3f,v0W),
(0x3ffdf1fbf7efff7bf2fdfbf7febc3f7efdfbf7efdfbffdf7dbf7efff7cf5e5fbf7ff7d3ff0fdfbff7e7c3f,v0C),
(0x7e7fedfbf7efdffcf4fdfbf7febcf87efdfbf7efdfbffdf7dbf7efff7cf5e5fbf7ff7d3ff0fdfbff7e7c3f,v0k),
(0x7e7fe9fbf7efdffcf2fdfbf7fefd787efdfbf7efdfbffdf7dbf7efff7cf5e5fbf7ff7d3ff0fdfbff7e7c3f,v0l),
(0x3ff9e9fbf7efff7b7efdfbf7ff3cf87efdfbf7efdfbffdf7dbf7efff7cf5e5fbf7ff7d3ff0fdfbff7e7c3f,v0X),
(0x3ffde9fbf7efff7bf0fdfbf7ff3cbf7efdfbf7efdfbffdf7dbf7efff7cf5e5fbf7ff7d3ff0fdfbff7e7c3f,v0D),
(0x7efbedfbf7effe3ff2fdfbf7effd787efdfbf7efdfbffdf7dbf7efff7c7fe5fbf7ff5ffaf0fdfbff7e7c3f,v01),
(0x7ef8fdfbf7effebff4fdfbf7fefcf87efdfbf7efdfbffdf7dbf7efff7c7fe5fbf7ff5ffaf0fdfbff7e7c3f,v02),
(0x7efbf1fbf7effe7bf4fdfbf7febcf87efdfbf7efdfbffdf7dbf7efff7c7fe5fbf7ff5ffaf0fdfbff7e7c3f,(m2q,[(40,[qBN,qGx,q0x,q1I,q0w,qJn,q0g,q4s]),(24,[q9v,q5A,q11,qJu,q1L,q0e,q0h,qBk]),(56,[q6j,q7g,qEA,q3q,qDO,q66,q7N,q8T,q8U,q8V,q9W,q3P]),(48,[q6k,qEC,q7f,q3o,q6W,qDK,q7M,q8W,q8X,q8Y,q9X,q3X]),(32,[qBO,q0l,qGz,q0k,q1J,q0f,qF0,q5O]),(16,[qJz,q0z,q0Y,q1D,q9w,qBS,q0d,q5B])])),
(0x3ffdf1fbf7effefbf2fdfbf7febc3f7efdfbf7efdfbffdf7dbf7efff7c7fe5fbf7ff5ffaf0fdfbff7e7c3f,v03),
(0x7ef9e9fbf7effefbf2fdfbf7ff3d787efdfbf7efdfbffdf7dbf7efff7c7fe5fbf7ff5ffaf0fdfbff7e7c3f,(m2q,[(40,[q1B,q0x,qBL,qGw,q0w,qJn,q0g,q4t]),(24,[qAK,q4v,q11,qJu,q0e,qCO,q1O,q0h]),(56,[qDP,q6j,q7g,q66,q7N,qEB,q3p,q8T,q8U,q8V,q9W,q3B]),(48,[q6k,qDL,q7f,q6W,qED,q7M,q3n,q8W,q8X,q8Y,q9X,q3Q]),(32,[q0l,q1C,qBM,q0k,qGy,q0f,qF0,q5P]),(16,[qJz,q0z,qAL,qCN,q0Y,q0d,q1K,q4w])])),
(0x3ffbe9fbf7efff7bf0fdfbf7ff3cbf7efdfbf7efdfbffdf7dbf7efff7c7fe5fbf7ff5ffaf0fdfbff7e7c3f,v04),
(0x7efbf1fbf7effefbf2fdfbf7febc3f7efdfbf7efdfbffdf7e3f7efff7df9e5fbf7ff7dfaf0fdfbff7e7c3f,v00),
(0x7efbe9fbf7effefbf0fdfbf7ff3cbf7efdfbf7efdfbffdf7e3f7efff7df9e5fbf7ff7dfaf0fdfbff7e7c3f,v00),
(0x7efbedfbf7effefcf2fdfbf7febc3f7efdfbf7efdfbffdf7e3f7efff7df9e5fbf7ff7dfaf0fdfbff7e7c3f,v00),
(0x7efbe9fbf7effefcf0fdfbf7fefcbf7efdfbf7efdfbffdf7e3f7efff7df9e5fbf7ff7dfaf0fdfbff7e7c3f,v00),
(0x7d7fedfbf7effe7bf2fdfbf7effd787efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfaf0fdfbff9e7c3f,v1a),
(0x7df8fdfbf7efdffbf4fdfbf7fefcf87efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfaf0fdfbff9e7c3f,v1b),
(0x7d7ff1fbf7efdffbf4fdfbf7febcf87efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfaf0fdfbff9e7c3f,v1c),
(0x3ffbedfbf7effefcf2fdfbf7febc3f7efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfaf0fdfbff9e7c3f,v0E),
(0x3ffbe9fbf7effefcf0fdfbf7fefcbf7efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfaf0fdfbff9e7c3f,v0F),
(0x7d7fe9fbf7efdffbf2fdfbf7ff3d787efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfaf0fdfbff9e7c3f,v1d),
(0x3ffbf1fbf7effe7bf2fdfbf7fe9ff87efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7af0fdfbff7e7c3f,v0m),
(0x3ffbf1fbf7effefbf2fdfbf7febc3f7efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7af0fdfbff7e7c3f,v0E),
(0x7d7fedfbf7efdffcf4fdfbf7febcf87efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7af0fdfbff7e7c3f,v1c),
(0x7d7fe9fbf7efdffcf2fdfbf7fefd787efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7af0fdfbff7e7c3f,v1d),
(0x3ff9e9fbf7effefb7efdfbf7ff3cf87efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7af0fdfbff7e7c3f,v0n),
(0x3ffbe9fbf7effefbf0fdfbf7ff3cbf7efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7af0fdfbff7e7c3f,v0F),
(0x7efbf1fbf7effefbf2fdfbf7febc3f7efdfbf7efdfbffdf7dbf7efff7df7e5fbf7ff7e7af0fdfbff9e7c3f,v00),
(0x7efbe9fbf7effefbf0fdfbf7ff3cbf7efdfbf7efdfbffdf7dbf7efff7df7e5fbf7ff7e7af0fdfbff9e7c3f,v00),
(0x7efbedfbf7effefcf2fdfbf7febc3f7efdfbf7efdfbffdf7dbf7efff7df7e5fbf7ff7e7af0fdfbff9e7c3f,v00),
(0x7efbe9fbf7effefcf0fdfbf7fefcbf7efdfbf7efdfbffdf7dbf7efff7df7e5fbf7ff7e7af0fdfbff9e7c3f,v00),
(0x7e7ff1fbf7effefbf4fdfbf7febc3f7efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7af0fdfbff7e7c3f,v0Y),
(0x3ffdf1fbf7effefbf0fdfbf7febc3f7efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7af0fdfbff7e7c3f,v05),
(0x7efbf1fbf7effe7a7efdfbf7fedff87efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7af0fdfbff7e7c3f,v0o),
(0x7ef9edfbf7effefa7efdfbf7ff1ff87efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7af0fdfbff7e7c3f,v0T),
(0x7efbe9fbf7efdffbf0fdfbf7ff3d3f7efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7af0fdfbff7e7c3f,v0Z),
(0x3ffbe9fbf7efff7bf0fdfbf7ff3c3f7efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7af0fdfbff7e7c3f,v0G),
(0x7efbedfbf7effe7b7efdfbf7effd787efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f,(0x1020400000000810000000000008100000000000000020408000000800004000000400100000000204000,[(56,[q4m,q4z,q13,q08]),(48,[q32,q5Z,q09,q14]),(24,[q3l,q4E,q2C,q3L]),(16,[q3f,q3g,q7C,q29,q3M]),(32,[q0V,q4A,q0n,q0P,q0z,q4V,q0c,q4M]),(40,[q6J,q0U,q0y,q0O,q1m,q4g,q11,q4W,q0J,q41])])),
(0x7ef8fdfbf7effefbf4fdfbf7fedff87efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f,(0x1020000000000810200000000400100000000000000020408000000800004000000400100000000204000,[(56,[q4c,q4u,q13,q08]),(48,[q31,q5R,q09,q14]),(24,[q3i,q4L,q2D,q3N]),(16,[q3U,q3h,q7D,q2B,q3O]),(32,[q0V,q3e,q0i,q0P,q0z,q4V,q4C,q0Z]),(40,[q6J,q0U,q0s,q0O,q4h,q1u,q11,q4W,q3u,q0I])])),
(0x7efbf1fbf7effe7b7efdfbf7fe9ff87efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f,v0o),
(0x3ffdf1fbf7effefaf0fdfbf7fefc3f7efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f,v05),
(0x3ffbedfbf7efff7af0fdfbf7ff3c3f7efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f,v0G),
(0x7ef9e9fbf7effefb7efdfbf7ff1ff87efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f,v0T),
(0x7efbedfbf7effe3ff0fdfbf7fefd3f7efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfaf0fdfbff9e7c3f,v1e),
(0x7ef9edfbf7effebff4fdfbf7fefc3f7efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfaf0fdfbff9e7c3f,v1f),
(0x7e7fedfbf7effefcf4fdfbf7febc3f7efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfaf0fdfbff9e7c3f,v0Y),
(0x3ffdedfbf7effefcf0fdfbf7febc3f7efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfaf0fdfbff9e7c3f,v05),
(0x7efbe9fbf7efdffcf0fdfbf7fefd3f7efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfaf0fdfbff9e7c3f,v0Z),
(0x3ffbe9fbf7efff7cf0fdfbf7fefc3f7efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfaf0fdfbff9e7c3f,v0G),
(0x3ffdf1fbf7effefaf2fdfbf7fefcf87efdfbf7efdfbffdefd3f7efff7cf5e5fbf7ff7df9f0fdfbff7ebc3f,v00),
(0x3ffbedfbf7efff7af2fdfbf7ff3cf87efdfbf7efdfbffdefd3f7efff7cf5e5fbf7ff7df9f0fdfbff7ebc3f,v00),
(b06,(m1d,[(48,[qFR,qFd]),(24,[q22,q02,q4K,q0I,q0a]),(40,[qID,qH4,q9L,q4X,q01,q1b]),(56,[q45,q1d,q2n]),(16,[q2l,q7W,q0H]),(32,[q6O,q2V,qFt,qIJ,q3w,q2J,qFU,q8v,q3f,q8H,q5Z,q6Y])])),
(b07,(m1b,[(48,[qE1,qFd]),(24,[q22,q02,q4j,q0J,q0W]),(40,[qH5,qIE,q9K,q4X,q01,q1i]),(56,[q44,q1d,q2R]),(16,[q2k,q7W,q0F]),(32,[q6O,q2V,qFs,qIK,q2c,q4F,qFU,q8v,q9V,q3U,q71,q5R])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff8ffc3f,(0x1020000000000000200000000408000000000000000020408000000010004000000408002000000200080,[(16,[q2l,q7W,q0H,q1E]),(56,[q45,q1U,q4N,q1F,q1p]),(40,[qFV,q9r,q7q,q4X,q01]),(48,[q7I,qIB,qGL,qH2,qA4,q7Q,q1a]),(32,[q3v,q5L,q4J,q48,q7a,qEL,qDB]),(24,[q6P,q02,q2W,q1s,q1q,q7J,qAm,q0I,q9A])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff8ffc3f,(0x1000400000000800200000000008000000000000000020408000000010004000000408002000000200080,[(16,[q2k,q7W,q0F,q1M]),(56,[q44,q1U,q4O,q1N,q1g]),(40,[qFV,q9q,q7q,q4X,q01]),(48,[q7I,qGM,qH3,qIC,qA3,q7P,q1h]),(32,[q5a,q43,q4i,q46,qEM,q7b,qDB]),(24,[q6P,q02,q2W,q25,q1y,qAl,q0J,q7H,q9A])])),
(b06,(0x1020000000000010200000000408100000000000000020008000000000204000000408000000000200080,[(16,[qPY,qIW,q6q,q4K,q8O,q0a,q1E]),(48,[qPZ,qLL,q72,q6B,q2O,q4n,qHC,q2H,qFd,qHD]),(40,[qPa,qLM,q6r,q63,q0n,q1G,q4X,q01]),(24,[qMa,qIX,q4x,q12,q1s,q1q,qC9,q7J,qAm,q9A]),(32,[qHF,qMb,qLN,qLO,q24,q6O,q2V,q6c,qDj,q5Z,q6Y]),(56,[q45,q4m,q5J,q7U,q1P,q2y,q1d,q3D,q0i,q3K])])),
(b07,(0x1000400000000810200000000008100000000000000020008000000000204000000408000000000200080,[(16,[qIY,qPb,q6f,q4j,q8Q,q0W,q1M]),(48,[qLP,qPc,q73,q6A,q5X,q2j,qHC,q2H,qFd,qHD]),(40,[qLQ,qPd,q6s,q5J,q0i,q1G,q4X,q01]),(24,[qIZ,qMc,q4y,q12,q25,q1y,qCA,qAl,q7H,q9A]),(32,[qMd,qHG,qLN,qLO,q24,q6O,q2V,q6C,qDi,q71,q5R]),(56,[q44,q63,q4c,q7U,q1P,q2z,q1d,q0n,q3C,q3J])])),
(b06,(0x1020000000000010200000000408100000000000000020408000000000204000000408002000000200080,[(48,[q5p,q6Z,q72,q0y,qPe,qLR,q0O,qET,q7F,qHE,q7I,q6B,q5W]),(24,[q3v,q5L,q4x,q4J,qPf,qIa,q48,q12,q7a,qEL,qDB,qDb,q5j]),(16,[q3w,q2J,q6q,qFU,qKt,qMe,q8v,qIb,q3f,q8H,q8O,q4o,q2v,q1E]),(40,[q4P,q5q,q6r,qFV,qB5,qBb,qPg,qA9,qLS,q2r,q1n,q7q,q4X,q4g,q01]),(32,[qLN,qLO,qBP,q24,qGG,q6P,q02,q2W,q6c,qDj,q32,q3e,q0I,q0T]),(56,[q2s,q0S,q5I,q0Z,q45,q03,q4D,q7V,q1Y,q3Z,q0s,q1U,q2e,q3K])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3120 : List Nat := [0x1dc870001674804df,0x111c0000141d7b41c,0x111c0000141d7b41c,0x1b7060001629e41c9,0x12ca500014678000104d92074,0x1b7060001629e41c9,0x1d730000104ff9784,0x19ae6000104de4679,0x19ae6000104de4679,0x19ae7000141e062b7,0x12ea800014f7fc037,0x19ae7000141e062b7,0x122320001301504f1,0x122320001301504f1,0x122320001301504f1,0x122320001301504f1,0x122320001301504f1,0x122320001301504f1,0x122320001301504f1,0x122320001301504f1,0x1bba800019ad9000125a84679,0x1bc3a0001b78b000125a84679,0x1933900010c6541d6,0x1bbb60001469604f1,0x1933900010c6541d6,0x19ae700014678674f,0x19ae700014678674f,0x19ae700014678674f,0x1dec8000104ff24ac,0x1bdc4000148b02eb7,0x1bdc4000148b02eb7,0x1b70700014678674f,0x1b70700014678674f,0x1b70700014678674f]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3120 : verify sample3120 cert3120 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3121 : List Batch := [
(b07,(0x1000400000000810200000000008100000000000000020408000000000204000000408002000000200080,[(48,[q76,q6g,q73,qLT,q0s,qPh,q0O,qET,q7F,qHE,q7I,q6A,q5C]),(24,[q5a,q43,q4y,qIc,q4i,qPi,q46,q12,qEM,q7b,qDB,qDa,q5U]),(16,[q2c,q4F,q6f,qFU,qKu,q8v,qId,qMf,q9V,q3U,q8Q,q4p,q2m,q1M]),(40,[q6L,q5I,q6s,qFV,qB5,qC3,qAA,qLU,qPj,q2r,q1n,q7q,q4X,q4h,q01]),(32,[qLN,qLO,q24,qGH,qBQ,q6P,q02,q2W,q6C,qDi,q4A,q0J,q31,q0T]),(56,[q2s,q0S,q4P,q0c,q44,q03,q3z,q7V,q1Y,q0y,q3Y,q1U,q2g,q3J])])),
(b06,(m2r,[(24,[q9r,qC9]),(32,[q2j,q0I,q63,q0n,q02,q1G]),(16,[qP6,qIA,q8O,qID,qH4,q9L,q1E,q1b]),(56,[q2y,q45,q0B]),(48,[q4M,q44,q0D]),(40,[qJD,qKw,q5Z,q6Y,qHF,qMb,q4P,q5q,qIJ,qFt,qBb,qA9,q2r,q6O,q1n,q2V])])),
(b07,(m2r,[(24,[q9q,qCA]),(32,[q2O,q0J,q5J,q0i,q02,q1G]),(16,[qI9,qP7,q8Q,qH5,qIE,q9K,q1M,q1i]),(56,[q2z,q44,q0B]),(48,[q4C,q45,q0D]),(40,[qKz,qJC,q71,q5R,qMd,qHG,q6L,q5I,qIK,qFs,qC3,qAA,q2r,q6O,q1n,q2V])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf3d3f7efff7df5e5fbf7ff7e79f0fdfbff9ebc3f,v00),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf3d3f7efff7df5e5fbf7ff7e79f0fdfbff9ebc3f,v00),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf3d3f7efff7d7fe5fbf7ff7e7af0fdfbff7ebc3f,(m2s,[(56,[q6U,q86,q8z,q7Z,q3N]),(24,[q9k,q3w,q77,q23,q1E]),(48,[q0O,qLV,q8Z,qIU,q7O,qB7,q7Y,qLW]),(40,[qTB,qPk,qAz,qTC,qPl,q4X,qDB,qDy,qTD,qMe,qTE,qHH,q2v,qFS]),(32,[qG9,q6E,q24,q6c,q99,q7y,q0p,q16]),(16,[qTF,q9h,qCD,q7a,q6G,q1v,q66,q0H])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf3d3f7efff7d7fe5fbf7ff7e7af0fdfbff7ebc3f,(m2t,[(56,[q6T,q7m,q8y,q7Y,q3L]),(24,[q9l,q4F,q78,q23,q1M]),(48,[q0O,qLV,q8Z,qIS,q7O,qB6,q7Z,qLW]),(40,[qTG,qPk,qB0,qTH,qPm,q4X,qDB,qEe,qTI,qMf,qTJ,qHI,q2m,qFT]),(32,[qG8,q6d,q24,q6C,q9B,q7x,q0r,q17]),(16,[qTK,q9h,qCD,q7b,q6F,q26,q6j,q0F])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffcffd3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f,(0x20000000000800200000000400100000000000000020008000000800204000000400100000000204080,[(56,[q6U,q1Y,q18,q2Z]),(16,[q1v,q7X,q16,q0M]),(48,[qFa,q7Y,q2H,q7F,q09]),(40,[q6m,qIe,qL7,qHH,q99,q7C,q29]),(24,[q3w,q6q,q4K,q49,qBT,q4o,qAw]),(32,[q3G,q6O,q02,q1j,q2v,q8O,qI0,q0I,q4k])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffcffd3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f,(0x20400000000800000000000008100000000000000020008000000800204000000400100000000204080,[(56,[q6T,q1Y,q19,q2a]),(16,[q26,q7X,q17,q0N]),(48,[qFa,q7Z,q2H,q7F,q09]),(40,[q6m,qLA,qHI,qIf,q9B,q7D,q2B]),(24,[q6f,q4F,q4j,q47,qBT,qAx,q4p]),(32,[q3G,q6O,q02,q2m,q1r,qI1,q8Q,q0J,q4k])])),
(b08,(0x20000000000800200000000400100000000000000020008000000800004000000008100000000200080,[(40,[qDW,qDD]),(32,[q1A,q02,q4J,q0I,q0p]),(48,[qIg,qHJ,qB3,q1f,q2H,q09,q2C]),(56,[q6U,q1P,q2K]),(16,[q1v,q7X,q0M]),(24,[q2T,qL1,qIL,q6P,q3v,q4x,q9O,qFb,q5G,q5g,q3e,q5K])])),
(b09,(0x20400000000800000000000008100000000000000020008000000800004000000008100000000200080,[(40,[qDZ,qDD]),(32,[q1A,q02,q4i,q0J,q0r]),(48,[qHK,qIh,qB4,q1f,q2H,q09,q2D]),(56,[q6T,q1P,q2L]),(16,[q26,q7X,q0N]),(24,[q2T,qL4,qIO,q6P,q4y,q43,q9O,qFb,q4A,q5v,q5H,q5f])])),
(b08,(0x1020000000000810200000000400100000000000000020008000000800204000000408000000000204080,[(56,[q0S,q0Z,q6U,q03,q1U,q7U,q3Z,q1Y,q2e,q0i,q5E]),(32,[qBP,q23,qEw,q3G,qBd,q5s,q6O,q02,q6Q,q6Y,q0I,q0T]),(24,[q3v,q4x,q5L,q9O,qL2,qMg,qFb,qIa,q7a,q5g,q5K,q7J,q1q,q16]),(16,[q3w,q6q,q2J,q4K,qPn,qIb,q49,q1T,qBX,qBT,q4o,qAw,q2p]),(48,[q5p,q72,q6Z,qFa,qAT,qIN,qPo,qIM,qLR,q1k,q4f,q2H,q7F,q4n,q09]),(40,[q4P,q6r,q5q,q0n,qPp,qLS,q7q,q0P,qDC,q6E,q6m,qEf,q50])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3121 : List Nat := [0x1b711000125a8000104d99628,0x19c13000125a8000104d996ba]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3121 : verify sample3121 cert3121 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3122 : List Batch := [
(b09,(0x1020400000000810000000000008100000000000000020008000000800204000000408000000000204080,[(56,[q0S,q0c,q6T,q03,q1U,q7U,q3Y,q1Y,q0n,q2g,q5F]),(32,[q23,qEy,qBQ,q3G,qBf,q5t,q6O,q02,q71,q62,q0J,q0T]),(24,[q4y,q43,q5a,q9O,qL5,qFb,qIc,qMh,q7b,q5v,q5f,q7H,q25,q17]),(16,[q6f,q4F,q2c,qId,q4j,qPq,q47,q1T,qBv,qBT,qAx,q4p,q3H]),(48,[q73,q6g,q76,qFa,qAT,qIQ,qIP,qLT,qPr,q1k,q4f,q2H,q7F,q5X,q09]),(40,[q6s,q5I,q6L,qLU,q0i,qPs,q7q,q0P,qDC,q6d,q6m,qEf,q5m])])),
(b08,(0x1020000000000810200000000400100000000000000020008000000000204000000408000000000200080,[(24,[qPt,qIX,q5L,q4J,q0p,q7J,q16]),(40,[qPu,qLM,q5q,q6E,q1m,q4g,q4X,qF4,qDD,qEg]),(32,[qHF,qMi,q23,q2T,qBd,q5s,q6P,q5G,q3e]),(16,[qMj,qIW,q2J,q1T,q1j,q2v,q8O,qI0,q81,q4k]),(56,[q6U,q4m,q1d,q7V,q2y,q0s,q1P,q3D,q5E]),(48,[qPv,qLL,q6Z,q9U,q0y,q1R,q2H,q09])])),
(b09,(0x1020400000000810000000000008100000000000000020008000000000204000000408000000000200080,[(24,[qIZ,qPw,q5a,q4i,q0r,q7H,q17]),(40,[qLQ,qPx,q6L,q6d,q4h,q1u,q4X,qF4,qDD,qEg]),(32,[qMk,qHG,q23,q2T,qBf,q5t,q6P,q4A,q5H]),(16,[qIY,qMl,q2c,q1T,q2m,q1r,qI1,q8Q,q8K,q4k]),(56,[q6T,q4c,q1d,q7V,q0y,q2z,q1P,q3C,q5F]),(48,[qLP,qPy,q76,q8G,q0s,q1R,q2H,q09])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdefd3f7efff7df5e5fbf7ff7e79f0fdfbff9efc3f,(m2u,[(32,[qDj,q9g,q24,q8q,qA1,qAw]),(24,[qD4,qBd,q23,q9a,qC8,qEL]),(48,[q1k,qIN,qPz,qJW,q4s,q7F,q3X,q3p]),(16,[q1D,qGs,q5Q,q1B,qIo,q10,qTL,qIa,qIb,q1v,q2l,q0x,q0Y,qO5]),(40,[q1n,qBb,qQ0,qQ1,q4w,q7q,q3P,q3n]),(56,[q03,qDR,qAE,qLX,q2e,qQ2,q2D,q7R,q1i])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdefd3f7efff7df5e5fbf7ff7e79f0fdfbff9efc3f,(m2v,[(32,[qDi,q9f,q24,q8R,qA1,qAx]),(24,[qD3,qBf,q23,q9b,qC8,qEM]),(48,[q1k,qIQ,qPz,qOn,q4t,q7F,q3Q,q3q]),(16,[q1K,qGs,q4I,q1I,qIo,q15,qTM,qIc,qId,q26,q2k,q0w,q0d,qO7]),(40,[q1n,qC3,qQ0,qQ3,q5B,q7q,q3B,q3o]),(56,[q03,qDS,qAD,qLX,q2g,qQ4,q2C,q7R,q1b])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7b7efdfbff5e7c3f,(m2w,[(56,[q3Z,q6U,q08,q0u]),(48,[q4B,q6T,q09,q14]),(24,[qDW,qL2,q7a,q7J,q16]),(16,[qBX,qIe,qL7,qHH,q99,q7C,q29]),(32,[q4P,q6r,q0n,q7q,q0P,qDC,qEf]),(40,[q6Q,q6Y,q0I,q1m,q4g,q4X,qF4,q02,qEg])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7b7efdfbff5e7c3f,(m2w,[(56,[q3Y,q6T,q08,q0u]),(48,[q40,q6U,q09,q14]),(24,[qDZ,qL5,q7b,q7H,q17]),(16,[qBv,qLA,qHI,qIf,q9B,q7D,q2B]),(32,[q6s,q5I,q0i,q7q,q0P,qDC,qEf]),(40,[q71,q62,q0J,q4h,q1u,q4X,qF4,q02,qEg])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3122 : List Nat := [0x1964f000120f841cf,0x19637000104f04697,0x1964f000120f841cf,0x1bbb7000125a804df,0x1bbb7000125a804df,0x1bbb7000125a804df,0x1b7060001211662b1,0x1964f000120f8629f,0x1d7d60001469625c1,0x1d7d7000125a804df,0x1d7d7000125a804df,0x1d7d7000125a804df]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3122 : verify sample3122 cert3122 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3123 : List Batch := [
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf3dbf7efff7cf5e5fbf7ff5ff9f0fdfbff9ebc3f,(m2x,[(32,[q3v,q8o,q24,q16]),(48,[qTN,qTO,qGQ,q2H,qBT,qAk,qQ5,qQ6,qTP,qMg,qTQ,qH2,q1q,qDd]),(40,[q0P,qLY,qII,q8Z,q7O,q8C,q9r,qLZ]),(56,[q45,q7k,q90,q9q,q2E]),(24,[q6B,q23,q5s,q85,q0a,qA4,q1E]),(16,[qTR,q9i,qCE,q4o,q3s,q2l,q7N,q0M])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf3dbf7efff7cf5e5fbf7ff5ff9f0fdfbff9ebc3f,(m2y,[(32,[q43,q9H,q24,q17]),(48,[qTS,qTT,qGR,q2H,qBT,qAj,qQ5,qQ7,qTU,qMh,qTV,qH3,q25,qDe]),(40,[q0P,qLY,qIH,q8Z,q7O,q8D,q9q,qLZ]),(56,[q44,q7e,q91,q9r,q2N]),(24,[q6A,q23,q5t,q7l,q0W,qA3,q1M]),(16,[qTW,q9i,qCE,q4p,q3r,q2k,q7g,q0N])])),
(b08,(m2z,[(16,[q7Y,q81]),(40,[q1u,q0I,q9U,q0y,q02,q1R]),(24,[qIg,qHJ,qB3,qLE,qIV,q7J,q16,q2C]),(56,[q3D,q6U,q0v]),(48,[q4B,q6T,q14]),(32,[qHF,qMi,q5p,q72,qPN,qLH,q5G,q3e,qIL,qL1,qIN,qIM,q2T,q1k,q6P,q4f])])),
(b09,(m2z,[(16,[q7Z,q8K]),(40,[q1m,q0J,q8G,q0s,q02,q1R]),(24,[qHK,qIh,qB4,qGc,qLF,q7H,q17,q2D]),(56,[q3C,q6T,q0v]),(48,[q40,q6U,q14]),(32,[qMk,qHG,q73,q6g,qLJ,qPR,q4A,q5H,qIO,qL4,qIQ,qIP,q2T,q1k,q6P,q4f])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7e3f7efdffbf5e5fbf7ff7d3ff0fdfbff9e7c3f,(m30,[(56,[q2e,q45,q0A,q00]),(48,[q4M,q44,q0D,q01]),(16,[qFR,qKt,q4o,q8O,q1E]),(24,[qDb,qIB,qGL,qH2,qA4,q7Q,q1a]),(40,[q5p,q6Z,q0y,q0O,qET,q7F,qHE]),(32,[q32,q3e,q0I,q2O,q4n,qHC,q02,q2H,qHD])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7e3f7efdffbf5e5fbf7ff7d3ff0fdfbff9e7c3f,(m30,[(56,[q2g,q44,q0A,q00]),(48,[q4C,q45,q0D,q01]),(16,[qE1,qKu,q4p,q8Q,q1M]),(24,[qDa,qGM,qH3,qIC,qA3,q7P,q1h]),(40,[q76,q6g,q0s,q0O,qET,q7F,qHE]),(32,[q4A,q31,q0J,q5X,q2j,qHC,q02,q2H,qHD])])),
(0x7efbedfbf7effefcf2fdfbf7febc3f7efdfbf7efdfbffdf3dbf7efff7df7e5fbf7ff7e7af0fdfbff9efc3f,v00),
(0x7efbe9fbf7effefcf0fdfbf7fefcbf7efdfbf7efdfbffdf3dbf7efff7df7e5fbf7ff7e7af0fdfbff9efc3f,v00),
(0x3ffdf1fbf7effefaf2fdfbf7fefcf87efdfbf7efdfbffdf7dbf7efff7cf7e9fbf7fefd79f0fdfbff5e7c3f,v00),
(0x3ffbedfbf7efff7af2fdfbf7ff3cf87efdfbf7efdfbffdf7dbf7efff7cf7e9fbf7fefd79f0fdfbff5e7c3f,v00),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7e3f7efff7df9e9fbf7ff3d79f0fdfbff5e7c3f,v00),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7e3f7efff7df9e9fbf7ff3d79f0fdfbff5e7c3f,v00),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7e3f7efff7c7fe9fbf7ff3d79f0fdfbff7e7c3f,(m2s,[(56,[q45,q86,q8z,q9n,q2A]),(32,[q8D,q1j,q7l,q24,q18]),(48,[q0O,qLV,qIK,q8Z,q7O,q9C,q9o,qLW]),(40,[qTX,qQ8,qQ6,qTY,qIt,q2F,qBU,qCS,qTZ,qMj,qTa,qH4,q2J,qDW]),(24,[qA0,q5t,q23,q6A,qA6,q9H,q0b,q1F]),(16,[qTb,q9h,qCD,q4q,q6G,q2Q,q7M,q0R])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7e3f7efff7c7fe9fbf7ff3d79f0fdfbff7e7c3f,(m2t,[(56,[q44,q7m,q8y,q9o,q2M]),(32,[q8C,q1r,q85,q24,q19]),(48,[q0O,qLV,qIJ,q8Z,q7O,q9E,q9n,qLW]),(40,[qTc,qQ8,qQ7,qTd,qIv,q2F,qBU,qCT,qTe,qMl,qTf,qH5,q2c,qDZ]),(24,[q9Z,q5s,q23,q6B,qA5,q8o,q0X,q1N]),(16,[qTg,q9h,qCD,q4r,q6F,q2P,q7f,q0Q])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7e3f7efff7df9edfbf7fefd79f0fdfbff5e7c3f,(m2u,[(32,[q9c,qDl,q24,q8s,qA1,qD1]),(24,[qBh,qD9,q23,q9e,qC8,qDt]),(48,[q1f,qCZ,qQ9,qQA,q4v,q8j,q3X,q3p]),(16,[q61,q1L,qGo,q1C,qIp,q0j,qTh,qIX,qIW,q1o,q2Q,q0e,q0l,qO9]),(40,[q1l,qIR,qQB,qJU,q5O,q7E,q3P,q3n]),(56,[q02,qDT,qAC,qLX,q3D,qQ2,q1h,q7R,q2B])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7e3f7efff7df9edfbf7fefd79f0fdfbff5e7c3f,(m2v,[(32,[q9Y,qDk,q24,q8S,qA1,qD2]),(24,[qBj,qD7,q23,q9d,qC8,qDu]),(48,[q1f,qCa,qQ9,qQC,q5A,q8j,q3Q,q3q]),(16,[q60,q1O,qGo,q1J,qIp,q0q,qTi,qIZ,qIY,q1x,q2P,q0h,q0k,qOA]),(40,[q1l,qIT,qQB,qOr,q5P,q7E,q3B,q3o]),(56,[q02,qDU,qAB,qLX,q3C,qQ4,q1a,q7R,q29])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7e3f7efff7bf4fdfbf7ff7d3ff0fdfbff9e7c3f,(0x1020000000000000200000000408000000000000000000408000000810200000000400002000000204080,[(56,[q45,q1d,q1E,q2n]),(16,[q2Q,q7W,q1F,q0G]),(48,[qFe,q9o,q5i,q8j,q00]),(40,[qAc,qID,qGN,qH4,qA6,q9L,q1b]),(24,[q1j,q2p,q4K,q49,qDA,q7c,qDt]),(32,[q6M,q03,q38,q3w,q2J,qAp,qMY,q0Z,q9D])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7e3f7efff7bf4fdfbf7ff7d3ff0fdfbff9e7c3f,(0x1000400000000800200000000008000000000000000000408000000810200000000400002000000204080,[(56,[q44,q1d,q1M,q2R]),(16,[q2P,q7W,q1N,q0C]),(48,[qFe,q9n,q5i,q8j,q00]),(40,[qAc,qGO,qH5,qIE,qA5,q9K,q1i]),(24,[q3H,q1r,q4j,q47,qDA,qDu,q7d]),(32,[q6M,q03,q38,q2c,q4F,qMZ,qAo,q0c,q9D])])),
(b06,(m1g,[(40,[qFS,qBn]),(32,[q2s,q03,q4J,q0Z,q0b]),(48,[qIB,qH2,q7Q,q1k,q5i,q00,q1a]),(56,[q45,q1U,q1p]),(16,[q2Q,q7W,q0G]),(24,[q6N,q2Y,qFx,qIH,q1s,q1q,qBR,qBJ,q4m,q3l,q5J,q5K])])),
(b07,(m1e,[(40,[qFT,qBn]),(32,[q2s,q03,q4i,q0c,q0X]),(48,[qH3,qIC,q7P,q1k,q5i,q00,q1h]),(56,[q44,q1U,q1g]),(16,[q2P,q7W,q0C]),(24,[q6N,q2Y,qFw,qII,q25,q1y,qBR,qBJ,q63,q5v,q4c,q3i])])),
(b06,(0x1020000000000010200000000408100000000000000000408000000800200000000408002000000204080,[(56,[q0T,q0I,q45,q02,q7U,q1P,q2y,q1d,q3D,q0i,q3K]),(32,[qHF,q24,qMb,q6M,q03,q38,q6d,qDl,q4z,q8G,q0Z,q0S]),(24,[q1s,q1q,q5j,qBR,qKr,qMa,qBJ,qIX,q4q,q3l,q5K,q4N,q4x,q1F]),(16,[q1j,q2p,q2v,q4K,qPY,qIW,q49,q0t,qIF,qDA,q7c,qDt,q6q]),(48,[q2O,q4n,q5W,qFe,qA7,qCZ,qPZ,q9j,qLL,q4f,q1f,q5i,q8j,q72,q00]),(40,[q1m,q50,q4g,q0n,qPa,qLM,q0P,qCR,q7E,qAc,qH6,q5t,q6r])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3123 : List Nat := [0x1b6f80001d7c90001467825a9,0x19b6a0001a01b0001467825a9,0x16298000120f9000104d84679,0x16298000120f9000104d84679,0x19b6a000196bb0001056a0ecb,0x1b6f8000196290001056a0ecb]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3123 : verify sample3123 cert3123 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3124 : List Batch := [
(b07,(0x1000400000000810200000000008100000000000000000408000000800200000000408002000000204080,[(56,[q0T,q0J,q44,q02,q7U,q1P,q2z,q1d,q0n,q3C,q3J]),(32,[q24,qMd,qHG,q6M,q03,q38,q6E,qDk,q9U,q4u,q0c,q0S]),(24,[q25,q1y,q5U,qBR,qKs,qBJ,qIZ,qMc,q4r,q5v,q3i,q4O,q4y,q1N]),(16,[q3H,q1r,q2m,qIY,q4j,qPb,q47,q0t,qIG,qDA,qDu,q7d,q6f]),(48,[q5X,q2j,q5C,qFe,qA7,qCa,qA8,qLP,qPc,q4f,q1f,q5i,q8j,q73,q00]),(40,[q5m,q1u,q4h,qLQ,q0i,qPd,q0P,qCR,q7E,qAc,qH6,q5s,q6s])])),
(b06,(0x1020000000000010200000000408100000000000000000408000000800200000000008002000000204000,[(24,[qPf,qIa,q5j,q4J,q0b,q4N,q1F]),(40,[qPg,qLS,q4g,q5t,q4P,q5q,qFW,q2F,qBn,qH7]),(32,[qBP,qGG,q24,q6N,q2Y,q6d,qDl,q4m,q5J]),(16,[qMe,qIb,q2v,q0t,q3w,q2J,qAp,qMY,qCB,q9D]),(56,[q45,q5G,q7V,q1Y,q3Z,q0s,q1U,q2e,q3K]),(48,[qPe,qLR,q5W,q71,q0y,q1H,q5i,q00])])),
(b07,(0x1000400000000810200000000008100000000000000000408000000800200000000008002000000204000,[(24,[qIc,qPi,q5U,q4i,q0X,q4O,q1N]),(40,[qLU,qPj,q4h,q5s,q6L,q5I,qFW,q2F,qBn,qH7]),(32,[qGH,qBQ,q24,q6N,q2Y,q6E,qDk,q63,q4c]),(16,[qId,qMf,q2m,q0t,q2c,q4F,qMZ,qAo,qCC,q9D]),(56,[q44,q5H,q7V,q1Y,q0y,q3Y,q1U,q2g,q3J]),(48,[qLT,qPh,q5C,q6Y,q0s,q1H,q5i,q00])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbf7ff7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f,(m31,[(56,[q2y,q45,q0B,q01]),(48,[q41,q44,q00,q0E]),(24,[qFS,qKr,q4q,q4N,q1F]),(16,[qIF,qID,qGN,qH4,qA6,q9L,q1b]),(32,[q1m,q50,q0n,q0P,qCR,q7E,qH6]),(40,[q4z,q8G,q0Z,q4P,q5q,qFW,q03,q2F,qH7])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbf7ff7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f,(m31,[(56,[q2z,q44,q0B,q01]),(48,[q3u,q45,q00,q0E]),(24,[qFT,qKs,q4r,q4O,q1N]),(16,[qIG,qGO,qH5,qIE,qA5,q9K,q1i]),(32,[q5m,q1u,q0i,q0P,qCR,q7E,qH6]),(40,[q9U,q4u,q0c,q6L,q5I,qFW,q03,q2F,qH7])])),
(b08,(0x20000000000800200000000400100000000000000020008000000800200000000000102000000204000,[(48,[qDd,qDF]),(24,[q2t,q03,q4K,q0Z,q0m]),(40,[qIe,qHH,q7C,q2F,q08,q29]),(56,[q6U,q1Y,q2Z]),(16,[q1o,q7X,q0R]),(32,[q2S,qL8,qIS,q6M,q1j,q2v,qFY,q7u,q5S,q8H,q74,q8G])])),
(b09,(0x20400000000800000000000008100000000000000020008000000800200000000000102000000204000,[(48,[qDe,qDF]),(24,[q2t,q03,q4j,q0c,q0o]),(40,[qHI,qIf,q7D,q2F,q08,q2B]),(56,[q6T,q1Y,q2a]),(16,[q1x,q7X,q0Q]),(32,[q2S,qLB,qIU,q6M,q2m,q1r,qFY,q7u,q9V,q5l,q9U,q75])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7effe7bf0fdfbff5e7c3f,(0x20000000000800200000000400100000000000000020408000000800004000000008102000000204000,[(16,[q1o,q7X,q0R,q18]),(56,[q6U,q1P,q7J,q16,q2K]),(40,[qFZ,q6x,q7E,q2F,q08]),(48,[q7n,qIg,qL3,qHJ,qAu,qB3,q2C]),(32,[q1s,q5j,q4J,q48,q4q,qD1,qBU]),(24,[q2w,q6N,q03,q3v,q4x,q4N,qAN,q0Z,q4l])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7effe7bf0fdfbff5e7c3f,(0x20400000000800000000000008100000000000000020408000000800004000000008102000000204000,[(16,[q1x,q7X,q0Q,q19]),(56,[q6T,q1P,q7H,q17,q2L]),(40,[qFZ,q6y,q7E,q2F,q08]),(48,[q7n,qL6,qHK,qIh,qAv,qB4,q2D]),(32,[q5U,q1y,q4i,q46,qD2,q4r,qBU]),(24,[q2w,q6N,q03,q4y,q43,qAO,q0c,q4O,q4l])])),
(b08,(0x1020000000000810200000000400100000000000000000408000000800200000000008002000000204000,[(16,[qPn,qIb,q2p,q4K,qAp,q0m,q18]),(48,[qPo,qLR,q4n,q6C,q5p,q72,q5i,qH9,qDF,qHA]),(40,[qPp,qLS,q50,q4A,q0n,q1Q,q2F,q08]),(24,[qMg,qIa,q1q,q1S,q3v,q4x,q82,q4N,qAN,q4l]),(32,[qBP,qEw,qFX,qFc,q23,q2S,qBh,q6A,q6M,q74,q8G]),(56,[q6U,q5G,q3e,q1U,q7U,q3Z,q1Y,q2e,q0i,q5E])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3124 : List Nat := [0x19ae70001467804df,0x19ae70001467804df,0x19ae70001467804df,0x123480001469f99dc,0x123480001469f99dc,0x123480001469f99dc,0x1b7070001467804df,0x1b7070001467804df,0x1b7070001467804df,0x169090001b56d469e,0x169090001b56d469e,0x169090001b56d469e,0x1bbb7000125a8674f,0x1bbb7000125a8674f,0x1bbb7000125a8674f,0x1d7d7000125c004f7,0x1c036000141ce20f9,0x1c036000141ce20f9]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3124 : verify sample3124 cert3124 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3125 : List Batch := [
(b09,(0x1020400000000810000000000008100000000000000000408000000800200000000008002000000204000,[(16,[qId,qPq,q3H,q4j,qAo,q0o,q19]),(48,[qLT,qPr,q5X,q6c,q73,q6g,q5i,qH9,qDF,qHA]),(40,[qLU,qPs,q5m,q3e,q0i,q1Q,q2F,q08]),(24,[qIc,qMh,q25,q1S,q4y,q43,q8L,qAO,q4O,q4l]),(32,[qEy,qBQ,qFX,qFc,q23,q2S,qBj,q6B,q6M,q9U,q75]),(56,[q6T,q4A,q5H,q1U,q7U,q3Y,q1Y,q0n,q2g,q5F])])),
(b08,(0x1020000000000810200000000400100000000000000020408000000800204000000008002000000204000,[(48,[q2O,q5W,q4n,q0y,qPv,qLL,q8j,q0O,qDE,q6C,qHB,q7n,q6Z]),(24,[q1s,q5j,q1q,q4J,qPt,qIX,q48,q1S,q4q,qD1,qBU,qDx,q5L]),(16,[q1j,q2v,q2p,qFY,qL9,qMj,q7u,qIW,q5S,q8H,qAp,q7c,q2J,q18]),(40,[q1m,q4g,q50,qFZ,qBI,qIR,qPu,qE8,qLM,q1l,q2r,q7E,q2F,q5q,q08]),(32,[qFX,qFc,qHF,q23,qMi,q2w,qBh,q6A,q6N,q03,q4D,q5J,q0Z,q0S]),(56,[q1A,q0T,q1u,q0I,q6U,q02,q32,q1d,q7V,q2y,q0s,q1P,q3D,q5E])])),
(b09,(0x1020400000000810000000000008100000000000000020408000000800204000000008002000000204000,[(48,[q5C,q2j,q5X,qLP,q0s,qPy,q8j,q0O,qDE,q6c,qHB,q7n,q76]),(24,[q5U,q1y,q25,qIZ,q4i,qPw,q46,q1S,qD2,q4r,qBU,qEd,q5a]),(16,[q2m,q1r,q3H,qFY,qLC,q7u,qIY,qMl,q9V,q5l,qAo,q7d,q2c,q19]),(40,[q4h,q1u,q5m,qFZ,qBI,qIT,qE9,qLQ,qPx,q1l,q2r,q7E,q2F,q6L,q08]),(32,[qFX,qFc,q23,qMk,qHG,q2w,qBj,q6B,q6N,q03,q63,q0c,q3z,q0S]),(56,[q1A,q0T,q1m,q0J,q6T,q02,q31,q1d,q7V,q0y,q2z,q1P,q3C,q5F])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3125 : List Nat := [0x1d7d7000125a8674f,0x1d7d7000125a8674f,0x1d7d7000125a8674f,0x1bbb7000125c04697,0x1de380001211f091c,0x1bbb7000125c04697]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3125 : verify sample3125 cert3125 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3126 : List Batch := [
(b08,(m32,[(24,[q6x,q82]),(32,[q6g,q0Z,q4A,q0n,q03,q1Q]),(16,[qPG,qPH,qAp,qIe,qHH,q7C,q18,q29]),(56,[q3Z,q6U,q0u]),(48,[q3t,q6T,q13]),(40,[qPK,qKw,q74,q8G,qBP,qEw,q1m,q4g,qIS,qL8,qIR,qE8,q1l,q2S,q2r,q6M])])),
(b09,(m32,[(24,[q6y,q8L]),(32,[q5p,q0c,q3e,q0i,q03,q1Q]),(16,[qPI,qPJ,qAo,qHI,qIf,q7D,q19,q2B]),(56,[q3Y,q6T,q0u]),(48,[q3j,q6U,q13]),(40,[qKz,qPL,q9U,q75,qEy,qBQ,q4h,q1u,qIU,qLB,qIT,qE9,q1l,q2S,q2r,q6M])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7dbf7efff7df9e9fbf7ff1ffaf0fdfbff5e7c3f,(m2x,[(24,[q1s,q7x,q23,q1F]),(48,[qTj,qTk,qKe,q5i,qDA,qGb,qQD,qAz,qTl,qMa,qTm,qHJ,q4x,qFR]),(40,[q0P,qLY,q8Z,qIO,q7O,q9l,q6x,qLZ]),(56,[q6U,q7k,q90,q6y,q3O]),(32,[q6C,q24,q6d,q78,q0m,qAu,q18]),(16,[qTn,q9i,qCE,q7c,q3s,q1o,q6W,q0G])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7dbf7efff7df9e9fbf7ff1ffaf0fdfbff5e7c3f,(m2y,[(24,[q1y,q7y,q23,q1N]),(48,[qTo,qTp,qKd,q5i,qDA,qI3,qQD,qB0,qTq,qMc,qTr,qHK,q4y,qE1]),(40,[q0P,qLY,q8Z,qIL,q7O,q9k,q6y,qLZ]),(56,[q6T,q7e,q91,q6x,q3M]),(32,[q6c,q24,q6E,q77,q0o,qAv,q19]),(16,[qTs,q9i,qCE,q7d,q3r,q1x,q6k,q0C])])),
(0x7efbedfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e5fbf,(m33,[(56,[q3D,q6U,q09,q0v]),(48,[q3t,q6T,q13,q08]),(16,[qDd,qL9,q7c,qAp,q18]),(24,[qDx,qIg,qL3,qHJ,qAu,qB3,q2C]),(40,[q2O,q5W,q0y,q8j,q0O,qDE,qHB]),(32,[q4D,q5J,q0Z,q5p,q72,q5i,qH9,q03,qHA])])),
(0x7ef9edfbf7effefbf4fdfbf7fefcf87efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e5fbf,(m33,[(56,[q3C,q6T,q09,q0v]),(48,[q3j,q6U,q13,q08]),(16,[qDe,qLC,q7d,qAo,q19]),(24,[qEd,qL6,qHK,qIh,qAv,qB4,q2D]),(40,[q5C,q2j,q0s,q8j,q0O,qDE,qHB]),(32,[q63,q3z,q0c,q73,q6g,q5i,qH9,q03,qHA])])),
(b06,(m34,[(16,[q9o,qCB]),(40,[q5I,q0Z,q71,q0y,q03,q1H]),(24,[qIB,qH2,q7Q,qHy,qPU,q4N,q1F,q1a]),(56,[q2e,q45,q0A]),(48,[q41,q44,q0E]),(32,[qBP,qGG,q2O,q4n,qPW,qLH,q4m,q5J,qIH,qFx,qCZ,q9j,q6N,q4f,q2Y,q1f])])),
(b07,(m34,[(16,[q9n,qCC]),(40,[q4P,q0c,q6Y,q0s,q03,q1H]),(24,[qH3,qIC,q7P,qPV,qHz,q4O,q1N,q1h]),(56,[q2g,q44,q0A]),(48,[q3u,q45,q0E]),(32,[qGH,qBQ,q5X,q2j,qLJ,qPX,q63,q4c,qII,qFw,qCa,qA8,q6N,q4f,q2Y,q1f])])),
(0x7efbedfbf7effefcf2fdfbf7febc3f7efdfbf7efdfbffdf7e3f7efff7df9edfbf7ff3dfaf0fdfbff7e7c3f,v00),
(0x7efbe9fbf7effefcf0fdfbf7fefcbf7efdfbf7efdfbffdf7e3f7efff7df9edfbf7ff3dfaf0fdfbff7e7c3f,v00),
(0x3ffdf5fbf7effe3ff2fdfbf7fefcf87efdfbf7efdffefbf3dbf7effebff7e9fbf7ff3df9f0fdfbff7ebc3f,v1I),
(0x7e7ff1fbf7effefcf6fdfbf7effcf87efdfbf7efdffefbf3dbf7effebff7e9fbf7ff3df9f0fdfbff7ebc3f,v0a),
(0x7efafdfbf7efdffcf2fdfbf7ff3df87efdfbf7efdffefbf3dbf7effebff7e9fbf7ff3df9f0fdfbff7ebc3f,v0b),
(0x3ff9edfbf7efff3ff2fdfbf7ff7cf87efdfbf7efdffefbf3dbf7effebff7e9fbf7ff3df9f0fdfbff7ebc3f,v1J),
(0x3ffdf1fbf7efff7df6fdfbf7fe7c3f7efdfbf7efdffefbf3dbf7effebff7e9fbf7ff3df9f0fdfbff7ebc3f,v0c),
(0x3ffde5fbf7efff7df0fdfbf7ff3dbf7efdfbf7efdffefbf3dbf7effebff7e9fbf7ff3df9f0fdfbff7ebc3f,v0d),
(0x7e7ff5fbf7effe7bf4fdfbf7effcf87efdfbf7efdffefaffe3f7effebff7e9fbf7effdf9f0fdfbff9ebc3f,v1M),
(0x7e7ff1fbf7effefbf4fdfbf7effcf87efdfbf7efdffefaffe3f7effebff7e9fbf7effdf9f0fdfbff9ebc3f,v08),
(0x7efafdfbf7efdffbf2fdfbf7ff3d787efdfbf7efdffefaffe3f7effebff7e9fbf7effdf9f0fdfbff9ebc3f,v09),
(0x7ef8fdfbf7efdffbf2fdfbf7ff7d787efdfbf7efdffefaffe3f7effebff7e9fbf7effdf9f0fdfbff9ebc3f,v1N),
(0x3ffdf1fbf7effebff2fdfbf7febcf87efdfbf7efdfbffdf3dbf7efff7df5e5fbf7ff3d3ff0fdfbff7e7c3f,v0H),
(0x3ffbe9fbf7efff3ff2fdfbf7ff3cf87efdfbf7efdfbffdf3dbf7efff7df5e5fbf7ff3d3ff0fdfbff7e7c3f,v0I),
(0x3ffdf5fbf7effefcf4fdfbf7fe5ff87efdfbf7efdfbffdf3dbf7efff7df5e5fbf7ff3d3ff0fdfbff7e7c3f,v1g),
(0x3ffdf5fbf7efff7cf4fdfbf7fe7c3f7efdfbf7efdfbffdf3dbf7efff7df5e5fbf7ff3d3ff0fdfbff7e7c3f,v0J),
(0x3ffbe5fbf7efff7c7efdfbf7ff7d787efdfbf7efdfbffdf3dbf7efff7df5e5fbf7ff3d3ff0fdfbff7e7c3f,v1h),
(0x3ffde5fbf7efff7cf0fdfbf7ff7d3f7efdfbf7efdfbffdf3dbf7efff7df5e5fbf7ff3d3ff0fdfbff7e7c3f,v0K),
(0x3ffdf5fbf7effe3ff2fdfbf7febcf87efdfbf7efdfbffdf7dbf7efff7cf5e5fbf7ff7d3ff0fdfbff7e7c3f,v0H),
(0x7e7ff1fbf7effefcf4fdfbf7effcf87efdfbf7efdfbffdf7dbf7efff7cf5e5fbf7ff7d3ff0fdfbff7e7c3f,v0p),
(0x7efafdfbf7efdffcf2fdfbf7ff3d787efdfbf7efdfbffdf7dbf7efff7cf5e5fbf7ff7d3ff0fdfbff7e7c3f,v0q),
(0x3ff9e9fbf7efff3ff2fdfbf7ff7cf87efdfbf7efdfbffdf7dbf7efff7cf5e5fbf7ff7d3ff0fdfbff7e7c3f,v0I),
(0x3ffdf1fbf7efff7df4fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff7cf5e5fbf7ff7d3ff0fdfbff7e7c3f,v0J),
(0x3ffde5fbf7efff7df0fdfbf7ff3d3f7efdfbf7efdfbffdf7dbf7efff7cf5e5fbf7ff7d3ff0fdfbff7e7c3f,v0K),
(0x3ffdf1fbf7effebff2fdfbf7fefcf87efdfbf7efdfbffdf3d3f7efff7df7e5fbf7ff3dbff0fdfbff5e7c3f,v0H),
(0x3ffbedfbf7efff3ff2fdfbf7ff3cf87efdfbf7efdfbffdf3d3f7efff7df7e5fbf7ff3dbff0fdfbff5e7c3f,v0I),
(0x3ffdf5fbf7effefcf6fdfbf7fe5ff87efdfbf7efdfbffdf3d3f7efff7df7e5fbf7ff3dbff0fdfbff5e7c3f,v1g),
(0x3ffdf5fbf7efff7cf6fdfbf7fe7c3f7efdfbf7efdfbffdf3d3f7efff7df7e5fbf7ff3dbff0fdfbff5e7c3f,v0J),
(0x3ffbe5fbf7efff7c7efdfbf7ff7df87efdfbf7efdfbffdf3d3f7efff7df7e5fbf7ff3dbff0fdfbff5e7c3f,v1h),
(0x3ffde5fbf7efff7cf0fdfbf7ff7dbf7efdfbf7efdfbffdf3d3f7efff7df7e5fbf7ff3dbff0fdfbff5e7c3f,v0K),
(0x3ffdf5fbf7effe3ff2fdfbf7fefcf87efdfbf7efdfbffdf7d3f7efff7cf7e5fbf7ff7dbff0fdfbff5e7c3f,v0H),
(0x7e7ff1fbf7effefcf6fdfbf7effcf87efdfbf7efdfbffdf7d3f7efff7cf7e5fbf7ff7dbff0fdfbff5e7c3f,v0p),
(0x7efafdfbf7efdffcf2fdfbf7ff3df87efdfbf7efdfbffdf7d3f7efff7cf7e5fbf7ff7dbff0fdfbff5e7c3f,v0q),
(0x3ff9edfbf7efff3ff2fdfbf7ff7cf87efdfbf7efdfbffdf7d3f7efff7cf7e5fbf7ff7dbff0fdfbff5e7c3f,v0I),
(0x3ffdf1fbf7efff7df6fdfbf7fe7c3f7efdfbf7efdfbffdf7d3f7efff7cf7e5fbf7ff7dbff0fdfbff5e7c3f,v0J),
(0x3ffde5fbf7efff7df0fdfbf7ff3dbf7efdfbf7efdfbffdf7d3f7efff7cf7e5fbf7ff7dbff0fdfbff5e7c3f,v0K),
(b0P,(m37,[(56,[q7f,q6k,q7K]),(48,[qCv,q8l,qAT,q3M]),(40,[q1I,qBI,q7i,qB1,q7H,qLa]),(24,[qCr,qCb,qB5,q2M]),(32,[qA7,q1K,q8Q,qLb,q84,qLc]),(16,[qBq,qHL,qAy,qQE,q8g,qHM,qQF,q8h,qLd,qAV,qH1,qAU,qGp,qLe,qCG,q4Q,qBr,qCH,q4S,qLf])])),
(b0Q,(m37,[(56,[q7M,q6W,q7K]),(48,[qCw,q8F,qAT,q3O]),(40,[q1B,qBI,q7j,qB1,q7J,qLa]),(24,[qCp,qCc,qB5,q2A]),(32,[qA7,q1D,q8O,qLb,q83,qLc]),(16,[qBs,qHN,qEX,qQG,q8h,qHO,qQH,q8g,qLd,qAU,qH0,qAV,qGl,qLe,qCH,q4S,qBt,qCG,q4Q,qLf])])),
(b0P,(m38,[(56,[q7g,q6j,q7K]),(40,[qCx,q8k,qBI,q3L]),(48,[qAT,q1J,qAo,qLg,qCL,qD6]),(32,[qCs,qCY,qA7,q2N]),(24,[q1O,qB5,q68,qLh,q4O,qLi]),(16,[qBq,qHL,qAy,qQE,q8g,qHM,qQF,q8h,qLd,qAV,qH1,qAU,qGp,qLe,qCG,q4Q,qBr,qCH,q4S,qLf])])),
(b0Q,(m38,[(56,[q7N,q66,q7K]),(40,[qCy,q8B,qBI,q3N]),(48,[qAT,q1C,qAp,qLg,qCM,qD6]),(32,[qCq,qCX,qA7,q2E]),(24,[q1L,qB5,q6b,qLh,q4N,qLi]),(16,[qBs,qHN,qEX,qQG,q8h,qHO,qQH,q8g,qLd,qAU,qH0,qAV,qGl,qLe,qCH,q4S,qBt,qCG,q4Q,qLf])])),
(b0P,(0x1000000000000810200000000008100000000000001020400000000800004000000408000000000000081,[(32,[q1K,qHP,qCF,qLj,q7L,qCI]),(56,[qGW,q0D,q0Y,q01,q0B]),(16,[qHQ,qCr,qCb,q2M,qHR]),(48,[q7G,qTt,q1J,q36,q2h,qAT]),(40,[q46,q3r,qBI,q1I,q2d,q2G]),(24,[qTu,qHS,qMU,qOa,qEB,q9N,qHT,q68,qLh,q4O,qLi])])),
(b0Q,(0x1020000000000010200000000008100000000000001020400000000800004000000408000000000000081,[(32,[q1D,qHP,qCF,qLj,q7L,qCI]),(56,[qES,q0D,q0d,q01,q0B]),(16,[qHU,qCp,qCc,q2A,qHV]),(48,[q8d,qTv,q1C,q3S,q2h,qAT]),(40,[q48,q3s,qBI,q1B,q2x,q2G]),(24,[qTw,qHW,qMV,qOc,qEA,q95,qHX,q6b,qLh,q4N,qLi])])),
(b0P,(0x1000000000000810200000000008100000000000001020400000000800200000000400002000000004001,[(32,[q1O,qHP,qCF,qLj,q7L,qCI]),(56,[qLG,qHx,q0e,q00,q0E,q0A]),(24,[qHT,qCs,qCY,qHS,q2N]),(40,[q4I,qTx,q1I,q2d,q2G,qBI]),(48,[q6F,q47,qAT,q1J,q36,q2h]),(16,[qMW,qOg,qED,q9M,qTy,qTz,qHR,qHQ,q8Q,qLb,q84,qLc])])),
(b0Q,(0x1020000000000010200000000008100000000000001020400000000800200000000400002000000004001,[(32,[q1L,qHP,qCF,qLj,q7L,qCI]),(56,[qLI,qG4,q0h,q00,q0E,q0A]),(24,[qHX,qCq,qCX,qHW,q2E]),(40,[q5Q,qU0,q1B,q2x,q2G,qBI]),(48,[q6G,q49,qAT,q1C,q3S,q2h]),(16,[qMX,qOi,qEC,q94,qU1,qU2,qHV,qHU,q8O,qLb,q83,qLc])])),
(b0P,(0x1020000000000810000000000008100000000000001000400000000800004000000008002000000004081,[(48,[q1J,q4R,qCJ,qBm,qCK,q5d]),(56,[qGW,q0l,q13,q08,q0u]),(24,[qHS,qCx,q8k,qHT,q3L]),(40,[q8a,qU3,q1K,q55,q6u,qA7]),(32,[q46,q3r,qB5,q1O,q4H,q6t]),(16,[qU4,qHQ,qJ1,qQI,qDK,qAd,qHR,q7i,qB1,q7H,qLa])])),
(b0Q,(0x1020000000000810200000000000100000000000001000400000000800004000000008002000000004081,[(48,[q1C,q4R,qCJ,qBm,qCK,q5d]),(56,[qES,q0k,q13,q08,q0u]),(24,[qHW,qCy,q8B,qHX,q3N]),(40,[q8b,qU5,q1D,q54,q6u,qA7]),(32,[q48,q3s,qB5,q1L,q4G,q6t]),(16,[qU6,qHU,qJ3,qQJ,qDL,qAe,qHV,q7j,qB1,q7J,qLa])])),
(b0P,(0x1020000000000810000000000008100000000000001020000000000000204000000400002000000004081,[(48,[q1I,q4R,qCJ,qBm,qCK,q5d]),(56,[qLG,qHx,q0x,q09,q0v,q14]),(16,[qHR,qCv,q8l,qHQ,q3M]),(32,[q60,qU7,q1O,q4H,q6t,qB5]),(40,[q6F,q47,qA7,q1K,q55,q6u]),(24,[qJ4,qQK,qDO,qAf,qU8,qU9,qHT,qHS,qAo,qLg,qCL,qD6])])),
(b0Q,(0x1020000000000810200000000000100000000000001020000000000000204000000400002000000004081,[(48,[q1B,q4R,qCJ,qBm,qCK,q5d]),(56,[qLI,qG4,q0w,q09,q0v,q14]),(16,[qHV,qCw,q8F,qHU,q3O]),(32,[q61,qUA,q1L,q4G,q6t,qB5]),(40,[q6G,q49,qA7,q1D,q54,q6u]),(24,[qJ5,qQL,qDP,qAg,qUB,qUC,qHX,qHW,qAp,qLg,qCM,qD6])])),
(0x7ef9edfbf7effefa7efdfbf7effcf87efdfbf7efdfbffdf3dbf7efff7df4fdfbf7ff3d3ff2fdfbff6ffcf8,v0L),
(0x7efafdfbf7effe7af2fdfbf7fedff87efdfbf7efdfbffdf3dbf7efff7df4fdfbf7ff3d3ff2fdfbff6ffcf8,v0M),
(0x7e7ff5fbf7effe7bf4fdfbf7fe7c3f7efdfbf7efdfbffdf3dbf7efff7df4fdfbf7ff3d3ff2fdfbff6ffcf8,v0r),
(0x7ef9e5fbf7efdffbf0fdfbf7ff7d3f7efdfbf7efdfbffdf3dbf7efff7df4fdfbf7ff3d3ff2fdfbff6ffcf8,v0s),
(0x7ef9edfbf7effefbf4fdfbf7effcf87efdfbf7efdfbffdf3dbf7efff7df7e9fbf7fefd3ff2fdfbff4ffcf8,v1i),
(0x7efafdfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf3dbf7efff7df7e9fbf7fefd3ff2fdfbff4ffcf8,v1j),
(0x7ef9edfbf7effefbf4fdfbf7effcf87efdfbf7efdfbffdefd3f7efff7df4fdfbf7ff3dbff2fdfbff7ebcf8,v1k),
(0x7efafdfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdefd3f7efff7df4fdfbf7ff3dbff2fdfbff7ebcf8,v1l),
(0x7e7fedfbf7effefcf4fdfbf7effcf87efdfbf7efdffefaffdbf7effebff9e9fbf7effe79f0fdfbff7ebc3f,v08),
(0x7efafdfbf7efdffcf2fdfbf7fefd787efdfbf7efdffefaffdbf7effebff9e9fbf7effe79f0fdfbff7ebc3f,v09),
(0x3ffdf5fbf7effe7bf4fdfbf7fe5ff87efdfbf7efdffefaffdbf7effebff9e9fbf7effe79f0fdfbff7ebc3f,v0g),
(0x3ff9e5fbf7efff7b7efdfbf7ff7d787efdfbf7efdffefaffdbf7effebff9e9fbf7effe79f0fdfbff7ebc3f,v0h),
(0x7ef9edfbf7effefbf4fdfbf7effcf87efdfbf7efdffefbf3dbf7effebff7e9fbf7effe79f0fdfbff9efc3f,v1O),
(0x7efafdfbf7effe7bf2fdfbf7fefd787efdfbf7efdffefbf3dbf7effebff7e9fbf7effe79f0fdfbff9efc3f,v1P),
(0x3ffdf5fbf7effdbff2fdfbf7febcf87efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f,v0H),
(0x7e7fedfbf7effefbf4fdfbf7effcf87efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f,v0p),
(0x7efafdfbf7efdffbf2fdfbf7fefd787efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f,v0q),
(0x3ff7e9fbf7efff3ff2fdfbf7ff7cf87efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f,v0I),
(0x3ffdedfbf7efff7df4fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f,v0J),
(0x3ffde5fbf7efff7df0fdfbf7fefd3f7efdfbf7efdfbffdf7e3f7efff7bf5e5fbf7ff7d3ff0fdfbff9e7c3f,v0K),
(0x7ef9edfbf7effefb7efdfbf7effcf87efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f,v0t),
(0x7efbe5fbf7effebff0fdfbf7ff3dbf7efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f,v0N),
(0x7efbf1fbf7effebff6fdfbf7fe7c3f7efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f,v0O),
(0x7efafdfbf7effe7bf2fdfbf7fedff87efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f,v0u),
(0x3ffdf5fbf7effe79f0fdfbf7fefc3f7efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f,v0P),
(0x3ff9edfbf7efff79f0fdfbf7ff7c3f7efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7bf0fdfbff5e7c3f,v0Q),
(0x7ef9edfbf7effebff4fdfbf7effcf87efdfbf7efdfbffdf3dbf7efff7d7fe9fbf7ff1ff9f0fdfbff7ebc3f,v01),
(0x7efafdfbf7effe3ff2fdfbf7fefd787efdfbf7efdfbffdf3dbf7efff7d7fe9fbf7ff1ff9f0fdfbff7ebc3f,v02),
(0x3ffdf5fbf7effe7bf4fdfbf7fe7c3f7efdfbf7efdfbffdf3dbf7efff7d7fe9fbf7ff1ff9f0fdfbff7ebc3f,v03),
(0x3ff9e5fbf7efff7bf0fdfbf7ff7d3f7efdfbf7efdfbffdf3dbf7efff7d7fe9fbf7ff1ff9f0fdfbff7ebc3f,v04),
(0x7ef9edfbf7effefbf4fdfbf7effcf87efdfbf7efdfbffdf7e3f7effefcf7e9fbf7ff3dfaf2fdfbff5e7c3f,(m3D,[(32,[q5Q,qB7]),(16,[q8b,q8C]),(40,[qKX,q3J,q0D,qDI,q1G,q01]),(48,[q7s,qKH,q5F,q1R,q09,qC6,q14]),(24,[qKY,qFH,q10,q3T,qDJ,qFP,q3m,q8I]),(56,[qOv,q2x,q54,q0A,q0u,q00,qAF,qDn,q08])])),
(0x7efafdfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffdf7e3f7effefcf7e9fbf7ff3dfaf2fdfbff5e7c3f,(m3E,[(32,[q4I,qB6]),(16,[q8a,q8D]),(40,[qKU,q3K,q0D,qDI,q1G,q01]),(48,[q7s,qKG,q5E,q1R,q09,qC6,q14]),(24,[qKV,qFE,q15,q4Y,qDJ,qFP,q53,q8J]),(56,[qOu,q2d,q55,q0A,q0u,q00,qAF,qDn,q08])])),
(0x7ef9edfbf7effefbf4fdfbf7effcf87efdfbf7efdffefaffe3f7effebff9edfbf7ff3df9f0fdfbff7ebc3f,v1W),
(0x7efafdfbf7effe7bf2fdfbf7fefd787efdfbf7efdffefaffe3f7effebff9edfbf7ff3df9f0fdfbff7ebc3f,v1X),
(0x7ef9edfbf7effefbf4fdfbf7effcf87efdfbf7efdfbffbf3d3f7efff7cf7e5fbf7ff7dfaf0fdfbff9ebcbf,(m3D,[(32,[q61,q9C]),(16,[q8d,q9l]),(48,[qKJ,q5F,q13,q1Q,q08,qC7]),(40,[q4U,qKk,q3J,qDM,q1H,q00,q0E]),(24,[qKY,qFH,q3T,q0j,q3m,q8I,qDN,qFQ]),(56,[qOz,q3S,q4G,q0B,q0v,qAG,q01,q09,qDo])])),
(0x7efafdfbf7effe7bf2fdfbf7fefd787efdfbf7efdfbffbf3d3f7efff7cf7e5fbf7ff7dfaf0fdfbff9ebcbf,(m3E,[(32,[q60,q9E]),(16,[q7G,q9k]),(48,[qKI,q5E,q13,q1Q,q08,qC7]),(40,[q4U,qKj,q3K,qDM,q1H,q00,q0E]),(24,[qKV,qFE,q4Y,q0q,q53,q8J,qDN,qFQ]),(56,[qOy,q36,q4H,q0B,q0v,qAG,q01,q09,qDo])])),
(0x7efbedfbf7effe7bf2fdfbf7febcf87efdfbf7efdfbffdf7e3f7effefcf7e9fbf7ff1ffaf2fdfbff5e5ff8,(m3F,[(16,[q1T,q3d,qCL]),(32,[qGf,qQK,qUD,qAf]),(48,[q8y,q4B,q5F,q08,qCK]),(24,[qFE,qLm,qQM,qFF,q15]),(56,[q1U,q8z,q54,q3I,q5E,q0A,q0v,q14]),(40,[qKZ,q6U,qFG,q6a,qKb,qBf,qQN,qFh,qCI])])),
(0x7ef9e9fbf7effefbf2fdfbf7fefcf87efdfbf7efdfbffdf7e3f7effefcf7e9fbf7ff1ffaf2fdfbff5e5ff8,(m3F,[(16,[q1T,q3c,qCM]),(32,[qGf,qUE,qQL,qAg]),(48,[q8z,q40,q5E,q08,qCK]),(24,[qFH,qLn,qQO,qFF,q10]),(56,[q1U,q2f,q8y,q55,q5F,q0A,q0v,q14]),(40,[qFG,q67,qKa,q6T,qBd,qQP,qKc,qFh,qCI])])),
(0x7efbf1fbf7effe7bf4fdfbf7fe5ff87efdfbf7efdfbffdf7e3f7effefcf7e9fbf7ff1ffaf2fdfbff5e5ff8,(0x1020000000000010000000000400100000000000000020400000000800200000000400102000000204001,[(32,[qAf,q9c]),(16,[qUF,q3d]),(24,[qLm,q4Y,q2k]),(48,[q1H,q1W,q08,qCK]),(56,[q1U,q6A,q54,q5E,q0A,q0v,q14]),(40,[qKZ,qAP,qQQ,q6i,qKC,qFh,qCI])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3126 : List Nat := [0x120f8000162990001467804d9,0x120f8000162990001467804d9,0x196370001002841cf,0x196370001002841cf,0x196370001002841cf,0x196370001002841cf,0x1e0ee0001962eb6f9,0x1c01e000141e60041,0x196370001002841cf,0x196370001002841cf,0x1e0ee0001962eb6f9,0x1dc870001676025c7,0x125b7000141c8002f,0x125b7000141c8002f,0x125b7000141c8002f,0x125b7000141c8002f,0x196370001002841cf,0x196370001002841cf,0x125b7000141c8002f,0x196370001004041e7,0x196370001004041e7,0x196370001004041e7,0x196370001004041e7,0x196370001004041e7,0x196370001004041e7,0x196370001004041e7,0x196370001004041e7,0x196370001004041e7,0x125b7000141c8002f,0x125b7000141c8002f,0x125b7000141c8002f,0x125b7000141c8002f,0x125b7000141c8002f,0x196370001004041e7,0x125b70001b6f8962f,0x14bb100016fc5e0ee,0x146970001210704d8,0x146970001210704d8,0x146970001210704d8,0x146970001210704d8,0x125b70001b6f8962f,0x125b70001b6f8962f,0x1d8c400012dc8676f,0x1d99d00016748000125a90ab4,0x125b70001b6f8962f,0x125b70001b6f8962f,0x1b6400001bf8bdc7f,0x1e0fe00019b8a96c1,0x125b70001b6f8962f,0x14b2e00012a590001d7c8962f,0x19ae7000141c820ff,0x19e5d000146860c69,0x146970001210704d8,0x146970001210704d8,0x146970001210704d8,0x146970001210704d8,0x19ae7000141c820ff,0x1be0d00016748000125a90ab4,0x19ae7000141c820ff,0x1be0d00016748000125a90ab4,0x19ae7000141c820ff,0x1be0d00016748000125a90ab4,0x19ae7000141c820ff,0x1db180001df9bb717,0x125860001bdf951dd,0x12a1700014fb76bc8]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3126 : verify sample3126 cert3126 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3127 : List Batch := [
(0x7ef9e5fbf7effefb7efdfbf7ff3d787efdfbf7efdfbffdf7e3f7effefcf7e9fbf7ff1ffaf2fdfbff5e5ff8,(0x1000400000000810000000000000100000000000000020400000000800200000000400102000000204001,[(32,[qAg,q9Y]),(16,[qUG,q3c]),(24,[qLn,q3T,q2l]),(48,[q1H,q1W,q08,qCK]),(56,[q1U,q6B,q55,q5F,q0A,q0v,q14]),(40,[qKa,qAP,qQR,q6i,qKB,qFh,qCI])])),
(0x7efbedfbf7effe7bf2fdfbf7febcf87efdfbf7efdfbffbf3d3f7efff7c7fe5fbf7ff7dfa7efdfbff9ebcf8,(m3G,[(32,[q1S,q3b,q7i]),(16,[q9J,qQI,qUH,qAd]),(48,[q91,q3t,q5F,q09,qCK]),(24,[qQS,qFE,qLm,qFI,q0q]),(56,[q90,q4G,q35,q5E,q13,q0B,q0u]),(40,[qLo,qHP,qKg,q6U,qFJ,q6p,qKl,qBj,qQN,qFh,qCI])])),
(0x7ef9e9fbf7effefbf2fdfbf7fefcf87efdfbf7efdfbffbf3d3f7efff7c7fe5fbf7ff7dfa7efdfbff9ebcf8,(m3G,[(32,[q1S,q3a,q7j]),(16,[q9J,qUI,qQJ,qAe]),(48,[q90,q3j,q5E,q09,qCK]),(24,[qQT,qFH,qLn,qFI,q0j]),(56,[q2U,q91,q4H,q5F,q13,q0B,q0u]),(40,[qLo,qHP,qFJ,q6e,qKh,q6T,qBh,qQP,qKm,qFh,qCI])])),
(0x7efbf1fbf7effe7bf4fdfbf7fe5ff87efdfbf7efdfbffbf3d3f7efff7c7fe5fbf7ff7dfa7efdfbff9ebcf8,(0x1020000000000010000000000400100000000000000020408000000800004000000408100000000000081,[(32,[qG8,q3b]),(16,[qAd,q9g]),(24,[q4Y,qLm,q2P]),(48,[q1V,q1G,q09,qCK]),(56,[q5s,q4G,q5E,q13,q0B,q0u]),(40,[qLo,qKg,qAP,qQQ,q6h,qKC,qFh,qCI])])),
(0x7ef9e5fbf7effefb7efdfbf7ff3d787efdfbf7efdfbffbf3d3f7efff7c7fe5fbf7ff7dfa7efdfbff9ebcf8,(0x1000400000000810000000000000100000000000000020408000000800004000000408100000000000081,[(32,[qG9,q3a]),(16,[qAe,q9f]),(24,[q3T,qLn,q2Q]),(48,[q1V,q1G,q09,qCK]),(56,[q5t,q4H,q5F,q13,q0B,q0u]),(40,[qLo,qKh,qAP,qQR,q6h,qKB,qFh,qCI])])),
(0x7efbedfbf7effe7a7efdfbf7effcf87efdfbf7efdfbffdf7dbf7efff7cf4fdfbf7ff7d3ff2fdfbff6ffcf8,v0L),
(0x7ef8fdfbf7effefaf2fdfbf7fedff87efdfbf7efdfbffdf7dbf7efff7cf4fdfbf7ff7d3ff2fdfbff6ffcf8,v0M),
(0x7e7ff1fbf7effefbf4fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff7cf4fdfbf7ff7d3ff2fdfbff6ffcf8,v0r),
(0x7efbe5fbf7efdffbf0fdfbf7ff3d3f7efdfbf7efdfbffdf7dbf7efff7cf4fdfbf7ff7d3ff2fdfbff6ffcf8,v0s),
(0x7efbf1fbf7effdfa7efdfbf7effcf87efdfbf7efdfbffdf7e3f7efff7bf4fdfbf7ff7d3ff2fdfbff8ffcf8,v0L),
(0x7ef6fdfbf7effefaf2fdfbf7ff1ff87efdfbf7efdfbffdf7e3f7efff7bf4fdfbf7ff7d3ff2fdfbff8ffcf8,v0M),
(0x7e7fedfbf7effefcf4fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff7bf4fdfbf7ff7d3ff2fdfbff8ffcf8,v0r),
(0x7efbe5fbf7efdffcf0fdfbf7fefd3f7efdfbf7efdfbffdf7e3f7efff7bf4fdfbf7ff7d3ff2fdfbff8ffcf8,v0s),
(0x7efbedfbf7effe7bf4fdfbf7effcf87efdfbf7efdfbffdf7dbf7efff7cf7e9fbf7fefd3ff2fdfbff4ffcf8,v1i),
(0x7ef8fdfbf7effefbf2fdfbf7fefd787efdfbf7efdfbffdf7dbf7efff7cf7e9fbf7fefd3ff2fdfbff4ffcf8,v1j),
(0x7efbedfbf7effe7bf4fdfbf7effcf87efdfbf7efdfbffdefd3f7efff7cf4fdfbf7ff7dbff2fdfbff7ebcf8,v1k),
(0x7ef8fdfbf7effefbf2fdfbf7fefd787efdfbf7efdfbffdefd3f7efff7cf4fdfbf7ff7dbff2fdfbff7ebcf8,v1l),
(0x7efbf1fbf7effdbff4fdfbf7effcf87efdfbf7efdfbffdf7e3f7efff7b7fe9fbf7ff5ff9f0fdfbff9ebc3f,v01),
(0x7ef6fdfbf7effebff2fdfbf7ff3d787efdfbf7efdfbffdf7e3f7efff7b7fe9fbf7ff5ff9f0fdfbff9ebc3f,v02),
(0x3ffdedfbf7effefcf4fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff7b7fe9fbf7ff5ff9f0fdfbff9ebc3f,v03),
(0x3ffbe5fbf7efff7cf0fdfbf7fefd3f7efdfbf7efdfbffdf7e3f7efff7b7fe9fbf7ff5ff9f0fdfbff9ebc3f,v04),
(0x7efbedfbf7effe3ff4fdfbf7effcf87efdfbf7efdfbffdf7dbf7efff7c7fe9fbf7ff5ff9f0fdfbff7ebc3f,v01),
(0x7ef8fdfbf7effebff2fdfbf7fefd787efdfbf7efdfbffdf7dbf7efff7c7fe9fbf7ff5ff9f0fdfbff7ebc3f,v02),
(0x3ffdf1fbf7effefbf4fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff7c7fe9fbf7ff5ff9f0fdfbff7ebc3f,v03),
(0x3ffbe5fbf7efff7bf0fdfbf7ff3d3f7efdfbf7efdfbffdf7dbf7efff7c7fe9fbf7ff5ff9f0fdfbff7ebc3f,v04),
(0x7efbedfbf7effe7af2fdfbf7febcf87efdfbf7efdfbffdf7e3f7efff7df9e9fbf7ff7df9f0fdfbff7ebc3f,v00),
(0x7ef9e9fbf7effefaf2fdfbf7fefcf87efdfbf7efdfbffdf7e3f7efff7df9e9fbf7ff7df9f0fdfbff7ebc3f,v00),
(0x7efbf1fbf7effefbf4fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff7df9e9fbf7ff7df9f0fdfbff7ebc3f,v00),
(0x7efbe5fbf7effefbf0fdfbf7ff3d3f7efdfbf7efdfbffdf7e3f7efff7df9e9fbf7ff7df9f0fdfbff7ebc3f,v00),
(0x7efbf1fbf7effdfaf2fdfbf7febcf87efdfbf7efdfbffdf7e3f7efff7df9e9fbf7ff7df9f0fdfbff7ebc3f,v00),
(0x7ef7e9fbf7effefaf2fdfbf7ff3cf87efdfbf7efdfbffdf7e3f7efff7df9e9fbf7ff7df9f0fdfbff7ebc3f,v00),
(0x7efbedfbf7effefcf4fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff7df9e9fbf7ff7df9f0fdfbff7ebc3f,v00),
(0x7efbe5fbf7effefcf0fdfbf7fefd3f7efdfbf7efdfbffdf7e3f7efff7df9e9fbf7ff7df9f0fdfbff7ebc3f,v00),
(0x3ffbf1fbf7effdbff2fdfbf7febcf87efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df9f0fdfbff9ebc3f,v1m),
(0x7d7fedfbf7effe7bf4fdfbf7effcf87efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df9f0fdfbff9ebc3f,v1a),
(0x7df8fdfbf7efdffbf2fdfbf7fefd787efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df9f0fdfbff9ebc3f,v1b),
(0x3ff7e9fbf7effebff2fdfbf7ff3cf87efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df9f0fdfbff9ebc3f,v1n),
(0x3ffbedfbf7effefcf4fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df9f0fdfbff9ebc3f,v0E),
(0x3ffbe5fbf7effefcf0fdfbf7fefd3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df9f0fdfbff9ebc3f,v0F),
(0x3ffbedfbf7effe3ff2fdfbf7febcf87efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e79f0fdfbff7ebc3f,v1m),
(0x3ff9e9fbf7effebff2fdfbf7fefcf87efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e79f0fdfbff7ebc3f,v1n),
(0x3ffbf1fbf7effe7bf4fdfbf7fe5ff87efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e79f0fdfbff7ebc3f,v0m),
(0x3ffbf1fbf7effefbf4fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e79f0fdfbff7ebc3f,v0E),
(0x3ff9e5fbf7effefb7efdfbf7ff3d787efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e79f0fdfbff7ebc3f,v0n),
(0x3ffbe5fbf7effefbf0fdfbf7ff3d3f7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e79f0fdfbff7ebc3f,v0F),
(0x7efbedfbf7effe7af2fdfbf7febcf87efdfbf7efdfbffdf7dbf7efff7df7e9fbf7ff7e79f0fdfbff9ebc3f,v00),
(0x7ef9e9fbf7effefaf2fdfbf7fefcf87efdfbf7efdfbffdf7dbf7efff7df7e9fbf7ff7e79f0fdfbff9ebc3f,v00),
(0x7efbf1fbf7effefbf4fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff7df7e9fbf7ff7e79f0fdfbff9ebc3f,v00),
(0x7efbe5fbf7effefbf0fdfbf7ff3d3f7efdfbf7efdfbffdf7dbf7efff7df7e9fbf7ff7e79f0fdfbff9ebc3f,v00),
(0x7efbf1fbf7effdfaf2fdfbf7febcf87efdfbf7efdfbffdf7dbf7efff7df7e9fbf7ff7e79f0fdfbff9ebc3f,v00),
(0x7ef7e9fbf7effefaf2fdfbf7ff3cf87efdfbf7efdfbffdf7dbf7efff7df7e9fbf7ff7e79f0fdfbff9ebc3f,v00),
(0x7efbedfbf7effefcf4fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff7df7e9fbf7ff7e79f0fdfbff9ebc3f,v00),
(0x7efbe5fbf7effefcf0fdfbf7fefd3f7efdfbf7efdfbffdf7dbf7efff7df7e9fbf7ff7e79f0fdfbff9ebc3f,v00),
(0x7e7ff1fbf7effefbf2fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e79f0fdfbff7ebc3f,v0Y),
(0x3ffdf1fbf7effefbf0fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e79f0fdfbff7ebc3f,v05),
(0x7efbf1fbf7effe797efdfbf7fedff87efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e79f0fdfbff7ebc3f,v0o),
(0x7ef9edfbf7effef97efdfbf7ff1ff87efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e79f0fdfbff7ebc3f,v0T),
(0x7efbe5fbf7efdffbf0fdfbf7ff3cbf7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e79f0fdfbff7ebc3f,v0Z),
(0x3ffbe5fbf7efff7bf0fdfbf7ff3c3f7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e79f0fdfbff7ebc3f,v0G),
(0x7efbedfbf7effe3ff0fdfbf7fefcbf7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df9f0fdfbff9ebc3f,v1e),
(0x7ef9edfbf7effebff2fdfbf7fefc3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df9f0fdfbff9ebc3f,v1f),
(0x7e7fedfbf7effefcf2fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df9f0fdfbff9ebc3f,v0Y),
(0x3ffdedfbf7effefcf0fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df9f0fdfbff9ebc3f,v05),
(0x7efbe5fbf7efdffcf0fdfbf7fefcbf7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df9f0fdfbff9ebc3f,v0Z),
(0x3ffbe5fbf7efff7cf0fdfbf7fefc3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df9f0fdfbff9ebc3f,v0G),
(0x7efbf1fbf7effdfaf2fdfbf7febcf87efdfbf7efdfbffdf3dbf7efff7df7e9fbf7ff7e79f0fdfbff9efc3f,v00),
(0x7ef7e9fbf7effefaf2fdfbf7ff3cf87efdfbf7efdfbffdf3dbf7efff7df7e9fbf7ff7e79f0fdfbff9efc3f,v00),
(0x7efbedfbf7effefcf4fdfbf7fe7c3f7efdfbf7efdfbffdf3dbf7efff7df7e9fbf7ff7e79f0fdfbff9efc3f,v00),
(0x7efbe5fbf7effefcf0fdfbf7fefd3f7efdfbf7efdfbffdf3dbf7efff7df7e9fbf7ff7e79f0fdfbff9efc3f,v00),
(0x7efbedfbf7effe7bf2fdfbf7febcf87efdfbf7efdfbffdf3dbf7efff7df7e9fbf7ff7e7af2fdfbff5e7c3f,(m0l,[(48,[q1k,q7s,q09,qC6,q14]),(56,[qDP,qCy,q0u,q42,q03,q4l,q3N,qDn,q08]),(40,[qQU,qQV,qGf,q6p,qPl,qFi,qLp,q02]),(24,[qQ1,qUJ,qJp,q3n,qFF,qQS,q10,q8I,qFP,q0x,q7a]),(16,[qF6,qEC,q7j,qNH,qIe,qUK,qHH,q8C,q99,q6x,q16,q7C]),(32,[qFG,qQW,qHh,qKc,qOC,q77,q91,q9r,q7q,qEZ,q0P])])),
(0x7ef9e9fbf7effefbf2fdfbf7fefcf87efdfbf7efdfbffdf3dbf7efff7df7e9fbf7ff7e7af2fdfbff5e7c3f,(m0l,[(48,[q1k,q7s,q09,qC6,q14]),(56,[qCx,qDO,q0u,q42,q03,q4l,q3L,qDn,q08]),(40,[qQX,qQY,qGf,q6e,qPm,qFi,qLp,q02]),(24,[qUL,qQ3,qJo,q3o,qFF,qQT,q8J,q15,qFP,q0w,q7b]),(16,[qF5,qED,q7i,qUM,qHI,qNK,qIf,q8D,q9B,q6y,q17,q7D]),(32,[qFG,qQW,qHg,qKb,qOB,q90,q9q,q78,q7q,qEZ,q0P])])),
(0x7efbf1fbf7effe7bf4fdfbf7fe5ff87efdfbf7efdfbffdf3dbf7efff7df7e9fbf7ff7e7af2fdfbff5e7c3f,(m3H,[(48,[q1k,qUN,q7s,q09,qC6,q14]),(16,[q8b,q7j,qOW,q6x,q7C,q16]),(24,[q3n,q10,q3T,qQZ,qFP,q0x,q4Y,q7a]),(40,[qQU,q7V,qQa,qER,qFi,q9c,q6p,q02]),(56,[qIP,qDP,q0u,q42,q4l,q3N,qDn,q08]),(32,[qLq,qF3,qNY,qKX,qCW,q67,q7q,qEZ,q78,q1Q])])),
(0x7ef9e5fbf7effefb7efdfbf7ff3d787efdfbf7efdfbffdf3dbf7efff7df7e9fbf7ff7e7af2fdfbff5e7c3f,(m3I,[(48,[q1k,qUO,q7s,q09,qC6,q14]),(16,[q8a,q7i,qOT,q6y,q7D,q17]),(24,[q3o,q15,q4Y,qQb,qFP,q0w,q3T,q7b]),(40,[qQX,q7V,qQa,qFv,qFi,q9Y,q6e,q02]),(56,[qIM,qDO,q0u,q42,q4l,q3L,qDn,q08]),(32,[qLq,qF2,qUP,qKU,qCW,q6a,q7q,qEZ,q77,q1Q])])),
(0x7efbf1fbf7effdfaf2fdfbf7febcf87efdfbf7efdfbffdf7e3f7efff7df9edfbf7ff3df9f0fdfbff7ebc3f,v00),
(0x7ef7e9fbf7effefaf2fdfbf7ff3cf87efdfbf7efdfbffdf7e3f7efff7df9edfbf7ff3df9f0fdfbff7ebc3f,v00),
(0x7efbedfbf7effefcf4fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff7df9edfbf7ff3df9f0fdfbff7ebc3f,v00),
(0x7efbe5fbf7effefcf0fdfbf7fefd3f7efdfbf7efdfbffdf7e3f7efff7df9edfbf7ff3df9f0fdfbff7ebc3f,v00),
(0x7efbedfbf7effe7bf2fdfbf7febcf87efdfbf7efdfbffdf7d3f7efff7df9e5fbf7ff3dfaf0fdfbff7ebcbf,(m0l,[(48,[qC1,q1l,q13,q08,qC7]),(56,[q56,qDL,qCw,q0v,q42,q02,q4k,q3O,q09,qDo]),(32,[qQc,qQV,q9J,q6a,qKe,qFi,qLp,q03]),(16,[qQA,qUQ,qO4,q3p,qFI,qQM,q0j,q8I,q7c,qFQ,q0l]),(24,[q6o,qEA,qCM,qIg,qNA,qHJ,qUR,qAu,q9C,qB3,q7Y,q18]),(40,[qUS,qFJ,qQd,qHf,qKm,qUT,q7x,q8y,q9o,q8j,qLr,q0O])])),
(0x7ef9e9fbf7effefbf2fdfbf7fefcf87efdfbf7efdfbffdf7d3f7efff7df9e5fbf7ff3dfaf0fdfbff7ebcbf,(m0l,[(48,[qC1,q1l,q13,q08,qC7]),(56,[q56,qCv,qDK,q0v,q42,q02,q4k,q3M,q09,qDo]),(32,[qQe,qQY,q9J,q67,qKd,qFi,qLp,q03]),(16,[qUU,qQC,qO3,q3q,qFI,qQO,q8J,q0q,q7d,qFQ,q0k]),(24,[q6n,qEB,qCL,qHK,qUV,qIh,qND,qAv,q9E,qB4,q7Z,q19]),(40,[qUW,qFJ,qQd,qHe,qKl,qUX,q8z,q9n,q7y,q8j,qLr,q0O])])),
(0x7efbf1fbf7effe7bf4fdfbf7fe5ff87efdfbf7efdfbffdf7d3f7efff7df9e5fbf7ff3dfaf0fdfbff7ebcbf,(m3H,[(48,[qUY,qC1,q1l,q13,q08,qC7]),(24,[q61,qCM,qOZ,qB3,q7Y,q18]),(16,[q3p,q3T,q0j,qQZ,q4Y,q7c,qFQ,q0l]),(32,[qQc,q7U,qQf,qDv,qFi,q9g,q6a,q03]),(56,[qE9,q56,qDL,q0v,q42,q4k,q3O,q09,qDo]),(40,[qLq,qF3,qNb,qKk,qG7,q6e,q8j,qLr,q7y,q1R])])),
(0x7ef9e5fbf7effefb7efdfbf7ff3d787efdfbf7efdfbffdf7d3f7efff7df9e5fbf7ff3dfaf0fdfbff7ebcbf,(m3I,[(48,[qUZ,qC1,q1l,q13,q08,qC7]),(24,[q60,qCL,qOY,qB4,q7Z,q19]),(16,[q3q,q4Y,q0q,qQb,q3T,q7d,qFQ,q0k]),(32,[qQe,q7U,qQf,qEP,qFi,q9f,q67,q03]),(56,[qE8,q56,qDK,q0v,q42,q4k,q3M,q09,qDo]),(40,[qLq,qF2,qUa,qKj,qG7,q6p,q8j,qLr,q7x,q1R])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3127 : List Nat := [0x122320001301504f1,0x122320001301504f1,0x122320001301504f1,0x122320001301504f1,0x122320001301504f1,0x122320001301504f1,0x122320001301504f1,0x122320001301504f1,0x122320001301504f1,0x122320001301504f1,0x122320001301504f1,0x122320001301504f1,0x122320001301504f1,0x122320001301504f1,0x122320001301504f1,0x122320001301504f1,0x1bc3a0001b78b000125a84679,0x1bba800019ad9000125a84679,0x1b6f80001d7c90001467825a9,0x19b6a0001a01b0001467825a9,0x142600001504304f7,0x1dc8700014b282a5f,0x145f500014678000125a94444,0x125a8000104df41d7,0x166090001226dd7ee,0x166090001226dd7ee,0x1629e000120f90996,0x16bd600012499dd8d,0x1d7c900014678000104d99640,0x1a01b00014678000104d99762,0x120f8000162990001467804d9,0x120f8000162990001467804d9,0x10ed0000109f362b7,0x1dc870001674804df,0x1dc870001674804df,0x1dc870001674804df,0x16e1500014f86be89,0x1d7d7000141c8629f,0x1d7d7000141c8629f,0x1d7d7000141c8629f]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3127 : verify sample3127 cert3127 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3128 : List Batch := [
(0x7efafdfbf7effe7bf4fdfbf7effcf87efdfbf7efdffefbf1fbf7effebff7e9fbf7ff3dbff2fdfbf7febcf8,(m0m,[(56,[q0w,q1C,q09,q0v,q14]),(48,[q1B,q0k,q13,q08,q0u]),(40,[q0e,q00,q1K,q0E,q0A]),(32,[q1O,q0D,q0Y,q01,q0B]),(24,[q7g,qHS,qEB,q9N,qDP,qAg,q66,qHX]),(16,[q7f,qDL,qAe,qED,q6W,qHU,q9M,qHR])])),
(0x7ef8fdfbf7effefbf4fdfbf7effcf87efdfbf7efdffefbf1fbf7effebff7e9fbf7ff3dbff2fdfbf7febcf8,(m0m,[(56,[q0x,q1J,q09,q0v,q14]),(48,[q0l,q1I,q13,q08,q0u]),(40,[q0e,q00,q1K,q0E,q0A]),(32,[q1O,q0D,q0Y,q01,q0B]),(24,[q7g,qHS,qEB,q9N,q6j,qHT,qDO,qAf]),(16,[q7f,q6k,qHQ,qED,qDK,qAd,q9M,qHR])])),
(0x7efafdfbf7effe7bf2fdfbf7effd787efdfbf7efdffefbf1fbf7effebff7e9fbf7ff3dbff2fdfbf7febcf8,(m0m,[(56,[q0w,q1C,q09,q0v,q14]),(48,[q1B,q0k,q13,q08,q0u]),(40,[q0h,q00,q1D,q0E,q0A]),(32,[q1L,q0D,q0d,q01,q0B]),(24,[q7N,qHW,qEA,q95,qDP,qAg,q66,qHX]),(16,[qEC,qDL,qAe,q7M,q6W,qHU,q94,qHV])])),
(0x7ef8fdfbf7effefbf2fdfbf7effd787efdfbf7efdffefbf1fbf7effebff7e9fbf7ff3dbff2fdfbf7febcf8,(m0m,[(56,[q0x,q1J,q09,q0v,q14]),(48,[q0l,q1I,q13,q08,q0u]),(40,[q0h,q00,q1D,q0E,q0A]),(32,[q1L,q0D,q0d,q01,q0B]),(24,[q7N,qHW,qEA,q95,q6j,qHT,qDO,qAf]),(16,[qEC,q6k,qHQ,q7M,qDK,qAd,q94,qHV])])),
(0x7ef9e9fbf7effefb7efdfbf7effcf87efdfbf7efdfbffdf3d3f7efff7df6fdfbf7ff3dbff2fdfbff4ffcf8,v0L),
(0x7ef9e5fbf7effefb7efdfbf7effd787efdfbf7efdfbffdf3d3f7efff7df6fdfbf7ff3dbff2fdfbff4ffcf8,v1o),
(0x7efafdfbf7effe7bf4fdfbf7fe5ff87efdfbf7efdfbffdf3d3f7efff7df6fdfbf7ff3dbff2fdfbff4ffcf8,v1p),
(0x7efafdfbf7effe7bf2fdfbf7fe9ff87efdfbf7efdfbffdf3d3f7efff7df6fdfbf7ff3dbff2fdfbff4ffcf8,v0M),
(0x7ef7e9fbf7effefa7efdfbf7effcf87efdfbf7efdfbffdf3dbf7efff7df7e9fbf7ff3dbff2fdfbff7ebcf8,v1q),
(0x7efbe5fbf7effebff0fdfbf7fefd3f7efdfbf7efdfbffdf3dbf7efff7df7e9fbf7ff3dbff2fdfbff7ebcf8,v1r),
(0x7efbedfbf7effebff4fdfbf7fe7c3f7efdfbf7efdfbffdf3dbf7efff7df7e9fbf7ff3dbff2fdfbff7ebcf8,v1s),
(0x7efafdfbf7effdfaf2fdfbf7fe9ff87efdfbf7efdfbffdf3dbf7efff7df7e9fbf7ff3dbff2fdfbff7ebcf8,v1t),
(0x3ffdf5fbf7effdf9f0fdfbf7febc3f7efdfbf7efdfbffdf3dbf7efff7df7e9fbf7ff3dbff2fdfbff7ebcf8,v1u),
(0x3ff7e9fbf7efff79f0fdfbf7ff7c3f7efdfbf7efdfbffdf3dbf7efff7df7e9fbf7ff3dbff2fdfbff7ebcf8,v1v),
(0x7ef7e9fbf7effefa7efdfbf7effcf87efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfaf0fdfbff9e7c3f,v0t),
(0x7efbe5fbf7effebff0fdfbf7fefd3f7efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfaf0fdfbff9e7c3f,v0N),
(0x7efbedfbf7effebff4fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfaf0fdfbff9e7c3f,v0O),
(0x7efafdfbf7effdfaf2fdfbf7fe9ff87efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfaf0fdfbff9e7c3f,v0u),
(0x3ffdf5fbf7effdf9f0fdfbf7febc3f7efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfaf0fdfbff9e7c3f,v0P),
(0x3ff7e9fbf7efff79f0fdfbf7ff7c3f7efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfaf0fdfbff9e7c3f,v0Q),
(0x7efbe9fbf7effebff0fdfbf7fefcbf7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df9f0fdfbff9ebc3f,v0N),
(0x7efbedfbf7effebff2fdfbf7febc3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df9f0fdfbff9ebc3f,v0O),
(0x7e7ff5fbf7effdfaf2fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df9f0fdfbff9ebc3f,v1w),
(0x3ffdf5fbf7effdfaf0fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df9f0fdfbff9ebc3f,v0P),
(0x7ef7e5fbf7efdffaf0fdfbf7ff7cbf7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df9f0fdfbff9ebc3f,v1x),
(0x3ff7e5fbf7efff7af0fdfbf7ff7c3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df9f0fdfbff9ebc3f,v0Q),
(0x7ef9e9fbf7effefa7efdfbf7effcf87efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7af0fdfbff7e7c3f,v0t),
(0x7efbe5fbf7effebff0fdfbf7ff3d3f7efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7af0fdfbff7e7c3f,v0N),
(0x7efbf1fbf7effebff4fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7af0fdfbff7e7c3f,v0O),
(0x7efafdfbf7effe7af2fdfbf7fe9ff87efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7af0fdfbff7e7c3f,v0u),
(0x3ffdf5fbf7effe79f0fdfbf7febc3f7efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7af0fdfbff7e7c3f,v0P),
(0x3ff9e9fbf7efff79f0fdfbf7ff7c3f7efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7af0fdfbff7e7c3f,v0Q),
(0x7efbe9fbf7effebff0fdfbf7ff3cbf7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e79f0fdfbff7ebc3f,v0N),
(0x7efbf1fbf7effebff2fdfbf7febc3f7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e79f0fdfbff7ebc3f,v0O),
(0x7e7ff5fbf7effe7af2fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e79f0fdfbff7ebc3f,v1w),
(0x3ffdf5fbf7effe7af0fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e79f0fdfbff7ebc3f,v0P),
(0x7ef9e5fbf7efdffaf0fdfbf7ff7cbf7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e79f0fdfbff7ebc3f,v1x),
(0x3ff9e5fbf7efff7af0fdfbf7ff7c3f7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e79f0fdfbff7ebc3f,v0Q),
(0x7efbe9fbf7effe7b7efdfbf7effcf87efdfbf7efdfbffdf7d3f7efff7cf6fdfbf7ff7dbff2fdfbff4ffcf8,v0L),
(0x7efbe5fbf7effe7b7efdfbf7effd787efdfbf7efdfbffdf7d3f7efff7cf6fdfbf7ff7dbff2fdfbff4ffcf8,v1o),
(0x7ef8fdfbf7effefbf4fdfbf7fe5ff87efdfbf7efdfbffdf7d3f7efff7cf6fdfbf7ff7dbff2fdfbff4ffcf8,v1p),
(0x7ef8fdfbf7effefbf2fdfbf7fe9ff87efdfbf7efdfbffdf7d3f7efff7cf6fdfbf7ff7dbff2fdfbff4ffcf8,v0M),
(0x7efbe5fbf7effe3ff0fdfbf7fefd3f7efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfa7efdfbff9e5ff8,v1y),
(0x7ef9edfbf7effebff4fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfa7efdfbff9e5ff8,v1z),
(0x7efbf1fbf7effdfa7efdfbf7fe5ff87efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfa7efdfbff9e5ff8,v0R),
(0x7ef7e5fbf7effefa7efdfbf7ff1ff87efdfbf7efdfbffdf7e3f7efff3ff7e5fbf7ff7dfa7efdfbff9e5ff8,v0S),
(0x7efbe9fbf7effe3ff0fdfbf7fefcbf7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df97efdfbff9e9ff8,v1y),
(0x7ef9edfbf7effebff2fdfbf7febc3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df97efdfbff9e9ff8,v1z),
(0x7efbf1fbf7effdf97efdfbf7fe9ff87efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df97efdfbff9e9ff8,v0R),
(0x7ef7e9fbf7effef97efdfbf7ff1ff87efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7df97efdfbff9e9ff8,v0S),
(0x7ef7e9fbf7effe7a7efdfbf7effcf87efdfbf7efdfbffdf7dbf7efff7cf7e9fbf7ff7dbff2fdfbff7ebcf8,v1q),
(0x7ef9e5fbf7effe3ff0fdfbf7fefd3f7efdfbf7efdfbffdf7dbf7efff7cf7e9fbf7ff7dbff2fdfbff7ebcf8,v1r),
(0x7ef9edfbf7effe3ff4fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff7cf7e9fbf7ff7dbff2fdfbff7ebcf8,v1s),
(0x7ef8fdfbf7effdfaf2fdfbf7fe9ff87efdfbf7efdfbffdf7dbf7efff7cf7e9fbf7ff7dbff2fdfbff7ebcf8,v1t),
(0x3ffdf1fbf7effdf9f0fdfbf7febc3f7efdfbf7efdfbffdf7dbf7efff7cf7e9fbf7ff7dbff2fdfbff7ebcf8,v1u),
(0x3ff7e9fbf7efff79f0fdfbf7ff3c3f7efdfbf7efdfbffdf7dbf7efff7cf7e9fbf7ff7dbff2fdfbff7ebcf8,v1v),
(0x7df7e9fbf7effe7a7efdfbf7effcf87efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7dbff2fdfbff9ebcf8,v20),
(0x7df9e5fbf7effe3ff0fdfbf7fefd3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7dbff2fdfbff9ebcf8,(m3O,[(40,[qGE,qGB,qAS,q1N]),(32,[qCl,qCn,q8x,q1M]),(16,[qGr,q80,q6n,q4I,q97]),(24,[qQg,qGm,q7z,qF5,q7G,q9z]),(56,[q0L,q9S,q1x,q0q,q2n,q1E]),(48,[q0K,q9T,q26,q15,q1F,q1p])])),
(0x7df9edfbf7effe3ff4fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7dbff2fdfbff9ebcf8,(m3O,[(40,[qGF,qGD,qAR,q1F]),(32,[qCm,qCo,q8w,q1E]),(16,[qGt,q80,q5Q,q6o,q98]),(24,[qQg,qGq,q7z,q8d,qF6,q9y]),(56,[q0L,q9S,q0j,q1o,q2R,q1M]),(48,[q0K,q9T,q10,q1v,q1N,q1g])])),
(0x7df8fdfbf7effdfaf2fdfbf7fe9ff87efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7dbff2fdfbff9ebcf8,v21),
(0x3ffbf1fbf7effdf9f0fdfbf7febc3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7dbff2fdfbff9ebcf8,v22),
(0x3ff7e9fbf7effef9f0fdfbf7ff3c3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7dbff2fdfbff9ebcf8,v23),
(0x7ef9e9fbf7effe3ff0fdfbf7fefcbf7efdfbf7efdfbffdf7e3f7efff7df7e9fbf7ff7dfaf2fdfbff7ebcf8,v00),
(0x7ef9edfbf7effe3ff2fdfbf7febc3f7efdfbf7efdfbffdf7e3f7efff7df7e9fbf7ff7dfaf2fdfbff7ebcf8,v00),
(0x7e7ff1fbf7effdfaf2fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff7df7e9fbf7ff7dfaf2fdfbff7ebcf8,v00),
(0x3ffdf1fbf7effdfaf0fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff7df7e9fbf7ff7dfaf2fdfbff7ebcf8,v00),
(0x7ef7e5fbf7efdffaf0fdfbf7ff3cbf7efdfbf7efdfbffdf7e3f7efff7df7e9fbf7ff7dfaf2fdfbff7ebcf8,v00),
(0x3ff7e5fbf7efff7af0fdfbf7ff3c3f7efdfbf7efdfbffdf7e3f7efff7df7e9fbf7ff7dfaf2fdfbff7ebcf8,v00),
(0x7ef9e9fbf7effe3ff0fdfbf7fefcbf7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7dbff2fdfbff9ebcf8,(m3Q,[(40,[q9U,q63,q2N,q0C]),(32,[q71,q4A,q2M,q0F]),(24,[qAZ,q7z,q5v,q3i,q97]),(16,[qQh,qAY,q80,q9V,q3U,q9z]),(56,[q0U,q0z,q3j,q0I,q0H,q2n]),(48,[q0V,q11,q40,q0Z,q0G,q1p])])),
(0x7ef9edfbf7effe3ff2fdfbf7febc3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7dbff2fdfbff9ebcf8,(m3Q,[(40,[q8G,q5J,q2E,q0G]),(32,[q6Y,q3e,q2A,q0H]),(24,[q9F,q7z,q3l,q5K,q98]),(16,[qQh,q9G,q80,q3f,q8H,q9y]),(56,[q0U,q0z,q0J,q3t,q0F,q2R]),(48,[q0V,q11,q0c,q4B,q0C,q1g])])),
(0x7e7ff1fbf7effdfaf2fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7dbff2fdfbff9ebcf8,v24),
(0x3ffdf1fbf7effdfaf0fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7dbff2fdfbff9ebcf8,v25),
(0x7ef7e5fbf7efdffaf0fdfbf7ff3cbf7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7dbff2fdfbff9ebcf8,v26),
(0x3ff7e5fbf7efff7af0fdfbf7ff3c3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7dbff2fdfbff9ebcf8,v27),
(0x7ef9e9fbf7effe3ff0fdfbf7fefcbf7efdfbf7efdfbffdf7dbf7efff7df7e9fbf7ff7dfaf2fdfbff9ebcf8,v00),
(0x7ef9edfbf7effe3ff2fdfbf7febc3f7efdfbf7efdfbffdf7dbf7efff7df7e9fbf7ff7dfaf2fdfbff9ebcf8,v00),
(0x7e7ff1fbf7effdfaf2fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff7df7e9fbf7ff7dfaf2fdfbff9ebcf8,v00),
(0x3ffdf1fbf7effdfaf0fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff7df7e9fbf7ff7dfaf2fdfbff9ebcf8,v00),
(0x7ef7e5fbf7efdffaf0fdfbf7ff3cbf7efdfbf7efdfbffdf7dbf7efff7df7e9fbf7ff7dfaf2fdfbff9ebcf8,v00),
(0x3ff7e5fbf7efff7af0fdfbf7ff3c3f7efdfbf7efdfbffdf7dbf7efff7df7e9fbf7ff7dfaf2fdfbff9ebcf8,v00),
(0x7efbe9fbf7effe3ff0fdfbf7febcbf7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7dbff2fdfbff9ebcf8,v28),
(0x7ef9e9fbf7effebff2fdfbf7febc3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7dbff2fdfbff9ebcf8,v29),
(0x7e7fe9fbf7effefcf2fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7dbff2fdfbff9ebcf8,v2A),
(0x3ffde9fbf7effefcf0fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7dbff2fdfbff9ebcf8,v2B),
(0x7efbe5fbf7efdffcf0fdfbf7febcbf7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7dbff2fdfbff9ebcf8,v2C),
(0x3ffbe5fbf7efff7cf0fdfbf7febc3f7efdfbf7efdfbffdf7e3f7efff3ff7e9fbf7ff7dbff2fdfbff9ebcf8,v2D),
(0x7ef9e9fbf7effe3ff0fdfbf7fefcbf7efdfbf7efdfbffdf7dbf7efff7df9e9fbf7ff7dfaf2fdfbff9ebcf8,v00),
(0x7ef9edfbf7effe3ff2fdfbf7febc3f7efdfbf7efdfbffdf7dbf7efff7df9e9fbf7ff7dfaf2fdfbff9ebcf8,v00),
(0x7e7ff1fbf7effdfaf2fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff7df9e9fbf7ff7dfaf2fdfbff9ebcf8,v00),
(0x3ffdf1fbf7effdfaf0fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff7df9e9fbf7ff7dfaf2fdfbff9ebcf8,v00),
(0x7ef7e5fbf7efdffaf0fdfbf7ff3cbf7efdfbf7efdfbffdf7dbf7efff7df9e9fbf7ff7dfaf2fdfbff9ebcf8,v00),
(0x3ff7e5fbf7efff7af0fdfbf7ff3c3f7efdfbf7efdfbffdf7dbf7efff7df9e9fbf7ff7dfaf2fdfbff9ebcf8,v00),
(0x7efbe9fbf7effe3ff0fdfbf7febcbf7efdfbf7efdfbffdf7e3f7efff7df9edfbf7ff3dfaf2fdfbff7ebcf8,(m3V,[(32,[qEG,qFf]),(56,[q5n,q3b,q8D,qAt]),(40,[qGI,qFr,qLx,q2I,q8E,q8I]),(16,[q1T,q9B,q1s,q1j,q1q,q1S,qAe,qFk,qFj,q0b]),(48,[qIk,qBk,q6W,qCj,q0F]),(24,[qHY,qA1,qAV,q8k,q9h,q7c,qDt,q3D,q0i])])),
(0x7ef9e9fbf7effebff2fdfbf7febc3f7efdfbf7efdfbffdf7e3f7efff7df9edfbf7ff3dfaf2fdfbff7ebcf8,(m3W,[(32,[qEF,qFf]),(56,[q64,q3a,q8C,qAs]),(40,[qQi,qFr,qLy,q2I,q8A,q8J]),(16,[q1T,q99,q25,q1S,q1y,q1r,qFm,qAd,qFl,q0X]),(48,[qIi,q6k,qCO,qCh,q0H]),(24,[qHZ,qA1,qAU,q8B,q9h,qDu,q7d,q0n,q3C])])),
(0x7e7fe9fbf7effefcf2fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff7df9edfbf7ff3dfaf2fdfbff7ebcf8,(m3W,[(56,[q3a,q8C,qAs]),(32,[q4b,qFf]),(40,[qFr,qLy,q2I,q8A]),(48,[qC2,qHd,qCh]),(16,[q99,q22,qG0,q3R,qAd,qFl,q0r,q0W,q0X]),(24,[qDG,q51,qHZ,q8e,qAU,q8B,q05,q7d,q3C,q04])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3128 : List Nat := [0x10eca000105556299,0x10eca000105556299,0x10eca000105556299,0x10eca000105556299,0x10eca000105556299,0x10eca000105556299,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3128 : verify sample3128 cert3128 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3129 : List Batch := [
(0x3ffde9fbf7effefcf0fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff7df9edfbf7ff3dfaf2fdfbff7ebcf8,(m3X,[(32,[q7J,q0Y,qDb]),(40,[q6f,qQj,qQk,qFD,q8A,qK5,q2k,q4Y]),(48,[qC2,q6p,qUb,q21]),(24,[qDG,qHZ,q8e,qAU,q8B,q3P,q05,q7d,qCC,q3C,q2g,q04]),(16,[q99,q9L,q22,qG0,qAd,qFl,q0r,q0W,q1N,q0X]),(56,[q5x,q3a,qUc,q1T,q8C,qI2,q8i,q2P])])),
(0x7efbe5fbf7efdffcf0fdfbf7febcbf7efdfbf7efdfbffdf7e3f7efff7df9edfbf7ff3dfaf2fdfbff7ebcf8,(m3V,[(56,[q3b,q8D,qAt]),(32,[q4b,qFf]),(40,[qFr,qLx,q2I,q8E]),(48,[qHc,qC2,qCj]),(16,[q9B,q3R,q22,qG1,qAe,qFj,q0p,q0a,q0b]),(24,[q51,qDH,qHY,q8f,qAV,q8k,q07,q7c,q3D,q06])])),
(0x3ffbe5fbf7efff7cf0fdfbf7febc3f7efdfbf7efdfbffdf7e3f7efff7df9edfbf7ff3dfaf2fdfbff7ebcf8,(m3X,[(32,[q7H,q0d,qDa]),(40,[q6q,qQl,qQm,qFC,q8E,qK4,q2l,q3T]),(48,[qC2,q6e,qUd,q27]),(24,[qDH,qHY,q8f,qAV,q8k,q3B,q07,q7c,qCB,q3D,q2e,q06]),(16,[q9B,q9K,q22,qG1,qAe,qFj,q0p,q0a,q1F,q0b]),(56,[q5z,q3b,qUe,q1T,q8D,qJB,q8i,q2Q])])),
(0x7ef9e9fbf7effe3ff0fdfbf7fefcbf7efdfbf7efdfbffdf7e3f7efff7df7e9fbf7ff7e7af2fdfbff7ebcf8,v00),
(0x7ef9edfbf7effe3ff2fdfbf7febc3f7efdfbf7efdfbffdf7e3f7efff7df7e9fbf7ff7e7af2fdfbff7ebcf8,v00),
(0x7e7ff1fbf7effdfaf2fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff7df7e9fbf7ff7e7af2fdfbff7ebcf8,v00),
(0x3ffdf1fbf7effdfaf0fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff7df7e9fbf7ff7e7af2fdfbff7ebcf8,v00),
(0x7ef7e5fbf7efdffaf0fdfbf7ff3cbf7efdfbf7efdfbffdf7e3f7efff7df7e9fbf7ff7e7af2fdfbff7ebcf8,v00),
(0x3ff7e5fbf7efff7af0fdfbf7ff3c3f7efdfbf7efdfbffdf7e3f7efff7df7e9fbf7ff7e7af2fdfbff7ebcf8,v00),
(0x7efbe9fbf7effe3ff0fdfbf7febcbf7efdfbf7efdfbffdf3dbf7efff7df7e9fbf7ff7e7af2fdfbff9efcf8,(m3Y,[(48,[qEJ,qFg]),(40,[qGI,qFr,qLx,q2I,q8E,q8I]),(32,[qGK,q4O,qBS,q66,qCk,q0C]),(24,[qHY,qA1,qAV,q8l,qQn,q9i,q7a,qEL,q3Z,q0s]),(56,[q5o,q3d,q9E,q1p,q8w,qAt]),(16,[qBR,q1S,qAv,q6X,q3v,q3w,q2J,q1T,qAg,qFj,qFk,q0a])])),
(0x7ef9e9fbf7effebff2fdfbf7febc3f7efdfbf7efdfbffdf3dbf7efff7df7e9fbf7ff7e7af2fdfbff9efcf8,(m3Z,[(48,[qEI,qFg]),(40,[qQi,qFr,qLy,q2I,q8A,q8J]),(32,[qGJ,q4N,q6j,qCN,qCi,q0G]),(24,[qHZ,qA1,qAU,q8F,qQn,q9i,qEM,q7b,q0y,q3Y]),(56,[q65,q3c,q9C,q1g,q8x,qAs]),(16,[qBR,q1S,qAu,q5Y,q2c,q1T,q43,q4F,qFl,qAf,qFm,q0W])])),
(0x7e7fe9fbf7effefcf2fdfbf7fe7c3f7efdfbf7efdfbffdf3dbf7efff7df7e9fbf7ff7e7af2fdfbff9efcf8,(m3Z,[(48,[q5h,qFg]),(40,[qFr,qLy,q2I,q8A]),(32,[qC0,qHb,qUf,qCi]),(16,[qAu,q2s,qFy,q34,qAf,qFm,q0X,q0o,q0W]),(56,[q3c,q9C,q1g,q8x,qAs]),(24,[qDG,q51,qHZ,q8e,qAU,q8F,q7b,q3Y,q05,q04])])),
(0x3ffde9fbf7effefcf0fdfbf7fe7c3f7efdfbf7efdfbffdf3dbf7efff7df7e9fbf7ff7e7af2fdfbff9efcf8,(m3a,[(48,[qAp,q0e,qIF]),(40,[q5U,qQj,qQk,qFD,q8A,qK5,q2P,q4Y]),(32,[qC0,qAN,q6a,qUg,q1w]),(24,[qDG,qHZ,q8e,qAU,q8F,q3X,q7b,qCA,q3Y,q2z,q05,q04]),(16,[qAu,q7Q,qA6,q2s,qFy,qAf,qFm,q0X,q0o,q1M,q0W]),(56,[q5w,q3c,qUh,q1S,q9C,qJE,q6z,q2i,q8i,q2k])])),
(0x7efbe5fbf7efdffcf0fdfbf7febcbf7efdfbf7efdfbffdf3dbf7efff7df7e9fbf7ff7e7af2fdfbff9efcf8,(m3Y,[(48,[q5h,qFg]),(40,[qFr,qLx,q2I,q8E]),(32,[qHa,qC0,qUi,qCk]),(16,[qAv,q34,q2s,qFz,qAg,qFk,q0b,q0m,q0a]),(56,[q3d,q9E,q1p,q8w,qAt]),(24,[q51,qDH,qHY,q8f,qAV,q8l,q7a,q3Z,q07,q06])])),
(0x3ffbe5fbf7efff7cf0fdfbf7febc3f7efdfbf7efdfbffdf3dbf7efff7df7e9fbf7ff7e7af2fdfbff9efcf8,(m3a,[(48,[qAo,q0h,qIG]),(40,[q5j,qQl,qQm,qFC,q8E,qK4,q2Q,q3T]),(32,[qC0,qAO,q67,qUj,q20]),(24,[qDH,qHY,q8f,qAV,q8l,q3Q,q7a,qC9,q3Z,q2y,q07,q06]),(16,[qAv,q7P,qA5,q2s,qFz,qAg,qFk,q0b,q0m,q1E,q0a]),(56,[q5y,q3d,qUk,q1S,q9E,qM5,q6z,q2i,q8i,q2l])])),
(0x7efbedfbf7effe7a7efdfbf7fe5ff87efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7a7efdfbff7e5ff8,v0R),
(0x7ef9edfbf7effefa7efdfbf7fe5ff87efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7a7efdfbff7e5ff8,v0v),
(0x7efbe5fbf7effe7a7efdfbf7fedff87efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7a7efdfbff7e5ff8,v0w),
(0x7ef9e5fbf7effefa7efdfbf7fedff87efdfbf7efdfbffdf7dbf7efff3ff9e5fbf7ff7e7a7efdfbff7e5ff8,v0S),
(0x7efbe9fbf7effe7b7efdfbf7fe5ff87efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7b7efdfbff5e5ff8,v0R),
(0x7ef9e9fbf7effefb7efdfbf7fe5ff87efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7b7efdfbff5e5ff8,v0v),
(0x7efbe5fbf7effe7b7efdfbf7fe9ff87efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7b7efdfbff5e5ff8,v0w),
(0x7ef9e5fbf7effefb7efdfbf7fe9ff87efdfbf7efdfbffdf7d3f7efff3ff9e5fbf7ff7e7b7efdfbff5e5ff8,v0S),
(0x7efbedfbf7effe797efdfbf7fe9ff87efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e797efdfbff7e9ff8,v0R),
(0x7ef9edfbf7effef97efdfbf7fe9ff87efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e797efdfbff7e9ff8,v0v),
(0x7efbe9fbf7effe797efdfbf7fedff87efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e797efdfbff7e9ff8,v0w),
(0x7ef9e9fbf7effef97efdfbf7fedff87efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e797efdfbff7e9ff8,v0S),
(0x7df9e9fbf7effdfa7efdfbf7effcf87efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e3ff2fdfbff7ebcf8,v20),
(0x7df6fdfbf7effe7af2fdfbf7fe9ff87efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e3ff2fdfbff7ebcf8,v21),
(0x7df9edfbf7effdfa7efdfbf7fe5ff87efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e3ff2fdfbff7ebcf8,(m3b,[(40,[qGF,qGD,q1H,q6h]),(32,[qCm,qCo,q1G,q6i]),(16,[qGt,qBO,q6n,q6o,q98]),(24,[qP2,qGq,qBN,qF5,qF6,q9y]),(56,[q0L,q9S,q1x,q1o,q0v,q14]),(48,[q0K,q9T,q26,q1v,q13,q0u])])),
(0x3ffbedfbf7effe79f0fdfbf7febc3f7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e3ff2fdfbff7ebcf8,v22),
(0x3ff9e9fbf7effef9f0fdfbf7fefc3f7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e3ff2fdfbff7ebcf8,v23),
(0x7df7e5fbf7effe7a7efdfbf7fedff87efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e3ff2fdfbff7ebcf8,(m3b,[(40,[qGE,qGB,q1H,q6h]),(32,[qCl,qCn,q1G,q6i]),(16,[qGr,qBM,q6n,q6o,q97]),(24,[qP3,qGm,qBL,qF5,qF6,q9z]),(56,[q0L,q9S,q1x,q1o,q0v,q14]),(48,[q0K,q9T,q26,q1v,q13,q0u])])),
(0x7e7fedfbf7effe7af2fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff7df9e9fbf7ff7e7af2fdfbff9ebcf8,v00),
(0x3ffdedfbf7effe7af0fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff7df9e9fbf7ff7e7af2fdfbff9ebcf8,v00),
(0x7ef9edfbf7effdf97efdfbf7fe9ff87efdfbf7efdfbffdf7dbf7efff7df9e9fbf7ff7e7af2fdfbff9ebcf8,v00),
(0x7ef7e9fbf7effe797efdfbf7fedff87efdfbf7efdfbffdf7dbf7efff7df9e9fbf7ff7e7af2fdfbff9ebcf8,v00),
(0x7ef9e5fbf7efdffaf0fdfbf7fefcbf7efdfbf7efdfbffdf7dbf7efff7df9e9fbf7ff7e7af2fdfbff9ebcf8,v00),
(0x3ff9e5fbf7efff7af0fdfbf7fefc3f7efdfbf7efdfbffdf7dbf7efff7df9e9fbf7ff7e7af2fdfbff9ebcf8,v00),
(0x7e7fedfbf7effe7af2fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e3ff2fdfbff7ebcf8,v24),
(0x3ffdedfbf7effe7af0fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e3ff2fdfbff7ebcf8,v25),
(0x7ef9edfbf7effdf97efdfbf7fe9ff87efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e3ff2fdfbff7ebcf8,(m3c,[(40,[q8G,q5J,q5V,q1Q]),(32,[q6Y,q3e,q5T,q1R]),(24,[q9F,qBN,q5v,q5K,q98]),(16,[qUl,q9G,qBO,q9V,q8H,q9y]),(56,[q0U,q0z,q3j,q3t,q09,q0v]),(48,[q0V,q11,q40,q4B,q08,q0u])])),
(0x7ef7e9fbf7effe797efdfbf7fedff87efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e3ff2fdfbff7ebcf8,(m3c,[(40,[q9U,q63,q5V,q1Q]),(32,[q71,q4A,q5T,q1R]),(24,[qAZ,qBL,q5v,q5K,q97]),(16,[qUm,qAY,qBM,q9V,q8H,q9z]),(56,[q0U,q0z,q3j,q3t,q09,q0v]),(48,[q0V,q11,q40,q4B,q08,q0u])])),
(0x7ef9e5fbf7efdffaf0fdfbf7fefcbf7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e3ff2fdfbff7ebcf8,v26),
(0x3ff9e5fbf7efff7af0fdfbf7fefc3f7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e3ff2fdfbff7ebcf8,v27),
(0x7e7fedfbf7effe7af2fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff7df9e9fbf7ff7e7af2fdfbff7ebcf8,v00),
(0x3ffdedfbf7effe7af0fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff7df9e9fbf7ff7e7af2fdfbff7ebcf8,v00),
(0x7ef9edfbf7effdf97efdfbf7fe9ff87efdfbf7efdfbffdf7e3f7efff7df9e9fbf7ff7e7af2fdfbff7ebcf8,v00),
(0x7ef7e9fbf7effe797efdfbf7fedff87efdfbf7efdfbffdf7e3f7efff7df9e9fbf7ff7e7af2fdfbff7ebcf8,v00),
(0x7ef9e5fbf7efdffaf0fdfbf7fefcbf7efdfbf7efdfbffdf7e3f7efff7df9e9fbf7ff7e7af2fdfbff7ebcf8,v00),
(0x3ff9e5fbf7efff7af0fdfbf7fefc3f7efdfbf7efdfbffdf7e3f7efff7df9e9fbf7ff7e7af2fdfbff7ebcf8,v00),
(0x7d7fedfbf7effe7af2fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff3ff9e9fbf7ff7e7bf2fdfbff9ebcf8,v2E),
(0x3ffbedfbf7effe7af0fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff3ff9e9fbf7ff7e7bf2fdfbff9ebcf8,v2F),
(0x7df9edfbf7effdf97efdfbf7fe9ff87efdfbf7efdfbffdf7e3f7efff3ff9e9fbf7ff7e7bf2fdfbff9ebcf8,(m3d,[(32,[q5T,q6i]),(56,[q9S,q0v,q14]),(40,[qFW,q5V,q6h]),(48,[qQo,q9T,q0u,q13]),(24,[q6F,q6G,q6n,q46]),(16,[q5v,q5K,q3r,q3s,q47])])),
(0x7df7e9fbf7effe797efdfbf7fedff87efdfbf7efdfbffdf7e3f7efff3ff9e9fbf7ff7e7bf2fdfbff9ebcf8,(m3d,[(32,[q5T,q6i]),(56,[q9S,q0v,q14]),(40,[qFW,q5V,q6h]),(48,[qQo,q9T,q0u,q13]),(24,[q6F,q6G,q6o,q48]),(16,[q5v,q5K,q3r,q3s,q49])])),
(0x7df9e5fbf7efdffaf0fdfbf7fefcbf7efdfbf7efdfbffdf7e3f7efff3ff9e9fbf7ff7e7bf2fdfbff9ebcf8,v2G),
(0x3ff9e5fbf7effefaf0fdfbf7fefc3f7efdfbf7efdfbffdf7e3f7efff3ff9e9fbf7ff7e7bf2fdfbff9ebcf8,v2H),
(0x7efbe9fbf7effdbff0fdfbf7febcbf7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e3ff2fdfbff7ebcf8,v28),
(0x7ef7e9fbf7effebff2fdfbf7febc3f7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e3ff2fdfbff7ebcf8,v29),
(0x7e7fe9fbf7effefbf2fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e3ff2fdfbff7ebcf8,v2A),
(0x3ffde9fbf7effefbf0fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e3ff2fdfbff7ebcf8,v2B),
(0x7efbe5fbf7efdffbf0fdfbf7febcbf7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e3ff2fdfbff7ebcf8,v2C),
(0x3ffbe5fbf7efff7bf0fdfbf7febc3f7efdfbf7efdfbffdf7dbf7efff3ff9e9fbf7ff7e3ff2fdfbff7ebcf8,v2D),
(0x7df9e9fbf7effdbff0fdfbf7febcbf7efdfbf7efdfbffdf7e3f7efff3ff9edfbf7ff7e7af2fdfbff9efcf8,(m3e,[(32,[q2M,q1M]),(56,[q9S,q2n,q1E]),(40,[q68,q2N,q1N]),(48,[qDb,q9T,q1p,q1F]),(24,[q6F,q0w,q6n,q46]),(16,[q5v,q3i,q3r,q0k,q47])])),
(0x7df7e9fbf7effe3ff2fdfbf7febc3f7efdfbf7efdfbffdf7e3f7efff3ff9edfbf7ff7e7af2fdfbff9efcf8,(m3e,[(32,[q2A,q1E]),(56,[q9S,q2R,q1M]),(40,[q6b,q2E,q1F]),(48,[qDa,q9T,q1g,q1N]),(24,[q0x,q6G,q6o,q48]),(16,[q3l,q5K,q0l,q3s,q49])])),
(0x7d7fe9fbf7effe7bf2fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff3ff9edfbf7ff7e7af2fdfbff9efcf8,v2E),
(0x3ffbe9fbf7effe7bf0fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff3ff9edfbf7ff7e7af2fdfbff9efcf8,v2F),
(0x7df9e5fbf7efdffbf0fdfbf7febcbf7efdfbf7efdfbffdf7e3f7efff3ff9edfbf7ff7e7af2fdfbff9efcf8,v2G),
(0x3ff9e5fbf7effefbf0fdfbf7febc3f7efdfbf7efdfbffdf7e3f7efff3ff9edfbf7ff7e7af2fdfbff9efcf8,v2H),
(0x7e7fedfbf7effe7af2fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff7df7e9fbf7ff7e7af2fdfbff7ebcf8,v00),
(0x3ffdedfbf7effe7af0fdfbf7fe7c3f7efdfbf7efdfbffdf7e3f7efff7df7e9fbf7ff7e7af2fdfbff7ebcf8,v00),
(0x7ef9edfbf7effdf97efdfbf7fe9ff87efdfbf7efdfbffdf7e3f7efff7df7e9fbf7ff7e7af2fdfbff7ebcf8,v00),
(0x7ef7e9fbf7effe797efdfbf7fedff87efdfbf7efdfbffdf7e3f7efff7df7e9fbf7ff7e7af2fdfbff7ebcf8,v00),
(0x7ef9e5fbf7efdffaf0fdfbf7fefcbf7efdfbf7efdfbffdf7e3f7efff7df7e9fbf7ff7e7af2fdfbff7ebcf8,v00),
(0x3ff9e5fbf7efff7af0fdfbf7fefc3f7efdfbf7efdfbffdf7e3f7efff7df7e9fbf7ff7e7af2fdfbff7ebcf8,v00),
(0x7e7fedfbf7effe7af2fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff7df9e9fbf7ff7dfaf2fdfbff9ebcf8,v00),
(0x3ffdedfbf7effe7af0fdfbf7fe7c3f7efdfbf7efdfbffdf7dbf7efff7df9e9fbf7ff7dfaf2fdfbff9ebcf8,v00),
(0x7ef9edfbf7effdf97efdfbf7fe9ff87efdfbf7efdfbffdf7dbf7efff7df9e9fbf7ff7dfaf2fdfbff9ebcf8,v00),
(0x7ef7e9fbf7effe797efdfbf7fedff87efdfbf7efdfbffdf7dbf7efff7df9e9fbf7ff7dfaf2fdfbff9ebcf8,v00),
(0x7ef9e5fbf7efdffaf0fdfbf7fefcbf7efdfbf7efdfbffdf7dbf7efff7df9e9fbf7ff7dfaf2fdfbff9ebcf8,v00),
(0x3ff9e5fbf7efff7af0fdfbf7fefc3f7efdfbf7efdfbffdf7dbf7efff7df9e9fbf7ff7dfaf2fdfbff9ebcf8,v00)
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3129 : List Nat := [0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x10eca000105556299,0x10eca000105556299,0x10eca000105556299,0x10eca000105556299,0x10eca000105556299,0x10eca000105556299,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3129 : verify sample3129 cert3129 = true := by decide +kernel
end DiffWalk.Pruned
namespace DiffWalk.Cat
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3107 : List Nat := [0xd6e3198804f5b8c4226c1d54999ac02b5526a886c192e7734402a4b9dcc8481,0xb763198804edd8c4226c1936559ac02a4d95a886c1b5c9b34402ad726cc8481,0xd6e3198804f5b8c4226c1d54999ac02b5526a886c1b1d9b34402ac766cc8481,0xb363598804ecd8d4226c1d54999ac02b5526a886c1b1d9b34402ac766cc8481,0xb763198804edd8c4226c1936559ac02a4d95a886c191dbb34402a476ecc8481,0xd4cb998804f532e4226c1936559ac02a4d95a886c191dbb34402a476ecc8481,0xd6e3216804f5b8c41a8c1d547a1ac02b551ea888c1b257b34402ac95ecc8481,0xb363616804ecd8d41a8c1d547a1ac02b551ea888c1b257b34402ac95ecc8481,0xdad3216804f6b4c41a8c1d9c561ac02b6715a888c192d7b34402a4b5ecc8481,0xdad3216804f6b4c41a8c1d94761ac02b651da888c172d9b344029cb66cc8481,0xb763216804edd8c41a8c1736561ac029cd95a888c1725bb344029c96ecc8481,0xd4cba16804f532e41a8c1736561ac029cd95a888c1725bb344029c96ecc8481,0xda532a4406f694c62b481d94761ac02b651da888c192e7734402a4b9dcc8481,0xda532a4406f694c62b481d9c561ac02b6715a888c1b5c9b34402ad726cc8481,0xda532a4406f694c62b481d9c561ac02b6715a888c1b257b34402ac95ecc8481,0x93636a4406e4d8d62b481d547a1ac02b551ea888c192d7b34402a4b5ecc8481,0xd4c9aa4406f532662b481736561ac029cd95a888c172d9b344029cb66cc8481,0xda532a4406f694c62b481d94761ac02b651da888c1725bb344029c96ecc8481,0xd6e1188894f5b846118cad547a1ac02b551ea888c1b257b34402ac95ecc8481,0xb361588894ecd856118cad547a1ac02b551ea888c1b257b34402ac95ecc8481,0xdad1188894f6b446118cad9c561ac02b6715a888c192d7b34402a4b5ecc8481,0xdad1188894f6b446118cad94761ac02b651da888c172d9b344029cb66cc8481,0xb761188894edd846118ca736561ac029cd95a888c1725bb344029c96ecc8481,0xd44b988894f512e6118ca736561ac029cd95a888c1725bb344029c96ecc8481,0xd6e1212126f5b846118cad547a1ac02b551ea888c1b257b34402ac95ecc8481,0xb361612126ecd856118cad547a1ac02b551ea888c1b257b34402ac95ecc8481,0xdad1212126f6b446118cad9c561ac02b6715a888c192d7b34402a4b5ecc8481,0xdad1212126f6b446118cad94761ac02b651da888c172d9b344029cb66cc8481,0xb761212126edd846118ca736561ac029cd95a888c1725bb344029c96ecc8481,0xd44ba12126f512e6118ca736561ac029cd95a888c1725bb344029c96ecc8481,0xd6e1212126f5b8442225bd547a1ac02b551ea888c1b257b34402ac95ecc8481,0xb361612126ecd8542225bd547a1ac02b551ea888c1b257b34402ac95ecc8481,0xdad1212126f6b4442225bd9c561ac02b6715a888c192d7b34402a4b5ecc8481,0xdad1212126f6b4442225bd94761ac02b651da888c172d9b344029cb66cc8481,0xb761212126edd8442225b736561ac029cd95a888c1725bb344029c96ecc8481,0xd44ba12126f512e42225b736561ac029cd95a888c1725bb344029c96ecc8481,0xd6e1212126f5b846118cad4c9aa4406f532662b48192e7734402a4b9dcc8481,0xb761212126edd846118ca93636a4406e4d8d62b481b5c9b34402ad726cc8481,0xd6e1212126f5b846118cad4c9aa4406f532662b481b1d9b34402ac766cc8481,0xb361612126ecd856118cad4c9aa4406f532662b481b1d9b34402ac766cc8481,0xb761212126edd846118ca93636a4406e4d8d62b48191dbb34402a476ecc8481,0xd44ba12126f512e6118ca93636a4406e4d8d62b48191dbb34402a476ecc8481,0xdad1212126f6b446118cad94361a806f650d62a8c192d7b34402a4b5ecc8481,0xdad1212126f6b446118cad8c561a806f631562a8c192d7b34402a4b5ecc8481,0xdad1212126f6b446118cad94361a806f650d62a8c172d9b344029cb66cc8481,0xdad1212126f6b446118cad8c561a806f631562a8c172d9b344029cb66cc8481,0xd9d1292128f6744811acad943696808f650d81aac1b1d9b34402ac766cc8481,0xd9d1292128f6744811acad8c5696808f631581aac1b1d9b34402ac766cc8481,0xd9d1292128f6744811acad943696808f650d81aac191dbb34402a476ecc8481,0xd9d1292128f6744811acad8c5696808f631581aac191dbb34402a476ecc8481,0xda51292126f6944611acad943698806f650d622ac1b257b34402ac95ecc8481,0xda51292126f6944611acad8c5698806f6315622ac1b257b34402ac95ecc8481,0xda51292126f6944611acad943698806f650d622ac1725bb344029c96ecc8481,0xda51292126f6944611acad8c5698806f6315622ac1725bb344029c96ecc8481,0xd6e1212126f5b8442225bd6e1106632b551e86b00ad547aa22306c95ecc8481,0xb361612126ecd8542225bb361506632b551e86b00ad547aa22306c95ecc8481,0xdad1212126f6b4442225bdad1106632b671586b00ad9c56a223064b5ecc8481,0xdad1212126f6b4442225bdad1106632b651d86b00ad9476a22305cb66cc8481,0xb761212126edd8442225bb7611066329cd9586b00a73656a22305c96ecc8481,0xd44ba12126f512e42225bd44b9066329cd9586b00a73656a22305c96ecc8481,0xd6e12121a4f5b84622253d6e1184632b551e86b00ad547aa22306c95ecd100a,0xb3616121a4ecd85622253b361584632b551e86b00ad547aa22306c95ecd100a,0xdad12121a4f6b44622253dad1184632b671586b00ad9c56a223064b5ecd100a,0xdad12121a4f6b44622253dad1184632b651d86b00ad9476a22305cb66cd100a,0xb7612121a4edd84622253b7611846329cd9586b00a73656a22305c96ecd100a,0xd44ba121a4f512e622253d44b9846329cd9586b00a73656a22305c96ecd100a,0xd6632a6404f598c42b681d547a1ac02b551ea888c1b265736402ac995cc8681,0xda532a6404f694c42b681d9c561ac02b6715a888c192e5736402a4b95cc8681,0xda532a6404f694c42b681d94761ac02b651da888c1b549b36402ad526cc8681,0x97632a6404e5d8c42b681736561ac029cd95a888c1954bb36402a552ecc8681,0x93636a6404e4d8d42b681d5c5a1ac02b5716a888c192d5b36402a4b56cc8681,0xd4c9aa6404f532642b681536761ac0294d9da888c152d9b3640294b66cc8681,0xd6e1108896f5b844198cad547a1ac02b551ea888c192e5736402a4b95cc8681,0xb761108896edd844198ca736561ac029cd95a888c1b549b36402ad526cc8681,0xd6e1108896f5b844198cad5c5a1ac02b5716a888c1b255b36402ac956cc8681,0xb361508896ecd854198cad5c5a1ac02b5716a888c1b255b36402ac956cc8681]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3108 : List Nat := [0xb761108896edd844198ca536761ac0294d9da888c1525bb364029496ecc8681,0xd44b908896f512e4198ca536761ac0294d9da888c1525bb364029496ecc8681,0xd6e12121a4f5b844198cad547a1ac02b551ea888c192e5736402a4b95cc8681,0xb7612121a4edd844198ca736561ac029cd95a888c1b549b36402ad526cc8681,0xd6e12121a4f5b844198cad5c5a1ac02b5716a888c1b255b36402ac956cc8681,0xb3616121a4ecd854198cad5c5a1ac02b5716a888c1b255b36402ac956cc8681,0xb7612121a4edd844198ca536761ac0294d9da888c1525bb364029496ecc8681,0xd44ba121a4f512e4198ca536761ac0294d9da888c1525bb364029496ecc8681,0xd6e12121a4f5b84622253d547a1ac02b551ea888c192e5736402a4b95cc8681,0xb7612121a4edd84622253736561ac029cd95a888c1b549b36402ad526cc8681,0xd6e12121a4f5b84622253d5c5a1ac02b5716a888c1b255b36402ac956cc8681,0xb3616121a4ecd85622253d5c5a1ac02b5716a888c1b255b36402ac956cc8681,0xb7612121a4edd84622253536761ac0294d9da888c1525bb364029496ecc8681,0xd44ba121a4f512e622253536761ac0294d9da888c1525bb364029496ecc8681,0xd6612a2116f598462b44ad547a1ac02b551ea888c1b265736402ac995cc8681,0xda512a2116f694462b44ad9c561ac02b6715a888c192e5736402a4b95cc8681,0xda512a2116f694462b44ad94761ac02b651da888c1b549b36402ad526cc8681,0x97612a2116e5d8462b44a736561ac029cd95a888c1954bb36402a552ecc8681,0x93616a2116e4d8562b44ad5c5a1ac02b5716a888c192d5b36402a4b56cc8681,0xd449aa2116f512662b44a536761ac0294d9da888c152d9b3640294b66cc8681,0xd6e12121a4f5b844198cad4c9aa6404f532642b68192e5736402a4b95cc8681,0xb7612121a4edd844198ca93636a6404e4d8d42b681b549b36402ad526cc8681,0xd6e12121a4f5b844198cad4c9aa6404f532642b681b159b36402ac566cc8681,0xb3616121a4ecd854198cad4c9aa6404f532642b681b159b36402ac566cc8681,0xb7612121a4edd844198ca93636a6404e4d8d42b681915bb36402a456ecc8681,0xd44ba121a4f512e4198ca93636a6404e4d8d42b681915bb36402a456ecc8681,0xd6e12121a4f5b844198cad4c7a1a804f531e42a8c192e5736402a4b95cc8681,0xb7612121a4edd844198ca736361a804dcd8d42a8c1b549b36402ad526cc8681,0xdad12121a4f6b444198cad9c361a804f670d42a8c192d5b36402a4b56cc8681,0xdad12121a4f6b444198cad8c761a804f631d42a8c152d9b3640294b66cc8681,0xd6612921a4f5984419acad4c7a98804f531e422ac1b265736402ac995cc8681,0x97612921a4e5d84419aca7363698804dcd8d422ac1954bb36402a552ecc8681,0xda512921a4f6944419acad9c3698804f670d422ac1b255b36402ac956cc8681,0xda512921a4f6944419acad8c7698804f631d422ac1525bb364029496ecc8681,0xd9d12a2118f674482b44ad8c56a6408f631582b681b265736402ac995cc8681,0xd9d12a2118f674482b44ad8c56a6408f631582b68192e5736402a4b95cc8681,0xd9d12a2118f674482b44ad9436a6408f650d82b681b549b36402ad526cc8681,0xd9d12a2118f674482b44ad9436a6408f650d82b681954bb36402a552ecc8681,0xd6e12121a4f5b84622253d6e1184632b551e86b00ad547aa223064b95cc8681,0xb7612121a4edd84622253b7611846329cd9586b00a73656a22306d526cc8681,0xd6e12121a4f5b84622253d6e1184632b571686b00ad5c5aa22306c956cc8681,0xb3616121a4ecd85622253b361584632b571686b00ad5c5aa22306c956cc8681,0xb7612121a4edd84622253b76118463294d9d86b00a53676a22305496ecc8681,0xd44ba121a4f512e622253d44b98463294d9d86b00a53676a22305496ecc8681,0xd6e1108896f5b846488d2d4c9aa4406f532666b012d4c990ada064b95cc8681,0xb761108896edd846488d293636a4406e4d8d66b012936350ada06d526cc8681,0xd6e1108896f5b846488d2d4c9aa4406f532666b012d4c990ada06c566cc8681,0xb361508896ecd856488d2d4c9aa4406f532666b012d4c990ada06c566cc8681,0xb761108896edd846488d293636a4406e4d8d66b012936350ada06456ecc8681,0xd44b908896f512e6488d293636a4406e4d8d66b012936350ada06456ecc8681,0xd6e1212126f5b8442225bd6e1106632b551e86b00ad547aa223064b95cd900a,0xb761212126edd8442225bb7611066329cd9586b00a73656a22306d526cd900a,0xd6e1212126f5b8442225bd6e1106632b571686b00ad5c5aa22306c956cd900a,0xb361612126ecd8542225bb361506632b571686b00ad5c5aa22306c956cd900a,0xb761212126edd8442225bb76110663294d9d86b00a53676a22305496ecd900a,0xd44ba12126f512e42225bd44b90663294d9d86b00a53676a22305496ecd900a,0xd6e1188894f5b848506cad4c9aa6404f5326a906c1d4c998ad2064b95cd900a,0xb761188894edd848506ca93636a6404e4d8da906c1936358ad206d526cd900a,0xd6e1188894f5b848506cad4c9aa6404f5326a906c1d4c998ad206c566cd900a,0xb361588894ecd858506cad4c9aa6404f5326a906c1d4c998ad206c566cd900a,0xb761188894edd848506ca93636a6404e4d8da906c1936358ad206456ecd900a,0xd44b988894f512e8506ca93636a6404e4d8da906c1936358ad206456ecd900a,0xd9d1298884f6744a508cad9d120ad12b631582b681b4c9b341a05cb95ce2201,0xd9d1298884f6744a508cad9d120ad12b650d82b68192e37341a06d51ece2201,0xd9d1298884f6744a508cad9d120ad12b650d82b681b2637341a06c756ce2201,0xd9d1298884f6744a508cad9d120ad12b631582b68194cbb341a05476ece2201,0xd9d12a2118f6744848ad2d9d1108ab276315a99023b4c9b364049cb95ce2009,0xd9d12a2118f6744848ad2d9d1108ab27650da9902392e3736404ad51ece2009,0xd9d12a2118f6744848ad2d9d1108ab27650da99023b263736404ac756ce2009,0xd9d12a2118f6744848ad2d9d1108ab276315a9902394cbb364049476ece2009,0xda512a2194f694442b64ad8c76a8404f631d42b88152e773840294b9dcc8881,0xda512a2194f694442b64ad9c36a8404f670d42b881b5c5b38402ad716cc8881,0xd6612a2194f598442b64ad4c7aa8404f531e42b881b157b38402ac55ecc8881,0x97612a2194e5d8442b64a73636a8404dcd8d42b881715bb384029c56ecc8881,0xda512a2116f694462b44ad8c56a8406f631562b88172e57384029cb95cc8881,0xda512a2116f694462b44ad9436a8406f650d62b881b547b38402ad51ecc8881,0xd6612a2116f598462b44ad4c5aa8406f531662b881b1d5b38402ac756cc8881,0x97612a2116e5d8462b44a53636a8406d4d8d62b88151dbb384029476ecc8881,0xd9d12a2118e5b84cc845ad8c56a6408f631586b01ad8c558ae205cb95cc8881,0xd9d12a2118ed984cc845ad9436a6408f650d86b01ad94358ae206d51ecc8881,0xda5118a894f631d86a013b4c9b26404ed32663348152e761cc0294b9dc888c1,0xda5118a894f670d86a01392e3726404e4b8d633481b5c5a1cc02ad716c888c1,0xd66118a894f531e86a013b263726404ec98d633481b157a1cc02ac55ec888c1,0x976118a894dcd8d86a01394cbb26404e532e633481715ba1cc029c56ec888c1,0xda5118a894f631562a8c1b4c9b26404ed32663348172e561cc029cb95c888c1,0xda5118a894f650d62a8c192e3726404e4b8d633481b547a1cc02ad51ec888c1,0xd66118a894f531662a8c1b263726404ec98d633481b1d5a1cc02ac756c888c1,0x976118a894d4d8d62a8c194cbb26404e532e63348151dba1cc029476ec888c1,0xd8c561a806f631562a8c1b4c9b24406ed32663348172e561cc029cb95c888c1,0xd94361a806f650d62a8c192e3724406e4b8d633481b547a1cc02ad51ec888c1,0xd94361a806f650d62a8c1b263724406ec98d633481b1d5a1cc02ac756c888c1,0xd4c5a1a806f531662a8c1b263724406ec98d633481b1d5a1cc02ac756c888c1,0xd8c561a806f631562a8c194cbb24406e532e63348151dba1cc029476ec888c1,0x536361a806d4d8d62a8c194cbb24406e532e63348151dba1cc029476ec888c1,0xd9d321a804f674c42a8c196e3326404e5b8c43368172e561cc029cb95c888c1]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3109 : List Nat := [0xd8c761a804f631d42a8c1b4c9b26404ed32643368152e761cc0294b9dc888c1,0xd9c361a804f670d42a8c192e3726404e4b8d433681b5c5a1cc02ad716c888c1,0xd9d321a804f674c42a8c1b663326404ed98c433681b547a1cc02ad51ec888c1,0xd4c7a1a804f531e42a8c1b263726404ec98d433681b157a1cc02ac55ec888c1,0x736361a804dcd8d42a8c194cbb26404e532e433681715ba1cc029c56ec888c1,0xda5110a896f631d42a8c1b4c9b24406ed32643368152e761cc0294b9dc888c1,0xda5110a896f670d42a8c192e3724406e4b8d433681b5c5a1cc02ad716c888c1,0xd66110a896f531e42a8c1b263724406ec98d433681b157a1cc02ac55ec888c1,0x976110a896dcd8d42a8c194cbb24406e532e433681715ba1cc029c56ec888c1,0xda5110a896f631586a01bb4c9b24406ed32643368172e561cc029cb95c888c1,0xda5110a896f650d86a01b92e3724406e4b8d433681b547a1cc02ad51ec888c1,0xd66110a896f531686a01bb263724406ec98d433681b1d5a1cc02ac756c888c1,0x976110a896d4d8d86a01b94cbb24406e532e43368151dba1cc029476ec888c1,0xd6e12121a4f5b844198cad4c7a1a804f531e42a8c172e561cc029cb95c888c1,0xb7612121a4edd844198ca736361a804dcd8d42a8c1b547a1cc02ad51ec888c1,0xd6e12121a4f5b844198cad4c7a1a804f531e42a8c1b157a1cc02ac55ec888c1,0xb3616121a4ecd854198cad4c7a1a804f531e42a8c1b157a1cc02ac55ec888c1,0xb7612121a4edd844198ca736361a804dcd8d42a8c1715ba1cc029c56ec888c1,0xd44ba121a4f512e4198ca736361a804dcd8d42a8c1715ba1cc029c56ec888c1,0x96e1322194e5b8443364ad8c761a804f631d42a8c152e761cc0294b9dc888c1,0xb661322194ed98443364ad9c361a804f670d42a8c1b5c5a1cc02ad716c888c1,0xb261722194ec98543364ad4c7a1a804f531e42a8c1b157a1cc02ac55ec888c1,0x944bb22194e512e43364a736361a804dcd8d42a8c1715ba1cc029c56ec888c1,0xd6e1212126f5b846118cad4c5a1a806f531662a8c1b1d5a1cc02ac756c888c1,0xb361612126ecd856118cad4c5a1a806f531662a8c1b1d5a1cc02ac756c888c1,0xdad1212126f6b446118cad94361a806f650d62a8c172d5a1cc029cb56c888c1,0xdad1212126f6b446118cad8c561a806f631562a8c152d7a1cc0294b5ec888c1,0xb761212126edd846118ca536361a806d4d8d62a8c151dba1cc029476ec888c1,0xd44ba12126f512e6118ca536361a806d4d8d62a8c151dba1cc029476ec888c1,0x96e1322116e5b8463344ad8c561a806f631562a8c172e561cc029cb95c888c1,0xb661322116ed98463344ad94361a806f650d62a8c1b547a1cc02ad51ec888c1,0xb261722116ec98563344ad4c5a1a806f531662a8c1b1d5a1cc02ac756c888c1,0x944bb22116e512e63344a536361a806d4d8d62a8c151dba1cc029476ec888c1,0xda5110a896f631d42a8c1b4c9b24406ed326673012b4c990cda054b9dc888c1,0xda5110a896f670d42a8c192e3724406e4b8d67301292e350cda06d716c888c1,0xd66110a896f531e42a8c1b263724406ec98d673012b26350cda06c55ec888c1,0x976110a896dcd8d42a8c194cbb24406e532e67301294cb90cda05c56ec888c1,0xd9d1292234b674482b252d8c5698806f631582b681b4c9b24406dcb95c888c1,0xd9d1292234b674482b252d943698806f650d82b68192e3724406ed51ec888c1,0xd9d1292234b674482b252d943698806f650d82b681b263724406ec756c888c1,0xd9d1292234b674482b252d8c5698806f631582b68194cbb24406d476ec888c1,0xd9d120ad12a5b84cd844ad8c56a8406f6315a988c1d8c560ada05cb95ce100a,0xd9d120ad12ad984cd844ad9436a8406f650da988c1d94360ada06d51ece100a,0xda5118a894f631d86a013b4c9b26404ed326c906c1b4c998cd2054b9d87300a,0xda5118a894f670d86a01392e3726404e4b8dc906c192e358cd206d71687300a,0xd66118a894f531e86a013b263726404ec98dc906c1b26358cd206c55e87300a,0x976118a894dcd8d86a01394cbb26404e532ec906c194cb98cd205c56e87300a,0xd9d12a4098f6744850acad8c56a6408f6315622ac1b4c998cd205cb9587300a,0xd9d12a4098f6744850acad9436a6408f650d622ac192e358cd206d51e87300a,0xd9d12a4098f6744850acad9436a6408f650d622ac1b26358cd206c75687300a,0xd9d12a4098f6744850acad8c56a6408f6315622ac194cb98cd205476e87300a]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3110 : List Nat := [0xd6e12121a4f5b84622253d6e1184632b531686b68072e37246301c956cab240,0xb7612121a4edd84622253b76118463294d8d86b680b4c7b246301495ecab240,0xd6e1212126f5b8442225bd6e1106632b5316a998c072e361cd201c956ab3240,0xb761212126edd8442225bb76110663294d8da998c0b4c7a1cd201495eab3240,0xd8c1694226f630582a45bd8c16066b4a4b85cd9212b4c7b342206455ecea201,0xd843694226f610d82a45bd8436066b4ad126cd921272e37342205c566cea201,0xd8c16941a8f630562a463d8c15886b4a4b85cd0689b4c7b38404a455ecea009,0xd8436941a8f610d62a463d8435886b4ad126cd068972e37384049c566cea009,0xd9d1294232b674482b44ab661326484f631582b681b4c7b242305c995cab201,0xd9d1294232b674482b44a96e1326484f650d82b68172e37242306551ecab201,0xd9d1298884f674482b44ab661326484f631582b681b4c7b242305c995cab201,0xd9d1298884f674482b44a96e1326484f650d82b68172e37242306551ecab201,0xd9d1298884f6744a508cab661326484f631582b681b4c7b242305c995cab201,0xd9d1298884f6744a508ca96e1326484f650d82b68172e37242306551ecab201,0xd9d1298884f6744a508cad9d120ad12b631582b681b4c7b242305c995cab201,0xd9d1298884f6744a508cad9d120ad12b650d82b68172e37242306551ecab201,0xd9d1298884f6744a508cad9d120ad12ad984c99213b4c7b242305c995cab201,0xd9d1298884f6744a508cad9d120ad12a5b84c9921372e37242306551ecab201,0xd9d1298884f6744a508cad9d120ad12ad984c99213d8c560ada05c995cab201,0xd9d1298884f6744a508cad9d120ad12a5b84c99213d94360ada06551ecab201,0xd9d1298884f6744a508cad9d120ad12ad984c99213d94360ada064756cab201,0xd9d1298884f6744a508cad9d120ad12a5b84c99213d8c560ada054766cab201,0xd9d12122b4b6744422ac9b66110cda276315a99023b4c7a1cc049c995ab3009,0xd9d12122b4b6744422ac996e110cda27650da9902372e361cc04a551eab3009,0xd9d12a2118f6744422ac9b66110cda276315a99023b4c7a1cc049c995ab3009,0xd9d12a2118f6744422ac996e110cda27650da9902372e361cc04a551eab3009,0xd9d12a2118f6744848ad2b66110cda276315a99023b4c7a1cc049c995ab3009,0xd9d12a2118f6744848ad296e110cda27650da9902372e361cc04a551eab3009,0xd9d12a2118f6744848ad2d9d1108ab276315a99023b4c7a1cc049c995ab3009,0xd9d12a2118f6744848ad2d9d1108ab27650da9902372e361cc04a551eab3009,0xd9d12a2118f6744848ad2d9d1108ab26d984433689b4c7a1cc049c995ab3009,0xd9d12a2118f6744848ad2d9d1108ab265b8443368972e361cc04a551eab3009,0xd9d12a2118f6744848ad2d9d1108ab26d984433689d8c56a6408dc995ab3009,0xd9d12a2118f6744848ad2d9d1108ab265b84433689d9436a6408e551eab3009,0xd9d12a2118f6744848ad2d9d1108ab26d984433689d9436a6408e4756ab3009,0xd9d12a2118f6744848ad2d9d1108ab265b84433689d8c56a6408d4766ab3009,0xd6e1188894f531ea6201392e3726404e4b8d6334819157a9cc02a455ec88ac1,0xb761188894dcd8da62013b4c9b26404ed3266334817159a9cc029c566c88ac1,0xd6e1188894f5316622ac192e3726404e4b8d63348191d5a9cc02a4756c88ac1,0xb761188894d4d8d622ac1b4c9b26404ed32663348151d9a9cc0294766c88ac1,0xd943698806f650d622ac192e3724406e4b8d63348191d5a9cc02a4756c88ac1,0xd4c5a98806f5316622ac192e3724406e4b8d63348191d5a9cc02a4756c88ac1,0xd953298806f654c622ac1b663324406ed98c6334819157a9cc02a455ec88ac1,0xd953298806f654c622ac196e3324406e5b8c6334817159a9cc029c566c88ac1,0xd8c5698806f6315622ac1b4c9b24406ed32663348151d9a9cc0294766c88ac1,0x5363698806d4d8d622ac1b4c9b24406ed32663348151d9a9cc0294766c88ac1,0xd9d3298804f674c422ac1b663326404ed98c433681726569cc029c995c88ac1,0xd9d3298804f674c422ac196e3326404e5b8c4336819547a9cc02a551ec88ac1,0xd9d3298804f674c422ac1b663326404ed98c43368191d5a9cc02a4756c88ac1,0xd4c7a98804f531e422ac192e3726404e4b8d4336819157a9cc02a455ec88ac1,0x7363698804dcd8d422ac1b4c9b26404ed3264336817159a9cc029c566c88ac1,0xd9d3298804f674c422ac196e3326404e5b8c43368151d9a9cc0294766c88ac1,0xd6e1108896f531e422ac192e3724406e4b8d4336819157a9cc02a455ec88ac1,0xb761108896dcd8d422ac1b4c9b24406ed3264336817159a9cc029c566c88ac1,0xd6e1108896f5316a6201b92e3724406e4b8d43368191d5a9cc02a4756c88ac1,0xb761108896d4d8da6201bb4c9b24406ed32643368151d9a9cc0294766c88ac1,0xd6612921a4f5984419acad4c7a98804f531e422ac1726569cc029c995c88ac1,0x97612921a4e5d84419aca7363698804dcd8d422ac19547a9cc02a551ec88ac1,0xd6612921a4f5984419acad4c7a98804f531e422ac19157a9cc02a455ec88ac1,0x93616921a4e4d85419acad4c7a98804f531e422ac19157a9cc02a455ec88ac1,0x97612921a4e5d84419aca7363698804dcd8d422ac17159a9cc029c566c88ac1,0xd449a921a4f5126419aca7363698804dcd8d422ac17159a9cc029c566c88ac1,0xb661322194ed98443364ad8c7698804f631d422ac1526769cc029499dc88ac1,0x96e1322194e5b8443364ad9c3698804f670d422ac195c5a9cc02a5716c88ac1,0x92e1722194e4b8543364ad4c7a98804f531e422ac19157a9cc02a455ec88ac1,0xb449b22194ed12643364a7363698804dcd8d422ac17159a9cc029c566c88ac1,0xd8c5696808f631581aac1b4c7b24408ed31e833481726569cc029c995c88ac1,0xd943696808f650d81aac172e3724408dcb8d8334819547a9cc02a551ec88ac1,0xd943696808f650d81aac172e3724408dcb8d8334817255a9cc029c956c88ac1,0xd4c5a96808f531681aac172e3724408dcb8d8334817255a9cc029c956c88ac1,0xd8c5696808f631581aac1b4c7b24408ed31e8334815257a9cc029495ec88ac1,0x5363696808d4d8d81aac1b4c7b24408ed31e8334815257a9cc029495ec88ac1,0xd9d12046b2b631581aac1b4c7b24408ed31e833481726569cc029c995c88ac1,0xd9d12046b2b650d81aac172e3724408dcb8d8334819547a9cc02a551ec88ac1,0xd9d1292128f631581aac1b4c7b24408ed31e833481726569cc029c995c88ac1,0xd9d1292128f650d81aac172e3724408dcb8d8334819547a9cc02a551ec88ac1]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3111 : List Nat := [0xd9d12046b2b6315a5a023b4c7b24408ed31e833481726569cc029c995c88ac1,0xd9d12046b2b650da5a02372e3724408dcb8d8334819547a9cc02a551ec88ac1,0xd9d1292128f6315a5a023b4c7b24408ed31e833481726569cc029c995c88ac1,0xd9d1292128f650da5a02372e3724408dcb8d8334819547a9cc02a551ec88ac1,0xd9d1292128f6744811acab4c7b24408ed31e833481726569cc029c995c88ac1]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3112 : List Nat := [0xd9d1292128f6744811aca72e3724408dcb8d8334819547a9cc02a551ec88ac1]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3113 : List Nat := [0xd9d12046b2b6315a5a023d8c5606ab06d31e833481726569cc029c995c88ac1,0xd9d12046b2b650da5a023d943606ab05cb8d8334819547a9cc02a551ec88ac1,0xd9d1292128f6315a5a023d8c5606ab06d31e833481726569cc029c995c88ac1,0xd9d1292128f650da5a023d943606ab05cb8d8334819547a9cc02a551ec88ac1,0xd9d1292128f6744811acad8c5606ab06d31e833481726569cc029c995c88ac1,0xd9d1292128f6744811acad943606ab05cb8d8334819547a9cc02a551ec88ac1,0xd9d1292128f6744811acad8c5696808ed31e833481726569cc029c995c88ac1,0xd9d1292128f6744811acad943696808dcb8d8334819547a9cc02a551ec88ac1]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3114 : List Nat := [0xb661322194ed98443364ab4c7b28404ed31e433881726569cc029c995c88ac1,0x96e1322194e5b8443364a72e3728404dcb8d4338819547a9cc02a551ec88ac1,0xb661322194ed98443364ab4c7b28404ed31e4338819157a9cc02a455ec88ac1,0x92e1722194e4b8543364ab4c7b28404ed31e4338819157a9cc02a455ec88ac1,0x96e1322194e5b8443364a72e3728404dcb8d4338817159a9cc029c566c88ac1,0xb449b22194ed12643364a72e3728404dcb8d4338817159a9cc029c566c88ac1,0xd9d11086b2ad98443364ab4c7b28404ed31e433881726569cc029c995c88ac1,0xd9d11086b2a5b8443364a72e3728404dcb8d4338819547a9cc02a551ec88ac1,0xd9d1292224ed98443364ab4c7b28404ed31e433881726569cc029c995c88ac1,0xd9d1292224e5b8443364a72e3728404dcb8d4338819547a9cc02a551ec88ac1,0xd9d11086b2ad984c88653b4c7b28404ed31e433881726569cc029c995c88ac1]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3115 : List Nat := [0xd9d11086b2a5b84c8865372e3728404dcb8d4338819547a9cc02a551ec88ac1,0xd9d1292224ed984c88653b4c7b28404ed31e433881726569cc029c995c88ac1,0xd9d1292224e5b84c8865372e3728404dcb8d4338819547a9cc02a551ec88ac1,0xd9d1292224f6744421acab4c7b28404ed31e433881726569cc029c995c88ac1]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3116 : List Nat := [0xd9d1292224f6744421aca72e3728404dcb8d4338819547a9cc02a551ec88ac1]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3117 : List Nat := [0xd9d11086b2ad984c88653b66110cd92ad31e433881726569cc029c995c88ac1,0xd9d11086b2a5b84c8865396e110cd929cb8d4338819547a9cc02a551ec88ac1,0xd9d1292224ed984c88653b66110cd92ad31e433881726569cc029c995c88ac1,0xd9d1292224e5b84c8865396e110cd929cb8d4338819547a9cc02a551ec88ac1,0xd9d1292224f6744421acab66110cd92ad31e433881726569cc029c995c88ac1,0xd9d1292224f6744421aca96e110cd929cb8d4338819547a9cc02a551ec88ac1,0xd9d1292224f6744421acab661322194ed31e433881726569cc029c995c88ac1,0xd9d1292224f6744421aca96e1322194dcb8d4338819547a9cc02a551ec88ac1]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3118 : List Nat := [0xd9d11086b2ad984c88653b66110cd92ad31eca1013726569cc029c995c88ac1,0xd9d11086b2a5b84c8865396e110cd929cb8dca10139547a9cc02a551ec88ac1,0xd9d1292224ed984c88653b66110cd92ad31eca1013726569cc029c995c88ac1,0xd9d1292224e5b84c8865396e110cd929cb8dca10139547a9cc02a551ec88ac1,0xd9d1292224f6744421acab66110cd92ad31eca1013726569cc029c995c88ac1,0xd9d1292224f6744421aca96e110cd929cb8dca10139547a9cc02a551ec88ac1]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3119 : List Nat := [0xd9d1292224f6744421acab661322194ed31eca1013726569cc029c995c88ac1,0xd9d1292224f6744421aca96e1322194dcb8dca10139547a9cc02a551ec88ac1,0xd9d12046b2b6315a5a023d8c5606ab06d31ec91023726569cc029c995c88ac1,0xd9d12046b2b650da5a023d943606ab05cb8dc910239547a9cc02a551ec88ac1,0xd9d1292128f6315a5a023d8c5606ab06d31ec91023726569cc029c995c88ac1,0xd9d1292128f650da5a023d943606ab05cb8dc910239547a9cc02a551ec88ac1,0xd9d1292128f6744811acad8c5606ab06d31ec91023726569cc029c995c88ac1,0xd9d1292128f6744811acad943606ab05cb8dc910239547a9cc02a551ec88ac1]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3120 : List Nat := [0xd9d1292128f6744811acad8c5696808ed31ec91023726569cc029c995c88ac1,0xd9d1292128f6744811acad943696808dcb8dc910239547a9cc02a551ec88ac1,0xd9d1292128f6744811acad8c5696808f631581aac1726569cc029c995c88ac1,0xd9d1292128f6744811acad943696808f650d81aac19547a9cc02a551ec88ac1,0xd9d1292128f6744811acad943696808f650d81aac191d5a9cc02a4756c88ac1,0x7361692128dcd85811acad4c5a96808f531681aac17255a9cc029c956c88ac1,0xd447a92128f511e811aca5363696808d4d8d81aac15257a9cc029495ec88ac1,0xd9d1292128f6744811acad8c5696808f631581aac151d9a9cc0294766c88ac1,0xb5e1322118ed78483344ad8c5696808f631581aac191e569cc02a4795c88ac1,0x76e1322118ddb8483344ad943696808f650d81aac17549a9cc029d526c88ac1,0x72e1722118dcb8583344ad4c5a96808f531681aac17255a9cc029c956c88ac1,0xb447b22118ed11e83344a5363696808d4d8d81aac15257a9cc029495ec88ac1,0xd661292126f5984611acad4c5a98806f5316622ac191d5a9cc02a4756c88ac1,0x9361692126e4d85611acad4c5a98806f5316622ac191d5a9cc02a4756c88ac1,0xda51292126f6944611acad943698806f650d622ac17255a9cc029c956c88ac1,0xda51292126f6944611acad8c5698806f6315622ac15257a9cc029495ec88ac1,0x9761292126e5d84611aca5363698806d4d8d622ac151d9a9cc0294766c88ac1,0xd449a92126f5126611aca5363698806d4d8d622ac151d9a9cc0294766c88ac1,0xb661322116ed98463344ad8c5698806f6315622ac1726569cc029c995c88ac1,0x96e1322116e5b8463344ad943698806f650d622ac19547a9cc02a551ec88ac1,0xb661322116ed98463344ad943698806f650d622ac191d5a9cc02a4756c88ac1,0x92e1722116e4b8563344ad4c5a98806f5316622ac191d5a9cc02a4756c88ac1,0x96e1322116e5b8463344ad8c5698806f6315622ac151d9a9cc0294766c88ac1,0xb449b22116ed12663344a5363698806d4d8d622ac151d9a9cc0294766c88ac1,0xd8c160a916e4b85c8845bb4c5b28406ed31683368191d5a9cc02a4756c88ac1,0xd84360a916ed126c8845b52e3728406d4b8d83368151d9a9cc0294766c88ac1,0xd8c160a916dcb8583344ab4c5b28406ed3168336817255a9cc029c956c88ac1,0xd84360a916ed11e83344a52e3728406d4b8d8336815257a9cc029495ec88ac1,0xb9d1322118ee74483344ab8c5726408ee315833681726569cc029c995c88ac1,0xb9d1322118ee74483344ab943726408ee50d8336819547a9cc02a551ec88ac1,0xb9d1322118ee74483344ab943726408ee50d83368191d5a9cc02a4756c88ac1,0x72e1722118dcb8583344ab4c5b26408ed3168336817255a9cc029c956c88ac1,0xb447b22118ed11e83344a52e3726408d4b8d8336815257a9cc029495ec88ac1,0xb9d1322118ee74483344ab8c5726408ee31583368151d9a9cc0294766c88ac1,0xb661322116ed98463344ab4c5b28406ed31663388191d5a9cc02a4756c88ac1,0x92e1722116e4b8563344ab4c5b28406ed31663388191d5a9cc02a4756c88ac1,0xba51322116ee94463344ab943728406ee50d6338817255a9cc029c956c88ac1,0xba51322116ee94463344ab8c5728406ee3156338815257a9cc029495ec88ac1,0x96e1322116e5b8463344a52e3728406d4b8d63388151d9a9cc0294766c88ac1,0xb449b22116ed12663344a52e3728406d4b8d63388151d9a9cc0294766c88ac1,0xd8c158a918e4b8563344ab4c5b26408ed31663388191d5a9cc02a4756c88ac1,0xd84358a918ed12663344a52e3726408d4b8d63388151d9a9cc0294766c88ac1,0xd8c158a918dcb85c88463b4c5b26408ed3166338817255a9cc029c956c88ac1,0xd84358a918ed11ec8846352e3726408d4b8d6338815257a9cc029495ec88ac1,0xd941692226f6505621aca92e1722116e4b8563344a91d5a9cc02a4756c88ac1,0xd445a92226f5116621aca92e1722116e4b8563344a91d5a9cc02a4756c88ac1,0xd951292226f6544621acab661322116ed98463344a9157a9cc02a455ec88ac1,0xd951292226f6544621aca96e1322116e5b8463344a7159a9cc029c566c88ac1,0xd845692226f6115621acab449b22116ed12663344a51d9a9cc0294766c88ac1,0x5361692226d4d85621acab449b22116ed12663344a51d9a9cc0294766c88ac1,0xd9d1292224f6744421acab661322194ed98443364a726569cc029c995c88ac1,0xd9d1292224f6744421aca96e1322194e5b8443364a9547a9cc02a551ec88ac1,0xd9d1292224f6744421acab661322194ed98443364a91d5a9cc02a4756c88ac1,0xd447a92224f511e421aca92e1722194e4b8543364a9157a9cc02a455ec88ac1,0x7361692224dcd85421acab449b22194ed12643364a7159a9cc029c566c88ac1,0xd9d1292224f6744421aca96e1322194e5b8443364a51d9a9cc0294766c88ac1,0xd8456921a8f6115819acab447b22118ed11e83344a726569cc029c995c88ac1,0xd9416921a8f6505819aca72e1722118dcb8583344a9547a9cc02a551ec88ac1,0xd9416921a8f6505819aca72e1722118dcb8583344a7255a9cc029c956c88ac1,0xd445a921a8f5116819aca72e1722118dcb8583344a7255a9cc029c956c88ac1,0xd8456921a8f6115819acab447b22118ed11e83344a5257a9cc029495ec88ac1,0x53616921a8d4d85819acab447b22118ed11e83344a5257a9cc029495ec88ac1,0xd6e1108896f531e422ac192e3724406e4b8d67301292e350cda06455ec88ac1,0xb761108896dcd8d422ac1b4c9b24406ed326673012b4c990cda05c566c88ac1,0xd9d12046b2b6315a5a023d8c5606ab06d31ec91023b4c7a0cd205c995c88ac1,0xd9d12046b2b650da5a023d943606ab05cb8dc9102372e360cd206551ec88ac1,0xd9d1292128f6315a5a023d8c5606ab06d31ec91023b4c7a0cd205c995c88ac1,0xd9d1292128f650da5a023d943606ab05cb8dc9102372e360cd206551ec88ac1,0xd9d1292128f6744811acad8c5606ab06d31ec91023b4c7a0cd205c995c88ac1,0xd9d1292128f6744811acad943606ab05cb8dc9102372e360cd206551ec88ac1,0xd9d1292128f6744811acad8c5696808ed31ec91023b4c7a0cd205c995c88ac1]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3121 : List Nat := [0xd9d1292128f6744811acad943696808dcb8dc9102372e360cd206551ec88ac1,0xd9d1292128f6744811acad8c5696808f631581aac1b4c7a0cd205c995c88ac1,0xd9d1292128f6744811acad943696808f650d81aac172e360cd206551ec88ac1,0xd9d110a898f6744848ad2b4c7b24408ed31e873012b4c790ce205c995c88ac1,0xd9d110a898f6744848ad272e3724408dcb8d87301272e350ce206551ec88ac1,0xd9d12122b4ad984c8845bd8c561a806ed31e873012b4c790ce205c995c88ac1,0xd9d12122b4a5b84c8845bd94361a806dcb8d87301272e350ce206551ec88ac1,0xd9d11086b2ad984c88653b66110cd92ad31eca1013b4c790ce205c995c88ac1,0xd9d11086b2a5b84c8865396e110cd929cb8dca101372e350ce206551ec88ac1,0xd9d1292224ed984c88653b66110cd92ad31eca1013b4c790ce205c995c88ac1,0xd9d1292224e5b84c8865396e110cd929cb8dca101372e350ce206551ec88ac1,0xd9d1292224f6744421acab66110cd92ad31eca1013b4c790ce205c995c88ac1]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3122 : List Nat := [0xd9d1292224f6744421aca96e110cd929cb8dca101372e350ce206551ec88ac1,0xd9d1292224f6744421acab661322194ed31eca1013b4c790ce205c995c88ac1,0xd9d1292224f6744421aca96e1322194dcb8dca101372e350ce206551ec88ac1,0xd9d110a898ed98443325ad8c559a808ed31ec91023b4c790ce205c995c88ac1,0xd9d110a898e5b8443325ad94359a808dcb8dc9102372e350ce206551ec88ac1,0xd9d1292224f6744421acab661322194ed98443364ab4c790ce205c995c88ac1,0xd9d1292224f6744421aca96e1322194e5b8443364a72e350ce206551ec88ac1]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3123 : List Nat := [0xd9d12122b4ad984633252d8c5588ab06d31ec91023b4c7a1cc049c995c88ac1,0xd9d12122b4a5b84633252d943588ab05cb8dc9102372e361cc04a551ec88ac1,0xd9d1292224f6744421acab661322194ed98443364ab4c7b28404dc995c88ac1,0xd9d1292224f6744421aca96e1322194e5b8443364a72e3728404e551ec88ac1,0xd9d1292128f6744811acad8c5696808f631581aac1b4c7b24408dc995c88ac1,0xd9d1292128f6744811acad943696808f650d81aac172e3724408e551ec88ac1,0xd8c158a918dcb85c88463b4c5b26408ed31687301ab4c598ce205c956c88ac1,0xd84358a918ed11ec8846352e3726408d4b8d87301a52e358ce205495ec88ac1,0xd6e1188894f531ea6201392e3726404e4b8dc906c192e358cd206455ea7300a,0xb761188894dcd8da62013b4c9b26404ed326c906c1b4c998cd205c566a7300a,0xd9d120a894f6744a508cab4c7b28404ed31ec908c1b4c7a0cd205c995a7300a,0xd9d120a894f6744a508ca72e3728404dcb8dc908c172e360cd206551ea7300a,0xd9d1294232ad984c9025bd8c5698806ed31ec908c1b4c7a0cd205c995a7300a,0xd9d1294232a5b84c9025bd943698806dcb8dc908c172e360cd206551ea7300a,0xd9d120a894ed984c98253d8c560a9b06d31eca1013b4c7a0cd205c995a7300a,0xd9d120a894e5b84c98253d94360a9b05cb8dca101372e360cd206551ea7300a,0xd9d12046b2b6315a5a023d8c5606ab06d31ec91023b4c7a0cd205c995a7300a,0xd9d12046b2b650da5a023d943606ab05cb8dc9102372e360cd206551ea7300a,0xd9d1292128f6315a5a023d8c5606ab06d31ec91023b4c7a0cd205c995a7300a,0xd9d1292128f650da5a023d943606ab05cb8dc9102372e360cd206551ea7300a,0xd9d1292128f6744811acad8c5606ab06d31ec91023b4c7a0cd205c995a7300a]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3124 : List Nat := [0xd9d1292128f6744811acad943606ab05cb8dc9102372e360cd206551ea7300a,0xd9d1292128f6744811acad8c5696808ed31ec91023b4c7a0cd205c995a7300a,0xd9d1292128f6744811acad943696808dcb8dc9102372e360cd206551ea7300a,0xd9d1292128f6744811acad8c5696808f631581aac1b4c7a0cd205c995a7300a,0xd9d1292128f6744811acad943696808f650d81aac172e360cd206551ea7300a,0xd9d11086b2ad984c88653b66110cd92ad31eca1013b4c790ce205c995a7300a,0xd9d11086b2a5b84c8865396e110cd929cb8dca101372e350ce206551ea7300a,0xd9d1292224ed984c88653b66110cd92ad31eca1013b4c790ce205c995a7300a,0xd9d1292224e5b84c8865396e110cd929cb8dca101372e350ce206551ea7300a,0xd9d1292224f6744421acab66110cd92ad31eca1013b4c790ce205c995a7300a]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3125 : List Nat := [0xd9d1292224f6744421aca96e110cd929cb8dca101372e350ce206551ea7300a,0xd9d1292224f6744421acab661322194ed31eca1013b4c790ce205c995a7300a,0xd9d1292224f6744421aca96e1322194dcb8dca101372e350ce206551ea7300a]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3126 : List Nat := [0xd9d1292224f6744421acab661322194ed98443364ab4c790ce205c995a7300a,0xd9d1292224f6744421aca96e1322194e5b8443364a72e350ce206551ea7300a,0xd9d1294232ad98463344ad8c558aa306d31eca1013b4c7b242305c995a7300a,0xd9d1294232a5b8463344ad94358aa305cb8dca101372e37242306551ea7300a,0xd9d1292224f6744421acab661322194ed98443364ab4c7b28404dc995a7300a,0xd9d1292224f6744421aca96e1322194e5b8443364a72e3728404e551ea7300a,0xd9d1292128f6744811acad8c5696808f631581aac1b4c7b24408dc995a7300a,0xd9d1292128f6744811acad943696808f650d81aac172e3724408e551ea7300a,0xd8c160a916dcb8583344ab4c5b28406ed316c988c1b4c5a0cda05c956a7300a,0xd84360a916ed11e83344a52e3728406d4b8dc988c152e360cda05495ea7300a,0xd6612a4096f598462b252d4c7a1ac04b531ea908c1b263736404ac98dcd0681,0xda512a4096f694462b252d9c361ac04b670da908c192e3736404a4b8dcd0681,0xda512a4096f694462b252d8c761ac04b631da908c1b4c9b36404ad326cd0681,0x97612a4096e5d8462b252736361ac049cd8da908c194cbb36404a532ecd0681,0x93616a4096e4d8562b252d5c3a1ac04b570ea908c192d3b36404a4b4ecd0681,0xd449aa4096f512662b252336761ac048cd9da908c132d9b364048cb66cd0681,0xd9d12a4098f674482b252d9436a6408f650d82b681b263736404ac98dcd0681,0xd9d12a4098f674482b252d9436a6408f650d82b68192e3736404a4b8dcd0681,0xd9d12a4098f674482b252d8c56a6408f631582b681b4c9b36404ad326cd0681,0xd9d12a4098f674482b252d8c56a6408f631582b68194cbb36404a532ecd0681,0xd6e1212126f5b846118cad4c5a1a806f531662a8c192e3724406e4b8d633481,0xb761212126edd846118ca536361a806d4d8d62a8c1b4c9b24406ed326633481,0xd6e1212126f5b846118cad543a1a806f550e62a8c1b253b24406ec94e633481,0xb361612126ecd856118cad543a1a806f550e62a8c1b253b24406ec94e633481,0xb761212126edd846118ca336561a806ccd9562a8c1325bb24406cc96e633481,0xd44ba12126f512e6118ca336561a806ccd9562a8c1325bb24406cc96e633481,0xd661292126f5984611acad4c5a98806f5316622ac1b263724406ec98d633481,0xda51292126f6944611acad943698806f650d622ac192e3724406e4b8d633481,0xda51292126f6944611acad8c5698806f6315622ac1b4c9b24406ed326633481,0x9761292126e5d84611aca5363698806d4d8d622ac194cbb24406e532e633481,0x9361692126e4d85611acad543a98806f550e622ac192d3b24406e4b4e633481,0xd449a92126f5126611aca3365698806ccd95622ac132d9b24406ccb66633481,0xd6e12121a4f5b844198cad4c7a1a804f531e42a8c192e3726404e4b8d433681,0xb7612121a4edd844198ca736361a804dcd8d42a8c1b4c9b26404ed326433681,0xd6e12121a4f5b844198cad5c3a1a804f570e42a8c1b253b26404ec94e433681,0xb3616121a4ecd854198cad5c3a1a804f570e42a8c1b253b26404ec94e433681,0xb7612121a4edd844198ca336761a804ccd9d42a8c1325bb26404cc96e433681,0xd44ba121a4f512e4198ca336761a804ccd9d42a8c1325bb26404cc96e433681,0xd6612921a4f5984419acad4c7a98804f531e422ac1b263726404ec98d433681,0xda512921a4f6944419acad9c3698804f670d422ac192e3726404e4b8d433681,0xda512921a4f6944419acad8c7698804f631d422ac1b4c9b26404ed326433681,0x97612921a4e5d84419aca7363698804dcd8d422ac194cbb26404e532e433681,0x93616921a4e4d85419acad5c3a98804f570e422ac192d3b26404e4b4e433681,0xd449a921a4f5126419aca3367698804ccd9d422ac132d9b26404ccb66433681,0xd9d12a423265b84cd921296e13341a27650da998c0d94361ada01cb8dce2440,0xd9d12a42326d984cd9212b6613341a276315a998c0d8c561ada02d31ece2440,0xd9d121ac84a5b84cd921296e13341a27650da998c0d94361ada01cb8dce2440,0xd9d121ac84ad984cd9212b6613341a276315a998c0d8c561ada02d31ece2440,0xd9d121ac84b6744a908c996e13341a27650da998c0d94361ada01cb8dce2440,0xd9d121ac84b6744a908c9b6613341a276315a998c0d8c561ada02d31ece2440,0xd9d121ac84b6744a908c996e1336484b650da998c0d94361ada01cb8dce2440,0xd9d121ac84b6744a908c9b661336484b6315a998c0d8c561ada02d31ece2440,0xd9d121ac84b6744a908c996e1336484a5b84cd0689d94361ada01cb8dce2440,0xd9d121ac84b6744a908c9b661336484ad984cd0689d8c561ada02d31ece2440,0xd9d121ac84b6744a908c996e1336484a5b84cd0689d9436a66301cb8dce2440,0xd9d121ac84b6744a908c9b661336484ad984cd0689d8c56a66302d31ece2440,0xd95121a886f654462a8c996e1324486e5b8463348972e37246301cb8d873480,0xd95121a886f654462a8c9b661324486ed984633489b4c7b246302d31e873480,0xd94161a886f650562a8c9b261724486ec985633489b1d3b246302c74e873480,0xd84561a886f611562a8c9944bb24486e512e63348931dbb246300c76e873480,0xd9d121a884e5b84c9921396e13241b265b84633489d94361a9b01cb8d873480,0xd9d121a884ed984c99213b6613241b26d984633489d8c561a9b02d31e873480,0xd9d110aa3265b84c9121b96e119cc84a5b84433689d94359aa301cb8dc918c0,0xd9d110aa326d984c9121bb66119cc84ad984433689d8c559aa302d31ec918c0,0xda512a4096f694462b252d9436a8406f650d62b88172e37384049cb8dcd0881,0xda512a4096f694462b252d8c56a8406f631562b881b4c7b38404ad31ecd0881,0xd6612a4096f598462b252d543aa8406f550e62b881b1d3b38404ac74ecd0881,0x97612a4096e5d8462b25233656a8406ccd9562b88131dbb384048c76ecd0881,0xd9d12a4098e5b84cd025ad9436a6408f650d86b01ad94358ae205cb8dcd0881,0xd9d12a4098ed984cd025ad8c56a6408f631586b01ad8c558ae206d31ecd0881,0xd5e1292128f5784811acad4c5a96808f531681aac1b1e3724408ec78d833481,0xd9d1292128f6744811acad943696808f650d81aac172e3724408dcb8d833481,0xd9d1292128f6744811acad8c5696808f631581aac1b4c7b24408ed31e833481,0x7761292128ddd84811aca5363696808d4d8d81aac174cbb24408dd32e833481,0x7361692128dcd85811acad543a96808f550e81aac172d3b24408dcb4e833481,0xd447a92128f511e811aca3365696808ccd9581aac132d7b24408ccb5e833481,0xd9d1292224f6744421aca96e1322194e5b8443364a72e3728404dcb8d433881,0xd847692224f611d421acab449b22194ed12643364a32e7728404ccb9d433881,0xd9c1692224f6705421aca92e1722194e4b8543364ab5c3b28404ed70e433881,0xd9d1292224f6744421acab661322194ed98443364ab4c7b28404ed31e433881,0xd447a92224f511e421acab261722194ec98543364ab0d7b28404ec35e433881,0x7361692224dcd85421aca944bb22194e512e43364a70dbb28404dc36e433881,0x96e1324096e5b84633252d94361a806f650d62a8c172e361cc049cb8dc908c1,0xb661324096ed984633252d8c561a806f631562a8c1b4c7a1cc04ad31ec908c1,0xb261724096ec985633252d543a1a806f550e62a8c1b1d3a1cc04ac74ec908c1,0x944bb24096e512e633252336561a806ccd9562a8c131dba1cc048c76ec908c1,0xd9d1298884f6744a508cad9d120ad12a5b84c99213d94360ada05cb8dc908c1,0xd9d1298884f6744a508cad9d120ad12ad984c99213d8c560ada06d31ec908c1,0xd9d120ac94a5b84cd8252d9436a8406f650da988c1d94360ada05cb8dce1012,0xd9d120ac94ad984cd8252d8c56a8406f6315a988c1d8c560ada06d31ece1012,0xd9d12a2118f6744848ad2d9d1108ab265b84433689d9436a6408dcb8d873012,0xd9d12a2118f6744848ad2d9d1108ab26d984433689d8c56a6408ed31e873012,0xd9d1298884f6744a508cad9d120ad12ad984c99213b4c5b266301c98dcab440,0xd9d1298884f6744a508cad9d120ad12a5b84c9921352e37266302531ecab440,0xd9d1298884f6744a508cad9d120ad12ad984c99213b543b266302474ecab440]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3127 : List Nat := [0xd9d1298884f6744a508cad9d120ad12a5b84c9921332e57266300c766cab440,0xd9d12a2118f6744848ad2d9d1108ab26d984433689b4c5a1cda01c98dab3440,0xd9d12a2118f6744848ad2d9d1108ab265b8443368952e361cda02531eab3440,0xd9d12a2118f6744848ad2d9d1108ab26d984433689b543a1cda02474eab3440,0xd9d12a2118f6744848ad2d9d1108ab265b8443368932e561cda00c766ab3440,0xd951298886f6544622ac9b661324486ed98463348972637246b01c98da73480,0xd951298886f6544622ac996e1324486e5b8463348994c7b246b02531ea73480,0xd941698886f6505622ac992e1724486e4b8563348991d3b246b02474ea73480,0xd845698886f6115622ac9b449b24486ed12663348931d9b246b00c766a73480,0xd951296888f654481aac9b5e1324488ed78483348991e37246b02478da73480,0xd951296888f654481aac976e1324488ddb8483348974c9b246b01d326a73480,0xd941696888f650581aac972e1724488dcb858334897253b246b01c94ea73480,0xd845696888f611581aac9b447b24488ed11e8334893257b246b00c95ea73480,0xd9d1298884ed984c99213b6613241b26d984633489d9436989b01c98da73480,0xd9d1298884e5b84c9921396e13241b265b84633489d8c56989b02531ea73480,0xd9d1108ab26d984c9121bb66119cc84ad984433689d943598ab01c98dc91ac0,0xd9d1108ab265b84c9121b96e119cc84a5b84433689d8c5598ab02531ec91ac0,0xb5e1324098ed784833252d943696808f650d81aac191e369cc04a478dc90ac1,0x76e1324098ddb84833252d8c5696808f631581aac174c9a9cc049d326c90ac1,0x72e1724098dcb85833252d543a96808f550e81aac17253a9cc049c94ec90ac1,0xb447b24098ed11e8332523365696808ccd9581aac13257a9cc048c95ec90ac1,0xb661324096ed984633252d943698806f650d622ac1726369cc049c98dc90ac1,0x96e1324096e5b84633252d8c5698806f6315622ac194c7a9cc04a531ec90ac1,0x92e1724096e4b85633252d543a98806f550e622ac191d3a9cc04a474ec90ac1,0xb449b24096ed1266332523365698806ccd95622ac131d9a9cc048c766c90ac1,0xd95120a896ed984c9025bb4c5b28406ed316833681726369cc049c98dc90ac1,0xd95120a896e5b84c9025b52e3728406d4b8d83368194c7a9cc04a531ec90ac1,0xd94160a896e4b85c9025bb543b28406ed50e83368191d3a9cc04a474ec90ac1,0xd84560a896ed126c9025b32e5728406ccb9583368131d9a9cc048c766c90ac1,0xd95120a896ed784833252b4c5b28406ed31683368191e369cc04a478dc90ac1,0xd95120a896ddb8483325252e3728406d4b8d83368174c9a9cc049d326c90ac1,0xd94160a896dcb85833252b543b28406ed50e8336817253a9cc049c94ec90ac1,0xd84560a896ed11e83325232e5728406ccb958336813257a9cc048c95ec90ac1,0xb5e1324098ed784833252b4c5b26408ed31683368191e369cc04a478dc90ac1,0xb9d1324098ee744833252b943726408ee50d833681726369cc049c98dc90ac1,0xb9d1324098ee744833252b8c5726408ee31583368194c7a9cc04a531ec90ac1,0x76e1324098ddb8483325252e3726408d4b8d83368174c9a9cc049d326c90ac1,0x72e1724098dcb85833252b543b26408ed50e8336817253a9cc049c94ec90ac1,0xb447b24098ed11e83325232e5726408ccb958336813257a9cc048c95ec90ac1,0xb661324096ed984633252b4c5b28406ed316633881726369cc049c98dc90ac1,0x96e1324096e5b8463325252e3728406d4b8d63388194c7a9cc04a531ec90ac1,0xb661324096ed984633252b543b28406ed50e63388191d3a9cc04a474ec90ac1,0x92e1724096e4b85633252b543b28406ed50e63388191d3a9cc04a474ec90ac1,0x96e1324096e5b8463325232e5728406ccb9563388131d9a9cc048c766c90ac1,0xb449b24096ed12663325232e5728406ccb9563388131d9a9cc048c766c90ac1,0xd95118a898ed984633252b4c5b26408ed316633881726369cc049c98dc90ac1,0xd95118a898e5b8463325252e3726408d4b8d63388194c7a9cc04a531ec90ac1,0xd94158a898e4b85633252b543b26408ed50e63388191d3a9cc04a474ec90ac1,0xd84558a898ed12663325232e5726408ccb9563388131d9a9cc048c766c90ac1,0xd95118a898ed784c90263b4c5b26408ed31663388191e369cc04a478dc90ac1,0xd95118a898ddb84c9026352e3726408d4b8d63388174c9a9cc049d326c90ac1,0xd94158a898dcb85c90263b543b26408ed50e6338817253a9cc049c94ec90ac1,0xd84558a898ed11ec9026332e5726408ccb956338813257a9cc048c95ec90ac1,0xd8c1694226f6305621ad292e1724096e4b8563325291d3a9cc04a474ec90ac1,0xd443a94226f510e621ad292e1724096e4b8563325291d3a9cc04a474ec90ac1,0xd8d1294226f6344621ad2b661324096ed98463325290d7a9cc04a435ec90ac1,0xd8d1294226f6344621ad296e1324096e5b8463325270d9a9cc049c366c90ac1,0xd843694226f610d621ad2b449b24096ed12663325231d9a9cc048c766c90ac1,0x3361694226ccd85621ad2b449b24096ed12663325231d9a9cc048c766c90ac1,0xd8436941a8f610d819ad2b447b24098ed11e833252726369cc049c98dc90ac1,0xd8c16941a8f6305819ad272e1724098dcb8583325294c7a9cc04a531ec90ac1,0xd8c16941a8f6305819ad272e1724098dcb858332527253a9cc049c94ec90ac1,0xd443a941a8f510e819ad272e1724098dcb858332527253a9cc049c94ec90ac1,0xd8436941a8f610d819ad2b447b24098ed11e8332523257a9cc048c95ec90ac1,0x33616941a8ccd85819ad2b447b24098ed11e8332523257a9cc048c95ec90ac1,0xd95118a898ed784c90263b4c5b26408ed31687301ab4c598ce206478dc90ac1,0xd95118a898ddb84c9026352e3726408d4b8d87301a52e358ce205d326c90ac1,0xd94158a898dcb85c90263b543b26408ed50e87301ab54398ce205c94ec90ac1,0xd84558a898ed11ec9026332e5726408ccb9587301a32e558ce204c95ec90ac1,0xd9d121a884f6744850acab661326484ed98463344ab4c598ce205c98dc90ac1,0xd9d121a884f6744850aca96e1326484e5b8463344a52e358ce206531ec90ac1,0xd9d121a884f6744850acab661326484ed98463344ab54398ce206474ec90ac1,0xd9d121a884f6744850aca96e1326484e5b8463344a32e558ce204c766c90ac1,0xd95120a896ed784833252b4c5b28406ed316c988c1b4c5a0cda06478da73012,0xd95120a896ddb8483325252e3728406d4b8dc988c152e360cda05d326a73012,0xd94160a896dcb85833252b543b28406ed50ec988c1b543a0cda05c94ea73012,0xd84560a896ed11e83325232e5728406ccb95c988c132e560cda04c95ea73012,0xd9d1292234b674442a8c9b661322116ed984433689b4c5b28406dc98da73012,0xd9d1292234b674442a8c996e1322116e5b8443368952e3728406e531ea73012,0xd9d1292234b674442a8c9b661322116ed984433689b543b28406e474ea73012,0xd9d1292234b674442a8c996e1322116e5b8443368932e5728406cc766a73012]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3128 : List Nat := [0xd9d121ac84b6744a908c9b661336484ad984cd0689d9436a66303650d86b680,0xd9d121ac84b6744a908c996e1336484a5b84cd0689d9436a66303650d86b680,0xd9d121ac84b6744a908c9b661336484ad984cd0689d8c56a66303631586b680,0xd9d121ac84b6744a908c996e1336484a5b84cd0689d8c56a66303631586b680,0xd9d121a884f674442a8c996e1326484e5b8443368952e372663014b8d873680,0xd9d121a884f674442a8c996e1326484e5b8443368932e57266300cb95873680,0xd9d121a884f674442a8c9b661326484ed984433689b543b266302d50e873680,0xd9d121a884f674442a8c9b661326484ed984433689b4c5b266302d316873680,0xd95121a886f654462a8c976e121cc849db84c908c952e372663014b8d873680,0xd84561a886f611562a8c9b447a1cc84ad11ec908c932e57266300cb95873680,0xd94161a886f650562a8c972e161cc849cb85c908c9b543b266302d50e873680,0xd95121a886f654462a8c9b5e121cc84ad784c908c9b4c5b266302d316873680,0xd445a1a886f511662a8c9b1e161cc84ac785c908c9b0d5b266302c356873680,0x536161a886d4d8562a8c9744ba1cc849d12ec908c950dbb266301436e873680,0xd9512921a8f6544819aca76e1322118ddb8483344a52e3726408d4b8d833681,0xd8456921a8f6115819acab447b22118ed11e83344a32e5726408ccb95833681,0xd9416921a8f6505819aca72e1722118dcb8583344ab543b26408ed50e833681,0xd9512921a8f6544819acab5e1322118ed78483344ab4c5b26408ed316833681,0xd445a921a8f5116819acab1e1722118ec78583344ab0d5b26408ec356833681,0x53616921a8d4d85819aca744bb22118dd12e83344a50dbb26408d436e833681,0xd8436941a8f610d819ad2b447b24098ed11e83325252e3726408d4b8d833681,0xd8c16941a8f6305819ad272e1724098dcb85833252b4c5b26408ed316833681,0xd8c16941a8f6305819ad2b1e1724098ec785833252b153b26408ec54e833681,0xd443a941a8f510e819ad2b1e1724098ec785833252b153b26408ec54e833681,0xd8436941a8f610d819ad2744bb24098dd12e833252315bb26408cc56e833681,0x33616941a8ccd85819ad2744bb24098dd12e833252315bb26408cc56e833681,0xd951292226f6544621aca96e1322116e5b8463344a52e3728406d4b8d633881,0xd845692226f6115621acab449b22116ed12663344a32e5728406ccb95633881,0xd941692226f6505621aca92e1722116e4b8563344ab543b28406ed50e633881,0xd951292226f6544621acab661322116ed98463344ab4c5b28406ed316633881,0xd445a92226f5116621acab261722116ec98563344ab0d5b28406ec356633881,0x5361692226d4d85621aca944bb22116e512e63344a50dbb28406d436e633881,0xd843694226f610d621ad2b449b24096ed12663325252e3728406d4b8d633881,0xd8c1694226f6305621ad292e1724096e4b85633252b4c5b28406ed316633881,0xd8c1694226f6305621ad2b261724096ec985633252b153b28406ec54e633881,0xd443a94226f510e621ad2b261724096ec985633252b153b28406ec54e633881,0xd843694226f610d621ad2944bb24096e512e633252315bb28406cc56e633881,0x3361694226ccd85621ad2944bb24096e512e633252315bb28406cc56e633881,0xd9d1298884f6744422ac9b661326484ed98443368952637266b01498da73680,0xd9d1298884f6744422ac9b661326484ed98443368932657266b00c995a73680,0xd9d1298884f6744422ac996e1326484e5b844336899543b266b02550ea73680,0xd9d1298884f6744422ac996e1326484e5b8443368994c5b266b025316a73680,0xd8456921a8f6115819acab447b22118ed11e83344a32657266b00c995a73680,0xd9416921a8f6505819aca72e1722118dcb8583344a9543b266b02550ea73680,0xd9512921a8f6544819acab5e1322118ed78483344a9153b266b02454ea73680,0xd9512921a8f6544819aca76e1322118ddb8483344a3159b266b00c566a73680,0xd8436941a8f610d819ad2b447b24098ed11e83325252637266b01498da73680,0xd8c16941a8f6305819ad272e1724098dcb8583325294c5b266b025316a73680,0xd8d12941a8f6344819ad2b5e1324098ed78483325290d5b266b024356a73680,0xd8d12941a8f6344819ad276e1324098ddb8483325250d9b266b014366a73680,0xd951298886f6544622ac9766129cc849d984c90ac952637266b01498da73680,0xd845698886f6115622ac99447a9cc84a511ec90ac932657266b00c995a73680,0xd941698886f6505622ac9726169cc849c985c90ac99543b266b02550ea73680,0xd951298886f6544622ac995e129cc84a5784c90ac994c5b266b025316a73680,0xd445a98886f5116622ac991e169cc84a4785c90ac990d5b266b024356a73680,0x5361698886d4d85622ac97449a9cc849d126c90ac950d9b266b014366a73680,0xb951326488ee544833689766129cc849d984c90ac952637266b01498da73680,0xb845726488ee1158336899447a9cc84a511ec90ac932657266b00c995a73680,0xb941726488ee505833689726169cc849c985c90ac99543b266b02550ea73680,0xb951326488ee54483368995e129cc84a5784c90ac994c5b266b025316a73680,0xb445b26488ed11683368991e169cc84a4785c90ac990d5b266b024356a73680,0x52e1726488d4b858336897449a9cc849d126c90ac950d9b266b014366a73680,0xd84360a916f610d819ad29447a9cc84a511ec90ac952637266b01498da73680,0xd8c160a916f6305819ad2726169cc849c985c90ac994c5b266b025316a73680,0xd8c160a916f6305819ad291e169cc84a4785c90ac99153b266b02454ea73680,0xd443a0a916f510e819ad291e169cc84a4785c90ac99153b266b02454ea73680,0xd84360a916f610d819ad27449a9cc849d126c90ac93159b266b00c566a73680,0x336160a916ccd85819ad27449a9cc849d126c90ac93159b266b00c566a73680,0xd8436941a8f610d819ad29447a9cc84a511ec90ac952637266b01498da73680,0xd8c16941a8f6305819ad2726169cc849c985c90ac994c5b266b025316a73680,0xd8c16941a8f6305819ad291e169cc84a4785c90ac99153b266b02454ea73680,0xd443a941a8f510e819ad291e169cc84a4785c90ac99153b266b02454ea73680,0xd8436941a8f610d819ad27449a9cc849d126c90ac93159b266b00c566a73680,0x33616941a8ccd85819ad27449a9cc849d126c90ac93159b266b00c566a73680,0xd8436941a8f610d62a4639447a9cc84a511ec90ac952637266b01498da73680,0xd8c16941a8f630562a463726169cc849c985c90ac994c5b266b025316a73680,0xd8c16941a8f630562a46391e169cc84a4785c90ac99153b266b02454ea73680,0xd443a941a8f510e62a46391e169cc84a4785c90ac99153b266b02454ea73680,0xd8436941a8f610d62a4637449a9cc849d126c90ac93159b266b00c566a73680,0x33616941a8ccd8562a4637449a9cc849d126c90ac93159b266b00c566a73680,0xd8436941a8f610d819ad2b445b26488ed11683368952637266b01498da73680,0xd8c16941a8f6305819ad252e1726488d4b8583368994c5b266b025316a73680,0xd8c16941a8f6305819ad252e1726488d4b858336895253b266b01494ea73680,0xd443a941a8f510e819ad252e1726488d4b858336895253b266b01494ea73680,0xd8436941a8f610d819ad2b445b26488ed1168336893255b266b00c956a73680,0x33616941a8ccd85819ad2b445b26488ed1168336893255b266b00c956a73680,0xd8436941a8f610d62a463d8435886b4a511ea732129447b242b25498da73680,0xd8c16941a8f630562a463d8c15886b49c985a7321272617242b265316a73680,0xd8c16941a8f630562a463d8c15886b4a4785a7321291e17242b26454ea73680,0xd443a941a8f510e62a463d4439886b4a4785a7321291e17242b26454ea73680,0xd8436941a8f610d62a463d8435886b49d126a732127449b242b24c566a73680,0x33616941a8ccd8562a46333615886b49d126a732127449b242b24c566a73680,0xd84360a916f610da588d2b445b28486ed116c988c9b445a0cda25498da73680,0xd8c160a916f6305a588d252e1728486d4b85c988c952e160cda265316a73680,0xd8c160a916f6305a588d252e1728486d4b85c988c952e160cda25494ea73680]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3129 : List Nat := [0xd443a0a916f510ea588d252e1728486d4b85c988c952e160cda25494ea73680,0xd84360a916f610da588d2b445b28486ed116c988c9b445a0cda24c956a73680,0x336160a916ccd85a588d2b445b28486ed116c988c9b445a0cda24c956a73680,0xd843694226f610d82a45bd8436066b4a511ea732129447b242b25498dc99ac0,0xd8c1694226f630582a45bd8c16066b49c985a7321272617242b265316c99ac0,0xd8c1694226f630582a45bd8c16066b4a4785a7321291e17242b26454ec99ac0,0xd443a94226f510e82a45bd443a066b4a4785a7321291e17242b26454ec99ac0,0xd843694226f610d82a45bd8436066b49d126a732127449b242b24c566c99ac0,0x3361694226ccd8582a45b33616066b49d126a732127449b242b24c566c99ac0,0xd84358a918f610d850adab445b26488ed11687321ab44598ce225498dc99ac0,0xd8c158a918f6305850ada52e1726488d4b8587321a52e158ce2265316c99ac0,0xd8c158a918f6305850ada52e1726488d4b8587321a52e158ce225494ec99ac0,0xd44398a918f510e850ada52e1726488d4b8587321a52e158ce225494ec99ac0,0xd84358a918f610d850adab445b26488ed11687321ab44598ce224c956c99ac0,0x336158a918ccd85850adab445b26488ed11687321ab44598ce224c956c99ac0,0xd951292226f6544621acab661322116ed98463344a7153b286b01c54ea73880,0xd951292226f6544621aca96e1322116e5b8463344a7153b286b01c54ea73880,0xd951292226f6544621acab661322116ed98463344a3157b286b00c55ea73880,0xd951292226f6544621aca96e1322116e5b8463344a3157b286b00c55ea73880,0xd9d1292224f6744421acab661322194ed98443364a51d3b286b01474ea73880,0xd9d1292224f6744421aca96e1322194e5b8443364a51d3b286b01474ea73880,0xd9d1292224f6744421acab661322194ed98443364a31d5b286b00c756a73880,0xd9d1292224f6744421aca96e1322194e5b8443364a31d5b286b00c756a73880,0xd8d1294226f6344621ad2b661324096ed98463325270d5b286b01c356a73880,0xd8d1294226f6344621ad296e1324096e5b8463325270d5b286b01c356a73880,0xd8d1294226f6344621ad2b661324096ed98463325250d7b286b01435ea73880,0xd8d1294226f6344621ad296e1324096e5b8463325250d7b286b01435ea73880,0xb951328486ee54463388995e129cc84a5784c90ac951e37286b01478da73880,0xb951328486ee544633889766129cc849d984c90ac974c5b286b01d316a73880,0xb951328486ee54463388995e129cc84a5784c90ac97153b286b01c54ea73880,0xb445b28486ed116633889726169cc849c985c90ac970d5b286b01c356a73880,0x52e1728486d4b856338899447a9cc84a511ec90ac950d7b286b01435ea73880,0xb951328486ee544633889766129cc849d984c90ac93157b286b00c55ea73880,0xd8c158a918f6305621ad2726169cc849c985c90ac97153b286b01c54ea73880,0xd44398a918f510e621ad2726169cc849c985c90ac97153b286b01c54ea73880,0xd8d118a918f6344621ad295e129cc84a5784c90ac970d5b286b01c356a73880,0xd8d118a918f6344621ad2766129cc849d984c90ac950d7b286b01435ea73880,0xd84358a918f610d621ad29447a9cc84a511ec90ac93157b286b00c55ea73880,0x336158a918ccd85621ad29447a9cc84a511ec90ac93157b286b00c55ea73880,0xd8c1694226f6305621ad2726169cc849c985c90ac97153b286b01c54ea73880,0xd443a94226f510e621ad2726169cc849c985c90ac97153b286b01c54ea73880,0xd8d1294226f6344621ad295e129cc84a5784c90ac970d5b286b01c356a73880,0xd8d1294226f6344621ad2766129cc849d984c90ac950d7b286b01435ea73880,0xd843694226f610d621ad29447a9cc84a511ec90ac93157b286b00c55ea73880,0x3361694226ccd85621ad29447a9cc84a511ec90ac93157b286b00c55ea73880,0xd8c1694226f630582a45b726169cc849c985c90ac97153b286b01c54ea73880,0xd443a94226f510e82a45b726169cc849c985c90ac97153b286b01c54ea73880,0xd8d1294226f634482a45b95e129cc84a5784c90ac970d5b286b01c356a73880,0xd8d1294226f634482a45b766129cc849d984c90ac950d7b286b01435ea73880,0xd843694226f610d82a45b9447a9cc84a511ec90ac93157b286b00c55ea73880,0x3361694226ccd8582a45b9447a9cc84a511ec90ac93157b286b00c55ea73880,0xb8c1724198ee305833652726169cc849c985c90ac97153b286b01c54ea73880,0xb443b24198ed10e833652726169cc849c985c90ac97153b286b01c54ea73880,0xb8d1324198ee34483365295e129cc84a5784c90ac970d5b286b01c356a73880,0xb8d1324198ee344833652766129cc849d984c90ac950d7b286b01435ea73880,0xb843724198ee10d8336529447a9cc84a511ec90ac93157b286b00c55ea73880,0x32e1724198ccb858336529447a9cc84a511ec90ac93157b286b00c55ea73880,0xd843694226f610d621ad2b445b28486ed11663388951e37286b01478da73880,0xd8c1694226f6305621ad252e1728486d4b8563388974c5b286b01d316a73880,0xd8c1694226f6305621ad252e1728486d4b8563388951d3b286b01474ea73880,0xd443a94226f510e621ad252e1728486d4b8563388951d3b286b01474ea73880,0xd843694226f610d621ad2b445b28486ed11663388931d5b286b00c756a73880,0x3361694226ccd85621ad2b445b28486ed11663388931d5b286b00c756a73880,0xb843726118ee10d83345a9445a9cc86a5116c98ac951e37286b01478da73880,0xb8c1726118ee30583345a526169cc8694985c98ac974c5b286b01d316a73880,0xb8c1726118ee30583345a526169cc8694985c98ac951d3b286b01474ea73880,0xb443b26118ed10e83345a526169cc8694985c98ac951d3b286b01474ea73880,0xb843726118ee10d83345a9445a9cc86a5116c98ac931d5b286b00c756a73880,0x32e1726118ccb8583345a9445a9cc86a5116c98ac931d5b286b00c756a73880,0xd8c1694226f630582a45bd8c16066b49c985a7321272617242b25c54ea73880,0xd443a94226f510e82a45bd443a066b49c985a7321272617242b25c54ea73880,0xd8d1294226f634482a45bd8d12066b4a5784a7321295e13242b25c356a73880,0xd8d1294226f634482a45bd8d12066b49d984a7321276613242b25435ea73880,0xd843694226f610d82a45bd8436066b4a511ea732129447b242b24c55ea73880,0x3361694226ccd8582a45b33616066b4a511ea732129447b242b24c55ea73880,0xd8c16941a8f630562a463d8c15886b49c985a7321272617242b25c54eca1ac0,0xd443a941a8f510e62a463d4439886b49c985a7321272617242b25c54eca1ac0,0xd8d12941a8f634462a463d8d11886b4a5784a7321295e13242b25c356ca1ac0,0xd8d12941a8f634462a463d8d11886b49d984a7321276613242b25435eca1ac0,0xd8436941a8f610d62a463d8435886b4a511ea732129447b242b24c55eca1ac0,0x33616941a8ccd8562a46333615886b4a511ea732129447b242b24c55eca1ac0]
def TriplesCodes := (((((codes3107 ++ codes3123) ++ codes3115) ++ ((codes3111 ++ codes3127) ++ codes3119)) ++ (((codes3109 ++ codes3125) ++ codes3117) ++ ((codes3113 ++ codes3129) ++ codes3121))) ++ ((((codes3108 ++ codes3124) ++ codes3116) ++ ((codes3112 ++ codes3128) ++ codes3120)) ++ (((codes3110 ++ codes3126) ++ codes3118) ++ (codes3114 ++ codes3122))))
end DiffWalk.Cat
namespace DiffWalk.Cat.Fast
open Pruned
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3107_1 : zip ((codes3107.take 38).take 19) ((sample3107.take 38).take 19) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3107_2 : zip ((codes3107.take 38).drop 19) ((sample3107.take 38).drop 19) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3107_3 : zip ((codes3107.drop 38).take 19) ((sample3107.drop 38).take 19) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3107_4 : zip ((codes3107.drop 38).drop 19) ((sample3107.drop 38).drop 19) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3107 : zip codes3107 sample3107 = true :=
  (split 38 codes3107 sample3107 (split 19 (codes3107.take 38) (sample3107.take 38) pass3107_1 pass3107_2) (split 19 (codes3107.drop 38) (sample3107.drop 38) pass3107_3 pass3107_4))
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3108_1 : zip ((codes3108.take 47).take 23) ((sample3108.take 47).take 23) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3108_2 : zip ((codes3108.take 47).drop 23) ((sample3108.take 47).drop 23) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3108_3 : zip ((codes3108.drop 47).take 24) ((sample3108.drop 47).take 24) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3108_4 : zip ((codes3108.drop 47).drop 24) ((sample3108.drop 47).drop 24) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3108 : zip codes3108 sample3108 = true :=
  (split 47 codes3108 sample3108 (split 23 (codes3108.take 47) (sample3108.take 47) pass3108_1 pass3108_2) (split 24 (codes3108.drop 47) (sample3108.drop 47) pass3108_3 pass3108_4))
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3109_1 : zip ((codes3109.take 25).take 12) ((sample3109.take 25).take 12) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3109_2 : zip ((codes3109.take 25).drop 12) ((sample3109.take 25).drop 12) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3109_3 : zip ((codes3109.drop 25).take 13) ((sample3109.drop 25).take 13) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3109_4 : zip ((codes3109.drop 25).drop 13) ((sample3109.drop 25).drop 13) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3109 : zip codes3109 sample3109 = true :=
  (split 25 codes3109 sample3109 (split 12 (codes3109.take 25) (sample3109.take 25) pass3109_1 pass3109_2) (split 13 (codes3109.drop 25) (sample3109.drop 25) pass3109_3 pass3109_4))
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3110_1 : zip ((codes3110.take 38).take 19) ((sample3110.take 38).take 19) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3110_2 : zip ((codes3110.take 38).drop 19) ((sample3110.take 38).drop 19) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3110_3 : zip ((codes3110.drop 38).take 19) ((sample3110.drop 38).take 19) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3110_4 : zip ((codes3110.drop 38).drop 19) ((sample3110.drop 38).drop 19) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3110 : zip codes3110 sample3110 = true :=
  (split 38 codes3110 sample3110 (split 19 (codes3110.take 38) (sample3110.take 38) pass3110_1 pass3110_2) (split 19 (codes3110.drop 38) (sample3110.drop 38) pass3110_3 pass3110_4))
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3111_1 : zip codes3111 sample3111 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3111 : zip codes3111 sample3111 = true :=
  pass3111_1
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3112_1 : zip codes3112 sample3112 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3112 : zip codes3112 sample3112 = true :=
  pass3112_1
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3113_1 : zip codes3113 sample3113 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3113 : zip codes3113 sample3113 = true :=
  pass3113_1
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3114_1 : zip codes3114 sample3114 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3114 : zip codes3114 sample3114 = true :=
  pass3114_1
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3115_1 : zip codes3115 sample3115 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3115 : zip codes3115 sample3115 = true :=
  pass3115_1
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3116_1 : zip codes3116 sample3116 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3116 : zip codes3116 sample3116 = true :=
  pass3116_1
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3117_1 : zip codes3117 sample3117 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3117 : zip codes3117 sample3117 = true :=
  pass3117_1
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3118_1 : zip codes3118 sample3118 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3118 : zip codes3118 sample3118 = true :=
  pass3118_1
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3119_1 : zip codes3119 sample3119 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3119 : zip codes3119 sample3119 = true :=
  pass3119_1
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3120_1 : zip ((codes3120.take 35).take 17) ((sample3120.take 35).take 17) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3120_2 : zip ((codes3120.take 35).drop 17) ((sample3120.take 35).drop 17) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3120_3 : zip ((codes3120.drop 35).take 18) ((sample3120.drop 35).take 18) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3120_4 : zip ((codes3120.drop 35).drop 18) ((sample3120.drop 35).drop 18) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3120 : zip codes3120 sample3120 = true :=
  (split 35 codes3120 sample3120 (split 17 (codes3120.take 35) (sample3120.take 35) pass3120_1 pass3120_2) (split 18 (codes3120.drop 35) (sample3120.drop 35) pass3120_3 pass3120_4))
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3121_1 : zip codes3121 sample3121 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3121 : zip codes3121 sample3121 = true :=
  pass3121_1
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3122_1 : zip codes3122 sample3122 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3122 : zip codes3122 sample3122 = true :=
  pass3122_1
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3123_1 : zip codes3123 sample3123 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3123 : zip codes3123 sample3123 = true :=
  pass3123_1
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3124_1 : zip codes3124 sample3124 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3124 : zip codes3124 sample3124 = true :=
  pass3124_1
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3125_1 : zip codes3125 sample3125 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3125 : zip codes3125 sample3125 = true :=
  pass3125_1
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3126_1 : zip ((codes3126.take 47).take 23) ((sample3126.take 47).take 23) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3126_2 : zip ((codes3126.take 47).drop 23) ((sample3126.take 47).drop 23) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3126_3 : zip ((codes3126.drop 47).take 24) ((sample3126.drop 47).take 24) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3126_4 : zip ((codes3126.drop 47).drop 24) ((sample3126.drop 47).drop 24) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3126 : zip codes3126 sample3126 = true :=
  (split 47 codes3126 sample3126 (split 23 (codes3126.take 47) (sample3126.take 47) pass3126_1 pass3126_2) (split 24 (codes3126.drop 47) (sample3126.drop 47) pass3126_3 pass3126_4))
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3127_1 : zip ((codes3127.take 40).take 20) ((sample3127.take 40).take 20) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3127_2 : zip ((codes3127.take 40).drop 20) ((sample3127.take 40).drop 20) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3127_3 : zip ((codes3127.drop 40).take 20) ((sample3127.drop 40).take 20) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3127_4 : zip ((codes3127.drop 40).drop 20) ((sample3127.drop 40).drop 20) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3127 : zip codes3127 sample3127 = true :=
  (split 40 codes3127 sample3127 (split 20 (codes3127.take 40) (sample3127.take 40) pass3127_1 pass3127_2) (split 20 (codes3127.drop 40) (sample3127.drop 40) pass3127_3 pass3127_4))
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3128_1 : zip ((codes3128.take 47).take 23) ((sample3128.take 47).take 23) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3128_2 : zip ((codes3128.take 47).drop 23) ((sample3128.take 47).drop 23) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3128_3 : zip ((codes3128.drop 47).take 24) ((sample3128.drop 47).take 24) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3128_4 : zip ((codes3128.drop 47).drop 24) ((sample3128.drop 47).drop 24) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3128 : zip codes3128 sample3128 = true :=
  (split 47 codes3128 sample3128 (split 23 (codes3128.take 47) (sample3128.take 47) pass3128_1 pass3128_2) (split 24 (codes3128.drop 47) (sample3128.drop 47) pass3128_3 pass3128_4))
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3129_1 : zip ((codes3129.take 40).take 20) ((sample3129.take 40).take 20) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3129_2 : zip ((codes3129.take 40).drop 20) ((sample3129.take 40).drop 20) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3129_3 : zip ((codes3129.drop 40).take 20) ((sample3129.drop 40).take 20) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3129_4 : zip ((codes3129.drop 40).drop 20) ((sample3129.drop 40).drop 20) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3129 : zip codes3129 sample3129 = true :=
  (split 40 codes3129 sample3129 (split 20 (codes3129.take 40) (sample3129.take 40) pass3129_1 pass3129_2) (split 20 (codes3129.drop 40) (sample3129.drop 40) pass3129_3 pass3129_4))
end DiffWalk.Cat.Fast
end
end

section
namespace DiffWalk.Pruned
def TriplesData : List Batch := (((((sample3107 ++ sample3123) ++ sample3115) ++ ((sample3111 ++ sample3127) ++ sample3119)) ++ (((sample3109 ++ sample3125) ++ sample3117) ++ ((sample3113 ++ sample3129) ++ sample3121))) ++ ((((sample3108 ++ sample3124) ++ sample3116) ++ ((sample3112 ++ sample3128) ++ sample3120)) ++ (((sample3110 ++ sample3126) ++ sample3118) ++ (sample3114 ++ sample3122))))

theorem TriplesVerified : Closed TriplesData :=
  (combine (combine (combine (combine (combine (close pass3107)
  (close pass3123))
  (close pass3115))
  (combine (combine (close pass3111)
  (close pass3127))
  (close pass3119)))
  (combine (combine (combine (close pass3109)
  (close pass3125))
  (close pass3117))
  (combine (combine (close pass3113)
  (close pass3129))
  (close pass3121))))
  (combine (combine (combine (combine (close pass3108)
  (close pass3124))
  (close pass3116))
  (combine (combine (close pass3112)
  (close pass3128))
  (close pass3120)))
  (combine (combine (combine (close pass3110)
  (close pass3126))
  (close pass3118))
  (combine (close pass3114)
  (close pass3122)))))
end DiffWalk.Pruned
end

section
namespace DiffWalk.Cat.Fast
open Pruned

theorem coversTriples : zip TriplesCodes TriplesData = true :=
  (append (append (append (append (append success3107
  success3123)
  success3115)
  (append (append success3111
  success3127)
  success3119))
  (append (append (append success3109
  success3125)
  success3117)
  (append (append success3113
  success3129)
  success3121)))
  (append (append (append (append success3108
  success3124)
  success3116)
  (append (append success3112
  success3128)
  success3120))
  (append (append (append success3110
  success3126)
  success3118)
  (append success3114
  success3122))))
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
def w3x0 : List Nat := readRelabels 37 0x901ad2306b4881ad2106b4801ad1f06b4781ad1d06b4701ad1b06b4681ad1906b4601ad1706b4581ad1506b4501ad1306b4481ad1106b4401ad0f06b4381ad0d06b4301ad0b06b4281ad0906b4201ad0706b4181ad0506b4101ad0306b4081ad0106b4001ad
def w3x1 : List Nat := readRelabels 55 0x3c3ad0e0eb4343ad0c0eb42c3ad0a0eb4243ad080eb41c3ad060eb4143ad040eb40c3ad020eb4043ad000eb52c1ad4a06b5241ad4806b51c1ad4606b5141ad4406b50c1ad4206b5041ad4006b4fc1ad3e06b4f41ad3c06b4ec1ad3a06b4e41ad3806b4dc1ad3606b4d41ad3406b4cc1ad3206b4c41ad3006b4bc1ad2e06b4b41ad2c06b4ac1ad2a06b4a41ad2806b49c1ad2606b4941ad
def w3x2 : List Nat := readRelabels 55 0x1183ad450eb5103ad430eb5083ad410eb5003ad3f0eb4f83ad3d0eb4f03ad3b0eb4e83ad390eb4e03ad370eb4d83ad350eb4d03ad330eb4c83ad310eb4c03ad2f0eb4b83ad2d0eb4b03ad2b0eb4a83ad290eb4a03ad270eb4983ad250eb4903ad230eb4883ad210eb4803ad1f0eb4783ad1d0eb4703ad1b0eb4683ad190eb4603ad170eb4583ad150eb4503ad130eb4483ad110eb4403ad
def w3x3 : List Nat := readRelabels 55 0x785ad1d16b4705ad1b16b4685ad1916b4605ad1716b4585ad1516b4505ad1316b4485ad1116b4405ad0f16b4385ad0d16b4305ad0b16b4285ad0916b4205ad0716b4185ad0516b4105ad0316b4085ad0116b4005ad5e0eb5743ad5c0eb56c3ad5a0eb5643ad580eb55c3ad560eb5543ad540eb54c3ad520eb5443ad500eb53c3ad4e0eb5343ad4c0eb52c3ad4a0eb5243ad480eb51c3ad
def w3x4 : List Nat := readRelabels 55 0x887ad211eb4807ad1f1eb4787ad1d1eb4707ad1b1eb4687ad191eb4607ad171eb4587ad151eb4507ad131eb4487ad111eb4407ad0f1eb4387ad0d1eb4307ad0b1eb4287ad091eb4207ad071eb4187ad051eb4107ad031eb4087ad011eb4007ad3216b4c45ad3016b4bc5ad2e16b4b45ad2c16b4ac5ad2a16b4a45ad2816b49c5ad2616b4945ad2416b48c5ad2216b4845ad2016b47c5ad
def w3x5 : List Nat := readRelabels 55 0x1cdad0636b414dad0436b40cdad0236b404dad0036b400bad0426b40c9ad0226b4049ad0026b52c7ad4a1eb5247ad481eb51c7ad461eb5147ad441eb50c7ad421eb5047ad401eb4fc7ad3e1eb4f47ad3c1eb4ec7ad3a1eb4e47ad381eb4dc7ad361eb4d47ad341eb4cc7ad321eb4c47ad301eb4bc7ad2e1eb4b47ad2c1eb4ac7ad2a1eb4a47ad281eb49c7ad261eb4947ad241eb48c7ad
def w3x6 : List Nat := readRelabels 55 0x21bad07eeb41dbad06eeb419bad05eeb415bad04eeb411bad03eeb40dbad02eeb409bad01eeb405bad00eeb401bad03e6b40d9ad02e6b4099ad01e6b4059ad00e6b4019ad02deb4097ad01deb4057ad00deb4017ad03d6b40d5ad02d6b4095ad01d6b4055ad00d6b4015ad004eb4071ad0146b4031ad0046b414fad04beb410fad03beb40cfad02beb408fad01beb404fad00beb400fad
def w3x7 : List Nat := readRelabels 55 0x1dad236eb48bbad226eb487bad216eb483bad206eb47fbad1f6eb47bbad1e6eb477bad1d6eb473bad1c6eb46fbad1b6eb46bbad1a6eb467bad196eb463bad186eb45fbad176eb45bbad166eb457bad156eb453bad146eb44fbad136eb44bbad126eb447bad116eb443bad106eb43fbad0f6eb43bbad0e6eb437bad0d6eb433bad0c6eb42fbad0b6eb42bbad0a6eb427bad096eb423bad
def w3x8 : List Nat := readRelabels 55 0xa7ad019eb4027ad0296b4065ad0096b4263ad088eb41e3ad068eb4163ad048eb40e3ad028eb4063ad008eb4521ad1386b44a1ad1186b4421ad0f86b43a1ad0d86b4321ad0b86b42a1ad0986b4221ad0786b41a1ad0586b4121ad0386b40a1ad0186b4021ad037eb40bfad027eb407fad017eb403fad007eb417dad0576b413dad0476b40fdad0376b40bdad0276b407dad0176b403dad
def w3x9 : List Nat := readRelabels 55 0xe67ad389eb4de7ad369eb4d67ad349eb4ce7ad329eb4c67ad309eb4be7ad2e9eb4b67ad2c9eb4ae7ad2a9eb4a67ad289eb49e7ad269eb4967ad249eb48e7ad229eb4867ad209eb47e7ad1e9eb4767ad1c9eb46e7ad1a9eb4667ad189eb45e7ad169eb4567ad149eb44e7ad129eb4467ad109eb43e7ad0e9eb4367ad0c9eb42e7ad0a9eb4267ad089eb41e7ad069eb4167ad049eb40e7ad
def w3x10 : List Nat := readRelabels 55 0x469ad10a6b43e9ad0ea6b4369ad0ca6b42e9ad0aa6b4269ad08a6b41e9ad06a6b4169ad04a6b40e9ad02a6b4069ad00a6b57a7ad5d9eb5727ad5b9eb56a7ad599eb5627ad579eb55a7ad559eb5527ad539eb54a7ad519eb5427ad4f9eb53a7ad4d9eb5327ad4b9eb52a7ad499eb5227ad479eb51a7ad459eb5127ad439eb50a7ad419eb5027ad3f9eb4fa7ad3d9eb4f27ad3b9eb4ea7ad
def w3x11 : List Nat := readRelabels 55 0x1229ad47a6b51a9ad45a6b5129ad43a6b50a9ad41a6b5029ad3fa6b4fa9ad3da6b4f29ad3ba6b4ea9ad39a6b4e29ad37a6b4da9ad35a6b4d29ad33a6b4ca9ad31a6b4c29ad2fa6b4ba9ad2da6b4b29ad2ba6b4aa9ad29a6b4a29ad27a6b49a9ad25a6b4929ad23a6b48a9ad21a6b4829ad1fa6b47a9ad1da6b4729ad1ba6b46a9ad19a6b4629ad17a6b45a9ad15a6b4529ad13a6b44a9ad
def w3x12 : List Nat := readRelabels 55 0xbabad2daeb4b2bad2baeb4aabad29aeb4a2bad27aeb49abad25aeb492bad23aeb48abad21aeb482bad1faeb47abad1daeb472bad1baeb46abad19aeb462bad17aeb45abad15aeb452bad13aeb44abad11aeb442bad0faeb43abad0daeb432bad0baeb42abad09aeb422bad07aeb41abad05aeb412bad03aeb40abad01aeb402bad50a6b53e9ad4ea6b5369ad4ca6b52e9ad4aa6b5269ad
def w3x13 : List Nat := readRelabels 55 0x1adad05b6b412dad03b6b40adad01b6b402dad5eaeb576bad5caeb56ebad5aaeb566bad58aeb55ebad56aeb556bad54aeb54ebad52aeb546bad50aeb53ebad4eaeb536bad4caeb52ebad4aaeb526bad48aeb51ebad46aeb516bad44aeb50ebad42aeb506bad40aeb4febad3eaeb4f6bad3caeb4eebad3aaeb4e6bad38aeb4debad36aeb4d6bad34aeb4cebad32aeb4c6bad30aeb4bebad
def w3x14 : List Nat := readRelabels 55 0xf6dad3cb6b4eedad3ab6b4e6dad38b6b4dedad36b6b4d6dad34b6b4cedad32b6b4c6dad30b6b4bedad2eb6b4b6dad2cb6b4aedad2ab6b4a6dad28b6b49edad26b6b496dad24b6b48edad22b6b486dad20b6b47edad1eb6b476dad1cb6b46edad1ab6b466dad18b6b45edad16b6b456dad14b6b44edad12b6b446dad10b6b43edad0eb6b436dad0cb6b42edad0ab6b426dad08b6b41edad
def w3x15 : List Nat := readRelabels 19 0x142dad4fb6b53adad4db6b532dad4bb6b52adad49b6b522dad47b6b51adad45b6b512dad43b6b50adad41b6b502dad3fb6b4fadad
end DiffWalk.Orbit
end

section
namespace DiffWalk.Orbit.Right
open DiffWalk.Cat
def dict3 : Tree := (.fork (.fork (.fork (.fork (.fork (.leaf codes3107) (.leaf codes3123)) (.leaf codes3115)) (.fork (.fork (.leaf codes3111) (.leaf codes3127)) (.leaf codes3119))) (.fork (.fork (.fork (.leaf codes3109) (.leaf codes3125)) (.leaf codes3117)) (.fork (.fork (.leaf codes3113) (.leaf codes3129)) (.leaf codes3121)))) (.fork (.fork (.fork (.fork (.leaf codes3108) (.leaf codes3124)) (.leaf codes3116)) (.fork (.fork (.leaf codes3112) (.leaf codes3128)) (.leaf codes3120))) (.fork (.fork (.fork (.leaf codes3110) (.leaf codes3126)) (.leaf codes3118)) (.fork (.leaf codes3114) (.leaf codes3122)))))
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
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x4 : Covers TriplesCodes Batch3.part4 := prove3 (W := w3x4) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x5 : Covers TriplesCodes Batch3.part5 := prove3 (W := w3x5) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x6 : Covers TriplesCodes Batch3.part6 := prove3 (W := w3x6) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x7 : Covers TriplesCodes Batch3.part7 := prove3 (W := w3x7) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x8 : Covers TriplesCodes Batch3.part8 := prove3 (W := w3x8) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x9 : Covers TriplesCodes Batch3.part9 := prove3 (W := w3x9) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x10 : Covers TriplesCodes Batch3.part10 := prove3 (W := w3x10) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x11 : Covers TriplesCodes Batch3.part11 := prove3 (W := w3x11) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x12 : Covers TriplesCodes Batch3.part12 := prove3 (W := w3x12) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x13 : Covers TriplesCodes Batch3.part13 := prove3 (W := w3x13) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x14 : Covers TriplesCodes Batch3.part14 := prove3 (W := w3x14) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x15 : Covers TriplesCodes Batch3.part15 := prove3 (W := w3x15) (by decide +kernel)
theorem covered3 : Covers TriplesCodes Batch3.candidates := by
  unfold Batch3.candidates Batch3.groups
  refine joinGroups pass3x0 ?_
  refine joinGroups pass3x1 ?_
  refine joinGroups pass3x2 ?_
  refine joinGroups pass3x3 ?_
  refine joinGroups pass3x4 ?_
  refine joinGroups pass3x5 ?_
  refine joinGroups pass3x6 ?_
  refine joinGroups pass3x7 ?_
  refine joinGroups pass3x8 ?_
  refine joinGroups pass3x9 ?_
  refine joinGroups pass3x10 ?_
  refine joinGroups pass3x11 ?_
  refine joinGroups pass3x12 ?_
  refine joinGroups pass3x13 ?_
  refine joinGroups pass3x14 ?_
  refine joinGroups pass3x15 ?_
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
    (univ.image (fun h (i : ↥(univ \ (univ.filter fun j : I => ¬j.val < 4))) => p h i)).card = 6 →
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
    (univ.image (fun h (i : ↥(univ \ (univ.filter fun j : I => ¬j.val < 4))) => p h i)).card = 6 →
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
    (hbig : (univ.image (fun h (i : ↥(univ \ T)) => P h i)).card = 6)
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
  have hbig' : (univ.image (fun h (i : ↥(univ \ (univ.filter fun j : I => ¬j.val < 4))) => rankedP u P h i)).card = 6 := by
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
  ¬∃ (P S:Fin 6→Equiv.Perm (Fin 7)) (X Y Z W:Fin 7→ℚ) (c:Fin 6→ℚ), let u := fun h i => Z i + Y (P h i); let U := fun i => X i + Y i; (∀ h i,X i + Y (P h i)=U (S h i))∧(∀ h i,Z i + W (P h i)=Z (S h i) + W (S h i))∧Injective X∧Injective Y∧Injective Z∧Injective W∧Injective (fun i => X i - Z i)∧6 ≤ (univ.image U).card∧Injective c∧(∀ h j,(∃ i,u h i=c j)↔j≠h)∧(∀ h g,h≠g→∀ i, ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u h a=u h i∧u h b=u h i)→(∃ b,u g b=u h i)→((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u g a=u h i∧u g b=u h i)→False)∧P 0=Equiv.refl _∧S 0=Equiv.refl _∧(∀ h i,(P h i).val < 3↔i.val < 3)∧(∀ i,P 1 i=i↔i.val < 3)∧(∀ i j:Fin 7,i < j→(i.val < 3↔j.val < 3)→(i.val < 3↔j.val < 3)→X i < X j)∧18 ≤ (univ.image (fun p:Fin 6 × Fin 7 => (p.2,P p.1 p.2))).card∧(∀ t:Fin 6→ℚ,∑ h,t h=0→(∀ i j,(∑ h,if P h i=j then t h else 0)=0)→∀ h,t h=0)∧let F := fun h g => univ.filter fun i => P h i=P g i; let D := fun h g => univ.filter fun i => P h i≠P g i; (∀ h g,h≠g→let C := ((univ.erase h).erase g).image c; Set.InjOn (u h) ↑(F h g)∧(F h g).image (u h) ⊆ C∧(F h g).card ≤ 4∧(C \ (F h g).image (u h)).card=(D h g).card - 3)∧(∃! p:Fin 7 × Fin 7,p.1 ∈ D 0 1∧p.2 ∈ D 0 1∧u 0 p.1=u 1 p.2)∧let T := ({0,1,2}:Finset (Fin 7)); let small := fun h (i:T) => P h i; let large := fun h (i:↥(univ \ T)) => P h i; let n := (univ.image small).card; 5 ≤ (univ.image large).card∧3 ≤ n∧n ≤ 5∧(∀ A:Finset (Fin 6),(∀ i ∈ A,∀ j ∈ A,small i=small j)→A.card ≤ 3)∧(n=5→∃ a b:Fin 3→Fin 7,Injective a∧Injective b∧(∀ i,a i ∈ T)∧(∀ i,b i ∈ T)∧(∀ σ:Equiv.Perm (Fin 3),σ≠Equiv.refl _→∃ h,∀ i,P h (a i)=b (σ i))∧(∀ i j,X (a i) + Y (b i)=X (a j) + Y (b j))∧Injective U∧univ.image U = (univ.filter (fun p:Fin 3 × Fin 3 => p.1≠p.2 ∨ p=(0,0))).image (fun p => X (a p.1) + Y (b p.2)))∧(univ.image large).card=6∧Injective U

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
    (pr : Profile 4 p s) (b : Balanced 4 s) (t : Large p)
    (h6 : (univ.image (major p)).card = 6) :
    ∃ xs : List H, xs.Nodup ∧ xs.length = 6 ∧ G.packed (xs.map f) ∈ out := by
  obtain ⟨xs,nd,cl,lo,hi,all⟩ := r.sort ok.ok pr b t
  have len : xs.length = 6 := by
    have hsub : univ.image (major p) ⊆ (univ.image f).image (fun i =>
      if hi : ∃ h, f h = i then major p (Classical.choose hi) else major p 0) := by
      intro x hx; obtain ⟨h,_,rfl⟩ := mem_image.mp hx
      have hex : ∃ k, f k = f h := ⟨h, rfl⟩
      refine mem_image.mpr ⟨f h, mem_image_of_mem _ (mem_univ _), ?_⟩
      rw [dif_pos hex]
      have hr : Placed p s (Classical.choose hex) (G.get (f h)) := by
        have := r.row (Classical.choose hex)
        rwa [Classical.choose_spec hex] at this
      exact large_eq hr (r.row h)
    have hge : 6 ≤ (univ.image f).card := by
      calc 6 = (univ.image (major p)).card := h6.symm
        _ ≤ ((univ.image f).image _).card := card_le_card hsub
        _ ≤ (univ.image f).card := card_image_le
    have hxs_card : xs.length = (univ.image f).card := by
      have hnodup : (xs.map f).Nodup := cl.1.imp ne_of_lt
      have hsub2 : (xs.map f).toFinset = univ.image f := by
        ext i; simp only [List.mem_toFinset, mem_image, mem_univ, true_and]
        exact ⟨fun hi => by obtain ⟨h,_,e⟩ := List.mem_map.mp hi; exact ⟨h,e⟩, fun ⟨h,e⟩ => e ▸ all h⟩
      rw [← List.length_map (f:=f), ← List.toFinset_card_of_nodup hnodup, hsub2]
    omega
  refine ⟨xs,nd,len,?_⟩
  rw [← ok.output]
  have hS : xs.map f ∈ S := by
    rw [← ok.all6, ← ok.all5]; exact cl.extend (by rw [List.length_map, len])
  exact List.mem_map.mpr ⟨_, hS, rfl⟩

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
    (hbig : (univ.image (major p)).card = 6)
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
  choose u bound rows using ok.place f hs
  have r : Realized p s G u := ⟨bound,rows⟩
  obtain ⟨xs,nd,len,hit⟩ := r.enter ok f b t hbig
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
    (hbig : (univ.image (major p)).card = 6)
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
    (hbig : (univ.image (major p)).card = 6)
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

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := J.Cut.Projected.Batch3.proved_three
