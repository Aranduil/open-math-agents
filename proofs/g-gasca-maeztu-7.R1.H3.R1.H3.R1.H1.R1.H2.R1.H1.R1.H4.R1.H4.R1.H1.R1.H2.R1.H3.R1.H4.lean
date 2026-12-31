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

Leaf `H4` of `g-gasca-maeztu-7.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H3.R1` (`|image large| = 6`, `¬ Injective U`).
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
def part0 : List Nat := readTables 16 0x6c36c706a0680651bf6c36c706a0680652b36c36c741b4194161196c36c741b4194161ef6c16c40690660631c06c16c40690660632b56c16c441a41741411b6c16c441a4174141f06c66c006a0631bf1c06c66c006a0632b32b56c66c041b41411911b6c66c041b4141ef1f06c56c20690651bf1c06c56c20690652b32b56c56c241a41611911b6c56c241a4161ef1f0
def part1 : List Nat := readTables 8 0x78677470c70525024d78677470c7053ac3a95cf5c10ad0b505505328127364164921020e3323241901992f42f17a779571b7224844817a779575475b25024d67b66d60260b3ac3a9
def part2 : List Nat := readTables 55 0x6fa14045244f0fd1006cc41d06f06c0210246f214045244f0fd10042141d06f06c02102414414045244f0fd10054253e5375342d62dc54253e5375341202dc54253e5375342d612654253e5375341201266ce41d07006c0210246f414045344f0fd1006ce43107006c00c0106f422d45344f1d51d94314260a209c00c01022d2225f55ef1d51d931230770a7012d62dc4d54ca70a70112012642141d0a109f0210241441405f45f20fd1001c61c57097041c31c44c54c47097041f11f27867764ca70c70145978677630770c70114e7744e070e70b70546a77431d70e70b70515f7817744d570a70546078177431270a7051552c12b90a009d01501739538d5f35f035935b4d54ca70670245946031230770670214e1557864df70c70770346978631c70c70770315e3323240a309e01a01967b66d5f65f135e35d7a779570e70346a4697a779570e70315f4697a779570e70346a15e7a779570e70315f15e78677670c7012f42f178677670c70148448178677670c70125048178677670c70148424d78677670c70125024d78677670c7013ac3a978177470a7052f42f178177470a70548448178177470a70525048178177470a70548424d78177470a70525024d78177470a7053ac3a978677470c7052f42f178677470c70548448178677470c70525048178677470c70548424d
def part3 : List Nat := readTables 55 0x6c843142607000c0106ee22d2224531d51d96ca6c842106b0210246f06ee14444e0fd1006d56c843106b00c0106fb6ee22d44e1d51d96d56c842606b00c0106fb6ee22244e1d51d96ca6c842606b00c0106f06ee22244e1d51d96d543142606b00c0106fb22d22244e1d51d96c843142606b00c0106ee22d22244e1d51d96ca42106f06b0210246f014445244e0fd1006ca42606f06b00c0106f022245244e1d51d96d56c807006b00c0106d56c807006b0210246fb6ee45344e0fd1006fb6ee45344e1d51d96d543107006b00c0106fb22d45344e1d51d96c843107006b00c0106ee22d45344e1d51d96d542607006b00c0106fb22245344e1d51d96c842607006b00c0106ee22245344e1d51d943142607006b00c01031230707006b00c01022d22245344e1d51d94d54ca45344e1d51d96d46cc42106c0210246fa6f214444f0fd1006d46cc41d06c0210246fa6f214044f0fd1006ce6cc41d06c0210246f46f214044f0fd1006d442141d06c0210246fa14414044f0fd1006cc42141d06c0210246f214414044f0fd1006ce6cc43106c00c0106f46f222d44f1d51d96d46cc06f06c00c0106d46cc06f06c0210246fa6f245244f0fd1006fa6f245244f1d51d96d442106f06c0210246fa14445244f0fd1006cc42106f06c0210246f214445244f0fd1006d441d06f06c021024
def part4 : List Nat := readTables 55 0x6fa6f06ee1440fd1006fa6f06ee1442d62dc6d46ca6c842112012609608f08d41d0210246d56ce6cc41d0210245a259b5991400fd1006fb6f46f21400fd1006fb6f46f21402d62dc6d56ce6cc41d12012609508d42141d0210246d46cc42141d0210245a15991441400fd1006fa6f21441400fd1006fa6f21441402d62dc6d46cc42141d12012609608f08d43100c0106d56ce6cc43100c01073272f72d3120d80dc73272f72d4d51c91cd5a259b59922d1d51d96fb6f46f222d1d51d909508b08942600c0106d46ca6c842600c01073172c72b3070d80dc73172c72b4ca1c91cd5a15975952221d51d96fa6f06ee2221d51d909608943142600c0106d56c843142600c01073272b3123070d80dc73272b4d54ca1c91cd5a259522d2221d51d96fb6ee22d2221d51d96d46ca42106f0210246fa6f01444520fd1006d46cc42106f0210246fa6f21444520fd1006d46cc41d06f0210246fa6f21404520fd1006d442141d06f0210246fa1441404520fd1006cc42141d06f0210246f21441404520fd1006d46ca42606f00c0106fa6f02224521d51d96d56ce41d0700210246fb6f41404530fd1006d56ce43107000c0106fb6f422d4531d51d96d56c843107000c0106fb6ee22d4531d51d96d56c842607000c0106fb6ee2224531d51d96d543142607000c0106fb22d2224531d51d9
def part5 : List Nat := readTables 55 0x6cc42141d06f06c0216f214414045244f0fd6ce6d841d07006c0216f46fe14045344f0fd6ce6d841d06e06c0216f46fe14045144f0fd6ce6d807006e06c00c6ce6d807006e06c0216f46fe45345144f0fd6f46fe45345144f1d56ce41d07006e06c0216f414045345144f0fd6d841d07006e06c0216fe14045345144f0fd6d46cc42141d06f0246fa6f21441404521006d56c84314260700106fb6ee22d2224531d96ca6d142106f06d0246f06f71444524501006d56c843142606b0106fb6ee22d22244e1d96ca6d142106f06b0246f06f714445244e1006d56c843107006b0106fb6ee22d45344e1d96d56c842607006b0106fb6ee22245344e1d96d543142607006b0106fb22d22245344e1d96c843142607006b0106ee22d22245344e1d96ca6d142106d06b0246f06f714445044e1006ca6d106f06d06b0106ca6d106f06d06b0246f06f745245044e1006f06f745245044e1d96ca42106f06d06b0246f014445245044e1006d142106f06d06b0246f714445245044e1006d46cc42141d06c0246fa6f214414044f1006d46cc42106f06c0246fa6f214445244f1006d46cc41d06f06c0246fa6f214045244f1006d442141d06f06c0246fa14414045244f1006cc42141d06f06c0246f214414045244f10009508b0894210210246d46ca6c84210210245a15975951440fd100
def part6 : List Nat := readTables 48 0x73272b31230700100073272b4d54ca00100073272b3123070d70d673272b4d54ca0d70d673172d1c61c500300273172d4c54c41c81c76fa6f21441402d22d16d46cc42141d04003f0960892c12b90090045a259539538d34133c6fb6ee22d22245344e6d56c843142607006b08b0921c200800600459759e37134033e33c6f06f714445245044e6ca6d142106f06d06b09508d1c21c10080055a159937137034033d6fa6f214414045244f6d46cc42141d06f06c08f0991c100900700559b5a537034133f33d6f46fe14045345144f6ce6d841d07006e06c6d46cc42141d06f0216fa6f21441404520fd6d56c843142607000c6fb6ee22d2224531d56ce6d841d07006e0216f46fe1404534510fd6d56c843142606b00c6fb6ee22d22244e1d56d56c843107006b00c6fb6ee22d45344e1d56d56c842607006b00c6fb6ee22245344e1d56d543142607006b00c6fb22d22245344e1d56c843142607006b00c6ee22d22245344e1d56d46cc42141d06c0216fa6f214414044f0fd6d46cc42106f06c0216fa6f214445244f0fd6d46cc41d06f06c0216fa6f214045244f0fd6d442141d06f06c0216fa14414045244f0fd
def part7 : List Nat := readTables 26 0x5e35d85d61a310f10d5074fa4f81a310f10d3e43d93d76503853836926856836503853835e35d85d61a410f10d5074fa4f81a410f10d3e43d93d76513853836926856836513853835e35d81a31a410f10d5074fa1a31a410f10d3e43d96506513853836926856506513853835e35d61a31a410f10d5074f81a31a410f10d3e43d76506513853836926836506513853835d85d61a31a410f10d4fa4f81a31a410f10d3d93d765065138538368568365065138538361f6171a31a413713529228a65065121a2187b57b17657674bc4ba7b57b17657672664ba7b57b17657674bc2647b57b1765767266264
def part8 : List Nat := readTables 55 0x5074fa4f81a31a410f3e43d93d76506513856926856836506513855e35d85d629228a1e65074fa4f829228a1e63e43d93d761f61736969268568361f6173695074fa4f829228a4ba69268568361f6172645e35d85d61a31a410d5074fa4f81a31a410d3e43d93d76506513836926856836506513837a078f71e70f10f10d5ca5be19418513713527c2706065f721a2187a078f7577483853837a078f7577484bc4ba7a078f71e70f2662645e35d618e18610f10d5074f818e18610f10d7bc7b67187101371357bc7b675174921a2183e43d76005f83853836926836005f83853835e35d85d62921e71e65074fa4f82921e71e63e43d93d761f36a36969268568361f36a3695074fa4f82924bc4ba69268568361f2662645e35d85d628a1e71e65074fa4f828a1e71e63e43d93d761736a36969268568361736a3695074fa4f828a4bc4ba6926856836172662645e35d829228a1e71e65074fa29228a1e71e63e43d961f61736a36969268561f61736a3695074fa29228a4bc4ba69268561f6172662645e35d629228a1e71e65074f829228a1e71e63e43d761f61736a36969268361f61736a3695074f829228a4bc4ba69268361f6172662645d85d629228a1e71e64fa4f829228a1e71e63d93d761f61736a36968568361f61736a3694fa4f829228a4bc4ba68568361f617266264
def part9 : List Nat := readTables 55 0x32e3221862ee2e70f967766b5f83a639f3627a079274924723a4ab7a079271047b46e16432218e1862ee2e70f966b6005f83a639f36279275174924723a4ab79271871047b46e1642c22bb18e1860f80f939638f6005f83613624d64cc7517494aa4ab3133097187101631645e35d618e1860f80f95074f818e1860f80f93e43d76005f83613626926836005f836136232218e1862ee0f80f966b6005f83a63613627927517492474aa4ab79271871047b16316432218e1862e70f80f966b6005f839f36136279275174923a4aa4ab79271871046e16316432218e2ee2e70f80f966b6003a639f36136279275124723a4aa4ab79271847b46e1631643221862ee2e70f80f966b5f83a639f36136279274924723a4aa4ab79271047b46e16316418e1862ee2e70f80f96005f83a639f36136275174924723a4aa4ab71871047b46e16316432519b1911872f50fa66e60d6035f93ad36379675d75574a2514ac79672471c71148516533332619d1870fb0fa67c66f60f5f93643637a879775e74a4ad4ac7a87977257111661655e35d85d619c1920fc5074fa4f819c1920fc3e43d93d760e60436569268568360e6043655e35d85d629228a1e75074fa4f829228a1e73e43d93d761f61736a69268568361f61736a5074fa4f829228a4bc69268568361f6172665e35d85d61a31a410f
def part10 : List Nat := readTables 55 0x77e4d64654561dd1de76831315a14b0f60f77684d64654561dd1de77e30915a14b0f60f777e4cc4654561dd1de76830915a14b0f60f77684cc4654561dd1de43242815a14b0f60f731330915a14b0f60f722e2244654561dd1de4d64cc4654561dd1de77d76c15714c0f60f717b1734624571041065b45ac15714c10410677d76c4624571dd1de4324281941850f60f722e2246065f71dd1de3133097577482fb2fc4d64cc71e70f12d12e5ca5be1941850f60f732e3211941850f60f727c2706065f71dd1de67766a6065f71dd1de17c17517347b0f60f777e76f76c47b0f60f75b55ae5ac2471dd1de77e76f76c2471dd1de4fa19418547b0f60f76856065f72471dd1de17b17116f46e0f60f777d76a76846e0f60f75b45aa5a823a1dd1de77d76a76823a1dd1de4fa19418546e0f60f76856065f723a1dd1de4fa19447b46e0f60f768560624723a1dd1de4fa18547b46e0f60f76855f724723a1dd1de19418547b46e0f60f778a78932031f0f60f76065f724723a1dd1de78a7894e34e21dd1de32232118e2ee2e70f866b66a6003a639f36179278f75124723a4aa79278f71847b46e16332218e1862ee2e70f866b6005f83a639f36179275174924723a4aa79271871047b46e16333419d19a18b2f20fb67d60f60c5fd3aa3647aa75e75c74e24e4ad7aa725723715482166
def part11 : List Nat := readTables 55 0x77e76831330915a0f777e7684d64cc4651de76a77730815714f0f776a7774cb46245a1de77e76831330914b0f777e7684d64cc4561de76a77730815714b0f776a7774cb4624561de77e76831315a14b0f777e7684d64654561de77e76830915a14b0f777e7684cc4654561de77e31330915a14b0f777e4d64cc4654561de76831330915a14b0f77684d64cc4654561de76a77730814f14b0f776a7774cb45a4561de76a77715714f14b0f717117846245a4561065aa5b115714f14b10676a77746245a4561de76a30815714f14b0f776a4cb46245a4561de77730815714f14b0f77774cb46245a4561de5074fa18547b46e0f76926855f724723a1de4fa19418547b46e0f76856065f724723a1de17c16f4324280f60f777e7683133090f60f75b55a822e2241dd1de77e7684d64cc1dd1de77e76831315a0f60f777e7684d64651dd1de77e76830915a0f60f777e7684cc4651dd1de77e31330915a0f60f777e4d64cc4651dd1de76831330915a0f60f77684d64cc4651dd1de77e76831314b0f60f777e7684d64561dd1de77e76830914b0f60f777e7684cc4561dd1de77e31330914b0f60f777e4d64cc4561dd1de76831330914b0f60f77684d64cc4561dd1de77e76815a14b0f60f717c16f4654561041065b55a815a14b10410677e7684654561dd1de77e31315a14b0f60f7
def part12 : List Nat := readTables 55 0x76f78231515a15614c1791722c72bc0e90e45b25ab39b39034b34677876b4dc4cd46345b73f7372342254a449e6e56dd43842907b07577876b31930a1581505ca5be0b00a405004927c27064463820b20432e3211941852ee2e77a078f71e70f47b46e7a078f75774824723a67766a6065f73a639f5e35d60ab0a503202c5074f80ab0a503202c3e43d763f63937837269268363f6393783725074f818e18647b46e6926836005f824723a5e35d85d60b60ae0355074fa4f80b60ae0353e43d93d764a64237b69268568364a64237b5074fa4f819c19248669268568360e60425277e76831330915a0f677e7684d64cc4651dd76f78231515a1560f676f7824d84654611dd77e76831330914b0f677e7684d64cc4561dd77e76831315a14b0f677e7684d64654561dd77e76830915a14b0f677e7684cc4654561dd77e31330915a14b0f677e4d64cc4654561dd76831330915a14b0f67684d64cc4654561dd76f78231515a14c0f676f7824d84654571dd76f78231515614c0f676f7824d84614571dd76f78215a15614c0f617517e4654614571045ae5b715a15614c10476f7824654614571dd76f31515a15614c0f676f4d84654614571dd78231515a15614c0f67824d84654614571dd4fa4f819447b46e0f668568360624723a1dd4fa19418547b46e0f66856065f724723a1dd
def part13 : List Nat := readTables 39 0x670642b42b600b00a53052f2b42b600b00a41841511a11c0f50f453253111a11c0f50f409709042341e00b00a6d66cf42341e00b00a5a359c1461410f50f46fc6f51461410f50f408c08a42241c00b00a6cb6c942241c00b00a59859614513f0f50f46f16ef14513f0f50f477e76831330900b00a77e7684d64cc00b00a77e7683133090f50f477e7684d64cc0f50f478376931930a01100d17f1704384290dd0d95b85a92342251ce1ca7837694dc4cd1da1d678376931930a2dd2d87837694dc4cd12712217c16f2c22bb0ea0e05b55a839638f34c34277e7684d64cc46545674273522e2244a549a6e86db43242807c07177e76831330915a14b1711782ba0e80e30e05aa5b138e34a34534276a7774cb46245a45673673e2234a349d49a6dc6e442707a07407176a77730815714f14b17517e2c40ea0e70e15ae5b739834c34934376f7824d846546145773a7442304a54a249b6e06ea43407c079072
def part14 : List Nat := readTables 35 0x7a179824823d1f81f97a171f47c4711071087a175824823d1f81f979871f47c47110710879875824823d1f81f97a171247c4711071087a174b24823d1f81f979871247c47110710879874b24823d1f81f919518847c47110710871f71247c4711071086075fa24823d1f81f975874b24823d1f81f97a979b72671611010e5d05c519e18c1381362822776105fe21b2197a979b75f74f3863847a979b75f74f4bd4bb7a979b7267162672657a179871f7121fb1fa7a179875874b1fb1fa7a179871f71238a3897a179875874b38a3895e45d92932881fb1fa5084fb2932881fb1fa3e53da62061538a38969368662061538a3895de5dc28e28c1fb1fa50250028e28c1fb1fa3df3dd61b61938a38968d68b61b61938a38962d62829b29e1fb1fa51e51b29b29e1fb1fa3f53f065265538a3896a96a665265538a389
def part15 : List Nat := readTables 55 0x17d17443342c1071086e96de43342c1071085b65ad22f2281f81f974373822f2281f81f96d043342c15b1071086f622f2284661f81f95cb5c05bf15b1071087a179379015b10710827d2722714661f81f97a17937904661f81f96d043342c14d1071086f622f2284581f81f95cc5c35c214d1071087a279979814d10710827e2752744581f81f97a27997984581f81f96d043315b14d1071086f622f4664581f81f96d042c15b14d1071086f62284664581f81f943342c15b14d10710854654553a53910710822f2284664581f81f954654553c53b1f81f943342c19518810710822f2286075fa1f81f931430d75874b2fd2fe4d74d071f7122022035cb5c21951881071087a179871f71210710827d2746075fa1f81f97a179875874b1f81f97a179871f47c1071087a17987582481f81f97a179871247c1071087a179874b2481f81f97a171f71247c1071087a175874b2481f81f979871f71247c10710879875874b2481f81f97a279047f46f10710827e27147f46f1e01e25cc5bf24b23b1e01e27a279024b23b1f81f97a179871f4711071087a179875823d1f81f97a17987124711071087a179874b23d1f81f97a171f7124711071087a175874b23d1f81f979871f71247110710879875874b23d1f81f97a179847c47110710827d27447c4711e01e25cb5c224823d1e01e2
def part16 : List Nat := readTables 55 0x7a179875874b2481f87997a471347f4791077997a474c24b2451f87a179871f7124711077a179875874b23d1f87a179871f47c4711077a179875824823d1f87a179871247c4711077a179874b24823d1f87a171f71247c4711077a175874b24823d1f879871f71247c47110779875874b24823d1f87997a471347f4711077997a474c24b23d1f87997a47134794711077997a474c24523d1f87997a447f47947110727527f47f4794711e05c35cd24b24523d1e07997a424b24523d1f879971347f47947110779974c24b24523d1f87a471347f4794711077a474c24b24523d1f86d06cd43315b14d1086f66f322f4664581f96d043342c15b14d1086f622f2284664581f97a179871f71247c1087a179875874b2481f979379c71947c47210879379c75224823e1f979379c71947c46f10879379c75224823b1f979379c71947246f10879379c75223e23b1f979379c47c47246f10827227847c47246f1e25c05c624823e23b1e279379c24823e23b1f979371947c47246f10879375224823e23b1f979c71947c47246f10879c75224823e23b1f97a179871f7124711087a179875874b23d1f97a179871f47c4711087a179875824823d1f97a179871247c4711087a179874b24823d1f97a171f71247c4711087a175874b24823d1f979871f71247c47110879875874b24823d1f9
def part17 : List Nat := readTables 55 0x77030c15b14d2e32e57704cf4664581fe20043542b07d0730270292312274a649c1f31f531630c15b14d2e32e54d94cf4664581fe20043542b0b10a602702923122764563a1f31f531630c71f7122e32e54d94cf75874b1fe2006e643942e42a07602a74023522a22649f1f677931a30f30b1512e67794dd4d24ce45c2016e243a43642d07e02873c2362322294a71f477231b31730e15c2e47724de4da4d14671ff6eb6df43942d02a0287457392352291f61f478476e31a30e2e62e478476e4dd4d12011ff09809108e43c43b02b6d76d06cd43c43b02b5a459d59a2382371f76fd6f66f32382371f75c05c60ac05104c04a27227864020c20720532332a18f2ef2ea2e879379c71947c47246f79379c75224823e23b66c6736013a73a23a05cb5c20b10a605104b27d27464563a20c20632f3271951882ef2e97a179871f71247c4717a179875874b24823d6786706075fa3a73a15c35cd0a705204f04b27527f63b20d20a2063283301892f02ed2e97997a471347f4794717997a474c24b24523d6716795fb3a83a53a15d15c40b70a905605428327664b63d21120f33532919e18c2f62f37ab79a7267164874837ab79a75f74f25324f67e6726105fe3ae3ab6d76d042c15b14d1076fd6f62284664581f86d043342c15b14d1076f622f2284664581f87a179871f71247c107
def part18 : List Nat := readTables 55 0x77f76d4d74d01db1d777f76d31430d2e02d977f76d4d74d012a12309808e2c52bd0180146d76cd2c52bd0180145a459a39939135c3586fd6f339939135c3586fd6f32312274664586d76cd43542b15b14d17d1742c32be0eb0e25b65ad39739234d34477f76d4d74d046645874373822f2284a649c6e96de43342c07d07377f76d31430d15b14d09809108e2c92c801b6d76d06cd2c92c801b5a459d59a39d39c35f6fd6f66f339d39c35f6fd6f66f323823746b6d76d06cd43c43b1606e96e142b07d07302774373b2274a649c1f377f77030c15b14d2e377f7704cf4664581fe6e143542b07d07302773b2312274a649c1f377031630c15b14d2e37704d94cf4664581fe6e16de43507d07302973b7382314a649c1f577076d31615b14d2e577076d4d94664582006e143542b07d07302973b2312274a649c1f577031630c15b14d2e57704d94cf46645820009808e43542b0270296d76cd43542b0270295a459a2312271f31f56fd6f32312271f31f56e143542b07d02702973b2312274a61f31f577031630c15b2e32e57704d94cf4661fe2006e143542b07302702973b23122749c1f31f577031630c14d2e32e57704d94cf4581fe2006e143507d07302702973b2314a649c1f31f577031615b14d2e32e57704d94664581fe2006e142b07d07302702973b2274a649c1f31f5
def part19 : List Nat := readTables 55 0x6fd6f66f31422e02d96d76d06cd41f12a12309809142441f0250226d76d042441f0250225a459d1471421010fe6fd6f61471421010fe6fd6f61471422e02d96d76d042441f12a12309808e42441f0250226d76cd42441f0250225a459a1471421010fe6fd6f31471421010fe6fd6f31471422e02d96d76cd42441f12a12309108e42441f0250226d06cd42441f02502259d59a1471421010fe6f66f31471421010fe6f66f31471422e02d96d06cd42441f12a12309809108e2b701200e6d76d06cd2b701200e5a459d59a1fc1db1d76fd6f66f31fc1db1d709809108e2b801200e6d76d06cd2b801200e5a459d59a1fd1db1d76fd6f66f31fd1db1d70980912b72b801200e6d76d02b72b801200e5a459d1fc1fd1db1d76fd6f61fc1fd1db1d709808e2b72b801200e6d76cd2b72b801200e5a459a1fc1fd1db1d76fd6f31fc1fd1db1d709108e2b72b801200e6d06cd2b72b801200e59d59a1fc1fd1db1d76f66f31fc1fd1db1d71471422b72b80de0da42441f1fc1fd1cf1cb5445403033062e02d954454030330612a2d95445403033062e012354454030330612a12309808e43542b01200e6d76cd43542b01200e73372e31630c0de0da73372e4d94cf1cf1cb5a459a2312271db1d76fd6f32312271db1d777f76d31430d01200e17d17443342c0de0da5b65ad22f2281cf1cb
def part20 : List Nat := readTables 30 0x9809108e42441f0256d76d06cd42441f0255a459d59a1471421016fd6f66f31471421016fd6f66f31471422e06d76d06cd42441f12a09809108e2b72b80126d76d06cd2b72b80125a459d59a1fc1fd1db6fd6f66f31fc1fd1db09809108e42441f0226d76d06cd42441f0225a459d59a1471420fe6fd6f66f31471420fe6fd6f66f31471422d96d76d06cd42441f12309809108e2b72b800e6d76d06cd2b72b800e5a459d59a1fc1fd1d76fd6f66f31fc1fd1d709809108e4240250226d76d06cd4240250225a459d59a1471010fe6fd6f66f31471010fe6fd6f66f31472e02d96d76d06cd42412a12309809108e41f0250226d76d06cd41f0250225a459d59a1421010fe6fd6f66f31421010fe
def part21 : List Nat := readTables 3 0x7bd7b975974d21f21e7bd7b97207143bc3bb7bd7b975974d3bc3bb
def part22 : List Nat := readTables 55 0x50c4f949148c10910b50c4f949148c1e31e56976843ca3c53663686976843ca3c537f38150c28f49148c1e31e569761c3ca3c53663684f928f49148c1e31e568461c3ca3c536636850c28949148c1e31e56976163ca3c53663684f928949148c1e31e56846163ca3c536636828f28949148c1e31e561c6163ca3c53663687b47b04f74f24b24b67b47b04f74f225c4b67b47b04f74f24b22607b47b04f74f225c26050b50119648d10910b69668c6083c637f38150b50118a48d10910b69668c5fc3c637f38150350118a48d10910b68e68c5fc3c637f38150b19618a48d10910b6966085fc3c637f38150119618a48d10910b68c6085fc3c637f38150350128f48d1e31e568e68c61c3c636636850b50149048d10910b50b50149048d1e31e569668c3c93c636636869668c3c93c637f38150b19649048d10910b6966083c93c637f38150119649048d10910b68c6083c93c637f38150b18a49048d10910b6965fc3c93c637f38150118a49048d10910b68c5fc3c93c637f38119618a49048d10910b72071449048d10910b6085fc3c93c637f38175974d3c93c637f38150318a49148d10910b68e5fc3ca3c637f38150328f49148d1e31e568e61c3ca3c63663687be7b772a72913c13b7be7b778c78b3ba3b950c4f928f2894c14c069768461c6163cc3cb7bd7b972071421f21e
def part23 : List Nat := readTables 55 0x50b4fc4f92891e31e53e73db3d861636636869668768461636636850b4fc4f92894b24b669668768461625c26044343e28f2891e31e53c23bd61c6163663684eb4e478c78b4c64c84eb4e472a7291671695e75d728f2891e31e550c4f928f2891e31e53e83d861c61636636869768461c61636636850c4f928f2894b24b669768461c61625c26050b4fc19649010910b6966876083c937f38150b50119649010910b69668c6083c937f38150b50118a49010910b69668c5fc3c937f38150b19618a49010910b6966085fc3c937f38150119618a49010910b68c6085fc3c937f38150b4fc2894901e31e56966876163c936636850c50318a49110910b69768e5fc3ca37f38150c50328f4911e31e569768e61c3ca36636850c4f928f4911e31e569768461c3ca36636850c4f92894911e31e56976846163ca36636850c28f2894911e31e569761c6163ca3663684f928f2894911e31e568461c6163ca3663684fc4f919648c10910b6876846083c537f38150c4f928f48c1e31e569768461c3c536636850c4f928948c1e31e56976846163c53663684fc4f928948c1e31e56876846163c536636850c28f28948c1e31e569761c6163c53663684f928f28948c1e31e568461c6163c53663684fc19649048c10910b6876083c93c537f3814fc28949048c1e31e56876163c93c5366368
def part24 : List Nat := readTables 55 0x50c4f928949148c1e56976846163ca3c536850c28f28949148c1e569761c6163ca3c53684f928f28949148c1e568461c6163ca3c53684fc50928948e48c1e56876946163c73c53684fc50949048e48c10b4fc50949048e48c1e56876943c93c73c53686876943c93c73c53814fc28949048e48c1e56876163c93c73c536850928949048e48c1e56946163c93c73c536850b50119618a48d10b69668c6085fc3c638150b50119649048d10b69668c6083c93c638150b50118a49048d10b69668c5fc3c93c638150b19618a49048d10b6966085fc3c93c638150119618a49048d10b68c6085fc3c93c63815e65da5d719610910b50b4fc4f919610910b7bd7b87b77201311337bd7b87b77592142163e73db3d860837f38169668768460837f3815e75df5dd18a10910b50c50350118a10910b7be7ba7b97141311337be7ba7b974d2142163e83e03de5fc37f38169768e68c5fc37f38144244019618a10910b3c13bf6085fc37f3814ea4e775974d4b24b64ea4e772071425c2605e65dd19618a10910b50b50119618a10910b7bd7b97207141311337bd7b975974d2142163e73de6085fc37f38169668c6085fc37f3815e75df5dd28f1e31e550c50350128f1e31e53e83e03de61c36636869768e68c61c36636850c50350128f4b24b669768e68c61c25c2605e65da5d72891e31e5
def part25 : List Nat := readTables 55 0x69668c6085fc3c93c65df5e80be05e05c05a3e03e96603b83b63b450350d28f49148f48d68e69861c3ca3c83c650b50119618a49010969668c6085fc3c937f50c4f928f2894911e369768461c6163ca36650350d28f49148f1e368e69861c3ca3c836650c4f928f28948c1e369768461c6163c536650c4f928f49148c1e369768461c3ca3c536650c4f928949148c1e36976846163ca3c536650c28f28949148c1e369761c6163ca3c53664f928f28949148c1e368461c6163ca3c536650b50119618a48d10969668c6085fc3c637f50b50119649048d10969668c6083c93c637f50b50118a49048d10969668c5fc3c93c637f50b19618a49048d1096966085fc3c93c637f50119618a49048d10968c6085fc3c93c637f50350d28f49148d1e368e69861c3ca3c636650350d28f48f48d1e368e69861c3c83c636650350d49148f48d10950350d49148f48d1e368e6983ca3c83c636668e6983ca3c83c637f50328f49148f48d1e368e61c3ca3c83c636650d28f49148f48d1e369861c3ca3c83c636650b50119618a49010b69668c6085fc3c938150c4f928f2894911e569768461c6163ca3684fc50928949048e1e56876946163c93c736850c4f928f28948c1e569768461c6163c53684fc50928949048c1e56876946163c93c536850c4f928f49148c1e569768461c3ca3c5368
def part26 : List Nat := readTables 53 0x1801762bf2c60ec0e55b95af39339a34e3477857734d34db46845d74673d22b2334a84a06ec6e342f43707f07778577331031815d1527a67a54ef4e746845d7a67a54ef4e715d45d7a67a54ef4e74a84a07a67a54ef4e707f0777a67a54ef4e74681527a67a54ef4e715d1527a37944ea4e546845d7a37944ea4e515d45d7a37944ea4e54a84a07a37944ea4e507f0777a37944ea4e54681527a37944ea4e515d1527a67944ef4e546845d7a67944ef4e515d45d7a67944ef4e54a84a07a67944ef4e507f0777a67944ef4e54681527a67944ef4e515d1527a37944ea4e57204747a37944ea4e57592407a67a54ef4e771447a7a67a54ef4e774d24644443f0b20a802d0313c33be64663c3733774ec4e672071447447a4ec4e675974d2402467944ee4e94e571a47e7944ee4e94e575324a7a64ef4ed4e87214757a64ef4ed4e875a2416ec6e344544103302e74673d3c43c03793747857734ee4e847e4757857734ee4e824a4757857734ee4e847e2417857734ee4e824a2415e75d70be0bc05e0593e83d866065e3b83b350c4f928f28949148c69768461c6163ca3c55da5e50bc05d05b0593db3e665e3b73b53b34fc50928949048e48c6876946163c93c73c55e65dd0b20a805d05a3e73de64663c3b73b450b50119618a49048d
def part27 : List Nat := readTables 16 0x6af6b33fa3f83f36536af6b33fa3f83f36626af6b363263062b1a56af6b363263062b29c6ad6b03f93f63f16566ad6b03f93f63f16646ad6b063162e6291a76ad6b063162e62929f6b26ac3fa3f16536566b26ac3fa3f16626646b26ac6326291a51a76b26ac63262929c29f6b16ae3f93f36536566b16ae3f93f36626646b16ae63162b1a51a76b16ae63162b29c29f
def groups : List (List Nat) := [part0,part1,part2,part3,part4,part5,part6,part7,part8,part9,part10,part11,part12,part13,part14,part15,part16,part17,part18,part19,part20,part21,part22,part23,part24,part25,part26,part27]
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
def x320 : List Nat := [188677,19333,184582,180550,19270,16750]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox320 : options 320 = x320 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x264 : List Nat := [156484,152452,55684,156421,155917,148357,51589,18829,152326,151822,53542,148294,51526,147790,18766,49510,17254]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox264 : options 264 = x264 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x328 : List Nat := [189252,185220,56196,189189,188685,181125,52101,19341,185094,184590,53550,181062,52038,180558,19278,49518,17262]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox328 : options 328 = x328 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x208 : List Nat := [124228,120196,87940,124165,123157,116101,83845,18325,120070,119062,86302,116038,83782,115030,18262,82270,17758]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox208 : options 208 = x208 := by decide +kernel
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
def x216 : List Nat := [120708,116613,119070,116550,115038,18270]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox216 : options 216 = x216 := by decide +kernel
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
def x288 : List Nat := [153988,149893,151846,149830,147814,18790]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox288 : options 288 = x288 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x352 : List Nat := [190788,186756,154500,190725,188709,182661,150405,19365,186630,184614,151854,182598,150342,180582,19302,147822,18798]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox352 : options 352 = x352 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x360 : List Nat := [187268,183173,184622,183110,180590,19310]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox360 : options 360 = x360 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x137 : List Nat := [90893,50573,86798,82766,50510,50006]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox137 : options 137 = x137 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x201 : List Nat := [123661,51085,119566,115534,51022,50014]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox201 : options 201 = x201 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x265 : List Nat := [156429,51597,152334,148302,51534,50022]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox265 : options 265 = x265 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x329 : List Nat := [189197,52109,185102,181070,52046,50030]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox329 : options 329 = x329 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x145 : List Nat := [87436,83341,86806,83278,82774,50518]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox145 : options 145 = x145 := by decide +kernel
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
def x217 : List Nat := [120716,116621,119582,116558,115550,51038]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox217 : options 217 = x217 := by decide +kernel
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
def x289 : List Nat := [153996,149901,152358,149838,148326,51558]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox289 : options 289 = x289 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x353 : List Nat := [190796,186764,154508,190733,189221,182669,150413,52133,186638,185126,152366,182606,150350,181094,52070,148334,51566]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox353 : options 353 = x353 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x210 : List Nat := [124181,83861,120086,116054,83798,83294]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox210 : options 210 = x210 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x274 : List Nat := [156949,84373,152854,148822,84310,83302]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox274 : options 274 = x274 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x338 : List Nat := [189717,84885,185622,181590,84822,83310]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox338 : options 338 = x338 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x218 : List Nat := [120724,116629,120094,116566,116062,83806]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox218 : options 218 = x218 := by decide +kernel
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
def x290 : List Nat := [154004,149909,152870,149846,148838,84326]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox290 : options 290 = x290 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x283 : List Nat := [157469,117149,153374,149342,117086,116582]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox283 : options 283 = x283 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def x291 : List Nat := [154012,149917,153382,149854,149350,117094]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox291 : options 291 = x291 := by decide +kernel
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

def cards0 : Cards := ncard 480 0x20272901a9480a3a4089d2038a902354809d8406ac202ae102a7080ea840ad4202959022ac80ac640aa3204a9902c4c80e54408ea203b1102b88812b440b1a40172a019950063a8085d40386a02335005d88066c401ae20297100e9880acc40195a021ad006c680a63404a5a02c2d00e52808e9403b0a02b85012b280b1960152b011958062ac085560286b0223580558c046c601aa30295180a98c0a8c601953021a9806c4c0a62604a5302c2980a52c08a9602b0b02a85812a2c0b118014ec01176005ab0065580266c01a36005570046b801a9c0294e00a9700a8b801754019aa006b500a5a803a5402b2a009d3006a9802acc02a6600ea300ad1a014e501172805a940654a0266501a328054740463a0189d0214e80a174088ba017150198a806354085aa038550232a809c3406a1a028cd0226680e23408d144072a218951023a8881d44382a22315101d88862c440ae22287110e8888ac444095a220ad102c688a23444a1a22c0d10e50888e8443b0222b81112b088b1864052b210959022ac881564282b2221590158c842c640aa32285190a88c8a84640953220a9902c4c8a22644a1322c0990a50c88a8642b0322a81912a0c8b108404ec21076101ab0861584262c21a16101570842b840a9c2284e10a8708a83840754218aa102b508a1a843a1422b0a109d1086a8842ac422a6210ea108ad0a404e521072901a948614a4262521a129014748423a4089d2204e90a0748883a407152188a902354881aa438152230a909c1486a0a428c52226290e21488d068032b40895a021ad080d68182b42115a00d8d022c680a6342831a0688d0a4468094b420a5a02c2d0a21684a0b42c05a0650d0868681b0342981a1290d0b088802ec408762019b1060d88162c41916200d71022b880a5c4282e2068710a4388074c418a6202b310a19883a0c42b06205d110668881ac44296220e9110ac8a802e540872a01995060ca8162541912a00c750223a8085d4202ea060750843a8070d41886a023350819a8380d42306a05c150660a818c542162a0e11508c88c02ac608563011b1840d8c142c61116300d51822a8c0a546282a3068518a428c054c610a6302a318a118c2a0c62a0630551184688c1a846294230a9118a88ac02a560852b01195840cac142561112b00c558222ac08556202ab060558842ac050d61086b022358811ac280d62206b054158460ac188562142b0a1158888b0029d8084ec01176040bb0141d8110ec00b56021ab006558182ac058560642b004cd81066c01a360611b0260d81a06c053160458b0168581942c09916068868812b44415a300ad102c688a2346811a2250d1828688b0346881a3280d1b008880ec4431622c0b1102b888a1c4680e221d111628888ac44686222e8111ac0a880e544312a2c0951023a8881d4600ea21c151620a888c546062a2e01518c08c80ac642163280b1902a8c8a146680a32151194288c8a846684232a8119a80ac80a564212b280959022ac88156600ab214159420ac888566042b2a0159880b0809d8420ec28076101ab086158580ac213161418b0868585842c2981616808d006c681163440b1a0298d0a0c6a806340d11a2288d0a446a822346811aa40ad006568112b44095a021ad080d6a006b40c15a220ad08456a022b46015a840b1005d8810ec440762019b1060d89806c40b162218b1064589822c458162640b180558c10ac640563011b1840d8d006c60a163210b184458d022c650163440 25 0x781c86c1986016854138481083c0d8300a8240781b060150480f0300901803000
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
def net0 : Net := ⟨2815,
nn0 0 1 2 355 (nn0 0 1 3 354 (nn0 0 1 4 346 (nn0 0 1 5 282 (nn0 0 2 3 353 (nn0 0 2 4 345 (nn0 0 2 5 281 (nn0 0 3 4 337 (nn0 0 3 5 273 (nn0 0 4 5 209 (nn1 0 1 2 3 352 (nn1 0 1 2 4 344 (nn1 0 1 2 5 280 (nn1 0 1 3 4 336 (nn1 0 1 3 5 272 (nn1 0 1 4 5 208 (nn1 0 2 3 4 328 (nn1 0 2 3 5 264 (nn1 0 2 4 5 200 (nn1 0 3 4 5 136 (nn1 1 2 3 4 320 (nn1 1 2 3 5 256 (nn1 1 2 4 5 192 (nn1 1 3 4 5 128 (nn1 2 3 4 5 64 (0))))))))))))))))))))))))),
expandN 987 0x4ec9d13a2744d09d13a2684e89a1392704c89793726c4d49a1332644bc9893025e4b80800425a4b09612c2504b0961282584a09592a24c4809491e23c4a08f11e2504789412824e4989312024a4789211e246478911212344809011f23c4788e91a2344708d91a234468121192304608c1142304608a11822845c8b11221a45484909228424849142124508a1132244488691120a440849052204248810921e4388190d21a430829052164148290a2124248410320641c8310520a4148290520840c81903048408809012023f4809011fa4047e9001fe3ec7b0fe1e43c87e8f21e43f4790fd1fa3f07d8fb1ec3e8768f91e43b47c8f21f23c87c0f71d63d87b0f51e83b4768f41da3b4798f21e43c4758eb1e03bc748e91d23b8768ed1da3b4768ec1d63ac758ea1d23a4748e91d23a4748e91d23a0740e81d03a0740e81d03a0740e71cc398730e21cc398710e61c4394720e01b438c6c0d81c43606c0e21b0388710e11c03806d0df1b03786c0dd1b03706d8d41b43686c8d81b035c6a0d41ac3546a0d41a8090698d21a4348670d21a4338690ce1a2340660c719e30c618ce18630c670c319c338668cc19831c658bf19430c5f8ca186328618c91902f4638c718c2fc5f8c517e2fc620c31863085e8bd1823005f8bf17e2fc5f8be17a2f45e8241782ec5d8bb16e2ec5d8b71762dc5d0b916a2c05c0ac1582dc560ac16e2b05b8b716c2d45a8b016829c598ac14e2cc560b31582c8588a51602c0578ae14e29c570a714e2b4560ac156294528aa15228c518a315029c538a714e29c530a514a294520a314628c518a314628c518a3144288510a2144288510a2144288120a11302605009814027c4f09413a2604a09d1302744c09c12426c4d0941282684a0941322604c0971242484b0901202404a8941282504a0941262484909212224048090120240480901202404788f11e23c4788f11e23c4788f11c2344688d1122344688911a2244608b10e2084507e0fc2243f07e1121f84488911021c4388210c1e84287e0f42143f0850fc210418781042084087a0f42003d07a0fe1f83f07d0f01e03e07b0f41e83d07a0f41e43c0780f00903b8760ec1d8390760ec1c83b0720ea1d03806b0e619c338720ce19c390670e41c8388700e01ac378620dc19c3106e0ce1b83386d0d81803586b0d41a4310620d2188310680ce19c330600c01943205e0bc178318620c4188310620c2180300600be1782f05e0bc1782f05e0bc1782e85d0ba1742e85d0ba1742e85d048170298530b614c2d85a0b213c2c05309e160298580a615c268560aa13c2785509e13c2a0530a61482684d0a212c2584b0a013c2784f09e13c2704d09a1342604b09612c2584b09612c2584b0941282504a0941282504a0941280800409210c2404708c10c2184608610c228410821042204308610c21843084104208410821042084108210420040080100200400801002004007e0f81f03e0740f81f03a07c0e81e83c0700cc1d82f05e0e81782f0740bc1d03a0720e01c03306e0a81b02f0540d81783605e0d41a0280660cc190310540a81882a0540c01782f05c0a01402d058098130260560a81502a0540a8148280500a01382604c0981302604c0981302604a0941282504a0941282504a094120230340681101a0440841001603e0680b01f03407c0d01e0280740e01602c0700b0160360680d0190280500c0120240480b81602c0580b01602a0500a01402604809012024048090120240480881102204408811022044088110200100780901c034060090120300480901601c03807014024048090120240400700e01c0380700e01c0380700c0180300600c0180300600c0180280400600800801002008008010020040080100200400800,
expandN 300 0x7e0f81f03e0740f81f03a07c0e81e83c0700ccad9552aa55c1f1552aa55c1f1552ae0f8ab83e2b45501e1540785641e1582a4558aa9552a4558aa9552ac554aa9572ae0f8a89502a0550aa03c2a85501e0322a6548a91522a6548a91522ac558ab1552aa554a89512a2540a81502a8550aa03c058098130262a654ca99532a4548a91522a4548a89512a2544a89512a0540a815004e0981302604c0981302604c0981282504a0941282504a0941282504808c0d01a0440681102129e524a601a034524a601a0345300d01a29c0500a14d294524a4949294524a4949298530a601a034068a41482900500a014296518a314628c528a514a294524a4949292524a4948290520a41482900500a01402851ca394728e51ca314628c518a314628c518a314628a514a294528a514a294528a5140800401e0240714428402404809284024048092864fc9f93f27e508a11422840240480901202404941280500a014027e4fc9f93f27e4fc9f93f27e4fc0300600c0180300600c0180300600a0100193e0020040080127a4f09e13c278004008010020040080100200400800,
expandN 415 0x51ca394728e51ca394728e51ca394728e51ca3947300600c0180300600c0180300600c0981302604a3981302604a398130251cc094728e5ecbd9802f6600c017b300600c017d2fa5f4c11812fa5f4c11812fa608c098230251cbc97c2f65f0bd9802f85ecc01800f41e8bf17d2fa1e8bf17d2fa5f8be97d304608c097a2f25e4be17c2f65f0be17b3005fc3d07a1001e83d17e2fc5f8be97d2fa5e8bd17a2f25e4bc97c2f85f0bd87b0f41e83d07a0f45e8bd17a2f45e8bd1792f25e4bc8240ee1d83b0760e41d83b0720ec1c83a8740e01acbc1722e45d03b1722e45d03b1722e81d8ba0762ee5c43a1710e85d83a1752de5ccb91722de5ccb91722e65c8b91742e81d8b716d2da5c4b88742e25c43a06a2e05bcb796f2e05bcb796f2e65ccb99722e45c8b716e2dc5b4b696d2e25c4b88740c81782f05e2e05c0b81702de5bcb796f2de5bcb716e2dc5b8b716e2da5b4b696d0be1782f05e0bc1782f05e0bc1782e85d0ba1742e85d0ba1742e85d048170298530b614c2d85a2d8598b48530a6598b48530a65a4298532d61342696a2ce598b31662ce598b31662d25a4b48530a614cb29652ca1342684d2d058cb19632c659cb39672ce598b31662cc598b31652ca594b29652ca1342684d09a590b21642c8590b19632c658cb19632c658cb19632c4588b11622c4588b11622c45880800409210c241612be10c218432be10c218432c0570ae15c2b857caf95f2be10c2184308610c2195e2ba574ae95d2b8570ae15c2b8570ae15c2b8570200400801002004008010020040,
expandN 468 0x3586b0d61ac3586b0d61ac3586b0d61ac3586b0d61a83506a0d41a83506a0d41a83506a4d49a93526b0d49a93526b0d49a93586a4d61ac34a694d41a53506a0d29a83506a06c0d81b06a8d48d81b06a8d48d83546a4d51a9358350d31a534c694d41a634a6a0d41ab1b03786c0dd1b06a8d51a91b6350d31a634a698d31a535069c6c0d81ae3506a1a634c698d28d51a83506a1a42c8590b21642c8590b21642c8590b21642c8590d09a1342684d09a1342684d09a1344688d11a22c8688d11a22c8688d1164344590b219c338684ce1a1342670d09a1342678cf19e346688cf19e346688cf1a334468cd1164334674ce19d338684ce99c3426845f8bf33e678cf0bf33e678cf19f33c678d19a334466ccd19a33a674ce19d33a670d09a017e2fc628bf17e67ccf99f33c678cf19b33666ccd19a334674ce99d3383005f8bf17e2fc5f99b33666ccd99b336668cd19a3340905e0bb1762ec5b8bb1762dc5d8b71742e45a8b033264cc999517664cc999517664cca8bb32a2eccc1921726485c997172658c819432664cc819432664cca193326654ca8bb31e638c71923242e4c91921722bcc8990320640c8990320640ca19432864cc999331e63cc798e31c638c91923242e4548a314628cc8991322644c8190320640c819031e63cc798f31e63cc718e31c638520a314628c518a314628c518a3144288510a2144288510a2144288120a11302605009814027cc69873142604c1873142604c18a130260c609212462cc418730e61cc418730e61cc518a3142604c09830c618c3092124248c4984308610c2188310620c418730e61cc398730e618c318630c618c30921242484918530a614c2985308610c2184308610c2184308610c198330660cc198330660cc1983,
expandN 441 0x1d03a0740e81d03a0740e81d03a0740e81d03a0740e71ce39c738e71ce39c738e71ce2744e89d13a3a04e89d13a3a04e89d1d0274740e81382707389c1ce39c4e0e71ce39c7449b1352687409793239c4c8e71ce39e4c0979ce39a090e61cb39672ce59cb39672ce59cb39672ce59cb39671ce39c738e71ce39c738e71ce39c8390720e41cb390720e41cb390720e59c839672ce21c438e710e39c738871ce39c723c4788f1c93904788f1c9390478e49c8392720e591a38a710e29c438e714e21c738e7288f12423c48c8f1c93927209091a38a714e21c538a710e39c623c4788e91a234714e29c538846c8d11a23470cc298530a614c298530a614c298530a614c2985380700e01c0380700e01c0380700e09c1382704c29c1382704c29c1382614e098530a6ecdd9c0376700e01bb380700e01bd37a6f4e11c137a6f4e11c137a708e09c2382614dc9bc3766f0dd9c03786ece01c020a414df1bd37a414df1bd37a6f8de9bd384708e09ba3726e4de1bc3766f0de1bb3806fc82905216414829be37c6f8de9bd37a6e8dd1ba3726e4dc9bc3786f0dd90620a4148290520a6e8dd1ba3746e8dd1b93726e4dc824204404809011fa404808fd2023f4800ff1f63d8dc1b23646d0809b23646d0809b2368404da10136e6c47f9b11fe6d87f9b535e6ccd91b235e6ccd91b23666c8d91b4368404d71ad35a6c4d88ff3626c47f8f53606bcd79af3606bcd79af3666ccd99b23646c8d71ae35c6b4d69ad3626c4d88ff1de3a4748e93606c0d81b035e6bcd79af35e6bcd71ae35c6b8d71ae35a6b4d69ad1d43a4748e91d23a4748e91d23a4740e81d03a0740e81d03a0740e8,
25,
0x163b156a3561acc66a31168d82b118a8441a148843211140803010040,
0x61750e0000000164cd00000000044b00000000000800000000000400000000000000000000000000000000000000000000000000000001548c00000000040a0000000000070000000000030000000000000000000000000000000000000000000000000000000000000000000003c9000000000006000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
expandN 26 0xeb1d53aa754ea9d53aa754ea9d53a874ce99d33a674ce99d33a674ce99d33a674ce99d2,
expandN 126 0xeb1d53de7b8ef9ed3ca760ee1db3bc77cf01e03aa780f01ec3d677cf19e53b0770ed9de3c07a8ed9db3bc780ef1e33ca760ed9db3b677cf49db3b076cee1db3b676ced9e03a8780f01e03c0780ef9e03d079cf01e03c0778f19e53b076cf09e03c0798ed9e13c077cef1e33ca770f21e23b6760ed9db3a676ced9dc3c2780ef9de3c6760ee1da3c476cee1d73b676ced9d33b676ced9dc3b6770f09e03be778ee9dc3b6760ed1d93b075ce99d2,
lutN⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem good0 : cards0.valid 0 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem rises0 : cards0.sorted = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem lookup0 : (List.range cards0.n).map cards0.desc = cards0.bands.flatten.map Prod.fst := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem enum0 : (List.range net0.n).map net0.get = cards0.expand := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okCells0 : net0.checkCells = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okMasks0 : net0.checkMasks = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okColors0 : net0.checkColors = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okLike0 : net0.checkLike = true := by decide +kernel
def seqfives0 : Nat := 0x87a4289a70cf066343ba138d3666633121dd09c69b333152910685834d998ca9488642b9a70cc454a43ba138d366622a521dd09c66633115290ee69b3331988a9484e34d9998cc454a43d2144d3867829c21e90a269c33194e110685834d998ca7087a42899e0cc653843d1a70cf066329c2144d3867833194e110c85734e1988a7088643d2160a94538441a1dd0ae54a29c22190f469c2a514e110c85734e1528a7088343b9a6ca94538441a160d3654a29c220d0b06632a514e10f48583319528a7087a34e198ca945384419a6ccc654a29c2160d366632a514e110c8573311528a7087742b9988a945384431a70cc454a29c215cd386622a514e10ee69b3311528a70870428a0d0cf052f432a13908c666296220d0ee857325946510c87a42c1928a324442168ea071c1fa218104c7703700fa21c10a267833187c48804131c28dc03e284e4231a6cccc1f022210187503730f822190f485825707bd10687742b92683de88343b92b89341ef441a16095c49a0f7a1e90b04ae24d07bd10687742b8e003de88643d21606d81ef44321e870036c0f7a2190ae3801b607bd0ee8571c00db03de60a2eb0e006d81ef22290b875038e0e190bc8223b81b806f511287d1c00db037088642b8e006d81b843b215470036c0dc1824bb03801b606e0c0a5d81c00db03706092e58e006d81b8302972c70036c0dc10708143801b606e053a291138848c1882a014a09c82640b5
def fives0 : List (List Nat) := nseq 0 5 65 seqfives0
def seqsixes0 : Nat := 0x43ba138d3666633115290f485134e19e0cc6538441a160d366632a514e110c85734e1988a94538
def sixes0 : List (List Nat) := nseq 0 6 4 seqsixes0
def v0_0 := nseq 0 5 33 seqfives0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_0_0 : net0.part 0 1336 = v0_0 := by apply Net.fastBack; decide +kernel
def v0_1 := nseq 165 5 32 seqfives0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_0_1 : net0.part 1336 1479 = v0_1 := by apply Net.fastBack; decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem all5_0 : net0.five = fives0 := by
  rw [Net.part_def]
  exact Eq.trans (Net.bind five_0_0 (five_0_1)) (show v0_0 ++ (v0_1) = fives0 by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem all6_0 : net0.many fives0 = sixes0 := by decide +kernel
def l0chunk3p6 : List Nat := (nseq 0 6 4 seqsixes0).map net0.packed
def layer0 : List Nat := [l0chunk3p6].flatten
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem matches0 : sixes0.map net0.packed = layer0 := by
  have hsplit : sixes0 = [nseq 0 6 4 seqsixes0].flatten := by decide +kernel
  rw [hsplit, Net.fl6 net0]
  simp only [layer0, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem verified0 : Certified 0 cards0 net0 fives0 sixes0 layer0 :=
  ⟨good0, lookup0, rises0, enum0, ⟨okCells0,okMasks0,okColors0,okLike0⟩, all5_0, all6_0, matches0⟩
def cards1 : Cards := ncard 480 0x24272921a9490a3a4889d2438a922354909d8486ac242ae122a7090ea848ad4242959222ac90ac648aa3244a9922c4c90e54488ea243b1122b88912b448b1a44172a219951063a8885d44386a22335105d88866c441ae22297110e9888acc44195a221ad106c688a63444a5a22c2d10e52888e9443b0a22b85112b288b1964152b211959062ac885564286b2223590558c846c641aa32295190a98c8a8c641953221a9906c4c8a62644a5322c2990a52c88a9642b0b22a85912a2c8b118414ec21176105ab0865584266c21a36105570846b841a9c2294e10a9708a8b841754219aa106b508a5a843a5422b2a109d3086a9842acc22a6610ea308ad1a414e521172905a948654a4266521a329054748463a4189d2214e90a174888ba417152198a906354885aa438552232a909c3486a1a428cd2226690e23488d168132b40c35a109ad026c681a6342931a0652d0869681b0b42985a1292d0b098812ec40b3620c9b1026b881a5c4292e205d310669881acc4296620e9310ac9a812e540b32a0c9950263a8185d4212ea05c350661a818cd42166a0e13508c98c12ac60a363089b1826a8c1a546292a30553184698c1a8c6294630a9318a89ac12a560a32b089958262ac18556212ab054358461ac188d62146b0a1358889b0129d80a2ec08976025ab016558192ac053360459b0168d81946c09936068944872a258951223a8981d44b82a26315121d88962c448ae22687112e8889ac444895a260ad122c689a2344ca1a26c0d12e50898e844bb0226b81132b089b1864852b250959222ac981564a82b2621592158c942c648aa32685192a88c9a84648953260a9922c4c9a2264ca1326c0992a50c98a864ab0326a81932a0c9b108484ec25076121ab0961584a62c25a16121570942b848a9c2684e12a8709a83848754258aa122b509a1a84ba1426b0a129d1096a884aac426a6212ea109ad0a484e525072921a949614a4a62525a129214749423a4889d2604e92a0749883a487152588a922354981aa4b8152630a929c1496a0a4a8c52626292e21498d068832b44895a221ad180d68982b46115a20d8d122c688a6346831a2688d1a4468894b460a5a22c2d1a2168ca0b46c05a2650d1868689b0346981a3290d1b088882ec448762219b1160d88962c45916220d71122b888a5c4682e2268711a4388874c458a6222b311a1988ba0c46b06225d111668889ac44696222e9111ac8a882e544872a21995160ca8962545912a20c751223a8885d4602ea260751843a8870d45886a223351819a8b80d46306a25c151660a898c546162a2e11518c88c82ac648563211b1940d8c942c65116320d51922a8c8a546682a3268519a428c854c650a6322a319a118caa0c66a0632551194688c9a846694232a9119a88ac82a564852b21195940cac942565112b20c559222ac88556602ab260559842ac850d65086b222359811aca80d66206b254159460ac988566142b2a1159888b0829d8484ec21176140bb0941d8510ec20b56121ab086558582ac258561642b084cd85066c21a361611b0a60d85a06c253161458b0968585942c2991616888d026c688363448b1a0698d114c68526354131a3418d520c689a2346911aa48ad026568832b44895a061ad110d68426b50135a301ad420d68982b46115a848b1025d8882ec448762059b110cd88326c4c13622c1b1320d88962c459162648b182558c82ac648563051b1908d8c226c681363281b1a20d8c942c651163448 25 0x781c86c1986016857150511384b120420f0360c02a0901e060120300901803000
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
def net1 : Net := ⟨2819,
nn2 0 1 2 355 (nn2 0 1 3 354 (nn2 0 1 4 346 (nn2 0 1 5 282 (nn1 0 1 2 3 353 (nn1 0 1 2 4 345 (nn1 0 1 2 5 281 (nn1 0 1 3 4 337 (nn1 0 1 3 5 273 (nn1 0 1 4 5 209 (nn1 0 2 3 4 329 (nn1 0 2 3 5 265 (nn1 0 2 4 5 201 (nn1 0 3 4 5 137 (nn0 1 2 3 352 (nn0 1 2 4 344 (nn0 1 2 5 280 (nn0 1 3 4 336 (nn0 1 3 5 272 (nn0 1 4 5 208 (nn1 1 2 3 4 328 (nn1 1 2 3 5 264 (nn1 1 2 4 5 200 (nn1 1 3 4 5 136 (nn1 2 3 4 5 72 (0))))))))))))))))))))))))),
expandN 984 0x54e4e89d13a54c4e0992a52744e89a13a268a915192f264a889a934542a814fa9e53a040fa29c2584b09629b2544994d12c2584a096128532a608f11e2504689312652e4789411e2504a14b29523c4848d1202484789191e244a514991a234a488f11e522040fa2902304608c28f22c449471182304508c11451aa308490922840c891125164248a1092284514528920a4408490e206434829102124408490f510a1c8290521040c8190b20a41485109212a194290520a41482905508a1142284410a0c80901202a087f8fb502404808fd2023f54027f1e43c87e8eb1f63ed3f0f21fa3c87e8fd4fa9f0768f91e43dc758f61da3e4790f91e43e13da7a1e83b4768f11d63ac7a0ed1da3cc790f24f23bc748e91d23a0740e81d03a0740ee1da3b4768ed1da9e13c2784f09dc748e91d23a4748e91d23a474a764ec9d93b2751cc398732741c8381398e61cc388730e24e49c46c0d81c4350700e04e0360710d81c438937a6e1b036c6a0da1bc3606e8d81b89b5360d41a89ac6c0d84d4040fa2691a4348692681a0331338d21a4338690ce4cc994618c319c2f4660cc4c830c670c319c33931a6217e328618c817a31c5f8ca186328618c94c29805f8bf1842f45e8c517e2fc620c318697d2f0bf17e2fc5f8bf4ba9752ea5d4109705d8bb17696c5c8b54b42ec5d8b71762dd2ca581582b05b8a516a2d52b8ac16e2b05b8b74ac954538b31582c4528b014e2cc560b31582c92a25315c29c538ab14a294570a714e2b4560ac4a42a4518a3146288510a2144288510a814e29c538a714e94528a514a2940518a314628c518a314628c51a4f49e93d27a0849c2604c24d4982605024b1282744c24a1249244e89813a2612409a1282504b8921242684a0941322604c2471202404808f11e23c4788f11e2544a0941282504a24648c9192324512024048090120240480901209112224448890c4688d11a908458874822344688911a2252023f0fc1f84487810e21d1f07e1121f84488947a8f03d0850fc20c3c0820f42143f0850fc2111da3a0f41e83e8780f02003d07a0fe1f83f2394701e83d07a0f41e91ba3746e8dd042360ec1d83b2350e81c11a0760ec1c83b0724668c8338670e41803807046219c390670e41c91822f0c41b83386c0c01ac3106e0ce1b83386d45c8b4348620c4198300600d2188310680ce19d160640bc1782f05d0ba1742e85d0ba18c310620c41883122b4568ad15a2a0bc1782f05e0bc1782f05e0bc8a514a29452821140530a689d130530b6894278580a689026a230b014c2c0534441542784f0a41342685509e13c2a0530a68842584b0961282504a0941282505009e13c2784f09e8811022044087c2584b09612c2584b09612c25a1e43c8790f0103e887421a1c4361182184343410c21a1908210420840080100200400801102184308610c21a18082104208410821042084108285d0ba1742e8581f03e07c8541e0384280f81f03a07c0e909a1205e0bc1d0280700e10882f0740bc1d03a42083c1503605e0d0140330540d81783605e0d50720d0620a81502e0500a01882a0540c01782f4180b01302604c0941282504a0941282b0540a81502a05482d05a0b4168281302604c0981302604c0981320941282504a0840e0680d20640a0681120402c07c0d2030288080f81a03e0690081c02c0580c8140280700b0160360680d200024048090110220440881102205c0b01602c0580b1ff3fe7fcff9fe02404809012024048090120247f4fe9fd3fa040fa1fc0127ecfd00c012024fc8090127e00380700e0180300600c0180300a012024048090127dc0380700e01c0380700e01c039f63ec7d8fb1f53e87ccf9001002004f880100200400801002004008013e07c0f81f0,
expandN 309 0x21607c0f81f2150780e10a03e07c0e81f03a426aecaa9552ae0f8a81540785501e2ba2aa55c1f1552ae0f8ab83e572ad95c1522ac554aa9512a0540aa154078548ab1552aa558aa9552ae55c1f2b756ead9069532a4548a91512a2544a81502a054ca91522a4558ab1562aa554aaab756eadd5b02c04c0981302504a0941282504a54ca99532a6548a91522a4548a92b556aad55aa0a04c0981302604c0981302604c82504a094128210381a0348190281a044ad0a494c034068a4014028acca601a0345300d01a564528a4949292520a41480280500a14a292524a494c2985300d01a034ac4a314628c518a294528a514a2945294528a514a292524a4949292524ff9ff3fe7fca394728e51ca3980300600c0180300518a314628c518a314628c518a32b0560ac1580103e87f0049fb55e50804809012ab804809012ab49f93f27e4fc0300600c01803006284508a11420120240480901202556140280500a02ab556aad55aab5564fc9f93f27e4fc9f93f27e4fc9faaa554aa9551f53e87cd5480100200400aa82784f09e13c3c0780f01e03c07800080100200400801002004008013e07c0f81f0,
expandN 409 0x14728e51ca3947300600c0180300600a394728e51ca394728e51ca39475a0b41682d0302604c098128e5ecbd9802f6600c0181302604a398130251cc094728eb39682d05a05f4be97d304604bc97c2f65f0bd9802fa5f4c11812fa608c098230251d67ace5a0b403d07a2fc5f4be97a2f25e4be17c2f61e8bf17d2fa5f8be97d304608c0acf59eb396817f0f41e8bd17a2f45e4bc9791001e83d17e2fc5f8be97d2fab3d67acf59c8e03d07a0f41e83d23746e8dd1ba0846c1d83b07646a1d0382340ec1d8390760e48cd669722e45d03b16d2e21d0b88745985c8ba0762e45d03b1740ecb2d642ca2de5ccb91722dc5b4b69712e21d0b79732e45c8b99722e45d0ba076592b256422d2e05bcb796f2dc5b8b716d2da5b4b816f2de5bcb99732e65c8b9172592b2564ac80c81782f05e0ba1742e85d0ba174b81702e05c0b796f2de5bcb796f58eb1d63ac74541782f05e0bc1782f05e0bc17914a294528a5042280a614d13a260a616d631662d214c2996509a135629690a614cb48530a6b10b39662cc598b29652ca1342684d2ce598b31662d25a4b48530a614d619632c658cb19622c4588b11622c459cb39672ce598b31662cc598b3220440881101642c8590b2164342684d09a1342684b19632c658cb19632c658cb1963584b09612c20207d10e843438b04af84308610d6004308610d5f95c2b8570ae0400801002004008057caf95f2be10c2184308610c21abe2ba574ae95d57aaf55eabd57aaf4ae15c2b8570ae15c2b8570ae15c578af15e2bc,
expandN 453 0x1ac3586b0d61ac3506a0d41a83506a0d61ac3586b0d61ac3586b0d61ac5c8b91722e43526a4d49a9358694d29a834a6a0d41a93526a4d61a93526b0d49ac358b85722e45c83606c0d83546a46a1a634a698d29a81b0360d51a91b06a8d49aa3526b1712e15c8b90d58d81b6350d31a634a3786c0dd1b06a8d51a95c4b8970ae45c63506a26b1b0361712e25c4b85042e02c8590b2164342684d09a1342684b21642c8590b21642c8590b21645beb7d6fadf344688d11a22c8670ce1a1338684d09a2344688b21a2344590d11642c8b756fadf5be678cf19e346688cd19d338674ce1a133c678d19a233c68cd11a33445916f2dd5beb7c5f8bf33e678cf19b334668ce99d3382fccf99e33c67ccf19e34668cd12de5bcb756f9a017e2fccd99b336668cd19a18a2fc5f99f33e67ccf19e33cb796f2de5ba9785f8bf17e2fc5fa5d4ba9752ea084b82ec5d8bb4b62e45aa5a1762ec5b8bb16e9656e1933266545d98e3242e4c90b95b664cca8bb3266545d995176b696bad9320650c999331e638c71923242e4c819432664cca193326654ca8bb5b0b616ba53322640c819031e63cc798e31c638c8990320640ca19432864cc99935b0b616c2d715228c518a3144288510a2144288c8991322644c8190320640c81905acb596b2d64a028c518a314628c518a314628d27a4f49e93d0424e13026126a4c1302816a9873142604c1861242496a18a130260c5098130b4cc418730e61cc318630c2484909231061cc3987314628c509813026169184308610c218330660cc1983306620c418831061cc398730e61cc3a4648c9192318530a614c2985380700e01c0380700c2184308610c2184308610c21845a2b4568ad1,
expandN 426 0xe81d03a0740e81ce39c738e71ce39c740e81d03a0740e81d03a0740e82f65ecbd97b13a2744e89d1d02704e0e713839c7389d13a2747409d13a3a04e8e81d05f2bd97b2f63a24bc991ce26c4d49a1d05f0bd97b2f753ea797b2f5410bd0e59cb39672ce39c738e71ce39c739672ce59cb39672ce59cb39672d79af35e6bcce41c8390720e59c438871ce21c738e720e41c8396720e41cb39072ce5af05e6bcd7991e23c478e49c8234714e21c538871c8f11e3927208f1c9390724e41cb5e2bc179af33944789091a38a714e212423c48c8f1c939272178af15e0bcd7911a234a488f11e5e2bc578af0410bbcc298530a614e01c0380700e01c030a614c298530a614c298530a615772ee5dcbb8e09c1382704c29bb376700dd9c0380704e09c130a704e0985382614c2aec5dcbb9771bd37a6f4e11c13726f0dd9bc376700de9bd384704de9c2382708e09855dabb1772ee20a414df1bd37a6e8dc9b93786f0dd90537c6f4de9be37a6f4e11c2382bb576aec5dc6fc829053746e8dd1b93726e48590520a6f8df1be37a6f4deaed5dabb57628520a4148290520aa114228450882141901202405410ff1f6a04809011fa4047ea805d66c8d91b42026b4d88ff3623fd751b2368404d91b42026d080ae95ccba0d79b33646c8d71ad35a6c4d88ff35e6ccd91b23666c8d91b436840573ae75cc9e8d81af35e6bcd71ae35c6b4d69ad3606bcd79af3666ccd99b23646c973ae75ceb98778e91d23a4740e81d03a0740e83606c0d81b035e6bcd79af35e6bd72ae55cab953b8e91d23a4748e91d23a4748e94ec9d93b276,
25,
0x163b156a3561acc66a31168d2612c944d82b118a8441a148843211048,
0x61750a0000000164c90000000004470000000003840000000000000000000000000000000000000000000000000000000000000000000154880000000004060000000003430000000000000000000000000000000000000000000000000000000000000000000000000000000003c50000000003020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
expandN 26 0x180b00600c017fafb5f6bed7dafb5f6bed7dafb5fcbf57eafd5fabf57e2fb5f6bed7dafa,
expandN 166 0x180b00632c618bb163bc77cf01e53b0770edb0f5fec3d87b15628c41859de3be780f29d83b6c4cf01e062476d83b0b3bc780f01e03ca771821db3be780f01e03c0760ed9db622780f01e03c0780f29db3b677183b0b3c0780f01e03c0780ec1dc61276cf01e03c0780f01e03b8c08ed9db3c0780f01e03c0780edafe3b676ced9db3b676ced9db3b6c4187b0e61a76ced9db3b676ced9db60ec2cef1e061076ced9db3b676cedb0c3c0c20ed9db3b676ced9dc60ec2cefb0a3b676ced9db61276cf03053b676cedb023c0780efb083b676cee1db3b8c1d831e760a76cec304606c097dafa,
lutN⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem good1 : cards1.valid 1 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem rises1 : cards1.sorted = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem lookup1 : (List.range cards1.n).map cards1.desc = cards1.bands.flatten.map Prod.fst := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem enum1 : (List.range net1.n).map net1.get = cards1.expand := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okCells1 : net1.checkCells = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okMasks1 : net1.checkMasks = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okColors1 : net1.checkColors = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okLike1 : net1.checkLike = true := by decide +kernel
def seqfives1 : Nat := 0x88a43f2170f8263844521f90b874431c221d0b87533a218e110e87b42d9ec8c6a88743da16cea6635443a170ea674431aa3ed1c27e431c18d52168c33ef18e0c6a87e42e1f04c7063544221e0f7863831aa21d0f67b231c18d50fe8603d318e0c6a88743d9d4cc70635443a170ea663831aa21d0b874431c18d50fc85c3a218e0c6a8873a99d10c7063542e1d4ce8863831aa21d0f685b3d9168511485b3e09ec8b4288743da16cea65a144521f90b87c12cf22290b67c13d9167911487e42e1d10b3c86942d9f90b4259e44520e0fbc5a12cf22290fc7c12d0967911485b3e09684b3c88a42d9ec8b4259e43da16cf645a12cf2228f827b22d096790b67c13d91684b3c87b42d9d4cb4259e44521f8e885a12cf22290b67c13d9155910e85c3a99d10aaa85541c1f78aac53243f2154f8255629921ed0a47b22aa948110e85c3a99d10a3a87e42a9f04aac51d443a170ea655528ea21d0b87442aa947510e7533a21554a3a85c3a99d10aaa51d43f2154f8253228ea1f90aa55629914750fc7c12ab14c8a3a8553e09558a6451d445216cf827b228e22290b67c12ab147111485b3d91558a3888a3e09ec8aac51c42d9f04f6455628e21ed0a47b22aa94710d28523f21480a3887b4291ec8a4051c43da148aaa52028e21ecf6455529014710a47b22aa9480a3878a3bf9d1097e4923c51d0897e49b2431df8ef67532619214ef674025f122490a8903a89480a3842743f2170e8857b20ba1ed0b67b22bc105d0fc85c3a2147482e85c3a215e0a3a41743da16cf6451c20ba16cf6457b28e105d11487e3e0955882c88743d9d4caaa41644521f8f8254d20b221cea65552a6905910e87b3a9953082c88a3e09558a9841644a1d58a9a42d20b1e48eac54d21690591267c42a610b482c8783e494ec8584153c69d6c96a42c20aa244f9242c20a903511e75b216105481a88a43f2170f82404443a1ed0b67b220222290b67c13d9101110e87b42d9d4c80888a43f2170e88404443a170ea674420222290fc7c12ab101111485b3e0955880888a42d9ec8aac4044451f04f64556202216cf827b22ab101111487e3a2155880888743d9ec8aaa40443da148f64555202221d0f67532aa901110e85c3a9955480888742e1d10aaa4044439d4ce885552022170ea67442aa9010efc7533a2155480887b4291ec8a4040443da148aaa52020221ecf6455529010110a47b22aa948080887e42e1f04a3a404443a170ea651d202221d0b874428e90110fc85c3a214748088873a99d10a3a40442e1d4ce8851d20221f8f8255628e90110fc7442ab147480888742e1554a3a4044439d4caaa51d2022170ea655528e901110e7442aa947480885c3a21554a3a4043a99d10aaa51d20222290b67c128e101111485b3d9147080887b42d9ec8a3840443da148f6451c2022228f827b228e10110b67c13d9147080887b42d9d4ca38404445216caac51c2022228f8255628e10110b67c12ab147080888a3d91558a3840442d9ec8aac51c2021f04f6455628e10110f68522aa947080887b3d91554a384044291ec8aaa51c20221ecea655528e1010efc7532aa947080887b4291480a3840443d9ec8a4051c2022148f6452028e10110f655529014708088522aa9480a384043d91554a4051c2021df8ea67442619010ea674426192488087c13d913149224043bf1d4ce8849020221e90b27b52ad100d1088783de14ec80487f3dd15948303fb3c79d309c84181fda290f7443720c0fed14c74c21b90607f689e3e315ec82e3f944c1d60af04171fc9e0ceb057820b8fe50fe8603d315947e888d4409ed8a523f344521f90b87c11f9221d0f685b3d90fc911485b3e09ec87e488743da16cea63f244521f90b87441f9221d0b87533a20fc911487e3e095587e488a42d9f04aac3f243f2154f825561f922290b67b22ab0fc91147c13d915587e485b3e09ec8aac3f244521f8e885561f9221d0f67b22aa8fc910e87b3a995547e488742e1d4caaa3f2443a170e885551f9221cea67442aa8fc90b87533a215547e487e42a9f04a643f243f2154aac5321f921f8f825562990fc90aa7c12ab14c87e487e42e1f04a3a3f243f2154f8251d1f9221d0b875328e8fc910e85c3a214747e487e42e1d10a3a3f24439d4ce8851d1f92170ea674428e8fc8efe7533a214747e487e42a9558a3a3f243f1f04aac51d1f92154f8255628e8fc90fc7442ab14747e477f3a21558a3a3f2443a170aaa51d1f9221cea655528e8fc90b87532aa94747e48873a21554a3a3f242e1d10aaa51d1f91d4ce8855528e8fc90fc85529914747e487e3e094c8a3a3f242a9f04a6451d1f921f8aac53228e8fc90aa55629914747e47c12ab14c8a3a3f2445216cf8251c1f922290b67b228e0fc90f685b3d914707e488a3e09ec8a383f242d9f04f6451c1f921ed0b675328e0fc911485b2ab14707e488a3e09558a383f242d9f04aac51c1f92228f6455628e0fc90b67b22ab14707e47c13d91558a383f243d9ec8aaa51c1f921ecea655528e0fc8efe7533a213107e477f3a99d109243f23a99d109864921f91f04f644c52488fc912475228e909c7e488a43f21708083f2443a1ed0b64041f922290fc7c12020fc911485c3e090107e487e42e1f048083f2445216cf824041f9221d0f67b22020fc911485b3d910107e488742d9ec88083f243da16cf644041f92228f827b22020fc90b67c13d910107e488743d9d4c8083f2443a170ea64041f9221d0b67532020fc90f685b3a990107e488a43f1d108083f24452170e884041f9221d0b87442020fc90fc85c3a210107e48873a99d108083f242e1d4ce884041f922290fc5562020fc911485b2ab10107e488a3e095588083f243f1f04aac4041f9216cf825562020fc91147b22ab10107e485b3d915588083f23e09ec8aac4041f92228e885562020fc90fc7442ab10107e488743d95548083f2443a170aaa4041f9221cf645552020fc90f67b22aa90107e48873a995548083f243d9d4caaa4041f92170ea65552020fc910e7442aa90107e485c3a215548083f23a99d10aaa4041f9221d0b851d2020fc90fc85c28e90107e487e3e094748083f242e1f04a3a4041f9221cea651d2020fc90b875328e90107e48873a214748083f243f1d10a3a4041f92170e8851d2020fc8ea674428e90107e487e2ab14748083f23e09558a3a4041f91d10aac51d2020fc910e55528e90107e485c2aa94748083f23a99554a3a4041f91d10aaa51d2020fc911485b28e10107e487b42d94708083f24451f04a384041f9216cf8251c2020fc91147b228e10107e487b3d914708083f242d9ec8a384041f91f04f6451c2020fc90f675328e10107e485b3a994708083f24451558a384041f9216caac51c2020fc8f8255628e10107e47b22ab14708083f243d9554a384041f91ec8aaa51c2020fc8ea655528e10107e47c13d913148083f23a99d109864041f91d4ce884922020fc8ea64c324910107e474426192488083f23e09ec89224041f91f0498a4912020fc8f644c524890107e48a03a31558a643ef44d1d14aaa4041f7a1d10aa8382990fa50d285242514807cc88d4409d10a0e3d53c51dfce885071ea9e28efe74423c8f550f48593a994287a877e3bd9d4ca143d43bf1decea64771ea221d0f685b2828f4d0fc8553a114147a688a43f2170a083d343da148e805041e99e30eb64b31ca8df8f1a7512560e406ec77f3a99d1098836d3c51dfce884bf1b69e28efe7442490db4efe7533a212486da78a3bf92fc92436d3c51d1097e4921b69dfce884bf2490db4ea674426212406da77b3a012f891236838e1c3497c4861b41dece804be2428da0ef674024492146d077b25f122490a3683a012f89124851b41e40e984e71c08d90efc77b3a9930c6b677e3a99d1098635b3bf1d4ce884901ad9d4ce884c42480d6cefc77b3a992146b677e3bd930c90a35b3bf1d4c9864851ad9decea64c32428d6ce4871f2480e406b67533a213106da35b3a99d1092036d1ad9d4c9884901b68d6ce884c42480db46b678f3a312bc7403583909c5498836d1ac1e28e844bf24d8d50f1474225f92186a871c38692f890c3543c51d089364861aa1e2897e49b2430d50e844bf24d92186a888742e1d046d035443a2170e823681aa221d0947411b40d510e884a3a08da06a871c38692f86d035438e1c3490c3681aa1d0497c4861b40d50e384be2430da06a870d25f12186d035438e1c348e647019e1bb4dd04732380cf0dd46de23991c067872417f0b9c5be2623900c705e22701249bb4dd02e81310920e3e2ff17409884906ed17f8ba04c42483921c7c5ce2621241c905fc2e71310920dd02fe173898849078a3bf92fc92423a3bf1dec98648511d1e28ef64bf24288e8e3870d16b0b104746f117f0b004c422d38a8c245d42cd1151c84e2a2ea13908a8dd46de17489c84547151750b344e422a3750ba859a2721151c845d22cb13908a8dbc2e916589c84546fc17d0b3447e22a3c51dfc97e4921131df8ef64c32428898f1477b25f921444c71c3868b585882263bf1dec98623a1131e28efe4bf11d0898f1477b25f88e844c78a3bf92484742263c512fc92423a1131dfc97e49211d0898f1477b24288e844c77e3bd92144742263bf130c90a23a1131dec98648511d0898f144bf24288e844c77b25f921447422638e1c345ac23a1131c70e1a2c411d0898e382d616208e844c70d16b0b1047422638a8c245d42cd05c1ba8dbc1db0c982e0e482fe1738b7c16c6ed374072c3620b6
def fives1 : List (List Nat) := nseq 0 5 421 seqfives1
def seqsixes1 : Nat := 0x443a170ea674431c18d511485b3e09ec8b4259e443a170ea67442aa94750fc8553e09558a6451d445216cf827b22ab14710f68523d91554a4051c445216cf827b22ab101110e85c3a99d10aaa40443da148f64555290101110e85c3a99d10a3a404443a170ea655528e901110e85c3a21554a3a4044439d4ce8855528e90110b87533a21554a3a404445216cf827b228e101111485b3e09558a38404445216cf6455628e10111147c13d91558a3840442d9f04f6455628e10110f68523d91554a3840443da148f6452028e10110f68522aa9480a3840443d9ec8aaa52028e10110a47b22aa9480a38404445216cf827b22ab0fc910e85c3a99d10aaa3f243f2154f825562990fc910e85c3a99d10a3a3f243f2154f8255628e8fc910e85c3a99554a3a3f2443a170e8855528e8fc910e7533a21554a3a3f242e1d4ce8855528e8fc90fc8553e094c8a3a3f243f2154aac53228e8fc90fc7c12ab14c8a3a3f242a9f04aac53228e8fc911485b3e09ec8a383f2445216cf8255628e0fc911485b3d91558a383f24451f04f6455628e0fc90b67c13d91558a383f244521f90b87c12020fc910e87b42d9ec88083f2445216cf827b22020fc910e87b42d9d4c8083f244521f90b87442020fc910e85c3a99d108083f244521f8f825562020fc911485b3e095588083f2445216cf645562020fc91147c13d915588083f242d9f04f645562020fc911487e3a215588083f2443a1ecf645552020fc910e87b3a995548083f2443a170ea65552020fc910e85c3a215548083f24439d4ce885552020fc90b87533a215548083f243f2170f8251d2020fc910e85c3a994748083f2443a170e8851d2020fc90fc85c3a214748083f24439d4ce8851d2020fc90b87533a214748083f243f1f04aac51d2020fc90fc7442ab14748083f2443a170aaa51d2020fc910e7532aa94748083f242e1d4caaa51d2020fc910e7442aa94748083f242e1d10aaa51d2020fc8ea67442aa94748083f2445216cf8251c2020fc911485b3d914708083f243da16cf6451c2020fc91147c13d914708083f242d9f04f6451c2020fc90f685b3a994708083f2445216caac51c2020fc91147c12ab14708083f242d9f04aac51c2020fc91147b22ab14708083f242d9ec8aac51c2020fc8f827b22ab14708083f243d9ec8aaa51c2020fc90f67532aa94708083f23a99d109864922020fc8f827b226292448083f23c51dfce884bf2490db4ef674025f122490a3683bf1decea64c32428d6cea674426212406da35b3c51d0897e49b2430d50e3870d25f12186d03543c51dfc97e49211d0898efc77b26192144742263c51dec97e48511d0898e3870d16b0b10474226
def sixes1 : List (List Nat) := nseq 0 6 100 seqsixes1
def v1_0 := nseq 0 5 260 seqfives1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_1_0 : net1.part 0 1011 = v1_0 := by apply Net.fastBack; decide +kernel
def v1_1 := nseq 1300 5 161 seqfives1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_1_1 : net1.part 1011 610 = v1_1 := by apply Net.fastBack; decide +kernel
def v1_2 := nseq 2105 5 0 seqfives1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_1_2 : net1.part 1621 1198 = v1_2 := by apply Net.fastBack; decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem all5_1 : net1.five = fives1 := by
  rw [Net.part_def]
  exact Eq.trans (Net.bind five_1_0 (Net.bind five_1_1 (five_1_2))) (show v1_0 ++ (v1_1 ++ (v1_2)) = fives1 by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem all6_1 : net1.many fives1 = sixes1 := by decide +kernel
def l1chunk21p6 : List Nat := (nseq 0 6 95 seqsixes1).map net1.packed
def l1chunk22p6 : List Nat := (nseq 570 6 5 seqsixes1).map net1.packed
def layer1 : List Nat := [l1chunk21p6,l1chunk22p6].flatten
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem matches1 : sixes1.map net1.packed = layer1 := by
  have hsplit : sixes1 = [nseq 0 6 95 seqsixes1,nseq 570 6 5 seqsixes1].flatten := by decide +kernel
  rw [hsplit, Net.fl6 net1]
  simp only [layer1, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem verified1 : Certified 1 cards1 net1 fives1 sixes1 layer1 :=
  ⟨good1, lookup1, rises1, enum1, ⟨okCells1,okMasks1,okColors1,okLike1⟩, all5_1, all6_1, matches1⟩
def cards2 : Cards := ncard 480 0x44272a21a9510a3a8889d4438aa22355109d8886ac442ae222a7110ea888ad444295a222ad10ac688aa3444a9a22c4d10e54888ea443b1222b89112b488b1a64252b214559112ac84ac642aa322a5190a54c88aa642b1322a89912a4c8b128424ec2135610d2b084ab842a9c22a4e109d5086aa842ad422a6a10ea508ad2a424e52135290d29484a3a4289d2224e909c5486a2a428d52226a90e25488d248172a419952063a9085d48386a42335205d89066c481ae24297120e9890acc48195a421ad206c690a63484a5a42c2d20e52908e9483b0a42b85212b290b1968152b41195a062ad085568286b42235a0558d046c681aa342951a0a98d0a8c681953421a9a06c4d0a62684a5342c29a0a52d08a9682b0b42a85a12a2d0b118814ec41176205ab1065588266c41a36205571046b881a9c4294e20a9710a8b881754419aa206b510a5a883a5442b2a209d3106a9882acc42a6620ea310ad1a814e541172a05a950654a8266541a32a054750463a8189d4214ea0a175088ba817154198aa06355085aa838554232aa09c3506a1a828cd42266a0e23508d18c14ac611563091b182aa8c235460d4a314a51854a8c5454612a630aa318a91ac14a561152b0919582a2ac231560c4ab10a55850aac445561286b0a2358891b0149d8114ec09176029ab022d580b4ac0ca5604cab0345581266c09a36069148872a458952223a9181d48b82a46315221d89162c488ae24687122e8891ac448895a460ad222c691a2348ca1a46c0d22e50918e848bb0246b81232b091b1868852b45095a222ad181568a82b46215a2158d142c688aa346851a2a88d1a84688953460a9a22c4d1a2268ca1346c09a2a50d18a868ab0346a81a32a0d1b108884ec45076221ab1161588a62c45a16221571142b888a9c4684e22a8711a83888754458aa222b511a1a88ba1446b0a229d1116a888aac446a6222ea111ad0a884e545072a21a951614a8a62545a12a214751423a8889d4604ea2a0751883a887154588aa22355181aa8b8154630aa29c1516a0a8a8c546262a2e21518d08c84ac650563290b190aa8ca1546454a33425195428cd414652a232aa119a90ac84a565052b2909590a2aca1156444ab302559502acc41565282b2a2159890b0849d8504ec29076109ab0a0d58434ac2c25614c2b0b41585262c29a16169069032b48895a421ad280d69182b4a115a40d8d222c690a634a831a4688d2a4469094b4a0a5a42c2d2a21694a0b4ac05a4650d2868691b034a981a5290d2b088902ec488762419b1260d89162c49916240d71222b890a5c4a82e2468712a4389074c498a6242b312a19893a0c4ab06245d112668891ac44a96224e9112ac8a902e548872a41995260ca9162549912a40c752223a9085d4a02ea460752843a9070d49886a423352819a9380d4a306a45c152660a918c54a162a4e11528c88d02ac688563411b1a40d8d142c69116340d51a22a8d0a546a82a346851aa428d054c690a6342a31aa118d2a0c6aa06345511a4688d1a846a94234a911aa88ad02a568852b41195a40cad142569112b40c55a222ad08556a02ab46055a842ad050d69086b42235a811ad280d6a206b45415a460ad18856a142b4a115a888b1029d8884ec41176240bb1141d8910ec40b56221ab106558982ac458562642b104cd89066c41a362611b1260d89a06c453162458b1168589942c499162688b182958c84ac61156340ab194158d10ac612363411b1a40d8ca42c68a163488 25 0x781c86f1b06918c5d15c511384b120420f0360c02d0a8270841b0540f02403000
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
def net2 : Net := ⟨2821,
nn3 0 1 2 355 (nn1 0 1 2 3 354 (nn1 0 1 2 4 346 (nn1 0 1 2 5 282 (nn1 0 1 3 4 338 (nn1 0 1 3 5 274 (nn1 0 1 4 5 210 (nn2 0 2 3 353 (nn2 0 2 4 345 (nn2 0 2 5 281 (nn1 0 2 3 4 337 (nn1 0 2 3 5 273 (nn1 0 2 4 5 209 (nn1 0 3 4 5 145 (nn2 1 2 3 352 (nn2 1 2 4 344 (nn2 1 2 5 280 (nn1 1 2 3 4 336 (nn1 1 2 3 5 272 (nn1 1 2 4 5 208 (nn1 1 3 4 5 144 (nn0 2 3 4 328 (nn0 2 3 5 264 (nn0 2 4 5 200 (nn1 2 3 4 5 136 (0))))))))))))))))))))))))),
expandN 982 0x1e8938270f409d13a79ef389d13a79ef389d13479a4d97c3cc5f0f2c9a3ca792f21e3b1e78c4a8953c52584b1e23c32584b1e23c32584a1e111a24c4788f128782f008f128782f009412877e4689211e5284908f294246478913be23c479deb2a63cef08b1167764608c3ba7724608c3ba7724608a3b820644884909228edddb109228edddb114228ed48710320a44084a8820a44084a8822042487bb420a4154228450842c82905508a114210a212425d9bb220a4148290520aec59b3b01fe3fdd7901202eb9d6901202eb9d69011faeb0758fb1e43c87ebab7543c87ebab7543f47eba91ee3ac768f91e49ec768f91e49ec7c8f21f03d4740e81d03d0768ed4f09e13c0f41da3b53c2784f03cc790f2750e9c748e91d29d93b27674c3b4768ed1da3b5d2ba41d23a474a764ec9d8748e91d23a4748e9746e88720e4742398733a073e398733a073e3987139e1a83806c0d81c4e75ce0d81c4e75ce0e21c4e6c6a0de1b09b46f0d84da3746c0dc7343606c399654c79cc0d01a0e5c690d272ce54690d272ce54690ce7282f4660c3186339c9b92186339c9b9219c339c88c817a2fc650c34c22fc650c34c2328618c97202fc5fa5d4ba974628bf17e9752ea5d18830c61b8f71c2fc5f8bf17e2fdc6b367182e45cb8b1762edc53891762edc53891762ddc40a516a2b0560b770ee18560b770ee185b8b770a2c4528a71662b12a0a71662b12a0b31582c8578a2144288570a714e94528a5115c29c53a514a2944568ac158e11c18a314628d27a4f49ee08538a714e29c53b8170028c518a349e93d278a314628c518a3146dfd9b37e124df44c37c130df1bda4a1242504e8986f42744c379130de04788f11e2684a09448c9192309a1282512324648c2644c09812c24048090488911223771282504a094128dd9ba8901202412224448824048090120240483746e622c45b7211a235b8b7011a235b8b7011a225b787810e1f83f0896dcdb43f0896dcdb4448896d820c3c07a10a1f91d87a10a1f91d8850fc211b587a0f48dd1ba371001e83d23746e8dc3f87e0fcda9b487a0f41e83d07a6d0cd9b38740e8d983b0766cad903b0766cad903b0726c6180380670ce1c9b13610ce1c9b13610e41c9b006c0c01883706745c1883706745c1b83386d0d41742e85d0d21883122b4568ac348620c48ad15a2b0d019c33b5f6bc1782f05e4528a514b5d0c4188310620c4d71ad85e0bc17914a294521782f05e0bc1782f35a66cd6426b580a6d5c29b576ac8902684f0b014daa8580a6d5029b530941282505509e13d102204401542784f440881100540a614c2884b09612d0f21e43cd482784f09e13c27b516a012c2584b43c8790f04b09612c2584b096d3d9531e69cd35a634b0801002004608610da5043086d242084108285d0ba1769010c2184308610da3b4608210420a1742e85c208410821042084168ad101e03c6860f81f3426820f81f3426820f81d3400500e01782f074cfd9f02f074cfd9f03a074cf41a0280540d817a0e0540d817a0e06c0bc1a83204a094128310540a905a0b4160c41502a41682d0583005e0bd9e33b04c098132094128259d02a0540a81502a672ce01302604c82504a0904c0981302604c0999bb3666a0519a01a66606999b324060500b01f034cc40f81a660069978110220440e01602c7fcff9ff0380580b1ff3fe7fc0d81a034060090120247f4fe9fd65c0580b01602c05996b2c024048091fd3fa7f40901202404809012656ca98f329650c9d9300600c01806009012c940480964801c038073ec7d8fb32301202404809012c899080700e01cfb1f63ec01c0380700e01c03b2063ec798eb1c002004009f03e07c18d801002004f81f03e00040080100200400b1a,
expandN 322 0x1a203c078d0c1f03e684d041f03e684d041f03a7ce540aa03c2aa554ab83e56ead9f31552ae0f95bab67cc55c1f15707cf94a89502a0548ab1552aaadd5bab62a4558aa95556eadd5b1562aa554ab95707c0c81282504a54ca91522a4ad55aab52a6548a915256aad55a9562ac558aa9552aacf19d82604c09904a0941254ca99532a6f91f23e42a4548a91522a4549f1b3804c098132094128241302604c0981302666ecd99a8146680699981a666f88a4014028524a601a034f84a601a034f800d01a7be514a2945294524a49493fe7fcff94a292524a49ff3fe7fca614c2980680d01a7bc600c018028c518a3146560ac15814a294528a53dd7baf74a4949292524a49497b851cc018030051ca394728eb41682d028c518a3146560ac15814628c518a314628cf6d9531e652ca193bda00c0180314201202404bd901202404bd8556aad5593f27e4fc9faaa554aa8a1142284509ebbd77ae0240480901202404b22280aad55aab280500a01407acf59eb13f27e4fc9faaa554aa89f93f27e4fc9f93f7aac7d8f31d7a8780f01e0002004008013e07c0f83d33c0780f013c2784f09e3d27a4f4800801002004f81f03e00040080100200400b1a,
expandN 410 0xa3980300600a394728e51d682d05a051ca394728eb41682d028e51ca394728e51cc01812f65ecc0181302604a3ace5a0b40c098130251d672d05a0604c094730251ca39802fa5e4be17b2fa5f4c118159eb396817d2fa608c0acf59cb40be982302608c09473001e8bd1792f21e8bf17d2fab3d67ace0f45f8be97d59eb3d6717e2fa5f4c1182302601fe07a0f48dd1ba371001e83d23746e8dcbf17e2fc5f4be97d7f6da43d07a0f41e83d36866cd9c3a0746cc1d83b3656c81d83b3656c81d8393fa2da5c43a1722e45d03b2c9590fe4b91740ecb25643f92e81d8ba0767f05b8b696d2de5ccb9172592b256416f2e65c8b92c9592b20b99722e45d0ba0760d41742e85d2e05bcb796f58eb1d639702de5bcb7ac758eb1cb99732e65c8b91726bed782f05e0bc8a514a292e05c0b81707eefddfb96f2de5bcb796f2defd9ad85e0bc17914a294521782f05e0bc1782f35a66cd6426b580a6d5c29b577ea5942684d2cc5a4298537e85a4298537e614c29bf22c4588b11672cc598b3220440880b39662cc599102204405a4b49690a614c29bf1342684d09632c658cb1ac2584b08b39672ce59df83f07e0598b31662cc598b33ef2c8684d09a12c8590b21645beb7d6f9632c658cb1ac2584b08b19632c658cb19637dcca98f34e69ad31f6840080100af84308610df604308610df5abd57aaf4ae15c2b85715e2bc57857caf95f2befa9f53ea08610c2184308610da395d57aaf55e95d2ba574aebe97d2fa4ae15c2b85715e2bc578570ae15c2b8570ae3e8,
expandN 441 0x1ac3506a0d41ac3586b0d62e45c8b90d61ac3586b1722e45c86b0d61ac3586b0d640e352694d29a83526a4d49ac5c2b91721a93526a4d62e15c8b90d49a93586a4d61ac81c3606a1a634a3606c1aa352b8970ae41b0360d51a95c4b85720d83546a4d51a935903a078d41bc361712e25c23786c2e25c4b846e8d83546a8d4c0e81a3606c39966d030d09a1342590b21642c8b7d6fadf2c8590b21645beb7d6f9642c8590b21642c8684d119c338684d11a23445916eadf5be688d11a22c8b756fadf344688b21a22c8590d099e334674ce19e33c68cd12de5bab7ccf19e3466896f2dd5be678d19a2346688b21a117e66ccd19a17e67ccf19e5bcb796e8bf33e678cf2de5bcb74cf99e33c68cd19a234302c5f8bf4ba9752e8c517e2fd2ea5d4ba67ccf99f33c678cf40a71c2fc5f8bf17e2fdc6b367182e45cb8b1762edc53891762edc53891762de0498e3242e4c999332a2ed6c2d781064cca8bb5b0b5e041951766545dc0731e638c719032864cc9ad85b0b5cc819432664d6c2d85ae650c999332a6545d8af14428851191320640c82d65acb58c89903206416b2d65ac650ca19432664cc9b8470628c518a349e93d27991322644c8c0680d018c8190320640c819080ae00518a314693d27a4f14628c518a314628dbfb366fc249be8986f8261be40430c248491873142604c4033142604c4021302620098330660cc418730e61d2324648c620c398730e91923246314628c5098130262001c0380700c218430861168ad15a2620c4188310ffdffbff30e61cc398730e61dff185380700e018530a614c2aee5dcbb8c218430861168ad15a2610c2184308610c23fd,
expandN 411 0x740e71ce39c740e81d03a0bd97b2f63a0740e81d05ecbd97b1d03a0740e81d03a07809d1382707389d13a2747417caf65ec4e89d13a3a0be57b2f62744e8e813a3a0740f013326cbe17b1365f0bd89a9343a07820ebc97907819531e83871ce39c739672ce59cb5e6bcd799cb39672ce5af35e6bcce59cb39672ce59cb834720e21c438e720e41c8396bc179af3390720e41cb5e0bcd799c839072ce41cb3970688f11a38a7108f11e39272178af05e64788f1c9390bc5782f323c724e41c939072e0d41b2344908f2f15e2bc09211e5e2bc57812323c724e49c88350648f11e77acda0c1c0380700c298530a615772ee5dc614c298530abb9772ee30a614c298530a6160b9c13766ece01c1382704c2aec5dcbb8e09c1382615762ee5dc704e0985382614c2c1737a6e4de1bb37a6f4e11c15dabb1771bd37a708e0aed5d8bb8de9c2382708e098582e414dd1b9372414df1bd37abb576aec20a6f8de9bd5dabb5761be37a6f4e11c238305e0b10520aa114228421641482a84508a10df1be37c6f4de9bd82aec88290520a41482bb166cec07f8ff75e40480bae75a40480bae75a4047ec1435a6c47f9b23646d080ae75cd04cd91b4202b9d73413368404da1018246b8d69ad35e6ccd91b25ceb9d731af3666c8d92e75ceb98d99b23646d0da1011ea3a0740e83606bcd79af5cab95729b035e6bcd7ae55cab94d99b33666c8d91b2750e9c748e91d29d93b2763606c0d81b0823046089af35e6bcd79af35f041d20e91d23a53b2764ec3a4748e91d23a474ba3,
25,
0x163b156a35528934ac3598cd4622d148d82b118a8441a090a44219088,
0x61744a0000000164090000000143870000000000030000000000000000000000000000000000000000000000000000000000000000000153c80000000133460000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000123050000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000002c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
expandN 26 0x21341f84508a114228450961242484708a1142284b0921242384508a114218410820fc1e,
expandN 176 0x84d07e1f43d8790ecf2b1761e7958bb0f3b076e1d30f61f0e587b0f3b076e179e561ec3d879e561ec3d879dc870780ec1db61ec3d879d83b6c3d87b0f3b7094ed9db3b676cedc3786d0c8ed9db3b70bcf2b1761e79587c2b3b676e1ab0f61e79587c2b3b6772179e561ec3d879d885d0b4f01d83b6c3d87b0f3b90d0f01e03b876cedb0f61ec3cedc253b676ced9db61ec3e191db3b676cedc3386476ced9db61f0aced9db3b70bcf2b0f85676ced9db86276cedc3061f0aced9db6210aced9dc85e762171db8530b4f01dc8530b0f01e03b7084ed9db3b6c42159db3b6c42159db3b90a9869db85276e14c28610c1a13c1e,
lutN⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem good2 : cards2.valid 2 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem rises2 : cards2.sorted = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem lookup2 : (List.range cards2.n).map cards2.desc = cards2.bands.flatten.map Prod.fst := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem enum2 : (List.range net2.n).map net2.get = cards2.expand := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okCells2 : net2.checkCells = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okMasks2 : net2.checkMasks = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okColors2 : net2.checkColors = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okLike2 : net2.checkLike = true := by decide +kernel
def seqfives2 : Nat := 0x28611fe8e04619a0d4248ff45b9a0ccbea2747a23751aa64950ea3bd1aa64d324a87d4208cc45d18dd3e09eb42c20f8c6e9ed4f0a1a10406373f21ee4eac74631ba87d4208cc45d18d13e09eb42c20f8c689ed4f0a1a10406343f21ee4eac74631a287d4208cc31b98d13da9e146618dcc68a1f50822e8c6e6344f827ad17463731a287d1988ba31b98d14208cc45d18dcc689ed4f0a1a0c6e6344f827ad0b063731a27c13d683e31b98d13e085841f18dcc689eb42c20f8c6e6344f6a78504063731a27b50d082031b98d13c286841018dcc687e43dc9d58c6e6343f09f54ea863731a1f70f7a74831b98d0fc87b93a318dcc687e43ab1d18c6e6343dc9d58e8c63731a27b53c28684101720fc87b93ac97c4b7a9f04f5a16107c5b63e31e54ea073c2d01f18f2a75039e1674f8c7b83a81680b3a7c63ca9d40b4059d3f39e54e785a02ce9f18f2a73c2d01674f8c75039e1680b3a7953a81cf0b4059d3931c84e2a5a02ce9f90f727563a31550fb67b23a39554a627d83d79d54aa851f3f21ee4eac74628e1f6cf647472aa9470fc87b93ab1550a387e43dc9d18aa851c3f21d58e8c55428e1ee4eac7462aa1470fb67b23a394c4a387db3d91554a6251c3ed9d1caaa53128e1ec8e8e5552989470fb07af3aa9550a367d83d79d54a3e51b3ec1ebcaa851f28d9f60eaa55428f946cf5e7552aa147ca367d03d51d10a585183e39e4cea073c2849f1cf2675039e1418f8e7933a81424a0c7c73c99cf0a125063e39d40e785092831e4cea073c2849418ddc6e936e9424a0c7c23cf1e24e825043e09e30f1073b2819f44f647953a29400f8c7af3d39d0ca006ee3749b748e446f3931c549844912261bb8dba4c32479130e1e4be24d121487a72638a93089224383771b7498648f21c1c98e4271522610e0ddc6e936e913087072138a930c8984383771b7498644c21c1c98e2a4c222610e0dd26dd261113087072638a92448984383771ba492244c21c1c9898449122610e0e2a4c224891308706e926112448984383931c8491e44c21c1bb8dba48f22610e0e424c324791308706ee261923c89843836e930c91e44c21c1c7497a48824210dcddc6e936e91c88626ee3749b748de43138c1c108e446f2189bb8dd247223790c4ddc6dd23911bc8626e936e91c88de4313771ba4dba4142001f78e9a5281c70dbd3ee7462bb94706dc7b93a315dca3836e3909c54aee51c1b71c84e2a45a21c0db8e2a49122d10e06dc6e9248916887036e4fc9d58aa854c1b69f90eac5542a60db4e4c7212aa15306da726390913089236d39313088984491b69ba498444c2248db4e644da2248e346da7f13ab953070836d38f92d48843831b61cb89a645a1b70d9cfd875c2a10e0c6c87d73af15646d83643f21ee4eac7461ad9f90f727562aa0d6cfb07af3aa95506b67e43dc9d18aa835b4fc9d58e8c5541ad9f90eac7462aa0d6cf727563a315506b67d83d79d54a3e35b3ec1ebcaa851f1ad9f60eaa55428f8d6cf5e7552aa147c6b67e43dc9d58a3835b3f21ee4e8c51c1ad9f90eac74628e0d6cf727563a314706b67e43dc9550a3835b3f21d58aa851c1ad9ee4eac55428e0d6cfc87462aa14706b67b93a31550a3835b3ab1d18aa851c1ad9f60f5e75528d8d6cfce7b82aa946c6b67d83d79550a3635b3ec1d54aa851b1ad9ebceaa55428d8d6cfb07af28f946c6b67d83aa947ca3635b3d79d54a3e51b1ad9f60aa851f28d8d6cf5e55428f946c6b67552aa147ca3635b3ab1d189844911ad9c98e2a4c22488d6cfc87d83dc11306b67263909c5489835b3931c5498444c1ad9ba4dba4c22260d6ce4c71524891306b6726261124489835b38a930892244c1ad9ba49844912260d6ce4c72124791306b67e73ed9ee487035b3931c84e2a4381ad9c98e2a4c221c0d6cdd26dd26110e06b672638a924487035b39313089224381ad9c5498449121c0d6cdd24c224890e06b6726390923c87035b3931c848984381ad9c98e2a44c21c0d6ce4271522610e06b66e936e913087035b39313088984381ad9c5498444c21c0d6cdd24c222610e06b66dd261113087035b39312448984381ad9c5492244c21c0d6cdd249122610e06b64c2248913087035b393123c8984381ad9c8491e44c21c0d6cdba48f22610e06b67d73db1d78ab235a3f09f54ea853a1aca00ce9e5451c70d48e444e02290dbc6a47f53ad15dc6dc3503ee1ef4e905641a59fa8fbc74d2940d28fc87b93ab1d186927db3d91d1caaa3493f21ee4eac5541a49f90f727462aa0d24fc87563a315506927b93ab1d18aa83493ed9ec8e8e5311a49f6cf645552988d24fb67472aa94c46927b23a39554a623493f21ee4eac51c1a49f6cf6474728e0d24fc87b93a314706929f73ab1d18a383493f21d58e8c51c1a49ee4eac74628e0d24fb67b22aa94706927db3a39554a383493d91d1caaa51c1a49f90f7255428e0d24fc87562aa14706927b93ab1550a383493f21d18aa851c1a49ee4e8c55428e0d24eac7462aa14706927db3d914c4a383493ed9d1ca6251c1a49ec8e8e53128e0d24fb655529894706927b22aa94c4a383493a39554a6251c1a49f9cf7055528d8d24eac746261124469272638a93089223493f21f60f7044c1a49c98e427152260d24e42715261913069272638a93088983493931c5492244c1a49bb8dd24912260d24e4c4c224891306927152611244898349374930892244c1a49f9cfb67b921c0d24e4c72138a90e069272138a930c8703493931c549844381a49c98e2a49121c0d24ddc6e924890e0692726261124487034938a93089224381a49ba498449121c0d24e4c72122610e069272638a91308703493909c548984381a49bb8dd244c21c0d24e424c322610e06927152619130870349377130c8984381a49c9898444c21c0d24e2a4c222610e06926e9261113087034939312448984381a49c5492244c21c0d24ddc49122610e06926e9248913087034926112448984381a4a7b10cc83f1ad8d24fce7db3dc8d6c6927e43ec1ee06b63493f21ee4eac35b1a49f90f727461ad8d24fc87563a30d6c6927b93ab1d186b63493931c84e2a35b1a49f9cfb65551ad8d24fce7b82aa8d6c6927e43ec15506b63493f21ee4aa835b1a4a7aceac5541ad8d24fc87562aa0d6c6927b93ab15506b63493f21d18aa835b1a49ee4e8c5541ad8d24eac7462aa0d6c69272639095506b63493f21ee4a3835b1a49f6cf7251c1ad8d24fc875628e0d6c6927b93ab14706b63494f69d18a3835b1a49f90e8c51c1ad8d24f7274628e0d6c6927563a314706b63493909c54a3835b1a49f6caaa51c1ad8d24e2a55528e0d6c6927e42aa14706b63493dc9550a3835b1a49d58aa851c1ad8d24e8c55428e0d6c6927212aa14706b63493f39ee0a3635b1a49f60f7051b1ad8d24fce55528d8d6c6927b82aa946c6b63493ec1550a3635b1a49c98aa851b1ad8d24eac7462610d6c69272638a93086b63493ab1d1892235b1a49c98e2a4911ad8d24eac4c22488d6c69274626112446b6349393130892235b1a49c549844911ad8d24dd24c22488d6c6927e43ec11306b63493f21ee089835b1a49f60f7044c1ad8d24e4c7212260d6c69272638a91306b63493909c5489835b1a49c9898444c1ad8d24e2a4c22260d6c6926e926111306b6349393124489835b1a49c5492244c1ad8d24dd24912260d6c6924c224891306b63493f39f6c87035b1a49f9cf724381ad8d24fb67b921c0d6c69272639090e06b63493931c5487035b1a49c84e2a4381ad8d24e4c4c221c0d6c69271526110e06b6349374930887035b1a49c989224381ad8d24e2a49121c0d6c6926e924890e06b6349261124487035b1a49c988984381ad8d24e4244c21c0d6c69271522610e06b6349374913087035b1a493088984381ad8d2492244c21c0d6c6927d13d91e54a623403f21e24eac55419f9c98e084c22260cfcf827b93a3147067c71838a924487033e3e31ebcf4e51f19ea7b53c27452960cf0f627933a294b06789f04f59d0ca3033b3e39ec0e8651819d9bb8dd26dd2830cb0ddc6e936e91c86586ee3749b74a1232b3771ba4dba46f1959f90fb07b82820ca8fce7db3dc940c6547263909c5486232a38a938c92243817b9ba4dba45a21c0b5ce4248f22d10e05ae6dd24791688702d73771ba489844916b1c8498644c2248b58ddc4c322611245ac6fa26b91245ec2d637b13508b42d71681c989844b42260b34eac746261923c5886ee36e930c91e2c43771ba4dba44c1621c84e2a4c32260b10ddc6dd26191305886ee37492448982c43771b7491e44c1621c8498648f2260b10ddc4c324791305886dd261923c8982c43771ba4dba4381621c84e2a4c321c0b10ddc6dd26190e05886ee37492448702c438a92f89224381621bb8dba48f21c0b10e424c324790e05886ee261923c8702c436e930c91e4381621c84e2a44c21c0b10ddc6e922610e05886ee36e91308702c43749b748984381621c8498644c21c0b10e2a4c322610e05886ee26191308702c436e930c8984381621c5492244c21c0b10ddc49122610e05886e924891308702c4390923c8984381621bb891e44c21c0b10dba48f22610e05884c324791308702c43771ba4dba4141621bec9224381740b10e3c70e25e921457e71d25e92209082bf38e92f491043715f9c7497a48421b8afce3a48824210dc57e4bd244121086e2bf3ab1d1898648f1591bb8dba4c32478ac8ddc6e936e91305646ee36e930c8982b23749b7498444c1591c98e4248f2260ac8ddc6dd2479130564721261923c8982b2377130c91e44c1591b7498648f2260ac8e4c4c224211305646ee3749b748702b23771b749864381591ba4dba4c221c0ac8e4c72124790e05646ee36e923c8702b2390930c91e4381591bb898648f21c0ac8dba4c324790e056472639091308702b23771ba48984381591bb8dba44c21c0ac8dd26dd22610e056472126191308702b2377130c8984381591b7498644c21c0ac8e4c4c222610e05646e926111308702b236e93088984381591c9891e44c21c0ac8e4248f22610e05646ee24791308702b236e923c898438159130c91e44c21c0ac8ddc6e936e90005646f224790e05ce2b23771ba4dba2c41591d58e8c4c31620ac8ddc6dd2618b105647563a3123c5882b23771b7491e2c41591d5898648f1620ac8e8c4c32478b10564721261923c5882b2377130c91e2c41591b7498648f1620ac8ddc6e92260b105646ee36e91305882b23749b748982c41591c8498644c1620ac8ddc4c32260b105646dd26191305882b2390923c8982c41591bb891e44c1620ac8dba48f2260b105644c324791305882b23771ba48702c41591bb8dba4381620ac8dd26dd21c0b1056472126190e05882b2377130c8702c41591b749864381620ac8e4248f21c0b105646ee24790e05882b236e923c8702c4159130c91e4381620ac8e4244c21c0b105646ee22610e05882b237491308702c41591b748984381620ac898644c21c0b1056448f22610e05882b237c930c8982c41579bd098444c1590ab8e3c70e25e921455670f25f126890a2ab38792f893443d1559c3c97c48521e8aace1e49a24290f45564be24d121487a2ab38f1c3897a2bf1559c78e1c48515f8aace3c4bd2428afc55670e25e921457e2ab3e89ec8f2a7451529f18f5e7a73a18a90ddc6e936e91c85266ee3749b748de2933771ba48e446f1499bb8dba4722378a4cdd26dd23911bc5266ee3749b748622933771ba48e44311499bb8dba4722188a4cdd26dd23910c45266ee37491bc8622933771b748de4311499ba4dba46f2188a4cddc47223790c45266e923911bc86229336e91c88de4311499ba4dba4222000900ddc6e920a104447e6ee3749b7489822d3771ba4dba4141169bb8dd26dd20008b4ddc6e920a100045a6ee36e905080022d3749b748284001169bb8dd26dd21c086cddc6e936e90504366ee3749b7480021b3771ba482840010d9bb8dba414200086cdd26dd20a10004366ee3749b7445a21b3771ba482822d10d9bb8dba414116886cdd26dd20a08b44366ee374900045a21b3771b7480022d10d9ba4dba400116886cddc41420008b44366e920a100045a21b36e905080022d10d9bb8dd26dd1fc87f0dd26dd21110003926e936e90884801c93749b748002400e49ba48444001200724dba42220009003926f721109004441c9377107482223f0e41bcc82225611f86e4de225511f08d83726dd21110744801a23771b7483a1c80d11bb8dd2414208867cddc6e920a08fc33e6ee374904447e19f377105082223f0cf9ba482841111f867cde641112b08fc33e72127012d439219f37490888221c90cf9bcc8222560dc867cde641111f86e433e6f312b08fc37219f208895847e1b90cf8f644aa23e0dc867cdd441a12088903366e7205095447c1993931c549844910c89bb8dba4c32478644ddc6e936e90503226ee3749b748001913771ba48284000c89bb8dba4142000644dd26dd20a10003226ee3749b7445a1913771ba482822d0c89bb8dba4141168644dd26dd20a08b43226ee374900045a1913771b7480022d0c89ba4dba4001168644ddc41420008b43226e920a100045a19136e905080022d0c89bb8dd26dd10d8644ddc6e920a086c3226ee36e90504361913749b7482821b0c89bb8dd240010d8644ddc6dd200086c3226e936e9000436191377105080021b0c89ba482840010d8644dba414200086c3226ee37488b44361913771b7445a21b0c89ba4dba22d10d8644ddc414116886c3226e920a08b443619136e905045a21b0c89bb880022d10d8644dd2400116886c3226dd20008b443619120a100045a21b0c89be482822d10c0644df826012088903026f7211090044418137b90884801c90c08fa84822240e48604dee42211107243026f7120088839218121109004441c90c08f784481ba0cb060482c2220dd065830240312b06e43081801e589543721840c01c98e2a4c224885f4ddc6dd261923c2fa6ee3749b7482817d3771ba4dba4000be9bb8dd241420005f4ddc6dd20a10002fa6e936e905080017d3771ba4dba22d0be9bb8dd241411685f4ddc6dd20a08b42fa6e936e905045a17d3771ba480022d0be9bb8dba40011685f4dd26dd20008b42fa6ee20a100045a17d374905080022d0be9b7482840011685f4ddc6e936e886c2fa6ee374905043617d3771b7482821b0be9ba4dba41410d85f4ddc6e9200086c2fa6ee36e900043617d3749b7480021b0be9bb882840010d85f4dd2414200086c2fa6dd20a100043617d37910004a021b0be9bb8dd222d10d85f4ddc6dd116886c2fa6e936e88b443617d377105045a21b0be9ba482822d10d85f4dba414116886c2fa6ee20008b443617d374900045a21b0be9b7480022d10d85f4828400116886c2fa7263909c5432217d3771ba4dba1910be9c84e2a4c30c885f4ddc6dd26186442fa72638a930832217d3749b749841910be9c98e2a4910c885f4ddc6e924886442fa726261124432217d38a93089221910be9ba49844910c885f4e2a4be24886442fa726390923c32217d3771b7491e1910be9c8498648f0c885f4ddc4c324786442fa6dd261923c32217d39313089081910be9bb8dd24140c885f4ddc6dd20a06442fa6e936e905032217d3771ba48001910be9bb8dba4000c885f4dd26dd20006442fa6ee20a100032217d37490508001910be9b748284000c885f4ddc6e911686442fa6ee36e88b432217d3749b7445a1910be9bb882822d0c885f4dd241411686442fa6dd20a08b432217d377100045a1910be9ba480022d0c885f4dba40011686442fa41420008b432217d3771ba44361910be9bb8dba21b0c885f4dd26dd10d86442fa6ee20a086c32217d37490504361910be9b7482821b0c885f4ddc40010d86442fa6e9200086c32217d36e90004361910be905080021b0c885f4ddc22d10d86442fa6e9116886c32217d36e88b44361910be905045a21b0c885f480022d10d86442fa6ee3749b741f40e6
def fives2 : List (List Nat) := nseq 0 5 707 seqfives2
def seqsixes2 : Nat := 0x143ea1046622e8c6e6344f827ad0b083e31b98d13da9e14342080c6e6343f21ee4eac74631b98d0f8c7953a81cf0b4059d3f21ee4eac7462aa1470fb67b23a39554a6251c3ec1ebceaa55428f946cf8e7933a81cf0a125063931c5498449122610e0ddc6dd261923c8984383771ba4dba47223790c4fc87b93ab1d18aa835b3ec1ebceaa55428f8d6cfc87b93ab1d18a3835b3f21ee4eac55428e0d6cfc87b93a31550a3835b3f21d58e8c55428e0d6cf727563a31550a3835b3ec1ebceaa55428d8d6cfb07af3aa947ca3635b3ec1ebcaa851f28d8d6cfb07552aa147ca3635b3d79d54aa851f28d8d6ce4c715261124489835b3931c5498449121c0d6ce4c72138a913087035b3931c5498444c21c0d6cdd26dd261113087035b3931c5492244c21c0d6ce4c4c2248913087035b38a930892244c21c0d6cdd24c2248913087035b3931c8491e44c21c0d6cfc87b93ab1d18aa83493ed9ec8e8e5552988d24fc87b93ab1d18a383493ed9ec8e8e55528e0d24fc87b93ab1550a383493f21ee4e8c55428e0d24fc87563a31550a383493dc9d58e8c55428e0d24fb67b23a394c4a383493ed9ec8aaa53128e0d24fb67472aa94c4a383493d91d1caaa53128e0d24e4c71526112448983493931c5498449121c0d24e4c72138a91308703493909c5498644c21c0d24e4c71526111308703493931c5492244c21c0d24ddc6e92489130870349393130892244c21c0d24e2a4c22489130870349374930892244c21c0d24fc87b93ab1d186b63493f21ee4eac5541ad8d24fc87b93a315506b63493f21d58e8c5541ad8d24f727563a315506b63493f21ee4eac51c1ad8d24fc87b93a314706b63493f21d58e8c51c1ad8d24f727563a314706b63493f21ee4aa851c1ad8d24fc87562aa14706b63493dc9d58aa851c1ad8d24fc87462aa14706b63493dc9d18aa851c1ad8d24eac7462aa14706b63493f39ee0aaa51b1ad8d24eac74626112446b63493931c549844911ad8d24fc87d83dc11306b63493931c84e2a44c1ad8d24e4c71526111306b63493931c5492244c1ad8d24e4c4c224891306b634938a930892244c1ad8d24dd24c224891306b63493f39f6cf724381ad8d24e4c72138a90e06b63493931c549844381ad8d24e4c71524890e06b634939313089224381ad8d24e2a4c224890e06b634937493089224381ad8d24e4c72122610e06b63493931c548984381ad8d24e4271522610e06b634939313088984381ad8d24e2a4c222610e06b634937493088984381ad8d24e4c49122610e06b634938a92448984381ad8d24dd249122610e06b634926112448984381ad8d24ddc6dd261923c8982c43771b7498648f21c0b10ddc6e936e91308702c43909c5498644c21c0b10ddc6dd26191308702c43771ba492244c21c0b10ddc6dd24791308702c4390930c91e44c21c0b10ddc4c324791308702c436e930c91e44c21c0b10e3a4bd244121086e2bf3771b7498648f2260ac8ddc6dd261923c8702b23771ba4dba44c21c0ac8ddc6dd26191308702b23749b7498444c21c0ac8e4c72124791308702b23771b7491e44c21c0ac8e424c324791308702b2377130c91e44c21c0ac8dba4c324791308702b23ab1d1898648f1620ac8ddc6dd261923c5882b23771ba4dba44c1620ac8ddc6dd26191305882b23771b7491e44c1620ac8e424c324791305882b2377130c91e44c1620ac8dba4c324791305882b23771ba4dba4381620ac8ddc6dd26190e05882b23771b7491e4381620ac8e424c324790e05882b2377130c91e4381620ac8dba4c324790e05882b23771ba48984381620ac8ddc6dd22610e05882b23749b748984381620ac8e424c322610e05882b2377130c8984381620ac8dba4c322610e05882b2390923c8984381620ac8ddc48f22610e05882b236e923c8984381620ac898648f22610e05882b238792f893448521e8aace3c70e25e921457e2ab3771ba4dba4722378a4cddc6e936e91c88622933771ba4dba46f2188a4cddc6e923911bc8622933771b748e446f2188a4cdd26dd23911bc8622933771ba4dba41420008b4ddc6e936e905080021b3771ba4dba414116886cddc6e936e900045a21b3771ba4828400116886cddc6dd20a100045a21b3749b74828400116886cdd26dd21110004801c93771ba482841111f867cde641112b08fc37219f3771ba4dba4142000644ddc6e936e905045a1913771ba4dba4001168644ddc6e920a100045a1913771b748284001168644dd26dd20a100045a1913771ba4dba41410d8644ddc6e936e90004361913771ba482840010d8644ddc6dd20a10004361913749b7482840010d8644ddc6e936e88b44361913771ba482822d10d8644ddc6dd20a08b44361913749b7482822d10d8644ddc6e920008b44361913771b7480022d10d8644dd26dd20008b4436191377105080022d10d8644dd241420008b443619136e905080022d10d8644dee42212008883921813771ba4dba41420005f4ddc6e936e905045a17d3771ba4dba40011685f4ddc6e920a100045a17d3771b7482840011685f4dd26dd20a100045a17d3771ba4dba41410d85f4ddc6e936e900043617d3771ba482840010d85f4ddc6dd20a100043617d3749b7482840010d85f4ddc6e936e88b443617d3771ba482822d10d85f4ddc6dd20a08b443617d3749b7482822d10d85f4ddc6e920008b443617d3771b7480022d10d85f4dd26dd20008b443617d377105080022d10d85f4dd241420008b443617d36e905080022d10d85f4e4c715261124432217d3771b7498648f0c885f4ddc6e936e905032217d3771ba4dba4000c885f4ddc6e920a100032217d3771b748284000c885f4dd26dd20a100032217d3771ba4dba22d0c885f4ddc6e920a08b432217d3771b7482822d0c885f4dd26dd20a08b432217d3771ba480022d0c885f4ddc6dd20008b432217d3749b7480022d0c885f4ddc41420008b432217d374905080022d0c885f4dba41420008b432217d3771ba4dba21b0c885f4ddc6e920a086c32217d3771b7482821b0c885f4dd26dd20a086c32217d3771ba480021b0c885f4ddc6dd200086c32217d3749b7480021b0c885f4ddc414200086c32217d374905080021b0c885f4dba414200086c32217d3771ba445a21b0c885f4ddc6dd116886c32217d3749b7445a21b0c885f4ddc414116886c32217d374905045a21b0c885f4dba414116886c32217d377100045a21b0c885f4dd2400116886c32217d36e900045a21b0c885f4828400116886c32217d
def sixes2 : List (List Nat) := nseq 0 6 241 seqsixes2
def v2_0 := nseq 0 5 361 seqfives2
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_2_0 : net2.part 0 841 = v2_0 := by apply Net.fastBack; decide +kernel
def v2_1 := nseq 1805 5 338 seqfives2
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_2_1 : net2.part 841 750 = v2_1 := by apply Net.fastBack; decide +kernel
def v2_2 := nseq 3495 5 8 seqfives2
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_2_2 : net2.part 1591 1230 = v2_2 := by apply Net.fastBack; decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem all5_2 : net2.five = fives2 := by
  rw [Net.part_def]
  exact Eq.trans (Net.bind five_2_0 (Net.bind five_2_1 (five_2_2))) (show v2_0 ++ (v2_1 ++ (v2_2)) = fives2 by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem all6_2 : net2.many fives2 = sixes2 := by decide +kernel
def l2chunk35p6 : List Nat := (nseq 0 6 65 seqsixes2).map net2.packed
def l2chunk36p6 : List Nat := (nseq 390 6 100 seqsixes2).map net2.packed
def l2chunk37p6 : List Nat := (nseq 990 6 76 seqsixes2).map net2.packed
def layer2 : List Nat := [l2chunk35p6,l2chunk36p6,l2chunk37p6].flatten
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem matches2 : sixes2.map net2.packed = layer2 := by
  have hsplit : sixes2 = [nseq 0 6 65 seqsixes2,nseq 390 6 100 seqsixes2,nseq 990 6 76 seqsixes2].flatten := by decide +kernel
  rw [hsplit, Net.fl6 net2]
  simp only [layer2, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem verified2 : Certified 2 cards2 net2 fives2 sixes2 layer2 :=
  ⟨good2, lookup2, rises2, enum2, ⟨okCells2,okMasks2,okColors2,okLike2⟩, all5_2, all6_2, matches2⟩
def cards3 : Cards := ncard 480 0x44372a21c75111ba886ec443ae222b7110e56888eb443b1a22b8d112b688b1b64272b21a9590a3ac889d6438ab22355909d8c86ac642ae322a7190ea8c8ad464295b222ad90ac6c8aa3644a9b22c4d90e54c88ea643b1322b89912b4c8b1a8426ec21a7610dab084eb84355c2156e115370875384569c21baa10eb508adaa426e521a7290da9484e3a4351d2146e9113748713a4469d21b8a90e35488da68172b41995a063ad085d68386b42335a05d8d066c681ae342971a0e98d0acc68195b421ada06c6d0a63684a5b42c2da0e52d08e9683b0b42b85a12b2d0b198816ec4197620d9b102eb88335c40d6e214b71074b88565c41ba620eb310ad9a816e541972a0d99502e3a8331d40c6ea10b75070ba8465d41b86a0e33508d96c152b61195b062ad88556c286b62235b0558d846c6c1aa362951b0a98d8a8c6c1953621a9b06c4d8a626c4a5362c29b0a52d88a96c2b0b62a85b12a2d8b118c14ec61176305ab186558c266c61a36305571846b8c1a9c6294e30a9718a8b8c1754619aa306b518a5a8c3a5462b2a309d3186a98c2acc62a6630ea318ad1ac14e561172b05a958654ac266561a32b054758463ac189d6214eb0a175888bac17156198ab06355885aac38556232ab09c3586a1ac28cd62266b0e23588d1b014dd8116ec05a760653b0265d81a2ec05b56065ab0365581366c0d33606d168872b45895a223ad181d68b82b46315a21d8d162c688ae346871a2e88d1ac468895b460ada22c6d1a2368ca1b46c0da2e50d18e868bb0346b81a32b0d1b188886ec4587622d8b110eb88b15c4456e234371174388d61c45ba222eb111ad8a886e545872a2d89510e3a8b11d4446ea303751703a8c61d45b82a2e31518d86c852b65095b222ad98156ca82b66215b2158d942c6c8aa366851b2a88d9a846c8953660a9b22c4d9a226cca1366c09b2a50d98a86cab0366a81b32a0d9b108c84ec65076321ab196158ca62c65a16321571942b8c8a9c6684e32a8719a838c8754658aa322b519a1a8cba1466b0a329d1196a88caac466a6232ea119ad0ac84e565072b21a959614aca62565a12b214759423ac889d6604eb2a0759883ac87156588ab22355981aacb8156630ab29c1596a0aca8c566262b2e21598d0b084dd8506ec21a761613b0a61d85a0ec21b56161ab0b61585362c2d31616d06d032b68895b421ada80d6d182b6a115b40d8da22c6d0a636a831b4688daa446d094b6a0a5b42c2daa216d4a0b6ac05b4650da8686d1b036a981b5290dab088d02ec688763419b1a60d8d162c69916340d71a22b8d0a5c6a82e346871aa438d074c698a6342b31aa198d3a0c6ab06345d11a6688d1ac46a96234e911aac8ad02e568872b41995a60cad162569912b40c75a223ad085d6a02eb46075a843ad070d69886b42335a819ad380d6a306b45c15a660ad18c56a162b4e115a8c8b102dd8886ec41976260bb1161d8990ec41b362619b1360d88b62c4cb1626c88d82ac6c8563611b1b40d8d942c6d116360d51b22a8d8a546e82a366851ba428d854c6d0a6362a31ba118daa0c6ea06365511b4688d9a846e94236a911ba88ad82a56c852b61195b40cad94256d112b60c55b222ad88556e02ab66055b842ad850d6d086b62235b811ada80d6e206b65415b460ad98856e142b6a115b888b1829d8c84ec61176340bb1941d8d10ec60b56321ab186558d82ac658563642b184cd8d066c61a363611b1a60d8da06c653163458b196858d942c699163688 25 0x781d46f1b06918c60174571444b120420fc3c0d8300a8270841b0541203006000
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
def net3 : Net := ⟨2821,
nn1 0 1 2 3 355 (nn1 0 1 2 4 347 (nn1 0 1 2 5 283 (nn3 0 1 3 354 (nn1 0 1 3 4 346 (nn1 0 1 3 5 282 (nn1 0 1 4 5 218 (nn3 0 2 3 353 (nn1 0 2 3 4 345 (nn1 0 2 3 5 281 (nn1 0 2 4 5 217 (nn2 0 3 4 337 (nn2 0 3 5 273 (nn1 0 3 4 5 209 (nn3 1 2 3 352 (nn1 1 2 3 4 344 (nn1 1 2 3 5 280 (nn1 1 2 4 5 216 (nn2 1 3 4 336 (nn2 1 3 5 272 (nn1 1 3 4 5 208 (nn2 2 3 4 328 (nn2 2 3 5 264 (nn1 2 3 4 5 200 (nn0 3 4 5 136 (0))))))))))))))))))))))))),
expandN 982 0x26693a5f33317cccc2753217cccc2753209d4c8996a849acca26b326643d198f12a6312c98b31262cc425930a62cc4259308964c2986479e091e782478942977824789429725130a6091e77b3008f3bd246479de92277c4788f44b8952fc8c4be97b2fa5e9189772fa5e9189764625dcbc212edc84bb721245145bb721245145914976ed54228420aa1142110212ecc82a8450844084bb3220425d990f97441482bb197241482bb197042484bb220a415d890520a4162c4b7202b9a5b2e696c4065a2e696c4065a1019692d4793ab1e4eac790fd4fceac790fd4fc3f65a4b31da9e13c0ed4f09e07c8f27503b53c2781f23c9d40f91e4ea07c0f54ec9da590ed1dae96590ed1dae96588f21e52c13b2761d23a474ba395e3b476ba51da3b476cae4ec9d8748e91d2e8c748e91d2e8c748e91d32b4734ac9572b2558e69532b2558e695239a54caa1b0e746c39d1b03893839d1b0389380e29532a06c39994e361cc8dd1b0e646e39a1b036225c4a94c34a52ca494b290694a294b290694a21a528a518c372630dc98c319c991c98c319c990674a27229752e8bf4ba974650c371e2fd2ea5d19430dc78ca186e3c64ca117e2fdc6ca017e2fdc6c9f18630dc70bf17ee345f8bf17f1624f0bb5af2756bc9d17726d6bc9d17726c5dc9b9382b1c38ac70e2b05ba5770e2b05ba5716f26e4d0a74a294453a514a22cc5638414e945288b3158e10598ac7082c857a4f49f264538a7703264538a7703260560ac92e93d278a314628dbfc9614e29dc08a714e29e4aa4f49e28c518a36fe28c518a36fe28c518a38b12504c49392724a49c92922251232461289192309d1312412324613a2624789891c9112248d128251bb48d128251bb48c13026245a44488240480906e92284a0946ec2504a09491291122090120241ba090120241ba0901202424408d90f21a43c8611b21243c8611b21046c8490a1f9b707e6dc1f844a3e6dc1f844a3e113211b623746e1e91ba3710a1f9b507a46e8dc4287e6d42143f36a10920c3d07a6d12083d07a6d12043f07e6d21e83d3680f41e83d4589001d96447f5911fc3b47d5911fc3b47d0ed1f63f0676c419db10670e48c5b10670e48c43947d8f818915a2b0c48ad1586e0ced7c3122b4561b833b5f0dc19daf86d0d48a514c7b0c4189ae47b0c4189ae47a0ce19e3ca294521782f05e6b51e0310626b8188310628ee8a51485e0bc179ad05e0bc179ad05e0bc17a2c4760a71d63ac748eb1d23984f44088027a2044016029c724408802c0538e214e3821e43d1bc2784f6a31bc2784f6a31b8298538da8790f04b09612da7c6c09e13da884f09e13e35a1e43c12c2584b69e12c2584b69e12c2584b89712a350438d31a233a1742f1982184368f1982184368f1950ba1708210420b458c810c21b4708610c21c6342e85c20841082d1420841082d14208410831881f2b68c2ada3083e8beada3083e8be0fa2fc6005ecfc17b3f05e0e908b3f05e0e90883a8bf1781520b4160a905a0b06c0bd9e02a41682c1b02f6780d817b3c06a0c904a098ba0a8153398ba0a8153398b80bc17c5b4128241302604ccde2d02a054ce41502a05516504a0904c0981333704c0981333704c098134588ae06a2b4568ab15a2ac5402c7fcff8163fe7fc0f81a8a67fcff81f0351480d4513fa7f62801602ccb62801602ccb62781a035138fe9fd0240480932b89a0580b32d02c0580b44c3fa7f409012024cac09012024cac0901202512e2544901312223c463ec7da22809012c8a22809012c8a221f63ec01c0380764110c04809644024048098847d8fb00700e01d9000700e01d9000700e01e20c4087e7c0f831b3e07c000801002c698d9f03e0004008016340040080163400400801,
expandN 337 0x46207cada30ab68c20fa2fab68c20fa2f83e8bf37caaab756c5555bab62aa55c1f2ba56ead8aa95707cae8ab83e9bc0fa2f15256aad4a92b556a558aa9556785495aab52ac554aab3c2ac554aab3c2ae55c1f032412824a9be47c8548a91527c654df23e42a4548a93e32ac558ab4dd2aa554aac5b4128241302604ccdca9be47c854ca99539b8548a91527c6548a91528b28250482604c0999b82604c0999b82604c09a2c45703515a2b4558ad1566d9493fe7fca49ff3fe5300d01a9b47fcff94c03406a6c81a035360a32b0560529eebdd292524a4bdc294f75ee949292525ee14c2985326b81a034068c01475a0b40a32b0560518a31467b6529eebdd294528a54d6292524a4bdc292524a498028eb41681475a0b40a394728e600a32b0560518a31467b6518a31467b6518a314689712a2480989111e6a93f554aa8a13d77ae02404809644509ebbd701202404b229a8501eb3d627eaa95513f27e4fdea9427aef5ca114228534c04809012c8804809012aaca03d67ac501eb3d6280500a04d227eaa95513f27e4fdea93f27e4fdea93f27e4fe63c4a9a2004f81f09a04f1e93d20027c0f80010020058d4cf278f49e913c7a4f489e13c279338009f03e0004008016340040080163400400801,
expandN 417 0x18028eb41681475a0b40a394728e600a3ad05a051ca394730051ca394730051ca39472f6605672d0302b396818130251cc018159cb40c098128e600c098128e600c094728e5e4beacf59c5f567ace2fa608c09802fab3d6717d304604c017d304604c018230251e77a3746e1e91ba372fc5f4bebfb0f48dd1b97e2fa5f5fd97e2fa5f5fd9823046064187a0f4da24107a0f4da0bf17e2fd3b8be97d2fada43d07a6d01e83d07a8b12003b2c88feb223f8768fab223f8768fa1da3eced2e4b2564172592b20b91740ecb3164ac82e45d03b2cc2e81da760768f85bd63ac72deb1d639732e45c9af96f58eb1cb99722e4d7cb99722e4d7cba1740ec1a914a292e0fddfb96f2de5bdfb1707eefdcb796f2defd8b99732e73acb91722e51e514a290bc1782f35a2e0fddfb9702e05c27516f2de5bdfb16f2de5be3ba294521782f05e6b41782f05e6b41782f05e8b11d829c758eb1d23ac749d2599102202cc881101690a614e742204405a4298539ce14c29ce62c6b09611677e0fc0b31662ccfbcb3bf07e0598b31667de5a4b49699ca14c298533425916fadf2c6b09611632c658df71677e0fc0b39672cf390b31662ccfbcb31662cc684b22df5be5916fadf2c8590b21a12c6b09611632c658df71632c658df71632c658e25c4a8d410e34c689c65715e2bc2befa9f504308610da395f7d4fa821843086d1e7115d7d2fa4ae2bc578570ae15c7d057df53ea2be57cafce108610c21b4708610c21abd2bafa5f495d7d2fa4ae95d2bb380ae2bc578570ae15c7d0570ae15c7d0570ae15c,
expandN 434 0xd41ac5c8b90d62e45c86b0d61ac81c6b1722e43586b0d640e3586b0d640e3586b0d61a5352b85721a95c2b90d49a9359038d4ae15c86a4d49ac81c6a4d49ac81c6a4d61ac1a8361712e11b0b89708d83546a6070d85c4b846c1aa3530386c1aa353038d51a93593f46c39994e361cc8dd1b0e64d51aa352e686c0d88b13f0b22df5be5916fadf2c8590b21a12c8b7d6f9642c8590d09642c8590d09642c8590ce1a25bab7cd12dd5be688d11643426896eadf344688b21a1344688b21a1344590b219a33cb796e99e5bcb74cf1a3344684cf2de5ba678d19a2342678d19a234268cd11649f69752e8bf4ba974cf99e33d0285fa5d4ba67ccf19e81467ccf19e81468cd19a29422fc5fb8d9402fc5fb8d33e67ccfcfa33c678cf38e17e2fdc68bf17e2fe2c49e176b5e4ead793a2ee4dad793a2ee4d8bb9373e4c9ad85ae64d6c2d73266545dadb5b0b5cc9995176b6cca8bb9f02ee4d1905acb58c82d65ac650c99937086416b2d632864cc9b8432864cc9b8432a6545d8af49e93cc8c0680c640c819080a64603406320640c8405328650ca4f732664cc9c9749e93c518a3146dfcc8c0680c644c89919ec640c819080a640c819092a93d278a314628dbf8a314628dbf8a314628e2c49413124e49c9292724a7a98748c918c3a4648c6284c0989e89192318a130262798981313c8c22d15a2621ffbff30e61cc3bfe310ffdff98730e61dff18a31462a78898130260e01855dcbb8c22d15a2610c21847fa621ffbff310620c44f030e61cc3bfe30e61cc39c030abb9771855dcbb8c298530b05cc22d15a2610c21847fa610c21847fa610c2184,
expandN 396 0x39c7417b2f63a0bd97b1d03a0740f01d05ecbd8e81d03a0780e81d03a0780e81d03a04e09d2f95ec4e97caf62744e8e81e0274be57b13a274740f013a274740f013a3a0742652a126a781509353c04d4f01343a141e25c4aa0c72d79af3396bcd799cb39672e0d1cb5e6bcce59cb397068e59cb397068e59cb396710e42f05e6721782f3390720e5c1a390bc1799c839072e0d1c839072e0d1c839672c8d11e5e2bc08f2f15e0478e49c883447978af023c724e441a23c724e441a392720e5d0523cef66011e77a48c8f3bd392724e43be23c47a2c50430abb9771855dcbb8c298530b05cc2aee5dc614c298582e614c298582e614c2985376705762ee382bb1771c13826160b9c15d8bb8e09c130b05ce09c130b05ce098530a6e4deaed5d86f576aec37a708e0c1737abb5761bd3847060b9bd3847060b9c238261681a845084154228437c6f4dec1520aa11421be37a6f60a9be37a6f60a9c23847065d10520aec65c90520aec4df1be37d408de9bd37aec882905762414829058b12dc80ae696cb9a5b101968b9a5b1019684065a501364b9d731b25ceb98d91b4202ba973ae63646d080aea368406801019666bd72ae535eb95729b33646c9d41af5cab94d99b2364ea0d99b2364ea0da1b42023d53b276361046089af35e6be081b0823044d79af35f040d99b33673fcd91b23652c13b2761d23a474ba3361046089b03606c27f1af35e6be081af35e6be572764ec3a4748e97463a4748e97463a4748e9,
25,
0x163adc6ec55a8d36ac3598cb66a31168d82b1186c54220d0a44219088,
0x61544a0000005d44090000000003460000000000030000000000000000000000000000000000000000000000000000000000000000005933c80000000003050000000000020000000000000000000000000000000000000000000000000000000000000000000123870000000002c4000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
expandN 26 0x284c228450860fc228450860fc228450961242384307e1142284b09211c2584908e10d08,
expandN 176 0xa1346a8bd193b9462889d83c1444ec1e03b0780edc213b676e8ad173b0c3687d113b0782889d83c07728b30f620c3cee1db3c0c41879dc3b6780edc213b676cedb0d3b74568a30d3b743687d113b0782889dca1b43987b1061e770ed9e0620c3cedd133b676cf05113b676e869dba1b43e889db3b676cf031086542e8730f620c3ced9db3b6780edc213b6c3d879db3b676d869db3b6c34edd1261ac3d879db3b7434edd0da1f444ee50d61ec3cedd0ba1cc3d8830f3b742d87b0fa2076cedd0d61f0c8edd0d3b743687b1086542e15d0ba1cc3cedc253b6c3e191dba1ac3e191dba1a76e86d0c8650ae85c2ba1742a10d08,
lutN⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem good3 : cards3.valid 3 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem rises3 : cards3.sorted = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem lookup3 : (List.range cards3.n).map cards3.desc = cards3.bands.flatten.map Prod.fst := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem enum3 : (List.range net3.n).map net3.get = cards3.expand := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okCells3 : net3.checkCells = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okMasks3 : net3.checkMasks = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okColors3 : net3.checkColors = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okLike3 : net3.checkLike = true := by decide +kernel
def seqfives3 : Nat := 0x27c13d69df49ca4d93e09eb4efa44d1fe9eb4efa4851fe86d4f827ad22691043627c13d69df489a1693e09eb4efa3fd0b49f04f5a44d1fe85a4f8277d2268ff42d27ad3be91347fa1693e09eb4efa44d0909f04f5a77d1fe8484f827ad2268ff42427c13be91347fa1213d69df489a3fd0909f04f5a77d0b48484f827ad22685a42427c13be91342d21213d69df489a1690909f04f5a3fd0b48484f8277d1fe85a42427ad3be8ff42d21213e091347fa1690909eb489a3fd0b48484efa44d1fe85a42427c13d69df47c20a53e09eb4ef9ef8f549f048e24410d86874f5a77d2428ff34327ad3be9214369a193d69df47fa1b4d0c9eb490a3fd0da6864efa4851fe86d34327e124286d4331a193f891044621b0d049fe446a1b90a26824f827ad22691032aa7c13d691343619553e09eb48821b0caa9f0489a4410d86554f5a44d22086c32aa7f122088c43619553d69214881a18caa8e44061f74d0c6554fe244111868232aa85d11a86e34119553f89104361a08caa9fc44621b0d0465548822310d868232aa77d24291c436994d3e09df48e1a1cca6a114469a08cbc6494852230d0465e324a7e124286d43319213e6882435a18cc909f8490a1b4d0c6484fc24850cc68632427e10da866343192124286d4331a18c90a28435a18cd0c64848c2198d0264c324287d0c668132619213da903446a1b8c789ea48a21ad0c663a4f827ad3be91331b27c13d69df47f98d93e09eb489a3fcc6c9f04efa44d1fe6364f5a77d2268ff31b27c13d69df42d18d93e09eb489a168c6c9f04efa44d0b46364f5a77d22685a31b27c13d68ff42d18d93e09df47fa168c6c9eb4efa3fd0b46364f8244d1fe85a31b27ad2268ff42d18d93be91347fa168c6c9f04f5a77d0906364f827ad22684831b27c13be91342418d93d69df489a120c6c9f04f5a3fd0906364f8277d1fe84831b27ad3be8ff42418d93e091347fa120c6c9eb489a3fd0906364efa44d1fe84831b27c13d685a42418d93e09df42d2120c6c9eb4efa1690906364f8244d0b484831b27ad22685a42418d93be91342d2120c6c9f047fa1690906364f5a3fd0b484831b277d1fe85a42418d92268ff42d2120c6c9f6489a1210886364f8277cfea7cf31b23a51b07f63e618d93e09eb4efa44cc669f04f5a77d1fe6334f827ad2268ff319a7c13be91347f98cd3d69df489a3fcc669f04f5a77d0b46334f827ad22685a319a7c13be91342d18cd3d69df489a168c669f04f5a3fd0b46334f8277d1fe85a319a7ad3be8ff42d18cd3e091347fa168c669eb489a3fd0b46334efa44d1fe85a319a7f51fe87e42d18cd3e09eb4efa120c669f04f5a44d0906334f8277d226848319a7ad3be91342418cd3e09eb47fa120c669f04efa3fd0906334f5a77d1fe848319a7c12268ff42418cd3d691347fa120c669df489a3fd0906334f827ad0b4848319a7c13be85a42418cd3d69df42d2120c669f0489a1690906334f5a44d0b4848319a77d22685a42418cd3e08ff42d2120c669eb47fa1690906334efa3fd0b4848319a44d1fe85a42418cd3e09df3fa9f3cc668e946c1fd8f986334f827ad3be636319a7c13d691331b18cd3e09df48998d8c669eb4efa44cc6c6334f827ad1fe636319a7c13be8ff31b18cd3d69df47f98d8c669f0489a3fcc6c6334f5a44d1fe636319a77d2268ff31b18cd1d28e446c18d8c669f04f5a168c6c6334f8277d0b4636319a7ad3be85a31b18cd3e091342d18d8c669eb489a168c6c6334efa44d0b4636319a7c11fe85a31b18cd3d68ff42d18d8c669df47fa168c6c633489a3fd0b4636319a7c13d684831b18cd3e09df42418d8c669eb4efa120c6c6334f8244d090636319a7ad22684831b18cd3be91342418d8c669f047fa120c6c6334f5a3fd090636319a77d1fe84831b18cd2268ff42418d8c669f042d2120c6c6334f5a169090636319a77d0b484831b18cd22685a42418d8c668ff42d2120c6c6334f5a77cfec636319a3a51b07f631b18cd3e09df3fa98d8c668e446c1fd4c6c6334f8277cf9e636319a3a51c87cf31b18cd3e07f53e798d8c669df3fa9f3cc6c6334721fd4f9e636319a7c13d67cc31b18cd1d28d83e618d8c669eb3fb1f30c6c6334749fd8f98636319a360fec7cc31b18cd1b07e63e618d8c668e93fb1eb8c6c6334f827ad3be84830827c13be7f53e798411d28d83fb1f30c209f04f5a77d0b45fc4f8277cfea7cf2fe23a51b07f63e617f13e09eb4ef9840bf88e94722360c205fc4f5a77cfec6102fe23a51b07f630817f13e09df3fa9840bf88e446c1fd4c205fc4f8277cf9e6102fe23a51c87cf30817f13e07f53e79840bf89df3fa9f3cc205fc4721fd4f9e6102fe27c13d67cc30817f11d28d83e61840bf89eb3fb1f30c205fc4749fd8f986102fe2360fec7cc30817f11947e63d89eb4bee8dd3f39f0cf5c5f64f827ad3be7be2faa7c13d69df3d517d53e09eb3df1ea8bea9f04ef9ef8f545f54f5a77cf7c7aa2faa36d18e7be3d517d51b08093e617f0afe9eb4ef9878bf856a4ef9f3cc3c5fc2b52390f9e61e2fe15a93e09eb3081834ad29f03fa9840c1a5694721fd4c2060d2b4a7d4ffa60d2c015a53e09eb4efa3fcaae9f04ef9fd4f9e5574f827ad3be6102aba7ad3be7f6308155d3e09df3fa9840aae9f04ef9f3cc20557474a390f9e6102aba7c0fea7cf308155d3be7f53e79840aae8e43fa9f3cc205574749fd8f5c6102aba7c13d69df2fe155d3d69df3fb17f0aae9f04ef9fd4bf85574f8277cf9e5fc2aba3a51c87cf2fe155d3e07f53e797f0aae9df3fa9f3cbf85574721fd4f9e5fc2aba7c13d66102fe155d3e09df30817f0aae9eb4ef9840bf8557474a390c205fc2aba7acfec6102fe155d3be7f630817f0aae8e93fb1840bf85574f81fd4c205fc2aba77cfea6102fe155d1c87f530817f0aae9f03e79840bf85574ef9f3cc205fc2aba3a4f9e6102fe155d1c87cf30817f0aae7f53e79840bf85573fa9f3cbb25c82aba7f4f9e5fc2bd955d1d27f63ef1840a9c9f94001878ad454c4f827ad3be9132a2a7c13be7f53e795153e09eb4ef9840a8a9f04ef9fd4c205454722360fea6102a2a7c13be7cf30815153e07f53e79840a8a9df3fa9f3cc205454721fd4f9e6102a2a7c13d67cc30815153e09eb4ef97f0a8a9f04ef9fd4bf85454722360fea5fc2a2a7c13be7cf2fe15153e07f53e797f0a8a9df3fa9f3cbf85454721fd4f9e5fc2a2a7c13d67cc2fe15151b07e63e617f0a8a9f04f59840bf85454f8277cc205fc2a2a7ad3be6102fe15151c88d830817f0a8a9f03fa9840bf85454ef9fd4c205fc2a2a390fea6102fe15151b07f530817f0a8a9f03e79840bf85454ef9f3cc205fc2a2a390f9e6102fe1514fea7cf30817f0a8a9f03e61840bf85454f59f30c205fc2a2a360f986102fe1514fea7cf2ec9720a8a9f43e617f0af45454f827ad3be5572a2a7c13be7f52ab95153e09df3e7955ca8a9f03fa9f3caae5454ef9fd4f9e5572a2a390fea7cf2ab95153e09eb308155ca8a9f04ef9840aae5454f5a77cc205572a2a7c0fea6102ab95153be7f5308155ca8a8e43fa9840aae5454f81f3cc205572a2a77cf9e6102ab95151c87cf308155ca8a7f53e79840aae5454f827acbf85572a2a7c13be5fc2ab95153d69df2fe155ca8a9f03fa97f0aae5454ef9fd4bf85572a2a390fea5fc2ab95153e07cf2fe155ca8a9df3e797f0aae5454721f3cbf85572a29fd4f9e5fc2ab95153e06102fe155ca8a9eb30817f0aae5454ef9840bf85572a2a390c205fc2ab9514fea6102fe155ca8a7cf30817f0aae5453fa9f3cbb25572a29fd4f9e5c82ab9514fea5d92e4155ca8a7cf2ec9720aae5454fd9fd8c205572a127d8fea6102a295051ba7e73e19eb8a5e8dc4659f9cf5a52f46e9f9cf865f6297a374fce7ae2fb14bd1ba7c33d717d8a5e7e73e19eb8bec52f46e232cfce7ad2962328fcc7b13d694b11947e63d897dca588ca3f31eb4bee52c4651ec4f5a5f72961f98f627ad2fb94b11b88cb3f394bca588dc4659eb4a5e52c46e1f9cf5a52f296232cfce7ad29794b0ebe7403919708a5075439e9cd4b805274f827ad3be7be29327c13d69df3d514993e09eb3df1ea8a4c9f04ef9ef8f545264f5a77cf7c7aa29327c13d69df2fa94993e09eb3df17d4a4c9f04ef9ef8bea5264f5a77cf7c5f529327c13d67aa2fa94993e09df3d517d4a4c9eb4ef9ea8bea5264f81ef8f545f529327acf7c7aa2fa94993be7be3d517d4a4c7753a31764b904e43b49d00bb44e42601d78e705d82e212ececc73d2e3938c95c7693a017689c84ab3b49d00bb44c02559da4e804e426012aced25da27213009567402ed13909804ab3ba9d18bb25c82551dd4e8c5d927212a8eea7462e413909547752ec97209c84aa3a31764b904e42551d98e7a5c727192a8ecc73d2e392b895476639e938c95c4aa3b3171c9c64ae2551cf4b8e4e325712a8ebc7382ec171094e9f04f5a77c9764a73af1ce0bb04bb2539d78e705c425d929cebc5d82e212ec94e7382ec17109764a73aa9c84b8249824a9d40e587172df124ce9e71a38b16fc92475f3a01c8cb8448f3aa1cf4e6a5c0247a398fba6001c70dbd1c88d830f17f06dc9eb3e61878bf836e46c1f30c3c5fc1b723911b05092550db8e8c5c828492a86dc6f72e4142495436e474a390c2060d1b6a7acfec6103068db51d27f630818346da8e947213909b436d3ba97649c84da1b69bd4bb24e426d0db4f185e326d0e346da8ee3fd183470836d3b197549923831b61e20bc05091b70d9cef45d32688e0c6c88e340618446d8364474a360fec7cc1ada3a51c88d83080d6d1d28d83fb18406b68e446c1fd4c2035b4f827acf986101ada3a51b07cc3080d6d3d67f63e618406b68e93fb1f30c2035b46c1fd8f986101ad9dd4ed27473080d6d1d28e446c17f06b68e946c1fd8bf835b4722360fea5fc1ada7c13d67cc2fe0d6d1d28d83e617f06b69eb3fb1f30bf835b4749fd8f985fc1ada360fec7cc2fe0d6cee47663a317f06b69f04f59840bf835b474a390c205fc1ada3a51b06102fe0d6d1c88d830817f06b69eb3fb1840bf835b4749fd8c205fc1ada360fec6102fe0d6d3e07f530817f06b68e43fa9840bf835b46c1fd4c205fc1ada7c0f986102fe0d6d3d67cc30817f06b68e93e61840bf835b46c1f30c205fc1ad9fd8f986102fe0d6cfec7cc2ec97206b67753a31764b9035b3ba9d18bb24e41ad9dd4e8c5c82720d6ceea5d92e413906b67462ec97209c835b3b31cf4b8e4e31ad9d98e7a5c72570d6cecc73d27192b86b67662e3938c95c35b39e971c9c64ae1ad9dc8e8e4e32558d6ceea7462ec92a86b67753a3172095435b3ba9764b904aa1ad9d18bb25c82550d6cdee5d92e412a86b676639e971c95435b3ba9d189c84aa1ad9dd4bb24e42550d6ce8c5d927212a86b67752e4139095435b3a317209c84aa1ad9764b904e42550d6cecc73d27192a86b67662e3938c95435b39e971c9c64aa1ad9d98e7a4ae2550d6cecc5c725712a86b673d2e392b895435b3b3138c95c4aa1ad9cf49c64ae2550d6cb8e4e325712a86b67653a217189d035a3b79d8cbaa4c91ac9e44bd04d41c70d48ed45e62798dbc6a48f240098786dc3503b51d2cbcc4f31a59de0ed85db25b8d291d28d83fb1f306928e94722360c203494f5a77cfec6101a4a3a51b07f63080d251d28e43e798406928e946c1f30c203494f59fd8f986101a4a3a4fec7cc3080d251b07f63e618406927753b49d1cc20349474a3911b05fc1a4a7ad3be7f62fe0d251d28d83fb17f06928e94721f3cbf8349474a360f985fc1a4a7acfec7cc2fe0d251d27f63e617f06928d83fb1f30bf83493b91d98e8c5fc1a4a7ad3be6102fe0d251d28e430817f06928e946c1840bf83494722360c205fc1a4a7acfec6102fe0d253be7f630817f06928e93fb1840bf834946c1fd8c205fc1a4a77cf9e6102fe0d251d27cf30817f06928e43e79840bf83494f59f30c205fc1a4a3a4f986102fe0d251b07cc30817f06927f63e61840bf83493fb1f30bb25c81a49dd4e8c5d92e40d24ed27402ed13906927753a317649c83493ba9d18b904e41a49dd4bb25c82720d24e8c5d92e413906926f52ec97209c83493b49d00bb44c01a49da4e804e42600d24ed25da27213006927402ed13909803493b49d00bb44ab1a49da4e804e42558d24ed25da27212ac6927402ed13909563493b91d1c9c64ab1a49da4e804c02558d24ed25da26012ac6927402ed13009563493b493909804ab1a49d009c84c02558d24bb44e426012ac6927753a317649543493ba9d18b904aa1a49dd4bb25c82550d24e8c5d92e412a86927753a313909543493ba97649c84aa1a49d18bb24e42550d24eea5c827212a86927462e413909543492ec97209c84aa1a4a3a51c88d81ad8d251d28d83fb0d6c6928e946c1f306b63494f59fd8f9835b1a4a3a4fec7cc1ad8d251b07f63e60d6c6927753b49d1c6b63493b91d98e8c35b1a4a3a51c86101ad8d251d28d83080d6c6928e446c18406b63494f59fd8c2035b1a4a3a4fec6101ad8d251b07f63080d6c6929eb3e618406b63494749f30c2035b1a4a360f986101ad8d24fec7cc3080d6c6927753b498406b63493ba9d1cc2035b1a49da4e8e6101ad8d251d28e42fe0d6c6928e946c17f06b63494722360bf835b1a4a7acfec5fc1ad8d251d27f62fe0d6c6928d83fb17f06b63494f59f30bf835b1a4a3a4f985fc1ad8d251b07cc2fe0d6c6927f63e617f06b63493b91d98bf835b1a49dc8e8c5fc1ad8d24ecc7462fe0d6c6929eb30817f06b63494749840bf835b1a4a390c205fc1ad8d251b06102fe0d6c6927f630817f06b63493e61840bf835b1a49fd8f985d91ad8d24eea7462ec8d6c6927f63e617206b63493ba9d18b9035b1a49fd8bb25c81ad8d24f985d92e40d6c6927752ec97206b63493a31764b9035b1a4a3a51c84e41ad8d24eea7692720d6c6927753a313906b63493ba97649c835b1a49d18bb24e41ad8d24dd05d92720d6c6927752e413906b63493a317209c835b1a49764b904e41ad8d24ee47662718d6c6927723a3938c6b63493b91d1c95635b1a49da4e8e4ab1ad8d251d24e42558d6c69276927212ac6b63493b9138c95635b1a49d1c9c64ab1ad8d251c88d82550d6c6927753a312a86b63493b31d1895435b1a49dd4bb24aa1ad8d24e8c5d92550d6c6927752e412a86b63493a3172095435b1a49b98b904aa1ad8d24bb25c82550d6c6928e427212a86b63493ba939095435b1a49d189c84aa1ad8d24bb24e42550d6c6925c827212a86b634946c138c95435b1a49d989c64aa1ad8d24dce45320f8d6c69275f3a01c8c980340474a31cfec61019f9dd4e2c5d92720cfd1b68d83e617f067c7503a3172095433e3aa1cf4e6a4ae19ea7c13d69df3d50cf13e09eb4ef92ec6789f04f5a77cf7c33b4f827ad3be4a719d9d78e7c5c224a8cb0dda6e82e1125465873f39c170093032b3731b68b80498195a3a51c88d82fa8ca8ee47663a3124c6547753b49d1c92432a3ba9d18bc22f61681bb4dd044d2100b10ebe7352ec171057e6e636d11448262b23af9cd4bb05c4155a3a51c88d815f8aacebe7472ec0afc55675f39a976057e2ab3b91cd4b882bf1559d7ce6a5c415f8aacebe5d82e20afc5567352ec171057e2ab1eb895447c2360c11dd4e8c5d92e40568dda6e822690802b46e636d114482615a1ee8f3845a21b0ad0f304aa2170c105347d426012088902943df12888902be14a3ba9d18bb25c80a31bb4dd044d2100518dcc6da228904c28c3dd1e708b44361463bc1db0bb615a0a31dd4e8c5d90ad0518eea7462e4056828c7752ec97202b41463a31764b9015a0a31d94e885c60ad0518dcc6da228856828c6ed37411342b41463769ba084015a0a31bb489a4200ad0518dd044d210056828c6e636d104c2b4146373114482615a0a31b688a24130ad0518dda6e8116856828c3dd1e708b42b41463731b6843615a0a30f7479c21b0ad05187ba22d10d856828c3ce116886c2b4146
def fives3 : List (List Nat) := nseq 0 5 707 seqfives3
def seqsixes3 : Nat := 0x13e09eb4efa44d1fe85a4f827ad3be91347fa1213e09eb4efa44d0b48484f827ad3be8ff42d21213e09eb489a3fd0b48484f8277d2268ff42d21213d69df489a3fd0b48484f5a77d2428ff4369a193e09eb489a4410d86554fe244111886c34119553f0921436a198d0c6484f827ad3be91347f98d93e09eb4efa44d0b46364f827ad3be8ff42d18d93e09eb489a3fd0b46364f8277d2268ff42d18d93d69df489a3fd0b46364f827ad3be91342418d93e09eb4efa3fd0906364f827ad2268ff42418d93e09df489a3fd0906364f5a77d2268ff42418d93e09eb4efa1690906364f827ad22685a42418d93e09df489a1690906364f5a77d22685a42418d93e09eb47fa1690906364f8277d1fe85a42418d93d69df47fa1690906364f8244d1fe85a42418d93d691347fa1690906364efa44d1fe85a42418d93e09eb4efa44d1fe6334f827ad3be91342d18cd3e09eb4efa3fd0b46334f827ad2268ff42d18cd3e09df489a3fd0b46334f5a77d2268ff42d18cd3e09eb4efa44d0906334f827ad3be8ff42418cd3e09eb489a3fd0906334f8277d2268ff42418cd3d69df489a3fd0906334f827ad3be85a42418cd3e09eb489a1690906334f8277d22685a42418cd3d69df489a1690906334f827ad1fe85a42418cd3e09df47fa1690906334f5a77d1fe85a42418cd3e091347fa1690906334f5a44d1fe85a42418cd3be91347fa1690906334f827ad3be91331b18cd3e09eb4efa3fcc6c6334f827ad2268ff31b18cd3e09df489a3fcc6c6334f5a77d2268ff31b18cd3e09eb4efa168c6c6334f827ad22685a31b18cd3e09df489a168c6c6334f5a77d22685a31b18cd3e09eb47fa168c6c6334f8277d1fe85a31b18cd3d69df47fa168c6c6334f8244d1fe85a31b18cd3d691347fa168c6c6334efa44d1fe85a31b18cd3e09eb4efa120c6c6334f827ad22684831b18cd3e09df489a120c6c6334f5a77d22684831b18cd3e09eb47fa120c6c6334f8277d1fe84831b18cd3d69df47fa120c6c6334f8244d1fe84831b18cd3d691347fa120c6c6334efa44d1fe84831b18cd3e09eb42d2120c6c6334f8277d0b484831b18cd3d69df42d2120c6c6334f8244d0b484831b18cd3d691342d2120c6c6334efa44d0b484831b18cd3e08ff42d2120c6c6334f5a3fd0b484831b18cd3be8ff42d2120c6c633489a3fd0b484831b18cd3e09df3fa9f3cc6c633474a360fec7cc31b18cd3e09df3fa9f3cc205fc474a360fec7cc30817f13e09eb4ef9ef8f545f54f8277cfea7cf308155d3e09df3fa9f3cbf85574f827ad3be6102fe155d3d69df3fb1840bf85574f8277cfea6102fe155d3e09df3e79840bf8557474a390f9e6102fe155d3e07f53e79840bf85574ef9fd4f9e6102fe155d1c87f53e79840bf85574f8277cfea7cf30815153e09df3fa9f3cbf85454f827ad3be6102fe15153e09df3fa9840bf85454722360fea6102fe15153e09df3e79840bf85454f81fd4f9e6102fe15153be7f53e79840bf85454721fd4f9e6102fe15153e09eb3e61840bf85454f8277cfea7cf2ab95153e09eb4ef9840aae5454f8277cfea6102ab95153e09df3e79840aae5454f81fd4f9e6102ab95153be7f53e79840aae5454721fd4f9e6102ab95153e09eb4ef97f0aae5454f8277cfea5fc2ab95153e09df3e797f0aae5454f81fd4f9e5fc2ab95153be7f53e797f0aae5454721fd4f9e5fc2ab95153e09eb30817f0aae5454f8277cc205fc2ab95153d69df30817f0aae5454f81fd4c205fc2ab95153be7f530817f0aae5454721fd4c205fc2ab95153e07cf30817f0aae5454ef9f3cc205fc2ab95151c87cf30817f0aae5453fa9f3cc205fc2ab9514fea7cf2ec9720aae54546e9f9cf867ae2fb14bd1947e63d89eb4bee52c46e232cfce7ad29794b13e09eb4ef9ef8f545264f827ad3be7be2fa94993e09eb4ef9ea8bea5264f827acf7c7aa2fa94993e09df3df1ea8bea5264f5a77cf7c7aa2fa9498ed27402ed13909804ab3ba9d18bb25c827212a8ecc73d2e3938c95c4aa3af1ce0bb05c425d929d1d28d83fb1f30c2035b474a360fec7cc2fe0d6d1d28e446c1840bf835b474a360fec6102fe0d6d1c88d83fa9840bf835b4f827acf986102fe0d6d1d28d83e61840bf835b4f59fd8f986102fe0d6d1d27f63e61840bf835b46c1fd8f986102fe0d6ceea7462ec97209c835b3b31cf4b8e4e32570d6ceea7462ec972095435b3ba9d18bb24e42550d6ceea7462e4139095435b3ba9764b904e42550d6ce8c5d92e4139095435b3b31cf4b8e4e32550d6cecc73d2e392b895435b3b31cf49c64ae2550d6cecc5c727192b895435b39e971c9c64ae2550d6d1d28d83fb1f30c20349474a360fec7cc2fe0d251d28e446c1840bf83494f5a77cfec6102fe0d251d28d83fb1840bf8349474a390f9e6102fe0d251d28d83e61840bf83494f59fd8f986102fe0d251d27f63e61840bf834946c1fd8f986102fe0d24eea7462ec97209c83493b49d00bb44e42600d24ed27402ed13909563493b49d00bb44c02558d24ed274027213009563493b497689c84c02558d24e805da27213009563493ba9d18bb25c82550d24eea7462ec93909543493ba9d18b904e42550d24eea5d92e413909543493a31764b904e42550d251d28d83fb1f306b6349474a3911b06101ad8d251d28d83fb18406b6349474a360f986101ad8d253d67f63e618406b63494749fd8f986101ad8d251b07f63e618406b63493ba9da4e8e6101ad8d251d28e446c17f06b6349474a360fec5fc1ad8d251d28d83e617f06b63494f59fd8f985fc1ad8d251d27f63e617f06b634946c1fd8f985fc1ad8d24ee47663a317f06b6349474a390c205fc1ad8d251d28d830817f06b63494722360c205fc1ad8d253d67f630817f06b63494749fd8c205fc1ad8d251b07f630817f06b63494f59f30c205fc1ad8d251d27cc30817f06b634946c1f30c205fc1ad8d24fec7cc30817f06b63493fb1f30bb25c81ad8d24eea7462ec97206b63493ba9d18bb24e41ad8d24eea7462e413906b63493ba9764b904e41ad8d24e8c5d92e413906b63493b91d1c9c64ab1ad8d24eea7462ec92a86b63493ba9d18b904aa1ad8d24eea5d92e412a86b63493a31764b904aa1ad8d24eea74627212a86b63493ba97649c84aa1ad8d24e8c5d927212a86b63493ba97209c84aa1ad8d24e8c5c827212a86b63492ec97209c84aa1ad8d24ebe7352ec171057e2ab3ba9d18bb25c80ad0518dda6e822690802b41463731b688a24130ad05187ba3ce116886c2b4146
def sixes3 : List (List Nat) := nseq 0 6 241 seqsixes3
def v3_0 := nseq 0 5 287 seqfives3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_3_0 : net3.part 0 876 = v3_0 := by apply Net.fastBack; decide +kernel
def v3_1 := nseq 1435 5 358 seqfives3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_3_1 : net3.part 876 720 = v3_1 := by apply Net.fastBack; decide +kernel
def v3_2 := nseq 3225 5 62 seqfives3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_3_2 : net3.part 1596 1225 = v3_2 := by apply Net.fastBack; decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem all5_3 : net3.five = fives3 := by
  rw [Net.part_def]
  exact Eq.trans (Net.bind five_3_0 (Net.bind five_3_1 (five_3_2))) (show v3_0 ++ (v3_1 ++ (v3_2)) = fives3 by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem all6_3 : net3.many fives3 = sixes3 := by decide +kernel
def l3chunk35p6 : List Nat := (nseq 0 6 65 seqsixes3).map net3.packed
def l3chunk36p6 : List Nat := (nseq 390 6 100 seqsixes3).map net3.packed
def l3chunk37p6 : List Nat := (nseq 990 6 76 seqsixes3).map net3.packed
def layer3 : List Nat := [l3chunk35p6,l3chunk36p6,l3chunk37p6].flatten
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem matches3 : sixes3.map net3.packed = layer3 := by
  have hsplit : sixes3 = [nseq 0 6 65 seqsixes3,nseq 390 6 100 seqsixes3,nseq 990 6 76 seqsixes3].flatten := by decide +kernel
  rw [hsplit, Net.fl6 net3]
  simp only [layer3, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem verified3 : Certified 3 cards3 net3 fives3 sixes3 layer3 :=
  ⟨good3, lookup3, rises3, enum3, ⟨okCells3,okMasks3,okColors3,okLike3⟩, all5_3, all6_3, matches3⟩
def cards4 : Cards := ncard 480 0x44392a223951123a8872c44476221d91115c88895c4458e2224ad112c688b2364292b222959122ac852c6445632159191548c89546458a3224a9912c4c8b2284272c21a9610a3b0889d8438ac22356109d9086ac842ae422a7210ea908ad484295c222ae10ac708aa3844a9c22c4e10e55088ea843b1422b8a112b508b1aa4272521a9290a394889ca438a52235290a47488a3a4489d21c8a911c54891a68192b42195a121ad032c68436340d91a14c8d094c685863424a5a12c2d0b2188172c419962063b1085d88386c42336205d91066c881ae44297220e9910acc88195c421ae206c710a63884a5c42c2e20e53108e9883b0c42b86212b310b19a8172541992a06395085ca8386542332a064750863a8485d41c86a11c3509198c152c611963062b188558c286c62236305591846c8c1aa46295230a9918a8c8c1954621aa306c518a628c4a5462c2a30a53188a98c2b0c62a86312a318b11ac152561192b062958854ac286562232b064558862ac485561486b1143589119014ec81176405ab2065590266c81a36405572046b901a9c8294e40a9720a8b901754819aa406b520a5a903a5482b2a409d3206a9902acc82a6640ea320ad1b014e581172c05a960654b0266581a32c054760463b0189d8214ec0a176088bb017158198ac06356085ab038558232ac09c3606a1b028cd82266c0e23608d168892b46095a320ad112c68c16344591a3448d194468d823464a1a32c0d1b2088872c458962223b1181d88b82c46316221d91162c888ae44687222e8911ac488895c460ae222c711a2388ca1c46c0e22e51118e888bb0446b82232b111b18a8872545892a22395181ca8b82546312a224751823a8c81d45c82a31c1519188c852c650963222b198158ca82c66216321591942c8c8aa46685232a8919a848c8954660aa322c519a228cca1466c0a32a51198a88cab0466a82332a119b10ac852565092b222959814aca82566212b224559822acc81565482b3141599109084ec85076421ab2161590a62c85a16421572142b908a9c8684e42a8721a83908754858aa422b521a1a90ba1486b0a429d1216a890aac486a6242ea121ad0b084e585072c21a961614b0a62585a12c214761423b0889d8604ec2a0761883b087158588ac22356181ab0b8158630ac29c1616a0b0a8c586262c2e21618d08d032c688963421b1a80d8d182c6a116340d91a22c8d0a646a832346891aa448d094c6a0a6342c31aa218d4a0c6ac06346511a8688d1b046a982352911ab08ad032568892b42195a80cad18256a112b42435a821ad480d68c82b50c15a9089102ec888764419b2260d91162c89916440d72222b910a5c8a82e4468722a4391074c898a6442b322a19913a0c8ab06445d122668911ac48a96244e9122ac8b102e588872c41996260cb1162589912c40c762223b1085d8a02ec460762843b1070d89886c423362819b1380d8a306c45c162660b118c58a162c4e11628c89182ac8c8564611b2340d91942c8d116460d52322a918a548e82a4668523a4291854c8d0a6462a323a1191aa0c8ea064655123468919a848e94246a9123a88b182a58c852c61196340cb194258d112c60c563222b188558e02ac660563842b1850d8d086c622363811b1a80d8e206c654163460b198858e142c6a1163888b2029d9084ec81176440bb2141d9110ec80b56421ab206559182ac858564642b204cd91066c81a364611b2260d91a06c853164458b2168591942c899164688 25 0x781d4721b06919860174571504e120450fc3c0d8330b4270841e0601203006000
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
def net4 : Net := ⟨2819,
nn1 0 1 2 3 356 (nn1 0 1 2 4 355 (nn1 0 1 2 5 291 (nn1 0 1 3 4 354 (nn1 0 1 3 5 290 (nn3 0 1 4 346 (nn1 0 1 4 5 282 (nn1 0 2 3 4 353 (nn1 0 2 3 5 289 (nn3 0 2 4 345 (nn1 0 2 4 5 281 (nn3 0 3 4 337 (nn1 0 3 4 5 273 (nn2 0 4 5 209 (nn1 1 2 3 4 352 (nn1 1 2 3 5 288 (nn3 1 2 4 344 (nn1 1 2 4 5 280 (nn3 1 3 4 336 (nn1 1 3 4 5 272 (nn2 1 4 5 208 (nn3 2 3 4 328 (nn1 2 3 4 5 264 (nn2 2 4 5 200 (nn2 3 4 5 136 (0))))))))))))))))))))))))),
expandN 984 0x53abe49d5a4274f41e83cf274f41e81347a04d2d1da29924d153da1a3b6826292cb3e4b1e2bc57884b1e2bc5250f14944c077af01de91e77a4a1e03bd23cef49411e77a4a09459e23d6748f59c23c48acd91e23d47a8ed9a97c462cc918776eeddd118776eec8a3bb22966142109766a1084bb3212ecc8a284212ecc84bb3228425d99142292e5d8d9776365884d9776365884d9621243ecabb120a416ca3b120a4165c10921364dd890520a41482905a6564973101b22405d7baf75c405d7baf1faebc7ed904f03c9d42781e4ea0793a81fa9e0793a81e4ea07e8f27503f47ed8fb1ce96c73a5b1a3cac73a5b1a3cac68f21f163074ba3b16e94768edb16e94768ed9623c87958a1d2e8c74ba31d23a6c4ba51da3b4768ed1db62074ba31d2e8c748e91d2e8c748e91d23a474d8795839ac30e6742e85d00e6742e84713a11c529dccb9c732361cc8e2738e646c3991c4361cc8e21c56146c5841b160c6c0dcb043606c51ea3b606528d2b00349cbb9772c349cbb9719ce5c6757f4ba30dc7a5d186e3c61b8f19c97461b8f186e3c670c371e338674a071b5f9c6d7d1875f9c6d7d1875f4618c9af8e345f8bfaf6e345f8bf93e30c61d7a71a2fc5f8bf17e2fe995795ae2eebc0bb716e2dc50bb716e2c5bb8b16f5dd288ac70894456384158e105ba51158e105638416e2b1c20b716f5dabab81aeae06ba0acaeae06ba0acae82b059573146dfeb938114e29eb938114e29e4c0ac1595c451b7f146dfc518a3ae0e04538a714e29c53d6f146dfc51b7f14628c51b7f14628c518a31474cab72461315b44c56bad8262b5c92ad55a5bb5696ed23c4c5696ed23c4c48f1315a048374acedd84a094acedd84a0949182604c566120dd048374120242b2b761282504a09412959048374120dd048090120dd0480901202404856390e236b108d6e4dc9b888d6e4dc844b721135851b87e6d48dc3f36a0fcda844a370fcda83f36a1121f9b5089113209b45606d157c3f5606d157c3f55f0fc212af3680f41eaaeb680f41ea4087e0fd571b407a0f41e83d07aa6556d64076ab41d9b33666ca1d9b33660e4d983955945619dafa2b0ced7c33b5f0e48ac33b5f0ced7c390676be1c839558aaed72abb5caac19eabb5caac19eab0670db5542f35aaa8d7031062aa8d70310628f419c33d530bcd682f35a0bc17aa935c0c4188310620c55442f35a0bcd682f05e0bcd682f05e0bc1782f532aa088029d4f0a7536a7053a9b1d2a654b6a352da8c710a752da8c710a71c429d4a096d3ea4b5109e13ea4b5109e13e370530a752025b4f096d3c2584ba8ed442784f09e13c27d46096d3c25b4f09612c25b4f09612c2584b09747a8ed45a88d1ea2347a86d1ea104168b505a3843087505a384308750020b45082d1420841a7ed1c2184308610c21d3e082d1420b4508210420b45082104208410834f55b03ea780f9a1b436840f9a1b43074d0c1d53b4160bd9e20b05ecf017b3c07482c17b3c05ecf01d02f6780e81d53aa72ce69cb39a700be9cb39a700be9c02f06b4dc13337a6cce41502aa6cce41502a8b80bc17d3504ccdc1333704c09a9a3390540a81502a0554cc1333704ccdc1302604ccdc1302604c09813532a627fc0d5300354ba9781aa5d15696d2c65b4b196c520354b196c520351480d52b024cae9532d02c05a9532d02c05a2781a0354a40932b024cac09012a50cb40b01602c0580b527024cac0932b0240480932b0240480901202547a8ed26a4ac8a92b22a48c8a91807641489910090134899100901348403b2000ec8003807a40c880480901202404d1f00ec8003b2000e01c03b2000e01c0380700f47a8ed1ca360058d51b002c6800b1a0020068d8016340058d0010020058d00100200400801,
expandN 353 0x53d56c0fa9e03e686d0da103e686d0c1d3430756b95a955678ad4aab3c2aacf0ab83e56a5559e15567855c1f15567855c1f15707d4e9f21527c6f90a93e32ad374aa9557c8549f19569ba554aa9569ba554aa9572ae0fa9b82666ef90a9cdc2a4f8ca91527c854e6e1527c6548a91569ba558ab1552aa5569a82666e0999b82604cf90a9cdc2a7370a99532a4f8ca91522a4548a953304ccdc1333704c0981333704c0981302604d4ca989ff0354c00d52ea5e06a97455b5af74a4bdc7ba525ee14c9ae0680d3dd292f70a64d7034068a64d703406ad62b028cf6dee94a9ac525ee149292f74a54d6292f70a494929935ca614c0340680d2d05a051cc02b028cf6ca33db28c519ee94a9ac52a6b14a294525ee149292524a49495a0b40a39805a051cc014730051ca3ab028cf6ca33db28c518a33db28c518a314628d47a8edab7ae025913d7012c8ad50096456a55513f7aaf5ca14d3012c88048097ae50a6980964402404da87ac502692aa27ef549fbd527e4fdeb9429a650a6994228402591009012024048097acf58a04d27ac502691409a4500a02aa27ef549fbd527e4fc9fbd527e4fc9f93f27f47a8ed1cb4e7c000b1ab4cf489e4ce3e00058d00163400400da57a44f2673d22793389e4ce2784f0f80016340058d0010020058d00100200400801,
expandN 429 0x2d05a051cc02d028e600a398028e51d6814730051cc014728e51cc014728e51ca394759cb38c098059c604c0181300604a3ace302600c098030251cc098030251cc094728e8dd1b97d7f68dcbebfb2fafecc118146e5f5fd97d7f6608c097d7f6608c098230251d1e368ac0da0bf4ee2fa5f6b03682fd3b8be97d2fd3b8be97d304608c0d5e6d01e83d55d6d01e83d17e9dc5f8bf17d2fa5f6ae3680f41e83d07a0f54caadac80ed5683b3666ccd943b3666cc1c9b3072b6ab1cb935f58e5c9af9726be5d03b2c72e4d7cb935f2e81d8b935f2e81d8ba076ab0fdcb7bf67ee5bdfb1739d65c8b93f72defd8b9ceb2e45c8b9ceb2e45c8ba1740ed5542f35a7ee5c27516f7ec5bcb7bf72e13a8b7bf62de5bcb9ceb2e65ccb91722e554c2f35a0bcd682f05e7ee5c2751709d45c0b816f7ec5bcb796f2de5bea885e6b4179ad05e0bc179ad05e0bc1782f05ea6554110053a9e14ea6d4e0a75363a5b47e0599f7bf02ccfbcb4ce50a614df81667de5a6728530a65a6728530a76cd611637dcfc0b3ce42ccfbcb31667e059e721667de598b31699ca5a4b48530a614d6fadf2c8685611637dc58df71632c6fc0b3ce42cf390b39672ccfbcb31662cc598b32df5be590d0adf2c8684b21a12c8591611637dc58df71632c658df71632c658cb1963a3d476d93ea086d1df504368f6c421b47b60af0ae3e87d457e7084368e10c21bea2bf38421b4708610ed7be92bb3815e15c7d0571f415c2b8fa8afce12bf384af95f086d1c2184308610c21be97d2576703e92bb380aece02ba5755e15c7d0571f415c2b8571f415c2b8570ae15c,
expandN 433 0x2e45c86b2072e4359038d640e3586b1721ac81c6b2071ac3586b2071ac3586b0d61ac5c2b84d4c0e5c26a6071a981c6a4d62e1353038d4c0e3526b0d4c0e3526b0d49ac3596edccb9c732361cc9aa352e71cc8d87326a8d48d87326a8d49aa3526b2dd0d8b08362c18d83546a8d4d821b0362995b95be590d0adf2c8684b21a12c85916f964342590d09642c8590d09642c8590b21645bab74d11a15ba688d09a2342688b22dd344684d11a1344590d11a1344590d11642c89752e99e814974cf40a33d028d19a24ba67a0519e81468cd119e81468cd11a33445913138dafce34cfcfa33c67abf38d33f3e8cf19e33f3e8cf19e34668cd157c71a2fc5fd7b71a2fc5f99f9f467ccf99e33c67abd38d17e2fc5f8bf17f4cabcad71775e05db8b716e285db8b7162ddc58b7b70b58c9b845ac64dc21937086545dad6326e10c9b8432a2ecc9b8432a2ecca8bbaed018c840580c642029949ee64cc9c06321014ca4f732664cca4f732664cca9951775cc51b7f80c6467b19080a640c84063233d8c8405320640ca4f7328650c99933275c451b7f146dfc518a380c6467b1919ec644c899080a640c8190320642b78a36fe28dbf8a314628dbf8a314628c518a3a655b923098ada262b5d6c1315ae495b77fe61dff3ff30eff8c54f1130261ff9877fc62a7889813062a788981316d9689847faffcc44f030eff8c39877fe622781877fc61cc398a9e2628c5098130261772ee30b05d689847fa611fe984308ffcc44f03113c0c418830eff8c398730e61cc3aee5dc6160baee30b05cc2c1730a615689847fa611fe984308611fe984308610c2184,
expandN 383 0xbd97b1d03c0bd8e81e03a0780e81d05ec740f01d03c0740e81d03c0740e81d03a07417caf92747817c93a3c04e8f013a3a0be49d1e02747809d1d02747809d1d0274740e85c2b453249a1d0b8347a8edc05e672e0d2f3397068e5c1a39672d799cb83472e0d1cb39672e0d1cb39672ce59cb5e0bc0e441a5e07220d1c8834720e5af0391068e441a39072ce441a39072ce41cb3976fddebc077a479de9c9390f01de91e77a724e411e77a724e41c939072edf11eb3a47ace11e392724e459b23c47a995bd5dc6160baee30b05cc2c1730a6157718582e6160b98530a6160b98530a614c29855d8bb0e0c175d87060b9c182e704c2aec38305ce0c17382614e0c17382614e098530aa11421bd82aa10dec1537b054e11c15086f60a9bd82a708e09bd82a708e09c238261544bb1b2eec4df50237a6f6cbbb137d408de9bd37d408de9bd384708e0d9576241482d94762414829bea046f8df1bd37a6f6c9bb120a4148290520b4cac92e620364480baf75eeb880baf75e3f5d78fdb78b94d93a85ca6c9d41b27506d080ae5364ea0d93a8368404d93a8368404da101b1f044d7c108226be081b39fe6c8d941135f040d9cff3646c8d9cff3646c8da1b420363074ba38226c27f1af8206bcd7c113613f8d7c1035e6bcd9cff3666ccd91b236562874ba31d2e8c748e98226c27f1b09fc6c0d81af8206bcd79af35e6bec40e97463a5d18e91d23a5d18e91d23a4748e9,
25,
0x164b1c8ec522ad46ac321acc66a31168d8241588c54220d0a44219088,
0x185d544a0000000133c80000000003460000000000030000000000000000000000000000000000000000000000000000005944090000000123870000000003050000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000002c4000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
expandN 26 0x2e32fb5f6bed7dafe5f8bed7dafe5f8bf97e5c45febed7f2fc5fcbf2e25c55f9711805c3,
expandN 166 0x2e32fbbb1740f39dcba079cee1e73b876d7d9dbb9b740f39dcba079cee1e73b775ceddd63b679ced9dcb9b740f39db3b7740f39db3b676d7d9db3c076cee5cdba079cee5d03ce76cee1e0baa76eea1db3b8c34ee5cdba079ced9dbba076ee99e03b676ee81db61a771869dcb9b740ed9e03b676e195d23c10c8f01db3c076cedb0f5fec3ced9e03b6780ed9dc3c076cee5cdba079cedb103b6780ed9e03b0782e89db62076cf01db61a771869dcb9b740eddcf3b6782e71db61ac40edb0d61a771869dcb9b0cae65cb3c0c3ee2b0f3b6c3586b103b6c35869dc61a772e55c9b9171d805c3,
lutN⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem good4 : cards4.valid 4 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem rises4 : cards4.sorted = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem lookup4 : (List.range cards4.n).map cards4.desc = cards4.bands.flatten.map Prod.fst := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem enum4 : (List.range net4.n).map net4.get = cards4.expand := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okCells4 : net4.checkCells = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okMasks4 : net4.checkMasks = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okColors4 : net4.checkColors = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okLike4 : net4.checkLike = true := by decide +kernel
def seqfives4 : Nat := 0x9ee4f4a52d23c69047422310da850348279d3b694f4889a391aa8814352188d1c8e844621b50a06494fda231088649312a3a11c686d32498713d288c4369924c388e844621b4c9261c4f727a50d664930e27b911686b32498711c688b4359924c388e245121ccc9e61b46aa2050d4862307a79d3b686c326983d1c28d54351934c1e9db4362194c9a60f470a1b10ca64d307a79d0d4862326983d1aa86a4311934c1e9f043e2188c2660f46da3310b28472fea0350087ae3ca17f500a7fe3df1dd8bfa80d3ff1eb8eec5fd46da3310b28472fd20350087ae3ca17e900a7fe3df1dd8bf480d3ff1eb8eec5fa46da3310b25fd2fd236d1988472fe97e91b685942397f4bf48cc42ca11cbfa5fa4029ff8f7c5fd2fd20350087ae2fe97e901a7fe3d717f4bf480d4021e50bfa5fa4069eb8f285fd2fd2010f5c7942fe97e901a7fe3bb17f4bf48053ff1dd8bfa5fa4029ef8eec5fd2fd1ff8f7c7762fe97e901a7ae3bb17f4bf47fe3d71dd8bfa5fa4029ff8f7c7762eca0350087ae3ca1728ffc7af3c59dd8b8480d3d71de4eea5c040b1ea8bcc58a2b5a048f9c5d32b4158100a7fe3df1dd8aae8053ff1ef8bb25574029ff8eec5d92aba014f7c7762ec955cffc7be3bb1764aae8053df1764b945574029e5cbb25ca2ab9ef4f2e5d92e5155d1d08e33cb95ecaae8153cf976caf654e406a010f5c7942a2a0350087ae2e5151501a8043ca1728a8a80d3d71e50b945454021eb8f285ca2a2a010f7a5d92e51514f7a7972ec9728a8a8043ca1764b945453de9e5cbb25572a29ef4f2e5ca2ab9514f7a5d92e5155ca8a7972ec9728aae5454099e70b9057f2a0a3851aa7bd2a29504ffc7af3c59dd8a5e8db4661ebceea52f3ff1ebcf165c22979ff8f5e7762e114bcffc78b3bb1708a5e7af3c59dd8b8452f46da330f5e7752962034f5c7793ba94b101a7ae3bc9700a5880d3d71dd4b8052c4069de4eea5c02961eb8ef27752e014b11b68cc3d794bca588db4661dd4a5e52c46d9ebceea52f2962330f5e77529794b0f5e7752e094bca5873d3871704a5e52c38e1c38b8252f2961cf4dd65c129794b0e386eb2e094bca589ee4f49e18ee45264f3a76cf0c772293236d1987863b91498e7a70e2ec972895a73a387942c9f84ac3989c209f84ad2449cb8e0a50b25611dce7470f28593f08e873138413f095a47439d1c3ca164ac23a1ce8e1e4fc25611d0e7450b27e12b08e870f28593f09584743989c209f848923a1cc4e104ad24491d0e624fc25692248e870827e12b491247439e9c38bb25ca2399cf4e1c5d925691cce7a70e2e512b48e673d2ec972895a4733871764b944ad2399cb8e0a50b25611cce5c70528591dc8e672e38292b08ee473397142c9584772399c14a164ac23b91cceb05db24491d06fe8153d3179871c36f39a146090038e1b79cc4e1e4fc2690db8e5c70e2e5133c6dc73138793f08e836e38793f099e4741b71cb8e1c5ca2398db8e1c5ca26911cc6dc73d398976495a36d39d1cb8a164ac1b69cf4e625d92520db4e7450b25612906da73a397142c94636d39e976495a4a31b69d54a264a41c68db50345e12518e346da7542f0928c71a36d403977c9a436e1b39d40bbe4d21b70d9ce945112678db86ce8133e8974c6d8364396941496236c1b21d08ba63831b60d90e885051c18db06c873d3989c3cbb235b39d1cb8e1c5ca1ada010f7a5d92e50d6d0087942ec97286b67be3ca1764b9435b39e9c38bb25ca1ad9ce8e5c70e2858d6ce7a73138793f06b67bc3ca942c9f835b39d1c3ca164fc1ad9cf4e625d92568d6ce7a70e2ec92b46b673d387172895a35b39e9764b944ad1ad9c38bb25ca2568d6ce7a73127e12b46b673a397172895835b39d1cb8a164ac1ad9ce8e1e50b2560d6ce5c70528592b06b673a38793f095835b39d142c9f84ac1ad9c3ca164fc2560d6ce5c70528591dc6b672e38292b08ee35b397142c9584771ad9c14a164ac23b8d6ce6270f2ec91d06b673a387942c8e835b39d1c3c9f84741ad9cc4e1e4fc23a0d6ce7450b27e11d06b670f28593f08e835b398976495a4741ad9cc49f84ad23a0d6ce7470f25611d06b673a28592b08e835b387942c9584741ad9ce89f84ac23a0d6ce1e4fc25611d06b650b27e12b08e835b39e9c38bb24731ad9cf4e1c5ca2398d6ce5c70e2e511cc6b68042ec97288e635b39e9764b944731ad9c38bb25ca2398d6ce5c70e28591cc6b672e382942c8e635b39e9c3895a4731ad9cf4bb24ad2398d6ce1c5d925691cc6b673d2e512b48e635b387172895a4731ad9764b944ad2398d6ce5c70525611cc6b68042e512b08e635b39717289584731ad9cb8a164ac2398d6ce0a50b25611cc6b672e38291dc8e635b397142c8ee4731ad9c14a164772398d6ce5c4ac23b91cc6b670525611dc8e635b28592b08ee4731ad9d58bb44731bf8d6ce5a70c27b92c46b473739594089243593ac979871c36f1a91d5ca3038e1b78d48e6471328192f069674039a142490034a39e9cc4e1e5d91a49ce8e5c70e2e50d2500a7be2ec97286928053cb9764b943493df1e50bb25ca1a49cf4e1c5d92e50d24e7472e387142c69273d3989c3c9f83493de1e54a164fc1a49ce8e1e50b27e0d24e7a7312ec92b469273d387176495a34939e9c38b944ad1a4a014bb25ca2568d24e7a5d92e512b469270e2ec972895a34939e9cc49f84ad1a49cc4e104fc2568d24e7472e2e512b069273a397142c95834939d1c3ca164ac1a49ce8e1e4fc2560d24e7450b27e12b069270f28593f09583493989c209f84891a49cc4e104ad2448d24e624fc256922469270827e12b49123493989c3cbb24741a49ce8e1e50b23a0d24e7470f27e11d069273138793f08e83493989c209f84741a49ce8a164fc23a0d24e1e50b27e11d069273138412b48e8349402976495a4741a49cc4bb24ad23a0d24e624fc25691d069270827e12b48e834939d1c3c9584741a49ce8a164ac23a0d24e1e50b25611d069273a27e12b08e834938793f09584741a4942c9f84ac23a0d24e6270824491d069273127e12248e834938413f09124741a49cc495a48923a0d24e104ad24491d06924fc25692248e834939e9c38bb24731a49cf4e1c5ca2398d24e5c70e2e511cc69273d2ec97288e63493871764b944731a49cb8e1c50b2398d24e7a70e25691cc69273d2ec92b48e6349387176495a4731a49cf4b944ad2398d24e1c5ca25691cc6925d92e512b48e634939717289584731a49cb8a164ac2398d24e7a7313878d6c69273a3971c386b63493df1e50bb235b1a49cf4e625d91ad8d24e7a70f2ec8d6c69273138797646b634939e9c38bb235b1a49ef8f285ca1ad8d24e7472e2e50d6c69273d38717286b634939d1c38b9435b1a49cb8e1c5ca1ad8d24f7c5d92e50d6c6927942ec97286b634939e9764b9435b1a49c38bb25ca1ad8d24f787952858d6c69273a397142c6b634939d1c3ca1635b1a49ce8e1c50b1ad8d24e5c70e2858d6c6927bc3ca93f06b634939e9cc49f835b1a49cf4e1e4fc1ad8d24e7470f27e0d6c69273138793f06b63493de142c9f835b1a49e54a164fc1ad8d24e7450b27e0d6c69270f28593f06b634939e9cc495a35b1a49cf4e1c4ad1ad8d24e7a5d92568d6c6927312ec92b46b6349387176495a35b1a49cf4b944ad1ad8d24e1c5ca2568d6c6925d92e512b46b634939e93f095a35b1a49cc49f84ad1ad8d24e7472e2560d6c69273a38792b06b634939d172895835b1a49cb8b944ac1ad8d24e7450b2560d6c69272e28592b06b6349387942c95835b1a49ce89f84ac1ad8d24e1e4fc2560d6c69250b27e12b06b634939d1c3c8e835b1a49cc4e1e4741ad8d24e625d923a0d6c69270f2ec91d06b634939d142c8e835b1a49c3ca164741ad8d24e744fc23a0d6c69273127e11d06b634938793f08e835b1a4942c9f84741ad8d24e624ad23a0d6c6925d925691d06b634927e12b48e835b1a49ce89584741ad8d24e1e4ac23a0d6c69250b25611d06b634927e12b08e835b1a49cf4e1c4731ad8d24e5c70e2398d6c69273d2ec91cc6b634938717648e635b1a49cf4b944731ad8d24e5c5ca2398d6c69270e2e511cc6b63492ec97288e635b1a49cb8a164731ad8d24e1c50b2398d6c69273d25691cc6b634938712b48e635b1a4976495a4731ad8d24b944ad2398d6c69272e25611cc6b63492e512b08e635b1a4942c9584731ad8d24e905c825611dc68a74e2e492b46923453939c20dd64891a01c70e0a6fd23b8cf500a7fe3c817646788053ff176490833c3991c4cbb248419e203500878e2e50ced01a8042e511c067673739597288e033b39d1cb8e1c45c1951cc4e105c222e0ca8e7a731387916c65472e38297008b632a3829bf49584771819c9ce1048923a0bf0e7a731387976451073d3989c3c9f828839d1c3ca164fc1441ce8e5c70e2e509d0e7472e387142c4e873a387942c9f82743989c3cbb228813a1ce8e5c5ca14409d0e7472e2858a204e873a387942c51027439d1c3c9f828813a1cc4e1e4fc14409d0e7450b27e0a204e870f28593f051027439d1bf460628813a1c9ce1e2fc14409d0e7472e38717282b473d3871764b9415a39d1cb8e1c50b0ad1cf4e6270f2ec8518e7a70e2ec972828c73d3989c3c9f814639e9cc4bb215a0a31cf4e1c5d90ad0518e7a70e2e5056828c72e38717282b414639e9764b9415a0a31c38bb25ca0ad0518e5c70e285856828c74039a14242b414639e9cc49f815a0a31cb4e184f70ad05188343dc181856828c4161f48bf02b4146
def fives4 : List (List Nat) := nseq 0 5 421 seqfives4
def seqsixes4 : Nat := 0x46da3310b28472fe97e901a8043d71e50bfa5fa4029ff8f7c7762fe97e901a7fe3d71dd8bfa5fa4029ff8f7c7762ec955d01a8043d71e50b945453de9e5cbb25ca2ab9514ffc7af3c59dd8b8452f4069eb8ef27752e014b11b68cc3d79dd4a5e52c39d1c3ca164fc25611d0e6270827e12b491247439e9c38bb25ca25691cce5c70528592b08ee47339e9c38bb25ca2568d6ce7470f28593f095835b3971c14a164ac23b8d6ce7470f28593f08e835b39d1c3ca164ac23a0d6ce7470f27e12b08e835b39d142c9f84ac23a0d6ce1e50b27e12b08e835b39e9c38bb25ca2398d6ce7a70e2ec92b48e635b39e9c38b944ad2398d6ce7a5d92e512b48e635b3871764b944ad2398d6ce5c70528592b08e635b3971c14a164772398d6ce5c70525611dc8e635b397142c9584772398d6ce0a50b25611dc8e635b39e9c38bb25ca2568d24e7470f28593f09583493989c209f84ad2448d24e7470f28593f08e83493989c209f84ad23a0d24e7470f28592b08e834939d1c3c9f84ac23a0d24e7450b27e12b08e8349387942c9f84ac23a0d24e6270827e12248e83493989c2095a48923a0d24e624fc25692248e834938413f095a48923a0d24e7a70e2ec97288e634939e9c38bb24ad2398d24e7a70e2e512b48e634939e9764b944ad2398d24e1c5d92e512b48e634939e9cc4e1e5d91ad8d24e7472e38717286b63493df1e50bb25ca1ad8d24e7a70e2ec97286b634939d1cb8e1c50b1ad8d24e7a73138793f06b63493de1e54a164fc1ad8d24e7470f28593f06b634939e9cc4bb24ad1ad8d24e7a70e2ec92b46b634939e9c38b944ad1ad8d24e7a5d92e512b46b63493871764b944ad1ad8d24e7a73127e12b46b634939d1cb8b944ac1ad8d24e7472e28592b06b634939d1c3ca164ac1ad8d24e7470f27e12b06b634939d142c9f84ac1ad8d24e1e50b27e12b06b63493989c3cbb24741ad8d24e7470f28591d06b634939d1c3c9f84741ad8d24e6270f27e11d06b634939d142c9f84741ad8d24e1e50b27e11d06b6349398976495a4741ad8d24e624fc25691d06b634939d1c3c9584741ad8d24e7450b25611d06b6349387942c9584741ad8d24e744fc25611d06b634938793f09584741ad8d24a164fc25611d06b634939e9c38bb24731ad8d24e7a70e2e511cc6b63493971c38b944731ad8d24e7a5d92e511cc6b63493871764b944731ad8d24e5c70e28591cc6b634939e9c3895a4731ad8d24e7a5d925691cc6b6349387176495a4731ad8d24e7a5ca25691cc6b6349387172895a4731ad8d24bb25ca25691cc6b634939717289584731ad8d24e5c50b25611cc6b634939d1c3ca164fc14409d0e7a70e2ec97282b4146
def sixes4 : List (List Nat) := nseq 0 6 100 seqsixes4
def v4_0 := nseq 0 5 297 seqfives4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_4_0 : net4.part 0 894 = v4_0 := by apply Net.fastBack; decide +kernel
def v4_1 := nseq 1485 5 124 seqfives4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_4_1 : net4.part 894 802 = v4_1 := by apply Net.fastBack; decide +kernel
def v4_2 := nseq 2105 5 0 seqfives4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_4_2 : net4.part 1696 1123 = v4_2 := by apply Net.fastBack; decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem all5_4 : net4.five = fives4 := by
  rw [Net.part_def]
  exact Eq.trans (Net.bind five_4_0 (Net.bind five_4_1 (five_4_2))) (show v4_0 ++ (v4_1 ++ (v4_2)) = fives4 by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem all6_4 : net4.many fives4 = sixes4 := by decide +kernel
def l4chunk21p6 : List Nat := (nseq 0 6 95 seqsixes4).map net4.packed
def l4chunk22p6 : List Nat := (nseq 570 6 5 seqsixes4).map net4.packed
def layer4 : List Nat := [l4chunk21p6,l4chunk22p6].flatten
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem matches4 : sixes4.map net4.packed = layer4 := by
  have hsplit : sixes4 = [nseq 0 6 95 seqsixes4,nseq 570 6 5 seqsixes4].flatten := by decide +kernel
  rw [hsplit, Net.fl6 net4]
  simp only [layer4, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem verified4 : Certified 4 cards4 net4 fives4 sixes4 layer4 :=
  ⟨good4, lookup4, rises4, enum4, ⟨okCells4,okMasks4,okColors4,okLike4⟩, all5_4, all6_4, matches4⟩
def cards5 : Cards := ncard 480 0x44396a223b510eca88ae5444aea22c7510ed888aec445ae2225ad1165688b6364296b222b590acac8aa5644aab22c5590ad8c8aac645aa3225a991654c8b6284276c21ab610abb08a9d843aac22b5610ad708aab845a9c21daa115d508b5aa4272d21a9690a3b4889da438ad22356909d9486aca42ae522a7290ea948ad4a4295d222ae90ac748aa3a44a9d22c4e90e55488eaa43b1522b8a912b548b1a68196b421b5a06cad0a65684a6b42c35a06d8d0a6c685a63425a5a1652d0b6188176c419b6206bb10a5d883a6c42b36206d710a6b885a5c41da6215d310b59a8172d41996a063b5085da8386d42336a05d95066ca81ae542972a0e9950acca8195d421aea06c750a63a84a5d42c2ea0e53508e9a83b0d42b86a12b350b198c156c611b6306ab18a558c2a6c62a36306d518a6a8c5a54615a63155318b51ac152d61196b062b58855ac286d62236b05595846cac1aa562952b0a9958a8cac1955621aab06c558a62ac4a5562c2ab0a53588a9ac2b0d62a86b12a358b11b014ed81176c05ab60655b0266d81a36c05576046bb01a9d8294ec0a9760a8bb01755819aac06b560a5ab03a5582b2ac09d3606a9b02acd82a66c0ea360ad1b414e5a1172d05a968654b42665a1a32d054768463b4189da214ed0a176888bb41715a198ad06356885ab43855a232ad09c3686a1b428cda2266d0e23688d168896b460b5a22cad1a2568ca2b46c15a22d8d1a2c68da23465a1a3650d1b6088876c458b6222bb11a1d88ba2c46b16222d711a2b88da1c45da2235d111b58a8872d45896a223b5181da8b82d46316a21d95162ca88ae546872a2e8951ac4a8895d460aea22c751a23a8ca1d46c0ea2e51518e8a8bb0546b82a32b151b188c856c650b6322ab19a158caa2c66a16322d519a2a8cda14655a23355119b50ac852d65096b222b59815aca82d66216b21595942cac8aa566852b2a8959a84ac8955660aab22c559a22acca1566c0ab2a51598a8acab0566a82b32a159b10b084ed85076c21ab61615b0a62d85a16c21576142bb08a9d8684ec2a8761a83b08755858aac22b561a1ab0ba1586b0ac29d1616a8b0aac586a62c2ea161ad0b484e5a5072d21a969614b4a625a5a12d214769423b4889da604ed2a0769883b48715a588ad22356981ab4b815a630ad29c1696a0b4a8c5a6262d2e21698d08d036c688b63429b1aa0d8d1a2c6a916342d31aa298d5a0c68da2354d11ab48ad032d68896b421b5a80dad182d6a116b40d95a22cad0a656a832b46895aa44ad094d6a0a6b42c35aa21ad4a0d6ac06b46515a868ad1b056a982b52915ab08b102ed88876c419b6260db1162d89916c40d76222bb10a5d8a82ec468762a43b1074d898a6c42b362a19b13a0d8ab06c45d162668b11ac58a962c4e9162ac8b502e5a8872d41996a60cb51625a9912d40c76a223b5085daa02ed46076a843b5070da9886d42336a819b5380daa306d45c16a660b518c5aa162d4e116a8c8b182ad8c856c611b6340db1942d8d116c60d56322ab18a558e82ac668563a42b1854d8d0a6c62a363a11b1aa0d8ea06c655163468b19a858e942c6a9163a88b582a5ac852d61196b40cb59425ad112d60c56b222b58855ae02ad66056b842b5850dad086d62236b811b5a80dae206d65416b460b59885ae142d6a116b888b6029db084ed81176c40bb6141db110ed80b56c21ab60655b182ad85856c642b604cdb1066d81a36c611b6260db1a06d85316c458b61685b1942d89916c688 25 0x781d4721bc69198631745a1504e120451083c0e4330b4270901e0601203006000
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
def net5 : Net := ⟨2815,
nn1 0 1 2 3 364 (nn1 0 1 2 4 363 (nn1 0 1 2 5 355 (nn1 0 1 3 4 362 (nn1 0 1 3 5 354 (nn1 0 1 4 5 346 (nn3 0 1 5 282 (nn1 0 2 3 4 361 (nn1 0 2 3 5 353 (nn1 0 2 4 5 345 (nn3 0 2 5 281 (nn1 0 3 4 5 337 (nn3 0 3 5 273 (nn3 0 4 5 209 (nn1 1 2 3 4 360 (nn1 1 2 3 5 352 (nn1 1 2 4 5 344 (nn3 1 2 5 280 (nn1 1 3 4 5 336 (nn3 1 3 5 272 (nn3 1 4 5 208 (nn1 2 3 4 5 328 (nn3 2 3 5 264 (nn3 2 4 5 200 (nn3 3 4 5 136 (0))))))))))))))))))))))))),
expandN 986 0x32e2a57a04eb2dbd02753209d134cb596664934277962ede5777aef4963bd77a4b1de92c259959de92c77a4b0966562584b094653caaa5c9465552e4a14b9282519508f65323d6708f122ca44788f5dcbb7945d9bb3230ecdd99187664608c650766461d99182319408c11822993dd8a8b762a2d45914762a2d459145164508a64c20b93882d9621393882d962136588490fc9a41482905c984148290597042484e4b20a4148290520a416f464a750ea080ba8750405d4101203925d410175040480e492024047ee4874a9f9d2a7e4fc3f5d2a7e4fc3f53f0fd1fb91f230edc8c3b6c68f2c8c3b6c68f2b1a3c87c6457463a7220ed1da3b7220ed1da3b6588f21e590dd18e97463a4748e9c843b4768ed1da3b476e417463a5d18e91d23a5d18e91d23a4748e91d3901ccb991cce65cc8e67323987363f732399cc8e61cd8fc730e61c58f31f2701c58f9380e24e03887163d1b18f06c5831b03731d8d81b1772ede3a71ee3c6938f71e349c78d21a58e5c78d271e348696391a43486763871a991c6a644c8339c6a644c8339320ce19d8d45fe3717f5f461e3717f5f461d7d1863271b0bf17e2ff1a8bf17e2fe4f8c31878d05f8bf17e2fc5f8bfbd18cdc2384176e11c20bb7082ec5de327082edc20bb1778c85d8bb16f8c5c0a5770295d2b8b770295d2b8b74ae2dc5be30c5e29f178a7ae82b3178a7ae82b2ba0ac1658b9bf8a3c5a29c538a7c5a29c538a79302b05662c6fe28dbf8a314628f158a714e29c538a714f8a9bf8a36fe28c518a36fe28c518a314628c51de8c52ddab5b76ad75af1456bad724b13e261298984a48f1318984a48f13123c4c6256e824312094128253120941282524609813188dba0906e824048090c442504a0941282504a6216e8241ba090120241ba09012024048090121881b536a11ada9b508d6d423446e1f6d4235b508d11b87c4688d113879b423e6d08f91f0896d08f91f08947c22444e1b0f58743d55f0fd8743d55f0fd57c3f084c381e83d07ac361e83d07a9021f83f61a0f41e83d07a0f41eaf46196bed7c3b35f6be1d9af8760ed861af8766be1d83b6180ec1d8396176b88c5ae2314621c9ae2314621c9188720e585b0a862c2a18aab067c2a18aab067aac19c36e146b417b098620c418b098620c418a3d0670cf849ad05e6b41782f05ec22188310620c4188316106b4179ad05e0bc179ad05e0bc1782f05e0bd7a307b51a9ad46a6d4dc1d536a6c74c1b83027e0c09f1c429e0c09f1c429c710a782da784bc1413c2784fc1413c2784f8dc14c29e0969e12da784b09612f0404f09e13c2784f09f81da784b69e12c2584b69e12c2584b09612c25de8c0cd1f02e04c0780821e0208780421e0068a106ff84308610eff84308610eff345082d14208410837f42184308610c21843bf8d1420b4508210420b4508210420841082106fdb3c6780f99e33c07ccf01f03ebf4cf01f33c07c0fafd03e07c0eafcb39422ce508a11074ce508a110748441d03abf17dc155f70554e017df70554e017d3805e0d6fb33704d7d41502a0557d41502a0551701782fbe8cdc1333704c098135f30540a81502a0540aaf933704ccdc1302604ccdc1302604c09813026bd17c596d2e65b4ba975f0a5d4ba2adefbdc05af70168a406af70168a406a2901abdacac095ec02c0580b5ec02c0580b44f03406af5b2b024cac090120257a80b01602c0580b016bd2cac0932b0240480932b0240480901202404af45e764579af2de4bc6026f1809bc4026f0b2000f780048090137800480901377d9000764001c03807bbc0240480901202404ddd64001d9000700e01d9000700e01c0380700f772edddabb2c6800dd96340058d001002006ecb1a002c6800801002c680080100200400801,
expandN 368 0xbf6cf19e03e678cf01f33c07c0fafd33c07ccf01f03ebf40f81f03acd2f8e6e9557c7374aacdd2aa55c1f3e39ba5566e9552ae0fa6e9552ae0f8ab83ebf1371f19529b8f8ca94dd2ac554aacdc7c654a6e9562aa5566e9562aa554ab95707d7d99b8269b9370a9be32a4548a94dc9b854df19522a454a6e9562ac558aa9552ab7d19b82666e098130269b9370a9cdc2a654ca9be32a4548a91522a454af933704ccdc1302604ccdc1302604c09813026bd19a1ee4d7034f726b81a9ae06b33cd703535c0d6660359966b3dc293359ee1499ae5300d01a9acf70a4cd72980680d4d72980680d6647b6f6ca34d69ac529ee1492925266b4d6294f70a494929335ca614c2980680d01a300600c01477b6f6ca33db28c518a34d69ac52a6b14a294529ee149292524a4949292600c018028e600c014730051ca39477b6f6ca33db28c518a33db28c518a314628c51af45e764579af2e639a6c8804cd364402731322013985eabd527f34e69942644024048099a734ca132201202404e609a5348a03d57aa4fdea93f27e4fe69cd328534ca1142284c8804809012024048099a534a691409a5348a04d2280500a03d57aa4fdea93f27e4fdea93f27e4fc9f93f27f772edddacbec698d001cbd33a6713c634c6800b1a00200400e5d99d3389e4ce99c4f26713c2784f18d31a002c6800801002c680080100200400801,
expandN 444 0x300600c0147300600a398028e51ca398030051cc014728e51cc014728e51ca394728efedfdbfb302fedfd9817f6604c09477f6fecc0bfb302604a3bfb302604a398128e51db43689dc5f5b44ee2fb3b8be982302da27717d9dc5f4c11819dc5f4c1181304604a3e740f58743d4ee2fc5f4bee1d0f53b8bf17d2fb3b8bf17d2fa608c1181c381e83d07ac361e83d07a9dc5f8bf17e2fa5f4bee1a0f41e83d07a0f41eaf46196bed7c3b35f6be1d9af8760ed861af8766be1d83b6180ec1d8396737ed3acb93f69d65ca759722e81d9fb4eb2e53acb91740ed3acb91740ec5d03b6169d4fd8b7cea7ec5be759732e45ca753f62df3acb99722e53acb99722e45d0ba076c28d682f4ea9d45c1fb16f2de5be754ea2e0fd8b796f2df3acb99732e65c8b9172c24d682f35a0bc1782f4ea9d45c2751702e05c1fb16f2de5bcb796f2df841ad05e6b41782f05e6b41782f05e0bc1782f5e8ce4fbe728537df39429ce50a79c6728539ca14f38053cdf391f79669c8fbcb34e52d214c29ce47de59a729690a614e729690a614f373ee7dc58e724e42cefbcb31662cd392721677de598b31669ca5a4b49690a614c299a1342684b23ee7dc58df71632c658e724e42cf390b39672cefbcb31662cc598b3166342684d0964342684b21a12c8590b23ee7dc58df71632c658df71632c658cb19632c77a303347c0b81336ce168e10e70b470879b1a3843cd6fa1f415c9c3384afb4708610c21ce19c257da384308610f354e09c0575f43e82b8fa0ae15c2b93867095f9c257caf95f68e10c2184308610c21ce09c1380aece09c05767015d2ba575f43e82b8fa0ae15c2b8fa0ae15c2b8570ae15c,
expandN 439 0x103a0740e35903a071ac81c6b0d61ac81d038d640e3586b0d640e3586b0d61ac3586b1ccb997326a5ccb99352e64d49a9358e65cc9a97326a4d49ac7326a4d49ac3526b0d60e3c7c9c0d51a9c7c9c0d51a94e06a8d49aa3526b33e8d8c78362c18d83546a8d4e3b1b0362f467c342684b21a1342590d09642c8590d09a12c8684b21642c8684b21642c8590b216481502a051a2815028d140a344688b240a81468a051a2344592051a2344590d11642c8e35c6cfa33ce367d19e9f4678d19a271b3e8cf4fa33c68cd14fa33c68cd11a33445933d8bfc6e2fe7d19f33c67b1b8bf9f467ccf19e9f467ccf19e34668cd163617e2fc5fe3517e2fc5fcfa33e67ccf99e33c67b1a0bf17e2fc5f8bf17f7a319b847082edc2384176e105d8bbc64e105db841762ef190bb1762df3d4059ee64e02cf73273dcc99951770167b9939ee64cca8bb9ee64cca8bb32a2ef184f680a6427b4053213dcca1933273da029909ee650c99939ee650c999332a6545de2e6fe28e7b4f6323014c81903213da7b19180a640c81909ee650ca19432664cc9e2c6fe28dbf8a314628e7b4f63233d8c8991323014c8190320640c8190c54dfc51b7f14628c51b7f14628c518a314628ef46797fd3c44c3fe9e226278898cf13c44c4f11319dc4c6769e0ff8c3cf07fc61e7898a130262783fe30f3c4c50981313c4c50981319d5febfd3093c2781887fc61cc39879e13c0c43fe30e61cc3cf1314628c50981302620bc1782e615febfd308ff4c21843093c2781889e0620c41887fc61cc398730e61cc3c1782f05cc2c1782e6160b98530a615febfd308ff4c2184308ff4c2184308610c2184,
expandN 373 0x1e03c0780e81e03c0740f01d03a0740f01e03a0780e81d03a0780e81d03a0740e81d0d0aa95e813a3a0a95e813a3a0f409d1d0274740e8684cb33249a1d0d07772ede82835068e5c1a83472e0d1cb39672e0d41a397068e59cb397068e59cb39672ce59cb77aef5de9c877aef4e43bd390720e5bbd77a721de9c839072dde9c839072ce41cb3964a72aa973927232aa973927214b9c9390724e41cbd0247b2991eb38478e49c93919488f11ebd1a020bc1730b05e0b98582e614c298582f05cc2c1730a614c2c1730a614c298530a6160ac1582a7060ac15383054e09c130b0560a9c182a704e098582a704e0985382614c2bb1763408debb1a046f6811bd384705d8d0237b408de9c2383408de9c2382708e0985cfe41727105a046f8de9bdc9c416811be37a6f6811be37a6f4e11c23839348290520b9308290520b408df1be37c6f4de9bdc964148290520a41482de8c94ea1d4101750ea080ba820240724ba8202ea080901c92404808fdcfd0427f9b28213fcd94ff3646d080c109fe6ca7f9b23684067f9b2368404da101c8f3fa081af9fd040d7cff3666c8d94fe8206be7f9b33646ca7f9b33646c8da1b4203915d18e99fd3f8d841035e6bcd7cfe9fc6c2081af35e6be7f9b33666ccd91b236590dd18e97463a4748e99fd3f8d84fe3606c0d841035e6bcd79af35e6bf20ba31d2e8c748e91d2e8c748e91d23a4748e9,
25,
0x16cb5d8ed562ad46ad361acc66a31168da2c1588c54220d0a44219088,
0x185d544a0000005944090000000133c80000000003460000000000030000000000000000000000000000000000000000000000000000000000000000000123870000000003050000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000002c4000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
expandN 26 0x3441d33a674ce99d3d0e750e99d3d0e753439d53a874ce9e873a9a1cea9d4d0e754eae86,
expandN 126 0x3441d3d20776859db3a676f4a9dda1ba3cede943b6c374b30861a76cedb0861a76ced9e03a8780ed9db3b9a574a1e73b7a4cede923c3a358430d3b676d841e0d2276ced9db6107828ce8d610780ed9db3b677f449db3be76cf01db3b676cf01d43c0780ed9e03b676cf39db3b6773481e73c076cf01db3c276f479e13c076cf0519d1ac20f05193c076f471e0a32780f3d19d1a77f4668b3b6780ea1e03c079e8c9e03cf466169e7d15a24eae86,
lutN⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem good5 : cards5.valid 5 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem rises5 : cards5.sorted = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem lookup5 : (List.range cards5.n).map cards5.desc = cards5.bands.flatten.map Prod.fst := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem enum5 : (List.range net5.n).map net5.get = cards5.expand := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okCells5 : net5.checkCells = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okMasks5 : net5.checkMasks = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okColors5 : net5.checkColors = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem okLike5 : net5.checkLike = true := by decide +kernel
def seqfives5 : Nat := 0xa3d518a83d2c46a751d28b941c97134c20d105a6162ec16590a68333091794b1e8214079718b865863de9e4cb8c5c32c31eb4f265c62e19618f7a7752e3170cb0c7ad3ba9718b8658639b1ca8b8c5c32c31cc4e245c62e19618e7270e2e3170cb0c73038392b49124743969c10958477239a0c90546162ec0e690a883530917947268544061848bdc3913839ba895a4891c8a1110545dc2ec0e40e3670423b91cc72073c3981c38b8c38a39c9cb4e1a5c31c51ef0f2c5c62e18e28e7272d2e3170c7147393871718b8638a3981c38b8c5c31c51ce4e5a70d27c0e28e7873038713d471473c39813e09ea38a39e1c349f04f51c51cb4e1a4f827a8e28e5a70425611dc64873938712b08e832439e1c3495a4731921cb4e084ac2398c90e5a70423b91cc64872d25611dc8e632438212b08ee4731921cc0e0e4ad2448c48e6070725691d062473938712b08e83123981c1c9124741891cc095a48923a0c48e0e4ad24491d062473c38692b48e631239e1cc0e1c3241891ce4e5a70d1920c48e787302568c9062473c38692b464831239c9cb49583241891ce4e1c4ac1920c48e7270e23a0c9062473038711d064831239812b48e83241891ce49584741920c48e1c4ac23a0c9062473c38691cc6483123969c348e63241891cf095a4731920c48e1a4ad2398c9062472d25611cc6483123931c1cdd44891849c6ce086fc23b8c18e7272d38691705e673c3981c388b62f3
def fives5 : List (List Nat) := nseq 0 5 65 seqfives5
def seqsixes5 : Nat := 0x3969c109584772398c90e6070725692248e831239c9c389584741920c48e7870d25691cc648312
def sixes5 : List (List Nat) := nseq 0 6 4 seqsixes5
def v5_0 := nseq 0 5 63 seqfives5
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_5_0 : net5.part 0 1448 = v5_0 := by apply Net.fastBack; decide +kernel
def v5_1 := nseq 315 5 2 seqfives5
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem five_5_1 : net5.part 1448 1367 = v5_1 := by apply Net.fastBack; decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem all5_5 : net5.five = fives5 := by
  rw [Net.part_def]
  exact Eq.trans (Net.bind five_5_0 (five_5_1)) (show v5_0 ++ (v5_1) = fives5 by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem all6_5 : net5.many fives5 = sixes5 := by decide +kernel
def l5chunk3p6 : List Nat := (nseq 0 6 4 seqsixes5).map net5.packed
def layer5 : List Nat := [l5chunk3p6].flatten
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem matches5 : sixes5.map net5.packed = layer5 := by
  have hsplit : sixes5 = [nseq 0 6 4 seqsixes5].flatten := by decide +kernel
  rw [hsplit, Net.fl6 net5]
  simp only [layer5, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem verified5 : Certified 5 cards5 net5 fives5 sixes5 layer5 :=
  ⟨good5, lookup5, rises5, enum5, ⟨okCells5,okMasks5,okColors5,okLike5⟩, all5_5, all6_5, matches5⟩
def groups : List (List Nat) := [layer0,layer1,layer2,layer3,layer4,layer5]
def layers : List Nat := groups.flatten
end J.Cut.Projected.Batch3
end

section
namespace J.Cut.Projected.Batch3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem all_layers : ∀ d : Fin 7, d.val < 6 → ∃ C G B S out, out ∈ groups ∧ Certified d.val C G B S out := by
  intro d hd
  fin_cases d
  · exact ⟨_,_,_,_,_,List.mem_cons_self,verified0⟩
  · exact ⟨_,_,_,_,_,List.mem_cons_of_mem _ (List.mem_cons_self),verified1⟩
  · exact ⟨_,_,_,_,_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)),verified2⟩
  · exact ⟨_,_,_,_,_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))),verified3⟩
  · exact ⟨_,_,_,_,_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))),verified4⟩
  · exact ⟨_,_,_,_,_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))),verified5⟩
  · simp at hd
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
def y0 : Mat := [[87436],[83341],[86806],[83278],[82774],[50518]]
def y1 : Mat := [[124181],[83861],[120086],[116054],[83798],[83294]]
def y2 : Mat := [[120708],[116613],[119070],[116550],[115038],[18270]]
def y3 : Mat := [[120716],[116621],[119582],[116558],[115550],[51038]]
def y4 : Mat := [[120724],[116629],[120094],[116566],[116062],[83806]]
def y5 : Mat := [[156429],[51597],[152334],[148302],[51534],[50022]]
def y6 : Mat := [[156949],[84373],[152854],[148822],[84310],[83302]]
def y7 : Mat := [[157469],[117149],[153374],[149342],[117086],[116582]]
def y8 : Mat := [[153988],[149893],[151846],[149830],[147814],[18790]]
def y9 : Mat := [[153996],[149901],[152358],[149838],[148326],[51558]]
def y10 : Mat := [[188677],[19333],[184582],[180550],[19270],[16750]]
def y11 : Mat := [[189252],[185220],[56196],[189189],[188685],[181125],[52101],[19341],[185094],[184590],[53550],[181062],[52038],[180558],[19278],[49518],[17262]]
def y12 : Mat := [[189197],[52109],[185102],[181070],[52046],[50030]]
def y13 : Mat := [[189764],[185732],[88964],[189701],[188693],[181637],[84869],[19349],[185606],[184598],[86318],[181574],[84806],[180566],[19286],[82286],[17774]]
def y14 : Mat := [[189717],[84885],[185622],[181590],[84822],[83310]]
def y15 : Mat := [[190276],[186244],[121732],[190213],[188701],[182149],[117637],[19357],[186118],[184606],[119086],[182086],[117574],[180574],[19294],[115054],[18286]]
def y16 : Mat := [[190788],[186756],[154500],[190725],[188709],[182661],[150405],[19365],[186630],[184614],[151854],[182598],[150342],[180582],[19302],[147822],[18798]]
def y18 : Mat := [[187268],[183173],[184622],[183110],[180590],[19310]]
def y31 : Mat := [[155917,83341],[156421,86806],[156421,83278],[151822,83278],[156484,82774],[155917,50518],[51589,50518]]
def y32 : Mat := [[148357,188677],[51589,188677],[151822,188677],[53542,188677],[18766,19333],[17254,19333],[148294,184582],[51526,184582]]
def y33 : Mat := [[156996,120708],[156933,116613],[151830,116613],[155925,119070],[84357,119070],[152838,116550],[18837,18270]]
def y34 : Mat := [[156996,156429],[88452,51597],[151830,51597],[152964,152334],[84357,152334],[148869,148302],[86310,50022]]
def y35 : Mat := [[152964,189252],[88452,189252],[148869,189189],[84357,189189],[151830,188685],[86310,188685],[151830,52101],[86310,52101],[18774,19341],[17766,19341],[148806,185094],[84294,185094],[148869,184590],[84357,184590]]
def y36 : Mat := [[152964,189197],[88452,189197],[151830,52109],[86310,52109],[148869,185102],[84357,185102]]
def y37 : Mat := [[156437,83861],[156941,120086],[157004,116054],[152342,116054],[84365,83798],[152342,83798],[157004,83294],[84365,83294]]
def y38 : Mat := [[157004,120716],[156941,116621],[152342,116621],[156437,119582],[84365,119582],[152846,116558],[51605,51038]]
def y39 : Mat := [[156437,116629],[156941,120094],[156941,116566],[152342,116566],[157004,116062],[156437,83806],[84365,83806]]
def y40 : Mat := [[84365,189764],[152342,189764],[148814,189764],[50534,189764],[148877,185732],[86822,88964],[152846,189701],[51605,188693],[152342,84869],[84302,84869],[82790,84869],[84365,184598],[148310,184598],[51542,184598]]
def y44 : Mat := [[153476,83861],[121220,120086],[153476,116054],[117125,116054],[157508,83798],[121220,83294],[151838,83294]]
def y45 : Mat := [[157508,156429],[121220,51597],[151838,51597],[153476,152334],[117125,152334],[149381,148302],[119078,50022]]
def y46 : Mat := [[157508,156949],[121220,84373],[151838,84373],[153476,152854],[117125,152854],[149381,148822],[119078,83302]]
def y47 : Mat := [[153476,189252],[121220,189252],[149381,189189],[117125,189189],[151838,188685],[119078,188685],[151838,52101],[119078,52101],[18782,19341],[18278,19341],[149318,185094],[117062,185094],[149381,184590],[117125,184590]]
def y48 : Mat := [[153476,189197],[121220,189197],[151838,52109],[119078,52109],[149381,185102],[117125,185102]]
def y49 : Mat := [[153476,189764],[121220,189764],[149381,189701],[117125,189701],[151838,188693],[119078,188693],[151838,84869],[119078,84869],[18782,19349],[18278,19349],[149318,185606],[117062,185606],[149381,184598],[117125,184598]]
def y51 : Mat := [[153484,83861],[121228,120086],[153484,116054],[117133,116054],[157516,83798],[121228,83294],[152350,83294]]
def y52 : Mat := [[157516,156949],[121228,84373],[152350,84373],[153484,152854],[117133,152854],[149389,148822],[119590,83302]]
def y53 : Mat := [[117133,190276],[152350,190276],[149326,190276],[51046,190276],[149389,186244],[119590,121732],[153358,190213],[51613,188701],[152350,117637],[117070,117637],[115558,117637],[117133,184606],[148318,184606],[51550,184606]]
def y59 : Mat := [[153988,189764],[149893,189701],[151846,188693],[151846,84869],[18790,19349],[149830,185606],[149893,184598]]
def y60 : Mat := [[149838,190788],[51558,190788],[149901,186756],[152358,154500],[149838,150405],[148326,150405],[148326,184614],[51558,184614]]
def y62 : Mat := [[189252,120708],[189189,116613],[184590,116613],[188685,119070],[52101,119070],[185094,116550],[19341,18270]]
def y63 : Mat := [[188685,51597],[189189,152334],[189252,148302],[184590,148302],[52101,51534],[184590,51534],[189252,50022],[52101,50022]]
def y64 : Mat := [[189764,189197],[88964,52109],[184598,52109],[185732,185102],[84869,185102],[181637,181070],[86318,50030]]
def y66 : Mat := [[189772,120716],[189709,116621],[185110,116621],[189205,119582],[84877,119582],[185614,116558],[52117,51038]]
def y67 : Mat := [[189205,116629],[189709,120094],[189709,116566],[185110,116566],[189772,116062],[189205,83806],[84877,83806]]
def y68 : Mat := [[189709,153988],[189205,153988],[185614,149893],[185110,149893],[84877,151846],[52117,151846]]
def y69 : Mat := [[189772,153996],[189709,149901],[185110,149901],[189205,152358],[84877,152358],[185614,149838],[52117,51558]]
def y70 : Mat := [[189709,190276],[189205,190276],[185614,186244],[185110,186244],[84877,121732],[52117,121732],[181582,182149],[181078,182149],[185614,117637],[185110,117637],[84877,184606],[52117,184606],[82798,119086],[50542,119086]]
def y71 : Mat := [[189709,190788],[189205,190788],[185614,186756],[185110,186756],[84877,154500],[52117,154500],[181582,182661],[181078,182661],[185614,150405],[185110,150405],[84877,184614],[52117,184614],[82798,151854],[50542,151854]]
def y75 : Mat := [[190276,153988],[190213,149893],[184606,149893],[188701,151846],[117637,151846],[186118,149830],[19357,18790]]
def y76 : Mat := [[190276,189197],[121732,52109],[184606,52109],[186244,185102],[117637,185102],[182149,181070],[119086,50030]]
def y79 : Mat := [[190221,153988],[189213,153988],[186126,149893],[185118,149893],[117645,151846],[52125,151846]]
def y80 : Mat := [[190284,153996],[190221,149901],[185118,149901],[189213,152358],[117645,152358],[186126,149838],[52125,51558]]
def y81 : Mat := [[190284,189717],[121740,84885],[185118,84885],[186252,185622],[117645,185622],[182157,181590],[119598,83310]]
def y82 : Mat := [[190221,190788],[189213,190788],[186126,186756],[185118,186756],[117645,154500],[52125,154500],[182094,182661],[181086,182661],[186126,150405],[185118,150405],[117645,184614],[52125,184614],[115566,151854],[51054,151854]]
def y87 : Mat := [[186756,116054],[154500,116054],[186756,83798],[154500,83798],[186756,83294],[154500,83294]]
def y88 : Mat := [[190788,189717],[154500,84885],[184614,84885],[186756,185622],[150405,185622],[182661,181590],[151854,83310]]
def y92 : Mat := [[186764,117149],[154508,153374],[186764,149342],[150413,149342],[190796,117086],[154508,116582],[185126,116582]]
def y93 : Mat := [[150413,187268],[52133,187268],[186638,187268],[185126,187268],[182606,183173],[181094,183173],[148334,184622],[51566,184622]]
def y111 : Mat := [[82766,153476,189252],[50006,153476,189252],[82766,121220,189252],[50006,121220,189252]]
def y112 : Mat := [[83278,84357,189189],[50518,151830,188685],[50518,151830,52101],[83278,84357,184590]]
def y113 : Mat := [[83278,153476,189764],[50518,153476,189764],[83278,121220,189764],[50518,121220,189764]]
def y114 : Mat := [[115534,152964,189252],[50014,88452,189252],[119566,84357,189189],[51085,151830,188685]]
def y115 : Mat := [[83845,156421,83278],[83845,151822,83278],[119062,155917,50518],[119062,51589,50518]]
def y116 : Mat := [[119062,51589,188677],[86302,51589,188677],[116101,151822,188677],[83845,151822,188677]]
def y117 : Mat := [[83853,156996,120708],[119574,156996,120708],[115542,151830,116613],[82782,84357,119070]]
def y118 : Mat := [[83853,156996,156429],[119574,156996,156429],[51030,151830,51597],[83790,84357,152334]]
def y119 : Mat := [[119574,84357,189189],[83790,84357,189189],[83853,151830,188685],[51030,151830,188685],[51030,151830,52101],[83790,84357,184590]]
def y120 : Mat := [[116109,152964,189197],[86814,88452,189197],[51030,151830,52109],[83790,84357,185102]]
def y121 : Mat := [[50526,121220,51597],[50526,151838,51597],[116046,153476,152334],[116046,117125,152334]]
def y122 : Mat := [[115542,153476,189252],[82782,121220,189252],[116046,117125,189189],[50526,151838,188685],[50526,151838,52101],[116046,117125,184590]]
def y123 : Mat := [[83853,153476,189197],[119574,121220,189197],[50526,151838,52109],[116046,117125,185102]]
def y124 : Mat := [[83853,153476,189764],[116046,153476,189764],[119574,121220,189764],[50526,121220,189764],[82782,151838,84869],[115542,117125,184598]]
def y126 : Mat := [[116046,189189,116613],[116046,184590,116613],[50526,188685,119070],[50526,52101,119070]]
def y127 : Mat := [[51030,188685,51597],[50526,188685,51597],[116046,189189,152334],[83790,189189,152334]]
def y132 : Mat := [[116054,185110,186244],[83294,84877,121732],[116054,185110,117637],[83294,84877,184606]]
def y133 : Mat := [[116558,117125,189189],[51038,151838,188685],[51038,151838,52101],[116558,117125,184590]]
def y134 : Mat := [[116621,153476,189764],[119582,121220,189764],[116558,117125,189701],[51038,151838,188693]]
def y135 : Mat := [[116566,117125,189701],[83806,151838,188693],[83806,151838,84869],[116566,117125,184598]]
def y136 : Mat := [[116566,117133,190276],[83806,152350,190276],[116062,152350,117637],[116062,117133,184606]]
def y137 : Mat := [[152334,84357,189189],[51597,151830,188685],[50022,86310,52101],[148302,148869,184590]]
def y139 : Mat := [[152342,153476,116054],[152342,117125,116054],[84365,121220,83294],[84365,151838,83294]]
def y140 : Mat := [[148814,149381,189189],[152342,117125,189189],[84365,151838,188685],[50534,119078,188685],[50534,119078,52101],[148814,149381,184590]]
def y141 : Mat := [[152342,153476,189197],[84365,121220,189197],[50534,119078,52109],[148814,149381,185102]]
def y144 : Mat := [[84365,190276,153988],[51605,190276,153988],[152846,190276,153988],[152342,190276,153988]]
def y145 : Mat := [[84365,190276,189197],[152342,190276,189197],[50534,121732,52109],[148814,186244,185102]]
def y147 : Mat := [[152854,189709,190276],[84373,189205,190276],[148822,185110,186244],[83302,84877,121732]]
def y148 : Mat := [[148822,185110,186756],[83302,84877,154500],[148822,185110,150405],[83302,84877,184614]]
def y149 : Mat := [[153476,152342,116621],[121220,84365,119582],[117125,152846,116558],[151838,51605,51038]]
def y150 : Mat := [[157508,156941,116566],[117125,152342,116566],[157508,156437,83806],[151838,84365,83806]]
def y151 : Mat := [[121220,84365,189764],[153476,152342,189764],[117125,152846,189701],[151838,51605,188693],[119078,82790,84869],[149381,148310,184598]]
def y155 : Mat := [[153476,189709,116621],[121220,189205,119582],[117125,185614,116558],[151838,52117,51038]]
def y156 : Mat := [[153476,189205,116629],[121220,189709,120094],[117125,185110,116566],[151838,84877,83806]]
def y158 : Mat := [[117133,153988,189764],[152350,153988,189764],[149326,149893,189701],[51046,151846,188693]]
def y159 : Mat := [[149389,189764,189197],[117133,189764,189197],[152350,189764,189197],[119590,189764,189197]]
def y160 : Mat := [[117133,189709,116566],[117133,185110,116566],[152350,189205,83806],[152350,84877,83806]]
def y161 : Mat := [[117133,189709,153988],[152350,189205,153988],[149326,185614,149893],[51046,52117,151846]]
def y162 : Mat := [[149326,185614,186756],[117133,185110,186756],[152350,84877,154500],[51046,52117,154500],[149326,185614,150405],[51046,52117,184614]]
def y165 : Mat := [[117133,186756,116054],[152350,154500,83294]]
def y169 : Mat := [[149334,149901,186756],[148830,149901,186756],[116070,152358,154500],[83814,152358,154500]]
def y170 : Mat := [[152862,189709,153988],[117141,189205,153988],[149334,185110,149893],[83814,84877,151846]]
def y171 : Mat := [[149334,189709,149901],[149334,185110,149901],[83814,189205,152358],[83814,84877,152358]]
def y172 : Mat := [[152862,189709,190276],[149334,189709,190276],[117141,189205,190276],[83814,189205,190276],[117078,185110,117637],[84318,84877,184606]]
def y173 : Mat := [[117078,189709,190788],[84318,189205,190788],[149334,185110,186756],[83814,84877,154500],[149334,185110,150405],[83814,84877,184614]]
def y177 : Mat := [[153366,190221,153988],[84381,189213,153988],[148830,185118,149893],[116070,117645,151846]]
def y178 : Mat := [[117141,190284,153996],[152862,190284,153996],[148830,185118,149901],[116070,117645,152358]]
def y179 : Mat := [[117141,190284,189717],[152862,190284,189717],[84318,185118,84885],[117078,117645,185622]]
def y180 : Mat := [[117141,185118,186756],[148830,185118,186756],[152862,117645,154500],[116070,117645,154500],[148830,185118,150405],[116070,117645,184614]]
def y183 : Mat := [[83814,154500,84885],[83814,184614,84885],[149334,186756,185622],[149334,150405,185622]]
def y192 : Mat := [[149342,189709,190276],[116582,189709,190276],[149342,189205,190276],[116582,189205,190276]]
def y193 : Mat := [[149342,185118,186756],[116582,117645,154500],[149342,185118,150405],[116582,117645,184614]]
def y196 : Mat := [[149901,185118,186756],[152358,117645,154500],[149838,186126,150405],[51558,52125,184614]]
def y197 : Mat := [[149846,190221,190788],[84326,189213,190788],[149909,185118,186756],[152870,117645,154500]]
def y198 : Mat := [[149854,189709,190788],[117094,189709,190788],[149854,189205,190788],[117094,189205,190788]]
def y201 : Mat := []
def y202 : Mat := []
def y203 : Mat := [[189189,152342,116566],[188685,84365,83806]]
def y204 : Mat := [[188685,151838,51597],[189189,117125,152334],[184590,149381,148302],[52101,119078,50022]]
def y207 : Mat := [[189764,152342,116054],[184598,84365,83798],[84869,152342,83798],[189764,84365,83294]]
def y208 : Mat := [[189764,152342,116621],[189764,84365,119582],[189701,152846,116558],[188693,51605,51038]]
def y209 : Mat := []
def y211 : Mat := [[189764,153476,116054],[184598,117125,116054],[189764,121220,83294],[84869,151838,83294]]
def y212 : Mat := [[189764,153476,189197],[189764,121220,189197]]
def y213 : Mat := [[189764,117133,116054],[184598,117133,116054],[189764,152350,83294],[84869,152350,83294]]
def y214 : Mat := [[189205,153476,83861],[189709,121220,120086],[185110,117125,116054],[84877,151838,83294]]
def y215 : Mat := [[189205,121220,84373],[189709,153476,152854],[185110,149381,148822],[84877,119078,83302]]
def y216 : Mat := [[189772,153484,116054],[185110,117133,116054],[189772,121228,83294],[84877,152350,83294]]
def y217 : Mat := [[189205,152350,84373],[189709,117133,152854],[185110,149389,148822],[84877,119590,83302]]
def y218 : Mat := [[189709,117133,190276],[189205,152350,190276],[185110,149389,186244],[84877,119590,121732],[185614,117070,117637],[52117,51550,184606]]
def y221 : Mat := [[190276,152342,116566],[117637,152342,116566],[190276,84365,83806],[184606,84365,83806]]
def y222 : Mat := []
def y223 : Mat := [[190276,152350,84373],[190276,117133,152854],[186244,149389,148822],[121732,119590,83302]]
def y227 : Mat := [[190276,189709,116566],[117637,185110,116566],[190276,189205,83806],[184606,84877,83806]]
def y228 : Mat := [[190276,189709,153988],[190276,189205,153988]]
def y233 : Mat := [[185630,186764,149342],[185630,150413,149342],[117653,154508,116582],[117653,185126,116582]]
def y234 : Mat := [[186134,150413,187268],[185630,150413,187268],[117653,185126,187268],[84893,185126,187268]]
def y240 : Mat := []
def y242 : Mat := [[186756,185110,149901],[154500,84877,152358],[150405,185614,149838],[184614,52117,51558]]
def y245 : Mat := []
def y292 : Mat := [[82766,82766,153476,189252],[50006,50006,153476,189252],[82766,82766,121220,189252],[50006,50006,121220,189252]]
def y293 : Mat := [[83278,83278,153476,189764],[50518,50518,153476,189764],[83278,83278,121220,189764],[50518,50518,121220,189764]]
def y296 : Mat := [[119574,119574,84357,189189],[83790,83790,84357,189189],[83853,83853,151830,188685],[51030,51030,151830,188685],[51030,51030,151830,52101],[83790,83790,84357,184590]]
def y297 : Mat := [[116109,116109,152964,189197],[86814,86814,88452,189197],[51030,51030,151830,52109],[83790,83790,84357,185102]]
def y298 : Mat := [[115542,115542,153476,189252],[82782,82782,121220,189252],[116046,116046,117125,189189],[50526,50526,151838,188685],[50526,50526,151838,52101],[116046,116046,117125,184590]]
def y299 : Mat := [[83853,83853,153476,189197],[119574,119574,121220,189197],[50526,50526,151838,52109],[116046,116046,117125,185102]]
def y300 : Mat := [[83853,83853,153476,189764],[116046,116046,153476,189764],[119574,119574,121220,189764],[50526,50526,121220,189764],[82782,82782,151838,84869],[115542,115542,117125,184598]]
def y302 : Mat := [[51030,51030,188685,51597],[50526,50526,188685,51597],[116046,116046,189189,152334],[83790,83790,189189,152334]]
def y307 : Mat := [[50526,188685,151838,51597],[116046,189189,117125,152334]]
def y308 : Mat := [[116054,189764,117133,116054],[116054,184598,117133,116054],[83294,189764,152350,83294],[83294,84869,152350,83294]]
def y311 : Mat := []
def y313 : Mat := [[116566,190276,152342,116566],[116566,117637,152342,116566],[83806,190276,84365,83806],[83806,184606,84365,83806]]
def y314 : Mat := [[156421,83845,156421,83278],[151822,83845,151822,83278],[155917,119062,155917,50518],[51589,119062,51589,50518]]
def y315 : Mat := [[51589,119062,51589,188677],[51589,86302,51589,188677],[151822,116101,151822,188677],[151822,83845,151822,188677]]
def y318 : Mat := [[51597,51030,188685,51597],[51597,50526,188685,51597],[152334,116046,189189,152334],[152334,83790,189189,152334]]
def y320 : Mat := [[152964,115534,152964,189252],[88452,50014,88452,189252],[84357,119566,84357,189189],[151830,51085,151830,188685]]
def y321 : Mat := [[156996,83853,156996,120708],[156996,119574,156996,120708],[151830,115542,151830,116613],[84357,82782,84357,119070]]
def y322 : Mat := [[156996,83853,156996,156429],[156996,119574,156996,156429],[151830,51030,151830,51597],[84357,83790,84357,152334]]
def y323 : Mat := [[84357,119574,84357,189189],[84357,83790,84357,189189],[151830,83853,151830,188685],[151830,51030,151830,188685],[151830,51030,151830,52101],[84357,83790,84357,184590]]
def y324 : Mat := []
def y325 : Mat := [[152342,152342,153476,189197],[84365,84365,121220,189197],[50534,50534,119078,52109],[148814,148814,149381,185102]]
def y328 : Mat := [[152342,153476,152342,116621],[84365,121220,84365,119582],[152846,117125,152846,116558],[51605,151838,51605,51038]]
def y329 : Mat := [[156941,157508,156941,116566],[152342,117125,152342,116566],[156437,157508,156437,83806],[84365,151838,84365,83806]]
def y330 : Mat := [[84365,121220,84365,189764],[152342,153476,152342,189764],[152846,117125,152846,189701],[51605,151838,51605,188693],[82790,119078,82790,84869],[148310,149381,148310,184598]]
def y332 : Mat := [[152342,189764,152342,116054],[84365,184598,84365,83798],[152342,84869,152342,83798],[84365,189764,84365,83294]]
def y334 : Mat := [[152342,189764,153476,116054],[84365,189764,121220,83294]]
def y335 : Mat := [[152342,189764,153476,189197],[84365,189764,121220,189197]]
def y337 : Mat := [[121220,50526,121220,51597],[151838,50526,151838,51597],[153476,116046,153476,152334],[117125,116046,117125,152334]]
def y338 : Mat := [[153476,116621,153476,189764],[121220,119582,121220,189764],[117125,116558,117125,189701],[151838,51038,151838,188693]]
def y339 : Mat := [[153476,152342,153476,116054],[117125,152342,117125,116054],[121220,84365,121220,83294],[151838,84365,151838,83294]]
def y340 : Mat := [[149381,148814,149381,189189],[117125,152342,117125,189189],[151838,84365,151838,188685],[119078,50534,119078,188685],[119078,50534,119078,52101],[149381,148814,149381,184590]]
def y342 : Mat := []
def y343 : Mat := [[117125,189189,152342,116566],[151838,188685,84365,83806]]
def y344 : Mat := [[151838,188685,151838,51597],[117125,189189,117125,152334],[149381,184590,149381,148302],[119078,52101,119078,50022]]
def y345 : Mat := [[153476,189764,152342,116621],[121220,189764,84365,119582],[117125,189701,152846,116558],[151838,188693,51605,51038]]
def y346 : Mat := []
def y347 : Mat := [[153476,189764,153476,116054],[117125,184598,117125,116054],[121220,189764,121220,83294],[151838,84869,151838,83294]]
def y348 : Mat := [[121220,189205,121220,84373],[153476,189709,153476,152854],[149381,185110,149381,148822],[119078,84877,119078,83302]]
def y349 : Mat := [[117133,116566,117133,190276],[152350,83806,152350,190276],[152350,116062,152350,117637],[117133,116062,117133,184606]]
def y353 : Mat := [[153484,189772,153484,116054],[117133,185110,117133,116054],[121228,189772,121228,83294],[152350,84877,152350,83294]]
def y354 : Mat := [[152350,189205,152350,84373],[117133,189709,117133,152854],[149389,185110,149389,148822],[119590,84877,119590,83302]]
def y355 : Mat := [[117133,189709,117133,190276],[152350,189205,152350,190276],[149389,185110,149389,186244],[119590,84877,119590,121732],[117070,185614,117070,117637],[51550,52117,51550,184606]]
def y357 : Mat := [[117133,190276,189709,116566],[152350,190276,189205,83806]]
def y358 : Mat := [[117133,190276,189709,153988],[152350,190276,189205,153988]]
def y365 : Mat := [[149334,149334,149901,186756],[148830,148830,149901,186756],[116070,116070,152358,154500],[83814,83814,152358,154500]]
def y366 : Mat := [[152862,152862,189709,153988],[117141,117141,189205,153988],[149334,149334,185110,149893],[83814,83814,84877,151846]]
def y367 : Mat := [[152862,152862,189709,190276],[149334,149334,189709,190276],[117141,117141,189205,190276],[83814,83814,189205,190276],[117078,117078,185110,117637],[84318,84318,84877,184606]]
def y368 : Mat := [[117078,117078,189709,190788],[84318,84318,189205,190788],[149334,149334,185110,186756],[83814,83814,84877,154500],[149334,149334,185110,150405],[83814,83814,84877,184614]]
def y371 : Mat := [[153366,153366,190221,153988],[84381,84381,189213,153988],[148830,148830,185118,149893],[116070,116070,117645,151846]]
def y373 : Mat := [[117141,117141,185118,186756],[148830,148830,185118,186756],[152862,152862,117645,154500],[116070,116070,117645,154500],[148830,148830,185118,150405],[116070,116070,117645,184614]]
def y383 : Mat := [[149334,186756,185110,149901],[83814,154500,84877,152358]]
def y386 : Mat := [[149342,149342,189709,190276],[116582,116582,189709,190276],[149342,149342,189205,190276],[116582,116582,189205,190276]]
def y390 : Mat := [[149901,149334,149901,186756],[149901,148830,149901,186756],[152358,116070,152358,154500],[152358,83814,152358,154500]]
def y393 : Mat := [[149854,149854,189709,190788],[117094,117094,189709,190788],[149854,149854,189205,190788],[117094,117094,189205,190788]]
def y394 : Mat := [[189189,83278,84357,189189],[188685,50518,151830,188685],[52101,50518,151830,52101],[184590,83278,84357,184590]]
def y395 : Mat := [[188685,51030,151830,51597],[189189,83790,84357,152334]]
def y396 : Mat := [[189189,116046,189189,116613],[184590,116046,184590,116613],[188685,50526,188685,119070],[52101,50526,52101,119070]]
def y397 : Mat := [[189189,116558,117125,189189],[188685,51038,151838,188685],[52101,51038,151838,52101],[184590,116558,117125,184590]]
def y398 : Mat := [[189189,152334,84357,189189],[188685,51597,151830,188685],[52101,50022,86310,52101],[184590,148302,148869,184590]]
def y399 : Mat := []
def y400 : Mat := []
def y404 : Mat := [[189701,116566,117125,189701],[188693,83806,151838,188693],[84869,83806,151838,84869],[184598,116566,117125,184598]]
def y407 : Mat := [[189764,117133,153988,189764],[189764,152350,153988,189764],[189701,149326,149893,189701],[188693,51046,151846,188693]]
def y408 : Mat := [[189764,149389,189764,189197],[189764,117133,189764,189197],[189764,152350,189764,189197],[189764,119590,189764,189197]]
def y411 : Mat := []
def y412 : Mat := [[189709,152854,189709,190276],[189205,84373,189205,190276],[185110,148822,185110,186244],[84877,83302,84877,121732]]
def y413 : Mat := [[189709,153476,189709,116621],[189205,121220,189205,119582],[185614,117125,185614,116558],[52117,151838,52117,51038]]
def y414 : Mat := [[189205,153476,189205,116629],[189709,121220,189709,120094],[185110,117125,185110,116566],[84877,151838,84877,83806]]
def y415 : Mat := [[189709,117133,189709,116566],[185110,117133,185110,116566],[189205,152350,189205,83806],[84877,152350,84877,83806]]
def y416 : Mat := [[189709,117133,189709,153988],[189205,152350,189205,153988],[185614,149326,185614,149893],[52117,51046,52117,151846]]
def y417 : Mat := [[185614,149326,185614,186756],[185110,117133,185110,186756],[84877,152350,84877,154500],[52117,51046,52117,154500],[185614,149326,185614,150405],[52117,51046,52117,184614]]
def y418 : Mat := [[185110,117133,186756,116054],[84877,152350,154500,83294]]
def y419 : Mat := [[189709,149334,189709,149901],[185110,149334,185110,149901],[189205,83814,189205,152358],[84877,83814,84877,152358]]
def y420 : Mat := [[189205,189205,153476,83861],[189709,189709,121220,120086],[185110,185110,117125,116054],[84877,84877,151838,83294]]
def y421 : Mat := []
def y422 : Mat := [[189205,190276,152350,84373],[189709,190276,117133,152854],[185110,186244,149389,148822],[84877,121732,119590,83302]]
def y424 : Mat := [[189709,190276,189709,116566],[185110,117637,185110,116566],[189205,190276,189205,83806],[84877,184606,84877,83806]]
def y426 : Mat := []
def y428 : Mat := [[185110,186756,185110,149901],[84877,154500,84877,152358],[185614,150405,185614,149838],[52117,184614,52117,51558]]
def y433 : Mat := []
def y434 : Mat := [[186244,116054,185110,186244],[121732,83294,84877,121732],[117637,116054,185110,117637],[184606,83294,84877,184606]]
def y435 : Mat := [[190276,84365,190276,153988],[190276,51605,190276,153988],[190276,152846,190276,153988],[190276,152342,190276,153988]]
def y436 : Mat := [[190276,84365,190276,189197],[190276,152342,190276,189197],[121732,50534,121732,52109],[186244,148814,186244,185102]]
def y441 : Mat := []
def y447 : Mat := [[190284,117141,190284,153996],[190284,152862,190284,153996],[185118,148830,185118,149901],[117645,116070,117645,152358]]
def y448 : Mat := [[190284,117141,190284,189717],[190284,152862,190284,189717],[185118,84318,185118,84885],[117645,117078,117645,185622]]
def y449 : Mat := [[185118,117141,185118,186756],[185118,148830,185118,186756],[117645,152862,117645,154500],[117645,116070,117645,154500],[185118,148830,185118,150405],[117645,116070,117645,184614]]
def y451 : Mat := [[190221,149846,190221,190788],[189213,84326,189213,190788],[185118,149909,185118,186756],[117645,152870,117645,154500]]
def y452 : Mat := []
def y464 : Mat := [[186756,148822,185110,186756],[154500,83302,84877,154500],[150405,148822,185110,150405],[184614,83302,84877,184614]]
def y467 : Mat := [[186756,148830,185118,149901],[154500,116070,117645,152358]]
def y469 : Mat := [[154500,83814,154500,84885],[184614,83814,184614,84885],[186756,149334,186756,185622],[150405,149334,150405,185622]]
def y470 : Mat := [[186756,149342,185118,186756],[154500,116582,117645,154500],[150405,149342,185118,150405],[184614,116582,117645,184614]]
def y471 : Mat := [[186756,149901,185118,186756],[154500,152358,117645,154500],[150405,149838,186126,150405],[184614,51558,52125,184614]]
def y474 : Mat := []
def y475 : Mat := []
def y477 : Mat := [[186764,185630,186764,149342],[150413,185630,150413,149342],[154508,117653,154508,116582],[185126,117653,185126,116582]]
def y478 : Mat := [[150413,186134,150413,187268],[150413,185630,150413,187268],[185126,117653,185126,187268],[185126,84893,185126,187268]]
def y536 : Mat := [[83278,156421,83845,156421,83278],[83278,151822,83845,151822,83278],[50518,155917,119062,155917,50518],[50518,51589,119062,51589,50518]]
def y537 : Mat := [[83278,189189,83278,84357,189189],[50518,188685,50518,151830,188685],[50518,52101,50518,151830,52101],[83278,184590,83278,84357,184590]]
def y538 : Mat := [[115534,152964,115534,152964,189252],[50014,88452,50014,88452,189252],[119566,84357,119566,84357,189189],[51085,151830,51085,151830,188685]]
def y540 : Mat := [[119062,51589,119062,51589,188677],[86302,51589,86302,51589,188677],[116101,151822,116101,151822,188677],[83845,151822,83845,151822,188677]]
def y543 : Mat := [[50526,50526,188685,151838,51597],[116046,116046,189189,117125,152334]]
def y545 : Mat := []
def y547 : Mat := [[83853,156996,83853,156996,120708],[119574,156996,83853,156996,120708],[83853,156996,119574,156996,120708],[119574,156996,119574,156996,120708],[115542,151830,115542,151830,116613],[82782,84357,82782,84357,119070]]
def y548 : Mat := [[83853,156996,83853,156996,156429],[119574,156996,83853,156996,156429],[83853,156996,119574,156996,156429],[119574,156996,119574,156996,156429],[51030,151830,51030,151830,51597],[83790,84357,83790,84357,152334]]
def y549 : Mat := []
def y551 : Mat := [[51030,188685,51030,151830,51597],[83790,189189,83790,84357,152334]]
def y552 : Mat := [[116046,189189,116046,189189,116613],[116046,184590,116046,184590,116613],[50526,188685,50526,188685,119070],[50526,52101,50526,52101,119070]]
def y553 : Mat := []
def y558 : Mat := [[116054,152342,189764,153476,116054],[83294,84365,189764,121220,83294]]
def y559 : Mat := [[116054,153476,152342,153476,116054],[116054,117125,152342,117125,116054],[83294,121220,84365,121220,83294],[83294,151838,84365,151838,83294]]
def y560 : Mat := [[116054,185110,117133,186756,116054],[83294,84877,152350,154500,83294]]
def y561 : Mat := [[83861,189205,189205,153476,83861],[120086,189709,189709,121220,120086],[116054,185110,185110,117125,116054],[83294,84877,84877,151838,83294]]
def y562 : Mat := [[116054,186244,116054,185110,186244],[83294,121732,83294,84877,121732],[116054,117637,116054,185110,117637],[83294,184606,83294,84877,184606]]
def y563 : Mat := [[116613,189189,116046,189189,116613],[116613,184590,116046,184590,116613],[119070,188685,50526,188685,119070],[119070,52101,50526,52101,119070]]
def y564 : Mat := [[116621,152342,153476,152342,116621],[119582,84365,121220,84365,119582],[116558,152846,117125,152846,116558],[51038,51605,151838,51605,51038]]
def y565 : Mat := [[116621,189709,153476,189709,116621],[119582,189205,121220,189205,119582],[116558,185614,117125,185614,116558],[51038,52117,151838,52117,51038]]
def y566 : Mat := [[116566,117125,189189,152342,116566],[83806,151838,188685,84365,83806]]
def y568 : Mat := [[116566,117133,190276,189709,116566],[83806,152350,190276,189205,83806]]
def y569 : Mat := [[116566,189701,116566,117125,189701],[83806,188693,83806,151838,188693],[83806,84869,83806,151838,84869],[116566,184598,116566,117125,184598]]
def y570 : Mat := [[116629,189205,153476,189205,116629],[120094,189709,121220,189709,120094],[116566,185110,117125,185110,116566],[83806,84877,151838,84877,83806]]
def y571 : Mat := [[116566,189709,117133,189709,116566],[116566,185110,117133,185110,116566],[83806,189205,152350,189205,83806],[83806,84877,152350,84877,83806]]
def y572 : Mat := [[51589,51589,119062,51589,188677],[51589,51589,86302,51589,188677],[151822,151822,116101,151822,188677],[151822,151822,83845,151822,188677]]
def y574 : Mat := [[51597,51030,51030,188685,51597],[51597,50526,50526,188685,51597],[152334,116046,116046,189189,152334],[152334,83790,83790,189189,152334]]
def y575 : Mat := [[51597,50526,188685,151838,51597],[152334,116046,189189,117125,152334]]
def y576 : Mat := [[51597,121220,50526,121220,51597],[51597,151838,50526,151838,51597],[152334,153476,116046,153476,152334],[152334,117125,116046,117125,152334]]
def y577 : Mat := [[51597,151838,188685,151838,51597],[152334,117125,189189,117125,152334],[148302,149381,184590,149381,148302],[50022,119078,52101,119078,50022]]
def y578 : Mat := [[51597,188685,51030,151830,51597],[152334,189189,83790,84357,152334]]
def y579 : Mat := [[152334,189189,152334,84357,189189],[51597,188685,51597,151830,188685],[50022,52101,50022,86310,52101],[148302,184590,148302,148869,184590]]
def y580 : Mat := [[152964,116109,116109,152964,189197],[88452,86814,86814,88452,189197],[151830,51030,51030,151830,52109],[84357,83790,83790,84357,185102]]
def y581 : Mat := []
def y585 : Mat := [[152342,152342,189764,153476,116054],[84365,84365,189764,121220,83294]]
def y588 : Mat := []
def y589 : Mat := [[152342,117125,189189,152342,116566],[84365,151838,188685,84365,83806]]
def y590 : Mat := [[152342,153476,189764,152342,116621],[84365,121220,189764,84365,119582],[152846,117125,189701,152846,116558],[51605,151838,188693,51605,51038]]
def y591 : Mat := []
def y593 : Mat := []
def y596 : Mat := []
def y597 : Mat := [[84365,190276,84365,190276,153988],[152342,190276,84365,190276,153988],[51605,190276,51605,190276,153988],[152846,190276,152846,190276,153988],[84365,190276,152342,190276,153988],[152342,190276,152342,190276,153988]]
def y603 : Mat := [[84373,121220,189205,121220,84373],[152854,153476,189709,153476,152854],[148822,149381,185110,149381,148822],[83302,119078,84877,119078,83302]]
def y604 : Mat := [[84373,152350,189205,152350,84373],[152854,117133,189709,117133,152854],[148822,149389,185110,149389,148822],[83302,119590,84877,119590,83302]]
def y605 : Mat := [[153476,82766,82766,153476,189252],[153476,50006,50006,153476,189252],[121220,82766,82766,121220,189252],[121220,50006,50006,121220,189252]]
def y606 : Mat := [[153476,83278,83278,153476,189764],[153476,50518,50518,153476,189764],[121220,83278,83278,121220,189764],[121220,50518,50518,121220,189764]]
def y607 : Mat := [[151838,50526,188685,151838,51597],[117125,116046,189189,117125,152334]]
def y608 : Mat := [[157508,156941,157508,156941,116566],[117125,152342,117125,152342,116566],[157508,156437,157508,156437,83806],[151838,84365,151838,84365,83806]]
def y609 : Mat := [[153476,152342,189764,153476,116054],[121220,84365,189764,121220,83294]]
def y610 : Mat := []
def y611 : Mat := [[153476,153476,189764,152342,116621],[121220,121220,189764,84365,119582],[117125,117125,189701,152846,116558],[151838,151838,188693,51605,51038]]
def y612 : Mat := []
def y613 : Mat := [[117125,189189,116558,117125,189189],[151838,188685,51038,151838,188685],[151838,52101,51038,151838,52101],[117125,184590,116558,117125,184590]]
def y614 : Mat := []
def y620 : Mat := [[117133,117133,190276,189709,116566],[152350,152350,190276,189205,83806]]
def y627 : Mat := [[149389,189764,149389,189764,189197],[117133,189764,117133,189764,189197],[152350,189764,117133,189764,189197],[117133,189764,152350,189764,189197],[152350,189764,152350,189764,189197],[119590,189764,119590,189764,189197]]
def y628 : Mat := [[117133,189709,117133,189709,153988],[152350,189205,152350,189205,153988],[149326,185614,149326,185614,149893],[51046,52117,51046,52117,151846]]
def y629 : Mat := [[117133,185110,117133,186756,116054],[152350,84877,152350,154500,83294]]
def y630 : Mat := []
def y631 : Mat := [[152350,189205,190276,152350,84373],[117133,189709,190276,117133,152854],[149389,185110,186244,149389,148822],[119590,84877,121732,119590,83302]]
def y632 : Mat := []
def y633 : Mat := []
def y636 : Mat := []
def y640 : Mat := [[149334,149334,186756,185110,149901],[83814,83814,154500,84877,152358]]
def y645 : Mat := []
def y647 : Mat := [[117141,190284,117141,190284,153996],[152862,190284,117141,190284,153996],[117141,190284,152862,190284,153996],[152862,190284,152862,190284,153996],[148830,185118,148830,185118,149901],[116070,117645,116070,117645,152358]]
def y648 : Mat := [[117141,190284,117141,190284,189717],[152862,190284,117141,190284,189717],[117141,190284,152862,190284,189717],[152862,190284,152862,190284,189717],[84318,185118,84318,185118,84885],[117078,117645,117078,117645,185622]]
def y649 : Mat := []
def y650 : Mat := [[148830,186756,148830,185118,149901],[116070,154500,116070,117645,152358]]
def y652 : Mat := [[83814,154500,83814,154500,84885],[83814,184614,83814,184614,84885],[149334,186756,149334,186756,185622],[149334,150405,149334,150405,185622]]
def y653 : Mat := []
def y658 : Mat := [[149342,186756,149342,185118,186756],[116582,154500,116582,117645,154500],[149342,150405,149342,185118,150405],[116582,184614,116582,117645,184614]]
def y659 : Mat := [[149342,186764,185630,186764,149342],[149342,150413,185630,150413,149342],[116582,154508,117653,154508,116582],[116582,185126,117653,185126,116582]]
def y660 : Mat := [[153988,117133,190276,189709,153988],[153988,152350,190276,189205,153988]]
def y662 : Mat := [[153988,189764,117133,153988,189764],[153988,189764,152350,153988,189764],[149893,189701,149326,149893,189701],[151846,188693,51046,151846,188693]]
def y663 : Mat := [[149901,149334,149334,149901,186756],[149901,148830,148830,149901,186756],[152358,116070,116070,152358,154500],[152358,83814,83814,152358,154500]]
def y664 : Mat := [[149901,149334,186756,185110,149901],[152358,83814,154500,84877,152358]]
def y665 : Mat := [[149901,189709,149334,189709,149901],[149901,185110,149334,185110,149901],[152358,189205,83814,189205,152358],[152358,84877,83814,84877,152358]]
def y666 : Mat := [[149901,185110,186756,185110,149901],[152358,84877,154500,84877,152358],[149838,185614,150405,185614,149838],[51558,52117,184614,52117,51558]]
def y667 : Mat := [[149901,186756,148830,185118,149901],[152358,154500,116070,117645,152358]]
def y668 : Mat := [[149901,186756,149901,185118,186756],[152358,154500,152358,117645,154500],[149838,150405,149838,186126,150405],[51558,184614,51558,52125,184614]]
def y669 : Mat := [[149846,190221,149846,190221,190788],[84326,189213,84326,189213,190788],[149909,185118,149909,185118,186756],[152870,117645,152870,117645,154500]]
def y670 : Mat := [[189189,119574,119574,84357,189189],[189189,83790,83790,84357,189189],[188685,83853,83853,151830,188685],[188685,51030,51030,151830,188685],[52101,51030,51030,151830,52101],[184590,83790,83790,84357,184590]]
def y671 : Mat := [[189252,115542,115542,153476,189252],[189252,82782,82782,121220,189252],[189189,116046,116046,117125,189189],[188685,50526,50526,151838,188685],[52101,50526,50526,151838,52101],[184590,116046,116046,117125,184590]]
def y672 : Mat := [[188685,51597,51030,188685,51597],[188685,51597,50526,188685,51597],[189189,152334,116046,189189,152334],[189189,152334,83790,189189,152334]]
def y674 : Mat := [[189189,84357,119574,84357,189189],[189189,84357,83790,84357,189189],[188685,151830,83853,151830,188685],[188685,151830,51030,151830,188685],[52101,151830,51030,151830,52101],[184590,84357,83790,84357,184590]]
def y675 : Mat := [[189189,149381,148814,149381,189189],[189189,117125,152342,117125,189189],[188685,151838,84365,151838,188685],[188685,119078,50534,119078,188685],[52101,119078,50534,119078,52101],[184590,149381,148814,149381,184590]]
def y676 : Mat := [[188685,188685,51030,151830,51597],[189189,189189,83790,84357,152334]]
def y677 : Mat := []
def y678 : Mat := []
def y679 : Mat := [[189197,83853,83853,153476,189197],[189197,119574,119574,121220,189197],[52109,50526,50526,151838,52109],[185102,116046,116046,117125,185102]]
def y680 : Mat := [[189197,152342,152342,153476,189197],[189197,84365,84365,121220,189197],[52109,50534,50534,119078,52109],[185102,148814,148814,149381,185102]]
def y681 : Mat := [[189197,152342,189764,153476,189197],[189197,84365,189764,121220,189197]]
def y683 : Mat := [[189197,190276,84365,190276,189197],[189197,190276,152342,190276,189197],[52109,121732,50534,121732,52109],[185102,186244,148814,186244,185102]]
def y684 : Mat := [[189764,83853,83853,153476,189764],[189764,116046,116046,153476,189764],[189764,119574,119574,121220,189764],[189764,50526,50526,121220,189764],[84869,82782,82782,151838,84869],[184598,115542,115542,117125,184598]]
def y685 : Mat := [[189764,116054,189764,117133,116054],[184598,116054,184598,117133,116054],[189764,83294,189764,152350,83294],[84869,83294,84869,152350,83294]]
def y686 : Mat := [[189764,84365,121220,84365,189764],[189764,152342,153476,152342,189764],[189701,152846,117125,152846,189701],[188693,51605,151838,51605,188693],[84869,82790,119078,82790,84869],[184598,148310,149381,148310,184598]]
def y687 : Mat := [[189764,152342,189764,152342,116054],[184598,84365,184598,84365,83798],[84869,152342,84869,152342,83798],[189764,84365,189764,84365,83294]]
def y688 : Mat := [[189764,153476,116621,153476,189764],[189764,121220,119582,121220,189764],[189701,117125,116558,117125,189701],[188693,151838,51038,151838,188693]]
def y689 : Mat := []
def y690 : Mat := [[189764,153476,189764,153476,116054],[184598,117125,184598,117125,116054],[189764,121220,189764,121220,83294],[84869,151838,84869,151838,83294]]
def y693 : Mat := []
def y696 : Mat := [[189772,153484,189772,153484,116054],[185110,117133,185110,117133,116054],[189772,121228,189772,121228,83294],[84877,152350,84877,152350,83294]]
def y697 : Mat := [[189709,117133,190276,189709,116566],[189205,152350,190276,189205,83806]]
def y700 : Mat := [[189709,152862,152862,189709,153988],[189205,117141,117141,189205,153988],[185110,149334,149334,185110,149893],[84877,83814,83814,84877,151846]]
def y701 : Mat := [[185110,149334,186756,185110,149901],[84877,83814,154500,84877,152358]]
def y702 : Mat := [[189709,149342,149342,189709,190276],[189709,116582,116582,189709,190276],[189205,149342,149342,189205,190276],[189205,116582,116582,189205,190276]]
def y703 : Mat := [[189709,149854,149854,189709,190788],[189709,117094,117094,189709,190788],[189205,149854,149854,189205,190788],[189205,117094,117094,189205,190788]]
def y704 : Mat := []
def y705 : Mat := [[189205,189205,190276,152350,84373],[189709,189709,190276,117133,152854],[185110,185110,186244,149389,148822],[84877,84877,121732,119590,83302]]
def y707 : Mat := []
def y711 : Mat := [[185110,186756,148822,185110,186756],[84877,154500,83302,84877,154500],[185110,150405,148822,185110,150405],[84877,184614,83302,84877,184614]]
def y714 : Mat := []
def y717 : Mat := [[84885,154500,83814,154500,84885],[84885,184614,83814,184614,84885],[185622,186756,149334,186756,185622],[185622,150405,149334,150405,185622]]
def y718 : Mat := [[190276,116566,190276,152342,116566],[117637,116566,117637,152342,116566],[190276,83806,190276,84365,83806],[184606,83806,184606,84365,83806]]
def y719 : Mat := [[190276,117133,116566,117133,190276],[190276,152350,83806,152350,190276],[117637,152350,116062,152350,117637],[184606,117133,116062,117133,184606]]
def y721 : Mat := [[190276,117133,189709,117133,190276],[190276,152350,189205,152350,190276],[186244,149389,185110,149389,186244],[121732,119590,84877,119590,121732],[117637,117070,185614,117070,117637],[184606,51550,52117,51550,184606]]
def y722 : Mat := [[190276,152862,152862,189709,190276],[190276,149334,149334,189709,190276],[190276,117141,117141,189205,190276],[190276,83814,83814,189205,190276],[117637,117078,117078,185110,117637],[184606,84318,84318,84877,184606]]
def y725 : Mat := [[190276,189709,152854,189709,190276],[190276,189205,84373,189205,190276],[186244,185110,148822,185110,186244],[121732,84877,83302,84877,121732]]
def y726 : Mat := []
def y727 : Mat := [[190276,189709,190276,189709,116566],[117637,185110,117637,185110,116566],[190276,189205,190276,189205,83806],[184606,84877,184606,84877,83806]]
def y731 : Mat := []
def y734 : Mat := [[190221,153366,153366,190221,153988],[189213,84381,84381,189213,153988],[185118,148830,148830,185118,149893],[117645,116070,116070,117645,151846]]
def y739 : Mat := []
def y747 : Mat := [[186134,150413,186134,150413,187268],[185630,150413,185630,150413,187268],[117653,185126,117653,185126,187268],[84893,185126,84893,185126,187268]]
def y757 : Mat := [[190788,117078,117078,189709,190788],[190788,84318,84318,189205,190788],[186756,149334,149334,185110,186756],[154500,83814,83814,84877,154500],[150405,149334,149334,185110,150405],[184614,83814,83814,84877,184614]]
def y758 : Mat := [[186756,117141,117141,185118,186756],[186756,148830,148830,185118,186756],[154500,152862,152862,117645,154500],[154500,116070,116070,117645,154500],[150405,148830,148830,185118,150405],[184614,116070,116070,117645,184614]]
def y759 : Mat := [[186756,149901,149334,149901,186756],[186756,149901,148830,149901,186756],[154500,152358,116070,152358,154500],[154500,152358,83814,152358,154500]]
def y761 : Mat := [[186756,185614,149326,185614,186756],[186756,185110,117133,185110,186756],[154500,84877,152350,84877,154500],[154500,52117,51046,52117,154500],[150405,185614,149326,185614,150405],[184614,52117,51046,52117,184614]]
def y763 : Mat := [[186756,185118,117141,185118,186756],[186756,185118,148830,185118,186756],[154500,117645,152862,117645,154500],[154500,117645,116070,117645,154500],[150405,185118,148830,185118,150405],[184614,117645,116070,117645,184614]]
def y767 : Mat := [[186756,186756,148830,185118,149901],[154500,154500,116070,117645,152358]]
def y768 : Mat := []
def y769 : Mat := []
def y776 : Mat := [[150413,150413,186134,150413,187268],[150413,150413,185630,150413,187268],[185126,185126,117653,185126,187268],[185126,185126,84893,185126,187268]]
def y867 : Mat := [[83845,83278,156421,83845,156421,83278],[83845,83278,151822,83845,151822,83278],[119062,50518,155917,119062,155917,50518],[119062,50518,51589,119062,51589,50518]]
def y871 : Mat := []
def y875 : Mat := []
def y877 : Mat := []
def y881 : Mat := [[116046,116613,189189,116046,189189,116613],[116046,116613,184590,116046,184590,116613],[50526,119070,188685,50526,188685,119070],[50526,119070,52101,50526,52101,119070]]
def y882 : Mat := [[50526,51597,121220,50526,121220,51597],[50526,51597,151838,50526,151838,51597],[116046,152334,153476,116046,153476,152334],[116046,152334,117125,116046,117125,152334]]
def y883 : Mat := [[51030,51597,188685,51030,151830,51597],[83790,152334,189189,83790,84357,152334]]
def y884 : Mat := [[116054,117133,185110,117133,186756,116054],[83294,152350,84877,152350,154500,83294]]
def y885 : Mat := []
def y886 : Mat := []
def y887 : Mat := [[116054,189764,152342,189764,152342,116054],[83798,184598,84365,184598,84365,83798],[83798,84869,152342,84869,152342,83798],[83294,189764,84365,189764,84365,83294]]
def y888 : Mat := [[116054,189764,153476,189764,153476,116054],[116054,184598,117125,184598,117125,116054],[83294,189764,121220,189764,121220,83294],[83294,84869,151838,84869,151838,83294]]
def y889 : Mat := [[116054,189772,153484,189772,153484,116054],[116054,185110,117133,185110,117133,116054],[83294,189772,121228,189772,121228,83294],[83294,84877,152350,84877,152350,83294]]
def y890 : Mat := []
def y891 : Mat := []
def y892 : Mat := []
def y893 : Mat := [[120708,83853,156996,83853,156996,120708],[120708,119574,156996,83853,156996,120708],[120708,83853,156996,119574,156996,120708],[120708,119574,156996,119574,156996,120708],[116613,115542,151830,115542,151830,116613],[119070,82782,84357,82782,84357,119070]]
def y894 : Mat := []
def y895 : Mat := []
def y896 : Mat := []
def y897 : Mat := []
def y898 : Mat := []
def y899 : Mat := [[116621,152342,153476,189764,152342,116621],[119582,84365,121220,189764,84365,119582],[116558,152846,117125,189701,152846,116558],[51038,51605,151838,188693,51605,51038]]
def y900 : Mat := []
def y901 : Mat := []
def y902 : Mat := [[116621,153476,153476,189764,152342,116621],[119582,121220,121220,189764,84365,119582],[116558,117125,117125,189701,152846,116558],[51038,151838,151838,188693,51605,51038]]
def y903 : Mat := [[116558,117125,189189,116558,117125,189189],[51038,151838,188685,51038,151838,188685],[51038,151838,52101,51038,151838,52101],[116558,117125,184590,116558,117125,184590]]
def y904 : Mat := []
def y905 : Mat := []
def y906 : Mat := [[116621,189764,153476,116621,153476,189764],[119582,189764,121220,119582,121220,189764],[116558,189701,117125,116558,117125,189701],[51038,188693,151838,51038,151838,188693]]
def y907 : Mat := [[116566,152342,117125,189189,152342,116566],[83806,84365,151838,188685,84365,83806]]
def y908 : Mat := []
def y909 : Mat := []
def y910 : Mat := [[116566,157508,156941,157508,156941,116566],[116566,117125,152342,117125,152342,116566],[83806,157508,156437,157508,156437,83806],[83806,151838,84365,151838,84365,83806]]
def y911 : Mat := []
def y912 : Mat := []
def y913 : Mat := []
def y914 : Mat := [[116566,190276,117133,116566,117133,190276],[83806,190276,152350,83806,152350,190276],[116062,117637,152350,116062,152350,117637],[116062,184606,117133,116062,117133,184606]]
def y915 : Mat := [[116566,190276,189709,190276,189709,116566],[116566,117637,185110,117637,185110,116566],[83806,190276,189205,190276,189205,83806],[83806,184606,84877,184606,84877,83806]]
def y917 : Mat := [[51597,50526,50526,188685,151838,51597],[152334,116046,116046,189189,117125,152334]]
def y919 : Mat := [[156429,83853,156996,83853,156996,156429],[156429,119574,156996,83853,156996,156429],[156429,83853,156996,119574,156996,156429],[156429,119574,156996,119574,156996,156429],[51597,51030,151830,51030,151830,51597],[152334,83790,84357,83790,84357,152334]]
def y920 : Mat := [[51597,51597,188685,51030,151830,51597],[152334,152334,189189,83790,84357,152334]]
def y921 : Mat := [[152334,152334,189189,152334,84357,189189],[51597,51597,188685,51597,151830,188685],[50022,50022,52101,50022,86310,52101],[148302,148302,184590,148302,148869,184590]]
def y922 : Mat := [[51597,151838,50526,188685,151838,51597],[152334,117125,116046,189189,117125,152334]]
def y923 : Mat := [[51597,188685,51597,51030,188685,51597],[51597,188685,51597,50526,188685,51597],[152334,189189,152334,116046,189189,152334],[152334,189189,152334,83790,189189,152334]]
def y924 : Mat := [[84357,83278,189189,83278,84357,189189],[151830,50518,188685,50518,151830,188685],[151830,50518,52101,50518,151830,52101],[84357,83278,184590,83278,84357,184590]]
def y926 : Mat := [[151830,51030,188685,51030,151830,51597],[84357,83790,189189,83790,84357,152334]]
def y927 : Mat := []
def y928 : Mat := [[151830,51597,188685,51030,151830,51597],[84357,152334,189189,83790,84357,152334]]
def y929 : Mat := [[84357,152334,189189,152334,84357,189189],[151830,51597,188685,51597,151830,188685],[86310,50022,52101,50022,86310,52101],[148869,148302,184590,148302,148869,184590]]
def y930 : Mat := [[84357,189189,119574,119574,84357,189189],[84357,189189,83790,83790,84357,189189],[151830,188685,83853,83853,151830,188685],[151830,188685,51030,51030,151830,188685],[151830,52101,51030,51030,151830,52101],[84357,184590,83790,83790,84357,184590]]
def y931 : Mat := [[151830,188685,188685,51030,151830,51597],[84357,189189,189189,83790,84357,152334]]
def y932 : Mat := []
def y934 : Mat := [[152342,116054,152342,189764,153476,116054],[84365,83294,84365,189764,121220,83294]]
def y935 : Mat := [[152342,116054,153476,152342,153476,116054],[152342,116054,117125,152342,117125,116054],[84365,83294,121220,84365,121220,83294],[84365,83294,151838,84365,151838,83294]]
def y939 : Mat := [[152342,152342,152342,189764,153476,116054],[84365,84365,84365,189764,121220,83294]]
def y949 : Mat := []
def y950 : Mat := []
def y951 : Mat := []
def y953 : Mat := [[148814,189189,149381,148814,149381,189189],[152342,189189,117125,152342,117125,189189],[84365,188685,151838,84365,151838,188685],[50534,188685,119078,50534,119078,188685],[50534,52101,119078,50534,119078,52101],[148814,184590,149381,148814,149381,184590]]
def y954 : Mat := []
def y956 : Mat := [[84365,189197,190276,84365,190276,189197],[152342,189197,190276,84365,190276,189197],[84365,189197,190276,152342,190276,189197],[152342,189197,190276,152342,190276,189197],[50534,52109,121732,50534,121732,52109],[148814,185102,186244,148814,186244,185102]]
def y957 : Mat := [[84365,189764,84365,121220,84365,189764],[152342,189764,152342,153476,152342,189764],[152846,189701,152846,117125,152846,189701],[51605,188693,51605,151838,51605,188693],[82790,84869,82790,119078,82790,84869],[148310,184598,148310,149381,148310,184598]]
def y958 : Mat := [[152342,189764,152342,189764,152342,116054],[84365,184598,84365,184598,84365,83798],[152342,84869,152342,84869,152342,83798],[84365,189764,84365,189764,84365,83294]]
def y959 : Mat := []
def y961 : Mat := []
def y963 : Mat := [[84373,152350,189205,190276,152350,84373],[152854,117133,189709,190276,117133,152854],[148822,149389,185110,186244,149389,148822],[83302,119590,84877,121732,119590,83302]]
def y964 : Mat := []
def y965 : Mat := []
def y966 : Mat := [[84373,189205,189205,190276,152350,84373],[152854,189709,189709,190276,117133,152854],[148822,185110,185110,186244,149389,148822],[83302,84877,84877,121732,119590,83302]]
def y967 : Mat := []
def y968 : Mat := [[148822,185110,186756,148822,185110,186756],[83302,84877,154500,83302,84877,154500],[148822,185110,150405,148822,185110,150405],[83302,84877,184614,83302,84877,184614]]
def y969 : Mat := []
def y970 : Mat := [[152854,190276,189709,152854,189709,190276],[84373,190276,189205,84373,189205,190276],[148822,186244,185110,148822,185110,186244],[83302,121732,84877,83302,84877,121732]]
def y971 : Mat := []
def y972 : Mat := [[151838,50526,50526,188685,151838,51597],[117125,116046,116046,189189,117125,152334]]
def y975 : Mat := [[153476,116054,152342,189764,153476,116054],[121220,83294,84365,189764,121220,83294]]
def y976 : Mat := [[153476,83861,189205,189205,153476,83861],[121220,120086,189709,189709,121220,120086],[117125,116054,185110,185110,117125,116054],[151838,83294,84877,84877,151838,83294]]
def y977 : Mat := [[153476,116621,152342,153476,152342,116621],[121220,119582,84365,121220,84365,119582],[117125,116558,152846,117125,152846,116558],[151838,51038,51605,151838,51605,51038]]
def y978 : Mat := [[153476,116621,189709,153476,189709,116621],[121220,119582,189205,121220,189205,119582],[117125,116558,185614,117125,185614,116558],[151838,51038,52117,151838,52117,51038]]
def y979 : Mat := [[117125,116566,117125,189189,152342,116566],[151838,83806,151838,188685,84365,83806]]
def y980 : Mat := [[117125,116566,189701,116566,117125,189701],[151838,83806,188693,83806,151838,188693],[151838,83806,84869,83806,151838,84869],[117125,116566,184598,116566,117125,184598]]
def y981 : Mat := [[153476,116629,189205,153476,189205,116629],[121220,120094,189709,121220,189709,120094],[117125,116566,185110,117125,185110,116566],[151838,83806,84877,151838,84877,83806]]
def y982 : Mat := [[153476,152342,152342,189764,153476,116054],[121220,84365,84365,189764,121220,83294]]
def y983 : Mat := [[117125,152342,117125,189189,152342,116566],[151838,84365,151838,188685,84365,83806]]
def y984 : Mat := [[153476,152342,153476,189764,152342,116621],[121220,84365,121220,189764,84365,119582],[117125,152846,117125,189701,152846,116558],[151838,51605,151838,188693,51605,51038]]
def y987 : Mat := [[153476,153476,153476,189764,152342,116621],[121220,121220,121220,189764,84365,119582],[117125,117125,117125,189701,152846,116558],[151838,151838,151838,188693,51605,51038]]
def y988 : Mat := []
def y989 : Mat := [[153476,189252,115542,115542,153476,189252],[121220,189252,82782,82782,121220,189252],[117125,189189,116046,116046,117125,189189],[151838,188685,50526,50526,151838,188685],[151838,52101,50526,50526,151838,52101],[117125,184590,116046,116046,117125,184590]]
def y990 : Mat := [[153476,189197,83853,83853,153476,189197],[121220,189197,119574,119574,121220,189197],[151838,52109,50526,50526,151838,52109],[117125,185102,116046,116046,117125,185102]]
def y991 : Mat := [[153476,189197,152342,152342,153476,189197],[121220,189197,84365,84365,121220,189197],[119078,52109,50534,50534,119078,52109],[149381,185102,148814,148814,149381,185102]]
def y992 : Mat := [[153476,189764,83853,83853,153476,189764],[153476,189764,116046,116046,153476,189764],[121220,189764,119574,119574,121220,189764],[121220,189764,50526,50526,121220,189764],[151838,84869,82782,82782,151838,84869],[117125,184598,115542,115542,117125,184598]]
def y993 : Mat := [[121220,189764,84365,121220,84365,189764],[153476,189764,152342,153476,152342,189764],[117125,189701,152846,117125,152846,189701],[151838,188693,51605,151838,51605,188693],[119078,84869,82790,119078,82790,84869],[149381,184598,148310,149381,148310,184598]]
def y994 : Mat := []
def y999 : Mat := [[117133,116566,117133,190276,189709,116566],[152350,83806,152350,190276,189205,83806]]
def y1000 : Mat := [[117133,116566,189709,117133,189709,116566],[117133,116566,185110,117133,185110,116566],[152350,83806,189205,152350,189205,83806],[152350,83806,84877,152350,84877,83806]]
def y1004 : Mat := [[117133,117133,117133,190276,189709,116566],[152350,152350,152350,190276,189205,83806]]
def y1013 : Mat := [[117133,153988,189764,117133,153988,189764],[152350,153988,189764,117133,153988,189764],[117133,153988,189764,152350,153988,189764],[152350,153988,189764,152350,153988,189764],[149326,149893,189701,149326,149893,189701],[51046,151846,188693,51046,151846,188693]]
def y1014 : Mat := [[117133,189709,117133,190276,189709,116566],[152350,189205,152350,190276,189205,83806]]
def y1016 : Mat := []
def y1017 : Mat := []
def y1020 : Mat := []
def y1022 : Mat := [[117133,190276,117133,116566,117133,190276],[152350,190276,152350,83806,152350,190276],[152350,117637,152350,116062,152350,117637],[117133,184606,117133,116062,117133,184606]]
def y1023 : Mat := [[117133,190276,117133,189709,117133,190276],[152350,190276,152350,189205,152350,190276],[149389,186244,149389,185110,149389,186244],[119590,121732,119590,84877,119590,121732],[117070,117637,117070,185614,117070,117637],[51550,184606,51550,52117,51550,184606]]
def y1025 : Mat := []
def y1027 : Mat := []
def y1029 : Mat := [[149326,186756,185614,149326,185614,186756],[117133,186756,185110,117133,185110,186756],[152350,154500,84877,152350,84877,154500],[51046,154500,52117,51046,52117,154500],[149326,150405,185614,149326,185614,150405],[51046,184614,52117,51046,52117,184614]]
def y1031 : Mat := []
def y1036 : Mat := []
def y1040 : Mat := []
def y1041 : Mat := []
def y1043 : Mat := [[149334,149901,189709,149334,189709,149901],[149334,149901,185110,149334,185110,149901],[83814,152358,189205,83814,189205,152358],[83814,152358,84877,83814,84877,152358]]
def y1044 : Mat := [[148830,149901,186756,148830,185118,149901],[116070,152358,154500,116070,117645,152358]]
def y1048 : Mat := [[83814,84885,154500,83814,154500,84885],[83814,84885,184614,83814,184614,84885],[149334,185622,186756,149334,186756,185622],[149334,185622,150405,149334,150405,185622]]
def y1065 : Mat := [[153988,84365,190276,84365,190276,153988],[153988,152342,190276,84365,190276,153988],[153988,51605,190276,51605,190276,153988],[153988,152846,190276,152846,190276,153988],[153988,84365,190276,152342,190276,153988],[153988,152342,190276,152342,190276,153988]]
def y1066 : Mat := [[153988,117133,189709,117133,189709,153988],[153988,152350,189205,152350,189205,153988],[149893,149326,185614,149326,185614,149893],[151846,51046,52117,51046,52117,151846]]
def y1068 : Mat := [[153988,153988,117133,190276,189709,153988],[153988,153988,152350,190276,189205,153988]]
def y1069 : Mat := [[153988,189709,152862,152862,189709,153988],[153988,189205,117141,117141,189205,153988],[149893,185110,149334,149334,185110,149893],[151846,84877,83814,83814,84877,151846]]
def y1070 : Mat := [[153988,190221,153366,153366,190221,153988],[153988,189213,84381,84381,189213,153988],[149893,185118,148830,148830,185118,149893],[151846,117645,116070,116070,117645,151846]]
def y1071 : Mat := [[149901,149334,149334,186756,185110,149901],[152358,83814,83814,154500,84877,152358]]
def y1073 : Mat := [[153996,117141,190284,117141,190284,153996],[153996,152862,190284,117141,190284,153996],[153996,117141,190284,152862,190284,153996],[153996,152862,190284,152862,190284,153996],[149901,148830,185118,148830,185118,149901],[152358,116070,117645,116070,117645,152358]]
def y1074 : Mat := [[149901,149901,186756,148830,185118,149901],[152358,152358,154500,116070,117645,152358]]
def y1075 : Mat := [[149901,149901,186756,149901,185118,186756],[152358,152358,154500,152358,117645,154500],[149838,149838,150405,149838,186126,150405],[51558,51558,184614,51558,52125,184614]]
def y1076 : Mat := [[149901,185110,149334,186756,185110,149901],[152358,84877,83814,154500,84877,152358]]
def y1077 : Mat := [[149901,186756,149901,149334,149901,186756],[149901,186756,149901,148830,149901,186756],[152358,154500,152358,116070,152358,154500],[152358,154500,152358,83814,152358,154500]]
def y1078 : Mat := [[188677,119062,51589,119062,51589,188677],[188677,86302,51589,86302,51589,188677],[188677,116101,151822,116101,151822,188677],[188677,83845,151822,83845,151822,188677]]
def y1079 : Mat := [[188677,51589,51589,119062,51589,188677],[188677,51589,51589,86302,51589,188677],[188677,151822,151822,116101,151822,188677],[188677,151822,151822,83845,151822,188677]]
def y1080 : Mat := [[189252,115534,152964,115534,152964,189252],[189252,50014,88452,50014,88452,189252],[189189,119566,84357,119566,84357,189189],[188685,51085,151830,51085,151830,188685]]
def y1081 : Mat := [[188685,50526,50526,188685,151838,51597],[189189,116046,116046,189189,117125,152334]]
def y1082 : Mat := [[188685,51030,188685,51030,151830,51597],[189189,83790,189189,83790,84357,152334]]
def y1083 : Mat := [[189189,116046,189189,116046,189189,116613],[184590,116046,184590,116046,184590,116613],[188685,50526,188685,50526,188685,119070],[52101,50526,52101,50526,52101,119070]]
def y1084 : Mat := []
def y1085 : Mat := [[189189,116613,189189,116046,189189,116613],[184590,116613,184590,116046,184590,116613],[188685,119070,188685,50526,188685,119070],[52101,119070,52101,50526,52101,119070]]
def y1086 : Mat := [[188685,51597,51030,51030,188685,51597],[188685,51597,50526,50526,188685,51597],[189189,152334,116046,116046,189189,152334],[189189,152334,83790,83790,189189,152334]]
def y1087 : Mat := [[188685,51597,50526,188685,151838,51597],[189189,152334,116046,189189,117125,152334]]
def y1088 : Mat := [[188685,51597,151838,188685,151838,51597],[189189,152334,117125,189189,117125,152334],[184590,148302,149381,184590,149381,148302],[52101,50022,119078,52101,119078,50022]]
def y1089 : Mat := [[188685,51597,188685,51030,151830,51597],[189189,152334,189189,83790,84357,152334]]
def y1090 : Mat := [[189189,152342,117125,189189,152342,116566],[188685,84365,151838,188685,84365,83806]]
def y1091 : Mat := [[189252,153476,82766,82766,153476,189252],[189252,153476,50006,50006,153476,189252],[189252,121220,82766,82766,121220,189252],[189252,121220,50006,50006,121220,189252]]
def y1092 : Mat := [[188685,151838,50526,188685,151838,51597],[189189,117125,116046,189189,117125,152334]]
def y1093 : Mat := [[189189,117125,189189,116558,117125,189189],[188685,151838,188685,51038,151838,188685],[52101,151838,52101,51038,151838,52101],[184590,117125,184590,116558,117125,184590]]
def y1094 : Mat := []
def y1095 : Mat := [[189189,189189,119574,119574,84357,189189],[189189,189189,83790,83790,84357,189189],[188685,188685,83853,83853,151830,188685],[188685,188685,51030,51030,151830,188685],[52101,52101,51030,51030,151830,52101],[184590,184590,83790,83790,84357,184590]]
def y1096 : Mat := [[189252,189252,115542,115542,153476,189252],[189252,189252,82782,82782,121220,189252],[189189,189189,116046,116046,117125,189189],[188685,188685,50526,50526,151838,188685],[52101,52101,50526,50526,151838,52101],[184590,184590,116046,116046,117125,184590]]
def y1098 : Mat := [[189189,189189,84357,119574,84357,189189],[189189,189189,84357,83790,84357,189189],[188685,188685,151830,83853,151830,188685],[188685,188685,151830,51030,151830,188685],[52101,52101,151830,51030,151830,52101],[184590,184590,84357,83790,84357,184590]]
def y1099 : Mat := [[189189,189189,149381,148814,149381,189189],[189189,189189,117125,152342,117125,189189],[188685,188685,151838,84365,151838,188685],[188685,188685,119078,50534,119078,188685],[52101,52101,119078,50534,119078,52101],[184590,184590,149381,148814,149381,184590]]
def y1101 : Mat := [[189197,152964,116109,116109,152964,189197],[189197,88452,86814,86814,88452,189197],[52109,151830,51030,51030,151830,52109],[185102,84357,83790,83790,84357,185102]]
def y1102 : Mat := [[189197,149389,189764,149389,189764,189197],[189197,117133,189764,117133,189764,189197],[189197,152350,189764,117133,189764,189197],[189197,117133,189764,152350,189764,189197],[189197,152350,189764,152350,189764,189197],[189197,119590,189764,119590,189764,189197]]
def y1103 : Mat := [[189197,189197,152342,189764,153476,189197],[189197,189197,84365,189764,121220,189197]]
def y1105 : Mat := [[189764,116054,152342,189764,153476,116054],[189764,83294,84365,189764,121220,83294]]
def y1107 : Mat := [[189764,152342,152342,189764,153476,116054],[189764,84365,84365,189764,121220,83294]]
def y1108 : Mat := [[189764,152342,153476,189764,152342,116621],[189764,84365,121220,189764,84365,119582],[189701,152846,117125,189701,152846,116558],[188693,51605,151838,188693,51605,51038]]
def y1111 : Mat := [[189764,153476,83278,83278,153476,189764],[189764,153476,50518,50518,153476,189764],[189764,121220,83278,83278,121220,189764],[189764,121220,50518,50518,121220,189764]]
def y1112 : Mat := [[189764,153476,152342,189764,153476,116054],[189764,121220,84365,189764,121220,83294]]
def y1114 : Mat := [[189764,189197,152342,189764,153476,189197],[189764,189197,84365,189764,121220,189197]]
def y1115 : Mat := [[189764,189764,116054,189764,117133,116054],[184598,184598,116054,184598,117133,116054],[189764,189764,83294,189764,152350,83294],[84869,84869,83294,84869,152350,83294]]
def y1122 : Mat := [[185110,116054,185110,117133,186756,116054],[84877,83294,84877,152350,154500,83294]]
def y1123 : Mat := [[185110,116054,186244,116054,185110,186244],[84877,83294,121732,83294,84877,121732],[185110,116054,117637,116054,185110,117637],[84877,83294,184606,83294,84877,184606]]
def y1124 : Mat := [[189709,116566,117133,190276,189709,116566],[189205,83806,152350,190276,189205,83806]]
def y1125 : Mat := [[189205,84373,121220,189205,121220,84373],[189709,152854,153476,189709,153476,152854],[185110,148822,149381,185110,149381,148822],[84877,83302,119078,84877,119078,83302]]
def y1126 : Mat := [[189205,84373,152350,189205,152350,84373],[189709,152854,117133,189709,117133,152854],[185110,148822,149389,185110,149389,148822],[84877,83302,119590,84877,119590,83302]]
def y1128 : Mat := [[185110,117133,185110,117133,186756,116054],[84877,152350,84877,152350,154500,83294]]
def y1129 : Mat := [[189205,152350,189205,190276,152350,84373],[189709,117133,189709,190276,117133,152854],[185110,149389,185110,186244,149389,148822],[84877,119590,84877,121732,119590,83302]]
def y1130 : Mat := [[185110,149334,149334,186756,185110,149901],[84877,83814,83814,154500,84877,152358]]
def y1134 : Mat := [[189205,189205,189205,190276,152350,84373],[189709,189709,189709,190276,117133,152854],[185110,185110,185110,186244,149389,148822],[84877,84877,84877,121732,119590,83302]]
def y1139 : Mat := []
def y1142 : Mat := [[189709,190276,117133,189709,117133,190276],[189205,190276,152350,189205,152350,190276],[185110,186244,149389,185110,149389,186244],[84877,121732,119590,84877,119590,121732],[185614,117637,117070,185614,117070,117637],[52117,184606,51550,52117,51550,184606]]
def y1143 : Mat := [[189709,190276,152862,152862,189709,190276],[189709,190276,149334,149334,189709,190276],[189205,190276,117141,117141,189205,190276],[189205,190276,83814,83814,189205,190276],[185110,117637,117078,117078,185110,117637],[84877,184606,84318,84318,84877,184606]]
def y1144 : Mat := []
def y1149 : Mat := [[189709,190788,117078,117078,189709,190788],[189205,190788,84318,84318,189205,190788],[185110,186756,149334,149334,185110,186756],[84877,154500,83814,83814,84877,154500],[185110,150405,149334,149334,185110,150405],[84877,184614,83814,83814,84877,184614]]
def y1156 : Mat := [[189717,117141,190284,117141,190284,189717],[189717,152862,190284,117141,190284,189717],[189717,117141,190284,152862,190284,189717],[189717,152862,190284,152862,190284,189717],[84885,84318,185118,84318,185118,84885],[185622,117078,117645,117078,117645,185622]]
def y1157 : Mat := []
def y1158 : Mat := []
def y1159 : Mat := []
def y1160 : Mat := []
def y1161 : Mat := [[190276,116566,117133,190276,189709,116566],[190276,83806,152350,190276,189205,83806]]
def y1163 : Mat := [[190276,117133,117133,190276,189709,116566],[190276,152350,152350,190276,189205,83806]]
def y1164 : Mat := [[190276,152350,189205,190276,152350,84373],[190276,117133,189709,190276,117133,152854],[186244,149389,185110,186244,149389,148822],[121732,119590,84877,121732,119590,83302]]
def y1165 : Mat := [[190276,153988,117133,190276,189709,153988],[190276,153988,152350,190276,189205,153988]]
def y1166 : Mat := [[190276,189709,117133,190276,189709,116566],[190276,189205,152350,190276,189205,83806]]
def y1167 : Mat := [[190276,189709,149342,149342,189709,190276],[190276,189709,116582,116582,189709,190276],[190276,189205,149342,149342,189205,190276],[190276,189205,116582,116582,189205,190276]]
def y1168 : Mat := [[190276,190276,116566,190276,152342,116566],[117637,117637,116566,117637,152342,116566],[190276,190276,83806,190276,84365,83806],[184606,184606,83806,184606,84365,83806]]
def y1178 : Mat := [[185118,148830,186756,148830,185118,149901],[117645,116070,154500,116070,117645,152358]]
def y1179 : Mat := []
def y1180 : Mat := [[185118,149342,186756,149342,185118,186756],[117645,116582,154500,116582,117645,154500],[185118,149342,150405,149342,185118,150405],[117645,116582,184614,116582,117645,184614]]
def y1181 : Mat := [[185118,149901,186756,148830,185118,149901],[117645,152358,154500,116070,117645,152358]]
def y1182 : Mat := [[185118,149901,186756,149901,185118,186756],[117645,152358,154500,152358,117645,154500],[186126,149838,150405,149838,186126,150405],[52125,51558,184614,51558,52125,184614]]
def y1185 : Mat := [[185118,186756,117141,117141,185118,186756],[185118,186756,148830,148830,185118,186756],[117645,154500,152862,152862,117645,154500],[117645,154500,116070,116070,117645,154500],[185118,150405,148830,148830,185118,150405],[117645,184614,116070,116070,117645,184614]]
def y1186 : Mat := [[185118,186756,186756,148830,185118,149901],[117645,154500,154500,116070,117645,152358]]
def y1187 : Mat := []
def y1190 : Mat := [[185630,149342,186764,185630,186764,149342],[185630,149342,150413,185630,150413,149342],[117653,116582,154508,117653,154508,116582],[117653,116582,185126,117653,185126,116582]]
def y1200 : Mat := [[186756,117133,185110,117133,186756,116054],[154500,152350,84877,152350,154500,83294]]
def y1202 : Mat := [[186756,149334,149334,186756,185110,149901],[154500,83814,83814,154500,84877,152358]]
def y1203 : Mat := [[186756,148830,186756,148830,185118,149901],[154500,116070,154500,116070,117645,152358]]
def y1205 : Mat := [[154500,83814,154500,83814,154500,84885],[184614,83814,184614,83814,184614,84885],[186756,149334,186756,149334,186756,185622],[150405,149334,150405,149334,150405,185622]]
def y1206 : Mat := []
def y1207 : Mat := [[186756,149901,149334,149334,149901,186756],[186756,149901,148830,148830,149901,186756],[154500,152358,116070,116070,152358,154500],[154500,152358,83814,83814,152358,154500]]
def y1208 : Mat := [[186756,149901,149334,186756,185110,149901],[154500,152358,83814,154500,84877,152358]]
def y1209 : Mat := [[186756,149901,185110,186756,185110,149901],[154500,152358,84877,154500,84877,152358],[150405,149838,185614,150405,185614,149838],[184614,51558,52117,184614,52117,51558]]
def y1210 : Mat := [[186756,149901,186756,148830,185118,149901],[154500,152358,154500,116070,117645,152358]]
def y1211 : Mat := [[190788,149846,190221,149846,190221,190788],[190788,84326,189213,84326,189213,190788],[186756,149909,185118,149909,185118,186756],[154500,152870,117645,152870,117645,154500]]
def y1212 : Mat := [[186756,185110,149334,186756,185110,149901],[154500,84877,83814,154500,84877,152358]]
def y1213 : Mat := [[190788,189709,149854,149854,189709,190788],[190788,189709,117094,117094,189709,190788],[190788,189205,149854,149854,189205,190788],[190788,189205,117094,117094,189205,190788]]
def y1214 : Mat := [[186756,185110,186756,148822,185110,186756],[154500,84877,154500,83302,84877,154500],[150405,185110,150405,148822,185110,150405],[184614,84877,184614,83302,84877,184614]]
def y1215 : Mat := []
def y1216 : Mat := [[154500,84885,154500,83814,154500,84885],[184614,84885,184614,83814,184614,84885],[186756,185622,186756,149334,186756,185622],[150405,185622,150405,149334,150405,185622]]
def y1220 : Mat := [[190788,190788,117078,117078,189709,190788],[190788,190788,84318,84318,189205,190788],[186756,186756,149334,149334,185110,186756],[154500,154500,83814,83814,84877,154500],[150405,150405,149334,149334,185110,150405],[184614,184614,83814,83814,84877,184614]]
def y1221 : Mat := [[186756,186756,117141,117141,185118,186756],[186756,186756,148830,148830,185118,186756],[154500,154500,152862,152862,117645,154500],[154500,154500,116070,116070,117645,154500],[150405,150405,148830,148830,185118,150405],[184614,184614,116070,116070,117645,184614]]
def y1223 : Mat := [[186756,186756,185614,149326,185614,186756],[186756,186756,185110,117133,185110,186756],[154500,154500,84877,152350,84877,154500],[154500,154500,52117,51046,52117,154500],[150405,150405,185614,149326,185614,150405],[184614,184614,52117,51046,52117,184614]]
def y1224 : Mat := [[186756,186756,185118,117141,185118,186756],[186756,186756,185118,148830,185118,186756],[154500,154500,117645,152862,117645,154500],[154500,154500,117645,116070,117645,154500],[150405,150405,185118,148830,185118,150405],[184614,184614,117645,116070,117645,184614]]
def y1271 : Mat := [[187268,186134,150413,186134,150413,187268],[187268,185630,150413,185630,150413,187268],[187268,117653,185126,117653,185126,187268],[187268,84893,185126,84893,185126,187268]]
def y1272 : Mat := [[187268,150413,150413,186134,150413,187268],[187268,150413,150413,185630,150413,187268],[187268,185126,185126,117653,185126,187268],[187268,185126,185126,84893,185126,187268]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s0 : (((((evolve x145 ybase=y0 ∧ evolve x210 ybase=y1) ∧ (evolve x216 ybase=y2 ∧ evolve x217 ybase=y3)) ∧ ((evolve x218 ybase=y4 ∧ evolve x265 ybase=y5) ∧ (evolve x274 ybase=y6 ∧ evolve x283 ybase=y7))) ∧ (((evolve x288 ybase=y8 ∧ evolve x289 ybase=y9) ∧ (evolve x320 ybase=y10 ∧ evolve x328 ybase=y11)) ∧ ((evolve x329 ybase=y12 ∧ evolve x336 ybase=y13) ∧ (evolve x338 ybase=y14 ∧ evolve x344 ybase=y15)))) ∧ ((((evolve x352 ybase=y16 ∧ evolve x360 ybase=y18) ∧ (evolve x264 y0=y31 ∧ evolve x264 y10=y32)) ∧ ((evolve x272 y2=y33 ∧ evolve x272 y5=y34) ∧ (evolve x272 y11=y35 ∧ evolve x272 y12=y36))) ∧ (((evolve x273 y1=y37 ∧ evolve x273 y3=y38) ∧ (evolve x273 y4=y39 ∧ evolve x273 y13=y40)) ∧ ((evolve x280 y1=y44 ∧ evolve x280 y5=y45) ∧ (evolve x280 y6=y46 ∧ evolve x280 y11=y47))))) := by
  have h : ((((((evolve x145 ybase==y0 && evolve x210 ybase==y1) && (evolve x216 ybase==y2 && evolve x217 ybase==y3)) && ((evolve x218 ybase==y4 && evolve x265 ybase==y5) && (evolve x274 ybase==y6 && evolve x283 ybase==y7))) && (((evolve x288 ybase==y8 && evolve x289 ybase==y9) && (evolve x320 ybase==y10 && evolve x328 ybase==y11)) && ((evolve x329 ybase==y12 && evolve x336 ybase==y13) && (evolve x338 ybase==y14 && evolve x344 ybase==y15)))) && ((((evolve x352 ybase==y16 && evolve x360 ybase==y18) && (evolve x264 y0==y31 && evolve x264 y10==y32)) && ((evolve x272 y2==y33 && evolve x272 y5==y34) && (evolve x272 y11==y35 && evolve x272 y12==y36))) && (((evolve x273 y1==y37 && evolve x273 y3==y38) && (evolve x273 y4==y39 && evolve x273 y13==y40)) && ((evolve x280 y1==y44 && evolve x280 y5==y45) && (evolve x280 y6==y46 && evolve x280 y11==y47)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s1 : (((((evolve x280 y12=y48 ∧ evolve x280 y13=y49) ∧ (evolve x281 y1=y51 ∧ evolve x281 y6=y52)) ∧ ((evolve x281 y15=y53 ∧ evolve x288 y13=y59) ∧ (evolve x289 y16=y60 ∧ evolve x328 y2=y62))) ∧ (((evolve x328 y5=y63 ∧ evolve x336 y12=y64) ∧ (evolve x337 y3=y66 ∧ evolve x337 y4=y67)) ∧ ((evolve x337 y8=y68 ∧ evolve x337 y9=y69) ∧ (evolve x337 y15=y70 ∧ evolve x337 y16=y71)))) ∧ ((((evolve x344 y8=y75 ∧ evolve x344 y12=y76) ∧ (evolve x345 y8=y79 ∧ evolve x345 y9=y80)) ∧ ((evolve x345 y14=y81 ∧ evolve x345 y16=y82) ∧ (evolve x352 y1=y87 ∧ evolve x352 y14=y88))) ∧ (((evolve x353 y7=y92 ∧ evolve x353 y18=y93) ∧ (evolve x137 y47=y111 ∧ evolve x145 y35=y112)) ∧ ((evolve x145 y49=y113 ∧ evolve x201 y35=y114) ∧ (evolve x208 y31=y115 ∧ evolve x208 y32=y116))))) := by
  have h : ((((((evolve x280 y12==y48 && evolve x280 y13==y49) && (evolve x281 y1==y51 && evolve x281 y6==y52)) && ((evolve x281 y15==y53 && evolve x288 y13==y59) && (evolve x289 y16==y60 && evolve x328 y2==y62))) && (((evolve x328 y5==y63 && evolve x336 y12==y64) && (evolve x337 y3==y66 && evolve x337 y4==y67)) && ((evolve x337 y8==y68 && evolve x337 y9==y69) && (evolve x337 y15==y70 && evolve x337 y16==y71)))) && ((((evolve x344 y8==y75 && evolve x344 y12==y76) && (evolve x345 y8==y79 && evolve x345 y9==y80)) && ((evolve x345 y14==y81 && evolve x345 y16==y82) && (evolve x352 y1==y87 && evolve x352 y14==y88))) && (((evolve x353 y7==y92 && evolve x353 y18==y93) && (evolve x137 y47==y111 && evolve x145 y35==y112)) && ((evolve x145 y49==y113 && evolve x201 y35==y114) && (evolve x208 y31==y115 && evolve x208 y32==y116)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s2 : (((((evolve x209 y33=y117 ∧ evolve x209 y34=y118) ∧ (evolve x209 y35=y119 ∧ evolve x209 y36=y120)) ∧ ((evolve x209 y45=y121 ∧ evolve x209 y47=y122) ∧ (evolve x209 y48=y123 ∧ evolve x209 y49=y124))) ∧ (((evolve x209 y62=y126 ∧ evolve x209 y63=y127) ∧ (evolve x210 y70=y132 ∧ evolve x217 y47=y133)) ∧ ((evolve x217 y49=y134 ∧ evolve x218 y49=y135) ∧ (evolve x218 y53=y136 ∧ evolve x265 y35=y137)))) ∧ ((((evolve x273 y44=y139 ∧ evolve x273 y47=y140) ∧ (evolve x273 y48=y141 ∧ evolve x273 y75=y144)) ∧ ((evolve x273 y76=y145 ∧ evolve x274 y70=y147) ∧ (evolve x274 y71=y148 ∧ evolve x280 y38=y149))) ∧ (((evolve x280 y39=y150 ∧ evolve x280 y40=y151) ∧ (evolve x280 y66=y155 ∧ evolve x280 y67=y156)) ∧ ((evolve x281 y59=y158 ∧ evolve x281 y64=y159) ∧ (evolve x281 y67=y160 ∧ evolve x281 y68=y161))))) := by
  have h : ((((((evolve x209 y33==y117 && evolve x209 y34==y118) && (evolve x209 y35==y119 && evolve x209 y36==y120)) && ((evolve x209 y45==y121 && evolve x209 y47==y122) && (evolve x209 y48==y123 && evolve x209 y49==y124))) && (((evolve x209 y62==y126 && evolve x209 y63==y127) && (evolve x210 y70==y132 && evolve x217 y47==y133)) && ((evolve x217 y49==y134 && evolve x218 y49==y135) && (evolve x218 y53==y136 && evolve x265 y35==y137)))) && ((((evolve x273 y44==y139 && evolve x273 y47==y140) && (evolve x273 y48==y141 && evolve x273 y75==y144)) && ((evolve x273 y76==y145 && evolve x274 y70==y147) && (evolve x274 y71==y148 && evolve x280 y38==y149))) && (((evolve x280 y39==y150 && evolve x280 y40==y151) && (evolve x280 y66==y155 && evolve x280 y67==y156)) && ((evolve x281 y59==y158 && evolve x281 y64==y159) && (evolve x281 y67==y160 && evolve x281 y68==y161)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s3 : (((((evolve x281 y71=y162 ∧ evolve x281 y87=y165) ∧ (evolve x282 y60=y169 ∧ evolve x282 y68=y170)) ∧ ((evolve x282 y69=y171 ∧ evolve x282 y70=y172) ∧ (evolve x282 y71=y173 ∧ evolve x282 y79=y177))) ∧ (((evolve x282 y80=y178 ∧ evolve x282 y81=y179) ∧ (evolve x282 y82=y180 ∧ evolve x282 y88=y183)) ∧ ((evolve x283 y70=y192 ∧ evolve x283 y82=y193) ∧ (evolve x289 y82=y196 ∧ evolve x290 y82=y197)))) ∧ ((((evolve x291 y71=y198 ∧ evolve x328 y33=y201) ∧ (evolve x328 y38=y202 ∧ evolve x328 y39=y203)) ∧ ((evolve x328 y45=y204 ∧ evolve x336 y37=y207) ∧ (evolve x336 y38=y208 ∧ evolve x336 y39=y209))) ∧ (((evolve x336 y44=y211 ∧ evolve x336 y48=y212) ∧ (evolve x336 y51=y213 ∧ evolve x337 y44=y214)) ∧ ((evolve x337 y46=y215 ∧ evolve x337 y51=y216) ∧ (evolve x337 y52=y217 ∧ evolve x337 y53=y218))))) := by
  have h : ((((((evolve x281 y71==y162 && evolve x281 y87==y165) && (evolve x282 y60==y169 && evolve x282 y68==y170)) && ((evolve x282 y69==y171 && evolve x282 y70==y172) && (evolve x282 y71==y173 && evolve x282 y79==y177))) && (((evolve x282 y80==y178 && evolve x282 y81==y179) && (evolve x282 y82==y180 && evolve x282 y88==y183)) && ((evolve x283 y70==y192 && evolve x283 y82==y193) && (evolve x289 y82==y196 && evolve x290 y82==y197)))) && ((((evolve x291 y71==y198 && evolve x328 y33==y201) && (evolve x328 y38==y202 && evolve x328 y39==y203)) && ((evolve x328 y45==y204 && evolve x336 y37==y207) && (evolve x336 y38==y208 && evolve x336 y39==y209))) && (((evolve x336 y44==y211 && evolve x336 y48==y212) && (evolve x336 y51==y213 && evolve x337 y44==y214)) && ((evolve x337 y46==y215 && evolve x337 y51==y216) && (evolve x337 y52==y217 && evolve x337 y53==y218)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s4 : (((((evolve x344 y39=y221 ∧ evolve x344 y51=y222) ∧ (evolve x344 y52=y223 ∧ evolve x344 y67=y227)) ∧ ((evolve x344 y68=y228 ∧ evolve x346 y92=y233) ∧ (evolve x346 y93=y234 ∧ evolve x352 y52=y240))) ∧ (((evolve x352 y69=y242 ∧ evolve x352 y81=y245) ∧ (evolve x137 y111=y292 ∧ evolve x145 y113=y293)) ∧ ((evolve x209 y119=y296 ∧ evolve x209 y120=y297) ∧ (evolve x209 y122=y298 ∧ evolve x209 y123=y299)))) ∧ ((((evolve x209 y124=y300 ∧ evolve x209 y127=y302) ∧ (evolve x209 y204=y307 ∧ evolve x210 y213=y308)) ∧ ((evolve x216 y201=y311 ∧ evolve x218 y221=y313) ∧ (evolve x264 y115=y314 ∧ evolve x264 y116=y315))) ∧ (((evolve x265 y127=y318 ∧ evolve x272 y114=y320) ∧ (evolve x272 y117=y321 ∧ evolve x272 y118=y322)) ∧ ((evolve x272 y119=y323 ∧ evolve x272 y201=y324) ∧ (evolve x273 y141=y325 ∧ evolve x273 y149=y328))))) := by
  have h : ((((((evolve x344 y39==y221 && evolve x344 y51==y222) && (evolve x344 y52==y223 && evolve x344 y67==y227)) && ((evolve x344 y68==y228 && evolve x346 y92==y233) && (evolve x346 y93==y234 && evolve x352 y52==y240))) && (((evolve x352 y69==y242 && evolve x352 y81==y245) && (evolve x137 y111==y292 && evolve x145 y113==y293)) && ((evolve x209 y119==y296 && evolve x209 y120==y297) && (evolve x209 y122==y298 && evolve x209 y123==y299)))) && ((((evolve x209 y124==y300 && evolve x209 y127==y302) && (evolve x209 y204==y307 && evolve x210 y213==y308)) && ((evolve x216 y201==y311 && evolve x218 y221==y313) && (evolve x264 y115==y314 && evolve x264 y116==y315))) && (((evolve x265 y127==y318 && evolve x272 y114==y320) && (evolve x272 y117==y321 && evolve x272 y118==y322)) && ((evolve x272 y119==y323 && evolve x272 y201==y324) && (evolve x273 y141==y325 && evolve x273 y149==y328)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s5 : (((((evolve x273 y150=y329 ∧ evolve x273 y151=y330) ∧ (evolve x273 y207=y332 ∧ evolve x273 y211=y334)) ∧ ((evolve x273 y212=y335 ∧ evolve x280 y121=y337) ∧ (evolve x280 y134=y338 ∧ evolve x280 y139=y339))) ∧ (((evolve x280 y140=y340 ∧ evolve x280 y202=y342) ∧ (evolve x280 y203=y343 ∧ evolve x280 y204=y344)) ∧ ((evolve x280 y208=y345 ∧ evolve x280 y209=y346) ∧ (evolve x280 y211=y347 ∧ evolve x280 y215=y348)))) ∧ ((((evolve x281 y136=y349 ∧ evolve x281 y216=y353) ∧ (evolve x281 y217=y354 ∧ evolve x281 y218=y355)) ∧ ((evolve x281 y227=y357 ∧ evolve x281 y228=y358) ∧ (evolve x282 y169=y365 ∧ evolve x282 y170=y366))) ∧ (((evolve x282 y172=y367 ∧ evolve x282 y173=y368) ∧ (evolve x282 y177=y371 ∧ evolve x282 y180=y373)) ∧ ((evolve x282 y242=y383 ∧ evolve x283 y192=y386) ∧ (evolve x289 y169=y390 ∧ evolve x291 y198=y393))))) := by
  have h : ((((((evolve x273 y150==y329 && evolve x273 y151==y330) && (evolve x273 y207==y332 && evolve x273 y211==y334)) && ((evolve x273 y212==y335 && evolve x280 y121==y337) && (evolve x280 y134==y338 && evolve x280 y139==y339))) && (((evolve x280 y140==y340 && evolve x280 y202==y342) && (evolve x280 y203==y343 && evolve x280 y204==y344)) && ((evolve x280 y208==y345 && evolve x280 y209==y346) && (evolve x280 y211==y347 && evolve x280 y215==y348)))) && ((((evolve x281 y136==y349 && evolve x281 y216==y353) && (evolve x281 y217==y354 && evolve x281 y218==y355)) && ((evolve x281 y227==y357 && evolve x281 y228==y358) && (evolve x282 y169==y365 && evolve x282 y170==y366))) && (((evolve x282 y172==y367 && evolve x282 y173==y368) && (evolve x282 y177==y371 && evolve x282 y180==y373)) && ((evolve x282 y242==y383 && evolve x283 y192==y386) && (evolve x289 y169==y390 && evolve x291 y198==y393)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s6 : (((((evolve x328 y112=y394 ∧ evolve x328 y118=y395) ∧ (evolve x328 y126=y396 ∧ evolve x328 y133=y397)) ∧ ((evolve x328 y137=y398 ∧ evolve x328 y201=y399) ∧ (evolve x328 y202=y400 ∧ evolve x336 y135=y404))) ∧ (((evolve x336 y158=y407 ∧ evolve x336 y159=y408) ∧ (evolve x336 y209=y411 ∧ evolve x337 y147=y412)) ∧ ((evolve x337 y155=y413 ∧ evolve x337 y156=y414) ∧ (evolve x337 y160=y415 ∧ evolve x337 y161=y416)))) ∧ ((((evolve x337 y162=y417 ∧ evolve x337 y165=y418) ∧ (evolve x337 y171=y419 ∧ evolve x337 y214=y420)) ∧ ((evolve x337 y222=y421 ∧ evolve x337 y223=y422) ∧ (evolve x337 y227=y424 ∧ evolve x337 y240=y426))) ∧ (((evolve x337 y242=y428 ∧ evolve x338 y245=y433) ∧ (evolve x344 y132=y434 ∧ evolve x344 y144=y435)) ∧ ((evolve x344 y145=y436 ∧ evolve x344 y222=y441) ∧ (evolve x345 y178=y447 ∧ evolve x345 y179=y448))))) := by
  have h : ((((((evolve x328 y112==y394 && evolve x328 y118==y395) && (evolve x328 y126==y396 && evolve x328 y133==y397)) && ((evolve x328 y137==y398 && evolve x328 y201==y399) && (evolve x328 y202==y400 && evolve x336 y135==y404))) && (((evolve x336 y158==y407 && evolve x336 y159==y408) && (evolve x336 y209==y411 && evolve x337 y147==y412)) && ((evolve x337 y155==y413 && evolve x337 y156==y414) && (evolve x337 y160==y415 && evolve x337 y161==y416)))) && ((((evolve x337 y162==y417 && evolve x337 y165==y418) && (evolve x337 y171==y419 && evolve x337 y214==y420)) && ((evolve x337 y222==y421 && evolve x337 y223==y422) && (evolve x337 y227==y424 && evolve x337 y240==y426))) && (((evolve x337 y242==y428 && evolve x338 y245==y433) && (evolve x344 y132==y434 && evolve x344 y144==y435)) && ((evolve x344 y145==y436 && evolve x344 y222==y441) && (evolve x345 y178==y447 && evolve x345 y179==y448)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s7 : (((((evolve x345 y180=y449 ∧ evolve x345 y197=y451) ∧ (evolve x345 y245=y452 ∧ evolve x352 y148=y464)) ∧ ((evolve x352 y178=y467 ∧ evolve x352 y183=y469) ∧ (evolve x352 y193=y470 ∧ evolve x352 y196=y471))) ∧ (((evolve x352 y240=y474 ∧ evolve x352 y245=y475) ∧ (evolve x353 y233=y477 ∧ evolve x353 y234=y478)) ∧ ((evolve x145 y314=y536 ∧ evolve x145 y394=y537) ∧ (evolve x201 y320=y538 ∧ evolve x208 y315=y540)))) ∧ ((((evolve x209 y307=y543 ∧ evolve x209 y311=y545) ∧ (evolve x209 y321=y547 ∧ evolve x209 y322=y548)) ∧ ((evolve x209 y324=y549 ∧ evolve x209 y395=y551) ∧ (evolve x209 y396=y552 ∧ evolve x209 y399=y553))) ∧ (((evolve x210 y334=y558 ∧ evolve x210 y339=y559) ∧ (evolve x210 y418=y560 ∧ evolve x210 y420=y561)) ∧ ((evolve x210 y434=y562 ∧ evolve x216 y396=y563) ∧ (evolve x217 y328=y564 ∧ evolve x217 y413=y565))))) := by
  have h : ((((((evolve x345 y180==y449 && evolve x345 y197==y451) && (evolve x345 y245==y452 && evolve x352 y148==y464)) && ((evolve x352 y178==y467 && evolve x352 y183==y469) && (evolve x352 y193==y470 && evolve x352 y196==y471))) && (((evolve x352 y240==y474 && evolve x352 y245==y475) && (evolve x353 y233==y477 && evolve x353 y234==y478)) && ((evolve x145 y314==y536 && evolve x145 y394==y537) && (evolve x201 y320==y538 && evolve x208 y315==y540)))) && ((((evolve x209 y307==y543 && evolve x209 y311==y545) && (evolve x209 y321==y547 && evolve x209 y322==y548)) && ((evolve x209 y324==y549 && evolve x209 y395==y551) && (evolve x209 y396==y552 && evolve x209 y399==y553))) && (((evolve x210 y334==y558 && evolve x210 y339==y559) && (evolve x210 y418==y560 && evolve x210 y420==y561)) && ((evolve x210 y434==y562 && evolve x216 y396==y563) && (evolve x217 y328==y564 && evolve x217 y413==y565)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s8 : (((((evolve x218 y343=y566 ∧ evolve x218 y357=y568) ∧ (evolve x218 y404=y569 ∧ evolve x218 y414=y570)) ∧ ((evolve x218 y415=y571 ∧ evolve x264 y315=y572) ∧ (evolve x265 y302=y574 ∧ evolve x265 y307=y575))) ∧ (((evolve x265 y337=y576 ∧ evolve x265 y344=y577) ∧ (evolve x265 y395=y578 ∧ evolve x265 y398=y579)) ∧ ((evolve x272 y297=y580 ∧ evolve x272 y399=y581) ∧ (evolve x273 y334=y585 ∧ evolve x273 y342=y588)))) ∧ ((((evolve x273 y343=y589 ∧ evolve x273 y345=y590) ∧ (evolve x273 y346=y591 ∧ evolve x273 y400=y593)) ∧ ((evolve x273 y411=y596 ∧ evolve x273 y435=y597) ∧ (evolve x274 y348=y603 ∧ evolve x274 y354=y604))) ∧ (((evolve x280 y292=y605 ∧ evolve x280 y293=y606) ∧ (evolve x280 y307=y607 ∧ evolve x280 y329=y608)) ∧ ((evolve x280 y334=y609 ∧ evolve x280 y342=y610) ∧ (evolve x280 y345=y611 ∧ evolve x280 y346=y612))))) := by
  have h : ((((((evolve x218 y343==y566 && evolve x218 y357==y568) && (evolve x218 y404==y569 && evolve x218 y414==y570)) && ((evolve x218 y415==y571 && evolve x264 y315==y572) && (evolve x265 y302==y574 && evolve x265 y307==y575))) && (((evolve x265 y337==y576 && evolve x265 y344==y577) && (evolve x265 y395==y578 && evolve x265 y398==y579)) && ((evolve x272 y297==y580 && evolve x272 y399==y581) && (evolve x273 y334==y585 && evolve x273 y342==y588)))) && ((((evolve x273 y343==y589 && evolve x273 y345==y590) && (evolve x273 y346==y591 && evolve x273 y400==y593)) && ((evolve x273 y411==y596 && evolve x273 y435==y597) && (evolve x274 y348==y603 && evolve x274 y354==y604))) && (((evolve x280 y292==y605 && evolve x280 y293==y606) && (evolve x280 y307==y607 && evolve x280 y329==y608)) && ((evolve x280 y334==y609 && evolve x280 y342==y610) && (evolve x280 y345==y611 && evolve x280 y346==y612)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s9 : (((((evolve x280 y397=y613 ∧ evolve x280 y400=y614) ∧ (evolve x281 y357=y620 ∧ evolve x281 y408=y627)) ∧ ((evolve x281 y416=y628 ∧ evolve x281 y418=y629) ∧ (evolve x281 y421=y630 ∧ evolve x281 y422=y631))) ∧ (((evolve x281 y426=y632 ∧ evolve x281 y441=y633) ∧ (evolve x281 y474=y636 ∧ evolve x282 y383=y640)) ∧ ((evolve x282 y433=y645 ∧ evolve x282 y447=y647) ∧ (evolve x282 y448=y648 ∧ evolve x282 y452=y649)))) ∧ ((((evolve x282 y467=y650 ∧ evolve x282 y469=y652) ∧ (evolve x282 y475=y653 ∧ evolve x283 y470=y658)) ∧ ((evolve x283 y477=y659 ∧ evolve x288 y358=y660) ∧ (evolve x288 y407=y662 ∧ evolve x289 y365=y663))) ∧ (((evolve x289 y383=y664 ∧ evolve x289 y419=y665) ∧ (evolve x289 y428=y666 ∧ evolve x289 y467=y667)) ∧ ((evolve x289 y471=y668 ∧ evolve x290 y451=y669) ∧ (evolve x328 y296=y670 ∧ evolve x328 y298=y671))))) := by
  have h : ((((((evolve x280 y397==y613 && evolve x280 y400==y614) && (evolve x281 y357==y620 && evolve x281 y408==y627)) && ((evolve x281 y416==y628 && evolve x281 y418==y629) && (evolve x281 y421==y630 && evolve x281 y422==y631))) && (((evolve x281 y426==y632 && evolve x281 y441==y633) && (evolve x281 y474==y636 && evolve x282 y383==y640)) && ((evolve x282 y433==y645 && evolve x282 y447==y647) && (evolve x282 y448==y648 && evolve x282 y452==y649)))) && ((((evolve x282 y467==y650 && evolve x282 y469==y652) && (evolve x282 y475==y653 && evolve x283 y470==y658)) && ((evolve x283 y477==y659 && evolve x288 y358==y660) && (evolve x288 y407==y662 && evolve x289 y365==y663))) && (((evolve x289 y383==y664 && evolve x289 y419==y665) && (evolve x289 y428==y666 && evolve x289 y467==y667)) && ((evolve x289 y471==y668 && evolve x290 y451==y669) && (evolve x328 y296==y670 && evolve x328 y298==y671)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s10 : (((((evolve x328 y318=y672 ∧ evolve x328 y323=y674) ∧ (evolve x328 y340=y675 ∧ evolve x328 y395=y676)) ∧ ((evolve x328 y399=y677 ∧ evolve x328 y400=y678) ∧ (evolve x329 y299=y679 ∧ evolve x329 y325=y680))) ∧ (((evolve x329 y335=y681 ∧ evolve x329 y436=y683) ∧ (evolve x336 y300=y684 ∧ evolve x336 y308=y685)) ∧ ((evolve x336 y330=y686 ∧ evolve x336 y332=y687) ∧ (evolve x336 y338=y688 ∧ evolve x336 y346=y689)))) ∧ ((((evolve x336 y347=y690 ∧ evolve x336 y411=y693) ∧ (evolve x337 y353=y696 ∧ evolve x337 y357=y697)) ∧ ((evolve x337 y366=y700 ∧ evolve x337 y383=y701) ∧ (evolve x337 y386=y702 ∧ evolve x337 y393=y703))) ∧ (((evolve x337 y421=y704 ∧ evolve x337 y422=y705) ∧ (evolve x337 y426=y707 ∧ evolve x337 y464=y711)) ∧ ((evolve x337 y474=y714 ∧ evolve x338 y469=y717) ∧ (evolve x344 y313=y718 ∧ evolve x344 y349=y719))))) := by
  have h : ((((((evolve x328 y318==y672 && evolve x328 y323==y674) && (evolve x328 y340==y675 && evolve x328 y395==y676)) && ((evolve x328 y399==y677 && evolve x328 y400==y678) && (evolve x329 y299==y679 && evolve x329 y325==y680))) && (((evolve x329 y335==y681 && evolve x329 y436==y683) && (evolve x336 y300==y684 && evolve x336 y308==y685)) && ((evolve x336 y330==y686 && evolve x336 y332==y687) && (evolve x336 y338==y688 && evolve x336 y346==y689)))) && ((((evolve x336 y347==y690 && evolve x336 y411==y693) && (evolve x337 y353==y696 && evolve x337 y357==y697)) && ((evolve x337 y366==y700 && evolve x337 y383==y701) && (evolve x337 y386==y702 && evolve x337 y393==y703))) && (((evolve x337 y421==y704 && evolve x337 y422==y705) && (evolve x337 y426==y707 && evolve x337 y464==y711)) && ((evolve x337 y474==y714 && evolve x338 y469==y717) && (evolve x344 y313==y718 && evolve x344 y349==y719)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s11 : (((((evolve x344 y355=y721 ∧ evolve x344 y367=y722) ∧ (evolve x344 y412=y725 ∧ evolve x344 y421=y726)) ∧ ((evolve x344 y424=y727 ∧ evolve x344 y441=y731) ∧ (evolve x345 y371=y734 ∧ evolve x345 y475=y739))) ∧ (((evolve x346 y478=y747 ∧ evolve x352 y368=y757) ∧ (evolve x352 y373=y758 ∧ evolve x352 y390=y759)) ∧ ((evolve x352 y417=y761 ∧ evolve x352 y449=y763) ∧ (evolve x352 y467=y767 ∧ evolve x352 y474=y768)))) ∧ ((((evolve x352 y475=y769 ∧ evolve x353 y478=y776) ∧ (evolve x208 y536=y867 ∧ evolve x209 y545=y871)) ∧ ((evolve x209 y549=y875 ∧ evolve x209 y553=y877) ∧ (evolve x209 y563=y881 ∧ evolve x209 y576=y882))) ∧ (((evolve x209 y578=y883 ∧ evolve x210 y629=y884) ∧ (evolve x210 y630=y885 ∧ evolve x210 y633=y886)) ∧ ((evolve x210 y687=y887 ∧ evolve x210 y690=y888) ∧ (evolve x210 y696=y889 ∧ evolve x210 y704=y890))))) := by
  have h : ((((((evolve x344 y355==y721 && evolve x344 y367==y722) && (evolve x344 y412==y725 && evolve x344 y421==y726)) && ((evolve x344 y424==y727 && evolve x344 y441==y731) && (evolve x345 y371==y734 && evolve x345 y475==y739))) && (((evolve x346 y478==y747 && evolve x352 y368==y757) && (evolve x352 y373==y758 && evolve x352 y390==y759)) && ((evolve x352 y417==y761 && evolve x352 y449==y763) && (evolve x352 y467==y767 && evolve x352 y474==y768)))) && ((((evolve x352 y475==y769 && evolve x353 y478==y776) && (evolve x208 y536==y867 && evolve x209 y545==y871)) && ((evolve x209 y549==y875 && evolve x209 y553==y877) && (evolve x209 y563==y881 && evolve x209 y576==y882))) && (((evolve x209 y578==y883 && evolve x210 y629==y884) && (evolve x210 y630==y885 && evolve x210 y633==y886)) && ((evolve x210 y687==y887 && evolve x210 y690==y888) && (evolve x210 y696==y889 && evolve x210 y704==y890)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s12 : (((((evolve x210 y726=y891 ∧ evolve x210 y731=y892) ∧ (evolve x216 y547=y893 ∧ evolve x216 y549=y894)) ∧ ((evolve x216 y553=y895 ∧ evolve x216 y581=y896) ∧ (evolve x216 y677=y897 ∧ evolve x217 y588=y898))) ∧ (((evolve x217 y590=y899 ∧ evolve x217 y593=y900) ∧ (evolve x217 y610=y901 ∧ evolve x217 y611=y902)) ∧ ((evolve x217 y613=y903 ∧ evolve x217 y614=y904) ∧ (evolve x217 y678=y905 ∧ evolve x217 y688=y906)))) ∧ ((((evolve x218 y589=y907 ∧ evolve x218 y591=y908) ∧ (evolve x218 y596=y909 ∧ evolve x218 y608=y910)) ∧ ((evolve x218 y612=y911 ∧ evolve x218 y689=y912) ∧ (evolve x218 y693=y913 ∧ evolve x218 y719=y914))) ∧ (((evolve x218 y727=y915 ∧ evolve x265 y543=y917) ∧ (evolve x265 y548=y919 ∧ evolve x265 y578=y920)) ∧ ((evolve x265 y579=y921 ∧ evolve x265 y607=y922) ∧ (evolve x265 y672=y923 ∧ evolve x272 y537=y924))))) := by
  have h : ((((((evolve x210 y726==y891 && evolve x210 y731==y892) && (evolve x216 y547==y893 && evolve x216 y549==y894)) && ((evolve x216 y553==y895 && evolve x216 y581==y896) && (evolve x216 y677==y897 && evolve x217 y588==y898))) && (((evolve x217 y590==y899 && evolve x217 y593==y900) && (evolve x217 y610==y901 && evolve x217 y611==y902)) && ((evolve x217 y613==y903 && evolve x217 y614==y904) && (evolve x217 y678==y905 && evolve x217 y688==y906)))) && ((((evolve x218 y589==y907 && evolve x218 y591==y908) && (evolve x218 y596==y909 && evolve x218 y608==y910)) && ((evolve x218 y612==y911 && evolve x218 y689==y912) && (evolve x218 y693==y913 && evolve x218 y719==y914))) && (((evolve x218 y727==y915 && evolve x265 y543==y917) && (evolve x265 y548==y919 && evolve x265 y578==y920)) && ((evolve x265 y579==y921 && evolve x265 y607==y922) && (evolve x265 y672==y923 && evolve x272 y537==y924)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s13 : (((((evolve x272 y551=y926 ∧ evolve x272 y553=y927) ∧ (evolve x272 y578=y928 ∧ evolve x272 y579=y929)) ∧ ((evolve x272 y670=y930 ∧ evolve x272 y676=y931) ∧ (evolve x272 y677=y932 ∧ evolve x273 y558=y934))) ∧ (((evolve x273 y559=y935 ∧ evolve x273 y585=y939) ∧ (evolve x273 y610=y949 ∧ evolve x273 y612=y950)) ∧ ((evolve x273 y614=y951 ∧ evolve x273 y675=y953) ∧ (evolve x273 y678=y954 ∧ evolve x273 y683=y956)))) ∧ ((((evolve x273 y686=y957 ∧ evolve x273 y687=y958) ∧ (evolve x273 y689=y959 ∧ evolve x273 y693=y961)) ∧ ((evolve x274 y631=y963 ∧ evolve x274 y632=y964) ∧ (evolve x274 y636=y965 ∧ evolve x274 y705=y966))) ∧ (((evolve x274 y707=y967 ∧ evolve x274 y711=y968) ∧ (evolve x274 y714=y969 ∧ evolve x274 y725=y970)) ∧ ((evolve x274 y768=y971 ∧ evolve x280 y543=y972) ∧ (evolve x280 y558=y975 ∧ evolve x280 y561=y976))))) := by
  have h : ((((((evolve x272 y551==y926 && evolve x272 y553==y927) && (evolve x272 y578==y928 && evolve x272 y579==y929)) && ((evolve x272 y670==y930 && evolve x272 y676==y931) && (evolve x272 y677==y932 && evolve x273 y558==y934))) && (((evolve x273 y559==y935 && evolve x273 y585==y939) && (evolve x273 y610==y949 && evolve x273 y612==y950)) && ((evolve x273 y614==y951 && evolve x273 y675==y953) && (evolve x273 y678==y954 && evolve x273 y683==y956)))) && ((((evolve x273 y686==y957 && evolve x273 y687==y958) && (evolve x273 y689==y959 && evolve x273 y693==y961)) && ((evolve x274 y631==y963 && evolve x274 y632==y964) && (evolve x274 y636==y965 && evolve x274 y705==y966))) && (((evolve x274 y707==y967 && evolve x274 y711==y968) && (evolve x274 y714==y969 && evolve x274 y725==y970)) && ((evolve x274 y768==y971 && evolve x280 y543==y972) && (evolve x280 y558==y975 && evolve x280 y561==y976)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s14 : (((((evolve x280 y564=y977 ∧ evolve x280 y565=y978) ∧ (evolve x280 y566=y979 ∧ evolve x280 y569=y980)) ∧ ((evolve x280 y570=y981 ∧ evolve x280 y585=y982) ∧ (evolve x280 y589=y983 ∧ evolve x280 y590=y984))) ∧ (((evolve x280 y611=y987 ∧ evolve x280 y614=y988) ∧ (evolve x280 y671=y989 ∧ evolve x280 y679=y990)) ∧ ((evolve x280 y680=y991 ∧ evolve x280 y684=y992) ∧ (evolve x280 y686=y993 ∧ evolve x280 y689=y994)))) ∧ ((((evolve x281 y568=y999 ∧ evolve x281 y571=y1000) ∧ (evolve x281 y620=y1004 ∧ evolve x281 y662=y1013)) ∧ ((evolve x281 y697=y1014 ∧ evolve x281 y704=y1016) ∧ (evolve x281 y707=y1017 ∧ evolve x281 y714=y1020))) ∧ (((evolve x281 y719=y1022 ∧ evolve x281 y721=y1023) ∧ (evolve x281 y726=y1025 ∧ evolve x281 y731=y1027)) ∧ ((evolve x281 y761=y1029 ∧ evolve x281 y768=y1031) ∧ (evolve x282 y645=y1036 ∧ evolve x282 y649=y1040))))) := by
  have h : ((((((evolve x280 y564==y977 && evolve x280 y565==y978) && (evolve x280 y566==y979 && evolve x280 y569==y980)) && ((evolve x280 y570==y981 && evolve x280 y585==y982) && (evolve x280 y589==y983 && evolve x280 y590==y984))) && (((evolve x280 y611==y987 && evolve x280 y614==y988) && (evolve x280 y671==y989 && evolve x280 y679==y990)) && ((evolve x280 y680==y991 && evolve x280 y684==y992) && (evolve x280 y686==y993 && evolve x280 y689==y994)))) && ((((evolve x281 y568==y999 && evolve x281 y571==y1000) && (evolve x281 y620==y1004 && evolve x281 y662==y1013)) && ((evolve x281 y697==y1014 && evolve x281 y704==y1016) && (evolve x281 y707==y1017 && evolve x281 y714==y1020))) && (((evolve x281 y719==y1022 && evolve x281 y721==y1023) && (evolve x281 y726==y1025 && evolve x281 y731==y1027)) && ((evolve x281 y761==y1029 && evolve x281 y768==y1031) && (evolve x282 y645==y1036 && evolve x282 y649==y1040)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s15 : (((((evolve x282 y653=y1041 ∧ evolve x282 y665=y1043) ∧ (evolve x282 y667=y1044 ∧ evolve x282 y717=y1048)) ∧ ((evolve x288 y597=y1065 ∧ evolve x288 y628=y1066) ∧ (evolve x288 y660=y1068 ∧ evolve x288 y700=y1069))) ∧ (((evolve x288 y734=y1070 ∧ evolve x289 y640=y1071) ∧ (evolve x289 y647=y1073 ∧ evolve x289 y667=y1074)) ∧ ((evolve x289 y668=y1075 ∧ evolve x289 y701=y1076) ∧ (evolve x289 y759=y1077 ∧ evolve x320 y540=y1078)))) ∧ ((((evolve x320 y572=y1079 ∧ evolve x328 y538=y1080) ∧ (evolve x328 y543=y1081 ∧ evolve x328 y551=y1082)) ∧ ((evolve x328 y552=y1083 ∧ evolve x328 y553=y1084) ∧ (evolve x328 y563=y1085 ∧ evolve x328 y574=y1086))) ∧ (((evolve x328 y575=y1087 ∧ evolve x328 y577=y1088) ∧ (evolve x328 y578=y1089 ∧ evolve x328 y589=y1090)) ∧ ((evolve x328 y605=y1091 ∧ evolve x328 y607=y1092) ∧ (evolve x328 y613=y1093 ∧ evolve x328 y614=y1094))))) := by
  have h : ((((((evolve x282 y653==y1041 && evolve x282 y665==y1043) && (evolve x282 y667==y1044 && evolve x282 y717==y1048)) && ((evolve x288 y597==y1065 && evolve x288 y628==y1066) && (evolve x288 y660==y1068 && evolve x288 y700==y1069))) && (((evolve x288 y734==y1070 && evolve x289 y640==y1071) && (evolve x289 y647==y1073 && evolve x289 y667==y1074)) && ((evolve x289 y668==y1075 && evolve x289 y701==y1076) && (evolve x289 y759==y1077 && evolve x320 y540==y1078)))) && ((((evolve x320 y572==y1079 && evolve x328 y538==y1080) && (evolve x328 y543==y1081 && evolve x328 y551==y1082)) && ((evolve x328 y552==y1083 && evolve x328 y553==y1084) && (evolve x328 y563==y1085 && evolve x328 y574==y1086))) && (((evolve x328 y575==y1087 && evolve x328 y577==y1088) && (evolve x328 y578==y1089 && evolve x328 y589==y1090)) && ((evolve x328 y605==y1091 && evolve x328 y607==y1092) && (evolve x328 y613==y1093 && evolve x328 y614==y1094)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s16 : (((((evolve x328 y670=y1095 ∧ evolve x328 y671=y1096) ∧ (evolve x328 y674=y1098 ∧ evolve x328 y675=y1099)) ∧ ((evolve x329 y580=y1101 ∧ evolve x329 y627=y1102) ∧ (evolve x329 y681=y1103 ∧ evolve x336 y558=y1105))) ∧ (((evolve x336 y585=y1107 ∧ evolve x336 y590=y1108) ∧ (evolve x336 y606=y1111 ∧ evolve x336 y609=y1112)) ∧ ((evolve x336 y681=y1114 ∧ evolve x336 y685=y1115) ∧ (evolve x337 y560=y1122 ∧ evolve x337 y562=y1123)))) ∧ ((((evolve x337 y568=y1124 ∧ evolve x337 y603=y1125) ∧ (evolve x337 y604=y1126 ∧ evolve x337 y629=y1128)) ∧ ((evolve x337 y631=y1129 ∧ evolve x337 y640=y1130) ∧ (evolve x337 y705=y1134 ∧ evolve x337 y714=y1139))) ∧ (((evolve x337 y721=y1142 ∧ evolve x337 y722=y1143) ∧ (evolve x337 y726=y1144 ∧ evolve x337 y757=y1149)) ∧ ((evolve x338 y648=y1156 ∧ evolve x338 y649=y1157) ∧ (evolve x338 y653=y1158 ∧ evolve x338 y739=y1159))))) := by
  have h : ((((((evolve x328 y670==y1095 && evolve x328 y671==y1096) && (evolve x328 y674==y1098 && evolve x328 y675==y1099)) && ((evolve x329 y580==y1101 && evolve x329 y627==y1102) && (evolve x329 y681==y1103 && evolve x336 y558==y1105))) && (((evolve x336 y585==y1107 && evolve x336 y590==y1108) && (evolve x336 y606==y1111 && evolve x336 y609==y1112)) && ((evolve x336 y681==y1114 && evolve x336 y685==y1115) && (evolve x337 y560==y1122 && evolve x337 y562==y1123)))) && ((((evolve x337 y568==y1124 && evolve x337 y603==y1125) && (evolve x337 y604==y1126 && evolve x337 y629==y1128)) && ((evolve x337 y631==y1129 && evolve x337 y640==y1130) && (evolve x337 y705==y1134 && evolve x337 y714==y1139))) && (((evolve x337 y721==y1142 && evolve x337 y722==y1143) && (evolve x337 y726==y1144 && evolve x337 y757==y1149)) && ((evolve x338 y648==y1156 && evolve x338 y649==y1157) && (evolve x338 y653==y1158 && evolve x338 y739==y1159)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s17 : (((((evolve x338 y769=y1160 ∧ evolve x344 y568=y1161) ∧ (evolve x344 y620=y1163 ∧ evolve x344 y631=y1164)) ∧ ((evolve x344 y660=y1165 ∧ evolve x344 y697=y1166) ∧ (evolve x344 y702=y1167 ∧ evolve x344 y718=y1168))) ∧ (((evolve x345 y650=y1178 ∧ evolve x345 y653=y1179) ∧ (evolve x345 y658=y1180 ∧ evolve x345 y667=y1181)) ∧ ((evolve x345 y668=y1182 ∧ evolve x345 y758=y1185) ∧ (evolve x345 y767=y1186 ∧ evolve x345 y769=y1187)))) ∧ ((((evolve x346 y659=y1190 ∧ evolve x352 y629=y1200) ∧ (evolve x352 y640=y1202 ∧ evolve x352 y650=y1203)) ∧ ((evolve x352 y652=y1205 ∧ evolve x352 y653=y1206) ∧ (evolve x352 y663=y1207 ∧ evolve x352 y664=y1208))) ∧ (((evolve x352 y666=y1209 ∧ evolve x352 y667=y1210) ∧ (evolve x352 y669=y1211 ∧ evolve x352 y701=y1212)) ∧ ((evolve x352 y703=y1213 ∧ evolve x352 y711=y1214) ∧ (evolve x352 y714=y1215 ∧ evolve x352 y717=y1216))))) := by
  have h : ((((((evolve x338 y769==y1160 && evolve x344 y568==y1161) && (evolve x344 y620==y1163 && evolve x344 y631==y1164)) && ((evolve x344 y660==y1165 && evolve x344 y697==y1166) && (evolve x344 y702==y1167 && evolve x344 y718==y1168))) && (((evolve x345 y650==y1178 && evolve x345 y653==y1179) && (evolve x345 y658==y1180 && evolve x345 y667==y1181)) && ((evolve x345 y668==y1182 && evolve x345 y758==y1185) && (evolve x345 y767==y1186 && evolve x345 y769==y1187)))) && ((((evolve x346 y659==y1190 && evolve x352 y629==y1200) && (evolve x352 y640==y1202 && evolve x352 y650==y1203)) && ((evolve x352 y652==y1205 && evolve x352 y653==y1206) && (evolve x352 y663==y1207 && evolve x352 y664==y1208))) && (((evolve x352 y666==y1209 && evolve x352 y667==y1210) && (evolve x352 y669==y1211 && evolve x352 y701==y1212)) && ((evolve x352 y703==y1213 && evolve x352 y711==y1214) && (evolve x352 y714==y1215 && evolve x352 y717==y1216)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s18 : ((evolve x352 y757=y1220 ∧ (evolve x352 y758=y1221 ∧ evolve x352 y761=y1223)) ∧ (evolve x352 y763=y1224 ∧ (evolve x360 y747=y1271 ∧ evolve x360 y776=y1272))) := by
  have h : (((evolve x352 y757==y1220 && (evolve x352 y758==y1221 && evolve x352 y761==y1223)) && (evolve x352 y763==y1224 && (evolve x360 y747==y1271 && evolve x360 y776==y1272)))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
def z0:=collect 145 x145 ox145 nilPlan y0 checkM_s0.1.1.1.1.1
def z1:=collect 210 x210 ox210 nilPlan y1 checkM_s0.1.1.1.1.2
def z2:=collect 216 x216 ox216 nilPlan y2 checkM_s0.1.1.1.2.1
def z3:=collect 217 x217 ox217 nilPlan y3 checkM_s0.1.1.1.2.2
def z4:=collect 218 x218 ox218 nilPlan y4 checkM_s0.1.1.2.1.1
def z5:=collect 265 x265 ox265 nilPlan y5 checkM_s0.1.1.2.1.2
def z6:=collect 274 x274 ox274 nilPlan y6 checkM_s0.1.1.2.2.1
def z7:=collect 283 x283 ox283 nilPlan y7 checkM_s0.1.1.2.2.2
def z8:=collect 288 x288 ox288 nilPlan y8 checkM_s0.1.2.1.1.1
def z9:=collect 289 x289 ox289 nilPlan y9 checkM_s0.1.2.1.1.2
def z10:=collect 320 x320 ox320 nilPlan y10 checkM_s0.1.2.1.2.1
def z11:=collect 328 x328 ox328 nilPlan y11 checkM_s0.1.2.1.2.2
def z12:=collect 329 x329 ox329 nilPlan y12 checkM_s0.1.2.2.1.1
def z13:=collect 336 x336 ox336 nilPlan y13 checkM_s0.1.2.2.1.2
def z14:=collect 338 x338 ox338 nilPlan y14 checkM_s0.1.2.2.2.1
def z15:=collect 344 x344 ox344 nilPlan y15 checkM_s0.1.2.2.2.2
def z16:=collect 352 x352 ox352 nilPlan y16 checkM_s0.2.1.1.1.1
def z18:=collect 360 x360 ox360 nilPlan y18 checkM_s0.2.1.1.1.2
def z31:=collect 264 x264 ox264 z0 y31 checkM_s0.2.1.1.2.1
def z32:=collect 264 x264 ox264 z10 y32 checkM_s0.2.1.1.2.2
def z33:=collect 272 x272 ox272 z2 y33 checkM_s0.2.1.2.1.1
def z34:=collect 272 x272 ox272 z5 y34 checkM_s0.2.1.2.1.2
def z35:=collect 272 x272 ox272 z11 y35 checkM_s0.2.1.2.2.1
def z36:=collect 272 x272 ox272 z12 y36 checkM_s0.2.1.2.2.2
def z37:=collect 273 x273 ox273 z1 y37 checkM_s0.2.2.1.1.1
def z38:=collect 273 x273 ox273 z3 y38 checkM_s0.2.2.1.1.2
def z39:=collect 273 x273 ox273 z4 y39 checkM_s0.2.2.1.2.1
def z40:=collect 273 x273 ox273 z13 y40 checkM_s0.2.2.1.2.2
def z44:=collect 280 x280 ox280 z1 y44 checkM_s0.2.2.2.1.1
def z45:=collect 280 x280 ox280 z5 y45 checkM_s0.2.2.2.1.2
def z46:=collect 280 x280 ox280 z6 y46 checkM_s0.2.2.2.2.1
def z47:=collect 280 x280 ox280 z11 y47 checkM_s0.2.2.2.2.2
def z48:=collect 280 x280 ox280 z12 y48 checkM_s1.1.1.1.1.1
def z49:=collect 280 x280 ox280 z13 y49 checkM_s1.1.1.1.1.2
def z51:=collect 281 x281 ox281 z1 y51 checkM_s1.1.1.1.2.1
def z52:=collect 281 x281 ox281 z6 y52 checkM_s1.1.1.1.2.2
def z53:=collect 281 x281 ox281 z15 y53 checkM_s1.1.1.2.1.1
def z59:=collect 288 x288 ox288 z13 y59 checkM_s1.1.1.2.1.2
def z60:=collect 289 x289 ox289 z16 y60 checkM_s1.1.1.2.2.1
def z62:=collect 328 x328 ox328 z2 y62 checkM_s1.1.1.2.2.2
def z63:=collect 328 x328 ox328 z5 y63 checkM_s1.1.2.1.1.1
def z64:=collect 336 x336 ox336 z12 y64 checkM_s1.1.2.1.1.2
def z66:=collect 337 x337 ox337 z3 y66 checkM_s1.1.2.1.2.1
def z67:=collect 337 x337 ox337 z4 y67 checkM_s1.1.2.1.2.2
def z68:=collect 337 x337 ox337 z8 y68 checkM_s1.1.2.2.1.1
def z69:=collect 337 x337 ox337 z9 y69 checkM_s1.1.2.2.1.2
def z70:=collect 337 x337 ox337 z15 y70 checkM_s1.1.2.2.2.1
def z71:=collect 337 x337 ox337 z16 y71 checkM_s1.1.2.2.2.2
def z75:=collect 344 x344 ox344 z8 y75 checkM_s1.2.1.1.1.1
def z76:=collect 344 x344 ox344 z12 y76 checkM_s1.2.1.1.1.2
def z79:=collect 345 x345 ox345 z8 y79 checkM_s1.2.1.1.2.1
def z80:=collect 345 x345 ox345 z9 y80 checkM_s1.2.1.1.2.2
def z81:=collect 345 x345 ox345 z14 y81 checkM_s1.2.1.2.1.1
def z82:=collect 345 x345 ox345 z16 y82 checkM_s1.2.1.2.1.2
def z87:=collect 352 x352 ox352 z1 y87 checkM_s1.2.1.2.2.1
def z88:=collect 352 x352 ox352 z14 y88 checkM_s1.2.1.2.2.2
def z92:=collect 353 x353 ox353 z7 y92 checkM_s1.2.2.1.1.1
def z93:=collect 353 x353 ox353 z18 y93 checkM_s1.2.2.1.1.2
def z111:=collect 137 x137 ox137 z47 y111 checkM_s1.2.2.1.2.1
def z112:=collect 145 x145 ox145 z35 y112 checkM_s1.2.2.1.2.2
def z113:=collect 145 x145 ox145 z49 y113 checkM_s1.2.2.2.1.1
def z114:=collect 201 x201 ox201 z35 y114 checkM_s1.2.2.2.1.2
def z115:=collect 208 x208 ox208 z31 y115 checkM_s1.2.2.2.2.1
def z116:=collect 208 x208 ox208 z32 y116 checkM_s1.2.2.2.2.2
def z117:=collect 209 x209 ox209 z33 y117 checkM_s2.1.1.1.1.1
def z118:=collect 209 x209 ox209 z34 y118 checkM_s2.1.1.1.1.2
def z119:=collect 209 x209 ox209 z35 y119 checkM_s2.1.1.1.2.1
def z120:=collect 209 x209 ox209 z36 y120 checkM_s2.1.1.1.2.2
def z121:=collect 209 x209 ox209 z45 y121 checkM_s2.1.1.2.1.1
def z122:=collect 209 x209 ox209 z47 y122 checkM_s2.1.1.2.1.2
def z123:=collect 209 x209 ox209 z48 y123 checkM_s2.1.1.2.2.1
def z124:=collect 209 x209 ox209 z49 y124 checkM_s2.1.1.2.2.2
def z126:=collect 209 x209 ox209 z62 y126 checkM_s2.1.2.1.1.1
def z127:=collect 209 x209 ox209 z63 y127 checkM_s2.1.2.1.1.2
def z132:=collect 210 x210 ox210 z70 y132 checkM_s2.1.2.1.2.1
def z133:=collect 217 x217 ox217 z47 y133 checkM_s2.1.2.1.2.2
def z134:=collect 217 x217 ox217 z49 y134 checkM_s2.1.2.2.1.1
def z135:=collect 218 x218 ox218 z49 y135 checkM_s2.1.2.2.1.2
def z136:=collect 218 x218 ox218 z53 y136 checkM_s2.1.2.2.2.1
def z137:=collect 265 x265 ox265 z35 y137 checkM_s2.1.2.2.2.2
def z139:=collect 273 x273 ox273 z44 y139 checkM_s2.2.1.1.1.1
def z140:=collect 273 x273 ox273 z47 y140 checkM_s2.2.1.1.1.2
def z141:=collect 273 x273 ox273 z48 y141 checkM_s2.2.1.1.2.1
def z144:=collect 273 x273 ox273 z75 y144 checkM_s2.2.1.1.2.2
def z145:=collect 273 x273 ox273 z76 y145 checkM_s2.2.1.2.1.1
def z147:=collect 274 x274 ox274 z70 y147 checkM_s2.2.1.2.1.2
def z148:=collect 274 x274 ox274 z71 y148 checkM_s2.2.1.2.2.1
def z149:=collect 280 x280 ox280 z38 y149 checkM_s2.2.1.2.2.2
def z150:=collect 280 x280 ox280 z39 y150 checkM_s2.2.2.1.1.1
def z151:=collect 280 x280 ox280 z40 y151 checkM_s2.2.2.1.1.2
def z155:=collect 280 x280 ox280 z66 y155 checkM_s2.2.2.1.2.1
def z156:=collect 280 x280 ox280 z67 y156 checkM_s2.2.2.1.2.2
def z158:=collect 281 x281 ox281 z59 y158 checkM_s2.2.2.2.1.1
def z159:=collect 281 x281 ox281 z64 y159 checkM_s2.2.2.2.1.2
def z160:=collect 281 x281 ox281 z67 y160 checkM_s2.2.2.2.2.1
def z161:=collect 281 x281 ox281 z68 y161 checkM_s2.2.2.2.2.2
def z162:=collect 281 x281 ox281 z71 y162 checkM_s3.1.1.1.1.1
def z165:=collect 281 x281 ox281 z87 y165 checkM_s3.1.1.1.1.2
def z169:=collect 282 x282 ox282 z60 y169 checkM_s3.1.1.1.2.1
def z170:=collect 282 x282 ox282 z68 y170 checkM_s3.1.1.1.2.2
def z171:=collect 282 x282 ox282 z69 y171 checkM_s3.1.1.2.1.1
def z172:=collect 282 x282 ox282 z70 y172 checkM_s3.1.1.2.1.2
def z173:=collect 282 x282 ox282 z71 y173 checkM_s3.1.1.2.2.1
def z177:=collect 282 x282 ox282 z79 y177 checkM_s3.1.1.2.2.2
def z178:=collect 282 x282 ox282 z80 y178 checkM_s3.1.2.1.1.1
def z179:=collect 282 x282 ox282 z81 y179 checkM_s3.1.2.1.1.2
def z180:=collect 282 x282 ox282 z82 y180 checkM_s3.1.2.1.2.1
def z183:=collect 282 x282 ox282 z88 y183 checkM_s3.1.2.1.2.2
def z192:=collect 283 x283 ox283 z70 y192 checkM_s3.1.2.2.1.1
def z193:=collect 283 x283 ox283 z82 y193 checkM_s3.1.2.2.1.2
def z196:=collect 289 x289 ox289 z82 y196 checkM_s3.1.2.2.2.1
def z197:=collect 290 x290 ox290 z82 y197 checkM_s3.1.2.2.2.2
def z198:=collect 291 x291 ox291 z71 y198 checkM_s3.2.1.1.1.1
def z201:=collect 328 x328 ox328 z33 y201 checkM_s3.2.1.1.1.2
def z202:=collect 328 x328 ox328 z38 y202 checkM_s3.2.1.1.2.1
def z203:=collect 328 x328 ox328 z39 y203 checkM_s3.2.1.1.2.2
def z204:=collect 328 x328 ox328 z45 y204 checkM_s3.2.1.2.1.1
def z207:=collect 336 x336 ox336 z37 y207 checkM_s3.2.1.2.1.2
def z208:=collect 336 x336 ox336 z38 y208 checkM_s3.2.1.2.2.1
def z209:=collect 336 x336 ox336 z39 y209 checkM_s3.2.1.2.2.2
def z211:=collect 336 x336 ox336 z44 y211 checkM_s3.2.2.1.1.1
def z212:=collect 336 x336 ox336 z48 y212 checkM_s3.2.2.1.1.2
def z213:=collect 336 x336 ox336 z51 y213 checkM_s3.2.2.1.2.1
def z214:=collect 337 x337 ox337 z44 y214 checkM_s3.2.2.1.2.2
def z215:=collect 337 x337 ox337 z46 y215 checkM_s3.2.2.2.1.1
def z216:=collect 337 x337 ox337 z51 y216 checkM_s3.2.2.2.1.2
def z217:=collect 337 x337 ox337 z52 y217 checkM_s3.2.2.2.2.1
def z218:=collect 337 x337 ox337 z53 y218 checkM_s3.2.2.2.2.2
def z221:=collect 344 x344 ox344 z39 y221 checkM_s4.1.1.1.1.1
def z222:=collect 344 x344 ox344 z51 y222 checkM_s4.1.1.1.1.2
def z223:=collect 344 x344 ox344 z52 y223 checkM_s4.1.1.1.2.1
def z227:=collect 344 x344 ox344 z67 y227 checkM_s4.1.1.1.2.2
def z228:=collect 344 x344 ox344 z68 y228 checkM_s4.1.1.2.1.1
def z233:=collect 346 x346 ox346 z92 y233 checkM_s4.1.1.2.1.2
def z234:=collect 346 x346 ox346 z93 y234 checkM_s4.1.1.2.2.1
def z240:=collect 352 x352 ox352 z52 y240 checkM_s4.1.1.2.2.2
def z242:=collect 352 x352 ox352 z69 y242 checkM_s4.1.2.1.1.1
def z245:=collect 352 x352 ox352 z81 y245 checkM_s4.1.2.1.1.2
def z292:=collect 137 x137 ox137 z111 y292 checkM_s4.1.2.1.2.1
def z293:=collect 145 x145 ox145 z113 y293 checkM_s4.1.2.1.2.2
def z296:=collect 209 x209 ox209 z119 y296 checkM_s4.1.2.2.1.1
def z297:=collect 209 x209 ox209 z120 y297 checkM_s4.1.2.2.1.2
def z298:=collect 209 x209 ox209 z122 y298 checkM_s4.1.2.2.2.1
def z299:=collect 209 x209 ox209 z123 y299 checkM_s4.1.2.2.2.2
def z300:=collect 209 x209 ox209 z124 y300 checkM_s4.2.1.1.1.1
def z302:=collect 209 x209 ox209 z127 y302 checkM_s4.2.1.1.1.2
def z307:=collect 209 x209 ox209 z204 y307 checkM_s4.2.1.1.2.1
def z308:=collect 210 x210 ox210 z213 y308 checkM_s4.2.1.1.2.2
def z311:=collect 216 x216 ox216 z201 y311 checkM_s4.2.1.2.1.1
def z313:=collect 218 x218 ox218 z221 y313 checkM_s4.2.1.2.1.2
def z314:=collect 264 x264 ox264 z115 y314 checkM_s4.2.1.2.2.1
def z315:=collect 264 x264 ox264 z116 y315 checkM_s4.2.1.2.2.2
def z318:=collect 265 x265 ox265 z127 y318 checkM_s4.2.2.1.1.1
def z320:=collect 272 x272 ox272 z114 y320 checkM_s4.2.2.1.1.2
def z321:=collect 272 x272 ox272 z117 y321 checkM_s4.2.2.1.2.1
def z322:=collect 272 x272 ox272 z118 y322 checkM_s4.2.2.1.2.2
def z323:=collect 272 x272 ox272 z119 y323 checkM_s4.2.2.2.1.1
def z324:=collect 272 x272 ox272 z201 y324 checkM_s4.2.2.2.1.2
def z325:=collect 273 x273 ox273 z141 y325 checkM_s4.2.2.2.2.1
def z328:=collect 273 x273 ox273 z149 y328 checkM_s4.2.2.2.2.2
def z329:=collect 273 x273 ox273 z150 y329 checkM_s5.1.1.1.1.1
def z330:=collect 273 x273 ox273 z151 y330 checkM_s5.1.1.1.1.2
def z332:=collect 273 x273 ox273 z207 y332 checkM_s5.1.1.1.2.1
def z334:=collect 273 x273 ox273 z211 y334 checkM_s5.1.1.1.2.2
def z335:=collect 273 x273 ox273 z212 y335 checkM_s5.1.1.2.1.1
def z337:=collect 280 x280 ox280 z121 y337 checkM_s5.1.1.2.1.2
def z338:=collect 280 x280 ox280 z134 y338 checkM_s5.1.1.2.2.1
def z339:=collect 280 x280 ox280 z139 y339 checkM_s5.1.1.2.2.2
def z340:=collect 280 x280 ox280 z140 y340 checkM_s5.1.2.1.1.1
def z342:=collect 280 x280 ox280 z202 y342 checkM_s5.1.2.1.1.2
def z343:=collect 280 x280 ox280 z203 y343 checkM_s5.1.2.1.2.1
def z344:=collect 280 x280 ox280 z204 y344 checkM_s5.1.2.1.2.2
def z345:=collect 280 x280 ox280 z208 y345 checkM_s5.1.2.2.1.1
def z346:=collect 280 x280 ox280 z209 y346 checkM_s5.1.2.2.1.2
def z347:=collect 280 x280 ox280 z211 y347 checkM_s5.1.2.2.2.1
def z348:=collect 280 x280 ox280 z215 y348 checkM_s5.1.2.2.2.2
def z349:=collect 281 x281 ox281 z136 y349 checkM_s5.2.1.1.1.1
def z353:=collect 281 x281 ox281 z216 y353 checkM_s5.2.1.1.1.2
def z354:=collect 281 x281 ox281 z217 y354 checkM_s5.2.1.1.2.1
def z355:=collect 281 x281 ox281 z218 y355 checkM_s5.2.1.1.2.2
def z357:=collect 281 x281 ox281 z227 y357 checkM_s5.2.1.2.1.1
def z358:=collect 281 x281 ox281 z228 y358 checkM_s5.2.1.2.1.2
def z365:=collect 282 x282 ox282 z169 y365 checkM_s5.2.1.2.2.1
def z366:=collect 282 x282 ox282 z170 y366 checkM_s5.2.1.2.2.2
def z367:=collect 282 x282 ox282 z172 y367 checkM_s5.2.2.1.1.1
def z368:=collect 282 x282 ox282 z173 y368 checkM_s5.2.2.1.1.2
def z371:=collect 282 x282 ox282 z177 y371 checkM_s5.2.2.1.2.1
def z373:=collect 282 x282 ox282 z180 y373 checkM_s5.2.2.1.2.2
def z383:=collect 282 x282 ox282 z242 y383 checkM_s5.2.2.2.1.1
def z386:=collect 283 x283 ox283 z192 y386 checkM_s5.2.2.2.1.2
def z390:=collect 289 x289 ox289 z169 y390 checkM_s5.2.2.2.2.1
def z393:=collect 291 x291 ox291 z198 y393 checkM_s5.2.2.2.2.2
def z394:=collect 328 x328 ox328 z112 y394 checkM_s6.1.1.1.1.1
def z395:=collect 328 x328 ox328 z118 y395 checkM_s6.1.1.1.1.2
def z396:=collect 328 x328 ox328 z126 y396 checkM_s6.1.1.1.2.1
def z397:=collect 328 x328 ox328 z133 y397 checkM_s6.1.1.1.2.2
def z398:=collect 328 x328 ox328 z137 y398 checkM_s6.1.1.2.1.1
def z399:=collect 328 x328 ox328 z201 y399 checkM_s6.1.1.2.1.2
def z400:=collect 328 x328 ox328 z202 y400 checkM_s6.1.1.2.2.1
def z404:=collect 336 x336 ox336 z135 y404 checkM_s6.1.1.2.2.2
def z407:=collect 336 x336 ox336 z158 y407 checkM_s6.1.2.1.1.1
def z408:=collect 336 x336 ox336 z159 y408 checkM_s6.1.2.1.1.2
def z411:=collect 336 x336 ox336 z209 y411 checkM_s6.1.2.1.2.1
def z412:=collect 337 x337 ox337 z147 y412 checkM_s6.1.2.1.2.2
def z413:=collect 337 x337 ox337 z155 y413 checkM_s6.1.2.2.1.1
def z414:=collect 337 x337 ox337 z156 y414 checkM_s6.1.2.2.1.2
def z415:=collect 337 x337 ox337 z160 y415 checkM_s6.1.2.2.2.1
def z416:=collect 337 x337 ox337 z161 y416 checkM_s6.1.2.2.2.2
def z417:=collect 337 x337 ox337 z162 y417 checkM_s6.2.1.1.1.1
def z418:=collect 337 x337 ox337 z165 y418 checkM_s6.2.1.1.1.2
def z419:=collect 337 x337 ox337 z171 y419 checkM_s6.2.1.1.2.1
def z420:=collect 337 x337 ox337 z214 y420 checkM_s6.2.1.1.2.2
def z421:=collect 337 x337 ox337 z222 y421 checkM_s6.2.1.2.1.1
def z422:=collect 337 x337 ox337 z223 y422 checkM_s6.2.1.2.1.2
def z424:=collect 337 x337 ox337 z227 y424 checkM_s6.2.1.2.2.1
def z426:=collect 337 x337 ox337 z240 y426 checkM_s6.2.1.2.2.2
def z428:=collect 337 x337 ox337 z242 y428 checkM_s6.2.2.1.1.1
def z433:=collect 338 x338 ox338 z245 y433 checkM_s6.2.2.1.1.2
def z434:=collect 344 x344 ox344 z132 y434 checkM_s6.2.2.1.2.1
def z435:=collect 344 x344 ox344 z144 y435 checkM_s6.2.2.1.2.2
def z436:=collect 344 x344 ox344 z145 y436 checkM_s6.2.2.2.1.1
def z441:=collect 344 x344 ox344 z222 y441 checkM_s6.2.2.2.1.2
def z447:=collect 345 x345 ox345 z178 y447 checkM_s6.2.2.2.2.1
def z448:=collect 345 x345 ox345 z179 y448 checkM_s6.2.2.2.2.2
def z449:=collect 345 x345 ox345 z180 y449 checkM_s7.1.1.1.1.1
def z451:=collect 345 x345 ox345 z197 y451 checkM_s7.1.1.1.1.2
def z452:=collect 345 x345 ox345 z245 y452 checkM_s7.1.1.1.2.1
def z464:=collect 352 x352 ox352 z148 y464 checkM_s7.1.1.1.2.2
def z467:=collect 352 x352 ox352 z178 y467 checkM_s7.1.1.2.1.1
def z469:=collect 352 x352 ox352 z183 y469 checkM_s7.1.1.2.1.2
def z470:=collect 352 x352 ox352 z193 y470 checkM_s7.1.1.2.2.1
def z471:=collect 352 x352 ox352 z196 y471 checkM_s7.1.1.2.2.2
def z474:=collect 352 x352 ox352 z240 y474 checkM_s7.1.2.1.1.1
def z475:=collect 352 x352 ox352 z245 y475 checkM_s7.1.2.1.1.2
def z477:=collect 353 x353 ox353 z233 y477 checkM_s7.1.2.1.2.1
def z478:=collect 353 x353 ox353 z234 y478 checkM_s7.1.2.1.2.2
def z536:=collect 145 x145 ox145 z314 y536 checkM_s7.1.2.2.1.1
def z537:=collect 145 x145 ox145 z394 y537 checkM_s7.1.2.2.1.2
def z538:=collect 201 x201 ox201 z320 y538 checkM_s7.1.2.2.2.1
def z540:=collect 208 x208 ox208 z315 y540 checkM_s7.1.2.2.2.2
def z543:=collect 209 x209 ox209 z307 y543 checkM_s7.2.1.1.1.1
def z545:=collect 209 x209 ox209 z311 y545 checkM_s7.2.1.1.1.2
def z547:=collect 209 x209 ox209 z321 y547 checkM_s7.2.1.1.2.1
def z548:=collect 209 x209 ox209 z322 y548 checkM_s7.2.1.1.2.2
def z549:=collect 209 x209 ox209 z324 y549 checkM_s7.2.1.2.1.1
def z551:=collect 209 x209 ox209 z395 y551 checkM_s7.2.1.2.1.2
def z552:=collect 209 x209 ox209 z396 y552 checkM_s7.2.1.2.2.1
def z553:=collect 209 x209 ox209 z399 y553 checkM_s7.2.1.2.2.2
def z558:=collect 210 x210 ox210 z334 y558 checkM_s7.2.2.1.1.1
def z559:=collect 210 x210 ox210 z339 y559 checkM_s7.2.2.1.1.2
def z560:=collect 210 x210 ox210 z418 y560 checkM_s7.2.2.1.2.1
def z561:=collect 210 x210 ox210 z420 y561 checkM_s7.2.2.1.2.2
def z562:=collect 210 x210 ox210 z434 y562 checkM_s7.2.2.2.1.1
def z563:=collect 216 x216 ox216 z396 y563 checkM_s7.2.2.2.1.2
def z564:=collect 217 x217 ox217 z328 y564 checkM_s7.2.2.2.2.1
def z565:=collect 217 x217 ox217 z413 y565 checkM_s7.2.2.2.2.2
def z566:=collect 218 x218 ox218 z343 y566 checkM_s8.1.1.1.1.1
def z568:=collect 218 x218 ox218 z357 y568 checkM_s8.1.1.1.1.2
def z569:=collect 218 x218 ox218 z404 y569 checkM_s8.1.1.1.2.1
def z570:=collect 218 x218 ox218 z414 y570 checkM_s8.1.1.1.2.2
def z571:=collect 218 x218 ox218 z415 y571 checkM_s8.1.1.2.1.1
def z572:=collect 264 x264 ox264 z315 y572 checkM_s8.1.1.2.1.2
def z574:=collect 265 x265 ox265 z302 y574 checkM_s8.1.1.2.2.1
def z575:=collect 265 x265 ox265 z307 y575 checkM_s8.1.1.2.2.2
def z576:=collect 265 x265 ox265 z337 y576 checkM_s8.1.2.1.1.1
def z577:=collect 265 x265 ox265 z344 y577 checkM_s8.1.2.1.1.2
def z578:=collect 265 x265 ox265 z395 y578 checkM_s8.1.2.1.2.1
def z579:=collect 265 x265 ox265 z398 y579 checkM_s8.1.2.1.2.2
def z580:=collect 272 x272 ox272 z297 y580 checkM_s8.1.2.2.1.1
def z581:=collect 272 x272 ox272 z399 y581 checkM_s8.1.2.2.1.2
def z585:=collect 273 x273 ox273 z334 y585 checkM_s8.1.2.2.2.1
def z588:=collect 273 x273 ox273 z342 y588 checkM_s8.1.2.2.2.2
def z589:=collect 273 x273 ox273 z343 y589 checkM_s8.2.1.1.1.1
def z590:=collect 273 x273 ox273 z345 y590 checkM_s8.2.1.1.1.2
def z591:=collect 273 x273 ox273 z346 y591 checkM_s8.2.1.1.2.1
def z593:=collect 273 x273 ox273 z400 y593 checkM_s8.2.1.1.2.2
def z596:=collect 273 x273 ox273 z411 y596 checkM_s8.2.1.2.1.1
def z597:=collect 273 x273 ox273 z435 y597 checkM_s8.2.1.2.1.2
def z603:=collect 274 x274 ox274 z348 y603 checkM_s8.2.1.2.2.1
def z604:=collect 274 x274 ox274 z354 y604 checkM_s8.2.1.2.2.2
def z605:=collect 280 x280 ox280 z292 y605 checkM_s8.2.2.1.1.1
def z606:=collect 280 x280 ox280 z293 y606 checkM_s8.2.2.1.1.2
def z607:=collect 280 x280 ox280 z307 y607 checkM_s8.2.2.1.2.1
def z608:=collect 280 x280 ox280 z329 y608 checkM_s8.2.2.1.2.2
def z609:=collect 280 x280 ox280 z334 y609 checkM_s8.2.2.2.1.1
def z610:=collect 280 x280 ox280 z342 y610 checkM_s8.2.2.2.1.2
def z611:=collect 280 x280 ox280 z345 y611 checkM_s8.2.2.2.2.1
def z612:=collect 280 x280 ox280 z346 y612 checkM_s8.2.2.2.2.2
def z613:=collect 280 x280 ox280 z397 y613 checkM_s9.1.1.1.1.1
def z614:=collect 280 x280 ox280 z400 y614 checkM_s9.1.1.1.1.2
def z620:=collect 281 x281 ox281 z357 y620 checkM_s9.1.1.1.2.1
def z627:=collect 281 x281 ox281 z408 y627 checkM_s9.1.1.1.2.2
def z628:=collect 281 x281 ox281 z416 y628 checkM_s9.1.1.2.1.1
def z629:=collect 281 x281 ox281 z418 y629 checkM_s9.1.1.2.1.2
def z630:=collect 281 x281 ox281 z421 y630 checkM_s9.1.1.2.2.1
def z631:=collect 281 x281 ox281 z422 y631 checkM_s9.1.1.2.2.2
def z632:=collect 281 x281 ox281 z426 y632 checkM_s9.1.2.1.1.1
def z633:=collect 281 x281 ox281 z441 y633 checkM_s9.1.2.1.1.2
def z636:=collect 281 x281 ox281 z474 y636 checkM_s9.1.2.1.2.1
def z640:=collect 282 x282 ox282 z383 y640 checkM_s9.1.2.1.2.2
def z645:=collect 282 x282 ox282 z433 y645 checkM_s9.1.2.2.1.1
def z647:=collect 282 x282 ox282 z447 y647 checkM_s9.1.2.2.1.2
def z648:=collect 282 x282 ox282 z448 y648 checkM_s9.1.2.2.2.1
def z649:=collect 282 x282 ox282 z452 y649 checkM_s9.1.2.2.2.2
def z650:=collect 282 x282 ox282 z467 y650 checkM_s9.2.1.1.1.1
def z652:=collect 282 x282 ox282 z469 y652 checkM_s9.2.1.1.1.2
def z653:=collect 282 x282 ox282 z475 y653 checkM_s9.2.1.1.2.1
def z658:=collect 283 x283 ox283 z470 y658 checkM_s9.2.1.1.2.2
def z659:=collect 283 x283 ox283 z477 y659 checkM_s9.2.1.2.1.1
def z660:=collect 288 x288 ox288 z358 y660 checkM_s9.2.1.2.1.2
def z662:=collect 288 x288 ox288 z407 y662 checkM_s9.2.1.2.2.1
def z663:=collect 289 x289 ox289 z365 y663 checkM_s9.2.1.2.2.2
def z664:=collect 289 x289 ox289 z383 y664 checkM_s9.2.2.1.1.1
def z665:=collect 289 x289 ox289 z419 y665 checkM_s9.2.2.1.1.2
def z666:=collect 289 x289 ox289 z428 y666 checkM_s9.2.2.1.2.1
def z667:=collect 289 x289 ox289 z467 y667 checkM_s9.2.2.1.2.2
def z668:=collect 289 x289 ox289 z471 y668 checkM_s9.2.2.2.1.1
def z669:=collect 290 x290 ox290 z451 y669 checkM_s9.2.2.2.1.2
def z670:=collect 328 x328 ox328 z296 y670 checkM_s9.2.2.2.2.1
def z671:=collect 328 x328 ox328 z298 y671 checkM_s9.2.2.2.2.2
def z672:=collect 328 x328 ox328 z318 y672 checkM_s10.1.1.1.1.1
def z674:=collect 328 x328 ox328 z323 y674 checkM_s10.1.1.1.1.2
def z675:=collect 328 x328 ox328 z340 y675 checkM_s10.1.1.1.2.1
def z676:=collect 328 x328 ox328 z395 y676 checkM_s10.1.1.1.2.2
def z677:=collect 328 x328 ox328 z399 y677 checkM_s10.1.1.2.1.1
def z678:=collect 328 x328 ox328 z400 y678 checkM_s10.1.1.2.1.2
def z679:=collect 329 x329 ox329 z299 y679 checkM_s10.1.1.2.2.1
def z680:=collect 329 x329 ox329 z325 y680 checkM_s10.1.1.2.2.2
def z681:=collect 329 x329 ox329 z335 y681 checkM_s10.1.2.1.1.1
def z683:=collect 329 x329 ox329 z436 y683 checkM_s10.1.2.1.1.2
def z684:=collect 336 x336 ox336 z300 y684 checkM_s10.1.2.1.2.1
def z685:=collect 336 x336 ox336 z308 y685 checkM_s10.1.2.1.2.2
def z686:=collect 336 x336 ox336 z330 y686 checkM_s10.1.2.2.1.1
def z687:=collect 336 x336 ox336 z332 y687 checkM_s10.1.2.2.1.2
def z688:=collect 336 x336 ox336 z338 y688 checkM_s10.1.2.2.2.1
def z689:=collect 336 x336 ox336 z346 y689 checkM_s10.1.2.2.2.2
def z690:=collect 336 x336 ox336 z347 y690 checkM_s10.2.1.1.1.1
def z693:=collect 336 x336 ox336 z411 y693 checkM_s10.2.1.1.1.2
def z696:=collect 337 x337 ox337 z353 y696 checkM_s10.2.1.1.2.1
def z697:=collect 337 x337 ox337 z357 y697 checkM_s10.2.1.1.2.2
def z700:=collect 337 x337 ox337 z366 y700 checkM_s10.2.1.2.1.1
def z701:=collect 337 x337 ox337 z383 y701 checkM_s10.2.1.2.1.2
def z702:=collect 337 x337 ox337 z386 y702 checkM_s10.2.1.2.2.1
def z703:=collect 337 x337 ox337 z393 y703 checkM_s10.2.1.2.2.2
def z704:=collect 337 x337 ox337 z421 y704 checkM_s10.2.2.1.1.1
def z705:=collect 337 x337 ox337 z422 y705 checkM_s10.2.2.1.1.2
def z707:=collect 337 x337 ox337 z426 y707 checkM_s10.2.2.1.2.1
def z711:=collect 337 x337 ox337 z464 y711 checkM_s10.2.2.1.2.2
def z714:=collect 337 x337 ox337 z474 y714 checkM_s10.2.2.2.1.1
def z717:=collect 338 x338 ox338 z469 y717 checkM_s10.2.2.2.1.2
def z718:=collect 344 x344 ox344 z313 y718 checkM_s10.2.2.2.2.1
def z719:=collect 344 x344 ox344 z349 y719 checkM_s10.2.2.2.2.2
def z721:=collect 344 x344 ox344 z355 y721 checkM_s11.1.1.1.1.1
def z722:=collect 344 x344 ox344 z367 y722 checkM_s11.1.1.1.1.2
def z725:=collect 344 x344 ox344 z412 y725 checkM_s11.1.1.1.2.1
def z726:=collect 344 x344 ox344 z421 y726 checkM_s11.1.1.1.2.2
def z727:=collect 344 x344 ox344 z424 y727 checkM_s11.1.1.2.1.1
def z731:=collect 344 x344 ox344 z441 y731 checkM_s11.1.1.2.1.2
def z734:=collect 345 x345 ox345 z371 y734 checkM_s11.1.1.2.2.1
def z739:=collect 345 x345 ox345 z475 y739 checkM_s11.1.1.2.2.2
def z747:=collect 346 x346 ox346 z478 y747 checkM_s11.1.2.1.1.1
def z757:=collect 352 x352 ox352 z368 y757 checkM_s11.1.2.1.1.2
def z758:=collect 352 x352 ox352 z373 y758 checkM_s11.1.2.1.2.1
def z759:=collect 352 x352 ox352 z390 y759 checkM_s11.1.2.1.2.2
def z761:=collect 352 x352 ox352 z417 y761 checkM_s11.1.2.2.1.1
def z763:=collect 352 x352 ox352 z449 y763 checkM_s11.1.2.2.1.2
def z767:=collect 352 x352 ox352 z467 y767 checkM_s11.1.2.2.2.1
def z768:=collect 352 x352 ox352 z474 y768 checkM_s11.1.2.2.2.2
def z769:=collect 352 x352 ox352 z475 y769 checkM_s11.2.1.1.1.1
def z776:=collect 353 x353 ox353 z478 y776 checkM_s11.2.1.1.1.2
def z867:=collect 208 x208 ox208 z536 y867 checkM_s11.2.1.1.2.1
def z871:=collect 209 x209 ox209 z545 y871 checkM_s11.2.1.1.2.2
def z875:=collect 209 x209 ox209 z549 y875 checkM_s11.2.1.2.1.1
def z877:=collect 209 x209 ox209 z553 y877 checkM_s11.2.1.2.1.2
def z881:=collect 209 x209 ox209 z563 y881 checkM_s11.2.1.2.2.1
def z882:=collect 209 x209 ox209 z576 y882 checkM_s11.2.1.2.2.2
def z883:=collect 209 x209 ox209 z578 y883 checkM_s11.2.2.1.1.1
def z884:=collect 210 x210 ox210 z629 y884 checkM_s11.2.2.1.1.2
def z885:=collect 210 x210 ox210 z630 y885 checkM_s11.2.2.1.2.1
def z886:=collect 210 x210 ox210 z633 y886 checkM_s11.2.2.1.2.2
def z887:=collect 210 x210 ox210 z687 y887 checkM_s11.2.2.2.1.1
def z888:=collect 210 x210 ox210 z690 y888 checkM_s11.2.2.2.1.2
def z889:=collect 210 x210 ox210 z696 y889 checkM_s11.2.2.2.2.1
def z890:=collect 210 x210 ox210 z704 y890 checkM_s11.2.2.2.2.2
def z891:=collect 210 x210 ox210 z726 y891 checkM_s12.1.1.1.1.1
def z892:=collect 210 x210 ox210 z731 y892 checkM_s12.1.1.1.1.2
def z893:=collect 216 x216 ox216 z547 y893 checkM_s12.1.1.1.2.1
def z894:=collect 216 x216 ox216 z549 y894 checkM_s12.1.1.1.2.2
def z895:=collect 216 x216 ox216 z553 y895 checkM_s12.1.1.2.1.1
def z896:=collect 216 x216 ox216 z581 y896 checkM_s12.1.1.2.1.2
def z897:=collect 216 x216 ox216 z677 y897 checkM_s12.1.1.2.2.1
def z898:=collect 217 x217 ox217 z588 y898 checkM_s12.1.1.2.2.2
def z899:=collect 217 x217 ox217 z590 y899 checkM_s12.1.2.1.1.1
def z900:=collect 217 x217 ox217 z593 y900 checkM_s12.1.2.1.1.2
def z901:=collect 217 x217 ox217 z610 y901 checkM_s12.1.2.1.2.1
def z902:=collect 217 x217 ox217 z611 y902 checkM_s12.1.2.1.2.2
def z903:=collect 217 x217 ox217 z613 y903 checkM_s12.1.2.2.1.1
def z904:=collect 217 x217 ox217 z614 y904 checkM_s12.1.2.2.1.2
def z905:=collect 217 x217 ox217 z678 y905 checkM_s12.1.2.2.2.1
def z906:=collect 217 x217 ox217 z688 y906 checkM_s12.1.2.2.2.2
def z907:=collect 218 x218 ox218 z589 y907 checkM_s12.2.1.1.1.1
def z908:=collect 218 x218 ox218 z591 y908 checkM_s12.2.1.1.1.2
def z909:=collect 218 x218 ox218 z596 y909 checkM_s12.2.1.1.2.1
def z910:=collect 218 x218 ox218 z608 y910 checkM_s12.2.1.1.2.2
def z911:=collect 218 x218 ox218 z612 y911 checkM_s12.2.1.2.1.1
def z912:=collect 218 x218 ox218 z689 y912 checkM_s12.2.1.2.1.2
def z913:=collect 218 x218 ox218 z693 y913 checkM_s12.2.1.2.2.1
def z914:=collect 218 x218 ox218 z719 y914 checkM_s12.2.1.2.2.2
def z915:=collect 218 x218 ox218 z727 y915 checkM_s12.2.2.1.1.1
def z917:=collect 265 x265 ox265 z543 y917 checkM_s12.2.2.1.1.2
def z919:=collect 265 x265 ox265 z548 y919 checkM_s12.2.2.1.2.1
def z920:=collect 265 x265 ox265 z578 y920 checkM_s12.2.2.1.2.2
def z921:=collect 265 x265 ox265 z579 y921 checkM_s12.2.2.2.1.1
def z922:=collect 265 x265 ox265 z607 y922 checkM_s12.2.2.2.1.2
def z923:=collect 265 x265 ox265 z672 y923 checkM_s12.2.2.2.2.1
def z924:=collect 272 x272 ox272 z537 y924 checkM_s12.2.2.2.2.2
def z926:=collect 272 x272 ox272 z551 y926 checkM_s13.1.1.1.1.1
def z927:=collect 272 x272 ox272 z553 y927 checkM_s13.1.1.1.1.2
def z928:=collect 272 x272 ox272 z578 y928 checkM_s13.1.1.1.2.1
def z929:=collect 272 x272 ox272 z579 y929 checkM_s13.1.1.1.2.2
def z930:=collect 272 x272 ox272 z670 y930 checkM_s13.1.1.2.1.1
def z931:=collect 272 x272 ox272 z676 y931 checkM_s13.1.1.2.1.2
def z932:=collect 272 x272 ox272 z677 y932 checkM_s13.1.1.2.2.1
def z934:=collect 273 x273 ox273 z558 y934 checkM_s13.1.1.2.2.2
def z935:=collect 273 x273 ox273 z559 y935 checkM_s13.1.2.1.1.1
def z939:=collect 273 x273 ox273 z585 y939 checkM_s13.1.2.1.1.2
def z949:=collect 273 x273 ox273 z610 y949 checkM_s13.1.2.1.2.1
def z950:=collect 273 x273 ox273 z612 y950 checkM_s13.1.2.1.2.2
def z951:=collect 273 x273 ox273 z614 y951 checkM_s13.1.2.2.1.1
def z953:=collect 273 x273 ox273 z675 y953 checkM_s13.1.2.2.1.2
def z954:=collect 273 x273 ox273 z678 y954 checkM_s13.1.2.2.2.1
def z956:=collect 273 x273 ox273 z683 y956 checkM_s13.1.2.2.2.2
def z957:=collect 273 x273 ox273 z686 y957 checkM_s13.2.1.1.1.1
def z958:=collect 273 x273 ox273 z687 y958 checkM_s13.2.1.1.1.2
def z959:=collect 273 x273 ox273 z689 y959 checkM_s13.2.1.1.2.1
def z961:=collect 273 x273 ox273 z693 y961 checkM_s13.2.1.1.2.2
def z963:=collect 274 x274 ox274 z631 y963 checkM_s13.2.1.2.1.1
def z964:=collect 274 x274 ox274 z632 y964 checkM_s13.2.1.2.1.2
def z965:=collect 274 x274 ox274 z636 y965 checkM_s13.2.1.2.2.1
def z966:=collect 274 x274 ox274 z705 y966 checkM_s13.2.1.2.2.2
def z967:=collect 274 x274 ox274 z707 y967 checkM_s13.2.2.1.1.1
def z968:=collect 274 x274 ox274 z711 y968 checkM_s13.2.2.1.1.2
def z969:=collect 274 x274 ox274 z714 y969 checkM_s13.2.2.1.2.1
def z970:=collect 274 x274 ox274 z725 y970 checkM_s13.2.2.1.2.2
def z971:=collect 274 x274 ox274 z768 y971 checkM_s13.2.2.2.1.1
def z972:=collect 280 x280 ox280 z543 y972 checkM_s13.2.2.2.1.2
def z975:=collect 280 x280 ox280 z558 y975 checkM_s13.2.2.2.2.1
def z976:=collect 280 x280 ox280 z561 y976 checkM_s13.2.2.2.2.2
def z977:=collect 280 x280 ox280 z564 y977 checkM_s14.1.1.1.1.1
def z978:=collect 280 x280 ox280 z565 y978 checkM_s14.1.1.1.1.2
def z979:=collect 280 x280 ox280 z566 y979 checkM_s14.1.1.1.2.1
def z980:=collect 280 x280 ox280 z569 y980 checkM_s14.1.1.1.2.2
def z981:=collect 280 x280 ox280 z570 y981 checkM_s14.1.1.2.1.1
def z982:=collect 280 x280 ox280 z585 y982 checkM_s14.1.1.2.1.2
def z983:=collect 280 x280 ox280 z589 y983 checkM_s14.1.1.2.2.1
def z984:=collect 280 x280 ox280 z590 y984 checkM_s14.1.1.2.2.2
def z987:=collect 280 x280 ox280 z611 y987 checkM_s14.1.2.1.1.1
def z988:=collect 280 x280 ox280 z614 y988 checkM_s14.1.2.1.1.2
def z989:=collect 280 x280 ox280 z671 y989 checkM_s14.1.2.1.2.1
def z990:=collect 280 x280 ox280 z679 y990 checkM_s14.1.2.1.2.2
def z991:=collect 280 x280 ox280 z680 y991 checkM_s14.1.2.2.1.1
def z992:=collect 280 x280 ox280 z684 y992 checkM_s14.1.2.2.1.2
def z993:=collect 280 x280 ox280 z686 y993 checkM_s14.1.2.2.2.1
def z994:=collect 280 x280 ox280 z689 y994 checkM_s14.1.2.2.2.2
def z999:=collect 281 x281 ox281 z568 y999 checkM_s14.2.1.1.1.1
def z1000:=collect 281 x281 ox281 z571 y1000 checkM_s14.2.1.1.1.2
def z1004:=collect 281 x281 ox281 z620 y1004 checkM_s14.2.1.1.2.1
def z1013:=collect 281 x281 ox281 z662 y1013 checkM_s14.2.1.1.2.2
def z1014:=collect 281 x281 ox281 z697 y1014 checkM_s14.2.1.2.1.1
def z1016:=collect 281 x281 ox281 z704 y1016 checkM_s14.2.1.2.1.2
def z1017:=collect 281 x281 ox281 z707 y1017 checkM_s14.2.1.2.2.1
def z1020:=collect 281 x281 ox281 z714 y1020 checkM_s14.2.1.2.2.2
def z1022:=collect 281 x281 ox281 z719 y1022 checkM_s14.2.2.1.1.1
def z1023:=collect 281 x281 ox281 z721 y1023 checkM_s14.2.2.1.1.2
def z1025:=collect 281 x281 ox281 z726 y1025 checkM_s14.2.2.1.2.1
def z1027:=collect 281 x281 ox281 z731 y1027 checkM_s14.2.2.1.2.2
def z1029:=collect 281 x281 ox281 z761 y1029 checkM_s14.2.2.2.1.1
def z1031:=collect 281 x281 ox281 z768 y1031 checkM_s14.2.2.2.1.2
def z1036:=collect 282 x282 ox282 z645 y1036 checkM_s14.2.2.2.2.1
def z1040:=collect 282 x282 ox282 z649 y1040 checkM_s14.2.2.2.2.2
def z1041:=collect 282 x282 ox282 z653 y1041 checkM_s15.1.1.1.1.1
def z1043:=collect 282 x282 ox282 z665 y1043 checkM_s15.1.1.1.1.2
def z1044:=collect 282 x282 ox282 z667 y1044 checkM_s15.1.1.1.2.1
def z1048:=collect 282 x282 ox282 z717 y1048 checkM_s15.1.1.1.2.2
def z1065:=collect 288 x288 ox288 z597 y1065 checkM_s15.1.1.2.1.1
def z1066:=collect 288 x288 ox288 z628 y1066 checkM_s15.1.1.2.1.2
def z1068:=collect 288 x288 ox288 z660 y1068 checkM_s15.1.1.2.2.1
def z1069:=collect 288 x288 ox288 z700 y1069 checkM_s15.1.1.2.2.2
def z1070:=collect 288 x288 ox288 z734 y1070 checkM_s15.1.2.1.1.1
def z1071:=collect 289 x289 ox289 z640 y1071 checkM_s15.1.2.1.1.2
def z1073:=collect 289 x289 ox289 z647 y1073 checkM_s15.1.2.1.2.1
def z1074:=collect 289 x289 ox289 z667 y1074 checkM_s15.1.2.1.2.2
def z1075:=collect 289 x289 ox289 z668 y1075 checkM_s15.1.2.2.1.1
def z1076:=collect 289 x289 ox289 z701 y1076 checkM_s15.1.2.2.1.2
def z1077:=collect 289 x289 ox289 z759 y1077 checkM_s15.1.2.2.2.1
def z1078:=collect 320 x320 ox320 z540 y1078 checkM_s15.1.2.2.2.2
def z1079:=collect 320 x320 ox320 z572 y1079 checkM_s15.2.1.1.1.1
def z1080:=collect 328 x328 ox328 z538 y1080 checkM_s15.2.1.1.1.2
def z1081:=collect 328 x328 ox328 z543 y1081 checkM_s15.2.1.1.2.1
def z1082:=collect 328 x328 ox328 z551 y1082 checkM_s15.2.1.1.2.2
def z1083:=collect 328 x328 ox328 z552 y1083 checkM_s15.2.1.2.1.1
def z1084:=collect 328 x328 ox328 z553 y1084 checkM_s15.2.1.2.1.2
def z1085:=collect 328 x328 ox328 z563 y1085 checkM_s15.2.1.2.2.1
def z1086:=collect 328 x328 ox328 z574 y1086 checkM_s15.2.1.2.2.2
def z1087:=collect 328 x328 ox328 z575 y1087 checkM_s15.2.2.1.1.1
def z1088:=collect 328 x328 ox328 z577 y1088 checkM_s15.2.2.1.1.2
def z1089:=collect 328 x328 ox328 z578 y1089 checkM_s15.2.2.1.2.1
def z1090:=collect 328 x328 ox328 z589 y1090 checkM_s15.2.2.1.2.2
def z1091:=collect 328 x328 ox328 z605 y1091 checkM_s15.2.2.2.1.1
def z1092:=collect 328 x328 ox328 z607 y1092 checkM_s15.2.2.2.1.2
def z1093:=collect 328 x328 ox328 z613 y1093 checkM_s15.2.2.2.2.1
def z1094:=collect 328 x328 ox328 z614 y1094 checkM_s15.2.2.2.2.2
def z1095:=collect 328 x328 ox328 z670 y1095 checkM_s16.1.1.1.1.1
def z1096:=collect 328 x328 ox328 z671 y1096 checkM_s16.1.1.1.1.2
def z1098:=collect 328 x328 ox328 z674 y1098 checkM_s16.1.1.1.2.1
def z1099:=collect 328 x328 ox328 z675 y1099 checkM_s16.1.1.1.2.2
def z1101:=collect 329 x329 ox329 z580 y1101 checkM_s16.1.1.2.1.1
def z1102:=collect 329 x329 ox329 z627 y1102 checkM_s16.1.1.2.1.2
def z1103:=collect 329 x329 ox329 z681 y1103 checkM_s16.1.1.2.2.1
def z1105:=collect 336 x336 ox336 z558 y1105 checkM_s16.1.1.2.2.2
def z1107:=collect 336 x336 ox336 z585 y1107 checkM_s16.1.2.1.1.1
def z1108:=collect 336 x336 ox336 z590 y1108 checkM_s16.1.2.1.1.2
def z1111:=collect 336 x336 ox336 z606 y1111 checkM_s16.1.2.1.2.1
def z1112:=collect 336 x336 ox336 z609 y1112 checkM_s16.1.2.1.2.2
def z1114:=collect 336 x336 ox336 z681 y1114 checkM_s16.1.2.2.1.1
def z1115:=collect 336 x336 ox336 z685 y1115 checkM_s16.1.2.2.1.2
def z1122:=collect 337 x337 ox337 z560 y1122 checkM_s16.1.2.2.2.1
def z1123:=collect 337 x337 ox337 z562 y1123 checkM_s16.1.2.2.2.2
def z1124:=collect 337 x337 ox337 z568 y1124 checkM_s16.2.1.1.1.1
def z1125:=collect 337 x337 ox337 z603 y1125 checkM_s16.2.1.1.1.2
def z1126:=collect 337 x337 ox337 z604 y1126 checkM_s16.2.1.1.2.1
def z1128:=collect 337 x337 ox337 z629 y1128 checkM_s16.2.1.1.2.2
def z1129:=collect 337 x337 ox337 z631 y1129 checkM_s16.2.1.2.1.1
def z1130:=collect 337 x337 ox337 z640 y1130 checkM_s16.2.1.2.1.2
def z1134:=collect 337 x337 ox337 z705 y1134 checkM_s16.2.1.2.2.1
def z1139:=collect 337 x337 ox337 z714 y1139 checkM_s16.2.1.2.2.2
def z1142:=collect 337 x337 ox337 z721 y1142 checkM_s16.2.2.1.1.1
def z1143:=collect 337 x337 ox337 z722 y1143 checkM_s16.2.2.1.1.2
def z1144:=collect 337 x337 ox337 z726 y1144 checkM_s16.2.2.1.2.1
def z1149:=collect 337 x337 ox337 z757 y1149 checkM_s16.2.2.1.2.2
def z1156:=collect 338 x338 ox338 z648 y1156 checkM_s16.2.2.2.1.1
def z1157:=collect 338 x338 ox338 z649 y1157 checkM_s16.2.2.2.1.2
def z1158:=collect 338 x338 ox338 z653 y1158 checkM_s16.2.2.2.2.1
def z1159:=collect 338 x338 ox338 z739 y1159 checkM_s16.2.2.2.2.2
def z1160:=collect 338 x338 ox338 z769 y1160 checkM_s17.1.1.1.1.1
def z1161:=collect 344 x344 ox344 z568 y1161 checkM_s17.1.1.1.1.2
def z1163:=collect 344 x344 ox344 z620 y1163 checkM_s17.1.1.1.2.1
def z1164:=collect 344 x344 ox344 z631 y1164 checkM_s17.1.1.1.2.2
def z1165:=collect 344 x344 ox344 z660 y1165 checkM_s17.1.1.2.1.1
def z1166:=collect 344 x344 ox344 z697 y1166 checkM_s17.1.1.2.1.2
def z1167:=collect 344 x344 ox344 z702 y1167 checkM_s17.1.1.2.2.1
def z1168:=collect 344 x344 ox344 z718 y1168 checkM_s17.1.1.2.2.2
def z1178:=collect 345 x345 ox345 z650 y1178 checkM_s17.1.2.1.1.1
def z1179:=collect 345 x345 ox345 z653 y1179 checkM_s17.1.2.1.1.2
def z1180:=collect 345 x345 ox345 z658 y1180 checkM_s17.1.2.1.2.1
def z1181:=collect 345 x345 ox345 z667 y1181 checkM_s17.1.2.1.2.2
def z1182:=collect 345 x345 ox345 z668 y1182 checkM_s17.1.2.2.1.1
def z1185:=collect 345 x345 ox345 z758 y1185 checkM_s17.1.2.2.1.2
def z1186:=collect 345 x345 ox345 z767 y1186 checkM_s17.1.2.2.2.1
def z1187:=collect 345 x345 ox345 z769 y1187 checkM_s17.1.2.2.2.2
def z1190:=collect 346 x346 ox346 z659 y1190 checkM_s17.2.1.1.1.1
def z1200:=collect 352 x352 ox352 z629 y1200 checkM_s17.2.1.1.1.2
def z1202:=collect 352 x352 ox352 z640 y1202 checkM_s17.2.1.1.2.1
def z1203:=collect 352 x352 ox352 z650 y1203 checkM_s17.2.1.1.2.2
def z1205:=collect 352 x352 ox352 z652 y1205 checkM_s17.2.1.2.1.1
def z1206:=collect 352 x352 ox352 z653 y1206 checkM_s17.2.1.2.1.2
def z1207:=collect 352 x352 ox352 z663 y1207 checkM_s17.2.1.2.2.1
def z1208:=collect 352 x352 ox352 z664 y1208 checkM_s17.2.1.2.2.2
def z1209:=collect 352 x352 ox352 z666 y1209 checkM_s17.2.2.1.1.1
def z1210:=collect 352 x352 ox352 z667 y1210 checkM_s17.2.2.1.1.2
def z1211:=collect 352 x352 ox352 z669 y1211 checkM_s17.2.2.1.2.1
def z1212:=collect 352 x352 ox352 z701 y1212 checkM_s17.2.2.1.2.2
def z1213:=collect 352 x352 ox352 z703 y1213 checkM_s17.2.2.2.1.1
def z1214:=collect 352 x352 ox352 z711 y1214 checkM_s17.2.2.2.1.2
def z1215:=collect 352 x352 ox352 z714 y1215 checkM_s17.2.2.2.2.1
def z1216:=collect 352 x352 ox352 z717 y1216 checkM_s17.2.2.2.2.2
def z1220:=collect 352 x352 ox352 z757 y1220 checkM_s18.1.1
def z1221:=collect 352 x352 ox352 z758 y1221 checkM_s18.1.2.1
def z1223:=collect 352 x352 ox352 z761 y1223 checkM_s18.1.2.2
def z1224:=collect 352 x352 ox352 z763 y1224 checkM_s18.2.1
def z1271:=collect 360 x360 ox360 z747 y1271 checkM_s18.2.2.1
def z1272:=collect 360 x360 ox360 z776 y1272 checkM_s18.2.2.2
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
def mov4 : Move := ⟨[0,1,2,5,4,3],[0,1,2,5,4,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov5 : Move := ⟨[0,1,3,5,4,2],[0,1,5,2,4,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov6 : Move := ⟨[1,0,3,5,4,2],[1,0,5,2,4,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov8 : Move := ⟨[2,0,1,5,4,3],[1,2,0,5,4,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov9 : Move := ⟨[3,0,1,5,4,2],[1,2,5,0,4,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov10 : Move := ⟨[1,3,0,5,4,2],[2,0,5,1,4,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov13 : Move := ⟨[2,4,0,3,1,5],[2,4,0,3,1,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov14 : Move := ⟨[2,0,4,1,5,3],[1,3,0,5,2,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov15 : Move := ⟨[0,2,4,1,5,3],[0,3,1,5,2,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov16 : Move := ⟨[1,2,0,5,4,3],[2,0,1,5,4,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov17 : Move := ⟨[4,2,0,1,5,3],[2,3,1,5,0,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov18 : Move := ⟨[4,1,0,5,3,2],[2,1,5,4,0,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov19 : Move := ⟨[2,4,0,1,5,3],[2,3,0,5,1,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov20 : Move := ⟨[0,2,5,1,4,3],[0,3,1,5,4,2],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov21 : Move := ⟨[4,0,1,5,3,2],[1,2,5,4,0,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov22 : Move := ⟨[3,0,5,1,4,2],[1,3,5,0,4,2],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov23 : Move := ⟨[4,0,5,1,3,2],[1,3,5,4,0,2],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov24 : Move := ⟨[2,4,0,1,3,5],[2,3,0,4,1,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov25 : Move := ⟨[3,4,0,1,2,5],[2,3,4,0,1,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov26 : Move := ⟨[3,1,5,0,4,2],[3,1,5,0,4,2],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov27 : Move := ⟨[4,1,5,0,3,2],[3,1,5,4,0,2],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov28 : Move := ⟨[2,4,5,0,3,1],[3,5,0,4,1,2],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov29 : Move := ⟨[1,2,5,0,4,3],[3,0,1,5,4,2],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov30 : Move := ⟨[1,4,2,0,5,3],[3,0,2,5,1,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov31 : Move := ⟨[4,2,0,5,3,1],[2,5,1,4,0,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov32 : Move := ⟨[0,1,4,2,3,5],[0,1,3,4,2,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov33 : Move := ⟨[2,0,4,1,3,5],[1,3,0,4,2,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov34 : Move := ⟨[4,0,2,5,3,1],[1,5,2,4,0,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov35 : Move := ⟨[4,2,0,1,3,5],[2,3,1,4,0,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov44 : Move := ⟨[0,1,4,5,3,2],[0,1,5,4,2,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov45 : Move := ⟨[3,0,4,1,5,2],[1,3,5,0,2,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov46 : Move := ⟨[1,0,4,5,3,2],[1,0,5,4,2,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov47 : Move := ⟨[3,1,4,0,5,2],[3,1,5,0,2,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov48 : Move := ⟨[2,0,4,5,3,1],[1,5,0,4,2,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov49 : Move := ⟨[3,0,4,5,2,1],[1,5,4,0,2,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov50 : Move := ⟨[3,4,1,0,2,5],[3,2,4,0,1,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov51 : Move := ⟨[0,2,4,5,3,1],[0,5,1,4,2,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov52 : Move := ⟨[0,3,4,5,2,1],[0,5,4,1,2,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov53 : Move := ⟨[1,3,4,5,2,0],[5,0,4,1,2,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov54 : Move := ⟨[2,3,4,5,1,0],[5,4,0,1,2,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov55 : Move := ⟨[3,2,4,5,1,0],[5,4,1,0,2,3],by decide +kernel⟩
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
def mov59 : Move := ⟨[2,0,4,3,5,1],[1,5,0,3,2,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov60 : Move := ⟨[3,1,4,5,2,0],[5,1,4,0,2,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov61 : Move := ⟨[4,1,3,5,2,0],[5,1,4,2,0,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov62 : Move := ⟨[0,4,2,5,3,1],[0,5,2,4,1,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov63 : Move := ⟨[0,2,4,3,5,1],[0,5,1,3,2,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov64 : Move := ⟨[3,0,4,2,5,1],[1,5,3,0,2,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov65 : Move := ⟨[0,4,3,5,2,1],[0,5,4,2,1,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov66 : Move := ⟨[3,4,0,5,2,1],[2,5,4,0,1,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov67 : Move := ⟨[4,0,2,3,5,1],[1,5,2,3,0,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov68 : Move := ⟨[2,0,3,5,4,1],[1,5,0,2,4,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov69 : Move := ⟨[3,0,2,5,4,1],[1,5,2,0,4,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov70 : Move := ⟨[3,1,4,2,5,0],[5,1,3,0,2,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov71 : Move := ⟨[4,1,3,2,5,0],[5,1,3,2,0,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov72 : Move := ⟨[1,4,3,5,2,0],[5,0,4,2,1,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov73 : Move := ⟨[2,4,3,5,1,0],[5,4,0,2,1,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov74 : Move := ⟨[1,2,3,5,4,0],[5,0,1,2,4,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov75 : Move := ⟨[1,4,2,5,3,0],[5,0,2,4,1,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov76 : Move := ⟨[4,1,2,5,3,0],[5,1,2,4,0,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov77 : Move := ⟨[3,1,2,5,4,0],[5,1,2,0,4,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov78 : Move := ⟨[4,2,1,5,3,0],[5,2,1,4,0,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov79 : Move := ⟨[0,4,1,3,2,5],[0,2,4,3,1,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov82 : Move := ⟨[2,3,0,5,1,4],[2,4,0,1,5,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov89 : Move := ⟨[1,3,2,5,4,0],[5,0,2,1,4,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov90 : Move := ⟨[1,4,2,0,3,5],[3,0,2,4,1,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov97 : Move := ⟨[4,2,0,5,1,3],[2,4,1,5,0,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def viable : Index := (.two (.two (.two (.two (.two (.two (.two (.two (.one (.good z1078 mov2)) (.one (.good z912 mov65))) (.two (.one (.good z967 mov52)) (.one (.good z1069 mov35)))) (.two (.two (.one (.good z929 mov33)) (.one (.good z949 mov53))) (.one (.good z1027 mov53)))) (.two (.two (.two (.one (.good z1082 mov23)) (.one (.good z1094 mov55))) (.two (.one (.good z890 mov52)) (.one (.good z1165 mov97)))) (.two (.two (.one (.good z1216 mov47)) (.one (.good z1098 mov50))) (.one (.good z1180 mov33))))) (.two (.two (.two (.two (.one (.good z1101 mov19)) (.one (.good z950 mov53))) (.two (.one (.good z1020 mov53)) (.one (.good z1181 mov26)))) (.two (.two (.one (.good z1041 mov44)) (.one (.good z875 mov5))) (.one (.good z1029 mov57)))) (.two (.two (.two (.one (.good z1089 mov27)) (.one (.good z900 mov51))) (.one (.good z934 mov68))) (.two (.two (.one (.good z1215 mov55)) (.one (.good z1043 mov15))) (.one (.good z981 mov34)))))) (.two (.two (.two (.two (.two (.one (.good z956 mov15)) (.one (.good z1163 mov76))) (.two (.one (.good z968 mov58)) (.one (.good z1212 mov31)))) (.two (.two (.one (.good z1156 mov14)) (.one (.good z953 mov57))) (.one (.good z1107 mov76)))) (.two (.two (.two (.one (.good z1096 mov25)) (.one (.good z978 mov34))) (.one (.good z1123 mov33))) (.two (.two (.one (.good z1159 mov51)) (.one (.good z1213 mov35))) (.one (.good z914 mov57))))) (.two (.two (.two (.two (.one (.good z919 mov14)) (.one (.good z961 mov53))) (.two (.one (.good z884 mov63)) (.one (.good z1182 mov33)))) (.two (.two (.one (.good z1149 mov24)) (.one (.good z895 mov46))) (.one (.good z1111 mov35)))) (.two (.two (.two (.one (.good z922 mov10)) (.one (.good z905 mov52))) (.one (.good z1128 mov70))) (.two (.two (.one (.good z1126 mov34)) (.one (.good z1202 mov21))) (.one (.good z909 mov51))))))) (.two (.two (.two (.two (.two (.two (.one (.good z1142 mov13)) (.one (.good z980 mov33))) (.two (.one (.good z969 mov52)) (.one (.good z1076 mov10)))) (.two (.two (.one (.good z1080 mov2)) (.one (.good z954 mov53))) (.one (.good z939 mov74)))) (.two (.two (.two (.one (.good z972 mov9)) (.one (.good z906 mov57))) (.two (.one (.good z892 mov52)) (.one (.good z1271 mov2)))) (.two (.two (.one (.good z1206 mov49)) (.one (.good z897 mov52))) (.one (.good z1000 mov59))))) (.two (.two (.two (.two (.one (.good z917 mov8)) (.one (.good z959 mov72))) (.two (.one (.good z1031 mov53)) (.one (.good z1075 mov32)))) (.two (.two (.one (.good z1185 mov24)) (.one (.good z1083 mov45))) (.one (.good z957 mov79)))) (.two (.two (.two (.one (.good z920 mov29)) (.one (.good z901 mov52))) (.one (.good z1105 mov34))) (.two (.two (.one (.good z970 mov57)) (.one (.good z1203 mov23))) (.one (.good z908 mov51)))))) (.two (.two (.two (.two (.two (.one (.good z991 mov17)) (.one (.good z1004 mov74))) (.two (.one (.good z1017 mov53)) (.one (.good z1077 mov90)))) (.two (.two (.one (.good z1048 mov15)) (.one (.good z871 mov4))) (.one (.good z1112 mov78)))) (.two (.two (.two (.one (.good z1095 mov25)) (.one (.good z899 mov51))) (.one (.good z887 mov62))) (.two (.two (.one (.good z1187 mov53)) (.one (.good z1044 mov20))) (.one (.good z1161 mov34))))) (.two (.two (.two (.two (.one (.good z1081 mov21)) (.one (.good z1023 mov79))) (.two (.one (.good z886 mov51)) (.one (.good z1068 mov82)))) (.two (.two (.one (.good z1157 mov6)) (.one (.good z927 mov48))) (.one (.good z867 mov59)))) (.two (.two (.two (.one (.good z1092 mov31)) (.one (.good z951 mov53))) (.one (.good z1200 mov71))) (.two (.two (.one (.good z963 mov51)) (.one (.good z1178 mov22))) (.one (.good z911 mov52)))))))) (.two (.two (.two (.two (.two (.two (.two (.one (.good z1079 mov3)) (.one (.good z913 mov52))) (.two (.one (.good z966 mov52)) (.one (.good z1220 mov25)))) (.two (.two (.one (.good z1088 mov34)) (.one (.good z1108 mov61))) (.one (.good z1144 mov73)))) (.two (.two (.two (.one (.good z882 mov15)) (.one (.good z1093 mov56))) (.two (.one (.good z891 mov65)) (.one (.good z1065 mov14)))) (.two (.two (.one (.good z1179 mov48)) (.one (.good z896 mov51))) (.one (.good z1167 mov35))))) (.two (.two (.two (.two (.one (.good z990 mov17)) (.one (.good z983 mov60))) (.two (.one (.good z1164 mov61)) (.one (.good z1186 mov28)))) (.two (.two (.one (.good z1205 mov45)) (.one (.good z877 mov44))) (.one (.good z993 mov13)))) (.two (.two (.two (.one (.good z931 mov28)) (.one (.good z902 mov52))) (.one (.good z975 mov69))) (.two (.two (.one (.good z1214 mov56)) (.one (.good z1207 mov35))) (.one (.good z910 mov62)))))) (.two (.two (.two (.two (.two (.one (.good z1103 mov16)) (.one (.good z1166 mov78))) (.two (.one (.good z1125 mov59)) (.one (.good z1074 mov29)))) (.two (.two (.one (.good z1036 mov4)) (.one (.good z893 mov14))) (.one (.good z982 mov77)))) (.two (.two (.two (.one (.good z930 mov24)) (.one (.good z977 mov34))) (.one (.good z976 mov67))) (.two (.two (.one (.good z1160 mov52)) (.one (.good z1211 mov2))) (.one (.good z1124 mov69))))) (.two (.two (.two (.two (.one (.good z1086 mov17)) (.one (.good z994 mov73))) (.two (.one (.good z885 mov51)) (.one (.good z1013 mov58)))) (.two (.two (.one (.good z1143 mov24)) (.one (.good z1085 mov47))) (.one (.good z924 mov33)))) (.two (.two (.two (.one (.good z1087 mov18)) (.one (.good z903 mov58))) (.one (.good z1016 mov53))) (.two (.two (.one (.good z964 mov51)) (.one (.good z1073 mov14))) (.one (.good z1168 mov66))))))) (.two (.two (.two (.two (.two (.two (.one (.good z1102 mov14)) (.one (.good z1014 mov89))) (.two (.one (.good z971 mov52)) (.one (.good z1208 mov18)))) (.two (.two (.one (.good z1091 mov35)) (.one (.good z1099 mov50))) (.one (.good z958 mov75)))) (.two (.two (.two (.one (.good z989 mov24)) (.one (.good z987 mov54))) (.two (.one (.good z1115 mov66)) (.one (.good z1272 mov3)))) (.two (.two (.one (.good z1224 mov50)) (.one (.good z932 mov53))) (.one (.good z999 mov68))))) (.two (.two (.two (.two (.one (.good z883 mov20)) (.one (.good z1090 mov61))) (.two (.one (.good z889 mov62)) (.one (.good z1209 mov34)))) (.two (.two (.one (.good z1221 mov25)) (.one (.good z894 mov6))) (.one (.good z992 mov24)))) (.two (.two (.two (.one (.good z923 mov30)) (.one (.good z904 mov52))) (.one (.good z888 mov62))) (.two (.two (.one (.good z1134 mov54)) (.one (.good z1130 mov9))) (.one (.good z907 mov51)))))) (.two (.two (.two (.two (.two (.one (.good z1114 mov18)) (.one (.good z1022 mov90))) (.two (.one (.good z1129 mov60)) (.one (.good z1210 mov27)))) (.two (.two (.one (.good z1040 mov5)) (.one (.good z881 mov15))) (.one (.good z1223 mov50)))) (.two (.two (.two (.one (.good z928 mov26)) (.one (.good z898 mov51))) (.one (.good z935 mov59))) (.two (.two (.one (.good z1139 mov54)) (.one (.good z1071 mov8))) (.one (.good z915 mov62))))) (.two (.two (.two (.two (.one (.good z926 mov22)) (.one (.good z988 mov54))) (.two (.one (.good z1122 mov64)) (.one (.good z1066 mov2)))) (.two (.two (.one (.good z1158 mov46)) (.one (.good z1084 mov49))) (.one (.good z1190 mov59)))) (.two (.two (.two (.one (.good z921 mov32)) (.one (.good z984 mov60))) (.one (.good z1025 mov72))) (.two (.two (.one (.good z965 mov51)) (.one (.good z1070 mov35))) (.one (.good z979 mov49)))))))))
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
theorem filled0_3 : Fills candidates l0chunk3p6 := fi6 549822922752 [2,3,0,1,6,7,4,5,10,11,8,9,14,15,12,13] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_21 : Fills candidates l1chunk21p6 := fi6 2239026083817777957389987539055569099770319318285292590727871736062949999698405302701557521381071825716271962680839812337474254018500377894407126696970598505457999649515744380792435321115725186207210230853905433678907233088587155923636641239342603275156473482764813107976024569719600139987180771196341654350885831604336500857118798738162243925824282942155649853677395970 [65,66,64,67,68,69,70,71,129,128,130,131,132,133,135,134,136,137,138,139,141,140,142,143,144,146,145,147,149,148,151,150,153,152,155,154,157,156,159,158,161,160,162,163,165,164,166,167,169,168,171,170,173,172,174,176,175,177,179,178,181,180,192,182,194,193,196,195,199,200,197,198,202,201,204,203,206,205,208,207,210,209,212,211,215,216,213,214,218,217,220,219,222,221,224,223,227,228,225,226,230,229,232,231,234,233,236,235,238,237,240,239,242,241,244,243,246,245,257,256,259,258,261,260,263,262,265,264,267,266,269,268,271,270,273,272,275,274,277,276,280,281,278,282,283,279,286,287,284,288,289,285,292,293,290,294,295,291,297,298,296,300,301,299,303,304,302,306,307,305,309,310,308,321,322,320,324,323,326,325,328,327,330,329,332,331,334,333,336,335,339,340,337,338,342,341,344,343,346,345,348,347,350,349,352,351,354,353,356,355,358,357,360,359,362,361,364,363,367,368,365,366,370,369,372,371,374,373,385,384,387,386,389,388,391,390,393,392,395,394,397,396,399,398,401,400,403,402,405,404,407,406,409,408,411,410] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_22 : Fills candidates l1chunk22p6 := fi6 157644680870486048 [413,412,415,414,417,416,419,418,420,421,422,423,426,427,425,424,428,430,429,431] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_35 : Fills candidates l2chunk35p6 := fi6 1346192814345803529464830493175542371506390553647085333666965809236672187400811001897806047882841148754115511829635771612938550898586907825586214494248495138042477031615272114197880838062350179345413284096806991268762262605592799907345175703474214838308 [448,450,449,451,453,452,456,457,454,455,460,461,458,459,464,465,462,463,468,469,466,467,472,473,470,471,512,514,513,516,515,517,518,520,519,522,521,523,524,526,525,528,527,529,530,532,531,534,533,535,536,538,537,540,539,541,544,545,542,546,543,547,549,550,548,553,551,552,556,557,554,555,558,560,559,562,561,563] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_36 : Fills candidates l2chunk36p6 := fi6 215845230243565334759199737776004389547880476239343338733543034375030904802481345686545551269749368149838790144875529983002799389445339576434862071591466643751590536458813681352522431916224902739562154632032421408260020382792793567129205845149439158069361231867965232586781700481542922532403861895755804036133365760181927905725275718288759604208640020646433185416244243540817964292127449135 [566,576,564,565,577,579,578,581,580,582,583,585,584,586,588,587,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,617,616,618,619,620,621,622,623,624,625,626,627,628,629,630,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_37 : Fills candidates l2chunk37p6 := fi6 35131038923454277875531890433417368503715214744521468137620719296136265912602348501833766941935546987520863443345242337222342569099675074868658082598896521409856478710954373577121454566891913018009642493795383337629078765249603951977500138422204975161355538821608214368522785118335261956859650130 [668,669,670,671,672,674,673,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,800,798,799,802,801,803,806,804,805,808,807,809,811,812,810,813,814,815,816,819,818,817,821,820,822,834,833,832,836,835,837,840,839,838,842,841,843,846,845,844,848,847,849,851,850,854,853,852,855,857,856,858,859,861,862,860,863,865,866,864,867,868,869,870] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_35 : Fills candidates l3chunk35p6 := fi6 3952651242121821869946654641126159315374936348152934967023093528408515731498763064524917038397166616284895796351433363284460532963328164812674987093542638767026551719162315431414859509367544886944562503230776922934075920875762670768779451823107045458031 [896,897,898,899,900,902,901,903,904,906,905,907,908,910,909,911,913,914,912,917,915,916,918,919,920,921,922,923,924,925,926,927,928,929,930,962,961,960,963,964,965,966,967,968,969,970,971,974,973,972,975,976,977,978,979,980,981,982,983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006,1007,1008,1009,1010,1011,1013,1014,1012,1024,1025,1026,1027,1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1041,1040,1039,1042,1043,1044,1045,1046,1047,1048,1049,1050,1051] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_36 : Fills candidates l3chunk36p6 := fi6 447678996103377390791971238621252287963871168786992898371570213534063286071072664906264970732832601851144088224681484623258439885536709063727330628042540774519532414959034133707891500458104228672550914242317151502444840506859229172085315148302055223806507762436585983371963892298507600858556408258806654918764998246839323138801331080421291709689052096317646592135530023719405996121997279371 [1052,1053,1054,1055,1056,1057,1058,1061,1060,1059,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,1073,1074,1075,1076,1077,1078,1088,1089,1090,1091,1092,1094,1095,1093,1096,1097,1098,1100,1101,1099,1102,1103,1104,1106,1107,1105,1108,1109,1110,1112,1113,1111,1114,1115,1116,1117,1119,1120,1118,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,1133,1134,1135,1136,1137,1138,1139,1140,1141,1142,1152,1153,1154,1155,1156,1157,1158,1159,1160,1161,1162,1163,1164,1165,1166,1168,1169,1167,1170,1171,1172,1173,1174,1175,1176,1177,1178,1179,1180,1181,1182,1183,1184,1185,1188,1187,1186,1190,1191,1189,1192,1195,1194,1193,1197,1196,1200,1199,1198,1202,1203,1201,1204,1206,1205,1218,1217,1216,1221,1222,1219,1223,1224,1220,1225,1227,1226,1228,1229,1230,1231,1232,1233,1234,1235,1236,1237,1238,1239,1240,1241,1242] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_37 : Fills candidates l3chunk37p6 := fi6 57167844957014775570524128262305842673884541814443950770037396252152270580605687021445344725899334591506211687199085864745878552340309644165257590144896547521781058198904625854216668611266388282416402567575971906976753815639820823582154739022369886151561293053352340790866390986882940423879598248 [1243,1244,1245,1246,1247,1248,1249,1250,1252,1253,1251,1255,1256,1254,1258,1259,1257,1261,1262,1260,1264,1265,1263,1267,1268,1266,1270,1280,1269,1282,1283,1281,1285,1286,1284,1288,1289,1287,1290,1291,1292,1293,1295,1296,1294,1298,1299,1297,1300,1301,1302,1303,1305,1306,1304,1308,1309,1307] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_21 : Fills candidates l4chunk21p6 := fi6 15023488854671701897124541065141718768862358167739498429573148281608534464943094168013704676615495627450167326237053617363252392757871417583644849922066430147990609206994222281371970891331465879767844085667552722202058294446713450623149560464824374310672116985152469253832015810137486812463675808849520844505679401614712634846126253671639258398316709594784314805349425332 [1344,1346,1345,1408,1411,1412,1409,1410,1413,1414,1415,1416,1417,1418,1419,1420,1421,1422,1423,1424,1425,1426,1427,1428,1429,1430,1431,1432,1433,1434,1435,1436,1437,1438,1439,1440,1441,1442,1443,1444,1445,1447,1446,1448,1449,1450,1451,1452,1453,1454,1455,1456,1457,1458,1459,1460,1461,1462,1472,1473,1474,1475,1476,1477,1478,1479,1480,1481,1482,1483,1484,1485,1486,1487,1488,1489,1490,1491,1492,1493,1494,1495,1496,1497,1498,1499,1500,1501,1502,1503,1504,1505,1506,1507,1508,1509,1510,1511,1512,1514,1513,1516,1515,1517,1519,1518,1520,1521,1522,1524,1523,1526,1525,1536,1537,1539,1538,1541,1540,1542,1545,1546,1543,1547,1544,1548,1550,1549,1551,1552,1555,1556,1553,1557,1554,1558,1561,1562,1559,1563,1560,1564,1565,1566,1567,1568,1569,1570,1571,1572,1573,1574,1575,1576,1577,1578,1579,1580,1581,1582,1583,1584,1585,1586,1587,1588,1589,1590,1600,1601,1602,1603,1604,1605,1606,1607,1608,1609,1610,1611,1612,1613,1614,1615,1616,1617,1618,1619,1620,1621,1622,1623,1624,1625,1626,1627,1628,1629,1630,1631,1632,1633,1634,1635,1636,1637,1638,1639,1640,1641,1642,1643,1644,1645,1646,1647,1648,1649,1650,1651,1652,1653,1654,1664,1665,1666,1667,1668,1669,1670,1671,1672,1673,1674,1675,1677,1676,1678,1679,1680,1681,1682,1683,1684,1685,1686,1687,1688,1689,1690] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_22 : Fills candidates l4chunk22p6 := fi6 472992873866469584 [1691,1692,1693,1697,1695,1696,1694,1698,1699,1703,1701,1702,1700,1704,1705,1709,1707,1708,1706,1710,1711,1714,1713,1712,1716,1715] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled5_3 : Fills candidates l5chunk3p6 := fi6 116012638421202 [1730,1731,1728,1729,1734,1735,1732,1733,1738,1739,1736,1737,1742,1743,1740,1741] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem layerDone0 : Fills DiffWalk.Orbit.Batch3.candidates layer0 := by
  unfold layer0
  refine joinGroups filled0_3 ?_
  intro x h; contradiction
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem layerDone1 : Fills DiffWalk.Orbit.Batch3.candidates layer1 := by
  unfold layer1
  refine joinGroups filled1_21 ?_
  refine joinGroups filled1_22 ?_
  intro x h; contradiction
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem layerDone2 : Fills DiffWalk.Orbit.Batch3.candidates layer2 := by
  unfold layer2
  refine joinGroups filled2_35 ?_
  refine joinGroups filled2_36 ?_
  refine joinGroups filled2_37 ?_
  intro x h; contradiction
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem layerDone3 : Fills DiffWalk.Orbit.Batch3.candidates layer3 := by
  unfold layer3
  refine joinGroups filled3_35 ?_
  refine joinGroups filled3_36 ?_
  refine joinGroups filled3_37 ?_
  intro x h; contradiction
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem layerDone4 : Fills DiffWalk.Orbit.Batch3.candidates layer4 := by
  unfold layer4
  refine joinGroups filled4_21 ?_
  refine joinGroups filled4_22 ?_
  intro x h; contradiction
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem layerDone5 : Fills DiffWalk.Orbit.Batch3.candidates layer5 := by
  unfold layer5
  refine joinGroups filled5_3 ?_
  intro x h; contradiction
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem covered : Fills DiffWalk.Orbit.Batch3.candidates layers := by
  unfold layers groups
  refine joinGroups layerDone0 ?_
  refine joinGroups layerDone1 ?_
  refine joinGroups layerDone2 ?_
  refine joinGroups layerDone3 ?_
  refine joinGroups layerDone4 ?_
  refine joinGroups layerDone5 ?_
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
def q1V := u2 21 40
def q1W := u2 3 40
def q1X := u2 1 46
def q1Y := u3 3 9 32
def q1Z := u2 1 34
def q1a := u2 3 33
def q1b := u2 21 33
def q1c := u2 7 46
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
def q4f := u4 2 10 15 40
def q4g := u4 1 10 14 33
def q4h := u4 1 10 14 39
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
def q56 := u3 9 15 32
def q57 := u3 9 21 40
def q58 := u2 8 46
def q59 := u2 8 34
def q5C := u4 10 14 23 39
def q5D := u4 1 17 21 40
def q5E := u2 32 47
def q5F := u2 32 41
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
def q5Y := u3 1 10 46
def q5Z := u4 3 15 23 47
def q5a := u4 7 17 22 47
def q5b := u3 16 24 32
def q5c := u3 15 21 41
def q5e := u3 3 9 39
def q5f := u4 1 9 17 33
def q5g := u4 1 9 17 39
def q5h := u3 7 40 48
def q5i := u3 2 15 48
def q5j := u4 1 14 23 33
def q5n := u3 10 16 34
def q5o := u3 16 22 34
def q5p := u4 2 7 22 46
def q5q := u4 2 17 22 41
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
def q64 := u3 10 16 46
def q65 := u3 16 22 46
def q66 := u3 17 33 41
def q67 := u3 17 40 46
def q68 := u3 9 22 33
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
def q6x := u3 1 14 41
def q6y := u3 1 14 47
def q6z := u3 9 41 47
def q70 := u4 2 7 22 40
def q71 := u4 3 15 23 46
def q72 := u4 2 7 22 33
def q73 := u4 2 7 22 39
def q77 := u3 17 22 46
def q78 := u3 17 22 34
def q79 := u3 2 34 46
def q7A := u3 14 34 46
def q7B := u3 1 16 40
def q7C := u3 1 10 41
def q7D := u3 1 10 47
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
def q7S := u3 9 33 39
def q7T := u3 8 34 46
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
def q7p := u5 1 10 14 23 40
def q7q := u3 10 21 48
def q7r := u3 9 40 48
def q7s := u3 8 23 40
def q7t := u4 2 10 21 41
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
def q8k := u3 8 17 47
def q8l := u3 8 23 47
def q8m := u3 15 41 47
def q8n := u3 14 23 34
def q8o := u3 2 7 46
def q8p := u3 2 10 21
def q8q := u3 8 23 34
def q8r := u3 3 14 22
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
def q9B := u3 2 17 47
def q9C := u3 3 14 41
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
def qB2 := u3 1 14 24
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
def qBS := u3 17 33 46
def qBT := u3 10 15 21
def qBU := u3 3 9 22
def qBV := u4 3 9 14 33
def qBW := u4 3 9 14 39
def qBX := u3 15 23 47
def qBY := u3 9 34 39
def qBZ := u3 15 34 39
def qBa := u3 2 24 40
def qBc := u3 2 8 46
def qBd := u3 10 39 48
def qBe := u3 2 8 34
def qBf := u3 10 33 48
def qBg := u3 8 14 46
def qBh := u3 22 39 48
def qBi := u3 8 14 34
def qBj := u3 22 33 48
def qBk := u3 23 33 46
def qBl := u3 2 7 24
def qBo := u2 23 41
def qBp := u2 23 47
def qBq := u3 33 41 46
def qBr := u2 33 41
def qBs := u3 34 39 47
def qBt := u2 39 47
def qBu := u4 9 22 33 39
def qBv := u3 15 23 41
def qBw := u3 8 40 48
def qBx := u3 15 41 46
def qBy := u3 9 41 46
def qBz := u2 34 46
def qC0 := u4 2 8 17 40
def qC1 := u3 8 17 40
def qC2 := u4 8 14 23 40
def qC4 := u3 3 23 40
def qC5 := u3 1 21 40
def qC6 := u2 14 32
def qC7 := u2 2 32
def qC8 := u3 16 33 39
def qC9 := u3 3 23 39
def qCA := u3 3 23 33
def qCB := u3 17 21 39
def qCC := u3 17 21 33
def qCL := u3 2 15 41
def qCM := u3 2 15 47
def qCN := u3 17 34 39
def qCO := u3 23 34 39
def qCS := u3 9 22 41
def qCT := u3 9 22 47
def qCU := u4 2 15 21 33
def qCV := u4 2 15 21 39
def qCW := u3 9 17 40
def qCX := u3 7 16 33
def qCY := u3 7 16 39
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
def qCz := u3 8 14 23
def qD0 := u3 2 8 17
def qD1 := u3 3 7 34
def qD2 := u3 3 7 46
def qD3 := u3 3 14 46
def qD4 := u3 3 14 34
def qD7 := u3 2 21 46
def qD8 := u4 1 9 14 24
def qD9 := u3 2 21 34
def qDC := u3 10 21 40
def qDE := u3 3 22 40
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
def qDa := u3 1 9 33
def qDb := u3 1 9 39
def qDf := u4 17 21 32 40
def qDg := u4 10 23 32 40
def qDh := u4 1 21 40 48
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
def qE2 := u3 16 21 39
def qE3 := u3 16 21 33
def qE4 := u1 47
def qE5 := u1 41
def qEE := u4 9 15 33 41
def qEF := u4 1 10 16 34
def qEG := u4 1 10 16 46
def qEH := u3 7 22 34
def qEI := u4 7 16 22 34
def qEJ := u4 7 16 22 46
def qEK := u3 10 15 34
def qEL := u3 3 23 34
def qEM := u3 3 23 46
def qEN := u4 16 24 32 41
def qEO := u4 9 14 24 32
def qEP := u4 7 17 34 40
def qEQ := u3 2 17 34
def qER := u4 1 23 40 46
def qES := u4 7 23 33 41
def qEU := u4 10 21 32 41
def qEV := u4 1 9 24 40
def qEW := u4 10 21 32 47
def qEX := u3 24 34 39
def qEY := u3 17 23 40
def qEZ := u3 1 21 48
def qEa := u3 17 21 32
def qEb := u3 17 22 40
def qEc := u4 2 7 40 48
def qEd := u3 9 17 41
def qEe := u3 9 14 39
def qEf := u3 1 9 21
def qEg := u3 1 10 14
def qEh := u3 10 22 33
def qEi := u3 10 22 39
def qEj := u4 1 9 40 48
def qEk := u1 34
def qEl := u1 46
def qEq := u3 1 17 21
def qEr := u4 3 8 23 40
def qEs := u3 3 7 40
def qEt := u3 3 7 23
def qEu := u2 32 40
def qEv := u3 8 24 34
def qEw := u5 1 10 14 23 33
def qEx := u3 8 24 46
def qEy := u5 1 10 14 23 39
def qEz := u3 2 17 32
def qF0 := u3 10 32 40
def qF1 := u5 2 7 17 22 40
def qF2 := u3 8 40 46
def qF3 := u3 8 34 40
def qFs := u4 3 14 32 41
def qFt := u4 3 14 32 47
def qFu := u2 2 21
def qFv := u4 1 23 34 40
def qFw := u4 2 21 32 41
def qFx := u4 2 21 32 47
def qFy := u3 10 40 46
def qFz := u3 10 34 40
def qG0 := u3 22 40 46
def qG1 := u3 22 34 40
def qG2 := u4 8 16 24 40
def qG3 := u4 8 16 24 32
def qG4 := u4 1 17 33 41
def qG5 := u3 3 8 41
def qG6 := u3 8 21 41
def qG7 := u3 15 23 40
def qG8 := u3 9 14 46
def qG9 := u3 9 14 34
def qGJ := u4 2 8 17 47
def qGK := u4 2 8 17 41
def qGL := u4 7 16 22 41
def qGM := u4 7 16 22 47
def qGN := u4 1 10 16 41
def qGO := u4 1 10 16 47
def qGQ := u4 15 21 32 41
def qGR := u4 15 21 32 47
def qGT := u3 3 40 46
def qGU := u3 21 40 46
def qGV := u3 3 23 32
def qGW := u4 7 23 39 47
def qGX := u3 10 23 40
def qGY := u3 1 14 40
def qGZ := u2 33 46
def qGa := u2 34 39
def qGb := u3 2 15 33
def qGc := u4 1 9 41 46
def qGd := u4 10 34 40 46
def qGe := u4 22 34 40 46
def qGf := u4 7 22 34 46
def qGg := u2 8 41
def qGh := u2 8 47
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
def qHa := u4 2 8 17 46
def qHb := u4 2 8 17 34
def qHc := u4 8 14 23 46
def qHd := u4 8 14 23 34
def qHe := u4 14 22 40 46
def qHf := u4 14 22 34 40
def qHg := u4 2 10 40 46
def qHh := u4 2 10 34 40
def qHj := u4 1 9 14 47
def qHk := u4 1 9 14 34
def qHl := u4 1 9 14 46
def qHm := u4 1 9 14 41
def qHn := u4 3 8 32 41
def qHo := u4 3 8 32 47
def qHq := u2 3 14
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
def qIi := u4 8 14 23 47
def qIk := u4 8 14 23 41
def qIm := u4 1 10 21 46
def qIn := u4 1 10 21 34
def qIo := u3 22 41 47
def qIp := u3 10 41 47
def qIs := u4 10 15 33 41
def qIt := u4 3 9 32 41
def qIv := u4 3 9 32 47
def qIw := u4 9 22 33 41
def qJ0 := u3 17 23 39
def qJ1 := u4 10 33 41 46
def qJ2 := u3 17 23 33
def qJ3 := u4 10 34 39 47
def qJ4 := u4 22 33 41 46
def qJ5 := u4 22 34 39 47
def qJ6 := u5 3 9 14 22 48
def qJ7 := u3 2 7 40
def qJ8 := u4 2 15 40 48
def qJ9 := u4 1 14 40 48
def qJA := u5 2 10 15 21 48
def qJB := u3 2 21 39
def qJC := u5 3 7 15 23 41
def qJD := u5 3 7 15 23 47
def qJE := u3 3 14 33
def qJF := u4 8 21 40 48
def qJG := u3 2 8 40
def qJH := u4 9 15 39 47
def qJI := u4 1 16 34 46
def qJJ := u3 8 14 40
def qJK := u4 3 8 40 48
def qJL := u3 10 16 40
def qJM := u3 16 22 40
def qJX := u4 9 14 24 41
def qJY := u3 14 24 41
def qJZ := u3 14 32 40
def qJa := u3 14 24 32
def qJb := u4 9 14 24 47
def qJc := u3 14 24 47
def qJd := u4 8 23 32 40
def qJe := u4 8 17 32 40
def qJf := u3 2 24 41
def qJg := u3 2 32 40
def qJh := u3 2 24 32
def qJi := u3 2 24 47
def qJj := u2 24 41
def qJk := u2 24 47
def qJl := u3 14 23 32
def qJm := u4 2 17 32 40
def qJn := u3 22 32 40
def qJo := u3 16 21 47
def qJp := u3 16 21 41
def qJq := u2 10 21
def qJr := u3 3 8 40
def qJs := u3 8 21 40
def qJt := u2 3 22
def qJu := u3 14 40 48
def qJv := u3 0 8 48
def qJw := u3 0 8 17
def qJx := u4 0 9 22 39
def qJy := u4 0 9 22 33
def qJz := u3 2 40 48
def qK0 := u3 0 8 23
def qM0 := u4 2 7 15 47
def qM1 := u4 2 7 15 34
def qM2 := u4 8 16 32 41
def qM3 := u4 8 16 32 47
def qM4 := u4 1 24 40 46
def qM5 := u3 3 14 39
def qMG := u3 9 24 41
def qMH := u3 9 24 47
def qMI := u3 15 24 41
def qMJ := u3 15 24 47
def qMK := u3 14 40 46
def qML := u3 14 34 40
def qMM := u3 2 40 46
def qMN := u3 2 34 40
def qMO := u3 0 22 39
def qMP := u3 0 10 39
def qMQ := u3 0 22 33
def qMR := u3 0 10 33
def qMm := u4 3 7 22 46
def qMn := u4 3 7 22 34
def qMv := u4 2 7 15 46
def qMw := u4 2 7 15 41
def qMx := u4 9 24 32 41
def qN4 := u4 16 24 32 47
def qN5 := u4 1 24 34 40
def qN6 := u4 1 14 24 41
def qN7 := u4 1 14 24 47
def qN8 := u4 7 17 23 46
def qN9 := u4 10 23 33 46
def qNA := u4 2 7 41 46
def qNB := u4 7 17 23 34
def qNC := u4 10 23 34 39
def qND := u4 2 7 34 47
def qNE := u3 16 21 48
def qNF := u4 1 17 23 46
def qNG := u4 17 22 33 46
def qNH := u4 1 14 41 46
def qNI := u4 1 17 23 34
def qNJ := u4 17 22 34 39
def qNK := u4 1 14 34 47
def qNL := u4 3 8 23 47
def qNM := u4 3 8 23 41
def qNN := u4 8 17 21 47
def qNO := u4 8 17 21 41
def qNP := u4 7 22 40 46
def qNQ := u4 7 16 40 46
def qNR := u4 7 16 34 40
def qNS := u4 1 16 40 46
def qNT := u4 7 16 34 46
def qNU := u4 1 16 34 40
def qNV := u4 9 17 22 40
def qNW := u4 1 10 21 40
def qNs := u4 1 9 24 41
def qNt := u4 9 14 32 40
def qNu := u4 9 14 24 33
def qNv := u4 1 9 24 47
def qNw := u4 9 14 24 39
def qNx := u4 14 23 32 40
def qNy := u3 3 32 40
def qNz := u3 21 32 40
def qO0 := u3 3 16 40
def qO1 := u3 16 21 40
def qO2 := u4 15 23 32 40
def qO3 := u3 3 16 47
def qO4 := u3 3 16 41
def qO5 := u4 1 23 33 41
def qO6 := u2 24 34
def qO7 := u4 1 23 39 47
def qO8 := u2 24 46
def qO9 := u4 7 17 33 41
def qOA := u4 7 17 39 47
def qOB := u4 9 21 39 48
def qOC := u4 9 21 33 48
def qOD := u4 14 22 40 48
def qOE := u3 3 40 48
def qOF := u3 0 8 39
def qOG := u4 9 22 40 48
def qOH := u4 0 9 22 48
def qOI := u3 0 8 33
def qOJ := u3 21 40 48
def qOK := u4 7 16 40 48
def qQr := u3 9 34 46
def qQs := u3 15 34 46
def qR0 := u4 8 16 40 46
def qR1 := u4 9 24 32 47
def qR2 := u4 10 15 39 47
def qR3 := u4 8 16 34 40
def qR4 := u4 1 14 24 46
def qR5 := u4 9 22 39 47
def qR6 := u4 1 14 24 34
def qR7 := u5 3 9 14 33 41
def qR8 := u5 3 9 14 39 47
def qR9 := u5 2 15 21 33 41
def qRA := u5 2 15 21 39 47
def qRB := u4 1 10 40 46
def qRC := u4 7 22 34 40
def qRD := u4 10 23 34 40
def qRE := u4 10 23 40 46
def qRF := u4 10 21 34 40
def qRG := u4 10 21 40 46
def qRH := u4 3 22 34 40
def qRI := u4 3 22 40 46
def qRJ := u4 17 22 34 40
def qRK := u4 17 22 40 46
def qRL := u4 9 17 22 46
def qRM := u4 9 17 22 34
def qRT := u4 7 15 24 41
def qRU := u4 7 15 24 47
def qRV := u4 2 7 24 41
def qRW := u4 2 7 24 47
def qRX := u4 3 14 23 34
def qRY := u4 3 14 23 46
def qRZ := u4 2 17 21 34
def qRa := u4 2 17 21 46
def qRb := u4 0 17 22 39
def qRc := u3 0 9 39
def qRd := u4 0 9 22 47
def qRe := u4 0 17 22 33
def qRf := u3 0 9 33
def qRg := u4 0 9 22 41
def qRh := u3 0 15 39
def qRi := u3 0 15 33
def b0H := 0x7df9edfbf7effe7a72fdfbf7fedcf87efdfbf7efdffdf8ffdbf7effe3ff4e5fbf7effd39f0fdfbff6e7c3f
def b0I := 0x7cf7e9fbf7effdfa72fdfbf7fe9cf87efdfbf7efdfbffbf3dbf7effebff4e5fbf7ff3d39f0fdfbff6e7c3f
def b0J := 0x7df9e9fbf7effe7b72fdfbf7ee7c3f7efdfbf7efdfbffbf3dbf7effebff4e5fbf7ff3d39f0fdfbff6e7c3f
def b0K := 0x7df8e5fbf7effe7bf0fdfbf7fe9cbf7efdfbf7efdfbffbf3dbf7effebff4e5fbf7ff3d39f0fdfbff6e7c3f
def b0N := 0x7df9edfbf7effe7a72fdfbf7fedcf87efdfbf7efdffdf9efd3f7efdffbf4e5fbf7ff3d39f0fdfbff6e7c3f
def b0O := 0x7df9edfbf7effe7a72fdfbf7fedcf87efdfbf7efdffd7ff3dbf7effe7bf4e5fbf7fefd39f0fdfbff4e7c3f
def b0i := 0x7df9edfbf7effe7b74fdfbf7fedd797efdfbf7efdffdf9edd3f7effe3f75e5fbf7fedd3ff0fdfbf75e7c3f
def b0m := 0x3ffbf1fbf7effe7b74fdfbf7ee9ff87efdfbf7efdffdf9edd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f
def b0n := 0x3ffbf1fbf7effefb74fdfbf7eebc3f7efdfbf7efdffdf9edd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f
def b0o := 0x3ff8e9fbf7effefb7efdfbf7ff1d787efdfbf7efdffdf9edd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f
def b0p := 0x3ffae9fbf7effefbf0fdfbf7ff1d3f7efdfbf7efdffdf9edd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f
def b0q := 0x7df9e9fbf7effe7b72fdfbf7ee7c3f7efdfbf7efdfbffbefd3f7effefcf4e5fbf7ff3db9f0fdfbff7ebc3f
def b0r := 0x7df8e5fbf7effe7bf0fdfbf7fe9cbf7efdfbf7efdfbffbefd3f7effefcf4e5fbf7ff3db9f0fdfbff7ebc3f
def b0s := 0x7df9e9fbf7effe7b72fdfbf7ee7c3f7efdfbf7efdfbffbf3dbf7effefcf7e9fbf7fefd39f0fdfbff4e7c3f
def b0t := 0x7df8e5fbf7effe7bf0fdfbf7fe9cbf7efdfbf7efdfbffbf3dbf7effefcf7e9fbf7fefd39f0fdfbff4e7c3f
def b0w := 0x3ffbedfbf7effe3ff2fdfbf7fedd787efdfbf7efdffdf9edd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f
def b0x := 0x3ff9edfbf7effebf74fdfbf7fefcf87efdfbf7efdffdf9edd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f
def b0y := 0x3ffbf1fbf7effe3af2fdfbf7fedff87efdfbf7efdffdf9edd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f
def b0z := 0x3ffbf1fbf7effebaf2fdfbf7fefc3f7efdfbf7efdffdf9edd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f
def b10 := 0x3ff9edfbf7effeba7efdfbf7ff3cf87efdfbf7efdffdf9edd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f
def b11 := 0x3ffbedfbf7effebaf0fdfbf7ff3cbf7efdfbf7efdffdf9edd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f
def b12 := 0x7df8e9fbf7effe7bf2fdfbf7fedd787efdfbf7efdfbffbedd3f7effefc75e5fbf7fedd79f0fdfbf75e7c3f
def b13 := 0x7df9edfbf7effe7b74fdfbf7eebcf87efdfbf7efdfbffbedd3f7effefc75e5fbf7fedd79f0fdfbf75e7c3f
def b14 := 0x3ffbf1fbf7effdbaf2fdfbf7eebcf87efdfbf7efdfbffbedd3f7effefc75e5fbf7fedd79f0fdfbf75e7c3f
def b15 := 0x3ff6e9fbf7effebaf2fdfbf7ff3cf87efdfbf7efdfbffbedd3f7effefc75e5fbf7fedd79f0fdfbf75e7c3f
def b16 := 0x7df9edfbf7effdbaf2fdfbf7ee9ff87efdfbf7efdfbffbedd3f7effefc75e5fbf7ff3df9f0fdfbff6ebc3f
def b17 := 0x7df6e9fbf7effe3a7efdfbf7fefcf87efdfbf7efdfbffbedd3f7effefc75e5fbf7ff3df9f0fdfbff6ebc3f
def b18 := 0x7df9edfbf7effdbaf2fdfbf7ee9ff87efdfbf7efdfbffbf3dbf7effefcf6e9fbf7fedd79f0fdfbf75e7c3f
def b19 := 0x7df6e9fbf7effe3a7efdfbf7fefcf87efdfbf7efdfbffbf3dbf7effefcf6e9fbf7fedd79f0fdfbf75e7c3f
def m01 := 0x20400000000810200000000408000000000000000020408000000810004000000400102000000204080
def m02 := 0x1000400000000010200000000408100000000000001000408000000010204000000408002000000204080
def m04 := 0x20400000000810200000000408000000000000000020008000000800004000000000102000000204080
def m05 := 0x20400000000810200000000408000000000000000020408000000800004000000400100000000204000
def m0C := 0x1000400000000810200000000008100000000000001020008000000800204000000008102000000204080
def m0D := 0x1020400000000800200000000008100000000000000020408000000810004000000400102000000204080
def m0E := 0x1020000000000800200000000408100000000000000020408000000810004000000400102000000204080
def m0F := 0x1020000000000000200000000408000000000000000020408000000800004000000400002000000204080
def m0G := 0x1000400000000800200000000008000000000000000020408000000800004000000400002000000204080
def m0H := 0x1020400000000810000000000400100000000000000020408000000800004000000400100000000204000
def m0L := 0x20400000000800200000000408100000000000001020000000000800004000000000102000000004080
def m0M := 0x20400000000810200000000408000000000000001020000000000800004000000000102000000004080
def m0N := 0x20400000000810200000000408000000000000001020000000000800204000000008002000000004080
def m0O := 0x20400000000800200000000408100000000000001000008000000000204000000008002000000204080
def m0P := 0x20400000000810200000000408000000000000000020400000000800004000000400100000000004001
def m0T := 0x1000400000000810200000000408000000000000000020408000000800004000000400100000000204000
def m0U := 0x20400000000810200000000408000000000000001000008000000000204000000008002000000204080
def m0V := 0x20400000000800200000000408000000000000000020408000000800004000000400002000000204080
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
def m1O := 0x1020400000000800200000000408000000000000000020408000000800204000000408002000000204080
def m1P := 0x1000400000000810200000000008100000000000001000408000000800004000000008002000000004080
def m1Q := 0x1000000000000010200000000008100000000000001000408000000800004000000008002000000004080
def m1R := 0x1020000000000010200000000408100000000000001000408000000800004000000008002000000004080
def m1S := 0x1000400000000810200000000008100000000000001020000000000000204000000400002000000204080
def m1T := 0x1000000000000010200000000008100000000000001020000000000000204000000400002000000204080
def m1U := 0x1020000000000010200000000408100000000000001020000000000000204000000400002000000204080
def m1V := 0x1000000000000010200000000008100000000000000020008000000800004000000000102000000204080
def m1W := 0x1000400000000010200000000408000000000000000000408000000800004000000408000000000004080
def m1X := 0x1000400000000010200000000408000000000000000020408000000800004000000408000000000204080
def m1Y := 0x20400000000800200000000408000000000000000020008000000800004000000008100000000200080
def m1j := 0x1000000000000010200000000008100000000000001020000000000800204000000008002000000004080
def m1k := 0x20400000000810200000000408000000000000001000008000000000204000000400002000000004080
def m1l := 0x20400000000810200000000408000000000000001000400000000000004000000008002000000204080
def m1m := 0x20400000000810000000000400100000000000001000008000000000204000000408000000000204080
def m1n := 0x20400000000810000000000400100000000000001000408000000000204000000008002000000204000
def m1o := 0x20400000000800200000000408100000000000001000008000000000200000000008002000000204080
def m1p := 0x20400000000810200000000408000000000000001000008000000000200000000008002000000204080
def m1q := 0x20400000000800200000000408100000000000001000008000000000204000000008002000000200080
def m1r := 0x20400000000810200000000408000000000000001000008000000000204000000008002000000200080
def m1s := 0x20400000000810000000000400100000000000001000008000000000204000000008000000000204080
def m1t := 0x20400000000810000000000400100000000000001000008000000000204000000008002000000204000
def m1u := 0x20400000000800200000000408000000000000000000408000000000004000000408000000000204080
def m1v := 0x20000000000800200000000400100000000000000000008000000000204000000008000000000200080
def m1w := 0x20400000000800000000000008100000000000000000008000000000204000000008000000000200080
def m1x := 0x20400000000800200000000408000000000000000000008000000000204000000008000000000200080
def m1y := 0x20400000000800200000000408000000000000000000408000000000204000000400002000000204000
def m1z := 0x20000000000800200000000400100000000000000000008000000000200000000008002000000204000
def m20 := 0x20400000000800000000000008100000000000000000008000000000200000000008002000000204000
def m21 := 0x20400000000800200000000408000000000000000000008000000000200000000008002000000204000
def m22 := 0x20400000000800200000000408000000000000000000408000000010200000000408100000000200001
def m23 := 0x1020000000000010200000000400100000000000000020408000000800004000000400002000000204080
def m24 := 0x1000400000000810000000000008100000000000000020408000000800004000000400002000000204080
def m25 := 0x20000000000800200000000400100000000000000000408000000000200000000408000000000200001
def m26 := 0x20400000000800000000000008100000000000000000408000000000200000000408000000000200001
def m27 := 0x20400000000800200000000408000000000000000000408000000000200000000408000000000200001
def m28 := 0x20400000000810200000000408000000000000000020008000000800200000000408100000000200001
def m29 := 0x20400000000810200000000408000000000000000020408000000800200000000008100000000200001
def v00 : Nat × List Menu := (0,[])
def v05 : Nat × List Menu := (m05,[(24,[q3i,q4L,q05,q0X]),(16,[q3U,q3h,q5Y,q04,q0W]),(48,[q31,q5R,q62,q2i,q3Q]),(56,[q4c,q3z,q8v,q4u,q30,q3B]),(32,[q0V,q1C,q1D,q06,q3V,q1w]),(40,[q0U,q28,q0q,q1B,q1L,q07,q3W,q21])])
def v0T : Nat × List Menu := (m0H,[(56,[q4c,q4u,q13,q08]),(48,[q31,q5R,q09,q14]),(16,[q3U,qBx,q3g,q3h,q5P]),(24,[q3i,qGc,qBy,q4E,q4L,q4t]),(32,[q0V,q0z,q1V,q0c,q0Z,q1Q]),(40,[q0U,q1m,q1u,q02,q11,q1W,q0J,q0I,q1R])])
def v0a : Nat × List Menu := (m0u,[(48,[q0g,q0B,q0P,q01]),(40,[qA9,qAD,q1z,q8S]),(56,[q7I,q0f,q0A,q0O,q00]),(32,[qEU,qAB,qEV,q1t,q8R]),(24,[q1a,q4I,q1I,q6F,q0F]),(16,[q1b,q1J,q5v,q3r,q0C])])
def v0b : Nat × List Menu := (m0v,[(48,[q0g,q0B,q0P,q01]),(40,[qAA,qAE,q1z,q8s]),(56,[q7I,q0f,q0A,q0O,q00]),(32,[qEW,qAC,qEV,q1t,q8q]),(24,[q1h,q5Q,q1B,q6G,q0H]),(16,[q1i,q1C,q5K,q3s,q0G])])
def v0c : Nat × List Menu := (m0M,[(40,[q20,q1c]),(56,[q1J,q1K,q0w]),(48,[q1I,q1O,q0k]),(32,[qAl,q27,q1X]),(16,[q06,q4V,q1w]),(24,[q07,q2r,q4W,q21])])
def v0d : Nat × List Menu := (m0M,[(40,[q1w,q1e]),(56,[q1C,q1D,q0x]),(48,[q1B,q1L,q0l]),(32,[qAm,q21,q1Z]),(16,[q04,q4V,q20]),(24,[q05,q2r,q4W,q27])])
end TripleMasks
open TripleMasks
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3100 : List Batch := [
(0x7df9edfbf7effd3f70fdfbf7fe5c3f7efdfbf7efdfbffbf3dbf7effebff5e5fbf7ff3d3f70fdfbff7e5c3f,(m1O,[(56,[q2w,q2S,q4z,q8G,q4m,q5J,q0S,q1F,q0G,q2E]),(48,[q2T,q3G,q5Z,q6Y,q32,q3e,q0T,q0H,q2A,q1E]),(40,[q1k,q33,q0U,q2R,q1a,q5p,q6Z,q2O,q4n,q0F]),(32,[q2o,q1l,q0V,q1b,q1g,q4P,q5q,q0C,q1m,q50]),(24,[q4E,q9h,q9F,q0K,q3l,q1S,q5K,qQr,q3R,q3v,q5L,q1s,q1q]),(16,[q3f,q8H,qQs,q0L,q3g,q9i,q1T,q9G,q34,q3w,q2J,q1j,q2p])])),
(0x7df9e9fbf7effdbf70fdfbf7fe5c3f7efdfbf7efdfbffbf3dbf7effebff5e5fbf7ff3d3f70fdfbff7e5c3f,(m1O,[(56,[q2w,q2S,q4z,q8G,q4m,q5J,q0S,q1F,q0G,q2E]),(48,[q2T,q3G,q5Z,q6Y,q32,q3e,q0T,q0H,q2A,q1E]),(40,[q1k,q33,q0U,q2R,q1a,q5p,q6Z,q2O,q4n,q0F]),(32,[q2o,q1l,q0V,q1b,q1g,q4P,q5q,q0C,q1m,q50]),(24,[q4E,q9F,q7z,q0K,q3l,q6z,q1S,q5K,q3R,q3v,q5L,q1s,q1q]),(16,[q3f,q8m,q8H,q0L,q3g,q1T,q9G,q80,q34,q3w,q2J,q1j,q2p])])),
(0x7df9edfbf7effd3f70fdfbf7fe5c3f7efdfbf7efdfbffbefd3f7effefcf5e5fbf7ff3df970fdfbff7e9c3f,(m0F,[(48,[qGL]),(40,[q8E,q8I]),(56,[q5o,q3d,q1p,qAt]),(32,[qHa,q4O,qBS,q66,q0C]),(16,[q7j,q3w,q79,q34,q5L,qIo,q1S,q16,q0a]),(24,[q51,q9a,qA1,q8l,q80,q9h,q7a,qEL,q81,qAw])])),
(0x7df9e9fbf7effdbf70fdfbf7fe5c3f7efdfbf7efdfbffbefd3f7effefcf5e5fbf7ff3df970fdfbff7e9c3f,(m0F,[(48,[qEJ]),(40,[q8E,q8I]),(56,[q5o,q3d,q1p,qAt]),(32,[qGK,q4O,qBS,q66,q0C]),(16,[q7j,q3v,q3R,q34,q2J,q1T,q1S,q16,q0a]),(24,[q51,q9a,qA1,q8l,q7z,q9i,q7a,qEL,q81,qAw])])),
(0x7df7e5fbf7effe3f70fdfbf7fe9c3f7efdfbf7efdfbffbefd3f7effefcf5e5fbf7ff3df970fdfbff7e9c3f,(m0G,[(48,[qEI]),(40,[q8A,q8J]),(56,[q65,q3c,q1g,qAs]),(32,[qGJ,q4N,q6j,qCN,q0G]),(16,[q7i,q2c,q1T,q1S,q43,q3R,q34,q17,q0W]),(24,[q51,q9b,qA1,q8F,q9i,q7z,qEM,q7b,qAx,q8K])])),
(0x7df5e5fbf7effe3f70fdfbf7fedc3f7efdfbf7efdfbffbefd3f7effefcf5e5fbf7ff3df970fdfbff7e9c3f,(m0G,[(48,[qGM]),(40,[q8A,q8J]),(56,[q65,q3c,q1g,qAs]),(32,[qHb,q4N,q6j,qCN,q0G]),(16,[q7i,q5a,qIo,q1S,q4F,q79,q34,q17,q0W]),(24,[q51,q9b,qA1,q8F,q9h,q80,qEM,q7b,qAx,q8K])])),
(0x7df9edfbf7effd3f70fdfbf7fe5c3f7efdfbf7efdfbffbf3dbf7effefcf7e9fbf7fefd7970fdfbff5e5c3f,(m0F,[(32,[qGN]),(40,[q8E,q8I]),(56,[q5n,q3b,q1p,qAt]),(48,[qHc,qBk,q6W,q0F]),(16,[qA0,q1s,q7A,q3R,q2p,qIp,q1T,q0b,q18]),(24,[q51,q9e,qA1,q8k,q7z,q9i,q82,qD1,q7c,qDt])])),
(0x7df9e9fbf7effdbf70fdfbf7fe5c3f7efdfbf7efdfbffbf3dbf7effefcf7e9fbf7fefd7970fdfbff5e5c3f,(m0F,[(32,[qEG]),(40,[q8E,q8I]),(56,[q5n,q3b,q1p,qAt]),(48,[qIk,qBk,q6W,q0F]),(16,[qA0,q1j,q34,q3R,q1q,q1S,q1T,q0b,q18]),(24,[q51,q9e,qA1,q8k,q80,q9h,q82,qD1,q7c,qDt])])),
(0x7df7e5fbf7effe3f70fdfbf7fe9c3f7efdfbf7efdfbffbf3dbf7effefcf7e9fbf7fefd7970fdfbff5e5c3f,(m0G,[(32,[qEF]),(40,[q8A,q8J]),(56,[q64,q3a,q1g,qAs]),(48,[qIi,q6k,qCO,q0H]),(16,[q9Z,q25,q1S,q1T,q1r,q34,q3R,q0X,q19]),(24,[q51,q9d,qA1,q8B,q9h,q80,qD2,q8L,qDu,q7d])])),
(0x7df5e5fbf7effe3f70fdfbf7fedc3f7efdfbf7efdfbffbf3dbf7effefcf7e9fbf7fefd7970fdfbff5e5c3f,(m0G,[(32,[qGO]),(40,[q8A,q8J]),(56,[q64,q3a,q1g,qAs]),(48,[qHd,q6k,qCO,q0H]),(16,[q9Z,q3H,qIp,q1T,q1y,q7A,q3R,q0X,q19]),(24,[q51,q9d,qA1,q8B,q9i,q7z,qD2,q8L,qDu,q7d])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3100 : List Nat := []
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3100 : verify sample3100 cert3100 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3101 : List Batch := [
(0x3ffbf1fbf7effdbf72fdfbf7fe9cf87efdfbf7efdffdf9efd3f7effe3ff4e5fbf7fefd39f0fdfbff4e7c3f,(m0L,[(40,[qAh,q0Q]),(48,[q0g,q2K,q0M]),(32,[q7H,qBo,q0N]),(24,[q6n,q46,q0h]),(16,[q47,q5f,q0d]),(56,[qAj,q0f,q2Z,q0R])])),
(0x7d7fedfbf7effe7bf4fdfbf7efdcf87efdfbf7efdffdf9efd3f7effe3ff4e5fbf7fefd39f0fdfbff4e7c3f,v0a),
(0x7df8fdfbf7efdffb72fdfbf7fefd787efdfbf7efdffdf9efd3f7effe3ff4e5fbf7fefd39f0fdfbff4e7c3f,v0b),
(0x3ff7e9fbf7effebf72fdfbf7ff1cf87efdfbf7efdffdf9efd3f7effe3ff4e5fbf7fefd39f0fdfbff4e7c3f,(m0L,[(40,[qAi,q0R]),(48,[q0g,q2L,q0N]),(32,[q7J,qBp,q0M]),(24,[q6o,q48,q0e]),(16,[q49,q5g,q0Y]),(56,[qAk,q0f,q2a,q0Q])])),
(0x3ffbedfbf7effefcf4fdfbf7ee7c3f7efdfbf7efdffdf9efd3f7effe3ff4e5fbf7fefd39f0fdfbff4e7c3f,v0c),
(0x3ffae5fbf7effefcf0fdfbf7fefd3f7efdfbf7efdffdf9efd3f7effe3ff4e5fbf7fefd39f0fdfbff4e7c3f,v0d),
(0x7d7ff1fbf7effdfa72fdfbf7efdcf87efdfbf7efdffdf8ffdbf7effe3ff4e5fbf7effd39f0fdfbff6e7c3f,(m0C,[(24,[q1o,q0F,q4J,q1a]),(16,[q4K,q1b,q1v,q0C]),(56,[q03,q1P,q0A,q00,q0E]),(48,[q02,q1Y,q0D,q0B,q01]),(40,[qGT,q2f,q1z,q6C,q36,q2h,q8F,q4s]),(32,[qGU,q2U,q1t,q6E,q2d,q2G,q5O,q8B])])),
(0x7d7fedfbf7effe7a72fdfbf7efdcf87efdfbf7efdffdf8ffdbf7effe3ff4e5fbf7effd39f0fdfbff6e7c3f,(m0C,[(24,[q0j,q0F,q5u,q1a]),(16,[q5c,q1b,q10,q0C]),(56,[q03,q1P,q0A,q00,q0E]),(48,[q02,q1Y,q0D,q0B,q01]),(40,[q6e,q2f,q1z,q7m,q36,q2h,q8R,qG5]),(32,[q67,q2U,q1t,q7e,q2d,q2G,qG6,q8S])])),
(b0H,v00),
(b0H,v00),
(0x7d7ff1fbf7effdfa72fdfbf7efdcf87efdfbf7efdffd7ff3dbf7effe7bf4e5fbf7fefd39f0fdfbff4e7c3f,(m1P,[(56,[q0A,q03,q00]),(24,[q1M,qCS,q1N]),(16,[q3T,q1b,q1v,q0C]),(48,[q7B,q2F,q0D,q0B,q01]),(32,[qGU,q2U,q1t,q6E,q2d,q2G]),(40,[qR0,qG2,qG3,qHn,qDG,q4R,q5b,q7m,q2f,q1z,qAD,q8o,q7Y,qBl])])),
(0x7d7fedfbf7effe7a72fdfbf7efdcf87efdfbf7efdffd7ff3dbf7effe7bf4e5fbf7fefd39f0fdfbff4e7c3f,(m1P,[(56,[q0A,q03,q00]),(24,[q1M,q9Z,q1N]),(16,[q3m,q1b,q10,q0C]),(48,[q7B,q2F,q0D,q0B,q01]),(32,[q67,q2U,q1t,q7e,q2d,q2G]),(40,[qG2,qM2,qG3,qHn,q4R,q44,q5b,q7m,qG0,q2f,q1z,q8o,q7Y,qBl])])),
(b0O,(m1Q,[(56,[qB0,q0A,q03,q00]),(48,[q7B,qAz,q2F,q0D,q0B,q01]),(40,[qG2,qG3,qEN,q4R,q5b,qFt,qHf,qMv,qMw,q2f,q0c,q8o,q7Y,q1z,qBl]),(32,[q2x,q35,qGQ,qM4,qDw,qMx,q8C,q1t,q2G]),(16,[q52,q10,q2e,q4o,q4N,q0Y]),(24,[qIs,q84,qA5,qA0,qA4])])),
(b0O,(m1Q,[(56,[qAz,q0A,q03,q00]),(48,[q7B,qB0,q2F,q0D,q0B,q01]),(40,[qG2,qG3,qN4,q4R,q5b,qFs,qHe,qM0,qM1,q7Z,q3I,q0Z,q9H,q1z,qBl]),(32,[q2U,q2d,qGR,qR1,q8D,qN5,qEQ,q1t,q2G]),(16,[q5M,q15,q2g,q4p,q4O,q0d]),(24,[qR2,q83,qA6,q9Z,qA3])])),
(0x7df8fdfbf7efdffa72fdfbf7fedcf87efdfbf7efdffd7ff3dbf7effe7bf4e5fbf7fefd39f0fdfbff4e7c3f,(m1R,[(56,[q0A,q03,q00]),(24,[q1E,qA0,q1F]),(16,[q53,q1i,q15,q0G]),(48,[q7B,q2F,q0D,q0B,q01]),(32,[q6a,q35,q1t,q7k,q2x,q2G]),(40,[qG2,qM3,qG3,qHo,q4R,q45,q5b,q86,qG1,q3I,q1z,q7Z,q9H,qBl])])),
(0x7df6fdfbf7efdffa72fdfbf7ff1cf87efdfbf7efdffd7ff3dbf7effe7bf4e5fbf7fefd39f0fdfbff4e7c3f,(m1R,[(56,[q0A,q03,q00]),(24,[q1E,qCT,q1F]),(16,[q4Y,q1i,q26,q0G]),(48,[q7B,q2F,q0D,q0B,q01]),(32,[qHv,q35,q1t,q6d,q2x,q2G]),(40,[qR3,qG2,qG3,qHo,qDH,q4R,q5b,q86,q3I,q1z,qAE,q7Z,q9H,qBl])])),
(0x7d7ff1fbf7effdfa72fdfbf7efdcf87efdfbf7efdffdf9efd3f7efdffbf4e5fbf7ff3d39f0fdfbff6e7c3f,(m1S,[(48,[q0B,q02,q01]),(24,[q3T,q1o,q0F,q1a]),(16,[q68,q1N,qAk,q1M]),(56,[q4U,q2H,q0A,q00,q0E]),(40,[qGT,q2f,q1z,q6C,q36,q2h]),(32,[q7e,qDG,q4R,q5b,qHl,qHm,qD8,q2U,q1t,qAB,q7l,q6x,qB2])])),
(0x7d7fedfbf7effe7a72fdfbf7efdcf87efdfbf7efdffdf9efd3f7efdffbf4e5fbf7ff3d39f0fdfbff6e7c3f,(m1S,[(48,[q0B,q02,q01]),(24,[q3m,q0j,q0F,q1a]),(16,[q68,q1N,qDs,q1M]),(56,[q4U,q2H,q0A,q00,q0E]),(40,[q6e,q2f,q1z,q7m,q36,q2h]),(32,[q7e,q4R,q44,q5b,qHl,qHm,qD8,qFy,q2U,q1t,q7l,q6x,qB2])])),
(b0N,(m1T,[(48,[qAz,q0B,q02,q01]),(56,[qB0,q4U,q2H,q0A,q00,q0E]),(32,[qFw,qEN,q4R,q5b,qHj,q6y,qHk,q35,q0I,q85,qHg,qM4,qR4,qN6,qD8,q1t,qB2]),(40,[qIv,q9E,q8n,q2f,q36,q1z,q2h]),(24,[q0q,q5e,q8Q,q0h,q2z,q4r]),(16,[qR5,q6b,qA4,qDs,qA5])])),
(b0N,(m1T,[(48,[qB0,q0B,q02,q01]),(56,[qAz,q4U,q2H,q0A,q00,q0E]),(32,[qFx,qN4,q4R,q5b,qHl,q2U,q0J,q7l,qHm,q6x,qN7,qHh,qN5,qR6,qD8,q1t,qB2]),(40,[q8N,qIt,q9C,q3S,q3I,q1z,q2h]),(24,[q0j,q5N,q8O,q0e,q2y,q4q]),(16,[qIw,q68,qA3,qEK,qA6])])),
(0x7df8fdfbf7efdffa72fdfbf7fedcf87efdfbf7efdffdf9efd3f7efdffbf4e5fbf7ff3d39f0fdfbff6e7c3f,(m1U,[(48,[q0B,q02,q01]),(24,[q53,q0q,q0H,q1h]),(16,[q6b,q1F,qEK,q1E]),(56,[q4U,q2H,q0A,q00,q0E]),(40,[q6p,q3I,q1z,q86,q3S,q2h]),(32,[q7k,q4R,q45,q5b,qHj,qHk,qD8,qFz,q35,q1t,q6y,q85,qB2])])),
(0x7df6fdfbf7efdffa72fdfbf7ff1cf87efdfbf7efdffdf9efd3f7efdffbf4e5fbf7ff3d39f0fdfbff6e7c3f,(m1U,[(48,[q0B,q02,q01]),(24,[q4Y,q1x,q0H,q1h]),(16,[q6b,q1F,qAj,q1E]),(56,[q4U,q2H,q0A,q00,q0E]),(40,[qHw,q3I,q1z,q6c,q3S,q2h]),(32,[q7k,qDH,q4R,q5b,qHj,qHk,qD8,q35,q1t,qAC,q6y,q85,qB2])])),
(0x7df7e9fbf7effe7a72fdfbf7efdcf87efdfbf7efdffdf9efd3f7effe3ff4e5fbf7effdb9f0fdfbff7ebc3f,(m0w,[(48,[q1z,q8L]),(32,[q8S,q9m]),(40,[q1x,q56,q3m]),(56,[q6k,q7K,q7L,q0E]),(24,[q0F,q1a,q0B,q01]),(16,[q7f,qBq,qAy,q2N,qBr,q4Q,q4S])])),
(0x7df8fdfbf7effdfa72fdfbf7fe9cf87efdfbf7efdffdf9efd3f7effe3ff4e5fbf7effdb9f0fdfbff7ebc3f,(m0x,[(48,[q1z,q82]),(32,[q8s,q9m]),(40,[q1o,q56,q53]),(56,[q6W,q7K,q7L,q0E]),(24,[q0H,q1h,q0B,q01]),(16,[q7M,qBs,qEX,q2E,qBt,q4S,q4Q])])),
(0x7df7e9fbf7effe3f72fdfbf7efdcf87efdfbf7efdfbffbefd3f7effefc7ee5fbf7fedfb9f0fdfbff4e7c3f,(m0D,[(24,[q1a,q11,q0e,q0F]),(16,[q0z,q0Y,q1b,q0C]),(40,[q0x,q0g,q2C,q3L,q0Q]),(32,[q0l,q0f,q29,q3M,q0N]),(56,[q6j,q7g,q3q,q8T,q8U,q8V]),(48,[q6k,q7f,q3o,q8W,q8X,q8Y])])),
(0x7df8fdfbf7effdbf72fdfbf7fe9cf87efdfbf7efdfbffbefd3f7effefc7ee5fbf7fedfb9f0fdfbff4e7c3f,(m0E,[(24,[q1h,q11,q0h,q0H]),(16,[q0z,q0d,q1i,q0G]),(40,[q0w,q0g,q2D,q3N,q0R]),(32,[q0k,q0f,q2B,q3O,q0M]),(56,[q66,q7N,q3p,q8T,q8U,q8V]),(48,[q6W,q7M,q3n,q8W,q8X,q8Y])])),
(0x3ffbf1fbf7effdfa72fdfbf7ee7c3f7efdfbf7efdfbffbefd3f7effefc7ee5fbf7fedfb9f0fdfbff4e7c3f,(m01,[(24,[q07,q1B,q0e,q21]),(16,[q1C,q0Y,q06,q1w]),(40,[q0w,q1O,q05,q0X,q1c]),(32,[q0k,q1K,q04,q0W,q1X]),(56,[q30,q1T,q3p,q12,q2b,q5w]),(48,[q1S,q2i,q3n,q3A,q0t,q5x])])),
(0x3ff6e5fbf7effefaf0fdfbf7ff1cbf7efdfbf7efdfbffbefd3f7effefc7ee5fbf7fedfb9f0fdfbff4e7c3f,(m01,[(24,[q05,q1I,q0h,q27]),(16,[q1J,q0d,q04,q20]),(40,[q0x,q1L,q07,q0b,q1e]),(32,[q0l,q1D,q06,q0a,q1Z]),(56,[q30,q1T,q3q,q12,q2b,q5y]),(48,[q1S,q2i,q3o,q3A,q0t,q5z])])),
(0x7df7e9fbf7effe7a72fdfbf7efdcf87efdfbf7efdfbffbf3dbf7effe7b7ee5fbf7fefd39f0fdfbff4e7c3f,(0x1000000000000810200000000008100000000000000020408000000800004000000400100000000204080,[(56,[q2c,q2F,q7L,qAF]),(32,[q7B,q3w,qDI,q01]),(40,[q2d,qEY,q02,q8C]),(16,[qHx,qN8,qDJ,q3m,qJ0]),(24,[q6D,qJ1,qN9,qB7,q9n,qDK,q9o]),(48,[q44,qNA,q0O,q7Y,q4W,q8Z,q7m,qGV])])),
(0x7df8fdfbf7effdfa72fdfbf7fe9cf87efdfbf7efdfbffbf3dbf7effe7b7ee5fbf7fefd39f0fdfbff4e7c3f,(0x1020000000000010200000000008100000000000000020408000000800004000000400100000000204080,[(56,[q2J,q2F,q7L,qAF]),(32,[q7B,q4F,qDI,q01]),(40,[q2x,qEY,q02,q8D]),(16,[qG4,qNB,qDJ,q53,qJ2]),(24,[q6D,qJ3,qNC,qB6,q9o,qDL,q9n]),(48,[q45,qND,q0O,q7Z,q4W,q8Z,q86,qGV])])),
(0x7df7e9fbf7effe7a72fdfbf7efdcf87efdfbf7efdffdf8ffdbf7effe3ff7e9fbf7fefd39f0fdfbff4e7c3f,(m0y,[(48,[q8R,q9p]),(40,[q26,q3m,q56]),(32,[q1t,q31,q8K]),(24,[q1b,q0C,q0A,q00]),(56,[qHy,q6j,q7K,q7L,q0D]),(16,[q7g,q87,qBq,qAy,q2M,qBr,q4Q,q4S])])),
(0x7df8fdfbf7effdfa72fdfbf7fe9cf87efdfbf7efdffdf8ffdbf7effe3ff7e9fbf7fefd39f0fdfbff4e7c3f,(m0z,[(48,[q8q,q9p]),(40,[q1v,q53,q56]),(32,[q1t,q32,q81]),(24,[q1i,q0G,q0A,q00]),(56,[qHz,q66,q7K,q7L,q0D]),(16,[q7N,q7o,qBs,qEX,q2A,qBt,q4S,q4Q])])),
(0x7df7e9fbf7effe7a72fdfbf7efdcf87efdfbf7efdfbff9efd3f7effefbf4e5fbf7ff1fb9f0fdfbff6e7c3f,(0x1000000000000810200000000008100000000000000020408000000800004000000400102000000204000,[(56,[q25,q2H,qNE,qEZ,q7L,qAG]),(32,[q4U,q1s,qDM,q00]),(48,[q36,qEY,q03,q9C]),(24,[qGW,qNF,qDN,qJ0,q3m]),(16,[q6l,qJ4,qNG,q9q,q9l,qDO,q9r]),(40,[q44,qNH,q0P,q6x,q4V,q7e,qEa,q8Z])])),
(0x7df8fdfbf7effdfa72fdfbf7fe9cf87efdfbf7efdfbff9efd3f7effefbf4e5fbf7ff1fb9f0fdfbff6e7c3f,(0x1020000000000010200000000008100000000000000020408000000800004000000400102000000204000,[(56,[q1q,q2H,qNE,qEZ,q7L,qAG]),(32,[q4U,q1y,qDM,q00]),(48,[q3S,qEY,q03,q9E]),(24,[qES,qNI,qDN,qJ2,q53]),(16,[q6l,qJ5,qNJ,q9r,q9k,qDP,q9q]),(40,[q45,qNK,q0P,q6y,q4V,q7k,qEa,q8Z])])),
(0x7df9edfbf7effe7a72fdfbf7ee7c3f7efdfbf7efdfbffbf3dbf7effefcf6e5fbf7ff3d39f0fdfbff4e7c3f,v00),
(0x7df8e5fbf7effe7af0fdfbf7fedcbf7efdfbf7efdfbffbf3dbf7effefcf6e5fbf7ff3d39f0fdfbff4e7c3f,v00),
(0x7df9e9fbf7effe7b72fdfbf7ee7c3f7efdfbf7efdfbffbf3dbf7effefcf6e5fbf7ff3d39f0fdfbff4e7c3f,v00),
(0x7df8e5fbf7effe7bf0fdfbf7fe9cbf7efdfbf7efdfbffbf3dbf7effefcf6e5fbf7ff3d39f0fdfbff4e7c3f,v00),
(0x7c7fe9fbf7effdfa72fdfbf7efdcf87efdfbf7efdfbffbf3dbf7effebff4e5fbf7ff3d39f0fdfbff6e7c3f,(m10,[(16,[q0L,q0Y,q1b,q10,q1v]),(24,[q0K,q1j,q2p,q1a,q0e,q0j,q1o]),(56,[q2Y,q38,q00,q0E]),(48,[q2W,q2V,q0D,q01]),(32,[q1n,q2d,q39,q2X,q5O]),(40,[q1f,q9j,q36,q37,q2q,q4s])])),
(b0I,(m1V,[(56,[q2Y,q38,q00,q0E]),(48,[q2W,q2V,q0D,q01]),(40,[qA8,qHt,q1f,q6c,q8l,q8q,q37,q2q]),(32,[qHs,qA9,q1n,q8S,q6E,q8B,q39,q2X]),(24,[q0K,q3H,q1x,q1r,q0q,qB7,q4r,q0H]),(16,[q0L,q3v,q5L,q10,q1v,q9k,q4o,q0C])])),
(b0I,(m1V,[(56,[q2Y,q38,q00,q0E]),(48,[q2W,q2V,q0D,q01]),(40,[q9j,qHu,q1f,q8R,q6C,q8F,q37,q2q]),(32,[qHr,qAA,q1n,q6d,q8k,q8s,q39,q2X]),(24,[q0K,q1j,q0j,q2p,q1o,qB6,q4q,q0F]),(16,[q0L,q5a,q43,q26,q15,q9l,q4p,q0G])])),
(0x7cf6fdfbf7efdffa72fdfbf7fe9cf87efdfbf7efdfbffbf3dbf7effebff4e5fbf7ff3d39f0fdfbff6e7c3f,(m11,[(16,[q0L,q0d,q1i,q26,q15]),(24,[q0K,q3H,q1r,q1h,q0h,q1x,q0q]),(56,[q2Y,q38,q00,q0E]),(48,[q2W,q2V,q0D,q01]),(32,[q1n,q2x,q39,q2X,q5P]),(40,[q1f,qA8,q3S,q37,q2q,q4t])])),
(0x3ff9e9fbf7effe7b72fdfbf7ee7c3f7efdfbf7efdfbffbf3dbf7effebff4e5fbf7ff3d39f0fdfbff6e7c3f,(m04,[(48,[q8t,q9s,qBV,q0t]),(40,[q8a,qB8,q05,q1c]),(56,[qAn,qCU,qAH,qBu,q12]),(32,[q60,q9t,q5Y,q04,q1X]),(16,[q0L,q0l,q0Y,q06,q03]),(24,[q0K,q1A,q07,q0x,q0e,q02])])),
(0x3ff8e5fbf7effe7bf0fdfbf7fe9cbf7efdfbf7efdfbffbf3dbf7effebff4e5fbf7ff3d39f0fdfbff6e7c3f,(m04,[(48,[q8u,qAI,qBW,q0t]),(40,[q8b,qB9,q07,q1e]),(56,[qBA,qCV,qAJ,qBu,q12]),(32,[q61,q9u,q6X,q06,q1Z]),(16,[q0L,q0k,q0d,q04,q03]),(24,[q0K,q1A,q05,q0w,q0h,q02])])),
(b0J,(0x20400000000010200000000408000000000000000020008000000800200000000400002000000004080,[(24,[qJ6,q7p,q3f,q4Z,q0e,q1A,q0a]),(32,[q60,q1m,q5Y,q04]),(48,[qR7,qBV,q0t,qBT,q81]),(40,[q3U,qB8,q9v,q2O,q6l,qJ7,q7x]),(56,[qAH,q12,q18,q0G]),(16,[q1s,q0l,q03,q0j])])),
(b0K,(0x400000000810200000000408000000000000000020008000000800200000000400002000000004080,[(24,[qJ6,q7p,q3U,q4a,q0h,q1A,q0W]),(32,[q61,q1u,q6X,q06]),(48,[qR8,qBW,q0t,qBT,q8K]),(40,[q3f,qB9,qAK,q2j,q6l,qJ7,q7y]),(56,[qAJ,q12,q19,q0C]),(16,[q1y,q0k,q03,q0q])])),
(b0J,(0x20400000000010200000000408000000000000000020408000000800004000000008002000000204080,[(16,[q0L,q1j,q0l,q06,q03,q0j]),(24,[q7p,q4E,q0K,q07,q3x,q0b,q0e,q22]),(32,[q2o,q9t,q1m,q9w,q60,q9I,qEb,q7l]),(40,[q1k,qJ8,qEc,q4L,q8a,q2O,qB8,q05,q70,qDr,q8N]),(56,[q2w,qCU,qAH,q12,qDx,q4l,q0G]),(48,[q2T,q9s,q1q,qNL,q8t,q0t,q9k,qBV,q32,q4o])])),
(b0K,(0x400000000810200000000408000000000000000020408000000800004000000008002000000204080,[(16,[q0L,q1r,q0k,q04,q03,q0q]),(24,[q7p,q4L,q0K,q05,q3y,q0X,q0h,q22]),(32,[q2o,q9u,q1u,qAL,q61,q9I,qEb,q85]),(40,[q1k,qJ8,qEc,q4E,q8b,q2j,qB9,q07,q70,qEH,q8n]),(56,[q2w,qCV,qAJ,q12,qEd,q4l,q0C]),(48,[q2T,qAI,q25,qNM,q8u,q0t,q9l,qBW,q31,q4p])])),
(b0J,(0x20400000000010200000000408000000000000000020008000000800204000000400002000000204080,[(16,[q0K,q07,q0x,q10,q02]),(24,[q0L,q4Z,q3g,q06,q2s,q0Y,q0a]),(40,[q33,qB8,q8a,q9v,qAM,q8o,qGX]),(32,[q1l,qDQ,qJ9,q3h,q60,q9t,q04,qDw,q28,q5Y]),(48,[q3G,qBV,q8t,q0t,qBX,q4k,q0H]),(56,[q2S,qAn,q2J,qNN,qAH,q12,qB6,qCU,q4z,q4q])])),
(b0K,(0x400000000810200000000408000000000000000020008000000800204000000400002000000204080,[(16,[q0K,q05,q0w,q15,q02]),(24,[q0L,q4a,q3h,q04,q2s,q0d,q0W]),(40,[q33,qB9,q8b,qAK,qAM,q9H,qGX]),(32,[q1l,qDQ,qJ9,q3g,q61,q9u,q06,qEQ,q28,q6X]),(48,[q3G,qBW,q8u,q0t,qBv,q4k,q0F]),(56,[q2S,qBA,q2c,qNO,qAJ,q12,qB7,qCV,q4u,q4r])])),
(b0J,(0x20400000000010200000000408000000000000000020400000000800004000000008002000000200080,[(40,[q8a,qDr,q05]),(56,[qR9,qCU,q12,q82,qBU]),(48,[q8t,q0t,q16,q0H]),(16,[q1A,q0x,q10,q02]),(24,[qJA,q3l,q3x,q2t,q0b,q0Y]),(32,[q3i,q9t,q9w,q28,q6D,q77,qGY])])),
(b0K,(0x400000000810200000000408000000000000000020400000000800004000000008002000000200080,[(40,[q8b,qEH,q07]),(56,[qRA,qCV,q12,q8L,qBU]),(48,[q8u,q0t,q17,q0F]),(16,[q1A,q0w,q15,q02]),(24,[qJA,q3i,q3y,q2t,q0X,q0d]),(32,[q3l,q9u,qAL,q28,q6D,q78,qGY])])),
(0x7df9edfbf7effe7a72fdfbf7ee7c3f7efdfbf7efdfbffbf3dbf7effefcf4e5fbf7ff3d39f0fdfbff4e7c3f,v00),
(0x7df8e5fbf7effe7af0fdfbf7fedcbf7efdfbf7efdfbffbf3dbf7effefcf4e5fbf7ff3d39f0fdfbff4e7c3f,v00),
(b0J,(0x400000000810200000000408000000000000000020008000000800004000000400100000000004080,[(16,[q1X]),(48,[qDy,q0t]),(24,[q0Y,q06]),(56,[q68,q12,q0C]),(40,[qBw,q3U,q1O,q0W]),(32,[q1l,qDQ,qJ9,q0s,q3f,qI0,qGW,q0e,q1A,q28,q7y])])),
(b0K,(0x20400000000010200000000408000000000000000020008000000800004000000400100000000004080,[(16,[q1Z]),(48,[qEe,q0t]),(24,[q0d,q04]),(56,[q6b,q12,q0G]),(40,[qBw,q3f,q1L,q0a]),(32,[q1l,qDQ,qJ9,q0y,q3U,qI1,qES,q0h,q1A,q28,q7x])])),
(0x7df9e9fbf7effe7b72fdfbf7ee7c3f7efdfbf7efdfbffbf3dbf7effebf7ee5fbf7ff3d39f0fdfbff6e7c3f,(0x400000000810200000000408000000000000000020408000000800004000000008100000000204080,[(16,[q5Y,q04,q1X]),(32,[q4E,qGW,q0e,q28,q07,q6D,qGY]),(24,[q2o,q0Y,q0i,q9I,qEb]),(56,[q12,qI2,q68,q0C]),(48,[qNL,q0t,q9l,q7H]),(40,[qBw,q4L,q1K,q05,q0X])])),
(0x7df8e5fbf7effe7bf0fdfbf7fe9cbf7efdfbf7efdfbffbf3dbf7effebf7ee5fbf7ff3d39f0fdfbff6e7c3f,(0x20400000000010200000000408000000000000000020408000000800004000000008100000000204080,[(16,[q6X,q06,q1Z]),(32,[q4L,qES,q0h,q28,q05,q6D,qGY]),(24,[q2o,q0d,q0n,q9I,qEb]),(56,[q12,qJB,q6b,q0G]),(48,[qNM,q0t,q9k,q7J]),(40,[qBw,q4E,q1D,q07,q0b])])),
(0x7df9e9fbf7effe7b72fdfbf7ee7c3f7efdfbf7efdfbffbf3dbf7effefcf4e5fbf7ff3d39f0fdfbff4e7c3f,v00),
(0x7df8e5fbf7effe7bf0fdfbf7fe9cbf7efdfbf7efdfbffbf3dbf7effefcf4e5fbf7ff3d39f0fdfbff4e7c3f,v00),
(b0J,(m1W,[(56,[q68,q0C,q0G]),(24,[q1s,q9I,qEb,q7l]),(48,[q7q,qDy,qEf]),(16,[q1j,q5Y,q04,q06]),(40,[qJC,qBw,q2O,q0z,q3V,q1O,q0J,qGZ]),(32,[qJD,q6Y,q0s,qGW,q0e,q7p,q1l,q7r,q4b,q28])])),
(b0K,(m1W,[(56,[q6b,q0G,q0C]),(24,[q1y,q9I,qEb,q85]),(48,[q7q,qEe,qEf]),(16,[q1r,q6X,q04,q06]),(40,[qJD,qBw,q2j,q0z,q3V,q1L,q0I,qGa]),(32,[qJC,q71,q0y,qES,q0h,q7p,q1l,q7r,q4b,q28])])),
(b0J,(m1X,[(24,[q3i,q4E,q07,q6D,q77,qGY]),(32,[q2o,q7r,q4b,q0V,q0i,q7h,q0Y]),(16,[q3f,qI0,q3h,q04,qDw,q1A,q7y,q5Y]),(40,[q0U,qBw,q11,q0c,q1K,q3W,qGZ]),(48,[q5Z,q31,q6k,q4X,q9l,q0H,qEg]),(56,[q4z,q4c,q66,q3P,q4q,q2S,qB6,qI2,q68,q0C])])),
(b0K,(m1X,[(24,[q3l,q4L,q05,q6D,q78,qGY]),(32,[q2o,q7r,q4b,q0V,q0n,q7h,q0d]),(16,[q3U,qI1,q3g,q06,qEQ,q1A,q7x,q6X]),(40,[q0U,qBw,q11,q0Z,q1D,q3W,qGa]),(48,[q5R,q32,q6W,q4X,q9k,q0F,qEg]),(56,[q4u,q4m,q6j,q3B,q4r,q2S,qB7,qJB,q6b,q0G])])),
(0x7df9edfbf7effe7a72fdfbf7ee7c3f7efdfbf7efdfbffbf3d3f7effebff6e5fbf7ff1fb9f0fdfbff4e7c3f,(0x400000000810200000000408000000000000000020008000000800204000000400102000000204000,[(16,[q05,q1c]),(24,[q3g,qHx,qAw,q0Y,q06,q6l,qJ7]),(32,[q33,q1A,q0e,q0s,qAM,qGX]),(56,[qNN,q12,qB7,qAo]),(48,[q0t,q84,qJE,q0F]),(40,[qBw,q1O,q3h,q5Y,q04,q0W])])),
(0x7df8e5fbf7effe7af0fdfbf7fedcbf7efdfbf7efdfbffbf3d3f7effebff6e5fbf7ff1fb9f0fdfbff4e7c3f,(0x20400000000010200000000408000000000000000020008000000800204000000400102000000204000,[(16,[q07,q1e]),(24,[q3h,qG4,qAx,q0d,q04,q6l,qJ7]),(32,[q33,q1A,q0h,q0y,qAM,qGX]),(56,[qNO,q12,qB6,qAp]),(48,[q0t,q83,qM5,q0H]),(40,[qBw,q1L,q3g,q6X,q06,q0a])])),
(0x7df9edfbf7effe7a72fdfbf7ee7c3f7efdfbf7efdfbffbf3d3f7effebff6e5fbf7ff3db9f0fdfbff4e7c3f,(0x400000000810200000000408000000000000000020400000000800004000000000102000000204000,[(16,[q1c]),(56,[qGb,q12]),(32,[q0e,q07]),(48,[q8t,q84,q0t,q0F]),(40,[qBw,q3i,q1K,q0X]),(24,[q1k,qJ8,qEc,q3e,q0i,q3l,qAN,qHx,q0Y,q2t,q78,q70])])),
(0x7df8e5fbf7effe7af0fdfbf7fedcbf7efdfbf7efdfbffbf3d3f7effebff6e5fbf7ff3db9f0fdfbff4e7c3f,(0x20400000000010200000000408000000000000000020400000000800004000000000102000000204000,[(16,[q1e]),(56,[qI3,q12]),(32,[q0h,q05]),(48,[q8u,q83,q0t,q0H]),(40,[qBw,q3l,q1D,q0b]),(24,[q1k,qJ8,qEc,q4A,q0n,q3i,qAO,qG4,q0d,q2t,q77,q70])])),
(0x7df9edfbf7effe7a72fdfbf7ee7c3f7efdfbf7efdfbffbf3dbf7effefcf6e5fbf7ff3db9f0fdfbff4e7c3f,v00),
(0x7df8e5fbf7effe7af0fdfbf7fedcbf7efdfbf7efdfbffbf3dbf7effefcf6e5fbf7ff3db9f0fdfbff4e7c3f,v00)
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3101 : List Nat := [0x10f730001d7c800019629056a,0x10f730001d7c800019629056a,0x141d70001b6f8962f,0x141d7000109882a5f,0x141d70001b6f8962f,0x141d7000109882a5f,0x141d7000109882a5f,0x19ae6000104de25a9,0x12ede00010e094656,0x19ae6000104de25a9,0x12ede00010e094656,0x12ede00010e094656,0x1b707000125a8674f,0x19ae7000109882a5f,0x19ae7000109882a5f,0x16a99000104f66fc2,0x1b707000125a8674f,0x1b707000125a8674f,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x10eca00010a054679,0x10eca00010a054679]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3101 : verify sample3101 cert3101 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3102 : List Batch := [
(0x7df9e9fbf7effe7b72fdfbf7ee7c3f7efdfbf7efdfbffbf3dbf7effefcf6e5fbf7ff3db9f0fdfbff4e7c3f,v00),
(0x7df8e5fbf7effe7bf0fdfbf7fe9cbf7efdfbf7efdfbffbf3dbf7effefcf6e5fbf7ff3db9f0fdfbff4e7c3f,v00),
(0x7d7fedfbf7effe7a72fdfbf7ee7c3f7efdfbf7efdfbffbf3d3f7effebff6e5fbf7ff3db9f0fdfbff4e7c3f,(m0T,[(56,[q4c,q4u,q1N,q0C]),(48,[q31,q5R,q0F,q1M]),(24,[q3i,q4L,q05,q0X]),(16,[q3U,q3h,q5Y,q04,q0W]),(32,[q0V,q3e,q0i,q0Y,q0z,q3V]),(40,[q5S,q0U,q0s,q0e,q28,q11,q3W])])),
(0x3ffbedfbf7effe7af0fdfbf7ee7c3f7efdfbf7efdfbffbf3d3f7effebff6e5fbf7ff3db9f0fdfbff4e7c3f,v05),
(0x7df7e9fbf7effe397efdfbf7fedff87efdfbf7efdfbffbf3d3f7effebff6e5fbf7ff3db9f0fdfbff4e7c3f,v0T),
(0x7d7fedfbf7effe7a72fdfbf7ee7c3f7efdfbf7efdfbffbf3d3f7effefcf6e5fbf7ff3d39f0fdfbff6e7c3f,v00),
(0x3ffbedfbf7effe7af0fdfbf7ee7c3f7efdfbf7efdfbffbf3d3f7effefcf6e5fbf7ff3d39f0fdfbff6e7c3f,v00),
(0x7df9edfbf7effdb97efdfbf7fe9ff87efdfbf7efdfbffbf3d3f7effefcf6e5fbf7ff3d39f0fdfbff6e7c3f,v00),
(0x7df7e9fbf7effe397efdfbf7fedff87efdfbf7efdfbffbf3d3f7effefcf6e5fbf7ff3d39f0fdfbff6e7c3f,v00),
(0x7df8e5fbf7efdffaf0fdfbf7fedcbf7efdfbf7efdfbffbf3d3f7effefcf6e5fbf7ff3d39f0fdfbff6e7c3f,v00),
(0x3ff8e5fbf7effefaf0fdfbf7fefc3f7efdfbf7efdfbffbf3d3f7effefcf6e5fbf7ff3d39f0fdfbff6e7c3f,v00),
(0x7d7fedfbf7effe7a72fdfbf7ee7c3f7efdfbf7efdfbffbf3dbf7effefcf4e5fbf7ff3db9f0fdfbff4e7c3f,v00),
(0x3ffbedfbf7effe7af0fdfbf7ee7c3f7efdfbf7efdfbffbf3dbf7effefcf4e5fbf7ff3db9f0fdfbff4e7c3f,v00),
(0x7df9edfbf7effdb97efdfbf7fe9ff87efdfbf7efdfbffbf3dbf7effefcf4e5fbf7ff3db9f0fdfbff4e7c3f,v00),
(0x7df7e9fbf7effe397efdfbf7fedff87efdfbf7efdfbffbf3dbf7effefcf4e5fbf7ff3db9f0fdfbff4e7c3f,v00),
(0x7df8e5fbf7efdffaf0fdfbf7fedcbf7efdfbf7efdfbffbf3dbf7effefcf4e5fbf7ff3db9f0fdfbff4e7c3f,v00),
(0x3ff8e5fbf7effefaf0fdfbf7fefc3f7efdfbf7efdfbffbf3dbf7effefcf4e5fbf7ff3db9f0fdfbff4e7c3f,v00),
(0x7df9e9fbf7effe7b72fdfbf7ee7c3f7efdfbf7efdfbffaffdbf7effebff4e5fbf7ff3d39f0fdfbff6e7c3f,(0x20400000000800200000000408000000000000000020008000000800204000000400100000000204080,[(56,[q2J,q5N,q4d]),(48,[q8o,q84,qJE,q0F]),(16,[q10,q9s,qAP,qBz]),(40,[qDy,qRB,qDw,q5Y,q04]),(24,[q2s,qBT,q81,q0Y,q06]),(32,[q3G,q1A,q0s,qBX,q4k,q0H])])),
(b0J,(m1Y,[(56,[q52,q4d]),(40,[q77,q9l,q7H]),(32,[q16,q07,q0H]),(16,[q10,qAP,q34,qBz]),(48,[qNP,qDr,q8a,q84,q0F,q05]),(24,[q2T,q2t,q78,q9k,q32,q3l,q0i,q4o,qAN,q0Y])])),
(b0K,(m1Y,[(56,[q5M,q4d]),(40,[q78,q9k,q7J]),(32,[q17,q05,q0F]),(16,[q15,qAP,q34,qBz]),(48,[qRC,qEH,q8b,q83,q0H,q07]),(24,[q2T,q2t,q77,q9l,q31,q3i,q0n,q4p,qAO,q0d])])),
(0x7df9e9fbf7effe7b72fdfbf7ee7c3f7efdfbf7efdfbffbefd3f7effebff4e5fbf7ff3db9f0fdfbff7ebc3f,(0x20400000000000200000000408000000000000000020400000000800004000000400002000000204080,[(48,[qDr]),(40,[q1A,q4k]),(32,[qC0,qBS,q77]),(56,[q5L,q2J,q3d,q4d,q1h]),(16,[qAP,q07,q10,qBz,qBp]),(24,[q2s,qFz,q0b,q0m,q1E,q0a,q8w])])),
(0x7df8e5fbf7effe7bf0fdfbf7fe9cbf7efdfbf7efdfbffbefd3f7effebff4e5fbf7ff3db9f0fdfbff7ebc3f,(0x400000000800200000000408000000000000000020400000000800004000000400002000000204080,[(48,[qEH]),(40,[q1A,q4k]),(32,[qC0,qCN,q78]),(56,[q5a,q2c,q3c,q4d,q1a]),(16,[qAP,q05,q15,qBz,qBo]),(24,[q2s,qFy,q0X,q0o,q1M,q0W,q8x])])),
(b0q,(0x20400000000000200000000408000000000000000020008000000800004000000000102000000200080,[(40,[])])),
(b0r,(0x400000000800200000000408000000000000000020008000000800004000000000102000000200080,[(40,[])])),
(0x7df9edfbf7efdffa72fdfbf7ee7c3f7efdfbf7efdfbffbefd3f7effefcf4e5fbf7ff3db9f0fdfbff7ebc3f,(m0F,[(40,[])])),
(0x7df9e9fbf7efdffb72fdfbf7ee7c3f7efdfbf7efdfbffbefd3f7effefcf4e5fbf7ff3db9f0fdfbff7ebc3f,(m0F,[(40,[])])),
(0x7d7ee5fbf7effe7bf0fdfbf7fe9cbf7efdfbf7efdfbffbefd3f7effefcf4e5fbf7ff3db9f0fdfbff7ebc3f,(m0G,[(40,[])])),
(0x7d7ee5fbf7effe7af0fdfbf7fedcbf7efdfbf7efdfbffbefd3f7effefcf4e5fbf7ff3db9f0fdfbff7ebc3f,(m0G,[(40,[])])),
(0x7df9e9fbf7effe7b72fdfbf7ee7c3f7efdfbf7efdfbffbefd3f7effefc7ee5fbf7ff3db9f0fdfbff7ebc3f,(0x1020400000000000200000000408000000000000000020408000000800004000000400100000000204080,[(40,[q4X,qBB,qJF]),(24,[qAQ,q51,q3h,qC1,q8l,q8S,q7a,q07]),(32,[q5o,q1E,q8w]),(16,[q7j,qGd,qRD,q77,q16,q34,q7y]),(48,[qEJ,q65,qJG,q11,q7O,qEh,q1K]),(56,[q66,q4O,q3d,qD0,q1h,q0C])])),
(0x7df8e5fbf7effe7bf0fdfbf7fe9cbf7efdfbf7efdfbffbefd3f7effefc7ee5fbf7ff3db9f0fdfbff7ebc3f,(0x1000400000000800200000000408000000000000000020408000000800004000000400100000000204080,[(40,[q4X,qBY,qJF]),(24,[qAQ,q51,q3g,qC1,q8F,q8s,q7b,q05]),(32,[q65,q1M,q8x]),(16,[q7i,qGd,qRE,q78,q17,q34,q7x]),(48,[qEI,q5o,qJG,q11,q7O,qEi,q1D]),(56,[q6j,q4N,q3c,qD0,q1a,q0G])])),
(b0q,(0x1020400000000000200000000408000000000000000020008000000000004000000400100000000200080,[(32,[q5o,q1E,q8w]),(24,[qAQ,q51,q07]),(16,[q3v,q3R,q7j,qGd,q1A,q16,q34,q4k]),(48,[qEJ,q84,q0F,qHq]),(56,[qGJ,q3d,qEE,q8E,q42]),(40,[qC0,qBS,q4X,qBB,qJF])])),
(b0r,(0x1000400000000800200000000408000000000000000020008000000000004000000400100000000200080,[(32,[q65,q1M,q8x]),(24,[qAQ,q51,q05]),(16,[q43,q3R,q7i,qGd,q1A,q17,q34,q4k]),(48,[qEI,q83,q0H,qHq]),(56,[qGK,q3c,qJH,q8A,q42]),(40,[qC0,qCN,q4X,qBY,qJF])])),
(0x7df9e9fbf7effe7b72fdfbf7ee7c3f7efdfbf7efdfbffbefd3f7effefcf4e5fbf7ff1fb9f0fdfbff7ebc3f,(0x1020400000000000200000000408000000000000000020400000000000004000000400102000000204000,[(48,[q84,q0F,qHq]),(56,[qGJ,q3d]),(24,[qNQ,qAQ,qJI,q9d,q51,q07]),(16,[q3v,qGd,q6y,q9J,q16,qDr,q34]),(40,[q65,qC0,qBS,qJG,q11,q7O,qEh,q1K]),(32,[qRF,qIn,q9g,q5o,q0Y,q5h,q8w,q1E])])),
(0x7df8e5fbf7effe7bf0fdfbf7fe9cbf7efdfbf7efdfbffbefd3f7effefcf4e5fbf7ff1fb9f0fdfbff7ebc3f,(0x1000400000000800200000000408000000000000000020400000000000004000000400102000000204000,[(48,[q83,q0H,qHq]),(56,[qGK,q3c]),(24,[qNR,qAQ,qJI,q9e,q51,q05]),(16,[q43,qGd,q6x,q9J,q17,qEH,q34]),(40,[q5o,qC0,qCN,qJG,q11,q7O,qEi,q1D]),(32,[qRG,qIm,q9f,q65,q0d,q5h,q8x,q1M])])),
(0x7df9e9fbf7effe7b72fdfbf7ee7c3f7efdfbf7efdfbffbf3dbf7effebff7e9fbf7fefd39f0fdfbff4e7c3f,(0x20400000000000200000000408000000000000000020408000000800004000000400002000000004080,[(32,[q5Y]),(40,[q2t,q4l]),(48,[qC2,qBk,q7x]),(16,[qAP,q0j,q06,qBz,qAi]),(56,[q1q,q2p,q3b,q2e,q4d,q1i]),(24,[q22,qG1,q0p,q0a,q1F,q0b,qAR])])),
(0x7df8e5fbf7effe7bf0fdfbf7fe9cbf7efdfbf7efdfbffbf3dbf7effebff7e9fbf7fefd39f0fdfbff4e7c3f,(0x400000000800200000000408000000000000000020408000000800004000000400002000000004080,[(32,[q6X]),(40,[q2t,q4l]),(48,[qC2,qCO,q7y]),(16,[qAP,q0q,q04,qBz,qAh]),(56,[q25,q3H,q3a,q2g,q4d,q1b]),(24,[q22,qG0,q0r,q0W,q1N,q0X,qAS])])),
(b0s,(0x20400000000000200000000408000000000000000020008000000800000000000000102000000204080,[(40,[])])),
(b0t,(0x400000000800200000000408000000000000000020008000000800000000000000102000000204080,[(40,[])])),
(0x7df9edfbf7efdffa72fdfbf7ee7c3f7efdfbf7efdfbffbf3dbf7effefcf7e9fbf7fefd39f0fdfbff4e7c3f,(m0F,[(40,[])])),
(0x7df9e9fbf7efdffb72fdfbf7ee7c3f7efdfbf7efdfbffbf3dbf7effefcf7e9fbf7fefd39f0fdfbff4e7c3f,(m0F,[(40,[])])),
(0x7d7ee5fbf7effe7bf0fdfbf7fe9cbf7efdfbf7efdfbffbf3dbf7effefcf7e9fbf7fefd39f0fdfbff4e7c3f,(m0G,[(40,[])])),
(0x7d7ee5fbf7effe7af0fdfbf7fedcbf7efdfbf7efdfbffbf3dbf7effefcf7e9fbf7fefd39f0fdfbff4e7c3f,(m0G,[(40,[])])),
(0x7df9e9fbf7effe7b72fdfbf7ee7c3f7efdfbf7efdfbffbf3dbf7effefc7fe9fbf7fefd39f0fdfbff4e7c3f,(0x1020400000000000200000000408000000000000000000408000000800004000000400100000000004080,[(56,[q3b]),(40,[q68,q0C,qFu]),(24,[qNS,qAQ,qNT,q9b,q51,q06]),(16,[qGe,q7Z,qGf,q5Y,q18,q3R]),(48,[q64,qC2,qBk,qJJ,q7O,q0z,q1O,qEh]),(32,[q5n,qRH,qMn,q9c,qEj,q4b,qAR,q1F])])),
(0x7df8e5fbf7effe7bf0fdfbf7fe9cbf7efdfbf7efdfbffbf3dbf7effefc7fe9fbf7fefd39f0fdfbff4e7c3f,(0x1000400000000800200000000408000000000000000000408000000800004000000400100000000004080,[(56,[q3a]),(40,[q6b,q0G,qFu]),(24,[qNU,qAQ,qNT,q9a,q51,q04]),(16,[qGe,q7Y,qGf,q6X,q19,q3R]),(48,[q5n,qC2,qCO,qJJ,q7O,q0z,q1L,qEi]),(32,[q64,qRI,qMm,q9Y,qEj,q4b,qAS,q1N])])),
(b0s,(0x1020400000000000200000000408000000000000000000408000000800000000000000102000000204000,[(32,[q5n,q1F,qAR]),(24,[qAQ,q51,q06]),(16,[q1j,q34,qGe,q2t,q18,q3R,q4l]),(40,[qEG,q68,q0C,qFu]),(56,[q3b,qEE,q8E,q42]),(48,[qC2,qBk,q5i,qBC,qJK])])),
(b0t,(0x1000400000000800200000000408000000000000000000408000000800000000000000102000000204000,[(32,[q64,q1N,qAS]),(24,[qAQ,q51,q04]),(16,[q1r,q34,qGe,q2t,q19,q3R,q4l]),(40,[qEF,q6b,q0G,qFu]),(56,[q3a,qJH,q8A,q42]),(48,[qC2,qCO,q5i,qBZ,qJK])])),
(0x7df9e9fbf7effe7b72fdfbf7ee7c3f7efdfbf7efdfbffbf3dbf7effebff4e5fbf7effd39f0fdfbff6e7c3f,(0x20400000000800200000000408000000000000000020408000000800004000000008102000000204000,[(56,[q52,q1q,q4d]),(40,[q7l,qI2,q68,q0C]),(16,[qAn,q0j,qAP,qBz]),(48,[qGb,qNP,q8N,qDr,q05]),(32,[q22,q0e,q82,qBU,q07]),(24,[q2w,q2t,qDx,q0i,q4l,q0G])])),
(0x7df9e9fbf7effe7b72fdfbf7ee7c3f7efdfbf7efdfbffbf3dbf7effefcf7e9fbf7fedfb9f0fdfbff4e7c3f,(0x1020400000000000200000000408000000000000000020408000000800004000000400102000000204000,[(48,[q5i,qBC,qJK]),(24,[qAQ,q51,q4L,q7s,q7c,q06,q8k,q8R]),(32,[q5n,q1F,qAR]),(16,[q1j,qGe,qRJ,q18,q7x,q3R,q78]),(40,[qEG,q64,qJJ,q7O,q0z,q1O,qEh]),(56,[q6W,q1i,q3b,qCz,q0F])])),
(0x7df8e5fbf7effe7bf0fdfbf7fe9cbf7efdfbf7efdfbffbf3dbf7effefcf7e9fbf7fedfb9f0fdfbff4e7c3f,(0x1000400000000800200000000408000000000000000020408000000800004000000400102000000204000,[(48,[q5i,qBZ,qJK]),(24,[qAQ,q51,q4E,q7s,q7d,q04,q8B,q8q]),(32,[q64,q1N,qAS]),(16,[q1r,qGe,qRK,q19,q7y,q3R,q77]),(40,[qEF,q5n,qJJ,q7O,q0z,q1L,qEi]),(56,[q6k,q1b,q3a,qCz,q0H])])),
(0x7df8e5fbf7effe3ff0fdfbf7fe9cbf7efdfbf7efdfbffbf3dbf7effefcf7e9fbf7fefd39f0fdfbff4e7c3f,(0x1000400000000800200000000008000000000000000020008000000800004000000400100000000204080,[(40,[qEF]),(48,[qJH,q8A,q42]),(56,[q6k,qCO,qCz,q0H]),(16,[q3R,qRL,q77,q25,q3H,q1r,q34,q19]),(32,[q64,q9Y,q1g,qAs]),(24,[q51,q0n,q3C,qGg,q04,q29])])),
(0x7df9e9fbf7effe3f72fdfbf7ee7c3f7efdfbf7efdfbffbf3dbf7effefcf7e9fbf7fefd39f0fdfbff4e7c3f,(0x1020000000000000200000000408000000000000000020008000000800004000000400100000000204080,[(40,[qEG]),(48,[qEE,q8E,q42]),(56,[qBk,q6W,qCz,q0F]),(16,[q3R,qRM,q78,q1j,q34,q1q,q2p,q18]),(32,[q5n,q9c,q1p,qAt]),(24,[q51,q3D,q0i,qGh,q2B,q06])])),
(0x3ffbf1fbf7effd39f0fdfbf7ee7c3f7efdfbf7efdfbffbf3dbf7effefcf7e9fbf7fefd39f0fdfbff4e7c3f,(0x20400000000010200000000400000000000000000020008000000800004000000400100000000204080,[(56,[q3Q,qCz]),(48,[q53,q8J]),(24,[q57,q58,q05,q1V]),(40,[qGN,q2i]),(32,[qJL,qDE,q3x,qEk]),(16,[qNV,qEb,q2p,q0o,q0r,q0W])])),
(0x3ff4e5fbf7effeb9f0fdfbf7ff3c3f7efdfbf7efdfbffbf3dbf7effefcf7e9fbf7fefd39f0fdfbff4e7c3f,(0x400000000810000000000408000000000000000020008000000800004000000400100000000204080,[(56,[q3X,qCz]),(48,[q3m,q8I]),(24,[q57,q59,q07,q1V]),(40,[qGO,q2i]),(32,[qJL,qDE,q3y,qEl]),(16,[qNV,qEb,q3H,q0m,q0p,q0a])])),
(0x7df8e5fbf7effe3ff0fdfbf7fe9cbf7efdfbf7efdfbffbefd3f7effefcf4e5fbf7ff3db9f0fdfbff7ebc3f,(0x1000400000000800200000000008000000000000000020408000000800004000000000102000000204000,[(56,[qEI]),(48,[qJH,q8A,q42]),(24,[qJI,q51,qGg,q05,q2C]),(16,[q9J,q34,q7x,q5a,q2c,q43,q3R,q7i,q6x,q17]),(40,[q6j,qCN,q4N,qD0,q0G]),(32,[q65,qIm,q9f,q1g,q8x,qAs])])),
(0x7df9e9fbf7effe3f72fdfbf7ee7c3f7efdfbf7efdfbffbefd3f7effefcf4e5fbf7ff3db9f0fdfbff7ebc3f,(0x1020000000000000200000000408000000000000000020408000000800004000000000102000000204000,[(56,[qEJ]),(48,[qEE,q8E,q42]),(24,[qJI,q51,qGh,q2D,q07]),(16,[q9J,q34,q7y,q3v,q3R,q5L,q2J,q7j,q6y,q16]),(40,[qBS,q66,q4O,qD0,q0C]),(32,[q5o,qIn,q9g,q1p,q8w,qAt])])),
(0x3ffbf1fbf7effd39f0fdfbf7ee7c3f7efdfbf7efdfbffbefd3f7effefcf4e5fbf7ff3db9f0fdfbff7ebc3f,(0x20400000000010200000000400000000000000000020408000000800004000000000102000000204000,[(16,[qGX,q5L,q0r,q0X,q0o]),(56,[qGL,q30]),(48,[q53,q8J]),(40,[q3B,qD0]),(24,[q0n,qAx,q58,q04,q1W]),(32,[qJM,qNW,qDC,q3x,q1Z,qEk])])),
(0x3ff4e5fbf7effeb9f0fdfbf7ff3c3f7efdfbf7efdfbffbefd3f7effefcf4e5fbf7ff3db9f0fdfbff7ebc3f,(0x400000000810000000000408000000000000000020408000000800004000000000102000000204000,[(16,[qGX,q5a,q0p,q0b,q0m]),(56,[qGM,q30]),(48,[q3m,q8I]),(40,[q3P,qD0]),(24,[q0i,qAw,q59,q06,q1W]),(32,[qJM,qNW,qDC,q3y,q1X,qEl])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3102 : List Nat := [0x10eca00010a054679,0x10eca00010a054679,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3102 : verify sample3102 cert3102 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3103 : List Batch := [
(0x7d7fedfbf7effe7b74fdfbf7efdd797efdfbf7efdffdf9edd3f7effe3f75e5fbf7fedd3ff0fdfbf75e7c3f,(m12,[(40,[qAD,qBa]),(32,[qEU,qAB,qAq]),(24,[q9x,q7G,q0F]),(16,[q7t,q4I,q0C]),(56,[q0O,q6H,q2k,q0A,q0E]),(48,[q0P,q6I,q2P,q0D,q0B])])),
(b0i,(m1j,[(56,[q0O,q6H,q0A,q0E]),(48,[q0P,q6I,q0D,q0B]),(40,[qAA,q10,qBD,qBa]),(32,[q9j,qBG,q0q,qAq]),(24,[qAr,q7G,q6F,q7P,qAS]),(16,[q7t,q5Q,q3s,q9L,q8w])])),
(b0i,(m1j,[(56,[q0O,q6H,q0A,q0E]),(48,[q0P,q6I,q0D,q0B]),(40,[qA9,qBE,q15,qBa]),(32,[qA8,q0j,qBF,qAq]),(24,[q9x,q8d,q6G,q7Q,qAR]),(16,[q8c,q4I,q3r,q9K,q8x])])),
(0x7df8fdfbf7efdffb74fdfbf7fedd797efdfbf7efdffdf9edd3f7effe3f75e5fbf7fedd3ff0fdfbf75e7c3f,(m13,[(40,[qAE,qBa]),(32,[qEW,qAC,qAq]),(24,[qAr,q8d,q0H]),(16,[q8c,q5Q,q0G]),(56,[q0O,q6H,q2l,q0A,q0E]),(48,[q0P,q6I,q2Q,q0D,q0B])])),
(0x3ffbedfbf7effefc74fdfbf7eebcbf7efdfbf7efdffdf9edd3f7effe3f75e5fbf7fedd3ff0fdfbf75e7c3f,(m0N,[(40,[q20,q0o]),(32,[q27,q0r]),(24,[q37,q4f,q21]),(16,[q39,q2r,q1w]),(48,[q1I,q0k,q0d,q1x,q2P]),(56,[q7t,q1J,q0w,q0h,q26,q2k])])),
(0x3ffae9fbf7effefcf2fdfbf7fedd3f7efdfbf7efdffdf9edd3f7effe3f75e5fbf7fedd3ff0fdfbf75e7c3f,(m0N,[(40,[q1w,q0m]),(32,[q21,q0p]),(24,[q37,q4f,q27]),(16,[q39,q2r,q20]),(48,[q1B,q0l,q0Y,q1o,q2Q]),(56,[q8c,q1C,q0x,q0e,q1v,q2l])])),
(b0m,(0x20400000000810200000000400100000000000001000008000000000204000000400002000000004080,[(16,[q6J,q0a]),(24,[q8g,q8f,qGl,q59,qGm,q6K]),(56,[q1J,q0f,q8p,q2Z,q0R]),(40,[qGn,q3E,qBH,q92]),(48,[q4I,q1n,q1I,q0g,qEq,q2K,q16,q0M]),(32,[q3F,qJX,qNs,qNt,qEO,qJY,q88,qJZ,qJa,q9f,qAx,qC5])])),
(b0n,(m1k,[(16,[q6J,q0a]),(40,[q9Z,q0X,qBH,q1c]),(24,[q8g,q8f,qGl,q59,q6K]),(48,[q4I,q60,q1I,q1O,q3i,q0k,qEq,qGo,q81]),(56,[q0w,q1J,q1K,q8p]),(32,[qNu,qG8,qAl,q9M,qC5,q0W,q0r,q1X])])),
(b0o,(0x20400000000810000000000408100000000000001000008000000000204000000400002000000004080,[(16,[q6J,q0W]),(24,[q8h,q8e,qGp,q58,qGq,q6K]),(56,[q1C,q0f,q8p,q2a,q0Q]),(40,[qGn,q3E,qBH,q93]),(48,[q5Q,q1n,q1B,q0g,qEq,q2L,q17,q0N]),(32,[q3F,qJb,qNv,qNt,qEO,qJc,q89,qJZ,qJa,q9g,qC5,qAw])])),
(b0p,(m1k,[(16,[q6J,q0W]),(40,[qA0,q0b,qBH,q1e]),(24,[q8h,q8e,qGp,q58,q6K]),(48,[q5Q,q61,q1B,q1L,q3l,q0l,qEq,qGo,q8K]),(56,[q0x,q1C,q1D,q8p]),(32,[qNw,qG9,qAm,q94,qC5,q0a,q0p,q1Z])])),
(b0m,(0x20400000000810200000000400100000000000001000400000000000004000000008002000000204080,[(24,[q2u,q0b]),(16,[q5D,qGr,q8g,q8f,qGl,q59]),(48,[q1I,q0g,q8r,q2K,q0M]),(32,[qJd,qEr,q3F,qC4,q88]),(40,[qDf,qJe,q3E,q92,qJf,qJg,qJh,q9Y,qD2,qEs]),(56,[q7t,q2X,qBX,qEt,q7G,q1f,qAj,q1J,q0f,q2Z,q0R,q18])])),
(b0n,(m1l,[(24,[q2u,q0b]),(32,[qEr,qC4,q0W,q1X]),(40,[q9N,qEs,q0X,q1c,q0o]),(48,[q3h,q0k,q1I,q1O,q8r]),(16,[q5D,q8g,q8f,qGl,q59]),(56,[q7t,q9t,q3U,q0w,qEt,q7G,q8a,q1J,q1K,qGs,q82])])),
(b0o,(0x20400000000810000000000408100000000000001000400000000000004000000008002000000204080,[(24,[q2u,q0X]),(16,[q5D,qGt,q8h,q8e,qGp,q58]),(48,[q1B,q0g,q8r,q2L,q0N]),(32,[qJd,qEr,q3F,qC4,q89]),(40,[qDf,qJe,q3E,q93,qJi,qJg,qJh,q9c,qEs,qD1]),(56,[q8c,q2X,qBv,qEt,q8d,q1f,qAk,q1C,q0f,q2a,q0Q,q19])])),
(b0p,(m1l,[(24,[q2u,q0X]),(32,[qEr,qC4,q0a,q1Z]),(40,[q95,qEs,q0b,q1e,q0m]),(48,[q3g,q0l,q1B,q1L,q8r]),(16,[q5D,q8h,q8e,qGp,q58]),(56,[q8c,q9u,q3f,q0x,qEt,q8d,q8b,q1C,q1D,qGs,q8L])])),
(0x3ffbf1fbf7effe7b74fdfbf7ee9ff87efdfbf7efdffdf9edd3f7efdffb75e5fbf7fedd79f0fdfbf75e7c3f,(m1m,[(24,[q0Z]),(48,[q2K,q0N,q0M,q17,qC6]),(32,[qEr,qC4]),(40,[qEu,qJj,q4T]),(16,[q9f,qAx,qC5]),(56,[q7g,q0x,q9p,q0R,qAk,q2H,q1J,q0f,q2Z,q18])])),
(0x3ffbf1fbf7effefb74fdfbf7eebc3f7efdfbf7efdffdf9edd3f7efdffb75e5fbf7fedd79f0fdfbf75e7c3f,(0x400000000810000000000408000000000000001000008000000000204000000408000000000204080,[(24,[q0Z]),(16,[qC5]),(40,[q4S,qEl]),(32,[qEr,qC4]),(48,[q0N,q17,q2M]),(56,[qGs,q0w,qBv,q8Q,qAk,q84,q1J,q1K])])),
(0x3ff8e9fbf7effefb7efdfbf7ff1d787efdfbf7efdffdf9edd3f7efdffb75e5fbf7fedd79f0fdfbf75e7c3f,(m1m,[(24,[q0c]),(48,[q2L,q0M,q0N,q16,qC6]),(32,[qEr,qC4]),(40,[qEu,qJk,q4T]),(16,[q9g,qC5,qAw]),(56,[q7N,q0w,q9p,q0Q,qAj,q2H,q1C,q0f,q2a,q19])])),
(0x3ffae9fbf7effefbf0fdfbf7ff1d3f7efdfbf7efdffdf9edd3f7efdffb75e5fbf7fedd79f0fdfbf75e7c3f,(0x20400000000010200000000400000000000000001000008000000000204000000408000000000204080,[(24,[q0c]),(16,[qC5]),(40,[q4Q,qEk]),(32,[qEr,qC4]),(48,[q0M,q16,q2A]),(56,[qGs,q0x,qBX,q8O,qAj,q83,q1C,q1D])])),
(0x3ffbf1fbf7effe7b74fdfbf7ee9ff87efdfbf7efdffd7fedd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f,(m1n,[(56,[q2Z,q0Q,q0R,q19,qC7]),(24,[q1u,q0I]),(16,[q5D,qBH]),(32,[q9Y,qD2,qEs]),(40,[q88,qEu,qJj,q4T]),(48,[q7f,q0l,q9m,q0M,q1I,q0g,qCS,q2F,q16,q2K])])),
(0x3ffbf1fbf7effefb74fdfbf7eebc3f7efdfbf7efdffd7fedd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f,(0x400000000810000000000408000000000000001000408000000000204000000008002000000204000,[(32,[qEs]),(24,[q1u,q0I]),(16,[q5D,qBH]),(56,[q0Q,q19,q2N]),(40,[q1X,q4S,qEl]),(48,[qGo,q0k,qEd,q4O,q1I,q1O,qCS,q68])])),
(0x3ff8e9fbf7effefb7efdfbf7ff1d787efdfbf7efdffd7fedd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f,(m1n,[(56,[q2a,q0R,q0Q,q18,qC7]),(24,[q1m,q0J]),(16,[q5D,qBH]),(32,[q9c,qEs,qD1]),(40,[q89,qEu,qJk,q4T]),(48,[q7M,q0k,q9m,q0N,q1B,q0g,qCT,q2F,q17,q2L])])),
(0x3ffae9fbf7effefbf0fdfbf7ff1d3f7efdfbf7efdffd7fedd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f,(0x20400000000010200000000400000000000000001000408000000000204000000008002000000204000,[(32,[qEs]),(24,[q1m,q0J]),(16,[q5D,qBH]),(56,[q0R,q18,q2E]),(40,[q1Z,q4Q,qEk]),(48,[qGo,q0l,qDx,q4N,q1B,q1L,qCT,q6b])])),
(0x3ffbedfbf7effe3ff2fdfbf7fedd787efdfbf7efdffdf8fdd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f,(m1o,[(56,[q0R,q18]),(40,[q2C,q0Q]),(24,[qC8,q8g,qEv]),(48,[q16,q4o,qAw,q2K,q0M]),(16,[qEw,q2v,q0t,q3w,q6q,qCd]),(32,[qDu,qEO,q7i,q6x,q2G,q04,q2L,q0N])])),
(0x3ff9edfbf7effebf74fdfbf7fefcf87efdfbf7efdffdf8fdd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f,(m1o,[(56,[q0Q,q19]),(40,[q2D,q0R]),(24,[qC8,q8h,qEx]),(48,[q17,qAx,q4p,q2L,q0N]),(16,[qEy,q2m,q0t,q6f,q4F,qCe]),(32,[qDt,qEO,q7j,q6y,q2G,q06,q2K,q0M])])),
(0x3ffbf1fbf7effe3af2fdfbf7fedff87efdfbf7efdffdf8fdd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f,(0x20400000000810200000000400100000000000001000008000000000200000000008002000000204080,[(56,[q0R,q18]),(24,[q8g,q59,q07]),(48,[q16,q4o,q2K,q0M]),(40,[qDg,qNx,q3F,q92]),(16,[q7p,q1A,q2s,q0m]),(32,[q3E,qJX,qN6,qEO,qMG,q88,q2G,q04])])),
(0x3ffbf1fbf7effebaf2fdfbf7fefc3f7efdfbf7efdffdf8fdd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f,(m1p,[(56,[q1v]),(40,[q05,q1c]),(24,[q8g,q59,q07]),(16,[q7p,q1A,q2s,q0m]),(48,[q2p,q1q,q1o,q7S,q81,q4o]),(32,[qNu,qG8,q7l,q7o,q3y,q1X])])),
(0x3ff9edfbf7effeba7efdfbf7ff3cf87efdfbf7efdffdf8fdd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f,(0x20400000000810000000000408100000000000001000008000000000200000000008002000000204080,[(56,[q0Q,q19]),(24,[q8h,q58,q05]),(48,[q17,q4p,q2L,q0N]),(40,[qDg,qNx,q3F,q93]),(16,[q7p,q1A,q2s,q0o]),(32,[q3E,qJb,qN7,qEO,qMH,q89,q2G,q06])])),
(0x3ffbedfbf7effebaf0fdfbf7ff3cbf7efdfbf7efdffdf8fdd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f,(m1p,[(56,[q26]),(40,[q07,q1e]),(24,[q8h,q58,q05]),(16,[q7p,q1A,q2s,q0o]),(48,[q3H,q25,q1x,q7S,q8K,q4p]),(32,[qNw,qG9,q85,q87,q3x,q1Z])])),
(0x3ffbedfbf7effe3ff2fdfbf7fedd787efdfbf7efdffdf9edd3f7effe3f75e5fbf7fedd3ff0fdfbf75e7c3f,(m0O,[(56,[q0S,q0R,q18]),(48,[q0T,q16,q0M]),(40,[q72,q5W,q2C,q0Q]),(32,[q6r,q4g,q29,q0N]),(16,[q2v,q0t,q3w,q6q,qCd]),(24,[q9O,q4x,q12,q1s,q5j,qCf])])),
(0x3ff9edfbf7effebf74fdfbf7fefcf87efdfbf7efdffdf9edd3f7effe3f75e5fbf7fedd3ff0fdfbf75e7c3f,(m0O,[(56,[q0S,q0Q,q19]),(48,[q0T,q17,q0N]),(40,[q73,q5C,q2D,q0R]),(32,[q6s,q4h,q2B,q0M]),(16,[q2m,q0t,q6f,q4F,qCe]),(24,[q9O,q4y,q12,q5U,q1y,qCg])])),
(0x3ffbf1fbf7effebaf2fdfbf7fefc3f7efdfbf7efdffdf9edd3f7effe3f75e5fbf7fedd3ff0fdfbf75e7c3f,(m0U,[(56,[q6L,q0S,q40,q1v]),(48,[q2p,q0T,q3j,q1o]),(40,[q70,q3k,q05,q1c]),(32,[q7h,q28,q04,q1X]),(24,[q2t,q22,q07,q0p]),(16,[q1A,q2s,q06,q0m])])),
(0x3ffbedfbf7effe3ff2fdfbf7fedd787efdfbf7efdffdf9edd3f7effe7b75e5fbf7efdd79f0fdfbf75e7c3f,(m1q,[(48,[q16,q0M]),(32,[q29,q0N]),(16,[qC8,q8g,qEv]),(40,[qEM,q2h,q2a,q0Q,q05]),(56,[q9B,q18,q4q,qD1,q2Z,q0R]),(24,[q9O,q4x,q12,q1s,q5j,qCf])])),
(0x3ff9edfbf7effebf74fdfbf7fefcf87efdfbf7efdffdf9edd3f7effe7b75e5fbf7efdd79f0fdfbf75e7c3f,(m1q,[(48,[q17,q0N]),(32,[q2B,q0M]),(16,[qC8,q8h,qEx]),(40,[qEL,q2h,q2Z,q0R,q07]),(56,[q99,q19,qD2,q4r,q2a,q0Q]),(24,[q9O,q4y,q12,q5U,q1y,qCg])])),
(0x3ffbf1fbf7effe3af2fdfbf7fedff87efdfbf7efdffdf9edd3f7effe7b75e5fbf7efdd79f0fdfbf75e7c3f,(0x20400000000810200000000400100000000000001000008000000000204000000008002000000200080,[(48,[q16,q0M]),(32,[qJe,q3E,q88]),(24,[q2t,q22,q0p]),(16,[q8g,q59,q06]),(56,[q9B,q18,q4q,q2Z,q0R]),(40,[qJd,q3F,qMI,q92,q2h,q05])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3103 : List Nat := []
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3103 : verify sample3103 cert3103 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3104 : List Batch := [
(0x3ffbf1fbf7effebaf2fdfbf7fefc3f7efdfbf7efdffdf9edd3f7effe7b75e5fbf7efdd79f0fdfbf75e7c3f,(m1r,[(48,[q1o]),(32,[q04,q1X]),(40,[q96,q4a,q1c]),(24,[q2t,q22,q0p]),(16,[q8g,q59,q06]),(56,[q2J,q1v,q9P,q82,q4q])])),
(0x3ff9edfbf7effeba7efdfbf7ff3cf87efdfbf7efdffdf9edd3f7effe7b75e5fbf7efdd79f0fdfbf75e7c3f,(0x20400000000810000000000408100000000000001000008000000000204000000008002000000200080,[(48,[q17,q0N]),(32,[qJe,q3E,q89]),(24,[q2t,q22,q0r]),(16,[q8h,q58,q04]),(56,[q99,q19,q4r,q2a,q0Q]),(40,[qJd,q3F,qMJ,q93,q2h,q07])])),
(0x3ffbedfbf7effebaf0fdfbf7ff3cbf7efdfbf7efdffdf9edd3f7effe7b75e5fbf7efdd79f0fdfbf75e7c3f,(m1r,[(48,[q1x]),(32,[q06,q1Z]),(40,[q9Q,q4Z,q1e]),(24,[q2t,q22,q0r]),(16,[q8h,q58,q04]),(56,[q2c,q26,q9P,q8L,q4r])])),
(0x3ffbedfbf7effe3ff2fdfbf7fedd787efdfbf7efdffd7fedd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f,(0x20400000000800000000000008100000000000001000008000000000204000000008000000000204080,[(32,[])])),
(0x3ff9edfbf7effebf74fdfbf7fefcf87efdfbf7efdffd7fedd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f,(0x20000000000800200000000400100000000000001000008000000000204000000008000000000204080,[(32,[])])),
(0x3ffbf1fbf7effe3af2fdfbf7fedff87efdfbf7efdffd7fedd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f,(m1s,[(32,[q4t,q07]),(16,[q04,q06]),(56,[q7g,q26,qEz,q0R,q2Z,q18]),(24,[q7h,q1m,q28]),(48,[q7C,q16,q0N,q0M,q2L,q0u]),(40,[qF0,qEu,qJj,q4T])])),
(0x3ffbf1fbf7effebaf2fdfbf7fefc3f7efdfbf7efdffd7fedd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f,(0x400000000810000000000408000000000000001000008000000000204000000008000000000204080,[(40,[q4S,qEl]),(16,[q06]),(32,[q4t,q07]),(24,[q7h,q28]),(56,[q9P,q1v,q99,q9L]),(48,[q7C,q0N,q2L,q1g])])),
(0x3ff9edfbf7effeba7efdfbf7ff3cf87efdfbf7efdffd7fedd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f,(m1s,[(32,[q4s,q05]),(16,[q06,q04]),(56,[q7N,q1v,qEz,q0Q,q2a,q19]),(24,[q7h,q28,q1u]),(48,[q7D,q17,q0M,q0N,q2K,q0u]),(40,[qF0,qEu,qJk,q4T])])),
(0x3ffbedfbf7effebaf0fdfbf7ff3cbf7efdfbf7efdffd7fedd3f7effe7b75e5fbf7fedd79f0fdfbf75e7c3f,(0x20400000000010200000000400000000000000001000008000000000204000000008000000000204080,[(40,[q4Q,qEk]),(16,[q04]),(32,[q4s,q05]),(24,[q7h,q28]),(56,[q9P,q26,q9B,q9K]),(48,[q7D,q0M,q2K,q1p])])),
(0x3ffbedfbf7effe3ff2fdfbf7fedd787efdfbf7efdffdf9edd3f7efdffb75e5fbf7fedd79f0fdfbf75e7c3f,(0x20400000000800000000000008100000000000001000008000000000204000000008002000000204000,[(16,[])])),
(0x3ff9edfbf7effebf74fdfbf7fefcf87efdfbf7efdffdf9edd3f7efdffb75e5fbf7fedd79f0fdfbf75e7c3f,(0x20000000000800200000000400100000000000001000008000000000204000000008002000000204000,[(16,[])])),
(0x3ffbf1fbf7effe3af2fdfbf7fedff87efdfbf7efdffdf9edd3f7efdffb75e5fbf7fedd79f0fdfbf75e7c3f,(m1t,[(32,[q05,q07]),(16,[qAw,q06]),(48,[q7f,q1x,qJl,q0M,q16,q2K]),(24,[q5p,q70,q7p,q3k]),(56,[q0Q,q0R,q18,q2a,q0v]),(40,[qF0,q88,qEu,qJj,q4T])])),
(0x3ffbf1fbf7effebaf2fdfbf7fefc3f7efdfbf7efdffdf9edd3f7efdffb75e5fbf7fedd79f0fdfbf75e7c3f,(0x400000000810000000000408000000000000001000008000000000204000000008002000000204000,[(32,[q07]),(16,[qAw,q06]),(56,[q0Q,q2a,q2R]),(40,[q1X,q4S,qEl]),(24,[q70,q7p,q3k]),(48,[q2p,q7S,q1o,qAu,q7Q])])),
(0x3ff9edfbf7effeba7efdfbf7ff3cf87efdfbf7efdffdf9edd3f7efdffb75e5fbf7fedd79f0fdfbf75e7c3f,(m1t,[(32,[q07,q05]),(16,[qAx,q04]),(48,[q7M,q1o,qJl,q0N,q17,q2L]),(24,[q70,q6g,q7p,q3k]),(56,[q0R,q0Q,q19,q2Z,q0v]),(40,[qF0,q89,qEu,qJk,q4T])])),
(0x3ffbedfbf7effebaf0fdfbf7ff3cbf7efdfbf7efdffdf9edd3f7efdffb75e5fbf7fedd79f0fdfbf75e7c3f,(0x20400000000010200000000400000000000000001000008000000000204000000008002000000204000,[(32,[q05]),(16,[qAx,q04]),(56,[q0R,q2Z,q2n]),(40,[q1Z,q4Q,qEk]),(24,[q70,q7p,q3k]),(48,[q3H,q7S,q1x,qAv,q7P])])),
(0x3ffbf1fbf7effe7bf2fdfbf7ee9ff87efdfbf7efdffd7fedd3f7efdffc75e5fbf7fedd3ff0fdfbf75e7c3f,(0x20400000000810200000000400100000000000001000408000000010204000000408002000000204080,[(56,[q2Z,q0R,q18]),(48,[q16,q2K,q0M]),(40,[q92,qNy,q0c]),(32,[q88,qNz,q0J]),(24,[q0b,qO0,q87,q0p]),(16,[q9Q,qO1,q0a,q0m])])),
(0x7d7fedfbf7efdffc74fdfbf7eebcf87efdfbf7efdffd7fedd3f7efdffc75e5fbf7fedd3ff0fdfbf75e7c3f,(m02,[(56,[q4C,q0A,q00,q0E]),(48,[q3u,q0D,q0B,q01]),(40,[q0Z,q6h,q1W,q1H]),(32,[q1V,q0I,q6i,q1G]),(24,[q5o,q9v,q4v,q94,qBB,q7o]),(16,[q95,q9w,qBC,q96,q4w,q5n])])),
(0x3ff8e9fbf7effefb7efdfbf7ff3cf87efdfbf7efdffd7fedd3f7efdffc75e5fbf7fedd3ff0fdfbf75e7c3f,(0x20400000000810000000000408100000000000001000408000000010204000000408002000000204080,[(56,[q2a,q0Q,q19]),(48,[q17,q2L,q0N]),(40,[q93,qNy,q0Z]),(32,[q89,qNz,q0I]),(24,[q0X,qO0,q7o,q0r]),(16,[q96,qO1,q0W,q0o])])),
(b0m,(0x20000000000800200000000400100000000000000000408000000000004000000408000000000204080,[(24,[q0Z,q3u]),(32,[q6K,q8r]),(16,[q5D,qEq,qGr]),(56,[qBp,q1J,q0f,qE4]),(40,[qO2,q3F,q88,q0N,q17,qC6]),(48,[qRT,q3E,q9m,q92,qJg,qJf,qJh,qCS,q2F])])),
(b0n,(m1u,[(24,[q0Z,q3j,q3u]),(32,[q6K,q8r]),(16,[q5D,qEq,q81]),(56,[q3U,q0w,q3A,q1J,q1K,q4d]),(40,[q2U,qI5,q0W,q0N,q1X,q17,q2M]),(48,[qEd,q4O,q2f,qI6,q1c,q9N,qCS,q68,q0X,q0o])])),
(b0o,(0x20400000000800000000000008100000000000000000408000000000004000000408000000000204080,[(24,[q0c,q41]),(32,[q6K,q8r]),(16,[q5D,qEq,qGt]),(56,[qBo,q1C,q0f,qE5]),(40,[qO2,q3F,q89,q0M,q16,qC6]),(48,[qRU,q3E,q9m,q93,qJg,qJi,qJh,qCT,q2F])])),
(b0p,(m1u,[(24,[q0c,q3t,q41]),(32,[q6K,q8r]),(16,[q5D,qEq,q8K]),(56,[q3f,q0x,q3A,q1C,q1D,q4d]),(40,[q35,qI7,q0a,q0M,q1Z,q16,q2A]),(48,[qDx,q4N,q3I,qI8,q1e,q95,qCT,q6b,q0b,q0m])])),
(b0w,(m1v,[(32,[])])),
(b0x,(m1w,[(32,[])])),
(b0y,(m1v,[(32,[q07]),(16,[q4o,q06]),(24,[qF1,q7p,q0T]),(56,[qAi,qE4]),(48,[qDg,qRV,q3F,qJl,q92,qMI,q2h]),(40,[q7C,qJm,q3E,q88,q0N,q2L,q0u])])),
(b0z,(m1x,[(32,[q07]),(16,[q81,q4o,q06]),(24,[qF1,q7p,q0T,q3j]),(48,[qAu,q7Q,q2f,qI6,q1c,q96,q4a]),(40,[q7C,q2U,qI5,q0N,q1X,q2L,q1g]),(56,[q0t,q2J,q1v,q2b,q4d])])),
(b10,(m1w,[(32,[q05]),(16,[q4p,q04]),(24,[qF1,q7p,q0T]),(56,[qAh,qE5]),(48,[qDg,qRW,q3F,qJl,q93,qMJ,q2h]),(40,[q7D,qJm,q3E,q89,q0M,q2K,q0u])])),
(b11,(m1x,[(32,[q05]),(16,[q8K,q4p,q04]),(24,[qF1,q7p,q0T,q3t]),(48,[qAv,q7P,q3I,qI8,q1e,q9Q,q4Z]),(40,[q7D,q35,qI7,q0M,q1Z,q2K,q1p]),(56,[q0t,q2c,q26,q2b,q4d])])),
(b0m,(0x20000000000800200000000400100000000000000000408000000000204000000400002000000204000,[(24,[q4C,q0I]),(16,[q5D,q8p]),(32,[q6K,qEt,qGm]),(56,[qBp,q0M,q1I,q0g,qE4]),(48,[q3E,q92,q0Q,q19,qC7]),(40,[q3F,q9p,q88,qJZ,qJY,qJa,qAk,q2H])])),
(b0n,(m1y,[(24,[q40,q4C,q0I]),(16,[q5D,q8p]),(32,[q6K,qEt,q82]),(56,[q0k,q3A,q1I,q1O,q4d]),(48,[q2f,qI6,q0X,q0Q,q1c,q19,q2N]),(40,[qBv,q8Q,q2U,qI5,q1X,q9M,q0r,qAk,q84,q0W])])),
(b0o,(0x20400000000800000000000008100000000000000000408000000000204000000400002000000204000,[(24,[q4M,q0J]),(16,[q5D,q8p]),(32,[q6K,qEt,qGq]),(56,[qBo,q0N,q1B,q0g,qE5]),(48,[q3E,q93,q0R,q18,qC7]),(40,[q3F,q9p,q89,qJZ,qJc,qJa,qAj,q2H])])),
(b0p,(m1y,[(24,[q4B,q4M,q0J]),(16,[q5D,q8p]),(32,[q6K,qEt,q8L]),(56,[q0l,q3A,q1B,q1L,q4d]),(48,[q3I,qI8,q0b,q0R,q1e,q18,q2E]),(40,[qBX,q8O,q35,qI7,q1Z,q94,q0p,qAj,q83,q0a])])),
(b0w,(m1z,[(16,[])])),
(b0x,(m20,[(16,[])])),
(b0y,(m1z,[(16,[q06]),(32,[q4q,q07]),(24,[qF1,q0S,q7p]),(40,[q3E,qEz,q88,qMG,q2G]),(56,[qAi,q0M,qE4]),(48,[qDg,q3F,q92,q0Q,q2a,q0v])])),
(b0z,(m21,[(16,[q06]),(32,[q82,q4q,q07]),(24,[qF1,q6L,q0S,q40,q7p]),(40,[q99,q9L,q2U,qI5,q1X,q7o,q3y]),(48,[q2f,qI6,q0Q,q1c,q2a,q2R]),(56,[q2p,q0t,q1o,q2b,q4d])])),
(b10,(m20,[(16,[q04]),(32,[q4r,q05]),(24,[qF1,q0S,q7p]),(40,[q3E,qEz,q89,qMH,q2G]),(56,[qAh,q0N,qE5]),(48,[qDg,q3F,q93,q0R,q2Z,q0v])])),
(b11,(m21,[(16,[q04]),(32,[q8L,q4r,q05]),(24,[qF1,q5q,q0S,q4B,q7p]),(40,[q9B,q9K,q35,qI7,q1Z,q87,q3x]),(48,[q3I,qI8,q0R,q1e,q2Z,q2n]),(56,[q3H,q0t,q1x,q2b,q4d])])),
(0x3ffbf1fbf7effe3af2fdfbf7ee9ff87efdfbf7efdffdf9edd3f7effe7b75e5fbf7fedd797efdfbf75e5ff8,(0x20000000000800200000000400100000000000000000408000000010200000000408100000000200001,[(32,[qE0]),(16,[qE2]),(56,[qAi,qE4]),(24,[q0I,q0Z]),(48,[q3F,qAT,qF0,qMI,q2h]),(40,[qJm,q3E,qBI,qJn,qMG,q2G])])),
(0x3ffbf1fbf7effebaf2fdfbf7eebc3f7efdfbf7efdffdf9edd3f7effe7b75e5fbf7fedd797efdfbf75e5ff8,(m22,[(56,[q2b,q4d]),(24,[q0I,q0Z]),(32,[qO3,qGu,qE0]),(16,[qJo,qGv,qE2]),(48,[q8F,q3X,q96,q4a,q0W]),(40,[q8B,q3P,q7o,q0X,q3y])])),
(0x3ff8e9fbf7effeba7efdfbf7ff3cf87efdfbf7efdffdf9edd3f7effe7b75e5fbf7fedd797efdfbf75e5ff8,(0x20400000000800000000000008100000000000000000408000000010200000000408100000000200001,[(32,[qDz]),(16,[qE3]),(56,[qAh,qE5]),(24,[q0J,q0c]),(48,[q3F,qAT,qF0,qMJ,q2h]),(40,[qJm,q3E,qBI,qJn,qMH,q2G])])),
(0x3ffae9fbf7effebaf0fdfbf7ff3cbf7efdfbf7efdffdf9edd3f7effe7b75e5fbf7fedd797efdfbf75e5ff8,(m22,[(56,[q2b,q4d]),(24,[q0J,q0c]),(32,[qO4,qG5,qDz]),(16,[qJp,qG6,qE3]),(48,[q8l,q3Q,q9Q,q4Z,q0a]),(40,[q8k,q3B,q87,q0b,q3x])])),
(0x7df8e9fbf7effe7bf2fdfbf7fedd787efdfbf7efdffdf9edd3f7effe3f75e5fbf7effdf9f0fdfbff6ebc3f,v00),
(0x7df9edfbf7effe7b74fdfbf7eebcf87efdfbf7efdffdf9edd3f7effe3f75e5fbf7effdf9f0fdfbff6ebc3f,v00),
(0x3ffbf1fbf7effdbaf2fdfbf7eebcf87efdfbf7efdffdf9edd3f7effe3f75e5fbf7effdf9f0fdfbff6ebc3f,(0x20400000000800200000000400000000000000001000008000000800200000000008002000000004080,[(40,[qGw,q92]),(56,[q8i,q2Z,q2E,q8M]),(32,[q56,qO5,q1q,q1o,q3T]),(24,[q4O,q0d]),(48,[q59,q16,q2e,q4o,q2K,q0M]),(16,[q7A,qCf,qBz,q4Q,qO6])])),
(0x3ff6e9fbf7effebaf2fdfbf7ff3cf87efdfbf7efdffdf9edd3f7effe3f75e5fbf7effdf9f0fdfbff6ebc3f,(0x20400000000800000000000408000000000000001000008000000800200000000008002000000004080,[(40,[qGx,q93]),(56,[q8i,q2a,q2N,q8M]),(32,[q56,qO7,q25,q1x,q4Y]),(24,[q4N,q0Y]),(48,[q58,q17,q2g,q4p,q2L,q0N]),(16,[q7A,qCg,qBz,q4S,qO8])])),
(b12,v00),
(b13,v00),
(b14,v00),
(b15,v00),
(b12,v00),
(b13,v00),
(b14,v00),
(b15,v00),
(0x7df8e9fbf7effe7bf2fdfbf7fedd787efdfbf7efdfbffbedd3f7effefc7fe5fbf7fedd79f0fdfbf75e7c3f,v00),
(0x7df9edfbf7effe7b74fdfbf7eebcf87efdfbf7efdfbffbedd3f7effefc7fe5fbf7fedd79f0fdfbf75e7c3f,v00),
(0x3ffbf1fbf7effdbaf2fdfbf7eebcf87efdfbf7efdfbffbedd3f7effefc7fe5fbf7fedd79f0fdfbf75e7c3f,v00),
(0x3ff6e9fbf7effebaf2fdfbf7ff3cf87efdfbf7efdfbffbedd3f7effefc7fe5fbf7fedd79f0fdfbf75e7c3f,v00),
(0x7df8e9fbf7effe7bf2fdfbf7fedd787efdfbf7efdfbffbedd3f7effefc75e5fbf7fedff9f0fdfbf75e7c3f,v00),
(0x7df9edfbf7effe7b74fdfbf7eebcf87efdfbf7efdfbffbedd3f7effefc75e5fbf7fedff9f0fdfbf75e7c3f,v00),
(0x3ffbf1fbf7effdbaf2fdfbf7eebcf87efdfbf7efdfbffbedd3f7effefc75e5fbf7fedff9f0fdfbf75e7c3f,v00),
(0x3ff6e9fbf7effebaf2fdfbf7ff3cf87efdfbf7efdfbffbedd3f7effefc75e5fbf7fedff9f0fdfbf75e7c3f,v00),
(0x7df8e9fbf7effe7bf2fdfbf7fedd787efdfbf7efdfbffbedd3f7effefc75e5fbf7fedd79f0fdfbf74ffc3f,v00),
(0x7df9edfbf7effe7b74fdfbf7eebcf87efdfbf7efdfbffbedd3f7effefc75e5fbf7fedd79f0fdfbf74ffc3f,v00),
(0x3ffbf1fbf7effdbaf2fdfbf7eebcf87efdfbf7efdfbffbedd3f7effefc75e5fbf7fedd79f0fdfbf74ffc3f,v00),
(0x3ff6e9fbf7effebaf2fdfbf7ff3cf87efdfbf7efdfbffbedd3f7effefc75e5fbf7fedd79f0fdfbf74ffc3f,v00),
(0x7df8e9fbf7effe7bf2fdfbf7fedd787efdfbf7efdfbffbf1d3f7effefc75e5fbf7fedd79f0fdfbf74ffc3f,v00),
(0x7df9edfbf7effe7b74fdfbf7eebcf87efdfbf7efdfbffbf1d3f7effefc75e5fbf7fedd79f0fdfbf74ffc3f,v00),
(0x3ffbf1fbf7effdbaf2fdfbf7eebcf87efdfbf7efdfbffbf1d3f7effefc75e5fbf7fedd79f0fdfbf74ffc3f,v00),
(0x3ff6e9fbf7effebaf2fdfbf7ff3cf87efdfbf7efdfbffbf1d3f7effefc75e5fbf7fedd79f0fdfbf74ffc3f,v00),
(0x7df8e9fbf7effe7bf2fdfbf7fedd787efdfbf7efdffdf8ffdbf7effe3ff6e9fbf7fedd79f0fdfbf75e7c3f,v00),
(0x7df9edfbf7effe7b74fdfbf7eebcf87efdfbf7efdffdf8ffdbf7effe3ff6e9fbf7fedd79f0fdfbf75e7c3f,v00),
(0x3ffbf1fbf7effdbaf2fdfbf7eebcf87efdfbf7efdffdf8ffdbf7effe3ff6e9fbf7fedd79f0fdfbf75e7c3f,(0x20400000000800200000000400000000000000001020000000000000204000000008002000000200080,[(40,[q8Q,q0h]),(56,[q8i,q2K,q8P,q2A]),(32,[q56,q3T,qO9,q2J,q1v]),(24,[qGy,q88]),(48,[q59,q8D,q9B,q18,q2y,q4q,q2Z,q0R]),(16,[q79,qCd,qBz,q4Q,qO6])])),
(0x3ff6e9fbf7effebaf2fdfbf7ff3cf87efdfbf7efdffdf8ffdbf7effe3ff6e9fbf7fedd79f0fdfbf75e7c3f,(0x20400000000800000000000408000000000000001020000000000000204000000008002000000200080,[(40,[q8O,q0e]),(56,[q8i,q2L,q8P,q2M]),(32,[q56,q4Y,qOA,q2c,q26]),(24,[qGz,q89]),(48,[q58,q8C,q99,q19,q2z,q4r,q2a,q0Q]),(16,[q79,qCe,qBz,q4S,qO8])])),
(0x7df8e9fbf7effe7bf2fdfbf7fedd787efdfbf7efdfbffbedd3f7effefc74fdfbf7fedd79f0fdfbf75e7c3f,v00),
(0x7df9edfbf7effe7b74fdfbf7eebcf87efdfbf7efdfbffbedd3f7effefc74fdfbf7fedd79f0fdfbf75e7c3f,v00),
(0x3ffbf1fbf7effdbaf2fdfbf7eebcf87efdfbf7efdfbffbedd3f7effefc74fdfbf7fedd79f0fdfbf75e7c3f,v00),
(0x3ff6e9fbf7effebaf2fdfbf7ff3cf87efdfbf7efdfbffbedd3f7effefc74fdfbf7fedd79f0fdfbf75e7c3f,v00),
(0x7df8e9fbf7effe7bf2fdfbf7fedd787efdfbf7efdfbffbedd3f7effefc74fdfbf7ff1d79f0fdfbf75e7c3f,v00),
(0x7df9edfbf7effe7b74fdfbf7eebcf87efdfbf7efdfbffbedd3f7effefc74fdfbf7ff1d79f0fdfbf75e7c3f,v00),
(0x3ffbf1fbf7effdbaf2fdfbf7eebcf87efdfbf7efdfbffbedd3f7effefc74fdfbf7ff1d79f0fdfbf75e7c3f,v00),
(0x3ff6e9fbf7effebaf2fdfbf7ff3cf87efdfbf7efdfbffbedd3f7effefc74fdfbf7ff1d79f0fdfbf75e7c3f,v00),
(0x7d7fedfbf7effe3a7efdfbf7eebcf87efdfbf7efdfbffbf1d3f7effefcf7e5fbf7ff1d79f0fdfbff7e7c3f,v00),
(0x3ffbedfbf7effe3af0fdfbf7eebcbf7efdfbf7efdfbffbf1d3f7effefcf7e5fbf7ff1d79f0fdfbff7e7c3f,v00),
(0x7df8e9fbf7efdfbaf2fdfbf7fedff87efdfbf7efdfbffbf1d3f7effefcf7e5fbf7ff1d79f0fdfbff7e7c3f,v00),
(0x3ff8e9fbf7effebaf2fdfbf7fefc3f7efdfbf7efdfbffbf1d3f7effefcf7e5fbf7ff1d79f0fdfbff7e7c3f,v00),
(0x7df9edfbf7effdbaf2fdfbf7ee9ff87efdfbf7efdfbffbedd3f7effebf75e5fbf7ff3df9f0fdfbff6ebc3f,(0x20000000000010200000000400100000000000000020408000000800004000000400002000000004080,[(48,[q8o]),(40,[q1q,q2p]),(56,[qOB,q90,q5E,q4l,q3N,q2E]),(16,[q7T,q59,q10,q4o,qBp,q0M]),(32,[qCW,q67,q1Q]),(24,[q5s,q7A,q34,q0b,q0p,q1E,q0a])])),
(0x7df6e9fbf7effe3a7efdfbf7fefcf87efdfbf7efdfbffbedd3f7effebf75e5fbf7ff3df9f0fdfbff6ebc3f,(0x400000000810000000000008100000000000000020408000000800004000000400002000000004080,[(48,[q9H]),(40,[q25,q3H]),(56,[qOC,q91,q5F,q4l,q3L,q2N]),(16,[q7T,q58,q15,q4p,qBo,q0N]),(32,[qCW,q6a,q1Q]),(24,[q5t,q7A,q34,q0X,q0r,q1M,q0W])])),
(b16,(0x20000000000010200000000400100000000000000020008000000800000000000000102000000204080,[(48,[])])),
(b17,(0x400000000810000000000008100000000000000020008000000800000000000000102000000204080,[(48,[])])),
(0x7df9edfbf7efdfbaf2fdfbf7ee9ff87efdfbf7efdfbffbedd3f7effefc75e5fbf7ff3df9f0fdfbff6ebc3f,(m23,[(48,[q2f,q1H]),(40,[qER,q02]),(32,[qHa,qCW,q67,q1Q]),(56,[q5y,q3d,q4G,q2x,q3K,q5E]),(16,[q7j,q3w,q7A,q34,q0b,q16,q0p,q1E,q0a]),(24,[q51,qCb,q8f,q7T,q8l,q59,q7a,qC9,q07,q81,q4o])])),
(0x3ffae9fbf7effe7bf0fdfbf7eebcbf7efdfbf7efdfbffbedd3f7effefc75e5fbf7ff3df9f0fdfbff6ebc3f,(m0V,[(48,[q3I,q1e]),(40,[qFv,q0q]),(32,[qC0,qAN,q6a,q1w]),(56,[q5w,q3c,q6z,q7S,q8i,q4d]),(16,[q7i,q2s,qMK,qFy,q0X,q17,q0r,q1M,q0W]),(24,[qDG,qCc,q8e,qF2,q8F,q58,q7b,qCA,q05,q8K,q4p])])),
(0x3ff8e9fbf7effefbf2fdfbf7eebc3f7efdfbf7efdfbffbedd3f7effefc75e5fbf7ff3df9f0fdfbff6ebc3f,(m0V,[(48,[q2f,q1c]),(40,[qER,q0j]),(32,[qC0,qAO,q67,q20]),(56,[q5y,q3d,q6z,q7S,q8i,q4d]),(16,[q7j,q2s,qML,qFz,q0b,q16,q0p,q1E,q0a]),(24,[qDH,qCb,q8f,qF3,q8l,q59,q7a,qC9,q07,q81,q4o])])),
(0x7d7ee9fbf7effe3a7efdfbf7fefcf87efdfbf7efdfbffbedd3f7effefc75e5fbf7ff3df9f0fdfbff6ebc3f,(m24,[(48,[q3I,q1H]),(40,[qFv,q02]),(32,[qHb,qCW,q6a,q1Q]),(56,[q5w,q3c,q4H,q2d,q3J,q5F]),(16,[q7i,q4F,q7A,q34,q0X,q17,q0r,q1M,q0W]),(24,[q51,qCc,q8e,q7T,q8F,q58,q7b,qCA,q05,q8K,q4p])])),
(0x7df9edfbf7effdbaf2fdfbf7ee9ff87efdfbf7efdfbffbedd3f7effefc7fe5fbf7ff3df9f0fdfbff6ebc3f,(0x1020000000000010200000000400100000000000000000408000000800004000000400100000000004080,[(56,[q5E,q08]),(40,[q6m,q9f,qJq]),(16,[q7j,qAv,q16]),(48,[qBc,q7O,q0z,q0g,q8Z]),(32,[q5o,qRX,qD4,qBd,q5s]),(24,[q7a,q8S,q7T,q8l,q8q,q59,q4o])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3104 : List Nat := [0x1dc57000170782edf,0x1d509000144d5b71e,0x1123500014678000104d907cc,0x1d461000124adb71e,0x10997000125a8674f,0x10997000125a8674f,0x10997000125a8674f,0x10997000125a8674f,0x10997000125a8674f,0x10997000125a8674f,0x10997000125a8674f,0x10997000125a8674f,0x1a01b00016748000104d99762,0x1bba900016748000104d99640,0x16298000126242aeb,0x16298000126242aeb,0x16298000126242aeb,0x16298000126242aeb,0x16298000126242aeb,0x16298000126242aeb,0x16298000126242aeb,0x16298000126242aeb,0x141e000012b6426e3,0x141e000012b6426e3,0x12aea000126256299,0x12aea000126256299,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x12aea000126256299,0x12aea000126256299,0x141e000012b6426e3,0x141e000012b6426e3,0x16298000105540ecb,0x16298000105540ecb,0x16298000105540ecb,0x16298000105540ecb,0x146910001a01a000196bb04d8,0x146910001d7c80001962904d8,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x10eca00010a054679,0x12f9a00012ad56749,0x12f9a00012ad56749,0x12f9a00012ad56749,0x12f9a00012ad56749,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3104 : verify sample3104 cert3104 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def sample3105 : List Batch := [
(0x7df6e9fbf7effe3a7efdfbf7fefcf87efdfbf7efdfbffbedd3f7effefc7fe5fbf7ff3df9f0fdfbff6ebc3f,(0x1000400000000810000000000008100000000000000000408000000800004000000400100000000004080,[(56,[q5F,q08]),(40,[q6m,q9g,qJq]),(16,[q7i,qAu,q17]),(48,[qBe,q7O,q0z,q0g,q8Z]),(32,[q65,qRY,qD3,qBf,q5t]),(24,[q7b,q8s,q7T,q8F,q8R,q58,q4p])])),
(b16,(0x1020000000000010200000000400100000000000000020008000000800004000000400100000000204080,[(48,[q6C,q2H,qJr,q09]),(24,[q7T,q59,q7a,q4o]),(56,[q56,qDR,q42,q3d,q5E]),(32,[q5o,qER,qBd,q5s,q02]),(40,[qCW,q6m,qHa,q67,q9f,q1Q,qJq]),(16,[q78,q1q,q2p,q3w,q7j,q1D,q16])])),
(b17,(0x1000400000000810000000000008100000000000000020008000000800004000000400100000000204080,[(48,[q6c,q2H,qJr,q09]),(24,[q7T,q58,q7b,q4p]),(56,[q56,qDS,q42,q3c,q5F]),(32,[q65,qFv,qBf,q5t,q02]),(40,[qCW,q6m,qHb,q6a,q9g,q1Q,qJq]),(16,[q77,q25,q3H,q4F,q7i,q1K,q17])])),
(0x7df9edfbf7effdbaf2fdfbf7ee9ff87efdfbf7efdfbffbedd3f7effefc75e5fbf7ff1ff9f0fdfbff6ebc3f,(0x1020000000000010200000000400100000000000000020408000000800004000000400102000000204000,[(56,[q90,q5E]),(24,[q7T,q4o,q81,q59,q7a]),(48,[q6C,q2H,qJr,q09]),(16,[q8o,q6y,q78,q16]),(40,[qBc,q67,q0P,q7O,q0z,q0g,q8Z,q1Q]),(32,[q5o,q2f,q5s,qBd,q1H])])),
(0x7df6e9fbf7effe3a7efdfbf7fefcf87efdfbf7efdfbffbedd3f7effefc75e5fbf7ff1ff9f0fdfbff6ebc3f,(0x1000400000000810000000000008100000000000000020408000000800004000000400102000000204000,[(56,[q91,q5F]),(24,[q7T,q4p,q8K,q58,q7b]),(48,[q6c,q2H,qJr,q09]),(16,[q9H,q6x,q77,q17]),(40,[qBe,q6a,q0P,q7O,q0z,q0g,q8Z,q1Q]),(32,[q65,q3I,q5t,qBf,q1H])])),
(0x7df9edfbf7effdbaf2fdfbf7ee9ff87efdfbf7efdfbffbf3dbf7effebff6e9fbf7fedd79f0fdfbf75e7c3f,(0x20000000000010200000000400100000000000000020400000000800004000000400002000000204080,[(32,[q7l]),(48,[q6e,q1R]),(40,[q5L,q2J]),(56,[q8z,q5E,q4k,q3O,q2A]),(16,[q7T,q59,q0j,q4q,qAi,q0R]),(24,[q6A,q6b,q3R,q79,q0a,q1F,q0b,q0m])])),
(0x7df6e9fbf7effe3a7efdfbf7fefcf87efdfbf7efdfbffbf3dbf7effebff6e9fbf7fedd79f0fdfbf75e7c3f,(0x400000000810000000000008100000000000000020400000000800004000000400002000000204080,[(32,[q85]),(48,[q6p,q1R]),(40,[q5a,q2c]),(56,[q8y,q5F,q4k,q3M,q2M]),(16,[q7T,q58,q0q,q4r,qAh,q0Q]),(24,[q6B,q68,q3R,q79,q0W,q1N,q0X,q0o])])),
(b18,(0x20000000000010200000000400100000000000000020008000000800004000000000102000000200080,[(40,[])])),
(b19,(0x400000000810000000000008100000000000000020008000000800004000000000102000000200080,[(40,[])])),
(0x7df9edfbf7efdfbaf2fdfbf7ee9ff87efdfbf7efdfbffbf3dbf7effefcf6e9fbf7fedd79f0fdfbf75e7c3f,(m23,[(40,[qDv,q03]),(32,[q2U,q1G]),(48,[qHc,q6e,q1R]),(56,[q5z,q3b,q4G,q2x,q3K,q5E]),(16,[q6b,q1s,q3R,q79,q0a,q1F,q0b,q18,q0m]),(24,[q51,qCY,q8f,q7T,q8k,q59,q82,q4q,q7c,qCB,q06])])),
(0x3ffae9fbf7effe7bf0fdfbf7eebcbf7efdfbf7efdfbffbf3dbf7effefcf6e9fbf7fedd79f0fdfbf75e7c3f,(m0V,[(40,[qEP,q15]),(32,[q35,q1Z]),(48,[qC2,q6p,q21]),(56,[q5x,q3a,q6z,q7S,q8i,q4d]),(16,[q68,q22,qG0,qMM,q0W,q1N,q0X,q19,q0o]),(24,[qDG,qCX,q8e,qF2,q8B,q58,q8L,q4r,q7d,qCC,q04])])),
(0x3ff8e9fbf7effefbf2fdfbf7eebc3f7efdfbf7efdfbffbf3dbf7effefcf6e9fbf7fedd79f0fdfbf75e7c3f,(m0V,[(40,[qDv,q10]),(32,[q2U,q1X]),(48,[qC2,q6e,q27]),(56,[q5z,q3b,q6z,q7S,q8i,q4d]),(16,[q6b,q22,qG1,qMN,q0a,q1F,q0b,q18,q0m]),(24,[qDH,qCY,q8f,qF3,q8k,q59,q82,q4q,q7c,qCB,q06])])),
(0x7d7ee9fbf7effe3a7efdfbf7fefcf87efdfbf7efdfbffbf3dbf7effefcf6e9fbf7fedd79f0fdfbf75e7c3f,(m24,[(40,[qEP,q03]),(32,[q35,q1G]),(48,[qHd,q6p,q1R]),(56,[q5x,q3a,q4H,q2d,q3J,q5F]),(16,[q68,q1y,q3R,q79,q0W,q1N,q0X,q19,q0o]),(24,[q51,qCX,q8e,q7T,q8B,q58,q8L,q4r,q7d,qCC,q04])])),
(0x7df9edfbf7effdbaf2fdfbf7ee9ff87efdfbf7efdfbffbf3dbf7effefc7ee9fbf7fedd79f0fdfbf75e7c3f,(0x1020000000000010200000000400100000000000000020408000000800004000000400100000000204080,[(56,[q8z,q5E]),(24,[q7T,q4q,q82,q59,q7c]),(40,[q6E,q2F,qJs,q08]),(16,[q7l,q7Z,q7y,q18]),(48,[qBg,q6e,q0O,q11,q7O,q1R,q8Z,q0f]),(32,[q5n,q2U,q6A,qBh,q1G])])),
(0x7df6e9fbf7effe3a7efdfbf7fefcf87efdfbf7efdfbffbf3dbf7effefc7ee9fbf7fedd79f0fdfbf75e7c3f,(0x1000400000000810000000000008100000000000000020408000000800004000000400100000000204080,[(56,[q8y,q5F]),(24,[q7T,q4r,q8L,q58,q7d]),(40,[q6d,q2F,qJs,q08]),(16,[q85,q7Y,q7x,q19]),(48,[qBi,q6p,q0O,q11,q7O,q1R,q8Z,q0f]),(32,[q64,q35,q6B,qBj,q1G])])),
(b18,(0x1020000000000010200000000400100000000000000020408000000800004000000000102000000204000,[(40,[q6E,q2F,qJs,q08]),(24,[q7T,q59,q4q,q7c]),(56,[q56,qDT,q42,q3b,q5E]),(32,[q5n,qDv,qBh,q6A,q03]),(16,[q7y,q5L,q2J,q1s,q1L,q18]),(48,[qG7,q7n,qHc,q6e,q9Y,q1R,qJt])])),
(b19,(0x1000400000000810000000000008100000000000000020408000000800004000000000102000000204000,[(40,[q6d,q2F,qJs,q08]),(24,[q7T,q58,q4r,q7d]),(56,[q56,qDU,q42,q3a,q5F]),(32,[q64,qEP,qBj,q6B,q03]),(16,[q7x,q5a,q2c,q1y,q1O,q19]),(48,[qG7,q7n,qHd,q6p,q9c,q1R,qJt])])),
(0x7df9edfbf7effdbaf2fdfbf7ee9ff87efdfbf7efdfbffbf3dbf7effefcf6e9fbf7fedff9f0fdfbf75e7c3f,(0x1020000000000010200000000400100000000000000020400000000000004000000400102000000204000,[(56,[q5E,q09]),(16,[q9B,q18]),(48,[q7n,q9Y,qJt]),(40,[qBg,q11,q7O,q8Z,q0f]),(32,[qRZ,qD9,q5n,qBh,q6A]),(24,[q3g,q7c,q8R,q7T,q8k,q8s,q59,q4q])])),
(0x7df6e9fbf7effe3a7efdfbf7fefcf87efdfbf7efdfbffbf3dbf7effefcf6e9fbf7fedff9f0fdfbf75e7c3f,(0x1000400000000810000000000008100000000000000020400000000000004000000400102000000204000,[(56,[q5F,q09]),(16,[q99,q19]),(48,[q7n,q9c,qJt]),(40,[qBi,q11,q7O,q8Z,q0f]),(32,[qRa,qD7,q64,qBj,q6B]),(24,[q3h,q7d,q8q,q7T,q8B,q8S,q58,q4r])])),
(0x3ffbedfbf7effe3ff2fdfbf7eebcf87efdfbf7efdffdf9edd3f7effe7b75e5fbf7fedd797efdfbf75e5ff8,(m25,[(32,[])])),
(0x3ff8e9fbf7effebff2fdfbf7fefcf87efdfbf7efdffdf9edd3f7effe7b75e5fbf7fedd797efdfbf75e5ff8,(m26,[(32,[])])),
(0x3ffbf1fbf7effe7b74fdfbf7fe5ff87efdfbf7efdffdf9edd3f7effe7b75e5fbf7fedd797efdfbf75e5ff8,(m25,[(24,[])])),
(0x3ffbf1fbf7effefb74fdfbf7fe7c3f7efdfbf7efdffdf9edd3f7effe7b75e5fbf7fedd797efdfbf75e5ff8,(m27,[(24,[])])),
(0x3ff9e5fbf7effefb7efdfbf7ff1d787efdfbf7efdffdf9edd3f7effe7b75e5fbf7fedd797efdfbf75e5ff8,(m26,[(24,[])])),
(0x3ffbe5fbf7effefbf0fdfbf7ff1d3f7efdfbf7efdffdf9edd3f7effe7b75e5fbf7fedd797efdfbf75e5ff8,(m27,[(24,[])])),
(0x7df6e9fbf7effe3a7efdfbf7effcf87efdfbf7efdfbffbf3dbf7effefcf6e9fbf7fedd79f0fdfbf75e7c3f,(0x1000400000000810000000000008100000000000000020008000000000004000000400100000000200080,[(40,[])])),
(0x7df9e5fbf7effe3ff0fdfbf7fedd3f7efdfbf7efdfbffbf3dbf7effefcf6e9fbf7fedd79f0fdfbf75e7c3f,(0x1000400000000800200000000008000000000000000020008000000000004000000400100000000200080,[(40,[])])),
(0x7df9edfbf7effe3f74fdfbf7fe7c3f7efdfbf7efdfbffbf3dbf7effefcf6e9fbf7fedd79f0fdfbf75e7c3f,(0x1020000000000000200000000408000000000000000020008000000000004000000400100000000200080,[(40,[])])),
(0x7df8fdfbf7effdbaf2fdfbf7ee9ff87efdfbf7efdfbffbf3dbf7effefcf6e9fbf7fedd79f0fdfbf75e7c3f,(0x1020000000000010200000000400100000000000000020008000000000004000000400100000000200080,[(40,[])])),
(0x3ffbf1fbf7effdf9f0fdfbf7eebc3f7efdfbf7efdfbffbf3dbf7effefcf6e9fbf7fedd79f0fdfbf75e7c3f,(0x20400000000010200000000400000000000000000020008000000000004000000400100000000200080,[(56,[q0H]),(48,[q53,q8J]),(40,[qBJ,q2i]),(32,[qJL,q1w,qEk]),(24,[qDu,q0n,q58,q04,q1W]),(16,[qDw,q0o,q4k,q0W,q5T])])),
(0x3ff6e9fbf7effef9f0fdfbf7ff3c3f7efdfbf7efdfbffbf3dbf7effefcf6e9fbf7fedd79f0fdfbf75e7c3f,(0x400000000810000000000408000000000000000020008000000000004000000400100000000200080,[(56,[q0F]),(48,[q3m,q8I]),(40,[qBJ,q2i]),(32,[qJL,q20,qEl]),(24,[qDt,q0i,q59,q06,q1W]),(16,[qEQ,q0m,q4k,q0a,q5T])])),
(0x7df6e9fbf7effe3a7efdfbf7effcf87efdfbf7efdfbffbedd3f7effefc75e5fbf7ff3df9f0fdfbff6ebc3f,(0x1000400000000810000000000008100000000000000000408000000800000000000000102000000204000,[(56,[])])),
(0x7df9e5fbf7effe3ff0fdfbf7fedd3f7efdfbf7efdfbffbedd3f7effefc75e5fbf7ff3df9f0fdfbff6ebc3f,(0x1000400000000800200000000008000000000000000000408000000800000000000000102000000204000,[(56,[])])),
(0x7df9edfbf7effe3f74fdfbf7fe7c3f7efdfbf7efdfbffbedd3f7effefc75e5fbf7ff3df9f0fdfbff6ebc3f,(0x1020000000000000200000000408000000000000000000408000000800000000000000102000000204000,[(56,[])])),
(0x7df8fdfbf7effdbaf2fdfbf7ee9ff87efdfbf7efdfbffbedd3f7effefc75e5fbf7ff3df9f0fdfbff6ebc3f,(0x1020000000000010200000000400100000000000000000408000000800000000000000102000000204000,[(56,[])])),
(0x3ffbf1fbf7effdf9f0fdfbf7eebc3f7efdfbf7efdfbffbedd3f7effefc75e5fbf7ff3df9f0fdfbff6ebc3f,(0x20400000000010200000000400000000000000000000408000000800000000000000102000000204000,[(56,[q30]),(48,[q53,q8J]),(40,[q4N,q0G]),(32,[qJM,q3x,q1Z,qEk]),(24,[q57,qC5,q58,q05,q1V]),(16,[qG8,q7l,q0r,q4l,q0X,q5V])])),
(0x3ff6e9fbf7effef9f0fdfbf7ff3c3f7efdfbf7efdfbffbedd3f7effefc75e5fbf7ff3df9f0fdfbff6ebc3f,(0x400000000810000000000408000000000000000000408000000800000000000000102000000204000,[(56,[q30]),(48,[q3m,q8I]),(40,[q4O,q0C]),(32,[qJM,q3y,q1X,qEl]),(24,[q57,qC5,q59,q07,q1V]),(16,[qG9,q85,q0p,q4l,q0b,q5V])])),
(0x7d7ee9fbf7effe3af2fdfbf7fe7c3f7efdfbf7efdfbffbf1d3f7effefcf7e5fbf7ff3dba7efdfbff6ebcf8,(0x1000400000000810200000000408000000000000000020008000000800200000000408100000000200001,[(56,[q0F,q2R,q1M]),(16,[q1A,q9y,q4a,q0W]),(40,[qOD,qJu,qJv,qOE,qOF,qCh]),(24,[q8e,qAU,q8s,qJw,q05]),(32,[q4b,qOG,qOH,qRb,qJx,q7r,q6t,qCi,qRc,q06]),(48,[q1l,q4X,q1N,q3B,q7d,q3C,q0C,q1g])])),
(0x3ffae9fbf7effe3af0fdfbf7fe7c3f7efdfbf7efdfbffbf1d3f7effefcf7e5fbf7ff3dba7efdfbff6ebcf8,(m28,[(56,[q2P,q8m]),(16,[q1A,q9y,q4a,q0W]),(40,[qAV,q59,q07,q21]),(32,[qRd,q78,qA0,q97,q1w,q3x]),(24,[q8e,qAU,qJw,q05]),(48,[q5Q,q61,q7j,qEe,q6z,q3B,q7d,q3C,qCC,q2g])])),
(0x7df9e5fbf7efdfbaf0fdfbf7eebcbf7efdfbf7efdfbffbf1d3f7effefcf7e5fbf7ff3dba7efdfbff6ebcf8,(0x1020400000000010200000000408000000000000000020008000000800200000000408100000000200001,[(56,[q0H,q2n,q1E]),(16,[q1A,q9z,q4Z,q0a]),(40,[qOD,qJu,qJv,qOE,qOI,qCj]),(24,[q8f,qAV,q8S,qJw,q07]),(32,[q4b,qOG,qOH,qRe,qJy,q7r,q6t,qCk,qRf,q04]),(48,[q1l,q4X,q1F,q3P,q7c,q3D,q0G,q1p])])),
(0x3ff9e5fbf7effebaf0fdfbf7eebc3f7efdfbf7efdfbffbf1d3f7effefcf7e5fbf7ff3dba7efdfbff6ebcf8,(m28,[(56,[q2Q,q8m]),(16,[q1A,q9z,q4Z,q0a]),(40,[qAU,q58,q05,q27]),(32,[qRg,q77,q9Z,q98,q20,q3y]),(24,[q8f,qAV,qJw,q07]),(48,[q4I,q60,q7i,qDy,q6z,q3P,q7c,q3D,qCB,q2e])])),
(0x7d7ee9fbf7effe3af2fdfbf7fe7c3f7efdfbf7efdfbffbf3dbf7effefcf6e9fbf7ff3dbaf2fdfbf75e5ff8,(0x1000400000000810200000000408000000000000000020408000000800200000000008100000000200001,[(48,[q1N,q0C,q1g]),(24,[q2t,q98,q0X,q3y]),(32,[qJz,qOJ,qJv,qOF,qCi]),(16,[q8e,qAU,q04,q8q,qK0]),(40,[qOK,q5h,q9R,q6u,qCh,qRh,q07]),(56,[q1k,q1K,q5i,q1M,q3Q,q7b,q3Y,q0F,q2R])])),
(0x3ffae9fbf7effe3af0fdfbf7fe7c3f7efdfbf7efdfbffbf3dbf7effefcf6e9fbf7ff3dbaf2fdfbf75e5ff8,(m29,[(48,[q2k,q6z]),(24,[q2t,q98,q0X,q3y]),(40,[q9z,q21,q4Z]),(32,[qAV,q06,q59,q1w]),(16,[q8e,qAU,q04,qK0]),(56,[q8d,q8b,qCM,qI3,q8m,q3Q,q7b,q3Y,qCA,q2z])])),
(0x7df9e5fbf7efdfbaf0fdfbf7eebcbf7efdfbf7efdfbffbf3dbf7effefcf6e9fbf7ff3dbaf2fdfbf75e5ff8,(0x1020400000000010200000000408000000000000000020408000000800200000000008100000000200001,[(48,[q1F,q0G,q1p]),(24,[q2t,q97,q0b,q3x]),(32,[qJz,qOJ,qJv,qOI,qCk]),(16,[q8f,qAV,q06,q8R,qK0]),(40,[qOK,q5h,q9R,q6u,qCj,qRi,q05]),(56,[q1k,q1D,q5i,q1E,q3X,q7a,q3Z,q0H,q2n])])),
(0x3ff9e5fbf7effebaf0fdfbf7eebc3f7efdfbf7efdfbffbf3dbf7effefcf6e9fbf7ff3dbaf2fdfbf75e5ff8,(m29,[(48,[q2l,q6z]),(24,[q2t,q97,q0b,q3x]),(40,[q9y,q27,q4a]),(32,[qAU,q04,q58,q20]),(16,[q8f,qAV,q06,qK0]),(56,[q7G,q8a,qCL,qGb,q8m,q3X,q7a,q3Z,qC9,q2y])])),
(0x7c7ee9fbf7effdbaf2fdfbf7fe7c3f7efdfbf7efdfbffbf3dbf7effebff6e9fbf7ff3dbaf2fdfbff6ebcf8,(m14,[(40,[q5h,qJx,qMO]),(56,[q9S,q2R,q1D,q1M]),(32,[qDh,qEj,q4b,qMP]),(24,[q05,q0O,q6o,q48]),(16,[q04,q2u,q0P,q49]),(48,[qDa,q9T,q1g,q1L,q1N])])),
(0x3ff8e9fbf7effdbaf0fdfbf7fe7c3f7efdfbf7efdfbffbf3dbf7effebff6e9fbf7ff3dbaf2fdfbff6ebcf8,(m0P,[(32,[q0p,q0a]),(24,[q05,q0O]),(56,[q0x,q0e,q1D]),(48,[q0l,q0Y,q1L]),(40,[qA0,q0m,q0b]),(16,[q04,q2u,q0P])])),
(0x7cf7e5fbf7efdfbaf0fdfbf7eebcbf7efdfbf7efdfbffbf3dbf7effebff6e9fbf7ff3dbaf2fdfbff6ebcf8,(m15,[(40,[q5h,qJy,qMQ]),(56,[q9S,q2n,q1K,q1E]),(32,[qDh,qEj,q4b,qMR]),(24,[q07,q0O,q6n,q46]),(16,[q06,q2u,q0P,q47]),(48,[qDb,q9T,q1p,q1O,q1F])])),
(0x3ff7e5fbf7effe3af0fdfbf7eebc3f7efdfbf7efdfbffbf3dbf7effebff6e9fbf7ff3dbaf2fdfbff6ebcf8,(m0P,[(32,[q0r,q0W]),(24,[q07,q0O]),(56,[q0w,q0h,q1K]),(48,[q0k,q0d,q1O]),(40,[q9Z,q0o,q0X]),(16,[q06,q2u,q0P])]))
]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def cert3105 : List Nat := []
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3105 : verify sample3105 cert3105 = true := by decide +kernel
end DiffWalk.Pruned
namespace DiffWalk.Cat
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3100 : List Nat := [0xb841612126ee1056118ca9443aa4406e510e62b481716161ac029c585a888c1,0xb841612126ee1056118ca9443aa4406e510e62b48151e161ac0294785a888c1,0xb841508896ee1056488d29443aa4406e510e66b012944390ada05c585a888c1,0xb841508896ee1056488d29443aa4406e510e66b012944390ada054785a888c1,0xb841508896ee1056488d232616a4406cc98566b012326150ada05d116a888c1,0xb841508896ee1056488d232616a4406cc98566b012326150ada05511ea888c1,0xb841588894ee1058506ca9443aa6404e510ea906c1944398ad205c58586b00a,0xb841588894ee1058506ca9443aa6404e510ea906c1944398ad205478586b00a,0xb841588894ee1058506ca32616a6404cc985a906c1326158ad205d11686b00a,0xb841588894ee1058506ca32616a6404cc985a906c1326158ad205511e86b00a]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3101 : List Nat := [0xb5e1222094ed78442324ab4c5998c02ad3168886c191e36b4402a478dac8481,0xb9d1222094ee74442324ab943598c02ae50d8886c172636b44029c98dac8481,0xb9d1222094ee74442324ab8c5598c02ae3158886c194c7ab4402a531eac8481,0x76e1222094ddb8442324a52e3598c0294b8d8886c174c9ab44029d326ac8481,0x72e1622094dcb8542324ab543998c02ad50e8886c17253ab44029c94eac8481,0xb447a22094ed11e42324a32e5598c028cb958886c13257ab44028c95eac8481,0xb951222096ee54462324ab8c3624406ee30d62348191e36b4402a478dac8481,0xb951222096ee54462324ab8c3624406ee30d62348172636b44029c98dac8481,0xb951222096ee54462324ab8c3624406ee30d62348194c7ab44029c98dac8481,0xb951222096ee54462324ab8c3624406ee30d62348172636b4402a531eac8481,0xb9512121b2ae54462324ab8c3616804ee30d62348191e36b4402a478dac8481,0xb9512121b2ae54462324ab8c3616804ee30d62348172636b44029c98dac8481,0xb9512121b2ae54462324ab8c3616804ee30d62348194c7ab44029c98dac8481,0xb9512121b2ae54462324ab8c3616804ee30d62348172636b4402a531eac8481,0xb9512121b2ae54462324ab8c3616804ee30d62348194c7ab4402a531eac8481,0xb9512121b2ae54462324ab8c3616804ee30d62348174c9ab44029d326ac8481,0xb951222096ee5446488cab8c3624406ee30d41a8c191e36b4402a478dac8481,0xb951222096ee5446488cab8c3624406ee30d41a8c172636b44029c98dac8481,0xb951222096ee5446488cab8c3624406ee30d41a8c194c7ab44029c98dac8481,0xb951222096ee5446488cab8c3624406ee30d41a8c172636b4402a531eac8481,0xb951222096ee5446488cab8c3624406ee30d41a8c194c7ab4402a531eac8481,0xb951222096ee5446488cab8c3624406ee30d41a8c174c9ab44029d326ac8481,0xb951222096dd984ac8252b8c3624406ee30d663012b8c3508da05498dac8681,0xb951222096e5784ac8252b8c3624406ee30d663012b8c3508da065316ac8681,0x76612a2094dd98442b24ab8c3598804ee30d4226c1526359ac029498da886c1,0x95e12a2094e578442b24ab8c3598804ee30d4226c194c599ac02a5316a886c1,0x91e16a2094e478542b24ab4c3998804ed30e4226c1915399ac02a454ea886c1,0x7449aa2094dd12642b24a32e3598804ccb8d4226c1315999ac028c566a886c1,0xb9512121b2ae54462324a76612a2094ee30d85a013b8c3588d205498da886c1,0xb9512121b2ae54462324a95e12a2094ee30d85a013b8c3588d2065316a886c1,0xb951188c929d984ad024ab8c3626404ee30d8906c1b8c3588d205498dad900a,0xb951188c92a5784ad024ab8c3626404ee30d8906c1b8c3588d2065316ad900a,0xb951222096ee5446488ca766110ac92ae30d89101bb8c3506a305498d66b00a,0xb951222096ee5446488ca95e110ac92ae30d89101bb8c3506a306531666b00a,0xb8c1588894dc985a8825394c3aa6404e530e62b4817153a1ac029c54ea888c1,0xb843588894e511ea8825332636a6404cc98d62b4813157a1ac028c55ea888c1,0xb8c1588894d498562b24a94c3aa6404e530e62b48151d3a1ac029474ea888c1,0xb843588894e511662b24a32636a6404cc98d62b48131d5a1ac028c756a888c1,0x99512a2096e654462b24a98c36a4406e630d62b48151e361ac029478da888c1,0x99512a2096e654462b24a98c36a4406e630d62b48174c5a1ac029478da888c1,0x99512a2096e654462b24a98c36a4406e630d62b48151e361ac029d316a888c1,0x99512a2096e654462b24a98c36a4406e630d62b48174c5a1ac029d316a888c1,0x52616a2096d498562b24a94c3aa4406e530e62b48151d3a1ac029474ea888c1,0x9445aa2096e511662b24a32636a4406cc98d62b48131d5a1ac028c756a888c1,0xb8c15846329498562b24a94c3aa4406e530e62b48151d3a1ac029474ea888c1,0xb843584632a511662b24a32636a4406cc98d62b48131d5a1ac028c756a888c1,0xb8c1612126d498562b24a94c3aa4406e530e62b48151d3a1ac029474ea888c1,0xb843612126e511662b24a32636a4406cc98d62b48131d5a1ac028c756a888c1,0xb8c158463294985a8825b94c3aa4406e530e62b48151d3a1ac029474ea888c1,0xb843584632a5116a8825b32636a4406cc98d62b48131d5a1ac028c756a888c1,0xb8c1612126d4985a8825b94c3aa4406e530e62b48151d3a1ac029474ea888c1,0xb843612126e5116a8825b32636a4406cc98d62b48131d5a1ac028c756a888c1,0xb8c1588894ee3056118ca72616a2094e530e62b4817153a1ac029c54ea888c1,0xb843588894ee10d6118ca9447aa2094cc98d62b4813157a1ac028c55ea888c1,0xb8c158463294985a8825b526158ac92a530e62b48151d3a1ac029474ea888c1,0xb843584632a5116a8825b944598ac928c98d62b48131d5a1ac028c756a888c1,0xb8c1612126d4985a8825b526158ac92a530e62b48151d3a1ac029474ea888c1,0xb843612126e5116a8825b944598ac928c98d62b48131d5a1ac028c756a888c1,0xb8c1588894ee3056118ca526158ac92a530e62b48151d3a1ac029474ea888c1,0xb843588894ee10d6118ca944598ac928c98d62b48131d5a1ac028c756a888c1,0xb8c1612126ee3056118ca526158ac92a530e62b48151d3a1ac029474ea888c1,0xb843612126ee10d6118ca944598ac928c98d62b48131d5a1ac028c756a888c1,0xb8c1612126ee3056118ca52616a2096e530e62b48151d3a1ac029474ea888c1,0xb843612126ee10d6118ca9445aa2096cc98d62b48131d5a1ac028c756a888c1,0xb8c15066329c985a88253726150ac92a530ea990137153a1ac029c54ea888c1,0xb843506632a511ea88253944790ac928c98da990133157a1ac028c55ea888c1,0xb8c16121a4dc985a88253726150ac92a530ea990137153a1ac029c54ea888c1,0xb8436121a4e511ea88253944790ac928c98da990133157a1ac028c55ea888c1,0xb8c16121a4ee30562225372616a2094e530ea990137153a1ac029c54ea888c1,0xb8436121a4ee10d6222539447aa2094cc98da990133157a1ac028c55ea888c1]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3102 : List Nat := [0xb8c16121a4ee305622253526158ac92a530ea9901351d3a1ac029474ea888c1,0xb8436121a4ee10d622253944598ac928c98da9901331d5a1ac028c756a888c1,0xb8c16121a4ee3054198ca72616a2094dc98542b24a7153a1ac029c54ea888c1,0xb443a121a4ed10e4198ca72616a2094dc98542b24a7153a1ac029c54ea888c1,0xb8d12121a4ee3444198ca76612a2094dd98442b24a50d7a1ac029435ea888c1,0xb8c1612126ee30542225bb8c15066329c98542b24a7153a1ac029c54ea888c1,0xb443a12126ed10e42225bb4439066329c98542b24a7153a1ac029c54ea888c1,0xb8d1212126ee34442225bb8d1106632a578442b24a70d5a1ac029c356a888c1,0xb8d1212126ee34442225bb8d11066329d98442b24a50d7a1ac029435ea888c1,0xb843612126ee10d42225bb843506632a511e42b24a3157a1ac028c55ea888c1,0x32e1612126ccb8542225b32e1506632a511e42b24a3157a1ac028c55ea888c1,0xb8c16121a4ee305622253b8c15846329c985a882537153a1ac029c54ea888c1,0xb443a121a4ed10e622253b4439846329c985a882537153a1ac029c54ea888c1,0xb8d12121a4ee344622253b8d1184632a5784a8825370d5a1ac029c356a888c1,0xb8d12121a4ee344622253b8d11846329d984a8825350d7a1ac029435ea888c1,0xb8436121a4ee10d622253b843584632a511ea882533157a1ac028c55ea888c1,0x32e16121a4ccb8562225332e1584632a511ea882533157a1ac028c55ea888c1,0xb8c158463294985a8825b526158ac92a530ea9101b94c398ad205474ea888c1,0xb8c1612126d4985a8825b526158ac92a530ea9101b94c398ad205474ea888c1,0xb843612126e5116a8825b944598ac928c98da9101b326358ad204c756a888c1,0xb8c159223494985a8825b94c3aa4406e530e66b01294c390ada05474ea888c1,0xb843592234a5116a8825b32636a4406cc98d66b012326350ada04c756a888c1,0xb8c1508896d4985a8825b94c3aa4406e530e66b01294c390ada05474ea888c1,0xb843508896e5116a8825b32636a4406cc98d66b012326350ada04c756a888c1,0xb8c1508896ee3056488d294c3aa4406e530e66b01294c390ada05c54ea888c1,0xb8c1508896ee3056488d294c3aa4406e530e66b01294c390ada05474ea888c1,0xb843508896ee10d6488d232636a4406cc98d66b012326350ada04c756a888c1,0xb843508896ee10d6488d232636a4406cc98d66b012326350ada04c55ea888c1,0xb8c1508896ee3056488d252616a2096e530e66b01294c390ada05474ea888c1,0xb843508896ee10d6488d29445aa2096cc98d66b012326350ada04c756a888c1,0xb8c1508896ee3056488d252616a2096e530ea9101b94c390ada05474ea888c1,0xb843508896ee10d6488d29445aa2096cc98da9101b326350ada04c756a888c1,0xb8c1508896ee3056488d252616a2096e530ea9101b94c399ac049474ea888c1,0xb843508896ee10d6488d29445aa2096cc98da9101b326359ac048c756a888c1,0xb8c16141b29498562b24a94c3aa6404e530ea906c194c398ad205474e86b00a,0xb8436141b2a511662b24a32636a6404cc98da906c1326358ad204c75686b00a,0xb8c1588894d498562b24a94c3aa6404e530ea906c194c398ad205474e86b00a,0xb843588894e511662b24a32636a6404cc98da906c1326358ad204c75686b00a,0xb8c1588894ee3058506ca94c3aa6404e530ea906c194c398ad205c54e86b00a,0xb8c1588894ee3058506ca94c3aa6404e530ea906c194c398ad205474e86b00a,0xb843588894ee10d8506ca32636a6404cc98da906c1326358ad204c75686b00a,0xb843588894ee10d8506ca32636a6404cc98da906c1326358ad204c55e86b00a,0xb8c1588894ee3058506ca526158ac92a530ea906c194c398ad205474e86b00a,0xb843588894ee10d8506ca944598ac928c98da906c1326358ad204c75686b00a,0xb8c1588894ee3058506ca526158ac92a530ea9901394c398ad205474e86b00a,0xb843588894ee10d8506ca944598ac928c98da99013326358ad204c75686b00a,0xb8c1612126d4985a8825b526158ac92a530ea9101b94c398ad205474e86b00a,0xb8c1588894ee3058506ca526158ac92a530ea9901394c3aa41b05474e86b00a,0xb843588894ee10d8506ca944598ac928c98da9901332636a41b04c75686b00a,0xb843588894ee10d8506ca944598ac928c98da9901332636a41b04c98d62b481,0xb8c1588894ee3058506ca526158ac92a530ea9901394c3aa41b06530e62b481,0xb443988894ed10e8506ca916158ac92a434ea9901390d3aa41b06434e62b481,0x32e1588894ccb858506ca544998ac928c366a9901330d9aa41b04c36662b481,0xb843508896ee10d6488d29445aa2096cc98da9101b326359ac048c98d42b681,0xb8c1508896ee3056488d252616a2096e530ea9101b94c399ac04a530e42b681,0xb443908896ed10e6488d291616a2096e434ea9101b90d399ac04a434e42b681,0x32e1508896ccb856488d25449aa2096cc366a9101b30d999ac048c36642b681]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3103 : List Nat := [0xb9d3224404ee74c423481b945598c02ae5158886c172656b44029c995ac8481,0xb9d3224404ee74c423481b945598c02ae5158886c19547ab44029c995ac8481,0xb9d3224404ee74c423481b945598c02ae5158886c172656b4402a551eac8481,0xb9d3224404ee74c423481b945598c02ae5158886c19547ab4402a551eac8481,0x72e3624404dcb8d423481b545998c02ad5168886c17255ab44029c956ac8481,0xb4c7a24404ed31e42348152e5598c0294b958886c15257ab44029495eac8481,0xb661106894ed9844116cab545998c02ad5168886c191d5ab4402a4756ac8481,0x92e1506894e4b854116cab545998c02ad5168886c191d5ab4402a4756ac8481,0x96e1106894e5b844116ca52e5598c0294b958886c151d9ab440294766ac8481,0xb449906894ed1264116ca52e5598c0294b958886c151d9ab440294766ac8481,0xb661192124ed98441a253b545998c02ad5168886c191d5ab4402a4756ac8481,0x92e1592124e4b8541a253b545998c02ad5168886c191d5ab4402a4756ac8481,0x96e1192124e5b8441a25352e5598c0294b958886c151d9ab440294766ac8481,0xb449992124ed12641a25352e5598c0294b958886c151d9ab440294766ac8481,0xb661192124ed98441a253b6611045b2ad5168886c191d5ab4402a4756ac8481,0x92e1592124e4b8541a25392e15045b2ad5168886c191d5ab4402a4756ac8481,0x96e1192124e5b8441a25396e11045b294b958886c151d9ab440294766ac8481,0xb449992124ed12641a253b4499045b294b958886c151d9ab440294766ac8481,0xb661192124ed98441a253b6611045b2ad51666300a91d5ab4402a4756ac8481,0x92e1592124e4b8541a25392e15045b2ad51666300a91d5ab4402a4756ac8481,0x96e1192124e5b8441a25396e11045b294b9566300a51d9ab440294766ac8481,0xb449992124ed12641a253b4499045b294b9566300a51d9ab440294766ac8481,0xb661106894ed9844116cab4c7a24404ed31e42348172656b44029c995ac8481,0x96e1106894e5b844116ca72e3624404dcb8d4234819547ab4402a551eac8481,0xb661106894ed9844116cab4c7a24404ed31e4234819157ab4402a455eac8481,0x92e1506894e4b854116cab4c7a24404ed31e4234819157ab4402a455eac8481,0x96e1106894e5b844116ca72e3624404dcb8d4234817159ab44029c566ac8481,0xb449906894ed1264116ca72e3624404dcb8d4234817159ab44029c566ac8481,0xb661192124ed9844116cab4c7a24404ed31e42348172656b44029c995ac8481,0x96e1192124e5b844116ca72e3624404dcb8d4234819547ab4402a551eac8481,0x92e1592124e4b854116cab4c7a24404ed31e4234819157ab4402a455eac8481,0xb661192124ed98441a253b4c7a24404ed31e42348172656b44029c995ac8481,0x96e1192124e5b8441a25372e3624404dcb8d4234819547ab4402a551eac8481,0xb661192124ed98441a253b4c7a24404ed31e4234819157ab4402a455eac8481]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3104 : List Nat := [0x92e1592124e4b8541a253b4c7a24404ed31e4234819157ab4402a455eac8481,0x96e1192124e5b8441a25372e3624404dcb8d4234817159ab44029c566ac8481,0xb449992124ed12641a25372e3624404dcb8d4234817159ab44029c566ac8481,0xb661192124ed98441a253b6611045b2ad31e42348172656b44029c995ac8481,0x96e1192124e5b8441a25396e11045b29cb8d4234819547ab4402a551eac8481,0xb661192124ed98441a253b6611045b2ad31e4234819157ab4402a455eac8481,0x92e1592124e4b8541a25392e15045b2ad31e4234819157ab4402a455eac8481,0x96e1192124e5b8441a25396e11045b29cb8d4234817159ab44029c566ac8481,0xb449992124ed12641a253b4499045b29cb8d4234817159ab44029c566ac8481,0xb661192124ed98441a253b6611045b2ad31e89101372656b44029c995ac8481,0x96e1192124e5b8441a25396e11045b29cb8d8910139547ab4402a551eac8481,0xb661192124ed98441a253b6611045b2ad31e8910139157ab4402a455eac8481,0x92e1592124e4b8541a25392e15045b2ad31e8910139157ab4402a455eac8481,0x96e1192124e5b8441a25396e11045b29cb8d8910137159ab44029c566ac8481,0xb449992124ed12641a253b4499045b29cb8d8910137159ab44029c566ac8481,0xb661192124ed9844116cab4c5998804ed3164226c191d5ab4402a4756ac8481,0xba51192124ee9444116cab943598804ee50d4226c17255ab44029c956ac8481,0x96e1192124e5b844116ca52e3598804d4b8d4226c151d9ab440294766ac8481,0xb661192124ed98441a253b6611045b2ad51666300ab545a221b064756ac8481,0x92e1592124e4b8541a25392e15045b2ad51666300ab545a221b064756ac8481,0x96e1192124e5b8441a25396e11045b294b9566300a52e56221b054766ac8481,0xb449992124ed12641a253b4499045b294b9566300a52e56221b054766ac8481,0xb661192124ed98441a253b6611045b2ad31e891013b4c7908d205c995ac8481,0x96e1192124e5b8441a25396e11045b29cb8d89101372e3508d206551eac8481,0xb661192124ed98441a253b6611045b2ad31e891013b4c7908d206455eac8481,0x92e1592124e4b8541a25392e15045b2ad31e891013b4c7908d206455eac8481,0x96e1192124e5b8441a25396e11045b29cb8d89101372e3508d205c566ac8481,0xb449992124ed12641a253b4499045b29cb8d89101372e3508d205c566ac8481,0xb661192124ed98441a253b6611045b2ad51666300ab545a221b064756ad100a,0x92e1592124e4b8541a25392e15045b2ad51666300ab545a221b064756ad100a,0x96e1192124e5b8441a25396e11045b294b9566300a52e56221b054766ad100a,0xb449992124ed12641a253b4499045b294b9566300a52e56221b054766ad100a,0xb661192124ed98441a253b6611045b2ad31e891013b4c7908d205c995ad100a,0x96e1192124e5b8441a25396e11045b29cb8d89101372e3508d206551ead100a,0xb661192124ed98441a253b6611045b2ad31e891013b4c7908d206455ead100a,0x92e1592124e4b8541a25392e15045b2ad31e891013b4c7908d206455ead100a,0x96e1192124e5b8441a25396e11045b29cb8d89101372e3508d205c566ad100a,0xb449992124ed12641a253b4499045b29cb8d89101372e3508d205c566ad100a,0xb661192124ed98441a253b6611045b2ad3168916c0b4c5998d2024556ada240,0x92e1592124e4b8541a25392e15045b2ad3168916c0b4c5998d2024556ada240,0x96e1192124e5b8441a25396e11045b294b8d8916c052e3598d2014566ada240,0xb449992124ed12641a253b4499045b294b8d8916c052e3598d2014566ada240,0xb9d1108c94ae31589101bb8c5598c04ae31542368194c7ab440494995ac8681,0xb9d1108c94ae50d89101bb943598c04ae50d42368172636b4404a5516ac8681,0xb5e1108c94ad31689101bb4c5998c04ad31642368191e36b4404a4556ac8681,0x76e1108c9494b8d89101b52e3598c0494b8d42368174c9ab440494566ac8681,0xb9d1108894ee3154226c194c7aa4404e531e42b481526559ac0294995a886c1,0xb9d1108894ee50d4226c172636a4404dc98d42b481954599ac02a5516a886c1,0xb5e1108894ed3164226c191e36a4404e478d42b481915599ac02a4556a886c1,0x76e1108894d4b8d4226c174c9aa4404dd32642b481515999ac0294566a886c1,0xb9d1108894ee31566201394c7aa4404e531e42b481526559ac0294995a886c1,0xb9d1108894ee50d66201372636a4404dc98d42b481954599ac02a5516a886c1,0xb5e1108894ed31666201391e36a4404e478d42b481915599ac02a4556a886c1,0x76e1108894d4b8d66201374c9aa4404dd32642b481515999ac0294566a886c1,0xb9d1108894ee315662013b8c55089b06531e42b481526559ac0294995a886c1,0xb9d1108894ee50d662013b9435089b05c98d42b481954599ac02a5516a886c1,0xb5e1108894ed316662013b4c59089b06478d42b481915599ac02a4556a886c1,0x76e1108894d4b8d66201352e35089b05d32642b481515999ac0294566a886c1,0xb9d1108894ee315662013b8c55089b06531ea91013526559ac0294995a886c1,0xb9d1108894ee50d662013b9435089b05c98da91013954599ac02a5516a886c1,0xb5e1108894ed316662013b4c59089b06478da91013915599ac02a4556a886c1,0x76e1108894d4b8d66201352e35089b05d326a91013515999ac0294566a886c1,0xb9d1108894ee315662013b8c55089b06531ea9101394c790ad2054995a886c1,0xb9d1108894ee50d662013b9435089b05c98da91013726350ad2065516a886c1,0xb5e1108894ed316662013b4c59089b06478da9101391e350ad2064556a886c1,0x76e1108894d4b8d66201352e35089b05d326a9101374c990ad2054566a886c1,0xb9d1212124ee744422253b8c55089b06531ea9101394c790ad2054995a886c1,0xb9d1212124ee744422253b9435089b05c98da91013726350ad2065516a886c1,0xb5e1212124ed784422253b4c59089b06478da9101391e350ad2064556a886c1,0x76e1212124ddb8442225352e35089b05d326a9101374c990ad2054566a886c1,0xb9d1224094ee315899013b8c56241b06e31562348194c7ab412054995ad900a,0xb9d1224094ee50d899013b9436241b06e50d62348172636b412065516ad900a,0xb5e1224094ed316899013b4c5a241b06d31662348191e36b412064556ad900a,0x76e1224094d4b8d89901352e36241b054b8d62348174c9ab412054566ad900a,0xb9d1108894ee315662013b8c55089b06531ea9101394c790ad205499566b00a,0xb9d1108894ee50d662013b9435089b05c98da91013726350ad206551666b00a,0xb5e1108894ed316662013b4c59089b06478da9101391e350ad206455666b00a,0x76e1108894d4b8d66201352e35089b05d326a9101374c990ad205456666b00a,0xb9d1108894ee7444118cab8c5598804e531ea9101394c790ad205499566b00a,0xb9d1108894ee7444118cab943598804dc98da91013726350ad206551666b00a,0xb5e1108894ed7844118cab4c5998804e478da9101391e350ad206455666b00a,0x76e1108894ddb844118ca52e3598804dd326a9101374c990ad205456666b00a,0xb951212126ee54442225bb9511066329c98d42b4817155a1ac029c556a888c1,0xb445a12126ed11642225bb4459066329c98d42b4817155a1ac029c556a888c1,0xb951212126ee54442225bb951106632a531e42b4815157a1ac029455ea888c1,0x52e1612126d4b8542225b52e1506632a531e42b4815157a1ac029455ea888c1,0xb951192234a578442b25294c5aa4406e531666b01294c590ada05c556a888c1,0xb9511922349d98442b25252636a4406d498d66b012526350ada05455ea888c1,0xb951108896e578442b25294c5aa4406e531666b01294c590ada05c556a888c1,0xb951108896dd98442b25252636a4406d498d66b012526350ada05455ea888c1,0xb951108896ee5446488d294c5aa4406e531666b01294c590ada05c556a888c1,0xb445908896ed1166488d252636a4406d498d66b012526350ada054756a888c1,0x52e1508896d4b856488d294c5aa4406e531666b01294c590ada054756a888c1,0xb951108896ee5446488d252636a4406d498d66b012526350ada05455ea888c1,0xb951108896ee5446488d295e110ac94a531666b01294c590ada05c556a888c1]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def codes3105 : List Nat := [0xb951108896ee5446488d2766110ac949498d66b012526350ada05455ea888c1,0xb951108896ee5446488d295e110ac94a5316a9101b94c590ada05c556a888c1,0xb951108896ee5446488d2766110ac949498da9101b526350ada05455ea888c1,0xb951108896ee5446488d295e110ac94a5316a9101b94c599ac049c556a888c1,0xb951108896ee5446488d2766110ac949498da9101b526359ac049455ea888c1,0xb9512141b2a5784a9025394c5aa6404e5316a906c194c598ad205c55686b00a,0xb9512141b29d984a9025352636a6404d498da906c1526358ad205455e86b00a,0xb951188894e5784a9025394c5aa6404e5316a906c194c598ad205c55686b00a,0xb951188894dd984a9025352636a6404d498da906c1526358ad205455e86b00a,0xb951188894ee5448506ca94c5aa6404e5316a906c194c598ad205c55686b00a,0xb445988894ed1168506ca52636a6404d498da906c1526358ad205475686b00a,0x52e1588894d4b858506ca94c5aa6404e5316a906c194c598ad205475686b00a,0xb951188894ee5448506ca52636a6404d498da906c1526358ad205455e86b00a,0xb951188894ee5448506ca95e12a4094e5316a906c194c598ad205c55686b00a,0xb951188894ee5448506ca76612a4094d498da906c1526358ad205455e86b00a,0xb951188894ee5448506ca95e12a4094e5316a9901394c598ad205c55686b00a,0xb951188894ee5448506ca76612a4094d498da99013526358ad205455e86b00a,0xb951188894ee5448506ca95e12a4094e5316a9901394c5aa41b05c55686b00a,0xb951188894ee5448506ca76612a4094d498da9901352636a41b05455e86b00a,0xb661192124ed98441a253b6611045b2ad3168916c0b4c5998d201c98dad1480,0x96e1192124e5b8441a25396e11045b294b8d8916c052e3598d202531ead1480,0xb661192124ed98441a253b6611045b2ad50e8916c0b543998d202474ead1480,0x92e1592124e4b8541a25392e15045b2ad50e8916c0b543998d202474ead1480,0x96e1192124e5b8441a25396e11045b28cb958916c032e5598d200c766ad1480,0xb449992124ed12641a253b4499045b28cb958916c032e5598d200c766ad1480,0xb951188894ee5448506ca76612a4094d498da9901352636a41b05498d62b481,0xb845588894ee1158506ca9447aa4094cc995a9901332656a41b04c99562b481,0xb941588894ee5058506ca72616a4094e550ea990139543aa41b06550e62b481,0xb951188894ee5448506ca95e12a4094e5316a9901394c5aa41b06531662b481,0xb445988894ed1168506ca91e16a4094e4356a9901390d5aa41b06435662b481,0x52e1588894d4b858506ca7449aa4094d4366a9901350d9aa41b05436662b481,0xb951108896ee5446488d2766110ac949498da9101b526359ac049498d42b681,0xb845508896ee1156488d2944790ac948c995a9101b326559ac048c99542b681,0xb941508896ee5056488d2726150ac94a550ea9101b954399ac04a550e42b681,0xb951108896ee5446488d295e110ac94a5316a9101b94c599ac04a531642b681,0xb445908896ed1166488d291e150ac94a4356a9101b90d599ac04a435642b681,0x52e1508896d4b856488d2744990ac9494366a9101b50d999ac049436642b681,0xb8c1508916ee3054198d252616a2116d498542b6895153aa66301454e86b680,0xb443908916ed10e4198d252616a2116d498542b6895153aa66301454e86b680,0xb843508916ee10d4198d29445aa2116e511642b6893155aa66300c55686b680,0x32e1508916ccb854198d29445aa2116e511642b6893155aa66300c55686b680,0xb8c16141a4ee30562245352616a6484d498562b44a5153aa66301454e86b680,0xb443a141a4ed10e62245352616a6484d498562b44a5153aa66301454e86b680,0xb8436141a4ee10d6224539445aa6484e511662b44a3155aa66300c55686b680,0x32e16141a4ccb856224539445aa6484e511662b44a3155aa66300c55686b680,0x98c16a4116e630562b45251e161ac8494785a908c95153aa66301454e86b680,0x9443aa4116e510e62b45251e161ac8494785a908c95153aa66301454e86b680,0x98436a4116e610d62b4527445a1ac849d116a908c93155aa66300c55686b680,0x32616a4116cc98562b4527445a1ac849d116a908c93155aa66300c55686b680]
def TriplesCodes := (((codes3100 ++ codes3104) ++ codes3102) ++ ((codes3101 ++ codes3105) ++ codes3103))
end DiffWalk.Cat
namespace DiffWalk.Cat.Fast
open Pruned
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3100_1 : zip codes3100 sample3100 = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3100 : zip codes3100 sample3100 = true :=
  pass3100_1
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3101_1 : zip ((codes3101.take 35).take 17) ((sample3101.take 35).take 17) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3101_2 : zip ((codes3101.take 35).drop 17) ((sample3101.take 35).drop 17) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3101_3 : zip ((codes3101.drop 35).take 17) ((sample3101.drop 35).take 17) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3101_4 : zip ((codes3101.drop 35).drop 17) ((sample3101.drop 35).drop 17) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3101 : zip codes3101 sample3101 = true :=
  (split 35 codes3101 sample3101 (split 17 (codes3101.take 35) (sample3101.take 35) pass3101_1 pass3101_2) (split 17 (codes3101.drop 35) (sample3101.drop 35) pass3101_3 pass3101_4))
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3102_1 : zip ((codes3102.take 28).take 14) ((sample3102.take 28).take 14) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3102_2 : zip ((codes3102.take 28).drop 14) ((sample3102.take 28).drop 14) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3102_3 : zip ((codes3102.drop 28).take 14) ((sample3102.drop 28).take 14) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3102_4 : zip ((codes3102.drop 28).drop 14) ((sample3102.drop 28).drop 14) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3102 : zip codes3102 sample3102 = true :=
  (split 28 codes3102 sample3102 (split 14 (codes3102.take 28) (sample3102.take 28) pass3102_1 pass3102_2) (split 14 (codes3102.drop 28) (sample3102.drop 28) pass3102_3 pass3102_4))
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3103_1 : zip (codes3103.take 17) (sample3103.take 17) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3103_2 : zip (codes3103.drop 17) (sample3103.drop 17) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3103 : zip codes3103 sample3103 = true :=
  (split 17 codes3103 sample3103 pass3103_1 pass3103_2)
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3104_1 : zip ((codes3104.take 47).take 23) ((sample3104.take 47).take 23) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3104_2 : zip ((codes3104.take 47).drop 23) ((sample3104.take 47).drop 23) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3104_3 : zip ((codes3104.drop 47).take 24) ((sample3104.drop 47).take 24) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3104_4 : zip ((codes3104.drop 47).drop 24) ((sample3104.drop 47).drop 24) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3104 : zip codes3104 sample3104 = true :=
  (split 47 codes3104 sample3104 (split 23 (codes3104.take 47) (sample3104.take 47) pass3104_1 pass3104_2) (split 24 (codes3104.drop 47) (sample3104.drop 47) pass3104_3 pass3104_4))
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3105_1 : zip (codes3105.take 24) (sample3105.take 24) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3105_2 : zip ((codes3105.drop 24).take 12) ((sample3105.drop 24).take 12) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3105_3 : zip ((codes3105.drop 24).drop 12) ((sample3105.drop 24).drop 12) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3105 : zip codes3105 sample3105 = true :=
  (split 24 codes3105 sample3105 pass3105_1 (split 12 (codes3105.drop 24) (sample3105.drop 24) pass3105_2 pass3105_3))
end DiffWalk.Cat.Fast
end
end

section
namespace DiffWalk.Pruned
def TriplesData : List Batch := (((sample3100 ++ sample3104) ++ sample3102) ++ ((sample3101 ++ sample3105) ++ sample3103))

theorem TriplesVerified : Closed TriplesData :=
  (combine (combine (combine (close pass3100)
  (close pass3104))
  (close pass3102))
  (combine (combine (close pass3101)
  (close pass3105))
  (close pass3103)))
end DiffWalk.Pruned
end

section
namespace DiffWalk.Cat.Fast
open Pruned

theorem coversTriples : zip TriplesCodes TriplesData = true :=
  (append (append (append success3100
  success3104)
  success3102)
  (append (append success3101
  success3105)
  success3103))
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
def w3x0 : List Nat := readRelabels 16 0x246b4081ad01c6b4061ad0146b4041ad00c6b4021ad0045e00016a00069c011a70005740118e0046b4001ad
def w3x1 : List Nat := readRelabels 8 0x1ceb4063ad014eb4043ad00ceb4023ad004eb4003ad
def w3x2 : List Nat := readRelabels 55 0x2e3ad0b4eb42c3ad0aceb42a3ad0a4eb4283ad09ceb4263ad094eb4243ad08ceb4223ad06ce5c1a397064e5c1839706cdfc1a37f064dfc1837f084eb4203ad07ceb41e3ad074eb41c3ad06ceb41a3ad064eb4183ad05ceb4163ad018dac0639801cdd0093a7020e9c073a7054eb4143ad04ceb4123ad044eb4103ad03ceb40e3ad034eb40c3ad02ceb40a3ad018e1407385024eb4083ad
def w3x3 : List Nat := readRelabels 55 0x413ad100eb4353a70d0e9c3f3a70f8e9c3d3a70f0e9c3b3a70e8e9c393a70e0e9c373a70d8e9c233a7088e9c253a7090e9c010a60002980012b0043b0333a70c8e9c313a70c0e9c2f3a70b8e9c2d3a70b0e9c2b3a70a4e802a3a7098e603f3ad0f8eb43d3ad0f0eb43b3ad0e8eb4393ad0e0eb4373ad0d8eb4353ad0d0eb4000a5004294010e60004bc333ad0c8eb4313ad0c0eb42f3ad
def w3x4 : List Nat := readRelabels 55 0x5da701d67006da101569c04da700d69c02da701167003da1009378014df00769c015a700967001cdf0216b407dad01d6b406dad0196b405dad0156b404dad0116b403dad00d6b402dad009348014d40096b401cd30076b4015ad114e9c443a70f0c643d3190f8c643f31910ce9c423a7104e9c403a700369c005a70036b4005ad114eb4443ad0f0c443d3110f8c443f31110ceb4423ad
def w3x5 : List Nat := readRelabels 55 0x951802746016dad0596b415dad0556b414dad0516b413dad04d6b412dad0496b411dad0456b43631a0dcc68363120dcc4810dad0416b4402d5104b540fdad03d6b42c3130b4c4c303130c4c4c09da702569c08d1002369c0edad0396b40ddad0356b40cdad0316b40bdad02d6b40adad0296b4402e0104b802c31b0b4c6c3031b0c4c6c09dad0256b408d180236b4085a701f69c065a7
def w3x6 : List Nat := readRelabels 48 0x64b341a2cc06cb2c182ca064b40182ce06cb3c1a2cf098c542930f0acc502a3140716b41bdad06d6b41adad098c74293170acc702a31c0696b419dad0656b418dad0e0c683931a0e0c48393120616b417dad108b54432d50b8c4c2f3130c8c4c3331305d440175a702544009d10108b80432e00b8c6c2f31b0c8c6c3331b05d460175ad
def w3x7 : List Nat := readRelabels 26 0x2beb40a7ad027eb4097ad023eb4087ad01feb4077ad01beb4067ad017eb4057ad00be5001f91009e500078f013eb4047ad00feb4037ad00beb4027ad007eb4017ad003eb4007ad
def w3x8 : List Nat := readRelabels 55 0x1e9ad0766b41c9ad06e6b41a9ad0666b4189ad05e6b4169ad0566b4149ad04e6b4129ad04250c1194603e514109970466580f995046548119ad04253c109ad03e5440f9ad03a6b40d9ad0326b40b9ad02a6b4099ad0226b4079ad01a6b4059ad0126b4039ad00a6b4019ad0026b410fad041eb40ffad03de4c0ef9003deb40e79203beb40e7ad037eb40d7ad033eb40c7ad02feb40b7ad
def w3x9 : List Nat := readRelabels 55 0x459ad1126b4439ad10a6b4419ad1026b43f9ad0fa6b40631f018d5c0731e01cd6001f2600bca000723009c943d9ad0f26b43b9ad0ea6b4399ad0e26b4379ad0da6b4359ad0d26b4339ad0ca6b4319ad0c26b42f9ad0ba6b400750007d3402f4e009d382d9ad0b26b42b9ad0aa6b41b35c068d6819359060d6c299ad0a26b4279ad09a6b4259ad0926b4239ad08a6b4219ad0826b41f9ad
def w3x10 : List Nat := readRelabels 55 0x2c3630bcda42e3630c4da4303630ccda4323630a4d902b365098d782a35f0003200114c00424c00116018bec0634901cbe80734a007c0c02f04001bfc0270114e10c5284315610c548430f665c3c9971566b4549ad14e6b4529ad0e665c389970d665c349970c665c30997001d1002742007cfc02f411466b4509ad13e6b44e9ad1366b44c9ad12e6b44a9ad1266b4489ad11e6b4469ad
def w3x11 : List Nat := readRelabels 55 0x422b010cab804bad00eeb4402b0104ab802bad006eb43d3660f0d803f3660f8d80373680d8d88393680e0d8800bad17a6b45d9ad1726b45b9ad16a6b4599ad1626b4579ad15a6b44599711265c4199710265c262f90a8bdc292ee0acbc8322f60ccbc42e2f60bcbc4094f80273cc174f805d584302f60c4bc42c2f60b4bc408cf802358409d670255840110d000520000950043742d369
def w3x12 : List Nat := readRelabels 55 0x19bad03e488119200424841189803e2581089703bc000e70003bd0c0f70203dd000e74303bc900f727039c900f75103bd3c0e74f062eb417bad05aeb415bad052eb413bad0e0bd4392f004aeb411bad0d8bd4372f00f8bd03f2ef0f0bd03d2ef104e304038a10ce304238a042eb40fbad03aeb40dbad032eb40bbad02aeb409bad022eb407bad01aeb405bad14665c5099713665c4c997
def w3x13 : List Nat := readRelabels 39 0x30bad0beeb42ebad0b6eb42cbad0aeeb42abad0a6eb428bad09eeb426bad096eb4182a806caa41a2aa064aac0f88f03e3f8118fc046244108fd042240024ac007634015890072b40258b0052bc24bad08eeb422bad086eb420bad07eeb41ebad076eb41cbad06eeb41abad
def w3x14 : List Nat := readRelabels 35 0x11080cc9a83226e0c49a83026e0bc9a82e26e0b49a82c26e0a49b42b26a0989c42a26e03e5f00f9390464e81197d0425f810938060d581b355068d4c193540a287827a1e09a87825a1e0b28782ba1e0aa87829a1e0c28882fa220ba8882da22
def w3x15 : List Nat := readRelabels 55 0x1ea100ba7c006a4009a88398340e20d05581b15206c5381b14a06c3d8340f20d0539a714a69c559a715269c318350c20d4358350d20d4006810099fc01e8400ba0c062d80189cc0727201cb64262e70a8b98292eb0acba82c2e60b4ba8302e60c4ba809c6c0251c008ce40231c00010e00452c010920002e82e2e60bcba8322e60ccba8174e405d1c0094e40273a0010d100051c00094
def w3x16 : List Nat := readRelabels 55 0x372e903a8b80da2e0e0b94392e90f0b943d2e90f8b943f2e910c98442264104984402640428b80fa2e04a8b811a2e0328a80aa2a02e8a809a2a0228a807a2a01a8a805a2a1160c8448321060cc40833100ca84132d0028b85e82e00a8b801a2e0128b803a2e1760a85b82a1720a85a82a1660a85882a15e0a85682a108ca84332d0fc9ac3e26f0f49ac3c26f0e49ac3826f0dc9ac3626f
def w3x17 : List Nat := readRelabels 55 0x3282c0ce0b00067b0079f00267800b9e0062d60189a00726701cb5c2d8260b20982a8260ae098498261220984682611e0981b25d06897c1825c064978298190a20642781909a06424a2d08e8b420a2d07e8b422a2d0868b40252c007180024620054a4014650074b81ea2d0768b41aa2d0668b41ca2d06e8b40f9360464dc0f97a0425ec109350465e4518321420c84d8331320cc362e5
def w3x18 : List Nat := readRelabels 55 0x1083103e0dc1183603ba740f699039a740f67a0399e40ee7903ba8c0e6a303da080e67e03b9f80f6a006286417a1905a86415a1904e86414a191460845082113a0844f82113609c4c82712a09c4b8271160844482110a0844382110609c408270fa09c3f827007a6c02e9a001a780269c0e60a4388290da0a4378290f60a43c8290ea0a43b8290c60b03082c0ba0b02f82c0d60b03482c
def w3x19 : List Nat := readRelabels 55 0x981a02a0680de1e0358780ce1e0318780b61e02f8780f68903ba380f61e039a300e61e03b8780281e0060780081e0438780fe1e0418780ae1a02986809e1a02586808e1a02186807e1a01d86804e2201188803e2200d88802e8a007a2c0268a001a3406e2201988805e2201588802e220098880062200588800e2200788811877046078108790420780f87a03e0781087e0461f40f880
def w3x20 : List Nat := readRelabels 30 0x6e0641a8190660641881905a0641781905606c1481b04e06c1281b0960642481908e064228190820642181907e06c1e81b07606c1c81b0220680781a01a0680581a00e0680481a03a0680d81a0320680b81a
def w3x21 : List Nat := readRelabels 3 0x1a33b06ccf41833e
def w3x22 : List Nat := readRelabels 55 0x1310044c4010f700029c2d22c0b08b02f22c0b88b03122c0c08b03322c0c88b02b21f0a887c2621f09c87c2821f0a487c3e2c30fcb0c3c2c30f4b0c4522311088c412291008a4432291088a400c2300108c011300004c0000b10043b42d24e0b09382f24e0b89383124e0c09383324e0c89382b2460a493c2a2460989542322c0888b02522c0908b019333060cd01a33206ccc81933c
def w3x23 : List Nat := readRelabels 55 0x7c4301910c05c4301b1400745606c96c1a25b06096c1925b00941c0150500711801446007414024570ec91c3a2470f491c3c2470fc91c3e2470dc9303624c0e49303824c0d491c342470d488c342230ec88c3a2230f488c3c2230fc88c3e2230dc8a4362290e48a43822900311c004470f8ad43f2b50f0ad43d2b511491c442471049304024c10c9304224c0949382424e08c9382224e
def w3x24 : List Nat := readRelabels 55 0x2c2b60b4ad808cb802309c09c2702509c10c2e0410b80dc2a0350a80cc2a0310a80bc2a02d0a80ac2a0290a8362c40dcb10302c40c4b102c2c40b4b1008cc602312809c4a0251280541b01306c0441b00f06c0341b00b06c0841b01f06c0741b01b06c0641b01706c1b2300688c0182300648c00250c0054240241f00742c01c1f00507c0544301310c0344300b10c03c5001115808443
def w3x25 : List Nat := readRelabels 55 0x2b2c50690b419c2d0630b41942d108c284330a108c18433060570b81542e0e0ad8392b60c8ad8332b60b8ad82f2b60252e009cb805d2e0174270e0b10392c40c8b10332c40b8b102f2c402531809cc605d3181744a05b0b81642e0610b817c2e0530a81442a04f0a81342a04b0a81242a0470a81142a100c284130a100c184130603b0b80e42e0d8ad8372b603f0b80f42e0c0ad8312b6
def w3x26 : List Nat := readRelabels 53 0x522201088801222000888032220088880b21e0348780a21e03c8780c21e0388781121e04c8781021e0548781221e0508780721e024ad00621e018ad0082b401cad02021d0848741c21d0748741b212068848182120648481622405c8901e22407c890062c201895007245024af8082be01caf8262b90a4aec2a2b70acadc1c42d06f0b41ac2d06d0b4262c70a4b242a2c5
def w3x27 : List Nat := readRelabels 16 0x1c0a80602a0240a80802a00c0a80202a0140a80402a00407c0001f000214010630001180104600419800069
end DiffWalk.Orbit
end

section
namespace DiffWalk.Orbit.Right
open DiffWalk.Cat
def dict3 : Tree := (.fork (.fork (.fork (.leaf codes3100) (.leaf codes3104)) (.leaf codes3102)) (.fork (.fork (.leaf codes3101) (.leaf codes3105)) (.leaf codes3103)))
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
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x16 : Covers TriplesCodes Batch3.part16 := prove3 (W := w3x16) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x17 : Covers TriplesCodes Batch3.part17 := prove3 (W := w3x17) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x18 : Covers TriplesCodes Batch3.part18 := prove3 (W := w3x18) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x19 : Covers TriplesCodes Batch3.part19 := prove3 (W := w3x19) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x20 : Covers TriplesCodes Batch3.part20 := prove3 (W := w3x20) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x21 : Covers TriplesCodes Batch3.part21 := prove3 (W := w3x21) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x22 : Covers TriplesCodes Batch3.part22 := prove3 (W := w3x22) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x23 : Covers TriplesCodes Batch3.part23 := prove3 (W := w3x23) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x24 : Covers TriplesCodes Batch3.part24 := prove3 (W := w3x24) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x25 : Covers TriplesCodes Batch3.part25 := prove3 (W := w3x25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x26 : Covers TriplesCodes Batch3.part26 := prove3 (W := w3x26) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pass3x27 : Covers TriplesCodes Batch3.part27 := prove3 (W := w3x27) (by decide +kernel)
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
  refine joinGroups pass3x16 ?_
  refine joinGroups pass3x17 ?_
  refine joinGroups pass3x18 ?_
  refine joinGroups pass3x19 ?_
  refine joinGroups pass3x20 ?_
  refine joinGroups pass3x21 ?_
  refine joinGroups pass3x22 ?_
  refine joinGroups pass3x23 ?_
  refine joinGroups pass3x24 ?_
  refine joinGroups pass3x25 ?_
  refine joinGroups pass3x26 ?_
  refine joinGroups pass3x27 ?_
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
    (¬∀ h, Injective (s h)) →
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
    (¬∀ h, Injective (s h)) →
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
    (hu : ¬Injective (fun i => X i + Y i)) : False := by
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
  have hsu : ¬∀ h, Injective (rankedS u S tag h) := by
    intro hall; apply hu; intro a b hab
    have h0 := hall 0
    have ht : tag a = tag b := (names a b).mpr hab
    let ia := u.row ((S (u.lab.symm 0)).symm a)
    let ib := u.row ((S (u.lab.symm 0)).symm b)
    have eqs : rankedS u S tag 0 ia = rankedS u S tag 0 ib := by
      simp only [rankedS, ia, ib, Equiv.symm_apply_apply, Equiv.apply_symm_apply, ht]
    have eab := h0 eqs
    have := congrArg (fun x => S (u.lab.symm 0) (u.row.symm x)) eab
    simpa only [ia, ib, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using this
  obtain ⟨g,a,ha,code⟩ := entry f (regular m u) (counts.transfer (r:=u) rfl maps) b hbig' hsu
  exact reject m names kind u g a ha code

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def H3 : Prop :=
  ¬∃ (P S:Fin 6→Equiv.Perm (Fin 7)) (X Y Z W:Fin 7→ℚ) (c:Fin 6→ℚ), let u := fun h i => Z i + Y (P h i); let U := fun i => X i + Y i; (∀ h i,X i + Y (P h i)=U (S h i))∧(∀ h i,Z i + W (P h i)=Z (S h i) + W (S h i))∧Injective X∧Injective Y∧Injective Z∧Injective W∧Injective (fun i => X i - Z i)∧6 ≤ (univ.image U).card∧Injective c∧(∀ h j,(∃ i,u h i=c j)↔j≠h)∧(∀ h g,h≠g→∀ i, ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u h a=u h i∧u h b=u h i)→(∃ b,u g b=u h i)→((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u g a=u h i∧u g b=u h i)→False)∧P 0=Equiv.refl _∧S 0=Equiv.refl _∧(∀ h i,(P h i).val < 3↔i.val < 3)∧(∀ i,P 1 i=i↔i.val < 3)∧(∀ i j:Fin 7,i < j→(i.val < 3↔j.val < 3)→(i.val < 3↔j.val < 3)→X i < X j)∧18 ≤ (univ.image (fun p:Fin 6 × Fin 7 => (p.2,P p.1 p.2))).card∧(∀ t:Fin 6→ℚ,∑ h,t h=0→(∀ i j,(∑ h,if P h i=j then t h else 0)=0)→∀ h,t h=0)∧let F := fun h g => univ.filter fun i => P h i=P g i; let D := fun h g => univ.filter fun i => P h i≠P g i; (∀ h g,h≠g→let C := ((univ.erase h).erase g).image c; Set.InjOn (u h) ↑(F h g)∧(F h g).image (u h) ⊆ C∧(F h g).card ≤ 4∧(C \ (F h g).image (u h)).card=(D h g).card - 3)∧(∃! p:Fin 7 × Fin 7,p.1 ∈ D 0 1∧p.2 ∈ D 0 1∧u 0 p.1=u 1 p.2)∧let T := ({0,1,2}:Finset (Fin 7)); let small := fun h (i:T) => P h i; let large := fun h (i:↥(univ \ T)) => P h i; let n := (univ.image small).card; 5 ≤ (univ.image large).card∧3 ≤ n∧n ≤ 5∧(∀ A:Finset (Fin 6),(∀ i ∈ A,∀ j ∈ A,small i=small j)→A.card ≤ 3)∧(n=5→∃ a b:Fin 3→Fin 7,Injective a∧Injective b∧(∀ i,a i ∈ T)∧(∀ i,b i ∈ T)∧(∀ σ:Equiv.Perm (Fin 3),σ≠Equiv.refl _→∃ h,∀ i,P h (a i)=b (σ i))∧(∀ i j,X (a i) + Y (b i)=X (a j) + Y (b j))∧Injective U∧univ.image U = (univ.filter (fun p:Fin 3 × Fin 3 => p.1≠p.2 ∨ p=(0,0))).image (fun p => X (a p.1) + Y (b p.2)))∧(univ.image large).card=6∧¬Injective U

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
  ∀ d : I, d.val < 6 → ∃ C G B S out, out ∈ pool ∧ Certified d.val C G B S out

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem large_from {pool : List (List Nat)} (v : Inventory pool)
    (f : Profile 4 p s) (b : Balanced 4 s) (t : Large p)
    (hbig : (univ.image (major p)).card = 6)
    (hsu : (¬∀ h, Injective (s h))) :
    ∃ g : Equiv.Perm H, ∃ w ∈ pool.flatten, ∀ h,
      CoveredRow w h (p ∘ g) (s ∘ g) := by
  obtain ⟨d,hs⟩ := f.levels
  have hd : d.val < 6 := by
    by_contra hge
    have h6 : d = 6 := Fin.ext (by have := d.isLt; omega)
    apply hsu; intro h
    obtain ⟨q,hq⟩ := hs h
    have heq : s h = q := by
      funext i; rw [hq, h6]; apply Fin.ext
      change (q i).val - (if (6 : I) < q i then 1 else 0) = (q i).val
      have hle : ¬ ((6 : I) < q i) := not_lt.mpr (Fin.le_last (q i))
      rw [if_neg hle]
      exact Nat.sub_zero _
    rw [heq]; exact q.injective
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
    (hsu : (¬∀ h, Injective (s h))) :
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
    (hsu : (¬∀ h, Injective (s h))) :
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

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H4 := J.Cut.Projected.Batch3.proved_three
