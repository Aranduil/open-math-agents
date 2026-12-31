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

Leaf `H2` of `g-gasca-maeztu-7.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H3.R1` (`|image large| = 5`, `¬ Injective U`).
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
private def r1D : Nat := 0x75100ba8025c4880e220171004b84049c2014da2406cb40364849b2024d900a6c225360949a2900d101268805342205a0d12d068168240b40969a0494c888164340b21205908b4c825259a202cc90166012ab440559202ac80543580a121b5080da8404d33580998c04cb6026488d32436992134c811a6406d320269900b4c564a6232531182984634c12da6094d23580918c048b6024488d224369121348811a4406d220269100b48564a42b0521192908c148364a41b0520cc69045b48131a4096d204a68901344560a2230510d828865344260a2118d108b6884534412da2094d004a67388039b401cd200e6434732123980d1cc048e60146b68035a401ac848d60346b012358051aa300d4d806a21b351099a808cd40366a01331a4018c048c601462ac031460189b00c4436622133100d98804cc40165a2232d10d96884cb40465a01b2d009962348b11945201b2856d142b28a11945089b28365141a8ca0d36506932456d122b4891584488d224465122308911364889324365121a8c90d36486932425192126c909264848b20465101b2880d264049b202498ce224671023368919b408cd94866c943348919a408cd168668943325a199290ae20456d122b68115b250ad224569022b45215a250aca04564b42b252159250ac908551922a8c1153608a918c548b62a2631512d8a894c46d022348111a2508c9484649422ac91156088a32445182226c911360889304448b6224531113188896c444a62224b10d69086b28355921aac10d46486a30434d821a25b0d129866b483359419ac20cc690663282518211aca08d6104632823184116ca
private def r2D : Nat := 0x6d69936b4c5b5a24dad11ed688b694cbb4a63da5316d289769447b4a22d9d32ece993674c5b3a25d9d126ce88b6715bb38acd9c36ece1b3670d5b382dd9c156ca997654c7b2a25d95126ca88f651dbb28ecd9436eca1b3650d7b282dd94166ca0af6344bb1a24d8d11ec63b7631d9b18ead8c56ec62b363157b182dd8c166c60af611dbb08ead8456ec22b361157b086dd84366c21af5b8c9adc63d6e316b70935b847adc22d6632eb318b5984bacc23d66116af09757849ab8b5d5c5a6ae1d7570e9ab872d549aeaa4cf551ebaa8f4d543aeaa1d3550e7a9974d4cb9ea65cb5326ba9933d4c996a63d7531e9a98f2d4c5aea62d353167a8974d44b9ea25cb5126ba8933d44996a23d7511e9a88f2d445aea22d351167a8875d443a6a21cee944d74a24ba511dd288ae74c973a62b9d135ce892e744773a22b9d10dce1b2e70d572a64b95315ca89ae544972a23b95115ca2b2e5157728a9b94375ca1b2e50d77286ab94175ca0b2e50577282ab8d135c6892e344771a22b8c765c63aae315d718acb8c55dc62aae30d97186bb8c355c60bae30597182bb8c155c22bae1159708abb84555c21bae10d97086bb84355c20b2e10577082ab76325bb18edd8c56ec24b7611dbb08adb8496dc23b6e115b319ad98c76cc62b66135b3092d98476cc22b5e135af092d78476bc22b5c9b5ae2dad716b6b8b4b5c3b5ae1d2d70e56a936b547b5aa3d6d51e96a8f3b545a5aa2ced50ed6a874b5439daa1cad326d69935b4c99da64cad31ed698f4b4c79da63cad316d698b4b4c59da62cad30e969873b4c395a24dad126968933b44995a23dad11e9688f3b44795a22dad1169688b3b44595a21dad10e968873b443959b1b2cd8d766c6ab361659b0aecd85564caeb26375931aec98d564c2eb2615d930aac95ed64ab6b253b5929cec94e563c6eb1e3658f0bac785963b36b1d5b58ead2c74ed63a74b159b58abdac55e962a76b153a58a9cec35ed61af2b0d5b586ad2c356733a2599d11cca896654473286d99435cc62b6631573186d98c35cc61aa6305b3182b98436cc21ae5d8cb2ec6297612cbb08e5d8452dc6696e31cb718a5b84d2dc2496e11cb708a598cb2cc63966314b3096598472cc2295e32caf18a5784d2bc2595e124af08e578452b8b695c5acae2d25584b2ac23954bb4aa4d6551ed2a8f59547a4aa3ca551e32a8b595459caa1da550eb2a87495439caa1ca532ed2997394cb94a64d6532672993294c7b4a63d6531e9298f394c794a62da5316b298b494c59ca62ca531632987594c39ca61ca512ed28973944b94a24d651267289329447b4a23d6511e9288f3944794a22da5116b288b3944594a21d6510e72887293656c9b2ae4d8db26c6b9363549b0b64d85726c2a92e774972ba4b8dd25c6d92e35c971aa4b85d25c2c92e15c970aa4b5ed25ab692d3b4969ce4b4e524cad92636c931ae498d524c2d92615c930aa495eb24ab59253ac929ce494e523cae91e56c8f1ba478db23c6b91e3548f0ba4785b23c2c91e15c8f0aa476ed23af591d5b48ead64756923a7691d3ac8e9d2474e522c2d91615c8adda455ed22af59157a48aad64556722a769153ac8a9ce4366b21b3390d99486bda435eb21ab690d5ac86ad24356721ab290d3ac869ce434e4eec25776123b7099db848edc2376e113b3195d98c4ecc2676612bb3091d9846ecc2275e12baf091d526cea9357547abaa3d1d516aea8b474cbb3a65d1d326ce993574c99ba64c9d31eae98f474c5b3a62d5d3168e98b374c3aba61d1d12ece89747449b3a24d5d1268e8933744993a23d5d11e8e88b57445a39b2b5cd958e6c6d7363639b1a9cd85ae6c2c736153972b9cb95ae5cac72e55b971b9cb8d8e5c6b72e353970b9cb858e5c2b72e15396cd9cb56ce5ab472d3b3969d1c995ce4cad726563932a9c9952e4c6e72636b931b1c98d6e4c6a726173930b5c9858e4c2b72615392dd9c966ae4ab67255ab92ad1c94ece4a7572539b929c9c795ae3cac71e36b8f1b1c785ae3c2c71d9ab8ead5c7568e3a7571d3a38b1b5c58d8e2c2d7161638add9c56e8e2b367159ab8acd1c55eae2af47155ab8aad1c54ece2a757153a386dd9c36e4e1b3670d9ab86ad9c356ae1ab470d3ab869d15984aacc2354c7aaa63d15126aa89335447aaa23d14d9daa6cec53636a9b1b14d8d6a6c2d5361629b0ad4b9dca5ced52e762972b14b956a5c6e52e362971ad4b8d4a5c2e52e162970ad4b854a5b3652d7b296bd1499dca4ced526762932b549956a4c6e52636a931b1498d6a4c6a52634a930b94985aa4c2b52615292dd94966aa4af65257aa92bd1494eca4a7551e56a8f2b1478dca3c6d51e3628f1ad4785aa3c2c51dbb28edd14766ca3b3551d9a28ebd5475e8a3ab551d5a28e9d9474eaa3a745159aa8accd455eaa2af45153aa8a9d1436eca1b7450db9a86cd94366aa1b3450d99a86cc9435eca1af550d7a2869d5434e866ced3367619b3a8cd95a66cac3365599b0b4cd85866c2b32e771973b0cb9d465cae32e561972accb95465c6c32e359971a8cb85c65c2c32e159970a8cb66c65b3332d99196bd8cb5e864cae326569932b0c995664caa326369931acc98d464c2d326159930a8c96ec64b73325b9192cd4c966664b323257b192bd4c95e664af23255b192ad4c94ea64a733253918f1b4c78d863b7631dba18ecd8c766a63b3431d9918ebd4c75e863ab631d5a98ead0c56ec62b74315b998acd8c566a62b333157b18abd4c55e862ab53155a186cd4c366661b3230d7a986bd0c356a61ab4
private def rbI : Nat := 0xbd99ef50ebd142f44ebcc56f302bc85af206bc6d6f1a6bc0d6ef38bba6aee94bba46ee5fbb942ee4ebb56aed33bb4c2ed26bb412ec37bb09eec09badbaea78ba4b2e91fba286e89bba24ae870ba186e858ba152e84fb9e0ae77bb9d8ae75ab9ccee730b9c9ae704b98b6e628b9882e612b965ae47fb8efae3a0b8dbae280b89e2e13ab84b2e11fb8152df12b79bedd1fb71c6dc6cb7196dc55b714adb7cb6d6edb27b6c46db09b68b6da28b6882da12b665ad87fb5efed7bcb5eded7b1b5dcad76fb5da6d684b5a06d67db59e6d638b58aed610b55fad57ab55d2d53ab54b2d51fb51c6d46cb5156d452b4df2d327b4c46d309b48b6d228b4882d212b4582d15eb40a6d00ab3caacf13b3afacea0b39bacd80b35e2cc3ab30b2cc1fb2efecbbcb2edecbb1b2dcacb6fb2da6ca84b2a06ca7db29e6ca38b28aeca10b25fac97ab25d2c93ab24b2c91fb219ac860b217ac763b1ca6c70ab18aac613b1552c412b0dc6c36cb0d56c352b09f2c227b0846c209b04b6c128b0482c112b019ac060b017abf63afca6bf0aaf8aabe13af59ebc6eaec6ebb0eae97eba50ae93ab958ae456b902ae05ab806aded6b638ad66ab594ad646b550ad53ab433ad0c2b426ad012b337acc9eb309ac93eb104ac25aaf7faba82ae6eab602ad78ab0b2ac1faae56aa7faa65aa87fa9efea76fa9da6a679a9842a53aa94b2a51fa919ea36ea886ea20ea86d6a1a6a867aa080a80d69f38a7afa9ea0a79ba9d80a75e29c3aa70b29c1fa6efe9bbca6dbe9b69a6a129a79a6842993aa64b2991fa617e9850a613a9758a5c569702a585a9606a566a9591a5542954ea50ce9430a50129309a4952924fa44129012a3dc68f55a3d4a8e7ca38268d2da34828d12a319a8c60a317a8b63a2ca68b0aa28aa8a13a26468850a213a874da1cf68715a1c0a8616a181a8600a1696856ea151e846ea1092841da106a8401a0e6e8392a0a6a8299a0a468290a0a3a8270a0986825fa09628250a093a824da0932823da08ee8158a048e8122a04568102a008e8022a0086801ea005a8015a00528006a000a7f159fc0a7e6e9f4767c679ec3a7ac09eaea798f9e5c6796b9e5aa795f9e54e79529e54679509e53a79449e45a79069e1c678709e16278579e11a78219e07a781c9e05e78169e056780f9e01a78029dc7277169dc3e77069da56764a9d5d6756d9d55a741b9cefe73b79cada72b59ca9a729e9ca5672729c9be72689c99e72439c5da71759c5ce716f9c5ba71459c49671249c476711b9c43a70259c06e700e9beea6e719b9ae6e5f9b9466e509b9126d719b5c26d589b47a6d1c9b45a6d159b43e6d069b0726c169b01a6b9d9a9766a509a93a6a429a45669079a40a68169a01a676e9987665bf996de64b6992d664a69927a6495991ca646f991a264679910e637698dd6637398dbe636e98d16632598c92631d98c6e630e98896621b9883a61b5986ae61a69867a6167985926077981da606e98092600597c965f1b97c3a5eb097a765d5f975765d5c975425d4e9750a5d3e971625c19970625c159701e5c0296c665b1696c1e5b0696aea5971965ae595f965465950965125871961c258589607a581c9605a58159603e580695c72571695c1a56b095a76555f95576555c95542554e9550a553e9516254199506254159501e540294c66531694c1e53069497e52509493a51589445651029405a500693d9e4e6e9346e4d0e9317e4c509313a4b5892c564b029285a4a069257e49509253a485892056480291c5a470691ad646a69159e453f9110e440d90f6a43d790f5a43d190f3a43c990ee243ae90ea6439f90e6a439490e46425f90942424e9062241589053a414d90502413d904ee41159042e410290402404490106403c9005a400c9002e4006900023faa8fe863f9b8fe4a3e9a8fa663e908fa3a3e888f97e3e4e8f9363e408f8f63e3b8f5623d228f4563d028f08e3c228f0863c168f0563c028ef4e3bca8eb763acc8ea5a39968e216387f8defa366e8d516351d8d36234cb8cf8233df8cf7633cc8ce5a32968c65631858c5fe30758be562e758b6fe2dbc8b6de2db18b2da2cab8b2562c8b8b21e2c6f8b1a22c678b10e2b778add62b6f8adba2b458ac962b1d8ac6e2b0e8a86e2a0e8a76629d08a6d629a68a67a28b58a29a289e89e1a278089d9e273f89cd62643898e2260d8978625de8974a25be896b225a78968224a689296248a8921a246e8919e243f88c92224588892221d8883a21bf886f221b7886c620b6882d620ab8829a209e88256208b8821e206f881a220678810e1f7787dda1f7587dbe1f6e87d161f2587c921f1d87c6e1f0e878961e1b8783a1db58759e1d64871ba1c0586c961b1b86c3a1ada86b461aa986a6a1a9486a46195f86542194e86162184e861361840860f6183b86056180b8600a180085d06171685c32170b85c1a170085aaa16a185a6e16928566a15918563a15888557e15508553a154d85502153d854ee14588508e142285056140284c86131684c1a130284b0212ba84aca1189845c6116a8457e115184542114e8451210708416210468407a10158401a100283c720f1683c3e0f0683ac20e9d8357e0d5d835720d508353a0d42834fa0c58830660c18830560c078300a0b1982c5a0b0782c1a0a67825ba081b8203a075f81d42074e8196206158180a05168141a04d88132e03d980f4203b580e9a039e80a1a023f8050e00a98026a009480245ff407fcf5ff3b7f905fdd37f729fcd87f32dfbb57ee99fa3f7e50df8a77dcfdf6a17da6df6927d621f53d7d4edf4d37d329f3e07cf7df3dd7cf31f3967ca15f1de7c749f1ac7c681f08a7c219efd87bf2deedd7bb31ee967b615ecbf7b2ddeb437a915e9be7a115e7bf79ef1e7b779a2de64379515e49178ccde2b978abde28f78945e139784c5e12f78425e0b677ce1deb6774e1dcb577299dc9e76e01db35768e1d99c760d1d79c758d1d5b5750e1d39a74e51d39174d41d34e748cdd23074899d204744ddd12774425d0b574299cf6773cfdce4373835cdda7375dcdd673745cdce73725cdb8736b9cda97367dcd9a73651cd917317dcc5073139cb8872d61cb4e72d35cb4072cf5cb3b72c55cb0b72c09cb0072911ca41728f1ca1672831ca0b72819ca00726d5c9a672679c880720d5c73871b69c6d171ae1c6a971a7dc69a71a51c69171609c536714cdc530710e5c43770e95c2357068dc0cd70321c0b8702a5c0a870285c09f70269c09970245c09070239c0886fe09be826f8d9be336f8c1bd396f4d9bd336f4c1bd2f6f25dbb966ee15ba7f6e63db82f6df61b7cb6db61b6cb6d709b5976d361b4d36d32db4ca6d315b4a46d261b4966d24db48d6d215b37f6c9fdb2326c8b9b1356c361b0cb6c255af7f6baf5adbc6b6edadb66b6d5adab6b699ad9e6b62dac846ae11ab836ae01ab386acd5aa386a765a9d06a6d5a9a66a679a8866a0fda74369ad5a6a669a79a580694d5a43868f11a3ad68e89a2e168b65a2d568b51a2d368b41a2cf68b29a2c768ad5a2ac68a9da2a668a95a2a068a79a28a68a19a2486860da180684d5a080680d5a00367ce19f3567af59ddc6776d9dd86772d9dbc676ed9db6676d59db4676ad9da6676799d956762d9d49672119b8466e0d9b8066dfd9b3866cd59a38668219938662d598a666279978065cd59638656a5959a65651959165101943d650ed934164aa5929a64a519291644d99133644c1903763e8d8eda63b458eb863aa58ea863a858e9f63a698e9963a458e9063a398e88636098c82630d98c33630c18b3962cd98b3362cc18b2f62acd89b9626e189916263d8989620e58833620bd873961ad586a661a79869c616018535614d1843860e55827f606d581a6606798080600d57f385fa697e915f9417e4e5f4cd7d305f4117c095ef4d7bca5eb617acb5e76579d05e6d579a65e67978b55e299789e5de1977805dd9d773f5dcd576435d8e1760d5d76975d15d6a5759a5d65175915d17d74505d13973585cd39734d5cd01733d5cced73155cc2d73025cc0172415c859720c5c82d72065c80171d35c72970d85c32d6fd95bf416fb55be996e3f5b50d6cd85b32d6bb55ae996b9e5aa016a355a4e168a95a26968945a245673659ccd6730598dd65d35972964d85932d63b558e99639e58a016235584e1609757e155ead57a895dd9577515dd3577415dcf577295db5576995da5576795d8a576195c80570d55b3856cd55aa35676959d1566a159a156669599956645599056639598856209573355cc15636558cd5630558bd55d35572954d35532953c254e5d52d854b4d52cb54b2952c554a595285545fd50c4542b550a253f554fc753eb14fa553e814f8a53e194e8353a014d355323d4b2f52b614acb5278d49e25265d48d352329489652215477f51b7146d851b2d4695515fd44bd50f6d43d850f2d43b650e55438b509fd4238506d541a6506794080500d53f384fa893d864f2f53bbc4eed93bb54eead3ba64ee793b8b4ea1139834e60139384e4d538384ded537a64de7936804d8d535384d13d33044caa932a14ca6d32924c66931994c641318e4c621315f4c539314d4c501313d4c4ed30584c08930154c0092f234bc892f214bc592f154bc092ea54b4d52ca34af352bc84aee12ba94aea12ba14ae7d2b9a4ae652b914ae412b8e4ae212a824a60929364a4cd29304a0e528364a0cd28304a0bd27a149e6d275849a092662498c12597492152396489fd2196481fd1fa7478fd1dad476891cd9473511cd3473411ccf473291cb5472991ca5472791c8a472191b8046cd51a38468d519ac4668118834620117c145afd16bc45add16b145ab1169645a31166f45611158345605157f454e1143a4507d13ac44a0d11a14466d119244221103d440ed0fa343b690ed143aa10ea143a690e9943a450e9043a390e88436090c33430c10b3642ccd0b3042cbd0aa14260908a142259078241dfd0696415fd04be41281046e40e010378408e9022c4087d01544053d00043fc48fee03fb7cfedd3fb30fe963f658fc953f214fc7f3edd4fae13eb78fad23eaf8faac3ea9cfaa03e698f9a53e628f9863e5b8f9673e4fcf8243dd14f7243dc74f70e3daa8f6a13da6cf6923d668f5913d638f5883d57cf5503d538f54d3d500f53d3d4ecf4583d08cf4223d054f4023cc84f3163cc18f3023cb4cf2ca3c658f0853be9cee3f3b708ed973b360ecd33b32cecca3b314eca43b260ec963b24cec8d3b214eb7f3a9fcea323a8b8e9353a310e8ad3a288e7e139f64e7d539f50e7d339f40e7cf39f28e7c739ed4e7ac39e9ce7a639e94e7a039e78e78a39e18e74839a0ce680398d4e580394d4e503390e0e43538e8ce2da38b44e2b838aa4e2a838a84e29f38a68e29938a44e29038a38e28838608e082380d8e033380c0df3937cd8df3337cc0df2f37b4cdeca3774cddca3730cdc9736f60dbd336f2cdbca36f18db9636e14da7f366b4d9a236364d8d336340d8ca362d4d8a636294d89e36228d88635e00d735358e0d63535658d47f34eb0d3a034a0cd28034684d08233f4ccfca33a58cd7f33384ccac33280cb8332e00ca96325fcc89631dfcc6dd31b30c69631614c4e331388c49730f4cc3ca30e58c385309fcc1963052cc07f30164bf962f9fcbdc12f2f0bcac2f258bc8c2ee10bb832edfcbabe2e514b8a22de18b6c12d6f0b5ac2d658b58c2d210b4832d1fcb3ac2ca0cb18f2c0bcaf962b9fcad8f2b0bcab962a9fca9962a1fca7bf29ef0a76f29da4a684299e4a610294e8a52c2947ca47129154a45228df0a309288b4a22028848a1dd28730a196282589f8527dfc9e95275d49cbf272f09cb7272c49bb626ed49bab26e989b9e26e549b8b26e1c9b6f26da09b6726d0c9a77269d89a75269bc9a6e269149a25268909a1d2686c9a0e26494991b2643898c0262e898b225e24977125da8975f25d44975025d389744259c0965825918961e25854960625808951c25458950f2541894d82532c939624a14919724258908523dfc8ed823b2c8e95235fc8cbd22f708bdb22f608bcb22ef08bbb22ed88bb522ed08bab22e988b9e22e548b8b22d248a8422610898322600897f224e08935220e0880821ce086b3216e485b821644858f216248439210cc842f20ce482d820b2c81d82072c80c32025c7fd81ff4c7fcb1ff287fc61fe587f851f9fc7dbd1f22c7b961e9fc79c11e2fc78bc1e2dc78b11e2b078961e230786f1de1077831de04777f1dce0763a1d87c75a11d65874821d1fc73e01cf7c73dd1cf3073961ca1471c21c65c70d81c34c70cb1c32870c51c25870851bdfc6e961b5fc6c961b12c6b7f1ad646ac11a6f069961a63068841a1fc67dc19f6067cb19e54667f19658647f18ef06284186fc61bc186dc608b1810c5f4517af45dbc176d85db5176ac5da6176785d8b172105b8316e005b3816cd45a381670458bc162b0589616230578415e0c577f15af0558415280546e14e005378148b0521f146fc516f145a45079140404f3a13cb04f1f139984e60139784d63134a44d0a130a84c1312ef84a6e12514491d122fc48bc122dc48b111ed847ab11e54478b11e1c476f11da0476711d0c4677119d4466f119b8464511894461d1186c460e1146c450e112d4446711190436e10c1442251086c420e106c0419d1017c405d101704050101384042100f83f580fc643f180fc543f070fc083e190f8583e070f8183dd90f7403db50f6983c3f0ed0c3aa70e4fc38bd0def037bb0ded837b50deac37a60de78378b0da1035840d60c35800d4e035350d0e033b50ce98339e0ca0032350c4e030b50c298309e0c2702f800bcd42f340b8e02db50b6982c3f0ad0c2ab50aa982a9e0a60029350a0e027ad09e8826d909b4c26d009b2826b509a9826a509a78268a09a182580094d42438090d423bd08a2c21b508698219e08200203507ce01eac0760c1cde073481cac072801b8a06e181ac406ab41aa20675419c7066b019a506680198a06618188306200173505b8416ac05a8015830560014c104ef0139604e301284049fc11bf046dc104303d140ebd0376c0dd80372c0db6036540d8b031fc0c3802f040abc02ab00a9602a3009840260c097f022f0078401ad406a601a780580014d4043800eb00283006f00084
def readRow (v : Nat) :=
  let i := v % 4096
  bif Nat.blt i 2272 then
    let e := (rbI >>> (18 * i)) % 262144
    ((r1D >>> (21 * (e % 256))) % 2097152) + (((r2D >>> (21 * (e >>> 8))) % 2097152) <<< 21)
  else 0
def readTable (v : Nat) :=
  readRow (v >>> 0) * 1 +
  readRow (v >>> 12) * 4398046511104 +
  readRow (v >>> 24) * 19342813113834066795298816 +
  readRow (v >>> 36) * 85070591730234615865843651857942052864 +
  readRow (v >>> 48) * 374144419156711147060143317175368453031918731001856 +
  readRow (v >>> 60) * 1645504557321206042154969182557350504982735865633579863348609024
def readTables (n v : Nat) :=
  (List.range n).map fun i => readTable ((v >>> (72*i)) % 4722366482869645213696)
def part0 : List Nat := readTables 55 0x666c16c40694174144176c16c441a0664144176c16c40690664140666c16c441a4170630666c16c40694170634176c16c441a0660634176c16c40690660630636c16c441a4174140636c16c40694174140636c16c441a0664140636c16c40690664144146c16c441a4170634146c16c40694170634146c16c441a0660634146c16c406906606306a6c36c741b41941641b6c36c706a41941606a6c36c741b06841641b6c36c706a06841606a6c36c741b41906541b6c36c706a41906506a6c36c741b06806541b6c36c706a0680650686c36c741b4194160686c36c706a4194164196c36c741b0684164196c36c706a0684160686c36c741b4190650686c36c706a4190654196c36c741b0680654196c36c706a0680650656c36c741b4194160656c36c706a4194160656c36c741b0684160656c36c706a0684164166c36c741b4190654166c36c706a4190654166c36c741b0680654166c36c706a0680651196c56c16c02b32b52b36c56c16c01192b51196c56c16c02b311b2b36c56c16c011911b11b6c56c16c02b32b511b6c56c16c01192b52b56c56c16c02b311b2b56c56c16c011911b1196c66c36c22b32b52b36c66c36c21192b51196c66c36c22b311b2b36c66c36c211911b11b6c66c36c22b32b511b6c66c36c21192b52b56c66c36c22b311b2b56c66c36c211911b
def part1 : List Nat := readTables 39 0x25078170a70548424d48478170a70525024d24d78170a70548448124d78170a70525048148178170a70548424d48178170a70525024d25077470a70548448148477470a70525048125077470a70548424d48477470a70525024d24d77470a70548448124d77470a70525048148177470a70548424d48177470a70525024d25078670c70548448148478670c70525048125078670c70548424d48478670c70525024d24d78670c70548448124d78670c70525048148178670c70548424d48178670c70525024d25077470c70548448148477470c70525048125077470c70548424d48477470c70525024d24d77470c70548448124d77470c70525048148177470c70548424d48177470c70525024d0696c16c441a41741441a6c16c40694174140696c16c441a06641441a6c16c40690664140696c16c441a41706341a6c16c40694170630696c16c441a06606341a6c16c40690660630666c16c441a417414
def part2 : List Nat := readTables 55 0x48478677670c25024d24d78677670c48448124d78677670c25048148178677670c48424d48178677670c25024d25078677470c48448148478677470c25048125078677470c48424d48478677470c25024d24d78677470c48448124d78677470c25048148178677470c48424d48178677470c25024d25078677670148448148478677670125048125078677670148424d48478677670125024d24d78677670148448124d78677670125048148178677670148424d48178677670125024d25078670c70148448148478670c70125048125078670c70148424d48478670c70125024d24d78670c70148448124d78670c70125048148178670c70148424d48178670c70125024d25077670c70148448148477670c70125048125077670c70148424d48477670c70125024d24d77670c70148448124d77670c70125048148177670c70148424d48177670c70125024d25078677470548448148478677470525048125078677470548424d48478677470525024d24d78677470548448124d78677470525048148178677470548424d48178677470525024d25078177470548448148478177470525048125078177470548424d48478177470525024d24d78177470548448124d78177470525048148178177470548424d48178177470525024d25078170a70548448148478170a705250481
def part3 : List Nat := readTables 55 0x15f7a779570e46a15e46a7a779570e15f15e15e7a779570e46a46915e7a779570e15f4694697a779570e46a15e4697a779570e15f15e15f7a779570346a46946a7a779570315f46915f7a779570346a15e46a7a779570315f15e15e7a779570346a46915e7a779570315f4694697a779570346a15e4697a779570315f15e15f7a770e70346a46946a7a770e70315f46915f7a770e70346a15e46a7a770e70315f15e15e7a770e70346a46915e7a770e70315f4694697a770e70346a15e4697a770e70315f15e15f79570e70346a46946a79570e70315f46915f79570e70346a15e46a79570e70315f15e15e79570e70346a46915e79570e70315f46946979570e70346a15e46979570e70315f15e1617a779570d70846c46c7a779570d70816125078677670c70148448478677670c70125025078177470a70548448478177470a70525025078677470c70548448478677470c70525024d78677670c70148148178677670c70124d24d78177470a70548148178177470a70524d24d78677470c70548148178677470c70524d25078177470a48448148478177470a25048125078177470a48424d48478177470a25024d24d78177470a48448124d78177470a25048148178177470a48424d48178177470a25024d25078677670c48448148478677670c25048125078677670c48424d
def part4 : List Nat := readTables 55 0x2dc54253e5341201261205425375342d62dc2d65425375341202dc1205425375342d61262d65425375341201261265425375342d62dc1265425375341202dc2dc5425375342d61262dc54253753412012612053e5375342d62dc2d653e5375341202dc12053e5375342d61262d653e53753412012612653e5375342d62dc12653e5375341202dc2dc53e5375342d61262dc53e53753412012612053e5385342d62dc2d653e5385341202dc12053e5385342d61262d653e53853412012612653e5385342d62dc12653e5385341202dc2dc53e5385342d61262dc53e53853412012614e78677670c70145945978677670c70114e15f7a779570e70346a46a7a779570e70315f15f77470e70b70546a46a77470e70b70515f15578177470a70546046078177470a70515515979f79170246446046479f79170215946015979f79170246415546479f79170215915515579f79170246446015579f79170215946046079f79170246415546079f79170215915514e78e78d70645945445978e78d70614e45414e78e78d70645914945978e78d70614e14914978e78d70645945414978e78d70614e45445478e78d70645914945478e78d70614e14915e7a779570e7034694697a779570e70315e15e78670c70770346946978670c70770315e15f7a779570e46a46946a7a779570e15f469
def part5 : List Nat := readTables 47 0x8b59759e04504304159708b59e04504304108b59709204504304159708b09204504304109259759e04504304109208b59e04504304159e59709204504304159e08b09204504304108f59b5a504604404259b08f5a504604404208f59b09904604404259b08f09904604404209959b5a504604404209908f5a50460440425a559b0990460440425a508f09904604404212054253e5375342d62d654253e53753412012053e5385365342d62d653e5385365341201265425375355332dc2dc54253753553312612654253e5375342dc2dc54253e53753412612054253e5372d62dc2d654253e5371202dc12054253e5372d61262d654253e53712012612654253e5372d62dc12654253e5371202dc2dc54253e5372d61262dc54253e5371201261205425375332d62dc2d65425375331202dc1205425375332d61262d65425375331201261265425375332d62dc1265425375331202dc2dc5425375332d61262dc54253753312012612054253e5342d62dc2d654253e5341202dc12054253e5342d61262d654253e53412012612654253e5342d62dc12654253e5341202dc2dc54253e5342d6126
def part6 : List Nat := readTables 7 0x4bc7b17657672664ba2667b17657674bc2644bc7b17657672662642647b17657674bc4ba2647b17657672664ba4ba7b17657674bc2644ba7b1765767266264
def part7 : List Nat := readTables 55 0x2627af7644b84b525a4b87af7642624b525a2627af7644b825f25a4b87af76426225f25a25f7af7644b84b54b025f7af7642624b54b04b57af7644b825f4b04b57af76426225f4b025f7af7644b84b525a25f7af7642624b525a4b57af7644b825f25a4b57af76426225f25a25a7af7644b84b54b025a7af7642624b54b025a7af7644b825f4b025a7af76426225f4b04b07af7644b84b525a4b07af7642624b525a4b07af7644b825f25a4b07af76426225f25a2647b57b17657674ba4ba7b57b17657672642667a079278f4bc4ba4bc7a079278f2664ba2667a079278f4bc2644bc7a079278f2662642647a079278f4bc4ba2647a079278f2664ba4ba7a079278f4bc2644ba7a079278f2662642667b57b17654bc4ba4bc7b57b17652664ba2667b57b17654bc2644bc7b57b17652662642647b57b17654bc4ba2647b57b17652664ba4ba7b57b17654bc2644ba7b57b17652662642667b57b17674bc4ba4bc7b57b17672664ba2667b57b17674bc2644bc7b57b17672662642647b57b17674bc4ba2647b57b17672664ba4ba7b57b17674bc2644ba7b57b17672662642667b57657674bc4ba4bc7b57657672664ba2667b57657674bc2644bc7b57657672662642647b57657674bc4ba2647b57657672664ba4ba7b57657674bc2644ba7b57657672662642667b17657674bc4ba
def part8 : List Nat := readTables 55 0x45679215a14b10410615a7a04654571041064657a015a45710410615a7a046514c1041064657a015a14c10410614c7a046545710410614c7a015a4571041064577a046514c1041064577a015a14c1041062627ae7647634b84af4b87ae7647632624af2627ae7647634b82594b87ae7647632622592597ae7647634b84af2597ae7647632624af4af7ae7647634b82594af7ae7647632622592667b57b17657674bc4bc7b57b176576726625e7b37667624b44ae4b47b376676225e4ae25e7b37667624b42584b47b376676225e2582587b37667624b44ae2587b376676225e4ae4ae7b37667624b42584ae7b376676225e2582617b27624b74b14ae4b77b27622614b14ae2617b27624b725b4ae4b77b276226125b4ae2617b27624b74b12584b77b27622614b12582617b27624b725b2584b77b276226125b25825b7b27624b74b14ae25b7b27622614b14ae4b17b27624b725b4ae4b17b276226125b4ae25b7b27624b74b125825b7b27622614b12584b17b27624b725b2584b17b276226125b2582587b27624b74b14ae2587b27622614b14ae2587b27624b725b4ae2587b276226125b4ae4ae7b27624b74b12584ae7b27622614b12584ae7b27624b725b2584ae7b276226125b2582627af7644b84b54b04b87af7642624b54b02627af7644b825f4b04b87af76426225f4b0
def part9 : List Nat := readTables 55 0x1715b45aa16f10410617117b5aa16f1041065aa5b417116f1041065aa17b17116f10410616f5b45aa5a810410616f17b5aa5a810410616f5b41715a810410616f17b1715a81041065a85b45aa16f1041065a817b5aa16f1041065a85b417116f1041065a817b17116f10410617c5b55ae5ac1041065b517c5ae5ac10410617c5b51755ac1041065b517c1755ac10410617c5b55ae1731041065b517c5ae17310410617c5b51751731041065b517c1751731041061755b55ae5ac10410617517c5ae5ac1041065ae5b51755ac1041065ae17c1755ac1041061755b55ae17310410617517c5ae1731041065ae5b51751731041065ae17c1751731041061735b55ae5ac10410617317c5ae5ac1041061735b51755ac10410617317c1755ac1041065ac5b55ae1731041065ac17c5ae1731041065ac5b51751731041065ac17c17517310410615a7a07924651041064657a079215a10410614b79278f45610410645679278f14b10410615778f46245610410646278f15745610410615778f46214b10410646278f15714b10410614b78f46245610410614b78f15745610410645678f46214b10410645678f15714b10410615a79246545610410646579215a45610410615a79246514b10410646579215a14b10410614b79246545610410614b79215a45610410645679246514b104106
def part10 : List Nat := readTables 55 0x46576f78215a46114c15a76f78246515614c46576f78215a15614c15676f78246546145715676f78215a46145746176f78246515645746176f78215a15645715676f78246546114c15676f78215a46114c46176f78246515614c46176f78215a15614c14c76f78246546145714c76f78215a46145714c76f78246515645714c76f78215a15645745776f78246546114c45776f78215a46114c45776f78246515614c45776f78215a15614c2477a079278f47b46e47b7a079278f24746e2477a079278f47b23a47b7a079278f24723a23a7a079278f47b46e23a7a079278f24746e46e7a079278f47b23a46e7a079278f24723a15379278f45e45610545e79278f15345610515379278f45e14b10545e79278f15314b10514b79278f45e45610514b79278f15345610545679278f45e14b10545679278f15314b10515a7a07924654551034657a079215a45510315a7a079246514a1034657a079215a14a10314a7a079246545510314a7a079215a4551034557a079246514a1034557a079215a14a10317b5b45aa5a81041065b417b5aa5a810410617b5b41715a81041065b417b1715a810410617b5b45aa16f1041065b417b5aa16f10410617b5b417116f1041065b417b17116f1041061715b45aa5a810410617117b5aa5a81041065aa5b41715a81041065aa17b1715a8104106
def part11 : List Nat := readTables 29 0x15776a77746245a45646276a77715745a45615776a77746214f45646276a77715714f45615776a77746245a14b46276a77715745a14b15776a77746214f14b46276a77715714f14b14f76a77746245a45614f76a77715745a45645a76a77746214f45645a76a77715714f45614f76a77746245a14b14f76a77715745a14b45a76a77746214f14b45a76a77715714f14b14b76a77746245a45614b76a77715745a45614b76a77746214f45614b76a77715714f45645676a77746245a14b45676a77715745a14b45676a77746214f14b45676a77715714f14b15a76f78246546145746576f78215a46145715a76f78246515645746576f78215a15645715a76f78246546114c
def part12 : List Nat := readTables 16 0x24877047c4711e01e247c7702484711e01e224877047c23d1e01e247c77024823d1e01e223d77047c4711e01e223d7702484711e01e247177047c23d1e01e247177024823d1e01e224b76d47f4711e01e247f76d24b4711e01e224b76d47f23d1e01e247f76d24b23d1e01e223d76d47f4711e01e223d76d24b4711e01e247176d47f23d1e01e247176d24b23d1e01e2
def part13 : List Nat := readTables 55 0x5cb27d5c02711e01e227d5cb2722711e01e25cb27d2722711e01e22725cb5c05bf1e01e227227d5c05bf1e01e25c05cb2725bf1e01e25c027d2725bf1e01e22725cb5c02711e01e227227d5c02711e01e25c05cb2722711e01e25c027d2722711e01e22715cb5c05bf1e01e227127d5c05bf1e01e22715cb2725bf1e01e227127d2725bf1e01e25bf5cb5c02711e01e25bf27d5c02711e01e25bf5cb2722711e01e25bf27d2722711e01e227e5cc5c35c21e01e25cc27e5c35c21e01e227e5cc2755c21e01e25cc27e2755c21e01e227e5cc5c32741e01e25cc27e5c32741e01e227e5cc2752741e01e25cc27e2752741e01e22755cc5c35c21e01e227527e5c35c21e01e25c35cc2755c21e01e25c327e2755c21e01e22755cc5c32741e01e227527e5c32741e01e25c35cc2752741e01e25c327e2752741e01e22745cc5c35c21e01e227427e5c35c21e01e22745cc2755c21e01e227427e2755c21e01e25c25cc5c32741e01e25c227e5c32741e01e25c25cc2752741e01e25c227e2752741e01e224877f77047c1e01e247c77f7702481e01e224877f47c46f1e01e247c77f24846f1e01e224877f47c23b1e01e247c77f24823b1e01e223b77f47c46f1e01e223b77f24846f1e01e246f77f47c23b1e01e246f77f24823b1e01e223d77076d4711e01e247177076d23d1e01e2
def part14 : List Nat := readTables 55 0x47279379c47c23e23b47279379c24823e23b23b79379c47c47246f23b79379c24847246f23b79379c47c23e46f23b79379c24823e46f46f79379c47c47223b46f79379c24847223b46f79379c47c23e23b46f79379c24823e23b24b7997a447f47947147f7997a424b47947124b7997a447f24547147f7997a424b24547124b7997a447f47923d47f7997a424b47923d24b7997a447f24523d47f7997a424b24523d2457997a447f4794712457997a424b4794714797997a447f2454714797997a424b2454712457997a447f47923d2457997a424b47923d4797997a447f24523d4797997a424b24523d23d7997a447f47947123d7997a424b47947123d7997a447f24547123d7997a424b2454714717997a447f47923d4717997a424b47923d4717997a447f24523d4717997a424b24523d24277076d4764711e147677076d2424711e124277076d47623d1e147677076d24223d1e123d77076d4764711e123d77076d2424711e147177076d47623d1e147177076d24223d1e124877f77047c4701df47c77f7702484701df24877f77047c23c1df47c77f77024823c1df23c77f77047c4701df23c77f7702484701df47077f77047c23c1df47077f77024823c1df27d5cb5c05bf1e01e25cb27d5c05bf1e01e227d5cb2725bf1e01e25cb27d2725bf1e01e227d5cb5c02711e01e2
def part15 : List Nat := readTables 55 0x2d977f77076d12a12312a5445403032e02d92e054454030312a2d912a5445403032e01232e054454030312a1231235445403032e02d912354454030312a2d92d95445403032e01232d954454030312a12312a5445403062e02d92e054454030612a2d912a5445403062e01232e054454030612a1231235445403062e02d912354454030612a2d92d95445403062e01232d954454030612a12312a5443033062e02d92e054430330612a2d912a5443033062e01232e054430330612a1231235443033062e02d912354430330612a2d92d95443033062e01232d954430330612a12312a5403033062e02d92e054030330612a2d912a5403033062e01232e054030330612a1231235403033062e02d912354030330612a2d92d95403033062e01232d954030330612a12315b77f77076d46645846677f77076d15b45815b77f77076d46614d46677f77076d15b14d14d77f77076d46645814d77f77076d15b45845877f77076d46614d45877f77076d15b14d24879379c47c47246f47c79379c24847246f24879379c47c23e46f47c79379c24823e46f24879379c47c47223b47c79379c24847223b24879379c47c23e23b47c79379c24823e23b23e79379c47c47246f23e79379c24847246f47279379c47c23e46f47279379c24823e46f23e79379c47c47223b23e79379c24847223b
def part16 : List Nat := readTables 55 0x12153f3052df2d711e12153f3051292d711e2d753f3052df12111e2d753f30512912111e11e53f3052df2d72d411e53f3051292d72d411e53f3052df1212d411e53f3051291212d42d453f3052df2d711e2d453f3051292d711e2d453f3052df12111e2d453f30512912111e1245413043012da2d52da5413043011242d51245413043012da11f2da54130430112411f11f5413043012da2d511f5413043011242d52d55413043012da11f2d554130430112411f12b5433012e12de2d52e154330112b2de2d512b5433012e11282d52e154330112b1282d512b5433012e12de11f2e154330112b2de11f12b5433012e112811f2e154330112b12811f1285433012e12de2d512854330112b2de2d52de5433012e11282d52de54330112b1282d51285433012e12de11f12854330112b2de11f2de5433012e112811f2de54330112b12811f11f5433012e12de2d511f54330112b2de2d511f5433012e11282d511f54330112b1282d52d55433012e12de11f2d554330112b2de11f2d55433012e112811f2d554330112b12811f12a5445403033062e02e054454030330612a1235445403033062d92d954454030330612312a77f77076d2e02d92e077f77076d12a2d912a77f77076d2e01232e077f77076d12a12312377f77076d2e02d912377f77076d12a2d92d977f77076d2e0123
def part17 : List Nat := readTables 20 0x12953d3053022df2d32df53d3053021292d312953d3053022df11d2df53d30530212911d11d53d3053022df2d311d53d3053021292d32d353d3053022df11d2d353d30530212911d12953f3052df2d72d42df53f3051292d72d412953f3052df1212d42df53f3051291212d412953f3052df2d711e2df53f3051292d711e12953f3052df12111e2df53f30512912111e12153f3052df2d72d412153f3051292d72d42d753f3052df1212d42d753f3051291212d4
def part18 : List Nat := readTables 25 0x4b67b04f64f225c26025c7b44f74f24b24b64b27b44f74f225c4b625c7b44f74f24b22604b27b44f74f225c2602607b44f74f24b24b62607b44f74f225c4b64b67b44f74f24b22604b67b44f74f225c26025c7b04f74f24b24b64b27b04f74f225c4b625c7b04f74f24b22604b27b04f74f225c2602607b04f74f24b24b62607b04f74f225c4b64b67b04f74f24b22604b67b04f74f225c26025c7b44f74f34b24b64b27b44f74f325c4b625c7b44f74f34b22604b27b44f74f325c2602607b44f74f34b24b62607b44f74f325c4b64b67b44f74f34b22604b67b44f74f325c260
def part19 : List Nat := readTables 55 0x24a7734ee4e847e24147e7734ee4e824a2412417734ee4e847e4752417734ee4e824a4754757734ee4e847e2414757734ee4e824a2412547857734f14f04884887857734f14f02543db5da5e53563543525da3db5e53563543523db5da3e63563543525da3db3e63563543523e65da5e53563543523e63db5e53563543525e55da3e63563543525e53db3e63563543523e05df5e83573553535df3e05e83573553533e05df3e93573553535df3e03e93573553533e95df5e83573553533e93e05e83573553535e85df3e93573553535e83e03e935735535325c7b47b04f74f24b24b27b47b04f74f225c25c7b44f74f54f34b24b27b44f74f54f325c2607b47b04f74f24b64b67b47b04f74f22602607b04f64f44f24b64b67b04f64f44f226025c7b47b04f74b24b64b27b47b04f725c4b625c7b47b04f74b22604b27b47b04f725c2602607b47b04f74b24b62607b47b04f725c4b64b67b47b04f74b22604b67b47b04f725c26025c7b47b04f24b24b64b27b47b04f225c4b625c7b47b04f24b22604b27b47b04f225c2602607b47b04f24b24b62607b47b04f225c4b64b67b47b04f24b22604b67b47b04f225c26025c7b04f64f24b24b64b27b04f64f225c4b625c7b04f64f24b22604b27b04f64f225c2602607b04f64f24b24b62607b04f64f225c4b64b67b04f64f24b2260
def part20 : List Nat := readTables 55 0x45d7944ef4e515d1522407a37944ea4e54744747a37944ea4e52402497807714e647d47447d7807714e62494742497807714e647d24047d7807714e62492402407807714e647d4742407807714e62494744747807714e647d2404747807714e62492402467a67a54ef4e747a47a7a67a54ef4e724624677b77a4ec47a47347a77b77a4ec24647324677b77a4ec47a23f47a77b77a4ec24623f23f77b77a4ec47a47323f77b77a4ec24647347377b77a4ec47a23f47377b77a4ec24623f24a7944ee4e94e547e47e7944ee4e94e524a24a7857734ee4e847e47e7857734ee4e824a2417857734ee4e84754757857734ee4e82412417a64ef4ed4e84754757a64ef4ed4e824124a7857734ee47e47547e7857734ee24a47524a7857734ee47e24147e7857734ee24a2412417857734ee47e4752417857734ee24a4754757857734ee47e2414757857734ee24a24124a7857734e847e47547e7857734e824a47524a7857734e847e24147e7857734e824a2412417857734e847e4752417857734e824a4754757857734e847e2414757857734e824a24124a7854ee4e847e47547e7854ee4e824a47524a7854ee4e847e24147e7854ee4e824a2412417854ee4e847e4752417854ee4e824a4754757854ee4e847e2414757854ee4e824a24124a7734ee4e847e47547e7734ee4e824a475
def part21 : List Nat := readTables 55 0x15d7a54ef4e746845d4687a54ef4e715d45d15d7a54ef4e74681524687a54ef4e715d1521527a54ef4e746845d1527a54ef4e715d45d45d7a54ef4e746815245d7a54ef4e715d15215d7a67944e546845d4687a67944e515d45d15d7a67944e54681524687a67944e515d1521527a67944e546845d1527a67944e515d45d45d7a67944e546815245d7a67944e515d15215d7a37944e546845d4687a37944e515d45d15d7a37944e54681524687a37944e515d1521527a37944e546845d1527a37944e515d45d45d7a37944e546815245d7a37944e515d15215d7a34ea4e546845d4687a34ea4e515d45d15d7a34ea4e54681524687a34ea4e515d1521527a34ea4e546845d1527a34ea4e515d45d45d7a34ea4e546815245d7a34ea4e515d15215d7944ea4e546845d4687944ea4e515d45d15d7944ea4e54681524687944ea4e515d1521527944ea4e546845d1527944ea4e515d45d45d7944ea4e546815245d7944ea4e515d15215d7a64ef4e546845d4687a64ef4e515d45d15d7a64ef4e54681524687a64ef4e515d1521527a64ef4e546845d1527a64ef4e515d45d45d7a64ef4e546815245d7a64ef4e515d15215d7944ef4e546845d4687944ef4e515d45d15d7944ef4e54681524687944ef4e515d1521527944ef4e546845d1527944ef4e515d45d45d7944ef4e5468152
def part22 : List Nat := readTables 52 0x15d7a67a54ef4e74684687a67a54ef4e715d15d7a37944ea4e54684687a37944ea4e515d15d7a67944ef4e54684687a67944ef4e515d1527a67a54ef4e745d45d7a67a54ef4e71521527a37944ea4e545d45d7a37944ea4e51521527a67944ef4e545d45d7a67944ef4e515215d7a37944ea46845d4687a37944ea15d45d15d7a37944ea4681524687a37944ea15d1521527a37944ea46845d1527a37944ea15d45d45d7a37944ea46815245d7a37944ea15d15215d7a67a54ef46845d4687a67a54ef15d45d15d7a67a54ef4681524687a67a54ef15d1521527a67a54ef46845d1527a67a54ef15d45d45d7a67a54ef46815245d7a67a54ef15d15215d7a67944ef46845d4687a67944ef15d45d15d7a67944ef4681524687a67944ef15d1521527a67944ef46845d1527a67944ef15d45d45d7a67944ef46815245d7a67944ef15d15215d7a67a54e746845d4687a67a54e715d45d15d7a67a54e74681524687a67a54e715d1521527a67a54e746845d1527a67a54e715d45d45d7a67a54e746815245d7a67a54e715d15215d7a64ef4e746845d4687a64ef4e715d45d15d7a64ef4e74681524687a64ef4e715d1521527a64ef4e746845d1527a64ef4e715d45d45d7a64ef4e746815245d7a64ef4e715d152
def part23 : List Nat := readTables 2 0x6566b26af6ae65329f6566b26af6ae29c29f
def part24 : List Nat := readTables 55 0x6316ad6b03f93f63f13f66ad6b063162e6293f66ad6b03f962e62962e6ad6b06313f662962e6ad6b03f93f66293f66ad6b063162e3f13f66ad6b03f962e3f162e6ad6b06313f63f162e6ad6b03f93f63f13f16ad6b063162e6293f16ad6b03f962e6293f16ad6b06313f66293f16ad6b03f93f66296296ad6b063162e3f16296ad6b03f962e3f16296ad6b06313f63f16296ad6b03f93f63f13fa6af6b363263062b6326af6b33fa63062b3fa6af6b36323f862b6326af6b33fa3f862b3fa6af6b36326303f36326af6b33fa6303f33fa6af6b36323f83f36326af6b33fa3f83f33f86af6b363263062b3f86af6b33fa63062b6306af6b36323f862b6306af6b33fa3f862b3f86af6b36326303f33f86af6b33fa6303f36306af6b36323f83f36306af6b33fa3f83f33f36af6b363263062b3f36af6b33fa63062b3f36af6b36323f862b3f36af6b33fa3f862b62b6af6b36326303f362b6af6b33fa6303f362b6af6b36323f83f362b6af6b33fa3f83f329c6b16ad6ac6536566536b16ad6ac29c65629c6b16ad6ac65329f6536b16ad6ac29c29f29f6b16ad6ac65365629f6b16ad6ac29c6566566b16ad6ac65329f6566b16ad6ac29c29f29c6b26af6ae6536566536b26af6ae29c65629c6b26af6ae65329f6536b26af6ae29c29f29f6b26af6ae65365629f6b26af6ae29c656
def part25 : List Nat := readTables 7 0x3f96ad6b063162e6296316ad6b03f962e6293f96ad6b06313f66296316ad6b03f93f66293f96ad6b063162e3f16316ad6b03f962e3f13f96ad6b06313f63f1
def groups : List (List Nat) := [part0,part1,part2,part3,part4,part5,part6,part7,part8,part9,part10,part11,part12,part13,part14,part15,part16,part17,part18,part19,part20,part21,part22,part23,part24,part25]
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
def x320 : List Nat := [188677,19333,184582,180550,19270,16750]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox320 : options 320 = x320 := by decide +kernel
def x264 : List Nat := [156484,152452,55684,156421,155917,148357,51589,18829,152326,151822,53542,148294,51526,147790,18766,49510,17254]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox264 : options 264 = x264 := by decide +kernel
def x328 : List Nat := [189252,185220,56196,189189,188685,181125,52101,19341,185094,184590,53550,181062,52038,180558,19278,49518,17262]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox328 : options 328 = x328 := by decide +kernel
def x208 : List Nat := [124228,120196,87940,124165,123157,116101,83845,18325,120070,119062,86302,116038,83782,115030,18262,82270,17758]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox208 : options 208 = x208 := by decide +kernel
def x272 : List Nat := [156996,152964,88452,156933,155925,148869,84357,18837,152838,151830,86310,148806,84294,147798,18774,82278,17766]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox272 : options 272 = x272 := by decide +kernel
def x336 : List Nat := [189764,185732,88964,189701,188693,181637,84869,19349,185606,184598,86318,181574,84806,180566,19286,82286,17774]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox336 : options 336 = x336 := by decide +kernel
def x216 : List Nat := [120708,116613,119070,116550,115038,18270]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox216 : options 216 = x216 := by decide +kernel
def x280 : List Nat := [157508,153476,121220,157445,155933,149381,117125,18845,153350,151838,119078,149318,117062,147806,18782,115046,18278]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox280 : options 280 = x280 := by decide +kernel
def x344 : List Nat := [190276,186244,121732,190213,188701,182149,117637,19357,186118,184606,119086,182086,117574,180574,19294,115054,18286]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox344 : options 344 = x344 := by decide +kernel
def x288 : List Nat := [153988,149893,151846,149830,147814,18790]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox288 : options 288 = x288 := by decide +kernel
def x352 : List Nat := [190788,186756,154500,190725,188709,182661,150405,19365,186630,184614,151854,182598,150342,180582,19302,147822,18798]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox352 : options 352 = x352 := by decide +kernel
def x360 : List Nat := [187268,183173,184622,183110,180590,19310]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox360 : options 360 = x360 := by decide +kernel
def x137 : List Nat := [90893,50573,86798,82766,50510,50006]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox137 : options 137 = x137 := by decide +kernel
def x201 : List Nat := [123661,51085,119566,115534,51022,50014]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox201 : options 201 = x201 := by decide +kernel
def x265 : List Nat := [156429,51597,152334,148302,51534,50022]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox265 : options 265 = x265 := by decide +kernel
def x329 : List Nat := [189197,52109,185102,181070,52046,50030]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox329 : options 329 = x329 := by decide +kernel
def x145 : List Nat := [87436,83341,86806,83278,82774,50518]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox145 : options 145 = x145 := by decide +kernel
def x209 : List Nat := [124236,120204,87948,124173,123669,116109,83853,51093,120078,119574,86814,116046,83790,115542,51030,82782,50526]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox209 : options 209 = x209 := by decide +kernel
def x273 : List Nat := [157004,152972,88460,156941,156437,148877,84365,51605,152846,152342,86822,148814,84302,148310,51542,82790,50534]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox273 : options 273 = x273 := by decide +kernel
def x337 : List Nat := [189772,185740,88972,189709,189205,181645,84877,52117,185614,185110,86830,181582,84814,181078,52054,82798,50542]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox337 : options 337 = x337 := by decide +kernel
def x217 : List Nat := [120716,116621,119582,116558,115550,51038]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox217 : options 217 = x217 := by decide +kernel
def x281 : List Nat := [157516,153484,121228,157453,156445,149389,117133,51613,153358,152350,119590,149326,117070,148318,51550,115558,51046]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox281 : options 281 = x281 := by decide +kernel
def x345 : List Nat := [190284,186252,121740,190221,189213,182157,117645,52125,186126,185118,119598,182094,117582,181086,52062,115566,51054]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox345 : options 345 = x345 := by decide +kernel
def x289 : List Nat := [153996,149901,152358,149838,148326,51558]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox289 : options 289 = x289 := by decide +kernel
def x353 : List Nat := [190796,186764,154508,190733,189221,182669,150413,52133,186638,185126,152366,182606,150350,181094,52070,148334,51566]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox353 : options 353 = x353 := by decide +kernel
def x210 : List Nat := [124181,83861,120086,116054,83798,83294]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox210 : options 210 = x210 := by decide +kernel
def x274 : List Nat := [156949,84373,152854,148822,84310,83302]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox274 : options 274 = x274 := by decide +kernel
def x338 : List Nat := [189717,84885,185622,181590,84822,83310]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox338 : options 338 = x338 := by decide +kernel
def x218 : List Nat := [120724,116629,120094,116566,116062,83806]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox218 : options 218 = x218 := by decide +kernel
def x282 : List Nat := [157524,153492,121236,157461,156957,149397,117141,84381,153366,152862,120102,149334,117078,148830,84318,116070,83814]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox282 : options 282 = x282 := by decide +kernel
def x346 : List Nat := [190292,186260,121748,190229,189725,182165,117653,84893,186134,185630,120110,182102,117590,181598,84830,116078,83822]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox346 : options 346 = x346 := by decide +kernel
def x290 : List Nat := [154004,149909,152870,149846,148838,84326]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox290 : options 290 = x290 := by decide +kernel
def x283 : List Nat := [157469,117149,153374,149342,117086,116582]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ox283 : options 283 = x283 := by decide +kernel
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
private def gS (st k sh : Nat) : Nat := (((1 <<< (st * k)) - 1) / ((1 <<< st) - 1)) <<< sh
private def dSt : Nat → Nat → Nat → Nat × Nat
  | 0, s, a => (s, a)
  | f + 1, s, a => let x := s % 32; bif Nat.blt x 31 then (s >>> 5, a + x) else dSt f (s >>> 5) (a + 31)
private def dM (c s : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat → Nat
    | 0, _, _, acc => acc
    | k + 1, st, p, acc =>
      let q := dSt 32 st 0
      let np := p + 1 + q.2
      go k q.1 np (acc ||| (1 <<< (np - 1)))
  go c s 0 0
def nn0 (a b c e r : Nat) := (dM 220 0x21414214142141421414214142141421414214142141421414214142140e5140e5140e5140e5140e51413310133101331013310133100d6100d6100d6100d6100e22c0e22c0d32814200952009520095200952008f5008f500940149401494014940148e02c8e02c8e02c8f2014f2014e01554280b3280ad580ad580b3010cd028cd2816d2816d01180) + (dM 110 0xba5e8b42e97a2d2345ba345e8ba2d0ba2e9745e8ae5d1748e8ba2d0ba2e97a2e8ba2e8ae2ea345ba345d1745b9748e8ba2d0ba5e8ba2e8ba2ba2e8d1745ba345e8ba2e8a3)*a + (dM 55 0x1ad4fe1f87f4d37e1fd0ffd4fee6ff41fb7faa1ffa9ff5ad1fe1fb7f4d37e1fd1bf3ff543fdbfd6b47f87e1f9ff46fc3f0fe87f87ef)*b + (dM 55 0xfc3fd6b4df87fad1ffa9fdcdfd03f9fe81f87fa9fdc1f87e7fe83f6fc3f0ff5a6fe87f87e1fe83f0fc3f3ff41fb7fa3fe87fe8ffd07f5)*c + (gS 33 55 24)*e + (r <<< 1815)
def nn1 (a b c d e r : Nat) := (dM 604 0x21414214142141421414214142141421414214142141421414214142141421414214142141421414214142141421414214142141421414214142140e5140e5140e5140e5140e5140e5140e5140e5140e5140e5140e5140e5141331013310133101331013310133101331013310133101331013310133100d6100d6100d6100d6100d6100d6100d6100d6100e22c0e22c0e22c0e22c0e22c0e22c0e22c0e22c0d3280d3280d3280d3281420095200952009520095200952009520095200952009520095200952008f5008f5008f5008f5008f5008f50094014940149401494014940149401494014940148e02c8e02c8e02c8e02c8e02c8e02c8f2014f2014f2014f2014f2014e0154e0154e01554280b3280b3280b3280b3280b3280b3280b3280ad580ad580ad580ad580ad580b3010d3010d3010d3010cd028cd028cd028cd2816d2816d2816d2816d0118d0118e2141421414214142141421414214133101331013310142009520095200940149401494280b3280b3010c6) + (dM 151 0x7fe8ff3fc3fa1ffa3fcff0fe87fe8ff3fc3f3fc3f0fc3f0fc3fa07e7fe83f3ff41f9fe7f87e1fb9bf0fe8df87f46fc3f3fc3f0fe87fe8ffd1fe7f87fa0fc3f0fc3f0fcff0ff41f87e7fb8ffd1ffa3fdbf0fc3f0fc3f0fe81f87edf87e1fb9bfa37e1f9fe1f87f43ff47f9fe1fe83f0fcff0ff41f9fee0fe7f0fc3f0fc3f0fe81fb7e1f87ee9fc3f0fe8df87fa0fcff0ff47f87e1f87e1f87e1f87e1f87e1f87e1f87e1f87e1f87e3)*a + (dM 151 0x1a6fc3fa1fe1fe9bf0fe87fb7e1f87e1f87e1fb8ffd1fe7f87f46ff5a6ff4df87e1fd03f3fc3fa1fe7fd0ff6fc3f0fdcdf87e1fe8ffd37e1fd0ffa1ffa3fdbf0ff41fe83f6ff5ad4fe1f87e1fb8ffd1fe7f87f49fc3fa07e7f87f49fc3f0fdcdf87e1fe9bf0fe87fd27f0ff41fe9bfd1fe1fb8ffd1fe7f87e7f87f40fcff3fdcdf87e7fd0ff3fc3fd07e7fea87fe8ff3fc3fd07e7fd1bf0ff47f87e1f87e9)*b + (dM 151 0x1feb47fea7f0fc3f0fc3f0fe9a6fc3fa1fe1fe9bf0fe87f9ff40fe7f0fc3f737fad37fa0fc3fd4fe1f87faa1fe7fd0ffd07f3f87fad1ffa0ff53f87ee3ff47fea7fa07edf87f4d37e1feb4df87f43fdbf737f46ff4df87faa1fe7fd0ff6fc3fd68ffd37ee3ff47fb7f40fc3f3ff5a6fc3fa1ffa6fe8dfe8ff0fe87f9fe1feb47fe8ff0fc3f0ff4df87f43ff4dfe8ffa1fe7feb47f87ef)*c + (dM 151 0x7e1f87e1f87fa0ff5a3ff4df87fad1ffa6fc3fd68ffd4fe1f87faa07edfd03f6fe81fcfe1f87f40ff47f87fa3fc3fd4fe1fb83f0fc3f0fc3f9fc3fa68ffd1ffa9fdc1f87edf87e1f87fad37e1feb47fe9bf0fe8dfd03f3fc3f0fc3fd1fe1fe83f0fc3f0fc3f0fcff0ff47fe83f0fc3f6ff47f87fad1ffa6fe8dfd03f3fc3f0ff41f87e1f9ffa3ff41f87edf87fad1ffa6fe81f9fe1fe83f0fcffd07f5)*d + (gS 33 151 24)*e + (r <<< 4983)
def nn2 (a b c e r : Nat) := (dM 224 0x21414214142141421414214142141421414214142141421414214142140e5140e5140e5140e5140e51413310133101331013310133100d6100d6100d6100e22c0e22c0e22c0d32814200952009520095200952008f5008f5009401494014940148e02c8e02c8e02c8f2014e01554280b3280b3280ad580b3010cd028ce214142141421413310142009401487) + (dM 56 0x1fe7fd0ffd1fe7f87e7f87e1fd03f0fcff3ff546fc3f3fe87f9ffa0fc3f0fe87fb7e1f87f46fdcdf9ff43fcffd07e7f87e1f87e1f87e1f87e1f87e1f87e3)*a + (dM 112 0x5a2e850fd6e8e8ba2ba345b8ba5e8b45d23a2d1742d0a7f95d1a2dcb0fcb45d0b42ea345d1745ba2e2e97a2d234287e5745cb0fcb45d0b48d16e2e97a2e8b45e8b42e97a2e8b45e8a9)*b + (dM 56 0x7e1fe83fd68ffd37fad4ffaa07e1fcff40ff47fe83f0fe7fa683f6fc3f0ff5a6fe87f87e1fe83f0fcffd37fad07e7fe9bfd683f3ff55)*c + (gS 33 56 24)*e + (r <<< 1848)
def nn3 (a b c e r : Nat) := (dM 220 0x21414214142141421414214142141421414214142141421414214142140e5140e5140e5140e5140e51413310133101331013310133100d6100d6100e22c0e22c0e22c0e22c0d32814200952009520095200952008f5008f50094014940148f2014f20154280b3280b3280b3280ad580ad580b3010cd2816d2816e2141421414214133101420094280a6) + (dM 55 0x1ffa3fcff0fe87f9fe7f87e1fd03f3ff4dfb9bf0fc3f3fe87f87e1f87e7fea87fb7e1f87f46ff47fe8ff74fe1f87f46fc3fd1fe1f87e1f87e1f87e3)*a + (dM 55 0xd37e1fd0ff6fc3f0fdc7f9ff46ff4dfd0ffa1fedfe83fd68ff6ff5a6fc3f71fe7f9ff46ff47fe8ff71fe7f9ff43fcffd50ff3ff47f87e9)*b + (dM 110 0xba2d16e8d16e8d0b45d0a1f968ba14ff2ba2e8b9745e9745ba2e2e8ba8ba345ba2e2e8ba8d0b45e8b45d0ba5d1742e8ba2e8a1f9745a2e85d2e8ba1745d143f2d1742e9742e8af)*c + (gS 33 55 24)*e + (r <<< 1815)
def wordNv3 (j : Nat) : Nat :=
  (bif Nat.ble j 895 then
  (bif Nat.ble j 447 then
    (bif Nat.ble j 191 then
      (bif Nat.ble j 63 then
        ((0x9a5cb4d025d522caa90378989e4d04b8f619ca906e85082c4c4ba6838a7b06e54852c0833a1425d1325c8984b9ec371521b90212e85179c2825cf63027b037811c540825cce06e0071472fc0b947142c654e3286728970588cdc0430e312e7292e39425c2c1b8e020a71979b8c25c2c30216037701c538025c2806e0025c247c0920970790184812e1e36f120bcc9012e3c5b01e04b8080dc01ab600fb704fc0826e581212e00226 >>> (j*21)) &&& 0x1fffff)
        else
        (bif Nat.ble j 127 then
          ((0x7112e38825c1c1b8180dc6faf337c25c1c3020e037897c0c4825cee2ca770379509e4484b92019c7706e8f082ca84ba2438a9006e3b852c5433a3c25d2a25c9504ba40370ee1b91512e8f179c7825d20302900378a9c545425d1e06eecf81760e28a0ca9e450cec12e14119bc0861e425cec25c7604b8a0371e0414f22f37904b8a06045006ef038a7804b8c80ddd1f02e825c74c063a04b9d2dbce82f37404bba56c1d212e20037 >>> ((j-64)*21)) &&& 0x1fffff)
          else
          ((0x7784b8b46045a06f0ff818784b9b8594dc06f1c13c8789721c338dc0dd231058e09743c7150e0dc6e0a59106748c4ba384b91c0974386e1b83724425d232f39184ba1c6050e06f2238a9104ba780ddebf02f51c51b1953e4a19ea25c362337f10c3e44b9ea4b8f50971b06e3f8829f25e6f90971b0c08d80ddfc714fe0972601bb9ae59cc12e181650c01bb884f1cc25c0e0ce0c03737c415c425ce61c507037060295be3f8df12e >>> ((j-128)*21)) &&& 0x1fffff)))
      else
      (bif Nat.ble j 319 then
        (bif Nat.ble j 255 then
          ((0x3401bc604f21825c7d0ce340374804163025d0c1c53e8371a02964a19d2012e8c12e46025cfa1b8680dc92897480bce4012e7d1813e81bc94e2a4a12ea60376f5cb37825c142ca0a0376e89e3784b80e19c0a06e6e965374715ba25cde1c503837028295bafc4dd0970386e0283700f4b40703776fc0bb425c522ca290377989e3b44b85a19c2906e77882bcc4b9da38a2d06e14852bbc7f1de25cf325c7984b8b4370521b8ef5e6 >>> ((j-192)*21)) &&& 0x1fffff)
          else
          ((0x9384bd06bfe83147410976e5cb37025c0c2ca060376e1cc370971b838adc12e0309e0181b9b928e0614a0305281acd9d5f02ea097118b288c0ddd6278ea12e1206708c1b9d6594eb1c5758973a8714480dc230a575bf13ac25c481b8230dc1252d0900ddedf02f60971e8b28f40ddf4278f612e238670f41b9fa20afa12e7b0e291c1b87a14afd1fc7e8973e8971f412e470dc1e86e3f5799fa12e471812381bc33e061812e68165 >>> ((j-256)*21)) &&& 0x1fffff))
        else
        (bif Nat.ble j 383 then
          ((0x6f8e2c1425e0c12e720373981b9500dcaa06f2b13c488670b01ba3e20aee0977a04bcac25c5806ef10978f84b8d00dd2206f09286318fe4a48621012f3a1739404bc2425cc606f3a0979484b9900de070193c6478084bcf0af67812f030978a09e1f0338320dd0b1057384bb9025e2812e190377084bc2c25c2a06e7c037979432507f2624312e0979e8b9cc025e5e12e940379e84bcc425d2a06f2780ca0323c9825e8057b40097 >>> ((j-320)*21)) &&& 0x1fffff)
          else
          ((0x7e8e2cb025e5a12eac0375681ba580dd2e06f1913c3f0670f81ba4220af70977d84bc6425c7c06eff0979084b9340dcfc06f3e0976e92e43425e1c12eb90376ebd59a40dcd406f3ab969a84bcd825d6606eef1c58d04bc6c25d5406eab0373f81ba000de3a278880ce1f837490415f012efc0978e84b8fc0de0012f240972701ba200de0e50c531fc8b90c41025e722e7160978384b94c0de7212f170972b01bc4025e2212eb8037 >>> ((j-384)*21)) &&& 0x1fffff))))
    else
    (bif Nat.ble j 639 then
      (bif Nat.ble j 511 then
        ((0xe01c3813502407048f6d241d30f1b18904f03c5981e2da00c0e001abe00fd704fb6826e68139c801038a14882fc52a846c3429475f889d0a3d684829428b05f86750a256844b8bf293a11cc50912d7e2cabf0375f8372fc296846034212ea104bafccaa84769421c5a1451afebfd7f59142ac8a15340029a1b85e73f0976e46caf00dc0d5ff3bf819d84bbac9726412f330975a01bbadead4e06ea80379cdcb4dc25e7012eb2037 >>> ((j-448)*21)) &&& 0x1fffff)
        else
        (bif Nat.ble j 575 then
          ((0x7109fb883383a20edf1070e85437c7f43a1c0df7300781c44bdb4ee19d12105420b34a84fe5419c841078f083a102a22a19e840e06381c45535112070ecf6d140b2bb06a9e48d42806e7909e3c0cf1e041c2f0387826a0e00e1d1edae83a674b633a09e1d2b30e95b41101c4d2e695219d34105658b344c4fe2619ccb10785083b2c2a20419ecb0e04281c409350bc0700073072fb6858595ca354e346a0b03738c4f1c0678e020e >>> ((j-512)*21)) &&& 0x1fffff)
          else
          ((0x8c09fc60338d620f201073585449433cd61c0a403892a6a3000e1bd7340a0ce6f082830599ba27edd0ce06083b74b3018150074076ea5c030381dbeda290ce768828c0599e627ef30ce18083bbc41c60150ef1fd180703bdcc06e0710ff6d3706743c414de2cd1c13f8e0671bc41e4620e6f0a8910679bc3818a071224d44c01c3d7db46c2caf51aa7ca350d81b9f2278fe33c7f1070ec0e1fc9a850038735cd060339cc20a1d166 >>> ((j-576)*21)) &&& 0x1fffff)))
      else
      (bif Nat.ble j 767 then
        (bif Nat.ble j 703 then
          ((0x9e280cf05dd6e06e600388a09fc503383c19f0b1070f01c32c0e10c0712f46a9789e4c4cf27a2eeca03893b6349878680a03401775e81bb080e283607418a76e5cd018339b820a081666e1cdb70a4c1020e064ad6e2f30202a011676eaf6d118673a84144c2cceb13f7586709841dd6598260a812203bad2e04c1c0f6f6d1e8673d8414802ccfa13f7d06710041dfa20e400a87e8fe900381fae604f038867b69a033a1820a6b166 >>> ((j-640)*21)) &&& 0x1fffff)
          else
          ((0xa1565afe9b17f59942acca15360029b010070080700321eb600e0116073bf6d6a01c090f3d98070cd0389cfb6b480e1a0070d10388c89fc643388219f211072081c1ac0e14a070d7038039e79b00e0da0713af6d6981c3380e19e0711d13f8e86710833e4820e420383781c3180e20e8d50713c8b99e4e45dd16070d60383a81c1d80e25627f2b0ce19867c7c41c66070840386401c4251aa122792933c9d0bbb100e206d8d011e1 >>> ((j-704)*21)) &&& 0x1fffff))
        else
        (bif Nat.ble j 831 then
          ((0x6583844c33e142cab0037810e9c28e6cca06f024d72c01b801b51cbf9ae510572936b8cf05c627ee51d670149b8ce6c2e06ee04d70801b8009a891f9a4813c241820f1b14903ac3c63c241cd8140dc789ae04037006b7803dbc13f9a09c4104dce0040dd7e8eb425e66d838508d8d7e95b4254f5faeed090857edfadb0cf6d81c2fd1da8419cbf63da11cdd085ce84c5f421056d8b3508c128435542598a1187d09d75b7606dbacb >>> ((j-768)*21)) &&& 0x1fffff)
          else
          ((0x4701bbd7f35ea20af526d7c9e0be44fdea3acfe2937c9cd8e80ddfc9ae49037735ce3983383a19ee6107710fe0741c1c419edf1656f9508680ddbefb60d037897e6c483390819f12107950fe2101c25419f1e1655181bc5474e3c736820378aa6b9c00ddd9f9aec10576136bc8f05e427eec1d678149bc8e6c5c06ef04d71501bba3f35d0278e830474b62ba0759d2c78e839b0f81bba535c4206f34b9c9a06732c33e6820f131fc >>> ((j-832)*21)) &&& 0x1fffff)))))
  else
  (bif Nat.ble j 1343 then
    (bif Nat.ble j 1087 then
      (bif Nat.ble j 959 then
        ((0x120e9bae75c4a06ef6fcd7b06710033dec20efa1fc200383e833dfa2cafd2a12181bbf5f6c8c06f0cfcd860671ac33e1820f181fc3583846033e402ca7a037928e9c80e6d1806f254d74c81bb7ae71bc19c0c0cf6f083b747f0180e0dd0cf038e9b7675c1606eedfcd768670c033dda20ef31fc180383cc33dde2caef2a11881bbbdf6c4e06f0ffcd878671bc33e1e20f1c1fc3783847033e462ca81037910e9c8ce6d2406f224d7 >>> ((j-896)*21)) &&& 0x1fffff)
        else
        (bif Nat.ble j 1023 then
          ((0x4501c1740dce806edf26a2e01bcac7f25619f1f1651c81c20c0de127830913f8409fca4a4e7419cc30383101ba740de06d8b0113f9e28017c0e1aa070590378a0fe45033e162ca130383301bcbcf065e27f2e13f98949cf433992070a20375781bc9db164c27f405006081c3640e13606f41b05a0bae3680e1b9738dc0ce04067b7041c0c542dc2946e0fe82143810608dc38a006d33abf35d419c260cf75083bac7f04c0e0eb0cf >>> ((j-960)*21)) &&& 0x1fffff)
          else
          ((0x4fe5b6d1ddb6609422f35f90536d4d5b6528bf3986da8736cb31b6b98bf6656da6b50833e8427f425945f950d087597e85ebf6fca1083afc9aa844dabf3f8a1362afec15b74dcdbacda1566d0a9b97f4dcbfacea15670029b8108813bfcd12082ad40ddd734139fcd5881bbf49a94006f191fc8c867c84594a20708d03703882ae80ddbb3413afcd779351e40de3a3f91d0cf920b29480e12606f073c18389fc104fe2e527390ce >>> ((j-1024)*21)) &&& 0x1fffff)))
      else
      (bif Nat.ble j 1215 then
        (bif Nat.ble j 1151 then
          ((0x89067a40596242ca8f0ce8f0cf4a8a4e2a3ab1e39a8aa6c0a3f2dd820eec1fc191b0bc8339d82caf02ca790cf3b0a4de03aaf239a7826c083f2dd020ee830374b7dba0679d2b2ce839a74a6c2a6cf26819e7b1659a0b299c33a1433d13293810eac28e6a049b0006760b7e5b9441dca3f81436171867394595c0594e319e72949b80755c6734e04d8000ea803e9805f9648107241818f1bec9033c3c596241cd0f136001a9400fcd >>> ((j-1088)*21)) &&& 0x1fffff)
          else
          ((0x1efe59000e1ec19e471657b0b2bf4b71fa33cfa293347e5c3033cfa2cb0c1655306748067a30527251d5901cd495360156780c0386f06781c595bc2cadd40a6e91a8a7f2c60070ed0cf168b2bb4595de5b8ef19e799499bbf2e1e19e87165878b2a7833a4633d1c293910eac8ce6a449b036fcb7a883bd47f0986c2f90ce7a8b2bf8b29f233cf52937f0eabe4e69fc9b018b3c0e81c39833c1c2cae61656f96e37c679c452677fcb >>> ((j-1152)*21)) &&& 0x1fffff))
        else
        (bif Nat.ble j 1279 then
          ((0x2201b9280ddba6e6b3fcb778671e00dd102caf80ce2281b92c0dcac6c3070ce820672c88ccb606e710376f8671680dd222caee0ce1a81b8ac0dcc86c3090ce840672cc8ccc206e9c0375bb322dcfe0ae06eb60373e0b2b9c3383606e110374a9b0cbc33a5c19cb82335081bab80dd7acc8bd3f84d01baec0dd7ff96bf9fe5fb7daf80dc0d678dc0cf041360204f9b83f8dc1650066d08ff2c4c070ea0cf120b2ba8595d6814eb235 >>> ((j-1216)*21)) &&& 0x1fffff)
          else
          ((0x741cc8891e197676cb06f428b317833e1419f131652f038428674bc2ed0a3992f23c001aac39f261c06f0e0ceb94338246c4e30cf0911ab8c674242ece33990923c00fe4c9019e482cb01b1692067406a6e4839901a3c00083401f4201f9300d9dafd1057e3f8db1d55f981b6ce657e9b1422cca1401509285b620edb8026d93636d0c2842cadb234a10fe508fe28560a00ace6e582ad3f2dd66e6b2fcb7e86727c0dcfc2caf70ce >>> ((j-1280)*21)) &&& 0x1fffff))))
    else
    (bif Nat.ble j 1599 then
      (bif Nat.ble j 1471 then
        (bif Nat.ble j 1407 then
          ((0x1b8b33bc33de62caef2db778cebbdf64dff266f06f628b326033e4619f1c1654c03848c675302ed233994c23c0efe4c760de3b19d7a867140d89f219e502357c8ce9405d9f2732504780ed9d8741bc1e2ccdf0cf710b2b7cb6dbe33adf7d9427c9a101bd8e2cc890cf8f067ca8595120e11e19d448bb478e65128f02ff93178378bc675d819c38362790678e08d5e433a38176791cc8e11e045f26e80cf741658898b5d033a22537 >>> ((j-1344)*21)) &&& 0x1fffff)
          else
          ((0x75883bacea5a5f26a51666e883b74ea5a7f26c6166459b13487f5902ccc4362698fe983e4cbe468d55f56a9fca18599946c4d61fd617c9b048d1b2bead93f96d581b6a7f5b4df60806f6e2b7370c0801a2026f9313037bad101d64d6eb16575cea903e4c800de4f1667e867be8595fa5b6fd19d7ebec9afe4cd60dea416660067c8033e302cac0070900ceb005da40732c04780659d8301bdba880dd26b6e8b2b7675461f263006f >>> ((j-1408)*21)) &&& 0x1fffff))
        else
        (bif Nat.ble j 1535 then
          ((0xf89e0854d03e670214745859b2c0338ca2ca580ce328371601b8ca278581733299c1611d02ff1c171650819505c1b8204661713c080b985cce0208e8006a702fc70144140a602046c2028370149a808c560513c0229a014ce0088e8001aa007fe007e380366cbf1d5a1302d089ae84d38bf1d4a1400d09bed7ec0abf1066d8ceafe0057e4d8db26ba13c95088d5b60dedb3026db7dd0ac0d7f596dba6c00565b71101b9606d4f93 >>> ((j-1472)*21)) &&& 0x1fffff)
          else
          ((0x5867374415ba87add26a6ece88c7e386219c271651383709c9e04e2782777540fc7204339242ca8e0ce490372381b9242788e1734919c2391d075f1c3a165249950e81b8924663a13c248b98e8ce0928e81ab360d0670345941a0dc0d2780689e035dd547f1ca30ce410b29c0339040dc7006e4109e1c05cd0467070474177c70b8594546542e06e151198b84f0542e62e3381523a07fe383e20a1f30110b6107c1b83e4d42162b >>> ((j-1536)*21)) &&& 0x1fffff)))
      else
      (bif Nat.ble j 1727 then
        (bif Nat.ble j 1663 then
          ((0x23052a34595ba74cb3f8e13852a4c594bbf1c5d1652d8b29d0ca9623f80d0a5418b298be38c42ca611654e9952cc7f0b2d84572335b2fa2d8fe0cc2caa2f8e510b2a845955e654b81fc4db612688cd76be8bb3f85f57fafa7e97cdf2dcc3b6e0ce3715adb860200ca912fc7094339d620aeb43d759353ae74487f1c430ce230b29181b88c4f04613c233ba9ebe38f419c8c1654c8672301b9320dc8c13c4c8b9a30ce1328e80bb36 >>> ((j-1600)*21)) &&& 0x1fffff)
          else
          ((0x761c53c9799e44b8ec2f37825c3b1085e4cfaf0970747f6ba1799d3798e84b874d4f3a19f5d32e10a1c59a12e44d08614cfb0297072ff6b94e29c6bcce325c72979b812e1ca842e367d704b800281c91fda485e61e5e61212e07953c4867d1e4b8003afc01fda0054f04ff6d090be84ad74226aa134cd0874d7effd424d4a1301509ffa8498cbf2ca5fb982fcc057edf342aff5fd34002b21b8278dc43d6e57fad7e39d674cb1f8e >>> ((j-1664)*21)) &&& 0x1fffff))
        else
        (bif Nat.ble j 1791 then
          ((0x93210d0281e80cfa004b8a0ff6d0718db8970dca076e7f6babfb5d6714eb8427512e3affb5edfdafd25c7b12e3f4bcdf4842fdf56867f6c80716184b9184219033ec965c1ba714dd8426f12e000bcdbbfdaedfed7792e3b4971de5e6f342177fab43ffb64638b0f25c8e210c8d9f6452e0f5fed7a9c53e5799f24b8f52f37f25c3d5085f2cfafe9706f92e398971be5e6e24216ffab44bfb63c38b1225c95210c799f62b2e0ecfed >>> ((j-1728)*21)) &&& 0x1fffff)
          else
          ((0xa1503d0af32852e142b35a175fd092e284f5742cfaa11c5509c52858c742fed00210ccffb671fdb1925c8c8973dc4ba4238b36fed8e92e4744b9f025d241c583af341c972084b9174b89c979cac9725625cee12e8f8e2c2579a124b90825c94a5c4e8bce07799014219e503cf19f6284b91412e7389742c7165ebcd2f25c9712e4c52e27a5e727bcc >>> ((j-1792)*21)) &&& 0x1fffff))))))
def spanNv3 (j : Nat) : Nat :=
  (bif Nat.ble j 159 then
  (bif Nat.ble j 79 then
    (bif Nat.ble j 31 then
      (bif Nat.ble j 15 then
        ((0x1a00e3800000000000000000000000000000001a002800000000000000000000000000000000100404000000000000000000000000000000000e2082000000000000000000000000000000000f0386000000000000000000000000000000001c2050000000000000000000000000000000000ffff8000000000000000000000000000000001d041000000000000000000000000000000000108040000000000000000000000000000000001c824000000000000000000000000000000000224000000000000000000000000000000000003b4000000000000000000000000000000000001f80000000000000000000000000000000000007fc000000000000000000000000000000000001f80000000000000000000000000000000000000 >>> (j*151)) &&& 0x7fffffffffffffffffffffffffffffffffffff)
        else
        ((0x100100800000000000000000000000000000001cbfe38c0000000000000000000000000000003900410000000000000000000000000000000062db00000000000000000000000000000000007bfefee0000000000000000000000000000000f61d8d00000000000000000000000000000001cbbdae80000000000000000000000000000003900140000000000000000000000000000000062a0000000000000000000000000000000000081100000000000000000000000000000000000fddfff80000000000000000000000000000001fbbe0000000000000000000000000000000003a49ffe000000000000000000000000000000074900000000000000000000000000000000000755dbf80000000000000000000000000000000ea8000 >>> ((j-16)*151)) &&& 0x7fffffffffffffffffffffffffffffffffffff))
      else
      (bif Nat.ble j 47 then
        ((0x4d0016800000000000000000000000000000008c00080004000000000000000000000000000110400008080000000000000000000000000001cf7977a00000000000000000000000000000039e9d07478000000000000000000000000000072001000000000000000000000000000000000e08000040000000000000000000000000000008400220000000000000000000000000000000104000202000000000000000000000000000000e2000041000000000000000000000000000000c200036280000000000000000000000000000100000044000000000000000000000000000001c8000044000000000000000000000000000001e000c000000000000000000000000000000003a0080400000000000000000000000000000001c000e07 >>> ((j-32)*151)) &&& 0x7fffffffffffffffffffffffffffffffffffff)
        else
        (bif Nat.ble j 63 then
          ((0x5b9c01ee170000000000000000000000000000b03b021d8ac00000000000000000000000000160040402000000000000000000000000000001f9dd9a000000000000000000000000000000030300218280000000000000000000000000000502002008000000000000000000000000000002cbce8079e00000000000000000000000000005900048000000000000000000000000000000090a0001450000000000000000000000000000100800040000000000000000000000000000001befeff372800000000000000000000000000037bdf99fe700000000000000000000000000006f5e5fe0000000000000000000000000000000de801740000000000000000000000000000001b2c00341400000000000000000000000000003420000410 >>> ((j-48)*151)) &&& 0x7fffffffffffffffffffffffffffffffffffff)
          else
          ((0x1800c0404064000000000000000000000000001ede607737fc000000000000000000000000003c0ee0c3737800000000000000000000000000781c0186068000000000000000000000000000d38e02a7274000000000000000000000000001a05d04412fc000000000000000000000000003408008020000000000000000000000000000060622640000000000000000000000000000000a002020100000000000000000000000000000100100000080000000000000000000000000001fbcc0ff7e58000000000000000000000000003c1bc1986df00000000000000000000000000078070330034000000000000000000000000000ede007f1700000000000000000000000000001c1cc08e8a680000000000000000000000000038010100008 >>> ((j-64)*151)) &&& 0x7fffffffffffffffffffffffffffffffffffff))))
    else
    (bif Nat.ble j 111 then
      (bif Nat.ble j 95 then
        ((0xe10903a49ffe00000000000000000000000001c21200000000000000000000000000000000024a3481785c58000000000000000000000000048061bd8763400000000000000000000000000900c304f1396000000000000000000000000012018601e070c00000000000000000000000001c213a759dc00000000000000000000000000038420800000000000000000000000000000000708401d4767e000000000000000000000000007e1f006781a000000000000000000000000000c231e348d528000000000000000000000000018463c019e0700000000000000000000000000300c38031c0e000000000000000000000000003961c090bae8000000000000000000000000007013c10981f800000000000000000000000000e0200210000 >>> ((j-80)*151)) &&& 0x7fffffffffffffffffffffffffffffffffffff)
        else
        ((0xa40000100000000000000000000000000000011400001000000000000000000000000000000149c5cc2f11c700000000000000000000000002938b9851d34d0000000000000000000000000520100080040000000000000000000000000008ab0bb0bc20d000000000000000000000000011561761439148000000000000000000000000228020020800000000000000000000000000003f39cf8000000000000000000000000000000070210432acddc0000000000000000000000000e042080000000000000000000000000000000141b7a15dd0000000000000000000000000000283003ab01ffe00000000000000000000000004838c4a6c8804000000000000000000000000090600d4cf360000000000000000000000000007084f9d27fc0 >>> ((j-96)*151)) &&& 0x7fffffffffffffffffffffffffffffffffffff))
      else
      (bif Nat.ble j 127 then
        ((0x240c03017318cc000000000000000000000000424a13322598ac00000000000000000000000084802004080000000000000000000000000000e021081933b5d0000000000000000000000001c0421000000000000000000000000000000002b6038059864000000000000000000000000005019b2cac34140000000000000000000000000a0301855f87c7000000000000000000000000130200000000000000000000000000000000001ecefefc8020800000000000000000000000003d9dfdc07f861800000000000000000000000067e9f00f63d000000000000000000000000000cf5bdff20028000000000000000000000000019eb7bf01de87400000000000000000000000033c0f3a739cdf80000000000000000000000006410000000000 >>> ((j-112)*151)) &&& 0x7fffffffffffffffffffffffffffffffffffff)
        else
        (bif Nat.ble j 143 then
          ((0x6c3c8000000000000000000000000000000000a2000004000000000000000000000000000001211489a48924f8000000000000000000000002420100080200000000000000000000000000043fcbc03ce1d0000000000000000000000000087c171e718fafc0000000000000000000000010c08000000000000000000000000000000000210a94850d42b80000000000000000000000004210000a0004000000000000000000000000007e1cece409238c000000000000000000000000fc39d9c00000000000000000000000000000018440000000000000000000000000000000000301429a990464c00000000000000000000000060280000000408000000000000000000000000ab4000150000000000000000000000000000012062288b90921 >>> ((j-128)*151)) &&& 0x7fffffffffffffffffffffffffffffffffffff)
          else
          ((0xc000630800cd8a0000000000000000000000016a80000a80000000000000000000000000000289f6e417e0000000000000000000000000000513ec076f93b3e000000000000000000000000a20d42ec227680000000000000000000000001441a85d84400fc00000000000000000000000288010010020000000000000000000000000004a000002000000000000000000000000000000900a61242893760000000000000000000000012000c6081107fc00000000000000000000000240018c0fddf00000000000000000000000000480031800001ff00000000000000000000000084252828aa521c000000000000000000000001084000110000100000000000000000000000020304a5ac88d0c00000000000000000000000040608000000018 >>> ((j-144)*151)) &&& 0x7fffffffffffffffffffffffffffffffffffff)))))
  else
  (bif Nat.ble j 239 then
    (bif Nat.ble j 191 then
      (bif Nat.ble j 175 then
        ((0xf30d7be9d50000000000000000000000000001e61af7d000edfc000000000000000000000003cc17e05c782c800000000000000000000000079803ce78773bb000000000000000000000000e45db827700100000000000000000000000001c8bb039efde8e00000000000000000000000038021080000000000000000000000000000000700420e7970932000000000000000000000000e00840072ef632000000000000000000000001b500e00d1806400000000000000000000000034b12b0dc38e4680000000000000000000000069605403860c80000000000000000000000000c36980000000000000000000000000000000018010c71c54899400000000000000000000000300218e20033728000000000000000000000006003f03819e01a >>> ((j-160)*151)) &&& 0x7fffffffffffffffffffffffffffffffffffff)
        else
        ((0xfffffffffffffe000000000000000000000001ffffffffffff00000000000000000000000003fffffffffff000000000000000000000000007fffffffff8df6000000000000000000000000ffffffffff0000000000000000000000000001ffffffffe1f8f0000000000000000000000003ffffffffc00f00000000000000000000000007ffffffc000000000000000000000000000000ffffffc7ffe3f0000000000000000000000001fffffe0ff9fc00000000000000000000000003fffff3dfffc9d0000000000000000000000007ffffe1bff8d90000000000000000000000000ffff8007f00000000000000000000000000001ffe0f80f9e0640000000000000000000000003ffc1f01f33c800000000000000000000000007e0739e4000000 >>> ((j-176)*151)) &&& 0x7fffffffffffffffffffffffffffffffffffff))
      else
      (bif Nat.ble j 207 then
        ((0x1c537684ee008200000000000000000000000038a6e0e3dffc71c00000000000000000000000700421e79714d3000000000000000000000000e00840472ff8e3000000000000000000000001c01080800000000000000000000000000000037839ede7490000000000000000000000000006f073dbc0007ff800000000000000000000000c63a91290000c30000000000000000000000018c750000000186000000000000000000000002c34840351052140000000000000000000000058680006a00802800000000000000000000000947ed905f4800000000000000000000000000128fd00fbe07ffe000000000000000000000002503889f0a4ff00000000000000000000000004a07113e14981f80000000000000000000000094002004080000 >>> ((j-192)*151)) &&& 0x7fffffffffffffffffffffffffffffffffffff)
        else
        (bif Nat.ble j 223 then
          ((0x30400000030800032000000000000000000000007b01a0000e14003100000000000000000000000900a00002140011000000000000000000000001f8380003860019000000000000000000000001fffffffffffffe000000000000000000000003ffffffffffff00000000000000000000000007ffffffffff800000000000000000000000000fffffffffe2fbe000000000000000000000001ffffffffe01e78000000000000000000000003ffffffe0000000000000000000000000000007fffffc3ffe7e0000000000000000000000000fffffc77fe2eba000000000000000000000001ffff000fe00000000000000000000000000003ffc1f01f383a00000000000000000000000007c21fa0b8f0644000000000000000000000000f840778f0fddc5 >>> ((j-208)*151)) &&& 0x7fffffffffffffffffffffffffffffffffffff)
          else
          ((0x2400050000000000001400001400000000000036c7e54fe61a7b7fae000000000000000000006d800a800000000001280000280000000000001205000000004850000000000000000000000000c0008000000000000a00a008080000000000007e00e000000000000b00a00c0800000000000003f380000000398000032000000000000000000018800000000c800001a000000000000000000000f30d3dbfd7b0a77af09ba00000000000000001e61a00000161400061000000000000000000030020c0c2100000000000000000000000000001fe3c7e7bdfe7bfffe6ff000000000000000003c060e0c620000000000000000000000000000198500000098a00018800000000000000000000fc7070c64fceecdffff8000000000000000001f8e0e18c80000000000 >>> ((j-224)*151)) &&& 0x7fffffffffffffffffffffffffffffffffffff))))
    else
    (bif Nat.ble j 287 then
      (bif Nat.ble j 255 then
        ((0xdb0000a8fce000e0028e600c04cbfffe000001b6000150000001c00500001808000000000002400000028000020000200000000a04000000037b6cdf80780003db783c75fbf7e18670000006f6000fa5ff0007803a7f00f06fd7efe000000c4800000940000a0000a00000002410000000091800148000000600480000c080000000000006d8db1f80000017edf80252fb8000000000000db0003f1570002c03f2f005875c56760000001b6000002a000058000500000000a08000000002400014000000100140000204000000000000006cdfad7f9fe3c362bdf47807f4607000000000c09008500000000000a10000e100200000000120742000000041c2000000000001c000000001b6153f380fc7000000fce000ff8000000000036c2a00000000b0a0000000000000 >>> ((j-240)*151)) &&& 0x7fffffffffffffffffffffffffffffffffffff)
        else
        (bif Nat.ble j 271 then
          ((0xa28a0000000000008a00000000000000000000a28a1b60927e2ae08a5fb01a00abe140af1001451436c124fc55c114b00fc1c1561c3158c8028a280002480000022801200002804000000000fc00380380c0c203c181c3193c33b37cdfe001f80070070181840000000000000000000000028a00da40e84308aa1e838588a0c880000380051401b000000799543c0003df47b37e00000000c324601b520c2003186d2620331ac832de0001860120360a1e61985090aa698a2359893400030c02406c143cc00001b15ec00067f003780006180000d80079801803603d8180c7e196f00003f00700703fce03f1c1c3e63f3bbc8000000007e00e00e060620000000000000000000000000fc01c01c0c0000fc7070c00fceec0ffff8000006d836c007e000070b00701f81c01f8e0 >>> ((j-256)*151)) &&& 0x7fffffffffffffffffffffffffffffffffffff)
          else
          ((0x30c00348149854ace03c180000028319028cd0618006902000000000000000000000320001a0a02184348648c000c884ad2c00d295d800084140430800000000019108000001800000001081450006c0c09308541547848050a15100e148228a000d80001e00182a8f0d80f001e31e01998501248348848e855c448a12e8bc494597159d8a0249000109000000890024000090080000000c30ffdb06dfa800003fe17e8003fc3c0000001861fe000dbe01f9c07e02f81cc7e07197fffc30c300920000000000000000000000000000001f8000e00e018182198286c7a9d853bd784dd03f0001c01c0303040000000000000000000000618602480000000000000000000000000000003cf3c36c7fcfcfdfcc34000002c28000c2000079e786d8ff9f9fb80001edfeb8003bd600dd >>> ((j-272)*151)) &&& 0x7fffffffffffffffffffffffffffffffffffff)))
      else
      (bif Nat.ble j 303 then
        ((0xc30000900d80f0a0c3c060e0c6228322368d2f860001201b01e14180000000001d1ecdfd1a5f0c0001893600c12930014c0c153a159974929e180000006c0780066000181802747b37e0617c0030c812192352a7330504855300066000121800619024000000000000000000000cc0002428a28ff6ddb6150002afff585000000000000051451fedb800007e755ffe000731f9dd81fff8a28a00db0920a8fcea80e2828e63f3bb340001451401b6124151f9d501c5051cc0000007fffe8a280000248000002a000a00003001000000043080a25824c0006640a30b00321581c001e708610140000000000c814000000400000000c20a28a0000000000000a800000000000000000012480a12c1212a17390a1844a198a309325fbfa4901400024200000214008800014010000000 >>> ((j-288)*151)) &&& 0x7fffffffffffffffffffffffffffffffffffff)
        else
        (bif Nat.ble j 319 then
          ((0xfffffffffffffffffffffffc0f8ffff8f3ffcdfffffffffffffffffffff800001fff0007fc03ffffffffffffffffc000000000000000000007fffffffffffff8007fffffff807ffff800000ffffffffffff00ff0ffffffc0f8ff07803f1c1ffffffffe00000001ffff80000000000000003fffffc003ffc00003ffc0ff0003fc1e0000007f861806dfdb000a879817ec0147d038002820ff0c30000fb63f007f3003dbf07fa5f75c0637f8a28bdb636c00541eebf80000094000014003f14517b6c000fc01fdd7ff6ff5c017dc001ec7e000070070060604000000000000000000000fc0000e00e003fc07f30d3d80d0b05f0530785f80001c01c0001801e61a7b7faf600ee1e0367cf3c036c3fe3f3f380fc7070c64000000000079e7806d87fc7e7e700000000001f9dd9bffff >>> ((j-304)*151)) &&& 0x7fffffffffffffffffffffffffffffffffffff)
          else
          ((0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00007ffffffffffffffffffffffffff80000000000 >>> ((j-320)*151)) &&& 0x7fffffffffffffffffffffffffffffffffffff))))))
def expandN : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x =>
    let h := wordNv3 (x % 2048)
    (spanNv3 (h >>> 12)) + (expandN n (x >>> 11) <<< (h % 4096))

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
def decE (d s : Nat) : Nat × Nat :=
  bif Nat.beq (s % 2) 0 then ((d >>> (13 * ((s >>> 1) % 256))) % 8192, s >>> 9)
  else ((d >>> (13 * ((s >>> 1) % 1024))) % 8192, s >>> 11)
def dec5 (d lcp p0 p1 p2 p3 p4 s : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  let r0 := bif Nat.ble lcp 0 then decE d s else (p0, s)
  let r1 := bif Nat.ble lcp 1 then decE d r0.2 else (p1, r0.2)
  let r2 := bif Nat.ble lcp 2 then decE d r1.2 else (p2, r1.2)
  let r3 := bif Nat.ble lcp 3 then decE d r2.2 else (p3, r2.2)
  let r4 := bif Nat.ble lcp 4 then decE d r3.2 else (p4, r3.2)
  (r0.1, r1.1, r2.1, r3.1, r4.1, r4.2)
def decLcp (d : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _, _, _, acc => acc
  | k + 1, p0, p1, p2, p3, p4, st, pos, acc =>
    let r := dec5 d (st % 8) p0 p1 p2 p3 p4 (st >>> 3)
    let blk := r.1 + (r.2.1 <<< 13) + (r.2.2.1 <<< 26) + (r.2.2.2.1 <<< 39) + (r.2.2.2.2.1 <<< 52)
    decLcp d k r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2 (pos + 65) (acc + (blk <<< pos))
private def sfD : Nat := 0x51ea8c541e962353a8e945ca0e4b89a6105a596429a0ccb1e8214079cd8e547124190e6906a3932f71770f2c3064a5a47929e911312a389144873327986d0f861340b1628ad68123e715a0ac079f3ce144d0348073a51444a044bc3a71724f1c3dc49ca4d91f08294ff285d42290a4f9a20945091848198f13d491431d20253ea7fd2c020013e857a2939cb0e2e5be38d16fd1cc6002f1a3b8ff45e03bd1344c224e83b79e44bd08f24009d2c96e45320f9cf8e7e3d71e6085c29a3df128857d4308e050922dccbea2747a28751de5f12de96d8fa07c23cf1cecfe24422699fb0eb853a4019c888a475a2b21fa93d883f3d80bdcdf44d737b12d0df62af37a0ab854a2a40fe0f6433619910c0f7879625007d03991f690b4482250f248933e2224511e7b52ad10091488a644f2260f063f42948fcd12475245022687cc4792598e546fc3762738e0495e3a03900c705e22701248b005f41db0c9872c36264b32507e88601f42200e1480c373305175888a42e0e190bc37a88943ea1d883829d14889c42460c41500a502640b530b17950a83914151c6c5e669034721411168152efa04c6fe4b12400d14e267373959c309ee6873299978d0264c2bfa7f4a9c9fb4fb1f74ec65d52649da89e66f54639c589261820a51de0ed87653419d64f105003ab8e10a847d72ac9f84faa74f1a81f70e9a9f73c49c605ec4d416808d83901a22701068dce6f91300fa83741960c20600de48c33e4903480688429d9ee90c05653db109c7de3e92839428f1a7513c81e3c6b02ff3788b2c1702df05b20d0a328700f8a1188881f01dc1824c0a5cb2051848f0c4a42679bac8b845b37e9c9ce6830317e24710dc8442a0a030e4649524c1784e649f91ad0d64e9034b2940d2868033d2819e9c83a4b543c1d610fe7a641c21a47aa3d43c61d6ce988744250ba4df83094328ea06e04f827aa7b93d29e74ed928c9a48632b495a8ba68e32ed95dc67e33e1960cac5ae7d13a188f84828e12a690b082a4181fd95e07f288128294107a63901741c7cdbc42d435218908e8e83c59de53f89f83e197d91945f746e232cbcc3dd1e728409b438d1b39460e3a48821e9c78de64c53a2926c8e02ea3920bf8c3886b2e09ce089a420228a37543e8ba434208107c3833aa0d48f627c711208884ac2553ef15ed11a7411240b345ce7073f312ec94e8d5326a19867650637b90dd0b274237519e109c6661391618c1e7973069878db45a02ce9d786de9e13c991248b454c3de124098826211521448261b83411920ebe7353731c103021b9242105c6c82d624d1708b809ed19512f4f8c33c1c70e291185c4120105890c1ef4882484f5a6493de908847e6ed34e19891065c339c8a204e8655343236ca127b80cf8724b4259e374198cd36411443215c7007304361d40f2a71c43b971cb8c29331c18d46d03544369768980772298947d0f45d83ca1cb4bea8cc3aa91c88de431402a010e0a7082930afc556532290214897c77f3bf2160f548552fe97e8eec49225f88e844c4ae1b61ff901a78a3bd8c906244ab39e146cfce70d2a514e0ecc76931b98d0fb07db2718db88ee7402979eb8e8e7af296122490a7be1b6856828c7b93f221ece6272e43f1720eac8e425515509c87753909ce90b688a42e221cf9e51d2ab1fd4e1e48f42421691d28d83fb1f30e4c4c2159244c82840038a886c9228ff1168b108e850b27e12b49587c139e9c388e65572619514c6c6330c885f4b947532aa9d10f6474628e17647e44043749840bf844c21c277cddc6dd4f5a7c069235b
def seqfives0 : Nat := decLcp sfD 65 0 0 0 0 0 0x12ae65fbf95c146fd56bf17c146fd56bf06f4fcad570d5aa97e546fd56951bf4e8d3f55afc5f19c255ccbf7f0cab997e57a7e5694ab98e553997efe570d5aa97ebe1ab4a9f8af546aa2ab4a9d5aa97e57aa33bd3f2b4af5254fc72abf3bd47e56ab8aad28d54756954bf3a356af8ce6606d3cc6dbfc5b05dffa6cbf8570bd51aa9204d5a54fc8fedac363532bb73d1f447be535f5d71e4369e67f2b863bf2a3aaeb6ce3f4d96b5f82d8e39aed8e2d8455a54fc741bd51aa8af54677a92a7e3a35c6f546aa548d5a54fc556953ab4a3551c6f8db527364046b8d2bb73d19c465ac35f5d718c4618beead547175f0daec6b7286d7635b6b2e2db57a939b9022cc578ab14e28889f137ed12e248 0 0
def fives0 : List (List Nat) := nseq 0 5 65 seqfives0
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
def l0chunk0p5 : List Nat := net0.pack5 (nseq 0 5 20 seqfives0)
def l0chunk1p5 : List Nat := net0.pack5 (nseq 100 5 20 seqfives0)
def l0chunk2p5 : List Nat := net0.pack5 (nseq 200 5 20 seqfives0)
def l0chunk3p5 : List Nat := net0.pack5 (nseq 300 5 5 seqfives0)
def layer0 : List Nat := [l0chunk0p5,l0chunk1p5,l0chunk2p5,l0chunk3p5].flatten
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem matches0 : net0.pack5 fives0 = layer0 := by
  have hsplit : fives0 = [nseq 0 5 20 seqfives0,nseq 100 5 20 seqfives0,nseq 200 5 20 seqfives0,nseq 300 5 5 seqfives0].flatten := by decide +kernel
  rw [hsplit, Net.fl5 net0]
  simp only [layer0, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem verified0 : Certified 0 cards0 net0 fives0 [] layer0 :=
  ⟨good0, lookup0, rises0, enum0, ⟨okCells0,okMasks0,okColors0,okLike0⟩, all5_0, matches0⟩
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
def seqfives1 : Nat := decLcp sfD 421 0 0 0 0 0 0x2012c7e20140258fc8f87e140927c0f89c410889f138821413e1f85024336d5ca794d974289d258fc404e6587f591f138224c2dc9b0947c4e33e1f8508f912c7e67c87e140927d3c07c4e20920104401113e2710428b1040258fc402804110044500963f090b054127920183a274804b34020880901138826808822008927104284804b092c56008041100447607c3f0a048260f860e89d259f0403b4202720822134181f0fc281214b3e0807627c3f0a11f0fccf90fc2812098a59f0404967c34b47c100ed083c04020880222804110120104d0110440111d8a72082213160b044f24e410449390469c9041109a0c1e0e080091dcf00e0402ee4bb920fe6f0a06c5bcb8812b15426bb8183079c684b1f848894a71042255a52c7e1223f091569e0a710422482112250f6d02012c403b13e27050262804b1011f0502656e4f89c14240100edd833564d3492b7534667f614ce5030f73ee5d3835fac455aab31335cfb996bf55aab373a100963f1009f1388248041100444f89c410a0a012c7e47c3f0a048500966804110120104d011044011240258487627c4e34e410448f89c67c3f0a11f0fccf90fd1fc2812098a72082249c8234e4820884d062963f1011f0fc2847c8963f33e43f0a04892c40696121d91f0fccf90fc2867c87e82812098f0500822024044e209a7208d01104401124e208509008268088220340441420088ec9390469c9041134e47f0a04c9390469c9041134e48241109a0c1e2fe140906c450241b3c090044984a45fc28127503025480e64cc77361ccb0feb39798a185b957229beafb452986e55cc15f681558aaf12ff448954bd92ed86aadda2ab0c2dc9b097232e4223552e3e5bcb50804b1f8804f89c41240208802227c4e20850500963f23e1f850242804b340209a59f040480413404411004490096121d89f1382247c4e33e1f8508f87e67c87e140904c52cf82024b3e1a5a3e080768414b1f9a59f04047c3f0a11f2258fccf90fd200281224b3e1a5a3e080d2d200243b23e1f99f21f850cf90fd050241324b3e1a5a3e080d2d1f108076841e0a01044048089c41340441100449388214240209a0220880d01105080223b24e089a7050260f1800a049d2300140910a048367812008930948cb39627871a500963f23e27104900966808963f340208808f89c68087c89c41340441100448f89c67c3f33e44e208509009668087c8963f33e43f0a048900966804134044b441101a0220a10044d0112c243b23e2719f0fccf91382267c89c87e1433e43f4140904c8f912c7e69687e2033e43f0a19f225a1fa0a048d2d0810487667c87e828824131e120227104d011044068089c8828401134e4410a1a0220a102088ecd39045050260f22008930a140906c850246288241b3c110044c81044984a4180d095e203b420cad4be260c38b0be5f0c1e10e24305822f7834ab088d54b7040048e1cb820024952c0c4a901b7f37850e14bf9bc285d30107c4e209259f080553940258fc939045c2a554617fafd94f296518706e0484a86508800a049d22e080091dc5c1007001409138200dc120024773c08a049d2ea2983797102561a434205922de5c40937970dbd17102562aa741bfafb93f277641fcde1427f0a048362fe140910a049d2ea17f378509fcde6fe8de140d95452ba9dea2a1228127490a048c51049d2ea298001be8824dc992862b7494cdec38100bb92e970201772a4342049c0805b822017725dc913e45f27e67c8be57ba2154868409521a0d10ca446840b253a9c0a4341e02bcffca6c7496f4012ba55436dc7a024bc95927246478c0579a9d9806f2a7d25753ad2bcaf255437d043e1c100773c0bf9bc364e06f3b954690d0d8131d81bba5591bd02702b2f14b2874a18ac9657f94daf54569fe4b287521a29b5eadd7ec579c8b43b82e7070401dcf02fe6f0d9381bcee551a4343604c2fe6f0d938200dc0de77270401b82401dcf04e08fe6f37f46f0d9b82379dcaa548686c1521a0e911a1b0263b1d40acbc52ca1d3fe53722643b73095d2aa1b6e27015e90b20db78 0 0
def fives1 : List (List Nat) := nseq 0 5 421 seqfives1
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
def l1chunk0p5 : List Nat := net1.pack5 (nseq 0 5 20 seqfives1)
def l1chunk1p5 : List Nat := net1.pack5 (nseq 100 5 20 seqfives1)
def l1chunk2p5 : List Nat := net1.pack5 (nseq 200 5 20 seqfives1)
def l1chunk3p5 : List Nat := net1.pack5 (nseq 300 5 20 seqfives1)
def l1chunk4p5 : List Nat := net1.pack5 (nseq 400 5 20 seqfives1)
def l1chunk5p5 : List Nat := net1.pack5 (nseq 500 5 20 seqfives1)
def l1chunk6p5 : List Nat := net1.pack5 (nseq 600 5 20 seqfives1)
def l1chunk7p5 : List Nat := net1.pack5 (nseq 700 5 20 seqfives1)
def l1chunk8p5 : List Nat := net1.pack5 (nseq 800 5 20 seqfives1)
def l1chunk9p5 : List Nat := net1.pack5 (nseq 900 5 20 seqfives1)
def l1chunk10p5 : List Nat := net1.pack5 (nseq 1000 5 20 seqfives1)
def l1chunk11p5 : List Nat := net1.pack5 (nseq 1100 5 20 seqfives1)
def l1chunk12p5 : List Nat := net1.pack5 (nseq 1200 5 20 seqfives1)
def l1chunk13p5 : List Nat := net1.pack5 (nseq 1300 5 20 seqfives1)
def l1chunk14p5 : List Nat := net1.pack5 (nseq 1400 5 20 seqfives1)
def l1chunk15p5 : List Nat := net1.pack5 (nseq 1500 5 20 seqfives1)
def l1chunk16p5 : List Nat := net1.pack5 (nseq 1600 5 20 seqfives1)
def l1chunk17p5 : List Nat := net1.pack5 (nseq 1700 5 20 seqfives1)
def l1chunk18p5 : List Nat := net1.pack5 (nseq 1800 5 20 seqfives1)
def l1chunk19p5 : List Nat := net1.pack5 (nseq 1900 5 20 seqfives1)
def l1chunk20p5 : List Nat := net1.pack5 (nseq 2000 5 20 seqfives1)
def l1chunk21p5 : List Nat := net1.pack5 (nseq 2100 5 1 seqfives1)
def layer1 : List Nat := [l1chunk0p5,l1chunk1p5,l1chunk2p5,l1chunk3p5,l1chunk4p5,l1chunk5p5,l1chunk6p5,l1chunk7p5,l1chunk8p5,l1chunk9p5,l1chunk10p5,l1chunk11p5,l1chunk12p5,l1chunk13p5,l1chunk14p5,l1chunk15p5,l1chunk16p5,l1chunk17p5,l1chunk18p5,l1chunk19p5,l1chunk20p5,l1chunk21p5].flatten
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem matches1 : net1.pack5 fives1 = layer1 := by
  have hsplit : fives1 = [nseq 0 5 20 seqfives1,nseq 100 5 20 seqfives1,nseq 200 5 20 seqfives1,nseq 300 5 20 seqfives1,nseq 400 5 20 seqfives1,nseq 500 5 20 seqfives1,nseq 600 5 20 seqfives1,nseq 700 5 20 seqfives1,nseq 800 5 20 seqfives1,nseq 900 5 20 seqfives1,nseq 1000 5 20 seqfives1,nseq 1100 5 20 seqfives1,nseq 1200 5 20 seqfives1,nseq 1300 5 20 seqfives1,nseq 1400 5 20 seqfives1,nseq 1500 5 20 seqfives1,nseq 1600 5 20 seqfives1,nseq 1700 5 20 seqfives1,nseq 1800 5 20 seqfives1,nseq 1900 5 20 seqfives1,nseq 2000 5 20 seqfives1,nseq 2100 5 1 seqfives1].flatten := by decide +kernel
  rw [hsplit, Net.fl5 net1]
  simp only [layer1, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem verified1 : Certified 1 cards1 net1 fives1 [] layer1 :=
  ⟨good1, lookup1, rises1, enum1, ⟨okCells1,okMasks1,okColors1,okLike1⟩, all5_1, matches1⟩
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
def seqfives2 : Nat := decLcp sfD 707 0 0 0 0 0 0x150ca1505d0be714fca14f5f3d3b14e69ba4542269ad3342283f10121a7590241204033f11d9d47811fa3d29e5024840c6090d3ac8120902019f88ecea3c08fd1e94f2812420290d3abd478240921a7560403348713ac8120ad47811fa02019f8808066048067e23b5a8f03d44f023f47a93ca04927aaf4d1ba79b8664693ca069e8a0490818cc41a8f023f47a9409e503e5a634bc0100cfc4774b468a954c6b7a068a954c6b1d15a1e8a954c4d29a2a53d14a5531ac8c4862b7a3cc13ca04908118180225909a5c184b08f2325813ca049080b0044b21314f2812493ca069e8a049081185802259260089b02089642697078309611e461612c23c984b06c28b08f23258d414adf4245726d08c7bd4c6b5a8231ef531ac518f7a98918f79a319dea63590282c08b520914a693bc7442a941017fbe3a4ac5c2c1115292f9d12c18aabf7c20141604472340c456301488281036380401ca05ae552670622b180a4414081b1c09890c5640a0b021218acc14081b23115985810604622b30505998a15a058c05246243305021a1a02a0206c700803826bd2269db20500a0b022384141604278bbc60a0b30540b022391a8c005058105a2c044ef2d8fe7bc41e4c50081a18acb343c50c56656816297681cbc0ca627924cc486467609890ccc502c6008770b2b4e7dc4e2691bdfec3dd53053ac4690a397304c51fed2f1378a3b46deda392f67c8f5dcdb209e502484053ca0492612c23c93ca06ca627a2812420461612c23c984b06c28b08f2325853ca04924f281a7a281242049e5034f450249a7a282248408c0f1612c23c9a568132612c1b0a2c23c8c4c258361458479b0a2c2479192c6a149081988ac602914f30ad08c4862b23115985810604622b33142b40b180a48c48638040b4980a046243159188acc2c083023115998a15a058c052462431c11890ccc510c566160433142b40b40418198a15a05a180a4cc510d0107008038001ecb8ff23d764e1eabd346f465928a2ef44699e3455dbd13f1235074a22b3578f3c3cdc3323a1ec8450d44ef2d8fb1d09e50248405802259098a79409249e5034f450248408c2c0112c930044d81044b2134b8a7940924c0112c927940de4c4f45024840980226c08225909927940d3d1409269e8a08921023130044d81044b26c08228b2134b83c5a56813350a4840cc45630148a79856846243159218ac364622b181188acc141666285681630148205a4c050231218ac90c561b231158c08c45660a0b33142b40b180a48c4866628862b305059a1a15a0286ccc50ad02c6066285680a816860290401c685a0da129a4c05024f30ad093ca04924f281a7a28124204624315934980da5681324f309a7940c0d13d1409269e8a0892103312191893d180a069e8a0493d444f450449081a18acd810ac2669e8a08928208864607934a30ad0da52d0266c28624635124840cc45630249081988acd250410c50ad02c602924f309a7a30ad0cc4866628862b33142b40b18198a15a05a180a4104d2603694602819890ccc510c566628568163033142b40b43014998a21a15a05a182148200e000082c11152a5cc6c279e3a49184c5bc3004165820280401e2f14ac52072c91a258315963191a8f03467de4beaed0002019a31a0eafd36a0b00a0b02104905058111c58e01416045a88282c088d2c509e615a15296930140c5c9890c568c6981597c5207505016043434041c3b40e5860141668680a1b043b8681d01ee3c3d809fef07b4b0ddf8311827e8410e8490818281036381050581090c5660a040d90282c5240a043434054040d8e01020a0b021218acc14081b20505995a045240a043434054040d8e090c5660a0b30540b021a1a15a02a0206ccad01502c5268680a808836380401c4141604168cfb290394f9302651e69154535e9134ed8a6bd226949af48d35cd2269db2058604908182810363810505810814081b20b020c08c48660a043434054040d8e08c460db0408282c0840a040d9058106046243305021a1a02a0206c704624330505982a05810d0d015010366628168083033144340540441b1c0200e20a0b020b05d19c01c86c8282c08492103050206c9242060a043494104434054040d8e08141660a816043434054040d9a1a02a0220d8e01040a0b30540b021a1a02a0206cd0d01501106c7068680a81680883687008038985e0ec46c10264f913dcc0102f4f5099479a4472816b9544e502d72394099ca40b5caa4ce5328f3489328f1a6583cd22aa190a0b04454a4bf3cc68960c555fcf100a0b02238414160420505982a058111c8d105058108141660a816044710282cc1502c0860a8168088e46a314001604610b19600a0b16ab18200a0b0202041416041688282c0840a0b30540b020b45827005058100e20a0b020b4414160420505982a058105a2c105058108141660a816041690282cc1502c0860a8168082d1609c5400a0b02155cef01604610b042c08c220b02185a0230858cb140f84cb22db2005313ac609dd84c758457822ddd14abd77bb8008c2313cb10502189bbb772014162d5608282c5a40a0b30540b16ab0931d6115e08a19dbb11416c2562c8531d6115a4c758698e56115e094ed452af771661fe76aaed17ceb0ecdaba2957b3a4188ac60291050206c7020a0b020b4414160420505982a058105a2c105058108141660a816041690282cc1502c0860a8168082d1609c414160420505982a058105a40a0b30540b02182a05a020b45840a0b30540b02182a05a020b4c1502d0110b45827150bb12d13a738b82f375eaed17940f84cb22d281f09964eb55da2f481f08d03cc265916d90ce545ef288b5d5ba9dd07368adce3453b874ee94188ac60291050206c7020a0b020b4414160420505982a058105a2c105058108141660a816041690282cc1502c0860a8168082d1609c414160420505982a058105a40a0b30540b02182a05a020b4584e8cb13850282cc1502c0860a8168082d30540b40442d1609c54262431590282c084862b3050206c8c45661604181188acc14166628568163032b408a48c48660a043434054040d8e08c460db20505982a058105a40a0b30540b02182a05a020b45840a0b30540b02182a05a020b4c1502d0110b4582720505982a05810c1502d0105a60a81680885a2c30540b40442d42c138a82e160050581137e6e8 0 0
def fives2 : List (List Nat) := nseq 0 5 707 seqfives2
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
def l2chunk0p5 : List Nat := net2.pack5 (nseq 0 5 20 seqfives2)
def l2chunk1p5 : List Nat := net2.pack5 (nseq 100 5 20 seqfives2)
def l2chunk2p5 : List Nat := net2.pack5 (nseq 200 5 20 seqfives2)
def l2chunk3p5 : List Nat := net2.pack5 (nseq 300 5 20 seqfives2)
def l2chunk4p5 : List Nat := net2.pack5 (nseq 400 5 20 seqfives2)
def l2chunk5p5 : List Nat := net2.pack5 (nseq 500 5 20 seqfives2)
def l2chunk6p5 : List Nat := net2.pack5 (nseq 600 5 20 seqfives2)
def l2chunk7p5 : List Nat := net2.pack5 (nseq 700 5 20 seqfives2)
def l2chunk8p5 : List Nat := net2.pack5 (nseq 800 5 20 seqfives2)
def l2chunk9p5 : List Nat := net2.pack5 (nseq 900 5 20 seqfives2)
def l2chunk10p5 : List Nat := net2.pack5 (nseq 1000 5 20 seqfives2)
def l2chunk11p5 : List Nat := net2.pack5 (nseq 1100 5 20 seqfives2)
def l2chunk12p5 : List Nat := net2.pack5 (nseq 1200 5 20 seqfives2)
def l2chunk13p5 : List Nat := net2.pack5 (nseq 1300 5 20 seqfives2)
def l2chunk14p5 : List Nat := net2.pack5 (nseq 1400 5 20 seqfives2)
def l2chunk15p5 : List Nat := net2.pack5 (nseq 1500 5 20 seqfives2)
def l2chunk16p5 : List Nat := net2.pack5 (nseq 1600 5 20 seqfives2)
def l2chunk17p5 : List Nat := net2.pack5 (nseq 1700 5 20 seqfives2)
def l2chunk18p5 : List Nat := net2.pack5 (nseq 1800 5 20 seqfives2)
def l2chunk19p5 : List Nat := net2.pack5 (nseq 1900 5 20 seqfives2)
def l2chunk20p5 : List Nat := net2.pack5 (nseq 2000 5 20 seqfives2)
def l2chunk21p5 : List Nat := net2.pack5 (nseq 2100 5 20 seqfives2)
def l2chunk22p5 : List Nat := net2.pack5 (nseq 2200 5 20 seqfives2)
def l2chunk23p5 : List Nat := net2.pack5 (nseq 2300 5 20 seqfives2)
def l2chunk24p5 : List Nat := net2.pack5 (nseq 2400 5 20 seqfives2)
def l2chunk25p5 : List Nat := net2.pack5 (nseq 2500 5 20 seqfives2)
def l2chunk26p5 : List Nat := net2.pack5 (nseq 2600 5 20 seqfives2)
def l2chunk27p5 : List Nat := net2.pack5 (nseq 2700 5 20 seqfives2)
def l2chunk28p5 : List Nat := net2.pack5 (nseq 2800 5 20 seqfives2)
def l2chunk29p5 : List Nat := net2.pack5 (nseq 2900 5 20 seqfives2)
def l2chunk30p5 : List Nat := net2.pack5 (nseq 3000 5 20 seqfives2)
def l2chunk31p5 : List Nat := net2.pack5 (nseq 3100 5 20 seqfives2)
def l2chunk32p5 : List Nat := net2.pack5 (nseq 3200 5 20 seqfives2)
def l2chunk33p5 : List Nat := net2.pack5 (nseq 3300 5 20 seqfives2)
def l2chunk34p5 : List Nat := net2.pack5 (nseq 3400 5 20 seqfives2)
def l2chunk35p5 : List Nat := net2.pack5 (nseq 3500 5 7 seqfives2)
def layer2 : List Nat := [l2chunk0p5,l2chunk1p5,l2chunk2p5,l2chunk3p5,l2chunk4p5,l2chunk5p5,l2chunk6p5,l2chunk7p5,l2chunk8p5,l2chunk9p5,l2chunk10p5,l2chunk11p5,l2chunk12p5,l2chunk13p5,l2chunk14p5,l2chunk15p5,l2chunk16p5,l2chunk17p5,l2chunk18p5,l2chunk19p5,l2chunk20p5,l2chunk21p5,l2chunk22p5,l2chunk23p5,l2chunk24p5,l2chunk25p5,l2chunk26p5,l2chunk27p5,l2chunk28p5,l2chunk29p5,l2chunk30p5,l2chunk31p5,l2chunk32p5,l2chunk33p5,l2chunk34p5,l2chunk35p5].flatten
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem matches2 : net2.pack5 fives2 = layer2 := by
  have hsplit : fives2 = [nseq 0 5 20 seqfives2,nseq 100 5 20 seqfives2,nseq 200 5 20 seqfives2,nseq 300 5 20 seqfives2,nseq 400 5 20 seqfives2,nseq 500 5 20 seqfives2,nseq 600 5 20 seqfives2,nseq 700 5 20 seqfives2,nseq 800 5 20 seqfives2,nseq 900 5 20 seqfives2,nseq 1000 5 20 seqfives2,nseq 1100 5 20 seqfives2,nseq 1200 5 20 seqfives2,nseq 1300 5 20 seqfives2,nseq 1400 5 20 seqfives2,nseq 1500 5 20 seqfives2,nseq 1600 5 20 seqfives2,nseq 1700 5 20 seqfives2,nseq 1800 5 20 seqfives2,nseq 1900 5 20 seqfives2,nseq 2000 5 20 seqfives2,nseq 2100 5 20 seqfives2,nseq 2200 5 20 seqfives2,nseq 2300 5 20 seqfives2,nseq 2400 5 20 seqfives2,nseq 2500 5 20 seqfives2,nseq 2600 5 20 seqfives2,nseq 2700 5 20 seqfives2,nseq 2800 5 20 seqfives2,nseq 2900 5 20 seqfives2,nseq 3000 5 20 seqfives2,nseq 3100 5 20 seqfives2,nseq 3200 5 20 seqfives2,nseq 3300 5 20 seqfives2,nseq 3400 5 20 seqfives2,nseq 3500 5 7 seqfives2].flatten := by decide +kernel
  rw [hsplit, Net.fl5 net2]
  simp only [layer2, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem verified2 : Certified 2 cards2 net2 fives2 [] layer2 :=
  ⟨good2, lookup2, rises2, enum2, ⟨okCells2,okMasks2,okColors2,okLike2⟩, all5_2, matches2⟩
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
def seqfives3 : Nat := decLcp sfD 707 0 0 0 0 0 0x2018196deda802018185c2800303318509b002018b98ea7002018185c204030310100cc0900c0c2e140d800806061708100c0c40403302403030b850204030310100cc0900c0c2e20201981201818c0900d0185c281b0dc00806065b3b6200806062a1f4008cf71d4e83200c0cc6140818198c40606303406630a1362a27193641b6e0a2f1d9aa71b5e88d9df338c008062e6388100c5c404033024031731c945e3b354e206c66392419ac05b715178ecd2b5a88d9da5178e6a2e63b354ee35c003318cf66c4080c67b0660b8b5688dda9cd71a0ae20289c64d9069b4f69528ad92a2719364a2718d44cc64d906ab469456cdb8da141ad21ad98270478835167d11b3bb3a2cdd994a2b66cb802018185c204030310100cc0900c0c2e1408100c0c40403302403030b88080660480606302403406170a06c204030310100cc0900c0c2e20201981201818c0900d0185c2820201981201818c0900d0185c60480680c85c281b0dc603970dcce481018743d1351a0cc6419002018185c204030310100cc0900c0c2e1408100c0c40403302403030b88080660480606302403406170a0a069412c6c204030310100cc0900c0c2e20201981201818c0900d0185c2820201981201818c0900d0185c60480680c85c281b0dc4080c3a1e89a8d066321020181880806604806061710100cc0900c0c60480680c2e1411a920684040330240303181201a030b8c0900d0190b8503620201981201818c0900d0185c60480680c85c2830240340642e4281b0dc80c0c66a3419901018d20683a2020319a920c09019120743d2020199a8d0c0d0d50d06666842e6446a332d0643000403030dc4080c3a1e89a8d066320500100c0c36102030e87a26a34198c84080606235240d080c0c66a3419901018d20683a2020319a920c09019120743d2020199a8d0c0d0d50d0663205024141a174678a502122b4943ad14280201818a8204030310100cc0900c0c76c7eea87d4881a2ca9902503c01818c191207af60496a802019812240e814f71b27647dd63d6b8020181850204061d0f44080606203030cc8080c3a2020319a920c09019120743d2351996814204030310181866404061d101018cd49060480c8903a1e90100cc0900c0c66a48303406435199812032240e8c090190d51210e87a0a0489d0f41c4a181a7a092251c03519913852058653637d8b57b0008060617081018743d102018188080c690341d101018c09019120743d202018c8142040303101018d20683a202031812032240e87a404033342173220201981201818d206860480c8908683a30240644843a1e981201a1a0c8140913a1e83894362cc812b124080606202030e88080c60480c8903a1e90100cc0900c0c60480c8903a30240644843a1e82880806604806063024064481d18120322421d0f4c0900d0191210e90f4140923a1e8388e87a67487a0e25070341024cc141c3db101ce8141a3370915a4a1d6853fa7d69628a45692874915a4d22c692875a2855b04fe9f5a4941a174678a2a0d0ba334a0d0bb50710ba33c528129fd3eb4927f4fad3fc4fad2c52d95c384b8667ac63e11b8fb81aab0e00806062a08100c0c4040330240303150fa204030310100cc0900c0c5420201981201818c0900d018a87d48a1c110200e25114190b89a22a643c8936519842a1943ea22f9d0190b89a228b2171344c85c36445c4d115326c04408038942881007122040d110401c4a228b287d445f1650fa889943e6ca83ea22f9d08e1e449b28cc10201818bc893650bc8935f9224d946610aa1311e4324f65ecc4532c2d83b02fcc3d1afefd6bebc070970ccf5851b8fb81aa380af7016bce7bc412068606868327b02452068620881d296a472f01a920c0d0d4660a7b89a920d111fc871149ccaffaee9cd389aeb5cfdcf754c201c017fe8e5cc1f1d71b52f1378adeb4eb6a392b459ad6b736c81a8d06632135240d08d468332481a0e88080666a34303435434198c8910c8590509a9206846a34199240d074404033351a181a1aa1a0cc64530650810100ccd49066a890343034354341998122421a0e8c0900d0d50d10cc640a048998c8d10200e250a20401c48810344410071288a2ca1f5117c5943ea22650f9b2a0fa88be741982c97cd82881007122040d11041103871289943ea2244081a2208038d1104103894452650f9b2a0fa88be4ca1f36541f511b2a0fa5117ce8470003e91250ab4b27159e01c017fec94565ac6f073c5fea7b7f7e246a2b0d5ff62f1e787fb5753dbfb6421f6beb59f56d8e8351a0cc6426a481a101818cd46833235240f48d46860686a8683319122190b20a135240d080c0c66a341991a9207a46a34303435434198c8a60ca102030319a920cd51206860680c86a868333064354481e981a1aa1a2198c81409133191a20401c4a1642e268910200e244081a220823f90e25114590b89a2642e1b222e2688a991642e268990b86c88b89a2294c164be4c85c36445c4d1b222e24d115326c14408038910206888200e25122040d110401c68882081c4a2291c4d490342351a0cc8d46860686a8683319122190b2530650811a920cd51206860686a86833303435434433191a2190d11190b20a2352419aa240d0c0d0d50d06660686a86886632398329cc232840c0d0d51210d10cd0c81409233191a20401c4663234408199a192222080389446a48344321a2040d110412bc1c68882081c4a2294c194e60b25f2984642c99aa32114e61164be6c2481a1a2232840d110401c6888209be81c4a34844441040e44a2299a23297c8e4eceacd570000870970cce64c6c1a9fb99828510fd4388a5962d86832048d304094472c908dc7dc07431900403031f44080606215d000201818a82040303109a0b1e4aaaf015ed633158e2a9a4d7bef56a997ac506a481a244660ca103f3288642c9e1a60881032d786efc602bc92d2493070b8128cc4306fbd491f945e1c2e04a3304d490342e12c9f0b81285309c2e03e14e04a3310c850aa28a55ebbd7e2110200e250e02bc92d249df7a923f28a794ee4e2a29054f453535f8d4b0eb5d7abb45e6a4d4745f515f78440803894380af24b49277dea48fca29e53b938a85f6beb59e910200e244081a2208038944fa449425bef5247580af24b580af3c04af24b492b7dea7be9ea48fca580af34f29dc9cb7dea69e53bb4f313b938a8a4510 0 0
def fives3 : List (List Nat) := nseq 0 5 707 seqfives3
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
def l3chunk0p5 : List Nat := net3.pack5 (nseq 0 5 20 seqfives3)
def l3chunk1p5 : List Nat := net3.pack5 (nseq 100 5 20 seqfives3)
def l3chunk2p5 : List Nat := net3.pack5 (nseq 200 5 20 seqfives3)
def l3chunk3p5 : List Nat := net3.pack5 (nseq 300 5 20 seqfives3)
def l3chunk4p5 : List Nat := net3.pack5 (nseq 400 5 20 seqfives3)
def l3chunk5p5 : List Nat := net3.pack5 (nseq 500 5 20 seqfives3)
def l3chunk6p5 : List Nat := net3.pack5 (nseq 600 5 20 seqfives3)
def l3chunk7p5 : List Nat := net3.pack5 (nseq 700 5 20 seqfives3)
def l3chunk8p5 : List Nat := net3.pack5 (nseq 800 5 20 seqfives3)
def l3chunk9p5 : List Nat := net3.pack5 (nseq 900 5 20 seqfives3)
def l3chunk10p5 : List Nat := net3.pack5 (nseq 1000 5 20 seqfives3)
def l3chunk11p5 : List Nat := net3.pack5 (nseq 1100 5 20 seqfives3)
def l3chunk12p5 : List Nat := net3.pack5 (nseq 1200 5 20 seqfives3)
def l3chunk13p5 : List Nat := net3.pack5 (nseq 1300 5 20 seqfives3)
def l3chunk14p5 : List Nat := net3.pack5 (nseq 1400 5 20 seqfives3)
def l3chunk15p5 : List Nat := net3.pack5 (nseq 1500 5 20 seqfives3)
def l3chunk16p5 : List Nat := net3.pack5 (nseq 1600 5 20 seqfives3)
def l3chunk17p5 : List Nat := net3.pack5 (nseq 1700 5 20 seqfives3)
def l3chunk18p5 : List Nat := net3.pack5 (nseq 1800 5 20 seqfives3)
def l3chunk19p5 : List Nat := net3.pack5 (nseq 1900 5 20 seqfives3)
def l3chunk20p5 : List Nat := net3.pack5 (nseq 2000 5 20 seqfives3)
def l3chunk21p5 : List Nat := net3.pack5 (nseq 2100 5 20 seqfives3)
def l3chunk22p5 : List Nat := net3.pack5 (nseq 2200 5 20 seqfives3)
def l3chunk23p5 : List Nat := net3.pack5 (nseq 2300 5 20 seqfives3)
def l3chunk24p5 : List Nat := net3.pack5 (nseq 2400 5 20 seqfives3)
def l3chunk25p5 : List Nat := net3.pack5 (nseq 2500 5 20 seqfives3)
def l3chunk26p5 : List Nat := net3.pack5 (nseq 2600 5 20 seqfives3)
def l3chunk27p5 : List Nat := net3.pack5 (nseq 2700 5 20 seqfives3)
def l3chunk28p5 : List Nat := net3.pack5 (nseq 2800 5 20 seqfives3)
def l3chunk29p5 : List Nat := net3.pack5 (nseq 2900 5 20 seqfives3)
def l3chunk30p5 : List Nat := net3.pack5 (nseq 3000 5 20 seqfives3)
def l3chunk31p5 : List Nat := net3.pack5 (nseq 3100 5 20 seqfives3)
def l3chunk32p5 : List Nat := net3.pack5 (nseq 3200 5 20 seqfives3)
def l3chunk33p5 : List Nat := net3.pack5 (nseq 3300 5 20 seqfives3)
def l3chunk34p5 : List Nat := net3.pack5 (nseq 3400 5 20 seqfives3)
def l3chunk35p5 : List Nat := net3.pack5 (nseq 3500 5 7 seqfives3)
def layer3 : List Nat := [l3chunk0p5,l3chunk1p5,l3chunk2p5,l3chunk3p5,l3chunk4p5,l3chunk5p5,l3chunk6p5,l3chunk7p5,l3chunk8p5,l3chunk9p5,l3chunk10p5,l3chunk11p5,l3chunk12p5,l3chunk13p5,l3chunk14p5,l3chunk15p5,l3chunk16p5,l3chunk17p5,l3chunk18p5,l3chunk19p5,l3chunk20p5,l3chunk21p5,l3chunk22p5,l3chunk23p5,l3chunk24p5,l3chunk25p5,l3chunk26p5,l3chunk27p5,l3chunk28p5,l3chunk29p5,l3chunk30p5,l3chunk31p5,l3chunk32p5,l3chunk33p5,l3chunk34p5,l3chunk35p5].flatten
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem matches3 : net3.pack5 fives3 = layer3 := by
  have hsplit : fives3 = [nseq 0 5 20 seqfives3,nseq 100 5 20 seqfives3,nseq 200 5 20 seqfives3,nseq 300 5 20 seqfives3,nseq 400 5 20 seqfives3,nseq 500 5 20 seqfives3,nseq 600 5 20 seqfives3,nseq 700 5 20 seqfives3,nseq 800 5 20 seqfives3,nseq 900 5 20 seqfives3,nseq 1000 5 20 seqfives3,nseq 1100 5 20 seqfives3,nseq 1200 5 20 seqfives3,nseq 1300 5 20 seqfives3,nseq 1400 5 20 seqfives3,nseq 1500 5 20 seqfives3,nseq 1600 5 20 seqfives3,nseq 1700 5 20 seqfives3,nseq 1800 5 20 seqfives3,nseq 1900 5 20 seqfives3,nseq 2000 5 20 seqfives3,nseq 2100 5 20 seqfives3,nseq 2200 5 20 seqfives3,nseq 2300 5 20 seqfives3,nseq 2400 5 20 seqfives3,nseq 2500 5 20 seqfives3,nseq 2600 5 20 seqfives3,nseq 2700 5 20 seqfives3,nseq 2800 5 20 seqfives3,nseq 2900 5 20 seqfives3,nseq 3000 5 20 seqfives3,nseq 3100 5 20 seqfives3,nseq 3200 5 20 seqfives3,nseq 3300 5 20 seqfives3,nseq 3400 5 20 seqfives3,nseq 3500 5 7 seqfives3].flatten := by decide +kernel
  rw [hsplit, Net.fl5 net3]
  simp only [layer3, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem verified3 : Certified 3 cards3 net3 fives3 [] layer3 :=
  ⟨good3, lookup3, rises3, enum3, ⟨okCells3,okMasks3,okColors3,okLike3⟩, all5_3, matches3⟩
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
def seqfives4 : Nat := decLcp sfD 421 0 0 0 0 0 0xb9571df7bea548e6a6d0d61c85c2b7ef9df1284554a9752b0dc291cd4da1ae20409cd339c45ef0a4568b5c7148e6a6c972ae36b962d18669471094c5edbd77a6f3de5084554a9752a570adfa725728454ba5bf15cd3977a5c3108a9752a83c812f1a95bc3f216c902035265c5145a498c59c8a84e2722d1e4f616c902035265c5145a498c59c8a84e2722d1e46d920406ad92076c920406a4d459c8a84e28a371391689c5146e29145a49938a459c8e2d1c8a86e28e45a3c9ecf4116722a1e41c0e28a2d24c2a0e45828f796b038968a3511aa177df49eeeeddb1766ebad3bab74c459c8a87918b39150a2ce47168e4543c83862ca8716986f807054548ad1f82251c086374567a258161c5145a498b8a28b44e28a37148a2d24ca2986786f838a498382a386f807161be0f0d3e01c150e068216dcf4a40f2ae508e1868cdc39160a3de46d92058220b9160a3d39160dc9160a3de5ac5b0b6481609c4b451a882e25a28d4e25a37145a28d446a8db240b056c903b64902c1109608863e9481e31f4a434d49eb65705cab8dae15beed9206a7308701f0f0382a220421c890462104d4408c445604c44890425d0421c8904629a881188850872242421c9a121c890462114d4408c9351069a91023111584a03e1e0705447c3c0e21f0f18fa0f0382a2214c44890422988912126224d3122448212e874186acf5612a158862c253da6869b613e7bc413472232db2981e0a9a794d1c88c8e44669e4a2981e0a90f054b6c74bc03e4d0708850898241088f9341c48424109a89422609087c1c222dd31eb9ad455cb88dd96add4e2a6172653217adb571ee2b4f5e26f10b560ad352454f0a52015a6c48a9d1cb9b6407c9a39070a11303c514c338a4544998f8781c15142260784823e4d1c975a94d0872241188f934c7c3c0e21f0f18fa0f0382a43e4d118885089815242261a10e4d3112242421c9a121c890462114c44890931126989122410974534720e2421c890909134726848722411926838d3446222421c9a121c890d090e509046211288f8781c43e8981e38a41f41e070549303c698891210f878c7d0781c63e83c81c1511126224e291302a6989122410926224d3122448698912848212e874525341d42b0009241d8370a593884307ee1bc19287ca9edbdf4db9ef12350cae11b17b82c842e1a1daa13b1d03e4d1c838508981e28b2a1c5be0d512663e1e07054508981e1208f934725d6a53421c8904623e4d31f0f03887c3c71683e83c0e0a90f934d351023110a11302a4844c3421c890908726848722411884535102324d441a6a4408c445614d1c838908722424244d1c9a6a20d090e4482324d441c5a26838d3522046222421c9a121c890d090e5090462124d441a6a4408cd3522108c44561288f8781c43e8981e31f41e070549303c2421f0f18fa0f038c7d0790382a2224c0a9a6090421d11f268e4908981e2544998f934c7d1347263e1e0712a24cd089863e8848981e35449341f41e07054bad4a6844c3421c9a1226078485d6a531f2698fa212268e4fad2951090e4482321f2698f878c7d1350781c63e83c81c1531f44d11888908986843934244c0a9a122621c890d090e5090462124244d1c9a6a1c838d090e44868489a8728482334d40e423111a121ca122118844a43e8981e31f41e0718fa2620f207054d310784863e83c81c82a2234c415424108740001064694212e8dbfb7a44014250d1620d3558c6c52224d1d74c64459c8dfc3862ce46cae118736da00e28a5bb15171451c2183e2a4b682c211303c49a886b1a591f268e493112d5349d3089347212e9a0868b10561299f81f268e41c23e4d1c9210e448235d0211303c151422607848284391208c534720e242260549089868439121212268e4d090e448232423476829a29c99fdd2e4108981e21f0f0382a2844c0f090a403e4d1c83847c3c0e0a88f934722311f2698f8781c43e8981e31f41e070549303c2425c343b521f2688ca490760da76b6e5a0aca38967ea4510 0 0
def fives4 : List (List Nat) := nseq 0 5 421 seqfives4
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
def l4chunk0p5 : List Nat := net4.pack5 (nseq 0 5 20 seqfives4)
def l4chunk1p5 : List Nat := net4.pack5 (nseq 100 5 20 seqfives4)
def l4chunk2p5 : List Nat := net4.pack5 (nseq 200 5 20 seqfives4)
def l4chunk3p5 : List Nat := net4.pack5 (nseq 300 5 20 seqfives4)
def l4chunk4p5 : List Nat := net4.pack5 (nseq 400 5 20 seqfives4)
def l4chunk5p5 : List Nat := net4.pack5 (nseq 500 5 20 seqfives4)
def l4chunk6p5 : List Nat := net4.pack5 (nseq 600 5 20 seqfives4)
def l4chunk7p5 : List Nat := net4.pack5 (nseq 700 5 20 seqfives4)
def l4chunk8p5 : List Nat := net4.pack5 (nseq 800 5 20 seqfives4)
def l4chunk9p5 : List Nat := net4.pack5 (nseq 900 5 20 seqfives4)
def l4chunk10p5 : List Nat := net4.pack5 (nseq 1000 5 20 seqfives4)
def l4chunk11p5 : List Nat := net4.pack5 (nseq 1100 5 20 seqfives4)
def l4chunk12p5 : List Nat := net4.pack5 (nseq 1200 5 20 seqfives4)
def l4chunk13p5 : List Nat := net4.pack5 (nseq 1300 5 20 seqfives4)
def l4chunk14p5 : List Nat := net4.pack5 (nseq 1400 5 20 seqfives4)
def l4chunk15p5 : List Nat := net4.pack5 (nseq 1500 5 20 seqfives4)
def l4chunk16p5 : List Nat := net4.pack5 (nseq 1600 5 20 seqfives4)
def l4chunk17p5 : List Nat := net4.pack5 (nseq 1700 5 20 seqfives4)
def l4chunk18p5 : List Nat := net4.pack5 (nseq 1800 5 20 seqfives4)
def l4chunk19p5 : List Nat := net4.pack5 (nseq 1900 5 20 seqfives4)
def l4chunk20p5 : List Nat := net4.pack5 (nseq 2000 5 20 seqfives4)
def l4chunk21p5 : List Nat := net4.pack5 (nseq 2100 5 1 seqfives4)
def layer4 : List Nat := [l4chunk0p5,l4chunk1p5,l4chunk2p5,l4chunk3p5,l4chunk4p5,l4chunk5p5,l4chunk6p5,l4chunk7p5,l4chunk8p5,l4chunk9p5,l4chunk10p5,l4chunk11p5,l4chunk12p5,l4chunk13p5,l4chunk14p5,l4chunk15p5,l4chunk16p5,l4chunk17p5,l4chunk18p5,l4chunk19p5,l4chunk20p5,l4chunk21p5].flatten
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem matches4 : net4.pack5 fives4 = layer4 := by
  have hsplit : fives4 = [nseq 0 5 20 seqfives4,nseq 100 5 20 seqfives4,nseq 200 5 20 seqfives4,nseq 300 5 20 seqfives4,nseq 400 5 20 seqfives4,nseq 500 5 20 seqfives4,nseq 600 5 20 seqfives4,nseq 700 5 20 seqfives4,nseq 800 5 20 seqfives4,nseq 900 5 20 seqfives4,nseq 1000 5 20 seqfives4,nseq 1100 5 20 seqfives4,nseq 1200 5 20 seqfives4,nseq 1300 5 20 seqfives4,nseq 1400 5 20 seqfives4,nseq 1500 5 20 seqfives4,nseq 1600 5 20 seqfives4,nseq 1700 5 20 seqfives4,nseq 1800 5 20 seqfives4,nseq 1900 5 20 seqfives4,nseq 2000 5 20 seqfives4,nseq 2100 5 1 seqfives4].flatten := by decide +kernel
  rw [hsplit, Net.fl5 net4]
  simp only [layer4, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem verified4 : Certified 4 cards4 net4 fives4 [] layer4 :=
  ⟨good4, lookup4, rises4, enum4, ⟨okCells4,okMasks4,okColors4,okLike4⟩, all5_4, matches4⟩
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
def seqfives5 : Nat := decLcp sfD 65 0 0 0 0 0 0x18bf16e2bc5389c625c478870fe1d0db70dc4794619185f0ab5588b84c611c1ef0d315de78698a443c1b82da6b04bbb0f28578fa0a8219222b094249bc212e874303c3f88f28c0a221e036ab117008886cd5aadff2867fc44564410ce61fdfd94187bbc5d0e95086b54079423769234175afdbbb491dda5407942bc1bb491a0ba4b5aa03c4d6a836b49234174ae7ce0926f084ba3761e108945acd0222926f084a49bc7249bc212e874dc15043244561a8219222bb0f084aa0865d42219222b0945acd0220e8b5aa03c5769234135aa0dacd0222bb491dd878425769501e3a8111dda0f0844a4d69246836b468111c90843a6e3681890cff958bc443dde2f35d5f917692341a596b54078d261d8 0 0
def fives5 : List (List Nat) := nseq 0 5 65 seqfives5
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
def l5chunk0p5 : List Nat := net5.pack5 (nseq 0 5 20 seqfives5)
def l5chunk1p5 : List Nat := net5.pack5 (nseq 100 5 20 seqfives5)
def l5chunk2p5 : List Nat := net5.pack5 (nseq 200 5 20 seqfives5)
def l5chunk3p5 : List Nat := net5.pack5 (nseq 300 5 5 seqfives5)
def layer5 : List Nat := [l5chunk0p5,l5chunk1p5,l5chunk2p5,l5chunk3p5].flatten
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem matches5 : net5.pack5 fives5 = layer5 := by
  have hsplit : fives5 = [nseq 0 5 20 seqfives5,nseq 100 5 20 seqfives5,nseq 200 5 20 seqfives5,nseq 300 5 5 seqfives5].flatten := by decide +kernel
  rw [hsplit, Net.fl5 net5]
  simp only [layer5, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem verified5 : Certified 5 cards5 net5 fives5 [] layer5 :=
  ⟨good5, lookup5, rises5, enum5, ⟨okCells5,okMasks5,okColors5,okLike5⟩, all5_5, matches5⟩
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
def y1 : Mat := [[124181],[83861],[120086],[116054],[83798],[83294]]
def y2 : Mat := [[120708],[116613],[119070],[116550],[115038],[18270]]
def y4 : Mat := [[120724],[116629],[120094],[116566],[116062],[83806]]
def y5 : Mat := [[156429],[51597],[152334],[148302],[51534],[50022]]
def y8 : Mat := [[153988],[149893],[151846],[149830],[147814],[18790]]
def y9 : Mat := [[153996],[149901],[152358],[149838],[148326],[51558]]
def y10 : Mat := [[188677],[19333],[184582],[180550],[19270],[16750]]
def y12 : Mat := [[189197],[52109],[185102],[181070],[52046],[50030]]
def y13 : Mat := [[189764],[185732],[88964],[189701],[188693],[181637],[84869],[19349],[185606],[184598],[86318],[181574],[84806],[180566],[19286],[82286],[17774]]
def y14 : Mat := [[189717],[84885],[185622],[181590],[84822],[83310]]
def y15 : Mat := [[190276],[186244],[121732],[190213],[188701],[182149],[117637],[19357],[186118],[184606],[119086],[182086],[117574],[180574],[19294],[115054],[18286]]
def y16 : Mat := [[190788],[186756],[154500],[190725],[188709],[182661],[150405],[19365],[186630],[184614],[151854],[182598],[150342],[180582],[19302],[147822],[18798]]
def y18 : Mat := [[187268],[183173],[184622],[183110],[180590],[19310]]
def y27 : Mat := [[83853,189764],[119574,189764],[116046,189764],[50526,189764],[116109,185732],[86814,88964],[120078,189701],[51093,188693],[119574,84869],[83790,84869],[82782,84869],[83853,184598],[115542,184598],[51030,184598]]
def y28 : Mat := [[124181,124181],[83861,83861],[120086,120086],[116054,116054],[83798,83798],[83294,83294]]
def y29 : Mat := [[120724,120724],[116629,116629],[120094,120094],[116566,116566],[116062,116062],[83806,83806]]
def y30 : Mat := [[116062,189764],[120094,189701],[116566,189701],[116629,188693],[83806,188693],[83806,84869],[116566,184598]]
def y32 : Mat := [[148357,188677],[51589,188677],[151822,188677],[53542,188677],[18766,19333],[17254,19333],[148294,184582],[51526,184582]]
def y33 : Mat := [[156996,120708],[156933,116613],[151830,116613],[155925,119070],[84357,119070],[152838,116550],[18837,18270]]
def y34 : Mat := [[156996,156429],[88452,51597],[151830,51597],[152964,152334],[84357,152334],[148869,148302],[86310,50022]]
def y36 : Mat := [[152964,189197],[88452,189197],[151830,52109],[86310,52109],[148869,185102],[84357,185102]]
def y37 : Mat := [[156437,83861],[156941,120086],[157004,116054],[152342,116054],[84365,83798],[152342,83798],[157004,83294],[84365,83294]]
def y40 : Mat := [[84365,189764],[152342,189764],[148814,189764],[50534,189764],[148877,185732],[86822,88964],[152846,189701],[51605,188693],[152342,84869],[84302,84869],[82790,84869],[84365,184598],[148310,184598],[51542,184598]]
def y53 : Mat := [[117133,190276],[152350,190276],[149326,190276],[51046,190276],[149389,186244],[119590,121732],[153358,190213],[51613,188701],[152350,117637],[117070,117637],[115558,117637],[117133,184606],[148318,184606],[51550,184606]]
def y54 : Mat := [[117141,190276],[152862,190276],[149334,190276],[83814,190276],[149397,186244],[120102,121732],[153366,190213],[84381,188701],[152862,117637],[117078,117637],[116070,117637],[117141,184606],[148830,184606],[84318,184606]]
def y59 : Mat := [[153988,189764],[149893,189701],[151846,188693],[151846,84869],[18790,19349],[149830,185606],[149893,184598]]
def y60 : Mat := [[149838,190788],[51558,190788],[149901,186756],[152358,154500],[149838,150405],[148326,150405],[148326,184614],[51558,184614]]
def y61 : Mat := [[188677,188677],[19333,19333],[184582,184582],[180550,180550],[19270,19270],[16750,16750]]
def y63 : Mat := [[188685,51597],[189189,152334],[189252,148302],[184590,148302],[52101,51534],[184590,51534],[189252,50022],[52101,50022]]
def y64 : Mat := [[189764,189197],[88964,52109],[184598,52109],[185732,185102],[84869,185102],[181637,181070],[86318,50030]]
def y75 : Mat := [[190276,153988],[190213,149893],[184606,149893],[188701,151846],[117637,151846],[186118,149830],[19357,18790]]
def y76 : Mat := [[190276,189197],[121732,52109],[184606,52109],[186244,185102],[117637,185102],[182149,181070],[119086,50030]]
def y79 : Mat := [[190221,153988],[189213,153988],[186126,149893],[185118,149893],[117645,151846],[52125,151846]]
def y80 : Mat := [[190284,153996],[190221,149901],[185118,149901],[189213,152358],[117645,152358],[186126,149838],[52125,51558]]
def y81 : Mat := [[190284,189717],[121740,84885],[185118,84885],[186252,185622],[117645,185622],[182157,181590],[119598,83310]]
def y93 : Mat := [[150413,187268],[52133,187268],[186638,187268],[185126,187268],[182606,183173],[181094,183173],[148334,184622],[51566,184622]]
def y98 : Mat := [[187268,187268],[183173,183173],[184622,184622],[183110,183110],[180590,180590],[19310,19310]]
def y117 : Mat := [[83853,156996,120708],[119574,156996,120708],[115542,151830,116613],[82782,84357,119070]]
def y118 : Mat := [[83853,156996,156429],[119574,156996,156429],[51030,151830,51597],[83790,84357,152334]]
def y120 : Mat := [[116109,152964,189197],[86814,88452,189197],[51030,151830,52109],[83790,84357,185102]]
def y136 : Mat := [[116566,117133,190276],[83806,152350,190276],[116062,152350,117637],[116062,117133,184606]]
def y138 : Mat := [[51597,188685,51597],[152334,189189,152334],[148302,189252,148302],[148302,184590,148302],[51534,52101,51534],[51534,184590,51534],[50022,189252,50022],[50022,52101,50022]]
def y142 : Mat := [[84365,189764,189197],[152342,189764,189197],[51542,184598,52109],[84302,84869,185102]]
def y144 : Mat := [[84365,190276,153988],[51605,190276,153988],[152846,190276,153988],[152342,190276,153988]]
def y145 : Mat := [[84365,190276,189197],[152342,190276,189197],[50534,121732,52109],[148814,186244,185102]]
def y157 : Mat := [[117133,116062,189764],[152350,116062,189764],[152350,83806,84869],[117133,116566,184598]]
def y158 : Mat := [[117133,153988,189764],[152350,153988,189764],[149326,149893,189701],[51046,151846,188693]]
def y159 : Mat := [[149389,189764,189197],[117133,189764,189197],[152350,189764,189197],[119590,189764,189197]]
def y177 : Mat := [[153366,190221,153988],[84381,189213,153988],[148830,185118,149893],[116070,117645,151846]]
def y178 : Mat := [[117141,190284,153996],[152862,190284,153996],[148830,185118,149901],[116070,117645,152358]]
def y179 : Mat := [[117141,190284,189717],[152862,190284,189717],[84318,185118,84885],[117078,117645,185622]]
def y194 : Mat := [[153988,117133,190276],[153988,152350,190276],[151846,115558,117637],[149893,148318,184606]]
def y195 : Mat := [[149838,149838,190788],[51558,51558,190788],[149901,149901,186756],[152358,152358,154500],[149838,149838,150405],[148326,148326,150405],[148326,148326,184614],[51558,51558,184614]]
def y199 : Mat := [[188677,148357,188677],[188677,51589,188677],[188677,151822,188677],[188677,53542,188677],[19333,18766,19333],[19333,17254,19333],[184582,148294,184582],[184582,51526,184582]]
def y200 : Mat := [[188677,188677,188677],[19333,19333,19333],[184582,184582,184582],[180550,180550,180550],[19270,19270,19270],[16750,16750,16750]]
def y205 : Mat := [[189764,83853,189764],[189764,119574,189764],[189764,116046,189764],[189764,50526,189764],[185732,116109,185732],[88964,86814,88964],[189701,120078,189701],[188693,51093,188693],[84869,119574,84869],[84869,83790,84869],[84869,82782,84869],[184598,83853,184598],[184598,115542,184598],[184598,51030,184598]]
def y206 : Mat := [[188693,83861,83861],[189701,120086,120086],[189764,116054,116054],[184598,116054,116054],[84869,83798,83798],[184598,83798,83798],[189764,83294,83294],[84869,83294,83294]]
def y207 : Mat := [[189764,152342,116054],[184598,84365,83798],[84869,152342,83798],[189764,84365,83294]]
def y210 : Mat := [[189764,84365,189764],[189764,152342,189764],[189764,148814,189764],[189764,50534,189764],[185732,148877,185732],[88964,86822,88964],[189701,152846,189701],[188693,51605,188693],[84869,152342,84869],[84869,84302,84869],[84869,82790,84869],[184598,84365,184598],[184598,148310,184598],[184598,51542,184598]]
def y219 : Mat := [[186244,116629,116629],[121732,120094,120094],[190276,116566,116566],[117637,116566,116566],[117637,116062,116062],[184606,116062,116062],[190276,83806,83806],[184606,83806,83806]]
def y220 : Mat := [[117637,152342,116054],[190276,84365,83798],[190276,152342,83798],[184606,84365,83294]]
def y224 : Mat := [[190276,117133,190276],[190276,152350,190276],[190276,149326,190276],[190276,51046,190276],[186244,149389,186244],[121732,119590,121732],[190213,153358,190213],[188701,51613,188701],[117637,152350,117637],[117637,117070,117637],[117637,115558,117637],[184606,117133,184606],[184606,148318,184606],[184606,51550,184606]]
def y225 : Mat := [[190276,117141,190276],[190276,152862,190276],[190276,149334,190276],[190276,83814,190276],[186244,149397,186244],[121732,120102,121732],[190213,153366,190213],[188701,84381,188701],[117637,152862,117637],[117637,117078,117637],[117637,116070,117637],[184606,117141,184606],[184606,148830,184606],[184606,84318,184606]]
def y262 : Mat := [[187268,150413,187268],[187268,52133,187268],[187268,186638,187268],[187268,185126,187268],[183173,182606,183173],[183173,181094,183173],[184622,148334,184622],[184622,51566,184622]]
def y263 : Mat := [[187268,187268,187268],[183173,183173,183173],[184622,184622,184622],[183110,183110,183110],[180590,180590,180590],[19310,19310,19310]]
def y294 : Mat := [[116101,188677,188677,188677],[83845,188677,188677,188677],[119062,188677,188677,188677],[86302,188677,188677,188677],[18262,19333,19333,19333],[17758,19333,19333,19333],[116038,184582,184582,184582],[83782,184582,184582,184582]]
def y295 : Mat := [[83853,83853,156996,120708],[119574,83853,156996,120708],[83853,119574,156996,120708],[119574,119574,156996,120708],[115542,115542,151830,116613],[82782,82782,84357,119070]]
def y297 : Mat := [[116109,116109,152964,189197],[86814,86814,88452,189197],[51030,51030,151830,52109],[83790,83790,84357,185102]]
def y309 : Mat := [[116054,117637,152342,116054],[83798,190276,84365,83798],[83798,190276,152342,83798],[83294,184606,84365,83294]]
def y310 : Mat := [[120708,83853,156996,120708],[120708,119574,156996,120708],[116613,115542,151830,116613],[119070,82782,84357,119070]]
def y312 : Mat := [[116062,117133,116062,189764],[116062,152350,116062,189764],[83806,152350,83806,84869],[116566,117133,116566,184598]]
def y316 : Mat := [[148357,188677,148357,188677],[51589,188677,51589,188677],[151822,188677,51589,188677],[51589,188677,151822,188677],[151822,188677,151822,188677],[53542,188677,53542,188677],[18766,19333,18766,19333],[17254,19333,17254,19333],[148294,184582,148294,184582],[51526,184582,51526,184582]]
def y317 : Mat := [[156429,83853,156996,156429],[156429,119574,156996,156429],[51597,51030,151830,51597],[152334,83790,84357,152334]]
def y319 : Mat := [[51597,51597,188685,51597],[152334,152334,189189,152334],[148302,148302,189252,148302],[148302,148302,184590,148302],[51534,51534,52101,51534],[51534,51534,184590,51534],[50022,50022,189252,50022],[50022,50022,52101,50022]]
def y321 : Mat := [[156996,83853,156996,120708],[156996,119574,156996,120708],[151830,115542,151830,116613],[84357,82782,84357,119070]]
def y322 : Mat := [[156996,83853,156996,156429],[156996,119574,156996,156429],[151830,51030,151830,51597],[84357,83790,84357,152334]]
def y332 : Mat := [[152342,189764,152342,116054],[84365,184598,84365,83798],[152342,84869,152342,83798],[84365,189764,84365,83294]]
def y333 : Mat := [[84365,189764,84365,189764],[152342,189764,84365,189764],[84365,189764,152342,189764],[152342,189764,152342,189764],[148814,189764,148814,189764],[50534,189764,50534,189764],[148877,185732,148877,185732],[86822,88964,86822,88964],[152846,189701,152846,189701],[51605,188693,51605,188693],[152342,84869,152342,84869],[84302,84869,84302,84869],[82790,84869,82790,84869],[84365,184598,84365,184598],[148310,184598,148310,184598],[51542,184598,51542,184598]]
def y349 : Mat := [[117133,116566,117133,190276],[152350,83806,152350,190276],[152350,116062,152350,117637],[117133,116062,117133,184606]]
def y356 : Mat := [[117133,190276,117133,190276],[152350,190276,117133,190276],[117133,190276,152350,190276],[152350,190276,152350,190276],[149326,190276,149326,190276],[51046,190276,51046,190276],[149389,186244,149389,186244],[119590,121732,119590,121732],[153358,190213,153358,190213],[51613,188701,51613,188701],[152350,117637,152350,117637],[117070,117637,117070,117637],[115558,117637,115558,117637],[117133,184606,117133,184606],[148318,184606,148318,184606],[51550,184606,51550,184606]]
def y371 : Mat := [[153366,153366,190221,153988],[84381,84381,189213,153988],[148830,148830,185118,149893],[116070,116070,117645,151846]]
def y372 : Mat := [[117141,117141,190284,189717],[152862,117141,190284,189717],[117141,152862,190284,189717],[152862,152862,190284,189717],[84318,84318,185118,84885],[117078,117078,117645,185622]]
def y387 : Mat := [[153988,84365,190276,153988],[153988,51605,190276,153988],[153988,152846,190276,153988],[153988,152342,190276,153988]]
def y388 : Mat := [[153988,117133,153988,189764],[153988,152350,153988,189764],[149893,149326,149893,189701],[151846,51046,151846,188693]]
def y389 : Mat := [[153988,153988,117133,190276],[153988,153988,152350,190276],[151846,151846,115558,117637],[149893,149893,148318,184606]]
def y391 : Mat := [[153996,117141,190284,153996],[153996,152862,190284,153996],[149901,148830,185118,149901],[152358,116070,117645,152358]]
def y392 : Mat := [[149838,149838,149838,190788],[51558,51558,51558,190788],[149901,149901,149901,186756],[152358,152358,152358,154500],[149838,149838,149838,150405],[148326,148326,148326,150405],[148326,148326,148326,184614],[51558,51558,51558,184614]]
def y401 : Mat := [[189197,84365,189764,189197],[189197,152342,189764,189197],[52109,51542,184598,52109],[185102,84302,84869,185102]]
def y402 : Mat := [[189197,84365,190276,189197],[189197,152342,190276,189197],[52109,50534,121732,52109],[185102,148814,186244,185102]]
def y403 : Mat := [[189197,149389,189764,189197],[189197,117133,189764,189197],[189197,152350,189764,189197],[189197,119590,189764,189197]]
def y406 : Mat := [[189764,117133,116062,189764],[189764,152350,116062,189764],[84869,152350,83806,84869],[184598,117133,116566,184598]]
def y407 : Mat := [[189764,117133,153988,189764],[189764,152350,153988,189764],[189701,149326,149893,189701],[188693,51046,151846,188693]]
def y408 : Mat := [[189764,149389,189764,189197],[189764,117133,189764,189197],[189764,152350,189764,189197],[189764,119590,189764,189197]]
def y409 : Mat := [[189764,189764,83853,189764],[189764,189764,119574,189764],[189764,189764,116046,189764],[189764,189764,50526,189764],[185732,185732,116109,185732],[88964,88964,86814,88964],[189701,189701,120078,189701],[188693,188693,51093,188693],[84869,84869,119574,84869],[84869,84869,83790,84869],[84869,84869,82782,84869],[184598,184598,83853,184598],[184598,184598,115542,184598],[184598,184598,51030,184598]]
def y410 : Mat := [[188693,188693,83861,83861],[189701,189701,120086,120086],[189764,189764,116054,116054],[184598,184598,116054,116054],[84869,84869,83798,83798],[184598,84869,83798,83798],[84869,184598,83798,83798],[184598,184598,83798,83798],[189764,189764,83294,83294],[84869,84869,83294,83294]]
def y432 : Mat := [[189717,117141,190284,189717],[189717,152862,190284,189717],[84885,84318,185118,84885],[185622,117078,117645,185622]]
def y435 : Mat := [[190276,84365,190276,153988],[190276,51605,190276,153988],[190276,152846,190276,153988],[190276,152342,190276,153988]]
def y436 : Mat := [[190276,84365,190276,189197],[190276,152342,190276,189197],[121732,50534,121732,52109],[186244,148814,186244,185102]]
def y439 : Mat := [[186244,186244,116629,116629],[121732,121732,120094,120094],[190276,190276,116566,116566],[117637,117637,116566,116566],[117637,117637,116062,116062],[184606,117637,116062,116062],[117637,184606,116062,116062],[184606,184606,116062,116062],[190276,190276,83806,83806],[184606,184606,83806,83806]]
def y440 : Mat := [[117637,117637,152342,116054],[190276,190276,84365,83798],[190276,190276,152342,83798],[184606,184606,84365,83294]]
def y442 : Mat := [[190276,190276,117133,190276],[190276,190276,152350,190276],[190276,190276,149326,190276],[190276,190276,51046,190276],[186244,186244,149389,186244],[121732,121732,119590,121732],[190213,190213,153358,190213],[188701,188701,51613,188701],[117637,117637,152350,117637],[117637,117637,117070,117637],[117637,117637,115558,117637],[184606,184606,117133,184606],[184606,184606,148318,184606],[184606,184606,51550,184606]]
def y443 : Mat := [[190276,190276,117141,190276],[190276,190276,152862,190276],[190276,190276,149334,190276],[190276,190276,83814,190276],[186244,186244,149397,186244],[121732,121732,120102,121732],[190213,190213,153366,190213],[188701,188701,84381,188701],[117637,117637,152862,117637],[117637,117637,117078,117637],[117637,117637,116070,117637],[184606,184606,117141,184606],[184606,184606,148830,184606],[184606,184606,84318,184606]]
def y447 : Mat := [[190284,117141,190284,153996],[190284,152862,190284,153996],[185118,148830,185118,149901],[117645,116070,117645,152358]]
def y448 : Mat := [[190284,117141,190284,189717],[190284,152862,190284,189717],[185118,84318,185118,84885],[117645,117078,117645,185622]]
def y461 : Mat := [[117653,187268,187268,187268],[84893,187268,187268,187268],[186134,187268,187268,187268],[185630,187268,187268,187268],[182102,183173,183173,183173],[181598,183173,183173,183173],[116078,184622,184622,184622],[83822,184622,184622,184622]]
def y479 : Mat := [[150413,187268,150413,187268],[185126,187268,150413,187268],[52133,187268,52133,187268],[186638,187268,186638,187268],[150413,187268,185126,187268],[185126,187268,185126,187268],[182606,183173,182606,183173],[181094,183173,181094,183173],[148334,184622,148334,184622],[51566,184622,51566,184622]]
def y539 : Mat := [[116101,116101,188677,188677,188677],[83845,83845,188677,188677,188677],[119062,83845,188677,188677,188677],[83845,119062,188677,188677,188677],[119062,119062,188677,188677,188677],[86302,86302,188677,188677,188677],[18262,18262,19333,19333,19333],[17758,17758,19333,19333,19333],[116038,116038,184582,184582,184582],[83782,83782,184582,184582,184582]]
def y541 : Mat := [[83853,83853,83853,156996,120708],[119574,83853,83853,156996,120708],[83853,119574,83853,156996,120708],[119574,119574,83853,156996,120708],[83853,83853,119574,156996,120708],[119574,83853,119574,156996,120708],[83853,119574,119574,156996,120708],[119574,119574,119574,156996,120708],[115542,115542,115542,151830,116613],[82782,82782,82782,84357,119070]]
def y542 : Mat := [[116109,116109,116109,152964,189197],[86814,86814,86814,88452,189197],[51030,51030,51030,151830,52109],[83790,83790,83790,84357,185102]]
def y544 : Mat := [[83853,120708,83853,156996,120708],[119574,120708,83853,156996,120708],[83853,120708,119574,156996,120708],[119574,120708,119574,156996,120708],[115542,116613,115542,151830,116613],[82782,119070,82782,84357,119070]]
def y546 : Mat := [[83853,156429,83853,156996,156429],[119574,156429,83853,156996,156429],[83853,156429,119574,156996,156429],[119574,156429,119574,156996,156429],[51030,51597,51030,151830,51597],[83790,152334,83790,84357,152334]]
def y547 : Mat := [[83853,156996,83853,156996,120708],[119574,156996,83853,156996,120708],[83853,156996,119574,156996,120708],[119574,156996,119574,156996,120708],[115542,151830,115542,151830,116613],[82782,84357,82782,84357,119070]]
def y548 : Mat := [[83853,156996,83853,156996,156429],[119574,156996,83853,156996,156429],[83853,156996,119574,156996,156429],[119574,156996,119574,156996,156429],[51030,151830,51030,151830,51597],[83790,84357,83790,84357,152334]]
def y555 : Mat := [[83853,189764,189764,83853,189764],[119574,189764,189764,83853,189764],[83853,189764,189764,119574,189764],[119574,189764,189764,119574,189764],[116046,189764,189764,116046,189764],[50526,189764,189764,50526,189764],[116109,185732,185732,116109,185732],[86814,88964,88964,86814,88964],[120078,189701,189701,120078,189701],[51093,188693,188693,51093,188693],[119574,84869,84869,119574,84869],[83790,84869,84869,83790,84869],[82782,84869,84869,82782,84869],[83853,184598,184598,83853,184598],[115542,184598,184598,115542,184598],[51030,184598,184598,51030,184598]]
def y557 : Mat := [[116054,152342,189764,152342,116054],[83798,84365,184598,84365,83798],[83798,152342,84869,152342,83798],[83294,84365,189764,84365,83294]]
def y567 : Mat := [[116566,117133,116566,117133,190276],[83806,152350,83806,152350,190276],[116062,152350,116062,152350,117637],[116062,117133,116062,117133,184606]]
def y573 : Mat := [[148357,148357,188677,148357,188677],[51589,51589,188677,51589,188677],[151822,51589,188677,51589,188677],[51589,151822,188677,51589,188677],[151822,151822,188677,51589,188677],[51589,51589,188677,151822,188677],[151822,51589,188677,151822,188677],[51589,151822,188677,151822,188677],[151822,151822,188677,151822,188677],[53542,53542,188677,53542,188677],[18766,18766,19333,18766,19333],[17254,17254,19333,17254,19333],[148294,148294,184582,148294,184582],[51526,51526,184582,51526,184582]]
def y580 : Mat := [[152964,116109,116109,152964,189197],[88452,86814,86814,88452,189197],[151830,51030,51030,151830,52109],[84357,83790,83790,84357,185102]]
def y582 : Mat := [[152342,116054,117637,152342,116054],[84365,83798,190276,84365,83798],[152342,83798,190276,84365,83798],[84365,83798,190276,152342,83798],[152342,83798,190276,152342,83798],[84365,83294,184606,84365,83294]]
def y583 : Mat := [[152342,152342,189764,152342,116054],[84365,84365,184598,84365,83798],[152342,152342,84869,152342,83798],[84365,84365,189764,84365,83294]]
def y584 : Mat := [[84365,84365,189764,84365,189764],[152342,84365,189764,84365,189764],[84365,152342,189764,84365,189764],[152342,152342,189764,84365,189764],[84365,84365,189764,152342,189764],[152342,84365,189764,152342,189764],[84365,152342,189764,152342,189764],[152342,152342,189764,152342,189764],[148814,148814,189764,148814,189764],[50534,50534,189764,50534,189764],[148877,148877,185732,148877,185732],[86822,86822,88964,86822,88964],[152846,152846,189701,152846,189701],[51605,51605,188693,51605,188693],[152342,152342,84869,152342,84869],[84302,84302,84869,84302,84869],[82790,82790,84869,82790,84869],[84365,84365,184598,84365,184598],[148310,148310,184598,148310,184598],[51542,51542,184598,51542,184598]]
def y592 : Mat := [[84365,153988,84365,190276,153988],[152342,153988,84365,190276,153988],[51605,153988,51605,190276,153988],[152846,153988,152846,190276,153988],[84365,153988,152342,190276,153988],[152342,153988,152342,190276,153988]]
def y594 : Mat := [[84365,189197,84365,190276,189197],[152342,189197,84365,190276,189197],[84365,189197,152342,190276,189197],[152342,189197,152342,190276,189197],[50534,52109,50534,121732,52109],[148814,185102,148814,186244,185102]]
def y597 : Mat := [[84365,190276,84365,190276,153988],[152342,190276,84365,190276,153988],[51605,190276,51605,190276,153988],[152846,190276,152846,190276,153988],[84365,190276,152342,190276,153988],[152342,190276,152342,190276,153988]]
def y598 : Mat := [[84365,190276,84365,190276,189197],[152342,190276,84365,190276,189197],[84365,190276,152342,190276,189197],[152342,190276,152342,190276,189197],[50534,121732,50534,121732,52109],[148814,186244,148814,186244,185102]]
def y599 : Mat := [[152342,117637,117637,152342,116054],[84365,190276,190276,84365,83798],[152342,190276,190276,84365,83798],[84365,190276,190276,152342,83798],[152342,190276,190276,152342,83798],[84365,184606,184606,84365,83294]]
def y617 : Mat := [[117133,116062,117133,116062,189764],[152350,116062,117133,116062,189764],[117133,116062,152350,116062,189764],[152350,116062,152350,116062,189764],[152350,83806,152350,83806,84869],[117133,116566,117133,116566,184598]]
def y618 : Mat := [[117133,117133,116566,117133,190276],[152350,152350,83806,152350,190276],[152350,152350,116062,152350,117637],[117133,117133,116062,117133,184606]]
def y619 : Mat := [[117133,117133,190276,117133,190276],[152350,117133,190276,117133,190276],[117133,152350,190276,117133,190276],[152350,152350,190276,117133,190276],[117133,117133,190276,152350,190276],[152350,117133,190276,152350,190276],[117133,152350,190276,152350,190276],[152350,152350,190276,152350,190276],[149326,149326,190276,149326,190276],[51046,51046,190276,51046,190276],[149389,149389,186244,149389,186244],[119590,119590,121732,119590,121732],[153358,153358,190213,153358,190213],[51613,51613,188701,51613,188701],[152350,152350,117637,152350,117637],[117070,117070,117637,117070,117637],[115558,115558,117637,115558,117637],[117133,117133,184606,117133,184606],[148318,148318,184606,148318,184606],[51550,51550,184606,51550,184606]]
def y623 : Mat := [[117133,153988,117133,153988,189764],[152350,153988,117133,153988,189764],[117133,153988,152350,153988,189764],[152350,153988,152350,153988,189764],[149326,149893,149326,149893,189701],[51046,151846,51046,151846,188693]]
def y624 : Mat := [[149389,189197,149389,189764,189197],[117133,189197,117133,189764,189197],[152350,189197,117133,189764,189197],[117133,189197,152350,189764,189197],[152350,189197,152350,189764,189197],[119590,189197,119590,189764,189197]]
def y625 : Mat := [[117133,189764,117133,116062,189764],[152350,189764,117133,116062,189764],[117133,189764,152350,116062,189764],[152350,189764,152350,116062,189764],[152350,84869,152350,83806,84869],[117133,184598,117133,116566,184598]]
def y626 : Mat := [[117133,189764,117133,153988,189764],[152350,189764,117133,153988,189764],[117133,189764,152350,153988,189764],[152350,189764,152350,153988,189764],[149326,189701,149326,149893,189701],[51046,188693,51046,151846,188693]]
def y627 : Mat := [[149389,189764,149389,189764,189197],[117133,189764,117133,189764,189197],[152350,189764,117133,189764,189197],[117133,189764,152350,189764,189197],[152350,189764,152350,189764,189197],[119590,189764,119590,189764,189197]]
def y634 : Mat := [[117133,190276,190276,117133,190276],[152350,190276,190276,117133,190276],[117133,190276,190276,152350,190276],[152350,190276,190276,152350,190276],[149326,190276,190276,149326,190276],[51046,190276,190276,51046,190276],[149389,186244,186244,149389,186244],[119590,121732,121732,119590,121732],[153358,190213,190213,153358,190213],[51613,188701,188701,51613,188701],[152350,117637,117637,152350,117637],[117070,117637,117637,117070,117637],[115558,117637,117637,115558,117637],[117133,184606,184606,117133,184606],[148318,184606,184606,148318,184606],[51550,184606,184606,51550,184606]]
def y638 : Mat := [[153366,153366,153366,190221,153988],[84381,84381,84381,189213,153988],[148830,148830,148830,185118,149893],[116070,116070,116070,117645,151846]]
def y639 : Mat := [[117141,117141,117141,190284,189717],[152862,117141,117141,190284,189717],[117141,152862,117141,190284,189717],[152862,152862,117141,190284,189717],[117141,117141,152862,190284,189717],[152862,117141,152862,190284,189717],[117141,152862,152862,190284,189717],[152862,152862,152862,190284,189717],[84318,84318,84318,185118,84885],[117078,117078,117078,117645,185622]]
def y641 : Mat := [[117141,153996,117141,190284,153996],[152862,153996,117141,190284,153996],[117141,153996,152862,190284,153996],[152862,153996,152862,190284,153996],[148830,149901,148830,185118,149901],[116070,152358,116070,117645,152358]]
def y644 : Mat := [[117141,189717,117141,190284,189717],[152862,189717,117141,190284,189717],[117141,189717,152862,190284,189717],[152862,189717,152862,190284,189717],[84318,84885,84318,185118,84885],[117078,185622,117078,117645,185622]]
def y646 : Mat := [[117141,190276,190276,117141,190276],[152862,190276,190276,117141,190276],[117141,190276,190276,152862,190276],[152862,190276,190276,152862,190276],[149334,190276,190276,149334,190276],[83814,190276,190276,83814,190276],[149397,186244,186244,149397,186244],[120102,121732,121732,120102,121732],[153366,190213,190213,153366,190213],[84381,188701,188701,84381,188701],[152862,117637,117637,152862,117637],[117078,117637,117637,117078,117637],[116070,117637,117637,116070,117637],[117141,184606,184606,117141,184606],[148830,184606,184606,148830,184606],[84318,184606,184606,84318,184606]]
def y647 : Mat := [[117141,190284,117141,190284,153996],[152862,190284,117141,190284,153996],[117141,190284,152862,190284,153996],[152862,190284,152862,190284,153996],[148830,185118,148830,185118,149901],[116070,117645,116070,117645,152358]]
def y648 : Mat := [[117141,190284,117141,190284,189717],[152862,190284,117141,190284,189717],[117141,190284,152862,190284,189717],[152862,190284,152862,190284,189717],[84318,185118,84318,185118,84885],[117078,117645,117078,117645,185622]]
def y661 : Mat := [[153988,153988,153988,117133,190276],[153988,153988,153988,152350,190276],[151846,151846,151846,115558,117637],[149893,149893,149893,148318,184606]]
def y662 : Mat := [[153988,189764,117133,153988,189764],[153988,189764,152350,153988,189764],[149893,189701,149326,149893,189701],[151846,188693,51046,151846,188693]]
def y673 : Mat := [[188685,51597,51597,188685,51597],[189189,152334,152334,189189,152334],[189252,148302,148302,189252,148302],[184590,148302,148302,184590,148302],[52101,51534,51534,52101,51534],[184590,51534,51534,52101,51534],[52101,51534,51534,184590,51534],[184590,51534,51534,184590,51534],[189252,50022,50022,189252,50022],[52101,50022,50022,52101,50022]]
def y682 : Mat := [[189197,189197,84365,189764,189197],[189197,189197,152342,189764,189197],[52109,52109,51542,184598,52109],[185102,185102,84302,84869,185102]]
def y683 : Mat := [[189197,190276,84365,190276,189197],[189197,190276,152342,190276,189197],[52109,121732,50534,121732,52109],[185102,186244,148814,186244,185102]]
def y687 : Mat := [[189764,152342,189764,152342,116054],[184598,84365,184598,84365,83798],[84869,152342,84869,152342,83798],[189764,84365,189764,84365,83294]]
def y691 : Mat := [[189764,189197,84365,189764,189197],[189764,189197,152342,189764,189197],[184598,52109,51542,184598,52109],[84869,185102,84302,84869,185102]]
def y692 : Mat := [[188693,188693,188693,83861,83861],[189701,189701,189701,120086,120086],[189764,189764,189764,116054,116054],[184598,184598,184598,116054,116054],[84869,84869,84869,83798,83798],[184598,84869,84869,83798,83798],[84869,184598,84869,83798,83798],[184598,184598,84869,83798,83798],[84869,84869,184598,83798,83798],[184598,84869,184598,83798,83798],[84869,184598,184598,83798,83798],[184598,184598,184598,83798,83798],[189764,189764,189764,83294,83294],[84869,84869,84869,83294,83294]]
def y719 : Mat := [[190276,117133,116566,117133,190276],[190276,152350,83806,152350,190276],[117637,152350,116062,152350,117637],[184606,117133,116062,117133,184606]]
def y724 : Mat := [[190276,153988,153988,117133,190276],[190276,153988,153988,152350,190276],[117637,151846,151846,115558,117637],[184606,149893,149893,148318,184606]]
def y730 : Mat := [[186244,186244,186244,116629,116629],[121732,121732,121732,120094,120094],[190276,190276,190276,116566,116566],[117637,117637,117637,116566,116566],[117637,117637,117637,116062,116062],[184606,117637,117637,116062,116062],[117637,184606,117637,116062,116062],[184606,184606,117637,116062,116062],[117637,117637,184606,116062,116062],[184606,117637,184606,116062,116062],[117637,184606,184606,116062,116062],[184606,184606,184606,116062,116062],[190276,190276,190276,83806,83806],[184606,184606,184606,83806,83806]]
def y734 : Mat := [[190221,153366,153366,190221,153988],[189213,84381,84381,189213,153988],[185118,148830,148830,185118,149893],[117645,116070,116070,117645,151846]]
def y744 : Mat := [[117653,117653,187268,187268,187268],[185630,117653,187268,187268,187268],[84893,84893,187268,187268,187268],[186134,186134,187268,187268,187268],[117653,185630,187268,187268,187268],[185630,185630,187268,187268,187268],[182102,182102,183173,183173,183173],[181598,181598,183173,183173,183173],[116078,116078,184622,184622,184622],[83822,83822,184622,184622,184622]]
def y760 : Mat := [[190788,149838,149838,149838,190788],[190788,51558,51558,51558,190788],[186756,149901,149901,149901,186756],[154500,152358,152358,152358,154500],[150405,149838,149838,149838,150405],[150405,148326,148326,148326,150405],[184614,148326,148326,148326,150405],[150405,148326,148326,148326,184614],[184614,148326,148326,148326,184614],[184614,51558,51558,51558,184614]]
def y777 : Mat := [[150413,150413,187268,150413,187268],[185126,150413,187268,150413,187268],[150413,185126,187268,150413,187268],[185126,185126,187268,150413,187268],[52133,52133,187268,52133,187268],[186638,186638,187268,186638,187268],[150413,150413,187268,185126,187268],[185126,150413,187268,185126,187268],[150413,185126,187268,185126,187268],[185126,185126,187268,185126,187268],[182606,182606,183173,182606,183173],[181094,181094,183173,181094,183173],[148334,148334,184622,148334,184622],[51566,51566,184622,51566,184622]]
def y868 : Mat := [[116101,116101,116101,188677,188677,188677],[83845,83845,83845,188677,188677,188677],[119062,83845,83845,188677,188677,188677],[83845,119062,83845,188677,188677,188677],[119062,119062,83845,188677,188677,188677],[83845,83845,119062,188677,188677,188677],[119062,83845,119062,188677,188677,188677],[83845,119062,119062,188677,188677,188677],[119062,119062,119062,188677,188677,188677],[86302,86302,86302,188677,188677,188677],[18262,18262,18262,19333,19333,19333],[17758,17758,17758,19333,19333,19333],[116038,116038,116038,184582,184582,184582],[83782,83782,83782,184582,184582,184582]]
def y869 : Mat := [[83853,83853,83853,83853,156996,120708],[119574,83853,83853,83853,156996,120708],[83853,119574,83853,83853,156996,120708],[119574,119574,83853,83853,156996,120708],[83853,83853,119574,83853,156996,120708],[119574,83853,119574,83853,156996,120708],[83853,119574,119574,83853,156996,120708],[119574,119574,119574,83853,156996,120708],[83853,83853,83853,119574,156996,120708],[119574,83853,83853,119574,156996,120708],[83853,119574,83853,119574,156996,120708],[119574,119574,83853,119574,156996,120708],[83853,83853,119574,119574,156996,120708],[119574,83853,119574,119574,156996,120708],[83853,119574,119574,119574,156996,120708],[119574,119574,119574,119574,156996,120708],[115542,115542,115542,115542,151830,116613],[82782,82782,82782,82782,84357,119070]]
def y870 : Mat := [[83853,83853,120708,83853,156996,120708],[119574,83853,120708,83853,156996,120708],[83853,119574,120708,83853,156996,120708],[119574,119574,120708,83853,156996,120708],[83853,83853,120708,119574,156996,120708],[119574,83853,120708,119574,156996,120708],[83853,119574,120708,119574,156996,120708],[119574,119574,120708,119574,156996,120708],[115542,115542,116613,115542,151830,116613],[82782,82782,119070,82782,84357,119070]]
def y872 : Mat := [[83853,83853,156429,83853,156996,156429],[119574,83853,156429,83853,156996,156429],[83853,119574,156429,83853,156996,156429],[119574,119574,156429,83853,156996,156429],[83853,83853,156429,119574,156996,156429],[119574,83853,156429,119574,156996,156429],[83853,119574,156429,119574,156996,156429],[119574,119574,156429,119574,156996,156429],[51030,51030,51597,51030,151830,51597],[83790,83790,152334,83790,84357,152334]]
def y873 : Mat := [[83853,83853,156996,83853,156996,120708],[119574,83853,156996,83853,156996,120708],[83853,119574,156996,83853,156996,120708],[119574,119574,156996,83853,156996,120708],[83853,83853,156996,119574,156996,120708],[119574,83853,156996,119574,156996,120708],[83853,119574,156996,119574,156996,120708],[119574,119574,156996,119574,156996,120708],[115542,115542,151830,115542,151830,116613],[82782,82782,84357,82782,84357,119070]]
def y874 : Mat := [[83853,83853,156996,83853,156996,156429],[119574,83853,156996,83853,156996,156429],[83853,119574,156996,83853,156996,156429],[119574,119574,156996,83853,156996,156429],[83853,83853,156996,119574,156996,156429],[119574,83853,156996,119574,156996,156429],[83853,119574,156996,119574,156996,156429],[119574,119574,156996,119574,156996,156429],[51030,51030,151830,51030,151830,51597],[83790,83790,84357,83790,84357,152334]]
def y879 : Mat := [[83853,83853,189764,189764,83853,189764],[119574,83853,189764,189764,83853,189764],[83853,119574,189764,189764,83853,189764],[119574,119574,189764,189764,83853,189764],[83853,83853,189764,189764,119574,189764],[119574,83853,189764,189764,119574,189764],[83853,119574,189764,189764,119574,189764],[119574,119574,189764,189764,119574,189764],[116046,116046,189764,189764,116046,189764],[50526,50526,189764,189764,50526,189764],[116109,116109,185732,185732,116109,185732],[86814,86814,88964,88964,86814,88964],[120078,120078,189701,189701,120078,189701],[51093,51093,188693,188693,51093,188693],[119574,119574,84869,84869,119574,84869],[83790,83790,84869,84869,83790,84869],[82782,82782,84869,84869,82782,84869],[83853,83853,184598,184598,83853,184598],[115542,115542,184598,184598,115542,184598],[51030,51030,184598,184598,51030,184598]]
def y887 : Mat := [[116054,189764,152342,189764,152342,116054],[83798,184598,84365,184598,84365,83798],[83798,84869,152342,84869,152342,83798],[83294,189764,84365,189764,84365,83294]]
def y893 : Mat := [[120708,83853,156996,83853,156996,120708],[120708,119574,156996,83853,156996,120708],[120708,83853,156996,119574,156996,120708],[120708,119574,156996,119574,156996,120708],[116613,115542,151830,115542,151830,116613],[119070,82782,84357,82782,84357,119070]]
def y914 : Mat := [[116566,190276,117133,116566,117133,190276],[83806,190276,152350,83806,152350,190276],[116062,117637,152350,116062,152350,117637],[116062,184606,117133,116062,117133,184606]]
def y916 : Mat := [[148357,148357,148357,188677,148357,188677],[51589,51589,51589,188677,51589,188677],[151822,51589,51589,188677,51589,188677],[51589,151822,51589,188677,51589,188677],[151822,151822,51589,188677,51589,188677],[51589,51589,151822,188677,51589,188677],[151822,51589,151822,188677,51589,188677],[51589,151822,151822,188677,51589,188677],[151822,151822,151822,188677,51589,188677],[51589,51589,51589,188677,151822,188677],[151822,51589,51589,188677,151822,188677],[51589,151822,51589,188677,151822,188677],[151822,151822,51589,188677,151822,188677],[51589,51589,151822,188677,151822,188677],[151822,51589,151822,188677,151822,188677],[51589,151822,151822,188677,151822,188677],[151822,151822,151822,188677,151822,188677],[53542,53542,53542,188677,53542,188677],[18766,18766,18766,19333,18766,19333],[17254,17254,17254,19333,17254,19333],[148294,148294,148294,184582,148294,184582],[51526,51526,51526,184582,51526,184582]]
def y918 : Mat := [[156429,83853,156429,83853,156996,156429],[156429,119574,156429,83853,156996,156429],[156429,83853,156429,119574,156996,156429],[156429,119574,156429,119574,156996,156429],[51597,51030,51597,51030,151830,51597],[152334,83790,152334,83790,84357,152334]]
def y919 : Mat := [[156429,83853,156996,83853,156996,156429],[156429,119574,156996,83853,156996,156429],[156429,83853,156996,119574,156996,156429],[156429,119574,156996,119574,156996,156429],[51597,51030,151830,51030,151830,51597],[152334,83790,84357,83790,84357,152334]]
def y925 : Mat := [[152964,116109,116109,116109,152964,189197],[88452,86814,86814,86814,88452,189197],[151830,51030,51030,51030,151830,52109],[84357,83790,83790,83790,84357,185102]]
def y933 : Mat := [[152342,116054,152342,189764,152342,116054],[84365,83798,84365,184598,84365,83798],[152342,83798,152342,84869,152342,83798],[84365,83294,84365,189764,84365,83294]]
def y936 : Mat := [[152342,152342,116054,117637,152342,116054],[84365,84365,83798,190276,84365,83798],[152342,84365,83798,190276,84365,83798],[84365,152342,83798,190276,84365,83798],[152342,152342,83798,190276,84365,83798],[84365,84365,83798,190276,152342,83798],[152342,84365,83798,190276,152342,83798],[84365,152342,83798,190276,152342,83798],[152342,152342,83798,190276,152342,83798],[84365,84365,83294,184606,84365,83294]]
def y937 : Mat := [[152342,152342,152342,189764,152342,116054],[84365,84365,84365,184598,84365,83798],[152342,152342,152342,84869,152342,83798],[84365,84365,84365,189764,84365,83294]]
def y938 : Mat := [[84365,84365,84365,189764,84365,189764],[152342,84365,84365,189764,84365,189764],[84365,152342,84365,189764,84365,189764],[152342,152342,84365,189764,84365,189764],[84365,84365,152342,189764,84365,189764],[152342,84365,152342,189764,84365,189764],[84365,152342,152342,189764,84365,189764],[152342,152342,152342,189764,84365,189764],[84365,84365,84365,189764,152342,189764],[152342,84365,84365,189764,152342,189764],[84365,152342,84365,189764,152342,189764],[152342,152342,84365,189764,152342,189764],[84365,84365,152342,189764,152342,189764],[152342,84365,152342,189764,152342,189764],[84365,152342,152342,189764,152342,189764],[152342,152342,152342,189764,152342,189764],[148814,148814,148814,189764,148814,189764],[50534,50534,50534,189764,50534,189764],[148877,148877,148877,185732,148877,185732],[86822,86822,86822,88964,86822,88964],[152846,152846,152846,189701,152846,189701],[51605,51605,51605,188693,51605,188693],[152342,152342,152342,84869,152342,84869],[84302,84302,84302,84869,84302,84869],[82790,82790,82790,84869,82790,84869],[84365,84365,84365,184598,84365,184598],[148310,148310,148310,184598,148310,184598],[51542,51542,51542,184598,51542,184598]]
def y941 : Mat := [[84365,84365,153988,84365,190276,153988],[152342,84365,153988,84365,190276,153988],[84365,152342,153988,84365,190276,153988],[152342,152342,153988,84365,190276,153988],[51605,51605,153988,51605,190276,153988],[152846,152846,153988,152846,190276,153988],[84365,84365,153988,152342,190276,153988],[152342,84365,153988,152342,190276,153988],[84365,152342,153988,152342,190276,153988],[152342,152342,153988,152342,190276,153988]]
def y942 : Mat := [[84365,84365,189197,84365,190276,189197],[152342,84365,189197,84365,190276,189197],[84365,152342,189197,84365,190276,189197],[152342,152342,189197,84365,190276,189197],[84365,84365,189197,152342,190276,189197],[152342,84365,189197,152342,190276,189197],[84365,152342,189197,152342,190276,189197],[152342,152342,189197,152342,190276,189197],[50534,50534,52109,50534,121732,52109],[148814,148814,185102,148814,186244,185102]]
def y944 : Mat := [[84365,84365,190276,84365,190276,153988],[152342,84365,190276,84365,190276,153988],[84365,152342,190276,84365,190276,153988],[152342,152342,190276,84365,190276,153988],[51605,51605,190276,51605,190276,153988],[152846,152846,190276,152846,190276,153988],[84365,84365,190276,152342,190276,153988],[152342,84365,190276,152342,190276,153988],[84365,152342,190276,152342,190276,153988],[152342,152342,190276,152342,190276,153988]]
def y945 : Mat := [[84365,84365,190276,84365,190276,189197],[152342,84365,190276,84365,190276,189197],[84365,152342,190276,84365,190276,189197],[152342,152342,190276,84365,190276,189197],[84365,84365,190276,152342,190276,189197],[152342,84365,190276,152342,190276,189197],[84365,152342,190276,152342,190276,189197],[152342,152342,190276,152342,190276,189197],[50534,50534,121732,50534,121732,52109],[148814,148814,186244,148814,186244,185102]]
def y946 : Mat := [[152342,152342,117637,117637,152342,116054],[84365,84365,190276,190276,84365,83798],[152342,84365,190276,190276,84365,83798],[84365,152342,190276,190276,84365,83798],[152342,152342,190276,190276,84365,83798],[84365,84365,190276,190276,152342,83798],[152342,84365,190276,190276,152342,83798],[84365,152342,190276,190276,152342,83798],[152342,152342,190276,190276,152342,83798],[84365,84365,184606,184606,84365,83294]]
def y955 : Mat := [[84365,189197,189197,84365,189764,189197],[152342,189197,189197,84365,189764,189197],[84365,189197,189197,152342,189764,189197],[152342,189197,189197,152342,189764,189197],[51542,52109,52109,51542,184598,52109],[84302,185102,185102,84302,84869,185102]]
def y956 : Mat := [[84365,189197,190276,84365,190276,189197],[152342,189197,190276,84365,190276,189197],[84365,189197,190276,152342,190276,189197],[152342,189197,190276,152342,190276,189197],[50534,52109,121732,50534,121732,52109],[148814,185102,186244,148814,186244,185102]]
def y958 : Mat := [[152342,189764,152342,189764,152342,116054],[84365,184598,84365,184598,84365,83798],[152342,84869,152342,84869,152342,83798],[84365,189764,84365,189764,84365,83294]]
def y960 : Mat := [[84365,189764,189197,84365,189764,189197],[152342,189764,189197,84365,189764,189197],[84365,189764,189197,152342,189764,189197],[152342,189764,189197,152342,189764,189197],[51542,184598,52109,51542,184598,52109],[84302,84869,185102,84302,84869,185102]]
def y998 : Mat := [[117133,116566,117133,116566,117133,190276],[152350,83806,152350,83806,152350,190276],[152350,116062,152350,116062,152350,117637],[117133,116062,117133,116062,117133,184606]]
def y1001 : Mat := [[117133,117133,116062,117133,116062,189764],[152350,117133,116062,117133,116062,189764],[117133,152350,116062,117133,116062,189764],[152350,152350,116062,117133,116062,189764],[117133,117133,116062,152350,116062,189764],[152350,117133,116062,152350,116062,189764],[117133,152350,116062,152350,116062,189764],[152350,152350,116062,152350,116062,189764],[152350,152350,83806,152350,83806,84869],[117133,117133,116566,117133,116566,184598]]
def y1002 : Mat := [[117133,117133,117133,116566,117133,190276],[152350,152350,152350,83806,152350,190276],[152350,152350,152350,116062,152350,117637],[117133,117133,117133,116062,117133,184606]]
def y1003 : Mat := [[117133,117133,117133,190276,117133,190276],[152350,117133,117133,190276,117133,190276],[117133,152350,117133,190276,117133,190276],[152350,152350,117133,190276,117133,190276],[117133,117133,152350,190276,117133,190276],[152350,117133,152350,190276,117133,190276],[117133,152350,152350,190276,117133,190276],[152350,152350,152350,190276,117133,190276],[117133,117133,117133,190276,152350,190276],[152350,117133,117133,190276,152350,190276],[117133,152350,117133,190276,152350,190276],[152350,152350,117133,190276,152350,190276],[117133,117133,152350,190276,152350,190276],[152350,117133,152350,190276,152350,190276],[117133,152350,152350,190276,152350,190276],[152350,152350,152350,190276,152350,190276],[149326,149326,149326,190276,149326,190276],[51046,51046,51046,190276,51046,190276],[149389,149389,149389,186244,149389,186244],[119590,119590,119590,121732,119590,121732],[153358,153358,153358,190213,153358,190213],[51613,51613,51613,188701,51613,188701],[152350,152350,152350,117637,152350,117637],[117070,117070,117070,117637,117070,117637],[115558,115558,115558,117637,115558,117637],[117133,117133,117133,184606,117133,184606],[148318,148318,148318,184606,148318,184606],[51550,51550,51550,184606,51550,184606]]
def y1005 : Mat := [[117133,117133,153988,117133,153988,189764],[152350,117133,153988,117133,153988,189764],[117133,152350,153988,117133,153988,189764],[152350,152350,153988,117133,153988,189764],[117133,117133,153988,152350,153988,189764],[152350,117133,153988,152350,153988,189764],[117133,152350,153988,152350,153988,189764],[152350,152350,153988,152350,153988,189764],[149326,149326,149893,149326,149893,189701],[51046,51046,151846,51046,151846,188693]]
def y1006 : Mat := [[149389,149389,189197,149389,189764,189197],[117133,117133,189197,117133,189764,189197],[152350,117133,189197,117133,189764,189197],[117133,152350,189197,117133,189764,189197],[152350,152350,189197,117133,189764,189197],[117133,117133,189197,152350,189764,189197],[152350,117133,189197,152350,189764,189197],[117133,152350,189197,152350,189764,189197],[152350,152350,189197,152350,189764,189197],[119590,119590,189197,119590,189764,189197]]
def y1007 : Mat := [[117133,117133,189764,117133,116062,189764],[152350,117133,189764,117133,116062,189764],[117133,152350,189764,117133,116062,189764],[152350,152350,189764,117133,116062,189764],[117133,117133,189764,152350,116062,189764],[152350,117133,189764,152350,116062,189764],[117133,152350,189764,152350,116062,189764],[152350,152350,189764,152350,116062,189764],[152350,152350,84869,152350,83806,84869],[117133,117133,184598,117133,116566,184598]]
def y1008 : Mat := [[117133,117133,189764,117133,153988,189764],[152350,117133,189764,117133,153988,189764],[117133,152350,189764,117133,153988,189764],[152350,152350,189764,117133,153988,189764],[117133,117133,189764,152350,153988,189764],[152350,117133,189764,152350,153988,189764],[117133,152350,189764,152350,153988,189764],[152350,152350,189764,152350,153988,189764],[149326,149326,189701,149326,149893,189701],[51046,51046,188693,51046,151846,188693]]
def y1009 : Mat := [[149389,149389,189764,149389,189764,189197],[117133,117133,189764,117133,189764,189197],[152350,117133,189764,117133,189764,189197],[117133,152350,189764,117133,189764,189197],[152350,152350,189764,117133,189764,189197],[117133,117133,189764,152350,189764,189197],[152350,117133,189764,152350,189764,189197],[117133,152350,189764,152350,189764,189197],[152350,152350,189764,152350,189764,189197],[119590,119590,189764,119590,189764,189197]]
def y1010 : Mat := [[117133,117133,190276,190276,117133,190276],[152350,117133,190276,190276,117133,190276],[117133,152350,190276,190276,117133,190276],[152350,152350,190276,190276,117133,190276],[117133,117133,190276,190276,152350,190276],[152350,117133,190276,190276,152350,190276],[117133,152350,190276,190276,152350,190276],[152350,152350,190276,190276,152350,190276],[149326,149326,190276,190276,149326,190276],[51046,51046,190276,190276,51046,190276],[149389,149389,186244,186244,149389,186244],[119590,119590,121732,121732,119590,121732],[153358,153358,190213,190213,153358,190213],[51613,51613,188701,188701,51613,188701],[152350,152350,117637,117637,152350,117637],[117070,117070,117637,117637,117070,117637],[115558,115558,117637,117637,115558,117637],[117133,117133,184606,184606,117133,184606],[148318,148318,184606,184606,148318,184606],[51550,51550,184606,184606,51550,184606]]
def y1012 : Mat := [[117133,153988,153988,153988,117133,190276],[152350,153988,153988,153988,117133,190276],[117133,153988,153988,153988,152350,190276],[152350,153988,153988,153988,152350,190276],[115558,151846,151846,151846,115558,117637],[148318,149893,149893,149893,148318,184606]]
def y1013 : Mat := [[117133,153988,189764,117133,153988,189764],[152350,153988,189764,117133,153988,189764],[117133,153988,189764,152350,153988,189764],[152350,153988,189764,152350,153988,189764],[149326,149893,189701,149326,149893,189701],[51046,151846,188693,51046,151846,188693]]
def y1022 : Mat := [[117133,190276,117133,116566,117133,190276],[152350,190276,152350,83806,152350,190276],[152350,117637,152350,116062,152350,117637],[117133,184606,117133,116062,117133,184606]]
def y1024 : Mat := [[117133,190276,153988,153988,117133,190276],[152350,190276,153988,153988,117133,190276],[117133,190276,153988,153988,152350,190276],[152350,190276,153988,153988,152350,190276],[115558,117637,151846,151846,115558,117637],[148318,184606,149893,149893,148318,184606]]
def y1033 : Mat := [[117141,117141,117141,117141,190284,189717],[152862,117141,117141,117141,190284,189717],[117141,152862,117141,117141,190284,189717],[152862,152862,117141,117141,190284,189717],[117141,117141,152862,117141,190284,189717],[152862,117141,152862,117141,190284,189717],[117141,152862,152862,117141,190284,189717],[152862,152862,152862,117141,190284,189717],[117141,117141,117141,152862,190284,189717],[152862,117141,117141,152862,190284,189717],[117141,152862,117141,152862,190284,189717],[152862,152862,117141,152862,190284,189717],[117141,117141,152862,152862,190284,189717],[152862,117141,152862,152862,190284,189717],[117141,152862,152862,152862,190284,189717],[152862,152862,152862,152862,190284,189717],[84318,84318,84318,84318,185118,84885],[117078,117078,117078,117078,117645,185622]]
def y1034 : Mat := [[117141,117141,153996,117141,190284,153996],[152862,117141,153996,117141,190284,153996],[117141,152862,153996,117141,190284,153996],[152862,152862,153996,117141,190284,153996],[117141,117141,153996,152862,190284,153996],[152862,117141,153996,152862,190284,153996],[117141,152862,153996,152862,190284,153996],[152862,152862,153996,152862,190284,153996],[148830,148830,149901,148830,185118,149901],[116070,116070,152358,116070,117645,152358]]
def y1035 : Mat := [[117141,117141,189717,117141,190284,189717],[152862,117141,189717,117141,190284,189717],[117141,152862,189717,117141,190284,189717],[152862,152862,189717,117141,190284,189717],[117141,117141,189717,152862,190284,189717],[152862,117141,189717,152862,190284,189717],[117141,152862,189717,152862,190284,189717],[152862,152862,189717,152862,190284,189717],[84318,84318,84885,84318,185118,84885],[117078,117078,185622,117078,117645,185622]]
def y1037 : Mat := [[117141,117141,190276,190276,117141,190276],[152862,117141,190276,190276,117141,190276],[117141,152862,190276,190276,117141,190276],[152862,152862,190276,190276,117141,190276],[117141,117141,190276,190276,152862,190276],[152862,117141,190276,190276,152862,190276],[117141,152862,190276,190276,152862,190276],[152862,152862,190276,190276,152862,190276],[149334,149334,190276,190276,149334,190276],[83814,83814,190276,190276,83814,190276],[149397,149397,186244,186244,149397,186244],[120102,120102,121732,121732,120102,121732],[153366,153366,190213,190213,153366,190213],[84381,84381,188701,188701,84381,188701],[152862,152862,117637,117637,152862,117637],[117078,117078,117637,117637,117078,117637],[116070,116070,117637,117637,116070,117637],[117141,117141,184606,184606,117141,184606],[148830,148830,184606,184606,148830,184606],[84318,84318,184606,184606,84318,184606]]
def y1038 : Mat := [[117141,117141,190284,117141,190284,153996],[152862,117141,190284,117141,190284,153996],[117141,152862,190284,117141,190284,153996],[152862,152862,190284,117141,190284,153996],[117141,117141,190284,152862,190284,153996],[152862,117141,190284,152862,190284,153996],[117141,152862,190284,152862,190284,153996],[152862,152862,190284,152862,190284,153996],[148830,148830,185118,148830,185118,149901],[116070,116070,117645,116070,117645,152358]]
def y1039 : Mat := [[117141,117141,190284,117141,190284,189717],[152862,117141,190284,117141,190284,189717],[117141,152862,190284,117141,190284,189717],[152862,152862,190284,117141,190284,189717],[117141,117141,190284,152862,190284,189717],[152862,117141,190284,152862,190284,189717],[117141,152862,190284,152862,190284,189717],[152862,152862,190284,152862,190284,189717],[84318,84318,185118,84318,185118,84885],[117078,117078,117645,117078,117645,185622]]
def y1065 : Mat := [[153988,84365,190276,84365,190276,153988],[153988,152342,190276,84365,190276,153988],[153988,51605,190276,51605,190276,153988],[153988,152846,190276,152846,190276,153988],[153988,84365,190276,152342,190276,153988],[153988,152342,190276,152342,190276,153988]]
def y1067 : Mat := [[153988,153366,153366,153366,190221,153988],[153988,84381,84381,84381,189213,153988],[149893,148830,148830,148830,185118,149893],[151846,116070,116070,116070,117645,151846]]
def y1070 : Mat := [[153988,190221,153366,153366,190221,153988],[153988,189213,84381,84381,189213,153988],[149893,185118,148830,148830,185118,149893],[151846,117645,116070,116070,117645,151846]]
def y1072 : Mat := [[153996,117141,153996,117141,190284,153996],[153996,152862,153996,117141,190284,153996],[153996,117141,153996,152862,190284,153996],[153996,152862,153996,152862,190284,153996],[149901,148830,149901,148830,185118,149901],[152358,116070,152358,116070,117645,152358]]
def y1073 : Mat := [[153996,117141,190284,117141,190284,153996],[153996,152862,190284,117141,190284,153996],[153996,117141,190284,152862,190284,153996],[153996,152862,190284,152862,190284,153996],[149901,148830,185118,148830,185118,149901],[152358,116070,117645,116070,117645,152358]]
def y1097 : Mat := [[188685,188685,51597,51597,188685,51597],[189189,189189,152334,152334,189189,152334],[189252,189252,148302,148302,189252,148302],[184590,184590,148302,148302,184590,148302],[52101,52101,51534,51534,52101,51534],[184590,52101,51534,51534,52101,51534],[52101,184590,51534,51534,52101,51534],[184590,184590,51534,51534,52101,51534],[52101,52101,51534,51534,184590,51534],[184590,52101,51534,51534,184590,51534],[52101,184590,51534,51534,184590,51534],[184590,184590,51534,51534,184590,51534],[189252,189252,50022,50022,189252,50022],[52101,52101,50022,50022,52101,50022]]
def y1100 : Mat := [[189197,116109,116109,116109,152964,189197],[189197,86814,86814,86814,88452,189197],[52109,51030,51030,51030,151830,52109],[185102,83790,83790,83790,84357,185102]]
def y1101 : Mat := [[189197,152964,116109,116109,152964,189197],[189197,88452,86814,86814,88452,189197],[52109,151830,51030,51030,151830,52109],[185102,84357,83790,83790,84357,185102]]
def y1102 : Mat := [[189197,149389,189764,149389,189764,189197],[189197,117133,189764,117133,189764,189197],[189197,152350,189764,117133,189764,189197],[189197,117133,189764,152350,189764,189197],[189197,152350,189764,152350,189764,189197],[189197,119590,189764,119590,189764,189197]]
def y1106 : Mat := [[189764,84365,84365,189764,84365,189764],[189764,152342,84365,189764,84365,189764],[189764,84365,152342,189764,84365,189764],[189764,152342,152342,189764,84365,189764],[189764,84365,84365,189764,152342,189764],[189764,152342,84365,189764,152342,189764],[189764,84365,152342,189764,152342,189764],[189764,152342,152342,189764,152342,189764],[189764,148814,148814,189764,148814,189764],[189764,50534,50534,189764,50534,189764],[185732,148877,148877,185732,148877,185732],[88964,86822,86822,88964,86822,88964],[189701,152846,152846,189701,152846,189701],[188693,51605,51605,188693,51605,188693],[84869,152342,152342,84869,152342,84869],[84869,84302,84302,84869,84302,84869],[84869,82790,82790,84869,82790,84869],[184598,84365,84365,184598,84365,184598],[184598,148310,148310,184598,148310,184598],[184598,51542,51542,184598,51542,184598]]
def y1113 : Mat := [[189764,117133,116062,117133,116062,189764],[189764,152350,116062,117133,116062,189764],[189764,117133,116062,152350,116062,189764],[189764,152350,116062,152350,116062,189764],[84869,152350,83806,152350,83806,84869],[184598,117133,116566,117133,116566,184598]]
def y1116 : Mat := [[189764,189764,152342,189764,152342,116054],[184598,184598,84365,184598,84365,83798],[84869,84869,152342,84869,152342,83798],[189764,189764,84365,189764,84365,83294]]
def y1117 : Mat := [[188693,188693,188693,188693,83861,83861],[189701,189701,189701,189701,120086,120086],[189764,189764,189764,189764,116054,116054],[184598,184598,184598,184598,116054,116054],[84869,84869,84869,84869,83798,83798],[184598,84869,84869,84869,83798,83798],[84869,184598,84869,84869,83798,83798],[184598,184598,84869,84869,83798,83798],[84869,84869,184598,84869,83798,83798],[184598,84869,184598,84869,83798,83798],[84869,184598,184598,84869,83798,83798],[184598,184598,184598,84869,83798,83798],[84869,84869,84869,184598,83798,83798],[184598,84869,84869,184598,83798,83798],[84869,184598,84869,184598,83798,83798],[184598,184598,84869,184598,83798,83798],[84869,84869,184598,184598,83798,83798],[184598,84869,184598,184598,83798,83798],[84869,184598,184598,184598,83798,83798],[184598,184598,184598,184598,83798,83798],[189764,189764,189764,189764,83294,83294],[84869,84869,84869,84869,83294,83294]]
def y1156 : Mat := [[189717,117141,190284,117141,190284,189717],[189717,152862,190284,117141,190284,189717],[189717,117141,190284,152862,190284,189717],[189717,152862,190284,152862,190284,189717],[84885,84318,185118,84318,185118,84885],[185622,117078,117645,117078,117645,185622]]
def y1162 : Mat := [[117637,152342,116054,117637,152342,116054],[190276,84365,83798,190276,84365,83798],[190276,152342,83798,190276,84365,83798],[190276,84365,83798,190276,152342,83798],[190276,152342,83798,190276,152342,83798],[184606,84365,83294,184606,84365,83294]]
def y1169 : Mat := [[190276,190276,117133,116566,117133,190276],[190276,190276,152350,83806,152350,190276],[117637,117637,152350,116062,152350,117637],[184606,184606,117133,116062,117133,184606]]
def y1170 : Mat := [[186244,186244,186244,186244,116629,116629],[121732,121732,121732,121732,120094,120094],[190276,190276,190276,190276,116566,116566],[117637,117637,117637,117637,116566,116566],[117637,117637,117637,117637,116062,116062],[184606,117637,117637,117637,116062,116062],[117637,184606,117637,117637,116062,116062],[184606,184606,117637,117637,116062,116062],[117637,117637,184606,117637,116062,116062],[184606,117637,184606,117637,116062,116062],[117637,184606,184606,117637,116062,116062],[184606,184606,184606,117637,116062,116062],[117637,117637,117637,184606,116062,116062],[184606,117637,117637,184606,116062,116062],[117637,184606,117637,184606,116062,116062],[184606,184606,117637,184606,116062,116062],[117637,117637,184606,184606,116062,116062],[184606,117637,184606,184606,116062,116062],[117637,184606,184606,184606,116062,116062],[184606,184606,184606,184606,116062,116062],[190276,190276,190276,190276,83806,83806],[184606,184606,184606,184606,83806,83806]]
def y1177 : Mat := [[190221,153366,153366,153366,190221,153988],[189213,84381,84381,84381,189213,153988],[185118,148830,148830,148830,185118,149893],[117645,116070,116070,116070,117645,151846]]
def y1191 : Mat := [[117653,117653,117653,187268,187268,187268],[185630,117653,117653,187268,187268,187268],[117653,185630,117653,187268,187268,187268],[185630,185630,117653,187268,187268,187268],[84893,84893,84893,187268,187268,187268],[186134,186134,186134,187268,187268,187268],[117653,117653,185630,187268,187268,187268],[185630,117653,185630,187268,187268,187268],[117653,185630,185630,187268,187268,187268],[185630,185630,185630,187268,187268,187268],[182102,182102,182102,183173,183173,183173],[181598,181598,181598,183173,183173,183173],[116078,116078,116078,184622,184622,184622],[83822,83822,83822,184622,184622,184622]]
def y1222 : Mat := [[190788,190788,149838,149838,149838,190788],[190788,190788,51558,51558,51558,190788],[186756,186756,149901,149901,149901,186756],[154500,154500,152358,152358,152358,154500],[150405,150405,149838,149838,149838,150405],[150405,150405,148326,148326,148326,150405],[184614,150405,148326,148326,148326,150405],[150405,184614,148326,148326,148326,150405],[184614,184614,148326,148326,148326,150405],[150405,150405,148326,148326,148326,184614],[184614,150405,148326,148326,148326,184614],[150405,184614,148326,148326,148326,184614],[184614,184614,148326,148326,148326,184614],[184614,184614,51558,51558,51558,184614]]
def y1244 : Mat := [[150413,150413,150413,187268,150413,187268],[185126,150413,150413,187268,150413,187268],[150413,185126,150413,187268,150413,187268],[185126,185126,150413,187268,150413,187268],[150413,150413,185126,187268,150413,187268],[185126,150413,185126,187268,150413,187268],[150413,185126,185126,187268,150413,187268],[185126,185126,185126,187268,150413,187268],[52133,52133,52133,187268,52133,187268],[186638,186638,186638,187268,186638,187268],[150413,150413,150413,187268,185126,187268],[185126,150413,150413,187268,185126,187268],[150413,185126,150413,187268,185126,187268],[185126,185126,150413,187268,185126,187268],[150413,150413,185126,187268,185126,187268],[185126,150413,185126,187268,185126,187268],[150413,185126,185126,187268,185126,187268],[185126,185126,185126,187268,185126,187268],[182606,182606,182606,183173,182606,183173],[181094,181094,181094,183173,181094,183173],[148334,148334,148334,184622,148334,184622],[51566,51566,51566,184622,51566,184622]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s0 : (((((evolve x210 ybase=y1 ∧ evolve x216 ybase=y2) ∧ (evolve x218 ybase=y4 ∧ evolve x265 ybase=y5)) ∧ ((evolve x288 ybase=y8 ∧ evolve x289 ybase=y9) ∧ (evolve x320 ybase=y10 ∧ evolve x329 ybase=y12))) ∧ (((evolve x336 ybase=y13 ∧ evolve x338 ybase=y14) ∧ (evolve x344 ybase=y15 ∧ evolve x352 ybase=y16)) ∧ ((evolve x360 ybase=y18 ∧ evolve x209 y13=y27) ∧ (evolve x210 y1=y28 ∧ evolve x218 y4=y29)))) ∧ ((((evolve x218 y13=y30 ∧ evolve x264 y10=y32) ∧ (evolve x272 y2=y33 ∧ evolve x272 y5=y34)) ∧ ((evolve x272 y12=y36 ∧ evolve x273 y1=y37) ∧ (evolve x273 y13=y40 ∧ evolve x281 y15=y53))) ∧ (((evolve x282 y15=y54 ∧ evolve x288 y13=y59) ∧ (evolve x289 y16=y60 ∧ evolve x320 y10=y61)) ∧ ((evolve x328 y5=y63 ∧ evolve x336 y12=y64) ∧ (evolve x344 y8=y75 ∧ evolve x344 y12=y76))))) := by
  have h : ((((((evolve x210 ybase==y1 && evolve x216 ybase==y2) && (evolve x218 ybase==y4 && evolve x265 ybase==y5)) && ((evolve x288 ybase==y8 && evolve x289 ybase==y9) && (evolve x320 ybase==y10 && evolve x329 ybase==y12))) && (((evolve x336 ybase==y13 && evolve x338 ybase==y14) && (evolve x344 ybase==y15 && evolve x352 ybase==y16)) && ((evolve x360 ybase==y18 && evolve x209 y13==y27) && (evolve x210 y1==y28 && evolve x218 y4==y29)))) && ((((evolve x218 y13==y30 && evolve x264 y10==y32) && (evolve x272 y2==y33 && evolve x272 y5==y34)) && ((evolve x272 y12==y36 && evolve x273 y1==y37) && (evolve x273 y13==y40 && evolve x281 y15==y53))) && (((evolve x282 y15==y54 && evolve x288 y13==y59) && (evolve x289 y16==y60 && evolve x320 y10==y61)) && ((evolve x328 y5==y63 && evolve x336 y12==y64) && (evolve x344 y8==y75 && evolve x344 y12==y76)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s1 : (((((evolve x345 y8=y79 ∧ evolve x345 y9=y80) ∧ (evolve x345 y14=y81 ∧ evolve x353 y18=y93)) ∧ ((evolve x360 y18=y98 ∧ evolve x209 y33=y117) ∧ (evolve x209 y34=y118 ∧ evolve x209 y36=y120))) ∧ (((evolve x218 y53=y136 ∧ evolve x265 y63=y138) ∧ (evolve x273 y64=y142 ∧ evolve x273 y75=y144)) ∧ ((evolve x273 y76=y145 ∧ evolve x281 y30=y157) ∧ (evolve x281 y59=y158 ∧ evolve x281 y64=y159)))) ∧ ((((evolve x282 y79=y177 ∧ evolve x282 y80=y178) ∧ (evolve x282 y81=y179 ∧ evolve x288 y53=y194)) ∧ ((evolve x289 y60=y195 ∧ evolve x320 y32=y199) ∧ (evolve x320 y61=y200 ∧ evolve x336 y27=y205))) ∧ (((evolve x336 y28=y206 ∧ evolve x336 y37=y207) ∧ (evolve x336 y40=y210 ∧ evolve x344 y29=y219)) ∧ ((evolve x344 y37=y220 ∧ evolve x344 y53=y224) ∧ (evolve x344 y54=y225 ∧ evolve x360 y93=y262))))) := by
  have h : ((((((evolve x345 y8==y79 && evolve x345 y9==y80) && (evolve x345 y14==y81 && evolve x353 y18==y93)) && ((evolve x360 y18==y98 && evolve x209 y33==y117) && (evolve x209 y34==y118 && evolve x209 y36==y120))) && (((evolve x218 y53==y136 && evolve x265 y63==y138) && (evolve x273 y64==y142 && evolve x273 y75==y144)) && ((evolve x273 y76==y145 && evolve x281 y30==y157) && (evolve x281 y59==y158 && evolve x281 y64==y159)))) && ((((evolve x282 y79==y177 && evolve x282 y80==y178) && (evolve x282 y81==y179 && evolve x288 y53==y194)) && ((evolve x289 y60==y195 && evolve x320 y32==y199) && (evolve x320 y61==y200 && evolve x336 y27==y205))) && (((evolve x336 y28==y206 && evolve x336 y37==y207) && (evolve x336 y40==y210 && evolve x344 y29==y219)) && ((evolve x344 y37==y220 && evolve x344 y53==y224) && (evolve x344 y54==y225 && evolve x360 y93==y262)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s2 : (((((evolve x360 y98=y263 ∧ evolve x208 y200=y294) ∧ (evolve x209 y117=y295 ∧ evolve x209 y120=y297)) ∧ ((evolve x210 y220=y309 ∧ evolve x216 y117=y310) ∧ (evolve x218 y157=y312 ∧ evolve x264 y199=y316))) ∧ (((evolve x265 y118=y317 ∧ evolve x265 y138=y319) ∧ (evolve x272 y117=y321 ∧ evolve x272 y118=y322)) ∧ ((evolve x273 y207=y332 ∧ evolve x273 y210=y333) ∧ (evolve x281 y136=y349 ∧ evolve x281 y224=y356)))) ∧ ((((evolve x282 y177=y371 ∧ evolve x282 y179=y372) ∧ (evolve x288 y144=y387 ∧ evolve x288 y158=y388)) ∧ ((evolve x288 y194=y389 ∧ evolve x289 y178=y391) ∧ (evolve x289 y195=y392 ∧ evolve x329 y142=y401))) ∧ (((evolve x329 y145=y402 ∧ evolve x329 y159=y403) ∧ (evolve x336 y157=y406 ∧ evolve x336 y158=y407)) ∧ ((evolve x336 y159=y408 ∧ evolve x336 y205=y409) ∧ (evolve x336 y206=y410 ∧ evolve x338 y179=y432))))) := by
  have h : ((((((evolve x360 y98==y263 && evolve x208 y200==y294) && (evolve x209 y117==y295 && evolve x209 y120==y297)) && ((evolve x210 y220==y309 && evolve x216 y117==y310) && (evolve x218 y157==y312 && evolve x264 y199==y316))) && (((evolve x265 y118==y317 && evolve x265 y138==y319) && (evolve x272 y117==y321 && evolve x272 y118==y322)) && ((evolve x273 y207==y332 && evolve x273 y210==y333) && (evolve x281 y136==y349 && evolve x281 y224==y356)))) && ((((evolve x282 y177==y371 && evolve x282 y179==y372) && (evolve x288 y144==y387 && evolve x288 y158==y388)) && ((evolve x288 y194==y389 && evolve x289 y178==y391) && (evolve x289 y195==y392 && evolve x329 y142==y401))) && (((evolve x329 y145==y402 && evolve x329 y159==y403) && (evolve x336 y157==y406 && evolve x336 y158==y407)) && ((evolve x336 y159==y408 && evolve x336 y205==y409) && (evolve x336 y206==y410 && evolve x338 y179==y432)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s3 : (((((evolve x344 y144=y435 ∧ evolve x344 y145=y436) ∧ (evolve x344 y219=y439 ∧ evolve x344 y220=y440)) ∧ ((evolve x344 y224=y442 ∧ evolve x344 y225=y443) ∧ (evolve x345 y178=y447 ∧ evolve x345 y179=y448))) ∧ (((evolve x346 y263=y461 ∧ evolve x353 y262=y479) ∧ (evolve x208 y294=y539 ∧ evolve x209 y295=y541)) ∧ ((evolve x209 y297=y542 ∧ evolve x209 y310=y544) ∧ (evolve x209 y317=y546 ∧ evolve x209 y321=y547)))) ∧ ((((evolve x209 y322=y548 ∧ evolve x209 y409=y555) ∧ (evolve x210 y332=y557 ∧ evolve x218 y349=y567)) ∧ ((evolve x264 y316=y573 ∧ evolve x272 y297=y580) ∧ (evolve x273 y309=y582 ∧ evolve x273 y332=y583))) ∧ (((evolve x273 y333=y584 ∧ evolve x273 y387=y592) ∧ (evolve x273 y402=y594 ∧ evolve x273 y435=y597)) ∧ ((evolve x273 y436=y598 ∧ evolve x273 y440=y599) ∧ (evolve x281 y312=y617 ∧ evolve x281 y349=y618))))) := by
  have h : ((((((evolve x344 y144==y435 && evolve x344 y145==y436) && (evolve x344 y219==y439 && evolve x344 y220==y440)) && ((evolve x344 y224==y442 && evolve x344 y225==y443) && (evolve x345 y178==y447 && evolve x345 y179==y448))) && (((evolve x346 y263==y461 && evolve x353 y262==y479) && (evolve x208 y294==y539 && evolve x209 y295==y541)) && ((evolve x209 y297==y542 && evolve x209 y310==y544) && (evolve x209 y317==y546 && evolve x209 y321==y547)))) && ((((evolve x209 y322==y548 && evolve x209 y409==y555) && (evolve x210 y332==y557 && evolve x218 y349==y567)) && ((evolve x264 y316==y573 && evolve x272 y297==y580) && (evolve x273 y309==y582 && evolve x273 y332==y583))) && (((evolve x273 y333==y584 && evolve x273 y387==y592) && (evolve x273 y402==y594 && evolve x273 y435==y597)) && ((evolve x273 y436==y598 && evolve x273 y440==y599) && (evolve x281 y312==y617 && evolve x281 y349==y618)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s4 : (((((evolve x281 y356=y619 ∧ evolve x281 y388=y623) ∧ (evolve x281 y403=y624 ∧ evolve x281 y406=y625)) ∧ ((evolve x281 y407=y626 ∧ evolve x281 y408=y627) ∧ (evolve x281 y442=y634 ∧ evolve x282 y371=y638))) ∧ (((evolve x282 y372=y639 ∧ evolve x282 y391=y641) ∧ (evolve x282 y432=y644 ∧ evolve x282 y443=y646)) ∧ ((evolve x282 y447=y647 ∧ evolve x282 y448=y648) ∧ (evolve x288 y389=y661 ∧ evolve x288 y407=y662)))) ∧ ((((evolve x328 y319=y673 ∧ evolve x329 y401=y682) ∧ (evolve x329 y436=y683 ∧ evolve x336 y332=y687)) ∧ ((evolve x336 y401=y691 ∧ evolve x336 y410=y692) ∧ (evolve x344 y349=y719 ∧ evolve x344 y389=y724))) ∧ (((evolve x344 y439=y730 ∧ evolve x345 y371=y734) ∧ (evolve x346 y461=y744 ∧ evolve x352 y392=y760)) ∧ ((evolve x353 y479=y777 ∧ evolve x208 y539=y868) ∧ (evolve x209 y541=y869 ∧ evolve x209 y544=y870))))) := by
  have h : ((((((evolve x281 y356==y619 && evolve x281 y388==y623) && (evolve x281 y403==y624 && evolve x281 y406==y625)) && ((evolve x281 y407==y626 && evolve x281 y408==y627) && (evolve x281 y442==y634 && evolve x282 y371==y638))) && (((evolve x282 y372==y639 && evolve x282 y391==y641) && (evolve x282 y432==y644 && evolve x282 y443==y646)) && ((evolve x282 y447==y647 && evolve x282 y448==y648) && (evolve x288 y389==y661 && evolve x288 y407==y662)))) && ((((evolve x328 y319==y673 && evolve x329 y401==y682) && (evolve x329 y436==y683 && evolve x336 y332==y687)) && ((evolve x336 y401==y691 && evolve x336 y410==y692) && (evolve x344 y349==y719 && evolve x344 y389==y724))) && (((evolve x344 y439==y730 && evolve x345 y371==y734) && (evolve x346 y461==y744 && evolve x352 y392==y760)) && ((evolve x353 y479==y777 && evolve x208 y539==y868) && (evolve x209 y541==y869 && evolve x209 y544==y870)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s5 : (((((evolve x209 y546=y872 ∧ evolve x209 y547=y873) ∧ (evolve x209 y548=y874 ∧ evolve x209 y555=y879)) ∧ ((evolve x210 y687=y887 ∧ evolve x216 y547=y893) ∧ (evolve x218 y719=y914 ∧ evolve x264 y573=y916))) ∧ (((evolve x265 y546=y918 ∧ evolve x265 y548=y919) ∧ (evolve x272 y542=y925 ∧ evolve x273 y557=y933)) ∧ ((evolve x273 y582=y936 ∧ evolve x273 y583=y937) ∧ (evolve x273 y584=y938 ∧ evolve x273 y592=y941)))) ∧ ((((evolve x273 y594=y942 ∧ evolve x273 y597=y944) ∧ (evolve x273 y598=y945 ∧ evolve x273 y599=y946)) ∧ ((evolve x273 y682=y955 ∧ evolve x273 y683=y956) ∧ (evolve x273 y687=y958 ∧ evolve x273 y691=y960))) ∧ (((evolve x281 y567=y998 ∧ evolve x281 y617=y1001) ∧ (evolve x281 y618=y1002 ∧ evolve x281 y619=y1003)) ∧ ((evolve x281 y623=y1005 ∧ evolve x281 y624=y1006) ∧ (evolve x281 y625=y1007 ∧ evolve x281 y626=y1008))))) := by
  have h : ((((((evolve x209 y546==y872 && evolve x209 y547==y873) && (evolve x209 y548==y874 && evolve x209 y555==y879)) && ((evolve x210 y687==y887 && evolve x216 y547==y893) && (evolve x218 y719==y914 && evolve x264 y573==y916))) && (((evolve x265 y546==y918 && evolve x265 y548==y919) && (evolve x272 y542==y925 && evolve x273 y557==y933)) && ((evolve x273 y582==y936 && evolve x273 y583==y937) && (evolve x273 y584==y938 && evolve x273 y592==y941)))) && ((((evolve x273 y594==y942 && evolve x273 y597==y944) && (evolve x273 y598==y945 && evolve x273 y599==y946)) && ((evolve x273 y682==y955 && evolve x273 y683==y956) && (evolve x273 y687==y958 && evolve x273 y691==y960))) && (((evolve x281 y567==y998 && evolve x281 y617==y1001) && (evolve x281 y618==y1002 && evolve x281 y619==y1003)) && ((evolve x281 y623==y1005 && evolve x281 y624==y1006) && (evolve x281 y625==y1007 && evolve x281 y626==y1008)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s6 : (((((evolve x281 y627=y1009 ∧ evolve x281 y634=y1010) ∧ (evolve x281 y661=y1012 ∧ evolve x281 y662=y1013)) ∧ ((evolve x281 y719=y1022 ∧ evolve x281 y724=y1024) ∧ (evolve x282 y639=y1033 ∧ evolve x282 y641=y1034))) ∧ (((evolve x282 y644=y1035 ∧ evolve x282 y646=y1037) ∧ (evolve x282 y647=y1038 ∧ evolve x282 y648=y1039)) ∧ ((evolve x288 y597=y1065 ∧ evolve x288 y638=y1067) ∧ (evolve x288 y734=y1070 ∧ evolve x289 y641=y1072)))) ∧ ((((evolve x289 y647=y1073 ∧ evolve x328 y673=y1097) ∧ (evolve x329 y542=y1100 ∧ evolve x329 y580=y1101)) ∧ ((evolve x329 y627=y1102 ∧ evolve x336 y584=y1106) ∧ (evolve x336 y617=y1113 ∧ evolve x336 y687=y1116))) ∧ (((evolve x336 y692=y1117 ∧ evolve x338 y648=y1156) ∧ (evolve x344 y582=y1162 ∧ evolve x344 y719=y1169)) ∧ ((evolve x344 y730=y1170 ∧ evolve x345 y638=y1177) ∧ (evolve x346 y744=y1191 ∧ evolve x352 y760=y1222))))) := by
  have h : ((((((evolve x281 y627==y1009 && evolve x281 y634==y1010) && (evolve x281 y661==y1012 && evolve x281 y662==y1013)) && ((evolve x281 y719==y1022 && evolve x281 y724==y1024) && (evolve x282 y639==y1033 && evolve x282 y641==y1034))) && (((evolve x282 y644==y1035 && evolve x282 y646==y1037) && (evolve x282 y647==y1038 && evolve x282 y648==y1039)) && ((evolve x288 y597==y1065 && evolve x288 y638==y1067) && (evolve x288 y734==y1070 && evolve x289 y641==y1072)))) && ((((evolve x289 y647==y1073 && evolve x328 y673==y1097) && (evolve x329 y542==y1100 && evolve x329 y580==y1101)) && ((evolve x329 y627==y1102 && evolve x336 y584==y1106) && (evolve x336 y617==y1113 && evolve x336 y687==y1116))) && (((evolve x336 y692==y1117 && evolve x338 y648==y1156) && (evolve x344 y582==y1162 && evolve x344 y719==y1169)) && ((evolve x344 y730==y1170 && evolve x345 y638==y1177) && (evolve x346 y744==y1191 && evolve x352 y760==y1222)))))) = true := by decide +kernel
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checkM_s7 : evolve x353 y777=y1244 := by
  have h : (evolve x353 y777==y1244) = true := by decide +kernel
  simp only [beq_iff_eq] at h
  exact h
def z1:=collect 210 x210 ox210 nilPlan y1 checkM_s0.1.1.1.1.1
def z2:=collect 216 x216 ox216 nilPlan y2 checkM_s0.1.1.1.1.2
def z4:=collect 218 x218 ox218 nilPlan y4 checkM_s0.1.1.1.2.1
def z5:=collect 265 x265 ox265 nilPlan y5 checkM_s0.1.1.1.2.2
def z8:=collect 288 x288 ox288 nilPlan y8 checkM_s0.1.1.2.1.1
def z9:=collect 289 x289 ox289 nilPlan y9 checkM_s0.1.1.2.1.2
def z10:=collect 320 x320 ox320 nilPlan y10 checkM_s0.1.1.2.2.1
def z12:=collect 329 x329 ox329 nilPlan y12 checkM_s0.1.1.2.2.2
def z13:=collect 336 x336 ox336 nilPlan y13 checkM_s0.1.2.1.1.1
def z14:=collect 338 x338 ox338 nilPlan y14 checkM_s0.1.2.1.1.2
def z15:=collect 344 x344 ox344 nilPlan y15 checkM_s0.1.2.1.2.1
def z16:=collect 352 x352 ox352 nilPlan y16 checkM_s0.1.2.1.2.2
def z18:=collect 360 x360 ox360 nilPlan y18 checkM_s0.1.2.2.1.1
def z27:=collect 209 x209 ox209 z13 y27 checkM_s0.1.2.2.1.2
def z28:=collect 210 x210 ox210 z1 y28 checkM_s0.1.2.2.2.1
def z29:=collect 218 x218 ox218 z4 y29 checkM_s0.1.2.2.2.2
def z30:=collect 218 x218 ox218 z13 y30 checkM_s0.2.1.1.1.1
def z32:=collect 264 x264 ox264 z10 y32 checkM_s0.2.1.1.1.2
def z33:=collect 272 x272 ox272 z2 y33 checkM_s0.2.1.1.2.1
def z34:=collect 272 x272 ox272 z5 y34 checkM_s0.2.1.1.2.2
def z36:=collect 272 x272 ox272 z12 y36 checkM_s0.2.1.2.1.1
def z37:=collect 273 x273 ox273 z1 y37 checkM_s0.2.1.2.1.2
def z40:=collect 273 x273 ox273 z13 y40 checkM_s0.2.1.2.2.1
def z53:=collect 281 x281 ox281 z15 y53 checkM_s0.2.1.2.2.2
def z54:=collect 282 x282 ox282 z15 y54 checkM_s0.2.2.1.1.1
def z59:=collect 288 x288 ox288 z13 y59 checkM_s0.2.2.1.1.2
def z60:=collect 289 x289 ox289 z16 y60 checkM_s0.2.2.1.2.1
def z61:=collect 320 x320 ox320 z10 y61 checkM_s0.2.2.1.2.2
def z63:=collect 328 x328 ox328 z5 y63 checkM_s0.2.2.2.1.1
def z64:=collect 336 x336 ox336 z12 y64 checkM_s0.2.2.2.1.2
def z75:=collect 344 x344 ox344 z8 y75 checkM_s0.2.2.2.2.1
def z76:=collect 344 x344 ox344 z12 y76 checkM_s0.2.2.2.2.2
def z79:=collect 345 x345 ox345 z8 y79 checkM_s1.1.1.1.1.1
def z80:=collect 345 x345 ox345 z9 y80 checkM_s1.1.1.1.1.2
def z81:=collect 345 x345 ox345 z14 y81 checkM_s1.1.1.1.2.1
def z93:=collect 353 x353 ox353 z18 y93 checkM_s1.1.1.1.2.2
def z98:=collect 360 x360 ox360 z18 y98 checkM_s1.1.1.2.1.1
def z117:=collect 209 x209 ox209 z33 y117 checkM_s1.1.1.2.1.2
def z118:=collect 209 x209 ox209 z34 y118 checkM_s1.1.1.2.2.1
def z120:=collect 209 x209 ox209 z36 y120 checkM_s1.1.1.2.2.2
def z136:=collect 218 x218 ox218 z53 y136 checkM_s1.1.2.1.1.1
def z138:=collect 265 x265 ox265 z63 y138 checkM_s1.1.2.1.1.2
def z142:=collect 273 x273 ox273 z64 y142 checkM_s1.1.2.1.2.1
def z144:=collect 273 x273 ox273 z75 y144 checkM_s1.1.2.1.2.2
def z145:=collect 273 x273 ox273 z76 y145 checkM_s1.1.2.2.1.1
def z157:=collect 281 x281 ox281 z30 y157 checkM_s1.1.2.2.1.2
def z158:=collect 281 x281 ox281 z59 y158 checkM_s1.1.2.2.2.1
def z159:=collect 281 x281 ox281 z64 y159 checkM_s1.1.2.2.2.2
def z177:=collect 282 x282 ox282 z79 y177 checkM_s1.2.1.1.1.1
def z178:=collect 282 x282 ox282 z80 y178 checkM_s1.2.1.1.1.2
def z179:=collect 282 x282 ox282 z81 y179 checkM_s1.2.1.1.2.1
def z194:=collect 288 x288 ox288 z53 y194 checkM_s1.2.1.1.2.2
def z195:=collect 289 x289 ox289 z60 y195 checkM_s1.2.1.2.1.1
def z199:=collect 320 x320 ox320 z32 y199 checkM_s1.2.1.2.1.2
def z200:=collect 320 x320 ox320 z61 y200 checkM_s1.2.1.2.2.1
def z205:=collect 336 x336 ox336 z27 y205 checkM_s1.2.1.2.2.2
def z206:=collect 336 x336 ox336 z28 y206 checkM_s1.2.2.1.1.1
def z207:=collect 336 x336 ox336 z37 y207 checkM_s1.2.2.1.1.2
def z210:=collect 336 x336 ox336 z40 y210 checkM_s1.2.2.1.2.1
def z219:=collect 344 x344 ox344 z29 y219 checkM_s1.2.2.1.2.2
def z220:=collect 344 x344 ox344 z37 y220 checkM_s1.2.2.2.1.1
def z224:=collect 344 x344 ox344 z53 y224 checkM_s1.2.2.2.1.2
def z225:=collect 344 x344 ox344 z54 y225 checkM_s1.2.2.2.2.1
def z262:=collect 360 x360 ox360 z93 y262 checkM_s1.2.2.2.2.2
def z263:=collect 360 x360 ox360 z98 y263 checkM_s2.1.1.1.1.1
def z294:=collect 208 x208 ox208 z200 y294 checkM_s2.1.1.1.1.2
def z295:=collect 209 x209 ox209 z117 y295 checkM_s2.1.1.1.2.1
def z297:=collect 209 x209 ox209 z120 y297 checkM_s2.1.1.1.2.2
def z309:=collect 210 x210 ox210 z220 y309 checkM_s2.1.1.2.1.1
def z310:=collect 216 x216 ox216 z117 y310 checkM_s2.1.1.2.1.2
def z312:=collect 218 x218 ox218 z157 y312 checkM_s2.1.1.2.2.1
def z316:=collect 264 x264 ox264 z199 y316 checkM_s2.1.1.2.2.2
def z317:=collect 265 x265 ox265 z118 y317 checkM_s2.1.2.1.1.1
def z319:=collect 265 x265 ox265 z138 y319 checkM_s2.1.2.1.1.2
def z321:=collect 272 x272 ox272 z117 y321 checkM_s2.1.2.1.2.1
def z322:=collect 272 x272 ox272 z118 y322 checkM_s2.1.2.1.2.2
def z332:=collect 273 x273 ox273 z207 y332 checkM_s2.1.2.2.1.1
def z333:=collect 273 x273 ox273 z210 y333 checkM_s2.1.2.2.1.2
def z349:=collect 281 x281 ox281 z136 y349 checkM_s2.1.2.2.2.1
def z356:=collect 281 x281 ox281 z224 y356 checkM_s2.1.2.2.2.2
def z371:=collect 282 x282 ox282 z177 y371 checkM_s2.2.1.1.1.1
def z372:=collect 282 x282 ox282 z179 y372 checkM_s2.2.1.1.1.2
def z387:=collect 288 x288 ox288 z144 y387 checkM_s2.2.1.1.2.1
def z388:=collect 288 x288 ox288 z158 y388 checkM_s2.2.1.1.2.2
def z389:=collect 288 x288 ox288 z194 y389 checkM_s2.2.1.2.1.1
def z391:=collect 289 x289 ox289 z178 y391 checkM_s2.2.1.2.1.2
def z392:=collect 289 x289 ox289 z195 y392 checkM_s2.2.1.2.2.1
def z401:=collect 329 x329 ox329 z142 y401 checkM_s2.2.1.2.2.2
def z402:=collect 329 x329 ox329 z145 y402 checkM_s2.2.2.1.1.1
def z403:=collect 329 x329 ox329 z159 y403 checkM_s2.2.2.1.1.2
def z406:=collect 336 x336 ox336 z157 y406 checkM_s2.2.2.1.2.1
def z407:=collect 336 x336 ox336 z158 y407 checkM_s2.2.2.1.2.2
def z408:=collect 336 x336 ox336 z159 y408 checkM_s2.2.2.2.1.1
def z409:=collect 336 x336 ox336 z205 y409 checkM_s2.2.2.2.1.2
def z410:=collect 336 x336 ox336 z206 y410 checkM_s2.2.2.2.2.1
def z432:=collect 338 x338 ox338 z179 y432 checkM_s2.2.2.2.2.2
def z435:=collect 344 x344 ox344 z144 y435 checkM_s3.1.1.1.1.1
def z436:=collect 344 x344 ox344 z145 y436 checkM_s3.1.1.1.1.2
def z439:=collect 344 x344 ox344 z219 y439 checkM_s3.1.1.1.2.1
def z440:=collect 344 x344 ox344 z220 y440 checkM_s3.1.1.1.2.2
def z442:=collect 344 x344 ox344 z224 y442 checkM_s3.1.1.2.1.1
def z443:=collect 344 x344 ox344 z225 y443 checkM_s3.1.1.2.1.2
def z447:=collect 345 x345 ox345 z178 y447 checkM_s3.1.1.2.2.1
def z448:=collect 345 x345 ox345 z179 y448 checkM_s3.1.1.2.2.2
def z461:=collect 346 x346 ox346 z263 y461 checkM_s3.1.2.1.1.1
def z479:=collect 353 x353 ox353 z262 y479 checkM_s3.1.2.1.1.2
def z539:=collect 208 x208 ox208 z294 y539 checkM_s3.1.2.1.2.1
def z541:=collect 209 x209 ox209 z295 y541 checkM_s3.1.2.1.2.2
def z542:=collect 209 x209 ox209 z297 y542 checkM_s3.1.2.2.1.1
def z544:=collect 209 x209 ox209 z310 y544 checkM_s3.1.2.2.1.2
def z546:=collect 209 x209 ox209 z317 y546 checkM_s3.1.2.2.2.1
def z547:=collect 209 x209 ox209 z321 y547 checkM_s3.1.2.2.2.2
def z548:=collect 209 x209 ox209 z322 y548 checkM_s3.2.1.1.1.1
def z555:=collect 209 x209 ox209 z409 y555 checkM_s3.2.1.1.1.2
def z557:=collect 210 x210 ox210 z332 y557 checkM_s3.2.1.1.2.1
def z567:=collect 218 x218 ox218 z349 y567 checkM_s3.2.1.1.2.2
def z573:=collect 264 x264 ox264 z316 y573 checkM_s3.2.1.2.1.1
def z580:=collect 272 x272 ox272 z297 y580 checkM_s3.2.1.2.1.2
def z582:=collect 273 x273 ox273 z309 y582 checkM_s3.2.1.2.2.1
def z583:=collect 273 x273 ox273 z332 y583 checkM_s3.2.1.2.2.2
def z584:=collect 273 x273 ox273 z333 y584 checkM_s3.2.2.1.1.1
def z592:=collect 273 x273 ox273 z387 y592 checkM_s3.2.2.1.1.2
def z594:=collect 273 x273 ox273 z402 y594 checkM_s3.2.2.1.2.1
def z597:=collect 273 x273 ox273 z435 y597 checkM_s3.2.2.1.2.2
def z598:=collect 273 x273 ox273 z436 y598 checkM_s3.2.2.2.1.1
def z599:=collect 273 x273 ox273 z440 y599 checkM_s3.2.2.2.1.2
def z617:=collect 281 x281 ox281 z312 y617 checkM_s3.2.2.2.2.1
def z618:=collect 281 x281 ox281 z349 y618 checkM_s3.2.2.2.2.2
def z619:=collect 281 x281 ox281 z356 y619 checkM_s4.1.1.1.1.1
def z623:=collect 281 x281 ox281 z388 y623 checkM_s4.1.1.1.1.2
def z624:=collect 281 x281 ox281 z403 y624 checkM_s4.1.1.1.2.1
def z625:=collect 281 x281 ox281 z406 y625 checkM_s4.1.1.1.2.2
def z626:=collect 281 x281 ox281 z407 y626 checkM_s4.1.1.2.1.1
def z627:=collect 281 x281 ox281 z408 y627 checkM_s4.1.1.2.1.2
def z634:=collect 281 x281 ox281 z442 y634 checkM_s4.1.1.2.2.1
def z638:=collect 282 x282 ox282 z371 y638 checkM_s4.1.1.2.2.2
def z639:=collect 282 x282 ox282 z372 y639 checkM_s4.1.2.1.1.1
def z641:=collect 282 x282 ox282 z391 y641 checkM_s4.1.2.1.1.2
def z644:=collect 282 x282 ox282 z432 y644 checkM_s4.1.2.1.2.1
def z646:=collect 282 x282 ox282 z443 y646 checkM_s4.1.2.1.2.2
def z647:=collect 282 x282 ox282 z447 y647 checkM_s4.1.2.2.1.1
def z648:=collect 282 x282 ox282 z448 y648 checkM_s4.1.2.2.1.2
def z661:=collect 288 x288 ox288 z389 y661 checkM_s4.1.2.2.2.1
def z662:=collect 288 x288 ox288 z407 y662 checkM_s4.1.2.2.2.2
def z673:=collect 328 x328 ox328 z319 y673 checkM_s4.2.1.1.1.1
def z682:=collect 329 x329 ox329 z401 y682 checkM_s4.2.1.1.1.2
def z683:=collect 329 x329 ox329 z436 y683 checkM_s4.2.1.1.2.1
def z687:=collect 336 x336 ox336 z332 y687 checkM_s4.2.1.1.2.2
def z691:=collect 336 x336 ox336 z401 y691 checkM_s4.2.1.2.1.1
def z692:=collect 336 x336 ox336 z410 y692 checkM_s4.2.1.2.1.2
def z719:=collect 344 x344 ox344 z349 y719 checkM_s4.2.1.2.2.1
def z724:=collect 344 x344 ox344 z389 y724 checkM_s4.2.1.2.2.2
def z730:=collect 344 x344 ox344 z439 y730 checkM_s4.2.2.1.1.1
def z734:=collect 345 x345 ox345 z371 y734 checkM_s4.2.2.1.1.2
def z744:=collect 346 x346 ox346 z461 y744 checkM_s4.2.2.1.2.1
def z760:=collect 352 x352 ox352 z392 y760 checkM_s4.2.2.1.2.2
def z777:=collect 353 x353 ox353 z479 y777 checkM_s4.2.2.2.1.1
def z868:=collect 208 x208 ox208 z539 y868 checkM_s4.2.2.2.1.2
def z869:=collect 209 x209 ox209 z541 y869 checkM_s4.2.2.2.2.1
def z870:=collect 209 x209 ox209 z544 y870 checkM_s4.2.2.2.2.2
def z872:=collect 209 x209 ox209 z546 y872 checkM_s5.1.1.1.1.1
def z873:=collect 209 x209 ox209 z547 y873 checkM_s5.1.1.1.1.2
def z874:=collect 209 x209 ox209 z548 y874 checkM_s5.1.1.1.2.1
def z879:=collect 209 x209 ox209 z555 y879 checkM_s5.1.1.1.2.2
def z887:=collect 210 x210 ox210 z687 y887 checkM_s5.1.1.2.1.1
def z893:=collect 216 x216 ox216 z547 y893 checkM_s5.1.1.2.1.2
def z914:=collect 218 x218 ox218 z719 y914 checkM_s5.1.1.2.2.1
def z916:=collect 264 x264 ox264 z573 y916 checkM_s5.1.1.2.2.2
def z918:=collect 265 x265 ox265 z546 y918 checkM_s5.1.2.1.1.1
def z919:=collect 265 x265 ox265 z548 y919 checkM_s5.1.2.1.1.2
def z925:=collect 272 x272 ox272 z542 y925 checkM_s5.1.2.1.2.1
def z933:=collect 273 x273 ox273 z557 y933 checkM_s5.1.2.1.2.2
def z936:=collect 273 x273 ox273 z582 y936 checkM_s5.1.2.2.1.1
def z937:=collect 273 x273 ox273 z583 y937 checkM_s5.1.2.2.1.2
def z938:=collect 273 x273 ox273 z584 y938 checkM_s5.1.2.2.2.1
def z941:=collect 273 x273 ox273 z592 y941 checkM_s5.1.2.2.2.2
def z942:=collect 273 x273 ox273 z594 y942 checkM_s5.2.1.1.1.1
def z944:=collect 273 x273 ox273 z597 y944 checkM_s5.2.1.1.1.2
def z945:=collect 273 x273 ox273 z598 y945 checkM_s5.2.1.1.2.1
def z946:=collect 273 x273 ox273 z599 y946 checkM_s5.2.1.1.2.2
def z955:=collect 273 x273 ox273 z682 y955 checkM_s5.2.1.2.1.1
def z956:=collect 273 x273 ox273 z683 y956 checkM_s5.2.1.2.1.2
def z958:=collect 273 x273 ox273 z687 y958 checkM_s5.2.1.2.2.1
def z960:=collect 273 x273 ox273 z691 y960 checkM_s5.2.1.2.2.2
def z998:=collect 281 x281 ox281 z567 y998 checkM_s5.2.2.1.1.1
def z1001:=collect 281 x281 ox281 z617 y1001 checkM_s5.2.2.1.1.2
def z1002:=collect 281 x281 ox281 z618 y1002 checkM_s5.2.2.1.2.1
def z1003:=collect 281 x281 ox281 z619 y1003 checkM_s5.2.2.1.2.2
def z1005:=collect 281 x281 ox281 z623 y1005 checkM_s5.2.2.2.1.1
def z1006:=collect 281 x281 ox281 z624 y1006 checkM_s5.2.2.2.1.2
def z1007:=collect 281 x281 ox281 z625 y1007 checkM_s5.2.2.2.2.1
def z1008:=collect 281 x281 ox281 z626 y1008 checkM_s5.2.2.2.2.2
def z1009:=collect 281 x281 ox281 z627 y1009 checkM_s6.1.1.1.1.1
def z1010:=collect 281 x281 ox281 z634 y1010 checkM_s6.1.1.1.1.2
def z1012:=collect 281 x281 ox281 z661 y1012 checkM_s6.1.1.1.2.1
def z1013:=collect 281 x281 ox281 z662 y1013 checkM_s6.1.1.1.2.2
def z1022:=collect 281 x281 ox281 z719 y1022 checkM_s6.1.1.2.1.1
def z1024:=collect 281 x281 ox281 z724 y1024 checkM_s6.1.1.2.1.2
def z1033:=collect 282 x282 ox282 z639 y1033 checkM_s6.1.1.2.2.1
def z1034:=collect 282 x282 ox282 z641 y1034 checkM_s6.1.1.2.2.2
def z1035:=collect 282 x282 ox282 z644 y1035 checkM_s6.1.2.1.1.1
def z1037:=collect 282 x282 ox282 z646 y1037 checkM_s6.1.2.1.1.2
def z1038:=collect 282 x282 ox282 z647 y1038 checkM_s6.1.2.1.2.1
def z1039:=collect 282 x282 ox282 z648 y1039 checkM_s6.1.2.1.2.2
def z1065:=collect 288 x288 ox288 z597 y1065 checkM_s6.1.2.2.1.1
def z1067:=collect 288 x288 ox288 z638 y1067 checkM_s6.1.2.2.1.2
def z1070:=collect 288 x288 ox288 z734 y1070 checkM_s6.1.2.2.2.1
def z1072:=collect 289 x289 ox289 z641 y1072 checkM_s6.1.2.2.2.2
def z1073:=collect 289 x289 ox289 z647 y1073 checkM_s6.2.1.1.1.1
def z1097:=collect 328 x328 ox328 z673 y1097 checkM_s6.2.1.1.1.2
def z1100:=collect 329 x329 ox329 z542 y1100 checkM_s6.2.1.1.2.1
def z1101:=collect 329 x329 ox329 z580 y1101 checkM_s6.2.1.1.2.2
def z1102:=collect 329 x329 ox329 z627 y1102 checkM_s6.2.1.2.1.1
def z1106:=collect 336 x336 ox336 z584 y1106 checkM_s6.2.1.2.1.2
def z1113:=collect 336 x336 ox336 z617 y1113 checkM_s6.2.1.2.2.1
def z1116:=collect 336 x336 ox336 z687 y1116 checkM_s6.2.1.2.2.2
def z1117:=collect 336 x336 ox336 z692 y1117 checkM_s6.2.2.1.1.1
def z1156:=collect 338 x338 ox338 z648 y1156 checkM_s6.2.2.1.1.2
def z1162:=collect 344 x344 ox344 z582 y1162 checkM_s6.2.2.1.2.1
def z1169:=collect 344 x344 ox344 z719 y1169 checkM_s6.2.2.1.2.2
def z1170:=collect 344 x344 ox344 z730 y1170 checkM_s6.2.2.2.1.1
def z1177:=collect 345 x345 ox345 z638 y1177 checkM_s6.2.2.2.1.2
def z1191:=collect 346 x346 ox346 z744 y1191 checkM_s6.2.2.2.2.1
def z1222:=collect 352 x352 ox352 z760 y1222 checkM_s6.2.2.2.2.2
def z1244:=collect 353 x353 ox353 z777 y1244 checkM_s7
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
def pair137 := prune ox137 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair145 := prune ox145 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair201 := prune ox201 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair208 := prune ox208 [(83845,119062),(119062,83845)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair209 := prune ox209 [(83853,119574),(119574,83853)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair210 := prune ox210 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair216 := prune ox216 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair217 := prune ox217 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair218 := prune ox218 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair264 := prune ox264 [(51589,151822),(151822,51589)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair265 := prune ox265 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair272 := prune ox272 [(84357,151830),(151830,84357)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair273 := prune ox273 [(84365,152342),(152342,84365)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair274 := prune ox274 [] (by decide +kernel)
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
def pair283 := prune ox283 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair288 := prune ox288 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair289 := prune ox289 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair290 := prune ox290 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair291 := prune ox291 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair320 := prune ox320 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair328 := prune ox328 [(52101,184590),(184590,52101)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair329 := prune ox329 [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair336 := prune ox336 [(84869,184598),(184598,84869)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair337 := prune ox337 [(84877,185110),(185110,84877)] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pair338 := prune ox338 [] (by decide +kernel)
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
def pair360 := prune ox360 [] (by decide +kernel)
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
def v14:=block pair352 ox281 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v15:=block pair353 ox346 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v19:=block pair346 ox353 (by decide +kernel)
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
def v28:=block pair282 ox353 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v29:=block pair265 ox328 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v30:=block pair289 ox352 (by decide +kernel)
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
def v36:=block pair328 ox280 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v39:=block pair345 ox352 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v41:=block pair210 ox210 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v42:=block pair218 ox218 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v43:=block pair338 ox352 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v44:=block pair216 ox328 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v45:=block pair336 ox273 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v46:=block pair344 ox281 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v47:=block pair274 ox337 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v48:=block pair217 ox280 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v50:=block pair328 ox272 (by decide +kernel)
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
def v54:=block pair329 ox329 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v55:=block pair288 ox288 (by decide +kernel)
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
def v59:=block pair320 ox320 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v60:=block pair360 ox360 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v62:=block pair336 ox281 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v63:=block pair210 ox273 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v64:=block pair218 ox281 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v66:=block pair280 ox209 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v69:=block pair210 ox281 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v70:=block pair218 ox273 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v71:=block pair264 ox208 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v77:=block pair208 ox264 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v80:=block pair328 ox273 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v83:=block pair273 ox218 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v85:=block pair272 ox209 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v90:=block pair265 ox209 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v91:=block pair337 ox280 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v92:=block pair145 ox145 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v93:=block pair283 ox283 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v94:=block pair289 ox282 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v96:=block pair281 ox210 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v97:=block pair280 ox337 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v100:=block pair273 ox217 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v102:=block pair352 ox346 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v103:=block pair274 ox281 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v104:=block pair217 ox273 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v108:=block pair273 ox352 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v109:=block pair344 ox282 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v110:=block pair329 ox336 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v111:=block pair201 ox328 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v112:=block pair137 ox328 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v113:=block pair291 ox352 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v114:=block pair290 ox352 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v115:=block pair288 ox344 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v122:=block pair338 ox282 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v123:=block pair216 ox209 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v133:=block pair346 ox352 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v134:=block pair352 ox273 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v135:=block pair328 ox208 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v136:=block pair344 ox209 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v140:=block pair328 ox281 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v141:=block pair209 ox264 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v145:=block pair320 ox264 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v146:=block pair209 ox344 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v147:=block pair360 ox346 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v154:=block pair264 ox209 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v155:=block pair208 ox328 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v157:=block pair329 ox273 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v158:=block pair281 ox274 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v159:=block pair210 ox337 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v160:=block pair281 ox328 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v161:=block pair218 ox280 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v162:=block pair288 ox281 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v168:=block pair209 ox320 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v169:=block pair282 ox360 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v170:=block pair273 ox328 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v171:=block pair329 ox209 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v172:=block pair137 ox137 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v173:=block pair274 ox352 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v174:=block pair145 ox272 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v175:=block pair145 ox208 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v176:=block pair283 ox346 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v177:=block pair283 ox352 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v178:=block pair217 ox328 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v179:=block pair291 ox291 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v180:=block pair288 ox282 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v188:=block pair336 ox209 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v189:=block pair352 ox338 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v190:=block pair352 ox274 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v191:=block pair344 ox210 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v192:=block pair336 ox282 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v193:=block pair336 ox218 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v194:=block pair328 ox217 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v195:=block pair328 ox216 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v196:=block pair274 ox280 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v197:=block pair210 ox336 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v198:=block pair145 ox280 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v199:=block pair283 ox337 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v200:=block pair282 ox336 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v201:=block pair218 ox344 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def v202:=block pair217 ox337 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov0 : Move := ⟨[0,1,5,2,3,4],[0,1,3,4,5,2],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov1 : Move := ⟨[0,1,2,3,5,4],[0,1,2,3,5,4],by decide +kernel⟩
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
def mov7 : Move := ⟨[0,3,1,5,4,2],[0,2,5,1,4,3],by decide +kernel⟩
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
def mov11 : Move := ⟨[1,0,2,5,4,3],[1,0,2,5,4,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov12 : Move := ⟨[3,4,0,1,5,2],[2,3,5,0,1,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov25 : Move := ⟨[3,4,0,1,2,5],[2,3,4,0,1,5],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov36 : Move := ⟨[2,3,1,4,5,0],[5,2,0,1,3,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov37 : Move := ⟨[2,3,0,4,5,1],[2,5,0,1,3,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov38 : Move := ⟨[2,0,3,4,5,1],[1,5,0,2,3,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov39 : Move := ⟨[0,3,2,4,5,1],[0,5,2,1,3,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov40 : Move := ⟨[3,2,0,4,5,1],[2,5,1,0,3,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov41 : Move := ⟨[2,3,4,5,0,1],[4,5,0,1,2,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov42 : Move := ⟨[1,3,2,4,5,0],[5,0,2,1,3,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov43 : Move := ⟨[1,2,3,4,5,0],[5,0,1,2,3,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov80 : Move := ⟨[2,3,1,0,5,4],[3,2,0,1,5,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov81 : Move := ⟨[2,0,3,1,5,4],[1,3,0,2,5,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov82 : Move := ⟨[2,3,0,5,1,4],[2,4,0,1,5,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov83 : Move := ⟨[0,3,2,1,5,4],[0,3,2,1,5,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov84 : Move := ⟨[3,2,0,5,1,4],[2,4,1,0,5,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov85 : Move := ⟨[1,3,2,0,5,4],[3,0,2,1,5,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov86 : Move := ⟨[1,2,3,0,5,4],[3,0,1,2,5,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov87 : Move := ⟨[1,2,3,5,0,4],[4,0,1,2,5,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov88 : Move := ⟨[2,0,1,3,5,4],[1,2,0,3,5,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov91 : Move := ⟨[2,0,1,5,3,4],[1,2,0,4,5,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov92 : Move := ⟨[3,0,1,5,2,4],[1,2,4,0,5,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov93 : Move := ⟨[3,1,0,5,2,4],[2,1,4,0,5,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov94 : Move := ⟨[0,1,3,5,2,4],[0,1,4,2,5,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov95 : Move := ⟨[0,1,2,5,3,4],[0,1,2,4,5,3],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def mov96 : Move := ⟨[0,3,1,2,5,4],[0,2,3,1,5,4],by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def fails : Index := (.two (.two (.two (.two (.two (.two (.two (.one v0) (.one v10)) (.two (.one v173) (.one v160))) (.two (.two (.one v53) (.one v2)) (.two (.one v32) (.one v42)))) (.two (.two (.two (.one v158) (.one v201)) (.two (.one v114) (.one v96))) (.two (.two (.one v110) (.one v64)) (.two (.one v4) (.one v100))))) (.two (.two (.two (.two (.one v62) (.one v188)) (.two (.one v1) (.one v70))) (.two (.two (.one v15) (.one v77)) (.two (.one v171) (.one v112)))) (.two (.two (.two (.one v94) (.one v123)) (.two (.one v7) (.one v157))) (.two (.two (.one v135) (.one v192)) (.one v168))))) (.two (.two (.two (.two (.two (.one v177) (.one v60)) (.two (.one v97) (.one v134))) (.two (.two (.one v28) (.one v52)) (.two (.one v19) (.one v195)))) (.two (.two (.two (.one v43) (.one v85)) (.two (.one v140) (.one v5))) (.two (.two (.one v161) (.one v141)) (.one v29)))) (.two (.two (.two (.two (.one v6) (.one v175)) (.two (.one v51) (.one v45))) (.two (.two (.one v193) (.one v14)) (.two (.one v146) (.one v189)))) (.two (.two (.two (.one v3) (.one v47)) (.two (.one v57) (.one v80))) (.two (.two (.one v122) (.one v109)) (.one v92)))))) (.two (.two (.two (.two (.two (.two (.one v50) (.one v111)) (.two (.one v46) (.one v33))) (.two (.two (.one v155) (.one v103)) (.two (.one v133) (.one v93)))) (.two (.two (.two (.one v170) (.one v136)) (.two (.one v63) (.one v198))) (.two (.two (.one v59) (.one v39)) (.two (.one v54) (.one v202))))) (.two (.two (.two (.two (.one v190) (.one v23)) (.two (.one v102) (.one v172))) (.two (.two (.one v91) (.one v179)) (.two (.one v44) (.one v36)))) (.two (.two (.two (.one v196) (.one v174)) (.two (.one v108) (.one v30))) (.two (.two (.one v21) (.one v8)) (.one v41))))) (.two (.two (.two (.two (.two (.one v113) (.one v162)) (.two (.one v199) (.one v83))) (.two (.two (.one v180) (.one v154)) (.two (.one v69) (.one v11)))) (.two (.two (.two (.one v145) (.one v22)) (.two (.one v191) (.one v55))) (.two (.two (.one v34) (.one v90)) (.one v66)))) (.two (.two (.two (.two (.one v56) (.one v48)) (.two (.one v178) (.one v147))) (.two (.two (.one v9) (.one v115)) (.two (.one v197) (.one v176)))) (.two (.two (.two (.one v104) (.one v200)) (.two (.one v159) (.one v169))) (.two (.two (.one v71) (.one v58)) (.one v194)))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def book : Nat := 5952386581274202017510239041884955345406231843398555439375054785770302758249640228266331868466427428148837905756208872494032097661234416580883339465760537666307573023361583817951565520357825187583743582571993026267645619229348527840189670921274188834984671628236503767292174054608905687635581396443698271278499564104096572372686617593514018624818653339540969457547567468715381708233126412043539105905326032625336454779879326831027914249370053351944135013122926081565020178481519470725380694706719600483699340276265147275868489835091489316400334111461466189944489791183353304591667578121208893386832208134479802265122957087330902755319878729535121368001932081378578462406236527373881618876698872542705286427782174053845634565547299983164465140356007899007624489218567116648774204756936159518819397956219427463860552929958314686898133951990430939166630561280454381248930233591365765449668216922251181234382161340828522447974937639017687156562207622078385621953607273498511695235827691733541494944633329650363146958108633344937072099623605016403450819306737214355842500395830672785078435857225219720716495677842403044814551689624889083729078697694701926316958845849501745411559208584650558986367966336490251813556971249689623354438127683495148614594614450685576624266686789841966717053206718435066223342497130308810884754612586954274837830988942733826657754136562976465127627844838987281760
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem goodBook : connects fails book = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def viable : Index := (.two (.two (.two (.two (.two (.two (.two (.one (.good z868 mov0)) (.one (.good z944 mov5))) (.one (.good z1010 mov1))) (.two (.one (.good z918 mov11)) (.one (.good z893 mov6)))) (.two (.two (.one (.good z955 mov4)) (.one (.good z1022 mov85))) (.two (.one (.good z936 mov37)) (.one (.good z1070 mov93))))) (.two (.two (.two (.one (.good z1102 mov6)) (.one (.good z1001 mov82))) (.two (.one (.good z1037 mov1)) (.one (.good z1177 mov91)))) (.two (.two (.one (.good z872 mov4)) (.one (.good z1106 mov88))) (.two (.one (.good z1117 mov41)) (.one (.good z1008 mov94)))))) (.two (.two (.two (.two (.two (.one (.good z1006 mov4)) (.one (.good z1191 mov0))) (.one (.good z1169 mov80))) (.two (.one (.good z1035 mov4)) (.one (.good z1034 mov4)))) (.two (.two (.one (.good z1100 mov8)) (.one (.good z1007 mov87))) (.two (.one (.good z887 mov39)) (.one (.good z1013 mov94))))) (.two (.two (.two (.one (.good z942 mov4)) (.one (.good z1113 mov84))) (.two (.one (.good z1033 mov4)) (.one (.good z1072 mov11)))) (.two (.two (.one (.good z1101 mov10)) (.one (.good z873 mov5))) (.two (.one (.good z937 mov43)) (.one (.good z1024 mov96))))))) (.two (.two (.two (.two (.two (.two (.one (.good z916 mov1)) (.one (.good z1065 mov6))) (.one (.good z938 mov1))) (.two (.one (.good z1097 mov12)) (.one (.good z869 mov4)))) (.two (.two (.one (.good z960 mov7)) (.one (.good z1002 mov86))) (.two (.one (.good z933 mov38)) (.one (.good z1222 mov25))))) (.two (.two (.two (.one (.good z956 mov5)) (.one (.good z914 mov83))) (.two (.one (.good z1156 mov6)) (.one (.good z1067 mov92)))) (.two (.two (.one (.good z874 mov5)) (.one (.good z870 mov4))) (.two (.one (.good z958 mov42)) (.one (.good z1012 mov1)))))) (.two (.two (.two (.two (.two (.one (.good z1009 mov5)) (.one (.good z1244 mov1))) (.one (.good z998 mov81))) (.two (.one (.good z1039 mov5)) (.one (.good z1038 mov5)))) (.two (.two (.one (.good z925 mov9)) (.one (.good z1003 mov1))) (.two (.one (.good z1162 mov40)) (.one (.good z1005 mov95))))) (.two (.two (.two (.one (.good z945 mov5)) (.one (.good z1170 mov41))) (.two (.one (.good z1116 mov36)) (.one (.good z1073 mov6)))) (.two (.two (.one (.good z919 mov6)) (.one (.good z879 mov1))) (.two (.one (.good z946 mov43)) (.one (.good z941 mov4))))))))
open J.Cut.Projected.Batch3
open DiffWalk.Orbit.Batch3 (candidates)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem fi {S : List Nat} (x : Nat) (K : List Nat)
    (h : (accept viable book S x &&
      inside DiffWalk.Orbit.Batch3.groups (output viable S x) K) = true) : Fills candidates S := by
  rw [Bool.and_eq_true] at h
  exact feed goodBook h.1 (isIn h.2)
private def fD : Nat := 0xd8a6c436196f8b7a6e9795bca9e52ad1556aab15564f651828bd45c7e431798b8c5ad05682340d798bcb5952ca565095b4ad356c986cc541e20ed0744862429210e6a4d0267be3df1cf8d69bb4d9a6a7a63d29e911bcb555aa173109e73c01f2a5007ae8940f207549ad2201c00dca5e0365221e84f40c4e6293091690c296702db96da030017bb09d82ec0016165dfacaf434a1a79638026347beb8eeafa9572ab81c9602063425cc03689c2651324f1a54a5d1ad71a46b612ec1bc0dde01500a3779bc49924cb266d9cc0100078038b26df90048021b2cd9560eb0719a86a801d13d4fc6d7423ba08d0448216baa245c60d9b6cd36650f4734203a374c8c00543cacf138a5922c8b84cbee042473a140f9473d741aa4807603920715d006a5e401a00cdafcb7966fb37805cfc02c396195f402a442bb45b6602222323dcf567aa46fb12571e01f45091ac02ec792632fe57f0bb337d975cbac0130089935ea29c74e3003539691b0058028b30dfa2ca268400c7873850001872eeb2be2fb96769f04e2010dc305fc4790105492d8e018add0b04ec77633b14056853653809c048602300981d1f271a625808493681000e00617e8ba94c0a6012fe01668c9bd8e2a7143651b24b7eb3d5a13a4c008001387b111288c156af1444b328ed01e14b9b1a5340192dcc05ab04012b8a8b464ad00d1888eca6243cbaf9d764c6d37a80499cab3e00633ac00ec3f357302d814c092552209102468233a3c5510ebc3fe9181f74fbf6d6a231116472238b7fdbfcdfd3a11d04e80be57b4a9b93829cc35c149988668763531a4f9af767babdd008003f64a94b50a8029011a3e003c59e2ce8064f247cb45ca2e116ed8968f31288444212101acd9c866e0018009b085f62fdb258a66b037049d319d46b7336a2188d870938739e9cfce867453ee5c5e4ab3fe117cb02ecc765b6c8ec075f639afcd186cc87b429b4858b43714a3b0bead5c262362187c7086d6304181e99e4d100a003a4ac262af99d00e8442abc29e1ca0f509af54d6464144391b480494157fbae4c466ad5d71439a38d5d4df3318f989984ce3459b06a43520abe57be7866e72415c08e033a39d19750a48651202d5a4dc9480327500ca47542aa24d0868845f22f484e42663739bc81064768e9294dd4cc74a19440f0a4a052131d1ef6f7a5ed31bd5fcd183c62eb5f0050f4a13bc5dea9f64fd12857b6d1742ca701d769864c29024c905737a8216894ebe13762b50f22642201af815a6eba4df92990be6eb3c5a62dce2e703219011e9e572
private def decF (k s : Nat) : Nat := decLcp fD k 0 0 0 0 0 s 0 0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled0_0 : Fills candidates l0chunk0p5 := fi (decF 20 0xa8a44335536a6454522350a5db08b51488666a5da000c200d2680428e06c083e1b51488662cbcdb4c4600d2688e06c083e1a0502079b4bc000) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled0_1 : Fills candidates l0chunk1p5 := fi (decF 20 0x17588de8c8d7542a291146f84285bac46f4646baa16d45223510854628e06c083e34022910d9db2b630381b020f8d008a443676cad8c0e06c083e340545223509148866aa6d4c8) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled0_2 : Fills candidates l0chunk2p5 := fi (decF 20 0xa8a44522110a1758a9e9108d50b6a291148844285d62a7a44235411488a4422142a2911a854aa945b6d452228df0850d6237a3235d50) [2,3,0,1,5,7,4,6,10,11,8,9,13,15,12,14] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled0_3 : Fills candidates l0chunk3p5 := fi (decF 5 0x5452211ca394722d452229108850) [20,22,21,23,16,18,17,19,26,30,27,31,24,28,25,29,33,37,35,39,32,36,34,38,44,46,45,47,40,42,41,43,50,54,51,64,48,52,49,53,66,70,68,72,65,69,67,71] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_0 : Fills candidates l1chunk0p5 := fi (decF 20 0x2dadca55a2cd6615b9007f592c82b729568b35985b5b9007f592c828b07c0e211785091581c1c590092e0ccb68600207880bc000092e0ccb68600207880bc000) [75,76,73,74,78,80,77,79,83,84,81,82,86,88,85,87,91,92,89,90,94,96,93,95,99,100,97,98,102,129,101,128,132,133,130,131,135,137,134,136,140,141,138,139,143,145,142,144,148,149,146,147,151,153,150,152,156,157,154,155,159,161,158,160,164,165,162,163,167,169,166,168,172,173,170,171,175,177,174,176,180,181,178,179,192,194,182,193,197,198,195,196,200,202,199,201] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_1 : Fills candidates l1chunk1p5 := fi (decF 20 0x2c1f038845e01285c2b03838b216f83bcc05f23b02c1f2c0d45e05c2b03838424aa5606a590160f9970fc0e2117804a17204a52e1581c1c590b7c1de602f91d8160f9606a2f0) [204,203,206,205,208,207,210,209,212,211,214,213] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_2 : Fills candidates l1chunk2p5 := fi (decF 20 0xc053017c740ac600fe55adb42af803f956f985b4c4600d110d02b7a988f7e5f208ae00fe9c79856f401fcaad558f278980be6722b6b6d2c05f337012552b0351091581c1c5902e1f81c422f00942e1581c1c590) [216,215,219,220,217,218,222,224,221,223,227,228,225,226,230,232,229,231,235,236,233,234,238,240,237,239,243,244,241,242,246,257,245,256,259,258] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_3 : Fills candidates l1chunk3p5 := fi (decF 20 0xabe00fe55be600c055a028740381b0229c6814180a04538e8157b73602fbcc0703604538d0158b71602f9b78a0c053017c740dea623df97c85456acd1eaa8ae00fe9c79803015680a1d037a988f7e5f214180a602f8e83c9e2602f99c8) [261,260,264,265,262,263,267,269,266,268,272,273,270,271,275,277,274,276,279,278] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_4 : Fills candidates l1chunk4p5 := fi (decF 20 0xe06c08a734001840e04061006901840e0406100682c0214180ab40508301408a71d051c0d8114e34006028114e3a0562dc580be6de283014c05f1d02af6e6c05f79803014c05f1d0793c4c05f33914180a602f8e8158c01fcab5b68) [281,280,283,282,285,284] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_5 : Fills candidates l1chunk5p5 := fi (decF 20 0x32d90f05c02118fa54bedf61b0fa54b5d5011847eae55bab71760aed5cabb0803fb5d5011847eae55bab71631007f2b556a00c241e0588c8483c171a0610381018401a0b0080e06c08b511c0d8114e6800308034160101c0d8116a680) [288,289,286,287,291,293,290,292] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_6 : Fills candidates l1chunk6p5 := fi (decF 20 0x231f4a97dbec361f4a96baa028cb643c170085d87d2a5aea80a323c3b6d19098782e0108c23fa92bd57a28c848e8cb643c1700858c7d2a5f6fb0) [296,297,294,295,299,301,298,300,304,305,302,303,307,309,306,308,321,322,310,320,324,326,323,325,329,330,327,328,332,334,331,333] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_7 : Fills candidates l1chunk7p5 := fi (decF 20 0x323c3a32133b6d19090782e010d82bba96baa028c8f0e8c84cedb464241e0b804360aeea5aea80196c8782e010) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_8 : Fills candidates l1chunk8p5 := fi (decF 20 0x2db6d191e1d1909034a8c8f0edb464261e0b8042308fea4af55e8a32123191e0782e010) [337,338,335,336,340,342,339,341] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_9 : Fills candidates l1chunk9p5 := fi (decF 20 0x3099818483c0b008506028114e710582afd80bea80fc241602f9ba81909078a8c8f0ced5b6db46478746426082191e0342e010) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_10 : Fills candidates l1chunk10p5 := fi (decF 20 0x30907816010582afff56aa8003081d03099d036c87816010fc37bfd5a9bc8b40c20740c26082030803480c2076d030987816010fc241fd5a9bb8) [344,343,346,345] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_11 : Fills candidates l1chunk11p5 := fi (decF 20 0x6103a06130f150308020ad03081d03090341601006028116a71003081d03099818483c0b00803015fab538801840ed030907816010) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_12 : Fills candidates l1chunk12p5 := fi (decF 20 0x503081c080c20081c8d03081c080c200d268db40c20740c26082030803480c20082b40c20740c240d2030802016010) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_13 : Fills candidates l1chunk13p5 := fi (decF 20 0x28184ce81b643c0b0087e1bdfead4de40301408a73882c157ec05f5407e120b017cdd40301408a73885030802016232130f05c0200c055a2d8e20b144cd6289161a190998c8483c170080301552b63885030802016010) [348,347] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_14 : Fills candidates l1chunk14p5 := fi (decF 20 0x582afff56aa80b681840e8184c104061006901840eda06130f02c021f8483fab5377006103a061330309078160100602bf56a710030807816010) [350,349] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_15 : Fills candidates l1chunk15p5 := fi (decF 20 0x140c240d058040180a045a9c400c2008203081d030987880c20082b40c20740c240d20309981848c0c2076d030907816010) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_16 : Fills candidates l1chunk16p5 := fi (decF 20 0x301568b63882c513358a245862e340c20702030802072340c2070203080349a3681840e8184c104061006950308020ad030803416010) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_17 : Fills candidates l1chunk17p5 := fi (decF 20 0x180a602f9be81c0d810e05bf80602980be6fa00c241e2030803480c20082030803480c241e2030802080c261e2030802080c200d2030802080c241e2030803480c261e0588c8483c170080301552b6388519098782e010) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_18 : Fills candidates l1chunk18p5 := fi (decF 20 0x14c46074a4240d24120020963ac77634261e058a090010391a82403b1a1334120020923a454869048008258eb1dd8d09878166301c0d810e05bf8) [353,354,351,352,356,358,355,357,361,362,359,360,364,366,363,365] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_19 : Fills candidates l1chunk19p5 := fi (decF 20 0xb95c2dc90480081c8e833d9c4d1a91d22a4356d41201d8d09820a988c01ada470209001039131180349a291d22a4355048008058988c01a4d1412002016630) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_20 : Fills candidates l1chunk20p5 := fi (decF 20 0x3419ece231180349a372b85b8e47419ece231180349a8f0a92d24dd1c2b8316d4120020ada62303a521206b6d1e172b85b92090010391d067b389a8e0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled1_21 : Fills candidates l1chunk21p5 := fi (decF 1 0xb95c2dc728f0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_0 : Fills candidates l2chunk0p5 := fi (decF 20 0x5a343b1b060001763b7f964ac9168d0f4edb68d0ec6c180005d8edfe592b245a3445a6c180005bb24dff7f3f8208c0f81b02d9e8) [386,387,384,385,389,448,388,390,451,452,449,450,454,456,453,455,459,460,457,458,462,464,461,463,467,468,465,466,470,472,469,471] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_1 : Fills candidates l2chunk1p5 := fi (decF 20 0x1a1e92030000092812178860a3450240600001250242f10c16db4687a768d0ecca568d0f4ed1a1d8d830000) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_2 : Fills candidates l2chunk2p5 := fi (decF 20 0x2db6810b06c2800024f2c38d716e2441782b04dc3b870343d33f180000b07c90b12e80d0f490180000b07c90b12e80d0f490180000b07c90b12e80d0f4901800050928121788601a2812030000092812178860160f921625d0) [475,476,473,474,478,480,477,479,482,481] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_3 : Fills candidates l2chunk3p5 := fi (decF 20 0xb4081e76810b0404040f3695b6d02079da042c101010b0ed02078d850000) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_4 : Fills candidates l2chunk4p5 := fi (decF 20 0xd0ec6c1800039549bfe59ab2c0d0ecc688b4d830000bb24dff7f3f81c8acf71eb35658ae4d67a514a294439159ee3d66acb02c1f1996cba0040f1996c68103cda568103c405e102079b4ad020788050000) [487,489,488,490,483,485,484,486,493,497,494,498,491,495,492,496,500,513,502,515,499,512,501,514,520,522,521,523,516,518,517,519,526,530,527,531,524,528,525,529,533,537,535,539,532,536,534,538,542,543,540,541,545,547,544,546] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_5 : Fills candidates l2chunk5p5 := fi (decF 20 0xb68103ced0216080ad02079db6d02160d85000049e5871ae2dc480216181116b02160d850000) [549,548] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_6 : Fills candidates l2chunk6p5 := fi (decF 20 0x160f8ccb65d002078ccb634081e6d2b4081e202f08103cda56db4081e76810b0404040f3695020788050000) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_7 : Fills candidates l2chunk7p5 := fi (decF 20 0x85820202161811169b1010b0402811a1e994302040f1017868103ce810b0404042c1b0a00001250242f10c0343b32951a1d98d1169b0600017649bfefe7f039549bfe59ab2c502160d850000) [552,553,550,551,555,557,554,556] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_8 : Fills candidates l2chunk8p5 := fi (decF 20 0x2d43210e0c430760dc1956db50c8476c8a4070281bf5f2f4c46600207880bc34081e74085820202160d850000) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_9 : Fills candidates l2chunk9p5 := fi (decF 20 0x2db6970fc0e212885a5c2b0383854150c8438310970fc8061c6dfaf97a56a1908706212e1f900c38dbf5f2f4c4660) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_10 : Fills candidates l2chunk10p5 := fi (decF 20 0x29904428671500b07cc2c028804b44c2c01b4245607070a81cd9581db840628b07cc24b2a21425a261338a82a574aa94cf8e645f67abd11072e2d8240991105102e1f900c394e8) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_11 : Fills candidates l2chunk11p5 := fi (decF 20 0x94a64110a19c54182113d168a03169924cf64b72401294c9025299044286715060844f45a280c55210c1f56ad95aef65aab4c540e815e8b45018) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_12 : Fills candidates l2chunk12p5 := fi (decF 20 0x19044280e15060844f4dc20317ebe5e988d0419044286715042984f09611b4112a9434941204c852a9434941204c84b2a21505a096920968984aa3145ec8671505a64933d92dc9004a53208850ce2a0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_13 : Fills candidates l2chunk13p5 := fi (decF 20 0x2970fcc583e65c3f03884a201294b85607070a814ca473ee74da64933da1d2401294c90252992509432088501c2a0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_14 : Fills candidates l2chunk14p5 := fi (decF 20 0xbf5f2f4c46820c82214338a80583e6160144025a261600da122b03838540e6cac0edc20312a943490698240991105102e1f900c394e8a5c3f3160f9970fc0e2128804a52e4091581c1c2a02e1f900c394e8) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_15 : Fills candidates l2chunk15p5 := fi (decF 20 0x245607070a80b87e07109440252970ac0e0e15029948e7dce9b4c9267b43a48284a5324094a6481294c82214070a8304227a6e1018) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_16 : Fills candidates l2chunk16p5 := fi (decF 20 0x32499ed0e92009432088501c34c82214338848ac0e0e1504aa50d241a6090264441440b87e4030e53a0583e76970fc0e2128804a52e1581c1c2a02e1f900c394e8160f9d2e1f81c42510) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_17 : Fills candidates l2chunk17p5 := fi (decF 20 0xe06c08222480b07c0e212580e06c08222480b07c0e2125871385c05b64c4600d21c0d8108c4600d21c0d810442d25a3b45686921ecf57a220e8434968ed15a1a487b3d5e8883a11789c2e02db490df6f375164b0091581c1c2a032499ed0e92009432088501c2a0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_18 : Fills candidates l2chunk18p5 := fi (decF 20 0x2de4719daa6524e95094324a12864110a160844f456d51a5ce92d95aef65503a057a1208c389c2e02db490) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_19 : Fills candidates l2chunk19p5 := fi (decF 20 0x4aa50d242c1f3095416825a4a84b44c248c517b215bc8e33b54ca49d2a1286494250c822142c1089e848230) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_20 : Fills candidates l2chunk20p5 := fi (decF 20 0x52123a0c050a96230cf85cce53a3556c261134d4ba9755ab61308aa13422f84d352ea5d5554a841eadab613089a6a5d4baa5528692160f98448230) [560,561,558,559,563,565,562,564,577,578,566,576,580,582,579,581,585,586,583,584,588,590,587,589,592,591] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_21 : Fills candidates l2chunk21p5 := fi (decF 20 0x28e06ce830140850be16c2b56d552a107a29091db4180a152c4619f0b99ca746aaa95083d5060285448230) [594,593] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_22 : Fills candidates l2chunk22p5 := fi (decF 20 0x942e1581c1c4b0b54ca442b16264933da1c684a1925094324a1294c82214070e0844f4dc2b04684c10552fa5f4be48230) [599,601,600,602,595,597,596,598,605,609,606,610,603,607,604,608,612,616,614,618,611,615,613,617,623,625,624,626,619,621,620,622,629,642,630,643,627,640,628,641,645,649,647,651,644,648,646,650] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_23 : Fills candidates l2chunk23p5 := fi (decF 20 0x84d08be2709842a950fa7d2704aa50d241a4583e616016f86e5296eadf6f37516368b07ccb87e07108d0942e1581c1c2dca52dd5bede6ea2c6d160f9970fc0e211091581c1c4b0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_24 : Fills candidates l2chunk24p5 := fi (decF 20 0xb4703604110948481a54180a0405124154a87d3e8d0602854142aa543e9f46da0c050a828711867c4e0aa950fa7d1a0c050a8289c16ad8ac5629308) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_25 : Fills candidates l2chunk25p5 := fi (decF 20 0xa12864110a038ac14703604111240180a15209088508180a151208c28e06c08222480e06c083e3a5168e06c08221a0c0502028470360411124154a87d3e8d0602854144e0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_26 : Fills candidates l2chunk26p5 := fi (decF 20 0xdf6f3751622c1f32e1f98b07c0e211a1285c2b038384583e071092c2d532910ac589924cf6871a1294c9284a19044280e1c1089e9b8560) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_27 : Fills candidates l2chunk27p5 := fi (decF 20 0x2830142a0a1552a1f4fa34180a15051382d5b158ac51426845f1384c2255286920d22c1f30b00b7c37294b756fb79ba8b1160f9970fcc583e07108d0942e1581c1c22c1f038845b94a5bb164b0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_28 : Fills candidates l2chunk28p5 := fi (decF 20 0x521206950602810142381b02088920aa543e9f46830142a0a27051c0d8104434180a0405124154a87d3e8db4180a15050e230cf89c2700e06c08222485552a1f4fa4e0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_29 : Fills candidates l2chunk29p5 := fi (decF 20 0x399ca5c2b853814ca442b16212864110a038ac0521230602854143cce52e15c29c0a6522158b109432088501c56009088508180a152a12110a150602854482301c0d8107c74a2d1c0d81044490) [654,655,652,653,657,659,656,658,662,663,660,661,665,667,664,666] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_30 : Fills candidates l2chunk30p5 := fi (decF 20 0x170fc0e2117850942e1581c1c590160f9970fc0e2117804a52e1581c1c212552b0352c85d3691d39a9c80583e76e9b48b0351785faf97a6243100c050a890460521230602854144e0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_31 : Fills candidates l2chunk31p5 := fi (decF 20 0xa0c0502028740d25a3b45686cdc5b52ba554a67c4c63d9eaf44421a8160f9e9b48b03517804954ac0d4b202c1f3d3691606a2f0df6f374ea5d482e1f900c3a198160f9970fcc583e65c3f3160f81c422f0) [670,671,668,669,673,675,672,674] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_32 : Fills candidates l2chunk32p5 := fi (decF 20 0x381b020f86d1c0d81044340a0c0502028740381b02088680aa542654ca99450602854143a0a381b02088680aa542654ca99450602854143a01c0d81044347036041f0d1c0d81044340) [680,682,681,683,676,678,677,679,686,690,687,691,684,688,685,689,693,706,704,708,692,705,694,707,713,715,714,716,709,711,710,712,719,723,720,724,717,721,718,722,726,730,728,732,725,729,727,731] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_33 : Fills candidates l2chunk33p5 := fi (decF 20 0xb4703674180a043a1cc00c20081c80407036047b9a000c20081c80428e06c083e1b68e06c08f7340506028116c71087f0f61dc3986e07036041f0d1c0d81044340) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_34 : Fills candidates l2chunk34p5 := fi (decF 20 0xe06c083e3ab092d24dd172bad150480081c97181c0d8107c756125a49ba248e91521a496926e8923a45486aa694cf7456a0900ec684cd04807634260821c0d810e8730) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled2_35 : Fills candidates l2chunk35p5 := fi (decF 7 0x9a533dd172baf09a533dd1d0e609a533dd172baf09a533dd1d0e6092d24dd172bad150480081c9718) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_0 : Fills candidates l3chunk0p5 := fi (decF 20 0xb4583e7425a262c1f3095a86423b2290343211d91480e0975ae95ce938a6fc625d6ba573a4e29bdd4da9af18ec750) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_1 : Fills candidates l3chunk1p5 := fi (decF 20 0x160f8ccb65d089311e22c438822da2c1f242c4ba1424a0485e218136a6bc62ed76a0583e61601d98a86421c188bbc2714df8c5daec426d4d78c763a826d4d78c5daed426d4d78c763a80b07cc2c03b3150c84383117784e29bf18bb5d88) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_2 : Fills candidates l3chunk2p5 := fi (decF 20 0x1c0d810444c0160f81c424a01c0d810444c0160f81c423bede6e978a506833d9c4d3b70d55a9b5169e941a0cf67134edc3556a6d45a79160f9970fcc583e65c3f03884941c4e17020c98177dbcdd2f14a0160f921625d00207880bc000160f8ccb65d00207880bc000) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_3 : Fills candidates l3chunk3p5 := fi (decF 20 0x5aa63b1cb91c6772aa994885d5b4250c822142c1089e89aba734e6ad531d8e5503a057a26ae9cd39aaa63b1ca4520381309437dbcdd2f14a0) [770,771,768,769,773,775,772,774,778,779,776,777,781,783,780,782,833,832] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_4 : Fills candidates l3chunk4p5 := fi (decF 20 0x583e612a82d04b4950968984b91c6772aa994885d5094324a12110a160844f456d532910ba6ae9cd39aaa63b1c4c250) [836,837,834,835,839,841,838,840,843,842] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_5 : Fills candidates l3chunk5p5 := fi (decF 20 0x2a9512c452123a0c05329091d0602854b11867c2b799ca6bd65b565e72c5509a117c2954a1a48583e612954a1a44c250) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_6 : Fills candidates l3chunk6p5 := fi (decF 20 0x521206950602810aa754ea9d55aaa544b114848e83014ca42474180a152c4619f0ade6729d552a2584c250) [848,850,849,851,844,846,845,847,854,858,855,859,852,856,853,857,861,865,863,867,860,864,862,866,872,874,873,875,868,870,869,871,878,882,879,883,876,880,877,881,885,898,896,900,884,897,886,899] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_7 : Fills candidates l3chunk7p5 := fi (decF 20 0xaa6523f1f8684844280e2785aa6432190281d02bd3709dc5160f81c42342456070712814ca47e3f0db4242214070e0844f4dc27844f89b12d51c0d8104c250) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_8 : Fills candidates l3chunk8p5 := fi (decF 20 0x29091d060285414388c33e270ae12a9434906bbd02c1f30b00eec5a2c1f03884684a170ac0e0e1160f81c424a053291f8fc342422140713c0583e071092814ca47e3f0d09088501c4f0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_9 : Fills candidates l3chunk9p5 := fi (decF 20 0x389c2e0418988c01a568e06c082212909034a83014080a16f5317bc19302612e76aa951ce831a52123a0c05329091d060285414570) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_10 : Fills candidates l3chunk10p5 := fi (decF 20 0x16a990c8640a0740af4dc27714583e07109282848442840c050a8984a14583e071092807036041f1df8e270b8106262300695a381b020884a4240d2a0c05020285bd4c5ef064c0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_11 : Fills candidates l3chunk11p5 := fi (decF 20 0x9088501c2a6523f1f89e14583e07108d0942e1581c1c22c1f03884940a6523f1f86da12110a038704227a6e0a9948fc7e1a12110a03854ca47e3f0d09088501c4f0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_12 : Fills candidates l3chunk12p5 := fi (decF 20 0x50602994848e83014e94848e830142a0a1c4619f138570954a1a4835de8160f9858077628b07c0e211a122b0383868b07c0e2125029948fc7e109088501c4f0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_13 : Fills candidates l3chunk13p5 := fi (decF 20 0xc4600d21c0d810442521206950602810142dea62f75c4e17020c68e06c08462300690e06c082212909034a83014080a16f5317bc19302612e76aa951ce831290905414570) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_14 : Fills candidates l3chunk14p5 := fi (decF 20 0x180a150515c391c65f2be484a19044280e2782a951ce83129091830142a0a2b87238cbe57c909432088501c4f009088508180a152b4242214206028544c2501c0d8107c77e389c2e0418d1c0d810444c0) [903,904,901,902,906,908,905,907,911,912,909,910,914,916,913,915] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_15 : Fills candidates l3chunk15p5 := fi (decF 20 0x2456070716428b07c0e21178299489ed3da7b14242214071640583e581a8bc1aab536a2d3dac8a2c1f038845e14245607071640583e07108bc2daeec927935390030142a261282a951ce831290905414570) [921,923,922,924,917,919,918,920,927,931,928,932,925,929,926,930,934,938,936,940,933,937,935,939] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_16 : Fills candidates l3chunk16p5 := fi (decF 20 0x16d3118034445a0b4a4240d050b40583e581a88b07c0e211160f9606a368b07c0e21178299489ed3da7b14242214071640583e581a8d160f81c422f0091581c1c590) [945,947,946,948,941,943,942,944,960,964,961,965,949,962,950,963,967,971,969,973,966,970,968,972] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_17 : Fills candidates l3chunk17p5 := fi (decF 20 0x1c0d8107c5a006028107c3683014080a16822b566f167158147036042fb5a0a0c05021ac5a15dd924f3807862e833d9c4d3c116988c01a4d2d02814fe9f678a7c53118034445a0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_18 : Fills candidates l3chunk18p5 := fi (decF 20 0x602854d62d0c4619f0866b02d5eb2acc07a0bfd7e8a84d08be15954a1d416825a4866b02948482a6b106028107c2d01c0d8107c5a0b4180a04050b4115ab378b38ac0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_19 : Fills candidates l3chunk19p5 := fi (decF 20 0x521206903014086b1685b309774141cc852909183014e94848c180a15358b4311867c219ac0b6612ee8283990a5212306029d2909054d62d0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_20 : Fills candidates l3chunk20p5 := fi (decF 20 0x16612e6aa5474a793214a42474180a74a42460c050a8285a188c33e2715814a42460c050a8285a12a9434906d60148482a6b1684578ab14e28b5b14c4600d2fb5a02909034d62d0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_21 : Fills candidates l3chunk21p5 := fi (decF 20 0xb95c2dc726b60c4600d26968140a7f4fb3c53e0c4600d21c0d8108c4600d111682948481a40c05020285a0623006888b40a053fa7d9e29f062300690e06c084623006888b414a4240d20602810142d03118034445a00602810142d0984bba53c990) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_22 : Fills candidates l3chunk22p5 := fi (decF 20 0x3014080a1685b30973552a3a53c990a5212306029d2909183014e94848e830142a0a1686230cf89c1954a1a4836b00a4241535883014080a12909054d62d0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_23 : Fills candidates l3chunk23p5 := fi (decF 20 0x60285414252120a9ac5a172b85b8e4d6c188c01a4d2d02814fe9f678a7c5a62300690e06c08222d052909034a83014080a1682814fe9f678a7c5a62300690e06c08222d052909034142d0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_24 : Fills candidates l3chunk24p5 := fi (decF 20 0x602810143a031180348703604110d00a4240d2a0c0502028683014083e1d05d067b389a4c62d31180349a2381b020f86800c05020285a1309774a79320521230602854142d0984bba53c9902909054142d0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_25 : Fills candidates l3chunk25p5 := fi (decF 20 0x2da0c05022d8e20f35e5bc92735d062300693447036041f0d01e6bcb7924e6ba0c4600d2688e06c083e1a02814fe9f62cb5d1c4e1701e3bc7062300690e06c08462300690e06c08462300690e06c08221a052909034143a0) [976,977,974,975,979,981,978,980] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_26 : Fills candidates l3chunk26p5 := fi (decF 20 0x146426370b8042308fd0eb036062d19233370b8042c6142a1d43686c0c8f01a170080e06c08f73400c8f01a170080e06c08f73400c8f01a170080e06c08f7340519090342e01006028116c710191e0342e0101c0d811ee68019090342e010) [984,985,982,983,987,989,986,988,992,993,990,991,995,997,994,996,1000,1001,998,999,1003,1005,1002,1004] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_27 : Fills candidates l3chunk27p5 := fi (decF 20 0x519098202e0108bf1762dbcf79e2d191e1db6d19098dc2e0108c23f43ac0d818b4647876d19098dc2e010) [1008,1009,1006,1007,1011,1013,1010,1012,1025,1026,1014,1024,1028,1030,1027,1029] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_28 : Fills candidates l3chunk28p5 := fi (decF 20 0x2d03081db6d03098dc4e010fc2417aaf4de8803080349a0101c0d8107c680191e19dab6da323c319098202e010) [1032,1031] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_29 : Fills candidates l3chunk29p5 := fi (decF 20 0x2db681840ed030982080c2637203081c0adb681840ed03098204e010) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_30 : Fills candidates l3chunk30p5 := fi (decF 20 0x6130415a06103b6da06131b89c021f8482f55e9bd1006131b89c40c200d2680407036041f1a0281840e056818401039103081c04e010) [1034,1033] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_31 : Fills candidates l3chunk31p5 := fi (decF 20 0xc20081c881840e056db40c20768184c10406103815b6d03081d03098204e010) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_32 : Fills candidates l3chunk32p5 := fi (decF 20 0x46142a1d43686c0184c10271191e0202e0107b2c25ebb0760a1edb0950ea1d43803099819199b89c68c84cc648ccdc2e0108c28543a86d0d87baa150eb0760a1edb0950ea1d4387b2c25ebb0760a28184c6e271a06103815030802072010) [1039,1041,1040,1042,1035,1037,1036,1038,1045,1049,1046,1050,1043,1047,1044,1048,1052,1056,1054,1058,1051,1055,1053,1057,1061,1062,1059,1060,1064,1066,1063,1065,1071,1073,1072,1074,1067,1069,1068,1070,1077,1090,1078,1091,1075,1088,1076,1089,1093,1097,1095,1099,1092,1096,1094,1098,1102,1103,1100,1101,1105,1107,1104,1106] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_33 : Fills candidates l3chunk33p5 := fi (decF 20 0x610040e4681840e8184c10540c266064666e271030802072340c20740c2608203098dc4e232130405c0200c05022d8e2032131b85c020f7542a1d60ec140c84cc648ccdc2e010) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_34 : Fills candidates l3chunk34p5 := fi (decF 20 0x2a09001056e570b72b50480081c8c678cb18d5b6d41201db1a130409c6e570b71c9b03419ece26a30803098204e010) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled3_35 : Fills candidates l3chunk35p5 := fi (decF 7 0x239c718df1b6358b95c2dc728d22a09001056e570b724120020726c0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_0 : Fills candidates l4chunk0p5 := fi (decF 20 0xabad74ae7eb4d87b3d5e850481322206fd7cbd310fb3d5e850481322206fd7cbd310db609027518a2f642b6a190870ea4d054e29bf18f85ef8) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_1 : Fills candidates l4chunk1p5 := fi (decF 20 0x40f3690103c664040f3690103c660c00057caf8c741867a3d9eaf4440dfaf97a486421c1887d9eaf4440dfaf97a486421c1886c1204c856d43211d91480e1d69b0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_2 : Fills candidates l4chunk2p5 := fi (decF 20 0x28b5056944a231468767469d81d0c0002a8b4435a51288c0d3b03a1800028b4435a51288c5d910d690fa1f0045c0e830468a01d0c0d02079b4180007764b2cb66160583e33651740081e33060001dd92cb2d9858160f8cd945d002078cc18000) [1154,1155,1152,1153,1157,1159,1156,1158] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_3 : Fills candidates l4chunk3p5 := fi (decF 20 0x2db468761d0c0002ec76ad30d61a069d81d0c000145a21ad2894462ec886b487d0f8a34ec0e8600016ec886b487d0f8a343d3b6d1a2807430000) [1162,1163,1160,1161,1165,1167,1164,1166,1170,1171,1168,1169,1173,1175,1172,1174,1217,1218,1176,1216,1220,1222,1219,1221,1225,1226,1223,1224,1228,1230,1227,1229] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_4 : Fills candidates l4chunk4p5 := fi (decF 20 0x5a34500e860000a2d415a51288c51a1d9d1a1e9d1a281db68d0ec3a180005d8ed5a61ac3451a1e9d1a2807430000) [1233,1234,1231,1232,1236,1238,1235,1237] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_5 : Fills candidates l4chunk5p5 := fi (decF 20 0x28d14090180005027cca626c4c5b4687a650c0002813e653136262da343d328600015889d994c3d878a343b32951a1e9d1a2807430000) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_6 : Fills candidates l4chunk6p5 := fi (decF 20 0xb408b81d060001f3ae112e51118022e1810b03a0c1a343d33f180005027c90b12e85b4687a480c0002813e48589742da343d24060001588a812178860) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_7 : Fills candidates l4chunk7p5 := fi (decF 20 0x103ceda042c0e83000093cb089728fb40103ce810b0e813b03a0c00024f7d689728fa45a040f3a045c1990103c404040f3022e07418000) [1240,1239,1242,1241] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_8 : Fills candidates l4chunk8p5 := fi (decF 20 0x502079d021618103c404040f3a042c0e90103c6656d02079d02160808081e1d06000024b844b94860022e1d021607418000) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_9 : Fills candidates l4chunk9p5 := fi (decF 20 0xa040f3696c0014595c7409f1996cba0040f1996c68103cda5e0005027c405e3ef0040f101786d02078cc18000092e0cd94860a045c199502078808081e332020788018000) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_10 : Fills candidates l4chunk10p5 := fi (decF 20 0x11703a0c0003e75c225ca2230040f0e830000125c225ca43001170e810b0c081e7408587409d81d06000127beb44b947d2068a01d0c0d0207880182c5df9b62efc58a8c0d020788018000) [1244,1243] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_11 : Fills candidates l4chunk11p5 := fi (decF 20 0x45c3021618103ceda042c0e83000093cb089728fb45a040f19830000125c19b290c1408b8332a040f1010103ced022e07418000) [1246,1245] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_12 : Fills candidates l4chunk12p5 := fi (decF 20 0x5022e0cc8081e20202078ccada040f3a042c302078808081e7408581d202078ccad02079d021608018000) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_13 : Fills candidates l4chunk13p5 := fi (decF 20 0x125056af10c0345031a1d874300001657121625d01a1d87498bbf36c5df8b15181a040f3696c0014595c7409f1996cba0040f1996c68103cda5e0005027c405e3ef0040f101786d02078cc18000) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_14 : Fills candidates l4chunk14p5 := fi (decF 20 0x59148074186a0022e074180001657121625d01a1d874302040f1010103c664040f101010b03a4040f199011703a4040f1990103c404040f199010b03a4040f101011703a0c11a1d8743000009282b5788601a2807430000) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_15 : Fills candidates l4chunk15p5 := fi (decF 20 0x2a1908700c143210e0c436a1908ec8a40d0c84382632c65d91480741830481322206c1204ea3145ec8550c84382632c6474186a0) [1249,1250,1247,1248,1252,1254,1251,1253,1257,1258,1255,1256,1260,1262,1259,1261] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_16 : Fills candidates l4chunk16p5 := fi (decF 20 0x3c1dea2509af8642f27831f7f62d773c9e0a813e7f26a720adca531d44e89c56e3c9e0c6d8d8a04f9db4b87e07108bc2bf77eb44a13591e0ef51284d7c41204c888143210e0c46a0) [1264,1263,1267,1268,1265,1266,1270,1281,1269,1280,1284,1285,1282,1283,1287,1289,1286,1288,1292,1293,1290,1291,1295,1297,1294,1296,1300,1301,1298,1299,1303,1305,1302,1304,1307,1306,1309,1308] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_17 : Fills candidates l4chunk17p5 := fi (decF 20 0x32180344a13ff15dd92cb2aee793c0d4e402cae3a04f98b2b8b0351b409f038845e15fe9581c1c590165701c422f06e5298ea2744e190bc9e0c7dfd8f077a89426be2d773c9e0a813e7f26a720) [1311,1310,1313,1312,1316,1317,1314,1315,1319,1321,1318,1320,1323,1322] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_18 : Fills candidates l4chunk18p5 := fi (decF 20 0x5b5bcf278663302b2580744a11ac95e4f063ec8c5165701c422f064300689427fe2bbb259655dcf2781a9c828b2b8e813e581a8bc1b94a63a89d138165701c422f0) [1326,1327,1324,1325,1329,1331,1328,1330,1333,1332,1345,1346,1334,1344,1348,1350,1347,1349,1353,1354,1351,1352,1356,1358,1355,1357,1361,1362,1359,1360,1364,1366,1363,1365,1369,1370,1367,1368,1372,1374,1371,1373] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_19 : Fills candidates l4chunk19p5 := fi (decF 20 0x381b020f86816f93c544a128d0381b020f86816f93c544a128d14703604110d0283014080a1d05b5bd4ccb66b342b79e4f0cc66056f5332d9acd0) [1377,1378,1375,1376,1380,1382,1379,1381,1385,1386,1383,1384,1388,1390,1387,1389,1393,1394,1391,1392,1396,1398,1395,1397,1410,1411,1408,1409,1413,1415,1412,1414,1418,1419,1416,1417,1421,1423,1420,1422,1426,1427,1424,1425,1429,1431,1428,1430,1434,1435,1432,1433,1437,1439,1436,1438,1442,1443,1440,1441,1445,1447,1444,1446,1449,1448,1451,1450,1453,1452,1455,1454,1457,1456,1459,1458] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_20 : Fills candidates l4chunk20p5 := fi (decF 20 0x3014083e38801840103900803014083e38803014083e12909034143a01c0d8104434029090348180a04050e80c4600d110d00a4240d2a0c05020284180a041f0e80c4600d21c0d8104434029090348180a04229090348180a0422909034143a0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled4_21 : Fills candidates l4chunk21p5 := fi (decF 1 0x30802072010) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled5_0 : Fills candidates l5chunk0p5 := fi (decF 20 0xa8e4676994b2916db51c8caf2298a0b549a91af28fee0a8e4657914c505aa4d48d7947f705b51c8ced449938) [1536,1537,1472,1473,1539,1541,1538,1540,1544,1545,1542,1543,1547,1549,1546,1548] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled5_1 : Fills candidates l5chunk1p5 := fi (decF 20 0x47230ccb65d0a8e467695a8e4610178a845b6a39196089450565acaec112ee0b6a39196089450565acaec112ee047232c1128a0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled5_2 : Fills candidates l5chunk2p5 := fi (decF 20 0x5b74da476a3918b0351785472314aa9552a2d160f8ccb65d04723204c0780a0583e332d97411c8c81301e028a8e467696cc2c0103c665b000547230ccb65d0) [1554,1556,1555,1557,1550,1552,1551,1553,1560,1564,1561,1565,1558,1562,1559,1563,1567,1571,1569,1573,1566,1570,1568,1572,1578,1580,1579,1581,1574,1576,1575,1577,1584,1588,1585,1589,1582,1586,1583,1587,1600,1604,1602,1606,1590,1603,1601,1605] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem filled5_3 : Fills candidates l5chunk3p5 := fi (decF 5 0x140c20701c8042d160f9606a2f0) [] (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem layerDone0 : Fills DiffWalk.Orbit.Batch3.candidates layer0 := by
  unfold layer0
  refine joinGroups filled0_0 ?_
  refine joinGroups filled0_1 ?_
  refine joinGroups filled0_2 ?_
  refine joinGroups filled0_3 ?_
  intro x h; contradiction
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem layerDone1 : Fills DiffWalk.Orbit.Batch3.candidates layer1 := by
  unfold layer1
  refine joinGroups filled1_0 ?_
  refine joinGroups filled1_1 ?_
  refine joinGroups filled1_2 ?_
  refine joinGroups filled1_3 ?_
  refine joinGroups filled1_4 ?_
  refine joinGroups filled1_5 ?_
  refine joinGroups filled1_6 ?_
  refine joinGroups filled1_7 ?_
  refine joinGroups filled1_8 ?_
  refine joinGroups filled1_9 ?_
  refine joinGroups filled1_10 ?_
  refine joinGroups filled1_11 ?_
  refine joinGroups filled1_12 ?_
  refine joinGroups filled1_13 ?_
  refine joinGroups filled1_14 ?_
  refine joinGroups filled1_15 ?_
  refine joinGroups filled1_16 ?_
  refine joinGroups filled1_17 ?_
  refine joinGroups filled1_18 ?_
  refine joinGroups filled1_19 ?_
  refine joinGroups filled1_20 ?_
  refine joinGroups filled1_21 ?_
  intro x h; contradiction
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem layerDone2 : Fills DiffWalk.Orbit.Batch3.candidates layer2 := by
  unfold layer2
  refine joinGroups filled2_0 ?_
  refine joinGroups filled2_1 ?_
  refine joinGroups filled2_2 ?_
  refine joinGroups filled2_3 ?_
  refine joinGroups filled2_4 ?_
  refine joinGroups filled2_5 ?_
  refine joinGroups filled2_6 ?_
  refine joinGroups filled2_7 ?_
  refine joinGroups filled2_8 ?_
  refine joinGroups filled2_9 ?_
  refine joinGroups filled2_10 ?_
  refine joinGroups filled2_11 ?_
  refine joinGroups filled2_12 ?_
  refine joinGroups filled2_13 ?_
  refine joinGroups filled2_14 ?_
  refine joinGroups filled2_15 ?_
  refine joinGroups filled2_16 ?_
  refine joinGroups filled2_17 ?_
  refine joinGroups filled2_18 ?_
  refine joinGroups filled2_19 ?_
  refine joinGroups filled2_20 ?_
  refine joinGroups filled2_21 ?_
  refine joinGroups filled2_22 ?_
  refine joinGroups filled2_23 ?_
  refine joinGroups filled2_24 ?_
  refine joinGroups filled2_25 ?_
  refine joinGroups filled2_26 ?_
  refine joinGroups filled2_27 ?_
  refine joinGroups filled2_28 ?_
  refine joinGroups filled2_29 ?_
  refine joinGroups filled2_30 ?_
  refine joinGroups filled2_31 ?_
  refine joinGroups filled2_32 ?_
  refine joinGroups filled2_33 ?_
  refine joinGroups filled2_34 ?_
  refine joinGroups filled2_35 ?_
  intro x h; contradiction
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem layerDone3 : Fills DiffWalk.Orbit.Batch3.candidates layer3 := by
  unfold layer3
  refine joinGroups filled3_0 ?_
  refine joinGroups filled3_1 ?_
  refine joinGroups filled3_2 ?_
  refine joinGroups filled3_3 ?_
  refine joinGroups filled3_4 ?_
  refine joinGroups filled3_5 ?_
  refine joinGroups filled3_6 ?_
  refine joinGroups filled3_7 ?_
  refine joinGroups filled3_8 ?_
  refine joinGroups filled3_9 ?_
  refine joinGroups filled3_10 ?_
  refine joinGroups filled3_11 ?_
  refine joinGroups filled3_12 ?_
  refine joinGroups filled3_13 ?_
  refine joinGroups filled3_14 ?_
  refine joinGroups filled3_15 ?_
  refine joinGroups filled3_16 ?_
  refine joinGroups filled3_17 ?_
  refine joinGroups filled3_18 ?_
  refine joinGroups filled3_19 ?_
  refine joinGroups filled3_20 ?_
  refine joinGroups filled3_21 ?_
  refine joinGroups filled3_22 ?_
  refine joinGroups filled3_23 ?_
  refine joinGroups filled3_24 ?_
  refine joinGroups filled3_25 ?_
  refine joinGroups filled3_26 ?_
  refine joinGroups filled3_27 ?_
  refine joinGroups filled3_28 ?_
  refine joinGroups filled3_29 ?_
  refine joinGroups filled3_30 ?_
  refine joinGroups filled3_31 ?_
  refine joinGroups filled3_32 ?_
  refine joinGroups filled3_33 ?_
  refine joinGroups filled3_34 ?_
  refine joinGroups filled3_35 ?_
  intro x h; contradiction
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem layerDone4 : Fills DiffWalk.Orbit.Batch3.candidates layer4 := by
  unfold layer4
  refine joinGroups filled4_0 ?_
  refine joinGroups filled4_1 ?_
  refine joinGroups filled4_2 ?_
  refine joinGroups filled4_3 ?_
  refine joinGroups filled4_4 ?_
  refine joinGroups filled4_5 ?_
  refine joinGroups filled4_6 ?_
  refine joinGroups filled4_7 ?_
  refine joinGroups filled4_8 ?_
  refine joinGroups filled4_9 ?_
  refine joinGroups filled4_10 ?_
  refine joinGroups filled4_11 ?_
  refine joinGroups filled4_12 ?_
  refine joinGroups filled4_13 ?_
  refine joinGroups filled4_14 ?_
  refine joinGroups filled4_15 ?_
  refine joinGroups filled4_16 ?_
  refine joinGroups filled4_17 ?_
  refine joinGroups filled4_18 ?_
  refine joinGroups filled4_19 ?_
  refine joinGroups filled4_20 ?_
  refine joinGroups filled4_21 ?_
  intro x h; contradiction
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem layerDone5 : Fills DiffWalk.Orbit.Batch3.candidates layer5 := by
  unfold layer5
  refine joinGroups filled5_0 ?_
  refine joinGroups filled5_1 ?_
  refine joinGroups filled5_2 ?_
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
def q0j := u3 1 23 46
def q0m := u2 2 34
def q0o := u2 2 46
def q0p := u2 14 34
def q0q := u3 1 23 34
def q0r := u2 14 46
def q0z := u3 2 10 48
def q10 := u3 7 17 46
def q11 := u3 14 22 48
def q15 := u3 7 17 34
def q16 := u2 14 47
def q17 := u2 14 41
def q18 := u2 2 47
def q19 := u2 2 41
def q1B := u3 14 22 47
def q1C := u3 2 10 47
def q1E := u2 10 39
def q1F := u2 22 39
def q1G := u2 1 40
def q1H := u2 7 40
def q1I := u3 14 22 41
def q1J := u3 2 10 41
def q1M := u2 10 33
def q1N := u2 22 33
def q1P := u3 15 21 32
def q1Q := u2 17 40
def q1R := u2 23 40
def q1U := u3 15 21 48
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
def q1n := u4 9 14 22 32
def q1o := u3 1 23 41
def q1p := u2 9 39
def q1q := u4 1 14 23 41
def q1r := u4 1 10 23 34
def q1s := u4 1 14 23 46
def q1t := u3 1 24 40
def q1v := u3 7 17 41
def q1w := u2 17 34
def q1x := u3 1 23 47
def q1y := u4 1 14 23 34
def q1z := u3 7 24 40
def q20 := u2 17 46
def q21 := u2 23 34
def q25 := u4 1 14 23 47
def q26 := u3 7 17 47
def q27 := u2 23 46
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
def q2M := u2 14 33
def q2N := u2 2 33
def q2P := u3 1 23 39
def q2Q := u3 1 23 33
def q2R := u2 15 33
def q2U := u3 1 40 46
def q2V := u4 3 9 14 32
def q2W := u4 10 15 21 32
def q2X := u4 2 10 21 32
def q2Y := u4 2 15 21 32
def q2c := u4 2 7 17 47
def q2d := u3 9 32 41
def q2e := u3 9 21 39
def q2f := u3 7 40 46
def q2g := u3 9 21 33
def q2h := u3 15 24 32
def q2k := u3 7 17 39
def q2l := u3 7 17 33
def q2m := u4 1 10 23 39
def q2n := u2 15 39
def q2p := u4 1 10 23 41
def q2q := u4 3 14 22 32
def q2u := u4 1 9 17 40
def q2x := u3 9 32 47
def q2y := u3 3 15 39
def q2z := u3 3 15 33
def q35 := u3 1 34 40
def q36 := u3 15 32 41
def q37 := u4 3 14 22 40
def q38 := u4 3 9 22 32
def q39 := u4 2 10 21 40
def q3B := u3 8 17 39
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
def q3S := u3 15 32 47
def q3T := u3 3 21 46
def q3X := u3 8 23 33
def q3a := u3 8 14 41
def q3b := u3 8 14 47
def q3c := u3 2 8 41
def q3d := u3 2 8 47
def q3j := u3 10 14 47
def q3m := u3 3 21 41
def q3n := u3 1 16 41
def q3o := u3 1 16 47
def q3p := u3 7 16 41
def q3q := u3 7 16 47
def q3r := u3 1 17 46
def q3s := u3 1 17 34
def q3t := u3 10 14 41
def q3v := u4 7 17 22 46
def q3w := u4 2 7 17 46
def q40 := u3 2 22 47
def q42 := u3 3 21 48
def q43 := u4 7 17 22 34
def q44 := u3 16 32 41
def q45 := u3 16 32 47
def q4B := u3 2 22 41
def q4F := u4 2 7 17 34
def q4G := u3 9 39 48
def q4H := u3 9 33 48
def q4I := u4 9 14 22 41
def q4N := u3 9 17 39
def q4O := u3 9 17 33
def q4Q := u2 24 39
def q4R := u3 16 24 40
def q4S := u2 24 33
def q4T := u2 24 32
def q4U := u3 7 16 40
def q4V := u3 2 10 40
def q4W := u3 14 22 40
def q4X := u3 9 14 48
def q4Y := u3 3 21 34
def q4e := u4 9 17 21 40
def q4k := u3 1 10 23
def q4l := u3 7 17 22
def q4o := u3 1 21 39
def q4p := u3 1 21 33
def q4q := u3 3 7 39
def q4r := u3 3 7 33
def q4s := u3 3 8 46
def q4t := u3 3 8 34
def q4v := u3 3 16 46
def q4w := u3 16 21 46
def q52 := u3 15 21 33
def q53 := u3 3 21 47
def q54 := u3 15 39 48
def q55 := u3 15 33 48
def q5A := u3 3 16 34
def q5B := u3 16 21 34
def q5C := u4 10 14 23 39
def q5L := u4 7 17 22 41
def q5M := u3 15 21 39
def q5N := u3 3 9 33
def q5O := u3 8 21 46
def q5P := u3 8 21 34
def q5Q := u4 9 14 22 47
def q5T := u2 14 40
def q5U := u4 1 14 23 39
def q5V := u2 2 40
def q5Y := u3 1 10 46
def q5a := u4 7 17 22 47
def q5b := u3 16 24 32
def q5c := u3 15 21 41
def q5d := u2 24 40
def q5e := u3 3 9 39
def q5j := u4 1 14 23 33
def q5n := u3 10 16 34
def q5o := u3 16 22 34
def q5r := u3 15 21 47
def q5s := u3 1 39 48
def q5t := u3 1 33 48
def q5u := u3 3 9 41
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
def q6W := u3 23 33 41
def q6X := u3 1 10 34
def q6a := u3 17 34 40
def q6b := u3 9 22 39
def q6c := u3 23 32 47
def q6d := u3 17 32 47
def q6f := u4 2 7 17 39
def q6l := u3 2 10 15
def q6m := u3 9 14 32
def q6q := u4 2 7 17 33
def q6x := u3 1 14 41
def q6y := u3 1 14 47
def q77 := u3 17 22 46
def q78 := u3 17 22 34
def q7B := u3 1 16 40
def q7C := u3 1 10 41
def q7D := u3 1 10 47
def q7E := u3 2 21 32
def q7F := u3 3 14 32
def q7G := u4 2 10 15 41
def q7I := u3 10 15 48
def q7L := u2 8 48
def q7M := u3 1 33 41
def q7N := u3 7 33 41
def q7P := u3 14 23 39
def q7Q := u3 14 23 33
def q7R := u2 3 21
def q7Y := u3 2 7 41
def q7Z := u3 2 7 47
def q7e := u3 21 32 41
def q7i := u3 9 14 41
def q7j := u3 9 14 47
def q7k := u3 21 32 47
def q7l := u3 1 14 46
def q7m := u3 3 32 41
def q7n := u3 2 15 32
def q7t := u4 2 10 21 41
def q7x := u3 10 23 46
def q7y := u3 10 23 34
def q83 := u3 10 15 39
def q84 := u3 10 15 33
def q85 := u3 1 14 34
def q86 := u3 3 32 47
def q8A := u3 9 15 39
def q8B := u3 8 17 41
def q8C := u3 2 21 41
def q8D := u3 2 21 47
def q8E := u3 9 15 33
def q8F := u3 8 23 41
def q8M := u2 7 17
def q8N := u3 14 23 46
def q8O := u3 15 23 39
def q8P := u2 1 23
def q8Q := u3 15 23 33
def q8R := u3 8 23 46
def q8S := u3 8 17 46
def q8c := u4 2 10 21 47
def q8d := u4 2 10 15 47
def q8e := u2 16 46
def q8f := u2 16 34
def q8k := u3 8 17 47
def q8l := u3 8 23 47
def q8n := u3 14 23 34
def q8o := u3 2 7 46
def q8p := u3 2 10 21
def q8q := u3 8 23 34
def q8r := u3 3 14 22
def q8s := u3 8 17 34
def q8w := u2 1 39
def q8x := u2 1 33
def q8y := u3 3 33 48
def q8z := u3 3 39 48
def q90 := u3 21 39 48
def q91 := u3 21 33 48
def q99 := u3 2 17 41
def q9A := u3 1 14 23
def q9B := u3 2 17 47
def q9C := u3 3 14 41
def q9D := u3 2 7 17
def q9E := u3 3 14 47
def q9H := u3 2 7 34
def q9K := u3 2 17 39
def q9L := u3 2 17 33
def q9Y := u3 3 22 46
def q9Z := u3 9 22 46
def q9a := u3 1 16 34
def q9b := u3 1 16 46
def q9c := u3 3 22 34
def q9d := u3 7 16 46
def q9e := u3 7 16 34
def q9f := u3 10 21 46
def q9g := u3 10 21 34
def q9j := u4 10 15 32 41
def q9k := u3 10 21 39
def q9l := u3 10 21 33
def q9m := u3 9 17 32
def q9n := u3 10 23 39
def q9o := u3 10 23 33
def q9p := u3 15 23 32
def q9q := u3 17 22 39
def q9r := u3 17 22 33
def q9x := u4 3 14 22 41
def qA0 := u3 9 22 34
def qA2 := u3 8 16 24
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
def qAR := u2 7 39
def qAS := u2 7 33
def qAh := u2 17 41
def qAi := u2 17 47
def qAj := u3 10 15 47
def qAk := u3 10 15 41
def qAq := u3 14 24 40
def qAr := u4 3 14 22 47
def qAs := u1 33
def qAt := u1 39
def qAu := u3 14 23 41
def qAv := u3 14 23 47
def qAy := u3 24 33 46
def qAz := u4 3 21 32 41
def qB0 := u4 3 21 32 47
def qB1 := u3 9 14 24
def qB2 := u3 1 14 24
def qB3 := u3 7 22 41
def qB4 := u3 7 22 47
def qB5 := u3 1 16 48
def qB6 := u3 3 22 39
def qB7 := u3 3 22 33
def qBD := u3 7 32 41
def qBE := u3 7 32 47
def qBF := u3 1 32 41
def qBG := u3 1 32 47
def qBH := u3 17 21 40
def qBS := u3 17 33 46
def qBT := u3 10 15 21
def qBU := u3 3 9 22
def qBa := u3 2 24 40
def qBb := u4 17 22 32 41
def qBk := u3 23 33 46
def qBl := u3 2 7 24
def qBm := u3 8 24 40
def qBn := u3 2 21 48
def qBo := u2 23 41
def qBp := u2 23 47
def qC3 := u4 17 22 32 47
def qC4 := u3 3 23 40
def qCL := u3 2 15 41
def qCM := u3 2 15 47
def qCP := u2 1 17
def qCQ := u2 7 23
def qCR := u3 2 21 40
def qCS := u3 9 22 41
def qCT := u3 9 22 47
def qCW := u3 9 17 40
def qCX := u3 7 16 33
def qCY := u3 7 16 39
def qCZ := u4 10 23 32 41
def qCa := u4 10 23 32 47
def qCb := u3 1 16 39
def qCc := u3 1 16 33
def qCz := u3 8 14 23
def qD0 := u3 2 8 17
def qD3 := u3 3 14 46
def qD4 := u3 3 14 34
def qD5 := u3 8 24 32
def qD6 := u3 2 15 24
def qD7 := u3 2 21 46
def qD8 := u4 1 9 14 24
def qD9 := u3 2 21 34
def qDA := u3 2 15 21
def qDB := u3 3 9 14
def qDC := u3 10 21 40
def qDD := u3 10 21 32
def qDE := u3 3 22 40
def qDF := u3 3 22 32
def qDR := u3 2 39 48
def qDS := u3 2 33 48
def qDT := u3 14 39 48
def qDU := u3 14 33 48
def qDV := u3 7 17 32
def qDW := u3 17 22 41
def qDX := u3 10 22 41
def qDY := u3 10 22 47
def qDZ := u3 17 22 47
def qDa := u3 1 9 33
def qDb := u3 1 9 39
def qDc := u3 1 23 32
def qDd := u3 10 23 41
def qDe := u3 10 23 47
def qDr := u3 7 22 46
def qDs := u3 10 15 46
def qDv := u4 7 17 40 46
def qDw := u3 2 17 46
def qDz := u3 3 16 33
def qE0 := u3 3 16 39
def qE1 := u3 2 7 39
def qE2 := u3 16 21 39
def qE3 := u3 16 21 33
def qEE := u4 9 15 33 41
def qEF := u4 1 10 16 34
def qEG := u4 1 10 16 46
def qEH := u3 7 22 34
def qEI := u4 7 16 22 34
def qEJ := u4 7 16 22 46
def qEK := u3 10 15 34
def qEN := u4 16 24 32 41
def qEO := u4 9 14 24 32
def qEP := u4 7 17 34 40
def qEQ := u3 2 17 34
def qER := u4 1 23 40 46
def qES := u4 7 23 33 41
def qET := u3 3 14 40
def qEU := u4 10 21 32 41
def qEV := u4 1 9 24 40
def qEW := u4 10 21 32 47
def qEm := u2 1 16
def qEn := u2 16 33
def qEo := u2 16 39
def qEp := u2 7 16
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
def qG7 := u3 15 23 40
def qGI := u4 9 15 33 46
def qGJ := u4 2 8 17 47
def qGK := u4 2 8 17 41
def qGP := u3 24 33 41
def qGQ := u4 15 21 32 41
def qGR := u4 15 21 32 47
def qGS := u3 24 32 41
def qGi := u4 7 17 32 41
def qGj := u2 8 33
def qGk := u2 8 39
def qHe := u4 14 22 40 46
def qHf := u4 14 22 34 40
def qHg := u4 2 10 40 46
def qHh := u4 2 10 34 40
def qHi := u2 10 14
def qHj := u4 1 9 14 47
def qHk := u4 1 9 14 34
def qHl := u4 1 9 14 46
def qHm := u4 1 9 14 41
def qHn := u4 3 8 32 41
def qHo := u4 3 8 32 47
def qHp := u2 2 22
def qHq := u2 3 14
def qHr := u4 9 14 32 41
def qHs := u4 9 14 32 47
def qHt := u4 2 15 32 41
def qHu := u4 2 15 32 47
def qI4 := u4 1 23 32 41
def qIi := u4 8 14 23 47
def qIj := u3 1 10 16
def qIk := u4 8 14 23 41
def qIl := u3 7 16 22
def qIm := u4 1 10 21 46
def qIn := u4 1 10 21 34
def qIq := u4 8 16 24 41
def qIr := u3 1 16 24
def qIs := u4 10 15 33 41
def qIt := u4 3 9 32 41
def qIu := u3 7 16 24
def qIv := u4 3 9 32 47
def qIw := u4 9 22 33 41
def qIx := u3 24 40 46
def qIy := u2 23 48
def qIz := u2 17 48
def qJN := u2 1 24
def qJO := u3 15 23 48
def qJP := u2 7 24
def qJQ := u4 1 9 32 41
def qJR := u4 1 9 17 32
def qJS := u4 1 9 32 47
def qJT := u2 9 14
def qJU := u4 8 17 33 46
def qJV := u2 2 15
def qJW := u4 8 23 33 46
def qLz := u2 2 17
def qM0 := u4 2 7 15 47
def qM1 := u4 2 7 15 34
def qM2 := u4 8 16 32 41
def qM3 := u4 8 16 32 47
def qM4 := u4 1 24 40 46
def qM6 := u3 7 24 32
def qM7 := u4 9 14 24 40
def qM8 := u3 1 24 32
def qM9 := u2 1 32
def qMA := u2 7 32
def qMB := u4 10 14 22 47
def qMC := u4 7 17 32 47
def qMD := u4 1 23 32 47
def qME := u4 8 17 33 41
def qMF := u4 8 23 33 41
def qMm := u4 3 7 22 46
def qMn := u4 3 7 22 34
def qMo := u4 2 17 21 41
def qMp := u4 2 17 21 47
def qMq := u4 1 14 24 40
def qMr := u2 9 22
def qMs := u2 10 15
def qMt := u2 14 24
def qMu := u2 2 24
def qMv := u4 2 7 15 46
def qMw := u4 2 7 15 41
def qMx := u4 9 24 32 41
def qMy := u5 9 14 22 32 41
def qMz := u5 2 10 15 32 41
def qN0 := u4 7 23 33 46
def qN1 := u2 8 17
def qN2 := u2 8 23
def qN3 := u4 1 17 33 46
def qNX := u4 1 9 24 32
def qNY := u4 2 10 39 48
def qNZ := u4 7 17 33 46
def qNa := u4 1 23 33 46
def qNb := u4 14 22 39 48
def qNc := u4 7 23 32 47
def qNd := u4 7 15 32 41
def qNe := u4 7 23 32 41
def qNf := u4 10 14 22 41
def qNg := u4 7 15 32 47
def qNh := u4 2 10 22 47
def qNi := u4 2 10 22 41
def qNj := u5 1 9 17 32 47
def qNk := u4 1 17 32 47
def qNl := u5 1 9 17 32 41
def qNm := u4 1 17 32 41
def qNn := u3 1 10 32
def qNo := u3 10 23 32
def qNp := u3 8 16 48
def qNq := u3 17 22 32
def qNr := u3 7 22 32
def qQp := u4 3 14 23 41
def qQq := u4 3 14 23 47
def qQt := u4 7 16 39 48
def qQu := u4 1 16 39 48
def qQv := u4 2 15 24 32
def qQw := u4 2 7 24 40
def qQx := u4 15 24 32 41
def qQy := u4 7 24 40 46
def qQz := u2 14 23
def qRN := u3 1 33 46
def qRO := u3 7 33 46
def qRP := u4 1 10 32 47
def qRQ := u4 1 10 32 41
def qRR := u4 7 22 32 47
def qRS := u4 7 22 32 41
def b0A := 0x7df9e5fbf7effe3f70fdfbf7fe5c3f7efdfbf7efdfbffbf3dbf7effefcf7e9fbf7fefd7970fdfbff5e5c3f
def b0B := 0x7df9e5fbf7effe3f70fdfbf7fe5c3f7efdfbf7efdfbffbefd3f7effefcf5e5fbf7ff3df970fdfbff7e9c3f
def b0C := 0x7df9edfbf7effe7b74fdfbf7fedd797efdfbf7efdfbffbedd3f7effefc75e5fbf7eebcbff0fdfbff2ffc3f
def b0D := 0x7df9edfbf7effe7b74fdfbf7fedd797efdfbf7efdfbffaebcbf7effefcf2fdfbf7fedd3ff0fdfbf75e7c3f
def b0E := 0x3ffae9fbf7effefbf0fdfbf7eebc3f7efdfbf7efdfbffbf3dbf7effefc75e5fbf7ff3df9f0fdfbf75e7c3f
def b0F := 0x7df8e9fbf7effe3af2fdfbf7eebcf87efdfbf7efdfbffbf3dbf7effefcf6e9fbf7fedd79f0fdfbf75e7c3f
def b0G := 0x7df8e9fbf7effe3af2fdfbf7eebcf87efdfbf7efdfbffbedd3f7effefc75e5fbf7ff3df9f0fdfbff6ebc3f
def b0H := 0x7df9edfbf7effe7a72fdfbf7fedcf87efdfbf7efdffdf8ffdbf7effe3ff4e5fbf7effd39f0fdfbff6e7c3f
def b0I := 0x7cf7e9fbf7effdfa72fdfbf7fe9cf87efdfbf7efdfbffbf3dbf7effebff4e5fbf7ff3d39f0fdfbff6e7c3f
def b0N := 0x7df9edfbf7effe7a72fdfbf7fedcf87efdfbf7efdffdf9efd3f7efdffbf4e5fbf7ff3d39f0fdfbff6e7c3f
def b0O := 0x7df9edfbf7effe7a72fdfbf7fedcf87efdfbf7efdffd7ff3dbf7effe7bf4e5fbf7fefd39f0fdfbff4e7c3f
def b0R := 0x7df7e9fbf7effdbf70fdfbf7fe9c3f7efdfbf7efdfbffbf3dbf7effefcf5e5fbf7ff3df970fdfbff5e5c3f
def b0S := 0x7df9edfbf7effe7a72fdfbf7fedcf87efdfbf7efdffd7ff3dbf7effe7bf4e5fbf7effd39f0fdfbff4e7c3f
def b0T := 0x7df9edfbf7effe7a72fdfbf7fedcf87efdfbf7efdffd7ff3dbf7effe7bf4e5fbf7fefd3ff0fdfbff4e7c3f
def b0U := 0x7df9edfbf7effe7a72fdfbf7fedcf87efdfbf7efdffd7ff3dbf7effe3ff4e5fbf7fefd39f0fdfbf7ee7c3f
def b0V := 0x7df9edfbf7effe7a72fdfbf7fedcf87efdfbf7efdffdf9efd3f7efdffbf4e5fbf7ff3d3ff0fdfbff6e7c3f
def b0W := 0x7df9edfbf7effe7a72fdfbf7fedcf87efdfbf7efdffdf8ffd3f7efdffbf4e5fbf7ff3d39f0fdfbff6e7c3f
def b0X := 0x7cf7e9fbf7effdfa72fdfbf7fe9cf87efdfbf7efdfbffbf3dbf7effebff6e5fbf7ff3d39f0fdfbff4e7c3f
def b0Y := 0x7cf7e9fbf7effdfa72fdfbf7fe9cf87efdfbf7efdfbffbf3dbf7effebf7ee5fbf7ff3d39f0fdfbff6e7c3f
def b0Z := 0x7cf7e9fbf7effdfa72fdfbf7fe9cf87efdfbf7efdfbffbf3d3f7effebff4e5fbf7ff3db9f0fdfbff6e7c3f
def b0a := 0x7cf7e9fbf7effdfa72fdfbf7fe9cf87efdfbf7efdfbffbf3dbf7effebff4e5fbf7ff1fb9f0fdfbff6e7c3f
def b0b := 0x3ffae5fbf7effefcf0fdfbf7ee7c3f7efdfbf7efdfbffbf3dbf7effefcf7e9fbf7fefd39f0fdfbff4e7c3f
def b0c := 0x3ffae5fbf7effefcf0fdfbf7ee7c3f7efdfbf7efdfbffbefd3f7effefcf4e5fbf7ff3db9f0fdfbff7ebc3f
def b0d := 0x7df9edfbf7effe7b74fdfbf7fedd797efdfbf7efdffdf9edd3f7effe3f75e5fbf7fedd3ff0fdfbf7fe7c3f
def b0e := 0x7df9edfbf7effe7b74fdfbf7fedd797efdfbf7efdffdf9edfbf7effe3f75e5fbf7fedd3ff0fdfbf75e7c3f
def b0f := 0x7df9edfbf7effe7b74fdfbf7fedd797efdfbf7efdffdf8fdd3f7effe3f75e5fbf7fedd3ff0fdfbf75e7c3f
def b0g := 0x7df9edfbf7effe7b74fdfbf7fedd797efdfbf7efdffdf9edd3f7effe3f75e5fbf7efdd3ff0fdfbf75e7c3f
def b0h := 0x7df9edfbf7effe7b74fdfbf7fedd787efdfbf7efdffd7ff1d3f7efdffc75e5fbf7ff1d79f0fdfbf75e7c3f
def b0i := 0x7df9edfbf7effe7b74fdfbf7fedd797efdfbf7efdffdf9edd3f7effe3f75e5fbf7fedd3ff0fdfbf75e7c3f
def b0j := 0x7df9edfbf7effe7b74fdfbf7fedd797efdfbf7efdfbffbf3cbf7effefc7fe1fbf7fedd797efdfbf75e7c3f
def b0k := 0x7df9edfbf7effe7b74fdfbf7fedd797efdfbf7efdfbffbedd3f7effefc75e5fbf7ff1ff9f0fdfbff3e1fbf
def b0l := 0x7df8e9fbf7effe7bf2fdfbf7eebcf87efdfbf7efdfbffbf3dbf7effebff7e5fbf7ff1d3ff0fdfbf75e7c3f
def b0u := 0x7df8e9fbf7effe7bf2fdfbf7eebcf87efdfbf7efdfbffbf1d3f7effefcf7e5fbf7ff3df9f0fdfbf75e7c3f
def b0v := 0x7df9edfbf7effe7bf2fdfbf7fefcf87efdfbf7efdfbffbf1d3f7effefc75e5fbf7ff1d79f0fdfbf75e7c3f
def m1I := 0x1020400000000800200000000408000000000000000020008000000800004000000408000000000200080
def m1J := 0x1020400000000800200000000408000000000000000020008000000000004000000400000000000200080
def m1K := 0x1020400000000800200000000408000000000000000020008000000000204000000400002000000200080
def m1L := 0x1020400000000800200000000408000000000000000000408000000800000000000008002000000204080
def m1M := 0x1020400000000800200000000408000000000000000000408000000800000000000000002000000204000
def m1N := 0x1020400000000800200000000408000000000000000020408000000800200000000000002000000204000
def m1Z := 0x1020400000000800200000000408000000000000000020008000000810000000000408002000000200080
def m1a := 0x1020400000000800200000000408000000000000000020008000000010004000000400002000000200080
def m1b := 0x1000400000000800200000000008000000000000000020008000000010200000000400002000000200080
def m1c := 0x1020400000000800200000000408000000000000000020008000000010200000000400002000000200080
def m1d := 0x1020000000000000200000000408000000000000000020008000000010200000000400002000000200080
def m1e := 0x1000400000000800200000000008000000000000000000408000000810000000000008002000000200080
def m1f := 0x1020400000000800200000000408000000000000000000408000000810000000000008002000000200080
def m1g := 0x1020000000000000200000000408000000000000000000408000000810000000000008002000000200080
def m1h := 0x1020400000000800200000000408000000000000000000408000000810000000000000002000000204080
def m1i := 0x1020400000000800200000000408000000000000000020408000000810200000000000002000000200080
def v00 : Nat × List Menu := (0,[])
end TripleMasks
open TripleMasks
def sample3100 : List Batch := [
(b0R,v00),
(b0R,v00),
(b0R,v00),
(b0R,v00),
(b0A,(0x1000400000000800200000000008000000000000000020008000000800004000000408000000000200080,[(56,[qIi,q0H]),(16,[q64,q3a,q9Y,qAs]),(48,[q2I,q8A,q42]),(40,[qIj,q01]),(32,[q8B,q04,q29]),(24,[q77,q9Z,q99,q9A,q4k])])),
(b0A,(m1I,[(32,[q9a]),(24,[q3v,q2J,q9A,q4k]),(40,[qIj,q8C,q01,q0C,q1g]),(56,[q5n,q3b,q0H,q2A,q1E]),(48,[q8D,q2I,q42,q0G,q1p]),(16,[qIk,qMm,q9Y,q2R,q1a,q0F])])),
(b0A,(m1I,[(32,[q9b]),(24,[q43,q2c,q9A,q4k]),(40,[qIj,q8D,q01,q0G,q1p]),(48,[q8C,q2I,q42,q0C,q1g]),(16,[q64,q3a,q0F,q2M,q1M]),(56,[qIi,qMn,q9c,q2n,q1h,q0H])])),
(b0A,(0x1020000000000000200000000408000000000000000020008000000800004000000408000000000200080,[(40,[qIj,q01]),(56,[q5n,q3b,q9c,qAt]),(48,[qGI,qEE,q2I,q8E,q42]),(32,[q8k,q2B,q06]),(24,[q78,qA0,q9B,q9A,q4k]),(16,[qIk,qBk,q6W,q0F])])),
(b0A,(0x1000400000000800200000000008000000000000000020008000000000004000000400000000000200080,[(32,[])])),
(b0A,(m1J,[(24,[])])),
(b0A,(m1J,[(24,[])])),
(b0A,(0x1020000000000000200000000408000000000000000020008000000000004000000400000000000200080,[(32,[])])),
(b0A,(0x1000400000000800200000000008000000000000000020008000000000204000000400002000000200080,[(40,[qEF]),(56,[qCz,q0H]),(48,[q2I,q8A,q42]),(32,[q9d,q05,q2C]),(16,[q64,q3a,qMo,q8C,q0C,q1g,qAs]),(24,[qDr,qCL,q7Y,q9A,q4k])])),
(b0A,(m1K,[(32,[q8F]),(56,[qCz,q9c,q2n]),(48,[q9Y,q2I,q42,q2R]),(16,[q64,q3a,q2M,q1M]),(24,[q43,q2c,q9A,q4k]),(40,[qEF,qMp,q8D,q0G,q1p,q1i])])),
(b0A,(m1K,[(32,[q8l]),(56,[qCz,q9Y,q2R]),(48,[q9c,q2I,q42,q2n]),(40,[q5n,q3b,q2A,q1E]),(24,[q3v,q2J,q9A,q4k]),(16,[qEG,qMo,q8C,q0C,q1g,q1b])])),
(b0A,(0x1020000000000000200000000408000000000000000020008000000000204000000400002000000200080,[(16,[qEG]),(56,[qCz,q0F]),(48,[qGI,qEE,q2I,q8E,q42]),(32,[q9e,q2D,q07]),(40,[q5n,q3b,qMp,q8D,q0G,q1p,qAt]),(24,[qEH,qCM,q7Z,q9A,q4k])])),
(b0B,(0x1000400000000800200000000008000000000000000000408000000800000000000008002000000204080,[(56,[qEI]),(40,[qD0,q0G]),(48,[q2I,q8A,q42]),(16,[q65,q3c,q9C,qAs]),(32,[q9b,q04,q29]),(24,[q7i,q6x,q5Y,q4l,q9D])])),
(b0B,(m1L,[(32,[q8k]),(40,[qD0,q9f,q1g]),(48,[q9g,q2I,q42,q1p]),(56,[q5o,q3d,q1F,q2E]),(24,[q1q,q1j,q4l,q9D]),(16,[qEJ,qQp,q9C,q0F,q2R,q1a])])),
(b0B,(m1L,[(32,[q8B]),(40,[qD0,q9g,q1p]),(48,[q9f,q2I,q42,q1g]),(16,[q65,q3c,q1N,q2N]),(24,[q25,q1r,q4l,q9D]),(56,[qEI,qQq,q9E,q0H,q2n,q1h])])),
(b0B,(0x1020000000000000200000000408000000000000000000408000000800000000000008002000000204080,[(16,[qEJ]),(56,[q5o,q3d,q9E,qAt]),(32,[q9a,q2B,q06]),(48,[qGI,qEE,q2I,q8E,q42]),(40,[qD0,qBS,q66,q0C]),(24,[q7j,q6y,q6X,q4l,q9D])])),
(b0B,(0x1000400000000800200000000008000000000000000000408000000800000000000000002000000204000,[(32,[])])),
(b0B,(m1M,[(24,[])])),
(b0B,(m1M,[(24,[])])),
(b0B,(0x1020000000000000200000000408000000000000000000408000000800000000000000002000000204000,[(32,[])])),
(b0B,(0x1000400000000800200000000008000000000000000020408000000800200000000000002000000204000,[(56,[qIl,q00]),(48,[q2I,q8A,q42]),(16,[q65,q3c,qIm,q9f,q1g,qAs]),(32,[q8F,q05,q2C]),(40,[qGJ,q4N,q0G]),(24,[qAu,q7x,qDs,q4l,q9D])])),
(b0B,(m1N,[(32,[q9d]),(24,[q25,q1r,q4l,q9D]),(56,[qIl,q9E,q00,q0H,q2n]),(48,[q9C,q2I,q42,q0F,q2R]),(16,[q65,q3c,q4O,q1N,q2N,q0C]),(40,[qGJ,qIn,q9g,q1p,q1i,q0G])])),
(b0B,(m1N,[(32,[q9e]),(24,[q1q,q1j,q4l,q9D]),(56,[qIl,q9C,q00,q0F,q2R]),(48,[q9E,q2I,q42,q0H,q2n]),(40,[q5o,q3d,q4N,q1F,q2E,q0G]),(16,[qGK,qIm,q9f,q1g,q1b,q0C])])),
(b0B,(0x1020000000000000200000000408000000000000000020408000000800200000000000002000000204000,[(56,[qIl,q00]),(40,[q5o,q3d,qIn,q9g,q1p,qAt]),(48,[qGI,qEE,q2I,q8E,q42]),(32,[q8l,q2D,q07]),(24,[qAv,q7y,qEK,q4l,q9D]),(16,[qGK,qBS,q66,q4O,q0C])])),
(b0H,v00),
(b0H,v00),
(b0H,v00),
(b0H,v00),
(b0S,(0x1000400000000800200000000008000000000000001000008000000800004000000008002000000004080,[(56,[q15,q5M]),(16,[q3m,q1b,q10,q0C]),(24,[q9Z,q3n,q4Q]),(32,[q2U,q2d]),(40,[qHe,q4R,q1z,q5b,qFs,qA2,qBl]),(48,[q7B,q2F,q0D,q0B,q01])])),
(b0S,(0x1020000000000000200000000408000000000000001000008000000800004000000008002000000004080,[(32,[q35,q2x]),(16,[q52,q10]),(56,[q53,q1i,q15,q0G]),(24,[qA0,q3o,qAy,qGP,q4S]),(40,[qHf,q4R,q1z,qEN,q5b,qFt,qIq,qA2,qBl]),(48,[q7B,q2F,q0D,q0B,q01])])),
(b0S,(0x1000400000000800200000000008000000000000001000008000000800200000000008002000000004080,[(24,[qIr,q2R,q4Q]),(16,[q3m,q1b,q0C]),(48,[q2e,q4o,q4N,q0Y]),(32,[qMq,q1t,qEO,q2G,q5c]),(40,[q4R,q2f,q5b,qA2,q0c]),(56,[q8M,q0A,q00,q0E])])),
(b0S,(0x1020000000000000200000000408000000000000001000008000000800200000000008002000000004080,[(48,[q53,q1i,q0G]),(24,[qIr,q2n,q4S]),(16,[q2g,q4p,q4O,q0d]),(32,[qMq,q1t,qEO,q2G,q5r]),(40,[q4R,q3I,q5b,qA2,q0Z]),(56,[q10,q8M,q0A,q00,q0E])])),
(b0T,(0x1000400000000800200000000008000000000000001000400000000000004000000008002000000004080,[(24,[q3n,q4Q]),(32,[q2U,q2d,q7C]),(48,[q7B,qMr,q0D,q0B,q01]),(40,[q4R,q1z,q5b,qD3,q9C,qBl]),(56,[qEP,q4F,q83,qA3]),(16,[qDv,qAz,q1M,q3w,q1N])])),
(b0T,(0x1020000000000000200000000408000000000000001000400000000000004000000008002000000004080,[(32,[q35,q2x,q7D]),(48,[q7B,q9Z,qMr,q0D,q0B,q01]),(40,[q4R,q1z,qEN,q5b,q9E,qD4,qBl]),(56,[qEP,qB0,q83,q1E,q4F,q1F]),(16,[qDv,qIs,q84,q3w,qA4]),(24,[q3o,qAy,qGP,q4S])])),
(b0T,(0x1000400000000800200000000008000000000000001000400000000000204000000008002000000004080,[(48,[qA0,qA5]),(32,[q1t,qGQ,q2G,q8C,qDw,qB1,qB2]),(16,[qAz,q1M,q9Z,q1N]),(40,[q4R,q2f,q5b]),(24,[qIr,q10,q2R,q4Q]),(56,[q03,q83,q1U,q0A,q00,q0E])])),
(b0T,(0x1020000000000000200000000408000000000000001000400000000000204000000008002000000004080,[(16,[qA6,q9Z]),(32,[q1t,qGR,q2G,q8D,qEQ,qB1,qB2]),(48,[qB0,q1E,qA0,q1F]),(40,[q4R,q3I,q5b]),(24,[qIr,q15,q2n,q4S]),(56,[qDv,q03,qIs,q84,q1U,q0A,q00,q0E])])),
(b0U,(0x1000400000000810200000000008100000000000001000008000000800004000000008000000000004080,[(24,[])])),
(b0U,(0x1020000000000010200000000408100000000000001000008000000800004000000008000000000004080,[(24,[])])),
(b0U,(0x1000400000000810200000000008100000000000001000008000000800204000000008002000000004080,[(24,[q5c,q10]),(48,[q2x,q35,q4G,q5s]),(32,[qA4,q84,qB1,qB2]),(16,[q67,q2U,q7e,q2d,q3J]),(56,[q03,q1P,qFu,qLz,q0A,q00]),(40,[qBm,qD5,q2f,q5d,q36,q4T,q0o,q19])])),
(b0U,(0x1020000000000010200000000408100000000000001000008000000800204000000008002000000004080,[(24,[q5r,q15]),(32,[qA3,q83,qB1,qB2]),(16,[q2U,q2d,q4H,q5t]),(48,[q6a,q35,q7k,q2x,q3K]),(56,[q03,q1P,qFu,qLz,q0A,q00]),(40,[qBm,qD5,q3I,q5d,q3S,q4T,q18,q0m])])),
(b0H,v00),
(b0H,v00),
(b0H,v00),
(b0H,v00),
(b0V,(0x1000400000000800200000000008000000000000001000000000000000204000000408002000000004080,[(56,[qEK,qA3]),(40,[q1z,qIt,q2h,q8N,q9C,qD6,qBl]),(16,[qAz,q1N,qDs,q1M]),(32,[q4R,q2U,q5b]),(24,[q0j,qIu,q1g,q4Q]),(48,[q02,q6b,q0B,q0D,q01])])),
(b0V,(0x1020000000000000200000000408000000000000001000000000000000204000000408002000000004080,[(16,[qA4,qDs]),(40,[q1z,qIv,q2h,q8n,q9E,qD6,qBl]),(56,[qB0,q1F,qEK,q1E]),(32,[q4R,q35,qEN,q5b]),(24,[q0q,qIu,qAy,qGP,q1p,q4S]),(48,[qER,q02,qIw,q68,q0B,q0D,q01])])),
(b0V,(0x1000400000000800200000000008000000000000001000000000000000204000000400002000000004080,[(24,[q3p,q4Q]),(40,[q2f,q36,qB3]),(56,[q4U,qMs,q0A,q00,q0E]),(32,[q4R,q1t,q5b,qD7,q8C,qD8,qB2]),(48,[qFv,q1y,q6b,qA5]),(16,[qER,qAz,q68,q1N,q1s,q1M])])),
(b0V,(0x1020000000000000200000000408000000000000001000000000000000204000000400002000000004080,[(24,[q3q,q4S]),(40,[q3I,q3S,qB4]),(56,[q4U,qDs,qMs,q0A,q00,q0E]),(32,[q4R,q1t,q5b,q8D,qD9,qD8,qB2]),(16,[qER,qIw,q68,q1s,qA6]),(48,[qFv,qB0,q6b,q1F,q1y,q1E])])),
(b0W,(0x1000400000000800200000000008000000000000001020000000000000204000000008002000000200080,[(40,[q1z,q2h,q5u]),(16,[q3m,q0F,q1a]),(56,[q8O,q0e,q2y,q4q]),(24,[qIu,q1g,q4Q]),(32,[q4R,q2U,q5b,qA2,q0J]),(48,[q8P,q0B,q0D,q01])])),
(b0W,(0x1020000000000000200000000408000000000000001020000000000000204000000008002000000200080,[(56,[q53,q0H,q1h]),(40,[q1z,q2h,q69]),(16,[q8Q,q0h,q2z,q4r]),(24,[qIu,qAy,qGP,q1p,q4S]),(48,[q0j,q8P,q0B,q0D,q01]),(32,[q4R,q35,qEN,q5b,qIq,qA2,q0I])])),
(b0W,(0x1000400000000800200000000008000000000000001020000000000000204000000000002000000204080,[(48,[q0q,q5e]),(16,[q3m,q0j,q0F,q1a]),(24,[q3p,qDs,q4Q]),(40,[q2f,q36]),(32,[q4R,qHg,q1t,qFw,q5b,qA2,qD8,qB2]),(56,[q4U,q2H,qBn,q0z,q0E,q0A,q00])])),
(b0W,(0x1020000000000000200000000408000000000000001020000000000000204000000000002000000204080,[(40,[q3I,q3S]),(24,[q3q,qEK,q4S]),(16,[q0j,q5N]),(48,[q53,q0q,q0H,q1h]),(32,[q4R,qHh,q1t,qFx,q5b,qA2,qD8,qB2]),(56,[q4U,q2H,qBn,q0z,q0E,q0A,q00])])),
(b0N,(0x1000400000000810200000000008100000000000001000000000000000004000000408000000000004080,[(24,[q68]),(56,[qFx,qHh,qQt,q54,q6A]),(32,[q0j,qA2,q5N]),(48,[q1G,qHi,q0B,q01]),(16,[q7e,q44,qFy,q3J]),(40,[q5d,q2d,q4T,q0r,q17])])),
(b0N,(0x1020000000000010200000000408100000000000001000000000000000004000000408000000000004080,[(24,[q6b]),(16,[qFw,q55,q6B,qHg]),(56,[q7k,q45,qFz,q3K]),(32,[q0q,qIq,qA2,q5e]),(48,[q2U,q1G,qHi,q0B,q01]),(40,[qIx,qGS,q5d,q2x,q4T,q16,q0p])])),
(b0N,(0x1000400000000810200000000008100000000000001000000000000000204000000400002000000004080,[(24,[qA4,qD7,q8C,qDs]),(48,[qHj,q6y,qHk,q35,q0I,q85,q4G,q5s]),(16,[q7e,q44,qHl,qHm,qFy,q2U,q7l,q6x,q3J]),(56,[q7E,q4U,qA7,q4V,q2H,q0f,q0A,q00,q0E]),(40,[q2G,qB1,q2f,q5d,q36,q4T,qMt]),(32,[q8Q,q0h,qA2,q2z,q4r])])),
(b0N,(0x1020000000000010200000000408100000000000001000000000000000204000000400002000000004080,[(24,[qA3,q8D,qD9,qEK]),(16,[qHl,q2U,q0J,q7l,qHm,q6x,q4H,q5t]),(48,[q7k,q45,qHj,qHk,qFz,q35,q6y,q85,q3K]),(56,[q7E,q4U,qA7,q4V,q2H,q0f,q0A,q00,q0E]),(40,[q2G,qB1,q3I,q5d,q3S,q4T,qMt]),(32,[q8O,q0e,qA2,q2y,q4q])])),
(b0O,(0x1000400000000810200000000008100000000000001000400000000000004000000008002000000004080,[(32,[qA6,qD3,q9C,q9Z]),(56,[qM0,q7Z,qEP,qM1,q3I,q0Z,q9H,q54,q6A]),(48,[q7B,qB5,q7F,q4W,q2F,q0g,q0B,q01,q0D]),(16,[qAz,qM2,qHn,q44,q7m,qG0,q2f,q8o,q7Y,q3J]),(40,[qBm,qD5,q2U,q5d,q2d,q4T,qMu]),(24,[q2g,q4p,q4O,q0d,qA2])])),
(b0O,(0x1020000000000010200000000408100000000000001000400000000000004000000008002000000004080,[(32,[qA5,q9E,qD4,qA0]),(16,[qDv,qMv,qMw,q55,q2f,q0c,q8o,q7Y,q6B]),(48,[q7B,qB5,q7F,q4W,q2F,q0g,q0B,q01,q0D]),(56,[qB0,qM3,qHo,q45,q86,qM0,qM1,qG1,q3I,q7Z,q9H,q3K]),(40,[qBm,qD5,qIx,qGS,q35,q5d,q2x,q4T,qMu]),(24,[q2e,q4o,q4N,q0Y,qIq,qA2])])),
(b0O,(0x1000400000000810200000000008100000000000001000400000000000204000000000002000000004000,[(32,[q84]),(48,[qFt,qHf,qQu,q4G,q5s]),(24,[q52,q10,qA2]),(56,[q03,q1H,qHp,q0A,q00]),(16,[qAz,qM2,qHn,q44,q7m,qG0,q3J]),(40,[qBm,qD5,q2G,q1t,q5d,q36,q4T,q0o,q19])])),
(b0O,(0x1020000000000010200000000408100000000000001000400000000000204000000000002000000004000,[(32,[q83]),(16,[qFs,qHe,q4H,q5t]),(24,[q5M,q15,qA2]),(56,[q03,q2f,q1H,qHp,q0A,q00]),(48,[qB0,qM3,qHo,q45,q86,qG1,q3K]),(40,[qBm,qD5,q2G,q1t,q5d,q3S,q4T,q18,q0m])])),
(b0H,v00),
(0x7df9edfbf7effe7a72fdfbf7fedcf87efdfbf7efdffd7ff3dbf7effe7b7ee5fbf7fefd39f0fdfbff4e7c3f,(0x1000000000000010200000000008100000000000001000408000000800004000000008000000000004080,[(24,[])])),
(b0N,(0x1000000000000010200000000008100000000000001020000000000000004000000408000000000200080,[(56,[qB0]),(16,[qAz]),(32,[q0j,q8P]),(24,[qIw,q6b,q68]),(40,[qEN,q4R,q5b,q2U,q1G,qHi]),(48,[qQv,qQw,qQx,q2h,qQy,q1z,q1Y,qQz,qHq])])),
(b0O,(0x1000000000000010200000000008100000000000001000408000000800200000000000002000000004000,[(56,[qB0]),(16,[qAz]),(24,[q10,q8M]),(32,[qIs,q83,q84]),(40,[qMx,q2G,qM4,q1t,q1P,qFu,qLz]),(48,[qG2,qG3,qEN,q4R,q5b,q2f,q1H,qHp])])),
(0x7df9edfbf7effe7a72fdfbf7fedcf87efdfbf7efdffdf9efd3f7efdffbf4e5fbf7ff1fb9f0fdfbff6e7c3f,(0x1000000000000010200000000008100000000000001020000000000000204000000400002000000204000,[(32,[])])),
(0x7df9e9fbf7effe7b72fdfbf7fe9cf87efdfbf7efdffdf9efd3f7effe7bf4e5fbf7fefd397efdfbff4e5ff8,(0x1000000000000010200000000008100000000000001020000000000810000000000000100000000000001,[(56,[])])),
(0x7df9e9fbf7effe7a72fdfbf7fe9cf87efdfbf7efdffdf9efd3f7effe3ff4e5fbf7effdb9f0fdfbff7ebc3f,v00),
(0x7df9e9fbf7effe7a72fdfbf7fe9cf87efdfbf7efdfbffbf3dbf7effe7b7ee5fbf7fefd39f0fdfbff4e7c3f,v00),
(0x7df9e9fbf7effe7a72fdfbf7fe9cf87efdfbf7efdffdf8ffdbf7effe3ff7e9fbf7fefd39f0fdfbff4e7c3f,v00),
(0x7df9e9fbf7effe7a72fdfbf7fe9cf87efdfbf7efdfbff9efd3f7effefbf4e5fbf7ff1fb9f0fdfbff6e7c3f,v00),
(b0X,v00),
(b0X,v00),
(b0X,v00),
(b0X,v00),
(b0I,(0x1000400000000800200000000008000000000000000020008000000800004000000400002000000004080,[(24,[q0K,q1M]),(16,[q1b,q10,q1v]),(56,[q5a,q26,q43,q15,q0G]),(32,[q1n,qHr,q8p,q9f,qCP]),(48,[q2V,qBT,q4X,q0D,qIy,q01]),(40,[q37,q0O,q9j,q2q,q6C,q8R,q8F,q6l])])),
(b0I,(0x1020000000000000200000000408000000000000000020008000000800004000000400002000000004080,[(24,[q0K,q1E]),(16,[q3v,q5L,q10,q1v,q0C]),(56,[q5a,q43,q1i,q26,q15]),(32,[qMy,q1n,qHs,q9g,q8p,qCP]),(48,[q2V,qBT,q4X,q0D,qIy,q01]),(40,[q37,q0O,qA8,q2q,q6c,q8l,q8q,q7G,q6l])])),
(b0I,(0x1000400000000800200000000008000000000000000020408000000800000000000000002000000004080,[(16,[q1b]),(48,[q9k,q4o]),(24,[q0K,q1N]),(56,[q38,qDA,q00,q0E]),(40,[q37,q0O,q2q,q6l,qCL]),(32,[q1n,qA9,q8p,q20,qAh,qCP])])),
(b0I,(0x1020000000000000200000000408000000000000000020408000000800000000000000002000000004080,[(48,[q1i]),(16,[q9l,q4p]),(24,[q0K,q1F]),(56,[q38,qDA,q00,q0E]),(40,[q37,q0O,q2q,q7G,q6l,qCM]),(32,[qMy,q1n,qAA,q8p,qAi,q1w,qCP])])),
(b0I,(0x1000400000000800200000000008000000000000000020000000000800004000000400002000000200080,[(16,[q1a]),(56,[qB6,q4q]),(24,[q0L,q1M]),(48,[q2W,qDB,q0D,q01]),(32,[q39,q0P,q2X,q6D,q7i]),(40,[q1f,q9j,q8r,qCQ,q27,qBo])])),
(b0I,(0x1020000000000000200000000408000000000000000020000000000800004000000400002000000200080,[(56,[q1h]),(16,[qB7,q4r]),(24,[q0L,q1E]),(48,[q2W,qDB,q0D,q01]),(32,[q39,q0P,q2X,q4I,q6D,q7j]),(40,[qMz,q1f,qA8,q8r,qBp,q21,qCQ])])),
(b0I,(0x1000400000000800200000000008000000000000000020400000000800004000000000002000000204080,[(24,[q0L,q1N]),(48,[q3H,q1x,q1r,q0q,q0H]),(16,[q1j,q2p,q1a,q0j,q1o]),(40,[q1f,qHt,q9Y,q8r,qCQ]),(56,[q2Y,qBn,qBU,q0E,qIz,q00]),(32,[q39,q0P,q2X,qA9,q6E,q8S,q8B,q6D])]))
]
def cert3100 : List Nat := [0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x10f730001d7c800019629056a,0x10f730001d7c800019629056a,0x10f730001d7c800019629056a,0x10f730001d7c800019629056a,0x141d7000125a804df,0x17067000104e720f8,0x1b707000125a804df,0x1211f000104f06767,0x1b707000125a804df,0x1211f000104f06767,0x141d7000125a804df,0x17067000104e720f8,0x141d70001b6f8962f,0x141d70001b6f8962f,0x10fdd00014678000104d907cc,0x1211f000104f06767,0x1d6a0000104de00014679bc2c,0x1706e0001b66196f5,0x19f5e0001e0f9706e,0x1dc790001676eb716,0x1a0a0000104de00014679bb0c,0x1e0ee000104de4679,0x1e0ee000104de4679,0x1dc870001676004f7,0x1dc870001676004f7,0x10f730001d7c800019629056a,0x10f730001d7c800019629056a,0x10f730001d7c800019629056a,0x10f730001d7c800019629056a,0x162bf0001bba89adf,0x1464f0001964f04f0,0x19ae7000141e062b7,0x16bbe0001d7ceb6f9,0x1d7d70001674804df,0x14ae000016bb704e7,0x1b71f000125c004f7,0x1b8b9000123ed9636,0x145e00001963723ec,0x1e106000104f625c1,0x19ae7000141e02117,0x1e106000104f625c1,0x12107000104d8467f,0x10b45000125a8000104d90604,0x10a2000010e8b62cf,0x1bc2d00014678000125a9b41c,0x10a2000010e8b62cf,0x1096700012578464f,0x10a2000010e8b62cf,0x1096700012578464f,0x10a2000010e8b62cf,0x12107000104d8467f,0x1b9d8000104e723ec,0x1b9d8000104e723ec,0x12a670001bba89adf,0x12a670001bba89adf,0x12a670001bba89adf,0x12a670001bba89adf,0x1226c000161709637,0x1b6600001211f9514,0x12107000104d8467f,0x10997000141c820ff,0x10997000141c820ff,0x104d900019636671e,0x14f86000104f66761,0x162ce00010f320619,0x1469f000111bcb378,0x10997000141c820ff,0x10997000141c820ff,0x1061800010f3362cf,0x14f9f0001bcbc0cf8,0x10997000141c820ff,0x10997000141c820ff,0x1706e0001b8b9241d,0x1946d000104e65211,0x12107000104d8467f,0x12107000104d8467f,0x141d70001b6f8962f,0x141d70001b6f8962f,0x10997000141c820ff,0x10997000141c820ff,0x170560001bb7edc49,0x19ae7000125c04697,0x1061800010f3362cf,0x19ae7000125c04697,0x10997000141c820ff,0x10997000141c820ff,0x19ae7000125c004f7,0x19ae7000125c04697,0x19ae7000125c004f7,0x19ae7000125c04697,0x10997000141c820ff,0x10997000141c820ff,0x10f50000196372074,0x10f50000196372074,0x10f50000196372074,0x10f50000196372074,0x10f730001d7c800019629056a,0x1b71000019641000104d825a9,0x1d7c8000196290001056a0ecb,0x1d7c8000196290001056a0ecb,0x1d7c800019629000104d84679,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989,0x1425a000150550989]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3100 : verify sample3100 cert3100 = true := by decide +kernel
def sample3101 : List Batch := [
(b0I,(0x1020000000000000200000000408000000000000000020400000000800004000000000002000000204080,[(24,[q0L,q1F]),(16,[q1j,q0j,q2p,q1o,q0F]),(48,[q3H,q1r,q1h,q1x,q0q]),(40,[qMz,q1f,qHu,q9c,q8r,qCQ]),(56,[q2Y,qBn,qBU,q0E,qIz,q00]),(32,[q39,q0P,q2X,qAA,q6d,q8k,q8s,q4I,q6D])])),
(b0Y,(0x1000400000000810200000000008100000000000000020008000000800004000000400100000000004080,[(24,[q8p,q9f,qCP]),(16,[q2d,q5O,q3J]),(40,[q4W,q0g,q0O,q4V,q0f,qAB]),(32,[q6D,q7i,q0e,q0F]),(56,[qAA,q6d,q8k,q8s,q6A]),(48,[q6m,qDC,q1G,qDD,qIy,q0D,q01])])),
(b0Y,(0x1020000000000010200000000408100000000000000020008000000800004000000400100000000004080,[(24,[q9g,q8p,qCP]),(56,[qAA,q2x,q5P,q3K]),(40,[q4W,q0g,q0O,q4V,qAC,q0f]),(32,[q4I,q6D,q7j,qN0,qES,q0h,q0H]),(16,[qA9,q6B,q8S,q6E,q8B]),(48,[q6m,qDC,q1G,qDD,qIy,q0D,q01])])),
(b0Y,(0x1000400000000810200000000008100000000000000020408000000800004000000000102000000004080,[(48,[qHs,q5s]),(16,[q2d,q5O,q3J]),(24,[q8p,q20,qAh,qCP]),(32,[qB7,q4r,q6D,q0e]),(40,[q4V,q0f,q4W,q0O,qAD,q0g]),(56,[q2F,qCR,q1Q,q7E,q08,qN1,q00,q0E])])),
(b0Y,(0x1020000000000010200000000408100000000000000020408000000800004000000000102000000004080,[(16,[qHr,q5t]),(48,[q2x,q5P,q3K]),(24,[q8p,qAi,q1w,qCP]),(32,[qB6,q4q,q4I,q6D,qN0,qES,q0h]),(40,[q4V,q0f,q4W,q0O,qAE,q0g]),(56,[qA9,q2F,qCR,q1Q,q7E,q08,qN1,q00,q0E])])),
(b0Z,v00),
(b0Z,v00),
(b0Z,v00),
(b0Z,v00),
(b0a,(0x1000400000000810200000000008100000000000000020000000000800004000000400102000000204080,[(56,[qHu,q6A]),(16,[q36,q4s,q3J]),(32,[q8r,qCQ,q27,qBo]),(24,[q9l,q4p,q6l,q0Y]),(40,[q4W,q0g,q0P,q4V,q0f,qAB]),(48,[q2W,q2H,qET,q1R,q7F,q09,qN2,q01,q0D])])),
(b0a,(0x1020000000000010200000000408100000000000000020000000000800004000000400102000000204080,[(16,[qHt,q6B]),(56,[q3S,q4t,q3K]),(32,[q8r,qBp,q21,qCQ]),(24,[q9k,q4o,q7G,q6l,qN3,qG4,q0d]),(40,[q4W,q0g,q0P,q4V,qAC,q0f]),(48,[q2W,q9j,q2H,qET,q1R,q7F,q09,qN2,q01,q0D])])),
(b0a,(0x1000400000000810200000000008100000000000000020400000000800004000000000102000000204000,[(32,[q9Y,q8r,qCQ]),(16,[q9j,q36,q4s,q3J]),(40,[q4V,q0f,q0P,q4W,qAD,q0g]),(24,[q6l,qCL,q0Y,q0C]),(48,[qA8,q6c,q8l,q8q,q5s]),(56,[q7n,qDE,q1H,qDF,qIz,q00,q0E])])),
(b0a,(0x1020000000000010200000000408100000000000000020400000000800004000000000102000000204000,[(32,[q9c,q8r,qCQ]),(48,[qA8,q3S,q4t,q3K]),(40,[q4V,q0f,q0P,q4W,qAE,q0g]),(24,[q7G,q6l,qCM,qN3,qG4,q0d,q0G]),(16,[q9j,q8R,q6C,q8F,q5t]),(56,[q7n,qDE,q1H,qDF,qIz,q00,q0E])])),
(0x7cf7e9fbf7effdfa72fdfbf7fe9cf87efdfbf7efdfbffaffdbf7effebff4e5fbf7ff3d39f0fdfbff6e7c3f,(0x1000000000000010200000000008100000000000000020008000000800004000000400100000000200080,[(56,[])])),
(0x7cf7e9fbf7effdfa72fdfbf7fe9cf87efdfbf7efdfbffbefd3f7effebff4e5fbf7ff3db9f0fdfbff7ebc3f,(0x1000000000000000200000000008000000000000000020000000000800004000000400002000000200080,[(40,[])])),
(0x7cf7e9fbf7effdfa72fdfbf7fe9cf87efdfbf7efdfbffbf3dbf7effebff7e9fbf7fefd39f0fdfbff4e7c3f,(0x1000000000000000200000000008000000000000000020408000000800000000000000002000000004080,[(40,[])])),
(0x7cf7e9fbf7effdfa72fdfbf7fe9cf87efdfbf7efdfbffbf3dbf7effebff4e5fbf7effd39f0fdfbff6e7c3f,(0x1000000000000010200000000008100000000000000020408000000800000000000000102000000204000,[(56,[])])),
(b0b,(0x400000000810000000000408000000000000000020408000000000004000000400000000000204080,[(48,[])])),
(b0b,(0x20400000000010200000000400000000000000000020408000000000004000000400000000000204080,[(48,[])])),
(b0b,(0x400000000810000000000408000000000000000020008000000010004000000400100000000200080,[(48,[])])),
(b0b,(0x20400000000010200000000400000000000000000020008000000010004000000400100000000200080,[(48,[])])),
(b0c,(0x400000000810000000000408000000000000000000408000000800004000000400002000000204000,[(48,[])])),
(b0c,(0x20400000000010200000000400000000000000000000408000000800004000000400002000000204000,[(48,[])])),
(b0c,(0x400000000810000000000408000000000000000000408000000810000000000000102000000204000,[(48,[])])),
(b0c,(0x20400000000010200000000400000000000000000000408000000810000000000000102000000204000,[(48,[])]))
]
def cert3101 : List Nat := [0x122320001301504f1,0x122320001301504f1,0x122320001301504f1,0x122320001301504f1]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3101 : verify sample3101 cert3101 = true := by decide +kernel
def sample3102 : List Batch := [
(b0d,(0x1000400000000800200000000008000000000000001000000000000800004000000008002000000004080,[(32,[q1X,q0N]),(16,[q7t,q0C]),(56,[q8c,q2k,q9K]),(24,[q1I,q4Q]),(40,[q1z,qBa,qM6,qCS]),(48,[qCP,q0D,q0B])])),
(b0d,(0x1020000000000000200000000408000000000000001000000000000800004000000008002000000004080,[(56,[q8c,q0G]),(32,[q0M,q1Z]),(16,[q7t,q2l,q9L]),(48,[qCP,q0D,q0B]),(40,[q1z,qBa,qM6,qCT]),(24,[q1B,qAy,qGP,q4S])])),
(b0d,(0x1000400000000800200000000008000000000000001000000000000800204000000008002000000004080,[(16,[q4I,q0C]),(48,[q5Q,q3s,q8w]),(32,[qAq,q9j,qB1,qJN]),(24,[q6F,q1J,q4Q]),(40,[qBD,qD7,q8C]),(56,[q0O,q6H,q8p,qJO,q7I,q0A,q00,q0E])])),
(b0d,(0x1020000000000000200000000408000000000000001000000000000800204000000008002000000004080,[(48,[q5Q,q0G]),(16,[q4I,q3r,q8x]),(32,[qAq,qA8,qB1,qJN]),(24,[q6G,q1C,q4S]),(40,[qBE,q8D,qD9]),(56,[q0O,q6H,q7t,q8p,qJO,q7I,q0A,q00,q0E])])),
(b0e,(0x1000400000000800200000000008000000000000001020000000000000204000000008002000000004080,[(16,[q7G,q0F]),(56,[q8d,q6G,qAR]),(40,[qBa,qA9,qD6,qJP]),(24,[q1I,q3r,q4Q]),(32,[qBF,qD3,q9C]),(48,[q0P,q6I,q8r,q0B,q0D,q01])])),
(b0e,(0x1020000000000000200000000408000000000000001020000000000000204000000008002000000004080,[(56,[q8d,q0H]),(16,[q7G,q6F,qAS]),(40,[qBa,qAA,qD6,qJP]),(24,[q1B,q3s,qAy,qGP,q4S]),(32,[qBG,q9E,qD4]),(48,[q0P,q6I,q9x,q8r,q0B,q0D,q01])])),
(b0e,(0x1000400000000800200000000008000000000000001020000000000000204000000000002000000004080,[(40,[q1c,q0Q]),(16,[q9x,q0F]),(48,[qAr,q7P,q2P]),(24,[q1J,q4Q]),(56,[qCQ,q0A,q0E]),(32,[qM7,qEV,qAq,q1t,qNX,qM8,qAk])])),
(b0e,(0x1020000000000000200000000408000000000000001020000000000000204000000000002000000004080,[(48,[qAr,q0H]),(40,[q0R,q1e]),(16,[q9x,q7Q,q2Q]),(24,[q1C,q4S]),(56,[qCQ,q0A,q0E]),(32,[qM7,qEV,qAq,q1t,qNX,qM8,qAj])])),
(b0f,(0x1000400000000810200000000008100000000000001020000000000000204000000008002000000000080,[(56,[qA8,q6f,q2k,qNY,qDR]),(40,[q5d,q4T]),(32,[qD3,q9C]),(24,[q1X,q0N]),(16,[qEU,q2l,qAB,q3J]),(48,[q5T,q1G,qM9,q8P,q0D,q0B])])),
(b0f,(0x1020000000000010200000000408100000000000001020000000000000204000000008002000000000080,[(16,[q6q,qNZ,q2l,q9j,qDS]),(32,[q9E,qD4]),(24,[q0M,q1Z]),(40,[qGS,q5d,q4T]),(56,[qEW,q6f,q2k,qAC,q3K]),(48,[q5T,q1G,qM9,q8P,q0D,q0B])])),
(b0f,(0x1000400000000810200000000008100000000000001020000000000000204000000008002000000004080,[(40,[q10,q5d,q4T]),(32,[qAk,qAS]),(16,[qEU,qAB,q3J]),(24,[q7t,q9L,qB1,qJN]),(48,[qBG,q0q,q2P,qDT]),(56,[q2k,q2H,q0z,qG7,q0O,q9p,q6H,q0E,q0A,q00])])),
(b0f,(0x1020000000000010200000000408100000000000001020000000000000204000000008002000000004080,[(40,[q15,q5d,q4T]),(32,[qAj,qAR]),(48,[qEW,qAC,q3K]),(24,[q8c,q9K,qB1,qJN]),(16,[q0j,qBF,q2Q,qDU]),(56,[qNZ,q2l,q2H,q0z,qG7,q0O,q9p,q6H,q0E,q0A,q00])])),
(b0g,(0x1000400000000810200000000008100000000000001000000000000800204000000008002000000004080,[(40,[q0j,q5d,q4T]),(24,[qCS,q8x]),(16,[qAD,q3J]),(32,[q7Q,q9x,qD6,qJP]),(56,[qBE,q15,q2k,qDR]),(48,[q2P,q2F,q11,qCW,q0P,q9m,q6I,q0D,q0B,q01])])),
(b0g,(0x1020000000000010200000000408100000000000001000000000000800204000000008002000000004080,[(56,[qAE,q3K]),(24,[qCT,q8w]),(40,[q0q,qGS,q5d,q4T]),(32,[q7P,qAr,qD6,qJP]),(16,[q10,qBD,q2l,qDS]),(48,[qNa,q2Q,q2F,q11,qCW,q0P,q9m,q6I,q0D,q0B,q01])])),
(b0g,(0x1000400000000810200000000008100000000000001000000000000800200000000008002000000004080,[(48,[qAA,q5U,q2P,qNb,qDT]),(32,[q1c,q0Q]),(24,[qD7,q8C]),(40,[qAq,q5d,q4T]),(16,[q5j,q2Q,qAD,q3J]),(56,[qCR,q5V,q1H,qMA,q8M,q0A,q0E])])),
(b0g,(0x1020000000000010200000000408100000000000001000000000000800200000000008002000000004080,[(16,[qNa,q5j,q2Q,qA9,qDU]),(32,[q0R,q1e]),(24,[q8D,qD9]),(40,[qAq,q5d,q4T]),(48,[q5U,q2P,qAE,q3K]),(56,[qCR,q5V,q1H,qMA,q8M,q0A,q0E])])),
(b0h,v00),
(b0h,v00),
(b0h,v00),
(b0h,v00),
(b0i,(0x1000000000000010200000000008100000000000001020000000000800004000000008002000000000080,[(56,[q2k]),(24,[qCP]),(16,[q2l]),(32,[q9x,q8r]),(40,[q5T,q1G,qM9,q8P]),(48,[q2F,qBa,qCW,q1z,q9m,qM6])])),
(b0C,(0x1000400000000800200000000008000000000000000020008000000810000000000408002000000200080,[(56,[qNc]),(40,[q01,q8w,qEm]),(48,[q03,qDV,q2I,q7R]),(32,[q6E,q8P,q04,q29]),(24,[qDW,qCS,q0C,q1g]),(16,[qAD,qBD,qDX,q3J,q8e,qEn])])),
(b0C,(m1Z,[(56,[qNc,qMB,qDY,qDT,q5n]),(24,[q10,q1v]),(40,[qBb,q01,qEm]),(32,[q0M,q1Z,q8P]),(48,[q03,qC3,qDV,q2I,q7R]),(16,[qNd,qBD,q6B,q8y,q9d,qCX,q4v,qDz])])),
(b0C,(m1Z,[(48,[q03,qBb,qDV,q2I,q7R]),(24,[q26,q15]),(40,[qC3,q01,qEm]),(32,[q8P,q1X,q0N]),(16,[qNe,qNf,qDX,qDU,q64]),(56,[qNg,qBE,q6A,q8z,q9e,qCY,q5A,qE0])])),
(b0C,(0x1020000000000000200000000408000000000000000020008000000810000000000408002000000200080,[(16,[qNe]),(32,[q6d,q8P,q2B,q06]),(48,[q03,qGi,qDV,q2I,q3T,q3m,q7R]),(24,[qDZ,qCT,q0G,q1p]),(40,[qRN,q7M,q01,qEm,q8x]),(56,[qAE,qBE,qMB,qDY,q3K,q8f,qEo])])),
(b0C,(0x1000400000000800200000000008000000000000000020008000000010004000000400002000000200080,[(40,[q01,q8w,qEm]),(32,[q0W,q3M]),(16,[qBb,qAD,qBD,q3J,q8e,qEn]),(24,[q1I,q2M]),(56,[q0O,qC4,q6H]),(48,[qMC,q53,q4Y])])),
(b0C,(m1a,[(24,[q0F]),(40,[qDX,q01,qEm]),(32,[q6C,q0M,q1Z]),(56,[q0O,qC4,q6H,qDY]),(48,[qC3,qMC,q4G,q5B,q53,q4Y]),(16,[qNd,qGi,qBD,q6B,q8y,q9d,qCX,q4v,qDz,q3T,q3m])])),
(b0C,(m1a,[(24,[q0H]),(40,[qDY,q01,qEm]),(32,[q6c,q1X,q0N]),(56,[q0O,qC4,q6H,qDX]),(16,[qBb,qGi,q4H,q4w,q3T,q3m]),(48,[qNg,qMC,qBE,q6A,q8z,q9e,qCY,q5A,qE0,q53,q4Y])])),
(b0C,(0x1020000000000000200000000408000000000000000020008000000010004000000400002000000200080,[(40,[q01,qEm,q8x]),(32,[q3O,q0a]),(48,[qC3,qAE,qBE,q3K,q8f,qEo]),(24,[q1B,q2A]),(56,[q0O,qC4,q6H]),(16,[qGi,q3T,q3m])])),
(b0C,(m1b,[(56,[])])),
(b0C,(m1c,[(56,[qBE]),(32,[q6C,q8P]),(24,[q26,q15,q0F]),(40,[qC3,q4G,q5B,q8w]),(48,[q03,qDV,qBD,q2I,q7R]),(16,[qNf,qDX,qDU,q0d,qDa,q64,q8x])])),
(b0C,(m1c,[(56,[qBD]),(32,[q6c,q8P]),(24,[q10,q1v,q0H]),(16,[qBb,q4H,q4w,q8x]),(48,[q03,qDV,qBE,q2I,q7R]),(40,[qMB,qDY,qDT,q0Y,qDb,q5n,q8w])])),
(b0C,(m1d,[(56,[])])),
(b0D,(m1e,[(40,[])])),
(b0D,(m1f,[(40,[qBF]),(32,[q6d,q8M]),(24,[q0j,q1o,q0G]),(16,[qCZ,q55,q4v,qAS]),(56,[qNh,qDY,qDR,q5o,qAR]),(48,[q02,qDc,qBG,q2I,q7R])])),
(b0D,(m1f,[(40,[qBG]),(32,[q6E,q8M]),(24,[q1x,q0q,q0C]),(56,[qCa,q54,qE1,q5A,qAR]),(48,[q02,qDc,qBF,q2I,q7R]),(16,[qNi,qDX,qDS,q65,qAS])])),
(b0D,(m1g,[(40,[])])),
(b0D,(0x1000400000000800200000000008000000000000000000408000000810000000000000002000000204080,[(56,[q00,qAR,qEp]),(32,[q0X,q3L]),(16,[qAB,qJQ,qBF,q3J,q8e,qEn]),(24,[q1J,q2N]),(48,[qMD,q53,q4Y]),(40,[q4e,q2u,qBH,q0P,qJR,q6I])]))
]
def cert3102 : List Nat := [0x172e0000141d70b44,0x172e0000141d70b44,0x16bff000121902f73,0x1dee1000164fd469e,0x16bfe0001098941d6,0x16bfe0001098941d6,0x1976200019c130001467804d9,0x1976200019c130001467804d9,0x1976200019c130001467804d9,0x1976200019c130001467804d9]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3102 : verify sample3102 cert3102 = true := by decide +kernel
def sample3103 : List Batch := [
(b0D,(m1h,[(24,[q0G]),(56,[qDY,q00,qEp]),(32,[q6d,q1c,q0Q]),(16,[qCZ,qI4,q55,q4v,q3T,q3m]),(40,[q4e,q2u,qBH,q0P,qJR,q6I,qDX]),(48,[qMD,qJS,qBG,q90,q5s,q5B,q9a,qE2,qCb,q53,q4Y])])),
(b0D,(m1h,[(24,[q0C]),(56,[qDX,q00,qEp]),(32,[q6E,q0R,q1e]),(48,[qCa,qMD,q54,q5A,q53,q4Y]),(40,[q4e,q2u,qBH,q0P,qJR,q6I,qDY]),(16,[qJQ,qBF,q91,q5t,q4w,q9b,qE3,qCc,q3T,q3m])])),
(b0D,(0x1020000000000000200000000408000000000000000000408000000810000000000000002000000204080,[(32,[q3N,q0b]),(24,[q1C,q2E]),(16,[qI4,q3T,q3m]),(56,[qRO,q7N,q00,qEp,qAS]),(48,[qAC,qJS,qBG,q3K,q8f,qEo]),(40,[q4e,q2u,qBH,q0P,qJR,q6I])])),
(b0D,(0x1000400000000800200000000008000000000000000020408000000810200000000000002000000200080,[(56,[q00,qAR,qEp]),(40,[qNj,qNk]),(16,[qAB,qJQ,qBF,qDX,q3J,q8e,qEn]),(48,[q02,qDc,q2I,q7R]),(32,[q6C,q8M,q05,q2C]),(24,[qDd,qAk,q0F,q2R])])),
(b0D,(m1i,[(48,[q02,qCZ,qDc,q2I,q7R]),(24,[q1x,q0q]),(56,[qCa,q00,qEp]),(32,[q1c,q0Q,q8M]),(16,[qNl,qNm,qNi,qDX,qDS,q65]),(40,[qJS,qBG,q90,q5s,q5B,q9a,qE2,qCb])])),
(b0D,(m1i,[(48,[q02,qCa,qDc,q2I,q7R]),(24,[q0j,q1o]),(56,[qCZ,q00,qEp]),(32,[q0R,q1e,q8M]),(40,[qNj,qNk,qNh,qDY,qDR,q5o]),(16,[qJQ,qBF,q91,q5t,q4w,q9b,qE3,qCc])])),
(b0D,(0x1020000000000000200000000408000000000000000020408000000810200000000000002000000200080,[(56,[q00,qEp,qAS]),(16,[qNl,qNm]),(40,[qAC,qJS,qBG,qDY,q3K,q8f,qEo]),(32,[q6c,q8M,q2D,q07]),(24,[qDe,qAj,q0H,q2n]),(48,[q02,qI4,qDc,q3T,q3m,q2I,q7R])])),
(b0j,(0x1000400000000800200000000008000000000000000000408000000800004000000408000000000200080,[(40,[q77,qJT]),(16,[qAB,q1N]),(24,[q4k,q3B,q0C]),(56,[qCa,q3j,q2A]),(48,[qNn,qAG,q0B,q01]),(32,[q02,qDc,qBF,q7R])])),
(b0j,(0x1020000000000000200000000408000000000000000000408000000800004000000408000000000200080,[(40,[q78,qJT]),(48,[qNn,qAG,q0B,q01]),(56,[qCa,qAC,q1F]),(24,[q4k,qJU,qME,q3P,q0G]),(16,[qCZ,q3t,q2M]),(32,[q02,qI4,qDc,qBG,q3T,q3m,q7R])])),
(b0j,(0x1000400000000800200000000008000000000000000020408000000000004000000408100000000200080,[(40,[q0r,q17,qJT]),(32,[q02,qDc,q4v,q7R]),(48,[qRP,q9q]),(16,[qAB,q1N]),(56,[qNo,qNp,qHi,q7L,qAF]),(24,[q3B,qDd,q4k,q0F,qGj])])),
(b0j,(0x1020000000000000200000000408000000000000000020408000000000004000000408100000000200080,[(40,[q16,q0p,qJT]),(48,[qAC,q1F]),(16,[qRQ,q9r]),(32,[q02,qI4,qDc,q5A,q3T,q3m,q7R]),(56,[qCZ,qNo,qNp,qHi,q7L,qAF]),(24,[qJU,qME,q3P,qDe,q4k,q0H,qGk])])),
(b0i,(0x1000000000000010200000000008100000000000001020000000000800200000000000002000000004080,[(32,[qCQ]),(16,[q2Q]),(24,[q7t,q8p]),(56,[q5U,q2m,q2P]),(48,[qCR,q5V,q1H,qMA,q8M]),(40,[qM7,qAq,q2H,qG7,q1t,q9p,qM8])])),
(b0k,(0x1000400000000800200000000008000000000000000000408000000800200000000400102000000204000,[(32,[qJV,q0o,q19]),(40,[q03,qDV,q4w,q7R]),(16,[qAD,q1M]),(56,[qRR,q5C,q9n]),(48,[qNq,qHp,q7L,qAG]),(24,[q3Q,q4l,qDW,q0C,qGj])])),
(b0k,(0x1020000000000000200000000408000000000000000000408000000800200000000400102000000204000,[(32,[q18,q0m,qJV]),(56,[qAE,q1E]),(16,[qRS,q9o]),(40,[q03,qGi,qDV,q5B,q3T,q3m,q7R]),(48,[qBb,qNq,qHp,q7L,qAG]),(24,[qJW,qMF,q3X,qDZ,q4l,q0G,qGk])])),
(b0k,(0x1000400000000800200000000008000000000000000020408000000000200000000400002000000204000,[(32,[q7x,qJV]),(24,[q4l,q3Q,q0F]),(16,[qBb,qAD,q1M]),(48,[qC3,q40,q2E]),(56,[qNr,q0A,q00,qAF]),(40,[q03,qDV,qBD,q7R])])),
(b0k,(0x1020000000000000200000000408000000000000000020408000000000200000000400002000000204000,[(32,[q7y,qJV]),(56,[qNr,q0A,q00,qAF]),(48,[qC3,qAE,q1E]),(24,[qJW,qMF,q4l,q3X,q0H]),(16,[qBb,q4B,q2N]),(40,[q03,qGi,qDV,qBE,q3T,q3m,q7R])])),
(b0l,v00),
(b0l,v00),
(b0l,v00),
(b0l,v00),
(b0u,v00),
(b0u,v00),
(0x7df8e9fbf7effe7bf2fdfbf7eebcf87efdfbf7efdfbffbf1d3f7effefc75e5fbf7ff3df9f0fdfbf75e7c3f,v00),
(b0E,v00),
(b0E,v00),
(b0E,v00),
(b0E,v00),
(b0E,v00),
(b0E,v00),
(b0E,v00),
(b0E,v00),
(b0E,v00),
(b0E,v00),
(b0E,v00),
(b0E,v00),
(b0v,v00),
(b0v,v00),
(b0F,v00),
(b0F,v00),
(b0F,v00),
(b0F,v00),
(b0F,v00),
(b0F,v00),
(b0F,v00),
(b0F,v00),
(b0F,v00),
(b0F,v00),
(b0F,v00),
(b0F,v00),
(b0G,v00),
(b0G,v00),
(b0G,v00),
(b0G,v00),
(b0G,v00),
(b0G,v00),
(b0G,v00),
(b0G,v00),
(b0G,v00),
(b0G,v00),
(b0G,v00),
(b0G,v00)
]
def cert3103 : List Nat := [0x10a1a0001055541c9,0x10a1a0001055541c9,0x10a1a0001055541c9,0x10a1a0001055541c9,0x16298000126242aeb,0x16298000126242aeb,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x141c8000105540a1b,0x1b78a0001c0eb00014b280989,0x1b78a0001c0eb00014b280989,0x1d7c8000196290001056a0ecb,0x1d7c8000196290001056a0ecb,0x1d7c8000196290001056a0ecb,0x1d7c8000196290001056a0ecb,0x1d7c8000196290001056a0ecb,0x1d7c8000196290001056a0ecb,0x1d7c8000196290001056a0ecb,0x1d7c8000196290001056a0ecb,0x1d7c8000196290001056a0ecb,0x1d7c8000196290001056a0ecb,0x1d7c8000196290001056a0ecb,0x1d7c8000196290001056a0ecb,0x1a01b00014678000104d99762,0x1a01b00014678000104d99762,0x1a01b00014678000104d99762,0x1a01b00014678000104d99762,0x1a01b00014678000104d99762,0x1a01b00014678000104d99762,0x1a01b00014678000104d99762,0x1a01b00014678000104d99762,0x1a01b00014678000104d99762,0x1a01b00014678000104d99762,0x1a01b00014678000104d99762,0x1a01b00014678000104d99762]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3103 : verify sample3103 cert3103 = true := by decide +kernel
end DiffWalk.Pruned
namespace DiffWalk.Cat
def codes3100 : List Nat := [0x7445aa22306e105848693b841588894ee1056118ca51e161ac0294785a888c1,0x7445aa22306e105848693b841588894ee1056118ca7445a1ac0294785a888c1,0x7445a1ac02ae105848693b841588894ee1056118ca51e161ac0294785a888c1,0x7445a1ac02ae105848693b841588894ee1056118ca51e161ac029d116a888c1,0x944398ad206e105622253b8416141b28c985a9901332616a41b04c98562b481,0x944398ad206e105622253b8416141b2a510ea9901332616a41b04c98562b481,0x944398ad206e105622253b8416141b28c985a990139443aa41b04c98562b481,0x944398ad206e105622253b8416141b2a510ea990139443aa41b04c98562b481,0x9443aa41b06e105622253b8416141b28c985a9901332616a41b04c98562b481,0x9443aa41b06e105622253b8416141b2a510ea9901332616a41b04c98562b481,0x9443aa41b06e105622253b8416141b28c985a9901332616a41b06510e62b481,0x9443aa41b06e105622253b8416141b2a510ea9901332616a41b06510e62b481,0x9443aa6404ee105622253b8416141b28c985a9901332616a41b04c98562b481,0x9443aa6404ee105622253b8416141b28c985a990139443aa41b04c98562b481,0x9443aa6404ee105622253b8416141b28c985a9901332616a41b06510e62b481,0x9443aa6404ee105622253b8416141b28c985a990139443aa41b06510e62b481,0x944390ada06e10542225bb8415922348c985a9101b326159ac048c98542b681,0x944390ada06e10542225bb841592234a510ea9101b326159ac048c98542b681,0x944390ada06e10542225bb8415922348c985a9101b944399ac048c98542b681,0x944390ada06e10542225bb841592234a510ea9101b944399ac048c98542b681,0x944399ac04ae10542225bb8415922348c985a9101b326159ac048c98542b681,0x944399ac04ae10542225bb841592234a510ea9101b326159ac048c98542b681,0x944399ac04ae10542225bb8415922348c985a9101b326159ac04a510e42b681,0x944399ac04ae10542225bb841592234a510ea9101b326159ac04a510e42b681,0x9443aa4406ee10542225bb8415922348c985a9101b326159ac048c98542b681,0x9443aa4406ee10542225bb8415922348c985a9101b944399ac048c98542b681,0x9443aa4406ee10542225bb8415922348c985a9101b326159ac04a510e42b681,0x9443aa4406ee10542225bb8415922348c985a9101b944399ac04a510e42b681,0x94c7ab21206e54462324ab8c3624406ee30d62348172636b44029c98dac8481,0x94c7ab21206e54462324ab8c3624406ee30d62348194c7ab44029c98dac8481,0x94c7ab4402ae54462324ab8c3624406ee30d62348172636b44029c98dac8481,0x94c7ab4402ae54462324ab8c3624406ee30d62348172636b4402a531eac8481,0x94c7ab21206e54462324ab8c3616804ee30d62348172636b44029c98dac8481,0x94c7ab21206e54462324ab8c3616804ee30d62348194c7ab44029c98dac8481,0x94c7ab4402ae54462324ab8c3616804ee30d62348172636b44029c98dac8481,0x94c7ab4402ae54462324ab8c3616804ee30d62348172636b4402a531eac8481,0x94c7ab21206e5448486cab8c3616804ee30d62348172636b44029c98dac8481,0x94c7ab21206e5448486cab8c3616804ee30d62348194c7ab44029c98dac8481,0x94c7ab4402ae5448486cab8c3616804ee30d62348172636b44029c98dac8481,0x94c7ab4402ae5448486cab8c3616804ee30d62348172636b4402a531eac8481,0x94c7ab21206e5448486cab951188c92ae30d62348172636b44029c98dac8481,0x94c7ab21206e5448486cab951188c92ae30d62348194c7ab44029c98dac8481,0x94c7ab4402ae5448486cab951188c92ae30d62348172636b44029c98dac8481,0x94c7ab4402ae5448486cab951188c92ae30d62348172636b4402a531eac8481,0x94c7ab21206e54488825bb951188c92ae30d62348172636b44029c98dac8481,0x94c7ab21206e54488825bb951188c92ae30d62348194c7ab44029c98dac8481,0x94c7ab4402ae54488825bb951188c92ae30d62348172636b44029c98dac8481,0x94c7ab4402ae54488825bb951188c92ae30d62348172636b4402a531eac8481,0x94c7ab21206e5446488cab8c3624406ee30d41a8c172636b44029c98dac8481,0x94c7ab21206e5446488cab8c3624406ee30d41a8c194c7ab44029c98dac8481,0x94c7ab4402ae5446488cab8c3624406ee30d41a8c172636b44029c98dac8481,0x94c7ab4402ae5446488cab8c3624406ee30d41a8c172636b4402a531eac8481,0x94c7ab21206e54488825bb8c3624406ee30d41a8c172636b44029c98dac8481,0x94c7ab21206e54488825bb8c3624406ee30d41a8c194c7ab44029c98dac8481,0x94c7ab4402ae54488825bb8c3624406ee30d41a8c172636b44029c98dac8481,0x94c7ab4402ae54488825bb8c3624406ee30d41a8c172636b4402a531eac8481,0x94c7ab21206e54488825bb951192232ae30d41a8c172636b44029c98dac8481,0x94c7ab21206e54488825bb951192232ae30d41a8c194c7ab44029c98dac8481,0x94c7ab4402ae54488825bb951192232ae30d41a8c172636b44029c98dac8481,0x94c7ab4402ae54488825bb951192232ae30d41a8c172636b4402a531eac8481,0x94c7ab21206e5448486cab951188c92ae30d85a01372636b44029c98dac8481,0x94c7ab21206e5448486cab951188c92ae30d85a01394c7ab44029c98dac8481,0x94c7ab4402ae5448486cab951188c92ae30d85a01372636b44029c98dac8481,0x94c7ab4402ae5448486cab951188c92ae30d85a01372636b4402a531eac8481,0x94c7ab21206e54488825bb951188c92ae30d89101bb8c3588d205c98dac8481,0x94c7ab21206e5448486cab951188c92ae30d85a013b8c3588d205c98dac8481,0x94c7ab21206e54488825bb951192232ae30d89101bb8c3506a305c98dac8481,0x94c7ab4402ae5448486cab951188c92ae30d85a013b8c3588d205c98dad100a,0x94c7ab4402ae54488825bb951192232ae30d89101bb8c3506a305c98dad100a,0x94c5ab68902e744888253b9d1108c92ae30d8916c0b8c3598d201498dada240,0x94c5ab21a06e54488825bb8c3624406ee30d663012b8c3508da05498dac8681,0x94c5aa21b06e5448486cab951188c92ae30d85a013b8c3588d205498da886c1,0x94c5ab6402ae54462324ab8c3626404ee30d8906c1b8c3588d205498dad900a,0x94c599ac02ae54488825bb951192232ae30d89101bb8c3506a305498d66b00a,0x74c5aa22306654462b24a98c36a6404e630d62b48151e361ac029478da888c1,0x74c5aa22306654462b24a98c36a6404e630d62b48174c5a1ac029478da888c1,0x74c5a1ac02a654462b24a98c36a6404e630d62b48151e361ac029478da888c1,0x74c5a1ac02a654462b24a98c36a6404e630d62b48151e361ac029d316a888c1,0x74c5aa22306654462b24a98c36a4406e630d62b48151e361ac029478da888c1,0x74c5aa22306654462b24a98c36a4406e630d62b48174c5a1ac029478da888c1,0x74c5a1ac02a654462b24a98c36a4406e630d62b48151e361ac029478da888c1,0x74c5a1ac02a654462b24a98c36a4406e630d62b48151e361ac029d316a888c1,0x74c5aa223066544a8825b98c36a4406e630d62b48151e361ac029478da888c1,0x74c5aa223066544a8825b98c36a4406e630d62b48174c5a1ac029478da888c1,0x74c5a1ac02a6544a8825b98c36a4406e630d62b48151e361ac029478da888c1]
def codes3101 : List Nat := [0x74c5a1ac02a6544a8825b98c36a4406e630d62b48151e361ac029d316a888c1,0x74c5aa223066544a8825b995118ac92a630d62b48151e361ac029478da888c1,0x74c5aa223066544a8825b995118ac92a630d62b48174c5a1ac029478da888c1,0x74c5a1ac02a6544a8825b995118ac92a630d62b48151e361ac029478da888c1,0x74c5a1ac02a6544a8825b995118ac92a630d62b48151e361ac029d316a888c1,0x74c5aa223066544a8825b98c36a4406e630d42b68151e361ac029478da888c1,0x74c5aa223066544a8825b98c36a4406e630d42b68174c5a1ac029478da888c1,0x74c5a1ac02a6544a8825b98c36a4406e630d42b68151e361ac029478da888c1,0x74c5a1ac02a6544a8825b98c36a4406e630d42b68151e361ac029d316a888c1,0x74c5aa223066544a8825b995118ac92a630da9101b51e361ac029478da888c1,0x74c5aa223066544a8825b995118ac92a630da9101b74c5a1ac029478da888c1,0x74c5a1ac02a6544a8825b995118ac92a630da9101b51e361ac029478da888c1,0x74c5a1ac02a6544a8825b995118ac92a630da9101b51e361ac029d316a888c1,0x74c5aa223066544a8825b995118ac92a630da9101b98c358ad205478da888c1,0x74c5aa223066544a8825b98c36a4406e630d66b01298c350ada05478da888c1,0x74c5a1ac02a654462b24a98c36a6404e630da906c198c358ad205478d86b00a,0x74c5a1ac02a6544a8825b995118ac92a630da9101b98c358ad205478d86b00a,0xb443a141b28cb8562225332e16141b28c94ea990133253aa41b04c94e62b481,0xb443a141b2ad10e62225332e16141b28c94ea990133253aa41b04c94e62b481,0xb443988894ccb8562225332e16141b28c94ea990133253aa41b04c94e62b481,0xb443988894ccb85622253b443a141b28c94ea990133253aa41b04c94e62b481,0xb4439922348cb8542225b32e15922348c94ea9101b325399ac048c94e42b681,0xb443992234ad10e42225b32e15922348c94ea9101b325399ac048c94e42b681,0xb443908896ccb8542225b32e15922348c94ea9101b325399ac048c94e42b681,0xb443908896ccb8542225bb4439922348c94ea9101b325399ac048c94e42b681]
def codes3102 : List Nat := [0x9547ab21206e74c423481b945598c02ae5158886c172656b44029c995ac8481,0x9547ab21206e74c423481b945598c02ae5158886c19547ab44029c995ac8481,0x9547ab4402ae74c423481b945598c02ae5158886c172656b44029c995ac8481,0x9547ab4402ae74c423481b945598c02ae5158886c172656b4402a551eac8481,0x9547ab21206e74c891013b945598c02ae5158886c172656b44029c995ac8481,0x9547ab21206e74c891013b945598c02ae5158886c19547ab44029c995ac8481,0x9547ab4402ae74c891013b945598c02ae5158886c172656b44029c995ac8481,0x9547ab4402ae74c891013b945598c02ae5158886c172656b4402a551eac8481,0x9547ab21206e74c891013b9d3108d206e5158886c172656b44029c995ac8481,0x9547ab21206e74c891013b9d3108d206e5158886c19547ab44029c995ac8481,0x9547ab4402ae74c891013b9d3108d206e5158886c172656b44029c995ac8481,0x9547ab4402ae74c891013b9d3108d206e5158886c172656b4402a551eac8481,0x9547ab21206e74c891013b9d3108d206e51566300a72656b44029c995ac8481,0x9547ab21206e74c891013b9d3108d206e51566300a9547ab44029c995ac8481,0x9547ab4402ae74c891013b9d3108d206e51566300a72656b44029c995ac8481,0x9547ab4402ae74c891013b9d3108d206e51566300a72656b4402a551eac8481,0x9547ab21206e744848493b9d1108894ee7444118ca72656b44029c995ac8481,0x9547ab21206e744848493b9d1108894ee7444118ca9547ab44029c995ac8481,0x9547ab4402ae744848493b9d1108894ee7444118ca72656b44029c995ac8481,0x9547ab4402ae744848493b9d1108894ee7444118ca72656b4402a551eac8481,0x9547ab21206e74c891013b9d3108d206e51566300ab9456221b05c995ac8481,0x954790aca06e74c4224c1b945598802dc995a9100b72656a21305c99542b281,0x954790aca06e74c4224c1b945598802e551ea9100b72656a21305c99542b281,0x954790aca06e74c4224c1b945598802dc995a9100b9547aa21305c99542b281,0x954790aca06e74c4224c1b945598802e551ea9100b9547aa21305c99542b281,0x9547aa21306e74c4224c1b945598802dc995a9100b72656a21305c99542b281,0x9547aa21306e74c4224c1b945598802e551ea9100b72656a21305c99542b281,0x9547aa21306e74c4224c1b945598802dc995a9100b72656a21306551e42b281,0x9547aa21306e74c4224c1b945598802e551ea9100b72656a21306551e42b281,0x9547aa4402ee74c4224c1b945598802dc995a9100b72656a21305c99542b281,0x9547aa4402ee74c4224c1b945598802dc995a9100b9547aa21305c99542b281,0x9547aa4402ee74c4224c1b945598802dc995a9100b72656a21306551e42b281,0x9547aa4402ee74c4224c1b945598802dc995a9100b9547aa21306551e42b281,0x954788ad206e74c462013b9454889b05c995a89013726551ac029c99522b481,0x954788ad206e74c462013b9454889b06551ea89013726551ac029c99522b481,0x954788ad206e74c462013b9454889b05c995a89013954791ac029c99522b481,0x954788ad206e74c462013b9454889b06551ea89013954791ac029c99522b481,0x954791ac02ae74c462013b9454889b05c995a89013726551ac029c99522b481]
def codes3103 : List Nat := [0x954791ac02ae74c462013b9454889b06551ea89013726551ac029c99522b481,0x954791ac02ae74c462013b9454889b05c995a89013726551ac02a551e22b481,0x954791ac02ae74c462013b9454889b06551ea89013726551ac02a551e22b481,0x9547aa2404ee74c462013b9454889b05c995a89013726551ac029c99522b481,0x9547aa2404ee74c462013b9454889b05c995a89013954791ac029c99522b481,0x9547aa2404ee74c462013b9454889b05c995a89013726551ac02a551e22b481,0x9547aa2404ee74c462013b9454889b05c995a89013954791ac02a551e22b481,0x954788ad206e74c840493b9456101b2ae5152226c172656a0094dc99522b481,0x954788ad206e74c840493b9456101b2ae5152226c19547aa0094dc99522b481,0x9547aa0094ee74c840493b9456101b2ae5152226c172656a0094dc99522b481,0x9547aa0094ee74c840493b9456101b2ae5152226c172656a0094e551e22b481,0x9547ab4402ae74c891013b9d3108d206e51566300ab9456221b05c995ad100a,0x954790ac90ae74c4118c2b945598802ee5156488c272656a4402dc99542b242,0x954790ac90ae74c4118c2b945598802ee5156488c29547aa4402dc99542b242,0x9547aa4402ee74c4118c2b945598802ee5156488c272656a4402dc99542b242,0x9547aa4402ee74c4118c2b945598802ee5156488c272656a4402e551e42b242,0x94c598ad206e74484849352636a6404d498d62b48151d5a1ac0294756a888c1,0x94c598ad206e74484849394c5aa6404d498d62b48151d5a1ac0294756a888c1,0x94c5aa6404ee74484849352636a6404d498d62b48151d5a1ac0294756a888c1,0x94c5aa6404ee74484849352636a6404e531662b48151d5a1ac0294756a888c1,0x94c590ada06e74442225352636a6404d498d42b68151d5a1ac0294756a888c1,0x94c590ada06e74442225394c5aa6404d498d42b68151d5a1ac0294756a888c1,0x94c590ada06e744422253b9d11046329498d42b68151d5a1ac0294756a888c1,0xb44598463294b8584869352e1588894d4b856118ca51d5a1ac0294756a888c1,0xb445984632ad11684869352e1588894d4b856118ca51d5a1ac0294756a888c1,0xb44598463294b85848693b445988894d4b856118ca51d5a1ac0294756a888c1,0xb445984632ad116848693b445988894d4b856118ca51d5a1ac0294756a888c1,0xb445988894d4b8584869352e1588894d4b856118ca51d5a1ac0294756a888c1,0xb445988894ed11684869352e1588894d4b856118ca51d5a1ac0294756a888c1,0xb445988894d4b8584869352e1588894ed1166118ca51d5a1ac0294756a888c1,0xb445988894ed11684869352e1588894ed1166118ca51d5a1ac0294756a888c1,0xb445a121a4d4b8584869352e1588894d4b856118ca51d5a1ac0294756a888c1,0xb445a121a4d4b85848693b445988894d4b856118ca51d5a1ac0294756a888c1,0xb445a121a4d4b8584869352e1588894ed1166118ca51d5a1ac0294756a888c1,0xb445a121a4d4b85848693b445988894ed1166118ca51d5a1ac0294756a888c1,0x94c790ad206e744848493b9d1108894ee7444118ca72636a4404dc98d42b481,0x94c790ad206e744848493b9d1108894ee7444118ca94c7aa4404dc98d42b481,0x94c598ad206e544622253b9512141b29498da9901352636a41b05498d62b481,0x94c598ad206e544622253b9512141b2a5316a9901352636a41b05498d62b481,0x94c598ad206e544622253b9512141b29498da9901394c5aa41b05498d62b481,0x94c598ad206e544622253b9512141b2a5316a9901394c5aa41b05498d62b481,0x94c5aa41b06e544622253b9512141b29498da9901352636a41b05498d62b481,0x94c5aa41b06e544622253b9512141b2a5316a9901352636a41b05498d62b481,0x94c5aa41b06e544622253b9512141b29498da9901352636a41b06531662b481,0x94c5aa41b06e544622253b9512141b2a5316a9901352636a41b06531662b481,0x94c5aa6404ee544622253b9512141b29498da9901352636a41b05498d62b481,0x94c5aa6404ee544622253b9512141b29498da9901394c5aa41b05498d62b481,0x94c5aa6404ee544622253b9512141b29498da9901352636a41b06531662b481,0x94c5aa6404ee544622253b9512141b29498da9901394c5aa41b06531662b481,0x94c590ada06e54442225bb9511922349498da9101b526359ac049498d42b681,0x94c590ada06e54442225bb951192234a5316a9101b526359ac049498d42b681,0x94c590ada06e54442225bb9511922349498da9101b94c599ac049498d42b681,0x94c590ada06e54442225bb951192234a5316a9101b94c599ac049498d42b681,0x94c599ac04ae54442225bb9511922349498da9101b526359ac049498d42b681,0x94c599ac04ae54442225bb951192234a5316a9101b526359ac049498d42b681,0x94c599ac04ae54442225bb9511922349498da9101b526359ac04a531642b681,0x94c599ac04ae54442225bb951192234a5316a9101b526359ac04a531642b681,0x94c5aa4406ee54442225bb9511922349498da9101b526359ac049498d42b681,0x94c5aa4406ee54442225bb9511922349498da9101b94c599ac049498d42b681,0x94c5aa4406ee54442225bb9511922349498da9101b526359ac04a531642b681,0x94c5aa4406ee54442225bb9511922349498da9101b94c599ac04a531642b681]
def TriplesCodes := ((codes3100 ++ codes3102) ++ (codes3101 ++ codes3103))
end DiffWalk.Cat
namespace DiffWalk.Cat.Fast
open Pruned
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3100_1 : zip ((codes3100.take 42).take 21) ((sample3100.take 42).take 21) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3100_2 : zip ((codes3100.take 42).drop 21) ((sample3100.take 42).drop 21) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3100_3 : zip ((codes3100.drop 42).take 21) ((sample3100.drop 42).take 21) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3100_4 : zip ((codes3100.drop 42).drop 21) ((sample3100.drop 42).drop 21) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3100 : zip codes3100 sample3100 = true :=
  (split 42 codes3100 sample3100 (split 21 (codes3100.take 42) (sample3100.take 42) pass3100_1 pass3100_2) (split 21 (codes3100.drop 42) (sample3100.drop 42) pass3100_3 pass3100_4))
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3101_1 : zip (codes3101.take 12) (sample3101.take 12) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3101_2 : zip (codes3101.drop 12) (sample3101.drop 12) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3101 : zip codes3101 sample3101 = true :=
  (split 12 codes3101 sample3101 pass3101_1 pass3101_2)
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3102_1 : zip (codes3102.take 19) (sample3102.take 19) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3102_2 : zip (codes3102.drop 19) (sample3102.drop 19) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3102 : zip codes3102 sample3102 = true :=
  (split 19 codes3102 sample3102 pass3102_1 pass3102_2)
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3103_1 : zip ((codes3103.take 30).take 15) ((sample3103.take 30).take 15) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3103_2 : zip ((codes3103.take 30).drop 15) ((sample3103.take 30).drop 15) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3103_3 : zip ((codes3103.drop 30).take 15) ((sample3103.drop 30).take 15) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem pass3103_4 : zip ((codes3103.drop 30).drop 15) ((sample3103.drop 30).drop 15) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem success3103 : zip codes3103 sample3103 = true :=
  (split 30 codes3103 sample3103 (split 15 (codes3103.take 30) (sample3103.take 30) pass3103_1 pass3103_2) (split 15 (codes3103.drop 30) (sample3103.drop 30) pass3103_3 pass3103_4))
end DiffWalk.Cat.Fast
end
end

section
namespace DiffWalk.Pruned
def TriplesData : List Batch := ((sample3100 ++ sample3102) ++ (sample3101 ++ sample3103))

theorem TriplesVerified : Closed TriplesData :=
  (combine (combine (close pass3100)
  (close pass3102))
  (combine (close pass3101)
  (close pass3103)))
end DiffWalk.Pruned
end

section
namespace DiffWalk.Cat.Fast
open Pruned

theorem coversTriples : zip TriplesCodes TriplesData = true :=
  (append (append success3100
  success3102)
  (append success3101
  success3103))
end DiffWalk.Cat.Fast
end

section
namespace DiffWalk.Orbit
/- The row, column, symbol and matching permutations and their inverses
share one lookup table. High bits select the representative. -/
private def rlD : Nat := 0xd63475899d5c475710d5c2b5701d598b5650d582b5519d5463550bd54075463d51635443d5067540bd4c6352c2d486b5099d422f505ad414f4acad2a0f4a5ad294f4742d1a234650d190b462ad182b4543d132344c1d110f442bd10674350d0d0b42d0d0b0b4151d035740cad0277408bcec233a62ce9833a54ce9133941ce1ab3829ccd433344ccd0b3302cc8b33151cc4a7310dcc1973056cc1572b08ca9832a44ca8732941ca1af282bca0a7281dc991b260ec98372344c8c0f22c6c88b3221ec88772129c8467210dc842f20cec833720ccc81971ad0c6a631a1cc60af181dc5d0b162ac585b1615c58531543c531b142bc446b1113c43ab10d6c435710d4c428f109cc2157070ac19b30662c195b0655c1953050bc11b30463c1177045cc0b5b02d5c0b53029dc0a72eb08ba522e60ab9306e419b8b0ae21ab884ee0cab822ee05ab814edd08b6642d988b6606cd48b3506cb88b2e06c688b1a06c650b1846c60ab1322c4c1b1162c443b1066c2c2b0a62c21ab084ec05ab014eb888ae206b850ae10ab811ad68eb446aca1ab285ac23ab056ac156b054aa1d6a874aa1b2a7a2a9e32a708a9c06a646a98d6a634a98baa62ca989aa625a983aa60ca8cb2a326a8c96a2c6a8b12a21ea8872a0cea8332a05ca62d298a6a58d6962ea58b29616a560694e0a46b2918da46329188a460690d6a435288f5a23b288e6a22d688aea229a8726a1ad686b4a1ab286a6a19ba8656a19568654a149a84cca11ba845da11728334a0cba8325a0bba82e6a0b9682d4a0ad282aea0a96829c9ac4269509982a64c89930664589910e641998b0a62839886a60d19832a608b9816a6053974425d0296642598295a22568195942564295846560a9532254c195162544395066538194b0a52989486a51819432a505a9414e4d509350a4b9092e0a359d8d662358b8d11a34458d03a32868ca1632848c856305589e2a276c89d9a276589d22264689916260e8983622c588b122235888ba221d8887220ce883362075881d2206e86e061aee86bb21ae686ad21aae86ab21aa585d961685858d61634858b21616858561614855961435850d2141d8468211818439a10d58435210a682e06076c81a3606558117203ab80e0602b47ac45eb107ac0de9587a541dd1877445dd0377409d99d76671d99876651d99076629d98376609d3ab74e05d18173561cd507350dcd4272e61cb9472e41cb8a72a21ca8172941ca0a71521c1816b585ad296acc5ab086ac05aa6c6a6a5a9716a5c1a96c6a599a9656a521a36368b45a2636890da235688b1a2256888da21a6858da13468271a09868195a0636814da023680299d62674a99ba266e059b3466cc99b2e66cb19b25666a999a8665c99435650d1942e6503591ab64621918164585915c644ad912a644a5909c641718d2962ead8ba262e0585296135184d16111183ab60e05836060a616b115ac2d6b035a56569585a52d6943574655d18574455d0b5740d599c56665599856629598355c2153ab54e05533554cd1532e54cb1532654c9551ac546455181543d550f4543b950ec543954d4b5350d4b9952e614b9152e414b8b52e294ac851db1476651d954748518354235501d1406e4f4a53b814ecc53b304ec213a6c4e6a539a84e5c539704e59539484cb4532354c8d1322e4c89531814c4d1306c4c0291d60474a11bac46e8d1ba046e451b8146cd51b3046cb11b2646c9519a9466a1172a45a711635458b111ac446ad1191446051163444ad10e54428d10634408d0d63435850d2b434a50bab42e8d0ba242e050b3342cc50af542bd10aee42bb10ae5426a50874421b908664191503ab40e09038140ca0eb193ac2ce9593a52cdd193742cd9a536674d99c36664d99836654d9943664cd98b3660cd8a6358b8d53435494d0ee343b0cd4b32e94cba132e64cb9832e44cb8b32bb8caae31db0c76531aa0c685318d4c62a315d0c56c31594c4e831314c435303d4c0f4303b0c0e6302d0c0ae30298bd2a2ee88bba02ecc4bb302ecb0bb262ec94b9aa2e6a0b9722e5c0b9422e2a0b8852d608b5602c2d4b0b42c2b0b0a62c110ad2b2b4a8abab2ae8cab9c2ae04ab342acccab302ac94a9ab2a5cca7ab29e94a7a129e74a79829e08a76329d88a76129d70a75329d28a72b29ca8a72929ca0a71329c14a6e529b88a6d529aaca6a529a8ca69c2998ca66229970a653298d4a634298b8a6252988ca62229884a61c2984ca1ab28604a162283548d63235888d2b234a88ba322e888b1a22c4c8aee22bb089aa2254c889d21ca8871521ab086a52182c85aa2160c84ec2139484991ac686b131a5686953174685d131742c599d1665459931664058f5163b058e6162d458ae16298572615ad456ac15a98566e1560c558115498546e14e50533414cb8532c14c9452ee14b9852e514ad052ae14a944d5312e844b9d12e604b9312e444b9012e0c476c11d2846a911a3444e91133442b410a743b310e6a8394a0e2a4388d0e1a838550d6a835a50d688359d0d66035830d4a434d00cd84329d0ca60320d0b5842d2b0b4a42ba10ae502b310a6a429710a1d428740a1b0278c09e0c276e09db0276609d8c276109d80272909c3426d109a8c266308eac23aa08e50232c08c982325088301d63075881d2a06e881b9806e541b8306e041b1a06c4c19aa065c8195a0654c18ea0635418b406298176205d80175c05b4416d005ab016a305a60168b05970165a0590c161c0560c158205604156205570152a05394149805188145c0510c144205088141c050641413
private def rlI : Nat := 0xddc952b148531da92edeb7b77254ac51d4c76a4bb7a65ddc952b146531da92ede7c777254ac5169f76a4bb7978ddc952b144631da92ede42777254ac50d5c76a4bb7865dd8952b1485316692edeb7b76254ac51d4c59a4bb7a65dd8952b1465316692ede7c776254ac5169f59a4bb7978dd8952b1446316692ede42776254ac50d5c59a4bb7865dd8952a9485316692e65b7b76254a85214c59a4ad66dedd8942b148531668fadeb7b76250ac5118c59a3eb7909dd8942b143571668fade1977624cac5214c596c8b7adedd8932a94853165b2265b7b7624caa5118c596c899509dd8932a94357165b226519776244ac5214c5924bb7adedd4952b14852e3892edeb7b75254a85214b8e24ad66dedd4912b14852e3792edeb7b744a9422b9aa8ca48b72d8dd12a508ad84232922dc79f744a9402b6108ca4898de7dd12a4f4ae6aa3291f58b63744a1422b6108c6c7b71e7dd126508ae6aa30922dcb63732542e4acd687a49b7653dcc942adb66f21e8fad997f73250a96e03587a3e97ecbdcc942a5b66f21e8fa5f97f73248ab6e035876bab66cbdcc922adb66f21daead997f72688e2031aa83ac4982d8dc9a23880b4ba0eb1260b3772688e202cb083ac4982ccdc9a23880a6aa0eb126097b72688e200dfc83ac498101dc9a2388026520eb12603ab72688e201db183ac498064dc9a2388064fa0eb126017772688e2008e083ac49805adb8952b14852d7692edeb7b6d4a1422b6105d6c7b71e7db5284f4ad84175b1b5879f6d499402b6105d24898de7d95a3508ad84132b1edc79f6567d3a2b6104c646dc1e7d95994f4ad84130b1b5879f6c2542e4acd640249b7653dae0a3880c6a862b1260b636b828e202d2e18ac4982cddae0a3880b2c062b1260b336b828e2029aa18ac49825edae0a388037f062b12604076b828e20099418ac4980eadae0a388076c462b12601936b828e20193e18ac49805ddae0a3880238062b126016b6b828e10692e18ac4956cddae0a3841065062b12553ab6b828e104d3e18ac49545ddae0a36c0a6a862b0b6f97b71250ab6d4598963eb6657dc4942a5b9166258fa5fb4b71250a96e0348963e97ecbdc4942a5b826a258fa5fb2b71250a96dc348963e97e62dc4942a5b5166258fa5f95f71250a26d4598963d9da57dc4922adb916624aead9b4b71248ab6e034892bab66cbdc4922adb826a24aead9b2b71248ab6dc34892bab6662dc4922adb516624aead995f711c0ab6d45988f29b6657da8942adb5165078fad995f5e250a96d4587023e97e57d789429db5161c08f75395f5e248ab6d4586febab6657d78902adb5161be8fad995f5c250a76d45853a3dd4e57d70702adb51614dca6d995f5d4a5337492439e3a9d0a1d75274e5d2490e6ab7692875d451417492439724b5ca1d751c4fdd2490e4aba5d2875b2502c6a0d52e63c97acfd6c920b5a8354b8aced8b3f5b2482369d132e2b2bbc21d6c900ada8354b78ef52b3f5b2402b69d132de3bd4821d6c6c0b1a744cb6ca25e087456795b0bec9a1e45d5d63cca0856c2fb247c9175758f44250a76d457a963dd4e57d10702adb515ea3ca6d995f43675b038ebea3626d3160cc6076c0e3af88089b4c583422502c6a0d4ae63c97acfd08920b5a8352b8aced8b3f422482369d12ae2b2bbc21d08900ada8352b78ef52b3f422402469d12ade3b9d421d08700ada744ab6c9f52087422302d6a0d4ad6b3b62cfd086c0b1a744ab4ca25e08741691517746fa46369cc26d05a0559dd1be90aaf6809b4160d5e7746fa3f22b5826d0596575dd1be8eab25c09b2f4a44b6b06f6263496c26cbd27135ac1bd88aaad509b2f494476b06f61e339c826c59a512dac1bd388d25b09b166844d6b06f4deaab5426c599c11dac1bd368ce7209b3082d517746f20e369cc26cc1f7579dd1bc82c8ad609b307f9567746f206abda026c62527285086de6c434b77f17949ca1421b5bb10d2ddfd6921130961ba16b166108b5449d3f736043eeae97497d51274e5cf238fbab76927f5449539736043ea39da497d5121130961b8f9b166108b544713f73c8e3e6ae9749fd511c4fdcd810f9aba5d25f4e831cb1445611622966d2d3a0c72c4e9384588a597634e831c314456116219c6d2d3a097305115844a8ad4b4b4e825cb13a4e112a2965d8d39f87305115843c46d4b4b4a7e1c113d230cb0fbb4a1d2a0072c4f48c31a8a592874a7cdc313d230c3109c4a1d36093b81b34c1ea2aeab3f4d800f806cd30768c956cfd01a235c0848a7db0af028740678df021229f244d54a1d019e37c0166a7c9135528340678df001229f244d549ed019e37c0566a7c9135527740678df008de9f244d545ad01813880848a7bcd26028740604e2012039ef3498098cba0a35c0848873b0af02872e820df021221ca44d54a1cba0837c0166872913552832e820df001221ca44d549ecba0837c0566872913552772e820df008de1ca44d545acb9f53880848871cd2602872e7d4e2012031c73498098cf1a617c9b6669584e6e2733c66d5676d82a5235da017cf196575db60a93ab25c05f3c6595675911a4eabda01fcf196559db60a93aaf6805f268345f26d9921e139b89cc9a06559db608868d76805f267f95675911216abda01fc99fe559db60885aaf6805f3d9e5cb14455b0622966d2cf67970c51156c188671b4b3d9e5c713a4db0620d91d8cf67873051156c0a8ad4b4b3d9e1cb13a4db02a2965d8cf65273051156bfc46d4b4b38949c113d20ac70fbb4a1ce26772c4f482b0a8a5928738941c313d20abf109c4a1cee783b81b34aa7a2aeab3f3b99cf806cd2a9a8c956cfc4e783b8184422ba2aea097139a4f00582a8aa129b467c4e693c0184422a84a6d097139a4f0055108aa129b421c4e693c0121b62a84a6d083139a4f00506d8aa129b41cc4e523dc160aa29bfb4819f13948f7061108a6fed2025c4e523dc1544229bfb4808713948f70486d8a6fed2020c4e523dc141b629bfb4807313940f8061108a2ff95425c3a693c0184410c84a6d097564713f7491f866ae974a1d41294cdd247cff8ea742875049d397491f3faadda4a1d41274e5cf234feab76927f5049d3974c293faadda45ed4114505d247cfdc92d7287504713f7491f3f2ae974a1d411c4fdcf234fcaba5d27f504713f74c293f2ae9745ecfc8f4f1b80cea48eb53b2f3f23d3c6d07ba923ad4ceccfc8f4f1b3126a48eb5316f3e678df0011ea0644d549ecf99e37c0480681913552633e660df01201a02c3d5498cf97d6c95f7d27fc36580272d23d3c6e0334663ad4ecbcb48f4f1b41ed198eb533b32d23d3c6cc494663ad4c5bcb1254cdd2479168ea742872c451417491e45724b5ca1c559c4cdd2478a48ea7428715611417491e28f24b5ca1cae0837c00478769135527b2b820df012011da44d5498cae083600480476912772632b808df012011d6c3d5498cadf26c95f7d074c365802737688d70211da12c2bc0a1cdd9e37c08476839135528737604e20211da0b34980a1c820a35c084747ab0af028720820d80211d1e6449dca1c81f937c0847478ccf55287207d4e20211d1df34980a1ce5a4545dd1ae988da7309b396915176d80a62369cc17ce583579dd1ae97c8ad609b396595675d59a5aabda065ce596559dd1ae96aaf6809b39659567590fa5aabda01fce596559db60296aaf6805f0160d5a7794a85321d46dec0583549d552a14c8674b7b0160d527418b853219d109c0583549ce56614c86741970160d517794a853219cedec0583545dc62e14c86734270160d5175d59853219cc65c8e0b545dd1ac8a8da7309b2382d5176d8022a369cc17c8df7579dd1ac89c8ad609b237f95675d59222abda065c8dfe559dd1ac88aaf6809b237f9567590f222abda01fc8dfe559db60088aaf6805efb7dd517794a1a3219cedebedf7545dc62c68c8673426fb7dd5175d591a3219cc65c4a687096722e2e8727029b129a4f00486a8ba129b420c4a693c0115fe2e84a6d05f12948f70486a8b6fed2020c4a523c0115fe2dbfa6d05f1299cf70457f8b28bd2017c26783b8191a9c8a2aea09b099a4f00646a71a129b426c26523dc191a9c5bfb4809b09940f80646a712ff95426c32687096722d0d8727029b4949c486b69e752a9d9d6fd1d27121ada7961aa7675bf2a49c466b842622a9bba54ca91411dabaf586c6e725832a450466b84261b1abba54ca90e12dae10985c725b9532a4384a6aebd6171bd3d60ca90e11dae10985c6e7295314684466b8424dea9bba54c518411dabaf535c6e7258314610466b8424d71abba54c517e12dae10934c725b953145f8476b8424d31b9ca54c517e11dabaf534c6e7258303814f453e9d10211d8568c0df63b54fa743fbe2e95a3037f4f653e9d0fa86d1968cd9971812f93289a23627671e7fc604be4c1f688d89d9cd596369bd90e92aa366747197f8da6f643212a8d99d1bfa513d14fa7242be3615a2fe944ed53e9c90af8ba568bfa663bd4fa7241a1a6c5a2f9944ed53e9c5eef8ba568be6663b5506ed7aa16e997ef993cef53e9c5e6f99b168be64f3d1506ed79be36197ef993ced541bb5e6f8ba65fbe64f3b54fa7179be2e95a33ab94f50f40fa9a8ad82daceae53d4361fea6a2b6041b3ab94f50dc28a9a8ad8067c0ae05ac3c1061fbd6e8b431fbc9e51491b64a189bca5c7ef17a45246d91a67632971fb99e414c5464217bb257c7ee27ac5246d8fc22d22971fb89e414c5463f06bb257c7ee47a85246d8ea6a572971fb91e914c5463a99d8e57c7ee0794531518dc1e6f95f0bbc9e51491b55e189bca5c2ee27ac5246d55c22d22970bb89e414c5455706bb257c2ee47a45315154a676395f0bb91e91491b55299d8ca5c2ee07945315153c1e6f95f25b94f50f40f46a8ad82dac96e53d4361fd1aa2b6041b25b94f50dc2846a8ad8067c76f15ac381a5189fae809b1db81710e06945ef5d8026bf2f15ac3c105059fae8b42fcb896b0f499412f5ba2dbbf2e25ac3d03d04bd6e8b6afcb896b0f041412f5ba2d0bf2e05cc3c10503bde54b42fcb816d0f49940ef69aedbbf2e05b43d03d03bda6bb6afcb816d0f04140ef69aed0bf2e05ac3c10503bd6e8b430abc56b0e0693727eba026c2ae05c4381a4d9bd76009b00b7de33a0e989f04baed1beae25ac3d4b50bbd6e8b76fab896b0f40e42ef5ba2dabeadf78ce83a50ac12ebb46fab816d0f52d42af69aeddbeae05b43d0390abda6bb6afab816b0f52d42af5ba2ddc16e25ac3b344f3bd6e8b3f05b916b0ecd13ca7eba2cfc16e05b43b344f1bda6bb3f05b81710ecd13c6f5d82cfbf6df5a8bea6e40bcee75a2f5b856c3321a78af49aabcbd6e15b0ba959e2bd26a31ef5b856c2c62f78af49a839bd6e15a8c96e9e2bcee797ef5b856a3114978af3b9df1bd6e35a8c96e9e19eae797ef5b8d6a325a97867ab9e5ebd6e05a8cd4b1e0bd6e7b36f5b816a2c993782f5b9ceabd6e05a8bb4ede0bd6e7176f5b7d6c31149782f49a9f1bd6df5c0c96e9e0bcf5f97ef5b7d6a33dba782f3b9ed9bd6df5a8cf6a5e0bcee7b62f5b7d6a33549782f3b9ecebd6df5a8cd4b1e0bcee7b36f5b7d6a334af782f3b9eccbd6df5a8cc869e0bcee7af2f5b7d6a3320f782f3b9ebbbd6df5a8ca525e0bcee7996f5b7d6a325ba782f3b9e5fbd6df5a8c96a5e0bcee797af5b7d6a3061a782f3b9e3fbd6df5a8c4525e0bcee77c6f5b7d6a301ba782f3b9dedbd6df5a8c2869e0bcee77a2f5b7d6a31a9b782f3b9d95bd6df5a8c3a6de0bcee75f2f5b7d6a2fa9b782f3b9d68bd6df5a8b47ede0bcee7406f5b7d6a2c993782f3b9ceabd6df5a8bc6bde0bcee7192f5b7d6a2ed3b782f3b9c5dbd6df5a8b2375e0bcee716af5b7d6a2ea15782f3b9c3abe2e35a8c96a57a9eae797af8b7d70325a95e6f3d7e5ebe2df5a8cf6e979bcee7b66f8b7d6a335495e6f3b9ecebe2df5a8cd2bd79bcee7b32f8b7d6a328af5e6f3b9e63be2df5a8c96a579bcee797af8b7d6a2fa9b5e6f3b9d68bcedf5a8d04b169bcee7b76f3b7d6a340af5a6f3b9edcbcedf5a8d003569bcee7b6af3b7d6a33dba5a6f3b9ed9bcedf5a8cf6a569bcee7b62f3b7d6a339625a6f3b9ed3bcedf5a8cd52569bcee7b3af3b7d6a3352c5a6f3b9ecdbcedf5a8cd2bd69bcee7b32f3b7d6a3321a5a6f3b9ebcbcedf5a8cc83d69bcee7aeef3b7d6a32dec5a6f3b9ea0bcedf5a8ca52569bcee7996f3b7d6a3292c5a6f3b9e64bcedf5a8ca2bd69bcee798ef3b7d6a3280d5a6f3b9e60bcedf5a8c96e969bcee797ef3b7d6a325a95a6f3b9e5ebcedf5a8c858969bcee7962f3b7d6a3061a5a6f3b9e3fbcedf5a8c452569bcee77c6f3b7d6a3112c5a6f3b9df0bcedf5a8c42bd69bcee77bef3b7d6a3100d5a6f3b9deebcedf5a8c06e969bcee77b6f3b7d6a30a1a5a6f3b9de8bcedf5a8c6a6d69bcee7656f3b7d6a30e9b5a6f3b9d7cbcedf5a8b5a8569bcee75def3b7d6a2fa9b5a6f3b9d68bcedf5a8b564d69bcee7422f3b7d6a2f47e5a6f3b9d06bcedf5a8bc7e969bcee740af3b7d6a2d1fb5a6f3b9d01bcedf5a8bb62969bcee73aef3b7d6a2c9935a6f3b9ceabcedf5a8ba95969bcee731ef3b7d6a2c65a5a6f3b9cc5bcedf5a8bf09d69bcee719ef3b7d6a2f53b5a6f3b9c66bcedf5a8bc6bd69bcee7192f3b7d6a2d1c95a6f3b9c63bcedf5a8b35c969bcee7186f3b7d6a2ed3b5a6f3b9c5dbcedf5a8b256169bcee7172f3b7d6a2c8dd5a6f3b9c5abcedf5a8ba85569bcee70eaf3b7d6a2c62f5a6f3b9c39
private def rlR (r j : Nat) : Nat :=
  match j with
  | 0 => 0
  | k + 1 =>
    let ix := (rlI >>> (10 * (9 * r + k))) % 1024
    rlR r k + (((rlD >>> (18 * ix)) % 262144) <<< (18 * k))
def readRelabel (v : Nat) :=
  let r := v % 512
  (bif Nat.blt r 430 then rlR r 9 else 0) + ((v >>> 9) <<< 162)
def readRelabels (n v : Nat) :=
  (List.range n).map fun i => readRelabel ((v >>> (22*i)) % 4194304)
def w3x0 : List Nat := readRelabels 55 0xb1a902e6b40b1ad02a6a40a1a902a6b40a1ad0266a0091a80226a0081a80266b4091ad0226b4081ad01e6a8079ad01c6a8071ad01a6a8069ad0186a8061ad0166a4051a90166b4051ad0126a4041a90126b4041ad00e6a0031a800a6a0021a800e6b4031ad00a6b4021ad00466c0119a00666c0199a00066c0099b000664009990066a4019ad0046a4011ad0026a0001a80026b4001ad
def w3x1 : List Nat := readRelabels 39 0x131a904c6b4129a80486a0129ad0486b4119a90466b4111a90446b4109a80406a0109ad0406b40e1880386080e98803a6080f18803e6200f18403e6100f9a903e6b40f1a903c6b40e9a80386a00e9ad0386b40d9aa0366b40d1aa0346b40c9aa0326b40c1aa0306b40b9a9
def w3x2 : List Nat := readRelabels 55 0x1498105461c1598705460c1598305861c1618105a61c1698105c61c1798705c60c179830766a41d9ad0746a41d1ad0726a01c1a80726b41c1ad06e6a41b9ad06c6a41b1ad06a6a01a1a806a6b41a1ad0666a4199ad0646a4191ad0626a0181a80626b4181ad05e6a4179ad05c6a4171ad05a6a0161a805a6b4161ad0566a4159ad0546a4151ad0526a0141a80526b4141ad04e6a4139ad
def w3x3 : List Nat := readRelabels 55 0x1697605a5c01717605e5d81717205e5c8179a305e69c171a305c69c169a2058688169a705869c0e1770385c40e97703a5c40f17703e5dc0f17303e5cc0f9a303e69c0f1a303c69c0e9a20386880e9a703869c229a808a6b4221a80886b4219a80866b420186080600211a80846b4209a80826b4201a80806b41f9a907e6b41f1a907c6b41e9a80786a01e9ad0786b41418705060414987
def w3x4 : List Nat := readRelabels 55 0xbad000ea4003ad0a86a42a1ad0a66a0291a80a66b4291ad0a26a4289ad0a06a4281ad09e6a0271a809e6b4271ad09a6a4269ad0986a4261ad0966a0251a80966b4251ad0926a0249ad0805d42016f0906a0241ad08e6a0239ad0566781599f0546781519f0526741419d05267c1419f0505b81416c0525b81496c0545b81596e0545b41596d080688201a708c6a0231ad0585d816170
def w3x5 : List Nat := readRelabels 47 0xc3ac030eb40bbac02eeb40b3ab02aeac0b3ad02aeb40a3ac028eb409bac026eb4093ab022eac093ad022eb4083a8020eb407ba801eeb4073a801ceb406ba801aeb4063a9018eb405ba9016eb4053a8012ea0053ad012eb4043a9010eb403ba900eeb4033a800aea0033ad00aeb4023a9008eb401ba9006eb4013a8002ea0013ad
def w3x6 : List Nat := readRelabels 7 0x1dad0056a4015ad0036a0005a80036b4005ad
def w3x7 : List Nat := readRelabels 55 0xf5aa03d6b40edaa03b6b40e5a90376a40e5ad0376b40d5a90336a40d5ad0336b40c5a802f6a00b5a802b6a00c5ad02f6b40b5ad02b6b40a5a80296b409da90276b4095a90256b408da80216a008dad0216b407da901f6b4075a901d6b406da80196a006dad0196b405da90176b4055a90156b404da80116a004dad0116b403da900f6b4035a900d6b402da80096a002dad0096b401da9
def w3x8 : List Nat := readRelabels 55 0xa7ad027eac09fad025eac097ad023ea8087aa023eb4087ad01fea407fad01dea4077ad01bea0067a801beb4067ad017ea005fad015ea4057ad013ea404fad011ea003fa8011eb403fad00dea8037ad00bea802fad009ea8027ad007ea801fad005ea400fa9005eb400fad001ea412da9001eb412dad0496a011da80456a010da80496b411dad0456b410dad0416a8105ad03f6a80fdad
def w3x9 : List Nat := readRelabels 55 0xe64903d9240e64103d9040fe49043924106490459240fe4404391010644045910117ac045eb410fac043eb4107ac041eb40ffac03feb40f7ab03beac0f7ad03beb40e7ab037eac0e7ad037eb40d7aa033ea80c7aa02fea80d7ad033eb40c7ad02feb40b64c02d8f80b7aa02deb40864e0218fc08e4e0238fc0964e027938096420279080a64e0298fc0ae4e02b8fc0afaa029ea80afad
def w3x10 : List Nat := readRelabels 55 0x177ad05bea816fad059ea415fa9059eb415fad055ea414fa9055eb414fad051ea013fa804dea012fa8051eb413fad04deb412fad04792011e3804992012638049ea011fa8049eb411fad052218148880502181408805621c150870562201508805438c150e205638c158e205038c148e3050384148e102f9240be400339240ce400319240c6400359240d6400379240ee490379040ee41
def w3x11 : List Nat := readRelabels 29 0x1e7aa079eb41dfaa077eb41d7aa075eb41cfaa073eb41c7a906fea41c7ad06feb41b7a906bea41b7ad06beb41a7a8067ea0197a8063ea01a7ad067eb4197ad063eb4187aa061eb417faa05feb4177aa
def w3x12 : List Nat := readRelabels 16 0x298b00a61402b8b00ae1402be900a7a402be9c0a7a70218b0086140238b008e140258b009e2c02585c09e17
def w3x13 : List Nat := readRelabels 55 0x107a703fe980ffa703de940efa503de9c0efa7039e940dfa5039e9c0dfa7035e900cfa4031e900bfa4035e9c0cfa7031e9c0bfa702f8980be150338980ce150318980c6150358980d6150378980ee260378580ee160398980f6260398580f61603f89810e260418981162603f87010e1c0418701161c02d8a40b612027e9409fa7025e94097a7023e90087a4023e9c087a702de900b7a7
def w3x14 : List Nat := readRelabels 55 0x1b6100718401ce2d0778b41d62d0798b41ce1307784c1d61307984c12e2d04b82413e2d04f8241362d04d8241462d05182414e2d0578b414e100578401562d0598b41561005984016e2d05f8b41762d0618b416e1305f84c1761306184c148740521d8140740501d8158750541d4158760541d8150dc05436c158dc05636c140dc052370140da052368117a6045e9c10fa6043e9c107a6
def w3x15 : List Nat := readRelabels 55 0x9c0a0190a00640401b0a006c0401d0a007c2801d03007c0c0110a0044040130a004c040150a005c2801503005c0c0010bc004080030bc00c080050bc01c2f00504401c110090bc0240800b0bc02c0800d0bc03c2f00d04403c1104789411e0104989412601049e8811fa2049e9c11fa70638b418e090678b419e090658b4196090698b41a60906b8b41be2d06b8401be1006d8b41c62d
def w3x16 : List Nat := readRelabels 55 0x62d0058b40061000584001e2d00b8b40262d00d8b401e1300b84c0261300d84c0662b01981c06e2b01b81c0762b01f8ac0760e01f8380ac2d02b0240bc2d02f0240b42d02d0240c42d0310240cc2d0370b40cc100370400d42d0390b40d4100390400ec2d03f0b40f42d0410b40ec1303f04c0f41304104c0a42902900c05e2901780c0842502100408c25023004094250270940940a
def w3x17 : List Nat := readRelabels 20 0xf8ac03e070118ac046070138ac0562b0138380560e0430b410c090470b411c090450b4114090490b41240904b0b400e2d04b04000e10
def w3x18 : List Nat := readRelabels 25 0x32060a00b02800f0a20b02880f09c0b02782c09c018278060a80b02a00f0008b00020f0a40b02982c0a4018298060980b02600f09a0b02680f0940b02582c09401825806
def w3x19 : List Nat := readRelabels 55 0xf0bd03c2f80e8bc0382f00e8be0382f82282708a0080ba2d02e8800c22d0308800aa2d02c8b40aa1802c86009a2d0268800a22d02888008a2d0248b408a180248600822702080807a2a01e81406a2701a8080722a01c81401a290068340222900883400a290048a400a0300480c05a290168340622901883404a290148a404a0301480c03a2c00e83c0422c01083c02a2c00c8b002a06
def w3x20 : List Nat := readRelabels 55 0xe0b409209c24802056300158c1054300150c10522fc140bf052304140c108e09c2380205014c1405105214c1485105414c158530541481585208c0a823005080128200390802f0200be0900a82400505812c1603a05a12c1683a05c12c1784b05c0f01783c05e2f4178be05c2f4170be05a2f0160bc05a2f8160be0381340e03b03a1340e83b03c1340f84d03c0f40f83d03e2f40f8be
def w3x21 : List Nat := readRelabels 55 0x1202b04801c1282b04a01c1302b04e0ac1300e04e038178b305e2d0170b305c2d0168b20582c8168b40582d0158b30562d0150b30542d0148b20502c8148b40502d01802b06001c1882b06201c1902b0660ac1900e0660381a02b06801c1a82b06a01c1b02b06e0ac1b00e06e0380e02b03801c0e82b03a01c0f02b03e0ac0f00e03e0380f8b303e2d00f0b303c2d00e8b20382c80e8b4
def w3x22 : List Nat := readRelabels 52 0x8209c2080208409c2100208009c2000208609c2180208809c220020802c8200b40700a01c0040720a01c8040740a01d8280740301d80c0500a0140040520a0148040540a0158280540301580c0580a01600405a0a01680405c0a01782805c0301780c0780a01e00407a0a01e80407c0a01f82807c0301f80c0400ac100070420ac108070440ac1182b0440381180e
def w3x23 : List Nat := readRelabels 2 0x800
def w3x24 : List Nat := readRelabels 55 0x98090280b40b02d0280400b01002a0b40b82d02a0400b8100300b40d02d0320b40d82d03004c0d01303204c0d8130080b40200900c0b40300900a0b40280900e0b4038090100b40502d010040050100120b40582d012040058100180b40702d01a0b40782d01804c0701301a04c078130061640185a0041640105a002160000580021680005a0040980100b0060980180b00009800826
def w3x25 : List Nat := readRelabels 7 0x802d0200240902d0240240882d0220240982d
end DiffWalk.Orbit
end

section
namespace DiffWalk.Orbit.Right
open DiffWalk.Cat
def dict3 : Tree := (.fork (.fork (.leaf codes3100) (.leaf codes3102)) (.fork (.leaf codes3101) (.leaf codes3103)))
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
    (univ.image (fun h (i : ↥(univ \ (univ.filter fun j : I => ¬j.val < 4))) => p h i)).card = 5 →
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
    (hbig : (univ.image (fun h (i : ↥(univ \ T)) => P h i)).card = 5)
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
  ¬∃ (P S:Fin 6→Equiv.Perm (Fin 7)) (X Y Z W:Fin 7→ℚ) (c:Fin 6→ℚ), let u := fun h i => Z i + Y (P h i); let U := fun i => X i + Y i; (∀ h i,X i + Y (P h i)=U (S h i))∧(∀ h i,Z i + W (P h i)=Z (S h i) + W (S h i))∧Injective X∧Injective Y∧Injective Z∧Injective W∧Injective (fun i => X i - Z i)∧6 ≤ (univ.image U).card∧Injective c∧(∀ h j,(∃ i,u h i=c j)↔j≠h)∧(∀ h g,h≠g→∀ i, ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u h a=u h i∧u h b=u h i)→(∃ b,u g b=u h i)→((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u g a=u h i∧u g b=u h i)→False)∧P 0=Equiv.refl _∧S 0=Equiv.refl _∧(∀ h i,(P h i).val < 3↔i.val < 3)∧(∀ i,P 1 i=i↔i.val < 3)∧(∀ i j:Fin 7,i < j→(i.val < 3↔j.val < 3)→(i.val < 3↔j.val < 3)→X i < X j)∧18 ≤ (univ.image (fun p:Fin 6 × Fin 7 => (p.2,P p.1 p.2))).card∧(∀ t:Fin 6→ℚ,∑ h,t h=0→(∀ i j,(∑ h,if P h i=j then t h else 0)=0)→∀ h,t h=0)∧let F := fun h g => univ.filter fun i => P h i=P g i; let D := fun h g => univ.filter fun i => P h i≠P g i; (∀ h g,h≠g→let C := ((univ.erase h).erase g).image c; Set.InjOn (u h) ↑(F h g)∧(F h g).image (u h) ⊆ C∧(F h g).card ≤ 4∧(C \ (F h g).image (u h)).card=(D h g).card - 3)∧(∃! p:Fin 7 × Fin 7,p.1 ∈ D 0 1∧p.2 ∈ D 0 1∧u 0 p.1=u 1 p.2)∧let T := ({0,1,2}:Finset (Fin 7)); let small := fun h (i:T) => P h i; let large := fun h (i:↥(univ \ T)) => P h i; let n := (univ.image small).card; 5 ≤ (univ.image large).card∧3 ≤ n∧n ≤ 5∧(∀ A:Finset (Fin 6),(∀ i ∈ A,∀ j ∈ A,small i=small j)→A.card ≤ 3)∧(n=5→∃ a b:Fin 3→Fin 7,Injective a∧Injective b∧(∀ i,a i ∈ T)∧(∀ i,b i ∈ T)∧(∀ σ:Equiv.Perm (Fin 3),σ≠Equiv.refl _→∃ h,∀ i,P h (a i)=b (σ i))∧(∀ i j,X (a i) + Y (b i)=X (a j) + Y (b j))∧Injective U∧univ.image U = (univ.filter (fun p:Fin 3 × Fin 3 => p.1≠p.2 ∨ p=(0,0))).image (fun p => X (a p.1) + Y (b p.2)))∧(univ.image large).card=5∧¬Injective U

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
  ∀ d : I, d.val < 6 → ∃ C G B S out, out ∈ pool ∧ Certified d.val C G B S out

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem large_from {pool : List (List Nat)} (v : Inventory pool)
    (f : Profile 4 p s) (b : Balanced 4 s) (t : Large p)
    (hbig : (univ.image (major p)).card = 5)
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
    (hbig : (univ.image (major p)).card = 5)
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

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := J.Cut.Projected.Batch3.proved_three
