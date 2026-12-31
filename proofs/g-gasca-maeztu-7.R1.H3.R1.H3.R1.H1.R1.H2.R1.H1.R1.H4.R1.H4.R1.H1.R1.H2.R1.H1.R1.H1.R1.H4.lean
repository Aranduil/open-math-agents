import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Permutation
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
Original degree-seven problem by @thatoneguy006.
Reduce the unbalanced tied leaf of @drdedge's PR 417213.
The last two rows are the complement of the majority class in PR 419406.

Subtract four translations. All comparisons now involve homogeneous linear
forms in two rational parameters. A nonzero equation determines a ray, so
compare coefficient vectors by cross-products. Include every exceptional
direction that can introduce an equality between two first sums or between
an incident color and a prescribed label. On remaining directions only
coefficientwise matches are possible for those tests. The coverage proof
uses the four injectivity constraints to discard inadmissible directions.

For every direction and ordered head-label pair, keep all permutations
seeing both required labels. The opposite row must have equal first-sum
support. Test the head difference, omitted colors (in both orders) and
a permutation matching the other three sums. For the generic branch,
a later head or omitted-color equation may still give a new direction.
The checker refines that branch as soon as such an equation occurs.
All truth tables reduce in the kernel; the proof uses a one-way transfer
from putative configurations to the enumerated conditions.
-/

namespace SwapCertificate

open Function

abbrev I := Fin 5
abbrev K := Fin 4
abbrev Row := I → I
abbrev Perm := Equiv.Perm I
def slots : List I := [0,1,2,3,4]
def labels : List K := [0,1,2,3]
lemma inS (i : I) : i ∈ slots := by fin_cases i <;> simp [slots]
lemma inL (i : K) : i ∈ labels := by fin_cases i <;> simp [labels]

def rows : List Row := slots.permutations'.map fun p i => p.getD i.val 0
lemma inRows (p : Perm) : (⇑p) ∈ rows := by
  apply List.mem_map.mpr
  refine ⟨List.ofFn p,List.mem_permutations'.mpr ?_,?_⟩
  · have h := p.ofFn_comp_perm (id : I → I)
    rw [List.ofFn_id] at h
    exact h
  · funext i
    fin_cases i <;> rfl

structure V where
  i : ℤ
  j : ℤ

def plus (x y : V) : V := ⟨x.i+y.i,x.j+y.j⟩
def diff (x y : V) : V := ⟨x.i-y.i,x.j-y.j⟩
def ev (a b : ℚ) (x : V) : ℚ := x.i*a + x.j*b
def origin : V := ⟨0,0⟩
def ident (r : V) : Bool := r.i == 0 && r.j == 0
def hits (r u : V) : Bool :=
  if ident r then ident u else r.i*u.j == r.j*u.i
def takeRay (r u : V) : V := if ident r then u else r

lemma add_ok (a b : ℚ) (x y : V) : ev a b (plus x y) = ev a b x + ev a b y := by
  simp [ev,plus]
  ring

lemma sub_ok (a b : ℚ) (x y : V) : ev a b (diff x y) = ev a b x - ev a b y := by
  simp [ev,diff]
  ring

lemma ident_ok {r : V} (h : ident r = true) (a b : ℚ) : ev a b r = 0 := by
  simp [ident] at h
  simp [ev,h.1,h.2]

lemma take_ok {r e : V} {a b : ℚ} (hr : ev a b r = 0) (he : ev a b e = 0) :
    ev a b (takeRay r e) = 0 := by
  unfold takeRay
  split <;> assumption

lemma vanishes {r e : V} {a b : ℚ} (hr : ev a b r = 0)
    (hh : hits r e = true) : ev a b e = 0 := by
  unfold hits at hh
  split at hh
  · exact ident_ok hh a b
  rename_i h
  have det : (r.i:ℚ) * e.j = (r.j:ℚ) * e.i := by exact_mod_cast (beq_iff_eq.mp hh)
  simp only [ev] at hr ⊢
  by_cases hi : r.i = 0
  · have hj : r.j ≠ 0 := by simpa [ident,hi] using h
    apply (mul_eq_zero.mp (show (r.j:ℚ) * (e.i*a + e.j*b) = 0 by
      linear_combination (e.j:ℚ)*hr - a*det)).resolve_left
    exact_mod_cast hj
  apply (mul_eq_zero.mp (show (r.i:ℚ) * (e.i*a + e.j*b) = 0 by
    linear_combination (e.i:ℚ)*hr + b*det)).resolve_left
  exact_mod_cast hi

lemma forced {r e : V} {a b : ℚ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hne : ident r = false) (hr : ev a b r = 0) (he : ev a b e = 0) :
    hits r e = true := by
  rw [hits,hne]
  suffices r.i*e.j = r.j*e.i by simpa using this
  suffices (r.i:ℚ)*e.j - (r.j:ℚ)*e.i = 0 by exact_mod_cast sub_eq_zero.mp this
  simp only [ev] at hr he
  rcases hab with ha|hb
  · apply (mul_eq_zero.mp (show a * ((r.i:ℚ)*e.j - (r.j:ℚ)*e.i) = 0 by
      linear_combination (e.j:ℚ)*hr - (r.j:ℚ)*he)).resolve_left ha
  · apply (mul_eq_zero.mp (show b * ((r.i:ℚ)*e.j - (r.j:ℚ)*e.i) = 0 by
      linear_combination (r.i:ℚ)*he - (e.i:ℚ)*hr)).resolve_left hb

structure Frame where
  x : I → V
  y : I → V
  z : I → V
  w : I → V
  c : K → V

def symbols (m : Frame) (p : Row) (i : I) := plus (m.x i) (m.y (p i))
def color (m : Frame) (p : Row) (i : I) := plus (m.z i) (m.y (p i))
def vert (m : Frame) (p : Row) (i : I) := plus (m.z i) (m.w (p i))
def matrix (x y : I → V) : List V :=
  slots.flatMap fun i => slots.map fun j => plus (x i) (y j)
def cross (a b : List V) := a.flatMap fun i => b.map fun j => diff i j
def critical (m : Frame) : List V :=
  let T := matrix m.x m.y
  cross T T ++ cross (matrix m.z m.y) (labels.map m.c)
def clearAt {α : Type} [BEq α] (s : List α) (v : α → V) (r : V) :=
  s.all fun i => s.all fun j => i == j || !(hits r (diff (v i) (v j)))
def clear (m : Frame) (r : V) : Bool :=
  clearAt slots m.x r && clearAt slots m.y r && clearAt slots m.z r && clearAt labels m.c r
def cover (m : Frame) (rays : List V) : Bool :=
  (critical m).all fun d => ident d || !(clear m d) || rays.any fun r =>
    !(ident r) && hits d r

lemma clear_at {α : Type} [BEq α] [LawfulBEq α] {s : List α} {v : α → V} {r : V}
    {a b : ℚ} (hr : ev a b r = 0) (hi : Injective (ev a b ∘ v)) :
    clearAt s v r = true := by
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro j _
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
  by_cases hij : i = j
  · exact .inl hij
  right
  apply Bool.eq_false_iff.mpr
  intro h
  have eq := vanishes hr h
  rw [sub_ok] at eq
  exact hij (hi (sub_eq_zero.mp eq))

structure Good (m : Frame) (a b : ℚ) : Prop where
  hx : Injective (ev a b ∘ m.x)
  hy : Injective (ev a b ∘ m.y)
  hz : Injective (ev a b ∘ m.z)
  hc : Injective (ev a b ∘ m.c)

structure OnRay (m : Frame) (a b : ℚ) (r : V) : Prop where
  nz : a ≠ 0 ∨ b ≠ 0
  van : ev a b r = 0
  test : ∀ d ∈ critical m, ev a b d = 0 → hits r d = true

lemma exists_ray {m : Frame} {a b : ℚ} {rays : List V} (hc : cover m rays = true)
    (h : Good m a b) : ∃ r ∈ origin :: rays, OnRay m a b r := by
  have nz : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! q
    exact (by decide : (0:I) ≠ 1) (h.hx (by simp [ev,q.1,q.2]))
  by_cases he : ∃ r ∈ rays, ident r = false ∧ ev a b r = 0
  · obtain ⟨r,hr,hn,hv⟩ := he
    exact ⟨r,.tail _ hr,nz,hv,fun _ _ => forced nz hn hv⟩
  refine ⟨origin,.head _,nz,by simp [ev,origin],?_⟩
  intro d hd heq
  have h0 : ident d = true := by
    by_contra hn
    have hclear : clear m d = true := by
      simp only [clear,Bool.and_eq_true]
      exact ⟨⟨⟨clear_at heq h.hx,clear_at heq h.hy⟩,clear_at heq h.hz⟩,clear_at heq h.hc⟩
    have hcov := List.all_eq_true.mp hc d hd
    simp [hn,hclear] at hcov
    obtain ⟨r,hr,hne,hit⟩ := hcov
    exact he ⟨r,hr,hne,vanishes heq hit⟩
  exact h0

open Function

def admits (r v : V) := ident r || hits r v
def marked (m : Frame) (r : V) (t k : K) (p : Row) : Bool :=
  labels.all fun j => j == t || j == k ||
    slots.any fun i => hits r (diff (color m p i) (m.c j))
def equalSet (r : V) (a b : I → V) : Bool :=
  slots.all fun i => slots.any fun j => hits r (diff (a i) (b j))
def uncommon (m : Frame) (s : V) : Bool :=
  ident s || clear m s
def outside (m : Frame) (r R L : V) : Bool :=
  !(hits r (diff R L)) && labels.all fun i =>
    !(hits r (diff R (m.c i))) && !(hits r (diff L (m.c i)))
def markBoth (m : Frame) (r R L : V) (p q : Row) : Bool :=
  slots.any fun i =>
    let e := diff (color m p i) R
    let s := takeRay r e
    admits r e && outside m s R L &&
    slots.any fun j =>
      let d := diff (color m q j) L
      admits s d && outside m (takeRay s d) R L &&
        (uncommon m (takeRay s d))
def matchRows (m : Frame) (r : V) (p : Row) (A D B : I) : Bool :=
  let T := symbols m p
  let U := symbols m id
  rows.any fun f =>
    f A == B && slots.all fun i => i == A || i == D || hits r (diff (T i) (U (f i)))
def head (m : Frame) (r : V) (t k : K) (p q : Row) (A D B : I) : Bool :=
  let δ := diff (symbols m id B) (symbols m p A)
  let R := diff (m.c t) δ
  let L := plus (m.c k) δ
  let v := diff (diff (vert m p D) (vert m id B)) (plus (diff (m.c k) (m.c t)) δ)
  let s := takeRay r v
  admits r v && outside m s R L &&
    (markBoth m s R L p q || markBoth m s L R p q) && matchRows m r p A D B
def possible (m : Frame) (r : V) (t k : K) (p q : Row) : Bool :=
  let T := symbols m p
  let U := symbols m id
  equalSet r (symbols m q) T && equalSet r T (symbols m q) &&
  slots.any fun A => slots.any fun D => A != D &&
    (slots.all fun i => i == A || i == D || slots.any fun j => hits r (diff (T i) (U j))) &&
    slots.any fun B => head m r t k p q A D B
def sector (m : Frame) (r : V) (t : K) : Bool :=
  labels.all fun k =>
    let ps := rows.filter (marked m r t k)
    t == k || ps.all fun p => ps.all fun q => !(possible m r t k p q)
def checkRay (m : Frame) (r : V) : Bool := labels.all (sector m r)
def verify (m : Frame) (rays : List V) : Bool :=
  cover m rays && (origin :: rays).all (checkRay m)

def shape2 : Frame := ⟨
  ![⟨0,0⟩,⟨-12,2⟩,⟨-6,1⟩,⟨-7,1⟩,⟨-1,0⟩],
  ![⟨0,0⟩,⟨12,-2⟩,⟨11,-2⟩,⟨6,-1⟩,⟨7,-1⟩],
  ![⟨0,0⟩,⟨-4,0⟩,⟨-2,0⟩,⟨0,-1⟩,⟨2,-1⟩],
  ![⟨0,0⟩,⟨4,0⟩,⟨6,-1⟩,⟨2,0⟩,⟨0,1⟩],
  ![⟨7,-2⟩,⟨9,-2⟩,⟨8,-2⟩,⟨0,0⟩]⟩
def directions2 : List V := [⟨1,-1⟩, ⟨3,-1⟩, ⟨8,-1⟩, ⟨9,-1⟩, ⟨11,-3⟩, ⟨13,-3⟩, ⟨13,-2⟩, ⟨14,-3⟩, ⟨16,-3⟩, ⟨17,-3⟩, ⟨19,-3⟩, ⟨23,-4⟩]

open Function

lemma admits_ok {r e : V} {a b : ℚ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hr : ev a b r = 0) (he : ev a b e = 0) :
    admits r e = true := by
  cases h : ident r with
  | true => exact Bool.or_eq_true_iff.mpr (Or.inl h)
  | false => exact Bool.or_eq_true_iff.mpr (Or.inr (forced hab h hr he))

lemma matrix_mem (x y : I → V) (p : Row) (i : I) :
    plus (x i) (y (p i)) ∈ matrix x y :=
  List.mem_flatMap.mpr ⟨i,inS i,List.mem_map.mpr ⟨_,inS (p i),rfl⟩⟩

lemma cross_mem {s t : List V} {x y : V} (hx : x ∈ s) (hy : y ∈ t) :
    diff x y ∈ cross s t :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨_,hy,rfl⟩⟩

lemma sums_ok {m : Frame} {a b : ℚ} {r : V} (h : OnRay m a b r)
    (p q : Row) (i j : I)
    (he : ev a b (symbols m p i) = ev a b (symbols m q j)) :
    hits r (diff (symbols m p i) (symbols m q j)) = true := by
  apply h.test
  · exact List.mem_append_left _ (cross_mem (matrix_mem m.x m.y p i) (matrix_mem m.x m.y q j))
  rw [sub_ok,he,sub_self]

lemma marked_ok {m : Frame} {a b : ℚ} {r : V} (h : OnRay m a b r)
    {t k : K} {p : Row}
    (hm : ∀ j, j ≠ t → j ≠ k → ∃ i, ev a b (color m p i) = ev a b (m.c j)) :
    marked m r t k p = true := by
  apply List.all_eq_true.mpr
  intro j _
  simp only [Bool.or_eq_true,beq_iff_eq]
  by_cases ht : j = t
  · exact .inl (.inl ht)
  by_cases hk : j = k
  · exact .inl (.inr hk)
  obtain ⟨i,hi⟩ := hm j ht hk
  apply Or.inr
  apply List.any_eq_true.mpr
  refine ⟨i,inS i,h.test _ ?_ ?_⟩
  · exact List.mem_append_right _ (cross_mem (matrix_mem m.z m.y p i)
      (List.mem_map.mpr ⟨j,inL j,rfl⟩))
  rw [sub_ok,hi,sub_self]

lemma avoids {r x y : V} {a b : ℚ} (hr : ev a b r = 0)
    (hne : ev a b x ≠ ev a b y) : (! (hits r (diff x y))) = true := by
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro hh
  exact hne (sub_eq_zero.mp ((sub_ok _ _ _ _).symm.trans (vanishes hr hh)))

lemma outside_ok {m : Frame} {r R L : V} {a b : ℚ} (hr : ev a b r = 0)
    (hn : ev a b R ≠ ev a b L)
    (hc : ∀ i, ev a b R ≠ ev a b (m.c i) ∧ ev a b L ≠ ev a b (m.c i)) :
    outside m r R L = true :=
  Bool.and_eq_true_iff.mpr ⟨avoids hr hn,List.all_eq_true.mpr fun i _ =>
    Bool.and_eq_true_iff.mpr ⟨avoids hr (hc i).1,avoids hr (hc i).2⟩⟩

lemma keep_generic {m : Frame} {s : V} {a b : ℚ}
    (good : Good m a b) (hs : ev a b s = 0) :
    uncommon m s = true := by
  have hclear : clear m s = true := by
    simp only [clear,Bool.and_eq_true]
    exact ⟨⟨⟨clear_at hs good.hx,clear_at hs good.hy⟩,clear_at hs good.hz⟩,clear_at hs good.hc⟩
  simp [uncommon,hclear]

lemma markBoth_ok {m : Frame} {r R L : V} {p q : Row} {a b : ℚ}
     (nz : a ≠ 0 ∨ b ≠ 0) (hr : ev a b r = 0)  (good : Good m a b)
    (hn : ev a b R ≠ ev a b L)
    (hc : ∀ i, ev a b R ≠ ev a b (m.c i) ∧ ev a b L ≠ ev a b (m.c i))
    (h1 : ∃ i, ev a b (color m p i) = ev a b R)
    (h2 : ∃ i, ev a b (color m q i) = ev a b L) :
    markBoth m r R L p q = true := by
  obtain ⟨i,hi⟩ := h1
  obtain ⟨j,hj⟩ := h2
  have e : ev a b (diff (color m p i) R) = 0 := by rw [sub_ok,hi,sub_self]
  have d : ev a b (diff (color m q j) L) = 0 := by rw [sub_ok,hj,sub_self]
  have h := take_ok hr e
  exact List.any_eq_true.mpr ⟨i,inS i,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨admits_ok nz hr e,outside_ok h hn hc⟩,List.any_eq_true.mpr ⟨j,inS j,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨admits_ok nz h d,outside_ok (take_ok h d) hn hc⟩,
        keep_generic good (take_ok h d)⟩⟩⟩⟩

lemma matched_ok {m : Frame} {r : V} {a b : ℚ} (h : OnRay m a b r) (p : Row) (f : Perm)
    (A D B : I) (he : f A = B)
    (hr : ∀ i, i ≠ A → i ≠ D → ev a b (symbols m p i) = ev a b (symbols m id (f i))) :
    matchRows m r p A D B = true := by
  apply List.any_eq_true.mpr
  refine ⟨f,inRows f,Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr he,List.all_eq_true.mpr ?_⟩⟩
  intro i _
  simp only [Bool.or_eq_true,beq_iff_eq]
  by_cases hA : i = A
  · exact .inl (.inl hA)
  by_cases hD : i = D
  · exact .inl (.inr hD)
  exact .inr (sums_ok h p id _ _ (hr i hA hD))

lemma head_ok {m : Frame} {r : V} {a b : ℚ} (h : OnRay m a b r)
    (good : Good m a b) (t k : K) (p q f : Perm) (A D B : I)
    (he : f A = B)
    (hr : ∀ i, i ≠ A → i ≠ D → ev a b (symbols m p i) = ev a b (symbols m id (f i))) :
    let δ := diff (symbols m id B) (symbols m p A)
    let R := diff (m.c t) δ
    let L := plus (m.c k) δ
    ev a b (vert m p D) - ev a b (vert m id B) = ev a b (m.c k) - ev a b (m.c t) + ev a b δ →
    ev a b R ≠ ev a b L →
    (∀ i, ev a b R ≠ ev a b (m.c i) ∧ ev a b L ≠ ev a b (m.c i)) →
    (((∃ i, ev a b (color m p i) = ev a b R) ∧ (∃ i, ev a b (color m q i) = ev a b L)) ∨
      ((∃ i, ev a b (color m p i) = ev a b L) ∧ (∃ i, ev a b (color m q i) = ev a b R))) →
    head m r t k p q A D B = true := by
  intro δ R L hv hn ho hw
  let v := diff (diff (vert m p D) (vert m id B)) (plus (diff (m.c k) (m.c t)) δ)
  have eq : ev a b v = 0 := by simp only [v,sub_ok,add_ok,hv,sub_self]
  have hs := take_ok h.van eq
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨admits_ok h.nz h.van eq,outside_ok hs hn ho⟩,?_⟩,matched_ok h p f A D B he hr⟩
  apply Bool.or_eq_true_iff.mpr
  rcases hw with ⟨i,j⟩|⟨i,j⟩
  · exact .inl (markBoth_ok h.nz hs good hn ho i j)
  · exact .inr (markBoth_ok h.nz hs good hn.symm (fun j => (ho j).symm) i j)

lemma checked {m : Frame} {rays : List V} {a b : ℚ} (h : verify m rays = true)
    (good : Good m a b) (t k : K) (p q f g : Perm) (A D B : I)
    (had : A ≠ D) (he : f A = B)
    (hr : ∀ i, i ≠ A → i ≠ D → ev a b (symbols m p i) = ev a b (symbols m id (f i)))
    (hs : ∀ i, ev a b (symbols m q i) = ev a b (symbols m p (g i)))
    (ht : t ≠ k)
    (hl : ∀ j, j ≠ t → j ≠ k → (∃ i, ev a b (color m p i) = ev a b (m.c j)) ∧
      (∃ i, ev a b (color m q i) = ev a b (m.c j))) :
    let δ := diff (symbols m id B) (symbols m p A)
    let R := diff (m.c t) δ
    let L := plus (m.c k) δ
    ev a b (vert m p D) - ev a b (vert m id B) = ev a b (m.c k) - ev a b (m.c t) + ev a b δ →
    ev a b R ≠ ev a b L →
    (∀ i, ev a b R ≠ ev a b (m.c i) ∧ ev a b L ≠ ev a b (m.c i)) →
    (((∃ i, ev a b (color m p i) = ev a b R) ∧ (∃ i, ev a b (color m q i) = ev a b L)) ∨
      ((∃ i, ev a b (color m p i) = ev a b L) ∧ (∃ i, ev a b (color m q i) = ev a b R))) →
    False := by
  intro δ R L hv hn ho hw
  obtain ⟨hc,checks⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨r,hray,oray⟩ := exists_ray hc good
  have h0 := List.all_eq_true.mp checks r hray
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h0 t (inL _)) k (inL _)
  have hp := List.mem_filter.mpr ⟨inRows p,marked_ok oray (t := t) (k := k) (p := p)
    (fun j jt jk => (hl j jt jk).1)⟩
  have hq := List.mem_filter.mpr ⟨inRows q,marked_ok oray (t := t) (k := k) (p := q)
    (fun j jt jk => (hl j jt jk).2)⟩
  rcases Bool.or_eq_true_iff.mp h1 with htk|h2
  · exact ht (beq_iff_eq.mp htk)
  have no := List.all_eq_true.mp (List.all_eq_true.mp h2 _ hp) _ hq
  suffices possible m r t k p q = true by simp [this] at no
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,?_⟩
  · exact List.all_eq_true.mpr fun i _ =>
      List.any_eq_true.mpr ⟨g i,inS _,sums_ok oray q p i _ (hs i)⟩
  · apply List.all_eq_true.mpr
    intro i _
    obtain ⟨j,rfl⟩ := g.surjective i
    exact List.any_eq_true.mpr ⟨j,inS _,sums_ok oray p q _ _ (hs j).symm⟩
  apply List.any_eq_true.mpr
  refine ⟨A,inS _,List.any_eq_true.mpr ⟨D,inS _,Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨by simp [had],?_⟩,List.any_eq_true.mpr ⟨B,inS _,
      head_ok oray good t k p q f A D B he hr hv hn ho hw⟩⟩⟩⟩
  apply List.all_eq_true.mpr
  intro i _
  simp only [Bool.or_eq_true,beq_iff_eq]
  by_cases hA : i = A
  · exact .inl (.inl hA)
  by_cases hD : i = D
  · exact .inl (.inr hD)
  exact .inr (List.any_eq_true.mpr ⟨f i,inS _,sums_ok oray p id _ _ (hr i hA hD)⟩)


lemma exclude {m : Frame} {rays : List V} (ok : verify m rays = true)
    (a b u v r l : ℚ) (x y z w : I → ℚ) (c : K → ℚ)
    (hx : ∀ i, x i = u + ev a b (m.x i))
    (hy : ∀ i, y i = v + ev a b (m.y i))
    (hz : ∀ i, z i = r + ev a b (m.z i))
    (hw : ∀ i, w i = l + ev a b (m.w i))
    (hc : ∀ i, c i = r + v + ev a b (m.c i)) :
    ¬ (Injective x ∧ Injective y ∧ Injective z ∧ Injective c ∧
    ∃ (p q f g : Equiv.Perm (Fin 5)) (t k : Fin 4) (A D B E : Fin 5),
      let U := fun i => x i + y i
      let T := fun i => x i + y (p i)
      let δ := U B - T A
      let R := c t - δ
      let L := c k + δ
      let seen := fun (j : Equiv.Perm (Fin 5)) (h : ℚ) => ∃ i, z i + y (j i) = h
      A ≠ D ∧ B ≠ E ∧ f A = B ∧ f D = E ∧
      (∀ i, i ≠ A → i ≠ D → T i = U (f i)) ∧
      (∀ i, x i + y (q i) = T (g i)) ∧
      t ≠ k ∧ (∀ j, j ≠ t → j ≠ k → seen p (c j) ∧ seen q (c j)) ∧
      z D + w (p D) - (z B + w B) = c k - c t + δ ∧
      R ≠ L ∧ (∀ i, R ≠ c i ∧ L ≠ c i) ∧
      ((seen p R ∧ seen q L) ∨ (seen p L ∧ seen q R))) := by
  rintro ⟨xi,yi,zi,ci,p,q,f,g,t,k,A,D,B,E,hAD,_,hfA,_,hf,hg,htk,hll,hv,hn,ho,hh⟩
  have good : Good m a b := by
    refine ⟨fun i j h => xi ?_,fun i j h => yi ?_,fun i j h => zi ?_,fun i j h => ci ?_⟩
    · rw [hx,hx]; exact congrArg (u + ·) h
    · rw [hy,hy]; exact congrArg (v + ·) h
    · rw [hz,hz]; exact congrArg (r + ·) h
    · rw [hc,hc]; exact congrArg (r + v + ·) h
  have hu (i j : I) : x i + y j = u + v + ev a b (plus (m.x i) (m.y j)) := by
    rw [hx,hy,add_ok]; ring
  have ht (p : Row) (i : I) : x i + y (p i) = u + v + ev a b (symbols m p i) :=
    hu i (p i)
  have hv' (p : Row) (i : I) : z i + w (p i) = r + l + ev a b (vert m p i) := by
    rw [hz,hw,vert,add_ok]; ring
  have hc' (p : Row) (i : I) : z i + y (p i) = r + v + ev a b (color m p i) := by
    rw [hz,hy,color,add_ok]; ring
  have hd (i : I) : x i + y i = u + v + ev a b (symbols m id i) := ht id i
  have hw' (i : I) : z i + w i = r + l + ev a b (vert m id i) := hv' id i
  have shift : x B + y B - (x A + y (p A)) =
      ev a b (diff (symbols m id B) (symbols m p A)) := by
    rw [hd B,ht p A,sub_ok,add_sub_add_left_eq_sub]
  let δ := diff (symbols m id B) (symbols m p A)
  have R : c t - (x B + y B - (x A + y (p A))) = r + v + ev a b (diff (m.c t) δ) := by
    simp only [hc,shift,δ,sub_ok]; ring
  have L : c k + (x B + y B - (x A + y (p A))) = r + v + ev a b (plus (m.c k) δ) := by
    simp only [hc,shift,δ,add_ok]; ring
  apply checked ok good t k p q f g A D B hAD hfA _ _ htk
  · intro j jt jk
    obtain ⟨⟨i,hi⟩,⟨n,hn'⟩⟩ := hll j jt jk
    rw [hc' p,hc] at hi
    rw [hc' q,hc] at hn'
    exact ⟨⟨i,add_left_cancel hi⟩,⟨n,add_left_cancel hn'⟩⟩
  · rw [hv' p,hw',hc,hc,shift,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub] at hv
    exact hv
  · rw [R,L] at hn
    exact fun h => hn (congrArg (r + v + ·) h)
  · intro i
    have e := ho i
    rw [R,L,hc] at e
    exact ⟨fun h => e.1 (congrArg (r + v + ·) h),fun h => e.2 (congrArg (r + v + ·) h)⟩
  · simp only [R,L,hc',add_right_inj] at hh
    exact hh
  · intro i hA hD
    have e := hf i hA hD
    dsimp only at e
    rw [ht p,hd] at e
    exact add_left_cancel e
  · intro i
    have e := hg i
    dsimp only at e
    rw [ht q,ht p] at e
    exact add_left_cancel e

set_option maxHeartbeats 200000000 in
lemma valid2 : cover shape2 directions2 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_0_0 : sector shape2 (origin) 0 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_0_1 : sector shape2 (origin) 1 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_0_2 : sector shape2 (origin) 2 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_0_3 : sector shape2 (origin) 3 = true := by decide +kernel
lemma ray2_0 : checkRay shape2 (origin) = true := by
  simp only [checkRay, labels, List.all_cons, List.all_nil, sec2_0_0, sec2_0_1, sec2_0_2, sec2_0_3, Bool.and_self]

set_option maxHeartbeats 200000000 in
lemma sec2_1_0 : sector shape2 (⟨1,-1⟩) 0 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_1_1 : sector shape2 (⟨1,-1⟩) 1 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_1_2 : sector shape2 (⟨1,-1⟩) 2 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_1_3 : sector shape2 (⟨1,-1⟩) 3 = true := by decide +kernel
lemma ray2_1 : checkRay shape2 (⟨1,-1⟩) = true := by
  simp only [checkRay, labels, List.all_cons, List.all_nil, sec2_1_0, sec2_1_1, sec2_1_2, sec2_1_3, Bool.and_self]

set_option maxHeartbeats 200000000 in
lemma sec2_2_0 : sector shape2 (⟨3,-1⟩) 0 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_2_1 : sector shape2 (⟨3,-1⟩) 1 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_2_2 : sector shape2 (⟨3,-1⟩) 2 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_2_3 : sector shape2 (⟨3,-1⟩) 3 = true := by decide +kernel
lemma ray2_2 : checkRay shape2 (⟨3,-1⟩) = true := by
  simp only [checkRay, labels, List.all_cons, List.all_nil, sec2_2_0, sec2_2_1, sec2_2_2, sec2_2_3, Bool.and_self]

set_option maxHeartbeats 200000000 in
lemma sec2_3_0 : sector shape2 (⟨8,-1⟩) 0 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_3_1 : sector shape2 (⟨8,-1⟩) 1 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_3_2 : sector shape2 (⟨8,-1⟩) 2 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_3_3 : sector shape2 (⟨8,-1⟩) 3 = true := by decide +kernel
lemma ray2_3 : checkRay shape2 (⟨8,-1⟩) = true := by
  simp only [checkRay, labels, List.all_cons, List.all_nil, sec2_3_0, sec2_3_1, sec2_3_2, sec2_3_3, Bool.and_self]

set_option maxHeartbeats 200000000 in
lemma sec2_4_0 : sector shape2 (⟨9,-1⟩) 0 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_4_1 : sector shape2 (⟨9,-1⟩) 1 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_4_2 : sector shape2 (⟨9,-1⟩) 2 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_4_3 : sector shape2 (⟨9,-1⟩) 3 = true := by decide +kernel
lemma ray2_4 : checkRay shape2 (⟨9,-1⟩) = true := by
  simp only [checkRay, labels, List.all_cons, List.all_nil, sec2_4_0, sec2_4_1, sec2_4_2, sec2_4_3, Bool.and_self]

set_option maxHeartbeats 200000000 in
lemma sec2_5_0 : sector shape2 (⟨11,-3⟩) 0 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_5_1 : sector shape2 (⟨11,-3⟩) 1 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_5_2 : sector shape2 (⟨11,-3⟩) 2 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_5_3 : sector shape2 (⟨11,-3⟩) 3 = true := by decide +kernel
lemma ray2_5 : checkRay shape2 (⟨11,-3⟩) = true := by
  simp only [checkRay, labels, List.all_cons, List.all_nil, sec2_5_0, sec2_5_1, sec2_5_2, sec2_5_3, Bool.and_self]

set_option maxHeartbeats 200000000 in
lemma sec2_6_0 : sector shape2 (⟨13,-3⟩) 0 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_6_1 : sector shape2 (⟨13,-3⟩) 1 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_6_2 : sector shape2 (⟨13,-3⟩) 2 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_6_3 : sector shape2 (⟨13,-3⟩) 3 = true := by decide +kernel
lemma ray2_6 : checkRay shape2 (⟨13,-3⟩) = true := by
  simp only [checkRay, labels, List.all_cons, List.all_nil, sec2_6_0, sec2_6_1, sec2_6_2, sec2_6_3, Bool.and_self]

set_option maxHeartbeats 200000000 in
lemma sec2_7_0 : sector shape2 (⟨13,-2⟩) 0 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_7_1 : sector shape2 (⟨13,-2⟩) 1 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_7_2 : sector shape2 (⟨13,-2⟩) 2 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_7_3 : sector shape2 (⟨13,-2⟩) 3 = true := by decide +kernel
lemma ray2_7 : checkRay shape2 (⟨13,-2⟩) = true := by
  simp only [checkRay, labels, List.all_cons, List.all_nil, sec2_7_0, sec2_7_1, sec2_7_2, sec2_7_3, Bool.and_self]

set_option maxHeartbeats 200000000 in
lemma sec2_8_0 : sector shape2 (⟨14,-3⟩) 0 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_8_1 : sector shape2 (⟨14,-3⟩) 1 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_8_2 : sector shape2 (⟨14,-3⟩) 2 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_8_3 : sector shape2 (⟨14,-3⟩) 3 = true := by decide +kernel
lemma ray2_8 : checkRay shape2 (⟨14,-3⟩) = true := by
  simp only [checkRay, labels, List.all_cons, List.all_nil, sec2_8_0, sec2_8_1, sec2_8_2, sec2_8_3, Bool.and_self]

set_option maxHeartbeats 200000000 in
lemma sec2_9_0 : sector shape2 (⟨16,-3⟩) 0 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_9_1 : sector shape2 (⟨16,-3⟩) 1 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_9_2 : sector shape2 (⟨16,-3⟩) 2 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_9_3 : sector shape2 (⟨16,-3⟩) 3 = true := by decide +kernel
lemma ray2_9 : checkRay shape2 (⟨16,-3⟩) = true := by
  simp only [checkRay, labels, List.all_cons, List.all_nil, sec2_9_0, sec2_9_1, sec2_9_2, sec2_9_3, Bool.and_self]

set_option maxHeartbeats 200000000 in
lemma sec2_10_0 : sector shape2 (⟨17,-3⟩) 0 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_10_1 : sector shape2 (⟨17,-3⟩) 1 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_10_2 : sector shape2 (⟨17,-3⟩) 2 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_10_3 : sector shape2 (⟨17,-3⟩) 3 = true := by decide +kernel
lemma ray2_10 : checkRay shape2 (⟨17,-3⟩) = true := by
  simp only [checkRay, labels, List.all_cons, List.all_nil, sec2_10_0, sec2_10_1, sec2_10_2, sec2_10_3, Bool.and_self]

set_option maxHeartbeats 200000000 in
lemma sec2_11_0 : sector shape2 (⟨19,-3⟩) 0 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_11_1 : sector shape2 (⟨19,-3⟩) 1 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_11_2 : sector shape2 (⟨19,-3⟩) 2 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_11_3 : sector shape2 (⟨19,-3⟩) 3 = true := by decide +kernel
lemma ray2_11 : checkRay shape2 (⟨19,-3⟩) = true := by
  simp only [checkRay, labels, List.all_cons, List.all_nil, sec2_11_0, sec2_11_1, sec2_11_2, sec2_11_3, Bool.and_self]

set_option maxHeartbeats 200000000 in
lemma sec2_12_0 : sector shape2 (⟨23,-4⟩) 0 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_12_1 : sector shape2 (⟨23,-4⟩) 1 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_12_2 : sector shape2 (⟨23,-4⟩) 2 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
lemma sec2_12_3 : sector shape2 (⟨23,-4⟩) 3 = true := by decide +kernel
lemma ray2_12 : checkRay shape2 (⟨23,-4⟩) = true := by
  simp only [checkRay, labels, List.all_cons, List.all_nil, sec2_12_0, sec2_12_1, sec2_12_2, sec2_12_3, Bool.and_self]

lemma verified2 : verify shape2 directions2 = true := by
  unfold verify
  rw [valid2]
  simp only [directions2,List.all_cons,List.all_nil,ray2_0, ray2_1, ray2_2, ray2_3, ray2_4, ray2_5, ray2_6, ray2_7, ray2_8, ray2_9, ray2_10, ray2_11, ray2_12,Bool.and_self]

end SwapCertificate

open SwapCertificate

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
  rintro ⟨a,b,u,v,r,l,h⟩
  apply exclude verified2 a b u v r l _ _ _ _ _ _ _ _ _ _ h
  all_goals
    intro i
    fin_cases i <;> norm_num [shape2,ev] <;> ring
