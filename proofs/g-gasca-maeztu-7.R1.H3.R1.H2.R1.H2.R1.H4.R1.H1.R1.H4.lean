import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-!
# Concurrent and numerous rich lines are impossible in the sum chart

This proves H4 of the reduction g-gasca-maeztu-7.R1.H3.R1.H2.R1.H2.R1.H4.R1.H1.R1.

Let A, B, C be sets of real numbers and let u be the sum of all their elements,
A, B and C taken separately. A solution is a triple (a,b,c) in A × B × C with
a+b+c = 0. Let n(x) be the number of solutions that contain x in its own
coordinate. Assume that u ≠ 0 and that each of the three sets has seven elements,
has n(x) ≥ 3 for all its elements x, and satisfies the following bound: the sum
over x of 6 + e(x) - n(x) is at most 9. Here e(x) is 1 if x+u lies in the same
set and 0 otherwise, and a negative term counts as 0.

For p = (m,h) with m ≠ 0 and m ≠ -1, let U(p) be the set of solutions with
b = m*a - h. Then neither of the following occurs:
* four different p with at least five solutions in each U(p);
* three different p, q, v with a common solution in U(p), U(q) and U(v), where
  U(p) and U(q) have at least five solutions and U(v) has at least three.

## Scope

Only H4 is proved here. H1, H2 and H3 of the same reduction are not treated, and
neither is the product chart a*b*c = 1. The conjecture for n = 7 is not settled.

## Credit

M. Gasca and J. I. Maeztu stated the conjecture in On Lagrange and Hermite
interpolation in R^k (1982). J. R. Busch proved the case n = 4 in A note on
Lagrange interpolation in R^2 (1990). H. Hakopian, K. Jetter and G. Zimmermann
proved the case n = 5 in The Gasca-Maeztu conjecture for n = 5 (2014). None of
these results is used below. The statement proved here comes from the reduction
named above. No priority is claimed.

## Outline

The bounds give at least 33 solutions. Besides the set sizes and the conditions on
m, the proof uses only this count, n(x) ≥ 3 and u ≠ 0.
On a line with five solutions, two coordinates increase together and the third
decreases. Counting solutions by ranks shows that five consecutive ranks are used
in each increasing coordinate, that the two starting ranks add to 2, and that the
least and greatest elements of the third set each lie in exactly three solutions.
If two such lines had different decreasing coordinates, a full 3 by 5 table of
solutions would appear. It makes the sum of each set seven times its median and
the sum of the three medians 0, so u = 0, a contradiction. So all such lines have
the same decreasing coordinate. The starting rank then determines the line. It
takes three values, so there are at most three lines. Two lines with a common
solution have the same starting rank and are therefore equal.
-/

open Finset
open scoped Classical

namespace GascaAdditive

noncomputable section

abbrev RSet := Finset ℝ
abbrev Pt := ℝ × ℝ
variable {A B C : RSet} {a b c : ℝ}

def N (A B : RSet) (c : ℝ) := (A.filter fun a => ∃ b ∈ B, c+a+b=0).card
def Good (A B C : RSet) : Prop :=
  C.card = 7 ∧ (∀ c ∈ C, 3 ≤ N A B c) ∧ 33 ≤ ∑ c ∈ C, N A B c

lemma weaken (u : ℝ) (h : C.card = 7 ∧ (∀ c ∈ C, 3 ≤ N A B c) ∧
    ∑ c ∈ C, (6+(if ∃ x ∈ C, c+u=x then 1 else 0)-N A B c) ≤ 9) : Good A B C := by
  refine ⟨h.1,h.2.1,?_⟩
  have g := sum_le_sum (s := C) (f := fun _ => 6)
    (g := fun c => (6+(if ∃ x ∈ C, c+u=x then 1 else 0)-N A B c) + N A B c)
    (by intro c _; omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,h.1] at g
  have := h.2.2
  omega

lemma swapN (A B : RSet) (c : ℝ) : N A B c = N B A c := by
  apply card_bij' (fun a _ => -c-a) (fun b _ => -c-b)
  · intro x hx
    obtain ⟨hx,y,hy,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨by rwa [show -c-x=y by linarith],x,hx,by ring⟩
  · intro x hx
    obtain ⟨hx,y,hy,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨by rwa [show -c-x=y by linarith],x,hx,by ring⟩
  · intro x _; ring
  · intro x _; ring

lemma Good.flip (h : Good A B C) : Good B A C := by
  unfold Good
  simp only [swapN B A]
  exact h

lemma interchange (A B C : RSet) :
    ∑ b ∈ B, N A C b = ∑ c ∈ C, N B A c := by
  simp_rw [swapN A C, N, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
  simp only [add_comm b c]

def lo (A : RSet) (a : ℝ) := (A.filter (· < a)).card
def hi (A : RSet) (a : ℝ) := (A.filter (a < ·)).card

lemma ranks (ha : a ∈ A) : lo A a + hi A a + 1 = A.card := by
  have h : A.filter (fun x => x < a) ∪ A.filter (a < ·) = A.erase a := by
    ext x
    simp only [mem_union,mem_filter,mem_erase]
    grind
  unfold lo hi
  rw [← card_erase_add_one ha, ← h, card_union_of_disjoint]
  exact disjoint_left.mpr fun x l r => lt_asymm (mem_filter.mp l).2 (mem_filter.mp r).2

lemma monoLo (ha : a ∈ A) (h : a < b) : lo A a < lo A b := by
  exact card_lt_card ⟨fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans h⟩,
    fun k => lt_irrefl a (mem_filter.mp (k (mem_filter.mpr ⟨ha,h⟩))).2⟩

lemma same (ha : a ∈ A) (hb : b ∈ A) (e : lo A a = lo A b) : a = b := by
  rcases lt_trichotomy a b with l|r|l
  · exact absurd e (monoLo ha l).ne
  · exact r
  exact absurd e.symm (monoLo hb l).ne

lemma cut (A B : RSet) (c : ℝ) (f g : ℝ → Prop) [DecidablePred f] [DecidablePred g]
    (h : ∀ x y : ℝ, c+x+y=0 → f x ∨ g y) :
    N A B c ≤ (A.filter f).card + (B.filter g).card := by
  let D := A.filter fun x => ∃ y ∈ B, c+x+y=0
  have a₁ : (D.filter f).card ≤ (A.filter f).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have a₂ : (D.filter fun x => ¬ f x).card ≤ (B.filter g).card := by
    apply card_le_card_of_injOn (fun x => -c-x)
    · intro x hx
      obtain ⟨xd,n⟩ := mem_filter.mp hx
      obtain ⟨_,y,hy,e⟩ := mem_filter.mp xd
      change -c-x ∈ B.filter g
      rw [show -c-x=y by linarith]
      exact mem_filter.mpr ⟨hy,(h x y e).resolve_left n⟩
    intro x _ y _ e
    linarith
  have hs := card_filter_add_card_filter_not (s := D) (p := f)
  change D.card ≤ _
  omega

lemma lowerCap (hb : b ∈ B) (e : c+a+b=0) : N A B c ≤ lo A a + (lo B b+1) := by
  have h : B.filter (· ≤ b) = insert b (B.filter (· < b)) := by
    ext x
    simp only [mem_insert, mem_filter, le_iff_eq_or_lt]
    grind
  have t := cut A B c (· < a) (· ≤ b) (by
    intro x y d
    by_cases w : x<a
    · exact Or.inl w
    exact Or.inr (by linarith))
  rwa [h,card_insert_of_notMem (by simp)] at t

lemma upperCap (hb : b ∈ B) (e : c+a+b=0) : N A B c ≤ hi A a + (hi B b+1) := by
  have h : B.filter (b ≤ ·) = insert b (B.filter (b < ·)) := by
    ext x
    simp only [mem_insert, mem_filter, le_iff_eq_or_lt]
    grind
  have t := cut A B c (a < ·) (b ≤ ·) (by
    intro x y d
    by_cases w : a<x
    · exact Or.inl w
    exact Or.inr (by linarith))
  rwa [h,card_insert_of_notMem (by simp)] at t

structure Run (A B C : RSet) where
  x : Fin 5 → ℝ
  y : Fin 5 → ℝ
  X : ∀ i, x i ∈ A
  Y : ∀ i, y i ∈ B
  Z : ∀ i, -x i-y i ∈ C
  mx : StrictMono x
  my : StrictMono y
  aff : ∃ k m : ℝ, ∀ i, y i = k*x i + m

def Run.z (r : Run A B C) (i : Fin 5) := -r.x i-r.y i

lemma Run.down (r : Run A B C) : StrictAnti r.z := by
  intro i j e
  unfold Run.z
  linarith [r.mx e,r.my e]

def Edges (A B C : RSet) : Prop :=
  ∃ l ∈ C, ∃ h ∈ C, l<h ∧ (∀ c ∈ C, l≤c ∧ c≤h) ∧ N A B l = 3 ∧ N A B h = 3

lemma ramp {n : ℕ} (f : Fin n → ℕ) (hf : StrictMono f) {i j : Fin n} (e : i ≤ j) :
    f i + j.val ≤ f j + i.val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction j using Fin.induction with
    | zero => have : i = 0 := Fin.le_zero_iff.mp e
              subst i; omega
    | succ j ih =>
      have e₁ : j.castSucc.val = j.val := rfl
      have e₂ : j.succ.val = j.val+1 := rfl
      have e₃ : i.val ≤ j.succ.val := e
      by_cases h : i ≤ j.castSucc
      · have := ih h
        have := hf (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
        omega
      have e₄ : ¬ i.val ≤ j.castSucc.val := h
      have : i = j.succ := Fin.ext (by omega)
      subst i; omega

lemma shape (ha : A.card=7) (hb : B.card=7) (hc : Good A B C) (r : Run A B C) :
    (∀ i, lo A (r.x i) = lo A (r.x 0) + i.val ∧
      lo B (r.y i) = lo B (r.y 0) + i.val) ∧
    lo A (r.x 0) + lo B (r.y 0) = 2 ∧ Edges A B C := by
  have l := lowerCap (A:=A) (r.Y 0) (a:=r.x 0) (c:=r.z 0) (by unfold Run.z; ring)
  have h := upperCap (A:=A) (r.Y 4) (a:=r.x 4) (c:=r.z 4) (by unfold Run.z; ring)
  have mn (i) : 3 ≤ N A B (r.z i) := hc.2.1 _ (r.Z i)
  have fl := mn 0
  have fh := mn 4
  have ax := ranks (r.X 4)
  have ay := ranks (r.Y 4)
  have sx : StrictMono (fun i => lo A (r.x i)) := fun i j t => monoLo (r.X i) (r.mx t)
  have sy : StrictMono (fun i => lo B (r.y i)) := fun i j t => monoLo (r.Y i) (r.my t)
  have gap (i : Fin 5) := ramp _ sx (show 0 ≤ i by omega)
  have gap' (i : Fin 5) := ramp _ sy (show 0 ≤ i by omega)
  have p := gap 4
  have q := gap' 4
  refine ⟨fun i => ?_,by omega,r.z 4,r.Z 4,r.z 0,r.Z 0,r.down (by decide),?_,by omega,by omega⟩
  · have := gap i
    have := gap' i
    have := ramp _ sx (show i ≤ 4 by omega)
    have := ramp _ sy (show i ≤ 4 by omega)
    omega
  intro t ht
  have d := hc.2.1 t ht
  constructor
  · by_contra! ne
    have k : N A B t ≤ hi A (r.x 4) + hi B (r.y 4) :=
      cut A B t _ _ (by
        intro x y e
        unfold Run.z at ne
        by_cases w : r.x 4 < x
        · exact Or.inl w
        exact Or.inr (by linarith))
    omega
  by_contra! ne
  have k : N A B t ≤ lo A (r.x 0) + lo B (r.y 0) :=
    cut A B t _ _ (by
      intro x y e
      unfold Run.z at ne
      by_cases w : x < r.x 0
      · exact Or.inl w
      exact Or.inr (by linarith))
  omega


lemma trim (I : RSet) (sub : I ⊆ B) {l h : ℝ} (L : l ∈ B) (H : h ∈ B)
    (li : l ∉ I) (hi' : h ∉ I) (lb : l ≤ b) (bh : b ≤ h) (_hb : b ∈ B)
    (e : c+a+b=0) :
    N I A c ≤ lo A a + lo B b ∧ N I A c ≤ hi A a + hi B b := by
  rw [swapN]
  have dl : (I.filter (· ≤ b)).card ≤ lo B b := by
    have sub' : insert l (I.filter (· ≤ b)) ⊆ insert b (B.filter (· < b)) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact lb.eq_or_lt.elim (fun e => mem_insert.mpr (.inl e))
          (fun t => mem_insert.mpr (.inr (mem_filter.mpr ⟨L,t⟩)))
      obtain ⟨hx,le⟩ := mem_filter.mp hx
      exact le.eq_or_lt.elim (fun e => mem_insert.mpr (.inl e))
        (fun t => mem_insert.mpr (.inr (mem_filter.mpr ⟨sub hx,t⟩)))
    have := card_le_card sub'
    rw [card_insert_of_notMem (by simp [li]), card_insert_of_notMem (by simp)] at this
    exact Nat.le_of_succ_le_succ this
  have dh : (I.filter (b ≤ ·)).card ≤ hi B b := by
    have sub' : insert h (I.filter (b ≤ ·)) ⊆ insert b (B.filter (b < ·)) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact bh.eq_or_lt.elim (fun e => mem_insert.mpr (.inl e.symm))
          (fun t => mem_insert.mpr (.inr (mem_filter.mpr ⟨H,t⟩)))
      obtain ⟨hx,le⟩ := mem_filter.mp hx
      exact le.eq_or_lt.elim (fun e => mem_insert.mpr (.inl e.symm))
        (fun t => mem_insert.mpr (.inr (mem_filter.mpr ⟨sub hx,t⟩)))
    have := card_le_card sub'
    rw [card_insert_of_notMem (by simp [hi']), card_insert_of_notMem (by simp)] at this
    exact Nat.le_of_succ_le_succ this
  constructor
  · refine (cut A I c (· < a) (· ≤ b) ?_).trans (Nat.add_le_add_left dl _)
    intro x y d
    by_cases w : x<a
    · exact Or.inl w
    exact Or.inr (by linarith)
  refine (cut A I c (a < ·) (b ≤ ·) ?_).trans (Nat.add_le_add_left dh _)
  intro x y d
  by_cases w : a<x
  · exact Or.inl w
  exact Or.inr (by linarith)

structure Grid {A B C : RSet} (r : Run A B C) where
  I : RSet
  T : RSet
  sizeI : I.card = 5
  sizeT : T.card = 3
  middle : ∀ b ∈ B, 1 ≤ lo B b → lo B b ≤ 5 → b ∈ I
  shift : ∀ b ∈ I, b ∈ B ∧ lo B b = lo I b + 1
  full : ∀ t ∈ T, ∀ b ∈ I, -t-b ∈ A
  inside : ∀ t ∈ T, t ∈ C ∧ t ≠ r.z 0 ∧ t ≠ r.z 1 ∧ t ≠ r.z 3 ∧ t ≠ r.z 4
  total : (∑ c ∈ C, c) = (∑ t ∈ T, t) + r.z 4 + r.z 3 + r.z 1 + r.z 0

lemma grid (ha : A.card=7) (hb : Good A C B) (hc : Good A B C)
    (r : Run A B C) (ed : Edges A C B) : Nonempty (Grid r) := by
  obtain ⟨l,L,h,H,lt,lim,nl,nh⟩ := ed
  let I := (B.erase l).erase h
  have he := mem_erase.mpr ⟨lt.ne',H⟩
  have si : I.card = 5 := by
    unfold I
    rw [card_erase_of_mem he,card_erase_of_mem L,hb.1]
  have sub : I ⊆ B := (erase_subset _ _).trans (erase_subset _ _)
  have bnd := hb.2.2
  rw [← sum_erase_add _ _ L,← sum_erase_add _ _ he,nh,nl,interchange] at bnd
  have nn : 27 ≤ ∑ c ∈ C, N I A c := by unfold I; omega
  let T := (((C.erase (r.z 0)).erase (r.z 1)).erase (r.z 3)).erase (r.z 4)
  have z0 : r.z 0 ∈ C := r.Z 0
  have z1 : r.z 1 ∈ C.erase (r.z 0) := by simp [r.down.injective.eq_iff,show r.z 1 ∈ C from r.Z 1]
  have z3 : r.z 3 ∈ (C.erase (r.z 0)).erase (r.z 1) := by
    simp [r.down.injective.eq_iff,show r.z 3 ∈ C from r.Z 3]
  have z4 : r.z 4 ∈ ((C.erase (r.z 0)).erase (r.z 1)).erase (r.z 3) := by
    simp [r.down.injective.eq_iff,show r.z 4 ∈ C from r.Z 4]
  have st : T.card = 3 := by
    unfold T
    rw [card_erase_of_mem z4,card_erase_of_mem z3,card_erase_of_mem z1,card_erase_of_mem z0,hc.1]
  obtain ⟨s,k,_⟩ := shape ha hb.1 hc r
  have bounds (i) := trim I sub L H (by simp [I]) (by simp [I])
    (lim _ (r.Y i)).1 (lim _ (r.Y i)).2 (r.Y i) (a:=r.x i) (A:=A)
    (c:=r.z i) (by unfold Run.z; ring)
  have high (i) : N I A (r.z i) ≤ 10-2*i.val := by
    have := (bounds i).2
    have := ranks (r.X i)
    have := ranks (r.Y i)
    have := s i
    have := hb.1
    omega
  have low (i) : N I A (r.z i) ≤ 2+2*i.val := by
    have := (bounds i).1
    have := s i
    omega
  rw [← sum_erase_add _ _ z0,← sum_erase_add _ _ z1,← sum_erase_add _ _ z3,
      ← sum_erase_add _ _ z4] at nn
  have need : 15 ≤ ∑ t ∈ T, N I A t := by
    have := low 0
    have := low 1
    have := high 3
    have := high 4
    unfold T
    omega
  refine ⟨⟨I,T,si,st,?_,?_,?_,?_,?_⟩⟩
  · intro b db u v
    have ll : lo B l = 0 := by
      apply card_eq_zero.mpr
      exact filter_eq_empty_iff.mpr fun x hx => not_lt.mpr (lim x hx).1
    have hh : hi B h = 0 := by
      apply card_eq_zero.mpr
      exact filter_eq_empty_iff.mpr fun x hx => not_lt.mpr (lim x hx).2
    have := ranks H
    have := hb.1
    exact mem_erase.mpr ⟨by rintro rfl; omega,mem_erase.mpr ⟨by rintro rfl; omega,db⟩⟩
  · intro b db
    have e := mem_erase.mp db
    have f := mem_erase.mp e.2
    have bl := (lim b f.2).1.lt_of_ne f.1.symm
    have bh := (lim b f.2).2.lt_of_ne e.1
    have eq : B.filter (· < b) = insert l (I.filter (· < b)) := by
      ext x
      simp only [I,mem_filter,mem_insert,mem_erase]
      grind
    exact ⟨f.2,by unfold lo; rw [eq,card_insert_of_notMem (by simp [I])]⟩
  · intro t ht b db
    have le : ∑ u ∈ T.erase t, N I A u ≤ ∑ _u ∈ T.erase t, I.card :=
      sum_le_sum fun _ _ => card_filter_le _ _
    rw [sum_const,smul_eq_mul,card_erase_of_mem ht,si,st] at le
    rw [← sum_erase_add _ _ ht] at need
    have eq : I.filter (fun b => ∃ a ∈ A, t+b+a=0) = I :=
      eq_of_subset_of_card_le (filter_subset _ _) (show I.card ≤ N I A t by omega)
    obtain ⟨_,a,am,e⟩ := mem_filter.mp (eq.symm ▸ db : b ∈ I.filter (fun b => ∃ a ∈ A, t+b+a=0))
    rwa [show -t-b=a by linarith]
  · intro t ht
    simp only [T,mem_erase] at ht
    tauto
  · rw [← sum_erase_add _ _ z0,← sum_erase_add _ _ z1,← sum_erase_add _ _ z3,
      ← sum_erase_add _ _ z4]


structure Listing (S : RSet) (n : ℕ) where
  f : Fin n → ℝ
  mem : ∀ i, f i ∈ S
  rank : ∀ i, lo S (f i) = i.val
  inc : StrictMono f
  total : (∑ x ∈ S, x) = ∑ i, f i

lemma listed {n : ℕ} (h : A.card=n) (pos : 0<n) : Nonempty (Listing A n) := by
  let f := A.orderEmbOfFin h
  have mem (i) : f i ∈ A := orderEmbOfFin_mem _ _ _
  have seq : StrictMono (fun i => lo A (f i)) := fun i j t => monoLo (mem i) (f.strictMono t)
  refine ⟨⟨f,mem,?_,f.strictMono,?_⟩⟩
  · intro i
    have l := ramp _ seq (show (⟨0,pos⟩ : Fin n) ≤ i by exact Nat.zero_le _)
    have t := ramp _ seq (show i ≤ (⟨n-1,by omega⟩ : Fin n) by change i.val ≤ n-1; omega)
    have := ranks (mem ⟨n-1,by omega⟩)
    dsimp only at l t
    omega
  have eq : univ.image f = A := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun i _ => mem i) (by rw [card_image_of_injective _ f.injective,card_univ,
      Fintype.card_fin,h])
  calc
    _ = ∑ x ∈ univ.image f, x := by rw [eq]
    _ = _ := sum_image f.injective.injOn

variable {r : Run A B C}

lemma table (g : Grid r) (ha : A.card=7) (α : Listing A 7)
    (β : Listing g.I 5) (τ : Listing g.T 3)
    (i : Fin 3) (j : Fin 5) (k : Fin 7) (e : i.val+j.val+k.val=6) :
    α.f k + β.f j + τ.f i = 0 := by
  let F := fun i j => -τ.f i-β.f j
  have mem (i j) : F i j ∈ A := g.full _ (τ.mem i) _ (β.mem j)
  have d₁ (j) : StrictMono (fun i => hi A (F i j)) := by
    intro i u lt
    have h : F u j < F i j := by unfold F; linarith [τ.inc lt]
    have := monoLo (mem u j) h
    have := ranks (mem i j)
    have := ranks (mem u j)
    dsimp
    omega
  have d₂ (i) : StrictMono (fun j => hi A (F i j)) := by
    intro j u lt
    have h : F i u < F i j := by unfold F; linarith [β.inc lt]
    have := monoLo (mem i u) h
    have := ranks (mem i j)
    have := ranks (mem i u)
    dsimp
    omega
  have z := ramp _ (d₁ 0) (show 0 ≤ i by omega)
  have y := ramp _ (d₂ i) (show 0 ≤ j by omega)
  have x := ramp _ (d₂ i) (show j ≤ 4 by omega)
  have w := ramp _ (d₁ 4) (show i ≤ 2 by omega)
  have := ranks (mem 2 4)
  have := ranks (mem i j)
  have eq : α.f k = F i j := same (α.mem k) (mem i j) (by rw [α.rank]; omega)
  rw [eq]
  unfold F
  ring


lemma spacing (g : Grid r) (ha : A.card=7) (α : Listing A 7)
    (β : Listing g.I 5) (τ : Listing g.T 3) :
    τ.f 0 + τ.f 2 = 2*τ.f 1 ∧
    ∃ d, ∀ i, α.f i = α.f 0 + (i.val:ℝ)*d := by
  have h := table g ha α β τ
  have t : τ.f 0 + τ.f 2 = 2*τ.f 1 := by
    linarith only [h 0 1 5 (by decide),h 1 1 4 (by decide),h 1 0 5 (by decide),h 2 0 4 (by decide)]
  let d := τ.f 1 - τ.f 0
  have d₀ : α.f 1 = α.f 0 + d := by unfold d; linarith only [t,h 1 4 1 (by decide),h 2 4 0 (by decide)]
  have d₁ : α.f 2 = α.f 1 + d := by unfold d; linarith only [h 0 4 2 (by decide),h 1 4 1 (by decide)]
  have d₂ : α.f 3 = α.f 2 + d := by unfold d; linarith only [h 0 3 3 (by decide),h 1 3 2 (by decide)]
  have d₃ : α.f 4 = α.f 3 + d := by unfold d; linarith only [h 0 2 4 (by decide),h 1 2 3 (by decide)]
  have d₄ : α.f 5 = α.f 4 + d := by unfold d; linarith only [h 0 1 5 (by decide),h 1 1 4 (by decide)]
  have d₅ : α.f 6 = α.f 5 + d := by unfold d; linarith only [h 0 0 6 (by decide),h 1 0 5 (by decide)]
  refine ⟨t,d,fun i => ?_⟩
  fin_cases i
  · change α.f 0 = α.f 0 + ((0:ℕ):ℝ)*d; push_cast; ring
  · change α.f 1 = α.f 0 + ((1:ℕ):ℝ)*d; push_cast; linarith
  · change α.f 2 = α.f 0 + ((2:ℕ):ℝ)*d; push_cast; linarith
  · change α.f 3 = α.f 0 + ((3:ℕ):ℝ)*d; push_cast; linarith
  · change α.f 4 = α.f 0 + ((4:ℕ):ℝ)*d; push_cast; linarith
  · change α.f 5 = α.f 0 + ((5:ℕ):ℝ)*d; push_cast; linarith
  · change α.f 6 = α.f 0 + ((6:ℕ):ℝ)*d; push_cast; linarith

lemma median (hc : C.card=7) (g : Grid r) (τ : Listing g.T 3)
    (e : r.z 2 = τ.f 1) : lo C (r.z 2) = 3 := by
  have l := g.inside _ (τ.mem 0)
  have h := g.inside _ (τ.mem 2)
  have a : 3 ≤ lo C (r.z 2) := by
    have s : ({τ.f 0,r.z 3,r.z 4} : RSet) ⊆ C.filter (· < r.z 2) := by
      refine insert_subset (mem_filter.mpr ⟨l.1,by rw [e]; exact τ.inc (by decide)⟩) ?_
      exact insert_subset (mem_filter.mpr ⟨r.Z 3,r.down (by decide)⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨r.Z 4,r.down (by decide)⟩))
    have := card_le_card s
    simpa [lo,l.2.2.2.1,l.2.2.2.2,r.down.injective.eq_iff] using this
  have b : 3 ≤ hi C (r.z 2) := by
    have s : ({τ.f 2,r.z 0,r.z 1} : RSet) ⊆ C.filter (r.z 2 < ·) := by
      refine insert_subset (mem_filter.mpr ⟨h.1,by rw [e]; exact τ.inc (by decide)⟩) ?_
      exact insert_subset (mem_filter.mpr ⟨r.Z 0,r.down (by decide)⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨r.Z 1,r.down (by decide)⟩))
    have := card_le_card s
    simpa [hi,h.2.1,h.2.2.1,r.down.injective.eq_iff] using this
  have := ranks (show r.z 2 ∈ C from r.Z 2)
  omega


lemma center (ha : A.card=7) (hb : Good A C B) (hc : Good A B C)
    (r : Run A B C) (ed : Edges A C B)
    (α : Listing A 7) (μ : Listing B 7) (ν : Listing C 7) :
    (∑ a ∈ A, a) = 7 * α.f 3 ∧ (∑ c ∈ C, c) = 7 * ν.f 3 ∧
    α.f 3 + μ.f 3 + ν.f 3 = 0 := by
  obtain ⟨g⟩ := grid ha hb hc r ed
  obtain ⟨β⟩ := listed g.sizeI (by decide)
  obtain ⟨τ⟩ := listed g.sizeT (by decide)
  obtain ⟨step,d,ap⟩ := spacing g ha α β τ
  obtain ⟨sr,s0,_⟩ := shape ha hb.1 hc r
  have loc (i : Fin 5) : r.x i = α.f 0 + ((lo A (r.x 0) : ℝ) + i.val)*d := by
    let j : Fin 7 := ⟨lo A (r.x i),by have := ranks (r.X i); omega⟩
    have e : r.x i = α.f j := same (r.X i) (α.mem j) (α.rank j).symm
    calc
      r.x i = α.f 0 + (j.val:ℝ)*d := e.trans (ap j)
      _ = _ := by rw [show j.val = lo A (r.x 0) + i.val from (sr i).1,Nat.cast_add]
  have mid : r.z 2 = τ.f 1 := by
    have m := sr 2
    let k : Fin 7 := ⟨lo A (r.x 2),by omega⟩
    let j : Fin 5 := ⟨lo B (r.y 2)-1,by omega⟩
    have t := table g ha α β τ 1 j k (by
      change 1+(lo B (r.y 2)-1)+lo A (r.x 2)=6
      omega)
    have ex : α.f k = r.x 2 := same (α.mem k) (r.X 2) (α.rank k)
    have ey : β.f j = r.y 2 := by
      have h := g.shift _ (β.mem j)
      apply same h.1 (r.Y 2)
      rw [h.2,β.rank]
      change lo B (r.y 2) - 1 + 1 = _
      omega
    rw [ex,ey] at t
    unfold Run.z
    linarith
  have mc : ν.f 3 = r.z 2 := same (ν.mem 3) (r.Z 2)
    ((ν.rank 3).trans (median hc.1 g τ mid).symm)
  have mb : μ.f 3 = β.f 2 := by
    have h := g.shift _ (β.mem 2)
    apply same (μ.mem 3) h.1
    rw [μ.rank,h.2,β.rank]
    decide
  refine ⟨?_,?_,?_⟩
  · rw [α.total]
    have ap_sum : (∑ i, α.f i) = ∑ i : Fin 7, (α.f 0 + (i.val:ℝ)*d) := sum_congr rfl (fun i _ => ap i)
    rw [ap_sum, ap 3]
    norm_num [Fin.sum_univ_succ]
    ring
  · obtain ⟨k,m,f⟩ := r.aff
    rw [g.total,τ.total,mc]
    have pair : r.z 4 + r.z 3 + r.z 1 + r.z 0 = 4 * r.z 2 := by
      unfold Run.z
      simp only [f]
      rw [loc 0,loc 4,loc 3,loc 1,loc 2]
      norm_num
      ring
    have total : ∑ i, τ.f i = 3 * τ.f 1 := by
      simp [Fin.sum_univ_succ]
      linarith
    linarith only [pair,total,mid]
  rw [mc,mid,mb]
  exact table g ha α β τ 1 2 3 (by decide)

def Nonzero (A B C : RSet) := (∑ a ∈ A, a) + (∑ b ∈ B, b) + ∑ c ∈ C, c ≠ 0

lemma exclusive (ha : A.card=7) (hb : Good A C B) (hc : Good A B C)
    (nz : Nonzero A B C) (r : Run A B C) (s : Run A C B) : False := by
  obtain ⟨α⟩ := listed ha (by decide)
  obtain ⟨β⟩ := listed hb.1 (by decide)
  obtain ⟨γ⟩ := listed hc.1 (by decide)
  obtain ⟨a,c,t⟩ := center ha hb hc r (shape ha hc.1 hb s).2.2 α β γ
  obtain ⟨_,b,_⟩ := center ha hc hb s (shape ha hb.1 hc r).2.2 α γ β
  exact nz (by linarith)

lemma Run.flip (r : Run A B C) : Nonempty (Run B A C) := by
  refine ⟨⟨r.y,r.x,r.Y,r.X,fun i => ?_,r.my,r.mx,?_⟩⟩
  · rw [show -r.y i-r.x i = -r.x i-r.y i by ring]
    exact r.Z i
  obtain ⟨k,m,f⟩ := r.aff
  have nk : k ≠ 0 := by
    intro e
    have := r.my (show 0 < 1 by decide)
    rw [f,f,e] at this
    simp at this
  refine ⟨k⁻¹,-(k⁻¹*m),fun i => ?_⟩
  rw [f,mul_add,← mul_assoc,inv_mul_cancel₀ nk]
  ring


def hits (p t : Pt) := t.2-t.1*p.1+p.2=0
def cells (A B C : RSet) (p : Pt) := (A ×ˢ B).filter fun t =>
  (∃ c ∈ C, t.1+t.2+c=0) ∧ hits p t
def rich (A B C : RSet) (p : Pt) : Prop :=
  p.1 ≠ 0 ∧ p.1 ≠ -1 ∧ 5 ≤ (cells A B C p).card

variable {f g : Pt → ℝ} {p q : Pt}
def Frame (f g : Pt → ℝ) : Prop := ∀ t u, f t = f u → g t = g u → t = u

structure Witness (A B C : RSet) (f g : Pt → ℝ) (p : Pt) (D : Finset Pt) where
  run : Run A B C
  pt : Fin 5 → Pt
  x : ∀ i, f (pt i) = run.x i
  y : ∀ i, g (pt i) = run.y i
  onLine : ∀ i, hits p (pt i)
  allPts : ∀ t ∈ D, ∃ i, pt i = t

lemma makeWitness (ha : A.card=7) (hb : B.card=7) (hc : Good A B C) (fg : Frame f g)
    (D : Finset Pt) (many : 5 ≤ D.card)
    (inc : ∀ t ∈ D, hits p t ∧ f t ∈ A ∧ g t ∈ B ∧ -f t-g t ∈ C)
    (aff : ∃ k m : ℝ, 0 < k ∧ ∀ t ∈ D, g t = k*f t+m) :
    Nonempty (Witness A B C f g p D) := by
  obtain ⟨k,m,pos,line⟩ := aff
  have inj : Set.InjOn f D := by
    intro t ht u hu e
    exact fg t u e (by rw [line t ht,line u hu,e])
  let E := D.image f
  have ec : E.card = D.card := card_image_of_injOn inj
  let v : Fin 5 → Fin E.card := fun i => ⟨i.val,by omega⟩
  let x := fun i => E.orderEmbOfFin rfl (v i)
  have hx (i) : ∃ t ∈ D, f t = x i := mem_image.mp (orderEmbOfFin_mem E rfl (v i))
  let t := fun i => Classical.choose (hx i)
  have ht (i) : t i ∈ D := (Classical.choose_spec (hx i)).1
  have eq (i) : f (t i) = x i := (Classical.choose_spec (hx i)).2
  have mx : StrictMono x := fun i j lt => (E.orderEmbOfFin rfl).strictMono (show v i < v j from lt)
  have my : StrictMono (fun i => g (t i)) := by
    intro i j lt
    dsimp only
    rw [line _ (ht i),line _ (ht j),eq,eq]
    exact add_lt_add_left (mul_lt_mul_of_pos_left (mx lt) pos) _
  let r : Run A B C := {
    x := x
    y := fun i => g (t i)
    X := fun i => (eq i) ▸ (inc _ (ht i)).2.1
    Y := fun i => (inc _ (ht i)).2.2.1
    Z := fun i => by rw [← eq]; exact (inc _ (ht i)).2.2.2
    mx := mx
    my := my
    aff := ⟨k,m,fun i => (line _ (ht i)).trans (by rw [eq])⟩ }
  refine ⟨⟨r,t,eq,fun _ => rfl,fun i => (inc _ (ht i)).1,?_⟩⟩
  have size : D.card = 5 := by
    by_contra ne
    let j : Fin E.card := ⟨5,by omega⟩
    obtain ⟨u,hu,fu⟩ := mem_image.mp (orderEmbOfFin_mem E rfl j)
    have fx : r.x 4 < f u := by
      rw [fu]
      exact (E.orderEmbOfFin rfl).strictMono (show v 4 < j by exact (by decide : (4:ℕ)<5))
    have gy : r.y 4 < g u := by
      change g (t 4) < _
      rw [line _ (ht 4),line _ hu,eq]
      exact add_lt_add_left (mul_lt_mul_of_pos_left fx pos) _
    obtain ⟨_,ua,ub,uc⟩ := inc u hu
    have low := hc.2.1 _ uc
    have up := upperCap (A:=A) ub (a:=f u) (c:=-f u-g u) (by ring)
    have := ranks ua
    have := ranks ub
    have := monoLo (r.X 4) fx
    have := monoLo (r.Y 4) gy
    obtain ⟨s,o,_⟩ := shape ha hb hc r
    have := s 4
    omega
  have full : univ.image t = D := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => ht i) ?_
    have it : Function.Injective t := fun i j e =>
      mx.injective (by rw [← eq,← eq,e])
    rw [card_image_of_injective _ it,card_univ,Fintype.card_fin,size]
  intro u hu
  rw [← full] at hu
  obtain ⟨i,_,e⟩ := mem_image.mp hu
  exact ⟨i,e⟩


lemma uniqueLine {t u : Pt} (ne : t ≠ u) (a : hits p t) (b : hits p u)
    (c : hits q t) (d : hits q u) : p = q := by
  unfold hits at *
  have e : t.1 ≠ u.1 := by
    intro h
    rw [h] at a
    exact ne (Prod.ext h (by linarith))
  have m : p.1=q.1 := by
    have t0 : (t.1-u.1)*(p.1-q.1)=0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp t0).resolve_left (sub_ne_zero.mpr e))
  rw [m] at a
  exact Prod.ext m (by linarith)

variable {D E : Finset Pt}

lemma label_unique (ha : A.card=7) (hb : B.card=7) (hc : Good A B C)
    (fg : Frame f g) (w : Witness A B C f g p D) (v : Witness A B C f g q E)
    (key : lo A (w.run.x 0) = lo A (v.run.x 0)) : p=q := by
  obtain ⟨s,t,_⟩ := shape ha hb hc w.run
  obtain ⟨u,z,_⟩ := shape ha hb hc v.run
  have eq (i) : w.pt i = v.pt i := by
    have := s i
    have := u i
    apply fg
    · rw [w.x,v.x]
      exact same (w.run.X i) (v.run.X i) (by omega)
    rw [w.y,v.y]
    exact same (w.run.Y i) (v.run.Y i) (by omega)
  have ne : w.pt 0 ≠ w.pt 1 := by
    intro e
    have h := w.run.mx (show 0 < 1 by decide)
    rw [← w.x,← w.x,e] at h
    exact lt_irrefl _ h
  exact uniqueLine ne (w.onLine 0) (w.onLine 1)
    (by rw [eq]; exact v.onLine 0) (by rw [eq]; exact v.onLine 1)

lemma shared (ha : A.card=7) (hb : B.card=7) (hc : Good A B C)
    (fg : Frame f g) (w : Witness A B C f g p D) (v : Witness A B C f g q E)
    (t : Pt) (td : t ∈ D) (te : t ∈ E) : p=q := by
  obtain ⟨i,ei⟩ := w.allPts t td
  obtain ⟨j,ej⟩ := v.allPts t te
  obtain ⟨s,k,_⟩ := shape ha hb hc w.run
  obtain ⟨u,l,_⟩ := shape ha hb hc v.run
  have sx := s i
  have ux := u j
  rw [← w.x,← w.y,ei] at sx
  rw [← v.x,← v.y,ej] at ux
  exact label_unique ha hb hc fg w v (by omega)

def Bound (P : Pt → Prop) (U : Pt → Finset Pt) :=
  (∀ Q : Finset Pt, (∀ p ∈ Q, P p) → Q.card ≤ 3) ∧
  (∀ p q, P p → P q → ∀ t ∈ U p, t ∈ U q → p=q)

lemma batch (ha : A.card=7) (hb : B.card=7) (hc : Good A B C)
    (fg : Frame f g) (P : Pt → Prop) (U : Pt → Finset Pt)
    (all : ∀ p, P p → Nonempty (Witness A B C f g p (U p))) : Bound P U := by
  constructor
  · intro Q q
    let w (p) (hp : p ∈ Q) := Classical.choice (all p (q p hp))
    let key (p : Q) := lo A ((w p.val p.property).run.x 0)
    have le : Q.card ≤ (range 3).card := by
      rw [← card_attach (s:=Q)]
      apply card_le_card_of_injOn key
      · intro p _
        have := (shape ha hb hc (w p.val p.property).run).2.1
        change key p ∈ range 3
        rw [mem_range]
        unfold key
        omega
      intro p _ v _ h
      exact Subtype.ext (label_unique ha hb hc fg (w p.val p.property) (w v.val v.property) h)
    simpa using le
  intro p q hp hq t tp tq
  exact shared ha hb hc fg (Classical.choice (all p hp)) (Classical.choice (all q hq)) t tp tq


def firstCoord (t : Pt) := t.1
def secondCoord (t : Pt) := t.2
def thirdCoord (t : Pt) := -t.1-t.2

lemma xy : Frame firstCoord secondCoord := fun _ _ => Prod.ext
lemma xz : Frame firstCoord thirdCoord := by
  intro t u a c
  unfold firstCoord at a
  unfold thirdCoord at c
  exact Prod.ext a (by linarith)
lemma yz : Frame secondCoord thirdCoord := by
  intro t u a c
  unfold secondCoord at a
  unfold thirdCoord at c
  exact Prod.ext (by linarith) a

lemma split (ha : Good B C A) (hb : Good C A B) (hc : Good A B C) (hp : rich A B C p) :
    Nonempty (Witness A B C firstCoord secondCoord p (cells A B C p)) ∨
    Nonempty (Witness A C B firstCoord thirdCoord p (cells A B C p)) ∨
    Nonempty (Witness B C A secondCoord thirdCoord p (cells A B C p)) := by
  have base (t) (ht : t ∈ cells A B C p) :
      hits p t ∧ t.1 ∈ A ∧ t.2 ∈ B ∧ -t.1-t.2 ∈ C := by
    obtain ⟨h,⟨c,cC,e⟩,w⟩ := mem_filter.mp ht
    obtain ⟨x,y⟩ := mem_product.mp h
    exact ⟨w,x,y,by rwa [show -t.1-t.2=c by linarith]⟩
  rcases hp with ⟨n,m,sz⟩
  rcases lt_or_gt_of_ne n with neg | pos
  · rcases lt_or_gt_of_ne m with small | big
    · right; left
      refine makeWitness ha.1 hc.1 hb.flip xz _ sz ?_
        ⟨-1-p.1,p.2,by linarith,?_⟩
      · intro t ht
        obtain ⟨w,x,y,z⟩ := base t ht
        exact ⟨w,x,z,by unfold firstCoord thirdCoord; rwa [show -t.1-(-t.1-t.2)=t.2 by ring]⟩
      intro t ht
      have e := (base t ht).1
      unfold hits at e
      unfold firstCoord thirdCoord
      linarith
    right; right
    refine makeWitness hb.1 hc.1 ha yz _ sz ?_
      ⟨(-1-p.1)/p.1, -p.2/p.1,div_pos_of_neg_of_neg (by linarith) neg,?_⟩
    · intro t ht
      obtain ⟨w,x,y,z⟩ := base t ht
      exact ⟨w,y,z,by unfold secondCoord thirdCoord; rwa [show -t.2-(-t.1-t.2)=t.1 by ring]⟩
    intro t ht
    have e := (base t ht).1
    unfold hits at e
    unfold secondCoord thirdCoord
    rw [div_mul_eq_mul_div,← add_div,eq_div_iff n]
    linarith
  left
  refine makeWitness ha.1 hb.1 hc xy _ sz base ⟨p.1,-p.2,pos,?_⟩
  intro t ht
  have e := (base t ht).1
  unfold hits at e
  unfold firstCoord secondCoord
  linarith

theorem additive_bound (ha : Good B C A) (hb : Good C A B) (hc : Good A B C)
    (nz : Nonzero A B C) : Bound (rich A B C) (cells A B C) := by
  have nB : Nonzero B A C := by unfold Nonzero; rw [add_comm (∑ b ∈ B, b)]; exact nz
  have nC : Nonzero C A B := by
    unfold Nonzero
    rw [add_assoc,add_comm (∑ c ∈ C, c)]
    exact nz
  by_cases w : Nonempty (Run A B C)
  · obtain ⟨r⟩ := w
    refine batch ha.1 hb.1 hc xy _ _ ?_
    intro p hp
    rcases split ha hb hc hp with a|b|c
    · exact a
    · obtain ⟨b⟩ := b
      exact (exclusive ha.1 hb.flip hc nz r b.run).elim
    obtain ⟨c⟩ := c
    exact (exclusive hb.1 ha hc.flip nB (Classical.choice r.flip) c.run).elim
  by_cases v : Nonempty (Run A C B)
  · obtain ⟨r⟩ := v
    refine batch ha.1 hc.1 hb.flip xz _ _ ?_
    intro p hp
    rcases split ha hb hc hp with a|b|c
    · obtain ⟨a⟩ := a
      exact (w ⟨a.run⟩).elim
    · exact b
    obtain ⟨c⟩ := c
    exact (exclusive hc.1 ha.flip hb nC (Classical.choice r.flip) (Classical.choice c.run.flip)).elim
  refine batch hb.1 hc.1 ha yz _ _ ?_
  intro p hp
  rcases split ha hb hc hp with a|b|c
  · obtain ⟨a⟩ := a
    exact (w ⟨a.run⟩).elim
  · obtain ⟨b⟩ := b
    exact (v ⟨b.run⟩).elim
  exact c

theorem additive_exclusion : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro A B C u d U P nz ha hb hc
  have bd := additive_bound (A:=A) (B:=B) (C:=C) (weaken u ha) (weaken u hb) (weaken u hc) nz
  rintro (⟨Q,four,h⟩ | ⟨p,q,v,pq,_,_,a,b,_,x,y,_,t,tp,tq,_⟩)
  · have three := bd.1 Q (fun p hp => ⟨(h p hp).1.1,(h p hp).1.2,(h p hp).2⟩)
    omega
  exact pq (bd.2 p q ⟨a.1,a.2,x⟩ ⟨b.1,b.2,y⟩ t tp tq)

end

end GascaAdditive

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := GascaAdditive.additive_exclusion
