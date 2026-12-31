import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
import Mathlib

/-!
# A common slot obstruction for a reciprocal spectrum

If targets and spares share no slot, the two unmarked slots carry
complementary lists of six roots whose pairwise product is constant.
Each secondary axis gives a translation with at least five overlaps.
The translations are distinct. Sorting both lists gives two increasing
partial bijections. Their possible omissions leave 71 layouts, each
described by two positive gaps. Inversion acts on the lists in cyclic
order, up to reversal. For each layout and alignment, either three
matched points are affine or a four-point cross ratio disagrees.
The numerical witnesses are checked by reduction in Lean.

For an axis of constant residues on slots, either all slots contain
a target or a missing slot covers all six targets by spares. In the
first case use closure under splitting and descent by prime powers.
In the second case a finite translation of the target classes has
order at most three unless the modulus divides the product, since
each target class must then contain at least two distinct targets. The common slot supplies the required congruence.

Original degree-seven statement by @thatoneguy006.
-/

/-!
A translation with five hits between two six-element sets identifies
their increasing lists with one term removed on each side. An inverse
map between them is cyclic or anticyclic. The same reasoning works over
any linearly ordered field, but integer arithmetic suffices here.
-/
namespace RigidOverlap
open Finset Function
abbrev I := Fin 6
abbrev J := Fin 5

def skipIndex (x : I) (i : J) : I := x.succAbove i

theorem five {S : Finset ℤ} (f : I → ℤ) (hf : StrictMono f) (sz : S.card = 5)
    (sup : S ⊆ univ.image f) :
    ∃ x : I, (fun j : J => f (skipIndex x j)) = S.orderEmbOfFin sz := by
  let U := univ.image f
  have card : U.card = 6 := by
    unfold U
    rw [card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin]
  have one : (U \ S).card=1 := by rw [card_sdiff_of_subset sup,card,sz]
  obtain ⟨y,hy⟩ := card_eq_one.mp one
  have ym : y∈U := (mem_sdiff.mp (show y∈U \ S by rw [hy];simp)).1
  obtain ⟨x,_,rfl⟩ := mem_image.mp ym
  refine ⟨x,orderEmbOfFin_unique sz ?_ (hf.comp (Fin.strictMono_succAbove x))⟩
  intro i
  by_contra h
  have q : f (skipIndex x i) ∈ U \ S :=
    mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),h⟩
  rw [hy,mem_singleton] at q
  exact Fin.succAbove_ne _ _ (hf.injective q)

theorem ordered {A B : I → ℤ} (a : StrictMono A) (b : StrictMono B) (d : ℤ)
    (ov : 5 ≤ ((univ.image A) ∩ (univ.image fun i => B i + d)).card) :
    ∃ x y : I, ∀ i : J, A (skipIndex x i) = B (skipIndex y i) + d := by
  obtain ⟨S,sub,sz⟩ := Finset.exists_subset_card_eq ov
  obtain ⟨x,hx⟩ := five A a sz (sub.trans inter_subset_left)
  obtain ⟨y,hy⟩ := five (fun i => B i + d)
    (fun _ _ h => add_lt_add_left (b h) _) sz (sub.trans inter_subset_right)
  exact ⟨x,y,congrFun (hx.trans hy.symm)⟩

def rot (o : Bool) (k i : I) : I :=
  ⟨(if o then k.val+i.val else k.val+6-i.val)%6, Nat.mod_lt _ (by decide)⟩

theorem rotation (o : Bool) (i j k : I) :
    rot o k (rot o (if o then rot false 0 k else k) i) = i ∧
    (rot o k i = rot o k j → i = j) := by
  revert o i j k
  decide +kernel

theorem triple (x y z X Y Z D : ℤ) (hx : x*X=D) (hy : y*Y=D) (hz : z*Z=D) :
    (X-Y)*(Y-Z)*(X-Z)*(x*y*z)^2=D^3*(y-x)*(z-y)*(z-x) := by
  have a : (X-Y)*(x*y)=D*(y-x) := by linear_combination y*hx-x*hy
  have b : (Y-Z)*(y*z)=D*(z-y) := by linear_combination z*hy-y*hz
  have c : (X-Z)*(x*z)=D*(z-x) := by linear_combination z*hx-x*hz
  calc
    _ = ((X-Y)*(x*y))*((Y-Z)*(y*z))*((X-Z)*(x*z)) := by ring
    _ = _ := by rw [a,b,c]; ring

set_option maxHeartbeats 800000 in
theorem direction (o : Bool) (m n r : I) (B : I → ℤ) (inc : StrictMono B)
    (h : if o then (B m-B n)*(B n-B r)*(B m-B r)<0
         else 0<(B m-B n)*(B n-B r)*(B m-B r)) :
    rot o (if o then rot false 0 m else m) n <
      rot o (if o then rot false 0 m else m) r := by
  simp only [mul_neg_iff,mul_pos_iff,sub_neg,sub_pos,inc.lt_iff_lt] at h
  cases o <;> simp only [Bool.false_eq_true,if_false,if_true,rot,Fin.lt_def] at * <;> omega

theorem cyclic {A B : I → ℤ} (a : StrictMono A) (b : StrictMono B)
    (D : ℤ) (ne : D ≠ 0) (σ : I → I) (prod : ∀ i, A i * B (σ i) = D) :
    ∃ (o : Bool) (k : I), ∀ i, A i * B (rot o k i) = D := by
  let o := decide (D<0)
  let k := σ 0
  let ρ := fun i : I => rot o (if o then rot false 0 k else k) (σ i)
  have inj : Injective σ := by
    intro i j e
    have q := prod i
    rw [e] at q
    exact a.injective (mul_right_cancel₀ (right_ne_zero_of_mul ((prod j).trans_ne ne))
      (q.trans (prod j).symm))
  have pos (i) : A i ≠ 0 := left_ne_zero_of_mul ((prod i).trans_ne ne)
  have mono : StrictMono ρ := by
    intro i j ij
    by_cases h : i = 0
    · subst i
      have z : ρ 0 = 0 := by
        unfold ρ k
        have u : ∀ (o : Bool) (m : I), rot o (if o then rot false 0 m else m) m = 0 := by decide
        exact u o _
      have ne' : ρ j ≠ ρ 0 := fun eq => ij.ne' (inj ((rotation o _ _ _).2 eq))
      rw [z] at ne' ⊢
      exact Fin.pos_of_ne_zero ne'
    have hi : (0:I) < i := Fin.pos_of_ne_zero h
    have q := triple _ _ _ _ _ _ _ (prod 0) (prod i) (prod j)
    have s := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (pos 0) (pos i)) (pos j))
    have u := sub_pos.mpr (a hi)
    have v := sub_pos.mpr (a ij)
    have w := sub_pos.mpr (a (hi.trans ij))
    change rot o (if o then rot false 0 k else k) (σ i) < rot o (if o then rot false 0 k else k) (σ j)
    refine direction o k (σ i) (σ j) B b ?_
    unfold k
    split
    · next hn =>
      have hnd : D<0 := of_decide_eq_true hn
      have p : D^3<0 := by rw [pow_succ]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ne) hnd
      apply lt_of_mul_lt_mul_right _ s.le
      rw [q,zero_mul]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos p u) v) w
    · next hn =>
      have hpd : 0<D := by simp [o] at hn; omega
      apply lt_of_mul_lt_mul_right _ s.le
      rw [q,zero_mul]
      positivity
  have idn : ρ = id := le_antisymm mono.le_id mono.id_le
  refine ⟨o,k,fun i => ?_⟩
  have eq := (rotation o (σ i) 0 k).1
  change rot o k (ρ i)=σ i at eq
  rw [idn,id_eq] at eq
  rw [eq,prod]

def compatible (x y z w : I) : Bool :=
  [0,1,2,3,4].all fun i : J =>
    [0,1,2,3,4].all fun j : J =>
      decide (skipIndex x i = skipIndex z j → skipIndex w j < skipIndex y i) &&
      decide (skipIndex y i = skipIndex w j → skipIndex x i < skipIndex z j)

theorem fit_compatible {A B : I → ℤ} (a : StrictMono A) (b : StrictMono B)
    {d e : ℤ} (lt : d<e) {x y z w : I}
    (hd : ∀ i : J, A (skipIndex x i) = B (skipIndex y i) + d)
    (he : ∀ i : J, A (skipIndex z i) = B (skipIndex w i) + e) :
    compatible x y z w = true := by
  unfold compatible
  refine List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => ?_
  rw [Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff]
  constructor
  · intro eq
    apply b.lt_iff_lt.mp
    have h := hd i
    rw [eq,he] at h
    omega
  intro eq
  apply a.lt_iff_lt.mp
  rw [hd,he,eq]
  omega

end RigidOverlap

namespace RigidOverlap
abbrev Lin := ℤ × ℤ
abbrev Quad := ℤ × ℤ × ℤ
abbrev Fiv := ℤ × ℤ × ℤ × ℤ × ℤ

def val (w : Lin) (u v : ℤ) : ℤ := w.1*u+w.2*v

def subL (a b : Lin) : Lin := (a.1-b.1,a.2-b.2)

def qmul (a b : Lin) : Quad :=
  (a.1*b.1,a.1*b.2+a.2*b.1,a.2*b.2)

def fmul (a b : Quad) : Fiv :=
  let (p,q,r):=a
  let (x,y,z):=b
  (p*x,p*y+q*x,p*z+q*y+r*x,q*z+r*y,r*z)

def ev (q : Fiv) (u v : ℤ) : ℤ :=
  let (a,b,c,d,e):=q
  a*u^4 + b*u^3*v + c*u^2*v^2 + d*u*v^3 + e*v^4

def small (q r : Fiv) : Bool :=
  let (a,b,c,d,e):=q
  let (x,y,z,h,k):=r
  decide (a≤x ∧ b≤y ∧ c≤z ∧ d≤h ∧ e≤k ∧ (a<x ∨ b<y ∨ c<z ∨ d<h ∨ e<k))

def four (a b c d : Lin) := fmul (qmul a b) (qmul c d)

theorem small_lt {u v : ℤ} (hu : 0<u) (hv : 0<v)
    {q r : Fiv} (lt : small q r) : ev q u v < ev r u v := by
  rcases q with ⟨a,b,c,d,e⟩
  rcases r with ⟨x,y,z,h,k⟩
  simp only [small,decide_eq_true_iff] at lt
  obtain ⟨A,B,C,D,E,K⟩ := lt
  simp only [ev]
  simp only [show ∀ p : ℤ, p*u^3*v=p*(u^3*v) by intro;ring,
    show ∀ p : ℤ, p*u^2*v^2=p*(u^2*v^2) by intro;ring,
    show ∀ p : ℤ, p*u*v^3=p*(u*v^3) by intro;ring]
  have s := mul_le_mul_of_nonneg_right A (show 0≤u^4 by positivity)
  have t := mul_le_mul_of_nonneg_right B (show 0≤u^3*v by positivity)
  have l := mul_le_mul_of_nonneg_right C (show 0≤u^2*v^2 by positivity)
  have m := mul_le_mul_of_nonneg_right D (show 0≤u*v^3 by positivity)
  have n := mul_le_mul_of_nonneg_right E (show 0≤v^4 by positivity)
  rcases K with K|K|K|K|K
  · have := mul_lt_mul_of_pos_right K (show 0<u^4 by positivity)
    omega
  · have := mul_lt_mul_of_pos_right K (show 0<u^3*v by positivity)
    omega
  · have := mul_lt_mul_of_pos_right K (show 0<u^2*v^2 by positivity)
    omega
  · have := mul_lt_mul_of_pos_right K (show 0<u*v^3 by positivity)
    omega
  have := mul_lt_mul_of_pos_right K (show 0<v^4 by positivity)
  omega

theorem ev_four (a b c d : Lin) (u v : ℤ) :
    ev (four a b c d) u v = val a u v * val b u v * val c u v * val d u v := by
  simp only [ev,four,fmul,qmul,val]
  ring

theorem val_sub (a b : Lin) (u v : ℤ) : val (subL a b) u v = val a u v-val b u v := by
  simp only [subL,val]
  ring

theorem inverse_diff {A B C D K : ℤ} (p : A*B=K) (q : C*D=K) :
    (D-B)*(A*C) = K*(A-C) := by linear_combination A*q-C*p

theorem cross {A B : I → ℤ} {K : ℤ} (ne : K≠0) (prod : ∀ i, A i * B i=K)
    (i j k l : I) :
    (A j-A i)*(A l-A k)*(B k-B i)*(B l-B j) =
      (B j-B i)*(B l-B k)*(A k-A i)*(A l-A j) := by
  have nz (i) := left_ne_zero_of_mul ((prod i).trans_ne ne)
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (nz i) (nz j)) (mul_ne_zero (nz k) (nz l)))
  calc
    _ = (A j-A i)*(A l-A k)*((B k-B i)*(A i*A k))*((B l-B j)*(A j*A l)) := by ring
    _ = ((B j-B i)*(A i*A j))*((B l-B k)*(A k*A l))*(A k-A i)*(A l-A j) := by
      simp only [inverse_diff (prod _) (prod _)]
      ring
    _ = _ := by ring

theorem nonlinear {A B : I → ℤ} {K : ℤ} (ne : K≠0) (prod : ∀ i, A i * B i=K)
    (inj : Function.Injective A) :
    (A 1-A 0)*(B 2-B 0) ≠ (B 1-B 0)*(A 2-A 0) := by
  intro bad
  have z : K*(A 1-A 0)*(A 2-A 0)*(A 1-A 2)=0 := by
    linear_combination -A 0*A 1*A 2*bad + A 1*(A 1-A 0)*inverse_diff (prod 0) (prod 2)
      - A 2*(A 2-A 0)*inverse_diff (prod 0) (prod 1)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ne (sub_ne_zero.mpr (inj.ne (by decide))))
    (sub_ne_zero.mpr (inj.ne (by decide)))) (sub_ne_zero.mpr (inj.ne (by decide))) z

def leftQ (X Y : I → Lin) (i j k l : I) : Fiv :=
  four (subL (X j) (X i)) (subL (X l) (X k)) (subL (Y k) (Y i)) (subL (Y l) (Y j))

def witness (X Y : I → Lin) (i j k l : I) : Bool :=
  small (leftQ X Y i j k l) (leftQ Y X i j k l) ||
    small (leftQ Y X i j k l) (leftQ X Y i j k l)

def straight (X Y : I → Lin) : Bool :=
  qmul (subL (X 1) (X 0)) (subL (Y 2) (Y 0)) ==
  qmul (subL (Y 1) (Y 0)) (subL (X 2) (X 0))

theorem xy_eval {A B : I → ℤ} {u v : ℤ} {X Y : I → Lin} {a b : ℤ}
    (xa : ∀ i, A i-a=val (X i) u v) (yb : ∀ i, B i-b=val (Y i) u v)
    (i j k l : I) : ev (leftQ X Y i j k l) u v =
      (A j-A i)*(A l-A k)*(B k-B i)*(B l-B j) := by
  simp only [leftQ,ev_four,val_sub,← xa,← yb]
  ring

theorem q_eval (x y : Lin) (u v : ℤ) :
    let (a,b,c) := qmul x y
    a*u^2+b*u*v+c*v^2 = val x u v * val y u v := by
  simp only [qmul,val]
  ring

theorem witness_false {A B : I → ℤ} {K : ℤ} (ne : K≠0) (prod : ∀ i, A i * B i=K)
    {u v : ℤ} (hu : 0<u) (hv : 0<v) {X Y : I → Lin} {a b : ℤ}
    (xa : ∀ i, A i-a=val (X i) u v) (yb : ∀ i, B i-b=val (Y i) u v)
    (i j k l : I) (h : witness X Y i j k l) : False := by
  have eq := cross ne prod i j k l
  rw [← xy_eval xa yb,← xy_eval yb xa] at eq
  rcases Bool.or_eq_true_iff.mp h with h|h
  · exact (small_lt hu hv h).ne eq
  exact (small_lt hu hv h).ne eq.symm

theorem straight_false {A B : I → ℤ} {K : ℤ} (ne : K≠0) (prod : ∀ i, A i * B i=K)
    (inj : Function.Injective A) {u v : ℤ} {X Y : I → Lin} {a b : ℤ}
    (xa : ∀ i, A i-a=val (X i) u v) (yb : ∀ i, B i-b=val (Y i) u v)
    (h : straight X Y) : False := by
  have hq := eq_of_beq h
  have x := q_eval (subL (X 1) (X 0)) (subL (Y 2) (Y 0)) u v
  have y := q_eval (subL (Y 1) (Y 0)) (subL (X 2) (X 0)) u v
  rw [hq] at x
  have p := x.symm.trans y
  simp only [val_sub,← xa,← yb] at p
  apply nonlinear ne prod inj
  linear_combination p
end RigidOverlap

namespace RigidOverlap
def coord (m : ℕ) (i : I) : Lin :=
  let k := m/64^i.val
  ((k%8:ℕ), ((k/8)%8:ℕ))

def Fits (A B : I → ℤ) (m n : ℕ) : Prop :=
  ∃ u v : ℤ, 0<u ∧ 0<v ∧ (∀ i, A i-A 0=val (coord m i) u v) ∧ (∀ i, B i-B 0=val (coord n i) u v)

/-!
The two positive gaps u and v enter only through those gaps and
their sum. Replace (u,v) by (p+q,q), (p,p+q) or (p,p), with p,q positive.
A certificate gives a quadruple whose cross ratio fails by coefficientwise
comparison. Index 15 selects a collinear triple instead.
-/
abbrev Mode := Fin 3
def bend (m : Mode) (f : Lin) : Lin :=
  if m=0 then (f.1,f.1+f.2)
  else if m=1 then (f.1+f.2,f.2)
  else (f.1+f.2,0)

theorem normal {u v : ℤ} (hu : 0<u) (hv : 0<v) :
    ∃ (m : Mode) (p q : ℤ), 0<p ∧ 0<q ∧ ∀ f, val f u v = val (bend m f) p q := by
  rcases lt_trichotomy v u with h|h|h
  · refine ⟨0,u-v,v,by omega,hv,fun f => ?_⟩
    change val f u v = val (f.1,f.1+f.2) (u-v) v
    simp only [val]
    ring
  · subst v
    refine ⟨2,u,u,hu,hu,fun f => ?_⟩
    change val f u u = val (f.1+f.2,0) u u
    simp only [val]
    ring
  refine ⟨1,u,v-u,hu,by omega,fun f => ?_⟩
  change val f u v = val (f.1+f.2,f.2) u (v-u)
  simp only [val]
  ring

def quadAt (n : ℕ) : I × I × I × I :=
  [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,2,3,4),(0,2,3,5),(0,2,4,5),(0,3,4,5),(1,2,3,4),(1,2,3,5),(1,2,4,5),(1,3,4,5),(2,3,4,5)].getD n (0,0,0,0)

def one (a b code : ℕ) (m : Mode) (o : Bool) (k : I) : Bool :=
  let X := fun i => bend m (coord a i)
  let Y := fun i => bend m (coord b (rot o k i))
  let t := (code / 16^(12*m.val+(if o then 6 else 0)+k.val))%16
  let (i,j,l,r) := quadAt t
  if t=15 then straight X Y else witness X Y i j l r

def coversAll (a b code : ℕ) : Bool :=
  [0,1,2].all fun m : Mode =>
    [false,true].all fun o : Bool =>
      [0,1,2,3,4,5].all fun k : I => one a b code m o k

theorem checked {A B : I → ℤ} {K : ℤ} (ne : K≠0)
    (inj : Function.Injective A) (o : Bool) (k : I)
    (prod : ∀ i, A i * B (rot o k i)=K)
    {a b : ℕ} (h : Fits A B a b) (code : ℕ) (test : coversAll a b code) :
    False := by
  obtain ⟨u,v,hu,hv,xa,yb⟩ := h
  obtain ⟨m,p,q,hp,hq,eval⟩ := normal hu hv
  have cert := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp test m
    (by fin_cases m <;> decide)) o (by cases o <;> decide)) k (by fin_cases k <;> decide)
  let X := fun i => bend m (coord a i)
  let Y := fun i => bend m (coord b (rot o k i))
  have x (i) : A i-A 0=val (X i) p q := (xa i).trans (eval _)
  have y (i) : B (rot o k i)-B 0=val (Y i) p q := (yb _).trans (eval _)
  let t := (code / 16^(12*m.val+(if o then 6 else 0)+k.val))%16
  change (if t=15 then straight X Y else
      witness X Y (quadAt t).1 (quadAt t).2.1 (quadAt t).2.2.1 (quadAt t).2.2.2) = true at cert
  split at cert
  · exact straight_false (B:=fun i => B (rot o k i)) ne prod inj x y cert
  exact witness_false (B:=fun i => B (rot o k i)) ne prod hp hq x y _ _ _ _ cert

/-!
For a pair of translates choose one omitted rank on either side of
each five-point overlap. The compatibility test checks the order at
each common vertex. For every surviving assignment, linear elimination
yields the two positive gaps. A coordinate table is packed in base 64.
The two octal digits specify the coefficients of the two gaps.
-/

set_option maxHeartbeats 5000000 in
lemma allowed0 : ∀ y z w : I, compatible 0 y z w →
    (y,z,w) ∈ ([(0,0,5),(0,1,5)] : List (I × I × I)) := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape0005 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 5 i) + e) :
    Fits A B 13072110080 5436612672 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 1 = B 1 + d := hd 0
  have hd1 : A 2 = B 2 + d := hd 1
  have hd2 : A 3 = B 3 + d := hd 2
  have hd3 : A 4 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 2-A 1,A 1-A 0,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change A 1-A 0 = 0*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 2-A 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 3-A 0 = 2*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 4-A 0 = 3*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 5-A 0 = 4*(A 2-A 1)+1*(A 1-A 0)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change B 1-B 0 = 1*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change B 2-B 0 = 2*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change B 3-B 0 = 3*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change B 4-B 0 = 4*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change B 5-B 0 = 5*(A 2-A 1)+0*(A 1-A 0)
      omega

set_option maxHeartbeats 2000000 in
theorem cert0005 : coversAll 13072110080 5436612672 404012943081148596202684704731659501600 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape0015 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 1 i) = B (skipIndex 5 i) + e) :
    Fits A B 13072110080 14162895424 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 1 = B 1 + d := hd 0
  have hd1 : A 2 = B 2 + d := hd 1
  have hd2 : A 3 = B 3 + d := hd 2
  have hd3 : A 4 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 2-A 1,A 1-A 0,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change A 1-A 0 = 0*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 2-A 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 3-A 0 = 2*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 4-A 0 = 3*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 5-A 0 = 4*(A 2-A 1)+1*(A 1-A 0)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change B 1-B 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change B 2-B 0 = 2*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change B 3-B 0 = 3*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change B 4-B 0 = 4*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change B 5-B 0 = 5*(A 2-A 1)+1*(A 1-A 0)
      omega

set_option maxHeartbeats 2000000 in
theorem cert0015 : coversAll 13072110080 14162895424 382989008592290941022537156919933534240 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
lemma dispatch0 {A B : I → ℤ} (a : StrictMono A) (b : StrictMono B)
    {K : ℤ} (ne : K≠0) (o : Bool) (k : I) (prod : ∀ i, A i * B (rot o k i)=K)
    {d e : ℤ} (lt : d<e) {y z w : I}
    (hd : ∀ i : J, A (skipIndex 0 i) = B (skipIndex y i) + d)
    (he : ∀ i : J, A (skipIndex z i) = B (skipIndex w i) + e) :
    False := by
  have mem := allowed0 y z w (fit_compatible a b lt hd he)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact checked ne a.injective o k prod (shape0005 a b hd he) _ cert0005
  · exact checked ne a.injective o k prod (shape0015 a b hd he) _ cert0015

set_option maxHeartbeats 5000000 in
lemma allowed1 : ∀ y z w : I, compatible 1 y z w →
    (y,z,w) ∈ ([(0,0,5),(0,1,5),(0,2,5),(1,0,5)] : List (I × I × I)) := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape1005 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 1 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 5 i) + e) :
    Fits A B 39112446016 47838728704 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 2 = B 2 + d := hd 1
  have hd2 : A 3 = B 3 + d := hd 2
  have hd3 : A 4 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 1-A 0,A 2-A 1,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change A 2-A 0 = 1*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change A 3-A 0 = 2*(A 1-A 0)+2*(A 2-A 1)
      omega
    · change A 4-A 0 = 3*(A 1-A 0)+3*(A 2-A 1)
      omega
    · change A 5-A 0 = 4*(A 1-A 0)+4*(A 2-A 1)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change B 1-B 0 = 0*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change B 2-B 0 = 1*(A 1-A 0)+2*(A 2-A 1)
      omega
    · change B 3-B 0 = 2*(A 1-A 0)+3*(A 2-A 1)
      omega
    · change B 4-B 0 = 3*(A 1-A 0)+4*(A 2-A 1)
      omega
    · change B 5-B 0 = 4*(A 1-A 0)+5*(A 2-A 1)
      omega

set_option maxHeartbeats 2000000 in
theorem cert1005 : coversAll 39112446016 47838728704 929844328718138676619509762 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape1015 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 1 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 1 i) = B (skipIndex 5 i) + e) :
    Fits A B 39112446016 48929514048 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 2 = B 2 + d := hd 1
  have hd2 : A 3 = B 3 + d := hd 2
  have hd3 : A 4 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 1-A 0,A 2-A 1,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change A 2-A 0 = 1*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change A 3-A 0 = 2*(A 1-A 0)+2*(A 2-A 1)
      omega
    · change A 4-A 0 = 3*(A 1-A 0)+3*(A 2-A 1)
      omega
    · change A 5-A 0 = 4*(A 1-A 0)+4*(A 2-A 1)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change B 1-B 0 = 1*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change B 2-B 0 = 2*(A 1-A 0)+2*(A 2-A 1)
      omega
    · change B 3-B 0 = 3*(A 1-A 0)+3*(A 2-A 1)
      omega
    · change B 4-B 0 = 4*(A 1-A 0)+4*(A 2-A 1)
      omega
    · change B 5-B 0 = 5*(A 1-A 0)+5*(A 2-A 1)
      omega

set_option maxHeartbeats 2000000 in
theorem cert1015 : coversAll 39112446016 48929514048 929830161614239313334109187 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape1025 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 1 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 2 i) = B (skipIndex 5 i) + e) :
    Fits A B 13072109632 14162894912 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 2 = B 2 + d := hd 1
  have hd2 : A 3 = B 3 + d := hd 2
  have hd3 : A 4 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 1 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 1-A 0,A 2-A 1,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change A 2-A 0 = 1*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change A 3-A 0 = 2*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change A 4-A 0 = 3*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change A 5-A 0 = 4*(A 1-A 0)+1*(A 2-A 1)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change B 1-B 0 = 1*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change B 2-B 0 = 2*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change B 3-B 0 = 3*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change B 4-B 0 = 4*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change B 5-B 0 = 5*(A 1-A 0)+1*(A 2-A 1)
      omega

set_option maxHeartbeats 2000000 in
theorem cert1025 : coversAll 13072109632 14162894912 340365443670675020705431148356826235907 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape1105 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 1 i) = B (skipIndex 1 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 5 i) + e) :
    Fits A B 13072109632 13072110080 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 2 = B 2 + d := hd 1
  have hd2 : A 3 = B 3 + d := hd 2
  have hd3 : A 4 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 1-A 0,A 2-A 1,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change A 2-A 0 = 1*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change A 3-A 0 = 2*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change A 4-A 0 = 3*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change A 5-A 0 = 4*(A 1-A 0)+1*(A 2-A 1)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change B 1-B 0 = 0*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change B 2-B 0 = 1*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change B 3-B 0 = 2*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change B 4-B 0 = 3*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change B 5-B 0 = 4*(A 1-A 0)+1*(A 2-A 1)
      omega

set_option maxHeartbeats 2000000 in
theorem cert1105 : coversAll 13072109632 13072110080 404012943081767566222336400075498979330 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
lemma dispatch1 {A B : I → ℤ} (a : StrictMono A) (b : StrictMono B)
    {K : ℤ} (ne : K≠0) (o : Bool) (k : I) (prod : ∀ i, A i * B (rot o k i)=K)
    {d e : ℤ} (lt : d<e) {y z w : I}
    (hd : ∀ i : J, A (skipIndex 1 i) = B (skipIndex y i) + d)
    (he : ∀ i : J, A (skipIndex z i) = B (skipIndex w i) + e) :
    False := by
  have mem := allowed1 y z w (fit_compatible a b lt hd he)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact checked ne a.injective o k prod (shape1005 a b hd he) _ cert1005
  · exact checked ne a.injective o k prod (shape1015 a b hd he) _ cert1015
  · exact checked ne a.injective o k prod (shape1025 a b hd he) _ cert1025
  · exact checked ne a.injective o k prod (shape1105 a b hd he) _ cert1105

set_option maxHeartbeats 5000000 in
lemma allowed2 : ∀ y z w : I, compatible 2 y z w →
    (y,z,w) ∈ ([(0,0,5),(0,1,5),(0,2,5),(0,3,5),(1,0,5),(2,0,5)] : List (I × I × I)) := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape2005 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 2 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 5 i) + e) :
    Fits A B 30386196544 39112446464 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 3 = B 3 + d := hd 2
  have hd3 : A 4 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 1-A 0,A 2-A 1,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change A 2-A 0 = 1*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change A 3-A 0 = 2*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change A 4-A 0 = 3*(A 1-A 0)+2*(A 2-A 1)
      omega
    · change A 5-A 0 = 4*(A 1-A 0)+3*(A 2-A 1)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change B 1-B 0 = 0*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change B 2-B 0 = 1*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change B 3-B 0 = 2*(A 1-A 0)+2*(A 2-A 1)
      omega
    · change B 4-B 0 = 3*(A 1-A 0)+3*(A 2-A 1)
      omega
    · change B 5-B 0 = 4*(A 1-A 0)+4*(A 2-A 1)
      omega

set_option maxHeartbeats 2000000 in
theorem cert2005 : coversAll 30386196544 39112446464 340365443671603626887525077960739532802 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape2015 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 2 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 1 i) = B (skipIndex 5 i) + e) :
    Fits A B 30386196544 40203231808 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 3 = B 3 + d := hd 2
  have hd3 : A 4 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 1-A 0,A 2-A 1,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change A 2-A 0 = 1*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change A 3-A 0 = 2*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change A 4-A 0 = 3*(A 1-A 0)+2*(A 2-A 1)
      omega
    · change A 5-A 0 = 4*(A 1-A 0)+3*(A 2-A 1)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change B 1-B 0 = 1*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change B 2-B 0 = 2*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change B 3-B 0 = 3*(A 1-A 0)+2*(A 2-A 1)
      omega
    · change B 4-B 0 = 4*(A 1-A 0)+3*(A 2-A 1)
      omega
    · change B 5-B 0 = 5*(A 1-A 0)+4*(A 2-A 1)
      omega

set_option maxHeartbeats 2000000 in
theorem cert2015 : coversAll 30386196544 40203231808 340365443671603626887525130737297666819 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape2025 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 2 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 2 i) = B (skipIndex 5 i) + e) :
    Fits A B 39112450624 48929514048 := by
  have hA1 : A 1 < A 2 := _a (by decide)
  have hA2 : A 2 < A 3 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 3 = B 3 + d := hd 2
  have hd3 : A 4 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 1 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 2-A 1,A 3-A 2,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 2-A 1)+0*(A 3-A 2)
      omega
    · change A 1-A 0 = 1*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change A 2-A 0 = 2*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change A 3-A 0 = 2*(A 2-A 1)+2*(A 3-A 2)
      omega
    · change A 4-A 0 = 3*(A 2-A 1)+3*(A 3-A 2)
      omega
    · change A 5-A 0 = 4*(A 2-A 1)+4*(A 3-A 2)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 2-A 1)+0*(A 3-A 2)
      omega
    · change B 1-B 0 = 1*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change B 2-B 0 = 2*(A 2-A 1)+2*(A 3-A 2)
      omega
    · change B 3-B 0 = 3*(A 2-A 1)+3*(A 3-A 2)
      omega
    · change B 4-B 0 = 4*(A 2-A 1)+4*(A 3-A 2)
      omega
    · change B 5-B 0 = 5*(A 2-A 1)+5*(A 3-A 2)
      omega

set_option maxHeartbeats 2000000 in
theorem cert2025 : coversAll 39112450624 48929514048 14913308910983083810616381456 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape2035 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 2 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 3 i) = B (skipIndex 5 i) + e) :
    Fits A B 13072080960 14162862144 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA2 : A 2 < A 3 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 3 = B 3 + d := hd 2
  have hd3 : A 4 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 1 = B 1 + e := he 1
  have he2 : A 2 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 1-A 0,A 3-A 2,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(A 3-A 2)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(A 3-A 2)
      omega
    · change A 2-A 0 = 2*(A 1-A 0)+0*(A 3-A 2)
      omega
    · change A 3-A 0 = 2*(A 1-A 0)+1*(A 3-A 2)
      omega
    · change A 4-A 0 = 3*(A 1-A 0)+1*(A 3-A 2)
      omega
    · change A 5-A 0 = 4*(A 1-A 0)+1*(A 3-A 2)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(A 3-A 2)
      omega
    · change B 1-B 0 = 1*(A 1-A 0)+0*(A 3-A 2)
      omega
    · change B 2-B 0 = 2*(A 1-A 0)+0*(A 3-A 2)
      omega
    · change B 3-B 0 = 3*(A 1-A 0)+1*(A 3-A 2)
      omega
    · change B 4-B 0 = 4*(A 1-A 0)+1*(A 3-A 2)
      omega
    · change B 5-B 0 = 5*(A 1-A 0)+1*(A 3-A 2)
      omega

set_option maxHeartbeats 2000000 in
theorem cert2035 : coversAll 13072080960 14162862144 1100048629776 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape2105 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 2 i) = B (skipIndex 1 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 5 i) + e) :
    Fits A B 39112479296 39112446464 := by
  have hA1 : A 1 < A 2 := _a (by decide)
  have hA2 : A 2 < A 3 := _a (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 3 = B 3 + d := hd 2
  have hd3 : A 4 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 3-A 2,A 2-A 1,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 3-A 2)+0*(A 2-A 1)
      omega
    · change A 1-A 0 = 1*(A 3-A 2)+1*(A 2-A 1)
      omega
    · change A 2-A 0 = 1*(A 3-A 2)+2*(A 2-A 1)
      omega
    · change A 3-A 0 = 2*(A 3-A 2)+2*(A 2-A 1)
      omega
    · change A 4-A 0 = 3*(A 3-A 2)+3*(A 2-A 1)
      omega
    · change A 5-A 0 = 4*(A 3-A 2)+4*(A 2-A 1)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 3-A 2)+0*(A 2-A 1)
      omega
    · change B 1-B 0 = 0*(A 3-A 2)+1*(A 2-A 1)
      omega
    · change B 2-B 0 = 1*(A 3-A 2)+1*(A 2-A 1)
      omega
    · change B 3-B 0 = 2*(A 3-A 2)+2*(A 2-A 1)
      omega
    · change B 4-B 0 = 3*(A 3-A 2)+3*(A 2-A 1)
      omega
    · change B 5-B 0 = 4*(A 3-A 2)+4*(A 2-A 1)
      omega

set_option maxHeartbeats 2000000 in
theorem cert2105 : coversAll 39112479296 39112446464 1329552514649268530432966098593775618 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape2205 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 2 i) = B (skipIndex 2 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 5 i) + e) :
    Fits A B 13072080960 13072109632 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA2 : A 2 < A 3 := _a (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 1 + d := hd 1
  have hd2 : A 3 = B 3 + d := hd 2
  have hd3 : A 4 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 1-A 0,A 3-A 2,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(A 3-A 2)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(A 3-A 2)
      omega
    · change A 2-A 0 = 2*(A 1-A 0)+0*(A 3-A 2)
      omega
    · change A 3-A 0 = 2*(A 1-A 0)+1*(A 3-A 2)
      omega
    · change A 4-A 0 = 3*(A 1-A 0)+1*(A 3-A 2)
      omega
    · change A 5-A 0 = 4*(A 1-A 0)+1*(A 3-A 2)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(A 3-A 2)
      omega
    · change B 1-B 0 = 1*(A 1-A 0)+0*(A 3-A 2)
      omega
    · change B 2-B 0 = 1*(A 1-A 0)+1*(A 3-A 2)
      omega
    · change B 3-B 0 = 2*(A 1-A 0)+1*(A 3-A 2)
      omega
    · change B 4-B 0 = 3*(A 1-A 0)+1*(A 3-A 2)
      omega
    · change B 5-B 0 = 4*(A 1-A 0)+1*(A 3-A 2)
      omega

set_option maxHeartbeats 2000000 in
theorem cert2205 : coversAll 13072080960 13072109632 404012943081148671797441917694158962720 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
lemma dispatch2 {A B : I → ℤ} (a : StrictMono A) (b : StrictMono B)
    {K : ℤ} (ne : K≠0) (o : Bool) (k : I) (prod : ∀ i, A i * B (rot o k i)=K)
    {d e : ℤ} (lt : d<e) {y z w : I}
    (hd : ∀ i : J, A (skipIndex 2 i) = B (skipIndex y i) + d)
    (he : ∀ i : J, A (skipIndex z i) = B (skipIndex w i) + e) :
    False := by
  have mem := allowed2 y z w (fit_compatible a b lt hd he)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact checked ne a.injective o k prod (shape2005 a b hd he) _ cert2005
  · exact checked ne a.injective o k prod (shape2015 a b hd he) _ cert2015
  · exact checked ne a.injective o k prod (shape2025 a b hd he) _ cert2025
  · exact checked ne a.injective o k prod (shape2035 a b hd he) _ cert2035
  · exact checked ne a.injective o k prod (shape2105 a b hd he) _ cert2105
  · exact checked ne a.injective o k prod (shape2205 a b hd he) _ cert2205

set_option maxHeartbeats 5000000 in
lemma allowed3 : ∀ y z w : I, compatible 3 y z w →
    (y,z,w) ∈ ([(0,0,5),(0,1,5),(0,2,5),(0,3,5),(0,4,5),(1,0,5),(2,0,5),(3,0,5)] : List (I × I × I)) := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape3005 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 3 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 5 i) + e) :
    Fits A B 29297512960 30386196544 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 4 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 2-A 1,A 1-A 0,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change A 1-A 0 = 0*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 2-A 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 3-A 0 = 1*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change A 4-A 0 = 2*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change A 5-A 0 = 3*(A 2-A 1)+3*(A 1-A 0)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change B 1-B 0 = 1*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change B 2-B 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change B 3-B 0 = 2*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change B 4-B 0 = 3*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change B 5-B 0 = 4*(A 2-A 1)+3*(A 1-A 0)
      omega

set_option maxHeartbeats 2000000 in
theorem cert3005 : coversAll 29297512960 30386196544 1329552514377259925858824602677936160 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape3015 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 3 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 1 i) = B (skipIndex 5 i) + e) :
    Fits A B 29297512960 39112479296 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 4 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 2-A 1,A 1-A 0,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change A 1-A 0 = 0*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 2-A 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 3-A 0 = 1*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change A 4-A 0 = 2*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change A 5-A 0 = 3*(A 2-A 1)+3*(A 1-A 0)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change B 1-B 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change B 2-B 0 = 1*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change B 3-B 0 = 2*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change B 4-B 0 = 3*(A 2-A 1)+3*(A 1-A 0)
      omega
    · change B 5-B 0 = 4*(A 2-A 1)+4*(A 1-A 0)
      omega

set_option maxHeartbeats 2000000 in
theorem cert3015 : coversAll 29297512960 39112479296 14893980268355407470975254544 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape3025 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 3 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 2 i) = B (skipIndex 5 i) + e) :
    Fits A B 30388298304 40203264576 := by
  have hA1 : A 1 < A 2 := _a (by decide)
  have hA2 : A 2 < A 3 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 4 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 1 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 2-A 1,A 3-A 2,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 2-A 1)+0*(A 3-A 2)
      omega
    · change A 1-A 0 = 1*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change A 2-A 0 = 2*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change A 3-A 0 = 2*(A 2-A 1)+2*(A 3-A 2)
      omega
    · change A 4-A 0 = 3*(A 2-A 1)+2*(A 3-A 2)
      omega
    · change A 5-A 0 = 4*(A 2-A 1)+3*(A 3-A 2)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 2-A 1)+0*(A 3-A 2)
      omega
    · change B 1-B 0 = 1*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change B 2-B 0 = 2*(A 2-A 1)+2*(A 3-A 2)
      omega
    · change B 3-B 0 = 3*(A 2-A 1)+2*(A 3-A 2)
      omega
    · change B 4-B 0 = 4*(A 2-A 1)+3*(A 3-A 2)
      omega
    · change B 5-B 0 = 5*(A 2-A 1)+4*(A 3-A 2)
      omega

set_option maxHeartbeats 2000000 in
theorem cert3025 : coversAll 30388298304 40203264576 14893966097797192149246152720 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape3035 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 3 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 3 i) = B (skipIndex 5 i) + e) :
    Fits A B 39114580544 48929514048 := by
  have hA2 : A 2 < A 3 := _a (by decide)
  have hA3 : A 3 < A 4 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 4 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 1 = B 1 + e := he 1
  have he2 : A 2 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 4-A 3,A 3-A 2,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 4-A 3)+0*(A 3-A 2)
      omega
    · change A 1-A 0 = 1*(A 4-A 3)+1*(A 3-A 2)
      omega
    · change A 2-A 0 = 2*(A 4-A 3)+2*(A 3-A 2)
      omega
    · change A 3-A 0 = 2*(A 4-A 3)+3*(A 3-A 2)
      omega
    · change A 4-A 0 = 3*(A 4-A 3)+3*(A 3-A 2)
      omega
    · change A 5-A 0 = 4*(A 4-A 3)+4*(A 3-A 2)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 4-A 3)+0*(A 3-A 2)
      omega
    · change B 1-B 0 = 1*(A 4-A 3)+1*(A 3-A 2)
      omega
    · change B 2-B 0 = 2*(A 4-A 3)+2*(A 3-A 2)
      omega
    · change B 3-B 0 = 3*(A 4-A 3)+3*(A 3-A 2)
      omega
    · change B 4-B 0 = 4*(A 4-A 3)+4*(A 3-A 2)
      omega
    · change B 5-B 0 = 5*(A 4-A 3)+5*(A 3-A 2)
      omega

set_option maxHeartbeats 2000000 in
theorem cert3035 : coversAll 39114580544 48929514048 1099511627792 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape3045 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 3 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 4 i) = B (skipIndex 5 i) + e) :
    Fits A B 35859268096 44583420416 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA3 : A 3 < A 4 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 4 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 1 = B 1 + e := he 1
  have he2 : A 2 = B 2 + e := he 2
  have he3 : A 3 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 4-A 3,A 1-A 0,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 4-A 3)+0*(A 1-A 0)
      omega
    · change A 1-A 0 = 0*(A 4-A 3)+1*(A 1-A 0)
      omega
    · change A 2-A 0 = 0*(A 4-A 3)+2*(A 1-A 0)
      omega
    · change A 3-A 0 = 0*(A 4-A 3)+3*(A 1-A 0)
      omega
    · change A 4-A 0 = 1*(A 4-A 3)+3*(A 1-A 0)
      omega
    · change A 5-A 0 = 1*(A 4-A 3)+4*(A 1-A 0)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 4-A 3)+0*(A 1-A 0)
      omega
    · change B 1-B 0 = 0*(A 4-A 3)+1*(A 1-A 0)
      omega
    · change B 2-B 0 = 0*(A 4-A 3)+2*(A 1-A 0)
      omega
    · change B 3-B 0 = 0*(A 4-A 3)+3*(A 1-A 0)
      omega
    · change B 4-B 0 = 1*(A 4-A 3)+4*(A 1-A 0)
      omega
    · change B 5-B 0 = 1*(A 4-A 3)+5*(A 1-A 0)
      omega

set_option maxHeartbeats 2000000 in
theorem cert3045 : coversAll 35859268096 44583420416 1329552514338579023149994590569762816 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape3105 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 3 i) = B (skipIndex 1 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 5 i) + e) :
    Fits A B 30388298304 30386196544 := by
  have hA1 : A 1 < A 2 := _a (by decide)
  have hA2 : A 2 < A 3 := _a (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 4 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 2-A 1,A 3-A 2,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 2-A 1)+0*(A 3-A 2)
      omega
    · change A 1-A 0 = 1*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change A 2-A 0 = 2*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change A 3-A 0 = 2*(A 2-A 1)+2*(A 3-A 2)
      omega
    · change A 4-A 0 = 3*(A 2-A 1)+2*(A 3-A 2)
      omega
    · change A 5-A 0 = 4*(A 2-A 1)+3*(A 3-A 2)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 2-A 1)+0*(A 3-A 2)
      omega
    · change B 1-B 0 = 1*(A 2-A 1)+0*(A 3-A 2)
      omega
    · change B 2-B 0 = 1*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change B 3-B 0 = 2*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change B 4-B 0 = 3*(A 2-A 1)+2*(A 3-A 2)
      omega
    · change B 5-B 0 = 4*(A 2-A 1)+3*(A 3-A 2)
      omega

set_option maxHeartbeats 2000000 in
theorem cert3105 : coversAll 30388298304 30386196544 21278032526314560400567146120897237056 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape3205 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 3 i) = B (skipIndex 2 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 5 i) + e) :
    Fits A B 39114580544 39112479296 := by
  have hA2 : A 2 < A 3 := _a (by decide)
  have hA3 : A 3 < A 4 := _a (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 1 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 4 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 4-A 3,A 3-A 2,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 4-A 3)+0*(A 3-A 2)
      omega
    · change A 1-A 0 = 1*(A 4-A 3)+1*(A 3-A 2)
      omega
    · change A 2-A 0 = 2*(A 4-A 3)+2*(A 3-A 2)
      omega
    · change A 3-A 0 = 2*(A 4-A 3)+3*(A 3-A 2)
      omega
    · change A 4-A 0 = 3*(A 4-A 3)+3*(A 3-A 2)
      omega
    · change A 5-A 0 = 4*(A 4-A 3)+4*(A 3-A 2)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 4-A 3)+0*(A 3-A 2)
      omega
    · change B 1-B 0 = 1*(A 4-A 3)+1*(A 3-A 2)
      omega
    · change B 2-B 0 = 1*(A 4-A 3)+2*(A 3-A 2)
      omega
    · change B 3-B 0 = 2*(A 4-A 3)+2*(A 3-A 2)
      omega
    · change B 4-B 0 = 3*(A 4-A 3)+3*(A 3-A 2)
      omega
    · change B 5-B 0 = 4*(A 4-A 3)+4*(A 3-A 2)
      omega

set_option maxHeartbeats 2000000 in
theorem cert3205 : coversAll 39114580544 39112479296 341528518166986826820047175033758416912 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape3305 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 3 i) = B (skipIndex 3 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 5 i) + e) :
    Fits A B 35859268096 35857433088 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA3 : A 3 < A 4 := _a (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 1 + d := hd 1
  have hd2 : A 2 = B 2 + d := hd 2
  have hd3 : A 4 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 4-A 3,A 1-A 0,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 4-A 3)+0*(A 1-A 0)
      omega
    · change A 1-A 0 = 0*(A 4-A 3)+1*(A 1-A 0)
      omega
    · change A 2-A 0 = 0*(A 4-A 3)+2*(A 1-A 0)
      omega
    · change A 3-A 0 = 0*(A 4-A 3)+3*(A 1-A 0)
      omega
    · change A 4-A 0 = 1*(A 4-A 3)+3*(A 1-A 0)
      omega
    · change A 5-A 0 = 1*(A 4-A 3)+4*(A 1-A 0)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 4-A 3)+0*(A 1-A 0)
      omega
    · change B 1-B 0 = 0*(A 4-A 3)+1*(A 1-A 0)
      omega
    · change B 2-B 0 = 0*(A 4-A 3)+2*(A 1-A 0)
      omega
    · change B 3-B 0 = 1*(A 4-A 3)+2*(A 1-A 0)
      omega
    · change B 4-B 0 = 1*(A 4-A 3)+3*(A 1-A 0)
      omega
    · change B 5-B 0 = 1*(A 4-A 3)+4*(A 1-A 0)
      omega

set_option maxHeartbeats 2000000 in
theorem cert3305 : coversAll 35859268096 35857433088 404012943081148596202684702532636246016 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
lemma dispatch3 {A B : I → ℤ} (a : StrictMono A) (b : StrictMono B)
    {K : ℤ} (ne : K≠0) (o : Bool) (k : I) (prod : ∀ i, A i * B (rot o k i)=K)
    {d e : ℤ} (lt : d<e) {y z w : I}
    (hd : ∀ i : J, A (skipIndex 3 i) = B (skipIndex y i) + d)
    (he : ∀ i : J, A (skipIndex z i) = B (skipIndex w i) + e) :
    False := by
  have mem := allowed3 y z w (fit_compatible a b lt hd he)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact checked ne a.injective o k prod (shape3005 a b hd he) _ cert3005
  · exact checked ne a.injective o k prod (shape3015 a b hd he) _ cert3015
  · exact checked ne a.injective o k prod (shape3025 a b hd he) _ cert3025
  · exact checked ne a.injective o k prod (shape3035 a b hd he) _ cert3035
  · exact checked ne a.injective o k prod (shape3045 a b hd he) _ cert3045
  · exact checked ne a.injective o k prod (shape3105 a b hd he) _ cert3105
  · exact checked ne a.injective o k prod (shape3205 a b hd he) _ cert3205
  · exact checked ne a.injective o k prod (shape3305 a b hd he) _ cert3305

set_option maxHeartbeats 5000000 in
lemma allowed4 : ∀ y z w : I, compatible 4 y z w →
    (y,z,w) ∈ ([(0,0,5),(0,1,5),(0,2,5),(0,3,5),(0,4,5),(0,5,5),(1,0,5),(2,0,5),(3,0,5),(4,0,5)] : List (I × I × I)) := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape4005 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 4 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 5 i) + e) :
    Fits A B 28223771136 29295677504 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 2-A 1,A 1-A 0,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change A 1-A 0 = 0*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 2-A 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 3-A 0 = 1*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change A 4-A 0 = 2*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change A 5-A 0 = 2*(A 2-A 1)+3*(A 1-A 0)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change B 1-B 0 = 1*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change B 2-B 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change B 3-B 0 = 2*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change B 4-B 0 = 2*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change B 5-B 0 = 3*(A 2-A 1)+3*(A 1-A 0)
      omega

set_option maxHeartbeats 2000000 in
theorem cert4005 : coversAll 28223771136 29295677504 23936813036441602678140378003886178336 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape4015 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 4 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 1 i) = B (skipIndex 5 i) + e) :
    Fits A B 28223771136 38021960256 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 2-A 1,A 1-A 0,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change A 1-A 0 = 0*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 2-A 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 3-A 0 = 1*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change A 4-A 0 = 2*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change A 5-A 0 = 2*(A 2-A 1)+3*(A 1-A 0)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change B 1-B 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change B 2-B 0 = 1*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change B 3-B 0 = 2*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change B 4-B 0 = 2*(A 2-A 1)+3*(A 1-A 0)
      omega
    · change B 5-B 0 = 3*(A 2-A 1)+4*(A 1-A 0)
      omega

set_option maxHeartbeats 2000000 in
theorem cert4015 : coversAll 28223771136 38021960256 21272840244314872301657879241864314912 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape4025 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 4 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 2 i) = B (skipIndex 5 i) + e) :
    Fits A B 29314556480 39112745536 := by
  have hA1 : A 1 < A 2 := _a (by decide)
  have hA2 : A 2 < A 3 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 1 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 2-A 1,A 3-A 2,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 2-A 1)+0*(A 3-A 2)
      omega
    · change A 1-A 0 = 1*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change A 2-A 0 = 2*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change A 3-A 0 = 2*(A 2-A 1)+2*(A 3-A 2)
      omega
    · change A 4-A 0 = 3*(A 2-A 1)+2*(A 3-A 2)
      omega
    · change A 5-A 0 = 3*(A 2-A 1)+3*(A 3-A 2)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 2-A 1)+0*(A 3-A 2)
      omega
    · change B 1-B 0 = 1*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change B 2-B 0 = 2*(A 2-A 1)+2*(A 3-A 2)
      omega
    · change B 3-B 0 = 3*(A 2-A 1)+2*(A 3-A 2)
      omega
    · change B 4-B 0 = 3*(A 2-A 1)+3*(A 3-A 2)
      omega
    · change B 5-B 0 = 4*(A 2-A 1)+4*(A 3-A 2)
      omega

set_option maxHeartbeats 2000000 in
theorem cert4025 : coversAll 29314556480 39112745536 361638283914986251192074946140287602704 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape4035 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 4 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 3 i) = B (skipIndex 5 i) + e) :
    Fits A B 38040838720 47838995008 := by
  have hA2 : A 2 < A 3 := _a (by decide)
  have hA3 : A 3 < A 4 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 1 = B 1 + e := he 1
  have he2 : A 2 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 4-A 3,A 3-A 2,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 4-A 3)+0*(A 3-A 2)
      omega
    · change A 1-A 0 = 1*(A 4-A 3)+1*(A 3-A 2)
      omega
    · change A 2-A 0 = 2*(A 4-A 3)+2*(A 3-A 2)
      omega
    · change A 3-A 0 = 2*(A 4-A 3)+3*(A 3-A 2)
      omega
    · change A 4-A 0 = 3*(A 4-A 3)+3*(A 3-A 2)
      omega
    · change A 5-A 0 = 3*(A 4-A 3)+4*(A 3-A 2)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 4-A 3)+0*(A 3-A 2)
      omega
    · change B 1-B 0 = 1*(A 4-A 3)+1*(A 3-A 2)
      omega
    · change B 2-B 0 = 2*(A 4-A 3)+2*(A 3-A 2)
      omega
    · change B 3-B 0 = 3*(A 4-A 3)+3*(A 3-A 2)
      omega
    · change B 4-B 0 = 3*(A 4-A 3)+4*(A 3-A 2)
      omega
    · change B 5-B 0 = 4*(A 4-A 3)+5*(A 3-A 2)
      omega

set_option maxHeartbeats 2000000 in
theorem cert4035 : coversAll 38040838720 47838995008 21272840229417264388846659721849012240 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape4045 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 4 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 4 i) = B (skipIndex 5 i) + e) :
    Fits A B 39131619904 48929514048 := by
  have hA3 : A 3 < A 4 := _a (by decide)
  have hA4 : A 4 < A 5 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 1 = B 1 + e := he 1
  have he2 : A 2 = B 2 + e := he 2
  have he3 : A 3 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 4-A 3,A 5-A 4,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 4-A 3)+0*(A 5-A 4)
      omega
    · change A 1-A 0 = 1*(A 4-A 3)+1*(A 5-A 4)
      omega
    · change A 2-A 0 = 2*(A 4-A 3)+2*(A 5-A 4)
      omega
    · change A 3-A 0 = 3*(A 4-A 3)+3*(A 5-A 4)
      omega
    · change A 4-A 0 = 4*(A 4-A 3)+3*(A 5-A 4)
      omega
    · change A 5-A 0 = 4*(A 4-A 3)+4*(A 5-A 4)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 4-A 3)+0*(A 5-A 4)
      omega
    · change B 1-B 0 = 1*(A 4-A 3)+1*(A 5-A 4)
      omega
    · change B 2-B 0 = 2*(A 4-A 3)+2*(A 5-A 4)
      omega
    · change B 3-B 0 = 3*(A 4-A 3)+3*(A 5-A 4)
      omega
    · change B 4-B 0 = 4*(A 4-A 3)+4*(A 5-A 4)
      omega
    · change B 5-B 0 = 5*(A 4-A 3)+5*(A 5-A 4)
      omega

set_option maxHeartbeats 2000000 in
theorem cert4045 : coversAll 39131619904 48929514048 362967836414432073319948523225545248768 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape4055 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 4 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 5 i) + e) :
    Fits A B 12952805440 14026547264 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA4 : A 4 < A 5 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 1 = B 1 + e := he 1
  have he2 : A 2 = B 2 + e := he 2
  have he3 : A 3 = B 3 + e := he 3
  have he4 : A 4 = B 4 + e := he 4
  refine ⟨A 1-A 0,A 5-A 4,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change A 2-A 0 = 2*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change A 3-A 0 = 3*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change A 4-A 0 = 4*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change A 5-A 0 = 4*(A 1-A 0)+1*(A 5-A 4)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change B 1-B 0 = 1*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change B 2-B 0 = 2*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change B 3-B 0 = 3*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change B 4-B 0 = 4*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change B 5-B 0 = 5*(A 1-A 0)+1*(A 5-A 4)
      omega

set_option maxHeartbeats 2000000 in
theorem cert4055 : coversAll 12952805440 14026547264 23936813036399298834895472539667140608 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape4105 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 4 i) = B (skipIndex 1 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 5 i) + e) :
    Fits A B 29314556480 29295677504 := by
  have hA1 : A 1 < A 2 := _a (by decide)
  have hA2 : A 2 < A 3 := _a (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 2-A 1,A 3-A 2,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 2-A 1)+0*(A 3-A 2)
      omega
    · change A 1-A 0 = 1*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change A 2-A 0 = 2*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change A 3-A 0 = 2*(A 2-A 1)+2*(A 3-A 2)
      omega
    · change A 4-A 0 = 3*(A 2-A 1)+2*(A 3-A 2)
      omega
    · change A 5-A 0 = 3*(A 2-A 1)+3*(A 3-A 2)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 2-A 1)+0*(A 3-A 2)
      omega
    · change B 1-B 0 = 1*(A 2-A 1)+0*(A 3-A 2)
      omega
    · change B 2-B 0 = 1*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change B 3-B 0 = 2*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change B 4-B 0 = 2*(A 2-A 1)+2*(A 3-A 2)
      omega
    · change B 5-B 0 = 3*(A 2-A 1)+3*(A 3-A 2)
      omega

set_option maxHeartbeats 2000000 in
theorem cert4105 : coversAll 29314556480 29295677504 341528518167025507720450158733887016976 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape4205 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 4 i) = B (skipIndex 2 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 5 i) + e) :
    Fits A B 38040838720 38021960256 := by
  have hA2 : A 2 < A 3 := _a (by decide)
  have hA3 : A 3 < A 4 := _a (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 1 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 4-A 3,A 3-A 2,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 4-A 3)+0*(A 3-A 2)
      omega
    · change A 1-A 0 = 1*(A 4-A 3)+1*(A 3-A 2)
      omega
    · change A 2-A 0 = 2*(A 4-A 3)+2*(A 3-A 2)
      omega
    · change A 3-A 0 = 2*(A 4-A 3)+3*(A 3-A 2)
      omega
    · change A 4-A 0 = 3*(A 4-A 3)+3*(A 3-A 2)
      omega
    · change A 5-A 0 = 3*(A 4-A 3)+4*(A 3-A 2)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 4-A 3)+0*(A 3-A 2)
      omega
    · change B 1-B 0 = 1*(A 4-A 3)+1*(A 3-A 2)
      omega
    · change B 2-B 0 = 1*(A 4-A 3)+2*(A 3-A 2)
      omega
    · change B 3-B 0 = 2*(A 4-A 3)+2*(A 3-A 2)
      omega
    · change B 4-B 0 = 2*(A 4-A 3)+3*(A 3-A 2)
      omega
    · change B 5-B 0 = 3*(A 4-A 3)+4*(A 3-A 2)
      omega

set_option maxHeartbeats 2000000 in
theorem cert4205 : coversAll 38040838720 38021960256 3631798431997551196831760 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape4305 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 4 i) = B (skipIndex 3 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 5 i) + e) :
    Fits A B 39131619904 39112745536 := by
  have hA3 : A 3 < A 4 := _a (by decide)
  have hA4 : A 4 < A 5 := _a (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 1 + d := hd 1
  have hd2 : A 2 = B 2 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 4-A 3,A 5-A 4,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 4-A 3)+0*(A 5-A 4)
      omega
    · change A 1-A 0 = 1*(A 4-A 3)+1*(A 5-A 4)
      omega
    · change A 2-A 0 = 2*(A 4-A 3)+2*(A 5-A 4)
      omega
    · change A 3-A 0 = 3*(A 4-A 3)+3*(A 5-A 4)
      omega
    · change A 4-A 0 = 4*(A 4-A 3)+3*(A 5-A 4)
      omega
    · change A 5-A 0 = 4*(A 4-A 3)+4*(A 5-A 4)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 4-A 3)+0*(A 5-A 4)
      omega
    · change B 1-B 0 = 1*(A 4-A 3)+1*(A 5-A 4)
      omega
    · change B 2-B 0 = 2*(A 4-A 3)+2*(A 5-A 4)
      omega
    · change B 3-B 0 = 3*(A 4-A 3)+2*(A 5-A 4)
      omega
    · change B 4-B 0 = 3*(A 4-A 3)+3*(A 5-A 4)
      omega
    · change B 5-B 0 = 4*(A 4-A 3)+4*(A 5-A 4)
      omega

set_option maxHeartbeats 2000000 in
theorem cert4305 : coversAll 39131619904 39112745536 3627072606749411011526657 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape4405 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 4 i) = B (skipIndex 4 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 5 i) + e) :
    Fits A B 12952805440 13070245952 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA4 : A 4 < A 5 := _a (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 1 + d := hd 1
  have hd2 : A 2 = B 2 + d := hd 2
  have hd3 : A 3 = B 3 + d := hd 3
  have hd4 : A 5 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 1-A 0,A 5-A 4,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change A 2-A 0 = 2*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change A 3-A 0 = 3*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change A 4-A 0 = 4*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change A 5-A 0 = 4*(A 1-A 0)+1*(A 5-A 4)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change B 1-B 0 = 1*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change B 2-B 0 = 2*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change B 3-B 0 = 3*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change B 4-B 0 = 3*(A 1-A 0)+1*(A 5-A 4)
      omega
    · change B 5-B 0 = 4*(A 1-A 0)+1*(A 5-A 4)
      omega

set_option maxHeartbeats 2000000 in
theorem cert4405 : coversAll 12952805440 13070245952 404012943081148600926204107113063518209 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
lemma dispatch4 {A B : I → ℤ} (a : StrictMono A) (b : StrictMono B)
    {K : ℤ} (ne : K≠0) (o : Bool) (k : I) (prod : ∀ i, A i * B (rot o k i)=K)
    {d e : ℤ} (lt : d<e) {y z w : I}
    (hd : ∀ i : J, A (skipIndex 4 i) = B (skipIndex y i) + d)
    (he : ∀ i : J, A (skipIndex z i) = B (skipIndex w i) + e) :
    False := by
  have mem := allowed4 y z w (fit_compatible a b lt hd he)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact checked ne a.injective o k prod (shape4005 a b hd he) _ cert4005
  · exact checked ne a.injective o k prod (shape4015 a b hd he) _ cert4015
  · exact checked ne a.injective o k prod (shape4025 a b hd he) _ cert4025
  · exact checked ne a.injective o k prod (shape4035 a b hd he) _ cert4035
  · exact checked ne a.injective o k prod (shape4045 a b hd he) _ cert4045
  · exact checked ne a.injective o k prod (shape4055 a b hd he) _ cert4055
  · exact checked ne a.injective o k prod (shape4105 a b hd he) _ cert4105
  · exact checked ne a.injective o k prod (shape4205 a b hd he) _ cert4205
  · exact checked ne a.injective o k prod (shape4305 a b hd he) _ cert4305
  · exact checked ne a.injective o k prod (shape4405 a b hd he) _ cert4405

set_option maxHeartbeats 5000000 in
lemma allowed5 : ∀ y z w : I, compatible 5 y z w →
    (y,z,w) ∈ ([(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,0,4),(0,0,5),(0,1,1),(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,2),(0,2,3),(0,2,4),(0,2,5),(0,3,3),(0,3,4),(0,3,5),(0,4,4),(0,4,5),(0,5,5),(1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,0,4),(1,0,5),(2,0,1),(2,0,2),(2,0,3),(2,0,4),(2,0,5),(3,0,2),(3,0,3),(3,0,4),(3,0,5),(4,0,3),(4,0,4),(4,0,5),(5,0,4),(5,0,5)] : List (I × I × I)) := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5000 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 0 i) + e) :
    Fits A B 5436612672 13072110080 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hB0 : B 0 < B 1 := _b (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 1 + e := he 0
  have he1 : A 2 = B 2 + e := he 1
  have he2 : A 3 = B 3 + e := he 2
  have he3 : A 4 = B 4 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 1-A 0,B 1-B 0,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(B 1-B 0)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(B 1-B 0)
      omega
    · change A 2-A 0 = 2*(A 1-A 0)+0*(B 1-B 0)
      omega
    · change A 3-A 0 = 3*(A 1-A 0)+0*(B 1-B 0)
      omega
    · change A 4-A 0 = 4*(A 1-A 0)+0*(B 1-B 0)
      omega
    · change A 5-A 0 = 5*(A 1-A 0)+0*(B 1-B 0)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(B 1-B 0)
      omega
    · change B 1-B 0 = 0*(A 1-A 0)+1*(B 1-B 0)
      omega
    · change B 2-B 0 = 1*(A 1-A 0)+1*(B 1-B 0)
      omega
    · change B 3-B 0 = 2*(A 1-A 0)+1*(B 1-B 0)
      omega
    · change B 4-B 0 = 3*(A 1-A 0)+1*(B 1-B 0)
      omega
    · change B 5-B 0 = 4*(A 1-A 0)+1*(B 1-B 0)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5000 : coversAll 5436612672 13072110080 404012943081149956852974323427706994688 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5001 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 1 i) + e) :
    Fits A B 40203231296 39112446464 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hB0 : B 0 < B 1 := _b (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 2 + e := he 1
  have he2 : A 3 = B 3 + e := he 2
  have he3 : A 4 = B 4 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 1-A 0,B 1-B 0,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(B 1-B 0)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(B 1-B 0)
      omega
    · change A 2-A 0 = 2*(A 1-A 0)+1*(B 1-B 0)
      omega
    · change A 3-A 0 = 3*(A 1-A 0)+2*(B 1-B 0)
      omega
    · change A 4-A 0 = 4*(A 1-A 0)+3*(B 1-B 0)
      omega
    · change A 5-A 0 = 5*(A 1-A 0)+4*(B 1-B 0)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(B 1-B 0)
      omega
    · change B 1-B 0 = 0*(A 1-A 0)+1*(B 1-B 0)
      omega
    · change B 2-B 0 = 1*(A 1-A 0)+1*(B 1-B 0)
      omega
    · change B 3-B 0 = 2*(A 1-A 0)+2*(B 1-B 0)
      omega
    · change B 4-B 0 = 3*(A 1-A 0)+3*(B 1-B 0)
      omega
    · change B 5-B 0 = 4*(A 1-A 0)+4*(B 1-B 0)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5001 : coversAll 40203231296 39112446464 42540488162594963914376249664998608896 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5002 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 2 i) + e) :
    Fits A B 39112446464 30386196544 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 3 + e := he 2
  have he3 : A 4 = B 4 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 2-A 1,A 1-A 0,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change A 1-A 0 = 0*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 2-A 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 3-A 0 = 2*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change A 4-A 0 = 3*(A 2-A 1)+3*(A 1-A 0)
      omega
    · change A 5-A 0 = 4*(A 2-A 1)+4*(A 1-A 0)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change B 1-B 0 = 1*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change B 2-B 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change B 3-B 0 = 2*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change B 4-B 0 = 3*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change B 5-B 0 = 4*(A 2-A 1)+3*(A 1-A 0)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5002 : coversAll 39112446464 30386196544 42540488162014679539399531887843151920 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5003 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 3 i) + e) :
    Fits A B 38021665280 29295677504 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 4 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 2-A 1,A 1-A 0,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change A 1-A 0 = 0*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 2-A 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 3-A 0 = 1*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change A 4-A 0 = 2*(A 2-A 1)+3*(A 1-A 0)
      omega
    · change A 5-A 0 = 3*(A 2-A 1)+4*(A 1-A 0)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change B 1-B 0 = 1*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change B 2-B 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change B 3-B 0 = 2*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change B 4-B 0 = 2*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change B 5-B 0 = 3*(A 2-A 1)+3*(A 1-A 0)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5003 : coversAll 38021665280 29295677504 43870040676360510917275925754343915568 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5004 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 4 i) + e) :
    Fits A B 29295677504 28223771136 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 1-A 0,A 2-A 1,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change A 2-A 0 = 1*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change A 3-A 0 = 2*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change A 4-A 0 = 2*(A 1-A 0)+2*(A 2-A 1)
      omega
    · change A 5-A 0 = 3*(A 1-A 0)+3*(A 2-A 1)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change B 1-B 0 = 0*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change B 2-B 0 = 1*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change B 3-B 0 = 1*(A 1-A 0)+2*(A 2-A 1)
      omega
    · change B 4-B 0 = 2*(A 1-A 0)+2*(A 2-A 1)
      omega
    · change B 5-B 0 = 2*(A 1-A 0)+3*(A 2-A 1)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5004 : coversAll 29295677504 28223771136 385652981390607536900125202162525536256 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5005 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 5 i) + e) :
    Fits A B 20705742912 28223771136 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 1-A 0,A 2-A 1,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change A 2-A 0 = 1*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change A 3-A 0 = 2*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change A 4-A 0 = 2*(A 1-A 0)+2*(A 2-A 1)
      omega
    · change A 5-A 0 = 3*(A 1-A 0)+2*(A 2-A 1)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change B 1-B 0 = 0*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change B 2-B 0 = 1*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change B 3-B 0 = 1*(A 1-A 0)+2*(A 2-A 1)
      omega
    · change B 4-B 0 = 2*(A 1-A 0)+2*(A 2-A 1)
      omega
    · change B 5-B 0 = 2*(A 1-A 0)+3*(A 2-A 1)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5005 : coversAll 20705742912 28223771136 404012943081767717374957339845943492608 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5011 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 1 i) = B (skipIndex 1 i) + e) :
    Fits A B 13072110080 13072109632 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 2 = B 2 + e := he 1
  have he2 : A 3 = B 3 + e := he 2
  have he3 : A 4 = B 4 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 2-A 1,A 1-A 0,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change A 1-A 0 = 0*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 2-A 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 3-A 0 = 2*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 4-A 0 = 3*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 5-A 0 = 4*(A 2-A 1)+1*(A 1-A 0)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change B 1-B 0 = 1*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change B 2-B 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change B 3-B 0 = 2*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change B 4-B 0 = 3*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change B 5-B 0 = 4*(A 2-A 1)+1*(A 1-A 0)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5011 : coversAll 13072110080 13072109632 404012943081148747336858900634552827936 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5012 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 1 i) = B (skipIndex 2 i) + e) :
    Fits A B 39112446464 39112479296 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 3 + e := he 2
  have he3 : A 4 = B 4 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 2-A 1,A 1-A 0,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change A 1-A 0 = 0*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 2-A 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 3-A 0 = 2*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change A 4-A 0 = 3*(A 2-A 1)+3*(A 1-A 0)
      omega
    · change A 5-A 0 = 4*(A 2-A 1)+4*(A 1-A 0)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change B 1-B 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change B 2-B 0 = 1*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change B 3-B 0 = 2*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change B 4-B 0 = 3*(A 2-A 1)+3*(A 1-A 0)
      omega
    · change B 5-B 0 = 4*(A 2-A 1)+4*(A 1-A 0)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5012 : coversAll 39112446464 39112479296 43870040696160294449294140566799450144 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5013 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 1 i) = B (skipIndex 3 i) + e) :
    Fits A B 38021665280 38021960256 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 4 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 2-A 1,A 1-A 0,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change A 1-A 0 = 0*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 2-A 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 3-A 0 = 1*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change A 4-A 0 = 2*(A 2-A 1)+3*(A 1-A 0)
      omega
    · change A 5-A 0 = 3*(A 2-A 1)+4*(A 1-A 0)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change B 1-B 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change B 2-B 0 = 1*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change B 3-B 0 = 2*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change B 4-B 0 = 2*(A 2-A 1)+3*(A 1-A 0)
      omega
    · change B 5-B 0 = 3*(A 2-A 1)+4*(A 1-A 0)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5013 : coversAll 38021665280 38021960256 42545680478687528627631591715896426528 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5014 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 1 i) = B (skipIndex 4 i) + e) :
    Fits A B 29295677504 29314556480 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 1-A 0,A 2-A 1,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change A 2-A 0 = 1*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change A 3-A 0 = 2*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change A 4-A 0 = 2*(A 1-A 0)+2*(A 2-A 1)
      omega
    · change A 5-A 0 = 3*(A 1-A 0)+3*(A 2-A 1)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change B 1-B 0 = 1*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change B 2-B 0 = 2*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change B 3-B 0 = 2*(A 1-A 0)+2*(A 2-A 1)
      omega
    · change B 4-B 0 = 3*(A 1-A 0)+2*(A 2-A 1)
      omega
    · change B 5-B 0 = 3*(A 1-A 0)+3*(A 2-A 1)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5014 : coversAll 29295677504 29314556480 384069006329581786008598211400101343744 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5015 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 1 i) = B (skipIndex 5 i) + e) :
    Fits A B 20705742912 29314556480 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 1-A 0,A 2-A 1,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change A 2-A 0 = 1*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change A 3-A 0 = 2*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change A 4-A 0 = 2*(A 1-A 0)+2*(A 2-A 1)
      omega
    · change A 5-A 0 = 3*(A 1-A 0)+2*(A 2-A 1)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(A 2-A 1)
      omega
    · change B 1-B 0 = 1*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change B 2-B 0 = 2*(A 1-A 0)+1*(A 2-A 1)
      omega
    · change B 3-B 0 = 2*(A 1-A 0)+2*(A 2-A 1)
      omega
    · change B 4-B 0 = 3*(A 1-A 0)+2*(A 2-A 1)
      omega
    · change B 5-B 0 = 3*(A 1-A 0)+3*(A 2-A 1)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5015 : coversAll 20705742912 29314556480 382989008583006541861863868163623563776 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5022 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 2 i) = B (skipIndex 2 i) + e) :
    Fits A B 35857404416 35857433088 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA1 : A 1 < A 2 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 1 = B 1 + e := he 1
  have he2 : A 3 = B 3 + e := he 2
  have he3 : A 4 = B 4 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 2-A 1,A 1-A 0,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change A 1-A 0 = 0*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 2-A 0 = 1*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change A 3-A 0 = 1*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change A 4-A 0 = 1*(A 2-A 1)+3*(A 1-A 0)
      omega
    · change A 5-A 0 = 1*(A 2-A 1)+4*(A 1-A 0)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 2-A 1)+0*(A 1-A 0)
      omega
    · change B 1-B 0 = 0*(A 2-A 1)+1*(A 1-A 0)
      omega
    · change B 2-B 0 = 0*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change B 3-B 0 = 1*(A 2-A 1)+2*(A 1-A 0)
      omega
    · change B 4-B 0 = 1*(A 2-A 1)+3*(A 1-A 0)
      omega
    · change B 5-B 0 = 1*(A 2-A 1)+4*(A 1-A 0)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5022 : coversAll 35857404416 35857433088 404012943100994473610244636129198473216 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5023 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 2 i) = B (skipIndex 3 i) + e) :
    Fits A B 39112450624 39112745536 := by
  have hA1 : A 1 < A 2 := _a (by decide)
  have hA2 : A 2 < A 3 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 1 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 4 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 2-A 1,A 3-A 2,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 2-A 1)+0*(A 3-A 2)
      omega
    · change A 1-A 0 = 1*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change A 2-A 0 = 2*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change A 3-A 0 = 2*(A 2-A 1)+2*(A 3-A 2)
      omega
    · change A 4-A 0 = 3*(A 2-A 1)+3*(A 3-A 2)
      omega
    · change A 5-A 0 = 4*(A 2-A 1)+4*(A 3-A 2)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 2-A 1)+0*(A 3-A 2)
      omega
    · change B 1-B 0 = 1*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change B 2-B 0 = 2*(A 2-A 1)+2*(A 3-A 2)
      omega
    · change B 3-B 0 = 3*(A 2-A 1)+2*(A 3-A 2)
      omega
    · change B 4-B 0 = 3*(A 2-A 1)+3*(A 3-A 2)
      omega
    · change B 5-B 0 = 4*(A 2-A 1)+4*(A 3-A 2)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5023 : coversAll 39112450624 39112745536 384069006348789199430771640631178629136 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5024 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 2 i) = B (skipIndex 4 i) + e) :
    Fits A B 38021960256 38040838720 := by
  have hA1 : A 1 < A 2 := _a (by decide)
  have hA2 : A 2 < A 3 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 1 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 3-A 2,A 2-A 1,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 3-A 2)+0*(A 2-A 1)
      omega
    · change A 1-A 0 = 1*(A 3-A 2)+1*(A 2-A 1)
      omega
    · change A 2-A 0 = 1*(A 3-A 2)+2*(A 2-A 1)
      omega
    · change A 3-A 0 = 2*(A 3-A 2)+2*(A 2-A 1)
      omega
    · change A 4-A 0 = 2*(A 3-A 2)+3*(A 2-A 1)
      omega
    · change A 5-A 0 = 3*(A 3-A 2)+4*(A 2-A 1)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 3-A 2)+0*(A 2-A 1)
      omega
    · change B 1-B 0 = 1*(A 3-A 2)+1*(A 2-A 1)
      omega
    · change B 2-B 0 = 2*(A 3-A 2)+2*(A 2-A 1)
      omega
    · change B 3-B 0 = 2*(A 3-A 2)+3*(A 2-A 1)
      omega
    · change B 4-B 0 = 3*(A 3-A 2)+3*(A 2-A 1)
      omega
    · change B 5-B 0 = 3*(A 3-A 2)+4*(A 2-A 1)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5024 : coversAll 38021960256 38040838720 42540488163215148763945111107930292736 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5025 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 2 i) = B (skipIndex 5 i) + e) :
    Fits A B 29432025664 38040838720 := by
  have hA1 : A 1 < A 2 := _a (by decide)
  have hA2 : A 2 < A 3 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 1 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 3-A 2,A 2-A 1,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 3-A 2)+0*(A 2-A 1)
      omega
    · change A 1-A 0 = 1*(A 3-A 2)+1*(A 2-A 1)
      omega
    · change A 2-A 0 = 1*(A 3-A 2)+2*(A 2-A 1)
      omega
    · change A 3-A 0 = 2*(A 3-A 2)+2*(A 2-A 1)
      omega
    · change A 4-A 0 = 2*(A 3-A 2)+3*(A 2-A 1)
      omega
    · change A 5-A 0 = 3*(A 3-A 2)+3*(A 2-A 1)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 3-A 2)+0*(A 2-A 1)
      omega
    · change B 1-B 0 = 1*(A 3-A 2)+1*(A 2-A 1)
      omega
    · change B 2-B 0 = 2*(A 3-A 2)+2*(A 2-A 1)
      omega
    · change B 3-B 0 = 2*(A 3-A 2)+3*(A 2-A 1)
      omega
    · change B 4-B 0 = 3*(A 3-A 2)+3*(A 2-A 1)
      omega
    · change B 5-B 0 = 3*(A 3-A 2)+4*(A 2-A 1)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5025 : coversAll 29432025664 38040838720 42540488163215151125128352542752899584 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5033 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 3 i) = B (skipIndex 3 i) + e) :
    Fits A B 13072080960 13070245952 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA2 : A 2 < A 3 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 1 = B 1 + e := he 1
  have he2 : A 2 = B 2 + e := he 2
  have he3 : A 4 = B 4 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 1-A 0,A 3-A 2,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(A 3-A 2)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(A 3-A 2)
      omega
    · change A 2-A 0 = 2*(A 1-A 0)+0*(A 3-A 2)
      omega
    · change A 3-A 0 = 2*(A 1-A 0)+1*(A 3-A 2)
      omega
    · change A 4-A 0 = 3*(A 1-A 0)+1*(A 3-A 2)
      omega
    · change A 5-A 0 = 4*(A 1-A 0)+1*(A 3-A 2)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(A 3-A 2)
      omega
    · change B 1-B 0 = 1*(A 1-A 0)+0*(A 3-A 2)
      omega
    · change B 2-B 0 = 2*(A 1-A 0)+0*(A 3-A 2)
      omega
    · change B 3-B 0 = 3*(A 1-A 0)+0*(A 3-A 2)
      omega
    · change B 4-B 0 = 3*(A 1-A 0)+1*(A 3-A 2)
      omega
    · change B 5-B 0 = 4*(A 1-A 0)+1*(A 3-A 2)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5033 : coversAll 13072080960 13070245952 404012943081148747336858900634552827920 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5034 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 3 i) = B (skipIndex 4 i) + e) :
    Fits A B 39112745536 39131619904 := by
  have hA2 : A 2 < A 3 := _a (by decide)
  have hA3 : A 3 < A 4 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 1 = B 1 + e := he 1
  have he2 : A 2 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 3-A 2,A 4-A 3,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 3-A 2)+0*(A 4-A 3)
      omega
    · change A 1-A 0 = 1*(A 3-A 2)+1*(A 4-A 3)
      omega
    · change A 2-A 0 = 2*(A 3-A 2)+2*(A 4-A 3)
      omega
    · change A 3-A 0 = 3*(A 3-A 2)+2*(A 4-A 3)
      omega
    · change A 4-A 0 = 3*(A 3-A 2)+3*(A 4-A 3)
      omega
    · change A 5-A 0 = 4*(A 3-A 2)+4*(A 4-A 3)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 3-A 2)+0*(A 4-A 3)
      omega
    · change B 1-B 0 = 1*(A 3-A 2)+1*(A 4-A 3)
      omega
    · change B 2-B 0 = 2*(A 3-A 2)+2*(A 4-A 3)
      omega
    · change B 3-B 0 = 3*(A 3-A 2)+3*(A 4-A 3)
      omega
    · change B 4-B 0 = 4*(A 3-A 2)+3*(A 4-A 3)
      omega
    · change B 5-B 0 = 4*(A 3-A 2)+4*(A 4-A 3)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5034 : coversAll 39112745536 39131619904 42540488162594963914371746069569732608 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5035 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 3 i) = B (skipIndex 5 i) + e) :
    Fits A B 30522810944 39131619904 := by
  have hA2 : A 2 < A 3 := _a (by decide)
  have hA3 : A 3 < A 4 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 1 = B 1 + e := he 1
  have he2 : A 2 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 3-A 2,A 4-A 3,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 3-A 2)+0*(A 4-A 3)
      omega
    · change A 1-A 0 = 1*(A 3-A 2)+1*(A 4-A 3)
      omega
    · change A 2-A 0 = 2*(A 3-A 2)+2*(A 4-A 3)
      omega
    · change A 3-A 0 = 3*(A 3-A 2)+2*(A 4-A 3)
      omega
    · change A 4-A 0 = 3*(A 3-A 2)+3*(A 4-A 3)
      omega
    · change A 5-A 0 = 4*(A 3-A 2)+3*(A 4-A 3)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 3-A 2)+0*(A 4-A 3)
      omega
    · change B 1-B 0 = 1*(A 3-A 2)+1*(A 4-A 3)
      omega
    · change B 2-B 0 = 2*(A 3-A 2)+2*(A 4-A 3)
      omega
    · change B 3-B 0 = 3*(A 3-A 2)+3*(A 4-A 3)
      omega
    · change B 4-B 0 = 4*(A 3-A 2)+3*(A 4-A 3)
      omega
    · change B 5-B 0 = 4*(A 3-A 2)+4*(A 4-A 3)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5035 : coversAll 30522810944 39131619904 42540488162594963914371746069569732608 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5044 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 4 i) = B (skipIndex 4 i) + e) :
    Fits A B 13070245952 12952805440 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA3 : A 3 < A 4 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 1 = B 1 + e := he 1
  have he2 : A 2 = B 2 + e := he 2
  have he3 : A 3 = B 3 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 1-A 0,A 4-A 3,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(A 4-A 3)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(A 4-A 3)
      omega
    · change A 2-A 0 = 2*(A 1-A 0)+0*(A 4-A 3)
      omega
    · change A 3-A 0 = 3*(A 1-A 0)+0*(A 4-A 3)
      omega
    · change A 4-A 0 = 3*(A 1-A 0)+1*(A 4-A 3)
      omega
    · change A 5-A 0 = 4*(A 1-A 0)+1*(A 4-A 3)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(A 4-A 3)
      omega
    · change B 1-B 0 = 1*(A 1-A 0)+0*(A 4-A 3)
      omega
    · change B 2-B 0 = 2*(A 1-A 0)+0*(A 4-A 3)
      omega
    · change B 3-B 0 = 3*(A 1-A 0)+0*(A 4-A 3)
      omega
    · change B 4-B 0 = 4*(A 1-A 0)+0*(A 4-A 3)
      omega
    · change B 5-B 0 = 4*(A 1-A 0)+1*(A 4-A 3)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5044 : coversAll 13070245952 12952805440 404012943081148752060378302809798414336 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5045 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 4 i) = B (skipIndex 5 i) + e) :
    Fits A B 39249060416 47855772224 := by
  have hA3 : A 3 < A 4 := _a (by decide)
  have hA4 : A 4 < A 5 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 1 = B 1 + e := he 1
  have he2 : A 2 = B 2 + e := he 2
  have he3 : A 3 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 5-A 4,A 4-A 3,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 5-A 4)+0*(A 4-A 3)
      omega
    · change A 1-A 0 = 1*(A 5-A 4)+1*(A 4-A 3)
      omega
    · change A 2-A 0 = 2*(A 5-A 4)+2*(A 4-A 3)
      omega
    · change A 3-A 0 = 3*(A 5-A 4)+3*(A 4-A 3)
      omega
    · change A 4-A 0 = 3*(A 5-A 4)+4*(A 4-A 3)
      omega
    · change A 5-A 0 = 4*(A 5-A 4)+4*(A 4-A 3)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 5-A 4)+0*(A 4-A 3)
      omega
    · change B 1-B 0 = 1*(A 5-A 4)+1*(A 4-A 3)
      omega
    · change B 2-B 0 = 2*(A 5-A 4)+2*(A 4-A 3)
      omega
    · change B 3-B 0 = 3*(A 5-A 4)+3*(A 4-A 3)
      omega
    · change B 4-B 0 = 4*(A 5-A 4)+4*(A 4-A 3)
      omega
    · change B 5-B 0 = 4*(A 5-A 4)+5*(A 4-A 3)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5045 : coversAll 39249060416 47855772224 43870040676314572917874546918763335680 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5055 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 0 i) + d)
    (he : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 5 i) + e) :
    Fits A B 12952805440 5436612672 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hA4 : A 4 < A 5 := _a (by decide)
  have hd0 : A 0 = B 1 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 0 = B 0 + e := he 0
  have he1 : A 1 = B 1 + e := he 1
  have he2 : A 2 = B 2 + e := he 2
  have he3 : A 3 = B 3 + e := he 3
  have he4 : A 4 = B 4 + e := he 4
  refine ⟨A 1-A 0,A 5-A 4,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change A 2-A 0 = 2*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change A 3-A 0 = 3*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change A 4-A 0 = 4*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change A 5-A 0 = 4*(A 1-A 0)+1*(A 5-A 4)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change B 1-B 0 = 1*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change B 2-B 0 = 2*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change B 3-B 0 = 3*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change B 4-B 0 = 4*(A 1-A 0)+0*(A 5-A 4)
      omega
    · change B 5-B 0 = 5*(A 1-A 0)+0*(A 5-A 4)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5055 : coversAll 12952805440 5436612672 404012943081149966317306954745347444736 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5100 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 1 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 0 i) + e) :
    Fits A B 14162895424 13072110080 := by
  have hA1 : A 1 < A 2 := _a (by decide)
  have hB0 : B 0 < B 1 := _b (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 1 + e := he 0
  have he1 : A 2 = B 2 + e := he 1
  have he2 : A 3 = B 3 + e := he 2
  have he3 : A 4 = B 4 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 2-A 1,B 1-B 0,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 2-A 1)+0*(B 1-B 0)
      omega
    · change A 1-A 0 = 1*(A 2-A 1)+1*(B 1-B 0)
      omega
    · change A 2-A 0 = 2*(A 2-A 1)+1*(B 1-B 0)
      omega
    · change A 3-A 0 = 3*(A 2-A 1)+1*(B 1-B 0)
      omega
    · change A 4-A 0 = 4*(A 2-A 1)+1*(B 1-B 0)
      omega
    · change A 5-A 0 = 5*(A 2-A 1)+1*(B 1-B 0)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 2-A 1)+0*(B 1-B 0)
      omega
    · change B 1-B 0 = 0*(A 2-A 1)+1*(B 1-B 0)
      omega
    · change B 2-B 0 = 1*(A 2-A 1)+1*(B 1-B 0)
      omega
    · change B 3-B 0 = 2*(A 2-A 1)+1*(B 1-B 0)
      omega
    · change B 4-B 0 = 3*(A 2-A 1)+1*(B 1-B 0)
      omega
    · change B 5-B 0 = 4*(A 2-A 1)+1*(B 1-B 0)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5100 : coversAll 14162895424 13072110080 9903520314499214981306777600 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5101 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 1 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 1 i) + e) :
    Fits A B 48929514048 39112446464 := by
  have hB0 : B 0 < B 1 := _b (by decide)
  have hB1 : B 1 < B 2 := _b (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 2 + e := he 1
  have he2 : A 3 = B 3 + e := he 2
  have he3 : A 4 = B 4 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨B 2-B 1,B 1-B 0,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(B 2-B 1)+0*(B 1-B 0)
      omega
    · change A 1-A 0 = 1*(B 2-B 1)+1*(B 1-B 0)
      omega
    · change A 2-A 0 = 2*(B 2-B 1)+2*(B 1-B 0)
      omega
    · change A 3-A 0 = 3*(B 2-B 1)+3*(B 1-B 0)
      omega
    · change A 4-A 0 = 4*(B 2-B 1)+4*(B 1-B 0)
      omega
    · change A 5-A 0 = 5*(B 2-B 1)+5*(B 1-B 0)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(B 2-B 1)+0*(B 1-B 0)
      omega
    · change B 1-B 0 = 0*(B 2-B 1)+1*(B 1-B 0)
      omega
    · change B 2-B 0 = 1*(B 2-B 1)+1*(B 1-B 0)
      omega
    · change B 3-B 0 = 2*(B 2-B 1)+2*(B 1-B 0)
      omega
    · change B 4-B 0 = 3*(B 2-B 1)+3*(B 1-B 0)
      omega
    · change B 5-B 0 = 4*(B 2-B 1)+4*(B 1-B 0)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5101 : coversAll 48929514048 39112446464 340365443675627990083756309067619897344 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5102 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 1 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 2 i) + e) :
    Fits A B 40203231808 30386196544 := by
  have hA1 : A 1 < A 2 := _a (by decide)
  have hB1 : B 1 < B 2 := _b (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 3 + e := he 2
  have he3 : A 4 = B 4 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 2-A 1,B 2-B 1,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 2-A 1)+0*(B 2-B 1)
      omega
    · change A 1-A 0 = 1*(A 2-A 1)+1*(B 2-B 1)
      omega
    · change A 2-A 0 = 2*(A 2-A 1)+1*(B 2-B 1)
      omega
    · change A 3-A 0 = 3*(A 2-A 1)+2*(B 2-B 1)
      omega
    · change A 4-A 0 = 4*(A 2-A 1)+3*(B 2-B 1)
      omega
    · change A 5-A 0 = 5*(A 2-A 1)+4*(B 2-B 1)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 2-A 1)+0*(B 2-B 1)
      omega
    · change B 1-B 0 = 1*(A 2-A 1)+0*(B 2-B 1)
      omega
    · change B 2-B 0 = 1*(A 2-A 1)+1*(B 2-B 1)
      omega
    · change B 3-B 0 = 2*(A 2-A 1)+1*(B 2-B 1)
      omega
    · change B 4-B 0 = 3*(A 2-A 1)+2*(B 2-B 1)
      omega
    · change B 5-B 0 = 4*(A 2-A 1)+3*(B 2-B 1)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5102 : coversAll 40203231808 30386196544 38685626228248675780399872 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5103 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 1 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 3 i) + e) :
    Fits A B 39112450624 29295677504 := by
  have hA1 : A 1 < A 2 := _a (by decide)
  have hA2 : A 2 < A 3 := _a (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 4 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 2-A 1,A 3-A 2,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 2-A 1)+0*(A 3-A 2)
      omega
    · change A 1-A 0 = 1*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change A 2-A 0 = 2*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change A 3-A 0 = 2*(A 2-A 1)+2*(A 3-A 2)
      omega
    · change A 4-A 0 = 3*(A 2-A 1)+3*(A 3-A 2)
      omega
    · change A 5-A 0 = 4*(A 2-A 1)+4*(A 3-A 2)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 2-A 1)+0*(A 3-A 2)
      omega
    · change B 1-B 0 = 1*(A 2-A 1)+0*(A 3-A 2)
      omega
    · change B 2-B 0 = 1*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change B 3-B 0 = 2*(A 2-A 1)+1*(A 3-A 2)
      omega
    · change B 4-B 0 = 2*(A 2-A 1)+2*(A 3-A 2)
      omega
    · change B 5-B 0 = 3*(A 2-A 1)+3*(A 3-A 2)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5103 : coversAll 39112450624 29295677504 340365443670713706331659327556141715472 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5104 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 1 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 4 i) + e) :
    Fits A B 38021960256 28223771136 := by
  have hA1 : A 1 < A 2 := _a (by decide)
  have hA2 : A 2 < A 3 := _a (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 3-A 2,A 2-A 1,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 3-A 2)+0*(A 2-A 1)
      omega
    · change A 1-A 0 = 1*(A 3-A 2)+1*(A 2-A 1)
      omega
    · change A 2-A 0 = 1*(A 3-A 2)+2*(A 2-A 1)
      omega
    · change A 3-A 0 = 2*(A 3-A 2)+2*(A 2-A 1)
      omega
    · change A 4-A 0 = 2*(A 3-A 2)+3*(A 2-A 1)
      omega
    · change A 5-A 0 = 3*(A 3-A 2)+4*(A 2-A 1)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 3-A 2)+0*(A 2-A 1)
      omega
    · change B 1-B 0 = 0*(A 3-A 2)+1*(A 2-A 1)
      omega
    · change B 2-B 0 = 1*(A 3-A 2)+1*(A 2-A 1)
      omega
    · change B 3-B 0 = 1*(A 3-A 2)+2*(A 2-A 1)
      omega
    · change B 4-B 0 = 2*(A 3-A 2)+2*(A 2-A 1)
      omega
    · change B 5-B 0 = 2*(A 3-A 2)+3*(A 2-A 1)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5104 : coversAll 38021960256 28223771136 310708989341548949127823360 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5105 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 1 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 5 i) + e) :
    Fits A B 29432025664 28223771136 := by
  have hA1 : A 1 < A 2 := _a (by decide)
  have hA2 : A 2 < A 3 := _a (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 2 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 3-A 2,A 2-A 1,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 3-A 2)+0*(A 2-A 1)
      omega
    · change A 1-A 0 = 1*(A 3-A 2)+1*(A 2-A 1)
      omega
    · change A 2-A 0 = 1*(A 3-A 2)+2*(A 2-A 1)
      omega
    · change A 3-A 0 = 2*(A 3-A 2)+2*(A 2-A 1)
      omega
    · change A 4-A 0 = 2*(A 3-A 2)+3*(A 2-A 1)
      omega
    · change A 5-A 0 = 3*(A 3-A 2)+3*(A 2-A 1)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 3-A 2)+0*(A 2-A 1)
      omega
    · change B 1-B 0 = 0*(A 3-A 2)+1*(A 2-A 1)
      omega
    · change B 2-B 0 = 1*(A 3-A 2)+1*(A 2-A 1)
      omega
    · change B 3-B 0 = 1*(A 3-A 2)+2*(A 2-A 1)
      omega
    · change B 4-B 0 = 2*(A 3-A 2)+2*(A 2-A 1)
      omega
    · change B 5-B 0 = 2*(A 3-A 2)+3*(A 2-A 1)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5105 : coversAll 29432025664 28223771136 310708989341548949127823360 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5201 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 2 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 1 i) + e) :
    Fits A B 14162894912 13072109632 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hB1 : B 1 < B 2 := _b (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 1 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 2 + e := he 1
  have he2 : A 3 = B 3 + e := he 2
  have he3 : A 4 = B 4 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 1-A 0,B 2-B 1,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(B 2-B 1)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(B 2-B 1)
      omega
    · change A 2-A 0 = 2*(A 1-A 0)+1*(B 2-B 1)
      omega
    · change A 3-A 0 = 3*(A 1-A 0)+1*(B 2-B 1)
      omega
    · change A 4-A 0 = 4*(A 1-A 0)+1*(B 2-B 1)
      omega
    · change A 5-A 0 = 5*(A 1-A 0)+1*(B 2-B 1)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(B 2-B 1)
      omega
    · change B 1-B 0 = 1*(A 1-A 0)+0*(B 2-B 1)
      omega
    · change B 2-B 0 = 1*(A 1-A 0)+1*(B 2-B 1)
      omega
    · change B 3-B 0 = 2*(A 1-A 0)+1*(B 2-B 1)
      omega
    · change B 4-B 0 = 3*(A 1-A 0)+1*(B 2-B 1)
      omega
    · change B 5-B 0 = 4*(A 1-A 0)+1*(B 2-B 1)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5201 : coversAll 14162894912 13072109632 17593796789760 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5202 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 2 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 2 i) + e) :
    Fits A B 48929514048 39112479296 := by
  have hB1 : B 1 < B 2 := _b (by decide)
  have hB2 : B 2 < B 3 := _b (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 1 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 3 + e := he 2
  have he3 : A 4 = B 4 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨B 3-B 2,B 2-B 1,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(B 3-B 2)+0*(B 2-B 1)
      omega
    · change A 1-A 0 = 1*(B 3-B 2)+1*(B 2-B 1)
      omega
    · change A 2-A 0 = 2*(B 3-B 2)+2*(B 2-B 1)
      omega
    · change A 3-A 0 = 3*(B 3-B 2)+3*(B 2-B 1)
      omega
    · change A 4-A 0 = 4*(B 3-B 2)+4*(B 2-B 1)
      omega
    · change A 5-A 0 = 5*(B 3-B 2)+5*(B 2-B 1)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(B 3-B 2)+0*(B 2-B 1)
      omega
    · change B 1-B 0 = 1*(B 3-B 2)+1*(B 2-B 1)
      omega
    · change B 2-B 0 = 1*(B 3-B 2)+2*(B 2-B 1)
      omega
    · change B 3-B 0 = 2*(B 3-B 2)+2*(B 2-B 1)
      omega
    · change B 4-B 0 = 3*(B 3-B 2)+3*(B 2-B 1)
      omega
    · change B 5-B 0 = 4*(B 3-B 2)+4*(B 2-B 1)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5202 : coversAll 48929514048 39112479296 14174016995229568205568 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5203 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 2 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 3 i) + e) :
    Fits A B 47838732864 38021960256 := by
  have hA2 : A 2 < A 3 := _a (by decide)
  have hB2 : B 2 < B 3 := _b (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 1 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 4 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨B 3-B 2,A 3-A 2,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(B 3-B 2)+0*(A 3-A 2)
      omega
    · change A 1-A 0 = 1*(B 3-B 2)+1*(A 3-A 2)
      omega
    · change A 2-A 0 = 2*(B 3-B 2)+2*(A 3-A 2)
      omega
    · change A 3-A 0 = 2*(B 3-B 2)+3*(A 3-A 2)
      omega
    · change A 4-A 0 = 3*(B 3-B 2)+4*(A 3-A 2)
      omega
    · change A 5-A 0 = 4*(B 3-B 2)+5*(A 3-A 2)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(B 3-B 2)+0*(A 3-A 2)
      omega
    · change B 1-B 0 = 1*(B 3-B 2)+1*(A 3-A 2)
      omega
    · change B 2-B 0 = 1*(B 3-B 2)+2*(A 3-A 2)
      omega
    · change B 3-B 0 = 2*(B 3-B 2)+2*(A 3-A 2)
      omega
    · change B 4-B 0 = 2*(B 3-B 2)+3*(A 3-A 2)
      omega
    · change B 5-B 0 = 3*(B 3-B 2)+4*(A 3-A 2)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5203 : coversAll 47838732864 38021960256 7268614378383150317699104 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5204 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 2 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 4 i) + e) :
    Fits A B 39112745536 29314556480 := by
  have hA2 : A 2 < A 3 := _a (by decide)
  have hA3 : A 3 < A 4 := _a (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 1 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 3-A 2,A 4-A 3,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 3-A 2)+0*(A 4-A 3)
      omega
    · change A 1-A 0 = 1*(A 3-A 2)+1*(A 4-A 3)
      omega
    · change A 2-A 0 = 2*(A 3-A 2)+2*(A 4-A 3)
      omega
    · change A 3-A 0 = 3*(A 3-A 2)+2*(A 4-A 3)
      omega
    · change A 4-A 0 = 3*(A 3-A 2)+3*(A 4-A 3)
      omega
    · change A 5-A 0 = 4*(A 3-A 2)+4*(A 4-A 3)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 3-A 2)+0*(A 4-A 3)
      omega
    · change B 1-B 0 = 1*(A 3-A 2)+1*(A 4-A 3)
      omega
    · change B 2-B 0 = 2*(A 3-A 2)+1*(A 4-A 3)
      omega
    · change B 3-B 0 = 2*(A 3-A 2)+2*(A 4-A 3)
      omega
    · change B 4-B 0 = 3*(A 3-A 2)+2*(A 4-A 3)
      omega
    · change B 5-B 0 = 3*(A 3-A 2)+3*(A 4-A 3)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5204 : coversAll 39112745536 29314556480 309938486139916282791735296 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5205 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 2 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 5 i) + e) :
    Fits A B 30522810944 29314556480 := by
  have hA2 : A 2 < A 3 := _a (by decide)
  have hA3 : A 3 < A 4 := _a (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 1 + d := hd 1
  have hd2 : A 2 = B 3 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 3-A 2,A 4-A 3,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 3-A 2)+0*(A 4-A 3)
      omega
    · change A 1-A 0 = 1*(A 3-A 2)+1*(A 4-A 3)
      omega
    · change A 2-A 0 = 2*(A 3-A 2)+2*(A 4-A 3)
      omega
    · change A 3-A 0 = 3*(A 3-A 2)+2*(A 4-A 3)
      omega
    · change A 4-A 0 = 3*(A 3-A 2)+3*(A 4-A 3)
      omega
    · change A 5-A 0 = 4*(A 3-A 2)+3*(A 4-A 3)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 3-A 2)+0*(A 4-A 3)
      omega
    · change B 1-B 0 = 1*(A 3-A 2)+1*(A 4-A 3)
      omega
    · change B 2-B 0 = 2*(A 3-A 2)+1*(A 4-A 3)
      omega
    · change B 3-B 0 = 2*(A 3-A 2)+2*(A 4-A 3)
      omega
    · change B 4-B 0 = 3*(A 3-A 2)+2*(A 4-A 3)
      omega
    · change B 5-B 0 = 3*(A 3-A 2)+3*(A 4-A 3)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5205 : coversAll 30522810944 29314556480 309862891382702221049212928 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5302 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 3 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 2 i) + e) :
    Fits A B 44583682560 35857433088 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hB2 : B 2 < B 3 := _b (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 1 + d := hd 1
  have hd2 : A 2 = B 2 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 3 + e := he 2
  have he3 : A 4 = B 4 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨B 3-B 2,A 1-A 0,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(B 3-B 2)+0*(A 1-A 0)
      omega
    · change A 1-A 0 = 0*(B 3-B 2)+1*(A 1-A 0)
      omega
    · change A 2-A 0 = 0*(B 3-B 2)+2*(A 1-A 0)
      omega
    · change A 3-A 0 = 1*(B 3-B 2)+3*(A 1-A 0)
      omega
    · change A 4-A 0 = 1*(B 3-B 2)+4*(A 1-A 0)
      omega
    · change A 5-A 0 = 1*(B 3-B 2)+5*(A 1-A 0)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(B 3-B 2)+0*(A 1-A 0)
      omega
    · change B 1-B 0 = 0*(B 3-B 2)+1*(A 1-A 0)
      omega
    · change B 2-B 0 = 0*(B 3-B 2)+2*(A 1-A 0)
      omega
    · change B 3-B 0 = 1*(B 3-B 2)+2*(A 1-A 0)
      omega
    · change B 4-B 0 = 1*(B 3-B 2)+3*(A 1-A 0)
      omega
    · change B 5-B 0 = 1*(B 3-B 2)+4*(A 1-A 0)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5302 : coversAll 44583682560 35857433088 151152620939976065941504 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5303 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 3 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 3 i) + e) :
    Fits A B 48929514048 39112745536 := by
  have hB2 : B 2 < B 3 := _b (by decide)
  have hB3 : B 3 < B 4 := _b (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 1 + d := hd 1
  have hd2 : A 2 = B 2 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 4 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨B 3-B 2,B 4-B 3,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(B 3-B 2)+0*(B 4-B 3)
      omega
    · change A 1-A 0 = 1*(B 3-B 2)+1*(B 4-B 3)
      omega
    · change A 2-A 0 = 2*(B 3-B 2)+2*(B 4-B 3)
      omega
    · change A 3-A 0 = 3*(B 3-B 2)+3*(B 4-B 3)
      omega
    · change A 4-A 0 = 4*(B 3-B 2)+4*(B 4-B 3)
      omega
    · change A 5-A 0 = 5*(B 3-B 2)+5*(B 4-B 3)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(B 3-B 2)+0*(B 4-B 3)
      omega
    · change B 1-B 0 = 1*(B 3-B 2)+1*(B 4-B 3)
      omega
    · change B 2-B 0 = 2*(B 3-B 2)+2*(B 4-B 3)
      omega
    · change B 3-B 0 = 3*(B 3-B 2)+2*(B 4-B 3)
      omega
    · change B 4-B 0 = 3*(B 3-B 2)+3*(B 4-B 3)
      omega
    · change B 5-B 0 = 4*(B 3-B 2)+4*(B 4-B 3)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5303 : coversAll 48929514048 39112745536 7254440361403519802212353 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5304 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 3 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 4 i) + e) :
    Fits A B 47838995008 38040838720 := by
  have hA3 : A 3 < A 4 := _a (by decide)
  have hB3 : B 3 < B 4 := _b (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 1 + d := hd 1
  have hd2 : A 2 = B 2 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨B 4-B 3,A 4-A 3,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(B 4-B 3)+0*(A 4-A 3)
      omega
    · change A 1-A 0 = 1*(B 4-B 3)+1*(A 4-A 3)
      omega
    · change A 2-A 0 = 2*(B 4-B 3)+2*(A 4-A 3)
      omega
    · change A 3-A 0 = 3*(B 4-B 3)+3*(A 4-A 3)
      omega
    · change A 4-A 0 = 3*(B 4-B 3)+4*(A 4-A 3)
      omega
    · change A 5-A 0 = 4*(B 4-B 3)+5*(A 4-A 3)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(B 4-B 3)+0*(A 4-A 3)
      omega
    · change B 1-B 0 = 1*(B 4-B 3)+1*(A 4-A 3)
      omega
    · change B 2-B 0 = 2*(B 4-B 3)+2*(A 4-A 3)
      omega
    · change B 3-B 0 = 2*(B 4-B 3)+3*(A 4-A 3)
      omega
    · change B 4-B 0 = 3*(B 4-B 3)+3*(A 4-A 3)
      omega
    · change B 5-B 0 = 3*(B 4-B 3)+4*(A 4-A 3)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5304 : coversAll 47838995008 38040838720 340365443670791228828969041593397936128 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5305 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 3 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 5 i) + e) :
    Fits A B 39249060416 38040838720 := by
  have hA3 : A 3 < A 4 := _a (by decide)
  have hA4 : A 4 < A 5 := _a (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 1 + d := hd 1
  have hd2 : A 2 = B 2 + d := hd 2
  have hd3 : A 3 = B 4 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 5-A 4,A 4-A 3,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 5-A 4)+0*(A 4-A 3)
      omega
    · change A 1-A 0 = 1*(A 5-A 4)+1*(A 4-A 3)
      omega
    · change A 2-A 0 = 2*(A 5-A 4)+2*(A 4-A 3)
      omega
    · change A 3-A 0 = 3*(A 5-A 4)+3*(A 4-A 3)
      omega
    · change A 4-A 0 = 3*(A 5-A 4)+4*(A 4-A 3)
      omega
    · change A 5-A 0 = 4*(A 5-A 4)+4*(A 4-A 3)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 5-A 4)+0*(A 4-A 3)
      omega
    · change B 1-B 0 = 1*(A 5-A 4)+1*(A 4-A 3)
      omega
    · change B 2-B 0 = 2*(A 5-A 4)+2*(A 4-A 3)
      omega
    · change B 3-B 0 = 2*(A 5-A 4)+3*(A 4-A 3)
      omega
    · change B 4-B 0 = 3*(A 5-A 4)+3*(A 4-A 3)
      omega
    · change B 5-B 0 = 3*(A 5-A 4)+4*(A 4-A 3)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5305 : coversAll 39249060416 38040838720 340365443670771885978961719379183534080 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5403 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 4 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 3 i) + e) :
    Fits A B 14160764992 13070245952 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hB3 : B 3 < B 4 := _b (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 1 + d := hd 1
  have hd2 : A 2 = B 2 + d := hd 2
  have hd3 : A 3 = B 3 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 4 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 1-A 0,B 4-B 3,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(B 4-B 3)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(B 4-B 3)
      omega
    · change A 2-A 0 = 2*(A 1-A 0)+0*(B 4-B 3)
      omega
    · change A 3-A 0 = 3*(A 1-A 0)+0*(B 4-B 3)
      omega
    · change A 4-A 0 = 4*(A 1-A 0)+1*(B 4-B 3)
      omega
    · change A 5-A 0 = 5*(A 1-A 0)+1*(B 4-B 3)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(B 4-B 3)
      omega
    · change B 1-B 0 = 1*(A 1-A 0)+0*(B 4-B 3)
      omega
    · change B 2-B 0 = 2*(A 1-A 0)+0*(B 4-B 3)
      omega
    · change B 3-B 0 = 3*(A 1-A 0)+0*(B 4-B 3)
      omega
    · change B 4-B 0 = 3*(A 1-A 0)+1*(B 4-B 3)
      omega
    · change B 5-B 0 = 4*(A 1-A 0)+1*(B 4-B 3)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5403 : coversAll 14160764992 13070245952 362967836414430788522670533630578659329 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5404 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 4 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 4 i) + e) :
    Fits A B 48929514048 39131619904 := by
  have hB3 : B 3 < B 4 := _b (by decide)
  have hB4 : B 4 < B 5 := _b (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 1 + d := hd 1
  have hd2 : A 2 = B 2 + d := hd 2
  have hd3 : A 3 = B 3 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨B 4-B 3,B 5-B 4,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(B 4-B 3)+0*(B 5-B 4)
      omega
    · change A 1-A 0 = 1*(B 4-B 3)+1*(B 5-B 4)
      omega
    · change A 2-A 0 = 2*(B 4-B 3)+2*(B 5-B 4)
      omega
    · change A 3-A 0 = 3*(B 4-B 3)+3*(B 5-B 4)
      omega
    · change A 4-A 0 = 4*(B 4-B 3)+4*(B 5-B 4)
      omega
    · change A 5-A 0 = 5*(B 4-B 3)+5*(B 5-B 4)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(B 4-B 3)+0*(B 5-B 4)
      omega
    · change B 1-B 0 = 1*(B 4-B 3)+1*(B 5-B 4)
      omega
    · change B 2-B 0 = 2*(B 4-B 3)+2*(B 5-B 4)
      omega
    · change B 3-B 0 = 3*(B 4-B 3)+3*(B 5-B 4)
      omega
    · change B 4-B 0 = 4*(B 4-B 3)+3*(B 5-B 4)
      omega
    · change B 5-B 0 = 4*(B 4-B 3)+4*(B 5-B 4)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5404 : coversAll 48929514048 39131619904 1329552514396607462491778270230482944 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5405 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 4 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 5 i) + e) :
    Fits A B 40339579456 39131619904 := by
  have hA4 : A 4 < A 5 := _a (by decide)
  have hB4 : B 4 < B 5 := _b (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 1 + d := hd 1
  have hd2 : A 2 = B 2 + d := hd 2
  have hd3 : A 3 = B 3 + d := hd 3
  have hd4 : A 4 = B 5 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 5-A 4,B 5-B 4,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 5-A 4)+0*(B 5-B 4)
      omega
    · change A 1-A 0 = 1*(A 5-A 4)+1*(B 5-B 4)
      omega
    · change A 2-A 0 = 2*(A 5-A 4)+2*(B 5-B 4)
      omega
    · change A 3-A 0 = 3*(A 5-A 4)+3*(B 5-B 4)
      omega
    · change A 4-A 0 = 4*(A 5-A 4)+4*(B 5-B 4)
      omega
    · change A 5-A 0 = 5*(A 5-A 4)+4*(B 5-B 4)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 5-A 4)+0*(B 5-B 4)
      omega
    · change B 1-B 0 = 1*(A 5-A 4)+1*(B 5-B 4)
      omega
    · change B 2-B 0 = 2*(A 5-A 4)+2*(B 5-B 4)
      omega
    · change B 3-B 0 = 3*(A 5-A 4)+3*(B 5-B 4)
      omega
    · change B 4-B 0 = 4*(A 5-A 4)+3*(B 5-B 4)
      omega
    · change B 5-B 0 = 4*(A 5-A 4)+4*(B 5-B 4)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5405 : coversAll 40339579456 39131619904 1329552514396607462491778270230482944 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5504 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 5 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 4 i) + e) :
    Fits A B 14026547264 12952805440 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hB4 : B 4 < B 5 := _b (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 1 + d := hd 1
  have hd2 : A 2 = B 2 + d := hd 2
  have hd3 : A 3 = B 3 + d := hd 3
  have hd4 : A 4 = B 4 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 5 + e := he 4
  refine ⟨A 1-A 0,B 5-B 4,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(B 5-B 4)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(B 5-B 4)
      omega
    · change A 2-A 0 = 2*(A 1-A 0)+0*(B 5-B 4)
      omega
    · change A 3-A 0 = 3*(A 1-A 0)+0*(B 5-B 4)
      omega
    · change A 4-A 0 = 4*(A 1-A 0)+0*(B 5-B 4)
      omega
    · change A 5-A 0 = 5*(A 1-A 0)+1*(B 5-B 4)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(B 5-B 4)
      omega
    · change B 1-B 0 = 1*(A 1-A 0)+0*(B 5-B 4)
      omega
    · change B 2-B 0 = 2*(A 1-A 0)+0*(B 5-B 4)
      omega
    · change B 3-B 0 = 3*(A 1-A 0)+0*(B 5-B 4)
      omega
    · change B 4-B 0 = 4*(A 1-A 0)+0*(B 5-B 4)
      omega
    · change B 5-B 0 = 4*(A 1-A 0)+1*(B 5-B 4)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5504 : coversAll 14026547264 12952805440 385652981389369530748843968818455908352 := by decide +kernel

set_option maxHeartbeats 1600000 in
lemma shape5505 {A B : I → ℤ} (_a : StrictMono A) (_b : StrictMono B)
    {d e : ℤ} (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex 5 i) + d)
    (he : ∀ i : J, A (skipIndex 0 i) = B (skipIndex 5 i) + e) :
    Fits A B 5436612672 12952805440 := by
  have hA0 : A 0 < A 1 := _a (by decide)
  have hB4 : B 4 < B 5 := _b (by decide)
  have hd0 : A 0 = B 0 + d := hd 0
  have hd1 : A 1 = B 1 + d := hd 1
  have hd2 : A 2 = B 2 + d := hd 2
  have hd3 : A 3 = B 3 + d := hd 3
  have hd4 : A 4 = B 4 + d := hd 4
  have he0 : A 1 = B 0 + e := he 0
  have he1 : A 2 = B 1 + e := he 1
  have he2 : A 3 = B 2 + e := he 2
  have he3 : A 4 = B 3 + e := he 3
  have he4 : A 5 = B 4 + e := he 4
  refine ⟨A 1-A 0,B 5-B 4,by omega,by omega,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0-A 0 = 0*(A 1-A 0)+0*(B 5-B 4)
      omega
    · change A 1-A 0 = 1*(A 1-A 0)+0*(B 5-B 4)
      omega
    · change A 2-A 0 = 2*(A 1-A 0)+0*(B 5-B 4)
      omega
    · change A 3-A 0 = 3*(A 1-A 0)+0*(B 5-B 4)
      omega
    · change A 4-A 0 = 4*(A 1-A 0)+0*(B 5-B 4)
      omega
    · change A 5-A 0 = 5*(A 1-A 0)+0*(B 5-B 4)
      omega
  · intro i
    fin_cases i
    · change B 0-B 0 = 0*(A 1-A 0)+0*(B 5-B 4)
      omega
    · change B 1-B 0 = 1*(A 1-A 0)+0*(B 5-B 4)
      omega
    · change B 2-B 0 = 2*(A 1-A 0)+0*(B 5-B 4)
      omega
    · change B 3-B 0 = 3*(A 1-A 0)+0*(B 5-B 4)
      omega
    · change B 4-B 0 = 4*(A 1-A 0)+0*(B 5-B 4)
      omega
    · change B 5-B 0 = 4*(A 1-A 0)+1*(B 5-B 4)
      omega

set_option maxHeartbeats 2000000 in
theorem cert5505 : coversAll 5436612672 12952805440 404012943081148681243327803838578167808 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
lemma dispatch5 {A B : I → ℤ} (a : StrictMono A) (b : StrictMono B)
    {K : ℤ} (ne : K≠0) (o : Bool) (k : I) (prod : ∀ i, A i * B (rot o k i)=K)
    {d e : ℤ} (lt : d<e) {y z w : I}
    (hd : ∀ i : J, A (skipIndex 5 i) = B (skipIndex y i) + d)
    (he : ∀ i : J, A (skipIndex z i) = B (skipIndex w i) + e) :
    False := by
  have mem := allowed5 y z w (fit_compatible a b lt hd he)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact checked ne a.injective o k prod (shape5000 a b hd he) _ cert5000
  · exact checked ne a.injective o k prod (shape5001 a b hd he) _ cert5001
  · exact checked ne a.injective o k prod (shape5002 a b hd he) _ cert5002
  · exact checked ne a.injective o k prod (shape5003 a b hd he) _ cert5003
  · exact checked ne a.injective o k prod (shape5004 a b hd he) _ cert5004
  · exact checked ne a.injective o k prod (shape5005 a b hd he) _ cert5005
  · exact checked ne a.injective o k prod (shape5011 a b hd he) _ cert5011
  · exact checked ne a.injective o k prod (shape5012 a b hd he) _ cert5012
  · exact checked ne a.injective o k prod (shape5013 a b hd he) _ cert5013
  · exact checked ne a.injective o k prod (shape5014 a b hd he) _ cert5014
  · exact checked ne a.injective o k prod (shape5015 a b hd he) _ cert5015
  · exact checked ne a.injective o k prod (shape5022 a b hd he) _ cert5022
  · exact checked ne a.injective o k prod (shape5023 a b hd he) _ cert5023
  · exact checked ne a.injective o k prod (shape5024 a b hd he) _ cert5024
  · exact checked ne a.injective o k prod (shape5025 a b hd he) _ cert5025
  · exact checked ne a.injective o k prod (shape5033 a b hd he) _ cert5033
  · exact checked ne a.injective o k prod (shape5034 a b hd he) _ cert5034
  · exact checked ne a.injective o k prod (shape5035 a b hd he) _ cert5035
  · exact checked ne a.injective o k prod (shape5044 a b hd he) _ cert5044
  · exact checked ne a.injective o k prod (shape5045 a b hd he) _ cert5045
  · exact checked ne a.injective o k prod (shape5055 a b hd he) _ cert5055
  · exact checked ne a.injective o k prod (shape5100 a b hd he) _ cert5100
  · exact checked ne a.injective o k prod (shape5101 a b hd he) _ cert5101
  · exact checked ne a.injective o k prod (shape5102 a b hd he) _ cert5102
  · exact checked ne a.injective o k prod (shape5103 a b hd he) _ cert5103
  · exact checked ne a.injective o k prod (shape5104 a b hd he) _ cert5104
  · exact checked ne a.injective o k prod (shape5105 a b hd he) _ cert5105
  · exact checked ne a.injective o k prod (shape5201 a b hd he) _ cert5201
  · exact checked ne a.injective o k prod (shape5202 a b hd he) _ cert5202
  · exact checked ne a.injective o k prod (shape5203 a b hd he) _ cert5203
  · exact checked ne a.injective o k prod (shape5204 a b hd he) _ cert5204
  · exact checked ne a.injective o k prod (shape5205 a b hd he) _ cert5205
  · exact checked ne a.injective o k prod (shape5302 a b hd he) _ cert5302
  · exact checked ne a.injective o k prod (shape5303 a b hd he) _ cert5303
  · exact checked ne a.injective o k prod (shape5304 a b hd he) _ cert5304
  · exact checked ne a.injective o k prod (shape5305 a b hd he) _ cert5305
  · exact checked ne a.injective o k prod (shape5403 a b hd he) _ cert5403
  · exact checked ne a.injective o k prod (shape5404 a b hd he) _ cert5404
  · exact checked ne a.injective o k prod (shape5405 a b hd he) _ cert5405
  · exact checked ne a.injective o k prod (shape5504 a b hd he) _ cert5504
  · exact checked ne a.injective o k prod (shape5505 a b hd he) _ cert5505

theorem ordered_false {A B : I → ℤ} (a : StrictMono A) (b : StrictMono B)
    {K : ℤ} (ne : K≠0) (σ : I → I) (prod : ∀ i, A i * B (σ i)=K)
    {d e : ℤ} (lt : d<e)
    (hd : 5 ≤ ((Finset.univ.image A) ∩ (Finset.univ.image fun i => B i + d)).card)
    (he : 5 ≤ ((Finset.univ.image A) ∩ (Finset.univ.image fun i => B i + e)).card) :
    False := by
  obtain ⟨o,k,cyc⟩ := cyclic a b K ne σ prod
  obtain ⟨x,y,f⟩ := ordered a b d hd
  obtain ⟨z,w,g⟩ := ordered a b e he
  fin_cases x
  · exact dispatch0 a b ne o k cyc lt f g
  · exact dispatch1 a b ne o k cyc lt f g
  · exact dispatch2 a b ne o k cyc lt f g
  · exact dispatch3 a b ne o k cyc lt f g
  · exact dispatch4 a b ne o k cyc lt f g
  · exact dispatch5 a b ne o k cyc lt f g


end RigidOverlap

namespace RigidOverlap
open Finset Function

theorem no_two_shifts {T : Type} [Fintype T] (size : Fintype.card T=6)
    (A B : T → ℤ) (a : Injective A) (b : Injective B)
    (D : ℤ) (ne : D≠0) (prod : ∀ t, A t * B t = D)
    (d e : ℤ) (diff : d≠e)
    (hd : 5 ≤ ((univ.image A) ∩ (univ.image fun t => B t + d)).card)
    (he : 5 ≤ ((univ.image A) ∩ (univ.image fun t => B t + e)).card) : False := by
  let U := univ.image A
  let V := univ.image B
  have su : U.card = 6 := by
    unfold U
    rw [card_image_of_injective _ a,card_univ,size]
  have sv : V.card = 6 := by
    unfold V
    rw [card_image_of_injective _ b,card_univ,size]
  let X : I → ℤ := U.orderEmbOfFin su
  let Y : I → ℤ := V.orderEmbOfFin sv
  have sortedX : StrictMono X := (U.orderEmbOfFin su).strictMono
  have sortedY : StrictMono Y := (V.orderEmbOfFin sv).strictMono
  have xx : univ.image X = univ.image A := image_orderEmbOfFin_univ U su
  have yy : univ.image Y = univ.image B := image_orderEmbOfFin_univ V sv
  have paired (i : I) : ∃ j : I, X i * Y j = D := by
    obtain ⟨t,_,ht⟩ := mem_image.mp (show X i ∈ univ.image A by
      rw [← xx]; exact mem_image_of_mem _ (mem_univ _))
    obtain ⟨j,_,hj⟩ := mem_image.mp (show B t ∈ univ.image Y by
      rw [yy]; exact mem_image_of_mem _ (mem_univ _))
    exact ⟨j,by rw [hj,← ht,prod]⟩
  choose σ valσ using paired
  have ev (r : ℤ) :
      univ.image (fun i => Y i + r) = univ.image (fun t => B t + r) := by
    have h := congrArg (Finset.image (fun x : ℤ => x+r)) yy
    simpa only [image_image,Function.comp_def] using h
  rw [← xx,← ev d] at hd
  rw [← xx,← ev e] at he
  rcases lt_or_gt_of_ne diff with lt|lt
  · exact ordered_false sortedX sortedY ne σ valσ lt hd he
  exact ordered_false sortedX sortedY ne σ valσ lt he hd
end RigidOverlap

/-!
# A residue obstruction common to both quadratic signs

Given six target levels and their spare pairs, translate L to zero. Suppose
the levels are constant modulo d on each slot of one axis. If the product
is invertible modulo d, and d does not divide 3, all targets are congruent.
Thus both spare levels of each target must occur outside the five diagonal
slots carrying targets. Two such axes leave only four cells, too few even
for one spare per target.
-/
namespace SpareResidue
open Finset Function
open scoped Classical

variable {K : Type} [CommRing K]

lemma same {D x a b : K} (u : IsUnit D) (e : x*(a-x)=D) (f : x*(b-x)=D) :
    a=b := by
  have z : x*(a-b)=0 := by linear_combination e-f
  apply u.mul_left_cancel
  apply sub_eq_zero.mp
  rw [← mul_sub,← e,mul_right_comm,z,zero_mul]

theorem collapse (C : Finset K) (D : K) (unit : IsUnit D) (char : (3:K)≠0)
    (hits : ∀ t∈C, ∃ x y : K, x+y=t ∧ x*y=D ∧
      (∀ r∈C, x∈C ∨ x*(r-x)=D) ∧ (∀ r∈C, y∈C ∨ y*(r-y)=D))
    (a b : K) (ha : a∈C) (hb : b∈C) : a=b := by
  by_contra ne
  have inside (x : K) (h : ∀ r∈C, x∈C ∨ x*(r-x)=D) : x∈C := by
    by_contra ext
    exact ne (same unit ((h a ha).resolve_left ext) ((h b hb).resolve_left ext))
  choose x y root using fun t : C => hits t.val t.property
  let X : C → C := fun t => ⟨x t,inside _ (root t).2.2.1⟩
  let Y : C → C := fun t => ⟨y t,inside _ (root t).2.2.2⟩
  have fx (t) : x t*(t.val-x t)=D := by rw [← (root t).1,add_sub_cancel_left,(root t).2.1]
  have inj : Injective X := by
    intro i j e
    have h : x i=x j := congrArg Subtype.val e
    exact Subtype.ext (same unit (fx i) (h.symm ▸ fx j))
  have sur := Finite.surjective_of_injective inj
  have double (t : C) : x t=y t := by
    obtain ⟨k,h⟩ := sur (Y t)
    have ky : x k=y t := congrArg Subtype.val h
    have e : x k*(t.val-x k)=D := by
      rw [ky,← (root t).1,add_sub_cancel_right,mul_comm,(root t).2.1]
    have eq : k=t := Subtype.ext (same unit (fx k) e)
    rwa [eq] at ky
  have four (t : C) : t.val^2=4*D := by
    rw [← (root t).2.1,← (root t).1,double t]
    ring
  let t : C := ⟨a,ha⟩
  have eq : (x t)^2=4*D := four (X t)
  have eq' : (x t)^2=D := by rw [pow_two,← (root t).2.1,← double t]
  apply char
  apply unit.mul_right_cancel
  linear_combination eq' - eq

variable {E : Type}

def covers (C : Finset ℤ) (w : E → ℤ) (D : ℤ) (slot : E → Fin 7) : Prop :=
  ∀ i t, t∈C → ∃ e, slot e=i ∧ (w e∈C ∨ w e*(t-w e)=D)

def sparePairs (C : Finset ℤ) (w : E → ℤ) (D : ℤ) : Prop :=
  ∀ t∈C, ∃ a b, w a+w b=t ∧ w a*w b=D

def separated (C : Finset ℤ) (w : E → ℤ) (D : ℤ) (slot : E → Fin 7) : Prop :=
  ∀ x y, slot x=slot y → w x∈C → ∀ t∈C, w y*(t-w y)≠D

lemma avoid (C : Finset ℤ) (w : E → ℤ) (D : ℤ) (slot : E → Fin 7)
    (bad : separated C w D slot)
    (B : Finset (Fin 7)) (used : ∀ i∈B, ∃ e, slot e=i ∧ w e∈C)
    (t) (ht : t∈C) (x) (e : w x*(t-w x)=D) : slot x∉B := by
  intro h
  obtain ⟨y,hy,ty⟩ := used (slot x) h
  exact bad _ _ hy ty t ht e

def overlap {C : Finset ℤ} (A B : C → ℤ) (d : ℤ) : ℕ :=
  ((univ.image A) ∩ (univ.image fun t => B t+d)).card

lemma overlap_lower (C : Finset ℤ) (sz : C.card=6) (A B : C → ℤ)
    (a : Injective A) (b : Injective B) (d : ℤ) (U : Fin 7 → ℤ)
    (fst : ∀ t, ∃ i, U i=A t) (snd : ∀ t, ∃ i, U i=B t+d) : 5 ≤ overlap A B d := by
  let f := fun t => B t+d
  have inj : Injective f := fun _ _ e => b (add_right_cancel e)
  have sub : univ.image A ∪ univ.image f ⊆ univ.image U := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨t,_,rfl⟩ := mem_image.mp h
      obtain ⟨i,hi⟩ := fst t
      exact mem_image.mpr ⟨i,mem_univ _,hi⟩
    · obtain ⟨t,_,rfl⟩ := mem_image.mp h
      obtain ⟨i,hi⟩ := snd t
      exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  have le := (card_le_card sub).trans card_image_le
  rw [card_univ,Fintype.card_fin] at le
  have eq := card_union_add_card_inter (univ.image A) (univ.image f)
  rw [card_image_of_injective _ a,card_image_of_injective _ inj,card_univ,
    Fintype.card_coe,sz] at eq
  change 5 ≤ (univ.image A ∩ univ.image f).card
  omega

lemma overlap_zero (C : Finset ℤ) (A B : C → ℤ) (D : ℤ) (nz : D≠0)
    (sum : ∀ t, A t+B t=t.val) (prod : ∀ t, A t*B t=D) :
    overlap A B 0 ≤ 2 := by
  have square (x) (hx : x ∈ univ.image A ∩ univ.image B) : x^2=D := by
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp ha
    obtain ⟨u,_,e⟩ := mem_image.mp hb
    have p := prod u
    rw [e,mul_comm] at p
    have ne := left_ne_zero_of_mul ((prod t).trans_ne nz)
    have eq := mul_left_cancel₀ ne (p.trans (prod t).symm)
    have id : u=t := Subtype.ext (by rw [← sum,← sum t,eq,e,add_comm])
    rw [id] at e
    rw [pow_two,← prod t,e]
  simp only [overlap,add_zero]
  rcases (univ.image A ∩ univ.image B).eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h,card_empty]
    decide
  have sub : univ.image A ∩ univ.image B ⊆ {x,-x} := by
    intro y hy
    have q := (square y hy).trans (square x hx).symm
    simpa only [mem_insert,mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp q
  have le := (card_le_card sub).trans (card_insert_le x {-x})
  rw [card_singleton] at le
  exact le

/-- Once this finite configuration is excluded, any modulus witnessing
a collapsed axis gives a contradiction. -/
def TwoShifts : Prop :=
  ∃ (C : Finset ℤ) (A B : C → ℤ) (D d e : ℤ),
    C.card=6 ∧ D≠0 ∧ Injective A ∧ Injective B ∧
    (∀ t, A t+B t=t.val) ∧ (∀ t, A t*B t=D) ∧
    d≠0 ∧ e≠0 ∧ d≠e ∧ 5≤overlap A B d ∧ 5≤overlap A B e

set_option maxHeartbeats 600000 in
theorem shift_obstruction (C : Finset ℤ) (w : E → ℤ) (D : ℤ) (sz : C.card=6) (nz : D≠0)
    (slot : E → Fin 7) (_ok : covers C w D slot) (bad : separated C w D slot)
    (used : Finset (Fin 7)) (five : used.card=5)
    (hit : ∀ i∈used, ∃ e, slot e=i ∧ w e∈C)
    (pairs : ∀ t∈C, ∃ x y, slot x≠slot y ∧ w x+w y=t ∧ w x*w y=D)
    (k h U V : Fin 7 → ℤ)
    (one : ∀ e, ∃ j, w e=k (slot e)+U j)
    (two : ∀ e, ∃ j, w e=h (slot e)+V j)
    (diff : ∀ i j, k i-k j=h i-h j → k i=k j) :
    TwoShifts := by
  have sp : sparePairs C w D := by
    intro t ht
    obtain ⟨x,y,_,s,p⟩ := pairs t ht
    exact ⟨x,y,s,p⟩
  have remain : (univ \ used).card=2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,five]
  obtain ⟨i,j,_,eq⟩ := card_eq_two.mp remain
  have orientation (t : C) : ∃ x y, slot x=i ∧ slot y=j ∧ w x+w y=t.val ∧ w x*w y=D := by
    obtain ⟨x,y,ne,s,p⟩ := pairs t.val t.property
    have pos (e) (q : w e*(t.val-w e)=D) : slot e=i ∨ slot e=j := by
      have mem : slot e ∈ univ \ used :=
        mem_sdiff.mpr ⟨mem_univ _,avoid C w D slot bad used hit _ t.property _ q⟩
      simpa only [eq,mem_insert,mem_singleton] using mem
    have a := pos x (by rw [← s,add_sub_cancel_left,p])
    have b := pos y (by rw [← s,add_sub_cancel_right,mul_comm,p])
    rcases a with a|a
    · exact ⟨x,y,a,b.resolve_left (fun e => ne (a.trans e.symm)),s,p⟩
    exact ⟨y,x,b.resolve_right (fun e => ne (a.trans e.symm)),a,
      (add_comm _ _).trans s,(mul_comm _ _).trans p⟩
  choose x y info using orientation
  let A := fun t => w (x t)
  let B := fun t => w (y t)
  have sum (t) : A t+B t=t.val := (info t).2.2.1
  have prod (t) : A t*B t=D := (info t).2.2.2
  have a : Injective A := by
    intro t u e
    have p := prod t
    rw [e] at p
    have q := mul_left_cancel₀ (left_ne_zero_of_mul (p.trans_ne nz)) (p.trans (prod u).symm)
    exact Subtype.ext (by rw [← sum,← sum u,e,q])
  have b : Injective B := by
    intro t u e
    have p := prod t
    rw [e] at p
    have q := mul_right_cancel₀ (right_ne_zero_of_mul (p.trans_ne nz)) (p.trans (prod u).symm)
    exact Subtype.ext (by rw [← sum,← sum u,e,q])
  have common (K W : Fin 7 → ℤ) (form : ∀ e, ∃ j, w e=K (slot e)+W j) :
      5 ≤ overlap A B (K i-K j) := by
    apply overlap_lower C sz A B a b _ (fun z => K i + W z)
    · intro t
      obtain ⟨z,hz⟩ := form (x t)
      rw [(info t).1] at hz
      exact ⟨z,hz.symm⟩
    · intro t
      obtain ⟨z,hz⟩ := form (y t)
      rw [(info t).2.1] at hz
      exact ⟨z,by unfold B;rw [hz];ring⟩
  have d := common k U one
  have e := common h V two
  have nonzero (v) (le : 5≤overlap A B v) : v≠0 := by
    intro z
    rw [z] at le
    have := overlap_zero C A B D nz sum prod
    omega
  exact ⟨C,A,B,D,_,_,sz,nz,a,b,sum,prod,nonzero _ d,nonzero _ e,
    fun same => nonzero _ d (sub_eq_zero.mpr (diff i j same)),d,e⟩


lemma two_impossible : ¬ TwoShifts := by
  rintro ⟨C,A,B,D,d,e,sz,nz,a,b,_,prod,_,_,diff,hd,he⟩
  exact RigidOverlap.no_two_shifts (by rwa [Fintype.card_coe]) A B a b D nz prod d e diff hd he

lemma not_single_slot (C : Finset ℤ) (w : E → ℤ) (D : ℤ) (sz : C.card=6) (nz : D≠0)
    (slot : E → Fin 7) (pairs : sparePairs C w D) (k U : Fin 7 → ℤ)
    (one : ∀ e, ∃ j, w e=k (slot e)+U j) (i : Fin 7)
    (single : ∀ t∈C, ∀ e, w e*(t-w e)=D → slot e=i) : False := by
  choose x y info using fun t : C => pairs t.val t.property
  let A := fun t => w (x t)
  let B := fun t => w (y t)
  have sum (t) : A t+B t=t.val := (info t).1
  have prod (t) : A t*B t=D := (info t).2
  have a : Injective A := by
    intro t u e
    have p := prod t
    rw [e] at p
    have q := mul_left_cancel₀ (left_ne_zero_of_mul (p.trans_ne nz)) (p.trans (prod u).symm)
    exact Subtype.ext (by rw [← sum,← sum u,e,q])
  have b : Injective B := by
    intro t u e
    have p := prod t
    rw [e] at p
    have q := mul_right_cancel₀ (right_ne_zero_of_mul (p.trans_ne nz)) (p.trans (prod u).symm)
    exact Subtype.ext (by rw [← sum,← sum u,e,q])
  have cover : 5 ≤ overlap A B 0 := by
    apply overlap_lower C sz A B a b 0 (fun j => k i + U j)
    · intro t
      obtain ⟨j,hj⟩ := one (x t)
      rw [single t t.property (x t) (by rw [← (info t).1, add_sub_cancel_left,(info t).2])] at hj
      exact ⟨j,hj.symm⟩
    · intro t
      obtain ⟨j,hj⟩ := one (y t)
      rw [single t t.property (y t) (by rw [← (info t).1,add_sub_cancel_right,mul_comm,(info t).2])] at hj
      exact ⟨j,by rw [add_zero]; exact hj.symm⟩
  have upper := overlap_zero C A B D nz sum prod
  omega

lemma dual (x y z t D : ℤ) (s : x+y=t) (p : x*y=D) (r : z*(t-z)=D) :
    z=x ∨ z=y := by
  have f : (z-x)*(z-y)=0 := by linear_combination -r+p-z*s
  exact (mul_eq_zero.mp f).imp sub_eq_zero.mp sub_eq_zero.mp

/-- Under separation the five marked slots cannot contain
any spare. The remaining two slots each represent every target. If two
chosen roots initially occupy the same slot, use the representation from
the other slot and keep the complementary root in the first one. -/
theorem axis_contact (C : Finset ℤ) (w : E → ℤ) (D : ℤ) (sz : C.card=6) (nz : D≠0)
    (slot : E → Fin 7) (ok : covers C w D slot)
    (used : Finset (Fin 7)) (five : used.card=5)
    (hit : ∀ i∈used, ∃ e, slot e=i ∧ w e∈C)
    (sp : sparePairs C w D)
    (k h U V : Fin 7 → ℤ)
    (one : ∀ e, ∃ j, w e=k (slot e)+U j)
    (two : ∀ e, ∃ j, w e=h (slot e)+V j)
    (diff : ∀ i j, k i-k j=h i-h j → k i=k j) :
    ¬ separated C w D slot := by
  intro bad
  have remain : (univ \ used).card=2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,five]
  obtain ⟨i,j,ij,eq⟩ := card_eq_two.mp remain
  have root (t) (ht : t∈C) (e) (q : w e*(t-w e)=D) : slot e=i ∨ slot e=j := by
    have mem : slot e ∈ univ \ used :=
      mem_sdiff.mpr ⟨mem_univ _,avoid C w D slot bad used hit _ ht _ q⟩
    simpa only [eq,mem_insert,mem_singleton] using mem
  have free (a : Fin 7) (ha : a=i ∨ a=j) (e) (ea : slot e=a) (m : w e∈C) : False := by
    have deny (t) (ht : t∈C) (f) (q : w f*(t-w f)=D) : slot f≠a :=
      fun ax => avoid C w D slot bad {a} (by
        intro u hu
        rw [mem_singleton] at hu
        exact ⟨e,hu.symm ▸ ea,m⟩) _ ht _ q (mem_singleton.mpr ax)
    rcases ha with rfl|rfl
    · exact not_single_slot C w D sz nz slot sp k U one j (fun t ht f q =>
        (root t ht f q).resolve_left (deny t ht f q))
    exact not_single_slot C w D sz nz slot sp k U one i (fun t ht f q =>
      (root t ht f q).resolve_right (deny t ht f q))
  apply two_impossible
  refine shift_obstruction C w D sz nz slot ok bad used five hit ?_ k h U V one two diff
  intro t ht
  obtain ⟨x,y,s,p⟩ := sp t ht
  by_cases xy : slot x=slot y
  case neg => exact ⟨x,y,xy,s,p⟩
  have other : ∃ a, (a=i ∨ a=j) ∧ slot x≠a := by
    by_cases xi : slot x=i
    · exact ⟨j,Or.inr rfl,xi.trans_ne ij⟩
    exact ⟨i,Or.inl rfl,xi⟩
  obtain ⟨a,ha,nxa⟩ := other
  obtain ⟨z,hz,q⟩ := ok a t ht
  have r := q.resolve_left (free a ha z hz)
  have n : slot x≠slot z := nxa ∘ (·.trans hz)
  rcases dual _ _ _ _ _ s p r with zx|zy
  · exact ⟨z,y,fun e => n (xy.trans e.symm),by rw [zx,s],by rw [zx,p]⟩
  exact ⟨x,z,n,by rw [zy,s],by rw [zy,p]⟩

end SpareResidue



namespace SpareResidue
open Finset Function
open scoped Classical

def Closed (C : Finset ℤ) (D m : ℤ) : Prop :=
  ∀ t∈C, ∃ x∈C, ∃ y∈C, m ∣ x+y-t ∧ m ∣ x*y-D

theorem closed_unit {C : Finset ℤ} (ne : C.Nonempty)
    (D : ℤ) (m : ℕ) (unit : IsUnit (D:ZMod m))
    (closed : Closed C D m) : (m:ℤ) ∣ 3*D := by
  by_cases good : (m:ℤ) ∣ 3
  · exact dvd_mul_of_dvd_left good _
  have char : (3:ZMod m)≠0 := by
    simpa using mt (ZMod.intCast_zmod_eq_zero_iff_dvd (3:ℤ) m).mp good
  let S := C.image (fun x : ℤ => (x:ZMod m))
  have hits (t) (ht : t∈S) : ∃ x∈S, ∃ y∈S, x+y=t ∧ x*y=D := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨x,hx,y,hy,s,p⟩ := closed _ hu
    refine ⟨x,mem_image_of_mem _ hx,y,mem_image_of_mem _ hy,?_,?_⟩
    · simpa only [Int.cast_sub,Int.cast_add,sub_eq_zero] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr s
    simpa only [Int.cast_sub,Int.cast_mul,sub_eq_zero] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr p
  have equal := collapse S (D:ZMod m) unit char (by
    intro t ht
    obtain ⟨x,hx,y,hy,s,p⟩ := hits _ ht
    exact ⟨x,y,s,p,fun _ _ => Or.inl hx,fun _ _ => Or.inl hy⟩)
  obtain ⟨t,ht⟩ := ne.image (fun x : ℤ => (x:ZMod m))
  obtain ⟨x,hx,y,hy,s,p⟩ := hits _ ht
  have z : x=0 := add_eq_right.mp (s.trans (equal _ _ ht hy))
  rw [z,zero_mul] at p
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
  rw [Int.cast_mul,← p,mul_zero]

theorem reduced {C : Finset ℤ} {D p : ℤ} (non : C.Nonempty) (hp : Prime p)
    (dp : p ∣ D) (n : ℕ)
    (cl : Closed C D (p^(n+2))) :
    ∃ C' : Finset ℤ, C'.Nonempty ∧ ∃ D' : ℤ, D = p^2*D' ∧ Closed C' D' (p^n) := by
  let B := C.filter fun x => p ∣ x
  have split (t) (ht : t∈C) : ∃ x∈C, ∃ y∈C,
      p^(n+2) ∣ x+y-t ∧ p^(n+2) ∣ x*y-D ∧
      (p ∣ x ∨ p ∣ y) ∧ (p ∣ t → p ∣ x ∧ p ∣ y) := by
    obtain ⟨x,hx,y,hy,h,g⟩ := cl _ ht
    have p1 : p ∣ p^(n+2) := dvd_pow_self _ (by omega)
    have xy : p ∣ x*y := by
      have a := dvd_add (p1.trans g) dp
      rwa [sub_add_cancel] at a
    have choice := hp.dvd_or_dvd xy
    refine ⟨x,hx,y,hy,h,g,choice,fun td => ?_⟩
    have sum := dvd_add (p1.trans h) td
    rw [sub_add_cancel] at sum
    rcases choice with a|a
    · exact ⟨a,by simpa using (dvd_sub sum a)⟩
    exact ⟨by simpa using (dvd_sub sum a),a⟩
  obtain ⟨t,ht⟩ := non
  have bn : B.Nonempty := by
    obtain ⟨x,hx,y,hy,_,_,q,_⟩ := split _ ht
    rcases q with q|q
    · exact ⟨x,mem_filter.mpr ⟨hx,q⟩⟩
    exact ⟨y,mem_filter.mpr ⟨hy,q⟩⟩
  obtain ⟨z,hz⟩ := (show B.Nonempty from bn)
  obtain ⟨zc,zp⟩ := mem_filter.mp hz
  have dd : p^2 ∣ D := by
    obtain ⟨x,_,y,_,_,h,_,r⟩ := split _ zc
    have q : p^2 ∣ x*y := by rw [pow_two]; exact mul_dvd_mul (r zp).1 (r zp).2
    have s : p^2 ∣ x*y-D := (pow_dvd_pow p (by omega : 2≤n+2)).trans h
    simpa using dvd_sub q s
  obtain ⟨D',e⟩ := dd
  refine ⟨B.image (fun x => x/p),bn.image _,D',e,?_⟩
  intro u hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
  obtain ⟨wc,wp⟩ := mem_filter.mp hw
  obtain ⟨x,hx,y,hy,h,g,_,r⟩ := split _ wc
  obtain ⟨xp,yp⟩ := r wp
  refine ⟨x/p,mem_image_of_mem _ (mem_filter.mpr ⟨hx,xp⟩),
    y/p,mem_image_of_mem _ (mem_filter.mpr ⟨hy,yp⟩),?_,?_⟩
  · apply Int.dvd_of_mul_dvd_mul_left hp.ne_zero
    rw [mul_sub,mul_add,Int.mul_ediv_cancel' xp,Int.mul_ediv_cancel' yp,Int.mul_ediv_cancel' wp]
    rw [mul_comm,← pow_succ]
    exact (pow_dvd_pow p (by omega : n+1≤n+2)).trans h
  apply Int.dvd_of_mul_dvd_mul_left (pow_ne_zero 2 hp.ne_zero)
  rw [mul_comm (p^2) (p^n),← pow_add,mul_sub,← e,
    show p^2*(x/p*(y/p))=(p*(x/p))*(p*(y/p)) by ring,
    Int.mul_ediv_cancel' xp,Int.mul_ediv_cancel' yp]
  exact g

theorem natAbs_dvd (p : ℕ) (x : ℤ) :
    (p:ℤ) ∣ x ↔ p ∣ x.natAbs := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]

theorem prime_power_closed (p : ℕ) (hp : Nat.Prime p) (n : ℕ)
    (D : ℤ) (C : Finset ℤ) (non : C.Nonempty) (cl : Closed C D (p^n)) :
    (p:ℤ)^n ∣ 3*D := by
  induction n using Nat.strong_induction_on generalizing C D with
  | h n ih =>
    by_cases dp : (p:ℤ) ∣ D
    · match n with
      | 0 => simp
      | 1 => rw [pow_one]; exact dvd_mul_of_dvd_right dp _
      | n+2 =>
        have pr : Prime (p:ℤ) := by rwa [Int.prime_iff_natAbs_prime,Int.natAbs_natCast]
        obtain ⟨C',hn,D',e,h⟩ := reduced non pr dp n cl
        have r := ih n (by omega) D' C' hn h
        rw [pow_add, mul_comm ((p:ℤ)^n), e, mul_left_comm (3:ℤ)]
        exact mul_dvd_mul_left _ r
    have cop := (hp.coprime_iff_not_dvd.mpr (mt (natAbs_dvd p D).mpr dp)).symm.pow_right n
    have unit : IsUnit (D:ZMod (p^n)) := by
      have h := (ZMod.isUnit_iff_coprime _ _).mpr cop
      have eq : ((D.natAbs : ℤ) : ZMod (p^n)) = (D.natAbs:ZMod (p^n)) := by simp
      rw [← eq,Int.natCast_natAbs] at h
      rcases le_total 0 D with u|u
      · rwa [abs_of_nonneg u] at h
      rwa [abs_of_nonpos u,Int.cast_neg,IsUnit.neg_iff] at h
    rw [← Nat.cast_pow] at cl ⊢
    exact closed_unit non D (p^n) unit cl

theorem closed_dvd {C : Finset ℤ} (ne : C.Nonempty)
    (D : ℤ) (m : ℕ) (closed : Closed C D m) : (m:ℤ) ∣ 3*D := by
  rw [natAbs_dvd,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp h
  have q : (p:ℤ)^k ∣ m := by exact_mod_cast h
  rw [← natAbs_dvd,Nat.cast_pow]
  apply prime_power_closed p hp k D C ne
  intro t ht
  obtain ⟨x,hx,y,hy,s,l⟩ := closed _ ht
  exact ⟨x,hx,y,hy,q.trans s,q.trans l⟩
end SpareResidue



namespace SpareResidue
open Finset Function
open scoped Classical

def reg (C : Finset ℤ) (D a : ℤ) (m : ℕ) : Prop :=
  ∀ t∈C, (a:ZMod m)*(t-a)=D

lemma reg_cancel {C : Finset ℤ} {D a : ℤ} {m : ℕ} (h : reg C D a m)
    (u v : ℤ) (hu : u∈C) (hv : v∈C) :
    (a:ZMod m)*(v-u)=0 := by
  linear_combination h v hv - h u hu


lemma square_lift (m D F : ℤ) (same : m ∣ F-D) (sq : m*m ∣ D*F) : m ∣ D := by
  let g : ℤ := Int.gcd m D
  have gm : g ∣ m := Int.gcd_dvd_left m D
  have gd : g ∣ D := Int.gcd_dvd_right m D
  by_cases zero : g=0
  · rw [zero,zero_dvd_iff] at gd
    rw [gd]; exact dvd_zero _
  have bez : g=m*Int.gcdA m D + D*Int.gcdB m D := Int.gcd_eq_gcd_ab m D
  have ds : g*m ∣ D*D := by
    have s := (mul_dvd_mul gm (dvd_refl m)).trans sq
    have t := mul_dvd_mul gd same
    have l := dvd_sub s t
    rwa [show D*F-D*(F-D)=D*D by ring] at l
  have gs : g*m ∣ D*g := by
    conv_rhs => rhs; rw [bez]
    rw [mul_add,← mul_assoc,← mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_left (mul_dvd_mul gd (dvd_refl m)) _) (dvd_mul_of_dvd_left ds _)
  have gg : g*m ∣ g*g := by
    conv_rhs => rhs; rw [bez]
    rw [mul_add,← mul_assoc,← mul_assoc,mul_comm g D]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left gs _)
  exact (Int.dvd_of_mul_dvd_mul_left zero gg).trans gd

lemma twice {C : Finset ℤ} {D a b t : ℤ} {m : ℕ}
    (ha : reg C D a m) (hb : reg C D b m)
    (ht : t∈C) (s : a+b=t) (p : a*b=D)
    (c : ∃ u∈C, ∃ v∈C, (u:ZMod m)*(v-u)=D) :
    (m:ℤ) ∣ D := by
  obtain ⟨u,hu,v,hv,q⟩ := c
  have x := reg_cancel ha _ _ hu hv
  have y := reg_cancel hb _ _ hu hv
  have z := reg_cancel hb _ _ ht hu
  have t0 : (t:ZMod m)*(v-u)=0 := by rw [← s,Int.cast_add,add_mul,x,y,add_zero]
  have eq : ((u:ZMod m)-t)*(v-u)=D := by rw [sub_mul,t0,sub_zero,q]
  have dx : (m:ℤ) ∣ a*(v-u) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (by
    rw [Int.cast_mul,Int.cast_sub,x])
  have dy : (m:ℤ) ∣ b*(u-t) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (by
    rw [Int.cast_mul,Int.cast_sub,z])
  have dif : (m:ℤ) ∣ (u-t)*(v-u)-D := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (by
    rw [Int.cast_sub,Int.cast_mul,Int.cast_sub,Int.cast_sub,eq,sub_self])
  apply square_lift m D _ dif
  rw [← p,show a*b*((u-t)*(v-u))=a*(v-u)*(b*(u-t)) by ring]
  exact mul_dvd_mul dx dy

variable {E : Type}

lemma full_residues (C : Finset ℤ) (w : E → ℤ) (D : ℤ)
    (slot : E → Fin 7) (sp : sparePairs C w D)
    (full : ∀ i, ∃ e, slot e=i ∧ w e∈C)
    (m : ℕ) (flat : ∀ x y, slot x=slot y → (w x:ZMod m)=w y) :
    Closed C D m := by
  intro t ht
  obtain ⟨x,y,s,p⟩ := sp t ht
  obtain ⟨a,ax,ha⟩ := full (slot x)
  obtain ⟨b,by',hb⟩ := full (slot y)
  refine ⟨_,ha,_,hb,?_,?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
    rw [Int.cast_sub,Int.cast_add,flat a x ax,flat b y by',← Int.cast_add,s,sub_self]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
  rw [Int.cast_sub,Int.cast_mul,flat a x ax,flat b y by',← Int.cast_mul,p,sub_self]

lemma move_sum (C : Finset ℤ) (m : ℕ) (a : ℤ)
    (step : ∀ t∈C, ∃ t'∈C, (t':ZMod m)=t-a) :
    let T := C.image (fun t : ℤ => (t:ZMod m))
    (T.card:ZMod m)*a=0 := by
  intro T
  let f := fun t : ZMod m => t-a
  have inj : Injective f := fun _ _ h => sub_left_injective h
  have same : T.image f = T := by
    apply eq_of_subset_of_card_le _ (card_image_of_injective _ inj).ge
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨z,hz,h⟩ := step _ hv
    exact mem_image.mpr ⟨z,hz,h⟩
  have rel : (∑ t∈T, t) = ∑ t∈T, f t := by
    have q := sum_image (f:=id) (s:=T) inj.injOn
    rw [same] at q
    exact q
  simp only [f,sum_sub_distrib,sum_const,nsmul_eq_mul] at rel
  exact sub_eq_self.mp rel.symm

theorem missed_residues (C : Finset ℤ) (w : E → ℤ) (D : ℤ)
    (sz : C.card = 6) (slot : E → Fin 7) (ok : covers C w D slot) (sp : sparePairs C w D)
    (extra : ∀ i, ∀ t∈C, ∃ e, slot e=i ∧ w e≠t ∧ (w e∈C ∨ w e*(t-w e)=D))
    (m : ℕ) (flat : ∀ x y, slot x=slot y → (w x:ZMod m)=w y)
    (c : ∃ u∈C, ∃ v∈C, (u:ZMod m)*(v-u)=D)
    (i) (miss : ∀ e, slot e=i → w e∉C) :
    (m:ℤ) ∣ D^2 ∧ (m:ℤ) ∣ 6*D := by
  by_cases dm : (m:ℤ) ∣ D
  · exact ⟨dm.trans (dvd_pow_self _ (by decide : 2≠0)),dvd_mul_of_dvd_right dm _⟩
  have non : C.Nonempty := card_pos.mp (by omega)
  obtain ⟨t₀,h₀⟩ := (show C.Nonempty from non)
  obtain ⟨x,ix,_⟩ := ok i t₀ h₀
  have any (z) (bad : ∀ e, slot e=slot z → w e∉C) : reg C D (w z) m := by
    intro t ht
    obtain ⟨e,he,r⟩ := ok (slot z) t ht
    have q := r.resolve_left (bad e he)
    rw [← flat _ _ he,← Int.cast_sub,← Int.cast_mul,q]
  have r := any x (by rw [ix]; exact miss)
  have step (t) (ht : t∈C) : ∃ e, w e∈C ∧ (w e:ZMod m)=t-w x := by
    obtain ⟨z,iz,f⟩ := ok i t ht
    have zt := f.resolve_left (miss z iz)
    have rz : reg C D (w z) m := any z (by rw [iz]; exact miss)
    obtain ⟨p,q,s,h⟩ := sp t ht
    have inv : ∃ y, w z+w y=t ∧ w z*w y=D := by
      rcases dual _ _ _ _ _ s h zt with left|right
      · exact ⟨q,by rw [left,s],by rw [left,h]⟩
      exact ⟨p,by rw [right,add_comm,s],by rw [right,mul_comm,h]⟩
    obtain ⟨y,s',h'⟩ := inv
    have occupied : ∃ e, slot e=slot y ∧ w e∈C := by
      by_contra! no
      exact dm (twice rz (any y no) ht s' h' c)
    obtain ⟨e,he,ec⟩ := occupied
    exact ⟨e,ec,by rw [flat _ _ he,← flat z x (iz.trans ix.symm),← s',Int.cast_add,
      add_sub_cancel_left]⟩
  let T := C.image (fun t : ℤ => (t:ZMod m))
  have mult : (T.card:ZMod m)*w x=0 := move_sum C m (w x) (by
    intro t ht
    obtain ⟨e,he,s⟩ := step _ ht
    exact ⟨_,he,s⟩)
  have le : T.card ≤ 3 := by
    by_contra! big
    have bound : C.card < T.card * 2 := by omega
    obtain ⟨t,ht,sm⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul
      (f:=fun z : ℤ => (z:ZMod m)+w x) bound
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨e,he,s⟩ := step _ hu
    obtain ⟨b,hb,dif,ty⟩ := extra (slot e) _ he
    have bc : w b∈C := ty.resolve_right (by
      intro rt
      apply dm
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
      rw [← rt,Int.cast_mul,Int.cast_sub,flat b e hb,sub_self,mul_zero])
    apply sm.not_ge
    apply one_lt_card.mpr
    have eq : (w e:ZMod m)+w x=u := by rw [s,sub_add_cancel]
    exact ⟨w b,mem_filter.mpr ⟨bc,(congrArg (· + (w x:ZMod m)) (flat b e hb)).trans eq⟩,
      w e,mem_filter.mpr ⟨he,eq⟩,dif⟩
  have po : 0<T.card := card_pos.mpr (non.image _)
  have dz : T.card ∣ 6 := by interval_cases h : T.card <;> decide
  have p : (D:ZMod m)=(w x:ZMod m)*(t₀-w x) := (r t₀ h₀).symm
  constructor
  · obtain ⟨u,hu,v,hv,h⟩ := c
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
    rw [Int.cast_pow,pow_two,p]
    have z : (w x:ZMod m)*D=0 := by
      rw [← h,mul_left_comm,reg_cancel r _ _ hu hv,mul_zero]
    rw [← p]
    conv_lhs => lhs; rw [p]
    rw [mul_right_comm,z,zero_mul]
  obtain ⟨k,hk⟩ := dz
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
  have z : (6:ZMod m)=(T.card:ZMod m)*(k:ZMod m) := by exact_mod_cast congrArg (fun n : ℕ => (n:ZMod m)) hk
  rw [Int.cast_mul,Int.cast_ofNat,z,p,mul_mul_mul_comm,mult,zero_mul]
end SpareResidue

namespace SpareResidue
open Finset Function
open scoped Classical

variable {E : Type}

theorem axis_rule (C : Finset ℤ) (w : E → ℤ) (D : ℤ) (sz : C.card=6) (nz : D≠0)
    (slot : E → Fin 7)
    (extra : ∀ i, ∀ t∈C, ∃ e, slot e=i ∧ w e≠t ∧ (w e∈C ∨ w e*(t-w e)=D))
    (used : Finset (Fin 7)) (five : used.card=5)
    (hit : ∀ i∈used, ∃ e, slot e=i ∧ w e∈C)
    (sp : sparePairs C w D)
    (k h U V : Fin 7 → ℤ)
    (one : ∀ e, ∃ j, w e=k (slot e)+U j)
    (two : ∀ e, ∃ j, w e=h (slot e)+V j)
    (diff : ∀ i j, k i-k j=h i-h j → k i=k j)
    (m : ℤ) (flat : ∀ x y, slot x=slot y → m ∣ w x-w y) :
    (m ∣ 3*D ∨ (m ∣ D^2 ∧ m ∣ 6*D)) ∧
      (∃ x y, slot x=slot y ∧ w x∈C ∧ ∃ t∈C, w y*(t-w y)=D) := by
  have ok : covers C w D slot := by
    intro i t ht
    obtain ⟨e,he,_,ty⟩ := extra i t ht
    exact ⟨e,he,ty⟩
  have sep := axis_contact C w D sz nz slot ok used five hit sp k h U V one two diff
  unfold separated at sep
  push Not at sep
  refine ⟨?_,sep⟩
  let n := m.natAbs
  have tr (v : ℤ) : (n:ℤ) ∣ v ↔ m ∣ v := by rw [Int.natCast_dvd,Int.natAbs_dvd_natAbs]
  have f (x y) (eq : slot x=slot y) : (w x:ZMod n)=w y :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mpr ((tr _).mpr (flat _ _ eq.symm))
  by_cases full : ∀ i, ∃ e, slot e=i ∧ w e∈C
  · exact Or.inl ((tr _).mp (closed_dvd (card_pos.mp (by omega)) D n
      (full_residues C w D slot sp full n f)))
  push Not at full
  obtain ⟨i,miss⟩ := full
  obtain ⟨x,y,e,hx,t,ht,r⟩ := sep
  have c : ∃ u∈C, ∃ v∈C, (u:ZMod n)*(v-u)=D :=
    ⟨_,hx,_,ht,by rw [f x y e,← Int.cast_sub,← Int.cast_mul,r]⟩
  have d := missed_residues C w D sz slot ok sp extra n f c i miss
  exact Or.inr ⟨(tr _).mp d.1,(tr _).mp d.2⟩

end SpareResidue

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro E C w D slot used k h U V m sz sign cover five hit sp one two diff flat
  exact SpareResidue.axis_rule C w D sz (by linarith only [sign]) slot cover used five hit
    sp k h U V one two diff m flat
