import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
# Four exterior sevens in the three-family case

The seven-point lines meet each six-node missed set in four pairs.
Equality in the ordered intersection count makes those four pairs
cover the whole missed set. Its three triple lines then force a
triangle with a point on each side. There is only one possible cycle
of incidences between the three triangles and the four sevens.

On each seven, the five points seen by a given family have different
carrier lines. Comparing these five-element permutations across all
three families gives two more collinear triples. Taking determinants
of three line evaluations yields a nonzero factor times a strictly
positive quadratic form equal to zero.

Original degree-seven statement by @thatoneguy006.
-/

open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
namespace GM4S

abbrev Pt := ℝ × ℝ
abbrev N := Finset Pt
abbrev F := Finset N
abbrev Eqn := ℝ × ℝ × ℝ
noncomputable def val (u : Eqn) (p : Pt) : ℝ := u.1*p.1 + u.2.1*p.2 + u.2.2

def Ln (X l : N) := ∃ u : Eqn, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => val u p = 0
noncomputable def U (R : F) : N := R.biUnion id
noncomputable def M (X : N) (R : F) : N := X \ U R

variable {X L K : N} {G : Finset F} {E R Q : F} {x y : Pt}

theorem Ln.sub (h : Ln X L) : L ⊆ X := by
  obtain ⟨_,_,rfl⟩ := h
  exact filter_subset _ _

theorem Ln.meet (h : Ln X L) (g : Ln X K) (ne : L ≠ K) : (L ∩ K).card ≤ 1 := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  apply card_le_one.mpr
  intro p hp q hq
  by_contra dif
  obtain ⟨hp1,hp2⟩ := mem_inter.mp hp
  obtain ⟨hq1,hq2⟩ := mem_inter.mp hq
  have a := (mem_filter.mp hp1).2
  have b := (mem_filter.mp hp2).2
  have c := (mem_filter.mp hq1).2
  have d := (mem_filter.mp hq2).2
  apply ne
  ext z
  rw [mem_filter,mem_filter]
  exact and_congr_right fun _ =>
    ⟨OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u := u) (v := v) (z := z)
      hu dif a c b d,
     OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u := v) (v := u) (z := z)
      hv dif b d a c⟩

theorem Ln.unique (h : Ln X L) (g : Ln X K) (ne : L ≠ K)
    (xp : x ∈ L) (xq : x ∈ K) (yp : y ∈ L) (yq : y ∈ K) : x = y :=
  card_le_one.mp (h.meet g ne) x (mem_inter.mpr ⟨xp,xq⟩) y (mem_inter.mpr ⟨yp,yq⟩)

theorem Ln.restrict (h : Ln X L) {Y : N} (sub : Y ⊆ X) : Ln Y (L ∩ Y) := by
  obtain ⟨u,hu,rfl⟩ := h
  refine ⟨u,hu,?_⟩
  ext p
  simp only [mem_inter,mem_filter]
  exact ⟨fun t => ⟨t.2,t.1.2⟩,fun t => ⟨⟨sub t.1,t.2⟩,t.1⟩⟩

structure System (X : N) (G : Finset F) (E : F) : Prop where
  gc : IsGC 7 X
  three : G.card = 3
  four : E.card = 4
  family : ∀ R ∈ G, (∀ l ∈ R, Ln X l) ∧ R.card = 5 ∧ (U R).card = 30
  disj : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (M X R) (M X Q)
  six : ∀ R ∈ G, ∀ l ∈ R, l.card = 6
  seven : ∀ l ∈ E, Ln X l ∧ l.card = 7

theorem inU (h : L ∈ R) (hx : x ∈ L) : x ∈ U R := mem_biUnion.mpr ⟨L,h,hx⟩

noncomputable def own (R : F) (p : Pt) : N :=
  if h : p ∈ U R then Classical.choose (mem_biUnion.mp h) else ∅

theorem own_spec (h : x ∈ U R) : own R x ∈ R ∧ x ∈ own R x := by
  rw [own,dif_pos h]
  exact Classical.choose_spec (mem_biUnion.mp h)

namespace System
variable (S : System X G E)
include S

theorem size (r : R ∈ G) : (M X R).card = 6 := by
  have sub : U R ⊆ X := biUnion_subset.mpr fun l hl => ((S.family R r).1 l hl).sub
  rw [M,card_sdiff_of_subset sub,(S.family R r).2.2,S.gc.1]

theorem toU (r : R ∈ G) (q : Q ∈ G) (n : R ≠ Q) : M X Q ⊆ U R := by
  intro p hp
  by_contra h
  exact disjoint_left.mp (S.disj R r Q q n).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,h⟩) hp

theorem parallel (r : R ∈ G) (hl : L ∈ R) (hx : x ∈ L) : own R x = L := by
  let v (p : Pt) := (R.filter fun l => p ∈ l).card
  have ones (p) (hp : p ∈ U R) : 1 ≤ v p := by
    obtain ⟨l,lr,pl⟩ := mem_biUnion.mp hp
    exact card_pos.mpr ⟨l,mem_filter.mpr ⟨lr,pl⟩⟩
  have eq : ∑ p ∈ U R, 1 = ∑ p ∈ U R, v p := by
    unfold v
    have each (l) (lr : l ∈ R) : (l ∩ U R).card = 6 := by
      rw [inter_eq_left.mpr (fun _ h => inU lr h),S.six R r l lr]
    rw [ThreePairBudget.occ,sum_congr rfl each]
    simp [(S.family R r).2.1,(S.family R r).2.2]
  have xu := inU hl hx
  have one := (sum_eq_sum_iff_of_le ones).mp eq x xu
  exact (card_le_one (s := R.filter fun l => x ∈ l)).mp one.ge _ (mem_filter.mpr (own_spec xu))
    L (mem_filter.mpr ⟨hl,hx⟩)

theorem miss (r : R ∈ G) (hl : Ln X L) (out : L ∉ R) :
    L.card ≤ 5 + (L ∩ M X R).card := by
  have eq : L ∩ M X R = L \ U R := by
    ext p
    simp only [M,mem_inter,mem_sdiff]
    exact ⟨fun t => ⟨t.1,t.2.2⟩,fun t => ⟨t.1,hl.sub t.1,t.2⟩⟩
  have small : (L ∩ U R).card ≤ 5 := by
    have sub : L ∩ U R ⊆ R.biUnion fun l => L ∩ l := by
      intro p hp
      obtain ⟨a,b⟩ := mem_inter.mp hp
      obtain ⟨l,h,t⟩ := mem_biUnion.mp b
      exact mem_biUnion.mpr ⟨l,h,mem_inter.mpr ⟨a,t⟩⟩
    calc
      _ ≤ _ := card_le_card sub
      _ ≤ ∑ l ∈ R, (L ∩ l).card := card_biUnion_le
      _ ≤ ∑ _l ∈ R, 1 := sum_le_sum fun l lr =>
        hl.meet ((S.family R r).1 l lr) (fun h => out (h.symm ▸ lr))
      _ = 5 := by simp [(S.family R r).2.1]
  rw [eq]
  have := card_sdiff_add_card_inter L (U R)
  omega

theorem apart (r : R ∈ G) (le : L ∈ E) : L ∉ R := by
  intro lr
  have := S.six R r L lr
  have := (S.seven L le).2
  omega

theorem carrier_hits (r : R ∈ G) (q : Q ∈ G) (n : R ≠ Q) (lr : L ∈ R) :
    1 ≤ (L ∩ M X Q).card ∧ (L ∩ M X Q).card ≤ 2 := by
  have one (l) (h : l ∈ R) : 1 ≤ (l ∩ M X Q).card := by
    have out : l ∉ Q := disjoint_left.mp (S.disj R r Q q n).1 h
    have := S.miss q ((S.family R r).1 l h) out
    rw [S.six R r l h] at this
    omega
  refine ⟨one L lr,?_⟩
  have eq : ∑ l ∈ R, (l ∩ M X Q).card = 6 := by
    rw [← ThreePairBudget.occ]
    have each (p) (hp : p ∈ M X Q) : (R.filter fun l => p ∈ l).card = 1 := by
      have pu := S.toU r q n hp
      rw [show (R.filter fun l => p ∈ l) = {own R p} by
        ext l
        rw [mem_filter,mem_singleton]
        exact ⟨fun h => (S.parallel r h.1 h.2).symm,fun e => e.symm ▸ own_spec pu⟩,card_singleton]
    rw [sum_congr rfl each,sum_const,smul_eq_mul,S.size q]
  rw [← sum_erase_add _ _ lr] at eq
  have o := sum_le_sum (s := R.erase L) (fun l h => one l (mem_of_mem_erase h))
  rw [sum_const,smul_eq_mul,card_erase_of_mem lr,(S.family R r).2.1] at o
  omega

end System
end GM4S

open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
namespace GM4S

variable {X L K : N} {G : Finset F} {E R Q : F} {x y : Pt}
noncomputable def degE (E : F) (p : Pt) := (E.filter fun l => p ∈ l).card
noncomputable def pairE (E : F) (p : Pt) := degE E p * (degE E p - 1)

namespace System
variable (S : System X G E)
include S

theorem exact_budget (r : R ∈ G) :
    (∀ e ∈ E, (e ∩ M X R).card = 2) ∧ M X R ⊆ U E := by
  have sub (e) (he : e ∈ E) := (S.seven e he).1.sub
  have budget := ThreePairBudget.ordered sub fun e he f hf ne =>
    (S.seven e he).1.meet (S.seven f hf).1 ne
  rw [S.four] at budget
  have mx : G.biUnion (M X) ⊆ X := biUnion_subset.mpr fun _ _ => sdiff_subset
  have up := sum_le_sum_of_subset (f := pairE E) mx
  rw [sum_biUnion (show (G : Set _).PairwiseDisjoint (M X) from
    fun P hp T ht ne => (S.disj P hp T ht ne).2)] at up
  have total : (∑ P ∈ G, ∑ p ∈ M X P, pairE E p) ≤ 12 :=
    up.trans ((Nat.le_add_right _ _).trans budget)
  have each (P) (hp : P ∈ G) (e) (he : e ∈ E) : 2 ≤ (e ∩ M X P).card := by
    have b := S.miss hp (S.seven e he).1 (S.apart hp he)
    rw [(S.seven e he).2] at b
    omega
  have hi (P) (hp : P ∈ G) : 8 ≤ ∑ p ∈ M X P, degE E p := by
    unfold degE
    rw [ThreePairBudget.occ]
    have x := sum_le_sum (each P hp)
    rw [sum_const,smul_eq_mul,S.four] at x
    exact x
  have step (p : Pt) : 2 * degE E p ≤ pairE E p + 2 := by
    unfold pairE
    generalize degE E p = n
    by_cases h : n ≤ 2
    · interval_cases n <;> decide
    have := Nat.mul_le_mul_right n (show 2 ≤ n - 1 by omega)
    rw [Nat.mul_comm (n-1)] at this
    omega
  have mid (P) (hp : P ∈ G) :
      2 * ∑ p ∈ M X P, degE E p ≤ (∑ p ∈ M X P, pairE E p) + 12 := by
    have b := sum_le_sum (s := M X P) (fun p _ => step p)
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,S.size hp] at b
    exact b
  have low (P) (hp : P ∈ G) : 4 ≤ ∑ p ∈ M X P, pairE E p := by
    have := hi P hp
    have := mid P hp
    omega
  have eq : (∑ _P ∈ G, 4) = ∑ P ∈ G, ∑ p ∈ M X P, pairE E p :=
    Nat.le_antisymm (sum_le_sum low) (by rw [sum_const,smul_eq_mul,S.three]; exact total)
  have exact4 := (sum_eq_sum_iff_of_le low).mp eq R r
  have exact8 : (∑ p ∈ M X R, degE E p) = 8 :=
    Nat.le_antisymm (by have := mid R r; omega) (hi R r)
  constructor
  · have eq' := exact8
    unfold degE at eq'
    rw [ThreePairBudget.occ] at eq'
    have h := (sum_eq_sum_iff_of_le (each R r)).mp (by
      rw [sum_const,smul_eq_mul,S.four,eq'])
    exact fun e he => (h e he).symm
  intro p hp
  have path := (sum_eq_sum_iff_of_le (s := M X R) (fun y _ => step y)).mp (by
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,S.size r,exact8,← exact4]; decide) p hp
  have pos : 0 < degE E p := by omega
  obtain ⟨e,he⟩ := card_pos.mp pos
  exact mem_biUnion.mpr ⟨e,mem_filter.mp he⟩

end System
end GM4S


namespace GM4S

variable {X L K : N} {p q r : Pt}

def Col (x y z : Pt) : Prop :=
  ∃ u : Eqn, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ val u x = 0 ∧ val u y = 0 ∧ val u z = 0

theorem Ln.col (h : Ln X L) (a : p ∈ L) (b : q ∈ L) (c : r ∈ L) : Col p q r := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨u,hu,(mem_filter.mp a).2,(mem_filter.mp b).2,(mem_filter.mp c).2⟩

theorem Ln.form (h : Ln X L) :
    ∃ u : Eqn, (∀ x ∈ L, val u x = 0) ∧ ∀ x ∈ X, x ∉ L → val u x ≠ 0 := by
  obtain ⟨u,_,rfl⟩ := h
  exact ⟨u,fun x hx => (mem_filter.mp hx).2,fun x hx n e => n (mem_filter.mpr ⟨hx,e⟩)⟩

noncomputable def dt (a b c d e f g h i : ℝ) :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem Col.det0 (c : Col p q r) :
    dt p.1 p.2 1 q.1 q.2 1 r.1 r.2 1 = 0 := by
  obtain ⟨u,cond,a,b,d⟩ := c
  unfold val at a b d
  unfold dt
  rcases cond with h|h
  · apply (mul_eq_zero.mp (show u.1 * _ = 0 from ?_)).resolve_left h
    linear_combination (q.2-r.2)*a+(r.2-p.2)*b+(p.2-q.2)*d
  · apply (mul_eq_zero.mp (show u.2.1 * _ = 0 from ?_)).resolve_left h
    linear_combination (r.1-q.1)*a+(p.1-r.1)*b+(q.1-p.1)*d

set_option maxHeartbeats 1600000 in
theorem Col.det (c : Col p q r) (u v w : Eqn) :
    dt (val u p) (val v p) (val w p) (val u q) (val v q) (val w q)
      (val u r) (val v r) (val w r) = 0 := by
  have h := c.det0
  unfold val dt
  unfold dt at h
  linear_combination (u.1*(v.2.1*w.2.2-v.2.2*w.2.1) -
    u.2.1*(v.1*w.2.2-v.2.2*w.1) + u.2.2*(v.1*w.2.1-v.2.1*w.1))*h

theorem positive (x y : ℝ) (h : x ≠ 0) : x^2 + x*y + y^2 ≠ 0 := by
  nlinarith [sq_nonneg (x+2*y), sq_pos_of_ne_zero h]

set_option maxHeartbeats 1600000 in
theorem impossible (m n u v a b t y r s w x p : ℝ)
    (hm : m ≠ 0) (hb : b ≠ 0) (hv : v ≠ 0)
    (ht : t ≠ 0) (hy : y ≠ 0) (hr : r ≠ 0)
    (s1 : v*s - u*t = 0) (s2 : b*w - a*s = 0)
    (s3 : m*v*y + n*u*x = 0) (s4 : m*b*r + n*a*p = 0)
    (s5 : -p*x*t + r*(x*s-y*w) = 0) : False := by
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero hr hy) ht)
    (positive (m*b*v) (n*a*u) (mul_ne_zero (mul_ne_zero hm hb) hv))
  linear_combination
    -(n^2*a*u*b*v)*s5 - (n*u*b*v*x*t)*s4 +
    (n*a*b*v*r*s+b*v*t*m*b*r)*s3 -
    (n^2*a*u*v*r*y)*s2 - ((n^2*a^2*u + n*a*b*v*m)*r*y)*s1

set_option maxHeartbeats 1000000 in
theorem obstruction {e f g d : N} (el : Ln X e) (fl : Ln X f) (gl : Ln X g) (dl : Ln X d)
    (a b A B C q s t : Pt)
    (a0 : a ∈ e) (a1 : a ∈ f) (a3 : a ∉ d)
    (b0 : b ∈ e) (b3 : b ∈ d) (b1 : b ∉ f)
    (A1 : A ∈ f) (A3 : A ∉ d)
    (B3 : B ∈ d) (B0 : B ∉ e)
    (C2 : C ∈ g) (C3 : C ∉ d)
    (q0 : q ∈ e) (q1 : q ∉ f)
    (s2 : s ∈ g) (s3 : s ∈ d) (s0 : s ∉ e)
    (t2 : t ∈ g) (t1 : t ∈ f) (t3 : t ∉ d)
    (bc : Col b A C) (ac : Col a B C) (qs : Col q A s) (qt : Col q B t) : False := by
  obtain ⟨u,uz,un⟩ := fl.form
  obtain ⟨v,vz,vn⟩ := el.form
  obtain ⟨w,wz,wn⟩ := dl.form
  have e1 := bc.det u v w
  have e2 := ac.det u v w
  have e3 := qs.det u v w
  have e4 := qt.det u v w
  have e5 := (gl.col t2 s2 C2).det u v w
  unfold dt at e1 e2 e3 e4 e5
  rw [vz _ b0,wz _ b3,zero_mul,zero_mul,sub_zero,add_zero] at e1
  have first := (mul_eq_zero.mp e1).resolve_left (un _ (el.sub b0) b1)
  rw [uz _ a1,vz _ a0,zero_mul,zero_mul,sub_zero,zero_add] at e2
  have second := (mul_eq_zero.mp e2).resolve_left (wn _ (el.sub a0) a3)
  rw [vz _ q0,uz _ A1,wz _ s3] at e3
  rw [vz _ q0,wz _ B3,uz _ t1] at e4
  rw [uz _ t1,wz _ s3] at e5
  refine impossible (val u q) (val w q) (val v A) (val w A) (val u B) (val v B)
    (val w C) (val v s) (val w t) (val v C) (val u C) (val u s) (val v t)
    (un _ (el.sub q0) q1) (vn _ (dl.sub B3) B0) (wn _ (fl.sub A1) A3)
    (wn _ (gl.sub C2) C3) (vn _ (gl.sub s2) s0) (wn _ (gl.sub t2) t3) ?_ ?_ ?_ ?_ ?_
  · linear_combination -first
  · linear_combination -second
  · linear_combination -e3
  · linear_combination e4
  · linear_combination e5

end GM4S

namespace GM4S

variable {X L K Y A B C : N} {G : Finset F} {E R Q : F} {x y : Pt}

structure Six where
  a : Pt
  b : Pt
  c : Pt
  u : Pt
  v : Pt
  w : Pt

structure Triangle (Y : N) (p : Six) : Prop where
  nd : [p.a,p.b,p.c,p.u,p.v,p.w].Nodup
  eq : Y = {p.a,p.b,p.c,p.u,p.v,p.w}
  la : Ln Y {p.a,p.v,p.w}
  lb : Ln Y {p.b,p.u,p.w}
  lc : Ln Y {p.c,p.u,p.v}

theorem union_pair (size : Y.card = 6)
    (a : A ⊆ Y) (b : B ⊆ Y) (c : C ⊆ Y)
    (ca : A.card = 3) (cb : B.card = 3) (cc : C.card = 3)
    (ab : (A ∩ B).card ≤ 1) (bc : (B ∩ C).card ≤ 1) (ca' : (C ∩ A).card ≤ 1) :
    (A ∩ B).card = 1 ∧ (∀ z ∈ A ∩ B, z ∉ C) ∧ (A \ (B ∪ C)).card = 1 := by
  have ss := card_le_card (union_subset a (union_subset b c))
  have u := card_union_add_card_inter A (B ∪ C)
  have v := card_union_add_card_inter B C
  have w := card_union_add_card_inter (A ∩ B) (A ∩ C)
  have m := card_sdiff_add_card_inter A (B ∪ C)
  rw [inter_union_distrib_left] at u m
  rw [inter_comm] at ca'
  refine ⟨by omega,?_,by omega⟩
  intro z hz h
  have pos : 0 < ((A ∩ B) ∩ (A ∩ C)).card :=
    card_pos.mpr ⟨z,mem_inter.mpr ⟨hz,mem_inter.mpr ⟨(mem_inter.mp hz).1,h⟩⟩⟩
  omega

theorem trip (size : Y.card = 6)
    (lA : Ln Y A) (lB : Ln Y B) (lC : Ln Y C)
    (ca : A.card = 3) (cb : B.card = 3) (cc : C.card = 3)
    (ab : A ≠ B) (bc : B ≠ C) (ac : A ≠ C) :
    ∃ p, Triangle Y p := by
  obtain ⟨aw,nw,aa⟩ := union_pair size lA.sub lB.sub lC.sub ca cb cc
    (lA.meet lB ab) (lB.meet lC bc) (lC.meet lA ac.symm)
  obtain ⟨au,nu,bb⟩ := union_pair size lB.sub lC.sub lA.sub cb cc ca
    (lB.meet lC bc) (lC.meet lA ac.symm) (lA.meet lB ab)
  obtain ⟨av,nv,dd⟩ := union_pair size lC.sub lA.sub lB.sub cc ca cb
    (lC.meet lA ac.symm) (lA.meet lB ab) (lB.meet lC bc)
  obtain ⟨w,hw⟩ := card_pos.mp (by omega : 0 < (A ∩ B).card)
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < (B ∩ C).card)
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < (C ∩ A).card)
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (A \ (B ∪ C)).card)
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < (B \ (C ∪ A)).card)
  obtain ⟨c,hc⟩ := card_pos.mp (by omega : 0 < (C \ (A ∪ B)).card)
  specialize nw w hw
  specialize nu u hu
  specialize nv v hv
  simp only [mem_sdiff,mem_union,not_or,mem_inter] at hw hu hv ha hb hc
  have nd : [a,b,c,u,v,w].Nodup := by simp; grind (splits := 30) only
  have cover (D : N) (x y z : Pt) (ds : D.card = 3)
      (dx : x ∈ D) (dy : y ∈ D) (dz : z ∈ D)
      (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
      D = {x,y,z} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · exact insert_subset dx (insert_subset dy (singleton_subset_iff.mpr dz))
    · rw [ds,card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩]
  have Aeq := cover A a v w ca ha.1 hv.2 hw.1 (by grind) (by grind) (by grind)
  have Beq := cover B b u w cb hb.1 hu.1 hw.2 (by grind) (by grind) (by grind)
  have Ceq := cover C c u v cc hc.1 hu.2 hv.1 (by grind) (by grind) (by grind)
  refine ⟨⟨a,b,c,u,v,w⟩,nd,?_,Aeq ▸ lA,Beq ▸ lB,Ceq ▸ lC⟩
  change Y = {a,b,c,u,v,w}
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (lA.sub ha.1) (insert_subset (lB.sub hb.1)
      (insert_subset (lC.sub hc.1) (insert_subset (lB.sub hu.1)
        (insert_subset (lA.sub hv.2) (singleton_subset_iff.mpr (lA.sub hw.1))))))
  · simp at nd
    simp [size,nd]

theorem System.tri (S : System X G E) (r : R ∈ G) : ∃ p, Triangle (M X R) p := by
  obtain ⟨rl,w,sz⟩ := S.family R r
  have non (l) (h : l ∈ R) : l.Nonempty :=
    card_pos.mp (by rw [S.six R r l h]; decide)
  let T := (M X R).powerset.filter fun l => Ln (M X R) l ∧ l.card = 3
  have rich : 3 ≤ T.card :=
    (OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.residual S.gc R w sz rl non).2.2.1.1
  obtain ⟨D,d,sz⟩ := exists_subset_card_eq rich
  obtain ⟨A,B,C,ab,ac,bc,eq⟩ := card_eq_three.mp sz
  rw [eq] at d
  obtain ⟨a,a'⟩ := (mem_filter.mp (d (show A ∈ ({A,B,C} : F) by simp))).2
  obtain ⟨b,b'⟩ := (mem_filter.mp (d (show B ∈ ({A,B,C} : F) by simp))).2
  obtain ⟨c,c'⟩ := (mem_filter.mp (d (show C ∈ ({A,B,C} : F) by simp))).2
  exact trip (S.size r) a b c a' b' c' ab bc ac

variable {p : Six}

def Six.next (z : Six) : Six := ⟨z.b,z.c,z.a,z.v,z.w,z.u⟩
def Six.rev (z : Six) : Six := ⟨z.b,z.a,z.c,z.v,z.u,z.w⟩

theorem Triangle.next (t : Triangle Y p) : Triangle Y p.next := by
  have h := t.nd
  simp at h
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [Six.next]; grind
  · rw [t.eq]; ext; simp [Six.next]; tauto
  · change Ln Y {p.b,p.w,p.u}
    rw [show ({p.b,p.w,p.u} : N) = {p.b,p.u,p.w} by ext; simp; tauto]
    exact t.lb
  · change Ln Y {p.c,p.v,p.u}
    rw [show ({p.c,p.v,p.u} : N) = {p.c,p.u,p.v} by ext; simp; tauto]
    exact t.lc
  · exact t.la

theorem Triangle.rev (t : Triangle Y p) : Triangle Y p.rev := by
  have h := t.nd
  simp at h
  refine ⟨?_,?_,t.lb,t.la,?_⟩
  · simp [Six.rev]; grind
  · rw [t.eq]; ext; simp [Six.rev]; tauto
  · change Ln Y {p.c,p.v,p.u}
    rw [show ({p.c,p.v,p.u} : N) = {p.c,p.u,p.v} by ext; simp; tauto]
    exact t.lc

theorem side_count {l : N} (hl : Ln Y l) (a b c : Pt) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) (side : Ln Y {a,b,c}) (sz : l.card ≤ 2) :
    (l ∩ {a,b,c}).card ≤ 1 :=
  hl.meet side (by
    intro eq
    rw [eq, card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩] at sz
    omega)

theorem Triangle.dist (t : Triangle Y p) (h : Ln Y L) (sz : L.card ≤ 2) :
    ¬ (p.a ∈ L ∧ p.v ∈ L) ∧ ¬ (p.a ∈ L ∧ p.w ∈ L) ∧ ¬ (p.v ∈ L ∧ p.w ∈ L) := by
  have nd := t.nd
  simp at nd
  have sc := side_count h p.a p.v p.w (by grind) (by grind) (by grind) t.la sz
  have m := card_le_one.mp sc
  have s (x) (hx : x ∈ L) (v : x ∈ ({p.a,p.v,p.w} : N)) :
      x ∈ L ∩ {p.a,p.v,p.w} := mem_inter.mpr ⟨hx,v⟩
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have := m _ (s _ h.1 (by simp)) _ (s _ h.2 (by simp))
    grind
  · have := m _ (s _ h.1 (by simp)) _ (s _ h.2 (by simp))
    grind
  · have := m _ (s _ h.1 (by simp)) _ (s _ h.2 (by simp))
    grind

end GM4S

namespace GM4S

variable {X L K Y e f g h : N} {G : Finset F} {E R Q : F} {p : Six} {x y : Pt}

structure Row (Y : N) (E : F) (p : Six) (e f g h : N) : Prop where
  tri : Triangle Y p
  nd : [e,f,g,h].Nodup
  edges : E = {e,f,g,h}
  axis : e ∩ Y = {p.a,p.b}
  arm1 : f ∩ Y = {p.a,p.u}
  arm2 : g ∩ Y = {p.b,p.v}
  tail : h ∩ Y = {p.c,p.w}

theorem Triangle.onlyFoot (t : Triangle Y p) (hl : Ln Y L) (sz : L.card ≤ 2) (hu : p.u ∈ L) :
    ∀ x ∈ L, x = p.a ∨ x = p.u := by
  have d := t.next.dist hl sz
  have a := t.next.next.dist hl sz
  simp only [Six.next] at d a
  intro x hx
  have mem := hl.sub hx
  rw [t.eq] at mem
  simp only [mem_insert,mem_singleton] at mem
  grind only

theorem Triangle.star (t : Triangle Y p) (hl : Ln Y L) (sz : L.card = 2) (hu : p.u ∈ L) :
    L = {p.a,p.u} := by
  refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · rw [mem_insert,mem_singleton]
    exact t.onlyFoot hl sz.le hu x hx
  · rw [sz]
    exact (card_insert_le _ _).trans (by rw [card_singleton])

theorem lead (t : Triangle Y p) (he : Ln Y L) (sz : L.card = 2)
    (u : p.u ∉ L) (v : p.v ∉ L) (w : p.w ∉ L) :
    L = {p.a,p.b} ∨ L = {p.b,p.c} ∨ L = {p.c,p.a} := by
  have all (x) (hx : x ∈ L) : x = p.a ∨ x = p.b ∨ x = p.c := by
    have := he.sub hx
    rw [t.eq] at this
    simp only [mem_insert,mem_singleton] at this
    grind only
  obtain ⟨x,y,n,eq⟩ := card_eq_two.mp sz
  have m := all x (by rw [eq];simp)
  have k := all y (by rw [eq];simp)
  have swap (x y : Pt) : ({x,y} : N) = {y,x} := by ext; simp; tauto
  rw [eq]
  rcases m with rfl|rfl|rfl <;> rcases k with rfl|rfl|rfl <;>
    first | contradiction | exact .inl rfl | exact .inl (swap _ _) |
      exact .inr (.inl rfl) | exact .inr (.inl (swap _ _)) |
      exact .inr (.inr rfl) | exact .inr (.inr (swap _ _))

theorem System.row (S : System X G E) (r : R ∈ G) :
    ∃ p e f g h, Row (M X R) E p e f g h := by
  obtain ⟨p,t⟩ := S.tri r
  obtain ⟨pairs,full⟩ := S.exact_budget r
  have arms (z : Six) (a : Triangle (M X R) z) : ∃ l ∈ E, l ∩ M X R = {z.a,z.u} := by
    have b : z.u ∈ M X R := by rw [a.eq]; simp
    obtain ⟨l,k,c⟩ := mem_biUnion.mp (full b)
    exact ⟨l,k,a.star ((S.seven l k).1.restrict sdiff_subset) (pairs l k) (mem_inter.mpr ⟨c,b⟩)⟩
  obtain ⟨f,fe,fa⟩ := arms p t
  obtain ⟨g,ge,ga⟩ := arms _ t.next
  obtain ⟨h,he,ha⟩ := arms _ t.next.next
  simp only [Six.next] at ga ha
  have nd := t.nd
  simp at nd
  have fg : f ≠ g := by
    intro n
    have : p.u ∈ g ∩ M X R := by rw [← n,fa]; simp
    rw [ga] at this
    simp at this
    grind only
  have fh : f ≠ h := by
    intro n
    have : p.u ∈ h ∩ M X R := by rw [← n,fa]; simp
    rw [ha] at this
    simp at this
    grind only
  have gh : g ≠ h := by
    intro n
    have : p.v ∈ h ∩ M X R := by rw [← n,ga]; simp
    rw [ha] at this
    simp at this
    grind only
  have sz := card_eq_three.mpr (show ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ({f,g,h} : F) = {a,b,c}
    from ⟨f,g,h,fg,fh,gh,rfl⟩)
  have sub : ({f,g,h} : F) ⊆ E := insert_subset fe (insert_subset ge (singleton_subset_iff.mpr he))
  obtain ⟨e,ex⟩ := card_pos.mp (show 0 < (E \ {f,g,h}).card by
    rw [card_sdiff_of_subset sub,S.four,sz]; decide)
  obtain ⟨ee,en⟩ := mem_sdiff.mp ex
  simp at en
  obtain ⟨ef,eg,eh⟩ := en
  have eq : E = {e,f,g,h} := by
    exact (eq_of_subset_of_card_le (insert_subset ee sub) (by
      rw [S.four,card_eq_four.mpr ⟨e,f,g,h,ef,eg,eh,fg,fh,gh,rfl⟩])).symm
  have away (l) (le' : l ∈ E) (ne : e ≠ l) {a b : Pt} (ab : a ≠ b)
      (li : l ∩ M X R = {a,b})
      (opp : b ∈ e ∩ M X R → e ∩ M X R = {a,b}) : b ∉ e ∩ M X R := by
    intro hx
    have x : a ∈ e ∩ M X R := by rw [opp hx]; simp
    have y : a ∈ l ∩ M X R := by rw [li]; simp
    have z : b ∈ l ∩ M X R := by rw [li]; simp
    exact ab ((S.seven e ee).1.unique (S.seven l le').1 ne
      (mem_inter.mp x).1 (mem_inter.mp y).1 (mem_inter.mp hx).1 (mem_inter.mp z).1)
  have el := (S.seven e ee).1.restrict (show M X R ⊆ X from sdiff_subset)
  have two := pairs e ee
  have a := away f fe ef (by grind only : p.a ≠ p.u) fa (t.star el two)
  have b := away g ge eg (by grind only : p.b ≠ p.v) ga (t.next.star el two)
  have c := away h he eh (by grind only : p.c ≠ p.w) ha (t.next.next.star el two)
  rcases lead t el two a b c with d|d|d
  · exact ⟨p,e,f,g,h,t,by simp [ef,eg,eh,fg,fh,gh],eq,d,fa,ga,ha⟩
  · refine ⟨p.next,e,g,h,f,t.next,?_,?_,d,ga,ha,fa⟩
    · simp [ef,eg,eh,fg.symm,fh.symm,gh]
    · rw [eq]; ext; simp; tauto
  · refine ⟨p.next.next,e,h,f,g,t.next.next,?_,?_,d,ha,fa,ga⟩
    · simp [ef,eg,eh,fg,fh.symm,gh.symm]
    · rw [eq]; ext; simp; tauto

theorem Row.swap (t : Row Y E p e f g h) : Row Y E p.rev e g f h := by
  refine ⟨t.tri.rev,?_,?_,?_,t.arm2,t.arm1,t.tail⟩
  · have z := t.nd
    simp at z ⊢
    grind only
  · rw [t.edges]; ext; simp; tauto
  · rw [t.axis]; ext; simp [Six.rev]; tauto

end GM4S

namespace GM4S

variable {X Y e f g h d i j k : N} {G : Finset F} {E R Q T : F} {p : Six} {x y : Pt}

def Link (Y e f : N) : Prop := ∃ z ∈ Y, z ∈ e ∧ z ∈ f

theorem Row.link (z : Row Y E p e f g h) (k : N) (mem : k ∈ E) (ne : k ≠ e)
    (away : k ≠ h) : Link Y e k := by
  rw [z.edges] at mem
  simp only [mem_insert,mem_singleton] at mem
  have hx : k = f ∨ k = g := by grind only
  rcases hx with rfl|rfl
  · have v := mem_inter.mp (show p.a ∈ e ∩ Y by rw [z.axis]; simp)
    exact ⟨p.a,v.2,v.1,(mem_inter.mp (show p.a ∈ k ∩ Y by rw [z.arm1]; simp)).1⟩
  · have v := mem_inter.mp (show p.b ∈ e ∩ Y by rw [z.axis]; simp)
    exact ⟨p.b,v.2,v.1,(mem_inter.mp (show p.b ∈ k ∩ Y by rw [z.arm2]; simp)).1⟩

def Arc (Y : N) (E : F) (e h : N) := ∃ p f g, Row Y E p e f g h

theorem Arc.mem (a : Arc Y E e h) : e ∈ E := by
  obtain ⟨p,f,g,k⟩ := a
  rw [k.edges]
  simp

theorem Arc.label (a : Arc Y E e h) (fe : f ∈ E) (ge : g ∈ E)
    (n : f ≠ e) (m : f ≠ h) (r : g ≠ e) (s : g ≠ h) (u : f ≠ g) :
    ∃ p, Row Y E p e f g h := by
  obtain ⟨p,j,k,z⟩ := a
  rw [z.edges] at fe ge
  simp only [mem_insert,mem_singleton] at fe ge
  rcases (show f = j ∧ g = k ∨ f = k ∧ g = j by grind only) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨p,z⟩
  · exact ⟨p.rev,z.swap⟩

theorem System.orient_pair (S : System X G E) (r : R ∈ G) (q : Q ∈ G) (rq : R ≠ Q)
    (a : Arc (M X R) E e h) (b : Arc (M X Q) E f i) :
    e ≠ f ∧ (e = i ∨ f = h) := by
  have conflict {j k : N} (je : j ∈ E) (ke : k ∈ E) (jk : j ≠ k)
      (lj : Link (M X R) j k) (lk : Link (M X Q) j k) : False := by
    obtain ⟨x,xr,xj,xk⟩ := lj
    obtain ⟨y,yq,yj,yk⟩ := lk
    have eq := (S.seven j je).1.unique (S.seven k ke).1 jk xj xk yj yk
    exact disjoint_left.mp (S.disj R r Q q rq).2 xr (eq.symm ▸ yq)
  have ae := a.mem
  have be := b.mem
  obtain ⟨p,u,v,w⟩ := a
  obtain ⟨p',u',v',w'⟩ := b
  have m := w.nd
  simp at m
  have ne : e ≠ f := by
    intro eq
    subst f
    have opt : u ≠ i ∨ v ≠ i := by grind only
    rcases opt with k|k
    · have ue : u ∈ E := by rw [w.edges]; simp
      have nu : u ≠ e := by grind only
      exact conflict ae ue nu.symm (w.link u ue nu (by grind only)) (w'.link u ue nu k)
    · have ve : v ∈ E := by rw [w.edges]; simp
      have nv : v ≠ e := by grind only
      exact conflict ae ve nv.symm (w.link v ve nv (by grind only)) (w'.link v ve nv k)
  refine ⟨ne,?_⟩
  by_contra! d
  obtain ⟨x,hx,a,b⟩ := w'.link e ae ne d.1
  exact conflict ae be ne (w.link f be ne.symm d.2) ⟨x,hx,b,a⟩

structure Cycle (X : N) (G : Finset F) (E : F) (R Q T : F)
    (p u v : Six) (e f g d : N) : Prop where
  r : R ∈ G
  q : Q ∈ G
  t : T ∈ G
  rq : R ≠ Q
  rt : R ≠ T
  qt : Q ≠ T
  first : Row (M X R) E p e f d g
  second : Row (M X Q) E u f g d e
  third : Row (M X T) E v g e d f

theorem Cycle.rotate {u v : Six} (z : Cycle X G E R Q T p u v e f g d) :
    Cycle X G E Q T R u v p f g e d :=
  ⟨z.q,z.t,z.r,z.qt,z.rq.symm,z.rt.symm,z.second,z.third,z.first⟩

theorem arcs (r : R ∈ G) (q : Q ∈ G) (t : T ∈ G) (rq : R ≠ Q) (rt : R ≠ T) (qt : Q ≠ T)
    (a : Arc (M X R) E e g) (b : Arc (M X Q) E f e) (c : Arc (M X T) E g f)
    (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g) :
    ∃ R Q T p u v e f g d, Cycle X G E R Q T p u v e f g d := by
  have fe := b.mem
  have ge := c.mem
  have ee := a.mem
  obtain ⟨p,i,j,z⟩ := a
  have opt := fe
  rw [z.edges] at opt
  simp only [mem_insert,mem_singleton] at opt
  obtain ⟨p,d,w⟩ : ∃ p d, Row (M X R) E p e f d g := by
    rcases (show f = i ∨ f = j by grind only) with rfl|rfl
    · exact ⟨p,j,z⟩
    · exact ⟨p.rev,i,z.swap⟩
  have de : d ∈ E := by rw [w.edges];simp
  have nd := w.nd
  simp at nd
  obtain ⟨u,s⟩ := b.label ge de fg.symm eg.symm (by grind only) (by grind only) (by grind only)
  obtain ⟨v,h⟩ := c.label ee de eg ef (by grind only) (by grind only) (by grind only)
  exact ⟨R,Q,T,p,u,v,e,f,g,d,r,q,t,rq,rt,qt,w,s,h⟩

theorem System.cycle (S : System X G E) :
    ∃ R Q T p u v e f g d, Cycle X G E R Q T p u v e f g d := by
  obtain ⟨R,Q,T,rq,rt,qt,s⟩ := card_eq_three.mp S.three
  have r : R ∈ G := by rw [s]; simp
  have q : Q ∈ G := by rw [s]; simp
  have t : T ∈ G := by rw [s]; simp
  obtain ⟨p,e,x,y,i,a⟩ := S.row r
  obtain ⟨u,f,x',y',j,b⟩ := S.row q
  obtain ⟨v,g,x'',y'',k,c⟩ := S.row t
  have a' : Arc (M X R) E e i := ⟨p,x,y,a⟩
  have b' : Arc (M X Q) E f j := ⟨u,x',y',b⟩
  have c' : Arc (M X T) E g k := ⟨v,x'',y'',c⟩
  obtain ⟨ef,ij⟩ := S.orient_pair r q rq a' b'
  obtain ⟨eg,ik⟩ := S.orient_pair r t rt a' c'
  obtain ⟨fg,jk⟩ := S.orient_pair q t qt b' c'
  have ways : i = g ∧ j = e ∧ k = f ∨ i = f ∧ j = g ∧ k = e := by grind only
  rcases ways with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact arcs r q t rq rt qt a' b' c' ef eg fg
  · exact arcs r t q rt rq qt.symm a' c' b' eg ef fg.symm

end GM4S

namespace GM4S

variable {X Y L K e f g h : N} {G : Finset F} {E R Q T : F} {p : Six} {x y : Pt}

structure Five (R : F) (a b d e f : N) : Prop where
  nd : [a,b,d,e,f].Nodup
  all : ∀ x ∈ R, x = a ∨ x = b ∨ x = d ∨ x = e ∨ x = f

theorem five (m : R.card = 5) (a b d e f : N) (n : [a,b,d,e,f].Nodup)
    (ar : a ∈ R) (br : b ∈ R) (dr : d ∈ R) (er : e ∈ R) (fr : f ∈ R) :
    Five R a b d e f := by
  refine ⟨n,?_⟩
  have sub : ({a,b,d,e,f} : F) ⊆ R :=
    insert_subset ar (insert_subset br (insert_subset dr (insert_subset er (singleton_subset_iff.mpr fr))))
  simp at n
  have eq := eq_of_subset_of_card_le sub (by simp [n,m])
  intro x hx
  rw [← eq] at hx
  simpa only [mem_insert,mem_singleton] using hx

theorem Row.mem (z : Row Y E p e f g h) :
    p.a ∈ Y ∧ p.b ∈ Y ∧ p.c ∈ Y ∧ p.u ∈ Y ∧ p.v ∈ Y ∧ p.w ∈ Y := by
  rw [z.tri.eq]
  simp

theorem Row.nodes (z : Row Y E p e f g h) :
    (p.a ∈ e ∧ p.b ∈ e) ∧ (p.a ∈ f ∧ p.u ∈ f) ∧
    (p.b ∈ g ∧ p.v ∈ g) ∧ (p.c ∈ h ∧ p.w ∈ h) := by
  have sides (l : N) (x y : Pt) (eq : l ∩ Y = {x,y}) : x ∈ l ∧ y ∈ l :=
    ⟨(mem_inter.mp (show x ∈ l ∩ Y by rw [eq];simp)).1,
      (mem_inter.mp (show y ∈ l ∩ Y by rw [eq];simp)).1⟩
  exact ⟨sides _ _ _ z.axis,sides _ _ _ z.arm1,sides _ _ _ z.arm2,sides _ _ _ z.tail⟩

theorem Row.four (z : Row Y E p e f g h) : e ∈ E ∧ f ∈ E ∧ g ∈ E ∧ h ∈ E := by
  rw [z.edges]
  simp

namespace System
variable (S : System X G E)
include S

theorem own_inj (r : R ∈ G) (ee : e ∈ E) (xU : x ∈ U R) (yU : y ∈ U R)
    (xe : x ∈ e) (ye : y ∈ e) (eq : own R x = own R y) : x = y := by
  obtain ⟨m,hx⟩ := own_spec xU
  have hy := (own_spec yU).2
  rw [← eq] at hy
  exact (S.seven e ee).1.unique ((S.family R r).1 _ m)
    (fun t => S.apart r ee (t.symm ▸ m)) xe hx ye hy

theorem vertex (r : R ∈ G) (q : Q ∈ G) (rq : R ≠ Q)
    (tri : Triangle (M X Q) p) (fe : f ∈ E) (fa : p.a ∈ f) (fu : p.u ∈ f)
    (yM : y ∈ M X Q) (eq : own R p.u = own R y) : y = p.u := by
  have um : p.u ∈ M X Q := by rw [tri.eq];simp
  have uU := S.toU r q rq um
  have yU := S.toU r q rq yM
  obtain ⟨hr,hu⟩ := own_spec uU
  have hy := (own_spec yU).2
  rw [← eq] at hy
  have opt := tri.onlyFoot (((S.family R r).1 _ hr).restrict sdiff_subset)
    (S.carrier_hits r q rq hr).2 (mem_inter.mpr ⟨hu,um⟩) y (mem_inter.mpr ⟨hy,yM⟩)
  rcases opt with m|m
  · exact S.own_inj r fe yU uU (m.symm ▸ fa) fu eq.symm
  exact m

theorem colours (r : R ∈ G) (q : Q ∈ G) (rq : R ≠ Q)
    (z : Row (M X Q) E p e f g h) :
    Five R (own R p.a) (own R p.b) (own R p.u) (own R p.v) (own R p.w) ∧
      (own R p.c = own R p.a ∨ own R p.c = own R p.b) := by
  obtain ⟨ee,fe,ge,he⟩ := z.four
  obtain ⟨⟨ea,eb⟩,⟨fa,fu⟩,⟨gb,gv⟩,⟨hc,hw⟩⟩ := z.nodes
  obtain ⟨a,b,c,u,v,w⟩ := z.mem
  have nd := z.tri.nd
  simp at nd
  have sub := S.toU r q rq
  have da := S.own_inj r ee (sub a) (sub b) ea eb
  have du := fun y (hy : y ∈ M X Q) => S.vertex r q rq z.tri fe fa fu hy
  have dv := fun y (hy : y ∈ M X Q) => S.vertex r q rq z.tri.next ge gb gv hy
  have dw := fun y (hy : y ∈ M X Q) => S.vertex r q rq z.tri.next.next he hc hw hy
  simp only [Six.next] at dv dw
  have m (x : Pt) (xq : x ∈ M X Q) := (own_spec (sub xq)).1
  have d : [own R p.a,own R p.b,own R p.u,own R p.v,own R p.w].Nodup := by
    have ua := du _ a
    have ub := du _ b
    have va := dv _ a
    have vb := dv _ b
    have vu := dv _ u
    have wa := dw _ a
    have wb := dw _ b
    have wu := dw _ u
    have wv := dw _ v
    simp
    grind (splits := 30) only
  have ch := five (S.family R r).2.1 _ _ _ _ _ d (m _ a) (m _ b) (m _ u) (m _ v) (m _ w)
  refine ⟨ch,?_⟩
  have all := ch.all _ (m _ c)
  have uc := du _ c
  have vc := dv _ c
  have wc := dw _ c
  grind only

end System
end GM4S

namespace GM4S

variable {X Y L K e f g h : N} {G : Finset F} {E R Q T : F} {p : Six} {x y : Pt}

structure Free (X : N) (G : Finset F) (e : N) (x : Pt) : Prop where
  memb : x ∈ e
  free : ∀ P ∈ G, x ∉ M X P
  rich : ∀ P ∈ G, x ∈ U P

namespace System
variable (S : System X G E)
include S

theorem spare (ee : e ∈ E) : ∃ x, Free X G e x := by
  let W := G.biUnion (fun P => e ∩ M X P)
  have sz : W.card ≤ 6 := by
    have t : W.card ≤ ∑ P ∈ G, (e ∩ M X P).card := card_biUnion_le
    rw [sum_congr rfl (fun P h => (S.exact_budget h).1 e ee),sum_const,smul_eq_mul,S.three] at t
    exact t
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr (show ¬ e ⊆ W from fun h =>
    by have t := card_le_card h; rw [(S.seven e ee).2] at t; omega)
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  have out (P) (p : P ∈ G) : x ∉ M X P :=
    fun h => b (mem_biUnion.mpr ⟨P,p,mem_inter.mpr ⟨a,h⟩⟩)
  refine ⟨x,a,out,?_⟩
  intro P hp
  by_contra h
  exact out P hp (mem_sdiff.mpr ⟨(S.seven e ee).1.sub a,h⟩)

theorem palette (r : R ∈ G) (q : Q ∈ G) (t : T ∈ G)
    (rq : R ≠ Q) (rt : R ≠ T) (qt : Q ≠ T)
    (ee : e ∈ E) (x : Pt) (free : Free X G e x)
    (a b c d : Pt) (aq : a ∈ M X Q) (bq : b ∈ M X Q) (ct : c ∈ M X T) (dt : d ∈ M X T)
    (ab : a ≠ b) (cd : c ≠ d) (ae : a ∈ e) (be : b ∈ e) (ce : c ∈ e) (de : d ∈ e) :
    Five R (own R a) (own R b) (own R c) (own R d) (own R x) := by
  have ar := S.toU r q rq aq
  have br := S.toU r q rq bq
  have cr := S.toU r t rt ct
  have dr := S.toU r t rt dt
  have xr := free.rich R r
  have ex := free.memb
  have dif (j k : Pt) (jM : j ∈ M X Q) (kM : k ∈ M X T) : j ≠ k :=
    fun n => disjoint_left.mp (S.disj Q q T t qt).2 jM (n.symm ▸ kM)
  have ac := dif _ _ aq ct
  have ad := dif _ _ aq dt
  have bc := dif _ _ bq ct
  have bd := dif _ _ bq dt
  have xq := free.free Q q
  have xt := free.free T t
  have h1 := S.own_inj r ee ar br ae be
  have h2 := S.own_inj r ee ar cr ae ce
  have h3 := S.own_inj r ee ar dr ae de
  have h4 := S.own_inj r ee ar xr ae ex
  have h5 := S.own_inj r ee br cr be ce
  have h6 := S.own_inj r ee br dr be de
  have h7 := S.own_inj r ee br xr be ex
  have h8 := S.own_inj r ee cr dr ce de
  have h9 := S.own_inj r ee cr xr ce ex
  have h10 := S.own_inj r ee dr xr de ex
  refine five (S.family R r).2.1 _ _ _ _ _ ?_ (own_spec ar).1 (own_spec br).1
    (own_spec cr).1 (own_spec dr).1 (own_spec xr).1
  simp
  grind (splits := 30) only

end System

structure Board (R : F) (u v : Six) (i j k m : Pt) : Prop where
  left : Five R (own R u.a) (own R u.b) (own R u.u) (own R u.v) (own R u.w)
  right : Five R (own R v.a) (own R v.b) (own R v.u) (own R v.v) (own R v.w)
  up : own R u.c = own R u.a ∨ own R u.c = own R u.b
  down : own R v.c = own R v.a ∨ own R v.c = own R v.b
  e0 : Five R (own R u.c) (own R u.w) (own R v.a) (own R v.u) (own R i)
  e1 : Five R (own R u.a) (own R u.b) (own R v.c) (own R v.w) (own R j)
  e2 : Five R (own R u.a) (own R u.u) (own R v.a) (own R v.b) (own R k)
  e3 : Five R (own R u.b) (own R u.v) (own R v.b) (own R v.v) (own R m)
  ac : own R u.c ∈ R
  aw : own R u.w ∈ R
  ab : own R u.b ∈ R
  bb : own R v.b ∈ R
  ii : own R i ∈ R
  jj : own R j ∈ R
  kk : own R k ∈ R
  mm : own R m ∈ R

variable {d : N} {u v : Six} {i j k m : Pt}

theorem System.board (S : System X G E) (z : Cycle X G E R Q T p u v e f g d)
    (fi : Free X G e i) (fj : Free X G f j) (fk : Free X G g k) (fm : Free X G d m) :
    Board R u v i j k m := by
  obtain ⟨a,b,c,x,y,w⟩ := z.second.mem
  obtain ⟨A,B,C,D,H,W⟩ := z.third.mem
  obtain ⟨ee,fe,de,ge⟩ := z.first.four
  obtain ⟨⟨fa,fb⟩,⟨ga,gu⟩,⟨db,dv⟩,⟨ec,ew⟩⟩ := z.second.nodes
  obtain ⟨⟨gA,gB⟩,⟨eA,eU⟩,⟨dB,dV⟩,⟨fC,fW⟩⟩ := z.third.nodes
  have ud := z.second.tri.nd
  have vd := z.third.tri.nd
  simp at ud vd
  obtain ⟨l,up⟩ := S.colours z.r z.q z.rq z.second
  obtain ⟨r,down⟩ := S.colours z.r z.t z.rt z.third
  refine ⟨l,r,up,down,?_,?_,?_,?_,(own_spec (S.toU z.r z.q z.rq c)).1,
    (own_spec (S.toU z.r z.q z.rq w)).1,(own_spec (S.toU z.r z.q z.rq b)).1,
    (own_spec (S.toU z.r z.t z.rt B)).1,(own_spec (fi.rich _ z.r)).1,(own_spec (fj.rich _ z.r)).1,
    (own_spec (fk.rich _ z.r)).1,(own_spec (fm.rich _ z.r)).1⟩
  · exact S.palette z.r z.q z.t z.rq z.rt z.qt ee i fi _ _ _ _ c w A D
      (by grind only) (by grind only) ec ew eA eU
  · exact S.palette z.r z.q z.t z.rq z.rt z.qt fe j fj _ _ _ _ a b C W
      (by grind only) (by grind only) fa fb fC fW
  · exact S.palette z.r z.q z.t z.rq z.rt z.qt ge k fk _ _ _ _ a x A B
      (by grind only) (by grind only) ga gu gA gB
  · exact S.palette z.r z.q z.t z.rq z.rt z.qt de m fm _ _ _ _ b y B H
      (by grind only) (by grind only) db dv dB dV

namespace Board
variable (z : Board R u v i j k m)
include z

theorem forward : own R u.c = own R u.a := by
  have choice := z.up
  have a := z.e0.nd
  have b := z.e1.nd
  have c := z.e3.nd
  have o := z.right.all _ z.ac
  simp at a b c
  grind only

theorem south (rev : own R v.c = own R v.b) : own R u.c = own R v.v := by
  have a := z.e0.nd
  have b := z.e1.nd
  have o := z.right.all _ z.ac
  have := z.forward
  simp at a b
  grind only

theorem west : own R u.w = own R v.b := by
  have b := z.e2.nd
  have c := z.e3.nd
  have o := z.left.all _ z.bb
  simp at b c
  grind only

theorem origin (rev : own R v.c = own R v.b) : own R i = own R v.w := by
  have b := z.e0.nd
  have o := z.right.all _ z.ii
  have := z.west
  have := z.south rev
  simp at b
  grind only

theorem north (rev : own R v.c = own R v.b) : own R m = own R u.u := by
  have b := z.e3.nd
  have o := z.left.all _ z.mm
  have := z.west
  have := z.south rev
  have := z.forward
  simp at b
  grind only

theorem merge (rev : own R v.c = own R v.b) (off : own R v.u ≠ own R m) : own R i = own R m := by
  have b := z.e2.nd
  have o := z.right.all _ z.mm
  have := z.north rev
  have := z.origin rev
  have := z.south rev
  have := z.forward
  simp at b
  grind only

theorem force (rev : own R v.c = own R v.b) (off : own R v.u ≠ own R m)
    (dif : own R v.u ≠ own R j) :
    (own R k = own R v.u ∧ own R k = own R u.b) ∧
    (own R j = own R u.v ∧ own R j = own R v.a) := by
  have n := z.north rev
  have o := z.origin rev
  have l := z.merge rev off
  have w := z.west
  have s := z.south rev
  have f := z.forward
  have d1 := z.e1.nd
  have d2 := z.e2.nd
  simp at d1 d2
  have ak : own R k = own R v.u := by
    have := z.right.all _ z.kk
    grind only
  have aj : own R j = own R u.v := by
    have := z.left.all _ z.jj
    grind only
  have bk : own R k = own R u.b := by
    have := z.left.all _ z.kk
    grind only
  have bj : own R j = own R v.a := by
    have := z.right.all _ z.jj
    grind only
  exact ⟨⟨ak,bk⟩,aj,bj⟩

end Board
end GM4S

namespace GM4S

variable {X Y L K e f g d : N} {G : Finset F} {E R Q T : F} {p u v : Six} {x y z i j k m : Pt}

namespace System
variable (S : System X G E)
include S

theorem distinct (r : R ∈ G) (q : Q ∈ G) (rq : R ≠ Q)
    (xr : x ∈ U R) (yr : y ∈ U R) (xq : x ∈ U Q) (yq : y ∈ U Q)
    (n : x ≠ y) (same : own Q x = own Q y) : own R x ≠ own R y := by
  intro eq
  obtain ⟨rl,a⟩ := own_spec xr
  obtain ⟨ql,b⟩ := own_spec xq
  have c := (own_spec yr).2
  have h := (own_spec yq).2
  rw [← eq] at c
  rw [← same] at h
  have dif : own R x ≠ own Q x :=
    fun t => disjoint_left.mp (S.disj R r Q q rq).1 rl (t.symm ▸ ql)
  exact n (((S.family R r).1 _ rl).unique ((S.family Q q).1 _ ql) dif a b c h)

theorem through (r : R ∈ G) (xr : x ∈ U R) (yr : y ∈ U R) (zr : z ∈ U R)
    (xy : own R x = own R y) (xz : own R x = own R z) : Col x y z := by
  have b := (own_spec yr).2
  have c := (own_spec zr).2
  rw [← xy] at b
  rw [← xz] at c
  obtain ⟨l,a⟩ := own_spec xr
  exact ((S.family R r).1 _ l).col a b c

theorem reverse (w : Cycle X G E R Q T p u v e f g d)
    (a : Board R u v i j k m) (b : Board Q v p j k i m) :
    own R v.c = own R v.b := by
  have vc := w.third.mem.2.2.1
  have va := w.third.mem.1
  have nd := w.third.tri.nd
  simp at nd
  have h := S.distinct w.r w.q w.rq (S.toU w.r w.t w.rt vc) (S.toU w.r w.t w.rt va)
    (S.toU w.q w.t w.qt vc) (S.toU w.q w.t w.qt va)
    (by grind only : v.c ≠ v.a) b.forward
  exact a.down.resolve_left h

theorem different (w : Cycle X G E R Q T p u v e f g d)
    (y0 : Free X G L y) (same : own Q v.u = own Q y) : own R v.u ≠ own R y := by
  have vu := w.third.mem.2.2.2.1
  exact S.distinct w.r w.q w.rq (S.toU w.r w.t w.rt vu) (y0.rich _ w.r)
    (S.toU w.q w.t w.qt vu) (y0.rich _ w.q)
    (fun t => y0.free _ w.t (t ▸ vu)) same

theorem two_lines (w : Cycle X G E R Q T p u v e f g d)
    (a : Board R u v i j k m) (b : Board Q v p j k i m) (c : Board T p u k i j m)
    (fj : Free X G f j) (fk : Free X G g k) (fm : Free X G d m) :
    Col k v.u u.b ∧ Col j u.v v.a := by
  have ra := S.reverse w a b
  have rb := S.reverse w.rotate b c
  have rc := S.reverse w.rotate.rotate c a
  have om := S.different w fm (b.north rb).symm
  have om' := S.different w.rotate fm (c.north rc).symm
  have oj := S.different w fj ((b.north rb).symm.trans (b.merge rb om').symm)
  obtain ⟨⟨ak,bk⟩,aj,bj⟩ := a.force ra om oj
  obtain ⟨va,_,_,vu,_,_⟩ := w.third.mem
  obtain ⟨_,ub,_,_,uv,_⟩ := w.second.mem
  exact ⟨S.through w.r (fk.rich _ w.r) (S.toU w.r w.t w.rt vu) (S.toU w.r w.q w.rq ub) ak bk,
    S.through w.r (fj.rich _ w.r) (S.toU w.r w.q w.rq uv) (S.toU w.r w.t w.rt va) aj bj⟩

theorem endgame (w : Cycle X G E R Q T p u v e f g d)
    (fi : Free X G e i) (fj : Free X G f j) (fk : Free X G g k) (fm : Free X G d m) : False := by
  have a := S.board w fi fj fk fm
  have b := S.board w.rotate fj fk fi fm
  have c := S.board w.rotate.rotate fk fi fj fm
  have s := (S.two_lines w.rotate b c a fk fi fm).1
  have t := (S.two_lines w.rotate.rotate c a b fi fj fm).2
  obtain ⟨ee,fe,de,ge⟩ := w.first.four
  obtain ⟨⟨ae,be⟩,⟨af,uf⟩,⟨bd,vd⟩,⟨_,wg⟩⟩ := w.first.nodes
  have el := (S.seven e ee).1
  have fl := (S.seven f fe).1
  have gl := (S.seven g ge).1
  have dl := (S.seven d de).1
  have ac : Col p.a p.v p.w :=
    w.first.tri.la.col (by simp) (by simp) (by simp)
  have bc : Col p.b p.u p.w :=
    w.first.tri.lb.col (by simp) (by simp) (by simp)
  refine obstruction el fl gl dl p.a p.b p.u p.v p.w i v.b u.a
    ae af ?_ be bd ?_ uf ?_ vd ?_ wg ?_ fi.memb ?_
    w.third.nodes.1.2 w.third.nodes.2.2.1.1 ?_
    w.second.nodes.2.1.1 w.second.nodes.1.1 ?_ bc ac s t
  · intro h
    have m := mem_inter.mpr ⟨h,w.first.mem.1⟩
    rw [w.first.arm2] at m
    have nd := w.first.tri.nd
    simp at m nd
    grind only
  · intro h
    have m := mem_inter.mpr ⟨h,w.first.mem.2.1⟩
    rw [w.first.arm1] at m
    have nd := w.first.tri.nd
    simp at m nd
    grind only
  · intro h
    have m := mem_inter.mpr ⟨h,w.first.mem.2.2.2.1⟩
    rw [w.first.arm2] at m
    have nd := w.first.tri.nd
    simp at m nd
    grind only
  · intro h
    have m := mem_inter.mpr ⟨h,w.first.mem.2.2.2.2.1⟩
    rw [w.first.axis] at m
    have nd := w.first.tri.nd
    simp at m nd
    grind only
  · intro h
    have m := mem_inter.mpr ⟨h,w.first.mem.2.2.2.2.2⟩
    rw [w.first.arm2] at m
    have nd := w.first.tri.nd
    simp at m nd
    grind only
  · intro h
    have ne : e ≠ f := by have nd := w.first.nd; simp at nd; exact nd.1.1
    have same := el.unique fl ne ae af fi.memb h
    exact fi.free _ w.r (same ▸ w.first.mem.1)
  · intro h
    have m := mem_inter.mpr ⟨h,w.third.mem.2.1⟩
    rw [w.third.arm1] at m
    have nd := w.third.tri.nd
    simp at m nd
    grind only
  · intro h
    have m := mem_inter.mpr ⟨h,w.second.mem.1⟩
    rw [w.second.arm2] at m
    have nd := w.second.tri.nd
    simp at m nd
    grind only

theorem contradiction : False := by
  obtain ⟨R,Q,T,p,u,v,e,f,g,d,w⟩ := S.cycle
  obtain ⟨ee,fe,de,ge⟩ := w.first.four
  obtain ⟨i,fi⟩ := S.spare ee
  obtain ⟨j,fj⟩ := S.spare fe
  obtain ⟨k,fk⟩ := S.spare ge
  obtain ⟨m,fm⟩ := S.spare de
  exact S.endgame w fi fj fk fm

end System
end GM4S

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro X gc ln _ _ _ M G g fam sep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ four six
  let E := (X.powerset.filter ln).filter fun l => l.card = 7
  have sys : GM4S.System X G E :=
    ⟨gc,g,four,(fun R r => (fam R).mp r),sep,
      (fun R r l h => six l (mem_biUnion.mpr ⟨R,r,h⟩)),
      (fun l h => ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩)⟩
  exact sys.contradiction
