import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
# Eight seven-node lines with one exterior line

One family has three seven-node carriers. Two of these are disjoint
and the third meets each of them. The pair budgets put the two
intersections on opposite missed sets. This spends both budgets
and forces all three carriers to have two hits there.

The six-point triangle on each missed set admits only ten possible
traces of size at least two. Their incidence masks are checked in
the kernel. On each of the two outer sets the double point of the
three carriers must lie on a seven-node line of the opposite family,
forcing a triple on the central missed set.

On the central set the exterior line then meets one of each pair
and precisely one pair has a common point. The latter spends the
remaining pair budget. The two outer sets would now need at least
four intersections of the exterior line with three carriers.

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

theorem inU (h : L ∈ R) (hx : x ∈ L) : x ∈ U R := mem_biUnion.mpr ⟨L,h,hx⟩

structure Triple (X : N) (G : Finset F) (E : F) : Prop where
  gc : IsGC 7 X
  three : G.card = 3
  family : ∀ R ∈ G, (∀ l ∈ R, Ln X l) ∧ R.card = 5 ∧ (U R).card = 30
  disj : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (M X R) (M X Q)
  private5 : ∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ U (R.erase l)).card
  small : ∀ R ∈ G, ∀ l, Ln X l → (l ∩ M X R).card ≤ 3
  seven : ∀ l ∈ E, Ln X l ∧ l.card = 7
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

end GM4S

open Finset
open scoped Classical
namespace GM4S.Eight

abbrev Couple := ℕ × ℕ
def masks : List ℕ := [3,5,6,7,9,18,28,36,42,49]
def ok (a b : ℕ) := let x := a &&& b; (x &&& (x-1)) == 0
def meet (a b : ℕ) := if a &&& b == 0 then 0 else 1
def cross (a b : Couple) := ok a.1 b.1 && ok a.1 b.2 && ok a.2 b.1 && ok a.2 b.2
def both (a b : Couple) := meet (a.1 &&& a.2) (b.1 ||| b.2)
def tall (a : Couple) := if a.1 == 7 || a.2 == 7 || a.1 == 28 || a.2 == 28 ||
    a.1 == 42 || a.2 == 42 || a.1 == 49 || a.2 == 49 then 1 else 0
def degree (m : ℕ) (e : Couple) := meet m e.1 + meet m e.2
def weight (a : Couple) := meet a.1 a.2
structure Tag where
  close : ℕ
  amin : ℕ
  amax : ℕ
  bmin : ℕ
  bmax : ℕ
  atall : ℕ
  btall : ℕ
  ac : ℕ
  bc : ℕ

def couples : List Couple := [(3,5),(3,6),(3,9),(3,18),(3,28),(3,36),(3,42),(3,49),(5,6),(5,9),(5,18),(5,28),(5,36),(5,42),(5,49),(6,9),(6,18),(6,28),(6,36),(6,42),(6,49),(7,9),(7,18),(7,28),(7,36),(7,42),(7,49),(9,18),(9,28),(9,36),(9,42),(9,49),(18,28),(18,36),(18,42),(18,49),(28,36),(28,42),(28,49),(36,42),(36,49),(42,49)]

end GM4S.Eight

open Finset
open scoped Classical
namespace GM4S.Eight

def bits (a b c d e f : Bool) : ℕ :=
  a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat

def pc (n : ℕ) := (n.testBit 0).toNat + (n.testBit 1).toNat + (n.testBit 2).toNat +
  (n.testBit 3).toNat + (n.testBit 4).toNat + (n.testBit 5).toNat

theorem counts : ∀ a b c d e f : Bool, let n := bits a b c d e f
    n < 64 ∧ pc n = a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem combine : ∀ a b c d e f g h i j k l : Bool,
    bits (a && g) (b && h) (c && i) (d && j) (e && k) (f && l) =
      bits a b c d e f &&& bits g h i j k l ∧
    bits (a || g) (b || h) (c || i) (d || j) (e || k) (f || l) =
      bits a b c d e f ||| bits g h i j k l := by decide +kernel

theorem one_ok : ∀ n : Fin 64, pc n ≤ 1 → (n.val &&& (n.val - 1) == 0) = true := by
  decide +kernel

theorem nil_pc : ∀ n : Fin 64, pc n = 0 ↔ n.val = 0 := by decide +kernel

theorem table_mask : ∀ n : Fin 64, 2 ≤ pc n →
    (n.val = 49 ∨ pc (n.val &&& 49) ≤ 1) →
    (n.val = 42 ∨ pc (n.val &&& 42) ≤ 1) →
    (n.val = 28 ∨ pc (n.val &&& 28) ≤ 1) → n.val ∈ masks := by decide +kernel

theorem pair_table : (masks.all fun i => masks.all fun j =>
    !(ok i j) || (couples.contains (i,j)) || (couples.contains (j,i))) = true := by
  decide +kernel

theorem tall_ok : (couples.all fun a => decide
    ((pc a.1 = 3 ∨ pc a.2 = 3) → tall a = 1)) = true := by decide +kernel

noncomputable def code (p : Six) (L : N) := bits (decide (p.a ∈ L)) (decide (p.b ∈ L))
  (decide (p.c ∈ L)) (decide (p.u ∈ L)) (decide (p.v ∈ L)) (decide (p.w ∈ L))

variable {p : Six} {Y X A B C L : N}
theorem code_lt (p : Six) (L : N) : code p L < 64 := (counts _ _ _ _ _ _).1

theorem decide_and (a b : Prop) [Decidable a] [Decidable b] :
    decide (a ∧ b) = (decide a && decide b) := by
  by_cases x : a <;> simp [x]
theorem decide_or (a b : Prop) [Decidable a] [Decidable b] :
    decide (a ∨ b) = (decide a || decide b) := by
  by_cases x : a <;> simp [x]
theorem bitNat (a : Prop) [Decidable a] :
    (decide a).toNat = (if a then 1 else 0) := by
  by_cases x : a <;> simp [x]

theorem and_code (p : Six) (A B : N) : code p (A ∩ B) = code p A &&& code p B := by
  simp only [code,mem_inter,decide_and]
  exact (combine _ _ _ _ _ _ _ _ _ _ _ _).1

theorem or_code (p : Six) (A B : N) : code p (A ∪ B) = code p A ||| code p B := by
  simp only [code,mem_union,decide_or]
  exact (combine _ _ _ _ _ _ _ _ _ _ _ _).2

theorem pop (t : Triangle Y p) (L : N) : pc (code p L) = (L ∩ Y).card := by
  have nd := t.nd
  simp at nd
  rw [code,(counts _ _ _ _ _ _).2,inter_comm,← filter_mem_eq_inter,card_filter,t.eq]
  rw [sum_insert (by simp [nd]),
    sum_insert (by simp [nd]),
    sum_insert (by simp [nd]),
    sum_insert (by simp [nd]),
    sum_insert (by simp [nd]),sum_singleton]
  simp only [bitNat,add_assoc]

theorem encode_line (t : Triangle Y p) (l : Ln X L) (sub : Y ⊆ X)
    (size : 2 ≤ (L ∩ Y).card) : code p L ∈ masks := by
  have nd := t.nd
  simp at nd
  have aux (a : N) (h : Ln Y a) : code p L = code p a ∨ pc (code p L &&& code p a) ≤ 1 := by
    by_cases e : L ∩ Y = a
    · left
      have yy : code p Y = 63 := by simp [t.eq,code,bits]
      have id : ∀ n : Fin 64, n.val &&& 63 = n.val := by decide +kernel
      rw [← e,and_code,yy,id ⟨_,code_lt p L⟩]
    right
    rw [← and_code,pop t,inter_right_comm]
    exact (l.restrict sub).meet h e
  have x := aux _ t.la
  have y := aux _ t.lb
  have z := aux _ t.lc
  rw [show code p {p.a,p.v,p.w} = 49 by simp [code,bits,nd]; grind] at x
  rw [show code p {p.b,p.u,p.w} = 42 by simp [code,bits,nd]; grind] at y
  rw [show code p {p.c,p.u,p.v} = 28 by simp [code,bits,nd]; grind] at z
  rw [← pop t] at size
  exact table_mask ⟨_,code_lt p L⟩ size x y z

end GM4S.Eight

namespace GM4S.Eight

end GM4S.Eight

open Finset
open scoped Classical

namespace GM4S.Eight

abbrev Duo := N × N

noncomputable def uses (Y L : N) : ℕ := if (L ∩ Y).Nonempty then 1 else 0
noncomputable def score (Y L : N) (e : Duo) : ℕ :=
  uses Y (L ∩ e.1) + uses Y (L ∩ e.2)
noncomputable def extra (Y : N) (a : Duo) : ℕ :=
  if (a.1 ∩ Y).card = 3 ∨ (a.2 ∩ Y).card = 3 then 1 else 0
noncomputable def clash (Y : N) (a b : Duo) :=
  uses Y ((a.1 ∩ a.2) ∩ (b.1 ∪ b.2))
noncomputable def mass (Y : N) (a : Duo) := uses Y (a.1 ∩ a.2)
noncomputable def view (Y : N) (a b e : Duo) : Tag :=
  ⟨mass Y e,min (score Y a.1 e) (score Y a.2 e),max (score Y a.1 e) (score Y a.2 e),
   min (score Y b.1 e) (score Y b.2 e),max (score Y b.1 e) (score Y b.2 e),
   extra Y a,extra Y b,clash Y a b,clash Y b a⟩

theorem swap1 (Y : N) (a b e : Duo) : view Y a.swap b e = view Y a b e := by
  simp [view,extra,clash,Prod.swap,min_comm,max_comm,or_comm,inter_comm,union_comm]
theorem swap2 (Y : N) (a b e : Duo) : view Y a b.swap e = view Y a b e := by
  simp [view,extra,clash,Prod.swap,min_comm,max_comm,or_comm,inter_comm,union_comm]
theorem swap3 (Y : N) (a b e : Duo) : view Y a b e.swap = view Y a b e := by
  simp [view,score,mass,Prod.swap,add_comm,inter_comm]

noncomputable def enc (p : Six) (a : Duo) : Couple := (code p a.1,code p a.2)

variable {X Y A B : N} {a b e : Duo} {p : Six}
theorem meet_val (t : Triangle Y p) (A B : N) :
    meet (code p A) (code p B) = uses Y (A ∩ B) := by
  have z := nil_pc ⟨_,code_lt p (A ∩ B)⟩
  change pc (code p (A ∩ B)) = 0 ↔ code p (A ∩ B) = 0 at z
  rw [pop t] at z
  rw [meet,← and_code,uses]
  simp only [beq_iff_eq,← z,← card_pos]
  split <;> split <;> omega

theorem weight_val (t : Triangle Y p) (a : Duo) :
    weight (enc p a) = mass Y a := meet_val t _ _

theorem both_val (t : Triangle Y p) (a b : Duo) :
    both (enc p a) (enc p b) = clash Y a b := by
  change meet (code p a.1 &&& code p a.2) (code p b.1 ||| code p b.2) = _
  rw [← and_code,← or_code,meet_val t]
  rfl

theorem high_test : (couples.all fun a => decide
    ((pc a.1 = 3 ∨ pc a.2 = 3) ↔ tall a = 1)) = true := by decide +kernel

theorem tall_val (t : Triangle Y p) (h : enc p a ∈ couples) :
    tall (enc p a) = extra Y a := by
  have k := of_decide_eq_true (List.all_eq_true.mp high_test _ h)
  change pc (code p a.1) = 3 ∨ pc (code p a.2) = 3 ↔ tall (enc p a) = 1 at k
  rw [pop t,pop t] at k
  simp only [extra,k]
  unfold tall
  split <;> decide

def Two (R : F) (a : Duo) : Prop := a.1 ∈ R ∧ a.2 ∈ R ∧ a.1 ≠ a.2
def Heavy (X Y : N) (R : F) : Prop := ∀ l ∈ R, Ln X l ∧ 2 ≤ (l ∩ Y).card

variable {R Q T : F}

theorem ok_val (t : Triangle Y p) (i : Ln X A) (j : Ln X B) (ne : A ≠ B) :
    ok (code p A) (code p B) = true := by
  have card := (card_le_card (show (A ∩ B) ∩ Y ⊆ A ∩ B from inter_subset_left)).trans (i.meet j ne)
  rw [← pop t] at card
  unfold ok
  rw [← and_code]
  exact one_ok ⟨_,code_lt p (A ∩ B)⟩ card

theorem orient (t : Triangle Y p) (sub : Y ⊆ X) (h : Heavy X Y R) (aa : Two R a) :
    ∃ v, Two R v ∧ enc p v ∈ couples ∧ (v = a ∨ v = a.swap) := by
  obtain ⟨u,hu⟩ := h _ aa.1
  obtain ⟨v,hv⟩ := h _ aa.2.1
  have o := ok_val t u v aa.2.2
  have k := List.all_eq_true.mp (List.all_eq_true.mp pair_table _ (encode_line t u sub hu)) _
    (encode_line t v sub hv)
  simp only [o,Bool.not_true,Bool.false_or,Bool.or_eq_true,List.contains_iff_mem] at k
  rcases k with k|k
  · exact ⟨a,aa,k,Or.inl rfl⟩
  exact ⟨a.swap,⟨aa.2.1,aa.1,aa.2.2.symm⟩,k,Or.inr rfl⟩

theorem cross_val (t : Triangle Y p) (h : Heavy X Y R) (g : Heavy X Y Q)
    (d : Disjoint R Q) (aa : Two R a) (bb : Two Q b) :
    cross (enc p a) (enc p b) = true := by
  have valid (m) (hm : m ∈ R) (n) (hn : n ∈ Q) :=
    ok_val t (h _ hm).1 (g _ hn).1 (fun e => disjoint_left.mp d hm (e.symm ▸ hn))
  simp only [cross,enc,valid _ aa.1 _ bb.1,valid _ aa.2.1 _ bb.1,valid _ aa.1 _ bb.2.1,
    valid _ aa.2.1 _ bb.2.1,Bool.and_true]

end GM4S.Eight

open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
namespace GM4S.Eight

variable {X Y Z A B : N} {G : Finset F} {E R Q P : F} {a b e : Duo}

def Conflict (G : Finset F) := ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q →
  (∑ x ∈ U Q, ((R.filter fun l => x ∈ l).card - 1)) +
  (∑ x ∈ U R, ((Q.filter fun l => x ∈ l).card - 1)) ≤ 1

theorem Two.left (h : Two (R ∩ E) a) : Two R a :=
  ⟨(mem_inter.mp h.1).1,(mem_inter.mp h.2.1).1,h.2.2⟩
theorem Two.right (h : Two (R ∩ E) a) : Two E a :=
  ⟨(mem_inter.mp h.1).2,(mem_inter.mp h.2.1).2,h.2.2⟩

theorem paid (sub : Y ⊆ U Q) (h : Two R a) :
    mass Y a ≤ ∑ x ∈ U Q, ((R.filter fun l => x ∈ l).card - 1) := by
  unfold mass uses
  split
  · rename_i d
    obtain ⟨x,hx⟩ := d
    obtain ⟨ab,hy⟩ := mem_inter.mp hx
    have inc : ({a.1,a.2} : F) ⊆ R.filter fun l => x ∈ l := insert_subset
      (mem_filter.mpr ⟨h.1,(mem_inter.mp ab).1⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨h.2.1,(mem_inter.mp ab).2⟩))
    have t := card_le_card inc
    rw [card_pair h.2.2] at t
    exact (show 1 ≤ (R.filter fun l => x ∈ l).card - 1 by omega).trans
      (single_le_sum (f:=fun p => (R.filter fun l => p ∈ l).card-1)
        (fun _ _ => Nat.zero_le _) (sub hy))
  exact Nat.zero_le _

theorem uses_add (s : (A ∩ B).card ≤ 1) (d : Disjoint Y Z) :
    uses Y (A ∩ B) + uses Z (A ∩ B) ≤ 1 := by
  unfold uses
  split
  · rename_i yes
    split
    · rename_i t
      obtain ⟨x,hx⟩ := yes
      obtain ⟨y,hy⟩ := t
      have eq := card_le_one.mp s x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
      exact False.elim (disjoint_left.mp d (mem_inter.mp hx).2 (eq.symm ▸ (mem_inter.mp hy).2))
    decide
  split <;> decide

theorem mass_three (s : (e.1 ∩ e.2).card ≤ 1) (d : Disjoint Y Z)
    (f : Disjoint X Y) (g : Disjoint X Z) :
    mass X e + mass Y e + mass Z e ≤ 1 := by
  unfold mass
  have t := uses_add s d
  have u := uses_add s f
  have v := uses_add s g
  omega

theorem fee (s : (B ∩ e.1).card ≤ 1) (t : (B ∩ e.2).card ≤ 1) (d : Disjoint Y Z) :
    score Y B e + score Z B e ≤ 2 := by
  have r := uses_add s d
  have q := uses_add t d
  unfold score
  omega

namespace Triple
variable (D : GM4S.Triple X G E)
include D

theorem missed (r : R ∈ G) : (M X R).card = 6 := by
  obtain ⟨ls,_,size⟩ := D.family _ r
  have sub : U R ⊆ X := biUnion_subset.mpr fun l h => (ls l h).sub
  rw [M,card_sdiff_of_subset sub,size,D.gc.1]

theorem inside (r : R ∈ G) (q : Q ∈ G) (n : R ≠ Q) : M X R ⊆ U Q := by
  intro x hx
  by_contra no
  exact disjoint_left.mp (D.disj _ r _ q n).2 hx (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,no⟩)

theorem triangle (r : R ∈ G) : ∃ p, Triangle (M X R) p := by
  obtain ⟨rl,w,sz⟩ := D.family R r
  have non (l) (h : l ∈ R) : l.Nonempty :=
    card_pos.mp (by have := (D.private5 R r l h).trans (card_le_card sdiff_subset);omega)
  let T := (M X R).powerset.filter fun l => Ln (M X R) l ∧ l.card = 3
  have rich : 3 ≤ T.card :=
    (OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.residual D.gc R w sz rl non).2.2.1.1
  obtain ⟨J,d,sj⟩ := exists_subset_card_eq rich
  obtain ⟨A,B,C,ab,ac,bc,eq⟩ := card_eq_three.mp sj
  rw [eq] at d
  obtain ⟨a,a'⟩ := (mem_filter.mp (d (show A ∈ ({A,B,C} : F) by simp))).2
  obtain ⟨b,b'⟩ := (mem_filter.mp (d (show B ∈ ({A,B,C} : F) by simp))).2
  obtain ⟨c,c'⟩ := (mem_filter.mp (d (show C ∈ ({A,B,C} : F) by simp))).2
  exact trip (missed D r) a b c a' b' c' ab bc ac

theorem cost (r : R ∈ G) (h : A ∈ E) (out : A ∉ R) :
    2 + (∑ x ∈ A ∩ U R, ((R.filter fun l => x ∈ l).card - 1)) ≤ (A ∩ M X R).card := by
  obtain ⟨rl,sz,_⟩ := D.family _ r
  obtain ⟨ls,n⟩ := D.seven _ h
  let W := A ∩ U R
  let v (x : Pt) := (R.filter fun l => x ∈ l).card
  have bound : (∑ x ∈ W, v x) ≤ 5 := by
    unfold v
    rw [ThreePairBudget.occ]
    calc
      _ ≤ ∑ _l ∈ R, 1 := by
        refine sum_le_sum fun l hl => ?_
        exact (card_le_card (inter_subset_inter Subset.rfl (show W ⊆ A from inter_subset_left))).trans
          ((rl _ hl).meet ls (fun e => out (e ▸ hl)))
      _ = 5 := by simp [sz]
  have decomp : (∑ x ∈ W, v x) = (∑ x ∈ W, (v x-1))+W.card := by
    have one : W.card = ∑ _x ∈ W, 1 := by simp
    conv_rhs => rhs; rw [one]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have pos : 0 < v x := by
      obtain ⟨l,hl,xl⟩ := mem_biUnion.mp (mem_inter.mp hx).2
      exact card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,xl⟩⟩
    omega
  have diff : A ∩ M X R = A \ U R := by
    ext x
    simp only [M,mem_inter,mem_sdiff]
    exact ⟨fun i => ⟨i.1,i.2.2⟩,fun i => ⟨i.1,ls.sub i.1,i.2⟩⟩
  rw [diff]
  have t := card_sdiff_add_card_inter A (U R)
  change 2 + (∑ x ∈ W, (v x-1)) ≤ _
  change _ + W.card = A.card at t
  omega

theorem heavy (r : R ∈ G) (sub : Q ⊆ E) (d : Disjoint Q R) : Heavy X (M X R) Q := by
  intro l h
  exact ⟨(D.seven _ (sub h)).1,(Nat.le_add_right _ _).trans
    (cost D r (sub h) (disjoint_left.mp d h))⟩

theorem need (r : R ∈ G) (h : A ∈ E) (out : A ∉ R)
    (aa : Two R a) (x : Pt) (hx : x ∈ a.1 ∩ a.2) (ha : x ∈ A) :
    (A ∩ M X R).card = 3 := by
  have inc : ({a.1,a.2} : F) ⊆ R.filter fun l => x ∈ l := insert_subset
    (mem_filter.mpr ⟨aa.1,(mem_inter.mp hx).1⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨aa.2.1,(mem_inter.mp hx).2⟩))
  have t := card_le_card inc
  rw [card_pair aa.2.2] at t
  have xi : x ∈ A ∩ U R := mem_inter.mpr ⟨ha,inU aa.1 (mem_inter.mp hx).1⟩
  have low := single_le_sum (f:=fun p => (R.filter fun l => p ∈ l).card-1)
        (fun _ _ => Nat.zero_le _) xi
  have u := cost D r h out
  have v := D.small R r A (D.seven _ h).1
  omega

theorem demand (r : R ∈ G) (aa : Two R a) (bb : Two (Q ∩ E) b)
    (d : Disjoint Q R) (Y : N) : clash Y a b ≤ extra (M X R) b := by
  unfold clash uses
  split
  · rename_i i
    obtain ⟨x,hx⟩ := i
    obtain ⟨xa,xb⟩ := mem_inter.mp (mem_inter.mp hx).1
    unfold extra
    rcases mem_union.mp xb with h|h
    · rw [if_pos (Or.inl (need D r bb.right.1 (disjoint_left.mp d bb.left.1) aa x xa h))]
    rw [if_pos (Or.inr (need D r bb.right.2.1 (disjoint_left.mp d bb.left.2.1) aa x xa h))]
  exact Nat.zero_le _

end Triple
end GM4S.Eight

open Finset
open scoped Classical

namespace GM4S.Eight

def separate (m : ℕ) (a : Couple) := ok m a.1 && ok m a.2
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 2000 in
theorem triad_test : (couples.all fun c =>
    !(weight c == 1 && tall c == 0) || masks.all fun z =>
    !(pc z == 2 && degree z c == 0) || couples.all fun a =>
    !(weight a == 0 && cross c a && separate z a) || masks.all fun s =>
    !(separate s c && separate s a && ok s z) ||
    (both c a == 1 && decide (1 ≤ degree s a) && decide (1 ≤ degree s c + meet s z) &&
      decide (tall a = 0 → degree s a ≤ 1 → 3 ≤ degree s c + meet s z))) = true := by
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 2000 in
theorem central_test : (couples.all fun a => !(tall a == 1) ||
    couples.all fun b => !(tall b == 1 && cross a b && decide (weight a + weight b ≤ 1)) ||
    masks.all fun s =>
      !(separate s a && separate s b && decide (degree s a ≤ 1) && decide (degree s b ≤ 1)) ||
      (weight a + weight b == 1 && degree s a == 1 && degree s b == 1)) = true := by
  decide +kernel

variable {X Y Z A B s z : N} {G : Finset F} {E R Q P T : F} {a b c : Duo} {p : Six}

theorem ok_single (t : Triangle Y p) (ls : Ln X s) (h : Heavy X Y R)
    (out : s ∉ R) (aa : Two R a) : separate (code p s) (enc p a) = true := by
  exact Bool.and_eq_true_iff.mpr
    ⟨ok_val t ls (h _ aa.1).1 (fun e => out (e.symm ▸ aa.1)),
    ok_val t ls (h _ aa.2.1).1 (fun e => out (e.symm ▸ aa.2.1))⟩

theorem degree_val (t : Triangle Y p) (s : N) (a : Duo) :
    degree (code p s) (enc p a) = score Y s a :=
  congrArg₂ Nat.add (meet_val t _ _) (meet_val t _ _)

theorem universal_side (t : Triangle Y p) (sub : Y ⊆ X)
    (r : Heavy X Y R) (q : Heavy X Y Q) (d : Disjoint R Q)
    (hs : Ln X s) (sn : 2 ≤ (s ∩ Y).card) (sr : s ∉ R) (sq : s ∉ Q)
    (aa : Two R a) (cc : Two Q c) (zq : z ∈ Q)
    (cm : mass Y c = 1) (ct : extra Y c = 0)
    (nz : (z ∩ Y).card = 2) (zc : score Y z c = 0)
    (am : mass Y a = 0) :
    clash Y c a = 1 ∧ 1 ≤ score Y s a ∧ 1 ≤ score Y s c + uses Y (s ∩ z) ∧
    (extra Y a = 0 → score Y s a ≤ 1 → 3 ≤ score Y s c + uses Y (s ∩ z)) := by
  obtain ⟨f,hf,ff,hfa⟩ := orient t sub r aa
  obtain ⟨g,hg,gg,hgc⟩ := orient t sub q cc
  have mg : mass Y g = 1 := by
    rcases hgc with rfl|rfl <;> simpa [mass,inter_comm] using cm
  have tg : extra Y g = 0 := by
    rcases hgc with rfl|rfl <;> simpa [extra,or_comm] using ct
  have mf : mass Y f = 0 := by
    rcases hfa with rfl|rfl <;> simpa [mass,inter_comm] using am
  have zg : score Y z g = 0 := by
    rcases hgc with rfl|rfl <;> simpa [score,add_comm] using zc
  have i := List.all_eq_true.mp triad_test _ gg
  simp only [weight_val t,mg,tall_val t gg,tg,beq_self_eq_true,Bool.and_true,
    Bool.not_true,Bool.false_or] at i
  have j := List.all_eq_true.mp i _ (encode_line t (q _ zq).1 sub nz.ge)
  simp only [pop t,nz,degree_val t,zg,beq_self_eq_true,Bool.and_true,Bool.not_true,
    Bool.false_or] at j
  have k := List.all_eq_true.mp j _ ff
  have zr := disjoint_right.mp d zq
  simp only [weight_val t,mf,cross_val t q r d.symm hg hf,ok_single t (q _ zq).1 r zr hf,
    beq_self_eq_true,Bool.and_true,Bool.not_true,Bool.false_or] at k
  have l := List.all_eq_true.mp k _ (encode_line t hs sub sn)
  have x := ok_val t hs (q _ zq).1 (fun e => sq (e.symm ▸ zq))
  simp only [ok_single t hs q sq hg,ok_single t hs r sr hf,x,Bool.and_true,
    Bool.not_true,Bool.false_or,both_val t,degree_val t,meet_val t,tall_val t ff,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at l
  have eq : view Y f g (s,s) = view Y a c (s,s) := by
    rcases hfa with rfl|rfl <;> rcases hgc with rfl|rfl <;> first | rfl | simp only [swap1,swap2]
  have cg : clash Y g f = clash Y c a := congrArg Tag.bc eq
  have tf : extra Y f = extra Y a := congrArg Tag.atall eq
  have sg : score Y s g = score Y s c := by
    rcases hgc with rfl|rfl <;> simp [score,add_comm]
  have sf : score Y s f = score Y s a := by
    rcases hfa with rfl|rfl <;> simp [score,add_comm]
  rw [cg,tf,sg,sf] at l
  exact ⟨l.1.1.1,l.1.1.2,l.1.2,l.2⟩

theorem universal_centre (t : Triangle Y p) (sub : Y ⊆ X)
    (r : Heavy X Y R) (q : Heavy X Y Q) (d : Disjoint R Q)
    (hs : Ln X s) (sn : 2 ≤ (s ∩ Y).card) (sr : s ∉ R) (sq : s ∉ Q)
    (aa : Two R a) (bb : Two Q b) (cost : mass Y a + mass Y b ≤ 1)
    (ta : extra Y a = 1) (tb : extra Y b = 1)
    (sa : score Y s a ≤ 1) (sb : score Y s b ≤ 1) :
    mass Y a + mass Y b = 1 ∧ score Y s a = 1 ∧ score Y s b = 1 := by
  obtain ⟨f,hf,ff,hfa⟩ := orient t sub r aa
  obtain ⟨g,hg,gg,hgb⟩ := orient t sub q bb
  have tf : extra Y f = 1 := by
    rcases hfa with rfl|rfl <;> simpa [extra,or_comm] using ta
  have tg : extra Y g = 1 := by
    rcases hgb with rfl|rfl <;> simpa [extra,or_comm] using tb
  have sf : score Y s f = score Y s a := by
    rcases hfa with rfl|rfl <;> simp [score,add_comm]
  have sg : score Y s g = score Y s b := by
    rcases hgb with rfl|rfl <;> simp [score,add_comm]
  have mf : mass Y f = mass Y a := by
    rcases hfa with rfl|rfl <;> simp [mass,inter_comm]
  have mg : mass Y g = mass Y b := by
    rcases hgb with rfl|rfl <;> simp [mass,inter_comm]
  have i := List.all_eq_true.mp central_test _ ff
  simp only [tall_val t ff,tf,beq_self_eq_true,Bool.not_true,Bool.false_or] at i
  have j := List.all_eq_true.mp i _ gg
  simp only [weight_val t,mg,mf,tall_val t gg,tg,cross_val t r q d hf hg,decide_eq_true cost,
    beq_self_eq_true,Bool.and_true,Bool.not_true,Bool.false_or] at j
  have k := List.all_eq_true.mp j _ (encode_line t hs sub sn)
  simp only [ok_single t hs r sr hf,ok_single t hs q sq hg,degree_val t,
    sf,sg,decide_eq_true sa,decide_eq_true sb,Bool.and_true,Bool.not_true,
    Bool.false_or,Bool.and_eq_true,beq_iff_eq] at k
  exact ⟨k.1.1,k.1.2,k.2⟩

end GM4S.Eight

namespace GM4S.Eight
noncomputable def defect (R Q : F) := ∑ x ∈ U Q, ((R.filter fun l => x ∈ l).card - 1)
def Exact (G : Finset F) := ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q →
  defect R Q + defect Q R + ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card = 1

variable {X Y L A B C s z : N} {G : Finset F} {E R Q P : F} {a b c : Duo}

theorem Exact.clash (h : Exact G) : Conflict G := fun R r Q q n =>
  (Nat.le_add_right _ _).trans (h R r Q q n).le

theorem incurred {x : Pt} (aR : Two R a) (hx : x ∈ a.1 ∩ a.2) (xq : x ∈ U Q) :
    1 ≤ defect R Q := by
  have t := paid (singleton_subset_iff.mpr xq) aR
  have one : mass {x} a = 1 := if_pos ⟨x,mem_inter.mpr ⟨hx,mem_singleton_self _⟩⟩
  rw [one] at t
  exact t

namespace Triple
variable (D : GM4S.Triple X G E)
include D

theorem regular (h : Exact G) (r : R ∈ G) (q : Q ∈ G) (ne : R ≠ Q)
    (cost : 1 ≤ defect R Q) (lr : L ∈ R ∩ E) : (L ∩ M X Q).card = 2 := by
  have g := h _ r _ q ne
  have no : defect Q R = 0 := by omega
  have all (m) (mq : m ∈ Q) : (L ∩ m).card = 1 := by
    have i := (D.seven _ (mem_inter.mp lr).2).1.meet ((D.family Q q).1 _ mq)
      (fun e => disjoint_left.mp (D.disj _ r _ q ne).1 (mem_inter.mp lr).1 (e.symm ▸ mq))
    by_contra f
    have dis : Disjoint L m := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    have pos : 0 < ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card :=
      card_pos.mpr ⟨(L,m),mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp lr).1,mq⟩,dis⟩⟩
    omega
  have dj : (Q : Set N).PairwiseDisjoint (fun m => L ∩ m) := by
    intro m hm n hn dif
    refine disjoint_left.mpr fun x hx hy => ?_
    have t := incurred (a := (m,n)) (show Two Q (m,n) from ⟨hm,hn,dif⟩)
      (mem_inter.mpr ⟨(mem_inter.mp hx).2,(mem_inter.mp hy).2⟩)
      (inU (mem_inter.mp lr).1 (mem_inter.mp hx).1)
    omega
  have count : (L ∩ U Q).card = 5 := by
    rw [show L ∩ U Q = Q.biUnion (fun m => L ∩ m) by ext; simp [U];grind]
    rw [card_biUnion dj,sum_congr rfl all,sum_const,smul_eq_mul,(D.family Q q).2.1]
  have ls := D.seven _ (mem_inter.mp lr).2
  have eq : L ∩ M X Q = L \ U Q := by
    ext p
    simp only [M,mem_inter,mem_sdiff]
    exact ⟨fun t => ⟨t.1,t.2.2⟩,fun t => ⟨t.1,ls.1.sub t.1,t.2⟩⟩
  rw [eq]
  have w := card_sdiff_add_card_inter L (U Q)
  rw [ls.2,count] at w
  omega

theorem double_split (h : Exact G) (r : R ∈ G) (q : Q ∈ G) (u : P ∈ G)
    (rq : R ≠ Q) (rp : R ≠ P) (qp : Q ≠ P)
    (ca : C ∈ R ∩ E) (aa : A ∈ R ∩ E) (bb : B ∈ R ∩ E)
    (cn : C ≠ A) (dn : C ≠ B) (ab : Disjoint A B) (ac : ¬ Disjoint C A) (bc : ¬ Disjoint C B) :
    (mass (M X Q) (C,A) = 1 ∧ mass (M X P) (C,B) = 1) ∨
    (mass (M X P) (C,A) = 1 ∧ mass (M X Q) (C,B) = 1) := by
  obtain ⟨x,hx⟩ := not_disjoint_iff_nonempty_inter.mp ac
  obtain ⟨y,hy⟩ := not_disjoint_iff_nonempty_inter.mp bc
  have xy : x ≠ y := fun e => disjoint_left.mp ab (mem_inter.mp hx).2 (e.symm ▸ (mem_inter.mp hy).2)
  have cr := (mem_inter.mp ca).1
  have ar := (mem_inter.mp aa).1
  have br := (mem_inter.mp bb).1
  have xx := (D.seven _ (mem_inter.mp ca).2).1.sub (mem_inter.mp hx).1
  have yy := (D.seven _ (mem_inter.mp ca).2).1.sub (mem_inter.mp hy).1
  have missed_alt (V) (v : V ∈ G) (n : R ≠ V) : x ∈ M X V ∨ y ∈ M X V := by
    by_contra! bad
    have xv : x ∈ U V := Classical.byContradiction fun e => bad.1 (mem_sdiff.mpr ⟨xx,e⟩)
    have yv : y ∈ U V := Classical.byContradiction fun e => bad.2 (mem_sdiff.mpr ⟨yy,e⟩)
    let f (w) := (R.filter fun l => w ∈ l).card-1
    have value (w : Pt) (m : N) (hm : w ∈ C ∩ m) (mr : m ∈ R) (mc : C ≠ m) : 1 ≤ f w := by
      have inc : ({C,m} : F) ⊆ R.filter fun l => w ∈ l := insert_subset
        (mem_filter.mpr ⟨cr,(mem_inter.mp hm).1⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mr,(mem_inter.mp hm).2⟩))
      have t := card_le_card inc
      rw [card_pair mc] at t
      unfold f
      omega
    have t := sum_le_sum_of_subset (f:=f)
      (show ({x,y} : N) ⊆ U V from insert_subset xv (singleton_subset_iff.mpr yv))
    rw [sum_pair xy] at t
    have lo := Nat.add_le_add (value x A hx ar cn) (value y B hy br dn)
    have high : (∑ w ∈ U V, f w) ≤ 1 := (Nat.le_add_right _ _).trans (h.clash _ r _ v n)
    omega
  have dis := (D.disj Q q P u qp).2
  rcases missed_alt Q q rq with xq|yq
  · have yp := (missed_alt P u rp).resolve_left (disjoint_left.mp dis xq)
    exact .inl ⟨if_pos ⟨x,mem_inter.mpr ⟨hx,xq⟩⟩,if_pos ⟨y,mem_inter.mpr ⟨hy,yp⟩⟩⟩
  have xp := (missed_alt P u rp).resolve_right (disjoint_left.mp dis yq)
  exact .inr ⟨if_pos ⟨x,mem_inter.mpr ⟨hx,xp⟩⟩,if_pos ⟨y,mem_inter.mpr ⟨hy,yq⟩⟩⟩

theorem side (h : Exact G) (r : R ∈ G) (q : Q ∈ G) (u : P ∈ G)
    (rq : R ≠ Q) (rp : R ≠ P) (qp : Q ≠ P)
    (ca : C ∈ R ∩ E) (aa : A ∈ R ∩ E) (bb : B ∈ R ∩ E)
    (cn : C ≠ A) (dn : C ≠ B) (ab : Disjoint A B)
    (xq : mass (M X Q) (C,A) = 1) (yp : mass (M X P) (C,B) = 1)
    (bb' : Two (P ∩ E) b) (se : s ∈ E \ G.biUnion id) :
    extra (M X R) b = 1 ∧ 1 ≤ score (M X Q) s b ∧
    1 ≤ score (M X Q) s (C,A) + uses (M X Q) (s ∩ B) ∧
    (extra (M X Q) b = 0 → score (M X Q) s b ≤ 1 →
      3 ≤ score (M X Q) s (C,A) + uses (M X Q) (s ∩ B)) := by
  have rq0 := paid (inside D u q qp.symm) (show Two R (C,B) from
    ⟨(mem_inter.mp ca).1,(mem_inter.mp bb).1,dn⟩)
  rw [yp] at rq0
  have rp0 := paid (inside D q u qp) (show Two R (C,A) from
    ⟨(mem_inter.mp ca).1,(mem_inter.mp aa).1,cn⟩)
  rw [xq] at rp0
  have mq : mass (M X Q) b = 0 := by
    have g := paid (inside D q r rq.symm) bb'.left
    have j := h.clash _ r _ u rp
    omega
  have ct : extra (M X Q) (C,A) = 0 := by
    simp [extra,regular D h r q rq rq0 ca,regular D h r q rq rq0 aa]
  have vu : score (M X Q) B (C,A) = 0 := by
    have d := D.disj _ q _ u qp
    have w := mass_three (X := (∅ : N)) (Y:=M X Q) (Z:=M X P) (e:=(C,B))
      ((D.seven _ (mem_inter.mp ca).2).1.meet (D.seven _ (mem_inter.mp bb).2).1 dn)
      d.2 (by simp) (by simp)
    have j : mass (M X Q) (C,B) = 0 := by omega
    have zero : uses (M X Q) (B ∩ A) = 0 := by
      simp [uses,disjoint_iff_inter_eq_empty.mp ab.symm]
    change uses (M X Q) (B ∩ C) + uses (M X Q) (B ∩ A) = 0
    rw [inter_comm B C,zero,add_zero]
    exact j
  have sn (V) (v : V ∈ G) : s ∉ V := fun i =>
    (mem_sdiff.mp se).2 (mem_biUnion.mpr ⟨V,v,i⟩)
  have no (V) (v : V ∈ G) : s ∉ V ∩ E := fun i => sn V v (mem_inter.mp i).1
  obtain ⟨p,t⟩ := triangle D q
  have w := universal_side t sdiff_subset
    (heavy D q inter_subset_right ((D.disj _ u _ q qp.symm).1.mono_left inter_subset_left))
    (heavy D q inter_subset_right ((D.disj _ r _ q rq).1.mono_left inter_subset_left))
    ((D.disj _ u _ r rp.symm).1.mono inter_subset_left inter_subset_left)
    (D.seven _ (mem_sdiff.mp se).1).1
    ((Nat.le_add_right _ _).trans (cost D q (mem_sdiff.mp se).1 (sn _ q)))
    (no _ u) (no _ r) bb' (show Two (R ∩ E) (C,A) from ⟨ca,aa,cn⟩) bb xq ct
    (regular D h r q rq rq0 bb) vu mq
  have high := demand D r (show Two R (C,A) from
    ⟨(mem_inter.mp ca).1,(mem_inter.mp aa).1,cn⟩) bb' (D.disj _ u _ r rp.symm).1 (M X Q)
  rw [w.1] at high
  exact ⟨le_antisymm (by unfold extra; split <;> decide) high,w.2⟩

theorem last (h : Exact G) (r : R ∈ G) (q : Q ∈ G) (u : P ∈ G)
    (rq : R ≠ Q) (rp : R ≠ P) (qp : Q ≠ P)
    (ca : C ∈ R ∩ E) (aa : A ∈ R ∩ E) (bb : B ∈ R ∩ E)
    (cn : C ≠ A) (dn : C ≠ B) (ab : Disjoint A B)
    (xq : mass (M X Q) (C,A) = 1) (yp : mass (M X P) (C,B) = 1)
    (aa' : Two (Q ∩ E) a) (bb' : Two (P ∩ E) b)
    (se : s ∈ E \ G.biUnion id) : False := by
  obtain ⟨tb,bs,cs,largeB⟩ := side D h r q u rq rp qp ca aa bb cn dn ab xq yp bb' se
  obtain ⟨ta,as',ds,largeA⟩ := side D h r u q rp rq qp.symm ca bb aa dn cn ab.symm yp xq aa' se
  have no (V) (v : V ∈ G) : s ∉ V := fun i =>
    (mem_sdiff.mp se).2 (mem_biUnion.mpr ⟨V,v,i⟩)
  have out (V) (v : V ∈ G) : s ∉ V ∩ E := fun i => no V v (mem_inter.mp i).1
  have ls := D.seven _ (mem_sdiff.mp se).1
  have single (V) (v : V ∈ G) (l) (hl : l ∈ V ∩ E) : (s ∩ l).card ≤ 1 :=
    ls.1.meet (D.seven _ (mem_inter.mp hl).2).1 (fun e => out _ v (e.symm ▸ hl))
  have f : score (M X P) s a + score (M X R) s a ≤ 2 :=
    fee (single _ q _ aa'.1) (single _ q _ aa'.2.1) (D.disj _ u _ r rp.symm).2
  have g : score (M X Q) s b + score (M X R) s b ≤ 2 :=
    fee (single _ u _ bb'.1) (single _ u _ bb'.2.1) (D.disj _ q _ r rq.symm).2
  obtain ⟨p,t⟩ := triangle D r
  have ma := paid (inside D r u rp) aa'.left
  have mb := paid (inside D r q rq) bb'.left
  obtain ⟨m,sa,sb⟩ := universal_centre t sdiff_subset
    (heavy D r inter_subset_right ((D.disj _ q _ r rq.symm).1.mono_left inter_subset_left))
    (heavy D r inter_subset_right ((D.disj _ u _ r rp.symm).1.mono_left inter_subset_left))
    ((D.disj _ q _ u qp).1.mono inter_subset_left inter_subset_left)
    ls.1 ((Nat.le_add_right _ _).trans (cost D r (mem_sdiff.mp se).1 (no _ r)))
    (out _ q) (out _ u) aa' bb'
    ((Nat.add_le_add ma mb).trans (h.clash _ q _ u qp)) ta tb (by omega) (by omega)
  have lim : score (M X Q) s (C,A) + uses (M X Q) (s ∩ B) +
      (score (M X P) s (C,B) + uses (M X P) (s ∩ A)) ≤ 3 := by
    have d := (D.disj _ q _ u qp).2
    have wa := uses_add (single _ r _ aa) d
    have wb := uses_add (single _ r _ bb) d
    have wc := uses_add (single _ r _ ca) d
    change uses (M X Q) (s ∩ C) + uses (M X Q) (s ∩ A) + uses (M X Q) (s ∩ B) +
      (uses (M X P) (s ∩ C) + uses (M X P) (s ∩ B) + uses (M X P) (s ∩ A)) ≤ 3
    omega
  by_cases pos : 1 ≤ mass (M X R) a
  · have z : extra (M X P) a = 0 := by
      have w : 1 ≤ defect Q P := pos.trans ma
      simp [extra,regular D h q u qp w aa'.1,regular D h q u qp w aa'.2.1]
    have := largeA z (by omega)
    omega
  have z : extra (M X Q) b = 0 := by
    have w : 1 ≤ defect P Q := le_trans (by omega : 1 ≤ mass (M X R) b) mb
    simp [extra,regular D h u q qp.symm w bb'.1,regular D h u q qp.symm w bb'.2.1]
  have := largeB z (by omega)
  omega

theorem finish (h : Exact G)
    (fork : ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, b ≠ c → Disjoint a b → ¬ Disjoint a c)
    (internal : ∀ R ∈ G, (R ∩ E).card = 3 →
      ∃ a ∈ R ∩ E, ∃ b ∈ R ∩ E, a ≠ b ∧ Disjoint a b)
    (ext : (E \ G.biUnion id).card = 1)
    (profile : ∃ R ∈ G, (R ∩ E).card = 3 ∧ ∀ Q ∈ G, Q ≠ R → (Q ∩ E).card = 2) : False := by
  obtain ⟨R,r,sz,other⟩ := profile
  obtain ⟨A,aa,B,bb,ab,dis⟩ := internal _ r sz
  have t := card_erase_of_mem aa
  have t' := card_erase_of_mem (mem_erase.mpr ⟨ab.symm,bb⟩ : B ∈ (R ∩ E).erase A)
  obtain ⟨C,hc⟩ := card_pos.mp (show 0 < (((R ∩ E).erase A).erase B).card by omega)
  obtain ⟨cb,v⟩ := mem_erase.mp hc
  obtain ⟨ca,cc⟩ := mem_erase.mp v
  have ac : ¬Disjoint C A := fun d =>
    fork _ (mem_inter.mp aa).2 _ (mem_inter.mp bb).2 _ (mem_inter.mp cc).2 cb.symm dis d.symm
  have bc : ¬Disjoint C B := fun d =>
    fork _ (mem_inter.mp bb).2 _ (mem_inter.mp aa).2 _ (mem_inter.mp cc).2 ca.symm dis.symm d.symm
  obtain ⟨s,se⟩ := card_pos.mp (show 0 < (E \ G.biUnion id).card by omega)
  obtain ⟨Q,P,qp,eq⟩ := card_eq_two.mp
    (show (G.erase R).card = 2 by rw [card_erase_of_mem r,D.three])
  obtain ⟨qr,q⟩ := mem_erase.mp (show Q ∈ G.erase R by rw [eq];simp)
  obtain ⟨pr,u⟩ := mem_erase.mp (show P ∈ G.erase R by rw [eq];simp)
  have chooseTwo (S : F) (n : S.card = 2) : ∃ t, Two S t := by
    obtain ⟨m,l,ne,rfl⟩ := card_eq_two.mp n
    exact ⟨(m,l),by simp [Two,ne]⟩
  obtain ⟨a,ha⟩ := chooseTwo _ (other _ q qr)
  obtain ⟨b,hb⟩ := chooseTwo _ (other _ u pr)
  rcases double_split D h r q u qr.symm pr.symm qp cc aa bb ca cb dis ac bc with
    ⟨i,j⟩ | ⟨i,j⟩
  · exact last D h r q u qr.symm pr.symm qp cc aa bb ca cb dis i j ha hb se
  exact last D h r u q pr.symm qr.symm qp.symm cc aa bb ca cb dis i j hb ha se

end Triple
end GM4S.Eight

open GM4S GM4S.Eight
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro X gc ln cap low M G three fam disj priv short Z zs core pair total per
    cover used one T n rich fees E e d fork weight internal pay size ext profile
  have D : GM4S.Triple X G E :=
    ⟨gc,three,fun R r => (fam R).mp r,disj,priv,fun R r => (short R r).2,
      fun l h => ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩⟩
  exact GM4S.Eight.Triple.finish D pair fork internal ext profile
