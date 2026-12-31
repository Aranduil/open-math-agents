import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
# Two exterior seven-node lines and two seven-node lines in each family

Choose two lines from each of the three families and two exterior
lines. On the missed set of one family, the other six lines have
pairwise distinct traces of size at least two. Three triple lines
give coordinates on the six missed points. Every trace is one of
ten masks, with extra compatibility constraints when two masks meet.

At each missed set record how many exterior lines meet each selected
carrier. Record also when two carriers of one family meet a carrier
from the other at the same node. Such a coincidence forces that
third carrier to have a triple trace on the other missed set.

The kernel checks a finite table of 29 relaxed local possibilities.
They cannot be joined round the three families. Each carrier meets
each exterior line in at most one point, and the exterior lines
themselves can meet in just one of the missed sets at most.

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
def lo (a e : Couple) := min (degree a.1 e) (degree a.2 e)
def hi (a e : Couple) := max (degree a.1 e) (degree a.2 e)
def weight (a : Couple) := meet a.1 a.2
def viable (a b e : Couple) := cross a b && cross a e && cross b e &&
    decide (weight a + weight b ≤ 1)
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

def tag (a b e : Couple) : Tag :=
  ⟨weight e,lo a e,hi a e,lo b e,hi b e,tall a,tall b,both a b,both b a⟩

def relax (x y : Tag) := decide (x.close ≤ y.close) &&
  decide (x.amin ≤ y.amin) && decide (x.amax ≤ y.amax) && decide (x.bmin ≤ y.bmin) &&
  decide (x.bmax ≤ y.bmax) && decide (y.atall ≤ x.atall) && decide (y.btall ≤ x.btall) &&
  decide (x.ac ≤ y.ac) && decide (x.bc ≤ y.bc)

def link (x y : Tag) := decide (x.bmin + y.amax ≤ 2) && decide (x.bmax + y.amin ≤ 2) &&
  decide (x.ac ≤ y.atall) && decide (y.bc ≤ x.btall)

def tags : List Tag := [⟨0,1,1,0,2,0,0,1,0⟩,
  ⟨0,0,2,1,1,0,0,0,1⟩,
  ⟨1,1,2,0,2,0,1,0,0⟩,
  ⟨1,0,2,1,2,1,0,0,0⟩,
  ⟨0,0,1,1,2,0,1,1,0⟩,
  ⟨0,0,2,1,2,0,1,0,0⟩,
  ⟨0,1,2,1,1,0,1,0,0⟩,
  ⟨1,1,1,0,1,1,0,1,0⟩,
  ⟨0,1,2,1,1,1,0,0,0⟩,
  ⟨0,1,2,0,1,1,0,0,1⟩,
  ⟨0,1,2,0,2,1,0,0,0⟩,
  ⟨1,1,2,0,1,1,0,0,0⟩,
  ⟨1,0,1,1,1,0,1,0,1⟩,
  ⟨0,1,1,1,2,0,1,0,0⟩,
  ⟨1,0,1,1,2,0,1,0,0⟩,
  ⟨0,1,1,1,2,1,0,0,0⟩,
  ⟨0,1,2,1,2,1,1,0,0⟩,
  ⟨1,1,2,0,1,1,1,0,1⟩,
  ⟨0,2,2,1,1,1,1,0,0⟩,
  ⟨1,1,1,1,1,0,1,0,0⟩,
  ⟨1,0,1,1,2,1,1,1,0⟩,
  ⟨0,1,1,2,2,1,1,0,0⟩,
  ⟨1,1,1,1,1,1,0,0,0⟩,
  ⟨1,0,2,1,1,1,0,1,0⟩,
  ⟨0,1,2,0,2,1,1,0,1⟩,
  ⟨0,2,2,0,2,1,1,0,0⟩,
  ⟨1,1,1,0,2,0,1,0,1⟩,
  ⟨0,0,2,1,2,1,1,1,0⟩,
  ⟨0,0,2,2,2,1,1,0,0⟩]

def couples : List Couple := [(3,5),(3,6),(3,9),(3,18),(3,28),(3,36),(3,42),(3,49),(5,6),(5,9),(5,18),(5,28),(5,36),(5,42),(5,49),(6,9),(6,18),(6,28),(6,36),(6,42),(6,49),(7,9),(7,18),(7,28),(7,36),(7,42),(7,49),(9,18),(9,28),(9,36),(9,42),(9,49),(18,28),(18,36),(18,42),(18,49),(28,36),(28,42),(28,49),(36,42),(36,49),(42,49)]

set_option maxRecDepth 2000 in
set_option maxHeartbeats 5000000 in
theorem local_test : (couples.all fun a => couples.all fun b =>
    !cross a b || decide (1 < weight a + weight b) || couples.all fun e =>
    !cross a e || !cross b e || tags.any fun x => relax x (tag a b e)) = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 3000000 in
theorem global_test : (tags.all fun x => tags.all fun y => !link x y || tags.all fun z =>
    !link y z || !link z x || decide (1 < x.close + y.close + z.close)) = true := by
  decide +kernel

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

def Allowed (x : Tag) := ∃ s ∈ tags, relax s x = true

theorem allowed (a b e : Couple) (ha : a ∈ couples) (hb : b ∈ couples) (he : e ∈ couples)
    (ab : cross a b = true) (ae : cross a e = true) (be : cross b e = true)
    (le : weight a + weight b ≤ 1) : Allowed (tag a b e) := by
  have g := List.all_eq_true.mp (List.all_eq_true.mp local_test a ha) b hb
  simp only [ab,Bool.not_true,decide_eq_false (not_lt.mpr le),Bool.false_or] at g
  have h := List.all_eq_true.mp g e he
  simp only [ae,be,Bool.not_true,Bool.false_or,List.any_eq_true] at h
  exact h

theorem relax_link {x y x' y' : Tag} (a : relax x' x = true) (b : relax y' y = true)
    (c : link x y = true) : link x' y' = true := by
  simp only [relax,link,Bool.and_eq_true,decide_eq_true_eq] at *
  omega

theorem impossible {x y z : Tag} (a : Allowed x) (b : Allowed y) (c : Allowed z)
    (xy : link x y = true) (yz : link y z = true) (zx : link z x = true)
    (cnt : x.close + y.close + z.close ≤ 1) : False := by
  obtain ⟨i,hi,ia⟩ := a
  obtain ⟨j,hj,jb⟩ := b
  obtain ⟨k,hk,kc⟩ := c
  have g := List.all_eq_true.mp (List.all_eq_true.mp global_test i hi) j hj
  simp only [relax_link ia jb xy,Bool.not_true,Bool.false_or] at g
  have h := List.all_eq_true.mp g k hk
  simp only [relax_link jb kc yz,relax_link kc ia zx,Bool.not_true,Bool.false_or,
    decide_eq_true_eq] at h
  simp only [relax,Bool.and_eq_true,decide_eq_true_eq] at ia jb kc
  omega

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

theorem equal_view (t : Triangle Y p) (ha : enc p a ∈ couples) (hb : enc p b ∈ couples)
    (e : Duo) : tag (enc p a) (enc p b) (enc p e) = view Y a b e := by
  have d (m : N) : degree (code p m) (enc p e) = score Y m e :=
    congrArg₂ Nat.add (meet_val t _ _) (meet_val t _ _)
  rw [tag,weight_val t,tall_val t ha,tall_val t hb,both_val t,both_val t]
  unfold view lo hi
  rw [show (enc p a).1 = code p a.1 from rfl,show (enc p a).2 = code p a.2 from rfl,
    show (enc p b).1 = code p b.1 from rfl,show (enc p b).2 = code p b.2 from rfl,
    d,d,d,d]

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

theorem valid_view (t : Triangle Y p) (sub : Y ⊆ X)
    (h : Heavy X Y R) (g : Heavy X Y Q) (f : Heavy X Y T)
    (d : Disjoint R Q) (d1 : Disjoint R T) (d2 : Disjoint Q T)
    (aa : Two R a) (bb : Two Q b) (ee : Two T e)
    (cost : mass Y a + mass Y b ≤ 1) : Allowed (view Y a b e) := by
  obtain ⟨m,hm,sm,eqm⟩ := orient t sub h aa
  obtain ⟨n,hn,sn,eqn⟩ := orient t sub g bb
  obtain ⟨o,ho,so,eqo⟩ := orient t sub f ee
  have mm : mass Y m = mass Y a := by rcases eqm with rfl|rfl <;> simp [mass,inter_comm]
  have nn : mass Y n = mass Y b := by rcases eqn with rfl|rfl <;> simp [mass,inter_comm]
  have k := allowed _ _ _ sm sn so (cross_val t h g d hm hn) (cross_val t h f d1 hm ho)
    (cross_val t g f d2 hn ho) (by rw [weight_val t,weight_val t,mm,nn]; exact cost)
  rw [equal_view t sm sn] at k
  rcases eqm with rfl|rfl <;> rcases eqn with rfl|rfl <;> rcases eqo with rfl|rfl <;>
    simpa only [swap1,swap2,swap3] using k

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

theorem score_charge (x : score Y b.1 e + score Z b.1 e ≤ 2)
    (y : score Y b.2 e + score Z b.2 e ≤ 2) :
    min (score Y b.1 e) (score Y b.2 e) + max (score Z b.1 e) (score Z b.2 e) ≤ 2 ∧
    max (score Y b.1 e) (score Y b.2 e) + min (score Z b.1 e) (score Z b.2 e) ≤ 2 := by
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

theorem view_ok (cl : Conflict G) (r : R ∈ G) (q : Q ∈ G) (u : P ∈ G)
    (rq : R ≠ Q) (rp : R ≠ P) (qp : Q ≠ P)
    (aa : Two (Q ∩ E) a) (bb : Two (P ∩ E) b) (ee : Two (E \ G.biUnion id) e) :
    Allowed (view (M X R) a b e) := by
  have away (F) (h : F ∈ G) : Disjoint (E \ G.biUnion id) F :=
    disjoint_left.mpr fun _ i j => (mem_sdiff.mp i).2 (mem_biUnion.mpr ⟨F,h,j⟩)
  have aq := (paid (inside D r u rp) aa.left)
  have bp := (paid (inside D r q rq) bb.left)
  obtain ⟨p,t⟩ := triangle D r
  exact valid_view t sdiff_subset
    (heavy D r inter_subset_right ((D.disj _ q _ r rq.symm).1.mono_left inter_subset_left))
    (heavy D r inter_subset_right ((D.disj _ u _ r rp.symm).1.mono_left inter_subset_left))
    (heavy D r sdiff_subset (away _ r))
    ((D.disj _ q _ u qp).1.mono inter_subset_left inter_subset_left)
    ((away _ q).symm.mono_left inter_subset_left) ((away _ u).symm.mono_left inter_subset_left)
    aa bb ee ((Nat.add_le_add aq bp).trans (cl Q q P u qp))

variable {c : Duo}
theorem connected (r : R ∈ G) (q : Q ∈ G) (u : P ∈ G)
    (rq : R ≠ Q) (rp : R ≠ P) (qp : Q ≠ P)
    (aa : Two (Q ∩ E) a) (bb : Two (P ∩ E) b) (cc : Two (R ∩ E) c)
    (ee : Two (E \ G.biUnion id) e) :
    link (view (M X R) a b e) (view (M X Q) b c e) = true := by
  have pay (m) (hm : m ∈ P ∩ E) : score (M X R) m e + score (M X Q) m e ≤ 2 := by
    have help (l) (hl : l ∈ E \ G.biUnion id) : (m ∩ l).card ≤ 1 := by
      refine (D.seven _ (mem_inter.mp hm).2).1.meet (D.seven _ (mem_sdiff.mp hl).1).1 ?_
      intro eq
      exact (mem_sdiff.mp hl).2 (mem_biUnion.mpr ⟨P,u,eq ▸ (mem_inter.mp hm).1⟩)
    exact fee (help _ ee.1) (help _ ee.2.1) (D.disj _ r _ q rq).2
  simp only [link,view,Bool.and_eq_true]
  have w := score_charge (pay _ bb.1) (pay _ bb.2.1)
  exact ⟨⟨⟨decide_eq_true w.1,decide_eq_true w.2⟩,decide_eq_true (demand D q aa.left bb
    (D.disj _ u _ q qp.symm).1 _)⟩,decide_eq_true (demand D r cc.left bb (D.disj _ u _ r rp.symm).1 _)⟩

theorem contradiction_eight (cl : Conflict G) (cnt : (E \ G.biUnion id).card = 2)
    (two : ∀ R ∈ G, (R ∩ E).card = 2) : False := by
  obtain ⟨R,Q,P,rq,rp,qp,eq⟩ := card_eq_three.mp D.three
  have r : R ∈ G := by rw [eq];simp
  have q : Q ∈ G := by rw [eq];simp
  have u : P ∈ G := by rw [eq];simp
  have chooseTwo (S : F) (h : S.card = 2) : ∃ t, Two S t := by
    obtain ⟨m,l,ne,rfl⟩ := card_eq_two.mp h
    exact ⟨(m,l),by simp [Two,ne]⟩
  obtain ⟨a,aa⟩ := chooseTwo _ (two Q q)
  obtain ⟨b,bb⟩ := chooseTwo _ (two P u)
  obtain ⟨c,cc⟩ := chooseTwo _ (two R r)
  obtain ⟨e,ee⟩ := chooseTwo _ cnt
  have sz := (D.seven _ (mem_sdiff.mp ee.1).1).1.meet
    (D.seven _ (mem_sdiff.mp ee.2.1).1).1 ee.2.2
  exact impossible (view_ok D cl r q u rq rp qp aa bb ee)
    (view_ok D cl q u r qp rq.symm rp.symm bb cc ee)
    (view_ok D cl u r q rp.symm qp.symm rq cc aa ee)
    (connected D r q u rq rp qp aa bb cc ee)
    (connected D q u r qp rq.symm rp.symm bb cc aa ee)
    (connected D u r q rp.symm qp.symm rq cc aa bb ee)
    (mass_three (e:=e) sz (D.disj _ q _ u qp).2 (D.disj _ r _ q rq).2 (D.disj _ r _ u rp).2)

end Triple
end GM4S.Eight

open GM4S GM4S.Eight
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro X gc ln cap low M G three fam disj priv short Z zs core pair total per
    cover used one T n rich fees E e d fork weight internal pay size ext two
  have D : GM4S.Triple X G E :=
    ⟨gc,three,fun R r => (fam R).mp r,disj,priv,fun R r => (short R r).2,
      fun l h => ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩⟩
  have cl : Conflict G := by
    intro R r Q q ne
    exact (Nat.le_add_right _ _).trans (pair R r Q q ne).le
  exact GM4S.Eight.Triple.contradiction_eight D cl ext two
