import OMAReductions.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
namespace CompactProjection1771
open Finset
abbrev Cell := ℤ × ℤ
def turn (z:Cell):Cell:=(-z.2,z.1)
def minus (z:Cell):Cell:=-z
def mv (s a b:Bool)(z:Cell):Cell :=
  let w:=if s then (z.2,z.1) else z
  (if a then -w.1 else w.1, if b then -w.2 else w.2)
def sign {R:Type*}[Ring R](b:Bool):R:=if b then -1 else 1
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem mv_injective (s a b:Bool):Function.Injective (mv s a b):=by
  intro x y E
  cases s <;> cases a <;> cases b <;> simpa [mv,Prod.ext_iff,and_comm] using E
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem mv_add_injective (s a b:Bool)(v:Cell):Function.Injective (fun z=>mv s a b z+v):=
  fun a' b' E=>mv_injective s a b (add_right_cancel E)

def X {p:ℕ}(z:Cell):ZMod p:=z.1
def Y {p:ℕ}(z:Cell):ZMod p:=z.2
def qdiff {p:ℕ}(z:Cell):ZMod p:=X z^2-Y z^2
def qcross {p:ℕ}(z:Cell):ZMod p:=X z*Y z

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem shifted_square {p:ℕ}(S:Finset Cell)(card:S.card=p)(f:Cell→ZMod p)
    (center:(∑z∈S,f z)=0)(v:ZMod p):
    (∑z∈S,(f z+v)^2)=∑z∈S,(f z)^2:=by
  simp_rw [add_sq,sum_add_distrib,show ∀ x:ZMod p,2*x*v=(2*v)*x by intro x;ring,
    ←Finset.mul_sum,center,mul_zero,add_zero,sum_const,nsmul_eq_mul,card,ZMod.natCast_self,zero_mul,add_zero]
/- Translation contributes no second-moment change for a set of p cells
whose two first moments vanish modulo p. Swapping is the only sign in
the difference of the pure second moments. -/
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem tile_diff {p:ℕ}(S:Finset Cell)(card:S.card=p)
    (cx:(∑z∈S,X (p:=p) z)=0)(cy:(∑z∈S,Y (p:=p) z)=0)
    (s a b:Bool)(v:Cell):
    (∑ z∈S.image (fun z=>mv s a b z+v),qdiff (p:=p) z)=
      sign s*(∑z∈S,qdiff (p:=p) z):=by
  rw [sum_image (fun _ _ _ _ E=>mv_add_injective s a b v E)]
  have nx:(∑z∈S,-X (p:=p) z)=0:=by rw [sum_neg_distrib,cx,neg_zero]
  have ny:(∑z∈S,-Y (p:=p) z)=0:=by rw [sum_neg_distrib,cy,neg_zero]
  have x:=shifted_square S card X cx (X v)
  have x':=shifted_square S card (fun z=> -X z) nx (X v)
  have y:=shifted_square S card Y cy (Y v)
  have y':=shifted_square S card (fun z=> -Y z) ny (Y v)
  have xx:=shifted_square S card X cx (Y v)
  have xx':=shifted_square S card (fun z=> -X z) nx (Y v)
  have yy:=shifted_square S card Y cy (X v)
  have yy':=shifted_square S card (fun z=> -Y z) ny (X v)
  cases s <;> cases a <;> cases b
  all_goals
    simp [qdiff,mv,X,Y,sign,sum_sub_distrib,Int.cast_add,Int.cast_neg] at *
  all_goals
    first | rw [x,y] | rw [x,y'] | rw [x',y] | rw [x',y'] | rw [yy,xx] | rw [yy,xx'] | rw [yy',xx] | rw [yy',xx']

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem shifted_cross {p:ℕ}(S:Finset Cell)(card:S.card=p)(f g:Cell→ZMod p)
    (center1:(∑z∈S,f z)=0)(center2:(∑z∈S,g z)=0)(a b:ZMod p):
    (∑z∈S,(f z+a)*(g z+b))=∑z∈S,f z*g z:=by
  simp_rw [add_mul,mul_add,sum_add_distrib,show ∀ x:ZMod p,x*b=b*x by intro x;ring,
    ←Finset.mul_sum,center1,center2,mul_zero,add_zero,sum_const,nsmul_eq_mul,card,ZMod.natCast_self,zero_mul]
  simp

/- The sign of a product of the two coordinates is the xor of the two
negation flags, independently of swapping. -/
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem tile_cross {p:ℕ}(S:Finset Cell)(card:S.card=p)
    (cx:(∑z∈S,X (p:=p) z)=0)(cy:(∑z∈S,Y (p:=p) z)=0)
    (s a b:Bool)(v:Cell):
    (∑ z∈S.image (fun z=>mv s a b z+v),qcross (p:=p) z)=
      sign (a.xor b)*(∑z∈S,qcross (p:=p) z):=by
  rw [sum_image (fun _ _ _ _ E=>mv_add_injective s a b v E)]
  have nx:(∑z∈S,-X (p:=p) z)=0:=by rw [sum_neg_distrib,cx,neg_zero]
  have ny:(∑z∈S,-Y (p:=p) z)=0:=by rw [sum_neg_distrib,cy,neg_zero]
  have E1:=shifted_cross S card X Y cx cy (X v) (Y v)
  have E2:=shifted_cross S card X (fun z=> -Y z) cx ny (X v) (Y v)
  have E3:=shifted_cross S card (fun z=> -X z) Y nx cy (X v) (Y v)
  have E4:=shifted_cross S card (fun z=> -X z) (fun z=> -Y z) nx ny (X v) (Y v)
  have E5:=shifted_cross S card Y X cy cx (X v) (Y v)
  have E6:=shifted_cross S card Y (fun z=> -X z) cy nx (X v) (Y v)
  have E7:=shifted_cross S card (fun z=> -Y z) X ny cx (X v) (Y v)
  have E8:=shifted_cross S card (fun z=> -Y z) (fun z=> -X z) ny nx (X v) (Y v)
  cases s <;> cases a <;> cases b
  all_goals
    simp [qcross,mv,X,Y,sign,Int.cast_add,Int.cast_neg,neg_mul,mul_neg,sum_neg_distrib,mul_comm] at *
  all_goals
    first | exact E1 | exact E2 | exact E3 | exact E4 | exact E5 | exact E6 | exact E7 | exact E8

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem signs_nonzero {p:ℕ}(hp:p.Prime)(h:2<p)(s:Fin p→Bool)
    (mix:∃ i j,s i=false∧s j=true):(∑ i:Fin p,sign (R:=ZMod p) (s i))≠0:=by
  letI : Fact p.Prime:=⟨hp⟩
  let n:ℕ:=(univ.filter (fun i:Fin p=>s i=true)).card
  have two:(2:ZMod p)≠0:=by
    intro E
    have H:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp E
    have :=Nat.le_of_dvd (by decide:0<2) H
    omega
  have expr(i:Fin p):sign (R:=ZMod p) (s i)=1-(if s i=true then 2 else 0):=by cases s i <;> simp [sign] <;> ring
  simp_rw [expr,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,ZMod.natCast_self,zero_mul,zero_sub,←sum_filter,sum_const,nsmul_eq_mul]
  change -((n:ZMod p)*2)≠0
  have np:0<n:=by
    obtain ⟨i,j,hi,hj⟩:=mix
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have lt:n<p:=by
    obtain ⟨i,j,hi,hj⟩:=mix
    have L: (univ.filter (fun i:Fin p=>s i=true)) ⊂ (univ:Finset (Fin p)):=by
      apply ssubset_iff_subset_ne.mpr
      refine ⟨filter_subset _ _,?_⟩
      intro E
      have H:i∈univ.filter (fun i:Fin p=>s i=true):=E.symm ▸ mem_univ i
      simp [hi] at H
    simpa [n] using card_lt_card L
  intro E
  have Z: (n:ZMod p)=0:=(mul_eq_zero.mp (neg_eq_zero.mp E)).resolve_right two
  have D:p∣n:=(ZMod.natCast_eq_zero_iff n p).mp Z
  exact (not_le_of_gt lt) (Nat.le_of_dvd np D)


def board (p:ℕ):Finset Cell :=
  ((range p).product (range p)).image (fun z:ℕ×ℕ => ((z.1:ℤ),(z.2:ℤ)))
def copies (S:Finset Cell)(s a b:Bool)(v:Cell):Finset Cell :=
  S.image (fun z=>mv s a b z+v)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem board_diff_zero (p:ℕ):(∑z∈board p,qdiff (p:=p) z)=0:=by
  unfold board
  rw [sum_image (by intro a _ b _ E; exact Prod.ext (Int.natCast_inj.mp (congrArg Prod.fst E)) (Int.natCast_inj.mp (congrArg Prod.snd E)))]
  rw [product_eq_sprod,sum_product]
  simp [qdiff,X,Y,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum, ZMod.natCast_self]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem board_cross_zero (p:ℕ)(h:2<p)(hp:p.Prime):(∑z∈board p,qcross (p:=p) z)=0:=by
  letI : Fact p.Prime:=⟨hp⟩
  have two:(2:ZMod p)≠0:=by
    intro E
    have H:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp E
    have :=Nat.le_of_dvd (by decide:0<2) H
    omega
  have L:(∑i∈range p,(i:ZMod p))=0:=by
    have E:(2:ZMod p)*(∑i∈range p,(i:ZMod p))=0:=by
      have N:=Finset.sum_range_id_mul_two p
      have V:=congrArg (fun x:ℕ=>(x:ZMod p)) N
      push_cast at V
      simpa [mul_comm] using V
    exact (mul_eq_zero.mp E).resolve_left two
  unfold board
  rw [sum_image (by intro a _ b _ E; exact Prod.ext (Int.natCast_inj.mp (congrArg Prod.fst E)) (Int.natCast_inj.mp (congrArg Prod.snd E))),product_eq_sprod,sum_product]
  simp [qcross,X,Y,←mul_sum,L]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem partition_sum {R:Type*}[AddCommMonoid R]{p:ℕ}
    (T:Fin p→Finset Cell)
    (F:∀i,T i⊆board p)(D:∀i j,i≠j→Disjoint (T i) (T j))
    (C:∀z∈board p,∃ i,z∈T i)(f:Cell→R):
    (∑z∈board p,f z)=∑i:Fin p,∑z∈T i,f z:=by
  have E:board p = univ.biUnion T:=by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩:=C z hz
      exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
    · intro hz
      obtain ⟨i,_,hi⟩:=mem_biUnion.mp hz
      exact F i hi
  rw [E,sum_biUnion]
  exact fun i _ j _ ne=>D i j ne

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem whole_tiling_moments (p:ℕ)(hp:p.Prime)(h:2<p)
    (S:Finset Cell)(card:S.card=p)
    (cx:(∑z∈S,X (p:=p) z)=0)(cy:(∑z∈S,Y (p:=p) z)=0)
    (s a b:Fin p→Bool)(v:Fin p→Cell)
    (F:∀i,copies S (s i) (a i) (b i) (v i)⊆board p)
    (D:∀i j,i≠j→Disjoint (copies S (s i) (a i) (b i) (v i)) (copies S (s j) (a j) (b j) (v j)))
    (C:∀z∈board p,∃i,z∈copies S (s i) (a i) (b i) (v i))
    (mixs:∃i j,s i=false∧s j=true)
    (mixn:∃i j,(a i).xor (b i)=false∧(a j).xor (b j)=true):
    (∑z∈S,qdiff (p:=p) z)=0 ∧ (∑z∈S,qcross (p:=p) z)=0:=by
  letI:Fact p.Prime:=⟨hp⟩
  have A:=partition_sum (fun i=>copies S (s i) (a i) (b i) (v i)) F D C (qdiff (p:=p))
  have B:=partition_sum (fun i=>copies S (s i) (a i) (b i) (v i)) F D C (qcross (p:=p))
  simp_rw [copies,tile_diff S card cx cy,←sum_mul,board_diff_zero] at A
  simp_rw [copies,tile_cross S card cx cy,←sum_mul,board_cross_zero p h hp] at B
  exact ⟨(mul_eq_zero.mp A.symm).resolve_left (signs_nonzero hp h s mixs),
    (mul_eq_zero.mp B.symm).resolve_left (signs_nonzero hp h (fun i=>(a i).xor (b i)) mixn)⟩


set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem mv_sub (s a b:Bool)(z w:Cell):mv s a b (z-w)=mv s a b z-mv s a b w:=by
  cases s <;> cases a <;> cases b <;> apply Prod.ext <;> simp [mv] <;> ring

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem centered_copies (P:Finset Cell)(c v:Cell)(s a b:Bool):
    copies (P.image (fun z=>z-c)) s a b (v+mv s a b c)=
      copies P s a b v:=by
  simp only [copies,image_image]
  congr 1
  funext z
  simp only [Function.comp_apply,mv_sub]
  abel

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem pair_center_zero (S:Finset Cell)(u:Cell)
    (d:Disjoint (S.image (fun z=>z+u)) ((S.image turn).image (fun z=>z-u)))
    (hc:∀ z∈S.image (fun z=>z+u) ∪ (S.image turn).image (fun z=>z-u),
      -z∈S.image (fun z=>z+u) ∪ (S.image turn).image (fun z=>z-u)):
    (∑z∈S,z.1)=0 ∧ (∑z∈S,z.2)=0:=by
  let L:=S.image (fun z=>z+u)
  let R:=(S.image turn).image (fun z=>z-u)
  let U:=L∪R
  have E:U.image (fun z=>-z)=U:=by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨w,hw,rfl⟩:=mem_image.mp hz
      exact hc w hw
    · rw [card_image_of_injective _ neg_injective]
  have C (f:Cell→ℤ)(hf:∀z,f (-z)= -f z):(∑z∈U,f z)=0:=by
    have H:(∑z∈U,f (-z))=∑z∈U,f z:=by
      rw [←sum_image (fun _ _ _ _ E=>neg_injective E),E]
    simp_rw [hf,sum_neg_distrib] at H
    linarith
  have A:=C Prod.fst (fun _=>rfl)
  have B:=C Prod.snd (fun _=>rfl)
  have inj:Function.Injective turn:=by
    intro x y H
    exact Prod.ext (congrArg Prod.snd H) (neg_inj.mp (congrArg Prod.fst H))
  rw [show U=L∪R from rfl,sum_union d] at A B
  simp_rw [sum_image (fun _ _ _ _ H=>add_right_cancel H),sum_image (fun _ _ _ _ H=>sub_left_inj.mp H),sum_image (fun _ _ _ _ H=>inj H)] at A B
  simp [turn,sum_add_distrib,sum_sub_distrib,sum_neg_distrib,sum_const,nsmul_eq_mul] at A B
  constructor <;> linarith

def rad (z:Cell):ℤ:=z.1^2+z.2^2

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem rad_copy (S:Finset Cell)(p:ℕ)(card:S.card=p)
    (cx:(∑z∈S,z.1)=0)(cy:(∑z∈S,z.2)=0)
    (s a b:Bool)(v c:Cell):
    (∑z∈copies S s a b v,rad (z-c))=
      (∑z∈S,rad z)+(p:ℤ)*rad (v-c):=by
  unfold copies
  rw [sum_image (fun _ _ _ _ E=>mv_add_injective s a b v E)]
  have expr (z:Cell):rad (mv s a b z+v-c)=rad z+rad (v-c)+
    2*(mv s a b z).1*(v.1-c.1)+2*(mv s a b z).2*(v.2-c.2):=by
    cases s <;> cases a <;> cases b <;> simp [rad,mv] <;> ring
  have C1:(∑z∈S,(mv s a b z).1)=0:=by
    cases s <;> cases a <;> cases b <;> simp [mv,cx,cy,sum_neg_distrib]
  have C2:(∑z∈S,(mv s a b z).2)=0:=by
    cases s <;> cases a <;> cases b <;> simp [mv,cx,cy,sum_neg_distrib]
  simp_rw [expr,sum_add_distrib,show ∀ x:ℤ,2*x*(v.1-c.1)=(2*(v.1-c.1))*x by intro x;ring,
    show ∀ x:ℤ,2*x*(v.2-c.2)=(2*(v.2-c.2))*x by intro x;ring,
    ←mul_sum,C1,C2,mul_zero,add_zero,sum_const,nsmul_eq_mul,card]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem board_radial (p:ℕ)(h:ℤ):
    (∑z∈board p,rad (z-(h,h)))=2*(p:ℤ)*(∑j∈range p,((j:ℤ)-h)^2):=by
  unfold board
  rw [sum_image (by intro a _ b _ E; exact Prod.ext (Int.natCast_inj.mp (congrArg Prod.fst E)) (Int.natCast_inj.mp (congrArg Prod.snd E))),
    product_eq_sprod,sum_product]
  simp [rad,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] <;> ring

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem whole_radial_budget (p:ℕ)(p0:0<p)(h:ℤ)
    (S:Finset Cell)(card:S.card=p)
    (cx:(∑z∈S,z.1)=0)(cy:(∑z∈S,z.2)=0)
    (s a b:Fin p→Bool)(v:Fin p→Cell)
    (F:∀i,copies S (s i) (a i) (b i) (v i)⊆board p)
    (D:∀i j,i≠j→Disjoint (copies S (s i) (a i) (b i) (v i)) (copies S (s j) (a j) (b j) (v j)))
    (C:∀z∈board p,∃i,z∈copies S (s i) (a i) (b i) (v i)):
    (∑ z∈S,rad z)+(∑ i:Fin p,rad (v i-(h,h)))=
      2*(∑j∈range p,((j:ℤ)-h)^2):=by
  have A:=partition_sum (fun i=>copies S (s i) (a i) (b i) (v i)) F D C (fun z=>rad (z-(h,h)))
  rw [board_radial] at A
  simp_rw [rad_copy S p card cx cy,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin,←mul_sum] at A
  have E:(p:ℤ)*((∑ z∈S,rad z)+(∑ i:Fin p,rad (v i-(h,h)))-2*(∑j∈range p,((j:ℤ)-h)^2))=0:=by linear_combination -A
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (by positivity))

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem turn_inj_new:Function.Injective turn:=by
  intro x y H
  exact Prod.ext (congrArg Prod.snd H) (neg_inj.mp (congrArg Prod.fst H))

abbrev Flags:=Bool×Bool×Bool
def centered (h:ℕ)(v:Cell):Cell:=v-((h:ℤ),(h:ℤ))
def axis (q:Bool)(z:Cell):ℤ:=if q then z.2 else z.1
def tiling {p:ℕ}(S:Finset Cell)(m:Fin p→Flags)(v:Fin p→Cell):Prop:=
    (∀i,copies S (m i).1 (m i).2.1 (m i).2.2 (v i)⊆board p) ∧
    (∀i j,i≠j→Disjoint (copies S (m i).1 (m i).2.1 (m i).2.2 (v i)) (copies S (m j).1 (m j).2.1 (m j).2.2 (v j))) ∧
    (∀z∈board p,∃i,z∈copies S (m i).1 (m i).2.1 (m i).2.2 (v i))
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem centered_board_mom (p h:ℕ)(q:Bool)(n:ℕ):∑z∈board p,(axis q (centered h z):ZMod p)^n=0:=by
  unfold board
  rw [sum_image (by intro a _ b _ E; exact Prod.ext (Int.natCast_inj.mp (congrArg Prod.fst E)) (Int.natCast_inj.mp (congrArg Prod.snd E))),product_eq_sprod,sum_product]
  cases q <;> simp [centered,axis,sum_const,nsmul_eq_mul,←mul_sum,ZMod.natCast_self]

def shift (S:Finset Cell)(u:Cell):Finset Cell:=S.image (fun z=>z+u)
def ref (u z:Cell):Cell:=(2*u.1-z.1,2*u.2-z.2)
def Dmoment1663 {p:ℕ}(S:Finset Cell)(f:Cell→ZMod p):ZMod p:=
  (∑z∈S.image minus,f z)-(∑z∈S.image turn,f z)

/- The signed odd-moment cancellation follows directly from central
symmetry of the disjoint translated physical pair: translate its union
by u, then pair by reflection about u. No signed-defect orbit,
medium-range geometry, or boundary theory is needed. -/
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem Dodd1663 {p:ℕ}(S:Finset Cell)(u:Cell)(f:Cell→ZMod p)
    (two:(2:ZMod p)≠0)(hp:p.Prime)
    (d:Disjoint (shift S u) (shift (S.image turn) (-u)))
    (hc:∀z∈shift S u∪shift (S.image turn) (-u),-z∈shift S u∪shift (S.image turn) (-u))
    (odd:∀z,f (ref u z)= -f z):Dmoment1663 S f=0:=by
  letI:Fact p.Prime:=⟨hp⟩
  let T:=shift S u∪shift (S.image turn) (-u)
  have A:T.image (fun z=>-z)=T:=by
    apply eq_of_subset_of_card_le
    · intro z hz;obtain ⟨w,hw,rfl⟩:=mem_image.mp hz;exact hc w hw
    · rw [card_image_of_injective _ neg_injective]
  have E:(∑z∈T,f (-z+u))=∑z∈T,f (z+u):=by
    calc
      _ = ∑z∈T.image (fun z=>-z),f (z+u):=by rw [sum_image (fun _ _ _ _ H=>neg_injective H)]
      _ = _:=by rw [A]
  have Eq(z:Cell):ref u (z+u) = -z+u:=by apply Prod.ext <;> simp [ref] <;> ring
  simp_rw [←Eq,odd,sum_neg_distrib] at E
  have Z:2*(∑z∈T,f (z+u))=0:=by linear_combination -E
  have U:(∑z∈T,f (z+u))=0:=(mul_eq_zero.mp Z).resolve_left two
  unfold T at U
  rw [sum_union d] at U
  unfold shift at U
  rw [sum_image (fun _ _ _ _ H=>add_right_cancel H),sum_image (fun _ _ _ _ H=>add_right_cancel H)] at U
  have L(z:Cell):f ((z+u)+u)= -f (-z):=by
    have H:ref u (-z)=(z+u)+u:=by apply Prod.ext <;> simp [ref] <;> ring
    rw [←H,odd]
  have R(z:Cell):f ((z+ -u)+u)=f z:=by simp [add_assoc]
  simp_rw [L,R,sum_neg_distrib] at U
  unfold Dmoment1663 minus
  rw [sum_image (fun _ _ _ _ H=>neg_injective H)]
  linear_combination -U
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem Dadd1663 {p:ℕ}(S:Finset Cell)(f g:Cell→ZMod p):
    Dmoment1663 S (fun z=>f z+g z)=Dmoment1663 S f+Dmoment1663 S g:=by
  simp [Dmoment1663,sum_add_distrib];ring
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem Dmul1663 {p:ℕ}(S:Finset Cell)(f:Cell→ZMod p)(a:ZMod p):
    Dmoment1663 S (fun z=>a*f z)=a*Dmoment1663 S f:=by
  simp [Dmoment1663,←mul_sum,mul_sub]
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem Dconst1663 {p:ℕ}(S:Finset Cell)(a:ZMod p):
    Dmoment1663 S (fun _=>a)=0:=by
  simp [Dmoment1663,card_image_of_injective _ (show Function.Injective minus from neg_injective),card_image_of_injective _ turn_inj_new]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem physical_cubic_vanish1663 (p:ℕ)(hp:p.Prime)(hp2:2<p)
    (S:Finset Cell)(u:Cell)
    (d:Disjoint (shift S u) (shift (S.image turn) (-u)))
    (hc:∀ z∈shift S u∪shift (S.image turn) (-u),-z∈shift S u∪shift (S.image turn) (-u))
    (M:(∑z∈S,qdiff (p:=p) z)=0)(N:(∑z∈S,qcross (p:=p) z)=0):
    (∑z∈S,X (p:=p) z^3)=0 ∧ (∑z∈S,Y (p:=p) z^3)=0 ∧
    (∑z∈S,X (p:=p) z^2*Y z)=0 ∧ (∑z∈S,X (p:=p) z*Y z^2)=0:=by
  letI:Fact p.Prime:=⟨hp⟩
  have two:(2:ZMod p)≠0:=by
    intro E
    have H:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp E
    have :=Nat.le_of_dvd (by decide:0<2) H
    omega
  have bd:Disjoint (S.image (fun z=>z+u)) ((S.image turn).image (fun z=>z-u)):=by
    simpa only [shift,sub_eq_add_neg] using d
  have bh:∀ z∈S.image (fun z=>z+u)∪(S.image turn).image (fun z=>z-u),
      -z∈S.image (fun z=>z+u)∪(S.image turn).image (fun z=>z-u):=by
    simpa only [shift,sub_eq_add_neg] using hc
  obtain ⟨cx,cy⟩:=pair_center_zero S u bd bh
  have cx':(∑z∈S,X (p:=p) z)=0:=by unfold X;rw [←Int.cast_sum,cx,Int.cast_zero]
  have cy':(∑z∈S,Y (p:=p) z)=0:=by unfold Y;rw [←Int.cast_sum,cy,Int.cast_zero]
  let x:Cell→ZMod p:=X
  let y:Cell→ZMod p:=Y
  let a:=x u
  let b:=y u
  have im(f:Cell→ZMod p):Dmoment1663 S f=(∑z∈S,f (-z))-(∑z∈S,f (turn z)):=by
    unfold Dmoment1663 minus
    rw [sum_image (fun _ _ _ _ E=>neg_injective E),sum_image (fun _ _ _ _ E=>turn_inj_new E)]
  have negx(z:Cell):x (-z)= -x z:=by simp [x,X]
  have negy(z:Cell):y (-z)= -y z:=by simp [y,Y]
  have qx(z:Cell):x (turn z)= -y z:=by simp [x,y,X,Y,turn]
  have qy(z:Cell):y (turn z)= x z:=by simp [x,y,X,Y,turn]
  change (∑z∈S,x z)=0 at cx'
  change (∑z∈S,y z)=0 at cy'
  have Dx:Dmoment1663 S x=0:=by rw [im];simp_rw [negx,qx,sum_neg_distrib];rw [cx',cy'];simp
  have Dy:Dmoment1663 S y=0:=by rw [im];simp_rw [negy,qy,sum_neg_distrib];rw [cx',cy'];simp
  have M':(∑z∈S,x z^2)=(∑z∈S,y z^2):=by simpa [qdiff,sum_sub_distrib,x,y] using sub_eq_zero.mp (show (∑z∈S,X (p:=p) z^2)-(∑z∈S,Y (p:=p) z^2)=0 by simpa [qdiff,sum_sub_distrib] using M)
  have N':(∑z∈S,x z*y z)=0:=N
  have Dxx:Dmoment1663 S (fun z=>x z^2)=0:=by rw [im];simp_rw [negx,qx,neg_sq,M',sub_self]
  have Dyy:Dmoment1663 S (fun z=>y z^2)=0:=by rw [im];simp_rw [negy,qy,neg_sq,M',sub_self]
  have Dxy:Dmoment1663 S (fun z=>x z*y z)=0:=by
    rw [im];simp_rw [negx,negy,qx,qy,neg_mul_neg,neg_mul,mul_comm (y _),sum_neg_distrib,N',neg_zero,sub_self]
  have RX(z:Cell):x (ref u z)-a= -(x z-a):=by simp [x,X,a,ref,Int.cast_sub,Int.cast_mul];ring
  have RY(z:Cell):y (ref u z)-b= -(y z-b):=by simp [y,Y,b,ref,Int.cast_sub,Int.cast_mul];ring
  have Cub(f:Cell→ZMod p)(c:ZMod p)(RX:∀z,f (ref u z)-c= -(f z-c))
      (D1:Dmoment1663 S f=0)(D2:Dmoment1663 S (fun z=>f z^2)=0):
      Dmoment1663 S (fun z=>f z^3)=0:=by
    have E:=Dodd1663 S u (fun z=>(f z-c)^3) two hp d hc (fun z=>by rw [RX];ring)
    have expand:(fun z=>(f z-c)^3)=(fun z=>f z^3+(-3*c)*f z^2+(3*c^2)*f z+(-c^3)):=by funext z;ring
    rw [expand] at E
    simp_rw [Dadd1663,Dmul1663,Dconst1663,D1,D2,mul_zero,add_zero] at E
    exact E
  have Mix(f g:Cell→ZMod p)(c e:ZMod p)(RF:∀z,f (ref u z)-c= -(f z-c))
      (RG:∀z,g (ref u z)-e= -(g z-e))
      (D1:Dmoment1663 S f=0)(D2:Dmoment1663 S g=0)
      (D3:Dmoment1663 S (fun z=>f z^2)=0)(D4:Dmoment1663 S (fun z=>f z*g z)=0):
      Dmoment1663 S (fun z=>f z^2*g z)=0:=by
    have E:=Dodd1663 S u (fun z=>(f z-c)^2*(g z-e)) two hp d hc (fun z=>by rw [RF,RG];ring)
    have expand:(fun z=>(f z-c)^2*(g z-e))=(fun z=>f z^2*g z+(-e)*f z^2+(-2*c)*(f z*g z)+(2*c*e)*f z+(c^2)*g z+(-c^2*e)):=by funext z;ring
    rw [expand] at E
    simp_rw [Dadd1663,Dmul1663,Dconst1663,D1,D2,D3,D4,mul_zero,add_zero] at E
    exact E
  have A:=Cub x a RX Dx Dxx
  have B:=Cub y b RY Dy Dyy
  have C:=Mix x y a b RX RY Dx Dy Dxx Dxy
  have YX:Dmoment1663 S (fun z=>y z*x z)=0:=by simp_rw [mul_comm (y _)];exact Dxy
  have D:=Mix y x b a RY RX Dy Dx Dyy YX
  rw [im] at A B C D
  simp_rw [negx,negy,qx,qy] at A B C D
  simp_rw [show ∀ z:ZMod p,(-z)^3= -(z^3) by intro z;ring] at A B
  have a1:(∑z∈S,-(x z)^3)-(∑z∈S,-(y z)^3)=0:=by simpa using A
  have a2:(∑z∈S,-(y z)^3)-(∑z∈S,(x z)^3)=0:=by simpa using B
  have c1:(∑z∈S,-(x z^2*y z))-(∑z∈S,y z^2*x z)=0:=by simpa [neg_mul, mul_neg] using C
  have c2:(∑z∈S,-(y z^2*x z))-(∑z∈S,-(x z^2*y z))=0:=by simpa [neg_mul,mul_neg] using D
  simp_rw [sum_neg_distrib] at a1 a2 c1 c2
  have f1:2*(∑z∈S,x z^3)=0:=by linear_combination -a1-a2
  have f2:2*(∑z∈S,y z^3)=0:=by linear_combination a1-a2
  have f3:2*(∑z∈S,x z^2*y z)=0:=by linear_combination c2-c1
  have f4:2*(∑z∈S,y z^2*x z)=0:=by linear_combination -c1-c2
  exact ⟨(mul_eq_zero.mp f1).resolve_left two,(mul_eq_zero.mp f2).resolve_left two,
    (mul_eq_zero.mp f3).resolve_left two,by simpa [mul_comm] using (mul_eq_zero.mp f4).resolve_left two⟩
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem physical_first_int (S:Finset Cell)(u:Cell)
    (d:Disjoint (shift S u) (shift (S.image turn) (-u)))
    (hc:∀z∈shift S u∪shift (S.image turn) (-u),-z∈shift S u∪shift (S.image turn) (-u)):
    ∀q,∑z∈S,axis q z=0:=by
  have d':Disjoint (S.image (fun z=>z+u)) ((S.image turn).image (fun z=>z-u)):=by simpa [shift,sub_eq_add_neg] using d
  have hc':∀z∈S.image (fun z=>z+u)∪(S.image turn).image (fun z=>z-u),-z∈S.image (fun z=>z+u)∪(S.image turn).image (fun z=>z-u):=by simpa [shift,sub_eq_add_neg] using hc
  obtain ⟨X,Y⟩:=pair_center_zero S u d' hc'
  intro q;cases q <;> simpa [axis]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem sum_radial_fourth {α:Type*}(p:ℕ)(S:Finset α)(card:S.card=p)
    (x y:α→ZMod p)(M a b:ZMod p)
    (cx:(∑z∈S,x z)=0)(cy:(∑z∈S,y z)=0)
    (xx:(∑z∈S,x z^2)=M)(yy:(∑z∈S,y z^2)=M)(xy:(∑z∈S,x z*y z)=0)
    (xxx:(∑z∈S,x z^3)=0)(yyy:(∑z∈S,y z^3)=0)
    (xxy:(∑z∈S,x z^2*y z)=0)(xyy:(∑z∈S,x z*y z^2)=0):
    (∑z∈S,((x z+a)^2+(y z+b)^2)^2)=
      (∑z∈S,(x z^2+y z^2)^2)+8*M*(a^2+b^2):=by
  have E(z:α):((x z+a)^2+(y z+b)^2)^2=
    (x z^2+y z^2)^2+
    (4*a)*x z^3+(4*a)*(x z*y z^2)+(4*b)*(x z^2*y z)+(4*b)*y z^3+
    (6*a^2+2*b^2)*x z^2+(2*a^2+6*b^2)*y z^2+(8*a*b)*(x z*y z)+
    (4*a*(a^2+b^2))*x z+(4*b*(a^2+b^2))*y z+(a^2+b^2)^2:=by ring
  simp_rw [E,sum_add_distrib,←mul_sum,cx,cy,xx,yy,xy,xxx,yyy,xxy,xyy,mul_zero,add_zero,
    sum_const,nsmul_eq_mul,card,ZMod.natCast_self,zero_mul,add_zero]
  ring

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem telescoping_int_field {K:Type*}[Field K](f:ℕ→K)(n:ℕ):
    (∑j∈range n,(f (j+1)-f j))=f n-f 0:=by
  induction n with
  |zero=>simp
  |succ n ih=>rw [sum_range_succ,ih];ring

/- The sum of squares of a full prime residue system is zero for p>3,
also after an arbitrary shift. This is obtained by telescoping cubes,
not assuming an identity about the integer quotient. -/
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem shifted_range_square_zero (p:ℕ)(hp:p.Prime)(p3:3<p)(h:ZMod p):
    ∑j∈range p,((j:ZMod p)-h)^2=0:=by
  letI:Fact p.Prime:=⟨hp⟩
  have two:(2:ZMod p)≠0:=by
    intro N;have E:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp N;have L:=Nat.le_of_dvd (by decide:0<2) E;omega
  have three:(3:ZMod p)≠0:=by
    intro N;have E:p∣3:=(ZMod.natCast_eq_zero_iff 3 p).mp N;have L:=Nat.le_of_dvd (by decide:0<3) E;omega
  let f(k:ℕ):ZMod p:=(k:ZMod p)-h
  have E2:=telescoping_int_field (fun j=>f j^2) p
  have E3:=telescoping_int_field (fun j=>f j^3) p
  have P:f p=f 0:=by simp [f]
  rw [P,sub_self] at E2 E3
  have A(j:ℕ):f (j+1) = f j+1:=by simp [f];ring
  have A2(j:ℕ):f (j+1)^2-f j^2=2*f j+1:=by rw [A];ring
  have A3(j:ℕ):f (j+1)^3-f j^3=3*f j^2+3*f j+1:=by rw [A];ring
  simp_rw [A2,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_range,ZMod.natCast_self,zero_mul,add_zero] at E2
  have L:(∑j∈range p,f j)=0:=(mul_eq_zero.mp E2).resolve_left two
  simp_rw [A3,sum_add_distrib,←mul_sum,L,mul_zero,add_zero,sum_const,nsmul_eq_mul,card_range,ZMod.natCast_self,zero_mul,add_zero] at E3
  exact (mul_eq_zero.mp E3).resolve_left three
def radZ (p:ℕ)(z:Cell):ZMod p:=(rad z:ℤ)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem radZ_eq (p:ℕ)(z:Cell):radZ p z=X (p:=p) z^2+Y (p:=p) z^2:=by
  simp [radZ,rad,X,Y]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem board_radial_fourth_zero (p h:ℕ)(hp:p.Prime)(p3:3<p):
    ∑z∈board p,radZ p (centered h z)^2=0:=by
  let x(z:Cell):ZMod p:=X (centered h z)
  let y(z:Cell):ZMod p:=Y (centered h z)
  have Cross:(∑z∈board p,x z^2*y z^2)=0:=by
    have Q:=shifted_range_square_zero p hp p3 (h:ZMod p)
    unfold board
    rw [sum_image (by intro a _ b _ E; exact Prod.ext (Int.natCast_inj.mp (congrArg Prod.fst E)) (Int.natCast_inj.mp (congrArg Prod.snd E))),product_eq_sprod,sum_product]
    simp [x,y,centered,X,Y,←mul_sum,Q]
  have E(z:Cell):radZ p (centered h z)^2=x z^4+2*(x z^2*y z^2)+y z^4:=by rw [radZ_eq];unfold x y;ring
  have XX:(∑z∈board p,x z^4)=0:=centered_board_mom p h false 4
  have YY:(∑z∈board p,y z^4)=0:=centered_board_mom p h true 4
  simp_rw [E,sum_add_distrib,←mul_sum,XX,YY,Cross,mul_zero,add_zero]

/- Every tile, in any of the eight orientations, has the same radial
fourth source term and the same isotropic coefficient of its center. -/
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem tile_radial_fourth (p h:ℕ)(S:Finset Cell)(card:S.card=p)
    (M:ZMod p)(m:Flags)(v:Cell)
    (cx:(∑z∈S,X (p:=p) z)=0)(cy:(∑z∈S,Y (p:=p) z)=0)
    (xx:(∑z∈S,X (p:=p) z^2)=M)(yy:(∑z∈S,Y (p:=p) z^2)=M)
    (xy:(∑z∈S,X (p:=p) z*Y z)=0)
    (xxx:(∑z∈S,X (p:=p) z^3)=0)(yyy:(∑z∈S,Y (p:=p) z^3)=0)
    (xxy:(∑z∈S,X (p:=p) z^2*Y z)=0)(xyy:(∑z∈S,X (p:=p) z*Y z^2)=0):
    (∑z∈copies S m.1 m.2.1 m.2.2 v,radZ p (centered h z)^2)=
      (∑z∈S,radZ p z^2)+8*M*radZ p (centered h v):=by
  let x(z:Cell):ZMod p:=X (mv m.1 m.2.1 m.2.2 z)
  let y(z:Cell):ZMod p:=Y (mv m.1 m.2.1 m.2.2 z)
  let a:ZMod p:=X (centered h v)
  let b:ZMod p:=Y (centered h v)
  have yx:(∑z∈S,Y (p:=p) z*X z)=0:=by simpa [mul_comm] using xy
  have yyx:(∑z∈S,Y (p:=p) z^2*X z)=0:=by simpa [mul_comm] using xyy
  have yxx:(∑z∈S,Y (p:=p) z*X z^2)=0:=by simpa [mul_comm] using xxy
  have negCube (z:ZMod p):(-z)^3= -(z^3):=by ring
  simp only [X,Y] at cx cy xx yy xy xxx yyy xxy xyy yx yyx yxx
  obtain ⟨s,e,f⟩:=m
  have cx':(∑z∈S,x z)=0:=by cases s <;> cases e <;> cases f <;> simp [x,mv,X,Y,cx,cy,sum_neg_distrib]
  have cy':(∑z∈S,y z)=0:=by cases s <;> cases e <;> cases f <;> simp [y,mv,X,Y,cx,cy,sum_neg_distrib]
  have xx':(∑z∈S,x z^2)=M:=by cases s <;> cases e <;> cases f <;> simp [x,mv,X,Y,xx,yy]
  have yy':(∑z∈S,y z^2)=M:=by cases s <;> cases e <;> cases f <;> simp [y,mv,X,Y,xx,yy]
  have xy':(∑z∈S,x z*y z)=0:=by
    cases s <;> cases e <;> cases f <;> simp [x,y,mv,X,Y,xy,yx,neg_mul,mul_neg,sum_neg_distrib]
  have xxx':(∑z∈S,x z^3)=0:=by
    cases s <;> cases e <;> cases f <;> simp [x,mv,X,Y,xxx,yyy,negCube,sum_neg_distrib]
  have yyy':(∑z∈S,y z^3)=0:=by
    cases s <;> cases e <;> cases f <;> simp [y,mv,X,Y,xxx,yyy,negCube,sum_neg_distrib]
  have xxy':(∑z∈S,x z^2*y z)=0:=by
    cases s <;> cases e <;> cases f <;> simp [x,y,mv,X,Y,xxy,yyx,neg_mul,mul_neg,sum_neg_distrib]
  have xyy':(∑z∈S,x z*y z^2)=0:=by
    cases s <;> cases e <;> cases f <;> simp [x,y,mv,X,Y,xyy,yxx,neg_mul,mul_neg,sum_neg_distrib]
  have R(z:Cell):x z^2+y z^2=radZ p z:=by
    rw [radZ_eq]
    cases s <;> cases e <;> cases f <;> simp [x,y,mv,X,Y,add_comm]
  have H:=sum_radial_fourth p S card x y M a b cx' cy' xx' yy' xy' xxx' yyy' xxy' xyy'
  simp_rw [R] at H
  have E(z:Cell):radZ p (centered h (mv s e f z+v))=(x z+a)^2+(y z+b)^2:=by
    have C:centered h (mv s e f z+v)=mv s e f z+centered h v:=by unfold centered;abel
    rw [C,radZ_eq];simp [x,y,a,b,X,Y,Int.cast_add]
  unfold copies
  rw [sum_image (fun _ _ _ _ H=>mv_add_injective _ _ _ _ H)]
  simp_rw [E]
  rw [H,radZ_eq]

/- Global exact radial second budget implies, modulo p>3,
source radial moment and center radial moment add to zero. -/
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem modular_radial_budget (p h:ℕ)(hp:p.Prime)(p3:3<p)(S:Finset Cell)(card:S.card=p)
    (cx:(∑z∈S,z.1)=0)(cy:(∑z∈S,z.2)=0)(m:Fin p→Flags)(v:Fin p→Cell)(H:tiling S m v):
    (∑z∈S,radZ p z)+(∑i:Fin p,radZ p (centered h (v i)))=0:=by
  have B:=whole_radial_budget p hp.pos (h:ℤ) S card cx cy (fun i=>(m i).1) (fun i=>(m i).2.1) (fun i=>(m i).2.2) v H.1 H.2.1 H.2.2
  have X:=congrArg (fun z:ℤ=>(z:ZMod p)) B
  push_cast at X
  have Q:=shifted_range_square_zero p hp p3 (h:ZMod p)
  rw [Q,mul_zero] at X
  exact X

/- Major consequence: a physical prime-square tiling cannot have a
nonzero common axial quadratic moment modulo p. This holds for every
orientation mixture with both swap and negation-parity populations,
not just uniform determinant parity or a square source rectangle. -/
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem physical_quadratic_all_zero
    (p h:ℕ)(hp:p.Prime)(p3:3<p)(S:Finset Cell)(card:S.card=p)(u:Cell)
    (d:Disjoint (shift S u) (shift (S.image turn) (-u)))
    (hc:∀z∈shift S u∪shift (S.image turn) (-u),-z∈shift S u∪shift (S.image turn) (-u))
    (m:Fin p→Flags)(v:Fin p→Cell)(H:tiling S m v)
    (mixs:∃i j,(m i).1=false∧(m j).1=true)
    (mixn:∃i j,((m i).2.1.xor (m i).2.2)=false∧((m j).2.1.xor (m j).2.2)=true):
    (∑z∈S,X (p:=p) z^2)=0∧(∑z∈S,Y (p:=p) z^2)=0∧(∑z∈S,X (p:=p) z*Y z)=0:=by
  letI:Fact p.Prime:=⟨hp⟩
  have first:=physical_first_int S u d hc
  have cx:(∑z∈S,X (p:=p) z)=0:=by
    have E:(∑z∈S,z.1)=0:=first false
    unfold X;rw [←Int.cast_sum,E,Int.cast_zero]
  have cy:(∑z∈S,Y (p:=p) z)=0:=by
    have E:(∑z∈S,z.2)=0:=first true
    unfold Y;rw [←Int.cast_sum,E,Int.cast_zero]
  have Q:=whole_tiling_moments p hp (by omega) S card cx cy (fun i=>(m i).1) (fun i=>(m i).2.1) (fun i=>(m i).2.2) v H.1 H.2.1 H.2.2 mixs mixn
  have Cub:=physical_cubic_vanish1663 p hp (by omega) S u d hc Q.1 Q.2
  let M:ZMod p:=∑z∈S,X z^2
  have yy:(∑z∈S,Y (p:=p) z^2)=M:=by
    have E: (∑z∈S,X (p:=p) z^2)-(∑z∈S,Y (p:=p) z^2)=0:=by simpa [qdiff,sum_sub_distrib] using Q.1
    exact (sub_eq_zero.mp E).symm
  have X:=partition_sum (fun i=>copies S (m i).1 (m i).2.1 (m i).2.2 (v i)) H.1 H.2.1 H.2.2 (fun z=>radZ p (centered h z)^2)
  simp_rw [board_radial_fourth_zero p h hp p3,
    tile_radial_fourth p h S card M _ _ cx cy rfl yy Q.2 Cub.1 Cub.2.1 Cub.2.2.1 Cub.2.2.2,
    sum_add_distrib, sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,ZMod.natCast_self,zero_mul,zero_add,←mul_sum] at X
  have B:=modular_radial_budget p h hp p3 S card (first false) (first true) m v H
  have Src:(∑z∈S,radZ p z)=2*M:=by simp_rw [radZ_eq,sum_add_distrib,yy];change M+M=2*M;ring
  rw [Src] at B
  have C:(∑i:Fin p,radZ p (centered h (v i)))= -2*M:=by linear_combination B
  rw [C] at X
  have two:(2:ZMod p)≠0:=by
    intro N;have E:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp N;have L:=Nat.le_of_dvd (by decide:0<2) E;omega
  have Z:(2:ZMod p)^4*M^2=0:=by linear_combination X
  have M0:M=0:=by
    have P: M^2=0:=(mul_eq_zero.mp Z).resolve_left (pow_ne_zero _ two)
    by_contra N;exact pow_ne_zero 2 N P
  exact ⟨M0,yy.trans M0,Q.2⟩
def compose (h g:Flags):Flags:=
  (h.1.xor g.1,h.2.1.xor (if h.1 then g.2.2 else g.2.1),
   h.2.2.xor (if h.1 then g.2.1 else g.2.2))

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem move_compose (f g:Flags)(z:Cell):
    mv (compose f g).1 (compose f g).2.1 (compose f g).2.2 z=
      mv f.1 f.2.1 f.2.2 (mv g.1 g.2.1 g.2.2 z):=by
  rcases f with ⟨a,b,c⟩
  rcases g with ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp [compose,mv]

def inverseFlag (f:Flags):Flags:=if f.1 then (true,f.2.2,f.2.1) else f

def D4 (p:ℕ)(z:Cell):ZMod p:=X z^4-Y z^4
def E4 (p:ℕ)(z:Cell):ZMod p:=X z^3*Y z+X z*Y z^3

def LowerZero (p:ℕ)(S:Finset Cell):Prop:=
  (∑z∈S,X (p:=p) z)=0∧(∑z∈S,Y (p:=p) z)=0∧
  (∑z∈S,X (p:=p) z^2)=0∧(∑z∈S,Y (p:=p) z^2)=0∧(∑z∈S,X (p:=p) z*Y z)=0∧
  (∑z∈S,X (p:=p) z^3)=0∧(∑z∈S,Y (p:=p) z^3)=0∧
  (∑z∈S,X (p:=p) z^2*Y z)=0∧(∑z∈S,X (p:=p) z*Y z^2)=0

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem physical_lower_zero (p h:ℕ)(hp:p.Prime)(p3:3<p)(S:Finset Cell)(card:S.card=p)(u:Cell)
    (d:Disjoint (shift S u) (shift (S.image turn) (-u)))
    (hc:∀z∈shift S u∪shift (S.image turn) (-u),-z∈shift S u∪shift (S.image turn) (-u))
    (m:Fin p→Flags)(v:Fin p→Cell)(H:tiling S m v)
    (mixs:∃i j,(m i).1=false∧(m j).1=true)
    (mixn:∃i j,((m i).2.1.xor (m i).2.2)=false∧((m j).2.1.xor (m j).2.2)=true):
    LowerZero p S:=by
  have Q:=physical_quadratic_all_zero p h hp p3 S card u d hc m v H mixs mixn
  have first:=physical_first_int S u d hc
  have X1:(∑z∈S,X (p:=p) z)=0:=by
    have E:(∑z∈S,z.1)=0:=first false
    unfold X;rw [←Int.cast_sum,E,Int.cast_zero]
  have Y1:(∑z∈S,Y (p:=p) z)=0:=by
    have E:(∑z∈S,z.2)=0:=first true
    unfold Y;rw [←Int.cast_sum,E,Int.cast_zero]
  have Dif:(∑z∈S,qdiff (p:=p) z)=0:=by simp [qdiff,sum_sub_distrib,Q.1,Q.2.1]
  have Cub:=physical_cubic_vanish1663 p hp (by omega) S u d hc Dif Q.2.2
  exact ⟨X1,Y1,Q.1,Q.2.1,Q.2.2,Cub.1,Cub.2.1,Cub.2.2.1,Cub.2.2.2⟩

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem D4_translate (p:ℕ)(S:Finset Cell)(card:S.card=p)(Z:LowerZero p S)(v:Cell):
    ∑z∈S,D4 p (z+v)=∑z∈S,D4 p z:=by
  let x(z:Cell):ZMod p:=X z
  let y(z:Cell):ZMod p:=Y z
  let a:ZMod p:=X v
  let b:ZMod p:=Y v
  obtain ⟨X1,Y1,X2,Y2,XY,X3,Y3,X2Y,XY2⟩:=Z
  have H(z:Cell):D4 p (z+v)=D4 p z+(4*a)*x z^3+(-4*b)*y z^3+
        (6*a^2)*x z^2+(-6*b^2)*y z^2+(4*a^3)*x z+(-4*b^3)*y z+(a^4-b^4):=by
    simp [D4,x,y,a,b,X,Y,Int.cast_add];ring
  simp_rw [H,sum_add_distrib,←mul_sum,x,y,X1,Y1,X2,Y2,X3,Y3,mul_zero,add_zero,sum_const,nsmul_eq_mul,card,
    ZMod.natCast_self,zero_mul,add_zero]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem E4_translate (p:ℕ)(S:Finset Cell)(card:S.card=p)(Z:LowerZero p S)(v:Cell):
    ∑z∈S,E4 p (z+v)=∑z∈S,E4 p z:=by
  let x(z:Cell):ZMod p:=X z
  let y(z:Cell):ZMod p:=Y z
  let a:ZMod p:=X v
  let b:ZMod p:=Y v
  obtain ⟨X1,Y1,X2,Y2,XY,X3,Y3,X2Y,XY2⟩:=Z
  have H(z:Cell):E4 p (z+v)=E4 p z+b*x z^3+a*y z^3+(3*a)*(x z^2*y z)+(3*b)*(x z*y z^2)+
        (3*a*b)*x z^2+(3*a*b)*y z^2+(3*a^2+3*b^2)*(x z*y z)+
        (3*a^2*b+b^3)*x z+(a^3+3*a*b^2)*y z+(a^3*b+a*b^3):=by
    simp [E4,x,y,a,b,X,Y,Int.cast_add];ring
  simp only [H,sum_add_distrib,←mul_sum,x,y,X1,Y1,X2,Y2,XY,X3,Y3,X2Y,XY2,mul_zero,add_zero,sum_const,nsmul_eq_mul,card,
    ZMod.natCast_self,zero_mul,add_zero]
  <;> ring

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem D4_move (p:ℕ)(m:Flags)(z:Cell):D4 p (mv m.1 m.2.1 m.2.2 z)=
    sign (R:=ZMod p) m.1*D4 p z:=by
  rcases m with ⟨s,a,b⟩
  cases s <;> cases a <;> cases b <;> simp [D4,sign,mv,X,Y] <;> ring

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem E4_move (p:ℕ)(m:Flags)(z:Cell):E4 p (mv m.1 m.2.1 m.2.2 z)=
    sign (R:=ZMod p) (m.2.1.xor m.2.2)*E4 p z:=by
  rcases m with ⟨s,a,b⟩
  cases s <;> cases a <;> cases b <;> simp [E4,sign,mv,X,Y] <;> ring

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem inverseFlag_right (f:Flags):compose f (inverseFlag f)=(false,false,false):=by
  rcases f with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> decide

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem mv_add_center (m:Flags)(z w:Cell):mv m.1 m.2.1 m.2.2 (z+w)=mv m.1 m.2.1 m.2.2 z+mv m.1 m.2.1 m.2.2 w:=by
  rcases m with ⟨s,a,b⟩
  cases s <;> cases a <;> cases b <;> apply Prod.ext <;> simp [mv] <;> ring

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem centered_move_equal (h:ℕ)(m:Flags)(v z:Cell):
    centered h (mv m.1 m.2.1 m.2.2 z+v)=
      mv m.1 m.2.1 m.2.2 (z+mv (inverseFlag m).1 (inverseFlag m).2.1 (inverseFlag m).2.2 (centered h v)):=by
  rw [mv_add_center]
  have I:=move_compose m (inverseFlag m) (centered h v)
  rw [inverseFlag_right] at I
  have Q:mv m.1 m.2.1 m.2.2 (mv (inverseFlag m).1 (inverseFlag m).2.1 (inverseFlag m).2.2 (centered h v))=centered h v:=I.symm
  rw [Q]
  unfold centered;abel

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem tile_D4 (p h:ℕ)(S:Finset Cell)(card:S.card=p)(Z:LowerZero p S)(m:Flags)(v:Cell):
    ∑z∈copies S m.1 m.2.1 m.2.2 v,D4 p (centered h z)=sign (R:=ZMod p) m.1*∑z∈S,D4 p z:=by
  unfold copies
  rw [sum_image (fun _ _ _ _ H=>mv_add_injective _ _ _ _ H)]
  simp_rw [centered_move_equal,D4_move,←mul_sum,D4_translate p S card Z]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem tile_E4 (p h:ℕ)(S:Finset Cell)(card:S.card=p)(Z:LowerZero p S)(m:Flags)(v:Cell):
    ∑z∈copies S m.1 m.2.1 m.2.2 v,E4 p (centered h z)=sign (R:=ZMod p) (m.2.1.xor m.2.2)*∑z∈S,E4 p z:=by
  unfold copies
  rw [sum_image (fun _ _ _ _ H=>mv_add_injective _ _ _ _ H)]
  simp_rw [centered_move_equal,E4_move,←mul_sum,E4_translate p S card Z]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem shifted_range_first_zero (p:ℕ)(hp:p.Prime)(p2:2<p)(h:ZMod p):
    ∑j∈range p,((j:ZMod p)-h)=0:=by
  letI:Fact p.Prime:=⟨hp⟩
  have two:(2:ZMod p)≠0:=by
    intro N;have E:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp N;have L:=Nat.le_of_dvd (by decide:0<2) E;omega
  let f(k:ℕ):ZMod p:=(k:ZMod p)-h
  have E2:=telescoping_int_field (fun j=>f j^2) p
  have P:f p=f 0:=by simp [f]
  rw [P,sub_self] at E2
  have A(j:ℕ):f (j+1) = f j+1:=by simp [f];ring
  have A2(j:ℕ):f (j+1)^2-f j^2=2*f j+1:=by rw [A];ring
  simp_rw [A2,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_range,ZMod.natCast_self,zero_mul,add_zero] at E2
  exact (mul_eq_zero.mp E2).resolve_left two

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem board_D4 (p h:ℕ):∑z∈board p,D4 p (centered h z)=0:=by
  simp [D4,sum_sub_distrib,show (∑z∈board p,X (p:=p) (centered h z)^4)=0 from centered_board_mom p h false 4,
    show (∑z∈board p,Y (p:=p) (centered h z)^4)=0 from centered_board_mom p h true 4]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem board_E4 (p h:ℕ)(hp:p.Prime)(p2:2<p):∑z∈board p,E4 p (centered h z)=0:=by
  have Q:=shifted_range_first_zero p hp p2 (h:ZMod p)
  unfold board
  rw [sum_image (by intro a _ b _ E; exact Prod.ext (Int.natCast_inj.mp (congrArg Prod.fst E)) (Int.natCast_inj.mp (congrArg Prod.snd E))),product_eq_sprod,sum_product]
  simp [E4,centered,X,Y,sum_add_distrib,←mul_sum,Q,zero_mul,mul_zero]
  rw [←sum_mul,Q,zero_mul]

/- Fourth tensor is invariant under quarterturn for all physical
tilings in the full mixed swap+neg parity branch: both anti-quarterturn
fourth coordinates vanish, with no offset/rectangle restrictions. -/
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem physical_fourth_invariant
    (p h:ℕ)(hp:p.Prime)(p3:3<p)(S:Finset Cell)(card:S.card=p)(u:Cell)
    (d:Disjoint (shift S u) (shift (S.image turn) (-u)))
    (hc:∀z∈shift S u∪shift (S.image turn) (-u),-z∈shift S u∪shift (S.image turn) (-u))
    (m:Fin p→Flags)(v:Fin p→Cell)(H:tiling S m v)
    (mixs:∃i j,(m i).1=false∧(m j).1=true)
    (mixn:∃i j,((m i).2.1.xor (m i).2.2)=false∧((m j).2.1.xor (m j).2.2)=true):
    LowerZero p S∧(∑z∈S,D4 p z)=0∧(∑z∈S,E4 p z)=0:=by
  letI:Fact p.Prime:=⟨hp⟩
  have Z:=physical_lower_zero p h hp p3 S card u d hc m v H mixs mixn
  have A:=partition_sum (fun i=>copies S (m i).1 (m i).2.1 (m i).2.2 (v i)) H.1 H.2.1 H.2.2 (fun z=>D4 p (centered h z))
  have B:=partition_sum (fun i=>copies S (m i).1 (m i).2.1 (m i).2.2 (v i)) H.1 H.2.1 H.2.2 (fun z=>E4 p (centered h z))
  simp_rw [board_D4 p h,tile_D4 p h S card Z,←sum_mul] at A
  simp_rw [board_E4 p h hp (by omega),tile_E4 p h S card Z,←sum_mul] at B
  exact ⟨Z,(mul_eq_zero.mp A.symm).resolve_left (signs_nonzero hp (by omega) _ mixs),
     (mul_eq_zero.mp B.symm).resolve_left (signs_nonzero hp (by omega) _ mixn)⟩
def mon {p:ℕ}(S:Finset Cell)(a b:ℕ):ZMod p:=∑z∈S,X z^a*Y z^b

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem Dmon {p:ℕ}(S:Finset Cell)(a b:ℕ):
    Dmoment1663 S (fun z=>X (p:=p) z^a*Y z^b)=
     (-1:ZMod p)^(a+b)*mon S a b-(-1:ZMod p)^a*mon S b a:=by
  unfold Dmoment1663 minus mon
  rw [sum_image (fun _ _ _ _ E=>neg_injective E),sum_image (fun _ _ _ _ E=>turn_inj_new E)]
  have F(z:Cell):X (p:=p) (-z)^a*Y (-z)^b=(-1:ZMod p)^(a+b)*(X z^a*Y z^b):=by
    have NX : X (p:=p) (-z)= -X z:=by simp [X]
    have NY : Y (p:=p) (-z)= -Y z:=by simp [Y]
    rw [NX,NY,neg_pow (X (p:=p) z),neg_pow (Y (p:=p) z),pow_add]
    ring
  have G(z:Cell):X (p:=p) (turn z)^a*Y (turn z)^b=(-1:ZMod p)^a*(X z^b*Y z^a):=by
    have TX:X (p:=p) (turn z)= -Y z:=by simp [X,Y,turn]
    have TY:Y (p:=p) (turn z)=X z:=by simp [X,Y,turn]
    rw [TX,TY,neg_pow (Y (p:=p) z)]
    ring
  simp_rw [F,G,←mul_sum]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem lower_Dmon_zero (p:ℕ)(S:Finset Cell)(Z:LowerZero p S)
    (D:(∑z∈S,D4 p z)=0)(E:(∑z∈S,E4 p z)=0):
    ∀ a b:ℕ,a+b≤4→Dmoment1663 S (fun z=>X (p:=p) z^a*Y z^b)=0:=by
  obtain ⟨X1,Y1,X2,Y2,XY,X3,Y3,X2Y,XY2⟩:=Z
  have D':(∑z∈S,X (p:=p) z^4)-(∑z∈S,Y (p:=p) z^4)=0:=by simpa [D4,sum_sub_distrib] using D
  have E':(∑z∈S,X (p:=p) z^3*Y z)+(∑z∈S,X (p:=p) z*Y z^3)=0:=by simpa [E4,sum_add_distrib] using E
  intro a b ab
  rw [Dmon]
  have A:a≤4:=by omega
  have B:b≤4:=by omega
  interval_cases a <;> interval_cases b <;> try omega
  all_goals norm_num [mon,X1,Y1,X2,Y2,XY,X3,Y3,X2Y,XY2]
  all_goals first | exact D' | exact E' | linear_combination D' | linear_combination -D' | linear_combination E' | linear_combination -E'

/- The signed fifth moment with four factors in one coordinate and one
in the other loses all translation terms when lower signed moments
are zero. -/
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem D41_zero {p:ℕ}(S:Finset Cell)(u:Cell)(hp:p.Prime)(two:(2:ZMod p)≠0)
    (d:Disjoint (shift S u) (shift (S.image turn) (-u)))
    (hc:∀z∈shift S u∪shift (S.image turn) (-u),-z∈shift S u∪shift (S.image turn) (-u))
    (x y:Cell→ZMod p)(a b:ZMod p)
    (RX:∀z,x (ref u z)-a= -(x z-a))(RY:∀z,y (ref u z)-b= -(y z-b))
    (Z:∀i j:ℕ,i+j≤4→Dmoment1663 S (fun z=>x z^i*y z^j)=0):
    Dmoment1663 S (fun z=>x z^4*y z)=0:=by
  have P:=Dodd1663 S u (fun z=>(x z-a)^4*(y z-b)) two hp d hc (fun z=>by rw [RX,RY];ring)
  have ex:(fun z=>(x z-a)^4*(y z-b))=(fun z=>x z^4*y z+(-b)*x z^4+(-4*a)*(x z^3*y z)+(4*a*b)*x z^3+
      (6*a^2)*(x z^2*y z)+(-6*a^2*b)*x z^2+(-4*a^3)*(x z*y z)+(4*a^3*b)*x z+
      a^4*y z-a^4*b):=by funext z;ring
  rw [ex] at P
  have Z40:Dmoment1663 S (fun z=>x z^4)=0:=by simpa using Z 4 0 (by decide)
  have Z30:Dmoment1663 S (fun z=>x z^3)=0:=by simpa using Z 3 0 (by decide)
  have Z20:Dmoment1663 S (fun z=>x z^2)=0:=by simpa using Z 2 0 (by decide)
  have Z10:Dmoment1663 S x=0:=by simpa using Z 1 0 (by decide)
  have Z01:Dmoment1663 S y=0:=by simpa using Z 0 1 (by decide)
  have Z31:=Z 3 1 (by decide);have Z21:=Z 2 1 (by decide);have Z11:=Z 1 1 (by decide)
  simp only [pow_one] at Z31 Z21 Z11
  rw [show (fun z=>x z^4*y z+(-b)*x z^4+(-4*a)*(x z^3*y z)+(4*a*b)*x z^3+
      (6*a^2)*(x z^2*y z)+(-6*a^2*b)*x z^2+(-4*a^3)*(x z*y z)+(4*a^3*b)*x z+
      a^4*y z-a^4*b)=(fun z=>x z^4*y z+(-b)*x z^4+(-4*a)*(x z^3*y z)+(4*a*b)*x z^3+
      (6*a^2)*(x z^2*y z)+(-6*a^2*b)*x z^2+(-4*a^3)*(x z*y z)+(4*a^3*b)*x z+
      a^4*y z+(-a^4*b)) by funext z;ring] at P
  simpa only [Dadd1663,Dmul1663,Dconst1663,Z40,Z30,Z20,Z10,Z01,Z31,Z21,Z11,mul_zero,add_zero] using P

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem D32_zero {p:ℕ}(S:Finset Cell)(u:Cell)(hp:p.Prime)(two:(2:ZMod p)≠0)
    (d:Disjoint (shift S u) (shift (S.image turn) (-u)))
    (hc:∀z∈shift S u∪shift (S.image turn) (-u),-z∈shift S u∪shift (S.image turn) (-u))
    (x y:Cell→ZMod p)(a b:ZMod p)
    (RX:∀z,x (ref u z)-a= -(x z-a))(RY:∀z,y (ref u z)-b= -(y z-b))
    (Z:∀i j:ℕ,i+j≤4→Dmoment1663 S (fun z=>x z^i*y z^j)=0):
    Dmoment1663 S (fun z=>x z^3*y z^2)=0:=by
  have P:=Dodd1663 S u (fun z=>(x z-a)^3*(y z-b)^2) two hp d hc (fun z=>by rw [RX,RY];ring)
  have ex:(fun z=>(x z-a)^3*(y z-b)^2)=(fun z=>x z^3*y z^2+(-2*b)*(x z^3*y z)+b^2*x z^3+
      (-3*a)*(x z^2*y z^2)+(6*a*b)*(x z^2*y z)+(-3*a*b^2)*x z^2+
      (3*a^2)*(x z*y z^2)+(-6*a^2*b)*(x z*y z)+(3*a^2*b^2)*x z+
      (-a^3)*y z^2+(2*a^3*b)*y z+(-a^3*b^2)):=by funext z;ring
  rw [ex] at P
  have Z30:Dmoment1663 S (fun z=>x z^3)=0:=by simpa using Z 3 0 (by decide)
  have Z20:Dmoment1663 S (fun z=>x z^2)=0:=by simpa using Z 2 0 (by decide)
  have Z10:Dmoment1663 S x=0:=by simpa using Z 1 0 (by decide)
  have Z02:Dmoment1663 S (fun z=>y z^2)=0:=by simpa using Z 0 2 (by decide)
  have Z01:Dmoment1663 S y=0:=by simpa using Z 0 1 (by decide)
  have Z31:=Z 3 1 (by decide);have Z22:=Z 2 2 (by decide);have Z21:=Z 2 1 (by decide)
  have Z12:=Z 1 2 (by decide);have Z11:=Z 1 1 (by decide)
  simp only [pow_one] at Z31 Z21 Z12 Z11
  simpa only [Dadd1663,Dmul1663,Dconst1663,Z30,Z20,Z10,Z02,Z01,Z31,Z22,Z21,Z12,Z11,mul_zero,add_zero] using P

/- All four mixed fifth source moments vanish, not just axial ones,
after global fourth anti-quarterturn moments vanish. -/
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem physical_mixed_fifth_Dzero
    (p:ℕ)(hp:p.Prime)(p2:2<p)(S:Finset Cell)(u:Cell)
    (d:Disjoint (shift S u) (shift (S.image turn) (-u)))
    (hc:∀z∈shift S u∪shift (S.image turn) (-u),-z∈shift S u∪shift (S.image turn) (-u))
    (Z:LowerZero p S)(D:(∑z∈S,D4 p z)=0)(E:(∑z∈S,E4 p z)=0):
    (Dmoment1663 S (fun z=>X (p:=p) z^4*Y z^1)=0)∧
    (Dmoment1663 S (fun z=>X (p:=p) z^1*Y z^4)=0)∧
    (Dmoment1663 S (fun z=>X (p:=p) z^3*Y z^2)=0)∧
    (Dmoment1663 S (fun z=>X (p:=p) z^2*Y z^3)=0):=by
  letI:Fact p.Prime:=⟨hp⟩
  have two:(2:ZMod p)≠0:=by intro N;have E:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp N;have L:=Nat.le_of_dvd (by decide:0<2) E;omega
  let x:Cell→ZMod p:=X
  let y:Cell→ZMod p:=Y
  let a:=x u
  let b:=y u
  have RX(z:Cell):x (ref u z)-a= -(x z-a):=by simp [x,a,ref,X,Int.cast_sub,Int.cast_mul];ring
  have RY(z:Cell):y (ref u z)-b= -(y z-b):=by simp [y,b,ref,Y,Int.cast_sub,Int.cast_mul];ring
  have C:=lower_Dmon_zero p S Z D E
  have Rev(i j:ℕ)(ij:i+j≤4):Dmoment1663 S (fun z=>y z^i*x z^j)=0:=by
    rw [show (fun z=>y z^i*x z^j)=(fun z=>X (p:=p) z^j*Y z^i) by funext z;dsimp [x,y];ring]
    exact C j i (by omega)
  have A:=D41_zero S u hp two d hc x y a b RX RY C
  have B:=D41_zero S u hp two d hc y x b a RY RX Rev
  have C':=D32_zero S u hp two d hc x y a b RX RY C
  have D':=D32_zero S u hp two d hc y x b a RY RX Rev
  have A1:Dmoment1663 S (fun z=>X (p:=p) z^4*Y z^1)=0:=by simpa only [x,y,pow_one] using A
  have B1:Dmoment1663 S (fun z=>X (p:=p) z^1*Y z^4)=0:=by
    rw [show (fun z=>X (p:=p) z^1*Y z^4)=(fun z=>y z^4*x z) by funext z;dsimp [x,y];ring]
    exact B
  have C1:Dmoment1663 S (fun z=>X (p:=p) z^3*Y z^2)=0:=C'
  have D1:Dmoment1663 S (fun z=>X (p:=p) z^2*Y z^3)=0:=by
    rw [show (fun z=>X (p:=p) z^2*Y z^3)=(fun z=>y z^3*x z^2) by funext z;dsimp [x,y];ring]
    exact D'
  exact ⟨A1,B1,C1,D1⟩
/- All four mixed fifth source moments vanish, not just axial ones,
after global fourth anti-quarterturn moments vanish. -/
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem physical_mixed_fifth_zero
    (p:ℕ)(hp:p.Prime)(p2:2<p)(S:Finset Cell)(u:Cell)
    (d:Disjoint (shift S u) (shift (S.image turn) (-u)))
    (hc:∀z∈shift S u∪shift (S.image turn) (-u),-z∈shift S u∪shift (S.image turn) (-u))
    (Z:LowerZero p S)(D:(∑z∈S,D4 p z)=0)(E:(∑z∈S,E4 p z)=0):
    mon (p:=p) S 4 1=0∧mon (p:=p) S 1 4=0∧mon (p:=p) S 3 2=0∧mon (p:=p) S 2 3=0:=by
  letI:Fact p.Prime:=⟨hp⟩
  have two:(2:ZMod p)≠0:=by intro N;have E:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp N;have L:=Nat.le_of_dvd (by decide:0<2) E;omega
  obtain ⟨A1,B1,C1,D1⟩:=physical_mixed_fifth_Dzero p hp p2 S u d hc Z D E
  rw [Dmon] at A1 B1 C1 D1
  norm_num at A1 B1 C1 D1
  have A2:2*mon (p:=p) S 4 1=0:=by linear_combination -A1+B1
  have B2:2*mon (p:=p) S 1 4=0:=by linear_combination -A1-B1
  have C2:2*mon (p:=p) S 3 2=0:=by linear_combination -C1-D1
  have D2:2*mon (p:=p) S 2 3=0:=by linear_combination C1-D1
  exact ⟨(mul_eq_zero.mp A2).resolve_left two,(mul_eq_zero.mp B2).resolve_left two,
    (mul_eq_zero.mp C2).resolve_left two,(mul_eq_zero.mp D2).resolve_left two⟩
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem Dfifth {p:ℕ}(S:Finset Cell)(u:Cell)(f:Cell→ZMod p)(c:ZMod p)(hp:p.Prime)(two:(2:ZMod p)≠0)
    (d:Disjoint (shift S u) (shift (S.image turn) (-u)))
    (hc:∀z∈shift S u∪shift (S.image turn) (-u),-z∈shift S u∪shift (S.image turn) (-u))
    (refl:∀z,f (ref u z)-c= -(f z-c))
    (D1:Dmoment1663 S f=0)(D2:Dmoment1663 S (fun z=>f z^2)=0)(D3:Dmoment1663 S (fun z=>f z^3)=0):
    Dmoment1663 S (fun z=>f z^5)=5*c*Dmoment1663 S (fun z=>f z^4):=by
  have E:=Dodd1663 S u (fun z=>(f z-c)^5) two hp d hc (fun z=>by rw [refl];ring)
  have expand:(fun z=>(f z-c)^5)=(fun z=>f z^5+(-5*c)*f z^4+(10*c^2)*f z^3+(-10*c^3)*f z^2+(5*c^4)*f z+(-c^5)):=by funext z;ring
  rw [expand] at E
  simp_rw [Dadd1663,Dmul1663,Dconst1663,D1,D2,D3,mul_zero,add_zero] at E
  linear_combination E

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem physical_axial_fifth_zero
    (p:ℕ)(hp:p.Prime)(p2:2<p)(S:Finset Cell)(u:Cell)
    (d:Disjoint (shift S u) (shift (S.image turn) (-u)))
    (hc:∀z∈shift S u∪shift (S.image turn) (-u),-z∈shift S u∪shift (S.image turn) (-u))
    (Z:LowerZero p S)(D:(∑z∈S,D4 p z)=0)(E:(∑z∈S,E4 p z)=0):
    (∑z∈S,X (p:=p) z^5)=0∧(∑z∈S,Y (p:=p) z^5)=0:=by
  letI:Fact p.Prime:=⟨hp⟩
  have two:(2:ZMod p)≠0:=by intro N;have E:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp N;have L:=Nat.le_of_dvd (by decide:0<2) E;omega
  let x:Cell→ZMod p:=X
  let y:Cell→ZMod p:=Y
  let a:=x u
  let b:=y u
  have RX(z:Cell):x (ref u z)-a= -(x z-a):=by simp [x,a,ref,X,Int.cast_sub,Int.cast_mul];ring
  have RY(z:Cell):y (ref u z)-b= -(y z-b):=by simp [y,b,ref,Y,Int.cast_sub,Int.cast_mul];ring
  have C:=lower_Dmon_zero p S Z D E
  have AX(i:ℕ)(I:i≤4):Dmoment1663 S (fun z=>x z^i)=0:=by simpa [x] using C i 0 (by omega)
  have AY(i:ℕ)(I:i≤4):Dmoment1663 S (fun z=>y z^i)=0:=by simpa [y] using C 0 i (by omega)
  have A:=Dfifth S u x a hp two d hc RX (by simpa using AX 1 (by decide)) (AX 2 (by decide)) (AX 3 (by decide))
  have B:=Dfifth S u y b hp two d hc RY (by simpa using AY 1 (by decide)) (AY 2 (by decide)) (AY 3 (by decide))
  rw [AX 4 (by decide),mul_zero] at A
  rw [AY 4 (by decide),mul_zero] at B
  have A':Dmoment1663 S (fun z=>X (p:=p) z^5*Y z^0)=0:=by simpa [x] using A
  have B':Dmoment1663 S (fun z=>X (p:=p) z^0*Y z^5)=0:=by simpa [y] using B
  rw [Dmon] at A' B'
  norm_num [mon] at A' B'
  have A2:2*(∑z∈S,X (p:=p) z^5)=0:=by linear_combination -A'-B'
  have B2:2*(∑z∈S,Y (p:=p) z^5)=0:=by linear_combination A'-B'
  exact ⟨(mul_eq_zero.mp A2).resolve_left two,(mul_eq_zero.mp B2).resolve_left two⟩
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem mon_eq {p:ℕ}(S:Finset Cell)(i j:ℕ):(∑z∈S,X (p:=p) z^i*Y z^j)=mon S i j:=rfl
def proj {p:ℕ}(a b:ZMod p)(z:Cell):ZMod p:=a*X z+b*Y z

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem proj0_zero (p:ℕ)(S:Finset Cell)(a b:ZMod p)
    (Z:∀i j:ℕ,i+j=0→mon (p:=p) S i j=0):
    (∑z∈S,proj a b z^0)=0:=by
  have E(z:Cell):proj a b z^0=((1:ZMod p)*a^0*b^0)*(X (p:=p) z^0*Y z^0):=by simp [proj] <;> ring
  simp only [E,sum_add_distrib,←mul_sum,mon_eq,Z 0 0 (by decide),mul_zero,add_zero]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem proj1_zero (p:ℕ)(S:Finset Cell)(a b:ZMod p)
    (Z:∀i j:ℕ,i+j=1→mon (p:=p) S i j=0):
    (∑z∈S,proj a b z^1)=0:=by
  have E(z:Cell):proj a b z^1=((1:ZMod p)*a^0*b^1)*(X (p:=p) z^0*Y z^1)+((1:ZMod p)*a^1*b^0)*(X (p:=p) z^1*Y z^0):=by simp [proj] <;> ring
  simp only [E,sum_add_distrib,←mul_sum,mon_eq,Z 0 1 (by decide),Z 1 0 (by decide),mul_zero,add_zero]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem proj2_zero (p:ℕ)(S:Finset Cell)(a b:ZMod p)
    (Z:∀i j:ℕ,i+j=2→mon (p:=p) S i j=0):
    (∑z∈S,proj a b z^2)=0:=by
  have E(z:Cell):proj a b z^2=((1:ZMod p)*a^0*b^2)*(X (p:=p) z^0*Y z^2)+((2:ZMod p)*a^1*b^1)*(X (p:=p) z^1*Y z^1)+((1:ZMod p)*a^2*b^0)*(X (p:=p) z^2*Y z^0):=by simp [proj] <;> ring
  simp only [E,sum_add_distrib,←mul_sum,mon_eq,Z 0 2 (by decide),Z 1 1 (by decide),Z 2 0 (by decide),mul_zero,add_zero]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem proj3_zero (p:ℕ)(S:Finset Cell)(a b:ZMod p)
    (Z:∀i j:ℕ,i+j=3→mon (p:=p) S i j=0):
    (∑z∈S,proj a b z^3)=0:=by
  have E(z:Cell):proj a b z^3=((1:ZMod p)*a^0*b^3)*(X (p:=p) z^0*Y z^3)+((3:ZMod p)*a^1*b^2)*(X (p:=p) z^1*Y z^2)+((3:ZMod p)*a^2*b^1)*(X (p:=p) z^2*Y z^1)+((1:ZMod p)*a^3*b^0)*(X (p:=p) z^3*Y z^0):=by simp [proj] <;> ring
  simp only [E,sum_add_distrib,←mul_sum,mon_eq,Z 0 3 (by decide),Z 1 2 (by decide),Z 2 1 (by decide),Z 3 0 (by decide),mul_zero,add_zero]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem proj5_zero (p:ℕ)(S:Finset Cell)(a b:ZMod p)
    (Z:∀i j:ℕ,i+j=5→mon (p:=p) S i j=0):
    (∑z∈S,proj a b z^5)=0:=by
  have E(z:Cell):proj a b z^5=((1:ZMod p)*a^0*b^5)*(X (p:=p) z^0*Y z^5)+((5:ZMod p)*a^1*b^4)*(X (p:=p) z^1*Y z^4)+((10:ZMod p)*a^2*b^3)*(X (p:=p) z^2*Y z^3)+((10:ZMod p)*a^3*b^2)*(X (p:=p) z^3*Y z^2)+((5:ZMod p)*a^4*b^1)*(X (p:=p) z^4*Y z^1)+((1:ZMod p)*a^5*b^0)*(X (p:=p) z^5*Y z^0):=by simp [proj] <;> ring
  simp only [E,sum_add_distrib,←mul_sum,mon_eq,Z 0 5 (by decide),Z 1 4 (by decide),Z 2 3 (by decide),Z 3 2 (by decide),Z 4 1 (by decide),Z 5 0 (by decide),mul_zero,add_zero]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem projection_zero (p:ℕ)(S:Finset Cell)(a b:ZMod p)
    (low:∀i j:ℕ,i+j≤3→mon (p:=p) S i j=0)
    (fifth:∀i j:ℕ,i+j=5→mon (p:=p) S i j=0):
    (∀j:ℕ,j≤3→(∑z∈S,proj a b z^j)=0)∧(∑z∈S,proj a b z^5)=0:=by
  refine ⟨?_,proj5_zero p S a b fifth⟩
  intro j J
  interval_cases j
  · exact proj0_zero p S a b (fun i j I=>low i j (by omega))
  · exact proj1_zero p S a b (fun i j I=>low i j (by omega))
  · exact proj2_zero p S a b (fun i j I=>low i j (by omega))
  · exact proj3_zero p S a b (fun i j I=>low i j (by omega))

def mass {p:ℕ}(S:Finset Cell)(f:Cell→ZMod p)(r:ZMod p):ℕ:=(S.filter (fun z=>f z=r)).card

/- An odd polynomial that isolates the two signs of one nonzero
residue gives exact histogram balance, provided both fibers are
proper. No cardinality enumeration is required. -/
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem signed_fiber_balance (p:ℕ)(hp:p.Prime)(S:Finset Cell)(f:Cell→ZMod p)(r:ZMod p)
    (rn:r≠ -r)(W:ZMod p→ZMod p)(Wn:W r≠0)(Wneg:W (-r)= -W r)
    (vanish:∀z∈S,f z≠r→f z≠ -r→W (f z)=0)
    (sum0:∑z∈S,W (f z)=0)
    (proper1:mass S f r<p)(proper2:mass S f (-r)<p):
    mass S f r=mass S f (-r):=by
  letI:Fact p.Prime:=⟨hp⟩
  let T:=S.filter (fun z=>f z=r)
  let U:=S.filter (fun z=>f z= -r)
  have E(z:Cell)(hz:z∈S):W (f z)=
      (if f z=r then W r else 0)+(if f z= -r then -W r else 0):=by
    by_cases A:f z=r
    · have B:f z≠ -r:=by rw [A];exact rn
      simp [A,B,rn]
    · by_cases B:f z= -r
      · simp [A,B,Wneg,Ne.symm rn]
      · simp [A,B,vanish z hz A B]
  rw [sum_congr rfl E,sum_add_distrib] at sum0
  simp only [←sum_filter,sum_const,nsmul_eq_mul] at sum0
  change (mass S f r:ZMod p)*W r+(mass S f (-r):ZMod p)*(-W r)=0 at sum0
  have K:((mass S f r:ZMod p)-(mass S f (-r):ZMod p))*W r=0:=by linear_combination sum0
  have J:(mass S f r:ZMod p)=(mass S f (-r):ZMod p):=sub_eq_zero.mp ((mul_eq_zero.mp K).resolve_right Wn)
  have V:=congrArg ZMod.val J
  simpa [ZMod.val_natCast_of_lt proper1,ZMod.val_natCast_of_lt proper2] using V

/- If every nonzero level lies on at most three squared-residue
levels, vanishing odd moments of degrees 1,3,5 forces equal counts
of +r and -r on each such level. -/
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem three_radii_balance (p:ℕ)(hp:p.Prime)(p2:2<p)(S:Finset Cell)(f:Cell→ZMod p)
    (r a b:ZMod p)(R0:r≠0)(R1:r^2≠a^2)(R2:r^2≠b^2)
    (cover:∀z∈S,f z=0∨f z=r∨f z= -r∨(f z)^2=a^2∨(f z)^2=b^2)
    (M1:(∑z∈S,f z)=0)(M3:(∑z∈S,f z^3)=0)(M5:(∑z∈S,f z^5)=0)
    (proper1:mass S f r<p)(proper2:mass S f (-r)<p):
    mass S f r=mass S f (-r):=by
  letI:Fact p.Prime:=⟨hp⟩
  let W(x:ZMod p):ZMod p:=x*(x^2-a^2)*(x^2-b^2)
  have rn:r≠ -r:=by
    intro E
    have H:(2:ZMod p)*r=0:=by linear_combination E
    have two:(2:ZMod p)≠0:=by intro Z;have D:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp Z;have L:=Nat.le_of_dvd (by decide:0<2) D;omega
    exact R0 ((mul_eq_zero.mp H).resolve_left two)
  have Wn:W r≠0:=mul_ne_zero (mul_ne_zero R0 (sub_ne_zero.mpr R1)) (sub_ne_zero.mpr R2)
  have Wneg:W (-r)= -W r:=by unfold W;ring
  have V(z:Cell)(hz:z∈S)(h1:f z≠r)(h2:f z≠ -r):W (f z)=0:=by
    rcases cover z hz with H|H|H|H|H
    · simp [W,H]
    · exact (h1 H).elim
    · exact (h2 H).elim
    · simp [W,H]
    · simp [W,H]
  have E(z:Cell):W (f z)=f z^5-(a^2+b^2)*f z^3+(a^2*b^2)*f z:=by unfold W;ring
  have Z:∑z∈S,W (f z)=0:=by simp [E,sum_add_distrib,sum_sub_distrib,←mul_sum,M1,M3,M5]
  exact signed_fiber_balance p hp S f r rn W Wn Wneg V Z proper1 proper2

/- The nonzero seventh moment, when it vanishes by a separate
physical argument, extends exact histogram balance to FOUR squared
residue levels. -/
abbrev OMotion:=OMA.S_oeis_a363381.Motion
def asFlags (m:OMotion):Flags:=(m.swap,m.negx,m.negy)
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem centered_actual_tiling (p:ℕ)(P:Finset Cell)(c:Cell)(m:Fin p→OMotion)(v:Fin p→Cell)
    (F:∀i,OMA.S_oeis_a363381.copy P (m i) (v i)⊆OMA.S_oeis_a363381.board p)
    (D:∀i j,i≠j→OMA.S_oeis_a363381.copy P (m i) (v i)∩OMA.S_oeis_a363381.copy P (m j) (v j)=∅)
    (C:∀z,z∈OMA.S_oeis_a363381.board p→∃i,z∈OMA.S_oeis_a363381.copy P (m i) (v i)):
    tiling (P.image (fun z=>z-c)) (fun i=>asFlags (m i)) (fun i=>v i+mv (m i).swap (m i).negx (m i).negy c):=by
  let w(i:Fin p):Cell:=v i+mv (m i).swap (m i).negx (m i).negy c
  have E(i:Fin p):copies (P.image (fun z=>z-c)) (asFlags (m i)).1 (asFlags (m i)).2.1 (asFlags (m i)).2.2 (w i)=OMA.S_oeis_a363381.copy P (m i) (v i):=by
    change copies (P.image (fun z=>z-c)) (m i).swap (m i).negx (m i).negy (w i)=copies P (m i).swap (m i).negx (m i).negy (v i)
    exact centered_copies P c _ _ _ _
  refine ⟨?_,?_,?_⟩
  · intro i;rw [E];exact F i
  · intro i j ne;rw [E,E];exact disjoint_iff_inter_eq_empty.mpr (D i j ne)
  · intro z hz;obtain ⟨i,hi⟩:=C z hz;exact ⟨i,(E i).symm ▸ hi⟩
def ProjectionRadiiOK (p:ℕ)(S:Finset Cell):Prop:=
    ∀ (a b r c d : ZMod p), r ≠ 0 → r^2 ≠ c^2 → r^2 ≠ d^2 →
    (∀ z ∈ S, proj a b z = 0 ∨ proj a b z = r ∨ proj a b z = -r ∨ (proj a b z)^2 = c^2 ∨ (proj a b z)^2 = d^2) →
    mass S (proj a b) r < p → mass S (proj a b) (-r) < p →
    mass S (proj a b) r=mass S (proj a b) (-r)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem physical_projection_moments
    (p h:ℕ)(hp:p.Prime)(p3:3<p)(S:Finset Cell)(card:S.card=p)(u:Cell)
    (D:Disjoint (shift S u) (shift (S.image turn) (-u)))
    (hc:∀z∈shift S u∪shift (S.image turn) (-u),-z∈shift S u∪shift (S.image turn) (-u))
    (m:Fin p→Flags)(v:Fin p→Cell)(H:tiling S m v)
    (mixs:∃i j,(m i).1=false∧(m j).1=true)
    (mixn:∃i j,((m i).2.1.xor (m i).2.2)=false∧((m j).2.1.xor (m j).2.2)=true):
    (∀a b:ZMod p,∀k:ℕ,k=1∨k=3∨k=5→(∑z∈S,(proj a b z)^k)=0):=by
  obtain ⟨Z,Q4,E4'⟩:=physical_fourth_invariant p h hp p3 S card u D hc m v H mixs mixn
  have mixed:=physical_mixed_fifth_zero p hp (by omega) S u D hc Z Q4 E4'
  have axial:=physical_axial_fifth_zero p hp (by omega) S u D hc Z Q4 E4'
  obtain ⟨X1,Y1,X2,Y2,XY,X3,Y3,X2Y,XY2⟩:=Z
  have lower(i j:ℕ)(ij:i+j≤3):mon (p:=p) S i j=0:=by
    have I:i≤3:=by omega
    have J:j≤3:=by omega
    interval_cases i <;> interval_cases j <;> try omega
    all_goals simp [mon,X1,Y1,X2,Y2,XY,X3,Y3,X2Y,XY2,sum_const,nsmul_eq_mul,card]
  have F5(i j:ℕ)(ij:i+j=5):mon (p:=p) S i j=0:=by
    obtain ⟨A,B,C,E⟩:=mixed
    have I:i≤5:=by omega
    have J:j≤5:=by omega
    interval_cases i <;> interval_cases j <;> try omega
    all_goals first | exact A | exact B | exact C | exact E | simpa [mon] using axial.1 | simpa [mon] using axial.2
  intro a b k K
  obtain ⟨L,V⟩:=projection_zero p S a b lower F5
  rcases K with K|K|K
  · subst k;exact L 1 (by decide)
  · subst k;exact L 3 (by decide)
  · subst k;exact V

/- Exact current OMA F,D,C bridge for arbitrary projections, with
no rectangle, width, uniform phase, or displacement-size assumption. -/
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem exact_OMA_projection_moments
    (p h:ℕ)(hp:p.Prime)(p3:3<p)(P:Finset Cell)(card:P.card=p)(c u:Cell)
    (m:Fin p→OMotion)(v:Fin p→Cell)
    (F:∀i,OMA.S_oeis_a363381.copy P (m i) (v i)⊆OMA.S_oeis_a363381.board p)
    (D:∀i j,i≠j→OMA.S_oeis_a363381.copy P (m i) (v i)∩OMA.S_oeis_a363381.copy P (m j) (v j)=∅)
    (C:∀z,z∈OMA.S_oeis_a363381.board p→∃i,z∈OMA.S_oeis_a363381.copy P (m i) (v i))
    (mixs:∃i j,(m i).swap=false∧(m j).swap=true)
    (mixn:∃i j,((m i).negx.xor (m i).negy)=false∧((m j).negx.xor (m j).negy)=true):
    let S:=P.image (fun z=>z-c)
    Disjoint (shift S u) (shift (S.image turn) (-u)) →
    (∀z∈shift S u∪shift (S.image turn) (-u),-z∈shift S u∪shift (S.image turn) (-u)) →
    (∀a b:ZMod p,∀k:ℕ,k=1∨k=3∨k=5→(∑z∈S,(proj a b z)^k)=0):=by
  dsimp only
  intro d hc
  let S:=P.image (fun z=>z-c)
  have Sc:S.card=p:=by
    unfold S
    rw [card_image_of_injective _ (fun x y E=>sub_left_inj.mp E),card]
  have H:=centered_actual_tiling p P c m v F D C
  exact physical_projection_moments p h hp p3 S Sc u d hc _ _ H mixs mixn


set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem board_bounds {p:ℕ}{z:Cell}(hz:z∈board p):
    0≤z.1 ∧ z.1<(p:ℤ) ∧ 0≤z.2 ∧ z.2<(p:ℤ):=by
  obtain ⟨w,hw,E⟩:=mem_image.mp hz
  obtain ⟨x,y⟩:=mem_product.mp hw
  rw [←E]
  change 0≤(w.1:ℤ) ∧ (w.1:ℤ)<(p:ℤ) ∧ 0≤(w.2:ℤ) ∧ (w.2:ℤ)<(p:ℤ)
  exact ⟨by positivity,by exact_mod_cast mem_range.mp x,by positivity,by exact_mod_cast mem_range.mp y⟩

def lineCount(S:Finset Cell)(q:Bool)(t:ℤ):ℕ:=(S.filter (fun z=>axis q z=t)).card
def boundarySparse(S:Finset Cell)(k:ℕ):Prop:=
    ∀ q:Bool,∀t:ℤ,
      ((∀z∈S,t≤axis q z)∨(∀z∈S,axis q z≤t))→lineCount S q t≤k
def narrowBoth(S:Finset Cell)(p:ℕ):Prop:=
  ∀x∈S,∀y∈S,|x.1-y.1|<(p:ℤ)-1∧|x.2-y.2|<(p:ℤ)-1
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem axis_add(q:Bool)(z w:Cell):axis q (z+w)=axis q z+axis q w:=by cases q <;> rfl
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem mv_axis(q s a b:Bool)(z:Cell):
    axis q (mv s a b z)=(if (if q then b else a) then -(axis (s.xor q) z) else axis (s.xor q) z):=by
  cases q <;> cases s <;> cases a <;> cases b <;> rfl
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem lineCount_copy(S:Finset Cell)(q s a b:Bool)(v:Cell)(t:ℤ):
    lineCount (copies S s a b v) q t=
    lineCount S (s.xor q) (if (if q then b else a) then -(t-axis q v) else t-axis q v):=by
  unfold lineCount copies
  have E: (S.image (fun z=>mv s a b z+v)).filter (fun z=>axis q z=t)=
      (S.filter (fun z=>axis (s.xor q) z=(if (if q then b else a) then -(t-axis q v) else t-axis q v))).image (fun z=>mv s a b z+v):=by
    ext z
    constructor
    · intro hz
      obtain ⟨h0,h1⟩:=mem_filter.mp hz
      obtain ⟨w,hw,rfl⟩:=mem_image.mp h0
      rw [axis_add,mv_axis] at h1
      refine mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,?_⟩,rfl⟩
      by_cases k:(if q then b else a)=true <;> simp [k] at h1 ⊢ <;> omega
    · intro hz
      obtain ⟨w,hw,rfl⟩:=mem_image.mp hz
      obtain ⟨h0,h1⟩:=mem_filter.mp hw
      refine mem_filter.mpr ⟨mem_image_of_mem _ h0,?_⟩
      rw [axis_add,mv_axis]
      by_cases k:(if q then b else a)=true <;> simp [k] at h1 ⊢ <;> omega
  rw [E,card_image_of_injective _ (mv_add_injective s a b v)]
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem board_axis_bounds {p:ℕ}{z:Cell}(hz:z∈board p)(q:Bool):
    0≤axis q z∧axis q z<(p:ℤ):=by
  obtain ⟨A,B,C,D⟩:=board_bounds hz
  cases q <;> simp [axis,A,B,C,D]
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem edge_copy_bound {p:ℕ}(S:Finset Cell)(k:ℕ)(H:boundarySparse S k)
    (q s a b:Bool)(v:Cell)(F:copies S s a b v⊆board p)(high:Bool):
    lineCount (copies S s a b v) q (if high then (p:ℤ)-1 else 0)≤k:=by
  rw [lineCount_copy]
  apply H
  have A(z:Cell)(hz:z∈S):0≤axis q (mv s a b z+v)∧axis q (mv s a b z+v)<(p:ℤ):=
    board_axis_bounds (F (mem_image_of_mem _ hz)) q
  cases high <;> simp only [Bool.false_eq_true,if_false,if_true]
  · by_cases B:(if q then b else a)=true
    · rw [if_pos B]
      right
      intro z hz
      have K:=(A z hz).1
      rw [axis_add,mv_axis,if_pos B] at K
      omega
    · rw [if_neg B]
      left
      intro z hz
      have K:=(A z hz).1
      rw [axis_add,mv_axis,if_neg B] at K
      omega
  · by_cases B:(if q then b else a)=true
    · rw [if_pos B]
      left
      intro z hz
      have K:=(A z hz).2
      rw [axis_add,mv_axis,if_pos B] at K
      omega
    · rw [if_neg B]
      right
      intro z hz
      have K:=(A z hz).2
      rw [axis_add,mv_axis,if_neg B] at K
      omega

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem no_opposite_edge {p:ℕ}(p0:0<p)(S:Finset Cell)(H:narrowBoth S p)
    (q s a b:Bool)(v:Cell):
    ¬(0<lineCount (copies S s a b v) q 0∧0<lineCount (copies S s a b v) q ((p:ℤ)-1)):=by
  intro ⟨L,R⟩
  obtain ⟨x,hx⟩:=card_pos.mp L
  obtain ⟨y,hy⟩:=card_pos.mp R
  obtain ⟨hx0,X⟩:=mem_filter.mp hx
  obtain ⟨hy0,Y⟩:=mem_filter.mp hy
  obtain ⟨z,hz,E⟩:=mem_image.mp hx0
  obtain ⟨w,hw,G⟩:=mem_image.mp hy0
  rw [←E,axis_add,mv_axis] at X
  rw [←G,axis_add,mv_axis] at Y
  have K:=H z hz w hw
  have M:|axis (s.xor q) z-axis (s.xor q) w|<(p:ℤ)-1:=by
    cases h:s.xor q
    · simpa [axis,h] using K.1
    · simpa [axis,h] using K.2
  have D:=abs_lt.mp M
  by_cases h:(if q then b else a)=true <;> simp [h] at X Y <;> omega

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem board_line_count {p:ℕ}(q:Bool)(t:ℤ)(t0:0≤t)(tp:t<(p:ℤ)):
    lineCount (board p) q t=p:=by
  let f(n:ℕ):Cell:=if q then ((n:ℤ),t) else (t,(n:ℤ))
  have J:Function.Injective f:=by
    intro x y E
    cases q
    · exact Int.natCast_inj.mp (congrArg Prod.snd E)
    · exact Int.natCast_inj.mp (congrArg Prod.fst E)
  have E:(board p).filter (fun z=>axis q z=t)=(range p).image f:=by
    ext z
    constructor
    · intro hz
      obtain ⟨hb,H⟩:=mem_filter.mp hz
      obtain ⟨x0,xp,y0,yp⟩:=board_bounds hb
      cases q
      · change z.1=t at H
        exact mem_image.mpr ⟨z.2.toNat,mem_range.mpr (by omega),Prod.ext H.symm (Int.toNat_of_nonneg y0)⟩
      · change z.2=t at H
        exact mem_image.mpr ⟨z.1.toNat,mem_range.mpr (by omega),Prod.ext (Int.toNat_of_nonneg x0) H.symm⟩
    · intro hz
      obtain ⟨n,hn,rfl⟩:=mem_image.mp hz
      have nlt:n<p:=mem_range.mp hn
      cases q
      · exact mem_filter.mpr ⟨mem_image.mpr ⟨(t.toNat,n),mem_product.mpr ⟨mem_range.mpr (by omega),hn⟩,Prod.ext (Int.toNat_of_nonneg t0) rfl⟩,rfl⟩
      · exact mem_filter.mpr ⟨mem_image.mpr ⟨(n,t.toNat),mem_product.mpr ⟨hn,mem_range.mpr (by omega)⟩,Prod.ext rfl (Int.toNat_of_nonneg t0)⟩,rfl⟩
  unfold lineCount
  rw [E,card_image_of_injective _ J,card_range]
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem partition_line_count {p:ℕ}(T:Fin p→Finset Cell)
    (F:∀i,T i⊆board p)(D:∀i j,i≠j→Disjoint (T i) (T j))
    (C:∀z∈board p,∃i,z∈T i)(q:Bool)(t:ℤ)(t0:0≤t)(tp:t<(p:ℤ)):
    (∑i:Fin p,lineCount (T i) q t)=p:=by
  have E:=partition_sum T F D C (fun z=>if axis q z=t then (1:ℕ) else 0)
  have G(A:Finset Cell):(∑z∈A,if axis q z=t then (1:ℕ) else 0)=lineCount A q t:=by
    rw [←sum_filter]
    simp [lineCount]
  simp_rw [G] at E
  rw [←E,board_line_count q t t0 tp]

def rectangle (S:Finset Cell)(l r down t:ℤ):Prop:=
  (∀z∈S,-l≤z.1∧z.1≤r∧-down≤z.2∧z.2≤t) ∧
  (∃z∈S,z.1= -l) ∧ (∃z∈S,z.1=r) ∧
  (∃z∈S,z.2= -down) ∧ (∃z∈S,z.2=t)
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem lineCount_zero_if_outside (S:Finset Cell)(q:Bool)(t:ℤ)(H:∀z∈S,axis q z≠t):
    lineCount S q t=0:=by
  unfold lineCount
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨A,B⟩:=mem_filter.mp hz
  exact H z A B
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem rectangle_sparse (S:Finset Cell)(l r down t:ℤ)(R:rectangle S l r down t)(k:ℕ)
    (L:lineCount S false (-l)≤k)(Rt:lineCount S false r≤k)
    (B:lineCount S true (-down)≤k)(T:lineCount S true t≤k):boundarySparse S k:=by
  intro q v H
  cases q
  · rcases H with H|H
    · obtain ⟨z,hz,E⟩:=R.2.1
      have K:=H z hz
      change v≤z.1 at K
      by_cases EQ:v= -l
      · simpa [EQ] using L
      · rw [lineCount_zero_if_outside S false v (fun z hz J=>by
          change z.1=v at J
          have N: -l≤z.1:=(R.1 z hz).1
          omega)]
        omega
    · obtain ⟨z,hz,E⟩:=R.2.2.1
      have K:=H z hz
      change z.1≤v at K
      by_cases EQ:v=r
      · simpa [EQ] using Rt
      · rw [lineCount_zero_if_outside S false v (fun z hz J=>by
          change z.1=v at J
          have N:z.1≤r:=(R.1 z hz).2.1
          omega)]
        omega
  · rcases H with H|H
    · obtain ⟨z,hz,E⟩:=R.2.2.2.1
      have K:=H z hz
      change v≤z.2 at K
      by_cases EQ:v= -down
      · simpa [EQ] using B
      · rw [lineCount_zero_if_outside S true v (fun z hz J=>by
          change z.2=v at J
          have N: -down≤z.2:=(R.1 z hz).2.2.1
          omega)]
        omega
    · obtain ⟨z,hz,E⟩:=R.2.2.2.2
      have K:=H z hz
      change z.2≤v at K
      by_cases EQ:v=t
      · simpa [EQ] using T
      · rw [lineCount_zero_if_outside S true v (fun z hz J=>by
          change z.2=v at J
          have N:z.2≤t:=(R.1 z hz).2.2.2
          omega)]
        omega
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem line_y_projection_count (S:Finset Cell)(t:ℤ):
    lineCount S false t=((S.filter (fun z=>z.1=t)).image Prod.snd).card:=by
  unfold lineCount axis
  simp only [Bool.false_eq_true,if_false]
  symm
  apply card_image_of_injOn
  intro x hx y hy E
  exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) E
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem rectangular_left_line_cases (p:ℕ)(S:Finset Cell)(l r down t:ℤ)(Rect:rectangle S l r down t)
    (s a b:Bool)(v:Cell)(F:copies S s a b v⊆board p)
    (touch:0<lineCount (copies S s a b v) false 0):
    lineCount (copies S s a b v) false 0=
      (if s then
        if a then lineCount S true t else lineCount S true (-down)
      else
        if a then lineCount S false r else lineCount S false (-l)):=by
  obtain ⟨z,hz⟩:=card_pos.mp touch
  obtain ⟨h0,h1⟩:=mem_filter.mp hz
  obtain ⟨w,hw,E⟩:=mem_image.mp h0
  rw [←E] at h1
  change (mv s a b w).1+v.1=0 at h1
  obtain ⟨W,⟨zl,hl,el⟩,⟨zr,hr,er⟩,⟨zd,hd,ed⟩,⟨zt,ht,et⟩⟩:=Rect
  have K(z:Cell)(hz:z∈S):0≤(mv s a b z).1+v.1:=(board_bounds (F (mem_image_of_mem _ hz))).1
  have Bounds:=W w hw
  cases s <;> cases a
  · have V:=K zl hl
    simp [mv,el] at V h1
    have E:v.1=l:=by omega
    rw [lineCount_copy]
    simp [E,axis]
  · have V:=K zr hr
    simp [mv,er] at V h1
    have E:v.1=r:=by omega
    rw [lineCount_copy]
    simp [E,axis]
  · have V:=K zd hd
    simp [mv,ed] at V h1
    have E:v.1=down:=by omega
    rw [lineCount_copy]
    simp [E,axis]
  · have V:=K zt ht
    simp [mv,et] at V h1
    have E:v.1=t:=by omega
    rw [lineCount_copy]
    simp [E,axis]

/- Every common divisor of the four source boundary occupancies
divides the board side length. This does not require full corners or
the source centroid. -/
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem boundary_common_divisor {p:ℕ}(p0:0<p)(S:Finset Cell)(l r down t:ℤ)(R:rectangle S l r down t)
    (k:ℕ)(L:k∣lineCount S false (-l))(Rt:k∣lineCount S false r)
    (B:k∣lineCount S true (-down))(T:k∣lineCount S true t)
    (s a b:Fin p→Bool)(v:Fin p→Cell)
    (F:∀i,copies S (s i) (a i) (b i) (v i)⊆board p)
    (D:∀i i',i≠i'→Disjoint (copies S (s i) (a i) (b i) (v i)) (copies S (s i') (a i') (b i') (v i')))
    (C:∀z∈board p,∃i,z∈copies S (s i) (a i) (b i) (v i)):
    k∣p:=by
  have E:(∑i:Fin p,lineCount (copies S (s i) (a i) (b i) (v i)) false 0)=p:=
    partition_line_count _ F D C false 0 (by omega) (by omega)
  rw [←E]
  apply Finset.dvd_sum
  intro i _
  by_cases H:0<lineCount (copies S (s i) (a i) (b i) (v i)) false 0
  · rw [rectangular_left_line_cases p S l r down t R (s i) (a i) (b i) (v i) (F i) H]
    cases hs:s i <;> cases ha:a i <;> simp [hs,ha,L,Rt,B,T]
  · have Z:lineCount (copies S (s i) (a i) (b i) (v i)) false 0=0:=by omega
    rw [Z]
    exact dvd_zero _

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem right_count_lt_p_of_narrow {p:ℕ}(S:Finset Cell)(l r down t:ℤ)
    (R:rectangle S l r down t)(W:narrowBoth S p):
    0<lineCount S false r ∧ lineCount S false r<p:=by
  obtain ⟨z,hz,E⟩:=R.2.2.1
  have P:0<lineCount S false r:=card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,E⟩⟩
  have sub:((S.filter (fun z=>z.1=r)).image Prod.snd)⊆Icc (-down) t:=by
    intro w hw
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hw
    have B:=R.1 x (mem_filter.mp hx).1
    exact mem_Icc.mpr ⟨B.2.2.1,B.2.2.2⟩
  have C:=card_le_card sub
  rw [Int.card_Icc] at C
  have Y: t+down<(p:ℤ)-1:=by
    obtain ⟨a,ha,A⟩:=R.2.2.2.1
    obtain ⟨b,hb,B⟩:=R.2.2.2.2
    have K:=(W b hb a ha).2
    have U:=abs_lt.mp K
    omega
  have E:lineCount S false r=((S.filter (fun z=>z.1=r)).image Prod.snd).card:=line_y_projection_count S r
  exact ⟨P,by rw [E];omega⟩

def square (h:ℕ)(z:Cell):Prop:=|z.1|≤(h:ℤ) ∧ |z.2|≤(h:ℤ)
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem double_interval_width (h c d x y:ℤ)
    (X:|x+c|≤h)(X':|x+d|≤h)(Y:|y+c|≤h)(Y':|y+d|≤h):
    |x-y|≤2*h-|c-d|:=by
  obtain ⟨x0,x1⟩:=abs_le.mp X
  obtain ⟨x2,x3⟩:=abs_le.mp X'
  obtain ⟨y0,y1⟩:=abs_le.mp Y
  obtain ⟨y2,y3⟩:=abs_le.mp Y'
  rcases le_total d c with L|L
  · rw [abs_of_nonneg (by omega:0≤c-d)]
    exact abs_le.mpr ⟨by omega,by omega⟩
  · rw [abs_of_nonpos (by omega:c-d≤0)]
    exact abs_le.mpr ⟨by omega,by omega⟩

/- A non-diagonal normalized physical quarterturn pair automatically
forces strict source widths, even in the small offset range. -/
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem physical_nondiagonal_narrow {p h:ℕ}(ph:p=2*h+1)
    (S:Finset Cell)(u:Cell)(ne1:u.1≠u.2)(ne2:u.1≠ -u.2)
    (F:∀ z∈shift S u,square h z)
    (G:∀ z∈shift (S.image turn) (-u),square h z):
    narrowBoth S p:=by
  have B(z:Cell)(hz:z∈S):
      |z.1+u.1|≤(h:ℤ) ∧ |z.1-u.2|≤(h:ℤ) ∧
      |z.2+u.2|≤(h:ℤ) ∧ |z.2+u.1|≤(h:ℤ):=by
    obtain ⟨A,B⟩:=F (z+u) (mem_image_of_mem _ hz)
    obtain ⟨C,D⟩:=G (turn z+(-u)) (mem_image_of_mem _ (mem_image_of_mem _ hz))
    change |z.1+u.1|≤(h:ℤ) at A
    change |z.2+u.2|≤(h:ℤ) at B
    change |(-z.2)+(-u.1)|≤(h:ℤ) at C
    change |z.1+(-u.2)|≤(h:ℤ) at D
    exact ⟨A,by simpa [sub_eq_add_neg] using D,B,by rw [←neg_add,abs_neg] at C;exact C⟩
  intro x hx y hy
  obtain ⟨x1,x2,x3,x4⟩:=B x hx
  obtain ⟨y1,y2,y3,y4⟩:=B y hy
  have X:=double_interval_width (h:ℤ) u.1 (-u.2) x.1 y.1 x1 (by simpa [sub_eq_add_neg] using x2) y1 (by simpa [sub_eq_add_neg] using y2)
  have Y:=double_interval_width (h:ℤ) u.2 u.1 x.2 y.2 x3 x4 y3 y4
  have A:0 < |u.1-(-u.2)|:=abs_pos.mpr (sub_ne_zero.mpr ne2)
  have B:0 < |u.2-u.1|:=abs_pos.mpr (sub_ne_zero.mpr ne1.symm)
  have P:(p:ℤ)=2*(h:ℤ)+1:=by exact_mod_cast ph
  omega

def count {p:ℕ}(S:Finset Cell)(f:Cell→ZMod p)(r:ZMod p):ℕ:=
  (S.filter (fun z=>f z=r)).card
def imbalance {p:ℕ}(S:Finset Cell)(f:Cell→ZMod p)(r:ZMod p):ZMod p:=
  (count S f r:ZMod p)-(count S f (-r):ZMod p)
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem anti {p:ℕ}(S:Finset Cell)(f:Cell→ZMod p)(r:ZMod p):
    imbalance S f (-r)= -(imbalance S f r):=by simp [imbalance,neg_sub]
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem hist_sum {p:ℕ}[NeZero p](S:Finset Cell)(f:Cell→ZMod p)(g:ZMod p→ZMod p):
    (∑r:ZMod p,g r*(count S f r:ZMod p))=∑z∈S,g (f z):=by
  rw [←sum_fiberwise_of_maps_to (t:=(univ:Finset (ZMod p))) (g:=f) (fun _ _=>mem_univ _) (fun z=>g (f z))]
  apply sum_congr rfl
  intro r hr
  have E:(∑z∈S.filter (fun z=>f z=r),g (f z))=∑z∈S.filter (fun z=>f z=r),g r:=by
    apply sum_congr rfl
    intro z hz
    rw [(mem_filter.mp hz).2]
  rw [E,sum_const,nsmul_eq_mul]
  simp [count,mul_comm]
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem hist_neg_sum {p:ℕ}[NeZero p](S:Finset Cell)(f:Cell→ZMod p)(g:ZMod p→ZMod p)
    (odd:∀r,g (-r)= -g r):
    (∑r:ZMod p,g r*(count S f (-r):ZMod p))= -(∑z∈S,g (f z)):=by
  let k(r:ZMod p):ZMod p:=g r*(count S f (-r):ZMod p)
  have E:(univ:Finset (ZMod p)).image Neg.neg=univ:=by
    ext z; simp; exact ⟨-z,neg_neg z⟩
  have L:(∑r:ZMod p,k r)=∑r:ZMod p,k (-r):=by
    conv_lhs=>rw [←E,sum_image (fun _ _ _ _ H=>neg_injective H)]
  change (∑r:ZMod p,k r)=_
  rw [L]
  unfold k
  simp_rw [odd,neg_neg,neg_mul,sum_neg_distrib,hist_sum]
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem imbalance_moment {p:ℕ}[NeZero p](S:Finset Cell)(f:Cell→ZMod p)(g:ZMod p→ZMod p)
    (odd:∀r,g (-r)= -g r):
    (∑r:ZMod p,g r*imbalance S f r)=2*(∑z∈S,g (f z)):=by
  simp_rw [imbalance,mul_sub,sum_sub_distrib,hist_sum,hist_neg_sum S f g odd]
  ring
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem count_lt_p {p:ℕ}(S:Finset Cell)(card:S.card=p)(f:Cell→ZMod p)
    (vary:∃x∈S,∃y∈S,f x≠f y)(r:ZMod p):count S f r<p:=by
  obtain ⟨x,hx,y,hy,ne⟩:=vary
  have sub:S.filter (fun z=>f z=r)⊂S:=by
    apply ssubset_iff_subset_ne.mpr
    refine ⟨filter_subset _ _,?_⟩
    intro E
    have X:= (mem_filter.mp (E.symm ▸ hx)).2
    have Y:= (mem_filter.mp (E.symm ▸ hy)).2
    exact ne (X.trans Y.symm)
  simpa [count,card] using card_lt_card sub
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem field_balance_to_count {p:ℕ}[NeZero p](S:Finset Cell)(card:S.card=p)(f:Cell→ZMod p)
    (vary:∃x∈S,∃y∈S,f x≠f y)(B:∀r,imbalance S f r=0):
    ∀r,count S f r=count S f (-r):=by
  intro r
  have A:((count S f r:ℕ):ZMod p)=((count S f (-r):ℕ):ZMod p):=sub_eq_zero.mp (B r)
  have H:=congrArg ZMod.val A
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (count_lt_p S card f vary r),Nat.mod_eq_of_lt (count_lt_p S card f vary (-r))] using H

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem cast_injective_on_centered (p h:ℕ)(ph:p=2*h+1)
    (x y:ℤ)(X:|x|≤(h:ℤ))(Y:|y|≤(h:ℤ))(E:(x:ZMod p)=y):x=y:=by
  have D:((p:ℕ):ℤ)∣x-y:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp E.symm
  have P:(p:ℤ)=2*(h:ℤ)+1:=by exact_mod_cast ph
  have A:=abs_le.mp X
  have B:=abs_le.mp Y
  rcases le_total y x with L|L
  · have K:=Int.eq_zero_of_dvd_of_nonneg_of_lt (m:=x-y) (n:=(p:ℤ)) (by omega) (by omega) D
    omega
  · have D':(p:ℤ)∣y-x:=by
      rw [show y-x= -(x-y) by ring]
      exact dvd_neg.mpr D
    have K:=Int.eq_zero_of_dvd_of_nonneg_of_lt (m:=y-x) (n:=(p:ℤ)) (by omega) (by omega) D'
    omega
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem centered_mod_pal_to_integer {p h:ℕ}(ph:p=2*h+1)
    (S:Finset Cell)(f:Cell→ℤ)(B:∀z∈S,|f z|≤(h:ℤ))
    (pal:∀r:ZMod p,count S (fun z=>(f z:ZMod p)) r=count S (fun z=>(f z:ZMod p)) (-r)):
    ∀r:ℤ,(S.filter (fun z=>f z=r)).card=(S.filter (fun z=>f z= -r)).card:=by
  intro r
  by_cases H:|r|≤(h:ℤ)
  · have A(t:ℤ)(Ht:|t|≤(h:ℤ)):
        S.filter (fun z=>f z=t)=S.filter (fun z=>(f z:ZMod p)=t):=by
      ext z
      simp only [mem_filter]
      constructor
      · intro ⟨hz,E⟩;exact ⟨hz,by rw [E]⟩
      · intro ⟨hz,E⟩;exact ⟨hz,cast_injective_on_centered p h ph _ _ (B z hz) Ht E⟩
    rw [A r H,A (-r) (by simpa using H),Int.cast_neg]
    exact pal (r:ZMod p)
  · have Z(t:ℤ)(Ht:¬ |t|≤(h:ℤ)):S.filter (fun z=>f z=t)=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨m,E⟩:=mem_filter.mp hz
      exact Ht (E ▸ B z m)
    rw [Z r H,Z (-r) (by simpa using H)]
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem cast_inj_balanced (p h:ℕ)(ph:p=2*h+1)(x y:ℤ)(X:|x|≤(h:ℤ))(Y:|y|≤(h:ℤ))
    (E:(x:ZMod p)=(y:ZMod p)):x=y:=by
  have H:(p:ℤ)∣y-x:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp E
  have L:|y-x|<(p:ℤ):=by
    obtain ⟨X1,X2⟩:=abs_le.mp X
    obtain ⟨Y1,Y2⟩:=abs_le.mp Y
    have P:(p:ℤ)=2*(h:ℤ)+1:=by exact_mod_cast ph
    exact abs_lt.mpr ⟨by omega,by omega⟩
  have Q:(y-x).natAbs < (p:ℤ).natAbs:=by
    have J:((y-x).natAbs:ℤ)=|y-x|:=Int.natCast_natAbs _
    have K:((p:ℤ).natAbs:ℤ)=(p:ℤ):=by simp
    omega
  have Z:=Int.eq_zero_of_dvd_of_natAbs_lt_natAbs H Q
  omega

def intMass(S:Finset Cell)(f:Cell→ℤ)(r:ℤ):ℕ:=(S.filter (fun z=>f z=r)).card

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem period_constant (p:ℕ)(hp:p.Prime)(H:ZMod p→ℤ)(d:ZMod p)
    (dn:d≠0)(E:∀t,H (t+d)=H t):∀t,H t=H 0:=by
  letI:Fact p.Prime:=⟨hp⟩
  have I(n:ℕ):H ((n:ZMod p)*d)=H 0:=by
    induction n with
    | zero=>simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,E,ih]
  intro t
  have J:((t/d).val:ZMod p)=t/d:=ZMod.natCast_zmod_val _
  have K:=I (t/d).val
  rw [J,div_mul_cancel₀ _ dn] at K
  exact K

/- Two distinct reflection centers force equality of two finite
histograms with equal total mass.  One input is already palindromic. -/
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem coupled_hist_eq (p:ℕ)[NeZero p](hp:p.Prime)(p2:2<p)
    (A B:ZMod p→ℤ)(a b:ZMod p)(ab:a≠b)
    (pal:∀t,A (-t)=A t)
    (eqx:∀t,A (t-a)+B (-t-a)=A (-t-a)+B (t-a))
    (eqy:∀t,B (t-b)+A (t+b)=B (-t-b)+A (-t+b))
    (sum_eq:(∑t,A t)=(∑t,B t)):∀t,A t=B t:=by
  letI:Fact p.Prime:=⟨hp⟩
  let H(t:ZMod p):ℤ:=A t-B t
  have X(t:ZMod p):H (-t-2*a)=H t:=by
    have Q:=eqx (t+a)
    have E1:t+a-a=t:=by ring
    have E2:-(t+a)-a= -t-2*a:=by ring
    rw [E1,E2] at Q
    unfold H
    omega
  have Y(t:ZMod p):H (-t-2*b)=H t:=by
    have Q:=eqy (t+b)
    have E1:t+b-b=t:=by ring
    have E2:-(t+b)-b= -t-2*b:=by ring
    have E3:t+b+b= -(-t-2*b):=by ring
    have E4:-(t+b)+b= -t:=by ring
    rw [E1,E2,E3,E4,pal,pal] at Q
    unfold H
    omega
  let d:=2*(a-b)
  have dn:d≠0:=by
    have two:(2:ZMod p)≠0:=by
      intro N
      have L:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp N
      have K:=Nat.le_of_dvd (by decide:0<2) L
      omega
    exact mul_ne_zero two (sub_ne_zero.mpr ab)
  have T (t:ZMod p):H (t+d)=H t:=by
    have Q:=Y (-t-2*a)
    rw [show -(-t-2*a)-2*b=t+d by unfold d;ring,X] at Q
    exact Q
  have C:=period_constant p hp H d dn T
  have S:(∑t:ZMod p,H t)=0:=by simp [H,sum_sub_distrib,sum_eq]
  rw [sum_congr rfl (fun t _=>C t),sum_const,nsmul_eq_mul,show (univ:Finset (ZMod p)).card=p from ZMod.card p] at S
  have Z:H 0=0:=(mul_eq_zero.mp S).resolve_left (by exact_mod_cast hp.ne_zero)
  intro t
  have Q:=C t
  rw [Z] at Q
  exact sub_eq_zero.mp Q
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem mass_image_eq {p:ℕ}(S:Finset Cell)(g:Cell→Cell)(gi:Function.Injective g)
    (f:Cell→ZMod p)(r:ZMod p):
    mass (S.image g) f r=mass S (f∘g) r:=by
  unfold mass
  have E:(S.image g).filter (fun z=>f z=r)=
    (S.filter (fun z=>f (g z)=r)).image g:=by
      ext z
      simp only [mem_filter,mem_image]
      constructor
      · rintro ⟨⟨w,hw,rfl⟩,h⟩
        exact ⟨w,⟨hw,h⟩,rfl⟩
      · rintro ⟨w,⟨hw,h⟩,rfl⟩
        exact ⟨⟨w,hw,rfl⟩,h⟩
  rw [E,card_image_of_injective _ gi]
  rfl

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem mass_union {p:ℕ}(A B:Finset Cell)(D:Disjoint A B)(f:Cell→ZMod p)(r:ZMod p):
    mass (A∪B) f r=mass A f r+mass B f r:=by
  unfold mass
  rw [filter_union,card_union_of_disjoint]
  exact D.mono (filter_subset _ _) (filter_subset _ _)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem mass_central {p:ℕ}(S:Finset Cell)(hc:∀z∈S,-z∈S)
    (f:Cell→ZMod p)(negf:∀z,f (-z)= -f z)(r:ZMod p):
    mass S f r=mass S f (-r):=by
  have E:S.image Neg.neg=S:=by
    ext z
    constructor
    · rintro hz
      obtain ⟨w,hw,rfl⟩:=mem_image.mp hz
      exact hc w hw
    · intro hz
      exact mem_image.mpr ⟨-z,hc z hz,neg_neg z⟩
  have Q:=mass_image_eq S Neg.neg neg_injective f r
  rw [E] at Q
  rw [Q]
  unfold mass
  congr 1
  ext z
  simp only [mem_filter,Function.comp_apply,negf]
  simp [neg_eq_iff_eq_neg]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem mass_sum_int {p:ℕ}[NeZero p](S:Finset Cell)(f:Cell→ZMod p):
    (∑t:ZMod p,(mass S f t:ℤ))=S.card:=by
  have Q:(∑t:ZMod p, ∑z∈S.filter (fun z=>f z=t), (1:ℤ))=∑z∈S,(1:ℤ):=
    sum_fiberwise_of_maps_to (t:=(univ:Finset (ZMod p))) (g:=f)
      (fun z hz=>mem_univ _) (fun z:Cell=>(1:ℤ))
  simpa [mass,sum_const,nsmul_eq_mul] using Q

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem physical_projection_transport
    (p:ℕ)(hp:p.Prime)(p2:2<p)(S:Finset Cell)(u:Cell)
    (D:Disjoint (shift S u) (shift (S.image turn) (-u)))
    (hc:∀z∈shift S u∪shift (S.image turn) (-u),-z∈shift S u∪shift (S.image turn) (-u))
    (a b:ZMod p)
    (nonDiag:proj a b u≠proj (-b) a u)
    (pal:∀t,mass S (proj a b) (-t)=mass S (proj a b) t):
    ∀t,mass S (proj a b) t=mass S (proj (-b) a) t:=by
  letI:Fact p.Prime:=⟨hp⟩
  let f:=proj a b
  let g:=proj (-b) a
  let L:=shift S u
  let R:=shift (S.image turn) (-u)
  have fneg(z:Cell):f (-z)= -f z:=by simp [f,proj,X,Y];ring
  have gneg(z:Cell):g (-z)= -g z:=by simp [g,proj,X,Y];ring
  have fadd(z w:Cell):f (z+w)=f z+f w:=by simp [f,proj,X,Y,Int.cast_add];ring
  have gadd(z w:Cell):g (z+w)=g z+g w:=by simp [g,proj,X,Y,Int.cast_add];ring
  have fQ(z:Cell):f (turn z)= -g z:=by simp [f,g,proj,X,Y,turn] <;> ring
  have gQ(z:Cell):g (turn z)=f z:=by simp [f,g,proj,X,Y,turn] <;> ring
  have LR:R=S.image (fun z=>turn z+(-u)):=by unfold R shift;rw [image_image];rfl
  have gi:Function.Injective (fun z:Cell=>turn z+(-u)):=by
    intro x y E
    have H:=add_right_cancel E
    exact Prod.ext (congrArg Prod.snd H) (neg_injective (congrArg Prod.fst H))
  have LF(t:ZMod p):mass L f t=mass S f (t-f u):=by
    rw [show L=S.image (fun z=>z+u) from rfl,
      mass_image_eq S _ (fun x y E=>add_right_cancel E)]
    unfold mass
    congr 1
    ext z
    simp only [mem_filter,Function.comp_apply,fadd]
    constructor <;> rintro ⟨hz,E⟩ <;> refine ⟨hz,?_⟩ <;> linear_combination E
  have LG(t:ZMod p):mass L g t=mass S g (t-g u):=by
    rw [show L=S.image (fun z=>z+u) from rfl,
      mass_image_eq S _ (fun x y E=>add_right_cancel E)]
    unfold mass
    congr 1
    ext z
    simp only [mem_filter,Function.comp_apply,gadd]
    constructor <;> rintro ⟨hz,E⟩ <;> refine ⟨hz,?_⟩ <;> linear_combination E
  have RF(t:ZMod p):mass R f t=mass S g (-t-f u):=by
    rw [LR,mass_image_eq S _ gi];unfold mass;congr 1;ext z
    simp only [mem_filter,Function.comp_apply,fadd,fQ,fneg]
    constructor <;> rintro ⟨hz,E⟩ <;> refine ⟨hz,?_⟩ <;> linear_combination -E
  have RG(t:ZMod p):mass R g t=mass S f (t+g u):=by
    rw [LR,mass_image_eq S _ gi];unfold mass;congr 1;ext z
    simp only [mem_filter,Function.comp_apply,gadd,gQ,gneg]
    constructor <;> rintro ⟨hz,E⟩ <;> refine ⟨hz,?_⟩ <;> linear_combination E
  let A(t:ZMod p):ℤ:=mass S f t
  let B(t:ZMod p):ℤ:=mass S g t
  have eqx(t:ZMod p):A (t-f u)+B (-t-f u)=A (-t-f u)+B (t-f u):=by
    have E:=mass_central (L∪R) hc f fneg t
    rw [mass_union L R D,mass_union L R D,LF,RF,LF,RF,neg_neg] at E
    unfold A B
    exact_mod_cast E
  have eqy(t:ZMod p):B (t-g u)+A (t+g u)=B (-t-g u)+A (-t+g u):=by
    have E:=mass_central (L∪R) hc g gneg t
    rw [mass_union L R D,mass_union L R D,LG,RG,LG,RG] at E
    unfold A B
    exact_mod_cast E
  have P(t:ZMod p):A (-t)=A t:=by unfold A; exact_mod_cast pal t
  have M:(∑t,A t)=(∑t,B t):=by
    unfold A B
    rw [mass_sum_int,mass_sum_int]
  intro t
  have E:=coupled_hist_eq p hp p2 A B (f u) (g u) nonDiag P eqx eqy M t
  unfold A B at E
  exact_mod_cast E
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem equal_boundary_impossible
    (p:ℕ)(hp:p.Prime)(S:Finset Cell)(r:ℤ)(Rect:rectangle S r r r r)
    (W:narrowBoth S p)
    (E1:lineCount S false (-r)=lineCount S false r)
    (E2:lineCount S true (-r)=lineCount S false r)
    (E3:lineCount S true r=lineCount S false r)
    (s a b:Fin p→Bool)(v:Fin p→Cell)
    (F:∀i,copies S (s i) (a i) (b i) (v i)⊆board p)
    (D:∀i j,i≠j→Disjoint (copies S (s i) (a i) (b i) (v i)) (copies S (s j) (a j) (b j) (v j)))
    (C:∀z∈board p,∃i,z∈copies S (s i) (a i) (b i) (v i)):False:=by
  let k:=lineCount S false r
  have K:=boundary_common_divisor hp.pos S r r r r Rect k
    (by rw [E1]) (dvd_refl _) (by rw [E2]) (by rw [E3]) s a b v F D C
  have P:=right_count_lt_p_of_narrow S r r r r Rect W
  have k1:k=1:=by
    rcases hp.eq_one_or_self_of_dvd _ K with H|H
    · exact H
    · unfold k at H;omega
  have H0:lineCount S false r=1:=k1
  have KS:boundarySparse S 1:=rectangle_sparse S r r r r Rect 1
    (by omega) (by omega) (by omega) (by omega)
  let T (i:Fin p):Finset Cell:=copies S (s i) (a i) (b i) (v i)
  let U(i:Fin p):ℕ:=lineCount (T i) false 0
  let V(i:Fin p):ℕ:=lineCount (T i) false ((p:ℤ)-1)
  have ul(i:Fin p):U i≤1:=edge_copy_bound S 1 KS false (s i) (a i) (b i) (v i) (F i) false
  have vl(i:Fin p):V i≤1:=edge_copy_bound S 1 KS false (s i) (a i) (b i) (v i) (F i) true
  have both(i:Fin p):¬(0<U i∧0<V i):=no_opposite_edge hp.pos S W false (s i) (a i) (b i) (v i)
  have UV(i:Fin p):U i+V i≤1:=by have A:=ul i;have B:=vl i;have E:=both i;omega
  have X:(∑i:Fin p,U i)=p:=partition_line_count T F D C false 0 (by omega) (by omega)
  have Y:(∑i:Fin p,V i)=p:=partition_line_count T F D C false ((p:ℤ)-1) (by omega) (by omega)
  have E:(∑i:Fin p,(U i+V i))≤∑i:Fin p,1:=sum_le_sum (fun i _=>UV i)
  simp [sum_add_distrib,X,Y] at E
  have P0:=hp.pos
  omega
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem cast_inj_interval (p:ℕ)(lo hi x y:ℤ)(w:hi-lo<(p:ℤ))
    (X:lo≤x∧x≤hi)(Y:lo≤y∧y≤hi)(E:(x:ZMod p)=(y:ZMod p)):x=y:=by
  have H:(p:ℤ)∣y-x:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp E
  have L:|y-x|<(p:ℤ):=abs_lt.mpr ⟨by omega,by omega⟩
  have Q:(y-x).natAbs<(p:ℤ).natAbs:=by
    have J:((y-x).natAbs:ℤ)=|y-x|:=Int.natCast_natAbs _
    have K:((p:ℤ).natAbs:ℤ)=(p:ℤ):=by simp
    omega
  have Z:=Int.eq_zero_of_dvd_of_natAbs_lt_natAbs H Q
  omega

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem mass_cast_eq_interval (p:ℕ)(S:Finset Cell)(f:Cell→ℤ)(lo hi r:ℤ)
    (w:hi-lo<(p:ℤ))(bounds:∀z∈S,lo≤f z∧f z≤hi)(R:lo≤r∧r≤hi):
    mass S (fun z=>(f z:ZMod p)) (r:ZMod p)=intMass S f r:=by
  unfold mass intMass
  congr 1
  ext z
  simp only [mem_filter]
  constructor
  · intro ⟨hz,E⟩
    exact ⟨hz,cast_inj_interval p lo hi _ _ w (bounds z hz) R E⟩
  · intro ⟨hz,E⟩
    exact ⟨hz,by rw [E]⟩

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem exact_equal_hist_of_mod_equal (p:ℕ)(S:Finset Cell)(f g:Cell→ℤ)
    (lo hi:ℤ)(w:hi-lo<(p:ℤ))(F:∀z∈S,lo≤f z∧f z≤hi)(G:∀z∈S,lo≤g z∧g z≤hi)
    (E:∀r:ZMod p,mass S (fun z=>(f z:ZMod p)) r=mass S (fun z=>(g z:ZMod p)) r):
    ∀r:ℤ,intMass S f r=intMass S g r:=by
  intro r
  by_cases R:lo≤r∧r≤hi
  · rw [←mass_cast_eq_interval p S f lo hi r w F R,←mass_cast_eq_interval p S g lo hi r w G R,E]
  · have Z(q:Cell→ℤ)(B:∀z∈S,lo≤q z∧q z≤hi):intMass S q r=0:=by
      unfold intMass
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨m,e⟩:=mem_filter.mp hz
      exact R (e ▸ B z m)
    rw [Z f F,Z g G]
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem intMass_pos_iff (S:Finset Cell)(f:Cell→ℤ)(r:ℤ):
    0 < intMass S f r ↔ ∃ z∈S,f z=r:=by
  unfold intMass
  rw [card_pos]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
  · rintro ⟨z,hz,E⟩
    exact ⟨z,mem_filter.mpr ⟨hz,E⟩⟩

/- Exact symmetric equal axial distributions force a square rectangle. -/
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem equal_pal_rectangle (S:Finset Cell)(NE:S.Nonempty)
    (pal:∀r:ℤ,intMass S Prod.fst (-r)=intMass S Prod.fst r)
    (eq:∀r:ℤ,intMass S Prod.fst r=intMass S Prod.snd r):
    ∃r:ℤ,rectangle S r r r r ∧
      lineCount S false (-r)=lineCount S false r ∧
      lineCount S true (-r)=lineCount S false r ∧
      lineCount S true r=lineCount S false r:=by
  let T:=S.image Prod.fst
  have TN:T.Nonempty:=NE.image _
  let r:=T.max' TN
  have R:r∈T:=max'_mem _ _
  obtain ⟨x,hx,X⟩:=mem_image.mp R
  have high(z:Cell)(hz:z∈S):z.1≤r:=le_max' T _ (mem_image_of_mem _ hz)
  have PP:0 < intMass S Prod.fst r:=(intMass_pos_iff _ _ _).mpr ⟨x,hx,X⟩
  have PN:0 < intMass S Prod.fst (-r):=by rw [pal];exact PP
  obtain ⟨y,hy,Y⟩:=(intMass_pos_iff _ _ _).mp PN
  have low(z:Cell)(hz:z∈S):-r≤z.1:=by
    have H:0 < intMass S Prod.fst z.1:=(intMass_pos_iff _ _ _).mpr ⟨z,hz,rfl⟩
    have K:0 < intMass S Prod.fst (-z.1):=by rw [pal];exact H
    obtain ⟨w,hw,E⟩:=(intMass_pos_iff _ _ _).mp K
    have B:=high w hw
    change w.1= -z.1 at E
    omega
  have both(z:Cell)(hz:z∈S):-r≤z.2∧z.2≤r:=by
    have H:0 < intMass S Prod.snd z.2:=(intMass_pos_iff _ _ _).mpr ⟨z,hz,rfl⟩
    rw [←eq] at H
    obtain ⟨w,hw,E⟩:=(intMass_pos_iff _ _ _).mp H
    have A:=low w hw
    have B:=high w hw
    change w.1=z.2 at E
    omega
  have U:0 < intMass S Prod.snd r:=by rw [←eq];exact PP
  have V:0 < intMass S Prod.snd (-r):=by rw [←eq];exact PN
  obtain ⟨z,hz,Z⟩:=(intMass_pos_iff _ _ _).mp U
  obtain ⟨w,hw,W⟩:=(intMass_pos_iff _ _ _).mp V
  refine ⟨r,⟨fun z hz=>⟨low z hz,high z hz,both z hz⟩,⟨y,hy,Y⟩,⟨x,hx,X⟩,⟨w,hw,W⟩,⟨z,hz,Z⟩⟩,?_,?_,?_⟩
  · exact pal r
  · change intMass S Prod.snd (-r)=intMass S Prod.fst r
    rw [←eq,pal]
  · exact (eq r).symm

/- Any non-diagonal dominant-positive physical displacement whose
axial x profile is palindromic mod p is impossible in a full tiling.
The result holds for arbitrary numbers of projection levels. -/
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem physical_axial_pal_excluded
    (p h:ℕ)(ph:p=2*h+1)(hp:p.Prime)(p2:2<p)
    (S:Finset Cell)(card:S.card=p)(u:Cell)(u2:0≤u.2)(dom:u.2<u.1)
    (d:Disjoint (shift S u) (shift (S.image turn) (-u)))
    (hc:∀z∈shift S u∪shift (S.image turn) (-u),-z∈shift S u∪shift (S.image turn) (-u))
    (FL:∀z∈shift S u,square h z)(FR:∀z∈shift (S.image turn) (-u),square h z)
    (pal:∀r:ZMod p,mass S X (-r)=mass S X r)
    (s a b:Fin p→Bool)(v:Fin p→Cell)
    (F:∀i,copies S (s i) (a i) (b i) (v i)⊆board p)
    (D:∀i j,i≠j→Disjoint (copies S (s i) (a i) (b i) (v i)) (copies S (s j) (a j) (b j) (v j)))
    (C:∀z∈board p,∃i,z∈copies S (s i) (a i) (b i) (v i)):False:=by
  have NE:S.Nonempty:=card_pos.mp (card ▸ hp.pos)
  have bounds(z:Cell)(hz:z∈S):
      -(h:ℤ)+u.2≤z.1∧z.1≤(h:ℤ)-u.1∧
      -(h:ℤ)-u.2≤z.2∧z.2≤(h:ℤ)-u.1:=by
    obtain ⟨A,B⟩:=FL (z+u) (mem_image_of_mem _ hz)
    obtain ⟨E,G⟩:=FR (turn z+(-u)) (mem_image_of_mem _ (mem_image_of_mem _ hz))
    change |z.1+u.1|≤(h:ℤ) at A
    change |z.2+u.2|≤(h:ℤ) at B
    change |-z.2-u.1|≤(h:ℤ) at E
    change |z.1-u.2|≤(h:ℤ) at G
    have A':=abs_le.mp A
    have B':=abs_le.mp B
    have E':=abs_le.mp E
    have G':=abs_le.mp G
    omega
  have pz:(p:ℤ)=2*(h:ℤ)+1:=by exact_mod_cast ph
  have NE0:=NE
  obtain ⟨z,hz⟩:=NE0
  have B:=bounds z hz
  have n:(u.1:ZMod p)≠(u.2:ZMod p):=by
    intro E
    have K:=cast_inj_interval p 0 (2*(h:ℤ)) u.1 u.2 (by omega) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ E
    omega
  have EQmod:∀r:ZMod p,mass S X r=mass S Y r:=by
    have fx:proj (1:ZMod p) 0=X:=by funext z;simp [proj]
    have fy:proj (-(0:ZMod p)) 1=Y:=by funext z;simp [proj]
    have N:proj (1:ZMod p) 0 u≠proj (-0) 1 u:=by rw [fx,fy];exact n
    have P:∀r:ZMod p,mass S (proj (1:ZMod p) 0) (-r)=mass S (proj 1 0) r:=by rw [fx];exact pal
    have T:=physical_projection_transport p hp p2 S u d hc 1 0 N P
    rw [fx,fy] at T
    exact T
  have EQ:∀r:ℤ,intMass S Prod.fst r=intMass S Prod.snd r:=
    exact_equal_hist_of_mod_equal p S Prod.fst Prod.snd (-(h:ℤ)-u.2) ((h:ℤ)-u.1)
      (by omega) (by intro z hz;have B:=bounds z hz;exact ⟨by omega,B.2.1⟩)
      (by intro z hz;exact (bounds z hz).2.2) EQmod
  have PAL:∀r:ℤ,intMass S Prod.fst (-r)=intMass S Prod.fst r:=by
    intro r
    have H:=centered_mod_pal_to_integer (p:=p) (h:=h) ph S Prod.fst
      (by intro z hz;have K:=bounds z hz;exact abs_le.mpr ⟨by omega,by omega⟩)
      (fun r=>(pal r).symm) r
    exact H.symm
  obtain ⟨r,Rect,E1,E2,E3⟩:=equal_pal_rectangle S NE PAL EQ
  have W:=physical_nondiagonal_narrow ph S u (by omega) (by omega) FL FR
  exact equal_boundary_impossible p hp S r Rect W E1 E2 E3 s a b v F D C
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem constant_axial_pal (p h:ℕ)(ph:p=2*h+1)(hp:p.Prime)
    (S:Finset Cell)(card:S.card=p)(u:Cell)(u2:0≤u.2)(dom:u.2<u.1)
    (d:Disjoint (shift S u) (shift (S.image turn) (-u)))
    (hc:∀z∈shift S u∪shift (S.image turn) (-u),-z∈shift S u∪shift (S.image turn) (-u))
    (FL:∀z∈shift S u,square h z)(FR:∀z∈shift (S.image turn) (-u),square h z)
    (nv:¬∃ x∈S,∃ y∈S,X (p:=p) x≠X y):
    ∀r:ZMod p,mass S X (-r)=mass S X r:=by
  have B(z:Cell)(hz:z∈S):|z.1|≤(h:ℤ):=by
    obtain ⟨A,_⟩:=FL (z+u) (mem_image_of_mem _ hz)
    obtain ⟨_,E⟩:=FR (turn z+(-u)) (mem_image_of_mem _ (mem_image_of_mem _ hz))
    change |z.1+u.1|≤(h:ℤ) at A
    change |z.1-u.2|≤(h:ℤ) at E
    have A':=abs_le.mp A
    have E':=abs_le.mp E
    exact abs_le.mpr ⟨by omega,by omega⟩
  obtain ⟨x,hx⟩:=card_pos.mp (card ▸ hp.pos)
  have V(z:Cell)(hz:z∈S):z.1=x.1:=by
    have E:X (p:=p) z=X x:=by by_contra H;exact nv ⟨z,hz,x,hx,H⟩
    exact cast_inj_balanced p h ph _ _ (B z hz) (B x hx) E
  have d':Disjoint (S.image (fun z=>z+u)) ((S.image turn).image (fun z=>z-u)):=by
    simpa [shift,sub_eq_add_neg] using d
  have hc':∀z∈S.image (fun z=>z+u)∪(S.image turn).image (fun z=>z-u),-z∈S.image (fun z=>z+u)∪(S.image turn).image (fun z=>z-u):=by
    simpa [shift,sub_eq_add_neg] using hc
  have first:∑z∈S,z.1=0:=(pair_center_zero S u d' hc').1
  rw [sum_congr rfl V,sum_const,nsmul_eq_mul,card] at first
  have X0:x.1=0:=(mul_eq_zero.mp first).resolve_left (by exact_mod_cast hp.ne_zero)
  have Z(z:Cell)(hz:z∈S):X (p:=p) z=0:=by change (z.1:ZMod p)=0;rw [V z hz,X0,Int.cast_zero]
  intro r
  unfold mass
  congr 1
  ext z
  simp only [mem_filter]
  constructor <;> rintro ⟨hz,E⟩ <;> refine ⟨hz,?_⟩
  · rw [Z z hz] at E ⊢
    simpa using congrArg Neg.neg E
  · rw [Z z hz] at E ⊢
    simpa using congrArg Neg.neg E
def imbalanceSquares {p:ℕ}[NeZero p](d:ZMod p→ZMod p):Finset (ZMod p):=
  (univ.filter (fun z=>d z≠0)).image (fun z=>z^2)

/- A signed odd histogram annihilated by 1,3,5 moments cannot have
between one and three distinct imbalanced squared levels. -/
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem imbalance_support_gt_three (p:ℕ)[NeZero p](hp:p.Prime)(p2:2<p)
    (d:ZMod p→ZMod p)(anti:∀z,d (-z)= -d z)
    (M1:(∑z:ZMod p,z*d z)=0)(M3:(∑z:ZMod p,z^3*d z)=0)(M5:(∑z:ZMod p,z^5*d z)=0)
    (small:(imbalanceSquares d).card≤3):∀z,d z=0:=by
  letI:Fact p.Prime:=⟨hp⟩
  have two:(2:ZMod p)≠0:=by
    intro N
    have H:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp N
    have K:=Nat.le_of_dvd (by decide:0<2) H
    omega
  intro r
  by_contra rn
  have r0:r≠0:=by
    intro E
    subst r
    have H:=anti 0
    rw [neg_zero] at H
    have Z:(2:ZMod p)*d 0=0:=by linear_combination H
    exact rn ((mul_eq_zero.mp Z).resolve_left two)
  have rr:r≠ -r:=by
    intro E
    have H:(2:ZMod p)*r=0:=by linear_combination E
    exact r0 ((mul_eq_zero.mp H).resolve_left two)
  have r2:r^2≠0:=pow_ne_zero _ r0
  let U:=(imbalanceSquares d).erase (r^2)
  have rm:r^2∈imbalanceSquares d:=mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,rn⟩,rfl⟩
  have Ucard:U.card≤2:=by
    unfold U
    rw [card_erase_of_mem rm]
    omega
  have Uno(x:ZMod p)(hx:x∈U):x≠r^2:=(mem_erase.mp hx).1
  obtain ⟨a,b,A,B,cover⟩:∃ a b:ZMod p,a≠r^2∧b≠r^2∧∀x∈U,x=a∨x=b:=by
    by_cases U0:U.card=0
    · refine ⟨0,0,r2.symm,r2.symm,?_⟩
      intro x hx
      rw [card_eq_zero.mp U0] at hx
      exact (notMem_empty x hx).elim
    by_cases U1:U.card=1
    · obtain ⟨a,E⟩:=card_eq_one.mp U1
      refine ⟨a,0,Uno a (E.symm ▸ mem_singleton_self _),r2.symm,?_⟩
      intro x hx
      rw [E,mem_singleton] at hx
      exact Or.inl hx
    have U2:U.card=2:=by omega
    obtain ⟨a,b,ab,E⟩:=card_eq_two.mp U2
    refine ⟨a,b,Uno a (E.symm ▸ mem_insert_self _ _),Uno b (E.symm ▸ mem_insert_of_mem (mem_singleton_self _)),?_⟩
    intro x hx
    rw [E,mem_insert,mem_singleton] at hx
    exact hx
  let W(z:ZMod p):ZMod p:=z*(z^2-a)*(z^2-b)*d z
  have W0:(∑z:ZMod p,W z)=0:=by
    have E(z:ZMod p):W z=z^5*d z-(a+b)*(z^3*d z)+(a*b)*(z*d z):=by unfold W;ring
    simp_rw [E,sum_add_distrib,sum_sub_distrib,←mul_sum,M1,M3,M5,mul_zero,sub_zero,add_zero]
  have V(z:ZMod p)(hz:z≠r)(hn:z≠ -r):W z=0:=by
    by_cases Z:d z=0
    · simp [W,Z]
    have J:z^2≠r^2:=by
      intro E
      have K:(z-r)*(z+r)=0:=by linear_combination E
      rcases mul_eq_zero.mp K with K|K
      · exact hz (sub_eq_zero.mp K)
      · exact hn (eq_neg_of_add_eq_zero_left K)
    have UZ:z^2∈U:=mem_erase.mpr ⟨J,mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,Z⟩,rfl⟩⟩
    rcases cover _ UZ with K|K <;> simp [W,K]
  have H:(∑z∈({r,-r}:Finset (ZMod p)),W z)=∑z:ZMod p,W z:=by
    apply sum_subset (subset_univ _)
    intro z _ hz
    exact V z (fun E=>hz (E.symm ▸ mem_insert_self _ _)) (fun E=>hz (E.symm ▸ mem_insert_of_mem (mem_singleton_self _)))
  rw [←H,sum_insert (by simpa using rr),sum_singleton] at W0
  have Q:(2:ZMod p)*r*(r^2-a)*(r^2-b)*d r=0:=by
    simp [W,anti,neg_sq] at W0
    linear_combination W0
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two r0) (sub_ne_zero.mpr A.symm)) (sub_ne_zero.mpr B.symm)) rn) Q
def histogramImbalanceSquares {p:ℕ}[NeZero p](S:Finset Cell)(f:Cell→ZMod p):Finset (ZMod p):=
  (univ.filter (fun z=>count S f z≠count S f (-z))).image (fun z=>z^2)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem histogram_small_imbalance_pal (p:ℕ)[NeZero p](hp:p.Prime)(p2:2<p)
    (S:Finset Cell)(card:S.card=p)(f:Cell→ZMod p)(vary:∃x∈S,∃y∈S,f x≠f y)
    (M1:(∑z∈S,f z)=0)(M3:(∑z∈S,f z^3)=0)(M5:(∑z∈S,f z^5)=0)
    (small:(histogramImbalanceSquares S f).card≤3):∀z,count S f z=count S f (-z):=by
  have V1:=imbalance_moment S f (fun r=>r) (by intro r;rfl)
  have V3:=imbalance_moment S f (fun r=>r^3) (by intro r;ring)
  have V5:=imbalance_moment S f (fun r=>r^5) (by intro r;ring)
  rw [M1,mul_zero] at V1
  rw [M3,mul_zero] at V3
  rw [M5,mul_zero] at V5
  have H:imbalanceSquares (imbalance S f)⊆histogramImbalanceSquares S f:=by
    intro x hx
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hx
    refine mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    intro E
    exact (mem_filter.mp hz).2 (by simp [imbalance,E])
  exact field_balance_to_count S card f vary
    (imbalance_support_gt_three p hp p2 (imbalance S f) (anti S f) V1 V3 V5 ((card_le_card H).trans small))
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem physical_axial_imbalance_cardinal
    (p h:ℕ)(ph:p=2*h+1)(hp:p.Prime)(p2:2<p)
    (S:Finset Cell)(card:S.card=p)(u:Cell)(u2:0≤u.2)(dom:u.2<u.1)
    (d:Disjoint (shift S u) (shift (S.image turn) (-u)))
    (hc:∀z∈shift S u∪shift (S.image turn) (-u),-z∈shift S u∪shift (S.image turn) (-u))
    (FL:∀z∈shift S u,square h z)(FR:∀z∈shift (S.image turn) (-u),square h z)
    (M1:(∑z∈S,X (p:=p) z)=0)(M3:(∑z∈S,X (p:=p) z^3)=0)(M5:(∑z∈S,X (p:=p) z^5)=0)
    (s a b:Fin p→Bool)(v:Fin p→Cell)
    (F:∀i,copies S (s i) (a i) (b i) (v i)⊆board p)
    (D:∀i j,i≠j→Disjoint (copies S (s i) (a i) (b i) (v i)) (copies S (s j) (a j) (b j) (v j)))
    (C:∀z∈board p,∃i,z∈copies S (s i) (a i) (b i) (v i)):
    letI : NeZero p := ⟨hp.ne_zero⟩
    3<(histogramImbalanceSquares S (X (p:=p))).card:=by
  letI:Fact p.Prime:=⟨hp⟩
  by_contra! small
  apply physical_axial_pal_excluded p h ph hp p2 S card u u2 dom d hc FL FR _ s a b v F D C
  by_cases vary:∃ x∈S,∃y∈S,X (p:=p) x≠X y
  · intro r
    exact (histogram_small_imbalance_pal p hp p2 S card X vary M1 M3 M5 small r).symm
  · exact constant_axial_pal p h ph hp S card u u2 dom d hc FL FR vary

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem histogram_square_range {p:ℕ}[NeZero p](S:Finset Cell)(f:Cell→ZMod p):
    histogramImbalanceSquares S f =
    (((range p).filter (fun r:ℕ=>mass S f r≠mass S f (-(r:ZMod p)))).image (fun r:ℕ=>(r:ZMod p)^2)):=by
  ext r
  constructor
  · intro h
    obtain ⟨z,hz,E⟩:=mem_image.mp h
    refine mem_image.mpr ⟨z.val,mem_filter.mpr ⟨mem_range.mpr z.val_lt,?_⟩,?_⟩
    · rw [ZMod.natCast_zmod_val]
      exact (mem_filter.mp hz).2
    · rwa [ZMod.natCast_zmod_val]
  · intro h
    obtain ⟨n,hn,E⟩:=mem_image.mp h
    exact mem_image.mpr ⟨(n:ZMod p),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hn).2⟩,E⟩

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem exact_OMA_axial_cardinal
    (p h:ℕ)(ph:p=2*h+1)(hp:p.Prime)(p3:3<p)(P:Finset Cell)(card:P.card=p)(c u:Cell)
    (m:Fin p→OMotion)(v:Fin p→Cell)
    (F:∀i,OMA.S_oeis_a363381.copy P (m i) (v i)⊆OMA.S_oeis_a363381.board p)
    (D:∀i j,i≠j→OMA.S_oeis_a363381.copy P (m i) (v i)∩OMA.S_oeis_a363381.copy P (m j) (v j)=∅)
    (C:∀z,z∈OMA.S_oeis_a363381.board p→∃i,z∈OMA.S_oeis_a363381.copy P (m i) (v i))
    (mixs:∃i j,(m i).swap=false∧(m j).swap=true)
    (mixn:∃i j,((m i).negx.xor (m i).negy)=false∧((m j).negx.xor (m j).negy)=true):
    let S:=P.image (fun z=>z-c)
    Disjoint (shift S u) (shift (S.image turn) (-u)) →
    (∀z∈shift S u∪shift (S.image turn) (-u),-z∈shift S u∪shift (S.image turn) (-u)) →
    (∀z∈shift S u,square h z) →
    (∀z∈shift (S.image turn) (-u),square h z) →
    0≤u.2 → u.2<u.1 →
    3 < (((range p).filter (fun r:ℕ=>mass S (X (p:=p)) (r:ZMod p)≠mass S (X (p:=p)) (-(r:ZMod p)))).image (fun r:ℕ=>(r:ZMod p)^2)).card:=by
  dsimp only
  intro d hc FL FR u2 dom
  let S:=P.image (fun z=>z-c)
  have Sc:S.card=p:=by
    unfold S
    rw [card_image_of_injective _ (fun x y E=>sub_left_inj.mp E),card]
  have H:=centered_actual_tiling p P c m v F D C
  obtain ⟨Z,Q4,E4'⟩:=physical_fourth_invariant p h hp p3 S Sc u d hc _ _ H mixs mixn
  have fifth:∑z∈S,X (p:=p) z^5=0:=(physical_axial_fifth_zero p hp (by omega) S u d hc Z Q4 E4').1
  have I:=physical_axial_imbalance_cardinal p h ph hp (by omega) S Sc u u2 dom d hc FL FR Z.1 Z.2.2.2.2.2.1 fifth _ _ _ _ H.1 H.2.1 H.2.2
  letI:Fact p.Prime:=⟨hp⟩
  rw [histogram_square_range] at I
  exact I


set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem projection_moments_imply_radii(p:ℕ)(hp:p.Prime)(p2:2<p)(S:Finset Cell)
    (H:∀a b:ZMod p,∀k:ℕ,k=1∨k=3∨k=5→(∑z∈S,(proj a b z)^k)=0):
    ProjectionRadiiOK p S:=by
  intro a b r c d R0 R1 R2 cover P1 P2
  exact three_radii_balance p hp p2 S (proj a b) r c d R0 R1 R2 cover
    (by simpa using H a b 1 (by decide)) (H a b 3 (by decide)) (H a b 5 (by decide)) P1 P2

noncomputable def axChar {K:Type*}[Field K](S:Finset Cell)(ζ:K)(q neg:Bool):K:=
    ∑z∈S,ζ^(if neg then -axis q z else axis q z)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem board_char {K:Type*}[Field K](p:ℕ)(ζ:K)(q:Bool):
    (∑z∈board p,ζ^axis q z)=(p:K)*(∑i∈range p,ζ^i):=by
  unfold board
  rw [sum_image (by intro a _ b _ E; exact Prod.ext (Int.natCast_inj.mp (congrArg Prod.fst E)) (Int.natCast_inj.mp (congrArg Prod.snd E))),product_eq_sprod,sum_product]
  cases q <;> simp [axis,zpow_natCast,sum_const,nsmul_eq_mul,←mul_sum,mul_comm] <;> rw [←sum_mul]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem tile_char {K:Type*}[Field K](S:Finset Cell)(ζ:K)(Z:ζ≠0)(q s a b:Bool)(v:Cell):
    (∑z∈copies S s a b v,ζ^axis q z)=axChar S ζ (s.xor q) (if q then b else a)*ζ^axis q v:=by
  unfold copies axChar
  rw [sum_image (fun _ _ _ _ H=>mv_add_injective s a b v H),sum_mul]
  apply sum_congr rfl
  intro z _
  rw [axis_add,zpow_add₀ Z,mv_axis]

/- Whole axial profiles have no common reciprocal root at any
nonzero evaluation where the board's geometric sum is nonzero.
Unlike the boundary gate, this uses all source cells. -/
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem whole_axial_root_excludes {K:Type*}[Field K]
    (p:ℕ)(ζ:K)(Z:ζ≠0)(char:(p:K)≠0)(geom:(∑i∈range p,ζ^i)≠0)(S:Finset Cell)
    (roots:∀q neg:Bool,axChar S ζ q neg=0)
    (s a b:Fin p→Bool)(v:Fin p→Cell)
    (F:∀i,copies S (s i) (a i) (b i) (v i)⊆board p)
    (D:∀i j,i≠j→Disjoint (copies S (s i) (a i) (b i) (v i)) (copies S (s j) (a j) (b j) (v j)))
    (C:∀z∈board p,∃i,z∈copies S (s i) (a i) (b i) (v i)):False:=by
  have P:=partition_sum (fun i=>copies S (s i) (a i) (b i) (v i)) F D C (fun z=>ζ^axis false z)
  simp_rw [board_char p ζ false,tile_char S ζ Z,roots,zero_mul,sum_const,nsmul_zero] at P
  exact mul_ne_zero char geom P
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem exact_OMA_field_axial_gate
    (p:ℕ)(P:Finset Cell)(c:Cell)
    (m:Fin p→OMotion)(v:Fin p→Cell)
    (F:∀i,OMA.S_oeis_a363381.copy P (m i) (v i)⊆OMA.S_oeis_a363381.board p)
    (D:∀i j,i≠j→OMA.S_oeis_a363381.copy P (m i) (v i)∩OMA.S_oeis_a363381.copy P (m j) (v j)=∅)
    (C:∀z,z∈OMA.S_oeis_a363381.board p→∃i,z∈OMA.S_oeis_a363381.copy P (m i) (v i))
    (K:Type*)[Field K](χ:(p:K)≠0)(ζ:K)(Z:ζ≠0)(R:ζ^p≠1):
    let S:=P.image (fun z=>z-c)
    ∃q n:Bool,axChar S ζ q n≠0:=by
  dsimp only
  by_contra! R'
  let S:=P.image (fun z=>z-c)
  have geom:(∑i∈range p,ζ^i)≠0:=by
    intro E
    have H:=geom_sum_mul ζ p
    rw [E,zero_mul] at H
    exact R (sub_eq_zero.mp H.symm)
  have T:=centered_actual_tiling p P c m v F D C
  exact whole_axial_root_excludes p ζ Z χ geom S R' _ _ _ _ T.1 T.2.1 T.2.2
end CompactProjection1771

open OMA.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem OMA.solution : OMA.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hp P card m v F D C c u h ph p3
  dsimp only
  intro pd hc BF BG mixs mixn
  have Qt:CompactProjection1771.turn=(fun z:OMA.S_oeis_a363381.Cell=>(-z.2,z.1)):=rfl
  have pd':Disjoint (CompactProjection1771.shift (P.image (fun z=>z-c)) u)
    (CompactProjection1771.shift ((P.image (fun z=>z-c)).image CompactProjection1771.turn) (-u)):=by
    simpa only [CompactProjection1771.shift,Qt,sub_eq_add_neg] using pd
  have hc':∀z∈CompactProjection1771.shift (P.image (fun z=>z-c)) u∪
    CompactProjection1771.shift ((P.image (fun z=>z-c)).image CompactProjection1771.turn) (-u),
      -z∈CompactProjection1771.shift (P.image (fun z=>z-c)) u∪
      CompactProjection1771.shift ((P.image (fun z=>z-c)).image CompactProjection1771.turn) (-u):=by
    simpa only [CompactProjection1771.shift,Qt,sub_eq_add_neg] using hc
  refine ⟨CompactProjection1771.exact_OMA_projection_moments p h hp p3 P card c u m v F D C mixs mixn pd' hc',?_,?_⟩
  · intro u2 dom
    have FL:∀z∈CompactProjection1771.shift (P.image (fun z=>z-c)) u,CompactProjection1771.square h z:=BF
    have FR:∀z∈CompactProjection1771.shift ((P.image (fun z=>z-c)).image CompactProjection1771.turn) (-u),CompactProjection1771.square h z:=by
      simpa only [CompactProjection1771.shift,Qt,sub_eq_add_neg,CompactProjection1771.square] using BG
    have E:=CompactProjection1771.exact_OMA_axial_cardinal p h ph hp p3 P card c u m v F D C mixs mixn pd' hc' FL FR u2 dom
    convert E using 1
    apply congrArg Finset.card
    ext r
    simp only [Finset.mem_image,Finset.mem_filter,CompactProjection1771.mass,CompactProjection1771.proj,CompactProjection1771.X,one_mul,zero_mul,add_zero]
    constructor
    · rintro ⟨a,ha,hr⟩
      exact ⟨a,Finset.mem_filter.mpr ha,hr⟩
    · rintro ⟨a,ha,hr⟩
      exact ⟨a,Finset.mem_filter.mp ha,hr⟩

  · intro K inst pc ζ Z R
    exact CompactProjection1771.exact_OMA_field_axial_gate p P c m v F D C K pc ζ Z R
