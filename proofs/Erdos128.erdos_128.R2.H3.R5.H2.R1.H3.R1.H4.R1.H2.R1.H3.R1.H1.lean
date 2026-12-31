import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
import Mathlib
/-!
# Actual low-neighbour H9 profile
The thirteen zero/deficient-site cases are discharged by exact local
certificates, paired-cube and circular graph homomorphisms, and the
checked near-pentagon weighted theorem. Arbitrary real weights, including
irrational and zero occupancies, are permitted. The inherited profile is
the exact accepted H9 stationary split.
Credit @damred for the modular H9 certificates and @planet-poler-egion for
the merged expansion parent. The exact inlined paired-shore proof is
credited to @gaogentleman-beep, Javier Núñez Gallego-Albertos and
@Brian-Otten; existing on-main Andrasfai theorem as credited in its source.
No claim of unrestricted #128 or first publication priority.
-/

/- Module H14MomentSound -/
section
/- An integer coefficient checker can certify nonnegative quadratic inequalities on a simplex.
Arrays below use twice the symmetric polynomial matrix, avoiding any division in coefficient tests. -/
namespace H14Moment
open Finset
variable {n:ℕ}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Vec (n:ℕ):=Fin n→ℤ
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Mat (n:ℕ):=Fin n→ Fin n→ℤ
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def lval (a:Vec n)(w:Fin n→ℝ):ℝ:=∑i,(a i:ℝ)*w i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def qval (A:Mat n)(w:Fin n→ℝ):ℝ:=∑i,∑j,(A i j:ℝ)*w i*w j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def out (a b:Vec n):Mat n:=fun i j=> a i*b j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def sym (a b:Vec n):Mat n:=fun i j=> a i*b j+a j*b i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem valAdd (A B:Mat n)(w:Fin n→ℝ):
 qval (fun i j=> A i j+B i j) w=qval A w+qval B w:=by
 simp [qval,add_mul,sum_add_distrib]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem valScale (a:ℤ)(A:Mat n)(w:Fin n→ℝ):
 qval (fun i j=> a*A i j) w=(a:ℝ)*qval A w:=by
 simp only [qval,Int.cast_mul,Finset.mul_sum]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem valOut (a b:Vec n)(w:Fin n→ℝ):qval (out a b) w=lval a w*lval b w:=by
 unfold qval out lval
 rw[Finset.sum_mul]
 apply sum_congr rfl;intro i _;rw[Finset.mul_sum];apply sum_congr rfl;intro j _;push_cast;ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem valSym (a b:Vec n)(w:Fin n→ℝ):
 qval (sym a b) w=2*lval a w*lval b w:=by
 have h:sym a b=fun i j=> out a b i j+out b a i j:=by funext i j;simp [out,sym,mul_comm]
 rw[h,valAdd,valOut,valOut];ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem valMono (A B:Mat n)(w:Fin n→ℝ)(h:∀i j,A i j≤ B i j)(hw:∀i,0≤ w i):
 qval A w≤ qval B w:=by
 apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h i j) (hw i)) (hw j)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def lsum {K:Type} (t:List K)(g:K→ Vec n):Vec n:=fun i=>(t.map (fun k=> g k i)).sum
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def qsum {K:Type} (t:List K)(g:K→ Mat n):Mat n:=fun i j=>(t.map (fun k=> g k i j)).sum
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem qsumEval {K:Type}(t:List K)(g:K→ Mat n)(w:Fin n→ℝ):
 qval (qsum t g) w=(t.map fun k=> qval (g k) w).sum:=by
 induction t with
 | nil => simp [qsum,qval]
 | cons x t ih =>
   have h:qsum (x::t) g=fun i j=> g x i j+qsum t g i j:=by rfl
   rw[h,valAdd,ih];rfl
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem lsumEval {K:Type}(t:List K)(g:K→ Vec n)(w:Fin n→ℝ):
 lval (lsum t g) w=(t.map fun k=> lval (g k) w).sum:=by
 induction t with
 | nil => simp [lsum,lval]
 | cons x t ih =>
   have h:lval (lsum (x::t) g) w=lval (g x) w+lval (lsum t g) w:=by
    simp [lsum,lval,add_mul,sum_add_distrib]
   rw[h,ih];rfl
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem capProof (D:ℕ)(d0:0< D)(S U:Vec n)(w:Fin n→ℝ)(hw:∀i,0≤ w i)
 (U0:0≤ lval U w)(h:∀i,2*((D:ℤ)*S i+U i)≤ D):
 2*lval S w ≤ ∑i,w i:=by
 have pt (i):2*((D:ℝ)*(S i:ℝ)+U i)*w i≤(D:ℝ)*w i:=by
  apply mul_le_mul_of_nonneg_right _ (hw i);exact_mod_cast h i
 have su:=sum_le_sum (s:=univ) (fun i _=> pt i)
 have eq: (∑i,2*((D:ℝ)*(S i:ℝ)+U i)*w i)=2*D*lval S w+2*lval U w:=by
  simp only [lval,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;ring
 rw[eq,←mul_sum] at su
 have pos:0<(D:ℝ):=by exact_mod_cast d0
 by_contra! bad;nlinarith [mul_pos pos (sub_pos.mpr bad)]
end H14Moment
end

/- Module H14FillSound -/
section
namespace H14Moment
open Finset
variable {n:ℕ}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Wt (n:ℕ):=Fin n→ℝ
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def form (A:Mat n)(x y:Wt n):ℝ:=∑i,∑j,(A i j:ℝ)*x i*y j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def dotA (A:Mat n)(k:Fin n)(x:Wt n):ℝ:=∑j,(A k j:ℝ)*x j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def spike (k:Fin n)(t:ℝ):Wt n:=fun i=> if i=k then t else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem formSwap (A:Mat n)(s:∀i j,A i j=A j i)(x y:Wt n):form A x y=form A y x:=by
 unfold form;rw[sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw[s j i];ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem formAddL (A:Mat n)(x y z:Wt n):form A (fun i=> x i+y i) z=form A x z+form A y z:=by
 simp [form,mul_add,add_mul,sum_add_distrib]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem formAddR (A:Mat n)(x y z:Wt n):form A x (fun i=> y i+z i)=form A x y+form A x z:=by
 simp [form,mul_add,sum_add_distrib]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem formSpike (A:Mat n)(k:Fin n)(t:ℝ)(y:Wt n):form A (spike k t) y=t*dotA A k y:=by
 unfold form spike dotA
 rw[Finset.sum_eq_single k]
 · simp only[ite_true,mul_sum];apply sum_congr rfl;intro j _;ring
 · intro i _ ne;simp [ne]
 · simp
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem dotSpike (A:Mat n)(k:Fin n)(t:ℝ):dotA A k (spike k t)=(A k k:ℝ)*t:=by
 simp [dotA,spike,mul_ite]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem quadraticFill (A:Mat n)(sy:∀i j,A i j=A j i)(k:Fin n)(kk:A k k=0)(t:ℝ)(x:Wt n):
 qval A (fun i=> x i+spike k t i)=qval A x+2*t*dotA A k x:=by
 change form A (fun i=> x i+spike k t i) (fun i=> x i+spike k t i)=form A x x+_
 rw[formAddL,formAddR,formAddR,formSwap A sy x (spike k t),formSpike,formSpike,dotSpike,kk]
 simp;ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def indicator (S:Finset (Fin n)):Vec n:=fun i=> if i∈S then 1 else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def restrict (S:Finset (Fin n))(w:Wt n):Wt n:=fun i=> if i∈S then w i else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma indicatorL (S:Finset (Fin n))(w:Wt n):
 lval (indicator S) w=∑i,restrict S w i:=by simp [lval,indicator,restrict,ite_mul]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def masked (A:Mat n)(S:Finset (Fin n)):Mat n:=fun i j=> if i∈S ∧ j∈S then A i j else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma maskQ (A:Mat n)(S:Finset (Fin n))(w:Wt n):qval (masked A S) w=qval A (restrict S w):=by
 unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 by_cases a:i∈S <;> by_cases b:j∈S <;> simp [masked,restrict,a,b]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def nbrMask (A:Mat n)(k:Fin n)(S:Finset (Fin n)):Vec n:=fun j=> if j∈S then A k j else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma nbrL (A:Mat n)(k:Fin n)(S:Finset (Fin n))(w:Wt n):
 lval (nbrMask A k S) w=dotA A k (restrict S w):=by
 unfold lval dotA;apply sum_congr rfl;intro j _;by_cases b:j∈S <;> simp [nbrMask,restrict,b]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def cand (A:Mat n)(k:Fin n)(S:Finset (Fin n)):Mat n:=
 fun i j=> 2*masked A S i j+sym (fun _=>1) (nbrMask A k S) i j+(-2)*sym (indicator S) (nbrMask A k S) i j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def fillWeight (k:Fin n)(S:Finset (Fin n))(w:Wt n):Wt n:=
 fun i=> restrict S w i+spike k ((∑j,w j)/2-lval (indicator S) w) i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem costFill (A:Mat n)(sy:∀i j,A i j=A j i)(k:Fin n)(hkk:A k k=0)(S:Finset (Fin n))(w:Wt n):
 qval (cand A k S) w=2*qval A (fillWeight k S w):=by
 unfold cand fillWeight
 rw[valAdd,valAdd,valScale,valScale,valSym,valSym,maskQ,nbrL,quadraticFill A sy k hkk]
 simp only[lval,Int.cast_one,one_mul,Int.cast_ofNat,Int.cast_neg];ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem capsFill (k:Fin n)(S:Finset (Fin n))(notin:k∉S)(w:Wt n)(w0:∀i,0≤ w i)
 (lo:2*lval (indicator S) w≤∑i,w i)(hi:(∑i,w i)≤2*(lval (indicator S) w+w k)):
 (∀i,0≤ fillWeight k S w i ∧ fillWeight k S w i≤ w i) ∧ (∑i,fillWeight k S w i)=(∑i,w i)/2:=by
 constructor
 · intro i;by_cases e:i=k
   · subst i;simp [fillWeight,restrict,spike,notin];constructor <;> linarith
   · by_cases s:i∈S <;> simp [fillWeight,restrict,spike,e,s,w0]
 · simp only[fillWeight,sum_add_distrib,spike,Finset.sum_ite_eq',Finset.mem_univ,if_true]
   rw[←indicatorL];ring
end H14Moment
end

/- Module H14LeafSound -/
section
namespace H14Moment
open Finset
variable {n:ℕ}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev totalW (w:Wt n):ℝ:=∑i,w i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def normMat (n:ℕ):Mat n:=fun _ _=>1
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem valNorm (w:Wt n):qval (normMat n) w=(totalW w)^2:=by
 have eq:normMat n=out (fun _=>1) (fun _=>1):=by funext i j;rfl
 rw[eq,valOut];simp [lval,pow_two]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cubeContradiction {g:Vec n}(w:Wt n)(hw:∀i,0≤ w i)(pos:0< lval g w)(neg:∀i,g i≤0):False:=by
 have h:lval g w≤0:=by apply sum_nonpos;intro i _;exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg i) (hw i)
 exact (not_lt_of_ge h) pos
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Pivot (n:ℕ) where
 s:Finset (Fin n)
 k:Fin n
 m:ℕ
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def feasible (w:Wt n)(p:Pivot n):Prop:=p.k∉p.s ∧ 2*lval (indicator p.s) w≤ totalW w ∧ totalW w≤2*(lval (indicator p.s) w + w p.k)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def folded (A:Mat n)(l:List (Pivot n))(P:Mat n):Mat n:=fun i j=> qsum l (fun p u v=>(p.m:ℤ)*cand A p.k p.s u v) i j+P i j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pivSum (A:Mat n)(w:Wt n)(l:List (Pivot n)):
 qval (qsum l (fun p u v=>(p.m:ℤ)*cand A p.k p.s u v)) w=
 (l.map fun p=>(p.m:ℝ)*qval (cand A p.k p.s) w).sum:=by
 rw[qsumEval];congr 1;apply List.map_congr_left;intro p _;rw[valScale];norm_cast
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma sumBelow (F:Pivot n→ℝ)(l:List (Pivot n))(t:ℝ)
 (ne:l≠[])(mp:∀p∈l,0< p.m)(hs:∀p∈l,t< F p):
 ((l.map Pivot.m).sum:ℝ)*t < (l.map (fun p=>(p.m:ℝ)*F p)).sum:=by
 induction l with
 | nil => exact False.elim (ne rfl)
 | cons p l ih =>
  have hp:(p.m:ℝ)*t< p.m*F p:=mul_lt_mul_of_pos_left (hs p (by simp)) (by exact_mod_cast mp p (by simp))
  cases l with
  | nil => simpa using hp
  | cons q l =>
    have tail:=ih (by simp) (fun x mem=> mp x (List.mem_cons_of_mem _ mem)) (fun x mem=> hs x (List.mem_cons_of_mem _ mem))
    simp only[List.map_cons,List.sum_cons,Nat.cast_add]at *;nlinarith
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem leafSound (A:Mat n)(symm:∀i j,A i j=A j i)(loop:∀i,A i i=0)(w:Wt n)(hw:∀i,0≤ w i)
 (l:List (Pivot n))(P:Mat n)(ok:∀p∈l,feasible w p)(Ppos:0≤ qval P w)(ne:l≠[])(mp:∀p∈l,0< p.m)
 (lim:∀i j,25*folded A l P i j ≤ (2*((l.map Pivot.m).sum:ℤ))*normMat n i j):
 ∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2:=by
 have cert:=valMono (fun i j=>25*folded A l P i j) (fun i j=>(2*((l.map Pivot.m).sum:ℤ))*normMat n i j) w lim hw
 rw[valScale,valScale,valNorm]at cert;unfold folded at cert;rw[valAdd,pivSum]at cert
 by_contra! h
 have bad (p)(mem:p∈l): (totalW w)^2/25*2< qval (cand A p.k p.s) w:=by
   obtain ⟨ni,lo,hi⟩:=ok p mem
   obtain ⟨caps,sz⟩:=capsFill p.k p.s ni w hw lo hi
   have u:=h _ caps sz
   rw[costFill A symm _ (loop _)];linarith
 have u:=sumBelow (fun p=> qval (cand A p.k p.s) w) l ((totalW w)^2/25*2) ne mp bad
 simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at cert
 nlinarith only [cert,u,Ppos]
end H14Moment
end

/- Module ErdosH9TypedCore25 -/
section
/- Typed H9 certificates. Numerical entries alone can never assert a half:
`close` verifies actual physical pivots and nonnegative products on the specified
polyhedral cell of the original 13-site graph. No external verifier is trusted. -/
namespace ErdosH9TypedCore25
open Finset H14Moment
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Site:=Fin 13
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Vector:=Array ℤ
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev PairTerm:=ℕ×ℕ×ℕ
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev SquareTerm:=ℕ×ℕ
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev RawPivot:=ℕ×ℕ×ℕ
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Cell where
 vecs:Array Vector
 terms:List PairTerm
 squares:List SquareTerm
 piv:List RawPivot

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def graph:Mat 13:=fun i j=> if ((#[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63]:Array ℕ)[i.val]?.getD 0).testBit j.val then 1 else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def row (c:Cell)(h:ℕ):Vec 13:=fun i=>((c.vecs[h]?.getD #[])[i.val]?.getD 0)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def sites (s:ℕ):Finset Site:=univ.filter fun i=> s.testBit i.val
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def point (p:RawPivot):Site:=⟨p.2.1%13,Nat.mod_lt _ (by decide)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def pivot (p:RawPivot):Pivot 13:=⟨sites p.1,point p,5000*p.2.2⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def product (c:Cell)(t:PairTerm):Mat 13:=fun i j=>(t.2.2:ℤ)*sym (row c t.1) (row c t.2.1) i j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def square (c:Cell)(t:SquareTerm):Mat 13:=fun i j=>(t.2:ℤ)*sym (row c t.1) (row c t.1) i j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def residual (c:Cell):Mat 13:=fun i j=> qsum c.terms (product c) i j+qsum c.squares (square c) i j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Domain (c:Cell)(w:Wt 13):Prop:=
 (∀ t∈c.terms,0≤ lval (row c t.1) w ∧ 0≤ lval (row c t.2.1) w) ∧
 ∀ p∈c.piv,2*lval (indicator (sites p.1)) w≤ totalW w ∧ totalW w≤2*(lval (indicator (sites p.1)) w+w (point p))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Valid (c:Cell):Prop:=c.piv≠[] ∧ (∀p∈c.piv,point p∉sites p.1 ∧ 0< p.2.2) ∧
 ∀i j,25*folded graph (c.piv.map pivot) (residual c) i j≤(2*(((c.piv.map pivot).map Pivot.m).sum:ℤ))*normMat 13 i j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (c:Cell):Decidable (Valid c):=by unfold Valid;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem close (c:Cell)(v:Valid c)(w:Wt 13)(nn:∀i,0≤ w i)(zone:Domain c w):
 ∃x:Wt 13,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval graph x≤(totalW w)^2:=by
 have p0:0≤ qval (qsum c.terms (product c)) w:=by
  rw[qsumEval];apply List.sum_nonneg;intro q hq;obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hq
  unfold product;rw[valScale,valSym];obtain ⟨l,r⟩:=zone.1 t ht;positivity
 have s0:0≤ qval (qsum c.squares (square c)) w:=by
  rw[qsumEval];apply List.sum_nonneg;intro q hq;obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hq
  unfold square;rw[valScale,valSym];have z:=sq_nonneg (lval (row c t.1) w)
  exact mul_nonneg (by positivity) (by nlinarith only[z])
 apply leafSound graph (by decide +kernel) (by decide +kernel) w nn (c.piv.map pivot) (residual c) _ _ _ _ v.2.2
 · intro p hp;obtain ⟨e,he,rfl⟩:=List.mem_map.mp hp;exact ⟨(v.2.1 e he).1,zone.2 e he⟩
 · unfold ErdosH9TypedCore25.residual;rw[valAdd];exact add_nonneg p0 s0
 · simpa only[ne_eq,List.map_eq_nil_iff]using v.1
 · intro p hp;obtain ⟨e,he,rfl⟩:=List.mem_map.mp hp;exact Nat.mul_pos (by decide) (v.2.1 e he).2
end ErdosH9TypedCore25
end

/- Module H14Packet -/
section
namespace H14Packet
open Finset H14Moment
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Desc:=ℤ×ℕ×ℤ×ℕ
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Rows:=Array Desc
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def bits (m:ℕ)(i:Fin 14):ℤ:=if m.testBit i.val then 1 else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def sites (m:ℕ):Finset (Fin 14):=univ.filter fun i=> m.testBit i.val
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def vec (d:Desc):Vec 14:=fun i=> d.1*bits d.2.1 i+d.2.2.1*bits d.2.2.2 i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def flip (d:Desc):Desc:=(-d.1,d.2.1,-d.2.2.1,d.2.2.2)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def row (L:Rows)(k:ℕ):Vec 14:=vec (L[k]?.getD (0,0,0,0))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Zone (L:Rows)(w:Wt 14):Prop:=∀d∈L,0≤ lval (vec d) w
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowPos {L:Rows}{w:Wt 14}(h:Zone L w)(k:ℕ):0≤ lval (row L k) w:=by
 cases a:L[k]? with
 | none=> simp [row,a,lval,vec]
 | some d=> simpa [row,a] using h d (Array.mem_of_getElem? a)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem flipVal (d:Desc)(w:Wt 14):lval (vec (flip d)) w= -lval (vec d) w:=by
 unfold lval;rw[←sum_neg_distrib];apply sum_congr rfl;intro i _
 simp only[vec,flip,Int.cast_add,Int.cast_mul,Int.cast_neg];ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem zonePush {L:Rows}{w:Wt 14}(h:Zone L w)(d:Desc)(ok:0≤ lval (vec d) w):Zone (L.push d) w:=by
 intro e he;rcases Array.mem_push.mp he with h'|rfl
 · exact h e h'
 · exact ok
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def graph :Mat 14:=fun i j=> if i.val=j.val then 0 else
 let v:=max i.val j.val; if Nat.testBit 468884201944595128743211008 (v*(v-1)/2+min i.val j.val) then 1 else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Choice where
 s:ℕ
 k:Fin 14
 m:ℕ
 lo:ℕ
 D:ℕ
 hi:ℕ
 E:ℕ
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def asP (e:Choice):Pivot 14:=⟨sites e.s,e.k,e.m⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Mult:=ℕ×ℕ×ℕ
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Data where
 entries:List Choice
 mult:List Mult
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def combination (L:Rows)(mult:List Mult):Mat 14:=qsum mult (fun t i j=>(2*(t.2.2:ℤ))*sym (row L t.1) (row L t.2.1) i j)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def capOK (L:Rows)(e:Choice):Prop:=e.k∉(asP e).s ∧ 0< e.m ∧ 0< e.D ∧ 0< e.E ∧
 (∀i,2*((e.D:ℤ)*indicator (asP e).s i+row L e.lo i)≤ e.D) ∧
 (∀i,2*((e.E:ℤ)*indicator (insert e.k (asP e).s)ᶜ i+row L e.hi i)≤ e.E)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (L:Rows)(e:Choice):Decidable (capOK L e):=by unfold capOK;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem symmetric:∀i j,graph i j=graph j i:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem noLoops:∀i,graph i i=0:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem capsBoth (L:Rows)(w:Wt 14)(hw:∀i,0≤ w i)(zone:∀j,0≤ lval (row L j) w)(e:Choice)(h:capOK L e):feasible w (asP e):=by
 obtain ⟨out,_,dl,dh,gl,gh⟩:=h
 have a:=capProof e.D dl (indicator (asP e).s) (row L e.lo) w hw (zone _) gl
 have b:=capProof e.E dh (indicator (insert e.k (asP e).s)ᶜ) (row L e.hi) w hw (zone _) gh
 have poles (i:Fin 14):((indicator (asP e).s i:ℤ):ℝ)*w i+((indicator (insert e.k (asP e).s)ᶜ i:ℤ):ℝ)*w i+(if i=e.k then w i else 0)=w i:=by
   by_cases eq:i=e.k
   · subst i;simp[indicator,out]
   · by_cases inside:i∈(asP e).s <;> simp[indicator,eq,inside]
 have sumPoles:=sum_congr (s₁:=univ) rfl (fun i _=> poles i)
 simp only[sum_add_distrib,sum_ite_eq',mem_univ,if_true]at sumPoles
 change lval (indicator (asP e).s) w+lval (indicator (insert e.k (asP e).s)ᶜ) w+w e.k=totalW w at sumPoles
 exact ⟨out,a,by change totalW w≤2*(lval (indicator (asP e).s) w+w e.k);linarith only[b,sumPoles]⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Valid (L:Rows)(d:Data):Prop:=
 d.entries.all (fun e=> decide (capOK L e))=true ∧ 0< d.entries.length ∧
 ∀i j,25*folded graph (d.entries.map asP) (combination L d.mult) i j≤
  (2*(((d.entries.map asP).map Pivot.m).sum:ℤ))*normMat 14 i j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (L:Rows)(d:Data):Decidable (Valid L d):=by unfold Valid;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Conclusion (w:Wt 14):Prop:= ∃x:Wt 14,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval graph x≤(totalW w)^2
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem dataSound (L:Rows)(d:Data)(v:Valid L d)(w:Wt 14)(hw:∀i,0≤ w i)(zone:Zone L w):Conclusion w:=by
 obtain ⟨capData,ne,concreteMatrix⟩:=v
 have rpos:=rowPos zone
 have good (e:Choice)(mem:e∈d.entries):capOK L e:=of_decide_eq_true ((List.all_eq_true.mp capData) e mem)
 have ok (p:Pivot 14)(mem:p∈d.entries.map asP):feasible w p:=by obtain ⟨e,he,rfl⟩:=List.mem_map.mp mem;exact capsBoth L w hw rpos e (good e he)
 have mp (p:Pivot 14)(mem:p∈d.entries.map asP):0< p.m:=by obtain ⟨e,he,rfl⟩:=List.mem_map.mp mem;exact (good e he).2.1
 have pos:0≤ qval (combination L d.mult) w:=by
   unfold combination;rw[qsumEval];apply List.sum_nonneg;intro x hx
   obtain ⟨t,_,rfl⟩:=List.mem_map.mp hx
   rw[valScale,valSym];exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) (rpos t.1)) (rpos t.2.1))
 have nn:d.entries.map asP≠[]:=by intro he;have:=congrArg List.length he;simp_all
 exact leafSound graph symmetric noLoops w hw _ _ ok pos nn mp concreteMatrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
inductive Tree where
 | leaf (d:Data)
 | cut (s:Desc)(left right:Tree)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Check (L:Rows):Tree→ Bool
 | .leaf d=> decide (Valid L d)
 | .cut s l r=> Check (L.push s) l && Check (L.push (flip s)) r
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeSound (t:Tree)(L:Rows)(test:Check L t=true)(w:Wt 14)(hw:∀i,0≤ w i)(hz:Zone L w):Conclusion w:=by
 induction t generalizing L with
 | leaf d=> exact dataSound L d (of_decide_eq_true test) w hw hz
 | cut s l r il ir=>
   obtain ⟨pl,pr⟩:=Bool.and_eq_true_iff.mp test
   by_cases h:0≤ lval (vec s) w
   · exact il _ pl (zonePush hz s h)
   · exact ir _ pr (zonePush hz (flip s) (by rw[flipVal];linarith))
end H14Packet
end

/- Module H14Detailed -/
section
namespace H14Detailed
open Finset H14Moment H14Packet
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Term:=ℕ×ℕ
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Cap where
 D:ℕ
 v:List Term
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Choice where
 s:ℕ
 k:Fin 14
 m:ℕ
 lo:Cap
 hi:Cap
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def pivot (e:Choice):Pivot 14:=⟨sites e.s,e.k,e.m⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def dualVec (R:ℕ→ Vec 14)(v:List Term):Vec 14:=lsum v fun t i=>(t.2:ℤ)*R t.1 i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem lscale (a:ℤ)(v:Vec 14)(w:Wt 14):lval (fun i=> a*v i) w=(a:ℝ)*lval v w:=by
 simp[lval,mul_sum,mul_assoc]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem dualNonneg (R:ℕ→ Vec 14)(v:List Term)(w:Wt 14)(h:∀j,0≤ lval (R j) w):0≤ lval (dualVec R v) w:=by
 unfold dualVec;rw[lsumEval];apply List.sum_nonneg;intro a ha
 obtain ⟨t,_,rfl⟩:=List.mem_map.mp ha;rw[lscale];exact mul_nonneg (by positivity) (h t.1)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def capOK (R:ℕ→ Vec 14)(S:Finset (Fin 14))(e:Cap):Prop:=0< e.D ∧ ∀i,2*((e.D:ℤ)*indicator S i+dualVec R e.v i)≤ e.D
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (R:ℕ→ Vec 14)(S:Finset (Fin 14))(e:Cap):Decidable (capOK R S e):=by unfold capOK;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def feasibleOK (R:ℕ→ Vec 14)(e:Choice):Prop:=e.k∉(pivot e).s ∧ 0< e.m ∧ capOK R (pivot e).s e.lo ∧ capOK R (insert e.k (pivot e).s)ᶜ e.hi
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (R:ℕ→ Vec 14)(e:Choice):Decidable (feasibleOK R e):=by unfold feasibleOK;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem ofCap (R:ℕ→ Vec 14)(S:Finset (Fin 14))(c:Cap)(w:Wt 14)(hw:∀i,0≤ w i)(h:∀j,0≤ lval (R j) w)(hc:capOK R S c):
 2*lval (indicator S) w≤ totalW w:=capProof c.D hc.1 _ _ w hw (dualNonneg R c.v w h) hc.2
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem ofFeasible (R:ℕ→ Vec 14)(e:Choice)(w:Wt 14)(hw:∀i,0≤ w i)(h:∀j,0≤ lval (R j) w)(hc:feasibleOK R e):feasible w (pivot e):=by
 obtain ⟨out,_,lo,hi⟩:=hc
 have a:=ofCap R _ e.lo w hw h lo
 have b:=ofCap R _ e.hi w hw h hi
 have poles (i:Fin 14):((indicator (pivot e).s i:ℤ):ℝ)*w i+((indicator (insert e.k (pivot e).s)ᶜ i:ℤ):ℝ)*w i+(if i=e.k then w i else 0)=w i:=by
   by_cases eq:i=e.k
   · subst i;simp[indicator,out]
   · by_cases inside:i∈(pivot e).s <;> simp[indicator,eq,inside]
 have sumPoles:=sum_congr (s₁:=univ) rfl (fun i _=> poles i)
 simp only[sum_add_distrib,sum_ite_eq',mem_univ,if_true]at sumPoles
 change lval (indicator (pivot e).s) w+lval (indicator (insert e.k (pivot e).s)ᶜ) w+w e.k=totalW w at sumPoles
 exact ⟨out,a,by change totalW w≤2*(lval (indicator (pivot e).s) w+w e.k);linarith only[b,sumPoles]⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def role (s:ℕ)(i:Fin 14):ℕ:=(s/5^i.val)%5
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def defect (s:ℕ):Mat 14:=fun i j=> if (role s i+1)%5=role s j ∨ (role s j+1)%5=role s i then 0 else graph i j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def pen (s:ℕ):Mat 14:=fun i j=>40000*defect s i j+(-2)*normMat 14 i j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def sepVec (s:Array ℤ):Vec 14:=fun i=> s[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
inductive Atom where
 | product (i j:ℕ)
 | square (s:Array ℤ)
 | five (roles:ℕ)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def source (R:ℕ→ Vec 14):Atom→ Mat 14
 | .product i j=> sym (R i) (R j)
 | .square s=> sym (sepVec s) (sepVec s)
 | .five s=> pen s
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Far (w:Wt 14):Prop:=∀s:ℕ,0≤ qval (pen s) w
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sourceNonneg (R:ℕ→ Vec 14)(w:Wt 14)(h:∀i,0≤ lval (R i) w)(f:Far w)(a:Atom):0≤ qval (source R a) w:=by
 cases a with
 | product i j=> rw[source,valSym];exact mul_nonneg (mul_nonneg (by norm_num) (h i)) (h j)
 | square s=> rw[source,valSym];nlinarith only[sq_nonneg (lval (sepVec s) w)]
 | five s=> exact f s
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Data where
 h:List Choice
 r:List (Atom×ℕ)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def combo (R:ℕ→ Vec 14)(v:List (Atom×ℕ)):Mat 14:=qsum v fun t i j=>(2*(t.2:ℤ))*source R t.1 i j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Valid (R:ℕ→ Vec 14)(d:Data):Prop:=
 d.h.all (fun e=> decide (feasibleOK R e))=true ∧ 0< d.h.length ∧
 ∀i j,25*folded graph (d.h.map pivot) (combo R d.r) i j≤(2*(((d.h.map pivot).map Pivot.m).sum:ℤ))*normMat 14 i j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (R:ℕ→ Vec 14)(d:Data):Decidable (Valid R d):=by unfold Valid;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem normalSound (R:ℕ→ Vec 14)(d:Data)(v:Valid R d)(w:Wt 14)(hw:∀i,0≤ w i)(pos:∀j,0≤ lval (R j) w)(f:Far w):Conclusion w:=by
 obtain ⟨caps,nz,mat⟩:=v
 have allcap (e:Choice)(mem:e∈d.h):feasibleOK R e:=of_decide_eq_true ((List.all_eq_true.mp caps) e mem)
 have ok (p:Pivot 14)(mem:p∈d.h.map pivot):feasible w p:=by obtain ⟨e,he,rfl⟩:=List.mem_map.mp mem;exact ofFeasible R e w hw pos (allcap e he)
 have mp (p:Pivot 14)(mem:p∈d.h.map pivot):0< p.m:=by obtain ⟨e,he,rfl⟩:=List.mem_map.mp mem;exact (allcap e he).2.1
 have zp:0≤ qval (combo R d.r) w:=by
   unfold combo;rw[qsumEval];apply List.sum_nonneg;intro x hx
   obtain ⟨t,_,rfl⟩:=List.mem_map.mp hx
   rw[valScale];exact mul_nonneg (by positivity) (sourceNonneg R w pos f t.1)
 have ne:d.h.map pivot≠[]:=by intro he;have:=congrArg List.length he;simp_all
 exact leafSound graph symmetric noLoops w hw _ _ ok zp ne mp mat
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Strict (L:Rows)(w:Wt 14):Prop:=∀e∈L,0< lval (vec e) w
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem weaken{L:Rows}{w:Wt 14}(h:Strict L w):Zone L w:=fun e he=>(h e he).le
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowStrict (L:Rows)(w:Wt 14)(h:Strict L w)(k:ℕ)(hk:k< L.size):0< lval (row L k) w:=by
 have e:L[k]?=some L[k]:=getElem?_pos .. 
 simpa only[row,e,Option.getD_some] using h L[k] (Array.mem_of_getElem? e)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Void (L:Rows)(v:List Term):Prop:=0< v.length ∧ v.all (fun t=> decide (t.1< L.size ∧ 0< t.2))=true ∧ ∀i,dualVec (row L) v i≤0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (L:Rows)(v:List Term):Decidable (Void L v):=by unfold Void;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem voidSound (L:Rows)(v:List Term)(t:Void L v)(w:Wt 14)(hw:∀i,0≤ w i)(h:Strict L w):False:=by
 obtain ⟨ne,good,neg⟩:=t
 have pos:0< lval (dualVec (row L) v) w:=by
   cases v with
   | nil=> simp at ne
   | cons x v=>
     have g:=of_decide_eq_true ((List.all_eq_true.mp good) x (List.mem_cons_self ..))
     have tail:=dualNonneg (row L) v w (rowPos (weaken h))
     have eq:dualVec (row L) (x::v)=fun i=>(x.2:ℤ)*row L x.1 i+dualVec (row L) v i:=by funext i;rfl
     rw[eq];have add (a b:Vec 14):lval (fun i=> a i+b i) w=lval a w+lval b w:=by simp[lval,add_mul,sum_add_distrib]
     rw[add,lscale];exact add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast g.2) (rowStrict L w h x.1 g.1)) tail
 exact cubeContradiction w hw pos neg
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Mask:=Fin 16384
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def cutRow (s:Mask):Desc:=(1,16383,-2,s.val)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def NoTies (w:Wt 14):Prop:=∀s:Mask,lval (vec (cutRow s)) w≠0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pushStrict {L:Rows}{w:Wt 14}(h:Strict L w)(d:Desc)(ok:0< lval (vec d) w):Strict (L.push d) w:=by
 intro e he;rcases Array.mem_push.mp he with h'|rfl
 · exact h e h'
 · exact ok
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
inductive Chart where
 | normal (d:Data)
 | void (v:List Term)
 | cut (s:Mask)(l r:Chart)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def pass (L:Rows):Chart→ Bool
 | .normal d=> decide (Valid (row L) d)
 | .void v=> decide (Void L v)
 | .cut s l r=> pass (L.push (cutRow s)) l && pass (L.push (flip (cutRow s))) r
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem chartSound (t:Chart)(L:Rows)(test:pass L t=true)(w:Wt 14)(hw:∀i,0≤ w i)(hz:Strict L w)(noTie:NoTies w)(g:Far w):Conclusion w:=by
 induction t generalizing L with
 | normal d=> exact normalSound (row L) d (of_decide_eq_true test) w hw (rowPos (weaken hz)) g
 | void v=> exact (voidSound L v (of_decide_eq_true test) w hw hz).elim
 | cut s l r il ir=>
   obtain ⟨gl,gr⟩:=Bool.and_eq_true_iff.mp test
   by_cases h:0< lval (vec (cutRow s)) w
   · exact il _ gl (pushStrict hz _ h)
   · exact ir _ gr (pushStrict hz _ (by rw[flipVal];exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) (noTie s))))
end H14Detailed
end

/- Module H14GraphMap -/
section
namespace H14Map
open H14Moment H14Packet H14Detailed Finset
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def H:SimpleGraph (Fin 14) where
 Adj i j:=graph i j=1
 symm:=⟨by intro i j h; rw[symmetric];exact h⟩
 loopless:=⟨by intro i;rw[noLoops];norm_num⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance :DecidableRel H.Adj:=fun i j=> inferInstanceAs (Decidable (graph i j=1))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem tri:H.CliqueFree 3:=by
 intro t h
 obtain ⟨i,j,k,a,b,d,_⟩:=SimpleGraph.is3Clique_iff.mp h
 have test:∀i j k:Fin 14,H.Adj i j→ H.Adj i k→¬H.Adj j k:=by decide +kernel
 exact test i j k a b d
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem binary:∀i j,graph i j=0 ∨ graph i j=1:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def lab (s:ℕ)(i:Fin 14):Fin 5:=⟨role s i,Nat.mod_lt _ (by decide)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def dil (c:ℝ)(w:Wt 14):Wt 14:=fun i=> c*w i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem dilTotal (c:ℝ)(w:Wt 14):totalW (dil c w)=c*totalW w:=by simp[dil,totalW,mul_sum]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem dilQ (A:Mat 14)(c:ℝ)(w:Wt 14):qval A (dil c w)=c^2*qval A w:=by
 unfold qval dil;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem dilGood (c:ℝ)(hc:0≤ c)(w:Wt 14)(good:Conclusion w):Conclusion (dil c w):=by
 obtain ⟨x,box,sz,cost⟩:=good
 refine ⟨dil c x,fun i=>⟨mul_nonneg hc (box i).1,mul_le_mul_of_nonneg_left (box i).2 hc⟩,?_,?_⟩
 · rw[dilTotal,dilTotal,sz];ring
 · rw[dilQ,dilTotal,mul_pow]
   linarith only[mul_le_mul_of_nonneg_left cost (sq_nonneg c)]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem homogeneous (s:ℕ)(std:∀u:Wt 14,(∀i,0≤ u i)→ totalW u=1→20000*qval (defect s) u≤1→ Conclusion u)
 (w:Wt 14)(hw:∀i,0≤ w i)(budget:20000*qval (defect s) w≤(totalW w)^2):Conclusion w:=by
 by_cases h0:totalW w=0
 · refine ⟨fun _=>0,fun i=>⟨le_rfl,hw i⟩,?_,?_⟩ <;> simp[h0,totalW,qval]
 · have h:0< totalW w:=lt_of_le_of_ne (sum_nonneg fun i _=> hw i) (Ne.symm h0)
   let u:=dil (totalW w)⁻¹ w
   have h1:totalW u=1:=by unfold u;rw[dilTotal,inv_mul_cancel₀ h0]
   have b:20000*qval (defect s) u≤1:=by
     unfold u;rw[dilQ,inv_pow]
     rw[show 20000*((totalW w^2)⁻¹*qval (defect s) w)=(20000*qval (defect s) w)/(totalW w^2) by ring]
     exact (div_le_one₀ (sq_pos_of_pos h)).mpr budget
   have v:=dilGood (totalW w) h.le u (std u (fun i=> mul_nonneg (inv_nonneg.mpr h.le) (hw i)) h1 b)
   have eq:dil (totalW w) u=w:=by funext i;dsimp [u,dil];rw[←mul_assoc,mul_inv_cancel₀ h0,one_mul]
   rwa[eq]at v
end H14Map
end

/- Module ErdosWeightedHom -/
section
/- Real-weight transport along finite graph homomorphisms. Adjacencies at zero-mass
sites may be arbitrary; no regularity, surjectivity or positive-fibre assumption is needed. -/
namespace ErdosWeightedHom
open Finset H14Moment
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Sol {n:ℕ}(A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def All {n:ℕ}(A:Mat n):Prop:=∀w:Wt n,(∀i,0≤ w i)→ Sol A w
variable {n m:ℕ}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def push (f:Fin n→ Fin m)(w:Wt n)(t:Fin m):ℝ:=∑i,if f i=t then w i else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem total (f:Fin n→ Fin m)(w:Wt n):totalW (push f w)=totalW w:=by
 unfold totalW push;rw[sum_comm];simp
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem positive (f:Fin n→ Fin m)(w:Wt n)(hw:∀i,0≤ w i)(t:Fin m):0≤ push f w t:=by
 apply sum_nonneg;intro i _;split <;> simp_all
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem gather (f:Fin n→ Fin m)(u:Wt n)(v:Wt m):
 (∑i,u i*v (f i))=∑j,push f u j*v j:=by
 unfold push;simp_rw[sum_mul];rw[sum_comm]
 apply sum_congr rfl;intro i _
 simp only[ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem times (f:Fin n→ Fin m)(w:Wt n)(v:Wt m)(j:Fin m):
 push f (fun i=> w i*v (f i)) j=push f w j*v j:=by
 unfold push;rw[sum_mul];apply sum_congr rfl;intro i _
 by_cases e:f i=j <;> simp[e]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem qpull (f:Fin n→ Fin m)(B:Mat m)(x:Wt n):
 qval (fun i j=> B (f i) (f j)) x=qval B (push f x):=by
 calc
  _=∑i,x i*∑j,x j*(B (f i) (f j):ℝ):=by
    unfold qval;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
  _=∑i,x i*∑s,push f x s*(B (f i) s:ℝ):=by
    apply sum_congr rfl;intro i _;rw[gather f x (fun s=>(B (f i) s:ℝ))]
  _=∑t,push f x t*∑s,push f x s*(B t s:ℝ):=gather f x (fun t=>∑s,push f x s*(B t s:ℝ))
  _=_:=by
    unfold qval;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem transfer (A:Mat n)(B:Mat m)(f:Fin n→ Fin m)(w:Wt n)(hw:∀i,0≤ w i)
 (morph:∀i j,w i≠0→ w j≠0→ A i j≤ B (f i) (f j))(good:Sol B (push f w)):Sol A w:=by
 classical
 obtain ⟨y,cap,sz,cost⟩:=good
 let u:=push f w
 let r:Wt m:=fun j=> if u j=0 then 0 else y j/u j
 have b (j):0≤ r j ∧ r j≤1:=by
  unfold r;split
  · norm_num
  · rename_i h;have pos:=lt_of_le_of_ne (positive f w hw j) (Ne.symm h)
    exact ⟨div_nonneg (cap j).1 pos.le,(div_le_one₀ pos).mpr (cap j).2⟩
 let x:Wt n:=fun i=> w i*r (f i)
 have xc (i):0≤ x i ∧ x i≤ w i:=⟨mul_nonneg (hw i) (b _).1,by simpa [x] using mul_le_mul_of_nonneg_left (b (f i)).2 (hw i)⟩
 have grouped:push f x=y:=by
   funext j;change push f (fun i=> w i*r (f i)) j=y j;rw[times]
   change u j*r j=y j
   by_cases z:u j=0
   · have yz:y j=0:=le_antisymm ((cap j).2.trans_eq z) (cap j).1
     simp[z,yz]
   · simp only[r,if_neg z];field_simp
 have sq:qval A x≤ qval (fun i j=> B (f i) (f j)) x:=by
  unfold qval;apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
  by_cases h:w i=0
  · simp[x,h]
  by_cases k:w j=0
  · simp[x,k]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast morph i j h k) (xc i).1) (xc j).1
 rw[qpull f B x,grouped]at sq;rw[total]at sz cost
 refine ⟨x,xc,?_,by linarith⟩
 rw[←total f x,grouped,sz]
end ErdosWeightedHom
end

/- Module ErdosB3FoldBasic -/
section
/- The exact 15-site paired-shore cube template and its last-bit fold. -/
namespace B3Fold
open H14Moment Finset ErdosWeightedHom
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def graph (i j:Fin 15):ℤ:=if ((#[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85]:Array ℕ)[i.val]?.getD 0).testBit j.val then 1 else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def group (i:Fin 15):Fin 11:=(#[10,4,5,6,7,8,9,0,1,2,3,0,1,2,3]:Array (Fin 11))[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def unit {n:ℕ}(a:Fin n):Vec n:=fun i=> if i=a then 1 else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem unitVal{n:ℕ}(a:Fin n)(x:Wt n):lval (unit a) x=x a:=by simp [lval,unit,ite_mul]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem gathered{n m:ℕ}(f:Fin n→ Fin m)(a:Vec m)(x:Wt n):
 lval (fun i=> a (f i)) x=lval a (push f x):=by simpa only[lval,mul_comm] using gather f x (fun i=>(a i:ℝ))
end B3Fold
end

/- Module ErdosShortestOdd -/
section
/- A genuinely shortest odd closed walk is chordless away from the seam. The proof uses
two shorter closed walks, so no shortest-cycle or simplicity lemma is an unproved assumption. -/
namespace ErdosShortestOdd
open SimpleGraph SimpleGraph.Walk
variable {V:Type*}(G:SimpleGraph V)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def OddLength (n:ℕ):Prop:=Odd n ∧ ∃v:V,∃p:G.Walk v v,p.length=n
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem existsMinimal (h:¬G.Colorable 2):∃v:V,∃p:G.Walk v v,Odd p.length ∧ ∀n,OddLength G n→ p.length≤ n:=by
 classical
 rw[SimpleGraph.two_colorable_iff_forall_loop_even]at h
 push Not at h
 obtain ⟨v,p,he⟩:=h
 have ex:∃n,OddLength G n:=⟨p.length,Nat.not_even_iff_odd.mp he,v,p,rfl⟩
 obtain ⟨odd,u,w,hw⟩:=Nat.find_spec ex
 refine ⟨u,w,hw ▸ odd,?_⟩
 intro n hn;rw[hw];exact Nat.find_min' ex hn
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem noChord {v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→ p.length≤ n){i j:ℕ}(gap:i+1< j)(inrange:j≤ p.length)(inside:j-i+1< p.length):
 ¬G.Adj (p.getVert i) (p.getVert j):=by
 intro e
 have off:i+(j-i)=j:=by omega
 have last:(p.drop i).getVert (j-i) = p.getVert j := by
   rw[drop_getVert,off]
 let a:=(((p.drop i).take (j-i)).copy rfl last).concat e.symm
 let b:=((p.take i).concat e).append (p.drop j)
 have la:a.length=j-i+1:=by simp[a,inf_eq_left.mpr (show j-i≤ p.length-i by omega)]
 have lb:b.length=i+1+(p.length-j):=by simp[b,inf_eq_left.mpr (show i≤ p.length by omega)]
 rcases ho with ⟨q,hq⟩
 by_cases ev:Even (j-i)
 · obtain ⟨d,hd⟩:=ev
   have oa:Odd a.length:=⟨d,by omega⟩
   have le:=hm _ ⟨oa,_,a,rfl⟩
   omega
 · have od:=Nat.not_even_iff_odd.mp ev
   obtain ⟨d,hd⟩:=od
   have ob:Odd b.length:=⟨q-d,by omega⟩
   have le:=hm _ ⟨ob,_,b,rfl⟩
   omega
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem subpath {v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→ p.length≤ n)(hh:11≤ p.length)(i j:Fin 10):
 G.Adj (p.getVert i.val) (p.getVert j.val) ↔ i.val+1=j.val ∨ j.val+1=i.val:=by
 constructor
 · intro h
   by_contra! no
   have ne:i.val≠j.val:=fun e=> G.irrefl (e ▸ h)
   rcases lt_or_gt_of_ne ne with a|a
   · exact noChord G p ho hm (by omega:i.val+1< j.val) (by omega) (by omega) h
   · exact noChord G p ho hm (by omega:j.val+1 < i.val) (by omega) (by omega) h.symm
 · rintro (eq|eq)
   · exact eq ▸ p.adj_getVert_succ (by omega:i.val< p.length)
   · exact eq ▸ (p.adj_getVert_succ (by omega:j.val< p.length)).symm
end ErdosShortestOdd
end

/- Module ErdosOddCycle -/
section
/- An actual induced cyclic vertex embedding produced by a shortest odd closed walk. -/
namespace ErdosShortestOdd
open SimpleGraph SimpleGraph.Walk
variable {V:Type*}(G:SimpleGraph V)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Step (n i j:ℕ):Prop:=i+1=j ∨ (i+1=n ∧ j=0)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def CycleAdj (n i j:ℕ):Prop:=Step n i j ∨ Step n j i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem distinct {v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→ p.length≤ n){i j:ℕ}(gap:i< j)(inside:j< p.length):
 p.getVert i≠p.getVert j:=by
 intro same
 have off:i+(j-i)=j:=by omega
 have last:(p.drop i).getVert (j-i)=p.getVert i:=by rw[drop_getVert,off,same]
 let a:=((p.drop i).take (j-i)).copy rfl last
 let b:=(p.take i).append ((p.drop j).copy same.symm rfl)
 have la:a.length=j-i:=by simp[a,inf_eq_left.mpr (show j-i≤ p.length-i by omega)]
 have lb:b.length=i+(p.length-j):=by simp[b,inf_eq_left.mpr (show i≤ p.length by omega)]
 rcases ho with ⟨q,hq⟩
 by_cases od:Odd (j-i)
 · have le:=hm _ ⟨la ▸ od,_,a,rfl⟩;omega
 · obtain ⟨k,hk⟩:=Nat.not_odd_iff_even.mp od
   have bOdd:Odd b.length:=⟨q-k,by omega⟩
   have le:=hm _ ⟨bOdd,_,b,rfl⟩;omega
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem closedEmbedding {v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→ p.length≤ n):
 ∃e:Fin p.length ↪ V,∀i j,G.Adj (e i) (e j) ↔ CycleAdj p.length i.val j.val:=by
 let e:Fin p.length ↪ V:=⟨fun i=> p.getVert i.val,by
   intro i j h;apply Fin.ext
   rcases lt_trichotomy i.val j.val with a|a|a
   · exact (distinct G p ho hm a j.isLt h).elim
   · exact a
   · exact (distinct G p ho hm a i.isLt h.symm).elim⟩
 refine ⟨e,fun i j=>?_⟩
 change G.Adj (p.getVert i.val) (p.getVert j.val) ↔ _
 have forward (i j:Fin p.length)(a:Step p.length i.val j.val):G.Adj (p.getVert i.val) (p.getVert j.val):=by
   rcases a with a|⟨a,b⟩
   · exact a ▸ p.adj_getVert_succ i.isLt
   · have ed:=p.adj_getVert_succ i.isLt
     rw[a,p.getVert_length]at ed;simpa only[b,p.getVert_zero] using ed
 constructor
 · intro h
   by_contra no
   have short (i j:Fin p.length)(lt:i.val< j.val)(ea:G.Adj (p.getVert i.val) (p.getVert j.val))
    (notf:¬Step p.length i.val j.val)(notb:¬Step p.length j.val i.val):False:=by
     unfold Step at notf notb;push Not at notf notb
     exact noChord G p ho hm (by omega:i.val+1< j.val) j.isLt.le (by omega) ea
   rcases lt_trichotomy i.val j.val with a|a|a
   · exact short i j a h (fun f=> no (Or.inl f)) (fun b=> no (Or.inr b))
   · exact G.irrefl (a ▸ h)
   · exact short j i a h.symm (fun b=> no (Or.inr b)) (fun f=> no (Or.inl f))
 · rintro (f|b)
   · exact forward i j f
   · exact (forward j i b).symm
end ErdosShortestOdd
end

/- Module ErdosOddContacts -/
section
/- Necessary contact masks around a shortest odd cycle: one off-cycle vertex gives a
two-edge shortcut, and any adjacent pair gives a three-edge shortcut in either direction. -/
namespace ErdosOddContacts
open SimpleGraph ErdosShortestOdd
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def encode:{n:ℕ}→(Fin n→ Bool)→ℕ
|0,_=>0
|n+1,f=> Nat.bit (f 0) (encode (n:=n) fun i=> f i.succ)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem bound{n:ℕ}(f:Fin n→ Bool):encode f<2^n:=by
 induction n with
 | zero=> simp[encode]
 | succ n ih=> rw[encode,Nat.bit_lt_two_pow_succ_iff];exact ih _
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem recover{n:ℕ}(f:Fin n→ Bool)(i:Fin n):(encode f).testBit i.val=f i:=by
 induction n with
 | zero=> exact i.elim0
 | succ n ih=>
    refine Fin.cases (by rw[encode];exact Nat.testBit_bit_zero _ _) (fun j=>?_) i
    rw[encode,Fin.val_succ,Nat.testBit_bit_succ];exact ih _ j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Guard (n j c d:ℕ):Prop:=∀a k:Fin n,k.val+j< n→ Odd (k.val+j)→ c.testBit a.val=true→ d.testBit ((a.val+k.val)%n)=true→ False
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (n j c d:ℕ):Decidable (Guard n j c d):=by unfold Guard;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (n i j:ℕ):Decidable (CycleAdj n i j):=by unfold CycleAdj Step;infer_instance
variable {V:Type*}(G:SimpleGraph V)[DecidableRel G.Adj]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def number{n:ℕ}(e:Fin n→ V)(u:V):ℕ:=encode (fun t=> decide (G.Adj (e t) u))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem bit{n:ℕ}(e:Fin n→ V)(u:V)(t:Fin n):
 (number G e u).testBit t.val=true ↔ G.Adj (e t) u:=by rw[number,recover,decide_eq_true_eq]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def site{n:ℕ}(hn:0< n)(e:Fin n→ V)(i:ℕ):V:=e ⟨i%n,Nat.mod_lt _ hn⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem fwd{n:ℕ}(hn:0< n)(i:ℕ):Step n (i%n) ((i+1)%n):=by
 have l:=Nat.mod_lt i hn
 by_cases a:i%n+1< n
 · left;rw[←Nat.mod_add_mod i n 1,Nat.mod_eq_of_lt a]
 · right;have eq:i%n+1=n:=by omega
   exact ⟨eq,by rw[←Nat.mod_add_mod i n 1,eq,Nat.mod_self]⟩ 
omit [DecidableRel G.Adj] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem siteAdj{n:ℕ}(hn:0< n)(e:Fin n→ V)(ed:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val)(i:ℕ):
 G.Adj (site hn e i) (site hn e (i+1)):=by
 apply (ed _ _).mpr;exact Or.inl (fwd hn i)
omit [DecidableRel G.Adj] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def line (f:ℕ→ V)(ed:∀i,G.Adj (f i) (f (i+1)))(s:ℕ) : (k : ℕ) → G.Walk (f s) (f (s+k))
 | 0 => Walk.nil
 | k+1 =>(line f ed s k).concat (ed _)
omit [DecidableRel G.Adj] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem len (f:ℕ→ V)(ed:∀i,G.Adj (f i) (f (i+1)))(s k:ℕ):(line G f ed s k).length=k:=by
 induction k with
 |zero=> rfl
 |succ k ih=> rw[line,SimpleGraph.Walk.length_concat,ih]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem siteBit{n:ℕ}(hn:0< n)(e:Fin n→ V)(u:V)(i:ℕ):
 (number G e u).testBit (i%n)=true ↔ G.Adj (site hn e i) u:=bit G e u ⟨_,Nat.mod_lt _ hn⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem guardOne{n:ℕ}(hn:0< n)(e:Fin n→ V)(ed:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val)
 (minimal:∀k,OddLength G k→ n≤ k)(u:V):Guard n 2 (number G e u) (number G e u):=by
 intro a k lt ho ac bc
 have qa:=((siteBit G hn e u a.val).mp (by rwa[Nat.mod_eq_of_lt a.isLt]))
 have qb:=(siteBit G hn e u (a.val+k.val)).mp bc
 let w:=((line G (site hn e) (siteAdj G hn e ed) a.val k.val).concat qb).concat qa.symm
 have ln:w.length=k.val+2:=by simp[w,len]
 exact (Nat.not_le_of_lt lt) (minimal _ ⟨ho,_,w,ln⟩)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem guardTwo{n:ℕ}(hn:0< n)(e:Fin n→ V)(ed:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val)
 (minimal:∀k,OddLength G k→ n≤ k)(u v:V)(uv:G.Adj u v):Guard n 3 (number G e u) (number G e v):=by
 intro a k lt ho ac bc
 have qa:=((siteBit G hn e u a.val).mp (by rwa[Nat.mod_eq_of_lt a.isLt]))
 have qb:=(siteBit G hn e v (a.val+k.val)).mp bc
 let w:=(((line G (site hn e) (siteAdj G hn e ed) a.val k.val).concat qb).concat uv.symm).concat qa.symm
 have ln:w.length=k.val+3:=by simp[w,len]
 exact (Nat.not_le_of_lt lt) (minimal _ ⟨ho,_,w,ln⟩)
end ErdosOddContacts
end

/- Module ErdosFiniteTemplateExtension -/
section
/- An exhaustive finite catalogue need only certify labelled single-vertex
extensions of the preceding maximal templates. No assumption of maximality on
the actual graph (or on its deleted induced subgraph) is required. -/
namespace ErdosFiniteTemplateExtension
open ErdosOddContacts
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Rel (n:ℕ):=Fin n→ Fin n→ Bool
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Simple{n:ℕ}(a:Rel n):Prop:=(∀i,a i i=false) ∧ (∀i j,a i j=a j i)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def TriangleFree{n:ℕ}(a:Rel n):Prop:=∀i j k,a i j=true → a i k=true → a j k=false
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def graph (n:ℕ)(v:Array ℕ):Rel n:=fun i j=>(v[i.val]?.getD 0).testBit j.val
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Embeds{n:ℕ}(a b:Rel n):Prop:=∃f:Fin n≃Fin n,∀i j,a i j=true → b (f i) (f j)=true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def lift{n:ℕ}(f:Fin n→ Fin n):Fin (n+1)→ Fin (n+1):=Fin.lastCases (Fin.last n) (fun i=>(f i).castSucc)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def perm{n:ℕ}(f:Fin n≃Fin n):Fin (n+1)≃Fin (n+1) where
 toFun:=lift f
 invFun:=lift f.symm
 left_inv:=by intro i;induction i using Fin.lastCases <;> simp [lift]
 right_inv:=by intro i;induction i using Fin.lastCases <;> simp [lift]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def ext{n:ℕ}(b:Rel n)(p:Fin n→ Bool):Rel (n+1):=fun i=>
 Fin.lastCases (Fin.lastCases false p) (fun u=> Fin.lastCases (p u) (fun v=> b u v && !(p u && p v))) i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def augmented{n:ℕ}(b:Rel n)(mask:ℕ):Rel (n+1):=ext b (fun j=> mask.testBit j.val)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def restrict{n:ℕ}(a:Rel (n+1)):Rel n:=fun i j=> a i.castSucc j.castSucc
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem expand{n:ℕ}(a:Rel (n+1))(simple:Simple a)(tri:TriangleFree a)(b:Rel n)(old:Embeds (restrict a) b):
 ∃m:Fin (2^n),Embeds a (augmented b m.val):=by
 obtain ⟨f,mono⟩:=old
 let p:Fin n→ Bool:=fun k=> a (Fin.last n) (f.symm k).castSucc
 refine ⟨⟨encode p,bound p⟩,perm f,?_⟩
 intro i j
 induction i using Fin.lastCases with
 | last=>
  induction j using Fin.lastCases with
  | last=> simp [simple.1]
  | cast j=> simp [augmented,ext,perm,lift,recover,p]
 | cast i=>
  induction j using Fin.lastCases with
  | last=> simp [augmented,ext,perm,lift,recover,p,simple.2 i.castSucc (Fin.last n)]
  | cast j=>
   intro ij
   have h:=mono i j ij
   have t:=tri (Fin.last n) i.castSucc j.castSucc
   by_cases pi:a (Fin.last n) i.castSucc=true
   · have nj:a (Fin.last n) j.castSucc=false:=Bool.eq_false_iff.mpr (fun pj=> Bool.noConfusion (ij.symm.trans (t pi pj)))
     simp [augmented,ext,perm,lift,recover,p,pi,nj,h]
   · simp [augmented,ext,perm,lift,recover,p,pi,h]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem trans{n:ℕ}{a b c:Rel n}(h:Embeds a b)(k:Embeds b c):Embeds a c:=by
 obtain ⟨f,ff⟩:=h;obtain ⟨g,gg⟩:=k;exact ⟨f.trans g,fun i j t=> gg _ _ (ff i j t)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Complete (n:ℕ)(L:Array (Array ℕ)):Prop:=
 ∀a:Rel n,Simple a → TriangleFree a → ∃i:Fin L.size,Embeds a (graph n L[i.val])
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem step{n:ℕ}(L R:Array (Array ℕ))(old:Complete n L)
 (fits:∀i:Fin L.size,∀m:Fin (2^n),∃j:Fin R.size,Embeds (augmented (graph n L[i.val]) m.val) (graph (n+1) R[j.val])):
 Complete (n+1) R:=by
 intro a sm tr
 have sm':Simple (restrict a):=⟨fun i=> sm.1 i.castSucc,fun i j=> sm.2 i.castSucc j.castSucc⟩
 have tr':TriangleFree (restrict a):=fun i j k=> tr i.castSucc j.castSucc k.castSucc
 obtain ⟨i,f⟩:=old (restrict a) sm' tr'
 obtain ⟨m,e⟩:=expand a sm tr _ f
 obtain ⟨j,g⟩:=fits i m
 exact ⟨j,trans e g⟩
end ErdosFiniteTemplateExtension
end

/- Module ErdosAndTemplate -/
section
/- Lightweight mathematical interface for the explicit maps. The implementation
of the Andrásfai bound can be linked after the finite CSP tables are checked. -/
namespace ErdosAndTemplate
open ErdosFiniteTemplateExtension
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Arc (d:ℕ)(i j:Fin (3*d-1)):Prop:=d≤(j.val+(3*d-1)-i.val)%(3*d-1) ∧ (j.val+(3*d-1)-i.val)%(3*d-1)<2*d
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (d:ℕ)(i j:Fin (3*d-1)):Decidable (Arc d i j):=by unfold Arc;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Maps{n:ℕ}(d:ℕ)(a:Rel n):Prop:=∃f:Fin n→ Fin (3*d-1),∀i j,a i j=true → Arc d (f i) (f j)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem catalogue{n d}(L:Array (Array ℕ))(complete:Complete n L)(a:Rel n)(sm:Simple a)(tr:TriangleFree a)
 (maps:∀i:Fin L.size,Maps d (graph n L[i.val])):Maps d a:=by
 obtain ⟨i,f,ff⟩:=complete a sm tr;obtain ⟨q,qq⟩:=maps i
 exact ⟨fun x=> q (f x),fun i j ed=> qq _ _ (ff _ _ ed)⟩
end ErdosAndTemplate
end

/- Module ErdosSpectralForm -/
section
/- Identifying the actual number of negative eigenvalues, with multiplicity, with the
negative index of the adjacency quadratic form. This allows finite negative witnesses to
certify genuine spectral exclusions by the min-max characterization. -/
namespace ErdosSparseInertia
open Finset Matrix QuadraticMap
variable {V:Type*} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem qeval (A:Matrix V V ℝ)(x:V→ℝ):A.toQuadraticForm' x=x ⬝ᵥ A *ᵥ x:=by
 rw[Matrix.toQuadraticForm',LinearMap.BilinMap.toQuadraticMap_apply,Matrix.toLinearMap₂'_apply']
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem negative_eigenvalue_count (A:Matrix V V ℝ)(h:A.IsHermitian):
 sigNeg A.toQuadraticForm'={i|h.eigenvalues i<0}.ncard:=by
 let U:Matrix V V ℝ:=h.eigenvectorUnitary
 have starU:star U=U.transpose:=Matrix.conjTranspose_eq_transpose_of_trivial U
 have inv1:Uᵀ*U=1:=by rw[←starU];exact Unitary.coe_star_mul_self h.eigenvectorUnitary
 have inv2:U*Uᵀ=1:=by rw[←starU];exact Unitary.coe_mul_star_self h.eigenvectorUnitary
 let isom:(V→ℝ)≃ₗ[ℝ](V→ℝ):=LinearEquiv.ofLinearMap U.mulVecLin Uᵀ.mulVecLin
   (by rw[←Matrix.mulVecLin_mul,inv2];simp) (by rw[←Matrix.mulVecLin_mul,inv1];simp)
 have diag:Uᵀ*A*U=diagonal h.eigenvalues:=by
   have e:=h.conjStarAlgAut_star_eigenvectorUnitary
   rw[Unitary.conjStarAlgAut_star_apply]at e
   simpa only[←starU,RCLike.ofReal_real_eq_id,Function.id_comp] using e
 let w:=weightedSumSquares ℝ h.eigenvalues
 have ident:w.IsometryEquiv A.toQuadraticForm':=
  {toLinearEquiv:=isom
   map_app':=by
    intro x
    change A.toQuadraticForm' (U*ᵥ x)=w x
    rw[qeval,dotProduct_comm,←dotProduct_transpose_mulVec U x (A*ᵥ (U*ᵥ x)),mulVec_mulVec,mulVec_mulVec,diag]
    unfold w;rw[weightedSumSquares_apply];unfold dotProduct
    apply sum_congr rfl;intro i _
    simp only[Matrix.mulVec_diagonal,smul_eq_mul];ring}
 exact QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨ident.symm⟩
end ErdosSparseInertia
end

/- Module ErdosSpectralWitness -/
section
/- An exact negative-definite witness yields a lower bound for the count of strictly negative
eigenvalues, including multiplicity. For real matrices this is an ordinary min-max argument. -/
namespace ErdosSparseInertia
open Finset Matrix QuadraticMap
variable {V:Type*} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem countWitness {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)
 (L:(Fin k→ℝ)→ₗ[ℝ](V→ℝ))(hn:∀x:Fin k→ℝ,x≠0→ A.toQuadraticForm' (L x)<0):
 k≤{i|h.eigenvalues i<0}.ncard:=by
 rw[←negative_eigenvalue_count]
 have inj:Function.Injective L:=by
   intro x y he
   by_contra ne
   have n:=hn (x-y) (sub_ne_zero.mpr ne)
   rw[map_sub,he,sub_self,map_zero]at n
   exact lt_irrefl _ n
 let B:=LinearEquiv.ofInjective L inj
 have dim:Module.finrank ℝ (LinearMap.range L)=k:=by
   rw[←B.finrank_eq,Module.finrank_pi,Fintype.card_fin]
 have ok:((-A.toQuadraticForm').restrict (LinearMap.range L)).PosDef:=by
  intro x hx;obtain ⟨z,hz⟩:=x.2
  have nz:z≠0:=by
   intro e;rw[e,map_zero]at hz;exact hx (Subtype.ext hz.symm)
  change 0< -A.toQuadraticForm' x.val
  rw[←hz];exact neg_pos.mpr (hn z nz)
 rw[←dim];exact le_sigNeg_of_negDef A.toQuadraticForm' ok
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem formCongr {k:Type*}[Fintype k][DecidableEq k](A:Matrix V V ℝ)(B:Matrix V k ℝ)(x:k→ℝ):
 A.toQuadraticForm' (B *ᵥ x)=x ⬝ᵥ (Bᵀ*A*B) *ᵥ x:=by
 rw[qeval,dotProduct_comm,←dotProduct_transpose_mulVec B x (A*ᵥ (B*ᵥ x)),mulVec_mulVec,mulVec_mulVec]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem countMatrix {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)(B:Matrix V (Fin k) ℝ)
 (hn:∀x:Fin k→ℝ,x≠0→ x ⬝ᵥ (Bᵀ*A*B) *ᵥ x<0):k≤{i|h.eigenvalues i<0}.ncard:=by
 apply countWitness A h B.mulVecLin
 intro x hx;simpa only[Matrix.mulVecLin_apply,formCongr] using hn x hx
end ErdosSparseInertia
end

/- Module ErdosSpectralSchur -/
section
/- An actual spectral-index bound makes the entire Schur remainder positive semidefinite,
not merely its listed diagonal or minor samples. No classification oracle is assumed. -/
namespace ErdosSparseInertia
open Finset Matrix
variable {V:Type*}[Fintype V][DecidableEq V]
omit [DecidableEq V] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem symmForm (A:Matrix V V ℝ)(h:A.IsHermitian)(x y:V→ℝ):
 x ⬝ᵥ A *ᵥ y=y ⬝ᵥ A *ᵥ x:=by
 simpa only[←Matrix.conjTranspose_eq_transpose_of_trivial,h.eq] using dotProduct_transpose_mulVec A x y
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def extend {k:ℕ}(L:(Fin k→ℝ)→ₗ[ℝ](V→ℝ))(y:V→ℝ):
 (Fin (k+1)→ℝ)→ₗ[ℝ](V→ℝ) where
 toFun u:=u 0 • y+L (fun i=> u i.succ)
 map_add' u v:=by
  change (u 0+v 0) • y+L ((fun i=> u i.succ)+(fun i=> v i.succ))=_
  rw[add_smul,map_add];abel
 map_smul' r u:=by
  change (r*u 0) • y+L (r • (fun i=> u i.succ))=r • (u 0 • y+L (fun i=> u i.succ))
  rw[mul_smul,map_smul,smul_add]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem saturated {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)
 (cap:{i|h.eigenvalues i<0}.ncard≤ k)(L:(Fin k→ℝ)→ₗ[ℝ](V→ℝ))
 (neg:∀x:Fin k→ℝ,x≠0→ A.toQuadraticForm' (L x)<0)(y:V→ℝ)(orth:∀x,(L x) ⬝ᵥ A *ᵥ y=0):0≤ y ⬝ᵥ A *ᵥ y:=by
 by_contra! ny
 suffices lower:k+1≤{i|h.eigenvalues i<0}.ncard by omega
 apply countWitness A h (extend L y)
 intro u nz
 let v:Fin k→ℝ:=fun i=> u i.succ
 change A.toQuadraticForm' (u 0 • y+L v)<0
 rw[qeval,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,dotProduct_smul,
    dotProduct_smul,smul_dotProduct,orth,symmForm A h y (L v),orth]
 simp only[smul_eq_mul,mul_zero,zero_add,add_zero]
 by_cases zv:v=0
 · have nu:u 0≠0:=by
    intro e;apply nz;funext i;refine Fin.cases (by simpa using e) (fun j=>?_) i
    exact congrFun zv j
   rw[zv,map_zero,zero_dotProduct,add_zero]
   nlinarith only[mul_neg_of_pos_of_neg (sq_pos_of_ne_zero nu) ny]
 · have ng:=neg v zv;rw[qeval]at ng
   nlinarith only[ng,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (u 0)) ny.le]
variable {m:Type*}[Fintype m][DecidableEq m]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem schurPSD {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)(T:Matrix V m ℝ)
 (K:Matrix m m ℝ)(inv:(Tᵀ*A*T)*K=1)(W:Matrix m (Fin k) ℝ)
 (neg:∀x:Fin k→ℝ,x≠0→ x ⬝ᵥ (Wᵀ*(Tᵀ*A*T)*W) *ᵥ x<0)
 (cap:{i|h.eigenvalues i<0}.ncard≤ k)(x:V→ℝ):
 0≤ x ⬝ᵥ (A-A*T*K*Tᵀ*A) *ᵥ x:=by
 let P:Matrix V V ℝ:=1-T*K*Tᵀ*A
 have ort:Tᵀ*A*P=0:=by
  unfold P;rw[Matrix.mul_sub,Matrix.mul_one]
  have v:(Tᵀ*A)*(T*K*Tᵀ*A)=((Tᵀ*A*T)*K)*(Tᵀ*A):=by simp only[Matrix.mul_assoc]
  rw[v,inv,Matrix.one_mul,sub_self]
 have full:A*P=A-A*T*K*Tᵀ*A:=by unfold P;rw[Matrix.mul_sub,Matrix.mul_one];simp only[Matrix.mul_assoc]
 have pt:Pᵀ*A*P=A*P:=by
  change (1-T*K*Tᵀ*A)ᵀ*A*P=A*P
  rw[Matrix.transpose_sub,Matrix.transpose_one,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul]
  have z:(T*K*Tᵀ*A)ᵀ*A*P=0:=by
    simp only[Matrix.transpose_mul,Matrix.transpose_transpose]
    calc
     _=(Aᵀ*T*Kᵀ)*(Tᵀ*A*P):=by simp only[Matrix.mul_assoc]
     _=0:=by rw[ort,Matrix.mul_zero]
  rw[z,sub_zero]
 have nw:∀u:Fin k→ℝ,u≠0→ A.toQuadraticForm' ((T*W).mulVecLin u)<0:=by
  intro u un;rw[Matrix.mulVecLin_apply,formCongr]
  simpa only[Matrix.transpose_mul,Matrix.mul_assoc] using neg u un
 have ow:∀u,(T*W).mulVecLin u ⬝ᵥ A *ᵥ (P *ᵥ x)=0:=by
  intro u
  rw[Matrix.mulVecLin_apply,dotProduct_comm,←dotProduct_transpose_mulVec (T*W) u,
     mulVec_mulVec,mulVec_mulVec,Matrix.transpose_mul]
  have z:Wᵀ*Tᵀ*A*P=0:=by rw[show Wᵀ*Tᵀ*A*P=Wᵀ*(Tᵀ*A*P) by simp only[Matrix.mul_assoc],ort,Matrix.mul_zero]
  rw[z,Matrix.zero_mulVec,dotProduct_zero]
 have ok:=saturated A h cap _ nw _ ow
 rw[←qeval,formCongr,pt,full]at ok
 exact ok
end ErdosSparseInertia
end

/- Module ErdosSchurTwinsBase -/
section
/- # Repeated contact columns in a positive semidefinite Schur complement
For a finite real symmetric form, a vector of zero squared norm is orthogonal to everything.
In a zero-diagonal graph matrix a repeated contact therefore gives identical rows whenever the
two external vertices are nonadjacent. This is the order-independent folding step. -/
namespace SchurTwins
open Finset
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def form (K:V→ V→ℝ) (x y:V→ℝ) := ∑i,∑j,x i*K i j*y j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma left (K:V→ V→ℝ) (x y z:V→ℝ) (r:ℝ) :
  form K (fun i=> x i+r*y i) z=form K x z+r*form K y z:=by
  unfold form
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro j _;ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma symmetric (K:V→ V→ℝ) (h:∀i j,K i j=K j i) (x y:V→ℝ):
  form K x y=form K y x:=by
  unfold form;rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;rw [h j i];ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma right (K:V→ V→ℝ) (h:∀i j,K i j=K j i) (x y z:V→ℝ) (r:ℝ):
  form K z (fun i=> x i+r*y i)=form K z x+r*form K z y:=by
  rw [symmetric K h z _,left,symmetric K h x z,symmetric K h y z]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem null_orthogonal (K:V→ V→ℝ) (hs:∀i j,K i j=K j i)
  (pos:∀x,0≤ form K x x) (x y:V→ℝ) (hn:form K x x=0):form K x y=0:=by
  by_contra hnz
  let r:= -(form K y y+1)/(2*form K x y)
  have he:0≤ form K (fun i=> y i+r*x i) (fun i=> y i+r*x i):=pos _
  rw [left,right _ hs,right _ hs,hn,symmetric K hs y x] at he
  have no:2*form K x y≠0:=mul_ne_zero (by norm_num) hnz
  have hr:r*(2*form K x y)= -(form K y y+1):=div_mul_cancel₀ _ no
  nlinarith only [he,hr]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def point [DecidableEq V] (i j:V):ℝ:=if i=j then 1 else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma on_points [DecidableEq V] (K:V→ V→ℝ) (i j:V):form K (point i) (point j)=K i j:=by
  unfold form point
  simp [ite_mul,mul_ite]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem duplicate (K:V→ V→ℝ) (hs:∀i j,K i j=K j i) (pos:∀x,0≤ form K x x)
    (u v:V) (h1:K u u=K u v) (h2:K u v=K v v):∀w,K u w=K v w:=by
  classical
  let z:= fun i=> point u i+(-1:ℝ)*point v i
  have hz:form K z z=0:=by
    dsimp [z];rw [left,right _ hs,right _ hs]
    simp only [on_points];rw [hs v u,h1,h2];ring
  intro w
  have e:=null_orthogonal K hs pos z (point w) hz
  dsimp [z] at e;rw [left,on_points,on_points] at e;linarith
/- `P (c i) (c j)` can be the contact block `cᵢᵀ B⁻¹ cⱼ`. No rank hypothesis is
needed beyond semidefiniteness of its remainder. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem contact_twins {T:Type*} (A:V→ V→ℝ) (c:V→ T) (P:T→ T→ℝ)
    (s:∀i j,A i j-P (c i) (c j)=A j i-P (c j) (c i))
    (positive:∀x,0≤ form (fun i j=> A i j-P (c i) (c j)) x x)
    (u v:V) (h:c u=c v) (a:A u u=0) (b:A u v=0) (d:A v v=0):∀w,A u w=A v w:=by
  let K:=fun i j=> A i j-P (c i) (c j)
  have one:K u u=K u v:=by simp [K,h,a,b]
  have two:K u v=K v v:=by simp [K,h,b,d]
  intro w
  have eq:=duplicate K s positive u v one two w
  dsimp [K] at eq;rw [h] at eq;linarith
end SchurTwins
end

/- Module ErdosP10 -/
section
/- An induced ten-vertex path supplies five negative directions for the actual adjacency
spectrum. Only a 10-by-5 integer witness and ordinary congruence are used. -/
namespace ErdosSparseInertia
open Finset Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def pathZ (i j:Fin 10):ℤ:=if i.val+1=j.val ∨ j.val+1=i.val then 1 else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def witnessZ (i:Fin 10)(k:Fin 5):ℤ:=if i.val%2=0 then (if i.val/2=k.val then 1 else 0)
 else if k.val ≤ i.val/2 then (if (i.val/2-k.val)%2=0 then -1 else 1) else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def P:Matrix (Fin 10) (Fin 10) ℤ:=pathZ
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def W:Matrix (Fin 10) (Fin 5) ℤ:=witnessZ
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem finiteCertificate:W.transpose*P*W=diagonal (fun _:Fin 5=>(-2:ℤ)):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def realMat {n m:Type*}(A:Matrix n m ℤ):Matrix n m ℝ:=fun i j=>(A i j:ℝ)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem realMul {m n o:Type*}[Fintype n](X:Matrix m n ℤ)(Y:Matrix n o ℤ):realMat (X*Y)=realMat X*realMat Y:=by
 ext i j;simp [realMat,Matrix.mul_apply,Int.cast_sum,Int.cast_mul]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem realCert:(realMat W).transpose*realMat P*realMat W=diagonal (fun _:Fin 5=>(-2:ℝ)):=by
 have h:=congrArg realMat finiteCertificate
 rw[realMul,realMul]at h
 change (realMat W).transpose*realMat P*realMat W=realMat (diagonal (fun _:Fin 5=>(-2:ℤ))) at h
 refine h.trans ?_
 ext i j;by_cases eq:i=j <;> simp [realMat,Matrix.diagonal,eq]
variable {V:Type*} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def columns{n:ℕ}(e:Fin n→ V):Matrix V (Fin n) ℝ:=fun v i=> if v=e i then 1 else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem principal{n:ℕ}(e:Fin n→ V)(A:Matrix V V ℝ):
 (columns e).transpose*A*columns e=A.submatrix e e:=by
 ext i j;simp [Matrix.mul_apply,columns,Matrix.transpose_apply,mul_ite,ite_mul]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem neg2 (x:Fin 5→ℝ)(hx:x≠0):x ⬝ᵥ (diagonal (fun _:Fin 5=>(-2:ℝ))) *ᵥ x<0:=by
 have ne:∃i,x i≠0:=by by_contra! h;exact hx (funext h)
 obtain ⟨i,hi⟩:=ne
 have gt:0<∑j,x j^2:=sum_pos' (fun j _=> sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
 have eq:x ⬝ᵥ diagonal (fun _:Fin 5=>(-2:ℝ)) *ᵥ x=(-2)*∑j,x j^2:=by
  unfold dotProduct;rw[mul_sum];apply sum_congr rfl;intro j _
  rw[mulVec_diagonal];ring
 rw[eq];linarith
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem path10_count (A:Matrix V V ℝ)(h:A.IsHermitian)(e:Fin 10→ V)(ind:A.submatrix e e=realMat P):
 5≤{i|h.eigenvalues i<0}.ncard:=by
 let J:=columns e
 let B:=realMat W
 apply countMatrix A h (J*B)
 intro x hx
 have pc:Jᵀ*A*J=realMat P:=(principal e A).trans ind
 have cert:(J*B)ᵀ*A*(J*B)=diagonal (fun _:Fin 5=>(-2:ℝ)):=by
  have e:=congrArg (fun M=> Bᵀ*M*B) pc
  have t:(J*B)ᵀ*A*(J*B)=Bᵀ*realMat P*B:=by simpa only[Matrix.transpose_mul,Matrix.mul_assoc] using e
  exact t.trans realCert
 rw[cert];exact neg2 x hx
end ErdosSparseInertia
end

/- Module ErdosSpectralTwins -/
section
/- Genuine finite spectral-index hypotheses imply the structural contact-twin rule. This is
the step that permits the finite contact graph to stand for graphs of arbitrary order. -/
namespace ErdosSparseInertia
open Matrix Finset SimpleGraph
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowsMul{a b d:Type*}[Fintype b](M:Matrix a b ℝ)(N:Matrix b d ℝ){u v:a}
 (same:M u=M v):(M*N) u=(M*N) v:=by
 funext w
 exact congrArg (fun x:b→ℝ=> x ⬝ᵥ fun j=> N j w) same
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem dotted{a:Type*}[Fintype a](M:Matrix a a ℝ)(x y:a→ℝ):
 SchurTwins.form M x y=x ⬝ᵥ M *ᵥ y:=by
 unfold SchurTwins.form dotProduct mulVec
 apply sum_congr rfl;intro i _
 change ∑j,x i*M i j*y j=x i*(∑j,M i j*y j)
 rw[mul_sum];simp only[mul_assoc]
variable {a b:Type*}[Fintype a][DecidableEq a][Fintype b][DecidableEq b]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem spectralTwins{k:ℕ}(A:Matrix a a ℝ)(h:A.IsHermitian)(T:Matrix a b ℝ)
 (K:Matrix b b ℝ)(ks:Kᵀ=K)(inv:(Tᵀ*A*T)*K=1)(W:Matrix b (Fin k) ℝ)
 (neg:∀x:Fin k→ℝ,x≠0→ x ⬝ᵥ (Wᵀ*(Tᵀ*A*T)*W) *ᵥ x<0)
 (cap:{i|h.eigenvalues i<0}.ncard≤ k)(u v:a)(same:(A*T) u=(A*T) v)
 (zu:A u u=0)(zuv:A u v=0)(zv:A v v=0):A u=A v:=by
 let Q:=A*T*K*Tᵀ*A
 have atp:Aᵀ=A:=by rw[←Matrix.conjTranspose_eq_transpose_of_trivial,h.eq]
 have qtp:Qᵀ=Q:=by dsimp[Q];simp only[Matrix.transpose_mul,Matrix.transpose_transpose,ks,atp,Matrix.mul_assoc]
 have qs (i j:a):Q i j=Q j i:=congrFun (congrFun qtp j) i
 have asy (i j:a):A i j=A j i:=congrFun (congrFun atp j) i
 have qr:Q u=Q v:=rowsMul _ _ (rowsMul _ _ (rowsMul _ _ same))
 have ps (x:a→ℝ):0≤ SchurTwins.form (A-Q) x x:=by
  rw[dotted];exact schurPSD A h T K inv W neg cap x
 have ss (i j:a):(A-Q) i j=(A-Q) j i:=by change A i j-Q i j=A j i-Q j i;rw[asy i j,qs i j]
 have a0:(A-Q) u u=(A-Q) u v:=by change A u u-Q u u=A u v-Q u v;rw[zu,zuv,congrFun qr u,qs v u]
 have a1:(A-Q) u v=(A-Q) v v:=by change A u v-Q u v=A v v-Q v v;rw[zuv,zv,congrFun qr v]
 have fold:=SchurTwins.duplicate (A-Q) ss ps u v a0 a1
 funext w
 have e:=fold w;change A u w-Q u w=A v w-Q v w at e
 rw[congrFun qr w] at e;linarith

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem gateContacts{n:ℕ}(G:SimpleGraph a)[DecidableRel G.Adj](e:Fin n→ a)(u v:a)
 (ct:∀j,G.Adj u (e j) ↔ G.Adj v (e j)):
 ((G.adjMatrix ℝ)*columns e) u=((G.adjMatrix ℝ)*columns e) v:=by
 funext j
 simp only[Matrix.mul_apply,columns,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,SimpleGraph.adjMatrix_apply]
 by_cases h:G.Adj u (e j)
 · simp only[if_pos h,if_pos ((ct j).mp h)]
 · simp only[if_neg h,if_neg (mt (ct j).mpr h)]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem graphContactTwins{n k:ℕ}(G:SimpleGraph a)[DecidableRel G.Adj](e:Fin n→ a)(K:Matrix (Fin n) (Fin n) ℝ)
 (ks:Kᵀ=K)(inv:((columns e)ᵀ*(G.adjMatrix ℝ)*columns e)*K=1)(W:Matrix (Fin n) (Fin k) ℝ)
 (negative:∀x:Fin k→ℝ,x≠0→ x ⬝ᵥ (Wᵀ*((columns e)ᵀ*(G.adjMatrix ℝ)*columns e)*W) *ᵥ x<0)
 (cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤ k)(u v:a)
 (ct:∀j,G.Adj u (e j) ↔ G.Adj v (e j))(uv:¬G.Adj u v):∀w,G.Adj u w ↔ G.Adj v w:=by
 have h:=spectralTwins (G.adjMatrix ℝ) (G.isHermitian_adjMatrix ℝ) (columns e) K ks inv W negative cap u v (gateContacts G e u v ct) (by simp) (by simp[SimpleGraph.adjMatrix_apply,uv]) (by simp)
 intro w;have eq:=congrFun h w
 by_cases a:G.Adj u w <;> by_cases b:G.Adj v w <;> simp_all [SimpleGraph.adjMatrix_apply]
end ErdosSparseInertia
end

/- Module ErdosContactClasses -/
section
/- An actual spectral cap saturated on an invertible induced submatrix makes empty
contacts isolated and equal contacts false twins, on a triangle-free graph of ANY order.
The resulting induced graph of one representative per contact is an exact retract. -/
namespace ErdosSparseInertia
open Finset Matrix SimpleGraph ErdosOddContacts
variable {a b d:Type*}[Fintype a][DecidableEq a][Fintype b][DecidableEq b]
omit [Fintype a] [DecidableEq a] [DecidableEq b] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem zeroRowMul (M:Matrix a b ℝ)(N:Matrix b d ℝ)(u:a)(zero:∀j,M u j=0):∀q,(M*N) u q=0:=by
 intro q;simp [Matrix.mul_apply,zero]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pointEval (K:Matrix a a ℝ)(u v:a):SchurTwins.form K (SchurTwins.point u) (SchurTwins.point v)=K u v:=by
 unfold SchurTwins.form SchurTwins.point;simp [ite_mul,mul_ite]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem spectralEmpty{k:ℕ}(A:Matrix a a ℝ)(h:A.IsHermitian)(T:Matrix a b ℝ)
 (K:Matrix b b ℝ)(ks:Kᵀ=K)(inv:(Tᵀ*A*T)*K=1)(W:Matrix b (Fin k) ℝ)
 (neg:∀x:Fin k→ℝ,x≠0→ x ⬝ᵥ (Wᵀ*(Tᵀ*A*T)*W) *ᵥ x<0)
 (cap:{i|h.eigenvalues i<0}.ncard≤ k)(u:a)(zero:∀j,(A*T) u j=0)(zu:A u u=0):∀w,A u w=0:=by
 let Q:=A*T*K*Tᵀ*A
 have qr:∀w,Q u w=0:=zeroRowMul _ _ _ (zeroRowMul _ _ _ (zeroRowMul _ _ _ zero))
 have atp:Aᵀ=A:=by rw[←Matrix.conjTranspose_eq_transpose_of_trivial,h.eq]
 have qtp:Qᵀ=Q:=by dsimp[Q];simp only[Matrix.transpose_mul,Matrix.transpose_transpose,ks,atp,Matrix.mul_assoc]
 have st:(A-Q)ᵀ=A-Q:=by rw[Matrix.transpose_sub,atp,qtp]
 have sy (i j:a):(A-Q) i j=(A-Q) j i:=congrFun (congrFun st j) i
 have pos (x:a→ℝ):0≤ SchurTwins.form (A-Q) x x:=by rw[dotted];exact schurPSD A h T K inv W neg cap x
 have z0:(A-Q) u u=0:=by change A u u-Q u u=0;rw[zu,qr,sub_zero]
 have hn:=(pointEval (A-Q) u u).trans z0
 intro w
 have z:=SchurTwins.null_orthogonal (A-Q) sy pos (SchurTwins.point u) (SchurTwins.point w) hn
 have z2:=(pointEval (A-Q) u w).symm.trans z
 change A u w-Q u w=0 at z2;rwa[qr,sub_zero]at z2
variable {n k:ℕ} (G:SimpleGraph a)[DecidableRel G.Adj](e:Fin n→ a)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def baseMatrix:Matrix (Fin n) (Fin n) ℝ:=(columns e)ᵀ*(G.adjMatrix ℝ)*columns e
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Saturated (k:ℕ):Prop where
 witness:∃(K:Matrix (Fin n) (Fin n) ℝ)(W:Matrix (Fin n) (Fin k) ℝ), Kᵀ=K ∧ baseMatrix G e*K=1 ∧
  ∀x:Fin k→ℝ,x≠0 → x ⬝ᵥ (Wᵀ*baseMatrix G e*W) *ᵥ x<0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem graphEmptyContact (st:Saturated G e k)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤ k)
 (u:a)(empty:∀i,¬G.Adj u (e i)):∀w,¬G.Adj u w:=by
 obtain ⟨K,W,ks,inv,neg⟩:=st.witness
 have no (j:Fin n):((G.adjMatrix ℝ)*columns e) u j=0:=by
  simp only[Matrix.mul_apply,columns,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,adjMatrix_apply,if_neg (empty j)]
 have z:=spectralEmpty (G.adjMatrix ℝ) (G.isHermitian_adjMatrix ℝ) (columns e) K ks inv W neg cap u no (by simp)
 intro w edge;have h:=z w;simp [SimpleGraph.adjMatrix_apply,edge]at h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem contactFibres (st:Saturated G e k)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤ k)(tri:G.CliqueFree 3)
 (u v:a)(same:number G e u=number G e v):∀w,G.Adj u w ↔ G.Adj v w:=by
 classical
 have ct (i):G.Adj u (e i) ↔ G.Adj v (e i):=by
  rw[G.adj_comm u,G.adj_comm v,←bit G e u i,←bit G e v i,same]
 by_cases hit:∃i,G.Adj u (e i)
 · obtain ⟨i,ui⟩:=hit
   have uv:¬G.Adj u v:=fun edge=> tri {u,v,e i} (SimpleGraph.is3Clique_triple_iff.mpr ⟨edge,ui,(ct i).mp ui⟩)
   obtain ⟨K,W,ks,inv,neg⟩:=st.witness
   exact graphContactTwins G e K ks inv W neg cap u v ct uv
 · have nu:∀i,¬G.Adj u (e i):=fun i h=> hit ⟨i,h⟩
   have nv:∀i,¬G.Adj v (e i):=fun i h=> nu i ((ct i).mpr h)
   intro w;exact iff_of_false (graphEmptyContact G e st cap u nu w) (graphEmptyContact G e st cap v nv w)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem contactRetract (st:Saturated G e k)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤ k)(tri:G.CliqueFree 3):
 ∃r:Set.range (number G e)→ a,(∀p,number G e (r p)=p.val) ∧
 ∀u v,G.Adj u v ↔ G.Adj (r ⟨number G e u,Set.mem_range_self u⟩) (r ⟨number G e v,Set.mem_range_self v⟩):=by
 classical
 let r (p:Set.range (number G e)):=Classical.choose p.property
 have hr (p:Set.range (number G e)):number G e (r p)=p.val:=Classical.choose_spec p.property
 refine ⟨r,hr,?_⟩
 intro u v
 let pp (w:a):Set.range (number G e):=⟨_,Set.mem_range_self w⟩
 have eh (w):∀z,G.Adj (r (pp w)) z ↔ G.Adj w z:=contactFibres G e st cap tri _ _ (hr (pp w))
 exact (eh u v).symm.trans ((G.adj_comm _ _).trans ((eh v _).symm.trans (G.adj_comm _ _)))
end ErdosSparseInertia
end

/- Module ErdosFiniteObstruction -/
section
/- Raw witnesses for an integer graph obstruction. Pure finite checks have no
dependency on real eigenvalues or the spectral theorem. -/
namespace ErdosFiniteObstruction
open Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def cell (a:Array ℕ)(i j:ℕ):Bool:=(a[i]?.getD 0).testBit j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def mat (n:ℕ)(a:Array ℕ):Matrix (Fin n) (Fin n) ℤ:=fun i j=> if cell a i.val j.val then 1 else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def ar (n m:ℕ)(a:Array (Array ℤ)):Matrix (Fin n) (Fin m) ℤ:=fun i j=>((a[i.val]?.getD #[])[j.val]?.getD 0)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def vals (n:ℕ)(a:Array ℤ)(i:Fin n):ℤ:=a[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Gram (n:ℕ)(a:Array ℕ):Prop:=∃W:Matrix (Fin n) (Fin 5) ℤ, ∃d:Fin 5→ℤ,
 (∀j,0< d j) ∧ Wᵀ*mat n a*W=diagonal (fun j=> -d j)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def InvertibleMask (a:Array ℕ):Prop:=∃D:Matrix (Fin 5) (Fin 5) ℤ,∃d:ℤ,0< d ∧ mat 5 a*D=d • (1:Matrix (Fin 5) (Fin 5) ℤ)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Border (n:ℕ)(a:Array ℕ):Prop:=∃(e f:Fin 5→ Fin n)(b:Array ℕ), InvertibleMask b ∧
 (∀i j,cell a (e i).val (e j).val=false) ∧ (∀i j,cell a (f i).val (e j).val=cell b i.val j.val)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Bad (n:ℕ)(a:Array ℕ):Prop:=Border n a ∨ Gram n a
end ErdosFiniteObstruction
end

/- Module ErdosClassificationCell -/
section
/- An actual labelled graph is constrained by an upper graph U, an optional edge
mask O, and a mandatory initial segment. No assertion about a missing site or a
missing endpoint is inferred. All branches preserve the graph, not its edge count. -/
namespace ErdosClassificationCell
open Finset SimpleGraph ErdosSparseInertia ErdosFiniteObstruction
variable {V:Type*}(G:SimpleGraph V)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Model (b n:ℕ)(U O:Array ℕ) where
 f : V→ Fin n
 twins : ∀u u' v v', f u=f u' → f v=f v' → (G.Adj u v ↔ G.Adj u' v')
 mandatory : ∀i:Fin n,i.val< b → ∃u,f u=i
 upper : ∀u v,G.Adj u v → cell U (f u).val (f v).val=true
 lower : ∀u v,cell U (f u).val (f v).val=true → cell O (f u).val (f v).val=false → G.Adj u v
variable {G}{b n:ℕ}{U O:Array ℕ}(M:Model G b n U O)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Present (i:Fin n):Prop:=∃u,M.f u=i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Edge (i j:Fin n):Prop:=∃u v,M.f u=i ∧ M.f v=j ∧ G.Adj u v
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem edgeIff (u v:V):Edge M (M.f u) (M.f v) ↔ G.Adj u v:=by
 constructor
 · rintro ⟨x,y,hx,hy,ed⟩;exact (M.twins x _ y _ hx hy).mp ed
 · intro h;exact ⟨u,v,rfl,rfl,h⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem edgeComm (i j:Fin n):Edge M i j ↔ Edge M j i:=by
 constructor <;> rintro ⟨x,y,hx,hy,ed⟩ <;> exact ⟨y,x,hy,hx,ed.symm⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem edgePresent{i j:Fin n}(e:Edge M i j):Present M i ∧ Present M j:=by
 obtain ⟨x,y,hx,hy,_⟩:=e;exact ⟨⟨x,hx⟩,⟨y,hy⟩⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Pair{n:ℕ}(i j p q:Fin n):Prop:=(p=i ∧ q=j) ∨ (p=j ∧ q=i)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance{n:ℕ}(i j p q:Fin n):Decidable (Pair i j p q):=by unfold Pair;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairEq (i j p q:Fin n)(h:Pair i j p q):Edge M p q ↔ Edge M i j:=by
 rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
 · rfl
 · exact edgeComm M _ _
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def BondOK (n:ℕ)(U O U' O':Array ℕ)(i j:Fin n)(z:Bool):Prop:=
 ∀p q:Fin n,(cell U' p.val q.val=if Pair i j p q then z else cell U p.val q.val) ∧
 (cell O' p.val q.val=if Pair i j p q then false else cell O p.val q.val)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (n:ℕ)(U O U' O':Array ℕ)(i j:Fin n)(z:Bool):Decidable (BondOK n U O U' O' i j z):=by unfold BondOK;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def bond (i j:Fin n)(z:Bool)(eq:Edge M i j ↔ z=true){U' O':Array ℕ}
 (ok:BondOK n U O U' O' i j z):Model G b n U' O' where
 f:=M.f
 twins:=M.twins
 mandatory:=M.mandatory
 upper:=by
  intro u v ed;rw[(ok _ _).1]
  split_ifs with h
  · exact eq.mp ((pairEq M _ _ _ _ h).mp ((edgeIff M _ _).mpr ed))
  · exact M.upper _ _ ed
 lower:=by
  intro u v hU hO;rw[(ok _ _).1]at hU;rw[(ok _ _).2]at hO
  by_cases h:Pair i j (M.f u) (M.f v)
  · rw[if_pos h]at hU
    exact (edgeIff M _ _).mp ((pairEq M _ _ _ _ h).mpr (eq.mpr hU))
  · rw[if_neg h]at hU hO;exact M.lower _ _ hU hO
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def eraseMap{n:ℕ}(i j:Fin (n+1))(hn:0< n):Fin n:=
 ⟨if j.val < i.val then j.val else min (j.val-1) (n-1),by split_ifs <;> omega⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def insertMap{n:ℕ}(i:Fin (n+1))(j:Fin n):Fin (n+1):=
 ⟨if j.val < i.val then j.val else j.val+1,by split_ifs <;> omega⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem invErase{m:ℕ}(i x:Fin (m+1))(hn:0< m)(ne:x≠i):insertMap i (eraseMap i x hn)=x:=by
 have ex:x.val≠i.val:=fun e=> ne (Fin.ext e)
 apply Fin.ext;simp only[insertMap,eraseMap];split_ifs <;> omega
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem invInsert{m:ℕ}(i:Fin (m+1))(j:Fin m)(hn:0< m):eraseMap i (insertMap i j) hn=j:=by
 apply Fin.ext;simp only[eraseMap,insertMap];split_ifs <;> omega
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def DropOK (m:ℕ)(U O U' O':Array ℕ)(i:Fin (m+1)):Prop:=
 ∀p q:Fin m,(cell U' p.val q.val=cell U (insertMap i p).val (insertMap i q).val) ∧
 (cell O' p.val q.val=cell O (insertMap i p).val (insertMap i q).val)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (m:ℕ)(U O U' O':Array ℕ)(i:Fin (m+1)):Decidable (DropOK m U O U' O' i):=by unfold DropOK;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def drop{m:ℕ}(X:Model G b (m+1) U O)(i:Fin (m+1))(hn:0< m)(abs:¬Present X i){U' O':Array ℕ}
 (ok:DropOK m U O U' O' i):Model G b m U' O':=by
 have ex (u:V):X.f u≠i:=fun eq=> abs ⟨u,eq⟩
 have inv (u:V):insertMap i (eraseMap i (X.f u) hn)=X.f u:=invErase _ _ _ (ex u)
 have ge:b ≤ i.val:=by by_contra! h;exact abs (X.mandatory i h)
 refine ⟨fun u=> eraseMap i (X.f u) hn,?_,?_,?_,?_⟩
 · intro u u' v v' uu vv
   apply X.twins
   · simpa only[inv] using congrArg (insertMap i) uu
   · simpa only[inv] using congrArg (insertMap i) vv
 · intro p below
   have old:(insertMap i p).val< b:=by
     have lt:p.val < i.val:=lt_of_lt_of_le below ge
     simpa only[insertMap,if_pos lt] using below
   obtain ⟨v,hv⟩:=X.mandatory _ old
   exact ⟨v,by rw[hv,invInsert]⟩
 · intro u v ed;rw[(ok _ _).1,inv,inv];exact X.upper _ _ ed
 · intro u v hi lo;rw[(ok _ _).1,inv,inv]at hi;rw[(ok _ _).2,inv,inv]at lo;exact X.lower _ _ hi lo

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem short (M:Model G b n U O)(one:V)(le:n≤12):
 ∃r:Fin 12→ V,Nonempty (G →g G.comap r):=by
 classical
 let rep (i:Fin n):V:=if h:Present M i then Classical.choose h else one
 have rp (v:V):M.f (rep (M.f v))=M.f v:=by
  have yes:Present M (M.f v):=⟨v,rfl⟩;dsimp only[rep];rw[dif_pos yes];exact Classical.choose_spec yes
 let f (v:V):Fin 12:=⟨(M.f v).val,by have z:=(M.f v).isLt;omega⟩
 let r (i:Fin 12):V:=if h:i.val< n then rep ⟨i.val,h⟩ else one
 have eq (v:V):r (f v)=rep (M.f v):=by simp[r,f,(M.f v).isLt]
 refine ⟨r,⟨⟨f,fun {u v} uv=>?_⟩⟩⟩
 change G.Adj (r (f u)) (r (f v));rw[eq,eq];exact (M.twins _ _ _ _ (rp u) (rp v)).mpr uv
end ErdosClassificationCell
end

/- Module ErdosClassificationOutcome -/
section
namespace ErdosClassificationCell
open Finset SimpleGraph ErdosSparseInertia ErdosFiniteObstruction
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def size (k:Fin 8):ℕ:=(#[16,13,13,14,14,13,13,13]:Array ℕ)[k.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def template (k:Fin 8):Array ℕ:=(#[#[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279],#[300,312,593,579,1158,3587,3340,2832,4291,4268,4208,4320,3840],#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193],#[12608,10432,12576,10400,1920,1100,547,4122,2069,14416,14384,1802,1669,1551],#[14848,14592,13824,13568,10432,9408,4656,4400,650,325,2092,1043,207,63],#[6528,6432,1856,1808,4296,1218,2100,561,15,6284,6188,1603,1555],#[7680,7424,6784,5168,2632,2376,4272,1348,674,277,139,55,79],#[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63]]:Array (Array ℕ))[k.val]?.getD #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def validSimple (n:ℕ)(A:Array ℕ):Prop:=(∀i:Fin n,cell A i.val i.val=false) ∧ ∀i j:Fin n,cell A i.val j.val=cell A j.val i.val
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (n:ℕ)(A:Array ℕ):Decidable (validSimple n A):=by unfold validSimple;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def validTri (n:ℕ)(A:Array ℕ):Prop:=∀i j k:Fin n,cell A i.val j.val=true → cell A i.val k.val=true → cell A j.val k.val=false
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (n:ℕ)(A:Array ℕ):Decidable (validTri n A):=by unfold validTri;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def covers{V:Type*}(G:SimpleGraph V)(n:ℕ)(A:Array ℕ):Prop:=∃f:V→ Fin n,∀u v,G.Adj u v → cell A (f u).val (f v).val=true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def group{n:ℕ}(s:Array ℕ)(i:Fin n):ℕ:=s[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def classId (i:ℕ):ℕ:=(i-1)/2
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Paired (n:ℕ)(A groups:Array ℕ):Prop:=
 (∀i j:Fin n,cell A i.val j.val=true → ((group groups i=0 → 0 < group groups j) ∧
  (0 < group groups i → 0 < group groups j → classId (group groups i)=classId (group groups j) ∧ group groups i≠group groups j))) ∧
 (∀x i j:Fin n,group groups x=0 → cell A x.val i.val=true → cell A x.val j.val=true →
  classId (group groups i)=classId (group groups j) → group groups i=group groups j)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (n:ℕ)(A groups:Array ℕ):Decidable (Paired n A groups):=by unfold Paired;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def assign (n m:ℕ)(pos:0< m)(row:Array ℕ)(i:Fin n):Fin m:=⟨(row[i.val]?.getD 0)%m,Nat.mod_lt _ pos⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def MapOK (n m:ℕ)(pos:0< m)(U H row:Array ℕ):Prop:=∀i j:Fin n,cell U i.val j.val=true → cell H (assign n m pos row i).val (assign n m pos row j).val=true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (n m:ℕ)(pos:0< m)(U H row:Array ℕ):Decidable (MapOK n m pos U H row):=by unfold MapOK;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
inductive Outcome {V:Type*}(G:SimpleGraph V):Prop where
 | short (r:Fin 12→ V)(mf:Nonempty (G →g G.comap r)):Outcome G
 | small (n:ℕ)(A:Array ℕ)(hn:n≤12)(simple:validSimple n A)(tri:validTri n A)(mf:covers G n A):Outcome G
 | host (k:Fin 8)(mf:covers G (size k) (template k)):Outcome G
 | paired (n:ℕ)(A r:Array ℕ)(simple:validSimple n A)(pc:Paired n A r)(mf:covers G n A):Outcome G
variable {V:Type*}{G:SimpleGraph V}{b n:ℕ}{U O:Array ℕ}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem image (M:Model G b n U O){m:ℕ}{H row:Array ℕ}{pos:0< m}(valid:MapOK n m pos U H row):
 covers G m H:=⟨fun v=> assign n m pos row (M.f v),fun _ _ ed=> valid _ _ (M.upper _ _ ed)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem hostCell (M:Model G b n U O)(k:Fin 8)(row:Array ℕ)(pos:0 < size k)(valid:MapOK n (size k) pos U (template k) row):Outcome G:=
 .host k (image M valid)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem smallCell (M:Model G b n U O)(m:ℕ)(hn:m≤12)(pos:0< m)(H row:Array ℕ)
 (simple:validSimple m H)(tri:validTri m H)(valid:MapOK n m pos U H row):Outcome G:=.small m H hn simple tri (image M valid)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairedCell (M:Model G b n U O)(s:Array ℕ)(simple:validSimple n U)(pc:Paired n U s):Outcome G:=
 .paired n U s simple pc ⟨M.f,fun _ _ uv=> M.upper _ _ uv⟩
end ErdosClassificationCell
end

/- Module ErdosFiniteWeightedBridge -/
section
/- Real weights on a finite host imply a fractional exact half on every
finite graph mapping into it, with no fibre positivity or completeness needed. -/
namespace ErdosFiniteWeightedBridge
open Finset SimpleGraph H14Moment ErdosWeightedHom
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem feasible {m:ℕ}(B:Mat m)(b0:∀i j,0 ≤ B i j)(cert:All B)
 {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](f:V→ Fin m)
 (edge:∀u v,G.Adj u v → 1 ≤ B (f u) (f v)):
 ∃x:V→ℝ,(∀u,0≤ x u ∧ x u≤1) ∧ (∑u,x u)=(Fintype.card V:ℝ)/2 ∧
 25*(∑u,∑v,if G.Adj u v then x u*x v else 0)≤(Fintype.card V:ℝ)^2:=by
 classical
 let e:=Fintype.equivFin V
 let A:Mat (Fintype.card V):=fun i j=> if G.Adj (e.symm i) (e.symm j) then 1 else 0
 let q:Fin (Fintype.card V)→ Fin m:=fun i=> f (e.symm i)
 let w:Wt (Fintype.card V):=fun _=>1
 have pos:∀i,0≤ w i:=fun _=> zero_le_one
 have cmp:∀i j,w i≠0→ w j≠0→ A i j≤ B (q i) (q j):=by
  intro i j _ _;dsimp only [A,q];split
  · exact edge _ _ ‹_›
  · exact b0 _ _
 obtain ⟨x,bd,sz,cost⟩:=transfer A B q w pos cmp (cert _ (positive q w pos))
 have tw:totalW w=(Fintype.card V:ℝ):=by simp [totalW,w]
 rw[tw]at sz cost
 let y:V→ℝ:=fun u=> x (e u)
 refine ⟨y,fun u=> bd (e u),(e.sum_comp x).trans sz,?_⟩
 have join:(∑u,∑v,if G.Adj u v then y u*y v else 0)=qval A x:=by
  let L (i j:Fin (Fintype.card V)):ℝ:=(A i j:ℝ)*x i*x j
  calc
   _=∑u:V,∑v:V,L (e u) (e v):=by
    apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _
    by_cases h:G.Adj u v <;> simp [h,L,A,y]
   _=∑u:V,∑j,L (e u) j:=by apply sum_congr rfl;intro u _;exact e.sum_comp (L (e u))
   _=qval A x:=e.sum_comp (fun i=>∑j,L i j)
 rw[join];exact cost
end ErdosFiniteWeightedBridge
end

/- Module ErdosCycleFrame -/
section
open Finset
/- An integral floor-half on a graph mapped to an odd cycle. The equal-weight cyclic bound is
sharp for its uniform blow-up. The underlying result for the wider generalized Andrásfai class
is due to Bedenknecht–Mota–Reiher–Schacht, arXiv:1609.05712; this is a direct proof. -/
namespace ErdosCycleFrame
open ErdosShortestOdd SimpleGraph
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Frame (n:ℕ) where
 next:Fin n ≃ Fin n
 nbr:Fin n ≃ Fin n
 I:Fin n→ Fin n→ Bool
 pair:∀i j,(if I i j then (1:ℕ) else 0)+(if I (next i) j then 1 else 0)+(if j=next i then 1 else 0)=1
 ind:∀i j k,I i j=true→ I i k=true→¬CycleAdj n j.val k.val
 out:∀i,I i (next i)=false
 attach:∀i j,I i j=true→ CycleAdj n (next i).val j.val→ j=nbr i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem minProduct{n:ℕ}[NeZero n](a b:Fin n→ℝ)(pa:∀i,0≤ a i)(pb:∀i,0≤ b i):
 ∃i,(n:ℝ)^2*a i*b i≤(∑j,a j)*(∑j,b j):=by
 let m:=fun i=> Real.sqrt (a i)*Real.sqrt (b i)
 obtain ⟨i,_,lo⟩:=exists_min_image (univ:Finset (Fin n)) m univ_nonempty
 have h:(n:ℝ)*m i≤∑j,m j:=by simpa using sum_le_sum (s:=univ) (fun j hj=> lo j hj)
 have t:=h.trans (Real.sum_sqrt_mul_sqrt_le univ pa pb)
 have z:0≤(n:ℝ)*m i:=mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
 have k:=pow_le_pow_left₀ z t 2
 dsimp[m]at k
 simp only[mul_pow,Real.sq_sqrt (pa i),Real.sq_sqrt (pb i),Real.sq_sqrt (sum_nonneg fun j _=> pa j),Real.sq_sqrt (sum_nonneg fun j _=> pb j)]at k
 exact ⟨i,by simpa only[mul_assoc] using k⟩
variable {V:Type*}[Fintype V]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def fibre{n:ℕ}(f:V→ Fin n)(i:Fin n):Finset V:=univ.filter fun v=> f v=i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def base{n:ℕ}(h:Frame n)(f:V→ Fin n)(i:Fin n):Finset V:=univ.filter fun v=> h.I i (f v)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem total{n:ℕ}(f:V→ Fin n):∑i,(fibre f i).card=Fintype.card V:=by
 simpa [fibre] using sum_card_fiberwise_eq_card_filter (univ:Finset V) (univ:Finset (Fin n)) f
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem addThree {n:ℕ}(h:Frame n)(f:V→ Fin n)(i:Fin n):
 (base h f i).card+(base h f (h.next i)).card+(fibre f (h.next i)).card=Fintype.card V:=by
 have hh:=sum_congr (s₁:=univ) rfl (fun v _=> h.pair i (f v))
 simpa only[sum_add_distrib,sum_boole,Nat.cast_id,sum_const,card_univ,nsmul_eq_mul,mul_one,base,fibre] using hh
end ErdosCycleFrame
end

/- Module ErdosCycleEdges -/
section
/- Unordered edge accounting. The induced degree-sum identity below is from the merged
@iskamag R2 formalization; compare also @ashnewmanjones's R1 identity. -/
namespace ErdosCycleFrame
open Finset SimpleGraph
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

variable {V:Type}[Fintype V][DecidableEq V]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem crossEdges (G:SimpleGraph V)[DecidableRel G.Adj](T X Y:Finset V)
 (cover:∀u∈T,∀v∈T,G.Adj u v→ (u∈X ∧ v∈Y) ∨ (u∈Y ∧ v∈X)):
 (G.induce (T:Set V)).edgeSet.ncard≤ X.card*Y.card:=by
 have deg (u:V)(hu:u∈T):(T.filter (G.Adj u)).card≤(if u∈X then Y.card else 0)+(if u∈Y then X.card else 0):=by
   let C:=if u∈X then Y else ∅
   let D:=if u∈Y then X else ∅
   have sub:T.filter (G.Adj u)⊆C∪D:=by
    intro v hv;obtain ⟨ht,ed⟩:=mem_filter.mp hv
    rcases cover _ hu _ ht ed with ⟨ux,vy⟩|⟨uy,vx⟩
    · exact mem_union_left _ (by simpa only[C,if_pos ux] using vy)
    · exact mem_union_right _ (by simpa only[D,if_pos uy] using vx)
   have b:=(card_le_card sub).trans (card_union_le C D)
   simpa only[C,D,apply_ite Finset.card,card_empty] using b
 have sumCut (S:Finset V)(z:ℕ):(∑u∈T,if u∈S then z else 0)≤ S.card*z:=by
   calc
    _≤∑u:V,if u∈S then z else 0:=sum_le_univ_sum_of_nonneg fun _=> Nat.zero_le _
    _=S.card*z:=by rw[sum_ite_mem];simp
 have z:=sum_le_sum deg
 rw[←two_mul_induce_edgeSet_ncard,sum_add_distrib]at z
 have a:=sumCut X Y.card;have b:=sumCut Y X.card;rw[Nat.mul_comm Y.card X.card]at b
 omega
end ErdosCycleFrame
end

/- Module ErdosRealTransfer -/
section
/- Real specialization of the two-coordinate pipage rounding in @bigdegenenergy #260573 and the general-cost variant in merged @damred #344721. The unordered edge count uses @iskamag. This is infrastructure for transporting irrational certified capacities to actual integer halves. -/
namespace ErdosRealRounding
open Finset SimpleGraph
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) {a b : V} (hab : a ≠ b) (t : ℝ) :
    let xt : V → ℝ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℝ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℝ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

end ErdosRealRounding
end

/- Module ErdosRealPipage -/
section
/- Real specialization of the two-coordinate pipage rounding in @bigdegenenergy #260573 and the general-cost variant in merged @damred #344721. The unordered edge count uses @iskamag. This is infrastructure for transporting irrational certified capacities to actual integer halves. -/
namespace ErdosRealRounding
open Finset SimpleGraph
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℝ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℝ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℝ) = (k : ℝ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℝ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℝ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℝ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℝ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℝ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℝ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℝ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) < (1 : ℝ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℝ := min (x a) (1 - x b)
      let d2 : ℝ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℝ → (V → ℝ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℝ, ∑ v : V, step t v = (k : ℝ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℝ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℝ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℝ → ℝ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℝ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℝ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

end ErdosRealRounding
end

/- Module ErdosRealHalf -/
section
/- Real specialization of the two-coordinate pipage rounding in @bigdegenenergy #260573 and the general-cost variant in merged @damred #344721. The unordered edge count uses @iskamag. This is infrastructure for transporting irrational certified capacities to actual integer halves. -/
namespace ErdosRealRounding
open Finset SimpleGraph
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (L:ℝ) (hL:0≤ L)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm:(Fintype.card V:ℝ)/2≤∑v:V,x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ 2*L) :
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤ L := by
  have hh : (2:ℕ)*(Fintype.card V/2) ≤ Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2:ℝ)*((Fintype.card V/2:ℕ):ℝ)≤(Fintype.card V:ℝ):=by exact_mod_cast hh
  have hsum : ((Fintype.card V/2:ℕ):ℝ)≤∑v:V,x v:=by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[hk0];rfl, ?_⟩
    have eq:=ErdosCycleFrame.two_mul_induce_edgeSet_ncard G (∅:Finset V)
    simp only [sum_empty] at eq
    have he:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by omega
    rw[he];exact_mod_cast hL
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℝ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℝ := (k : ℝ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℝ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℝ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨S,hSk,?_⟩
    have eq: (2:ℝ)*((G.induce (S:Set V)).edgeSet.ncard:ℝ)=((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ):=by
      exact_mod_cast ErdosCycleFrame.two_mul_induce_edgeSet_ncard G S
    linarith [hSQ,hy_edge,hedge]
end ErdosRealRounding
end

/- Module ErdosHostBridge -/
section
/- End-to-end transfer of a real-weight polynomial bound on any finite host to
an actual integer sparse floor-half on a graph. No duplicate-vertex, even-order,
rationality, onto-map, or positive-fibre hypothesis is needed. -/
namespace ErdosHostBridge
open Finset SimpleGraph H14Moment ErdosWeightedHom
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem graph {m:ℕ}(B:Mat m)(b0:∀i j,0 ≤ B i j)(cert:All B)
 {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](f:V→ Fin m)
 (edge:∀u v,G.Adj u v → 1 ≤ B (f u) (f v)):
 ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 obtain ⟨x,box,mass,cost⟩:=ErdosFiniteWeightedBridge.feasible B b0 cert G f edge
 obtain ⟨S,sz,le⟩:=ErdosRealRounding.round_to G x ((Fintype.card V:ℝ)^2/50) (by positivity) box mass.ge (by linarith)
 refine ⟨S,sz,?_⟩
 have h:50*((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤(Fintype.card V:ℝ)^2:=by linarith
 exact_mod_cast h
end ErdosHostBridge
end

/- Module ErdosOutcomeTransfer -/
section
/- The exact four terminal interfaces of the negative-index-four census all
imply an actual integral half, given their respective explicitly weighted
inequalities. The latter are hypotheses here, never an oracle. -/
namespace ErdosOutcomeTransfer
open Finset SimpleGraph H14Moment ErdosWeightedHom ErdosFiniteObstruction ErdosClassificationCell
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def zmat {n:ℕ}(a:Fin n→ Fin n→ Bool):Mat n:=fun i j=> if a i j then 1 else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def atlas (n:ℕ)(A:Array ℕ):Mat n:=zmat fun i j=> cell A i.val j.val
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def SmallOK:Prop:=∀n:ℕ,n≤12→∀a:Fin n→ Fin n→ Bool,
 (∀i,a i i=false) → (∀i j,a i j=a j i) →
 (∀i j k,a i j=true → a i k=true → a j k=false) → All (zmat a)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def HostsOK:Prop:=∀k:Fin 8,All (atlas (size k) (template k))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def PairedOK:Prop:=∀n:ℕ,∀A g:Array ℕ,validSimple n A → Paired n A g → All (atlas n A)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def End {V:Type}[Fintype V](G:SimpleGraph V):Prop:=
 ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem lift {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 {n:ℕ}{A:Array ℕ}(f:covers G n A)(cert:All (atlas n A)):End G:=by
 obtain ⟨p,hp⟩:=f
 apply ErdosHostBridge.graph (atlas n A) _ cert G p
 · intro i j ed;simp [atlas,zmat,hp i j ed]
 · intro i j;unfold atlas zmat;split <;> decide
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem solve {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (tri:G.CliqueFree 3)(s:SmallOK)(h:HostsOK)(p:PairedOK)(o:Outcome G):End G:=by
 classical
 cases o with
 | short r hom =>
  let a (i j:Fin 12):Bool:=decide (G.Adj (r i) (r j))
  have a0:∀i,a i i=false:=fun i=> by simp [a]
  have sym:∀i j,a i j=a j i:=fun i j=> by simp only[a,G.adj_comm (r i) (r j)]
  have tr:∀i j k,a i j=true → a i k=true → a j k=false:=by
   intro i j k ij ik
   apply decide_eq_false
   intro jk
   exact tri {r i,r j,r k} (is3Clique_triple_iff.mpr ⟨of_decide_eq_true ij,of_decide_eq_true ik,jk⟩)
  obtain ⟨f⟩:=hom
  apply ErdosHostBridge.graph (zmat a) _ (s 12 (by decide) a a0 sym tr) G f
  · intro u v ed
    have q:G.Adj (r (f u)) (r (f v)):=f.map_rel' ed
    simp [zmat,a,q]
  · intro i j;unfold zmat;split <;> decide
 | small n A hn simple tri' f =>
  exact lift G f (s n hn _ simple.1 simple.2 tri')
 | host i f => exact lift G f (h i)
 | paired n A g simple paired f => exact lift G f (p n A g simple paired)
end ErdosOutcomeTransfer
end

/- Module ErdosH9BoundaryMaps26 -/
section
/- Four possible zero sites map (regardless of the remaining arbitrary real weights) to the checked paired cube. Two others map to the eight-site Andrásfai graph. No reclassification of all graphs on at most twelve sites is needed. -/
namespace ErdosH9BoundaryMaps26
open Finset H14Moment ErdosH9TypedCore25 ErdosWeightedHom ErdosAndTemplate
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def wig (i j:Fin 8):Bool:=decide (Arc 3 i j)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev W:=ErdosOutcomeTransfer.zmat wig
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def f6 (i:Site):Fin 15:=(#[7,9,8,7,10,9,0,2,4,3,1,0,0]:Array (Fin 15))[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem face6 (cube:ErdosWeightedHom.All B3Fold.graph)(w:Wt 13)(nn:∀i,0≤ w i)(zero:w 6=0):Sol graph w:=by
 apply transfer graph B3Fold.graph f6 w nn _ (cube _ (positive f6 w nn))
 have cert:∀i j:Site,i≠6→ j≠6→ graph i j≤ B3Fold.graph (f6 i) (f6 j):=by decide +kernel
 intro i j hi hj;apply cert
 · rintro rfl;exact hi zero
 · rintro rfl;exact hj zero
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def f7 (i:Site):Fin 15:=(#[7,9,7,8,9,10,2,0,4,3,0,1,0]:Array (Fin 15))[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem face7 (cube:ErdosWeightedHom.All B3Fold.graph)(w:Wt 13)(nn:∀i,0≤ w i)(zero:w 7=0):Sol graph w:=by
 apply transfer graph B3Fold.graph f7 w nn _ (cube _ (positive f7 w nn))
 have cert:∀i j:Site,i≠7→ j≠7→ graph i j≤ B3Fold.graph (f7 i) (f7 j):=by decide +kernel
 intro i j hi hj;apply cert
 · rintro rfl;exact hi zero
 · rintro rfl;exact hj zero
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def f8 (i:Site):Fin 8:=(#[0,0,1,7,1,7,2,6,0,4,3,5,4]:Array (Fin 8))[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem face8 (wiggle:ErdosWeightedHom.All W)(w:Wt 13)(nn:∀i,0≤ w i)(zero:w 8=0):Sol graph w:=by
 apply transfer graph W f8 w nn _ (wiggle _ (positive f8 w nn))
 have cert:∀i j:Site,i≠8→ j≠8→ graph i j≤ W (f8 i) (f8 j):=by decide +kernel
 intro i j hi hj;apply cert
 · rintro rfl;exact hi zero
 · rintro rfl;exact hj zero
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def f9 (i:Site):Fin 8:=(#[0,0,1,7,1,7,2,6,4,0,3,5,4]:Array (Fin 8))[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem face9 (wiggle:ErdosWeightedHom.All W)(w:Wt 13)(nn:∀i,0≤ w i)(zero:w 9=0):Sol graph w:=by
 apply transfer graph W f9 w nn _ (wiggle _ (positive f9 w nn))
 have cert:∀i j:Site,i≠9→ j≠9→ graph i j≤ W (f9 i) (f9 j):=by decide +kernel
 intro i j hi hj;apply cert
 · rintro rfl;exact hi zero
 · rintro rfl;exact hj zero
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def f10 (i:Site):Fin 15:=(#[7,9,7,8,9,10,2,1,4,3,0,1,0]:Array (Fin 15))[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem face10 (cube:ErdosWeightedHom.All B3Fold.graph)(w:Wt 13)(nn:∀i,0≤ w i)(zero:w 10=0):Sol graph w:=by
 apply transfer graph B3Fold.graph f10 w nn _ (cube _ (positive f10 w nn))
 have cert:∀i j:Site,i≠10→ j≠10→ graph i j≤ B3Fold.graph (f10 i) (f10 j):=by decide +kernel
 intro i j hi hj;apply cert
 · rintro rfl;exact hi zero
 · rintro rfl;exact hj zero
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def f11 (i:Site):Fin 15:=(#[7,9,8,7,10,9,1,2,4,3,1,0,0]:Array (Fin 15))[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem face11 (cube:ErdosWeightedHom.All B3Fold.graph)(w:Wt 13)(nn:∀i,0≤ w i)(zero:w 11=0):Sol graph w:=by
 apply transfer graph B3Fold.graph f11 w nn _ (cube _ (positive f11 w nn))
 have cert:∀i j:Site,i≠11→ j≠11→ graph i j≤ B3Fold.graph (f11 i) (f11 j):=by decide +kernel
 intro i j hi hj;apply cert
 · rintro rfl;exact hi zero
 · rintro rfl;exact hj zero
end ErdosH9BoundaryMaps26
end

/- Module ErdosPhysicalShrink25 -/
section
/- A physical subset containing at least half the total load can be scaled
without changing relative weights. Its exact homogeneous margin is the
'dilated half' row in the old finite-host certificate banks. -/
namespace ErdosPhysicalShrink25
open Finset H14Moment
variable {n:ℕ}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Sol (A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem scaleQ (A:Mat n)(x:Wt n)(t:ℝ):qval A (fun i=> t*x i)=t^2*qval A x:=by
 unfold qval;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
/- The selected vector need not be the indicator of a single subset; the
maximum allowed load and the cost may be any actual fractional vector. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem scaleDown (A:Mat n)(w y:Wt n)(nn:∀i,0≤ w i)(box:∀i,0≤ y i ∧ y i≤ w i)
 (big:totalW w≤2*totalW y)(afford:25*qval A y≤4*(totalW y)^2):Sol A w:=by
 have wp:0≤ totalW w:=sum_nonneg fun i _=> nn i
 by_cases zero:totalW y=0
 · have wz:totalW w=0:=by linarith
   refine ⟨fun _=>0,fun i=>⟨le_rfl,nn i⟩,?_,?_⟩ <;> simp [wz,totalW,qval]
 · have yp:0< totalW y:=lt_of_le_of_ne (sum_nonneg (s:=univ) (f:=y) fun i _=>(box i).1) (Ne.symm zero)
   let t:=totalW w/(2*totalW y)
   have tp:0≤ t:=div_nonneg wp (by positivity)
   have tt:t≤1:=by unfold t;exact (div_le_one₀ (by positivity)).mpr big
   have mul:t*(2*totalW y)=totalW w:=by unfold t;field_simp
   refine ⟨fun i=> t*y i,fun i=>⟨mul_nonneg tp (box i).1,(mul_le_of_le_one_left (box i).1 tt).trans (box i).2⟩,?_,?_⟩
   · unfold totalW;rw[←mul_sum];linarith only[mul]
   · rw[scaleQ];have h:=mul_le_mul_of_nonneg_left afford (sq_nonneg t)
     calc 25*(t^2*qval A y) = t^2*(25*qval A y) :=by ring
          _ ≤ t^2*(4*(totalW y)^2):=h
          _ = (t*(2*totalW y))^2:=by ring
          _ = (totalW w)^2:=by rw[mul]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem dilated (A:Mat n)(w:Wt n)(S:Finset (Fin n))(nn:∀i,0≤ w i)
 (big:totalW w≤2*lval (indicator S) w)(no:¬Sol A w):
 4*(lval (indicator S) w)^2<25*qval (masked A S) w:=by
 by_contra! h;apply no
 have mass : totalW (H14Moment.restrict S w)=lval (indicator S) w := (indicatorL S w).symm
 apply scaleDown A w (H14Moment.restrict S w) nn
 · intro i;by_cases mem:i∈S <;> simp [H14Moment.restrict,mem,nn]
 · rw[mass];exact big
 · rw[mass,←maskQ];exact h
end ErdosPhysicalShrink25
end

/- Module ErdosH9ExtendedCore25 -/
section
/- Simultaneous physical pivots and proportional-subset policies in the exact
legacy finite-host row convention, with a quadratic contradiction assembled
by Lean rather than through an external field or LP checker. -/
namespace ErdosH9ExtendedCore25
open Finset H14Moment ErdosH9TypedCore25
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Dilation:=ℕ×ℕ
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Cell extends ErdosH9TypedCore25.Cell where
 dilations:List Dilation

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def pscore (p:RawPivot):Mat 13:=fun i j=>(200*(p.2.2:ℤ))*(25*cand graph (point p) (sites p.1) i j-2*normMat 13 i j)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def dscore (d:Dilation):Mat 13:=fun i j=>(400*(d.2:ℤ))*(25*masked graph (sites d.1) i j-4*out (indicator (sites d.1)) (indicator (sites d.1)) i j)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def score (c:Cell):Mat 13:=fun i j=> residual c.toCell i j+(qsum c.piv pscore i j+qsum c.dilations dscore i j)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Domain (c:Cell)(w:Wt 13):Prop:=ErdosH9TypedCore25.Domain c.toCell w ∧ ∀ d∈c.dilations,totalW w≤2*lval (indicator (sites d.1)) w
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Valid (c:Cell):Prop:=c.piv≠[] ∧ (∀p∈c.piv,point p∉sites p.1 ∧ 0< p.2.2) ∧ (∀d∈c.dilations,0< d.2) ∧ ∀i j,score c i j≤0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (c:Cell):Decidable (Valid c):=by unfold Valid;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem valSub{n:ℕ}(A B:Mat n)(w:Wt n):qval (fun i j=> A i j-B i j) w=qval A w-qval B w:=by simp [qval,sub_mul,sum_sub_distrib]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem posList{α:Type}(xs:List α)(f:α→ℝ)(ne:xs≠[])(pp:∀x∈xs,0< f x):0<(xs.map f).sum:=by
 cases xs with
 | nil=> exact False.elim (ne rfl)
 | cons x xs=>
  simp only[List.map_cons,List.sum_cons];apply add_pos_of_pos_of_nonneg (pp x (by simp));apply List.sum_nonneg
  intro v hv;obtain ⟨a,ma,rfl⟩:=List.mem_map.mp hv;exact (pp a (List.mem_cons_of_mem _ ma)).le
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem weak (c:Cell)(w:Wt 13)(z:Domain c w):0≤ qval (residual c.toCell) w:=by
 unfold ErdosH9TypedCore25.residual;rw[valAdd,qsumEval,qsumEval];apply add_nonneg
 · apply List.sum_nonneg;intro q hq;obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hq
   unfold product;rw[valScale,valSym];obtain ⟨l,r⟩:=z.1.1 t ht;positivity
 · apply List.sum_nonneg;intro q hq;obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hq
   unfold square;rw[valScale,valSym];have sq:=sq_nonneg (lval (row c.toCell t.1) w)
   exact mul_nonneg (by positivity) (by nlinarith only[sq])
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem pstrict (c:Cell)(v:Valid c)(w:Wt 13)(nn:∀i,0≤ w i)(z:Domain c w)(no:¬ErdosPhysicalShrink25.Sol graph w)(p:RawPivot)(mp:p∈c.piv):0< qval (pscore p) w:=by
 obtain ⟨ni,m⟩:=v.2.1 p mp;obtain ⟨lo,hi⟩:=z.1.2 p mp
 obtain ⟨cap,sz⟩:=capsFill (point p) (sites p.1) ni w nn lo hi
 have high:(totalW w)^2<25*qval graph (fillWeight (point p) (sites p.1) w):=lt_of_not_ge (fun h=> no ⟨_,cap,sz,h⟩)
 have f:=costFill graph (by decide +kernel) (point p) ((by decide +kernel : ∀j,graph j j=0) _) (sites p.1) w
 unfold pscore;rw[valScale,valSub,valScale,valScale,valNorm];apply mul_pos (by exact_mod_cast Nat.mul_pos (by decide : 0<200) m)
 push_cast;linarith only[high,f]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem dstrict (c:Cell)(v:Valid c)(w:Wt 13)(nn:∀i,0≤ w i)(z:Domain c w)(no:¬ErdosPhysicalShrink25.Sol graph w)(d:Dilation)(md:d∈c.dilations):0< qval (dscore d) w:=by
 have m:=v.2.2.1 d md;have h:=ErdosPhysicalShrink25.dilated graph w (sites d.1) nn (z.2 d md) no
 unfold dscore;rw[valScale,valSub,valScale,valScale,valOut];apply mul_pos (by exact_mod_cast Nat.mul_pos (by decide : 0<400) m)
 push_cast;nlinarith only[h]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem close (c:Cell)(v:Valid c)(w:Wt 13)(nn:∀i,0≤ w i)(z:Domain c w):ErdosPhysicalShrink25.Sol graph w:=by
 by_contra no
 have p:=posList c.piv (fun e=> qval (pscore e) w) v.1 (pstrict c v w nn z no)
 have d:0≤(c.dilations.map fun e=> qval (dscore e) w).sum:=by
  apply List.sum_nonneg;intro q hq;obtain ⟨e,he,rfl⟩:=List.mem_map.mp hq;exact (dstrict c v w nn z no e he).le
 have non:=valMono (score c) (fun _ _=>0) w v.2.2.2 nn
 have zero:qval (fun _ _:Site=>0) w=0:=by simp[qval]
 rw[zero]at non;unfold score at non;rw[valAdd,valAdd,qsumEval,qsumEval]at non
 linarith only[weak c w z,p,d,non]
end ErdosH9ExtendedCore25
end

/- Module ErdosH9OpenScore25 -/
section
namespace ErdosH9OpenScore25
open Finset H14Moment ErdosH9TypedCore25 ErdosH9ExtendedCore25
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Cell:=ErdosH9ExtendedCore25.Cell
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Domain:=ErdosH9ExtendedCore25.Domain
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Policies (c:Cell):Prop:=c.piv≠[] ∧ (∀p∈c.piv,point p∉sites p.1 ∧ 0< p.2.2) ∧ (∀d∈c.dilations,0< d.2)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (c:Cell):Decidable (Policies c):=by unfold Policies;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem valSub{n:ℕ}(A B:Mat n)(w:Wt n):qval (fun i j=> A i j-B i j) w=qval A w-qval B w:=by simp [qval,sub_mul,sum_sub_distrib]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem posList{α:Type}(xs:List α)(f:α→ℝ)(ne:xs≠[])(pp:∀x∈xs,0< f x):0<(xs.map f).sum:=by
 cases xs with
 | nil=> exact False.elim (ne rfl)
 | cons x xs=>
  simp only[List.map_cons,List.sum_cons];apply add_pos_of_pos_of_nonneg (pp x (by simp));apply List.sum_nonneg
  intro v hv;obtain ⟨a,ma,rfl⟩:=List.mem_map.mp hv;exact (pp a (List.mem_cons_of_mem _ ma)).le
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem weak (c:Cell)(w:Wt 13)(z:Domain c w):0≤ qval (residual c.toCell) w:=by
 unfold ErdosH9TypedCore25.residual;rw[valAdd,qsumEval,qsumEval];apply add_nonneg
 · apply List.sum_nonneg;intro q hq;obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hq
   unfold product;rw[valScale,valSym];obtain ⟨l,r⟩:=z.1.1 t ht;positivity
 · apply List.sum_nonneg;intro q hq;obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hq
   unfold square;rw[valScale,valSym];have sq:=sq_nonneg (lval (row c.toCell t.1) w)
   exact mul_nonneg (by positivity) (by nlinarith only[sq])
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem pstrict (c:Cell)(v:Policies c)(w:Wt 13)(nn:∀i,0≤ w i)(z:Domain c w)(no:¬ErdosPhysicalShrink25.Sol graph w)(p:RawPivot)(mp:p∈c.piv):0< qval (pscore p) w:=by
 obtain ⟨ni,m⟩:=v.2.1 p mp;obtain ⟨lo,hi⟩:=z.1.2 p mp
 obtain ⟨cap,sz⟩:=capsFill (point p) (sites p.1) ni w nn lo hi
 have high:(totalW w)^2<25*qval graph (fillWeight (point p) (sites p.1) w):=lt_of_not_ge (fun h=> no ⟨_,cap,sz,h⟩)
 have f:=costFill graph (by decide +kernel) (point p) ((by decide +kernel : ∀j,graph j j=0) _) (sites p.1) w
 unfold pscore;rw[valScale,valSub,valScale,valScale,valNorm];apply mul_pos (by exact_mod_cast Nat.mul_pos (by decide : 0<200) m)
 push_cast;linarith only[high,f]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem dstrict (c:Cell)(v:Policies c)(w:Wt 13)(nn:∀i,0≤ w i)(z:Domain c w)(no:¬ErdosPhysicalShrink25.Sol graph w)(d:Dilation)(md:d∈c.dilations):0< qval (dscore d) w:=by
 have m:=v.2.2 d md;have h:=ErdosPhysicalShrink25.dilated graph w (sites d.1) nn (z.2 d md) no
 unfold dscore;rw[valScale,valSub,valScale,valScale,valOut];apply mul_pos (by exact_mod_cast Nat.mul_pos (by decide : 0<400) m)
 push_cast;nlinarith only[h]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem positive (c:Cell)(v:Policies c)(w:Wt 13)(nn:∀i,0≤ w i)(z:Domain c w)(no:¬ErdosPhysicalShrink25.Sol graph w):0< qval (ErdosH9ExtendedCore25.score c) w:=by
 have p:=posList c.piv (fun e=> qval (pscore e) w) v.1 (pstrict c v w nn z no)
 have d:0≤(c.dilations.map fun e=> qval (dscore e) w).sum:=by
  apply List.sum_nonneg;intro q hq;obtain ⟨e,he,rfl⟩:=List.mem_map.mp hq;exact (dstrict c v w nn z no e he).le
 unfold ErdosH9ExtendedCore25.score;rw[valAdd,valAdd,qsumEval,qsumEval];linarith only[weak c w z,p,d]
end ErdosH9OpenScore25
end

/- Module ErdosPhysicalTangent25 -/
section
/- Weighted sparse-half necessity from any two fractional, mutually compatible
independent reservoirs. Homogeneous in the original weights, evaluated on the
actual physical adjacency rather than only on a numerical surrogate. -/
namespace ErdosPhysicalTangent25
open Finset H14Moment ErdosPhysicalShrink25
variable {n:ℕ}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem scaledLeft (A:Mat n)(x y:Wt n)(t:ℝ):form A (fun i=> t*x i) y=t*form A x y:=by
 unfold form;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem scaledRight (A:Mat n)(x y:Wt n)(t:ℝ):form A x (fun i=> t*y i)=t*form A x y:=by
 unfold form;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem mixed (A:Mat n)(sy:∀i j,A i j=A j i)(x y:Wt n)(t:ℝ):
 qval A (fun i=> x i+t*y i)=qval A x+2*t*form A x y+t^2*qval A y:=by
 change form A (fun i=> x i+t*y i) (fun i=> x i+t*y i)=form A x x+2*t*form A x y+t^2*form A y y
 rw[formAddL,formAddR,formAddR,scaledRight,scaledRight,scaledLeft,scaledLeft,formSwap A sy y x];ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem product (A:Mat n)(sy:∀i j,A i j=A j i)(w u v:Wt n)(wn:∀i,0≤ w i)(un:∀i,0≤ u i)(vn:∀i,0≤ v i)
 (box:∀i,u i+v i≤ w i)(zeroU:qval A u=0)(zeroV:qval A v=0)(big:totalW w≤2*(totalW u+totalW v))(no:¬Sol A w):
 2*totalW u< totalW w ∧ 2*(totalW v)*(totalW w)^2<(50*totalW w-100*totalW u)*form A u v:=by
 have ux:∀i,0≤ u i ∧ u i≤ w i:=fun i=>⟨un i,by linarith only[box i,vn i]⟩
 have small:2*totalW u< totalW w:=by
  by_contra! h;apply no;apply scaleDown A w u wn ux h;rw[zeroU,mul_zero];exact mul_nonneg (by norm_num) (sq_nonneg _)
 have pos:0< totalW v:=by linarith only[small,big]
 let t:ℝ:=(totalW w/2-totalW u)/totalW v
 have tp:0≤ t:=div_nonneg (by linarith only[small]) pos.le
 have tt:t≤1:=by unfold t;apply (div_le_one₀ pos).mpr;linarith only[big]
 have tm:t*totalW v=totalW w/2-totalW u:=div_mul_cancel₀ _ pos.ne'
 have actual:(totalW w)^2<25*qval A (fun i=> u i+t*v i):=by
  apply lt_of_not_ge;intro affordable;apply no
  refine ⟨_,fun i=>⟨add_nonneg (un i) (mul_nonneg tp (vn i)),(add_le_add_right (mul_le_of_le_one_left (vn i) tt) (u i)).trans (box i)⟩,?_,affordable⟩
  simp only[totalW,sum_add_distrib,←mul_sum];linarith only[tm]
 rw[mixed A sy,zeroU,zeroV]at actual
 have h:=mul_lt_mul_of_pos_right actual pos
 have eq:=congrArg (fun q:ℝ=> q*form A u v) tm
 exact ⟨small,by nlinarith only[h,eq]⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem tangent (A:Mat n)(sy:∀i j,A i j=A j i)(w u v:Wt n)(wn:∀i,0≤ w i)(un:∀i,0≤ u i)(vn:∀i,0≤ v i)
 (box:∀i,u i+v i≤ w i)(zeroU:qval A u=0)(zeroV:qval A v=0)(big:totalW w≤2*(totalW u+totalW v))(no:¬Sol A w)(t:ℝ)(ht:t<50):
 2*totalW v*((50-2*t)*totalW w+100*totalW u)<(50-t)^2*form A u v:=by
 obtain ⟨su,e⟩:=product A sy w u v wn un vn box zeroU zeroV big no
 have vp:0≤ totalW v:=sum_nonneg fun i _=> vn i
 have den:0<50*totalW w-100*totalW u:=by linarith only[su]
 have g:=mul_lt_mul_of_pos_left e (sq_pos_of_pos (sub_pos.mpr ht));have s:=mul_nonneg vp (sq_nonneg (100*totalW u-t*totalW w))
 apply lt_of_mul_lt_mul_left (a:=50*totalW w-100*totalW u) _ den.le
 nlinarith only[g,s]
end ErdosPhysicalTangent25
end

/- Module ErdosPhysicalTangentMatrix25 -/
section
/- Soundness of integer-coded tangent inequalities for the actual host, not
merely their scalar projections. Inputs can be arbitrary fractional independent
reservoirs with compatible box bounds. -/
namespace ErdosPhysicalTangentMatrix25
open Finset H14Moment ErdosPhysicalShrink25
variable {n:ℕ}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def bil (A:Mat n)(a b:Vec n):Mat n:=fun i j=> A i j*a i*b j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def piece (a:Vec n)(w:Wt n):Wt n:=fun i=>(a i:ℝ)*w i/100
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem pieceMass (a:Vec n)(w:Wt n):lval a w=100*totalW (piece a w):=by
 unfold lval totalW piece;rw[mul_sum];apply sum_congr rfl;intro i _;ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem pieceForm (A:Mat n)(a b:Vec n)(w:Wt n):qval (bil A a b) w=10000*form A (piece a w) (piece b w):=by
 unfold qval form piece bil;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;push_cast;ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def side (t:ℤ)(a:Vec n):Vec n:=fun i=>(50-2*t)+a i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def margin (A:Mat n)(a b:Vec n)(t:ℤ):Mat n:=fun i j=>(50-t)^2*(bil A a b i j+bil A b a i j)+(-200)*sym b (side t a) i j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem sideMass (t:ℤ)(a:Vec n)(w:Wt n):lval (side t a) w=(50-2*(t:ℝ))*totalW w+lval a w:=by
 unfold lval totalW side;simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,add_mul,sum_add_distrib,←mul_sum]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Compatible (A:Mat n)(a b:Vec n):Prop:=(∀i,0≤ a i ∧ 0≤ b i ∧ a i+b i≤100) ∧ (∀i j,bil A a a i j=0) ∧ (∀i j,bil A b b i j=0)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Covered (a b:Vec n)(w:Wt n):Prop:=50*totalW w≤ lval a w+lval b w
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (A:Mat n)(a b:Vec n):Decidable (Compatible A a b):=by unfold Compatible;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem zeroEnergy (A:Mat n)(a:Vec n)(w:Wt n)(h:∀i j,bil A a a i j=0):qval A (piece a w)=0:=by
 have eq:bil A a a=fun _ _=>0:=funext fun i=> funext (h i)
 have x:=pieceForm A a a w;rw[eq]at x;simp only[qval,Int.cast_zero,zero_mul,sum_const_zero]at x
 change form A (piece a w) (piece a w)=0;linarith only[x]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem necessary (A:Mat n)(sy:∀i j,A i j=A j i)(a b:Vec n)(t:ℤ)(ht:t<50)(comp:Compatible A a b)(w:Wt n)(nn:∀i,0≤ w i)(cov:Covered a b w)(bad:¬Sol A w):0< qval (margin A a b t) w:=by
 have pa:∀i,0≤ piece a w i:=fun i=> div_nonneg (mul_nonneg (by exact_mod_cast (comp.1 i).1) (nn i)) (by norm_num)
 have pb:∀i,0≤ piece b w i:=fun i=> div_nonneg (mul_nonneg (by exact_mod_cast (comp.1 i).2.1) (nn i)) (by norm_num)
 have box (i):piece a w i+piece b w i≤ w i:=by
  have h:(a i:ℝ)+(b i:ℝ)≤100:=by exact_mod_cast (comp.1 i).2.2
  have s:=mul_le_mul_of_nonneg_right h (nn i);unfold piece;nlinarith only[s]
 have cm:totalW w≤2*(totalW (piece a w)+totalW (piece b w)):=by unfold Covered at cov;rw[pieceMass,pieceMass]at cov;linarith only[cov]
 have phys:=ErdosPhysicalTangent25.tangent A sy w (piece a w) (piece b w) nn pa pb box (zeroEnergy A a w comp.2.1) (zeroEnergy A b w comp.2.2) cm bad (t:ℝ) (by exact_mod_cast ht)
 unfold margin;rw[valAdd,valScale,valScale,valAdd,pieceForm,pieceForm,formSwap A sy (piece b w) (piece a w),valSym,sideMass,pieceMass,pieceMass];push_cast;nlinarith only[phys]
end ErdosPhysicalTangentMatrix25
end

/- Module ErdosH9TangentCore25 -/
section
/- Typed H9 portfolios permitting separate three-colour and two-independent
policies. Every numerical cross-shore term is interpreted on the true adjacency. -/
namespace ErdosH9TangentCore25
open H14Moment ErdosH9TypedCore25 ErdosPhysicalTangentMatrix25
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Recipe:=ℕ×ℕ×ℤ×ℕ
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Cell where
 base:ErdosH9ExtendedCore25.Cell
 tangents:List Recipe

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def score (c:Cell)(t:Recipe):Mat 13:=fun i j=>(t.2.2.2:ℤ)*margin graph (row c.base.toCell t.1) (row c.base.toCell t.2.1) t.2.2.1 i j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def combined (c:Cell):Mat 13:=fun i j=>10000*ErdosH9ExtendedCore25.score c.base i j+qsum c.tangents (score c) i j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Valid (c:Cell):Prop:=ErdosH9OpenScore25.Policies c.base ∧
 (∀ t∈c.tangents, t.2.2.1<50 ∧ Compatible graph (row c.base.toCell t.1) (row c.base.toCell t.2.1)) ∧ ∀i j,combined c i j≤0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (c:Cell):Decidable (Valid c):=by unfold Valid;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Domain (c:Cell)(w:Wt 13):Prop:=ErdosH9ExtendedCore25.Domain c.base w ∧ ∀ t∈c.tangents,Covered (row c.base.toCell t.1) (row c.base.toCell t.2.1) w
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem close (c:Cell)(v:Valid c)(w:Wt 13)(nn:∀i,0≤ w i)(z:Domain c w):ErdosPhysicalShrink25.Sol graph w:=by
 by_contra no
 have prev:=ErdosH9OpenScore25.positive c.base v.1 w nn z.1 no
 have all:0≤(c.tangents.map fun t=> qval (score c t) w).sum:=by
  apply List.sum_nonneg;intro q hq;obtain ⟨t,mt,rfl⟩:=List.mem_map.mp hq
  obtain ⟨ht,comp⟩:=v.2.1 t mt
  have h:=necessary graph (by decide +kernel) _ _ _ ht comp w nn (z.2 t mt) no
  unfold score;rw[valScale];exact mul_nonneg (by positivity) h.le
 have non:=valMono (combined c) (fun _ _=>0) w v.2.2 nn
 have zero:qval (fun _ _:Site=>0) w=0:=by simp[qval]
 rw[zero]at non;unfold combined at non;rw[valAdd,valScale,qsumEval]at non;push_cast at non;linarith only[non,prev,all]
end ErdosH9TangentCore25
end

/- Module ErdosPairedShore25 -/
section
/- Weighted paired shores for an arbitrary host: independently put the
reservoir site into each shore with fractions q/(p+q) and p/(p+q) so the
two cross energies agree.  No independence of the two outer shores is needed. -/
namespace ErdosPairedShore25
open Finset H14Moment ErdosPhysicalShrink25
variable {n:ℕ}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def share (p q:ℝ):ℝ:=if p+q=0 then 0 else q/(p+q)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem shareLaws (p q:ℝ)(hp:0≤ p)(hq:0≤ q)(s:ℝ):
 0≤ share p q ∧ share p q≤1 ∧ share p q*p=(1-share p q)*q ∧
 share p q*p≤ s^2*p+(1-s)^2*q:=by
 by_cases e:p+q=0
 · have p0:p=0:=by linarith only[e,hp,hq]
   have q0:q=0:=by linarith only[e,hp,hq]
   simp [p0,q0,share]
 · have d:0< p+q:=lt_of_le_of_ne (add_nonneg hp hq) (Ne.symm e)
   have frac:share p q*(p+q)=q:=by rw[share,if_neg e];exact div_mul_cancel₀ _ e
   refine ⟨by rw[share,if_neg e];exact div_nonneg hq d.le,by rw[share,if_neg e];apply (div_le_one₀ d).mpr;linarith,by linarith only[frac],?_⟩
   have sq:=sq_nonneg (s*(p+q)-q);have eq:=congrArg (fun z:ℝ=> z*p) frac
   apply le_of_mul_le_mul_left (a:=p+q) _ d;nlinarith only[sq,eq]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem valNonneg (A:Mat n)(nn:∀i j,0≤ A i j)(w:Wt n)(wn:∀i,0≤ w i):0≤ qval A w:=by
 apply sum_nonneg;intro i _;apply sum_nonneg;intro j _;exact mul_nonneg (mul_nonneg (by exact_mod_cast nn i j) (wn i)) (wn j)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem vanishes (A:Mat n)(m x:Wt n)(supp:∀i j,A i j=0 ∨ m i=0 ∨ m j=0)(zero:∀i,m i=0→ x i=0):qval A x=0:=by
 unfold qval;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _;rcases supp i j with h|h|h
 · simp[h]
 · simp[zero i h]
 · simp[zero j h]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem dotSum (A:Mat n)(x y:Wt n):form A x y=∑i,x i*dotA A i y:=by
 unfold form dotA;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem added (A:Mat n)(sy:∀i j,A i j=A j i)(l m:Wt n):qval A (fun i=> l i+m i)=qval A l+2*form A m l+qval A m:=by
 change form A (fun i=> l i+m i) (fun i=> l i+m i)=form A l l+2*form A m l+form A m m
 rw[formAddL,formAddR,formAddR,formSwap A sy l m];ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem used (A:Mat n)(w y:Wt n)(nw:∀i,0≤ w i)(box:∀i,0≤ y i ∧ y i≤ w i)(big:totalW w≤2*totalW y)(no:¬Sol A w):
 (totalW w)^2<25*qval A y:=by
 apply lt_of_not_ge;intro afford;apply no;apply scaleDown A w y nw box big
 have wp:0≤ totalW w:=sum_nonneg fun i _=> nw i
 have f:=mul_nonneg (sub_nonneg.mpr big) (by linarith only[wp,big] : 0≤2*totalW y+totalW w);nlinarith only[f,afford]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem paired (A:Mat n)(sy:∀i j,A i j=A j i)(an:∀i j,0≤ A i j)(w l r m s:Wt n)(ln:∀i,0≤ l i)(rn:∀i,0≤ r i)(mn:∀i,0≤ m i)
 (partition:∀i,w i=l i+r i+m i)(indep:∀i j,A i j=0 ∨ m i=0 ∨ m j=0)(no:¬Sol A w):
 (totalW w)^2<25*(qval A l+qval A r+2*(∑i,m i*((s i)^2*dotA A i l+(1-s i)^2*dotA A i r))):=by
 let t:Wt n:=fun i=> share (dotA A i l) (dotA A i r)
 let x:Wt n:=fun i=> m i*t i
 let y:Wt n:=fun i=> m i*(1-t i)
 have wn:∀i,0≤ w i:=fun i=> by rw[partition];exact add_nonneg (add_nonneg (ln i) (rn i)) (mn i)
 have dn (i)(g:Wt n)(gn:∀j,0≤ g j):0≤ dotA A i g:=sum_nonneg fun j _=> mul_nonneg (by exact_mod_cast an i j) (gn j)
 have ht (i):0≤ t i ∧ t i≤1 ∧ t i*dotA A i l=(1-t i)*dotA A i r ∧ t i*dotA A i l≤(s i)^2*dotA A i l+(1-s i)^2*dotA A i r:=shareLaws _ _ (dn i l ln) (dn i r rn) _
 have hx (i):0≤ x i ∧ x i≤ m i:=⟨mul_nonneg (mn i) (ht i).1,mul_le_of_le_one_right (mn i) (ht i).2.1⟩
 have hy (i):0≤ y i ∧ y i≤ m i:=⟨mul_nonneg (mn i) (sub_nonneg.mpr (ht i).2.1),mul_le_of_le_one_right (mn i) (by linarith only[(ht i).1])⟩
 have lx:∀i,0≤ l i+x i ∧ l i+x i≤ w i:=fun i=>⟨add_nonneg (ln i) (hx i).1,by linarith only[partition i,(hx i).2,rn i]⟩
 have ry:∀i,0≤ r i+y i ∧ r i+y i≤ w i:=fun i=>⟨add_nonneg (rn i) (hy i).1,by linarith only[partition i,(hy i).2,ln i]⟩
 have split:totalW (fun i=> l i+x i)+totalW (fun i=> r i+y i)=totalW w:=by
  unfold totalW;rw[←sum_add_distrib];apply sum_congr rfl;intro i _;rw[partition];unfold x y;ring
 have ze:qval A x=0:=vanishes A m x indep (fun i e=> by simp [x,e])
 have zf:qval A y=0:=vanishes A m y indep (fun i e=> by simp [y,e])
 have ex (i):x i*dotA A i l=y i*dotA A i r:=by unfold x y;rw[mul_assoc,mul_assoc,(ht i).2.2.1]
 have equal:form A x l=form A y r:=by rw[dotSum,dotSum];apply sum_congr rfl;intro i _;exact ex i
 have h:form A x l≤∑i,m i*((s i)^2*dotA A i l+(1-s i)^2*dotA A i r):=by
  rw[dotSum];apply sum_le_sum;intro i _;unfold x;rw[mul_assoc];exact mul_le_mul_of_nonneg_left (ht i).2.2.2 (mn i)
 by_cases left:totalW w≤2*totalW (fun i=> l i+x i)
 · have hi:=used A w _ wn lx left no;rw[added A sy,ze]at hi;linarith only[hi,h,valNonneg A an r rn]
 · have right:totalW w≤2*totalW (fun i=> r i+y i):=by linarith only[split,left]
   have hi:=used A w _ wn ry right no;rw[added A sy,zf,←equal]at hi;linarith only[hi,h,valNonneg A an l ln]
end ErdosPairedShore25
end

/- Module ErdosPairedMatrix25 -/
section
/- Checkable integer matrix for each recorded paired-shore witness. An arbitrary
real input weighting is interpreted by the graph itself, never by trusting a
precomputed numerical entry. -/
namespace ErdosPairedMatrix25
open Finset H14Moment
variable {n:ℕ}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def rest (M L:Finset (Fin n)):=univ\(M∪L)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def cross (A:Mat n)(M L:Finset (Fin n))(t:Vec n):Mat n:=fun i j=> if i∈M ∧ j∈L then (t i)^2*A i j else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem crossValue (A:Mat n)(M L:Finset (Fin n))(t:Vec n)(w:Wt n):qval (cross A M L t) w=
 ∑i,H14Moment.restrict M w i*(t i:ℝ)^2*dotA A i (H14Moment.restrict L w):=by
 unfold qval dotA;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _
 by_cases mm:i∈M <;> by_cases ll:j∈L <;> simp [cross,H14Moment.restrict,mm,ll]
 ring

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def margin (A:Mat n)(M L:Finset (Fin n))(t:Vec n):Mat n:=fun i j=>
 10000*(masked A L i j+masked A (rest M L) i j)+2*(cross A M L t i j+cross A M (rest M L) (fun k=>100-t k) i j)+(-400)*normMat n i j

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Compatible (A:Mat n)(M L:Finset (Fin n)):Prop:=Disjoint M L ∧ ∀i∈M,∀j∈M,A i j=0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (A:Mat n)(M L:Finset (Fin n)):Decidable (Compatible A M L):=by unfold Compatible;infer_instance

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem necessary (A:Mat n)(sy:∀i j,A i j=A j i)(an:∀i j,0≤ A i j)(M L:Finset (Fin n))(t:Vec n)(c:Compatible A M L)(w:Wt n)(nn:∀i,0≤ w i)(bad:¬ErdosPhysicalShrink25.Sol A w):0< qval (margin A M L t) w:=by
 let R:=rest M L
 have rn (X:Finset (Fin n))(i):0≤ H14Moment.restrict X w i:=by by_cases h:i∈X <;> simp[H14Moment.restrict,h,nn i]
 have partition (i):w i=H14Moment.restrict L w i+H14Moment.restrict R w i+H14Moment.restrict M w i:=by
  by_cases mm:i∈M
  · have ll:i∉L:=Finset.disjoint_left.mp c.1 mm;simp [H14Moment.restrict,R,rest,mm,ll]
  · by_cases ll:i∈L <;> simp [H14Moment.restrict,R,rest,mm,ll]
 have independent (i j):A i j=0 ∨ H14Moment.restrict M w i=0 ∨ H14Moment.restrict M w j=0:=by
  by_cases mi:i∈M
  · by_cases mj:j∈M
    · exact Or.inl (c.2 i mi j mj)
    · exact Or.inr (Or.inr (by simp[H14Moment.restrict,mj]))
  · exact Or.inr (Or.inl (by simp[H14Moment.restrict,mi]))
 have pp:=ErdosPairedShore25.paired A sy an w (H14Moment.restrict L w) (H14Moment.restrict R w) (H14Moment.restrict M w) (fun i=>(t i:ℝ)/100) (rn _) (rn _) (rn _) partition independent bad
 have total:10000*(∑i,H14Moment.restrict M w i*((t i/100:ℝ)^2*dotA A i (H14Moment.restrict L w)+(1-(t i:ℝ)/100)^2*dotA A i (H14Moment.restrict R w)))=
  (∑i,H14Moment.restrict M w i*(t i:ℝ)^2*dotA A i (H14Moment.restrict L w))+(∑i,H14Moment.restrict M w i*((100-t i:ℤ):ℝ)^2*dotA A i (H14Moment.restrict R w)):=by
  rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;push_cast;ring
 dsimp only [R] at pp total
 push_cast at total
 unfold margin;rw[valAdd,valAdd,valScale,valScale,valScale,valAdd,valAdd,maskQ,maskQ,crossValue,crossValue,valNorm];push_cast;nlinarith only[pp,total]
end ErdosPairedMatrix25
end

/- Module ErdosH9FullPortfolio25 -/
section
/- Simultaneous validated portfolios of actual halves, tangent inequalities and
fractionally split independent reservoirs on the given thirteen-site graph. -/
namespace ErdosH9FullPortfolio25
open H14Moment ErdosH9TypedCore25
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev PairRecipe:=ℕ×ℕ×ℕ×ℕ
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Cell where
 base:ErdosH9TangentCore25.Cell
 pairs:List PairRecipe

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def pm (c:Cell)(p:PairRecipe):Mat 13:=ErdosPairedMatrix25.margin graph (sites p.1) (sites p.2.1) (row c.base.base.toCell p.2.2.1)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def pscore (c:Cell)(p:PairRecipe):Mat 13:=fun i j=>(5000*(p.2.2.2:ℤ))*(pm c p i j+pm c p j i)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem transEval (A:Mat 13)(w:Wt 13):qval (fun i j=> A j i) w=qval A w:=by
 unfold qval;rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def combined (c:Cell):Mat 13:=fun i j=> ErdosH9TangentCore25.combined c.base i j+qsum c.pairs (pscore c) i j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Valid (c:Cell):Prop:=ErdosH9OpenScore25.Policies c.base.base ∧
 (∀ t∈c.base.tangents, t.2.2.1<50 ∧ ErdosPhysicalTangentMatrix25.Compatible graph (row c.base.base.toCell t.1) (row c.base.base.toCell t.2.1)) ∧
 (∀ p∈c.pairs,ErdosPairedMatrix25.Compatible graph (sites p.1) (sites p.2.1)) ∧ ∀i j,combined c i j≤0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (c:Cell):Decidable (Valid c):=by unfold Valid;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Domain (c:Cell)(w:Wt 13):Prop:=ErdosH9TangentCore25.Domain c.base w
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem close (c:Cell)(v:Valid c)(w:Wt 13)(nn:∀i,0≤ w i)(z:Domain c w):ErdosPhysicalShrink25.Sol graph w:=by
 by_contra no
 have prev:=ErdosH9OpenScore25.positive c.base.base v.1 w nn z.1 no
 have tsum:0≤(c.base.tangents.map fun t=> qval (ErdosH9TangentCore25.score c.base t) w).sum:=by
  apply List.sum_nonneg;intro q hq;obtain ⟨t,mt,rfl⟩:=List.mem_map.mp hq
  obtain ⟨ht,comp⟩:=v.2.1 t mt
  have h:=ErdosPhysicalTangentMatrix25.necessary graph (by decide +kernel) _ _ _ ht comp w nn (z.2 t mt) no
  unfold ErdosH9TangentCore25.score;rw[valScale];exact mul_nonneg (by positivity) h.le
 have psum:0≤(c.pairs.map fun p=> qval (pscore c p) w).sum:=by
  apply List.sum_nonneg;intro q hq;obtain ⟨p,mp,rfl⟩:=List.mem_map.mp hq
  have h:=ErdosPairedMatrix25.necessary graph (by decide +kernel) (by decide +kernel) _ _ (row c.base.base.toCell p.2.2.1) (v.2.2.1 p mp) w nn no
  change 0< qval (pm c p) w at h
  unfold pscore;rw[valScale,valAdd,transEval (pm c p) w];exact mul_nonneg (by positivity) (add_nonneg h.le h.le)
 have non:=valMono (combined c) (fun _ _=>0) w v.2.2.2 nn
 have zero:qval (fun _ _:Site=>0) w=0:=by simp[qval]
 rw[zero]at non;unfold combined ErdosH9TangentCore25.combined at non;rw[valAdd,valAdd,valScale,qsumEval,qsumEval]at non;push_cast at non;linarith only[non,prev,tsum,psum]
end ErdosH9FullPortfolio25
end

/- Module ErdosH9FlexScore25 -/
section
namespace ErdosH9FlexScore25
open Finset H14Moment ErdosH9TypedCore25 ErdosH9ExtendedCore25
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Cell:=ErdosH9ExtendedCore25.Cell
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Domain:=ErdosH9ExtendedCore25.Domain
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Policies (c:Cell):Prop:=(c.piv≠[] ∨ c.dilations≠[]) ∧ (∀p∈c.piv,point p∉sites p.1 ∧ 0< p.2.2) ∧ (∀d∈c.dilations,0< d.2)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (c:Cell):Decidable (Policies c):=by unfold Policies;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem valSub{n:ℕ}(A B:Mat n)(w:Wt n):qval (fun i j=> A i j-B i j) w=qval A w-qval B w:=by simp [qval,sub_mul,sum_sub_distrib]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem posList{α:Type}(xs:List α)(f:α→ℝ)(ne:xs≠[])(pp:∀x∈xs,0< f x):0<(xs.map f).sum:=by
 cases xs with
 | nil=> exact False.elim (ne rfl)
 | cons x xs=>
  simp only[List.map_cons,List.sum_cons];apply add_pos_of_pos_of_nonneg (pp x (by simp));apply List.sum_nonneg
  intro v hv;obtain ⟨a,ma,rfl⟩:=List.mem_map.mp hv;exact (pp a (List.mem_cons_of_mem _ ma)).le
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem weak (c:Cell)(w:Wt 13)(z:Domain c w):0≤ qval (residual c.toCell) w:=by
 unfold ErdosH9TypedCore25.residual;rw[valAdd,qsumEval,qsumEval];apply add_nonneg
 · apply List.sum_nonneg;intro q hq;obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hq
   unfold product;rw[valScale,valSym];obtain ⟨l,r⟩:=z.1.1 t ht;positivity
 · apply List.sum_nonneg;intro q hq;obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hq
   unfold square;rw[valScale,valSym];have sq:=sq_nonneg (lval (row c.toCell t.1) w)
   exact mul_nonneg (by positivity) (by nlinarith only[sq])
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem pstrict (c:Cell)(v:Policies c)(w:Wt 13)(nn:∀i,0≤ w i)(z:Domain c w)(no:¬ErdosPhysicalShrink25.Sol graph w)(p:RawPivot)(mp:p∈c.piv):0< qval (pscore p) w:=by
 obtain ⟨ni,m⟩:=v.2.1 p mp;obtain ⟨lo,hi⟩:=z.1.2 p mp
 obtain ⟨cap,sz⟩:=capsFill (point p) (sites p.1) ni w nn lo hi
 have high:(totalW w)^2<25*qval graph (fillWeight (point p) (sites p.1) w):=lt_of_not_ge (fun h=> no ⟨_,cap,sz,h⟩)
 have f:=costFill graph (by decide +kernel) (point p) ((by decide +kernel : ∀j,graph j j=0) _) (sites p.1) w
 unfold pscore;rw[valScale,valSub,valScale,valScale,valNorm];apply mul_pos (by exact_mod_cast Nat.mul_pos (by decide : 0<200) m)
 push_cast;linarith only[high,f]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem dstrict (c:Cell)(v:Policies c)(w:Wt 13)(nn:∀i,0≤ w i)(z:Domain c w)(no:¬ErdosPhysicalShrink25.Sol graph w)(d:Dilation)(md:d∈c.dilations):0< qval (dscore d) w:=by
 have m:=v.2.2 d md;have h:=ErdosPhysicalShrink25.dilated graph w (sites d.1) nn (z.2 d md) no
 unfold dscore;rw[valScale,valSub,valScale,valScale,valOut];apply mul_pos (by exact_mod_cast Nat.mul_pos (by decide : 0<400) m)
 push_cast;nlinarith only[h]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem positive (c:Cell)(v:Policies c)(w:Wt 13)(nn:∀i,0≤ w i)(z:Domain c w)(no:¬ErdosPhysicalShrink25.Sol graph w):0< qval (ErdosH9ExtendedCore25.score c) w:=by
 have pp:=pstrict c v w nn z no
 have dd:=dstrict c v w nn z no
 have p0:0≤(c.piv.map fun e=> qval (pscore e) w).sum:=by
  apply List.sum_nonneg;intro q hq;obtain ⟨e,he,rfl⟩:=List.mem_map.mp hq;exact (pp e he).le
 have d0:0≤(c.dilations.map fun e=> qval (dscore e) w).sum:=by
  apply List.sum_nonneg;intro q hq;obtain ⟨e,he,rfl⟩:=List.mem_map.mp hq;exact (dd e he).le
 unfold ErdosH9ExtendedCore25.score;rw[valAdd,valAdd,qsumEval,qsumEval]
 rcases v.1 with h|h
 · have p:=posList _ _ h pp;linarith only[weak c w z,p,d0]
 · have d:=posList _ _ h dd;linarith only[weak c w z,p0,d]
end ErdosH9FlexScore25
end

/- Module ErdosH9CompleteCore25 -/
section
/- A single exact kernel for all 4,233 H9 charts. The (1/40000) pentagon
geometry is separated from integer computation so its large imported proof is
only needed once at the final theorem. -/
namespace ErdosH9CompleteCore25
open H14Moment ErdosH9TypedCore25
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Label:=Site→ Fin 5
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev DefectRecipe:=Array ℕ×ℕ
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def lab (d:DefectRecipe):Label:=fun i=>⟨(d.1[i.val]?.getD 0)%5,Nat.mod_lt _ (by decide)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def model (i j:Fin 5):Bool:=decide (i+1=j ∨ j+1=i)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def defect (l:Label):Mat 13:=fun i j=> if model (l i) (l j) then 0 else graph i j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def NearOK:Prop:=∀l:Label,∀w:Wt 13,(∀i,0≤ w i)→20000*qval (defect l) w≤(totalW w)^2→ ErdosPhysicalShrink25.Sol graph w
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Cell where
 base:ErdosH9FullPortfolio25.Cell
 pent:List DefectRecipe

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def penalty (d:DefectRecipe):Mat 13:=fun i j=>(10000*(d.2:ℤ))*(40000*defect (lab d) i j+(-2)*normMat 13 i j)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def full (c:Cell):Mat 13:=fun i j=> ErdosH9FullPortfolio25.combined c.base i j+qsum c.pent penalty i j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Domain (c:Cell)(w:Wt 13):Prop:=ErdosH9FullPortfolio25.Domain c.base w
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Valid (c:Cell):Prop:=ErdosH9FlexScore25.Policies c.base.base.base ∧
 (∀ t∈c.base.base.tangents, t.2.2.1<50 ∧ ErdosPhysicalTangentMatrix25.Compatible graph (row c.base.base.base.toCell t.1) (row c.base.base.base.toCell t.2.1)) ∧
 (∀ p∈c.base.pairs,ErdosPairedMatrix25.Compatible graph (sites p.1) (sites p.2.1)) ∧ ∀i j,full c i j≤0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (c:Cell):Decidable (Valid c):=by unfold Valid;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem transEval (A:Mat 13)(w:Wt 13):qval (fun i j=> A j i) w=qval A w:=by
 unfold qval;rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem close (c:Cell)(v:Valid c)(near:NearOK)(w:Wt 13)(nn:∀i,0≤ w i)(z:Domain c w):ErdosPhysicalShrink25.Sol graph w:=by
 by_contra no
 have prev:=ErdosH9FlexScore25.positive c.base.base.base v.1 w nn z.1 no
 have tsum:0≤(c.base.base.tangents.map fun t=> qval (ErdosH9TangentCore25.score c.base.base t) w).sum:=by
  apply List.sum_nonneg;intro q hq;obtain ⟨t,mt,rfl⟩:=List.mem_map.mp hq
  obtain ⟨ht,comp⟩:=v.2.1 t mt
  have h:=ErdosPhysicalTangentMatrix25.necessary graph (by decide +kernel) _ _ _ ht comp w nn (z.2 t mt) no
  unfold ErdosH9TangentCore25.score;rw[valScale];exact mul_nonneg (by positivity) h.le
 have psum:0≤(c.base.pairs.map fun p=> qval (ErdosH9FullPortfolio25.pscore c.base p) w).sum:=by
  apply List.sum_nonneg;intro q hq;obtain ⟨p,mp,rfl⟩:=List.mem_map.mp hq
  have h:=ErdosPairedMatrix25.necessary graph (by decide +kernel) (by decide +kernel) _ _ (row c.base.base.base.toCell p.2.2.1) (v.2.2.1 p mp) w nn no
  change 0< qval (ErdosH9FullPortfolio25.pm c.base p) w at h
  unfold ErdosH9FullPortfolio25.pscore;rw[valScale,valAdd,transEval (ErdosH9FullPortfolio25.pm c.base p) w];exact mul_nonneg (by positivity) (add_nonneg h.le h.le)
 have pes:0≤(c.pent.map fun d=> qval (penalty d) w).sum:=by
  apply List.sum_nonneg;intro q hq;obtain ⟨d,_,rfl⟩:=List.mem_map.mp hq
  have h:(totalW w)^2<20000*qval (defect (lab d)) w:=lt_of_not_ge (fun cheap=> no (near _ _ nn cheap))
  unfold penalty;rw[valScale,valAdd,valScale,valScale,valNorm];apply mul_nonneg (by positivity);push_cast;linarith only[h]
 have non:=valMono (full c) (fun _ _=>0) w v.2.2.2 nn
 have zero:qval (fun _ _:Site=>0) w=0:=by simp[qval]
 rw[zero]at non;unfold full ErdosH9FullPortfolio25.combined ErdosH9TangentCore25.combined at non
 rw[valAdd,valAdd,valAdd,valScale,qsumEval,qsumEval,qsumEval]at non;push_cast at non;linarith only[non,prev,tsum,psum,pes]
end ErdosH9CompleteCore25
end

/- Module ErdosH9LinearReplay25 -/
section
/- Exact assembly of all cut, size, and coverage prerequisites of a numerical H9 leaf from its signed chamber inequalities. Integer certificates are checked pointwise before applying them to arbitrary nonnegative real weights. -/
namespace ErdosH9LinearReplay25
open Finset H14Moment ErdosH9TypedCore25
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Cell:=ErdosH9CompleteCore25.Cell
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Raw:=Array ℤ
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Inputs:=Array Raw
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Witness:=ℕ×List (ℕ×ℕ)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def read (x:Inputs)(k:ℕ):Vec 13:=fun i=>((x[k]?.getD #[])[i.val]?.getD 0)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def path (base:Inputs)(L:List Raw)(k:ℕ):Vec 13:=if k< base.size then read base k else fun i=>((L[k-base.size]?.getD #[])[i.val]?.getD 0)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def small (s:ℕ):Vec 13:=fun i=>1-2*indicator (sites s) i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def large (s:ℕ):Vec 13:=fun i=>2*indicator (sites s) i-1
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def pivotHi (p:RawPivot):Vec 13:=fun i=>2*(indicator (sites p.1) i+(if i=point p then 1 else 0))-1
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def cover (a b:Vec 13):Vec 13:=fun i=> a i+b i-50
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem smallVal (s:ℕ)(w:Wt 13):lval (small s) w=totalW w-2*lval (indicator (sites s)) w:=by
 unfold small lval totalW;simp only[Int.cast_sub,Int.cast_one,Int.cast_mul,Int.cast_ofNat,sub_mul,one_mul,sum_sub_distrib,mul_assoc,←mul_sum]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem largeVal (s:ℕ)(w:Wt 13):lval (large s) w=2*lval (indicator (sites s)) w-totalW w:=by
 unfold large lval totalW;simp only[Int.cast_sub,Int.cast_one,Int.cast_mul,Int.cast_ofNat,sub_mul,one_mul,sum_sub_distrib,mul_assoc,←mul_sum]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem pivotVal (p:RawPivot)(w:Wt 13):lval (pivotHi p) w=2*(lval (indicator (sites p.1)) w+w (point p))-totalW w:=by
 unfold pivotHi lval totalW
 simp only[Int.cast_sub,Int.cast_one,Int.cast_mul,Int.cast_ofNat,Int.cast_add,Int.cast_ite,Int.cast_zero,sub_mul,one_mul,sum_sub_distrib,mul_assoc,add_mul,ite_mul,zero_mul,one_mul]
 rw[←mul_sum,sum_add_distrib];simp
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem coverVal (a b:Vec 13)(w:Wt 13):lval (cover a b) w=lval a w+lval b w-50*totalW w:=by
 unfold cover lval totalW;simp [sub_mul,add_mul,sum_add_distrib,sum_sub_distrib,mul_sum]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev pbase (c:Cell):=c.base.base.base.toCell
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev ebase (c:Cell):=c.base.base.base
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev tbase (c:Cell):=c.base.base
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def prodNeed (c:Cell):List (Vec 13):=(pbase c).terms.flatMap fun t=>[row (pbase c) t.1,row (pbase c) t.2.1]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def pivotNeed (c:Cell):List (Vec 13):=(pbase c).piv.flatMap fun p=>[small p.1,pivotHi p]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def dilNeed (c:Cell):List (Vec 13):=(ebase c).dilations.map fun d=> large d.1
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def tanNeed (c:Cell):List (Vec 13):=(tbase c).tangents.map fun t=> cover (row (pbase c) t.1) (row (pbase c) t.2.1)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def needs (c:Cell):List (Vec 13):=prodNeed c++(pivotNeed c++(dilNeed c++tanNeed c))

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem domain (c:Cell)(w:Wt 13)(all:∀g∈needs c,0≤ lval g w):ErdosH9CompleteCore25.Domain c w:=by
 have a:∀g∈prodNeed c,0≤ lval g w:=fun g h=> all g (List.mem_append_left _ h)
 have b:∀g∈pivotNeed c,0≤ lval g w:=fun g h=> all g (List.mem_append_right _ (List.mem_append_left _ h))
 have d:∀g∈dilNeed c,0≤ lval g w:=fun g h=> all g (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))
 have t:∀g∈tanNeed c,0≤ lval g w:=fun g h=> all g (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 · intro p hp;exact ⟨a _ (List.mem_flatMap.mpr ⟨p,hp,by simp⟩),a _ (List.mem_flatMap.mpr ⟨p,hp,by simp⟩)⟩
 · intro p hp;have lo:=b (small p.1) (List.mem_flatMap.mpr ⟨p,hp,by simp⟩)
   have hi:=b (pivotHi p) (List.mem_flatMap.mpr ⟨p,hp,by simp⟩);rw[smallVal]at lo;rw[pivotVal]at hi;constructor <;> linarith only[lo,hi]
 · intro e he;have r:=d _ (List.mem_map.mpr ⟨e,he,rfl⟩);rw[largeVal]at r;linarith only[r]
 · intro e he;have r:=t _ (List.mem_map.mpr ⟨e,he,rfl⟩);rw[coverVal]at r;unfold ErdosPhysicalTangentMatrix25.Covered;linarith only[r]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def weigh (pool:ℕ→ Vec 13)(hit:ℕ×ℕ):Vec 13:=fun i=>(hit.2:ℤ)*pool hit.1 i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Good (pool:ℕ→ Vec 13)(g:Vec 13)(z:Witness):Prop:=0< z.1 ∧ ∀i,lsum z.2 (weigh pool) i≤(z.1:ℤ)*g i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (pool:ℕ→ Vec 13)(g:Vec 13)(z:Witness):Decidable (Good pool g z):=by unfold Good;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem valScaleL (v:Vec 13)(d:ℤ)(w:Wt 13):lval (fun i=> d*v i) w=(d:ℝ)*lval v w:=by
 unfold lval;rw[mul_sum];apply sum_congr rfl;intro i _;push_cast;ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem single (pool:ℕ→ Vec 13)(w:Wt 13)(nn:∀i,0≤ w i)(h:∀k,0≤ lval (pool k) w)(g:Vec 13)(z:Witness)(ok:Good pool g z):0≤ lval g w:=by
 have pos:0≤ lval (lsum z.2 (weigh pool)) w:=by
  rw[lsumEval];apply List.sum_nonneg;intro q hq;obtain ⟨a,_,rfl⟩:=List.mem_map.mp hq
  unfold weigh;rw[valScaleL];exact mul_nonneg (by positivity) (h _)
 have le:lval (lsum z.2 (weigh pool)) w≤ lval (fun i=>(z.1:ℤ)*g i) w:=by
  unfold lval;apply sum_le_sum;intro i _;apply mul_le_mul_of_nonneg_right _ (nn i);exact_mod_cast ok.2 i
 rw[valScaleL]at le;have div:0<(z.1:ℝ):=by exact_mod_cast ok.1
 exact nonneg_of_mul_nonneg_right (by simpa using pos.trans le) div
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Check (pool:ℕ→ Vec 13):List (Vec 13)→ List Witness→ Prop
|[],[]=> True
|g::gs,z::zs=> Good pool g z ∧ Check pool gs zs
|_,_=> False
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance checkDec (pool:ℕ→ Vec 13)(g:List (Vec 13))(z:List Witness):Decidable (Check pool g z):=by
 cases g with
 | nil=> cases z <;> simp only[Check] <;> infer_instance
 | cons g gs=> cases z with
   | nil=> unfold Check;infer_instance
   | cons z zs=> letI:=checkDec pool gs zs;unfold Check;infer_instance

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem checked (pool:ℕ→ Vec 13)(w:Wt 13)(nn:∀i,0≤ w i)(h:∀k,0≤ lval (pool k) w)(gs:List (Vec 13))(zs:List Witness)(ok:Check pool gs zs):∀g∈gs,0≤ lval g w:=by
 induction gs generalizing zs with
 | nil=> simp
 | cons g gs ih=>
  cases zs with
  | nil=> exact False.elim ok
  | cons z zs=>
   intro x hx;rcases List.mem_cons.mp hx with eq|tail
   · rw[eq];exact single pool w nn h g z ok.1
   · exact ih zs ok.2 x tail

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem closeLeaf (c:Cell)(valid:ErdosH9CompleteCore25.Valid c)(near:ErdosH9CompleteCore25.NearOK)(base:Inputs)(L:List Raw)(zs:List Witness)
 (ok:Check (path base L) (needs c) zs)(w:Wt 13)(nn:∀i,0≤ w i)(h:∀k,0≤ lval (path base L k) w):ErdosPhysicalShrink25.Sol graph w:=
 ErdosH9CompleteCore25.close c valid near w nn (domain c w (checked _ w nn h _ _ ok))
end ErdosH9LinearReplay25
end

/- Module ErdosH9Branch25 -/
section
namespace ErdosH9Branch25
open H14Moment ErdosH9LinearReplay25 ErdosH9TypedCore25
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def coef (a:Raw):Vec 13:=fun i=> a[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Context (base:Inputs)(L:List Raw)(w:Wt 13):Prop:=(∀k,0≤ lval (read base k) w) ∧ ∀a∈L,0≤ lval (coef a) w
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Sol (base:Inputs)(L:List Raw):Prop:=∀w:Wt 13,(∀i,0≤ w i)→ Context base L w→ ErdosPhysicalShrink25.Sol graph w
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem liftKnown (base:Inputs)(L:List Raw)(w:Wt 13)(ctx:Context base L w):∀k,0≤ lval (path base L k) w:=by
 intro k;by_cases h:k< base.size
 · simpa only[path,if_pos h]using ctx.1 k
 · cases v:L[k-base.size]? with
   | none=> simp[path,h,v,lval]
   | some a=>
    have m:a∈L:=List.mem_of_getElem? v
    have pos:=ctx.2 a m
    change 0≤ lval (fun i:Site=> a[i.val]?.getD 0) w at pos
    unfold path;rw[if_neg h,v];exact pos

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem leaf (c:ErdosH9CompleteCore25.Cell)(v:ErdosH9CompleteCore25.Valid c)(near:ErdosH9CompleteCore25.NearOK)(base:Inputs)(L:List Raw)(zs:List Witness)
 (ok:Check (path base L) (needs c) zs):Sol base L:=fun w nn ctx=> closeLeaf c v near base L zs ok w nn (liftKnown base L w ctx)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem split (base:Inputs)(L:List Raw)(a b:Raw)(op:∀i,coef b i= -coef a i)(left:Sol base (a::L))(right:Sol base (b::L)):Sol base L:=by
 intro w nn ctx
 have ext (t:Raw)(h:0≤ lval (coef t) w):Context base (t::L) w:=by
  refine ⟨ctx.1,?_⟩;intro u hu;rcases List.mem_cons.mp hu with eq|tail
  · rwa[eq]
  · exact ctx.2 u tail
 by_cases hy:0≤ lval (coef a) w
 · exact left w nn (ext a hy)
 · have neg:lval (coef b) w= -lval (coef a) w:=by
    unfold lval;simp_rw[op];simp[Finset.sum_neg_distrib]
   exact right w nn (ext b (by linarith only[hy,neg]))
end ErdosH9Branch25
end

/- Module ErdosH9BaseForms25 -/
section
namespace ErdosH9BaseForms25
open ErdosH9LinearReplay25
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def values:Inputs:=#[#[100,0,0,0,0,0,0,0,0,0,0,0,0],#[0,100,0,0,0,0,0,0,0,0,0,0,0],#[0,0,100,0,0,0,0,0,0,0,0,0,0],#[0,0,0,100,0,0,0,0,0,0,0,0,0],#[0,0,0,0,100,0,0,0,0,0,0,0,0],#[0,0,0,0,0,100,0,0,0,0,0,0,0],#[0,0,0,0,0,0,100,0,0,0,0,0,0],#[0,0,0,0,0,0,0,100,0,0,0,0,0],#[0,0,0,0,0,0,0,0,100,0,0,0,0],#[0,0,0,0,0,0,0,0,0,100,0,0,0],#[0,0,0,0,0,0,0,0,0,0,100,0,0],#[0,0,0,0,0,0,0,0,0,0,0,100,0],#[0,0,0,0,0,0,0,0,0,0,0,0,100],#[-80,20,20,20,20,20,20,20,20,20,20,20,20],#[20,-80,20,20,20,20,20,20,20,20,20,20,20],#[20,20,-80,20,20,20,20,20,20,20,20,20,20],#[20,20,20,-80,20,20,20,20,20,20,20,20,20],#[20,20,20,20,-80,20,20,20,20,20,20,20,20],#[20,20,20,20,20,-80,20,20,20,20,20,20,20],#[20,20,20,20,20,20,-80,20,20,20,20,20,20],#[20,20,20,20,20,20,20,-80,20,20,20,20,20],#[20,20,20,20,20,20,20,20,-80,20,20,20,20],#[20,20,20,20,20,20,20,20,20,-80,20,20,20],#[20,20,20,20,20,20,20,20,20,20,-80,20,20],#[20,20,20,20,20,20,20,20,20,20,20,-80,20],#[20,20,20,20,20,20,20,20,20,20,20,20,-80],#[-60,-60,-60,-60,-60,-60,40,40,40,40,40,40,40],#[-60,-60,-60,40,-60,40,-60,40,40,40,40,40,40],#[-60,-60,40,-60,40,-60,40,-60,40,40,40,40,40],#[-60,40,-60,-60,40,40,40,40,-60,40,40,40,40],#[-60,40,-60,40,40,40,-60,40,-60,40,40,40,40],#[-60,40,40,-60,40,40,40,-60,-60,40,40,40,40],#[40,-60,40,40,-60,-60,40,40,40,-60,40,40,40],#[40,-60,40,40,-60,40,-60,40,40,-60,40,40,40],#[40,-60,40,40,40,-60,40,-60,40,-60,40,40,40],#[40,40,-60,40,-60,40,-60,40,40,40,-60,40,40],#[40,40,-60,40,40,40,-60,40,-60,40,-60,40,40],#[40,40,40,40,-60,40,-60,40,40,-60,-60,40,40],#[40,40,40,-60,40,-60,40,-60,40,40,40,-60,40],#[40,40,40,-60,40,40,40,-60,-60,40,40,-60,40],#[40,40,40,40,40,-60,40,-60,40,-60,40,-60,40],#[40,40,40,40,40,40,-60,40,-60,40,-60,40,-60],#[40,40,40,40,40,40,-60,40,40,-60,-60,40,-60],#[40,40,40,40,40,40,40,-60,-60,40,40,-60,-60],#[40,40,40,40,40,40,40,-60,40,-60,40,-60,-60],#[40,40,40,40,40,40,40,40,-60,40,-60,-60,-60],#[40,40,40,40,40,40,40,40,40,-60,-60,-60,-60],#[100,-100,0,0,0,0,0,0,0,0,0,0,0],#[0,0,100,-100,0,0,0,0,0,0,0,0,0],#[-100,0,0,0,0,0,0,0,0,100,100,100,100],#[0,-100,0,0,0,0,0,0,100,0,100,100,100],#[-100,-100,0,0,0,0,0,0,100,100,100,100,100],#[0,0,-100,0,0,0,0,100,0,100,0,100,100],#[-100,0,-100,0,0,0,0,100,0,100,100,100,100],#[-100,-100,-100,0,0,0,0,100,100,100,100,100,100],#[0,0,0,-100,0,0,100,0,0,100,100,0,100],#[-100,0,0,-100,0,0,100,0,0,100,100,100,100],#[-100,-100,0,-100,0,0,100,0,100,100,100,100,100],#[-100,0,-100,-100,0,0,100,100,0,100,100,100,100],#[-100,-100,-100,-100,0,0,100,100,100,100,100,100,100],#[0,0,0,0,-100,0,0,100,100,0,0,100,100],#[0,-100,0,0,-100,0,0,100,100,0,100,100,100],#[-100,-100,0,0,-100,0,0,100,100,100,100,100,100],#[0,0,-100,0,-100,0,0,100,100,100,0,100,100],#[-100,0,-100,0,-100,0,0,100,100,100,100,100,100],#[0,-100,-100,0,-100,0,0,100,100,100,100,100,100],#[-100,-100,-100,0,-100,0,0,100,100,100,100,100,100],#[-100,-100,0,-100,-100,0,100,100,100,100,100,100,100],#[-100,0,-100,-100,-100,0,100,100,100,100,100,100,100],#[0,-100,-100,-100,-100,0,100,100,100,100,100,100,100],#[-100,-100,-100,-100,-100,0,100,100,100,100,100,100,100],#[0,0,0,0,0,-100,100,0,100,0,100,0,100],#[0,-100,0,0,0,-100,100,0,100,0,100,100,100],#[-100,-100,0,0,0,-100,100,0,100,100,100,100,100],#[-100,-100,-100,0,0,-100,100,100,100,100,100,100,100],#[0,0,0,-100,0,-100,100,0,100,100,100,0,100],#[-100,0,0,-100,0,-100,100,0,100,100,100,100,100],#[0,-100,0,-100,0,-100,100,0,100,100,100,100,100],#[-100,-100,0,-100,0,-100,100,0,100,100,100,100,100],#[-100,0,-100,-100,0,-100,100,100,100,100,100,100,100],#[0,-100,-100,-100,0,-100,100,100,100,100,100,100,100],#[-100,-100,-100,-100,0,-100,100,100,100,100,100,100,100],#[0,-100,0,0,-100,-100,100,100,100,0,100,100,100],#[-100,-100,0,0,-100,-100,100,100,100,100,100,100,100],#[-100,0,-100,0,-100,-100,100,100,100,100,100,100,100],#[0,-100,-100,0,-100,-100,100,100,100,100,100,100,100],#[-100,-100,-100,0,-100,-100,100,100,100,100,100,100,100],#[-100,0,0,-100,-100,-100,100,100,100,100,100,100,100],#[0,-100,0,-100,-100,-100,100,100,100,100,100,100,100],#[-100,-100,0,-100,-100,-100,100,100,100,100,100,100,100],#[0,0,-100,-100,-100,-100,100,100,100,100,100,100,100],#[-100,0,-100,-100,-100,-100,100,100,100,100,100,100,100],#[0,-100,-100,-100,-100,-100,100,100,100,100,100,100,100],#[-100,-100,-100,-100,-100,-100,100,100,100,100,100,100,100],#[0,0,0,100,0,100,-100,100,0,0,0,100,0],#[-100,-100,-100,100,-100,100,-100,100,100,100,100,100,100],#[0,0,100,0,100,0,100,-100,0,0,100,0,0],#[-100,-100,100,-100,100,-100,100,-100,100,100,100,100,100],#[0,100,0,0,100,100,0,0,-100,100,0,0,0],#[100,0,100,100,0,0,0,0,100,-100,0,0,0],#[-100,-8,-8,-8,-8,-8,-8,-8,-8,92,92,92,92],#[-8,-100,-8,-8,-8,-8,-8,-8,92,-8,92,92,92],#[-100,-100,-8,-8,-8,-8,-8,-8,92,92,92,92,92],#[-8,-8,-100,-8,-8,-8,-8,92,-8,92,-8,92,92],#[-100,-8,-100,-8,-8,-8,-8,92,-8,92,92,92,92],#[-100,-100,-100,-8,-8,-8,-8,92,92,92,92,92,92],#[-8,-8,-8,-100,-8,-8,92,-8,-8,92,92,-8,92],#[-100,-8,-8,-100,-8,-8,92,-8,-8,92,92,92,92],#[-100,-100,-8,-100,-8,-8,92,-8,92,92,92,92,92],#[-100,-8,-100,-100,-8,-8,92,92,-8,92,92,92,92],#[-100,-100,-100,-100,-8,-8,92,92,92,92,92,92,92],#[-8,-8,-8,-8,-100,-8,-8,92,92,-8,-8,92,92],#[-8,-100,-8,-8,-100,-8,-8,92,92,-8,92,92,92],#[-100,-100,-8,-8,-100,-8,-8,92,92,92,92,92,92],#[-8,-8,-100,-8,-100,-8,-8,92,92,92,-8,92,92],#[-100,-8,-100,-8,-100,-8,-8,92,92,92,92,92,92],#[-8,-100,-100,-8,-100,-8,-8,92,92,92,92,92,92],#[-100,-100,-100,-8,-100,-8,-8,92,92,92,92,92,92],#[-100,-100,-8,-100,-100,-8,92,92,92,92,92,92,92],#[-100,-8,-100,-100,-100,-8,92,92,92,92,92,92,92],#[-8,-100,-100,-100,-100,-8,92,92,92,92,92,92,92],#[-100,-100,-100,-100,-100,-8,92,92,92,92,92,92,92],#[-8,-8,-8,-8,-8,-100,92,-8,92,-8,92,-8,92],#[-8,-100,-8,-8,-8,-100,92,-8,92,-8,92,92,92],#[-100,-100,-8,-8,-8,-100,92,-8,92,92,92,92,92],#[-100,-100,-100,-8,-8,-100,92,92,92,92,92,92,92],#[-8,-8,-8,-100,-8,-100,92,-8,92,92,92,-8,92],#[-100,-8,-8,-100,-8,-100,92,-8,92,92,92,92,92],#[-8,-100,-8,-100,-8,-100,92,-8,92,92,92,92,92],#[-100,-100,-8,-100,-8,-100,92,-8,92,92,92,92,92],#[-100,-8,-100,-100,-8,-100,92,92,92,92,92,92,92],#[-8,-100,-100,-100,-8,-100,92,92,92,92,92,92,92],#[-100,-100,-100,-100,-8,-100,92,92,92,92,92,92,92],#[-8,-100,-8,-8,-100,-100,92,92,92,-8,92,92,92],#[-100,-100,-8,-8,-100,-100,92,92,92,92,92,92,92],#[-100,-8,-100,-8,-100,-100,92,92,92,92,92,92,92],#[-8,-100,-100,-8,-100,-100,92,92,92,92,92,92,92],#[-100,-100,-100,-8,-100,-100,92,92,92,92,92,92,92],#[-100,-8,-8,-100,-100,-100,92,92,92,92,92,92,92],#[-8,-100,-8,-100,-100,-100,92,92,92,92,92,92,92],#[-100,-100,-8,-100,-100,-100,92,92,92,92,92,92,92],#[-8,-8,-100,-100,-100,-100,92,92,92,92,92,92,92],#[-100,-8,-100,-100,-100,-100,92,92,92,92,92,92,92],#[-8,-100,-100,-100,-100,-100,92,92,92,92,92,92,92],#[-100,-100,-100,-100,-100,-100,92,92,92,92,92,92,92],#[-8,-8,-8,92,-8,92,-100,92,-8,-8,-8,92,-8],#[-100,-100,-100,92,-100,92,-100,92,92,92,92,92,92],#[-8,-8,92,-8,92,-8,92,-100,-8,-8,92,-8,-8],#[-100,-100,92,-100,92,-100,92,-100,92,92,92,92,92],#[-8,92,-8,-8,92,92,-8,-8,-100,92,-8,-8,-8],#[92,-8,92,92,-8,-8,-8,-8,92,-100,-8,-8,-8],#[92,92,-8,92,-8,92,-8,92,-8,-8,-100,-8,-8],#[92,92,92,-8,92,-8,92,-8,-8,-8,-8,-100,-8],#[92,92,92,92,92,92,-8,-8,-8,-8,-8,-8,-100],#[-8,-8,-8,-8,-8,-8,-8,-8,-8,92,92,92,92],#[-8,-8,-8,-8,-8,-8,-8,-8,92,-8,92,92,92],#[-8,-8,-8,-8,-8,-8,-8,92,-8,92,-8,92,92],#[-8,-8,-8,-8,-8,-8,92,-8,-8,92,92,-8,92],#[-8,-8,-8,-8,-8,-8,-8,92,92,-8,-8,92,92],#[-8,-8,-8,-8,-8,-8,92,-8,92,-8,92,-8,92],#[-8,-8,-8,92,-8,92,-8,92,-8,-8,-8,92,-8],#[-8,-8,92,-8,92,-8,92,-8,-8,-8,92,-8,-8],#[-8,92,-8,-8,92,92,-8,-8,-8,92,-8,-8,-8],#[92,-8,92,92,-8,-8,-8,-8,92,-8,-8,-8,-8],#[92,92,-8,92,-8,92,-8,92,-8,-8,-8,-8,-8],#[92,92,92,-8,92,-8,92,-8,-8,-8,-8,-8,-8],#[92,92,92,92,92,92,-8,-8,-8,-8,-8,-8,-8]]
end ErdosH9BaseForms25
end

/- Module ErdosH9ZeroNeighbour00 -/
section
namespace ErdosH9ZeroNeighbour00
open H14Moment ErdosH9LinearReplay25 ErdosH9Branch25 ErdosH9TypedCore25
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def base:Inputs:=#[#[100,0,0,0,0,0,0,0,0,0,0,0,0],#[0,100,0,0,0,0,0,0,0,0,0,0,0],#[0,0,100,0,0,0,0,0,0,0,0,0,0],#[0,0,0,100,0,0,0,0,0,0,0,0,0],#[0,0,0,0,100,0,0,0,0,0,0,0,0],#[0,0,0,0,0,100,0,0,0,0,0,0,0],#[0,0,0,0,0,0,100,0,0,0,0,0,0],#[0,0,0,0,0,0,0,100,0,0,0,0,0],#[0,0,0,0,0,0,0,0,100,0,0,0,0],#[0,0,0,0,0,0,0,0,0,100,0,0,0],#[0,0,0,0,0,0,0,0,0,0,100,0,0],#[0,0,0,0,0,0,0,0,0,0,0,100,0],#[0,0,0,0,0,0,0,0,0,0,0,0,100],#[-80,20,20,20,20,20,20,20,20,20,20,20,20],#[20,-80,20,20,20,20,20,20,20,20,20,20,20],#[20,20,-80,20,20,20,20,20,20,20,20,20,20],#[20,20,20,-80,20,20,20,20,20,20,20,20,20],#[20,20,20,20,-80,20,20,20,20,20,20,20,20],#[20,20,20,20,20,-80,20,20,20,20,20,20,20],#[20,20,20,20,20,20,-80,20,20,20,20,20,20],#[20,20,20,20,20,20,20,-80,20,20,20,20,20],#[20,20,20,20,20,20,20,20,-80,20,20,20,20],#[20,20,20,20,20,20,20,20,20,-80,20,20,20],#[20,20,20,20,20,20,20,20,20,20,-80,20,20],#[20,20,20,20,20,20,20,20,20,20,20,-80,20],#[20,20,20,20,20,20,20,20,20,20,20,20,-80],#[-60,-60,-60,-60,-60,-60,40,40,40,40,40,40,40],#[-60,-60,-60,40,-60,40,-60,40,40,40,40,40,40],#[-60,-60,40,-60,40,-60,40,-60,40,40,40,40,40],#[-60,40,-60,-60,40,40,40,40,-60,40,40,40,40],#[-60,40,-60,40,40,40,-60,40,-60,40,40,40,40],#[-60,40,40,-60,40,40,40,-60,-60,40,40,40,40],#[40,-60,40,40,-60,-60,40,40,40,-60,40,40,40],#[40,-60,40,40,-60,40,-60,40,40,-60,40,40,40],#[40,-60,40,40,40,-60,40,-60,40,-60,40,40,40],#[40,40,-60,40,-60,40,-60,40,40,40,-60,40,40],#[40,40,-60,40,40,40,-60,40,-60,40,-60,40,40],#[40,40,40,40,-60,40,-60,40,40,-60,-60,40,40],#[40,40,40,-60,40,-60,40,-60,40,40,40,-60,40],#[40,40,40,-60,40,40,40,-60,-60,40,40,-60,40],#[40,40,40,40,40,-60,40,-60,40,-60,40,-60,40],#[40,40,40,40,40,40,-60,40,-60,40,-60,40,-60],#[40,40,40,40,40,40,-60,40,40,-60,-60,40,-60],#[40,40,40,40,40,40,40,-60,-60,40,40,-60,-60],#[40,40,40,40,40,40,40,-60,40,-60,40,-60,-60],#[40,40,40,40,40,40,40,40,-60,40,-60,-60,-60],#[40,40,40,40,40,40,40,40,40,-60,-60,-60,-60],#[8,8,8,8,8,8,8,8,8,-92,-92,-92,-92],#[-100,0,0,0,0,0,0,0,0,0,0,0,0]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def d:ErdosH9CompleteCore25.Cell:=⟨⟨⟨⟨⟨#[#[0,100,0,0,0,0,0,0,0,0,0,0,0],#[8,8,8,8,8,8,8,8,8,-92,-92,-92,-92],#[0,0,100,0,0,0,0,0,0,0,0,0,0],#[40,40,40,-60,40,40,40,-60,-60,40,40,-60,40],#[0,0,0,100,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,100,0,0],#[-60,-60,40,-60,40,-60,40,-60,40,40,40,40,40],#[40,-60,40,40,40,-60,40,-60,40,-60,40,40,40],#[0,0,0,0,0,0,0,0,0,0,0,100,0],#[40,-60,40,40,-60,40,-60,40,40,-60,40,40,40],#[0,0,0,0,0,0,0,0,0,0,0,0,100],#[-60,-60,-60,-60,-60,-60,40,40,40,40,40,40,40],#[20,20,-80,20,20,20,20,20,20,20,20,20,20],#[40,40,40,40,40,40,-60,40,-60,40,-60,40,-60],#[20,20,20,20,-80,20,20,20,20,20,20,20,20],#[40,40,40,40,-60,40,-60,40,40,-60,-60,40,40],#[20,20,20,20,20,-80,20,20,20,20,20,20,20],#[40,40,40,40,40,-60,40,-60,40,-60,40,-60,40],#[20,20,20,20,20,20,20,20,-80,20,20,20,20],#[40,40,40,-60,40,-60,40,-60,40,40,40,-60,40],#[-60,40,40,-60,40,40,40,-60,-60,40,40,40,40],#[-60,40,-60,40,40,40,-60,40,-60,40,40,40,40],#[40,-60,40,40,-60,-60,40,40,40,-60,40,40,40],#[40,40,-60,40,-60,40,-60,40,40,40,-60,40,40],#[40,40,-60,40,40,40,-60,40,-60,40,-60,40,40],#[40,40,40,40,40,40,40,-60,-60,40,40,-60,-60],#[49,77,17,69,50,100,0,0,0,0,0,0,0],#[-100,0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1,1]],[(0,1,31519581021905430),(2,3,25922776885649880),(2,1,88849976979319980),(4,1,40484376473357130),(5,6,15629969683467420),(5,7,1069986673816650),(8,9,19395852033596520),(10,11,13126181502806790),(12,13,21517432372578870),(14,14,8619134083805775),(14,11,62540485480533960),(14,15,10220294235471150),(14,3,19189451307220830),(14,1,12209937068546100),(16,11,55057913363527920),(16,7,3420032614921320),(16,17,36223810865650530),(16,1,15629969683467420),(18,15,7909831408711920),(18,19,41357310490933770),(11,11,5415230675891805),(11,20,12209937068546100),(6,17,6824782891215030),(21,13,3420032614921320),(22,22,11999790283190280),(22,9,15629969683467420),(22,15,5482677943022730),(9,15,19395852033596520),(7,17,6455140851147720),(23,23,8390160313056660),(23,24,21192169512770070),(24,19,4238246061456600),(24,13,28895600195106300),(15,15,23124452366993055),(15,1,19395852033596520),(19,17,21280995351168000),(3,25,9706148887885470),(17,1,13279923742362750),(25,25,38878027521151987),(27,28,133068041218225203600000000)],[],[(1110,5,14176150114842690),(6824,8,38575473384811680),(2620,7,4573661502146790),(7492,7,40557505936106040),(6528,6,49368250480267192),(5442,7,323688076794690),(8072,6,8700427134650850),(58,7,53914664693440890),(8000,7,19511825545697910),(1622,8,39264067778520540),(2218,4,21280995351168000),(6536,5,48002385761100922),(566,6,49398347480259000),(62,6,1380148567924320),(1620,8,33699457142948250),(566,7,2008927579263120),(1622,5,29406273838028160),(2218,8,32415657300745290)]⟩,[]⟩,[]⟩,[(63,2688,26,39013210253700000)]⟩,[]⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def wits:List Witness:=[(1,[(1,1)]),(1,[(47,1)]),(1,[(2,1)]),(1,[(39,1)]),(1,[(2,1)]),(1,[(47,1)]),(1,[(3,1)]),(1,[(47,1)]),(1,[(10,1)]),(1,[(28,1)]),(1,[(10,1)]),(1,[(34,1)]),(1,[(11,1)]),(1,[(33,1)]),(1,[(12,1)]),(1,[(26,1)]),(1,[(15,1)]),(1,[(41,1)]),(1,[(17,1)]),(1,[(17,1)]),(1,[(17,1)]),(1,[(26,1)]),(1,[(17,1)]),(1,[(37,1)]),(1,[(17,1)]),(1,[(39,1)]),(1,[(17,1)]),(1,[(47,1)]),(1,[(18,1)]),(1,[(26,1)]),(1,[(18,1)]),(1,[(34,1)]),(1,[(18,1)]),(1,[(40,1)]),(1,[(18,1)]),(1,[(47,1)]),(1,[(21,1)]),(1,[(37,1)]),(1,[(21,1)]),(1,[(38,1)]),(1,[(26,1)]),(1,[(26,1)]),(1,[(26,1)]),(1,[(31,1)]),(1,[(28,1)]),(1,[(40,1)]),(1,[(30,1)]),(1,[(41,1)]),(1,[(32,1)]),(1,[(32,1)]),(1,[(32,1)]),(1,[(33,1)]),(1,[(32,1)]),(1,[(37,1)]),(1,[(33,1)]),(1,[(37,1)]),(1,[(34,1)]),(1,[(40,1)]),(1,[(35,1)]),(1,[(35,1)]),(1,[(35,1)]),(1,[(36,1)]),(1,[(36,1)]),(1,[(38,1)]),(1,[(36,1)]),(1,[(41,1)]),(1,[(37,1)]),(1,[(37,1)]),(1,[(37,1)]),(1,[(47,1)]),(1,[(38,1)]),(1,[(40,1)]),(1,[(39,1)]),(1,[(43,1)]),(1,[(40,1)]),(1,[(47,1)]),(1,[(43,1)]),(1,[(43,1)]),(1,[(48,1)]),(1,[]),(1000000,[(27,19231),(47,19231)]),(1000000,[(31,19231),(47,19231),(48,20000)]),(1000000,[(38,19231),(47,19231)]),(1000000,[(27,19231),(47,19231),(48,20000)]),(1000000,[(26,19231),(47,19231)]),(10000,[(14,33),(21,167),(27,167),(28,167),(41,200),(47,167),(48,200)]),(1000000,[(36,19231),(47,19231)]),(1000000,[(26,19231),(47,19231),(48,20000)]),(10000,[(43,167)]),(1000000,[(26,19231),(47,19231),(48,20000)]),(10000,[(14,33),(21,167),(27,167),(28,167),(41,200),(47,167)]),(1000000,[(26,19231),(47,19231),(48,20000)]),(1000000,[(31,19231),(47,19231)]),(10000,[(26,167),(48,200)]),(10000,[(26,167)]),(1000000,[(36,19231),(47,19231),(48,20000)]),(1000000,[(41,19231),(47,19231)]),(10000,[(26,167),(48,200)]),(1000000,[(27,19231),(47,19231)]),(1000000,[(38,19231),(47,19231),(48,20000)]),(1000000,[(28,19231),(47,19231)]),(1000000,[(36,19231),(47,19231),(48,20000)]),(1000000,[(31,19231),(47,19231)]),(1000000,[(27,19231),(47,19231),(48,20000)]),(1000000,[(26,19231),(47,19231)]),(1000000,[(31,19231),(47,19231),(48,20000)]),(10000,[(26,167)]),(1000000,[(43,19231),(47,19231),(48,20000)]),(1000000,[(35,19231),(47,19231)]),(1000000,[(28,19231),(47,19231),(48,20000)]),(1000000,[(26,19231),(47,19231)]),(800,[(16,1),(19,15),(26,14),(39,15),(41,15),(47,15),(48,16)]),(1000000,[(27,19231),(47,19231)]),(1000000,[(31,19231),(47,19231),(48,20000)]),(1000000,[(28,19231),(47,19231)]),(1000000,[(35,19231),(47,19231),(48,20000)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem solve (near:ErdosH9CompleteCore25.NearOK):Sol base []:=leaf d (by decide +kernel) near base [] wits (by decide +kernel)
end ErdosH9ZeroNeighbour00
end

/- Module ErdosH9SemanticRows25 -/
section
/- Readable mathematical meaning of every signed linear premise used in the
H9 atlas or a deficient-site face. Numerical rows are never graph axioms. -/
namespace ErdosH9SemanticRows25
open Finset H14Moment ErdosH9TypedCore25 ErdosH9LinearReplay25 ErdosH9Branch25
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev mass (a:ℕ)(w:Wt 13):ℝ:=lval (indicator (sites a)) w
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def ind (a:ℕ):Prop:=∀i∈sites a,∀j∈sites a,graph i j=0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def isHood (a b:ℕ):Prop:=∀j:Site,j∈sites b ↔ ∃i∈sites a,graph i j=1
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (a:ℕ):Decidable (ind a):=by unfold ind;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (a b:ℕ):Decidable (isHood a b):=by unfold isHood;infer_instance

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem massEq (a:ℕ)(w:Wt 13):mass a w=∑i∈sites a,w i:=by
 simp [mass,lval,indicator,ite_mul]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem nonneg (a:ℕ)(w:Wt 13)(h:∀i,0≤ w i):0≤ mass a w:=by rw[massEq];exact sum_nonneg fun i _=> h i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem atMost (a:ℕ)(w:Wt 13)(h:∀i,0≤ w i):mass a w≤ totalW w:=by
 rw[massEq];exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=> h i)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Basic (w:Wt 13):Prop where
 nn:∀i,0≤ w i
 single:∀a:ℕ,(sites a).card=1→5*mass a w≤ totalW w
 upper:∀a:ℕ,ind a→5*mass a w≤2*totalW w
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Gained (w:Wt 13):Prop where
 first:mass 2 w≤ mass 1 w
 second:mass 8 w≤ mass 4 w
 expansion:∀a b:ℕ,(sites a).Nonempty→ ind a→ isHood a b→23*mass a w+2*totalW w≤25*mass b w
 degree:∀a b:ℕ,(sites a).card=1→ isHood a b→2*totalW w≤25*mass b w
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Facts (q:ℕ)(w:Wt 13):Prop extends Basic w where
 full:q=13→ Gained w
 zero:q<13→ mass (2^q) w=0
 low:q<13→∀b:ℕ,isHood (2^q) b→25*mass b w≤2*totalW w
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
inductive E where
| pos (a:ℕ)|single (a:ℕ)|indep (a:ℕ)|order (a b:ℕ)|weak (a b:ℕ)|gain (a b:ℕ)|degree (a b:ℕ)|neg (a:ℕ)|low (a b:ℕ)
 deriving DecidableEq,Inhabited

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Valid (q:ℕ):E→ Prop
|.pos _=> True
|.single a=>(sites a).card=1
|.indep a=> ind a
|.order a b=> q=13 ∧ ((a=1 ∧ b=2) ∨ (a=4 ∧ b=8))
|.weak a b=> q=13 ∧ (sites a).Nonempty ∧ ind a ∧ isHood a b
|.gain a b=> q=13 ∧ (sites a).Nonempty ∧ ind a ∧ isHood a b
|.degree a b=> q=13 ∧ (sites a).card=1 ∧ isHood a b
|.neg a=> q<13 ∧ a=2^q
|.low a b=> q<13 ∧ a=2^q ∧ isHood a b
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (q:ℕ)(e:E):Decidable (Valid q e):=by cases e <;> dsimp [Valid] <;> infer_instance

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def line (a b:ℕ)(p r c:ℤ):Vec 13:=fun i=> p*indicator (sites a) i+r*indicator (sites b) i+c
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def row:E→ Vec 13
|.pos a=> line a 0 100 0 0
|.single a=> line a 0 (-100) 0 20
|.indep a=> line a 0 (-100) 0 40
|.order a b=> line a b 100 (-100) 0
|.weak a b=> line b a 100 (-100) 0
|.gain a b=> line b a 100 (-92) (-8)
|.degree _ b=> line b 0 100 0 (-8)
|.neg a=> line a 0 (-100) 0 0
|.low _ b=> line b 0 (-100) 0 8

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem evaluate (a b:ℕ)(p r c:ℤ)(w:Wt 13):lval (line a b p r c) w=(p:ℝ)*mass a w+(r:ℝ)*mass b w+(c:ℝ)*totalW w:=by
 unfold mass line lval totalW
 simp only[Int.cast_add,Int.cast_mul,add_mul,mul_assoc,sum_add_distrib,mul_sum]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sound (q:ℕ)(w:Wt 13)(h:Facts q w)(e:E)(ok:Valid q e):0≤ lval (row e) w:=by
 cases e with
 | pos a=> norm_num [row,evaluate];linarith only[nonneg a w h.nn]
 | single a=> norm_num [row,evaluate];linarith only[h.single a ok]
 | indep a=> norm_num [row,evaluate];linarith only[h.upper a ok]
 | order a b=> obtain ⟨eq,u⟩:=ok;rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [row,evaluate] <;> linarith only[(h.full eq).first,(h.full eq).second]
 | weak a b=> obtain ⟨eq,ne,ind,hood⟩:=ok;norm_num [row,evaluate];linarith only[(h.full eq).expansion a b ne ind hood,atMost a w h.nn]
 | gain a b=> obtain ⟨eq,ne,ind,hood⟩:=ok;norm_num [row,evaluate];linarith only[(h.full eq).expansion a b ne ind hood]
 | degree a b=> obtain ⟨eq,one,hood⟩:=ok;norm_num [row,evaluate];linarith only[(h.full eq).degree a b one hood]
 | neg a=> obtain ⟨h0,rfl⟩:=ok;simp [row,evaluate,h.zero h0]
 | low a b=> obtain ⟨h0,rfl,hood⟩:=ok;norm_num [row,evaluate];linarith only[h.low h0 b hood]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Agree (q:ℕ)(B:Inputs)(es:Array E):Prop:=B.size=es.size ∧ ∀k:Fin es.size,Valid q es[k.val] ∧ ∀i:Site,read B k.val i=row es[k.val] i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (q:ℕ)(B:Inputs)(es:Array E):Decidable (Agree q B es):=by unfold Agree;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem context (q:ℕ)(B:Inputs)(es:Array E)(agree:Agree q B es)(w:Wt 13)(hw:Facts q w):Context B [] w:=by
 refine ⟨?_,by simp⟩;intro k;by_cases valid:k< es.size
 · obtain ⟨ok,eq⟩:=agree.2 ⟨k,valid⟩
   rw[show read B k=row es[k] from funext eq];exact sound q w hw _ ok
 · have hb:B.size≤ k:=by rw[agree.1];omega
   simp [ErdosH9LinearReplay25.read,Array.getElem?_eq_none hb,lval]
end ErdosH9SemanticRows25
end

/- Module ErdosH9CertifiedRows00 -/
section
namespace ErdosH9CertifiedRows00
open ErdosH9SemanticRows25 ErdosH9Branch25 H14Moment
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def es:Array E:=#[.pos 1,.pos 2,.pos 4,.pos 8,.pos 16,.pos 32,.pos 64,.pos 128,.pos 256,.pos 512,.pos 1024,.pos 2048,.pos 4096,.single 1,.single 2,.single 4,.single 8,.single 16,.single 32,.single 64,.single 128,.single 256,.single 512,.single 1024,.single 2048,.single 4096,.indep 63,.indep 87,.indep 171,.indep 269,.indep 325,.indep 393,.indep 562,.indep 594,.indep 674,.indep 1108,.indep 1348,.indep 1616,.indep 2216,.indep 2440,.indep 2720,.indep 5440,.indep 5696,.indep 6528,.indep 6784,.indep 7424,.indep 7680,.low 1 7680,.neg 1]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem agrees:Agree 0 ErdosH9ZeroNeighbour00.base es:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sufficient (w:Wt 13)(h:Facts 0 w):Context ErdosH9ZeroNeighbour00.base [] w:=context _ _ _ agrees w h
end ErdosH9CertifiedRows00
end

/- Module ErdosH9ZeroNeighbour01 -/
section
namespace ErdosH9ZeroNeighbour01
open H14Moment ErdosH9LinearReplay25 ErdosH9Branch25 ErdosH9TypedCore25
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def base:Inputs:=#[#[100,0,0,0,0,0,0,0,0,0,0,0,0],#[0,100,0,0,0,0,0,0,0,0,0,0,0],#[0,0,100,0,0,0,0,0,0,0,0,0,0],#[0,0,0,100,0,0,0,0,0,0,0,0,0],#[0,0,0,0,100,0,0,0,0,0,0,0,0],#[0,0,0,0,0,100,0,0,0,0,0,0,0],#[0,0,0,0,0,0,100,0,0,0,0,0,0],#[0,0,0,0,0,0,0,100,0,0,0,0,0],#[0,0,0,0,0,0,0,0,100,0,0,0,0],#[0,0,0,0,0,0,0,0,0,100,0,0,0],#[0,0,0,0,0,0,0,0,0,0,100,0,0],#[0,0,0,0,0,0,0,0,0,0,0,100,0],#[0,0,0,0,0,0,0,0,0,0,0,0,100],#[-80,20,20,20,20,20,20,20,20,20,20,20,20],#[20,-80,20,20,20,20,20,20,20,20,20,20,20],#[20,20,-80,20,20,20,20,20,20,20,20,20,20],#[20,20,20,-80,20,20,20,20,20,20,20,20,20],#[20,20,20,20,-80,20,20,20,20,20,20,20,20],#[20,20,20,20,20,-80,20,20,20,20,20,20,20],#[20,20,20,20,20,20,-80,20,20,20,20,20,20],#[20,20,20,20,20,20,20,-80,20,20,20,20,20],#[20,20,20,20,20,20,20,20,-80,20,20,20,20],#[20,20,20,20,20,20,20,20,20,-80,20,20,20],#[20,20,20,20,20,20,20,20,20,20,-80,20,20],#[20,20,20,20,20,20,20,20,20,20,20,-80,20],#[20,20,20,20,20,20,20,20,20,20,20,20,-80],#[-60,-60,-60,-60,-60,-60,40,40,40,40,40,40,40],#[-60,-60,-60,40,-60,40,-60,40,40,40,40,40,40],#[-60,-60,40,-60,40,-60,40,-60,40,40,40,40,40],#[-60,40,-60,-60,40,40,40,40,-60,40,40,40,40],#[-60,40,-60,40,40,40,-60,40,-60,40,40,40,40],#[-60,40,40,-60,40,40,40,-60,-60,40,40,40,40],#[40,-60,40,40,-60,-60,40,40,40,-60,40,40,40],#[40,-60,40,40,-60,40,-60,40,40,-60,40,40,40],#[40,-60,40,40,40,-60,40,-60,40,-60,40,40,40],#[40,40,-60,40,-60,40,-60,40,40,40,-60,40,40],#[40,40,-60,40,40,40,-60,40,-60,40,-60,40,40],#[40,40,40,40,-60,40,-60,40,40,-60,-60,40,40],#[40,40,40,-60,40,-60,40,-60,40,40,40,-60,40],#[40,40,40,-60,40,40,40,-60,-60,40,40,-60,40],#[40,40,40,40,40,-60,40,-60,40,-60,40,-60,40],#[40,40,40,40,40,40,-60,40,-60,40,-60,40,-60],#[40,40,40,40,40,40,-60,40,40,-60,-60,40,-60],#[40,40,40,40,40,40,40,-60,-60,40,40,-60,-60],#[40,40,40,40,40,40,40,-60,40,-60,40,-60,-60],#[40,40,40,40,40,40,40,40,-60,40,-60,-60,-60],#[40,40,40,40,40,40,40,40,40,-60,-60,-60,-60],#[8,8,8,8,8,8,8,8,-92,8,-92,-92,-92],#[0,-100,0,0,0,0,0,0,0,0,0,0,0]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def d:ErdosH9CompleteCore25.Cell:=⟨⟨⟨⟨⟨#[#[100,0,0,0,0,0,0,0,0,0,0,0,0],#[-60,-60,-60,-60,-60,-60,40,40,40,40,40,40,40],#[-60,40,-60,-60,40,40,40,40,-60,40,40,40,40],#[8,8,8,8,8,8,8,8,-92,8,-92,-92,-92],#[0,0,0,0,100,0,0,0,0,0,0,0,0],#[40,40,40,40,40,-60,40,-60,40,-60,40,-60,40],#[0,0,0,0,0,100,0,0,0,0,0,0,0],#[0,0,0,0,0,0,100,0,0,0,0,0,0],#[40,40,40,-60,40,40,40,-60,-60,40,40,-60,40],#[0,0,0,0,0,0,0,0,100,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,100,0,0],#[-60,40,40,-60,40,40,40,-60,-60,40,40,40,40],#[0,0,0,0,0,0,0,0,0,0,0,0,100],#[40,40,-60,40,40,40,-60,40,-60,40,-60,40,40],#[20,20,-80,20,20,20,20,20,20,20,20,20,20],#[20,20,20,-80,20,20,20,20,20,20,20,20,20],#[20,20,20,20,20,20,-80,20,20,20,20,20,20],#[20,20,20,20,20,20,20,20,20,-80,20,20,20],#[40,40,40,-60,40,-60,40,-60,40,40,40,-60,40],#[40,-60,40,40,40,-60,40,-60,40,-60,40,40,40],#[-60,-60,-60,40,-60,40,-60,40,40,40,40,40,40],#[-60,40,-60,40,40,40,-60,40,-60,40,40,40,40],#[40,40,40,40,40,40,40,-60,40,-60,40,-60,-60],#[40,40,-60,40,-60,40,-60,40,40,40,-60,40,40],#[40,40,40,40,-60,40,-60,40,40,-60,-60,40,40],#[40,40,40,40,40,40,-60,40,40,-60,-60,40,-60],#[40,40,40,40,40,40,40,40,-60,40,-60,-60,-60],#[40,40,40,40,40,40,40,-60,-60,40,40,-60,-60],#[0,-100,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1,1]],[(0,1,758104614),(0,2,1076387744),(0,3,635864940),(4,5,1582841946),(4,3,2611451300),(6,3,10590807580),(7,8,1313700908),(9,5,2371599047),(10,11,1041699772),(12,13,839790380),(14,14,2214294304),(14,1,20758193115),(14,13,15841904219),(14,3,703794460),(15,1,816233070),(15,11,628000854),(15,3,703794460),(16,11,538785236),(17,18,1278561624),(1,1,387457836),(1,19,1242579696),(1,18,640648562),(20,11,1373880444),(2,21,703794460),(2,13,1172621958),(2,8,353828198),(21,13,745879590),(11,8,1640664544),(19,22,1166786090),(23,13,3094349814),(23,3,745879590),(13,13,1265886490),(13,24,444874446),(24,25,538785236),(18,5,900888156),(18,3,1166786090),(8,8,1184650834),(8,26,473878454),(5,22,6012610278),(27,22,6640611132),(28,29,17549580212900000000)],[],[(5696,7,2399223916),(1108,9,23236767099),(45,7,579359386),(6784,6,10771758684),(301,7,20472408201),(5712,7,447738988),(1365,3,4378395808),(6816,3,7907116454),(6312,9,1985524998),(1109,9,19458108),(7840,6,315982305),(1309,6,54994574),(2217,2,2085538990),(8096,6,2638383147)]⟩,[]⟩,[]⟩,[]⟩,[]⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def wits:List Witness:=[(1,[(0,1)]),(1,[(26,1)]),(1,[(0,1)]),(1,[(29,1)]),(1,[(0,1)]),(1,[(47,1)]),(1,[(4,1)]),(1,[(40,1)]),(1,[(4,1)]),(1,[(47,1)]),(1,[(5,1)]),(1,[(47,1)]),(1,[(6,1)]),(1,[(39,1)]),(1,[(8,1)]),(1,[(40,1)]),(1,[(10,1)]),(1,[(31,1)]),(1,[(12,1)]),(1,[(36,1)]),(1,[(15,1)]),(1,[(15,1)]),(1,[(15,1)]),(1,[(26,1)]),(1,[(15,1)]),(1,[(36,1)]),(1,[(15,1)]),(1,[(47,1)]),(1,[(16,1)]),(1,[(26,1)]),(1,[(16,1)]),(1,[(31,1)]),(1,[(16,1)]),(1,[(47,1)]),(1,[(19,1)]),(1,[(31,1)]),(1,[(22,1)]),(1,[(38,1)]),(1,[(26,1)]),(1,[(26,1)]),(1,[(26,1)]),(1,[(34,1)]),(1,[(26,1)]),(1,[(38,1)]),(1,[(27,1)]),(1,[(31,1)]),(1,[(29,1)]),(1,[(30,1)]),(1,[(29,1)]),(1,[(36,1)]),(1,[(29,1)]),(1,[(39,1)]),(1,[(30,1)]),(1,[(36,1)]),(1,[(31,1)]),(1,[(39,1)]),(1,[(34,1)]),(1,[(44,1)]),(1,[(35,1)]),(1,[(36,1)]),(1,[(35,1)]),(1,[(47,1)]),(1,[(36,1)]),(1,[(36,1)]),(1,[(36,1)]),(1,[(37,1)]),(1,[(37,1)]),(1,[(42,1)]),(1,[(38,1)]),(1,[(40,1)]),(1,[(38,1)]),(1,[(47,1)]),(1,[(39,1)]),(1,[(39,1)]),(1,[(39,1)]),(1,[(45,1)]),(1,[(40,1)]),(1,[(44,1)]),(1,[(43,1)]),(1,[(44,1)]),(1,[(48,1)]),(1,[]),(10000,[(42,167)]),(1000000,[(26,19231),(47,19231),(48,20000)]),(10000,[(35,167)]),(1000000,[(28,19231),(47,19231),(48,20000)]),(10000,[(26,167)]),(1000000,[(37,19231),(47,19231),(48,20000)]),(10000,[(44,167)]),(1000000,[(26,19231),(47,19231),(48,20000)]),(1000000,[(26,19231),(47,19231)]),(1000000,[(37,19231),(47,19231),(48,20000)]),(1000000,[(37,19231),(47,19231)]),(1000000,[(26,19231),(47,19231),(48,20000)]),(1000000,[(27,19231),(47,19231)]),(1000000,[(40,19231),(47,19231),(48,20000)]),(1000000,[(40,19231),(47,19231)]),(1000000,[(27,19231),(47,19231),(48,20000)]),(1000000,[(38,19231),(47,19231)]),(1000000,[(27,19231),(47,19231),(48,20000)]),(1000000,[(27,19231),(47,19231)]),(1000000,[(38,19231),(47,19231),(48,20000)]),(1000000,[(40,19231),(47,19231)]),(1000000,[(26,19231),(47,19231),(48,20000)]),(1000000,[(26,19231),(47,19231)]),(1000000,[(40,19231),(47,19231),(48,20000)]),(1000000,[(28,19231),(47,19231)]),(1000000,[(37,19231),(47,19231),(48,20000)]),(1000000,[(40,19231),(47,19231)]),(10000,[(26,167),(48,200)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem solve (near:ErdosH9CompleteCore25.NearOK):Sol base []:=leaf d (by decide +kernel) near base [] wits (by decide +kernel)
end ErdosH9ZeroNeighbour01
end

/- Module ErdosH9CertifiedRows01 -/
section
namespace ErdosH9CertifiedRows01
open ErdosH9SemanticRows25 ErdosH9Branch25 H14Moment
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def es:Array E:=#[.pos 1,.pos 2,.pos 4,.pos 8,.pos 16,.pos 32,.pos 64,.pos 128,.pos 256,.pos 512,.pos 1024,.pos 2048,.pos 4096,.single 1,.single 2,.single 4,.single 8,.single 16,.single 32,.single 64,.single 128,.single 256,.single 512,.single 1024,.single 2048,.single 4096,.indep 63,.indep 87,.indep 171,.indep 269,.indep 325,.indep 393,.indep 562,.indep 594,.indep 674,.indep 1108,.indep 1348,.indep 1616,.indep 2216,.indep 2440,.indep 2720,.indep 5440,.indep 5696,.indep 6528,.indep 6784,.indep 7424,.indep 7680,.low 2 7424,.neg 2]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem agrees:Agree 1 ErdosH9ZeroNeighbour01.base es:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sufficient (w:Wt 13)(h:Facts 1 w):Context ErdosH9ZeroNeighbour01.base [] w:=context _ _ _ agrees w h
end ErdosH9CertifiedRows01
end

/- Module ErdosH9ZeroNeighbour02 -/
section
namespace ErdosH9ZeroNeighbour02
open H14Moment ErdosH9LinearReplay25 ErdosH9Branch25 ErdosH9TypedCore25
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def base:Inputs:=#[#[100,0,0,0,0,0,0,0,0,0,0,0,0],#[0,100,0,0,0,0,0,0,0,0,0,0,0],#[0,0,100,0,0,0,0,0,0,0,0,0,0],#[0,0,0,100,0,0,0,0,0,0,0,0,0],#[0,0,0,0,100,0,0,0,0,0,0,0,0],#[0,0,0,0,0,100,0,0,0,0,0,0,0],#[0,0,0,0,0,0,100,0,0,0,0,0,0],#[0,0,0,0,0,0,0,100,0,0,0,0,0],#[0,0,0,0,0,0,0,0,100,0,0,0,0],#[0,0,0,0,0,0,0,0,0,100,0,0,0],#[0,0,0,0,0,0,0,0,0,0,100,0,0],#[0,0,0,0,0,0,0,0,0,0,0,100,0],#[0,0,0,0,0,0,0,0,0,0,0,0,100],#[-80,20,20,20,20,20,20,20,20,20,20,20,20],#[20,-80,20,20,20,20,20,20,20,20,20,20,20],#[20,20,-80,20,20,20,20,20,20,20,20,20,20],#[20,20,20,-80,20,20,20,20,20,20,20,20,20],#[20,20,20,20,-80,20,20,20,20,20,20,20,20],#[20,20,20,20,20,-80,20,20,20,20,20,20,20],#[20,20,20,20,20,20,-80,20,20,20,20,20,20],#[20,20,20,20,20,20,20,-80,20,20,20,20,20],#[20,20,20,20,20,20,20,20,-80,20,20,20,20],#[20,20,20,20,20,20,20,20,20,-80,20,20,20],#[20,20,20,20,20,20,20,20,20,20,-80,20,20],#[20,20,20,20,20,20,20,20,20,20,20,-80,20],#[20,20,20,20,20,20,20,20,20,20,20,20,-80],#[-60,-60,-60,-60,-60,-60,40,40,40,40,40,40,40],#[-60,-60,-60,40,-60,40,-60,40,40,40,40,40,40],#[-60,-60,40,-60,40,-60,40,-60,40,40,40,40,40],#[-60,40,-60,-60,40,40,40,40,-60,40,40,40,40],#[-60,40,-60,40,40,40,-60,40,-60,40,40,40,40],#[-60,40,40,-60,40,40,40,-60,-60,40,40,40,40],#[40,-60,40,40,-60,-60,40,40,40,-60,40,40,40],#[40,-60,40,40,-60,40,-60,40,40,-60,40,40,40],#[40,-60,40,40,40,-60,40,-60,40,-60,40,40,40],#[40,40,-60,40,-60,40,-60,40,40,40,-60,40,40],#[40,40,-60,40,40,40,-60,40,-60,40,-60,40,40],#[40,40,40,40,-60,40,-60,40,40,-60,-60,40,40],#[40,40,40,-60,40,-60,40,-60,40,40,40,-60,40],#[40,40,40,-60,40,40,40,-60,-60,40,40,-60,40],#[40,40,40,40,40,-60,40,-60,40,-60,40,-60,40],#[40,40,40,40,40,40,-60,40,-60,40,-60,40,-60],#[40,40,40,40,40,40,-60,40,40,-60,-60,40,-60],#[40,40,40,40,40,40,40,-60,-60,40,40,-60,-60],#[40,40,40,40,40,40,40,-60,40,-60,40,-60,-60],#[40,40,40,40,40,40,40,40,-60,40,-60,-60,-60],#[40,40,40,40,40,40,40,40,40,-60,-60,-60,-60],#[8,8,8,8,8,8,8,-92,8,-92,8,-92,-92],#[0,0,-100,0,0,0,0,0,0,0,0,0,0]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def neg:Vec 13:=fun _ => -1
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def wt:Witness:=(12,[(26,1),(41,1),(47,1)])
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem impossible (w:Wt 13)(nn:∀i,0≤ w i)(positive:0< totalW w)(ctx:Context base [] w):False:=by
 have s:=single (path base []) w nn (liftKnown base [] w ctx) neg wt (by decide +kernel)
 have eq:lval neg w= -totalW w:=by simp [lval,neg,totalW,Finset.sum_neg_distrib]
 rw[eq]at s;linarith
end ErdosH9ZeroNeighbour02
end

/- Module ErdosH9CertifiedRows02 -/
section
namespace ErdosH9CertifiedRows02
open ErdosH9SemanticRows25 ErdosH9Branch25 H14Moment
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def es:Array E:=#[.pos 1,.pos 2,.pos 4,.pos 8,.pos 16,.pos 32,.pos 64,.pos 128,.pos 256,.pos 512,.pos 1024,.pos 2048,.pos 4096,.single 1,.single 2,.single 4,.single 8,.single 16,.single 32,.single 64,.single 128,.single 256,.single 512,.single 1024,.single 2048,.single 4096,.indep 63,.indep 87,.indep 171,.indep 269,.indep 325,.indep 393,.indep 562,.indep 594,.indep 674,.indep 1108,.indep 1348,.indep 1616,.indep 2216,.indep 2440,.indep 2720,.indep 5440,.indep 5696,.indep 6528,.indep 6784,.indep 7424,.indep 7680,.low 4 6784,.neg 4]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem agrees:Agree 2 ErdosH9ZeroNeighbour02.base es:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sufficient (w:Wt 13)(h:Facts 2 w):Context ErdosH9ZeroNeighbour02.base [] w:=context _ _ _ agrees w h
end ErdosH9CertifiedRows02
end

/- Module ErdosH9ZeroNeighbour03 -/
section
namespace ErdosH9ZeroNeighbour03
open H14Moment ErdosH9LinearReplay25 ErdosH9Branch25 ErdosH9TypedCore25
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def base:Inputs:=#[#[100,0,0,0,0,0,0,0,0,0,0,0,0],#[0,100,0,0,0,0,0,0,0,0,0,0,0],#[0,0,100,0,0,0,0,0,0,0,0,0,0],#[0,0,0,100,0,0,0,0,0,0,0,0,0],#[0,0,0,0,100,0,0,0,0,0,0,0,0],#[0,0,0,0,0,100,0,0,0,0,0,0,0],#[0,0,0,0,0,0,100,0,0,0,0,0,0],#[0,0,0,0,0,0,0,100,0,0,0,0,0],#[0,0,0,0,0,0,0,0,100,0,0,0,0],#[0,0,0,0,0,0,0,0,0,100,0,0,0],#[0,0,0,0,0,0,0,0,0,0,100,0,0],#[0,0,0,0,0,0,0,0,0,0,0,100,0],#[0,0,0,0,0,0,0,0,0,0,0,0,100],#[-80,20,20,20,20,20,20,20,20,20,20,20,20],#[20,-80,20,20,20,20,20,20,20,20,20,20,20],#[20,20,-80,20,20,20,20,20,20,20,20,20,20],#[20,20,20,-80,20,20,20,20,20,20,20,20,20],#[20,20,20,20,-80,20,20,20,20,20,20,20,20],#[20,20,20,20,20,-80,20,20,20,20,20,20,20],#[20,20,20,20,20,20,-80,20,20,20,20,20,20],#[20,20,20,20,20,20,20,-80,20,20,20,20,20],#[20,20,20,20,20,20,20,20,-80,20,20,20,20],#[20,20,20,20,20,20,20,20,20,-80,20,20,20],#[20,20,20,20,20,20,20,20,20,20,-80,20,20],#[20,20,20,20,20,20,20,20,20,20,20,-80,20],#[20,20,20,20,20,20,20,20,20,20,20,20,-80],#[-60,-60,-60,-60,-60,-60,40,40,40,40,40,40,40],#[-60,-60,-60,40,-60,40,-60,40,40,40,40,40,40],#[-60,-60,40,-60,40,-60,40,-60,40,40,40,40,40],#[-60,40,-60,-60,40,40,40,40,-60,40,40,40,40],#[-60,40,-60,40,40,40,-60,40,-60,40,40,40,40],#[-60,40,40,-60,40,40,40,-60,-60,40,40,40,40],#[40,-60,40,40,-60,-60,40,40,40,-60,40,40,40],#[40,-60,40,40,-60,40,-60,40,40,-60,40,40,40],#[40,-60,40,40,40,-60,40,-60,40,-60,40,40,40],#[40,40,-60,40,-60,40,-60,40,40,40,-60,40,40],#[40,40,-60,40,40,40,-60,40,-60,40,-60,40,40],#[40,40,40,40,-60,40,-60,40,40,-60,-60,40,40],#[40,40,40,-60,40,-60,40,-60,40,40,40,-60,40],#[40,40,40,-60,40,40,40,-60,-60,40,40,-60,40],#[40,40,40,40,40,-60,40,-60,40,-60,40,-60,40],#[40,40,40,40,40,40,-60,40,-60,40,-60,40,-60],#[40,40,40,40,40,40,-60,40,40,-60,-60,40,-60],#[40,40,40,40,40,40,40,-60,-60,40,40,-60,-60],#[40,40,40,40,40,40,40,-60,40,-60,40,-60,-60],#[40,40,40,40,40,40,40,40,-60,40,-60,-60,-60],#[40,40,40,40,40,40,40,40,40,-60,-60,-60,-60],#[8,8,8,8,8,8,-92,8,8,-92,-92,8,-92],#[0,0,0,-100,0,0,0,0,0,0,0,0,0]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def neg:Vec 13:=fun _ => -1
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def wt:Witness:=(12,[(26,1),(43,1),(47,1)])
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem impossible (w:Wt 13)(nn:∀i,0≤ w i)(positive:0< totalW w)(ctx:Context base [] w):False:=by
 have s:=single (path base []) w nn (liftKnown base [] w ctx) neg wt (by decide +kernel)
 have eq:lval neg w= -totalW w:=by simp [lval,neg,totalW,Finset.sum_neg_distrib]
 rw[eq]at s;linarith
end ErdosH9ZeroNeighbour03
end

/- Module ErdosH9CertifiedRows03 -/
section
namespace ErdosH9CertifiedRows03
open ErdosH9SemanticRows25 ErdosH9Branch25 H14Moment
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def es:Array E:=#[.pos 1,.pos 2,.pos 4,.pos 8,.pos 16,.pos 32,.pos 64,.pos 128,.pos 256,.pos 512,.pos 1024,.pos 2048,.pos 4096,.single 1,.single 2,.single 4,.single 8,.single 16,.single 32,.single 64,.single 128,.single 256,.single 512,.single 1024,.single 2048,.single 4096,.indep 63,.indep 87,.indep 171,.indep 269,.indep 325,.indep 393,.indep 562,.indep 594,.indep 674,.indep 1108,.indep 1348,.indep 1616,.indep 2216,.indep 2440,.indep 2720,.indep 5440,.indep 5696,.indep 6528,.indep 6784,.indep 7424,.indep 7680,.low 8 5696,.neg 8]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem agrees:Agree 3 ErdosH9ZeroNeighbour03.base es:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sufficient (w:Wt 13)(h:Facts 3 w):Context ErdosH9ZeroNeighbour03.base [] w:=context _ _ _ agrees w h
end ErdosH9CertifiedRows03
end

/- Module ErdosH9ZeroNeighbour04 -/
section
namespace ErdosH9ZeroNeighbour04
open H14Moment ErdosH9LinearReplay25 ErdosH9Branch25 ErdosH9TypedCore25
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def base:Inputs:=#[#[100,0,0,0,0,0,0,0,0,0,0,0,0],#[0,100,0,0,0,0,0,0,0,0,0,0,0],#[0,0,100,0,0,0,0,0,0,0,0,0,0],#[0,0,0,100,0,0,0,0,0,0,0,0,0],#[0,0,0,0,100,0,0,0,0,0,0,0,0],#[0,0,0,0,0,100,0,0,0,0,0,0,0],#[0,0,0,0,0,0,100,0,0,0,0,0,0],#[0,0,0,0,0,0,0,100,0,0,0,0,0],#[0,0,0,0,0,0,0,0,100,0,0,0,0],#[0,0,0,0,0,0,0,0,0,100,0,0,0],#[0,0,0,0,0,0,0,0,0,0,100,0,0],#[0,0,0,0,0,0,0,0,0,0,0,100,0],#[0,0,0,0,0,0,0,0,0,0,0,0,100],#[-80,20,20,20,20,20,20,20,20,20,20,20,20],#[20,-80,20,20,20,20,20,20,20,20,20,20,20],#[20,20,-80,20,20,20,20,20,20,20,20,20,20],#[20,20,20,-80,20,20,20,20,20,20,20,20,20],#[20,20,20,20,-80,20,20,20,20,20,20,20,20],#[20,20,20,20,20,-80,20,20,20,20,20,20,20],#[20,20,20,20,20,20,-80,20,20,20,20,20,20],#[20,20,20,20,20,20,20,-80,20,20,20,20,20],#[20,20,20,20,20,20,20,20,-80,20,20,20,20],#[20,20,20,20,20,20,20,20,20,-80,20,20,20],#[20,20,20,20,20,20,20,20,20,20,-80,20,20],#[20,20,20,20,20,20,20,20,20,20,20,-80,20],#[20,20,20,20,20,20,20,20,20,20,20,20,-80],#[-60,-60,-60,-60,-60,-60,40,40,40,40,40,40,40],#[-60,-60,-60,40,-60,40,-60,40,40,40,40,40,40],#[-60,-60,40,-60,40,-60,40,-60,40,40,40,40,40],#[-60,40,-60,-60,40,40,40,40,-60,40,40,40,40],#[-60,40,-60,40,40,40,-60,40,-60,40,40,40,40],#[-60,40,40,-60,40,40,40,-60,-60,40,40,40,40],#[40,-60,40,40,-60,-60,40,40,40,-60,40,40,40],#[40,-60,40,40,-60,40,-60,40,40,-60,40,40,40],#[40,-60,40,40,40,-60,40,-60,40,-60,40,40,40],#[40,40,-60,40,-60,40,-60,40,40,40,-60,40,40],#[40,40,-60,40,40,40,-60,40,-60,40,-60,40,40],#[40,40,40,40,-60,40,-60,40,40,-60,-60,40,40],#[40,40,40,-60,40,-60,40,-60,40,40,40,-60,40],#[40,40,40,-60,40,40,40,-60,-60,40,40,-60,40],#[40,40,40,40,40,-60,40,-60,40,-60,40,-60,40],#[40,40,40,40,40,40,-60,40,-60,40,-60,40,-60],#[40,40,40,40,40,40,-60,40,40,-60,-60,40,-60],#[40,40,40,40,40,40,40,-60,-60,40,40,-60,-60],#[40,40,40,40,40,40,40,-60,40,-60,40,-60,-60],#[40,40,40,40,40,40,40,40,-60,40,-60,-60,-60],#[40,40,40,40,40,40,40,40,40,-60,-60,-60,-60],#[8,8,8,8,8,8,8,-92,-92,8,8,-92,-92],#[0,0,0,0,-100,0,0,0,0,0,0,0,0]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def neg:Vec 13:=fun _ => -1
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def wt:Witness:=(12,[(26,1),(42,1),(47,1)])
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem impossible (w:Wt 13)(nn:∀i,0≤ w i)(positive:0< totalW w)(ctx:Context base [] w):False:=by
 have s:=single (path base []) w nn (liftKnown base [] w ctx) neg wt (by decide +kernel)
 have eq:lval neg w= -totalW w:=by simp [lval,neg,totalW,Finset.sum_neg_distrib]
 rw[eq]at s;linarith
end ErdosH9ZeroNeighbour04
end

/- Module ErdosH9CertifiedRows04 -/
section
namespace ErdosH9CertifiedRows04
open ErdosH9SemanticRows25 ErdosH9Branch25 H14Moment
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def es:Array E:=#[.pos 1,.pos 2,.pos 4,.pos 8,.pos 16,.pos 32,.pos 64,.pos 128,.pos 256,.pos 512,.pos 1024,.pos 2048,.pos 4096,.single 1,.single 2,.single 4,.single 8,.single 16,.single 32,.single 64,.single 128,.single 256,.single 512,.single 1024,.single 2048,.single 4096,.indep 63,.indep 87,.indep 171,.indep 269,.indep 325,.indep 393,.indep 562,.indep 594,.indep 674,.indep 1108,.indep 1348,.indep 1616,.indep 2216,.indep 2440,.indep 2720,.indep 5440,.indep 5696,.indep 6528,.indep 6784,.indep 7424,.indep 7680,.low 16 6528,.neg 16]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem agrees:Agree 4 ErdosH9ZeroNeighbour04.base es:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sufficient (w:Wt 13)(h:Facts 4 w):Context ErdosH9ZeroNeighbour04.base [] w:=context _ _ _ agrees w h
end ErdosH9CertifiedRows04
end

/- Module ErdosH9ZeroNeighbour05 -/
section
namespace ErdosH9ZeroNeighbour05
open H14Moment ErdosH9LinearReplay25 ErdosH9Branch25 ErdosH9TypedCore25
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def base:Inputs:=#[#[100,0,0,0,0,0,0,0,0,0,0,0,0],#[0,100,0,0,0,0,0,0,0,0,0,0,0],#[0,0,100,0,0,0,0,0,0,0,0,0,0],#[0,0,0,100,0,0,0,0,0,0,0,0,0],#[0,0,0,0,100,0,0,0,0,0,0,0,0],#[0,0,0,0,0,100,0,0,0,0,0,0,0],#[0,0,0,0,0,0,100,0,0,0,0,0,0],#[0,0,0,0,0,0,0,100,0,0,0,0,0],#[0,0,0,0,0,0,0,0,100,0,0,0,0],#[0,0,0,0,0,0,0,0,0,100,0,0,0],#[0,0,0,0,0,0,0,0,0,0,100,0,0],#[0,0,0,0,0,0,0,0,0,0,0,100,0],#[0,0,0,0,0,0,0,0,0,0,0,0,100],#[-80,20,20,20,20,20,20,20,20,20,20,20,20],#[20,-80,20,20,20,20,20,20,20,20,20,20,20],#[20,20,-80,20,20,20,20,20,20,20,20,20,20],#[20,20,20,-80,20,20,20,20,20,20,20,20,20],#[20,20,20,20,-80,20,20,20,20,20,20,20,20],#[20,20,20,20,20,-80,20,20,20,20,20,20,20],#[20,20,20,20,20,20,-80,20,20,20,20,20,20],#[20,20,20,20,20,20,20,-80,20,20,20,20,20],#[20,20,20,20,20,20,20,20,-80,20,20,20,20],#[20,20,20,20,20,20,20,20,20,-80,20,20,20],#[20,20,20,20,20,20,20,20,20,20,-80,20,20],#[20,20,20,20,20,20,20,20,20,20,20,-80,20],#[20,20,20,20,20,20,20,20,20,20,20,20,-80],#[-60,-60,-60,-60,-60,-60,40,40,40,40,40,40,40],#[-60,-60,-60,40,-60,40,-60,40,40,40,40,40,40],#[-60,-60,40,-60,40,-60,40,-60,40,40,40,40,40],#[-60,40,-60,-60,40,40,40,40,-60,40,40,40,40],#[-60,40,-60,40,40,40,-60,40,-60,40,40,40,40],#[-60,40,40,-60,40,40,40,-60,-60,40,40,40,40],#[40,-60,40,40,-60,-60,40,40,40,-60,40,40,40],#[40,-60,40,40,-60,40,-60,40,40,-60,40,40,40],#[40,-60,40,40,40,-60,40,-60,40,-60,40,40,40],#[40,40,-60,40,-60,40,-60,40,40,40,-60,40,40],#[40,40,-60,40,40,40,-60,40,-60,40,-60,40,40],#[40,40,40,40,-60,40,-60,40,40,-60,-60,40,40],#[40,40,40,-60,40,-60,40,-60,40,40,40,-60,40],#[40,40,40,-60,40,40,40,-60,-60,40,40,-60,40],#[40,40,40,40,40,-60,40,-60,40,-60,40,-60,40],#[40,40,40,40,40,40,-60,40,-60,40,-60,40,-60],#[40,40,40,40,40,40,-60,40,40,-60,-60,40,-60],#[40,40,40,40,40,40,40,-60,-60,40,40,-60,-60],#[40,40,40,40,40,40,40,-60,40,-60,40,-60,-60],#[40,40,40,40,40,40,40,40,-60,40,-60,-60,-60],#[40,40,40,40,40,40,40,40,40,-60,-60,-60,-60],#[8,8,8,8,8,8,-92,8,-92,8,-92,8,-92],#[0,0,0,0,0,-100,0,0,0,0,0,0,0]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def neg:Vec 13:=fun _ => -1
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def wt:Witness:=(12,[(26,1),(44,1),(47,1)])
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem impossible (w:Wt 13)(nn:∀i,0≤ w i)(positive:0< totalW w)(ctx:Context base [] w):False:=by
 have s:=single (path base []) w nn (liftKnown base [] w ctx) neg wt (by decide +kernel)
 have eq:lval neg w= -totalW w:=by simp [lval,neg,totalW,Finset.sum_neg_distrib]
 rw[eq]at s;linarith
end ErdosH9ZeroNeighbour05
end

/- Module ErdosH9CertifiedRows05 -/
section
namespace ErdosH9CertifiedRows05
open ErdosH9SemanticRows25 ErdosH9Branch25 H14Moment
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def es:Array E:=#[.pos 1,.pos 2,.pos 4,.pos 8,.pos 16,.pos 32,.pos 64,.pos 128,.pos 256,.pos 512,.pos 1024,.pos 2048,.pos 4096,.single 1,.single 2,.single 4,.single 8,.single 16,.single 32,.single 64,.single 128,.single 256,.single 512,.single 1024,.single 2048,.single 4096,.indep 63,.indep 87,.indep 171,.indep 269,.indep 325,.indep 393,.indep 562,.indep 594,.indep 674,.indep 1108,.indep 1348,.indep 1616,.indep 2216,.indep 2440,.indep 2720,.indep 5440,.indep 5696,.indep 6528,.indep 6784,.indep 7424,.indep 7680,.low 32 5440,.neg 32]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem agrees:Agree 5 ErdosH9ZeroNeighbour05.base es:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sufficient (w:Wt 13)(h:Facts 5 w):Context ErdosH9ZeroNeighbour05.base [] w:=context _ _ _ agrees w h
end ErdosH9CertifiedRows05
end

/- Module ErdosH9ZeroNeighbour12 -/
section
namespace ErdosH9ZeroNeighbour12
open H14Moment ErdosH9LinearReplay25 ErdosH9Branch25 ErdosH9TypedCore25
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def base:Inputs:=#[#[100,0,0,0,0,0,0,0,0,0,0,0,0],#[0,100,0,0,0,0,0,0,0,0,0,0,0],#[0,0,100,0,0,0,0,0,0,0,0,0,0],#[0,0,0,100,0,0,0,0,0,0,0,0,0],#[0,0,0,0,100,0,0,0,0,0,0,0,0],#[0,0,0,0,0,100,0,0,0,0,0,0,0],#[0,0,0,0,0,0,100,0,0,0,0,0,0],#[0,0,0,0,0,0,0,100,0,0,0,0,0],#[0,0,0,0,0,0,0,0,100,0,0,0,0],#[0,0,0,0,0,0,0,0,0,100,0,0,0],#[0,0,0,0,0,0,0,0,0,0,100,0,0],#[0,0,0,0,0,0,0,0,0,0,0,100,0],#[0,0,0,0,0,0,0,0,0,0,0,0,100],#[-80,20,20,20,20,20,20,20,20,20,20,20,20],#[20,-80,20,20,20,20,20,20,20,20,20,20,20],#[20,20,-80,20,20,20,20,20,20,20,20,20,20],#[20,20,20,-80,20,20,20,20,20,20,20,20,20],#[20,20,20,20,-80,20,20,20,20,20,20,20,20],#[20,20,20,20,20,-80,20,20,20,20,20,20,20],#[20,20,20,20,20,20,-80,20,20,20,20,20,20],#[20,20,20,20,20,20,20,-80,20,20,20,20,20],#[20,20,20,20,20,20,20,20,-80,20,20,20,20],#[20,20,20,20,20,20,20,20,20,-80,20,20,20],#[20,20,20,20,20,20,20,20,20,20,-80,20,20],#[20,20,20,20,20,20,20,20,20,20,20,-80,20],#[20,20,20,20,20,20,20,20,20,20,20,20,-80],#[-60,-60,-60,-60,-60,-60,40,40,40,40,40,40,40],#[-60,-60,-60,40,-60,40,-60,40,40,40,40,40,40],#[-60,-60,40,-60,40,-60,40,-60,40,40,40,40,40],#[-60,40,-60,-60,40,40,40,40,-60,40,40,40,40],#[-60,40,-60,40,40,40,-60,40,-60,40,40,40,40],#[-60,40,40,-60,40,40,40,-60,-60,40,40,40,40],#[40,-60,40,40,-60,-60,40,40,40,-60,40,40,40],#[40,-60,40,40,-60,40,-60,40,40,-60,40,40,40],#[40,-60,40,40,40,-60,40,-60,40,-60,40,40,40],#[40,40,-60,40,-60,40,-60,40,40,40,-60,40,40],#[40,40,-60,40,40,40,-60,40,-60,40,-60,40,40],#[40,40,40,40,-60,40,-60,40,40,-60,-60,40,40],#[40,40,40,-60,40,-60,40,-60,40,40,40,-60,40],#[40,40,40,-60,40,40,40,-60,-60,40,40,-60,40],#[40,40,40,40,40,-60,40,-60,40,-60,40,-60,40],#[40,40,40,40,40,40,-60,40,-60,40,-60,40,-60],#[40,40,40,40,40,40,-60,40,40,-60,-60,40,-60],#[40,40,40,40,40,40,40,-60,-60,40,40,-60,-60],#[40,40,40,40,40,40,40,-60,40,-60,40,-60,-60],#[40,40,40,40,40,40,40,40,-60,40,-60,-60,-60],#[40,40,40,40,40,40,40,40,40,-60,-60,-60,-60],#[-92,-92,-92,-92,-92,-92,8,8,8,8,8,8,8],#[0,0,0,0,0,0,0,0,0,0,0,0,-100]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def neg:Vec 13:=fun _ => -1
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def wt:Witness:=(12,[(36,1),(44,1),(47,1)])
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem impossible (w:Wt 13)(nn:∀i,0≤ w i)(positive:0< totalW w)(ctx:Context base [] w):False:=by
 have s:=single (path base []) w nn (liftKnown base [] w ctx) neg wt (by decide +kernel)
 have eq:lval neg w= -totalW w:=by simp [lval,neg,totalW,Finset.sum_neg_distrib]
 rw[eq]at s;linarith
end ErdosH9ZeroNeighbour12
end

/- Module ErdosH9CertifiedRows12 -/
section
namespace ErdosH9CertifiedRows12
open ErdosH9SemanticRows25 ErdosH9Branch25 H14Moment
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def es:Array E:=#[.pos 1,.pos 2,.pos 4,.pos 8,.pos 16,.pos 32,.pos 64,.pos 128,.pos 256,.pos 512,.pos 1024,.pos 2048,.pos 4096,.single 1,.single 2,.single 4,.single 8,.single 16,.single 32,.single 64,.single 128,.single 256,.single 512,.single 1024,.single 2048,.single 4096,.indep 63,.indep 87,.indep 171,.indep 269,.indep 325,.indep 393,.indep 562,.indep 594,.indep 674,.indep 1108,.indep 1348,.indep 1616,.indep 2216,.indep 2440,.indep 2720,.indep 5440,.indep 5696,.indep 6528,.indep 6784,.indep 7424,.indep 7680,.low 4096 63,.neg 4096]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem agrees:Agree 12 ErdosH9ZeroNeighbour12.base es:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sufficient (w:Wt 13)(h:Facts 12 w):Context ErdosH9ZeroNeighbour12.base [] w:=context _ _ _ agrees w h
end ErdosH9CertifiedRows12
end

/- Module H14Pent0 -/
section

/- Quantitative edit stability at the pentagon. Independent certificate by damred; the local clique-free incidence and the cyclic exact inequalities hold for every finite weighted graph. The exact rounding is a real specialization of @bigdegenenergy’s merged #260573 R1.H2.R2.H2.R2 proof. Related earlier edit-stability theorems: Norin and Yepremyan, arXiv:1311.5818; Ivan Reznikov, Hexagon 2612.03191v1 §8. The sharp extremal constant is for the sparse half: no claim that the edit radius is optimal or that the unrestricted problem is solved. -/

namespace PentagonRoles
open Finset
noncomputable section
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev R:=Fin 5
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev P:=Fin 10
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Wt:=R→ℝ
/- `u i` is the share of the pivot in role i used when the full pair is i+1. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def occ (u:Wt) : P→ Wt := ![![1,0,1,1 - (u 3),0],![1,0,1,0,(u 4)],![0,1,0,1,1 - (u 4)],![(u 0),1,0,1,0],![1 - (u 0),0,1,0,1],![0,(u 1),1,0,1],![1,1 - (u 1),0,1,0],![1,0,(u 2),1,0],![0,1,1 - (u 2),0,1],![0,1,0,(u 3),1]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def tenQ (u:Wt) : R→ Wt := ![![2*(u 0)^2 - 2*(u 0) + 5,(u 0) - (u 1) + 1,-(u 0) + (u 2) + 3,(u 0) - (u 3) + 3,-(u 0) + (u 4) + 1],![(u 0) - (u 1) + 1,2*(u 1)^2 - 2*(u 1) + 5,(u 1) - (u 2) + 1,-(u 1) + (u 3) + 3,(u 1) - (u 4) + 3],![-(u 0) + (u 2) + 3,(u 1) - (u 2) + 1,2*(u 2)^2 - 2*(u 2) + 5,(u 2) - (u 3) + 1,-(u 2) + (u 4) + 3],![(u 0) - (u 3) + 3,-(u 1) + (u 3) + 3,(u 2) - (u 3) + 1,2*(u 3)^2 - 2*(u 3) + 5,(u 3) - (u 4) + 1],![-(u 0) + (u 4) + 1,(u 1) - (u 4) + 3,-(u 2) + (u 4) + 3,(u 3) - (u 4) + 1,2*(u 4)^2 - 2*(u 4) + 5]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def full (x:Wt) : Wt := ![((x 1) + (x 2))/2,((x 2) + (x 3))/2,((x 3) + (x 4))/2,((x 0) + (x 4))/2,((x 0) + (x 1))/2]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def fractions (x:Wt) : Wt := ![(x 1)/((x 1) + (x 2)),(x 2)/((x 2) + (x 3)),(x 3)/((x 3) + (x 4)),(x 4)/((x 0) + (x 4)),(x 0)/((x 0) + (x 1))]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def gap (x:Wt) : ℝ := ((∑i,x i^2)-1/5)/10
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def model (i j:R) : Bool := decide (i+1=j ∨ j+1=i)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem frac_box (x:Wt) (hx:∀i,0< x i) (i:R) : 0≤ fractions x i ∧ fractions x i≤1 := by
 fin_cases i
 · change 0≤ x 1/(x 1+x 2) ∧ x 1/(x 1+x 2)≤1
   have A:=hx 1;have B:=hx 2;exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
 · change 0≤ x 2/(x 2+x 3) ∧ x 2/(x 2+x 3)≤1
   have A:=hx 2;have B:=hx 3;exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
 · change 0≤ x 3/(x 3+x 4) ∧ x 3/(x 3+x 4)≤1
   have A:=hx 3;have B:=hx 4;exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
 · change 0≤ x 4/(x 0+x 4) ∧ x 4/(x 0+x 4)≤1
   have A:=hx 4;have B:=hx 0;exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
 · change 0≤ x 0/(x 0+x 1) ∧ x 0/(x 0+x 1)≤1
   have A:=hx 0;have B:=hx 1;exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem occ_box (u:Wt) (hu:∀ j,0≤ u j ∧ u j≤1) (k:P) (i:R) : 0≤ occ u k i ∧ occ u k i≤1 := by
 fin_cases k <;> fin_cases i
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤1 - (u 3) ∧ 1 - (u 3)≤1
   exact ⟨sub_nonneg.mpr (hu 3).2,sub_le_self _ (hu 3).1⟩
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤(u 4) ∧ (u 4)≤1
   exact hu 4
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤1 - (u 4) ∧ 1 - (u 4)≤1
   exact ⟨sub_nonneg.mpr (hu 4).2,sub_le_self _ (hu 4).1⟩
 · change 0≤(u 0) ∧ (u 0)≤1
   exact hu 0
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 - (u 0) ∧ 1 - (u 0)≤1
   exact ⟨sub_nonneg.mpr (hu 0).2,sub_le_self _ (hu 0).1⟩
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤(u 1) ∧ (u 1)≤1
   exact hu 1
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤1 - (u 1) ∧ 1 - (u 1)≤1
   exact ⟨sub_nonneg.mpr (hu 1).2,sub_le_self _ (hu 1).1⟩
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤(u 2) ∧ (u 2)≤1
   exact hu 2
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤1 - (u 2) ∧ 1 - (u 2)≤1
   exact ⟨sub_nonneg.mpr (hu 2).2,sub_le_self _ (hu 2).1⟩
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤(u 3) ∧ (u 3)≤1
   exact hu 3
 · change 0≤1 ∧ 1≤1
   norm_num
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem moment (u:Wt) (i j:R) : (∑k:P,occ u k i*occ u k j)=tenQ u i j := by
 fin_cases i <;> fin_cases j
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1)*(1)+((1)*(1)+((0)*(0)+(((u 0))*((u 0))+((1 - (u 0))*(1 - (u 0))+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+((0)*(0)+0))))))))))=2*(u 0)^2 - 2*(u 0) + 5
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1)*(0)+((1)*(0)+((0)*(1)+(((u 0))*(1)+((1 - (u 0))*(0)+((0)*((u 1))+((1)*(1 - (u 1))+((1)*(0)+((0)*(1)+((0)*(1)+0))))))))))=(u 0) - (u 1) + 1
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1)*(1)+((1)*(1)+((0)*(0)+(((u 0))*(0)+((1 - (u 0))*(1)+((0)*(1)+((1)*(0)+((1)*((u 2))+((0)*(1 - (u 2))+((0)*(0)+0))))))))))=-(u 0) + (u 2) + 3
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1)*(1 - (u 3))+((1)*(0)+((0)*(1)+(((u 0))*(1)+((1 - (u 0))*(0)+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+((0)*((u 3))+0))))))))))=(u 0) - (u 3) + 3
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1)*(0)+((1)*((u 4))+((0)*(1 - (u 4))+(((u 0))*(0)+((1 - (u 0))*(1)+((0)*(1)+((1)*(0)+((1)*(0)+((0)*(1)+((0)*(1)+0))))))))))=-(u 0) + (u 4) + 1
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((0)*(1)+((0)*(1)+((1)*(0)+((1)*((u 0))+((0)*(1 - (u 0))+(((u 1))*(0)+((1 - (u 1))*(1)+((0)*(1)+((1)*(0)+((1)*(0)+0))))))))))=(u 0) - (u 1) + 1
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((0)*(0)+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+(((u 1))*((u 1))+((1 - (u 1))*(1 - (u 1))+((0)*(0)+((1)*(1)+((1)*(1)+0))))))))))=2*(u 1)^2 - 2*(u 1) + 5
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((0)*(1)+((0)*(1)+((1)*(0)+((1)*(0)+((0)*(1)+(((u 1))*(1)+((1 - (u 1))*(0)+((0)*((u 2))+((1)*(1 - (u 2))+((1)*(0)+0))))))))))=(u 1) - (u 2) + 1
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((0)*(1 - (u 3))+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+(((u 1))*(0)+((1 - (u 1))*(1)+((0)*(1)+((1)*(0)+((1)*((u 3))+0))))))))))=-(u 1) + (u 3) + 3
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((0)*(0)+((0)*((u 4))+((1)*(1 - (u 4))+((1)*(0)+((0)*(1)+(((u 1))*(1)+((1 - (u 1))*(0)+((0)*(0)+((1)*(1)+((1)*(1)+0))))))))))=(u 1) - (u 4) + 3
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1)*(1)+((1)*(1)+((0)*(0)+((0)*((u 0))+((1)*(1 - (u 0))+((1)*(0)+((0)*(1)+(((u 2))*(1)+((1 - (u 2))*(0)+((0)*(0)+0))))))))))=-(u 0) + (u 2) + 3
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1)*(0)+((1)*(0)+((0)*(1)+((0)*(1)+((1)*(0)+((1)*((u 1))+((0)*(1 - (u 1))+(((u 2))*(0)+((1 - (u 2))*(1)+((0)*(1)+0))))))))))=(u 1) - (u 2) + 1
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1)*(1)+((1)*(1)+((0)*(0)+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+(((u 2))*((u 2))+((1 - (u 2))*(1 - (u 2))+((0)*(0)+0))))))))))=2*(u 2)^2 - 2*(u 2) + 5
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1)*(1 - (u 3))+((1)*(0)+((0)*(1)+((0)*(1)+((1)*(0)+((1)*(0)+((0)*(1)+(((u 2))*(1)+((1 - (u 2))*(0)+((0)*((u 3))+0))))))))))=(u 2) - (u 3) + 1
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1)*(0)+((1)*((u 4))+((0)*(1 - (u 4))+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+(((u 2))*(0)+((1 - (u 2))*(1)+((0)*(1)+0))))))))))=-(u 2) + (u 4) + 3
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1 - (u 3))*(1)+((0)*(1)+((1)*(0)+((1)*((u 0))+((0)*(1 - (u 0))+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+(((u 3))*(0)+0))))))))))=(u 0) - (u 3) + 3
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1 - (u 3))*(0)+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+((0)*((u 1))+((1)*(1 - (u 1))+((1)*(0)+((0)*(1)+(((u 3))*(1)+0))))))))))=-(u 1) + (u 3) + 3
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1 - (u 3))*(1)+((0)*(1)+((1)*(0)+((1)*(0)+((0)*(1)+((0)*(1)+((1)*(0)+((1)*((u 2))+((0)*(1 - (u 2))+(((u 3))*(0)+0))))))))))=(u 2) - (u 3) + 1
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1 - (u 3))*(1 - (u 3))+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+(((u 3))*((u 3))+0))))))))))=2*(u 3)^2 - 2*(u 3) + 5
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1 - (u 3))*(0)+((0)*((u 4))+((1)*(1 - (u 4))+((1)*(0)+((0)*(1)+((0)*(1)+((1)*(0)+((1)*(0)+((0)*(1)+(((u 3))*(1)+0))))))))))=(u 3) - (u 4) + 1
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((0)*(1)+(((u 4))*(1)+((1 - (u 4))*(0)+((0)*((u 0))+((1)*(1 - (u 0))+((1)*(0)+((0)*(1)+((0)*(1)+((1)*(0)+((1)*(0)+0))))))))))=-(u 0) + (u 4) + 1
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((0)*(0)+(((u 4))*(0)+((1 - (u 4))*(1)+((0)*(1)+((1)*(0)+((1)*((u 1))+((0)*(1 - (u 1))+((0)*(0)+((1)*(1)+((1)*(1)+0))))))))))=(u 1) - (u 4) + 3
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((0)*(1)+(((u 4))*(1)+((1 - (u 4))*(0)+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+((0)*((u 2))+((1)*(1 - (u 2))+((1)*(0)+0))))))))))=-(u 2) + (u 4) + 3
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((0)*(1 - (u 3))+(((u 4))*(0)+((1 - (u 4))*(1)+((0)*(1)+((1)*(0)+((1)*(0)+((0)*(1)+((0)*(1)+((1)*(0)+((1)*((u 3))+0))))))))))=(u 3) - (u 4) + 1
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((0)*(0)+(((u 4))*((u 4))+((1 - (u 4))*(1 - (u 4))+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+((0)*(0)+((1)*(1)+((1)*(1)+0))))))))))=2*(u 4)^2 - 2*(u 4) + 5
   ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem mass (x:Wt) (hx:∀i,0< x i) (hT:∑i,x i=1) (k:P) : ∑i,full x i*occ (fractions x) k i=1/2 := by
 have T : x 0+(x 1+(x 2+(x 3+(x 4+0))))=1 := by rw[Fin.sum_univ_five] at hT;linarith only[hT]
 fin_cases k
 · have e:0< (x 0) + (x 4) := by exact add_pos (hx _) (hx _)
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change (((x 1) + (x 2))/2)*(1)+((((x 2) + (x 3))/2)*(0)+((((x 3) + (x 4))/2)*(1)+((((x 0) + (x 4))/2)*(1 - ((x 4)/((x 0) + (x 4))))+((((x 0) + (x 1))/2)*(0)+(0)))))=1/2
   have ee:=congrArg (fun q:ℝ=> q*((x 0) + (x 4))) T
   field_simp [e.ne']; nlinarith only[T,ee]
 · have e:0< (x 0) + (x 1) := by exact add_pos (hx _) (hx _)
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change (((x 1) + (x 2))/2)*(1)+((((x 2) + (x 3))/2)*(0)+((((x 3) + (x 4))/2)*(1)+((((x 0) + (x 4))/2)*(0)+((((x 0) + (x 1))/2)*(((x 0)/((x 0) + (x 1))))+(0)))))=1/2
   have ee:=congrArg (fun q:ℝ=> q*((x 0) + (x 1))) T
   field_simp [e.ne']; nlinarith only[T,ee]
 · have e:0< (x 0) + (x 1) := by exact add_pos (hx _) (hx _)
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change (((x 1) + (x 2))/2)*(0)+((((x 2) + (x 3))/2)*(1)+((((x 3) + (x 4))/2)*(0)+((((x 0) + (x 4))/2)*(1)+((((x 0) + (x 1))/2)*(1 - ((x 0)/((x 0) + (x 1))))+(0)))))=1/2
   have ee:=congrArg (fun q:ℝ=> q*((x 0) + (x 1))) T
   field_simp [e.ne']; nlinarith only[T,ee]
 · have e:0< (x 1) + (x 2) := by exact add_pos (hx _) (hx _)
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change (((x 1) + (x 2))/2)*(((x 1)/((x 1) + (x 2))))+((((x 2) + (x 3))/2)*(1)+((((x 3) + (x 4))/2)*(0)+((((x 0) + (x 4))/2)*(1)+((((x 0) + (x 1))/2)*(0)+(0)))))=1/2
   have ee:=congrArg (fun q:ℝ=> q*((x 1) + (x 2))) T
   field_simp [e.ne']; nlinarith only[T,ee]
 · have e:0< (x 1) + (x 2) := by exact add_pos (hx _) (hx _)
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change (((x 1) + (x 2))/2)*(1 - ((x 1)/((x 1) + (x 2))))+((((x 2) + (x 3))/2)*(0)+((((x 3) + (x 4))/2)*(1)+((((x 0) + (x 4))/2)*(0)+((((x 0) + (x 1))/2)*(1)+(0)))))=1/2
   have ee:=congrArg (fun q:ℝ=> q*((x 1) + (x 2))) T
   field_simp [e.ne']; nlinarith only[T,ee]
 · have e:0< (x 2) + (x 3) := by exact add_pos (hx _) (hx _)
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change (((x 1) + (x 2))/2)*(0)+((((x 2) + (x 3))/2)*(((x 2)/((x 2) + (x 3))))+((((x 3) + (x 4))/2)*(1)+((((x 0) + (x 4))/2)*(0)+((((x 0) + (x 1))/2)*(1)+(0)))))=1/2
   have ee:=congrArg (fun q:ℝ=> q*((x 2) + (x 3))) T
   field_simp [e.ne']; nlinarith only[T,ee]
 · have e:0< (x 2) + (x 3) := by exact add_pos (hx _) (hx _)
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change (((x 1) + (x 2))/2)*(1)+((((x 2) + (x 3))/2)*(1 - ((x 2)/((x 2) + (x 3))))+((((x 3) + (x 4))/2)*(0)+((((x 0) + (x 4))/2)*(1)+((((x 0) + (x 1))/2)*(0)+(0)))))=1/2
   have ee:=congrArg (fun q:ℝ=> q*((x 2) + (x 3))) T
   field_simp [e.ne']; nlinarith only[T,ee]
 · have e:0< (x 3) + (x 4) := by exact add_pos (hx _) (hx _)
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change (((x 1) + (x 2))/2)*(1)+((((x 2) + (x 3))/2)*(0)+((((x 3) + (x 4))/2)*(((x 3)/((x 3) + (x 4))))+((((x 0) + (x 4))/2)*(1)+((((x 0) + (x 1))/2)*(0)+(0)))))=1/2
   have ee:=congrArg (fun q:ℝ=> q*((x 3) + (x 4))) T
   field_simp [e.ne']; nlinarith only[T,ee]
 · have e:0< (x 3) + (x 4) := by exact add_pos (hx _) (hx _)
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change (((x 1) + (x 2))/2)*(0)+((((x 2) + (x 3))/2)*(1)+((((x 3) + (x 4))/2)*(1 - ((x 3)/((x 3) + (x 4))))+((((x 0) + (x 4))/2)*(0)+((((x 0) + (x 1))/2)*(1)+(0)))))=1/2
   have ee:=congrArg (fun q:ℝ=> q*((x 3) + (x 4))) T
   field_simp [e.ne']; nlinarith only[T,ee]
 · have e:0< (x 0) + (x 4) := by exact add_pos (hx _) (hx _)
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change (((x 1) + (x 2))/2)*(0)+((((x 2) + (x 3))/2)*(1)+((((x 3) + (x 4))/2)*(0)+((((x 0) + (x 4))/2)*(((x 4)/((x 0) + (x 4))))+((((x 0) + (x 1))/2)*(1)+(0)))))=1/2
   have ee:=congrArg (fun q:ℝ=> q*((x 0) + (x 4))) T
   field_simp [e.ne']; nlinarith only[T,ee]
end
end PentagonRoles
end

/- Module H14Pent1 -/
section

/- Exact quartic minima underlying the maximum discordant-degree stability
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma for arbitrary five-role triangle-free graphs. All coefficients are rational;
`ring` verifies each identity and every term on its right is nonnegative. -/
namespace PentagonQuartic
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem equal_role (a b c d e : ℝ) (ha:0≤ a) (hb:0≤ b) (hc:0≤ c) (hd:0≤ d) (he:0≤ e) : 0≤(510*(a^2+b^2+c^2+d^2+e^2)-102*(a+b+c+d+e)^2)*(b+c)^2+255*(d+a)*(a+b+c+d+e)*(b+c)^2+255*((c+d)*b+(a+b)*c)*(a+b+c+d+e)*(b+c)-20*(a+b+c+d+e)^2*(4*(b+c)^2+b^2+c^2) := by
 let S : ℝ := 765*(a*a*b*b) +
  2805*(a*a*b*c) +
  1550*(a*a*c*c) +
  1042*(a*b*b*c) +
  298*(a*b*b*d) +
  1306*(a*b*c*c) +
  1604*(a*b*c*d) +
  40*(a*c*c*c) +
  894*(a*c*c*d) +
  212*(a*c*c*e) +
  126*(b*b*b*b) +
  389*(b*b*b*c) +
  212*(b*b*b*d) +
  348*(b*b*c*c) +
  1306*(b*b*c*d) +
  1424*(b*b*d*d) +
  636*(b*b*d*e) +
  346*(b*c*c*c) +
  624*(b*c*c*d) +
  350*(b*c*c*e) +
  2842*(b*c*d*d) +
  74*(b*c*d*e) +
  1031*(b*c*e*e) +
  891*(c*c*d*d) +
  212*(b*b*((1)*a+(1)*d+(-1)*e)^2) +
  63*(b*b*((1)*a+(-1)*b+(1)*e)^2) +
  86*(b*b*((1)*a+(-1)*b+(-1)*c)^2) +
  341*(b*b*((1)*b+(1)*c+(-1)*e)^2) +
  37*(b*c*((1)*a+(-1)*b+(1)*e)^2) +
  244*(b*c*((1)*b+(1)*c+(-1)*e)^2) +
  86*(c*c*((1)*a+(1)*c+(-1)*d)^2) +
  467*(c*c*((1)*b+(1)*c+(-1)*e)^2) +
  86*(c*c*((1)*b+(1)*d+(-1)*e)^2) +
  63*(c*c*((1)*c+(-1)*d+(1)*e)^2)
 have pos : 0≤ S := by dsimp[S];positivity
 have eq : 2*((510*(a^2+b^2+c^2+d^2+e^2)-102*(a+b+c+d+e)^2)*(b+c)^2+255*(d+a)*(a+b+c+d+e)*(b+c)^2+255*((c+d)*b+(a+b)*c)*(a+b+c+d+e)*(b+c)-20*(a+b+c+d+e)^2*(4*(b+c)^2+b^2+c^2))=S := by dsimp[S];ring
 linarith only [pos,eq]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem equal_role_rate (a b c d e : ℝ) (ha:0≤ a) (hb:0≤ b) (hc:0≤ c) (hd:0≤ d) (he:0≤ e) (tot:(a+b+c+d+e)=1) (hA:0<(b+c)) : 2/51*((4+(b/(b+c))^2+(c/(b+c))^2)/10)≤((a^2+b^2+c^2+d^2+e^2)-1/5)/10+(d+a+((c+d)*b+(a+b)*c)/(b+c))/20 := by
 have raw:=equal_role a b c d e ha hb hc hd he
 rw [tot] at raw
 have iden : 5100*(b+c)^2*((((a^2+b^2+c^2+d^2+e^2)-1/5)/10+(d+a+((c+d)*b+(a+b)*c)/(b+c))/20)-2/51*((4+(b/(b+c))^2+(c/(b+c))^2)/10))=(510*(a^2+b^2+c^2+d^2+e^2)-102*1^2)*(b+c)^2+255*(d+a)*1*(b+c)^2+255*((c+d)*b+(a+b)*c)*1*(b+c)-20*1^2*(4*(b+c)^2+b^2+c^2) := by
  field_simp [ne_of_gt hA];ring
 by_contra! h
 have hneg:=mul_neg_of_pos_of_neg (show 0<5100*(b+c)^2 by positivity) (sub_neg.mpr h)
 linarith only [raw,iden,hneg]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem nonadjacent (a b c d e : ℝ) (ha:0≤ a) (hb:0≤ b) (hc:0≤ c) (hd:0≤ d) (he:0≤ e) : 0≤(510*(a^2+b^2+c^2+d^2+e^2)-102*(a+b+c+d+e)^2)*(b+c)*(d+e)+255*d*(a+b+c+d+e)*(b+c)*(d+e)+255*(c+d)*b*(a+b+c+d+e)*(d+e)-20*(a+b+c+d+e)^2*(2*(b+c)*(d+e)+d*(b+c)+c*(d+e)) := by
 let S : ℝ := 8540014138488*(a*b*d*d) +
  1637774162292*(b*b*b*d) +
  8540014138488*(b*b*d*d) +
  15243466096656*(b*c*d*d) +
  39394258767864*(b*d*d*d) +
  44131224733620*(b*d*d*e) +
  1342008800430*(b*d*((1)*a+(1)*b+(-1)*e)^2) +
  5855996537628*(b*d*((1)*a+(-1)*c+(1)*e)^2) +
  8031771767766*(b*d*((1)*a+(-1)*b+(-1)*e)^2) +
  748313862960*(b*d*((1)*a+(-1)*b+(-1)*c)^2) +
  1285473591672*(b*d*((1)*b+(1)*c+(-1)*e)^2) +
  2932748783664*(b*d*((1)*b+(-1)*e)^2) +
  7927997856867*(b*e*((1)*a+(-1)*e)^2) +
  4106838182130*(b*e*((1)*a+(-1)*c)^2) +
  1267995359676*(b*e*((1)*a+(-1)*b+(1)*d)^2) +
  2185338543540*(b*e*((1)*a+(-1)*b+(-1)*c)^2) +
  3453333903216*(b*e*((1)*b+(-1)*d+(-1)*e)^2) +
  4106838182130*(b*e*((1)*c+(-1)*e)^2) +
  990800227102*(c*d*((1)*a+(-1)*e)^2) +
  5448617801144*(c*d*((1)*a+(-1)*d+(-1)*e)^2) +
  4135941283376*(c*d*((1)*a+(-1)*c+(1)*d)^2) +
  919820082319*(c*d*((1)*a+(-1)*c)^2) +
  3336082400394*(c*d*((1)*a+(-1)*b+(-1)*c)^2) +
  1346918962548*(c*d*((1)*b+(1)*c+(-1)*e)^2) +
  3141163845366*(c*d*((1)*b+(-1)*c+(1)*e)^2) +
  1278766856360*(c*d*((1)*c+(1)*d+(-1)*e)^2) +
  865630602628*(c*d*((1)*c+(-1)*e)^2) +
  8746673232606*(c*e*((1)*a+(-1)*e)^2) +
  4687631326572*(c*e*((1)*a+(-1)*c)^2) +
  2191269235020*(c*e*((1)*b+(1)*c+(-1)*e)^2) +
  1404866184372*(c*e*((1)*b+(-1)*d)^2) +
  156646398888*(c*e*((1)*a+(1)*c+(-8)*d+(1)*e)^2) +
  10931968416*(b*e*((4)*a+(-25)*b+(4)*c+(4)*e)^2) +
  193062238656*(c*d*((1)*a+(-8)*d+(2)*e)^2) +
  1273739501916*(c*e*((1)*b+(-1)*c+(2)*d)^2) +
  206853449796*(c*e*((2)*b+(3)*c+(1)*d+(-4)*e)^2) +
  49331624883*(b*e*((5)*a+(-8)*b+(-6)*c+(5)*e)^2) +
  35485845633*(c*d*((1)*a+(1)*c+(10)*d+(-4)*e)^2) +
  103532630103*(c*e*((3)*a+(-4)*b+(-8)*d+(-1)*e)^2) +
  340881631764*(c*e*((2)*a+(1)*b+(-4)*c+(2)*e)^2) +
  35301735*(c*e*((51)*a+(30)*b+(-100)*c+(-4)*d+(55)*e)^2)
 have pos : 0≤ S := by dsimp[S];positivity
 have eq : 45914054508*((510*(a^2+b^2+c^2+d^2+e^2)-102*(a+b+c+d+e)^2)*(b+c)*(d+e)+255*d*(a+b+c+d+e)*(b+c)*(d+e)+255*(c+d)*b*(a+b+c+d+e)*(d+e)-20*(a+b+c+d+e)^2*(2*(b+c)*(d+e)+d*(b+c)+c*(d+e)))=S := by dsimp[S];ring
 linarith only [pos,eq]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem nonadjacent_rate (a b c d e : ℝ) (ha:0≤ a) (hb:0≤ b) (hc:0≤ c) (hd:0≤ d) (he:0≤ e) (tot:(a+b+c+d+e)=1) (hA:0<(b+c)) (hB:0<(d+e)) : 2/51*((2+d/(d+e)+c/(b+c))/10)≤((a^2+b^2+c^2+d^2+e^2)-1/5)/10+(d+(c+d)*b/(b+c))/20 := by
 have raw:=nonadjacent a b c d e ha hb hc hd he
 rw [tot] at raw
 have iden : 5100*(b+c)*(d+e)*((((a^2+b^2+c^2+d^2+e^2)-1/5)/10+(d+(c+d)*b/(b+c))/20)-2/51*((2+d/(d+e)+c/(b+c))/10))=(510*(a^2+b^2+c^2+d^2+e^2)-102*1^2)*(b+c)*(d+e)+255*d*1*(b+c)*(d+e)+255*(c+d)*b*1*(d+e)-20*1^2*(2*(b+c)*(d+e)+d*(b+c)+c*(d+e)) := by
  field_simp [ne_of_gt hA,ne_of_gt hB];ring
 by_contra! h
 have hneg:=mul_neg_of_pos_of_neg (show 0<5100*(b+c)*(d+e) by positivity) (sub_neg.mpr h)
 linarith only [raw,iden,hneg]
end PentagonQuartic

namespace PentagonCoordinate
open Finset PentagonRoles
noncomputable section
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def margin (v:Wt) (i:R) := 1-2*(v i+v (i+2))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem normalize (v:Wt) (hv:∑i,v i=1) : ∑i,margin v i=1 ∧ full (margin v)=v := by
 have h : ((v 0)+(((v 1)+(((v 2)+(((v 3)+(((v 4)+(0))))))))))=1 := by rw[Fin.sum_univ_five] at hv;linarith only[hv]
 constructor
 · simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((1-2*((v 0)+(v 2)))+(((1-2*((v 1)+(v 3)))+(((1-2*((v 2)+(v 4)))+(((1-2*((v 3)+(v 0)))+(((1-2*((v 4)+(v 1)))+(0))))))))))=1;linarith only[h]
 · funext i;fin_cases i
   · change ((1-2*((v 1)+(v 3)))+(1-2*((v 2)+(v 4))))/2=(v 0);linarith only[h]
   · change ((1-2*((v 2)+(v 4)))+(1-2*((v 3)+(v 0))))/2=(v 1);linarith only[h]
   · change ((1-2*((v 3)+(v 0)))+(1-2*((v 4)+(v 1))))/2=(v 2);linarith only[h]
   · change ((1-2*((v 0)+(v 2)))+(1-2*((v 4)+(v 1))))/2=(v 3);linarith only[h]
   · change ((1-2*((v 0)+(v 2)))+(1-2*((v 1)+(v 3))))/2=(v 4);linarith only[h]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem gap_nonneg (x:Wt) (h:∑i,x i=1) : 0≤ gap x := by
 have T : ((x 0)+(((x 1)+(((x 2)+(((x 3)+(((x 4)+(0))))))))))=1 := by rw[Fin.sum_univ_five] at h;linarith only[h]
 unfold gap;rw [Fin.sum_univ_five];have sq:=congrArg (fun z:ℝ=> z^2) T
 nlinarith only[sq,sq_nonneg ((x 0)-(x 1)),sq_nonneg ((x 0)-(x 2)),sq_nonneg ((x 0)-(x 3)),sq_nonneg ((x 0)-(x 4)),sq_nonneg ((x 1)-(x 2)),sq_nonneg ((x 1)-(x 3)),sq_nonneg ((x 1)-(x 4)),sq_nonneg ((x 2)-(x 3)),sq_nonneg ((x 2)-(x 4)),sq_nonneg ((x 3)-(x 4))]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem wu (x:Wt) (hx:∀i,0< x i) (i:R) : full x i*fractions x i=x (i+1)/2 := by
 fin_cases i
 · change (((x 1)+(x 2))/2)*((x 1)/((x 1)+(x 2)))=(x 1)/2
   have t:0<((x 1)+(x 2)):=add_pos (hx _) (hx _);field_simp [t.ne']
 · change (((x 2)+(x 3))/2)*((x 2)/((x 2)+(x 3)))=(x 2)/2
   have t:0<((x 2)+(x 3)):=add_pos (hx _) (hx _);field_simp [t.ne']
 · change (((x 3)+(x 4))/2)*((x 3)/((x 3)+(x 4)))=(x 3)/2
   have t:0<((x 3)+(x 4)):=add_pos (hx _) (hx _);field_simp [t.ne']
 · change (((x 0)+(x 4))/2)*((x 4)/((x 0)+(x 4)))=(x 4)/2
   have t:0<((x 0)+(x 4)):=add_pos (hx _) (hx _);field_simp [t.ne']
 · change (((x 0)+(x 1))/2)*((x 0)/((x 0)+(x 1)))=(x 0)/2
   have t:0<((x 0)+(x 1)):=add_pos (hx _) (hx _);field_simp [t.ne']
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def ideal (x:Wt):ℝ:=∑i,full x i*(∑j,full x j*(if model i j then tenQ (fractions x) i j/10 else 0))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem expected (x:Wt) (hx:∀i,0< x i) (h:∑i,x i=1) : ideal x+gap x/2=1/25 := by
 have eq:ideal x=((full x 0)*(full x 1)+(full x 1)*(full x 2)+(full x 2)*(full x 3)+(full x 3)*(full x 4)+(full x 4)*(full x 0)+(full x 0)*(fractions x 0)*((full x 1)-(full x 4))+(full x 1)*(fractions x 1)*((full x 2)-(full x 0))+(full x 2)*(fractions x 2)*((full x 3)-(full x 1))+(full x 3)*(fractions x 3)*((full x 4)-(full x 2))+(full x 4)*(fractions x 4)*((full x 0)-(full x 3)))/5 := by
  unfold ideal;simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change ((full x 0)*((full x 0)*0+(((full x 1)*(((fractions x 0) - (fractions x 1) + 1)/10)+(((full x 2)*0+(((full x 3)*0+(((full x 4)*((-(fractions x 0) + (fractions x 4) + 1)/10)+(0))))))))))+(((full x 1)*((full x 0)*(((fractions x 0) - (fractions x 1) + 1)/10)+(((full x 1)*0+(((full x 2)*(((fractions x 1) - (fractions x 2) + 1)/10)+(((full x 3)*0+(((full x 4)*0+(0))))))))))+(((full x 2)*((full x 0)*0+(((full x 1)*(((fractions x 1) - (fractions x 2) + 1)/10)+(((full x 2)*0+(((full x 3)*(((fractions x 2) - (fractions x 3) + 1)/10)+(((full x 4)*0+(0))))))))))+(((full x 3)*((full x 0)*0+(((full x 1)*0+(((full x 2)*(((fractions x 2) - (fractions x 3) + 1)/10)+(((full x 3)*0+(((full x 4)*(((fractions x 3) - (fractions x 4) + 1)/10)+(0))))))))))+(((full x 4)*((full x 0)*((-(fractions x 0) + (fractions x 4) + 1)/10)+(((full x 1)*0+(((full x 2)*0+(((full x 3)*(((fractions x 3) - (fractions x 4) + 1)/10)+(((full x 4)*0+(0))))))))))+(0))))))))))=_
  ring
 rw [eq,wu x hx 0,wu x hx 1,wu x hx 2,wu x hx 3,wu x hx 4]
 unfold gap;simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
 have TT : ((x 0)+(((x 1)+(((x 2)+(((x 3)+(((x 4)+(0))))))))))=1 := by rw[Fin.sum_univ_five] at h;linarith only[h]
 have sq:=congrArg (fun z:ℝ=> z^2) TT
 change ((((x 1)+(x 2))/2)*(((x 2)+(x 3))/2)+(((x 2)+(x 3))/2)*(((x 3)+(x 4))/2)+(((x 3)+(x 4))/2)*(((x 0)+(x 4))/2)+(((x 0)+(x 4))/2)*(((x 0)+(x 1))/2)+(((x 0)+(x 1))/2)*(((x 1)+(x 2))/2)+(x 1)/2*((((x 2)+(x 3))/2)-(((x 0)+(x 1))/2))+(x 2)/2*((((x 3)+(x 4))/2)-(((x 1)+(x 2))/2))+(x 3)/2*((((x 0)+(x 4))/2)-(((x 2)+(x 3))/2))+(x 4)/2*((((x 0)+(x 1))/2)-(((x 3)+(x 4))/2))+(x 0)/2*((((x 1)+(x 2))/2)-(((x 0)+(x 4))/2)))/5+((((x 0)^2+(((x 1)^2+(((x 2)^2+(((x 3)^2+(((x 4)^2+(0))))))))))-1/5)/10)/2=1/25
 nlinarith only[sq]
end
end PentagonCoordinate
end

/- Module H14Pent2 -/
section

namespace PentagonRoleRate
open Finset PentagonRoles
noncomputable section
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def score (x:Wt) (i j:R):ℝ:=tenQ (fractions x) i j/10
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def common (x:Wt) (t s j:R):ℝ:=if model t j && model s j then min (score x t j) (score x s j) else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threshold (x:Wt) (hx:∀i,0< x i) (hs:∑i,x i=1) (t s:R) (hn:model t s=false) :
 2/51*score x t s≤ gap x+(∑j,full x j*common x t s j) := by
 have tm:((x 0)+((x 1)+((x 2)+((x 3)+((x 4)+0)))))=1:=by rw[Fin.sum_univ_five] at hs;linarith only[hs]
 have addpos (i j:R):0< x i+x j:=add_pos (hx i) (hx j)
 fin_cases t <;> fin_cases s
 · change (2/51:ℝ)*score x 0 0 ≤ gap x + (∑j,full x j*common x 0 0 j)
   have eg: (∑j,full x j*common x 0 0 j)=((full x 1)*(score x 0 1)+(full x 4)*(score x 0 4)) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*(min (score x 0 1) (score x 0 1))+((full x 2)*0+((full x 3)*0+((full x 4)*(min (score x 0 4) (score x 0 4))+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   have p0:=PentagonQuartic.equal_role_rate (x 0) (x 1) (x 2) (x 3) (x 4) (hx 0).le (hx 1).le (hx 2).le (hx 3).le (hx 4).le (by linarith only[tm]) (addpos _ _)
   have l : (score x 0 0)=((4+((x 1)/((x 1)+(x 2)))^2+((x 2)/((x 1)+(x 2)))^2)/10) := by
    change ((2*((x 1)/((x 1)+(x 2)))^2-2*((x 1)/((x 1)+(x 2)))+5)/10)=_
    field_simp [fun i j=>(addpos i j).ne'];ring
   have k : ((full x 1)*(score x 0 1)+(full x 4)*(score x 0 4))=((x 3)+(x 0)+(((x 2)+(x 3))*(x 1)+((x 0)+(x 1))*(x 2))/((x 1)+(x 2)))/20 := by
    change ((((x 2)+(x 3))/2)*((((x 1)/((x 1)+(x 2)))-((x 2)/((x 2)+(x 3)))+1)/10)+(((x 0)+(x 1))/2)*((-((x 1)/((x 1)+(x 2)))+((x 0)/((x 0)+(x 1)))+1)/10))=_
    field_simp [fun i j=>(addpos i j).ne'];ring
   have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by ring
   rw[l,k,g0];exact p0
 · exact Bool.noConfusion (show true=false from hn)
 · change (2/51:ℝ)*score x 0 2 ≤ gap x + (∑j,full x j*common x 0 2 j)
   have eg: (∑j,full x j*common x 0 2 j)=(full x 1)*min (score x 0 1) (score x 2 1) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*(min (score x 0 1) (score x 2 1))+((full x 2)*0+((full x 3)*0+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   by_cases hm:(score x 0 1)≤(score x 2 1)
   · rw [min_eq_left hm]
     have p0:=PentagonQuartic.nonadjacent_rate (x 0) (x 1) (x 2) (x 3) (x 4) (hx 0).le (hx 1).le (hx 2).le (hx 3).le (hx 4).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 0 2)=((2+(x 3)/((x 3)+(x 4))+(x 2)/((x 1)+(x 2)))/10) := by
      change ((-((x 1)/((x 1)+(x 2)))+((x 3)/((x 3)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 1)*(score x 0 1)=((x 3)+((x 2)+(x 3))*(x 1)/((x 1)+(x 2)))/20 := by
      change (((x 2)+(x 3))/2)*((((x 1)/((x 1)+(x 2)))-((x 2)/((x 2)+(x 3)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
   · rw [min_eq_right (le_of_not_ge hm)]
     have p0:=PentagonQuartic.nonadjacent_rate (x 0) (x 4) (x 3) (x 2) (x 1) (hx 0).le (hx 4).le (hx 3).le (hx 2).le (hx 1).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 0 2)=((2+(x 2)/((x 2)+(x 1))+(x 3)/((x 4)+(x 3)))/10) := by
      change ((-((x 1)/((x 1)+(x 2)))+((x 3)/((x 3)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 1)*(score x 2 1)=((x 2)+((x 3)+(x 2))*(x 4)/((x 4)+(x 3)))/20 := by
      change (((x 2)+(x 3))/2)*((((x 2)/((x 2)+(x 3)))-((x 3)/((x 3)+(x 4)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 0)^2+(x 4)^2+(x 3)^2+(x 2)^2+(x 1)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
 · change (2/51:ℝ)*score x 0 3 ≤ gap x + (∑j,full x j*common x 0 3 j)
   have eg: (∑j,full x j*common x 0 3 j)=(full x 4)*min (score x 0 4) (score x 3 4) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*0+((full x 2)*0+((full x 3)*0+((full x 4)*(min (score x 0 4) (score x 3 4))+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   by_cases hm:(score x 0 4)≤(score x 3 4)
   · rw [min_eq_left hm]
     have p0:=PentagonQuartic.nonadjacent_rate (x 3) (x 2) (x 1) (x 0) (x 4) (hx 3).le (hx 2).le (hx 1).le (hx 0).le (hx 4).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 0 3)=((2+(x 0)/((x 0)+(x 4))+(x 1)/((x 2)+(x 1)))/10) := by
      change ((((x 1)/((x 1)+(x 2)))-((x 4)/((x 0)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 4)*(score x 0 4)=((x 0)+((x 1)+(x 0))*(x 2)/((x 2)+(x 1)))/20 := by
      change (((x 0)+(x 1))/2)*((-((x 1)/((x 1)+(x 2)))+((x 0)/((x 0)+(x 1)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 3)^2+(x 2)^2+(x 1)^2+(x 0)^2+(x 4)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
   · rw [min_eq_right (le_of_not_ge hm)]
     have p0:=PentagonQuartic.nonadjacent_rate (x 3) (x 4) (x 0) (x 1) (x 2) (hx 3).le (hx 4).le (hx 0).le (hx 1).le (hx 2).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 0 3)=((2+(x 1)/((x 1)+(x 2))+(x 0)/((x 4)+(x 0)))/10) := by
      change ((((x 1)/((x 1)+(x 2)))-((x 4)/((x 0)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 4)*(score x 3 4)=((x 1)+((x 0)+(x 1))*(x 4)/((x 4)+(x 0)))/20 := by
      change (((x 0)+(x 1))/2)*((((x 4)/((x 0)+(x 4)))-((x 0)/((x 0)+(x 1)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 3)^2+(x 4)^2+(x 0)^2+(x 1)^2+(x 2)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
 · exact Bool.noConfusion (show true=false from hn)
 · exact Bool.noConfusion (show true=false from hn)
 · change (2/51:ℝ)*score x 1 1 ≤ gap x + (∑j,full x j*common x 1 1 j)
   have eg: (∑j,full x j*common x 1 1 j)=((full x 0)*(score x 1 0)+(full x 2)*(score x 1 2)) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*(min (score x 1 0) (score x 1 0))+((full x 1)*0+((full x 2)*(min (score x 1 2) (score x 1 2))+((full x 3)*0+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   have p0:=PentagonQuartic.equal_role_rate (x 1) (x 2) (x 3) (x 4) (x 0) (hx 1).le (hx 2).le (hx 3).le (hx 4).le (hx 0).le (by linarith only[tm]) (addpos _ _)
   have l : (score x 1 1)=((4+((x 2)/((x 2)+(x 3)))^2+((x 3)/((x 2)+(x 3)))^2)/10) := by
    change ((2*((x 2)/((x 2)+(x 3)))^2-2*((x 2)/((x 2)+(x 3)))+5)/10)=_
    field_simp [fun i j=>(addpos i j).ne'];ring
   have k : ((full x 0)*(score x 1 0)+(full x 2)*(score x 1 2))=((x 4)+(x 1)+(((x 3)+(x 4))*(x 2)+((x 1)+(x 2))*(x 3))/((x 2)+(x 3)))/20 := by
    change ((((x 1)+(x 2))/2)*((((x 1)/((x 1)+(x 2)))-((x 2)/((x 2)+(x 3)))+1)/10)+(((x 3)+(x 4))/2)*((((x 2)/((x 2)+(x 3)))-((x 3)/((x 3)+(x 4)))+1)/10))=_
    field_simp [fun i j=>(addpos i j).ne'];ring
   have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2+(x 0)^2)-1/5)/10) := by ring
   rw[l,k,g0];exact p0
 · exact Bool.noConfusion (show true=false from hn)
 · change (2/51:ℝ)*score x 1 3 ≤ gap x + (∑j,full x j*common x 1 3 j)
   have eg: (∑j,full x j*common x 1 3 j)=(full x 2)*min (score x 1 2) (score x 3 2) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*0+((full x 2)*(min (score x 1 2) (score x 3 2))+((full x 3)*0+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   by_cases hm:(score x 1 2)≤(score x 3 2)
   · rw [min_eq_left hm]
     have p0:=PentagonQuartic.nonadjacent_rate (x 1) (x 2) (x 3) (x 4) (x 0) (hx 1).le (hx 2).le (hx 3).le (hx 4).le (hx 0).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 1 3)=((2+(x 4)/((x 4)+(x 0))+(x 3)/((x 2)+(x 3)))/10) := by
      change ((-((x 2)/((x 2)+(x 3)))+((x 4)/((x 0)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 2)*(score x 1 2)=((x 4)+((x 3)+(x 4))*(x 2)/((x 2)+(x 3)))/20 := by
      change (((x 3)+(x 4))/2)*((((x 2)/((x 2)+(x 3)))-((x 3)/((x 3)+(x 4)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2+(x 0)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
   · rw [min_eq_right (le_of_not_ge hm)]
     have p0:=PentagonQuartic.nonadjacent_rate (x 1) (x 0) (x 4) (x 3) (x 2) (hx 1).le (hx 0).le (hx 4).le (hx 3).le (hx 2).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 1 3)=((2+(x 3)/((x 3)+(x 2))+(x 4)/((x 0)+(x 4)))/10) := by
      change ((-((x 2)/((x 2)+(x 3)))+((x 4)/((x 0)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 2)*(score x 3 2)=((x 3)+((x 4)+(x 3))*(x 0)/((x 0)+(x 4)))/20 := by
      change (((x 3)+(x 4))/2)*((((x 3)/((x 3)+(x 4)))-((x 4)/((x 0)+(x 4)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 1)^2+(x 0)^2+(x 4)^2+(x 3)^2+(x 2)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
 · change (2/51:ℝ)*score x 1 4 ≤ gap x + (∑j,full x j*common x 1 4 j)
   have eg: (∑j,full x j*common x 1 4 j)=(full x 0)*min (score x 1 0) (score x 4 0) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*(min (score x 1 0) (score x 4 0))+((full x 1)*0+((full x 2)*0+((full x 3)*0+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   by_cases hm:(score x 1 0)≤(score x 4 0)
   · rw [min_eq_left hm]
     have p0:=PentagonQuartic.nonadjacent_rate (x 4) (x 3) (x 2) (x 1) (x 0) (hx 4).le (hx 3).le (hx 2).le (hx 1).le (hx 0).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 1 4)=((2+(x 1)/((x 1)+(x 0))+(x 2)/((x 3)+(x 2)))/10) := by
      change ((((x 2)/((x 2)+(x 3)))-((x 0)/((x 0)+(x 1)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 0)*(score x 1 0)=((x 1)+((x 2)+(x 1))*(x 3)/((x 3)+(x 2)))/20 := by
      change (((x 1)+(x 2))/2)*((((x 1)/((x 1)+(x 2)))-((x 2)/((x 2)+(x 3)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 4)^2+(x 3)^2+(x 2)^2+(x 1)^2+(x 0)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
   · rw [min_eq_right (le_of_not_ge hm)]
     have p0:=PentagonQuartic.nonadjacent_rate (x 4) (x 0) (x 1) (x 2) (x 3) (hx 4).le (hx 0).le (hx 1).le (hx 2).le (hx 3).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 1 4)=((2+(x 2)/((x 2)+(x 3))+(x 1)/((x 0)+(x 1)))/10) := by
      change ((((x 2)/((x 2)+(x 3)))-((x 0)/((x 0)+(x 1)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 0)*(score x 4 0)=((x 2)+((x 1)+(x 2))*(x 0)/((x 0)+(x 1)))/20 := by
      change (((x 1)+(x 2))/2)*((-((x 1)/((x 1)+(x 2)))+((x 0)/((x 0)+(x 1)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 4)^2+(x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
 · change (2/51:ℝ)*score x 2 0 ≤ gap x + (∑j,full x j*common x 2 0 j)
   have eg: (∑j,full x j*common x 2 0 j)=(full x 1)*min (score x 2 1) (score x 0 1) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*(min (score x 2 1) (score x 0 1))+((full x 2)*0+((full x 3)*0+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   by_cases hm:(score x 2 1)≤(score x 0 1)
   · rw [min_eq_left hm]
     have p0:=PentagonQuartic.nonadjacent_rate (x 0) (x 4) (x 3) (x 2) (x 1) (hx 0).le (hx 4).le (hx 3).le (hx 2).le (hx 1).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 2 0)=((2+(x 2)/((x 2)+(x 1))+(x 3)/((x 4)+(x 3)))/10) := by
      change ((-((x 1)/((x 1)+(x 2)))+((x 3)/((x 3)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 1)*(score x 2 1)=((x 2)+((x 3)+(x 2))*(x 4)/((x 4)+(x 3)))/20 := by
      change (((x 2)+(x 3))/2)*((((x 2)/((x 2)+(x 3)))-((x 3)/((x 3)+(x 4)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 0)^2+(x 4)^2+(x 3)^2+(x 2)^2+(x 1)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
   · rw [min_eq_right (le_of_not_ge hm)]
     have p0:=PentagonQuartic.nonadjacent_rate (x 0) (x 1) (x 2) (x 3) (x 4) (hx 0).le (hx 1).le (hx 2).le (hx 3).le (hx 4).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 2 0)=((2+(x 3)/((x 3)+(x 4))+(x 2)/((x 1)+(x 2)))/10) := by
      change ((-((x 1)/((x 1)+(x 2)))+((x 3)/((x 3)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 1)*(score x 0 1)=((x 3)+((x 2)+(x 3))*(x 1)/((x 1)+(x 2)))/20 := by
      change (((x 2)+(x 3))/2)*((((x 1)/((x 1)+(x 2)))-((x 2)/((x 2)+(x 3)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
 · exact Bool.noConfusion (show true=false from hn)
 · change (2/51:ℝ)*score x 2 2 ≤ gap x + (∑j,full x j*common x 2 2 j)
   have eg: (∑j,full x j*common x 2 2 j)=((full x 1)*(score x 2 1)+(full x 3)*(score x 2 3)) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*(min (score x 2 1) (score x 2 1))+((full x 2)*0+((full x 3)*(min (score x 2 3) (score x 2 3))+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   have p0:=PentagonQuartic.equal_role_rate (x 2) (x 3) (x 4) (x 0) (x 1) (hx 2).le (hx 3).le (hx 4).le (hx 0).le (hx 1).le (by linarith only[tm]) (addpos _ _)
   have l : (score x 2 2)=((4+((x 3)/((x 3)+(x 4)))^2+((x 4)/((x 3)+(x 4)))^2)/10) := by
    change ((2*((x 3)/((x 3)+(x 4)))^2-2*((x 3)/((x 3)+(x 4)))+5)/10)=_
    field_simp [fun i j=>(addpos i j).ne'];ring
   have k : ((full x 1)*(score x 2 1)+(full x 3)*(score x 2 3))=((x 0)+(x 2)+(((x 4)+(x 0))*(x 3)+((x 2)+(x 3))*(x 4))/((x 3)+(x 4)))/20 := by
    change ((((x 2)+(x 3))/2)*((((x 2)/((x 2)+(x 3)))-((x 3)/((x 3)+(x 4)))+1)/10)+(((x 0)+(x 4))/2)*((((x 3)/((x 3)+(x 4)))-((x 4)/((x 0)+(x 4)))+1)/10))=_
    field_simp [fun i j=>(addpos i j).ne'];ring
   have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 2)^2+(x 3)^2+(x 4)^2+(x 0)^2+(x 1)^2)-1/5)/10) := by ring
   rw[l,k,g0];exact p0
 · exact Bool.noConfusion (show true=false from hn)
 · change (2/51:ℝ)*score x 2 4 ≤ gap x + (∑j,full x j*common x 2 4 j)
   have eg: (∑j,full x j*common x 2 4 j)=(full x 3)*min (score x 2 3) (score x 4 3) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*0+((full x 2)*0+((full x 3)*(min (score x 2 3) (score x 4 3))+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   by_cases hm:(score x 2 3)≤(score x 4 3)
   · rw [min_eq_left hm]
     have p0:=PentagonQuartic.nonadjacent_rate (x 2) (x 3) (x 4) (x 0) (x 1) (hx 2).le (hx 3).le (hx 4).le (hx 0).le (hx 1).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 2 4)=((2+(x 0)/((x 0)+(x 1))+(x 4)/((x 3)+(x 4)))/10) := by
      change ((-((x 3)/((x 3)+(x 4)))+((x 0)/((x 0)+(x 1)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 3)*(score x 2 3)=((x 0)+((x 4)+(x 0))*(x 3)/((x 3)+(x 4)))/20 := by
      change (((x 0)+(x 4))/2)*((((x 3)/((x 3)+(x 4)))-((x 4)/((x 0)+(x 4)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 2)^2+(x 3)^2+(x 4)^2+(x 0)^2+(x 1)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
   · rw [min_eq_right (le_of_not_ge hm)]
     have p0:=PentagonQuartic.nonadjacent_rate (x 2) (x 1) (x 0) (x 4) (x 3) (hx 2).le (hx 1).le (hx 0).le (hx 4).le (hx 3).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 2 4)=((2+(x 4)/((x 4)+(x 3))+(x 0)/((x 1)+(x 0)))/10) := by
      change ((-((x 3)/((x 3)+(x 4)))+((x 0)/((x 0)+(x 1)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 3)*(score x 4 3)=((x 4)+((x 0)+(x 4))*(x 1)/((x 1)+(x 0)))/20 := by
      change (((x 0)+(x 4))/2)*((((x 4)/((x 0)+(x 4)))-((x 0)/((x 0)+(x 1)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 2)^2+(x 1)^2+(x 0)^2+(x 4)^2+(x 3)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
 · change (2/51:ℝ)*score x 3 0 ≤ gap x + (∑j,full x j*common x 3 0 j)
   have eg: (∑j,full x j*common x 3 0 j)=(full x 4)*min (score x 3 4) (score x 0 4) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*0+((full x 2)*0+((full x 3)*0+((full x 4)*(min (score x 3 4) (score x 0 4))+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   by_cases hm:(score x 3 4)≤(score x 0 4)
   · rw [min_eq_left hm]
     have p0:=PentagonQuartic.nonadjacent_rate (x 3) (x 4) (x 0) (x 1) (x 2) (hx 3).le (hx 4).le (hx 0).le (hx 1).le (hx 2).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 3 0)=((2+(x 1)/((x 1)+(x 2))+(x 0)/((x 4)+(x 0)))/10) := by
      change ((((x 1)/((x 1)+(x 2)))-((x 4)/((x 0)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 4)*(score x 3 4)=((x 1)+((x 0)+(x 1))*(x 4)/((x 4)+(x 0)))/20 := by
      change (((x 0)+(x 1))/2)*((((x 4)/((x 0)+(x 4)))-((x 0)/((x 0)+(x 1)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 3)^2+(x 4)^2+(x 0)^2+(x 1)^2+(x 2)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
   · rw [min_eq_right (le_of_not_ge hm)]
     have p0:=PentagonQuartic.nonadjacent_rate (x 3) (x 2) (x 1) (x 0) (x 4) (hx 3).le (hx 2).le (hx 1).le (hx 0).le (hx 4).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 3 0)=((2+(x 0)/((x 0)+(x 4))+(x 1)/((x 2)+(x 1)))/10) := by
      change ((((x 1)/((x 1)+(x 2)))-((x 4)/((x 0)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 4)*(score x 0 4)=((x 0)+((x 1)+(x 0))*(x 2)/((x 2)+(x 1)))/20 := by
      change (((x 0)+(x 1))/2)*((-((x 1)/((x 1)+(x 2)))+((x 0)/((x 0)+(x 1)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 3)^2+(x 2)^2+(x 1)^2+(x 0)^2+(x 4)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
 · change (2/51:ℝ)*score x 3 1 ≤ gap x + (∑j,full x j*common x 3 1 j)
   have eg: (∑j,full x j*common x 3 1 j)=(full x 2)*min (score x 3 2) (score x 1 2) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*0+((full x 2)*(min (score x 3 2) (score x 1 2))+((full x 3)*0+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   by_cases hm:(score x 3 2)≤(score x 1 2)
   · rw [min_eq_left hm]
     have p0:=PentagonQuartic.nonadjacent_rate (x 1) (x 0) (x 4) (x 3) (x 2) (hx 1).le (hx 0).le (hx 4).le (hx 3).le (hx 2).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 3 1)=((2+(x 3)/((x 3)+(x 2))+(x 4)/((x 0)+(x 4)))/10) := by
      change ((-((x 2)/((x 2)+(x 3)))+((x 4)/((x 0)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 2)*(score x 3 2)=((x 3)+((x 4)+(x 3))*(x 0)/((x 0)+(x 4)))/20 := by
      change (((x 3)+(x 4))/2)*((((x 3)/((x 3)+(x 4)))-((x 4)/((x 0)+(x 4)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 1)^2+(x 0)^2+(x 4)^2+(x 3)^2+(x 2)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
   · rw [min_eq_right (le_of_not_ge hm)]
     have p0:=PentagonQuartic.nonadjacent_rate (x 1) (x 2) (x 3) (x 4) (x 0) (hx 1).le (hx 2).le (hx 3).le (hx 4).le (hx 0).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 3 1)=((2+(x 4)/((x 4)+(x 0))+(x 3)/((x 2)+(x 3)))/10) := by
      change ((-((x 2)/((x 2)+(x 3)))+((x 4)/((x 0)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 2)*(score x 1 2)=((x 4)+((x 3)+(x 4))*(x 2)/((x 2)+(x 3)))/20 := by
      change (((x 3)+(x 4))/2)*((((x 2)/((x 2)+(x 3)))-((x 3)/((x 3)+(x 4)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2+(x 0)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
 · exact Bool.noConfusion (show true=false from hn)
 · change (2/51:ℝ)*score x 3 3 ≤ gap x + (∑j,full x j*common x 3 3 j)
   have eg: (∑j,full x j*common x 3 3 j)=((full x 2)*(score x 3 2)+(full x 4)*(score x 3 4)) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*0+((full x 2)*(min (score x 3 2) (score x 3 2))+((full x 3)*0+((full x 4)*(min (score x 3 4) (score x 3 4))+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   have p0:=PentagonQuartic.equal_role_rate (x 3) (x 4) (x 0) (x 1) (x 2) (hx 3).le (hx 4).le (hx 0).le (hx 1).le (hx 2).le (by linarith only[tm]) (addpos _ _)
   have l : (score x 3 3)=((4+((x 4)/((x 4)+(x 0)))^2+((x 0)/((x 4)+(x 0)))^2)/10) := by
    change ((2*((x 4)/((x 0)+(x 4)))^2-2*((x 4)/((x 0)+(x 4)))+5)/10)=_
    field_simp [fun i j=>(addpos i j).ne'];ring
   have k : ((full x 2)*(score x 3 2)+(full x 4)*(score x 3 4))=((x 1)+(x 3)+(((x 0)+(x 1))*(x 4)+((x 3)+(x 4))*(x 0))/((x 4)+(x 0)))/20 := by
    change ((((x 3)+(x 4))/2)*((((x 3)/((x 3)+(x 4)))-((x 4)/((x 0)+(x 4)))+1)/10)+(((x 0)+(x 1))/2)*((((x 4)/((x 0)+(x 4)))-((x 0)/((x 0)+(x 1)))+1)/10))=_
    field_simp [fun i j=>(addpos i j).ne'];ring
   have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 3)^2+(x 4)^2+(x 0)^2+(x 1)^2+(x 2)^2)-1/5)/10) := by ring
   rw[l,k,g0];exact p0
 · exact Bool.noConfusion (show true=false from hn)
 · exact Bool.noConfusion (show true=false from hn)
 · change (2/51:ℝ)*score x 4 1 ≤ gap x + (∑j,full x j*common x 4 1 j)
   have eg: (∑j,full x j*common x 4 1 j)=(full x 0)*min (score x 4 0) (score x 1 0) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*(min (score x 4 0) (score x 1 0))+((full x 1)*0+((full x 2)*0+((full x 3)*0+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   by_cases hm:(score x 4 0)≤(score x 1 0)
   · rw [min_eq_left hm]
     have p0:=PentagonQuartic.nonadjacent_rate (x 4) (x 0) (x 1) (x 2) (x 3) (hx 4).le (hx 0).le (hx 1).le (hx 2).le (hx 3).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 4 1)=((2+(x 2)/((x 2)+(x 3))+(x 1)/((x 0)+(x 1)))/10) := by
      change ((((x 2)/((x 2)+(x 3)))-((x 0)/((x 0)+(x 1)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 0)*(score x 4 0)=((x 2)+((x 1)+(x 2))*(x 0)/((x 0)+(x 1)))/20 := by
      change (((x 1)+(x 2))/2)*((-((x 1)/((x 1)+(x 2)))+((x 0)/((x 0)+(x 1)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 4)^2+(x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
   · rw [min_eq_right (le_of_not_ge hm)]
     have p0:=PentagonQuartic.nonadjacent_rate (x 4) (x 3) (x 2) (x 1) (x 0) (hx 4).le (hx 3).le (hx 2).le (hx 1).le (hx 0).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 4 1)=((2+(x 1)/((x 1)+(x 0))+(x 2)/((x 3)+(x 2)))/10) := by
      change ((((x 2)/((x 2)+(x 3)))-((x 0)/((x 0)+(x 1)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 0)*(score x 1 0)=((x 1)+((x 2)+(x 1))*(x 3)/((x 3)+(x 2)))/20 := by
      change (((x 1)+(x 2))/2)*((((x 1)/((x 1)+(x 2)))-((x 2)/((x 2)+(x 3)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 4)^2+(x 3)^2+(x 2)^2+(x 1)^2+(x 0)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
 · change (2/51:ℝ)*score x 4 2 ≤ gap x + (∑j,full x j*common x 4 2 j)
   have eg: (∑j,full x j*common x 4 2 j)=(full x 3)*min (score x 4 3) (score x 2 3) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*0+((full x 2)*0+((full x 3)*(min (score x 4 3) (score x 2 3))+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   by_cases hm:(score x 4 3)≤(score x 2 3)
   · rw [min_eq_left hm]
     have p0:=PentagonQuartic.nonadjacent_rate (x 2) (x 1) (x 0) (x 4) (x 3) (hx 2).le (hx 1).le (hx 0).le (hx 4).le (hx 3).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 4 2)=((2+(x 4)/((x 4)+(x 3))+(x 0)/((x 1)+(x 0)))/10) := by
      change ((-((x 3)/((x 3)+(x 4)))+((x 0)/((x 0)+(x 1)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 3)*(score x 4 3)=((x 4)+((x 0)+(x 4))*(x 1)/((x 1)+(x 0)))/20 := by
      change (((x 0)+(x 4))/2)*((((x 4)/((x 0)+(x 4)))-((x 0)/((x 0)+(x 1)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 2)^2+(x 1)^2+(x 0)^2+(x 4)^2+(x 3)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
   · rw [min_eq_right (le_of_not_ge hm)]
     have p0:=PentagonQuartic.nonadjacent_rate (x 2) (x 3) (x 4) (x 0) (x 1) (hx 2).le (hx 3).le (hx 4).le (hx 0).le (hx 1).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 4 2)=((2+(x 0)/((x 0)+(x 1))+(x 4)/((x 3)+(x 4)))/10) := by
      change ((-((x 3)/((x 3)+(x 4)))+((x 0)/((x 0)+(x 1)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 3)*(score x 2 3)=((x 0)+((x 4)+(x 0))*(x 3)/((x 3)+(x 4)))/20 := by
      change (((x 0)+(x 4))/2)*((((x 3)/((x 3)+(x 4)))-((x 4)/((x 0)+(x 4)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 2)^2+(x 3)^2+(x 4)^2+(x 0)^2+(x 1)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
 · exact Bool.noConfusion (show true=false from hn)
 · change (2/51:ℝ)*score x 4 4 ≤ gap x + (∑j,full x j*common x 4 4 j)
   have eg: (∑j,full x j*common x 4 4 j)=((full x 0)*(score x 4 0)+(full x 3)*(score x 4 3)) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*(min (score x 4 0) (score x 4 0))+((full x 1)*0+((full x 2)*0+((full x 3)*(min (score x 4 3) (score x 4 3))+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   have p0:=PentagonQuartic.equal_role_rate (x 4) (x 0) (x 1) (x 2) (x 3) (hx 4).le (hx 0).le (hx 1).le (hx 2).le (hx 3).le (by linarith only[tm]) (addpos _ _)
   have l : (score x 4 4)=((4+((x 0)/((x 0)+(x 1)))^2+((x 1)/((x 0)+(x 1)))^2)/10) := by
    change ((2*((x 0)/((x 0)+(x 1)))^2-2*((x 0)/((x 0)+(x 1)))+5)/10)=_
    field_simp [fun i j=>(addpos i j).ne'];ring
   have k : ((full x 0)*(score x 4 0)+(full x 3)*(score x 4 3))=((x 2)+(x 4)+(((x 1)+(x 2))*(x 0)+((x 4)+(x 0))*(x 1))/((x 0)+(x 1)))/20 := by
    change ((((x 1)+(x 2))/2)*((-((x 1)/((x 1)+(x 2)))+((x 0)/((x 0)+(x 1)))+1)/10)+(((x 0)+(x 4))/2)*((((x 4)/((x 0)+(x 4)))-((x 0)/((x 0)+(x 1)))+1)/10))=_
    field_simp [fun i j=>(addpos i j).ne'];ring
   have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 4)^2+(x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2)-1/5)/10) := by ring
   rw[l,k,g0];exact p0
end
end PentagonRoleRate
end

/- Module H14Pent3 -/
section

/- Weighted finite incidence accounting for the five-role edit-stability theorem.
Each undirected missing model edge is available from either endpoint; each endpoint
contributes only its bounded discordant-neighbour mass. -/
namespace PentagonCharge
open Finset
variable {V:Type} [Fintype V]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def avg (w f : V → ℝ) : ℝ := ∑i,w i*f i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def pair (w : V→ℝ) (F : V→ V→ℝ) : ℝ := avg w fun i=> avg w (F i)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem mono (w : V→ℝ) (hw:∀i,0≤ w i) {f g:V→ℝ} (h:∀i,f i≤ g i) : avg w f≤ avg w g :=
 sum_le_sum fun i _=> mul_le_mul_of_nonneg_left (h i) (hw i)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem zero (w:V→ℝ) : avg w (fun _=>0)=0 := by simp[avg]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pos (w : V→ℝ) (hw:∀i,0≤ w i) {f:V→ℝ} (h:∀i,0≤ f i) : 0≤ avg w f := by
 exact sum_nonneg fun i _=> mul_nonneg (hw i) (h i)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem add (w f g: V→ℝ) : avg w (fun i=> f i+g i)=avg w f+avg w g := by simp[avg,mul_add,sum_add_distrib]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem con (w f:V→ℝ) (c:ℝ) : avg w (fun j=> c*f j)=c*avg w f := by
 unfold avg;rw [mul_sum];apply sum_congr rfl;intros;ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem swap (w:V→ℝ) (F:V→ V→ℝ) : pair w F=pair w (fun i j=> F j i) := by
 unfold pair avg;simp_rw[mul_sum];rw [sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intros;ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pmono (w : V→ℝ) (hw:∀i,0≤ w i) {F G:V→ V→ℝ} (h:∀i j,F i j≤ G i j) : pair w F≤ pair w G :=
 mono w hw fun i=> mono w hw (fun j=> h i j)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem padd (w:V→ℝ)(F G:V→ V→ℝ) : pair w (fun i j=> F i j+G i j)=pair w F+pair w G := by
 unfold pair;simp only [add]
/- Nonnegative M is the expected missing model-edge score. B is the symmetric
bad relation's 0/1 indicator. C is the common-role charge for a bad pair.
Triangle-freeness is exactly what gives the displayed pointwise charge premise. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem charge (w : V→ℝ) (B M:V→ V→ℝ) (C:V→ V→ V→ℝ) (L:ℝ) (hw:∀i,0≤ w i)
 (hs:∀i j,B i j=B j i) (hm:∀i j,0≤ M i j) (hL:∀i,avg w (B i)≤ L)
 (hc:∀i j k,B i j*C i j k≤ B i j*(M i k+M j k)) :
 pair w (fun i j=> B i j*avg w (C i j)) ≤ 2*L*pair w M := by
 let d:=fun i=> avg w (M i)
 have eq (i j:V) : B i j*avg w (C i j)≤ B i j*(d i+d j) := by
  calc
   _ = avg w (fun k=> B i j*C i j k) := (con w (C i j) (B i j)).symm
   _ ≤ avg w (fun k=> B i j*(M i k+M j k)) := mono w hw (hc i j)
   _ = B i j*avg w (fun k=> M i k+M j k) := con w _ _
   _ = _ := by rw [add]
 have flip:=swap w (fun i j=> B i j*d j)
 have rev : pair w (fun i j=> B i j*d j)=pair w (fun i j=> B i j*d i) := by
  rw [flip];congr 1;funext i j;rw [hs j i]
 have e (i:V) : avg w (fun j=> B i j*d i)=d i*avg w (B i) := by
  simpa only[mul_comm] using con w (B i) (d i)
 have ee : pair w (fun i j=> B i j*d i)≤ L*pair w M := by
  unfold pair;simp only[e];rw [←con]
  apply mono w hw;intro i;exact (mul_le_mul_of_nonneg_left (hL i) (pos w hw (hm i))).trans_eq (mul_comm _ _)
 calc
 _ ≤ pair w (fun i j=> B i j*(d i+d j)) := pmono w hw eq
 _ = 2*pair w (fun i j=> B i j*d i) := by simp only[mul_add,padd,rev];ring
 _ ≤ 2*(L*pair w M) := mul_le_mul_of_nonneg_left ee (by norm_num)
 _ = _ := by ring
end PentagonCharge

namespace PentagonEstimate
open Finset PentagonCharge
noncomputable section
variable {V:Type} [Fintype V]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cavg (w:V→ℝ) (hw:∑i,w i=1) (c:ℝ) : avg w (fun _=> c)=c := by
 unfold avg;rw[←sum_mul,hw,one_mul]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cp (w:V→ℝ)(c:ℝ)(f:V→ V→ℝ) : pair w (fun i j=> c*f i j)=c*pair w f := by
 unfold pair;simp only [con]
/- The factor 2 accounts for a missing edge being charged at either endpoint, not for double-counting directed edge mass. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem improvement (w:V→ℝ) (hw:∀i,0≤ w i) (h1:∑i,w i=1) (B M:V→ V→ℝ)
 (F:V→ V→ V→ℝ) (Q:V→ V→ℝ) (L gap:ℝ) (hp:0< L) (hg:0≤ gap)
 (hB:∀i j,0≤ B i j) (hs:∀i j,B i j=B j i) (hm:∀i j,0≤ M i j)
 (hl:∀i,avg w (B i)≤ L) (hc:∀i j k,B i j*F i j k ≤ B i j*(M i k+M j k))
 (hr:∀i j,B i j ≠ 0 → 2*L*Q i j≤ gap+avg w (F i j)) :
 pair w (fun i j=> B i j*Q i j)-pair w M≤ gap/2 := by
 have p:=charge w B M F L hw hs hm hl hc
 have b: pair w B≤ L := (mono w hw hl).trans_eq (cavg w h1 L)
 have r (i j:V) : 2*L*(B i j*Q i j)≤ gap*B i j+B i j*avg w (F i j) := by
  by_cases z:B i j=0
  · simp [z]
  · have hh:=mul_le_mul_of_nonneg_left (hr i j z) (hB i j)
    linarith only[hh]
 have rr:=pmono w hw r
 rw [cp,padd,cp] at rr
 have bs:=mul_le_mul_of_nonneg_left b hg
 by_contra! no
 have dd:=mul_pos hp (sub_pos.mpr no)
 nlinarith only[rr,p,bs,dd]
omit [Fintype V] in
/- The contribution common to two model neighbourhoods is paid by a genuinely missing graph edge: otherwise those three vertices make a triangle. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem point_charge (G:SimpleGraph V) (ht:G.CliqueFree 3)(E:V→ V→ Prop)(Q:V→ V→ℝ)(hq:∀i j,0≤ Q i j)
 (i j k:V) [DecidableRel G.Adj] [DecidableRel E] :
 let B:ℝ:=if G.Adj i j ∧ ¬E i j then 1 else 0
 let C:ℝ:=if E i k ∧ E j k then min (Q i k) (Q j k) else 0
 let M:=fun a b=> if E a b ∧ ¬G.Adj a b then Q a b else 0
 B*C ≤ B*(M i k+M j k) := by
 classical
 dsimp only
 by_cases e:G.Adj i j ∧ ¬E i j
 · rw[if_pos e,one_mul,one_mul]
   by_cases f:E i k ∧ E j k
   · rw[if_pos f]
     by_cases a:G.Adj i k
     · have no : ¬G.Adj j k := fun b=> ht {i,j,k} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e.1,a,b⟩)
       rw[if_neg (fun p:E i k ∧ ¬G.Adj i k=> p.2 a),if_pos ⟨f.2,no⟩,zero_add]
       exact min_le_right (Q i k) (Q j k)
     · rw[if_pos ⟨f.1,a⟩]
       have non : 0≤(if E j k ∧ ¬G.Adj j k then Q j k else 0) := by split <;> first | exact hq _ _ | exact le_rfl
       exact (min_le_left (Q i k) (Q j k)).trans (le_add_of_nonneg_right non)
   · rw[if_neg f]
     apply add_nonneg
     · split <;> first | exact hq _ _ | exact le_rfl
     · split <;> first | exact hq _ _ | exact le_rfl
 · rw[if_neg e,zero_mul,zero_mul]

end
end PentagonEstimate

namespace PentagonGrouping
open Finset
noncomputable section
open scoped Classical
variable {V K:Type} [Fintype V] [Fintype K]
/- Total mass of a colour, including uneven and empty fibres. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def amount (w:V→ℝ) (c:V→ K) (k:K) : ℝ := by classical exact ∑v,if c v=k then w v else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem group (w:V→ℝ) (c:V→ K)(f:K→ℝ) : (∑v,w v*f (c v))=∑k,amount w c k*f k := by
 classical
 symm;calc
 _ = ∑k,∑v,(if c v=k then w v else 0)*f k := by simp[amount,sum_mul]
 _ = ∑v,∑k,(if c v=k then w v else 0)*f k := sum_comm
 _ = _ := by apply sum_congr rfl;intro v _;simp [ite_mul]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem amount_sum (w:V→ℝ)(c:V→ K) : ∑k,amount w c k=∑v,w v := by
 simpa only[mul_one] using (group w c (fun _=>1)).symm
omit [Fintype K] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem amount_pos (w:V→ℝ)(hw:∀v,0≤ w v)(c:V→ K)(k:K) : 0≤ amount w c k := by
 classical
 unfold amount;apply sum_nonneg;intros;split <;> simp [hw]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pair_group (w:V→ℝ)(c:V→ K)(H:K→ K→ℝ) :
 (∑u,w u*(∑v,w v*H (c u) (c v)))=∑i,amount w c i*(∑j,amount w c j*H i j) := by
 simp_rw [group w c (H _)];exact group w c (fun i=>∑j,amount w c j*H i j)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sum_both (w:V→ℝ)(c:V→ K)(A:K→ Prop) :
 (∑u,if A (c u) then w u else 0) = ∑i,if A i then amount w c i else 0 := by
 classical
 simpa only[mul_ite,mul_one,mul_zero] using group w c (fun j=> if A j then 1 else 0)
/- Only neighbours of a fixed vertex are weighted; their five pairwise cyclic products
count missing model edges because a triangle prohibits any adjacency between them. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def nb (G:SimpleGraph V)(u:V)(w:V→ℝ):V→ℝ := by classical exact fun v=> if G.Adj u v then w v else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def missing (G:SimpleGraph V)(c:V→ K)(E:K→ K→ Prop)(w:V→ℝ) : ℝ := by
 classical
 exact ∑u,∑v,if E (c u) (c v) ∧ ¬G.Adj u v then w u*w v else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem nb_pairs (G:SimpleGraph V) (ht:G.CliqueFree 3) (c:V→ K)(E:K→ K→ Prop)(w:V→ℝ)(hw:∀i,0≤ w i)(u:V) :
 (∑i,∑j,if E i j then amount (nb G u w) c i * amount (nb G u w) c j else 0) ≤ missing G c E w := by
 classical
 have eq:=pair_group (nb G u w) c (fun i j=> if E i j then (1:ℝ) else 0)
 simp only[mul_ite,mul_one,mul_zero,mul_sum] at eq
 rw[←eq];unfold missing;apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
 by_cases e:E (c i) (c j)
 · by_cases hi:G.Adj u i <;> by_cases hj:G.Adj u j
   · have no : ¬G.Adj i j := fun z=>(ht {u,i,j} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hi,hj,z⟩)).elim
     simp [nb,e,hi,hj,no]
   · by_cases h:G.Adj i j <;> simp [nb,e,hi,hj,h,hw,mul_nonneg]
   · by_cases h:G.Adj i j <;> simp [nb,e,hi,hj,h,hw,mul_nonneg]
   · by_cases h:G.Adj i j <;> simp [nb,e,hi,hj,h,hw,mul_nonneg]
 · simp [e]
end
end PentagonGrouping
end

/- Module H14Pent4 -/
section

namespace PentagonGraph
open Finset PentagonRoles PentagonCharge PentagonRoleRate
noncomputable section
open scoped Classical
variable {V:Type} [Fintype V]
/- The expected *ordered* adjacency cost in an actual finite graph. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def cost (G:SimpleGraph V) (w y:V→ℝ):ℝ:=pair w fun i j=> if G.Adj i j then y i*y j else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def sparse (G:SimpleGraph V) (w:V→ℝ):Prop:=∃y:V→ℝ,(∀i,0≤ y i ∧ y i≤1) ∧ avg w y=1/2 ∧ cost G w y≤1/25
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def bnd (G:SimpleGraph V)(c:V→ R) (i j:V):ℝ:=if G.Adj i j ∧ model (c i) (c j)=false then 1 else 0
omit [Fintype V] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma b0 (G:SimpleGraph V)(c:V→ R)(i j:V): 0≤ bnd G c i j:=by unfold bnd;split <;> norm_num
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma model_sym (i j:R):model i j=model j i:=by simp [model,or_comm]
omit [Fintype V] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma bs (G:SimpleGraph V)(c:V→ R)(i j:V):bnd G c i j=bnd G c j i:=by
 unfold bnd;rw[G.adj_comm i j,model_sym (c i) (c j)]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma qpos (x:Wt)(hx:∀i,0< x i)(i j:R):0≤ score x i j := by
 unfold score;rw[←PentagonRoles.moment];apply div_nonneg _ (by norm_num)
 exact sum_nonneg fun k _=> mul_nonneg (occ_box _ (frac_box x hx) k i).1 (occ_box _ (frac_box x hx) k j).1
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma sumavg {A:Type} [Fintype A] (w:V→ℝ)(f:A→ V→ℝ) :
 (∑k,avg w (f k))=avg w (fun v=>∑k,f k v) := by unfold avg;simp_rw[mul_sum];rw[sum_comm]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma sumpair {A:Type} [Fintype A] (w:V→ℝ)(f:A→ V→ V→ℝ):
 (∑k,pair w (f k))=pair w (fun u v=>∑k,f k u v):=by unfold pair;rw[sumavg];simp only[sumavg]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma cost_sum (G:SimpleGraph V)(w:V→ℝ)(c:V→ R)(x:Wt) :
 (∑k:P,cost G w (fun i=> occ (fractions x) k (c i)))=
 10*pair w (fun i j=> if G.Adj i j then score x (c i) (c j) else 0) := by
 unfold cost;rw[sumpair,←PentagonEstimate.cp];congr 1;funext i j
 by_cases e:G.Adj i j
 · simp only[e,if_true,PentagonRoles.moment,score];ring
 · simp [e]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma policies (G:SimpleGraph V)(w:V→ℝ)(c:V→ R)(x:Wt)(hx:∀i,0< x i)(hs:∑i,x i=1)
 (hwgt:PentagonGrouping.amount w c=full x)
 (hh:pair w (fun i j=> if G.Adj i j then score x (c i) (c j) else 0)≤1/25):sparse G w := by
 have sm:=cost_sum G w c x
 have good:∃k:P,cost G w (fun i=> occ (fractions x) k (c i))≤1/25 := by
  by_contra! h
  have t:=sum_lt_sum_of_nonempty (s:=univ) (univ_nonempty : (univ:Finset P).Nonempty) (fun i _=> h i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at t
  linarith only[t,sm,hh]
 obtain ⟨k,hk⟩:=good
 refine ⟨_,fun i=> occ_box _ (frac_box x hx) k (c i),?_,hk⟩
 unfold avg;rw[PentagonGrouping.group w c _,hwgt];exact mass x hx hs k
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma charge_fees (G:SimpleGraph V)(ht:G.CliqueFree 3)(w:V→ℝ)(hw:∀i,0≤ w i)(h1:∑i,w i=1)(c:V→ R)
 (x:Wt)(hx:∀i,0< x i)(htot:∑i,x i=1)(hwgt:PentagonGrouping.amount w c=full x)
 (hb:∀i,avg w (bnd G c i)≤1/51):sparse G w := by
 let Q:=fun i j=> score x (c i) (c j)
 let E:=fun i j=> model (c i) (c j)=true
 let M:=fun i j=> if E i j ∧ ¬G.Adj i j then Q i j else 0
 let F:=fun i j k=> common x (c i) (c j) (c k)
 let I:=fun i j=> if E i j then Q i j else 0
 let A:=fun i j=> if G.Adj i j then Q i j else 0
 have hp (i j:V):0≤ M i j:=by dsimp only[M];split <;> first | exact qpos x hx _ _ | exact le_rfl
 have point (i j k:V):bnd G c i j*F i j k≤ bnd G c i j*(M i k+M j k):=by
  simpa only[bnd,F,common,M,E,Q,Bool.and_eq_true,Bool.not_eq_true] using
    PentagonEstimate.point_charge G ht E Q (fun _ _=> qpos x hx _ _) i j k
 have hfee (i j:V)(bad:bnd G c i j≠0):2*(1/51)*Q i j≤ gap x+avg w (F i j):=by
  have e:model (c i) (c j)=false := by
   by_contra hn
   simp [bnd,hn] at bad
  have gr:avg w (F i j)=∑k,full x k*common x (c i) (c j) k := by unfold avg;dsimp only [F];rw[PentagonGrouping.group w c _,hwgt]
  rw[gr];simpa only[div_eq_mul_inv,one_mul] using threshold x hx htot (c i) (c j) e
 have imp:=PentagonEstimate.improvement w hw h1 (bnd G c) M F Q (1/51) (gap x) (by norm_num)
   (PentagonCoordinate.gap_nonneg x htot) (b0 G c) (bs G c) hp hb point hfee
 have account (i j:V):A i j+M i j=I i j+bnd G c i j*Q i j := by
  dsimp only[A,M,I,bnd,E];by_cases h:model (c i) (c j) = true <;> by_cases g:G.Adj i j <;> simp [h,g,Bool.eq_false_iff]
 have av : pair w A+pair w M=pair w I+pair w (fun i j=> bnd G c i j*Q i j) := by
  rw[←padd,←padd];congr 1;funext i j;exact account i j
 have id:pair w I=PentagonCoordinate.ideal x := by
  unfold pair avg;dsimp only[I,E,Q];rw[PentagonGrouping.pair_group w c (fun i j=> if model i j=true then score x i j else 0),hwgt];rfl
 have ee:=PentagonCoordinate.expected x hx htot
 apply policies G w c x hx htot hwgt
 change pair w A≤1/25
 linarith only[imp,av,id,ee]
end
end PentagonGraph

namespace PentagonHeavy
open Finset PentagonRoles PentagonGraph PentagonCharge
noncomputable section
open scoped Classical
variable {V:Type} [Fintype V]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem ne2 (t:R):t≠t+2:=by fin_cases t <;> decide
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem anti (t i j:R)(e:i=t ∨ i=t+2)(f:j=t ∨ j=t+2):model i j=false:=by
 exact (show ∀ t i j:R,(i=t ∨ i=t+2)→(j=t ∨ j=t+2)→ model i j=false from by decide) t i j e f
/- A heavy independent model-pair needs no division by a zero pivot. The same choice
works with either a global edge-deletion budget or a pointwise error-degree budget. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem select (G:SimpleGraph V)(w:V→ℝ)(hw:∀i,0≤ w i)(c:V→ R)(t:R)
 (h:1/2≤ PentagonGrouping.amount w c t+PentagonGrouping.amount w c (t+2)) :
 ∃y:V→ℝ,(∀i,0≤ y i ∧ y i≤1) ∧avg w y=1/2 ∧cost G w y≤ pair w (bnd G c) ∧
  (∀L:ℝ,(∀i,avg w (bnd G c i)≤ L)→ cost G w y≤ L/2) := by
 let d:=fun i=> if c i=t ∨ c i=t+2 then (1:ℝ) else 0
 let m:=PentagonGrouping.amount w c t+PentagonGrouping.amount w c (t+2)
 have hm:0< m:=lt_of_lt_of_le (by norm_num) h
 have he (i:V):w i*d i=(if c i=t then w i else 0)+(if c i=t+2 then w i else 0):=by
  dsimp only[d];by_cases a:c i=t
  · have no:c i≠t+2:=fun e=> ne2 t (a.symm.trans e)
    rw[if_pos (Or.inl a),if_pos a,if_neg no,mul_one,add_zero]
  · by_cases b:c i=t+2
    · rw[if_pos (Or.inr b),if_neg a,if_pos b,mul_one,zero_add]
    · rw[if_neg (not_or.mpr ⟨a,b⟩),if_neg a,if_neg b,mul_zero,add_zero]
 have av : avg w d=m := by
  unfold avg;simp only[he,sum_add_distrib];unfold m PentagonGrouping.amount
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> split <;> simp_all
 let k:ℝ:=(1/2)/m
 have hk0:0≤ k:=div_nonneg (by norm_num) hm.le
 have hk1:k≤1:=(div_le_one hm).mpr h
 let y:=fun i=> k*d i
 have box (i:V):0≤ y i ∧ y i≤1:=by
  dsimp only [y,d];split
  · simpa only[mul_one] using (show 0≤ k ∧ k≤1 from ⟨hk0,hk1⟩)
  · norm_num
 have sm : avg w y=1/2 := by change avg w (fun i=> k*d i)=1/2;rw[con,av];dsimp[k];field_simp
 have bp (i j:V):(if G.Adj i j then y i*y j else 0)≤ y i*bnd G c i j:=by
  by_cases a:c i=t∨c i=t+2 <;> by_cases b:c j=t∨c j=t+2
  · have ne:=anti t _ _ a b
    by_cases e:G.Adj i j
    · simp only[e,bnd,ne,true_and,if_true,mul_one];exact mul_le_of_le_one_right (box i).1 (box j).2
    · simp [e,bnd]
  · have z:y j=0:=by simp [y,d,b]
    simp only[z,mul_zero,ite_self]
    exact mul_nonneg (box i).1 (b0 G c i j)
  · have z:y i=0:=by simp [y,d,a]
    simp[z]
  · have z:y i=0:=by simp [y,d,a]
    simp[z]
 refine ⟨y,box,sm,?_,?_⟩
 · exact pmono w hw fun i j=>(bp i j).trans (mul_le_of_le_one_left (b0 G c i j) (box i).2)
 · intro L hl
   have e:=pmono w hw bp
   have bound:pair w (fun i j=> y i*bnd G c i j)≤ L/2:=by
    unfold pair;simp only[con];calc
     _ ≤ avg w (fun i=> L*y i) := mono w hw fun i=>(mul_le_mul_of_nonneg_left (hl i) (box i).1).trans_eq (mul_comm _ _)
     _ = L/2 := by rw[con,sm];ring
   exact e.trans bound

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem local_sparse (G:SimpleGraph V)(ht:G.CliqueFree 3)(w:V→ℝ)(hw:∀i,0≤ w i)(h1:∑i,w i=1)(c:V→ R)
 (hb:∀i,avg w (bnd G c i)≤1/51):sparse G w := by
 let v:=PentagonGrouping.amount w c
 by_cases e:∃t:R,1/2≤ v t+v (t+2)
 · obtain ⟨t,h⟩:=e;obtain ⟨y,box,sm,_,hy⟩:=select G w hw c t h
   exact ⟨y,box,sm,(hy _ hb).trans (by norm_num)⟩
 · push Not at e
   have s:∑j,v j=1:=(PentagonGrouping.amount_sum w c).trans h1
   let x:=PentagonCoordinate.margin v
   have pos (j:R):0< x j:=by dsimp[x,PentagonCoordinate.margin];linarith only[e j]
   have tt:=PentagonCoordinate.normalize v s
   exact charge_fees G ht w hw h1 c x pos tt.1 tt.2.symm hb
end
end PentagonHeavy
end

/- Module H14Pent5 -/
section

namespace PentagonFee
open Finset PentagonRoles PentagonRoleRate
noncomputable section
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem scalar (a b:ℝ)(h:0≤ a)(h2:a≤1)(h3:0≤ b)(h4:b≤1):
 2*a^2-2*a+5≤5 ∧ a-b+3≤5 ∧ -a+b+3≤5 := by
 have k:=mul_nonneg h (sub_nonneg.mpr h2);constructor <;> first | nlinarith only[k] | constructor <;> linarith
/- In a bad role pair, the expected occupancy of its edge is at most one half. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem bad_upper (x:Wt)(hx:∀i,0< x i)(i j:R)(e:model i j=false):score x i j≤1/2 := by
 have lo (i:R):=frac_box x hx i
 fin_cases i <;> fin_cases j
 · change (2*(fractions x 0)^2-2*(fractions x 0)+5)/10≤1/2
   have r:=scalar (fractions x 0) (fractions x 0) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · exact Bool.noConfusion (show true=false from e)
 · change (-(fractions x 0)+(fractions x 2)+3)/10≤1/2
   have r:=scalar (fractions x 0) (fractions x 2) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · change ((fractions x 0)-(fractions x 3)+3)/10≤1/2
   have r:=scalar (fractions x 0) (fractions x 3) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · exact Bool.noConfusion (show true=false from e)
 · exact Bool.noConfusion (show true=false from e)
 · change (2*(fractions x 1)^2-2*(fractions x 1)+5)/10≤1/2
   have r:=scalar (fractions x 1) (fractions x 1) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · exact Bool.noConfusion (show true=false from e)
 · change (-(fractions x 1)+(fractions x 3)+3)/10≤1/2
   have r:=scalar (fractions x 1) (fractions x 3) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · change ((fractions x 1)-(fractions x 4)+3)/10≤1/2
   have r:=scalar (fractions x 1) (fractions x 4) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · change (-(fractions x 0)+(fractions x 2)+3)/10≤1/2
   have r:=scalar (fractions x 0) (fractions x 2) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · exact Bool.noConfusion (show true=false from e)
 · change (2*(fractions x 2)^2-2*(fractions x 2)+5)/10≤1/2
   have r:=scalar (fractions x 2) (fractions x 2) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · exact Bool.noConfusion (show true=false from e)
 · change (-(fractions x 2)+(fractions x 4)+3)/10≤1/2
   have r:=scalar (fractions x 2) (fractions x 4) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · change ((fractions x 0)-(fractions x 3)+3)/10≤1/2
   have r:=scalar (fractions x 0) (fractions x 3) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · change (-(fractions x 1)+(fractions x 3)+3)/10≤1/2
   have r:=scalar (fractions x 1) (fractions x 3) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · exact Bool.noConfusion (show true=false from e)
 · change (2*(fractions x 3)^2-2*(fractions x 3)+5)/10≤1/2
   have r:=scalar (fractions x 3) (fractions x 3) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · exact Bool.noConfusion (show true=false from e)
 · exact Bool.noConfusion (show true=false from e)
 · change ((fractions x 1)-(fractions x 4)+3)/10≤1/2
   have r:=scalar (fractions x 1) (fractions x 4) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · change (-(fractions x 2)+(fractions x 4)+3)/10≤1/2
   have r:=scalar (fractions x 2) (fractions x 4) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · exact Bool.noConfusion (show true=false from e)
 · change (2*(fractions x 4)^2-2*(fractions x 4)+5)/10≤1/2
   have r:=scalar (fractions x 4) (fractions x 4) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
/- A tiny variance forces all adjacent role-pair charges above 1/12, uniformly. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem model_lower (x:Wt)(hx:∀i,0< x i)(hs:∑i,x i=1)(hg:gap x≤1/20000)(i j:R)(h:model i j=true):1/12≤ score x i j:=by
 have tm:((x 0)+((x 1)+((x 2)+((x 3)+((x 4)+0)))))=1:=by rw[Fin.sum_univ_five] at hs;linarith only[hs]
 have vs : (∑t,(x t-1/5)^2)=10*gap x := by unfold gap;rw[Fin.sum_univ_five,Fin.sum_univ_five];nlinarith only[tm]
 have box (t:R):1/6≤ x t ∧ x t≤7/30 := by
  have st:=single_le_sum (f:=fun a:R=>(x a-1/5)^2) (fun a _=> sq_nonneg _) (mem_univ t)
  rw[vs] at st
  constructor
  · by_contra! no;have z:=mul_pos (sub_pos.mpr no) (show 0<7/30-x t by linarith);nlinarith only [z,st,hg]
  · by_contra! no;have z:=mul_pos (sub_pos.mpr no) (show 0< x t-1/6 by linarith);nlinarith only [z,st,hg]
 have uf (t:R):5/12≤ fractions x t ∧ fractions x t≤7/12:=by
  fin_cases t
  · change 5/12≤(x 1)/((x 1)+(x 2)) ∧ (x 1)/((x 1)+(x 2))≤7/12
    have zz:0<((x 1)+(x 2)):=add_pos (hx _) (hx _)
    rw[le_div_iff₀ zz,div_le_iff₀ zz];constructor <;> linarith only[(box 1).1,(box 1).2,(box 2).1,(box 2).2]
  · change 5/12≤(x 2)/((x 2)+(x 3)) ∧ (x 2)/((x 2)+(x 3))≤7/12
    have zz:0<((x 2)+(x 3)):=add_pos (hx _) (hx _)
    rw[le_div_iff₀ zz,div_le_iff₀ zz];constructor <;> linarith only[(box 2).1,(box 2).2,(box 3).1,(box 3).2]
  · change 5/12≤(x 3)/((x 3)+(x 4)) ∧ (x 3)/((x 3)+(x 4))≤7/12
    have zz:0<((x 3)+(x 4)):=add_pos (hx _) (hx _)
    rw[le_div_iff₀ zz,div_le_iff₀ zz];constructor <;> linarith only[(box 3).1,(box 3).2,(box 4).1,(box 4).2]
  · change 5/12≤(x 4)/((x 0)+(x 4)) ∧ (x 4)/((x 0)+(x 4))≤7/12
    have zz:0<((x 0)+(x 4)):=add_pos (hx _) (hx _)
    rw[le_div_iff₀ zz,div_le_iff₀ zz];constructor <;> linarith only[(box 4).1,(box 4).2,(box 0).1,(box 0).2]
  · change 5/12≤(x 0)/((x 0)+(x 1)) ∧ (x 0)/((x 0)+(x 1))≤7/12
    have zz:0<((x 0)+(x 1)):=add_pos (hx _) (hx _)
    rw[le_div_iff₀ zz,div_le_iff₀ zz];constructor <;> linarith only[(box 0).1,(box 0).2,(box 1).1,(box 1).2]
 fin_cases i <;> fin_cases j
 · exact Bool.noConfusion (show false=true from h)
 · change 1/12≤((fractions x 0)-(fractions x 1)+1)/10;linarith only[(uf 0).1,(uf 0).2,(uf 1).1,(uf 1).2]
 · exact Bool.noConfusion (show false=true from h)
 · exact Bool.noConfusion (show false=true from h)
 · change 1/12≤(-(fractions x 0)+(fractions x 4)+1)/10;linarith only[(uf 0).1,(uf 0).2,(uf 4).1,(uf 4).2]
 · change 1/12≤((fractions x 0)-(fractions x 1)+1)/10;linarith only[(uf 0).1,(uf 0).2,(uf 1).1,(uf 1).2]
 · exact Bool.noConfusion (show false=true from h)
 · change 1/12≤((fractions x 1)-(fractions x 2)+1)/10;linarith only[(uf 1).1,(uf 1).2,(uf 2).1,(uf 2).2]
 · exact Bool.noConfusion (show false=true from h)
 · exact Bool.noConfusion (show false=true from h)
 · exact Bool.noConfusion (show false=true from h)
 · change 1/12≤((fractions x 1)-(fractions x 2)+1)/10;linarith only[(uf 1).1,(uf 1).2,(uf 2).1,(uf 2).2]
 · exact Bool.noConfusion (show false=true from h)
 · change 1/12≤((fractions x 2)-(fractions x 3)+1)/10;linarith only[(uf 2).1,(uf 2).2,(uf 3).1,(uf 3).2]
 · exact Bool.noConfusion (show false=true from h)
 · exact Bool.noConfusion (show false=true from h)
 · exact Bool.noConfusion (show false=true from h)
 · change 1/12≤((fractions x 2)-(fractions x 3)+1)/10;linarith only[(uf 2).1,(uf 2).2,(uf 3).1,(uf 3).2]
 · exact Bool.noConfusion (show false=true from h)
 · change 1/12≤((fractions x 3)-(fractions x 4)+1)/10;linarith only[(uf 3).1,(uf 3).2,(uf 4).1,(uf 4).2]
 · change 1/12≤(-(fractions x 0)+(fractions x 4)+1)/10;linarith only[(uf 0).1,(uf 0).2,(uf 4).1,(uf 4).2]
 · exact Bool.noConfusion (show false=true from h)
 · exact Bool.noConfusion (show false=true from h)
 · change 1/12≤((fractions x 3)-(fractions x 4)+1)/10;linarith only[(uf 3).1,(uf 3).2,(uf 4).1,(uf 4).2]
 · exact Bool.noConfusion (show false=true from h)
end
end PentagonFee

namespace PentagonCover
/- Sharp weighted vertex-cover constant of C5, used after placing the largest
independent pair into roles 0,2 and reflecting so A≥ B. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sharp (u v T A B : ℝ) (ht:0≤ T) (hb:0≤ B) (hAB:B≤ A) (hub:B≤ u) (hva:A≤ v) (huv:T+A≤ u+v) :
 5*(T+A+B)^2 ≤ 9*(u*(T+B)+v*(T+A)+A*B) := by
 by_cases h:T≤ B
 · have e:=mul_nonneg (sub_nonneg.mpr hAB) (show 0≤2*A+B by linarith)
   have b:=mul_nonneg (sub_nonneg.mpr h) (show 0≤ A+B+5*(B+T) by linarith)
   nlinarith only [e,b,mul_nonneg (sub_nonneg.mpr hub) (show 0≤ T+B by linarith),mul_nonneg (sub_nonneg.mpr hva) (show 0≤ T+A by linarith)]
 · have t:0≤ T-B:=by linarith
   have c:0≤ A-B:=sub_nonneg.mpr hAB
   have base:=mul_nonneg (sub_nonneg.mpr huv) (show 0≤ T+B by linarith)
   nlinarith only [base,mul_nonneg (sub_nonneg.mpr hva) c,mul_nonneg hb (add_nonneg t c),sq_nonneg ((T-B)-(A-B)),sq_nonneg (T-B),sq_nonneg (A-B),mul_nonneg t c]
end PentagonCover

namespace PentagonCover
open Finset
/- The five possible model roles: at least one of their two neighbour-role sets
leaves at most (3/√5) times the square root of the total cyclic cross-weight. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem best_role (a b c d e : ℝ) (ha:0≤ a) (hb:0≤ b) (hc:0≤ c) (hd:0≤ d) (he:0≤ e) :
 ∃ j:Fin 5, 5*(![a+c+d,b+d+e,c+e+a,d+a+b,e+b+c] j)^2≤9*(a*b+b*c+c*d+d*e+e*a) := by
 let u:Fin 5→ℝ:=![a+c,b+d,c+e,d+a,e+b]
 obtain ⟨i,_,hm⟩:=Finset.exists_max_image (univ:Finset (Fin 5)) u univ_nonempty
 fin_cases i
 · refine ⟨1,?_⟩
   change 5*(b+d+e)^2≤9*(a*b+b*c+c*d+d*e+e*a)
   have m1:=hm (1:Fin 5) (mem_univ _)
   change b+d≤ a+c at m1
   have m2:=hm (2:Fin 5) (mem_univ _)
   change c+e≤ a+c at m2
   have m3:=hm (3:Fin 5) (mem_univ _)
   change d+a≤ a+c at m3
   have m4:=hm (4:Fin 5) (mem_univ _)
   change e+b≤ a+c at m4
   by_cases hh:e≤ d
   · have hh0:=sharp a c b d e hb he hh (by linarith only[m2]) (by linarith only[m3]) (by linarith only[m1])
     nlinarith only[hh0]
   · have hh0:=sharp c a b e d hb hd (le_of_not_ge hh) (by linarith only[m3]) (by linarith only[m2]) (by linarith only[m4])
     nlinarith only[hh0]
 · refine ⟨2,?_⟩
   change 5*(c+e+a)^2≤9*(a*b+b*c+c*d+d*e+e*a)
   have m1:=hm (2:Fin 5) (mem_univ _)
   change c+e≤ b+d at m1
   have m2:=hm (3:Fin 5) (mem_univ _)
   change d+a≤ b+d at m2
   have m3:=hm (4:Fin 5) (mem_univ _)
   change e+b≤ b+d at m3
   have m4:=hm (0:Fin 5) (mem_univ _)
   change a+c≤ b+d at m4
   by_cases hh:a≤ e
   · have hh0:=sharp b d c e a hc ha hh (by linarith only[m2]) (by linarith only[m3]) (by linarith only[m1])
     nlinarith only[hh0]
   · have hh0:=sharp d b c a e hc he (le_of_not_ge hh) (by linarith only[m3]) (by linarith only[m2]) (by linarith only[m4])
     nlinarith only[hh0]
 · refine ⟨3,?_⟩
   change 5*(d+a+b)^2≤9*(a*b+b*c+c*d+d*e+e*a)
   have m1:=hm (3:Fin 5) (mem_univ _)
   change d+a≤ c+e at m1
   have m2:=hm (4:Fin 5) (mem_univ _)
   change e+b≤ c+e at m2
   have m3:=hm (0:Fin 5) (mem_univ _)
   change a+c≤ c+e at m3
   have m4:=hm (1:Fin 5) (mem_univ _)
   change b+d≤ c+e at m4
   by_cases hh:b≤ a
   · have hh0:=sharp c e d a b hd hb hh (by linarith only[m2]) (by linarith only[m3]) (by linarith only[m1])
     nlinarith only[hh0]
   · have hh0:=sharp e c d b a hd ha (le_of_not_ge hh) (by linarith only[m3]) (by linarith only[m2]) (by linarith only[m4])
     nlinarith only[hh0]
 · refine ⟨4,?_⟩
   change 5*(e+b+c)^2≤9*(a*b+b*c+c*d+d*e+e*a)
   have m1:=hm (4:Fin 5) (mem_univ _)
   change e+b≤ d+a at m1
   have m2:=hm (0:Fin 5) (mem_univ _)
   change a+c≤ d+a at m2
   have m3:=hm (1:Fin 5) (mem_univ _)
   change b+d≤ d+a at m3
   have m4:=hm (2:Fin 5) (mem_univ _)
   change c+e≤ d+a at m4
   by_cases hh:c≤ b
   · have hh0:=sharp d a e b c he hc hh (by linarith only[m2]) (by linarith only[m3]) (by linarith only[m1])
     nlinarith only[hh0]
   · have hh0:=sharp a d e c b he hb (le_of_not_ge hh) (by linarith only[m3]) (by linarith only[m2]) (by linarith only[m4])
     nlinarith only[hh0]
 · refine ⟨0,?_⟩
   change 5*(a+c+d)^2≤9*(a*b+b*c+c*d+d*e+e*a)
   have m1:=hm (0:Fin 5) (mem_univ _)
   change a+c≤ e+b at m1
   have m2:=hm (1:Fin 5) (mem_univ _)
   change b+d≤ e+b at m2
   have m3:=hm (2:Fin 5) (mem_univ _)
   change c+e≤ e+b at m3
   have m4:=hm (3:Fin 5) (mem_univ _)
   change d+a≤ e+b at m4
   by_cases hh:d≤ c
   · have hh0:=sharp e b a c d ha hd hh (by linarith only[m2]) (by linarith only[m3]) (by linarith only[m1])
     nlinarith only[hh0]
   · have hh0:=sharp b e a d c ha hc (le_of_not_ge hh) (by linarith only[m3]) (by linarith only[m2]) (by linarith only[m4])
     nlinarith only[hh0]
end PentagonCover
end

/- Module H14Pent6 -/
section

namespace PentagonRecolour
open Finset
noncomputable section
variable {V K : Type} [Fintype V]
/- Error degree for a proposed colour t of u against the current colours of its neighbours. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def err (G:SimpleGraph V) (E:K→ K→ Prop) (w:V→ℝ) (c:V→ K) (u:V) (t:K) : ℝ := by
 classical
 exact ∑v,if G.Adj u v ∧ ¬E t (c v) then w v else 0
/- Reassign only vertices above the defect threshold. A local best-fit colour against
the *old* neighbourhood always suffices; no mutually consistent choice is required. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem edit_to_degree (G:SimpleGraph V) (E:K→ K→ Prop) (w:V→ℝ) (hw:∀i,0≤ w i) (c:V→ K)
 (R e:ℝ) (hR:0< R) (cover:∀u,∃t,err G E w c u t≤ R) (hm:(∑u,w u*err G E w c u (c u))≤2*e) :
 ∃t:V→ K,∀u,err G E w t u (t u)≤ R+(2*e)/R := by
 classical
 let D:=fun u=> err G E w c u (c u)
 let H:=fun u=> R< D u
 let T:=∑u,if H u then w u else 0
 let t:=fun u=> if H u then (cover u).choose else c u
 have hd (u:V):0≤ D u:=by dsimp[D,err];apply sum_nonneg;intros;split <;> simp[hw]
 have av:T*R≤2*e:=by
  refine le_trans ?_ hm;unfold T;rw[sum_mul];apply sum_le_sum;intro u _
  by_cases h:H u
  · simp only[h,if_true];exact mul_le_mul_of_nonneg_left (le_of_lt h) (hw u)
  · simp only[h,if_false,zero_mul];exact mul_nonneg (hw u) (hd u)
 have hT:T≤2*e/R:=(le_div_iff₀ hR).mpr av
 refine ⟨t,fun u=>?_⟩
 have pre:err G E w c u (t u)≤ R:=by
  by_cases h:H u
  · simpa only[t,h,if_true] using (cover u).choose_spec
  · simpa only[t,h,if_false] using (le_of_not_gt h)
 have diff:err G E w t u (t u)≤ err G E w c u (t u)+T := by
  unfold err T;rw[←sum_add_distrib];apply sum_le_sum;intro v _
  by_cases hh:H v
  · simp only[hh,if_true];split <;> split <;> linarith only[hw v]
  · have eq:t v=c v:=by simp [t,hh]
    simp [hh,eq]
 linarith only [diff,pre,hT]
/- Final exact conversion of global edit mass to the local maximum error degree. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem constant (e R : ℝ) (he:e≤1/40000) (h:0< R) (hr:5*R^2=54*e) : R+2*e/R≤1/51 := by
 have eq : R+2*e/R = (32/27:ℝ)*R := by field_simp; nlinarith only[hr]
 rw[eq]; by_contra! hbad
 have q : 0< (32/27*R-1/51)*(32/27*R+1/51) := mul_pos (sub_pos.mpr hbad) (by linarith)
 nlinarith only[he,hr,q]
end
end PentagonRecolour

namespace PentagonBestFit
open Finset PentagonRoles
noncomputable section
open scoped Classical
variable {V:Type} [Fintype V]
/- Against the original assignment each vertex has a cyclic role whose uncovered
neighbour mass is at most the sharp weighted pentagon-cover radius. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem fit (G:SimpleGraph V)(ht:G.CliqueFree 3)(w:V→ℝ)(hw:∀i,0≤ w i)(c:V→ R)(u:V):
 ∃t:R,10*(PentagonRecolour.err G (fun i j:R=> model i j=true) w c u t)^2≤
 9*PentagonGrouping.missing G c (fun i j:R=> model i j=true) w := by
 let a:=PentagonGrouping.amount (PentagonGrouping.nb G u w) c
 have hp (i:R):0≤ a i:=by
  apply PentagonGrouping.amount_pos;intro v;dsimp only[PentagonGrouping.nb];split <;> first | exact hw _ | exact le_rfl
 let edge:=a 0*a 1+a 1*a 2+a 2*a 3+a 3*a 4+a 4*a 0
 have box := PentagonGrouping.nb_pairs G ht c (fun i j:R=> model i j=true) w hw u
 have edges:2*edge≤ PentagonGrouping.missing G c (fun i j:R=> model i j=true) w := by
  calc
   2*edge = ∑ i:R,∑j:R,if model i j=true then a i*a j else 0 := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    change 2*edge=(0+(a 0*a 1+(0+(0+(a 0*a 4+0)))))+((a 1*a 0+(0+(a 1*a 2+(0+(0+0)))))+((0+(a 2*a 1+(0+(a 2*a 3+(0+0)))))+((0+(0+(a 3*a 2+(0+(a 3*a 4+0)))))+((a 4*a 0+(0+(0+(a 4*a 3+(0+0)))))+0))))
    dsimp[edge];ring
   _ ≤ _ := by
    refine le_trans (le_of_eq ?_) box
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    by_cases h:model i j=true <;> simp [h,a]
 have rows (t:R):PentagonRecolour.err G (fun i j:R=> model i j=true) w c u t =
  ∑j:R,if ¬model t j=true then a j else 0 := by
  have q:=PentagonGrouping.sum_both (PentagonGrouping.nb G u w) c (fun j=>¬model t j=true)
  calc
   _ = ∑v,@ite ℝ (¬model t (c v)=true) (Classical.propDecidable _) (PentagonGrouping.nb G u w v) 0 := by
    unfold PentagonRecolour.err
    apply sum_congr rfl;intro v _
    by_cases g:G.Adj u v <;> by_cases e:model t (c v)=true <;> simp [PentagonGrouping.nb,g,e]
   _ = ∑j:R,@ite ℝ (¬model t j=true) (Classical.propDecidable _) (PentagonGrouping.amount (PentagonGrouping.nb G u w) c j) 0 := q
   _ = _ := by
    apply sum_congr rfl;intro j _
    by_cases h:¬model t j=true
    · rw[if_pos h,if_pos h]
    · rw[if_neg h,if_neg h]
 have rr:=PentagonCover.best_role (a 0) (a 1) (a 2) (a 3) (a 4) (hp _) (hp _) (hp _) (hp _) (hp _)
 obtain ⟨t,h⟩:=rr;refine ⟨t,?_⟩;rw[rows]
 have tb:(∑j:R,if ¬model t j=true then a j else 0)=
  ![a 0+a 2+a 3,a 1+a 3+a 4,a 2+a 4+a 0,a 3+a 0+a 1,a 4+a 1+a 2] t := by
  fin_cases t
  · simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change (a 0+(0+(a 2+(a 3+(0+0)))))=a 0+a 2+a 3
    ring
  · simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change (0+(a 1+(0+(a 3+(a 4+0)))))=a 1+a 3+a 4
    ring
  · simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change (a 0+(0+(a 2+(0+(a 4+0)))))=a 2+a 4+a 0
    ring
  · simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change (a 0+(a 1+(0+(a 3+(0+0)))))=a 3+a 0+a 1
    ring
  · simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change (0+(a 1+(a 2+(0+(a 4+0)))))=a 4+a 1+a 2
    ring
 rw[tb];unfold edge at edges;nlinarith only[h,edges]
end
end PentagonBestFit

namespace PentagonGlobal
open Finset PentagonRoles PentagonGraph PentagonCharge PentagonRoleRate
noncomputable section
open scoped Classical
variable {V:Type} [Fintype V]
/- The undiscounted ordered mass of model adjacencies missing in G, expressed as a double integral. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem missing_pair (G:SimpleGraph V)(w:V→ℝ)(c:V→ R):
 PentagonGrouping.missing G c (fun i j:R=> model i j=true) w=
 pair w (fun i j=> if model (c i) (c j)=true ∧ ¬G.Adj i j then (1:ℝ) else 0):=by
 unfold PentagonGrouping.missing pair avg;simp only[mul_ite,mul_one,mul_zero,mul_sum]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 by_cases g:model (c i) (c j)=true ∧ ¬G.Adj i j <;> simp [g]
/- A vertex's old weighted error degree or any new one has exactly the same normalization as the ordered edge-deletion budget. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem err_eq (G:SimpleGraph V)(w:V→ℝ)(c:V→ R)(i:V):
 PentagonRecolour.err G (fun i j:R=> model i j=true) w c i (c i)=avg w (bnd G c i) := by
 unfold PentagonRecolour.err avg bnd;simp only [mul_ite,mul_one,mul_zero,Bool.not_eq_true]
/- Main weighted theorem: a bounded total weight of deleted edges is sufficient; neither local concentration nor the number of absent model edges is assumed. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem of_deletions (G:SimpleGraph V)(ht:G.CliqueFree 3)(w:V→ℝ)(hw:∀i,0≤ w i)(h1:∑i,w i=1)(c:V→ R)
 (hed:pair w (bnd G c)≤1/20000):sparse G w := by
 by_contra no
 let e:=pair w (bnd G c)/2
 have he:e≤1/40000:=by dsimp[e];linarith only [hed]
 let v:=PentagonGrouping.amount w c
 by_cases hv:∃t:R,1/2≤ v t+v (t+2)
 · obtain ⟨t,h⟩:=hv;obtain ⟨y,box,sm,hk,_⟩:=PentagonHeavy.select G w hw c t h
   exact no ⟨y,box,sm,hk.trans (hed.trans (by norm_num))⟩
 push Not at hv
 let x:=PentagonCoordinate.margin v
 have hx (i:R):0< x i:=by dsimp[x,PentagonCoordinate.margin];linarith only[hv i]
 have vt:∑j,v j=1:=(PentagonGrouping.amount_sum w c).trans h1
 obtain ⟨hs,xt⟩:=PentagonCoordinate.normalize v vt
 have hwgt:PentagonGrouping.amount w c=full x:=xt.symm
 let E:=fun i j:R=> model i j=true
 let Q:=fun i j=> score x (c i) (c j)
 let M:=fun i j=> if E (c i) (c j) ∧ ¬G.Adj i j then Q i j else 0
 let m:=PentagonGrouping.missing G c E w
 let A:=fun i j=> if G.Adj i j then Q i j else 0
 let I:=fun i j=> if E (c i) (c j) then Q i j else 0
 have bad : 1/25< pair w A := lt_of_not_ge (fun z=> no (policies G w c x hx hs hwgt z))
 have agg : pair w A+pair w M=PentagonCoordinate.ideal x+pair w (fun i j=> bnd G c i j*Q i j):=by
  have p:pair w I=PentagonCoordinate.ideal x:=by unfold pair avg;dsimp only[I,E,Q];rw[PentagonGrouping.pair_group w c (fun i j=> if model i j=true then score x i j else 0),hwgt];rfl
  rw[←p,←padd,←padd];congr 1;funext i j;dsimp only[A,M,I,E,bnd];by_cases h:model (c i) (c j)=true <;> by_cases g:G.Adj i j <;> simp [g,h,Bool.eq_false_iff]
 have qb:pair w (fun i j=> bnd G c i j*Q i j)≤ e:=by
  have h (i j:V):bnd G c i j*Q i j≤(1/2)*bnd G c i j:=by
   by_cases e:G.Adj i j ∧ model (c i) (c j)=false
   · have z:bnd G c i j=1:=if_pos e
     rw[z,one_mul,mul_one];exact PentagonFee.bad_upper x hx (c i) (c j) e.2
   · simp [bnd,e]
  have t:=pmono w hw h;rw[PentagonEstimate.cp] at t;dsimp[e];linarith only[t]
 have posM:0≤ pair w M:=by apply pos w hw;intro i;apply pos w hw;intro j;dsimp only[M];split <;> first | exact qpos x hx _ _ | exact le_rfl
 have ee:=PentagonCoordinate.expected x hx hs
 have gapNN:=PentagonCoordinate.gap_nonneg x hs
 have pg:gap x<2*e:=by linarith only[bad,agg,ee,qb,posM]
 have ep:0< e:=by linarith only[pg,gapNN]
 have fee:(1/12)*m≤ pair w M:=by
  dsimp only[m,E];rw[missing_pair,←PentagonEstimate.cp];apply pmono w hw;intro i j
  change (1/12)*(if E (c i) (c j) ∧ ¬G.Adj i j then 1 else 0)≤ M i j
  by_cases g:E (c i) (c j) ∧ ¬G.Adj i j
  · have qm:M i j=Q i j:=if_pos g
    rw[qm,if_pos g,mul_one];exact PentagonFee.model_lower x hx hs (by linarith only[he,pg]) _ _ g.1
  · simp [M,g]
 have mb:m<12*e:=by linarith only[bad,agg,ee,qb,fee,gapNN]
 let R0:=Real.sqrt (54*e/5)
 have Rp:0< R0:=Real.sqrt_pos.mpr (by positivity)
 have Rs:5*R0^2=54*e:=by dsimp[R0];rw[Real.sq_sqrt (by positivity)];ring
 have cover (u:V):∃t:R,PentagonRecolour.err G E w c u t≤ R0:=by
  obtain ⟨t,h⟩:=PentagonBestFit.fit G ht w hw c u;refine ⟨t,?_⟩
  change 10*(PentagonRecolour.err G E w c u t)^2≤9*m at h
  by_contra! hbad
  have zz:=mul_pos (sub_pos.mpr hbad) (show 0< PentagonRecolour.err G E w c u t+R0 by linarith)
  nlinarith only[h,mb,Rs,zz]
 have ht0:(∑i,w i*PentagonRecolour.err G E w c i (c i))≤2*e := by
  dsimp only[E];simp only[err_eq];change pair w (bnd G c)≤2*(pair w (bnd G c)/2);linarith
 obtain ⟨t,ht⟩:=PentagonRecolour.edit_to_degree G E w hw c R0 e Rp cover ht0
 have limit:=PentagonRecolour.constant e R0 he Rp Rs
 exact no (PentagonHeavy.local_sparse G ‹G.CliqueFree 3› w hw h1 t (fun i=>(err_eq G w t i).ge.trans ((ht i).trans limit)))
end
end PentagonGlobal
end

/- Module ErdosH9NearPent25 -/
section
/- Bring the already kernel-checked 1/40000 pentagon deletion theorem to
arbitrary homogeneous H9 loadings, including zero total and missing edges. -/
namespace ErdosH9NearPent25
open Finset H14Moment ErdosH9TypedCore25
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Label:=Site→ Fin 5
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem gsym:∀i j,graph i j=graph j i:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem diag:∀i,graph i i=0:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def H:SimpleGraph Site where
 Adj i j:=graph i j=1
 symm:=⟨fun i j h=>(gsym j i).trans h⟩
 loopless:=⟨by intro i;rw[diag];norm_num⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance:DecidableRel H.Adj:=fun i j=> inferInstanceAs (Decidable (graph i j=1))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem tri:H.CliqueFree 3:=by
 intro s hs;obtain ⟨i,j,k,a,b,d,_⟩:=SimpleGraph.is3Clique_iff.mp hs
 have t:∀i j k:Site,H.Adj i j→ H.Adj i k→¬H.Adj j k:=by decide +kernel
 exact t i j k a b d
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem binary:∀i j,graph i j=0 ∨ graph i j=1:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def defect (l:Label):Mat 13:=fun i j=> if PentagonRoles.model (l i) (l j) then 0 else graph i j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem actual (l:Label)(w:Wt 13):PentagonCharge.pair w (PentagonGraph.bnd H l)=qval (defect l) w:=by
 unfold PentagonCharge.pair PentagonCharge.avg qval; simp_rw[mul_sum];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 have adj:H.Adj i j ↔ graph i j=1:=Iff.rfl
 cases mo:PentagonRoles.model (l i) (l j) <;> rcases binary i j with g|g <;> simp [PentagonGraph.bnd,defect,mo,adj,g]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem cost (w y:Wt 13):PentagonGraph.cost H w y=qval graph (fun i=> w i*y i):=by
 unfold PentagonGraph.cost PentagonCharge.pair PentagonCharge.avg qval; simp_rw[mul_sum];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 have adj:H.Adj i j ↔ graph i j=1:=Iff.rfl
 rcases binary i j with g|g <;> simp [adj,g];ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem normalized (l:Label)(w:Wt 13)(nn:∀i,0≤ w i)(sum:totalW w=1)(budget:20000*qval (defect l) w≤1):ErdosPhysicalShrink25.Sol graph w:=by
 have money:PentagonCharge.pair w (PentagonGraph.bnd H l)≤1/20000:=by rw[actual];linarith only[budget]
 obtain ⟨y,box,mass,cheap⟩:=PentagonGlobal.of_deletions H tri w nn sum l money
 refine ⟨fun i=> w i*y i,fun i=>⟨mul_nonneg (nn i) (box i).1,mul_le_of_le_one_right (nn i) (box i).2⟩,?_,?_⟩
 · rw[sum];exact mass
 · rw[←cost,sum];linarith only[cheap]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def dil (k:ℝ)(w:Wt 13):Wt 13:=fun i=> k*w i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem mass (k:ℝ)(w:Wt 13):totalW (dil k w)=k*totalW w:=by simp [totalW,dil,mul_sum]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem scaled (k:ℝ)(kn:0≤ k)(w:Wt 13)(h:ErdosPhysicalShrink25.Sol graph w):ErdosPhysicalShrink25.Sol graph (dil k w):=by
 obtain ⟨x,box,tot,cost⟩:=h;refine ⟨dil k x,fun i=>⟨mul_nonneg kn (box i).1,mul_le_mul_of_nonneg_left (box i).2 kn⟩,?_,?_⟩
 · rw[mass,mass,tot];ring
 · change 25*qval graph (fun i=> k*x i)≤_;rw[ErdosPhysicalShrink25.scaleQ,mass,mul_pow];linarith only[mul_le_mul_of_nonneg_left cost (sq_nonneg k)]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem near (l:Label)(w:Wt 13)(nn:∀i,0≤ w i)(budget:20000*qval (defect l) w≤(totalW w)^2):ErdosPhysicalShrink25.Sol graph w:=by
 by_cases e:totalW w=0
 · refine ⟨fun _=>0,fun j=>⟨le_rfl,nn j⟩,?_,?_⟩ <;> simp [e,totalW,qval]
 · have wp:0< totalW w:=lt_of_le_of_ne (sum_nonneg fun i _=> nn i) (Ne.symm e)
   let u:=dil (totalW w)⁻¹ w
   have un (i):0≤ u i:=mul_nonneg (inv_nonneg.mpr wp.le) (nn i)
   have sum:totalW u=1:=by unfold u;rw[mass,inv_mul_cancel₀ e]
   have money:20000*qval (defect l) u≤1:=by
    change 20000*qval (defect l) (fun i=>(totalW w)⁻¹*w i)≤1
    rw[ErdosPhysicalShrink25.scaleQ];have h:=mul_le_mul_of_nonneg_left budget (sq_nonneg (totalW w)⁻¹)
    have eq:((totalW w)⁻¹)^2*(totalW w)^2=1:=by rw[←mul_pow,inv_mul_cancel₀ e,one_pow]
    linarith only[h,eq]
   have back:dil (totalW w) u=w:=by funext i;unfold u dil;rw[←mul_assoc,mul_inv_cancel₀ e,one_mul]
   rw[←back];exact scaled _ wp.le _ (normalized l u un sum money)
end ErdosH9NearPent25
end

/- Module ErdosR4NarrowBasics26 -/
section
/- Source-preserving narrow-import replay of @faddat’s merged R4 graph counting, after @iskamag’s R2. -/
namespace ErdosExactR4Helpers26
open Finset SimpleGraph
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma sum_adj_union_indep {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I S : Finset V}
    (hdisj : Disjoint I S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    ∑ u ∈ I ∪ S, #((I ∪ S).filter (G.Adj u)) =
      2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  rw [Finset.sum_union hdisj]
  have hfilter : ∀ u, #((I ∪ S).filter (G.Adj u)) = #(I.filter (G.Adj u)) + #(S.filter (G.Adj u)) := by
    intro u
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  simp_rw [hfilter, Finset.sum_add_distrib]
  have hII : ∑ u ∈ I, #(I.filter (G.Adj u)) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv
    exact hI u hu v hv
  have hIS : ∑ u ∈ I, #(S.filter (G.Adj u)) = ∑ w ∈ S, #(I.filter (G.Adj w)) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro u _
    simp [G.adj_comm]
  omega

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma not_adj_of_cliqueFree_three {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    False := by
  classical
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ac : a ≠ c := G.ne_of_adj hac
  apply hTF {a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_bc]
    · simp [hne_ab, hne_ac]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma filter_adj_indep {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (A : Finset V) (v : V) :
    ∀ x ∈ A.filter (G.Adj v), ∀ y ∈ A.filter (G.Adj v), ¬ G.Adj x y := by
  intro x hx y hy hxy
  exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma card_powersetCard_mem {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {w : V} (hw : w ∈ R) (hr : 1 ≤ r) :
    #((R.powersetCard r).filter (w ∈ ·)) = (#R - 1).choose (r - 1) := by
  have hbij : #((R.powersetCard r).filter (w ∈ ·)) = #((R.erase w).powersetCard (r - 1)) := by
    refine Finset.card_bij (fun S _ => S.erase w) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.erase_subset_erase w hS.1.1, by rw [Finset.card_erase_of_mem hS.2, hS.1.2]⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hwT : w ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      refine ⟨insert w T, ?_, Finset.erase_insert hwT⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
      refine ⟨Finset.insert_subset hw (hT.1.trans (Finset.erase_subset _ _)), ?_⟩
      rw [Finset.card_insert_of_notMem hwT, hT.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hw]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma card_powersetCard_mem_pair {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {u v : V}
    (hu : u ∈ R) (hv : v ∈ R) (huv : u ≠ v) (hr : 2 ≤ r) :
    #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) = (#R - 2).choose (r - 2) := by
  have hv' : v ∈ R.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hbij : #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) =
      #(((R.erase u).erase v).powersetCard (r - 2)) := by
    refine Finset.card_bij (fun S _ => (S.erase u).erase v) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      have hvS : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS.2.2⟩
      refine ⟨Finset.erase_subset_erase v (Finset.erase_subset_erase u hS.1.1), ?_⟩
      rw [Finset.card_erase_of_mem hvS, Finset.card_erase_of_mem hS.2.1, hS.1.2]
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      have hv1 : v ∈ S₁.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₁.2.2⟩
      have hv2 : v ∈ S₂.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₂.2.2⟩
      have heq1 : S₁.erase u = S₂.erase u := by
        rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
      rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, heq1]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      have huT : u ∉ insert v T := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | h'
        · exact huv rfl
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h')).2).1 rfl
      refine ⟨insert u (insert v T), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, or_true, and_true]
        refine ⟨Finset.insert_subset hu (Finset.insert_subset hv
          (hT.1.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))), ?_⟩
        rw [Finset.card_insert_of_notMem huT, Finset.card_insert_of_notMem hvT, hT.2]
        omega
      · rw [Finset.erase_insert huT, Finset.erase_insert hvT]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu,
    show #R - 1 - 1 = #R - 2 by omega]
end ErdosExactR4Helpers26
end

/- Module ErdosR4NarrowAveraging26 -/
section
/- Source-preserving narrow-import replay of @faddat’s merged R4 graph counting, after @iskamag’s R2. -/
namespace ErdosExactR4Helpers26
open Finset SimpleGraph
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma avg_indep_union_ge {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r T : ℕ}
    (hdisj : Disjoint I R)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hr1 : 1 ≤ r) (hrR : r ≤ #R) (hR2 : 2 ≤ #R)
    (hbound : ∀ S ∈ R.powersetCard r, T ≤ 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) :
    T * #R * (#R - 1) ≤
      2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by
  have hsum_le : (#R).choose r * T ≤
      ∑ S ∈ R.powersetCard r, 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard := by
    calc (#R).choose r * T
        = ∑ _S ∈ R.powersetCard r, T := by rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hbound
  have hsum_eq : ∑ S ∈ R.powersetCard r, 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard =
      2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      (if 2 ≤ r then (#R - 2).choose (r - 2) * (∑ u ∈ R, #(R.filter (G.Adj u))) else 0) := by
    have hstep : ∀ S ∈ R.powersetCard r,
        2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard =
        2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)) := by
      intro S hS
      rw [two_mul_induce_edgeSet_ncard]
      exact sum_adj_union_indep G (hdisj.mono_right (Finset.mem_powersetCard.mp hS).1) hI
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · have h1 : ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w)) =
          ∑ w ∈ R, #((R.powersetCard r).filter (w ∈ ·)) * #(I.filter (G.Adj w)) := by
        calc ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w))
            = ∑ S ∈ R.powersetCard r, ∑ w ∈ R, if w ∈ S then #(I.filter (G.Adj w)) else 0 := by
              apply Finset.sum_congr rfl
              intro S hS
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1]
          _ = ∑ w ∈ R, ∑ S ∈ R.powersetCard r, if w ∈ S then #(I.filter (G.Adj w)) else 0 := Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl
              intro w _
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [h1, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      rw [card_powersetCard_mem R hw hr1]
    · by_cases hr2 : 2 ≤ r
      · rw [if_pos hr2]
        have h2 : ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u)) =
            ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) := by
          calc ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u))
              = ∑ S ∈ R.powersetCard r, ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u),
                  if u ∈ S ∧ v ∈ S then 1 else 0 := by
                apply Finset.sum_congr rfl
                intro S hS
                have hSR := (Finset.mem_powersetCard.mp hS).1
                calc ∑ u ∈ S, #(S.filter (G.Adj u))
                    = ∑ u ∈ R, if u ∈ S then #(S.filter (G.Adj u)) else 0 := by
                      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSR]
                  _ = ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), if u ∈ S ∧ v ∈ S then 1 else 0 := by
                      apply Finset.sum_congr rfl
                      intro u _
                      by_cases hu : u ∈ S
                      · simp only [hu, true_and, if_true, ← Finset.card_filter]
                        congr 1
                        ext v
                        simp only [Finset.mem_filter]
                        exact ⟨fun ⟨hv, hadj⟩ => ⟨⟨hSR hv, hadj⟩, hv⟩, fun ⟨⟨_, hadj⟩, hv⟩ => ⟨hv, hadj⟩⟩
                      · simp [hu]
            _ = ∑ u ∈ R, ∑ S ∈ R.powersetCard r, ∑ v ∈ R.filter (G.Adj u),
                  if u ∈ S ∧ v ∈ S then 1 else 0 := Finset.sum_comm
            _ = ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), ∑ S ∈ R.powersetCard r,
                  if u ∈ S ∧ v ∈ S then 1 else 0 := by
                apply Finset.sum_congr rfl
                intro u _
                exact Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl
                intro u _
                apply Finset.sum_congr rfl
                intro v _
                rw [← Finset.card_filter]
        rw [h2, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        have hinner : ∑ v ∈ R.filter (G.Adj u), #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) =
            ∑ _v ∈ R.filter (G.Adj u), (#R - 2).choose (r - 2) := by
          apply Finset.sum_congr rfl
          intro v hv
          have hv' := Finset.mem_filter.mp hv
          exact card_powersetCard_mem_pair R hu hv'.1 (G.ne_of_adj hv'.2) hr2
        rw [hinner, Finset.sum_const, smul_eq_mul, mul_comm]
      · rw [if_neg hr2]
        have hr_eq : r = 1 := by omega
        apply Finset.sum_eq_zero
        intro S hS
        have hScard : #S = 1 := by rw [(Finset.mem_powersetCard.mp hS).2, hr_eq]
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hScard
        simp
  rw [hsum_eq] at hsum_le
  have hpos : 0 < (#R).choose r := Nat.choose_pos hrR
  have hc1 : (#R).choose r * r = #R * (#R - 1).choose (r - 1) := by
    have := Nat.add_one_mul_choose_eq (#R - 1) (r - 1)
    rw [show #R - 1 + 1 = #R by omega, show r - 1 + 1 = r by omega] at this
    linarith
  have hc2 : 2 ≤ r → (#R).choose r * r * (r - 1) = #R * (#R - 1) * (#R - 2).choose (r - 2) := by
    intro hr2
    have hstep1 : (#R - 1).choose (r - 1) * (r - 1) = (#R - 1) * (#R - 2).choose (r - 2) := by
      have := Nat.add_one_mul_choose_eq (#R - 2) (r - 2)
      rw [show #R - 2 + 1 = #R - 1 by omega, show r - 2 + 1 = r - 1 by omega] at this
      linarith
    calc (#R).choose r * r * (r - 1)
        = (#R * (#R - 1).choose (r - 1)) * (r - 1) := by rw [hc1]
      _ = #R * ((#R - 1).choose (r - 1) * (r - 1)) := by ring
      _ = #R * ((#R - 1) * (#R - 2).choose (r - 2)) := by rw [hstep1]
      _ = #R * (#R - 1) * (#R - 2).choose (r - 2) := by ring
  have hmul := Nat.mul_le_mul_left (#R * (#R - 1)) hsum_le
  by_cases hr2 : 2 ≤ r
  · rw [if_pos hr2] at hmul
    have hkey : (#R).choose r * (T * #R * (#R - 1)) ≤
        (#R).choose r * (2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose r * (T * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose r * T) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
              (#R - 2).choose (r - 2) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (r - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            (#R * (#R - 1) * (#R - 2).choose (r - 2)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by ring
        _ = 2 * ((#R).choose r * r) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            ((#R).choose r * r * (r - 1)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by rw [← hc1, ← hc2 hr2]
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hkey hpos
  · rw [if_neg hr2, add_zero] at hmul
    have hr_eq : r = 1 := by omega
    subst hr_eq
    have hkey : (#R).choose 1 * (T * #R * (#R - 1)) ≤
        (#R).choose 1 * (2 * 1 * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          1 * (1 - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose 1 * (T * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose 1 * T) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (1 - 1) * (∑ w ∈ R, #(I.filter (G.Adj w)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (1 - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by ring
        _ = 2 * ((#R).choose 1 * 1) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by rw [← hc1]
        _ = _ := by simp; ring
    exact Nat.le_of_mul_le_mul_left hkey hpos

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma avg_indep_union_gt {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r T : ℕ}
    (hdisj : Disjoint I R)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hr1 : 1 ≤ r) (hrR : r ≤ #R) (hR2 : 2 ≤ #R)
    (hbound : ∀ S ∈ R.powersetCard r, T < 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) :
    T * #R * (#R - 1) <
      2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by
  have hge := avg_indep_union_ge G hdisj hI hr1 hrR hR2 (fun S hS => Nat.succ_le_of_lt (hbound S hS))
  have hpos : 0 < #R * (#R - 1) := Nat.mul_pos (by omega) (by omega)
  nlinarith
end ErdosExactR4Helpers26
end

/- Module ErdosR4NarrowIndependence26 -/
section
/- Source-preserving narrow-import replay of @faddat’s merged R4 graph counting, after @iskamag’s R2. -/
namespace ErdosExactR4Helpers26
open Finset SimpleGraph
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem five_mul_indep_lt_two_mul_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (I₀ : Set V) (hI₀ : G.IsIndepSet I₀) :
    5 * I₀.ncard < 2 * Fintype.card V := by
  classical
  by_contra hge
  push Not at hge
  set n := Fintype.card V
  set k := n / 2
  have hk_cond : ∀ S : Finset V, #S = k → 50 * (G.induce (S : Set V)).edgeSet.ncard > n ^ 2 := by
    intro S hS
    apply hH (S : Set V)
    rw [Set.ncard_coe_finset, hS]
    omega
  let indepSets : Finset (Finset V) :=
    Finset.univ.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hI₀_mem : I₀.toFinset ∈ indepSets := by
    simp only [indepSets, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
    intro x hx y hy hadj
    exact hI₀ hx hy (G.ne_of_adj hadj) hadj
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image indepSets Finset.card ⟨I₀.toFinset, hI₀_mem⟩
  have hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := (Finset.mem_filter.mp hI_mem).2
  have hI_le : ∀ J : Finset V, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → #J ≤ #I := by
    intro J hJ
    exact hI_max J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)
  set α := #I
  have h5a : 2 * n ≤ 5 * α := by
    have hcard : I₀.ncard = #I₀.toFinset := Set.ncard_eq_toFinset_card' I₀
    have hle : #I₀.toFinset ≤ α := hI_max I₀.toFinset hI₀_mem
    omega
  have hα_lt_k : α < k := by
    by_contra hka
    push Not at hka
    obtain ⟨S, hSI, hScard⟩ := Finset.exists_subset_card_eq hka
    have hpos := hk_cond S hScard
    have hzero : 2 * (G.induce (S : Set V)).edgeSet.ncard = 0 := by
      rw [two_mul_induce_edgeSet_ncard]
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      exact hI u (hSI hu) v (hSI hv)
    omega
  set r := k - α
  have hr1 : 1 ≤ r := by omega
  have hα_pos : 0 < α := by omega
  have h_gt_ar : ∀ S : Finset V, #S = k → α * r < 2 * (G.induce (S : Set V)).edgeSet.ncard := by
    intro S hS
    have h50 := hk_cond S hS
    have h50ar : 50 * (α * r) ≤ 2 * n ^ 2 := by
      have h2r : 2 * r + 2 * α ≤ n := by omega
      have h1 : (0 : ℤ) ≤ (5 * (α : ℤ) - 2 * n) * (10 * α - n) :=
        mul_nonneg (by omega) (by omega)
      zify
      nlinarith
    omega
  let R₁ : Finset V := (Finset.univ \ I).filter (fun v => α < 2 * #(I.filter (G.Adj v)))
  let R₀ : Finset V := (Finset.univ \ I).filter (fun v => 2 * #(I.filter (G.Adj v)) ≤ α)
  have hR₁_indep : ∀ u ∈ R₁, ∀ v ∈ R₁, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have hdisj : Disjoint (I.filter (G.Adj u)) (I.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]
      intro x hxu hxv
      exact not_adj_of_cliqueFree_three hTF huv (Finset.mem_filter.mp hxv).2 (Finset.mem_filter.mp hxu).2
    have hunion : #(I.filter (G.Adj u)) + #(I.filter (G.Adj v)) ≤ #I := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    omega
  set m₁ := #R₁
  set m₀ := #R₀
  have hm₁_le : m₁ ≤ α := hI_le R₁ hR₁_indep
  have hdisj_IR₀ : Disjoint I R₀ := by
    rw [Finset.disjoint_left]
    intro x hx hx0
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx0).1).2 hx
  have hdisj_IR₁ : Disjoint I R₁ := by
    rw [Finset.disjoint_left]
    intro x hx hx1
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 hx
  have hdisj_R₁R₀ : Disjoint R₁ R₀ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx0
    have h1 := (Finset.mem_filter.mp hx1).2
    have h0 := (Finset.mem_filter.mp hx0).2
    omega
  have hpart : α + m₁ + m₀ = n := by
    have hR : m₁ + m₀ = #(Finset.univ \ I) := by
      rw [← Finset.card_union_of_disjoint hdisj_R₁R₀]
      congr 1
      ext x
      simp only [R₁, R₀, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases h : α < 2 * #(I.filter (G.Adj x))
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hsdiff : #(Finset.univ \ I) + α = n := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I), Finset.card_univ]
    omega
  set r₁ := k - m₁
  have hr_le_r₁ : r ≤ r₁ := by omega
  have hr_sum : r + r₁ ≤ m₀ := by omega
  let indepR₀ : Finset (Finset V) :=
    R₀.powerset.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hEmpty_R₀ : (∅ : Finset V) ∈ indepR₀ := by simp [indepR₀]
  obtain ⟨J, hJ_mem, hJ_max⟩ := Finset.exists_max_image indepR₀ Finset.card ⟨∅, hEmpty_R₀⟩
  have hJ_sub : J ⊆ R₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ_mem).1
  have hJ_indep : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := (Finset.mem_filter.mp hJ_mem).2
  set β := #J
  by_cases hβ : r ≤ β
  · obtain ⟨S, hSJ, hScard⟩ := Finset.exists_subset_card_eq hβ
    have hSR₀ : S ⊆ R₀ := hSJ.trans hJ_sub
    have hS_indep : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := fun x hx y hy => hJ_indep x (hSJ hx) y (hSJ hy)
    have hcard_IS : #(I ∪ S) = k := by
      rw [Finset.card_union_of_disjoint (hdisj_IR₀.mono_right hSR₀), hScard]
      omega
    have hgt := h_gt_ar (I ∪ S) hcard_IS
    rw [two_mul_induce_edgeSet_ncard, sum_adj_union_indep G (hdisj_IR₀.mono_right hSR₀) hI] at hgt
    have hSS : ∑ u ∈ S, #(S.filter (G.Adj u)) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      exact hS_indep u hu v hv
    have hIS : 2 * ∑ w ∈ S, #(I.filter (G.Adj w)) ≤ r * α := by
      calc 2 * ∑ w ∈ S, #(I.filter (G.Adj w))
          = ∑ w ∈ S, 2 * #(I.filter (G.Adj w)) := Finset.mul_sum _ _ _
        _ ≤ ∑ _w ∈ S, α := Finset.sum_le_sum (fun w hw => (Finset.mem_filter.mp (hSR₀ hw)).2)
        _ = r * α := by rw [Finset.sum_const, hScard, smul_eq_mul]
    nlinarith
  · push Not at hβ
    have hβ_pos : 1 ≤ β := by
      have hm₀_pos : 0 < #R₀ := by omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hm₀_pos
      have hw_mem : ({w} : Finset V) ∈ indepR₀ := by
        simp only [indepR₀, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
          Finset.mem_singleton]
        refine ⟨hw, ?_⟩
        rintro _ rfl _ rfl
        exact G.loopless.irrefl _
      have := hJ_max {w} hw_mem
      simpa using this
    have hr2 : 2 ≤ r := by omega
    have hm₀2 : 2 ≤ m₀ := by omega
    set e₁ := ∑ w ∈ R₀, #(I.filter (G.Adj w))
    set e₂ := ∑ w ∈ R₀, #(R₁.filter (G.Adj w))
    set d₀ := ∑ u ∈ R₀, #(R₀.filter (G.Adj u))
    have hF1 : e₁ + e₂ + d₀ ≤ m₀ * α := by
      have hsum : e₁ + e₂ + d₀ =
          ∑ w ∈ R₀, (#(I.filter (G.Adj w)) + #(R₁.filter (G.Adj w)) + #(R₀.filter (G.Adj w))) := by
        simp only [e₁, e₂, d₀, Finset.sum_add_distrib]
      rw [hsum]
      calc ∑ w ∈ R₀, (#(I.filter (G.Adj w)) + #(R₁.filter (G.Adj w)) + #(R₀.filter (G.Adj w)))
          ≤ ∑ _w ∈ R₀, α := by
            apply Finset.sum_le_sum
            intro w _
            have hd1 : Disjoint (I.filter (G.Adj w)) (R₁.filter (G.Adj w)) :=
              hdisj_IR₁.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hd2 : Disjoint (I.filter (G.Adj w) ∪ R₁.filter (G.Adj w)) (R₀.filter (G.Adj w)) :=
              (Finset.disjoint_union_left.mpr ⟨hdisj_IR₀, hdisj_R₁R₀⟩).mono
                (Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _))
                (Finset.filter_subset _ _)
            rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
            have hsub : I.filter (G.Adj w) ∪ R₁.filter (G.Adj w) ∪ R₀.filter (G.Adj w) ⊆
                Finset.univ.filter (G.Adj w) := by
              intro x hx
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              rcases hx with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> exact h
            exact (Finset.card_le_card hsub).trans (hI_le _ (filter_adj_indep hTF Finset.univ w))
        _ = m₀ * α := by rw [Finset.sum_const, smul_eq_mul]
    have hF2 : e₁ ≤ α * (r - 1) := by
      have hswap : e₁ = ∑ x ∈ I, #(R₀.filter (G.Adj x)) := by
        simp only [e₁, Finset.card_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro w _
        simp [G.adj_comm]
      rw [hswap]
      calc ∑ x ∈ I, #(R₀.filter (G.Adj x))
          ≤ ∑ _x ∈ I, (r - 1) := by
            apply Finset.sum_le_sum
            intro x _
            have hmem : R₀.filter (G.Adj x) ∈ indepR₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
                filter_adj_indep hTF R₀ x⟩
            have hle := hJ_max _ hmem
            omega
        _ = α * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hF3_raw : α * r * m₀ * (m₀ - 1) < 2 * r * (m₀ - 1) * e₁ + r * (r - 1) * d₀ := by
      refine avg_indep_union_gt G hdisj_IR₀ hI hr1 (by omega) hm₀2 ?_
      intro S hS
      apply h_gt_ar (I ∪ S)
      rw [Finset.card_union_of_disjoint (hdisj_IR₀.mono_right (Finset.mem_powersetCard.mp hS).1),
        (Finset.mem_powersetCard.mp hS).2]
      omega
    have hF3 : α * m₀ * (m₀ - 1) < 2 * (m₀ - 1) * e₁ + (r - 1) * d₀ := by
      have hrpos : 0 < r := by omega
      nlinarith
    have hF4 : α * r * m₀ * (m₀ - 1) < 2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ := by
      refine avg_indep_union_gt G hdisj_R₁R₀ hR₁_indep (by omega) (by omega) hm₀2 ?_
      intro S hS
      apply h_gt_ar (R₁ ∪ S)
      rw [Finset.card_union_of_disjoint (hdisj_R₁R₀.mono_right (Finset.mem_powersetCard.mp hS).1),
        (Finset.mem_powersetCard.mp hS).2]
      omega
    have hA : (0 : ℤ) < (α : ℤ) := Nat.cast_pos.mpr hα_pos
    have hR : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
    have hRR1 : (r : ℤ) ≤ (r₁ : ℤ) := Nat.cast_le.mpr hr_le_r₁
    have hsumR : (r : ℤ) + (r₁ : ℤ) ≤ (m₀ : ℤ) := by exact_mod_cast hr_sum
    have hD0 : (0 : ℤ) ≤ (d₀ : ℤ) := Nat.cast_nonneg d₀
    have h1z : (e₁ : ℤ) + (e₂ : ℤ) + (d₀ : ℤ) ≤ (m₀ : ℤ) * (α : ℤ) := by exact_mod_cast hF1
    have h2z : (e₁ : ℤ) ≤ (α : ℤ) * ((r : ℤ) - 1) := by
      have : (e₁ : ℤ) ≤ ((α * (r - 1) : ℕ) : ℤ) := Nat.cast_le.mpr hF2
      rw [Nat.cast_mul, Nat.cast_sub (by omega)] at this
      simpa using this
    have h3z : (α : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
        2 * ((m₀ : ℤ) - 1) * (e₁ : ℤ) + ((r : ℤ) - 1) * (d₀ : ℤ) := by
      have : ((α * m₀ * (m₀ - 1) : ℕ) : ℤ) < ((2 * (m₀ - 1) * e₁ + (r - 1) * d₀ : ℕ) : ℤ) :=
        Nat.cast_lt.mpr hF3
      push_cast [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_sub (show 1 ≤ r by omega)] at this
      simpa using this
    have h4z : (α : ℤ) * (r : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
        2 * (r₁ : ℤ) * ((m₀ : ℤ) - 1) * (e₂ : ℤ) + (r₁ : ℤ) * ((r₁ : ℤ) - 1) * (d₀ : ℤ) := by
      have : ((α * r * m₀ * (m₀ - 1) : ℕ) : ℤ) <
          ((2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ : ℕ) : ℤ) :=
        Nat.cast_lt.mpr hF4
      push_cast [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_sub (show 1 ≤ r₁ by omega)] at this
      simpa using this
    set A : ℤ := (α : ℤ)
    set M : ℤ := (m₀ : ℤ)
    set R : ℤ := (r : ℤ)
    set R1 : ℤ := (r₁ : ℤ)
    set E1 : ℤ := (e₁ : ℤ)
    set E2 : ℤ := (e₂ : ℤ)
    set D0 : ℤ := (d₀ : ℤ)
    have hM1 : 0 < M - 1 := by linarith
    have hMpos : 0 < M := by linarith
    have hR1pos : 0 < R1 := by linarith
    have hR1m : 0 < R - 1 := by linarith
    have hw1 : 0 < R1 * (M + R - 1) := mul_pos hR1pos (by linarith)
    have hc1 := mul_lt_mul_of_pos_left h3z hw1
    have hc2 := mul_lt_mul_of_pos_left h4z hR1m
    have hadd : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) <
        R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
        (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) := add_lt_add hc1 hc2
    have hnn1 : 0 ≤ 2 * (M - 1) * R1 * (R - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hR1m.le
    have hnn2 : 0 ≤ 2 * (M - 1) * R1 * M :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hMpos.le
    have hnn3 : 0 ≤ (R - 1) * R1 * D0 :=
      mul_nonneg (mul_nonneg hR1m.le hR1pos.le) hD0
    have hterm1 : 2 * (M - 1) * R1 * (R - 1) * (E1 + E2 + D0) ≤
        2 * (M - 1) * R1 * (R - 1) * (M * A) := mul_le_mul_of_nonneg_left h1z hnn1
    have hterm2 : 2 * (M - 1) * R1 * M * E1 ≤ 2 * (M - 1) * R1 * M * (A * (R - 1)) :=
      mul_le_mul_of_nonneg_left h2z hnn2
    have hterm3 : (R - 1) * R1 * D0 * (R + R1 - M) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnn3 (by linarith)
    have hrhs : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
        (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) ≤
        4 * A * M * (M - 1) * R1 * (R - 1) := by
      have hid : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
          (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) =
          2 * (M - 1) * R1 * (R - 1) * (E1 + E2 + D0) +
          2 * (M - 1) * R1 * M * E1 +
          (R - 1) * R1 * D0 * (R + R1 - M) := by ring
      have hsum4 : 2 * (M - 1) * R1 * (R - 1) * (M * A) +
          2 * (M - 1) * R1 * M * (A * (R - 1)) = 4 * A * M * (M - 1) * R1 * (R - 1) := by ring
      linarith
    have hcore : 0 < R1 * (M - 3 * R + 3) + R * (R - 1) := by
      have hdecomp : R1 * (M - 3 * R + 3) + R * (R - 1) =
          (R1 - R) ^ 2 + R1 * (M - R - R1) + 2 * R + 3 * (R1 - R) := by ring
      have hnonneg1 : 0 ≤ (R1 - R) ^ 2 := sq_nonneg _
      have hnonneg2 : 0 ≤ R1 * (M - R - R1) := mul_nonneg hR1pos.le (by linarith)
      linarith
    have hlhs : 4 * A * M * (M - 1) * R1 * (R - 1) <
        R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) := by
      have hid2 : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) -
          4 * A * M * (M - 1) * R1 * (R - 1) =
          (A * M * (M - 1)) * (R1 * (M - 3 * R + 3) + R * (R - 1)) := by ring
      have hpos_f : 0 < A * M * (M - 1) := mul_pos (mul_pos hA hMpos) hM1
      have := mul_pos hpos_f hcore
      linarith
    linarith
end ErdosExactR4Helpers26
end

/- Module ErdosR4NarrowDescent26 -/
section
/- Source-preserving narrow-import replay of @faddat’s merged R4 graph counting, after @iskamag’s R2. -/
namespace ErdosExactR4Helpers26
open Finset SimpleGraph
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma lift_half {V : Type} [Fintype V] (G : SimpleGraph V) (R : Finset V)
    (h : ∃ T : Set (R : Set V), 2 * T.ncard + 1 ≥ Fintype.card (R : Set V) ∧
      50 * ((G.induce (R : Set V)).induce T).edgeSet.ncard ≤ Fintype.card (R : Set V) ^ 2) :
    ∃ S : Finset V, S ⊆ R ∧ 2 * S.card + 1 ≥ R.card ∧
      50 * (G.induce (S : Set V)).edgeSet.ncard ≤ R.card ^ 2 := by
  classical
  obtain ⟨T, hsize, hedges⟩ := h
  let U : Set V := Subtype.val '' T
  let e : (G.induce (R : Set V)).induce T ≃g G.induce U :=
    { toEquiv := Equiv.Set.image Subtype.val T Subtype.val_injective
      map_rel_iff' := Iff.rfl }
  have hcount : ((G.induce (R : Set V)).induce T).edgeSet.ncard =
      (G.induce U).edgeSet.ncard := by
    simpa only [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset] using e.card_edgeFinset_eq
  have hR : Fintype.card (R : Set V) = R.card := Fintype.card_coe R
  have hU : U.ncard = T.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
  refine ⟨U.toFinset, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨x, _, rfl⟩ := (Set.mem_toFinset.mp hv : v ∈ U)
    exact x.property
  · rwa [← Set.ncard_eq_toFinset_card', hU, ← hR]
  · rwa [Set.coe_toFinset, ← hcount, ← hR]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma blocking_set {V : Type} [Fintype V] [DecidableEq V] (I N : Finset V)
    (hNI : Disjoint N I) (hsmall : 2 * I.card ≤ Fintype.card V) :
    ∃ D : Finset V, Disjoint I D ∧ D.card = I.card ∧ (N \ D).card = N.card - I.card := by
  have hsub : N ⊆ Iᶜ := fun x hx => mem_compl.mpr (disjoint_left.mp hNI hx)
  by_cases h : I.card ≤ N.card
  · obtain ⟨D, hd, hc⟩ := Finset.exists_subset_card_eq h
    exact ⟨D, hNI.symm.mono_right hd, hc, by rw [card_sdiff_of_subset hd, hc]⟩
  · obtain ⟨D, hn, hd, hc⟩ := Finset.exists_subsuperset_card_eq hsub (by omega)
      (by rw [card_compl]; omega : I.card ≤ Iᶜ.card)
    have hdis : Disjoint I D := disjoint_left.mpr fun x hx hd' => (mem_compl.mp (hd hd')) hx
    exact ⟨D, hdis, hc, by rw [sdiff_eq_empty_iff_subset.mpr hn, card_empty]; omega⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma residual_edges {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hbad : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hsmaller : ∀ R : Finset V, R.card < Fintype.card V →
      ∃ S : Finset V, S ⊆ R ∧ 2 * S.card + 1 ≥ R.card ∧
        50 * (G.induce (S : Set V)).edgeSet.ncard ≤ R.card ^ 2)
    (I D : Finset V) (hne : I.Nonempty) (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hdis : Disjoint I D) (heq : D.card = I.card) :
    2 * I.card * (Fintype.card V - I.card) <
      25 * ∑ w ∈ (I ∪ D)ᶜ, (I.filter (G.Adj w)).card := by
  let R := (I ∪ D)ᶜ
  have hrn : R.card + 2 * I.card = Fintype.card V := by
    have h := Finset.card_add_card_compl (I ∪ D)
    rw [card_union_of_disjoint hdis, heq] at h
    change (I ∪ D)ᶜ.card + 2 * I.card = _
    omega
  have hpos := Finset.card_pos.mpr hne
  obtain ⟨S, hs, hsc, hse⟩ := hsmaller R (by omega)
  have hIS : Disjoint I S := disjoint_left.mpr fun x hx hxS =>
    (mem_compl.mp (hs hxS)) (mem_union_left D hx)
  have hc : 2 * (I ∪ S).card + 1 ≥ Fintype.card V := by
    rw [card_union_of_disjoint hIS]; omega
  have hb := hbad ((I ∪ S : Finset V) : Set V) (by rwa [Set.ncard_coe_finset])
  have hcount := two_mul_induce_edgeSet_ncard G (I ∪ S)
  rw [sum_adj_union_indep G hIS hi, ← two_mul_induce_edgeSet_ncard G S] at hcount
  have hsum : (∑ w ∈ S, (I.filter (G.Adj w)).card) ≤ ∑ w ∈ R, (I.filter (G.Adj w)).card :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  change 2 * I.card * (Fintype.card V - I.card) < 25 * ∑ w ∈ R, (I.filter (G.Adj w)).card
  rw [← hrn, show R.card + 2 * I.card - I.card = R.card + I.card by omega]
  rw [← hrn] at hb
  nlinarith only [hb, hcount, hse, hsum]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
lemma expansion {V : Type} [Fintype V] (G : SimpleGraph V)
    (hbad : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hsmaller : ∀ R : Finset V, R.card < Fintype.card V →
      ∃ S : Finset V, S ⊆ R ∧ 2 * S.card + 1 ≥ R.card ∧
        50 * (G.induce (S : Set V)).edgeSet.ncard ≤ R.card ^ 2)
    (I : Finset V) (hne : I.Nonempty) (hI : G.IsIndepSet (I : Set V)) :
    23 * I.card + 2 * Fintype.card V <
      25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard := by
  classical
  let N := ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).toFinset
  have hi : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
    intro x hx y hy ha
    exact hI hx hy ha.ne ha
  have hNI : Disjoint N I := by
    refine disjoint_left.mpr ?_
    intro x hx hxI
    obtain ⟨y, hy, ha⟩ := Set.mem_toFinset.mp hx
    exact hi y hy x hxI ha
  have hsmall : 2 * I.card ≤ Fintype.card V := by
    by_contra! h
    have he : 2 * (G.induce (I : Set V)).edgeSet.ncard = 0 := by
      rw [two_mul_induce_edgeSet_ncard]
      apply Finset.sum_eq_zero
      intro w hw
      rw [card_eq_zero, filter_eq_empty_iff]
      exact hi w hw
    have hb := hbad (I : Set V) (by rw [Set.ncard_coe_finset]; omega)
    omega
  obtain ⟨D, hdis, heq, hdiff⟩ := blocking_set I N hNI hsmall
  have hlow := residual_edges G hbad hsmaller I D hne hi hdis heq
  let R := (I ∪ D)ᶜ
  have hfilter : ∀ w ∈ R, w ∉ N \ D → (I.filter (G.Adj w)).card = 0 := by
    intro w hw hnot
    rw [card_eq_zero, filter_eq_empty_iff]
    intro y hy hadj
    have hwD : w ∉ D := fun h => (mem_compl.mp hw) (mem_union_right I h)
    exact hnot (mem_sdiff.mpr ⟨Set.mem_toFinset.mpr ⟨y, hy, hadj.symm⟩, hwD⟩)
  have hsum : (∑ w ∈ R, (I.filter (G.Adj w)).card) ≤ (N \ D).card * I.card := by
    calc
      _ = ∑ w ∈ R.filter (· ∈ N \ D), (I.filter (G.Adj w)).card := by
        symm
        apply Finset.sum_subset (filter_subset _ _)
        intro w hw hnot
        exact hfilter w hw (fun h => hnot (mem_filter.mpr ⟨hw, h⟩))
      _ ≤ ∑ _w ∈ R.filter (· ∈ N \ D), I.card :=
        Finset.sum_le_sum (fun _ _ => card_filter_le _ _)
      _ ≤ (N \ D).card * I.card := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card (fun _ hw => (mem_filter.mp hw).2))
  have hmul : (2 * (Fintype.card V - I.card)) * I.card < (25 * (N \ D).card) * I.card := by
    change 2 * I.card * (Fintype.card V - I.card) < 25 * ∑ w ∈ R, (I.filter (G.Adj w)).card at hlow
    calc
      _ = 2 * I.card * (Fintype.card V - I.card) := by ring
      _ < _ := hlow
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 25 hsum
  have hlt := Nat.lt_of_mul_lt_mul_right hmul
  rw [hdiff] at hlt
  change 23 * I.card + 2 * Fintype.card V < 25 * _
  rw [Set.ncard_eq_toFinset_card']
  change 23 * I.card + 2 * Fintype.card V < 25 * N.card
  omega
end ErdosExactR4Helpers26
end

/- Module ErdosWeightedDensity -/
section
/- Lift a certificate valid for arbitrary finite integer clone multiplicities to
all real weights, even on the boundary of the simplex. Compactness is used only
for a finite closed box; no uniformity of the selected halves is assumed. -/
namespace ErdosWeightedDensity
open Set Filter Finset H14Moment ErdosWeightedHom
open scoped Topology
variable {n:ℕ}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def scale (c:ℝ)(w:Wt n):Wt n:=fun i=> c*w i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sumScale (c:ℝ)(w:Wt n):totalW (scale c w)=c*totalW w:=by simp [scale,totalW,mul_sum]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem qScale (A:Mat n)(c:ℝ)(w:Wt n):qval A (scale c w)=c^2*qval A w:=by
 unfold qval scale;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem dilate (A:Mat n)(w:Wt n)(c:ℝ)(hc:0≤ c)(h:Sol A w):Sol A (scale c w):=by
 obtain ⟨x,bd,sz,en⟩:=h
 refine ⟨scale c x,fun i=>⟨mul_nonneg hc (bd i).1,mul_le_mul_of_nonneg_left (bd i).2 hc⟩,?_,?_⟩
 · rw[sumScale,sumScale,sz];ring
 · rw[sumScale,qScale,mul_pow];calc
    _=c^2*(25*qval A x):=by ring
    _≤ _:=mul_le_mul_of_nonneg_left en (sq_nonneg c)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem totalTend{u:ℕ→ Wt n}{w:Wt n}(h:Tendsto u atTop (𝓝 w)):
 Tendsto (fun k=> totalW (u k)) atTop (𝓝 (totalW w)):=
 tendsto_finsetSum _ (fun i _=> tendsto_pi_nhds.mp h i)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem qTend (A:Mat n){u:ℕ→ Wt n}{w:Wt n}(h:Tendsto u atTop (𝓝 w)):
 Tendsto (fun k=> qval A (u k)) atTop (𝓝 (qval A w)):=by
 apply tendsto_finsetSum;intro i _;apply tendsto_finsetSum;intro j _
 exact (tendsto_const_nhds.mul (tendsto_pi_nhds.mp h i)).mul (tendsto_pi_nhds.mp h j)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem closure (A:Mat n)(w:Wt n)(u:ℕ→ Wt n)(h:Tendsto u atTop (𝓝 w))
 (bound:∀k i,u k i≤ w i)(sol:∀k,Sol A (u k)):Sol A w:=by
 classical
 choose x cap sz cost using sol
 have hx (k):x k∈Icc (0:Wt n) w:=⟨fun i=>(cap k i).1,fun i=>((cap k i).2.trans (bound k i))⟩
 obtain ⟨v,hv,φ,inc,lim⟩:=(isCompact_Icc (a:=(0:Wt n)) (b:=w)).tendsto_subseq hx
 have hu:=h.comp inc.tendsto_atTop
 refine ⟨v,fun i=>⟨hv.1 i,hv.2 i⟩,?_,?_⟩
 · apply tendsto_nhds_unique (totalTend lim)
   convert (totalTend hu).div_const 2 using 1
   funext k;exact sz (φ k)
 · apply le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul (qTend A lim)) ((totalTend hu).pow 2)
   intro k;exact cost (φ k)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem fromInt (A:Mat n)(whole:∀b:Fin n→ℕ,Sol A (fun i=>(b i:ℝ))):All A:=by
 intro w hw
 let b (k:ℕ)(i:Fin n):ℕ:=⌊w i*(k:ℝ)⌋₊
 let u (k:ℕ):Wt n:=fun i=>(b k i:ℝ)/(k:ℝ)
 apply closure A w u
 · apply tendsto_pi_nhds.mpr;intro i
   exact (tendsto_nat_floor_mul_div_atTop (hw i)).comp tendsto_natCast_atTop_atTop
 · intro k i;by_cases hk:k=0
   · simp [hk,u,hw]
   · have kpos:0<(k:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hk
     exact (div_le_iff₀ kpos).mpr (Nat.floor_le (mul_nonneg (hw i) kpos.le))
 · intro k;have h:=dilate A _ (k:ℝ)⁻¹ (by positivity) (whole (b k))
   have eq:u k=scale (k:ℝ)⁻¹ (fun i=>(b k i:ℝ)):=by funext i;exact div_eq_inv_mul _ _
   rw[eq];exact h
end ErdosWeightedDensity
end

/- Module ErdosWeightedBlowups -/
section
/- From an unweighted exact-half theorem on all integer blowups of one template
to the full closed-simplex weighted inequality. Zero and odd multiplicities are
allowed: double all fibres before asking for the finite half. -/
namespace ErdosWeightedBlowups
open Finset SimpleGraph H14Moment ErdosWeightedHom ErdosWeightedDensity ErdosOutcomeTransfer
variable {n:ℕ}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Clones (b:Fin n→ℕ):=Σi:Fin n,Fin (b i)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def lump (b:Fin n→ℕ)(v:Clones b→ℝ):Wt n:=fun i=>∑j,v ⟨i,j⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem lumpMass (b:Fin n→ℕ)(v:Clones b→ℝ):totalW (lump b v)=∑j,v j:=(Fintype.sum_sigma v).symm
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem lumpQ (A:Mat n)(b:Fin n→ℕ)(v:Clones b→ℝ):
 qval A (lump b v)=∑i:Clones b,∑j:Clones b,(A i.1 j.1:ℝ)*v i*v j:=by
 rw[Fintype.sum_sigma];unfold qval lump
 apply sum_congr rfl;intro i _
 rw[sum_comm,Fintype.sum_sigma];apply sum_congr rfl;intro j _
 rw[Finset.mul_sum];apply sum_congr rfl;intro y _
 rw[Finset.mul_sum,Finset.sum_mul]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def flag{V:Type}[DecidableEq V](S:Finset V)(i:V):ℝ:=if i∈S then 1 else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem flagMass{V:Type}[DecidableEq V][Fintype V](S:Finset V):(∑u,flag S u)=(S.card:ℝ):=by simp[flag]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem flagEdges{V:Type}[DecidableEq V][Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V):
 (∑u,∑v,if G.Adj u v then flag S u*flag S v else 0)=2*((G.induce (S:Set V)).edgeSet.ncard:ℝ):=by
 classical
 have eq:=ErdosCycleFrame.two_mul_induce_edgeSet_ncard G S
 rw[←Nat.cast_ofNat (R:=ℝ) (n:=2),←Nat.cast_mul,eq,Nat.cast_sum]
 simp only[flag]
 have item (u v:V):(if G.Adj u v then (if u∈S then (1:ℝ)else 0)*(if v∈S then (1:ℝ)else 0) else 0)=
  if u∈S then (if v∈S then if G.Adj u v then (1:ℝ) else 0 else 0) else 0:=by split_ifs <;> norm_num
 simp_rw[item];simp
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Atom (S:SimpleGraph (Fin n))[DecidableRel S.Adj]:Mat n:=fun i j=> if S.Adj i j then 1 else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev cloneGraph (S:SimpleGraph (Fin n))(b:Fin n→ℕ):SimpleGraph (Clones b):=S.comap Sigma.fst
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Exact {V:Type}[Fintype V](G:SimpleGraph V):Prop:=∃S:Finset V,S.card=Fintype.card V/2 ∧
 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem realOfFinite (S:SimpleGraph (Fin n))[DecidableRel S.Adj]
 (finite:∀b:Fin n→ℕ, Exact (cloneGraph S b)):All (Atom S):=by
 classical
 apply fromInt;intro a
 let b:Fin n→ℕ:=fun i=>2*a i
 let G:=cloneGraph S b
 obtain ⟨T,sz,cost⟩:=finite b
 have cnt:Fintype.card (Clones b)=2*∑i,a i:=by simp [Clones,b,Fintype.card_sigma,mul_sum]
 have nreal:(Fintype.card (Clones b):ℝ)=2*totalW (fun i=>(a i:ℝ)):=by rw[cnt];simp [totalW]
 let z:=lump b (flag T)
 have zz:Sol (Atom S) (scale 2 (fun i=>(a i:ℝ))):=by
   refine ⟨z,fun i=>⟨?_,?_⟩,?_,?_⟩
   · apply sum_nonneg;intro j _;unfold flag;split <;> norm_num
   · calc
       _≤∑_j:Fin (b i),(1:ℝ):=by apply sum_le_sum;intro j _;unfold flag;split <;> norm_num
       _=_:=by simp [scale,b]
   · rw[sumScale];change totalW (lump b (flag T))=_;rw[lumpMass,flagMass]
     rw[cnt]at sz;rw[Nat.mul_div_cancel_left _ (by decide :0<2)]at sz
     rw[sz,Nat.cast_sum];change _=2*(∑i,(a i:ℝ))/2;ring
   · change 25*qval _ (lump b (flag T))≤_;rw[lumpQ,sumScale,←nreal]
     have e:∀i j:Clones b,(Atom S i.1 j.1:ℝ)*flag T i*flag T j=(if G.Adj i j then flag T i*flag T j else 0):=by
       intro i j;by_cases t:S.Adj i.1 j.1 <;> simp [G,SimpleGraph.comap,Atom,t]
     simp_rw[e];rw[flagEdges];have e':50*((G.induce (T:Set (Clones b))).edgeSet.ncard:ℝ)≤(Fintype.card (Clones b):ℝ)^2:=by exact_mod_cast cost
     linarith
 have eq:scale (1/2) (scale 2 (fun i=>(a i:ℝ)))=fun i=>(a i:ℝ):=by funext i;unfold scale;ring
 exact eq ▸ dilate (Atom S) _ _ (by norm_num) zz
end ErdosWeightedBlowups
end

/- Module ErdosFiniteHostMinimalNarrow26 -/
section
/- A hereditary finite-counterexample principle **inside a fixed template**. No
triangle-free supergraph outside that homomorphism class is used. It converts
real closed-simplex inequalities into a single possible minimum-order finite
counterexample whose fibre counts obey the exact expansion inequality. -/
namespace ErdosFiniteHostMinimal25
open Finset SimpleGraph H14Moment ErdosWeightedHom ErdosWeightedBlowups
variable {m:ℕ}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Soft {V:Type}[Fintype V](G:SimpleGraph V):Prop:=∃S:Set V,2*S.ncard+1≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Bad {V:Type}[Fintype V](G:SimpleGraph V):Prop:=∀S:Set V,2*S.ncard+1≥ Fintype.card V → (Fintype.card V)^2<50*(G.induce S).edgeSet.ncard
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Smaller {V:Type}[Fintype V](G:SimpleGraph V):Prop:=∀R:Finset V,R.card< Fintype.card V → ∃T:Finset V,T⊆R ∧ 2*T.card+1≥ R.card ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤ R.card^2

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem exactOfSoft {V:Type}[Fintype V](G:SimpleGraph V)(ok:Soft G):Exact G:=by
 classical
 obtain ⟨S,hs,cost⟩:=ok
 let U:=S.toFinset
 have card:U.card=S.ncard:=by rw[←Set.ncard_coe_finset];simp[U]
 obtain ⟨T,sub,sz⟩:=exists_subset_card_eq (show Fintype.card V/2≤ U.card by omega)
 have mono:2*(G.induce (T:Set V)).edgeSet.ncard≤2*(G.induce (U:Set V)).edgeSet.ncard:=by
  rw[ErdosExactR4Helpers26.two_mul_induce_edgeSet_ncard,ErdosExactR4Helpers26.two_mul_induce_edgeSet_ncard]
  exact (sum_le_sum (s:=T) fun i _=> card_le_card (filter_subset_filter (G.Adj i) sub)).trans
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=> Nat.zero_le _))
 have eq:(U:Set V)=S:=Set.coe_toFinset S
 rw[eq]at mono
 exact ⟨T,sz,by omega⟩

/- The order induction only changes the underlying type to one induced subset.
In particular, the smaller graph still maps to the *same* template. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem hereditary (D:SimpleGraph (Fin m))
 (exclude:∀(V:Type)[Fintype V](f:V→ Fin m),Smaller (D.comap f)→ Bad (D.comap f)→ False)
 {V:Type}[Fintype V](f:V→ Fin m):Soft (D.comap f):=by
 classical
 have all (n:ℕ):∀(U:Type)[Fintype U](g:U→ Fin m),Fintype.card U=n→ Soft (D.comap g):=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    intro U _ g sz
    by_contra ng
    have no:Bad (D.comap g):=by
     intro S hs;exact lt_of_not_ge (fun cheap=> ng ⟨S,hs,cheap⟩)
    apply exclude U g _ no
    intro R hr
    apply ErdosExactR4Helpers26.lift_half
    exact ih R.card (hr.trans_eq sz) (R:Set U) (fun u=> g u.1) (Fintype.card_coe R)
 exact all _ V f rfl

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem weighted (D:SimpleGraph (Fin m))[DecidableRel D.Adj]
 (exclude:∀(V:Type)[Fintype V](f:V→ Fin m),Smaller (D.comap f)→ Bad (D.comap f)→ False):All (Atom D):=by
 apply realOfFinite;intro k;exact exactOfSoft _ (hereditary D exclude Sigma.fst)
end ErdosFiniteHostMinimal25
end

/- Module ErdosH9BoundaryCircle28 -/
section
/- The eight-site lower face is the circular graph with d=3 in the on-main Andrásfai theorem.
This compact proof uses no pending edit-stability result. -/
namespace ErdosH9BoundaryCircle28
open Finset SimpleGraph ErdosWeightedBlowups ErdosH9BoundaryMaps26
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def host : SimpleGraph (Fin 8) where
 Adj i j := wig i j=true
 symm := ⟨by exact (by decide +kernel : ∀ i j:Fin 8,wig i j=true → wig j i=true)⟩
 loopless := ⟨by exact (by decide +kernel : ∀i:Fin 8,wig i i ≠ true)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance : DecidableRel host.Adj:=fun i j=> inferInstanceAs (Decidable (wig i j=true))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem all : ErdosWeightedHom.All W:=by
  have he:Atom host=W:=by funext i j;exact (by decide +kernel : ∀i j:Fin 8,Atom host i j=W i j) i j
  rw [←he];apply realOfFinite;intro b
  classical
  let G:=cloneGraph host b
  apply ErdosFiniteHostMinimal25.exactOfSoft G
  unfold ErdosFiniteHostMinimal25.Soft
  by_contra! h
  exact OMA.R_Erdos128_erdos_128_R2.not_hom_andrasfai G (fun U hu=> h U hu)
   (fun H=> OMA.R_Erdos128_erdos_128_R2.five_mul_edges_lt_sq H) 3 (by decide) (fun u=> u.1)
   (fun u v e=>(by decide +kernel : ∀i j:Fin 8,host.Adj i j → 3≤(j.val+8-i.val)%8 ∧ (j.val+8-i.val)%8<6) u.1 v.1 e)
end ErdosH9BoundaryCircle28
end

/- Module ErdosFibreCounts25 -/
section
/- Partition identities for a coloured blow-up. They use actual vertex counts,
not positivity or a presumed onto-map. -/
namespace ErdosFibreCounts25
open Finset SimpleGraph
variable {m:ℕ}{V:Type}[Fintype V]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def fibre (f:V→ Fin m)(S:Finset (Fin m)):Finset V:=by classical exact univ.filter fun u=> f u∈S
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def count (f:V→ Fin m)(i:Fin m):ℕ:=(fibre f {i}).card
@[simp] theorem mem {f:V→ Fin m}{S:Finset (Fin m)}{u:V}:u∈fibre f S ↔ f u∈S:=by classical simp [fibre]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem card (f:V→ Fin m)(S:Finset (Fin m)):(fibre f S).card=∑i∈S,count f i:=by
 classical
 symm
 calc
  _=∑i∈S,∑u:V,if f u=i then 1 else 0:=by
     apply sum_congr rfl;intro i _;rw[←sum_filter];simp [count,fibre]
  _=∑u:V,∑i∈S,if f u=i then 1 else 0:=sum_comm
  _=_:=by
     simp only[sum_ite_eq]
     rw[←sum_filter];simp[fibre]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem total (f:V→ Fin m):∑i,count f i=Fintype.card V:=by
 have z:=card f univ
 have e:fibre f univ=univ:=by classical ext i;simp
 rw[e,card_univ]at z;exact z.symm
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def hood (D:SimpleGraph (Fin m))(S:Finset (Fin m)):Finset (Fin m):=by
 classical exact univ.filter fun j=>∃i∈S,D.Adj i j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Indep (D:SimpleGraph (Fin m))(S:Finset (Fin m)):=∀i∈S,∀j∈S,¬D.Adj i j

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem independent (D:SimpleGraph (Fin m))(f:V→ Fin m)(S:Finset (Fin m))(h:Indep D S):
 (D.comap f).IsIndepSet (fibre f S:Set V):=by
 intro u hu v hv _;exact h _ (mem.mp hu) _ (mem.mp hv)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem hood_le (D:SimpleGraph (Fin m))(f:V→ Fin m)(S:Finset (Fin m)):
 ({x:V|∃y∈fibre f S,(D.comap f).Adj y x}:Set V).ncard≤ ∑i∈hood D S,count f i:=by
 rw[←card,←Set.ncard_coe_finset];refine Set.ncard_le_ncard ?_ (Set.toFinite _)
 rintro x ⟨y,hy,edge⟩;change x∈fibre f (hood D S);apply mem.mpr
 simp only[hood,mem_filter,mem_univ,true_and]
 exact ⟨f y,mem.mp hy,edge⟩

omit [Fintype V] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem tri (D:SimpleGraph (Fin m))(tf:D.CliqueFree 3)(f:V→ Fin m):(D.comap f).CliqueFree 3:=by
 classical
 intro s hs;obtain ⟨x,y,z,xy,xz,yz,_⟩:=is3Clique_iff.mp hs
 apply tf {f x,f y,f z};rw[is3Clique_iff]
 exact ⟨f x,f y,f z,xy,xz,yz,rfl⟩
end ErdosFibreCounts25
end

/- Module ErdosH9Model25 -/
section
/- Read the numerical H9 matrix as the actual thirteen-site simple graph.
The linear mass/total evaluations below are exact natural fibre counts. -/
namespace ErdosH9Model25
open Finset SimpleGraph H14Moment ErdosH9TypedCore25 ErdosH9SemanticRows25 ErdosFibreCounts25
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem sy:∀i j,graph i j=graph j i:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem diag:∀i,graph i i=0:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def D:SimpleGraph Site where
 Adj i j:=graph i j=1
 symm:=⟨fun i j e=>(sy j i).trans e⟩
 loopless:=⟨by intro i;rw[diag];norm_num⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance:DecidableRel D.Adj:=fun i j=> inferInstanceAs (Decidable (graph i j=1))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem tri:D.CliqueFree 3:=by
 intro s hs;obtain ⟨a,b,c,ab,ac,bc,_⟩:=is3Clique_iff.mp hs
 exact (by decide +kernel : ∀a b c:Site,D.Adj a b→ D.Adj a c→¬D.Adj b c) a b c ab ac bc
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem indep (a:ℕ)(h:ind a):Indep D (sites a):=by intro i hi j hj;change graph i j≠1;rw[h i hi j hj];decide
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem nb (a b:ℕ)(h:isHood a b):hood D (sites a)=sites b:=by
 ext j;simp only[hood,mem_filter,mem_univ,true_and];exact (h j).symm

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem singleBit (i:Site):sites (2^i.val)={i}:=(by decide +kernel : ∀i:Site,sites (2^i.val)={i}) i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev wt (k:Site→ℕ):Wt 13:=fun i=>(k i:ℝ)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem M (k:Site→ℕ)(a:ℕ):mass a (wt k)=↑(∑i∈sites a,k i):=by rw[massEq,Nat.cast_sum]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem T (k:Site→ℕ):totalW (wt k)=↑(∑i,k i):=by simp[totalW,wt]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem bitM (k:Site→ℕ)(i:Site):mass (2^i.val) (wt k)=k i:=by rw[M,singleBit,sum_singleton]
end ErdosH9Model25
end

/- Module ExactMergedPairedFinite -/
section
namespace PairedHalf
open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private def cost (x y z t a b c e f k o : ℕ) :=
  a*(b+x+z) + b*(y+t) + c*(e+x+y) + e*(z+t) + f*k +
    (o+f)*(x+y+z+t) + k*(x+z)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private def Demand (n x y z t a b c e f k o : ℕ) : Prop :=
  ∀ X Y Z T A B C E F K O : ℕ,
    X ≤ x ∧ Y ≤ y ∧ Z ≤ z ∧ T ≤ t ∧ A ≤ a ∧ B ≤ b ∧ C ≤ c ∧ E ≤ e ∧
      F ≤ f ∧ K ≤ k ∧ O ≤ o ∧ K ≤ F ∧ (F = f ∨ F = 0) →
    n/2 ≤ X+Y+Z+T+A+B+C+E+F+K+O →
    n^2 < 50 * cost X Y Z T A B C E F (min e K) O

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private def dir (i j : Fin 11) : Bool :=
  match i.val with
  | 4 => j == 5 || j == 0 || j == 2
  | 5 => j == 1 || j == 3
  | 6 => j == 7 || j == 0 || j == 1
  | 7 => j == 2 || j == 3
  | 8 => j == 9
  | 10 => decide (j.val < 4)
  | _ => false

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private def cnt {V : Type} [Fintype V] (p : V → Fin 11) (i : Fin 11) : ℕ :=
  (univ.filter fun v => p v = i).card

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private def Good {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → Fin 11) : Prop :=
  (∀ v w, G.Adj v w → dir (p v) (p w) = true ∨ dir (p w) (p v) = true ∨
    ((p v).val < 4 ∧ (p w = 8 ∨ p w = 9)) ∨ ((p w).val < 4 ∧ (p v = 8 ∨ p v = 9))) ∧
  (∀ v, p v = 8 → (univ.filter fun w => p w = 9 ∧ G.Adj v w).card ≤ cnt p 7) ∧
  (∀ v, (p v).val < 4 → (univ.filter fun w => (p w = 8 ∨ p w = 9) ∧ G.Adj v w).card ≤ cnt p 8) ∧
  cnt p 5 ≤ cnt p 4 ∧ cnt p 7 ≤ cnt p 6 ∧ cnt p 9 ≤ cnt p 8 ∧ cnt p 7 ≤ cnt p 5

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private abbrev Label (k : ℕ) := Option (Fin k × Bool) ⊕ (Fin k → Bool)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private def touch {k : ℕ} (u v : Label k) : Prop :=
  match u, v with
  | .inl none, .inr _ => True
  | .inr _, .inl none => True
  | .inl (some (i,a)), .inl (some (j,b)) => i=j ∧ a≠b
  | .inr w, .inl (some (i,a)) => w i=a
  | .inl (some (i,a)), .inr w => a=w i
  | _, _ => False

-- Pad by two empty coordinates so that both distinguished positions always exist.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private abbrev Board (I : Type) := Option (I × Bool) ⊕ (I → Bool)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private def padded {k : ℕ} : Label k → Board (Fin k ⊕ Bool)
  | .inl none => .inl none
  | .inl (some (i,t)) => .inl (some (.inl i, t))
  | .inr w => .inr (Sum.elim w (fun _ => false))

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private def boardAdj {I : Type} (u v : Board I) : Prop :=
  match u, v with
  | .inl none, .inr _ => True
  | .inr _, .inl none => True
  | .inl (some (i,a)), .inl (some (j,b)) => i = j ∧ a ≠ b
  | .inr w, .inl (some (i,a)) => w i = a
  | .inl (some (i,a)), .inr w => a = w i
  | _, _ => False

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma padAdj {k : ℕ} (u v : Label k) (h : touch u v) :
    boardAdj (padded u) (padded v) := by
  rcases u with (_ | ⟨i,t⟩) | w <;> rcases v with (_ | ⟨j,r⟩) | z <;>
    simp [touch, padded, boardAdj] at h ⊢ <;> exact h

section
variable {I V : Type} [Fintype V]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private def orientBoard (s : I → Bool) : Board I → Board I
  | .inl none => .inl none
  | .inl (some (i,t)) => .inl (some (i, decide (t = s i)))
  | .inr w => .inr (fun i => decide (w i = s i))

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma orientAdj (s : I → Bool) (u v : Board I) (h : boardAdj u v) :
    boardAdj (orientBoard s u) (orientBoard s v) := by
  rcases u with (_ | ⟨i,t⟩) | w <;> rcases v with (_ | ⟨j,r⟩) | z <;>
    simp only [boardAdj] at h <;> try contradiction
  · exact True.intro
  · rcases h with ⟨rfl, h⟩
    simp only [orientBoard, boardAdj]
    refine ⟨True.intro, ?_⟩
    cases t <;> cases r <;> cases hs : s i <;> simp_all
  · simp [orientBoard, boardAdj, h]
  · exact True.intro
  · simp [orientBoard, boardAdj, h]

variable [Fintype I] [DecidableEq I]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private def shore (f : V → Board I) (i : I) (t : Bool) : Finset V :=
  univ.filter fun v => f v = .inl (some (i,t))

-- Arrange that the true shore is always at least as large as the false shore.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma bigFirst (G : SimpleGraph V) (f : V → Board I)
    (hf : ∀ v w, G.Adj v w → boardAdj (f v) (f w)) :
    ∃ g : V → Board I, (∀ v w, G.Adj v w → boardAdj (g v) (g w)) ∧
      ∀ i, (shore g i false).card ≤ (shore g i true).card := by
  let s := fun i => decide ((shore f i false).card ≤ (shore f i true).card)
  let g := fun v => orientBoard s (f v)
  refine ⟨g, fun v w h => orientAdj s _ _ (hf v w h), ?_⟩
  intro i
  have rel (t : Bool) : shore g i t = shore f i (if t then s i else !(s i)) := by
    ext v
    simp only [shore, mem_filter, mem_univ, true_and, g]
    rcases f v with (_ | ⟨j,r⟩) | z
    · simp [orientBoard]
    · by_cases h : j = i
      · subst j
        cases t <;> cases r <;> cases hs : s i <;> simp [orientBoard, hs]
      · simp [orientBoard, h]
    · simp [orientBoard]
  rw [rel, rel]
  by_cases h : (shore f i false).card ≤ (shore f i true).card
  · simp [s, h]
  · simpa [s, h] using (le_of_not_ge h)

end

section
variable {I : Type} [DecidableEq I]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private def place (a b : I) : Board I → Fin 11
  | .inl none => 10
  | .inl (some (i,t)) =>
      if i = a then (if t then 4 else 5)
      else if i = b then (if t then 6 else 7)
      else if t then 8 else 9
  | .inr w =>
      if w a then (if w b then 0 else 2) else (if w b then 1 else 3)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private abbrev allowedTag (i j : Fin 11) : Prop :=
  dir i j = true ∨ dir j i = true ∨
    (i.val < 4 ∧ (j = 8 ∨ j = 9)) ∨ (j.val < 4 ∧ (i = 8 ∨ i = 9))

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma wordTag (a b : I) (w : I → Bool) (i : I) :
    allowedTag (place a b (.inl (some (i, w i)))) (place a b (.inr w)) := by
  by_cases ha : i = a
  · subst i
    simp only [place]
    split_ifs <;> decide
  by_cases hb : i = b
  · subst i
    simp only [place, if_neg ha]
    split_ifs <;> decide
  simp only [place, if_neg ha, if_neg hb]
  split_ifs <;> decide

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma placeAdj (a b : I) (u v : Board I) (h : boardAdj u v) :
    allowedTag (place a b u) (place a b v) := by
  rcases u with (_ | ⟨i,t⟩) | w <;> rcases v with (_ | ⟨j,r⟩) | z <;>
    simp only [boardAdj] at h <;> try contradiction
  · simp only [place]
    split_ifs <;> decide
  · rcases h with ⟨rfl, h⟩
    cases t <;> cases r <;> try contradiction
    all_goals simp only [place, Bool.false_eq_true, if_false, if_true]
    all_goals split_ifs <;> decide
  · subst t
    exact wordTag a b z i
  · simp only [place]
    split_ifs <;> decide
  · subst r
    have h' := wordTag a b w j
    unfold allowedTag at *
    tauto

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma decodePlace {a b : I} (hab : a ≠ b) (u : Board I) :
    (place a b u = 4 ↔ u = .inl (some (a,true))) ∧
    (place a b u = 5 ↔ u = .inl (some (a,false))) ∧
    (place a b u = 6 ↔ u = .inl (some (b,true))) ∧
    (place a b u = 7 ↔ u = .inl (some (b,false))) ∧
    (place a b u = 8 ↔ ∃ i, u = .inl (some (i,true)) ∧ i ≠ a ∧ i ≠ b) ∧
    (place a b u = 9 ↔ ∃ i, u = .inl (some (i,false)) ∧ i ≠ a ∧ i ≠ b) ∧
    ((place a b u).val < 4 ↔ ∃ w, u = .inr w) := by
  rcases u with (_ | ⟨i,t⟩) | w
  · simp [place]
  · by_cases ha : i = a
    · subst i
      cases t <;> simp [place, hab]
    by_cases hb : i = b
    · subst i
      cases t <;> simp [place, hab.symm]
    cases t <;> simp [place, ha, hb]
  · cases h : w a <;> cases j : w b <;> simp [place, h, j]

-- A word meets one shore per remaining pair, bounded by the union of the big shores.
variable {V : Type} [Fintype V] [Fintype I]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma shoreBound (g : V → Board I)
    (big : ∀ i, (shore g i false).card ≤ (shore g i true).card)
    (s : Finset I) (w : I → Bool) :
    (s.biUnion fun i => shore g i (w i)).card ≤
      (s.biUnion fun i => shore g i true).card := by
  have disj : (s : Set I).PairwiseDisjoint (fun i => shore g i true) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have eq := (mem_filter.mp hv).2.symm.trans (mem_filter.mp hw).2
    exact hij (by simpa using eq)
  rw [card_biUnion disj]
  refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
  cases w i
  · exact big i
  · exact le_rfl

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma gatherPairs (G : SimpleGraph V) (g : V → Board I)
    (hg : ∀ v w, G.Adj v w → boardAdj (g v) (g w))
    (big : ∀ i, (shore g i false).card ≤ (shore g i true).card)
    (a b : I) (hab : a ≠ b)
    (hba : (shore g b false).card ≤ (shore g a false).card)
    (hmax : ∀ i, i ≠ a → (shore g i false).card ≤ (shore g b false).card) :
    ∃ p : V → Fin 11, Good G p := by
  let p := fun v => place a b (g v)
  let s := univ.filter fun i : I => i ≠ a ∧ i ≠ b
  have ds (v : V) := decodePlace hab (g v)
  have c4 : cnt p 4 = (shore g a true).card := by
    unfold cnt shore
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, p, (ds v).1]
  have c5 : cnt p 5 = (shore g a false).card := by
    unfold cnt shore
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, p, (ds v).2.1]
  have c6 : cnt p 6 = (shore g b true).card := by
    unfold cnt shore
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, p, (ds v).2.2.1]
  have c7 : cnt p 7 = (shore g b false).card := by
    unfold cnt shore
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, p, (ds v).2.2.2.1]
  have tag8 (v : V) : p v = 8 ↔ ∃ i, g v = .inl (some (i,true)) ∧ i ≠ a ∧ i ≠ b :=
    (ds v).2.2.2.2.1
  have tag9 (v : V) : p v = 9 ↔ ∃ i, g v = .inl (some (i,false)) ∧ i ≠ a ∧ i ≠ b :=
    (ds v).2.2.2.2.2.1
  have c8 : cnt p 8 = (s.biUnion fun i => shore g i true).card := by
    unfold cnt
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, tag8, mem_biUnion, s, shore]
    exact exists_congr fun _ => and_comm
  refine ⟨p, fun v w h => placeAdj a b _ _ (hg v w h), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi, ia, _⟩ := (tag8 v).mp hv
    rw [c7]
    refine le_trans (card_le_card ?_) (hmax i ia)
    intro u hu
    obtain ⟨hu, h⟩ := (mem_filter.mp hu).2
    obtain ⟨j, hj, _, _⟩ := (tag9 u).mp hu
    have e := hg v u h
    rw [hi, hj] at e
    have ij : i = j := e.1
    exact mem_filter.mpr ⟨mem_univ _, ij.symm ▸ hj⟩
  · intro v hv
    obtain ⟨w, hw⟩ := (ds v).2.2.2.2.2.2.mp hv
    rw [c8]
    refine le_trans (card_le_card ?_) (shoreBound g big s w)
    intro u hu
    obtain ⟨hu, h⟩ := (mem_filter.mp hu).2
    have put (i : I) (t : Bool) (hi : g u = .inl (some (i,t))) (ia : i ≠ a) (ib : i ≠ b) :
        u ∈ s.biUnion fun j => shore g j (w j) := by
      have e := hg v u h
      rw [hw, hi] at e
      have eq : w i = t := e
      refine mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ia, ib⟩, ?_⟩
      exact mem_filter.mpr ⟨mem_univ _, by rw [eq]; exact hi⟩
    rcases hu with h8 | h9
    · obtain ⟨i, hi, ia, ib⟩ := (tag8 u).mp h8
      exact put i true hi ia ib
    · obtain ⟨i, hi, ia, ib⟩ := (tag9 u).mp h9
      exact put i false hi ia ib
  · rw [c5, c4]
    exact big a
  · rw [c7, c6]
    exact big b
  · rw [c8]
    refine le_trans (card_le_card ?_) (shoreBound g big s (fun _ => false))
    intro v hv
    obtain ⟨i, hi, ia, ib⟩ := (tag9 v).mp (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ia, ib⟩, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  · rw [c7, c5]
    exact hba
end

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma makeTags {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ} (f : V → Label k)
    (hf : ∀ v w, G.Adj v w → touch (f v) (f w)) : ∃ p : V → Fin 11, Good G p := by
  obtain ⟨g, hg, big⟩ := bigFirst G (fun v => padded (f v)) (fun v w h => padAdj _ _ (hf v w h))
  let size := fun i => (shore g i false).card
  obtain ⟨a, _, ha⟩ := exists_max_image univ size ⟨.inr false, mem_univ _⟩
  have hn : (univ.erase a).Nonempty := by
    by_cases e : Sum.inr false = a
    · exact ⟨.inr true, mem_erase.mpr ⟨by rw [← e]; simp, mem_univ _⟩⟩
    · exact ⟨.inr false, mem_erase.mpr ⟨e, mem_univ _⟩⟩
  obtain ⟨b, hb, htop⟩ := exists_max_image (univ.erase a) size hn
  exact gatherPairs G g hg big a b (mem_erase.mp hb).1.symm (ha b (mem_univ _))
    (fun i h => htop i (mem_erase.mpr ⟨h, mem_univ _⟩))

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma noTouchTriple {k : ℕ} :
    ∀ u v w : Label k, touch u v → touch v w → touch u w → False := by
  rintro ((_ | ⟨i,a⟩) | x) ((_ | ⟨j,b⟩) | y) ((_ | ⟨l,c⟩) | z) h₁ h₂ h₃
  all_goals simp only [touch] at h₁ h₂ h₃
  · cases a <;> cases b <;> cases c <;> simp_all
  · rcases h₁ with ⟨rfl, hab⟩
    exact hab (h₃.trans h₂.symm)
  · rcases h₃ with ⟨rfl, hac⟩
    exact hac (h₁.trans h₂)
  · rcases h₂ with ⟨rfl, hbc⟩
    exact hbc (h₁.symm.trans h₃)

-- The independent-set bound and the directed edge calculation are from
-- @iskamag's R2, which is imported by the target.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma outerBound {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (f : V → Label k) (hf : ∀ v w, G.Adj v w → touch (f v) (f w))
    (p : V → Fin 11) (hp : Good G p)
    (bad : ¬ ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
      50 * (G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2) :
    5 * (cnt p 0 + cnt p 1 + cnt p 2 + cnt p 3) ≤ 2 * Fintype.card V := by
  classical
  have hTF : G.CliqueFree 3 := by
    by_contra h
    let φ := SimpleGraph.topEmbeddingOfNotCliqueFree h
    have edge (i j : Fin 3) (hij : i ≠ j) : G.Adj (φ i) (φ j) :=
      φ.map_adj_iff.mpr ((top_adj i j).mpr hij)
    exact noTouchTriple _ _ _ (hf _ _ (edge 0 1 (by decide)))
      (hf _ _ (edge 1 2 (by decide))) (hf _ _ (edge 0 2 (by decide)))
  have hH : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2 := by
    intro S hs
    by_contra! h
    have hsz : Fintype.card V / 2 ≤ S.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card']
      omega
    obtain ⟨T, ht, hcard⟩ := exists_subset_card_eq hsz
    apply bad
    refine ⟨T, hcard, ?_⟩
    have h₁ := OMA.R_Erdos128_erdos_128_R2.two_mul_induce_edgeSet_ncard G T
    have h₂ := OMA.R_Erdos128_erdos_128_R2.two_mul_induce_edgeSet_ncard G S.toFinset
    rw [Set.coe_toFinset] at h₂
    have hle : ∑ u ∈ T, (T.filter (G.Adj u)).card ≤
        ∑ u ∈ S.toFinset, (S.toFinset.filter (G.Adj u)).card :=
      (sum_le_sum (fun u _ => card_le_card (filter_subset_filter _ ht))).trans
        (sum_le_sum_of_subset ht)
    omega
  let D : Finset (Fin 11) := {0,1,2,3}
  let I := univ.filter fun v => p v ∈ D
  have none : ∀ i j : Fin 11, i ∈ D → j ∈ D →
      ¬ (dir i j = true ∨ dir j i = true ∨
       (i.val < 4 ∧ (j = 8 ∨ j = 9)) ∨ (j.val < 4 ∧ (i = 8 ∨ i = 9))) := by
    unfold D
    decide +kernel
  have hI : G.IsIndepSet (I : Set V) := by
    intro v hv w hw _ hvw
    exact none (p v) (p w) (mem_filter.mp hv).2 (mem_filter.mp hw).2 (hp.1 v w hvw)
  have hin := OMA.R_Erdos128_erdos_128_R2.five_mul_indep_lt_two_mul_card G hTF hH _ hI
  have heq : (I : Set V).ncard = cnt p 0 + cnt p 1 + cnt p 2 + cnt p 3 := by
    rw [Set.ncard_coe_finset]
    change (univ.filter fun v => p v ∈ D).card = _
    rw [← sum_card_fiberwise_eq_card_filter]
    change ∑ i ∈ D, cnt p i = _
    unfold D
    rw [sum_insert (show (0 : Fin 11) ∉ {1,2,3} by decide),
      sum_insert (show (1 : Fin 11) ∉ {2,3} by decide),
      sum_insert (show (2 : Fin 11) ∉ {3} by decide), sum_singleton]
    omega
  rw [heq] at hin
  exact hin.le

-- Count possible edges from their initial endpoint. A word sees at
-- most one side of each tail pair. A large-side tail vertex only
-- sees the opposite small side among the selected tail vertices.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private def perHead (u : Fin 11 → ℕ) (e : ℕ) (i : Fin 11) : ℕ :=
  if i.val < 4 then u 8
  else if i = 8 then min e (u 9)
  else ∑ j, if dir i j then u j else 0

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma billTail (u : Fin 11 → ℕ) (e : ℕ) :
    (∑ i, u i * perHead u e i) ≤
      cost (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) (min e (u 9)) (u 10) := by
  unfold cost
  refine le_trans ?_ (Nat.le_add_right _ _)
  apply le_of_eq
  simp [Fin.sum_univ_succ, perHead, dir]
  ring

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma dirStart : ∀ i j : Fin 11, dir i j = true →
    ¬ i.val < 4 ∧ (i = 8 → j = 9) := by
  decide +kernel

-- Adapt the edge boxes of @Brian-Otten to individual neighbor sets.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma testTail {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → Fin 11)
    (hp : Good G p)
    (bad : ¬ ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
      50 * (G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2)
    (u : Fin 11 → ℕ) (hu : ∀ i, u i ≤ cnt p i)
    (hk : u 9 ≤ u 8) (hf : u 8 = cnt p 8 ∨ u 8 = 0)
    (hs : Fintype.card V / 2 ≤ ∑ i, u i) :
    (Fintype.card V)^2 < 50 * cost (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      (u 6) (u 7) (u 8) (min (cnt p 7) (u 9)) (u 10) := by
  classical
  unfold cnt at hu
  choose B hB hsize using fun i => exists_subset_card_eq (hu i)
  have col {i : Fin 11} {x : V} (h : x ∈ B i) : p x = i :=
    (mem_filter.mp (hB i h)).2
  have hd : (↑(univ : Finset (Fin 11)) : Set (Fin 11)).PairwiseDisjoint B := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun x hx hy => hij ((col hx).symm.trans (col hy))
  have hs' : Fintype.card V / 2 ≤ (univ.biUnion B).card := by
    rw [card_biUnion hd]
    simpa only [hsize] using hs
  obtain ⟨T, ht, ht'⟩ := exists_subset_card_eq hs'
  have tagged (v : ↥(T : Set V)) : v.val ∈ B (p v.val) := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp (ht v.property)
    rwa [col hi]
  let reach := fun (i : Fin 11) (v : V) =>
    if i.val < 4 then (B 8 ∪ B 9).filter (G.Adj v)
    else if i = 8 then (B 9).filter (G.Adj v)
    else univ.biUnion fun j => if dir i j then B j else ∅
  have reachDir (v w : ↥(T : Set V)) (g : G.Adj v.val w.val)
      (h : dir (p v.val) (p w.val) = true) : w.val ∈ reach (p v.val) v.val := by
    obtain ⟨h₀,h₁⟩ := dirStart _ _ h
    simp only [reach, if_neg h₀]
    by_cases h8 : p v.val = 8
    · rw [if_pos h8]
      have hw := tagged w
      rw [h₁ h8] at hw
      exact mem_filter.mpr ⟨hw,g⟩
    · rw [if_neg h8]
      refine mem_biUnion.mpr ⟨p w.val, mem_univ _, ?_⟩
      rw [if_pos h]
      exact tagged w
  have reachWord (v w : ↥(T : Set V)) (g : G.Adj v.val w.val)
      (h : (p v.val).val < 4 ∧ (p w.val = 8 ∨ p w.val = 9)) :
      w.val ∈ reach (p v.val) v.val := by
    simp only [reach, if_pos h.1]
    refine mem_filter.mpr ⟨mem_union.mpr ?_,g⟩
    have hw := tagged w
    rcases h.2 with h8 | h9
    · rw [h8] at hw
      exact .inl hw
    · rw [h9] at hw
      exact .inr hw
  let L : Finset (Sym2 V) := univ.biUnion fun i =>
    (B i).biUnion fun v => (reach i v).image fun w => s(v,w)
  have inL (v w : ↥(T : Set V)) (h : w.val ∈ reach (p v.val) v.val) :
      s(v.val,w.val) ∈ L :=
    mem_biUnion.mpr ⟨p v.val, mem_univ _, mem_biUnion.mpr
      ⟨v.val, tagged v, mem_image.mpr ⟨w.val,h,rfl⟩⟩⟩
  let emb := Sym2.map (fun v : ↥(T : Set V) => v.val)
  have hin : emb '' (G.induce (T : Set V)).edgeSet ⊆ (L : Set (Sym2 V)) := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ v w =>
      change s(v.val,w.val) ∈ L
      have g : G.Adj v.val w.val := he
      rcases hp.1 v.val w.val g with h | h | h | h
      · exact inL v w (reachDir v w g h)
      · rw [Sym2.eq_swap]
        exact inL w v (reachDir w v g.symm h)
      · exact inL v w (reachWord v w g h)
      · rw [Sym2.eq_swap]
        exact inL w v (reachWord w v g.symm h)
  have le : (G.induce (T : Set V)).edgeSet.ncard ≤ L.card := by
    have h := Set.ncard_le_ncard hin
    rw [Set.ncard_image_of_injective _ (show Function.Injective emb from
      Sym2.map.injective Subtype.val_injective), Set.ncard_coe_finset] at h
    exact h
  have bound (i : Fin 11) (v : V) (hv : v ∈ B i) :
      (reach i v).card ≤ perHead u (cnt p 7) i := by
    dsimp only [reach, perHead]
    by_cases hi : i.val < 4
    · rw [if_pos hi, if_pos hi]
      rcases hf with hf | hf
      · rw [hf]
        refine le_trans (card_le_card ?_) (hp.2.2.1 v (by rwa [col hv]))
        intro w hw
        obtain ⟨hu',g⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨mem_univ _, (mem_union.mp hu').imp (fun a => col a) (fun a => col a), g⟩
      · have h8 : B 8 = ∅ := card_eq_zero.mp ((hsize 8).trans hf)
        have h9 : B 9 = ∅ := card_eq_zero.mp ((hsize 9).trans (by omega))
        simp [h8,h9]
    · rw [if_neg hi, if_neg hi]
      by_cases h8 : i = 8
      · rw [if_pos h8, if_pos h8]
        refine le_min ?_ ?_
        · refine le_trans (card_le_card ?_) (hp.2.1 v ((col hv).trans h8))
          intro w hw
          obtain ⟨hw',g⟩ := mem_filter.mp hw
          exact mem_filter.mpr ⟨mem_univ _, col hw', g⟩
        · exact (card_filter_le ..).trans (hsize 9).le
      · rw [if_neg h8, if_neg h8]
        refine card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
        by_cases h : dir i j = true <;> simp [h,hsize]
  have budget : L.card ≤ ∑ i, u i * perHead u (cnt p 7) i := by
    refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
    refine card_biUnion_le.trans ((sum_le_sum fun v hv =>
      card_image_le.trans (bound i v hv)).trans ?_)
    simp [hsize]
  by_contra! h
  exact bad ⟨T, ht', (Nat.mul_le_mul_left 50 (le.trans (budget.trans (billTail u _)))).trans h⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma boxes {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → Fin 11)
    (hp : Good G p)
    (bad : ¬ ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
      50 * (G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2) :
    Demand (Fintype.card V) (cnt p 0) (cnt p 1) (cnt p 2) (cnt p 3)
      (cnt p 4) (cnt p 5) (cnt p 6) (cnt p 7) (cnt p 8) (cnt p 9) (cnt p 10) := by
  intro X Y Z T A B C E F K O caps sz
  obtain ⟨hx,hy,hz,ht,ha,hb,hc,he,hf,hk,ho,hkf,hfull⟩ := caps
  apply testTail G p hp bad ![X,Y,Z,T,A,B,C,E,F,K,O]
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
    · exact ht
    · exact ha
    · exact hb
    · exact hc
    · exact he
    · exact hf
    · exact hk
    · exact ho
  · exact hkf
  · exact hfull
  · simpa [Fin.sum_univ_succ, add_assoc] using sz

-- Two leading pairs and a capped tail. The cyclic quotas and the two
-- walls follow the three-coordinate proofs cited above.
-- A request for r cells with capacity x+y can be split integrally.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma splitCell {r x y : ℕ} (h : r ≤ x+y) :
    ∃ i j : ℕ, i ≤ x ∧ j ≤ y ∧ i+j=r := by
  refine ⟨min x r, r-min x r, min_le_left _ _, ?_, ?_⟩ <;> omega


-- Two factors of controlled weighted sum.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma product_bound {n a b : ℕ} (h : 5*(2*a+b) ≤ 2*n) :
    50*a*b ≤ n^2 := by
  have hh := Nat.mul_le_mul h h
  zify at hh ⊢
  linarith only [hh, sq_nonneg (2*(a:ℤ)-b)]

-- Distribute a total of p vertices among the three smaller directions.
-- Cyclically permuting the counts gives an exact average, even if 3 ∤ p.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma triples {n p a b c e f k : ℕ}
    (kb : k ≤ b) (ke : k ≤ e) (kp : p ≤ 3*k)
    (pn : 5*p ≤ n) (size : 2*(a+c+f+p) ≤ n)
    (h : ∀ i j l : ℕ, i ≤ b → j ≤ e → l ≤ k → p ≤ i+j+l →
      n^2 < 50*(a*i+c*j+f*l)) : False := by
  let i := p/3
  let j := (p+1)/3
  let l := p-i-j
  have hi : i ≤ k := by unfold i; omega
  have hj : j ≤ k := by unfold j; omega
  have hl : l ≤ k := by unfold l j i; omega
  have eq : p = i+j+l := by unfold l j i; omega
  have ha := h i j l (hi.trans kb) (hj.trans ke) hl (by omega)
  have hc := h j l i (hj.trans kb) (hl.trans ke) hi (by omega)
  have hf := h l i j (hl.trans kb) (hi.trans ke) hj (by omega)
  have mid : 3*n^2 < 50*p*(a+c+f) := by
    linarith only [ha, hc, hf, congrArg (fun u => u*(a+c+f)) eq]
  have sub : 25*n*p ≤ 3*n^2+50*p^2 := by
    have h₀ : 10*p ≤ 3*n := by omega
    zify at h₀ pn ⊢
    linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr pn)]
  linarith only [mid, sub, Nat.mul_le_mul_left p size]

-- When a full selection from the third direction is preferable, average
-- two choices for the rest. The second estimate averages two linear
-- upper bounds so that the resulting quadratic has a double root.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma doubles {n q a c f k o : ℕ}
    (hk : 2*k ≤ q) (size : 2*(a+c+f+k+o+q) ≤ n)
    (branch : 10*q ≤ n ∨ (q ≤ f+o ∧ 5*(q+k) ≤ n))
    (h₁ : n^2 < 50*(a*q+f*k)) (h₂ : n^2 < 50*(c*q+f*k)) : False := by
  rcases branch with h | ⟨h, p⟩
  · have sub : 25*n*q ≤ 2*n^2+50*q^2 := by
      have h₀ : 5*q ≤ 2*n := by omega
      zify at h₀ h ⊢
      linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h)]
    linarith only [h₁, h₂, sub, Nat.mul_le_mul_left q size,
      Nat.mul_le_mul_left f hk, Nat.zero_le (q*o), Nat.zero_le (q*k)]
  · have ext : 2*(f+o)*k + q*q ≤ q*(f+o)+2*q*k := by
      zify at h hk ⊢
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hk)]
    have bound : 100*(a*q+c*q+2*f*k)+225*q^2 ≤ 60*n*q := by
      linarith only [ext, Nat.mul_le_mul_left q size, Nat.mul_le_mul_left q p,
        Nat.mul_le_mul_left q hk, Nat.zero_le (o*k)]
    zify at bound h₁ h₂
    linarith only [bound, h₁, h₂, sq_nonneg (15*(q:ℤ)-2*n)]

-- Comparing the other three orientations bounds the number W of
-- neighbours of the second direction left by the main selection.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma exposure (N q b e L α m p x y z t l A B C D W : ℚ)
    (em : 0 ≤ e) (eb : e ≤ b) (ln : 0 ≤ l)
    (al : 0 < α) (defα : α = 2*N^2-b*L-e*(L+q-N))
    (qN : N ≤ q) (mL : m ≤ L) (sum : m+p ≤ 2*L) (Lq : L < q)
    (row : x+z = q+m) (other : y+t = q+p)
    (hA : 2*N^2 < b*m+e*A) (a₀ : A=y ∨ A+z=y+m)
    (hB : 2*N^2 < b*m+e*B) (b₀ : t ≤ B) (b₁ : B=t ∨ B+x=t+m)
    (hC : 2*N^2 < b*p+e*C) (c₀ : C=x ∨ C+t=x+p)
    (hD : 2*N^2 < b*p+e*D) (d₀ : D=z ∨ D+y=z+p)
    (w₀ : y ≤ W) (w₁ : W=y ∨ W+z+l=y+m) : e*W+α ≤ e*N := by
  have pair (u v : ℚ) (hu : 2*N^2 < b*m+e*u) (hv : 2*N^2 < b*p+e*v) :
      2*e*L+2*α+2*e*(q-N) < e*(u+v) := by
    linarith only [hu, hv, defα, mul_le_mul_of_nonneg_left sum (em.trans eb)]
  have reject (u v : ℚ) (h : 2*e*L+2*α+2*e*(q-N) < e*(u+v))
      (s : u+v ≤ 2*L) : False := by
    linarith only [h, al, mul_le_mul_of_nonneg_left s em, mul_le_mul_of_nonneg_left qN em]
  have ok (u v : ℚ) (h : 2*e*L+2*α+2*e*(q-N) < e*(u+v))
      (s : u+v+W ≤ 2*L+q) : e*W+α ≤ e*N := by
    linarith only [h, al, mul_le_mul_of_nonneg_left s em, mul_le_mul_of_nonneg_left qN em]
  rcases w₁ with hw | hw
  · rcases b₁ with hb | hb
    · have he : W+B+m ≤ 2*L+q := by linarith only [hw, hb, other, sum]
      linarith only [hB, defα, mul_le_mul_of_nonneg_left he em,
        mul_nonneg (sub_nonneg.mpr eb) (sub_nonneg.mpr mL)]
    · rcases c₀ with hc | hc
      · exact ok B C (pair B C hB hC) (by linarith only [hb, hc, hw, other, sum])
      · exact False.elim (reject B C (pair B C hB hC) (by linarith only [hb, hc, sum]))
  · have hz : z ≤ m := by linarith only [hw, w₀, ln]
    have hb : B=t := by
      rcases b₁ with h | h
      · exact h
      · linarith only [h, b₀, hz, row, mL, Lq]
    rcases d₀ with hd | hd
    · exact ok B D (pair B D hB hD) (by linarith only [hb, hd, hw, other, sum, ln])
    · exfalso
      apply reject A D (pair A D hA hD)
      rcases a₀ with ha | ha <;> linarith only [ha, hd, hz, sum]

-- The upper bound on W, combined with the two possible lower bounds
-- on c, rules out every value of the remaining row size.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma balance (N q d b c e k m l W : ℚ)
    (np : 0 < N) (qp : N < q) (dp : N < d)
    (em : 0 ≤ e) (eb : e ≤ b) (ed : e ≤ d)
    (rel : b+e = q+d) (kl : 2*k ≤ q) (ll : 0 ≤ l)
    (ml : 2*(m+q)+d ≤ 5*N)
    (lm : l=m ∨ l+e=c) (le : l ≤ m)
    (conditions : (e ≤ q ∧ 2*N^2+e*q < (c+k+q)*q) ∨
      (q ≤ e ∧ 2*N^2 < (c+k)*q ∧ k+3*N ≤ 3*q))
    (main : 2*N^2 < b*(m-l)+(e+l)*W)
    (bound : e*W+(2*N^2-b*((5*N-d)/2-q)-e*((5*N-d)/2-N)) ≤ e*N) : False := by
  let L := (5*N-d)/2-q
  let w := d-N
  let r := q-N
  let α := 2*N^2-b*L-e*(L+q-N)
  let H := 2*N-e-L
  have wp : 0 ≤ w := sub_nonneg.mpr dp.le
  have rp : 0 ≤ r := sub_nonneg.mpr qp.le
  have hL : m ≤ L := by unfold L; linarith only [ml]
  have be : b = N+w/2+H := by unfold w H L; linarith only [rel]
  have hp : r ≤ 2*H := by unfold r H L; linarith only [rel, eb]
  have alpha : 2*α = w^2+w*r+2*(d-e)*r+2*r^2 := by
    unfold α L w r
    rw [show b = q+d-e by linarith only [rel]]
    ring
  have ap : 0 < α := by
    linarith only [alpha, mul_nonneg wp rp, mul_nonneg (sub_nonneg.mpr ed) rp,
      sq_nonneg r, sq_pos_of_pos (show 0 < w from sub_pos.mpr dp)]
  have bw : e*W+α ≤ e*N := by
    unfold α L
    linarith only [bound]
  have wn : W ≤ N := by
    by_contra! h
    linarith only [bw, ap, mul_le_mul_of_nonneg_left h.le em]
  have goal : 2*N^2+α < b*(m-l)+(e+l)*N := by
    linarith only [main, bw, mul_le_mul_of_nonneg_left wn ll]
  have bn : 2*N^2+α < b*(L-l)+(e+l)*N := by
    linarith only [goal, mul_le_mul_of_nonneg_left hL (em.trans eb)]
  have Np : 0 ≤ N := np.le
  rcases lm with h | h
  · rw [← h] at goal
    linarith only [goal, ap, mul_le_mul_of_nonneg_left (show e+l ≤ 2*N by
      unfold L at hL; linarith only [rel, eb, qp, h, hL]) Np]
  let u := L-l
  have up : 0 ≤ u := sub_nonneg.mpr (le.trans hL)
  have ul : u ≤ L := sub_le_self _ ll
  have basic : 2*N*H+2*α < (w+2*H)*u := by
    have hu : L-l = u := rfl
    rw [hu, be] at bn
    have hl : l = 2*N-e-H-u := by unfold u H; ring
    rw [hl] at bn
    linarith only [bn]
  have tangent : (2*N-2*r)*q ≤ 2*N^2 := by
    unfold r
    linarith only [sq_nonneg (q-N)]
  have pq : 0 < q := np.trans qp
  have lu : u+l=L := by unfold u; ring
  have Lw : 2*L+w+2*r=2*N := by unfold L w r; ring
  have rq : q=N+r := by unfold r; ring
  have Lh : H+e+L=2*N := by unfold H; ring
  rcases conditions with ⟨eq,hc⟩ | ⟨qe,hc,hk⟩
  · have cl : 2*N-2*r+e ≤ c+k+q := by
      apply le_of_mul_le_mul_right _ pq
      linarith only [hc, tangent]
    have ub : 2*u ≤ N+5*r-w := by
      linarith only [h, lu, Lw, rq, cl, kl]
    have uh : w ≤ 2*H := by unfold w H L; linarith only [eq]
    have un : u ≤ N := by linarith only [ul, Lw, wp, rp]
    linarith only [basic, alpha, mul_nonneg (sub_nonneg.mpr uh) (sub_nonneg.mpr un),
      mul_le_mul_of_nonneg_left ub wp, sq_nonneg (w-r), mul_nonneg (sub_nonneg.mpr ed) rp]
  · have cl : 2*N-2*r ≤ c+k := by
      apply le_of_mul_le_mul_right _ pq
      linarith only [hc, tangent]
    have ub : 2*u ≤ 9*r := by
      linarith only [h, lu, Lh, rq, cl, hk, hp]
    have un : 4*u ≤ 3*N := by
      have wr : r ≤ w := by unfold r w; linarith only [qe, ed]
      linarith only [ub, ul, Lw, wr]
    have ub₂ : u^2 ≤ 4*N*r := by
      linarith only [mul_le_mul ub un (by positivity) (by positivity),
        mul_nonneg Np rp]
    have al : (w+r)^2 ≤ 2*α := by
      have hh : w ≤ r+2*(d-e) := by unfold w r; linarith only [rel, eb]
      linarith only [alpha, mul_le_mul_of_nonneg_right hh rp]
    linarith only [basic, ub₂, al, sq_nonneg (u-2*(w+r)),
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (show u ≤ N by linarith only [un, Np]))]

-- An exterior test takes b vertices in one direction, and j vertices
-- in a direction from the other pair. Leave the opposite corner intact.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private def Test (n d x y z b c : ℕ) : Prop :=
  ∀ j X Y Z : ℕ, j ≤ c → X ≤ x → Y ≤ y → Z ≤ z →
    x+y+z+d ≤ b+j+X+Y+Z → n^2 < 50*(b*(X+Z)+j*(X+Y))

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma row_size {n d q x y z t b c e : ℕ}
    (c₁ : Test n d x y z b c) (c₂ : Test n d z t x b e)
    (ord : e ≤ b) (ce : e ≤ c) (eq : b+e=q+d)
    (half : x+y+z+t+d = n/2) : q ≤ x+z := by
  by_contra! h
  let Y := min y (x+y+z+t-q)
  let T := x+y+z+t-q-Y
  have hc := c₁ e 0 Y 0 ce (Nat.zero_le _) (by unfold Y; omega) (Nat.zero_le _)
    (by unfold Y; omega)
  have he := c₂ e 0 T 0 le_rfl (Nat.zero_le _) (by unfold T Y; omega) (Nat.zero_le _)
    (by unfold T Y; omega)
  simp at hc he
  by_cases large : x+y+z+t ≤ q
  · have hy : Y=0 := by unfold Y; omega
    simp [hy] at hc
  have lo : 2*(2*e+Y+T) ≤ n := by unfold T Y; omega
  have ub : 32*e*(Y+T) ≤ n^2 := by
    have hh := Nat.mul_le_mul lo lo
    zify at hh ⊢
    linarith only [hh, sq_nonneg (2*(e:ℤ)-Y-T)]
  linarith only [hc, he, ub, Nat.zero_le (n^2)]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma select_row {n d q x y z b c e m : ℕ}
    (test : Test n d x y z b c) (eq : b+e=q+d) (row : x+z=q+m)
    (l : ℕ) (hl : l ≤ m) (hc : e+l ≤ c) :
    n^2 < 50*(b*(m-l)+(e+l)*(y+(m-l-z))) := by
  let X := m-l-z
  let Z := m-l-X
  have hs : X+Z=m-l := by unfold Z X; omega
  have h := test (e+l) X y Z hc (by unfold X; omega) le_rfl (by unfold Z X; omega)
    (by omega)
  rw [hs, add_comm X y] at h
  exact h

-- Keep each truncated subtraction out of the larger inequality context.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma spill (a b c : ℕ) :
    a + (b-c) = a ∨ a + (b-c) + c = a+b := by omega

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma spill_more (a b c l : ℕ) :
    a + (b-l-c) = a ∨ a + (b-l-c) + c + l = a+b := by omega

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma inc_cases (m c e : ℕ) (he : e ≤ c) :
    min m (c-e) = m ∨ min m (c-e)+e = c := by omega

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma lighter {n d q x y z t b c e m p k : ℕ}
    (xx : Test n d x y z b c) (zz : Test n d z t x b e)
    (yy : Test n d y x t b c) (tt : Test n d t z y b e)
    (ord : e ≤ b) (ce : e ≤ c) (ed : e ≤ d) (eq : b+e=q+d)
    (half : x+y+z+t+d=n/2) (row : x+z=q+m) (other : y+t=q+p) (mp : m ≤ p)
    (nn : 0 < n) (nq : n < 10*q) (nd : n < 10*d) (kq : 2*k ≤ q)
    (alt : (e ≤ q ∧ n^2+50*e*q < 50*(c+k+q)*q) ∨
      (q ≤ e ∧ n^2 < 50*(c+k)*q ∧ 10*k+3*n ≤ 30*q)) : False := by
  let l := min m (c-e)
  have lm : l ≤ m := min_le_left _ _
  have lc : e+l ≤ c := by clear * - ce; unfold l; omega
  let A := y+(m-z)
  let B := t+(m-x)
  let C := x+(p-t)
  let D := z+(p-y)
  let W := y+(m-l-z)
  have hA : n^2 < 50*(b*m+e*A) := by
    simpa [A] using select_row xx eq row 0 (Nat.zero_le _) (by simpa using ce)
  have hB : n^2 < 50*(b*m+e*B) := by
    simpa [B] using select_row zz eq ((add_comm z x).trans row) 0 (Nat.zero_le _) (by simp)
  have hC : n^2 < 50*(b*p+e*C) := by
    simpa [C] using select_row yy eq other 0 (Nat.zero_le _) (by simpa using ce)
  have hD : n^2 < 50*(b*p+e*D) := by
    simpa [D] using select_row tt eq ((add_comm t y).trans other) 0 (Nat.zero_le _) (by simp)
  have hW : n^2 < 50*(b*(m-l)+(e+l)*W) := select_row xx eq row l lm lc
  let N := (n : ℚ)/10
  let L := (5*N-d)/2-q
  let α := 2*N^2-b*L-e*(L+q-N)
  have np : 0 < N := by unfold N; positivity
  have qp : N < q := by
    have hn : (n : ℚ) < 10*(q:ℚ) := by exact_mod_cast nq
    unfold N
    linarith only [hn]
  have dp : N < d := by
    have hn : (n : ℚ) < 10*(d:ℚ) := by exact_mod_cast nd
    unfold N
    linarith only [hn]
  have em : (0 : ℚ) ≤ (e:ℚ) := by positivity
  have eb : (e : ℚ) ≤ b := by exact_mod_cast ord
  have de : (e : ℚ) ≤ d := by exact_mod_cast ed
  have rel : (b:ℚ)+e=(q:ℚ)+d := by exact_mod_cast eq
  have sum : (m:ℚ)+p ≤ 2*L := by
    have h : (2:ℚ)*((m:ℚ)+p+2*(q:ℚ)+d) ≤ n := by
      exact_mod_cast (show 2*(m+p+2*q+d) ≤ n by clear * - half row other; omega)
    unfold L N
    linarith only [h]
  have mL : (m:ℚ) ≤ L := by
    have h : (m:ℚ) ≤ p := by exact_mod_cast mp
    linarith only [sum, h]
  have al : 0 < α := by
    have alpha : 2*α = ((d:ℚ)-N)^2+((d:ℚ)-N)*(q-N)+2*(d-(e:ℚ))*(q-N)+2*((q:ℚ)-N)^2 := by
      unfold α L
      rw [show (b:ℚ)=q+(d:ℚ)-e by linarith only [rel]]
      ring
    linarith only [alpha, mul_nonneg (sub_nonneg.mpr dp.le) (sub_nonneg.mpr qp.le),
      mul_nonneg (sub_nonneg.mpr de) (sub_nonneg.mpr qp.le),
      sq_nonneg ((q:ℚ)-N), sq_pos_of_pos (sub_pos.mpr dp)]
  have scale (r s u : ℕ) (h : n^2 < 50*(b*r+s*u)) :
      2*N^2 < b*(r:ℚ)+s*(u:ℚ) := by
    have h' : (n:ℚ)^2 < 50*(b*(r:ℚ)+s*(u:ℚ)) := by exact_mod_cast h
    unfold N
    linarith only [h']
  have bw := exposure N q b e L α m p x y z t l A B C D W em eb (by positivity)
    al rfl qp.le mL sum (by unfold L; linarith only [dp, qp, np])
    (by exact_mod_cast row) (by exact_mod_cast other)
    (scale m e A hA) (by exact_mod_cast (spill y m z))
    (scale m e B hB) (by exact_mod_cast (show t ≤ B from Nat.le_add_right _ _))
    (by exact_mod_cast (spill t m x))
    (scale p e C hC) (by exact_mod_cast (spill x p t))
    (scale p e D hD) (by exact_mod_cast (spill z p y))
    (by exact_mod_cast (show y ≤ W from Nat.le_add_right _ _))
    (by exact_mod_cast (spill_more y m z l))
  refine balance N q d b c e k m l W np qp dp em eb de rel (by exact_mod_cast kq)
    (by positivity) (by unfold L at mL; linarith only [mL])
    (by exact_mod_cast (inc_cases m c e ce))
    (by exact_mod_cast lm) ?_ ?_ ?_
  · rcases alt with ⟨le,h⟩ | ⟨le,h,hk⟩
    · have h' : (n:ℚ)^2+50*(e:ℚ)*q < 50*((c:ℚ)+k+q)*q := by exact_mod_cast h
      left
      refine ⟨by exact_mod_cast le, ?_⟩
      unfold N
      linarith only [h']
    · have h' : (n:ℚ)^2 < 50*((c:ℚ)+k)*q := by exact_mod_cast h
      have hk' : (10:ℚ)*k+3*(n:ℚ) ≤ 30*(q:ℚ) := by exact_mod_cast hk
      right
      refine ⟨by exact_mod_cast le, ?_, ?_⟩
      · unfold N
        linarith only [h']
      · unfold N
        linarith only [hk']
  · have hs := scale (m-l) (e+l) W hW
    rw [Nat.cast_sub lm, Nat.cast_add] at hs
    exact hs
  · unfold α L at bw
    linarith only [bw]


-- Both uses of the threshold n/10 reduce to the same quadratic.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma threshold {n d : ℕ} (h : 10*d ≤ n) :
    25*n*d ≤ 2*n^2+50*d^2 := by
  have h₀ : 5*d ≤ 2*n := by omega
  zify at h₀ h ⊢
  linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h)]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma large {n d x y z t a b c e f k o : ℕ}
    (demand : Demand n x y z t a b c e f k o)
    (half : x+y+z+t+d = n/2) (ab : b ≤ a) (hb : d ≤ b) : n < 10*d := by
  have h₁ := demand x y z t d 0 0 0 0 0 0
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, hb.trans ab, Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, Or.inr rfl⟩ (by simpa using half.ge)
  have h₂ := demand x y z t 0 d 0 0 0 0 0
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, Nat.zero_le _, hb, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, Or.inr rfl⟩ (by simpa using half.ge)
  simp [cost] at h₁ h₂
  by_contra! h
  linarith only [h₁, h₂, threshold h, Nat.mul_le_mul_left d
    (show 2*(x+y+z+t+d) ≤ n by omega)]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma mixed {n Q x y z t a b c e f k o : ℕ}
    (demand : Demand n x y z t a b c e f k o)
    (ce : e ≤ c) (kf : k ≤ f)
    (sz : a+c+f+o+k+Q=n/2) (room : n/2+Q ≤ x+y+z+t+b+e) :
    n^2 + 50*min e Q*(f+o) < 50*(c*Q+f*(min e k)+(f+o)*Q) := by
  have enough : Q ≤ min e Q+y+t := by
    by_contra! h
    have hh := demand x 0 z 0 0 b 0 0 0 0 0
      ⟨le_rfl, Nat.zero_le _, le_rfl, Nat.zero_le _, Nat.zero_le _, le_rfl, Nat.zero_le _,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, Or.inr rfl⟩ (by omega)
    simp [cost] at hh
  obtain ⟨Y,T,hy,ht,hyt⟩ := splitCell (show Q-min e Q ≤ y+t by omega)
  have h : Y+T+min e Q = Q := by omega
  have hh := demand 0 Y 0 T a 0 c (min e Q) f k o
    ⟨Nat.zero_le _, hy, Nat.zero_le _, ht, le_rfl, Nat.zero_le _, le_rfl,
      min_le_left _ _, le_rfl, le_rfl, le_rfl, kf, Or.inl rfl⟩ (by omega)
  simp [cost] at hh
  linarith only [hh, Nat.mul_le_mul_right T ((min_le_left e Q).trans ce),
    congrArg (fun u => (c+f+o)*u) h]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma no_small {n a c e f k o Q : ℕ}
    (fit : 2*(a+c+f+o+k+Q) ≤ n)
    (ca : n^2 < 50*(a*Q+f*k))
    (cb : n^2+50*min e Q*(f+o) < 50*(c*Q+f*k+(f+o)*Q))
    (r : f+o ≤ Q) (jk : k ≤ min e Q) : n < 10*Q := by
  by_contra! h
  linarith only [ca, cb, threshold h, Nat.mul_le_mul_left Q fit,
    Nat.mul_le_mul_right (f+o) jk, Nat.mul_le_mul_left k r, Nat.zero_le (o*k)]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma alternatives {n a c e f k o Q q : ℕ}
    (fit : 2*(a+c+f+o+k+Q) ≤ n)
    (ca : n^2 < 50*(a*Q+f*k))
    (cb : n^2+50*min e Q*(f+o) < 50*(c*Q+f*k+(f+o)*Q))
    (r : f+o ≤ Q) (Qk : 2*k ≤ Q) (bottom : n < 10*Q)
    (hn : 0 < n) (qQ : Q ≤ q) :
    (e ≤ q ∧ n^2+50*e*q < 50*(c+k+q)*q) ∨
    (q ≤ e ∧ n^2 < 50*(c+k)*q ∧ 10*k+3*n ≤ 30*q) := by
  have cc := Nat.mul_le_mul_left c qQ
  have fk := Nat.mul_le_mul_right k (show f ≤ q by omega)
  rcases le_total e q with h | h
  · left
    refine ⟨h, ?_⟩
    have rect : (f+o)*Q+e*q ≤ (f+o)*min e Q+q*q := by
      by_cases le : e ≤ Q
      · rw [min_eq_left le]
        have rq : f+o ≤ q := r.trans qQ
        zify at rq h qQ ⊢
        linarith only [mul_nonneg (sub_nonneg.mpr rq) (sub_nonneg.mpr h),
          mul_le_mul_of_nonneg_left qQ (show 0 ≤ (f:ℤ)+o by positivity)]
      · rw [min_eq_right (show Q ≤ e by omega)]
        linarith only [Nat.mul_le_mul_right q h]
    linarith only [cb, cc, fk, rect]
  · rw [min_eq_right (qQ.trans h)] at cb
    right
    refine ⟨h, by linarith only [cb, cc, fk], ?_⟩
    have ub : 2*n^2+50*Q*k+50*Q^2 < 25*n*Q := by
      linarith only [ca, cb, Nat.mul_le_mul_left Q fit,
        Nat.mul_le_mul_right (f+o) Qk, Nat.zero_le (o*k)]
    apply le_of_mul_le_mul_left _ hn
    have sq : 20*n*Q ≤ n^2+100*Q^2 := by
      zify
      linarith only [sq_nonneg ((n:ℤ)-10*Q)]
    linarith only [sq, ub, Nat.mul_le_mul_right k bottom.le, Nat.mul_le_mul_left n qQ]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma outside {n d q x y z t a b c e f k o : ℕ}
    (demand : Demand n x y z t a b c e f k o)
    (half : x+y+z+t+d = n/2)
    (ab : b ≤ a) (eb : e ≤ b) (ce : e ≤ c) (ed : e ≤ d)
    (rel : b+e=q+d) (hn : 0 < n) (nq : n < 10*q) (nd : n < 10*d) (kq : 2*k ≤ q)
    (alt : (e ≤ q ∧ n^2+50*e*q < 50*(c+k+q)*q) ∨
      (q ≤ e ∧ n^2 < 50*(c+k)*q ∧ 10*k+3*n ≤ 30*q)) : False := by
  have xx : Test n d x y z b c := by
    intro J X Y Z cj hx hy hz size
    have hh := demand X Y Z t b 0 J 0 0 0 0
      ⟨hx,hy,hz,le_rfl,ab,Nat.zero_le _,cj,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,
        Nat.zero_le _,le_rfl, Or.inr rfl⟩ (by clear * - half size; omega)
    simpa [cost] using hh
  have zz : Test n d z t x b e := by
    intro J X Y Z cj hx hy hz size
    have hh := demand Z y X Y b 0 0 J 0 0 0
      ⟨hz,le_rfl,hx,hy,ab,Nat.zero_le _,Nat.zero_le _,cj,Nat.zero_le _,Nat.zero_le _,
        Nat.zero_le _,le_rfl, Or.inr rfl⟩ (by clear * - half size; omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  have yy : Test n d y x t b c := by
    intro J X Y Z cj hx hy hz size
    have hh := demand Y X z Z 0 b J 0 0 0 0
      ⟨hy,hx,le_rfl,hz,Nat.zero_le _,le_rfl,cj,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,
        Nat.zero_le _,le_rfl, Or.inr rfl⟩ (by clear * - half size; omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  have tt : Test n d t z y b e := by
    intro J X Y Z cj hx hy hz size
    have hh := demand x Z Y X 0 b 0 J 0 0 0
      ⟨le_rfl,hz,hy,hx,Nat.zero_le _,le_rfl,Nat.zero_le _,cj,Nat.zero_le _,Nat.zero_le _,
        Nat.zero_le _,le_rfl, Or.inr rfl⟩ (by clear * - half size; omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  have flipped : y+x+t+z+d = n/2 := by clear * - half; omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (row_size xx zz eb ce rel half)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (row_size yy tt eb ce rel flipped)
  rcases le_total u v with h | h
  · exact lighter xx zz yy tt eb ce ed rel half hu hv h hn nq nd kq alt
  · exact lighter yy tt xx zz eb ce ed rel flipped hv hu h hn nq nd kq alt

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma innerCase (n x y z t a b c e f k o : ℕ)
    (tot : x+y+z+t+a+b+c+e+f+k+o = n)
    (ab : b ≤ a) (ce : e ≤ c) (kf : k ≤ f) (eb : e ≤ b) (alpha : 5*(x+y+z+t) ≤ 2*n)
    (wall : 2*(x+y+z+t+e) ≤ n)
    (demand : Demand n x y z t a b c e f k o) : False := by
  let d := n/2-(x+y+z+t)
  have half : x+y+z+t+d = n/2 := by unfold d; omega
  let D := n - n/2 - (x+y+z+t)
  have eqD : x+y+z+t+D+n/2 = n := by unfold D; omega
  have ed : e ≤ d := by omega
  have dD : d ≤ D := by omega
  have deficit : a+c+f+o < n/2 := by
    by_contra! h
    have hh := demand 0 0 0 0 a 0 c 0 f 0 o
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, Nat.zero_le _,
        le_rfl, Nat.zero_le _, le_rfl, Nat.zero_le _, le_rfl, Nat.zero_le _, Or.inl rfl⟩ (by simpa using h)
    simp [cost] at hh
  let p := n/2-(a+c+f+o)
  have ep : a+c+f+o+p = n/2 := by unfold p; omega
  have sp : p+D = b+e+k := by omega
  have inner (i j l : ℕ) (ib : i ≤ b) (je : j ≤ e) (lk : l ≤ k) (sz : p ≤ i+j+l) :
      n^2 < 50*(a*i+c*j+f*l) := by
    have h := demand 0 0 0 0 a i c j f l o
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, ib, le_rfl,
        je, le_rfl, lk, le_rfl, lk.trans kf, Or.inl rfl⟩ (by clear * - ep sz; omega)
    simp [cost] at h
    exact lt_of_lt_of_le h (by gcongr; exact min_le_right _ _)
  have hd : d ≤ b → n < 10*d := large demand half ab
  have sm (h : 10*D ≤ n) : b < d := by
    by_contra! hb
    have hh := hd hb
    omega
  have pn : 5*p ≤ n := by omega
  -- Unlike the three-pair case, the total k of the remaining minorities
  -- may exceed the second largest minority e. Each large-side vertex
  -- still has at most e neighbors on the small side of the tail.
  by_cases ke : k ≤ e
  case neg =>
    by_cases pk : p ≤ 3*e
    · exact triples eb le_rfl pk pn (by omega) (fun i j l hi hj hl =>
        inner i j l hi hj (by omega))
    by_cases full : p ≤ k+e
    · have hh := demand 0 0 0 0 a 0 c e f k o (by omega) (by omega)
      simp [cost, min_eq_left (show e ≤ k by omega)] at hh
      have h₀ : 10*p ≤ 3*n := by omega
      have sub : 25*n*p ≤ 3*n^2+50*p^2 := by
        zify at h₀ pn ⊢
        linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr pn)]
      linarith only [sub, hh, Nat.mul_le_mul_left (c+f) (show 3*e ≤ p by omega),
        Nat.mul_le_mul_left p (show 2*(c+f+p) ≤ n by omega)]
    let Q := p-k
    have eq : Q+k = p := by unfold Q; omega
    have nd := hd (by omega)
    have cb := mixed (Q := Q) demand ce kf (by omega) (by omega)
    rw [min_eq_left (show e ≤ k by omega), min_eq_left (show e ≤ Q by omega)] at cb
    have z₀ := product_bound (n := n) (a := Q) (b := c+f+o) (by omega)
    linarith only [cb, z₀, Nat.zero_le (e*o)]
  by_cases pk : p ≤ 3*k
  · exact triples (ke.trans eb) ke pk pn (by omega) inner
  let Q := p-k
  have eq : Q+k = p := by unfold Q; omega
  have Qk : 2*k ≤ Q := by omega
  have sz : a+c+f+o+k+Q=n/2 := by omega
  have fit : 2*(a+c+f+o+k+Q) ≤ n := by omega
  have ca : n^2 < 50*(a*Q+f*k) := by
    simpa using inner Q 0 k (by omega) (Nat.zero_le _) le_rfl (by omega)
  have low (qe : Q ≤ e) (hbr : 10*Q ≤ n ∨ (Q ≤ f+o ∧ 5*(Q+k) ≤ n)) : False := by
    have h₂ := inner 0 Q k (Nat.zero_le _) qe le_rfl (by omega)
    simp only [mul_zero, zero_add] at h₂
    exact doubles Qk (by omega) hbr ca h₂
  by_cases small : 10*D ≤ n
  · have hb := sm small
    exact low (by omega) (.inl (by omega))
  have cb := mixed (Q := Q) demand ce kf sz (by omega)
  rw [min_eq_right ke] at cb
  by_cases r : Q ≤ f+o
  · by_cases qe : Q ≤ e
    · exact low qe (.inr ⟨r, by omega⟩)
    rw [min_eq_left (show e ≤ Q by omega)] at cb
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le ce
    have z₀ := product_bound (n := n) (a := Q) (b := f+o+k+v) (by omega)
    have cross : e*Q+k*(f+o) ≤ e*(f+o)+k*Q := by
      zify at ke r ⊢
      linarith only [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr ke)]
    linarith only [cb, z₀, cross, Nat.zero_le (o*k), congrArg (fun s => s*Q) hv]
  have rq : f+o ≤ Q := by omega
  have bottom := no_small fit ca cb rq (le_min ke (by omega))
  -- The outer construction removes q vertices. At odd n this is one
  -- more than Q, because the construction starts on the opposite side.
  let q := b+e-d
  have rel : b+e=q+d := by unfold q; omega
  have nd : n < 10*d := by
    by_cases h : d ≤ b
    · exact hd h
    · omega
  have qQ : Q ≤ q := by omega
  have hn : 0 < n := by omega
  have alt := alternatives fit ca cb rq Qk bottom hn qQ
  exact outside demand half ab eb ce ed rel hn (by omega) nd (by omega) alt

-- x touches both chosen directions, y only the first, z only the second,
-- t neither. The two chosen directions do not meet each other.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private def Obstruction (n d x y z t a b : ℕ) : Prop :=
  ∀ i j X Y Z T : ℕ, i ≤ a → j ≤ b → X ≤ x → Y ≤ y → Z ≤ z → T ≤ t →
    x+y+z+t+d ≤ i+j+X+Y+Z+T → n^2 < 50 * (i*(X+Y)+j*(X+Z))

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma squares (a b : ℕ) : 2*a*b ≤ a^2+b^2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b)]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma cell {n d x y z t a b : ℕ}
    (h : Obstruction n d x y z t a b) (ha : d ≤ a) (hb : d ≤ b)
    (hs : 2*(x+y+z+t+d) ≤ n) (hd : n < 10*d) (lower : 2*d ≤ x+y+z+t)
    (order : x ≤ t ∨ x < d) : 10*t < n := by
  by_cases hx : d ≤ x
  · have hxt : x ≤ t := by omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hx
    have hc := h d d r y z t ha hb (by omega) le_rfl le_rfl le_rfl (by omega)
    have h₀ : 2*(2*r+y+z+3*d) ≤ n := by omega
    have h₁ := Nat.mul_le_mul_left d h₀
    -- (10d-n)(15d-n) is nonnegative.
    have cross : 25*n*d ≤ 150*d^2+n^2 := by
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show n ≤ 10*d by omega)
      obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show n ≤ 15*d by omega)
      nlinarith only [Nat.zero_le (u*v), congrArg (fun k => k*v) hu,
        congrArg (fun k => k*n) hv, congrArg (fun k => k*d) hv]
    nlinarith only [hc, h₁, cross]
  · let T := min t (x+y+z+t-d)
    let Y := min y (x+y+z+t-d-T)
    let Z := x+y+z+t-d-T-Y
    have hc := h d d 0 Y Z T ha hb (Nat.zero_le _)
      (by unfold Y; omega) (by unfold Z Y T; omega) (by unfold T; omega)
      (by unfold Z Y T; omega)
    have hyz : 0 < Y+Z := by
      by_contra! h₀
      have hY : Y = 0 := by omega
      have hZ : Z = 0 := by omega
      simp [hY, hZ] at hc
    have hh : 2*(Y+Z+2*d+t) ≤ n := by dsimp only [Z, Y, T] at hyz ⊢; omega
    by_contra! ht
    nlinarith only [hc, Nat.mul_le_mul_left d hh,
      Nat.mul_le_mul_left d ht, squares n (10*d)]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma charge {n d x y z t a b : ℕ}
    (h : Obstruction n d x y z t a b) (ha : d ≤ a) (hb : d ≤ b)
    (hx : 10*x < n) (hy : 10*y < n) (hz : 10*z < n)
    (hd : n < 10*d) (upper : 6*d ≤ n) :
    n^2 + 50*a^2 + 10*n*d < 50*d*(x+y+z) + 10*n*a := by
  have ha' : a < x+y := by
    by_contra! hc
    have ht := h (x+y) d 0 0 z t hc hb (Nat.zero_le _) (Nat.zero_le _)
      le_rfl le_rfl (by omega)
    nlinarith only [ht, Nat.mul_le_mul upper (show 10*z ≤ n by omega)]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ha'.le
  have he := h a d 0 r z t le_rfl hb (Nat.zero_le _) (by omega) le_rfl le_rfl (by omega)
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le ha
  have hxy : 5*(x+y) ≤ n := by omega
  nlinarith only [he, Nat.mul_le_mul_left w hxy, congrArg (fun k => k*a) hr,
    congrArg (fun k => k*(x+y)) hw, congrArg (fun k => k*n) hw]


-- The two complementary candidates delete d vertices in one of the
-- first two inner pairs. Use the larger of the two pair sums.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma algebra (n d s a b c e f k o : ℚ)
    (hn : 0 ≤ n) (hs : 0 ≤ s) (hd : n < 10*d)
    (fa : 0 ≤ f) (ka : 0 ≤ k) (oa : 0 ≤ o)
    (tot : s+a+b+c+e+f+k+o = n) (sl : 2*(s+d) ≤ n)
    (ab : b ≤ a) (ce : e ≤ c) (db : d ≤ b) (de : d ≤ e)
    (agg : 4*n^2+50*(a^2+b^2+c^2+e^2)+40*n*d < 150*d*s+10*n*(a+b+c+e))
    (h₁ : n^2+50*a*d < 50*(a*b+c*e+f*k))
    (h₂ : n^2+50*c*d < 50*(a*b+c*e+f*k)) : False := by
  let D := 10*d-n
  let M := a+b+c+e-4*d
  let L := n-2*(s+d)
  have dp : 0 ≤ D := by unfold D; linarith
  have mp : 0 ≤ M := by unfold M; linarith
  have lp : 0 ≤ L := by unfold L; linarith
  have ll : L ≤ n := by unfold L; linarith
  have sum4 : (a+b+c+e)^2 ≤ 4*(a^2+b^2+c^2+e^2) := by
    linarith only [sq_nonneg (a-b), sq_nonneg (c-e), sq_nonneg (a+b-c-e)]
  have pow : 100*M^2+80*D*M+28*D^2+60*n*L+60*D*L < 4*n*D := by
    unfold M D L
    linarith only [agg, sum4]
  have bd : 7*D ≤ n := by
    by_contra! h
    linarith only [pow, mul_nonneg dp (sub_nonneg.mpr h.le), sq_nonneg M,
      mul_nonneg dp mp, mul_nonneg hn lp, mul_nonneg dp lp]
  have bm : 25*M ≤ n := by
    by_contra! h
    linarith only [pow, sq_nonneg (n-14*D), mul_nonneg dp mp,
      mul_nonneg hn lp, mul_nonneg dp lp, sq_nonneg n,
      mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 25*M+n by linarith)]
  have pair : 4*f*k ≤ (f+k+o)^2 := by
    linarith only [sq_nonneg (f-k), mul_nonneg oa (show 0 ≤ 2*f+2*k+o by linarith)]
  have upper : n^2*8 < 50*((4*d+M)*(2*d+M)+2*(f+k+o)^2) := by
    unfold M at bm ⊢
    rcases le_total (c+e) (a+b) with h | h
    · have hp : 0 ≤ 2*d-(a+b-(c+e)) := by linarith
      linarith only [h₁, pair, sq_nonneg (a-b), sq_nonneg (c-e),
        mul_nonneg (sub_nonneg.mpr h) hp,
        mul_nonneg (show 0 ≤ d by linarith) (sub_nonneg.mpr ab)]
    · have hp : 0 ≤ 2*d-(c+e-(a+b)) := by linarith
      linarith only [h₂, pair, sq_nonneg (a-b), sq_nonneg (c-e),
        mul_nonneg (sub_nonneg.mpr h) hp,
        mul_nonneg (show 0 ≤ d by linarith) (sub_nonneg.mpr ce)]
  have fk : f+k+o = n/5-3*D/10-M+L/2 := by unfold M D L; linarith
  have dd : d = (D+n)/10 := by unfold D; ring
  rw [fk, dd] at upper
  linarith only [upper, pow, mul_nonneg mp (sub_nonneg.mpr bm),
    mul_nonneg mp (sub_nonneg.mpr bd), mul_nonneg lp (sub_nonneg.mpr ll),
    sq_nonneg D, mul_nonneg hn dp, mul_nonneg hn mp, mul_nonneg hn lp,
    mul_nonneg dp lp, mul_nonneg mp lp]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma outerCase (n d x y z t a b c e f k o : ℕ)
    (tot : x+y+z+t+a+b+c+e+f+k+o = n) (half : x+y+z+t+d = n/2)
    (wall : n ≤ 2*(x+y+z+t+e))
    (ab : b ≤ a) (ce : e ≤ c) (eb : e ≤ b) (de : d ≤ e)
    (h₁ : Obstruction n d x z y t a c)
    (h₂ : Obstruction n d y x t z c b)
    (h₃ : Obstruction n d t y z x b e)
    (h₄ : Obstruction n d z t x y e a)
    (core₁ : n^2 < 50*(a*(b-d)+c*e+f*k))
    (core₂ : n^2 < 50*(a*b+c*(e-d)+f*k)) : False := by
  have da : d ≤ a := by omega
  have db : d ≤ b := by omega
  have dc : d ≤ c := by omega
  have lower : 2*d ≤ x+y+z+t := by omega
  have upper : 6*d ≤ n := by omega
  have sl : 2*(x+y+z+t+d) ≤ n := by omega
  have hd : n < 10*d := by
    by_contra! hk
    have hu := h₁ d 0 x z y t da (Nat.zero_le _) le_rfl le_rfl le_rfl le_rfl (by omega)
    have hv := h₃ d 0 t y z x db (Nat.zero_le _) le_rfl le_rfl le_rfl le_rfl (by omega)
    have cross : 25*n*d ≤ 2*n^2+50*d^2 := by
      zify at hk ⊢
      linarith only [mul_nonneg (sub_nonneg.mpr hk)
        (show 0 ≤ 2*(n : ℤ)-5*d by linarith)]
    linarith only [hu, hv, cross, Nat.mul_le_mul_left d sl]
  have hxt : 10*x < n ∧ 10*t < n := by
    rcases le_total x t with h | h
    · have ht := cell h₁ da dc (by omega) hd (by omega) (.inl h)
      omega
    · have hx := cell h₃ db de (by omega) hd (by omega) (.inl h)
      omega
  have hyz : 10*y < n ∧ 10*z < n := by
    rcases le_total y z with h | h
    · have hz := cell h₂ dc db (by omega) hd (by omega) (.inl h)
      omega
    · have hy := cell h₄ de da (by omega) hd (by omega) (.inl h)
      omega
  have agg : 4*n^2+50*(a^2+b^2+c^2+e^2)+40*n*d <
      150*d*(x+y+z+t)+10*n*(a+b+c+e) := by
    linarith only [charge h₁ da dc hxt.1 hyz.2 hyz.1 hd upper,
      charge h₂ dc db hyz.1 hxt.1 hxt.2 hd upper,
      charge h₃ db de hxt.2 hyz.1 hyz.2 hd upper,
      charge h₄ de da hyz.2 hxt.2 hxt.1 hd upper]
  have hc : n^2+50*a*d < 50*(a*b+c*e+f*k) := by
    have he : a*b = a*(b-d)+a*d := by rw [← mul_add, Nat.sub_add_cancel db]
    linarith only [he, core₁]
  have he : n^2+50*c*d < 50*(a*b+c*e+f*k) := by
    have hm : c*e = c*(e-d)+c*d := by rw [← mul_add, Nat.sub_add_cancel de]
    linarith only [hm, core₂]
  exact algebra n d (x+y+z+t) a b c e f k o
    (by positivity) (by positivity) (by exact_mod_cast hd)
    (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast tot) (by exact_mod_cast sl) (by exact_mod_cast ab)
    (by exact_mod_cast ce) (by exact_mod_cast db) (by exact_mod_cast de)
    (by exact_mod_cast agg) (by exact_mod_cast hc) (by exact_mod_cast he)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma countAll (n x y z t a b c e f k o : ℕ)
    (tot : x+y+z+t+a+b+c+e+f+k+o = n)
    (ab : b ≤ a) (ce : e ≤ c) (kf : k ≤ f) (eb : e ≤ b) (alpha : 5*(x+y+z+t) ≤ 2*n)
    (demand : Demand n x y z t a b c e f k o) : False := by
  rcases le_total (2*(x+y+z+t+e)) n with wall | wall
  · exact innerCase n x y z t a b c e f k o tot ab ce kf eb alpha wall demand
  let d := n/2 - (x+y+z+t)
  have half : x+y+z+t+d = n/2 := by unfold d; omega
  have de : d ≤ e := by omega
  refine outerCase n d x y z t a b c e f k o tot half wall ab ce eb de ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j X Y Z T hi hj hX hY hZ hT hcard
    have hh := demand X Z Y T i 0 j 0 0 0 0 (by omega) (by omega)
    simpa [cost] using hh
  · intro i j X Y Z T hi hj hX hY hZ hT hcard
    have hh := demand Y X T Z 0 j i 0 0 0 0 (by omega) (by omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  · intro i j X Y Z T hi hj hX hY hZ hT hcard
    have hh := demand T Y Z X 0 i 0 j 0 0 0 (by omega) (by omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  · intro i j X Y Z T hi hj hX hY hZ hT hcard
    have hh := demand Z T X Y j 0 0 i 0 0 0 (by omega) (by omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  · have hh := demand 0 0 0 0 a (b-d) c e f k o (by omega) (by omega)
    simp [cost] at hh
    exact lt_of_lt_of_le hh (by gcongr; exact min_le_right _ _)
  · have hh := demand 0 0 0 0 a b c (e-d) f k o (by omega) (by omega)
    simp [cost] at hh
    exact lt_of_lt_of_le hh (by gcongr; exact min_le_right _ _)

end PairedHalf

open PairedHalf Finset SimpleGraph

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem PairedHalf.sparse (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ)
 (f : V → Label k) (hf : ∀ v w, G.Adj v w → touch (f v) (f w)) :
 ∃ T : Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  classical
  have adj : ∀ v w, G.Adj v w → touch (f v) (f w) := hf
  obtain ⟨p, hp⟩ := makeTags G f adj
  by_contra bad
  have tot : cnt p 0 + cnt p 1 + cnt p 2 + cnt p 3 + cnt p 4 + cnt p 5 +
      cnt p 6 + cnt p 7 + cnt p 8 + cnt p 9 + cnt p 10 = Fintype.card V := by
    have h : ∑ i, cnt p i = Fintype.card V := by
      unfold cnt
      rw [sum_card_fiberwise_eq_card_filter]
      simp
    simpa [Fin.sum_univ_succ, add_assoc] using h
  obtain ⟨ab, ce, kf, eb⟩ := hp.2.2.2
  exact countAll _ _ _ _ _ _ _ _ _ _ _ _ tot ab ce kf eb
    (outerBound G f adj p hp bad) (boxes G p hp bad)
/- An integer coefficient checker can certify nonnegative quadratic inequalities on a simplex.
Arrays below use twice the symmetric polynomial matrix, avoiding any division in coefficient tests. -/
end

/- Module PairedConcreteWeighted -/
section
namespace PairedConcrete29
open Finset SimpleGraph H14Moment ErdosWeightedHom ErdosWeightedBlowups PairedHalf
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def masks : Array ℕ := #[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def adj (i j:Fin 16):Prop := ((masks[i.val]?).getD 0).testBit j.val = true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance decAdj (i j:Fin 16):Decidable (adj i j):=by unfold adj;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def host : SimpleGraph (Fin 16) where
 Adj:=adj
 symm:=⟨by exact (by decide +kernel : ∀i j:Fin 16,adj i j→ adj j i)⟩
 loopless:=⟨by exact (by decide +kernel : ∀i:Fin 16,¬adj i i)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance : DecidableRel host.Adj:=fun i j=> inferInstanceAs (Decidable (adj i j))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def label (i:Fin 16):Label 3:=
 if i.val=0∨i.val=15 then .inl none
 else if i.val≤6 then .inl (some (Fin.ofNat 3 ((i.val-1)/2),decide (i.val%2=0)))
 else .inr (fun j=>((masks[i.val]?).getD 0).testBit (2+2*j.val))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance decTouch {k:ℕ}(u v:Label k):Decidable (touch u v):=by
  rcases u with ( _ | ⟨i,s⟩ ) | e <;> rcases v with ( _ | ⟨j,t⟩ ) | f <;> simp only[touch] <;> infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem edgeMap : ∀i j:Fin 16,host.Adj i j→ touch (label i) (label j):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem all : All (Atom host):=by
 apply realOfFinite;intro b
 exact PairedHalf.sparse (Clones b) (cloneGraph host b) 3 (fun v=> label v.1) (fun u v h=> edgeMap u.1 v.1 h)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem weighted (w:Fin 16→ℝ)(non:∀i,0≤ w i)(mass:(∑i,w i)=1):
 ∃s:Fin 16→ℝ,(∀i,0≤ s i∧s i≤ w i)∧(∑i,s i)=1/2∧
 25*(∑i:Fin 16,∑j:Fin 16,if adj i j then s i*s j else 0)≤1:=by
 obtain ⟨s,bd,sz,cost⟩:=all w non
 have hq:qval (Atom host) s=∑i:Fin 16,∑j:Fin 16,if adj i j then s i*s j else 0:=by
  unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  by_cases h:adj i j
  · have hh:host.Adj i j:=h
    simp [Atom,hh,h]
  · have hh:¬host.Adj i j:=h
    simp [Atom,hh,h]
 have ht:totalW w=1:=mass
 rw[ht]at sz cost;rw[hq]at cost
 exact ⟨s,bd,sz,by simpa using cost⟩
end PairedConcrete29
end

namespace ErdosH9BoundaryPair28
open Finset H14Moment ErdosWeightedHom ErdosWeightedBlowups PairedConcrete29
theorem all:ErdosWeightedHom.All B3Fold.graph:=by
 intro w nn
 let f:Fin 15→ Fin 16:=Fin.castLE (by decide)
 apply ErdosWeightedHom.transfer B3Fold.graph (Atom PairedConcrete29.host) f w nn ?_ (PairedConcrete29.all (push f w) (positive f w nn))
 intro i j _ _
 have h:∀a b:Fin 15,B3Fold.graph a b=Atom PairedConcrete29.host (f a) (f b):=by decide +kernel
 exact (h i j).le
end ErdosH9BoundaryPair28

/- Module H9LowActual29 -/
section
/- The actual H9 low-neighbourhood weighted case, using exact checked boundary proofs. -/
namespace H9LowActual29
open Finset H14Moment ErdosH9TypedCore25 ErdosH9SemanticRows25 ErdosH9Model25 ErdosFibreCounts25
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def mask (i j:Site):Bool:=((#[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63]:Array ℕ)[i.val]?.getD 0).testBit j.val
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem binary (i j:Site):graph i j=(if mask i j then (1:ℤ)else 0):=rfl
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem noedge (i j:Site):graph i j=0↔mask i j=false:=by
 rw[binary];cases h:mask i j <;> simp
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem hedge (i j:Site):D.Adj i j↔mask i j=true:=by
 change graph i j=1↔_
 rw[binary];cases h:mask i j <;> simp
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem low (w:Wt 13)(nn:∀i,0≤ w i)(positive:0< totalW w)
 (single:∀i,5*w i≤ totalW w)
 (upper:∀I:Finset Site,(∀i∈I,∀j∈I,mask i j=false)→5*(∑i∈I,w i)≤ totalW w*2)
 (deficit:∃i:Site,w i=0 ∧25*(∑j∈univ.filter (fun j=> mask i j=true),w j)≤2*totalW w):
 ∃s:Wt 13,(∀i,0≤ s i∧s i≤ w i)∧totalW s=totalW w/2∧
 25*(∑i:Site,∑j:Site,if mask i j then s i*s j else 0)≤(totalW w)^2:=by
 classical
 obtain ⟨i,zi,lo⟩:=deficit
 have basic:Basic w:=by
  refine ⟨nn,?_,?_⟩
  · intro a ha;obtain ⟨v,e⟩:=card_eq_one.mp ha
    rw[massEq,e,sum_singleton];exact single v
  · intro a ha;rw[massEq]
    rw[mul_comm (2:ℝ)]
    exact upper (sites a) (fun u hu v hv=>(noedge u v).mp (ha u hu v hv))
 have fact:Facts i.val w:=by
  refine ⟨basic,fun h=> False.elim (by omega),fun _=>?_,?_⟩
  · rw[massEq,singleBit,sum_singleton];exact zi
  · intro _ b hb
    rw[massEq,←nb _ b hb,singleBit]
    have eq:hood D {i}=univ.filter (fun j=> mask i j=true):=by
     ext j;simp [hood,hedge]
    rw[eq];exact lo
 have done:ErdosPhysicalShrink25.Sol graph w:=by
  fin_cases i
  · exact ErdosH9ZeroNeighbour00.solve ErdosH9NearPent25.near _ nn (ErdosH9CertifiedRows00.sufficient _ fact)
  · exact ErdosH9ZeroNeighbour01.solve ErdosH9NearPent25.near _ nn (ErdosH9CertifiedRows01.sufficient _ fact)
  · exact False.elim (ErdosH9ZeroNeighbour02.impossible _ nn positive (ErdosH9CertifiedRows02.sufficient _ fact))
  · exact False.elim (ErdosH9ZeroNeighbour03.impossible _ nn positive (ErdosH9CertifiedRows03.sufficient _ fact))
  · exact False.elim (ErdosH9ZeroNeighbour04.impossible _ nn positive (ErdosH9CertifiedRows04.sufficient _ fact))
  · exact False.elim (ErdosH9ZeroNeighbour05.impossible _ nn positive (ErdosH9CertifiedRows05.sufficient _ fact))
  · exact ErdosH9BoundaryMaps26.face6 ErdosH9BoundaryPair28.all _ nn zi
  · exact ErdosH9BoundaryMaps26.face7 ErdosH9BoundaryPair28.all _ nn zi
  · exact ErdosH9BoundaryMaps26.face8 ErdosH9BoundaryCircle28.all _ nn zi
  · exact ErdosH9BoundaryMaps26.face9 ErdosH9BoundaryCircle28.all _ nn zi
  · exact ErdosH9BoundaryMaps26.face10 ErdosH9BoundaryPair28.all _ nn zi
  · exact ErdosH9BoundaryMaps26.face11 ErdosH9BoundaryPair28.all _ nn zi
  · exact False.elim (ErdosH9ZeroNeighbour12.impossible _ nn positive (ErdosH9CertifiedRows12.sufficient _ fact))
 obtain ⟨s,bd,sz,pay⟩:=done
 refine ⟨s,bd,sz,?_⟩
 have e:qval graph s=∑i:Site,∑j:Site,if mask i j then s i*s j else 0:=by
  unfold qval;apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _
  rw[binary];cases h:mask a b <;> simp
 rwa[←e]
end H9LowActual29
end

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 :=by
 intro w nn pos single upper deficit
 exact H9LowActual29.low w nn pos single (fun I hi=> by rw[mul_comm (H14Moment.totalW w) 2];exact upper I hi) deficit
