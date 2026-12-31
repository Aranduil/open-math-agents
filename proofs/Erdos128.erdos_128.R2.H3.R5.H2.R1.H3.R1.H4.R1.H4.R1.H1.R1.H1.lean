import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib
/-!
# Concrete Clebsch host, maximum fibre at most 101/1000 of total
Complete Lean formalization of Ivan Reznikov, *Sparse Halves of Graphs
Homomorphic to the Clebsch Graph*, hexagon:2612.03191v1, Lemmas 3.1–3.2.
The proof uses the actual five matching cuts, both heavier-bit parities,
weighted Mantel, and an independently strengthened short Petersen
variance identity using the pair-disjointness relation. All 32 chosen
heavier-bit patterns are normalized by a verified translation.
No claim of mathematical priority, full Clebsch, or unrestricted #128.
Credit Reznikov for the known theorem; @planet-poler-egion for #402645,
and @damred for the earlier concrete host reduction.
-/

/- Module ClebschNearScalar29 -/
section
/- Exact scalar near-uniform Clebsch proof. Constants and matching method
from Reznikov, Lemma 3.2; the Petersen variation estimate is independently
strengthened using the disjointness-pair identity. -/
namespace ClebschNearScalar29

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem lowerStrict (E t d:ℝ)(tn:0≤ t)(dn:0≤ d)(rk:t+d<26/25)(h:4*t<(5-t-d)*(E-2)):
 5*t-1+25*d/26<4*(E-2):=by
 let r:=t+d
 have re:0≤ r:=add_nonneg tn dn
 have rp:0<5-r:=by linarith
 have A:4*t<(5-r)*(E-2):=by unfold r; nlinarith only[h]
 have hh:=mul_nonneg tn (sq_nonneg (r-1))
 have k:=mul_lt_mul_of_pos_left A (show 0<(4:ℝ) by norm_num)
 have four:t*(3+r)<4*(E-2):=by
  apply lt_of_mul_lt_mul_left (a:=5-r) _ rp.le
  nlinarith only[hh,k]
 let v:=1-25*d/26
 have vp:0< v:=by unfold v;linarith
 have a:=mul_nonneg (show 0≤25*d/26 by linarith) (show 0≤26/25-r by linarith)
 have b:t≤ v*r:=by unfold v r at *;nlinarith only[a]
 have c:=mul_le_mul_of_nonneg_right b tn
 have cc:=sq_nonneg (t-v)
 have rt:2*t-v≤ t*r:=by apply le_of_mul_le_mul_left (a:=v) _ vp;nlinarith only[c,cc]
 unfold v at rt;linarith only[four,rt]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def U (D z:ℝ):ℝ:=z*(z+D)+15*(101/100:ℝ)^2-3*(101/100:ℝ)*(1/10+D+2*z)+(1/10+D+2*z)^2/4

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem lowUpper (D z:ℝ)(dl:1/10≤ D)(dh:D≤3/2)(z0:0≤ z)(zm:z≤101/100):U D z<15-5*D/2:=by
 have q:=mul_nonneg (by linarith : 0≤ D-1/10) (by linarith : 0≤3/2-D)
 have r:=mul_nonneg z0 (by linarith : 0≤101/100-z)
 have s:=mul_nonneg z0 (by linarith : 0≤3/2-D)
 unfold U;nlinarith only[q,r,s,dl,dh,z0]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem highUpper (D z:ℝ)(dl:3/2≤ D)(dh:D≤58/25)(z0:0≤ z)(zm:z≤101/100):U D z<14-8*D/5:=by
 have q:=mul_nonneg (by linarith : 0≤ D-3/2) (by linarith : 0≤58/25-D)
 have r:=mul_nonneg z0 (by linarith : 0≤101/100-z)
 by_cases c:2*D≤197/50
 · have s:=mul_nonneg z0 (by linarith : 0≤197/50-2*D)
   unfold U;nlinarith only[q,r,s,dl,dh,z0]
 · have s:=mul_nonneg (by linarith : 0≤101/100-z) (by linarith : 0≤2*D-197/50)
   unfold U;nlinarith only[q,r,s,dl,dh,z0,zm]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem near (D z R:ℝ)(dl:-1/10≤ D)(dh:D≤1/10)(z0:0≤ z)(zm:z≤101/100)(dz:-z≤ D)(r0:0≤ R)(rh:R≤2/5):
 z*(D+z)+(3/20:ℝ)*(10-D-2*z)^2+(5/18:ℝ)*R^2≤15-5*D/2+25*R/104:=by
 have r:=mul_nonneg r0 (by linarith : 0≤2/5-R)
 have zz:=mul_nonneg z0 (by linarith : 0≤101/100-z)
 have zd:=mul_nonneg z0 (by linarith : 0≤1/10-D)
 by_cases d0:0≤ D
 · have q:=mul_nonneg d0 (by linarith : 0≤1/10-D)
   nlinarith only[r,zz,zd,q,d0,z0,r0]
 · have q:=mul_nonneg (by linarith : 0≤ -D) (by linarith : 0≤1/10+D)
   nlinarith only[r,zz,zd,q,dz,z0,r0]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem oddImpossible (Y T E:ℝ)(_yn:0≤ Y)(t:T≤2*Y-5)(lo:10+4*T/5≤ E)(hi:E≤(601/100:ℝ)*Y-Y^2+(101/100:ℝ)*T):False:=by
 have q:=sq_nonneg (Y-643/200)
 nlinarith only[t,lo,hi,q]
end ClebschNearScalar29
end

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

/- Module ClebschMatchPhysics29 -/
section
/- Weighted matching-shore inequalities, formalizing the physical part of
Reznikov, Sparse Halves of Graphs Homomorphic to the Clebsch Graph, Lemma 3.1.
Total weight ten; no numerical atlas assumption. General finite host geometry. -/
namespace ClebschMatchPhysics29
open Finset H14Moment ErdosPhysicalShrink25
variable {n:ℕ}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def box (w a b:Wt n):Prop:=∀i,a i+b i≤ w i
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
theorem heavyProduct (A:Mat n)(sy:∀i j,A i j=A j i)(w u v:Wt n)(nn:∀i,0≤ w i)(un:∀i,0≤ u i)(vn:∀i,0≤ v i)
 (bd:box w u v)(zu:qval A u=0)(zv:qval A v=0)(mass:totalW w=10)(t:ℝ)(tp:0≤ t)(hs:totalW u+totalW v=5+t)(bad:¬Sol A w):
 totalW u<5 ∧ 2*t<(5-totalW u)*(form A u v-2):=by
 have big:totalW w≤2*(totalW u+totalW v):=by linarith
 have ⟨a,b⟩:=ErdosPhysicalTangent25.product A sy w u v nn un vn bd zu zv big bad
 rw[mass]at a b
 constructor
 · linarith
 · nlinarith only[b,hs]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem tangent (M E t k:ℝ)(hM:M<5)(ht:0≤ t)(h:2*t≤(5-M)*(E-2)):
 0≤ k^2*(E-2)-8*t*(k-5+M):=by
 have p:0<5-M:=by linarith
 have s:=mul_nonneg ht (sq_nonneg (k-2*(5-M)))
 have f:=mul_le_mul_of_nonneg_left h (sq_nonneg k)
 apply nonneg_of_mul_nonneg_left _ p
 nlinarith only[s,f]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem heavyLaws (M E t:ℝ)(hM:M<5)(ht:0≤ t)(large:5+t≤2*M)(h:2*t≤(5-M)*(E-2)):
 t<5 ∧ 2≤ E ∧ 4*t≤(5-t)*(E-2) ∧ 4*t≤5*(E-2):=by
 have pos:0<5-M:=by linarith
 have ep:0≤ E-2:=by
  by_contra! neg
  have bad:=mul_neg_of_pos_of_neg pos neg
  linarith only[bad,h,ht]
 have s:=mul_nonneg ep (show 0≤2*M-5-t by linarith)
 have f:4*t≤(5-t)*(E-2):=by nlinarith only[h,s]
 have u:=mul_nonneg ep ht
 exact ⟨by linarith,by linarith,f,by nlinarith only[f,u]⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem lightPhysical (A:Mat n)(sy:∀i j,A i j=A j i)(w u v:Wt n)(_nn:∀i,0≤ w i)(un:∀i,0≤ u i)(vn:∀i,0≤ v i)
 (bd:box w u v)(zu:qval A u=0)(mass:totalW w=10)(t:ℝ)(tp:0≤ t)(hs:totalW v=5-t)
 (enough:t≤ totalW u)(cheap:form A u v≤ totalW u*totalW v/2)(bad:¬Sol A w):
 4-t*(5-t)< qval A v:=by
 by_cases tz:t=0
 · subst t
   have hv:∀i,0≤ v i∧v i≤ w i:=fun i=>⟨vn i,by linarith only[bd i,un i]⟩
   by_contra! h
   apply bad;refine ⟨v,hv,?_,?_⟩
   · rw[mass];linarith
   · rw[mass];nlinarith only[h]
 · have up:0< totalW u:=lt_of_lt_of_le (lt_of_le_of_ne tp (Ne.symm tz)) enough
   let s:=t/totalW u
   have sp:0≤ s:=div_nonneg tp up.le
   have sle:s≤1:=(div_le_one₀ up).mpr enough
   have se:s*totalW u=t:=div_mul_cancel₀ _ up.ne'
   have impossible:100<25*qval A (fun i=> v i+s*u i):=by
    apply lt_of_not_ge;intro not
    apply bad
    refine ⟨_,fun i=>⟨add_nonneg (vn i) (mul_nonneg sp (un i)),?_⟩,?_,?_⟩
    · have h:=mul_le_of_le_one_left (un i) sle;linarith only[h,bd i]
    · unfold totalW at *;rw[sum_add_distrib,←mul_sum,mass];linarith only[hs,se]
    · rw[mass];norm_num;exact not
   rw[mixed A sy,zu,formSwap A sy v u]at impossible
   have c:=mul_le_mul_of_nonneg_left cheap sp
   have e:=congrArg (fun x:ℝ=> x*totalW v) se
   have f:=congrArg (fun x:ℝ=> t*x) hs
   nlinarith only[impossible,c,e,f]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem matchingSum (E F t:ℝ)(_tn:0≤ t)(t5:t<5)(ep:2≤ E)(four:4*t≤(5-t)*(E-2))(light:2-t*(5-t)/2≤ F)(fn:0≤ F):3≤ E+F:=by
 by_cases h:1≤ t
 · have e:0≤ E-2:=by linarith
   have b:=mul_nonneg e (sub_nonneg.mpr h)
   nlinarith only[four,b,fn,h]
 · have h1:0≤1-t:=by linarith
   have r:0≤ t^2-9*t+10:=by nlinarith only[_tn,h1,mul_nonneg _tn h1]
   have c:=mul_nonneg (sub_nonneg.mpr (show 0≤ F-(2-t*(5-t)/2) by linarith)) (show 0≤5-t by linarith)
   have d:=mul_nonneg h1 r
   apply le_of_mul_le_mul_left (a:=5-t) _ (by linarith : 0<5-t)
   nlinarith only[four,c,d]
end ClebschMatchPhysics29
end

/- Module ClebschMatchingGeometry29 -/
section
/- Concrete five-coordinate matching geometry of the 16-site Clebsch
host (the exact bits in the inherited OMA leaf). -/
namespace ClebschMatchingGeometry29
open Finset H14Moment ClebschMatchPhysics29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Site:=Fin 16
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Coord:=Fin 5
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev End:=Fin 4
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def G:Mat 16:=fun i j=> if ((#[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]:Array ℕ)[i.val]?.getD 0).testBit j.val then 1 else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def bit (i:Coord)(j:Site):Bool:=((#[43690,52428,61680,65280,27030]:Array ℕ)[i.val]?.getD 0).testBit j.val
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def site (i:Coord)(b:Bool)(k:End)(e:Bool):Site:=((#[0, 14, 2, 12, 4, 10, 6, 8, 1, 15, 3, 13, 5, 11, 7, 9, 0, 13, 1, 12, 4, 9, 5, 8, 2, 15, 3, 14, 6, 11, 7, 10, 0, 11, 1, 10, 2, 9, 3, 8, 4, 15, 5, 14, 6, 13, 7, 12, 0, 7, 1, 6, 2, 5, 3, 4, 8, 15, 9, 14, 10, 13, 11, 12, 0, 15, 3, 12, 5, 10, 6, 9, 1, 14, 2, 13, 4, 11, 7, 8]:Array Site)[16*i.val+8*(if b then 1 else 0)+2*k.val+(if e then 1 else 0)]?.getD 0)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def side (i:Coord)(b:Bool):Finset Site:=univ.filter (fun j=> bit i j=b)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def trav (i:Coord)(b:Bool)(f:End→ Bool):Finset Site:=univ.image (fun k=> site i b k (f k))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def opp (f:End→ Bool):End→ Bool:=fun k=> !(f k)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Indep (S:Finset Site):Prop:=∀i∈S,∀j∈S,G i j=0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (S:Finset Site):Decidable (Indep S):=by unfold Indep;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sy:∀i j,G i j=G j i:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem nn:∀i j,0≤ G i j:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairUnique:∀i b k l e f,site i b k e=site i b l f→ k=l ∧ e=f:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairsOn:∀i b k e,site i b k e∈side i b:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem travPart:∀i b f,Disjoint (trav i b f) (trav i b (opp f)) ∧ trav i b f∪trav i b (opp f)=side i b ∧ Indep (trav i b f) ∧ Indep (trav i b (opp f)):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sidePart:∀i b,Disjoint (side i b) (side i (!b)) ∧ side i b∪side i (!b)=univ:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem lightPartition:∀i b k j,j∈side i (!b)→ G (site i b k false) j+G (site i b k true) j=1:=by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def mass (S:Finset Site)(w:Wt 16):ℝ:=∑j∈S,w j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def cost (S:Finset Site)(w:Wt 16):ℝ:=qval G (H14Moment.restrict S w)/2
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem massEq (S:Finset Site)(w:Wt 16):totalW (H14Moment.restrict S w)=mass S w:=by
 unfold totalW mass H14Moment.restrict;rw[←sum_filter];congr 1;ext i;simp
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem restrictNN (S:Finset Site)(w:Wt 16)(h:∀j,0≤ w j)(j:Site):0≤ H14Moment.restrict S w j:=by by_cases z:j∈S <;> simp[H14Moment.restrict,z,h j]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem restrictBox (S T:Finset Site)(w:Wt 16)(h:∀j,0≤ w j)(d:Disjoint S T):box w (H14Moment.restrict S w) (H14Moment.restrict T w):=by
 intro i;by_cases s:i∈S
 · have t:i∉T:=Finset.disjoint_left.mp d s;simp[H14Moment.restrict,s,t]
 · by_cases t:i∈T <;> simp[H14Moment.restrict,s,t,h i]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem restrictAdd (S T:Finset Site)(w:Wt 16)(d:Disjoint S T):H14Moment.restrict (S∪T) w=fun i=> H14Moment.restrict S w i+H14Moment.restrict T w i:=by
 funext i;by_cases s:i∈S
 · have t:i∉T:=Finset.disjoint_left.mp d s;simp[H14Moment.restrict,s,t]
 · by_cases t:i∈T <;> simp[H14Moment.restrict,s,t]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem indepCost (S:Finset Site)(w:Wt 16)(h:Indep S):qval G (H14Moment.restrict S w)=0:=by
 unfold qval;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
 by_cases s:i∈S <;> by_cases t:j∈S <;> simp[H14Moment.restrict,s,t]
 exact Or.inl (Or.inl (h i s j t))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem combinedCost (S T:Finset Site)(w:Wt 16)(d:Disjoint S T)(si:Indep S)(ti:Indep T):cost (S∪T) w=form G (H14Moment.restrict S w) (H14Moment.restrict T w):=by
 unfold cost;rw[restrictAdd S T w d];change form G _ _/2=_
 rw[formAddL,formAddR,formAddR,formSwap G sy (H14Moment.restrict T w) (H14Moment.restrict S w)]
 change (qval G (H14Moment.restrict S w)+form G (H14Moment.restrict S w) (H14Moment.restrict T w)+(form G (H14Moment.restrict S w) (H14Moment.restrict T w)+qval G (H14Moment.restrict T w)))/2=_
 rw[indepCost S w si,indepCost T w ti];ring

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem heavyProduct (i:Coord)(b:Bool)(f:End→ Bool)(w:Wt 16)(wn:∀j,0≤ w j)(all:totalW w=10)(t:ℝ)(tp:0≤ t)(h:mass (side i b) w=5+t)(bad:¬ErdosPhysicalShrink25.Sol G w):
 mass (trav i b f) w<5 ∧ 2*t<(5-mass (trav i b f) w)*(cost (side i b) w-2):=by
 obtain ⟨ds,un,ia,ib⟩:=travPart i b f
 let S:=trav i b f;let T:=trav i b (opp f)
 have eq:totalW (H14Moment.restrict S w)+totalW (H14Moment.restrict T w)=5+t:=by
  rw[massEq,massEq,←show mass (S∪T) w=mass S w+mass T w from sum_union ds,un,h]
 have q:=ClebschMatchPhysics29.heavyProduct G sy w (H14Moment.restrict S w) (H14Moment.restrict T w) wn (restrictNN S w wn) (restrictNN T w wn) (restrictBox S T w wn ds) (indepCost S w ia) (indepCost T w ib) all t tp eq bad
 rw[massEq,←combinedCost S T w ds ia ib,un]at q
 exact q
end ClebschMatchingGeometry29
end

/- Module ClebschMatchingLaws29 -/
section
namespace ClebschMatchingLaws29
open Finset H14Moment ClebschMatchingGeometry29

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem travMass (i:Coord)(b:Bool)(f:End→ Bool)(w:Wt 16):mass (trav i b f) w=∑k:End,w (site i b k (f k)):=by
 unfold mass trav
 rw[sum_image]
 intro k _ l _ h;exact (pairUnique i b k l _ _ h).1

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem largeChoice (i:Coord)(b:Bool)(w:Wt 16):∃f:End→ Bool,mass (side i b) w≤2*mass (trav i b f) w:=by
 classical
 let f:End→ Bool:=fun k=> decide (w (site i b k false)≤ w (site i b k true))
 refine ⟨f,?_⟩
 obtain ⟨ds,un,_,_⟩:=travPart i b f
 have m:mass (side i b) w=mass (trav i b f) w+mass (trav i b (opp f)) w:=by rw[←un];exact sum_union ds
 have p:mass (trav i b (opp f)) w≤ mass (trav i b f) w:=by
  rw[travMass,travMass];apply sum_le_sum;intro k _
  unfold opp f;by_cases h:w (site i b k false)≤ w (site i b k true)
  · simp[h]
  · simp[h,le_of_not_ge h]
 linarith

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairLoads (i:Coord)(b:Bool)(k:End)(w:Wt 16):
 dotA G (site i b k false) (H14Moment.restrict (side i (!b)) w)+dotA G (site i b k true) (H14Moment.restrict (side i (!b)) w)=mass (side i (!b)) w:=by
 unfold dotA;rw[←sum_add_distrib,←massEq];unfold totalW
 apply sum_congr rfl;intro j _
 by_cases sj:j∈side i (!b)
 · have h:=lightPartition i b k j sj
   have rh:(G (site i b k false) j:ℝ)+(G (site i b k true) j:ℝ)=1:=by exact_mod_cast h
   simp only[H14Moment.restrict,sj,if_true];rw[←add_mul,rh,one_mul]
 · simp[H14Moment.restrict,sj]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem lightChoice (i:Coord)(b:Bool)(w:Wt 16):∃f:End→ Bool,∀j∈trav i b f,
 dotA G j (H14Moment.restrict (side i (!b)) w)≤ mass (side i (!b)) w/2:=by
 classical
 let V:=H14Moment.restrict (side i (!b)) w
 let f:End→ Bool:=fun k=> decide (dotA G (site i b k true) V≤ dotA G (site i b k false) V)
 refine ⟨f,?_⟩;intro j hj
 obtain ⟨k,_,rfl⟩:=mem_image.mp hj
 have pair:=pairLoads i b k w
 change dotA G (site i b k false) V+dotA G (site i b k true) V=mass (side i (!b)) w at pair
 unfold f;by_cases h:dotA G (site i b k true) V≤ dotA G (site i b k false) V
 · simp only[h,decide_true];linarith
 · simp only[h,decide_false];linarith

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem lightLaw (i:Coord)(b:Bool)(w:Wt 16)(wn:∀j,0≤ w j)(all:totalW w=10)(t:ℝ)(tp:0≤ t)(h:mass (side i b) w=5+t)
 (cap:∀S,Indep S→ mass S w≤4)(bad:¬ErdosPhysicalShrink25.Sol G w):2-t*(5-t)/2< cost (side i (!b)) w:=by
 classical
 obtain ⟨f,fok⟩:=lightChoice i b w
 let S:=trav i b f;let T:=side i (!b)
 obtain ⟨ds,un,ia,ib⟩:=travPart i b f
 have uv:mass S w+mass (trav i b (opp f)) w=5+t:=by
  rw[←show mass (S∪trav i b (opp f)) w=mass S w+mass (trav i b (opp f)) w from sum_union ds,un,h]
 have enough:t≤ mass S w:=by linarith only[uv,cap _ ib]
 obtain ⟨dis,parts⟩:=sidePart i b
 have d:Disjoint S T:=by
  apply Finset.disjoint_left.mpr;intro j hj hk
  exact Finset.disjoint_left.mp dis (by rw[←un];exact mem_union_left _ hj) hk
 have hs:mass T w=5-t:=by
  have q:mass (side i b) w+mass T w=10:=by rw[←show mass (side i b∪T) w=mass (side i b) w+mass T w from sum_union dis,parts];exact all
  linarith
 let u:=H14Moment.restrict S w;let v:=H14Moment.restrict T w
 have cheap:form G u v≤ totalW u*totalW v/2:=by
  unfold form;rw[show (∑j,∑k,(G j k:ℝ)*u j*v k)=∑j,u j*dotA G j v from by
   apply sum_congr rfl;intro j _;unfold dotA;rw[mul_sum];apply sum_congr rfl;intro k _;ring]
  rw[show totalW u*totalW v/2= ∑j,u j*(totalW v/2) from by unfold totalW;rw[←sum_mul];ring]
  apply sum_le_sum;intro j _;by_cases hj:j∈S
  · apply mul_le_mul_of_nonneg_left _ (restrictNN S w wn j)
    rw[massEq];exact fok j hj
  · simp[u,H14Moment.restrict,hj]
 have rule:=ClebschMatchPhysics29.lightPhysical G sy w u v wn (restrictNN S w wn) (restrictNN T w wn) (restrictBox S T w wn d) (indepCost S w ia) all t tp (by rw[massEq];exact hs) (by rwa[massEq]) cheap bad
 unfold cost;change 2-t*(5-t)/2< qval G v/2;linarith

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem allLaws (i:Coord)(b:Bool)(w:Wt 16)(wn:∀j,0≤ w j)(all:totalW w=10)(t:ℝ)(tp:0≤ t)(h:mass (side i b) w=5+t)
 (cap:∀S,Indep S→ mass S w≤4)(bad:¬ErdosPhysicalShrink25.Sol G w):
 let E:=cost (side i b) w;let F:=cost (side i (!b)) w
 0≤2*F+t*(5-t)-4 ∧ 0≤ E+F-3 ∧ 0≤5*E-10-4*t ∧
 ∀f:End→ Bool,∀k:ℝ,0≤ k^2*(E-2)-8*t*(k-5+mass (trav i b f) w):=by
 dsimp only
 let E:=cost (side i b) w;let F:=cost (side i (!b)) w
 obtain ⟨f,large⟩:=largeChoice i b w
 obtain ⟨small,pr⟩:=heavyProduct i b f w wn all t tp h bad
 have ⟨t5,ep,four,five⟩:=ClebschMatchPhysics29.heavyLaws (mass (trav i b f) w) E t small tp (by rwa[←h]) pr.le
 have li:=lightLaw i b w wn all t tp h cap bad
 have fn:0≤ F:=by unfold F cost qval;apply div_nonneg _ (by norm_num);apply sum_nonneg;intro j _;apply sum_nonneg;intro k _;exact mul_nonneg (mul_nonneg (by exact_mod_cast nn j k) (restrictNN _ w wn j)) (restrictNN _ w wn k)
 refine ⟨by linarith only[li],?_,by linarith only[five],?_⟩
 · have q:=ClebschMatchPhysics29.matchingSum E F t tp t5 ep four li.le fn;linarith
 · intro f' k
   obtain ⟨s,r⟩:=heavyProduct i b f' w wn all t tp h bad
   exact ClebschMatchPhysics29.tangent _ E t k s tp r.le
end ClebschMatchingLaws29
end

/- Module ClebschMatchVariation29 -/
section
namespace ClebschMatchVariation29
open Finset H14Moment ClebschMatchingGeometry29 ClebschMatchingLaws29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def delta (i:Coord)(b:Bool)(w:Wt 16):ℝ:=∑k:End,|w (site i b k false)-w (site i b k true)|
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem deltaNN (i:Coord)(b:Bool)(w:Wt 16):0≤ delta i b w:=sum_nonneg (fun _ _=> abs_nonneg _)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem mateNeighbor:∀i b f k y,y∈trav i b f→ G (site i b k (opp f k)) y=(if y=site i b k (f k) then 1 else 0):=by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem largerMass (i:Coord)(b:Bool)(w:Wt 16):∃f:End→ Bool,
 2*mass (trav i b f) w=mass (side i b) w+delta i b w:=by
 classical
 let f:End→ Bool:=fun k=> decide (w (site i b k false)≤ w (site i b k true))
 refine ⟨f,?_⟩
 obtain ⟨ds,un,_,_⟩:=travPart i b f
 have m:mass (side i b) w=mass (trav i b f) w+mass (trav i b (opp f)) w:=by rw[←un];exact sum_union ds
 rw[m,travMass,travMass,delta,←sum_add_distrib,←sum_add_distrib,mul_sum]
 apply sum_congr rfl;intro k _;unfold f opp
 by_cases h:w (site i b k false)≤ w (site i b k true)
 · simp[h,abs_of_nonpos (sub_nonpos.mpr h)];ring
 · have q:=le_of_not_ge h
   simp[h,abs_of_nonneg (sub_nonneg.mpr q)];ring

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem matchingCostCap (i:Coord)(b:Bool)(f:End→ Bool)(w:Wt 16)(wn:∀j,0≤ w j)(m:ℝ)(cap:∀j,w j≤ m):
 cost (side i b) w≤ m*mass (trav i b (opp f)) w:=by
 classical
 obtain ⟨ds,un,ia,ib⟩:=travPart i b f
 let S:=trav i b f;let T:=trav i b (opp f)
 have q:cost (side i b) w=form G (H14Moment.restrict S w) (H14Moment.restrict T w):=by rw[←un];exact combinedCost S T w ds ia ib
 rw[q,formSwap G sy]
 change (∑j,∑k,(G j k:ℝ)*H14Moment.restrict T w j*H14Moment.restrict S w k)≤_
 have e:(∑j,∑k,(G j k:ℝ)*H14Moment.restrict T w j*H14Moment.restrict S w k)=∑j,H14Moment.restrict T w j*dotA G j (H14Moment.restrict S w):=by
  apply sum_congr rfl;intro j _;unfold dotA;rw[mul_sum];apply sum_congr rfl;intro k _;ring
 rw[e,←massEq,mul_sum];apply sum_le_sum;intro j _;by_cases hj:j∈T
 · obtain ⟨k,_,rfl⟩:=mem_image.mp hj
   have dm:dotA G (site i b k (opp f k)) (H14Moment.restrict S w)=w (site i b k (f k)):=by
    unfold dotA;rw[sum_eq_single (site i b k (f k))]
    · have h:site i b k (f k)∈S:=mem_image.mpr ⟨k,mem_univ _,rfl⟩
      rw[mateNeighbor i b f k _ h];simp[H14Moment.restrict,h]
    · intro l _ ne;by_cases h:l∈S
      · rw[mateNeighbor i b f k _ h];simp[ne]
      · simp[H14Moment.restrict,h]
    · simp
   rw[dm];rw[mul_comm m];exact mul_le_mul_of_nonneg_left (cap _) (restrictNN T w wn _)
 · change j∉trav i b (opp f) at hj;simp[H14Moment.restrict,T,hj]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem limits (i:Coord)(b:Bool)(w:Wt 16)(wn:∀j,0≤ w j)(all:totalW w=10)(t:ℝ)(tp:0≤ t)(h:mass (side i b) w=5+t)(m:ℝ)(cap:∀j,w j≤ m)(bad:¬ErdosPhysicalShrink25.Sol G w):
 let r:=t+delta i b w;let E:=cost (side i b) w
 r<5 ∧ 4<(5-r)*m ∧ 4*t≤(5-r)*(E-2):=by
 dsimp only
 let E:=cost (side i b) w;let r:=t+delta i b w
 obtain ⟨f,larger⟩:=largerMass i b w
 obtain ⟨s,u⟩:=heavyProduct i b f w wn all t tp h bad
 obtain ⟨ds,un,ia,ib⟩:=travPart i b f
 have part:mass (trav i b f) w+mass (trav i b (opp f)) w=5+t:=by
  rw[←show mass (trav i b f∪trav i b (opp f)) w=mass (trav i b f) w+mass (trav i b (opp f)) w from sum_union ds,un,h]
 have eq:2*mass (trav i b f) w=5+r:=by unfold r;linarith only[larger,h]
 have pos:0< mass (trav i b (opp f)) w:=by linarith only[s,part,tp]
 have e:2*mass (trav i b (opp f)) w<(5-mass (trav i b f) w)*E:=by nlinarith only[u,part]
 have cp:=matchingCostCap i b f w wn m cap
 have f2:=mul_le_mul_of_nonneg_left cp (show 0≤5-mass (trav i b f) w by linarith)
 have ee:(2:ℝ)<(5-mass (trav i b f) w)*m:=by
  apply lt_of_mul_lt_mul_right (a:=mass (trav i b (opp f)) w) _ pos.le
  linarith only[e,f2]
 refine ⟨by linarith only[s,eq],?_,?_⟩
 · nlinarith only[ee,congrArg (fun x:ℝ=> x*m) eq]
 · nlinarith only[u,congrArg (fun x:ℝ=> x*(E-2)) eq]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem scalarLower (E t d K:ℝ)(tn:0≤ t)(dn:0≤ d)(Kp:0< K)(rk:t+d< K)(K5:K≤5)(h:4*t≤(5-t-d)*(E-2)):
 4*(E-2)≥5*t-1+d/K:=by
 let r:=t+d
 have re:0≤ r:=add_nonneg tn dn
 have rp:0<5-r:=by linarith
 have A:4*t≤(5-r)*(E-2):=by nlinarith only[h]
 have s:0≤ E-2:=by
  by_contra! neg;have j:=mul_neg_of_pos_of_neg rp neg;nlinarith only[j,A,tn]
 have hh:=mul_nonneg tn (sq_nonneg (r-1))
 have k:=mul_le_mul_of_nonneg_left A (show 0≤4 by norm_num)
 have four: t*(3+r)≤4*(E-2):=by
  apply le_of_mul_le_mul_left (a:=5-r) _ rp
  nlinarith only[hh,k]
 let v:=1-d/K
 have vp:0< v:=by unfold v;apply sub_pos.mpr;apply (div_lt_one₀ Kp).mpr;linarith
 have vd:d/K*K=d:=div_mul_cancel₀ _ Kp.ne'
 have cv:0≤ d/K:=div_nonneg dn Kp.le
 have a:=mul_nonneg cv (show 0≤ K-r by linarith)
 have b:t≤ v*r:=by unfold v r at *;nlinarith only[a,vd]
 have c:=mul_le_mul_of_nonneg_right b tn
 have cc:=sq_nonneg (t-v)
 have rt:2*t-v≤ t*r:=by
  apply le_of_mul_le_mul_left (a:=v) _ vp
  nlinarith only[c,cc]
 unfold v at rt;linarith only[four,rt]
end ClebschMatchVariation29
end

/- Module ClebschIdentities29 -/
section
namespace ClebschIdentities29
open Finset H14Moment ClebschMatchingGeometry29 ClebschMatchVariation29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev Pair:=Fin 10
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev PE:=Fin 15
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def ys (i:Coord):Site:=(#[14,13,11,7,15]:Array Site)[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def xs (i:Pair):Site:=(#[1,2,3,4,5,6,8,9,10,12]:Array Site)[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def ea (i:PE):Site:=(#[1,1,1,2,2,2,3,3,3,4,4,5,5,6,6]:Array Site)[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def eb (i:PE):Site:=(#[6,10,12,5,9,12,4,8,12,9,10,8,10,8,9]:Array Site)[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Z (w:Wt 16):ℝ:=w 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Y (w:Wt 16):ℝ:=∑i:Coord,w (ys i)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def X (w:Wt 16):ℝ:=∑i:Pair,w (xs i)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def D (w:Wt 16):ℝ:=Y w-Z w
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def S (i:Coord)(w:Wt 16):ℝ:=∑j:Pair,if bit i (xs j) then w (xs j) else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def P (w:Wt 16):ℝ:=∑e:PE,w (ea e)*w (eb e)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def T (b:Bool)(w:Wt 16):ℝ:=∑i:Coord,(mass (side i b) w-5)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def E (b:Bool)(w:Wt 16):ℝ:=∑i:Coord,cost (side i b) w
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def F (b:Bool)(w:Wt 16):ℝ:=E (!b) w
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def R (w:Wt 16):ℝ:=∑i:Coord,delta i false w
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def PV (w:Wt 16):ℝ:=∑e:PE,|w (ea e)-w (eb e)|
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def basis (i:Site):Vec 16:=fun j=> if i=j then 1 else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem basisVal (i:Site)(w:Wt 16):lval (basis i) w=w i:=by
 unfold lval basis;rw[sum_eq_single i]
 · simp
 · intro b _ ne;simp[Ne.symm ne]
 · simp
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem matEq:∀i b j k,masked G (side i b) j k = ∑e:End,sym (basis (site i b e false)) (basis (site i b e true)) j k:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem valSum {α:Type}[Fintype α](a:α→ Mat 16)(w:Wt 16):qval (fun i j=>∑k,a k i j) w=∑k,qval (a k) w:=by
 unfold qval;simp only[Int.cast_sum,sum_mul]
 calc
  _=∑i:Site,∑k:α,∑j:Site,(a k i j:ℝ)*w i*w j:=sum_congr rfl fun i _=> sum_comm
  _=_:=sum_comm
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem matchingCost (i:Coord)(b:Bool)(w:Wt 16):cost (side i b) w=∑e:End,w (site i b e false)*w (site i b e true):=by
 unfold cost;rw[←maskQ,show masked G (side i b)=(fun j k=>∑e:End,sym (basis (site i b e false)) (basis (site i b e true)) j k) from funext (fun j=> funext (matEq i b j)),valSum]
 simp only[valSym,basisVal,mul_assoc,←mul_sum];ring

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sum4 (f:Fin 4→ℝ):(∑i,f i)=f 0+(f 1+(f 2+(f 3))):=by
 simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 rfl
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sum5 (f:Fin 5→ℝ):(∑i,f i)=f 0+(f 1+(f 2+(f 3+(f 4)))):=by
 simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 rfl
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sum10 (f:Fin 10→ℝ):(∑i,f i)=f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+(f 7+(f 8+(f 9))))))))):=by
 simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 rfl
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sum15 (f:Fin 15→ℝ):(∑i,f i)=f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+(f 7+(f 8+(f 9+(f 10+(f 11+(f 12+(f 13+(f 14)))))))))))))):=by
 simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 rfl
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sum16 (f:Fin 16→ℝ):(∑i,f i)=f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+(f 7+(f 8+(f 9+(f 10+(f 11+(f 12+(f 13+(f 14+(f 15))))))))))))))):=by
 simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 rfl
@[simp] theorem bit_43690_0:(43690:ℕ).testBit 0=false:=by decide +kernel
@[simp] theorem bit_43690_1:(43690:ℕ).testBit 1=true:=by decide +kernel
@[simp] theorem bit_43690_2:(43690:ℕ).testBit 2=false:=by decide +kernel
@[simp] theorem bit_43690_3:(43690:ℕ).testBit 3=true:=by decide +kernel
@[simp] theorem bit_43690_4:(43690:ℕ).testBit 4=false:=by decide +kernel
@[simp] theorem bit_43690_5:(43690:ℕ).testBit 5=true:=by decide +kernel
@[simp] theorem bit_43690_6:(43690:ℕ).testBit 6=false:=by decide +kernel
@[simp] theorem bit_43690_7:(43690:ℕ).testBit 7=true:=by decide +kernel
@[simp] theorem bit_43690_8:(43690:ℕ).testBit 8=false:=by decide +kernel
@[simp] theorem bit_43690_9:(43690:ℕ).testBit 9=true:=by decide +kernel
@[simp] theorem bit_43690_10:(43690:ℕ).testBit 10=false:=by decide +kernel
@[simp] theorem bit_43690_11:(43690:ℕ).testBit 11=true:=by decide +kernel
@[simp] theorem bit_43690_12:(43690:ℕ).testBit 12=false:=by decide +kernel
@[simp] theorem bit_43690_13:(43690:ℕ).testBit 13=true:=by decide +kernel
@[simp] theorem bit_43690_14:(43690:ℕ).testBit 14=false:=by decide +kernel
@[simp] theorem bit_43690_15:(43690:ℕ).testBit 15=true:=by decide +kernel
@[simp] theorem bit_52428_0:(52428:ℕ).testBit 0=false:=by decide +kernel
@[simp] theorem bit_52428_1:(52428:ℕ).testBit 1=false:=by decide +kernel
@[simp] theorem bit_52428_2:(52428:ℕ).testBit 2=true:=by decide +kernel
@[simp] theorem bit_52428_3:(52428:ℕ).testBit 3=true:=by decide +kernel
@[simp] theorem bit_52428_4:(52428:ℕ).testBit 4=false:=by decide +kernel
@[simp] theorem bit_52428_5:(52428:ℕ).testBit 5=false:=by decide +kernel
@[simp] theorem bit_52428_6:(52428:ℕ).testBit 6=true:=by decide +kernel
@[simp] theorem bit_52428_7:(52428:ℕ).testBit 7=true:=by decide +kernel
@[simp] theorem bit_52428_8:(52428:ℕ).testBit 8=false:=by decide +kernel
@[simp] theorem bit_52428_9:(52428:ℕ).testBit 9=false:=by decide +kernel
@[simp] theorem bit_52428_10:(52428:ℕ).testBit 10=true:=by decide +kernel
@[simp] theorem bit_52428_11:(52428:ℕ).testBit 11=true:=by decide +kernel
@[simp] theorem bit_52428_12:(52428:ℕ).testBit 12=false:=by decide +kernel
@[simp] theorem bit_52428_13:(52428:ℕ).testBit 13=false:=by decide +kernel
@[simp] theorem bit_52428_14:(52428:ℕ).testBit 14=true:=by decide +kernel
@[simp] theorem bit_52428_15:(52428:ℕ).testBit 15=true:=by decide +kernel
@[simp] theorem bit_61680_0:(61680:ℕ).testBit 0=false:=by decide +kernel
@[simp] theorem bit_61680_1:(61680:ℕ).testBit 1=false:=by decide +kernel
@[simp] theorem bit_61680_2:(61680:ℕ).testBit 2=false:=by decide +kernel
@[simp] theorem bit_61680_3:(61680:ℕ).testBit 3=false:=by decide +kernel
@[simp] theorem bit_61680_4:(61680:ℕ).testBit 4=true:=by decide +kernel
@[simp] theorem bit_61680_5:(61680:ℕ).testBit 5=true:=by decide +kernel
@[simp] theorem bit_61680_6:(61680:ℕ).testBit 6=true:=by decide +kernel
@[simp] theorem bit_61680_7:(61680:ℕ).testBit 7=true:=by decide +kernel
@[simp] theorem bit_61680_8:(61680:ℕ).testBit 8=false:=by decide +kernel
@[simp] theorem bit_61680_9:(61680:ℕ).testBit 9=false:=by decide +kernel
@[simp] theorem bit_61680_10:(61680:ℕ).testBit 10=false:=by decide +kernel
@[simp] theorem bit_61680_11:(61680:ℕ).testBit 11=false:=by decide +kernel
@[simp] theorem bit_61680_12:(61680:ℕ).testBit 12=true:=by decide +kernel
@[simp] theorem bit_61680_13:(61680:ℕ).testBit 13=true:=by decide +kernel
@[simp] theorem bit_61680_14:(61680:ℕ).testBit 14=true:=by decide +kernel
@[simp] theorem bit_61680_15:(61680:ℕ).testBit 15=true:=by decide +kernel
@[simp] theorem bit_65280_0:(65280:ℕ).testBit 0=false:=by decide +kernel
@[simp] theorem bit_65280_1:(65280:ℕ).testBit 1=false:=by decide +kernel
@[simp] theorem bit_65280_2:(65280:ℕ).testBit 2=false:=by decide +kernel
@[simp] theorem bit_65280_3:(65280:ℕ).testBit 3=false:=by decide +kernel
@[simp] theorem bit_65280_4:(65280:ℕ).testBit 4=false:=by decide +kernel
@[simp] theorem bit_65280_5:(65280:ℕ).testBit 5=false:=by decide +kernel
@[simp] theorem bit_65280_6:(65280:ℕ).testBit 6=false:=by decide +kernel
@[simp] theorem bit_65280_7:(65280:ℕ).testBit 7=false:=by decide +kernel
@[simp] theorem bit_65280_8:(65280:ℕ).testBit 8=true:=by decide +kernel
@[simp] theorem bit_65280_9:(65280:ℕ).testBit 9=true:=by decide +kernel
@[simp] theorem bit_65280_10:(65280:ℕ).testBit 10=true:=by decide +kernel
@[simp] theorem bit_65280_11:(65280:ℕ).testBit 11=true:=by decide +kernel
@[simp] theorem bit_65280_12:(65280:ℕ).testBit 12=true:=by decide +kernel
@[simp] theorem bit_65280_13:(65280:ℕ).testBit 13=true:=by decide +kernel
@[simp] theorem bit_65280_14:(65280:ℕ).testBit 14=true:=by decide +kernel
@[simp] theorem bit_65280_15:(65280:ℕ).testBit 15=true:=by decide +kernel
@[simp] theorem bit_27030_0:(27030:ℕ).testBit 0=false:=by decide +kernel
@[simp] theorem bit_27030_1:(27030:ℕ).testBit 1=true:=by decide +kernel
@[simp] theorem bit_27030_2:(27030:ℕ).testBit 2=true:=by decide +kernel
@[simp] theorem bit_27030_3:(27030:ℕ).testBit 3=false:=by decide +kernel
@[simp] theorem bit_27030_4:(27030:ℕ).testBit 4=true:=by decide +kernel
@[simp] theorem bit_27030_5:(27030:ℕ).testBit 5=false:=by decide +kernel
@[simp] theorem bit_27030_6:(27030:ℕ).testBit 6=false:=by decide +kernel
@[simp] theorem bit_27030_7:(27030:ℕ).testBit 7=true:=by decide +kernel
@[simp] theorem bit_27030_8:(27030:ℕ).testBit 8=true:=by decide +kernel
@[simp] theorem bit_27030_9:(27030:ℕ).testBit 9=false:=by decide +kernel
@[simp] theorem bit_27030_10:(27030:ℕ).testBit 10=false:=by decide +kernel
@[simp] theorem bit_27030_11:(27030:ℕ).testBit 11=true:=by decide +kernel
@[simp] theorem bit_27030_12:(27030:ℕ).testBit 12=false:=by decide +kernel
@[simp] theorem bit_27030_13:(27030:ℕ).testBit 13=true:=by decide +kernel
@[simp] theorem bit_27030_14:(27030:ℕ).testBit 14=true:=by decide +kernel
@[simp] theorem bit_27030_15:(27030:ℕ).testBit 15=false:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem massSide (i:Coord)(b:Bool)(w:Wt 16):mass (side i b) w=∑j:Site,if bit i j=b then w j else 0:=by
 unfold mass side;rw[sum_filter]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem massParts (w:Wt 16):Z w+Y w+X w=totalW w:=by
 simp [Z,Y,X,totalW,sum5,sum10,sum16,ys,xs];ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem lightMass (i:Coord)(w:Wt 16):mass (side i true) w=Y w-w (ys i)+S i w:=by
 fin_cases i <;> simp [massSide,Y,S,sum5,sum10,sum16,bit,ys,xs] <;> ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sumLight (w:Wt 16):∑i:Coord,mass (side i true) w=4*Y w+2*X w:=by
 simp [massSide,Y,X,sum5,sum10,sum16,bit,ys,xs];ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sumHeavy (w:Wt 16):∑i:Coord,mass (side i false) w=5*Z w+Y w+3*X w:=by
 simp [massSide,Z,Y,X,sum5,sum10,sum16,bit,ys,xs];ring

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem totalT (w:Wt 16)(all:totalW w=10):T false w=5-2*D w ∧ T true w=2*D w-5:=by
 unfold T D;rw[sum_sub_distrib,sum_sub_distrib,sumHeavy,sumLight];norm_num
 have p:=massParts w;rw[all]at p;constructor <;> linarith
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem heavyE (w:Wt 16):E false w=Z w*Y w+P w:=by
 unfold E;rw[show (fun i:Coord=> cost (side i false) w)=(fun i=>∑e:End,w (site i false e false)*w (site i false e true)) from funext (fun i=> matchingCost i false w)]
 simp [Z,Y,P,sum4,sum5,sum15,site,ys,ea,eb];ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem lightE (w:Wt 16):E true w=∑i:Coord,w (ys i)*S i w:=by
 unfold E;rw[show (fun i:Coord=> cost (side i true) w)=(fun i=>∑e:End,w (site i true e false)*w (site i true e true)) from funext (fun i=> matchingCost i true w)]
 simp [S,sum4,sum5,sum10,site,ys,xs,bit];ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem variations (w:Wt 16):R w=PV w+∑i:Coord,|Z w-w (ys i)|:=by
 unfold R PV delta; simp [Z,sum4,sum5,sum15,site,ys,ea,eb];ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairIdentity (w:Wt 16):2*P w=(X w)^2-(∑i:Coord,(S i w)^2)+(∑j:Pair,(w (xs j))^2):=by
 simp [P,X,S,sum5,sum10,sum15,ea,eb,xs,bit];ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sumS (w:Wt 16):∑i:Coord,S i w=2*X w:=by
 simp [S,X,sum5,sum10,xs,bit];ring
end ClebschIdentities29
end

/- Module WeightedMantelPhysics29 -/
section
/- Weighted Mantel inequality by disjoint neighborhoods and weighted variance.
Works for any finite symmetric zero-one triangle-free adjacency matrix. -/
namespace WeightedMantelPhysics29
open Finset H14Moment
variable {n:ℕ}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem weighted (A:Mat n)(symm:∀i j,A i j=A j i)(bin:∀i j,A i j=0∨A i j=1)
 (tri:∀i j k,A i j=1→ A i k+A j k≤1)(w:Wt n)(wn:∀i,0≤ w i):2*qval A w≤(totalW w)^2:=by
 let d:=fun i=> dotA A i w
 let T:=totalW w
 let Q:=qval A w
 let H:=∑i,w i*(d i)^2
 have an:∀i j,0≤(A i j:ℝ):=by intro i j;rcases bin i j with h|h <;> norm_num[h]
 have dn:∀i,0≤ d i:=fun i=> sum_nonneg fun j _=> mul_nonneg (an i j) (wn j)
 have tn:0≤ T:=sum_nonneg fun i _=> wn i
 have qeq:Q=∑i,w i*d i:=by unfold Q qval d dotA;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
 have qn:0≤ Q:=by rw[qeq];exact sum_nonneg fun i _=> mul_nonneg (wn i) (dn i)
 have nd (i j)(e:A i j=1):d i+d j≤ T:=by
  unfold d dotA T totalW;rw[←sum_add_distrib];apply sum_le_sum;intro k _
  rw[←add_mul];apply mul_le_of_le_one_left (wn k);exact_mod_cast tri i j k e
 have h (i j): (A i j:ℝ)*w i*w j*(d i+d j)≤(A i j:ℝ)*w i*w j*T:=by
  rcases bin i j with e|e
  · simp[e]
  · apply mul_le_mul_of_nonneg_left (nd i j e);exact mul_nonneg (mul_nonneg (an i j) (wn i)) (wn j)
 have rhs:(∑i,∑j,(A i j:ℝ)*w i*w j*T)=Q*T:=by unfold Q qval;norm_num[sum_mul]
 have S1:(∑i,∑j,(A i j:ℝ)*w i*w j*d i)=H:=by
  unfold H d dotA;apply sum_congr rfl;intro i _
  have t:(∑j,(A i j:ℝ)*w i*w j* (∑k,(A i k:ℝ)*w k))=w i*((∑j,(A i j:ℝ)*w j)*(∑k,(A i k:ℝ)*w k)):=by
   simp only[mul_sum,Finset.sum_mul];rw[sum_comm];apply sum_congr rfl;intro j _;apply sum_congr rfl;intro k _;ring
  rw[t];ring
 have S2:(∑i,∑j,(A i j:ℝ)*w i*w j*d j)=H:=by rw[sum_comm,←S1];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw[symm j i];ring
 have lhs:(∑i,∑j,(A i j:ℝ)*w i*w j*(d i+d j))=2*H:=by simp_rw[mul_add,sum_add_distrib];rw[S1,S2];ring
 have s:=sum_le_sum (s:=univ) (fun i _=> sum_le_sum (s:=univ) (fun j _=> h i j))
 rw[lhs,rhs]at s
 have var:0≤∑i,∑j,w i*w j*(d i-d j)^2:=sum_nonneg (fun i _=> sum_nonneg (fun j _=> mul_nonneg (mul_nonneg (wn i) (wn j)) (sq_nonneg _)))
 have e1:(∑i,∑j,w i*w j*(d i)^2)=T*H:=by
  calc _=∑i,(w i*(d i)^2)*T:=by apply sum_congr rfl;intro i _;unfold T totalW;rw[mul_sum];apply sum_congr rfl;intro j _;ring
       _=_:=by rw[←sum_mul,mul_comm]
 have e2:(∑i,∑j,w i*w j*(d j)^2)=T*H:=by rw[sum_comm,←e1];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
 have e3:(∑i,∑j,2*(w i*d i)*(w j*d j))=2*Q^2:=by
  calc _=∑i,2*(w i*d i)*Q:=by apply sum_congr rfl;intro i _;rw[qeq,mul_sum]
       _= (∑i,2*(w i*d i))*Q:=by rw[sum_mul]
       _=2*Q^2:=by rw[←mul_sum,←qeq];ring
 have vv:(∑i,∑j,w i*w j*(d i-d j)^2)=2*T*H-2*Q^2:=by
  have p:∀i j,w i*w j*(d i-d j)^2=w i*w j*(d i)^2+w i*w j*(d j)^2-2*(w i*d i)*(w j*d j):=by intro i j;ring
  simp_rw[p,sum_sub_distrib,sum_add_distrib];rw[e1,e2,e3];ring
 rw[vv]at var
 have h:=mul_le_mul_of_nonneg_right s tn
 by_contra! neg
 have qp:0< Q:=by by_contra! bad;nlinarith only[bad,neg,sq_nonneg T]
 have conflict:=mul_lt_mul_of_pos_right neg qp
 nlinarith only[var,h,conflict]
end WeightedMantelPhysics29
end

/- Module ClebschDeficit29 -/
section
namespace ClebschDeficit29
open Finset H14Moment ClebschMatchingGeometry29 ClebschIdentities29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem binary:∀i j,G i j=0∨G i j=1:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem triangle:∀i j k,G i j=1→ G i k+G j k≤1:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem edgePartition:∀i j,G i j=(∑k:Coord,masked G (side k false) i j)+(∑k:Coord,masked G (side k true) i j):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem valSum {α:Type}[Fintype α](a:α→ Mat 16)(w:Wt 16):qval (fun i j=>∑k,a k i j) w=∑k,qval (a k) w:=by
 unfold qval;simp only[Int.cast_sum,sum_mul]
 calc _=∑i:Site,∑k:α,∑j:Site,(a k i j:ℝ)*w i*w j:=sum_congr rfl fun i _=> sum_comm
      _=_:=sum_comm

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem allCost (w:Wt 16):qval G w/2=E false w+E true w:=by
 have q:G=(fun i j=>(∑k:Coord,masked G (side k false) i j)+(∑k:Coord,masked G (side k true) i j)):=funext fun i=> funext (edgePartition i)
 nth_rw 1 [q];rw[valAdd,valSum,valSum]
 unfold E cost;simp only[maskQ,div_eq_mul_inv,←sum_mul];ring

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def inPair (j:Site):Bool:=(#[1,2,3,4,5,6,8,9,10,12]:Array Site).contains j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def deficit (m:ℝ)(w:Wt 16):Wt 16:=fun j=> if inPair j then m-w j else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem totalDeficit (m:ℝ)(w:Wt 16):totalW (deficit m w)=10*m-X w:=by
 simp [totalW,deficit,inPair,X,xs,sum16,sum10];ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairDeficit (m:ℝ)(w:Wt 16):P (deficit m w)=15*m^2-3*m*X w+P w:=by
 simp [P,deficit,inPair,X,xs,ea,eb,sum10,sum15];ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem extraDeficit (m:ℝ)(w:Wt 16):Z (deficit m w)=0 ∧ Y (deficit m w)=0 ∧ (∀i:Coord,deficit m w (ys i)=0):=by
 constructor
 · simp [Z,deficit,inPair]
 · constructor
   · simp [Y,deficit,inPair,ys,sum5]
   · intro i;fin_cases i <;> simp [ys,deficit,inPair]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem weightedBound (m:ℝ)(w:Wt 16)(cap:∀i,w i≤ m):
 P w≤15*m^2-3*m*(10*m-X w)+(10*m-X w)^2/4:=by
 let v:=deficit m w
 have vn:∀i,0≤ v i:=by intro i;unfold v deficit;split <;> simp [sub_nonneg.mpr (cap i)]
 have f:=WeightedMantelPhysics29.weighted G sy binary triangle v vn
 have ⟨z,y,ys0⟩:=extraDeficit m w
 have ef:E false v=P v:=by rw[heavyE];simp[v,z]
 have et:E true v=0:=by rw[lightE];apply sum_eq_zero;intro i _;change deficit m w (ys i)*S i v=0;rw[ys0];ring
 have h:=allCost v;rw[ef,et]at h
 have mass:totalW v=10*m-X w:=totalDeficit m w
 have pair:P v=15*m^2-3*m*X w+P w:=pairDeficit m w
 rw[mass]at f;nlinarith only[f,h,pair]
end ClebschDeficit29
end

/- Module ClebschPetersenVariation29 -/
section
/- Stronger and shorter Petersen variation bound: the exact pair-disjointness
identity gives the Laplacian gap two, and the sum of squared edge differences
is bounded by the square of their total absolute variation. No sorted level
sets or large path tables are necessary. -/
namespace ClebschPetersenVariation29
open Finset H14Moment ClebschMatchingGeometry29 ClebschIdentities29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def edgeSq (w:Wt 16):ℝ:=∑e:PE,(w (ea e)-w (eb e))^2

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem edgeEq (w:Wt 16):edgeSq w=3*(∑i:Pair,(w (xs i))^2)-2*P w:=by
 simp [edgeSq,P,sum10,sum15,ea,eb,xs];ring

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sqBound (w:Wt 16):edgeSq w≤(PV w)^2:=by
 let v:=fun e:PE=>|w (ea e)-w (eb e)|
 have vn:∀e,0≤ v e:=fun _=> abs_nonneg _
 have le (e:PE):v e≤ PV w:=single_le_sum (fun j _=> vn j) (mem_univ e)
 have q:edgeSq w=∑e,v e*v e:=by unfold edgeSq;apply sum_congr rfl;intro e _;unfold v;rw[←abs_mul,←sq,abs_of_nonneg (sq_nonneg _)]
 rw[q]
 calc _≤∑e,v e*PV w:=sum_le_sum (fun e _=> mul_le_mul_of_nonneg_left (le e) (vn e))
      _=(PV w)^2:=by rw[←sum_mul];change PV w*PV w=_;ring

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem variance (w:Wt 16):P w≤(3/20:ℝ)*(X w)^2+(1/4:ℝ)*(PV w)^2:=by
 have ss:0≤∑i:Coord,(S i w-2*X w/5)^2:=sum_nonneg (fun _ _=> sq_nonneg _)
 have eq2:∑i:Coord,(S i w-2*X w/5)^2=(∑i:Coord,(S i w)^2)-4*(X w)^2/5:=by
  have sm:=sumS w
  simp only[sum5]at sm ⊢
  nlinarith only[congrArg (fun z:ℝ=> z*X w) sm]
 rw[eq2]at ss
 have e:=sqBound w;rw[edgeEq]at e
 nlinarith only[e,ss,pairIdentity w]
end ClebschPetersenVariation29
end

/- Module ClebschNearCanonical29 -/
section
namespace ClebschNearCanonical29
open Finset H14Moment ClebschMatchingGeometry29 ClebschMatchingLaws29 ClebschMatchVariation29 ClebschIdentities29

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem canonical (b:Bool)(w:Wt 16)(wn:∀j,0≤ w j)(mass0:totalW w=10)(capM:∀j,w j≤101/100)
 (capI:∀S,Indep S→ mass S w≤4)(heavy:∀i:Coord,5≤ mass (side i b) w):ErdosPhysicalShrink25.Sol G w:=by
 classical
 by_contra bad
 let t:Coord→ℝ:=fun i=> mass (side i b) w-5
 have tn (i):0≤ t i:=sub_nonneg.mpr (heavy i)
 have tm (i): mass (side i b) w=5+t i:=by unfold t;ring
 have laws (i):=allLaws i b w wn mass0 (t i) (tn i) (tm i) capI bad
 have lightL (i): 4-5*t i≤2*cost (side i (!b)) w:=by
  have p:0≤2*cost (side i (!b)) w+t i*(5-t i)-4:=(laws i).1
  nlinarith only[p,sq_nonneg (t i)]
 have lowE (i):10+4*t i≤5*cost (side i b) w:=by
  have p:0≤5*cost (side i b) w-10-4*t i:=(laws i).2.2.1
  linarith
 have aggregateE:10+4*T b w/5≤ E b w:=by
  unfold E T;change 10+4*(∑i:Coord,t i)/5≤∑i:Coord,cost (side i b) w
  simp only[sum5];linarith only[lowE 0,lowE 1,lowE 2,lowE 3,lowE 4]
 have aggregateF:10-5*T b w/2≤ E (!b) w:=by
  unfold E T;change 10-5*(∑i:Coord,t i)/2≤∑i:Coord,cost (side i (!b)) w
  simp only[sum5];linarith only[lightL 0,lightL 1,lightL 2,lightL 3,lightL 4]
 have z0:0≤ Z w:=wn 0
 have y0:0≤ Y w:=sum_nonneg (fun _ _=> wn _)
 have parts:=massParts w;rw[mass0]at parts
 have ts:=totalT w mass0
 have cside (i):mass (side i false) w+mass (side i true) w=10:=by
  obtain ⟨ds,un⟩:=sidePart i false
  change Disjoint (side i false) (side i true) at ds
  change side i false∪side i true=univ at un
  rw[←show mass (side i false∪side i true) w=mass (side i false) w+mass (side i true) w from sum_union ds,un];exact mass0
 cases b
 · have sEq (i):S i w=5-Y w+w (ys i)-t i:=by
    have h:=lightMass i w;have e:=tm i;have q:=cside i;change mass (side i false) w=5+t i at e;linarith only[h,e,q]
   have bound (i):w (ys i)*S i w≤(5-Y w+101/100)*w (ys i):=by
    rw[sEq];have a:=mul_nonneg (wn (ys i)) (sub_nonneg.mpr (capM (ys i)));have c:=mul_nonneg (wn (ys i)) (tn i);nlinarith only[a,c]
   have upperF:E true w≤(601/100:ℝ)*Y w-(Y w)^2:=by
    rw[lightE]
    have f:=sum_le_sum (s:=univ) (fun i _=> bound i)
    rw[←mul_sum]at f;change ∑i:Coord,w (ys i)*S i w≤(5-Y w+101/100)*Y w at f;nlinarith only[f]
   have Dhi:D w≤58/25:=by
    change 10-5*T false w/2≤ E true w at aggregateF
    rw[ts.1]at aggregateF
    have q:=sq_nonneg (Y w-601/200)
    nlinarith only[q,aggregateF,upperF]
   have lim (i):=limits i false w wn mass0 (t i) (tn i) (tm i) (101/100) capM bad
   have rk (i):t i+delta i false w<26/25:=by
    have h:4<(5-(t i+delta i false w))*(101/100:ℝ):=(lim i).2.1
    linarith
   have deltaN (i):=deltaNN i false w
   have r0:0≤ R w:=sum_nonneg (fun i _=> deltaN i)
   have Rhi:R w<1/5+2*D w:=by
    have f:T false w+R w<26/5:=by
     unfold T R;change (∑i:Coord,t i)+(∑i:Coord,delta i false w)<26/5
     simp only[sum5];linarith only[rk 0,rk 1,rk 2,rk 3,rk 4]
    rw[ts.1]at f;linarith
   have Dlo:-1/10≤ D w:=by linarith
   have strictE (i):5*t i-1+25*delta i false w/26<4*(cost (side i false) w-2):=by
    have a:(t i+delta i false w)<5:=(lim i).1
    have nn0:=deltaN i
    -- Keep strictness from the actual physical matching product, not just its rounded numerical bound.
    obtain ⟨f,eq⟩:=largerMass i false w
    obtain ⟨mLt,p⟩:=heavyProduct i false f w wn mass0 (t i) (tn i) (tm i) bad
    have h1:2*mass (trav i false f) w=5+t i+delta i false w:=by rw[eq,tm]
    have q:4*t i<(5-t i-delta i false w)*(cost (side i false) w-2):=by
     nlinarith only[p,congrArg (fun x:ℝ=> x*(cost (side i false) w-2)) h1]
    exact ClebschNearScalar29.lowerStrict _ _ _ (tn i) nn0 (rk i) q
   have strong:15-5*D w/2+25*R w/104< E false w:=by
    have q: (5*(T false w)-5+25*(R w)/26)<4*(E false w-10):=by
     unfold E T R;change 5*(∑i:Coord,t i)-5+25*(∑i:Coord,delta i false w)/26<4*((∑i:Coord,cost (side i false) w)-10)
     simp only[sum5];linarith only[strictE 0,strictE 1,strictE 2,strictE 3,strictE 4]
    rw[ts.1]at q;linarith
   have yeq:Y w=D w+Z w:=by unfold D;ring
   have xeq:X w=10-D w-2*Z w:=by linarith only[yeq,parts]
   have dz:-Z w≤ D w:=by linarith only[yeq,y0]
   have zm:Z w≤101/100:=capM 0
   by_cases small:D w≤1/10
   · have rh:R w≤2/5:=by linarith
     have pv0:0≤ PV w:=sum_nonneg (fun _ _=> abs_nonneg _)
     have pvr:PV w≤ R w:=by rw[variations];exact le_add_of_nonneg_right (sum_nonneg fun _ _=> abs_nonneg _)
     have sqv:=mul_nonneg (sub_nonneg.mpr pvr) (add_nonneg r0 pv0)
     have pv:=ClebschPetersenVariation29.variance w
     have q: E false w≤ Z w*(D w+Z w)+(3/20:ℝ)*(10-D w-2*Z w)^2+(5/18:ℝ)*(R w)^2:=by
      rw[heavyE,yeq];rw[xeq]at pv;nlinarith only[pv,sqv,sq_nonneg (R w)]
     have h:=ClebschNearScalar29.near (D w) (Z w) (R w) Dlo small z0 zm dz r0 rh
     linarith only[q,h,strong]
   · have up:=ClebschDeficit29.weightedBound (101/100) w capM
     rw[xeq]at up
     have q:E false w≤ ClebschNearScalar29.U (D w) (Z w):=by rw[heavyE,yeq];unfold ClebschNearScalar29.U;nlinarith only[up]
     by_cases d15:D w≤3/2
     · have h:=ClebschNearScalar29.lowUpper (D w) (Z w) (le_of_not_ge small) d15 z0 zm
       linarith only[q,h,strong,r0]
     · have h:=ClebschNearScalar29.highUpper (D w) (Z w) (le_of_not_ge d15) Dhi z0 zm
       rw[ts.1]at aggregateE;linarith only[q,h,aggregateE]
 · have sEq (i):S i w=5-Y w+w (ys i)+t i:=by
    have h:=lightMass i w;have e:=tm i;change mass (side i true) w=5+t i at e;linarith only[h,e]
   have bound (i):w (ys i)*S i w≤(5-Y w+101/100)*w (ys i)+(101/100:ℝ)*t i:=by
    rw[sEq];have a:=mul_nonneg (wn (ys i)) (sub_nonneg.mpr (capM (ys i)));have c:=mul_nonneg (tn i) (sub_nonneg.mpr (capM (ys i)));nlinarith only[a,c]
   have up:E true w≤(601/100:ℝ)*Y w-(Y w)^2+(101/100:ℝ)*T true w:=by
    rw[lightE];have f:=sum_le_sum (s:=univ) (fun i _=> bound i)
    rw[sum_add_distrib,←mul_sum,←mul_sum]at f
    change (∑i:Coord,w (ys i)*S i w)≤(5-Y w+101/100)*Y w+(101/100:ℝ)*T true w at f
    nlinarith only[f]
   have tl:T true w≤2*Y w-5:=by rw[ts.2];unfold D;linarith only[z0]
   exact ClebschNearScalar29.oddImpossible _ _ _ y0 tl aggregateE up
end ClebschNearCanonical29
end

/- Module ClebschNearUniform29 -/
section
namespace ClebschNearUniform29
open Finset H14Moment ClebschMatchingGeometry29

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def shift (s j:Site):Site:=⟨(s.val ^^^ j.val)%16,Nat.mod_lt _ (by decide)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem invol:∀s j,shift s (shift s j)=j:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem graphShift:∀s j k,G (shift s j) (shift s k)=G j k:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem bitShift:∀s i j,bit i (shift s j)=(if bit i j then !(bit i s) else bit i s):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem normalizePattern:∀q:Coord→ Bool,∃(s:Site)(b:Bool),∀i:Coord,q i=(if b then !(bit i s) else bit i s):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def perm (s:Site):Equiv.Perm Site:=⟨shift s,shift s,invol s,invol s⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem qShift (s:Site)(w:Wt 16):qval G (fun j=> w (shift s j))=qval G w:=by
 let p:=perm s
 unfold qval
 calc _=∑i:Site,∑j:Site,(G (shift s i) (shift s j):ℝ)*w (shift s i)*w (shift s j):=by simp only[graphShift]
      _=∑i:Site,∑j:Site,(G (shift s i) j:ℝ)*w (shift s i)*w j:=sum_congr rfl fun i _=> Equiv.sum_comp p (fun j=>(G (shift s i) j:ℝ)*w (shift s i)*w j)
      _=_:=Equiv.sum_comp p (fun i=>∑j,(G i j:ℝ)*w i*w j)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem massShift (s:Site)(w:Wt 16):totalW (fun j=> w (shift s j))=totalW w:=Equiv.sum_comp (perm s) w

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sideShift (s:Site)(b:Bool)(i:Coord)(w:Wt 16):
 mass (side i b) (fun j=> w (shift s j))=mass (side i (if b then !(bit i s) else bit i s)) w:=by
 let p:=perm s
 rw[ClebschIdentities29.massSide,ClebschIdentities29.massSide]
 calc _=∑j:Site,if bit i (shift s j)=(if b then !(bit i s) else bit i s) then w (shift s j) else 0:=by
       apply sum_congr rfl;intro j _;rw[bitShift];cases b <;> cases h:bit i j <;> cases h2:bit i s <;> simp
      _=_:=Equiv.sum_comp p (fun j=> if bit i j=(if b then !(bit i s) else bit i s) then w j else 0)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem shiftedIndep (s:Site)(w:Wt 16)(cap:∀I:Finset Site,Indep I→ mass I w≤4):
 ∀I:Finset Site,Indep I→ mass I (fun j=> w (shift s j))≤4:=by
 intro I h
 let p:=perm s
 have ok:Indep (I.map p.toEmbedding):=by
  intro i hi j hj
  obtain ⟨a,ha,rfl⟩:=mem_map.mp hi;obtain ⟨b,hb,rfl⟩:=mem_map.mp hj
  change G (shift s a) (shift s b)=0;rw[graphShift];exact h a ha b hb
 unfold mass at *
 have e:(∑j∈I,w (p j))=∑j∈I.map p.toEmbedding,w j:=by rw[Finset.sum_map];rfl
 change (∑j∈I,w (p j))≤4;rw[e];exact cap _ ok

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem unshiftSol (s:Site)(w:Wt 16)(h:ErdosPhysicalShrink25.Sol G (fun j=> w (shift s j))):ErdosPhysicalShrink25.Sol G w:=by
 obtain ⟨u,bd,sz,pay⟩:=h
 refine ⟨fun j=> u (shift s j),fun j=>⟨(bd (shift s j)).1,?_⟩,?_,?_⟩
 · have h: u (shift s j)≤ w (shift s (shift s j)):=(bd (shift s j)).2
   rwa[invol]at h
 · rw[massShift]at sz;rw[massShift];exact sz
 · rw[massShift]at pay;rwa[qShift]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem nearUniform (w:Wt 16)(wn:∀j,0≤ w j)(all:totalW w=10)(capM:∀j,w j≤101/100)(capI:∀I:Finset Site,Indep I→ mass I w≤4):
 ErdosPhysicalShrink25.Sol G w:=by
 classical
 let q:Coord→ Bool:=fun i=> decide (mass (side i false) w≤ mass (side i true) w)
 have heavy (i):5≤ mass (side i (q i)) w:=by
  obtain ⟨ds,un⟩:=sidePart i false
  change Disjoint (side i false) (side i true) at ds
  change side i false∪side i true=univ at un
  have t:mass (side i false) w+mass (side i true) w=10:=by
   rw[←show mass (side i false∪side i true) w=mass (side i false) w+mass (side i true) w from sum_union ds,un];exact all
  unfold q;by_cases h:mass (side i false) w≤ mass (side i true) w
  · simp only[h,decide_true];linarith
  · simp only[h,decide_false];linarith
 obtain ⟨s,b,h⟩:=normalizePattern q
 apply unshiftSol s w
 apply ClebschNearCanonical29.canonical b _ (fun j=> wn _) (by rwa[massShift]) (fun j=> capM _) (shiftedIndep s w capI)
 intro i;rw[sideShift,←h i];exact heavy i
end ClebschNearUniform29
end

/- Module ClebschNearActual29 -/
section
namespace ClebschNearActual29
open Finset H14Moment ClebschMatchingGeometry29

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def mask (i j:Site):Bool:=((#[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]:Array ℕ)[i.val]?.getD 0).testBit j.val

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem actual (w:Wt 16)(wn:∀i,0≤ w i)(normal:totalW w=1)(cm:∀i,1000*w i≤101)
 (ci:∀I:Finset Site,(∀i∈I,∀j∈I,¬mask i j=true)→5*(∑i∈I,w i)≤2):
 ∃s:Wt 16,(∀i,0≤ s i∧s i≤ w i)∧totalW s=1/2∧25*(∑i:Site,∑j:Site,if mask i j then s i*s j else 0)≤1:=by
 classical
 let v:=fun i:Site=>10*w i
 have vn:∀i,0≤ v i:=fun i=> mul_nonneg (by norm_num) (wn i)
 have vm:totalW v=10:=by unfold v totalW;rw[←mul_sum];change 10*totalW w=10;rw[normal,mul_one]
 have vc:∀i,v i≤101/100:=by intro i;unfold v;linarith only[cm i]
 have vi:∀I:Finset Site,Indep I→ mass I v≤4:=by
  intro I indep
  have h:∀i∈I,∀j∈I,¬mask i j=true:=by
   intro i hi j hj e
   have z:=indep i hi j hj
   change (if mask i j then (1:ℤ)else 0)=0 at z
   simp[e]at z
  have q:=ci I h
  unfold mass v;rw[←mul_sum];linarith only[q]
 obtain ⟨x,bd,sz,pay⟩:=ClebschNearUniform29.nearUniform v vn vm vc vi
 let s:=fun i:Site=>(10:ℝ)⁻¹*x i
 have eq:qval G s=∑i:Site,∑j:Site,if mask i j then s i*s j else 0:=by
  unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  have h:G i j=(if mask i j then (1:ℤ)else 0):=rfl
  rw[h];cases mask i j <;> simp
 refine ⟨s,fun i=>⟨by unfold s;exact mul_nonneg (by norm_num) (bd i).1,?_⟩,?_,?_⟩
 · unfold s;have p: x i≤10*w i:=(bd i).2;nlinarith only[p]
 · unfold s totalW;rw[←mul_sum];change (10:ℝ)⁻¹*totalW x=_;rw[sz,vm];norm_num
 · rw[←eq];unfold s;rw[ErdosPhysicalShrink25.scaleQ];rw[vm]at pay;norm_num at pay ⊢;nlinarith only[pay]
end ClebschNearActual29
end

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 :=by
 intro w cap norm zero indep small
 exact ClebschNearActual29.actual w (fun i=>(cap i).1) norm small (fun I hi=> (indep I hi).1.le)
