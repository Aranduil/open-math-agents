import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
import Mathlib
-- Source: proofs/Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R2.H1.R1.H3.R1.H2.lean (https://github.com/lefttosolve2/open-math-agents/pull/414143)
-- Credit: @damred, @huurou
/-!
# All actual ten-site near-pentagon weights on the exact 16-site Clebsch host
Complete actual weighted theorem, derived by exact finite generator geometry
and Reznikov's local pentagon selection argument (hexagon:2612.03191v1,
§4–5). No floating-point proof or unmatched host. Credit Ivan Reznikov,
@planet-poler-egion #402645, and @damred spectral host reduction.
No claim of mathematical priority, full Clebsch, or unrestricted #128.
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

/- Module ClebschPentagonGeometry29 -/
section
/- Concrete ten pentagon-based selections in Reznikov §4. Every advertised
adjacency and nonadjacency is checked for the actual inherited Clebsch matrix. -/
namespace ClebschPentagonGeometry29
open Finset H14Moment ClebschMatchingGeometry29 ClebschIdentities29

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def c (i:Coord):Site:=(#[3,6,12,8,1]:Array Site)[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def a (i:Coord):Site:=(#[7,15,14,13,11]:Array Site)[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def b (i:Coord):Site:=(#[4,9,2,5,10]:Array Site)[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def idx (i:Coord)(d:Bool)(k:Coord):Coord:=if d then i+k else ⟨(i.val+5-k.val)%5,by omega⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev j (i:Coord)(d:Bool):Coord:=idx i d 1
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev t (i:Coord)(d:Bool):Coord:=idx i d 2
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev g (i:Coord)(d:Bool):Coord:=idx i d 3
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev h (i:Coord)(d:Bool):Coord:=idx i d 4
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def p (w:Wt 16)(i:Coord):ℝ:=w (c i)+w (a i)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def u (w:Wt 16)(i:Coord):ℝ:=4-p w (i+2)-p w (i+3)-w (b i)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def B (w:Wt 16):ℝ:=∑i:Coord,w (b i)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def W (w:Wt 16):ℝ:=B w+w 0

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def base (i:Coord)(d:Bool):Finset Site:={c i,a i,c (j i d),a (j i d),b (g i d),b (h i d),0}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def hood (i:Coord):Finset Site:={c (i+2),a (i+2),c (i+3),a (i+3),b i}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def r (w:Wt 16)(i:Coord)(d:Bool):ℝ:=1+u w (g i d)-w (b (h i d))-w 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def excess (w:Wt 16)(i:Coord)(d:Bool):ℝ:=(w (a i)+w (b (g i d)))*w (b (h i d))+(w (a i)+w (a (j i d)))*w 0+p w i*r w i d-2

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem hoodInd:∀i,Indep (hood i):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem outside:∀i d,c (t i d)∉base i d∧a (t i d)∉base i d∧c (t i d)≠a (t i d)∧G (c (t i d)) (a (t i d))=0:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem diag:∀i:Site,G i i=0:=by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem hoodMass (i:Coord)(w:Wt 16):mass (hood i) w=p w (i+2)+p w (i+3)+w (b i):=by
 fin_cases i <;> simp [mass,hood,p,c,a,b,Finset.sum_insert] <;> ring

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem baseMass (i:Coord)(d:Bool)(w:Wt 16):mass (base i d) w=5-r w i d:=by
 fin_cases i <;> cases d <;> simp [mass,base,r,u,p,idx,c,a,b,Finset.sum_insert] <;> ring

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem totalParts (w:Wt 16):(∑i:Coord,p w i)+B w+w 0=totalW w:=by
 simp [p,B,c,a,b,sum5,sum16,totalW];ring

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sumU (w:Wt 16)(all:totalW w=10):∑i:Coord,u w i=B w+2*w 0:=by
 have q:=totalParts w;rw[all]at q
 simp [u,p,B,sum5,c,a,b]at q ⊢;linarith

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rOther (w:Wt 16)(all:totalW w=10)(i:Coord)(d:Bool):r w i d=p w (t i d)-1-u w (j i d)+w (b i)+w (b (t i d)):=by
 have q:=totalParts w;rw[all]at q
 fin_cases i <;> cases d <;> simp [r,u,p,idx,c,a,b,B,sum5]at q ⊢ <;> linarith

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem costMat:∀i d v x,masked G (base i d) v x=
 sym (basis (a i)) (basis (b (h i d))) v x+sym (basis (b (g i d))) (basis (b (h i d))) v x+
 sym (basis (a i)) (basis 0) v x+sym (basis (a (j i d))) (basis 0) v x:=by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem baseCost (i:Coord)(d:Bool)(w:Wt 16):qval G (H14Moment.restrict (base i d) w)=2*((w (a i)+w (b (g i d)))*w (b (h i d))+(w (a i)+w (a (j i d)))*w 0):=by
 rw[←maskQ]
 have q:=funext (fun v=> funext (costMat i d v))
 rw[q,valAdd,valAdd,valAdd,valSym,valSym,valSym,valSym];simp only[basisVal];ring

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem dotMatC:∀i d x,nbrMask G (c (t i d)) (base i d) x=basis (c i) x+basis (a i) x:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem dotMatA:∀i d x,nbrMask G (a (t i d)) (base i d) x=basis (c i) x+basis 0 x+basis (b (g i d)) x:=by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem dotC (i:Coord)(d:Bool)(w:Wt 16):dotA G (c (t i d)) (H14Moment.restrict (base i d) w)=p w i:=by
 rw[←nbrL,funext (dotMatC i d)]
 unfold lval;simp only[Int.cast_add,add_mul,sum_add_distrib];change lval (basis (c i)) w+lval (basis (a i)) w=p w i;rw[basisVal,basisVal];rfl

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem dotA'(i:Coord)(d:Bool)(w:Wt 16):dotA G (a (t i d)) (H14Moment.restrict (base i d) w)=w (c i)+w 0+w (b (g i d)):=by
 rw[←nbrL,funext (dotMatA i d)]
 unfold lval;simp only[Int.cast_add,add_mul,sum_add_distrib];change lval (basis (c i)) w+lval (basis 0) w+lval (basis (b (g i d))) w=_;rw[basisVal,basisVal,basisVal]
end ClebschPentagonGeometry29
end

/- Module ClebschPentagonPhysical29 -/
section
namespace ClebschPentagonPhysical29
open Finset H14Moment ClebschMatchingGeometry29 ClebschPentagonGeometry29 ErdosPhysicalShrink25

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem uNN (w:Wt 16)(cap:∀I:Finset Site,Indep I→ mass I w≤4)(k:Coord):0≤ u w k:=by
 have q:=cap _ (hoodInd k);rw[hoodMass]at q;unfold u;linarith

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem dotAdd (x y:Wt 16)(k:Site):dotA G k (fun v=> x v+y v)=dotA G k x+dotA G k y:=by simp [dotA,mul_add,sum_add_distrib]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem spikeMass (k:Site)(x:ℝ):totalW (spike k x)=x:=by simp [totalW,spike]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem physical (w:Wt 16)(wn:∀i,0≤ w i)(all:totalW w=10)(bad:¬Sol G w)(i:Coord)(d:Bool)(l:ℝ)
 (ln:0≤ l)(la:l≤ w (a (t i d)))(rn:0≤ r w i d-l)(rc:r w i d-l≤ w (c (t i d))):
 0< excess w i d+l*(w 0+w (b (g i d))-w (a i)):=by
 classical
 let s:=base i d;let ct:=c (t i d);let ats:=a (t i d)
 let x:=H14Moment.restrict s w
 let y:=fun j=> x j+spike ct (r w i d-l) j
 let v:=fun j=> y j+spike ats l j
 obtain ⟨hc,ha,ne,nbr⟩:=outside i d
 have hnc:G ats ct=0:=by change G (a (t i d)) (c (t i d))=0;rw[sy];exact nbr
 have vb (j:Site):0≤ v j∧v j≤ w j:=by
  unfold v y x;by_cases b:j∈s
  · have c:j≠ct:=by intro e;subst j;exact hc b
    have a:j≠ats:=by intro e;subst j;exact ha b
    simp [H14Moment.restrict,b,spike,c,a,wn j]
  · by_cases c:j=ct
    · subst j;have aa:ct≠ats:=ne;simp [H14Moment.restrict,b,spike,aa,rn];linarith only[rc]
    · by_cases a:j=ats
      · subst j;simp [H14Moment.restrict,b,spike,c,ln];exact la
      · simp [H14Moment.restrict,b,spike,c,a,wn j]
 have vm:totalW v=5:=by
  unfold v y totalW;rw[sum_add_distrib,sum_add_distrib]
  change totalW x+totalW (spike ct (r w i d-l))+totalW (spike ats l)=5
  rw[spikeMass,spikeMass];unfold x s;rw[massEq,baseMass];ring
 have cost:4< qval G v:=by
  by_contra! h;apply bad
  refine ⟨v,vb,?_,?_⟩
  · rw[vm,all];norm_num
  · rw[all];linarith
 have qa:qval G y=qval G x+2*(r w i d-l)*p w i:=by unfold y;rw[quadraticFill G sy ct (diag ct),dotC]
 have qb:dotA G ats y=w (c i)+w 0+w (b (g i d)):=by
  unfold y;rw[dotAdd]
  have z:dotA G ats (spike ct (r w i d-l))=0:=by
   unfold dotA spike;rw[sum_eq_single ct]
   · simp [hnc]
   · intro j _ ne;simp [ne]
   · simp
  rw[z,add_zero];exact dotA' i d w
 unfold v at cost;rw[quadraticFill G sy ats (diag ats),qa,qb]at cost
 have qx:qval G x=2*((w (a i)+w (b (g i d)))*w (b (h i d))+(w (a i)+w (a (j i d)))*w 0):=baseCost i d w
 rw[qx]at cost
 unfold excess p at *;nlinarith only[cost]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowOf (w:Wt 16)(wn:∀i,0≤ w i)(all:totalW w=10)(bad:¬Sol G w)(i:Coord)(d:Bool)(l L H:ℝ)
 (ln:0≤ l)(la:l≤ w (a (t i d)))(rn:0≤ r w i d-l)(rc:r w i d-l≤ w (c (t i d)))
 (up:2*l≤ L)(lo:H≤2*l):0<2*excess w i d+L*(w 0+w (b (g i d)))-H*w (a i):=by
 have q:=physical w wn all bad i d l ln la rn rc
 have fee:=mul_nonneg (sub_nonneg.mpr up) (add_nonneg (wn 0) (wn (b (g i d))))
 have credit:=mul_nonneg (sub_nonneg.mpr lo) (wn (a i))
 nlinarith only[q,fee,credit]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem fiveRows (w:Wt 16)(wn:∀i,0≤ w i)(all:totalW w=10)(cap:∀i,w i≤2)
 (ind:∀I:Finset Site,Indep I→ mass I w≤4)(dom:∀i,w (a i)≤ w (c i))(bad:¬Sol G w)(i:Coord)(d:Bool)
 (r0:0≤ r w i d)(rh:r w i d≤ p w (t i d)):
 let upper1:=2*w (a (t i d));let upper2:=u w (g i d)+w (b i)+w (b (t i d))
 let lower1:ℝ:=0;let lower2:=2*(r w i d-w (c (t i d)))
 let F (L H:ℝ):Prop:=0<2*excess w i d+L*(w 0+w (b (g i d)))-H*w (a i)
 F upper1 lower1 ∧ F upper1 lower2 ∧ F upper2 lower1 ∧ F upper2 lower2 ∧
 F upper1 (w (a (t i d))-2*w (b (h i d))-2*w 0):=by
 dsimp only
 let ct:=w (c (t i d));let ats:=w (a (t i d));let rr:=r w i d
 let l:=max 0 (rr-ct)
 let h0:=min ats rr
 have ct0:0≤ ct:=wn _;have at0:0≤ ats:=wn _
 have low0:0≤ l:=le_max_left _ _
 have lowAt:l≤ ats:=by apply max_le at0;change rr-ct≤ ats;change rr≤ ct+ats at rh;linarith
 have lowR:0≤ rr-l:=by unfold l;apply sub_nonneg.mpr;apply max_le r0;linarith
 have lowC:rr-l≤ ct:=by have z:rr-ct≤ l:=le_max_right _ _;linarith
 have high0:0≤ h0:=le_min at0 r0
 have highAt:h0≤ ats:=min_le_left _ _
 have highR:0≤ rr-h0:=sub_nonneg.mpr (min_le_right _ _)
 have highC:rr-h0≤ ct:=by
  have ll:rr-ct≤ h0:=by
   apply le_min
   · change rr≤ ct+ats at rh;linarith
   · linarith
  linarith
 have rel:2*rr-(ct+ats)=u w (g i d)-u w (j i d)+w (b i)+w (b (t i d))-w (b (h i d))-w 0:=by
  have v:=rOther w all i d
  have e:rr=1+u w (g i d)-w (b (h i d))-w 0:=rfl
  change rr=ct+ats-1-u w (j i d)+w (b i)+w (b (t i d)) at v
  linarith
 have upper2:2*l≤ u w (g i d)+w (b i)+w (b (t i d)):=by
  unfold l;by_cases q:rr-ct≤0
  · rw[max_eq_left q];linarith only[uNN w ind (g i d),wn (b i),wn (b (t i d))]
  · rw[max_eq_right (le_of_not_ge q)];have e:ats≤ ct:=dom _
    nlinarith only[rel,e,uNN w ind (j i d),wn (b (h i d)),wn 0]
 have lower2:2*(rr-ct)≤2*l:=by unfold l;linarith only[le_max_right 0 (rr-ct)]
 have highLo:ats-2*w (b (h i d))-2*w 0≤2*h0:=by
  unfold h0;by_cases e:ats≤ rr
  · rw[min_eq_left e];linarith only[at0,wn (b (h i d)),wn 0]
  · rw[min_eq_right (le_of_not_ge e)]
    have v:rr=1+u w (g i d)-w (b (h i d))-w 0:=rfl
    have ac:ats≤2:=cap _
    linarith only[v,ac,uNN w ind (g i d)]
 refine ⟨rowOf w wn all bad i d l _ _ low0 lowAt lowR lowC (by linarith only[lowAt]) (by linarith only[low0]),
         rowOf w wn all bad i d l _ _ low0 lowAt lowR lowC (by linarith only[lowAt]) lower2,
         rowOf w wn all bad i d l _ _ low0 lowAt lowR lowC upper2 (by linarith only[low0]),
         rowOf w wn all bad i d l _ _ low0 lowAt lowR lowC upper2 lower2,
         rowOf w wn all bad i d h0 _ _ high0 highAt highR highC (by linarith only[highAt]) highLo⟩
end ClebschPentagonPhysical29
end

/- Module ClebschPentagonLocal29 -/
section
/- Full near-pentagon ten-site region of Reznikov §4. This is stronger
than a complete five-site core, since lawful edges between the a-sites
may be absent. Strict no-half assumption eliminates equality directly. -/
namespace ClebschPentagonLocal29
open Finset H14Moment ClebschMatchingGeometry29 ClebschPentagonGeometry29 ClebschPentagonPhysical29 ClebschIdentities29 ErdosPhysicalShrink25

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def q (w:Wt 16)(i:Coord):ℝ:=max 0 (w (a i)-1/5)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def Q (w:Wt 16):ℝ:=∑i:Coord,q w (i+4)*q w (i+1)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def bound (w:Wt 16)(i:Coord)(d:Bool):ℝ:=excess w i d+(u w (g i d)+w (b i)+w (b (t i d)))*(w (b (g i d))+w 0)/2-8*q w i*q w (t i d)/11

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem bNN (w:Wt 16)(wn:∀i,0≤ w i):0≤ B w:=sum_nonneg (fun _ _=> wn _)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem bLe (w:Wt 16)(wn:∀i,0≤ w i)(i:Coord):w (b i)≤ B w:=single_le_sum (fun j _=> wn (b j)) (mem_univ i)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairRel (w:Wt 16)(i:Coord):p w i+p w (i+1)=4-u w (i+3)-w (b (i+3)):=by
 fin_cases i <;> simp [u,p,c,a,b] <;> ring

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pRange (w:Wt 16)(wn:∀i,0≤ w i)(all:totalW w=10)(ind:∀I:Finset Site,Indep I→ mass I w≤4)(i:Coord):
 2-W w≤ p w i∧p w i≤2+W w:=by
 have R0:p w 0+p w 1=4-u w 3-w (b 3):=pairRel w 0
 have R1:p w 1+p w 2=4-u w 4-w (b 4):=pairRel w 1
 have R2:p w 2+p w 3=4-u w 0-w (b 0):=pairRel w 2
 have R3:p w 3+p w 4=4-u w 1-w (b 1):=pairRel w 3
 have R4:p w 4+p w 0=4-u w 2-w (b 2):=pairRel w 4
 have Q:=sumU w all
 have Wsum:B w=∑i:Coord,w (b i):=rfl
 simp only[sum5]at Q Wsum
 unfold W
 fin_cases i
 · change 2-(B w+w 0)≤ p w 0 ∧ p w 0≤2+(B w+w 0);constructor <;> linarith only[R0,R1,R2,R3,R4,Q,Wsum,uNN w ind 0,uNN w ind 1,uNN w ind 2,uNN w ind 3,uNN w ind 4,wn (b 0),wn (b 1),wn (b 2),wn (b 3),wn (b 4)]
 · change 2-(B w+w 0)≤ p w 1 ∧ p w 1≤2+(B w+w 0);constructor <;> linarith only[R0,R1,R2,R3,R4,Q,Wsum,uNN w ind 0,uNN w ind 1,uNN w ind 2,uNN w ind 3,uNN w ind 4,wn (b 0),wn (b 1),wn (b 2),wn (b 3),wn (b 4)]
 · change 2-(B w+w 0)≤ p w 2 ∧ p w 2≤2+(B w+w 0);constructor <;> linarith only[R0,R1,R2,R3,R4,Q,Wsum,uNN w ind 0,uNN w ind 1,uNN w ind 2,uNN w ind 3,uNN w ind 4,wn (b 0),wn (b 1),wn (b 2),wn (b 3),wn (b 4)]
 · change 2-(B w+w 0)≤ p w 3 ∧ p w 3≤2+(B w+w 0);constructor <;> linarith only[R0,R1,R2,R3,R4,Q,Wsum,uNN w ind 0,uNN w ind 1,uNN w ind 2,uNN w ind 3,uNN w ind 4,wn (b 0),wn (b 1),wn (b 2),wn (b 3),wn (b 4)]
 · change 2-(B w+w 0)≤ p w 4 ∧ p w 4≤2+(B w+w 0);constructor <;> linarith only[R0,R1,R2,R3,R4,Q,Wsum,uNN w ind 0,uNN w ind 1,uNN w ind 2,uNN w ind 3,uNN w ind 4,wn (b 0),wn (b 1),wn (b 2),wn (b 3),wn (b 4)]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem qRange (w:Wt 16)(wn:∀i,0≤ w i)(all:totalW w=10)(ind:∀I:Finset Site,Indep I→ mass I w≤4)(dom:∀i,w (a i)≤ w (c i))(small:W w≤1/5)(i:Coord):
 0≤ q w i∧q w i≤9/10∧w (a i)≤1/5+q w i∧8/5-q w i≤ w (c i)∧w (a i)≤11/10:=by
 have pr:=pRange w wn all ind i
 unfold p at pr
 have ac:w (a i)≤11/10:=by linarith only[pr.2,dom i,small]
 have q0:0≤ q w i:=le_max_left _ _
 have aq:w (a i)-1/5≤ q w i:=le_max_right _ _
 have qmax:q w i≤9/10:=by unfold q;apply max_le <;> linarith only[ac]
 exact ⟨q0,qmax,by linarith only[aq],by linarith only[pr.1,aq,small],ac⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cheapTrial (w:Wt 16)(wn:∀i,0≤ w i)(all:totalW w=10)(ind:∀I:Finset Site,Indep I→ mass I w≤4)
 (dom:∀i,w (a i)≤ w (c i))(small:W w≤1/5)(bad:¬Sol G w)(i:Coord)(d:Bool):0< bound w i d:=by
 let ct:=w (c (t i d));let ats:=w (a (t i d));let rr:=r w i d
 have ct0:0≤ ct:=wn _;have at0:0≤ ats:=wn _
 have zbg:0≤ w 0+w (b (g i d)):=add_nonneg (wn _) (wn _)
 have B0:=bNN w wn;have b0:=bLe w wn (h i d);have b1:=bLe w wn (g i d)
 have large:4/5≤ rr:=by change 4/5≤1+u w (g i d)-w (b (h i d))-w 0;unfold W at small;linarith only[small,b0,uNN w ind (g i d)]
 have upper:rr≤ ct+ats:=by
  have ro:=rOther w all i d
  change rr=ct+ats-1-u w (j i d)+w (b i)+w (b (t i d)) at ro
  unfold W at small
  linarith only[ro,small,wn 0,bLe w wn i,bLe w wn (t i d),uNN w ind (j i d)]
 have r0:0≤ rr:=by linarith
 have amax:ats≤11/10:=(qRange w wn all ind dom small (t i d)).2.2.2.2
 have L0:0≤ u w (g i d)+w (b i)+w (b (t i d)):=add_nonneg (add_nonneg (uNN w ind _) (wn _)) (wn _)
 by_cases little:w (a i)≤1/5
 · let l:=max 0 (rr-ct)
   have ln:0≤ l:=le_max_left _ _
   have la:l≤ ats:=by apply max_le at0;linarith
   have lr:0≤ rr-l:=by unfold l;apply sub_nonneg.mpr;apply max_le r0;linarith
   have lc:rr-l≤ ct:=by linarith only[le_max_right 0 (rr-ct)]
   have rel:2*rr-(ct+ats)=u w (g i d)-u w (j i d)+w (b i)+w (b (t i d))-w (b (h i d))-w 0:=by
    have v:=rOther w all i d
    have e:rr=1+u w (g i d)-w (b (h i d))-w 0:=rfl
    change rr=ct+ats-1-u w (j i d)+w (b i)+w (b (t i d)) at v;linarith
   have lb:2*l≤ u w (g i d)+w (b i)+w (b (t i d)):=by
    unfold l;by_cases e:rr-ct≤0
    · rw[max_eq_left e];linarith
    · rw[max_eq_right (le_of_not_ge e)];have e:ats≤ ct:=dom _;linarith only[rel,e,uNN w ind (j i d),wn (b (h i d)),wn 0]
   have h:=physical w wn all bad i d l ln la lr lc
   have e:=mul_nonneg (sub_nonneg.mpr lb) zbg
   have c:=mul_nonneg ln (wn (a i))
   have z:q w i=0:=max_eq_left (sub_nonpos.mpr little)
   unfold bound;rw[z];nlinarith only[h,e,c]
 · let l:=min ats rr
   have ln:0≤ l:=le_min at0 r0
   have la:l≤ ats:=min_le_left _ _
   have lr:0≤ rr-l:=sub_nonneg.mpr (min_le_right _ _)
   have lc:rr-l≤ ct:=by
    have z:rr-ct≤ l:=by apply le_min <;> linarith
    linarith only[z]
   have al:8*ats/11≤ l:=by apply le_min <;> linarith
   have qt:q w (t i d)≤ ats:=by unfold q;apply max_le at0;linarith
   have lq:8*q w (t i d)/11≤ l:=by linarith only[al,qt]
   have qi:q w i=w (a i)-1/5:=max_eq_right (sub_nonneg.mpr (le_of_not_ge little))
   have e:0≤ w (a i)-(w 0+w (b (g i d)))-q w i:=by rw[qi];unfold W at small;linarith only[small,b1]
   have h:=physical w wn all bad i d l ln la lr lc
   have x:=mul_nonneg ln e
   have y:=mul_nonneg (sub_nonneg.mpr lq) ((qRange w wn all ind dom small i).1)
   have f:=mul_nonneg L0 zbg
   unfold bound;nlinarith only[h,x,y,f]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def rhs (w:Wt 16):ℝ:=
 (∑i:Coord,w (b i)*(2-w (c (i+4))-w (c (i+1))+3*(B w-w (b i))/2))+
 w 0*(6-2*(∑i:Coord,(w (c i)-w (a i)))+3*B w+2*w 0)-(∑i:Coord,(u w i)^2)-16*Q w/11

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem exactSum (w:Wt 16)(all:totalW w=10):
 (∑i:Coord,(bound w i true+bound w i false))=rhs w-2*(∑i:Coord,w (b i)*w (b (i+2))):=by
 have h:=totalParts w;rw[all]at h
 simp [p,B,c,a,b,sum5] at h
 have k2 : -2*(w 0+3)*((w 3+w 7+(w 6+w 15+(w 12+w 14+(w 8+w 13+(w 1+w 11)))))+(w 4+(w 9+(w 2+(w 5+w 10))))+w 0-10)=0:=by rw[h];ring
 simp [bound,rhs,excess,r,u,p,B,Q,c,a,b,idx,sum5]
 nlinarith only[k2]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairBound (x y:ℝ)(_xn:0≤ x)(_yn:0≤ y)(xm:x≤9/10)(ym:y≤9/10):
 -9/10+x+y≤10*x*y/9:=by nlinarith only[mul_nonneg (sub_nonneg.mpr xm) (sub_nonneg.mpr ym)]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem nearTenSites (w:Wt 16)(wn:∀i,0≤ w i)(all:totalW w=10)(ind:∀I:Finset Site,Indep I→ mass I w≤4)
 (dom:∀i,w (a i)≤ w (c i))(small:W w≤1/5):Sol G w:=by
 classical
 by_contra bad
 have pos:0<∑i:Coord,(bound w i true+bound w i false):=by
  simp only[sum5]
  linarith only[cheapTrial w wn all ind dom small bad 0 true,cheapTrial w wn all ind dom small bad 0 false,
   cheapTrial w wn all ind dom small bad 1 true,cheapTrial w wn all ind dom small bad 1 false,cheapTrial w wn all ind dom small bad 2 true,cheapTrial w wn all ind dom small bad 2 false,
   cheapTrial w wn all ind dom small bad 3 true,cheapTrial w wn all ind dom small bad 3 false,cheapTrial w wn all ind dom small bad 4 true,cheapTrial w wn all ind dom small bad 4 false]
 rw[exactSum w all]at pos
 have bterms:0≤∑i:Coord,w (b i)*w (b (i+2)):=sum_nonneg (fun _ _=> mul_nonneg (wn _) (wn _))
 have us:0≤∑i:Coord,(u w i)^2:=sum_nonneg (fun _ _=> sq_nonneg _)
 have B0:=bNN w wn;have z0:=wn 0
 have qn (i:Coord):0≤ q w i:=(qRange w wn all ind dom small i).1
 have qm (i:Coord):q w i≤9/10:=(qRange w wn all ind dom small i).2.1
 have pp (i:Coord): -9/10+q w (i+4)+q w (i+1)≤10*q w (i+4)*q w (i+1)/9:=pairBound _ _ (qn _) (qn _) (qm _) (qm _)
 have cp (i:Coord):8/5-q w i≤ w (c i):=(qRange w wn all ind dom small i).2.2.2.1
 have ap (i:Coord):w (a i)≤1/5+q w i:=(qRange w wn all ind dom small i).2.2.1
 have bpoint (i:Coord):w (b i)*(2-w (c (i+4))-w (c (i+1))+3*(B w-w (b i))/2)≤(10/9:ℝ)*B w*(q w (i+4)*q w (i+1)):=by
  have z:2-w (c (i+4))-w (c (i+1))+3*(B w-w (b i))/2≤ -9/10+q w (i+4)+q w (i+1):=by unfold W at small;linarith only[small,z0,wn (b i),cp (i+4),cp (i+1)]
  have t:=mul_le_mul_of_nonneg_left (z.trans (pp i)) (wn (b i))
  have e:=mul_le_mul_of_nonneg_right (bLe w wn i) (mul_nonneg (qn (i+4)) (qn (i+1)))
  nlinarith only[t,e]
 have bs:(∑i:Coord,w (b i)*(2-w (c (i+4))-w (c (i+1))+3*(B w-w (b i))/2))≤(10/9:ℝ)*B w*Q w:=by
  have e:=sum_le_sum (s:=univ) (fun i _=> bpoint i);rw[←mul_sum]at e;exact e
 have aps:∑i:Coord,w (a i)≤1+∑i:Coord,q w i:=by
  have e:=sum_le_sum (s:=univ) (fun i _=> ap i);rw[sum_add_distrib]at e;norm_num at e;linarith
 have tp:=totalParts w;rw[all]at tp
 have zbound:6-2*(∑i:Coord,(w (c i)-w (a i)))+3*B w+2*w 0≤ -9+4*∑i:Coord,q w i:=by
  unfold W at small
  simp only[p,sum_add_distrib]at tp
  rw[sum_sub_distrib];linarith only[aps,tp,small,z0]
 have pairSum:-9+4*(∑i:Coord,q w i)≤2*(10/9:ℝ)*Q w:=by
  unfold Q
  simp [sum5];have p0 : -9/10+q w 4+q w 1≤10*q w 4*q w 1/9:=pp 0
  have p1 : -9/10+q w 0+q w 2≤10*q w 0*q w 2/9:=pp 1
  have p2 : -9/10+q w 1+q w 3≤10*q w 1*q w 3/9:=pp 2
  have p3 : -9/10+q w 2+q w 4≤10*q w 2*q w 4/9:=pp 3
  have p4 : -9/10+q w 3+q w 0≤10*q w 3*q w 0/9:=pp 4
  linarith only[p0,p1,p2,p3,p4]
 have zz:=mul_le_mul_of_nonneg_left (zbound.trans pairSum) z0
 have Q0:0≤ Q w:=sum_nonneg (fun _ _=> mul_nonneg (qn _) (qn _))
 have neg:=mul_nonneg (show 0≤2/5-(B w+2*w 0) by unfold W at small;linarith only[small,B0]) Q0
 unfold rhs at pos;nlinarith only[pos,bs,zz,neg,Q0,us,bterms]
end ClebschPentagonLocal29
end

/- Module ClebschPentagonTenActual29 -/
section
namespace ClebschPentagonTenActual29
open Finset H14Moment ClebschMatchingGeometry29 ClebschPentagonGeometry29

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def mask (i j:Site):Bool:=((#[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]:Array ℕ)[i.val]?.getD 0).testBit j.val

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem maskG (i j:Site):mask i j=true↔G i j=1:=by unfold mask G;split <;> simp_all
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem g01:∀i j:Site,G i j=0∨G i j=1:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem nearTenActual (w:Wt 16)(wn:∀i,0≤ w i)(normal:totalW w=1)
 (ci:∀I:Finset Site,(∀i∈I,∀j∈I,¬mask i j=true)→5*(∑i∈I,w i)≤2)
 (dom:∀i,w (a i)≤ w (c i))(small:50*(w 0+w 4+w 9+w 2+w 5+w 10)≤1):
 ∃s:Wt 16,(∀i,0≤ s i∧s i≤ w i)∧totalW s=1/2∧25*(∑i:Site,∑j:Site,if mask i j then s i*s j else 0)≤1:=by
 classical
 let v:=fun i:Site=>10*w i
 have vn:∀i,0≤ v i:=fun i=> mul_nonneg (by norm_num) (wn i)
 have vm:totalW v=10:=by unfold v totalW;rw[←mul_sum];change 10*totalW w=10;rw[normal,mul_one]
 have vi:∀I:Finset Site,Indep I→ mass I v≤4:=by
  intro I indep
  have h:∀i∈I,∀j∈I,¬mask i j=true:=by
   intro i hi j hj e
   have z:=indep i hi j hj
   have e1: G i j=1:=(maskG _ _).mp e
   omega
  have q:=ci I h
  unfold mass v;rw[←mul_sum];linarith only[q]
 have vd:∀i,v (a i)≤ v (c i):=fun i=> mul_le_mul_of_nonneg_left (dom i) (by norm_num)
 have vs:W v≤1/5:=by
  unfold W B;unfold v
  simp [ClebschIdentities29.sum5,b];linarith only[small]
 obtain ⟨x,bd,sz,pay⟩:=ClebschPentagonLocal29.nearTenSites v vn vm vi vd vs
 let s:=fun i:Site=>(10:ℝ)⁻¹*x i
 have eq:qval G s=∑i:Site,∑j:Site,if mask i j then s i*s j else 0:=by
  unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  have h:G i j=(if mask i j then (1:ℤ)else 0):=rfl
  rw[h];cases mask i j <;> simp
 refine ⟨s,fun i=>⟨by unfold s;exact mul_nonneg (by norm_num) (bd i).1,?_⟩,?_,?_⟩
 · unfold s;have p: x i≤10*w i:=(bd i).2;nlinarith only[p]
 · unfold s totalW;rw[←mul_sum];change (10:ℝ)⁻¹*totalW x=_;rw[sz,vm];norm_num
 · rw[←eq];unfold s;rw[ErdosPhysicalShrink25.scaleQ];rw[vm]at pay;norm_num at pay ⊢;nlinarith only[pay]
end ClebschPentagonTenActual29
end

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 :=by
 intro w wn norm ci dom small;exact ClebschPentagonTenActual29.nearTenActual w wn norm ci dom small
