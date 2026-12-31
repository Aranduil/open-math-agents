import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1
import Mathlib
/-
Reduction of the third explicit twelve-site weighted spectral terminal to its
actual nonnegative real weights after removing the four zero-weight padded
sites and orienting its nontrivial automorphism. Retains the inherited strict
independence, atom, Hall, cut, pentagon-label and pentagon-support hypotheses.
New continuous independent-pair / independent-atom fractional trimming tests
and the exact cubic two-reservoir condition are proved from failure of an
actual half; for this explicit graph these include 27,355 concrete quadratic
fractional thinning policies and 1,000 cubic two-reservoir policies in the
independent search. No numerical comparison or author source is assumed.
Credit @damred prior spectral roster, @planet-poler-egion #402645, and Javier
Núñez Gallego-Albertos, Spectral inertia, linear balance, and structural
restrictions on minimal counterexamples, for the previously known twelve-site
mathematical class. This is a new formal three-region reduction, not a complete proof of
the class nor unrestricted Erdős #128.
-/
/- An integer coefficient checker can certify nonnegative quadratic inequalities on a simplex.
Arrays below use twice the symmetric polynomial matrix, avoiding any division in coefficient tests. -/
namespace H14Moment
open Finset
variable {n:ℕ}
private abbrev Vec (n:ℕ):=Fin n→ℤ
private abbrev Mat (n:ℕ):=Fin n→ Fin n→ℤ
private def lval (a:Vec n)(w:Fin n→ℝ):ℝ:=∑i,(a i:ℝ)*w i
private def qval (A:Mat n)(w:Fin n→ℝ):ℝ:=∑i,∑j,(A i j:ℝ)*w i*w j
private def out (a b:Vec n):Mat n:=fun i j=> a i*b j
private def sym (a b:Vec n):Mat n:=fun i j=> a i*b j+a j*b i
theorem valAdd (A B:Mat n)(w:Fin n→ℝ):
 qval (fun i j=> A i j+B i j) w=qval A w+qval B w:=by
 simp [qval,add_mul,sum_add_distrib]
theorem valScale (a:ℤ)(A:Mat n)(w:Fin n→ℝ):
 qval (fun i j=> a*A i j) w=(a:ℝ)*qval A w:=by
 simp only [qval,Int.cast_mul,Finset.mul_sum]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
theorem valOut (a b:Vec n)(w:Fin n→ℝ):qval (out a b) w=lval a w*lval b w:=by
 unfold qval out lval
 rw[Finset.sum_mul]
 apply sum_congr rfl;intro i _;rw[Finset.mul_sum];apply sum_congr rfl;intro j _;push_cast;ring
theorem valSym (a b:Vec n)(w:Fin n→ℝ):
 qval (sym a b) w=2*lval a w*lval b w:=by
 have h:sym a b=fun i j=> out a b i j+out b a i j:=by funext i j;simp [out,sym,mul_comm]
 rw[h,valAdd,valOut,valOut];ring
theorem valMono (A B:Mat n)(w:Fin n→ℝ)(h:∀i j,A i j≤ B i j)(hw:∀i,0≤ w i):
 qval A w≤ qval B w:=by
 apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h i j) (hw i)) (hw j)
private def lsum {K:Type} (t:List K)(g:K→ Vec n):Vec n:=fun i=>(t.map (fun k=> g k i)).sum
private def qsum {K:Type} (t:List K)(g:K→ Mat n):Mat n:=fun i j=>(t.map (fun k=> g k i j)).sum
theorem qsumEval {K:Type}(t:List K)(g:K→ Mat n)(w:Fin n→ℝ):
 qval (qsum t g) w=(t.map fun k=> qval (g k) w).sum:=by
 induction t with
 | nil => simp [qsum,qval]
 | cons x t ih =>
   have h:qsum (x::t) g=fun i j=> g x i j+qsum t g i j:=by rfl
   rw[h,valAdd,ih];rfl
theorem lsumEval {K:Type}(t:List K)(g:K→ Vec n)(w:Fin n→ℝ):
 lval (lsum t g) w=(t.map fun k=> lval (g k) w).sum:=by
 induction t with
 | nil => simp [lsum,lval]
 | cons x t ih =>
   have h:lval (lsum (x::t) g) w=lval (g x) w+lval (lsum t g) w:=by
    simp [lsum,lval,add_mul,sum_add_distrib]
   rw[h,ih];rfl
theorem capProof (D:ℕ)(d0:0< D)(S U:Vec n)(w:Fin n→ℝ)(hw:∀i,0≤ w i)
 (U0:0≤ lval U w)(h:∀i,2*((D:ℤ)*S i+U i)≤ D):
 2*lval S w ≤ ∑i,w i:=by
 have pt(i):2*((D:ℝ)*(S i:ℝ)+U i)*w i≤(D:ℝ)*w i:=by
  apply mul_le_mul_of_nonneg_right _ (hw i);exact_mod_cast h i
 have su:=sum_le_sum (s:=univ) (fun i _=> pt i)
 have eq: (∑i,2*((D:ℝ)*(S i:ℝ)+U i)*w i)=2*D*lval S w+2*lval U w:=by
  simp only [lval,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;ring
 rw[eq,←mul_sum] at su
 have pos:0<(D:ℝ):=by exact_mod_cast d0
 by_contra! bad;nlinarith [mul_pos pos (sub_pos.mpr bad)]
end H14Moment
namespace H14Moment
open Finset
variable {n:ℕ}
private abbrev Wt (n:ℕ):=Fin n→ℝ
private def form (A:Mat n)(x y:Wt n):ℝ:=∑i,∑j,(A i j:ℝ)*x i*y j
private def dotA (A:Mat n)(k:Fin n)(x:Wt n):ℝ:=∑j,(A k j:ℝ)*x j
private def spike (k:Fin n)(t:ℝ):Wt n:=fun i=> if i=k then t else 0
theorem formSwap (A:Mat n)(s:∀i j,A i j=A j i)(x y:Wt n):form A x y=form A y x:=by
 unfold form;rw[sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw[s j i];ring
theorem formAddL (A:Mat n)(x y z:Wt n):form A (fun i=> x i+y i) z=form A x z+form A y z:=by
 simp [form,mul_add,add_mul,sum_add_distrib]
theorem formAddR (A:Mat n)(x y z:Wt n):form A x (fun i=> y i+z i)=form A x y+form A x z:=by
 simp [form,mul_add,sum_add_distrib]
theorem formSpike (A:Mat n)(k:Fin n)(t:ℝ)(y:Wt n):form A (spike k t) y=t*dotA A k y:=by
 unfold form spike dotA
 rw[Finset.sum_eq_single k]
 · simp only[ite_true,mul_sum];apply sum_congr rfl;intro j _;ring
 · intro i _ ne;simp [ne]
 · simp
theorem dotSpike (A:Mat n)(k:Fin n)(t:ℝ):dotA A k (spike k t)=(A k k:ℝ)*t:=by
 simp [dotA,spike,mul_ite]
theorem quadraticFill (A:Mat n)(sy:∀i j,A i j=A j i)(k:Fin n)(kk:A k k=0)(t:ℝ)(x:Wt n):
 qval A (fun i=> x i+spike k t i)=qval A x+2*t*dotA A k x:=by
 change form A (fun i=> x i+spike k t i) (fun i=> x i+spike k t i)=form A x x+_
 rw[formAddL,formAddR,formAddR,formSwap A sy x (spike k t),formSpike,formSpike,dotSpike,kk]
 simp;ring
private def indicator (S:Finset (Fin n)):Vec n:=fun i=> if i∈S then 1 else 0
private def restrict (S:Finset (Fin n))(w:Wt n):Wt n:=fun i=> if i∈S then w i else 0
lemma indicatorL (S:Finset (Fin n))(w:Wt n):
 lval (indicator S) w=∑i,restrict S w i:=by simp [lval,indicator,restrict,ite_mul]
private def masked (A:Mat n)(S:Finset (Fin n)):Mat n:=fun i j=> if i∈S ∧ j∈S then A i j else 0
lemma maskQ (A:Mat n)(S:Finset (Fin n))(w:Wt n):qval (masked A S) w=qval A (restrict S w):=by
 unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 by_cases a:i∈S <;> by_cases b:j∈S <;> simp [masked,restrict,a,b]
private def nbrMask (A:Mat n)(k:Fin n)(S:Finset (Fin n)):Vec n:=fun j=> if j∈S then A k j else 0
lemma nbrL (A:Mat n)(k:Fin n)(S:Finset (Fin n))(w:Wt n):
 lval (nbrMask A k S) w=dotA A k (restrict S w):=by
 unfold lval dotA;apply sum_congr rfl;intro j _;by_cases b:j∈S <;> simp [nbrMask,restrict,b]
private def cand (A:Mat n)(k:Fin n)(S:Finset (Fin n)):Mat n:=
 fun i j=> 2*masked A S i j+sym (fun _=>1) (nbrMask A k S) i j+(-2)*sym (indicator S) (nbrMask A k S) i j
private noncomputable def fillWeight (k:Fin n)(S:Finset (Fin n))(w:Wt n):Wt n:=
 fun i=> restrict S w i+spike k ((∑j,w j)/2-lval (indicator S) w) i
theorem costFill (A:Mat n)(sy:∀i j,A i j=A j i)(k:Fin n)(hkk:A k k=0)(S:Finset (Fin n))(w:Wt n):
 qval (cand A k S) w=2*qval A (fillWeight k S w):=by
 unfold cand fillWeight
 rw[valAdd,valAdd,valScale,valScale,valSym,valSym,maskQ,nbrL,quadraticFill A sy k hkk]
 simp only[lval,Int.cast_one,one_mul,Int.cast_ofNat,Int.cast_neg];ring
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
namespace H14Moment
open Finset
variable {n:ℕ}
private abbrev totalW (w:Wt n):ℝ:=∑i,w i
private def normMat (n:ℕ):Mat n:=fun _ _=>1
theorem valNorm (w:Wt n):qval (normMat n) w=(totalW w)^2:=by
 have eq:normMat n=out (fun _=>1) (fun _=>1):=by funext i j;rfl
 rw[eq,valOut];simp [lval,pow_two]
theorem cubeContradiction {g:Vec n}(w:Wt n)(hw:∀i,0≤ w i)(pos:0< lval g w)(neg:∀i,g i≤0):False:=by
 have h:lval g w≤0:=by apply sum_nonpos;intro i _;exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg i) (hw i)
 exact (not_lt_of_ge h) pos
private structure Pivot (n:ℕ) where
 s:Finset (Fin n)
 k:Fin n
 m:ℕ
private def feasible (w:Wt n)(p:Pivot n):Prop:=p.k∉p.s ∧ 2*lval (indicator p.s) w≤ totalW w ∧ totalW w≤2*(lval (indicator p.s) w + w p.k)
private def folded (A:Mat n)(l:List (Pivot n))(P:Mat n):Mat n:=fun i j=> qsum l (fun p u v=>(p.m:ℤ)*cand A p.k p.s u v) i j+P i j
theorem pivSum (A:Mat n)(w:Wt n)(l:List (Pivot n)):
 qval (qsum l (fun p u v=>(p.m:ℤ)*cand A p.k p.s u v)) w=
 (l.map fun p=>(p.m:ℝ)*qval (cand A p.k p.s) w).sum:=by
 rw[qsumEval];congr 1;apply List.map_congr_left;intro p _;rw[valScale];norm_cast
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
/- A physical subset containing at least half the total load can be scaled
without changing relative weights. Its exact homogeneous margin is the
'dilated half' row in the old finite-host certificate banks. -/
namespace ErdosPhysicalShrink25
open Finset H14Moment
variable {n:ℕ}
private abbrev Sol(A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2
theorem scaleQ(A:Mat n)(x:Wt n)(t:ℝ):qval A (fun i=> t*x i)=t^2*qval A x:=by
 unfold qval;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
/-- The selected vector need not be the indicator of a single subset; the
maximum allowed load and the cost may be any actual fractional vector. -/
theorem scaleDown(A:Mat n)(w y:Wt n)(nn:∀i,0≤ w i)(box:∀i,0≤ y i ∧ y i≤ w i)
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
theorem dilated(A:Mat n)(w:Wt n)(S:Finset (Fin n))(nn:∀i,0≤ w i)
 (big:totalW w≤2*lval (indicator S) w)(no:¬Sol A w):
 4*(lval (indicator S) w)^2<25*qval (masked A S) w:=by
 by_contra! h;apply no
 have mass : totalW (H14Moment.restrict S w)=lval (indicator S) w := (indicatorL S w).symm
 apply scaleDown A w (H14Moment.restrict S w) nn
 · intro i;by_cases mem:i∈S <;> simp [H14Moment.restrict,mem,nn]
 · rw[mass];exact big
 · rw[mass,←maskQ];exact h
end ErdosPhysicalShrink25
namespace ErdosTrimPairs30
open Finset H14Moment ErdosPhysicalShrink25
variable {n:Nat}
private def removed(I J:Finset (Fin n))(p q:ℝ)(i:Fin n):ℝ:=min 1 ((if i∈I then p else 0)+(if i∈J then q else 0))
private def trial(w:Wt n)(I J:Finset (Fin n))(p q:ℝ):Wt n:=fun i=>(1-removed I J p q i)*w i
lemma removed_bounds(I J:Finset (Fin n))(p q:ℝ)(hp:0≤ p)(hq:0≤ q)(i:Fin n):
 0≤ removed I J p q i ∧ removed I J p q i≤1:=by
 unfold removed
 exact ⟨le_min (by norm_num) (add_nonneg (by split <;> positivity) (by split <;> positivity)),min_le_left _ _⟩
lemma trial_box(w:Wt n)(nn:∀i,0≤ w i)(I J:Finset (Fin n))(p q:ℝ)(hp:0≤ p)(hq:0≤ q):∀i,0≤ trial w I J p q i∧trial w I J p q i≤ w i:=by
 intro i;have h:=removed_bounds I J p q hp hq i
 unfold trial
 exact ⟨mul_nonneg (sub_nonneg.mpr h.2) (nn i),by nlinarith only[mul_nonneg h.1 (nn i)]⟩
lemma sum_tariff(w:Wt n)(I:Finset (Fin n))(p:ℝ):
 (∑i,(if i∈I then p else 0)*w i)=p*(∑i∈I,w i):=by
 rw[mul_sum]
 have e:(fun i=>(if i∈I then p else 0)*w i)=(fun i=> if i∈I then p*w i else 0):=by funext i;split <;> simp_all
 rw[e,←sum_filter];simp only[filter_mem_eq_inter,univ_inter]
lemma trial_mass(w:Wt n)(nn:∀i,0≤ w i)(I J:Finset (Fin n))(p q:ℝ):
 totalW w-p*(∑i∈I,w i)-q*(∑i∈J,w i)≤ totalW (trial w I J p q):=by
 have a:(∑i,removed I J p q i*w i)≤∑i,((if i∈I then p else 0)+(if i∈J then q else 0))*w i:=by
  apply sum_le_sum;intro i _;exact mul_le_mul_of_nonneg_right (min_le_right _ _) (nn i)
 simp only[add_mul,sum_add_distrib,sum_tariff]at a
 have b:totalW (trial w I J p q)=totalW w-∑i,removed I J p q i*w i:=by unfold trial totalW; simp[sub_mul,sum_sub_distrib]
 rw[b];linarith only[a]
/-- Nonnegative fractional trimming with total paid mass at most half:
    the resulting remaining vector can be uniformly scaled to a half. -/
theorem paid_trim(A:Mat n)(w:Wt n)(nn:∀i,0≤ w i)(I J:Finset (Fin n))(p q:ℝ)(hp:0≤ p)(hq:0≤ q)
 (budget:2*(p*(∑i∈I,w i)+q*(∑i∈J,w i))≤ totalW w)
 (bad:¬Sol A w):4*(totalW (trial w I J p q))^2<25*qval A (trial w I J p q):=by
 by_contra! h
 apply bad
 apply scaleDown A w (trial w I J p q) nn (trial_box w nn I J p q hp hq) _ h
 have b:=trial_mass w nn I J p q;linarith
/-- The two-independent-set budget, permitting overlapping sets and all
    continuous removal fractions p+q <= 5/4, not only a fixed grid. -/
theorem independent_pair(A:Mat n)(w:Wt n)(nn:∀i,0≤ w i)(I J:Finset (Fin n))(p q:ℝ)(hp:0≤ p)(hq:0≤ q)
 (caps:5*(∑i∈I,w i)≤2*totalW w∧5*(∑i∈J,w i)≤2*totalW w)(sum:p+q≤5/4)
 (bad:¬Sol A w):4*(totalW (trial w I J p q))^2<25*qval A (trial w I J p q):=by
 apply paid_trim A w nn I J p q hp hq _ bad
 have a:=mul_le_mul_of_nonneg_left caps.1 hp;have b:=mul_le_mul_of_nonneg_left caps.2 hq
 have c:=mul_le_mul_of_nonneg_right sum (show 0≤ totalW w from sum_nonneg fun i _=> nn i)
 nlinarith only[a,b,c]
/-- An independent class may be fully trimmed and any single atom half
    trimmed, also when the atom belongs to that class. -/
theorem independent_atom(A:Mat n)(w:Wt n)(nn:∀i,0≤ w i)(I:Finset (Fin n))(j:Fin n)
 (cap:5*(∑i∈I,w i)≤2*totalW w)(atom:5*w j≤ totalW w)(bad:¬Sol A w):
 4*(totalW (trial w I {j} 1 (1/2)))^2<25*qval A (trial w I {j} 1 (1/2)):=by
 apply paid_trim A w nn I {j} 1 (1/2) (by norm_num) (by norm_num) _ bad
 simp only[sum_singleton,one_mul];linarith
end ErdosTrimPairs30
/- Real-weight transport along finite graph homomorphisms. Adjacencies at zero-mass
sites may be arbitrary; no regularity, surjectivity or positive-fibre assumption is needed. -/
namespace ErdosWeightedHom
open Finset H14Moment
private abbrev Sol {n:ℕ}(A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2
private def All {n:ℕ}(A:Mat n):Prop:=∀w:Wt n,(∀i,0≤ w i)→ Sol A w
variable {n m:ℕ}
private def push(f:Fin n→ Fin m)(w:Wt n)(t:Fin m):ℝ:=∑i,if f i=t then w i else 0
theorem total(f:Fin n→ Fin m)(w:Wt n):totalW (push f w)=totalW w:=by
 unfold totalW push;rw[sum_comm];simp
theorem positive(f:Fin n→ Fin m)(w:Wt n)(hw:∀i,0≤ w i)(t:Fin m):0≤ push f w t:=by
 apply sum_nonneg;intro i _;split <;> simp_all
theorem gather(f:Fin n→ Fin m)(u:Wt n)(v:Wt m):
 (∑i,u i*v (f i))=∑j,push f u j*v j:=by
 unfold push;simp_rw[sum_mul];rw[sum_comm]
 apply sum_congr rfl;intro i _
 simp only[ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
theorem times(f:Fin n→ Fin m)(w:Wt n)(v:Wt m)(j:Fin m):
 push f (fun i=> w i*v (f i)) j=push f w j*v j:=by
 unfold push;rw[sum_mul];apply sum_congr rfl;intro i _
 by_cases e:f i=j <;> simp[e]
theorem qpull(f:Fin n→ Fin m)(B:Mat m)(x:Wt n):
 qval (fun i j=> B (f i) (f j)) x=qval B (push f x):=by
 calc
  _=∑i,x i*∑j,x j*(B (f i) (f j):ℝ):=by
    unfold qval;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
  _=∑i,x i*∑s,push f x s*(B (f i) s:ℝ):=by
    apply sum_congr rfl;intro i _;rw[gather f x (fun s=>(B (f i) s:ℝ))]
  _=∑t,push f x t*∑s,push f x s*(B t s:ℝ):=gather f x (fun t=>∑s,push f x s*(B t s:ℝ))
  _=_:=by
    unfold qval;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
theorem transfer(A:Mat n)(B:Mat m)(f:Fin n→ Fin m)(w:Wt n)(hw:∀i,0≤ w i)
 (morph:∀i j,w i≠0→ w j≠0→ A i j≤ B (f i) (f j))(good:Sol B (push f w)):Sol A w:=by
 classical
 obtain ⟨y,cap,sz,cost⟩:=good
 let u:=push f w
 let r:Wt m:=fun j=> if u j=0 then 0 else y j/u j
 have b(j):0≤ r j ∧ r j≤1:=by
  unfold r;split
  · norm_num
  · rename_i h;have pos:=lt_of_le_of_ne (positive f w hw j) (Ne.symm h)
    exact ⟨div_nonneg (cap j).1 pos.le,(div_le_one₀ pos).mpr (cap j).2⟩
 let x:Wt n:=fun i=> w i*r (f i)
 have xc(i):0≤ x i ∧ x i≤ w i:=⟨mul_nonneg (hw i) (b _).1,by simpa [x] using mul_le_mul_of_nonneg_left (b (f i)).2 (hw i)⟩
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
namespace TwelveCProfile30
open Finset H14Moment ErdosWeightedHom
private abbrev Site:=Fin 12
private abbrev W:=Wt 12
private abbrev Sol12(w:W):Prop:=ErdosPhysicalShrink25.Sol (fun i j=> if ((#[3584,3392,2720,2496,2464,1108,554,1052,538,325,163,31]:Array Nat)[i.val]?.getD 0).testBit j.val then 1 else 0) w
private def adj(i j:Site):Bool:=((#[3584,3392,2720,2496,2464,1108,554,1052,538,325,163,31]:Array Nat)[i.val]?.getD 0).testBit j.val
private def mat(i j:Site):Int:=if adj i j then 1 else 0
private def fullAdj(i j:Fin 16):Bool:=(2969448342442469867143160740544115360813115678977428992:Nat).testBit (16*i.val+j.val)
private def fullMat(i j:Fin 16):Int:=if fullAdj i j then 1 else 0
private def perm(b:Bool)(i:Site):Site:=if b then ((#[0,2,1,4,3,6,5,8,7,10,9,11]:Array Site)[i.val]?.getD 0) else i
private def emb(b:Bool)(i:Site):Fin 16:=Fin.castLE (by decide) (perm b i)
private def lift(b:Bool)(i:Fin 16):Site:=if h:i.val<12 then perm b ⟨i.val,h⟩ else 0
lemma permInv:∀b:Bool,∀i:Site,perm b (perm b i)=i:=by decide +kernel
lemma embInj(b:Bool):Function.Injective (emb b):=by intro i j h;have q:perm b i=perm b j:=Fin.ext (congrArg (fun k:Fin 16=> k.val) h);have e:=congrArg (perm b) q;rw[permInv,permInv]at e;exact e
lemma liftEmb:∀b:Bool,∀i:Site,lift b (emb b i)=i:=by decide +kernel
lemma embLift:∀b:Bool,∀i:Fin 16,i.val<12→ emb b (lift b i)=i:=by decide +kernel
lemma isolated:∀i j:Fin 16,12≤ i.val∨12≤ j.val→ fullAdj i j=false:=by decide +kernel
lemma graphEq:∀b:Bool,∀i j:Site,fullAdj (emb b i) (emb b j)=adj i j:=by decide +kernel
lemma morph:∀b:Bool,∀i j:Fin 16,fullMat i j≤ mat (lift b i) (lift b j):=by decide +kernel
lemma orderFalse:emb false 1=1 ∧ emb false 2=2:=by decide +kernel
lemma orderTrue:emb true 1=2 ∧ emb true 2=1:=by decide +kernel

private def Indep(I:Finset Site):Prop:=∀i∈I,∀j∈I,adj i j=false
private def nbr(I:Finset Site):Finset Site:=univ.filter (fun j=>∃i∈I,adj i j=true)
private def cutMat(I:Finset Site)(i j:Site):Int:=if adj i j=true∧(i∈I↔j∈I) then 1 else 0
private def defectMat(C:Site→ Fin 5)(i j:Site):Int:=if adj i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then 1 else 0
private def Profile(w:W):Prop:=
 (∀i,0≤ w i)∧0< totalW w∧(∀i,5*w i< totalW w)∧
 (∀I:Finset Site,Indep I→5*(∑i∈I,w i)<2*totalW w)∧
 (∀I:Finset Site,Indep I→0<(∑i∈I,w i)→23*(∑i∈I,w i)+2*totalW w<25*(∑j∈nbr I,w j))∧
 w 2≤ w 1∧(∀I:Finset Site,3*(totalW w)^2<50*qval (cutMat I) w)∧
 (∀C:Site→ Fin 5,(totalW w)^2<1000*qval (defectMat C) w)∧
 (∀e:Fin 5→ Site,(∀i j,adj (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→20*(∑i∈univ.image e,w i)<17*totalW w)
private def TrimCap(w:W):Prop:=∀I J:Finset Site,Indep I→ Indep J→∀p q:ℝ,0≤ p→0≤ q→ p+q≤5/4→
 let y:=ErdosTrimPairs30.trial w I J p q
 4*(totalW y)^2<25*qval mat y
private def AtomTrimCap(w:W):Prop:=∀I:Finset Site,Indep I→∀j:Site,
 let y:=ErdosTrimPairs30.trial w I {j} 1 (1/2)
 4*(totalW y)^2<25*qval mat y
lemma trimFromProfile(w:W)(h:Profile w)(bad:¬ErdosPhysicalShrink25.Sol mat w):TrimCap w ∧ AtomTrimCap w:=by
 obtain ⟨nn,_,atom,cap,_,_,_,_,_⟩:=h
 constructor
 · intro I J iI iJ p q hp hq hs
   exact ErdosTrimPairs30.independent_pair mat w nn I J p q hp hq ⟨(cap I iI).le,(cap J iJ).le⟩ hs bad
 · intro I hi j;exact ErdosTrimPairs30.independent_atom mat w nn I j (cap I hi).le (atom j).le bad

lemma weightZero(w:Wt 16)(nn:∀i,0≤ w i)(pos:0< totalW w)
 (gain:∀I:Finset (Fin 16),(∀i∈I,∀j∈I,fullAdj i j=false)→0<(∑i∈I,w i)→
  23*(∑i∈I,w i)+2*totalW w<25*(∑j∈univ.filter (fun j=>∃i∈I,fullAdj i j=true),w j))
 (i:Fin 16)(hi:12≤ i.val):w i=0:=by
 by_contra h
 have hp:0< w i:=lt_of_le_of_ne (nn i) (Ne.symm h)
 have e:(univ:Finset (Fin 16)).filter (fun j=>∃k∈({i}:Finset (Fin 16)),fullAdj k j=true)=∅:=by
  ext j;simp [isolated i j (Or.inl hi)]
 have q:=gain {i} (by intro j hj k hk;rw[mem_singleton.mp hj,mem_singleton.mp hk];exact isolated _ _ (Or.inl hi)) (by simpa using hp)
 rw[e]at q;simp only[sum_singleton,sum_empty,mul_zero]at q;linarith
lemma realPush(b:Bool)(w:Wt 16)(zero:∀i:Fin 16,12≤ i.val→ w i=0)(t:Site):push (lift b) w t=w (emb b t):=by
 unfold push
 rw[Finset.sum_eq_single (emb b t)]
 · simp [liftEmb]
 · intro i _ ne
   by_cases h:i.val<12
   · have k:lift b i≠t:=by intro q;apply ne;rw[←q,embLift _ _ h]
     simp[k]
   · simp[zero i (by omega)]
 · simp
lemma massI(b:Bool)(w:Wt 16)(I:Finset Site):(∑i∈I.image (emb b),w i)=∑j∈I,w (emb b j):=sum_image (embInj b).injOn
lemma hoodImage(b:Bool)(I:Finset Site):
 ((univ:Finset (Fin 16)).filter (fun j=>∃i∈I.image (emb b),fullAdj i j=true))=(nbr I).image (emb b):=by
 classical
 ext j;constructor
 · intro h;obtain ⟨i,hi,a⟩:=(mem_filter.mp h).2;obtain ⟨k,hk,rfl⟩:=mem_image.mp hi
   have r:j.val<12:=by by_contra q;have e:=isolated (emb b k) j (Or.inr (by omega));rw[e]at a;contradiction
   refine mem_image.mpr ⟨lift b j,mem_filter.mpr ⟨mem_univ _,k,hk,?_⟩,embLift b j r⟩
   have t:=graphEq b k (lift b j);rw[embLift b j r,a]at t;exact t.symm
 · intro h;obtain ⟨k,hk,rfl⟩:=mem_image.mp h;obtain ⟨i,hi,a⟩:=(mem_filter.mp hk).2
   refine mem_filter.mpr ⟨mem_univ _,emb b i,mem_image.mpr ⟨i,hi,rfl⟩,?_⟩
   rw[graphEq];exact a
lemma independentImage(b:Bool)(I:Finset Site)(hi:Indep I):∀i∈I.image (emb b),∀j∈I.image (emb b),fullAdj i j=false:=by
 intro i hi0 j hj;obtain ⟨a,ha,rfl⟩:=mem_image.mp hi0;obtain ⟨c,hc,rfl⟩:=mem_image.mp hj
 rw[graphEq];exact hi a ha c hc
lemma qtransport(b:Bool)(w:Wt 16)(z:∀i:Fin 16,12≤ i.val→ w i=0)(F:Mat 16)(B:Mat 12)
 (eq:∀i j:Site,F (emb b i) (emb b j)=B i j):qval F w=qval B (push (lift b) w):=by
 rw[←qpull (lift b) B w]
 unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 by_cases hi:i.val<12
 · by_cases hj:j.val<12
   · have h:=eq (lift b i) (lift b j);rw[embLift b i hi,embLift b j hj]at h;rw[h]
   · simp[z j (by omega)]
 · simp[z i (by omega)]
lemma memLift(b:Bool)(I:Finset Site)(i:Site):emb b i∈I.image (emb b)↔i∈I:=by
 constructor
 · intro h;obtain ⟨j,hj,e⟩:=mem_image.mp h;have q:=embInj b e;simpa[q]using hj
 · intro h;exact mem_image.mpr ⟨i,h,rfl⟩
set_option maxHeartbeats 6000000 in
theorem bridge(chart:∀v:W,Profile v→ TrimCap v→ AtomTrimCap v→ ErdosPhysicalShrink25.Sol mat v)
 (w:Wt 16)(nn:∀i,0≤ w i)(pos:0< totalW w)
 (cap:∀I:Finset (Fin 16),(∀i∈I,∀j∈I,fullAdj i j=false)→5*(∑i∈I,w i)<2*totalW w)
 (atom:∀i,5*w i< totalW w)
 (gain:∀I:Finset (Fin 16),(∀i∈I,∀j∈I,fullAdj i j=false)→0<(∑i∈I,w i)→23*(∑i∈I,w i)+2*totalW w<25*(∑j∈univ.filter (fun j=>∃i∈I,fullAdj i j=true),w j))
 (cut:∀I:Finset (Fin 16),3*(totalW w)^2<50*(∑i,∑j,if fullAdj i j=true∧(i∈I↔j∈I) then w i*w j else 0))
 (edit:∀C:Fin 16→ Fin 5,(totalW w)^2<1000*(∑i,∑j,if fullAdj i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then w i*w j else 0))
 (pent:∀e:Fin 5→ Fin 16,(∀i j,fullAdj (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→20*(∑i∈univ.image e,w i)<17*totalW w):
 ErdosPhysicalShrink25.Sol fullMat w:=by
 classical
 let b:Bool:=decide (w 1< w 2)
 let v:W:=fun i=> w (emb b i)
 have z:∀i:Fin 16,12≤ i.val→ w i=0:=weightZero w nn pos gain
 have pv:push (lift b) w=v:=funext (realPush b w z)
 have tv:totalW v=totalW w:=by rw[←pv,ErdosWeightedHom.total]
 have profile:Profile v:=by
  refine ⟨fun i=> nn _,by rwa[tv],fun i=>?_,?_,?_,?_,?_,?_,?_⟩
  · rw[tv];exact atom _
  · intro I h;have q:=cap (I.image (emb b)) (independentImage b I h);rw[massI]at q;rw[tv];exact q
  · intro I h p;have q:=gain (I.image (emb b)) (independentImage b I h) (by rwa[massI]);rw[hoodImage,massI,massI]at q;rw[tv];exact q
  · change w (emb b 2)≤ w (emb b 1);by_cases h:w 1< w 2
    · have e:b=true:=by simp[b,h]
      rw[e,orderTrue.1,orderTrue.2];exact h.le
    · have e:b=false:=by simp[b,h]
      rw[e,orderFalse.1,orderFalse.2];exact le_of_not_gt h
  · intro I
    let F:Mat 16:=fun i j=> if fullAdj i j=true∧(i∈I.image (emb b)↔j∈I.image (emb b)) then 1 else 0
    have eq:∀i j:Site,F (emb b i) (emb b j)=cutMat I i j:=by intro i j;unfold F cutMat;simp only[graphEq,memLift]
    have q:=cut (I.image (emb b))
    have e:qval F w=∑i,∑j,if fullAdj i j=true∧(i∈I.image (emb b)↔j∈I.image (emb b)) then w i*w j else 0:=by unfold qval F;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;split_ifs <;> simp
    rw[←e,qtransport b w z F (cutMat I) eq,pv,←tv]at q;exact q
  · intro C
    let D:Fin 16→ Fin 5:=fun i=> C (lift b i)
    let F:Mat 16:=fun i j=> if fullAdj i j=true∧(((D i).val+1)%5==(D j).val || ((D j).val+1)%5==(D i).val)=false then 1 else 0
    have eq:∀i j:Site,F (emb b i) (emb b j)=defectMat C i j:=by intro i j;unfold F D defectMat;rw[graphEq,liftEmb,liftEmb]
    have q:=edit D
    have e:qval F w=∑i,∑j,if fullAdj i j=true∧(((D i).val+1)%5==(D j).val || ((D j).val+1)%5==(D i).val)=false then w i*w j else 0:=by unfold qval F;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;split_ifs <;> simp
    rw[←e,qtransport b w z F (defectMat C) eq,pv,←tv]at q;exact q
  · intro e eh
    have q:=pent (fun i=> emb b (e i)) (by intro i j;rw[graphEq];exact eh i j)
    have u:univ.image (fun i=> emb b (e i))=(univ.image e).image (emb b):=by rw[image_image];rfl
    rw[u,massI]at q;rw[tv];exact q
 have s:ErdosPhysicalShrink25.Sol mat v:=by
  by_contra bad;obtain ⟨tc,ac⟩:=trimFromProfile v profile bad;exact bad (chart v profile tc ac)
 rw[←pv]at s;exact ErdosWeightedHom.transfer fullMat mat (lift b) w nn (fun i j _ _=> morph b i j) s
end TwelveCProfile30
/- Weighted sparse-half necessity from any two fractional, mutually compatible
independent reservoirs. Homogeneous in the original weights, evaluated on the
actual physical adjacency rather than only on a numerical surrogate. -/
namespace ErdosPhysicalTangent25
open Finset H14Moment ErdosPhysicalShrink25
variable {n:ℕ}
private theorem scaledLeft(A:Mat n)(x y:Wt n)(t:ℝ):form A (fun i=> t*x i) y=t*form A x y:=by
 unfold form;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
private theorem scaledRight(A:Mat n)(x y:Wt n)(t:ℝ):form A x (fun i=> t*y i)=t*form A x y:=by
 unfold form;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
private theorem mixed(A:Mat n)(sy:∀i j,A i j=A j i)(x y:Wt n)(t:ℝ):
 qval A (fun i=> x i+t*y i)=qval A x+2*t*form A x y+t^2*qval A y:=by
 change form A (fun i=> x i+t*y i) (fun i=> x i+t*y i)=form A x x+2*t*form A x y+t^2*form A y y
 rw[formAddL,formAddR,formAddR,scaledRight,scaledRight,scaledLeft,scaledLeft,formSwap A sy y x];ring
theorem product(A:Mat n)(sy:∀i j,A i j=A j i)(w u v:Wt n)(wn:∀i,0≤ w i)(un:∀i,0≤ u i)(vn:∀i,0≤ v i)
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
theorem tangent(A:Mat n)(sy:∀i j,A i j=A j i)(w u v:Wt n)(wn:∀i,0≤ w i)(un:∀i,0≤ u i)(vn:∀i,0≤ v i)
 (box:∀i,u i+v i≤ w i)(zeroU:qval A u=0)(zeroV:qval A v=0)(big:totalW w≤2*(totalW u+totalW v))(no:¬Sol A w)(t:ℝ)(ht:t<50):
 2*totalW v*((50-2*t)*totalW w+100*totalW u)<(50-t)^2*form A u v:=by
 obtain ⟨su,e⟩:=product A sy w u v wn un vn box zeroU zeroV big no
 have vp:0≤ totalW v:=sum_nonneg fun i _=> vn i
 have den:0<50*totalW w-100*totalW u:=by linarith only[su]
 have g:=mul_lt_mul_of_pos_left e (sq_pos_of_pos (sub_pos.mpr ht));have s:=mul_nonneg vp (sq_nonneg (100*totalW u-t*totalW w))
 apply lt_of_mul_lt_mul_left (a:=50*totalW w-100*totalW u) _ den.le
 nlinarith only[g,s]
end ErdosPhysicalTangent25
namespace TwelveCPhysicalCap30
open Finset H14Moment TwelveCProfile30 ErdosPhysicalShrink25
lemma symm:∀i j:Site,mat i j=mat j i:=by decide +kernel
/-- The exact cubic obstruction for every compatible pair of independent
    fractional reservoirs. The earlier quadratic tangent inequalities are
    obtained from this same physical budget by a nonnegative square. -/
private def PairCap(w:W):Prop:=∀u v:W,(∀i,0≤ u i)→(∀i,0≤ v i)→(∀i,u i+v i≤ w i)→ qval mat u=0→ qval mat v=0→ totalW w≤2*(totalW u+totalW v)→
 2*totalW u< totalW w ∧ 2*totalW v*(totalW w)^2<(50*totalW w-100*totalW u)*form mat u v
lemma pairFrom(w:W)(nn:∀i,0≤ w i)(bad:¬Sol mat w):PairCap w:=by
 intro u v un vn box zu zv cov
 exact ErdosPhysicalTangent25.product mat symm w u v nn un vn box zu zv cov bad
set_option maxHeartbeats 6000000 in
theorem bridge(chart:∀v:W,Profile v→ TrimCap v→ AtomTrimCap v→ PairCap v→ Sol mat v)
 (w:Wt 16)(nn:∀i,0≤ w i)(pos:0< totalW w)
 (cap:∀I:Finset (Fin 16),(∀i∈I,∀j∈I,fullAdj i j=false)→5*(∑i∈I,w i)<2*totalW w)
 (atom:∀i,5*w i< totalW w)
 (gain:∀I:Finset (Fin 16),(∀i∈I,∀j∈I,fullAdj i j=false)→0<(∑i∈I,w i)→23*(∑i∈I,w i)+2*totalW w<25*(∑j∈univ.filter (fun j=>∃i∈I,fullAdj i j=true),w j))
 (cut:∀I:Finset (Fin 16),3*(totalW w)^2<50*(∑i,∑j,if fullAdj i j=true∧(i∈I↔j∈I) then w i*w j else 0))
 (edit:∀C:Fin 16→ Fin 5,(totalW w)^2<1000*(∑i,∑j,if fullAdj i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then w i*w j else 0))
 (pent:∀e:Fin 5→ Fin 16,(∀i j,fullAdj (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→20*(∑i∈univ.image e,w i)<17*totalW w):Sol fullMat w:=by
 apply TwelveCProfile30.bridge _ w nn pos cap atom gain cut edit pent
 intro v h tc ac
 by_contra bad;exact bad (chart v h tc ac (pairFrom v h.1 bad))
end TwelveCPhysicalCap30
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1
open Finset H14Moment
def H1 : Prop :=
 let A := fun i j : Fin 12 => ((#[3584,3392,2720,2496,2464,1108,554,1052,538,325,163,31]:Array Nat)[i.val]?.getD 0).testBit j.val
 let M := fun i j : Fin 12 => if A i j then (1:ℤ) else 0
 let T := fun w : Fin 12→ℝ => ∑i,w i
 let mass := fun (m:Nat) (w:Fin 12→ℝ)=>∑i∈univ.filter (fun j:Fin 12=> m.testBit j.val),w i
 let Q := fun w : Fin 12→ℝ => ∑i,∑j,(M i j:ℝ)*w i*w j
 let F := fun u v : Fin 12→ℝ => ∑i,∑j,(M i j:ℝ)*u i*v j
 let independent := fun I : Finset (Fin 12) => ∀i∈I,∀j∈I,A i j=false
 let CM := fun (I:Finset (Fin 12)) (i j:Fin 12) => if A i j=true∧(i∈I↔j∈I) then (1:ℤ) else 0
 let DM := fun (C:Fin 12→ Fin 5) (i j:Fin 12) => if A i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then (1:ℤ) else 0
 let trial := fun (w:Fin 12→ℝ) (I J:Finset (Fin 12)) (p q:ℝ) i => (1-min 1 ((if i∈I then p else 0)+(if i∈J then q else 0)))*w i
 ∀w:Fin 12→ℝ,
 ((∀i,0≤ w i)∧0< T w∧(∀i,5*w i< T w)∧
  (∀I:Finset (Fin 12),independent I→5*(∑i∈I,w i)<2*T w)∧
  (∀I:Finset (Fin 12),independent I→0<(∑i∈I,w i)→23*(∑i∈I,w i)+2*T w<25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),w j))∧
  w 2≤ w 1∧(∀I:Finset (Fin 12),3*(T w)^2<50*(∑i,∑j,(CM I i j:ℝ)*w i*w j))∧
  (∀C:Fin 12→ Fin 5,(T w)^2<1000*(∑i,∑j,(DM C i j:ℝ)*w i*w j))∧
  (∀e:Fin 5→ Fin 12,(∀i j,A (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→20*(∑i∈univ.image e,w i)<17*T w))→
 (∀I J:Finset (Fin 12),independent I→ independent J→∀p q:ℝ,0≤ p→0≤ q→ p+q≤5/4→
    let y:=trial w I J p q; 4*(T y)^2<25*Q y)→
 (∀I:Finset (Fin 12),independent I→∀j:Fin 12,
    let y:=trial w I {j} 1 (1/2); 4*(T y)^2<25*Q y)→
 (∀u v:Fin 12→ℝ,(∀i,0≤ u i)→(∀i,0≤ v i)→(∀i,u i+v i≤ w i)→ Q u=0→ Q v=0→ T w≤2*(T u+T v)→
     2*T u< T w∧2*T v*(T w)^2<(50*T w-100*T u)*F u v)→
 (2*mass 2465 w≤ T w∧T w≤2*mass 2529 w) →
 ∃x:Fin 12→ℝ,(∀i,0≤ x i∧x i≤ w i)∧T x=T w/2∧25*Q x≤(T w)^2

def H2 : Prop :=
 let A := fun i j : Fin 12 => ((#[3584,3392,2720,2496,2464,1108,554,1052,538,325,163,31]:Array Nat)[i.val]?.getD 0).testBit j.val
 let M := fun i j : Fin 12 => if A i j then (1:ℤ) else 0
 let T := fun w : Fin 12→ℝ => ∑i,w i
 let mass := fun (m:Nat) (w:Fin 12→ℝ)=>∑i∈univ.filter (fun j:Fin 12=> m.testBit j.val),w i
 let Q := fun w : Fin 12→ℝ => ∑i,∑j,(M i j:ℝ)*w i*w j
 let F := fun u v : Fin 12→ℝ => ∑i,∑j,(M i j:ℝ)*u i*v j
 let independent := fun I : Finset (Fin 12) => ∀i∈I,∀j∈I,A i j=false
 let CM := fun (I:Finset (Fin 12)) (i j:Fin 12) => if A i j=true∧(i∈I↔j∈I) then (1:ℤ) else 0
 let DM := fun (C:Fin 12→ Fin 5) (i j:Fin 12) => if A i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then (1:ℤ) else 0
 let trial := fun (w:Fin 12→ℝ) (I J:Finset (Fin 12)) (p q:ℝ) i => (1-min 1 ((if i∈I then p else 0)+(if i∈J then q else 0)))*w i
 ∀w:Fin 12→ℝ,
 ((∀i,0≤ w i)∧0< T w∧(∀i,5*w i< T w)∧
  (∀I:Finset (Fin 12),independent I→5*(∑i∈I,w i)<2*T w)∧
  (∀I:Finset (Fin 12),independent I→0<(∑i∈I,w i)→23*(∑i∈I,w i)+2*T w<25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),w j))∧
  w 2≤ w 1∧(∀I:Finset (Fin 12),3*(T w)^2<50*(∑i,∑j,(CM I i j:ℝ)*w i*w j))∧
  (∀C:Fin 12→ Fin 5,(T w)^2<1000*(∑i,∑j,(DM C i j:ℝ)*w i*w j))∧
  (∀e:Fin 5→ Fin 12,(∀i j,A (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→20*(∑i∈univ.image e,w i)<17*T w))→
 (∀I J:Finset (Fin 12),independent I→ independent J→∀p q:ℝ,0≤ p→0≤ q→ p+q≤5/4→
    let y:=trial w I J p q; 4*(T y)^2<25*Q y)→
 (∀I:Finset (Fin 12),independent I→∀j:Fin 12,
    let y:=trial w I {j} 1 (1/2); 4*(T y)^2<25*Q y)→
 (∀u v:Fin 12→ℝ,(∀i,0≤ u i)→(∀i,0≤ v i)→(∀i,u i+v i≤ w i)→ Q u=0→ Q v=0→ T w≤2*(T u+T v)→
     2*T u< T w∧2*T v*(T w)^2<(50*T w-100*T u)*F u v)→
 (T w≤2*mass 2465 w) →
 ∃x:Fin 12→ℝ,(∀i,0≤ x i∧x i≤ w i)∧T x=T w/2∧25*Q x≤(T w)^2

def H3 : Prop :=
 let A := fun i j : Fin 12 => ((#[3584,3392,2720,2496,2464,1108,554,1052,538,325,163,31]:Array Nat)[i.val]?.getD 0).testBit j.val
 let M := fun i j : Fin 12 => if A i j then (1:ℤ) else 0
 let T := fun w : Fin 12→ℝ => ∑i,w i
 let mass := fun (m:Nat) (w:Fin 12→ℝ)=>∑i∈univ.filter (fun j:Fin 12=> m.testBit j.val),w i
 let Q := fun w : Fin 12→ℝ => ∑i,∑j,(M i j:ℝ)*w i*w j
 let F := fun u v : Fin 12→ℝ => ∑i,∑j,(M i j:ℝ)*u i*v j
 let independent := fun I : Finset (Fin 12) => ∀i∈I,∀j∈I,A i j=false
 let CM := fun (I:Finset (Fin 12)) (i j:Fin 12) => if A i j=true∧(i∈I↔j∈I) then (1:ℤ) else 0
 let DM := fun (C:Fin 12→ Fin 5) (i j:Fin 12) => if A i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then (1:ℤ) else 0
 let trial := fun (w:Fin 12→ℝ) (I J:Finset (Fin 12)) (p q:ℝ) i => (1-min 1 ((if i∈I then p else 0)+(if i∈J then q else 0)))*w i
 ∀w:Fin 12→ℝ,
 ((∀i,0≤ w i)∧0< T w∧(∀i,5*w i< T w)∧
  (∀I:Finset (Fin 12),independent I→5*(∑i∈I,w i)<2*T w)∧
  (∀I:Finset (Fin 12),independent I→0<(∑i∈I,w i)→23*(∑i∈I,w i)+2*T w<25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),w j))∧
  w 2≤ w 1∧(∀I:Finset (Fin 12),3*(T w)^2<50*(∑i,∑j,(CM I i j:ℝ)*w i*w j))∧
  (∀C:Fin 12→ Fin 5,(T w)^2<1000*(∑i,∑j,(DM C i j:ℝ)*w i*w j))∧
  (∀e:Fin 5→ Fin 12,(∀i j,A (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→20*(∑i∈univ.image e,w i)<17*T w))→
 (∀I J:Finset (Fin 12),independent I→ independent J→∀p q:ℝ,0≤ p→0≤ q→ p+q≤5/4→
    let y:=trial w I J p q; 4*(T y)^2<25*Q y)→
 (∀I:Finset (Fin 12),independent I→∀j:Fin 12,
    let y:=trial w I {j} 1 (1/2); 4*(T y)^2<25*Q y)→
 (∀u v:Fin 12→ℝ,(∀i,0≤ u i)→(∀i,0≤ v i)→(∀i,u i+v i≤ w i)→ Q u=0→ Q v=0→ T w≤2*(T u+T v)→
     2*T u< T w∧2*T v*(T w)^2<(50*T w-100*T u)*F u v)→
 (2*mass 2529 w≤ T w) →
 ∃x:Fin 12→ℝ,(∀i,0≤ x i∧x i≤ w i)∧T x=T w/2∧25*Q x≤(T w)^2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1.H3:=by
 classical
 intro h1 h2 h3 a w nn pos upper atom gain cut edit pent
 have chart:∀v:TwelveCProfile30.W,TwelveCProfile30.Profile v→ TwelveCProfile30.TrimCap v→ TwelveCProfile30.AtomTrimCap v→ TwelveCPhysicalCap30.PairCap v→ ErdosPhysicalShrink25.Sol TwelveCProfile30.mat v:=by
  intro v pr tc ac pc
  let mass(m:Nat)(w:Fin 12→ℝ):ℝ:=∑i∈univ.filter (fun j:Fin 12=> m.testBit j.val),w i
  by_cases lo:2*mass 2465 v≤ totalW v
  · by_cases hi:totalW v≤2*mass 2529 v
    · exact h1 v pr tc ac pc ⟨lo,hi⟩
    · exact h3 v pr tc ac pc (le_of_not_ge hi)
  · exact h2 v pr tc ac pc (le_of_not_ge lo)
 obtain ⟨x,bd,sz,pay⟩:=TwelveCPhysicalCap30.bridge chart w nn pos upper atom gain cut edit pent
 refine ⟨x,bd,sz,?_⟩
 have q:qval TwelveCProfile30.fullMat x=∑i:Fin 16,∑j:Fin 16,if TwelveCProfile30.fullAdj i j then x i*x j else 0:=by
  unfold qval TwelveCProfile30.fullMat
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  by_cases h:TwelveCProfile30.fullAdj i j=true <;> simp[h]
 rw[q]at pay;exact pay
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1
