import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib
/-!
Complete real-weight transfer of the exact on-main arbitrary-deletion
pentagon theorem, R6.H1 (blob 0fe9ccc4988275a70c9e6e1e8e770495e39a5936),
with its R6 helper declarations (blob 962e4575ef8965cbad4a316155c4e0c2da634c25)
inlined because sibling imports are forbidden. Credits to @damred and
the R6.H1 proof authors, @ashnewmanjones and @bigdegenenergy as in the
original source, Norin–Yepremyan and Reznikov prior pentagon context.
The weighted finite-clone transfer keeps the strict outside budget under
rational approximation; no regularity, equal fibres or positive support
is needed. Not the entire ten-site Reznikov local region and not
unrestricted Clebsch or #128. @planet-poler-egion #402645 host parent.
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

/- Module ConditionalCoreWeighted29 -/
section
namespace ConditionalCoreWeighted29
open Finset SimpleGraph H14Moment ErdosWeightedHom ErdosWeightedDensity ErdosOutcomeTransfer ErdosWeightedBlowups Filter Set
open scoped Topology
variable {n:ℕ}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem integer (S:SimpleGraph (Fin n))[DecidableRel S.Adj](a:Fin n→ℕ)
 (finite:Exact (cloneGraph S (fun i=>2*a i))):Sol (Atom S) (fun i=>(a i:ℝ)):=by
 classical
 let b:Fin n→ℕ:=fun i=>2*a i
 let G:=cloneGraph S b
 obtain ⟨T,sz,cost⟩:=finite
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

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def good (O:Finset (Fin n))(a:Fin n→ℕ):Prop:=40*(∑i∈O,a i)≤∑i,a i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (O:Finset (Fin n))(a:Fin n→ℕ):Decidable (good O a):=by unfold good;infer_instance

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem weighted (S:SimpleGraph (Fin n))[DecidableRel S.Adj](O:Finset (Fin n))
 (finite:∀a:Fin n→ℕ,good O a→ Exact (cloneGraph S (fun i=>2*a i)))
 (w:Wt n)(wn:∀i,0≤ w i)(small:40*(∑i∈O,w i)< totalW w):Sol (Atom S) w:=by
 classical
 let b (k:ℕ)(i:Fin n):ℕ:=⌊w i*(k:ℝ)⌋₊
 let u (k:ℕ):Wt n:=fun i=>(b k i:ℝ)/(k:ℝ)
 have h:Tendsto u atTop (𝓝 w):=by
  apply tendsto_pi_nhds.mpr;intro i
  exact (tendsto_nat_floor_mul_div_atTop (wn i)).comp tendsto_natCast_atTop_atTop
 have ub (k:ℕ)(i:Fin n):u k i≤ w i:=by
  by_cases hk:k=0
  · simp [hk,u,wn]
  · have kp:0<(k:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hk
    exact (div_le_iff₀ kp).mpr (Nat.floor_le (mul_nonneg (wn i) kp.le))
 have os:Tendsto (fun k=>∑i∈O,u k i) atTop (𝓝 (∑i∈O,w i)):=tendsto_finsetSum _ (fun i _=> tendsto_pi_nhds.mp h i)
 have diff:Tendsto (fun k=> totalW (u k)-40*(∑i∈O,u k i)) atTop (𝓝 (totalW w-40*(∑i∈O,w i))):=(totalTend h).sub (tendsto_const_nhds.mul os)
 have pos:∀ᶠ k in atTop,0< totalW (u k)-40*(∑i∈O,u k i):=(tendsto_order.1 diff).1 0 (sub_pos.mpr small)
 have goodEv:∀ᶠ k in atTop,good O (b k):=by
  filter_upwards [pos,Filter.eventually_atTop.2 ⟨1,fun k h=> show 0< k from h⟩] with k hk kp
  have kn:0<(k:ℝ):=by exact_mod_cast kp
  have oeq:(∑i∈O,u k i)=((∑i∈O,b k i:ℕ):ℝ)/(k:ℝ):=by simp [u,Finset.sum_div,Nat.cast_sum]
  have teq:totalW (u k)=((∑i,b k i:ℕ):ℝ)/(k:ℝ):=by simp [u,totalW,Finset.sum_div,Nat.cast_sum]
  rw[oeq,teq]at hk
  have q:=mul_pos hk kn
  field_simp [ne_of_gt kn] at q
  unfold good;exact_mod_cast (show (40:ℝ)*((∑i∈O,b k i:ℕ):ℝ)≤((∑i,b k i:ℕ):ℝ) by nlinarith only[q])
 let v (k:ℕ):Wt n:=if good O (b k) then u k else fun _=>0
 have vt:Tendsto v atTop (𝓝 w):=h.congr' (goodEv.mono (fun k ok=> by simp [v,ok]))
 apply closure (Atom S) w v vt
 · intro k i;by_cases ok:good O (b k) <;> simp [v,ok,ub k i,wn i]
 · intro k;by_cases ok:good O (b k)
   · have q:=integer S (b k) (finite (b k) ok)
     have q':Sol (Atom S) (scale (k:ℝ)⁻¹ (fun i=>(b k i:ℝ))):=dilate _ _ _ (by positivity) q
     have eq:u k=scale (k:ℝ)⁻¹ (fun i=>(b k i:ℝ)):=by funext i;exact div_eq_inv_mul _ _
     simp only[v,if_pos ok,eq];exact q'
   · simp only[v,if_neg ok];exact ⟨fun _=>0,fun _=>⟨le_rfl,le_rfl⟩,by simp [totalW],by simp [qval,totalW]⟩
end ConditionalCoreWeighted29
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

/- Module ClebschPentagonLift29 -/
section
namespace ClebschPentagonLift29
open Finset SimpleGraph H14Moment ClebschMatchingGeometry29 ErdosWeightedBlowups ErdosWeightedHom

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def near (i j:Fin 5):Prop:=(((i.val+1)%5==j.val || (j.val+1)%5==i.val)=true)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem nearEq:∀i j:Fin 5,near i j ↔ (i+1=j∨j+1=i):=by unfold near;decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev CoreTheorem:Prop:=∀(V:Type)[Fintype V](G:SimpleGraph V),G.CliqueFree 3→
 ∀(C:V→ Option (Fin 5))(O:Finset V),40*O.card≤ Fintype.card V→
 (∀v,v∈O↔C v=none)→(∀u v i j,C u=some i→ C v=some j→(G.Adj u v↔near i j))→ Exact G

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def D:SimpleGraph Site where
 Adj i j:=G i j=1
 symm:=⟨fun i j e=>(sy j i).trans e⟩
 loopless:=⟨by intro i;exact (by decide +kernel : ∀i:Site,G i i≠1) i⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance:DecidableRel D.Adj:=fun i j=> inferInstanceAs (Decidable (G i j=1))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem atomD:Atom D=G:=by funext i j;exact (by decide +kernel : ∀i j:Site,Atom D i j=G i j) i j

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem weighted (coreThm:CoreTheorem)(f:Fin 5→ Site)(inj:Function.Injective f)(cycle:∀i j,D.Adj (f i) (f j)↔i+1=j∨j+1=i)
 (w:Wt 16)(wn:∀i,0≤ w i)(small:39*totalW w<40*(∑i:Fin 5,w (f i))):ErdosPhysicalShrink25.Sol G w:=by
 classical
 let I:Finset Site:=univ.image f
 let O:Finset Site:=univ\I
 have ms:∑i∈I,w i=∑i:Fin 5,w (f i):=by unfold I;rw[sum_image];intro i _ j _ eq;exact inj eq
 have ds:Disjoint O I:=by apply Finset.disjoint_left.mpr;intro j hj h;exact (mem_sdiff.mp hj).2 h
 have un:O∪I=univ:=by unfold O;exact sdiff_union_of_subset (subset_univ I)
 have outMass:(∑i∈O,w i)+(∑i:Fin 5,w (f i))=totalW w:=by rw[←ms,←sum_union ds,un]
 have outside:40*(∑i∈O,w i)< totalW w:=by linarith
 rw[←atomD]
 apply ConditionalCoreWeighted29.weighted D O _ w wn outside
 intro a budget
 let b:Site→ℕ:=fun i=>2*a i
 let V:=Clones b
 let H:=cloneGraph D b
 let label:Site→ Option (Fin 5):=fun j=> if h:∃i,f i=j then some (Classical.choose h) else none
 let C:V→ Option (Fin 5):=fun v=> label v.1
 let Z:Finset V:=univ.filter (fun v=> v.1∈O)
 have nope (j:Site):j∈O↔label j=none:=by
  unfold O I label;by_cases e:∃i,f i=j
  · simp [e,mem_image]
  · simp [e,mem_image]
 have lab (j:Site)(i:Fin 5)(e:label j=some i):f i=j:=by
  unfold label at e;split_ifs at e with h
  · injection e with eq;rw[←eq];exact Classical.choose_spec h
 have cc:Fintype.card V=2*∑i,a i:=by simp [V,Clones,b,Fintype.card_sigma,mul_sum]
 have zc:Z.card=2*∑i∈O,a i:=by
  unfold Z;rw[Finset.card_filter,Fintype.sum_sigma]
  have t:∀i:Site,(∑j:Fin (b i),if (⟨i,j⟩:V).1∈O then (1:ℕ)else 0)=if i∈O then b i else 0:=by intro i;by_cases h:i∈O <;> simp[h]
  simp_rw[t];rw[←sum_filter]
  have q:univ.filter (fun x:Site=> x∈O)=O:=by ext x;simp
  rw[q];simp only[b,mul_sum]
 have tri:H.CliqueFree 3:=by
  intro s hs;obtain ⟨x,y,z,xy,xz,yz,_⟩:=is3Clique_iff.mp hs
  change G x.1 y.1=1 at xy;change G x.1 z.1=1 at xz;change G y.1 z.1=1 at yz
  have t:=ClebschDeficit29.triangle x.1 y.1 z.1 xy;omega
 have smallZ:40*Z.card≤ Fintype.card V:=by
  rw[zc,cc]
  change 40*(∑i∈O,a i)≤∑i,a i at budget
  calc 40*(2*∑i∈O,a i)=2*(40*∑i∈O,a i):=by omega
       _≤2*∑i,a i:=Nat.mul_le_mul_left 2 budget
 have zz:∀v:V,v∈Z↔C v=none:=by intro v;simpa only[Z,mem_filter,mem_univ,true_and,C]using nope v.1
 have edge:∀u v:V,∀i j:Fin 5,C u=some i→ C v=some j→(H.Adj u v↔near i j):=by
  intro u v i j uh vh
  have a:=lab u.1 i uh;have b0:=lab v.1 j vh
  change D.Adj u.1 v.1↔near i j
  rw[←a,←b0,cycle,nearEq]
 exact coreThm V H tri C Z smallZ zz edge
end ClebschPentagonLift29
end

/- Module ClebschPentagonActual29 -/
section
namespace ClebschPentagonActual29
open Finset H14Moment ClebschMatchingGeometry29 ClebschPentagonLift29

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def mask (i j:Site):Bool:=((#[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]:Array ℕ)[i.val]?.getD 0).testBit j.val

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem actual (coreThm:CoreTheorem)(w:Wt 16)(wn:∀i,0≤ w i)(normal:totalW w=1)
 (pent:∃f:Fin 5→ Site,Function.Injective f ∧ (∀i j,mask (f i) (f j)=true↔i+1=j∨j+1=i) ∧ 39<40*∑i,w (f i)):
 ∃s:Wt 16,(∀i,0≤ s i∧s i≤ w i)∧totalW s=1/2∧25*(∑i:Site,∑j:Site,if mask i j then s i*s j else 0)≤1:=by
 classical
 obtain ⟨f,inj,cyc,large⟩:=pent
 have ce:∀i j,D.Adj (f i) (f j)↔i+1=j∨j+1=i:=by
  intro i j
  change G (f i) (f j)=1↔_
  have h:G (f i) (f j)=(if mask (f i) (f j) then (1:ℤ)else 0):=rfl
  rw[h];cases e:mask (f i) (f j) <;> simpa[e]using cyc i j
 obtain ⟨s,bd,sz,pay⟩:=weighted coreThm f inj ce w wn (by rw[normal];linarith)
 rw[normal]at sz pay
 have eq:qval G s=∑i:Site,∑j:Site,if mask i j then s i*s j else 0:=by
  unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  have h:G i j=(if mask i j then (1:ℤ)else 0):=rfl
  rw[h];cases mask i j <;> simp
 refine ⟨s,bd,sz,?_⟩;rw[←eq];norm_num at pay;exact pay
end ClebschPentagonActual29
end

/- Exact merged R6 helpers; proof credit retained above. -/
namespace OMA.R_Erdos128_erdos_128_R6
open Finset SimpleGraph
open scoped Classical
section Count
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- Twice the number of edges of the induced graph on S is the sum of degrees inside S.
lemma two_mul_induce (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
  classical
  set H := G.induce (S : Set V)
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun v => ?_
  simp only [Equiv.refl_apply]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => (w : V)) ?_ ?_ ?_
  · intro w hw
    simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj,
      Function.Embedding.coe_subtype] at hw
    exact mem_filter.mpr ⟨by simp, hw⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro w hw
    obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
    refine ⟨⟨w, by simp [hwS]⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hadj
end Count
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) {a b : V} (hab : a ≠ b) (t : ℚ) :
    let xt : V → ℚ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℚ := fun v => if v = a then t else if v = b then -t else 0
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
      -2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℚ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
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

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℚ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℚ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤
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
    have hcard : (#S : ℚ) = (k : ℚ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℚ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℚ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℚ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℚ) else 0) else 0 :=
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
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℚ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℚ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℚ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℚ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) < (1 : ℚ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℚ := min (x a) (1 - x b)
      let d2 : ℚ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℚ → (V → ℚ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℚ, ∑ v : V, step t v = (k : ℚ) := by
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
      have hstep_box : ∀ t : ℚ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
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
      have hcard_drop : ∀ t : ℚ, (t = -d1 ∨ t = d2) →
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
      let Q : ℚ → ℚ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℚ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℚ := if G.Adj a b then 1 else 0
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

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) (L:ℚ) (hL:0≤ L)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm:(Fintype.card V:ℚ)/2≤∑v:V,x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ 2*L) :
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ L := by
  have hh : (2:ℕ)*(Fintype.card V/2) ≤ Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2:ℚ)*((Fintype.card V/2:ℕ):ℚ)≤(Fintype.card V:ℚ):=by exact_mod_cast hh
  have hsum : ((Fintype.card V/2:ℕ):ℚ)≤∑v:V,x v:=by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[hk0];rfl, ?_⟩
    have eq:=two_mul_induce G (∅:Finset V)
    simp only [sum_empty] at eq
    have he:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by omega
    rw[he];exact_mod_cast hL
  · have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℚ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℚ := (k : ℚ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℚ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℚ) := by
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
    have eq: (2:ℚ)*((G.induce (S:Set V)).edgeSet.ncard:ℚ)=((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ):=by
      exact_mod_cast two_mul_induce G S
    linarith [hSQ,hy_edge,hedge]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sum_guard {V:Type} [Fintype V] [DecidableEq V] (S:Finset V)(f:V→ℚ):
    (∑x:V,if x∈S then f x else 0)=∑x∈S,f x :=by
  simpa only [filter_mem_eq_inter,univ_inter] using (sum_filter (s:=(univ:Finset V)) (fun x=>x∈S) f).symm

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sum_mark :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := by
  intro mark
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @OMA.R_Erdos128_erdos_128_R6.sum_guard
  have sum_mark {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) : (∑x:V,mark S x)=(S.card:ℚ) :=by
    rw[show (∑x:V,mark S x)=(∑x:V,if x∈S then (1:ℚ) else 0) by rfl,sum_guard];simp
  exact @sum_mark

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem symmetric :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := by
  intro energy
  have symmetric {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ):
      energy G f g=energy G g f:=by
    unfold energy;rw[sum_comm];apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e,e.symm,mul_comm]
    · have ne:¬G.Adj y x:=fun h=>e h.symm
      simp[e,ne]
  exact @symmetric

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem linR :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := by
  intro energy
  have linR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g h:V→ℚ)(s:ℚ):
      energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h :=by
    unfold energy;rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro x _
    rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e];ring
    · simp[e]
  exact @linR

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem quadratic :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
    energy G f f+2*s*energy G f g+s^2*energy G g g := by
  intro energy
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @OMA.R_Erdos128_erdos_128_R6.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @OMA.R_Erdos128_erdos_128_R6.linR
  have quadratic {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
    energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
      energy G f f+2*s*energy G f g+s^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>f x+s*g x) h=energy G f h+s*energy G g h:=by
      calc _=energy G h (fun x=>f x+s*g x):=symmetric G _ _
           _=_:=by rw[linR,symmetric G h f,symmetric G h g]
    rw[linR,left f,left g,symmetric G g f];ring
  exact @quadratic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem count :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := by
  intro mark energy
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @OMA.R_Erdos128_erdos_128_R6.sum_guard
  have count {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V):
      energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) :=by
    have one (x:V):(∑y:V,if G.Adj x y then mark T y else 0)=(#(T.filter (G.Adj x)):ℚ):=by
      calc _ = ∑y:V,if y∈T then (if G.Adj x y then (1:ℚ) else 0) else 0 := by
            apply sum_congr rfl;intro y _;by_cases e:G.Adj x y <;> by_cases k:y∈T <;> simp[e,k,mark]
           _ = _ := by rw[sum_guard,←sum_filter];simp
    unfold energy
    calc _ = ∑x:V,if x∈S then (#(T.filter (G.Adj x)):ℚ) else 0 :=by
            apply sum_congr rfl;intro x _
            by_cases h:x∈S
            · simp only[h,mark,↓reduceIte,one_mul];simpa [mark] using one x
            · simp [mark,h]
         _ = _ :=by rw[sum_guard,Nat.cast_sum]
  exact @count

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem no_edges :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R6.count
  have no_edges {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V)
      (h:∀x∈S,∀y∈T,¬G.Adj x y): energy G (mark S) (mark T)=0:=by
    rw[count];have hh:(∑x∈S,#(T.filter (G.Adj x)))=0:=by
      apply sum_eq_zero;intro x hx
      apply card_eq_zero.mpr;exact filter_eq_empty_iff.mpr (h x hx)
    rw[hh];simp
  exact @no_edges

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem scaleR :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := by
  intro energy
  have scaleR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
      energy G f (fun x=>s*g x)=s*energy G f g:=by
    unfold energy;rw[mul_sum];apply sum_congr rfl;intro x _;rw[mul_sum];apply sum_congr rfl;intro y _
    by_cases adj:G.Adj x y
    · simp[adj];ring
    · simp[adj]
  exact @scaleR

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mixCost :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
    s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := by
  intro energy
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @OMA.R_Erdos128_erdos_128_R6.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @OMA.R_Erdos128_erdos_128_R6.linR
  have scaleR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := @OMA.R_Erdos128_erdos_128_R6.scaleR
  have mixCost {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s t:ℚ):
    energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
      s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>s*f x+t*g x) h=s*energy G f h+t*energy G g h:=by
      calc _ = energy G h (fun x=>s*f x+t*g x):=symmetric G _ _
           _ = _ :=by rw[linR,scaleR,symmetric G h f,symmetric G h g]
    rw[linR,scaleR,left f,left g,symmetric G g f];ring
  exact @mixCost

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mono_plan :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := by
  intro energy halfPlan
  have mono_plan {V:Type} [Fintype V] {G:SimpleGraph V}[DecidableRel G.Adj]{n l m:ℚ}(h:halfPlan G n l)(hm:l≤ m):halfPlan G n m:=by
    obtain ⟨p,hb,hs,hq⟩:=h;exact ⟨p,hb,hs,hq.trans hm⟩
  exact @mono_plan

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem partCount :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R6.count
  have partCount {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V):
   energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by
   rw[count,←two_mul_induce];push_cast;rfl
  exact @partCount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem highIndependent {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
 (B:Finset V){u v:V}(hu:B.card<2*(B.filter (G.Adj u)).card)(hv:B.card<2*(B.filter (G.Adj v)).card):¬G.Adj u v:=by
 intro uv
 have dis:Disjoint (B.filter (G.Adj u)) (B.filter (G.Adj v)):=by
   apply Finset.disjoint_left.mpr
   intro w hwu hwv
   exact tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,(mem_filter.mp hwu).2,(mem_filter.mp hwv).2⟩)
 have size:=card_le_card (union_subset (filter_subset (G.Adj u) B) (filter_subset (G.Adj v) B))
 rw[card_union_of_disjoint dis]at size;omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem twoShoreExact :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := by
  intro mark energy halfPlan
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @OMA.R_Erdos128_erdos_128_R6.sum_mark
  have mixCost : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
        s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := @OMA.R_Erdos128_erdos_128_R6.mixCost
  have twoShoreExact {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (A B:Finset V)(disj:Disjoint A B)(u v:ℚ)(u0:0≤ u)(u1:u≤1)(v0:0≤ v)(v1:v≤1)
   (mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2):
   halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)):=by
   let f:=fun x:V=>u*mark A x+v*mark B x
   have box (x:V):0≤ f x ∧ f x≤1:=by
     by_cases xa:x∈A
     · have xb:x∉B:=fun h=>Finset.disjoint_left.mp disj xa h
       simpa[f,mark,xa,xb] using And.intro u0 u1
     · by_cases xb:x∈B
       · simpa[f,mark,xa,xb] using And.intro v0 v1
       · simp[f,mark,xa,xb]
   refine ⟨f,box,?_,?_⟩
   · dsimp[f];rw[sum_add_distrib,←mul_sum,←mul_sum,sum_mark,sum_mark];exact mass
   · dsimp[f];rw[mixCost];apply le_of_eq;ring
  exact @twoShoreExact

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem lowTraffic :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card), 2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R6.count
  have lowTraffic {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](L B:Finset V)
   (low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card):
   2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card:=by
   rw[count];exact_mod_cast (show 2*(∑x∈L,(B.filter (G.Adj x)).card)≤ L.card*B.card by
     rw[mul_sum]
     calc _ ≤ ∑_x∈L,B.card:=Finset.sum_le_sum low
          _ = _:=by simp)
  exact @lowTraffic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem markPairCap :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T)≤(S.card:ℚ)*T.card := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R6.count
  have markPairCap {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V):
   energy G (mark S) (mark T)≤(S.card:ℚ)*T.card:=by
   rw[count]
   have h:(∑x∈S,(T.filter (G.Adj x)).card)≤ S.card*T.card:=by
     calc _ ≤ ∑_x∈S,T.card:=by apply sum_le_sum;intro x _;exact card_le_card (filter_subset _ _)
          _ = _:=by simp
   exact_mod_cast h
  exact @markPairCap

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem markJoin :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := by
  intro mark
  have markJoin {V:Type}[DecidableEq V](E B:Finset V)(d:Disjoint E B):
   mark (E∪B) = fun v=>mark E v+1*mark B v:=by
   funext v
   by_cases e:v∈E
   · have b:v∉B:=fun b=>Finset.disjoint_left.mp d e b
     simp[mark,e,b]
   · by_cases b:v∈B <;> simp[mark,e,b]
  exact @markJoin

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sharpNeighborFill :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B E:Finset V) (_dj:Disjoint L B) (_sub:E⊆L) (_ind:∀u∈E,∀v∈E,¬G.Adj u v) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card) (g:ℚ) (_g0:0≤ g) (_lg:g<L.card) (_save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B)) (_mass:g+B.card=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)) := by
  intro mark energy halfPlan
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @OMA.R_Erdos128_erdos_128_R6.linR
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := @OMA.R_Erdos128_erdos_128_R6.quadratic
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R6.no_edges
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @OMA.R_Erdos128_erdos_128_R6.mono_plan
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R6.partCount
  have twoShoreExact : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := @OMA.R_Erdos128_erdos_128_R6.twoShoreExact
  have lowTraffic : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card), 2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card := @OMA.R_Erdos128_erdos_128_R6.lowTraffic
  have markPairCap : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T)≤(S.card:ℚ)*T.card := @OMA.R_Erdos128_erdos_128_R6.markPairCap
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @OMA.R_Erdos128_erdos_128_R6.markJoin
  have sharpNeighborFill {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (L B E:Finset V)(dj:Disjoint L B)(sub:E⊆L)(ind:∀u∈E,∀v∈E,¬G.Adj u v)
   (low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card)(g:ℚ)(g0:0≤ g)(lg:g<L.card)
   (save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B))(mass:g+B.card=(Fintype.card V:ℚ)/2):
   halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)):=by
   let e:ℚ:=E.card;let b:ℚ:=B.card;let y:ℚ:=(G.induce (B:Set V)).edgeSet.ncard
   have z:=no_edges G E E ind
   have EB:Disjoint E B:=Disjoint.mono_left sub dj
   have cl:2*energy G (mark E) (mark B)≤ e*b:=lowTraffic G E B (fun w h=>low w (sub h))
   by_cases enough:g≤ e
   · by_cases ez:e=0
     · have gz:g=0:=by linarith only[enough,ez,g0]
       have p:=twoShoreExact G E B EB 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only[gz,mass])
       rw[partCount G B]at p
       apply mono_plan p;rw[gz];ring_nf;rfl
     have ep:0<e:=lt_of_le_of_ne (by dsimp[e];positivity) (Ne.symm ez)
     let u:=g/e
     have u0:0≤ u:=div_nonneg g0 ep.le
     have ue:u*e=g:=div_mul_cancel₀ _ ez
     have p:=twoShoreExact G E B EB u 1 u0 ((div_le_one ep).2 enough) (by norm_num) (by norm_num) (by change u*e+1*b=_;linarith only[ue,mass])
     rw[z,partCount G B]at p
     apply mono_plan p
     change _ ≤ y+g*(b/2)
     change _ ≤ e*b at cl
     have bound:=mul_le_mul_of_nonneg_left cl u0
     rw[←ue];dsimp[y];nlinarith only[bound]
   · let F:=L\E;let f:ℚ:=F.card
     have length:F.card+E.card=L.card:=by dsimp[F];exact card_sdiff_add_card_eq_card sub
     have len:f+e=(L.card:ℚ):=by dsimp[f,e];exact_mod_cast length
     have ep:e<g:=lt_of_not_ge enough
     have fp:0<f:=by linarith only[len,ep,lg]
     let u:=(g-e)/f
     have u0:0≤ u:=div_nonneg (sub_nonneg.mpr ep.le) fp.le
     have u1:u≤1:=(div_le_one fp).2 (by linarith only[lg,len])
     have uf:u*f=g-e:=div_mul_cancel₀ _ fp.ne'
     have Fs:F⊆L:=sdiff_subset
     have fE:Disjoint F E:=Finset.disjoint_left.mpr (fun _ hx he=>(mem_sdiff.mp hx).2 he)
     have fB:Disjoint F B:=Disjoint.mono_left Fs dj
     have fU:Disjoint F (E∪B):=Finset.disjoint_union_right.mpr ⟨fE,fB⟩
     have qu:(↑((E∪B).card):ℚ)=e+b:=by rw[card_union_of_disjoint EB];dsimp[e,b];push_cast;rfl
     have p:=twoShoreExact G F (E∪B) fU u 1 u0 u1 (by norm_num) (by norm_num) (by change u*f+1*_=_;rw[qu];linarith only[mass,uf])
     rw[markJoin E B EB,quadratic,linR,z,partCount G B]at p
     have FF:energy G (mark F) (mark F)≤ f*f:=markPairCap G F F
     have FE:energy G (mark F) (mark E)≤ f*e:=markPairCap G F E
     have FB:2*energy G (mark F) (mark B)≤ f*b:=lowTraffic G F B (fun w h=>low w (Fs h))
     have ff:=mul_le_mul_of_nonneg_left FF (sq_nonneg u);have fe:=mul_le_mul_of_nonneg_left FE u0;have fb:=mul_le_mul_of_nonneg_left FB u0
     have ge:g=u*f+e:=by linarith only[uf]
     change g*(g-e)≤ e*(b/2)-energy G (mark E) (mark B) at save
     apply mono_plan p
     change _≤ y+g*(b/2)
     rw[ge]at save ⊢
     dsimp[y];nlinarith only[ff,fe,fb,save,sq_nonneg (u*f)]
  exact @sharpNeighborFill

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem insertInduced :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (B:Finset V) (v:V) (_out:v∉B), ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=(G.induce (B:Set V)).edgeSet.ncard+(B.filter (G.Adj v)).card := by
  intro mark energy
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := @OMA.R_Erdos128_erdos_128_R6.quadratic
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R6.count
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R6.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R6.partCount
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @OMA.R_Erdos128_erdos_128_R6.markJoin
  have insertInduced {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (B:Finset V)(v:V)(out:v∉B):
   ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=(G.induce (B:Set V)).edgeSet.ncard+(B.filter (G.Adj v)).card:=by
   have form:insert v B=({v}:Finset V)∪B:=by simp
   have dj:Disjoint ({v}:Finset V) B:=by simpa using out
   have z:energy G (mark {v}) (mark {v})=0:=no_edges G _ _ (by intro x hx y hy;simp_all)
   have c:energy G (mark {v}) (mark B)=((B.filter (G.Adj v)).card:ℚ):=by simp[count]
   have h:=partCount G (insert v B)
   have u:mark (insert v B)=fun x=>mark {v} x+1*mark B x:=by rw[form,markJoin _ _ dj]
   rw[u,quadratic,z,c,partCount G B]at h
   change ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=_
   linarith only[h]
  exact @insertInduced

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem growSeed {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (S:Finset V)(k:ℕ)(start:S.card≤ k)(g:ℚ):
 ∃B:Finset V,S⊆B ∧ B.card≤ k ∧
 ((G.induce (B:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((B.card:ℚ)-S.card) ∧
 (B.card=k ∨ ∀w∉B,g<((B.filter (G.Adj w)).card:ℚ)):=by
 classical
 let P(T:Finset V):Prop:=S⊆T ∧ T.card≤ k ∧
   ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((T.card:ℚ)-S.card)
 let F:Finset (Finset V):=univ.filter P
 have non:F.Nonempty:=by refine ⟨S,mem_filter.mpr ⟨mem_univ _,?_⟩⟩;simpa [P] using start
 obtain ⟨B,hB,best⟩:=exists_max_image F (fun T=>T.card) non
 obtain ⟨ss,sz,cost⟩:= (show P B from (mem_filter.mp hB).2)
 refine ⟨B,ss,sz,cost,?_⟩
 by_cases full:B.card=k
 · exact Or.inl full
 · right;intro w out;by_contra! h
   have newSize:(insert w B).card=B.card+1:=card_insert_of_notMem out
   have nq:((insert w B).card:ℚ)=(B.card:ℚ)+1:=by exact_mod_cast newSize
   have inc:=insertInduced G B w out
   have ins:P (insert w B):=by
     refine ⟨ss.trans (subset_insert _ _),by omega,?_⟩
     rw[nq];linarith only[cost,h,inc]
   have large:=best (insert w B) (mem_filter.mpr ⟨mem_univ _,ins⟩)
   change (insert w B).card≤ B.card at large;omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem swapNeighborWeights {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (L B:Finset V)(f:V→ℚ):
 (∑v∈B,∑w∈L.filter (G.Adj v),f w)=∑w∈L,((B.filter (G.Adj w)).card:ℚ)*f w:=by
 simp_rw[sum_filter];rw[sum_comm];apply sum_congr rfl;intro w _
 calc (∑ v∈B, if G.Adj v w then f w else 0)=∑v∈B, if G.Adj w v then f w else 0:=by
        apply sum_congr rfl;intro v _;by_cases e:G.Adj v w
        · simp[e,e.symm]
        · have e2:¬ G.Adj w v:=fun h=>e h.symm
          simp[e,e2]
      _= _:=by rw[←sum_filter];simp

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem gainWitness :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (g:ℚ) (_g0:0≤ g) (_many:2*g≤ L.card) (_bp:B.Nonempty) (_upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card) (_lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)), ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B) := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R6.count
  have swapNeighborWeights : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (f:V→ℚ), (∑v∈B,∑w∈L.filter (G.Adj v),f w)=∑w∈L,((B.filter (G.Adj w)).card:ℚ)*f w := @OMA.R_Erdos128_erdos_128_R6.swapNeighborWeights
  have gainWitness {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (L B:Finset V)(g:ℚ)(g0:0≤ g)(many:2*g≤ L.card)(bp:B.Nonempty)
   (upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card)(lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)):
   ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B):=by
   let d(w:V):ℚ:=(B.filter (G.Adj w)).card
   let E(v:V):=L.filter (G.Adj v)
   let b:ℚ:=B.card;let l:ℚ:=L.card
   have b0:0≤ b:=by dsimp[b];positivity
   have recover(v:V):∑w∈E v,(b/2-d w)=(E v).card*(b/2)-energy G (mark (E v)) (mark B):=by
     rw[sum_sub_distrib,count,Nat.cast_sum];simp[d]
   have sumE:(∑v∈B,((E v).card:ℚ))=∑w∈L,d w:=by
     simpa [E,d] using swapNeighborWeights G L B (fun _=>1)
   have total:(∑v∈B,∑w∈E v,(b/2-d w))=∑w∈L,d w*(b/2-d w):=swapNeighborWeights G L B _
   have lo:g*(l*(b/2)-∑w∈L,d w)≤∑w∈L,d w*(b/2-d w):=by
     have h:=sum_le_sum (s:=L) (fun w hw=>mul_le_mul_of_nonneg_right (lower w hw) (show 0≤ b/2-d w by
       have hh:2*d w≤ b:=by dsimp[b,d];exact_mod_cast upper w hw
       linarith only[hh]))
     rw[←mul_sum,sum_sub_distrib]at h;simpa [l]using h
   have left:(∑v∈B,g*(g-(E v).card))=b*g^2-g*(∑w∈L,d w):=by
     rw[←mul_sum,sum_sub_distrib,sumE];simp only[sum_const,nsmul_eq_mul];dsimp[b];ring
   by_contra! h
   have ht:=sum_lt_sum_of_nonempty bp (fun v hv=>show (∑w∈E v,(b/2-d w))<g*(g-(E v).card) by
     rw[recover];exact lt_of_not_ge (h v hv))
   rw[total,left]at ht
   have mn:=mul_le_mul_of_nonneg_right many (mul_nonneg g0 b0)
   change 2*g*(g*b)≤ l*(g*b) at mn
   linarith only[lo,ht,mn]
  exact @gainWitness

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedExtend :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_low:3*Fintype.card V≤8*S.card) (_small:S.card≤ Fintype.card V/2) (_maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→J.card≤ S.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
    (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2 := by
  intro mark energy halfPlan
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @OMA.R_Erdos128_erdos_128_R6.mono_plan
  have highIndependent : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (B:Finset V) {u v:V} (_hu:B.card<2*(B.filter (G.Adj u)).card) (_hv:B.card<2*(B.filter (G.Adj v)).card), ¬G.Adj u v := @OMA.R_Erdos128_erdos_128_R6.highIndependent
  have sharpNeighborFill : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B E:Finset V) (_dj:Disjoint L B) (_sub:E⊆L) (_ind:∀u∈E,∀v∈E,¬G.Adj u v) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card) (g:ℚ) (_g0:0≤ g) (_lg:g<L.card) (_save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B)) (_mass:g+B.card=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)) := @OMA.R_Erdos128_erdos_128_R6.sharpNeighborFill
  have growSeed : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V) (k:ℕ) (_start:S.card≤ k) (g:ℚ), ∃B:Finset V,S⊆B ∧ B.card≤ k ∧
     ((G.induce (B:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((B.card:ℚ)-S.card) ∧
     (B.card=k ∨ ∀w∉B,g<((B.filter (G.Adj w)).card:ℚ)) := @OMA.R_Erdos128_erdos_128_R6.growSeed
  have gainWitness : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (g:ℚ) (_g0:0≤ g) (_many:2*g≤ L.card) (_bp:B.Nonempty) (_upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card) (_lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)), ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B) := @OMA.R_Erdos128_erdos_128_R6.gainWitness
  have seedExtend {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (S:Finset V)(low:3*Fintype.card V≤8*S.card)(small:S.card≤ Fintype.card V/2)
   (maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→J.card≤ S.card):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
      (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2:=by
   classical
   let n:ℚ:=Fintype.card V;let s:ℚ:=S.card;let r:=n/2-s
   let y0:ℚ:=(G.induce (S:Set V)).edgeSet.ncard
   have sn0:0≤ s:=by dsimp[s];positivity
   have smallN:2*S.card≤ Fintype.card V:=by omega
   have sn:2*s≤ n:=by dsimp only[s,n];exact_mod_cast smallN
   have lower:3*n≤8*s:=by dsimp only[s,n];exact_mod_cast low
   have r0:0≤ r:=by dsimp[r];linarith only[sn]
   obtain ⟨B,sub,sz,cost,stop⟩:=growSeed G S (Fintype.card V/2) small r
   let b:ℚ:=B.card;let y:ℚ:=(G.induce (B:Set V)).edgeSet.ncard;let g:=n/2-b
   have bs:s≤ b:=by dsimp[s,b];exact_mod_cast card_le_card sub
   have szN:2*B.card≤ Fintype.card V:=by omega
   have bn:2*b≤ n:=by dsimp[b,n];exact_mod_cast szN
   have g0:0≤ g:=by dsimp[g];linarith only[bn]
   have gr:g≤ r:=by dsimp[g,r];linarith only[bs]
   change y≤ y0+r*(b-s) at cost
   by_cases full:B.card=Fintype.card V/2
   · refine ⟨B,full,?_⟩
     have m:=mul_nonneg r0 (show 0≤ s/2-(b-s) by linarith only[bn,lower,sn0])
     change y≤ y0+s*r/2;linarith only[cost,m]
   have stable:=stop.resolve_left full
   have gpN:2*B.card<Fintype.card V:=by omega
   have gp:0<g:=by
     have h:2*b<n:=by dsimp only[b,n];exact_mod_cast gpN
     dsimp[g];linarith only[h]
   let A:=Bᶜ
   let L:=A.filter (fun w=>2*(B.filter (G.Adj w)).card≤ B.card)
   let J:=A\L
   have cardA:A.card+B.card=Fintype.card V:=card_compl_add_card B
   have cardJ:J.card+L.card=A.card:=card_sdiff_add_card_eq_card (filter_subset _ A)
   have indJ:∀u∈J,∀v∈J,¬G.Adj u v:=by
     intro u hu v hv
     have huA: u∈A :=(mem_sdiff.mp hu).1;have hvA:v∈A:=(mem_sdiff.mp hv).1
     have huL:u∉L:=(mem_sdiff.mp hu).2;have hvL:v∉L:=(mem_sdiff.mp hv).2
     apply highIndependent G tri B
     · exact lt_of_not_ge (fun h=>huL (mem_filter.mpr ⟨huA,h⟩))
     · exact lt_of_not_ge (fun h=>hvL (mem_filter.mpr ⟨hvA,h⟩))
   have cap:=maximum J indJ
   have manyN:Fintype.card V≤2*B.card+L.card:=by have h:=card_le_card sub;omega
   have many:2*g≤ L.card:=by
     have h:n≤2*b+L.card:=by dsimp only[n,b];exact_mod_cast manyN
     dsimp[g];linarith only[h]
   have lowL(w:V)(hw:w∈L):2*(B.filter (G.Adj w)).card≤ B.card:=(mem_filter.mp hw).2
   have lowerL(w:V)(hw:w∈L):g≤((B.filter (G.Adj w)).card:ℚ):=by
     have ha:w∈A:=(mem_filter.mp hw).1
     have hn:w∉B:=mem_compl.mp ha
     exact gr.trans (stable w hn).le
   have nonB:B.Nonempty:=card_pos.mp (by have h:=card_le_card sub;omega)
   obtain ⟨v,hv,save⟩:=gainWitness G L B g g0 many nonB lowL lowerL
   let E:=L.filter (G.Adj v)
   have ed:Disjoint L B:=Finset.disjoint_left.mpr (fun x hx hb=>mem_compl.mp (show x∈A from (mem_filter.mp hx).1) hb)
   have indE:∀x∈E,∀w∈E,¬G.Adj x w:=by
     intro x hx w hw he
     exact tri {v,x,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hw).2,he⟩)
   have pl:=sharpNeighborFill G L B E ed (filter_subset _ _) indE lowL g g0 (by linarith only[gp,many]) save
        (by change g+b=n/2;dsimp[g];ring)
   have m:=mul_nonneg (sub_nonneg.mpr bs) (show 0≤ b-3*r by dsimp[r];linarith only[bs,lower])
   have endp:y+g*(b/2)≤ y0+s*r/2:=by dsimp[r,g]at *;linarith only[cost,m]
   have ans:=mono_plan pl endp
   obtain ⟨w,box,mass,bound⟩:=ans
   have elem:0≤ y0+s*r/2:=by dsimp[y0];positivity
   obtain ⟨T,eq,le⟩:=round_to G w (y0+s*r/2)
      elem box mass.ge (show energy G w w≤2*(y0+s*r/2) by linarith)
   exact ⟨T,eq,le⟩
  exact @seedExtend

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem independentFloor :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R6.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R6.partCount
  have independentFloor {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (J:Finset V)(ind:∀u∈J,∀v∈J,¬G.Adj u v)(big:Fintype.card V/2≤ J.card):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   obtain ⟨T,sub,sz⟩:=Finset.exists_subset_card_eq big
   have h:=no_edges G T T (fun x hx y hy=>ind x (sub hx) y (sub hy))
   rw[partCount G T]at h
   have hz:(G.induce (T:Set V)).edgeSet.ncard=0:=by exact_mod_cast (show ((G.induce (T:Set V)).edgeSet.ncard:ℚ)=0 by linarith)
   exact ⟨T,sz,by rw[hz,Nat.mul_zero];exact Nat.zero_le _⟩
  exact @independentFloor

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem robustSparseSeed :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_lo:2*Fintype.card V≤5*S.card) (_small:S.card≤ Fintype.card V/2) (_seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R6.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R6.partCount
  have seedExtend : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_low:3*Fintype.card V≤8*S.card) (_small:S.card≤ Fintype.card V/2) (_maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→J.card≤ S.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
        (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2 := @OMA.R_Erdos128_erdos_128_R6.seedExtend
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R6.independentFloor
  have robustSparseSeed {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (S:Finset V)(lo:2*Fintype.card V≤5*S.card)(small:S.card≤ Fintype.card V/2)
   (seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let P(T:Finset V):Prop:=∀u∈T,∀v∈T,¬G.Adj u v
   let F:Finset (Finset V):=univ.filter P
   have non:F.Nonempty:=by refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩;simp[P]
   obtain ⟨J,hJ,best⟩:=exists_max_image F (fun T=>T.card) non
   have independent:P J:=(mem_filter.mp hJ).2
   have universal:∀T:Finset V,P T→T.card≤ J.card:=fun T h=>best T (mem_filter.mpr ⟨mem_univ _,h⟩)
   have out (T:Finset V)(size:T.card=Fintype.card V/2)(cost:((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2/50):
       ∃A:Finset V,A.card=Fintype.card V/2 ∧ 50*(G.induce (A:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
     exact ⟨T,size,by exact_mod_cast (show 50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2 by linarith)⟩
   by_cases bigger:J.card≤ S.card
   · obtain ⟨T,sz,le⟩:=seedExtend G tri S (by omega) small (fun A h=>(universal A h).trans bigger)
     exact out T sz (le.trans seed)
   by_cases big:Fintype.card V/2≤ J.card
   · exact independentFloor G J independent big
   have smallJ:J.card≤ Fintype.card V/2:=le_of_not_ge big
   obtain ⟨T,sz,le⟩:=seedExtend G tri J (by omega) smallJ universal
   have hz:=no_edges G J J independent
   rw[partCount G J]at hz
   have l:2*(Fintype.card V:ℚ)≤5*(J.card:ℚ):=by exact_mod_cast (show 2*Fintype.card V≤5*J.card by omega)
   have n0:0≤(Fintype.card V:ℚ):=by positivity
   have z:=mul_nonneg (show 0≤(J.card:ℚ)-(2/5)*(Fintype.card V:ℚ) by linarith only[l])
          (show 0≤(J.card:ℚ)-(1/10)*(Fintype.card V:ℚ) by linarith only[l,n0])
   exact out T sz (by linarith only[hz,z,le])
  exact @robustSparseSeed

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem legalCount :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5→Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint(a b:(Fin 5→Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5→Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let pentSlots(m:(Fin 5→Bool)):ℕ:=∑i:Fin 5,if pentKeep m i then 1 else 0;
  let pentCharge(m:(Fin 5→Bool)):ℕ:=pentSlots m-2;
  ∀m:(Fin 5→Bool),pentLegal m=true→pentSlots m=2+pentCharge m := by
  intro pentCycle pentLegal pentDisjoint pentKeep pentSlots pentCharge
  have legalCount:∀m:(Fin 5→Bool),pentLegal m=true→pentSlots m=2+pentCharge m:=by decide +kernel
  exact @legalCount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem commonCount :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5→Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint(a b:(Fin 5→Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5→Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let pentSlots(m:(Fin 5→Bool)):ℕ:=∑i:Fin 5,if pentKeep m i then 1 else 0;
  let pentCharge(m:(Fin 5→Bool)):ℕ:=pentSlots m-2;
  ∀a b:(Fin 5→Bool),pentLegal a=true→pentLegal b=true→pentDisjoint a b=true→
 (∑i:Fin 5,if pentKeep a i && pentKeep b i then 1 else 0)≤ pentCharge a+pentCharge b := by
  intro pentCycle pentLegal pentDisjoint pentKeep pentSlots pentCharge
  have commonCount:∀a b:(Fin 5→Bool),pentLegal a=true→pentLegal b=true→pentDisjoint a b=true→
   (∑i:Fin 5,if pentKeep a i && pentKeep b i then 1 else 0)≤ pentCharge a+pentCharge b:=by decide +kernel
  exact @commonCount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ownCore :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentDisjoint(a b:(Fin 5→Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5→Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  ∀j i:Fin 5,pentKeep (pentCycle j) i=true→pentCycle i j=true := by
  intro pentCycle pentDisjoint pentKeep
  have ownCore:∀j i:Fin 5,pentKeep (pentCycle j) i=true→pentCycle i j=true:=by decide +kernel
  exact @ownCore

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem selectedNoHit :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentDisjoint(a b:(Fin 5→Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5→Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  ∀m:(Fin 5→Bool),∀i j:Fin 5,pentKeep m i=true→pentCycle i j=true→m j=false := by
  intro pentCycle pentDisjoint pentKeep
  have selectedNoHit:∀m:(Fin 5→Bool),∀i j:Fin 5,pentKeep m i=true→pentCycle i j=true→m j=false:=by decide +kernel
  exact @selectedNoHit

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chargeCount :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Fin 5→Finset V) (O:Finset V) (c:V→ℚ) (_c0:∀v,0≤ c v) (_sites:∀v,∑i:Fin 5,mark (S i) v=2+c v) (_pairs:∀u v,G.Adj u v → ∑i:Fin 5,mark (S i) u*mark (S i) v ≤ c u*mark O v+mark O u*c v), (∑i:Fin 5,((S i).card:ℚ))=2*(Fintype.card V:ℚ)+∑v:V,c v ∧
 (∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))≤ O.card*(∑v:V,c v) := by
  intro mark energy
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @OMA.R_Erdos128_erdos_128_R6.sum_mark
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R6.partCount
  have chargeCount {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (S:Fin 5→Finset V)(O:Finset V)(c:V→ℚ)(c0:∀v,0≤ c v)
   (sites:∀v,∑i:Fin 5,mark (S i) v=2+c v)
   (pairs:∀u v,G.Adj u v → ∑i:Fin 5,mark (S i) u*mark (S i) v ≤ c u*mark O v+mark O u*c v):
   (∑i:Fin 5,((S i).card:ℚ))=2*(Fintype.card V:ℚ)+∑v:V,c v ∧
   (∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))≤ O.card*(∑v:V,c v):=by
   constructor
   · calc (∑i:Fin 5,((S i).card:ℚ))=∑i:Fin 5,∑v:V,mark (S i) v:=by simp_rw [sum_mark]
          _=∑v:V,∑i:Fin 5,mark (S i) v:=sum_comm
          _=2*(Fintype.card V:ℚ)+∑v:V,c v:=by simp_rw[sites];rw[sum_add_distrib];simp;ring
   · let E(i:Fin 5)(u v:V):ℚ:=if G.Adj u v then mark (S i) u*mark (S i) v else 0
     have h(u v:V):∑i:Fin 5,E i u v≤ c u*mark O v+mark O u*c v:=by
       by_cases e:G.Adj u v
       · simpa only[E,if_pos e]using pairs u v e
       · simp only[E,if_neg e,sum_const_zero]
         exact add_nonneg (mul_nonneg (c0 u) (by simp[mark];positivity)) (mul_nonneg (by simp[mark];positivity) (c0 v))
     have each(i:Fin 5):∑u:V,∑v:V,E i u v=2*((G.induce (S i:Set V)).edgeSet.ncard:ℚ):=partCount G (S i)
     have large:∑i:Fin 5,∑u:V,∑v:V,E i u v≤2*((O.card:ℚ)*(∑v:V,c v)):=by
       calc ∑i:Fin 5,∑u:V,∑v:V,E i u v=∑u:V,∑i:Fin 5,∑v:V,E i u v:=sum_comm
            _=∑u:V,∑v:V,∑i:Fin 5,E i u v:=sum_congr rfl fun u _=>sum_comm
            _≤∑u:V,∑v:V,(c u*mark O v+mark O u*c v):=sum_le_sum fun u _=>sum_le_sum fun v _=>h u v
            _=2*((O.card:ℚ)*(∑v:V,c v)):=by simp only[sum_add_distrib,←mul_sum,←sum_mul,sum_mark];ring
     simp_rw [each]at large
     rw[←mul_sum]at large
     linarith only[large]
  exact @chargeCount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slope15 {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(A:Finset V)
 (small:A.card≤ Fintype.card V/2)
 (good:100*((G.induce (A:Set V)).edgeSet.ncard:ℚ)+6*(Fintype.card V:ℚ)^2≤
 15*(Fintype.card V:ℚ)*A.card):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 let n:ℚ:=Fintype.card V;let a:ℚ:=A.card;let x:ℚ:=(G.induce (A:Set V)).edgeSet.ncard
 change 100*x+6*n^2≤15*n*a at good
 have n0:0≤ n:=by dsimp[n];positivity
 have x0:0≤ x:=by dsimp[x];positivity
 by_cases zero:n=0
 · have card:Fintype.card V=0:=by dsimp only[n]at zero;exact_mod_cast zero
   exact independentFloor G ∅ (by simp) (by simp[card])
 have np:0<n:=lt_of_le_of_ne n0 (Ne.symm zero)
 have mass:2*n≤5*a:=by by_contra! h;nlinarith only[mul_pos np (sub_pos.mpr h),good,x0]
 apply robustSparseSeed G tri A (by dsimp only[n,a]at mass;exact_mod_cast mass) small
 change x+a*(n/2-a)/2≤ n^2/50
 nlinarith only[good,sq_nonneg (5*a-2*n)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chooseOfTrial {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(S:Fin 5→Finset V)
 (large:∀i,Fintype.card V/2<(S i).card → 50*(G.induce (S i:Set V)).edgeSet.ncard≤(Fintype.card V)^2)
 (avg:100*(∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))+30*(Fintype.card V:ℚ)^2≤
 15*(Fintype.card V:ℚ)*(∑i:Fin 5,((S i).card:ℚ))):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 by_contra no
 have worse(i:Fin 5):15*(Fintype.card V:ℚ)*(S i).card<
      100*((G.induce (S i:Set V)).edgeSet.ncard:ℚ)+6*(Fintype.card V:ℚ)^2:=by
   by_contra! h
   by_cases small:(S i).card≤ Fintype.card V/2
   · exact no (slope15 G tri _ small h)
   have big:=lt_of_not_ge small
   obtain ⟨T,sub,sz⟩:=Finset.exists_subset_card_eq big.le
   have edges:=two_mul_induce G T
   have mono:(G.induce (T:Set V)).edgeSet.ncard≤(G.induce (S i:Set V)).edgeSet.ncard:=by
     have hp:=two_mul_induce G (S i)
     have term:∑v∈T,(T.filter (G.Adj v)).card≤∑v∈T,((S i).filter (G.Adj v)).card:=
       sum_le_sum fun v _=>card_le_card (filter_subset_filter _ sub)
     have zz:=sum_le_sum_of_subset_of_nonneg sub (f:=fun v=>((S i).filter (G.Adj v)).card) (by simp)
     omega
   exact no ⟨T,sz,(Nat.mul_le_mul_left 50 mono).trans (large i big)⟩
 have ss:=Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty (fun i _=>worse i)
 simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]at ss
 norm_num at ss
 linarith only[ss,avg]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem confined :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S O:Finset V) (_onlyO:∀u∈S,∀v∈S,G.Adj u v → u∈O ∧ v∈O), 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤(O.card:ℚ)^2 := by
  intro mark energy
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @OMA.R_Erdos128_erdos_128_R6.sum_mark
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R6.partCount
  have confined {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (S O:Finset V)(onlyO:∀u∈S,∀v∈S,G.Adj u v → u∈O ∧ v∈O):
   2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤(O.card:ℚ)^2:=by
   have point(u v:V):(if G.Adj u v then mark S u*mark S v else 0)≤ mark O u*mark O v:=by
     by_cases e:G.Adj u v
     · by_cases us:u∈S
       · by_cases vs:v∈S
         · obtain ⟨uo,vo⟩:=onlyO u us v vs e;simp[e,mark,us,vs,uo,vo]
         · simp [e,mark,vs];positivity
       · simp [e,mark,us];positivity
     · simp [e,mark];positivity
   calc 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)=energy G (mark S) (mark S):=(partCount G S).symm
        _≤ ∑u:V,∑v:V,mark O u*mark O v:=sum_le_sum fun u _=>sum_le_sum fun v _=>point u v
        _=(O.card:ℚ)^2:=by simp only[←mul_sum,←sum_mul,sum_mark];ring
  exact @confined

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maskTransfer :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5→Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint(a b:(Fin 5→Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5→Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let pentSlots(m:(Fin 5→Bool)):ℕ:=∑i:Fin 5,if pentKeep m i then 1 else 0;
  let pentCharge(m:(Fin 5→Bool)):ℕ:=pentSlots m-2;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (m:V→(Fin 5→Bool)) (O:Finset V) (_bound:20*O.card≤3*Fintype.card V) (_ok:∀v,pentLegal (m v)=true) (_compat:∀u v,G.Adj u v→pentDisjoint (m u) (m v)=true) (_forbidCore:∀u v,G.Adj u v→u∉O→∀i,pentKeep (m u) i=true→pentKeep (m v) i=false), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark pentCycle pentLegal pentDisjoint pentKeep pentSlots pentCharge
  have legalCount : ∀m:(Fin 5→Bool),pentLegal m=true→pentSlots m=2+pentCharge m := @OMA.R_Erdos128_erdos_128_R6.legalCount
  have commonCount : ∀a b:(Fin 5→Bool),pentLegal a=true→pentLegal b=true→pentDisjoint a b=true→
     (∑i:Fin 5,if pentKeep a i && pentKeep b i then 1 else 0)≤ pentCharge a+pentCharge b := @OMA.R_Erdos128_erdos_128_R6.commonCount
  have chargeCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Fin 5→Finset V) (O:Finset V) (c:V→ℚ) (_c0:∀v,0≤ c v) (_sites:∀v,∑i:Fin 5,mark (S i) v=2+c v) (_pairs:∀u v,G.Adj u v → ∑i:Fin 5,mark (S i) u*mark (S i) v ≤ c u*mark O v+mark O u*c v), (∑i:Fin 5,((S i).card:ℚ))=2*(Fintype.card V:ℚ)+∑v:V,c v ∧
     (∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))≤ O.card*(∑v:V,c v) := @OMA.R_Erdos128_erdos_128_R6.chargeCount
  have chooseOfTrial : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (S:Fin 5→Finset V) (_large:∀i,Fintype.card V/2<(S i).card → 50*(G.induce (S i:Set V)).edgeSet.ncard≤(Fintype.card V)^2) (_avg:100*(∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))+30*(Fintype.card V:ℚ)^2≤
     15*(Fintype.card V:ℚ)*(∑i:Fin 5,((S i).card:ℚ))), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R6.chooseOfTrial
  have confined : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S O:Finset V) (_onlyO:∀u∈S,∀v∈S,G.Adj u v → u∈O ∧ v∈O), 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤(O.card:ℚ)^2 := @OMA.R_Erdos128_erdos_128_R6.confined
  have maskTransfer {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)
   (m:V→(Fin 5→Bool))(O:Finset V)(bound:20*O.card≤3*Fintype.card V)
   (ok:∀v,pentLegal (m v)=true)(compat:∀u v,G.Adj u v→pentDisjoint (m u) (m v)=true)
   (forbidCore:∀u v,G.Adj u v→u∉O→∀i,pentKeep (m u) i=true→pentKeep (m v) i=false):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let S(i:Fin 5):Finset V:=univ.filter fun v=>pentKeep (m v) i=true
   let c(v:V):ℚ:=pentCharge (m v)
   let n:ℚ:=Fintype.card V;let a:ℚ:=O.card
   have ratio:20*a≤3*n:=by dsimp[a,n];exact_mod_cast bound
   have a0:0≤ a:=by dsimp[a];positivity
   have n0:0≤ n:=by dsimp[n];positivity
   have cn(v:V):0≤ c v:=by dsimp[c];positivity
   have mk(i:Fin 5)(v:V):mark (S i) v=(((if pentKeep (m v) i then 1 else 0):ℕ):ℚ):=by
     by_cases h:pentKeep (m v) i=true <;>simp[mark,S,h]
   have card(v:V):∑i:Fin 5,mark (S i) v=2+c v:=by
     simp_rw[mk]
     change (∑i:Fin 5,(((if pentKeep (m v) i then 1 else 0):ℕ):ℚ))=2+(pentCharge (m v):ℚ)
     exact_mod_cast legalCount (m v) (ok v)
   have none(u v:V)(ed:G.Adj u v)(uo:u∉O)(i:Fin 5):mark (S i) u*mark (S i) v=0:=by
     by_cases ku:pentKeep (m u) i=true
     · simp [mk,forbidCore u v ed uo i ku]
     · simp [mk,ku]
   have point(u v:V)(ed:G.Adj u v):∑i:Fin 5,mark (S i) u*mark (S i) v ≤ c u*mark O v+mark O u*c v:=by
     by_cases uo:u∈O
     · by_cases vo:v∈O
       · simp only[mark,if_pos uo,if_pos vo,mul_one,one_mul]
         have hr:=commonCount (m u) (m v) (ok u) (ok v) (compat u v ed)
         have eq(i:Fin 5):mark (S i) u*mark (S i) v=
             (((if pentKeep (m u) i && pentKeep (m v) i then 1 else 0):ℕ):ℚ):=by
           by_cases h:pentKeep (m u) i=true <;>by_cases h':pentKeep (m v) i=true <;>simp[mk,h,h']
         change (∑i:Fin 5,mark (S i) u*mark (S i) v)≤ c u+c v
         simp_rw[eq];dsimp only[c];exact_mod_cast hr
       · have nz(i:Fin 5):mark (S i) u*mark (S i) v=0:=by rw[mul_comm];exact none v u ed.symm vo i
         simp_rw[nz];simp only[sum_const_zero,mark,if_pos uo,if_neg vo,mul_zero,one_mul,zero_add];exact cn v
     · simp_rw[none u v ed uo];simp only[sum_const_zero]
       exact add_nonneg (mul_nonneg (cn u) (by unfold mark;split <;>norm_num)) (mul_nonneg (by unfold mark;split <;>norm_num) (cn v))
   have ⟨mass,cost⟩:=chargeCount G S O c cn card point
   refine chooseOfTrial G tri S ?_ ?_
   · intro i _
     have conf:2*((G.induce (S i:Set V)).edgeSet.ncard:ℚ)≤ a^2:=by
       apply confined G (S i) O
       intro u hu v hv ed
       have ku:pentKeep (m u) i=true:=(mem_filter.mp hu).2
       have kv:pentKeep (m v) i=true:=(mem_filter.mp hv).2
       constructor
       · by_contra uno;have zz:=forbidCore u v ed uno i ku;rw[kv]at zz;contradiction
       · by_contra vno;have zz:=forbidCore v u ed.symm vno i kv;rw[ku]at zz;contradiction
     have sq:0≤(3*n-20*a)*(3*n+20*a):=mul_nonneg (sub_nonneg.mpr ratio) (by positivity)
     have h:50*((G.induce (S i:Set V)).edgeSet.ncard:ℚ)≤ n^2:=by nlinarith only[sq,conf,sq_nonneg n]
     dsimp only[n]at h;exact_mod_cast h
   · change 100*(∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))+30*n^2≤15*n*(∑i:Fin 5,((S i).card:ℚ))
     change (∑i:Fin 5,((S i).card:ℚ))=2*n+∑v:V,c v at mass
     change (∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))≤ a*(∑v:V,c v) at cost
     have cs:0≤∑v:V,c v:=sum_nonneg fun v _=>cn v
     rw[mass];nlinarith only[cost,mul_nonneg (sub_nonneg.mpr ratio) cs]
  exact @maskTransfer

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hostPentagonFifteen :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5→Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint(a b:(Fin 5→Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5→Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  ∀ {V W:Type} [Fintype V] (G:SimpleGraph V) (H:SimpleGraph W) (_tri:G.CliqueFree 3) (_th:H.CliqueFree 3) (f:G →g H) (core:Fin 5→W) (_cy:∀i j,H.Adj (core i) (core j) ↔ pentCycle i j=true) (O:Finset V) (_small:20*O.card≤3*Fintype.card V) (_inside:∀v,v∉O→∃j,f v=core j), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro pentCycle pentLegal pentDisjoint pentKeep
  have ownCore : ∀j i:Fin 5,pentKeep (pentCycle j) i=true→pentCycle i j=true := @OMA.R_Erdos128_erdos_128_R6.ownCore
  have selectedNoHit : ∀m:(Fin 5→Bool),∀i j:Fin 5,pentKeep m i=true→pentCycle i j=true→m j=false := @OMA.R_Erdos128_erdos_128_R6.selectedNoHit
  have maskTransfer : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (m:V→(Fin 5→Bool)) (O:Finset V) (_bound:20*O.card≤3*Fintype.card V) (_ok:∀v,pentLegal (m v)=true) (_compat:∀u v,G.Adj u v→pentDisjoint (m u) (m v)=true) (_forbidCore:∀u v,G.Adj u v→u∉O→∀i,pentKeep (m u) i=true→pentKeep (m v) i=false), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R6.maskTransfer
  have hostPentagonFifteen {V W:Type}[Fintype V](G:SimpleGraph V)(H:SimpleGraph W)
   (tri:G.CliqueFree 3)(th:H.CliqueFree 3)(f:G →g H)(core:Fin 5→W)
   (cy:∀i j,H.Adj (core i) (core j) ↔ pentCycle i j=true)(O:Finset V)
   (small:20*O.card≤3*Fintype.card V)(inside:∀v,v∉O→∃j,f v=core j):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let m(v:V)(i:Fin 5):Bool:=decide (H.Adj (f v) (core i))
   apply maskTransfer G tri m O small
   · intro v;apply decide_eq_true;intro i j hi hj
     have h1:H.Adj (f v) (core i):=of_decide_eq_true hi
     have h2:H.Adj (f v) (core j):=of_decide_eq_true hj
     by_cases ed:pentCycle i j=true
     · exact False.elim (th {f v,core i,core j} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1,h2,(cy i j).mpr ed⟩))
     · simpa using ed
   · intro u v ed;apply decide_eq_true;intro i hi
     have h1:H.Adj (f u) (core i):=of_decide_eq_true hi
     have h2:¬H.Adj (f v) (core i):=fun h=>th {f u,f v,core i} (SimpleGraph.is3Clique_triple_iff.mpr ⟨f.map_rel ed,h1,h⟩)
     simp[m,h2]
   · intro u v ed out i good
     obtain ⟨j,hj⟩:=inside u out
     have he:m u=pentCycle j:=by
       funext k;by_cases e:H.Adj (core j) (core k)
       · simp[m,hj,e,(cy j k).mp e]
       · have z:pentCycle j k=false:=by simpa using (fun t=>(e ((cy j k).mpr t)):¬pentCycle j k=true)
         simp[m,hj,e,z]
     have sel:=ownCore j i (he ▸ good)
     have h1:H.Adj (f v) (core j):=hj ▸ (f.map_rel ed).symm
     have hit:m v j=true:=decide_eq_true h1
     by_cases kv:pentKeep (m v) i=true
     · have no:=selectedNoHit (m v) i j kv sel;rw[hit]at no;contradiction
     · simpa using kv
  exact @hostPentagonFifteen


end OMA.R_Erdos128_erdos_128_R6

/- Exact merged R6.H1 helper proof and credits above. -/
namespace SparseCore40
open Finset
open scoped Classical
open OMA.R_Erdos128_erdos_128_R6

def near (i j : Fin 5) : Prop :=
  (((i.val+1)%5 == j.val || (j.val+1)%5 == i.val) = true)

variable {V : Type} [Fintype V]

noncomputable def cls (f : V → Fin 5) (O : Finset V) (i : Fin 5) : Finset V :=
  univ.filter fun v => v ∉ O ∧ f v = i

def goal (G : SimpleGraph V) : Prop :=
  ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
    50 * (G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/reductions/Erdos128.erdos_128.R6.lean#L951-L970 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/reductions/Erdos128.erdos_128.R6.lean#L1104-L1123 (via LTS Wiki)
-- Uses the merged Erdos128.erdos_128.R6 lemmas independentFloor, slope15,
-- and two_mul_induce (the induced-edge count credited there to @ashnewmanjones).
theorem clsBound (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (O : Finset V) (f : V → Fin 5) (small : 40 * O.card ≤ Fintype.card V)
    (ok : ∀ u v : V, u ∉ O → G.Adj u v → near (f u) (f v))
    (bad : ¬ goal G) (i : Fin 5) :
    40 * (cls f O i).card ≤ 9 * Fintype.card V := by
  classical
  -- The three nonadjacent pairs below cover all five classes, counting i twice.
  let J (x y : Fin 5) := univ.filter fun v : V => v ∉ O ∧ (f v = x ∨ f v = y)
  have pair (x y : Fin 5)
      (sep : ∀ a b : Fin 5, (a = x ∨ a = y) → (b = x ∨ b = y) → ¬ near a b) :
      5 * (J x y).card ≤ 2 * Fintype.card V := by
    have ind : ∀ u ∈ J x y, ∀ v ∈ J x y, ¬ G.Adj u v := by
      intro u hu v hv huv
      obtain ⟨ho, hx⟩ := (mem_filter.mp hu).2
      exact sep (f u) (f v) hx (mem_filter.mp hv).2.2 (ok u v ho huv)
    by_contra! h
    apply bad
    by_cases hb : Fintype.card V / 2 ≤ (J x y).card
    · exact independentFloor G _ ind hb
    have hz : (G.induce (J x y : Set V)).edgeSet.ncard = 0 := by
      have hc := two_mul_induce G (J x y)
      have he : (∑ u ∈ J x y, ((J x y).filter (G.Adj u)).card) = 0 := by
        refine sum_eq_zero fun u hu => card_eq_zero.mpr ?_
        exact filter_eq_empty_iff.mpr fun _ hv => ind u hu _ hv
      omega
    apply slope15 G tri (J x y) (by omega)
    rw [hz, Nat.cast_zero]
    have rat : 2 * (Fintype.card V : ℚ) < 5 * ((J x y).card : ℚ) := by
      exact_mod_cast h
    nlinarith only [mul_le_mul_of_nonneg_left rat.le (show (0 : ℚ) ≤ Fintype.card V by positivity)]
  have sep1 : ∀ i a b : Fin 5, (a = i ∨ a = i + 2) → (b = i ∨ b = i + 2) → ¬ near a b := by
    unfold near
    decide +kernel
  have sep2 : ∀ i a b : Fin 5, (a = i ∨ a = i + 3) → (b = i ∨ b = i + 3) → ¬ near a b := by
    unfold near
    decide +kernel
  have sep3 : ∀ i a b : Fin 5, (a = i + 1 ∨ a = i + 4) → (b = i + 1 ∨ b = i + 4) → ¬ near a b := by
    unfold near
    decide +kernel
  have h1 := pair _ _ (sep1 i)
  have h2 := pair _ _ (sep2 i)
  have h3 := pair _ _ (sep3 i)
  have cv : ∀ i j : Fin 5,
      1 + (if j = i then 1 else 0 : ℕ) =
        (if j = i ∨ j = i + 2 then 1 else 0) +
        (if j = i ∨ j = i + 3 then 1 else 0) +
        (if j = i + 1 ∨ j = i + 4 then 1 else 0) := by
    decide +kernel
  have point (v : V) :
      1 + (if v ∈ cls f O i then 1 else 0 : ℕ) =
        (if v ∈ O then 1 else 0) +
        (if v ∈ J i (i + 2) then 1 else 0) +
        (if v ∈ J i (i + 3) then 1 else 0) +
        (if v ∈ J (i + 1) (i + 4) then 1 else 0) := by
    by_cases hv : v ∈ O
    · simp [J, cls, hv]
    · simpa [J, cls, hv] using cv i (f v)
  have card (S : Finset V) : (∑ v : V, if v ∈ S then 1 else 0 : ℕ) = S.card := by simp
  have hsum := Finset.sum_congr (rfl : (univ : Finset V) = univ) (fun v _ => point v)
  simp only [sum_add_distrib, card, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, mul_one] at hsum
  omega

namespace TrialCount

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/reductions/Erdos128.erdos_128.R6.lean#L28-L48 (via LTS Wiki)
-- The imported two_mul_induce is from @damred's PR #379378, crediting @ashnewmanjones.
/-- If the two directions together pay at least n on each edge, the total
payment on ordered pairs is at least n times the number of edges. -/
private lemma edgeCharge (G : SimpleGraph V) (S : Finset V) (n : ℕ) (F : V → V → ℕ)
    (pay : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → n ≤ F u v + F v u) :
    (G.induce (S : Set V)).edgeSet.ncard * n ≤ ∑ u ∈ S, ∑ v ∈ S, F u v := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  calc
    _ = (∑ u ∈ S, (S.filter (G.Adj u)).card) * n := by
      rw [← mul_assoc, two_mul_induce]
    _ = ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then n else 0 := by
      rw [sum_mul]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
    _ ≤ ∑ u ∈ S, ∑ v ∈ S, (F u v + F v u) := by
      refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
      split
      · exact pay u hu v hv ‹_›
      · exact Nat.zero_le _
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun u v => F v u), two_mul]

omit [Fintype V] in
/-- A constant payment from each selected row can touch at most its
prescribed number of columns, even if the column set extends beyond S. -/
private lemma rowCharge (S A : Finset V) (T : V → Finset V) (P : V → ℕ) (ha : A ⊆ S) :
    (∑ u ∈ S, ∑ v ∈ S, if u ∈ A ∧ v ∈ T u then P u else 0) ≤
      ∑ u ∈ A, (T u).card * P u := by
  calc
    _ ≤ ∑ u ∈ S, if u ∈ A then (T u).card * P u else 0 := by
      refine sum_le_sum fun u _ => ?_
      by_cases hu : u ∈ A
      · simp only [hu, true_and, if_true, ← sum_filter, filter_mem_eq_inter, sum_const,
          smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card inter_subset_right)
      · simp [hu]
    _ = _ := by rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr ha]

end TrialCount

/-- Each end of a base edge pays its deficit. An extra vertex pays in
full for edges to outsiders and to its eligible core neighbors. -/
theorem trialBound (G : SimpleGraph V) (B E O : Finset V) (P D : V → ℕ)
    (small : 40 * O.card ≤ Fintype.card V) (sub : E ⊆ O)
    (base : ∀ u ∈ B, ∀ v ∈ B, G.Adj u v →
      u ∈ O ∧ v ∈ O ∧ Fintype.card V ≤ P u + P v)
    (extra : ∀ u ∈ E, ((B \ O).filter fun v => G.Adj u v).card ≤ D u) :
    40 * (G.induce ((B ∪ E : Finset V) : Set V)).edgeSet.ncard ≤
      (∑ u ∈ B ∩ O, P u) + ∑ u ∈ E, (40 * D u + Fintype.card V) := by
  rcases isEmpty_or_nonempty V with hv | hv
  · have h0 : B ∪ E = ∅ := by ext v; exact (hv.false v).elim
    have hz := two_mul_induce G (B ∪ E)
    rw [h0, sum_empty] at hz
    rw [h0]
    omega
  let n := Fintype.card V
  let S := B ∪ E
  let N (u : V) := ((B \ O).filter fun v => G.Adj u v) ∪ O
  let F (u v : V) := if u ∈ B ∩ O ∧ v ∈ O then P u else 0
  let R (u v : V) := if u ∈ E ∧ v ∈ N u then n else 0
  have cover (u v : V) (hu : u ∈ E) (hv : v ∈ S) (e : G.Adj u v) : R u v = n := by
    have hin : v ∈ N u := by
      by_cases h : v ∈ O
      · exact mem_union_right _ h
      · have hb := (mem_union.mp hv).resolve_right (fun he => h (sub he))
        exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb, h⟩, e⟩)
    exact if_pos ⟨hu, hin⟩
  have charged := TrialCount.edgeCharge G S n (fun u v => F u v + R u v) (by
    intro u hu v hv e
    rcases mem_union.mp hu with ub | ue
    · rcases mem_union.mp hv with vb | ve
      · obtain ⟨uo, vo, h⟩ := base u ub v vb e
        have h₁ : F u v = P u := if_pos ⟨mem_inter.mpr ⟨ub, uo⟩, vo⟩
        have h₂ : F v u = P v := if_pos ⟨mem_inter.mpr ⟨vb, vo⟩, uo⟩
        change n ≤ P u + P v at h
        omega
      · rw [cover v u ve hu e.symm]
        omega
    · rw [cover u v ue hv e]
      omega)
  simp only [sum_add_distrib] at charged
  have first : (∑ u ∈ S, ∑ v ∈ S, F u v) ≤ ∑ u ∈ B ∩ O, O.card * P u :=
    TrialCount.rowCharge S (B ∩ O) (fun _ => O) P
      (fun _ h => mem_union_left _ (mem_inter.mp h).1)
  have second : (∑ u ∈ S, ∑ v ∈ S, R u v) ≤ ∑ u ∈ E, (N u).card * n :=
    TrialCount.rowCharge S E N (fun _ => n) (fun _ h => mem_union_right _ h)
  have hb : 40 * (∑ u ∈ B ∩ O, O.card * P u) ≤ (∑ u ∈ B ∩ O, P u) * n := by
    rw [← mul_sum, ← mul_assoc, mul_comm _ n]
    exact Nat.mul_le_mul_right _ small
  have he : 40 * (∑ u ∈ E, (N u).card * n) ≤ (∑ u ∈ E, (40 * D u + n)) * n := by
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun u hu => ?_
    have hc : (N u).card ≤ D u + O.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (extra u hu) _)
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    change 40 * O.card ≤ n at small
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n from Fintype.card_pos_iff.mpr hv)
  rw [mul_assoc, add_mul]
  exact (Nat.mul_le_mul_left 40 (charged.trans (Nat.add_le_add first second))).trans
    (by rw [mul_add]; exact Nat.add_le_add hb he)

/-- Every independent set of labels in the pentagon has a common neighbour. -/
private theorem mask_has_neighbour :
    ∀ m : Fin 5 → Bool, (∀ i j, m i = true → m j = true → ¬ near i j) →
      ∃ k, ∀ i, m i = true → near i k := by
  unfold near
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/reductions/Erdos128.erdos_128.R6.lean#L1258-L1301 (via LTS Wiki)
/-- Extend the labels so that each edge with an endpoint in the core respects the pentagon.
The mask records which classes contain a neighbour, adapting the triangle test in
`hostPentagonFifteen` from reduction R6. There can be empty classes. -/
theorem extendCore (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (C : V → Option (Fin 5)) (O : Finset V)
    (out : ∀ v, v ∈ O ↔ C v = none)
    (edge : ∀ u v i j, C u = some i → C v = some j → (G.Adj u v ↔ near i j)) :
    ∃ f : V → Fin 5, (∀ u i, C u = some i → f u = i) ∧
      ∀ u v : V, u ∉ O → G.Adj u v → near (f u) (f v) := by
  have labels : ∀ v : V, ∃ k : Fin 5, (∀ i, C v = some i → k = i) ∧
      ∀ u i, C u = some i → G.Adj u v → near i k := by
    intro v
    by_cases core : ∃ j, C v = some j
    · obtain ⟨j, hj⟩ := core
      exact ⟨j, fun i hi ↦ Option.some.inj (hj.symm.trans hi),
        fun u i hi huv ↦ (edge u v i j hi hj).mp huv⟩
    let m : Fin 5 → Bool := fun i ↦ decide (∃ u, C u = some i ∧ G.Adj u v)
    have independent : ∀ i j, m i = true → m j = true → ¬ near i j := by
      intro i j hi hj hij
      obtain ⟨u, hu, huv⟩ := of_decide_eq_true hi
      obtain ⟨w, hw, hwv⟩ := of_decide_eq_true hj
      exact tri {u, w, v} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(edge u w i j hu hw).mpr hij, huv, hwv⟩)
    obtain ⟨k, hk⟩ := mask_has_neighbour m independent
    refine ⟨k, fun i hi ↦ (core ⟨i, hi⟩).elim, ?_⟩
    intro u i hi huv
    exact hk i (decide_eq_true ⟨u, hi, huv⟩)
  choose f hf using labels
  refine ⟨f, fun u i hi ↦ (hf u).1 i hi, ?_⟩
  intro u v hu huv
  cases he : C u with
  | none => exact (hu ((out u).mpr he)).elim
  | some i =>
    rw [(hf u).1 i he]
    exact (hf v).2 u i he huv

namespace Trials

/-- Common neighbour of nonadjacent distinct pentagon vertices. -/
def middle (i x : Fin 5) : Fin 5 := ⟨(3 * (i.val + x.val)) % 5, by omega⟩

def spare (i x : Fin 5) : Prop := i ≠ x ∧ ¬ near i x

local instance (i j : Fin 5) : Decidable (near i j) := by unfold near; infer_instance
local instance (i j : Fin 5) : Decidable (spare i j) := by unfold spare; infer_instance

lemma triangle : ∀ i j k : Fin 5, near i j → near i k → ¬near j k := by decide +kernel

lemma uniqueMiddle : ∀ i x j : Fin 5, spare i x → near i j → near j x →
    j = middle i x := by decide +kernel

lemma twice : ∀ x : Fin 5, (univ.filter (fun i : Fin 5 => near i x)).card = 2 := by
  decide +kernel

/-- Index the extra trials by the base slots whose degree deficits fund them. -/
lemma remap (x : Fin 5) (g : Fin 5 → ℕ) :
    (∑ i : Fin 5, if spare i x then g (middle i x) else 0) =
      ∑ j : Fin 5, if near j x then g j else 0 := by
  rw [← sum_filter, ← sum_filter]
  apply sum_bij (fun i _ => middle i x)
  · have h : ∀ i x, spare i x → near (middle i x) x := by decide +kernel
    exact fun i hi => mem_filter.mpr ⟨mem_univ _, h i x (mem_filter.mp hi).2⟩
  · have h : ∀ i j x, spare i x → spare j x → middle i x = middle j x → i = j := by
      decide +kernel
    exact fun i hi j hj => h i j x (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · have h : ∀ j x, near j x → ∃ i, spare i x ∧ middle i x = j := by decide +kernel
    intro j hj
    obtain ⟨i, hi, hij⟩ := h j x (mem_filter.mp hj).2
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, hij⟩
  · exact fun _ _ => rfl

noncomputable def start (f : V → Fin 5) (i : Fin 5) : Finset V :=
  univ.filter fun v => near i (f v)

noncomputable def deg (G : SimpleGraph V) (O : Finset V) (f : V → Fin 5)
    (i : Fin 5) (v : V) : ℕ :=
  ((cls f O i).filter (G.Adj v)).card

/-- Forty times the positive part of n/8 minus the degree into the specified class. -/
def charge (n : ℕ) (d : Fin 5 → V → ℕ) (i : Fin 5) (v : V) : ℕ :=
  5*n - 40*d i v

noncomputable def bonuses (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ)
    (i : Fin 5) : Finset V :=
  O.filter fun v => spare i (f v) ∧ 40*d (middle i (f v)) v ≤ 5*Fintype.card V

lemma addSub (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ) (i : Fin 5) :
    bonuses O f d i ⊆ O := filter_subset _ _

lemma noOverlap (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ) (i : Fin 5) :
    Disjoint (start f i) (bonuses O f d i) := by
  exact disjoint_left.mpr fun _ h k => (mem_filter.mp k).2.1.2 (mem_filter.mp h).2

lemma countBase (f : V → Fin 5) :
    ∑ i : Fin 5, (start f i).card = 2 * Fintype.card V := by
  calc
    _ = ∑ i : Fin 5, ∑ v : V, if near i (f v) then 1 else (0:ℕ) := by
      simp [start]
    _ = ∑ v : V, (univ.filter fun i => near i (f v)).card := by
      rw [sum_comm]
      simp
    _ = _ := by simp [twice, mul_comm]

lemma chargeAggregate (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ) :
    (∑ i : Fin 5, ∑ v ∈ start f i ∩ O, charge (Fintype.card V) d i v) =
      ∑ i : Fin 5, ∑ v ∈ bonuses O f d i,
        charge (Fintype.card V) d (middle i (f v)) v := by
  have split (i : Fin 5) : start f i ∩ O = O.filter fun v => near i (f v) := by
    ext v
    simp [start, and_comm]
  simp only [split, bonuses, sum_filter]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← remap (f v) (fun j => charge (Fintype.card V) d j v)]
  refine sum_congr rfl fun i _ => ?_
  by_cases hs : spare i (f v)
  · by_cases he : 40*d (middle i (f v)) v ≤ 5*Fintype.card V
    · simp [hs, he]
    · simp [hs, he, charge, Nat.sub_eq_zero_of_le (le_of_not_ge he)]
  · simp [hs]

lemma payExtras (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ) (i : Fin 5) :
    (∑ v ∈ bonuses O f d i, charge (Fintype.card V) d (middle i (f v)) v) +
      (∑ v ∈ bonuses O f d i, (40 * d (middle i (f v)) v + Fintype.card V)) =
        6 * Fintype.card V * (bonuses O f d i).card := by
  rw [← sum_add_distrib]
  calc
    _ = ∑ _v ∈ bonuses O f d i, 6 * Fintype.card V := by
      refine sum_congr rfl fun v hv => ?_
      have h : 40*d (middle i (f v)) v ≤ 5*Fintype.card V := (mem_filter.mp hv).2.2
      unfold charge
      omega
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Any edge in the base trial must be wholly outside the core. Neighbourhoods
of adjacent vertices are disjoint, so that their joint degree into class i is
at most 9n/40, leaving a total deficit of at least n/40. -/
lemma basePair (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (O : Finset V) (f : V → Fin 5)
    (ok : ∀ u v : V, u ∉ O → G.Adj u v → near (f u) (f v))
    (i : Fin 5) (bound : 40*(cls f O i).card ≤ 9*Fintype.card V)
    (u : V) (hu : u ∈ start f i) (v : V) (hv : v ∈ start f i) (adj : G.Adj u v) :
    u ∈ O ∧ v ∈ O ∧ Fintype.card V ≤ charge (Fintype.card V) (deg G O f) i u +
      charge (Fintype.card V) (deg G O f) i v := by
  have hn := (mem_filter.mp hu).2
  have hm := (mem_filter.mp hv).2
  refine ⟨by_contra fun h => triangle i _ _ hn hm (ok u v h adj),
    by_contra fun h => triangle i _ _ hm hn (ok v u h adj.symm), ?_⟩
  have dis : Disjoint ((cls f O i).filter (G.Adj u)) ((cls f O i).filter (G.Adj v)) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    exact tri {u,v,z} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨adj, (mem_filter.mp hz).2, (mem_filter.mp hz').2⟩)
  have h : deg G O f i u + deg G O f i v ≤ (cls f O i).card := by
    unfold deg
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  unfold charge
  omega

/-- A bonus vertex has at most one potential neighbouring core class. -/
lemma bonusDegree (G : SimpleGraph V) (O : Finset V) (f : V → Fin 5)
    (ok : ∀ u v : V, u ∉ O → G.Adj u v → near (f u) (f v))
    (i : Fin 5) (u : V) (hu : u ∈ bonuses O f (deg G O f) i) :
    ((start f i \ O).filter (G.Adj u)).card ≤ deg G O f (middle i (f u)) u := by
  apply card_le_card
  intro v hv
  obtain ⟨hvb, huv⟩ := mem_filter.mp hv
  obtain ⟨hs, hvo⟩ := mem_sdiff.mp hvb
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvo, uniqueMiddle i _ _
    (mem_filter.mp hu).2.1 (mem_filter.mp hs).2 (ok v u hvo huv.symm)⟩, huv⟩

noncomputable def trial (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ)
    (i : Fin 5) : Finset V :=
  start f i ∪ bonuses O f d i

noncomputable def fee (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ)
    (i : Fin 5) : ℕ :=
  (∑ v ∈ start f i ∩ O, charge (Fintype.card V) d i v) +
    ∑ v ∈ bonuses O f d i, (40 * d (middle i (f v)) v + Fintype.card V)

lemma feeBound (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ)
    (i : Fin 5) : fee O f d i ≤ O.card * (11 * Fintype.card V) := by
  rw [show 11 * Fintype.card V = 5 * Fintype.card V + 6 * Fintype.card V by omega, mul_add]
  refine Nat.add_le_add ?_ ?_
  · calc
      _ ≤ ∑ _v ∈ start f i ∩ O, 5 * Fintype.card V :=
        sum_le_sum fun _ _ => Nat.sub_le _ _
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card inter_subset_right)
  · calc
      _ ≤ ∑ _v ∈ bonuses O f d i, 6 * Fintype.card V := by
        refine sum_le_sum fun v hv => ?_
        have h : 40*d (middle i (f v)) v ≤ 5*Fintype.card V := (mem_filter.mp hv).2.2
        omega
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card (addSub O f d i))

lemma feeTotal (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ) :
    (∑ i : Fin 5, fee O f d i) =
      6 * Fintype.card V * ∑ i : Fin 5, (bonuses O f d i).card := by
  unfold fee
  rw [sum_add_distrib, chargeAggregate, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun i _ => payExtras O f d i

lemma trialTotal (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ) :
    ∑ i : Fin 5, (trial O f d i).card =
      2 * Fintype.card V + ∑ i : Fin 5, (bonuses O f d i).card := by
  simp only [trial, card_union_of_disjoint (noOverlap O f d _), sum_add_distrib, countBase]

lemma cost (G : SimpleGraph V) (tri : G.CliqueFree 3) (O : Finset V) (f : V → Fin 5)
    (small : 40 * O.card ≤ Fintype.card V)
    (ok : ∀ u v : V, u ∉ O → G.Adj u v → near (f u) (f v))
    (bad : ¬ goal G) (i : Fin 5) :
    40 * (G.induce (trial O f (deg G O f) i : Set V)).edgeSet.ncard ≤
      fee O f (deg G O f) i := by
  exact trialBound G (start f i) (bonuses O f (deg G O f) i) O
    (charge (Fintype.card V) (deg G O f) i) (fun v => deg G O f (middle i (f v)) v)
    small (addSub _ _ _ _) (basePair G tri O f ok i (clsBound G tri O f small ok bad i))
    (bonusDegree G O f ok i)

end Trials

open Trials

-- We use @damred's chooseOfTrial (LTS Wiki, R6, lines 1125–1152).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/reductions/Erdos128.erdos_128.R6.lean#L1125-L1152 (via LTS Wiki)
/-- Five weighted trials give a sparse half whenever all edges touching a
core vertex respect pentagon labels and each core class has size ≤ 9n/40,
or the independent set estimate already supplies the sparse half. -/
theorem sparseFromLabels (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (O : Finset V) (f : V → Fin 5) (small : 40 * O.card ≤ Fintype.card V)
    (ok : ∀ u v : V, u ∉ O → G.Adj u v → near (f u) (f v)) : goal G := by
  by_contra bad
  let d := deg G O f
  let n := Fintype.card V
  let S := trial O f d
  let e (i : Fin 5) := (G.induce (S i : Set V)).edgeSet.ncard
  have point (i : Fin 5) : 40 * e i ≤ fee O f d i := cost G tri O f small ok bad i
  apply bad
  refine chooseOfTrial G tri S ?_ ?_
  · intro i _
    change 50 * e i ≤ n^2
    have he : 40 * e i ≤ O.card * (11*n) := (point i).trans (feeBound O f d i)
    have hs : 40 * O.card ≤ n := small
    nlinarith [Nat.mul_le_mul_right (11*n) hs]
  · let b (i : Fin 5) := (bonuses O f d i).card
    have total : 40 * (∑ i : Fin 5, e i) ≤ 6 * n * (∑ i : Fin 5, b i) := by
      rw [mul_sum]
      exact (sum_le_sum (fun i _ => point i)).trans_eq (feeTotal O f d)
    have size : ∑ i : Fin 5, (S i).card = 2 * n + ∑ i : Fin 5, b i :=
      trialTotal O f d
    have totalQ : (40:ℚ) * (∑ i : Fin 5, (e i : ℚ)) ≤
        6 * (n:ℚ) * (∑ i : Fin 5, (b i : ℚ)) := by exact_mod_cast total
    have sizeQ : (∑ i : Fin 5, ((S i).card : ℚ)) =
        2 * (n:ℚ) + ∑ i : Fin 5, (b i : ℚ) := by exact_mod_cast size
    change 100 * (∑ i : Fin 5, (e i : ℚ)) + 30 * (n:ℚ)^2 ≤
      15 * (n:ℚ) * (∑ i : Fin 5, ((S i).card : ℚ))
    rw [sizeQ]
    linarith

/-- Deleting at most n/40 vertices to leave any blow-up of a pentagon suffices. -/
theorem sparseAfterDeletion (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (C : V → Option (Fin 5)) (O : Finset V) (small : 40 * O.card ≤ Fintype.card V)
    (out : ∀ v, v ∈ O ↔ C v = none)
    (edge : ∀ u v i j, C u = some i → C v = some j → (G.Adj u v ↔ near i j)) :
    goal G := by
  obtain ⟨f, _, ok⟩ := extendCore G tri C O out edge
  exact sparseFromLabels G tri O f small ok

end SparseCore40


set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 :=by
 intro w cap norm zero indep pent
 have core : ClebschPentagonLift29.CoreTheorem := by
  intro V inst G tri C O sm out edge
  exact SparseCore40.sparseAfterDeletion G tri C O sm out edge
 exact ClebschPentagonActual29.actual core w (fun i=>(cap i).1) norm pent
