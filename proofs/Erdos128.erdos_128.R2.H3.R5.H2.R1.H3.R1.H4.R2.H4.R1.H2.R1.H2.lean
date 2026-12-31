import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1
import Mathlib

-- Step Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R2.H4.R1.H2.R1.H2: hypothesis H2 of reduction Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R2.H4.R1.H2.R1
-- Credit: @huurou
-- Adapted packed-radix 12-site verification infrastructure from merged Chvatal-host certificate and sibling H1 proof:
-- Source: proofs/Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R2.H4.R1.H1.R1.H4.lean (@damred, @planet-poler-egion #402645, J. Nunez Gallego-Albertos)
-- Source: proofs/Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R2.H4.R1.H2.R1.H1.lean (@huurou)
/-
Exact 137-leaf certificate for region H2 (`path = [347, 1371]`) of the second weighted 12-site spectral host
(`TwelveRawB30`), combining pivot, thin, tangent, symmetric paired-shore, and C5-edit-defect
physical inequalities with signed 128-bit radix-packed RLT + SOS verification in Lean's kernel.
-/

namespace B2Child30_TwelveRawB30
abbrev Site:=Fin 12
abbrev Row:=Site→ Int
abbrev Mat:=Site→ Site→ Int
abbrev Arc:=Nat×Site
abbrev Code:=Int×Int
abbrev QTerm:=Nat×Nat×Nat×Nat
def radix:Int:=2^128
def pad:Int:=2^127-1
def row(a:Array Int):Row:=fun i=> a[i.val]?.getD 0
def get(B:List Row)(k:Nat):Row:=B[k]?.getD (fun _=>0)
def one:Row:=fun _=>1
def bit(m:Nat):Row:=fun i=> if m.testBit i.val then 1 else 0
def gRow(i:Site):Nat:=((#[3840,3712,3392,3264,2848,1232,556,298,149,83,47,31]:Array Nat)[i.val]?.getD 0)
def adj(i j:Site):Bool:=(gRow i).testBit j.val
def mat(i j:Site):Int:=if adj i j then 1 else 0
def sym(u v:Row):Mat:=fun i j=> u i*v j+u j*v i
def nbr(m:Nat)(j:Site):Row:=fun i=> if m.testBit i.val then mat j i else 0
def masked(m:Nat):Mat:=fun i j=> if m.testBit i.val && m.testBit j.val then mat i j else 0
def badPivot(p:Arc):Mat:=fun i j=>25*(2*masked p.1 i j+sym one (nbr p.1 p.2) i j-2*sym (bit p.1) (nbr p.1 p.2) i j)-2
def thin(m:Nat):Mat:=fun i j=>25*masked m i j-2*sym (bit m) (bit m) i j
def defectLabel(C:Site→ Fin 5)(i j:Site):Bool:=
 adj i j && !(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)
def colOf(c:Array Nat)(i:Site):Fin 5:=⟨(c.getD i.val 0)%5,Nat.mod_lt _ (by decide)⟩
def encFast:(n:Nat)→ Int→(Fin n→ Int)→ Int
 | 0,_,_=>0
 | n+1,b,f=> f 0+b*encFast n b (fun i=> f i.succ)
def matFast(f:Mat):Int:=encFast 12 (radix^12) (fun i=> encFast 12 radix (f i))
def vec(r:Row):Code:=(encFast 12 (radix^12) r,encFast 12 radix r)
def codeSym(a b:Code):Int:=a.1*b.2+b.1*a.2
def allDigits:(n:Nat)→ Int→(Int→ Bool)→ Int→ Bool
 | 0,_,_,_=> true
 | n+1,b,P,x=> P (x%b) && allDigits n b P (x/b)
end B2Child30_TwelveRawB30

namespace B2Child30_TwelveRawTermsB30
open B2Child30_TwelveRawB30
abbrev Term:=Nat×Nat×Nat×Nat
inductive Phys where
 | pivot (m : Nat) (i : Site)
 | thin (m : Nat)
 | tangent (a b t : Nat)
 | paired (m l : Nat) (t : Array Int)
 | defect (c : Array Nat)
 deriving DecidableEq

def cross (a b:Nat):Mat:=fun i j=> if (a.testBit i.val && b.testBit j.val)||(b.testBit i.val && a.testBit j.val) then mat i j else 0
def tangentMat(a b t:Nat):Mat:=fun i j=>(50-(t:Int))^2*cross a b i j-2*sym (bit b) (fun k=>50-2*(t:Int)+100*bit a k) i j
def pairedCrossSym(m l:Nat)(t:Row):Mat:=fun i j=>
 (if m.testBit i.val && l.testBit j.val then (t i)^2*mat i j else 0)+
 (if m.testBit j.val && l.testBit i.val then (t j)^2*mat j i else 0)
def pairedMat(m l:Nat)(t:Array Int):Mat:=
 let r:=4095 ^^^ (m ||| l)
 let tv:=row t
 fun i j=>10000*(masked l i j+masked r i j)+pairedCrossSym m l tv i j+pairedCrossSym m r (fun k=>100-tv k) i j-400
def defectMat(c:Array Nat):Mat:=fun i j=> if defectLabel (colOf c) i j then 999 else -1

def pmat:Phys→ Mat
 | .pivot m i=> badPivot (m,i)
 | .thin m=> thin m
 | .tangent a b t=> tangentMat a b t
 | .paired m l t=> pairedMat m l t
 | .defect c=> defectMat c

def source(B sq:List Row)(ps:List Phys)(kind a b:Nat):Mat:=
 if kind=0 then sym (get B a) (get B b)
 else if kind=1 then sym (get sq a) (get sq a)
 else pmat (ps[a]?.getD (.thin 0))

def valid(B sq:List Row)(ps:List Phys)(q:Term):Prop:=
 (q.1=0∧q.2.1< B.length∧q.2.2.1< B.length)∨(q.1=1∧q.2.1< sq.length)∨(q.1=2∧q.2.1< ps.length)
instance(B sq:List Row)(ps:List Phys)(q:Term):Decidable (valid B sq ps q):=by unfold valid;infer_instance

def rowOK(r:Row):Prop:=∀i,-101≤ r i∧r i≤101
instance(r:Row):Decidable (rowOK r):=by unfold rowOK;infer_instance

def physOK:Phys→ Prop
 | .tangent _ _ t=> t<50
 | .paired m l t=> m&&&l=0∧∀i:Site,0≤ row t i∧row t i≤100
 | _=> True
instance(p:Phys):Decidable (physOK p):=by cases p <;> unfold physOK <;> infer_instance

def codeSource(B sq:List Code)(ps:List Int)(kind a b:Nat):Int:=
 if kind=0 then codeSym (B[a]?.getD (0,0)) (B[b]?.getD (0,0))
 else if kind=1 then codeSym (sq[a]?.getD (0,0)) (sq[a]?.getD (0,0))
 else ps[a]?.getD 0

def packed(B sq:List Row)(ps:List Phys)(ts:List Term):Int:=
 let b:=B.map vec
 let s:=sq.map vec
 let p:=ps.map (fun q=> matFast (pmat q))
 (ts.map (fun q=>(q.2.2.2:Int)*codeSource b s p q.1 q.2.1 q.2.2.1)).sum

def entrySum(B sq:List Row)(ps:List Phys)(ts:List Term):Mat:=fun i j=>(ts.map fun q=>(q.2.2.2:Int)*source B sq ps q.1 q.2.1 q.2.2.1 i j).sum

def signCheck(B sq:List Row)(ps:List Phys)(ts:List Term):Bool:=
 allDigits 12 (radix^12) (fun r=> allDigits 12 radix (fun z=> decide (z≤ pad)) r) (packed B sq ps ts+matFast (fun _ _=> pad))

def boundOK(B sq:List Row)(ps:List Phys)(ts:List Term):Prop:=
 (∀r∈B,rowOK r)∧(∀r∈sq,rowOK r)∧(∀p∈ps,physOK p)∧(∀q∈ts,valid B sq ps q)∧
 ((ts.map fun q=>(q.2.2.2:Int)).sum)*25000≤ pad∧∃q∈ts,q.1=2∧0< q.2.2.2
instance(B sq:List Row)(ps:List Phys)(ts:List Term):Decidable (boundOK B sq ps ts):=by unfold boundOK;infer_instance
end B2Child30_TwelveRawTermsB30

namespace B2Child30_ErdosGramLanes
open Finset
def enc {n:ℕ}(b:ℤ)(f:Fin n→ℤ):ℤ:=∑i,f i*b^i.val
theorem encSucc {n:ℕ}(b:ℤ)(f:Fin (n+1)→ℤ):enc b f=f 0+enc b (fun i:Fin n=> f i.succ)*b:=by
 unfold enc
 rw[Fin.sum_univ_succ,sum_mul]
 simp only[Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
 congr 1;apply sum_congr rfl;intro i _;ring
theorem smallDigits {n:ℕ}(b:ℤ)(bp:0< b)(f:Fin n→ℤ)(h:∀i,0≤ f i ∧ f i< b):0≤ enc b f ∧ enc b f< b^n:=by
 induction n with
 | zero=> simp[enc]
 | succ n ih=>
   have t:=ih (fun i:Fin n=> f i.succ) (fun i=> h i.succ)
   rw[encSucc,pow_succ]
   have hh:=h 0
   constructor
   · exact add_nonneg hh.1 (mul_nonneg t.1 bp.le)
   · have k:enc b (fun i:Fin n=> f i.succ)+1≤ b^n:=by omega
     have m:=mul_le_mul_of_nonneg_right k bp.le
     nlinarith only[m,hh.2]
def allDigits:(n:ℕ)→ℤ→(ℤ→ Bool)→ℤ→ Bool
|0,_,_,_=> true
|n+1,b,P,x=> P (x%b) && allDigits n b P (x/b)
theorem allSound {n:ℕ}(b:ℤ)(bp:0< b)(P:ℤ→ Bool)(f:Fin n→ℤ)(h:∀i,0≤ f i ∧ f i< b)
  (good:allDigits n b P (enc b f)=true):∀i,P (f i)=true:=by
 induction n with
 | zero=> exact fun i=> Fin.elim0 i
 | succ n ih=>
   rw[encSucc]at good
   have h0:=h 0
   simp only[allDigits,Bool.and_eq_true,Int.add_mul_emod_self_right,Int.emod_eq_of_lt h0.1 h0.2,
     Int.add_mul_ediv_right _ _ bp.ne',Int.ediv_eq_zero_of_lt h0.1 h0.2,zero_add]at good
   intro i;exact Fin.cases good.1 (fun j=> ih (fun k:Fin n=> f k.succ) (fun k=> h k.succ) good.2 j) i
def encMat {n:ℕ}(b:ℤ)(A:Fin n→ Fin n→ℤ):ℤ:=enc (b^n) fun i=> enc b (A i)
def checkMat(n:ℕ)(b C X:ℤ):Bool:=allDigits n (b^n) (fun row=> allDigits n b (fun z=> decide (z≤ C)) row) X
theorem soundMat {n:ℕ}(b C:ℤ)(bp:0< b)(A:Fin n→ Fin n→ℤ)
 (bound:∀i j,0≤ A i j+C ∧ A i j+C< b)(ok:checkMat n b C (encMat b (fun i j=> A i j+C))=true):∀i j,A i j≤0:=by
 have row:=allSound (b^n) (pow_pos bp _) (fun r=> allDigits n b (fun z=> decide (z≤ C)) r)
  (fun i=> enc b (fun j=> A i j+C)) (fun i=> smallDigits b bp _ (bound i)) ok
 intro i j
 have val:=allSound b bp (fun z=> decide (z≤ C)) (fun j=> A i j+C) (bound i) (row i) j
 have h:A i j+C≤ C:=of_decide_eq_true val
 omega
theorem encAdd {n:ℕ}(b:ℤ)(f g:Fin n→ℤ):enc b (fun i=> f i+g i)=enc b f+enc b g:=by simp[enc,add_mul,sum_add_distrib]
theorem encMul {n:ℕ}(b s:ℤ)(f:Fin n→ℤ):enc b (fun i=> s*f i)=s*enc b f:=by simp[enc,mul_sum,mul_assoc]
theorem matAdd {n:ℕ}(b:ℤ)(A D:Fin n→ Fin n→ℤ):encMat b (fun i j=> A i j+D i j)=encMat b A+encMat b D:=by
 unfold encMat;simp_rw[encAdd]
theorem matMul {n:ℕ}(b s:ℤ)(A:Fin n→ Fin n→ℤ):encMat b (fun i j=> s*A i j)=s*encMat b A:=by
 unfold encMat;simp_rw[encMul]
theorem matOut {n:ℕ}(b:ℤ)(f g:Fin n→ℤ):encMat b (fun i j=> f i*g j)=enc (b^n) f*enc b g:=by
 unfold encMat;simp_rw[encMul];unfold enc;rw[sum_mul];apply sum_congr rfl;intro i _;ring
theorem matSym {n:ℕ}(b:ℤ)(f g:Fin n→ℤ):
 encMat b (fun i j=> f i*g j+g i*f j)=enc (b^n) f*enc b g+enc (b^n) g*enc b f:=by rw[matAdd,matOut,matOut]
end B2Child30_ErdosGramLanes

namespace B2Child30_H14Moment
open Finset
variable {n:ℕ}
abbrev Vec (n:ℕ):=Fin n→ℤ
abbrev Mat (n:ℕ):=Fin n→ Fin n→ℤ
abbrev Wt (n:ℕ):=Fin n→ℝ
abbrev totalW (w:Wt n):ℝ:=∑i,w i
def lval (a:Vec n)(w:Fin n→ℝ):ℝ:=∑i,(a i:ℝ)*w i
def qval (A:Mat n)(w:Fin n→ℝ):ℝ:=∑i,∑j,(A i j:ℝ)*w i*w j
def out (a b:Vec n):Mat n:=fun i j=> a i*b j
def sym (a b:Vec n):Mat n:=fun i j=> a i*b j+a j*b i
def normMat (n:ℕ):Mat n:=fun _ _=>1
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
theorem valSwap (A:Mat n)(w:Fin n→ℝ):qval (fun i j=> A j i) w=qval A w:=by
 unfold qval;rw[sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
theorem valNorm (w:Wt n):qval (normMat n) w=(totalW w)^2:=by
 have eq:normMat n=out (fun _=>1) (fun _=>1):=by funext i j;rfl
 rw[eq,valOut];simp [lval,pow_two]
def qsum {K:Type} (t:List K)(g:K→ Mat n):Mat n:=fun i j=>(t.map (fun k=> g k i j)).sum
theorem qsumEval {K:Type}(t:List K)(g:K→ Mat n)(w:Fin n→ℝ):
 qval (qsum t g) w=(t.map fun k=> qval (g k) w).sum:=by
 induction t with
 | nil => simp [qsum,qval]
 | cons x t ih =>
   have h:qsum (x::t) g=fun i j=> g x i j+qsum t g i j:=by rfl
   rw[h,valAdd,ih];rfl
def form (A:Mat n)(x y:Wt n):ℝ:=∑i,∑j,(A i j:ℝ)*x i*y j
def dotA (A:Mat n)(k:Fin n)(x:Wt n):ℝ:=∑j,(A k j:ℝ)*x j
def spike (k:Fin n)(t:ℝ):Wt n:=fun i=> if i=k then t else 0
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
def indicator (S:Finset (Fin n)):Vec n:=fun i=> if i∈S then 1 else 0
def restrict (S:Finset (Fin n))(w:Wt n):Wt n:=fun i=> if i∈S then w i else 0
lemma indicatorL (S:Finset (Fin n))(w:Wt n):
 lval (indicator S) w=∑i,restrict S w i:=by simp [lval,indicator,restrict,ite_mul]
def masked (A:Mat n)(S:Finset (Fin n)):Mat n:=fun i j=> if i∈S ∧ j∈S then A i j else 0
lemma maskQ (A:Mat n)(S:Finset (Fin n))(w:Wt n):qval (masked A S) w=qval A (restrict S w):=by
 unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 by_cases a:i∈S <;> by_cases b:j∈S <;> simp [masked,restrict,a,b]
def nbrMask (A:Mat n)(k:Fin n)(S:Finset (Fin n)):Vec n:=fun j=> if j∈S then A k j else 0
lemma nbrL (A:Mat n)(k:Fin n)(S:Finset (Fin n))(w:Wt n):
 lval (nbrMask A k S) w=dotA A k (restrict S w):=by
 unfold lval dotA;apply sum_congr rfl;intro j _;by_cases b:j∈S <;> simp [nbrMask,restrict,b]
def cand (A:Mat n)(k:Fin n)(S:Finset (Fin n)):Mat n:=
 fun i j=> 2*masked A S i j+sym (fun _=>1) (nbrMask A k S) i j+(-2)*sym (indicator S) (nbrMask A k S) i j
noncomputable def fillWeight (k:Fin n)(S:Finset (Fin n))(w:Wt n):Wt n:=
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
end B2Child30_H14Moment

namespace B2Child30_ErdosPhysicalShrink25
open Finset B2Child30_H14Moment
variable {n:ℕ}
abbrev Sol(A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2
theorem scaleQ(A:Mat n)(x:Wt n)(t:ℝ):qval A (fun i=> t*x i)=t^2*qval A x:=by
 unfold qval;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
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
 have mass : totalW (B2Child30_H14Moment.restrict S w)=lval (indicator S) w := (indicatorL S w).symm
 apply scaleDown A w (B2Child30_H14Moment.restrict S w) nn
 · intro i;by_cases mem:i∈S <;> simp [B2Child30_H14Moment.restrict,mem,nn]
 · rw[mass];exact big
 · rw[mass,←maskQ];exact h
end B2Child30_ErdosPhysicalShrink25

namespace B2Child30_ErdosPhysicalTangent25
open Finset B2Child30_H14Moment B2Child30_ErdosPhysicalShrink25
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
end B2Child30_ErdosPhysicalTangent25

namespace B2Child30_ErdosPairedShore25
open Finset B2Child30_H14Moment B2Child30_ErdosPhysicalShrink25
variable {n:ℕ}
noncomputable def share(p q:ℝ):ℝ:=if p+q=0 then 0 else q/(p+q)
theorem shareLaws(p q:ℝ)(hp:0≤ p)(hq:0≤ q)(s:ℝ):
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
private theorem valNonneg(A:Mat n)(nn:∀i j,0≤ A i j)(w:Wt n)(wn:∀i,0≤ w i):0≤ qval A w:=by
 apply sum_nonneg;intro i _;apply sum_nonneg;intro j _;exact mul_nonneg (mul_nonneg (by exact_mod_cast nn i j) (wn i)) (wn j)
private theorem vanishes(A:Mat n)(m x:Wt n)(supp:∀i j,A i j=0 ∨ m i=0 ∨ m j=0)(zero:∀i,m i=0→ x i=0):qval A x=0:=by
 unfold qval;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _;rcases supp i j with h|h|h
 · simp[h]
 · simp[zero i h]
 · simp[zero j h]
private theorem dotSum(A:Mat n)(x y:Wt n):form A x y=∑i,x i*dotA A i y:=by
 unfold form dotA;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
private theorem added(A:Mat n)(sy:∀i j,A i j=A j i)(l m:Wt n):qval A (fun i=> l i+m i)=qval A l+2*form A m l+qval A m:=by
 change form A (fun i=> l i+m i) (fun i=> l i+m i)=form A l l+2*form A m l+form A m m
 rw[formAddL,formAddR,formAddR,formSwap A sy l m];ring
private theorem used(A:Mat n)(w y:Wt n)(nw:∀i,0≤ w i)(box:∀i,0≤ y i ∧ y i≤ w i)(big:totalW w≤2*totalW y)(no:¬Sol A w):
 (totalW w)^2<25*qval A y:=by
 apply lt_of_not_ge;intro afford;apply no;apply scaleDown A w y nw box big
 have wp:0≤ totalW w:=sum_nonneg fun i _=> nw i
 have f:=mul_nonneg (sub_nonneg.mpr big) (by linarith only[wp,big] : 0≤2*totalW y+totalW w);nlinarith only[f,afford]
theorem paired(A:Mat n)(sy:∀i j,A i j=A j i)(an:∀i j,0≤ A i j)(w l r m s:Wt n)(ln:∀i,0≤ l i)(rn:∀i,0≤ r i)(mn:∀i,0≤ m i)
 (partition:∀i,w i=l i+r i+m i)(indep:∀i j,A i j=0 ∨ m i=0 ∨ m j=0)(no:¬Sol A w):
 (totalW w)^2<25*(qval A l+qval A r+2*(∑i,m i*((s i)^2*dotA A i l+(1-s i)^2*dotA A i r))):=by
 let t:Wt n:=fun i=> share (dotA A i l) (dotA A i r)
 let x:Wt n:=fun i=> m i*t i
 let y:Wt n:=fun i=> m i*(1-t i)
 have wn:∀i,0≤ w i:=fun i=> by rw[partition];exact add_nonneg (add_nonneg (ln i) (rn i)) (mn i)
 have dn(i)(g:Wt n)(gn:∀j,0≤ g j):0≤ dotA A i g:=sum_nonneg fun j _=> mul_nonneg (by exact_mod_cast an i j) (gn j)
 have ht(i):0≤ t i ∧ t i≤1 ∧ t i*dotA A i l=(1-t i)*dotA A i r ∧ t i*dotA A i l≤(s i)^2*dotA A i l+(1-s i)^2*dotA A i r:=shareLaws _ _ (dn i l ln) (dn i r rn) _
 have hx(i):0≤ x i ∧ x i≤ m i:=⟨mul_nonneg (mn i) (ht i).1,mul_le_of_le_one_right (mn i) (ht i).2.1⟩
 have hy(i):0≤ y i ∧ y i≤ m i:=⟨mul_nonneg (mn i) (sub_nonneg.mpr (ht i).2.1),mul_le_of_le_one_right (mn i) (by linarith only[(ht i).1])⟩
 have lx:∀i,0≤ l i+x i ∧ l i+x i≤ w i:=fun i=>⟨add_nonneg (ln i) (hx i).1,by linarith only[partition i,(hx i).2,rn i]⟩
 have ry:∀i,0≤ r i+y i ∧ r i+y i≤ w i:=fun i=>⟨add_nonneg (rn i) (hy i).1,by linarith only[partition i,(hy i).2,ln i]⟩
 have split:totalW (fun i=> l i+x i)+totalW (fun i=> r i+y i)=totalW w:=by
  unfold totalW;rw[←sum_add_distrib];apply sum_congr rfl;intro i _;rw[partition];unfold x y;ring
 have ze:qval A x=0:=vanishes A m x indep (fun i e=> by simp [x,e])
 have zf:qval A y=0:=vanishes A m y indep (fun i e=> by simp [y,e])
 have ex(i):x i*dotA A i l=y i*dotA A i r:=by unfold x y;rw[mul_assoc,mul_assoc,(ht i).2.2.1]
 have equal:form A x l=form A y r:=by rw[dotSum,dotSum];apply sum_congr rfl;intro i _;exact ex i
 have h:form A x l≤∑i,m i*((s i)^2*dotA A i l+(1-s i)^2*dotA A i r):=by
  rw[dotSum];apply sum_le_sum;intro i _;unfold x;rw[mul_assoc];exact mul_le_mul_of_nonneg_left (ht i).2.2.2 (mn i)
 by_cases left:totalW w≤2*totalW (fun i=> l i+x i)
 · have hi:=used A w _ wn lx left no;rw[added A sy,ze]at hi;linarith only[hi,h,valNonneg A an r rn]
 · have right:totalW w≤2*totalW (fun i=> r i+y i):=by linarith only[split,left]
   have hi:=used A w _ wn ry right no;rw[added A sy,zf,←equal]at hi;linarith only[hi,h,valNonneg A an l ln]
end B2Child30_ErdosPairedShore25

namespace B2Child30_ErdosPairedMatrix25
open Finset B2Child30_H14Moment
variable {n:ℕ}
def rest(M L:Finset (Fin n)):=univ\(M∪L)
def cross(A:Mat n)(M L:Finset (Fin n))(t:Vec n):Mat n:=fun i j=> if i∈M ∧ j∈L then (t i)^2*A i j else 0
private theorem crossValue(A:Mat n)(M L:Finset (Fin n))(t:Vec n)(w:Wt n):qval (cross A M L t) w=
 ∑i,B2Child30_H14Moment.restrict M w i*(t i:ℝ)^2*dotA A i (B2Child30_H14Moment.restrict L w):=by
 unfold qval dotA;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _
 by_cases mm:i∈M <;> by_cases ll:j∈L <;> simp [cross,B2Child30_H14Moment.restrict,mm,ll]
 ring
def margin(A:Mat n)(M L:Finset (Fin n))(t:Vec n):Mat n:=fun i j=>
 10000*(masked A L i j+masked A (rest M L) i j)+2*(cross A M L t i j+cross A M (rest M L) (fun k=>100-t k) i j)+(-400)*normMat n i j
def Compatible(A:Mat n)(M L:Finset (Fin n)):Prop:=Disjoint M L ∧ ∀i∈M,∀j∈M,A i j=0
theorem necessary(A:Mat n)(sy:∀i j,A i j=A j i)(an:∀i j,0≤ A i j)(M L:Finset (Fin n))(t:Vec n)(c:Compatible A M L)(w:Wt n)(nn:∀i,0≤ w i)(bad:¬B2Child30_ErdosPhysicalShrink25.Sol A w):0< qval (margin A M L t) w:=by
 let R:=rest M L
 have rn(X:Finset (Fin n))(i):0≤ B2Child30_H14Moment.restrict X w i:=by by_cases h:i∈X <;> simp[B2Child30_H14Moment.restrict,h,nn i]
 have partition(i):w i=B2Child30_H14Moment.restrict L w i+B2Child30_H14Moment.restrict R w i+B2Child30_H14Moment.restrict M w i:=by
  by_cases mm:i∈M
  · have ll:i∉L:=Finset.disjoint_left.mp c.1 mm;simp [B2Child30_H14Moment.restrict,R,rest,mm,ll]
  · by_cases ll:i∈L <;> simp [B2Child30_H14Moment.restrict,R,rest,mm,ll]
 have independent(i j):A i j=0 ∨ B2Child30_H14Moment.restrict M w i=0 ∨ B2Child30_H14Moment.restrict M w j=0:=by
  by_cases mi:i∈M
  · by_cases mj:j∈M
    · exact Or.inl (c.2 i mi j mj)
    · exact Or.inr (Or.inr (by simp[B2Child30_H14Moment.restrict,mj]))
  · exact Or.inr (Or.inl (by simp[B2Child30_H14Moment.restrict,mi]))
 have pp:=B2Child30_ErdosPairedShore25.paired A sy an w (B2Child30_H14Moment.restrict L w) (B2Child30_H14Moment.restrict R w) (B2Child30_H14Moment.restrict M w) (fun i=>(t i:ℝ)/100) (rn _) (rn _) (rn _) partition independent bad
 have total:10000*(∑i,B2Child30_H14Moment.restrict M w i*((t i/100:ℝ)^2*dotA A i (B2Child30_H14Moment.restrict L w)+(1-(t i:ℝ)/100)^2*dotA A i (B2Child30_H14Moment.restrict R w)))=
  (∑i,B2Child30_H14Moment.restrict M w i*(t i:ℝ)^2*dotA A i (B2Child30_H14Moment.restrict L w))+(∑i,B2Child30_H14Moment.restrict M w i*((100-t i:ℤ):ℝ)^2*dotA A i (B2Child30_H14Moment.restrict R w)):=by
  rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;push_cast;ring
 dsimp only [R] at pp total
 push_cast at total
 unfold margin;rw[valAdd,valAdd,valScale,valScale,valScale,valAdd,valAdd,maskQ,maskQ,crossValue,crossValue,valNorm];push_cast;nlinarith only[pp,total]
end B2Child30_ErdosPairedMatrix25

namespace B2Child30_HostPhysical29
open Finset B2Child30_H14Moment B2Child30_ErdosPhysicalShrink25
variable {n:ℕ}
def sites (s:ℕ) : Finset (Fin n):=univ.filter (fun i=> s.testBit i.val)
def vmask(s:ℕ):Vec n:=indicator (sites s)
def one : Vec n:=fun _=>1
def mass(s:ℕ)(w:Wt n):ℝ:=lval (vmask s) w
theorem massEq(s:ℕ)(w:Wt n):mass s w=∑i∈sites s,w i:=by
 unfold mass vmask lval indicator
 simp only[ite_mul,Int.cast_ite,Int.cast_one,Int.cast_zero,one_mul,zero_mul,←sum_filter]
 congr 1;ext i;simp
theorem lvalOne(w:Wt n):lval one w=totalW w:=by simp[lval,one,totalW]
theorem subsetMass(s t:ℕ)(w:Wt n)(nn:∀i,0≤ w i)(sub:(sites s:Finset (Fin n))⊆sites t):mass s w≤ mass t w:=by
 rw[massEq,massEq];exact sum_le_sum_of_subset_of_nonneg sub fun i _ _=> nn i
theorem lAdd (a b:Vec n)(w:Wt n):lval (fun i=> a i+b i) w=lval a w+lval b w:=by simp[lval,add_mul,sum_add_distrib]
theorem lScale (a:ℤ)(v:Vec n)(w:Wt n):lval (fun i=> a*v i) w=(a:ℝ)*lval v w:=by simp[lval,mul_sum,mul_assoc]
def pivotRow(A:Mat n)(s:ℕ)(k:Fin n):Mat n:=fun i j=>25*cand A k (sites s) i j+(-2)*normMat n i j
theorem pivotSound(A:Mat n)(sy:∀i j,A i j=A j i)(loop:∀i,A i i=0)
 (w:Wt n)(nn:∀i,0≤ w i)(bad:¬Sol A w)(s:ℕ)(k:Fin n)(ni:k∉sites s)
 (lo:2*mass s w≤ totalW w)(hi:totalW w≤2*(mass s w+w k)):
 0< qval (pivotRow A s k) w:=by
 obtain ⟨caps,sz⟩:=capsFill k (sites s) ni w nn lo hi
 have no: (totalW w)^2<25*qval A (fillWeight k (sites s) w):=
  lt_of_not_ge (fun e=> bad ⟨_,caps,sz,e⟩)
 unfold pivotRow;rw[valAdd,valScale,valScale,costFill A sy k (loop k),valNorm];push_cast;linarith
def thinRow(A:Mat n)(s:ℕ):Mat n:=fun i j=>25*masked A (sites s) i j+(-2)*sym (vmask s) (vmask s) i j
theorem thinSound(A:Mat n)(w:Wt n)(nn:∀i,0≤ w i)(bad:¬Sol A w)(s:ℕ)(hi:totalW w≤2*mass s w):
 0< qval (thinRow A s) w:=by
 have e:=dilated A w (sites s) nn hi bad
 unfold thinRow;rw[valAdd,valScale,valScale,valSym];simp only[vmask];push_cast;nlinarith only[e]
def crossMask(A:Mat n)(s t:ℕ):Mat n:=fun i j=> if (i∈sites s ∧ j∈sites t)∨(i∈sites t ∧ j∈sites s) then A i j else 0
theorem crossEval(A:Mat n)(sy:∀i j,A i j=A j i)(s t:ℕ)(dis:Disjoint (sites s:Finset (Fin n)) (sites t))(w:Wt n):
 qval (crossMask A s t) w=2*form A (B2Child30_H14Moment.restrict (sites s) w) (B2Child30_H14Moment.restrict (sites t) w):=by
 have de:crossMask A s t=fun i j=>(if i∈sites s ∧ j∈sites t then A i j else 0)+(if i∈sites t ∧ j∈sites s then A i j else 0):=by
  funext i j
  by_cases a:i∈sites s <;> by_cases b:i∈sites t <;> by_cases c:j∈sites s <;> by_cases d:j∈sites t <;> simp [crossMask,a,b,c,d]
  all_goals exact False.elim (disjoint_left.mp dis a b)
 rw[de,valAdd]
 have h(u v:ℕ):qval (fun i j=> if i∈sites u ∧ j∈sites v then A i j else 0) w=form A (B2Child30_H14Moment.restrict (sites u) w) (B2Child30_H14Moment.restrict (sites v) w):=by
  unfold qval form;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  by_cases a:i∈sites u <;> by_cases b:j∈sites v <;> simp[B2Child30_H14Moment.restrict,a,b]
 rw[h,h,formSwap A sy];ring
theorem indepZero(A:Mat n)(s:ℕ)(w:Wt n)(ind:∀i∈sites s,∀j∈sites s,A i j=0):qval A (B2Child30_H14Moment.restrict (sites s) w)=0:=by
 rw[←maskQ];have e:masked A (sites s)=fun _ _=>0:=by
  funext i j;by_cases a:i∈sites s <;> by_cases b:j∈sites s <;> simp [masked,a,b,ind]
 rw[e];simp[qval]
end B2Child30_HostPhysical29

namespace B2Child30_TwelvePackedB30
open Finset B2Child30_H14Moment B2Child30_ErdosGramLanes B2Child30_TwelveRawB30 B2Child30_TwelveRawTermsB30
lemma encEq {n:ℕ}(b:ℤ)(f:Fin n→ℤ):encFast n b f=enc b f:=by
 induction n with
 | zero=> simp[encFast,enc]
 | succ n ih=> rw[encFast,encSucc,ih];ring
lemma matEq(f:Mat):matFast f=encMat radix f:=by unfold matFast encMat;simp_rw[encEq]
lemma symCodeEq(u v:Row):codeSym (vec u) (vec v)=encMat radix (B2Child30_H14Moment.sym u v):=by
 unfold codeSym vec;simp_rw[encEq];rw[←matSym];congr 1;funext i j;unfold B2Child30_H14Moment.sym;ring
lemma encSum {T:Type}(ls:List T)(f:T→ Mat):encMat radix (qsum ls f)=(ls.map (fun t=> encMat radix (f t))).sum:=by
 induction ls with
 | nil=> simp[qsum,encMat,enc]
 | cons x xs ih=>
  have e:qsum (x::xs) f=fun i j=> f x i j+qsum xs f i j:=by funext i j;simp[qsum]
  rw[e,matAdd,ih];rfl
lemma getMem {α:Type}(ls:List α)(k:ℕ)(v:α)(h:k< ls.length):(ls[k]?.getD v)∈ls:=by rw[List.getElem?_eq_getElem h];simp
lemma getVec(B:List Row)(k:ℕ)(h:k< B.length):(B.map vec)[k]?.getD (0,0)=vec (B2Child30_TwelveRawB30.get B k):=by unfold B2Child30_TwelveRawB30.get;rw[List.getElem?_map,List.getElem?_eq_getElem h];rfl
lemma getPhys(ps:List Phys)(k:ℕ)(h:k< ps.length):(ps.map (fun q=> matFast (pmat q)))[k]?.getD 0=matFast (pmat (ps[k]?.getD (.thin 0))):=by rw[List.getElem?_map,List.getElem?_eq_getElem h];rfl
lemma rawSym(u v:Row):B2Child30_TwelveRawB30.sym u v=B2Child30_H14Moment.sym u v:=rfl
lemma sourceEq(B sq:List Row)(ps:List Phys)(q:Term)(h:valid B sq ps q):
 codeSource (B.map vec) (sq.map vec) (ps.map (fun p=> matFast (pmat p))) q.1 q.2.1 q.2.2.1=encMat radix (source B sq ps q.1 q.2.1 q.2.2.1):=by
 rcases h with ⟨z,a,b⟩|⟨z,a⟩|⟨z,a⟩
 · simp only[codeSource,source,z,if_true,getVec B _ a,getVec B _ b,rawSym,symCodeEq]
 · simp only[codeSource,source,z,Nat.one_ne_zero,if_false,if_true,getVec sq _ a,rawSym,symCodeEq]
 · have h:=getPhys ps _ a
   simp only[codeSource,source,z,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,if_false]
   rw[h,matEq]
lemma packedEq(B sq:List Row)(ps:List Phys)(ts:List Term)(v:∀q∈ts,valid B sq ps q):packed B sq ps ts=encMat radix (entrySum B sq ps ts):=by
 change _=encMat radix (qsum ts (fun q i j=>(q.2.2.2:ℤ)*source B sq ps q.1 q.2.1 q.2.2.1 i j))
 rw[encSum];simp only[packed]
 congr 1;apply List.map_congr_left;intro q h;rw[sourceEq B sq ps q (v q h),matMul]
lemma bitBound(m:ℕ)(i:Site):0≤ B2Child30_TwelveRawB30.bit m i∧B2Child30_TwelveRawB30.bit m i≤1:=by unfold B2Child30_TwelveRawB30.bit;split <;> norm_num
lemma edgeBound(i j:Site):0≤ B2Child30_TwelveRawB30.mat i j∧B2Child30_TwelveRawB30.mat i j≤1:=by unfold B2Child30_TwelveRawB30.mat;split <;> norm_num
lemma nbrBound(m:ℕ)(i j:Site):0≤ B2Child30_TwelveRawB30.nbr m i j∧B2Child30_TwelveRawB30.nbr m i j≤1:=by unfold B2Child30_TwelveRawB30.nbr;split <;> simp [edgeBound]
lemma maskBound(m:ℕ)(i j:Site):0≤ B2Child30_TwelveRawB30.masked m i j∧B2Child30_TwelveRawB30.masked m i j≤1:=by unfold B2Child30_TwelveRawB30.masked;split <;> simp [edgeBound]
lemma crossBound(a b:ℕ)(i j:Site):0≤ B2Child30_TwelveRawTermsB30.cross a b i j∧B2Child30_TwelveRawTermsB30.cross a b i j≤1:=by unfold B2Child30_TwelveRawTermsB30.cross;split <;> simp [edgeBound]
lemma productOne(a b:ℤ)(ha:0≤ a∧a≤1)(hb:0≤ b∧b≤1):0≤ a*b∧a*b≤1:=⟨mul_nonneg ha.1 hb.1,by nlinarith only[mul_le_mul ha.2 hb.2 hb.1 (by norm_num: (0:ℤ)≤1)]⟩
lemma sqBound100(x:ℤ)(hx:0≤ x∧x≤100):0≤ x^2∧x^2≤10000:=⟨sq_nonneg x,by nlinarith only[hx.1,hx.2]⟩
lemma restBit(m l:ℕ)(i:Site):((4095 ^^^ (m ||| l)):ℕ).testBit i.val = !(m.testBit i.val || l.testBit i.val):=by
 have u:∀k:Site,(4095:ℕ).testBit k.val=true:=by decide +kernel
 rw[Nat.testBit_xor,Nat.testBit_or,u];cases m.testBit i.val <;> cases l.testBit i.val <;> rfl
lemma pBound(p:Phys)(v:physOK p)(i j:Site):|pmat p i j|≤25000:=by
 apply abs_le.mpr
 cases p with
 | pivot m k=>
   have a:=bitBound m i;have b:=bitBound m j;have c:=nbrBound m k i;have d:=nbrBound m k j;have h:=maskBound m i j
   have u:=productOne _ _ a d;have z:=productOne _ _ b c
   change -25000≤ B2Child30_TwelveRawB30.badPivot (m,k) i j ∧ B2Child30_TwelveRawB30.badPivot (m,k) i j≤25000
   unfold B2Child30_TwelveRawB30.badPivot B2Child30_TwelveRawB30.sym B2Child30_TwelveRawB30.one
   constructor <;> nlinarith only[a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2,h.1,h.2,u.1,u.2,z.1,z.2]
 | thin m=>
   have a:=bitBound m i;have b:=bitBound m j;have c:=maskBound m i j;have u:=productOne _ _ a b
   change -25000≤ B2Child30_TwelveRawB30.thin m i j∧B2Child30_TwelveRawB30.thin m i j≤25000
   unfold B2Child30_TwelveRawB30.thin B2Child30_TwelveRawB30.sym
   constructor <;> nlinarith only[a.1,a.2,b.1,b.2,c.1,c.2,u.1,u.2]
 | tangent a b t=>
   have ht:t<50:=v
   have htn:0≤(t:ℤ):=by positivity
   have htl:(t:ℤ)<50:=by exact_mod_cast ht
   have ai:=bitBound a i;have aj:=bitBound a j;have bi:=bitBound b i;have bj:=bitBound b j;have c:=crossBound a b i j
   have r:|50-(t:ℤ)|≤50:=abs_le.mpr (by omega)
   have r2:(50-(t:ℤ))^2≤2500:=by have q:=abs_le.mp r;nlinarith only[q.1,q.2,mul_nonneg (by omega:0≤50-(50-(t:ℤ))) (by omega:0≤50+(50-(t:ℤ)))]
   have p1:0≤(50-(t:ℤ))^2*B2Child30_TwelveRawTermsB30.cross a b i j:=mul_nonneg (sq_nonneg _) c.1
   have p2:(50-(t:ℤ))^2*B2Child30_TwelveRawTermsB30.cross a b i j≤2500:=by have q:=mul_le_mul_of_nonneg_left c.2 (sq_nonneg (50-(t:ℤ)));simpa using q.trans (by simpa using r2)
   have x:|50-2*(t:ℤ)+100*B2Child30_TwelveRawB30.bit a i|≤150:=abs_le.mpr (by constructor <;> linarith only[ai.1,ai.2,htn,htl])
   have y:|50-2*(t:ℤ)+100*B2Child30_TwelveRawB30.bit a j|≤150:=abs_le.mpr (by constructor <;> linarith only[aj.1,aj.2,htn,htl])
   have p3:|B2Child30_TwelveRawB30.bit b i*(50-2*(t:ℤ)+100*B2Child30_TwelveRawB30.bit a j)|≤150:=by rw[abs_mul,abs_of_nonneg bi.1];exact (mul_le_mul bi.2 y (abs_nonneg _) (by norm_num:(0:ℤ)≤1)).trans_eq (by ring)
   have p4:|B2Child30_TwelveRawB30.bit b j*(50-2*(t:ℤ)+100*B2Child30_TwelveRawB30.bit a i)|≤150:=by rw[abs_mul,abs_of_nonneg bj.1];exact (mul_le_mul bj.2 x (abs_nonneg _) (by norm_num:(0:ℤ)≤1)).trans_eq (by ring)
   have q3:=abs_le.mp p3;have q4:=abs_le.mp p4
   change -25000≤ tangentMat a b t i j∧tangentMat a b t i j≤25000
   unfold tangentMat B2Child30_TwelveRawB30.sym;constructor <;> linarith only[p1,p2,q3.1,q3.2,q4.1,q4.2]
 | paired m l t=>
   obtain ⟨hd,ht⟩:=v
   have di:(m.testBit i.val && l.testBit i.val)=false:=by
    have z:=congrArg (fun q:ℕ=> q.testBit i.val) hd
    rw[Nat.testBit_and,Nat.zero_testBit]at z;exact z
   have dj:(m.testBit j.val && l.testBit j.val)=false:=by
    have z:=congrArg (fun q:ℕ=> q.testBit j.val) hd
    rw[Nat.testBit_and,Nat.zero_testBit]at z;exact z
   have e1:=edgeBound i j;have e2:=edgeBound j i
   have ti:=sqBound100 (row t i) (ht i);have tj:=sqBound100 (row t j) (ht j)
   have ci:=sqBound100 (100-row t i) ⟨by linarith[(ht i).2],by linarith[(ht i).1]⟩
   have cj:=sqBound100 (100-row t j) ⟨by linarith[(ht j).2],by linarith[(ht j).1]⟩
   change -25000≤ pairedMat m l t i j∧pairedMat m l t i j≤25000
   unfold pairedMat pairedCrossSym B2Child30_TwelveRawB30.masked
   simp only[restBit]
   cases hmi:m.testBit i.val <;> cases hmj:m.testBit j.val <;> cases hli:l.testBit i.val <;> cases hlj:l.testBit j.val
   all_goals simp [hmi,hmj,hli,hlj] at di dj ⊢
   all_goals constructor <;> nlinarith only[e1.1,e1.2,e2.1,e2.2,ti.1,ti.2,tj.1,tj.2,ci.1,ci.2,cj.1,cj.2]
 | defect c=>
   change -25000≤ defectMat c i j∧defectMat c i j≤25000
   unfold defectMat;split <;> norm_num

lemma rowAbs(r:Row)(h:rowOK r)(i:Site):|r i|≤101:=abs_le.mpr (h i)
lemma symBound(a b:Row)(ha:rowOK a)(hb:rowOK b)(i j:Site):|B2Child30_TwelveRawB30.sym a b i j|≤25000:=by
 unfold B2Child30_TwelveRawB30.sym
 have x:|a i*b j|≤10201:=by rw[abs_mul];exact (mul_le_mul (rowAbs a ha i) (rowAbs b hb j) (abs_nonneg _) (by norm_num:(0:ℤ)≤101)).trans_eq (by norm_num)
 have y:|a j*b i|≤10201:=by rw[abs_mul];exact (mul_le_mul (rowAbs a ha j) (rowAbs b hb i) (abs_nonneg _) (by norm_num:(0:ℤ)≤101)).trans_eq (by norm_num)
 exact (abs_add_le _ _).trans (by omega)
lemma sourceBound(B sq:List Row)(ps:List Phys)(hb:∀r∈B,rowOK r)(hs:∀r∈sq,rowOK r)(hp:∀p∈ps,physOK p)(q:Term)(v:valid B sq ps q)(i j:Site):|source B sq ps q.1 q.2.1 q.2.2.1 i j|≤25000:=by
 rcases v with ⟨z,a,b⟩|⟨z,a⟩|⟨z,a⟩
 · simp only[source,z,if_true];exact symBound _ _ (hb _ (getMem B _ _ a)) (hb _ (getMem B _ _ b)) i j
 · simp only[source,z,Nat.one_ne_zero,if_false,if_true];exact symBound _ _ (hs _ (getMem sq _ _ a)) (hs _ (getMem sq _ _ a)) i j
 · norm_num [source,z];exact pBound _ (hp _ (getMem ps _ _ a)) i j
lemma sumBound(B sq:List Row)(ps:List Phys)(hb:∀r∈B,rowOK r)(hs:∀r∈sq,rowOK r)(hp:∀p∈ps,physOK p)(ts:List Term)(v:∀q∈ts,valid B sq ps q)(i j:Site):|entrySum B sq ps ts i j|≤((ts.map fun q=>(q.2.2.2:ℤ)).sum)*25000:=by
 induction ts with
 | nil=> simp[entrySum]
 | cons q qs ih=>
   have h:=sourceBound B sq ps hb hs hp q (v q (by simp)) i j
   have h':|(q.2.2.2:ℤ)*source B sq ps q.1 q.2.1 q.2.2.1 i j|≤(q.2.2.2:ℤ)*25000:=by rw[abs_mul,abs_of_nonneg (by positivity:(0:ℤ)≤ q.2.2.2)];exact mul_le_mul_of_nonneg_left h (by positivity)
   have k:=ih (fun t ht=> v t (by simp[ht]));unfold entrySum at k;simp only[entrySum,List.map_cons,List.sum_cons]
   exact (abs_add_le _ _).trans (by linarith only[h',k])
set_option maxHeartbeats 3000000 in
theorem coeffSigns(B sq:List Row)(ps:List Phys)(ts:List Term)(bb:boundOK B sq ps ts)(s:signCheck B sq ps ts=true):∀i j,entrySum B sq ps ts i j≤0:=by
 obtain ⟨hb,hs,hp,v,bd,strict⟩:=bb
 unfold signCheck at s;rw[packedEq B sq ps ts v,matEq]at s
 change checkMat 12 radix pad (encMat radix (entrySum B sq ps ts)+encMat radix (fun _ _=> pad))=true at s
 rw[←matAdd]at s
 apply soundMat radix pad (by norm_num[radix]) _ _ s
 intro i j
 have h:=abs_le.mp ((sumBound B sq ps hb hs hp ts v i j).trans bd)
 constructor <;> norm_num[pad,radix]at h ⊢ <;> omega
end B2Child30_TwelvePackedB30

namespace B2Child30_TwelvePhysicalB30
open Finset B2Child30_H14Moment B2Child30_HostPhysical29 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelveRawTermsB30
open B2Child30_TwelveRawB30 (Site Row mat adj bit defectLabel colOf row)
abbrev Weights:=Wt 12
lemma symm:∀i j:Site,mat i j=mat j i:=by decide +kernel
lemma loop:∀i:Site,mat i i=0:=by decide +kernel
lemma matNonneg:∀i j:Site,0≤ mat i j:=by decide +kernel
def Indep(m:ℕ):Prop:=∀i j:Site,m.testBit i.val=true→ m.testBit j.val=true→ mat i j=0
instance(m:ℕ):Decidable (Indep m):=by unfold Indep;infer_instance
def EditCap(w:Weights):Prop:=∀C:Site→ Fin 5,(totalW w)^2<1000*qval (fun i j=> if defectLabel C i j then 1 else 0) w
def TwelveSmallB30(w:Weights)(m:ℕ):Prop:=2*mass m w≤ totalW w
def cpl(m:ℕ):ℕ:=4095 ^^^ m
def guard(S:List ℕ)(m:ℕ):Prop:=∃k∈S,m&&&k=m
instance(S:List ℕ)(m:ℕ):Decidable (guard S m):=by unfold guard;infer_instance
lemma cplBit(m:ℕ)(i:Site):(cpl m).testBit i.val= !m.testBit i.val:=by
 have u:∀i:Site,(4095:ℕ).testBit i.val=true:=by decide +kernel
 unfold cpl;rw[Nat.testBit_xor,u];cases m.testBit i.val <;> rfl
lemma massCompl(w:Weights)(m:ℕ):mass (cpl m) w=totalW w-mass m w:=by
 have eq:sites (cpl m)=(sites m:Finset (Fin 12))ᶜ:=by
  ext i;simp only[sites,mem_filter,mem_univ,true_and,mem_compl,cplBit,Bool.not_eq_true]
  cases m.testBit i.val <;> simp
 rw[massEq,massEq,eq];have q:=sum_add_sum_compl (sites m) w;unfold totalW;linarith
lemma guardSound(w:Weights)(nn:∀i,0≤ w i)(S:List ℕ)(h:∀m∈S,TwelveSmallB30 w m)(m:ℕ)(g:guard S m):TwelveSmallB30 w m:=by
 obtain ⟨k,hk,e⟩:=g
 have sub:(sites m:Finset Site)⊆sites k:=by
  intro i hi;have x:m.testBit i.val=true:=(mem_filter.mp hi).2
  have t:=congrArg (fun r:ℕ=> r.testBit i.val) e
  rw[Nat.testBit_and,x]at t
  exact mem_filter.mpr ⟨mem_univ _,by simpa using t⟩
 have k:=subsetMass m _ w nn sub
 have p:=h _ hk;unfold TwelveSmallB30 at *;linarith
lemma largeSound(w:Weights)(nn:∀i,0≤ w i)(S:List ℕ)(h:∀m∈S,TwelveSmallB30 w m)(m:ℕ)(g:guard S (cpl m)):totalW w≤2*mass m w:=by
 have q:=guardSound w nn S h (cpl m) g;unfold TwelveSmallB30 at q;rw[massCompl]at q;linarith
def disj(a b:ℕ):Prop:=∀i:Site,a.testBit i.val=true→ b.testBit i.val=false
instance(a b:ℕ):Decidable (disj a b):=by unfold disj;infer_instance
def pvalid(S:List ℕ):Phys→ Prop
 | .pivot m i=> m.testBit i.val=false∧guard S m∧guard S (cpl (m|||2^i.val))
 | .thin m=> guard S (cpl m)
 | .tangent a b t=> Indep a∧Indep b∧disj a b∧t<50∧guard S (cpl (a|||b))
 | .paired m l t=> Indep m∧m&&&l=0∧∀i:Site,0≤ row t i∧row t i≤100
 | .defect _=> True
instance(S:List ℕ)(p:Phys):Decidable (pvalid S p):=by cases p <;> unfold pvalid <;> infer_instance
lemma unionMass(w:Weights)(a b:ℕ)(d:disj a b):mass (a|||b) w=mass a w+mass b w:=by
 have dj:Disjoint (sites a:Finset Site) (sites b):=by
  apply disjoint_left.mpr;intro j hj hk
  exact Bool.noConfusion ((d j (mem_filter.mp hj).2).symm.trans (mem_filter.mp hk).2)
 have eq:(sites (a|||b):Finset Site)=sites a∪sites b:=by ext i;simp [sites,Nat.testBit_or,Bool.or_eq_true]
 rw[massEq,eq,sum_union dj,massEq,massEq]
lemma pivotFull(w:Weights)(m:ℕ)(i:Site)(ni:m.testBit i.val=false):mass (m|||2^i.val) w=mass m w+w i:=by
 have e:(sites (m|||2^i.val):Finset Site)=insert i (sites m):=by
  ext j;unfold sites;rw[Finset.mem_insert];simp only[mem_filter,mem_univ,true_and,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  rw[or_comm];constructor
  · rintro (a|a);exact Or.inl (Fin.ext a.symm);exact Or.inr a
  · rintro (a|a);exact Or.inl (congrArg Fin.val a.symm);exact Or.inr a
 rw[massEq,e,sum_insert (by simp[sites,ni]),massEq];ring
lemma crossEq(a b:ℕ):B2Child30_TwelveRawTermsB30.cross a b=B2Child30_HostPhysical29.crossMask mat a b:=by
 funext i j;unfold B2Child30_TwelveRawTermsB30.cross B2Child30_HostPhysical29.crossMask B2Child30_HostPhysical29.sites
 simp only[mem_filter,mem_univ,true_and,Bool.or_eq_true,Bool.and_eq_true]
lemma bitEq(a:ℕ):B2Child30_TwelveRawB30.bit a=B2Child30_HostPhysical29.vmask (n:=12) a:=by
 funext i;unfold B2Child30_TwelveRawB30.bit B2Child30_HostPhysical29.vmask B2Child30_H14Moment.indicator B2Child30_HostPhysical29.sites;simp
lemma badPivotEq(m:ℕ)(k:Site):B2Child30_TwelveRawB30.badPivot (m,k)=B2Child30_HostPhysical29.pivotRow mat m k:=by
 funext i j
 unfold B2Child30_TwelveRawB30.badPivot B2Child30_HostPhysical29.pivotRow B2Child30_H14Moment.cand B2Child30_TwelveRawB30.masked B2Child30_TwelveRawB30.nbr B2Child30_TwelveRawB30.sym B2Child30_TwelveRawB30.one B2Child30_TwelveRawB30.bit B2Child30_H14Moment.masked B2Child30_H14Moment.nbrMask B2Child30_H14Moment.indicator B2Child30_H14Moment.sym sites B2Child30_H14Moment.normMat
 simp only[mem_filter,mem_univ,true_and,Bool.and_eq_true]
 by_cases hi:m.testBit i.val=true <;> by_cases hj:m.testBit j.val=true <;> simp[hi,hj] <;> ring
lemma thinEq(m:ℕ):B2Child30_TwelveRawB30.thin m=B2Child30_HostPhysical29.thinRow mat m:=by
 funext i j
 unfold B2Child30_TwelveRawB30.thin B2Child30_HostPhysical29.thinRow B2Child30_TwelveRawB30.masked B2Child30_TwelveRawB30.sym B2Child30_TwelveRawB30.bit B2Child30_H14Moment.masked B2Child30_HostPhysical29.vmask B2Child30_H14Moment.indicator B2Child30_H14Moment.sym sites
 simp only[mem_filter,mem_univ,true_and,Bool.and_eq_true]
 by_cases hi:m.testBit i.val=true <;> by_cases hj:m.testBit j.val=true <;> simp[hi,hj] ;ring
set_option maxHeartbeats 3000000 in
theorem tangentSound(w:Weights)(nn:∀i,0≤ w i)(bad:¬Sol mat w)(a b t:ℕ)(ia:Indep a)(ib:Indep b)(d:disj a b)(ht:t<50)(cov:totalW w≤2*(mass a w+mass b w)):0< qval (tangentMat a b t) w:=by
 let u:=B2Child30_H14Moment.restrict (sites a) w
 let v:=B2Child30_H14Moment.restrict (sites b) w
 have dj:Disjoint (sites a:Finset Site) (sites b):=by
  apply disjoint_left.mpr;intro j hj hk
  exact Bool.noConfusion ((d j (mem_filter.mp hj).2).symm.trans (mem_filter.mp hk).2)
 have un:∀i,0≤ u i:=by intro i;by_cases h:i∈sites a <;> simp[u,B2Child30_H14Moment.restrict,h,nn]
 have vn:∀i,0≤ v i:=by intro i;by_cases h:i∈sites b <;> simp[v,B2Child30_H14Moment.restrict,h,nn]
 have box(i):u i+v i≤ w i:=by
  by_cases h:i∈sites a
  · have no:i∉sites b:=fun q=> disjoint_left.mp dj h q
    simp[u,v,B2Child30_H14Moment.restrict,h,no]
  · by_cases j:i∈sites b <;> simp[u,v,B2Child30_H14Moment.restrict,h,j,nn]
 have um:totalW u=mass a w:=(indicatorL (sites a) w).symm
 have vm:totalW v=mass b w:=(indicatorL (sites b) w).symm
 have za:qval mat u=0:=indepZero mat a w (by intro i hi j hj;exact ia i j (mem_filter.mp hi).2 (mem_filter.mp hj).2)
 have zb:qval mat v=0:=indepZero mat b w (by intro i hi j hj;exact ib i j (mem_filter.mp hi).2 (mem_filter.mp hj).2)
 have bM:totalW w≤2*(totalW u+totalW v):=by rwa[um,vm]
 have z:=B2Child30_ErdosPhysicalTangent25.tangent mat symm w u v nn un vn box za zb bM bad (t:ℝ) (by exact_mod_cast ht)
 have e:tangentMat a b t=(fun i j=>(50-(t:ℤ))^2*crossMask mat a b i j+(-2)*B2Child30_H14Moment.sym (vmask b) (fun k=>50-2*(t:ℤ)+100*vmask a k) i j):=by
  funext i j;unfold tangentMat B2Child30_TwelveRawB30.sym B2Child30_H14Moment.sym;rw[crossEq,bitEq,bitEq];ring
 rw[e,valAdd,valScale,valScale,valSym,crossEval _ symm _ _ dj]
 have l:lval (fun k:Site=>50-2*(t:ℤ)+100*vmask a k) w=(50-2*(t:ℝ))*totalW w+100*mass a w:=by
  have eq:(fun k:Site=>50-2*(t:ℤ)+100*vmask a k)=(fun k:Site=>(50-2*(t:ℤ))*B2Child30_HostPhysical29.one k+100*vmask a k):=by funext k;simp[B2Child30_HostPhysical29.one]
  rw[eq,lAdd,lScale,lScale,lvalOne,show lval (vmask a) w=mass a w from rfl];push_cast;rfl
 rw[show lval (vmask b) w=mass b w from rfl,l]
 push_cast
 change 0<(50-(t:ℝ))^2*(2*form mat u v)+(-2)*(2*mass b w*((50-2*(t:ℝ))*totalW w+100*mass a w))
 rw[um,vm]at z;nlinarith only[z]
lemma sitesRest(m l:ℕ):(sites (4095 ^^^ (m ||| l)):Finset Site)=B2Child30_ErdosPairedMatrix25.rest (sites m) (sites l):=by
 ext i;simp only[sites,B2Child30_ErdosPairedMatrix25.rest,mem_sdiff,mem_union,mem_filter,mem_univ,true_and,B2Child30_TwelvePackedB30.restBit]
 cases m.testBit i.val <;> cases l.testBit i.val <;> simp
lemma maskedSiteEq(s:ℕ):B2Child30_TwelveRawB30.masked s=B2Child30_H14Moment.masked mat (sites s):=by
 funext i j;unfold B2Child30_TwelveRawB30.masked B2Child30_H14Moment.masked sites
 simp only[mem_filter,mem_univ,true_and,Bool.and_eq_true]
lemma pairedCrossQ(m s:ℕ)(tv:Row)(w:Weights):
 qval (pairedCrossSym m s tv) w=2*qval (B2Child30_ErdosPairedMatrix25.cross mat (sites m) (sites s) tv) w:=by
 have e1:(fun i j:Site=> if m.testBit i.val && s.testBit j.val then (tv i)^2*mat i j else 0)=B2Child30_ErdosPairedMatrix25.cross mat (sites m) (sites s) tv:=by
  funext i j;unfold B2Child30_ErdosPairedMatrix25.cross sites;simp only[mem_filter,mem_univ,true_and,Bool.and_eq_true]
 have e2:(fun i j:Site=> if m.testBit j.val && s.testBit i.val then (tv j)^2*mat j i else 0)=fun i j=> B2Child30_ErdosPairedMatrix25.cross mat (sites m) (sites s) tv j i:=by
  funext i j;unfold B2Child30_ErdosPairedMatrix25.cross sites;simp only[mem_filter,mem_univ,true_and,Bool.and_eq_true]
 unfold pairedCrossSym;rw[valAdd,e1,e2,valSwap];ring
theorem pairedSound(w:Weights)(nn:∀i,0≤ w i)(bad:¬Sol mat w)(m l:ℕ)(t:Array Int)(im:Indep m)(hd:m&&&l=0):0< qval (pairedMat m l t) w:=by
 have comp:B2Child30_ErdosPairedMatrix25.Compatible mat (sites m) (sites l):=by
  refine ⟨?_,fun i hi j hj=> im i j (mem_filter.mp hi).2 (mem_filter.mp hj).2⟩
  apply disjoint_left.mpr;intro i hi hl
  have z:=congrArg (fun q:ℕ=> q.testBit i.val) hd
  rw[Nat.testBit_and,(mem_filter.mp hi).2,(mem_filter.mp hl).2,Nat.zero_testBit]at z;contradiction
 have nec:=B2Child30_ErdosPairedMatrix25.necessary mat symm matNonneg (sites m) (sites l) (row t) comp w nn bad
 have eq:qval (pairedMat m l t) w=qval (B2Child30_ErdosPairedMatrix25.margin mat (sites m) (sites l) (row t)) w:=by
  have e1:pairedMat m l t=fun i j=>(10000*(B2Child30_H14Moment.masked mat (sites l) i j+B2Child30_H14Moment.masked mat (B2Child30_ErdosPairedMatrix25.rest (sites m) (sites l)) i j)+(pairedCrossSym m l (row t) i j+pairedCrossSym m (4095 ^^^ (m ||| l)) (fun k=>100-row t k) i j))+(-400)*normMat 12 i j:=by
   funext i j;unfold pairedMat normMat;rw[maskedSiteEq l,maskedSiteEq (4095 ^^^ (m ||| l)),sitesRest m l];ring
  have e2:B2Child30_ErdosPairedMatrix25.margin mat (sites m) (sites l) (row t)=fun i j=>(10000*(B2Child30_H14Moment.masked mat (sites l) i j+B2Child30_H14Moment.masked mat (B2Child30_ErdosPairedMatrix25.rest (sites m) (sites l)) i j)+2*(B2Child30_ErdosPairedMatrix25.cross mat (sites m) (sites l) (row t) i j+B2Child30_ErdosPairedMatrix25.cross mat (sites m) (B2Child30_ErdosPairedMatrix25.rest (sites m) (sites l)) (fun k=>100-row t k) i j))+(-400)*normMat 12 i j:=by
   funext i j;unfold B2Child30_ErdosPairedMatrix25.margin;ring
  rw[e1,e2];simp only[valAdd,valScale,pairedCrossQ,sitesRest];push_cast;ring
 rw[eq];exact nec
theorem defectSound(w:Weights)(ec:EditCap w)(c:Array Nat):0< qval (defectMat c) w:=by
 have h:=ec (colOf c)
 have e:defectMat c=fun i j=>1000*(if defectLabel (colOf c) i j then (1:ℤ) else 0)+(-1)*normMat 12 i j:=by
  funext i j;unfold defectMat normMat;split <;> norm_num
 rw[e,valAdd,valScale,valScale,valNorm];push_cast;linarith only[h]
theorem physicalSound(w:Weights)(nn:∀i,0≤ w i)(ec:EditCap w)(bad:¬Sol mat w)(S:List ℕ)(h:∀m∈S,TwelveSmallB30 w m)(p:Phys)(v:pvalid S p):0< qval (pmat p) w:=by
 cases p with
 | pivot m i=>
   obtain ⟨ni,lo,hi⟩:=v
   have l:=guardSound w nn S h m lo
   have u:=largeSound w nn S h (m|||2^i.val) hi;rw[pivotFull w m i ni]at u
   change 0< qval (B2Child30_TwelveRawB30.badPivot (m,i)) w
   rw[badPivotEq];exact pivotSound mat symm loop w nn bad _ _ (by simp[sites,ni]) l u
 | thin m=>
   have u:=largeSound w nn S h m v
   change 0< qval (B2Child30_TwelveRawB30.thin m) w
   rw[thinEq];exact thinSound mat w nn bad m u
 | tangent a b t=>
   obtain ⟨ia,ib,d,ht,hi⟩:=v
   have u:=largeSound w nn S h (a|||b) hi;rw[unionMass w a b d]at u
   exact tangentSound w nn bad a b t ia ib d ht u
 | paired m l t=>
   obtain ⟨im,hd,_⟩:=v
   exact pairedSound w nn bad m l t im hd
 | defect c=>
   exact defectSound w ec c
end B2Child30_TwelvePhysicalB30

namespace B2Child30_TwelveContradictionB30
open Finset B2Child30_H14Moment B2Child30_HostPhysical29 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePackedB30 B2Child30_TwelvePhysicalB30 B2Child30_TwelveRawTermsB30
open B2Child30_TwelveRawB30 (Site Row mat)
def good(w:B2Child30_TwelvePhysicalB30.Weights)(B:List Row):Prop:=∀r∈B,0≤ lval r w
lemma get_good(w:B2Child30_TwelvePhysicalB30.Weights)(B:List Row)(h:good w B)(k:ℕ):0≤ lval (B2Child30_TwelveRawB30.get B k) w:=by
 by_cases hk:k< B.length
 · exact h _ (getMem B _ _ hk)
 · unfold B2Child30_TwelveRawB30.get;rw[List.getElem?_eq_none_iff.mpr (by omega)];simp[lval]
lemma sourceGood(w:B2Child30_TwelvePhysicalB30.Weights)(B sq:List Row)(ps:List Phys)(gb:good w B)(pp:∀p∈ps,0< qval (pmat p) w)(q:Term)(v:valid B sq ps q):0≤ qval (source B sq ps q.1 q.2.1 q.2.2.1) w:=by
 rcases v with ⟨z,a,b⟩|⟨z,a⟩|⟨z,a⟩
 · simp only[source,z,if_true,rawSym,valSym]
   exact mul_nonneg (mul_nonneg (by norm_num) (gb _ (getMem B _ _ a))) (gb _ (getMem B _ _ b))
 · simp only[source,z,Nat.one_ne_zero,if_false,if_true,rawSym,valSym];nlinarith only[sq_nonneg (lval (B2Child30_TwelveRawB30.get sq q.2.1) w)]
 · norm_num[source,z];exact (pp _ (getMem ps _ _ a)).le
lemma listPositive{X:Type}(ls:List X)(f:X→ℝ)(nn:∀x∈ls,0≤ f x)(h:∃x∈ls,0< f x):0<(ls.map f).sum:=by
 induction ls with
 | nil=> simp at h
 | cons x xs ih=>
   obtain ⟨y,hy,yp⟩:=h
   have x0:=nn x (by simp)
   rcases List.mem_cons.mp hy with rfl|hy
   · have t:0≤(xs.map f).sum:=List.sum_nonneg (by intro a ha;obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ha;exact nn z (by simp[hz]))
     simp only[List.map_cons,List.sum_cons];linarith
   · have t:=ih (fun z hz=> nn z (by simp[hz])) ⟨y,hy,yp⟩
     simp only[List.map_cons,List.sum_cons];linarith
set_option maxHeartbeats 3000000 in
theorem contradiction(w:B2Child30_TwelvePhysicalB30.Weights)(nn:∀i,0≤ w i)(ec:EditCap w)(bad:¬Sol mat w)(S:List ℕ)(ss:∀m∈S,TwelveSmallB30 w m)
 (B sq:List Row)(ps:List Phys)(ts:List Term)(gb:good w B)(pv:∀p∈ps,pvalid S p)(bb:boundOK B sq ps ts)(h:signCheck B sq ps ts=true):False:=by
 have signs:=coeffSigns B sq ps ts bb h
 have pp:∀p∈ps,0< qval (pmat p) w:=fun p hp=> physicalSound w nn ec bad S ss p (pv p hp)
 obtain ⟨_,_,_,v,_,q,hq,k,c⟩:=bb
 let f:=fun q:Term=>(q.2.2.2:ℝ)*qval (source B sq ps q.1 q.2.1 q.2.2.1) w
 have non:∀q∈ts,0≤ f q:=fun q hq=> mul_nonneg (by positivity) (sourceGood w B sq ps gb pp q (v q hq))
 have strict:0< f q:=by
  have t:=v q hq;have a:q.2.1< ps.length:=by rcases t with ⟨z,_⟩|⟨z,_⟩|⟨_,z⟩ <;> omega
  change 0<(q.2.2.2:ℝ)*qval (source B sq ps q.1 q.2.1 q.2.2.1) w
  norm_num[source,k];exact mul_pos (by exact_mod_cast c) (pp _ (getMem ps _ _ a))
 have pos:=listPositive ts f non ⟨q,hq,strict⟩
 have eq:qval (entrySum B sq ps ts) w=(ts.map f).sum:=by
  change qval (qsum ts (fun q i j=>(q.2.2.2:ℤ)*source B sq ps q.1 q.2.1 q.2.2.1 i j)) w=_
  rw[qsumEval];congr 1;apply List.map_congr_left;intro q _;rw[valScale];rfl
 have neg:qval (entrySum B sq ps ts) w≤0:=by
  unfold qval;apply sum_nonpos;intro i _;apply sum_nonpos;intro j _
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast signs i j) (nn i)) (nn j)
 rw[eq]at neg;exact (not_lt_of_ge neg) pos
end B2Child30_TwelveContradictionB30

namespace B2Child30_TwelveContextB30
open Finset B2Child30_H14Moment B2Child30_HostPhysical29 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30 B2Child30_TwelveContradictionB30 B2Child30_TwelveRawTermsB30
open B2Child30_TwelveRawB30 (Site Row mat bit)
def ord(i j:Site):Prop:=(i=0∧j=3)∨(i=1∧j=2)
instance(i j:Site):Decidable (ord i j):=by unfold ord;infer_instance
def Profile(w:Weights):Prop:=
 (∀i,0≤ w i)∧(∀i,5*w i≤ totalW w)∧(∀m:ℕ,Indep m→5*mass m w≤2*totalW w)∧
 (∀i j,ord i j→ w j≤ w i)∧EditCap w
inductive Recipe where
 | nonneg (i:Site)
 | atom (i:Site)
 | alpha (m:ℕ)
 | order (i j:Site)
 deriving DecidableEq
def recipe:Recipe→ Row
 | .nonneg i=> fun j=>100*bit (2^i.val) j
 | .atom i=> fun j=>20-100*bit (2^i.val) j
 | .alpha m=> fun j=>40-100*bit m j
 | .order i j=> fun k=>100*bit (2^i.val) k-100*bit (2^j.val) k
def recipeOK:Recipe→ Prop
 | .alpha m=> Indep m
 | .order i j=> ord i j
 | _=> True
instance(r:Recipe):Decidable (recipeOK r):=by cases r <;> unfold recipeOK <;> infer_instance
def rootRecipe:List Recipe:=[.nonneg 0, .nonneg 1, .nonneg 2, .nonneg 3, .nonneg 4, .nonneg 5, .nonneg 6, .nonneg 7, .nonneg 8, .nonneg 9, .nonneg 10, .nonneg 11, .atom 0, .atom 1, .atom 2, .atom 3, .atom 4, .atom 5, .atom 6, .atom 7, .atom 8, .atom 9, .atom 10, .atom 11, .alpha 31, .alpha 47, .alpha 83, .alpha 149, .alpha 209, .alpha 298, .alpha 322, .alpha 556, .alpha 644, .alpha 808, .alpha 1232, .alpha 2848, .alpha 3264, .alpha 3392, .alpha 3712, .alpha 3840, .order 0 3, .order 1 2]
def rootMasks:List ℕ:=[31, 47, 83, 149, 209, 298, 322, 556, 644, 808, 1232, 2848, 3264, 3392, 3712, 3840]
def rootRows:List Row:=rootRecipe.map recipe
lemma rootOK:∀r∈rootRecipe,recipeOK r:=by decide +kernel
lemma rootInd:∀m∈rootMasks,Indep m:=by decide +kernel
lemma massOne(w:Weights)(i:Site):mass (2^i.val) w=w i:=by
 have e:sites (2^i.val)={i}:=by ext j;simp [sites,Nat.testBit_two_pow,Fin.ext_iff,eq_comm]
 rw[massEq,e,sum_singleton]
lemma valBit(w:Weights)(m:ℕ):lval (bit m) w=mass m w:=by rw[bitEq];rfl
lemma valAff(w:Weights)(c t:ℤ)(m:ℕ):lval (fun i=> c+t*bit m i) w=(c:ℝ)*totalW w+(t:ℝ)*mass m w:=by
 have e:(fun i:Site=> c+t*bit m i)=(fun i:Site=> c*B2Child30_HostPhysical29.one i+t*bit m i):=by funext i;simp[B2Child30_HostPhysical29.one]
 rw[e,lAdd,lScale,lScale,lvalOne,valBit]
lemma valDiff(w:Weights)(c:ℤ)(a b:ℕ):lval (fun i=> c*bit a i-c*bit b i) w=(c:ℝ)*(mass a w-mass b w):=by
 have e:(fun i:Site=> c*bit a i-c*bit b i)=(fun i:Site=> c*bit a i+(-c)*bit b i):=by funext i;ring
 rw[e,lAdd,lScale,lScale,valBit,valBit];push_cast;ring
theorem recipeSound(w:Weights)(h:Profile w)(r:Recipe)(v:recipeOK r):0≤ lval (recipe r) w:=by
 obtain ⟨nn,atom,alpha,order,_⟩:=h
 cases r with
 | nonneg i=> simp only[recipe,lScale,valBit,massOne];positivity [nn i]
 | atom i=>
   have e:(fun j:Site=>20-100*bit (2^i.val) j)=(fun j:Site=>20+(-100)*bit (2^i.val) j):=by funext j;ring
   rw[recipe,e,valAff,massOne];norm_num;linarith only[atom i]
 | alpha m=>
   have e:(fun j:Site=>40-100*bit m j)=(fun j:Site=>40+(-100)*bit m j):=by funext j;ring
   rw[recipe,e,valAff];norm_num;linarith only[alpha m v]
 | order i j=> simp only[recipe,valDiff,massOne];norm_num;linarith only[order i j v]
def smallRow(m:ℕ):Row:=fun i=>50-100*bit m i
lemma smallGood(w:Weights)(m:ℕ)(h:TwelveSmallB30 w m):0≤ lval (smallRow m) w:=by
 have e:(fun j:Site=>50-100*bit m j)=(fun j:Site=>50+(-100)*bit m j):=by funext j;ring
 unfold TwelveSmallB30 at h;unfold smallRow;rw[e,valAff];norm_num;linarith
def rows(path:List ℕ):List Row:=rootRows++path.map smallRow
def masks(path:List ℕ):List ℕ:=rootMasks++path
def PathSmall(w:Weights)(path:List ℕ):Prop:=∀m∈path,TwelveSmallB30 w m
lemma rowsGood(w:Weights)(pr:Profile w)(path:List ℕ)(h:PathSmall w path):good w (rows path):=by
 intro r hr
 rcases List.mem_append.mp hr with hroot|hpath
 · obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hroot
   exact recipeSound w pr s (rootOK s hs)
 · obtain ⟨m,hm,rfl⟩:=List.mem_map.mp hpath
   exact smallGood w m (h m hm)
lemma masksGood(w:Weights)(pr:Profile w)(path:List ℕ)(h:PathSmall w path):∀m∈masks path,TwelveSmallB30 w m:=by
 intro m hm;rcases List.mem_append.mp hm with hm|hm
 · have q:=pr.2.2.1 m (rootInd m hm);have tn:0≤ totalW w:=sum_nonneg (fun i _=> pr.1 i);unfold TwelveSmallB30;linarith
 · exact h m hm
lemma branch(w:Weights)(m:ℕ):TwelveSmallB30 w m∨TwelveSmallB30 w (cpl m):=by
 by_cases h:TwelveSmallB30 w m
 · exact Or.inl h
 · right;unfold TwelveSmallB30 at h ⊢;rw[massCompl];linarith
lemma addPath(w:Weights)(path:List ℕ)(h:PathSmall w path)(m:ℕ)(s:TwelveSmallB30 w m):PathSmall w (path++[m]):=by
 intro j hj;rcases List.mem_append.mp hj with q|q
 · exact h j q
 · simpa only[List.mem_singleton.mp q]using s
def restrictRows(path:List ℕ)(ix:List ℕ):List Row:=ix.map (B2Child30_TwelveRawB30.get (rows path))
set_option maxHeartbeats 1500000 in
theorem leaf(w:Weights)(pr:Profile w)(bad:¬Sol mat w)(path:List ℕ)(h:PathSmall w path)
 (ix:List ℕ)(sq:List Row)(ps:List Phys)(ts:List Term)
 (pv:∀p∈ps,pvalid (masks path) p)(bb:boundOK (restrictRows path ix) sq ps ts)(num:signCheck (restrictRows path ix) sq ps ts=true):False:=by
 have gb:good w (restrictRows path ix):=by
  intro r hr;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hr
  exact get_good w _ (rowsGood w pr path h) i
 exact contradiction w pr.1 pr.2.2.2.2 bad _ (masksGood w pr path h) _ sq ps ts gb pv bb num
end B2Child30_TwelveContextB30

namespace B2Child30_GramBitLanes30
open B2Child30_ErdosGramLanes
lemma intPowNat(b:ℕ):((2:ℕ)^b:ℤ)=(2:ℤ)^b:=by norm_num
theorem encBit {n:ℕ}(b:ℕ)(f:Fin n→ℤ)(h:∀i,0≤ f i∧f i<(2:ℤ)^b)(i:Fin n)(k:ℕ)(hk:k< b):
 (enc ((2:ℤ)^b) f).toNat.testBit (b*i.val+k)=(f i).toNat.testBit k:=by
 induction n with
 | zero=> exact Fin.elim0 i
 | succ n ih=>
  have bp:0<(2:ℤ)^b:=by positivity
  let g:Fin n→ℤ:=fun j=> f j.succ
  have gn:0≤ enc ((2:ℤ)^b) g:=(smallDigits _ bp g (fun j=> h j.succ)).1
  have hn:0≤ enc ((2:ℤ)^b) f:=(smallDigits _ bp f h).1
  have e:(enc ((2:ℤ)^b) f).toNat=2^b*(enc ((2:ℤ)^b) g).toNat+(f 0).toNat:=by
   apply Int.ofNat.inj
   change ((enc ((2:ℤ)^b) f).toNat:ℤ)=((2^b*(enc ((2:ℤ)^b) g).toNat+(f 0).toNat:ℕ):ℤ)
   push_cast
   rw[Int.toNat_of_nonneg hn,Int.toNat_of_nonneg gn,Int.toNat_of_nonneg (h 0).1,encSucc]
   unfold g;ring
  have lt:(f 0).toNat<2^b:=by
   have q:=h 0
   exact_mod_cast (show ((f 0).toNat:ℤ)<((2:ℕ)^b:ℤ) by rw[Int.toNat_of_nonneg q.1,intPowNat];exact q.2)
  have ih0:=ih g (fun j=> h j.succ)
  refine Fin.cases ?_ (fun j=>?_) i
  · rw[e,Nat.testBit_two_pow_mul_add _ lt];simp[hk]
  · have a:b≤ b*j.succ.val+k:=by simp only[Fin.val_succ,Nat.mul_add,mul_one];omega
    have d:b*j.succ.val+k-b=b*j.val+k:=by simp only[Fin.val_succ,Nat.mul_add,mul_one];omega
    rw[e,Nat.testBit_two_pow_mul_add _ lt,if_neg (not_lt_of_ge a),d]
    exact ih0 j
theorem matBit {n:ℕ}(b:ℕ)(f:Fin n→ Fin n→ℤ)(h:∀i j,0≤ f i j∧f i j<(2:ℤ)^b)(i j:Fin n)(k:ℕ)(hk:k< b):
 (encMat ((2:ℤ)^b) f).toNat.testBit (b*(n*i.val+j.val)+k)=(f i j).toNat.testBit k:=by
 have bp:0<(2:ℤ)^b:=by positivity
 let g:Fin n→ℤ:=fun i=> enc ((2:ℤ)^b) (f i)
 have gh:∀i,0≤ g i∧g i<(2:ℤ)^(b*n):=by intro i;rw[pow_mul];exact smallDigits _ bp _ (h i)
 have hi:b*j.val+k< b*n:=by
  have q:=Nat.mul_lt_mul_of_pos_left j.isLt (by omega:0< b)
  have x:=Nat.mul_le_mul_left b (by omega:j.val+1≤ n)
  simp only[Nat.mul_add,mul_one]at x;omega
 have e:encMat ((2:ℤ)^b) f=enc ((2:ℤ)^(b*n)) g:=by unfold encMat g;rw[pow_mul]
 rw[e,show b*(n*i.val+j.val)+k=(b*n)*i.val+(b*j.val+k) by ring,encBit (b*n) g gh i _ hi]
 exact encBit b (f i) (h i) j k hk
theorem highDigit (x:ℤ)(hx:0≤ x)(lt:x<(2:ℤ)^128)(no:x.toNat.testBit 127=false):x≤(2:ℤ)^127-1:=by
 have h:x.toNat<2^128:=by exact_mod_cast (show (x.toNat:ℤ)<((2:ℕ)^128:ℤ) by rw[Int.toNat_of_nonneg hx,intPowNat];exact lt)
 have l:x.toNat<2^127:=by
  by_contra! hge
  have q:=Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hge (by simpa using h)
  rw[q]at no;contradiction
 have p:((x.toNat:ℕ):ℤ)<((2:ℕ)^127:ℤ):=by exact_mod_cast l
 rw[Int.toNat_of_nonneg hx,intPowNat]at p;omega
theorem allComplete {n:ℕ}(b:ℤ)(bp:0< b)(P:ℤ→ Bool)(f:Fin n→ℤ)
 (h:∀i,0≤ f i∧f i< b)(ok:∀i,P (f i)=true):allDigits n b P (enc b f)=true:=by
 induction n with
 | zero=> rfl
 | succ n ih=>
  have h0:=h 0
  rw[encSucc]
  simp only[allDigits,Bool.and_eq_true,Int.add_mul_emod_self_right,Int.emod_eq_of_lt h0.1 h0.2,
     Int.add_mul_ediv_right _ _ bp.ne',Int.ediv_eq_zero_of_lt h0.1 h0.2,zero_add]
  exact ⟨ok 0,ih (fun i:Fin n=> f i.succ) (fun i=> h i.succ) (fun i=> ok i.succ)⟩
theorem matComplete {n:ℕ}(b C:ℤ)(bp:0< b)(A:Fin n→ Fin n→ℤ)
 (bound:∀i j,0≤ A i j+C∧A i j+C< b)(ok:∀i j,A i j≤0):
 checkMat n b C (encMat b (fun i j=> A i j+C))=true:=by
 apply allComplete (b^n) (pow_pos bp _) (fun r=> allDigits n b (fun z=> decide (z≤ C)) r)
  (fun i=> enc b (fun j=> A i j+C)) (fun i=> smallDigits b bp _ (bound i))
 intro i;apply allComplete b bp (fun z=> decide (z≤ C)) _ (bound i)
 intro j;apply decide_eq_true;have h:=ok i j;omega
end B2Child30_GramBitLanes30

namespace B2Child30_GramBitHadamard30
open B2Child30_ErdosGramLanes B2Child30_GramBitLanes30
abbrev M:=Fin 12→ Fin 12→ Int
def Binary(A:M):Prop:=∀i j,A i j=0∨A i j=1
lemma binaryBound(A:M)(h:Binary A):∀i j,0≤ A i j∧A i j<(2:ℤ)^128:=by
 intro i j;rcases h i j with z|z <;> rw[z] <;> norm_num
lemma totalBound(A:M)(h:Binary A):0≤ encMat ((2:ℤ)^128) A ∧ encMat ((2:ℤ)^128) A < (2:ℤ)^18432:=by
 have b:0<(2:ℤ)^128:=by positivity
 have z:=smallDigits (((2:ℤ)^128)^12) (pow_pos b _) (fun i:Fin 12=> enc ((2:ℤ)^128) (A i))
  (fun i=> smallDigits _ b _ (binaryBound A h i))
 change 0≤ encMat ((2:ℤ)^128) A∧encMat ((2:ℤ)^128) A<(((2:ℤ)^128)^12)^12 at z
 rw[←pow_mul,←pow_mul]at z
 exact z
lemma productBinary(A B:M)(ha:Binary A)(hb:Binary B):Binary (fun i j=> A i j*B i j):=by
 intro i j;rcases ha i j with a|a <;> rcases hb i j with b|b <;> simp[a,b]
lemma powBoundUp {k t a:Nat}(h:k≤ t)(ha:a<2^k):a<2^t:=ha.trans_le (Nat.pow_le_pow_right (by decide) h)
set_option maxHeartbeats 5000000 in
theorem hadamard(A B:M)(ha:Binary A)(hb:Binary B):
 encMat ((2:ℤ)^128) (fun i j=> A i j*B i j)=
 ((encMat ((2:ℤ)^128) A).toNat&&&(encMat ((2:ℤ)^128) B).toNat:Nat):=by
 let C:M:=fun i j=> A i j*B i j
 have hc:Binary C:=productBinary A B ha hb
 have za:=totalBound A ha;have zb:=totalBound B hb;have zc:=totalBound C hc
 have ca:(encMat ((2:ℤ)^128) A).toNat<2^18432:=by exact_mod_cast (show ((encMat ((2:ℤ)^128) A).toNat:ℤ)<((2:ℕ)^18432:ℤ) by rw[Int.toNat_of_nonneg za.1,intPowNat];exact za.2)
 have cb:(encMat ((2:ℤ)^128) B).toNat<2^18432:=by exact_mod_cast (show ((encMat ((2:ℤ)^128) B).toNat:ℤ)<((2:ℕ)^18432:ℤ) by rw[Int.toNat_of_nonneg zb.1,intPowNat];exact zb.2)
 have cc:(encMat ((2:ℤ)^128) C).toNat<2^18432:=by exact_mod_cast (show ((encMat ((2:ℤ)^128) C).toNat:ℤ)<((2:ℕ)^18432:ℤ) by rw[Int.toNat_of_nonneg zc.1,intPowNat];exact zc.2)
 have eq:(encMat ((2:ℤ)^128) C).toNat=(encMat ((2:ℤ)^128) A).toNat&&&(encMat ((2:ℤ)^128) B).toNat:=by
  apply Nat.eq_of_testBit_eq
  intro t
  rw[Nat.testBit_and]
  by_cases low:t<18432
  · let i:Fin 12:=⟨t/1536,by omega⟩
    let j:Fin 12:=⟨(t/128)%12,Nat.mod_lt _ (by decide)⟩
    let k:=t%128
    have hk:k<128:=Nat.mod_lt _ (by decide)
    have de:t=128*(12*i.val+j.val)+k:=by
     dsimp only[i,j,k]
     have h:(t/128)/12=t/1536:=by rw[Nat.div_div_eq_div_mul]
     omega
    rw[de,matBit 128 A (binaryBound A ha),matBit 128 B (binaryBound B hb),matBit 128 C (binaryBound C hc)]
    unfold C
    rcases ha i j with a|a <;> rcases hb i j with b|b <;> simp[a,b]
    all_goals exact hk
  · have d:18432≤ t:=Nat.le_of_not_gt low
    have a:=powBoundUp d ca
    have b:=powBoundUp d cb
    have c:=powBoundUp d cc
    rw[Nat.testBit_lt_two_pow a,Nat.testBit_lt_two_pow b,Nat.testBit_lt_two_pow c];rfl
 change encMat ((2:ℤ)^128) C=_
 rw[←eq,Int.toNat_of_nonneg zc.1]
end B2Child30_GramBitHadamard30

namespace B2Child30_TwelveFastB30
open B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawTermsB30 B2Child30_TwelvePackedB30
open B2Child30_H14Moment hiding masked
open B2Child30_TwelveRawB30 (Site Row Mat Code mat row radix pad matFast vec codeSym one bit masked nbr adj gRow thin badPivot encFast)
open B2Child30_ErdosGramLanes B2Child30_GramBitLanes30 B2Child30_GramBitHadamard30

def topMask:Nat:=0x800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000
def adjCode:Int:=0x100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def onesCode:Int:=0x10000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001
def oneVec:Code:=(0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001,0x10000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001)
lemma topBit:∀i j:Fin 12,topMask.testBit (128*(12*i.val+j.val)+127)=true:=by decide +kernel
lemma adjCodeEq:adjCode=matFast mat:=by decide +kernel
lemma onesCodeEq:onesCode=matFast (fun _ _=>1):=by decide +kernel
lemma oneVecEq:oneVec=vec one:=by decide +kernel

def signMask(B sq:List Row)(ps:List Phys)(ts:List Term):Bool:=
 decide (((packed B sq ps ts+matFast (fun _ _=> pad)).toNat&&&topMask)=0)
set_option maxHeartbeats 3000000 in
theorem maskToSign(B sq:List Row)(ps:List Phys)(ts:List Term)(bb:boundOK B sq ps ts)(s:signMask B sq ps ts=true):signCheck B sq ps ts=true:=by
 obtain ⟨hb,hs,hp,v,bd,strict⟩:=bb
 have bound(i j:Fin 12):0≤ entrySum B sq ps ts i j+pad∧entrySum B sq ps ts i j+pad< radix:=by
  have h:=abs_le.mp ((sumBound B sq ps hb hs hp ts v i j).trans bd)
  constructor <;> norm_num[pad,radix]at h ⊢ <;> omega
 unfold signMask at s
 have se:=of_decide_eq_true s
 rw[packedEq B sq ps ts v,matEq,←matAdd]at se
 have signs(i j:Fin 12):entrySum B sq ps ts i j≤0:=by
  have b:=congrArg (fun z:Nat=> z.testBit (128*(12*i.val+j.val)+127)) se
  simp only[Nat.testBit_and,topBit,Bool.and_true,Nat.zero_testBit]at b
  have x:=matBit 128 (fun i j=> entrySum B sq ps ts i j+pad) bound i j 127 (by decide)
  unfold radix at b;rw[x]at b
  have q:=highDigit _ (bound i j).1 (bound i j).2 b
  unfold pad at q;omega
 unfold signCheck;rw[packedEq B sq ps ts v,matEq,←matAdd]
 change checkMat 12 radix pad (encMat radix (fun i j=> entrySum B sq ps ts i j+pad))=true
 exact matComplete radix pad (by norm_num[radix]) _ bound signs

lemma bitBinary(m:Nat)(i:Site):bit m i=0∨bit m i=1:=by unfold bit;split <;> simp
lemma matBinary:Binary mat:=by intro i j;unfold mat;split <;> simp
lemma maskBinary(m:Nat):Binary (fun i j=> bit m i*bit m j):=by
 intro i j;rcases bitBinary m i with a|a <;> rcases bitBinary m j with b|b <;> simp[a,b]
lemma maskedEq(m:Nat):masked m=fun i j=> mat i j*(bit m i*bit m j):=by
 funext i j;unfold masked bit;cases m.testBit i.val <;> cases m.testBit j.val <;> simp
lemma nbrEq(m:Nat)(j:Site):nbr m j=bit (m&&&gRow j):=by
 funext i;unfold nbr bit mat adj;rw[Nat.testBit_and]
 cases m.testBit i.val <;> cases (gRow j).testBit i.val <;> simp

def add(a b:Code):Code:=(a.1+b.1,a.2+b.2)
def scale(k:Int)(a:Code):Code:=(k*a.1,k*a.2)
def sub(a b:Code):Code:=add a (scale (-1) b)
lemma vecAdd(a b:Row):vec (fun i=> a i+b i)=add (vec a) (vec b):=by unfold vec add;rw[encEq,encEq,encAdd,encAdd];simp only[encEq]
lemma vecScale(k:Int)(a:Row):vec (fun i=> k*a i)=scale k (vec a):=by unfold vec scale;rw[encEq,encEq,encMul,encMul];simp only[encEq]
lemma vecSub(a b:Row):vec (fun i=> a i-b i)=sub (vec a) (vec b):=by
 have e:(fun i=> a i-b i)=(fun i=> a i+(-1)*b i):=by funext i;ring
 rw[e,vecAdd,vecScale];rfl
lemma constVec(k:Int):vec (fun _=> k)=scale k oneVec:=by rw[oneVecEq,←vecScale];congr 1;funext i;unfold one;ring

def spread:(n:Nat)→ Int→ Nat→ Int
 | 0,_,_=>0
 | n+1,b,m=>(if m.testBit 0 then 1 else 0)+b*spread n b (m/2)
lemma spreadEq(n:Nat)(b:Int)(m:Nat):spread n b m=encFast n b (fun i=> if m.testBit i.val then 1 else 0):=by
 induction n generalizing m with
 | zero=> rfl
 | succ n ih=>
  rw[spread,encFast,ih]
  have e:(fun i:Fin n=> if (m/2).testBit i.val then (1:ℤ) else 0)=(fun i:Fin n=> if m.testBit i.succ.val then (1:ℤ) else 0):=by funext i;rw[Fin.val_succ,Nat.testBit_succ]
  rw[e];rfl
def maskVec(m:Nat):Code:=(spread 12 (radix^12) m,spread 12 radix m)
lemma maskVecEq(m:Nat):maskVec m=vec (bit m):=by unfold maskVec vec bit;rw[spreadEq,spreadEq]

def recipeCode:Recipe→ Code
 | .nonneg i=> scale 100 (maskVec (2^i.val))
 | .atom i=> sub (scale 20 oneVec) (scale 100 (maskVec (2^i.val)))
 | .alpha m=> sub (scale 40 oneVec) (scale 100 (maskVec m))
 | .order i j=> sub (scale 100 (maskVec (2^i.val))) (scale 100 (maskVec (2^j.val)))
lemma recipeCodeEq(r:Recipe):recipeCode r=vec (recipe r):=by
 cases r <;> simp only[recipeCode,recipe,maskVecEq,←constVec,vecSub,vecScale]
def smallCode(m:Nat):Code:=sub (scale 50 oneVec) (scale 100 (maskVec m))
lemma smallCodeEq(m:Nat):smallCode m=vec (smallRow m):=by
 unfold smallCode smallRow;rw[maskVecEq,←constVec,←vecScale,←vecSub]
def codeRows(path:List Nat):List Code:=rootRecipe.map recipeCode++path.map smallCode
lemma codeRowsEq(path:List Nat):codeRows path=(rows path).map vec:=by
 unfold codeRows rows rootRows
 rw[List.map_append,List.map_map,List.map_map]
 have h1:rootRecipe.map recipeCode=rootRecipe.map (vec ∘ recipe):=
  List.map_congr_left (fun q _=> recipeCodeEq q)
 have h2:path.map smallCode=path.map (vec ∘ smallRow):=
  List.map_congr_left (fun q _=> smallCodeEq q)
 rw[h1,h2]
def rowCodes(path ix:List Nat):List Code:=ix.map (fun k=>((codeRows path)[k]?.getD (0,0)))
lemma rowCodesEq(path ix:List Nat):rowCodes path ix=(restrictRows path ix).map vec:=by
 unfold rowCodes restrictRows;rw[codeRowsEq,List.map_map];apply List.map_congr_left;intro k _
 unfold B2Child30_TwelveRawB30.get;rw[List.getElem?_map];cases h:(rows path)[k]? <;> simp [h,vec,encFast]

def maskedFast(m:Nat):Int:=(adjCode.toNat&&&((maskVec m).1*(maskVec m).2).toNat:Nat)
lemma maskedFastEq(m:Nat):maskedFast m=matFast (masked m):=by
 unfold maskedFast;rw[adjCodeEq,matEq,matEq,maskedEq,maskVecEq]
 have v:(vec (bit m)).1*(vec (bit m)).2=encMat radix (fun i j=> bit m i*bit m j):=by unfold vec;rw[encEq,encEq,matOut]
 rw[v];exact (hadamard mat _ matBinary (maskBinary m)).symm
def outerCode(a b:Nat):Int:=(adjCode.toNat&&&((maskVec a).1*(maskVec b).2).toNat:Nat)
lemma outerCodeEq(a b:Nat):outerCode a b=encMat radix (fun i j=> mat i j*(bit a i*bit b j)):=by
 unfold outerCode;rw[adjCodeEq,matEq,maskVecEq,maskVecEq]
 have v:(vec (bit a)).1*(vec (bit b)).2=encMat radix (fun i j=> bit a i*bit b j):=by unfold vec;simp only[encEq,matOut]
 rw[v]
 have h:Binary (fun i j=> bit a i*bit b j):=by intro i j;rcases bitBinary a i with h|h <;> rcases bitBinary b j with k|k <;> simp[h,k]
 exact (hadamard mat _ matBinary h).symm
def crossSymCode(a b:Nat):Int:=outerCode a b+outerCode b a
lemma crossSymCodeEq(a b:Nat):crossSymCode a b=encMat radix (fun i j=> mat i j*B2Child30_TwelveRawB30.sym (bit a) (bit b) i j):=by
 unfold crossSymCode;rw[outerCodeEq,outerCodeEq,←matAdd];congr 1;funext i j;unfold B2Child30_TwelveRawB30.sym;ring
def crossCode(a b:Nat):Int:=crossSymCode a b-maskedFast (a&&&b)
lemma crossCodeEq(a b:Nat):crossCode a b=encMat radix (cross a b):=by
 unfold crossCode;rw[crossSymCodeEq,maskedFastEq,matEq,maskedEq]
 have e:cross a b=fun i j=> mat i j*B2Child30_TwelveRawB30.sym (bit a) (bit b) i j+(-1)*(mat i j*(bit (a&&&b) i*bit (a&&&b) j)):=by
  funext i j;unfold cross B2Child30_TwelveRawB30.sym bit;rw[Nat.testBit_and,Nat.testBit_and]
  cases a.testBit i.val <;> cases a.testBit j.val <;> cases b.testBit i.val <;> cases b.testBit j.val <;> simp
  ring
 rw[e,matAdd,matMul];ring
def nbrVec(m:Nat)(j:Site):Code:=maskVec (m&&&gRow j)
lemma nbrVecEq(m:Nat)(j:Site):nbrVec m j=vec (nbr m j):=by unfold nbrVec;rw[maskVecEq,nbrEq]
def pivotFast(m:Nat)(j:Site):Int:=25*(2*maskedFast m+codeSym oneVec (nbrVec m j)-2*codeSym (maskVec m) (nbrVec m j))-2*onesCode
lemma pivotFastEq(m:Nat)(j:Site):pivotFast m j=matFast (badPivot (m,j)):=by
 unfold pivotFast;rw[maskedFastEq,oneVecEq,nbrVecEq,maskVecEq,onesCodeEq,matEq,matEq,matEq,symCodeEq,symCodeEq]
 have e:badPivot (m,j)=fun a b=>25*(2*masked m a b+B2Child30_H14Moment.sym one (nbr m j) a b+(-2)*B2Child30_H14Moment.sym (bit m) (nbr m j) a b)+(-2)*1:=by
  funext a b;unfold badPivot B2Child30_H14Moment.sym B2Child30_TwelveRawB30.sym;ring
 rw[e,matAdd,matMul,matAdd,matAdd,matMul,matMul,matMul];ring
def thinFast(m:Nat):Int:=25*maskedFast m-2*codeSym (maskVec m) (maskVec m)
lemma thinFastEq(m:Nat):thinFast m=matFast (thin m):=by
 unfold thinFast;rw[maskedFastEq,maskVecEq,matEq,matEq,symCodeEq]
 have e:thin m=fun i j=>25*masked m i j+(-2)*B2Child30_H14Moment.sym (bit m) (bit m) i j:=by funext i j;unfold thin B2Child30_H14Moment.sym B2Child30_TwelveRawB30.sym;ring
 rw[e,matAdd,matMul,matMul];ring
def tangentCode(a b t:Nat):Int:=(50-(t:Int))^2*crossCode a b-2*codeSym (maskVec b) (add (scale (50-2*(t:Int)) oneVec) (scale 100 (maskVec a)))
lemma tangentCodeEq(a b t:Nat):tangentCode a b t=matFast (tangentMat a b t):=by
 unfold tangentCode;rw[crossCodeEq,maskVecEq,maskVecEq,←constVec,←vecScale,←vecAdd,symCodeEq,matEq]
 have e:tangentMat a b t=fun i j=>(50-(t:Int))^2*cross a b i j+(-2)*B2Child30_H14Moment.sym (bit b) (fun q=>50-2*(t:Int)+100*bit a q) i j:=by funext i j;unfold tangentMat B2Child30_TwelveRawB30.sym B2Child30_H14Moment.sym;ring
 rw[e,matAdd,matMul,matMul];ring
def pCross:Phys→ Int
 | .pivot m j=> pivotFast m j
 | .thin m=> thinFast m
 | .tangent a b t=> tangentCode a b t
 | p=> matFast (pmat p)
lemma pCrossEq(p:Phys):pCross p=matFast (pmat p):=by
 cases p <;> simp only[pCross,pmat,pivotFastEq,thinFastEq,tangentCodeEq]

def decode(q:ℕ):Term:=(q%3,(q/3)%512,(q/(3*512))%512,q/(3*512*512))
structure WitnessData where
 ix : List Nat
 sq : List (Array Int)
 ps : List (Phys×Nat×Nat)
 ts : List Nat
def phys(d:WitnessData):List Phys:=d.ps.map Prod.fst
def guardAt(S:List Nat)(m k:Nat):Prop:=k< S.length∧m&&&(S[k]?.getD 0)=m
instance(S:List Nat)(m k:Nat):Decidable (guardAt S m k):=by unfold guardAt;infer_instance
lemma guardAtSound(S:List Nat)(m k:Nat)(h:guardAt S m k):guard S m:=
 ⟨S[k]?.getD 0,getMem S _ _ h.1,h.2⟩
def indFast(m:Nat):Prop:=∀i:Site,m.testBit i.val=true→ m&&&gRow i=0
instance(m:Nat):Decidable (indFast m):=by unfold indFast;infer_instance
lemma indFastSound(m:Nat)(h:indFast m):Indep m:=by
 intro i j mi mj
 have z:=congrArg (fun q:Nat=> q.testBit j.val) (h i mi)
 rw[Nat.testBit_and,mj,Bool.true_and,Nat.zero_testBit]at z
 unfold mat adj;rw[z];rfl
lemma disjointFast(a b:Nat)(h:a&&&b=0):disj a b:=by
 intro i ai
 have z:=congrArg (fun q:Nat=> q.testBit i.val) h
 rw[Nat.testBit_and,ai,Bool.true_and,Nat.zero_testBit]at z;exact z
def speedWitness(S:List Nat)(p:Phys)(a b:Nat):Prop:=
 match p with
 | .pivot m i=> m.testBit i.val=false∧guardAt S m a∧guardAt S (cpl (m|||2^i.val)) b
 | .thin m=> guardAt S (cpl m) a
 | .tangent m n t=> indFast m∧indFast n∧m&&&n=0∧t<50∧guardAt S (cpl (m|||n)) a
 | .paired m l t=> indFast m∧m&&&l=0∧∀i:Site,0≤ row t i∧row t i≤100
 | .defect _=> True
instance(S:List Nat)(p:Phys)(a b:Nat):Decidable (speedWitness S p a b):=by cases p <;> unfold speedWitness <;> infer_instance
lemma speedWitnessSound(S:List Nat)(p:Phys)(a b:Nat)(h:speedWitness S p a b):pvalid S p:=by
 cases p with
 | pivot m i=> exact ⟨h.1,guardAtSound _ _ _ h.2.1,guardAtSound _ _ _ h.2.2⟩
 | thin m=> exact guardAtSound _ _ _ h
 | tangent m n t=> exact ⟨indFastSound _ h.1,indFastSound _ h.2.1,disjointFast _ _ h.2.2.1,h.2.2.2.1,guardAtSound _ _ _ h.2.2.2.2⟩
 | paired m l t=> exact ⟨indFastSound _ h.1,h.2.1,h.2.2⟩
 | defect _=> trivial
lemma physicalOK(S:List Nat)(p:Phys)(h:pvalid S p):physOK p:=by
 cases p with
 | pivot m i=> trivial
 | thin m=> trivial
 | tangent a b t=> exact h.2.2.2.1
 | paired m l t=> exact ⟨h.2.1,h.2.2⟩
 | defect _=> trivial
lemma recipeBound(r:Recipe):rowOK (recipe r):=by
 intro i;cases r with
 | nonneg j=> have a:=bitBound (2^j.val) i;simp only[recipe];constructor <;> linarith only[a.1,a.2]
 | atom j=> have a:=bitBound (2^j.val) i;simp only[recipe];constructor <;> linarith only[a.1,a.2]
 | alpha m=> have a:=bitBound m i;simp only[recipe];constructor <;> linarith only[a.1,a.2]
 | order j k=> have a:=bitBound (2^j.val) i;have b:=bitBound (2^k.val) i;simp only[recipe];constructor <;> linarith only[a.1,a.2,b.1,b.2]
lemma smallBound(m:Nat):rowOK (smallRow m):=by
 intro i;have a:=bitBound m i;unfold smallRow;constructor <;> linarith only[a.1,a.2]
lemma allRows(path:List Nat):∀r∈rows path,rowOK r:=by
 intro r hr
 rcases List.mem_append.mp hr with hroot|hpath
 · obtain ⟨s,_,rfl⟩:=List.mem_map.mp hroot;exact recipeBound s
 · obtain ⟨m,_,rfl⟩:=List.mem_map.mp hpath;exact smallBound m
lemma selectionBound(path ix:List Nat):∀r∈restrictRows path ix,rowOK r:=by
 intro r hr;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hr
 by_cases hk:i<(rows path).length
 · exact allRows path _ (getMem _ _ _ hk)
 · unfold B2Child30_TwelveRawB30.get;rw[List.getElem?_eq_none_iff.mpr (by omega)];intro i;norm_num

def rawValid(n s p:Nat)(q:Term):Prop:=
 (q.1=0∧q.2.1< n∧q.2.2.1< n)∨(q.1=1∧q.2.1< s)∨(q.1=2∧q.2.1< p)
instance(n s p:Nat)(q:Term):Decidable (rawValid n s p q):=by unfold rawValid;infer_instance
def rawBound(d:WitnessData)(ts:List Term):Prop:=
 (∀s∈d.sq,rowOK (row s))∧(∀q∈ts,rawValid d.ix.length d.sq.length d.ps.length q)∧
 ((ts.map fun q=>(q.2.2.2:Int)).sum)*25000≤ pad∧∃q∈ts,q.1=2∧0< q.2.2.2
instance(d:WitnessData)(ts:List Term):Decidable (rawBound d ts):=by unfold rawBound;infer_instance
def packCross(path ix:List Nat)(sq:List Row)(ps:List Phys)(ts:List Term):Int:=
 let b:=rowCodes path ix
 let s:=sq.map vec
 let p:=ps.map pCross
 (ts.map (fun q=>(q.2.2.2:Int)*codeSource b s p q.1 q.2.1 q.2.2.1)).sum
lemma packCrossEq(path ix:List Nat)(sq:List Row)(ps:List Phys)(ts:List Term):packCross path ix sq ps ts=packed (restrictRows path ix) sq ps ts:=by
 have e:ps.map pCross=ps.map (fun p=> matFast (pmat p)):=by apply List.map_congr_left;intro p _;exact pCrossEq p
 unfold packCross packed;rw[rowCodesEq,e]
def signCross(path ix:List Nat)(sq:List Row)(ps:List Phys)(ts:List Term):Bool:=
 decide (((packCross path ix sq ps ts+pad*onesCode).toNat&&&topMask)=0)
lemma signCrossEq(path ix:List Nat)(sq:List Row)(ps:List Phys)(ts:List Term):signCross path ix sq ps ts=signMask (restrictRows path ix) sq ps ts:=by
 unfold signCross signMask;rw[packCrossEq,onesCodeEq,matEq,matEq];congr 3
def leafCross(path:List Nat)(d:WitnessData):Bool:=
 let ts:=d.ts.map decode
 decide ((∀p∈d.ps,speedWitness (masks path) p.1 p.2.1 p.2.2)∧rawBound d ts) && signCross path d.ix (d.sq.map row) (phys d) ts
theorem leafCrossSound(w:Weights)(pr:Profile w)(bad:¬Sol mat w)(path:List Nat)(h:PathSmall w path)(d:WitnessData)(ok:leafCross path d=true):False:=by
 unfold leafCross at ok;dsimp only at ok;simp only[Bool.and_eq_true]at ok
 obtain ⟨a,b⟩:=ok;obtain ⟨pv,bd⟩:=of_decide_eq_true a
 have pvalid0:∀p∈phys d,pvalid (masks path) p:=by
  intro p hp;obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp;exact speedWitnessSound _ _ _ _ (pv q hq)
 obtain ⟨hs,hv,hb,ht⟩:=bd
 have bb:boundOK (restrictRows path d.ix) (d.sq.map row) (phys d) (d.ts.map decode):=
  ⟨selectionBound path d.ix,
   fun v hv0=> by obtain ⟨s,hm,rfl⟩:=List.mem_map.mp hv0;exact hs s hm,
   fun p hp=> physicalOK (masks path) p (pvalid0 p hp),
   fun q hq=> by have k:=hv q hq;simpa only[valid,rawValid,restrictRows,phys,List.length_map] using k,
   hb,ht⟩
 rw[signCrossEq]at b
 exact leaf w pr bad path h d.ix (d.sq.map row) (phys d) (d.ts.map decode) pvalid0 bb (maskToSign _ _ _ _ bb b)

inductive WitnessTree where
 | leaf(d:WitnessData)
 | split(m:Nat)(left right:WitnessTree)
def checkCross(path:List Nat):WitnessTree→ Bool
 | .leaf d=> leafCross path d
 | .split m l r=> checkCross (path++[m]) l && checkCross (path++[cpl m]) r
theorem soundCross(w:Weights)(pr:Profile w)(bad:¬Sol mat w)(path:List Nat)(h:PathSmall w path)(t:WitnessTree)(ok:checkCross path t=true):False:=by
 induction t generalizing path with
 | leaf d=> exact leafCrossSound w pr bad path h d ok
 | split m l r il ir=>
   change (checkCross (path++[m]) l && checkCross (path++[cpl m]) r)=true at ok
   simp only[Bool.and_eq_true]at ok;obtain ⟨a,b⟩:=ok
   rcases branch w m with h0|h1
   · exact il _ (addPath w path h m h0) a
   · exact ir _ (addPath w path h (cpl m) h1) b
end B2Child30_TwelveFastB30

namespace B2Child30_Chunk_0
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 378, 567, 303, 63, 1237, 1685, 1692, 355]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 319 (.split 1235 (.split 1964 (.leaf {ix:=[3,4,5,10,13,14,18,19,21,24,25,27,28,30,31,32,35,36,37,38,39,40,41,42,43,44,45,52,53,54],sq:=[#[86,-57,-57,100,68,27,-89,15,-3,6,3,48],#[11,3,3,19,-31,100,34,-12,-32,-63,1,11],#[54,-39,-39,-100,-64,35,-21,-13,66,29,-8,54]],ps:=[(.thin 2724,17,0),(.pivot 3264 9,12,26),(.pivot 1371 11,17,28),(.pivot 1363 11,17,28),(.pivot 1235 11,27,28),(.pivot 676 11,28,17),(.paired 808 3264 #[50,50,50,0,50,22,50,50,79,50,50,50],0,0),(.paired 3264 800 #[50,50,50,50,50,50,50,61,50,50,100,100],0,0),(.defect #[4,4,1,1,4,1,2,0,0,3,0,0],0,0)],ts:=[1885111296,38168716803,2538620934,23414455305,1343244297,3524027913,184057353,14755070985,4602233868,5023743006,17814282270,2110817310,3612114468,7664590887,11095795239,10925137962,9323175984,6659533872,23202135600,11310498864,1037331507,24864652851,52215186483,269778489,1814332473,187992624,21228194355,2184745017,16559150595,5990290950,1324389936,11453634102,2162726460,3908606991,3641220117,6580902942,989371425,14236032039,5953330221,4212169776,21754321971,16365689922,3075775563,15733400067,11120976402,2077008408,1376297514,5385527856,25094300223,17142686274,12525544005,22921388616,29621789262,7959521343,3612125250,32077032963,20299427334,217099785,16256380443,10929090096,8825384502,27698966079,37158170178,21917904462,7864320000002,4378183335941,959277957128,1824594591755,3636772208654,4842466050065,616562689,1937768452,8024752135,36617060372,47074246679,72268382234]}) (.split 700 (.leaf {ix:=[0,3,4,5,10,11,18,19,24,25,28,30,31,33,35,36,37,38,39,40,41,42,43,44,45,46,51,52,53,54,55],sq:=[#[75,-54,-54,70,1,53,33,-51,-100,1,-1,74],#[81,-35,-35,35,-7,-87,-32,88,37,-6,-100,18],#[40,12,12,-59,-100,-52,78,34,-70,-30,29,-35],#[100,69,69,-33,31,59,-43,-32,-34,-15,-70,-61]],ps:=[(.thin 2724,17,0),(.pivot 3264 9,12,26),(.pivot 1363 11,17,29),(.pivot 355 11,25,24),(.pivot 319 9,26,12),(.pivot 676 11,29,17),(.tangent 3264 768 35,26,0),(.paired 808 3264 #[50,50,50,0,50,4,50,50,70,53,50,50],0,0)],ts:=[195852288,327972867,221001222,26767878,22050822,354706956,480540687,637039125,44842011,1103385627,27554334,8673825,99906087,739267626,802970154,53503530,38564394,192706602,532445229,103839795,1270906413,692092467,679511082,1059357741,362579010,194284038,108562992,291803157,437293095,380669994,795119661,289443891,156538395,379885116,136879110,282369033,44866587,482122800,674798649,461675580,227318856,907584006,587506194,395616804,1250468415,1286644290,1910284872,908371974,674801676,918595656,94416414,163622442,349220418,502574670,121941585,326415369,444380184,405845019,672445488,37008438,333493305,605598780,135312450,294958152,355513431,786432000002,188344172549,36959158280,42397335563,2051801102,91446312977,56623105,80216068,269746183,786442,52722401300,438042647]}) (.leaf {ix:=[0,3,10,17,18,19,22,25,28,29,31,32,33,34,35,36,37,38,40,41,42,43,44,45,48,50,51,52,53,54,55],sq:=[],ps:=[(.thin 2724,17,0),(.thin 2860,27,0),(.pivot 3264 9,12,26),(.pivot 3712 6,14,26),(.pivot 319 9,26,12)],ts:=[12587641350,52564340742,21691385862,34551911430,55158796809,49026200076,34794140175,7997237781,10802451477,9309018645,21296606229,68359844373,93936970776,7213183512,50330092065,46376709153,40426564644,18253115940,69656670759,51236066346,52330788906,37576538157,30854117427,12237700608,24963743235,14331182637,56648303616,74932847637,57869632557,31598085168,21543552051,30075552822,2599193091,52767263241,1600424466,43936418325,756582939,25995545127,14059080237,17663298096,2673905697,21418512444,1391235141,11813033538,14815632429,13580147766,19015965753,18204369429,5669429784,29430686241,666149430,121729491516,14251762239,28063867458,27918377541,28674138705,112072108038,3900745785,39058188348,18533886021,14703175752,11646316056,33269263914,64405681167,35369038869,22760174616,35939988510,38756987940,56088376365,47254385730,25261814856,15161668686,22179001428,78643200000002,29799175421957,12272326410248,29083377598475,9914816397326]}))) (.leaf {ix:=[0,2,3,4,5,12,15,17,18,22,24,25,27,28,29,30,31,32,33,35,36,37,38,39,40,41,42,43,44,45,46,48,49,50,51,52,53],sq:=[],ps:=[(.thin 2724,17,0),(.pivot 3264 9,12,26),(.pivot 3712 6,14,26),(.pivot 1233 1,22,27),(.pivot 1692 11,24,25),(.pivot 319 9,26,12),(.pivot 2860 7,27,17),(.pivot 2604 7,27,17),(.pivot 2596 7,27,17),(.pivot 2860 1,27,22)],ts:=[326392329,128219160,145506849,130567713,823425063,526937133,1377859632,753428019,950833224,644126280,752655393,322477113,847813698,223388178,431792670,1437639204,1130930730,359440947,168337974,10265154,85762629,485271582,654354465,541894716,1887479871,1100262933,451456539,451456545,294170148,1101835818,523021872,101494326,131378763,244626516,384612864,764459529,217102881,154974768,628406844,615823944,766032477,71614509,195085869,338216541,301255686,372821004,62966814,400346145,2441923644,438094911,202951770,1067242023,1344852531,444387924,408998487,1281938025,128243715,847829007,1111283733,203741211,1311823905,80271408,699979830,268228665,872994882,62183520,786432000002,701719117829,481944403976,316008038411,187409104910,136137670673,4223926292,48084025367,231057653786,96798769181]})) (.split 669 (.split 671 (.leaf {ix:=[3,6,7,9,10,12,13,15,19,21,22,23,24,25,26,27,29,30,31,33,35,36,37,38,39,40,41,43,44,45,46,47,49,50,51,52,54],sq:=[],ps:=[(.thin 3528,19,0),(.thin 4032,21,0),(.thin 2858,22,0),(.pivot 303 4,20,26),(.pivot 63 8,21,26),(.pivot 3776 4,26,20),(.pivot 3776 8,26,21)],ts:=[7116288,70012425,48789522,59013141,62945304,166754331,92043294,55084065,116431905,8684580,36215844,9477159,241474605,224959536,6322233,145525308,7898178,72390216,15770118,44868135,27566634,195863085,91267632,6332979,27566646,99131976,127445001,21276684,193505316,8693799,39364653,130590768,4761651,39364692,11841024,40152579,132165165,25210437,27569736,831057,40154151,3978318,36222033,67679316,92058711,64533594,30718542,151044171,92848209,70041687,62963802,44090970,88132611,174640137,58248252,22858836,2413056,320918025,43307565,18929670,33871887,72407073,1628196,35444775,122738730,91281453,170711088,17356851,69261366,124311615,358668357,23497801730,40073428997,3015180296,14022082571,9726590990,78643200017,37931974676]}) (.split 159 (.split 1235 (.split 215 (.leaf {ix:=[4,6,9,11,15,16,17,20,22,24,25,27,28,29,31,33,34,35,37,38,39,40,41,43,44,45,46,47,49,50,52,53,54,55,57],sq:=[],ps:=[(.thin 2860,30,0),(.thin 3880,31,0),(.pivot 303 4,20,26),(.pivot 3776 4,26,20),(.pivot 3776 8,26,21)],ts:=[815616,1598979,75529731,32277513,18900492,22840332,49579023,104610834,184837650,61373970,22052373,20481045,113272344,62946840,33063960,4744734,27557415,51151911,11830314,104621613,815661,22840365,2391600,40141872,85750323,36997650,93620760,134515233,174623271,18909741,18909744,9472566,99912252,94408734,28348452,54300744,186422787,7902747,7902777,63739452,24417855,3184197,25205790,39361599,51944526,109355550,144745011,33071679,125870658,218669637,95987742,6336069,11054667,10269699,58242054,54309945,67679313,2406984,19708494,114868254,165199923,37797951,66109506,91275333,11059293,47236650,206882349,51168843,169133658,66112515,158125062,267439185,132959328,27831828482,78643200005,12059148296,58641088523,53007089678]}) (.leaf {ix:=[0,3,6,9,10,13,24,25,29,35,36,37,38,39,40,41,42,43,44,45,46,48,49,51,52,53,55,56,57],sq:=[#[59,-33,-33,41,6,20,-79,-43,2,100,89,21],#[45,-37,-37,64,-49,-22,-39,100,-10,18,-88,13],#[54,43,43,55,100,-22,-24,-8,-39,-14,-24,-62],#[100,-31,-30,-29,41,90,33,-75,2,-35,-56,59],#[37,-10,-5,100,72,19,-66,19,-48,52,-15,-21],#[75,1,-12,0,-20,-61,54,100,-63,-59,-71,-28],#[65,5,1,-100,-3,-25,-43,11,-52,76,51,17],#[37,23,100,-17,73,-7,17,-38,-5,-65,60,-86],#[61,3,6,-100,-11,36,70,-46,14,-82,-39,33],#[100,7,-21,-5,-92,-20,-38,56,-54,21,-5,23],#[23,8,30,-24,87,-100,67,92,-81,-63,47,-61],#[100,18,64,28,74,38,-61,-59,-15,14,-12,-56],#[6,100,-63,54,-4,1,8,-3,15,-49,-21,-25]],ps:=[(.thin 2724,17,0),(.pivot 303 4,20,26),(.pivot 63 8,21,26),(.pivot 1237 1,22,31),(.pivot 355 11,25,24),(.pivot 3776 4,26,20),(.pivot 3776 8,26,21),(.pivot 669 1,27,28),(.pivot 3424 1,28,27),(.pivot 211 2,30,31),(.pivot 3880 6,31,29),(.pivot 3880 2,31,30),(.pivot 2856 2,31,30),(.tangent 3392 640 34,21,0),(.tangent 3712 320 35,21,0),(.tangent 3264 768 36,21,0)],ts:=[2382351,434910741,301226517,1701075480,258749979,2285392923,489970206,1320442404,786455082,3170325,526934046,847013376,575694339,570975765,1844995614,2566155282,482110497,1090808871,217869357,356282886,55865865,1929146907,2076209694,59011617,599291925,121927728,1600419891,471889974,3088349241,294157836,136871472,1344832554,707037714,426281493,485263902,709398531,986222658,594581034,3730873389,25205811,599301174,2609421369,350002245,3659308104,988586508,378315309,849388080,1272488505,370452507,786432000002,270379253765,135309557768,116368343051,701667213326,210970607633,551261306900,415357992983,14494728218,327853277213,279136174112,97288716323,155428061222,58982401,92012548,841482247,16077029417,163577866,173015053,338952208,738459667,332660758,744751129,329515036,478150687,1286602786,2644770853,6936330284,73921462319]})) (.leaf {ix:=[0,3,4,6,9,14,15,16,19,20,24,25,26,27,28,29,32,33,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56],sq:=[#[89,-43,-43,32,38,22,30,-17,-49,-28,-64,100],#[13,35,16,100,-69,-98,-40,91,-9,-33,-41,12],#[35,-1,-21,-42,-100,20,20,-4,38,-42,22,20]],ps:=[(.pivot 303 4,20,26),(.pivot 1237 1,22,30),(.pivot 1233 1,22,30),(.pivot 1685 11,23,18),(.pivot 355 11,25,24),(.pivot 3776 4,26,20),(.pivot 3776 8,26,21),(.pivot 669 1,27,28),(.pivot 3424 1,28,27),(.pivot 2596 7,30,17),(.pivot 2860 1,30,22),(.pivot 2856 1,30,22),(.tangent 3264 768 36,21,0)],ts:=[489984012,162808353,870618636,235968015,403478037,467965467,239113758,47224353,343709220,193500726,17339964,502569984,626039838,580426809,1313381436,671652927,581214732,1092395559,1756144182,433365579,491563050,267429960,1282713675,1260693582,2859509841,888712785,187216896,90485790,1815131193,130593855,37796400,651213381,235977288,58245192,350011482,502579293,963429945,262719036,217893891,199019529,2228800566,750308415,932760660,385403997,81842688,149475843,379902033,803003976,294182478,1698750051,2798181990,383049321,221045766,147907593,2319246348,58254354,55895064,467985453,529327155,353952834,169141332,799073394,202510172162,123346354181,122829668360,61561110539,331833409550,96081543185,786432000020,111442133015,44026822682,261297537053,48004595744,108432457763,191102977,147849220,1155268615,20548681766]})) (.leaf {ix:=[0,3,5,6,9,10,17,19,24,25,27,29,30,34,35,36,37,38,40,41,42,43,44,45,46,47,48,49,52,53,55],sq:=[#[28,-41,69,-17,0,27,67,-25,-14,-100,-7,45],#[100,68,-56,-42,-61,59,-41,-45,-9,-6,-55,46],#[38,-24,73,100,-17,2,-69,-48,45,13,-11,-3],#[44,-21,-8,34,31,36,9,-45,-46,-39,-8,100],#[16,6,-40,-10,-100,4,62,53,-2,-69,-12,13]],ps:=[(.thin 2724,17,0),(.pivot 303 4,20,26),(.pivot 63 8,21,26),(.pivot 63 7,21,29),(.pivot 31 7,21,29),(.pivot 1685 11,23,18),(.pivot 355 11,25,24),(.pivot 3776 4,26,20),(.pivot 3776 8,26,21),(.pivot 669 1,27,29),(.pivot 3424 1,29,27),(.defect #[3,1,3,1,3,1,2,0,4,2,2,2],0,0)],ts:=[5513703939,1380983823,22452644367,1657029135,1398296079,6260811279,2523687957,4975769112,9097466907,507277854,1392798753,2623564842,235958826,1631083053,1089236019,6491238963,128219163,372799518,1476950067,2397076995,2360901129,11679333900,1970830872,5732335134,4201152048,2647948857,787252230,5091394575,24883528728,7467205680,2846917686,7729089033,9419917848,13564414494,485263914,2526841398,7739314203,3233845305,14941458498,9861894213,2802095679,259562538,3635716623,3799294518,227320380,492349470,603236403,2351476224,7707864600,10936954398,33074724,3251940918,6544731720,1641329667,23795119113,8896164888,8747529246,2025894945,12200752170,17240994882,4592809032,3084424839170,2457036128261,1043881525256,904234008587,1382796754958,2473526820881,572034908180,2155468554263,7864320000026,841789734941,3974238044192,8314945537,1390411780,3206283271,1826881546,1454899213,23440392227]}))) (.leaf {ix:=[9,10,17,19,24,25,26,27,28,29,33,34,35,36,38,39,40,41,42,43,44,45,46,47,49,51,52,53],sq:=[#[75,-43,7,-100,22,-60,49,73,-30,-58,-8,4],#[86,62,100,-1,-40,95,-10,-46,-24,-86,-52,-42],#[56,-59,-27,-69,100,37,43,-29,-24,-27,-43,49],#[3,100,56,-73,67,48,-40,4,-91,2,93,-51],#[23,27,18,32,12,84,-72,-100,55,41,-51,-18],#[100,-32,11,2,4,52,13,-89,2,-45,-77,84],#[19,-30,-100,-27,-40,-79,36,42,13,24,-25,59],#[15,-100,60,32,11,-46,19,24,17,-19,16,-10],#[2,-14,-15,-68,49,67,72,-92,6,-50,-37,100],#[30,-26,100,-51,66,12,4,15,-33,-37,48,-53],#[19,-25,-84,-88,42,-90,49,100,-36,2,-15,18]],ps:=[(.thin 2724,17,0),(.pivot 303 4,20,26),(.pivot 1685 3,23,27),(.pivot 668 0,24,27),(.pivot 3776 4,26,20),(.pivot 3776 8,26,21),(.tangent 2240 1792 34,21,0),(.tangent 2848 10 39,22,0),(.tangent 3712 320 35,21,0),(.tangent 3264 768 36,21,0),(.paired 47 2816 #[8,37,39,72,50,100,50,50,50,50,50,50],0,0),(.tangent 3264 768 35,21,0)],ts:=[14882451459,1623214083,111889638921,90621358092,43592727564,118030092303,70504441359,15477794328,6590326299,78143053860,12219606567,2726585898,38237922864,94345128975,80416631844,102167769600,41136714246,79594025493,28021387809,21027648039,83626848816,1837134387,81122064396,1345615887,8829302829,55705368627,21252569145,41107619337,53298888207,98532097557,65807875623,68675206698,109371489840,71243695164,76326405183,11323869747,9592932921,5987143728,28769293836,15659472432,32287792149,29105888292,17848114218,79102516272,30939061314,15180538380,14980784655,33091527186,69001585176,121438511652,46767579705,65688347196,243049023,9689670213,1125425745,78643200000002,23061058289669,30152598749192,20949718007819,21972635615246,5540231774225,2144755777556,6408839626775,1580789661722,21619015681,34580201476,18865717255,5696913418,19663159309,1552807624733,103334019104,7984644112,30416830483,3216506902,1507875618851,6053953561,7969701916,13801881631]})))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_0

namespace B2Child30_Chunk_1
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 378, 567, 303, 63, 1237, 1685, 1692, 3740]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 814 (.leaf {ix:=[3,11,12,14,16,18,19,22,25,26,27,28,29,30,31,32,33,34,35,36,37,38,41,43,44,45,46,48,49,51,52],sq:=[],ps:=[(.thin 2724,17,0),(.thin 4032,21,0),(.pivot 331 5,17,25),(.pivot 354 0,18,25),(.pivot 303 6,20,25),(.pivot 291 6,20,25),(.pivot 1233 11,22,26),(.pivot 3716 5,25,17),(.pivot 3728 6,25,20)],ts:=[471080448,397169664,1198556160,309095430,165964809,640183308,164391951,58223634,334261269,1579172376,379087896,33063966,1762411041,1683778593,228094497,522224673,19688493,775449648,691302960,174620217,408979995,1153731102,592218657,388532775,215517738,1021610544,379095603,29133372,291801666,331124760,407408700,147886146,114856005,170692680,110138898,1326749217,1105761828,38573616,201365046,460101183,186422856,1300798479,438082584,1415617578,79469640,151822905,407413320,235186200,32286777,836806731,680308227,197439000,1210363425,130592292,1249685034,401911341,368881200,208449081,14986818,567063552,98350104,865121334,957133881,213169224,210023502,804566106,222001889282,786432000005,87816142856,102832275467,3601858574,31353470993,590207778836,56611307543,105177415706]}) (.leaf {ix:=[3,4,10,11,17,18,25,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,48,49,51,52],sq:=[#[100,-52,-66,53,-11,-52,85,-43,-100,63,-90,76],#[22,-28,-21,33,47,100,-17,-14,-14,-57,22,53],#[3,100,6,64,-53,8,-19,97,-92,-65,-38,-13]],ps:=[(.thin 814,26,0),(.thin 2724,17,0),(.pivot 331 5,17,25),(.pivot 362 11,18,23),(.pivot 354 0,18,25),(.pivot 291 6,20,25),(.pivot 3716 5,25,17),(.pivot 2692 5,25,17),(.pivot 3728 6,25,20),(.pivot 3281 9,26,20),(.pivot 3280 9,26,20),(.tangent 3264 768 34,21,0)],ts:=[3292021248,5574259203,4417399302,3868478988,5597047314,6273388050,750276117,3575935509,5604134424,4783885857,3052171809,4231819812,2408861223,2137543719,5463372330,4295520816,1435269141,3835459617,3038017578,1453358607,11509464594,1958247969,10083663399,5656051242,1791524409,2763554367,13569917952,4478764059,1529644071,5971412013,1303151667,1870955580,8600454207,6901762572,836012562,4753953,8004340263,7135332930,18316038147,4840525842,5173973022,4341141546,14639468598,10945597506,22233256005,1775801913,10093106748,2275972671,14435784261,4542471213,5727624261,7829758467,11399373321,2567741985,6961537590,4175995458,10899202629,2242160661,1566615591,3921979455,6969403461,7864320000002,3748234002437,1132366921736,222632607755,1586021007374,2195582091281,964290674708,1640994177047,527802826778,2603571216413,525809221664,1192230913,532414468,791150599,323711926307]}))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_1

namespace B2Child30_Chunk_2
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 378, 567, 303, 63, 1237, 1685, 2403]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 814 (.leaf {ix:=[5,6,9,10,12,14,15,16,17,19,20,22,23,24,25,27,28,29,31,32,33,34,35,36,38,39,40,41,42,43,44,45,46,47,49,50,51],sq:=[#[5,100,100,5,-64,-75,6,5,-68,-62,24,40],#[9,41,41,9,-75,2,-79,-89,81,100,39,-30]],ps:=[(.thin 2724,17,0),(.thin 1692,24,0),(.pivot 1237 11,22,25),(.pivot 1233 11,22,25),(.pivot 1685 11,23,18),(.pivot 1685 3,23,24),(.pivot 814 11,25,22),(.tangent 3264 768 36,21,0),(.tangent 3712 320 37,21,0)],ts:=[116413440,113270787,5525001,120345609,61381644,232037391,41720850,132927003,6328347,469536798,458529822,221027361,278421543,40932906,589074477,696033837,88121904,3969075,159685683,114860595,14189622,5545017,260345916,95198268,85762620,622889538,231247938,189570114,378315330,67676232,176990289,578072070,125873685,247770669,148680240,74755647,606383682,106212933,2403912,151826007,64533576,124303875,615823878,197442093,79477299,450673218,143179785,81838128,20496456,131383389,129025617,78693975,137677872,448318527,840207,66900501,140038680,559993374,41734689,232837668,208458285,309121584,40161849,276091452,202168359,42522666,176216163,68827742210,24308613125,75771936776,25077743627,13057130510,63297552401,78643200020,46399489,156499972,19558563863,10905452570]}) (.leaf {ix:=[0,3,4,5,6,9,10,12,13,15,16,17,20,22,23,24,25,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,49,50,51],sq:=[#[66,-5,-2,66,-60,-100,-10,59,9,4,-97,11],#[10,-76,-39,10,100,15,55,34,-42,-47,-43,53]],ps:=[(.thin 2724,17,0),(.thin 1692,24,0),(.pivot 302 9,20,25),(.pivot 1685 11,23,18),(.pivot 1685 3,23,24),(.pivot 1684 3,23,24),(.pivot 3281 9,25,20),(.pivot 3280 9,25,20),(.tangent 3712 320 36,21,0)],ts:=[38558226,30695442,61384722,110146584,40146465,70821924,14201895,117206061,45646893,189577773,45653043,84191283,200587830,148681785,202159164,5543487,137671743,105424962,135310917,106216005,17339979,62954571,13415499,179354196,85770288,71614548,118801932,97568286,124306995,254068281,39372360,23643723,78693975,3198024,69258318,88132692,154194432,96784899,107008527,105435699,55890489,8704584,37802571,10277457,44880486,255645714,841812,169138266,394844265,27582045,121168950,25224264,53537286,51177993,105441813,232057371,2419236,51178026,64547382,154200636,115665483,6351441,1634352,139259997,117239907,210825318,847980,71234224130,521404421,78643200008,55580295179,16810770446,38496632849,17698652180,11285299223,10223617,59768836,16734486554]}))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_2

namespace B2Child30_Chunk_3
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 378, 567, 303, 63, 1237, 2410]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 319 (.leaf {ix:=[3,4,5,10,11,12,14,15,17,19,20,22,23,24,25,27,28,29,30,31,32,33,35,36,37,38,39,40,41,42,43,44,45,46,48,49,50],sq:=[#[100,-42,-38,-5,-1,0,-3,-2,5,-5,-40,59],#[1,49,11,-6,-3,-68,-46,81,63,-32,-100,-34]],ps:=[(.thin 2724,17,0),(.thin 2858,22,0),(.thin 1685,23,0),(.pivot 3712 6,14,24),(.pivot 1237 9,22,23),(.pivot 1173 9,22,23),(.pivot 2346 9,23,22),(.paired 31 3264 #[78,37,27,0,75,50,50,50,50,50,50,50],0,0)],ts:=[110911488,33845760,43287555,46440963,430202886,343703046,342927372,648849432,626829339,233602599,393246762,111716400,1172608572,1074304575,359439423,138455103,590645826,139236930,45654594,266643522,198226962,584365080,140817438,25211937,434156589,1387312179,1214297157,128236035,781761108,163627023,617398296,296534043,677953569,407420964,489996333,559202355,200589366,387760191,107003970,93634632,310691388,724354644,88131162,312265737,316984359,121949226,322489392,183290955,554486868,202165335,351588879,105435669,987812376,94425627,69259812,158126634,692900397,1045221939,127455810,25219662,66115626,410572848,82630716,61397082,14997603,530110572,786432000002,33399767045,278076063752,625760010251,82640633870,1488715793,51028426772,244580353,162004996,709361687]}) (.leaf {ix:=[3,6,9,10,12,17,19,20,22,24,25,26,27,28,29,32,33,34,35,36,38,39,40,41,42,43,44,45,46,47,48,49,50],sq:=[#[100,-24,-24,-20,5,-21,1,22,-8,-37,-63,74],#[19,20,20,58,-100,-22,-80,65,28,-18,-18,-36]],ps:=[(.thin 2724,17,0),(.thin 1685,23,0),(.pivot 63 8,21,24),(.pivot 1237 9,22,23),(.pivot 1173 9,22,23),(.pivot 3776 4,24,20),(.pivot 3776 8,24,21),(.tangent 2848 10 38,22,0),(.tangent 3712 320 37,21,0),(.paired 47 3840 #[0,33,25,85,50,85,50,50,50,50,50,50],0,0)],ts:=[2288552454,1279560204,5659986447,10378563099,3356516379,6314290203,6835694622,1808042529,9175337508,4729631271,1644464679,2342029866,362572845,2929493037,13447231536,3902307888,400327728,5684364342,44075574,1918141506,2604701184,2686490115,23261910534,1538299428,9454523946,2320012851,6701225526,2957809221,1469881374,6093315132,13359946821,13466901579,7330374147,11974255110,3255869967,3569656341,4295533080,3838616100,13211312682,732996144,4085557257,4895582253,3347884080,6038267970,10616875077,11761920072,5264418897,867477588,11268042309,11655753291,13116943953,3171726366,6740554791,2328671286,1620480,21479864847,7752694290,1451801127,69253686,4879858233,4765825620,4267227741,11734401027,9263431716,2224078902,7864320000002,7461551996933,1058248065032,1015698161675,1143195303950,4088978472977,5892195483668,836964974615,5608046618,1266941981,2871263233,1504444420]}))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_3

namespace B2Child30_Chunk_4
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 378, 567, 303, 63, 2858]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 814 (.leaf {ix:=[0,3,6,9,10,17,18,19,23,24,25,26,27,28,29,31,34,35,36,37,38,40,41,43,44,45,46,47,48,49],sq:=[#[100,-3,-3,-3,-46,-72,-2,20,19,-2,-73,49],#[13,-89,-89,100,80,37,11,56,-37,11,-57,6]],ps:=[(.thin 2724,17,0),(.thin 1237,22,0),(.thin 3281,23,0),(.tangent 3712 320 37,21,0),(.tangent 3264 768 37,21,0)],ts:=[369656835,146299398,826573830,546593289,140802060,308307474,315374613,294153237,155728923,290211867,446724123,32259102,9455646,537153054,94404126,925650468,3273157668,194279460,2036106276,327972903,125862954,288646701,791964720,2691984435,92044851,571769907,613452288,159681036,628394511,715688472,1365281316,519080490,618957360,330336819,213158454,478972473,160469022,255627318,241471548,689737794,302813253,196646403,662214150,176985609,2243728932,464033322,541103664,812422707,504141384,274504716,1489542177,1163172930,783327783,1614399,36217419,1000384515,54306825,1395959844,607168563,205301826,90482760,931965006,385394769,1501343241,140815902,100707891,469544502,2230365756,556838466,1789177425,115007815682,786432000005,355052814344,94371841,48758788,31989694475,137016901646]}) (.split 685 (.leaf {ix:=[0,3,4,6,9,10,13,14,15,16,17,19,22,23,24,25,27,29,30,32,34,36,38,39,40,41,43,44,45,46,47,48,49,50],sq:=[#[73,-36,-36,-10,11,80,74,-52,-43,-39,-17,100],#[100,35,35,-13,-96,-59,-53,-1,12,-32,-2,39],#[71,-37,-37,100,7,27,-41,60,-40,57,28,-19],#[36,74,74,34,-100,-57,-59,26,-8,-55,-5,-16],#[63,-45,-45,1,63,18,55,-19,-20,-12,-75,100],#[100,8,8,44,-62,-2,-44,28,-16,-9,12,18],#[22,27,27,-100,-70,10,23,-34,66,-81,-33,13]],ps:=[(.thin 2724,17,0),(.pivot 1371 11,17,24),(.pivot 3281 9,23,20),(.pivot 3280 9,23,20),(.pivot 3281 2,23,22),(.pivot 1233 2,23,22),(.pivot 685 11,24,17),(.tangent 3264 768 36,21,0)],ts:=[8658653184,7380691971,19954962435,12579004422,7010282505,3447756297,507287052,5899064856,7660672542,17351087649,16985396772,1518638631,5851869738,8705840685,1001942064,664571952,3126892104,4941192192,702323727,9083329563,10379369511,1878039600,16196607027,11221638204,188783688,5807841837,118006332,1927586367,9531597378,6322168392,4032864846,2806818819,2067572745,13238052876,5793687570,11225573406,3854346276,15240308784,15802607667,1535944764,7520692290,19153595958,380677689,3020729928,14210084427,16039326798,26107230726,8913467913,16802167317,4843682340,22742874669,34049407539,24219007545,11290851909,3610557000,3411589719,27150827574,161267790,17588600913,20070581802,6687868491,13846758999,14655997536,241801887746,602119864325,4913710497800,7864320000011,109802422286,3039993790481,4139129241620,1325137921,34603012,1440743431,751920218135,2301886474,5666242573,12519211024,1838678035]}) (.leaf {ix:=[0,3,4,9,11,13,17,18,19,20,22,24,25,26,27,29,30,32,33,34,35,36,38,39,40,41,42,43,44,45,46,47,48,49,50],sq:=[#[84,-40,-40,4,-26,91,100,-63,-73,-36,-22,88],#[73,-61,-61,38,58,-36,-14,54,32,37,-100,-1],#[59,2,5,100,24,-6,7,-73,39,5,67,-52]],ps:=[(.thin 2724,17,0),(.thin 3717,18,0),(.thin 685,24,0),(.pivot 303 9,20,23),(.pivot 302 9,20,23),(.pivot 810 2,22,23),(.pivot 3281 9,23,20),(.pivot 3280 9,23,20),(.pivot 3281 2,23,22),(.pivot 1233 2,23,22),(.tangent 644 41 36,24,0)],ts:=[1164724227,17111208966,3284178438,2664470028,466392591,8957498898,6635951640,448304670,2909824548,1159239207,13393962,3684472365,5445289008,707040816,6845929014,1688507961,7953225282,2000719944,1428986940,6686286354,2273616408,5799977514,6535291449,2734465596,676374561,3907037226,1504487490,1922082897,8108158464,506506761,5160611346,1215868443,628403742,9400266282,4648644141,4923895350,3484724805,3711218694,5700891684,2857153584,11981337651,471905352,10795398225,1069593687,3361256538,1393605207,5184995331,22072836102,3454058508,12957302829,4835819574,4392271929,14313898050,16207626330,1911080469,5904582192,264291921,5236116486,3130051620,6037490742,206097468,3430468671,8749894740,7864320000002,664679743493,855417815048,56310890507,1638507479054,1234462310417,2156963561492,3593526312983,1419577393178,525625196573,3016753153,2905079812,1235484679,51888783392]})))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_4

namespace B2Child30_Chunk_5
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 378, 567, 303, 4032]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[3,6,8,9,12,13,14,15,16,17,20,22,23,24,25,26,27,28,29,31,33,34,35,36,37,38,39,40,41,43,44,45,46,47],sq:=[],ps:=[(.pivot 31 5,0,21),(.pivot 47 4,20,21),(.pivot 4032 5,21,0),(.pivot 4032 4,21,20),(.pivot 3776 4,21,20),(.paired 47 2368 #[33,50,50,50,50,100,50,50,50,50,50,50],0,0)],ts:=[290219523,151812099,346857987,29927427,349200390,7111689,15771657,109347852,53511183,40141842,9478677,8684568,14983704,469521435,92832798,11821092,66081831,12624423,130569258,92037162,90465834,105420330,41722410,235167789,81031728,92834352,1614384,257206320,2394675,29131830,34644534,21276726,106993212,28353084,6328386,5545026,145533006,34647552,71609859,53521959,151039536,51162678,31501896,119582286,229684263,323269674,101495856,257209395,206877753,18134076,129807423,438088776,88912986,432585219,34650633,38582808,5552673,75545127,66894384,352369206,12630591,66107982,72399444,34650717,8699970,184860756,170704983,34653771,32439533570,70843367429,78643200008,73022570507,44235227150,202899473]})
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_5

namespace B2Child30_Chunk_6
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 378, 567, 3792, 151, 1693]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 677 (.split 63 (.leaf {ix:=[3,4,5,6,9,10,23,24,25,27,29,32,35,36,37,38,39,40,41,43,44,45,46,47,48,49],sq:=[#[66,94,5,49,51,34,-22,-100,53,-44,-68,-60],#[83,-100,46,31,36,26,-33,-6,-59,32,42,37],#[44,74,33,100,61,-47,37,-27,-20,-73,76,-79],#[86,100,47,67,50,28,-38,-68,8,-46,-68,-90],#[2,75,-1,-23,-18,22,24,-100,70,-66,-52,3],#[27,-100,74,8,3,57,-27,-89,43,9,55,42],#[59,-100,-53,43,81,-68,47,6,-17,26,50,36],#[77,17,85,54,73,6,-4,-100,40,-56,-22,-57],#[62,-93,21,85,36,-2,22,-53,-84,-1,72,100],#[58,57,59,23,-66,100,-74,-84,9,-17,18,-23],#[20,-100,12,47,55,-7,-4,-6,-35,46,56,52],#[38,-6,54,2,-55,100,-93,-40,2,37,-6,-6],#[26,-6,37,-7,-35,10,5,-100,54,-29,65,21],#[44,-28,100,-22,99,-90,71,1,24,-85,-50,-72]],ps:=[(.thin 2402,22,0),(.pivot 1371 11,17,23),(.pivot 354 11,18,22),(.pivot 3792 8,20,24),(.pivot 3776 8,20,24),(.pivot 676 11,23,17),(.pivot 63 8,24,20),(.pivot 47 8,24,20),(.tangent 2848 1216 40,24,0),(.paired 2848 1216 #[50,50,50,50,50,8,50,50,50,56,50,100],0,0),(.defect #[2,4,2,4,2,4,3,0,1,3,3,3],0,0)],ts:=[367022327808,26594790915,86758404108,147976631823,1150091546127,218566781967,323962039314,1363743894549,386851419672,1081884297240,290882350104,588232284708,197282786340,243658681389,2177659395,583514485269,866445193752,168545776161,1170321732141,135360706566,1462576379925,267781699629,1502845630512,244225703436,445630152222,127571099187,30655151673,330100933641,1287507182622,341530149930,939213751344,117334115379,317640705078,178324276281,2935243442712,1145633278500,1470318021174,1957688019513,77319670332,660338674239,4579833973314,1103154941988,339700125735,662290599990,194774077506,1409920833045,98167199268,1121934153261,602102601264,497725773363,701034960453,148903073352,417673892855810,31734152036357,786432000000008,98422482272267,416854600581134,122970223411217,327453396959252,74946127331351,24963847028762,869127684097,57223151620,218186907655,197030313994,284921954317,88400461840,396248481811,38124650518,869171724317,70047498265,26900693020,1183104368671,1015383588898,174786084901,43629674536,77038092320]}) (.leaf {ix:=[3,6,9,23,24,25,26,27,28,29,30,31,34,35,36,37,39,40,41,42,43,44,45,46,47,48,49,50],sq:=[],ps:=[(.thin 303,20,0),(.thin 815,20,0),(.thin 3944,21,0),(.pivot 31 5,0,24),(.pivot 47 8,1,20),(.pivot 47 4,1,24),(.pivot 354 11,18,22),(.pivot 4032 5,24,0)],ts:=[41700867,38547462,177753606,317729289,7105545,112470540,109334028,142371852,162015759,225725967,30698514,3162645,30690837,30696981,144723495,32271405,37779465,111704076,30701586,3176469,1603629,44072460,32275989,818715,41713182,112492071,176193072,29130291,29130297,38567487,175408131,49579014,111707148,106988583,31492617,126650901,821787,177768999,5540394,29919789,94407219,94407225,243830799,33067032,254840874,30707766,28348476,421564479,311464002,270571029,105420324,278435367,20485674,66885195,3185670,9477195,253272576,73179654,86549061,335061576,69247563,139240017,51800702978,15535964165,13028032520,36407869451,29720051726,28165275665,78643200020,64691109911]})) (.split 1237 (.leaf {ix:=[3,4,10,17,19,25,27,28,29,33,35,36,38,41,42,43,44,45,46,47,48,49,50],sq:=[#[100,-39,-48,8,22,26,-4,-16,-32,-38,16,70],#[26,-100,88,-4,67,-7,-35,-31,33,48,55,-30],#[100,-24,-16,44,20,25,33,-9,-86,-67,-41,86],#[4,-7,-3,-43,-16,-17,30,36,37,-45,-100,-30],#[28,29,53,-73,-100,-19,69,-21,-27,-89,99,-25]],ps:=[(.thin 2858,24,0),(.thin 2724,17,0),(.pivot 47 8,1,20),(.pivot 354 11,18,22),(.pivot 3792 8,20,1),(.pivot 669 5,22,23),(.pivot 661 5,22,23),(.pivot 653 5,22,23),(.pivot 2370 5,23,22),(.thin 2402,22,0),(.paired 47 3840 #[0,38,33,79,50,93,50,50,50,50,50,50],0,0),(.paired 2848 1216 #[50,50,50,50,50,2,50,50,60,61,50,100],0,0),(.tangent 2848 10 38,24,0),(.paired 3840 208 #[50,50,50,50,50,50,50,50,56,56,100,98],0,0),(.paired 47 2816 #[7,44,44,88,50,100,50,50,50,50,50,50],0,0)],ts:=[2193366528,742411776,2087198211,888680451,1713650691,117186054,270543366,1341668358,386944521,134499852,2366991,43269135,2791067151,659836434,882396708,2010928143,720394755,72374790,187193889,905206311,133718019,589848612,1416390144,1263035919,688940562,3303826968,321676830,734553633,375940647,2227203072,1760062476,2033740818,294939678,15756336,387740175,98333205,40923687,1565815341,491549232,643330614,743208990,1064859687,1793882160,1401452598,767588412,3468983811,65306139,3700981278,1003519533,4211375664,540311091,1472233014,1902412806,95978535,195855411,464028729,3594028095,83395650,34843656194,786432000005,327228850184,471012212747,619400921102,105790832657,134922633236,33948696599,1690828826,611533455389,454557697,33816580,621281312,2067529763,30670855,829685770,129761293,82245845030,88080425,2394685484]}) (.leaf {ix:=[3,4,9,11,17,23,25,26,27,28,29,30,32,33,35,36,41,43,44,45,46,47,48,49,50],sq:=[#[100,-25,-25,1,-10,19,16,-31,-40,-31,-11,99],#[55,20,20,-39,-49,-86,32,86,-15,-65,-100,-50],#[10,-5,-5,-13,100,-18,-6,44,-55,19,7,0]],ps:=[(.thin 1237,24,0),(.pivot 47 8,1,20),(.pivot 549 7,19,23),(.pivot 3792 8,20,1),(.pivot 1693 11,22,18),(.pivot 1693 5,22,23),(.pivot 669 5,22,23),(.pivot 661 5,22,23),(.pivot 653 5,22,23),(.pivot 3402 7,23,19),(.pivot 3400 7,23,19),(.pivot 2370 5,23,22),(.pivot 2858 6,24,22),(.paired 2848 1216 #[50,50,50,50,50,1,50,50,58,54,50,100],0,0),(.paired 2848 1232 #[50,50,50,50,50,0,50,50,56,53,50,96],0,0)],ts:=[191903232,1271682051,144728076,25190415,1258305042,333464082,723538962,2302697490,408182805,1179672600,313013787,523786779,187195419,3098566698,1260676608,1605920262,1573676562,1341679128,438855198,1755342378,307521072,177759795,401894400,301231137,541879344,1404595251,1127772672,734556678,1224503826,2791862814,794325549,289436208,3406067712,135297030,1260681240,776239134,2294839338,2220914742,528514587,1047559728,695238201,82609185,694453284,1145078838,637830201,1807254588,1620083778,3737946627,1644464688,1975552563,1371572790,743213625,1745914428,1104185922,659853321,1377079314,1370001447,738496554,703893558,239112258,786432000002,135179796485,11901861896,400902586379,129394016270,15443951633,133547950100,33151254551,365935460378,105318973469,88395743264,283507949603,346776404006,233570305,264241156,631504903,715653161,2590507052]})))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_6

namespace B2Child30_Chunk_7
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 378, 567, 3792, 151, 2402]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 1237 (.split 159 (.split 379 (.leaf {ix:=[0,3,4,6,9,11,15,18,19,20,24,25,27,29,30,32,35,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51],sq:=[#[100,1,1,25,-66,-1,51,-45,-59,8,-1,88],#[21,-23,-23,100,20,19,-73,-4,-13,70,19,-11],#[2,24,24,6,-100,-2,-62,-45,82,-17,-2,-9]],ps:=[(.thin 1693,22,0),(.thin 2858,23,0),(.thin 3936,24,0),(.pivot 3792 8,20,1),(.pivot 3792 2,20,25),(.pivot 3728 2,20,25),(.pivot 3712 2,20,25),(.pivot 363 2,25,20),(.paired 1232 2816 #[50,50,50,50,16,50,64,63,50,50,100,50],0,0)],ts:=[66089472,96751110,103833606,55861263,14188050,268205589,46430235,120356379,73161249,114843681,110919201,130580004,187201575,258768423,27557421,4749360,173045817,47219775,60590634,36997677,38572095,121933893,44078598,169121289,76322328,36214299,179344935,90478137,42505791,4758531,445946892,110926917,224961030,243835452,29139519,118006347,33858126,158115846,102279213,88123446,42510399,20490309,75540558,41725470,41725488,118009413,73969227,115650126,11841108,4764678,96777249,29930541,72397884,74757195,48804948,222606423,280803867,345291297,133741092,145537575,307542570,48806451,257210964,40155735,169130586,6339165,52426702850,34221588485,78643200008,23249289227,54811164686,29893066769,28359524372,67678765079,18874369,153354244,62914567,723517466]}) (.split 215 (.leaf {ix:=[3,4,6,9,11,12,14,15,17,18,19,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52],sq:=[],ps:=[(.thin 2858,23,0),(.thin 3936,24,0),(.thin 3880,26,0),(.pivot 47 8,1,20),(.pivot 3792 8,20,1)],ts:=[8692224,128209923,133733379,31501827,25993734,43298319,830994,6328341,13413909,59019288,50376216,81825819,146313246,89696286,21270561,56667681,209212458,299667498,139238442,180137514,26775603,70037049,5541948,37793340,55087173,5543496,37793355,7120980,3978318,76331535,85768737,6339108,141605418,14989869,9484848,123517494,30718521,36223548,57457215,87341643,22855764,62178897,57461790,63753264,115657782,134532165,26790984,59034702,60609126,27580416,2414598,62183505,70835751,38592102,37020675,55108620,73983042,84206691,70050927,29944326,49605201,22081542,68481033,341372970,54325302,62976069,145551435,18032099330,15527313413,78643200008,65689092107,34606940174]}) (.leaf {ix:=[4,6,9,11,14,15,16,17,19,24,25,27,28,29,33,34,35,36,40,41,42,43,44,45,46,48,49,50,52],sq:=[#[8,36,-71,-53,100,60,-12,-47,-44,96,7,3],#[55,4,4,-100,-66,13,-13,-30,5,12,98,-16],#[66,69,69,12,29,-50,-72,71,-100,-2,-1,-85],#[15,7,7,-100,59,4,27,36,-10,-34,-25,-40],#[22,-8,-8,-20,67,23,39,16,-4,-48,-100,12],#[12,-21,-21,-3,-32,94,0,-100,77,18,-18,22],#[100,-8,-8,-68,-35,21,29,3,-37,-45,17,28],#[36,-7,-7,64,-100,22,-60,-52,13,54,81,10],#[81,100,100,82,-4,5,-88,40,-89,-43,-75,-96],#[29,-51,-51,100,6,39,40,-18,-33,-4,-44,81],#[81,13,13,-65,7,-33,62,83,-87,-100,-37,10],#[90,100,100,79,-56,83,-93,-61,-23,-46,-91,-69]],ps:=[(.thin 2724,17,0),(.thin 1693,22,0),(.pivot 47 8,1,20),(.pivot 347 5,17,25),(.pivot 3792 8,20,1),(.pivot 213 1,23,26),(.pivot 3716 5,25,17),(.pivot 2692 5,25,17),(.pivot 3716 0,25,18),(.pivot 2856 1,26,23),(.pivot 3880 6,26,24),(.pivot 3872 6,26,24),(.tangent 47 256 39,20,0),(.paired 808 3264 #[50,50,50,0,50,8,50,50,62,59,50,50],0,0)],ts:=[4985207808,6336311811,1051488777,821064213,12399702552,30572568606,24792298014,1782870561,690516519,11600687658,12461042736,3000268830,497055798,817135110,2445049356,5640322575,8373173778,3360456219,21609610782,2424602148,2356182573,5715033651,7173865017,416056380,12817302591,2311358982,6278908446,8707410483,1827703350,1399097913,1062505026,15749910561,14258835495,1708168704,1280349729,1499764260,152606256,7242292281,1619303493,15816760392,12914826315,1561893966,2907480576,16070779422,4245987897,2293277250,3143410245,4569211464,18009334350,8204888064,9902008389,20669835336,1943203479554,7864320000005,3738688290824,2855938031627,2789451497486,3551662964753,779670257684,559462219799,656915300378,1093319000093,2432858062880,1161432662051,1297612801,304297279526,2559049769,1676673028,2904293383,1958215690,4732747789,4469293072,2183921683,1383333910,434896921,2282225692,3389521951,5944639522]}))) (.split 669 (.leaf {ix:=[0,6,9,19,24,25,27,28,29,34,35,36,38,39,40,41,42,43,44,45,46,47,48,49,50,51],sq:=[#[14,-29,0,-8,75,-99,-6,100,-66,11,9,-22],#[44,38,-6,41,-77,-27,-77,-10,14,100,12,-62],#[63,2,-60,-57,-32,57,58,-22,-51,-80,13,100],#[7,4,-48,-100,25,46,43,10,4,-97,-17,54],#[17,81,30,27,-79,100,-27,-94,17,-27,-27,-1],#[85,100,77,-10,1,35,-71,-10,-51,-54,-69,-64],#[34,-33,28,-33,-40,76,69,-76,-22,-86,66,100],#[100,-54,90,88,-26,2,-45,-30,-36,43,33,-45],#[13,35,-22,51,-17,-46,-80,27,-13,100,18,-52],#[36,100,-55,-40,-89,73,-39,-63,15,-9,-9,27],#[43,85,59,-68,81,-12,-63,46,-29,-69,-100,-77],#[59,-6,100,65,-49,22,2,-32,-56,-28,28,-21]],ps:=[(.pivot 47 8,1,20),(.pivot 3792 8,20,1),(.pivot 2402 10,22,25),(.pivot 3936 7,24,0),(.pivot 3936 3,24,21),(.pivot 3424 1,24,25),(.pivot 669 10,25,22),(.pivot 669 1,25,24),(.tangent 2848 10 40,23,0),(.paired 3392 640 #[50,50,50,50,50,50,65,50,50,50,100,100],0,0),(.paired 2848 1216 #[50,50,50,50,50,13,50,50,50,69,50,100],0,0),(.defect #[2,4,2,4,2,4,3,0,1,3,3,3],0,0)],ts:=[1996147670031,215439920655,2524655933967,81562455573,1908976410639,35280937002,844688549376,3007473280518,1483057423884,912496289295,119480280603,178362803763,647736093726,989063310375,212406660141,760968932403,39095923206,1556447261193,46869017106,785942868513,624653529636,1595727966762,246341988915,1001141336070,83018938386,1970892994584,585706272801,386457434154,1577529931821,941622589491,389942902293,823540612662,330807148089,437750103612,422822839311,867792356376,990176904219,357690541089,975160771626,494303216691,86996714550,146938563102,545610041907,455836469826,951778578435,704502337566,1290503491620,747830022183,928350769194,2485198295091,2341721641023,1617429565506,912346093065,659373725208,545393501011970,366675289178117,248477949886472,131854203617291,251371049975822,70095973122065,245455639019540,786432000000023,1456796860417,42257350660,31763585040410,143589113863,827515207690,1026922119181,1928809414672,1857336901661,262374948883,344750555158,368279814169,100387258396,30055071775,189319348258,887035527200,385171587107]}) (.split 215 (.leaf {ix:=[10,14,19,22,24,25,27,28,29,30,31,32,33,34,35,36,38,39,40,41,42,43,44,45,46,47,49,50,51,52],sq:=[],ps:=[(.thin 669,25,0),(.pivot 47 8,1,20),(.pivot 3792 8,20,1),(.pivot 3936 7,24,0),(.pivot 3872 3,24,26),(.pivot 215 3,26,24),(.defect #[2,4,2,4,0,0,0,0,1,0,1,3],0,0)],ts:=[5730733056,4020258816,6056342022,6848262156,24495791631,8344839183,10885026831,33577525263,50831847951,17802479634,2673898002,7007132181,9960185880,3253493793,8194649121,8643701796,6284405802,34341937200,1027894320,39927968304,9639326262,9391600185,17307826191,1450212867,3549986313,14844722700,1764785679,5423267358,10950311457,2571664935,12354092589,14877752880,9401040438,7333512234,5725260300,1907919378,19981699632,889489974,15294566406,40369164306,4682453037,27730415670,1830850623,18742285881,942185484,163617810,38651599914,7110171702,12365110329,1765579836,32529226815,6765715986,12822028842,5794472502,866691084,5000177712,4020283443,7845488697,9533171784,748726356,34930994694,2097458700,34714725903,219459099,3461918241,583577136,9136811574,6420475461,10336906824,23996444238,2298785367,3742756503554,7864320000005,2580967587848,3501516914699,5321230909454,1933903134737,35129131028]}) (.leaf {ix:=[4,5,10,16,17,19,23,24,25,26,27,28,29,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,50,51,52],sq:=[#[28,-67,8,-6,100,63,16,-28,-1,-27,-4,49],#[75,54,-86,-86,-22,-3,51,11,-36,-31,-100,47],#[49,-17,100,-80,10,-31,31,89,-49,-97,51,-67],#[100,18,59,10,-65,71,-43,-74,12,-2,-11,-31],#[70,-82,-57,-24,100,65,87,-7,-38,-58,-80,91],#[33,26,18,-100,-5,6,-2,21,6,-45,28,-15],#[82,40,63,31,-26,84,-54,-75,23,-20,-100,-56],#[49,5,49,33,63,-96,-23,99,-100,-15,-57,-67]],ps:=[(.thin 2724,17,0),(.thin 669,25,0),(.pivot 47 8,1,20),(.pivot 3792 8,20,1),(.pivot 151 6,21,26),(.pivot 1237 1,23,26),(.pivot 3936 7,24,0),(.pivot 3936 3,24,21),(.pivot 3880 6,26,21),(.paired 322 3712 #[50,0,50,50,50,50,61,50,50,50,50,50],0,0),(.defect #[2,4,2,4,2,4,3,0,1,3,3,3],0,0)],ts:=[5560872960,83509648899,18397011462,61213526022,27350559750,158034329103,7165980690,8537518101,8775025173,9642462741,94220070936,39660575256,46651173912,49311674904,96439402008,1059356190,37601705505,40027846701,3207100473,50480317464,28520778249,19734759948,16336587291,608733729,14291077674,88489364016,1867024947,16618916412,32382159423,32806047747,13504647225,23639396415,40977076293,11004581394,2091947565,20601411120,9046365750,73348191804,33894471231,131440352271,88243215390,39786421284,27437079606,39622843452,36433863249,47761631256,90226599981,122157312054,97380771900,12898315782,73754783265,20425256520,16210767435,53823450702,6445641300,8804938758,13602174015,56585401410,43893175374,71369709060098,78643200000005,37108832010248,10233514819595,10415449571342,23744724860945,2247065862164,4569728286743,17561472466970,3593994241,21549809668,7291011079,3109552138,13944225805,57622659088,47708897299,18916048918,40897609757,159366512672]})))) (.split 363 (.leaf {ix:=[3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,20,22,23,25,27,28,29,30,32,35,37,38,39,40,41,43,44,45,46,47,48,49,50],sq:=[#[92,9,9,-40,-100,-77,31,-33,5,32,-30,35],#[19,-20,-20,-7,2,72,100,-30,-64,-45,0,52],#[9,7,7,-100,51,-58,19,65,-50,-31,26,-21]],ps:=[(.thin 3944,21,0),(.thin 1693,22,0),(.thin 1237,23,0),(.pivot 47 8,1,20),(.pivot 3792 8,20,1),(.pivot 3792 2,20,24),(.pivot 3728 2,20,24),(.pivot 363 2,24,20),(.pivot 299 2,24,20)],ts:=[2178444294,1450994706,1053077010,2251599384,1254403611,1709747742,219459108,1176546858,1063300653,246967350,205298742,1262267958,913877049,1874898495,28356162,800630856,522230862,858829836,13415448,4764699,462468129,110933028,1367651367,257209392,454603827,210809913,675591228,3782784063,516731973,14989881,11844168,386185821,1141161993,291815439,2008596534,335855673,2736832575,1521008718,871415889,57458772,1185202263,611894784,1104201225,1703462415,740869695,107793426,780979296,368102499,250139154,81056349,137679465,3980187651,558422037,2345195562,1984223286,735369279,371251266,298113093,390125643,1457313873,1329126912,1999167030,1836375609,1005117000,1265426022,518315625,388034985986,786432000005,441083756552,206613774347,718291599374,357472665617,279789699092,166823460887,13296992282,465567745,314572804,1505230855]}) (.split 814 (.leaf {ix:=[3,4,12,13,14,17,18,19,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,41,43,44,45,46,47,48,49,50,51],sq:=[],ps:=[(.thin 3944,21,0),(.thin 1237,23,0),(.pivot 3792 8,20,1),(.pivot 3792 0,20,25),(.pivot 3280 0,20,25),(.pivot 3716 5,24,17),(.pivot 814 0,25,20)],ts:=[932743680,1285833219,1893763590,320113161,165186060,791972367,814757394,1353463320,27554328,265050651,1546940955,110132763,664570395,533236266,386959920,1091603001,1144289340,896569353,1036554270,731418666,1359777837,22843440,852529206,1520996409,1149014082,16553511,413701707,821861376,357866499,2471009301,1978702875,708615201,861183033,1267768386,107781189,1506843720,2187108864,3197674011,4078477881,1476174396,87335496,545040387,95987748,713336901,1764797952,2215423515,780971553,423931449,22851132,909160008,92843607,1576842240,4606964739,169915425,649638948,1218229305,994884123,108575268,93633081,760527432,3629431377,245414487,919388187,167559201,407420979,1750646841,361807947,30720078,2555953245,364864339970,786432000005,233998123016,385936785419,117382053902,30497832977,222207934484]}) (.leaf {ix:=[3,4,11,12,14,16,19,20,21,25,27,28,29,30,32,33,34,35,38,39,41,42,43,44,45,46,47,48,49,50,51],sq:=[#[100,-23,-23,-7,-48,-69,14,-3,6,21,-79,36],#[51,-9,-9,6,-22,5,-15,-22,-64,34,100,40],#[31,-21,-21,-28,65,81,80,-7,-56,-100,-33,84]],ps:=[(.thin 1693,22,0),(.pivot 331 5,17,24),(.pivot 362 0,18,24),(.pivot 3792 8,20,1),(.pivot 2858 2,23,25),(.pivot 810 2,23,25),(.pivot 3716 5,24,17),(.pivot 2692 5,24,17),(.pivot 3732 0,24,18),(.pivot 3281 2,25,23),(.pivot 1233 2,25,23),(.paired 808 3264 #[50,50,50,0,50,3,50,50,59,64,50,50],0,0)],ts:=[1090795008,1002714627,1567374339,1823766537,891058188,1388869659,66863649,169900065,1660188708,916219431,51148839,864319530,544241709,556038195,4209016347,1322810940,2325513231,513573906,175408149,508855320,472679457,3965988,1840284711,956335152,1292928051,844663362,519081984,556044291,78680070,320114706,1287426075,1239453726,3161493540,1208782902,1942523964,1270912512,221025819,3117454878,606377508,1018467891,438082626,579640392,5546496,924885507,861184539,883204641,190358067,467182161,1106552835,2278336533,1794680859,593012766,840738861,92842035,964995126,810854457,486058068,191147565,335064645,710192715,1079030811,690533445,678736971,786432000002,218981990405,15086125064,658450415627,205105397774,310175858705,49952587796,90323288087,289127792666,143707078685,152806096928,408158209,1053032452,93585415,1609826339]}))))
set_option maxHeartbeats 135000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_7

namespace B2Child30_Chunk_8
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 378, 567, 3792, 3944]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 1685 (.split 127 (.leaf {ix:=[3,4,5,6,9,10,13,19,20,24,25,27,28,29,30,32,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49],sq:=[#[37,-94,80,-91,44,-42,24,-100,95,57,16,31],#[67,-39,77,-27,55,-80,-96,-79,87,100,-5,-46],#[10,23,16,48,0,71,-100,12,-62,34,33,11]],ps:=[(.pivot 362 11,18,22),(.pivot 3776 8,20,23),(.pivot 3944 1,21,22),(.pivot 3936 7,21,23),(.pivot 1685 11,22,18),(.pivot 661 1,22,21),(.pivot 127 8,23,20),(.pivot 47 8,23,20),(.pivot 127 7,23,21),(.tangent 149 66 40,21,0),(.defect #[2,4,2,4,2,4,3,0,1,3,3,3],0,0)],ts:=[1362134016,15099505155,596136963,31483395,1710498831,98296932879,35608081935,80533797903,87680111637,339133886997,67879319067,16899652635,3278651931,28071713307,20174372379,455359518,150170783262,19050553374,43197170721,7582803492,18244463652,13331618343,156260924967,17323050,77615362605,23780948013,433356333,6882882096,4249125936,38871000627,23035412025,140940444729,11176019004,3374615043,5521574421,12888082983,65597901363,32430919686,1738838031,77213503527,4636053546,76825792563,10103328822,4983656511,225851512326,1566611001,136139283465,11934145563,55750204449,133834251303,12596322840,500034742281,51120482337,147596814375,122366504475,99112496673,36132664329,119039112204,57104446491,16558371879,66482925207554,78643200000005,719240822792,24148707901451,28230593544206,8785504763921,17163656626196,159624462359,26599022395418,24145821697,6598448381981,1087635460,20917518343,305193025568]}) (.leaf {ix:=[3,4,5,6,9,10,19,23,24,25,27,28,29,30,32,35,36,37,38,40,41,42,43,44,45,46,47,48,49],sq:=[#[80,-20,-32,-49,2,88,53,-3,-37,-100,23,49],#[83,-81,14,61,-31,-100,24,25,42,-35,-2,20],#[12,-67,47,-100,-44,16,-35,11,29,45,-7,12],#[69,34,80,87,-72,100,-68,-88,50,-25,-73,-46]],ps:=[(.thin 2724,17,0),(.thin 127,23,0),(.pivot 31 7,0,21),(.pivot 23 7,0,21),(.pivot 47 8,1,20),(.pivot 362 11,18,22),(.pivot 3792 8,20,1),(.pivot 3936 7,21,0),(.pivot 1685 11,22,18),(.pivot 661 1,22,21),(.tangent 149 66 35,21,0),(.paired 808 3264 #[50,50,50,0,50,9,50,50,60,68,50,50],0,0)],ts:=[533223936,1384931328,20470275,734536719,2161915407,313015311,1767137295,439632408,923292696,1049120283,455374875,612661278,47995425,146307105,610294311,985422378,314602026,208435254,177762873,1965325824,21265944,1712881200,1106543616,106202127,1762427928,89687091,1097106492,526944774,1196198424,1398311463,1236306495,535595586,494702616,908365851,808488990,779391021,806916153,979931196,727488000,811636242,968136222,210015777,446731824,2349897276,989369922,2088015429,112499721,2322373644,479763477,3520109604,1376295981,1301584950,37788729,799841349,252486204,204515355,902080554,2703009861,1213507656,2739185739,2249238606,288601669634,493551353861,119064231944,49797660683,786432000014,711978909713,291467427860,467164987415,726689120282,218577764381,352321537,398721028,1349517319,989331466,110871969824,5319426083]})) (.leaf {ix:=[0,3,4,6,9,10,16,17,18,19,20,23,24,25,27,28,29,30,32,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48],sq:=[#[16,85,-30,8,-28,-20,-52,-15,-99,83,100,12],#[100,7,-5,-74,-80,23,59,-30,-15,-91,-7,93],#[22,-9,41,32,-100,-68,18,-44,36,66,-25,-22]],ps:=[(.thin 2724,17,0),(.thin 1685,22,0),(.pivot 47 8,1,20),(.pivot 55 7,19,21),(.pivot 3792 8,20,1),(.pivot 3944 1,21,3),(.tangent 149 66 40,21,0),(.tangent 149 1536 40,22,0),(.paired 322 3712 #[50,0,50,50,50,50,62,50,50,50,50,50],0,0),(.defect #[2,4,2,4,2,4,3,0,1,3,3,3],0,0)],ts:=[20897875971,4989155331,44252553222,13584857094,17955056649,19742611980,95748115983,39012572175,92470282779,28143295515,8923663911,12074898471,1631087655,8852904999,7530115626,34783133226,16221772845,19421761590,26826021942,12450826809,29415740997,30133756455,10096255566,19092252672,110654171154,29109037077,4673021976,17914963995,14889560094,22063137,4443383859,34204330047,12220411455,2429334528,73158669315,23349998601,73007674407,116672738352,51689862207,1793111106,93794645061,94528386126,50536954368,89985169923,13334002185,14074034715,26433600042,2320022064,5918734911,83286343689,17883512859,5512937508,37168398375,64419840063,66242789445,76982304840,25253167179,35964371022,72454817283,32548111914,14865188430,5710333524,60751136352,4389127779,2559415418882,78643200000005,11701088944136,10612848721931,13966454292494,18010343473169,973602817,16820994052,9532342279,1330178162708,3313942659095,58974535706,169936158749]}))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_8

namespace B2Child30_Chunk_9
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 378, 3528, 63, 215]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 814 (.split 223 (.leaf {ix:=[0,3,6,7,8,11,13,14,16,17,18,19,23,24,25,26,27,28,29,31,32,34,35,36,37,38,40,41,43,44,45,46,47,48,49],sq:=[],ps:=[(.thin 3281,22,0),(.pivot 2848 10,11,23),(.pivot 3520 9,19,20),(.pivot 63 9,20,19),(.pivot 223 10,23,11),(.pivot 223 5,23,15),(.paired 3840 208 #[50,50,50,50,50,50,50,50,33,49,100,69],0,0)],ts:=[99128832,9451011,95976963,313821699,206074374,385393158,201358860,707036175,534025749,211582491,3505947675,224961057,606360612,890279463,1277188650,957121578,127437354,1439995434,675586602,299659824,293377584,721976883,213951030,535598649,877691967,1291359807,856465983,572557893,411343947,624468555,783329280,615032847,199010322,134522904,181708830,405055521,1270130727,843884586,70035516,969713727,596944974,55094787,515159049,596161548,22066242,106214469,129807447,1440004650,1442363967,915454545,73973802,386973780,477414981,129812040,638633547,903661134,618186321,2037696093,1148242986,22072368,839961675,1023986769,685034589,1022413920,237554790,357399527426,786432000005,121155354632,14561574923,333293027342,84007452689,3767795732]}) (.leaf {ix:=[0,3,6,8,16,22,23,24,25,26,27,28,29,31,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49],sq:=[#[16,67,-98,-100,-52,71,49,-38,-20,-39,-15,48],#[90,-75,-100,43,-11,35,25,49,-45,21,-48,-26],#[55,-49,-100,49,-28,31,45,42,-48,-6,-73,-17],#[11,-2,-1,-57,-80,36,66,-3,-2,-100,54,59],#[69,76,-33,-8,10,44,-88,-71,-100,-3,17,39]],ps:=[(.thin 3281,22,0),(.pivot 63 9,20,19),(.pivot 215 3,21,23),(.pivot 3872 3,23,21),(.tangent 209 3072 30,22,0),(.tangent 3264 17 40,22,0),(.tangent 3712 320 40,20,0),(.defect #[1,1,4,4,3,4,3,0,4,2,0,0],0,0)],ts:=[21412213251,3766242822,11271177222,9081735177,2316071433,902846994,3561762837,4713105429,40465883160,190345752,1859145246,117210654,5232950820,14795965476,5969048103,21132238893,1526490669,9509569581,6845133363,10697863734,22263137337,8743586304,4968712710,2475723276,14203783695,7180159524,2426964525,11531487801,10340043327,3618409029,611880978,9031421976,12080418843,4992307248,472682547,23213936697,1500549186,3380123139,2705364513,2707723815,5761439274,2158794285,18315253296,6067362840,16302775365,12951790104,23259554337,19118203434,3656163885,230466111,6639886920,10963690062,21273815088,17042024505,5815707717,22478628942,7744040466,20915203605,45570633264,6889975353,6148369980,8524181055,15464443461,1232383563,6230045097986,7438879162373,7864320000008,7729180311563,1787559937,3330539524,313585827854,1285245370385,1587148750868,2623537159,2880700426,1765539853,20125581335]})) (.split 1267 (.leaf {ix:=[4,6,7,8,10,12,13,18,19,20,21,23,24,25,26,27,30,31,32,33,35,36,37,38,39,40,41,42,43,45,47,48,49],sq:=[],ps:=[(.thin 2724,17,0),(.thin 3880,21,0),(.pivot 3520 9,19,20),(.pivot 63 9,20,19),(.defect #[4,4,1,1,0,0,2,0,0,3,0,0],0,0)],ts:=[1183598598,3363598860,17495788044,2592906255,915445266,1163950101,1493472792,4870411803,7267456542,4296317982,4617180705,10016016420,1716014628,3144181284,3689189412,28792092711,5387880999,857250855,363362346,3897596970,1309447725,1583914032,4481120307,3346303539,21088991292,298091580,12895163964,1897697346,480545349,1122278469,22790836296,6224647752,1686938187,19485468684,1809623076,4271941671,3284969532,863545422,4919963145,406629927,4673023539,2771430975,2493034050,2854006350,3753684564,92058630,14243902497,4245992487,17168643132,1462023231,1145877573,3057693768,3395859531,5035570254,3305421315,2441919021,592230966,18375817788,8339372616,3056908875,1108130394,3922771968,3107241996,1859960862,16426254372,7902117930,8935489602,14044938309,1978712136,5269143636,972865626,2403596500994,7864320000005,650782703624,2405387206667,30851727374]}) (.leaf {ix:=[3,4,6,8,11,13,14,16,17,21,22,24,25,26,27,29,31,32,33,34,35,36,38,39,40,41,43,44,45,46,47,48,49],sq:=[#[9,87,11,-100,17,-18,-31,-12,6,-22,-13,16],#[26,35,16,-100,-11,-6,10,-25,3,-30,15,24],#[53,-31,100,16,2,-35,-8,3,-70,-1,61,-47],#[20,73,-25,-100,-12,1,-15,-15,23,-21,-21,30]],ps:=[(.thin 2724,17,0),(.thin 3880,21,0),(.thin 814,22,0),(.pivot 63 9,20,19),(.tangent 47 768 39,22,0),(.tangent 808 6 36,22,0),(.tangent 3712 320 40,20,0),(.tangent 38 776 31,22,0),(.paired 47 2816 #[29,44,58,52,50,100,50,50,50,50,50,50],0,0),(.paired 31 3264 #[61,43,19,0,91,50,50,50,50,50,50,50],0,0),(.paired 31 1216 #[70,53,40,50,100,50,50,50,50,50,50,50],0,0)],ts:=[47218176,14593065984,4905799680,690525696,6567518214,5935225353,14553749001,5141729292,2415166488,8869407780,17846532132,7547421732,1139575332,4349792292,2673120804,3388764711,1718378538,4514150442,16521394233,2062058553,2514260025,1291355199,11903473218,2016451584,9172982790,1094753295,22846482,3012860949,5995011102,2063637537,12309273636,5087468586,1078238259,5911649337,9780108351,2058920481,4944339522,2794234443,3075778569,511223844,10361284674,2721884241,5489339964,659862552,31970866212,20630516793,15111337026,2425402440,4778406987,3336090708,12686767191,7456209408,992524803,2271263259,176208438,2673916476,501791298,685816401,6477888090,7471939584,603242553,1200144465,394448338946,7864320000005,2129495064584,58626932747,615477411854,45684621329,992840515604,402653185,206134837271,3641180164,3645112327,1392771098,3774087178,302776349,993263648]})))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_9

namespace B2Child30_Chunk_10
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 378, 3528, 63, 3880, 371, 87]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 319 (.split 1235 (.leaf {ix:=[0,3,8,10,12,13,14,17,18,19,20,24,25,27,28,30,31,32,34,35,36,37,38,40,41,42,43,44,45,48,49,50,51],sq:=[#[43,-40,-40,43,100,17,-32,65,-45,-5,-89,36],#[42,3,3,42,-24,-100,-21,95,-89,68,71,-93],#[58,-34,-34,58,30,-13,-20,-12,100,-4,66,-1],#[20,58,58,20,33,37,-100,-64,-8,52,-11,-31],#[35,-12,-12,38,-28,-97,-20,100,-48,65,47,-70]],ps:=[(.thin 2724,17,0),(.pivot 3712 6,14,24),(.pivot 3520 9,19,24),(.pivot 3880 7,21,23),(.pivot 2856 2,21,25),(.pivot 319 6,24,14),(.pivot 319 9,24,19),(.pivot 63 9,24,19),(.pivot 211 2,25,21),(.paired 2848 1232 #[50,50,50,50,50,0,50,50,46,50,50,100],0,0),(.defect #[2,2,4,4,0,4,0,3,4,1,3,3],0,0)],ts:=[16810002432,10407677952,2827241475,19919562246,7430220297,20500723209,27158661129,19004150793,19396588041,24842634249,2080147980,8399917071,48739160082,1889832981,48872853528,24465934878,10090735137,7290243108,15060198948,2249224740,40680585252,26848038948,5026908711,12826741290,11170504749,16903604781,22964631603,59310375987,47137983027,32859525171,5300588598,12245561913,3505164348,35052885561,62689678908,6293067330,55259470899,52675255356,33773362245,47925995568,17110444110,13233334353,25689630804,52017802785,45046869540,102991965759,571780677,29662686804,79476077595,50108347443,10686084177,90810923553,25480444452,165457476144,47042837049,17154488907,99331127886,55728980001,8623276101,32118718536,545833044,122055082074,78643200000002,27378609291269,23725376274440,21952226131979,14815929827342,7382887563281,2723648372756,1324709314583,5346844213274,7876902913,10173284356,14858059783,2750152714,14750318621,8558739469,57570754592]}) (.leaf {ix:=[3,4,11,18,19,21,24,25,26,28,30,31,32,33,34,36,37,38,39,40,41,43,44,45,47,48,49,50,51],sq:=[#[37,-4,-56,37,83,-9,-30,7,-24,0,-57,100],#[1,-72,-17,1,54,93,-41,-59,14,39,100,2],#[28,-56,-44,28,-100,28,47,-1,87,-25,-6,70],#[35,-44,100,35,29,0,-12,16,22,-59,-6,2],#[68,99,27,68,-57,100,-82,-95,15,29,-92,-41]],ps:=[(.thin 2724,17,0),(.thin 3724,22,0),(.thin 1235,25,0),(.pivot 3712 6,14,24),(.pivot 1363 7,17,25),(.pivot 1107 7,17,25),(.pivot 3520 9,19,24),(.pivot 3880 7,21,23),(.pivot 319 6,24,14),(.pivot 319 9,24,19),(.pivot 2860 7,25,17),(.pivot 2596 7,25,17),(.paired 31 3264 #[74,37,12,0,96,50,50,50,50,50,50,50],0,0)],ts:=[430993923,806909958,374367753,180123660,1018455567,141571602,88877589,805337109,18897435,396387867,55865886,533223969,147088929,111691812,24402468,30696996,600863268,92043300,349206585,258768396,48004635,158891556,256409130,1216642611,77102649,204504639,221807616,136086573,158106672,786465855,1110477321,82610745,96766524,449088063,981505557,1605932589,726701616,243045942,970497030,165977109,742431771,390896682,189570114,2399307,104636946,973644309,609526296,157327899,1280352801,324051513,837591615,1047568962,181707342,551331861,758949927,986228778,114862131,228108357,607955016,1229236299,786432000002,565934555141,157348528136,560410656779,10286530574,43539234833,282898464788,78067531799,256007995418,69662933021,65872330784,140157911075,232783873,78643204,60555271,254803978,110100493,29884454]})) (.split 1183 (.leaf {ix:=[0,3,4,10,11,12,15,17,19,20,21,24,25,28,30,31,32,33,34,35,36,37,39,40,41,42,43,44,45,48,49,50,51],sq:=[#[35,-45,-45,35,100,1,-22,-1,-39,25,-54,75],#[100,-49,-49,100,-35,69,-64,-50,72,73,98,-42],#[22,52,52,22,7,-53,-100,59,-78,31,33,-25],#[20,61,61,20,15,81,-55,-62,16,-36,-100,-35]],ps:=[(.thin 3724,22,0),(.pivot 3520 9,19,20),(.pivot 63 8,20,24),(.pivot 3880 7,21,23),(.pivot 3776 8,24,20),(.tangent 2688 1344 34,20,0),(.tangent 2688 36 33,17,0),(.tangent 2240 1792 33,20,0),(.tangent 644 2080 36,17,0)],ts:=[751839753,19679241,1212701193,956328969,562329609,286296588,450662415,1854443538,195856920,523799067,516722715,995659806,1469091873,90458148,936666660,626815524,789614634,1145077296,979143216,51154992,109349427,502559289,200577090,1669633572,166762056,58235952,530881587,6116908089,600874056,259564038,814785057,1208001090,2153292363,1010606670,935897088,40937475,1005103140,283945005,2726602830,1115991558,5506641441,40939044,3831541311,454602306,229684263,582005808,129021000,2399450199,2220145155,1628748330,5428001364,3687627351,2507979354,121159686,456966177,354730020,954777666,193511493,1690878024,2180825163,4674601038,5575852122,4663591005,468540456962,323781132293,677150195720,786432000011,709116297230,160432129,33816580,1771831303,11010058,21377581073,189217898516,26721386519,12660768794]}) (.split 1181 (.split 363 (.split 367 (.leaf {ix:=[0,1,3,5,6,9,10,17,19,24,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,54],sq:=[#[11,-6,-18,11,4,46,57,0,-96,-49,-49,100],#[69,-100,-29,69,9,51,-15,21,27,4,35,4]],ps:=[(.thin 2724,17,0),(.thin 3717,18,0),(.thin 3724,22,0),(.pivot 3520 9,19,20),(.pivot 63 8,20,24),(.pivot 3880 7,21,23),(.pivot 87 7,23,21),(.pivot 3776 8,24,20),(.pivot 3776 4,24,28),(.pivot 1181 1,26,25)],ts:=[525353472,1121482752,109347843,397161990,132142086,1144289286,1119123465,3248785932,95975442,830507544,349189659,451447326,401902116,415266858,918578733,615023661,70027821,1402234416,276854835,520651827,92834355,449872959,1532004930,1141936128,1457295372,81039375,732205122,91263048,950834715,216307272,425499687,641768523,165978651,1580769834,84976200,139241502,1509206067,38578242,199010382,1190702619,972860982,1817488953,153398862,334278225,123514455,637056027,2949167694,898940988,148684878,30721587,231261762,169920069,1004324424,456182805,1484049438,502582308,995675181,14208051,951635001,536398917,493145163,30723150,622120020,660655191,336645222,71007731714,675431055365,633632194568,124603858955,585124282382,323319496721,786432000020,194062319639,589903429658,30424694813,191889409,808452100]}) (.split 318 (.leaf {ix:=[3,6,11,13,19,24,25,27,28,31,32,33,35,36,37,38,39,40,41,42,43,44,45,47,48,49,50,51,52,53,55],sq:=[#[27,67,-33,-2,-31,-53,76,91,-100,-45,-90,-14],#[93,-100,-19,98,-3,54,13,-45,44,-18,2,53],#[13,35,-27,3,-100,32,23,-3,-23,18,3,6],#[72,38,54,37,21,-6,10,8,-100,-49,-33,-23]],ps:=[(.thin 2724,17,0),(.thin 3724,22,0),(.pivot 3520 9,19,20),(.pivot 63 8,20,24),(.pivot 3880 7,21,23),(.pivot 87 7,23,21),(.pivot 3776 8,24,20),(.pivot 3776 0,24,29),(.pivot 363 2,27,28),(.pivot 3728 2,28,27),(.tangent 3712 320 36,20,0),(.tangent 3712 20 36,27,0),(.tangent 3712 12 37,22,0),(.tangent 644 2080 36,17,0)],ts:=[2110023168,2625136131,1140354054,3104859657,12312407052,297285138,6619413522,194265618,11300269074,8635049493,658263582,3561778209,712533540,2645583405,19192114221,5617509936,2011720758,4790188050,3826808853,975206433,1126987821,1694006799,6795591186,664568856,725124123,1455719457,13380387891,872186940,9359362614,3320351292,7680331791,3049033746,11797303335,17137176618,8826949683,4941975606,8234767884,3879507477,654351360,433363998,2725813293,26677386306,821075016,9071534604,6044557842,3510673953,8762466861,4592017989,4806713928,2868160566,667723836,338996754,2252385828,7950873615,8137258011,11227935798,1183626297,8392848444,7120401486,5350143057,7864320000002,3457327300613,111815688200,3597341294603,246790225934,4867414818833,2414451621908,336374267927,1276643377178,1418219225117,121110529,1057817886752,127354011683,116855144486,2973499396,1641283591,6072041482,44697649193]}) (.split 1684 (.leaf {ix:=[0,3,6,19,20,24,25,27,29,32,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,54,55,56],sq:=[#[100,-72,-48,59,-23,94,0,-4,1,51,10,13],#[11,36,-2,-32,87,-68,15,24,-100,6,-68,45],#[100,5,-13,37,-75,49,25,6,-44,6,-46,37],#[76,-89,89,53,100,29,-13,-25,5,-24,-14,-44],#[70,-23,-66,-69,32,-16,100,13,41,-66,50,0],#[26,-15,-23,22,-100,50,-4,-15,40,31,9,-4],#[29,23,0,100,48,-10,-42,-60,33,1,17,-13],#[47,-88,100,3,13,39,18,-15,3,-36,-22,-21],#[22,-10,-8,34,-100,51,17,-15,51,-27,24,10],#[89,73,69,100,-7,52,-58,-34,-87,0,-93,-29],#[25,85,-100,20,13,-19,17,-6,0,-9,18,1]],ps:=[(.thin 2724,17,0),(.pivot 63 9,20,19),(.pivot 63 8,20,29),(.pivot 3880 7,21,23),(.pivot 87 7,23,21),(.pivot 363 2,27,28),(.pivot 363 11,27,30),(.pivot 3713 2,29,18),(.pivot 3776 8,29,20),(.pivot 1684 11,30,27),(.tangent 3840 192 35,20,0),(.tangent 23 192 35,21,0),(.tangent 3712 320 36,20,0)],ts:=[11768965632,2391553536,6556497411,18632169987,25699049478,9178470924,138425874,91241490,950819346,10901543445,819486741,67650075,9247678494,5480667690,2726584365,9231951378,55864320,3424152582,268200978,7434955797,8449453080,5983988766,250113069,2362470927,3876352530,3544478250,2169008688,36873467949,158890038,6864009273,7559216694,6737396766,17561061903,14876969505,25288542756,1320454722,6037475349,267425301,3289683516,6456646665,526162962,3438320661,34078497816,7534844967,2456853564,11585757744,20913629187,10108839945,1943316498,11549583390,44860483644,7368910917,3319574076,6849128300546,1893761286149,5297001725960,859364917259,6795069751310,709321555985,2246914080788,470407446551,7864320000026,6016114360349,2636906497,370409476,5524684807,1380188170,501743629,55850041376,16196567075,5503451152,3833856019,2703753238,574763040806,6098780185,4918345756,8681422879]}) (.leaf {ix:=[0,3,6,8,19,20,21,24,25,27,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,54,55,56],sq:=[#[18,39,39,0,58,-60,-100,-68,43,20,37,-31],#[6,-62,-47,6,-100,96,40,4,16,80,19,-65],#[44,46,88,44,-30,44,-63,-20,-42,26,-100,-38],#[20,-49,-43,20,-100,66,4,-45,74,41,90,-33],#[32,76,74,32,8,-14,-100,-63,0,14,13,-92],#[100,-57,54,100,-5,40,30,14,-36,-28,-32,9],#[1,-84,-76,1,-50,39,23,-22,100,56,58,16],#[100,-61,76,100,5,40,-11,-26,10,1,-33,-21]],ps:=[(.thin 2724,17,0),(.pivot 63 9,20,19),(.pivot 63 8,20,29),(.pivot 3880 7,21,23),(.pivot 87 7,23,21),(.pivot 1172 9,26,30),(.pivot 1680 2,28,30),(.pivot 3777 2,29,18),(.pivot 3713 2,29,18),(.pivot 3776 8,29,20),(.thin 3724,22,0),(.tangent 3712 320 37,20,0),(.tangent 23 192 34,21,0),(.tangent 1664 20 32,30,0),(.paired 3840 46 #[50,50,50,50,50,50,50,50,67,63,0,30],0,0)],ts:=[1288980480,791170560,1442343936,1998342147,66866691,338973699,143949324,39352335,607137810,22037016,1027897371,2294054427,2242149918,2076212781,2261024310,954759225,338984508,2050262019,2268890118,1365279771,283149342,2764342332,965773827,567839298,755011617,528519228,1196201508,560764482,320117796,227318829,297312777,2910626325,1280352792,2231149104,1924440627,267428427,79472721,3844124232,3623138334,372814890,1006679094,371242056,22854177,1145092668,584366658,19708500,1612234755,350797887,2411251203,399558186,680314440,174640182,211602510,272157777,157338720,609119109122,551660814341,469536866312,248476336139,786432000014,199472185361,198501728276,169347121175,217564839962,482946318365,441038929952,177733633,30670852,623640583,146276362,30670861,426246160,124390735907,34675359782,52018544681,523763756,1307836435,140771350]})))) (.leaf {ix:=[1,3,5,11,18,20,24,25,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53],sq:=[],ps:=[(.pivot 331 5,17,27),(.pivot 362 0,18,27),(.pivot 63 8,20,24),(.pivot 3880 7,21,23),(.pivot 87 7,23,21),(.pivot 3776 8,24,20),(.pivot 2692 5,27,17),(.pivot 3732 0,27,18),(.pivot 3732 3,27,22)],ts:=[138422784,77873673,375925260,124267023,800277,33048597,2555937813,727483416,740066334,1130909217,811630113,14175783,1741194282,132152892,1623230997,2473365522,1711312926,227315760,234393654,1477742658,908367363,29136390,811636242,254842389,902862402,37787208,1232378907,14195748,519085122,968924232,1218223179,1090822677,565486152,125085744,1739630664,73969170,305180181,642559524,80260659,798273078,637840959,504933954,3071061576,254063640,125088795,2699080791,246987267,128236065,2699868750,774683223,965001237,1488764952,1968488478,1009827897,1204076622,1584709716,2006237271,104646210,235193952,375180306,31509531,254856237,254856246,1333840962,655936581,467979336,342150222,983878755,9770631170,16308240389,604306145288,50013929483,445939974158,786432000017,490064314388,172278153239,369562484762]})) (.leaf {ix:=[3,6,9,11,19,24,25,27,28,29,32,33,34,35,36,38,40,41,43,44,45,46,47,48,50,52],sq:=[],ps:=[(.thin 3717,18,0),(.thin 215,21,0),(.thin 3724,22,0),(.thin 1181,26,0),(.pivot 63 9,20,19),(.pivot 63 8,20,24),(.pivot 3880 7,21,23),(.pivot 87 7,23,21),(.pivot 3776 8,24,20)],ts:=[1211910144,1541429760,953966595,508847619,335026185,697574409,389297673,370427913,456940041,102254604,58219020,773070351,147859983,545021967,883189263,651961362,201340434,1589778,1132488213,507274776,4018690587,4133512731,59787294,187981854,639395361,269764644,1000364580,140797479,72376368,348415536,998796288,3310906371,55864326,665349135,41708565,502559247,889483794,579629619,3837817398,520648713,1117550610,751073313,1035761700,356284461,335837235,817133628,130579983,1411677717,351567414,316965906,494699553,105415728,103842876,164398146,2518190610,36211254,2480441916,2609418300,905221635,92050950,538744341,3004208667,937465380,180917802,1145869881,298096191,117216837,524271747074,615169916933,686854766600,786432000011,137723117582,696457101329,161142276116,213264629783,648947957786]}))))
set_option maxHeartbeats 135000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_10

namespace B2Child30_Chunk_11
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 378, 3528, 63, 3880, 371, 4008]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 684 (.leaf {ix:=[3,4,5,7,8,12,13,14,18,20,21,22,23,24,25,26,30,31,32,34,35,36,37,38,39,40,41,42,44,45,46,48,49,50],sq:=[],ps:=[(.pivot 347 2,17,23),(.pivot 91 2,17,23),(.pivot 1363 11,17,24),(.pivot 3520 9,19,20),(.pivot 63 6,20,23),(.pivot 31 6,20,23),(.pivot 4000 2,23,17),(.pivot 3744 2,23,17),(.pivot 3968 6,23,20),(.pivot 684 11,24,17),(.defect #[4,4,2,2,1,0,1,0,1,0,3,3],0,0)],ts:=[9953095680,78658560,997223427,2732878854,131374095,1023187986,3795359253,1154522133,5660762136,4124875800,1311807003,221019678,2644024353,2644024356,10328231463,25042380327,5619872295,515151399,7276876842,1863083562,5619873834,7276893738,6252960810,11951439405,892634157,3310130736,5151168051,14637898803,892635702,512005686,3685252671,937462335,2923207743,2418318411,2732892738,4644710451,512010312,13773614616,3464277534,4371033645,2824908363,4232621646,3433608231,24592562697,10137156141,9053452866,1539095112,41211445257,2436415500,547405863,3182739498,652001343,3422601285,6978846795,2644035150,913967677442,2320532766725,199438368776,7376220979211,1460548927502,2733654933521,188941860884,10496507927,309654454298,7864320000029,46223327264]}) (.leaf {ix:=[4,8,9,10,12,14,15,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31,32,34,35,36,37,39,40,41,42,44,45,46,48,49,50],sq:=[],ps:=[(.thin 2724,17,0),(.thin 3717,18,0),(.pivot 556 7,7,24),(.pivot 3520 9,19,20),(.pivot 63 9,20,19),(.pivot 63 6,20,23),(.pivot 3744 2,23,17),(.pivot 680 2,23,24)],ts:=[267409923,55074819,45645315,48783369,69233679,62155797,800283,285513243,106999323,40135710,37000737,14969898,3975210,75520557,172273197,31495728,72396336,33057843,1617462,133738047,247764546,832587,59030019,14989866,62962221,28359216,22067766,254065215,11844171,7125582,3981366,837165,1623606,228117504,53529627,37801005,18140223,2411592,23645265,1625178,14209548,55890450,62968344,17355300,78696999,70046253,138465840,37802547,372036159,283169355,108581454,66115590,136108071,2414643,29939766,841785,59824188,156555333,20502600,82630731,78698589,24510726146,63302270981,78643200008,28203024395,28903735310,28167634961,489947156,18095800343]}))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_11

namespace B2Child30_Chunk_12
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 378, 3528, 63, 3880, 3724, 319]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 1235 (.leaf {ix:=[0,3,4,5,7,10,11,18,19,21,24,25,26,27,30,31,32,33,35,36,37,38,40,41,43,44,45,48,49,50],sq:=[#[0,14,14,0,-97,-4,33,-26,40,20,79,-100],#[0,7,7,0,-87,37,58,71,-88,-20,-100,-32],#[36,-1,-5,32,100,55,-88,-32,-17,3,30,57],#[13,-18,-2,15,1,23,1,30,-33,24,-100,20],#[36,13,65,23,79,-36,30,48,-100,-36,17,-96]],ps:=[(.pivot 1371 5,17,22),(.pivot 1363 5,17,22),(.pivot 347 5,17,22),(.pivot 3520 9,19,23),(.pivot 3264 9,19,23),(.pivot 2856 2,21,24),(.pivot 2692 5,22,17),(.pivot 3712 6,22,23),(.pivot 319 9,23,19),(.pivot 211 2,24,21),(.tangent 2688 36 31,17,0),(.tangent 644 2080 34,17,0)],ts:=[589062144,1523332611,161235459,108549123,3884210691,1270115343,923306511,368085528,11039259,1324376097,48000033,416841249,652773921,1163943972,509635626,1645244970,78672432,657487920,313033776,1274841648,796683318,696807990,1031043126,397183545,740069379,1409324547,359437830,270571017,1275631119,757372464,173053509,3284964936,86547477,674798625,720411684,358652970,643341357,2321587269,998808651,544252434,925671963,494707239,642556461,2842993203,285516342,2415174207,817145856,2408884236,1097115678,1485613089,3183519789,2714019894,208447554,1694017617,415279188,1455730209,3398217252,964996674,4093423173,97562193,64635273218,173632389125,335441559560,633522094091,97607221262,738926002193,188424388628,564614135831,207154839578,786432000029,63700993,158859268,44816400416,146276359,1270874122,548929549,52721614883]}) (.split 814 (.leaf {ix:=[2,3,7,8,10,11,19,21,23,25,26,28,29,31,34,35,36,37,38,39,41,42,43,44,45,46,47,48,49,50,51],sq:=[],ps:=[(.thin 2724,17,0),(.thin 215,21,0),(.thin 3281,25,0),(.pivot 347 5,17,22),(.pivot 3520 9,19,23),(.pivot 2692 5,22,17),(.pivot 3712 6,22,23),(.pivot 319 6,23,22),(.pivot 2860 7,24,17)],ts:=[476608515,291780108,154163724,78673935,635467794,708602901,232808475,952386078,531652638,1821404190,423903777,383015457,349206561,91253799,492329517,1657036845,912285744,117990960,860387382,78675486,1045988355,299664414,379094064,84182067,408979971,232819251,1086884418,261918750,347639868,37000707,157326339,704684586,1005101622,201368133,133734990,425502726,2003085321,1166321724,314615883,162834513,462466560,354725403,375959073,33861156,418426416,352366134,562343490,121941573,404272131,888714264,411350046,723563565,107787318,437302329,631551036,88912971,143963214,962638932,421061984258,786432000005,707069214728,82860048395,268944015374,53349974033,151583195156,181167980567,13329235994]}) (.leaf {ix:=[0,3,4,10,11,13,25,26,28,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,47,48,49,50,51],sq:=[#[46,-5,4,2,-43,-60,48,52,52,-25,-100,30],#[18,-16,-36,7,100,-52,-49,2,-7,71,-40,29],#[17,20,-41,1,-4,31,-20,-15,9,-37,15,100],#[1,-39,34,-3,96,10,33,86,-61,-100,13,9]],ps:=[(.pivot 347 5,17,22),(.pivot 339 5,17,22),(.pivot 370 0,18,22),(.pivot 3520 9,19,23),(.pivot 3724 5,22,17),(.pivot 2700 5,22,17),(.pivot 2692 5,22,17),(.pivot 3712 6,22,23),(.pivot 319 9,23,19),(.pivot 319 6,23,22),(.pivot 307 6,23,22),(.pivot 318 9,23,25),(.pivot 302 9,23,25),(.pivot 2604 7,24,17),(.pivot 2596 7,24,17),(.pivot 2860 1,24,25),(.pivot 812 1,24,25),(.pivot 3280 9,25,23),(.pivot 3281 1,25,24),(.pivot 1233 1,25,24)],ts:=[412899843,123500547,55850505,866678796,108536850,1390433298,802977810,33828885,838358037,202911768,810048024,52704795,250102305,71596071,1572099114,9467949,1280345088,1010598915,22053927,392463408,185631798,814777404,633111618,1387301379,552110598,524585499,440437308,169118271,2413595202,1448644611,21270573,302813253,2723453964,1329896484,910728243,263496207,2960171538,1894556181,1826923038,273719841,1139581479,523018803,704684601,367305285,566274054,679520298,463251507,1926801477,543467595,279227922,585936450,289446297602,216855478277,24304680968,302484553739,50809798670,558139441169,6691749908,786432000023,23435673626,202515677213,82919030816,18633719843,91422720038,286800740393,132504354860,187917926447,257083834418,94378131509,80203481144,624762028091,303562753,549715972,386138119,422313994]})))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_12

namespace B2Child30_Chunk_13
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 378, 3528, 63, 3880, 3724, 3776, 1175]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 363 (.split 1235 (.split 685 (.leaf {ix:=[3,10,19,20,24,25,26,30,32,33,35,36,37,39,40,41,42,43,44,45,48,49,50,51,52,53],sq:=[#[67,-20,-52,40,100,5,-27,-41,-22,16,7,78],#[2,27,15,46,-25,30,-66,-55,49,28,100,-30],#[72,-4,100,-14,46,-13,8,-28,3,-82,5,-41],#[27,6,6,85,6,-16,-68,-73,88,14,100,26],#[62,-8,-8,-99,-100,78,30,-69,64,-39,-1,20],#[46,61,61,-31,30,-56,17,1,-14,-100,47,-46],#[100,-33,-33,63,-19,52,-2,-41,21,9,12,34],#[76,5,5,38,25,-32,58,70,-100,-32,-100,-25],#[39,64,64,54,100,-42,-88,-26,-11,-50,53,-3],#[19,-42,-49,-57,41,-24,100,33,-37,-16,-9,3],#[88,8,36,-72,-100,91,25,-32,2,-47,-70,-23],#[46,-12,-12,68,-6,85,-100,-97,63,52,63,46],#[100,15,15,-35,-19,38,18,-26,-16,-39,-36,-14],#[43,83,83,94,100,-62,-83,19,-59,-41,15,-46]],ps:=[(.pivot 3520 9,19,20),(.pivot 63 8,20,23),(.pivot 3880 6,21,24),(.pivot 2856 2,21,26),(.pivot 3716 5,22,17),(.pivot 2692 5,22,17),(.pivot 3776 8,23,20),(.pivot 151 6,24,21),(.pivot 363 4,25,22),(.pivot 355 4,25,22),(.pivot 211 2,26,21),(.pivot 676 11,27,17),(.tangent 3712 320 34,20,0)],ts:=[3603439104,40911360,27757920771,25778477571,12704045574,25474907151,6823893519,7530103317,12251847192,12431943183,16677104649,33378561036,17406127119,5663124501,2206755867,836791326,47257512996,7116450855,11308919853,7692119088,2441900544,4697387538,1458074133,11179946541,1071149622,2337306624,434927640,23784093726,10591696941,9422272563,3056107038,59856158265,24780506127,42325017618,13160973333,66329281581,35692250172,44810142783,14088964653,13700468751,29921325,6234083388,4319909388,11065923087,6434625045,9508787742,5707175460,36669789738,11527558701,10720679484,4979211632642,5532910878725,6954154721288,3218673500171,2279680770062,7864320000017,7040718077972,4740590862359,2440635875354,3597085704221,7746002092064,5621967224867,2036858881,303562756,6627262471,196332748838,1921253386,1351090189,5741740048,8977121299,5865209878,121110553,11904221212,4632870943,5141692450,3060793381,4863295528]}) (.leaf {ix:=[3,4,10,11,19,21,24,25,26,27,28,29,30,31,32,35,36,40,41,42,43,44,45,47,48,49,50,51,52,53],sq:=[#[75,-40,-39,36,73,18,-5,-2,-36,-35,-47,100],#[21,-7,-8,97,42,-22,-91,-68,81,58,100,6],#[39,54,53,-79,45,40,-10,-100,-29,-7,17,-6],#[29,-76,-75,-29,-66,96,77,-28,-10,29,100,16]],ps:=[(.pivot 3520 9,19,20),(.pivot 63 9,20,19),(.pivot 63 8,20,23),(.pivot 3880 6,21,24),(.pivot 2856 2,21,26),(.pivot 3716 5,22,17),(.pivot 2692 5,22,17),(.pivot 3716 4,22,25),(.pivot 3776 8,23,20),(.pivot 363 4,25,22),(.pivot 211 2,26,21),(.tangent 644 41 35,27,0),(.tangent 209 6 34,21,0)],ts:=[165958656,231232518,1845783558,703097865,226520076,718809618,322464786,2332580373,1647602715,1175743521,159673380,163599402,2242927149,1850500653,334262805,3159914517,662206518,514358787,1448640015,1104969234,10255908,504135207,2677046838,861175353,19694628,769950762,15762477,180914733,368873472,1887473709,2201260095,386176512,112498239,3529545282,1425054741,44080152,2684132391,1763220534,746363964,2905119819,726704640,1020830229,2849284653,906011184,2394726966,3976241727,151036485,638624334,348430929,433367040,3190597638,155756568,1239459921,1738845726,3242503725,2242948668,3327438399,3190599246,374386257,847818324,121539919874,44277694469,469028044808,270868414475,214448996366,222201643025,778165026836,342899294231,699066482714,225254572061,786432000032,217055233,769916932,388497415,147849226,19400491043,12350914598]})) (.leaf {ix:=[3,8,11,24,25,26,27,28,30,31,32,33,34,35,36,37,39,41,43,44,45,47,48,49,50,51,52],sq:=[#[55,-96,29,100,66,14,24,24,-62,11,-89,16],#[92,-10,-12,-46,-100,79,42,-37,13,-26,-56,16],#[10,14,10,12,18,-60,21,47,-28,8,-100,3],#[100,14,-39,-41,8,27,-18,-58,42,-13,-53,94],#[47,38,100,87,-10,55,-100,-28,-26,-6,-33,-36]],ps:=[(.thin 1235,26,0),(.pivot 3520 9,19,20),(.pivot 63 8,20,23),(.pivot 2692 5,22,17),(.pivot 3716 4,22,25),(.pivot 3776 8,23,20),(.pivot 151 6,24,21),(.pivot 363 4,25,22),(.pivot 2860 7,26,17),(.pivot 2604 7,26,17),(.pivot 2596 7,26,17),(.tangent 83 132 34,21,0),(.tangent 3712 320 35,20,0),(.tangent 1232 3 35,26,0),(.tangent 1216 19 30,26,0),(.tangent 644 2080 35,17,0),(.paired 31 3264 #[79,33,25,0,88,50,50,50,50,50,50,50],0,0)],ts:=[19149625344,1671187968,4237306380,16509586956,11888518668,1620071445,1739609118,5416969758,1131697185,14177319,1415605260,4966345782,27967910400,4006900233,35177918988,3990385176,2063626791,6486520365,13223096880,11139052083,21496361526,633108486,2433251355,3398991360,2378989110,1248101397,3119023155,5033200146,663783966,7027591719,1516276275,15427471932,22738931712,14527008780,26370674703,18921590811,7791218718,29824684083,45079892022,7263522873,57006133317,2782434819,8094783018,13072897587,7033099830,7811667513,11111536197,20043832320,30611905542,1509989403,4677737508,21770837046,6226222137,22698826815,10232306757,3220479051,2100567736322,8206417925,1314044510216,3348234240011,1366634790926,7864320000017,583842398228,6228659404823,3100643426330,53628370973,3819010523168,857210881,4799594500,294069731363,733934518310,3733979143,7864330,23284678669,884507148329,266172629036,148707999791,7901282354]})) (.split 814 (.leaf {ix:=[3,4,5,9,10,12,14,18,19,21,22,24,25,26,27,28,29,33,35,36,37,38,39,41,43,44,45,46,47,48,49,50,51,52],sq:=[],ps:=[(.thin 215,21,0),(.thin 3281,26,0),(.pivot 347 5,17,22),(.pivot 362 0,18,25),(.pivot 3520 9,19,20),(.pivot 63 8,20,23),(.pivot 2692 5,22,17),(.pivot 3776 8,23,20),(.pivot 151 6,24,21)],ts:=[284708352,766013952,1292130828,380660751,16542738,1525705749,283143195,217082910,80234529,434128932,768364068,359427108,537163812,1196198436,486829095,228887082,1357417005,157321779,381453366,941394486,131363385,709398528,268210209,531664932,723554343,362582070,758157381,803770440,326407683,102274566,928028199,853317180,254056002,1057789509,641766984,521444412,581213253,691315272,727494189,38579763,831051,197440536,1169470509,546616374,37008447,7124043,2178462798,1875687975,224180790,2780084805,1956690522,778616868,128237610,721207368,336642132,38584413,670875744,63751689,531678738,443598372,648070698,452249136,460113465,950060610,203736645,220251732,283166301,759744096,786432000002,644061069317,50232557576,124242100235,73955278862,268457213969,387721199636,546875375639,162848047130]}) (.split 1237 (.split 303 (.leaf {ix:=[3,10,11,13,21,25,26,28,30,31,32,33,35,36,37,38,39,40,41,42,43,44,45,47,48,49,50,51,52,53,54],sq:=[#[100,-69,-77,65,63,27,0,4,-59,21,-47,80],#[76,10,-12,-84,-28,61,-56,-96,-1,42,100,23]],ps:=[(.thin 2724,17,0),(.pivot 347 5,17,22),(.pivot 331 5,17,25),(.pivot 362 0,18,25),(.pivot 3520 9,19,20),(.pivot 3880 6,21,24),(.pivot 3716 5,22,17),(.pivot 2692 5,22,17),(.pivot 3776 4,23,28),(.pivot 151 6,24,21),(.pivot 3281 9,26,28),(.pivot 1237 1,27,21),(.pivot 213 1,27,21),(.pivot 303 4,28,23),(.pivot 299 6,28,25),(.pivot 302 9,28,26),(.tangent 209 6 33,21,0),(.tangent 322 41 35,25,0),(.tangent 3712 320 35,20,0)],ts:=[1788358656,2323917315,1863859203,1730178060,5726813199,16692037647,4587285519,533220885,20690267157,8141171745,4074525732,3351014436,24932281389,3300685839,4309678116,2217768999,18881478144,388529694,16619699748,2469428784,16793501241,11041537596,1196983317,2294055963,7592248383,12803148324,8057031228,739282977,22502217216,8711345685,4236547614,15911130660,11061204537,8454182460,18757228098,8960646159,1876466739,16120323126,5466528840,2629082187,5882552832,6473163270,1083744777,1646830092,535601691,4202734110,431006241,16135266879,856467540,4094209551,13712272914,6517206570,17977881615,1083749403,37291078719,13346583627,6982888587266,1022824022021,1677685948424,2937146572811,1893859590158,360787476497,1978997932052,1437885530135,132229103642,2320676683805,166852558880,399089860643,2814052663334,1722791755817,3623153565740,7864320000047,3875536897,2448162820,164516855858,159193497653,530248630328]}) (.leaf {ix:=[3,4,10,17,25,27,28,30,31,32,33,35,37,38,39,41,42,43,44,45,47,48,49,50,51,52,53,54],sq:=[#[100,-49,-41,26,3,40,24,-42,-65,31,12,63],#[24,-19,-25,-21,-55,-15,69,34,6,-41,-100,-5],#[20,-24,6,-100,-45,53,15,-69,84,-53,59,15],#[100,62,90,-56,-17,-17,-21,14,-95,-48,23,-77],#[23,91,-7,45,-12,69,-45,-100,34,21,-93,-38]],ps:=[(.thin 2724,17,0),(.pivot 347 5,17,22),(.pivot 331 5,17,25),(.pivot 362 0,18,25),(.pivot 63 8,20,28),(.pivot 47 8,20,28),(.pivot 3880 6,21,24),(.pivot 2856 1,21,27),(.pivot 2692 5,22,17),(.pivot 151 6,24,21),(.pivot 3732 0,25,18),(.pivot 213 1,27,21),(.pivot 3776 8,28,20)],ts:=[1781279232,187193865,3859027980,2289311244,1068770316,10509894156,94391820,1067211282,2685688350,2604679713,226510881,1998346785,1310220288,1560307200,8717624844,43279896,2577163809,1690854957,2843764275,2207542272,398748675,1351904289,515140650,1860725805,3087559728,2138336307,990933504,46428675,59011590,747139605,636252699,612661299,751074834,1906343454,811631634,1228440609,489194547,80249910,1055425593,1658620428,5572692525,3660091404,1085313054,622106124,754226733,2832768006,4748516364,2760416277,1336187961,176987205,565484616,791190606,2846925327,1208001042,7631577633,4920746547,1124639292,5794472517,2282267211,339780174,475062337538,412320792581,642323054600,606368956427,126305697806,525829668881,212705476628,657691508759,728415338522,429097746461,44851789856,521711910947,786432000038,614203393,1154482180,382205959,957874186,476577805]})) (.leaf {ix:=[3,4,5,11,17,19,25,28,29,30,31,32,33,34,35,36,39,41,42,43,44,45,47,49,50,51,53],sq:=[#[56,-7,-19,0,38,42,20,-40,-60,-29,19,100],#[46,100,46,0,-20,72,-100,-80,30,-22,-38,-26],#[89,59,88,0,100,-94,-21,64,-99,-77,87,-96],#[34,-19,-15,0,36,29,-36,-67,-27,46,100,60]],ps:=[(.pivot 339 5,17,22),(.pivot 331 5,17,25),(.pivot 362 0,18,25),(.pivot 63 8,20,23),(.pivot 2692 5,22,17),(.pivot 3776 8,23,20),(.pivot 151 6,24,21),(.pivot 3732 0,25,18),(.pivot 3281 2,26,27),(.pivot 2858 2,27,26),(.pivot 810 2,27,26),(.tangent 83 132 32,21,0),(.tangent 808 6 33,26,0),(.tangent 3264 768 35,20,0),(.tangent 644 2080 35,17,0),(.tangent 548 266 33,26,0),(.tangent 556 258 33,26,0),(.tangent 298 65 32,25,0)],ts:=[1653875712,164384256,818698752,3157550601,420767247,339755538,811623954,1160001045,1157654037,2146985496,246965796,1450993191,974416914,3828380160,2131259922,959476263,961049133,1163948595,1787589177,3999823872,434141187,585136134,143161377,150239280,885553203,417626166,3244062777,1014529554,925662780,412124160,1386513465,790399509,4243622442,850954809,4092627519,640978962,1826131998,861179955,43290681,1609863228,3933769797,630756921,369661512,3580664841,494705676,1152949266,832871460,1193057331,3075775548,2216205375,1468308546,228105288,146770231298,4776001541,484375265288,318272962571,786432000014,333292240913,462911176724,80663543831,413321134106,16523722781,58147209248,321650689,966524932,254017543,47229960227,29984292902,46210744361,29671292972,165937162,45758545967,43011538994,33659289653]}))))
set_option maxHeartbeats 105000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_13

namespace B2Child30_Chunk_14
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 378, 3528, 63, 3880, 3724, 3776, 2920, 685]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 363 (.split 359 (.split 151 (.leaf {ix:=[0,3,6,9,13,14,16,17,23,25,26,28,29,31,32,34,35,36,37,38,40,41,42,43,44,45,46,47,48,49,50,51,53,54],sq:=[#[100,-67,-72,9,19,73,87,32,-81,-65,-50,94],#[48,-100,-36,6,6,67,60,15,4,-18,39,-6],#[48,-24,42,-10,100,-54,23,55,-17,-49,-78,-1]],ps:=[(.pivot 63 8,20,23),(.pivot 3880 6,21,28),(.pivot 3716 5,22,17),(.pivot 3724 4,22,26),(.pivot 3716 4,22,26),(.pivot 3720 4,22,27),(.pivot 3776 8,23,20),(.pivot 151 6,28,21),(.tangent 23 192 34,21,0),(.tangent 3712 320 38,20,0),(.tangent 209 6 30,21,0),(.paired 3840 46 #[50,50,50,50,50,50,50,50,75,69,2,33],0,0)],ts:=[1176526848,125858304,1022380035,9316102659,703888932,48783399,446722599,650403885,430210608,31489593,257983491,1446283776,1701874182,596150793,200575515,250120740,802982445,151816761,817926147,468750345,197431308,2263388175,742428690,160469013,320114712,957124638,555257889,165974067,1996001334,287872551,41719359,850959402,145529904,858825258,124297776,1270129221,2842208259,1848158256,4052528715,714126339,2297213958,530887725,2131276857,2378216529,682670592,92846643,1156889148,970504767,534821457,182499924,60604419,1533591573,780976158,1497415713,216317997,3368337456,602456115,1357430853,1158463566,1154531424,1825359390,5026137663,1545389655,786432000002,252115156997,121607553032,49763057675,726917185550,54032597009,655575220244,200194129943,148635649,147707658266,342097924,2359303,108686475293,38274859040,1438384163]}) (.leaf {ix:=[0,3,6,9,11,14,16,17,20,24,25,26,27,28,29,30,32,34,35,36,37,38,39,40,41,42,43,44,45,46,48,49,50,51,53,54],sq:=[#[70,-10,-31,5,35,61,27,-41,-72,-43,-9,100],#[41,40,37,68,10,41,-100,-76,-18,70,0,-32]],ps:=[(.pivot 149 1,3,28),(.pivot 63 8,20,23),(.pivot 63 7,20,28),(.pivot 31 7,20,28),(.pivot 23 7,20,28),(.pivot 3716 5,22,17),(.pivot 3716 4,22,26),(.pivot 3776 8,23,20),(.pivot 359 4,27,22),(.pivot 3944 1,28,3)],ts:=[49569792,881617920,626813955,3965222403,338190342,262695963,57434148,150243876,129002547,584351283,192705078,210014271,383032320,178560003,246979593,280009782,246979641,1115200572,4758600,2065211919,282370578,176202264,423141915,615817761,1163174436,694460973,43295283,1638179388,32285250,82616904,895002627,568633383,460892208,765242955,737717838,221819907,63747120,638628927,540326406,2325527124,352370694,1110492672,340575747,1323615780,823445049,317769288,191940180,416861187,48811014,215534604,785697813,1050725412,273730602,246205491,1038142518,18140238,688180311,23645283,888720486,1479332382,1311035946,2336543286,269799999,1253626446,194302548,751652044802,361923870725,40777285640,77025509387,120635523086,430891597841,360630190100,786432000023,332671746074,107018453021,267386881,893386756]})) (.split 151 (.split 303 (.split 183 (.leaf {ix:=[0,3,12,14,15,16,18,20,23,24,25,26,27,28,29,30,31,32,34,35,36,37,38,39,40,41,43,44,45,47,48,49,50,51,54,56],sq:=[],ps:=[(.pivot 1363 11,17,25),(.pivot 1362 11,17,25),(.pivot 3520 9,19,20),(.pivot 3400 9,19,30),(.pivot 63 8,20,23),(.pivot 3880 6,21,30),(.pivot 2700 5,22,17),(.pivot 2692 5,22,17),(.pivot 2888 10,24,30),(.pivot 676 11,25,17),(.pivot 151 6,30,21)],ts:=[71603721,18912786,81028635,54293019,181699611,51942942,143950881,147872301,162043437,71603763,18126390,70030908,33068616,48010827,237542412,33070095,66886677,38575128,214735899,55876641,280796196,211590189,62168127,11051550,11053086,81045537,2402379,29928960,29928990,70037040,298103844,99922983,239907882,132166701,17347632,283948083,11056200,11057664,64535043,14989869,180140607,221821524,88915974,246988812,38584344,61390875,301252644,24428586,277659693,62177340,49594437,11060766,146328669,95212056,283169307,77124126,180146721,546624036,427086381,211604016,111727155,329568831,20501061,22119972866,2212233221,49401298952,21955608587,22119972878,14009499665,15197011988,2750152727,25233457178,78643200029,30230446112]}) (.split 814 (.leaf {ix:=[3,6,9,16,24,25,26,27,28,29,31,33,34,35,36,37,38,41,43,44,45,46,47,49,50,51,52,53,54,55,57],sq:=[],ps:=[(.thin 3281,31,0),(.pivot 3520 9,19,20),(.pivot 63 7,20,30),(.pivot 3776 8,23,20),(.pivot 3776 4,23,29),(.pivot 363 2,26,27),(.pivot 151 6,28,21),(.pivot 151 5,28,30),(.pivot 303 4,29,23)],ts:=[23599104,346836480,25191936,38542860,12590607,75506703,294931986,9449496,46417944,33051672,22831128,27545118,44852775,40922121,48000018,65301525,89680929,22834212,65301543,42495030,112488960,114061839,45642258,7107114,3174957,99906099,35418678,6320697,165967872,45645366,9469497,10258992,26774076,60592155,5541936,202936380,38572098,44078613,178558503,3970611,51942987,7904307,61383168,44081688,151822887,7905840,30712374,30712389,6333003,48800337,9480192,51947532,147892242,255633459,70035510,228894789,98348544,22064658,29142579,40939080,135312384,153400323,36221958,57455628,162051111,76330038,61387839,108573777,50377812,78643200002,10308550661,12337545224,70963691531,21368930318,1343225873,52090896404,2404122647,14267449370]}) (.leaf {ix:=[3,7,14,18,19,20,22,24,26,30,31,34,35,36,37,38,39,41,43,44,45,46,47,49,50,51,52,54,55,56,57],sq:=[#[7,-1,86,0,-46,-28,58,53,-9,-100,-35,-37],#[28,-1,85,0,44,-44,76,95,-89,-100,-73,-50],#[15,-100,-58,0,50,41,77,10,-17,-6,27,62],#[44,-31,-44,0,61,-90,100,29,3,-55,86,-16],#[100,57,79,-1,-86,55,-1,-51,-8,-75,-45,7],#[46,-51,-90,4,-28,91,-9,-100,58,70,45,93],#[91,-100,-21,7,98,67,92,57,-91,-53,-25,23],#[100,23,92,0,-5,41,16,6,-57,-76,-59,-45],#[42,-100,-63,0,45,51,100,33,-33,-27,9,69],#[27,73,100,-26,-35,-15,-35,-16,-1,-52,-42,-57],#[8,-21,-4,-81,45,-12,100,72,-63,-82,-19,-6],#[71,-23,-20,-100,-87,97,52,-92,61,-21,25,37],#[48,-100,-62,0,-44,85,84,-29,36,8,37,60],#[62,-29,100,0,-7,29,57,28,-35,-88,-34,-54],#[67,50,50,0,-79,58,-79,-100,58,29,-9,-30],#[27,49,100,0,12,-38,-6,28,-40,-69,-34,-74],#[69,-36,-30,0,21,-22,100,16,-11,-64,41,20]],ps:=[(.pivot 63 7,20,30),(.pivot 3880 6,21,28),(.pivot 2692 5,22,17),(.pivot 3716 4,22,26),(.pivot 3776 8,23,20),(.pivot 676 11,25,17),(.pivot 363 2,26,27),(.pivot 151 6,28,21),(.pivot 151 5,28,30),(.pivot 303 4,29,23),(.pivot 302 9,29,31),(.pivot 3912 5,30,28),(.pivot 3281 9,31,29),(.tangent 3712 320 36,20,0),(.tangent 23 192 34,21,0)],ts:=[2324697600,8594926080,479735808,15613834752,14714949120,998003712,14864377344,5954889228,1023952929,30526957101,27425270823,567045162,13865610291,11342736438,12170064384,2676257283,9474961926,9695949327,1192260114,5987922474,12938408496,10515411507,10540577334,7173863424,332691486,16957865529,331121718,19629378084,21494794812,717262848,12093001761,3023081517,2907476022,25293262908,19697730,9314539050,18581067315,291019827,31244984883,1991287353,29605274181,28389451833,8554850376,15660264960,1524151350,2412876398594,551597113349,4499570688008,5045455159307,4354131099662,1639979679761,5849474138132,7864320000023,1061156290586,2619186610205,3498747101216,26588479523,1049349586982,1005060097,1320947810345,289865465900,1318060036,9437191,1936982026,150208525,397148176,43253779,4495245334,1349517337,1832386588,5304483871,2566127650,1248854053,690487336,6005981227,8320450606,476577841]}))) (.leaf {ix:=[0,3,6,13,20,24,25,27,29,30,32,34,35,36,39,40,41,42,43,44,45,47,48,50,51,52,53,54,55],sq:=[#[68,6,-2,-2,17,47,56,-28,-72,-59,-25,100],#[27,-10,-35,6,100,82,-88,-95,-23,95,70,5],#[27,-88,-100,13,-66,72,60,40,30,41,21,-8],#[67,-60,100,7,-35,45,-10,-61,56,-35,-16,-51],#[95,-27,-27,-30,-37,64,100,-12,-36,-34,-22,34],#[36,-35,-35,82,53,69,-47,-40,-35,100,-1,28],#[52,56,56,-61,100,-20,-16,-21,-72,-1,-58,-40]],ps:=[(.pivot 63 8,20,29),(.pivot 47 8,20,29),(.pivot 3880 6,21,28),(.pivot 2692 5,22,17),(.pivot 3716 4,22,26),(.pivot 676 11,25,17),(.pivot 363 2,26,27),(.pivot 299 2,26,29),(.pivot 151 6,28,21),(.pivot 3776 8,29,20)],ts:=[1008230409,485253135,1542998034,1063280658,2032954386,900492315,1195404327,170683437,80243760,386165814,1044410892,289436178,337408539,2235855396,76313130,2842194480,92041779,1868591670,2148562947,109344786,257980470,537163833,95976996,1096320021,2644804644,256410672,45648408,1119914529,570198588,74746431,402690048,602443779,39358491,254054436,203722800,1277202492,952406082,1223726595,1826133552,1458083385,1038915132,992517168,407413251,4934902290,92054043,92840478,4816937520,1970053686,1756930617,28353105,3741100035,2463934470,1065658386,550545441,2144643120,1167108150,3438323772,755017794,3969951825,403843842050,52414119941,323523969032,79240888331,580237393934,59034304529,786432000020,26995851287,645938282522,767589089309,76283905,508035076,267386887,1484783626,412876813,574095376,544997395]})) (.leaf {ix:=[0,3,6,13,19,20,24,25,27,28,29,30,32,34,35,36,38,40,41,42,43,44,45,46,48,49,50,51,52,53,54],sq:=[#[80,0,-72,0,53,85,13,-10,-100,-37,5,85],#[36,-13,-13,0,-100,-27,87,76,38,-96,-63,46],#[100,-21,66,0,-59,88,4,-56,17,6,-12,-74],#[25,27,90,0,-100,-84,11,-30,95,-33,-63,-39],#[100,-10,-23,0,-50,70,45,-24,5,-37,20,23],#[96,51,36,0,100,-46,-28,-65,-23,-2,38,-49]],ps:=[(.pivot 149 1,3,28),(.pivot 63 8,20,23),(.pivot 63 7,20,28),(.pivot 55 7,20,28),(.pivot 23 7,20,28),(.pivot 3724 5,22,17),(.pivot 3716 5,22,17),(.pivot 3716 4,22,26),(.pivot 3776 8,23,20),(.pivot 676 11,25,17),(.pivot 363 2,26,27),(.pivot 3944 1,28,3),(.tangent 23 192 35,28,0)],ts:=[1573671936,1810372611,375928323,1440760323,313019907,31484937,606366732,118772757,541870104,136071198,114060318,235170849,272127015,81025578,122709546,379089429,173830710,263485461,301234209,602437677,144734262,1056210447,974421522,2109242901,1514700312,1546157601,1123843638,1605926460,1436058651,501777444,158106681,180126780,1301578815,213944874,1232375850,699174960,888706563,1892980290,2522913795,239115294,151822869,151822878,860398134,134521410,494707272,844670979,530884662,37005372,281585727,303607344,214740552,321695319,522236934,1079030808,2321593374,2066002986,1528083516,1151382594,234066542594,301484212229,245282635784,4874305547,366331035662,67472719889,93024682004,673645068311,786432000026,40083652637,616828502048,53171453987,61341697,161218564,69992455,224919562,482082829,1572880,75520278566]}))) (.leaf {ix:=[3,6,13,17,19,20,24,25,27,28,29,31,35,38,39,40,41,42,43,44,45,46,47,49,50,51,52],sq:=[#[28,39,100,0,61,-31,30,-37,-57,-51,-92,28],#[83,-11,-11,0,55,0,68,8,-100,-55,-55,98],#[52,60,-8,0,-27,61,-100,-89,-28,5,88,77],#[92,-49,-83,0,-99,-66,26,35,-1,100,33,16]],ps:=[(.thin 363,26,0),(.pivot 362 0,18,26),(.pivot 3520 9,19,20),(.pivot 63 8,20,23),(.pivot 3776 8,23,20),(.pivot 685 11,25,17),(.pivot 677 11,25,17),(.pivot 3732 0,26,18),(.tangent 209 6 34,21,0),(.tangent 23 192 32,21,0),(.tangent 83 132 33,21,0)],ts:=[1086077952,1776568320,742416384,34627596,302787090,835987989,2769825813,4097329173,1053057045,1206411288,32268315,68444190,764436516,519071280,598502409,1778936853,2028235800,1071934494,542665761,2375052324,563113005,548957232,1775792640,1660973583,346845714,3294392853,1198551576,95973918,2236641828,1854435894,833648640,632322105,768376374,2296416792,773098020,891062844,1425838104,3594817566,1811976228,33853494,832868412,123508224,13407747,266638854,114071058,3277886997,843879960,224171550,2340460068,235181610,697603644,111713301,3384056868,369663015,2341248057,1793891391,640982082,2791873611,801414222,285780738050,653787660293,66406318088,136157331467,786432000014,206277967889,75168743444,272919429143,162791425,39250821146,9171370013,152567812,418381831,31457290,10531110944]}))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_14

namespace B2Child30_Chunk_15
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 378, 3528, 63, 3880, 3724, 3776, 2920, 3410]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 355 (.split 814 (.leaf {ix:=[3,4,6,9,10,14,16,21,24,25,26,27,28,29,33,34,35,38,40,41,42,43,44,45,46,47,48,49,50,51,52,53],sq:=[#[15,-5,-56,6,-79,55,100,45,-35,-74,-13,21],#[41,-76,-87,53,100,-35,12,-2,-42,27,-91,94],#[34,50,85,-34,59,67,8,-75,-23,-84,-100,-1],#[62,-35,-59,-100,-6,33,-7,-17,54,30,-19,-38]],ps:=[(.thin 3281,27,0),(.pivot 63 8,20,23),(.pivot 3716 0,22,18),(.pivot 3724 4,22,26),(.pivot 3776 8,23,20),(.tangent 23 192 34,21,0),(.tangent 209 6 36,21,0),(.paired 47 2816 #[9,50,33,70,50,100,50,50,50,50,50,50],0,0)],ts:=[218641920,2609401344,1578395136,1147433478,557597205,181682715,809263131,1069564446,911503905,431777316,1055420967,270558765,53506608,1508402739,573338163,249329712,221019657,379878924,63733263,117997074,417627672,1532001831,367296048,490765878,2581890048,224953347,297305145,1566606399,1065650688,60590622,43289133,427854387,315394626,876908607,75535884,758160432,1715248194,769171974,659857959,1101046320,336634419,1407754821,810068001,2579540007,394831920,217884735,48016896,48803370,283160109,297315888,597732915,173059647,101494347,194293329,642561024,243053613,137671755,288666711,1049147910,324844059,681884208,1589426739,316979781,1347992136,73972299,278444631,623520251906,622764490757,43835719688,194100854795,786432000014,402653185,20447236,456130567,176160778,92953116689,3315597332,1564999703]}) (.split 363 (.leaf {ix:=[2,3,11,19,21,25,26,27,28,29,33,34,35,36,38,41,42,43,44,45,46,47,48,49,50,51,52,53,54],sq:=[#[60,44,79,0,-10,59,-53,-100,30,-8,-54,-39],#[25,29,100,0,79,-28,13,33,-71,-55,-77,-53],#[22,-16,-76,0,-15,-35,90,100,-94,-48,27,72],#[6,-3,-84,0,-72,-20,37,45,-35,9,46,100],#[26,-24,78,0,-41,26,-23,59,-100,12,-68,16],#[30,-10,-100,0,-37,6,27,-17,29,-1,64,58],#[71,62,100,0,51,51,-21,-39,-67,-78,-71,-39],#[12,-38,100,0,25,-18,-30,27,-13,18,-54,-76],#[92,35,14,0,19,51,-36,-100,47,-41,35,-55],#[100,9,88,0,9,61,-45,-57,-8,-27,-39,-91]],ps:=[(.pivot 63 9,20,19),(.pivot 63 8,20,23),(.pivot 3716 5,22,17),(.pivot 2692 5,22,17),(.pivot 3716 4,22,28),(.pivot 3776 8,23,20),(.pivot 363 4,28,22),(.tangent 23 192 33,21,0),(.tangent 3712 20 36,28,0),(.tangent 808 6 33,27,0),(.tangent 800 14 32,27,0),(.tangent 209 6 34,21,0)],ts:=[996406221312,464690090499,731774197251,655212688899,141463406595,149361544707,447205355535,1647877834767,1127439161880,685717608987,909376510500,1159253482026,908654567469,3133201737231,817367115285,392636425764,2556879989763,2028628896783,793205566485,1122023795757,3041287498803,37332742659,41440277004,807252816402,911200252470,2147776563,263453179443,718359266340,331717837878,379862419989,1626795182628,1176073703433,622094487567,2846429319195,8679886890,83478222336,339967514118,929913411084,1258591655448,173789713950,1463048246820,3163452642858,1563346638387,1973377340982,434150611983,550662872139,516566327859,1600436348931,910658414625,56168589357,95233026108,177545717823,82384300113,28159722651650,605002881564677,13528357404680,253943402201099,786432000000014,513072086384657,12871586807828,103030387900439,92284978200602,351605096477,24388925128736,349990551553,148443758596,268885032967,155754430474,105390538765,828401516560,7788520538147,753757323283,449756528662,13990625305,328079769628]}) (.leaf {ix:=[10,11,17,19,20,21,23,25,26,27,28,29,30,33,35,36,37,38,41,42,43,44,45,46,47,49,50,51,52,53,54],sq:=[#[80,30,5,11,52,-12,37,-49,-93,-3,-75,100],#[13,16,100,-10,56,19,-56,-59,10,6,-27,-65],#[17,-6,-32,-4,-39,57,-53,-38,15,-7,100,51],#[66,26,100,77,-6,47,-72,-38,-33,-19,-24,-55],#[63,26,-18,-11,8,7,41,-15,-96,-32,9,100],#[18,-18,-44,-21,-15,61,-81,-100,59,56,97,66]],ps:=[(.thin 814,27,0),(.pivot 362 0,18,28),(.pivot 63 8,20,23),(.pivot 2692 5,22,17),(.pivot 3776 8,23,20),(.pivot 3732 0,28,18),(.tangent 209 6 35,21,0),(.tangent 23 192 32,21,0)],ts:=[716467200,3109579785,15926048277,1344814101,16909095957,9600789525,16921685022,409758759,11257015338,6753905715,10338464310,920156166,8804923410,1358985237,2155640859,9111631905,2321578029,2221702668,24171806229,15658679835,1836351018,8472264246,19320307260,6908838915,190350360,7825032255,7547423292,4919170587,19586127402,1170249282,9391610907,42405239841,1078238250,6418897986,2353832463,6721675806,5047362087,3735593523,3161498172,8020075071,1060938315,2341249614,8491149312,7118825481,4922320914,4246775829,1222158363,4457539614,12213332001,1253615652,7183312944,24054638655,4288456770,675588180,4007702037,4708412988,334278219,10777310229,12244005930,18971931699,38132560959,19821278274,3480794184,4142969943,43317460994,2853644795909,4857910001672,1909736079371,5906878169102,7864320000017,817102849,18334089220,203027644436,579167846423,1524891655,6196297738,1645215757,2631401488]}))) (.leaf {ix:=[2,3,4,10,11,17,20,23,25,26,27,28,29,30,33,34,35,41,42,43,44,45,46,47,49,50,51,52],sq:=[#[4,-21,34,0,68,20,-100,-47,6,52,88,-13],#[6,40,-33,0,-46,77,15,-100,48,9,-66,43],#[48,10,-32,0,-41,-30,100,38,-57,-18,-81,21],#[40,-2,87,0,33,17,-15,0,-14,-27,-63,-100],#[7,0,-46,0,-92,-4,72,35,35,-3,-100,-60],#[50,-20,-39,0,-28,-58,52,100,-100,-33,61,45],#[95,38,100,0,11,35,-27,1,-74,-69,-49,-73],#[19,29,55,0,32,52,-96,-100,38,31,-1,-18],#[32,15,27,0,-17,15,37,-31,9,-10,-100,-24],#[26,-38,-47,0,-58,-42,73,100,-30,-36,-7,-10],#[32,79,17,0,-42,48,40,-59,-23,-37,-100,16],#[17,3,100,2,79,32,-79,-62,4,3,2,-47],#[9,-24,-16,0,60,-22,-47,29,-43,20,100,45]],ps:=[(.thin 685,25,0),(.pivot 362 0,18,26),(.pivot 63 8,20,23),(.pivot 3776 8,23,20),(.pivot 2692 5,26,17),(.pivot 3732 0,26,18),(.tangent 209 14 35,21,0),(.tangent 209 6 35,21,0),(.tangent 149 66 34,21,0),(.tangent 209 6 34,21,0),(.tangent 23 192 32,21,0)],ts:=[114009073152,35788177923,246214576131,11283750915,23022027270,55184745993,191724272664,10465067544,275480862744,2193384984,33252730395,38337799713,6697281060,5117339178,94340408880,24870939651,5710310451,22842733071,82853786130,90271412757,213085352472,75790053918,8256778785,21297394224,196376819715,26479982598,192587003928,58656847902,1956673575,38248937520,41269622835,77800175670,190736529465,126967905795,72019115532,113063001660,66760246329,242478256176,30875358723,82631235096,250754668062,358631118372,67479049791,80654933004,139351858209,17756101689,10592492604,52917476427,14821925400,15640601133,2725028421,6244141105154,27255961288709,52695276453896,61283425320971,12511450497038,78643200000017,7434928129,2339890790420,92362506263,14383054852,56623111,187807825930,199779680282,18964021261,37615829008,132566482963,19765395478,709499289629,5387059225,57926221852,28149547039,7319322658,4253953032224,20242759717]}))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_15

namespace B2Child30_Chunk_16
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 378, 3528, 4032]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[0,3,6,7,8,9,10,11,16,17,21,22,23,24,25,26,27,28,29,31,32,34,35,36,37,38,40,41,43,44,45,46],sq:=[#[71,-21,-34,0,100,-81,-21,-17,53,4,-42,48],#[50,6,65,0,10,28,-100,-68,46,17,-31,-42],#[5,48,-37,0,61,-94,-100,-56,95,71,7,21],#[58,26,-28,0,-44,68,36,25,-100,-46,-49,25],#[100,7,39,0,91,-51,-26,-43,-3,-13,-72,8],#[79,-10,-1,0,-72,32,15,-38,100,-13,13,32],#[66,-18,-23,0,-47,25,100,14,7,-31,-10,51],#[51,-31,32,0,100,-53,-2,3,8,-13,-82,34],#[97,60,100,0,-39,87,-45,-41,-81,-53,-57,-71]],ps:=[(.thin 2724,17,0),(.pivot 31 5,0,20),(.pivot 47 4,1,20),(.pivot 4032 4,20,1),(.paired 47 2816 #[34,50,50,50,50,100,50,50,50,50,50,50],0,0),(.paired 1232 2848 #[50,50,50,50,0,50,22,35,50,50,50,50],0,0),(.defect #[3,3,3,1,0,1,0,2,1,4,2,4],0,0)],ts:=[33558658560,93129311232,38831671299,3240125955,48272014851,140740692483,8905592835,15970890246,35724484617,166745100,29985103884,54701879823,1933091349,9957037083,2050263582,7014228510,222819024423,20149208103,24432910887,114444762666,202046211114,26051387946,10835495469,16220980272,21475926576,5469669939,25826460726,10760784441,7217912889,9769886268,5252619330,231174087243,51972188160,5689092114,7995697194,23115638832,72315611202,81179486277,26294397006,92634656259,26320350729,16997985804,99225742872,41674649121,37297368612,29724028455,162912579114,98987454027,113327255121,104309239380,33614509059,31247348802,35601822804,81557764671,351606716994,64534657605,146580748875,64592853588,865056325634,78643200000005,40631062757384,50123196334091,5816451073,74784178180,44001656839,26334461962,34311241741,6025642000,10920394771,22613065750,31104172057,628513308686,39004667921,107831623700]})
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_16

namespace B2Child30_Chunk_17
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 3717, 815]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 127 (.split 151 (.leaf {ix:=[0,2,3,6,9,10,15,17,18,19,22,24,25,26,27,28,29,30,32,33,34,35,36,37,38,40,41,42,43,44,45,46,47],sq:=[],ps:=[(.thin 4032,20,0),(.thin 3944,21,0),(.pivot 1232 11,10,19),(.pivot 3264 4,12,19),(.pivot 3712 8,18,20),(.pivot 127 7,20,15),(.pivot 127 8,20,18)],ts:=[22829571,23632902,90462729,7901193,75531279,5540367,14980626,25198101,70030869,167542296,160464411,59805723,99909150,24417822,13400097,6329889,90462762,240678954,230456874,110920746,406622250,84186666,3184176,15760950,106200633,196646457,130580028,143953980,110138940,36211263,142378050,53514312,70030920,88120398,25207365,20490279,33073197,37005363,41723958,60598329,230467644,147105870,23636049,98348592,19705407,2403906,120370179,13415433,8696865,89699364,392475690,83407920,162051144,54309978,2406924,28359186,14203422,438090282,44874285,129808944,31504947,63748668,11057730,33077832,37011456,5554191,184074300,100712523,160481358,83411025,77794639874,78643200005,50902597640,39321600011,10763108366,7817134097,29436149780]}) (.leaf {ix:=[0,3,6,10,13,16,17,19,23,24,25,27,28,29,32,34,35,36,38,40,41,43,44,45,46,47],sq:=[],ps:=[(.pivot 149 1,3,21),(.pivot 1232 11,10,19),(.pivot 3717 5,18,17),(.pivot 3716 8,18,20),(.pivot 127 8,20,18),(.pivot 3944 1,21,3),(.pivot 3936 7,21,20),(.defect #[0,3,0,0,0,1,0,2,1,4,2,4],0,0)],ts:=[2312913408,2312914944,13107485184,16191080451,770727939,14648894979,1542216198,7710206982,13878194694,3855118860,20046180879,13107486738,23901252117,7710194709,10793796117,29298548757,13107491349,3084409368,5397301275,17733278235,14648885793,20046174753,770727969,30069255201,6168012324,3084410919,7710205479,1542220839,3084415530,16191086637,11565296685,10023100464,3855120432,15420386358,6168015414,6168018435,24672763401,33924349485,1542226965,13878199335,33153649158,9252407841,7710214695,770740236,4625829909,26985664539,49344712737,14648905767,20046188592,9252409398,5397319746,14648907270,7710217782,5397321279,1850428096514,6630701531141,1696226082824,154202013707,7864320000014,4163463806993,4317665820692,30840717335]})) (.split 63 (.split 151 (.leaf {ix:=[0,3,5,6,7,8,9,10,12,14,15,16,17,19,20,22,23,24,25,26,27,28,29,30,32,34,35,36,37,38,39,40,41,43,44,45,46,47,48],sq:=[#[7,30,26,7,-78,53,55,-30,-31,-100,-28,72],#[37,-100,10,37,92,86,-4,3,-46,-27,-79,-16]],ps:=[(.thin 2724,17,0),(.pivot 1232 11,10,19),(.pivot 3264 4,12,19),(.pivot 1371 5,17,18),(.pivot 815 11,19,10),(.pivot 63 6,21,20),(.tangent 1232 15 34,11,0),(.tangent 3264 768 36,21,0),(.paired 1232 2848 #[50,50,50,50,0,50,33,37,50,50,78,50],0,0)],ts:=[216307200,588298761,126646287,135310869,236755992,777034779,507296283,824220702,230463009,1084529700,135306279,386972202,618961965,331135533,183278640,512798256,771528243,1946460723,520662579,228105270,857244729,269795388,375956031,556055106,660642885,802987080,329562699,185647179,2471797326,346859598,545042004,935903319,1182055002,9486429,727500291,87344646,534824475,629196321,252495411,224183865,220251717,335857236,44877402,225756768,862768194,300469329,567856215,190370304,404279826,2413149,395629152,1327551081,850974777,390912096,800643177,379117110,491576889,874569279,2644041309,1710546528,3435191913,875355759,374400000,983098371,217900044,1119937551,1039721568,14357102594,492756271109,786432000008,33095417867,174245806094,475406794769,601620481,7864324,49332092948,61521788951,3033268250]}) (.leaf {ix:=[0,3,6,9,10,16,19,24,26,27,28,29,30,32,34,35,36,38,39,40,41,42,43,44,45,46,47,48],sq:=[#[100,5,-75,-93,39,-1,78,-21,3,-39,-37,-13],#[0,96,100,0,-83,93,-73,22,-76,-50,-78,-44],#[2,-21,1,2,-100,-55,-45,82,10,66,-4,59],#[1,-10,66,1,18,100,-48,5,-70,-27,-2,-29],#[48,2,47,48,-100,0,-88,20,31,77,11,48]],ps:=[(.thin 4032,21,0),(.pivot 149 1,3,22),(.pivot 1232 11,10,19),(.pivot 3264 4,12,19),(.pivot 3716 5,18,17),(.pivot 63 6,21,20),(.pivot 63 7,21,22),(.pivot 31 7,21,22),(.pivot 3944 1,22,3),(.pivot 3936 7,22,21),(.pivot 3904 7,22,21),(.paired 47 2816 #[10,50,26,50,50,100,50,50,50,50,50,50],0,0),(.paired 322 2600 #[50,50,50,50,50,50,31,50,100,50,50,50],0,0),(.paired 322 2592 #[50,50,50,50,50,50,31,50,100,50,50,50],0,0),(.defect #[3,1,3,1,3,4,3,0,4,2,0,2],0,0)],ts:=[109120599552,118472070144,4734345216,11500795395,291318815235,48059670531,76113277443,12508213257,6728733711,171326599695,15559567890,105903304722,65991889941,44118077973,1583104536,81116550168,52974869016,24173371416,40771795995,89231741979,1267743774,27010824225,19233790500,115349936679,22023264810,121030338090,170566901805,3259004973,59029615155,46961817651,38701920822,90287930883,140266472448,247935304707,27033633843,158550231597,91123126278,128812093458,163336458261,14074810401,178529538093,12642717747,116233115136,69260318211,43485795864,922523166,112402404906,125037221427,31834807344,157475183673,43567586376,50108342796,315850007073,43179090477,57809399709698,12784203988997,78643200000008,148822032395,1920577044494,68939288936465,18230199189524,1627843461143,3588810866714,14387797819421,5901365280800,2274361345,255843631139,77632634884,15959064583,14459338790,25106841641,85888598026,2357723149,185242484780]})) (.split 210 (.leaf {ix:=[0,3,6,8,9,12,13,15,16,17,18,19,20,22,23,24,25,26,27,28,29,30,34,35,36,37,38,40,41,42,43,44,45,47,48],sq:=[#[100,26,39,-36,32,27,-59,-52,-9,-18,-75,-17],#[13,4,-57,-46,50,42,62,-52,100,-77,10,-75],#[37,40,30,6,-100,68,45,8,25,-29,8,-15],#[9,-45,65,9,49,94,-47,1,-43,-37,-100,-52],#[10,-34,-17,-65,100,-48,-35,-15,-16,7,-27,1],#[100,20,46,26,25,81,-20,-72,28,-40,-92,-48]],ps:=[(.pivot 31 5,0,21),(.pivot 1232 11,10,19),(.pivot 815 11,19,10),(.pivot 303 4,19,21),(.pivot 47 4,19,21),(.pivot 4032 5,21,0),(.pivot 3264 4,21,19),(.paired 31 1216 #[75,50,54,46,100,50,50,50,50,50,50,50],0,0),(.defect #[3,3,3,3,0,1,2,2,1,4,2,4],0,0),(.paired 31 1216 #[78,50,51,50,100,50,50,50,50,50,50,50],0,0),(.paired 1232 2848 #[50,50,50,50,0,50,27,49,50,50,50,50],0,0)],ts:=[579179655168,19406029824,1871751168,351770260995,66067395075,261273974787,213904819203,295885644291,203711864838,707720421894,581323499526,1528277265417,1378193008140,191081776140,219567917583,280178231826,749839354389,1628708570136,1279577596440,104099252766,484367436321,459975461415,1949821329453,162444633645,240041097261,642359264301,2749751659056,135003672627,6164875836,37367359548,489977055807,137873363010,449541871173,72668716107,301899491406,173043394641,495006299136,585607984152,38388151332,11306578986,96956101686,25445839932,161376678993,11864945751,226248668250,7993342545,25505611776,311190405126,1112344412205,52725596208,153218236497,402354390597,277072627278,249090590298,51704810538,67851832365,105090174036,205305203802,199451003997,433770161504258,786432000000005,254948135927816,126929364320267,176588830801934,312403748192273,2688465764372,48478814209,38038142980,509482893335,264551006215,23812374538,1230403534874,1678772011021,259016884240,1061019451421,1772415615008]}) (.leaf {ix:=[0,2,3,6,8,9,10,13,16,24,25,26,27,28,29,34,35,36,38,40,41,42,43,44,45,47,48],sq:=[#[30,43,-11,30,-100,98,36,-1,83,-85,49,-44],#[6,-92,14,-1,100,-15,-33,-4,-16,-1,-9,20],#[9,0,27,3,33,85,-19,-34,100,-88,-11,-92],#[4,76,-23,0,-100,27,71,-5,63,-48,20,-14]],ps:=[(.pivot 31 5,0,21),(.pivot 1232 11,10,19),(.pivot 815 11,19,10),(.pivot 815 4,19,21),(.pivot 303 4,19,21),(.pivot 4032 5,21,0),(.pivot 4032 4,21,19),(.defect #[2,0,2,0,2,3,2,4,3,1,4,1],0,0),(.defect #[0,0,2,0,2,3,2,4,3,1,4,1],0,0),(.paired 47 2816 #[15,50,27,50,50,100,50,50,50,50,50,50],0,0),(.tangent 31 192 40,22,0),(.paired 1232 2848 #[50,50,50,50,0,50,23,50,50,50,52,50],0,0)],ts:=[36438561792,175835994624,223051800576,78168224256,111163748358,9593702406,50326950918,6042968070,45142798854,142192427529,172031242761,21150316044,29969367567,79466609682,85932664341,24339313173,37514393112,101132032536,10719082011,8252842011,21844749339,77169444894,416764157982,3562566174,100099447329,175312232481,79923537441,31193854497,14678780967,59766497325,131703008301,57684029997,29465278512,160403847222,2356182570,42386359296,92151776289,19505120298,111420933165,78748615728,99897345081,35801565750,149798031387,731418654,439652388,7865929770,9136803888,33292062777,43588032003,42961245738,34768197165,410976818736,70791501366,3712785426,255066676266,46965759024,166555327542,57220230021122,78643200000005,22066504925192,1486209417227,27471271428110,17305285951505,222042783764,9917693953,745645277207,216218468378,354082357277,118133882884,12264407047,4624220170,4012300566560,256317849635]}))))
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_17

namespace B2Child30_Chunk_18
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 3717, 3280, 303, 150, 215]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[0,2,3,6,8,9,13,14,15,16,17,19,22,24,25,26,28,29,30,33,34,35,36,37,38,40,41,43,44,45,46,48],sq:=[#[94,-23,-94,100,-52,70,-21,38,-58,-4,-27,3],#[74,100,37,-27,-77,-31,-68,-15,17,11,2,19],#[28,100,35,33,-91,-19,-93,-16,16,8,23,9],#[75,20,-73,100,-40,8,-35,63,-16,14,-72,20],#[88,100,59,-52,-84,-20,-86,-45,11,9,36,12],#[100,84,-29,58,-86,-6,-78,22,-12,16,-41,23],#[83,100,6,45,-95,-15,-90,0,1,11,-14,26],#[10,4,55,69,15,100,15,-56,-4,-43,-95,-43],#[100,68,1,-7,-71,3,-71,-8,-10,3,0,11]],ps:=[(.thin 2724,17,0),(.thin 3880,22,0),(.pivot 3716 5,18,17),(.pivot 2692 5,18,17),(.pivot 3280 9,19,20),(.pivot 303 9,20,19),(.tangent 3840 40 30,22,0),(.defect #[2,2,2,2,4,0,4,1,0,3,1,3],0,0),(.paired 47 2816 #[29,50,50,62,50,100,50,50,50,50,50,50],0,0)],ts:=[53158121472,23650401795,23469523971,329551881,194262899724,155747355,1171806750,103031275038,2973537825,31049154084,21213245991,45573755946,35567196714,27245182506,1336968237,22632766509,13391402544,125348646963,173460979260,2651882556,26165415996,297623655996,22440084543,15896186943,81256551999,741643842,8433735240,220421987400,23992508946,38877307413,58210951704,155233067550,48628277799,3511460397,48009355830,192637346364,902079045,8797856331,110744610828,55764363309,278446516284,5885700171,38494318083,222754549254,1213509150,30809304621,875343411,757378617,25257094716,3164646975,37114917900,13403206701,1781316105,1428208143,132795382302,122322467370,174959934012,59779889739,12972243534,32121076314,10511599534082,68327130267653,10550644310024,2247699726347,4278928539662,78643200000017,243793921,4039901188,1709157384212,95153553431,22797090823,71651819546,1425014794,20721696781,6597378064,14685044755,19572719638,53311438873]})
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_18

namespace B2Child30_Chunk_19
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 3717, 3280, 303, 150, 3880, 95, 814]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 63 (.leaf {ix:=[0,8,9,10,18,19,24,25,26,27,28,29,31,33,34,35,36,37,38,40,41,42,43,44,46,47,49,50,51],sq:=[#[19,34,6,96,-58,-68,-34,24,5,100,-49,-49],#[74,-11,98,70,-31,100,-61,-73,30,-35,13,-6],#[64,-8,54,-26,-12,-68,-25,44,-55,-3,100,10],#[51,58,-6,11,-37,-31,6,-50,-57,-31,-51,100],#[20,57,66,100,-54,-15,-51,2,-7,60,-18,-66],#[100,-35,36,-31,-8,37,-22,-22,27,-3,12,-6],#[45,100,2,-51,-97,-1,21,-31,-35,-48,-2,59],#[17,-47,18,49,38,100,16,-44,-9,-96,-28,58],#[67,-38,-32,-78,-15,50,-15,-57,100,46,-19,-6],#[89,34,99,100,-30,-2,-70,-34,-7,44,-62,-54],#[75,-1,20,-1,-17,16,11,-36,-51,-84,-1,100],#[49,-60,96,3,80,100,-91,-84,51,19,64,-35]],ps:=[(.pivot 3280 9,19,20),(.pivot 3280 0,19,24),(.pivot 303 9,20,19),(.pivot 3880 7,22,23),(.pivot 3872 7,22,23),(.pivot 95 7,23,22),(.pivot 87 7,23,22),(.pivot 814 0,24,19),(.tangent 149 66 38,22,0),(.tangent 3264 768 37,25,0),(.tangent 209 6 36,22,0),(.paired 31 1216 #[97,52,81,37,100,50,50,50,50,50,50,50],0,0)],ts:=[4184618499,7740860937,8470686729,1537486863,5954886159,6725591058,192689688,968127000,22131005982,296514078,8023210017,5582117415,1797806634,10604272173,33044324397,563113005,2072277549,10370709549,18005388339,31505283126,22652419605,20660388864,239895558,6473942025,916227099,1878819870,14110196781,1900839984,3391915059,6613140537,13455098943,2518190610,10715957793,3360459318,206082066,587501592,615028236,1212716580,5766944304,256415292,718050885,3238566927,2541001794,8845040715,15430623762,9707758107,8915821089,53372035629,197435967,2980618827,7430252601,2258675772,12286470213,6312732753,2745786433538,5459834044421,2389740355592,1524219248651,733316382734,7864320000017,1077533736980,3607262920727,2230321153,1250426884,478937095,1832386570,5409865741,979894288,183606706202,404193804317,4135845907,697565206,4065067033,3001810972,43002888224,2909011999,794296354,4096524323]}) (.leaf {ix:=[2,3,6,8,13,16,17,18,24,25,26,27,28,29,31,34,35,36,37,38,40,41,43,44,45,47,48,49,50,51],sq:=[],ps:=[(.pivot 3280 0,19,24),(.pivot 303 9,20,19),(.pivot 303 4,20,25),(.pivot 47 4,20,25),(.pivot 3872 7,22,23),(.pivot 95 7,23,22),(.pivot 95 5,23,25),(.pivot 31 5,23,25),(.pivot 4032 4,25,20),(.pivot 3776 4,25,20),(.defect #[0,2,0,2,0,4,0,3,4,1,3,1],0,0)],ts:=[16712480256,514344960,2408873472,22972478979,2251574787,3150472707,593769990,4007680527,3516948498,1495818261,3192926232,3660870168,13055588376,8177333787,4186195995,1874869278,2207533086,1715231265,21106285101,40668782637,10473733677,19765420080,1211919408,3411572784,11827183152,6563592249,36341841465,1369208892,1009026060,1606714386,4799628318,2249229351,2413593645,3994321968,3129246771,8821441596,1377862722,4864903680,1627949607,1553238573,758155833,3150483528,291804681,1627166250,2215417404,330339909,3129252897,1751424066,3885015552,4301038155,3150489633,3150489645,7512827952,3150489657,6279702594,1523361867,7939862016,9463180803,20192472606,19614445095,13726428717,17877216816,23011831353,3150491208,630088531970,7628566560773,419565404168,461355614219,672757973006,7864320000017,968127676436,638590648343,1128295563290,131881500701,86711205920]}))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_19

namespace B2Child30_Chunk_20
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 3717, 3280, 303, 150, 3880, 95, 3281, 558, 1695]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[0,3,10,12,15,18,21,22,25,26,27,28,29,30,31,33,34,35,36,37,40,41,42,43,45,46,47,49,50,51,52],sq:=[],ps:=[(.pivot 347 5,17,18),(.pivot 303 9,20,24),(.pivot 3880 6,22,26),(.pivot 3872 6,22,26),(.pivot 2848 6,22,26),(.pivot 3281 8,24,25),(.pivot 558 8,25,24)],ts:=[98333184,11808771,6309891,77869062,75523593,401892879,187203087,70024722,78669333,135292440,75525144,76313112,130579995,37765665,62940705,2391585,76313127,124288554,234382893,10255920,106982451,103838259,110919219,190344246,25195062,124288566,91256889,55870497,169903152,126650895,12618267,37784097,36211248,65310780,73961535,203724312,76322343,71603763,267425334,228893208,25207332,191144487,25207338,21275196,39364614,330344481,148680255,140817420,43299861,184857624,174634014,118010913,18920484,6337575,270578730,88126518,397980729,25998414,40660107266,48552738821,11166547976,13523484683,31275614222,68728651793,78643200020]})
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_20

namespace B2Child30_Chunk_21
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 3717, 3280, 303, 150, 3880, 95, 3281, 558, 2400, 1725]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[0,3,6,10,12,13,16,18,21,23,24,25,26,27,28,30,32,35,36,38,40,41,42,43,44,46,47,49,50,51,53],sq:=[#[7,49,12,7,-79,-62,-27,21,-21,100,-24,-18],#[100,-20,-39,100,-58,23,8,41,-42,-51,-84,84],#[7,-26,-71,6,100,18,50,0,7,-31,-4,-5],#[12,11,13,21,-7,19,6,-68,67,-28,100,-22],#[35,30,47,100,26,1,-3,-79,3,-12,-93,-5],#[20,69,16,-100,49,14,-33,-30,9,20,-27,-84]],ps:=[(.pivot 3392 1,13,27),(.pivot 347 5,17,18),(.pivot 346 5,17,18),(.pivot 302 9,20,24),(.pivot 3880 7,22,23),(.pivot 3872 7,22,23),(.pivot 95 7,23,22),(.pivot 3280 9,24,20),(.pivot 3281 8,24,25),(.pivot 558 8,25,24),(.pivot 2400 1,26,27),(.tangent 322 2080 36,27,0),(.tangent 2848 1216 39,23,0),(.paired 808 3264 #[50,50,50,0,50,19,50,50,58,63,50,50],0,0)],ts:=[308312064,1237870083,1425031689,2454472713,96757257,959476233,29916687,3742652958,679507998,254836254,360992289,239887905,1283487777,1787587623,4308887085,847799856,3170921523,2284615731,1232371251,1728609849,600078396,76316220,579635715,122718765,2743110198,697602057,1660981281,1703448630,583570944,2195756577,3452474931,22844982,66098748,968922696,117218307,498637845,46439475,2007800886,871408188,3044319813,110928459,3257442894,3839404041,404269101,183283275,1358212686,3586176006,1084535820,1008251922,998814744,343716891,2550445086,14201898,1116779568,1663349811,2321593410,909161544,529314894,62291705858,20728774661,786432000008,174616215563,190709760014,275177275409,637918248980,151902486551,503187505178,85272821789,342043656224,66060289,20447236,107388076067,898105351,87293962,891027469,51904528,136258781222,2350645289]})
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_21

namespace B2Child30_Chunk_22
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 3717, 3280, 303, 150, 3880, 95, 3281, 558, 2400, 2370, 1687]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[0,3,4,9,10,12,14,15,18,19,20,21,22,25,26,27,28,29,30,31,32,33,34,35,36,37,38,40,41,42,43,44,46,49,50,51,53,54],sq:=[],ps:=[(.pivot 347 5,17,18),(.pivot 303 9,20,24),(.pivot 302 9,20,24),(.pivot 3872 7,22,23),(.pivot 3880 6,22,28),(.pivot 3281 9,24,20),(.pivot 3281 8,24,25),(.pivot 558 8,25,24)],ts:=[32279046,284708364,18906636,65307660,184848396,11837967,36217362,62169621,12618264,153397272,53518875,19702302,7120929,10265124,41716263,41723946,203721264,34644528,84191280,68461110,24414777,827964,176196159,13412415,50368581,87337029,49582152,88908363,95987790,184856112,117222975,55094850,47232024,28357686,11056185,29144133,21281286,47233599,13417053,19709964,168345639,100712490,16564275,210026568,11847207,84199011,335858736,40946742,73190472,269013588,76339200,218683395,70047783,4773942,5560392,47241312,48027756,88137225,51174927,87350805,18144792,110157351,63757866,187227693,84991542,103079481,47242818,114089544,77913675,33564131330,38197788677,4721737736,23356243979,39051067406,8196980753,41761898516,78643200023]})
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_22

namespace B2Child30_Chunk_23
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 3717, 3280, 303, 150, 3880, 95, 3281, 558, 2400, 2370, 2408, 1387]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 1692 (.split 63 (.split 211 (.split 574 (.split 151 (.leaf {ix:=[3,10,19,24,25,28,30,32,33,35,36,38,40,41,43,44,46,49,50,53,55,56,57,58,59,60],sq:=[#[100,37,-70,-41,-43,42,42,-72,81,-26,16,2],#[93,-16,-7,63,-52,100,-3,61,-65,-45,-58,16],#[47,-95,-4,62,100,25,5,-41,-5,54,50,12],#[54,15,-9,0,85,-95,100,32,-34,-97,-21,-23],#[100,-55,-51,94,-4,90,-52,13,-19,72,-82,25],#[26,100,-77,23,43,-55,27,-5,-23,0,-42,-19],#[99,23,50,-100,-11,13,-17,7,-11,-45,-57,-23]],ps:=[(.pivot 3716 5,18,17),(.pivot 2692 5,18,17),(.pivot 302 9,20,24),(.pivot 3880 6,22,34),(.pivot 95 7,23,22),(.pivot 3281 9,24,20),(.pivot 363 4,29,18),(.pivot 363 11,29,30),(.pivot 355 11,29,30),(.pivot 1692 11,30,29),(.pivot 211 2,32,22),(.pivot 558 8,33,24),(.tangent 149 66 34,22,0),(.tangent 3264 768 36,31,0),(.tangent 209 6 34,22,0),(.tangent 3712 320 35,31,0)],ts:=[788797443,101463558,1000352265,266614284,2195736597,191907864,102251547,3310897179,424693275,5156654625,900484644,2096649216,426267666,2348307486,1230002688,1226856963,1217419782,834427407,757357077,1031821863,2910609411,1689280548,374366253,446719530,368077824,2601544707,837577749,136083459,6012303369,747141147,131364900,2018015277,2017228848,1653898788,1730182695,71599107,71600682,1691650605,590645817,1296076809,2894106651,1750634532,1823772711,2435616810,1098682413,2763558960,1383370806,132157497,499422723,158111250,2259457566,4394620455,657495603,691312185,6319019592,276828782594,667573026821,624530030600,723603947531,259265396750,509917003793,326594199572,404182794263,786432000026,22661038109,504863391776,516326424611,328728577,198180868,980680711,2433220618,21445214246,29079109673,379060237,169082896,1589379091,103324581932,142941093935]}) (.leaf {ix:=[0,3,10,19,24,25,27,30,32,35,36,38,39,40,41,43,44,46,47,50,53,55,56,57,58,59,60],sq:=[#[38,-1,-6,23,32,90,33,-24,-100,-57,-37,82],#[38,-100,-33,20,64,70,-55,49,35,22,-4,-36],#[69,6,-35,57,-100,-16,-25,45,14,0,-35,31],#[21,-36,-47,59,52,-84,100,40,3,-60,40,-8],#[21,-25,-31,-100,-17,-2,27,23,13,-12,-5,26]],ps:=[(.pivot 3716 5,18,17),(.pivot 2692 5,18,17),(.pivot 302 9,20,24),(.pivot 95 7,23,34),(.pivot 87 7,23,34),(.pivot 3281 9,24,20),(.pivot 3280 9,24,20),(.pivot 363 4,29,18),(.pivot 363 11,29,30),(.pivot 1692 11,30,29),(.pivot 1684 11,30,29),(.pivot 63 7,31,34),(.pivot 558 8,33,24),(.pivot 3944 1,34,3),(.pivot 3904 7,34,31),(.tangent 149 66 36,34,0)],ts:=[391663104,1474579971,493100550,797457414,2494583826,1830827544,843075099,1817465883,6294623265,267406884,143153667,1249663509,1396726314,8675343,1771069473,1156866087,3299894790,2434033167,397174311,317744691,478178304,73952259,2181590037,489188394,229667334,228094512,524580885,368868870,235961868,419986971,1595702832,521436732,868254759,761300010,682656825,2303496204,1999933467,506499114,165187632,1377079347,4349005881,1009030668,1289786898,2194970151,2139133488,2277545523,347641398,905221689,408983109,1078238217,8384977947,1323605025,5008038957,400333872,3442252851,1473027126,4200373305,620808634370,18161074181,760816336904,786432000011,765961175054,478340972561,141404405780,655594881047,263240810522,114862325789,527365570592,95626985507,391457538086,578152562729,702677778476,285474817,524550148,651952135,743964682,4135059469,45896171567]})) (.split 159 (.split 1499 (.leaf {ix:=[3,4,8,12,13,15,21,23,24,25,26,30,31,32,34,35,36,38,39,40,41,44,45,47,49,50,51,53,56,57,58,60,61],sq:=[],ps:=[(.pivot 303 9,20,24),(.pivot 3872 7,22,23),(.pivot 2600 2,22,35),(.pivot 558 8,25,24),(.pivot 558 4,25,33),(.pivot 3520 9,33,31),(.pivot 1243 2,35,22)],ts:=[33036288,139229202,26752539,146299419,50362398,192698925,17332269,22044720,30700080,25195059,53508147,98336262,58228251,53509695,47219775,3967494,66883608,3182619,14192673,5541930,126652464,82612287,14979144,74751003,8690730,13409328,35429436,51944511,32283717,100703304,52732443,17344590,74755608,22064685,22064703,48804939,17349198,29933571,43302921,80265231,82624533,21282840,85770267,184860702,68468772,68468775,9486384,81051699,108576822,18571591682,78643200005,14186446856,34935668747,5117313038,19302973457,7976779796]}) (.leaf {ix:=[0,3,10,24,30,32,34,35,36,38,40,41,43,44,49,51,53,55,56,57,58,59,60],sq:=[#[68,49,-87,0,46,-22,100,-35,36,-73,28,-29],#[100,1,24,6,37,26,34,-71,37,-36,32,-50],#[11,-100,95,4,26,38,-73,22,-36,45,-7,10],#[29,-100,-43,-2,32,-8,57,43,-9,-3,33,44],#[87,100,-53,-64,29,-66,90,9,-23,-82,-14,-46],#[7,-100,-17,-39,45,-13,6,75,-30,5,-37,55],#[58,43,64,5,-50,89,-100,-48,3,29,-67,-17],#[100,-6,-9,12,15,-6,26,-2,0,-17,15,-8],#[33,100,82,21,-4,-16,-38,17,-68,-57,-98,-50],#[60,45,5,-100,-78,53,-64,-64,41,65,-12,4],#[100,-19,-28,-40,23,-16,35,32,-11,-28,-5,10],#[45,100,19,37,-13,-7,5,-40,-2,-40,-39,-47],#[38,-100,-39,1,-43,-17,-3,77,-16,57,9,87],#[100,-22,32,28,58,-45,54,29,-41,-52,37,-38],#[56,-100,-14,23,75,46,23,-14,27,-10,10,13],#[2,0,100,-14,16,81,-100,-47,-14,23,-62,-28],#[32,78,42,25,74,-20,56,-47,-13,-97,14,-100],#[11,-84,-100,-7,15,-23,62,61,21,1,-29,71],#[100,-93,22,56,24,73,-2,-56,41,21,76,-2],#[28,55,-29,36,34,-49,100,-17,13,-91,55,-52],#[33,-100,-19,20,23,-2,36,30,12,-2,25,35],#[57,74,-46,62,62,-41,100,-35,11,-85,58,-70],#[73,-31,100,92,31,77,-50,-70,9,-2,-37,-38]],ps:=[(.pivot 1371 7,17,35),(.pivot 3716 5,18,17),(.pivot 2692 5,18,17),(.pivot 3716 4,18,29),(.pivot 302 9,20,24),(.pivot 3872 7,22,23),(.pivot 3880 6,22,34),(.pivot 3872 6,22,34),(.pivot 95 7,23,22),(.pivot 87 7,23,22),(.pivot 3281 9,24,20),(.pivot 3280 9,24,20),(.pivot 558 8,25,24),(.pivot 363 11,29,30),(.pivot 355 11,29,30),(.pivot 1692 11,30,29),(.pivot 1684 11,30,29),(.pivot 211 2,32,22),(.pivot 3520 9,33,31),(.pivot 2596 7,35,17)],ts:=[7438866435,48776887299,92352294918,23767563273,8342481423,18577895439,20254573074,47953493013,399788229147,33835467294,140592826398,41940438528,2853195270,7545048591,19295915550,8431362078,51391784457,166347695637,126787020327,30268220970,90004022832,7530114069,77620866081,56637288993,89697318945,122128988199,67826645040,67904503341,2754118677,32071517208,96567591966,71382893601,59315881002,88863704109,12502350692354,1327628550149,51645204922376,3588395630603,78643200000014,16577952743441,460703662100,25489125408791,15055702720538,51772992258077,7712857128992,15357249060899,1916328738854,2733551124521,38478922383404,8932187701295,3211323506738,22709317926965,17816887492664,882335809595,11598299137,46946058244,319291399,43512496138,63034097677,39170605072,67808526355,38788399126,45715292185,1606680604,60416851999,113180934178,37908381733,31582322728,5567938603,39817052206,33301463089,16121856052,5334368311,18837405754,31084511293,16345989184,4306501699]})) (.leaf {ix:=[0,3,6,8,10,20,24,25,27,28,29,30,32,35,38,39,40,41,43,44,46,47,49,50,53,55,56,58,59,60],sq:=[#[15,53,-16,21,67,18,34,-100,33,-22,-5,-37],#[42,-100,-16,36,46,49,20,49,-59,-2,16,41],#[95,59,-13,96,-100,-9,-47,4,-25,-26,-71,88],#[34,5,23,10,-32,100,-24,-57,12,28,54,-29],#[48,3,-63,50,21,-17,100,-50,75,-63,36,-7]],ps:=[(.pivot 3716 5,18,17),(.pivot 2692 5,18,17),(.pivot 3716 4,18,29),(.pivot 302 9,20,24),(.pivot 3872 7,22,23),(.pivot 95 7,23,22),(.pivot 87 7,23,22),(.pivot 3281 9,24,20),(.pivot 363 4,29,18),(.pivot 363 11,29,30),(.pivot 355 11,29,30),(.pivot 1684 11,30,29),(.pivot 63 9,31,33),(.pivot 3520 9,33,31),(.pivot 3904 7,34,31),(.tangent 149 66 34,22,0),(.tangent 209 6 34,22,0)],ts:=[611082246,475815951,671637522,197419032,286281243,55070244,1588617255,1623221799,2677040682,298082349,980708364,547384368,361001496,279999003,549746709,275281968,696809532,238321152,484474380,229670433,992509488,467172915,313820214,784892991,200575524,77105721,958699026,173839932,166763559,1613012016,798268467,957127737,524590149,98345475,179347986,1782882867,359440959,409772616,139241481,110929932,785688603,388540458,1926801456,361801785,141600837,324839502,1566615633,686599686,377531928,764456478,2900405799,396406314,976006710,1137225279,1318891086,4257787476,310742089730,95615975429,329584214024,786432000011,111923429390,461436616721,251563868180,68519460887,230692749338,380067643421,100683743264,39842218019,53926428710,249161318441,302077968428,121896961,84856012847,5512888370,654311428,353894407,16515082,1017643021]}))) (.leaf {ix:=[0,2,3,10,19,24,25,26,27,28,29,30,32,34,35,36,38,40,41,42,43,44,46,47,49,50,51,53,55,56,57,58],sq:=[#[31,-100,-6,-9,99,39,-5,0,43,46,18,-86],#[76,28,100,1,-11,57,-64,-8,-48,-27,-33,-42],#[100,-61,-8,59,-11,-33,20,41,-76,45,41,67],#[22,100,13,-3,-55,18,-27,-62,-41,25,-6,2],#[5,29,-34,-5,78,46,48,-100,61,-64,-1,-20],#[9,-45,100,-2,91,23,-50,-53,-42,73,75,-48],#[50,28,-53,-74,56,-100,71,-1,-85,5,66,44],#[91,-8,24,26,39,-19,0,8,-26,-8,-100,-17]],ps:=[(.pivot 3716 5,18,17),(.pivot 3716 4,18,29),(.pivot 303 9,20,24),(.pivot 302 9,20,24),(.pivot 95 7,23,32),(.pivot 87 7,23,32),(.pivot 3281 9,24,20),(.pivot 3280 9,24,20),(.pivot 3281 1,24,32),(.pivot 363 4,29,18),(.pivot 2596 7,32,17),(.pivot 3880 7,32,23),(.pivot 812 1,32,24),(.tangent 3264 768 34,31,0),(.tangent 209 6 36,32,0)],ts:=[17942467584,984637440,7128225798,2919249414,16047952902,16070762502,9741548553,37765272585,11665955370,9686510634,20422880304,25431668736,4997019654,10800101385,8934684690,1744336917,5369002011,12665519667,1035764754,4839737889,13073680932,13374097971,12628561962,8753025084,7305990213,13454317095,5543597619,296524815,2928712728,4278230058,5560900668,2262604863,2787155010,7954799685,3831539727,29885245482,3319572537,2474944572,4816939074,4596738117,6319810641,898149894,791195199,14368158729,2895688737,5131514952,28957260291,11724175884,25602341406,12336806442,7334312496,6428342862,2622798420,23228889687,545831514,7864320000002,484055973893,3070070095880,1829527879691,2952317632526,5471551881233,5987091087380,1776159031319,300480725018,5564621389853,446175903776,294953680931,1441835778086,2407268353,15958278148,2987655175,73008414761,729038979116,2949120010,5678825485,540278800,3122135059,3827564566]})) (.leaf {ix:=[0,2,3,6,17,20,24,25,26,27,28,29,33,34,35,36,38,40,41,43,46,47,48,49,50,51,54,55,56,57],sq:=[],ps:=[(.pivot 3716 5,18,17),(.pivot 303 9,20,24),(.pivot 302 9,20,24),(.pivot 303 4,20,31),(.pivot 95 7,23,22),(.pivot 87 7,23,22),(.pivot 95 5,23,31),(.pivot 31 5,23,31),(.pivot 3281 9,24,20),(.pivot 363 4,29,18),(.pivot 4032 4,31,20),(.pivot 4032 5,31,23),(.defect #[0,3,0,0,1,0,0,4,0,2,4,2],0,0)],ts:=[13584067587,3268422150,8167113222,175397382,6349667340,4639183887,875311122,8545380885,2573230101,12849524760,10271614488,2161136667,1093160478,3297530913,7677170724,3599519271,25928684583,18223229991,815551530,19831483434,42863717424,1724671539,2921624097,1339322922,18664419891,2786357817,4909725699,3846469665,8979512832,1026326067,775454262,8597308458,5904566847,6568316958,8003555367,14401967625,317756949,260347419,6407099967,1596495432,1270127658,15980339718,1783669275,6004449822,981508671,5982429777,1278781461,4411140123,1896130590,1596500019,4810647624,6407104593,6407104596,5423279619,29249809944,24731758113,19414691367,22768823850,37396459056,2520559155,331918911,580003823618,6349375930373,3835435941896,3029511438347,7864320000014,3834125746193,2892103680020,137411690519,1089951498266,77928333341,2329809518624,1322072408099,33680523302]})) (.split 63 (.leaf {ix:=[0,2,3,6,8,25,26,27,28,29,32,33,34,35,36,38,40,41,42,43,44,47,49,50,51,55,56,57],sq:=[#[36,100,-16,37,-43,24,22,-55,27,-43,-66,10],#[64,34,100,40,-8,25,7,17,-99,-38,-42,-42],#[2,-77,44,72,-86,100,-87,-9,44,77,-31,31],#[9,-100,-60,13,48,18,52,15,-3,16,5,58],#[6,31,-4,-1,62,-100,58,46,-65,-46,38,-28],#[0,100,63,23,-32,1,-53,-51,-18,5,-31,-37],#[19,-71,-100,-5,-31,-43,74,42,-10,56,73,72],#[24,100,-10,-44,-9,-79,23,6,-45,-24,-9,18],#[100,-9,9,61,24,0,33,-6,-19,-18,4,-30],#[84,0,-39,-100,-27,81,18,-44,56,-22,-55,40],#[29,8,97,50,69,68,-50,-68,21,-28,-100,-68],#[43,100,54,3,-61,-46,-17,11,-64,0,3,-21],#[27,62,100,52,-51,86,-71,-56,19,-12,-42,-95],#[85,88,28,10,75,-69,74,2,-100,-82,-7,-47],#[42,17,-78,-52,2,100,81,-63,73,-81,-50,25]],ps:=[(.thin 1692,30,0),(.pivot 1371 5,17,18),(.pivot 347 5,17,18),(.pivot 3716 5,18,17),(.pivot 2693 5,18,17),(.pivot 2692 5,18,17),(.pivot 3716 4,18,29),(.pivot 303 9,20,24),(.pivot 302 9,20,24),(.pivot 3880 7,22,23),(.pivot 3872 7,22,23),(.pivot 95 7,23,22),(.pivot 87 7,23,22),(.pivot 3281 9,24,20),(.pivot 3280 9,24,20),(.pivot 363 4,29,18)],ts:=[78496160256,256036333059,83199810054,86862225417,11793354261,12982444059,36574619163,40516213278,91384995873,143867535399,9858737703,201697027629,65303052,46881600015,7327216146,25982956059,153066435108,1146647082,97602531888,17273223192,69462423585,41252322864,63319604787,29120037945,1540655622,28990279701,64389156912,5641900083,49348644921,96377278527,292325463591,5965125168,24279553590,86835500601,2741540415,83063774211,20139777051,51798383652,69843065895,28560890937,94467038271,88105589832,29039829534,954769968,44127527475,51462578745,3702563406,48422957088770,7008115752965,5169246633992,18125588791307,6872325685262,10435513810961,20259223633940,6031180038167,60548397662234,30364421849117,8022587080736,17077531312163,78643200000038,25225831907369,12186946633772,19844333568047,53536358401,60497068036,76875300871,53582757898,208404493,103949795344,38834798611,36821532694,14423162905,13407879196,17052205087,17199267874,16540237861,24310972456,7014973483]}) (.leaf {ix:=[0,2,3,16,19,24,25,26,27,28,29,34,35,38,40,41,42,43,44,46,47,48,49,50,51,55,56,57],sq:=[],ps:=[(.pivot 3716 4,18,29),(.pivot 303 9,20,24),(.pivot 302 9,20,24),(.pivot 47 4,20,31),(.pivot 3880 7,22,23),(.pivot 95 7,23,22),(.pivot 95 5,23,31),(.pivot 31 5,23,31),(.pivot 3281 9,24,20),(.pivot 363 4,29,18),(.pivot 4032 5,31,23),(.pivot 3968 5,31,23),(.defect #[0,2,2,0,0,4,0,3,1,1,3,1],0,0)],ts:=[8906350083,11922318339,9048709635,664556553,400312332,4116206607,893400594,2510312469,8125432344,7666157592,18268045857,36298573857,3649853985,19862145060,7957140516,7695260196,4183053351,25792633383,1913410602,1322018319,1453352478,14466442794,1694000688,2473354803,2654238720,5249464335,519862290,4023416874,1042053165,1037334582,2057338404,3664020483,121930791,3516957756,2568522267,2050265103,611094546,856461336,25202739,563122230,1994428473,5662347324,13190075910,135304725,4574713371,3586954782,6381934116,2101384779,1407753219,2356976661,5380807740,1431346248,1455725643,1431346254,456958470,19848798741,16445907486,21921833505,17423442468,25146991143,928031304,368878155,1773445710,1609353658370,5115271446533,2137999540232,765038690315,701303881742,7864320000017,63481577492,542704140311,526852030490,652617449501,857230540832,669707403299,37746376742]})))
set_option maxHeartbeats 135000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_23

namespace B2Child30_Chunk_24
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 3717, 3280, 303, 150, 3880, 95, 3281, 558, 2400, 2370, 2408, 2708]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 355 (.split 1684 (.split 213 (.split 812 (.split 1717 (.leaf {ix:=[4,10,13,18,19,24,25,26,28,30,31,33,35,36,37,38,40,41,42,43,44,46,49,50,51,55,56,60],sq:=[#[100,-67,-51,100,25,22,34,-41,-71,67,-53,72],#[38,56,62,38,-40,-14,-100,-66,4,16,39,37],#[18,22,6,18,9,-100,-10,96,-85,-57,20,47],#[0,59,59,0,57,8,4,-31,-50,-24,-100,-43],#[90,-74,-56,90,83,23,10,46,-34,-34,-100,59],#[22,38,65,9,-49,-37,20,45,-100,-64,-1,13],#[100,41,-11,-73,11,-35,12,-42,18,-5,-22,-2]],ps:=[(.pivot 347 5,17,18),(.pivot 1355 5,17,29),(.pivot 302 9,20,24),(.pivot 3880 7,22,23),(.pivot 3872 7,22,23),(.pivot 87 7,23,22),(.pivot 3280 9,24,20),(.pivot 3281 8,24,25),(.pivot 3281 1,24,33),(.pivot 2408 1,28,34),(.pivot 213 1,32,22),(.pivot 812 1,33,24),(.paired 808 3264 #[50,50,50,0,50,21,50,50,64,64,50,50],0,0)],ts:=[1107322374,287858700,323249682,638608917,666915876,2728943652,1274045988,2694342183,714892845,824205360,382233648,94401033,217870875,3222827559,873755178,4200362544,1112830515,132151314,719616036,20477991,1865447472,374372403,536377404,1068006930,2428534308,4176772656,1890614844,2309784630,2254734393,161252415,2846919171,172264002,157323315,1505267775,821859840,777033219,390895122,41719320,511219230,1375508007,3527185968,433362492,1812764226,114071112,146316339,105421881,2739970575,224961048,273719838,389325345,1875681837,836018736,2494603827,2536284726,334275132,1400676933,29925963,69247569,786432000002,320946044933,587960156168,217607307275,407930142734,11765809169,378923384852,164989501463,31063277594,46598455325,296053899296,31536709667,156499969,228851716,230424583,552075274,597688358,208404493,1270087696,700710931]}) (.split 867 (.leaf {ix:=[3,6,8,13,14,19,22,23,24,25,26,27,28,29,30,31,32,34,35,36,37,38,39,40,41,43,44,46,47,49,50,51,55,56,57,60,61],sq:=[#[30,-1,1,30,-32,-32,-100,-6,57,88,58,-9],#[25,1,-16,29,-1,-1,100,59,-97,-7,-36,-14],#[12,-76,-100,22,23,23,0,70,76,-16,-39,42],#[7,100,-10,5,-70,-70,-23,-6,-19,4,0,81],#[45,63,84,52,-3,-3,-28,35,-61,0,-51,-100]],ps:=[(.thin 3945,21,0),(.pivot 347 5,17,18),(.pivot 303 9,20,24),(.pivot 3872 7,22,23),(.pivot 3880 1,22,32),(.pivot 95 7,23,22),(.pivot 87 7,23,22),(.pivot 3281 9,24,20),(.pivot 3280 9,24,20),(.pivot 213 1,32,22),(.defect #[2,0,2,0,2,3,2,4,3,1,4,1],0,0)],ts:=[1415608320,7972096512,6952095747,12634851864,2813890584,14535659559,9764368950,888698934,24420321846,13610815542,36868755519,18434787906,8063325702,1180472844,15635879451,15850575396,1347982890,11691136563,7623710265,11297920581,11721022488,16773061659,4085554215,1476960777,9754944024,43392213531,5126791719,18177630783,15623299653,4256999499,3647516184,6808186443,22816797768,2897263173,6070517775,9032220690,28300591131,14374453281,4581802029,4758749232,12919554099,5196791865,1347207246,8966949957,2280706569,1896141339,1224528423,6391386687,216322644,8657098752,23251703811,1105778709,8826181659,3423393822,8904038433,17929132086,4516534335,16162019394,18916104273,11470166106,780195939,1141067218946,323052896261,7864320000008,5015366270987,136829730830,2524987785233,3090633719828,4202318266391,6903259987994,3652764303389,5870714881,17778868228,2678587399,6911950858,1965293581,44008734752]}) (.split 363 (.split 343 (.leaf {ix:=[0,2,3,13,25,26,28,29,33,34,35,36,37,38,40,41,43,44,46,47,48,50,51,53,55,56,57,61,62,63],sq:=[#[61,-100,33,43,72,17,-41,-12,13,78,32,-72],#[100,52,35,3,-46,11,-52,10,-48,-5,-29,-13],#[76,-53,-100,6,-37,59,12,6,48,-13,6,61],#[44,-74,-26,30,39,29,83,-4,-100,45,-34,3],#[27,59,-14,-68,2,-82,81,25,-38,-81,-1,100],#[64,64,90,58,1,27,-35,16,-44,-69,-100,-30]],ps:=[(.pivot 3716 5,18,17),(.pivot 2692 5,18,17),(.pivot 3716 4,18,36),(.pivot 303 9,20,24),(.pivot 302 9,20,24),(.pivot 3880 7,22,23),(.pivot 3872 7,22,23),(.pivot 95 7,23,22),(.pivot 87 7,23,22),(.pivot 3281 9,24,20),(.pivot 3280 9,24,20),(.pivot 3281 8,24,25),(.pivot 3281 1,24,33),(.pivot 213 1,32,22),(.pivot 812 1,33,24),(.pivot 363 4,36,18),(.pivot 363 11,36,31),(.pivot 363 9,36,35),(.defect #[3,0,2,0,3,2,3,1,2,4,1,4],0,0)],ts:=[90481376256,34159466508,46338153996,116221303311,60654375954,94782372885,2436381720,19059987480,103305729054,35275427364,92975944743,150444464679,150850265088,3786694665,102684450828,108222504981,32839852065,21147181098,49078886448,36536083971,10985694732,59817616911,46955521575,9509561898,43797213747,43170428958,32267335719,142257716763,35950199859,132747396150,3827599920,115806081051,35282522157,46777798707,27107561538,65459492382,34647088158,89379609642,10975486530,38326020144,4013991999,70803302472,3579881553,216670711299,31103430150,98142825996,108330266127,27455172123,60381507111,18982153776,416067138,34761911886,18247500693506,13484294406149,15619966107656,78643200000011,335337750542,25472588316689,11622198018068,7077956419607,23387239612442,24226408169501,12687246360608,5018450657315,13404818374694,14044290613289,19683540467756,14366389567535,1958656868402,2328632229941,39494615041,128238747652,86346301447,15270936586,9169010701,44158156816,187086667832]}) (.leaf {ix:=[0,3,26,28,30,32,34,35,36,37,38,40,41,43,44,46,47,51,53,55,56,57,58,60,62,63],sq:=[#[44,19,65,17,39,-51,8,49,-100,-18,-46,-25],#[15,-100,-34,52,3,-21,26,56,-8,43,8,51],#[72,23,30,100,-51,48,-27,-24,-5,-16,-40,-10],#[100,-20,11,1,28,-47,65,46,-55,-69,21,-9],#[8,65,-10,54,65,-12,35,-100,45,-20,39,-84],#[77,-64,-27,-41,100,-19,45,8,-20,1,49,-17],#[21,52,100,5,41,-20,-19,-29,-52,-28,-16,-63],#[40,-44,55,-90,-63,-37,-42,96,-100,52,-45,65],#[100,-86,-13,75,42,62,-31,-17,25,28,31,1],#[15,-40,-10,11,67,-100,65,48,-26,-20,50,-1],#[71,100,8,43,21,-4,34,-62,4,-78,-2,-78],#[100,-23,28,-89,-26,12,21,26,-56,-16,-53,12],#[20,-86,-56,-99,100,-62,76,21,-2,16,62,17],#[41,-27,-7,-75,62,27,-5,-83,43,18,100,-32],#[100,-24,-17,5,-19,35,13,10,-11,-11,-27,1],#[40,82,46,-97,68,-86,67,38,-88,-100,-13,-67],#[11,100,54,2,-23,64,-78,-65,-9,9,-47,-50],#[60,-29,-77,-5,39,-64,93,-41,33,10,100,-9],#[100,-12,36,-40,7,-11,24,42,-72,-35,-26,-13],#[68,25,-11,100,-21,64,14,-49,35,-50,-30,-32],#[26,-95,-100,60,39,23,-19,95,15,12,62,57],#[39,-24,-22,-52,79,-32,90,-69,42,-48,100,-47],#[100,8,1,-11,-4,-30,35,44,-63,-21,-38,-7]],ps:=[(.pivot 1371 2,17,37),(.pivot 2692 5,18,17),(.pivot 302 9,20,24),(.pivot 3872 7,22,23),(.pivot 87 7,23,22),(.pivot 3281 9,24,20),(.pivot 3280 9,24,20),(.pivot 3281 8,24,25),(.pivot 3281 1,24,33),(.pivot 213 1,32,22),(.pivot 812 1,33,24),(.pivot 363 4,36,18),(.pivot 363 11,36,31),(.tangent 83 132 34,22,0)],ts:=[780146691,12803911683,10916476419,120328045059,276938901507,40065583110,6276532233,8672782863,38264646162,43797989406,22401535506,111415414296,9336540705,227815214628,46313788416,2835108882,26236965921,59259245604,57853106721,14977622052,8307893763,137143543335,56068695594,106793559597,27348201999,152430998034,12793704984,7736947233,190041322020,63924367923,4174411803,53045657124,34427667498,11923132437,126806691879,95003381802,15155367990,107819864121,303599685,320788010532,69251667513,9509047369730,41407856246789,78643200000008,31942602915851,41568760233998,5338908327953,29127001767956,11102295687191,4203792826394,15017499426845,4979265110048,13618136481827,46461805658150,253165043753,57257754625,16712466436,33451671559,16418340874,7320109069,19689898000,85799731219,38909509654,23912251417,105300885532,23558357023,21758214178,45348814885,13376421928,60880846891,23034593326,17410818097,10988027956,20463747127,34785460282,9367978045,4219994176,12048138307]})) (.leaf {ix:=[0,2,3,4,8,11,17,22,25,26,28,29,30,32,34,35,36,38,40,41,42,43,44,46,48,49,50,51,56,60,62],sq:=[#[62,-77,-70,51,39,41,13,39,-2,-56,-23,100],#[90,-39,-5,6,-15,-46,76,-7,-100,91,-72,-7],#[63,11,-47,100,-94,-3,-47,35,-14,-9,53,89],#[57,-64,-84,-100,8,20,66,45,33,-76,8,55],#[96,-51,35,-12,100,37,-24,-60,-1,34,4,-49],#[28,-35,10,-50,-21,-24,61,55,-82,42,-100,-24],#[94,-12,10,-4,-100,87,-49,2,-11,-34,-16,62],#[1,-67,-100,-45,-12,25,52,-15,88,25,-8,13],#[58,91,-24,-35,-5,-3,75,-36,9,-100,-7,-66],#[68,-57,-17,82,22,10,-15,100,-17,-54,-17,28],#[100,5,61,-25,32,0,8,-40,-60,0,-8,-43],#[58,-70,-28,-39,6,66,-28,-52,64,-6,100,47],#[33,55,-84,29,35,-11,100,-41,62,-90,2,-59]],ps:=[(.thin 2724,17,0),(.pivot 1371 5,17,18),(.pivot 347 5,17,18),(.pivot 331 5,17,36),(.pivot 3716 5,18,17),(.pivot 2692 5,18,17),(.pivot 303 9,20,24),(.pivot 302 9,20,24),(.pivot 299 6,20,36),(.pivot 3872 7,22,23),(.pivot 87 7,23,22),(.pivot 3281 9,24,20),(.pivot 3280 9,24,20),(.pivot 3281 8,24,25),(.pivot 3281 1,24,33),(.pivot 213 1,32,22),(.pivot 812 1,33,24),(.tangent 209 6 34,22,0)],ts:=[210786816,1178890755,487617030,84171273,390093327,3961368,419197467,741634590,422343210,113270829,1753769517,2811522093,2117104179,97549836,389316114,403471914,411336237,629964336,1681423926,164398092,33063963,754222110,483689520,937460790,291015216,453020214,508858413,110138922,140811330,324051513,251699772,417636927,3628638789,80259108,1851303981,37005369,641773098,576499284,865121280,748729353,491566095,372028437,438875169,939045927,850179120,92058678,218674257,402718457858,19499581445,222454087688,200118632459,59670528014,295135346705,217812566036,786432000023,487599636506,124966404125,144323641376,138093527075,100492640294,83139231785,325004820524,50357600303,38132514866,51118081,150994948,136052743,4718602,603979789,209977360,466354195,226492438,279969817,45790003253,368836636,488374303,161218594,526123045]})))) (.leaf {ix:=[3,6,11,13,16,17,19,20,21,22,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,43,44,46,47,49,51,52,54,55,56,57,58,59],sq:=[],ps:=[(.thin 2724,17,0),(.thin 3740,30,0),(.thin 2411,31,0),(.pivot 1371 5,17,18),(.pivot 2692 5,18,17),(.pivot 3880 1,22,32),(.pivot 2856 2,22,33)],ts:=[29924361,53517324,824847,40146450,182492178,127432725,136877589,54302232,55090200,76323867,114072609,10262052,41703981,35429421,81815091,279997491,30701619,128219190,2397750,380663868,291804732,132947004,29922885,41720904,26780175,24420897,10265133,1614384,239116854,95199801,33858120,60598272,8693805,4761660,8693826,5549580,70823454,73969185,45657639,73969194,188001846,87338556,14200383,52735557,42513483,2406912,131383302,54313041,15779406,70831191,58249734,44882004,52746333,62969952,23648361,158129694,1629756,47242827,13427817,166783491,249358863,244640289,48032292,250931757,161278515,316992054,217115196,224193093,3205704,2419290,15199371266,16117923845,73827876872,891027467,19810222094,4477943825,78643200020]})) (.leaf {ix:=[0,3,7,10,11,13,16,17,19,20,21,22,24,25,26,28,29,30,31,32,33,34,35,36,37,40,41,42,43,44,46,47,49,51,55,56,57,58],sq:=[],ps:=[(.pivot 149 6,3,32),(.pivot 1371 5,17,18),(.pivot 1355 5,17,29),(.pivot 2693 5,18,17),(.pivot 2692 5,18,17),(.pivot 303 9,20,24),(.pivot 302 9,20,24),(.pivot 85 7,23,32),(.pivot 3281 8,24,25),(.pivot 3281 2,24,32)],ts:=[53488131,50371596,16555023,101489682,220240926,183278625,25205796,125064234,272128554,276864042,137648685,59022381,59798067,59804211,42505779,18903609,66100284,272931903,81824325,224962560,243836991,81045570,9480270,143175177,30715431,162837504,183284775,29144121,31503429,1620531,37796409,118013964,133742631,7127100,222609492,85770330,40158810,91278360,147901479,72404013,37801008,21285951,136891467,78695517,40948305,62968404,10277463,233624160,53531241,173070432,92855814,185654811,58252836,486071850,101506608,220257843,204529206,117235260,310697535,23649864,38469894146,7402684421,54553214984,3789815819,78643200014,40954232849,44573392916,50368610327,64746946586,20212875293]})) (.leaf {ix:=[0,2,3,6,8,13,16,17,25,26,27,29,30,32,34,35,38,40,41,43,44,46,47,51,55,57],sq:=[#[100,-93,1,0,34,51,56,19,-44,-32,9,23],#[44,63,100,0,41,-38,-5,-25,-93,-4,-60,-42],#[100,68,-6,0,-88,89,-21,-84,73,-13,-93,54],#[25,-66,-46,-21,19,16,100,31,-57,-1,16,16],#[28,88,85,-17,40,-55,41,23,-100,-57,-99,-15],#[62,12,100,0,39,64,-96,-41,40,-43,-61,-85],#[40,-100,-38,-9,24,30,-28,-25,74,39,41,35],#[26,100,77,2,-12,-20,-49,8,-35,-41,-55,-47],#[75,48,-57,8,-94,81,48,-30,47,-51,-89,100],#[94,65,100,0,-2,12,-32,-17,-64,-15,-50,-70]],ps:=[(.thin 2724,17,0),(.pivot 1371 5,17,18),(.pivot 3716 5,18,17),(.pivot 2692 5,18,17),(.pivot 3716 4,18,31),(.pivot 1668 4,18,31),(.pivot 303 9,20,24),(.pivot 302 9,20,24),(.pivot 3880 7,22,23),(.pivot 3872 7,22,23),(.pivot 95 7,23,22),(.pivot 87 7,23,22),(.pivot 3281 9,24,20),(.pivot 3280 9,24,20),(.pivot 3281 8,24,25),(.pivot 2411 4,31,18),(.pivot 363 4,31,18),(.defect #[0,0,2,0,3,2,3,1,2,4,1,4],0,0)],ts:=[279308425728,266140412931,101952271878,235112518662,10887387654,53677940742,8863111704,18073021467,155420221479,46934289450,146016857136,83459338752,9012539916,109067137551,104819618325,85364077080,141437465115,593785374,36076810788,146701054506,56994329139,92880009243,7461697569,11058837546,50317522989,33902330925,33581466678,72093043206,51276188214,27670645308,111582939711,36511713858,97939918872,68081455143,270111117354,39920898102,6281269308,20203476483,112531379718,117338052105,24390440466,972854814,7799084577,170112357930,66934052397,20381210169,65405228610,5187178856450,5197758726149,9837360709640,35368868511755,19019260231694,27279344271377,78643200000020,14633123708951,22094878605338,6170574323741,18834186043424,53198485192739,31906710945830,4599573381161,6574658813996,15438714765359,8890256719922,51858112513,3054501892,60100706311,21959540746,41763471373,16556752912,32004636691,62271258646,51429507097,102878674997,138913775644]})) (.leaf {ix:=[0,2,3,4,11,18,25,26,28,29,31,32,33,34,35,36,38,40,41,43,44,46,48,49,51,53,56],sq:=[#[100,87,21,-47,-52,78,-13,-15,-16,-97,-76,-53],#[16,-40,26,-100,25,-38,32,85,-68,-25,11,1],#[25,18,42,-10,29,-58,54,0,-100,35,-73,-63],#[63,-69,-23,-3,-100,3,5,89,-42,22,-45,78],#[23,6,-39,-100,1,4,43,-3,25,-37,-13,-11],#[100,-78,8,4,58,14,21,-5,-50,44,-59,-19],#[99,74,-1,40,-13,73,-23,-100,53,-67,-5,-35],#[15,28,-70,-100,-27,-22,76,-16,9,-7,-37,-19],#[100,-37,8,26,35,17,2,2,-20,-20,2,0],#[20,76,25,34,-45,-69,48,45,-100,-23,-67,-24],#[22,-53,82,-95,-87,25,-100,74,-74,58,9,66]],ps:=[(.thin 2724,17,0),(.pivot 1371 5,17,18),(.pivot 331 5,17,30),(.pivot 3716 5,18,17),(.pivot 2692 5,18,17),(.pivot 303 9,20,24),(.pivot 302 9,20,24),(.pivot 299 6,20,30),(.pivot 291 6,20,30),(.pivot 3880 7,22,23),(.pivot 87 7,23,22),(.pivot 3281 9,24,20),(.pivot 3280 9,24,20),(.pivot 3281 8,24,25),(.pivot 3724 5,30,17),(.tangent 290 65 33,30,0),(.tangent 209 6 35,22,0),(.tangent 83 132 35,22,0),(.tangent 298 516 33,24,0)],ts:=[10359696387,7126656006,2033725446,13837286406,1656245766,19888886793,1321214994,14119627797,6047689752,10905474075,5570320929,2304267300,13193204775,8141958183,3275512362,9339691050,3618399786,22200216624,18903552,1873310223,2672325150,15969317415,1506046506,13311963693,4271927859,6110607378,6867941415,1537505325,5146443282,3594812979,4103636010,2461567500,1296075288,5469671430,3408433206,7226560569,5660774460,30865920063,303601164,8377113609,7795940364,3056901150,11076934689,4262501415,748723254,2359335996,110140488,1771084878,2112409042946,1769973743621,1241839829000,1197457539083,2276290461710,2372082597905,7864320000020,2236387688471,3941359681562,732043149341,519982546976,2136210407459,2589302194214,1906181406761,1546300686380,2585788417,9586606084,316145671,4274257930,6036652045,5055971344,682622995,1241776150,94732025903,282733314098,14430240793,3454009372,142344223,709490638901,62868160568]}))
set_option maxHeartbeats 135000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_24

namespace B2Child30_Chunk_25
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 3717, 3280, 303, 150, 3880, 95, 3281, 3537]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 362 (.split 359 (.leaf {ix:=[0,2,3,8,16,21,24,25,26,28,29,31,32,33,34,35,38,40,41,42,43,44,47,48,49,51,52,53],sq:=[#[48,-100,-49,24,5,66,24,5,7,18,17,17],#[78,-100,-73,61,-10,74,38,7,-8,16,-15,54],#[28,-100,-19,31,19,48,12,24,-6,16,16,-6],#[97,39,-2,73,-33,12,-31,-5,-100,19,-75,29],#[70,-42,-100,80,15,14,23,-33,-20,47,-41,53],#[54,100,18,11,-36,-44,-27,-21,-45,-1,-25,9],#[21,39,63,99,32,100,28,-84,92,-85,-87,-88]],ps:=[(.pivot 347 5,17,18),(.pivot 3716 5,18,17),(.pivot 2692 5,18,17),(.pivot 3717 4,18,26),(.pivot 303 9,20,25),(.pivot 3880 7,22,23),(.pivot 3872 7,22,23),(.pivot 95 7,23,22),(.pivot 87 7,23,22),(.pivot 3281 9,25,20),(.defect #[4,1,3,3,4,3,4,2,3,0,2,0],0,0)],ts:=[112730334723,5471235075,77085290502,34766599689,39392397321,22142805516,109281039375,36623376399,25254701586,32495391768,73013159448,38400711198,50931721758,114465202209,43473984039,63234663975,186271160874,110305763370,293803943466,149556582957,192134012973,225930143277,165356791344,257108241456,28390224435,168672393216,121001244675,29001283608,7772338206,19913275431,603224106,6194755629,25576372275,119355244035,134737853982,15453422616,32199705633,12367463475,12371397159,7188810288,12939989013,10369142814,27613238784,189685863939,23552103945,2858718735,1138005528,153371579946,53876921901,129051170352,41655768627,1792318524,355888833027,36197933574,17575223832,39768334878,27171267114,52291478061,2216206914,10849111769090,8718765785093,218835714056,24915557744651,78001850548238,764927803409,20924690595860,11041297661975,78643200000026,7092540014621,24749015041,507248644,324294672416,35051274247,178520074,33366736909,92463169552,44625297427]}) (.split 1375 (.leaf {ix:=[0,2,3,8,10,11,13,17,21,25,26,28,29,31,32,33,34,35,36,38,40,43,48,51,52,53,54],sq:=[],ps:=[(.pivot 3717 4,18,26),(.pivot 3716 5,18,28),(.pivot 303 9,20,25),(.pivot 303 6,20,27),(.pivot 3880 7,22,28),(.pivot 3537 1,25,7),(.pivot 3281 9,25,20),(.pivot 351 5,28,18),(.pivot 351 7,28,22),(.pivot 95 7,28,22),(.pivot 87 7,28,22),(.defect #[0,4,0,0,1,2,1,3,0,0,3,0],0,0)],ts:=[3340775424,7788060672,25686471168,7586737155,15700340742,237517830,29492789769,13830208524,3925095951,9029045775,676356120,16733713947,2026653723,4868035611,4733557275,3279438366,13527436833,14965831716,585914919,9444286506,6157005354,8515511853,7247001645,826564656,26465035824,2484366384,2836689456,8839526448,913864755,3896799798,12276232761,3751311417,721190451,16194241587,17213458947,3912534558,30777838128,9101412915,11874372153,6381146124,28118913075,4087910469,2484377121,19244815911,3896809002,8874137139,2484377148,4087912005,13119298578,33856533,20938791966,8664161316,13527456807,26359667760,9986153529,23330331720,23330331723,2335582715906,5364867661829,7864320000008,4908652167179,4160090800142,1922900951057,2705439326228,1291489640471,634596360218,2419818233885,1799733116960,39126564899]}) (.split 219 (.leaf {ix:=[0,3,8,11,17,25,26,30,31,32,33,34,35,36,38,39,40,41,43,44,46,48,49,51,52,53,54,55],sq:=[#[4,-23,52,0,16,-39,-6,68,-100,37,-26,-19],#[70,-100,36,0,72,44,0,-69,-17,45,22,-9],#[100,53,24,0,-45,16,-15,-11,-37,-13,-43,-2],#[19,5,-53,0,-100,11,-58,-75,86,65,71,57],#[50,-100,-3,0,30,91,100,-52,-24,13,-88,5],#[44,-40,20,0,-7,25,-28,-89,58,27,100,-20],#[100,41,45,0,-27,16,-43,3,-44,-11,-25,-13],#[48,89,-63,0,38,-19,72,-45,67,-100,-7,-46]],ps:=[(.thin 2724,17,0),(.thin 2732,17,0),(.pivot 347 5,17,18),(.pivot 2692 5,18,17),(.pivot 3717 4,18,26),(.pivot 303 9,20,25),(.pivot 302 9,20,25),(.pivot 303 6,20,27),(.pivot 3880 7,22,23),(.pivot 3872 7,22,23),(.pivot 95 7,23,22),(.pivot 87 7,23,22),(.pivot 3537 1,25,7),(.pivot 3537 9,25,20),(.pivot 3281 9,25,20),(.pivot 3280 9,25,20),(.defect #[2,0,3,3,2,3,2,4,3,1,4,4],0,0)],ts:=[20714637312,47195378688,39983003139,11897952771,15233206284,22441637391,68361406479,838353429,24045966357,86172518424,66864829467,27557388318,78368753697,111526307361,26951044644,139003453482,143417697834,52024863744,73337957391,11383630869,89141308464,15834051075,28676485647,2494591530,94528370703,10754488362,30236769828,59085456393,133197235215,164801578017,30278452278,96668256774,14474316300,37246241298,146379409953,234319809060,202555820586,93391981110,107158474788,29785362486,75867131973,35990312469,12054468147,19050567237,9927171123,43725659205,88906179123,123307860537,5356429884,83784147522,2291209076738,39816857911301,10227281559560,38611592675339,23264115032078,78643200000017,4772970627092,12396305055767,7432767012890,28967412695069,18641762648096,18220414402595,8897552449574,3917247676457,9063734181932,271066595375,12897484801,25023479812,68898521095,4168089610,5295833101,37962645520,67893461011,81751965718,103267172402]}) (.leaf {ix:=[0,2,3,8,18,21,24,25,26,29,31,32,33,34,35,38,40,41,42,43,44,46,48,49,51,52,53,54,55],sq:=[#[22,100,-22,79,44,-15,58,-77,20,-67,-57,-70],#[39,-100,-7,23,77,60,28,-31,-27,21,-36,4],#[100,17,-10,69,-58,39,-72,-22,19,14,12,61],#[44,-7,86,2,4,-39,-47,48,-100,38,11,-48]],ps:=[(.pivot 347 5,17,18),(.pivot 347 7,17,29),(.pivot 91 7,17,29),(.pivot 3716 5,18,17),(.pivot 3717 4,18,26),(.pivot 303 9,20,25),(.pivot 303 6,20,27),(.pivot 3880 7,22,23),(.pivot 87 7,23,22),(.pivot 3537 1,25,7),(.pivot 3281 9,25,20),(.pivot 2720 2,28,17),(.pivot 2596 7,29,17),(.paired 47 2816 #[15,50,60,93,50,100,50,50,50,50,50,50],0,0),(.defect #[1,1,3,3,4,3,4,2,3,0,2,2],0,0),(.defect #[4,1,3,3,4,3,4,2,3,0,2,2],0,0)],ts:=[10570447878,2784775695,613427730,9106106901,1198534677,2384478741,342110232,3228327963,5363489310,487607841,3115866660,15917408292,11469348903,2025873450,10752909357,243818544,6676048917,8186786304,683438610,1750626840,3767038491,4384387626,3776475696,1345614393,5725255719,1319663661,1930722837,12223547907,10308585990,1614580263,5369006649,7031525379,2957021193,2584252431,5933666328,18986864679,11362406442,20377276461,1259900994,10966046214,16563082794,15963035208,1694014476,3944782881,4987591728,1483250739,7299701832,854105163,8443175484,6766503939,8980310022,5122861083,5752793124,11067500583,2777720874,17451755565,4363167822,2688854097,2522967441410,619372609541,1710799454216,4649229484043,2782683463694,7864320000017,729561956372,974497775639,3880324694042,225153122333,1680579231776,121399935011,928857194534,5182586881,6558842884,6269435911,2880700426,2143027241,27082358828,31230001199]})))) (.leaf {ix:=[0,2,3,8,10,11,18,21,25,26,28,29,30,31,32,33,34,35,36,37,38,40,41,43,46,49,51,52],sq:=[#[100,-27,-2,-17,92,25,96,-34,-38,-55,-55,-48],#[100,86,47,52,-58,27,-78,-52,-16,9,-33,-35],#[100,29,-3,-5,28,7,22,-42,-12,-20,-40,-31],#[100,60,75,100,-46,28,-49,-39,-42,1,-42,-56],#[63,100,33,-27,-32,-16,-30,-24,-15,-30,-20,-44],#[100,-32,-38,-22,-21,80,-24,-40,58,16,-43,69],#[100,9,20,10,37,38,31,-34,-34,-43,-40,-31],#[11,-8,100,50,-62,37,-66,54,-56,-16,50,-22],#[53,12,-20,-11,91,2,100,-54,-24,-53,-68,-57],#[100,74,50,-5,-45,2,-49,-9,-24,-21,-5,-22],#[93,27,-1,-10,100,-18,97,-51,-49,-55,-57,-85],#[100,73,30,-15,-66,26,-66,-30,7,-3,-29,12]],ps:=[(.pivot 347 5,17,26),(.pivot 331 5,17,26),(.pivot 303 9,20,25),(.pivot 3880 7,22,23),(.pivot 87 7,23,22),(.pivot 3537 1,25,7),(.pivot 3281 9,25,20),(.pivot 3716 5,26,17),(.pivot 2692 5,26,17),(.pivot 3732 6,26,20),(.tangent 2848 14 40,25,0),(.tangent 2848 132 40,17,0),(.tangent 556 2176 40,17,0),(.paired 322 556 #[50,50,50,50,50,50,0,50,70,50,50,50],0,0),(.defect #[4,1,3,3,4,3,4,2,3,0,2,2],0,0)],ts:=[17389595136,39550482432,37236781062,28746471942,69138413574,28238446086,35303740425,259550220,90932018703,2969591826,15879667221,17953477656,55912974363,121503777819,11702128158,18216144417,119911243812,87872792100,20196392484,2684117031,57298678320,19890471984,79365963315,150620636220,16033810947,63623957019,83793578529,30400350768,66433878579,38243437116,77673564735,114698784795,48080916540,6814471707,9808418352,61395213321,55226440731,124861848636,31295315007,43643085321,97616699925,92077072920,49988805147,16073138727,62979088941,269723410992,31366881855,23141844516866,112654024709,78643200000008,12479389237259,4807983366158,7671054336017,15077027610644,32809740140567,207096643610,116550008861,2668477808672,1005468254243,559939585,195035140,675731472422,21261189127,38559547402,49811030057,139018371116,97659125773,7236747280,43917508627,9147777046,18374197273,9474146332,67799875615,56454807586]}))
set_option maxHeartbeats 75000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_25

namespace B2Child30_Chunk_26
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 3717, 3280, 303, 150, 3880, 4000]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 701 (.leaf {ix:=[0,3,8,9,10,14,15,18,23,24,25,26,30,31,32,35,36,38,39,40,41,42,43,44,45,46,47,48,49,50],sq:=[#[9,-58,-16,9,74,95,20,-100,-44,-33,39,80],#[61,41,-24,61,-100,41,-22,-11,-10,-11,-57,64],#[45,15,15,45,-3,-11,-41,6,14,-22,100,-12]],ps:=[(.pivot 31 6,0,23),(.pivot 3392 1,13,24),(.pivot 1371 2,17,23),(.pivot 347 2,17,23),(.pivot 91 2,17,23),(.pivot 1371 11,17,24),(.pivot 1363 11,17,24),(.pivot 1362 11,17,24),(.pivot 3280 9,19,20),(.pivot 303 9,20,19),(.pivot 4000 6,23,0),(.pivot 4000 2,23,17),(.pivot 2976 2,23,17),(.pivot 2720 2,23,17),(.tangent 83 132 35,22,0),(.paired 2848 1216 #[50,50,50,50,50,11,50,50,69,53,50,100],0,0)],ts:=[1889820672,2439542784,3391119363,3892869126,1951939596,519851532,1274830860,4061950491,367279134,355485726,2487515175,1481662509,79460397,1270904883,187201590,1422684729,246970425,3122953785,635470905,1729399305,484477452,2084080155,3967518,1435273776,1656261177,379095612,2367197232,829722681,1590202434,729059397,682661406,280009749,987012135,89693229,904436793,519085125,577282620,1023977487,113289240,5890418727,447522858,3121391661,655140912,3558647859,4780763193,59026962,1397534229,178564632,2292493851,777039390,2245307937,2415177264,2266541619,348433983,923315781,488418897,1033416279,428013256706,331911266309,83080249352,371164446731,628848328718,690897813521,475485437972,7719616535,4374134810,786432000029,502953934880,15303966755,103070564390,326403096617,259522561,909901828,946077703,17206345772,5043388463]}) (.split 63 (.leaf {ix:=[0,3,8,10,11,13,16,18,21,24,25,26,27,28,31,32,34,35,36,38,39,40,41,42,43,44,45,46,47,49,50,51],sq:=[#[1,-16,-16,54,26,-46,-31,100,-84,24,6,18],#[32,-1,-1,-13,11,-22,20,-5,-4,-15,100,-5],#[65,100,96,23,-94,24,-93,-69,-12,-10,-78,18],#[39,-29,-34,7,-26,64,6,-61,100,8,38,5],#[69,30,61,69,-54,100,-99,-37,-2,13,7,-7],#[30,-66,2,30,29,3,-23,81,-100,30,-63,46],#[39,-70,1,39,41,9,25,1,12,-16,100,7]],ps:=[(.pivot 1371 5,17,18),(.pivot 347 5,17,18),(.pivot 1371 2,17,23),(.pivot 2692 5,18,17),(.pivot 3280 9,19,20),(.pivot 303 9,20,19),(.pivot 3968 6,23,25),(.pivot 63 6,25,23),(.tangent 83 132 35,22,0),(.tangent 3264 768 37,25,0),(.tangent 644 2080 35,17,0),(.tangent 2688 36 31,17,0),(.tangent 2688 36 33,17,0)],ts:=[1332243459,93617667,11558224902,531638793,15373188105,12057596937,3764676105,3458755593,433357839,5435063826,9869735445,21169210392,13754717211,9584279067,1259100702,8851325982,19764642849,4437868068,2955445287,1277984301,2756477997,20875084848,16791137331,15505325619,20761052217,4545609276,14703952959,16936634934,33382502403,39748669503,8552486430,6229366311,651204141,3268452867,242262570,29139501,11143782963,5688304203,5262845994,810854463,6213642315,21398072832,24058572309,19629387288,18879131169,14225813034,28624596531,35336007231,11385220674,40104930891,6216789582,10984928268,4281381909,720417831,5306102826,843101256,12231423063,1661778498,3735806017538,3424887767045,856910462984,1245105094667,2153973547022,7864320000017,2547128991764,2579027460119,2196504577,4868014084,1623382032410,589290012701,155578269728,3737124871,5586026506,839527956515,15636627469,3473670160,6144393235,242425528358]}) (.leaf {ix:=[0,8,15,16,17,18,21,22,23,24,25,26,27,29,30,31,33,34,35,38,39,40,41,45,49,51],sq:=[],ps:=[(.pivot 31 6,0,23),(.pivot 31 5,0,25),(.pivot 91 2,17,23),(.pivot 303 9,20,19),(.pivot 47 4,20,25)],ts:=[196640265,27558921,107758092,187187727,43287570,24393243,98336283,122698782,125862945,125862957,73950771,147090483,73952310,224166969,169118274,6328326,15765525,15765528,18124836,110923815,6328362,15765549,101486649,3182652,18126336,233608707,132159015,116430378,135304752,15767097,135304773,38092406786,28262793221,60211593224,78643200011,1228406798]})))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_26

namespace B2Child30_Chunk_27
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 3717, 3280, 303, 3945, 54, 661]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 127 (.split 1685 (.split 1749 (.leaf {ix:=[0,3,6,10,13,16,19,24,27,28,29,30,35,36,38,39,40,42,43,44,45,46,47,49,50,51,52],sq:=[],ps:=[(.pivot 1371 5,17,18),(.pivot 3717 5,18,17),(.pivot 3716 5,18,17),(.pivot 3280 9,19,20),(.pivot 303 9,20,19),(.pivot 3936 7,21,24),(.pivot 3872 7,21,24),(.pivot 3944 1,21,26),(.pivot 2920 1,21,26),(.pivot 2856 1,21,26),(.pivot 127 8,24,18),(.pivot 127 7,24,21),(.pivot 1749 11,26,20),(.pivot 1749 1,26,21),(.pivot 1237 1,26,21),(.defect #[0,1,3,1,3,4,0,0,4,2,0,2],0,0),(.defect #[0,1,3,1,3,4,0,0,4,2,2,2],0,0)],ts:=[8832442368,5058347523,1764771843,37254876675,13239595017,11114658825,5058355212,2684903439,6507741714,7096783890,7792779282,1187523093,5271478296,1285046811,23971253787,1608268830,8076675102,13811340318,3214952481,12128372772,2658160164,4371797028,2538627108,39751802922,519072777,11315211297,1289776164,18308164647,16374328368,7541910579,28895113746,13065810474,12289603617,208435239,10891327536,3125311542,33406090782,19611287082,1187546136,7499449380,3962078250,4745364540,3168569904,2087227401,19089887253,37010313240,14118850611,17506799673,7378341951,7305991728,4746943491,27838159878,7127473164,31515515928,8377900062,1616157732,12914826285,20809030710,4120157247,561856905218,882775425029,1727208357896,1571574251531,1961099526158,5705983328273,1327415427092,1744625467415,1267922632730,3489026801693,7864320000032,947602587683,3133344841766,41669099561,541762781228,65362722863,29432217650]}) (.leaf {ix:=[0,2,3,6,10,13,16,19,21,22,24,26,27,28,29,30,34,35,36,38,40,41,42,43,44,46,47,49,50,51,52],sq:=[#[22,18,51,23,-28,52,-100,-24,-3,56,42,-40],#[26,44,70,26,-16,-72,-100,4,3,88,-36,-82],#[99,-52,-45,100,61,-69,13,2,84,-22,57,-15]],ps:=[(.pivot 347 5,17,18),(.pivot 3716 5,18,17),(.pivot 3280 9,19,20),(.pivot 3936 7,21,24),(.pivot 3904 7,21,24),(.pivot 2920 1,21,25),(.pivot 2408 1,21,25),(.pivot 127 8,24,18),(.pivot 95 7,24,21),(.pivot 87 7,24,21),(.pivot 1685 6,25,26),(.pivot 2346 6,26,25),(.thin 2410,25,0),(.defect #[3,1,3,4,3,4,3,0,4,2,0,2],0,0)],ts:=[17041214976,5057568768,27079239168,43740581382,21087413766,34944350217,10686855183,17057740818,17645990421,36286789653,2968025112,2032957467,12291962922,4131942960,30575717427,11205901875,10483167798,1413249081,1784446521,15616215552,5472815628,5892770337,16614197805,6256888368,20933282358,8158480953,11287693884,54358216725,9204437034,22161692172,4101281322,19714315827,7071635001,16194247683,5270707209,10606648350,21311560740,27098127411,8338578489,7814814789,20483450901,54126225438,49391904804,10862241831,5966702646,25992407097,8162420802,10793035845,14542743630,29024890380,1278783012,23536381500,4945915464,11596770897,46619735061,993309738,31424295987,23423136846,53728293972,2452946681858,6053435277317,6675822280712,5481568665611,4701011312654,827059863569,5513640149012,7864320000023,5463118970906,74823499805,7182124843040,2607560785955,3931476590630,38079823873,6072827908,4661182471,109311688745]})) (.leaf {ix:=[0,3,6,19,23,24,25,26,27,28,29,30,32,34,35,36,38,40,41,42,43,44,45,46,47,49,50,51],sq:=[],ps:=[(.pivot 3716 5,18,17),(.pivot 3712 8,18,24),(.pivot 3717 4,18,25),(.pivot 1669 4,18,25),(.pivot 3280 9,19,20),(.pivot 303 9,20,19),(.pivot 3944 1,21,23),(.pivot 3944 7,21,24),(.pivot 3904 7,21,24),(.pivot 3872 7,21,24),(.pivot 661 10,23,25),(.pivot 127 8,24,18),(.pivot 127 7,24,21),(.pivot 95 7,24,21),(.pivot 87 7,24,21),(.pivot 2410 10,25,23),(.defect #[0,4,0,0,2,1,0,0,1,3,0,3],0,0)],ts:=[58439781888,46710139395,55964874243,54180467715,106234395654,87595963398,246454445574,22868663817,277752066057,16267361295,51220330008,115121083416,12917959707,163916834334,39752584743,364555293735,28478301735,192842591274,60386996739,160750663707,65277818913,74836899876,95822837799,215175690294,141932918844,140739116553,37136137755,121397607978,161884701735,242961123870,205394053674,56955800112,204303273990,204035887128,246976539,87406448670,184384524330,170135949360,112773600768,151700411919,174672877107,128252155446,249442899519,72852739653,47992839180,158385085455,146476932114,379623349272,265891126302,30555282477,130371591228,65024597058,32613375045,89510943816,94754087451,101753332272,169590956616,49465827918,87047840337,18475517214722,34813220487173,78643200000008,17409609302027,52015339143182,5695592202257,6207017582612,19375400681495,25823781322778,3253155397661,5428583596064,35344739205155,18839475585062,42574708998185,8649296314412,53575074447407,54222127154]})) (.split 363 (.split 95 (.split 1685 (.split 1745 (.split 63 (.leaf {ix:=[0,2,3,10,13,16,19,24,25,26,28,29,32,34,35,36,37,38,40,41,42,43,44,45,46,47,50,51,53,54,55],sq:=[#[13,-75,90,14,30,77,-100,7,-58,44,10,14],#[26,67,31,26,38,63,2,-100,20,-41,-4,-52],#[8,84,0,7,-91,38,-26,11,-100,6,-17,42],#[100,1,4,94,16,17,1,-11,-1,-15,2,-15],#[0,100,-21,0,-56,20,7,-31,-8,-32,-48,-8],#[8,15,36,8,-54,52,-100,-1,65,50,58,-87],#[16,53,100,11,77,-29,-13,-32,-88,-18,19,-59],#[36,38,3,36,-100,57,-79,67,-49,-10,-2,-8],#[2,-24,100,2,38,-39,-67,8,-19,55,-2,-40],#[100,45,24,99,71,-2,37,-36,-56,-72,-12,-28]],ps:=[(.pivot 3717 5,18,17),(.pivot 2693 5,18,17),(.pivot 2692 5,18,17),(.pivot 3280 9,19,20),(.pivot 303 9,20,19),(.pivot 3904 7,21,29),(.pivot 363 4,25,18),(.pivot 363 11,25,27),(.pivot 362 11,25,27),(.pivot 95 7,26,21),(.pivot 87 7,26,21),(.pivot 95 5,26,24),(.pivot 1685 11,27,25),(.pivot 63 7,29,21),(.pivot 63 6,29,24),(.defect #[3,1,3,1,3,4,3,0,4,2,0,2],0,0)],ts:=[26480759808,12336000000,9246896643,8079031302,17829221382,2581099017,18323106828,5181041679,3489420306,280768533,10504390677,9044782101,1516270107,1415602206,14230514721,22121567268,20733516330,5505839658,950036013,3925896243,43145261619,22945757184,16614981120,22914301446,4706041353,5037917214,14234454528,1906346502,876120585,18575559207,1303939629,6296999445,44534109729,21803079210,9253197372,3689977407,25707714117,38307929088,4681669641,1370790966,30767619147,12488581674,6005237769,10325110317,1874898480,4873563705,1452584514,2080943688,1036563480,6998504520,2053068816386,598912008197,349921345544,2981066440715,7864320000014,7523109175313,4377506218004,196002447383,5946922500122,5892379508765,7001578143776,2205712121891,7603137282086,574638784553,979099189292,16058155009,2592866308,1930690567,12347768842,26980122637,1794637840,551288851,4880597014,2689597465,8905555996,25477251119]}) (.leaf {ix:=[0,2,3,6,10,13,16,24,25,26,27,28,29,34,35,38,40,41,43,44,45,46,47,48,53,54,55],sq:=[],ps:=[(.pivot 303 9,20,19),(.pivot 303 4,20,29),(.pivot 363 11,25,27),(.pivot 95 7,26,21),(.pivot 95 5,26,29),(.pivot 31 5,26,29),(.pivot 1685 11,27,25),(.pivot 3776 4,29,20),(.pivot 4032 5,29,26),(.defect #[0,1,0,0,3,4,0,0,4,2,0,2],0,0)],ts:=[313812483,4206638598,26021480454,17995144716,2801289228,17801699346,6514813461,4941961749,2321571861,572537880,6469999128,3651417627,6594249246,5485384734,942958113,1758481959,5954884647,9302725674,18621161514,13498345002,24344028717,465592368,614231067,2008575015,4211371050,13346565168,2739170358,265843245,10977048588,1544583216,6321371187,4982077500,6745259523,4405624356,16279176195,26192151558,3001058313,9685730337,1510769724,235964928,925665822,7846267425,5061511722,2679409206,14744062524,7121178666,7030738989,4184641584,14144016453,4778399253,10591704606,2353042992,6615504435,1126209078,4982085180,922523199,8464407555,16155712539,6551018532,39922474023,20419746858,28838501421,6162521136,1726258236,59808837,7864320000002,2180937940997,139862999048,6421877096459,2259884703758,140506300433,1135585787924,297522954263,2428637282330,43764940829]})) (.leaf {ix:=[0,2,3,6,10,13,15,24,25,26,27,28,29,32,34,35,38,40,41,42,43,44,45,46,47,49,50,51,53,54],sq:=[],ps:=[(.pivot 3717 5,18,17),(.pivot 3716 5,18,17),(.pivot 3716 4,18,25),(.pivot 3280 9,19,20),(.pivot 303 9,20,19),(.pivot 363 4,25,18),(.pivot 363 11,25,27),(.pivot 95 7,26,21),(.pivot 87 7,26,21),(.pivot 95 5,26,24),(.pivot 1685 6,27,28),(.defect #[0,1,0,0,3,4,3,0,4,2,0,2],0,0)],ts:=[235758180864,242560032768,130086888960,116218162179,4028123142,84677514246,222261434886,213267800070,165525069324,170954614293,214493836827,74118878235,32630662683,46143916068,166474308135,79429656615,261428106282,457482459690,315978181677,16789564464,21829022244,413141071872,21829023771,21829023786,118929784368,165525095457,7751107626,267269735475,146950359588,640114003971,218764972041,22778253357,101258661936,143696107044,143696107059,55843789824,21829033005,21829033008,21829033011,72221237787,7909188132,25331804178,74616711189,237813934104,90163685406,77440788513,54482479143,28382373930,52493592624,208680560691,3321931836,53984667732,504779288067,234492833304,53239131681,15094820388,88536559149,102417083955,1851850752002,48666722697221,40480842448904,65446363791371,55630087323662,27871537004561,19026945245204,78643200000023,36372649869338,40783647080477,21693429448736,80220782627]})) (.leaf {ix:=[0,2,3,6,24,25,26,27,28,29,32,34,35,36,38,40,41,43,44,45,46,47,48,49,50,53],sq:=[#[36,-31,15,24,-34,79,-100,-9,99,28,31,-83],#[93,17,84,100,16,53,-31,8,-75,-71,-83,13],#[76,55,31,53,-50,4,-100,-7,32,24,-44,-59],#[27,93,70,33,89,-2,53,-69,-100,-92,-38,-31],#[100,52,-96,-52,-38,59,77,-77,92,-53,-8,28],#[38,-36,-14,48,-43,100,-64,29,51,-37,1,-20],#[83,95,100,46,9,-12,-59,-46,-50,-14,-78,-42],#[46,-3,-41,100,72,-5,96,4,-25,-83,35,-33],#[13,6,57,6,-11,100,-88,-27,57,-30,6,-66],#[38,-16,100,41,32,-83,-92,70,-97,58,-3,-51],#[35,-100,-8,40,61,99,26,26,24,-68,-33,-28],#[73,65,40,47,-70,59,-100,-22,24,-18,-52,-14],#[100,64,-25,-37,14,-29,80,-16,-25,-67,-19,-2]],ps:=[(.pivot 3716 5,18,17),(.pivot 3716 4,18,25),(.pivot 1669 4,18,27),(.pivot 3280 9,19,20),(.pivot 303 9,20,19),(.pivot 3913 7,21,22),(.pivot 3880 7,21,26),(.pivot 3968 5,24,26),(.pivot 363 4,25,18),(.pivot 95 7,26,21),(.pivot 87 7,26,21),(.pivot 95 5,26,24),(.defect #[3,0,3,2,3,2,3,1,2,4,1,4],0,0)],ts:=[163371829248,267027502080,279774781443,106400326662,188376428550,15344878086,106491565062,117614074374,6416521737,63041198604,146155264533,18502407198,209385179169,59069713956,65214110244,121089318948,71016407082,4839728643,74045744655,80614024722,4271138328,105460557345,288394864173,69111671850,26402910744,254450890788,5743345155,48426941958,91273330185,120138530331,124636921380,255437864490,23324818995,1352696853,55903552542,7358678064,31402263603,125698607616,34797292038,37196696097,81885694518,146675894847,26768609313,6761779242,25429315629,13410276873,38014588443,21124388388,53234406954,61117601331,22328415810,13044586059,20593224450050,20586827612165,47845756895240,43131360509963,55275038441486,5506304311313,18349364084756,2645684650007,36767326273562,78643200000029,16661743927328,28835255156771,3502768129,50752389124,83224166407,2459172874,64884572173,5874647056,89049268243,53991702550,31148212249,31624003612,7883980831,52327612450,51208519717,176190652454]})) (.leaf {ix:=[0,3,10,12,13,17,19,20,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,51,52],sq:=[],ps:=[(.pivot 23 7,0,21),(.pivot 31 6,0,26),(.pivot 1371 5,17,18),(.pivot 347 5,17,18),(.pivot 91 2,17,26),(.pivot 3717 5,18,17),(.pivot 3716 5,18,17),(.pivot 3716 4,18,25),(.pivot 3280 9,19,20),(.pivot 303 9,20,19),(.pivot 54 7,22,21),(.pivot 149 1,23,21),(.pivot 363 4,25,18)],ts:=[84954630,891852297,1053858828,2685705234,1805686293,548181528,2542550043,2345166363,554466843,2176882203,1916550174,1056208926,273718314,534010413,1539087411,345283638,762084924,116430396,1490327112,11051526,427860558,750299214,20491806,129805869,63745587,277655103,1465167447,882422823,1215870009,959494686,213957183,229685835,1056227343,791199768,339787809,1940176932,91275309,760528944,811647030,1226883129,520667196,2117910594,913096776,1200932352,439666179,248563296,3510684675,3283407390,2031407658,186438189,3136344627,675598908,686608959,444387906,3530347077,1094767197,29938281,377100435458,786432000005,209056432136,542316429323,228000006158,248967856145,257639841812,204344131607,625362862106,210785796125,490097344544,235325620259,182164389926]})) (.leaf {ix:=[0,3,10,12,13,14,15,18,19,21,22,23,24,25,26,27,28,29,32,33,34,35,36,38,40,41,42,43,44,46,47,48,51],sq:=[],ps:=[(.pivot 1371 5,17,18),(.pivot 347 5,17,18),(.pivot 1355 5,17,25),(.pivot 3717 5,18,17),(.pivot 303 9,20,19),(.pivot 361 1,21,25),(.pivot 3728 6,25,20),(.pivot 3732 1,25,21),(.defect #[0,3,0,0,1,0,1,4,0,2,0,2],0,0)],ts:=[8843433987,4127990787,40943233539,92812803,1867006467,1760068611,5773994502,12370587672,9284636196,12805493796,31183624743,4603009578,9753366573,6911189040,13841235507,4120942131,1832417340,16736878140,12905387580,5157457983,7399578624,2006228010,25089580092,9284656200,18845311488,6837281322,25976676924,442017831,30663814668,23494700586,17646792243,5788970568,34165011465,4715492364,626832399,18428507157,980726808,5349356577,16933499940,442020903,1879618605,17487934515,5349356598,1517859900,2828843565,17494227504,1325185587,7040974857,10362077208,21926559774,883998759,6496763946,10498916406,12917194809,5550686268,13827096645,1725599318018,4813273694213,488881520648,265089712139,7864320000014,1720197316625,4683246600212,3711252037655,35345399834]})))
set_option maxHeartbeats 135000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_27

namespace B2Child30_Chunk_28
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 3717, 3280, 303, 3945, 54, 3434]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 95 (.split 1237 (.leaf {ix:=[0,2,3,6,10,13,19,21,24,25,26,27,28,29,32,34,35,38,39,40,41,42,43,44,46,47,48,49],sq:=[#[28,51,-32,0,49,16,90,-60,67,-79,-16,-100],#[31,100,3,-7,-55,-43,-21,-48,-26,39,-30,3],#[83,53,72,26,-9,61,-39,-34,0,-56,-100,-25],#[19,-100,26,12,43,38,-19,54,-2,-18,24,-9],#[72,31,69,33,18,16,-35,-16,-36,-22,-100,-25],#[16,29,-9,-69,42,34,70,-17,57,-100,8,-100],#[54,100,-19,-7,-91,-72,11,16,26,-2,-62,-3],#[48,-68,18,-20,-17,88,-4,51,100,-60,-88,-56],#[100,-49,-3,-21,66,-63,58,62,-73,-12,-16,-9],#[13,13,-75,53,45,2,100,-71,58,-17,6,-19]],ps:=[(.pivot 347 5,17,18),(.pivot 3716 5,18,17),(.pivot 3717 4,18,23),(.pivot 1669 4,18,23),(.pivot 303 9,20,19),(.pivot 3880 7,21,24),(.pivot 95 7,24,21),(.pivot 1237 1,25,21),(.pivot 1237 9,25,23),(.pivot 1173 9,25,23),(.tangent 83 296 40,18,0),(.defect #[3,0,3,0,3,2,3,1,2,4,1,4],0,0)],ts:=[44207726592,20584097280,34456762371,5652887046,20640709638,29869492230,4824784902,13445654022,23254823433,8745137676,32590540815,7587509775,20800359960,462437406,10960524318,21573424167,18317604903,3290456106,5919496749,4835008560,129788976,5914785840,8365307955,5067015180,990938133,12668666910,18112349220,30604821561,19015174704,12442962483,3659304999,17133244464,14809339395,9851672076,6047700495,212375058,21037094424,16617346596,24175744551,21711853104,3520109580,1933089810,7707860001,1134861354,18890136639,60663833091,33397449222,1124639241,14309958174,23901282855,4376535600,419996238,5204135903234,5279678988293,7541751545864,44733825035,6681872302094,7016538439697,7864320000020,6409205317655,7394219261978,932488937501,1182007297,402653188,577241095,66793242656,648806410,39073873933,1141112848,5560860691,795082774,21118058521,6577717276,52989001763]}) (.leaf {ix:=[0,3,5,11,15,19,23,24,25,26,27,29,30,31,32,33,34,35,36,37,38,39,40,41,43,44,45,47,48,49,50,51],sq:=[],ps:=[(.thin 1237,25,0),(.pivot 149 1,3,21),(.pivot 149 9,3,23),(.pivot 3716 5,18,17),(.pivot 3717 4,18,23),(.pivot 645 4,18,23),(.pivot 303 9,20,19),(.pivot 95 7,24,21),(.pivot 87 7,24,21),(.pivot 31 7,24,21)],ts:=[159670272,229668864,99887625,62936088,63714843,56638494,75532830,62936106,15753264,1606704,110135856,13406214,8687643,14979108,55087143,11046954,37785654,25989177,823359,32280642,7902744,57447984,75535932,11836464,2400768,5546529,26780196,38576682,173842989,827952,7119411,137667126,55878204,3973695,7119438,44869701,14985291,48801873,58240524,16559634,3190296,83406363,84979233,29142579,7122489,65318460,63745620,18134025,7910415,45659160,144751104,150256131,121944597,84982314,201374277,5552715,48020055,75545178,78643200002,21394096133,23133683720,27847557131,10494935054,17212637201,14658306068,9483583511,27242004506,3406823453]})) (.leaf {ix:=[0,3,7,10,11,12,13,17,18,22,23,24,26,28,29,30,31,32,34,35,37,38,39,40,41,42,43,45,47,48,49,50],sq:=[],ps:=[(.pivot 31 6,0,24),(.pivot 149 9,3,23),(.pivot 91 2,17,24),(.pivot 2693 5,18,17),(.pivot 2692 5,18,17),(.pivot 1669 4,18,23),(.pivot 645 4,18,23)],ts:=[64510464,243033600,85748736,14168067,109334019,8678403,39341577,57426444,28329996,9472527,20482578,8686107,115640865,314609697,28337700,46428711,74747943,103835187,41716284,28346946,47224392,38575176,85762599,21276684,73181205,51947544,36218925,44083248,199796787,96774198,13412409,131377212,9480264,70823493,85765704,49589844,16561158,51164190,36221988,51164202,59814966,56669241,25211964,17347650,42513495,9483354,71612982,129022521,57457215,157334088,11057757,78643200002,32256294917,21448359944,4289986571,24307826702,9481224209,28327280660]}))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_28

namespace B2Child30_Chunk_29
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 3717, 3280, 303, 3945, 4041]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 87 (.leaf {ix:=[0,2,3,8,10,11,13,16,21,24,25,26,27,28,29,32,34,35,38,40,41,42,43,44,45,47,48,49],sq:=[],ps:=[(.pivot 303 9,20,19),(.pivot 303 4,20,22),(.pivot 3880 7,21,23),(.pivot 3776 4,22,20),(.pivot 87 7,23,21),(.defect #[0,0,0,0,2,3,2,4,3,1,4,1],0,0)],ts:=[33268443648,1579172352,5000945664,1895324163,15896967171,15949636614,368850438,1210335750,5053639686,52710921,1842627084,1526492172,1789933071,22266258450,52704786,3000254994,842293269,105395736,1473801243,3737144862,1421104161,2263375908,1842636324,316173348,3000267300,3316405290,2263377450,14370496560,30794343984,11475644976,16002344499,15634297395,4211372598,34952214582,1789951521,2210692656,1895334954,420774960,1105757241,473467446,1895337990,1895338017,1842648579,3789855747,17870920737,17765538858,20819254320,19660839987,19660839990,18555116601,2579538486,7864320000002,379003600901,758006415368,758006415371,7864320000014,18949865489]}) (.leaf {ix:=[0,2,8,10,12,15,16,19,21,24,25,26,27,28,29,33,34,35,36,37,38,40,41,44,45,47,48,49],sq:=[],ps:=[(.thin 95,23,0),(.pivot 23 5,0,22),(.pivot 23 6,0,23),(.pivot 91 2,17,23),(.pivot 303 9,20,19)],ts:=[88891392,172262406,70001673,12615186,114066456,114852891,140786718,224936478,59002401,10257441,40919079,26764839,98328624,140797488,96764988,10259010,65310783,114069570,100701729,41719332,14194215,55088688,125081139,14194251,61381635,162044934,18127884,6331407,71605281,31497255,140811306,130587693,108567606,22060089,10263627,28353045,121938462,29925930,70033971,29925948,22848081,29808918530,22469148677,67856498696,29586358283,78643200014]}))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_29

namespace B2Child30_Chunk_30
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 3717, 3280, 3792, 159]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 1245 (.split 1693 (.split 215 (.leaf {ix:=[3,11,13,14,17,18,19,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,50],sq:=[],ps:=[(.thin 3880,24,0),(.pivot 47 8,1,20),(.pivot 2848 1,11,22)],ts:=[56656896,5535747,5544966,5544969,32274444,32282124,28342287,46430226,18126357,31497237,11836440,33856539,106183710,137656350,125869086,18905121,5535783,28349997,25983024,18126387,18126390,16548921,101488185,27560508,5545023,56664585,54305301,92054046,48013857,89694762,14197296,65315385,11838021,132163605,25995291,88909854,15771681,28354602,25995309,7907376,6334515,31500345,41725440,14200392,45659157,22852641,22852644,22852653,45659193,105428028,4764744,45660729,51953694,54312999,22855725,13418547,54313014,33865791,18138636,38585877,230475294,91276857,35440197,78643200002,62128128005,22806528008]}) (.leaf {ix:=[0,3,4,10,11,17,18,19,20,24,25,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,46,47,48,49,50],sq:=[#[64,-14,-14,0,33,19,30,-2,-40,-58,-88,100],#[50,10,10,0,70,23,-1,-100,-40,84,14,-14],#[100,50,50,0,48,-64,39,64,-95,-90,72,-93]],ps:=[(.thin 303,20,0),(.pivot 47 8,1,20),(.pivot 1371 5,17,18),(.pivot 347 5,17,18),(.pivot 2692 5,18,17),(.pivot 159 6,21,24),(.pivot 213 1,22,24),(.pivot 3872 6,24,21),(.pivot 2856 1,24,22),(.tangent 322 2080 36,23,0),(.tangent 290 2112 33,23,0)],ts:=[129782784,2047097859,436491267,1458075651,121933827,147887619,1279540233,39340041,119569932,101488149,624442395,702312990,1028691486,874550823,92043306,287866410,489979440,320116278,270561849,250910268,568628802,211591698,2204410398,167551530,389325384,386179659,515940945,572565507,324839430,859613199,1340909598,598517805,637839411,961849401,480553044,490778124,1382592024,622898721,1559539236,125087283,282373689,2228006469,1045212753,420000771,386970630,782545950,133739562,103855149,784905264,1127789643,556840023,1267776003,140032521,402700827,153401913,909949503,210811470,968931924,1783675482,1171046430,964214856,600096855,224183892,786432000002,431077195781,109908590600,250045267979,67655172110,321822130193,134205407252,239921528855,426978312218,139198465,272105476,524550151,51328843805,72372977696]})) (.leaf {ix:=[3,6,11,12,13,15,17,19,22,24,25,28,29,30,32,33,34,35,36,38,39,40,41,42,43,44,45,46,47,48,49],sq:=[#[100,-32,-35,32,59,50,5,-35,-50,-6,-50,91],#[20,12,-16,30,-79,-80,83,24,-3,24,-100,11],#[35,25,4,56,-61,9,100,-56,-85,35,-26,52],#[38,-8,-12,35,100,47,-74,-61,-41,63,9,22],#[28,-35,-12,-19,100,35,-43,20,-10,-30,6,16],#[63,-33,1,14,-33,35,83,-19,-10,-61,-27,100],#[100,78,45,46,-26,26,-85,-24,-29,-12,-74,-26],#[24,-33,69,-100,-26,53,3,-76,60,-29,28,-60]],ps:=[(.thin 2724,17,0),(.thin 1693,23,0),(.pivot 47 8,1,20),(.pivot 2848 1,11,22),(.pivot 347 5,17,18),(.pivot 2692 5,18,17),(.pivot 1245 1,22,11),(.pivot 1181 9,22,23),(.pivot 2402 9,23,22),(.tangent 2848 1088 38,21,0),(.tangent 39 264 37,20,0),(.tangent 2848 10 38,22,0),(.paired 1232 2848 #[50,50,50,50,0,50,36,37,50,50,76,50],0,0)],ts:=[7722777600,2172157440,1606714389,2305844763,4631324190,20233356318,1911848481,5492474913,762872868,139230762,12221973549,16003923507,13956056121,1767934515,6134992911,8444743698,1311019032,8591020077,894210096,6376427574,1012174911,1266192456,5587637769,3378550284,169907727,9260275218,7870649877,3007354401,3764688429,2353042995,2921634888,33071619,18213020181,5508997668,12381626928,16017302067,3956580921,10510705212,4310475327,4325417544,5888845830,3762333741,604022859,17018433024,14324117019,4812222003,8436100674,3402149448,7702359633,18092699220,1818276864,2755703814,5704823841,4745376807,3618419754,1369224279,5898986323970,1443926114309,7864320000008,1510770475019,757851488270,968339226641,1267299778580,2215037632535,1931939414042,2439512065,81788932,362563239965,28084273184,333147537443,1349517319,1484783626,1307049997,1392771088,7991722003,353107990,9113960486]})) (.split 1693 (.split 814 (.leaf {ix:=[3,4,10,12,13,15,16,17,22,23,24,25,26,27,28,29,30,31,32,33,35,36,37,39,40,41,42,43,44,46,47,48,49,50],sq:=[],ps:=[(.thin 3936,21,0),(.thin 1245,22,0),(.pivot 47 8,1,20),(.pivot 3792 8,20,1),(.pivot 3280 0,20,24),(.pivot 814 0,24,20),(.pivot 302 0,24,20)],ts:=[741625344,358629894,386962953,665359884,1759286799,465606165,375952923,554451486,159662625,390875169,1468306977,243045924,1763997735,48780330,173839917,20485680,1605924924,927237183,44863551,1523357247,2607062049,1253612586,1384946748,213950982,346858002,126657051,1186767390,2290917933,1099473456,1052287542,1708958268,586719810,761307717,358654536,253274127,832874523,1703454753,485271594,132950061,26781744,664578099,309897270,791193678,25996815,657501720,334278171,929607198,739290660,174632493,519876153,1542237765,203732028,796701759,3978324,285522435,2263398945,508082745,600881724,4638423615,627621888,431801886,2848507431,508085817,3019163196,290244165,915457614,121947738,1450231389,1653917283,653929218050,786432000005,301928546312,70595641355,494439235598,123379384337,554881253396]}) (.leaf {ix:=[3,4,6,9,10,12,15,17,23,24,25,26,27,28,30,31,32,33,34,35,36,37,38,40,41,43,44,46,47,48,49,50],sq:=[#[100,-30,-30,-8,20,10,49,-44,-41,37,-90,27],#[5,-13,-13,94,91,44,-99,-29,-17,100,39,-2],#[100,-21,-21,-53,16,11,63,-37,-35,-17,-89,44],#[34,-1,-1,74,100,61,-67,-68,-59,82,27,36]],ps:=[(.thin 303,20,0),(.thin 1245,22,0),(.thin 2402,23,0),(.pivot 47 8,1,20),(.pivot 347 5,17,18),(.pivot 1693 6,23,22),(.tangent 298 516 33,24,0),(.tangent 2368 34 31,23,0),(.tangent 290 2112 32,23,0),(.tangent 38 776 32,24,0),(.tangent 322 2080 35,23,0)],ts:=[2839821312,589059072,2647160832,239897088,122720262,1679069196,1237880847,2446626834,1161596949,244609563,62146590,5186555934,93606951,378310707,2091946050,298096143,1575261720,104633883,1546163742,1108907553,1546163751,2030605869,48010800,1292146230,1532794428,59022354,2580323349,2660539422,302816295,1658625075,554474550,1140366396,1185193026,368090181,748724739,369664521,1406968338,6568321572,271360551,1664918067,1039704630,19702332,2752553535,1185194565,156542976,1176545283,1011394581,4421363742,1173399591,1108125768,921742869,1477750302,891858471,2655039027,669298230,2258677308,1170255432,18920475,534034986,640203336,909163086,217102932,779401815,309361115138,786432000005,494281949192,765148004363,579139534862,72422522897,196417683476,786433,168296452,37891080215,666107911,180092938,87155539994,45379485725,72418590752]})) (.split 63 (.split 814 (.leaf {ix:=[3,6,9,10,14,15,21,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,40,41,42,43,44,46,47,49,50,51],sq:=[],ps:=[(.thin 3936,21,0),(.thin 1245,22,0),(.pivot 3776 8,20,24),(.pivot 3280 0,20,25),(.pivot 63 8,24,20),(.pivot 47 8,24,20),(.pivot 814 0,25,20)],ts:=[58212864,43279872,74746383,24414738,23628309,70814232,21247515,124273179,235957275,139233819,3171873,53495844,106982436,10257444,72387108,36203568,99118134,51153462,84970047,33067044,66883638,51942924,123508248,26777115,51156510,80254497,261920295,1611306,142382637,42505782,37787196,826377,23632908,71605269,38575128,42507291,72391716,137665575,7117866,70032429,74751033,254059011,250126854,53518914,55091781,287877147,829476,33859632,12625974,17344584,25995345,139243014,199798299,9481779,91270713,59027010,32288331,6336078,832512,151041051,142390341,41727051,99136593,23639127,219462177,25999908,124303920,257210934,35437137,15776340,164411997,58876231682,78643200005,39440351240,44571033611,11135090702,23539482641,59296972820]}) (.leaf {ix:=[3,6,8,11,15,16,17,19,23,25,26,27,28,29,32,33,34,35,36,38,40,41,43,44,45,46,47,48,49,50,51],sq:=[#[22,22,22,-55,-59,27,100,2,-59,-81,5,7],#[62,-11,-11,39,-72,2,100,-10,-27,-41,-60,91],#[100,20,20,-8,55,22,25,-10,-74,-73,-78,80],#[17,-36,-36,64,-100,26,28,-78,56,58,9,69],#[33,28,28,87,3,-1,-100,2,5,28,-34,-35],#[1,-12,-12,27,-100,13,5,-21,54,31,12,-24],#[100,21,21,-10,58,0,15,60,-87,-94,-100,10]],ps:=[(.pivot 3716 5,18,17),(.pivot 2692 5,18,17),(.pivot 3776 8,20,24),(.pivot 63 8,24,20),(.pivot 47 8,24,20),(.tangent 290 524 32,25,0),(.tangent 808 6 33,25,0),(.tangent 556 258 31,25,0),(.tangent 46 768 31,25,0),(.tangent 1664 29 28,23,0),(.tangent 38 776 30,25,0),(.tangent 1232 13 34,22,0)],ts:=[14336683008,26177992704,13598227974,977561115,66954493467,1410104862,56016010788,19956530727,35605741101,3558635571,8672017977,9518220300,24979473423,23108551698,45803406360,12835390491,31498994724,33339245607,8536753200,1263831555,1164741135,18657348114,22767241749,16225700385,34205108784,6394513971,12269948994,11713941573,3929052699,68478604839,19450861104,32419124790,5752002108,81058371135,24039693339,12148841523,5236890687,22598165019,8806507047,21638717997,20475585075,29354402358,17190658620,20474798655,9072321093,5755938825,23043287067,21084284964,2412816426,11916060717,3748177989,8720789055,1332261888,125088831,15042131010,16294130757,26506736715,2608641102,51332035665,7864320000002,1782575529989,1403814936584,6456745918475,2171005304846,189530113,1104936964,1960432631825,33104855060,66839642135,557187858458,1634465218589,537224282144,68419591,488231927843,7600078858,639369229,11806703632,12884115475]})) (.leaf {ix:=[3,6,9,13,14,15,17,18,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,43,44,46,48,49,50],sq:=[],ps:=[(.thin 1245,22,0),(.pivot 47 8,1,20),(.pivot 47 4,1,24),(.pivot 159 5,21,24)],ts:=[108536832,206062080,29921280,24419328,29924355,73179657,6323724,67665423,69247503,42499605,4760085,18906648,10265112,323240481,58217505,89685537,168337953,77090343,817197,18120243,15770163,31498809,30701628,7111743,11045439,40936002,2402322,56666136,59811867,94414881,48801828,73181229,7907376,46442547,24422454,11053122,58240545,23637567,10269711,39367704,58242078,25211937,61387812,90485805,61387827,2405430,63747138,16561224,5551179,4766286,5554257,48809478,57460242,120374808,107791908,6342192,75548214,72402495,19711554,7128672,45922910210,78643200005,27267170312,21813264395]}))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_30

namespace B2Child30_Chunk_31
open B2Child30_TwelveFastB30 B2Child30_TwelveContextB30 B2Child30_TwelveRawB30 B2Child30_ErdosPhysicalShrink25 B2Child30_TwelvePhysicalB30
def path : List Nat := [347, 1371, 3717, 3280, 3792, 3936]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 363 (.split 1693 (.leaf {ix:=[3,5,9,10,11,19,20,22,24,25,27,29,30,32,34,35,36,37,39,40,41,42,43,44,46,47,48,49],sq:=[#[78,-100,-68,29,28,88,-18,50,8,-64,-22,62],#[18,1,22,44,-60,-59,100,-27,-40,-38,-74,85],#[62,16,-4,-98,-13,-14,71,-20,37,-100,85,-24],#[4,-39,-3,100,-6,-62,7,11,53,-6,69,-21],#[69,22,32,20,100,-58,1,52,-72,-32,-38,-69]],ps:=[(.pivot 47 8,1,20),(.pivot 3716 5,18,17),(.pivot 2692 5,18,17),(.pivot 3792 8,20,1),(.pivot 3936 7,21,0),(.pivot 3936 1,21,23),(.pivot 2912 1,21,23),(.pivot 2400 1,21,23),(.pivot 363 4,22,18),(.pivot 299 2,22,20),(.pivot 363 11,22,23),(.pivot 354 11,22,23),(.pivot 1693 1,23,21),(.pivot 157 1,23,21),(.pivot 1693 11,23,22),(.pivot 1685 11,23,22),(.defect #[2,4,2,4,2,4,3,0,1,3,3,3],0,0)],ts:=[24471429129,2474145801,5403605007,4967920146,26146518552,31406192664,18161097243,1121482782,4228667937,1861503012,9379012644,2276743725,715682349,3566499888,241463865,3643570233,6038257188,25984560,11362401849,25465488411,1377862692,2918482983,3776480313,8462042178,3037235712,8607533580,49935321627,25334155836,4863330882,283938819,4961636373,47279542296,12187373598,11620356138,24137207856,4522020915,25553571894,9720336450,36394537029,7718082054,30478997037,23963407929,20165727810,6670554693,32787176472,5486189604,2873662521,6107470911,826580034,30113307717,21959582238,12445327917,12052898361,1914217029,8022434376,7750051430402,452715872261,147511836680,1435698462731,4941506936846,87114645521,79973056532,3343193997335,1854387781658,5545369534493,2600847015968,6488162304035,12349341734,7864320000041,951355441196,4012896682031,5538054145,2976645124,4223926279,2142240778,7257980941,55417503794]}) (.leaf {ix:=[0,3,9,10,11,13,15,18,19,24,25,26,27,28,29,31,32,33,34,35,36,38,40,41,42,43,44,46,47,48,49],sq:=[#[50,-21,66,100,-59,-35,-93,-26,11,49,67,1],#[8,-34,-100,-55,-32,50,-28,-13,89,16,42,37],#[35,33,88,-6,10,-65,29,36,-48,-46,-100,-57],#[28,-7,-91,-100,42,4,37,29,-31,0,33,59],#[37,28,100,77,53,-32,-11,9,-100,-39,-58,-12],#[89,8,4,36,-58,-61,-90,1,-25,65,100,51],#[55,33,42,16,76,-13,-4,39,-100,-56,-69,-3],#[100,32,34,14,-83,50,-73,-38,54,-33,-50,-20],#[10,-55,-96,65,92,100,-77,-53,-12,56,85,100],#[8,17,75,100,53,-18,-39,12,-81,-11,-24,-23],#[82,-26,27,-25,-36,-98,-32,31,-31,40,100,32],#[10,-100,-100,-57,92,81,2,-6,43,-6,41,63]],ps:=[(.thin 1693,23,0),(.pivot 31 7,0,21),(.pivot 47 8,1,20),(.pivot 3716 5,18,17),(.pivot 3716 4,18,22),(.pivot 3792 8,20,1),(.pivot 3792 2,20,22),(.pivot 3936 7,21,0),(.pivot 363 2,22,20),(.pivot 299 2,22,20),(.tangent 149 10 37,21,0),(.paired 47 2816 #[6,52,33,77,50,100,50,50,50,50,50,50],0,0)],ts:=[179662785024,159095227395,26351012367,93609036312,23636247579,134609662494,59061863460,11473291818,982288941,65513751600,27301022256,6289918518,83955578937,364762137657,17314122300,33373063743,19515345474,179868831774,46692865545,15448708623,62595307026,18625107477,27271927326,199414814241,25192601127,91370853948,9500923455,407651784258,104937593865,376432008222,6450355251,23422344249,58914020418,56377777230,8817517059,237607100934,223434809916,426489193038,266118408228,171675789369,61893814353,20575464963,99019697691,45959130660,46896557625,542541393477,206416424523,114561166926,5043434508,18987660336,13705983027,20011594827,36276581457,420312560727,69405028122626,74465810055173,25436040462344,53463784095755,44210313756686,32001564082193,11174177931284,43663844966423,57010555453466,78643200000029,11806739791904,5866782721,18681692164,61244964871,9396289546,71705296909,22900113424,97136148499,26067075094,6585581593,189345300508,10295181343,55997890595,16720330786]})) (.leaf {ix:=[0,3,6,7,10,14,17,18,19,20,23,24,25,26,27,28,29,30,31,32,33,35,36,37,40,41,42,43,44,45,46,47,48],sq:=[#[100,23,23,-73,15,63,-2,-39,-19,-37,-37,-4],#[15,-6,-6,88,65,80,-100,-18,-29,55,65,-13],#[100,58,58,-42,44,38,-4,-17,-86,-45,-62,-26],#[29,-6,-6,36,90,100,-67,-38,-49,-7,71,55],#[89,16,16,-100,5,40,90,-44,-72,-47,-49,13]],ps:=[(.pivot 47 8,1,20),(.pivot 331 5,17,22),(.pivot 3792 8,20,1),(.pivot 3936 7,21,0),(.tangent 209 14 37,21,0),(.tangent 322 41 34,22,0),(.tangent 298 65 35,22,0),(.tangent 322 41 33,22,0),(.tangent 298 65 33,22,0),(.paired 31 1216 #[98,56,63,30,100,50,50,50,50,50,50,50],0,0),(.paired 47 3840 #[0,42,34,69,50,97,50,50,50,50,50,50],0,0)],ts:=[18921592323,5747283462,563894796,1999139340,5477537295,1995216411,8461260321,8975580708,10143438372,26942410794,2769851946,3825240621,35336787504,2733671481,296521785,3108804153,1558745148,1283490879,10172534847,23231241252,2507185197,6901767225,9740788224,480551436,9543393813,3256656414,4875133479,1274847795,2036900418,17522532936,1023977481,6760212498,1566615573,1199351838,4078479393,25196537892,1063299117,14057515062,7092873291,9156472404,6503052312,34131194907,48804912,7231288383,1784460354,1749070920,1605940305,2896476696,9609460251,5937609267,5938395711,4568431170,13806647880,5451594318,10875617325,1672790082,11322310728,7855718475,2006237265,6765723732,18419859546,11581833309,7864320000002,2362969423877,1225415983112,433128210443,450154463246,51308396561,2064384001,4393795588,5438177287,1488757456916,230211452951,428605450,322437133,217188925466,25747783709,3286499360]}))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B2Child30_Chunk_31

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1.H2 := by
  intro w hprof hsmall
  by_contra bad0
  obtain ⟨nn, atom, alpha, ord, _hall, edit⟩ := hprof
  have pr : B2Child30_TwelveContextB30.Profile w := by
    refine ⟨nn, fun i => (atom i).le, ?_, ord, ?_⟩
    · intro m hm
      have q := alpha m (fun i j hi hj => hm i j hi hj)
      simpa only [B2Child30_HostPhysical29.massEq, B2Child30_HostPhysical29.sites, B2Child30_H14Moment.totalW] using q.le
    · intro C
      unfold B2Child30_H14Moment.totalW B2Child30_H14Moment.qval
      refine lt_of_lt_of_eq (edit C) ?_
      congr 1
  have bad : ¬ B2Child30_ErdosPhysicalShrink25.Sol B2Child30_TwelveRawB30.mat w := by
    intro hsol
    apply bad0
    obtain ⟨x, hbox, hsum, hpay⟩ := hsol
    exact ⟨x, hbox, hsum, hpay⟩
  have h0 : B2Child30_TwelveContextB30.PathSmall w [347, 1371] := by
    intro m hm
    have q := hsmall m hm
    simpa only [B2Child30_TwelvePhysicalB30.TwelveSmallB30, B2Child30_HostPhysical29.massEq, B2Child30_HostPhysical29.sites, B2Child30_H14Moment.totalW] using q
  rcases B2Child30_TwelveContextB30.branch w 378 with hL_1 | hR_1
  · have gL_1 := B2Child30_TwelveContextB30.addPath w [347, 1371] h0 378 hL_1
    rcases B2Child30_TwelveContextB30.branch w 567 with hL_2 | hR_2
    · have gL_2 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378] gL_1 567 hL_2
      rcases B2Child30_TwelveContextB30.branch w 303 with hL_3 | hR_3
      · have gL_3 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 567] gL_2 303 hL_3
        rcases B2Child30_TwelveContextB30.branch w 63 with hL_4 | hR_4
        · have gL_4 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 567, 303] gL_3 63 hL_4
          rcases B2Child30_TwelveContextB30.branch w 1237 with hL_5 | hR_5
          · have gL_5 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 567, 303, 63] gL_4 1237 hL_5
            rcases B2Child30_TwelveContextB30.branch w 1685 with hL_6 | hR_6
            · have gL_6 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 567, 303, 63, 1237] gL_5 1685 hL_6
              rcases B2Child30_TwelveContextB30.branch w 1692 with hL_7 | hR_7
              · have gL_7 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 567, 303, 63, 1237, 1685] gL_6 1692 hL_7
                rcases B2Child30_TwelveContextB30.branch w 355 with hL_8 | hR_8
                · have gL_8 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 567, 303, 63, 1237, 1685, 1692] gL_7 355 hL_8
                  exact B2Child30_Chunk_0.closed w pr bad gL_8
                · have gR_8 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 567, 303, 63, 1237, 1685, 1692] gL_7 3740 hR_8
                  exact B2Child30_Chunk_1.closed w pr bad gR_8
              · have gR_7 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 567, 303, 63, 1237, 1685] gL_6 2403 hR_7
                exact B2Child30_Chunk_2.closed w pr bad gR_7
            · have gR_6 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 567, 303, 63, 1237] gL_5 2410 hR_6
              exact B2Child30_Chunk_3.closed w pr bad gR_6
          · have gR_5 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 567, 303, 63] gL_4 2858 hR_5
            exact B2Child30_Chunk_4.closed w pr bad gR_5
        · have gR_4 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 567, 303] gL_3 4032 hR_4
          exact B2Child30_Chunk_5.closed w pr bad gR_4
      · have gR_3 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 567] gL_2 3792 hR_3
        rcases B2Child30_TwelveContextB30.branch w 151 with hL_9 | hR_9
        · have gL_9 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 567, 3792] gR_3 151 hL_9
          rcases B2Child30_TwelveContextB30.branch w 1693 with hL_10 | hR_10
          · have gL_10 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 567, 3792, 151] gL_9 1693 hL_10
            exact B2Child30_Chunk_6.closed w pr bad gL_10
          · have gR_10 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 567, 3792, 151] gL_9 2402 hR_10
            exact B2Child30_Chunk_7.closed w pr bad gR_10
        · have gR_9 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 567, 3792] gR_3 3944 hR_9
          exact B2Child30_Chunk_8.closed w pr bad gR_9
    · have gR_2 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378] gL_1 3528 hR_2
      rcases B2Child30_TwelveContextB30.branch w 63 with hL_11 | hR_11
      · have gL_11 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 3528] gR_2 63 hL_11
        rcases B2Child30_TwelveContextB30.branch w 215 with hL_12 | hR_12
        · have gL_12 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 3528, 63] gL_11 215 hL_12
          exact B2Child30_Chunk_9.closed w pr bad gL_12
        · have gR_12 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 3528, 63] gL_11 3880 hR_12
          rcases B2Child30_TwelveContextB30.branch w 371 with hL_13 | hR_13
          · have gL_13 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 3528, 63, 3880] gR_12 371 hL_13
            rcases B2Child30_TwelveContextB30.branch w 87 with hL_14 | hR_14
            · have gL_14 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 3528, 63, 3880, 371] gL_13 87 hL_14
              exact B2Child30_Chunk_10.closed w pr bad gL_14
            · have gR_14 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 3528, 63, 3880, 371] gL_13 4008 hR_14
              exact B2Child30_Chunk_11.closed w pr bad gR_14
          · have gR_13 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 3528, 63, 3880] gR_12 3724 hR_13
            rcases B2Child30_TwelveContextB30.branch w 319 with hL_15 | hR_15
            · have gL_15 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 3528, 63, 3880, 3724] gR_13 319 hL_15
              exact B2Child30_Chunk_12.closed w pr bad gL_15
            · have gR_15 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 3528, 63, 3880, 3724] gR_13 3776 hR_15
              rcases B2Child30_TwelveContextB30.branch w 1175 with hL_16 | hR_16
              · have gL_16 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 3528, 63, 3880, 3724, 3776] gR_15 1175 hL_16
                exact B2Child30_Chunk_13.closed w pr bad gL_16
              · have gR_16 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 3528, 63, 3880, 3724, 3776] gR_15 2920 hR_16
                rcases B2Child30_TwelveContextB30.branch w 685 with hL_17 | hR_17
                · have gL_17 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 3528, 63, 3880, 3724, 3776, 2920] gR_16 685 hL_17
                  exact B2Child30_Chunk_14.closed w pr bad gL_17
                · have gR_17 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 3528, 63, 3880, 3724, 3776, 2920] gR_16 3410 hR_17
                  exact B2Child30_Chunk_15.closed w pr bad gR_17
      · have gR_11 := B2Child30_TwelveContextB30.addPath w [347, 1371, 378, 3528] gR_2 4032 hR_11
        exact B2Child30_Chunk_16.closed w pr bad gR_11
  · have gR_1 := B2Child30_TwelveContextB30.addPath w [347, 1371] h0 3717 hR_1
    rcases B2Child30_TwelveContextB30.branch w 815 with hL_18 | hR_18
    · have gL_18 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717] gR_1 815 hL_18
      exact B2Child30_Chunk_17.closed w pr bad gL_18
    · have gR_18 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717] gR_1 3280 hR_18
      rcases B2Child30_TwelveContextB30.branch w 303 with hL_19 | hR_19
      · have gL_19 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280] gR_18 303 hL_19
        rcases B2Child30_TwelveContextB30.branch w 150 with hL_20 | hR_20
        · have gL_20 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303] gL_19 150 hL_20
          rcases B2Child30_TwelveContextB30.branch w 215 with hL_21 | hR_21
          · have gL_21 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303, 150] gL_20 215 hL_21
            exact B2Child30_Chunk_18.closed w pr bad gL_21
          · have gR_21 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303, 150] gL_20 3880 hR_21
            rcases B2Child30_TwelveContextB30.branch w 95 with hL_22 | hR_22
            · have gL_22 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303, 150, 3880] gR_21 95 hL_22
              rcases B2Child30_TwelveContextB30.branch w 814 with hL_23 | hR_23
              · have gL_23 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303, 150, 3880, 95] gL_22 814 hL_23
                exact B2Child30_Chunk_19.closed w pr bad gL_23
              · have gR_23 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303, 150, 3880, 95] gL_22 3281 hR_23
                rcases B2Child30_TwelveContextB30.branch w 558 with hL_24 | hR_24
                · have gL_24 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303, 150, 3880, 95, 3281] gR_23 558 hL_24
                  rcases B2Child30_TwelveContextB30.branch w 1695 with hL_25 | hR_25
                  · have gL_25 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303, 150, 3880, 95, 3281, 558] gL_24 1695 hL_25
                    exact B2Child30_Chunk_20.closed w pr bad gL_25
                  · have gR_25 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303, 150, 3880, 95, 3281, 558] gL_24 2400 hR_25
                    rcases B2Child30_TwelveContextB30.branch w 1725 with hL_26 | hR_26
                    · have gL_26 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303, 150, 3880, 95, 3281, 558, 2400] gR_25 1725 hL_26
                      exact B2Child30_Chunk_21.closed w pr bad gL_26
                    · have gR_26 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303, 150, 3880, 95, 3281, 558, 2400] gR_25 2370 hR_26
                      rcases B2Child30_TwelveContextB30.branch w 1687 with hL_27 | hR_27
                      · have gL_27 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303, 150, 3880, 95, 3281, 558, 2400, 2370] gR_26 1687 hL_27
                        exact B2Child30_Chunk_22.closed w pr bad gL_27
                      · have gR_27 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303, 150, 3880, 95, 3281, 558, 2400, 2370] gR_26 2408 hR_27
                        rcases B2Child30_TwelveContextB30.branch w 1387 with hL_28 | hR_28
                        · have gL_28 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303, 150, 3880, 95, 3281, 558, 2400, 2370, 2408] gR_27 1387 hL_28
                          exact B2Child30_Chunk_23.closed w pr bad gL_28
                        · have gR_28 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303, 150, 3880, 95, 3281, 558, 2400, 2370, 2408] gR_27 2708 hR_28
                          exact B2Child30_Chunk_24.closed w pr bad gR_28
                · have gR_24 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303, 150, 3880, 95, 3281] gR_23 3537 hR_24
                  exact B2Child30_Chunk_25.closed w pr bad gR_24
            · have gR_22 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303, 150, 3880] gR_21 4000 hR_22
              exact B2Child30_Chunk_26.closed w pr bad gR_22
        · have gR_20 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303] gL_19 3945 hR_20
          rcases B2Child30_TwelveContextB30.branch w 54 with hL_29 | hR_29
          · have gL_29 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303, 3945] gR_20 54 hL_29
            rcases B2Child30_TwelveContextB30.branch w 661 with hL_30 | hR_30
            · have gL_30 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303, 3945, 54] gL_29 661 hL_30
              exact B2Child30_Chunk_27.closed w pr bad gL_30
            · have gR_30 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303, 3945, 54] gL_29 3434 hR_30
              exact B2Child30_Chunk_28.closed w pr bad gR_30
          · have gR_29 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 303, 3945] gR_20 4041 hR_29
            exact B2Child30_Chunk_29.closed w pr bad gR_29
      · have gR_19 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280] gR_18 3792 hR_19
        rcases B2Child30_TwelveContextB30.branch w 159 with hL_31 | hR_31
        · have gL_31 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 3792] gR_19 159 hL_31
          exact B2Child30_Chunk_30.closed w pr bad gL_31
        · have gR_31 := B2Child30_TwelveContextB30.addPath w [347, 1371, 3717, 3280, 3792] gR_19 3936 hR_31
          exact B2Child30_Chunk_31.closed w pr bad gR_31
