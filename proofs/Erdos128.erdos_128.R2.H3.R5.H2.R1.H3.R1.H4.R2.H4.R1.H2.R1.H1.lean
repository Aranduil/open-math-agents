import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1
import Mathlib

-- Step Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R2.H4.R1.H2.R1.H1: hypothesis H1 of reduction Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R2.H4.R1.H2.R1
-- Credit: @huurou
-- Adapted packed-radix 12-site verification infrastructure from merged Chvatal-host certificate:
-- Source: proofs/Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R2.H4.R1.H1.R1.H4.lean (@damred, @planet-poler-egion #402645, J. Nunez Gallego-Albertos)
/-
Exact 92-leaf certificate for region H1 (`m = 3748`) of the second weighted 12-site spectral host
(`TwelveRawB30`), combining pivot, thin, tangent, symmetric paired-shore, and C5-edit-defect
physical inequalities with signed 128-bit radix-packed RLT + SOS verification in Lean's kernel.
-/

namespace B1Child30_TwelveRawB30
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
end B1Child30_TwelveRawB30

namespace B1Child30_TwelveRawTermsB30
open B1Child30_TwelveRawB30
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
end B1Child30_TwelveRawTermsB30

namespace B1Child30_ErdosGramLanes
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
end B1Child30_ErdosGramLanes

namespace B1Child30_H14Moment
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
end B1Child30_H14Moment

namespace B1Child30_ErdosPhysicalShrink25
open Finset B1Child30_H14Moment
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
 have mass : totalW (B1Child30_H14Moment.restrict S w)=lval (indicator S) w := (indicatorL S w).symm
 apply scaleDown A w (B1Child30_H14Moment.restrict S w) nn
 · intro i;by_cases mem:i∈S <;> simp [B1Child30_H14Moment.restrict,mem,nn]
 · rw[mass];exact big
 · rw[mass,←maskQ];exact h
end B1Child30_ErdosPhysicalShrink25

namespace B1Child30_ErdosPhysicalTangent25
open Finset B1Child30_H14Moment B1Child30_ErdosPhysicalShrink25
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
end B1Child30_ErdosPhysicalTangent25

namespace B1Child30_ErdosPairedShore25
open Finset B1Child30_H14Moment B1Child30_ErdosPhysicalShrink25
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
end B1Child30_ErdosPairedShore25

namespace B1Child30_ErdosPairedMatrix25
open Finset B1Child30_H14Moment
variable {n:ℕ}
def rest(M L:Finset (Fin n)):=univ\(M∪L)
def cross(A:Mat n)(M L:Finset (Fin n))(t:Vec n):Mat n:=fun i j=> if i∈M ∧ j∈L then (t i)^2*A i j else 0
private theorem crossValue(A:Mat n)(M L:Finset (Fin n))(t:Vec n)(w:Wt n):qval (cross A M L t) w=
 ∑i,B1Child30_H14Moment.restrict M w i*(t i:ℝ)^2*dotA A i (B1Child30_H14Moment.restrict L w):=by
 unfold qval dotA;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _
 by_cases mm:i∈M <;> by_cases ll:j∈L <;> simp [cross,B1Child30_H14Moment.restrict,mm,ll]
 ring
def margin(A:Mat n)(M L:Finset (Fin n))(t:Vec n):Mat n:=fun i j=>
 10000*(masked A L i j+masked A (rest M L) i j)+2*(cross A M L t i j+cross A M (rest M L) (fun k=>100-t k) i j)+(-400)*normMat n i j
def Compatible(A:Mat n)(M L:Finset (Fin n)):Prop:=Disjoint M L ∧ ∀i∈M,∀j∈M,A i j=0
theorem necessary(A:Mat n)(sy:∀i j,A i j=A j i)(an:∀i j,0≤ A i j)(M L:Finset (Fin n))(t:Vec n)(c:Compatible A M L)(w:Wt n)(nn:∀i,0≤ w i)(bad:¬B1Child30_ErdosPhysicalShrink25.Sol A w):0< qval (margin A M L t) w:=by
 let R:=rest M L
 have rn(X:Finset (Fin n))(i):0≤ B1Child30_H14Moment.restrict X w i:=by by_cases h:i∈X <;> simp[B1Child30_H14Moment.restrict,h,nn i]
 have partition(i):w i=B1Child30_H14Moment.restrict L w i+B1Child30_H14Moment.restrict R w i+B1Child30_H14Moment.restrict M w i:=by
  by_cases mm:i∈M
  · have ll:i∉L:=Finset.disjoint_left.mp c.1 mm;simp [B1Child30_H14Moment.restrict,R,rest,mm,ll]
  · by_cases ll:i∈L <;> simp [B1Child30_H14Moment.restrict,R,rest,mm,ll]
 have independent(i j):A i j=0 ∨ B1Child30_H14Moment.restrict M w i=0 ∨ B1Child30_H14Moment.restrict M w j=0:=by
  by_cases mi:i∈M
  · by_cases mj:j∈M
    · exact Or.inl (c.2 i mi j mj)
    · exact Or.inr (Or.inr (by simp[B1Child30_H14Moment.restrict,mj]))
  · exact Or.inr (Or.inl (by simp[B1Child30_H14Moment.restrict,mi]))
 have pp:=B1Child30_ErdosPairedShore25.paired A sy an w (B1Child30_H14Moment.restrict L w) (B1Child30_H14Moment.restrict R w) (B1Child30_H14Moment.restrict M w) (fun i=>(t i:ℝ)/100) (rn _) (rn _) (rn _) partition independent bad
 have total:10000*(∑i,B1Child30_H14Moment.restrict M w i*((t i/100:ℝ)^2*dotA A i (B1Child30_H14Moment.restrict L w)+(1-(t i:ℝ)/100)^2*dotA A i (B1Child30_H14Moment.restrict R w)))=
  (∑i,B1Child30_H14Moment.restrict M w i*(t i:ℝ)^2*dotA A i (B1Child30_H14Moment.restrict L w))+(∑i,B1Child30_H14Moment.restrict M w i*((100-t i:ℤ):ℝ)^2*dotA A i (B1Child30_H14Moment.restrict R w)):=by
  rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;push_cast;ring
 dsimp only [R] at pp total
 push_cast at total
 unfold margin;rw[valAdd,valAdd,valScale,valScale,valScale,valAdd,valAdd,maskQ,maskQ,crossValue,crossValue,valNorm];push_cast;nlinarith only[pp,total]
end B1Child30_ErdosPairedMatrix25

namespace B1Child30_HostPhysical29
open Finset B1Child30_H14Moment B1Child30_ErdosPhysicalShrink25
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
 qval (crossMask A s t) w=2*form A (B1Child30_H14Moment.restrict (sites s) w) (B1Child30_H14Moment.restrict (sites t) w):=by
 have de:crossMask A s t=fun i j=>(if i∈sites s ∧ j∈sites t then A i j else 0)+(if i∈sites t ∧ j∈sites s then A i j else 0):=by
  funext i j
  by_cases a:i∈sites s <;> by_cases b:i∈sites t <;> by_cases c:j∈sites s <;> by_cases d:j∈sites t <;> simp [crossMask,a,b,c,d]
  all_goals exact False.elim (disjoint_left.mp dis a b)
 rw[de,valAdd]
 have h(u v:ℕ):qval (fun i j=> if i∈sites u ∧ j∈sites v then A i j else 0) w=form A (B1Child30_H14Moment.restrict (sites u) w) (B1Child30_H14Moment.restrict (sites v) w):=by
  unfold qval form;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  by_cases a:i∈sites u <;> by_cases b:j∈sites v <;> simp[B1Child30_H14Moment.restrict,a,b]
 rw[h,h,formSwap A sy];ring
theorem indepZero(A:Mat n)(s:ℕ)(w:Wt n)(ind:∀i∈sites s,∀j∈sites s,A i j=0):qval A (B1Child30_H14Moment.restrict (sites s) w)=0:=by
 rw[←maskQ];have e:masked A (sites s)=fun _ _=>0:=by
  funext i j;by_cases a:i∈sites s <;> by_cases b:j∈sites s <;> simp [masked,a,b,ind]
 rw[e];simp[qval]
end B1Child30_HostPhysical29

namespace B1Child30_TwelvePackedB30
open Finset B1Child30_H14Moment B1Child30_ErdosGramLanes B1Child30_TwelveRawB30 B1Child30_TwelveRawTermsB30
lemma encEq {n:ℕ}(b:ℤ)(f:Fin n→ℤ):encFast n b f=enc b f:=by
 induction n with
 | zero=> simp[encFast,enc]
 | succ n ih=> rw[encFast,encSucc,ih];ring
lemma matEq(f:Mat):matFast f=encMat radix f:=by unfold matFast encMat;simp_rw[encEq]
lemma symCodeEq(u v:Row):codeSym (vec u) (vec v)=encMat radix (B1Child30_H14Moment.sym u v):=by
 unfold codeSym vec;simp_rw[encEq];rw[←matSym];congr 1;funext i j;unfold B1Child30_H14Moment.sym;ring
lemma encSum {T:Type}(ls:List T)(f:T→ Mat):encMat radix (qsum ls f)=(ls.map (fun t=> encMat radix (f t))).sum:=by
 induction ls with
 | nil=> simp[qsum,encMat,enc]
 | cons x xs ih=>
  have e:qsum (x::xs) f=fun i j=> f x i j+qsum xs f i j:=by funext i j;simp[qsum]
  rw[e,matAdd,ih];rfl
lemma getMem {α:Type}(ls:List α)(k:ℕ)(v:α)(h:k< ls.length):(ls[k]?.getD v)∈ls:=by rw[List.getElem?_eq_getElem h];simp
lemma getVec(B:List Row)(k:ℕ)(h:k< B.length):(B.map vec)[k]?.getD (0,0)=vec (B1Child30_TwelveRawB30.get B k):=by unfold B1Child30_TwelveRawB30.get;rw[List.getElem?_map,List.getElem?_eq_getElem h];rfl
lemma getPhys(ps:List Phys)(k:ℕ)(h:k< ps.length):(ps.map (fun q=> matFast (pmat q)))[k]?.getD 0=matFast (pmat (ps[k]?.getD (.thin 0))):=by rw[List.getElem?_map,List.getElem?_eq_getElem h];rfl
lemma rawSym(u v:Row):B1Child30_TwelveRawB30.sym u v=B1Child30_H14Moment.sym u v:=rfl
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
lemma bitBound(m:ℕ)(i:Site):0≤ B1Child30_TwelveRawB30.bit m i∧B1Child30_TwelveRawB30.bit m i≤1:=by unfold B1Child30_TwelveRawB30.bit;split <;> norm_num
lemma edgeBound(i j:Site):0≤ B1Child30_TwelveRawB30.mat i j∧B1Child30_TwelveRawB30.mat i j≤1:=by unfold B1Child30_TwelveRawB30.mat;split <;> norm_num
lemma nbrBound(m:ℕ)(i j:Site):0≤ B1Child30_TwelveRawB30.nbr m i j∧B1Child30_TwelveRawB30.nbr m i j≤1:=by unfold B1Child30_TwelveRawB30.nbr;split <;> simp [edgeBound]
lemma maskBound(m:ℕ)(i j:Site):0≤ B1Child30_TwelveRawB30.masked m i j∧B1Child30_TwelveRawB30.masked m i j≤1:=by unfold B1Child30_TwelveRawB30.masked;split <;> simp [edgeBound]
lemma crossBound(a b:ℕ)(i j:Site):0≤ B1Child30_TwelveRawTermsB30.cross a b i j∧B1Child30_TwelveRawTermsB30.cross a b i j≤1:=by unfold B1Child30_TwelveRawTermsB30.cross;split <;> simp [edgeBound]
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
   change -25000≤ B1Child30_TwelveRawB30.badPivot (m,k) i j ∧ B1Child30_TwelveRawB30.badPivot (m,k) i j≤25000
   unfold B1Child30_TwelveRawB30.badPivot B1Child30_TwelveRawB30.sym B1Child30_TwelveRawB30.one
   constructor <;> nlinarith only[a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2,h.1,h.2,u.1,u.2,z.1,z.2]
 | thin m=>
   have a:=bitBound m i;have b:=bitBound m j;have c:=maskBound m i j;have u:=productOne _ _ a b
   change -25000≤ B1Child30_TwelveRawB30.thin m i j∧B1Child30_TwelveRawB30.thin m i j≤25000
   unfold B1Child30_TwelveRawB30.thin B1Child30_TwelveRawB30.sym
   constructor <;> nlinarith only[a.1,a.2,b.1,b.2,c.1,c.2,u.1,u.2]
 | tangent a b t=>
   have ht:t<50:=v
   have htn:0≤(t:ℤ):=by positivity
   have htl:(t:ℤ)<50:=by exact_mod_cast ht
   have ai:=bitBound a i;have aj:=bitBound a j;have bi:=bitBound b i;have bj:=bitBound b j;have c:=crossBound a b i j
   have r:|50-(t:ℤ)|≤50:=abs_le.mpr (by omega)
   have r2:(50-(t:ℤ))^2≤2500:=by have q:=abs_le.mp r;nlinarith only[q.1,q.2,mul_nonneg (by omega:0≤50-(50-(t:ℤ))) (by omega:0≤50+(50-(t:ℤ)))]
   have p1:0≤(50-(t:ℤ))^2*B1Child30_TwelveRawTermsB30.cross a b i j:=mul_nonneg (sq_nonneg _) c.1
   have p2:(50-(t:ℤ))^2*B1Child30_TwelveRawTermsB30.cross a b i j≤2500:=by have q:=mul_le_mul_of_nonneg_left c.2 (sq_nonneg (50-(t:ℤ)));simpa using q.trans (by simpa using r2)
   have x:|50-2*(t:ℤ)+100*B1Child30_TwelveRawB30.bit a i|≤150:=abs_le.mpr (by constructor <;> linarith only[ai.1,ai.2,htn,htl])
   have y:|50-2*(t:ℤ)+100*B1Child30_TwelveRawB30.bit a j|≤150:=abs_le.mpr (by constructor <;> linarith only[aj.1,aj.2,htn,htl])
   have p3:|B1Child30_TwelveRawB30.bit b i*(50-2*(t:ℤ)+100*B1Child30_TwelveRawB30.bit a j)|≤150:=by rw[abs_mul,abs_of_nonneg bi.1];exact (mul_le_mul bi.2 y (abs_nonneg _) (by norm_num:(0:ℤ)≤1)).trans_eq (by ring)
   have p4:|B1Child30_TwelveRawB30.bit b j*(50-2*(t:ℤ)+100*B1Child30_TwelveRawB30.bit a i)|≤150:=by rw[abs_mul,abs_of_nonneg bj.1];exact (mul_le_mul bj.2 x (abs_nonneg _) (by norm_num:(0:ℤ)≤1)).trans_eq (by ring)
   have q3:=abs_le.mp p3;have q4:=abs_le.mp p4
   change -25000≤ tangentMat a b t i j∧tangentMat a b t i j≤25000
   unfold tangentMat B1Child30_TwelveRawB30.sym;constructor <;> linarith only[p1,p2,q3.1,q3.2,q4.1,q4.2]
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
   unfold pairedMat pairedCrossSym B1Child30_TwelveRawB30.masked
   simp only[restBit]
   cases hmi:m.testBit i.val <;> cases hmj:m.testBit j.val <;> cases hli:l.testBit i.val <;> cases hlj:l.testBit j.val
   all_goals simp [hmi,hmj,hli,hlj] at di dj ⊢
   all_goals constructor <;> nlinarith only[e1.1,e1.2,e2.1,e2.2,ti.1,ti.2,tj.1,tj.2,ci.1,ci.2,cj.1,cj.2]
 | defect c=>
   change -25000≤ defectMat c i j∧defectMat c i j≤25000
   unfold defectMat;split <;> norm_num

lemma rowAbs(r:Row)(h:rowOK r)(i:Site):|r i|≤101:=abs_le.mpr (h i)
lemma symBound(a b:Row)(ha:rowOK a)(hb:rowOK b)(i j:Site):|B1Child30_TwelveRawB30.sym a b i j|≤25000:=by
 unfold B1Child30_TwelveRawB30.sym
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
end B1Child30_TwelvePackedB30

namespace B1Child30_TwelvePhysicalB30
open Finset B1Child30_H14Moment B1Child30_HostPhysical29 B1Child30_ErdosPhysicalShrink25 B1Child30_TwelveRawTermsB30
open B1Child30_TwelveRawB30 (Site Row mat adj bit defectLabel colOf row)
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
lemma crossEq(a b:ℕ):B1Child30_TwelveRawTermsB30.cross a b=B1Child30_HostPhysical29.crossMask mat a b:=by
 funext i j;unfold B1Child30_TwelveRawTermsB30.cross B1Child30_HostPhysical29.crossMask B1Child30_HostPhysical29.sites
 simp only[mem_filter,mem_univ,true_and,Bool.or_eq_true,Bool.and_eq_true]
lemma bitEq(a:ℕ):B1Child30_TwelveRawB30.bit a=B1Child30_HostPhysical29.vmask (n:=12) a:=by
 funext i;unfold B1Child30_TwelveRawB30.bit B1Child30_HostPhysical29.vmask B1Child30_H14Moment.indicator B1Child30_HostPhysical29.sites;simp
lemma badPivotEq(m:ℕ)(k:Site):B1Child30_TwelveRawB30.badPivot (m,k)=B1Child30_HostPhysical29.pivotRow mat m k:=by
 funext i j
 unfold B1Child30_TwelveRawB30.badPivot B1Child30_HostPhysical29.pivotRow B1Child30_H14Moment.cand B1Child30_TwelveRawB30.masked B1Child30_TwelveRawB30.nbr B1Child30_TwelveRawB30.sym B1Child30_TwelveRawB30.one B1Child30_TwelveRawB30.bit B1Child30_H14Moment.masked B1Child30_H14Moment.nbrMask B1Child30_H14Moment.indicator B1Child30_H14Moment.sym sites B1Child30_H14Moment.normMat
 simp only[mem_filter,mem_univ,true_and,Bool.and_eq_true]
 by_cases hi:m.testBit i.val=true <;> by_cases hj:m.testBit j.val=true <;> simp[hi,hj] <;> ring
lemma thinEq(m:ℕ):B1Child30_TwelveRawB30.thin m=B1Child30_HostPhysical29.thinRow mat m:=by
 funext i j
 unfold B1Child30_TwelveRawB30.thin B1Child30_HostPhysical29.thinRow B1Child30_TwelveRawB30.masked B1Child30_TwelveRawB30.sym B1Child30_TwelveRawB30.bit B1Child30_H14Moment.masked B1Child30_HostPhysical29.vmask B1Child30_H14Moment.indicator B1Child30_H14Moment.sym sites
 simp only[mem_filter,mem_univ,true_and,Bool.and_eq_true]
 by_cases hi:m.testBit i.val=true <;> by_cases hj:m.testBit j.val=true <;> simp[hi,hj] ;ring
set_option maxHeartbeats 3000000 in
theorem tangentSound(w:Weights)(nn:∀i,0≤ w i)(bad:¬Sol mat w)(a b t:ℕ)(ia:Indep a)(ib:Indep b)(d:disj a b)(ht:t<50)(cov:totalW w≤2*(mass a w+mass b w)):0< qval (tangentMat a b t) w:=by
 let u:=B1Child30_H14Moment.restrict (sites a) w
 let v:=B1Child30_H14Moment.restrict (sites b) w
 have dj:Disjoint (sites a:Finset Site) (sites b):=by
  apply disjoint_left.mpr;intro j hj hk
  exact Bool.noConfusion ((d j (mem_filter.mp hj).2).symm.trans (mem_filter.mp hk).2)
 have un:∀i,0≤ u i:=by intro i;by_cases h:i∈sites a <;> simp[u,B1Child30_H14Moment.restrict,h,nn]
 have vn:∀i,0≤ v i:=by intro i;by_cases h:i∈sites b <;> simp[v,B1Child30_H14Moment.restrict,h,nn]
 have box(i):u i+v i≤ w i:=by
  by_cases h:i∈sites a
  · have no:i∉sites b:=fun q=> disjoint_left.mp dj h q
    simp[u,v,B1Child30_H14Moment.restrict,h,no]
  · by_cases j:i∈sites b <;> simp[u,v,B1Child30_H14Moment.restrict,h,j,nn]
 have um:totalW u=mass a w:=(indicatorL (sites a) w).symm
 have vm:totalW v=mass b w:=(indicatorL (sites b) w).symm
 have za:qval mat u=0:=indepZero mat a w (by intro i hi j hj;exact ia i j (mem_filter.mp hi).2 (mem_filter.mp hj).2)
 have zb:qval mat v=0:=indepZero mat b w (by intro i hi j hj;exact ib i j (mem_filter.mp hi).2 (mem_filter.mp hj).2)
 have bM:totalW w≤2*(totalW u+totalW v):=by rwa[um,vm]
 have z:=B1Child30_ErdosPhysicalTangent25.tangent mat symm w u v nn un vn box za zb bM bad (t:ℝ) (by exact_mod_cast ht)
 have e:tangentMat a b t=(fun i j=>(50-(t:ℤ))^2*crossMask mat a b i j+(-2)*B1Child30_H14Moment.sym (vmask b) (fun k=>50-2*(t:ℤ)+100*vmask a k) i j):=by
  funext i j;unfold tangentMat B1Child30_TwelveRawB30.sym B1Child30_H14Moment.sym;rw[crossEq,bitEq,bitEq];ring
 rw[e,valAdd,valScale,valScale,valSym,crossEval _ symm _ _ dj]
 have l:lval (fun k:Site=>50-2*(t:ℤ)+100*vmask a k) w=(50-2*(t:ℝ))*totalW w+100*mass a w:=by
  have eq:(fun k:Site=>50-2*(t:ℤ)+100*vmask a k)=(fun k:Site=>(50-2*(t:ℤ))*B1Child30_HostPhysical29.one k+100*vmask a k):=by funext k;simp[B1Child30_HostPhysical29.one]
  rw[eq,lAdd,lScale,lScale,lvalOne,show lval (vmask a) w=mass a w from rfl];push_cast;rfl
 rw[show lval (vmask b) w=mass b w from rfl,l]
 push_cast
 change 0<(50-(t:ℝ))^2*(2*form mat u v)+(-2)*(2*mass b w*((50-2*(t:ℝ))*totalW w+100*mass a w))
 rw[um,vm]at z;nlinarith only[z]
lemma sitesRest(m l:ℕ):(sites (4095 ^^^ (m ||| l)):Finset Site)=B1Child30_ErdosPairedMatrix25.rest (sites m) (sites l):=by
 ext i;simp only[sites,B1Child30_ErdosPairedMatrix25.rest,mem_sdiff,mem_union,mem_filter,mem_univ,true_and,B1Child30_TwelvePackedB30.restBit]
 cases m.testBit i.val <;> cases l.testBit i.val <;> simp
lemma maskedSiteEq(s:ℕ):B1Child30_TwelveRawB30.masked s=B1Child30_H14Moment.masked mat (sites s):=by
 funext i j;unfold B1Child30_TwelveRawB30.masked B1Child30_H14Moment.masked sites
 simp only[mem_filter,mem_univ,true_and,Bool.and_eq_true]
lemma pairedCrossQ(m s:ℕ)(tv:Row)(w:Weights):
 qval (pairedCrossSym m s tv) w=2*qval (B1Child30_ErdosPairedMatrix25.cross mat (sites m) (sites s) tv) w:=by
 have e1:(fun i j:Site=> if m.testBit i.val && s.testBit j.val then (tv i)^2*mat i j else 0)=B1Child30_ErdosPairedMatrix25.cross mat (sites m) (sites s) tv:=by
  funext i j;unfold B1Child30_ErdosPairedMatrix25.cross sites;simp only[mem_filter,mem_univ,true_and,Bool.and_eq_true]
 have e2:(fun i j:Site=> if m.testBit j.val && s.testBit i.val then (tv j)^2*mat j i else 0)=fun i j=> B1Child30_ErdosPairedMatrix25.cross mat (sites m) (sites s) tv j i:=by
  funext i j;unfold B1Child30_ErdosPairedMatrix25.cross sites;simp only[mem_filter,mem_univ,true_and,Bool.and_eq_true]
 unfold pairedCrossSym;rw[valAdd,e1,e2,valSwap];ring
theorem pairedSound(w:Weights)(nn:∀i,0≤ w i)(bad:¬Sol mat w)(m l:ℕ)(t:Array Int)(im:Indep m)(hd:m&&&l=0):0< qval (pairedMat m l t) w:=by
 have comp:B1Child30_ErdosPairedMatrix25.Compatible mat (sites m) (sites l):=by
  refine ⟨?_,fun i hi j hj=> im i j (mem_filter.mp hi).2 (mem_filter.mp hj).2⟩
  apply disjoint_left.mpr;intro i hi hl
  have z:=congrArg (fun q:ℕ=> q.testBit i.val) hd
  rw[Nat.testBit_and,(mem_filter.mp hi).2,(mem_filter.mp hl).2,Nat.zero_testBit]at z;contradiction
 have nec:=B1Child30_ErdosPairedMatrix25.necessary mat symm matNonneg (sites m) (sites l) (row t) comp w nn bad
 have eq:qval (pairedMat m l t) w=qval (B1Child30_ErdosPairedMatrix25.margin mat (sites m) (sites l) (row t)) w:=by
  have e1:pairedMat m l t=fun i j=>(10000*(B1Child30_H14Moment.masked mat (sites l) i j+B1Child30_H14Moment.masked mat (B1Child30_ErdosPairedMatrix25.rest (sites m) (sites l)) i j)+(pairedCrossSym m l (row t) i j+pairedCrossSym m (4095 ^^^ (m ||| l)) (fun k=>100-row t k) i j))+(-400)*normMat 12 i j:=by
   funext i j;unfold pairedMat normMat;rw[maskedSiteEq l,maskedSiteEq (4095 ^^^ (m ||| l)),sitesRest m l];ring
  have e2:B1Child30_ErdosPairedMatrix25.margin mat (sites m) (sites l) (row t)=fun i j=>(10000*(B1Child30_H14Moment.masked mat (sites l) i j+B1Child30_H14Moment.masked mat (B1Child30_ErdosPairedMatrix25.rest (sites m) (sites l)) i j)+2*(B1Child30_ErdosPairedMatrix25.cross mat (sites m) (sites l) (row t) i j+B1Child30_ErdosPairedMatrix25.cross mat (sites m) (B1Child30_ErdosPairedMatrix25.rest (sites m) (sites l)) (fun k=>100-row t k) i j))+(-400)*normMat 12 i j:=by
   funext i j;unfold B1Child30_ErdosPairedMatrix25.margin;ring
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
   change 0< qval (B1Child30_TwelveRawB30.badPivot (m,i)) w
   rw[badPivotEq];exact pivotSound mat symm loop w nn bad _ _ (by simp[sites,ni]) l u
 | thin m=>
   have u:=largeSound w nn S h m v
   change 0< qval (B1Child30_TwelveRawB30.thin m) w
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
end B1Child30_TwelvePhysicalB30

namespace B1Child30_TwelveContradictionB30
open Finset B1Child30_H14Moment B1Child30_HostPhysical29 B1Child30_ErdosPhysicalShrink25 B1Child30_TwelvePackedB30 B1Child30_TwelvePhysicalB30 B1Child30_TwelveRawTermsB30
open B1Child30_TwelveRawB30 (Site Row mat)
def good(w:B1Child30_TwelvePhysicalB30.Weights)(B:List Row):Prop:=∀r∈B,0≤ lval r w
lemma get_good(w:B1Child30_TwelvePhysicalB30.Weights)(B:List Row)(h:good w B)(k:ℕ):0≤ lval (B1Child30_TwelveRawB30.get B k) w:=by
 by_cases hk:k< B.length
 · exact h _ (getMem B _ _ hk)
 · unfold B1Child30_TwelveRawB30.get;rw[List.getElem?_eq_none_iff.mpr (by omega)];simp[lval]
lemma sourceGood(w:B1Child30_TwelvePhysicalB30.Weights)(B sq:List Row)(ps:List Phys)(gb:good w B)(pp:∀p∈ps,0< qval (pmat p) w)(q:Term)(v:valid B sq ps q):0≤ qval (source B sq ps q.1 q.2.1 q.2.2.1) w:=by
 rcases v with ⟨z,a,b⟩|⟨z,a⟩|⟨z,a⟩
 · simp only[source,z,if_true,rawSym,valSym]
   exact mul_nonneg (mul_nonneg (by norm_num) (gb _ (getMem B _ _ a))) (gb _ (getMem B _ _ b))
 · simp only[source,z,Nat.one_ne_zero,if_false,if_true,rawSym,valSym];nlinarith only[sq_nonneg (lval (B1Child30_TwelveRawB30.get sq q.2.1) w)]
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
theorem contradiction(w:B1Child30_TwelvePhysicalB30.Weights)(nn:∀i,0≤ w i)(ec:EditCap w)(bad:¬Sol mat w)(S:List ℕ)(ss:∀m∈S,TwelveSmallB30 w m)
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
end B1Child30_TwelveContradictionB30

namespace B1Child30_TwelveContextB30
open Finset B1Child30_H14Moment B1Child30_HostPhysical29 B1Child30_ErdosPhysicalShrink25 B1Child30_TwelvePhysicalB30 B1Child30_TwelveContradictionB30 B1Child30_TwelveRawTermsB30
open B1Child30_TwelveRawB30 (Site Row mat bit)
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
 have e:(fun i:Site=> c+t*bit m i)=(fun i:Site=> c*B1Child30_HostPhysical29.one i+t*bit m i):=by funext i;simp[B1Child30_HostPhysical29.one]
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
def restrictRows(path:List ℕ)(ix:List ℕ):List Row:=ix.map (B1Child30_TwelveRawB30.get (rows path))
set_option maxHeartbeats 1500000 in
theorem leaf(w:Weights)(pr:Profile w)(bad:¬Sol mat w)(path:List ℕ)(h:PathSmall w path)
 (ix:List ℕ)(sq:List Row)(ps:List Phys)(ts:List Term)
 (pv:∀p∈ps,pvalid (masks path) p)(bb:boundOK (restrictRows path ix) sq ps ts)(num:signCheck (restrictRows path ix) sq ps ts=true):False:=by
 have gb:good w (restrictRows path ix):=by
  intro r hr;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hr
  exact get_good w _ (rowsGood w pr path h) i
 exact contradiction w pr.1 pr.2.2.2.2 bad _ (masksGood w pr path h) _ sq ps ts gb pv bb num
end B1Child30_TwelveContextB30

namespace B1Child30_GramBitLanes30
open B1Child30_ErdosGramLanes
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
end B1Child30_GramBitLanes30

namespace B1Child30_GramBitHadamard30
open B1Child30_ErdosGramLanes B1Child30_GramBitLanes30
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
end B1Child30_GramBitHadamard30

namespace B1Child30_TwelveFastB30
open B1Child30_ErdosPhysicalShrink25 B1Child30_TwelvePhysicalB30 B1Child30_TwelveContextB30 B1Child30_TwelveRawTermsB30 B1Child30_TwelvePackedB30
open B1Child30_H14Moment hiding masked
open B1Child30_TwelveRawB30 (Site Row Mat Code mat row radix pad matFast vec codeSym one bit masked nbr adj gRow thin badPivot encFast)
open B1Child30_ErdosGramLanes B1Child30_GramBitLanes30 B1Child30_GramBitHadamard30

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
 unfold B1Child30_TwelveRawB30.get;rw[List.getElem?_map];cases h:(rows path)[k]? <;> simp [h,vec,encFast]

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
lemma crossSymCodeEq(a b:Nat):crossSymCode a b=encMat radix (fun i j=> mat i j*B1Child30_TwelveRawB30.sym (bit a) (bit b) i j):=by
 unfold crossSymCode;rw[outerCodeEq,outerCodeEq,←matAdd];congr 1;funext i j;unfold B1Child30_TwelveRawB30.sym;ring
def crossCode(a b:Nat):Int:=crossSymCode a b-maskedFast (a&&&b)
lemma crossCodeEq(a b:Nat):crossCode a b=encMat radix (cross a b):=by
 unfold crossCode;rw[crossSymCodeEq,maskedFastEq,matEq,maskedEq]
 have e:cross a b=fun i j=> mat i j*B1Child30_TwelveRawB30.sym (bit a) (bit b) i j+(-1)*(mat i j*(bit (a&&&b) i*bit (a&&&b) j)):=by
  funext i j;unfold cross B1Child30_TwelveRawB30.sym bit;rw[Nat.testBit_and,Nat.testBit_and]
  cases a.testBit i.val <;> cases a.testBit j.val <;> cases b.testBit i.val <;> cases b.testBit j.val <;> simp
  ring
 rw[e,matAdd,matMul];ring
def nbrVec(m:Nat)(j:Site):Code:=maskVec (m&&&gRow j)
lemma nbrVecEq(m:Nat)(j:Site):nbrVec m j=vec (nbr m j):=by unfold nbrVec;rw[maskVecEq,nbrEq]
def pivotFast(m:Nat)(j:Site):Int:=25*(2*maskedFast m+codeSym oneVec (nbrVec m j)-2*codeSym (maskVec m) (nbrVec m j))-2*onesCode
lemma pivotFastEq(m:Nat)(j:Site):pivotFast m j=matFast (badPivot (m,j)):=by
 unfold pivotFast;rw[maskedFastEq,oneVecEq,nbrVecEq,maskVecEq,onesCodeEq,matEq,matEq,matEq,symCodeEq,symCodeEq]
 have e:badPivot (m,j)=fun a b=>25*(2*masked m a b+B1Child30_H14Moment.sym one (nbr m j) a b+(-2)*B1Child30_H14Moment.sym (bit m) (nbr m j) a b)+(-2)*1:=by
  funext a b;unfold badPivot B1Child30_H14Moment.sym B1Child30_TwelveRawB30.sym;ring
 rw[e,matAdd,matMul,matAdd,matAdd,matMul,matMul,matMul];ring
def thinFast(m:Nat):Int:=25*maskedFast m-2*codeSym (maskVec m) (maskVec m)
lemma thinFastEq(m:Nat):thinFast m=matFast (thin m):=by
 unfold thinFast;rw[maskedFastEq,maskVecEq,matEq,matEq,symCodeEq]
 have e:thin m=fun i j=>25*masked m i j+(-2)*B1Child30_H14Moment.sym (bit m) (bit m) i j:=by funext i j;unfold thin B1Child30_H14Moment.sym B1Child30_TwelveRawB30.sym;ring
 rw[e,matAdd,matMul,matMul];ring
def tangentCode(a b t:Nat):Int:=(50-(t:Int))^2*crossCode a b-2*codeSym (maskVec b) (add (scale (50-2*(t:Int)) oneVec) (scale 100 (maskVec a)))
lemma tangentCodeEq(a b t:Nat):tangentCode a b t=matFast (tangentMat a b t):=by
 unfold tangentCode;rw[crossCodeEq,maskVecEq,maskVecEq,←constVec,←vecScale,←vecAdd,symCodeEq,matEq]
 have e:tangentMat a b t=fun i j=>(50-(t:Int))^2*cross a b i j+(-2)*B1Child30_H14Moment.sym (bit b) (fun q=>50-2*(t:Int)+100*bit a q) i j:=by funext i j;unfold tangentMat B1Child30_TwelveRawB30.sym B1Child30_H14Moment.sym;ring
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
 · unfold B1Child30_TwelveRawB30.get;rw[List.getElem?_eq_none_iff.mpr (by omega)];intro i;norm_num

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
end B1Child30_TwelveFastB30

namespace B1Child30_Chunk_0
open B1Child30_TwelveFastB30 B1Child30_TwelveContextB30 B1Child30_TwelveRawB30 B1Child30_ErdosPhysicalShrink25 B1Child30_TwelvePhysicalB30
def path : List Nat := [3748, 223]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 1237 (.split 191 (.leaf {ix:=[2,3,4,7,11,16,17,18,19,22,23,25,26,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45],sq:=[#[42,34,0,-100,-14,52,43,-28,-28,-30,-33,15],#[67,15,21,47,-13,-100,-67,-36,-29,17,44,75],#[59,-5,-92,-100,-40,9,34,-25,-3,3,-19,69],#[35,-27,-100,41,-9,-76,-17,64,-41,42,-6,58],#[47,28,67,46,37,-79,-100,-61,-51,-7,98,-11],#[22,62,60,-40,18,76,-55,-100,-36,-32,26,-60]],ps:=[(.pivot 91 8,17,16),(.pivot 95 8,17,16),(.pivot 219 8,17,16),(.pivot 223 5,17,15),(.pivot 223 8,17,16),(.pivot 223 10,17,11),(.pivot 2848 10,11,17),(.pivot 3392 9,13,19),(.pivot 3840 5,15,17),(.thin 347,16,0),(.thin 2858,18,0),(.defect #[0,0,2,2,0,2,3,1,1,4,1,1],0,0),(.paired 2848 15 #[50,50,50,50,50,100,50,50,60,50,50,19],0,0)],ts:=[3623110656,8355866112,2450549760,13011546624,2746255872,935881731,2421460998,4113851913,14040998409,1002722316,13875843084,677930511,1428188178,8130960402,2441129493,5657631768,4647052827,1814324766,5506636830,1069575201,1912631841,25608620577,19285716513,4825568292,7313057316,3063966756,18099764772,290236452,11254672932,1301584935,3873990186,21686681130,12933700650,14192685,3739528752,15637443123,302022195,1141934643,3925908531,13065039411,5077234230,3557064246,1514711094,11398577721,161255481,23618952249,4963212348,9052658751,6808183359,21784995906,42476802117,13867984965,104635464,23022054984,2431687755,3826033227,8014571601,31452606033,2182348801,1492647940,1803288583,346030090,1406926861,1366032400,1412183359490,1324730548229,591609987080,570092421131,1264680173582,3433143730193,5740784517140,612467736599,1066939711514,2684964569117,7864320000032,96153894947,25556680742]}) (.leaf {ix:=[1,2,3,6,7,9,11,12,13,14,17,18,22,23,24,25,26,27,29,31,32,33,34,35,37,38,39,40,41,42,43,44,45],sq:=[#[42,34,0,-100,-14,52,43,-28,-28,-30,-33,15],#[35,-27,-100,41,-9,-76,-17,64,-41,42,-6,58],#[47,28,67,46,37,-79,-100,-61,-51,-7,98,-11],#[8,-23,-55,-100,9,74,69,10,-4,-3,-53,-12],#[22,62,60,-40,18,76,-55,-100,-36,-32,26,-60]],ps:=[(.pivot 91 8,17,16),(.pivot 219 8,17,16),(.pivot 223 5,17,15),(.pivot 223 10,17,11),(.pivot 3840 5,15,17),(.pivot 2848 10,11,17),(.pivot 3904 5,19,17),(.thin 2858,18,0),(.paired 2848 15 #[50,50,50,50,50,100,50,50,64,49,50,40],0,0)],ts:=[151813632,2046312963,2062060035,778604547,732997635,1745926659,396410883,670073862,1697943558,542679558,1976335881,152613897,1450208268,10255887,512799759,104616978,504930834,802991637,439638552,294162456,998026779,605580318,784117278,456956964,441997863,648052266,2485171242,746373162,305158701,1115185197,397969965,158896173,413701677,3092290605,320119341,1144286256,208441392,601665072,449098800,294173232,1366863411,5538870,5541942,720413238,694462518,590655033,11841084,35424831,27568191,125087295,2899614786,1093185093,692107845,551328840,738504264,572570187,1022403150,557624910,1938604110,669298260,469546074,3698637402,411353181,14155777,25952260,579600391,485228554,18874381,1558708226,78603091973,465927143432,564983758859,372748320782,786432000017,106279206932,533259878423,6176636954]})) (.split 1233 (.leaf {ix:=[2,3,6,7,9,11,13,14,17,18,21,22,24,25,26,27,28,29,30,32,33,34,35,37,38,39,40,41,42,43,44,45],sq:=[#[17,-24,84,32,-1,-100,-45,-10,20,12,69,-6],#[100,-91,-39,29,-31,3,18,23,-16,17,-56,61]],ps:=[(.pivot 91 8,17,16),(.pivot 219 8,17,16),(.pivot 223 10,17,11),(.pivot 3840 5,15,17),(.pivot 2848 10,11,17),(.pivot 2858 2,18,19),(.pivot 2858 10,18,17),(.defect #[4,4,1,1,2,1,2,0,3,3,0,0],0,0),(.paired 2848 15 #[50,50,50,50,50,100,50,50,54,50,50,25],0,0)],ts:=[11192535552,261920256,2775338499,1966112259,30026795523,3366755331,17086066179,12236928003,1846577670,2129676297,8202524169,10833908748,10937714703,12069404175,2736823311,2762783247,303582738,1473808914,11093452821,22904088600,389331483,2155653150,24750635550,7321698849,597706785,9030618657,6211272225,2835122721,5097695265,10866150948,5173968420,6373284900,4391480868,4301829156,7493936679,5210926119,908361255,18908223015,39784853031,2243735082,5637978666,9962563629,4304186925,8712136752,7775485491,6978046515,2102172723,17431311411,826583094,1832429625,327189564,4910516799,8020071999,891856959,9681022527,10237022277,17977875531,11065927755,3488660043,7653599313,13175926353,28407542865,14729919057,3050617428,11116260951,2543368791,9094299649,357040132,828066496514,71448133637,7487515262984,7864320000011,552917532686,6794023796753,1737637232660,19805503511,15476195354]}) (.split 559 (.leaf {ix:=[2,3,6,7,11,12,17,20,21,22,24,25,26,27,28,29,34,35,36,37,38,39,40,41,42,43,44,45,46],sq:=[],ps:=[(.pivot 223 5,17,15),(.pivot 223 10,17,11),(.pivot 2848 10,11,17),(.pivot 2862 0,19,10),(.pivot 1232 0,10,19),(.defect #[1,4,0,4,3,4,3,3,2,2,0,2],0,0),(.paired 2848 11 #[50,50,50,50,50,100,50,50,50,46,50,50],0,0),(.paired 2848 11 #[50,50,50,50,50,100,50,50,50,50,50,43],0,0)],ts:=[214946829312,53456953344,478403129856,51890399232,200381328387,211565965827,106400355843,121144326,14444438022,14849452038,1862281737,2085634569,12986374665,283147785,920927244,1984204815,50648618511,213083787282,121147416,340197914139,13046922267,58417758747,14565528606,12877848606,1741178913,52234838049,44810141217,1741194273,73205847585,5966701089,1680634404,283153956,3368312871,212962676778,42765424170,11076132909,53975998512,1518627888,9557545008,472996419120,1518629427,283157043,162041913,44810141244,200381336124,106319348799,106926475839,168152567871,157919517759,43352891967,106683471429,40151112,76649400631298,6100286177285,15236457824264,78643200000011,248288378894,74245472273,44287131668,14460911639]}) (.leaf {ix:=[2,3,5,6,7,8,11,12,16,17,18,21,22,24,25,26,27,28,30,33,34,35,36,37,38,39,40,41,42,43,46],sq:=[],ps:=[(.pivot 215 10,17,18),(.pivot 223 5,17,15),(.pivot 2848 10,11,17),(.pivot 2862 0,19,10),(.pivot 814 0,19,20),(.pivot 3840 5,15,17),(.defect #[4,4,1,1,2,1,2,0,3,3,0,0],0,0),(.paired 2848 15 #[50,50,50,50,50,100,50,50,51,53,50,43],0,0),(.paired 209 46 #[100,50,50,50,60,50,50,50,50,50,50,50],0,0),(.paired 2848 11 #[50,50,50,50,50,100,50,50,50,50,50,43],0,0)],ts:=[8602802688,20643079680,47218985472,3155993088,1920489987,1827698691,8292959235,29245868547,5075675139,14733061635,369644550,177764361,1826133516,5286441999,1559506962,1213484562,1827697170,691304466,22410209301,2466293784,4905019419,1661752350,1605937185,26310887460,3473690148,8654705700,164410404,3667940391,1827697191,1207211559,5760637482,7245428778,3667952682,7058265642,6054784554,2833560618,832088109,9354653229,2012525613,2854792752,2847713331,7970532915,1458874422,7725152316,16195823676,45415706172,2354623548,13676881983,2833552965,1840297029,17487929928,3299125320,7427102283,17809579083,321692235,12973026897,2141500503,384017891330,7864320000005,1784975720456,6945282981899,733513777166,1980345090065,26964394004,4448845847,177733658,6940262429]}))))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B1Child30_Chunk_0

namespace B1Child30_Chunk_1
open B1Child30_TwelveFastB30 B1Child30_TwelveContextB30 B1Child30_TwelveRawB30 B1Child30_ErdosPhysicalShrink25 B1Child30_TwelvePhysicalB30
def path : List Nat := [3748, 3872, 215]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 559 (.split 815 (.leaf {ix:=[1,2,6,9,11,13,16,19,21,22,23,24,25,26,27,28,29,34,35,36,37,38,39,40,41,42,43,44,46],sq:=[#[22,-76,6,32,43,10,-37,75,15,53,17,-100],#[69,-8,-40,65,-65,90,1,46,-100,-5,-74,24],#[29,-56,-2,29,3,71,-7,93,-39,57,-100,-57],#[42,-30,47,42,-43,14,-100,6,-73,-36,32,63]],ps:=[(.pivot 3264 4,12,20),(.pivot 1232 11,10,20),(.pivot 215 3,18,17),(.pivot 3872 3,17,18),(.pivot 815 4,20,12),(.defect #[4,1,1,1,4,3,2,2,3,0,2,0],0,0),(.paired 1232 15 #[50,50,50,50,100,50,58,50,50,50,34,50],0,0),(.defect #[4,1,1,1,4,3,2,2,3,3,2,0],0,0)],ts:=[11050172928,510409731,7640203779,4804340739,30449104899,6931645443,7941425667,3549997059,4223159814,405049350,4496835081,6567521289,2106100236,1108118031,14387022354,2062846485,342133272,23180886555,11157139998,9036142110,6224627745,7431808545,18429276705,7964229153,6651677217,8246565921,6005237793,20198747172,2898820644,15996854820,4577058855,1106551335,4966353450,3713570346,4260914733,1683002925,37680357933,7862776368,6370922544,7306782768,7865134131,8429796915,4426859571,7099157043,9846170163,14637101625,3489437241,3918832185,6288342588,2044761660,16131330111,7441259583,3340012098,13737432642,8124668994,13922247237,13809002565,453026376,4688750667,3528761937,8618551377,9910659156,3501195265,1728577540,6465257479,2259419146,5258127605762,4583052017669,7582527258632,7864320000011,5674251583502,19251068945,19564068884,33338425367]}) (.split 814 (.split 303 (.leaf {ix:=[2,4,5,7,10,11,24,25,26,27,28,29,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48],sq:=[#[18,19,8,96,-13,-59,-100,-51,24,65,37,-33],#[23,-6,-11,-32,-7,34,65,100,-61,-34,-74,-25],#[49,33,11,-38,-51,-26,-22,-16,-83,-43,97,100],#[49,98,-10,32,-100,6,-43,-99,76,18,-30,-19],#[36,44,57,17,-52,46,-23,28,7,44,-100,-58],#[0,48,10,-61,-83,46,9,-73,22,-44,23,100],#[65,-6,100,34,-29,30,-59,35,-78,-23,6,12],#[62,15,22,-10,-63,6,-99,-94,-8,-21,94,100],#[73,53,100,-71,-76,58,56,6,20,-57,-72,-15],#[1,25,48,1,2,-83,-5,-2,87,44,7,-100],#[57,42,18,57,-61,25,29,100,-69,-17,-95,-78]],ps:=[(.pivot 3280 8,20,19),(.pivot 3280 9,20,22),(.pivot 215 3,18,17),(.pivot 3872 3,17,18),(.pivot 814 0,21,20),(.pivot 303 9,22,20),(.defect #[4,1,1,1,4,3,2,2,3,3,2,0],0,0),(.paired 808 23 #[50,50,50,100,50,76,50,50,50,30,50,50],0,0),(.paired 322 61 #[50,100,50,50,50,50,43,50,50,50,50,50],0,0)],ts:=[432863984640,2425304408064,526585457664,345463879680,93207171072,220494308355,97180225542,574969898505,18514192908,464636628492,1606144238607,403277629458,768429808146,314564173842,304913084946,391608565266,879206633490,284941655058,823855194642,1780655084565,310685492757,46103824917,212269036056,297296491035,48220093470,134391811614,398163475998,978351327774,18912940062,137975586849,638040173601,254895224865,235226551332,689023772196,68473087527,164303761959,809312487975,56478431274,31657852458,97635569706,1075132009005,373149427248,58368225840,78824898096,166329616944,329647954992,1982447253555,367243330611,1602911239734,625701061686,6607638582,395548597302,966788416569,499839699513,177337308729,339803146812,55681781829,407442596424,69871337473,589245972484,280037425159,584991375370,449327923213,211226198032,371153436691,251927986198,135768834073,20234895388,262020268063,239942617792514,331505633329157,786432000000008,591911311638539,375632387112974,282337233862673,1086675222548,207440314391,199417135130]}) (.split 63 (.leaf {ix:=[2,5,6,11,12,19,20,24,25,26,27,28,29,33,34,35,36,37,38,39,40,41,42,43,44,45,47,48],sq:=[#[5,37,12,9,10,-31,-18,-100,-5,-66,100,80],#[4,-11,-21,6,12,0,10,30,67,43,-97,-100],#[12,25,8,34,10,12,-38,-46,-91,-25,100,96],#[1,-9,-6,-20,-16,-30,-4,68,12,100,-60,-68],#[12,3,28,-8,7,-3,36,-56,-43,-100,95,94],#[45,-18,48,-17,46,-7,78,100,-71,-84,-58,-58]],ps:=[(.pivot 3776 8,22,23),(.pivot 63 8,23,22),(.pivot 3280 8,20,19),(.pivot 3792 0,22,21),(.pivot 215 3,18,17),(.pivot 3872 3,17,18),(.pivot 814 0,21,20),(.pivot 302 0,21,22),(.defect #[0,2,0,2,0,2,1,3,4,1,1,1],0,0)],ts:=[24024737280,62160384,499396611,1990480899,210011139,55085571,731401734,5837710854,7823457798,5494838790,2243730438,4164985350,169878537,3932957193,93600777,61360137,45643785,9467916,986989071,1020043791,427837461,3725357589,3742652952,5311586328,2021944344,12180288024,40138776,500975643,996429342,1320450078,5925017118,283941918,4569997854,6224627745,5619867681,11364756513,172265505,1016090148,6463710756,9456087588,1594129956,6946593828,29134887,415262250,13406250,115634733,5486174256,1648395312,13330059312,3543704112,862751283,14640255027,14049639990,2591327286,3454837302,13361508921,15635085369,7951647801,12484643385,589077561,23628348,64524348,11010049,113246212,3932946439,3262119946,1452539917,5976096784,2852118331394,267241390085,10151264264,728435785739,7864320000014,1218327085073,5315432546324,2738243764247,36752326682]}) (.leaf {ix:=[2,3,6,7,9,18,20,21,22,24,25,26,27,28,29,30,32,33,34,35,36,37,39,40,41,42,43,44,47,48,49],sq:=[#[41,69,-46,38,62,-55,97,-23,28,-100,-47,-89],#[4,-11,-21,6,12,0,10,30,67,43,-97,-100],#[22,-51,24,-30,52,-27,37,100,-81,-8,-2,-16]],ps:=[(.pivot 31 5,0,23),(.pivot 47 4,1,23),(.pivot 47 8,1,22),(.pivot 3280 0,20,21),(.pivot 215 3,18,17),(.pivot 814 0,21,20),(.pivot 302 0,21,22),(.pivot 4032 4,23,1)],ts:=[21265920,64524288,48798720,29142528,27563523,49559046,68445702,11037702,39353862,189566982,89693190,42510342,8695305,22061580,25998351,20468754,5551122,33074709,13409304,45646875,25987611,83401755,27569691,36194334,97537566,25204254,59022366,55071777,65312289,17346081,75532836,67679268,22826535,37777959,59014695,87335463,11054631,40154151,812586,78670890,82604586,60587562,81039402,35432490,45659181,27571248,2388531,7111731,20487219,11039286,5549622,7113273,9478713,91272249,33862716,27563583,45657663,11056191,42502722,88906818,44084802,72390216,24420936,32289864,11838033,28356183,42467329,25165828,176947207,13565952002,12946243589,10406068232,2036072459,78643200014,8648392721,46946058260,17454071831]}))) (.split 303 (.leaf {ix:=[2,4,5,6,11,16,17,18,22,24,25,26,27,28,29,33,34,35,36,37,38,39,40,41,42,43,44,45,47,48],sq:=[#[63,32,-55,-14,53,-65,100,71,-3,-49,-76,-86],#[16,34,100,52,-5,47,-26,15,-61,0,-52,-56],#[72,-25,15,-12,38,-33,48,100,-69,12,-53,-63],#[6,76,48,7,-43,-96,-73,-23,25,-33,100,8],#[43,-100,24,47,75,-47,-35,5,-16,42,44,-45]],ps:=[(.pivot 3280 8,20,19),(.pivot 3280 9,20,22),(.pivot 3281 8,21,19),(.pivot 215 3,18,17),(.pivot 3872 3,17,18),(.pivot 302 9,22,21),(.pivot 303 9,22,20),(.thin 347,16,0),(.thin 814,21,0),(.paired 209 46 #[100,50,50,50,71,50,35,25,50,50,50,50],0,0)],ts:=[95181312,1324386816,679521792,462443523,731418630,38568969,168337929,1238644236,395592204,1311015948,90482700,706249743,812424210,209230869,199786008,46424091,863531547,14188059,456950811,77107227,705471003,1523344926,394821150,2060491806,384589857,424704033,799833633,38568993,589863969,583577121,32285220,361798695,825785898,827360298,257207850,106985517,1321245741,519874605,743204400,914652720,416056368,1905564720,583575600,207645747,285516339,88117305,1638173244,206083644,207654975,1069585983,1233166911,608736834,1012964418,744006210,419205189,801414213,472687176,228108360,1081384014,22064718,496281681,1807265361,518258689,1199308804,559153159,353894410,544210957,120430264322,297006268421,94925488136,473068732427,786432000014,425466003473,72387133460,294764937239,634215727130,1822162973]}) (.leaf {ix:=[0,2,3,5,7,11,13,14,16,17,19,20,22,24,25,27,29,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48],sq:=[#[63,32,-55,-14,53,-65,100,71,-3,-49,-76,-86],#[16,34,100,52,-5,47,-26,15,-61,0,-52,-56],#[72,-25,15,-12,38,-33,48,100,-69,12,-53,-63]],ps:=[(.pivot 47 8,1,22),(.pivot 558 8,19,21),(.pivot 3280 8,20,19),(.pivot 3792 8,22,1),(.pivot 215 3,18,17),(.pivot 3872 3,17,18),(.thin 3880,18,0),(.thin 814,21,0),(.defect #[0,2,0,2,0,2,1,3,4,1,1,1],0,0)],ts:=[2441121792,2414384643,4525963782,6333950985,974426124,3838594575,1119115791,2644021263,869045775,3612916239,6363840018,109349394,13076047893,312256536,11283769371,2402592798,6225444897,14115703332,1541439015,11246799399,3638071335,2341248039,1613803047,16053457962,528511530,4714692138,20893960746,20760274986,792766509,1999154733,3909402669,907571760,2573243952,556836912,904441392,3491796531,4445737014,7818750006,72382521,2345958969,3910179897,3088353855,3924335679,946913343,4629763650,2066784834,502565445,7866719301,2515843653,847822917,1558746696,1433705544,5723693640,7690561608,567853128,16427036235,3927490635,690527310,1191492174,3896033358,1279567956,640201812,909949527,2644820061,4277403649,12932874244,2586574855,3456201129986,3373440172037,630867886088,796962324491,2331466530830,6324118880273,35668623380,7864320000023,42106355738]})))) (.split 814 (.split 319 (.leaf {ix:=[2,4,7,8,11,18,21,24,25,26,28,29,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47],sq:=[#[6,16,2,29,-14,31,28,10,51,37,-100,-92],#[18,-15,12,-17,10,2,54,100,-69,-40,-17,-16],#[18,-12,-19,-38,-16,-9,6,42,-100,-77,90,100],#[25,30,3,34,50,15,-65,-95,22,-85,100,99]],ps:=[(.pivot 215 3,18,17),(.pivot 319 9,21,12),(.pivot 814 0,20,19),(.pivot 3280 0,19,20),(.pivot 3520 9,19,21),(.pivot 3536 0,19,20),(.pivot 3712 6,14,21),(.pivot 3872 3,17,18),(.defect #[0,0,2,2,0,2,3,1,1,4,1,1],0,0)],ts:=[2272028160,18210648576,191135232,6733444611,13957618179,2020374531,12432731142,9617316870,8760107526,4484250633,17776536585,1197769737,11010089481,1878010380,99104268,11819532,66091020,94404108,1389640719,1917359631,3918810642,2461562898,357848085,6276541461,1598042136,226507800,2352241176,1218994200,1731755544,264282648,1183595547,6672900123,5551449627,242253339,3671889435,6637504542,44848158,47212065,61364772,3741871140,202933284,297308196,4390689828,12534981156,36198951,91256871,338992167,138436650,210789933,28340781,13793255472,3189007920,365729331,1178901555,144732726,30036229686,5432706102,2006217273,10706516025,15599700537,13836524601,7099949625,379092540,388531260,181705791,444334081,4356833284,780926983,4577034250,7864320000002,1862249742341,5455527542792,1643915771915,2936835145742,1650712903697,524505317396,474224787479,56723767322]}) (.leaf {ix:=[2,4,5,7,11,12,18,24,25,26,27,28,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47],sq:=[#[2,12,-55,-31,51,-67,100,76,-49,-80,23,0],#[6,16,2,29,-14,31,28,10,51,37,-100,-92],#[18,-15,12,-17,10,2,54,100,-69,-40,-17,-16],#[18,-12,-19,-38,-16,-9,6,42,-100,-77,90,100],#[37,-22,54,1,62,-12,16,100,-98,12,-54,-73],#[43,5,15,-6,-18,40,8,84,-100,15,-66,-51]],ps:=[(.pivot 3280 0,19,20),(.pivot 215 3,18,17),(.pivot 3872 3,17,18),(.pivot 814 0,20,19),(.paired 209 46 #[100,50,50,50,70,50,47,28,50,50,50,50],0,0)],ts:=[19671552,12599808,302802432,6320640,28343808,103064064,117978627,11043846,4730889,3959817,6305292,7100940,817164,1603599,24419343,12619794,20485650,147861525,27542037,125064213,47213589,22840341,57451029,33043992,103045656,3958296,26769432,37781016,90478104,9477144,72393240,16551963,143955483,11040798,7898145,71603745,25979940,78670887,17329194,815658,3184170,4758573,93622320,25990704,118785075,69242931,5545011,209223222,122718774,129005625,46433337,19696185,10263609,21270588,60593724,3966015,11833407,14195775,7901250,63739458,37003842,18914373,69247560,71606859,30670849,51118084,101449735,97517578,54263821,81002512,23639359490,70092324869,28740157448,78643200011,268173326]})) (.split 111 (.leaf {ix:=[2,4,5,6,11,21,24,25,26,27,28,29,30,33,34,35,37,38,39,40,41,42,43,44,45,46,47],sq:=[#[16,-11,14,100,50,-31,-7,43,-44,10,-34,-89],#[100,-1,-45,57,49,-69,-8,-23,-31,36,-40,-94],#[13,1,-77,11,-18,-9,-35,-100,66,12,44,47],#[15,-3,61,87,36,-23,-18,16,-43,32,-44,-100],#[37,8,-26,-75,-15,28,74,100,-38,-14,-78,-39]],ps:=[(.pivot 215 3,18,17),(.pivot 3872 3,17,18),(.thin 347,16,0),(.thin 814,20,0),(.paired 2848 15 #[50,50,50,50,50,100,50,50,62,45,50,6],0,0),(.tangent 808 6 36,20,0),(.paired 209 46 #[100,50,50,50,74,50,45,23,50,50,50,50],0,0)],ts:=[456936960,1164736512,322472448,974426112,866688000,873738243,884757507,781745670,1180463625,497851401,1565795340,309093900,385379340,986214924,329550348,368087052,504927756,367274511,171452946,73158162,279209490,759725586,478972434,118004754,1017666069,383018517,83389461,1005092373,489982485,265044504,326398488,180128280,1839501336,401109531,268988958,1351125534,146299425,504913953,563112993,519074337,950836257,151818276,246961191,701529639,2359331367,237525546,1290562602,1565035050,166752813,423132717,307527216,957118515,1536721971,674009139,932746803,783318582,65307705,526159929,435715644,372805695,567055935,1292932677,1321245765,32283720,235929601,184025092,1843396615,114032650,495452173,599843143682,786432000005,420818190344,626351407115,1267728398,85061271569,3185836052]}) (.split 1235 (.leaf {ix:=[4,5,8,10,11,16,20,21,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,44,45,46,47,48],sq:=[#[64,65,58,40,-24,26,34,-11,-46,-48,-93,-100],#[64,-29,-6,-71,28,-2,47,100,-77,11,-47,-41],#[38,-18,-16,-25,100,-62,-1,-3,-10,64,-33,-75]],ps:=[(.pivot 47 9,1,19),(.pivot 215 3,18,17),(.pivot 3872 3,17,18),(.pivot 3536 9,19,1),(.thin 347,16,0),(.thin 814,20,0),(.defect #[0,0,2,2,0,2,3,1,1,4,1,1],0,0),(.defect #[4,4,1,1,2,1,2,0,3,3,0,0],0,0)],ts:=[4633669632,1869373440,2011720704,3703349760,3874795008,780951555,11872023555,5212515846,750277641,261927945,8143515660,6170380812,664570383,379095570,15666525717,6053191701,12658454037,17222874648,1307071512,2555939352,8723140632,720410136,14979216408,19348600347,169105947,23076301851,20061126171,17439949851,503354907,7302852123,847801374,21060690462,8256784929,10605075492,3577509927,5968267815,1220567082,3354954282,2840632362,17657802282,2192607792,3706490928,3419446320,14700816432,6665837619,455374902,4593584694,5281717302,1731761721,4684022844,6098032188,10962112575,1753784895,412921407,472691775,14654407746,3896030274,1129353285,5718187077,4547194437,2000723016,788829771,9414417483,7372843083,2150934606,4558990932,1869395028,22432186369,5496373252,749469703,1139845103618,3853935968261,7540068581384,4470295756811,5948013281294,7864320000017,44549799956,21777088535]}) (.split 63 (.split 95 (.leaf {ix:=[2,4,8,11,13,18,23,24,25,26,28,29,30,33,34,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50],sq:=[#[32,0,17,10,-5,9,-62,98,-78,-63,100,91],#[3,49,-22,2,-16,-8,-25,-100,48,-34,38,69],#[8,24,1,16,34,17,6,-54,18,-100,64,77],#[44,53,-35,-28,-3,-48,-100,-55,20,60,30,15],#[100,-48,-12,-58,-3,-8,15,3,0,22,-31,-27]],ps:=[(.pivot 63 9,23,19),(.pivot 91 8,24,16),(.pivot 215 3,18,17),(.pivot 2856 10,22,18),(.pivot 812 1,22,20),(.pivot 3872 3,17,18),(.pivot 3968 6,21,23),(.thin 347,16,0),(.defect #[0,0,2,2,0,2,3,1,1,4,1,1],0,0)],ts:=[5802315264,1290565632,10071871488,1815877635,12928955907,1093157379,2960148483,9168245763,16410508803,3462672390,6575384073,13879766025,2650305033,809280009,17004277257,2327874063,574894098,7906013205,10937710104,6561217560,9311376408,12479912472,1682204184,14166028824,3256650264,21740951064,8517888024,5178685467,12654512667,33400590363,1923652635,681878043,4222382622,1060148766,5999709735,2620420647,2846922279,740849706,7006358058,4905799722,11875949610,9814706733,10232303661,3284172336,12299827251,12431957043,6627293241,3149694009,3644362809,53515833,8251284537,1167103548,3245637183,14532512319,6642241599,7239932991,6191620671,3133969989,13714632261,11864938056,5015903307,21982391886,28311553,7877689348,1498152967,940572682,3177185293,827670134786,1719257530373,3405946552328,4887797563403,7864320000014,221142319121,4649912107028,5037008879639,98357477402]}) (.leaf {ix:=[4,7,11,17,18,21,24,25,26,28,31,33,34,36,37,38,39,40,41,42,44,45,46,48,50],sq:=[#[61,1,-29,-36,5,-25,-5,-100,50,-1,7,5],#[8,24,1,16,34,17,6,-54,18,-100,64,77],#[52,91,-29,-3,29,-24,-100,-74,13,-55,100,89],#[100,-48,-12,-58,-3,-8,15,3,0,22,-31,-27]],ps:=[(.pivot 63 6,23,21),(.pivot 215 3,18,17),(.pivot 2856 10,22,18),(.pivot 2860 1,22,20),(.pivot 2860 10,22,18),(.pivot 812 1,22,20),(.pivot 3520 9,19,23),(.pivot 3536 9,19,1),(.pivot 3872 3,17,18),(.pivot 3968 6,21,23),(.pivot 4000 3,24,18),(.defect #[0,0,2,2,0,2,3,1,1,4,1,1],0,0)],ts:=[120307588608,9253168128,53672424960,34953790464,166674835971,100443907587,288843141123,18035254278,16648788486,7149479430,13726414854,172263942,36484950537,14242294284,6116894220,244554430476,247378513932,76988571663,69143918607,14503391250,53248550418,168127394322,109752101397,18900338709,217160635413,232816928277,119348949525,133692684309,105332376597,35351726613,329770619928,407963199000,9945246744,160300038168,7191166488,5096901144,44303663646,107595724830,37778657310,151798703649,39430943265,18135155745,6042971172,122683424295,100365261354,131198903850,74456272938,33029385261,19487023152,307992749616,196721275440,245601168435,45923730483,45097972278,49987224630,74940708921,11605412409,96600625209,202679288892,54130934847,65833832514,322277474305,8925216772,2928672775,56995872778,10647662493698,78643200000005,168530804744,46874492939,23578931625998,50372730421265,277920350228,4065256538135,4626021089306,45133380452381,2083141189664,118541254691]})) (.leaf {ix:=[0,1,2,3,7,11,17,19,20,25,26,28,29,33,34,35,37,39,40,41,42,43,44,45,46,47,48,49],sq:=[#[28,-100,34,29,17,28,26,93,-42,53,-74,-23]],ps:=[(.pivot 31 5,0,23),(.pivot 47 4,1,23),(.pivot 47 9,1,19),(.pivot 215 3,18,17),(.pivot 215 10,18,22),(.pivot 2860 1,22,20),(.pivot 812 1,22,20),(.pivot 4032 4,23,1),(.thin 347,16,0)],ts:=[5532672,6329856,3973635,18117126,20482566,19676169,19688460,10262028,7093263,5526543,2386959,3176463,1609743,11810322,827925,4749336,22061592,806427,9458715,4741659,12613659,68451867,22055451,1609755,3174942,46431774,14977566,15768606,817185,809508,1602084,13404708,6328356,14962215,817191,1611303,2399271,3973671,2393130,33071658,8681517,826413,34644525,817200,6332976,3178035,11051571,33062454,7111734,3967542,21272118,2399286,27555897,32282169,3176508,818748,11045436,7905852,21265983,38573631,1614399,3179586,3967554,25202757,3184197,8689227,1612875,3187275,1572865,2240544770,6882852869,3367501832,6352797707,4131127310,1323565073,7864320020,80216087,6414925850]}))))))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B1Child30_Chunk_1

namespace B1Child30_Chunk_2
open B1Child30_TwelveFastB30 B1Child30_TwelveContextB30 B1Child30_TwelveRawB30 B1Child30_ErdosPhysicalShrink25 B1Child30_TwelvePhysicalB30
def path : List Nat := [3748, 3872, 3880, 814]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 213 (.split 95 (.split 127 (.split 319 (.leaf {ix:=[2,3,5,14,21,24,26,27,28,29,30,31,32,33,36,37,38,39,41,42,44,45,46,48,49],sq:=[],ps:=[(.pivot 213 1,20,18),(.pivot 3712 6,14,23),(.pivot 3712 8,14,22),(.pivot 3840 7,15,22),(.thin 3281,19,0)],ts:=[16538112,7901187,66868230,81039369,136851468,7901199,21256722,35426322,39358485,15740952,59007000,33842712,74746395,28334622,812574,18123294,91263006,8686113,25989156,812583,821799,110923815,66875946,15751725,20473389,49575981,253263408,820272,237534771,7899702,23629878,147884607,61377093,13526630402,21915500549,28923396104,23505666059,78643200014]}) (.split 191 (.leaf {ix:=[12,13,16,24,26,27,28,29,31,32,36,37,38,39,42,43,44,45,48,49,50],sq:=[],ps:=[(.pivot 213 1,20,18),(.pivot 3392 9,13,24),(.pivot 3712 8,14,22),(.pivot 3776 8,23,22),(.pivot 3840 6,15,24),(.pivot 3840 7,15,22),(.thin 3281,19,0)],ts:=[26764800,4747779,26764806,61367817,815625,18905097,52718604,26769423,124265490,157306386,82601490,157314069,3174936,164395035,25967646,40923678,46416417,56649249,51147297,51930660,252470823,815658,18905130,61367853,52718640,815664,21261363,33057846,4749372,41942777858,42598662149,26651394056,3713531915,6116868110,20534525969,78643200020]}) (.split 354 (.split 1695 (.leaf {ix:=[0,5,7,9,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,34,35,36,37,41,42,44,45,47,48,49,51,52],sq:=[],ps:=[(.pivot 213 1,20,18),(.pivot 352 11,25,26),(.pivot 3880 1,18,20),(.thin 3281,19,0)],ts:=[33862656,81845760,829443,2411526,110157318,117224457,18923529,119592969,65326092,29128719,39361551,66103311,25998351,58248207,37019151,11042322,35429394,84977682,830994,10254357,11051541,73181205,7122453,121162773,88137237,52721688,52723224,29924376,82618392,18920472,95210520,52730907,12627483,98360859,33859614,22832673,94402593,24410148,18905127,36994599,145529895,119579175,88120362,7905834,21276714,9483306,87350826,103054893,22848045,1615917,22064685,95990829,52721712,43309104,34655286,25983033,18132537,18911292,5555772,7125570,838722,1629762,67673157,113298504,129031752,843339,24430164,92852820,6261571586,50977308677,25824067592,78643200011]}) (.split 330 (.split 362 (.split 559 (.split 645 (.split 1183 (.leaf {ix:=[2,3,10,11,12,13,14,15,16,18,21,23,24,26,27,28,29,30,32,33,34,35,36,37,38,39,42,43,44,45,47,48,49,50,53,54,56,57],sq:=[#[46,-76,-40,100,47,40,-21,18,-6,40,36,-29]],ps:=[(.pivot 87 7,21,18),(.pivot 213 1,20,18),(.pivot 3776 8,23,22),(.pivot 3872 6,17,31),(.pivot 3872 7,17,21),(.pivot 3880 1,18,20),(.pivot 3880 6,18,31),(.pivot 3880 7,18,21),(.pivot 3904 7,24,22),(.thin 3281,19,0)],ts:=[1611264,65324544,9469443,11033094,140805126,11049990,91273734,25984521,18132492,14203404,15776271,3979794,34650645,18132504,14203416,47242779,63748638,41725473,22854180,9487911,1617450,128997933,811053,200572461,98348589,15785517,121944624,25999923,48815667,101506614,32300601,24436284,7904319,105423423,233614911,55884351,55870530,3185730,1622082,835653,3190344,62959179,22863435,41725521,3975252,10268244,10277466,112516698,25216611,83415651,11853411,59825766,24436332,3145729,755761154,33792196613,19438239752,29639049227,29700390926,30670865,1549271060,559153175,35389466,78643200029]}) (.split 671 (.leaf {ix:=[2,3,4,6,9,11,12,14,15,16,17,19,20,22,23,24,25,27,28,29,30,31,32,33,34,35,36,37,40,41,42,43,44,45,46,48,50,53,54,57,58],sq:=[],ps:=[(.pivot 63 8,22,23),(.pivot 87 7,21,18),(.pivot 95 7,21,17),(.pivot 123 8,22,16),(.pivot 213 1,20,18),(.pivot 3872 6,17,32),(.pivot 3872 7,17,21),(.pivot 3880 1,18,20),(.pivot 3904 5,24,32),(.pivot 3904 7,24,22),(.defect #[2,4,2,4,0,4,3,0,1,4,3,3],0,0),(.defect #[2,4,2,4,0,4,0,0,1,1,3,3],0,0)],ts:=[2362492416,1156899840,69256707,69259779,416080899,657497094,915457545,2188694025,169110540,373599756,4205892108,2833575948,207667215,563122194,339784722,395621397,153415701,658305048,563122203,972877851,320910366,451439649,905229345,1302349860,1922867748,236777508,245403687,245403690,1296101421,1314952752,657510960,397962291,2564600883,2063659059,2038459446,1972409910,1429773366,383038518,1328314425,2938149945,1674358329,2090388537,1972431417,2029842489,670086204,552923199,902860866,664581186,739292229,1017684552,1366874184,563142216,360247368,1654699083,1717607502,562340430,393277524,1328332893,691324509,541907037,138461280,207678048,786432000002,27723300869,360056881160,2578710539,713223831566,430315143185,74383884308,10994319383,667822325786,706499837981,7090470944,6059458595]}) (.leaf {ix:=[6,19,29,39,45,48,50],sq:=[],ps:=[(.pivot 213 1,20,18),(.pivot 3776 8,23,22)],ts:=[791040,792576,794112,787971,794118,795654,157286402,157286405]}))) (.leaf {ix:=[2,3,4,5,7,12,14,15,16,17,19,22,23,25,27,28,29,30,31,35,37,38,39,40,41,42,45,46,47,48,49,50,55,56],sq:=[],ps:=[(.pivot 213 1,20,18),(.pivot 213 9,20,30),(.pivot 3712 8,14,22),(.thin 3281,19,0),(.defect #[0,2,0,2,0,2,1,3,4,1,1,1],0,0),(.defect #[2,4,2,4,0,4,3,0,1,3,3,3],0,0)],ts:=[508866048,37008384,3096230400,129781251,172250115,191135235,1669628931,1540649478,379098630,293360649,1605139977,443581449,685819404,1607511567,136092690,791201298,533250069,445957653,2223283224,39370776,180928539,575714334,497075745,497075748,129798183,976786983,2484378663,660645927,974436903,172265514,1164745770,325625898,132954666,2371920429,165981744,1277998128,243841584,466403376,626835507,1317324339,870630966,510445116,191139903,1414043199,281590335,1669632066,2994773058,1226090562,93634629,786432000002,512032505861,637547839496,681886875659,23659020302,8218214417]})) (.leaf {ix:=[2,3,4,6,12,13,14,16,19,21,22,23,24,25,26,27,28,29,30,32,35,36,38,39,41,42,44,45,48,49,50,55],sq:=[],ps:=[(.pivot 127 8,22,14),(.pivot 213 1,20,18),(.pivot 814 0,19,29),(.pivot 3712 8,14,22),(.pivot 3776 8,23,22),(.pivot 3840 7,15,22),(.pivot 3904 7,24,22),(.thin 3281,19,0),(.defect #[0,2,0,2,0,2,1,3,4,1,1,1],0,0)],ts:=[612672000,2863444992,157329411,18894342,494690310,1452566022,1966110726,1620088326,1160810505,880057353,2478090249,502571532,18921996,193505295,140032530,1058578965,678715416,1808054811,213957150,213957153,560759844,157329444,708618279,2570104359,69249066,140009517,1199350317,1270112304,2163508272,449094195,420788790,2400825,2169027135,2158789698,560764482,2590548546,1331477058,915442245,2673123909,1212721221,1257552453,492176670722,600771133445,84072726536,62077009931,246964027406,397697089553,20142096404,786432000023,15457320986]})) (.leaf {ix:=[2,4,15,16,17,19,21,22,23,25,26,27,28,29,30,32,33,34,35,36,37,38,41,44,45,48,49,50,54],sq:=[],ps:=[(.pivot 87 7,21,18),(.pivot 213 1,20,18),(.pivot 330 5,27,28),(.pivot 810 6,19,28),(.pivot 814 6,19,28),(.pivot 3776 8,23,22),(.pivot 3904 7,24,22),(.thin 3281,19,0)],ts:=[202917888,219434496,85754880,61377024,12625923,4756998,86550534,74749449,4757004,73181196,22058511,37005330,11048469,11048472,74749467,4757022,59807265,55068708,57446436,140812836,84191268,38570535,64525863,313826343,66103338,63739437,18917421,12607536,105418800,141600816,12625971,12625974,49574457,13406265,92052537,3182652,86549052,73176639,324053055,12622914,140021829,33856584,2555904002,39321605,29687808008,7392460811,19739443214,12425625617,33108787220,78643200023]})) (.leaf {ix:=[2,4,5,12,13,14,15,16,19,20,21,22,23,24,26,27,28,29,30,31,32,33,37,40,42,44,45,46,47,48,49,50,53],sq:=[],ps:=[(.pivot 63 8,22,23),(.pivot 74 8,21,27),(.pivot 87 7,21,18),(.pivot 106 8,22,27),(.pivot 213 1,20,18),(.pivot 266 6,5,27),(.pivot 298 6,5,27),(.pivot 322 3,6,27),(.pivot 810 6,19,27),(.pivot 814 6,19,27),(.pivot 3732 8,27,22),(.pivot 3776 8,23,22),(.pivot 3904 7,24,22),(.thin 3281,19,0)],ts:=[3170304,8692224,804867,2374662,817158,2402313,16559628,1618956,3979788,835599,2408466,4763157,7899672,6336027,6326817,6326820,5540391,11048487,8690727,3188775,2403879,1617450,1620522,3194922,3976749,832557,4743216,7116339,17346099,6337587,12630579,3190326,3194934,14204985,835644,7110207,7116351,4758591,5551170,7125570,2396229,38535170,2543321093,2735210504,3369861131,2346713102,815530001,348389396,574881815,544997402,1384120349,217841696,2582642723,1819803686,7864320041]}))) (.leaf {ix:=[2,3,4,9,13,16,17,21,22,23,25,26,27,28,29,31,32,33,36,37,40,42,43,44,45,48,49,50,51],sq:=[],ps:=[(.pivot 87 7,21,18),(.pivot 95 7,21,17),(.pivot 98 8,22,25),(.pivot 213 1,20,18),(.pivot 290 6,5,25),(.pivot 298 6,5,25),(.pivot 322 5,6,25),(.pivot 810 6,19,25),(.pivot 814 6,19,25),(.pivot 3776 8,23,22),(.pivot 3904 7,24,22),(.thin 3281,19,0),(.thin 354,25,0)],ts:=[3165696,101460483,44863491,1612803,3187203,829446,9469449,59808777,101481996,117216780,34644492,44083212,27557391,32282127,48004626,81827349,93628437,22844952,22844955,27557406,32282142,14197281,62946852,45651492,111693351,50368551,21265962,104630826,295736874,114072618,9478698,12615213,88909869,7116336,37005360,88900659,123506739,18917427,35429430,38575161,38576697,829500,11042367,11043906,12874678274,1107296261,17374642184,32300335115,13002866702,24247271441,22188392468,7276068887,14312275994,8845000733,33870053408,78643200035,2128871462]})))) (.split 1233 (.split 63 (.leaf {ix:=[0,2,4,6,9,11,13,19,23,24,25,26,28,29,30,34,35,36,37,38,39,40,41,42,44,45,47,48,49],sq:=[#[42,14,100,4,-16,-41,-91,47,-57,1,12,5],#[27,-100,-86,21,45,68,-8,-17,37,21,17,20],#[59,-76,-9,47,-9,13,-43,100,-13,-6,-59,-17],#[10,-100,1,52,81,-20,-22,33,19,-5,57,-20],#[72,-39,-2,14,-16,17,-18,100,-53,-28,-31,-27],#[19,100,-2,-66,-91,32,16,-19,-32,9,-80,11]],ps:=[(.pivot 63 6,24,22),(.pivot 95 5,21,22),(.pivot 91 8,21,16),(.pivot 213 1,20,18),(.pivot 1233 11,23,19),(.pivot 3880 1,18,20),(.pivot 814 11,19,23),(.pivot 3968 5,22,21),(.pivot 3968 6,22,24),(.pivot 87 7,21,18),(.thin 4032,24,0),(.defect #[2,4,2,4,2,1,3,0,1,3,3,3],0,0),(.defect #[2,4,2,4,2,1,2,0,1,3,3,3],0,0)],ts:=[14899756032,79108018176,29975660547,35169260547,12799208451,29685462534,35593145862,337007370246,12917177862,25717154310,98804990985,108249257481,115819448844,12103999503,17072693775,27518854674,2114754069,138450456,22653192219,15662602779,1095525915,64313656347,25338877467,16161988638,68253679134,56266099230,15959087649,42534979620,1164728868,8398333479,138399476775,42590831655,24269326887,178730866215,193924733991,11684834352,4668294192,16831254576,1725474864,2815458867,31792329270,6867159606,10854366777,72057656889,63162327609,37925715516,12999762492,75292248639,28519993407,19154377791,2618861631,3075770946,85393973826,26385615429,115902027333,94260994629,61013008968,33726964299,57535406670,13182173185,54248865796,4224712711,2038431754,90292617229,14029160464,8007579598850,47430129156101,4215602675720,39042356871179,78643200000014,5235526336529,398209056788,2540673171479,11807248613402,36639888900125,53106550505504,10207887395,59062616102]}) (.leaf {ix:=[0,2,3,6,9,13,16,22,24,25,26,27,28,29,30,34,35,37,38,40,41,42,43,44,45,46,47,48,50],sq:=[],ps:=[(.pivot 47 4,1,24),(.pivot 95 5,21,22),(.pivot 95 7,21,17),(.pivot 213 1,20,18),(.pivot 1233 11,23,19),(.pivot 3880 7,18,21),(.pivot 814 11,19,23),(.pivot 87 7,21,18),(.pivot 4032 4,24,1),(.pivot 4032 5,24,0),(.defect #[4,1,1,1,4,3,2,2,3,0,2,0],0,0),(.defect #[2,4,2,4,2,1,2,0,1,3,3,3],0,0),(.defect #[2,4,2,4,2,1,2,0,1,3,0,3],0,0),(.defect #[3,1,4,1,3,4,3,0,4,2,0,2],0,0)],ts:=[8673792,2146215936,621295107,2635364355,2581871622,2165862918,2842195977,47222793,4286069772,11030028,390885900,2183167500,387734031,2260240914,49574421,1112844309,2234265624,3074978328,2209119768,4286091288,286279707,4112272923,4470104091,309096987,3284958747,383007774,1327520286,1097091105,49574433,1416396321,2315274276,1327520295,1416390183,1116762663,262699047,1427410983,1263836199,2059708455,790396458,652764717,299659821,1980268077,1629522477,652775469,326412333,2018804784,263490096,3104090160,1662560310,681082425,390893625,1171029564,1319674428,1545371199,2183172159,898930239,314615871,51161157,857253969,687999811586,510934646789,763588509704,682469621771,420505976846,70837075985,786432000020,89011519511,228712513562,446808981533,9555935264,332660771,14164426790,3542089769]})) (.leaf {ix:=[2,3,4,6,11,13,15,17,19,20,21,22,24,25,26,27,28,29,34,35,36,37,38,39,41,42,44,45,47,48,49],sq:=[#[11,-74,-15,-51,-42,-19,-33,100,-1,16,8,50],#[32,-21,-65,44,-25,66,34,80,-100,-25,-23,5],#[14,72,-25,-70,4,10,100,-41,3,-53,-41,-30],#[15,95,26,38,67,-47,28,-100,24,-45,-14,-66],#[35,18,100,45,62,-46,-14,5,-59,-39,-13,-24]],ps:=[(.pivot 95 5,21,22),(.pivot 209 10,4,23),(.pivot 1232 0,10,23),(.pivot 213 1,20,18),(.pivot 3872 7,17,21),(.pivot 3968 5,22,21),(.pivot 87 7,21,18),(.thin 215,18,0),(.paired 2848 15 #[50,50,50,50,50,100,50,50,56,29,50,29],0,0)],ts:=[125074944,8687616,4760064,31500288,22826499,19699203,8693763,93603846,148657158,3955206,23617542,59813382,18915849,49557516,79475727,19706898,98350101,7902747,12629022,62155809,4757025,114857508,16559652,29930532,10248231,50359335,59798055,106205223,114857511,29139495,51949095,42513447,25973802,11048493,45649968,9480240,111705651,81039411,40935987,110143539,5537334,57444918,108566070,22066233,74746428,42501183,132945471,32283711,18918975,19702338,5551170,831045,77116485,173059656,143172171,88911435,826446,80257614,73969233,13413975,29884417,30670852,20447239,92012554,93585421,28905308162,36827824133,23496228872,29220667403,11436294158,11050156049,20670578708,78643200023,180092954]}))) (.leaf {ix:=[4,5,9,10,11,12,18,19,21,22,23,24,25,26,28,29,30,34,35,36,37,39,40,41,42,44,45,47],sq:=[#[87,-96,-11,87,-64,30,32,100,-45,-13,-55,-50],#[17,-67,15,25,17,0,44,100,-18,14,-54,-67],#[17,48,-95,-80,52,89,65,-93,69,89,-100,-97],#[23,-67,11,12,20,5,56,100,-25,26,-75,-72]],ps:=[(.pivot 31 6,0,21),(.pivot 213 1,20,18),(.pivot 4000 6,21,0),(.thin 347,16,0),(.thin 215,18,0),(.thin 3281,19,0),(.defect #[0,0,2,2,0,2,3,1,1,4,1,1],0,0),(.paired 808 23 #[50,50,50,100,50,69,50,50,30,50,50,50],0,0)],ts:=[5275402752,5236870656,11538557952,4086317571,126633987,1935435267,581202438,453789705,115625484,834438159,1774207506,55867410,12873146898,9235106325,286291992,1476960792,390104091,713323038,2318420001,2485154337,6400803873,19718244897,4717842465,19804757025,2180795940,188772900,1145865252,1377082404,5678856231,5329683495,2957022759,259557930,383814189,1911851568,83397171,102266934,219452982,532454454,1761636921,6637516857,3124529721,5375304249,1270121532,523800636,6015456828,14588353596,478192188,1540654143,114069567,267426879,553683522,4873557570,2207556162,16295699013,929599560,3319567944,4938832968,4260930120,7264312395,1493475915,165190734,10442285646,803733505,128974852,1185153031,2389180426,1962016505858,2822239420421,344914919432,4420101734411,7313355964430,7864320000017,18341953556,7010254871]})) (.leaf {ix:=[3,12,13,14,15,16,17,18,19,20,21,24,26,27,28,29,30,31,32,33,36,37,38,41,42,45,46],sq:=[],ps:=[(.pivot 149 6,3,20),(.thin 347,16,0),(.thin 3281,19,0)],ts:=[15767040,44058627,118000131,18892806,24411654,15745545,49563657,10255881,138447369,44866569,5521932,29902860,202939404,44058639,118000143,5521938,33835026,10258962,37002258,20465685,41702421,33848853,43272216,138447384,5521947,29116446,10258974,160452129,5532705,5535777,5525028,5538852,340555815,52726311,335844903,5535786,44080173,136879152,100703283,10259001,151813692,15765564,95198268,136091199,80256066,13406280,76545785858,68157702149,78643200008]}))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B1Child30_Chunk_2

namespace B1Child30_Chunk_3
open B1Child30_TwelveFastB30 B1Child30_TwelveContextB30 B1Child30_TwelveRawB30 B1Child30_ErdosPhysicalShrink25 B1Child30_TwelvePhysicalB30
def path : List Nat := [3748, 3872, 3880, 3281, 95, 213, 1237]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 303 (.split 363 (.split 810 (.split 159 (.leaf {ix:=[0,2,3,5,6,10,23,24,25,27,28,29,30,32,34,35,36,38,39,40,41,42,45,46,48,49,50,51,52],sq:=[#[36,-20,14,4,27,-13,1,51,-100,35,-19,39],#[13,-63,100,47,28,-73,-98,46,6,83,-15,-81],#[6,96,29,45,-95,96,-99,-100,100,13,-71,-33],#[100,-38,-18,59,-10,20,-52,19,-11,60,-48,25],#[74,74,-58,-100,-53,52,42,16,-57,-28,-9,44],#[64,-10,12,64,-9,100,-27,25,-13,-9,-88,-17],#[58,-22,-11,77,2,2,-12,-46,-33,27,100,-1],#[5,100,39,-47,-43,-59,5,-54,-30,-31,37,58],#[14,25,11,16,92,88,-1,-100,-85,75,-12,-1],#[12,-47,35,18,-6,100,-18,1,58,-44,-38,-38]],ps:=[(.pivot 91 8,20,16),(.pivot 87 7,20,18),(.pivot 213 1,21,18),(.pivot 302 9,23,19),(.pivot 331 4,24,16),(.pivot 363 4,24,16),(.pivot 151 6,26,18),(.pivot 2856 1,18,22),(.pivot 810 2,25,19),(.pivot 3281 2,19,25),(.pivot 1237 11,22,25),(.pivot 3716 4,16,24),(.pivot 3872 6,17,26),(.pivot 3872 7,17,20),(.pivot 3880 1,18,21)],ts:=[2441117184,18008537091,6087002118,8608313862,1792310790,18929453574,12900670470,7319359497,8014557708,2789505036,8731000335,1181262351,13407125010,4510198293,2386046997,15461285397,1442347035,20253802011,6127918107,2445846558,5627736609,6676061217,7930417188,8523382311,2868154407,2828052519,4724914218,12973022250,1018452525,1774219821,1470658605,280005165,19638033453,1627164720,6622574643,3980175411,22427497014,5778734646,10972334646,7195104825,5186560569,19819702329,3948707388,4807500348,3489441852,7060618815,5681220162,2359336002,4320695877,41948325957,22199445576,6918285390,3014436948,6809714689,806879236,10055319559,2469396490,733741069,4315152400,4651745299,976748566,2459959321,5720506396,3262620106754,3495372521477,6037675180040,2678157213707,4519929053198,5408597213201,2182792347668,2725730844695,11610882074,1519985098781,1964084822048,1671287537699,1829136236582,7864320000041,549505990700]}) (.split 221 (.split 127 (.leaf {ix:=[0,2,3,5,6,10,13,19,24,27,29,30,32,34,35,36,38,39,40,42,45,46,48,49,50,51,52,53,54],sq:=[#[14,66,-31,19,-6,-72,30,-52,-92,58,-5,100],#[24,-44,34,-31,-1,62,-100,-96,39,97,55,82],#[7,-30,33,-3,6,-3,-93,-45,-16,100,49,71],#[3,92,-3,-74,17,-10,100,-52,-5,-68,9,-33],#[13,31,-22,-30,-31,-35,45,32,-39,3,-100,9],#[0,39,-18,-61,13,24,46,-100,27,10,3,35],#[20,-1,-25,-1,28,43,-18,-64,46,0,100,-17],#[25,51,-53,-1,28,-100,74,-1,-97,-13,83,53]],ps:=[(.pivot 91 8,20,16),(.pivot 95 7,20,17),(.pivot 213 1,21,18),(.pivot 363 4,24,16),(.pivot 810 2,25,19),(.pivot 810 11,25,22),(.pivot 3281 2,19,25),(.pivot 1237 1,22,18),(.pivot 1237 11,22,25),(.pivot 3712 8,14,28),(.pivot 3716 4,16,24),(.pivot 3848 7,18,28),(.pivot 3872 7,17,20),(.pivot 3880 1,18,21),(.pivot 3880 7,18,20),(.pivot 3936 1,26,27),(.pivot 3936 7,26,0),(.defect #[2,4,2,4,2,1,2,0,1,3,3,3],0,0),(.defect #[3,0,3,2,3,2,3,1,2,4,4,4],0,0),(.paired 1232 15 #[50,50,50,50,100,50,50,50,50,50,8,50],0,0)],ts:=[6083874816,139335330819,24061710342,98231657481,36986711052,215680591884,13126359567,465095127567,69036968463,48581091858,18713971221,44041019925,81182605848,192324323352,97377610776,179908145688,36592714776,104913997848,230146220568,188632836120,103809053211,143939904027,210187364379,125534235678,132697066014,13926961182,70020013086,366202103838,13806630945,17838667812,70555559463,10821332010,170035278378,39261866538,317706768426,38768778282,18435566640,314148155952,276299541555,84403852854,42101675577,5420908092,153525719100,24487959612,1929159228,99906791484,230341252677,23567007745,34095759364,113073979399,22451847178,7114850317,66580906000,887095315,55702978582,8040863760386,37618002690053,33179241283592,78643200000011,6626499624974,7699975372817,5564519940116,16527786246167,64896649396250,51895674077213,67157306376224,967135985699,9595394457638,3392633831465,21353204809772,68859212070959,22409804513330,331002937397,225592737848,51898220603]}) (.leaf {ix:=[6,10,11,12,13,16,19,22,24,27,29,32,34,35,38,39,40,41,42,44,45,46,48,49,50,51,52,53,54],sq:=[#[13,72,-11,11,-24,-100,-24,-27,-49,22,33,82],#[91,-82,-1,100,65,48,-70,-67,26,16,61,72],#[98,-59,-40,95,12,46,-42,-7,-40,100,-39,4],#[12,-28,0,-1,-9,100,44,31,-2,-61,-30,-24]],ps:=[(.pivot 31 7,0,26),(.pivot 91 8,20,16),(.pivot 95 7,20,17),(.pivot 87 7,20,18),(.pivot 213 1,21,18),(.pivot 302 9,23,19),(.pivot 363 4,24,16),(.pivot 810 2,25,19),(.pivot 1237 1,22,18),(.pivot 1237 11,22,25),(.pivot 3716 4,16,24),(.pivot 3872 7,17,20),(.pivot 3936 1,26,27),(.pivot 3936 7,26,0),(.pivot 3968 5,28,20),(.defect #[2,4,2,4,2,1,3,0,1,3,3,3],0,0),(.defect #[3,0,3,2,3,2,3,1,2,4,4,4],0,0)],ts:=[182832095232,25411226112,1679069184,179485057536,187797629955,4462227462,3165413385,42998194188,60848627727,14063013903,49938456594,8471470101,132606615576,297586682904,206269349400,43676894232,28560890904,110218486296,75280444443,68141223963,146103378459,28770852894,74700842526,249512102430,178138684446,30795131937,56656951329,16367255076,47125400100,21477494820,207529221156,11157938724,180188900391,114942577191,178774118439,236500589607,311990185002,96984394797,53451452976,34523609136,55041627696,230878390320,218039872563,175289439795,73342691379,104570325558,36154679862,31322843190,18824856636,47756120124,153109699644,152140816956,164591609922,86165460549,282525739086,108139161681,38741213185,43654840324,16669999111,99759685642,3567491481602,54921832955909,71592633434120,43255504306187,34513418453006,27469234569233,78643200000020,805151440919,8985520373786,44009124003869,36375017816096,46984634302499,25898204528678,11612456484905,20168754069548,81774772271,83703103538]})) (.leaf {ix:=[4,5,10,16,19,20,24,25,27,28,30,32,33,35,36,38,39,40,41,42,43,44,45,46,48,49,50,51,52,53],sq:=[#[49,-67,5,49,-11,80,-93,-36,17,100,29,60],#[66,23,35,66,49,-59,13,69,-100,-82,-33,-13],#[21,-26,30,21,100,-8,30,-21,-13,-27,100,-60],#[35,7,-2,35,5,100,-19,-62,61,-17,-28,-26],#[63,57,-13,63,-2,-62,-22,12,-100,1,47,47]],ps:=[(.pivot 91 8,20,16),(.pivot 87 7,20,18),(.pivot 213 1,21,18),(.pivot 302 9,23,19),(.pivot 331 4,24,16),(.pivot 363 4,24,16),(.pivot 810 2,25,19),(.pivot 3281 2,19,25),(.pivot 3281 9,19,23),(.pivot 3280 9,19,23),(.pivot 1237 1,22,18),(.pivot 1237 11,22,25),(.pivot 3716 4,16,24),(.pivot 3748 4,16,24),(.pivot 3872 7,17,20),(.pivot 3880 7,18,20),(.pivot 3936 7,26,0)],ts:=[544255488,83371011,76302339,336634371,287063046,94393350,2015654406,22851078,131360265,870607884,312239631,983835666,420751890,592206354,313812498,306737682,257195538,519080466,427863573,847801368,1336177176,1196984856,1329896472,1694014491,928034337,212362788,149460516,386164263,44075559,38573607,651992103,2299554861,1167094317,308316717,175411248,173042739,1332246579,572554803,386175027,1768724019,102279219,246984243,261920310,1006674486,659854905,537168447,1417979967,81037890,1395173442,1856810565,1579193931,2013309003,1076670027,33861198,2269687380,850177623,419168257,31457284,3932167,817102858,289406989,373652717570,354286043141,786432000008,128501415947,61686939662,325498699793,52522647572,30059790359,72239284250,58512900125,10378543136,2425356323,240685940774,5862850601,183464362028,85030600751,136769175602]}))) (.split 315 (.leaf {ix:=[0,2,3,8,10,13,18,19,20,21,22,24,26,27,28,30,32,33,34,35,38,39,40,41,42,44,46,48,49,50,51,52],sq:=[#[22,39,-31,-17,41,-100,47,9,-67,-20,84,-6],#[46,-89,-100,62,69,85,16,-49,90,-22,38,1],#[69,-38,35,-50,3,10,7,32,-22,25,-100,16],#[54,-100,7,77,54,76,-30,9,88,-52,9,-52],#[15,-27,-85,44,9,28,11,-21,38,-13,100,18],#[51,81,-32,63,52,-20,78,-11,-23,-100,-38,-97]],ps:=[(.pivot 91 8,20,16),(.pivot 95 7,20,17),(.pivot 87 7,20,18),(.pivot 213 1,21,18),(.pivot 283 6,26,16),(.pivot 298 9,5,25),(.pivot 302 9,23,19),(.pivot 331 4,24,16),(.pivot 363 4,24,16),(.pivot 363 9,24,25),(.pivot 2856 1,18,22),(.pivot 3716 4,16,24),(.pivot 3744 8,16,20),(.pivot 3748 8,16,20),(.pivot 3880 7,18,20)],ts:=[99924480,259568643,8678406,366521862,316978182,16561161,261132300,9484812,832527,4764690,22066197,158106648,21278232,4764699,44086302,160449057,811041,163614753,11051553,22038564,92046375,18914346,37790250,85767210,66083373,36209712,8687664,122724912,161249331,97546806,23639094,29130297,104632377,92051001,6339129,85756476,823356,26783292,173847612,29916735,15762495,26783295,22057026,40937538,101497410,59816517,54300744,13409352,176994894,23637585,27568212,64532055,215530071,27525121,26738692,70778887,29884426,21233677,54263824,36930846722,52901707781,17380147208,44993347595,7107772430,34421342225,31749046292,32248430615,5804654618,21714173981,10543693856,78643200035,21140865062,6010699817,55245275180]}) (.leaf {ix:=[2,3,6,10,11,19,20,24,26,27,28,29,30,32,33,34,35,38,39,40,42,43,44,46,49,50,51,52],sq:=[#[54,-100,7,77,54,76,-30,9,88,-52,9,-52],#[15,-27,-85,44,9,28,11,-21,38,-13,100,18],#[51,81,-32,63,52,-20,78,-11,-23,-100,-38,-97]],ps:=[(.pivot 91 8,20,16),(.pivot 95 7,20,17),(.pivot 95 8,20,16),(.pivot 213 1,21,18),(.pivot 298 9,5,25),(.pivot 302 9,23,19),(.pivot 303 4,23,26),(.pivot 303 9,23,19),(.pivot 331 4,24,16),(.pivot 363 4,24,16),(.pivot 2856 1,18,22),(.pivot 1237 1,22,18),(.pivot 3285 1,25,9),(.pivot 3285 9,25,5),(.pivot 3716 4,16,24),(.pivot 3744 8,16,20),(.pivot 3880 1,18,21),(.pivot 3880 7,18,20),(.defect #[2,4,2,4,2,1,2,0,1,3,3,3],0,0),(.defect #[3,1,4,1,3,4,3,0,4,2,0,2],0,0)],ts:=[2378995200,222878014464,31709736963,26549962755,18734407683,57407205891,303147554307,235127479299,83972104707,17875628550,158457438726,77799389193,1725439500,30520653324,745566732,15848976399,34779204111,31828498962,148115827221,25894866453,68032688661,22142029845,11441054229,23791167000,24797813784,13763375643,154234288155,11082441243,40509127710,24223699998,83029162014,55608646686,120398823969,5459441697,63187488801,76982278692,85512709674,120354858,106229689389,724343853,77808033840,2351457840,42422529072,64864942128,82607664,99735344688,5052079152,61869421107,46934295603,13942691379,90885626931,136521490995,9888625206,743216700,36430675969,1138753540,105895428103,8250695614466,78643200000005,5294294827016,2564229169163,42305291550734,5895927889937,16342429728788,2938109975,126259298330,28773595742237,21049320407072,4749045006371,40946368550,11575318806569,41647456911404,30933436858415,7414933094450,23798354018357,63199248440,197912690747]}))) (.split 1235 (.leaf {ix:=[4,5,10,19,25,27,30,31,32,33,35,36,37,38,39,40,41,42,44,45,46,48,49,50,51],sq:=[#[59,-18,-32,-5,-78,53,12,100,-44,-36,-47,-15],#[100,58,-77,63,10,-14,23,-86,-4,-23,-42,12],#[11,20,-53,81,45,-41,2,-100,35,24,5,18],#[74,15,25,17,100,-97,63,42,-89,-54,-3,-62],#[15,3,31,100,74,57,-33,4,-74,28,-99,8],#[100,8,17,-51,4,-6,41,46,-54,-65,-23,-29],#[10,-26,-27,-83,-100,-17,13,99,-88,58,1,46],#[8,-59,-52,9,34,48,88,14,15,-33,-100,-2],#[100,12,11,34,36,9,-20,-82,-72,42,44,63],#[0,66,48,-70,-5,1,-23,-100,7,1,99,49],#[17,44,36,-68,-43,-10,30,5,-74,27,-100,42]],ps:=[(.pivot 91 8,20,16),(.pivot 213 1,21,18),(.pivot 211 2,25,18),(.pivot 302 9,23,19),(.pivot 299 6,23,24),(.pivot 2856 1,18,22),(.pivot 3281 9,19,23),(.pivot 3728 6,24,23),(.pivot 3748 8,16,20),(.pivot 3872 7,17,20),(.pivot 3880 1,18,21),(.pivot 3880 7,18,20),(.thin 347,16,0),(.tangent 322 41 36,24,0),(.tangent 808 6 35,19,0)],ts:=[180894720,146305536,274498560,2095090176,516699651,1228432899,98336259,1313378307,298083846,622886406,291016710,1156866057,1652327436,462445071,1257535503,394019346,351553554,1127769618,141586962,845448213,125852184,111699480,297288219,379083294,1027104798,1270118430,692092446,119571486,22038564,263491620,2629853223,42498087,54297639,1051482666,572553258,493913130,3743450157,1945668141,442011693,1077445680,1329105456,1473810480,114066483,857246259,515933238,224956470,25196601,41717817,634684476,283937340,534024252,186384385,142344196,556007431,2353004554,206045197,977534992,112459795,335020054,292552729,212336668,72351775,786432000002,743713013765,293126012936,275778895883,423761018894,15189147665,177321541652,97291075607,30565466138,325074812957,87458316320,202683187235,73032794150,29507715113,56488624172]}) (.split 211 (.leaf {ix:=[3,4,5,11,16,20,24,25,29,30,31,32,34,35,37,38,39,40,41,42,44,45,46,48,49,50,51,52],sq:=[#[21,28,-19,-100,-28,-34,37,-91,15,44,20,68],#[11,17,40,100,-12,-56,-59,4,-80,86,-27,-57],#[72,-22,58,-70,-11,57,-4,96,-100,-16,-99,44],#[8,-3,-53,-100,-36,2,54,20,57,-81,75,13],#[47,20,-15,27,55,-31,26,-100,45,-16,8,-15],#[73,59,-28,-100,-73,21,36,-20,-49,-28,-3,90],#[70,-34,-67,64,-3,38,27,10,-17,15,-100,-12],#[46,-6,14,38,53,15,-36,-71,-55,100,46,-41],#[54,-72,-79,76,35,100,60,23,-13,-42,-14,4]],ps:=[(.pivot 91 8,20,16),(.pivot 87 7,20,18),(.pivot 213 1,21,18),(.pivot 211 2,26,18),(.pivot 302 9,23,19),(.pivot 299 6,23,24),(.pivot 2856 1,18,22),(.pivot 812 1,25,19),(.pivot 1233 1,19,25),(.pivot 3281 1,19,25),(.pivot 3281 9,19,23),(.pivot 3280 9,19,23),(.pivot 3732 6,24,23),(.pivot 3744 8,16,20),(.pivot 3872 7,17,20),(.pivot 3880 1,18,21),(.pivot 3880 7,18,20),(.tangent 322 41 36,24,0)],ts:=[187983360,442801152,121921539,187209219,513581571,1498968582,1009814022,1581554697,76320780,99902991,434139663,221021202,1782091797,147889176,745566747,735352347,1535152158,227314209,103059492,357066279,172265511,63722538,160461354,88117290,532452906,300450861,2761198125,2196544557,2868930096,2388528,250117683,2850852915,656712243,63730230,14192694,88118838,1114411065,2412811833,909941817,1644466236,772310079,517507647,665358399,2267320386,2773784130,2320802370,259557957,379885125,3172508229,488415822,519045121,335806468,192675847,231211018,973602829,430964752,672399379,299630614,279969817,631532421122,51575783429,668049604616,268598771723,193176797198,786432000017,34280570900,366951530519,63839404058,104709488669,335543009312,35769286691,9317646374,41183871017,161371914284,121315786799,465913774130,30419189813]}) (.leaf {ix:=[2,3,4,5,6,10,11,18,24,25,26,28,29,30,31,32,33,35,36,38,39,40,41,42,45,46,48,49,50,52],sq:=[#[47,20,-15,27,55,-31,26,-100,45,-16,8,-15],#[100,37,-14,-6,-32,-27,-5,-59,-80,68,-17,65],#[39,-100,-3,21,-32,-38,21,81,-6,22,-63,-4],#[100,55,-45,36,-4,53,-55,-91,-67,53,-26,63],#[96,-100,-22,95,19,-10,-7,74,-9,-20,-43,-35],#[71,-39,21,-76,-100,51,-27,75,-50,21,-82,39],#[19,13,-100,9,-46,36,5,-65,36,28,-6,31],#[23,-61,11,49,-25,63,-57,53,-78,87,-100,-8],#[23,-15,-16,33,32,-36,23,-8,47,-52,100,-49],#[45,-85,-46,15,-31,42,-3,100,0,-21,-27,-28]],ps:=[(.pivot 83 7,2,26),(.pivot 91 8,20,16),(.pivot 213 1,21,18),(.pivot 302 9,23,19),(.pivot 299 6,23,24),(.pivot 1233 1,19,25),(.pivot 3281 9,19,23),(.pivot 3280 9,19,23),(.pivot 1237 1,22,18),(.pivot 3732 6,24,23),(.pivot 3748 8,16,20),(.pivot 3872 7,17,20),(.pivot 3884 1,26,4),(.pivot 1836 1,26,19),(.thin 363,24,0),(.defect #[3,0,3,2,3,2,3,1,2,4,4,4],0,0)],ts:=[64493747712,147735227904,99317730819,21176282115,37113331203,48430099971,29317415430,6079934982,85419927558,6892325385,235175436,43304922636,9036128271,44339857935,3163828242,72764650005,5633237016,42185037336,245697913371,213578457630,24015301665,8659431969,55155661857,58218794532,58082766372,58283281959,20314351143,85753360935,55231150119,17060106279,31802565159,34120181799,86470599210,6906475053,108116355117,20002153008,9890201139,24927576627,76959493683,70678250553,235819537977,202636041273,114178960953,180532575804,229455727164,74343034428,348216402495,220667355717,64055715909,31386544203,38545436241,73853042689,17121411076,1548484615,12995788810,15117582349,29709041680,147147718675,435683350,22706651161,54859923484,40145231806466,28518120947717,78643200000008,54848211910667,75677417865230,19122689409041,17802320412692,7501375340567,8557482737690,3295792594973,13233648304160,20986417643555,7550211981350,475033239593,48368213557292,201249521711]})))) (.split 63 (.split 191 (.leaf {ix:=[3,4,5,10,11,14,15,18,19,20,21,25,26,27,28,29,30,32,33,34,35,36,37,38,39,40,41,42,46,47,48,49,51],sq:=[#[11,47,84,-38,68,34,35,-100,-25,-47,30,46],#[45,-60,43,-100,22,-64,47,96,-45,-55,71,-50],#[10,48,-100,-11,-56,22,12,-28,42,15,-50,2],#[48,54,77,-69,22,100,-26,-73,-17,-50,-59,82],#[85,94,-73,7,55,-71,100,-63,-21,-81,31,-20],#[83,-15,56,-45,98,-38,55,65,-100,-81,-7,-4],#[40,-69,-67,3,0,100,96,0,-12,-27,-62,15],#[95,-50,-55,100,0,-47,-26,-45,-27,60,34,-42]],ps:=[(.pivot 91 8,20,16),(.pivot 213 1,21,18),(.pivot 2856 1,18,22),(.pivot 3392 9,13,25),(.pivot 3872 6,17,25),(.pivot 3880 6,18,25),(.pivot 3880 7,18,20),(.thin 347,16,0),(.tangent 808 6 35,19,0)],ts:=[1609087488,215496195,630738435,176194563,1314954243,114865155,247773699,176964102,317760006,2363274246,199014918,235975689,273712140,444374028,18137103,1131724818,160481301,759742488,111713310,610320417,1478535204,502573098,119585322,955554861,743989296,1369996848,162825264,778607664,329556528,178566192,353942064,826589232,146310195,176199219,22067763,1497415731,826573878,200578614,124296246,1344055350,114868278,467189817,162829884,251699778,752655429,1953535560,69246024,471900744,3914115144,477404235,734576715,902865486,845463630,98345553,28357713,23639124,2931867732,1500559959,384612954,291766273,6291460,19660807,18087946,257163277,1286602768,181665811,68419606,555106959362,722481709061,7385382920,268433621003,29374021646,51333562385,508514009108,786432000023,61403037722]}) (.split 363 (.split 159 (.leaf {ix:=[3,5,6,9,10,11,20,23,24,25,27,29,30,32,33,35,36,38,39,40,41,42,43,44,45,46,48,49,50,51,52,53],sq:=[#[20,27,19,63,47,70,-100,-61,-51,55,49,50],#[41,-36,1,-21,56,16,70,67,10,-100,-49,-71],#[45,-25,23,-24,28,-26,16,100,-85,-24,0,-24],#[15,41,28,48,26,42,-100,-26,-97,66,6,59]],ps:=[(.pivot 63 7,24,25),(.pivot 63 8,24,23),(.pivot 87 7,20,18),(.pivot 213 1,21,18),(.pivot 363 2,26,23),(.pivot 363 4,26,16),(.pivot 2856 1,18,22),(.pivot 3716 4,16,26),(.pivot 3728 2,23,26),(.pivot 3872 6,17,27),(.pivot 3872 7,17,20),(.pivot 3880 7,18,20),(.pivot 3904 7,25,24)],ts:=[76302336,115636224,127443456,179352576,317760003,92043270,4764681,20470284,29128719,7904271,147878418,32274450,103850517,309886488,12622872,79471128,92846616,63733275,81828891,22848027,22854171,85750302,208436766,203727390,11825697,40925217,43272228,3182631,22049322,7896618,49580586,13398573,120354861,265059885,151827501,37003824,165181491,185630259,128229939,62945334,103061046,105423414,33063993,49580601,84974649,139244604,149469756,13401663,23629887,73179711,20487237,32282184,29139528,125875272,7904331,250133067,30710862,94416462,4766289,112507476,10269786,69992449,36175876,207618055,44826634,42360373250,18197250053,24009768968,69047156747,78643200014,43444076561,16978280468,33524023319,3652976666,17367564317,36753113120,3028549667,33922744358]}) (.leaf {ix:=[3,5,6,9,10,11,13,19,20,24,25,26,27,28,29,30,32,33,35,36,37,38,39,40,41,42,45,46,48,49,52,53],sq:=[#[52,-33,-14,-54,38,-9,79,100,-64,-74,-7,-16],#[20,27,19,63,47,70,-100,-61,-51,55,49,50],#[47,47,-12,52,46,-6,-52,-88,-69,42,100,92],#[1,-8,-20,-10,-4,-86,82,100,-42,-48,-55,-38],#[43,27,-43,-100,-93,-7,74,0,8,-9,-83,53],#[40,21,10,32,13,7,-99,-83,-60,100,89,94],#[18,28,26,45,20,-11,-100,-75,-62,93,82,84],#[44,-50,63,-49,44,-49,-14,100,-98,5,-3,-5]],ps:=[(.pivot 31 7,0,27),(.pivot 63 7,24,25),(.pivot 63 8,24,23),(.pivot 213 1,21,18),(.pivot 363 2,26,23),(.pivot 363 4,26,16),(.pivot 1237 1,22,18),(.pivot 3716 4,16,26),(.pivot 3728 2,23,26),(.pivot 3872 7,17,20),(.pivot 3880 1,18,21),(.pivot 3936 7,27,0),(.defect #[0,2,0,2,0,2,1,3,4,1,1,1],0,0)],ts:=[214725120,1849718784,281577984,191935488,7081843203,84178947,19506703875,9454520838,3745026054,8241062406,5866040841,427837452,41702415,125076495,39361551,291780114,486051861,13116154389,1180459032,627598872,5770086936,25006225944,8571336219,138441243,6317443611,14703171099,292595739,5828292123,109358622,126653985,6296209956,199792164,5909288487,253255722,2085643818,4477194282,7247012394,15119989290,241474608,29558871606,17613762105,17242567740,8656293951,22710621759,872981055,198223935,1005104703,4196436546,2182390338,19472887362,3864574530,9480261,6384301131,5774028366,11938083918,7908948,30670849,235143172,287834119,880017418,11796493,876085264,7525367827,12046565398,1142680977410,2680973426693,3093527789576,7864320000011,5534221860878,778959323153,11937251348,5887094685719,6381895706,34308882461,470720446496,5394480758819,51851821094]})) (.split 362 (.split 127 (.split 1732 (.split 810 (.split 315 (.leaf {ix:=[4,5,9,10,19,20,21,24,25,27,28,29,30,33,35,36,37,38,39,40,41,42,44,45,48,49,51,52,54,55,56,57],sq:=[#[19,-34,-51,-46,8,-63,100,38,-4,-47,14,22],#[5,20,-38,17,11,35,51,-100,99,-50,-2,-1],#[4,-20,-2,-35,8,-86,100,76,18,-85,-59,-71],#[16,-63,2,-65,7,-39,45,100,-25,-27,-28,-20],#[51,4,-1,8,66,3,12,1,-100,3,73,69]],ps:=[(.pivot 213 1,21,18),(.pivot 362 0,27,26),(.pivot 2856 1,18,22),(.pivot 810 11,30,22),(.pivot 3281 2,19,30),(.pivot 3712 8,14,28),(.pivot 3716 6,16,31),(.pivot 3732 6,26,31),(.pivot 3748 8,16,20),(.pivot 3776 8,23,24),(.pivot 3840 7,15,28),(.pivot 3872 7,17,20),(.pivot 3880 1,18,21),(.pivot 3880 7,18,20),(.pivot 3904 7,25,24),(.defect #[0,2,0,2,0,2,1,3,4,1,1,1],0,0)],ts:=[4249889280,431763456,2109242880,5314742784,5918734848,729051651,151027203,1174973958,1882730505,343687689,636248073,6720093705,929610249,4532250636,5902978575,1832415759,148647954,3790622229,321679893,10598000661,6742912533,6960731160,2804442648,5754353688,837588504,114859032,6469218843,21815666715,1266200091,1649957406,559974942,750276129,4510218273,16346032161,8852889636,129798180,142391847,27569709,141600816,7908912,3277894704,12060751923,4647055926,8918959158,16081791030,2728965174,4897946169,4419780156,5482259004,6215219772,626038335,3193740351,489199173,3976776,4761681,4964003409,2758851156,7779385345,11118575620,2375811079,10306191370,8196980749,7067513389058,7864320000005,33605025800,53205270539,1110603989006,1963844173841,526919663636,1729536983063,265082634266,2156293521437,1065554018336,563945668643,1907473514534,38544605225,514521563180,54156853295]}) (.leaf {ix:=[3,4,5,6,19,20,24,25,26,27,28,29,30,33,35,37,38,39,40,41,42,44,45,48,49,50,52,54,56,57],sq:=[#[19,-34,-51,-46,8,-63,100,38,-4,-47,14,22],#[5,20,-38,17,11,35,51,-100,99,-50,-2,-1],#[4,-20,-2,-35,8,-86,100,76,18,-85,-59,-71],#[16,-63,2,-65,7,-39,45,100,-25,-27,-28,-20]],ps:=[(.pivot 47 8,1,23),(.pivot 127 8,28,14),(.pivot 213 1,21,18),(.pivot 362 0,27,26),(.pivot 810 11,30,22),(.pivot 1237 1,22,18),(.pivot 1237 11,22,30),(.pivot 3712 8,14,28),(.pivot 3732 0,26,27),(.pivot 3732 8,26,28),(.pivot 3776 8,23,24),(.pivot 3872 7,17,20),(.pivot 3880 1,18,21),(.pivot 3880 7,18,20),(.pivot 3904 7,25,24),(.defect #[0,2,0,2,0,2,1,3,4,1,1,1],0,0)],ts:=[789600768,7324075008,10165464576,6495163395,7527763974,1125394953,8396754441,2161144329,4910513673,30778630665,16711724553,2940484620,10322749455,905192466,2960140818,492338706,2930280978,1646828562,2039259666,6323742738,627586581,4044641301,90471957,71603733,107784213,1437631512,24414744,2649517083,5785810971,1338539547,366512667,2512691739,1216654875,39356958,687386142,5759060001,258757665,6461368353,9670798881,77088804,4392245796,162029610,346842666,95989290,6086240301,1608282672,9551248944,2194182192,8881218096,62172720,4619529267,3321133107,3218898483,4227111987,2466293811,834448947,740854338,6051638850,5560074241,13862436868,3339976711,9243721738,3689152514,1312699711493,7864320000008,6301669392395,2964807745550,28846325777,761159221268,927327584279,1331403423770,35792093213,2009013682208,601749454883,73005269030,49647452201,2525319659564,102521634863]})) (.leaf {ix:=[3,4,5,6,10,13,19,24,25,26,27,28,29,30,32,33,35,38,39,40,42,44,48,49,51,52,54,55,56],sq:=[],ps:=[(.pivot 87 7,20,18),(.pivot 127 7,28,15),(.pivot 213 1,21,18),(.pivot 298 9,5,30),(.pivot 362 0,27,26),(.pivot 362 9,27,30),(.pivot 3712 8,14,28),(.pivot 3716 8,16,28),(.pivot 3732 0,26,27),(.pivot 3776 8,23,24),(.pivot 3840 7,15,28),(.pivot 3880 1,18,21),(.pivot 3880 7,18,20),(.defect #[0,2,0,2,0,2,1,3,4,1,1,1],0,0)],ts:=[243044352,16601619456,11190970368,4765006851,6243500547,4402470915,5175544326,7296559110,16791936009,1151345676,5855788044,431768076,2029020687,1174972434,6243495957,2461565973,13101997077,2743099416,9775375896,6243519003,38575131,281584155,2259462171,3697039902,11008504350,9575626782,7288693278,7052739105,281562657,150250017,11938867233,5122051620,14815612455,1151370279,802990119,10427328042,5175539763,6369348147,3406075443,10494188595,1151377971,12381628467,243035190,243036726,12991102518,6903335478,1977919542,1617390206978,1252091756549,4096459014152,4584738127883,7864320000014,552281309201,1354090414100,1324235882519,1429150629914,1145556959261,1759612502048,1448675377187,1345745584166,60611887145]})) (.leaf {ix:=[3,4,5,10,11,13,19,20,24,25,27,28,29,30,32,33,37,38,39,40,41,42,48,49,51,53,54,55],sq:=[#[12,-51,0,-66,13,-49,52,100,-1,-60,-52,-48],#[23,-85,63,-32,-13,70,-100,55,-33,61,-25,24],#[54,-54,-64,100,-4,-17,-52,-14,-22,70,-19,35],#[25,-3,100,-10,65,36,-71,21,-88,29,50,11],#[14,15,0,-75,33,-84,100,90,-74,-72,26,-9],#[35,-13,19,30,44,-52,-12,76,-100,1,22,-18],#[11,-25,64,11,37,82,-100,-48,-29,81,45,66]],ps:=[(.pivot 91 8,20,16),(.pivot 87 7,20,18),(.pivot 127 8,28,14),(.pivot 213 1,21,18),(.pivot 2346 9,29,22),(.pivot 362 0,27,26),(.pivot 1237 1,22,18),(.pivot 3712 8,14,28),(.pivot 3732 0,26,27),(.pivot 3732 6,26,29),(.pivot 3748 6,16,29),(.pivot 3776 2,23,29),(.pivot 3776 8,23,24),(.pivot 3792 8,23,1),(.pivot 3872 7,17,20),(.pivot 3880 1,18,21),(.pivot 3904 7,25,24)],ts:=[88896000,40934400,57423363,47989251,39343107,29910531,23625219,201368067,17333766,34629129,1605129,8670732,1597452,88896012,11827212,95978508,25202700,55088652,121936908,32285196,146316303,8690706,78672405,809496,127423515,10246683,48001563,109344795,34642971,378313758,812577,126646308,12622884,4738599,13403175,44080167,71594538,77889066,29137962,18915885,129792051,12622899,71594550,42498105,37790265,139233855,84970050,114856002,7116354,119579205,69247560,346071630,163577857,57409540,7077895,42467338,76283917,252444688,9437203,33888141314,20753154053,11229462536,55441883147,3454009358,78643200017,27308064788,21714173975,21783379994,1261436957,6739722272,2786328611,29170335782,6256066601,23553638444,50699698223,35751198770]})) (.split 810 (.leaf {ix:=[3,4,10,24,25,27,29,35,36,37,38,40,41,42,44,45,46,48,49,50,52,53,54,55],sq:=[#[20,8,40,-26,100,-9,51,31,-71,-30,-72,-27],#[6,11,17,-49,-61,16,6,100,-21,-49,-40,-66],#[40,-9,100,98,29,9,-83,5,-43,-4,-21,-39],#[16,35,21,-100,-11,54,10,-52,-69,26,34,78],#[55,-12,-21,-3,77,38,24,-86,-72,59,-36,100],#[27,-27,57,-85,39,-4,20,63,-100,-5,7,35],#[23,-21,-24,38,100,-42,-3,-31,-42,75,-12,35],#[3,22,-22,-100,12,14,71,-44,-28,-7,32,48],#[41,-67,45,-61,21,-39,18,100,-61,-17,19,-26],#[71,-18,-37,-97,80,-44,100,-27,-75,2,47,54],#[6,-33,-59,-11,-76,15,-3,100,23,-2,-62,-36],#[5,-22,-17,-100,13,-35,64,29,-27,-8,47,17],#[52,9,75,-8,63,-38,-3,30,-100,-22,31,-14],#[14,-8,-34,29,100,-66,28,45,-31,17,-54,-36],#[67,-67,26,-100,-21,-1,-3,49,-95,46,59,52],#[5,21,-66,22,35,-47,28,-100,54,19,57,29]],ps:=[(.pivot 47 8,1,23),(.pivot 63 8,24,23),(.pivot 91 8,20,16),(.pivot 213 1,21,18),(.pivot 362 0,27,26),(.pivot 810 2,29,19),(.pivot 3281 2,19,29),(.pivot 3872 7,17,20),(.pivot 3880 7,18,20),(.pivot 3968 6,28,24),(.tangent 808 6 35,19,0),(.tangent 298 65 33,26,0),(.tangent 209 6 35,18,0),(.tangent 322 41 36,26,0),(.tangent 3840 192 35,24,0),(.tangent 3712 320 34,24,0),(.tangent 3392 640 35,24,0),(.tangent 83 132 33,18,0)],ts:=[20498366976,12574268931,7884777987,2149338627,959470083,2373477891,276068355,5280138243,544230918,8783685126,2177647113,1265396745,522988044,11133548556,11739104268,8781324303,12513733647,25573214226,5197553685,23619096,7802211867,4989946395,2881505310,11625071649,18458365476,8586292260,5527859748,5951748132,21726790692,21359528484,12811000359,4878262311,11675403303,243032106,25606250541,60590637,25923184176,2975101488,968914992,3736366131,16648799283,43026514998,29420454975,6228541441,192675844,12604932103,99090442,185597965,11429216272,4060348435,41680918,9069133849,69992476,2512650271,15719202850,5483790373,1690042408,1392771115,4482662446,71212204034,3620989304837,7596344082440,7864320000011,5288427257870,5409927069713,343636181012,1010966200343,3697703387162,423481835549,108467847200,310000484387,590241595430,289570553897,52878901292,233820389423,36996907058,133050925109]}) (.leaf {ix:=[2,3,4,11,12,15,16,20,21,23,24,25,26,27,28,29,30,32,33,34,35,38,39,40,41,42,46,48,49,51,52,53,54,55],sq:=[#[20,8,40,-26,100,-9,51,31,-71,-30,-72,-27],#[6,11,17,-49,-61,16,6,100,-21,-49,-40,-66],#[40,-9,100,98,29,9,-83,5,-43,-4,-21,-39],#[61,-60,80,-9,-10,5,-55,100,-80,5,-31,-10],#[43,3,29,-100,-36,34,16,58,-67,-40,1,16],#[55,-12,-21,-3,77,38,24,-86,-72,59,-36,100]],ps:=[(.pivot 63 6,24,28),(.pivot 63 8,24,23),(.pivot 91 8,20,16),(.pivot 87 7,20,18),(.pivot 213 1,21,18),(.pivot 298 9,5,29),(.pivot 362 0,27,26),(.pivot 362 9,27,29),(.pivot 808 1,9,29),(.pivot 2856 1,18,22),(.pivot 3732 0,26,27),(.pivot 3748 8,16,20),(.pivot 3880 7,18,20)],ts:=[25205760,46424067,78678531,42505731,77896707,830979,47233539,92849667,149443590,15759366,6299145,47201289,10258953,25205769,77113353,13420044,6332946,94422546,7113237,37791768,62965275,10240542,25201182,99919902,96751137,40146465,77902881,20496417,55876644,70033956,66103332,13410855,61384743,23643687,20488746,55879722,19705386,43290669,37773360,44874288,13420080,149460531,88909875,80266803,136080438,67673145,112510521,136103487,85764162,62965314,15767112,7912008,11845707,389333076,56670810,265863261,98304001,2359300,93585415,18874378,2359309,37748752,34267201538,34896347141,17360486408,4915986443,27665104910,29770383377,78643200020,1653080087,27569946650,17515413533,3701735456,27731165219,48872816678]}))) (.leaf {ix:=[3,4,5,10,11,13,15,18,19,20,21,24,25,26,27,28,29,30,31,32,33,34,35,36,37,40,41,42,44,45,46,48,49,50,51,52,53],sq:=[#[26,57,-29,-49,4,18,-6,-23,-43,5,-38,100],#[8,6,61,-21,53,18,-17,-100,57,-17,50,17],#[43,79,-100,-6,-32,-100,89,-73,17,-35,83,-32],#[12,69,-47,-23,-64,30,-29,-52,-15,28,-11,100]],ps:=[(.pivot 47 8,1,23),(.pivot 63 8,24,23),(.pivot 91 8,20,16),(.pivot 213 1,21,18),(.pivot 298 6,5,27),(.pivot 2856 1,18,22),(.pivot 3776 8,23,24),(.pivot 3880 1,18,21),(.pivot 3904 7,25,24),(.thin 347,16,0),(.thin 814,19,0)],ts:=[438875136,7091715,451436547,7895043,486048771,10271235,140040198,7117833,162814476,36997644,26783244,28351503,823449618,1183635477,78690840,113292315,177782811,598514718,22066209,165187620,1779735588,564705828,146316327,746370087,166772778,209213997,123499053,450656301,10262061,247775277,851751984,183290928,1242597939,1012177971,147893811,630766131,586727475,446748726,19691580,498636348,777833532,174643263,302825538,396414018,230466117,470334021,143972421,740868168,569432136,261133899,61384779,289454667,942981198,235984974,52738650,22070874,385407066,165986397,481351773,179360352,346871904,1046009964,204472321,77070340,136839175,14942218,110211366914,126875860997,65450803208,85764341771,319937839118,119499128849,40776499220,83265847319,7909146650,367086796829,786432000032]})))) (.leaf {ix:=[3,5,6,12,15,16,17,19,20,22,23,24,25,29,30,31,34,35,41,45,48,49,50],sq:=[],ps:=[(.pivot 31 5,0,24),(.pivot 47 4,1,24),(.pivot 47 8,1,23),(.pivot 95 7,20,17),(.pivot 2856 1,18,22)],ts:=[10252800,19693059,39349254,4752393,9469452,19693071,24413202,4752405,19694616,4752411,4752414,19677729,39341601,19679268,39347748,39352356,19685415,4752426,4752429,19691568,19686963,19693107,4915200002,2949120005,7864320008,7864320011,7864320014]})))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B1Child30_Chunk_3

namespace B1Child30_Chunk_4
open B1Child30_TwelveFastB30 B1Child30_TwelveContextB30 B1Child30_TwelveRawB30 B1Child30_ErdosPhysicalShrink25 B1Child30_TwelvePhysicalB30
def path : List Nat := [3748, 3872, 3880, 3281, 95, 213, 2858]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 319 (.leaf {ix:=[4,5,11,13,18,20,21,25,26,28,30,31,32,33,34,35,36,38,39,40,41,42,45,46,48,49],sq:=[#[24,-23,55,-100,51,-34,33,82,-39,-34,-44,-70],#[26,18,-31,-82,-30,52,12,0,35,8,-100,48],#[51,27,100,-24,66,32,17,2,-92,-70,-21,22],#[12,-37,-14,-100,50,-73,55,72,-33,-36,31,17],#[64,-8,-9,9,9,21,7,8,-47,-17,-26,100],#[68,-11,53,55,95,-100,33,70,-83,-56,-8,-91],#[100,-79,-65,-17,17,97,71,-74,-59,44,-13,-7],#[70,49,42,-34,-1,-85,-58,-100,-41,62,84,-20],#[76,-85,-11,75,15,-57,-90,66,-25,100,-73,-15],#[71,8,-5,-46,40,9,20,-100,-65,64,35,-2]],ps:=[(.pivot 91 8,20,16),(.pivot 213 1,21,18),(.pivot 283 6,23,16),(.pivot 302 9,23,19),(.pivot 2858 2,22,19),(.pivot 1233 2,19,22),(.pivot 3281 2,19,22),(.pivot 3716 6,16,23),(.pivot 3748 6,16,23),(.pivot 3880 7,18,20),(.thin 347,16,0),(.tangent 3840 192 35,23,0),(.tangent 808 6 36,19,0),(.tangent 3392 640 35,23,0)],ts:=[4997783040,114834432,1924417536,2685688320,1668059136,8384189952,5089817091,1783656966,3161487366,65309190,1264621062,1222146057,700726284,1434487314,11791013394,781731861,757364757,371228181,7787288085,4477974552,6381931032,1594111515,769152027,1914986523,303593499,4676943387,14606436891,1999125534,3077346849,2923196964,600864804,9701457444,1933088292,891852327,5120489523,22364588595,9452941878,549745209,259554873,1107333177,18740713017,5075664444,3955789884,3542911551,302026815,2049477186,21618267717,3056899656,3163854411,843841537,486014980,467140615,1481637898,272891917,1992032272,121896979,360185878,1115160601,725876764,1534344560642,3629839810565,1226649108488,1183684755467,463875342350,317754703889,1552659775508,287039815703,566031286298,2332111405085,7864320000032,219269038115,443897610278,204086968361]}) (.split 303 (.split 363 (.leaf {ix:=[3,4,5,6,11,12,23,24,25,26,27,29,34,35,37,38,39,40,41,42,45,46,48,49,50,51],sq:=[#[70,13,54,51,50,-100,-12,51,-58,-27,-19,-90],#[17,27,-33,-100,-22,-6,54,-48,36,-28,14,34],#[66,93,25,29,58,-100,32,-29,-37,-63,-24,-75],#[22,27,-30,-100,-29,-17,44,-13,41,-31,-15,0],#[53,76,26,48,16,-99,-79,-40,-91,100,3,61],#[35,-100,-29,33,-11,-16,7,-14,74,20,41,2],#[21,-26,39,-84,-39,100,-2,-8,87,-30,-96,-51],#[64,-84,0,61,-21,100,-3,-9,47,-27,24,-24],#[30,-100,15,72,-4,46,-3,51,53,-41,-14,-64],#[56,-80,86,68,0,82,-100,-19,53,23,-47,-49],#[100,-58,26,49,36,-92,0,18,-99,35,78,65],#[68,9,100,81,2,93,-62,14,-51,-35,-57,-59],#[36,56,-78,100,2,46,-29,-18,-75,66,-1,73],#[17,-78,-68,29,20,-25,56,100,-20,2,-52,92],#[42,100,98,-67,-39,56,-49,-83,-11,-40,-5,-33],#[27,30,22,-4,29,-30,-47,27,-100,69,-32,64],#[64,7,-59,-33,28,-100,56,44,-87,21,37,90]],ps:=[(.pivot 91 8,20,16),(.pivot 87 7,20,18),(.pivot 213 1,21,18),(.pivot 331 4,25,16),(.pivot 363 4,25,16),(.pivot 2858 2,22,19),(.pivot 810 2,22,19),(.pivot 1233 2,19,22),(.pivot 3281 2,19,22),(.pivot 3281 9,19,24),(.pivot 3280 9,19,24),(.pivot 3716 4,16,25),(.pivot 3872 7,17,20),(.pivot 3880 1,18,21),(.tangent 83 132 34,18,0),(.tangent 808 6 33,19,0),(.tangent 209 6 32,18,0)],ts:=[3806356992,2488300032,8742802944,261124611,25121812998,9276777993,7528541193,273710601,1471452681,2831975436,4779184140,4425282063,513569298,3170133525,3805573656,1612214811,7401924126,17669583390,24854429214,10042775070,15764057121,4377318945,2202817572,3619972644,894991908,1159236132,3869283876,1631098407,29154634797,2785571373,11906606640,3205529136,2120251443,3905455155,199784502,3410789430,5862101046,1167882297,9721119801,9511933500,2062844994,25567727682,9710900802,1079021640,1738014721,2434793476,15163981831,2382888970,559153165,3373006864,1866203155,2090336278,543424537,1639710748,581959711,3701735458,560726053,148635688,1981808683,4560519214,3171680305,3223506124802,7864320000005,760621301768,282406944779,5540850696206,283735228433,7881621524,2071287300119,1030066274330,127793627165,1832866283552,1811022348323,4918100361254,1284197842985,85617279020,161858715695,87323050034]}) (.split 812 (.leaf {ix:=[3,5,7,11,20,24,25,26,27,28,30,31,32,37,38,39,40,41,42,44,45,46,48,49,50,51],sq:=[#[100,39,84,-10,79,-70,-4,-58,-76,-21,38,-32],#[100,2,46,-58,-23,-83,8,22,-47,-57,53,-25],#[24,17,-100,-30,-95,6,42,12,7,3,-11,34],#[10,62,18,-35,1,-47,-26,-84,-45,100,4,-30],#[68,-29,-21,100,-11,-6,7,7,-61,35,-35,35],#[24,-33,12,3,15,9,8,100,-11,-83,-4,-32],#[17,-9,-26,100,48,-38,-11,-33,-40,77,0,-76],#[59,-45,1,62,8,18,16,100,-71,-20,-66,1],#[7,2,-39,86,54,-7,17,-16,-50,100,-88,-67],#[100,0,-42,11,-49,21,34,10,-63,-14,-19,65],#[100,29,4,43,1,-48,1,16,-80,-25,-4,4],#[22,45,-24,-78,-45,8,23,-38,4,-45,54,100],#[83,-40,33,50,46,13,24,69,-74,-100,22,-17],#[39,14,20,-87,-100,-24,29,57,-28,-53,-5,45],#[77,-26,67,58,71,-36,9,89,-100,-51,-33,-80],#[15,-100,-11,-33,-82,78,48,71,6,31,-95,-8],#[21,20,-100,69,-22,-12,16,-78,17,90,-39,-16]],ps:=[(.pivot 91 8,20,16),(.pivot 213 1,21,18),(.pivot 302 9,24,19),(.pivot 299 6,24,25),(.pivot 2858 2,22,19),(.pivot 812 1,26,19),(.pivot 1233 2,19,22),(.pivot 3281 1,19,26),(.pivot 3281 9,19,24),(.pivot 3280 9,19,24),(.pivot 3728 6,25,24),(.pivot 3872 7,17,20),(.pivot 3880 7,18,20),(.tangent 322 41 36,25,0),(.tangent 808 6 35,19,0),(.tangent 67 296 31,25,0),(.tangent 83 132 34,18,0),(.tangent 298 65 33,25,0)],ts:=[2010931200,21780260352,2736029184,27735919104,7745596419,569413638,18445002249,2598403593,3376972809,6178246665,15149864457,3881069580,6449565711,757357074,16666890261,15312649752,876897819,2142276123,1012962846,30865920033,1362127908,1178108967,30113293866,32337322029,172256301,426278445,2224849968,12078059568,7766830131,19442205747,1290573363,23155737654,7143198774,12697769526,13309612089,10404527676,172263996,6527422527,24535930431,1100253762,21036306498,17045952069,5524723272,1077411841,1687683076,3932167,2081685514,1071906829,1742733328,292552723,1686896662,4477157401,2931032092,198967327,1178861602,2447376421,4956880936,8252031019,883163182,4378066993,7864320000002,6184269250565,306558271496,5226214981643,948367785998,3561071050769,423134232596,3223026401303,2296164384794,1194651549725,1218566946848,1723350908963,4143120384038,80920707113,587104518188,237169803311,594765938738,234557276213]}) (.leaf {ix:=[3,4,7,11,12,13,15,16,17,18,19,20,21,22,23,24,25,28,30,31,32,33,34,35,36,37,38,39,40,41,42,44,46,48,49,50,51,52],sq:=[#[53,22,58,-12,38,-54,-20,-100,9,-7,57,3],#[17,1,-97,-40,-8,-100,71,8,-62,59,38,58],#[100,28,68,-41,75,-39,3,-89,-65,-17,83,-54]],ps:=[(.pivot 91 8,20,16),(.pivot 213 1,21,18),(.pivot 2259 2,26,18),(.pivot 211 2,26,18),(.pivot 299 6,24,25),(.pivot 300 9,24,26),(.pivot 808 2,9,26),(.pivot 810 2,22,19),(.pivot 3283 9,26,24),(.pivot 3748 8,16,20),(.pivot 3880 1,18,21),(.pivot 3880 7,18,20),(.pivot 1832 2,18,26)],ts:=[104623104,832512,19716099,26795523,15779334,12598281,22840329,48801801,76328460,31514124,87338511,182509074,54308373,73182744,67686936,35446296,843291,245411358,25219614,17329185,224962593,68464164,1617447,62172714,62178861,81839664,154980912,27582003,61372470,65307702,117213750,10269750,5560374,76340790,95998521,26781756,95202876,132953148,67682364,7130172,99933756,236748351,139252287,148692543,118018626,31500357,34659909,62968392,40945227,52747851,11841102,113287761,119580753,141603921,79483476,59824212,22073946,31512666,79483485,21282912,52690945,786436,12582919,28499509250,28920250373,8564244488,30579621899,71548010510,78643200017,5875433492,1955069975,618135578,17139499037,23407362080,1708916771,3783524390]}))) (.split 363 (.split 127 (.leaf {ix:=[0,3,5,6,11,19,20,21,24,25,27,29,30,32,33,34,35,36,37,38,39,40,41,42,44,45,48,50,51,52],sq:=[#[66,-24,32,-10,41,-3,47,100,-88,-52,-48,-18],#[0,25,-32,81,30,88,-100,37,-86,68,14,42],#[64,-14,31,-20,-78,-98,68,100,-82,-2,-53,-40],#[100,18,-29,26,7,-3,-42,-32,-52,64,30,26],#[43,-40,7,-43,-18,-28,93,100,-54,-62,-34,-24],#[100,-2,-46,4,1,39,12,-16,-90,39,84,77]],ps:=[(.pivot 95 7,20,17),(.pivot 127 7,26,15),(.pivot 127 8,26,14),(.pivot 213 1,21,18),(.pivot 213 10,21,22),(.pivot 363 2,25,24),(.pivot 363 4,25,16),(.pivot 2858 2,22,19),(.pivot 3281 2,19,22),(.pivot 3712 8,14,26),(.pivot 3716 4,16,25),(.pivot 3728 2,24,25),(.pivot 3776 8,23,26),(.pivot 3792 2,24,25),(.pivot 3840 7,15,26),(.pivot 3880 1,18,21),(.defect #[0,2,0,2,0,2,1,3,4,1,1,1],0,0),(.paired 209 14 #[100,50,50,50,100,50,46,50,50,50,50,50],0,0)],ts:=[89972582400,187674160131,1262255619,216396244995,24617700870,80941982214,187987951113,320860357641,195002936841,10931420172,3219680268,86539788,571774476,12494865423,147082463250,129210809874,22105858578,138380619282,74662316565,259285856280,3518516760,3240133656,356360686104,234237239832,2098245144,29692560411,19606576155,99159658014,384597534,57455969310,333525060126,86757646878,48980600862,81082745889,3569654817,80662801953,100698666,898914861,20026526256,161969644083,58420929078,18209081913,4855472697,114191530044,147826441788,193378159164,97706348604,30645722172,23118779970,186091874370,203525491269,231369907269,232964792901,145913063502,2425356289,2961702916,5135400967,9541779466,108447399949,30297292816,27063677878274,2943198167045,12190740381704,78643200000011,24119472291854,72508236103697,41786992754708,536942739479,3768595513370,11532527468573,20774530056224,22912984154147,35016370815014,8815930245161,37842996166700,32805117493295,370226233394,85938929717]}) (.leaf {ix:=[2,3,5,6,7,11,12,20,24,25,26,27,28,32,34,35,37,38,39,40,41,42,43,44,45,46,48,50,51,52],sq:=[#[49,-7,-56,34,19,-55,-56,-57,-39,88,100,83],#[90,-6,-24,-16,2,-70,69,15,-100,-4,57,79],#[66,-24,32,-10,41,-3,47,100,-88,-52,-48,-18],#[0,25,-32,81,30,88,-100,37,-86,68,14,42]],ps:=[(.pivot 91 8,20,16),(.pivot 95 5,20,26),(.pivot 95 7,20,17),(.pivot 87 7,20,18),(.pivot 213 1,21,18),(.pivot 363 2,25,24),(.pivot 363 4,25,16),(.pivot 810 2,22,19),(.pivot 3716 4,16,25),(.pivot 3792 8,24,1),(.pivot 3872 7,17,20),(.pivot 3880 1,18,21),(.paired 209 46 #[100,50,50,50,82,50,36,47,50,50,50,50],0,0)],ts:=[1286633472,536371203,96769539,2990843907,1051501062,574910985,4065884169,34642956,103839759,640978959,147102735,61383183,268205586,796684821,1859137560,81022488,2515041816,56661528,353149467,999599643,1968480798,1197765153,2601549345,515151393,2242159137,146307108,305178660,899722788,308301351,568631847,176189994,1031831085,559196205,602446896,1321247280,712539699,224961075,793539126,3008134710,159685686,460890678,558409782,232817721,534809145,75534393,261140025,333479484,73173564,58232892,1860741180,388542012,1463582271,140021823,806920767,69246018,191924805,67673157,126658632,346074705,707045460,836021844,305922049,280756228,834404359,630718474,54188310530,401709465605,202031235080,213638184971,537983189006,786432000017,275013697556,39216218135,103843627034,176770252829,177700601888,94920769571,290193446]})) (.split 63 (.split 191 (.leaf {ix:=[3,4,5,11,15,20,24,25,28,29,30,31,32,34,35,37,38,39,40,41,42,44,45,46,48,49,50,51,53],sq:=[#[32,70,7,56,12,22,-23,-100,31,-20,-8,11],#[100,-80,-82,97,18,-33,-40,-38,30,61,47,-95],#[100,34,34,18,0,-98,-64,-86,-84,87,63,0],#[39,10,10,50,28,-91,-39,-64,-26,56,91,-100],#[16,-3,-3,-64,0,100,52,-30,-22,-50,24,12],#[78,-11,-11,16,100,-52,38,-72,-40,18,24,9]],ps:=[(.pivot 91 8,20,16),(.pivot 87 7,20,18),(.pivot 213 1,21,18),(.pivot 151 6,27,18),(.pivot 2858 2,22,19),(.pivot 810 2,22,19),(.pivot 3392 9,13,27),(.pivot 3840 6,15,27),(.pivot 3880 7,18,20),(.thin 347,16,0),(.tangent 193 22 34,18,0),(.tangent 3840 192 36,26,0),(.tangent 808 6 36,19,0),(.tangent 322 41 37,25,0)],ts:=[16542720,1112836608,2550437376,35409411,902846979,1413244419,784900611,232823814,1050716166,314588169,456940041,526935561,589851657,634679817,244617225,628402188,254839311,501772818,1370794002,453000213,190342677,156529173,310682133,2047125525,1622444568,218668056,253274136,1185182235,234379806,668497950,32286753,126638628,141585444,658272804,117997092,380676132,670083111,9472554,439646253,2090365488,2728160307,413692467,7895091,1428195891,1347982899,467169846,112496694,1025550390,1183610937,502566969,767600697,748720191,1081379394,1163172930,2309793867,1253572609,75497476,206831623,22806538,165150733,504102928,786432000002,123295236101,530699255816,51354009611,26463436814,227950460945,143873015828,210220351511,290541010970,681692626973,39703019552,6053167139,46242988070,16318464041]}) (.split 127 (.split 378 (.split 661 (.leaf {ix:=[3,4,6,11,20,24,25,26,27,28,29,30,33,36,37,38,39,40,41,42,44,45,48,49,50,51,53,54,55,56],sq:=[#[1,-32,23,-22,-72,78,-53,-91,100,39,10,-3],#[69,-12,51,-18,-9,100,-53,-96,-31,52,83,77],#[23,-11,-49,-12,-18,-15,84,-73,100,-64,-3,-7],#[50,-31,63,-44,46,-50,6,99,-100,-16,-18,-19],#[78,-1,13,-17,34,-50,60,25,-100,-35,30,33],#[55,23,63,31,-1,11,-91,-96,-79,100,91,92],#[18,-34,59,-44,3,-88,35,98,-3,-56,-100,-98],#[27,-13,-7,-4,41,-2,9,64,-100,3,38,39],#[52,-35,-1,-36,-23,-56,78,100,-68,-71,-23,-21],#[49,-17,-8,-20,-100,-26,57,-87,53,-24,31,32],#[40,-7,15,13,4,11,-37,14,-100,39,66,46]],ps:=[(.pivot 63 8,26,23),(.pivot 213 1,21,18),(.pivot 362 0,29,25),(.pivot 2858 2,22,19),(.pivot 2858 10,22,21),(.pivot 810 2,22,19),(.pivot 3716 8,16,28),(.pivot 3732 0,25,29),(.pivot 3732 8,25,28),(.pivot 3776 8,23,26),(.pivot 3792 8,24,1),(.pivot 3840 7,15,28),(.pivot 3872 7,17,20),(.pivot 3880 1,18,21),(.pivot 3904 7,27,26),(.defect #[0,2,0,2,0,2,1,3,4,1,1,1],0,0)],ts:=[219342982656,519007392768,18206713344,635724902403,490717853187,1537643676675,140875180035,130627186179,224418620934,487167126534,359300375046,511348317705,36848291337,426548155401,224947209,1832420361,130509215241,776154925068,63063214095,53656711695,178034085903,494717673999,720002107410,312688538130,505796920338,421292450322,179291575317,77060130840,294547908120,26169346584,2530768101912,61370907,242728332318,5275419678,1511154293790,2681648226846,290664502305,37570248225,478337860650,1150104923181,610117117488,431332030512,6940296240,607396864560,111593161785,763071082041,924290419263,20731170879,488737645119,13630439425,35774791684,543868059655,437783887882,80321445901,383234605072,251196604435,376884166678,438624583705,125074145308,6462111775,157020828991490,786432000000005,631215773712392,27184594955,82197733441550,28334415937553,16839707197460,303670724395031,98666295066650,200976282157085,32192044990496,190238205935651,16900282908710,136715361583145,264621496467500,1762051227695]}) (.leaf {ix:=[2,3,4,6,7,11,20,24,25,26,28,29,30,32,33,37,38,39,41,42,44,45,46,48,49,50,51,53,54,55,56],sq:=[#[1,-32,23,-22,-72,78,-53,-91,100,39,10,-3],#[69,-12,51,-18,-9,100,-53,-96,-31,52,83,77],#[7,-34,59,-22,28,41,-66,100,-67,24,-39,-27]],ps:=[(.pivot 107 8,28,25),(.pivot 119 7,28,18),(.pivot 127 8,28,14),(.pivot 149 9,3,30),(.pivot 213 1,21,18),(.pivot 362 0,29,25),(.pivot 2410 0,30,25),(.pivot 660 0,25,30),(.pivot 2858 10,22,21),(.pivot 3712 8,14,28),(.pivot 3716 8,16,28),(.pivot 3732 0,25,29),(.pivot 3732 8,25,28),(.pivot 3840 7,15,28),(.pivot 3872 7,17,20),(.pivot 3880 1,18,21),(.pivot 3880 7,18,20),(.pivot 3904 7,27,26),(.defect #[0,2,0,2,0,2,1,3,4,1,1,1],0,0),(.defect #[3,0,3,2,3,2,3,1,2,4,4,4],0,0)],ts:=[12552284160,5050484739,376720899,13358349318,2874444294,8697965577,18193360905,3444618252,3066309135,963400719,6576956943,10731678735,55080975,9131295759,15654750735,20487183,7122447,4151583762,6151492626,4876710930,1664887317,2831967765,3071059989,674018325,83389464,7641788952,9979071000,1970841624,2868946971,13471626267,10657741854,5998135326,2385275934,8436888609,3482367012,1146644010,1012173354,7230501930,4500010029,1856795184,286298160,9180845616,10933790259,2761992243,7913911347,3257433654,10732472886,28346946,7786498629,6834922053,2355406917,374387799,17301505,913047556,5505031,424848654338,517577637893,329430859784,2142972936203,7864320000014,3920668655633,9986113556,1231791587351,1907545079834,1813873164317,420828413984,2394578485283,163772891174,3723637555241,73683959852,216666734639,493286326322,460832636981,51111788600,47822143547]})) (.leaf {ix:=[3,6,11,12,17,20,24,25,27,28,29,30,33,35,37,39,40,41,42,43,44,45,48,50,51,53,54,55],sq:=[#[32,-33,29,-78,21,-72,47,100,-93,-32,26,-25],#[41,-16,-100,65,-8,-6,75,-56,17,-10,47,4],#[22,21,-43,40,21,-100,69,-24,-27,-38,65,-4],#[45,31,-78,50,-52,100,56,-67,21,-22,-22,52]],ps:=[(.pivot 63 8,26,23),(.pivot 87 7,20,18),(.pivot 213 1,21,18),(.pivot 213 10,21,22),(.pivot 2858 2,22,19),(.pivot 2858 10,22,21),(.pivot 810 2,22,19),(.pivot 1233 2,19,22),(.pivot 3732 8,25,28),(.pivot 3792 8,24,1),(.pivot 3904 7,27,26),(.thin 363,25,0),(.thin 378,29,0)],ts:=[968114688,933519360,27551232,21272064,2277547008,553689600,120351747,254057475,471868422,1597446,1079010822,200570886,550534662,294167049,563126796,1230782991,88106511,1022396943,146316303,109355535,607150098,250899474,1303157778,105423381,431775768,277636632,711756312,484482072,1733337624,321664539,518275614,621308958,311460894,1485610014,157303329,37770273,1026326049,456149028,392471079,311468586,456153645,375942189,143952429,37787181,1141933107,443583027,62951475,371237427,806125110,33063990,92835894,106996281,325619772,866681919,1294502463,2327878719,788832831,278436930,408198216,1168679502,609484801,157286404,239075335,110886922,55096639490,171849547781,305613766664,139401363467,52595785742,169056141329,417889517588,19803930647,19162988570,44125126685,325773951008,786432000035,378840809510]})) (.split 701 (.leaf {ix:=[3,4,6,11,13,16,20,21,24,25,27,29,30,33,34,35,37,38,39,40,41,42,44,45,46,48,49,50,51,53,54,55],sq:=[#[72,96,100,100,-90,60,-85,-78,-42,-46,-2,-63],#[38,75,61,94,-44,64,-70,-100,-45,-14,41,76],#[17,19,-8,100,97,-34,10,-77,-27,9,45,45]],ps:=[(.pivot 47 8,1,24),(.pivot 63 6,26,28),(.pivot 63 7,26,27),(.pivot 63 8,26,23),(.pivot 91 8,20,16),(.pivot 95 7,20,17),(.pivot 810 2,22,19),(.pivot 3392 1,13,29),(.pivot 3904 7,27,26),(.thin 363,25,0),(.thin 3394,29,0)],ts:=[25184256,18903552,105418752,33856512,47230464,89670147,44087814,2397705,64533513,70040076,57457167,7110162,113293845,27554328,4749336,29134872,37796376,16528923,47987739,70023195,72384027,195070491,8696859,130595355,206873118,23640606,8679969,51936801,41717793,26783265,2377764,7902756,44083236,7910436,77116455,814122,823338,824874,827946,829482,6339117,89680944,23626800,70027824,80259120,12630579,11828790,3188793,18121788,40151100,29916735,4764735,2396229,103062597,51159621,24424005,68465739,166769745,10271316,25211991,29932125,3145729,11010052,24379399,7386169346,33853538309,625213448,16042426379,12026904590,1579941905,19464192020,44593840151,42572709914,78643200029,17111973920]}) (.split 362 (.split 685 (.leaf {ix:=[3,5,6,10,11,24,25,27,29,30,34,35,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57],sq:=[#[0,11,11,-31,-23,3,2,100,0,-49,-75,-53],#[41,-7,5,-41,-62,31,-19,100,-41,-20,-41,20],#[29,75,92,100,13,69,-97,-49,-67,-4,-14,59],#[31,-47,-2,-72,-23,-4,15,100,-43,-7,-17,2],#[31,-43,14,77,-33,4,-100,26,-50,68,55,51]],ps:=[(.pivot 47 8,1,24),(.pivot 63 6,26,28),(.pivot 63 8,26,23),(.pivot 91 8,20,16),(.pivot 87 7,20,18),(.pivot 213 1,21,18),(.pivot 362 0,30,25),(.pivot 2858 2,22,19),(.pivot 810 2,22,19),(.pivot 3394 4,29,31),(.pivot 3872 7,17,20),(.pivot 3904 7,27,26),(.pivot 3968 5,28,20),(.pivot 3968 6,28,26)],ts:=[681071616,1257529344,185633280,346861056,7114755,18135558,22056969,179328012,578837004,380666892,865900044,1740421644,1170235407,26786319,729033234,863525394,500986386,409769490,73946133,328753173,2521331733,1698730005,1635015192,408958491,35420190,373596705,747919908,268993575,88114218,432576042,941383725,430205997,1268548653,1804904493,416853549,1556378160,1178113584,294168624,112507440,453032499,1279555641,1844219961,604807737,1248115257,533239356,252487740,606375999,486048834,191141442,546611778,309110850,541890120,1926801480,1600436811,207665742,935110737,2603136084,679524957,621281281,678690820,376700935,58982410,371195917,114840305666,21052784645,240836149256,251567013899,303401533454,727116152849,786432000020,118289596439,429523992602,288439664669,18045468704,333628047395,10053746726,197978751017]}) (.split 323 (.split 661 (.split 812 (.leaf {ix:=[2,3,4,5,6,11,24,25,27,29,32,33,34,35,37,38,39,40,41,42,44,45,46,48,49,50,51,53,54,56,57,59],sq:=[#[18,-2,30,56,-8,-22,-57,-42,-58,49,100,61],#[15,-31,-34,73,6,26,-71,-34,-1,100,25,2],#[46,-13,6,-8,20,-37,-2,100,-53,-48,-8,-4],#[14,-45,23,97,-40,23,-100,24,-19,44,27,43],#[35,-21,53,-61,39,-13,0,99,-100,4,-21,-27],#[38,-8,15,-56,22,-9,16,53,-100,-7,55,-5],#[21,15,76,9,84,-50,29,47,-100,-98,72,32],#[3,-3,-13,-45,-12,21,59,49,7,-100,11,-6],#[20,-100,7,55,24,-42,10,41,33,-6,-17,-32],#[24,4,15,-38,24,5,26,73,-71,-64,-5,100],#[50,-37,-90,-74,-82,-23,100,79,62,-76,-52,-94]],ps:=[(.pivot 63 8,26,23),(.pivot 91 8,20,16),(.pivot 87 7,20,18),(.pivot 213 1,21,18),(.pivot 362 0,30,25),(.pivot 810 2,22,19),(.pivot 812 1,34,19),(.pivot 3904 7,27,26),(.pivot 3968 6,28,26),(.tangent 3264 768 35,26,0),(.tangent 3392 640 35,26,0),(.tangent 322 41 35,25,0),(.tangent 298 65 33,25,0),(.tangent 209 6 35,18,0),(.tangent 556 129 31,31,0)],ts:=[7966583808,9893340675,11984475651,2732084742,1038922758,2824106505,1177316364,1730161167,622875663,718824975,9313741839,431781903,8346438159,2178459663,4283705874,3115086354,618161685,11448906261,2330233365,5676506133,11745404949,8508453909,13905724440,4992307224,103847448,17226820635,1351119390,1960602657,4848380964,28779506733,751855152,3255071280,7937505843,16180081206,8964573750,5145667638,9003121206,2999487033,698391609,5789755449,2375072313,8640562239,1490327103,4323844677,12715075656,35113445451,7427896395,315406923,35786632788,2566173783,804519937,398721028,4518838279,9051832330,11337990157,7555252240,2976645139,5589172246,945291289,3764650012,2232680479,2360080072706,4934380290053,4235021254664,7140240261131,7864320000014,1466965426193,6130172952596,706696445975,1550981529626,189021290525,244970422304,117533048867,102899908646,246179954729,117383626796]}) (.leaf {ix:=[3,4,11,12,13,15,17,18,22,24,25,26,27,28,29,30,31,32,33,34,38,39,40,41,42,46,48,49,50,51,52,53,54,56,57,58,59,60],sq:=[],ps:=[(.pivot 63 6,26,28),(.pivot 63 7,26,27),(.pivot 362 0,30,25),(.pivot 556 8,7,34),(.pivot 2858 2,22,19),(.pivot 810 2,22,19),(.pivot 3748 8,16,20),(.pivot 3880 1,18,21),(.pivot 3880 2,18,34),(.pivot 3880 7,18,20),(.thin 685,31,0)],ts:=[11834880,8673795,66895875,40160259,33037830,30704646,21290505,33851916,26009103,48794130,37019154,27560469,29133336,58252824,38568987,25989147,52733979,34623006,9458718,6319134,3965982,84970014,52727838,140817438,31507998,336628257,378330657,210034212,33070122,62155821,45649965,296535597,314629677,120359472,1612848,220257840,7104051,165972531,191139891,134535219,295730742,33070134,5558838,32299062,30710841,273713724,528539196,44074047,14192703,222617151,59821122,83409477,40155720,26790984,25210443,74766411,17353809,145545300,34650717,34652253,77909085,339794019,21356347394,18340380677,65980071944,37550555147,6170345486,52848230417,27902607380,20186923031,27643871258,10550771741,78643200032]})) (.leaf {ix:=[3,4,5,11,12,15,16,24,25,26,27,28,29,30,32,33,35,37,38,39,41,42,45,46,47,48,50,51,52,53,54,57,58,59],sq:=[],ps:=[(.pivot 63 6,26,28),(.pivot 63 7,26,27),(.pivot 87 7,20,18),(.pivot 149 9,3,33),(.pivot 213 1,21,18),(.pivot 213 10,21,22),(.pivot 362 0,30,25),(.pivot 660 0,25,33),(.pivot 810 2,22,19),(.pivot 3732 0,25,30),(.pivot 1684 0,25,33),(.pivot 3748 8,16,20),(.pivot 3880 7,18,20)],ts:=[73158144,98325504,3184128,228868611,30710790,93596169,11811849,151812105,28353033,28357641,61389321,172279308,59033103,192726546,10263573,43266072,34626072,26769432,108559896,93623832,74754072,25179675,160472091,52741659,96769566,69222945,183269409,29921313,14991393,33867297,222610980,56661543,30721575,87326250,261904941,37779501,3978285,94422573,59033136,61392435,216308790,82615353,40939065,151045689,73170492,68453436,180131388,290239548,40926783,40929855,3182655,33856578,111714885,76326981,14194251,29932107,99923022,173064270,42508881,85767255,87343200,17812684802,78643200005,37358665736,5630853131,63809519630,38719193105,61878042644,30688149527,23503306778,19291176989,11297095712,37643354147,59531329574]})) (.leaf {ix:=[1,2,3,4,11,20,22,24,25,26,27,28,29,30,32,33,35,36,37,39,41,42,44,45,46,48,53,54,55,56,57,58],sq:=[#[31,-45,-2,-100,6,-10,40,57,-81,11,47,57],#[36,-8,95,11,6,14,-30,88,-47,-46,-84,-100],#[7,0,47,3,100,-23,18,-7,-49,-9,3,-16],#[37,-66,44,14,-38,-7,-65,100,-64,30,3,-8],#[48,-100,-43,9,27,-75,-2,38,-30,69,57,5]],ps:=[(.pivot 63 6,26,28),(.pivot 83 8,2,32),(.pivot 75 8,20,32),(.pivot 91 8,20,16),(.pivot 87 7,20,18),(.pivot 213 1,21,18),(.pivot 330 0,30,32),(.pivot 362 0,30,25),(.pivot 3410 0,31,32),(.pivot 3880 1,18,21)],ts:=[81050112,44070915,2380806,17339910,32283654,9478662,67640841,58208265,110903817,47210505,83397129,13415433,10234380,68431884,1586700,5529612,823308,104635404,25211916,18135567,1620498,167522328,272911896,423129624,54294552,52729368,68459544,261143064,73178139,23640606,13386273,10255905,73955364,62175780,11037735,44860455,304390695,19706919,98351658,81042477,25996845,67680819,29921337,35429433,321698361,9472572,18912828,154968636,75540540,21279804,20494908,27572799,19702344,53517387,7908939,258777678,40940625,2406993,12629076,9481815,21233665,114032644,1572871,67633162,4718605,8076656642,25146949637,579600392,2778464267,10317987854,78643200017,6102712340,22890676247,7326400538,6693322781]}))) (.leaf {ix:=[3,4,11,15,20,25,26,27,28,30,31,33,34,35,36,37,40,41,42,45,46,47,48,49,50,53,55,56],sq:=[#[18,-25,9,100,33,-16,-14,1,1,1,-16,-37],#[65,-30,39,-80,4,-15,36,73,-100,-41,32,2],#[13,-18,-3,-100,32,-24,56,48,-34,-28,4,32],#[66,-46,89,84,30,23,-28,40,-100,-25,-4,67],#[62,1,100,26,74,-3,6,12,-71,-49,-39,-56]],ps:=[(.pivot 47 8,1,24),(.pivot 63 8,26,23),(.pivot 91 8,20,16),(.pivot 87 7,20,18),(.pivot 213 1,21,18),(.pivot 298 6,5,30),(.pivot 2858 2,22,19),(.pivot 810 2,22,19),(.pivot 3281 2,19,22),(.thin 362,30,0)],ts:=[114063360,24416256,3958275,71597571,18110982,299656710,30712329,40929804,40931340,86530575,9463311,104624655,44857359,41711634,45651474,11827221,70795800,18118680,11830296,86544408,84186648,80257560,18112539,40920603,189571614,44057121,5543457,74747940,16550439,13406247,18912807,10265127,110914602,15762474,62956074,47216685,11831853,101486637,59020845,100704813,19685424,2386992,55090224,158886963,89684019,328762419,40143411,39360051,30712371,23622198,62168118,162035769,5538873,62951481,8683068,103850556,14189634,11051589,60596808,82616913,24379393,37748740,63700999,6291466,111673357,22706651138,7734558725,35729965064,11287658507,4896325646,35081945105,6030360596,78643200023,13003653146,34264842269]}))))) (.leaf {ix:=[0,1,2,3,6,7,11,16,17,18,19,23,24,25,26,28,29,30,31,33,34,35,36,37,38,39,40,41,42,44,45,46,48,50,51,52],sq:=[#[27,-45,58,59,72,-53,9,-90,63,-33,62,-100]],ps:=[(.pivot 31 5,0,26),(.pivot 47 8,1,24),(.pivot 95 5,20,26),(.pivot 95 7,20,17),(.pivot 87 7,20,18),(.pivot 2858 2,22,19),(.pivot 2858 10,22,21),(.pivot 810 2,22,19),(.pivot 1233 2,19,22),(.pivot 4032 5,26,0),(.thin 215,18,0)],ts:=[17326080,26792451,173842950,107761161,812553,55870473,37784073,35432457,6340617,213164556,3191823,130589202,61384722,2403858,45659154,3962901,156553752,85774875,56676894,66900513,176200740,88914468,48024612,44846631,51947559,104641575,21255210,121141290,29130285,5548077,140015664,18909744,27565104,51167280,1623600,52743216,7918134,72405561,18120252,26783292,7910460,20496444,174638652,154194492,92044863,105432639,2413119,26787909,8703045,40161861,95998536,26792523,39373902,213952593,48021585,138458196,831063,100711002,89704026,43306086,786433,38053871618,61038919685,11302600712,78643200011,4153933838,13094092817,9711648788,31399870487,7145521178,3671064605,15918170144]})))))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B1Child30_Chunk_4

namespace B1Child30_Chunk_5
open B1Child30_TwelveFastB30 B1Child30_TwelveContextB30 B1Child30_TwelveRawB30 B1Child30_ErdosPhysicalShrink25 B1Child30_TwelvePhysicalB30
def path : List Nat := [3748, 3872, 3880, 3281, 95, 3882]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[3,4,8,13,15,17,18,20,21,22,23,26,27,28,30,40,41,42,46,47],sq:=[],ps:=[(.pivot 91 8,20,16),(.pivot 149 6,3,21),(.pivot 209 2,4,21)],ts:=[196635648,196626435,349204998,240672777,87323145,44064780,196637196,44064783,196627986,196632594,44064789,44064792,44064795,44064798,393236001,196635681,196637217,196631076,196635684,196629543,196634151,196629546,393242154,349205034,196634163,78643200002,30583554053,48059645960]})
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B1Child30_Chunk_5

namespace B1Child30_Chunk_6
open B1Child30_TwelveFastB30 B1Child30_TwelveContextB30 B1Child30_TwelveRawB30 B1Child30_ErdosPhysicalShrink25 B1Child30_TwelvePhysicalB30
def path : List Nat := [3748, 3872, 3880, 3281, 4000]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 63 (.split 1235 (.split 151 (.split 812 (.split 159 (.split 191 (.split 908 (.leaf {ix:=[0,3,4,5,10,13,18,19,20,21,24,25,26,27,28,30,31,32,33,35,36,37,38,39,40,41,42,44,45,46,48,49,51,52,53],sq:=[#[28,-54,-54,-5,5,92,-12,100,-41,19,25,34],#[52,-24,-24,-82,51,12,88,100,-81,-54,7,2],#[32,57,57,-41,31,-34,73,-38,-17,-100,-33,-23],#[9,67,67,63,-7,6,-100,-80,26,-8,25,6],#[27,6,6,27,-25,56,-100,-18,24,47,14,23]],ps:=[(.pivot 211 2,22,18),(.pivot 812 1,24,19),(.pivot 1235 2,22,18),(.pivot 1235 11,22,24),(.pivot 3392 9,13,26),(.pivot 3880 6,18,23),(.pivot 3968 6,20,21),(.thin 347,16,0),(.defect #[0,0,2,2,0,2,3,1,1,4,1,1],0,0)],ts:=[92815872,15765507,2992395270,44854278,6964670982,354725382,3671901702,1659423750,7257240585,1273276428,2820969999,8773458450,6981189138,13230982674,3457993746,977573397,5263626264,400333848,6186912795,10727735838,9200504862,759733278,524594718,890287134,3719874078,3233831457,3383262753,61378593,935892513,10513067553,5427217953,1454922276,2558294052,423132708,1060936740,129020964,296521767,557611050,560758320,4529892912,6913574448,2517421104,2986907187,626823225,346856505,5680436796,1319679036,1012174911,1476172863,413709375,4750087746,5612805189,791193672,11498466888,332708424,4685612616,526163019,238335051,1163182155,5257348683,1985793099,4960865361,8926053972,2044775508,1152122881,4864081924,4669046791,54263818,335806477,4464708943874,2087838547973,14574157832,1269101494283,865957576718,1541345378321,3277043269652,7864320000023,31469862938]}) (.leaf {ix:=[4,5,10,12,18,19,20,21,24,25,26,27,28,30,31,32,33,35,37,38,39,40,41,42,44,45,46,48,49,51,52,53],sq:=[#[43,16,16,-66,20,-7,98,23,-37,-100,7,-8],#[52,-24,-24,-82,51,12,88,100,-81,-54,7,2],#[32,57,57,-41,31,-34,73,-38,-17,-100,-33,-23],#[9,67,67,63,-7,6,-100,-80,26,-8,25,6],#[27,6,6,27,-25,56,-100,-18,24,47,14,23]],ps:=[(.pivot 211 2,22,18),(.pivot 812 1,24,19),(.pivot 3281 1,19,24),(.pivot 3392 9,13,26),(.pivot 3880 6,18,23),(.pivot 3968 6,20,21),(.thin 347,16,0)],ts:=[64511812608,2788700160,36864016896,26505136128,37933572096,6937142784,62337349632,6457437696,37734626304,96660398595,3509087238,2612563974,1745132550,2968822278,5475972102,9228025353,49430416908,6859299852,49215747084,34647868431,80522018322,36133438485,22619392536,9753375768,7847038491,3402130971,6286768155,16631503899,22319771163,19785102363,10291276830,30011850273,4943545377,9258696228,7377552420,5501133348,20781510180,18308969508,2899616295,1121499687,21610404906,30939065898,30308348970,29655591981,910722093,31937035824,1406175792,34636851,17889790518,34663597113,88401280572,33930644028,6541581375,994878015,10951110207,95719830591,68793179202,24852867138,78482026050,9990878274,5387096133,46269772872,42226725963,15930800718,32121862743,30927224833,27845984260,62803673095,38156107786,24430510093,53523354746882,7872554729477,1056474660872,1314591080459,20345557352462,16135931559953,78643200000020]})) (.leaf {ix:=[3,4,10,11,13,16,20,24,25,26,27,28,30,31,32,33,35,36,37,38,39,40,41,42,44,45,46,47,48,49,50,51,52],sq:=[#[49,0,0,-12,59,4,26,100,-87,-85,25,48],#[8,31,31,-1,25,42,-100,28,-39,-5,68,75],#[24,-14,-14,-32,26,-45,100,31,-25,-56,-27,-28],#[19,36,36,40,29,-24,-100,-19,-10,18,39,13],#[25,19,19,25,0,-37,-23,-47,-1,-28,100,51],#[56,-2,-2,56,10,0,-80,-27,-11,100,-16,-29],#[12,-36,-35,98,25,-100,-45,-50,33,73,27,18],#[14,-15,-17,-9,-27,100,11,72,-17,-52,-26,12]],ps:=[(.pivot 63 6,21,20),(.pivot 151 6,23,18),(.pivot 211 2,22,18),(.pivot 2856 2,18,22),(.pivot 812 1,24,19),(.pivot 3880 2,18,22),(.pivot 3880 6,18,23),(.pivot 3904 5,26,25),(.pivot 3968 6,20,21),(.thin 347,16,0),(.tangent 3392 640 36,21,0),(.tangent 322 25 37,16,0),(.tangent 83 264 34,16,0)],ts:=[154152960,207650304,84155907,875308035,1935419907,3168771,1531994115,383812611,1410898947,32285187,1583130627,40120326,22038534,1225294854,18920454,166755849,353928204,1036549650,784108050,805318677,2260237845,327191061,565493781,131352600,563119128,154971672,1502905371,296532507,508067358,594582561,423936036,2856360999,1609873959,689734698,55873578,259557933,1362132528,33065520,654351411,277653555,157321782,688948281,104627772,406619199,909941823,1146660927,2430896706,1238673474,980728386,331124805,758954568,1298439243,1239464523,1806483534,47233620,114868314,430227549,254017537,458489860,1831600135,85721098,5505037,87293968,10223635,283115542,58792869890,287681544197,786432000008,13099597835,353348616206,55305830417,4769710100,48449716247,163587293210,252524888093,30560747552,43006820387,152377491494]})) (.split 213 (.leaf {ix:=[4,5,10,12,13,20,24,25,27,28,30,31,32,33,35,36,37,38,40,41,42,44,45,46,47,48,49,50,51],sq:=[#[56,1,-37,-75,57,-22,34,100,-62,-70,57,25],#[23,7,100,50,24,45,-95,-33,-18,-8,-1,33],#[7,43,22,12,18,-36,-57,-100,5,58,94,21],#[7,81,35,7,-5,-24,-25,-100,26,-28,85,14],#[9,4,-28,9,13,-64,-64,-60,50,100,-81,-9],#[8,26,28,8,-7,-1,-20,-100,26,7,35,45],#[18,40,-26,23,19,-27,-73,-75,30,100,12,-46],#[0,83,-25,26,-3,15,-43,-100,37,47,1,-14],#[24,-34,100,38,19,14,-90,-1,-20,22,-23,-1]],ps:=[(.pivot 31 6,0,20),(.pivot 63 6,21,20),(.pivot 151 6,23,18),(.pivot 211 2,22,18),(.pivot 213 1,26,18),(.pivot 812 1,24,19),(.pivot 3936 7,25,0),(.pivot 3968 6,20,21),(.tangent 322 25 36,16,0),(.tangent 83 264 32,16,0),(.tangent 27 320 29,16,0),(.tangent 3840 192 35,21,0),(.tangent 266 81 32,16,0)],ts:=[2529959424,4119340032,128200704,1235498496,58217472,3308554752,155750400,205297152,423143424,109334019,279224835,99105798,1217425926,2394630,299668998,218671110,21261321,567833100,2587388943,345274383,2427726354,7093644306,1834776594,1714457106,67676178,45634581,13397013,1300001301,1546947093,1911859221,364932120,904424475,414480411,692103198,1202489889,23617572,499413540,37781028,29918244,350779431,486836781,1377071667,1497401907,1155297846,118785078,4824009270,55875126,2804459574,332691513,2908260921,1591776825,2239011897,364936764,387746364,3750537285,909944910,471859201,67633156,71565319,147062794,18087949,1271660560,145489939,558366742,990117913,16946036738,22141992965,301780697096,786432000011,650620698638,238830747665,37150261268,86860627991,56502779930,52847443997,77384122400,26522419235,50123243558]}) (.leaf {ix:=[4,6,7,9,10,12,13,14,15,18,19,20,24,25,26,27,28,29,30,32,36,38,40,41,42,46,48,49,51,52],sq:=[],ps:=[(.pivot 31 6,0,20),(.pivot 31 7,0,25),(.pivot 149 6,3,26),(.pivot 211 2,22,18),(.pivot 1235 11,22,24),(.thin 347,16,0)],ts:=[85737984,66083328,8675328,44865024,25210368,70027779,50376195,22060038,39366153,22027788,22033932,12607500,5549586,84183573,97562136,129010206,85754913,31494177,40912932,29904420,29913636,29915172,75531300,26763303,20491815,11046954,20481069,26767920,26769456,35423280,8687664,34642992,1617459,49572918,2396214,5543478,5548086,39366201,22064703,90478146,27566661,20490312,1811939330,4241227781,26991132680,22651600907,4340318222,78643200017]}))) (.leaf {ix:=[4,5,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29,30,31,32,33,34,35,36,37,39,40,41,46,48,49,50],sq:=[#[15,30,-42,15,59,-41,100,47,-65,-49,-56,-77],#[24,23,25,24,-14,32,-12,-55,30,-7,-100,-21],#[56,-63,-63,56,48,-26,-48,-7,100,-80,0,0],#[24,-27,-27,24,-18,-100,22,-72,4,97,69,0]],ps:=[(.pivot 31 6,0,20),(.pivot 63 6,21,20),(.pivot 211 2,22,18),(.pivot 556 8,7,24),(.pivot 808 2,9,24),(.pivot 2856 2,18,22),(.pivot 3880 2,18,22),(.pivot 3880 6,18,23),(.thin 347,16,0),(.thin 95,20,0),(.thin 812,24,0),(.paired 31 352 #[41,100,5,65,40,50,50,50,50,50,50,50],0,0)],ts:=[473450496,1920491520,242251776,545048067,121136646,173061129,40140300,224180748,741659148,386972175,1609873938,1094760981,131360280,88912920,938267160,202931739,300464667,354734619,1764785694,862765086,1318900254,316177953,807713313,446747169,140017188,257986596,802206756,31508004,264273447,12629031,712555047,222592554,92852778,162823725,213170733,303588912,2474947632,382253616,336643632,154954803,191918643,48012339,78695475,82621494,1266203190,195070524,295735356,671662143,1230027330,216318018,44877381,64541253,1200930888,291813963,112509003,126661710,1842659409,48808020,108573783,109367895,81054810,182501472,158859265,11796484,130547719,54263818,517574492162,11081613317,36930846728,382021140491,85628289038,7980711953,55827234836,125582180375,786432000026,31624003613,412016443424,612630563]})) (.leaf {ix:=[4,5,6,10,11,13,14,15,17,19,20,21,22,23,24,25,27,28,29,30,32,33,35,36,37,38,39,40,41,42,46,48,49],sq:=[],ps:=[(.pivot 31 6,0,20),(.pivot 31 7,0,23),(.pivot 63 6,21,20),(.thin 347,16,0),(.tangent 209 6 37,18,0),(.paired 3264 533 #[50,50,50,50,50,50,41,100,50,50,50,50],0,0)],ts:=[980696064,357064704,1605120,820224,497832963,812547,824835,2403843,834051,238338054,806908425,827916,55879695,520667151,487633938,313049106,14198805,268219413,181714965,14985240,1403802651,1608222,980722206,70821918,73182750,15771681,14985252,14985255,360993834,913857066,2390058,416060970,913875498,81835053,357081648,497856048,710979123,768390198,530104374,233599545,3176505,821817,661432377,172274745,806926905,850965564,827967,831039,827970,766817349,82621512,532463691,827982,81835089,27569748,396410967,98441625602,154102136837,179306504,786432000011,42014343182,2359313]})) (.split 575 (.split 685 (.leaf {ix:=[0,3,4,5,10,11,13,14,16,22,23,24,25,27,28,29,30,31,32,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50],sq:=[#[9,0,0,9,35,-100,-75,20,19,25,15,-2],#[24,-9,-9,24,26,-58,-11,-8,-43,48,6,100],#[30,21,21,30,59,-46,-84,59,-95,-38,100,98]],ps:=[(.pivot 31 6,0,20),(.pivot 63 6,21,20),(.pivot 558 8,23,19),(.pivot 3281 8,19,23),(.pivot 3392 7,13,23),(.thin 3410,24,0),(.tangent 322 25 38,16,0),(.tangent 209 6 35,18,0),(.tangent 3392 640 35,21,0),(.tangent 83 264 33,16,0)],ts:=[148687872,10999091715,39976714758,7860409350,37024482822,9312944649,18138633,3985932,8672271,16565775,11817753618,8199378453,118791189,10552396821,1097111064,7830543384,1101043227,1104975390,28154304033,19488611361,3800080929,10159967265,2991641121,1998348324,4316772900,50382372,2085651495,788829735,3086012967,7659102762,1146642477,3379339821,11811474477,3999040560,19221229104,3095444016,1202494515,29273406003,11303420982,7869877305,17349180,18202802751,8675171394,19874757186,1436863554,17125390917,5505062472,3402144840,11912924232,4695039051,1830855243,8130965067,5505073227,10636534350,7995706446,740080209,13420113,5354081361,6369360468,3266890836,3741104727,5593944666,7836060771,7039405158,4718593,18087940,589037575,7864320000002,6295388165,1313771618312,4548910645259,2890924046,5734747865105,1054410276884,513536950295,567339122714,403080216605]}) (.leaf {ix:=[4,5,10,11,12,15,19,25,28,29,30,31,32,33,34,36,37,38,39,40,41,42,44,45,46,48,49,50],sq:=[#[25,-40,100,-93,4,0,40,42,-81,40,-55,91],#[27,-18,67,60,6,0,-100,54,-29,-100,68,49],#[43,-50,100,-81,6,0,-7,65,-52,-7,-42,47],#[58,-60,81,-96,18,0,6,100,-97,6,1,-3],#[11,-7,68,84,-18,0,-100,23,-10,-100,62,64]],ps:=[(.pivot 31 6,0,20),(.pivot 63 6,21,20),(.pivot 558 8,23,19),(.pivot 573 7,23,24),(.pivot 812 1,22,19),(.pivot 1233 1,19,22),(.pivot 3281 1,19,22),(.pivot 3394 7,24,23),(.pivot 3410 7,24,23),(.paired 209 46 #[100,50,50,50,96,50,40,44,50,50,50,50],0,0),(.tangent 209 6 35,18,0),(.tangent 322 25 36,16,0),(.tangent 3264 768 35,21,0),(.tangent 266 81 33,16,0),(.paired 209 14 #[100,50,50,50,100,50,38,43,50,50,50,50],0,0)],ts:=[3486263808,26715893760,2983742976,12693037056,2253943296,18244466688,9321615360,14244681216,1296079872,2028249600,11202733059,9168239619,5243947011,5386294275,363354627,11718652419,9949183491,20156293635,52721670,85736457,154965513,14197257,1484034060,4172845071,2635364370,34127256597,8754590232,1889828376,2960166936,4738294296,574918683,5402818590,4411130910,11770567710,31586291745,8206457889,3759962148,3278670372,6786945060,7384636452,5600211495,18389965863,5493258285,8992100397,81040941,25308208173,19559387184,594582576,7688982579,8310256182,25252362297,2651884089,24246524985,1015316028,3943206972,39257939004,66885192,82615371,13369345,119537668,162791431,4558946314,453771277,455915077634,1167405613061,7337772318728,7864320000011,345057263630,2748579857,2086609354772,954422525975,754105712666,4347396125,1138386272288,1288290435107,289955119142,13771997225,5385486380]})) (.split 302 (.split 338 (.split 339 (.split 303 (.split 559 (.leaf {ix:=[2,4,5,6,7,10,11,13,15,18,19,20,23,24,26,28,29,30,31,32,33,35,36,37,38,39,40,41,42,44,46,48,49,52,53,54],sq:=[#[47,25,-17,37,-42,26,20,6,-12,-100,35,70],#[11,-73,27,11,33,-28,7,100,-84,-5,13,25],#[46,-25,56,46,37,8,-83,96,-63,-3,27,-100],#[20,-12,-12,20,2,-100,-49,32,-40,93,-25,8],#[45,35,35,45,38,21,-100,96,-91,-36,14,95],#[2,-19,-19,2,-20,-97,-21,65,-63,100,-12,-67]],ps:=[(.pivot 63 6,21,20),(.pivot 339 3,26,16),(.pivot 812 1,22,19),(.pivot 3281 9,19,24),(.pivot 3520 9,23,21),(.pivot 3748 3,16,26),(.pivot 3968 6,20,21),(.tangent 209 6 35,18,0),(.paired 209 46 #[100,50,50,50,90,50,39,43,50,50,50,50],0,0),(.tangent 3840 192 35,21,0),(.tangent 83 132 32,18,0)],ts:=[5742566400,11142214659,9886284291,14263567875,803774982,5991879174,1791532041,5422500876,1212719631,563891730,867482130,8285889045,2341260312,1130155035,13153903134,3793787937,302042148,67662375,11170520103,12358033959,38493530151,16454570535,3666398250,4669887021,5182626864,1007471664,3220477491,158900787,6151517235,908376627,11878319667,8152200246,131364921,7232859705,4164983868,10778093628,703910460,478190655,597740610,10178835525,572574789,1129368648,14229740619,3769414731,2524491342,4065899598,5967496782,9171422286,9356227665,180928593,4208248401,27871982676,796706388,2956250199,1843442778,995670618,20687934042,1347998301,7859655267,8076710502,1258291201,968097796,249298951,1209532426,158072845,206045200,343703814146,7864320000005,1302410035208,2364057845771,304601628686,427503648785,1113654558740,703943933975,2547253274,282732527645,688966336544]}) (.split 111 (.leaf {ix:=[5,11,13,18,19,21,24,26,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,46,48,49,52,53,54,55],sq:=[#[45,-13,35,63,-10,25,-100,65,-71,4,34,33],#[39,-38,-21,-67,-50,-100,27,20,-11,69,-53,-53],#[34,2,-15,3,-25,100,39,-29,9,-21,-30,-27],#[57,-67,12,13,43,37,-4,72,-100,30,-36,-25],#[20,22,-6,29,6,29,23,23,-29,-100,44,49],#[13,54,100,-22,12,18,-75,56,-80,-80,97,73]],ps:=[(.pivot 31 6,0,20),(.pivot 79 4,29,20),(.pivot 302 9,24,19),(.pivot 339 3,26,16),(.pivot 812 1,22,19),(.pivot 1233 1,19,22),(.pivot 3281 1,19,22),(.pivot 3281 9,19,24),(.pivot 3748 3,16,26),(.pivot 3968 6,20,21),(.thin 215,18,0),(.paired 209 46 #[100,50,50,50,93,50,43,44,50,50,50,50],0,0),(.tangent 209 6 35,18,0)],ts:=[994868736,749512704,322457091,5765363715,219446787,3905465862,2850075657,10204773900,4514950671,17196939282,21333573138,14503412754,276076050,9631480338,5362724373,9602380821,4087119384,1189905432,2785588248,7639448088,483687963,174607902,1233944094,4801990686,9661361694,1708176414,3282611745,1487181348,901297188,319337514,823438893,2194183728,3896816688,6455858739,935099958,6952097334,5173982262,6324516921,3611340345,1159233084,11664397884,5788965948,4695828540,5486194236,5987939388,18411198015,11352184386,924097602,4540116546,1371582021,142384200,7608769611,1687724619,7644166734,6842792532,4034443863,9384540762,7876902913,775421956,4214489095,36175882,3323461645,1270087696,1499479670786,147074580485,911730278408,6343778893835,1946639400974,67209265169,1206057959444,495353069591,2811252965402,2278357205021,7864320000032,4884529187,100701044774]}) (.leaf {ix:=[4,5,11,18,19,21,24,25,26,28,31,32,37,38,39,40,41,42,44,45,46,47,48,52,53,54,55],sq:=[#[45,-13,35,63,-10,25,-100,65,-71,4,34,33],#[100,-10,3,-19,-29,-21,-2,52,-65,-40,4,15],#[20,22,-6,29,6,29,23,23,-29,-100,44,49],#[65,6,57,-44,-13,-86,-67,90,-100,-16,43,35],#[39,-49,-65,61,20,8,-59,-24,6,100,-32,-38],#[27,-45,39,8,66,19,-36,77,-100,-5,28,24],#[22,-63,-63,3,-14,-1,71,7,3,72,-100,-84],#[100,-10,-10,-58,-15,5,0,55,-61,-22,8,15]],ps:=[(.pivot 63 6,21,20),(.pivot 302 9,24,19),(.pivot 339 3,26,16),(.pivot 812 1,22,19),(.pivot 1233 1,19,22),(.pivot 3281 1,19,22),(.pivot 3281 9,19,24),(.pivot 3748 3,16,26),(.pivot 3968 6,20,21),(.thin 215,18,0),(.defect #[0,0,2,2,0,2,3,1,1,4,1,1],0,0)],ts:=[23663752704,79241705472,56053761024,55476521472,67827439104,116447026176,747124227,17201657859,8256781827,5670213123,57929376774,4097323014,3082045446,7476632070,3303038982,2097443334,157358002185,42055262220,20566007823,46622871567,68127828498,16751024658,133417428498,36414971925,56079713301,62272868373,24097889301,9747838488,106619756568,3191377944,132648310296,17734852635,7452263454,75911172126,9076236321,30738508833,34170499617,31650779172,13952914980,26521657383,39422286378,30539544618,2163514410,77543006253,5210924589,23663774253,89674518573,178292038701,56516961840,15782934576,79640435760,11699778099,127567951923,4312826931,84242632755,105385860147,62748662838,35272300089,32146194433,11672223748,113538760711,19663159306,6350438413,68745953296,6938689555,1936982038,10543991095298,1928339914757,78643200000008,38723039526923,174822260750,22940315811857,2057995812884,14222934933527,29265195171866,46545012523037,115850084384]}))) (.split 685 (.leaf {ix:=[4,5,6,7,8,11,13,16,18,20,21,22,23,24,25,26,27,28,29,30,31,32,35,36,37,39,40,41,42,44,45,46,47,48,49,52,53,54],sq:=[#[17,53,70,58,-85,100,-73,-21,-10,-93,58,42],#[55,-16,62,-56,-20,49,14,35,-18,-100,25,27],#[2,-11,-15,-38,20,-100,91,-37,41,-46,-23,22],#[65,-41,-41,65,-23,62,52,-11,-32,-57,13,100],#[19,-7,-7,19,-8,100,43,32,-63,-44,10,25],#[20,32,32,20,55,46,-92,-35,-65,100,-15,37]],ps:=[(.pivot 31 6,0,20),(.pivot 63 6,21,20),(.pivot 302 9,24,19),(.pivot 339 3,26,16),(.pivot 812 1,22,19),(.pivot 3281 9,19,24),(.thin 3410,28,0),(.tangent 3392 640 35,21,0),(.tangent 83 132 32,18,0)],ts:=[1140346368,408970752,2224077312,1492698624,3509113344,535607811,94422531,2182404099,635476998,462463494,276079113,89694732,121944588,221793807,265864719,137679375,498653199,213949458,806920722,103064085,1999944216,166763547,173070363,339778590,294167070,304396830,185637921,59023905,59816484,188780583,191142951,924885543,401123367,271374375,187997226,308322861,355511856,348432435,94411830,1085329977,107781180,692107839,363371586,629979717,559210056,276077643,2093529675,160487499,617398350,744013905,287889489,647281236,140035668,300473940,169921623,120379479,865130586,802217562,606396000,228117603,128245347,1031854182,2205997161,113246209,121896964,574881799,30670858,270532621,432537616,23935057922,786432000005,4865654792,542129258507,96658784270,62122622993,566715482132,45649231895,30571757594]}) (.split 191 (.leaf {ix:=[3,4,5,10,11,13,14,18,21,22,23,24,25,26,30,31,32,33,35,38,39,40,41,42,44,45,46,48,49,52,53,54,55],sq:=[#[15,-36,12,47,-29,11,32,9,-28,-49,-10,100],#[10,23,51,82,-31,80,-100,-8,-51,49,-16,-16],#[29,73,37,47,-61,75,-100,-64,22,-30,38,-9],#[44,-91,21,-100,15,-64,97,67,-28,-62,27,20],#[62,-15,20,-100,1,-3,39,62,-32,-81,57,-19],#[42,-79,-81,100,-8,-7,14,22,1,-13,25,-36],#[5,7,15,29,-7,-78,-100,-1,-17,91,9,-13]],ps:=[(.pivot 63 6,21,20),(.pivot 173 9,29,28),(.pivot 339 3,26,16),(.pivot 151 6,29,18),(.pivot 812 1,22,19),(.pivot 3394 9,28,29),(.pivot 3410 9,28,29),(.pivot 3520 9,23,21),(.pivot 3880 6,18,29),(.pivot 3968 6,20,21)],ts:=[356287488,589850115,1826125827,1760861187,291807747,3318787587,201349638,425491974,2432469510,1003528710,2080158726,73958409,70013964,54296076,1309450764,452241420,600880140,38582796,490767375,1197785106,918597141,1231601685,514375704,574930971,196657182,98325537,177767457,831307809,2547293220,1609869348,189576228,777830436,417629223,560770602,171491373,727483440,1403034675,371229750,2002289721,1252835385,181711932,636263487,364161087,1136438847,40939074,834114,1203290178,782549061,913880136,359445579,950059083,1136434254,1067229774,4194088014,76328529,670086228,1658631255,412924509,641728513,794296324,98304007,168296458,561512461,461635600,294125587,26197622786,95987171333,786432000008,737474248715,471603609614,106429415441,84724678676,14505738263,24905515034,510135631901]}) (.leaf {ix:=[4,5,10,11,19,24,25,28,30,31,32,33,38,39,40,41,42,46,48,49,52,53,54,55],sq:=[#[10,23,51,82,-31,80,-100,-8,-51,49,-16,-16],#[60,18,73,20,-93,64,-36,-7,-24,-100,22,80],#[44,-91,21,-100,15,-64,97,67,-28,-62,27,20],#[56,16,85,84,-64,100,-88,19,-90,-41,15,51],#[51,-6,-6,18,-15,48,-9,83,-83,-91,100,-31],#[34,23,-9,-15,33,41,23,40,-23,-100,31,80],#[55,37,-2,-18,36,78,5,19,-32,-100,72,24],#[77,52,21,-15,10,9,-18,27,-54,-100,53,33],#[46,3,-10,-30,-2,41,53,52,-40,-100,32,6],#[37,27,49,65,24,28,-100,31,-83,7,24,-16]],ps:=[(.pivot 63 6,21,20),(.pivot 302 9,24,19),(.pivot 339 3,26,16),(.pivot 812 1,22,19),(.pivot 3281 9,19,24),(.pivot 3748 3,16,26),(.pivot 3792 0,27,24),(.pivot 3904 7,29,21),(.tangent 209 6 35,18,0),(.tangent 149 552 32,28,0),(.tangent 83 132 31,18,0),(.tangent 83 264 32,16,0),(.tangent 149 66 33,18,0),(.tangent 322 25 35,16,0)],ts:=[2459966976,287058432,359416320,482892288,7872996864,6764918784,4482671619,30687747,2121028611,1381793283,280791555,17324550,125864454,10245129,346057737,31489545,87317004,456926223,2162709519,3021496335,4260920847,2837481999,821056530,6974888466,2190239250,762872850,151805973,777027093,25987605,2541771288,1236297240,26766360,4744731,702306846,887121438,506485281,1617715233,3434371620,1572099111,56646186,4366296618,3077339178,963405357,6156221997,2448188976,99118131,5115772467,5550672435,4749366,2242149945,589072953,580419132,1385728572,1899233281,73924612,90439687,579600394,13369357,279183376,273678355,295698454,417595417,327942172,263472021506,437037563909,767136104456,786432000011,68344086542,12098469905,7914651668,475446902807,85233500186,53569388573,18269601824,173490831395,133194842150,16930308137]})))) (.leaf {ix:=[3,4,5,9,11,13,15,17,18,19,23,24,25,27,28,29,30,32,33,36,37,38,39,40,41,42,43,44,46,47,48,49,50,51,52],sq:=[],ps:=[(.pivot 31 6,0,20),(.pivot 83 8,2,26),(.pivot 302 9,24,19),(.pivot 338 0,25,26),(.pivot 812 1,22,19),(.paired 209 46 #[100,50,50,50,81,50,42,45,50,50,50,50],0,0),(.tangent 209 6 35,18,0)],ts:=[5050509312,1121498115,1491878406,14241532422,3116674566,1905575430,4308126729,6674476044,124291596,18897211407,3116665362,7261178901,35661588504,4545629208,4488990747,124291614,1034964513,1203262497,2214617121,6151497249,4238117409,21820379169,880065057,3116648484,3201595428,3116665380,2301927972,1697157159,16998779943,29359104042,13920669738,788822061,9132862512,3116665392,9474187824,4775258160,5097696816,4260925491,8318134323,11496096822,10255111734,6674494518,6042992694,1121502774,17654664246,2868947001,2546519097,4323052092,7157365308,10015248447,1900849215,5431928898,2537077314,1179689541,4238134341,12953369163,1801763406,8885151828,6925369437,8878869606,7404641058818,7864320000005,1268598964232,1297664704523,2766206926862,31070355473,1793217527828]})) (.leaf {ix:=[3,5,10,11,12,13,15,16,20,22,23,24,25,26,27,28,29,30,31,32,33,34,37,38,39,40,41,42,44,45,46,47,48,50,51],sq:=[#[46,-30,-30,-46,66,-24,-2,100,-60,-19,57,-19],#[73,36,36,-3,37,-84,48,-36,-14,-27,-94,-100]],ps:=[(.pivot 31 6,0,20),(.pivot 82 8,2,25),(.pivot 322 4,6,25),(.pivot 1233 1,19,22),(.pivot 3520 9,23,21),(.thin 95,20,0)],ts:=[33865728,6329859,5538822,28348425,45651465,71605257,11845641,26002953,26004492,118791183,7104018,90491922,26764821,65319957,34626072,262694424,1612824,83414040,14181915,84186651,32283675,135312411,18140187,26784798,20499486,180896289,53503521,207656481,237542433,12632097,15780897,4758564,4770852,81040935,55882791,55076394,27555882,88132650,8673837,811053,13400109,75543597,2383920,50370096,826416,32295984,50374707,21278259,5552691,17350707,30716982,4752441,36228153,48010815,105421887,88912959,11056194,25990725,18126408,3978312,19710024,3196488,56667723,107785806,25208913,216318048,17352288,3932161,3932164,78643200002,15735717893,36120035336,41853911051,8584691726,24081334289]})) (.leaf {ix:=[0,3,13,14,15,16,17,18,19,20,21,22,23,24,25,26,29,30,31,34,35,36,40,41,42,46,47,50],sq:=[],ps:=[(.pivot 31 6,0,20),(.pivot 47 8,1,24),(.pivot 63 9,21,23),(.thin 347,16,0),(.thin 95,20,0),(.tangent 298 81 37,16,0)],ts:=[59794944,90473472,9458691,143165958,57451014,33842697,174623241,65315337,188779020,17342988,145516047,159679503,71606799,73164306,110913045,11831829,116430357,44075544,81036315,27560478,44075553,44075556,162046500,123491367,255624231,91263015,63722538,54299178,86547498,4757037,15753264,100704816,61369395,61374003,14192691,15764022,142382646,162046518,205297209,162046521,205297212,142382655,52732482,202939461,27563592,44080203,65315406,78643200002,62714019845,5379981320,7984644107,10509090830,9436397585]})))) (.leaf {ix:=[0,3,4,9,10,11,13,15,18,19,20,21,22,23,24,25,26,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47],sq:=[#[5,-7,-7,4,20,9,-71,48,-34,8,55,100],#[32,15,15,17,23,-4,54,-11,-22,-24,-100,-55]],ps:=[(.pivot 31 5,0,21),(.pivot 31 6,0,20),(.pivot 47 4,1,21),(.thin 347,16,0),(.thin 215,18,0),(.thin 814,19,0),(.thin 95,20,0),(.paired 31 2848 #[18,50,58,90,0,50,50,50,50,50,50,50],0,0)],ts:=[40934400,63748608,59791875,23617539,53515779,19700739,36228099,29151750,1620489,809484,5544972,8696844,4753935,10260495,826383,40152591,25193490,1609746,3978258,2403861,37016088,22066203,14995995,92057118,5541921,137671713,25996836,26794020,19716135,78664746,4746282,149466666,78689322,1599021,67660845,821805,65319981,44069424,28342320,27558960,26775600,14201904,49600560,96786483,114087990,5541945,21273657,6343737,42521145,16568892,1619007,3179586,2396226,2410050,64541250,21289026,841797,3981384,29938248,4773960,14989902,74757201,48027729,62969940,2410071,14155777,12582916,22527344642,50716213253,12969836552,40423391243,20847525902,78643200017,16865820692,110100503]}))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B1Child30_Chunk_6

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1.H1 := by
  intro w hprof hsmall
  by_contra bad0
  obtain ⟨nn, atom, alpha, ord, _hall, edit⟩ := hprof
  have pr : B1Child30_TwelveContextB30.Profile w := by
    refine ⟨nn, fun i => (atom i).le, ?_, ord, ?_⟩
    · intro m hm
      have q := alpha m (fun i j hi hj => hm i j hi hj)
      simpa only [B1Child30_HostPhysical29.massEq, B1Child30_HostPhysical29.sites, B1Child30_H14Moment.totalW] using q.le
    · intro C
      unfold B1Child30_H14Moment.totalW B1Child30_H14Moment.qval
      refine lt_of_lt_of_eq (edit C) ?_
      congr 1
  have bad : ¬ B1Child30_ErdosPhysicalShrink25.Sol B1Child30_TwelveRawB30.mat w := by
    intro hsol
    apply bad0
    obtain ⟨x, hbox, hsum, hpay⟩ := hsol
    exact ⟨x, hbox, hsum, hpay⟩
  have h0 : B1Child30_TwelveContextB30.PathSmall w [3748] := by
    intro m hm
    have q := hsmall m hm
    simpa only [B1Child30_TwelvePhysicalB30.TwelveSmallB30, B1Child30_HostPhysical29.massEq, B1Child30_HostPhysical29.sites, B1Child30_H14Moment.totalW] using q
  rcases B1Child30_TwelveContextB30.branch w 223 with hL_1 | hR_1
  · have gL_1 := B1Child30_TwelveContextB30.addPath w [3748] h0 223 hL_1
    exact B1Child30_Chunk_0.closed w pr bad gL_1
  · have gR_1 := B1Child30_TwelveContextB30.addPath w [3748] h0 3872 hR_1
    rcases B1Child30_TwelveContextB30.branch w 215 with hL_2 | hR_2
    · have gL_2 := B1Child30_TwelveContextB30.addPath w [3748, 3872] gR_1 215 hL_2
      exact B1Child30_Chunk_1.closed w pr bad gL_2
    · have gR_2 := B1Child30_TwelveContextB30.addPath w [3748, 3872] gR_1 3880 hR_2
      rcases B1Child30_TwelveContextB30.branch w 814 with hL_3 | hR_3
      · have gL_3 := B1Child30_TwelveContextB30.addPath w [3748, 3872, 3880] gR_2 814 hL_3
        exact B1Child30_Chunk_2.closed w pr bad gL_3
      · have gR_3 := B1Child30_TwelveContextB30.addPath w [3748, 3872, 3880] gR_2 3281 hR_3
        rcases B1Child30_TwelveContextB30.branch w 95 with hL_4 | hR_4
        · have gL_4 := B1Child30_TwelveContextB30.addPath w [3748, 3872, 3880, 3281] gR_3 95 hL_4
          rcases B1Child30_TwelveContextB30.branch w 213 with hL_5 | hR_5
          · have gL_5 := B1Child30_TwelveContextB30.addPath w [3748, 3872, 3880, 3281, 95] gL_4 213 hL_5
            rcases B1Child30_TwelveContextB30.branch w 1237 with hL_6 | hR_6
            · have gL_6 := B1Child30_TwelveContextB30.addPath w [3748, 3872, 3880, 3281, 95, 213] gL_5 1237 hL_6
              exact B1Child30_Chunk_3.closed w pr bad gL_6
            · have gR_6 := B1Child30_TwelveContextB30.addPath w [3748, 3872, 3880, 3281, 95, 213] gL_5 2858 hR_6
              exact B1Child30_Chunk_4.closed w pr bad gR_6
          · have gR_5 := B1Child30_TwelveContextB30.addPath w [3748, 3872, 3880, 3281, 95] gL_4 3882 hR_5
            exact B1Child30_Chunk_5.closed w pr bad gR_5
        · have gR_4 := B1Child30_TwelveContextB30.addPath w [3748, 3872, 3880, 3281] gR_3 4000 hR_4
          exact B1Child30_Chunk_6.closed w pr bad gR_4
