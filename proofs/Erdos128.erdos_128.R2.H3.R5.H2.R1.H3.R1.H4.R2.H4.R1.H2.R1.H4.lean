import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1
import Mathlib

-- Step Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R2.H4.R1.H2.R1.H4: hypothesis H4 of reduction Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R2.H4.R1.H2.R1
-- Credit: @huurou
-- Adapted packed-radix 12-site verification infrastructure from merged Chvatal-host certificate and sibling H1/H2 proofs:
-- Source: proofs/Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R2.H4.R1.H1.R1.H4.lean (@damred, @planet-poler-egion #402645, J. Nunez Gallego-Albertos)
-- Source: proofs/Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R2.H4.R1.H2.R1.H1.lean (@huurou)
-- Source: proofs/Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean (@huurou)
/-
Exact 99-leaf certificate for region H4 (`path = [347, 2724, 2403]`) of the second weighted 12-site spectral host
(`TwelveRawB30`), combining pivot, thin, tangent, symmetric paired-shore, and C5-edit-defect
physical inequalities with signed 128-bit radix-packed RLT + SOS verification in Lean's kernel.
-/

namespace B4Child30_TwelveRawB30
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
end B4Child30_TwelveRawB30

namespace B4Child30_TwelveRawTermsB30
open B4Child30_TwelveRawB30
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
end B4Child30_TwelveRawTermsB30

namespace B4Child30_ErdosGramLanes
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
end B4Child30_ErdosGramLanes

namespace B4Child30_H14Moment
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
end B4Child30_H14Moment

namespace B4Child30_ErdosPhysicalShrink25
open Finset B4Child30_H14Moment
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
 have mass : totalW (B4Child30_H14Moment.restrict S w)=lval (indicator S) w := (indicatorL S w).symm
 apply scaleDown A w (B4Child30_H14Moment.restrict S w) nn
 · intro i;by_cases mem:i∈S <;> simp [B4Child30_H14Moment.restrict,mem,nn]
 · rw[mass];exact big
 · rw[mass,←maskQ];exact h
end B4Child30_ErdosPhysicalShrink25

namespace B4Child30_ErdosPhysicalTangent25
open Finset B4Child30_H14Moment B4Child30_ErdosPhysicalShrink25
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
end B4Child30_ErdosPhysicalTangent25

namespace B4Child30_ErdosPairedShore25
open Finset B4Child30_H14Moment B4Child30_ErdosPhysicalShrink25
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
end B4Child30_ErdosPairedShore25

namespace B4Child30_ErdosPairedMatrix25
open Finset B4Child30_H14Moment
variable {n:ℕ}
def rest(M L:Finset (Fin n)):=univ\(M∪L)
def cross(A:Mat n)(M L:Finset (Fin n))(t:Vec n):Mat n:=fun i j=> if i∈M ∧ j∈L then (t i)^2*A i j else 0
private theorem crossValue(A:Mat n)(M L:Finset (Fin n))(t:Vec n)(w:Wt n):qval (cross A M L t) w=
 ∑i,B4Child30_H14Moment.restrict M w i*(t i:ℝ)^2*dotA A i (B4Child30_H14Moment.restrict L w):=by
 unfold qval dotA;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _
 by_cases mm:i∈M <;> by_cases ll:j∈L <;> simp [cross,B4Child30_H14Moment.restrict,mm,ll]
 ring
def margin(A:Mat n)(M L:Finset (Fin n))(t:Vec n):Mat n:=fun i j=>
 10000*(masked A L i j+masked A (rest M L) i j)+2*(cross A M L t i j+cross A M (rest M L) (fun k=>100-t k) i j)+(-400)*normMat n i j
def Compatible(A:Mat n)(M L:Finset (Fin n)):Prop:=Disjoint M L ∧ ∀i∈M,∀j∈M,A i j=0
theorem necessary(A:Mat n)(sy:∀i j,A i j=A j i)(an:∀i j,0≤ A i j)(M L:Finset (Fin n))(t:Vec n)(c:Compatible A M L)(w:Wt n)(nn:∀i,0≤ w i)(bad:¬B4Child30_ErdosPhysicalShrink25.Sol A w):0< qval (margin A M L t) w:=by
 let R:=rest M L
 have rn(X:Finset (Fin n))(i):0≤ B4Child30_H14Moment.restrict X w i:=by by_cases h:i∈X <;> simp[B4Child30_H14Moment.restrict,h,nn i]
 have partition(i):w i=B4Child30_H14Moment.restrict L w i+B4Child30_H14Moment.restrict R w i+B4Child30_H14Moment.restrict M w i:=by
  by_cases mm:i∈M
  · have ll:i∉L:=Finset.disjoint_left.mp c.1 mm;simp [B4Child30_H14Moment.restrict,R,rest,mm,ll]
  · by_cases ll:i∈L <;> simp [B4Child30_H14Moment.restrict,R,rest,mm,ll]
 have independent(i j):A i j=0 ∨ B4Child30_H14Moment.restrict M w i=0 ∨ B4Child30_H14Moment.restrict M w j=0:=by
  by_cases mi:i∈M
  · by_cases mj:j∈M
    · exact Or.inl (c.2 i mi j mj)
    · exact Or.inr (Or.inr (by simp[B4Child30_H14Moment.restrict,mj]))
  · exact Or.inr (Or.inl (by simp[B4Child30_H14Moment.restrict,mi]))
 have pp:=B4Child30_ErdosPairedShore25.paired A sy an w (B4Child30_H14Moment.restrict L w) (B4Child30_H14Moment.restrict R w) (B4Child30_H14Moment.restrict M w) (fun i=>(t i:ℝ)/100) (rn _) (rn _) (rn _) partition independent bad
 have total:10000*(∑i,B4Child30_H14Moment.restrict M w i*((t i/100:ℝ)^2*dotA A i (B4Child30_H14Moment.restrict L w)+(1-(t i:ℝ)/100)^2*dotA A i (B4Child30_H14Moment.restrict R w)))=
  (∑i,B4Child30_H14Moment.restrict M w i*(t i:ℝ)^2*dotA A i (B4Child30_H14Moment.restrict L w))+(∑i,B4Child30_H14Moment.restrict M w i*((100-t i:ℤ):ℝ)^2*dotA A i (B4Child30_H14Moment.restrict R w)):=by
  rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;push_cast;ring
 dsimp only [R] at pp total
 push_cast at total
 unfold margin;rw[valAdd,valAdd,valScale,valScale,valScale,valAdd,valAdd,maskQ,maskQ,crossValue,crossValue,valNorm];push_cast;nlinarith only[pp,total]
end B4Child30_ErdosPairedMatrix25

namespace B4Child30_HostPhysical29
open Finset B4Child30_H14Moment B4Child30_ErdosPhysicalShrink25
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
 qval (crossMask A s t) w=2*form A (B4Child30_H14Moment.restrict (sites s) w) (B4Child30_H14Moment.restrict (sites t) w):=by
 have de:crossMask A s t=fun i j=>(if i∈sites s ∧ j∈sites t then A i j else 0)+(if i∈sites t ∧ j∈sites s then A i j else 0):=by
  funext i j
  by_cases a:i∈sites s <;> by_cases b:i∈sites t <;> by_cases c:j∈sites s <;> by_cases d:j∈sites t <;> simp [crossMask,a,b,c,d]
  all_goals exact False.elim (disjoint_left.mp dis a b)
 rw[de,valAdd]
 have h(u v:ℕ):qval (fun i j=> if i∈sites u ∧ j∈sites v then A i j else 0) w=form A (B4Child30_H14Moment.restrict (sites u) w) (B4Child30_H14Moment.restrict (sites v) w):=by
  unfold qval form;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  by_cases a:i∈sites u <;> by_cases b:j∈sites v <;> simp[B4Child30_H14Moment.restrict,a,b]
 rw[h,h,formSwap A sy];ring
theorem indepZero(A:Mat n)(s:ℕ)(w:Wt n)(ind:∀i∈sites s,∀j∈sites s,A i j=0):qval A (B4Child30_H14Moment.restrict (sites s) w)=0:=by
 rw[←maskQ];have e:masked A (sites s)=fun _ _=>0:=by
  funext i j;by_cases a:i∈sites s <;> by_cases b:j∈sites s <;> simp [masked,a,b,ind]
 rw[e];simp[qval]
end B4Child30_HostPhysical29

namespace B4Child30_TwelvePackedB30
open Finset B4Child30_H14Moment B4Child30_ErdosGramLanes B4Child30_TwelveRawB30 B4Child30_TwelveRawTermsB30
lemma encEq {n:ℕ}(b:ℤ)(f:Fin n→ℤ):encFast n b f=enc b f:=by
 induction n with
 | zero=> simp[encFast,enc]
 | succ n ih=> rw[encFast,encSucc,ih];ring
lemma matEq(f:Mat):matFast f=encMat radix f:=by unfold matFast encMat;simp_rw[encEq]
lemma symCodeEq(u v:Row):codeSym (vec u) (vec v)=encMat radix (B4Child30_H14Moment.sym u v):=by
 unfold codeSym vec;simp_rw[encEq];rw[←matSym];congr 1;funext i j;unfold B4Child30_H14Moment.sym;ring
lemma encSum {T:Type}(ls:List T)(f:T→ Mat):encMat radix (qsum ls f)=(ls.map (fun t=> encMat radix (f t))).sum:=by
 induction ls with
 | nil=> simp[qsum,encMat,enc]
 | cons x xs ih=>
  have e:qsum (x::xs) f=fun i j=> f x i j+qsum xs f i j:=by funext i j;simp[qsum]
  rw[e,matAdd,ih];rfl
lemma getMem {α:Type}(ls:List α)(k:ℕ)(v:α)(h:k< ls.length):(ls[k]?.getD v)∈ls:=by rw[List.getElem?_eq_getElem h];simp
lemma getVec(B:List Row)(k:ℕ)(h:k< B.length):(B.map vec)[k]?.getD (0,0)=vec (B4Child30_TwelveRawB30.get B k):=by unfold B4Child30_TwelveRawB30.get;rw[List.getElem?_map,List.getElem?_eq_getElem h];rfl
lemma getPhys(ps:List Phys)(k:ℕ)(h:k< ps.length):(ps.map (fun q=> matFast (pmat q)))[k]?.getD 0=matFast (pmat (ps[k]?.getD (.thin 0))):=by rw[List.getElem?_map,List.getElem?_eq_getElem h];rfl
lemma rawSym(u v:Row):B4Child30_TwelveRawB30.sym u v=B4Child30_H14Moment.sym u v:=rfl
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
lemma bitBound(m:ℕ)(i:Site):0≤ B4Child30_TwelveRawB30.bit m i∧B4Child30_TwelveRawB30.bit m i≤1:=by unfold B4Child30_TwelveRawB30.bit;split <;> norm_num
lemma edgeBound(i j:Site):0≤ B4Child30_TwelveRawB30.mat i j∧B4Child30_TwelveRawB30.mat i j≤1:=by unfold B4Child30_TwelveRawB30.mat;split <;> norm_num
lemma nbrBound(m:ℕ)(i j:Site):0≤ B4Child30_TwelveRawB30.nbr m i j∧B4Child30_TwelveRawB30.nbr m i j≤1:=by unfold B4Child30_TwelveRawB30.nbr;split <;> simp [edgeBound]
lemma maskBound(m:ℕ)(i j:Site):0≤ B4Child30_TwelveRawB30.masked m i j∧B4Child30_TwelveRawB30.masked m i j≤1:=by unfold B4Child30_TwelveRawB30.masked;split <;> simp [edgeBound]
lemma crossBound(a b:ℕ)(i j:Site):0≤ B4Child30_TwelveRawTermsB30.cross a b i j∧B4Child30_TwelveRawTermsB30.cross a b i j≤1:=by unfold B4Child30_TwelveRawTermsB30.cross;split <;> simp [edgeBound]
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
   change -25000≤ B4Child30_TwelveRawB30.badPivot (m,k) i j ∧ B4Child30_TwelveRawB30.badPivot (m,k) i j≤25000
   unfold B4Child30_TwelveRawB30.badPivot B4Child30_TwelveRawB30.sym B4Child30_TwelveRawB30.one
   constructor <;> nlinarith only[a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2,h.1,h.2,u.1,u.2,z.1,z.2]
 | thin m=>
   have a:=bitBound m i;have b:=bitBound m j;have c:=maskBound m i j;have u:=productOne _ _ a b
   change -25000≤ B4Child30_TwelveRawB30.thin m i j∧B4Child30_TwelveRawB30.thin m i j≤25000
   unfold B4Child30_TwelveRawB30.thin B4Child30_TwelveRawB30.sym
   constructor <;> nlinarith only[a.1,a.2,b.1,b.2,c.1,c.2,u.1,u.2]
 | tangent a b t=>
   have ht:t<50:=v
   have htn:0≤(t:ℤ):=by positivity
   have htl:(t:ℤ)<50:=by exact_mod_cast ht
   have ai:=bitBound a i;have aj:=bitBound a j;have bi:=bitBound b i;have bj:=bitBound b j;have c:=crossBound a b i j
   have r:|50-(t:ℤ)|≤50:=abs_le.mpr (by omega)
   have r2:(50-(t:ℤ))^2≤2500:=by have q:=abs_le.mp r;nlinarith only[q.1,q.2,mul_nonneg (by omega:0≤50-(50-(t:ℤ))) (by omega:0≤50+(50-(t:ℤ)))]
   have p1:0≤(50-(t:ℤ))^2*B4Child30_TwelveRawTermsB30.cross a b i j:=mul_nonneg (sq_nonneg _) c.1
   have p2:(50-(t:ℤ))^2*B4Child30_TwelveRawTermsB30.cross a b i j≤2500:=by have q:=mul_le_mul_of_nonneg_left c.2 (sq_nonneg (50-(t:ℤ)));simpa using q.trans (by simpa using r2)
   have x:|50-2*(t:ℤ)+100*B4Child30_TwelveRawB30.bit a i|≤150:=abs_le.mpr (by constructor <;> linarith only[ai.1,ai.2,htn,htl])
   have y:|50-2*(t:ℤ)+100*B4Child30_TwelveRawB30.bit a j|≤150:=abs_le.mpr (by constructor <;> linarith only[aj.1,aj.2,htn,htl])
   have p3:|B4Child30_TwelveRawB30.bit b i*(50-2*(t:ℤ)+100*B4Child30_TwelveRawB30.bit a j)|≤150:=by rw[abs_mul,abs_of_nonneg bi.1];exact (mul_le_mul bi.2 y (abs_nonneg _) (by norm_num:(0:ℤ)≤1)).trans_eq (by ring)
   have p4:|B4Child30_TwelveRawB30.bit b j*(50-2*(t:ℤ)+100*B4Child30_TwelveRawB30.bit a i)|≤150:=by rw[abs_mul,abs_of_nonneg bj.1];exact (mul_le_mul bj.2 x (abs_nonneg _) (by norm_num:(0:ℤ)≤1)).trans_eq (by ring)
   have q3:=abs_le.mp p3;have q4:=abs_le.mp p4
   change -25000≤ tangentMat a b t i j∧tangentMat a b t i j≤25000
   unfold tangentMat B4Child30_TwelveRawB30.sym;constructor <;> linarith only[p1,p2,q3.1,q3.2,q4.1,q4.2]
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
   unfold pairedMat pairedCrossSym B4Child30_TwelveRawB30.masked
   simp only[restBit]
   cases hmi:m.testBit i.val <;> cases hmj:m.testBit j.val <;> cases hli:l.testBit i.val <;> cases hlj:l.testBit j.val
   all_goals simp [hmi,hmj,hli,hlj] at di dj ⊢
   all_goals constructor <;> nlinarith only[e1.1,e1.2,e2.1,e2.2,ti.1,ti.2,tj.1,tj.2,ci.1,ci.2,cj.1,cj.2]
 | defect c=>
   change -25000≤ defectMat c i j∧defectMat c i j≤25000
   unfold defectMat;split <;> norm_num

lemma rowAbs(r:Row)(h:rowOK r)(i:Site):|r i|≤101:=abs_le.mpr (h i)
lemma symBound(a b:Row)(ha:rowOK a)(hb:rowOK b)(i j:Site):|B4Child30_TwelveRawB30.sym a b i j|≤25000:=by
 unfold B4Child30_TwelveRawB30.sym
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
end B4Child30_TwelvePackedB30

namespace B4Child30_TwelvePhysicalB30
open Finset B4Child30_H14Moment B4Child30_HostPhysical29 B4Child30_ErdosPhysicalShrink25 B4Child30_TwelveRawTermsB30
open B4Child30_TwelveRawB30 (Site Row mat adj bit defectLabel colOf row)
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
lemma crossEq(a b:ℕ):B4Child30_TwelveRawTermsB30.cross a b=B4Child30_HostPhysical29.crossMask mat a b:=by
 funext i j;unfold B4Child30_TwelveRawTermsB30.cross B4Child30_HostPhysical29.crossMask B4Child30_HostPhysical29.sites
 simp only[mem_filter,mem_univ,true_and,Bool.or_eq_true,Bool.and_eq_true]
lemma bitEq(a:ℕ):B4Child30_TwelveRawB30.bit a=B4Child30_HostPhysical29.vmask (n:=12) a:=by
 funext i;unfold B4Child30_TwelveRawB30.bit B4Child30_HostPhysical29.vmask B4Child30_H14Moment.indicator B4Child30_HostPhysical29.sites;simp
lemma badPivotEq(m:ℕ)(k:Site):B4Child30_TwelveRawB30.badPivot (m,k)=B4Child30_HostPhysical29.pivotRow mat m k:=by
 funext i j
 unfold B4Child30_TwelveRawB30.badPivot B4Child30_HostPhysical29.pivotRow B4Child30_H14Moment.cand B4Child30_TwelveRawB30.masked B4Child30_TwelveRawB30.nbr B4Child30_TwelveRawB30.sym B4Child30_TwelveRawB30.one B4Child30_TwelveRawB30.bit B4Child30_H14Moment.masked B4Child30_H14Moment.nbrMask B4Child30_H14Moment.indicator B4Child30_H14Moment.sym sites B4Child30_H14Moment.normMat
 simp only[mem_filter,mem_univ,true_and,Bool.and_eq_true]
 by_cases hi:m.testBit i.val=true <;> by_cases hj:m.testBit j.val=true <;> simp[hi,hj] <;> ring
lemma thinEq(m:ℕ):B4Child30_TwelveRawB30.thin m=B4Child30_HostPhysical29.thinRow mat m:=by
 funext i j
 unfold B4Child30_TwelveRawB30.thin B4Child30_HostPhysical29.thinRow B4Child30_TwelveRawB30.masked B4Child30_TwelveRawB30.sym B4Child30_TwelveRawB30.bit B4Child30_H14Moment.masked B4Child30_HostPhysical29.vmask B4Child30_H14Moment.indicator B4Child30_H14Moment.sym sites
 simp only[mem_filter,mem_univ,true_and,Bool.and_eq_true]
 by_cases hi:m.testBit i.val=true <;> by_cases hj:m.testBit j.val=true <;> simp[hi,hj] ;ring
set_option maxHeartbeats 3000000 in
theorem tangentSound(w:Weights)(nn:∀i,0≤ w i)(bad:¬Sol mat w)(a b t:ℕ)(ia:Indep a)(ib:Indep b)(d:disj a b)(ht:t<50)(cov:totalW w≤2*(mass a w+mass b w)):0< qval (tangentMat a b t) w:=by
 let u:=B4Child30_H14Moment.restrict (sites a) w
 let v:=B4Child30_H14Moment.restrict (sites b) w
 have dj:Disjoint (sites a:Finset Site) (sites b):=by
  apply disjoint_left.mpr;intro j hj hk
  exact Bool.noConfusion ((d j (mem_filter.mp hj).2).symm.trans (mem_filter.mp hk).2)
 have un:∀i,0≤ u i:=by intro i;by_cases h:i∈sites a <;> simp[u,B4Child30_H14Moment.restrict,h,nn]
 have vn:∀i,0≤ v i:=by intro i;by_cases h:i∈sites b <;> simp[v,B4Child30_H14Moment.restrict,h,nn]
 have box(i):u i+v i≤ w i:=by
  by_cases h:i∈sites a
  · have no:i∉sites b:=fun q=> disjoint_left.mp dj h q
    simp[u,v,B4Child30_H14Moment.restrict,h,no]
  · by_cases j:i∈sites b <;> simp[u,v,B4Child30_H14Moment.restrict,h,j,nn]
 have um:totalW u=mass a w:=(indicatorL (sites a) w).symm
 have vm:totalW v=mass b w:=(indicatorL (sites b) w).symm
 have za:qval mat u=0:=indepZero mat a w (by intro i hi j hj;exact ia i j (mem_filter.mp hi).2 (mem_filter.mp hj).2)
 have zb:qval mat v=0:=indepZero mat b w (by intro i hi j hj;exact ib i j (mem_filter.mp hi).2 (mem_filter.mp hj).2)
 have bM:totalW w≤2*(totalW u+totalW v):=by rwa[um,vm]
 have z:=B4Child30_ErdosPhysicalTangent25.tangent mat symm w u v nn un vn box za zb bM bad (t:ℝ) (by exact_mod_cast ht)
 have e:tangentMat a b t=(fun i j=>(50-(t:ℤ))^2*crossMask mat a b i j+(-2)*B4Child30_H14Moment.sym (vmask b) (fun k=>50-2*(t:ℤ)+100*vmask a k) i j):=by
  funext i j;unfold tangentMat B4Child30_TwelveRawB30.sym B4Child30_H14Moment.sym;rw[crossEq,bitEq,bitEq];ring
 rw[e,valAdd,valScale,valScale,valSym,crossEval _ symm _ _ dj]
 have l:lval (fun k:Site=>50-2*(t:ℤ)+100*vmask a k) w=(50-2*(t:ℝ))*totalW w+100*mass a w:=by
  have eq:(fun k:Site=>50-2*(t:ℤ)+100*vmask a k)=(fun k:Site=>(50-2*(t:ℤ))*B4Child30_HostPhysical29.one k+100*vmask a k):=by funext k;simp[B4Child30_HostPhysical29.one]
  rw[eq,lAdd,lScale,lScale,lvalOne,show lval (vmask a) w=mass a w from rfl];push_cast;rfl
 rw[show lval (vmask b) w=mass b w from rfl,l]
 push_cast
 change 0<(50-(t:ℝ))^2*(2*form mat u v)+(-2)*(2*mass b w*((50-2*(t:ℝ))*totalW w+100*mass a w))
 rw[um,vm]at z;nlinarith only[z]
lemma sitesRest(m l:ℕ):(sites (4095 ^^^ (m ||| l)):Finset Site)=B4Child30_ErdosPairedMatrix25.rest (sites m) (sites l):=by
 ext i;simp only[sites,B4Child30_ErdosPairedMatrix25.rest,mem_sdiff,mem_union,mem_filter,mem_univ,true_and,B4Child30_TwelvePackedB30.restBit]
 cases m.testBit i.val <;> cases l.testBit i.val <;> simp
lemma maskedSiteEq(s:ℕ):B4Child30_TwelveRawB30.masked s=B4Child30_H14Moment.masked mat (sites s):=by
 funext i j;unfold B4Child30_TwelveRawB30.masked B4Child30_H14Moment.masked sites
 simp only[mem_filter,mem_univ,true_and,Bool.and_eq_true]
lemma pairedCrossQ(m s:ℕ)(tv:Row)(w:Weights):
 qval (pairedCrossSym m s tv) w=2*qval (B4Child30_ErdosPairedMatrix25.cross mat (sites m) (sites s) tv) w:=by
 have e1:(fun i j:Site=> if m.testBit i.val && s.testBit j.val then (tv i)^2*mat i j else 0)=B4Child30_ErdosPairedMatrix25.cross mat (sites m) (sites s) tv:=by
  funext i j;unfold B4Child30_ErdosPairedMatrix25.cross sites;simp only[mem_filter,mem_univ,true_and,Bool.and_eq_true]
 have e2:(fun i j:Site=> if m.testBit j.val && s.testBit i.val then (tv j)^2*mat j i else 0)=fun i j=> B4Child30_ErdosPairedMatrix25.cross mat (sites m) (sites s) tv j i:=by
  funext i j;unfold B4Child30_ErdosPairedMatrix25.cross sites;simp only[mem_filter,mem_univ,true_and,Bool.and_eq_true]
 unfold pairedCrossSym;rw[valAdd,e1,e2,valSwap];ring
theorem pairedSound(w:Weights)(nn:∀i,0≤ w i)(bad:¬Sol mat w)(m l:ℕ)(t:Array Int)(im:Indep m)(hd:m&&&l=0):0< qval (pairedMat m l t) w:=by
 have comp:B4Child30_ErdosPairedMatrix25.Compatible mat (sites m) (sites l):=by
  refine ⟨?_,fun i hi j hj=> im i j (mem_filter.mp hi).2 (mem_filter.mp hj).2⟩
  apply disjoint_left.mpr;intro i hi hl
  have z:=congrArg (fun q:ℕ=> q.testBit i.val) hd
  rw[Nat.testBit_and,(mem_filter.mp hi).2,(mem_filter.mp hl).2,Nat.zero_testBit]at z;contradiction
 have nec:=B4Child30_ErdosPairedMatrix25.necessary mat symm matNonneg (sites m) (sites l) (row t) comp w nn bad
 have eq:qval (pairedMat m l t) w=qval (B4Child30_ErdosPairedMatrix25.margin mat (sites m) (sites l) (row t)) w:=by
  have e1:pairedMat m l t=fun i j=>(10000*(B4Child30_H14Moment.masked mat (sites l) i j+B4Child30_H14Moment.masked mat (B4Child30_ErdosPairedMatrix25.rest (sites m) (sites l)) i j)+(pairedCrossSym m l (row t) i j+pairedCrossSym m (4095 ^^^ (m ||| l)) (fun k=>100-row t k) i j))+(-400)*normMat 12 i j:=by
   funext i j;unfold pairedMat normMat;rw[maskedSiteEq l,maskedSiteEq (4095 ^^^ (m ||| l)),sitesRest m l];ring
  have e2:B4Child30_ErdosPairedMatrix25.margin mat (sites m) (sites l) (row t)=fun i j=>(10000*(B4Child30_H14Moment.masked mat (sites l) i j+B4Child30_H14Moment.masked mat (B4Child30_ErdosPairedMatrix25.rest (sites m) (sites l)) i j)+2*(B4Child30_ErdosPairedMatrix25.cross mat (sites m) (sites l) (row t) i j+B4Child30_ErdosPairedMatrix25.cross mat (sites m) (B4Child30_ErdosPairedMatrix25.rest (sites m) (sites l)) (fun k=>100-row t k) i j))+(-400)*normMat 12 i j:=by
   funext i j;unfold B4Child30_ErdosPairedMatrix25.margin;ring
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
   change 0< qval (B4Child30_TwelveRawB30.badPivot (m,i)) w
   rw[badPivotEq];exact pivotSound mat symm loop w nn bad _ _ (by simp[sites,ni]) l u
 | thin m=>
   have u:=largeSound w nn S h m v
   change 0< qval (B4Child30_TwelveRawB30.thin m) w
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
end B4Child30_TwelvePhysicalB30

namespace B4Child30_TwelveContradictionB30
open Finset B4Child30_H14Moment B4Child30_HostPhysical29 B4Child30_ErdosPhysicalShrink25 B4Child30_TwelvePackedB30 B4Child30_TwelvePhysicalB30 B4Child30_TwelveRawTermsB30
open B4Child30_TwelveRawB30 (Site Row mat)
def good(w:B4Child30_TwelvePhysicalB30.Weights)(B:List Row):Prop:=∀r∈B,0≤ lval r w
lemma get_good(w:B4Child30_TwelvePhysicalB30.Weights)(B:List Row)(h:good w B)(k:ℕ):0≤ lval (B4Child30_TwelveRawB30.get B k) w:=by
 by_cases hk:k< B.length
 · exact h _ (getMem B _ _ hk)
 · unfold B4Child30_TwelveRawB30.get;rw[List.getElem?_eq_none_iff.mpr (by omega)];simp[lval]
lemma sourceGood(w:B4Child30_TwelvePhysicalB30.Weights)(B sq:List Row)(ps:List Phys)(gb:good w B)(pp:∀p∈ps,0< qval (pmat p) w)(q:Term)(v:valid B sq ps q):0≤ qval (source B sq ps q.1 q.2.1 q.2.2.1) w:=by
 rcases v with ⟨z,a,b⟩|⟨z,a⟩|⟨z,a⟩
 · simp only[source,z,if_true,rawSym,valSym]
   exact mul_nonneg (mul_nonneg (by norm_num) (gb _ (getMem B _ _ a))) (gb _ (getMem B _ _ b))
 · simp only[source,z,Nat.one_ne_zero,if_false,if_true,rawSym,valSym];nlinarith only[sq_nonneg (lval (B4Child30_TwelveRawB30.get sq q.2.1) w)]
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
theorem contradiction(w:B4Child30_TwelvePhysicalB30.Weights)(nn:∀i,0≤ w i)(ec:EditCap w)(bad:¬Sol mat w)(S:List ℕ)(ss:∀m∈S,TwelveSmallB30 w m)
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
end B4Child30_TwelveContradictionB30

namespace B4Child30_TwelveContextB30
open Finset B4Child30_H14Moment B4Child30_HostPhysical29 B4Child30_ErdosPhysicalShrink25 B4Child30_TwelvePhysicalB30 B4Child30_TwelveContradictionB30 B4Child30_TwelveRawTermsB30
open B4Child30_TwelveRawB30 (Site Row mat bit)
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
 have e:(fun i:Site=> c+t*bit m i)=(fun i:Site=> c*B4Child30_HostPhysical29.one i+t*bit m i):=by funext i;simp[B4Child30_HostPhysical29.one]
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
def restrictRows(path:List ℕ)(ix:List ℕ):List Row:=ix.map (B4Child30_TwelveRawB30.get (rows path))
set_option maxHeartbeats 1500000 in
theorem leaf(w:Weights)(pr:Profile w)(bad:¬Sol mat w)(path:List ℕ)(h:PathSmall w path)
 (ix:List ℕ)(sq:List Row)(ps:List Phys)(ts:List Term)
 (pv:∀p∈ps,pvalid (masks path) p)(bb:boundOK (restrictRows path ix) sq ps ts)(num:signCheck (restrictRows path ix) sq ps ts=true):False:=by
 have gb:good w (restrictRows path ix):=by
  intro r hr;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hr
  exact get_good w _ (rowsGood w pr path h) i
 exact contradiction w pr.1 pr.2.2.2.2 bad _ (masksGood w pr path h) _ sq ps ts gb pv bb num
end B4Child30_TwelveContextB30

namespace B4Child30_GramBitLanes30
open B4Child30_ErdosGramLanes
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
end B4Child30_GramBitLanes30

namespace B4Child30_GramBitHadamard30
open B4Child30_ErdosGramLanes B4Child30_GramBitLanes30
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
end B4Child30_GramBitHadamard30

namespace B4Child30_TwelveFastB30
open B4Child30_ErdosPhysicalShrink25 B4Child30_TwelvePhysicalB30 B4Child30_TwelveContextB30 B4Child30_TwelveRawTermsB30 B4Child30_TwelvePackedB30
open B4Child30_H14Moment hiding masked
open B4Child30_TwelveRawB30 (Site Row Mat Code mat row radix pad matFast vec codeSym one bit masked nbr adj gRow thin badPivot encFast)
open B4Child30_ErdosGramLanes B4Child30_GramBitLanes30 B4Child30_GramBitHadamard30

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
 unfold B4Child30_TwelveRawB30.get;rw[List.getElem?_map];cases h:(rows path)[k]? <;> simp [h,vec,encFast]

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
lemma crossSymCodeEq(a b:Nat):crossSymCode a b=encMat radix (fun i j=> mat i j*B4Child30_TwelveRawB30.sym (bit a) (bit b) i j):=by
 unfold crossSymCode;rw[outerCodeEq,outerCodeEq,←matAdd];congr 1;funext i j;unfold B4Child30_TwelveRawB30.sym;ring
def crossCode(a b:Nat):Int:=crossSymCode a b-maskedFast (a&&&b)
lemma crossCodeEq(a b:Nat):crossCode a b=encMat radix (cross a b):=by
 unfold crossCode;rw[crossSymCodeEq,maskedFastEq,matEq,maskedEq]
 have e:cross a b=fun i j=> mat i j*B4Child30_TwelveRawB30.sym (bit a) (bit b) i j+(-1)*(mat i j*(bit (a&&&b) i*bit (a&&&b) j)):=by
  funext i j;unfold cross B4Child30_TwelveRawB30.sym bit;rw[Nat.testBit_and,Nat.testBit_and]
  cases a.testBit i.val <;> cases a.testBit j.val <;> cases b.testBit i.val <;> cases b.testBit j.val <;> simp
  ring
 rw[e,matAdd,matMul];ring
def nbrVec(m:Nat)(j:Site):Code:=maskVec (m&&&gRow j)
lemma nbrVecEq(m:Nat)(j:Site):nbrVec m j=vec (nbr m j):=by unfold nbrVec;rw[maskVecEq,nbrEq]
def pivotFast(m:Nat)(j:Site):Int:=25*(2*maskedFast m+codeSym oneVec (nbrVec m j)-2*codeSym (maskVec m) (nbrVec m j))-2*onesCode
lemma pivotFastEq(m:Nat)(j:Site):pivotFast m j=matFast (badPivot (m,j)):=by
 unfold pivotFast;rw[maskedFastEq,oneVecEq,nbrVecEq,maskVecEq,onesCodeEq,matEq,matEq,matEq,symCodeEq,symCodeEq]
 have e:badPivot (m,j)=fun a b=>25*(2*masked m a b+B4Child30_H14Moment.sym one (nbr m j) a b+(-2)*B4Child30_H14Moment.sym (bit m) (nbr m j) a b)+(-2)*1:=by
  funext a b;unfold badPivot B4Child30_H14Moment.sym B4Child30_TwelveRawB30.sym;ring
 rw[e,matAdd,matMul,matAdd,matAdd,matMul,matMul,matMul];ring
def thinFast(m:Nat):Int:=25*maskedFast m-2*codeSym (maskVec m) (maskVec m)
lemma thinFastEq(m:Nat):thinFast m=matFast (thin m):=by
 unfold thinFast;rw[maskedFastEq,maskVecEq,matEq,matEq,symCodeEq]
 have e:thin m=fun i j=>25*masked m i j+(-2)*B4Child30_H14Moment.sym (bit m) (bit m) i j:=by funext i j;unfold thin B4Child30_H14Moment.sym B4Child30_TwelveRawB30.sym;ring
 rw[e,matAdd,matMul,matMul];ring
def tangentCode(a b t:Nat):Int:=(50-(t:Int))^2*crossCode a b-2*codeSym (maskVec b) (add (scale (50-2*(t:Int)) oneVec) (scale 100 (maskVec a)))
lemma tangentCodeEq(a b t:Nat):tangentCode a b t=matFast (tangentMat a b t):=by
 unfold tangentCode;rw[crossCodeEq,maskVecEq,maskVecEq,←constVec,←vecScale,←vecAdd,symCodeEq,matEq]
 have e:tangentMat a b t=fun i j=>(50-(t:Int))^2*cross a b i j+(-2)*B4Child30_H14Moment.sym (bit b) (fun q=>50-2*(t:Int)+100*bit a q) i j:=by funext i j;unfold tangentMat B4Child30_TwelveRawB30.sym B4Child30_H14Moment.sym;ring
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
 · unfold B4Child30_TwelveRawB30.get;rw[List.getElem?_eq_none_iff.mpr (by omega)];intro i;norm_num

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
end B4Child30_TwelveFastB30

namespace B4Child30_Chunk_0
open B4Child30_TwelveFastB30 B4Child30_TwelveContextB30 B4Child30_TwelveRawB30 B4Child30_ErdosPhysicalShrink25 B4Child30_TwelvePhysicalB30
def path : List Nat := [347, 2724, 2403, 215, 815]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 223 (.leaf {ix:=[7,8,12,13,15,16,17,22,24,25,26,27,29,30,34,35,36,37,38,39,40,41,44,46,47],sq:=[],ps:=[(.pivot 1232 11,10,20),(.pivot 2848 10,11,21),(.pivot 3264 4,12,20),(.pivot 815 11,20,10),(.pivot 815 4,20,12),(.pivot 223 10,21,11),(.defect #[3,3,3,3,1,0,0,4,2,2,4,2],0,0)],ts:=[6519525888,909917184,909924864,7429440003,3336069123,8743583235,39725847567,34570787346,859600917,14252519448,5559301656,34722570264,2021942808,202143768,4144524315,1061715483,5003306526,202145310,454579242,2880723498,19256598570,707814954,8845029930,656703018,4144519725,7126676013,19559377968,1516268595,13949763126,13090191417,202146822,101483532,303596565,303596568,3638854683,404259873,505709604,303596583,1414825002,21278524464,1617724467,909937152,6570674715,606374457,1212713532,1010600511,6418894872,7864320000002,7743019155461,242600902664,1728532709387,4336495362062,4093894459409,74296590356]}) (.leaf {ix:=[2,6,8,12,13,14,16,17,20,22,23,24,25,26,27,28,29,30,31,32,34,35,36,37,38,39,40,41,42,43,44,45,46,47],sq:=[],ps:=[(.pivot 1232 11,10,20),(.pivot 3264 4,12,20),(.pivot 215 3,19,21),(.pivot 815 4,20,12),(.pivot 3872 3,21,19),(.defect #[2,2,2,4,0,4,0,3,2,1,3,1],0,0)],ts:=[112080738816,13245121536,79135547904,4029712899,2686490115,169987318275,1343262726,91504548873,115022011404,66095717391,42012023826,8368439829,11894800920,382998692379,133731992094,13779901470,55057344033,15924489249,36969415713,183224537121,67066174497,5372924964,61786053156,71561412132,93126955044,23518288938,22175063094,9272073273,261397446204,158308800060,148141808703,98985087042,170658926661,91709019720,58763813448,113648117760,2686494723,129766041660,46688939553,4029722154,161442737709,17424232002,150473584200,27933322830,42048990801,17666454540,172169671710,132657755172,4029723687,84042101829,143254139979,77214299223,12014367834,109581482517,5111855655,126221597229,7798307376,123162376764,63987300927,54025566813,57489801249,284082880575,95030132829,215281877088,301402474017,310386673224,127994218062,114524997210,389708564067,62092235243522,52592966369285,78643200000008,44108544737291,68442492764174,40295202833]}))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B4Child30_Chunk_0

namespace B4Child30_Chunk_1
open B4Child30_TwelveFastB30 B4Child30_TwelveContextB30 B4Child30_TwelveRawB30 B4Child30_ErdosPhysicalShrink25 B4Child30_TwelvePhysicalB30
def path : List Nat := [347, 2724, 2403, 215, 3280]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 1239 (.leaf {ix:=[6,8,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,44,45,46,47],sq:=[],ps:=[(.thin 3748,16,0),(.thin 815,20,0),(.pivot 808 11,9,21),(.pivot 2848 3,11,21),(.pivot 1239 3,21,11),(.paired 1232 2816 #[50,50,50,50,29,50,77,79,50,50,100,50],0,0)],ts:=[1228439040,434133507,914661894,519089670,346076166,88124937,88121868,651210252,1862312466,1111272978,1319678994,1649975829,493925397,338207256,119583768,297292827,409777179,3167262,400335390,67674657,704687649,593800740,1486397991,998008362,4971073578,876916266,1096309293,602434605,169901613,540317229,851751984,1203282483,84980790,913880127,69244482,605594190,107785812,1253620239,1223735826,977582628,754235946,1653127725,228899376,280803894,129022521,802208325,712556556,2018033682,338214936,276086823,238338099,29147196,1646837832,62963787,341360718,486064224,940624962,1315753032,103861347,184865289,91279884,791990802,1091621412,2204422698,816370221,1088475696,988598835,1152963141,1334628939,237386072066,786432000005,352652623880,711499186187,219400372238,2240544785]}) (.split 303 (.split 63 (.split 559 (.leaf {ix:=[0,1,2,3,6,11,13,14,22,24,25,26,27,28,29,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50],sq:=[#[81,-100,-83,81,-20,37,26,19,-35,27,-30,-1],#[31,48,40,31,-100,-22,10,24,-24,-15,-26,59],#[23,100,89,-92,-32,-49,-9,18,-51,-7,41,2],#[12,35,100,69,-13,60,-58,-67,18,2,-53,-28]],ps:=[(.pivot 215 10,19,21),(.pivot 3280 9,20,22),(.pivot 3280 8,20,24),(.pivot 2856 10,21,19),(.pivot 303 9,22,20),(.tangent 808 7 34,20,0),(.tangent 3840 192 37,23,0),(.tangent 3712 320 37,23,0),(.tangent 808 7 36,20,0),(.tangent 3840 40 37,19,0)],ts:=[322464771,349997574,500184585,2227975695,895772187,364144167,90468903,586709031,1567392807,143165991,2666038314,203722794,714115632,1324379187,1686144051,76320822,4302606399,2738391618,106206720,2358547998,748721715,244618809,139236927,71603781,85761099,238330377,185639442,102277653,975217179,1126212126,202154541,125870646,694460991,832086594,334275150,676373073,186427401,939042840,2264967195,93628452,223389747,300460095,445163586,530884680,601665039,960278067,788835924,839957025,11057730,127449669,3979857,221823024,531677238,1200930885,1680654408,1582350420,2638530060,6342171,904447524,2536293951,173852229,451462728,77121114,2605499997,786432000002,613796020229,77169426440,352681721867,401045717006,25165825,121896964,70564970513,168784035860,37193515031,386138119,623640586,61760864282,116063207453]}) (.split 1235 (.leaf {ix:=[0,3,4,5,7,8,11,21,24,25,26,31,32,33,34,35,37,38,39,40,41,42,43,44,45,48,49,50,51],sq:=[#[12,-100,-32,24,-88,13,85,56,54,-14,19,-60],#[93,30,-85,100,13,-24,-82,-56,60,51,16,-91],#[100,19,-17,-89,-63,68,2,-54,43,-8,-48,47]],ps:=[(.pivot 347 10,16,17),(.pivot 2724 10,17,16),(.pivot 215 10,19,21),(.pivot 2856 10,21,19),(.pivot 2856 2,21,25),(.pivot 303 9,22,24),(.pivot 63 9,23,24),(.pivot 3536 9,24,22),(.pivot 3280 9,24,22),(.pivot 3520 9,24,23),(.paired 1232 2816 #[50,50,50,50,15,50,50,72,50,50,100,50],0,0),(.defect #[2,2,4,4,2,1,0,2,3,1,3,3],0,0)],ts:=[4293163008,13278930435,5899055622,8035003404,1019228178,12087485970,3458757138,1517058066,1136424981,18154016280,6193961496,3122935323,18131993115,8633481252,27813769767,10292852775,6079150122,18646331958,8630335542,5811763257,434929155,3863772726,424708608,9172191750,17018423847,1748273709,4718627382,7780993593,3018361410,6887608332,5544382479,13643845656,14560825371,9927954465,5270704176,7055904822,7537987641,8819085384,14435784204,7843124760,869832222,7197465624,3262159923,2153290806,10399031823,20344250910,10483966497,3273171507,11048624697,11845280316,7003218495,16824181317,3083642889,12305344536,3347884059,27728062497,14910793776,4018710582,13290743865,3660884028,8465983551,20641523784,21254154324,699012218882,2543391080453,1099505074184,3504922165259,7864320000014,515434610705,2246465814548,426801365015,2856066220058,3963560656925,2614099969,3805544452,8102608903,15285092384,23419158563]}) (.split 814 (.split 223 (.leaf {ix:=[2,3,7,8,11,18,21,22,24,25,26,31,33,34,35,36,37,38,39,41,42,43,44,45,48,49,50,52,53],sq:=[],ps:=[(.pivot 303 9,22,24),(.pivot 3280 9,24,22),(.pivot 3520 9,24,23),(.pivot 3536 0,24,26),(.pivot 2860 10,25,27),(.pivot 2848 10,25,27),(.pivot 814 0,26,24),(.pivot 223 5,27,15),(.pivot 223 10,27,25),(.defect #[1,1,4,4,3,4,3,0,0,2,0,2],0,0)],ts:=[46260317184,2520540675,332680710,14509696521,2558272524,7341361164,26719048716,6226211340,145503762,16088841237,17521732629,10255873560,2464693272,28859708955,6385843227,24830831643,1115189787,3345501726,13708322334,19569595425,8770309671,9323174439,646471719,11244430899,43706774067,10124553270,1340110902,1115192865,7022871567,10391159826,4713120807,4746150954,22473901107,1340113974,17915741250,1115195934,1115195943,2487519795,7355535378,267425298,7210047009,1340118582,20857789446,20234935305,9627540510,2141494311,17915747394,3893666310,6226223628,1115202075,43706786358,16046401548,7772350482,20141352990,2712447009,877040762882,6134600564741,4987701166088,448827752459,3806131912718,541591339025,7864320000020,5529292505111,3990723231770,81988681757]}) (.leaf {ix:=[2,3,4,8,11,18,21,24,25,26,27,28,31,33,34,35,36,37,38,39,40,41,42,44,45,48,49,50,51,52,53],sq:=[#[38,-51,-2,-13,-73,15,47,100,2,42,-92,-48],#[53,-16,25,-7,13,-20,-44,40,-100,-5,27,14],#[3,16,-3,-1,77,-1,-48,-100,-8,-37,81,50],#[55,60,-47,-33,21,-41,-72,-54,0,100,-46,-46],#[52,65,-94,-65,-2,-100,53,57,-42,-70,47,29]],ps:=[(.pivot 211 10,19,25),(.pivot 215 3,19,27),(.pivot 303 9,22,24),(.pivot 63 9,23,24),(.pivot 3280 9,24,22),(.pivot 3520 9,24,23),(.pivot 2860 10,25,19),(.pivot 814 0,26,24),(.pivot 3872 3,27,19),(.tangent 3712 320 40,23,0),(.tangent 3840 192 40,23,0),(.defect #[4,4,2,2,1,2,1,3,0,0,3,3],0,0),(.defect #[4,4,2,2,1,2,1,3,3,0,3,3],0,0),(.defect #[4,4,2,2,4,2,1,3,3,0,3,3],0,0)],ts:=[10909413888,2601527820,198984210,9040834581,3817362453,24528041496,7904451096,3896011800,8263070232,95976984,5608068123,18378157083,2588166174,8892991521,242253351,4023410730,14327245866,10399805994,4897929258,4916018730,11341950000,636254259,40152104502,11690342457,239107644,162038787,4761093132,5287216146,265061403,2687271978,957908025,5942315526,5665491483,8997603888,5928946230,6939511353,29919810,17336901,8724713481,7254085656,15916634139,7101517860,7880085546,4017919506,8885933595,1828492836,11308932120,4328563215,1734910482,46514348571,7534060068,586721292,14513647140,28169252409,494710335,316190274,522235461,6810547257,475837506,3617733476354,5005184335877,100520951816,2430251827211,3030063513614,3600124477457,2427380563988,7864320000023,1459354337306,216268801,838336516,818638749725,609873297440,3785883655,8439201802,4615569421,7809269795,38119145510,19060752425]})) (.split 127 (.leaf {ix:=[2,6,7,11,14,17,19,22,23,24,25,26,29,31,32,33,34,35,36,38,39,40,41,42,43,44,45,48,50,51,52,53],sq:=[],ps:=[(.pivot 3712 8,14,27),(.pivot 3840 7,15,27),(.pivot 3280 9,24,22),(.pivot 3456 9,24,27),(.pivot 2856 10,25,19),(.pivot 812 1,25,26)],ts:=[159659529,33847305,17333769,17335305,125071890,79454235,79458846,170678829,119568444,33851913,28346910,28348473,79468062,96771078,119577612,10263567,22846485,10263579,11050014,163617825,44080167,11050032,10263606,246193209,22848000,28353027,193503771,119579169,233611833,142385739,73967646,261924897,51161124,79472688,159688761,79472715,91269204,79474233,51164244,19708440,14203434,28359219,14203449,85768788,94419543,25074597890,4558946309,47870115848,59267088395,58127548430,78643200017]}) (.leaf {ix:=[3,8,11,21,24,25,26,31,33,34,36,37,38,39,40,41,42,44,45,48,49,50,51,52,53],sq:=[],ps:=[(.pivot 211 10,19,25),(.pivot 63 6,23,27),(.pivot 3536 9,24,22),(.pivot 3280 9,24,22),(.pivot 3520 9,24,23),(.pivot 2860 10,25,19),(.pivot 812 1,25,26),(.pivot 3968 6,27,23),(.defect #[4,4,2,2,1,2,1,3,2,0,3,3],0,0),(.tangent 47 768 40,24,0)],ts:=[86109594624,41419823619,110362366470,17167816710,37604828166,87472490502,7902875142,88289579529,44417691657,103549521417,55044742668,41964811788,70849669647,4087895055,4087896591,41964814875,21799915035,160502141979,96737450523,79569635364,7902879750,59132633097,86109610002,143334336030,435453717507,7902882831,111452384274,111452384277,71667575835,111452384292,356701205010,18257836035,88289605647,108727401987,464610688530,147967214613,63764728347,102187438089,165679239186,1307995275266,28666890289157,3651486351368,27631394488331,28666890289166,45507326509073,77280704987156,78643200000023,40874803226,3733235957789]}))))) (.split 1389 (.leaf {ix:=[0,2,3,6,7,8,11,13,16,21,22,24,25,26,27,28,29,31,33,34,35,38,39,40,41,44,45,46,49,50],sq:=[#[52,72,-14,-100,-16,-82,8,0,68,-1,28,4],#[40,45,-79,33,9,-100,14,3,-11,39,4,47],#[25,13,84,-100,5,-16,9,16,-56,-14,9,5],#[39,10,99,-100,3,-26,14,38,-79,-17,17,-11],#[94,100,22,52,20,33,20,-66,31,-93,-60,-88],#[43,52,16,-100,20,-94,9,-3,10,11,13,17],#[18,26,-100,34,-32,-21,-34,-32,65,50,-22,52],#[96,62,6,-100,-69,38,-57,12,-17,-54,25,-51],#[18,28,-5,-7,97,-1,100,-35,40,-95,-27,-95],#[100,63,85,1,-67,89,-67,-33,-18,-51,-33,-74],#[10,27,-68,-24,-91,18,-87,-44,83,85,-38,100],#[57,63,22,-76,13,-100,-3,9,-15,20,13,6]],ps:=[(.pivot 31 5,0,23),(.pivot 215 10,19,21),(.pivot 3280 9,20,22),(.pivot 2856 10,21,19),(.pivot 303 9,22,20),(.pivot 303 4,22,23),(.pivot 47 4,22,23),(.pivot 4032 4,23,22),(.tangent 1232 7 40,21,0),(.defect #[2,2,0,2,4,0,4,1,0,3,1,3],0,0)],ts:=[114057839616,286668650499,219237616131,56560991238,258222604806,6248220678,67993370118,41976608265,93119079945,1295288841,11443401228,50741409807,66551824914,2971158546,58974569493,3155986968,23659823643,91258395,211803468321,184251598884,46168306215,87905041959,69240651306,126301797933,67818783792,401900598,71496923193,147805996089,87557442105,56030957625,110790211644,174334705212,3718284348,167448709692,69220205631,97375260735,195059550786,193850807814,56200042023,3463484985,1814337084,1985780769,5456305218,43523547654,5512143387,35453968935,17310196281,20220782595,14698457103,15871027239,199991273529,248166526467,27989159463,151154634300,169382555199,6822342213,912333471746,78643200000005,35142718980104,70698222747659,75117656014862,5688998756369,71909447565332,10899504758807,5963810340890,19505086465,24982585348,56461099015,22585540618,79390310413,947506642973,74303668240,3480748051,1655439382,17172529177,2771386396,46162771999,78065172514]}) (.split 55 (.leaf {ix:=[0,1,2,3,6,7,8,11,17,21,24,25,26,29,31,33,34,35,37,38,39,40,41,44,45,46,48,49,50,51],sq:=[#[88,92,71,-89,-6,-100,-7,39,-38,5,13,30],#[44,37,51,-100,-13,30,-5,16,-82,-77,21,13],#[27,37,78,-100,54,-95,5,-74,95,-14,49,-55],#[27,29,27,-54,69,-100,11,-75,31,14,17,3],#[100,100,17,89,-57,-45,-17,15,-5,-50,32,-84],#[28,26,58,-85,46,37,-3,35,-100,-61,-24,-25],#[27,32,56,-100,15,-52,-34,-36,6,-33,63,-1],#[95,96,54,57,90,-69,74,58,-69,-43,-68,-100]],ps:=[(.pivot 31 5,0,23),(.pivot 215 10,19,21),(.pivot 3280 9,20,22),(.pivot 2856 10,21,19),(.pivot 303 9,22,20),(.pivot 47 4,22,23),(.pivot 4032 5,23,0),(.pivot 4032 4,23,22),(.tangent 1232 7 40,21,0),(.paired 31 1216 #[51,50,30,28,100,50,50,50,50,50,50,50],0,0),(.defect #[3,3,3,3,1,0,1,4,2,2,4,2],0,0)],ts:=[54150590979,32524485126,33424958982,17240979462,47640496140,263470470156,130110475791,125891272719,21572642319,26851181586,53060583957,750288405,14580483099,157787381790,63152079393,69590604321,15720021540,17220535332,137972447271,61097144877,14666989101,10966820400,63314883120,91158509616,18926304816,10697868336,17283443763,77815117875,5985566259,216880677945,59111407164,151816704,24653892105,24800954895,23721970194,15130987032,70840257057,10848078378,36585638448,33818970681,28869167685,37497902628,44486137389,70682973744,30696052275,127907699748,123822973446,75197096463,35651363388,49288880715,45994518543,70624782396,320120898,197431438878,125144968737,10649906751,11401735746,11955383880,80941198929,24380248424450,78643200000005,16134744047624,29760759791627,53269695037454,43803084324881,12356369252372,39772174417943,112285974529,4313579524,684373573658,2945187847,51490848778,2156396557,64624263184,181353578525,16832790547,13809745942,168268136480]}) (.leaf {ix:=[0,2,3,6,7,8,11,12,14,17,21,22,23,24,25,26,27,29,31,33,34,35,37,38,39,40,41,42,44,46,48,49,50,51],sq:=[#[14,34,100,76,54,-20,-66,-22,-63,-4,-11,-78],#[42,45,47,-100,10,-88,9,4,-2,3,32,8],#[76,71,84,-85,34,-100,21,20,-10,-9,-1,-4],#[67,66,62,-100,26,-84,20,8,-8,-6,-1,-4]],ps:=[(.pivot 31 5,0,25),(.pivot 215 10,19,21),(.pivot 3280 9,20,22),(.pivot 2856 10,21,19),(.pivot 303 9,22,20),(.pivot 303 4,22,25),(.pivot 47 4,22,25),(.pivot 3976 5,25,19),(.pivot 4032 4,25,22),(.tangent 1232 7 40,21,0),(.paired 31 1216 #[51,50,26,30,100,50,50,50,50,50,50,50],0,0),(.defect #[2,2,2,2,4,0,4,1,3,3,1,3],0,0)],ts:=[146296320,1075855875,309781091331,29203385862,345149297670,4239677961,160378678281,160921314828,72076525068,23458520079,39695175186,223377429,9852450840,70515446811,88249499163,16238278686,12804708897,39782479908,28510540839,133544835111,143527007274,160456746,79269236781,56661549,283155501,111320272947,49937676342,11068280889,31462032444,253146206268,27389886015,16498592319,116182782015,319552527429,88685973576,109696292424,28022972988,7299704838,9618892812,245409807,1745922075,1990502460,9127372863,189573204,258929634822,739290642,28816485933,354726954,14758229037,309118155267,166772742,96763428936,127451214,21299774979,61244229180,110854719039,227329605,89044600392,321811120130,73744618094597,9293452541960,57699127001099,65786177912846,76212338705,78643200000020,949302067223,32292087791642,9785962659869,475791361,81534910468,54178086944,171781914659,7368081415,167146684426]})))) (.split 814 (.split 223 (.leaf {ix:=[3,6,7,11,12,15,17,19,22,24,25,26,27,28,29,33,34,35,36,37,38,39,40,41,43,44,45,48,49,50],sq:=[],ps:=[(.pivot 47 8,1,22),(.pivot 3840 5,15,24),(.pivot 2848 10,21,24),(.pivot 3792 8,22,1),(.pivot 3792 0,22,23),(.pivot 814 0,23,22),(.pivot 223 5,24,15),(.defect #[4,2,4,2,1,2,1,1,0,0,3,0],0,0)],ts:=[1911843840,1911846912,18960910851,12560913414,545794569,9557531145,27579409929,8465186313,836012553,3822876684,1484818962,27306507288,37409816088,19660815387,29491224603,18022691355,29218323486,27306510366,3277092894,49424924190,27460667934,545814564,8720779815,7372832298,427067946,29218332720,8192291376,9181628979,1638170172,22391327292,20206616127,5393389071,9540245010,272930331,12134684190,6724032033,1877251623,1399887402,8908740144,18295592502,904435266,7270602312,427072581,44646572547,19933733406,3413156388,15701156400,12424880694,23073956412,24712880709,19387951107,9557551113,8294541381,17066405385,16930352667,136883742,10240175652,17066405424,5242880262146,5707092983813,5434026491912,6062079737867,3440640000014,7482026754065,7864320000020,174762491927]}) (.leaf {ix:=[4,6,9,11,19,20,22,24,25,27,28,29,33,34,36,37,38,39,40,41,42,44,45,48,49,50],sq:=[#[76,20,6,-36,-51,-33,-17,-10,-100,28,73,64],#[29,12,26,-27,-74,-29,41,62,15,100,-97,-51],#[40,-34,50,9,-78,-25,-95,-11,-100,97,91,59],#[38,-37,-3,21,-62,-13,31,61,-3,78,-100,-30]],ps:=[(.pivot 47 8,1,22),(.pivot 215 3,19,24),(.pivot 3792 0,22,23),(.pivot 814 0,23,22),(.pivot 302 0,23,22),(.pivot 3872 3,24,19),(.defect #[4,2,4,2,4,2,3,1,0,3,3,3],0,0),(.paired 209 3840 #[0,50,50,50,23,50,72,50,50,50,50,50],0,0)],ts:=[91305555456,19601046528,154065203715,152537157126,22106614281,57118569993,38320496649,72556243977,90850999308,248930136588,107148225042,74556925458,113556860949,4890840597,81085880853,58450784280,155238555672,211386656280,326007550488,4846012443,2060473374,15379493409,31224519207,65126031408,29712999984,19380859440,92911461939,219289513011,8536750080,6278117382,67177052169,74612766732,110075344911,62217811992,20385134625,3234625593,156651781632,187344649734,238321164,108477316632,15639805473,3034086951,6256098858,4300242489,1541439036,116424255,58766951424,69732959241,34135114764,3165422625,11652596778,4312040505,3369108540,1731757119,9439578630,60886387227,183641344554,90977634861,112381168179,17843392515,98983514124,78532349967,42856648728,29202616347,34183876641,336701462067,72131403841538,78643200000005,64776453488648,41934305624075,9479608074254,54221905330193,11301814273,4978114564,10872422407,300866076692,1344798730,71340392471]})) (.leaf {ix:=[3,6,7,9,11,13,20,21,22,24,25,26,27,29,30,33,34,36,37,38,39,40,41,42,44,45,48,49],sq:=[],ps:=[(.pivot 47 8,1,22),(.pivot 215 10,19,21),(.pivot 2856 10,21,19),(.pivot 3792 8,22,1),(.tangent 808 6 30,23,0),(.tangent 298 5 40,22,0),(.paired 1232 2816 #[50,50,50,50,23,50,61,50,50,50,100,50],0,0),(.defect #[4,2,4,2,1,2,1,1,0,0,3,3],0,0)],ts:=[6193958400,5062288896,51676474368,3043519491,7268238339,49070231046,49726895628,28179449868,112975704588,60072425484,128989036044,57922323468,47354250255,93623172114,1389656082,31243404309,191988529176,1300778523,36375650331,48632982555,16606331931,251500968990,77569738782,162310944798,279310795806,24609850401,66057173028,16168280103,34741450791,45699592749,135615513645,36969414192,72284144697,141155142156,16606333470,51405163047,3043527222,16606333500,31049945097,13298602023,51676483635,51676485120,64232658444,159648880152,68282783259,92125828638,49450882596,154355406396,12690691650,138622047819,87527562243,170242120713,51287989284,71445027897,255609314370,17082129483,86727762444,31870198314,145705443900,20608492101,4002193992,178045887051,33876386382,27834528301058,17662377197573,78643200000008,29859464871947,12013446365198,3961246973969,95696191508,115986137111]}))))
set_option maxHeartbeats 195000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B4Child30_Chunk_1

namespace B4Child30_Chunk_2
open B4Child30_TwelveFastB30 B4Child30_TwelveContextB30 B4Child30_TwelveRawB30 B4Child30_ErdosPhysicalShrink25 B4Child30_TwelvePhysicalB30
def path : List Nat := [347, 2724, 2403, 3880, 119, 303, 814]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 1869 (.split 1237 (.leaf {ix:=[0,2,6,10,11,13,15,17,19,24,25,26,28,29,30,31,34,35,36,37,38,39,40,41,42,44,45,46,47,48,49,50],sq:=[#[69,72,-1,28,-52,-98,24,10,-100,98,-75,41],#[92,-98,93,-21,-40,48,-77,95,25,-11,-100,26],#[58,-87,-100,36,48,-14,26,-8,51,64,-11,-6],#[83,12,25,15,97,-22,63,9,-49,-100,-23,-63],#[100,-75,3,95,-44,49,16,72,-22,45,-82,21],#[13,100,53,15,-49,-68,-29,1,-92,-3,-36,58]],ps:=[(.pivot 3880 7,19,20),(.pivot 814 11,22,24),(.pivot 1237 1,24,19),(.pivot 213 1,24,19),(.pivot 1233 11,24,22),(.tangent 3712 80 40,21,0),(.tangent 31 192 40,19,0),(.defect #[0,0,2,0,2,3,2,4,3,1,4,1],0,0),(.defect #[2,0,2,0,2,3,2,4,3,1,4,1],0,0)],ts:=[281607960576,144110552070,170863377417,97407501324,34895574543,47977104399,563119125,66966271512,30067670043,152224155675,796680219,275122252827,255912863262,27919942686,6505399329,60971318823,103328547879,55356197415,8143534137,31833226812,45277283388,268639701564,9587429403,74541207582,266627223612,104502695424,46835996178,61480932891,63706535454,126548743713,87201191463,48379762218,63167829549,140764288563,111299827263,91396019778,111168494643,311878523970,75705130056,10404536856,17295254046,92029100583,415741026876,63590146626,8987386440,31858403379,134739437649,604568858139,92338957854,35876286006,4411141692,244003155522,128144420421,35042668110,5650558548,61458134022,160220623911,7412167731,5056803927,77770308099,249285622299,14797552179,189731486268,78643200000002,31977631383557,58559148589064,45514638753803,76205593460750,24321982465,29851385860,70099402759,270682816522,19590518145041,14298371850260,27575451661,24199299088,59303264279,108950716442]}) (.leaf {ix:=[0,2,3,6,19,21,22,24,25,26,27,28,29,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50],sq:=[#[94,-100,-34,87,-19,38,35,81,-17,42,-88,20],#[16,66,-26,62,-20,-100,10,22,-19,-37,-11,19],#[95,83,63,-70,-4,1,-100,4,-87,65,-74,-8]],ps:=[(.thin 3792,21,0),(.thin 3281,22,0),(.thin 1237,24,0),(.pivot 3848 7,19,20),(.pivot 87 7,20,19),(.paired 2848 1216 #[50,50,50,50,50,23,50,50,65,73,50,100],0,0)],ts:=[199764480,298867203,374352390,751858185,129792009,153365013,347622933,70795800,18111000,179335704,249325086,368077854,305952798,67656225,35415585,751062567,769943079,55076397,421556787,765229107,62942262,166755864,379880499,126650895,367299090,114067995,29133351,173050413,695241267,88115766,343706169,195858438,1315737639,59805738,885559362,860395020,123508245,812422695,35427885,36214329,728274501,399547425,478190634,844667964,262708290,416062539,891855381,920166963,18915909,453026376,456172107,380676105,412919838,48015393,262711332,814786599,381462591,140027973,976791624,173846037,133738014,1002745383,383036976,114077238,600878661,879275592,692104782,804564564,203281661954,364735365125,786432000008,119985143819,358961381390,170655745,62914564,296484871,1871708177]})) (.split 319 (.leaf {ix:=[2,4,11,14,18,19,21,22,24,25,27,28,31,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50],sq:=[],ps:=[(.thin 215,19,0),(.thin 3281,22,0),(.pivot 3264 9,12,24),(.pivot 3712 6,14,24),(.pivot 347 10,16,17),(.pivot 3848 7,19,20),(.pivot 87 7,20,19),(.pivot 319 9,24,12),(.pivot 319 6,24,14),(.defect #[2,2,4,4,4,1,0,3,3,1,3,3],0,0)],ts:=[4066649091,1799373315,3497284611,5423264259,1019225094,1528066566,9326327823,6959162898,4492898328,919359000,1011379224,2281460763,2446620699,10590898209,165964839,2018015271,2318432301,1293705264,1742761008,5741769264,11170510899,2294049846,788820534,2485157376,5942312475,5060722209,4418207271,3598745139,232816185,1963753023,559973379,5423270403,2890172940,1508411964,3398994495,1054642191,1004310561,1532792871,1887473709,2700644409,1411682364,1698730050,591435288,1871746599,13708334637,17494218291,3483932214,11546433099,424713276,3510673929,2037686805,13119300120,565486107,765239838,578855460,4965573174,1229234754,13627335240,6742909515,1827711057,3491016219,12339162684,3589320255,2846928456,13141323339,2165878353,7864320000002,5316061691909,2603379326984,2721156169739,966236307470,1882825949201,632637358100,216739086359,569560793114,15948054557]}) (.leaf {ix:=[3,6,11,12,13,16,19,22,23,24,25,26,28,29,33,34,35,36,37,38,39,40,41,42,44,45,46,47,48,49,50],sq:=[#[45,-63,-33,61,-27,10,21,59,-23,62,-100,17],#[6,-100,6,5,28,81,-38,69,94,-89,9,-77],#[4,7,74,-17,18,-100,7,36,32,-8,-47,-31],#[98,97,-61,40,44,16,71,-66,25,-100,-83,-45]],ps:=[(.thin 3748,16,0),(.thin 215,19,0),(.thin 3281,22,0),(.pivot 347 10,16,17),(.pivot 3880 7,19,20),(.pivot 87 7,20,19),(.pivot 303 4,21,24),(.pivot 3776 4,24,21)],ts:=[523777536,19685382,464795148,445154322,80229915,974412315,177762843,2391591,883196967,154959405,588281913,1284277305,89685567,125864454,98339340,70027797,218663454,174623271,840731181,398756403,364153401,59804229,161255436,221024277,294162462,511217709,239112243,728272965,278433864,257201700,187995690,346854957,309106227,438867519,334272072,18914304,671652909,392469561,268999740,1006674459,55878180,599302704,427860543,421569090,884777550,1244964867,81045513,322480143,697608213,41723928,84977691,587507745,413706279,4761654,240691260,589080648,172273206,68464194,556838478,45657684,272151600,1038922809,51950661,342930504,461681739,942191703,166891880450,786432000005,317902553096,7791968267,17984913422,340522696721,33240121364,503908663319,180879361,296484868,29884423,44826634]})))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B4Child30_Chunk_2

namespace B4Child30_Chunk_3
open B4Child30_TwelveFastB30 B4Child30_TwelveContextB30 B4Child30_TwelveRawB30 B4Child30_ErdosPhysicalShrink25 B4Child30_TwelvePhysicalB30
def path : List Nat := [347, 2724, 2403, 3880, 119, 303, 3281, 1645]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 1684 (.split 379 (.leaf {ix:=[3,10,15,18,21,22,23,24,25,26,27,28,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,51],sq:=[#[100,-12,-23,100,-73,4,-53,-5,-1,64,3,27],#[12,100,17,12,-1,-54,-10,-3,-76,-24,-17,11],#[11,-33,-80,11,46,54,61,70,-100,9,-6,57]],ps:=[(.thin 1692,18,0),(.pivot 3712 2,14,25),(.pivot 3880 7,19,20),(.pivot 3848 7,19,20),(.pivot 87 7,20,19),(.pivot 3280 9,22,21),(.pivot 1684 3,24,18),(.pivot 1684 11,24,25),(.pivot 379 2,25,14),(.tangent 3712 264 38,20,0),(.tangent 3712 80 38,21,0),(.tangent 3264 776 37,20,0),(.paired 209 3840 #[0,50,50,50,12,50,59,61,50,50,50,50],0,0)],ts:=[2296392192,1358201862,39355401,503334933,1044406293,1856801301,2580304920,2013299742,1116768798,1535149089,2132837415,302810154,1600422957,1452567603,103057971,2630647350,2220131385,4642343484,236751426,1270124613,1152161346,1104975429,3453262851,333487116,631544853,1414044723,1688509500,1676713026,375168075,1543806030,35430948,707043903,2558306334,1266198564,247769136,3195316278,3786714645,6385086003,113290818,525381195,235189284,1271706666,839955504,1382593590,6337608,92846643,2264185404,1215085131,2047130190,301251153,2817833559,2443493382,1313390601,1627176975,408993810,1455734805,2564603928,66895899,207667254,2539438137,988594266,1752219741,77101793282,546672476165,624187932680,139295195147,749882572814,786432000017,753363320852,498398134295,78231109658,581959681,2740715524,258736135,54483222557,79745777696,13311934499,6915883046]}) (.split 363 (.split 179 (.leaf {ix:=[6,20,21,24,27,29,32,34,35,36,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53],sq:=[#[47,69,55,56,23,3,-48,-70,38,-31,-26,-100],#[79,48,73,79,-37,100,-96,9,-47,-5,-66,-31],#[91,96,-100,-64,-52,70,89,-75,52,-75,-70,70],#[18,86,25,18,-21,-50,21,24,-100,-19,-29,22],#[25,-14,43,25,-67,82,-100,-9,24,57,-39,-7],#[25,100,58,25,-5,-39,-21,-18,-47,-36,-33,-28],#[56,-45,-30,96,-73,100,4,-2,-25,51,-1,38],#[8,-100,-50,-48,13,-67,89,73,-54,26,64,79],#[38,51,72,-42,-26,-53,2,38,-100,-5,-19,8],#[77,-65,-28,87,-70,94,-46,-48,100,43,6,-4],#[23,21,100,13,-50,20,-78,-24,10,4,-52,-5],#[29,100,1,29,-95,16,-47,-5,-66,66,-15,9],#[4,-62,5,97,-41,100,-28,-26,66,1,-36,10],#[57,90,73,2,62,26,-31,-60,17,-89,-59,-100],#[64,52,11,1,-55,65,-41,37,-100,27,-65,50],#[6,100,69,-36,-93,-35,-59,-81,69,1,-9,-45],#[19,57,41,-100,74,-76,27,29,-81,-41,6,-41]],ps:=[(.pivot 3880 7,19,20),(.pivot 87 7,20,19),(.pivot 302 9,21,22),(.pivot 3280 9,22,21),(.pivot 1684 3,24,18),(.pivot 3716 5,25,16),(.pivot 363 11,26,24),(.pivot 363 4,26,25),(.tangent 149 66 34,19,0),(.paired 209 3840 #[0,50,50,50,15,50,65,60,50,50,50,50],0,0)],ts:=[4389883392,6680758275,14603266569,2456833551,16452174354,114170279448,92988524568,234932424222,27177535521,188812906020,7572575259,183660205092,28467287079,14000871945,23122698246,37521481737,3416285202,127880159256,885547041,36623376420,124769820714,8718411282,58099263012,17051446281,35893570572,28000939038,56709639210,100005866544,18357711369,120421642776,52821520932,246182439,26474476086,16033806390,56998264320,20197965321,26956561932,27465383448,18750144030,5305302561,693665316,12335218218,23657479728,4090265145,65898316836,5253399591,7655162940,35218819626,30970515489,94709257764,90691376679,26200524718082,78643200000005,21616760979464,44638980538379,28390173179918,18871889952785,8471840292884,41604455596055,1995266850842,9982967809,5458624516,1481637895,8283488266,43761795085,79649046544,3537371155,44181749782,24888213529,39731331100,31181242397,90420805663,19188154402,57639174181,11402477608,3526361131,1704198190,24887427121]}) (.leaf {ix:=[2,3,6,9,19,20,24,26,27,28,29,32,34,35,38,39,40,41,42,43,44,45,46,47,48,49,50,52,53],sq:=[#[38,-100,-86,42,24,76,-26,-10,49,27,52,18],#[48,26,37,46,-61,35,-100,4,15,37,-58,-28],#[2,-100,-21,29,20,40,-14,26,30,8,-19,34],#[65,-100,-78,34,-19,99,-30,70,13,22,-3,-48],#[39,62,87,71,15,28,-77,-7,-33,-35,-47,-100],#[14,-100,-69,71,-3,42,-6,27,63,21,-4,15],#[2,-37,-34,-15,93,-66,100,10,-7,-32,37,-24],#[100,-38,-17,-24,-23,9,15,31,-47,48,-27,49],#[31,100,81,-49,-20,-48,-13,-40,-25,15,-57,-22],#[32,4,-6,18,86,-100,77,12,-53,-36,48,-15],#[48,24,-9,100,-6,10,12,-19,27,-45,-55,10]],ps:=[(.pivot 3880 7,19,20),(.pivot 87 7,20,19),(.pivot 303 9,21,22),(.pivot 302 9,21,22),(.pivot 3281 9,22,21),(.pivot 3280 9,22,21),(.pivot 1684 3,24,18),(.pivot 1684 11,24,26),(.pivot 3716 5,25,16),(.pivot 3716 4,25,26),(.pivot 363 11,26,24),(.pivot 363 4,26,25),(.tangent 3712 80 40,21,0),(.defect #[3,1,3,1,3,4,3,0,4,2,2,2],0,0)],ts:=[939754020870,616189928460,115367239695,243202540050,3373385929752,346788225048,1169037479460,573221655588,361127239719,808930272810,40181981229,247135497225,977954958372,78027452970,723830470656,896191199253,560632461342,90902919204,863205095466,889068484656,340468465209,37515199491,1139614712850,2233934054424,1169474749482,404848935990,918620243004,61756967424,741502388754,1489609984551,158459005488,889242290742,640887853083,75509305398,124890945048,129374393895,114165585450,19804755513,5217228360,528890502162,148362796059,1535053175856,308841323574,1034484489288,357532474446,209274315270,2081575446528,49621542918,619994720274,89826306087,1120880338986,376989591609,8834033736,359091544522754,786432000000005,139713052409864,532204970311691,247260086796302,70659674996753,51097509298196,168684482986007,224233987768346,67480269619229,79326216192032,338203832746019,398533853185,166934347780,551579811847,32937809805350,17612931082,805944164365,761866223632,203178639379,445820436502,191950749721,624288595996,542433607711,2269461872681]})) (.leaf {ix:=[2,3,4,11,17,18,21,22,24,25,26,27,28,30,32,33,34,35,36,37,38,39,40,41,42,43,44,46,47,48,49,52],sq:=[#[99,-3,0,88,-94,-94,-7,84,-84,21,-100,88],#[40,-100,-43,45,75,75,-50,17,29,-26,-30,45],#[5,-100,-92,-63,-35,-35,98,92,25,15,13,-63],#[4,2,-43,49,-8,-8,32,-21,-21,-19,100,49]],ps:=[(.thin 215,19,0),(.thin 363,26,0),(.pivot 331 5,16,26),(.pivot 3880 7,19,20),(.pivot 87 7,20,19),(.pivot 302 9,21,22),(.pivot 3281 9,22,21),(.pivot 3716 5,26,16),(.pivot 3732 3,26,18),(.pivot 3732 6,26,21),(.paired 47 3840 #[0,43,27,70,50,94,50,50,50,50,50,50],0,0)],ts:=[16538118,152601609,19696137,14956056,14956059,29902884,11043879,13403178,81818157,29916717,5540397,20471856,35420211,14976060,228100668,192709695,21269055,1609743,123506718,131371044,99127335,164401200,45649974,41717826,27563592,65313807,191142942,38575140,121150503,6331434,95198256,19700790,40934457,121936956,15770145,58237482,31498806,84189768,205301778,99919899,48015405,251701314,280799313,39366180,162051072,23639043,97563678,38581281,173061156,55882812,90485832,104641614,66892890,173849097,3193356,6339093,69253659,266648094,120371754,180140592,45660732,29932113,129808986,12965117954,57574686725,78643200008,12011962379,51880919054,53968896017,52592640020,28509732887,1604321306,30835212317,15728641,72351748,13369351,26738698,31457312]}))) (.split 379 (.leaf {ix:=[0,3,6,11,15,16,18,19,20,22,24,25,27,28,30,32,33,34,35,36,37,38,39,40,41,42,43,45,46,47,48,49,50,51],sq:=[#[14,-92,0,14,-20,28,-26,-10,100,37,11,-20],#[58,75,53,58,-51,-25,-100,-32,-3,37,4,-51]],ps:=[(.pivot 3712 2,14,25),(.pivot 3880 7,19,20),(.pivot 3848 7,19,20),(.pivot 87 7,20,19),(.pivot 3281 9,22,21),(.pivot 3280 9,22,21),(.pivot 379 2,25,14),(.thin 1684,24,0)],ts:=[204487680,95195142,215517705,125864460,419203599,135301650,1133283864,1031033886,483678750,377513502,610308126,327979041,541102116,663783975,140018730,1162381872,261915699,224170035,166754358,575702073,407405628,2761199679,1289785413,84973125,10265130,79471176,67676160,727492611,478980132,320907309,1049143347,162834489,272148558,645703764,2147003934,469544493,2739973686,272150088,49589838,352366167,24425475,57455688,162839070,126663204,283949613,337426998,979155519,235977285,146324046,585939543,338214954,1020837933,380682294,39370839,523812957,445956192,76334604,147899925,125879835,1121502750,1069598259,1013761593,685033032,593806923,696043089,210814551,398771802,1134085725,343813128194,123213447173,470402727944,568447205387,17861443598,588277088273,20020985876,786432000023,1366032385,681836548]}) (.split 186 (.leaf {ix:=[0,3,6,10,11,13,19,20,24,27,28,30,32,33,34,35,36,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52],sq:=[#[95,-93,-49,98,-72,37,-21,1,64,86,88,-100],#[39,44,100,36,-47,-1,-97,2,-15,9,-58,-17],#[90,10,16,57,40,-52,73,42,-100,-35,8,-26],#[29,100,29,29,-49,-21,-66,-20,-52,49,3,-42],#[40,-100,0,40,-83,49,-53,20,49,96,2,15],#[99,56,-51,99,-19,54,39,-90,100,-77,-55,-4],#[6,54,50,10,-49,-21,-81,-85,61,52,27,-100],#[5,-100,-44,81,-21,86,-50,14,66,23,20,10],#[42,29,-26,100,98,-18,37,-34,37,-94,-14,-61]],ps:=[(.pivot 347 5,16,25),(.pivot 3880 7,19,20),(.pivot 3848 7,19,20),(.pivot 87 7,20,19),(.pivot 302 9,21,22),(.pivot 3281 9,22,21),(.pivot 3280 9,22,21),(.pivot 363 4,24,25),(.pivot 3716 5,25,16),(.pivot 1668 4,25,24),(.thin 1684,24,0),(.tangent 3712 264 37,20,0)],ts:=[2458398723,2650306566,3424939020,1189112850,5516063253,3443016216,6150706200,1625585688,8407773723,84962343,5282492967,9029048874,1458855981,4951405101,5599426605,13252196403,11198823978,7976812089,2448986148,6402379833,972853308,12851123727,2951517720,10831566363,604018218,4523595327,9475653,8978734104,4935687207,19014392877,6738975801,56663112,2730533451,2952308763,721201188,1562683431,5792901165,1097902131,269002815,1624811598,6451932672,14392536579,443592234,6395309613,578072130,277655109,911519304,2784013899,670872585,4621906974,10486330431,1620534,3440687673,7083440700,3635722827,1100266068,862763607,501596553218,4084372340741,1061923848200,7864320000011,1283825860622,726357245969,4133295489044,3254975987735,1765677465626,3092004470813,4398043889696,142344193,13196328964,4450418695,20216807459,3239313418,1759248397,10424942608,1152909331,8679063574,1432092697]}) (.leaf {ix:=[0,2,3,6,9,11,13,19,20,24,26,27,29,32,33,34,35,36,38,40,41,42,43,44,45,46,47,48,50,52],sq:=[#[15,-100,-15,40,10,61,-23,38,20,11,-15,13],#[17,30,10,-3,-73,100,-73,-46,40,18,-49,19],#[1,100,47,-20,-52,-4,-29,-10,-13,-29,-46,-30],#[70,-49,44,100,-66,57,-69,51,-48,55,-59,62],#[98,54,59,98,-67,56,-100,-12,-3,0,-62,-12],#[0,100,62,-32,-13,-43,-55,-47,-12,-13,-19,-10],#[69,-16,66,30,41,-43,31,56,-100,-10,-5,-8],#[16,14,-1,100,-12,15,-29,0,23,-21,-23,-23],#[85,54,49,81,-48,46,-100,-31,17,-5,-70,-10],#[45,-88,84,-48,-31,-4,-44,68,-94,98,-1,100],#[27,100,58,-5,21,-55,27,-20,-62,-43,-15,-42],#[19,63,35,15,-55,81,-100,-71,61,-8,-83,-10]],ps:=[(.pivot 3880 7,19,20),(.pivot 87 7,20,19),(.pivot 303 9,21,22),(.pivot 302 9,21,22),(.pivot 3281 9,22,21),(.pivot 363 4,24,25),(.pivot 3716 5,25,16),(.pivot 3716 4,25,24),(.pivot 1668 4,25,24),(.tangent 1232 516 40,24,0),(.defect #[3,0,3,0,3,2,3,1,2,4,1,4],0,0),(.defect #[3,0,3,0,3,2,3,1,2,4,4,4],0,0)],ts:=[65899094016,107860749312,13417345536,42292756995,47966856198,9772219398,30073179657,125820498441,37891109391,15037390869,19663188501,27131933208,10322723355,10498100763,21759808545,157360352289,129790503,5499548202,128272588845,75983514669,60461707821,12744156720,128753103408,153746700342,40478473728,26064748044,114576096813,29830972443,70708134966,9264989247,42188179998,22699608630,6749982741,9875265030,142477137441,10841003583,26784339525,15258393648,75849833535,27293949003,15173460525,81345423363,639412230,23651985429,19586132004,48268879920,19020687414,199089237507,43277397531,23388532260,54680661552,83978399286,36182208066,23377370677250,78643200000005,51851967332360,17875814055947,27198320541710,17166721351697,15964589260820,21920409452567,63402147866,35663904769,68784488452,42819649543,1984954378,2121772302365,6770393101,45198606352,32943636499,193462294,42965925913,345243676,3472883744,147323093027,115813122079,28238413858]}))))
set_option maxHeartbeats 105000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B4Child30_Chunk_3

namespace B4Child30_Chunk_4
open B4Child30_TwelveFastB30 B4Child30_TwelveContextB30 B4Child30_TwelveRawB30 B4Child30_ErdosPhysicalShrink25 B4Child30_TwelvePhysicalB30
def path : List Nat := [347, 2724, 2403, 3880, 119, 303, 3281, 2450]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 379 (.leaf {ix:=[4,5,7,11,13,15,16,18,20,21,22,24,25,26,29,30,31,32,33,34,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50],sq:=[#[18,1,1,18,-77,100,-26,24,-17,19,-13,-12],#[55,80,80,55,51,-46,-100,14,-94,19,-51,-61],#[24,46,46,24,-100,61,-93,-56,37,37,-14,-15],#[0,57,57,0,14,11,1,21,-100,-20,-39,-35],#[98,5,5,94,-37,62,-80,90,-100,13,-35,-30],#[31,27,27,-97,97,-18,41,28,-100,-22,-13,-40]],ps:=[(.pivot 3712 2,14,24),(.pivot 2692 10,17,24),(.pivot 3880 7,19,20),(.pivot 3848 7,19,20),(.pivot 302 9,21,22),(.pivot 3280 9,22,21),(.pivot 379 2,24,14),(.pivot 379 10,24,17),(.paired 209 3840 #[0,50,50,50,23,50,50,66,50,50,50,50],0,0),(.defect #[1,1,4,4,1,4,3,0,0,2,0,0],0,0)],ts:=[2381354499,13518782985,13289951241,4041512460,19136288271,8586302994,1935447576,9653491227,3611321889,936666660,6070507053,7685836851,8889865779,12571149369,3557067321,4587294777,3999831609,25964089410,12247142469,6661115976,7379916360,13001333832,4436304384,16930349604,3531907644,2224859136,2578753572,48801849,2419107900,2024319039,10106482176,2534714889,2866589229,3764694579,4532253741,17380979763,22354375737,15662625852,5475185754,2256321057,13692615216,6051641925,6125566536,2036120154,2866593843,14028424704,7952451075,8440038939,4273522245,14656783944,870630987,13468485210,4255435779,250924038,4241280012,22605253647,9273658389,6209719326,7240731681,9258716199,18706910250,1414057014,4788784201730,4707004710917,73116155912,6370771599371,1394219679758,7864320000017,1635007070228,897452605463,1921253377,2868117508,16930308103,7849377802,474218509,59768848,67878518810,21476671517]}) (.split 371 (.split 363 (.split 159 (.split 1641 (.split 63 (.leaf {ix:=[2,6,11,16,17,20,21,24,27,31,32,33,34,35,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55],sq:=[#[56,-73,-65,56,37,100,-3,29,-31,11,8,30],#[39,8,19,39,9,-5,-100,-59,41,68,-16,-10],#[55,-32,-32,55,-5,11,73,97,-43,-100,-36,82],#[68,-36,-36,68,11,100,-27,23,-78,60,35,-91],#[46,86,86,46,-98,49,-85,-2,8,-23,-100,6],#[56,35,35,56,100,-82,6,-28,-1,-43,-26,-68]],ps:=[(.pivot 347 5,16,24),(.pivot 3880 7,19,20),(.pivot 87 7,20,19),(.pivot 302 9,21,22),(.pivot 3716 5,24,16),(.pivot 3716 4,24,26),(.pivot 363 4,26,24),(.pivot 151 6,27,19),(.tangent 3712 320 34,29,0),(.tangent 808 6 32,22,0),(.tangent 3712 20 36,26,0),(.tangent 1664 28 31,18,0),(.tangent 3712 320 36,29,0),(.tangent 556 258 31,22,0)],ts:=[588278784,257189379,1487955465,14969868,1065641487,31475730,202925589,305161752,330319902,1339321377,727475748,1108110372,5307657261,1520985648,38562867,773091876,412907562,1245739062,971275812,29131806,1093960755,894994950,1038912030,210012729,586715154,2030604315,1049923614,662212647,836014137,1445498949,1140364857,920951838,508075059,797482053,202154526,793552917,1989716010,809281584,2477303859,12625974,1979492418,4062750789,1768728651,1513138257,3183521346,1611443781,436514382,221819925,2491462707,1573696566,345289785,4516525125,944552484,961854006,1010612814,167557716,132168282,1107345462,786432000002,95161417733,724281065480,241235656715,336660529166,467175997457,209783881748,513367080983,281542657,810811396,92048719898,18707644445,191889415,336592906,163577869,205258768,41998614560,49551507491,220835610662,24654643241]}) (.leaf {ix:=[9,11,12,14,15,17,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,43,45,46,47,49,50,51,52,53,54,55],sq:=[],ps:=[(.thin 814,22,0),(.pivot 3880 7,19,20),(.pivot 87 7,20,19),(.pivot 55 3,20,29),(.pivot 303 9,21,22),(.pivot 302 9,21,22),(.pivot 47 4,21,29),(.pivot 3716 4,24,26),(.pivot 159 6,27,19),(.pivot 159 5,27,29),(.pivot 3968 3,29,20),(.pivot 4032 4,29,21),(.pivot 3776 4,29,21),(.pivot 4032 5,29,27)],ts:=[15737859,113260035,48009219,66098700,12621336,238304286,159684132,44078637,3970623,61380162,247766085,34643019,7119390,93626916,4760103,22061616,66888249,7119438,61383249,3188769,41723943,115648566,63745536,41725449,45657621,142388766,29142570,11054649,81833535,216314949,60601419,14203419,183286341,69253707,174635607,162054171,154976325,77907462,20497932,125093406,135317028,67683885,124306995,45663798,175425090,75549780,62968356,123523623,6345264,147116601,75551292,147118137,18143310,140826705,5560404,34659846,70835727,44883480,4775457,216325695,121167429,38592072,78643200002,16821780485,43083104264,10850402315,40108032014,4456710161,50536120340,1572864023,6125518874,33672658973,11246764064,30365712419,17971544102,25088753705]})) (.leaf {ix:=[4,8,11,21,24,25,28,31,32,34,35,37,38,39,40,41,42,44,45,46,47,48,50,51,52,53,54],sq:=[#[29,-13,38,64,-83,100,-64,-20,15,19,-15,-19],#[100,78,78,-35,-6,39,-32,-17,-72,-20,-60,-58],#[100,32,79,-51,31,62,21,-53,-45,-39,-62,-61],#[88,100,43,-58,43,6,22,-58,-24,-38,-70,-70],#[45,-6,37,98,78,-100,-14,39,-28,-31,-42,-40],#[38,-100,-44,-58,60,-6,97,35,-20,-36,22,26],#[19,-100,20,78,-34,57,-22,-5,35,6,7,6],#[41,-100,4,-5,95,-50,38,61,-51,-23,17,14],#[29,55,-21,-100,19,10,52,-16,-27,-23,-11,-9],#[4,14,19,100,-62,36,-89,-23,42,29,-8,-10],#[9,16,4,-36,-100,86,-18,-3,-15,16,6,6],#[75,-100,-17,-51,18,16,33,30,-10,-7,20,22],#[33,88,23,-100,38,-13,40,1,-79,-33,-29,-27],#[23,-45,-34,39,97,-100,77,25,17,-40,-28,-28],#[51,-100,11,-88,14,34,27,80,-98,-15,51,52],#[25,-100,-71,-25,21,33,58,23,12,-7,35,34],#[35,-19,-14,100,59,-56,27,-24,62,-38,-40,-41],#[90,-94,76,100,-57,91,-85,45,-44,14,-14,-15],#[100,16,70,-90,78,32,64,-23,-79,-61,-51,-51]],ps:=[(.pivot 347 5,16,24),(.pivot 3880 7,19,20),(.pivot 3848 7,19,20),(.pivot 87 7,20,19),(.pivot 302 9,21,22),(.pivot 3280 9,22,21),(.pivot 3716 5,24,16),(.pivot 3716 4,24,26),(.pivot 151 6,27,19),(.paired 209 3840 #[0,50,50,50,19,50,50,68,50,50,50,50],0,0),(.paired 2848 1216 #[50,50,50,50,50,13,50,50,67,50,50,100],0,0),(.defect #[4,4,2,2,4,2,1,3,3,0,3,3],0,0),(.paired 209 3840 #[0,50,50,50,18,50,50,67,50,50,50,50],0,0)],ts:=[844506880515,780130341894,122309850633,1716340677129,549530382351,113400371730,68499027477,60180939288,20577802779,2799701875236,89871897639,452678146602,1846680772635,38422732842,1853646342,83855698950,190424312859,666943910406,1249458811437,1439458423344,815493052458,686217001017,268049088009,361654943277,421489838607,1325153684001,202188556839,1647369816618,640205228589,13502287884,57163419678,211982782503,897523421229,47353466928,46990921779,888743694390,67446018105,975672741957,1806224365113,1251870809088,210844032021,18346712103,724998331434,269316037686,551107206201,289488018498,603409310810114,375419357626373,105592294735880,248415506399243,786432000000014,265746974244881,75721326723092,490865791598615,77373263314970,43863244801,140064325636,115838287879,59163279370,443502034973,103617134605,61244964880,138552803347,336823320598,863514918937,952671141920,1422487191580,1067853545503,127412994082,546156576805,136478195752,221022781483,310665019427,406729261102,61917364273,65803124788,42184212535,1313271447590]})) (.leaf {ix:=[4,11,16,19,20,21,24,25,27,28,30,31,32,33,34,35,36,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53],sq:=[#[22,3,48,11,-93,41,-100,-4,41,42,-21,-16],#[33,7,28,33,-67,100,-86,-17,-18,33,28,-40],#[43,52,-45,43,38,53,63,-100,75,-55,-30,-76],#[52,-100,-24,54,-8,33,26,69,14,-35,4,17],#[100,43,-22,99,-57,91,-81,-77,-71,68,27,36]],ps:=[(.pivot 31 7,0,27),(.pivot 347 5,16,24),(.pivot 87 7,20,19),(.pivot 302 9,21,22),(.pivot 3281 9,22,21),(.pivot 3280 9,22,21),(.pivot 3716 5,24,16),(.pivot 3716 4,24,26),(.pivot 363 4,26,24),(.tangent 209 6 32,19,0),(.tangent 149 66 33,19,0),(.tangent 83 132 32,19,0),(.paired 1232 2816 #[50,50,50,50,21,50,63,67,50,50,100,50],0,0),(.paired 2848 1216 #[50,50,50,50,50,26,50,50,64,69,50,100],0,0)],ts:=[676362243,262697478,55845897,872968716,268981266,664564242,1347973656,146297892,89677863,670855719,920942631,286290474,52715565,3949492275,639398454,707819577,418414137,145523760,221807676,155748927,581210169,159684126,209229348,712545855,65312331,696818709,1141939233,826404,505715751,769170498,702323790,131375631,98345508,472688640,191145987,121939989,222603300,471115833,560769087,361015371,81835008,669299742,280015929,2541007932,690533451,45659223,1555610130,299678286,1516288596,1163182089,1323614235,125091879,514375722,1325187123,2102968392,993312852,136101978,3804020829,169132128,237142278146,195276570629,786432000008,381055401995,3505913870,605533765649,611250339860,184392351767,498899877914,1112014849,37020499997,19678101536,7741636643,88080388,612630535,726663206,721944617,975962122,206045197]})) (.split 79 (.leaf {ix:=[4,11,21,25,26,27,28,31,32,34,36,37,38,39,40,41,42,44,45,46,47,48,49,51,52,53],sq:=[#[52,16,100,-14,-14,-50,40,22,-91,-25,-60,-10],#[8,6,-61,-75,72,-21,100,-10,6,-26,-4,-41],#[38,57,39,63,33,82,-100,-18,2,-10,-15,-39],#[53,25,-32,19,42,-32,90,-78,71,-58,-62,-100],#[100,-16,-13,34,15,-51,-26,26,-49,-8,32,-10],#[44,3,-8,-100,-46,28,21,17,-30,-9,7,49],#[31,69,100,-10,47,49,17,-21,-76,-47,-73,-63],#[22,14,36,45,-92,68,-100,1,13,16,0,6],#[100,-7,16,29,34,-27,-7,27,-89,-14,-22,64],#[48,39,84,-49,45,71,-48,-33,-30,0,-13,-100],#[6,50,7,-34,-100,23,-28,7,-27,8,7,35],#[12,11,18,100,-33,2,-39,-17,28,-10,-24,-18],#[83,100,-90,-22,-2,-5,82,-68,50,-73,-53,-16],#[97,5,14,6,82,-84,-10,28,-100,12,2,-15],#[56,73,89,-33,-34,100,-78,-26,-42,-3,-31,-14],#[11,-11,-13,-100,6,22,50,8,-21,-14,11,36]],ps:=[(.pivot 347 5,16,26),(.pivot 331 5,16,26),(.pivot 3880 7,19,20),(.pivot 87 7,20,19),(.pivot 302 9,21,22),(.pivot 3280 9,22,21),(.pivot 3732 5,26,16),(.pivot 3716 5,26,16),(.pivot 3732 3,26,18),(.pivot 3732 6,26,21),(.pivot 3728 6,26,21),(.tangent 808 6 34,22,0),(.tangent 83 132 34,19,0),(.tangent 808 6 33,22,0),(.paired 644 3392 #[50,50,0,50,50,50,50,64,50,58,50,50],0,0),(.paired 808 3264 #[50,50,50,0,50,4,50,50,64,56,50,50],0,0),(.tangent 209 6 34,19,0)],ts:=[4679293443,15416441862,114565077510,100717582857,1075075596,20330070546,48989231634,34930971672,11924691480,669273630,316281739812,26478400551,115449813546,182000836635,38425092129,168013357098,11246788653,2922407424,47072699907,12093777414,12762244647,32060499501,1911845379,68503761423,152029917714,219302097456,154263386133,121232455722,38193887286,155014428729,14169177657,1521779766,7392496131,102528748065,178507516458,43748461101,58834586166,28468873785,197178200067,109747408905,204796366875,46232014890,43645441554,176694793797,97788925512,78643200000002,16324601315333,45276500852744,22660601610251,20530773098510,28672547094545,2015766773780,28372804042775,18566377635866,8905718759453,33118455595040,5273812993,23025942532,7417104433187,4168876039,32286965770,1560077402150,5339873293,34938814480,31870156819,48883040278,2969759121449,88575836204,6194724889,11684020252,65677295647,77570506786,33039581221,137532801071,77724647464,1998323755,70708887598,2881794342962]}) (.leaf {ix:=[4,11,13,17,18,21,22,24,25,27,28,31,32,34,36,37,38,39,40,41,42,44,45,46,47,48,50,51,52,53],sq:=[#[100,-50,-50,50,65,36,-35,50,-53,0,-3,28],#[85,93,93,-73,95,80,86,-82,-96,-88,-95,-100],#[100,-51,-51,51,66,33,-41,54,-61,-1,18,5],#[86,56,56,-61,20,100,69,-66,-57,-74,-64,-62]],ps:=[(.thin 814,22,0),(.pivot 347 10,16,17),(.pivot 347 5,16,26),(.pivot 3880 7,19,20),(.pivot 87 7,20,19),(.pivot 302 9,21,22),(.pivot 3281 9,22,21),(.pivot 3716 5,26,16),(.pivot 3732 3,26,18),(.pivot 1684 3,26,18),(.pivot 3716 3,26,25),(.pivot 3968 3,27,20),(.pivot 3984 6,27,21),(.paired 808 3264 #[50,50,50,0,50,5,50,50,67,50,50,50],0,0),(.defect #[2,2,4,4,2,4,0,3,3,1,3,3],0,0)],ts:=[2795794944,19668483,2268096003,2435607555,1827697158,2462347785,18982138380,21339861519,171471378,8700309528,162024984,421549080,14909207064,673213467,772305441,3246418980,9460019760,29332371468,3557849103,950827041,10307794998,9392388156,1292140086,8154547200,977568798,500991018,810845241,19792954428,2032174143,57517312512,5702453790,1933085220,5924227626,44224252476,1045989951,2968031232,6913560609,18555899958,2098237506,9666072645,1094751819,9522158646,8466768438,854108163,25920055320,7778641950,15263115303,42991136256,5531020812,41725461,25077788193,7317794346,7363407405,15883611699,4326993462,26380906053,1535946318,6538998054914,1266066653189,7864320000008,295150288907,2478181711886,1938664194065,114022416404,3291869085719,621435420698,36588748829,1578019061792,427375460387,2619969896486,895746049,6472335364,4755554311,861143050,31047548969,37496291372]}))) (.split 63 (.split 363 (.leaf {ix:=[2,6,11,19,21,24,25,27,28,32,33,34,35,38,39,40,41,42,43,44,45,46,47,49,51,52,53],sq:=[#[21,-24,-44,-100,-16,-37,97,57,-74,-4,55,52],#[81,55,64,84,9,-100,-70,30,-79,23,-17,-2],#[4,56,-1,86,-39,45,-38,-100,80,5,-44,1],#[32,16,68,-72,52,21,19,8,-100,-13,-12,-51],#[55,-69,43,100,0,53,-15,19,-1,-18,-36,7],#[67,-15,49,-78,50,-1,57,42,-100,-40,-9,-5],#[59,34,100,77,-80,13,-87,5,-27,26,-51,-11],#[69,-48,-53,20,-76,100,39,-18,53,-31,-3,50],#[17,37,16,-28,29,-100,6,22,-14,-14,-9,7],#[70,-34,37,100,-4,38,-34,-10,-22,10,-19,22],#[95,-2,-96,47,50,-68,100,1,37,-79,18,15],#[10,20,65,11,71,-100,-9,21,-87,13,24,-55],#[100,85,70,-98,14,74,47,-74,-38,-64,-86,-32],#[3,14,-74,-100,10,-50,78,13,24,-36,10,59],#[14,6,47,-26,39,-76,-17,55,-100,30,14,8],#[19,-100,-42,66,50,34,51,50,-31,-23,26,20]],ps:=[(.pivot 347 5,16,25),(.pivot 2403 4,18,25),(.pivot 3880 7,19,20),(.pivot 87 7,20,19),(.pivot 3281 9,22,21),(.pivot 3716 5,25,16),(.pivot 1676 4,25,18),(.pivot 3720 8,25,20),(.pivot 3716 4,25,27),(.pivot 363 4,27,25),(.tangent 209 6 33,19,0),(.tangent 3712 320 35,26,0),(.tangent 83 132 33,19,0),(.tangent 3712 20 36,27,0),(.tangent 808 6 33,22,0)],ts:=[36508557312,6820747779,7505730054,17671143948,73367052306,57115433493,12370598430,96869572638,47042021409,281389326375,115950770730,100696352289,48786474,2698277391,15536779809,12556990491,52963080237,44322551856,8747513910,9608658438,143198289417,122511195663,60400369185,7096008231,88507448883,78390002718,118994273316,111153546285,14117274675,126029694015,15402306090,80409561645,43140549168,104006453823,11372630040,110548783131,26820513822,31031070756,92950007859,125510651967,111439024197,20844418608,11861793807,5002533930,78832770108,46847794239,99568622661,20546454552578,1974126772229,22941662183432,78643200000011,22239060688910,3395511386129,24993028374548,644374855703,9492604649498,42252126388253,4720164865,247048175648,8320305070115,8719958020,8339324935,112066560038,5716574218,4661423898665,13937147917,17765498896,31212699667,9280684054,20389036057,4536677695532,5972951068,6125518879,41699770402,36083073061,87824793640,47288156203,41303408686]}) (.leaf {ix:=[2,11,18,20,21,25,26,27,28,30,31,32,33,34,36,37,38,39,40,41,42,44,45,46,47,48,49,51,53],sq:=[#[100,-64,-30,46,-22,-12,34,-2,-58,59,-44,8],#[61,100,81,-58,-96,-99,-56,22,-51,17,-2,8],#[13,3,63,100,-29,56,-81,-39,32,-5,-16,50],#[100,-22,14,60,-8,-15,-21,41,-36,-7,-26,10],#[33,57,22,-56,-93,-100,31,-52,-4,87,-73,15],#[16,10,-100,71,25,-51,96,-29,74,-49,-36,-23]],ps:=[(.pivot 347 10,16,17),(.pivot 347 5,16,25),(.pivot 331 5,16,27),(.pivot 2403 4,18,25),(.pivot 355 4,18,25),(.pivot 3880 7,19,20),(.pivot 87 7,20,19),(.pivot 302 9,21,22),(.pivot 3281 9,22,21),(.pivot 3716 5,25,16),(.pivot 3724 4,25,18),(.pivot 1676 4,25,18),(.pivot 3732 3,27,18),(.pivot 3732 6,27,21),(.tangent 808 6 35,22,0),(.tangent 209 6 35,19,0),(.tangent 3712 320 35,26,0)],ts:=[1274049024,473459715,1068002313,500986386,428628504,14968344,1031817243,7884324,429414948,781742628,73158183,99899943,321676839,7547417136,503344179,1606711299,640972806,2815457319,264271917,133724211,1780512828,280002054,1944878619,224951844,425492007,150240810,498630189,263487027,491552319,77890563,313035267,889489935,2831976981,3992750616,699173433,4013197884,776245260,378310671,3218903070,3095433252,3682897974,4236546117,303601221,199007286,202939449,191929410,3599540760,1716036129,4058817084,798270021,167551566,3780421635,2323163151,2965678134,1277995065,47381741570,555710939141,786432000008,138566959115,448876511246,430611628049,634222018580,566806708247,420970758170,120212422685,1740374048,28747235363,553269854246,224387137577,176160769,198180868,768344071,184095866924,130363686959,1224474634,3145741,486801424,222830002226]})) (.leaf {ix:=[2,9,11,13,21,22,24,25,26,27,28,29,32,33,34,35,38,39,40,41,42,43,45,46,47,48,49,50,51,52],sq:=[],ps:=[(.thin 215,19,0),(.pivot 31 5,0,26),(.pivot 3880 7,19,20),(.pivot 87 7,20,19),(.pivot 303 9,21,22),(.pivot 302 9,21,22),(.pivot 303 4,21,26),(.pivot 3281 9,22,21),(.pivot 4032 3,26,20),(.pivot 4032 4,26,21)],ts:=[173815296,577250310,448290822,77884422,224928786,118775826,71592978,88883733,136072731,57434139,54291483,143932446,110914590,176964129,34630692,62151210,83389482,112489002,318534192,25979958,110131242,18120192,42499614,9469479,16547391,343704594,7111707,444367911,209224746,40141884,25987587,118000137,165186063,339773970,88902168,217090587,466389537,164399652,111708714,203721264,111708723,40931328,106991655,106991664,32282142,36214314,98343942,39361545,45653004,191929362,35429400,84188208,187210803,114072630,17343054,296527920,59811918,183283206,27569673,373599768,343715361,263499312,17346102,36220476,429436482,82619982,88911447,42706403330,66366996485,35411460104,78643200011,44608782350,56951046161,35153510420,16643260439,18201968666,59931623453]}))))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B4Child30_Chunk_4

namespace B4Child30_Chunk_5
open B4Child30_TwelveFastB30 B4Child30_TwelveContextB30 B4Child30_TwelveRawB30 B4Child30_ErdosPhysicalShrink25 B4Child30_TwelvePhysicalB30
def path : List Nat := [347, 2724, 2403, 3880, 119, 3792]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 363 (.split 151 (.split 63 (.split 1417 (.leaf {ix:=[3,4,9,11,19,24,25,27,28,29,32,33,34,35,36,37,38,39,40,41,42,43,44,46,47,48,49,50,51],sq:=[#[27,48,-35,-25,-54,-26,100,-52,84,-47,-61,23],#[12,-6,25,42,25,-19,-100,1,-45,84,30,-16],#[48,-26,59,-100,33,-32,10,72,-85,-22,-4,28],#[50,-73,40,-77,54,10,51,35,-100,16,16,80],#[33,85,-4,-100,-40,-86,87,31,-4,-67,-42,-9],#[57,27,64,12,51,16,-5,-9,-100,-9,-11,22],#[47,-43,40,-75,-100,54,-25,1,3,46,-26,56],#[84,66,-8,95,-49,69,15,-100,74,-57,-70,-23],#[13,15,15,-5,-50,-42,100,-21,85,-83,-57,-62],#[6,-26,-26,22,-99,100,-9,-42,57,35,-28,57],#[100,48,48,-46,-12,37,-8,-7,-58,-16,-46,6],#[42,-48,62,48,12,54,-100,15,-81,68,17,10],#[60,-9,10,65,-46,93,9,-100,78,-22,-44,-16],#[7,9,86,-15,100,-4,-98,39,-94,-17,38,-32],#[61,55,10,-100,30,-19,92,3,-21,-93,-34,-6]],ps:=[(.thin 1692,18,0),(.pivot 2724 10,17,16),(.pivot 3880 6,19,23),(.pivot 87 7,20,19),(.pivot 3728 2,21,22),(.pivot 3776 8,21,24),(.pivot 363 2,22,21),(.pivot 151 6,23,19),(.pivot 63 8,24,21),(.tangent 23 192 33,19,0),(.tangent 3712 320 35,24,0),(.tangent 3712 20 34,22,0),(.tangent 23 192 32,19,0)],ts:=[16831245312,324029955,6846706185,13680013836,1998343698,9575623701,107770392,5100827163,686578206,3535037982,6534491169,5506626081,847793700,8738067495,2783210535,19439841840,8288237586,12345440292,2940500010,1090025517,1994422326,1101823539,13257704457,943752246,291801615,9599224341,14788889139,2672331324,3021507138,6975688704,1812762630,16734523410,589074459,10311733290,12777197613,7242289200,1389662274,4345075257,1340118588,24356625426,3365182500,3810303021,5479111737,2046336069,17008991304,23149453881,138455094,3078137913,1845798981,13350512712,840059584514,136501788677,4611099328520,2134440935435,2248518402062,3445382184977,7864320000020,81231347735,3663396077594,316883337245,462538407968,1075052545,836854874147,2361655300,7836008455,1316487178,2019557389,158859280,630718483,4548722710,6965428249,10444603420,2551185439,2205155362,897318949,219635515430,2194145320,7619739691]}) (.leaf {ix:=[4,5,9,11,19,20,24,25,27,28,29,32,33,34,35,36,37,38,39,40,41,42,43,44,45,47,48,49,50,51],sq:=[#[29,10,10,-79,44,-77,100,-31,36,-78,11,-5],#[80,100,92,-79,21,-51,-95,-11,-56,-12,-33,-25],#[14,-7,-7,-41,100,-49,52,22,-39,-51,42,31],#[100,59,59,-13,19,-4,-16,-48,-7,-36,-51,-46],#[7,15,15,42,-4,41,-100,-33,-31,60,25,23],#[9,-52,-52,86,-29,100,32,15,31,3,-45,-36],#[36,54,54,5,-14,-4,-16,-100,80,-29,-53,-57]],ps:=[(.pivot 3880 6,19,23),(.pivot 87 7,20,19),(.pivot 3792 2,21,22),(.pivot 3728 2,21,22),(.pivot 3792 8,21,24),(.pivot 3776 8,21,24),(.pivot 363 2,22,21),(.pivot 151 6,23,19),(.pivot 63 8,24,21),(.tangent 23 192 30,19,0),(.defect #[4,2,4,2,4,2,3,1,0,3,3,3],0,0)],ts:=[1670393856,8955110409,7055096841,2217765897,3213390345,22744430604,1425811983,8820650511,21644193813,7939047957,7911533589,7313842200,2146202136,5381584923,4990715934,15256025118,8615393316,3456396327,202928679,14160520755,8005122099,12519240246,6736608777,26020707861,15609134622,20502314535,3888152124,4061955123,21225835008,425495049,415271481,1629523977,5977706553,4363163142,7021303326,20179097136,1272485436,15766428714,15355124793,13330848831,9334201413,92054019,12806300178,15672844839,17583088173,6457434672,11454423612,11076149823,7331947083,25518188604,22311120390,1519431183,14665428501,1214295576,10645188126,10220514870,159690318,14442868305,7844666277890,328324349957,2094903066632,7864320000011,3369803710478,7576643174417,7360461668372,2892879888407,4407816093722,7633895425,2133590020,794153975837,13819969543,2931818506,62601560096,25216155661,1513881616,12393381907]})) (.leaf {ix:=[8,13,16,17,18,19,20,23,24,25,26,27,28,29,31,32,33,34,36,38,39,40,41,42,43,45,46,47,48,49,50],sq:=[],ps:=[(.thin 215,19,0),(.pivot 47 8,1,21),(.pivot 87 7,20,19),(.pivot 55 3,20,24),(.pivot 299 2,22,21),(.pivot 151 6,23,19)],ts:=[11026959,174607890,120354840,149435931,236732955,87312417,174614049,62160423,149455911,28342332,210799143,174624801,22844937,11834922,34641453,154965552,202151478,84973113,171482115,80256027,123509790,152607783,221813817,124297740,94413336,44081700,143172159,5546562,104636997,11838033,87336993,167554584,250916412,105426495,174632514,22066176,44872710,235975689,74757141,35435544,89699358,108573732,232043559,74757165,74757171,193508409,78643200002,60788834309,33373028360,59686256651,58582892558,46677098513]})) (.split 63 (.split 1417 (.leaf {ix:=[3,6,10,11,19,20,24,25,27,29,30,32,33,34,35,36,37,38,39,40,41,42,43,44,46,47,48,49,50,51],sq:=[#[4,69,35,100,-38,17,-26,-38,19,-13,-78,-91],#[24,-7,24,100,-54,44,-37,-45,48,15,-22,-17],#[37,-1,14,63,29,27,-93,58,-100,40,30,28],#[24,42,49,76,92,-42,-38,-46,-100,32,68,41],#[33,61,-55,6,68,-80,100,-42,51,-85,7,-37],#[100,45,73,-2,-39,94,48,-69,-31,-42,-66,30],#[34,-3,-38,-25,-74,-27,100,8,80,-41,-62,-33],#[23,-61,33,-83,-100,20,-18,12,-12,97,6,52],#[27,41,16,-100,59,-1,84,-10,-77,-36,-2,62],#[65,-20,25,36,-29,-2,-100,-16,-31,79,55,29]],ps:=[(.thin 1692,18,0),(.pivot 149 1,3,23),(.pivot 2724 10,17,16),(.pivot 87 7,20,23),(.pivot 3728 2,21,22),(.pivot 3792 8,21,24),(.pivot 3776 8,21,24),(.pivot 363 2,22,21),(.pivot 3944 1,23,3),(.pivot 3904 7,23,24),(.pivot 63 8,24,21),(.pivot 63 7,24,23),(.pivot 31 7,24,23),(.paired 556 258 #[50,50,51,100,50,100,50,50,50,60,50,50],0,0),(.defect #[2,4,2,4,2,4,3,0,1,3,3,3],0,0)],ts:=[19862942208,10684495878,37711781385,89592701961,28634789385,3476840457,3330567177,122357053452,31827709455,11395428879,100415599122,8030287890,96278959125,80567619096,88798425624,43650938904,37961086491,8786047515,110721792027,16261077537,63616869921,28375282209,24098666532,111652919850,82383499818,142551842325,74515250715,62747868729,24207982140,34462270518,74432678409,10012889106,16080211998,67449950265,687378501,3872429568,30106228245,160953570861,174813648432,14446007862,32833575996,69499396611,62255571471,57564504603,259829310006,1373151813,29479446588,5733920256,199011864,8186015268,9689673258,57682472520,228760530507,78643200000002,30338015035397,10712322932744,27818858643467,53789090906126,24818894241809,42399543853076,76818564513815,42409724215322,800262979613,23869962584096,46701686292515,20021186396198,18599116841,12738625537,100042014724,69010194439,18261737482,106498621453,53741617168,120198266899,24458821654,25143017497,33988018204,147214565420]}) (.leaf {ix:=[3,4,6,9,11,19,20,24,25,27,29,32,33,34,35,36,37,38,39,40,41,42,43,44,47,48,49,51],sq:=[#[22,-7,0,-48,-66,-4,100,23,40,-48,-68,-15],#[62,59,47,70,95,-6,14,-100,38,-76,-49,-69],#[30,-28,24,-28,2,-21,44,65,-100,8,36,48],#[15,-5,0,-9,-42,-42,100,7,43,-48,-53,-35],#[8,-18,-20,-30,3,-28,100,-2,55,-62,-24,-22],#[27,40,20,40,100,33,-82,-49,-94,24,84,63],#[19,20,34,46,-85,39,-100,-24,16,69,-47,-34],#[16,27,14,33,0,30,-100,10,-82,56,26,36],#[60,-5,58,-5,-56,-9,100,5,27,-57,-89,-79],#[3,-31,-15,-50,51,-46,100,34,-39,-36,49,52]],ps:=[(.pivot 149 1,3,23),(.pivot 23 7,20,23),(.pivot 3792 2,21,22),(.pivot 3728 2,21,22),(.pivot 3792 8,21,24),(.pivot 3776 8,21,24),(.pivot 363 2,22,21),(.pivot 3944 1,23,3),(.pivot 3936 7,23,24),(.pivot 63 8,24,21),(.pivot 63 7,24,23),(.tangent 149 3584 40,22,0),(.tangent 149 66 40,23,0),(.defect #[4,2,4,2,4,2,3,1,0,3,3,3],0,0)],ts:=[3910169088,39535538694,45473888262,111935235084,224472082956,41270392332,50285263884,9284645388,181143614991,21117302799,13189280274,211128694296,120579707928,55706939928,5675696667,101232701979,55694344734,59321370654,44470399518,13964703774,26704896039,49244040231,189464864307,201089120307,1896119808,27853094409,136228142616,90523860510,155439103536,4916018748,14194345011,153962187267,5523147276,93202450959,2102954529,143165991,2028243516,109115117613,88171647024,28931298843,20313578499,122999577606,225061936146,194288661,244289412120,7958731806,186960092214,38151430662,126691877394,209437106712,15353553435,44641853982,172219998768,69378532442114,443476869125,29508238049288,57365158428683,7161422020622,61363096387601,78643200000020,46003801030679,162576728090,2631559544861,33453851541536,5873830723619,5775556609,6875774980,12674924551,446892343334,7590641674,69178490893,1000824373289,17957388304,59987460115,109061603350,37552914457,45587103772]})) (.leaf {ix:=[4,9,12,15,16,17,19,20,22,23,24,25,26,27,28,29,30,31,32,34,35,36,37,38,39,40,41,42,43,46,47,49,50],sq:=[],ps:=[(.pivot 31 7,0,23),(.pivot 23 7,0,23),(.pivot 47 8,1,21),(.pivot 149 1,3,23),(.pivot 87 7,20,23),(.pivot 55 3,20,24),(.pivot 3792 8,21,1),(.pivot 3728 2,21,22),(.pivot 299 2,22,21),(.pivot 3944 1,23,3),(.pivot 3880 7,23,20),(.pivot 4032 3,24,20)],ts:=[7887372,18905103,173821458,302799381,134495262,55079454,106185249,115625505,71596065,30706209,72373287,72380967,9475629,81828909,22055484,2396232,90481197,72394791,22851072,18132489,40939056,74755647,831048,81048585,16561176,15774756,15774774,5551161,22852671,35435586,19706949,51952134,36223521,43301415,51952179,51952194,11844168,64536579,48021513,21282828,73973775,29933592,45662235,86556711,7127106,26787909,26250313730,3163815941,12111052808,59258437643,5906104334,46062108689,10174857236,8539078679,78643200026,9043968029,5845549088,8671985699]}))) (.split 213 (.split 299 (.split 127 (.split 874 (.leaf {ix:=[4,6,9,19,20,22,24,25,27,28,29,32,34,36,37,38,39,40,41,42,44,45,46,47,48,49,50,51,52],sq:=[],ps:=[(.pivot 3880 1,19,23),(.pivot 3792 2,21,24),(.pivot 3792 8,21,25),(.pivot 3776 8,21,25),(.pivot 3732 8,22,25),(.pivot 3732 0,22,26),(.pivot 213 1,23,19),(.pivot 299 6,24,22),(.pivot 127 7,25,19),(.pivot 874 0,26,22),(.pivot 362 0,26,22),(.defect #[4,2,4,2,4,2,1,1,0,0,3,3],0,0)],ts:=[12609662976,6481786368,27407969283,1296840201,29970164745,8338564620,11459897874,18556660245,16347586581,9374286360,2920042008,2546494494,1171017252,12739433508,1683775530,13601364525,9509563437,15326797872,22515575856,1321234950,3121377804,2546496030,8713695780,3917247015,12739441194,25528399872,12781123593,12781123605,1171028007,25519749162,38308707861,20194033200,2546500638,4189358631,19677350445,8713703439,35531034645,8940982302,979144737,4957704231,32184766506,3800862765,158897688,433364022,15064146462,3583812144,1958257230,999598080,20503111689,32396322828,27466967061,2386864158,41380522032,1742718369794,3545778094085,4157688250376,1936909664267,109180354574,1591866556433,7864320000020,86677389335,6299123712026,2782015782941,6844191866912,40671903779]}) (.leaf {ix:=[3,4,11,19,20,24,25,27,28,29,30,32,33,34,36,37,38,39,40,41,42,44,45,46,47,48,49,50,51,52],sq:=[#[100,-18,-37,38,-54,-18,9,-23,-48,34,60,0],#[16,-51,-38,27,-19,8,33,100,-14,-42,-50,0],#[43,76,74,-43,-28,-46,-100,77,-82,32,-57,0]],ps:=[(.pivot 347 10,16,17),(.pivot 331 5,16,22),(.pivot 3880 1,19,23),(.pivot 3792 8,21,25),(.pivot 3776 8,21,25),(.pivot 3732 6,22,24),(.pivot 213 1,23,19),(.pivot 299 6,24,22),(.pivot 127 7,25,19),(.pivot 123 8,25,22),(.pivot 107 8,25,22),(.tangent 322 41 35,22,0),(.tangent 3840 192 36,25,0)],ts:=[1006662144,171449859,2008558083,1399087107,1273238022,1542213126,2731305990,607941126,762868233,2604681234,1631086098,7105554,199782933,648827928,2203611675,1002730014,1026322977,23616036,121139751,129002547,1285847046,547387419,19691556,2343598119,587495469,1103394870,933525561,317750787,3050601990,235175460,3295182378,664567350,1159233084,965770815,538739730,2599191603,498631740,1184400447,998016066,68454969,221809212,1493471238,157323282,876123651,1309447686,3389560377,408984654,402696204,2287773714,1928374293,323266611,747939900,1114417215,4815366225,87338499,1109700102,28356120,120368673,1809624648,1865461332,53098315778,409396051973,727994597384,245953462283,564526055438,786432000017,781302890516,563454148631,168150958106,221887070237,14478999584,645660673,1089208324,117964807,58345390115,21634744358]})) (.split 814 (.leaf {ix:=[4,5,6,11,12,15,18,19,20,21,24,25,27,28,29,30,33,34,35,36,37,38,39,40,41,42,44,45,46,47,48,50,51,52],sq:=[],ps:=[(.thin 215,19,0),(.pivot 331 5,16,22),(.pivot 119 3,20,25),(.pivot 3792 8,21,1),(.pivot 3792 0,21,26),(.pivot 3280 0,21,26),(.pivot 213 1,23,19),(.pivot 3968 3,25,20),(.pivot 814 0,26,21)],ts:=[7881216,45631488,6316032,46436358,23628297,154963989,18891291,9474078,145506849,268992033,92046369,184061985,66080295,30707754,14192688,15754803,52726323,62951487,6325314,16553472,91264530,170694177,9475629,11048496,47224371,36214329,88118844,8689227,182492160,51944466,63740961,11836464,20487219,99916857,59022411,3972174,50373120,40935945,66101820,3973698,40936014,3973713,51947571,47228988,6334533,52734036,273722913,128232999,15773232,59813445,111719484,10271304,22855680,56672328,439664727,73188867,26789388,7128591,26002968,837150,95208993,53528100,44090925,26002992,75548214,93636162,101500509,78643200002,36136550405,17781227528,47635759115,11543248910,5203820561,26128416788,6157762583,18415878170]}) (.leaf {ix:=[4,11,15,16,19,21,23,24,25,27,28,29,30,31,32,33,34,36,37,38,39,40,41,42,43,44,46,47,49,50,51,52],sq:=[#[40,32,32,-36,59,-100,61,82,-73,-49,-65,-16],#[100,-18,-20,20,-15,-37,22,58,-79,-33,20,0],#[22,-4,15,33,-88,52,-100,-2,-17,45,22,0],#[66,13,-97,30,-85,11,52,-61,100,-37,-29,0],#[17,37,46,70,-20,58,-100,-14,-22,9,-9,31],#[41,26,-59,-49,-100,51,21,-38,60,-23,-31,74],#[77,-15,-11,-2,-13,-31,46,64,-100,-10,-17,0],#[24,17,-66,59,63,-63,100,-56,50,-45,-8,0],#[19,4,-78,-7,-100,6,7,-11,24,21,19,0],#[10,-23,-23,57,-42,10,-8,-100,47,26,64,0],#[100,-42,-42,27,0,-8,63,22,-100,-30,59,0],#[7,36,36,44,-44,36,-100,25,-70,30,18,0]],ps:=[(.pivot 47 8,1,21),(.pivot 331 5,16,22),(.pivot 2403 3,18,22),(.pivot 3880 7,19,20),(.pivot 87 7,20,19),(.pivot 3792 8,21,1),(.pivot 3716 5,22,16),(.pivot 3732 3,22,18),(.pivot 3732 6,22,24),(.pivot 213 1,23,19),(.pivot 299 6,24,22),(.tangent 808 6 34,26,0),(.tangent 298 516 32,26,0),(.paired 209 3840 #[0,50,50,50,18,50,62,63,50,50,50,50],0,0)],ts:=[3579065856,3163834371,1329091587,1294493187,7250148867,346063878,1899267081,6800311308,3852742671,4857037839,7898130,6138135573,2931055128,3636492312,11326227489,2690411565,795113517,4219241517,20700496953,12484643328,4008479280,533236275,14280067647,3898380354,17722283520,6116120067,3332150820,2392364598,753440316,9173767743,6927717957,6115335168,1222155294,3494943795,9821002821,7151854083,15913493016,3541344795,128229954,12797649477,14346134091,1388881998,839167554,3323507715,1377874983,19136295999,1124643918,41475683409,4249926222,7184104017,714681876482,7864320000005,400467689480,587680972811,2649462669326,1438025515025,280988221460,325149523991,1778577309722,2628656037917,1255736082464,463669297187,638582785,3021471748,3912499207,887881738,352861814822,21623734313,8665694221,6149898256,4875091987,1902379030,1581514777,2628255772,770703391,1250426914]}))) (.leaf {ix:=[3,4,6,9,11,19,20,22,24,25,27,28,29,32,33,34,35,36,37,38,39,41,42,44,48,50],sq:=[],ps:=[(.pivot 47 8,1,24),(.pivot 298 0,5,24),(.pivot 3880 1,19,23),(.pivot 213 1,23,19),(.pivot 3792 8,24,1),(.pivot 3796 0,24,5),(.defect #[2,4,2,4,0,4,0,0,1,0,3,3],0,0)],ts:=[4967122944,17870894595,5071719939,7667733507,1626370563,1581522444,3028578828,5578956303,16901225487,13679215119,522212367,1476951567,2207526930,25359300114,24852056082,28894311960,3893638683,14872230939,29208115227,10815028254,14364985374,417618462,104621601,3549972516,4549533732,5593920054,2610200121,23986993212,7667745804,4609311759,26821297170,2610201621,134513691,4549542948,21361099821,7667745843,2610203142,11695065609,7667747355,9666071070,4698966564,12277025331,7667747382,2192609316,18482761782,12873142332,30968157702,3013645833,29178238479,8338576917,4669085211,26716706334,24106538532,23300445741,3800888770562,5053929750533,6327853645832,7864320000011,5811720683534,1035249647633,50718572564]})) (.leaf {ix:=[3,4,8,11,12,15,16,17,19,20,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,39,40,41,42,43,44,46,47,48,49],sq:=[],ps:=[(.pivot 209 2,4,23),(.pivot 347 5,16,22),(.pivot 331 5,16,22),(.pivot 85 7,20,23),(.pivot 3792 8,21,1),(.pivot 3732 5,22,16),(.pivot 3716 5,22,16)],ts:=[55090176,44832771,243818499,82613763,49565193,106994697,66866700,160473612,106996239,168337938,33071637,160473624,136879131,64528926,10265121,25972260,269766183,480534567,121938471,62956074,136879149,69247542,73955388,109347900,22055484,70033980,62948418,5545026,154183683,99133449,188786736,173058126,98347092,5549634,287093763,120370185,5551170,173061198,38581332,68465754,134527488,37009929,272939568,13417023,7912008,120371787,271366740,31504986,31504989,177782796,42516519,134529069,498647088,7127091,60604488,237551700,5554266,330352167,29935164,46450245,320916486,136104996,3197991,838704,112512057,73976892,114871362,60607557,45665358,45760905218,59898593285,58477510664,78643200011,10960502798,3288072209,8768716820]})))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B4Child30_Chunk_5

namespace B4Child30_Chunk_6
open B4Child30_TwelveFastB30 B4Child30_TwelveContextB30 B4Child30_TwelveRawB30 B4Child30_ErdosPhysicalShrink25 B4Child30_TwelvePhysicalB30
def path : List Nat := [347, 2724, 2403, 3880, 3976, 63, 434, 559]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 814 (.leaf {ix:=[3,4,8,11,16,18,24,25,26,27,28,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50],sq:=[#[100,-93,-94,53,-24,33,36,47,21,85,-41,-71],#[2,11,-23,-37,6,-100,-16,-43,67,71,1,10],#[21,58,56,-85,6,76,-59,-46,-34,77,-47,-100],#[49,68,-32,44,100,-47,36,-34,-18,-60,-8,-77]],ps:=[(.thin 215,19,0),(.thin 4032,21,0),(.thin 3281,24,0),(.pivot 347 10,16,17),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.tangent 209 6 34,19,0)],ts:=[725889024,926433792,652756992,348415488,378301440,383010819,33830406,119554572,424690194,19680786,494693394,390082581,1474586133,693660693,279983640,287851032,272125467,285500955,434924571,581193246,302008353,743204385,294145572,685005351,174612519,93606954,131361834,373582893,5532720,275278902,184054272,43282953,56653824,305952774,132937743,661420053,1237088280,219445281,172259379,397965366,63731769,285505596,91258389,91258395,925662759,1804108824,92832798,1092387876,258769965,372016179,721191990,147883065,70814241,414485052,202936344,70029345,1179684918,1627166235,271357512,278436876,922524690,584358936,66886692,845454381,489200688,989371452,1945672767,786432000002,274169856005,739275177992,116384071691,311831298062,158927683601,105381889,257949700,126615559,355467274,23902027796]}) (.split 379 (.leaf {ix:=[0,3,7,8,9,11,13,14,17,22,23,24,25,26,29,30,32,34,36,37,39,40,41,43,44,45,46,47,48,49,50,51],sq:=[#[6,14,14,-3,-5,-100,41,0,14,31,-64,-13],#[66,-19,-19,37,41,-12,27,100,-81,-48,-21,47],#[50,-89,-89,-10,7,18,7,35,59,100,5,-8]],ps:=[(.pivot 2724 10,17,25),(.pivot 2692 10,17,25),(.pivot 3968 6,20,21),(.pivot 3712 2,20,25),(.pivot 63 6,21,20),(.pivot 3281 8,24,23),(.pivot 3280 8,24,23),(.pivot 347 10,25,17),(.tangent 3264 768 35,21,0),(.tangent 3712 320 34,21,0)],ts:=[2331804672,1049914371,244609539,1015317507,800618511,1126204434,2004648981,2442691608,770723361,273701409,744777249,1828474404,3140255268,1809613860,221021223,652767792,818706480,667716132,1274841651,71600694,780962370,1121488899,30707778,831295560,314611203,1191482952,1513921536,3531906054,486054951,918592572,666934335,419994693,236756040,1914217026,585148419,1700309001,622897191,448309299,226535478,2470225983,257992773,445950024,117222945,3831541284,1362144828,1379446338,1263054408,3044322900,969716751,401126448,237548595,16561230,1772665356,1715255826,1200142875,39369246,217889313,377535015,110934570,409778739,2312944185,1901640273,181804204034,563437633541,786432000008,202377265163,743338672142,1904738321,461943865364,587125751831,478937089,679477252,260308999,72292761626,65651343389]}) (.split 1370 (.split 685 (.leaf {ix:=[2,3,10,17,21,24,25,26,29,33,34,35,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53],sq:=[#[100,-49,-49,50,4,-43,47,47,-22,-13,12,18],#[52,45,45,100,-41,24,-25,-55,-14,4,-17,-46],#[60,15,14,-37,40,-100,42,51,-33,-31,-69,-15],#[41,32,33,100,53,86,6,-17,-61,-55,-46,-36],#[84,-26,23,100,39,38,58,-50,-11,-72,26,-77],#[89,21,21,30,59,-41,48,78,-75,-100,-52,-6],#[8,-100,-100,-31,-27,-28,63,93,21,-7,84,48],#[36,-14,-14,100,-59,44,-13,14,-9,19,-9,7],#[34,8,8,-100,-37,32,-83,83,-78,80,-61,61],#[100,-23,-28,-33,-22,-86,60,66,-40,-15,31,-13],#[100,83,52,48,95,50,-3,-42,-90,-62,-43,-91],#[1,31,-39,11,51,-100,2,37,-8,29,-90,74],#[100,3,-6,-98,45,-63,69,50,-77,-65,58,-47],#[55,80,10,100,38,57,-21,-3,-74,-42,-50,-44],#[65,-62,-37,100,-55,-20,52,12,-7,9,42,43]],ps:=[(.pivot 347 5,16,25),(.pivot 2724 0,17,26),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 558 8,23,24),(.pivot 3281 8,24,23),(.pivot 3716 5,25,16),(.pivot 1370 0,26,17),(.pivot 1370 11,26,27),(.pivot 1362 11,26,27),(.pivot 685 11,27,26),(.tangent 209 6 33,19,0),(.tangent 209 6 32,19,0),(.tangent 3712 320 34,21,0)],ts:=[82207325199,119673738255,16008626706,75905653266,44496345630,73577028132,68067284007,15533631021,119374900224,62242188294,40254336009,33778854930,41741478933,43908885528,37147143195,321678378,11396213814,43158630957,42993481740,183946475550,201201580065,10844928042,116294450742,158824694805,4038362151,102057673770,271144485933,76740068406,553514469933,101225630262,159261166140,384352160322,32404181037,122975195202,130228459056,130300810818,174713773059,118434339855,756587553,7482154023,76816358448,100815117375,268605103170,44405922888,220896207375,52904108583,74298991149,17749025340,192306258507,32278760128514,55544145248261,74589323132936,30191342321675,78643200000014,17739725144081,21167666626580,5129813360663,13074401329178,36988856303645,31046020890656,12641894401,207408070660,105165619235,13013876743,25434783754,21223440397,11259086635046,57693437968,30296506387,27391426582,71112327193,8267467063337,38254411804,64284524575,10351804450,12277776421,44065357864,13561233451]}) (.leaf {ix:=[0,3,8,11,17,24,25,26,27,28,32,33,34,35,36,38,39,40,41,42,43,44,45,46,47,48,49,50,52,53],sq:=[#[100,62,-2,-32,-17,-66,-37,45,-41,-64,75,-43],#[51,24,10,31,37,-100,-3,49,9,-31,-77,38],#[30,-65,-2,-100,-18,-21,21,54,-4,13,-2,-16],#[48,44,12,-36,-7,-100,28,65,-46,-23,-42,-6],#[58,8,-44,10,-40,1,6,-4,-29,-13,100,-36],#[40,52,54,41,100,68,-6,-24,-80,-89,-3,3],#[39,-31,54,39,-55,-5,4,-21,-49,37,4,100]],ps:=[(.thin 1692,18,0),(.pivot 347 5,16,25),(.pivot 2724 0,17,26),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 558 8,23,24),(.pivot 557 7,23,27),(.pivot 3281 8,24,23),(.pivot 3716 5,25,16),(.pivot 3410 7,27,23),(.tangent 209 6 34,19,0),(.tangent 3712 320 35,21,0),(.tangent 298 516 34,24,0),(.tangent 556 129 32,27,0),(.tangent 1664 28 33,18,0)],ts:=[4770514959,8034203154,15039753249,20687907876,1362127911,10266111021,7817160240,5796817971,17915736594,7505736234,4028920371,4668292611,1481670150,3169353228,4181491221,7505739300,19084377639,4629757485,3921970239,8502938112,24377068035,1566607902,12639570465,8746732068,20404013607,2731313724,3529543743,465606162,11982902805,1645254174,16563082788,600086058,4510225971,30370469430,804559881,5659991058,13796416548,19892837427,83884022838,27586501695,16859569218,56512257099,36583283790,3454837311,2736039945,4597524504,11156367408,12228274233,4589660226,15317379150,12311636049,43937213961,12584529459,12815740470,27651780159,27584933451,2252923994114,3237222285317,5559986159624,2340179410955,1908311851022,7864320000017,3444108951572,1970255167511,2478387757082,1834807197725,644087809,1605562269728,1608253444,6083837959,1268387414051,612338761766,79222013993,4934074378,4076863501,817889296,2832728083,573100523564]})) (.split 399 (.leaf {ix:=[0,3,7,11,18,24,25,26,32,33,34,36,37,38,39,40,41,42,44,45,46,47,48,49,50,51,52,53],sq:=[#[84,-56,-83,61,100,-12,12,87,-90,62,-68,65],#[4,45,39,23,54,22,8,6,-35,-100,-9,12],#[8,32,21,17,4,34,96,-78,24,-100,-24,-34],#[34,-62,36,-100,-10,13,29,36,-3,-23,0,-3],#[7,49,49,29,100,11,18,2,-67,-91,-32,-51],#[82,-25,-25,-33,8,-33,4,100,-79,22,10,18],#[100,43,43,-17,-52,59,-41,-41,-2,6,-61,14],#[10,-21,-21,-100,18,23,58,-15,31,-46,-9,13]],ps:=[(.thin 1692,18,0),(.pivot 347 5,16,25),(.pivot 346 10,16,26),(.pivot 3976 6,20,21),(.pivot 3968 6,20,21),(.pivot 558 8,23,24),(.pivot 3281 8,24,23),(.pivot 3280 8,24,23),(.pivot 3716 5,25,16),(.tangent 209 6 32,19,0),(.tangent 46 768 32,24,0),(.tangent 556 258 33,24,0),(.tangent 83 132 33,19,0)],ts:=[174603267,378298371,176954889,633885705,464010255,419191311,44055573,116413464,279204891,231226398,1075863591,1008228906,38561298,758933037,719612928,225733635,372009999,67660848,529296435,148663350,322466349,817152,591427587,446724144,83395596,810845217,165184548,858817581,902857776,68453427,327975990,213158415,557615652,621316650,804555309,2823326256,257198646,2265745986,218665026,194287113,1212718110,552115239,30710826,654351408,5545032,77110347,549757446,28353039,1077453333,119579166,1420337709,477405744,9478713,235971135,1075880517,235184712,13904904194,184537055237,513372585992,42433511435,786432000014,356197072913,106130571284,53092810775,213417984026,31457281,61341700,47484764189,14690549792,35241590819,463208455,456130570,1555562509,456917008,1239416851,326369302,44937510950]}) (.split 1362 (.split 685 (.leaf {ix:=[24,25,26,29,30,32,34,35,36,38,39,40,41,42,44,46,48,49,50,51,52,53,54,55],sq:=[#[25,78,18,-7,90,-100,14,44,-99,-23,-76,30],#[47,8,22,100,52,96,18,-46,-42,-48,-20,-54],#[96,-93,-6,-100,20,25,59,81,-46,-54,52,-40],#[67,-8,-21,-12,69,-23,68,100,-91,-78,-20,0],#[31,72,100,79,48,66,-47,-62,-48,-42,-76,-60],#[65,-59,59,-59,-100,95,-88,87,-59,67,-87,98]],ps:=[(.thin 1692,18,0),(.pivot 347 5,16,25),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 558 8,23,24),(.pivot 3281 8,24,23),(.pivot 3716 5,25,16),(.pivot 2725 3,26,28),(.pivot 1362 3,28,26),(.pivot 1362 11,28,29),(.pivot 685 11,29,28),(.tangent 209 6 33,19,0),(.tangent 3392 640 33,21,0),(.tangent 149 66 33,19,0),(.tangent 83 132 33,19,0),(.tangent 298 516 33,24,0),(.tangent 3712 320 34,21,0)],ts:=[1565016576,3164163,40909836,749488146,1079003160,772294683,1207190046,718818819,1035750936,421549056,181687305,187192335,259544085,943739937,106976292,325604391,855659562,353917452,1074289167,1817467413,389306913,39344676,2845335558,396386316,501768216,1638162465,2339659812,1206411306,5684356644,1350329898,293365293,3016779312,892629543,1914204720,207648771,906786840,799045665,434927661,663779385,127434243,154959384,355499556,1392803373,1101823536,104629287,106202160,2663680512,2192607747,294947358,1469090340,1266190890,3507522093,603228726,1016891961,335055426,39618871298,499698106373,786432000008,266627186699,630385803278,70705741841,76201328660,408302911511,486820282394,553661497373,380487598112,72558575651,80878239782,9442689065,419954689,632291332,104595463,67889528876,26921140271,77919682610,1156055050,1270087693,776208400]}) (.leaf {ix:=[3,4,11,18,25,28,30,32,33,34,36,38,39,40,41,42,44,45,46,48,49,51,52,53,54,55],sq:=[#[56,43,35,61,11,-100,-23,82,-13,-68,-74,34],#[100,-40,-90,-67,-22,-34,32,71,-29,18,21,-69],#[45,54,6,65,-100,62,-86,-7,-29,60,-41,-68]],ps:=[(.thin 1692,18,0),(.pivot 347 5,16,25),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 558 8,23,24),(.pivot 557 7,23,29),(.pivot 3281 8,24,23),(.pivot 3716 5,25,16),(.pivot 2725 3,26,29),(.pivot 677 3,26,29),(.pivot 3410 7,29,23),(.pivot 3410 3,29,26),(.pivot 1362 3,29,26),(.tangent 3712 320 34,21,0),(.tangent 209 6 34,19,0),(.tangent 808 6 33,24,0),(.tangent 298 516 33,24,0)],ts:=[9830406150,5527053318,4575472134,2461545990,7276084230,2496943116,8517072405,11838182427,3460322337,10902328359,4524366363,12031646238,4883765799,6116106276,6030385200,3408422448,9586633728,10159942662,24778927122,3744230424,40216587306,2057333805,7729081392,34319920182,6842774025,12567998991,10659328533,1263039003,4085543463,22519509546,10995135030,11411159052,21924968472,31910295591,75843532842,32647182381,329545776,44004046905,1905555516,4382817837,39196591107,1656259602,9645622293,3980952606,10507551783,5952537657,5424056844,10699442730,549751344,28672559670,3078916665,9452163126,66470843910,38907188775,4739077674,45205722672,12221191749,5026911816,3045778784258,2402919383045,418608316424,3919560572939,7864320000014,740074979345,1553303863316,2543644311575,1654565634074,5254194659357,1356830343200,5081154453539,1724628074534,5819596801,2040791044,7843086343,1516885770281,1560666439724,70817415215,814908702770]})) (.leaf {ix:=[0,3,11,18,22,24,25,30,32,33,34,36,38,40,41,42,43,44,45,46,48,49,50,51,52,53,54],sq:=[#[47,21,-3,31,100,-11,-12,47,-81,-24,-21,20],#[90,62,-100,41,-40,-31,58,-36,35,3,-38,52],#[2,-41,-41,20,-84,5,-11,13,100,33,-17,24],#[38,-44,-44,-100,3,-32,10,99,-43,31,11,43],#[63,-30,-16,68,77,76,77,46,-85,-100,6,-31],#[27,-63,-30,23,-77,100,-3,-37,43,19,43,0],#[12,-80,21,-54,0,19,-51,100,-80,71,7,31]],ps:=[(.thin 1692,18,0),(.pivot 347 5,16,25),(.pivot 338 10,16,28),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 558 8,23,24),(.pivot 3281 8,24,23),(.pivot 2733 10,28,16),(.tangent 298 516 33,24,0),(.tangent 209 6 32,19,0),(.tangent 149 66 33,19,0),(.tangent 3392 640 33,21,0),(.tangent 83 132 33,19,0),(.tangent 1792 2240 33,21,0),(.tangent 3712 320 34,21,0),(.tangent 1664 28 33,18,0)],ts:=[559959555,528489990,498613263,925650447,197414418,2553566226,135281688,717247518,683430948,38558211,1604344338,173038101,306731550,224945679,331901994,1329099270,496267800,998797851,51147321,334264320,338982921,734558223,1449424914,827357205,48003096,885553185,35420202,113276976,1437629970,1089240618,55082541,105414195,453017145,1322810940,732201990,184845351,847809069,86542908,81039402,151031865,309106182,593008146,80254494,242259498,969709113,903648828,169121349,393255948,380673042,80256030,1312594986,390110262,252484665,539532354,161804451842,106257973253,786432000008,579597238283,187192836110,101599936529,49603411988,88854233111,534773761,181665796,3233021978,3586129949,20283654176,16682582051,16687300646,147062791,324796426,3774087209,25030557740,482869261,237502480,432537619,6300893231]}))))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B4Child30_Chunk_6

namespace B4Child30_Chunk_7
open B4Child30_TwelveFastB30 B4Child30_TwelveContextB30 B4Child30_TwelveRawB30 B4Child30_ErdosPhysicalShrink25 B4Child30_TwelvePhysicalB30
def path : List Nat := [347, 2724, 2403, 3880, 3976, 63, 434, 3536, 371]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 685 (.split 1363 (.leaf {ix:=[3,4,5,7,8,21,24,25,26,29,31,34,36,37,38,40,41,42,43,44,45,46,47,48,49,50,51,52],sq:=[#[28,13,13,28,84,83,-65,-63,-43,-63,100,84],#[32,35,35,32,-25,-2,9,90,-100,-66,-57,36],#[35,14,15,35,93,79,-64,-65,-47,-64,100,96],#[27,31,33,27,-37,17,-8,91,-100,-43,-65,39]],ps:=[(.pivot 2724 10,17,16),(.pivot 2724 3,17,26),(.pivot 3968 6,20,21),(.pivot 3720 2,20,24),(.pivot 63 6,21,20),(.pivot 63 9,21,23),(.pivot 3520 9,23,21),(.pivot 3536 1,23,25),(.pivot 684 11,25,26),(.pivot 1363 3,26,17),(.tangent 2688 44 30,26,0),(.tangent 47 768 40,23,0),(.defect #[4,4,2,2,4,2,1,3,3,0,3,3],0,0)],ts:=[52252924425,21219518997,85278349845,274866659349,3871627803,76087319070,190468348455,9071516205,85658984493,7482925104,1603561002,22855312941,38977956867,85859529216,52414149150,71704539681,235415302698,87794938425,26689173522,5635602453,68338612269,23365711920,228098340921,166792035849,37862800908,125504355855,18360860190,20451196458,25778488341,250868696109,57838176792,216547233798,208747401231,23159672850,8964575256,200422232100,302321012778,181701218352,34918405638,306426189330,55646393877,96080008740,74239219239,228908373549,307534272048,351962961465,334905252873,39584308236,44322561042,11823258654,23781743658,64372644912,137477005836,10177258008,6607643181,32410477113,128171942460,6450356802,43502314056,195667468875,61907968593,695530684418,24219438809093,46715393802248,22161851154443,78643200000014,16841015820305,15994843299860,37242252558359,59461443256346,678866190365,3646103224352,25108414465,64770539524,1945872629795,4635230215,20555759626,355386261542]}) (.split 87 (.leaf {ix:=[3,4,7,8,11,21,24,25,26,31,34,36,37,38,39,40,41,42,44,45,46,48,49,50,51,52,53],sq:=[#[52,49,52,49,40,14,-43,-100,28,-61,20,2],#[3,5,-100,-31,-26,-21,35,0,68,-36,59,69],#[79,100,44,-22,79,-48,-46,-94,4,-78,31,11],#[81,78,-31,-2,86,-12,-19,49,-100,-34,-7,-11],#[26,27,0,93,37,85,2,-94,46,-100,28,19],#[100,99,-57,-77,41,-83,-10,21,-32,-13,-7,-16],#[22,23,69,42,63,34,47,-15,-53,-100,-24,-30],#[9,-6,47,12,-17,20,-53,69,-100,90,-69,-68],#[20,17,-34,-8,2,-4,31,100,-92,18,-47,-40],#[21,26,78,85,100,77,-31,-50,-60,-37,-35,-48],#[96,100,-36,-65,57,-69,56,-44,16,-99,-5,3],#[37,30,15,-1,23,6,24,60,-100,-33,-33,-32]],ps:=[(.pivot 339 10,16,26),(.pivot 3968 6,20,21),(.pivot 3720 2,20,24),(.pivot 63 6,21,20),(.pivot 3520 9,23,21),(.pivot 3536 1,23,25),(.pivot 3408 1,23,25),(.pivot 685 1,25,23),(.pivot 557 1,25,23),(.pivot 2732 10,26,16),(.pivot 87 7,27,19),(.pivot 87 5,27,20),(.defect #[4,4,2,2,4,2,1,3,3,0,3,3],0,0)],ts:=[264256512,36727180800,17309380620,4219227660,7214748684,49763854866,14058273810,109951856661,102310894101,97556127765,1272471582,56221261863,147222452778,2519752749,18971125269,25721859075,2669177868,10944801825,2633788461,15561159222,223887783960,261673482267,54306306078,30154194438,37979979288,41737551387,1998356004,20789362233,42655319049,72527938575,258230486040,103549535265,47254373415,7615841337,179324619267,12816517641,146825316885,104940735000,142337149467,16058976804,37187258922,1503693357,91367706633,5432709144,67262779431,2730528822,663787020,43816883733,28144081932,20306500629,70617701421,40480054332,161377459269,46611698810882,78643200000005,12501194637320,46946197438475,34837232615438,7628920455185,9196159893524,49926951665687,24418540584986,13726542200861,9537476886560,4109924302883,390856705,78228750340,10672668679,8613789706,53620506637,43980423184,121558794259,55575576598,453771289,32393134108,47235465247,278098870310,118408347682]}) (.leaf {ix:=[3,4,7,8,11,18,21,24,25,26,30,31,32,34,36,37,38,39,40,41,42,43,44,47,48,49,50,51,52,53],sq:=[],ps:=[(.pivot 339 10,16,26),(.pivot 91 2,16,27),(.pivot 63 9,21,23),(.pivot 63 6,21,27),(.pivot 3520 9,23,21),(.pivot 3536 1,23,25),(.pivot 685 1,25,23),(.pivot 557 1,25,23),(.pivot 2732 10,26,16),(.pivot 3968 6,27,21),(.pivot 3720 2,27,24),(.defect #[2,2,4,4,0,4,0,0,1,1,3,3],0,0)],ts:=[11831894016,6808157187,13469231622,2444258316,774653967,12006472722,10606626834,10192171029,13576982037,7701540888,3137880600,22469176344,31721550360,15366108699,2444250651,16294897182,11966376993,34200384033,2444255271,2444259879,6808171050,392455725,2233496112,13184558643,1598847003,8096348211,1745124906,14767653891,7240714776,8565067809,8189154849,32487544362,13616322096,14788893699,38174235672,7111744539,8914246689,17344797741,1776589875,7589110290,13669016091,27730420272,13577005080,2444273697,699181098,6808186371,32482045446,12501954057,529313307,24362921505,2518986282,7324085808,7843236544514,3088737632261,1865021128712,7864320000011,2450220908558,5614145372177,2715375894548,169313304599,4911519498266,7161765691421,488786362400,27179876387]}))) (.split 446 (.split 1363 (.leaf {ix:=[4,5,8,11,18,21,24,25,26,28,31,33,34,36,38,40,41,42,44,45,46,49,50,51,52,53],sq:=[#[10,100,-21,10,-6,5,-69,-27,5,26,23,-35],#[66,-28,-63,67,100,95,-30,-27,-84,-58,63,70],#[17,46,15,18,-34,-40,-10,100,-66,-46,-41,56],#[67,75,-16,68,15,-30,-100,-20,31,40,-29,-46],#[11,7,21,2,-92,100,-29,-33,25,3,-44,53]],ps:=[(.thin 215,19,0),(.pivot 2724 10,17,16),(.pivot 2724 3,17,27),(.pivot 3968 6,20,21),(.pivot 3720 2,20,24),(.pivot 63 6,21,20),(.pivot 63 9,21,23),(.pivot 3536 9,23,21),(.pivot 3520 9,23,21),(.paired 3264 812 #[50,50,50,50,50,50,0,33,50,50,50,50],0,0),(.paired 31 3264 #[50,50,0,0,86,50,50,50,50,50,50,50],0,0),(.defect #[2,2,4,4,2,4,0,3,3,1,3,3],0,0)],ts:=[6792428544,1510743561,22027984905,22099536402,8167110162,3520874514,4056427029,7552121877,1933859349,17390384664,1430539800,6543134235,7926472731,8930744868,3422575143,1050696237,12622258221,2964088359,4827932205,801400368,9629101068,3599526942,10510691361,13046148132,2268884022,1281913365,13820785203,6418887222,12879427599,5546735634,6551795736,21473556510,10272405555,3676601901,10934584323,20444120082,10881106965,3144188958,908362797,8112079920,8603599926,3968371209,3336079893,1708165683,10987276860,16294120002,6996135942,4145319948,6828625938,1231589397,20947439640,23268200478,3854340138,1647611952,3791425605,3545273871,9166689813,25955440158,10774156845,12976952883,23671641675,2523600519170,4060782526469,6567764951048,7864320000011,854835855374,503884283921,4457335357460,4478495096855,973019283482,637796353,449839108,6403915783,4127195146,14436532237,19306905629,62914592,85687271459]}) (.leaf {ix:=[4,8,11,13,18,21,24,25,26,28,31,32,33,34,36,37,38,39,40,41,42,44,45,46,47,50,51,52,53],sq:=[#[33,-100,-56,15,-61,-4,57,-29,54,85,-94,-19],#[21,-60,-41,85,100,86,21,-15,-53,-48,25,24],#[58,-50,-43,-9,0,16,-29,-6,-20,100,-55,-43],#[32,-98,64,-62,4,-52,76,100,-79,-34,-13,-5]],ps:=[(.thin 215,19,0),(.pivot 339 10,16,27),(.pivot 3968 6,20,21),(.pivot 3976 2,20,24),(.pivot 63 6,21,20),(.pivot 63 9,21,23),(.pivot 47 9,21,23),(.pivot 3536 9,23,21),(.pivot 3520 9,23,21),(.pivot 371 2,24,20),(.pivot 371 10,24,27),(.pivot 2732 10,27,16),(.pivot 2732 0,27,25),(.pivot 684 0,27,25),(.defect #[4,4,2,2,4,2,1,3,3,0,3,3],0,0)],ts:=[2096647683,19994254854,7768384518,4723339782,444363273,12991867410,6064187925,4220795925,4183061013,27973400088,6159355416,4864111134,7926472737,4966347300,44060199,4739847207,8129375271,9541022247,1649177133,416047152,5452362294,6777501702,12122093613,1965324345,3958144512,13457456652,1431338526,3115090944,2618852364,9084896277,6488097822,2539422774,3586163769,5352490044,5593924671,4326197766,11385997839,14456228376,21493221918,7738527765,12844045824,11256239631,16712504853,9065240094,11280619053,2317653555,4599879225,1430559765,4671446055,7077927996,14566333509,21231344715,3490226709,30198243864,19822060062,9368805945,4378108494,3354175509,8425089054,7864320000002,1015011606533,6032709648392,544188137483,3043044360206,201840918545,786297520148,4155230650391,3979138301978,2107061305373,39381368864,5419798364195,22547791910,5010558025769,12582913,1952710660,2509504519,3939237898,28250210348]})) (.leaf {ix:=[4,11,18,21,24,25,27,28,30,31,32,34,36,37,40,41,42,43,44,46,48,49,50,51,52],sq:=[#[100,70,-29,72,-56,-86,-47,29,-9,35,-70,-68],#[64,22,25,22,100,-76,6,75,-74,-75,-9,12],#[100,65,96,60,-40,89,-96,-69,-53,-8,-43,7],#[47,38,-1,45,100,-7,-98,-7,-7,-37,99,-26],#[3,52,-17,86,-15,-100,22,-33,34,-3,-33,-3],#[32,-12,100,16,35,-18,15,18,-79,-14,-69,-78],#[64,55,-1,100,59,-86,-56,-31,16,-16,39,-45],#[15,-91,100,4,73,17,-17,52,-32,-18,-33,-68],#[97,87,41,-37,-54,65,-12,-44,-100,-8,-27,-45]],ps:=[(.pivot 347 10,16,17),(.pivot 2724 10,17,16),(.pivot 3968 6,20,21),(.pivot 3720 2,20,24),(.pivot 63 6,21,20),(.pivot 63 9,21,23),(.pivot 47 9,21,23),(.pivot 3536 9,23,21),(.pivot 3520 9,23,21),(.pivot 371 2,24,20),(.tangent 83 132 34,19,0),(.tangent 3712 320 35,21,0),(.tangent 149 66 32,19,0),(.tangent 209 6 35,19,0),(.tangent 47 768 38,23,0),(.tangent 556 129 34,25,0),(.paired 3840 208 #[50,50,50,50,50,50,50,50,49,48,100,83],0,0),(.tangent 3264 768 36,21,0)],ts:=[4489746435,900475395,9062077452,2143037967,3460314639,2008570383,6719296530,1594120725,7077911070,88103457,1433688612,13705173546,28592332815,5488533552,172254723,3008914977,778595328,2954652675,386167305,47156851227,6519550506,10257461808,2591322678,803764269,10653040137,2337308190,1482456618,1329888819,9412051974,8555627532,8819868687,10727752728,14985495579,271352871,19213354026,19667911725,8165557296,2868151350,4143744066,10716744213,497060385,14438140458,30162848313,4279798335,11161864770,646483971,12363534351,1141936170,16693628985,556044348,22270218303,2621338288130,1534102339589,6210131853320,7864320000011,1800331591694,976339599377,5895779254292,957769580567,2392261656602,526305460253,512753665,3861381124,8911060999,145817075744,909901834,877658125,4932501520,78189428771,57223151654,570355875881,502500950060,729440845871,1941700658,2713976851,1803288598,1877213209,251500167221]})))
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B4Child30_Chunk_7

namespace B4Child30_Chunk_8
open B4Child30_TwelveFastB30 B4Child30_TwelveContextB30 B4Child30_TwelveRawB30 B4Child30_ErdosPhysicalShrink25 B4Child30_TwelvePhysicalB30
def path : List Nat := [347, 2724, 2403, 3880, 3976, 63, 434, 3536, 3724]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 913 (.split 399 (.split 1235 (.leaf {ix:=[0,3,10,21,24,25,26,27,28,30,31,32,33,34,35,39,40,41,42,43,44,45,47,48,49,50,51,52,53],sq:=[],ps:=[(.pivot 347 10,16,17),(.pivot 2724 10,17,16),(.pivot 355 4,18,24),(.pivot 2856 2,19,27),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 47 9,21,23),(.pivot 211 2,27,19)],ts:=[972056064,6548634627,296492556,3525586956,642533388,3529531404,4364723724,15890652687,20568367119,30451459599,1527277074,2837460507,1309433883,8487986715,12225898023,720396333,5708736048,4170475059,18338050611,9779311161,3936909315,869038092,6915913746,4881414165,1924429878,8116009020,10425761283,1412465676,4193289282,2044758540,12942346800,6090951219,11887741500,8274874380,5032415250,2820182040,18119430174,12525539370,7987826736,11207479347,1273270326,10969976892,7044108351,4982871555,7585961499,912299553,1494259242,2938934853,11688777288,965778492,8237128779,5689877001,9487557138,7863575070,6809756214,43295292,9779323455,4843677702,12038744079,11730462738,54306846,7509682209,28775589936,38222997555,15608358969,7003220028,9375098949,48881510484,4146486312962,950247358469,132962058248,7864320000011,6923407589390,2009742704657,310795567124,2441454551063]}) (.split 953 (.split 1107 (.leaf {ix:=[0,3,8,11,18,21,24,25,26,30,31,32,34,36,37,38,39,40,41,42,43,44,45,47,48,49,50,52,53,54,55],sq:=[#[31,-17,26,-10,53,56,-7,95,-100,-60,-16,67],#[10,51,100,-48,32,26,9,-64,-69,-70,3,-74],#[38,3,25,-15,42,-16,9,99,-100,-7,-58,12],#[35,52,-53,100,72,-36,31,-16,22,-47,-16,-1],#[21,-50,15,19,31,100,1,-11,30,-4,-66,-18],#[2,-5,35,100,-30,-1,-75,5,-28,57,7,0],#[55,-47,11,-73,-6,6,-13,75,-100,30,25,11],#[8,20,42,20,100,9,24,-4,-57,-64,-24,-50]],ps:=[(.pivot 347 10,16,17),(.pivot 347 5,16,24),(.pivot 2724 10,17,16),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 63 9,21,23),(.pivot 47 9,21,23),(.pivot 3536 9,23,21),(.pivot 3520 9,23,21),(.pivot 3716 5,24,16),(.pivot 3724 4,24,18),(.pivot 2860 7,27,29),(.tangent 47 768 38,23,0),(.tangent 83 132 36,19,0)],ts:=[33791425539,279203331,2181571593,6056325129,8170252818,8008247829,3798494229,13661128728,427051041,1209550884,4653345828,672427053,3888932400,10967608371,1960605750,2105310723,4992302646,831290937,4328554047,3259794459,3910173726,3045098547,203721237,5750427678,2519765055,11478013452,10554742287,13352080920,8771900958,7713363492,729847359,2286197760,22047661059,5145664521,5375302692,4178353230,18213806616,15790023198,19816556553,1653123123,8452614207,8359028802,9142316550,1112059416,4524387870,380677674,211594800,2288561715,3515395638,674016834,9771462222,8018505300,11556664323,1995224088,4898731089,10474533975,2696377270274,3517517660165,2755012853768,7864320000011,1365581758478,898806841361,2696784642068,3861345730583,1841292902426,1286391988253,279781834784,2721147519011,1950351361,971243524,540521005094,4436262919,8369209354,2526019597,13964673040,878667890729,6572998675,11324620822]}) (.leaf {ix:=[0,3,7,8,11,18,21,22,25,26,28,31,34,36,37,38,39,40,41,43,44,45,47,48,49,50,52,53,54,55],sq:=[#[3,11,-49,42,-32,-59,-2,-57,100,40,9,-27],#[43,40,-40,-100,-77,-49,-5,74,-13,65,-56,10],#[37,39,43,19,49,-25,-81,-32,-58,59,-26,-100],#[68,69,-46,-48,57,-6,90,-30,13,-100,-33,-68]],ps:=[(.pivot 339 10,16,29),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 63 9,21,23),(.pivot 3536 9,23,21),(.pivot 3520 9,23,21),(.pivot 2988 10,29,16),(.defect #[4,4,2,2,1,2,1,3,3,0,3,3],0,0),(.defect #[4,4,2,2,1,2,1,3,3,0,3,0],0,0)],ts:=[88108032,7262707203,1018438659,18444203523,530856963,8554037763,44854275,3243264009,177758220,19631726610,7571779608,11229476376,22652404248,5023755288,33395853339,16685750811,6808160292,9736055844,5117339178,5961177645,33844269,347629104,18900531,5053641252,22852171824,176977974,5692225596,36768873996,2805235248,6022528566,15348040728,714115590,16127397906,4784689179,25559863329,62951460,33853491,1182830652,20737463811,2620429851,23093614116,16771488795,12221979681,509647932,3715146252,4080838659,1352706054,21900601353,12116600859,4876707873,169125936,4723353660,11309721675,8145120777,3798511116,7900540437,9174560280,31988166177,3089935908,8402284071,2222501421,4628196927,7864320000002,6789519114245,6750015062024,2070979018763,5535793152014,2780556951569,4383504334868,9344385025,4637589508,10877140999,15261499402,71746977815,9877585946]})) (.split 814 (.leaf {ix:=[3,7,11,16,18,21,24,25,26,28,31,33,34,35,36,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55],sq:=[],ps:=[(.thin 215,19,0),(.pivot 347 10,16,17),(.pivot 347 5,16,24),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 3520 9,23,21),(.pivot 3280 0,23,29),(.pivot 3716 5,24,16),(.pivot 814 0,29,23)],ts:=[16539648,450637830,128208390,105408021,165964821,247750680,148651035,156526116,475028013,11034669,471100461,21262872,110916153,342128646,207648789,132937782,106200588,381451791,257981979,71597607,235175469,430210611,498630207,103842852,361792554,18908223,216304143,18123288,308316702,56658486,1608255,582782997,69242916,438081078,119577621,517512216,534813762,115647036,244621887,316187214,141599313,14985231,138455094,147107352,163622430,214740534,99922950,241480725,35435589,157334034,204519957,141605424,139246146,264288843,100710990,140032605,368099331,18137097,97566738,321699864,3194910,67682337,117227559,180928560,559988802,128237640,628408404,523812960,786432000002,6840385541,52650835976,153628704779,61717610510,64805928977,248910446612,87008477207,70282641434]}) (.leaf {ix:=[3,8,11,21,22,25,26,30,31,34,38,39,40,41,42,43,44,45,47,48,49,50,51,52,54,55],sq:=[#[54,-42,24,16,50,79,2,100,-79,-86,-21,47],#[100,53,-68,99,51,-60,23,-1,65,-94,34,-67],#[5,-36,5,-15,14,100,44,-75,38,1,-78,-58],#[39,-22,60,-43,1,-7,22,83,-100,-19,-47,27],#[9,59,10,65,71,5,39,-20,-21,-100,-4,-11],#[56,42,-42,-67,-61,-67,34,21,3,-59,100,-22],#[65,25,69,-19,30,2,27,50,-87,-100,-1,-7],#[30,10,-29,100,45,0,50,-26,43,-39,-53,-17],#[12,42,-84,-100,-17,38,66,-36,45,-66,24,-7],#[28,25,53,-23,-20,100,-42,-68,-1,19,-80,-22]],ps:=[(.thin 215,19,0),(.pivot 347 10,16,17),(.pivot 347 5,16,24),(.pivot 2724 10,17,16),(.pivot 355 4,18,24),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 63 9,21,23),(.pivot 47 9,21,23),(.pivot 3536 9,23,21),(.pivot 3520 9,23,21),(.pivot 3724 4,24,18),(.pivot 1676 4,24,18),(.pivot 2860 1,27,29),(.pivot 812 1,27,29),(.pivot 3281 1,29,27),(.pivot 1233 1,29,27),(.tangent 83 132 35,19,0)],ts:=[1929916416,1076639232,931941891,1021584390,399525897,628379145,290989071,19679250,218648088,595349022,515917857,660622884,71586834,40917528,287858694,160456716,447504399,299655201,747135024,324036117,70018608,923298831,88109574,166752783,122712594,918581784,88896039,498628614,2964879378,1071151131,607942686,1635022896,191135232,84966942,224165433,298091556,151816713,2558298642,937462296,458525214,490768947,140021760,405049392,6328371,548966457,136876098,34641414,178558491,25990692,386963001,335903195138,231207075845,227749134344,278985965579,30213931022,776899657745,283084849172,16196567063,63405293594,236948815901,147204341792,25574768675,184901959718,121722372137,786432000044,58251018287,52639039538,240648193,130547716,52611514421,79429639,215482378,1766326285,7077904,1502085139,379846678,87293977,371195932]})))) (.split 685 (.leaf {ix:=[3,4,11,13,21,22,24,25,26,30,32,33,34,35,38,39,40,41,42,43,44,45,46,48,49,50,51,52,53],sq:=[#[53,18,-33,45,50,19,7,70,-100,-38,-10,46],#[30,45,-48,-100,33,91,43,-50,-10,-31,-27,-44],#[13,-55,-55,-50,5,-60,100,17,51,-49,51,77],#[44,20,54,1,99,-80,10,84,-100,-13,-82,22],#[2,-1,-14,-85,-100,-62,-23,77,29,57,-34,16],#[42,7,73,48,100,15,9,30,-85,-96,-13,35],#[40,-40,-18,-41,13,-29,-21,100,-70,67,-4,-41]],ps:=[(.pivot 347 10,16,17),(.pivot 347 5,16,24),(.pivot 2403 4,18,24),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 3520 9,23,21),(.pivot 3408 1,23,27),(.pivot 685 1,27,23),(.tangent 3840 192 34,21,0),(.tangent 83 132 33,19,0),(.tangent 209 6 32,19,0),(.tangent 82 3328 30,27,0),(.tangent 47 768 37,23,0)],ts:=[133710336,1747461126,340549638,221799978,148660272,327183396,175402032,38562870,136868358,999585813,729839667,1113618486,23623740,361791036,155747367,415269939,403473465,218661954,920160771,245402124,52726296,178555419,176196141,715688499,162040374,677153340,1709740032,955551747,543461382,326406153,350785551,224170002,481333269,3325071384,408195099,782536749,758158881,30709317,1031050824,53517342,1862310960,30710844,1211933184,136880643,794337819,515154483,797483580,1845011010,590651973,261923400,276079179,1793107968,471902232,124299294,385394724,322480170,252487740,518301780,85067563010,332385484805,152324800520,786432000011,409278873614,85881520145,154538606612,571511144471,7864321,281542660,649592839,3781951514,23120314397,15918170144,133693450,1074266125,2349858851,843055120,1554776083,38375522342]}) (.split 814 (.leaf {ix:=[3,4,11,12,15,21,23,24,25,26,27,28,29,31,32,33,35,36,37,38,39,40,41,42,43,44,45,46,47,49,50,51,52,53,54],sq:=[],ps:=[(.thin 215,19,0),(.thin 3281,28,0),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 3520 9,23,21),(.pivot 3280 0,23,28),(.pivot 3716 5,24,16)],ts:=[110897670,21267468,820242,4730901,91259925,228864024,121127448,180911640,31491096,21267486,22837281,26772516,18121776,20481078,18123264,33065496,18911238,21272067,18912777,18912786,4757013,37000731,67671591,824874,61380147,80254518,85759545,18914370,83403291,25993761,68461125,1615938,129805830,177778200,35434038,831036,23637570,121941573,47232006,16561203,207664185,7124028,17347659,57455697,189576279,140818947,37796358,11844111,20494875,25213500,29145669,35437149,63750144,26001411,136101894,66895896,22069278,12632115,149471313,143966295,19711557,39372387,53529609,26004492,2411541,111725592,22858791,838701,198233148,8703045,51170385,25190989826,78643200005,60628402184,33262141451,10424942606,25791823889,92798996]}) (.leaf {ix:=[4,11,21,25,26,30,32,33,34,38,40,41,42,44,45,46,48,49,50,51,52,53],sq:=[#[62,86,34,15,88,49,-18,-22,-60,-100,3,-11],#[61,-24,36,-43,86,-43,89,59,-100,-75,-19,49],#[30,58,12,32,44,22,4,-44,-19,-32,-20,-100],#[65,28,100,-8,-61,97,-91,-5,-75,12,-60,61],#[73,-24,-13,-100,78,-37,65,43,-67,-42,35,-52],#[86,78,62,100,42,20,-46,-29,-78,-47,-27,-36],#[33,5,19,-12,100,-49,69,25,-52,-55,-28,-72],#[57,65,21,-90,-2,100,-34,-19,-73,-34,11,15],#[29,36,52,100,-5,16,-33,-36,-14,-9,-46,-16],#[39,53,-80,-8,-18,20,65,-59,100,-64,-50,2],#[89,49,-6,-84,-5,73,-58,55,-100,-35,38,-83],#[4,18,-33,24,-100,43,-61,-16,41,38,4,6],#[60,89,-45,43,50,50,39,-100,67,-77,-59,-51],#[10,11,65,100,14,-1,-43,-7,-54,18,-24,-19]],ps:=[(.pivot 347 5,16,24),(.pivot 2403 4,18,24),(.pivot 355 4,18,24),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 63 9,21,23),(.pivot 47 9,21,23),(.pivot 3520 9,23,21),(.pivot 3724 4,24,18),(.pivot 1676 4,24,18),(.tangent 83 132 33,19,0),(.tangent 209 6 34,19,0),(.tangent 556 129 34,27,0),(.tangent 3712 320 35,21,0),(.tangent 298 516 33,28,0),(.tangent 1664 28 34,18,0),(.tangent 46 768 32,28,0),(.tangent 556 129 33,27,0)],ts:=[4824777222,4803543564,14385431067,19219628574,5681203230,7664584737,5435837955,9877605897,10148138529,4705244199,5972974095,16657439250,1543002654,127426560,1953521667,13648551969,3157549092,5782659111,11000636934,11036026380,2212259343,2587387428,26428859943,9583488045,8601235971,5114982921,5695369752,19461075486,7577301537,20562080310,10386438153,2567731218,4390680609,40821356589,2588964912,16109303859,1093171257,8862334467,2244509205,3802431000,23749492254,261127713,3128458791,3931405869,2605481520,809270835,7864320000002,3879022362629,149431517192,6354298208267,1293546946574,573410377745,7609807798292,1590301556759,6656128450586,2235686977565,1172792672288,409275727907,155260551206,2195718145,450192212009,514955673644,54852845615,3709599748,12708741127,2740715530,328466694194,4703649805,3818913808,11945115667,2440298518,10706485273,3671851036,2061238303,7506493474,3459514405,7422345256,90839187509]})))) (.leaf {ix:=[3,11,12,21,24,25,26,28,31,32,33,34,35,38,39,40,41,42,44,45,46,47,48,49,51],sq:=[#[44,18,-27,-74,-45,32,-35,-15,-2,-14,100,-26],#[10,53,26,58,12,-8,-100,-71,41,17,1,-4],#[55,-18,79,-29,-24,58,-82,63,-56,-9,-45,100],#[36,18,-8,-37,-19,100,35,-63,34,-21,-100,-43]],ps:=[(.thin 215,19,0),(.pivot 347 5,16,24),(.pivot 2724 10,17,16),(.pivot 2403 4,18,24),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 63 9,21,23),(.pivot 3724 4,24,18),(.pivot 1676 4,24,18),(.tangent 209 6 34,19,0),(.tangent 808 7 38,23,0),(.tangent 83 132 33,19,0),(.tangent 23 192 31,19,0),(.tangent 149 66 32,19,0),(.tangent 193 22 27,19,0)],ts:=[769932288,320873475,1366835715,1755340809,1359756300,302012940,36189711,530856975,418400271,2803654671,297295890,423125013,57424923,875323419,235164702,196632615,1942511661,1056204333,1792304691,1284271107,83389455,2068343841,2227989552,1554017334,2278322691,797471259,2034528822,502560768,2676258825,769161234,433354776,2201253921,5354846244,945322032,1449424953,490767360,2129691651,1159234578,1462010916,2897249328,895779891,1250460726,378307641,1152156735,665356833,225741378,410552901,1200132102,1760858124,1534365714,1159237653,207654942,1270124580,1099468839,793546803,861966390,4163407929,2391576642,608753418242,569961086981,200146944008,199607451659,505514557454,95630917649,78659715092,786432000023,266060955674,129557594141,29527375904,80707584035,145489921,339738628,250085383,183238666,4049338406,76434898985,2655780908]}))
set_option maxHeartbeats 135000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B4Child30_Chunk_8

namespace B4Child30_Chunk_9
open B4Child30_TwelveFastB30 B4Child30_TwelveContextB30 B4Child30_TwelveRawB30 B4Child30_ErdosPhysicalShrink25 B4Child30_TwelvePhysicalB30
def path : List Nat := [347, 2724, 2403, 3880, 3976, 63, 3661, 1245]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 95 (.split 371 (.leaf {ix:=[0,3,8,11,13,14,15,16,20,21,23,24,25,26,28,29,30,31,32,34,36,37,38,40,41,43,44,45,46,47,48,49,51],sq:=[#[0,1,4,0,-59,-46,100,3,6,79,-46,-38],#[0,29,38,0,72,-99,-20,7,16,-10,-100,62],#[0,95,-32,0,-57,12,38,60,-100,-68,-21,48],#[0,50,-100,0,2,-98,-16,24,49,3,77,-17]],ps:=[(.thin 1692,18,0),(.pivot 2724 10,17,16),(.pivot 2403 9,18,23),(.pivot 3880 1,19,23),(.pivot 2856 1,19,23),(.pivot 3968 6,20,21),(.pivot 3976 2,20,25),(.pivot 63 6,21,20),(.pivot 1180 9,23,18),(.pivot 95 5,24,20),(.pivot 371 2,25,20)],ts:=[95972352,4747776,81816579,22049283,49575939,275284995,21270537,156535311,10258962,43289109,9472536,20482587,188779038,67668513,92835873,59787300,11822628,6328356,33851946,22843443,2396214,220239363,189568548,73964553,32283702,36215874,72391755,8692260,1614411,110929920,81831939,124299315,32286777,194291778,38579781,15773256,5549643,10268244,147108867,46445613,3978288,178566222,294171732,113293830,127449615,56670741,11844126,102283809,210024999,91273785,3193416,136100427,29145690,42516492,26787855,79478808,42516510,123519009,205307940,148684848,170704956,192725055,68468820,14288683010,30752636933,6900940808,14697627659,14344519694,78643200017,12733906964,30103044119,56686805018,27544780829,17219715104,33816577,19660804,36175879,72351754]}) (.split 1644 (.split 1689 (.leaf {ix:=[3,13,24,25,26,28,29,32,34,35,38,40,41,42,43,44,46,47,48,49,51,52,53],sq:=[#[59,40,93,23,42,100,-49,-44,-43,-71,-67,-55],#[40,9,92,59,-12,51,-100,-33,3,17,-68,3],#[26,-56,-57,75,-10,-39,-17,-3,22,100,24,54],#[56,35,-59,100,-36,6,38,-44,44,11,-31,28],#[2,-46,-24,8,23,100,10,-25,34,-62,15,26],#[77,37,87,30,4,37,18,16,-58,-66,-100,-28],#[98,82,-88,18,-54,-34,78,-83,100,7,-51,35],#[11,65,63,7,34,36,47,-15,-76,-100,-61,-30],#[1,-5,-66,-22,7,-40,100,26,47,-65,20,2],#[37,-99,29,24,44,100,-25,-23,85,-81,-26,55],#[22,46,23,-31,29,11,70,10,-37,-100,-33,-44],#[12,38,-100,11,-27,6,80,-61,62,-1,2,33],#[61,29,8,-100,-49,49,-37,-24,-3,33,-39,8],#[35,-17,22,15,67,100,-15,-47,-44,-56,25,-7],#[38,-63,-55,47,-17,12,76,49,-38,-10,-5,100],#[22,28,35,-52,-55,45,-15,37,-100,41,-72,-6],#[61,59,-84,-91,-65,71,25,-100,94,-7,-36,54]],ps:=[(.pivot 347 5,16,25),(.pivot 2403 9,18,23),(.pivot 355 4,18,25),(.pivot 2403 2,18,27),(.pivot 3880 1,19,23),(.pivot 2856 1,19,23),(.pivot 3880 7,19,24),(.pivot 3968 6,20,21),(.pivot 1180 9,23,18),(.pivot 1237 1,23,19),(.pivot 213 1,23,19),(.pivot 87 7,24,19),(.pivot 95 5,24,20),(.pivot 3724 4,25,18),(.pivot 1676 4,25,18),(.tangent 3840 192 30,21,0),(.tangent 1664 2368 30,21,0),(.defect #[3,0,2,2,3,2,3,1,2,4,1,4],0,0)],ts:=[217869980160,67300500480,202701292032,495276016134,558884209179,86655387681,296955956769,68713731081,50175955989,26764661790,74991817770,42623064588,33445403151,179244390939,8474614305,9201277482,27661195821,222569717760,5549088792,39602380827,216225570858,12639562770,2985323553,25311341610,110960079363,235842335244,20982821394,61428232731,148725330465,152843088426,51666252333,14622159411,135775156248,236005128219,32486751747,205032291858,84701117979,5558533674,72436710957,303903309360,97626129450,238140294201,124494578751,43479810441218,30977426718725,31801613746184,7360482115595,21527250862094,52230429081617,23015243907092,74389336621079,44087750688794,20236019957789,57918429855776,78643200000035,51780386291750,5818888224809,69134346879020,4835770369,188767272964,14423949319,91937046538,80930930701,45049970704,3847225363,20375666710,32953073689,3545494192175,607541526578,18038390812,319485640735,58659962914,68274094117,15310258216,13542359083,7902855214,54836330545,62568529973]}) (.leaf {ix:=[2,3,11,13,19,21,24,25,26,27,28,29,32,34,35,38,40,42,43,44,45,46,47,49,51,52,53],sq:=[#[97,-19,89,53,23,42,-54,27,-38,-31,-100,-30],#[31,75,-48,28,-20,38,15,-100,88,-19,-47,-53],#[4,24,9,20,-19,-96,75,-1,-3,49,-100,37],#[44,-66,-100,43,22,49,36,-9,-28,39,-1,47],#[42,18,-79,-100,-27,-18,69,93,-29,-61,0,-61],#[92,6,64,24,38,69,-7,-8,-54,-44,-100,-44],#[9,74,-63,100,51,-25,61,-76,78,-76,25,-77],#[11,32,-25,12,-51,-85,100,30,-40,52,-98,51],#[43,-45,25,-54,70,-67,34,97,-100,-38,64,-38],#[68,25,-7,100,59,19,41,-28,-5,-63,-48,-63]],ps:=[(.pivot 347 5,16,25),(.pivot 355 4,18,25),(.pivot 3880 1,19,23),(.pivot 2856 1,19,23),(.pivot 3880 7,19,24),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 1245 9,23,18),(.pivot 1237 1,23,19),(.pivot 213 1,23,19),(.pivot 95 7,24,19),(.pivot 87 7,24,19),(.pivot 95 5,24,20),(.pivot 3724 4,25,18),(.pivot 1676 4,25,18),(.pivot 2342 9,27,23),(.defect #[3,0,2,2,3,2,3,1,2,4,1,4],0,0)],ts:=[9992415747,9821766147,10191396867,13676077074,1705787925,2949927957,6167224344,5068578843,3317194788,3464252967,6577740330,4718616621,6281258520,5942306343,738485808,7100722194,5148011541,2050257408,1329099297,12824375847,4377309738,4538529846,23227301391,5517639192,11425316391,31989726762,4746149421,2014084662,14464877574,9694381089,1082950719,1163954697,39530826273,2446625334,832081974,247764492,4224751134,10996717089,10804827687,6653253162,2093520438,13128734271,27208227840,20694998019,4706049048,2455280670,12678896673,1561893927,3489438762,3981745206,14339054658,958985404418,1771549753349,1187076636680,5043898810379,77682180110,7864320000017,1870773878804,160698728471,3391269371930,1622711992349,61252829216,6521477922851,3557237194790,4487858356265,14592245804,543464620079,5814091777,200540164,418381831,6633553930,4911267853,548143120,5914755091,1023148054,24969216025,3172466716,97363427378]})) (.split 551 (.split 814 (.leaf {ix:=[0,2,3,7,8,12,13,23,24,25,26,28,31,33,34,35,38,39,40,42,43,44,45,46,47,48,49,50,52,54],sq:=[],ps:=[(.pivot 3968 6,20,21),(.pivot 1237 1,23,19),(.pivot 1233 11,23,28),(.pivot 95 7,24,19),(.pivot 87 7,24,19)],ts:=[136080402,44854299,257187870,4746270,104612385,18898977,51926058,158095914,44854314,809517,132145197,11037750,14971434,33847299,51935259,136083504,68450364,83394057,818712,111705630,195067428,25198125,62160438,98336319,82609182,91259946,399541293,3179574,131367996,54299181,206868480,93622278,129798207,22057026,52727880,126653994,92050992,3970623,120362562,24417867,210803724,20487189,120364056,76323867,113286180,172268589,45653040,14982198,329555010,127441992,1612875,43295295,30713856,32286726,35432478,32286762,132950061,17344572,154970184,202942539,193506825,44871183,92843541,116436504,39366174,33074721,176991780,12627495,145534509,200584752,72396339,39366219,78643200002,2417491973,29052370952,22241083403,58217988110]}) (.leaf {ix:=[0,3,11,21,24,25,26,28,30,34,35,38,40,41,42,43,44,45,46,47,48,49,51,52,53],sq:=[#[9,-25,-30,-3,-47,-44,-8,-51,44,90,86,-100],#[14,-74,-76,-2,-35,-35,48,81,-10,55,31,100],#[22,82,-59,-9,58,-100,20,-14,-6,-10,-6,6],#[100,3,8,26,-20,15,20,-25,1,-2,-11,9],#[11,51,44,26,66,58,-1,-49,7,-100,-73,11],#[58,-100,21,39,-15,69,-31,-19,54,1,33,68],#[15,3,92,6,-77,64,-40,-25,-45,49,-26,-100],#[1,-100,35,1,-20,26,-80,22,2,85,43,-19],#[10,-35,-49,12,-50,35,92,-100,55,23,70,-38],#[30,56,86,18,-12,96,-48,-82,-18,-17,-66,-100]],ps:=[(.pivot 347 10,16,17),(.pivot 347 5,16,25),(.pivot 2724 10,17,16),(.pivot 2403 9,18,23),(.pivot 355 4,18,25),(.pivot 2856 1,19,23),(.pivot 3880 7,19,24),(.pivot 3968 6,20,21),(.pivot 1180 9,23,18),(.pivot 213 1,23,19),(.pivot 87 7,24,19),(.pivot 95 5,24,20),(.pivot 3716 5,25,16),(.pivot 1676 4,25,18),(.tangent 38 776 33,28,0),(.tangent 46 768 34,28,0),(.tangent 808 6 34,28,0),(.tangent 23 192 34,19,0),(.tangent 556 258 34,28,0),(.tangent 290 524 34,28,0),(.tangent 298 516 34,28,0)],ts:=[1523326467,7301248515,2246066691,3738716163,3145746438,419186697,1432111116,43273743,2606254110,2375044641,274484772,235951140,1063279107,457726509,3458752515,294150162,448290837,69230622,427843626,263479344,201352749,1073507355,1049127966,224948760,1190688774,720402459,265846272,4625038866,2066775579,813202977,2258664996,1675132461,1560313401,268993581,78678546,2851637787,563907108,84970032,555256377,1612220988,326404671,3844116483,174624783,234393624,1005883431,948473919,2625146949,437703671810,359123386373,122171424776,118224322571,105284370446,132935319569,444265660436,786432000023,211440107546,166928056349,448241074208,289371586595,56582209574,427726995497,638582828,31701860399,26154369074,1572865,127401988,438042631,421527562,3226730549,1364459533,237502480,462422035,74041786424,1163132950,673972249,63701020,4991483963,54551642174]})) (.split 1744 (.leaf {ix:=[0,3,4,11,25,26,29,30,32,33,34,35,37,38,39,40,41,42,43,44,45,46,47,48,49,51,52,53,54],sq:=[],ps:=[(.thin 2351,28,0),(.pivot 2724 10,17,16),(.pivot 2403 9,18,23),(.pivot 2403 4,18,25),(.pivot 3880 1,19,23),(.pivot 3880 7,19,24),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 63 9,21,27),(.pivot 47 9,21,27),(.pivot 213 1,23,19),(.pivot 95 7,24,19),(.pivot 87 7,24,19),(.pivot 3716 5,25,16),(.pivot 3724 4,25,18),(.pivot 1676 4,25,18)],ts:=[65283075,70006275,2330214915,463219221,209203224,607936557,2482791981,236743713,1800170550,1765569063,236745270,3444601401,1594128417,446724156,226524720,911508483,1012958220,607945782,270566457,1714457097,50367003,308316729,1519422015,2133626892,780177453,809275446,4034433081,2333380674,206082117,718835784,1559533104,36215808,988584981,1079024685,3393494088,154967118,2124194304,2263392771,1071948303,937468446,3914900001,642556452,522232368,855679542,52732473,1128571458,1598071365,1034199633,1700308995,417638406,1976346645,704686104,2213062695,307537962,2509547583,1551673413,5722122312,221030475,1353492558,495901999106,430187741189,358028673032,524880445451,143804596238,232447279121,786432000020,514031616023,264278900762,467735937053,378351648800,265036234787,209328537638,16005464105,99717218348,433237524527]}) (.leaf {ix:=[2,3,11,21,25,26,29,31,33,34,35,38,40,41,43,44,45,47,48,49,52,53,54],sq:=[#[73,100,-85,3,-8,-20,71,-79,73,-88,35,-3],#[5,-81,14,4,36,100,16,3,2,-52,15,44],#[100,39,44,28,32,-2,-17,-13,-51,-36,-6,-9],#[2,81,-36,-2,55,-100,-8,-77,2,27,18,-39],#[25,68,34,3,26,55,35,-42,9,-100,-65,-18],#[22,-100,-9,10,-61,68,-4,26,5,27,48,61],#[22,2,100,15,-6,51,-71,11,-47,1,-41,-29],#[100,47,-18,34,-19,49,29,-60,26,-54,-35,34],#[58,9,5,-100,-7,-25,15,40,-42,-3,-9,28],#[32,76,-38,-3,25,21,71,-50,43,-100,-40,-72]],ps:=[(.pivot 347 10,16,17),(.pivot 347 5,16,25),(.pivot 2724 10,17,16),(.pivot 2403 9,18,23),(.pivot 2403 4,18,25),(.pivot 3880 1,19,23),(.pivot 2856 1,19,23),(.pivot 3880 7,19,24),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 63 9,21,27),(.pivot 95 7,24,19),(.pivot 87 7,24,19),(.pivot 3716 5,25,16),(.pivot 3724 4,25,18),(.pivot 1676 4,25,18),(.pivot 303 9,28,27),(.paired 47 2816 #[15,50,61,100,50,100,50,50,50,50,50,50],0,0),(.defect #[4,1,3,3,4,3,4,2,3,0,2,2],0,0)],ts:=[91078268931,179556590595,281541883395,344152883715,193802803206,81566386182,29908027416,153108102171,135506185755,107142727710,198491524641,9498545700,105069696003,158856926238,1272468519,12328129578,141825169923,9182403078,28225067547,201245614110,2884658733,137698765842,66705189912,19645885473,73863293994,97247064576,254818152975,231314846241,96831042084,67444437546,84607529523,15119185932,12229834773,19987200027,223179208740,124566140973,1118337072,26220461577,22922952207,196135386645,223529172507,90553744944,9858745350,7660667916,42617570319,30748738587,45282001971,23611068383234,29145950060549,26609268817928,7678700027915,13108777058318,10065083891729,14430801494036,10125916766231,52439962877978,4140536954909,7325043916832,18087310000163,78228718092326,12360891236393,27549672407084,19853740867631,78643200000050,9297199105,13735821316,96482623495,14893449226,126470062093,76183240720,249473531923,89014665238,11186208793,69998739484,40792227893,185528746040]}))))) (.leaf {ix:=[0,2,3,6,7,9,12,13,14,16,20,22,23,24,25,26,27,29,30,31,32,33,34,35,36,37,39,40,41,42,43,44,45,46,47,48,49,50],sq:=[],ps:=[(.pivot 347 10,16,17),(.pivot 2724 10,17,16),(.pivot 2403 9,18,23),(.pivot 3880 1,19,23),(.pivot 63 6,21,20),(.pivot 31 6,21,24),(.pivot 93 1,23,24)],ts:=[12612096,219449856,106983942,172271622,16556553,179349525,66889752,25993755,202154526,84976161,70033956,173823015,172270119,81831975,42488874,191146026,183272493,161260080,175402038,184060482,70820430,379891239,175418940,131380230,74757186,283161684,69253635,261143085,65321535,102283863,65321565,7913565,55101015,135318585,150260817,128240724,26791002,62180445,5557350,107008539,139252269,58249776,50385459,85774902,34656831,254071365,26792523,49599054,4772439,103077906,11851809,36231216,62969913,73193532,181721154,11851848,189585483,244635726,128245260,102293007,161275428,136896048,392486454,171499065,34659903,267443781,57466443,78643200002,53022818309,26118193160,3663200267,34936455182,69784043537,75630379028]}))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B4Child30_Chunk_9

namespace B4Child30_Chunk_10
open B4Child30_TwelveFastB30 B4Child30_TwelveContextB30 B4Child30_TwelveRawB30 B4Child30_ErdosPhysicalShrink25 B4Child30_TwelvePhysicalB30
def path : List Nat := [347, 2724, 2403, 3880, 3976, 63, 3661, 2850, 371]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 574 (.leaf {ix:=[0,3,4,9,11,15,17,18,22,23,24,25,27,28,30,31,32,34,35,36,37,38,40,41,42,43,44,45,46,47,48,49,50,51],sq:=[#[70,21,21,100,58,-80,-49,-10,21,-6,-23,-43],#[100,22,22,84,-19,-25,-58,-2,22,-21,-38,-2],#[100,-10,-10,81,54,-97,8,13,-10,-43,59,-54],#[95,2,2,100,83,-84,-66,39,2,-27,6,-89],#[96,5,5,95,47,-20,-100,23,5,-17,16,-88],#[100,15,15,92,-16,-85,27,-13,15,-47,-15,24],#[30,-31,-31,-56,98,-100,3,71,-31,-9,74,-80]],ps:=[(.thin 1692,18,0),(.pivot 347 10,16,17),(.pivot 63 6,21,20),(.tangent 3712 320 34,21,0),(.tangent 149 66 35,19,0),(.tangent 1664 28 32,18,0),(.tangent 47 2816 38,10,0),(.tangent 3264 768 35,21,0),(.paired 3840 208 #[50,50,50,50,50,50,50,50,47,50,100,57],0,0)],ts:=[12744165888,17675074572,5895112716,46008660492,54395174412,44033149458,50846009877,20779928091,220093252638,4142157345,55994780193,6680773668,1571312679,21116516400,43025728566,85223311929,16539486786,103874336289,18658137642,35779548738,27309676101,15545441292,1832426544,2791087173,15035049984,103190145030,39018080280,92561516577,90216376365,188344215609,171197638716,14700816450,65809459281,15830134284,10030199811,63611384841,30613484574,127145653281,1611445290,14674867260,12113458245,90505786452,10850449986,18036080655,103621115928,47111258142,341861253153,106860429369,136497905724,183351951426,23719624776,51620659281,16878452820,24566612058,12161435145,276725810721,65717454387,43300996665,39110100540,12814173762,112821585477,253455287892,78643200000002,18879872237573,27944167145480,1794996437003,2990669561870,2665786638353,2010453639188,8688884514839,2094268417,38870974468,1006632967,10190585866,7336624141,99887087642,21332754448,1893728275]}) (.leaf {ix:=[0,3,4,11,12,13,17,18,19,20,21,22,23,24,25,28,29,30,31,32,34,35,37,38,39,40,41,42,43,44,45,46,48,49,50,51],sq:=[#[100,-15,1,100,8,19,-51,55,1,-41,-30,-23],#[5,6,13,5,-81,100,-27,-40,13,42,-30,26]],ps:=[(.pivot 3968 6,20,21),(.pivot 3720 2,20,24),(.pivot 63 6,21,20),(.pivot 63 9,21,25),(.pivot 3596 7,22,24),(.pivot 371 7,24,22),(.tangent 149 66 35,19,0),(.tangent 3712 320 34,21,0),(.tangent 3264 768 34,21,0),(.tangent 1664 28 33,18,0),(.tangent 1664 28 32,18,0)],ts:=[577271808,488403459,293369859,180910089,64519689,708613644,545823759,1493472786,780965397,548967960,2664470043,65312286,228105246,647271972,818695719,279206442,725915181,568621107,307534899,1433705529,833657925,199008807,254845518,280799232,196651011,570206217,233613354,1223731251,352366158,598520841,405058617,3244079616,1580775939,324057609,310688295,681884202,844675635,3546856008,232831566,1233960960,952418343,1506852912,92061756,136101954,1381810254,3083649117,1623630,42518109,2539441158,4401712155,1573702689,2486750247,649645098,1507642434,353946717,509660256,141611550,490000950,2144653884,855691839,1870975557,206099019,1992086100,2442711648,2661339750,614469992450,555804524549,267933450248,786432000011,39832780814,85536276497,47227600916,99379052567,29168762906,63934562333,352321537,1441529860,41566863392]}))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B4Child30_Chunk_10

namespace B4Child30_Chunk_11
open B4Child30_TwelveFastB30 B4Child30_TwelveContextB30 B4Child30_TwelveRawB30 B4Child30_ErdosPhysicalShrink25 B4Child30_TwelvePhysicalB30
def path : List Nat := [347, 2724, 2403, 3880, 3976, 63, 3661, 2850, 3724]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 1422 (.split 211 (.leaf {ix:=[0,2,3,6,7,11,24,25,26,27,29,31,33,34,35,38,40,41,42,43,44,45,46,47,48,49,50,51,52],sq:=[#[25,75,35,3,40,-32,-17,0,-43,2,-100,-44],#[22,-5,-66,-72,33,-7,100,30,-50,-41,-17,31],#[7,-84,-100,18,-67,-61,58,47,60,81,41,44],#[81,-47,25,-19,-2,19,-12,18,-81,91,-100,17],#[44,20,5,100,-15,-8,-2,-40,46,7,-37,-28],#[68,-8,-17,0,27,-11,100,14,-30,-76,-3,-5],#[79,61,83,100,67,24,-55,-71,-1,-43,-87,-58],#[51,-21,35,-52,-40,51,-20,24,-100,61,-55,10],#[40,17,-49,-26,68,-60,100,49,-62,-36,-34,-63]],ps:=[(.thin 1692,18,0),(.pivot 347 10,16,17),(.pivot 347 5,16,24),(.pivot 2724 10,17,16),(.pivot 355 4,18,24),(.pivot 3880 2,19,26),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 3724 4,24,18),(.pivot 1676 4,24,18),(.pivot 211 2,26,19),(.tangent 83 132 34,19,0),(.tangent 47 2816 37,10,0),(.paired 3840 208 #[50,50,50,50,50,50,50,50,34,42,100,77],0,0),(.tangent 83 132 35,19,0),(.paired 47 2816 #[26,52,60,78,50,100,50,50,50,50,50,50],0,0)],ts:=[1705794054,16828882953,1586242575,8553259023,18872034837,1484021787,3861405735,8410916397,10395085872,3682890261,43284483,4761090078,16210753575,1429764144,11212978230,7480571964,9120284208,1813545984,13428360198,7808517135,541099059,1818264636,2260240944,81824313,28847934012,5822779422,630755370,13094916162,14012683782,3949499919,5605725735,3042743859,2558301753,16384562748,14001673791,6418110018,13561271880,3811875855,2205983244,3787497999,34268815896,5227455009,1203282468,1908711975,3467420208,4791771708,8301617727,2732106309,8078271051,2633017377,10209503283,1940957244,10858309704,153544556546,711485816837,190623252488,2201028132875,932871929870,15080620049,7864320000020,879037513751,462021722138,3796615299101,3465256894496,1038130348067,323838541862,3672637481,4097310721,11091836932,339264405548,5210112007,1525678090,2016411661,5500305424,46335000623,2478047251,404226070,2564554777]}) (.leaf {ix:=[0,2,3,4,11,13,16,17,21,22,23,25,26,27,28,29,31,32,33,34,35,36,38,40,41,42,43,44,45,46,47,48,49,51,52],sq:=[#[20,44,-30,-12,-43,-92,15,-27,-32,100,66,9],#[99,-100,-55,-16,-46,-1,-33,70,63,12,32,-37],#[6,38,-50,-69,68,22,-55,-55,46,-52,100,22],#[17,-55,75,17,72,15,-28,-15,-88,25,68,-100]],ps:=[(.thin 211,26,0),(.pivot 209 1,4,26),(.pivot 347 5,16,24),(.pivot 83 7,16,26),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 3716 5,24,16),(.pivot 3724 4,24,18),(.pivot 1676 4,24,18),(.pivot 3884 1,26,4),(.thin 1245,23,0),(.tangent 1216 29 28,23,0),(.paired 47 2816 #[21,62,59,93,50,100,50,50,50,50,50,50],0,0),(.paired 31 3264 #[73,36,38,0,97,50,50,50,50,50,50,50],0,0)],ts:=[1960610310,2122615308,504119841,351572001,1216645671,491549241,3792995385,1782090297,98337858,3049035333,1800969249,96771111,1966119978,15768630,906796110,1190699520,1016898054,327197196,633905709,4382040633,749511243,1963762257,74755635,629976633,1096330830,109358679,341357568,3096228933,372814926,3996693585,1190704218,1749072471,593018886,1638187065,1850523714,440451153,2272051287,2600779869,1549320288,415286784,203736579,626050566,558417423,542688786,1693238805,681100824,52741659,2058143268,441239091,305972790,530892348,807717897,628411422,71617581,699976752,375966783,2309803077,1069599828,1971637344,113298534,158579294210,786432000005,330755211272,683628036107,742670991374,541609426961,77313343508,320265781271,511702204442,228712513565,372742029344,32243713,280756228,241434631,445120522,800587811,3430416422,220987433]})) (.split 1222 (.split 1237 (.leaf {ix:=[0,2,3,6,11,24,25,27,29,33,34,35,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53],sq:=[#[56,22,47,11,-15,100,12,-13,-56,-30,-68,-26],#[14,-16,24,100,-18,-13,-20,-14,26,17,8,-35],#[5,32,-49,5,-42,-47,-37,-39,100,20,99,-36],#[50,100,-7,50,-2,16,82,-84,34,-81,-70,-45],#[22,-67,26,-53,-32,-65,-30,92,-41,100,-37,52],#[74,0,-26,-79,42,61,100,-7,-84,-31,-64,20],#[69,-85,41,100,97,-55,28,47,-39,-39,43,-58],#[7,-8,-42,7,-24,-100,-8,28,50,75,13,-33],#[4,3,100,4,-2,-26,-82,41,19,-10,-91,-19],#[65,100,36,65,-70,25,-72,-93,-19,32,70,-57],#[60,48,-19,60,35,-41,76,-24,66,-100,-48,-47],#[2,-35,-100,2,-18,-49,54,23,22,54,62,-8],#[16,59,-58,16,32,41,100,-71,8,-85,-9,-6],#[13,97,-6,13,-100,-11,-60,-72,70,27,36,-16]],ps:=[(.pivot 347 10,16,17),(.pivot 347 5,16,24),(.pivot 2724 10,17,16),(.pivot 355 4,18,24),(.pivot 2856 1,19,27),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 1676 4,24,18),(.pivot 1237 1,27,19),(.pivot 213 1,27,19),(.tangent 23 192 34,19,0),(.tangent 209 6 34,19,0),(.tangent 2848 14 37,27,0),(.tangent 83 132 34,19,0),(.tangent 209 6 33,19,0)],ts:=[2085639177,13540021260,276046863,1465136655,9264976911,307516434,7141612050,6792434709,1125405723,15845055012,7878497319,1900045872,3973868544,10778078214,5901413391,9505634346,9628317741,2345958930,5582913069,4507074102,7477429272,4205872158,10814260284,32014109217,283150887,17499720234,2479655481,18463885884,21008779842,13432295436,211587099,4621899294,8058607158,32387667516,1515492927,12560931843,9167477769,11287698444,13289954325,411343896,20577033246,17429732406,4389116985,14398037052,7486086213,287875602,1606722084,10437567027,2154078774,1963981012994,2157710671877,507054391304,270762246155,7864320000014,7778040545297,2937676627988,3465332391959,2247022608410,5169834885149,8152940545,4432330756,4838129671,486801418,4304928781,41680912,343670803,163064315936,154207518755,1821376534,523763737,22806556,4981260319,272678780966,233084289065,10405281826,9514254373,192675880,529354457132]}) (.split 213 (.leaf {ix:=[0,3,6,11,12,15,19,24,25,26,27,29,32,34,38,39,40,41,42,44,45,46,47,48,49,50,51,52,53],sq:=[#[58,-23,-24,11,-47,-13,9,100,-33,57,-59,-30],#[19,-26,-52,10,-56,100,70,-61,-47,21,59,-58],#[13,25,90,-28,10,100,-54,-2,-81,-20,-60,5],#[0,49,-5,100,14,15,12,4,38,-72,-51,-87],#[4,8,-16,-6,-3,76,19,-86,54,-100,97,-4],#[56,84,55,48,35,13,41,-36,-33,-70,-100,-6],#[6,-35,50,-100,28,26,-14,30,16,-38,-32,60]],ps:=[(.pivot 2403 4,18,24),(.pivot 355 4,18,24),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 3724 4,24,18),(.pivot 1676 4,24,18),(.pivot 2858 10,27,28),(.pivot 213 1,28,19),(.pivot 213 10,28,27),(.tangent 209 6 31,19,0),(.tangent 23 192 32,19,0),(.tangent 83 132 35,19,0),(.tangent 1232 5 38,27,0),(.tangent 3840 192 35,21,0)],ts:=[20853841923,2054972931,11980531206,3281805321,1005084693,11265664533,14067720216,832857624,8470685214,5254964775,31674361386,2086433280,6552580611,5652902451,206860854,3336073785,4327766037,8628762678,8646065664,10377788931,1216642596,478970904,3763110963,3063972921,5947820553,4961634834,2623572513,21260438055,14177045055,5863673895,3093073980,223383621,12081206793,9803701272,7887952938,13799562297,20042259519,30710211078,2597626380,7026024975,155755032,21894308379,12766978593,15826985514,2271257133,5276213814,11855503929,13547119164,15395235861,22429870104,438085659,19015182375,5585283126,62268155964,3492587589,3353389137,11736754260,711460651010,470563160069,4603191754760,1485905854475,590323384334,1779808862225,7864320000020,3921109843991,698641023002,1077411841,1543766020,3638034439,8642887690,578729803805,693484388384,3432775693,5933629456,1380974611,817984438307,1575202848806,66301722665]}) (.leaf {ix:=[3,11,12,15,16,17,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,38,39,40,41,42,43,44,46,47,48,49,51,52,53,54],sq:=[],ps:=[(.thin 213,28,0),(.thin 3748,16,0),(.thin 1371,17,0),(.thin 1692,18,0),(.thin 1693,18,0),(.pivot 149 6,3,28),(.pivot 209 2,4,28),(.pivot 347 10,16,17),(.pivot 347 5,16,24),(.pivot 2403 4,18,24),(.pivot 3724 5,24,16),(.pivot 3716 5,24,16),(.pivot 1676 4,24,18)],ts:=[3162624,75537414,1612809,4757004,50371596,55876623,41719314,89693202,34642965,10262043,3185691,20462622,136879143,7116333,76323885,7116354,80256069,7905828,66888234,30712374,48800313,3973698,11838033,17344551,18132495,17346084,27569712,4763193,21278271,28357674,2405427,31504926,3981393,18138657,62180358,1625121,1625124,5557290,1625133,34655286,95996985,14208066,45666819,51171846,29938194,123523623,24433197,46453302,92066361,6345276,24433218,31511109,34656840,7133229,11851836,140828184,50388507,162848295,113303085,62185011,22076982,82632264,78643200002,15114436613,457703432,574095371,2373451790,6488850449,42062315540,8630304791,17433624602,1607467037,279183392,2985295907,2443444262]}))) (.split 575 (.leaf {ix:=[0,3,9,11,13,14,15,22,24,25,27,28,29,30,31,32,34,36,37,38,40,41,42,43,44,45,46,48,50,52,53],sq:=[#[23,25,39,14,-5,-100,9,-4,5,-4,-8,-12],#[11,-16,-41,100,49,5,49,-28,55,-51,-25,6],#[57,15,15,100,-35,-62,83,87,-86,-17,-75,64],#[18,39,39,-6,-46,-100,5,-3,27,11,17,-91],#[100,-43,-43,-81,46,-21,-26,73,-64,55,49,-18]],ps:=[(.thin 1692,18,0),(.pivot 2403 4,18,24),(.pivot 355 4,18,24),(.pivot 575 7,27,13),(.tangent 3392 640 35,27,0),(.tangent 148 67 31,19,0),(.tangent 149 66 33,19,0),(.tangent 3264 768 36,27,0),(.tangent 1232 2816 39,27,0),(.tangent 1232 2816 40,27,0),(.tangent 1232 2304 40,27,0)],ts:=[16302749187,8667285507,9342056451,4776812553,1082158089,4159471116,16246923288,17362090008,7977598488,2261024283,2438756382,10724597799,75525159,7293402663,2044755501,13681589811,10130062908,3379332144,4241261628,5626956351,5877829638,14832144411,1388875830,19019108412,7922552895,677156355,2716374600,27488984064,1807260681,4901084172,1724685333,23171472411,4507868196,17900805162,9158040624,592223283,8080628793,8511593532,4695826974,1188340257,280797741,19702338,19812622926,112502793,1429776417,5204650023,4163414061,28329682992,5886486591,4139034696,397979196,7148712969,15988208655,2678633490,2139141141,2612573208,50775241755,7596192807,19196851248,17941705788,6971765841,18422215764,7864320000002,5076028489733,1017023299592,2629344165899,194310045710,124147728401,535107207188,5917114369,2051801092,225994604567,592236773402,753401863,1989672970,3648258061,33144176669,202362322976]}) (.split 738 (.leaf {ix:=[0,3,6,9,11,13,16,22,24,25,27,29,30,34,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54],sq:=[#[20,-38,-38,-100,31,-31,37,67,-20,-54,65,23],#[23,-35,-35,23,27,-83,-31,46,-37,100,80,-83],#[34,22,25,37,44,-100,-28,66,-62,37,-17,-63],#[24,56,-100,27,35,-25,10,-61,62,20,-3,-44],#[35,43,43,79,-52,78,-100,-49,-14,76,-47,3],#[66,-22,-59,86,100,-94,47,68,-23,39,-46,-87],#[40,30,-32,41,24,-27,-51,7,-3,24,15,-100],#[6,-48,29,5,64,-71,48,92,-100,8,18,6],#[26,5,36,26,31,-41,-57,73,-100,20,43,-62],#[100,66,-61,100,10,-17,-26,-38,30,88,-79,-27]],ps:=[(.pivot 2403 4,18,24),(.pivot 355 4,18,24),(.pivot 63 9,21,27),(.tangent 3840 192 35,21,0),(.tangent 3392 640 34,21,0),(.tangent 1792 2240 34,21,0),(.tangent 23 192 34,19,0),(.tangent 149 66 34,19,0),(.tangent 1664 28 31,18,0),(.paired 556 258 #[50,50,56,100,50,100,50,50,50,61,50,50],0,0),(.tangent 1664 28 32,18,0),(.paired 31 1216 #[66,29,48,3,100,50,50,50,50,50,50,50],0,0)],ts:=[130712105475,150099227142,27017104908,127021378572,85106912271,75266290191,110017924632,107921304600,18634535448,11821665819,22277288475,144278842398,142276588062,79416288801,63989640228,105470784048,164290391091,11783927808,26082834486,52996899894,53604025401,9160395297,230548869120,14655197202,417679577127,84380258349,57697407027,435014111289,120133029957,132678981192,129710988318,48648723489,31672015926,384698981448,109475308089,446106739272,67262785575,9874483272,15817551432,148087551003,16983045153,32395539522,184821791235,8690121255,207942105690,178009718793,73901850645,51855802395,95487049770,53358673965,345225609267,78393950265,22628843583,88088297538,11831918661,202509434955,37736978841602,33252681449477,78643200000008,17892900865,2992101654539,20730980597774,419577987089,359399428,30794799906836,1369451790359,7164571680794,18407227399,37942984714,73462185997,122302758941,15023210512,1116915892256,213931524131,25632178195,107765563414,45106593817,1565786140]}) (.split 1648 (.split 1684 (.split 814 (.leaf {ix:=[0,3,10,11,23,24,25,26,27,28,33,34,35,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57],sq:=[],ps:=[(.thin 3281,31,0),(.thin 1692,18,0),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 1676 4,24,18),(.pivot 3520 9,27,21)],ts:=[812547,1580553,11019279,3944463,10249743,7090194,14954520,31474209,38556705,31484937,26766360,40923666,46430220,1603608,19691550,7895076,33060912,32276016,4752387,33063957,14976054,34638354,51939873,17338371,11046918,17338392,5541915,823347,18124854,54300738,16553505,8689215,75535938,6331440,31497273,7119411,7119426,33073155,87336969,42510354,38578200,4761660,40937538,18131016,3188820,17346108,23637576,5551104,14201871,65319969,41727024,40154172,7910469,14201931,22066257,18134106,88916034,8699976,11845728,10274307,32294415,6342168,3982887,14992938,16565805,837177,45663813,13420104,46450266,15779421,78643200002,9658171397,12170821640,14547419147,12447645710,12466520081]}) (.split 303 (.leaf {ix:=[11,24,25,26,28,30,32,34,36,38,40,41,42,43,44,46,48,49,51,52,53,54,55,56,57,58],sq:=[#[35,-1,-30,21,61,-72,-24,-1,1,34,84,-100],#[35,1,-7,-21,95,-2,100,2,-50,-99,-17,21],#[56,34,52,16,40,47,-56,-29,-35,-9,-9,-100],#[91,-13,100,-1,24,86,-60,-1,-86,1,-78,6],#[19,84,36,74,68,-45,57,-55,-4,-100,-21,-80],#[14,7,54,61,-100,-71,-3,36,16,11,-38,14],#[100,-62,-6,-64,31,-82,73,69,-36,-26,22,2],#[81,44,81,55,100,88,-45,-79,-45,-70,-43,-34],#[52,-9,-45,-100,36,32,-22,-31,-13,41,75,-28],#[36,-23,-26,-14,62,-49,100,29,-15,-66,-2,-14],#[41,98,-98,-65,-89,88,77,-97,100,-74,-80,94],#[27,-35,24,100,52,-10,36,-5,13,-52,-56,49],#[62,3,-42,-46,100,-15,42,-3,-14,-51,43,-60],#[55,44,100,14,5,57,-62,-29,-61,-15,-32,-63],#[24,100,-53,-13,-49,43,35,-82,72,-55,-45,10]],ps:=[(.pivot 347 10,16,17),(.pivot 347 5,16,24),(.pivot 2403 4,18,24),(.pivot 355 4,18,24),(.pivot 2403 3,18,30),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 63 9,21,27),(.pivot 1684 3,30,18),(.pivot 3281 9,31,32),(.pivot 302 9,32,31),(.tangent 3712 320 34,21,0),(.tangent 298 516 34,31,0),(.tangent 290 524 33,31,0),(.tangent 209 6 33,19,0),(.tangent 83 132 33,19,0),(.tangent 149 66 33,19,0)],ts:=[5162156547,4805902854,7638630921,4059578892,19910902299,2352235038,9320810526,1367626755,26103272478,12442948641,18699801636,1871731215,7429447692,2184732690,1618501668,8016912426,9053429805,11315996190,8955127329,8842667565,2082498096,17699466282,2489086485,4379669016,1517842977,614232618,3175641648,1086093363,4853889078,1084520505,2692775424,12658441758,195853863,223378986,1115192883,18098979885,2266532358,19344689685,16753396254,46053493290,6831770157,1228443681,6092527134,594581040,12834608691,8970868278,462205747202,2984237334533,1210974732296,1382322536459,2166347268110,4147148488721,631473438740,655934619671,7864320000026,1309468262429,4620723683360,476577793,309508964387,7399538692,381419527,335583117350,62809178153,307281788972,547125461039,149179858994,1377828874,5005639693,321650704,414449683,3517710358,3189768217,2183135260,15068037151,4845994018,4687134757,6478626856,4210556971]}) (.leaf {ix:=[3,10,11,12,13,19,20,21,24,25,27,28,29,30,32,34,35,37,40,41,42,43,44,46,48,49,52,53,54,56,57,58],sq:=[#[18,-40,-32,-49,13,100,-83,-13,17,27,55,-10],#[66,4,-16,7,-100,-1,7,44,-60,51,16,-14],#[69,26,-23,-29,40,-41,12,-7,13,-34,32,-100],#[18,-70,55,-100,39,31,63,56,-71,-38,-29,12]],ps:=[(.pivot 355 4,18,24),(.pivot 2403 3,18,30),(.pivot 63 6,21,20),(.pivot 63 9,21,27),(.pivot 63 8,21,32),(.pivot 1676 4,24,18),(.pivot 1684 3,30,18),(.pivot 3776 8,32,21),(.tangent 148 67 26,19,0),(.tangent 298 516 34,31,0),(.tangent 1664 28 32,18,0),(.tangent 3840 192 34,21,0)],ts:=[86494960128,6423605769,127030030860,192394326543,123605905941,116682943512,43473990168,194906190363,140854719012,3570424362,44017413162,59683141671,158078367789,120685885494,122467940409,21074835516,18189419523,98299315218,89749226535,32728974384,127694570547,115521389622,24236295228,8598096384,466004249094,45685443111,63491050026,317345794617,28597848639,87591260187,117271203870,44403560481,81400467501,137569800246,4823224383,110074566150,23297299995,16898102829,145051915830,114320512569,213036602949,5490908160,9221741574,128559651912,87838204476,190171095618,36706755141,8036590158,1636608006,74798377014,349348867629,72097771062,30756615240,140562184728,125477632539,125922753054,69829704252,191975176770,556501350981,44299762248,562980764241,25758841428,49277387931650,62450255265797,78643200000008,3360150257675,2295292231694,13947553972241,15553562935316,70427326808087,6078079696922,33640415233,20289945604,51431866375,120713379850,18447800991773,13361014898720,2715661369379]}))) (.split 984 (.leaf {ix:=[0,3,11,24,25,27,29,30,34,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57],sq:=[#[29,-18,-36,0,-100,28,-6,94,-37,44,11,3],#[17,46,13,0,39,-40,-92,36,-18,42,-37,-100],#[100,-60,-39,0,84,-75,62,60,-27,-43,80,-30]],ps:=[(.pivot 63 6,21,20),(.pivot 55 6,21,20),(.pivot 3520 9,27,21),(.pivot 2411 4,30,24),(.thin 1684,30,0),(.tangent 1792 2240 32,21,0),(.tangent 148 1536 33,30,0),(.tangent 1664 2368 31,21,0),(.tangent 3392 640 32,21,0),(.paired 3840 208 #[50,50,50,50,50,50,50,50,38,46,100,72],0,0)],ts:=[1849700352,824979459,4799609859,1729380867,4605350406,11592814089,12191288844,7139248143,785664018,4906561560,3699397671,2953861671,2986894878,1082943009,512779827,1282698279,20201107971,1380217362,4573131288,983855658,9404183091,2471000070,5354059794,4114642983,1996781619,758939187,3176432643,718832646,4062741543,2273610246,485263917,44075571,12916396035,3069481029,1267766784,258774531,2010945084,897357387,3567295494,4160265228,4735933455,5258124306,1195416615,1509989421,8832457779,143957064,795909195,2331025938,883991088,1128571452,550543953,9611814915,1097902086,6333966357,2040834072,8127031323,1174186017,3384059943,392472633,9401051199,577284168,4709984331,2628166090754,1173325873157,611873980424,1779313410059,7864320000014,1605107713,3054501892,1641283591,58262028305,214862659604,121557221399,508441657370,6381895709]}) (.leaf {ix:=[3,11,19,24,26,27,28,29,30,32,34,40,41,42,43,44,46,48,49,50,51,52,53,54,55,56,57],sq:=[#[89,-76,51,91,100,-81,41,62,-56,-50,52,-47],#[24,18,28,-3,53,50,62,-15,-27,-100,-41,-10],#[9,73,-40,100,-24,26,-35,-65,26,31,-9,-99],#[14,-20,34,32,100,-62,23,23,-62,-26,31,-86],#[2,33,-100,-35,-32,77,38,-61,84,-31,-14,42],#[1,-6,0,-100,32,-18,35,19,-23,-28,14,4],#[100,40,3,88,35,94,40,-26,-52,-98,-14,-55],#[26,-21,-40,57,-50,11,25,-22,100,-21,-14,80],#[23,57,-81,-100,-6,25,27,-19,11,-16,12,2],#[38,-54,29,35,-2,-67,-57,35,-20,100,32,-29],#[6,21,-31,13,-85,7,-41,-44,100,54,-31,52],#[48,65,-45,25,64,52,37,-46,11,-100,-22,-42],#[28,-35,-18,100,-21,-2,-4,-6,72,1,-11,46],#[69,-99,40,25,100,-67,40,61,-46,-36,51,-18],#[39,-23,-48,-93,-7,13,40,17,31,-30,5,100]],ps:=[(.pivot 347 10,16,17),(.pivot 3968 6,20,21),(.pivot 63 9,21,27),(.pivot 1668 4,24,30),(.pivot 2411 4,30,24),(.pivot 363 4,30,24),(.tangent 149 66 32,19,0),(.tangent 3712 320 33,21,0),(.tangent 23 192 34,19,0),(.tangent 1664 20 31,30,0),(.tangent 148 1536 32,30,0)],ts:=[21796766208,5819601411,8566619145,692865036,2925543951,13908068370,1752975387,324031521,6296982564,15197821473,12488564769,31455733248,8536745475,3849610782,5082736176,21326490627,150236190,4004539425,26573564964,1949594145,3295967232,215513124,410549763,3008134686,7589887521,1803322422,4772889663,5756717571,189565464,1016891931,4939614750,15825406497,1392806439,2802094080,10549235715,3736375302,2351468559,1641320469,6676844574,28812546096,1818267714,2749404672,448304676,908367414,18821715525,1359780891,2603916318,593796129,1515494439,1708170300,20974967871,2228001864,2667497127938,5563763392517,2050186543112,7864320000011,3958534569998,1332212662289,315330134036,1391198209,255073714199,651679236122,796242739229,1395130372,124729688096,566231047,3984064522,5989466125,12038701072,6444810259,777781270,13403947033,11098128412,4790943775,8516272162,5018222629,2016411688,5408292907]}))) (.split 814 (.leaf {ix:=[3,11,24,25,26,27,28,30,31,32,33,34,38,39,40,41,42,43,44,45,46,47,48,51,52,54,55,56],sq:=[],ps:=[(.thin 3281,30,0),(.pivot 3976 6,20,21),(.pivot 3968 6,20,21)],ts:=[4724736,29105664,18888192,15731715,119543811,14164995,30689283,158089737,17323017,50354697,20470284,24396321,67656225,13387812,25978377,21261318,70020129,21261354,17329197,69233718,14971404,1603620,92044809,110132769,17333805,94404150,65307648,12616707,29918241,29918253,14189622,36209721,63736323,8686089,3181089,7113261,33851958,53512761,52727811,14979078,40931337,66097167,18911250,3182619,3969060,44863527,4755516,28348482,16553478,140023329,3184176,70030902,9475653,33068619,129014793,56663052,18127887,8690709,36215832,10263579,5544990,35429415,61381698,33070149,97559040,84189699,66101769,36217398,106996281,4760130,172270155,11051598,78643200002,3930587141,47366012936]}) (.leaf {ix:=[0,3,7,11,24,25,26,28,32,34,37,38,39,40,41,42,43,44,45,46,47,48,49,51,52,54,55],sq:=[#[13,27,-31,16,15,53,62,-27,23,-100,-14,0],#[44,1,89,24,89,25,-33,23,-100,-35,-42,0],#[46,77,18,28,34,16,28,-36,5,-100,-37,0],#[21,-40,100,6,4,81,-68,27,-39,12,-77,0],#[38,-71,50,-17,84,-87,58,100,-70,-52,34,0],#[1,1,11,-5,10,100,85,8,-3,-95,-92,7],#[12,7,100,12,-4,-26,-46,77,-64,-33,-15,11],#[86,-4,-13,100,66,-14,5,-17,-7,-20,7,-36]],ps:=[(.pivot 347 10,16,17),(.pivot 347 5,16,24),(.pivot 2403 4,18,24),(.pivot 355 4,18,24),(.pivot 3968 6,20,21),(.pivot 63 6,21,20),(.pivot 63 9,21,27),(.pivot 1676 4,24,18),(.tangent 46 768 34,30,0),(.tangent 23 192 35,19,0),(.tangent 298 516 35,30,0),(.tangent 83 132 33,19,0),(.tangent 808 6 35,30,0),(.tangent 556 258 34,30,0)],ts:=[4580986368,21733056003,17424987651,2932621827,2389986819,2218544649,6794793993,6886798860,390090252,4564472847,9572464146,17954264082,1277973525,390870552,885542424,8976348699,1992053787,2067551265,9196555812,7787271207,3907803657,12192078375,1526489115,23162807811,1173384210,27827925507,5492473353,7243071003,5745704505,1306297374,600867876,7199818791,15745188906,610305087,20213697051,2776140330,4453601295,4955344935,7713361983,446731800,1383372327,2721879600,692098626,2127337029,4147682307,117218310,8439241737,3101727756,3063979026,3726941211,14633180199,2709298221,22846524,10841791551,17906310213,1263089221634,3300750262277,63986466824,1451378343947,7864320000014,467667517457,106138435604,6515539574807,6269435905,607911940,148446904346,109507510301,32305840135,2253914122,1082130445,596774486048,402653200,12344623123,3932182,867833217059,105267855398,602278723625]})))))))
set_option maxHeartbeats 210000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B4Child30_Chunk_11

namespace B4Child30_Chunk_12
open B4Child30_TwelveFastB30 B4Child30_TwelveContextB30 B4Child30_TwelveRawB30 B4Child30_ErdosPhysicalShrink25 B4Child30_TwelvePhysicalB30
def path : List Nat := [347, 2724, 2403, 3880, 3976, 4032]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 95 (.split 303 (.split 211 (.leaf {ix:=[0,2,3,6,11,12,17,24,25,26,27,28,29,31,33,34,35,36,38,40,41,42,43,44,45,46,47,48,49,50],sq:=[#[93,-94,34,1,-17,100,-25,50,-47,-5,-12,-17],#[40,-9,-4,-1,21,-100,25,72,-89,61,-21,69],#[100,94,3,41,36,-11,51,-30,-31,-66,-78,-64],#[1,66,-3,-18,-19,-100,24,0,-31,24,18,63]],ps:=[(.pivot 3880 2,19,24),(.pivot 3968 5,20,22),(.pivot 4032 5,21,22),(.pivot 4032 4,21,23),(.pivot 95 7,22,19),(.pivot 87 7,22,19),(.pivot 303 4,23,21),(.pivot 47 4,23,21),(.paired 31 1216 #[74,49,42,29,100,50,50,50,50,50,50,50],0,0),(.tangent 1232 2560 40,23,0),(.tangent 1232 524 40,18,0),(.paired 47 2816 #[34,51,63,67,50,100,50,50,50,50,50,50],0,0),(.paired 3840 208 #[50,50,50,50,50,50,50,50,22,50,100,50],0,0),(.defect #[2,2,0,2,4,0,4,1,0,3,1,3],0,0)],ts:=[82712996352,40420262400,79032509958,39305899014,74785771017,72262906377,76683422220,12946262028,43616334348,36529795599,253873642005,76353924117,32876032533,65827527192,38157709851,52490426913,67094467620,177778489380,19680485421,2191813677,16636999725,178189006896,309523150902,69743967801,99308307462,3202384905,22011479061,148401325080,20958446622,147653428269,12959646774,49908582915,9896495634,15382645272,119809804827,101482007076,1737263658,73586477616,2448198198,119764979742,63631036461,26211815472,69353115705,24063283269,40033359366,289445421,221629160451,62868986886,70517038116,452283374637,234553383984,250697260086,54075104328,66820024368,7239149625,18432437760,87945162246,50870398488,33606643260,90020556369,3737308889090,46196604272645,269987610632,20253428416523,78643200000014,41542760005649,70186500096020,38438443155479,161984544794,615543472157,4371858063392,233572663331,65875476481,99460055044,26553876487,928776202,173328039974,198021218345]}) (.leaf {ix:=[0,2,3,6,11,13,21,24,25,26,27,28,29,33,34,35,38,40,41,42,43,44,47,48,49,50],sq:=[#[71,-52,-22,20,-45,100,-44,93,5,-49,-1,-49]],ps:=[(.pivot 3968 5,20,22),(.pivot 4032 4,21,23),(.pivot 3776 4,21,23),(.pivot 95 5,22,20),(.pivot 95 7,22,24),(.pivot 87 7,22,24),(.pivot 303 4,23,21),(.pivot 47 4,23,21),(.pivot 3884 1,24,4),(.pivot 3884 7,24,16),(.pivot 3876 7,24,16),(.tangent 1232 2560 40,23,0),(.tangent 1232 524 40,18,0),(.paired 47 2816 #[25,51,45,82,50,100,50,50,50,50,50,50],0,0),(.defect #[2,0,3,0,2,3,2,4,3,1,4,1],0,0)],ts:=[5311572480,37663041030,843867657,812556,8011404303,269756946,20947424274,16030643733,9620444181,3818150421,34248351765,6189245973,19922700312,872174616,24029452824,9139934235,806430,19720591902,3344713761,14693720106,10996704810,11560578096,17542181412,16364106291,12935264259,11343525894,17703401481,1953527820,28790519832,4958484510,13396899882,12396558384,26051378691,46478163462,8118369819,818724,13099630122,7848623661,1953529404,36418126851,26636485638,820233,12398920740,8916599850,49085187117,46983840816,820287,13652494851,9567767046,3047459376,5394173988,4827944451,10303870470,20666684937,37152658980,21710280234,30997255725,23091254832,600631148546,4133186961413,327284686856,7864320000011,7354966867982,885420982289,6477531316244,2023921287191,1382434996250,669604380701,753640931360,906934616099,784819028006,65936818217,2210660353,67888742444]})) (.leaf {ix:=[0,3,6,11,16,17,24,25,26,27,28,29,30,32,33,34,35,36,37,38,40,41,42,44,45,46,47,49],sq:=[],ps:=[(.thin 303,23,0),(.pivot 47 4,1,21),(.pivot 47 8,1,23),(.pivot 95 7,22,19),(.pivot 87 7,22,19)],ts:=[25969152,235940355,25982982,346848774,25963017,25966095,131343378,367280658,25963029,131349525,136871445,25984545,261904941,524574765,261906480,20479545,52724769,25987605,25989135,131371029,25990719,311467020,8690703,50371614,11050017,85761060,3185703,91266090,96771117,96771120,40934451,53517366,136092729,361013778,14983704,12624417,5546532,25993788,32285250,11397758978,31457280005,67701571592,78643200011,5243142158]})) (.leaf {ix:=[12,13,15,16,17,18,19,20,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,44,47,48],sq:=[],ps:=[(.thin 95,22,0),(.pivot 31 5,0,21),(.pivot 31 6,0,22),(.pivot 47 4,1,21),(.pivot 91 2,16,22)],ts:=[90465792,88111104,26778624,72393216,90465795,91256835,118791171,88908291,3176454,92838918,16556550,2385417,16555017,3187209,15754764,15759372,169895439,166754319,3187218,10263573,88908309,3187224,10263579,88908315,8692254,85747236,91256868,76323879,76323915,9480192,15771660,88909857,265857060,88123440,78686265,78686274,88123464,291024420,37006887,61386282,39366189,61386288,99921480,98348619,182498337,2405415,7910445,123515958,123515961,7124031,131380290,125875269,135312474,38259916802,38212730885,48562962440,34955329547,78643200014]}))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end B4Child30_Chunk_12

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1_H2_R1.H4 := by
  intro w hprof hsmall
  by_contra bad0
  obtain ⟨nn, atom, alpha, ord, _hall, edit⟩ := hprof
  have pr : B4Child30_TwelveContextB30.Profile w := by
    refine ⟨nn, fun i => (atom i).le, ?_, ord, ?_⟩
    · intro m hm
      have q := alpha m (fun i j hi hj => hm i j hi hj)
      simpa only [B4Child30_HostPhysical29.massEq, B4Child30_HostPhysical29.sites, B4Child30_H14Moment.totalW] using q.le
    · intro C
      unfold B4Child30_H14Moment.totalW B4Child30_H14Moment.qval
      refine lt_of_lt_of_eq (edit C) ?_
      congr 1
  have bad : ¬ B4Child30_ErdosPhysicalShrink25.Sol B4Child30_TwelveRawB30.mat w := by
    intro hsol
    apply bad0
    obtain ⟨x, hbox, hsum, hpay⟩ := hsol
    exact ⟨x, hbox, hsum, hpay⟩
  have h0 : B4Child30_TwelveContextB30.PathSmall w [347, 2724, 2403] := by
    intro m hm
    have q := hsmall m hm
    simpa only [B4Child30_TwelvePhysicalB30.TwelveSmallB30, B4Child30_HostPhysical29.massEq, B4Child30_HostPhysical29.sites, B4Child30_H14Moment.totalW] using q
  rcases B4Child30_TwelveContextB30.branch w 215 with hL_1 | hR_1
  · have gL_1 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403] h0 215 hL_1
    rcases B4Child30_TwelveContextB30.branch w 815 with hL_2 | hR_2
    · have gL_2 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 215] gL_1 815 hL_2
      exact B4Child30_Chunk_0.closed w pr bad gL_2
    · have gR_2 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 215] gL_1 3280 hR_2
      exact B4Child30_Chunk_1.closed w pr bad gR_2
  · have gR_1 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403] h0 3880 hR_1
    rcases B4Child30_TwelveContextB30.branch w 119 with hL_3 | hR_3
    · have gL_3 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 3880] gR_1 119 hL_3
      rcases B4Child30_TwelveContextB30.branch w 303 with hL_4 | hR_4
      · have gL_4 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 3880, 119] gL_3 303 hL_4
        rcases B4Child30_TwelveContextB30.branch w 814 with hL_5 | hR_5
        · have gL_5 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 3880, 119, 303] gL_4 814 hL_5
          exact B4Child30_Chunk_2.closed w pr bad gL_5
        · have gR_5 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 3880, 119, 303] gL_4 3281 hR_5
          rcases B4Child30_TwelveContextB30.branch w 1645 with hL_6 | hR_6
          · have gL_6 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 3880, 119, 303, 3281] gR_5 1645 hL_6
            exact B4Child30_Chunk_3.closed w pr bad gL_6
          · have gR_6 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 3880, 119, 303, 3281] gR_5 2450 hR_6
            exact B4Child30_Chunk_4.closed w pr bad gR_6
      · have gR_4 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 3880, 119] gL_3 3792 hR_4
        exact B4Child30_Chunk_5.closed w pr bad gR_4
    · have gR_3 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 3880] gR_1 3976 hR_3
      rcases B4Child30_TwelveContextB30.branch w 63 with hL_7 | hR_7
      · have gL_7 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 3880, 3976] gR_3 63 hL_7
        rcases B4Child30_TwelveContextB30.branch w 434 with hL_8 | hR_8
        · have gL_8 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 3880, 3976, 63] gL_7 434 hL_8
          rcases B4Child30_TwelveContextB30.branch w 559 with hL_9 | hR_9
          · have gL_9 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 3880, 3976, 63, 434] gL_8 559 hL_9
            exact B4Child30_Chunk_6.closed w pr bad gL_9
          · have gR_9 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 3880, 3976, 63, 434] gL_8 3536 hR_9
            rcases B4Child30_TwelveContextB30.branch w 371 with hL_10 | hR_10
            · have gL_10 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 3880, 3976, 63, 434, 3536] gR_9 371 hL_10
              exact B4Child30_Chunk_7.closed w pr bad gL_10
            · have gR_10 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 3880, 3976, 63, 434, 3536] gR_9 3724 hR_10
              exact B4Child30_Chunk_8.closed w pr bad gR_10
        · have gR_8 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 3880, 3976, 63] gL_7 3661 hR_8
          rcases B4Child30_TwelveContextB30.branch w 1245 with hL_11 | hR_11
          · have gL_11 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 3880, 3976, 63, 3661] gR_8 1245 hL_11
            exact B4Child30_Chunk_9.closed w pr bad gL_11
          · have gR_11 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 3880, 3976, 63, 3661] gR_8 2850 hR_11
            rcases B4Child30_TwelveContextB30.branch w 371 with hL_12 | hR_12
            · have gL_12 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 3880, 3976, 63, 3661, 2850] gR_11 371 hL_12
              exact B4Child30_Chunk_10.closed w pr bad gL_12
            · have gR_12 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 3880, 3976, 63, 3661, 2850] gR_11 3724 hR_12
              exact B4Child30_Chunk_11.closed w pr bad gR_12
      · have gR_7 := B4Child30_TwelveContextB30.addPath w [347, 2724, 2403, 3880, 3976] gR_3 4032 hR_7
        exact B4Child30_Chunk_12.closed w pr bad gR_7
