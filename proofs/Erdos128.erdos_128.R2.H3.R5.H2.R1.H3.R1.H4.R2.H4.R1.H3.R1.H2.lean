import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1
import Mathlib

-- Step Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R2.H4.R1.H3.R1.H2: hypothesis H2 of reduction Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R2.H4.R1.H3.R1
-- Credit: @huurou
-- Adapted packed-radix 12-site verification infrastructure from merged Chvatal-host certificate and accepted 12-site certificates:
-- Source: proofs/Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R2.H4.R1.H1.R1.H4.lean (@damred, @planet-poler-egion #402645, J. Nunez Gallego-Albertos)
-- Source: proofs/Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R2.H4.R1.H2.R1.H1.lean (@huurou)
/-
Exact 98-leaf certificate for region H2 (`T w ≤ 2 * mass 2465 w`, i.e., `path = [1630]`) of the
third weighted 12-site spectral host (`TwelveCProfile30`), combining pivot, thin, tangent, symmetric
paired-shore, C5-edit-defect, cut, and atom-trim physical inequalities with Hall linear rows and signed
128-bit radix-packed RLT + SOS verification in Lean's kernel.
-/

namespace C2Child30_TwelveRawC30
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
def gRow(i:Site):Nat:=((#[3584,3392,2720,2496,2464,1108,554,1052,538,325,163,31]:Array Nat)[i.val]?.getD 0)
def adj(i j:Site):Bool:=(gRow i).testBit j.val
def mat(i j:Site):Int:=if adj i j then 1 else 0
def sym(u v:Row):Mat:=fun i j=> u i*v j+u j*v i
def nbr(m:Nat)(j:Site):Row:=fun i=> if m.testBit i.val then mat j i else 0
def nbrMask(m:Nat):Nat:=
 (if m.testBit 0 then gRow 0 else 0) |||
 (if m.testBit 1 then gRow 1 else 0) |||
 (if m.testBit 2 then gRow 2 else 0) |||
 (if m.testBit 3 then gRow 3 else 0) |||
 (if m.testBit 4 then gRow 4 else 0) |||
 (if m.testBit 5 then gRow 5 else 0) |||
 (if m.testBit 6 then gRow 6 else 0) |||
 (if m.testBit 7 then gRow 7 else 0) |||
 (if m.testBit 8 then gRow 8 else 0) |||
 (if m.testBit 9 then gRow 9 else 0) |||
 (if m.testBit 10 then gRow 10 else 0) |||
 (if m.testBit 11 then gRow 11 else 0)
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
end C2Child30_TwelveRawC30

namespace C2Child30_TwelveRawTermsC30
open C2Child30_TwelveRawC30
abbrev Term:=Nat×Nat×Nat×Nat
inductive Phys where
 | pivot (m : Nat) (i : Site)
 | thin (m : Nat)
 | tangent (a b t : Nat)
 | paired (m l : Nat) (t : Array Int)
 | defect (c : Array Nat)
 | cut (m : Nat)
 | atomTrim (m : Nat) (j : Site)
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
def cutMat(m:Nat):Mat:=fun i j=> if adj i j && (m.testBit i.val == m.testBit j.val) then 47 else -3
def atomCoef(m:Nat)(k:Site):Row:=fun i=> if m.testBit i.val then 0 else if i=k then 1 else 2
def atomTrimMat(m:Nat)(k:Site):Mat:=fun i j=>(25*mat i j-4)*atomCoef m k i*atomCoef m k j

def pmat:Phys→ Mat
 | .pivot m i=> badPivot (m,i)
 | .thin m=> thin m
 | .tangent a b t=> tangentMat a b t
 | .paired m l t=> pairedMat m l t
 | .defect c=> defectMat c
 | .cut m=> cutMat m
 | .atomTrim m j=> atomTrimMat m j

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
end C2Child30_TwelveRawTermsC30

namespace C2Child30_ErdosGramLanes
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
end C2Child30_ErdosGramLanes

namespace C2Child30_H14Moment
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
end C2Child30_H14Moment

namespace C2Child30_ErdosPhysicalShrink25
open Finset C2Child30_H14Moment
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
 have mass : totalW (C2Child30_H14Moment.restrict S w)=lval (indicator S) w := (indicatorL S w).symm
 apply scaleDown A w (C2Child30_H14Moment.restrict S w) nn
 · intro i;by_cases mem:i∈S <;> simp [C2Child30_H14Moment.restrict,mem,nn]
 · rw[mass];exact big
 · rw[mass,←maskQ];exact h
end C2Child30_ErdosPhysicalShrink25

namespace C2Child30_ErdosPhysicalTangent25
open Finset C2Child30_H14Moment C2Child30_ErdosPhysicalShrink25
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
end C2Child30_ErdosPhysicalTangent25

namespace C2Child30_ErdosPairedShore25
open Finset C2Child30_H14Moment C2Child30_ErdosPhysicalShrink25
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
end C2Child30_ErdosPairedShore25

namespace C2Child30_ErdosPairedMatrix25
open Finset C2Child30_H14Moment
variable {n:ℕ}
def rest(M L:Finset (Fin n)):=univ\(M∪L)
def cross(A:Mat n)(M L:Finset (Fin n))(t:Vec n):Mat n:=fun i j=> if i∈M ∧ j∈L then (t i)^2*A i j else 0
private theorem crossValue(A:Mat n)(M L:Finset (Fin n))(t:Vec n)(w:Wt n):qval (cross A M L t) w=
 ∑i,C2Child30_H14Moment.restrict M w i*(t i:ℝ)^2*dotA A i (C2Child30_H14Moment.restrict L w):=by
 unfold qval dotA;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _
 by_cases mm:i∈M <;> by_cases ll:j∈L <;> simp [cross,C2Child30_H14Moment.restrict,mm,ll]
 ring
def margin(A:Mat n)(M L:Finset (Fin n))(t:Vec n):Mat n:=fun i j=>
 10000*(masked A L i j+masked A (rest M L) i j)+2*(cross A M L t i j+cross A M (rest M L) (fun k=>100-t k) i j)+(-400)*normMat n i j
def Compatible(A:Mat n)(M L:Finset (Fin n)):Prop:=Disjoint M L ∧ ∀i∈M,∀j∈M,A i j=0
theorem necessary(A:Mat n)(sy:∀i j,A i j=A j i)(an:∀i j,0≤ A i j)(M L:Finset (Fin n))(t:Vec n)(c:Compatible A M L)(w:Wt n)(nn:∀i,0≤ w i)(bad:¬C2Child30_ErdosPhysicalShrink25.Sol A w):0< qval (margin A M L t) w:=by
 let R:=rest M L
 have rn(X:Finset (Fin n))(i):0≤ C2Child30_H14Moment.restrict X w i:=by by_cases h:i∈X <;> simp[C2Child30_H14Moment.restrict,h,nn i]
 have partition(i):w i=C2Child30_H14Moment.restrict L w i+C2Child30_H14Moment.restrict R w i+C2Child30_H14Moment.restrict M w i:=by
  by_cases mm:i∈M
  · have ll:i∉L:=Finset.disjoint_left.mp c.1 mm;simp [C2Child30_H14Moment.restrict,R,rest,mm,ll]
  · by_cases ll:i∈L <;> simp [C2Child30_H14Moment.restrict,R,rest,mm,ll]
 have independent(i j):A i j=0 ∨ C2Child30_H14Moment.restrict M w i=0 ∨ C2Child30_H14Moment.restrict M w j=0:=by
  by_cases mi:i∈M
  · by_cases mj:j∈M
    · exact Or.inl (c.2 i mi j mj)
    · exact Or.inr (Or.inr (by simp[C2Child30_H14Moment.restrict,mj]))
  · exact Or.inr (Or.inl (by simp[C2Child30_H14Moment.restrict,mi]))
 have pp:=C2Child30_ErdosPairedShore25.paired A sy an w (C2Child30_H14Moment.restrict L w) (C2Child30_H14Moment.restrict R w) (C2Child30_H14Moment.restrict M w) (fun i=>(t i:ℝ)/100) (rn _) (rn _) (rn _) partition independent bad
 have total:10000*(∑i,C2Child30_H14Moment.restrict M w i*((t i/100:ℝ)^2*dotA A i (C2Child30_H14Moment.restrict L w)+(1-(t i:ℝ)/100)^2*dotA A i (C2Child30_H14Moment.restrict R w)))=
  (∑i,C2Child30_H14Moment.restrict M w i*(t i:ℝ)^2*dotA A i (C2Child30_H14Moment.restrict L w))+(∑i,C2Child30_H14Moment.restrict M w i*((100-t i:ℤ):ℝ)^2*dotA A i (C2Child30_H14Moment.restrict R w)):=by
  rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;push_cast;ring
 dsimp only [R] at pp total
 push_cast at total
 unfold margin;rw[valAdd,valAdd,valScale,valScale,valScale,valAdd,valAdd,maskQ,maskQ,crossValue,crossValue,valNorm];push_cast;nlinarith only[pp,total]
end C2Child30_ErdosPairedMatrix25

namespace C2Child30_HostPhysical29
open Finset C2Child30_H14Moment C2Child30_ErdosPhysicalShrink25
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
 qval (crossMask A s t) w=2*form A (C2Child30_H14Moment.restrict (sites s) w) (C2Child30_H14Moment.restrict (sites t) w):=by
 have de:crossMask A s t=fun i j=>(if i∈sites s ∧ j∈sites t then A i j else 0)+(if i∈sites t ∧ j∈sites s then A i j else 0):=by
  funext i j
  by_cases a:i∈sites s <;> by_cases b:i∈sites t <;> by_cases c:j∈sites s <;> by_cases d:j∈sites t <;> simp [crossMask,a,b,c,d]
  all_goals exact False.elim (disjoint_left.mp dis a b)
 rw[de,valAdd]
 have h(u v:ℕ):qval (fun i j=> if i∈sites u ∧ j∈sites v then A i j else 0) w=form A (C2Child30_H14Moment.restrict (sites u) w) (C2Child30_H14Moment.restrict (sites v) w):=by
  unfold qval form;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  by_cases a:i∈sites u <;> by_cases b:j∈sites v <;> simp[C2Child30_H14Moment.restrict,a,b]
 rw[h,h,formSwap A sy];ring
theorem indepZero(A:Mat n)(s:ℕ)(w:Wt n)(ind:∀i∈sites s,∀j∈sites s,A i j=0):qval A (C2Child30_H14Moment.restrict (sites s) w)=0:=by
 rw[←maskQ];have e:masked A (sites s)=fun _ _=>0:=by
  funext i j;by_cases a:i∈sites s <;> by_cases b:j∈sites s <;> simp [masked,a,b,ind]
 rw[e];simp[qval]
end C2Child30_HostPhysical29

namespace C2Child30_TwelvePackedC30
open Finset C2Child30_H14Moment C2Child30_ErdosGramLanes C2Child30_TwelveRawC30 C2Child30_TwelveRawTermsC30
lemma encEq {n:ℕ}(b:ℤ)(f:Fin n→ℤ):encFast n b f=enc b f:=by
 induction n with
 | zero=> simp[encFast,enc]
 | succ n ih=> rw[encFast,encSucc,ih];ring
lemma matEq(f:Mat):matFast f=encMat radix f:=by unfold matFast encMat;simp_rw[encEq]
lemma symCodeEq(u v:Row):codeSym (vec u) (vec v)=encMat radix (C2Child30_H14Moment.sym u v):=by
 unfold codeSym vec;simp_rw[encEq];rw[←matSym];congr 1;funext i j;unfold C2Child30_H14Moment.sym;ring
lemma encSum {T:Type}(ls:List T)(f:T→ Mat):encMat radix (qsum ls f)=(ls.map (fun t=> encMat radix (f t))).sum:=by
 induction ls with
 | nil=> simp[qsum,encMat,enc]
 | cons x xs ih=>
  have e:qsum (x::xs) f=fun i j=> f x i j+qsum xs f i j:=by funext i j;simp[qsum]
  rw[e,matAdd,ih];rfl
lemma getMem {α:Type}(ls:List α)(k:ℕ)(v:α)(h:k< ls.length):(ls[k]?.getD v)∈ls:=by rw[List.getElem?_eq_getElem h];simp
lemma getVec(B:List Row)(k:ℕ)(h:k< B.length):(B.map vec)[k]?.getD (0,0)=vec (C2Child30_TwelveRawC30.get B k):=by unfold C2Child30_TwelveRawC30.get;rw[List.getElem?_map,List.getElem?_eq_getElem h];rfl
lemma getPhys(ps:List Phys)(k:ℕ)(h:k< ps.length):(ps.map (fun q=> matFast (pmat q)))[k]?.getD 0=matFast (pmat (ps[k]?.getD (.thin 0))):=by rw[List.getElem?_map,List.getElem?_eq_getElem h];rfl
lemma rawSym(u v:Row):C2Child30_TwelveRawC30.sym u v=C2Child30_H14Moment.sym u v:=rfl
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
lemma bitBound(m:ℕ)(i:Site):0≤ C2Child30_TwelveRawC30.bit m i∧C2Child30_TwelveRawC30.bit m i≤1:=by unfold C2Child30_TwelveRawC30.bit;split <;> norm_num
lemma edgeBound(i j:Site):0≤ C2Child30_TwelveRawC30.mat i j∧C2Child30_TwelveRawC30.mat i j≤1:=by unfold C2Child30_TwelveRawC30.mat;split <;> norm_num
lemma nbrBound(m:ℕ)(i j:Site):0≤ C2Child30_TwelveRawC30.nbr m i j∧C2Child30_TwelveRawC30.nbr m i j≤1:=by unfold C2Child30_TwelveRawC30.nbr;split <;> simp [edgeBound]
lemma maskBound(m:ℕ)(i j:Site):0≤ C2Child30_TwelveRawC30.masked m i j∧C2Child30_TwelveRawC30.masked m i j≤1:=by unfold C2Child30_TwelveRawC30.masked;split <;> simp [edgeBound]
lemma crossBound(a b:ℕ)(i j:Site):0≤ C2Child30_TwelveRawTermsC30.cross a b i j∧C2Child30_TwelveRawTermsC30.cross a b i j≤1:=by unfold C2Child30_TwelveRawTermsC30.cross;split <;> simp [edgeBound]
lemma atomCoefBound(m:ℕ)(k i:Site):0≤ atomCoef m k i∧atomCoef m k i≤2:=by unfold atomCoef;split <;> [norm_num; split <;> norm_num]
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
   change -25000≤ C2Child30_TwelveRawC30.badPivot (m,k) i j ∧ C2Child30_TwelveRawC30.badPivot (m,k) i j≤25000
   unfold C2Child30_TwelveRawC30.badPivot C2Child30_TwelveRawC30.sym C2Child30_TwelveRawC30.one
   constructor <;> nlinarith only[a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2,h.1,h.2,u.1,u.2,z.1,z.2]
 | thin m=>
   have a:=bitBound m i;have b:=bitBound m j;have c:=maskBound m i j;have u:=productOne _ _ a b
   change -25000≤ C2Child30_TwelveRawC30.thin m i j∧C2Child30_TwelveRawC30.thin m i j≤25000
   unfold C2Child30_TwelveRawC30.thin C2Child30_TwelveRawC30.sym
   constructor <;> nlinarith only[a.1,a.2,b.1,b.2,c.1,c.2,u.1,u.2]
 | tangent a b t=>
   have ht:t<50:=v
   have htn:0≤(t:ℤ):=by positivity
   have htl:(t:ℤ)<50:=by exact_mod_cast ht
   have ai:=bitBound a i;have aj:=bitBound a j;have bi:=bitBound b i;have bj:=bitBound b j;have c:=crossBound a b i j
   have r:|50-(t:ℤ)|≤50:=abs_le.mpr (by omega)
   have r2:(50-(t:ℤ))^2≤2500:=by have q:=abs_le.mp r;nlinarith only[q.1,q.2,mul_nonneg (by omega:0≤50-(50-(t:ℤ))) (by omega:0≤50+(50-(t:ℤ)))]
   have p1:0≤(50-(t:ℤ))^2*C2Child30_TwelveRawTermsC30.cross a b i j:=mul_nonneg (sq_nonneg _) c.1
   have p2:(50-(t:ℤ))^2*C2Child30_TwelveRawTermsC30.cross a b i j≤2500:=by have q:=mul_le_mul_of_nonneg_left c.2 (sq_nonneg (50-(t:ℤ)));simpa using q.trans (by simpa using r2)
   have x:|50-2*(t:ℤ)+100*C2Child30_TwelveRawC30.bit a i|≤150:=abs_le.mpr (by constructor <;> linarith only[ai.1,ai.2,htn,htl])
   have y:|50-2*(t:ℤ)+100*C2Child30_TwelveRawC30.bit a j|≤150:=abs_le.mpr (by constructor <;> linarith only[aj.1,aj.2,htn,htl])
   have p3:|C2Child30_TwelveRawC30.bit b i*(50-2*(t:ℤ)+100*C2Child30_TwelveRawC30.bit a j)|≤150:=by rw[abs_mul,abs_of_nonneg bi.1];exact (mul_le_mul bi.2 y (abs_nonneg _) (by norm_num:(0:ℤ)≤1)).trans_eq (by ring)
   have p4:|C2Child30_TwelveRawC30.bit b j*(50-2*(t:ℤ)+100*C2Child30_TwelveRawC30.bit a i)|≤150:=by rw[abs_mul,abs_of_nonneg bj.1];exact (mul_le_mul bj.2 x (abs_nonneg _) (by norm_num:(0:ℤ)≤1)).trans_eq (by ring)
   have q3:=abs_le.mp p3;have q4:=abs_le.mp p4
   change -25000≤ tangentMat a b t i j∧tangentMat a b t i j≤25000
   unfold tangentMat C2Child30_TwelveRawC30.sym;constructor <;> linarith only[p1,p2,q3.1,q3.2,q4.1,q4.2]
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
   unfold pairedMat pairedCrossSym C2Child30_TwelveRawC30.masked
   simp only[restBit]
   cases hmi:m.testBit i.val <;> cases hmj:m.testBit j.val <;> cases hli:l.testBit i.val <;> cases hlj:l.testBit j.val
   all_goals simp [hmi,hmj,hli,hlj] at di dj ⊢
   all_goals constructor <;> nlinarith only[e1.1,e1.2,e2.1,e2.2,ti.1,ti.2,tj.1,tj.2,ci.1,ci.2,cj.1,cj.2]
 | defect c=>
   change -25000≤ defectMat c i j∧defectMat c i j≤25000
   unfold defectMat;split <;> norm_num
 | cut m=>
   change -25000≤ cutMat m i j∧cutMat m i j≤25000
   unfold cutMat;split <;> norm_num
 | atomTrim m k=>
   have e:=edgeBound i j;have a:=atomCoefBound m k i;have b:=atomCoefBound m k j
   have ab:0≤ atomCoef m k i*atomCoef m k j∧atomCoef m k i*atomCoef m k j≤4:=⟨mul_nonneg a.1 b.1,by nlinarith only[a.1,a.2,b.1,b.2]⟩
   change -25000≤ atomTrimMat m k i j∧atomTrimMat m k i j≤25000
   unfold atomTrimMat;constructor <;> nlinarith only[e.1,e.2,ab.1,ab.2]

lemma rowAbs(r:Row)(h:rowOK r)(i:Site):|r i|≤101:=abs_le.mpr (h i)
lemma symBound(a b:Row)(ha:rowOK a)(hb:rowOK b)(i j:Site):|C2Child30_TwelveRawC30.sym a b i j|≤25000:=by
 unfold C2Child30_TwelveRawC30.sym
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
end C2Child30_TwelvePackedC30

namespace C2Child30_TwelvePhysicalC30
open Finset C2Child30_H14Moment C2Child30_HostPhysical29 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelveRawTermsC30
open C2Child30_TwelveRawC30 (Site Row mat adj bit defectLabel colOf row gRow nbrMask)
abbrev Weights:=Wt 12
lemma symm:∀i j:Site,mat i j=mat j i:=by decide +kernel
lemma loop:∀i:Site,mat i i=0:=by decide +kernel
lemma matNonneg:∀i j:Site,0≤ mat i j:=by decide +kernel
def Indep(m:ℕ):Prop:=∀i j:Site,m.testBit i.val=true→ m.testBit j.val=true→ mat i j=0
instance(m:ℕ):Decidable (Indep m):=by unfold Indep;infer_instance
def EditCap(w:Weights):Prop:=∀C:Site→ Fin 5,(totalW w)^2<1000*qval (fun i j=> if defectLabel C i j then 1 else 0) w
def CutCap(w:Weights):Prop:=∀I:Finset Site,3*(totalW w)^2<50*qval (fun i j=> if adj i j=true∧(i∈I↔j∈I) then 1 else 0) w
def AtomTrimCap(w:Weights):Prop:=∀I:Finset Site,(∀i∈I,∀j∈I,adj i j=false)→∀j:Site,
 let y:Weights:=fun i=>(1-min 1 ((if i∈I then (1:ℝ) else 0)+(if i=j then (1/2:ℝ) else 0)))*w i
 4*(totalW y)^2<25*qval mat y
def HallCap(w:Weights):Prop:=∀I:Finset Site,(∀i∈I,∀j∈I,adj i j=false)→0<(∑i∈I,w i)→
 23*(∑i∈I,w i)+2*totalW w<25*(∑j∈univ.filter (fun j=>∃i∈I,adj i j=true),w j)
def TwelveSmallC30(w:Weights)(m:ℕ):Prop:=2*mass m w≤ totalW w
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
lemma guardSound(w:Weights)(nn:∀i,0≤ w i)(S:List ℕ)(h:∀m∈S,TwelveSmallC30 w m)(m:ℕ)(g:guard S m):TwelveSmallC30 w m:=by
 obtain ⟨k,hk,e⟩:=g
 have sub:(sites m:Finset Site)⊆sites k:=by
  intro i hi;have x:m.testBit i.val=true:=(mem_filter.mp hi).2
  have t:=congrArg (fun r:ℕ=> r.testBit i.val) e
  rw[Nat.testBit_and,x]at t
  exact mem_filter.mpr ⟨mem_univ _,by simpa using t⟩
 have k:=subsetMass m _ w nn sub
 have p:=h _ hk;unfold TwelveSmallC30 at *;linarith
lemma largeSound(w:Weights)(nn:∀i,0≤ w i)(S:List ℕ)(h:∀m∈S,TwelveSmallC30 w m)(m:ℕ)(g:guard S (cpl m)):totalW w≤2*mass m w:=by
 have q:=guardSound w nn S h (cpl m) g;unfold TwelveSmallC30 at q;rw[massCompl]at q;linarith
def disj(a b:ℕ):Prop:=∀i:Site,a.testBit i.val=true→ b.testBit i.val=false
instance(a b:ℕ):Decidable (disj a b):=by unfold disj;infer_instance
def pvalid(S:List ℕ):Phys→ Prop
 | .pivot m i=> m.testBit i.val=false∧guard S m∧guard S (cpl (m|||2^i.val))
 | .thin m=> guard S (cpl m)
 | .tangent a b t=> Indep a∧Indep b∧disj a b∧t<50∧guard S (cpl (a|||b))
 | .paired m l t=> Indep m∧m&&&l=0∧∀i:Site,0≤ row t i∧row t i≤100
 | .defect _=> True
 | .cut _=> True
 | .atomTrim m _=> Indep m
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
lemma crossEq(a b:ℕ):C2Child30_TwelveRawTermsC30.cross a b=C2Child30_HostPhysical29.crossMask mat a b:=by
 funext i j;unfold C2Child30_TwelveRawTermsC30.cross C2Child30_HostPhysical29.crossMask C2Child30_HostPhysical29.sites
 simp only[mem_filter,mem_univ,true_and,Bool.or_eq_true,Bool.and_eq_true]
lemma bitEq(a:ℕ):C2Child30_TwelveRawC30.bit a=C2Child30_HostPhysical29.vmask (n:=12) a:=by
 funext i;unfold C2Child30_TwelveRawC30.bit C2Child30_HostPhysical29.vmask C2Child30_H14Moment.indicator C2Child30_HostPhysical29.sites;simp
lemma badPivotEq(m:ℕ)(k:Site):C2Child30_TwelveRawC30.badPivot (m,k)=C2Child30_HostPhysical29.pivotRow mat m k:=by
 funext i j
 unfold C2Child30_TwelveRawC30.badPivot C2Child30_HostPhysical29.pivotRow C2Child30_H14Moment.cand C2Child30_TwelveRawC30.masked C2Child30_TwelveRawC30.nbr C2Child30_TwelveRawC30.sym C2Child30_TwelveRawC30.one C2Child30_TwelveRawC30.bit C2Child30_H14Moment.masked C2Child30_H14Moment.nbrMask C2Child30_H14Moment.indicator C2Child30_H14Moment.sym sites C2Child30_H14Moment.normMat
 simp only[mem_filter,mem_univ,true_and,Bool.and_eq_true]
 by_cases hi:m.testBit i.val=true <;> by_cases hj:m.testBit j.val=true <;> simp[hi,hj] <;> ring
lemma thinEq(m:ℕ):C2Child30_TwelveRawC30.thin m=C2Child30_HostPhysical29.thinRow mat m:=by
 funext i j
 unfold C2Child30_TwelveRawC30.thin C2Child30_HostPhysical29.thinRow C2Child30_TwelveRawC30.masked C2Child30_TwelveRawC30.sym C2Child30_TwelveRawC30.bit C2Child30_H14Moment.masked C2Child30_HostPhysical29.vmask C2Child30_H14Moment.indicator C2Child30_H14Moment.sym sites
 simp only[mem_filter,mem_univ,true_and,Bool.and_eq_true]
 by_cases hi:m.testBit i.val=true <;> by_cases hj:m.testBit j.val=true <;> simp[hi,hj] ;ring
lemma iteBit(b:Bool)(n k:ℕ):((if b then n else 0).testBit k=true)↔(b=true∧n.testBit k=true):=by
 cases b <;> simp
lemma sitesNbrMask(m:ℕ):(sites (C2Child30_TwelveRawC30.nbrMask m):Finset Site)=univ.filter (fun j=>∃i∈(sites m:Finset Site),adj i j=true):=by
 ext j
 simp only[sites,mem_filter,mem_univ,true_and,C2Child30_TwelveRawC30.nbrMask,Nat.testBit_or,Bool.or_eq_true,iteBit]
 constructor
 · intro h
   rcases h with ((((((((((h0|h1)|h2)|h3)|h4)|h5)|h6)|h7)|h8)|h9)|h10)|h11
   · exact ⟨0,h0.1,h0.2⟩
   · exact ⟨1,h1.1,h1.2⟩
   · exact ⟨2,h2.1,h2.2⟩
   · exact ⟨3,h3.1,h3.2⟩
   · exact ⟨4,h4.1,h4.2⟩
   · exact ⟨5,h5.1,h5.2⟩
   · exact ⟨6,h6.1,h6.2⟩
   · exact ⟨7,h7.1,h7.2⟩
   · exact ⟨8,h8.1,h8.2⟩
   · exact ⟨9,h9.1,h9.2⟩
   · exact ⟨10,h10.1,h10.2⟩
   · exact ⟨11,h11.1,h11.2⟩
 · rintro ⟨i,hi1,hi2⟩
   fin_cases i
   · left;left;left;left;left;left;left;left;left;left;left;exact ⟨hi1,hi2⟩
   · left;left;left;left;left;left;left;left;left;left;right;exact ⟨hi1,hi2⟩
   · left;left;left;left;left;left;left;left;left;right;exact ⟨hi1,hi2⟩
   · left;left;left;left;left;left;left;left;right;exact ⟨hi1,hi2⟩
   · left;left;left;left;left;left;left;right;exact ⟨hi1,hi2⟩
   · left;left;left;left;left;left;right;exact ⟨hi1,hi2⟩
   · left;left;left;left;left;right;exact ⟨hi1,hi2⟩
   · left;left;left;left;right;exact ⟨hi1,hi2⟩
   · left;left;left;right;exact ⟨hi1,hi2⟩
   · left;left;right;exact ⟨hi1,hi2⟩
   · left;right;exact ⟨hi1,hi2⟩
   · right;exact ⟨hi1,hi2⟩
set_option maxHeartbeats 3000000 in
theorem tangentSound(w:Weights)(nn:∀i,0≤ w i)(bad:¬Sol mat w)(a b t:ℕ)(ia:Indep a)(ib:Indep b)(d:disj a b)(ht:t<50)(cov:totalW w≤2*(mass a w+mass b w)):0< qval (tangentMat a b t) w:=by
 let u:=C2Child30_H14Moment.restrict (sites a) w
 let v:=C2Child30_H14Moment.restrict (sites b) w
 have dj:Disjoint (sites a:Finset Site) (sites b):=by
  apply disjoint_left.mpr;intro j hj hk
  exact Bool.noConfusion ((d j (mem_filter.mp hj).2).symm.trans (mem_filter.mp hk).2)
 have un:∀i,0≤ u i:=by intro i;by_cases h:i∈sites a <;> simp[u,C2Child30_H14Moment.restrict,h,nn]
 have vn:∀i,0≤ v i:=by intro i;by_cases h:i∈sites b <;> simp[v,C2Child30_H14Moment.restrict,h,nn]
 have box(i):u i+v i≤ w i:=by
  by_cases h:i∈sites a
  · have no:i∉sites b:=fun q=> disjoint_left.mp dj h q
    simp[u,v,C2Child30_H14Moment.restrict,h,no]
  · by_cases j:i∈sites b <;> simp[u,v,C2Child30_H14Moment.restrict,h,j,nn]
 have um:totalW u=mass a w:=(indicatorL (sites a) w).symm
 have vm:totalW v=mass b w:=(indicatorL (sites b) w).symm
 have za:qval mat u=0:=indepZero mat a w (by intro i hi j hj;exact ia i j (mem_filter.mp hi).2 (mem_filter.mp hj).2)
 have zb:qval mat v=0:=indepZero mat b w (by intro i hi j hj;exact ib i j (mem_filter.mp hi).2 (mem_filter.mp hj).2)
 have bM:totalW w≤2*(totalW u+totalW v):=by rwa[um,vm]
 have z:=C2Child30_ErdosPhysicalTangent25.tangent mat symm w u v nn un vn box za zb bM bad (t:ℝ) (by exact_mod_cast ht)
 have e:tangentMat a b t=(fun i j=>(50-(t:ℤ))^2*crossMask mat a b i j+(-2)*C2Child30_H14Moment.sym (vmask b) (fun k=>50-2*(t:ℤ)+100*vmask a k) i j):=by
  funext i j;unfold tangentMat C2Child30_TwelveRawC30.sym C2Child30_H14Moment.sym;rw[crossEq,bitEq,bitEq];ring
 rw[e,valAdd,valScale,valScale,valSym,crossEval _ symm _ _ dj]
 have l:lval (fun k:Site=>50-2*(t:ℤ)+100*vmask a k) w=(50-2*(t:ℝ))*totalW w+100*mass a w:=by
  have eq:(fun k:Site=>50-2*(t:ℤ)+100*vmask a k)=(fun k:Site=>(50-2*(t:ℤ))*C2Child30_HostPhysical29.one k+100*vmask a k):=by funext k;simp[C2Child30_HostPhysical29.one]
  rw[eq,lAdd,lScale,lScale,lvalOne,show lval (vmask a) w=mass a w from rfl];push_cast;rfl
 rw[show lval (vmask b) w=mass b w from rfl,l]
 push_cast
 change 0<(50-(t:ℝ))^2*(2*form mat u v)+(-2)*(2*mass b w*((50-2*(t:ℝ))*totalW w+100*mass a w))
 rw[um,vm]at z;nlinarith only[z]
lemma sitesRest(m l:ℕ):(sites (4095 ^^^ (m ||| l)):Finset Site)=C2Child30_ErdosPairedMatrix25.rest (sites m) (sites l):=by
 ext i;simp only[sites,C2Child30_ErdosPairedMatrix25.rest,mem_sdiff,mem_union,mem_filter,mem_univ,true_and,C2Child30_TwelvePackedC30.restBit]
 cases m.testBit i.val <;> cases l.testBit i.val <;> simp
lemma maskedSiteEq(s:ℕ):C2Child30_TwelveRawC30.masked s=C2Child30_H14Moment.masked mat (sites s):=by
 funext i j;unfold C2Child30_TwelveRawC30.masked C2Child30_H14Moment.masked sites
 simp only[mem_filter,mem_univ,true_and,Bool.and_eq_true]
lemma pairedCrossQ(m s:ℕ)(tv:Row)(w:Weights):
 qval (pairedCrossSym m s tv) w=2*qval (C2Child30_ErdosPairedMatrix25.cross mat (sites m) (sites s) tv) w:=by
 have e1:(fun i j:Site=> if m.testBit i.val && s.testBit j.val then (tv i)^2*mat i j else 0)=C2Child30_ErdosPairedMatrix25.cross mat (sites m) (sites s) tv:=by
  funext i j;unfold C2Child30_ErdosPairedMatrix25.cross sites;simp only[mem_filter,mem_univ,true_and,Bool.and_eq_true]
 have e2:(fun i j:Site=> if m.testBit j.val && s.testBit i.val then (tv j)^2*mat j i else 0)=fun i j=> C2Child30_ErdosPairedMatrix25.cross mat (sites m) (sites s) tv j i:=by
  funext i j;unfold C2Child30_ErdosPairedMatrix25.cross sites;simp only[mem_filter,mem_univ,true_and,Bool.and_eq_true]
 unfold pairedCrossSym;rw[valAdd,e1,e2,valSwap];ring
theorem pairedSound(w:Weights)(nn:∀i,0≤ w i)(bad:¬Sol mat w)(m l:ℕ)(t:Array Int)(im:Indep m)(hd:m&&&l=0):0< qval (pairedMat m l t) w:=by
 have comp:C2Child30_ErdosPairedMatrix25.Compatible mat (sites m) (sites l):=by
  refine ⟨?_,fun i hi j hj=> im i j (mem_filter.mp hi).2 (mem_filter.mp hj).2⟩
  apply disjoint_left.mpr;intro i hi hl
  have z:=congrArg (fun q:ℕ=> q.testBit i.val) hd
  rw[Nat.testBit_and,(mem_filter.mp hi).2,(mem_filter.mp hl).2,Nat.zero_testBit]at z;contradiction
 have nec:=C2Child30_ErdosPairedMatrix25.necessary mat symm matNonneg (sites m) (sites l) (row t) comp w nn bad
 have eq:qval (pairedMat m l t) w=qval (C2Child30_ErdosPairedMatrix25.margin mat (sites m) (sites l) (row t)) w:=by
  have e1:pairedMat m l t=fun i j=>(10000*(C2Child30_H14Moment.masked mat (sites l) i j+C2Child30_H14Moment.masked mat (C2Child30_ErdosPairedMatrix25.rest (sites m) (sites l)) i j)+(pairedCrossSym m l (row t) i j+pairedCrossSym m (4095 ^^^ (m ||| l)) (fun k=>100-row t k) i j))+(-400)*normMat 12 i j:=by
   funext i j;unfold pairedMat normMat;rw[maskedSiteEq l,maskedSiteEq (4095 ^^^ (m ||| l)),sitesRest m l];ring
  have e2:C2Child30_ErdosPairedMatrix25.margin mat (sites m) (sites l) (row t)=fun i j=>(10000*(C2Child30_H14Moment.masked mat (sites l) i j+C2Child30_H14Moment.masked mat (C2Child30_ErdosPairedMatrix25.rest (sites m) (sites l)) i j)+2*(C2Child30_ErdosPairedMatrix25.cross mat (sites m) (sites l) (row t) i j+C2Child30_ErdosPairedMatrix25.cross mat (sites m) (C2Child30_ErdosPairedMatrix25.rest (sites m) (sites l)) (fun k=>100-row t k) i j))+(-400)*normMat 12 i j:=by
   funext i j;unfold C2Child30_ErdosPairedMatrix25.margin;ring
  rw[e1,e2];simp only[valAdd,valScale,pairedCrossQ,sitesRest];push_cast;ring
 rw[eq];exact nec
theorem defectSound(w:Weights)(ec:EditCap w)(c:Array Nat):0< qval (defectMat c) w:=by
 have h:=ec (colOf c)
 have e:defectMat c=fun i j=>1000*(if defectLabel (colOf c) i j then (1:ℤ) else 0)+(-1)*normMat 12 i j:=by
  funext i j;unfold defectMat normMat;split <;> norm_num
 rw[e,valAdd,valScale,valScale,valNorm];push_cast;linarith only[h]
theorem cutSound(w:Weights)(cc:CutCap w)(m:ℕ):0< qval (cutMat m) w:=by
 have h:=cc (sites m)
 have e:cutMat m=fun i j=>50*(if adj i j=true∧(i∈(sites m:Finset Site)↔j∈(sites m:Finset Site)) then (1:ℤ) else 0)+(-3)*normMat 12 i j:=by
  funext i j;unfold cutMat sites normMat;simp only[mem_filter,mem_univ,true_and]
  cases adj i j <;> cases m.testBit i.val <;> cases m.testBit j.val <;> simp
 rw[e,valAdd,valScale,valScale,valNorm];push_cast;linarith only[h]
theorem atomTrimSound(w:Weights)(ac:AtomTrimCap w)(m:ℕ)(k:Site)(im:Indep m):0< qval (atomTrimMat m k) w:=by
 have hind:∀i∈(sites m:Finset Site),∀j∈(sites m:Finset Site),adj i j=false:=by
  intro i hi j hj
  have q:=im i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  unfold mat at q;cases h:adj i j <;> simp[h] at q ⊢
 have h:=ac (sites m) hind k
 dsimp only at h
 let y:Weights:=fun i=>(1-min 1 ((if i∈(sites m:Finset Site) then (1:ℝ) else 0)+(if i=k then (1/2:ℝ) else 0)))*w i
 have hy(i:Site):2*y i=(atomCoef m k i:ℝ)*w i:=by
  dsimp only[y];unfold atomCoef sites;simp only[mem_filter,mem_univ,true_and]
  by_cases hm:m.testBit i.val=true
  · simp only[hm,if_true];by_cases hk:i=k <;> simp[hk] <;> norm_num
  · simp only[hm];by_cases hk:i=k <;> simp[hk] <;> norm_num <;> ring
 have hsum:∑i:Site,(atomCoef m k i:ℝ)*w i=2*totalW y:=by
  unfold totalW;rw[Finset.mul_sum];apply sum_congr rfl;intro i _;exact (hy i).symm
 have hq1:qval (fun i j=> mat i j*(atomCoef m k i*atomCoef m k j)) w=4*qval mat y:=by
  have e:qval mat (fun i=>2*y i)=4*qval mat y:=by rw[scaleQ];ring
  rw[←e];unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  dsimp only;rw[hy i,hy j];push_cast;ring
 have hq2:qval (out (atomCoef m k) (atomCoef m k)) w=4*(totalW y)^2:=by
  rw[valOut];unfold lval;rw[hsum];ring
 have emat:atomTrimMat m k=fun i j=>25*(mat i j*(atomCoef m k i*atomCoef m k j))+(-4)*out (atomCoef m k) (atomCoef m k) i j:=by
  funext i j;unfold atomTrimMat out;ring
 rw[emat,valAdd,valScale,valScale,hq1,hq2];push_cast;linarith only[h]
theorem physicalSound(w:Weights)(nn:∀i,0≤ w i)(ec:EditCap w)(cc:CutCap w)(ac:AtomTrimCap w)(bad:¬Sol mat w)(S:List ℕ)(h:∀m∈S,TwelveSmallC30 w m)(p:Phys)(v:pvalid S p):0< qval (pmat p) w:=by
 cases p with
 | pivot m i=>
   obtain ⟨ni,lo,hi⟩:=v
   have l:=guardSound w nn S h m lo
   have u:=largeSound w nn S h (m|||2^i.val) hi;rw[pivotFull w m i ni]at u
   change 0< qval (C2Child30_TwelveRawC30.badPivot (m,i)) w
   rw[badPivotEq];exact pivotSound mat symm loop w nn bad _ _ (by simp[sites,ni]) l u
 | thin m=>
   have u:=largeSound w nn S h m v
   change 0< qval (C2Child30_TwelveRawC30.thin m) w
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
 | cut m=>
   exact cutSound w cc m
 | atomTrim m k=>
   exact atomTrimSound w ac m k v
end C2Child30_TwelvePhysicalC30

namespace C2Child30_TwelveContradictionC30
open Finset C2Child30_H14Moment C2Child30_HostPhysical29 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePackedC30 C2Child30_TwelvePhysicalC30 C2Child30_TwelveRawTermsC30
open C2Child30_TwelveRawC30 (Site Row mat)
def good(w:C2Child30_TwelvePhysicalC30.Weights)(B:List Row):Prop:=∀r∈B,0≤ lval r w
lemma get_good(w:C2Child30_TwelvePhysicalC30.Weights)(B:List Row)(h:good w B)(k:ℕ):0≤ lval (C2Child30_TwelveRawC30.get B k) w:=by
 by_cases hk:k< B.length
 · exact h _ (getMem B _ _ hk)
 · unfold C2Child30_TwelveRawC30.get;rw[List.getElem?_eq_none_iff.mpr (by omega)];simp[lval]
lemma sourceGood(w:C2Child30_TwelvePhysicalC30.Weights)(B sq:List Row)(ps:List Phys)(gb:good w B)(pp:∀p∈ps,0< qval (pmat p) w)(q:Term)(v:valid B sq ps q):0≤ qval (source B sq ps q.1 q.2.1 q.2.2.1) w:=by
 rcases v with ⟨z,a,b⟩|⟨z,a⟩|⟨z,a⟩
 · simp only[source,z,if_true,rawSym,valSym]
   exact mul_nonneg (mul_nonneg (by norm_num) (gb _ (getMem B _ _ a))) (gb _ (getMem B _ _ b))
 · simp only[source,z,Nat.one_ne_zero,if_false,if_true,rawSym,valSym];nlinarith only[sq_nonneg (lval (C2Child30_TwelveRawC30.get sq q.2.1) w)]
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
theorem contradiction(w:C2Child30_TwelvePhysicalC30.Weights)(nn:∀i,0≤ w i)(ec:EditCap w)(cc:CutCap w)(ac:AtomTrimCap w)(bad:¬Sol mat w)(S:List ℕ)(ss:∀m∈S,TwelveSmallC30 w m)
 (B sq:List Row)(ps:List Phys)(ts:List Term)(gb:good w B)(pv:∀p∈ps,pvalid S p)(bb:boundOK B sq ps ts)(h:signCheck B sq ps ts=true):False:=by
 have signs:=coeffSigns B sq ps ts bb h
 have pp:∀p∈ps,0< qval (pmat p) w:=fun p hp=> physicalSound w nn ec cc ac bad S ss p (pv p hp)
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
end C2Child30_TwelveContradictionC30

namespace C2Child30_TwelveContextC30
open Finset C2Child30_H14Moment C2Child30_HostPhysical29 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30 C2Child30_TwelveContradictionC30 C2Child30_TwelveRawTermsC30
open C2Child30_TwelveRawC30 (Site Row mat adj bit nbrMask)
def ord(i j:Site):Prop:=i=1∧j=2
instance(i j:Site):Decidable (ord i j):=by unfold ord;infer_instance
def Profile(w:Weights):Prop:=
 (∀i,0≤ w i)∧(∀i,5*w i≤ totalW w)∧(∀m:ℕ,Indep m→5*mass m w≤2*totalW w)∧
 (∀i j,ord i j→ w j≤ w i)∧EditCap w∧CutCap w∧AtomTrimCap w∧HallCap w∧0< w 0∧0< w 11
inductive Recipe where
 | nonneg (i:Site)
 | atom (i:Site)
 | alpha (m:ℕ)
 | order (i j:Site)
 | hall (m:ℕ)
 deriving DecidableEq
def recipe:Recipe→ Row
 | .nonneg i=> fun j=>100*bit (2^i.val) j
 | .atom i=> fun j=>20-100*bit (2^i.val) j
 | .alpha m=> fun j=>40-100*bit m j
 | .order i j=> fun k=>100*bit (2^i.val) k-100*bit (2^j.val) k
 | .hall m=> fun j=>100*bit (nbrMask m) j-92*bit m j-8
def recipeOK:Recipe→ Prop
 | .alpha m=> Indep m
 | .order i j=> ord i j
 | .hall m=> Indep m∧(m.testBit 0=true∨m.testBit 11=true)
 | _=> True
instance(r:Recipe):Decidable (recipeOK r):=by cases r <;> unfold recipeOK <;> infer_instance
def rootRecipe:List Recipe:=[.nonneg 0, .nonneg 1, .nonneg 2, .nonneg 3, .nonneg 4, .nonneg 5, .nonneg 6, .nonneg 7, .nonneg 8, .nonneg 9, .nonneg 10, .nonneg 11, .atom 0, .atom 1, .atom 2, .atom 3, .atom 4, .atom 5, .atom 6, .atom 7, .atom 8, .atom 9, .atom 10, .atom 11, .alpha 31, .alpha 43, .alpha 85, .alpha 163, .alpha 325, .alpha 417, .alpha 449, .alpha 538, .alpha 554, .alpha 674, .alpha 1052, .alpha 1108, .alpha 1348, .alpha 1560, .alpha 2464, .alpha 2496, .alpha 2720, .alpha 3392, .alpha 3584, .order 1 2, .hall 1, .hall 2048, .hall 31, .hall 43, .hall 85, .hall 163, .hall 325, .hall 417, .hall 449, .hall 2464, .hall 2496, .hall 2720, .hall 3392, .hall 3584]
def rootMasks:List ℕ:=[31, 43, 85, 163, 325, 417, 449, 538, 554, 674, 1052, 1108, 1348, 1560, 2464, 2496, 2720, 3392, 3584]
def rootRows:List Row:=rootRecipe.map recipe
lemma rootOK:∀r∈rootRecipe,recipeOK r:=by decide +kernel
lemma rootInd:∀m∈rootMasks,Indep m:=by decide +kernel
lemma massOne(w:Weights)(i:Site):mass (2^i.val) w=w i:=by
 have e:sites (2^i.val)={i}:=by ext j;simp [sites,Nat.testBit_two_pow,Fin.ext_iff,eq_comm]
 rw[massEq,e,sum_singleton]
lemma valBit(w:Weights)(m:ℕ):lval (bit m) w=mass m w:=by rw[bitEq];rfl
lemma valAff(w:Weights)(c t:ℤ)(m:ℕ):lval (fun i=> c+t*bit m i) w=(c:ℝ)*totalW w+(t:ℝ)*mass m w:=by
 have e:(fun i:Site=> c+t*bit m i)=(fun i:Site=> c*C2Child30_HostPhysical29.one i+t*bit m i):=by funext i;simp[C2Child30_HostPhysical29.one]
 rw[e,lAdd,lScale,lScale,lvalOne,valBit]
lemma valDiff(w:Weights)(c:ℤ)(a b:ℕ):lval (fun i=> c*bit a i-c*bit b i) w=(c:ℝ)*(mass a w-mass b w):=by
 have e:(fun i:Site=> c*bit a i-c*bit b i)=(fun i:Site=> c*bit a i+(-c)*bit b i):=by funext i;ring
 rw[e,lAdd,lScale,lScale,valBit,valBit];push_cast;ring
theorem recipeSound(w:Weights)(h:Profile w)(r:Recipe)(v:recipeOK r):0≤ lval (recipe r) w:=by
 obtain ⟨nn,atom,alpha,order,_,_,_,hall,hw0,hw11⟩:=h
 cases r with
 | nonneg i=> simp only[recipe,lScale,valBit,massOne];positivity [nn i]
 | atom i=>
   have e:(fun j:Site=>20-100*bit (2^i.val) j)=(fun j:Site=>20+(-100)*bit (2^i.val) j):=by funext j;ring
   rw[recipe,e,valAff,massOne];norm_num;linarith only[atom i]
 | alpha m=>
   have e:(fun j:Site=>40-100*bit m j)=(fun j:Site=>40+(-100)*bit m j):=by funext j;ring
   rw[recipe,e,valAff];norm_num;linarith only[alpha m v]
 | order i j=> simp only[recipe,valDiff,massOne];norm_num;linarith only[order i j v]
 | hall m=>
   obtain ⟨im,hbit⟩:=v
   have hind:∀i∈(sites m:Finset Site),∀j∈(sites m:Finset Site),adj i j=false:=by
    intro i hi j hj;have q:=im i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
    unfold mat at q;cases h:adj i j <;> simp[h] at q ⊢
   have hpos:0<∑i∈(sites m:Finset Site),w i:=by
    rcases hbit with hb|hb
    · have hmem:(0:Site)∈(sites m:Finset Site):=mem_filter.mpr ⟨mem_univ _,hb⟩
      exact lt_of_lt_of_le hw0 (single_le_sum (fun i _=> nn i) hmem)
    · have hmem:(11:Site)∈(sites m:Finset Site):=mem_filter.mpr ⟨mem_univ _,hb⟩
      exact lt_of_lt_of_le hw11 (single_le_sum (fun i _=> nn i) hmem)
   have hg:=hall (sites m) hind hpos
   rw[←sitesNbrMask m,←massEq (nbrMask m) w,←massEq m w]at hg
   have e:(fun j:Site=>100*bit (nbrMask m) j-92*bit m j-8)=(fun j:Site=>100*bit (nbrMask m) j+((-92)*bit m j+(-8)*C2Child30_HostPhysical29.one j)):=by
    funext j;simp[C2Child30_HostPhysical29.one];ring
   rw[recipe,e,lAdd,lAdd,lScale,lScale,lScale,valBit,valBit,lvalOne];push_cast;linarith only[hg]
def smallRow(m:ℕ):Row:=fun i=>50-100*bit m i
lemma smallGood(w:Weights)(m:ℕ)(h:TwelveSmallC30 w m):0≤ lval (smallRow m) w:=by
 have e:(fun j:Site=>50-100*bit m j)=(fun j:Site=>50+(-100)*bit m j):=by funext j;ring
 unfold TwelveSmallC30 at h;unfold smallRow;rw[e,valAff];norm_num;linarith
def rows(path:List ℕ):List Row:=rootRows++path.map smallRow
def masks(path:List ℕ):List ℕ:=rootMasks++path
def PathSmall(w:Weights)(path:List ℕ):Prop:=∀m∈path,TwelveSmallC30 w m
lemma rowsGood(w:Weights)(pr:Profile w)(path:List ℕ)(h:PathSmall w path):good w (rows path):=by
 intro r hr
 rcases List.mem_append.mp hr with hroot|hpath
 · obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hroot
   exact recipeSound w pr s (rootOK s hs)
 · obtain ⟨m,hm,rfl⟩:=List.mem_map.mp hpath
   exact smallGood w m (h m hm)
lemma masksGood(w:Weights)(pr:Profile w)(path:List ℕ)(h:PathSmall w path):∀m∈masks path,TwelveSmallC30 w m:=by
 intro m hm;rcases List.mem_append.mp hm with hm|hm
 · have q:=pr.2.2.1 m (rootInd m hm);have tn:0≤ totalW w:=sum_nonneg (fun i _=> pr.1 i);unfold TwelveSmallC30;linarith
 · exact h m hm
lemma branch(w:Weights)(m:ℕ):TwelveSmallC30 w m∨TwelveSmallC30 w (cpl m):=by
 by_cases h:TwelveSmallC30 w m
 · exact Or.inl h
 · right;unfold TwelveSmallC30 at h ⊢;rw[massCompl];linarith
lemma addPath(w:Weights)(path:List ℕ)(h:PathSmall w path)(m:ℕ)(s:TwelveSmallC30 w m):PathSmall w (path++[m]):=by
 intro j hj;rcases List.mem_append.mp hj with q|q
 · exact h j q
 · simpa only[List.mem_singleton.mp q]using s
def restrictRows(path:List ℕ)(ix:List ℕ):List Row:=ix.map (C2Child30_TwelveRawC30.get (rows path))
set_option maxHeartbeats 1500000 in
theorem leaf(w:Weights)(pr:Profile w)(bad:¬Sol mat w)(path:List ℕ)(h:PathSmall w path)
 (ix:List ℕ)(sq:List Row)(ps:List Phys)(ts:List Term)
 (pv:∀p∈ps,pvalid (masks path) p)(bb:boundOK (restrictRows path ix) sq ps ts)(num:signCheck (restrictRows path ix) sq ps ts=true):False:=by
 have gb:good w (restrictRows path ix):=by
  intro r hr;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hr
  exact get_good w _ (rowsGood w pr path h) i
 exact contradiction w pr.1 pr.2.2.2.2.1 pr.2.2.2.2.2.1 pr.2.2.2.2.2.2.1 bad _ (masksGood w pr path h) _ sq ps ts gb pv bb num
end C2Child30_TwelveContextC30

namespace C2Child30_GramBitLanes30
open C2Child30_ErdosGramLanes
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
end C2Child30_GramBitLanes30

namespace C2Child30_GramBitHadamard30
open C2Child30_ErdosGramLanes C2Child30_GramBitLanes30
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
end C2Child30_GramBitHadamard30

namespace C2Child30_TwelveFastC30
open C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawTermsC30 C2Child30_TwelvePackedC30
open C2Child30_H14Moment hiding masked nbrMask
open C2Child30_TwelveRawC30 (Site Row Mat Code mat row radix pad matFast vec codeSym one bit masked nbr nbrMask adj gRow thin badPivot encFast)
open C2Child30_ErdosGramLanes C2Child30_GramBitLanes30 C2Child30_GramBitHadamard30

def topMask:Nat:=0x800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000
def adjCode:Int:=0x100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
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
 | .hall m=> sub (sub (scale 100 (maskVec (nbrMask m))) (scale 92 (maskVec m))) (scale 8 oneVec)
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
 unfold C2Child30_TwelveRawC30.get;rw[List.getElem?_map];cases h:(rows path)[k]? <;> simp [h,vec,encFast]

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
lemma crossSymCodeEq(a b:Nat):crossSymCode a b=encMat radix (fun i j=> mat i j*C2Child30_TwelveRawC30.sym (bit a) (bit b) i j):=by
 unfold crossSymCode;rw[outerCodeEq,outerCodeEq,←matAdd];congr 1;funext i j;unfold C2Child30_TwelveRawC30.sym;ring
def crossCode(a b:Nat):Int:=crossSymCode a b-maskedFast (a&&&b)
lemma crossCodeEq(a b:Nat):crossCode a b=encMat radix (cross a b):=by
 unfold crossCode;rw[crossSymCodeEq,maskedFastEq,matEq,maskedEq]
 have e:cross a b=fun i j=> mat i j*C2Child30_TwelveRawC30.sym (bit a) (bit b) i j+(-1)*(mat i j*(bit (a&&&b) i*bit (a&&&b) j)):=by
  funext i j;unfold cross C2Child30_TwelveRawC30.sym bit;rw[Nat.testBit_and,Nat.testBit_and]
  cases a.testBit i.val <;> cases a.testBit j.val <;> cases b.testBit i.val <;> cases b.testBit j.val <;> simp
  ring
 rw[e,matAdd,matMul];ring
def nbrVec(m:Nat)(j:Site):Code:=maskVec (m&&&gRow j)
lemma nbrVecEq(m:Nat)(j:Site):nbrVec m j=vec (nbr m j):=by unfold nbrVec;rw[maskVecEq,nbrEq]
def pivotFast(m:Nat)(j:Site):Int:=25*(2*maskedFast m+codeSym oneVec (nbrVec m j)-2*codeSym (maskVec m) (nbrVec m j))-2*onesCode
lemma pivotFastEq(m:Nat)(j:Site):pivotFast m j=matFast (badPivot (m,j)):=by
 unfold pivotFast;rw[maskedFastEq,oneVecEq,nbrVecEq,maskVecEq,onesCodeEq,matEq,matEq,matEq,symCodeEq,symCodeEq]
 have e:badPivot (m,j)=fun a b=>25*(2*masked m a b+C2Child30_H14Moment.sym one (nbr m j) a b+(-2)*C2Child30_H14Moment.sym (bit m) (nbr m j) a b)+(-2)*1:=by
  funext a b;unfold badPivot C2Child30_H14Moment.sym C2Child30_TwelveRawC30.sym;ring
 rw[e,matAdd,matMul,matAdd,matAdd,matMul,matMul,matMul];ring
def thinFast(m:Nat):Int:=25*maskedFast m-2*codeSym (maskVec m) (maskVec m)
lemma thinFastEq(m:Nat):thinFast m=matFast (thin m):=by
 unfold thinFast;rw[maskedFastEq,maskVecEq,matEq,matEq,symCodeEq]
 have e:thin m=fun i j=>25*masked m i j+(-2)*C2Child30_H14Moment.sym (bit m) (bit m) i j:=by funext i j;unfold thin C2Child30_H14Moment.sym C2Child30_TwelveRawC30.sym;ring
 rw[e,matAdd,matMul,matMul];ring
def tangentCode(a b t:Nat):Int:=(50-(t:Int))^2*crossCode a b-2*codeSym (maskVec b) (add (scale (50-2*(t:Int)) oneVec) (scale 100 (maskVec a)))
lemma tangentCodeEq(a b t:Nat):tangentCode a b t=matFast (tangentMat a b t):=by
 unfold tangentCode;rw[crossCodeEq,maskVecEq,maskVecEq,←constVec,←vecScale,←vecAdd,symCodeEq,matEq]
 have e:tangentMat a b t=fun i j=>(50-(t:Int))^2*cross a b i j+(-2)*C2Child30_H14Moment.sym (bit b) (fun q=>50-2*(t:Int)+100*bit a q) i j:=by funext i j;unfold tangentMat C2Child30_TwelveRawC30.sym C2Child30_H14Moment.sym;ring
 rw[e,matAdd,matMul,matMul];ring
def cutFast(m:Nat):Int:=50*(maskedFast m+maskedFast (cpl m))-3*onesCode
lemma cutFastEq(m:Nat):cutFast m=matFast (cutMat m):=by
 unfold cutFast;rw[maskedFastEq,maskedFastEq,onesCodeEq,matEq,matEq,matEq,matEq]
 have e:cutMat m=fun i j=>50*(masked m i j+masked (cpl m) i j)+(-3)*1:=by
  funext i j;unfold cutMat masked mat;rw[cplBit,cplBit]
  cases adj i j <;> cases m.testBit i.val <;> cases m.testBit j.val <;> rfl
 rw[e,matAdd,matMul,matMul,matAdd];ring
def pCross:Phys→ Int
 | .pivot m j=> pivotFast m j
 | .thin m=> thinFast m
 | .tangent a b t=> tangentCode a b t
 | .cut m=> cutFast m
 | p=> matFast (pmat p)
lemma pCrossEq(p:Phys):pCross p=matFast (pmat p):=by
 cases p <;> simp only[pCross,pmat,pivotFastEq,thinFastEq,tangentCodeEq,cutFastEq]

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
 | .cut _=> True
 | .atomTrim m _=> indFast m
instance(S:List Nat)(p:Phys)(a b:Nat):Decidable (speedWitness S p a b):=by cases p <;> unfold speedWitness <;> infer_instance
lemma speedWitnessSound(S:List Nat)(p:Phys)(a b:Nat)(h:speedWitness S p a b):pvalid S p:=by
 cases p with
 | pivot m i=> exact ⟨h.1,guardAtSound _ _ _ h.2.1,guardAtSound _ _ _ h.2.2⟩
 | thin m=> exact guardAtSound _ _ _ h
 | tangent m n t=> exact ⟨indFastSound _ h.1,indFastSound _ h.2.1,disjointFast _ _ h.2.2.1,h.2.2.2.1,guardAtSound _ _ _ h.2.2.2.2⟩
 | paired m l t=> exact ⟨indFastSound _ h.1,h.2.1,h.2.2⟩
 | defect _=> trivial
 | cut _=> trivial
 | atomTrim m _=> exact indFastSound _ h
lemma physicalOK(S:List Nat)(p:Phys)(h:pvalid S p):physOK p:=by
 cases p with
 | pivot m i=> trivial
 | thin m=> trivial
 | tangent a b t=> exact h.2.2.2.1
 | paired m l t=> exact ⟨h.2.1,h.2.2⟩
 | defect _=> trivial
 | cut _=> trivial
 | atomTrim _ _=> trivial
lemma recipeBound(r:Recipe):rowOK (recipe r):=by
 intro i;cases r with
 | nonneg j=> have a:=bitBound (2^j.val) i;simp only[recipe];constructor <;> linarith only[a.1,a.2]
 | atom j=> have a:=bitBound (2^j.val) i;simp only[recipe];constructor <;> linarith only[a.1,a.2]
 | alpha m=> have a:=bitBound m i;simp only[recipe];constructor <;> linarith only[a.1,a.2]
 | order j k=> have a:=bitBound (2^j.val) i;have b:=bitBound (2^k.val) i;simp only[recipe];constructor <;> linarith only[a.1,a.2,b.1,b.2]
 | hall m=> have a:=bitBound (nbrMask m) i;have b:=bitBound m i;simp only[recipe];constructor <;> linarith only[a.1,a.2,b.1,b.2]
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
 · unfold C2Child30_TwelveRawC30.get;rw[List.getElem?_eq_none_iff.mpr (by omega)];intro i;norm_num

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
end C2Child30_TwelveFastC30

namespace C2Child30_Chunk_0
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 3626, 1567]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[11,14,16,18,19,20,21,22,26,29,30,31,35,39,45,46,47,50,51,53,57,58,59,60],sq:=[],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 2464 6,14,21),(.pivot 2496 5,15,21)],ts:=[228887040,54276099,43287555,54276102,228867081,149454345,54276108,26772492,54276111,71577618,29899794,71577621,29899797,43275288,53500440,5529624,14969880,68448792,84183579,15751710,70026273,70026276,14974503,25984557,36996141,14189616,14189619,36996150,88114233,25984572,51151932,64519743,114854469,12899057666,78643200005,28921036808,62621220875]})
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_0

namespace C2Child30_Chunk_1
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 3626, 2528, 4000]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[12,17,23,24,25,26,29,30,37,42,45,46,47,48,49,50,51,57,58,59,60,61],sq:=[],ps:=[(.pivot 31 6,0,22),(.pivot 417 11,5,19),(.pivot 2528 0,21,19)],ts:=[54269952,95169024,97548288,814083,194279430,17306121,304355337,11040777,228883980,136846863,65283087,136868367,28342287,447512079,76316178,3162645,71585301,40919061,7104021,47218197,28339224,11040795,76313118,20474913,36203556,14183463,14969898,14969901,14183472,99119664,56650803,28340787,299662911,78643200002,20515651589,44450709512]})
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_1

namespace C2Child30_Chunk_2
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 3626, 2528, 95, 3220]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 3880 (.leaf {ix:=[2,3,5,6,10,12,20,22,24,25,26,27,28,29,30,31,34,37,38,39,40,41,42,43,46,52,58,59,60,61,62,63],sq:=[#[-30,86,86,-68,-100,29,-52,43,65,28,54,-74],#[-22,-18,-18,-100,-20,-31,74,-32,5,-10,56,44],#[38,53,-48,4,-77,-1,-28,75,2,49,59,-100],#[8,-90,13,89,-66,-37,100,82,-38,47,-47,33],#[-100,71,-40,-53,-14,4,9,66,-62,13,7,84],#[-7,-72,6,-100,10,29,37,-9,-19,57,27,-29]],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 2528 0,21,19),(.pivot 95 7,22,24),(.pivot 87 7,22,24),(.paired 1348 27 #[50,50,100,50,50,50,61,50,45,50,43,50],0,0),(.cut 423,0,0),(.pivot 1566 0,19,21)],ts:=[1888244736,696027648,149468160,37756419,7879683,325616643,537174531,920957955,351550470,718029318,649625094,335847942,1042065414,1956684297,438088716,2224049679,1205640207,204519951,541105170,498645525,869806104,3380891160,342125592,1990499352,236763675,376736286,220248606,325613601,1701886497,1047567396,1794671655,476599338,59794986,1038907434,741639210,1355854890,4211391018,1978704429,283155504,2194971699,142376505,496280121,169915449,224165436,297306684,1090822716,95990844,902859327,521450559,1425848895,2573245506,1127000130,368876613,15770181,533245509,552122949,650419272,132947019,489993294,2224862289,4366318161,129807444,1193063511,154927105,66846724,611057671,172228618,3145741,420741136,547584737282,56439078917,768601227272,516848615435,786432000014,4168876049,1982595092,79474458647]}) (.split 3610 (.leaf {ix:=[1,2,3,6,7,10,12,17,20,21,22,24,25,26,27,28,29,30,31,35,36,37,38,39,40,41,42,43,50,51,52,57,58,59,60,61,62,63,64],sq:=[#[-6,87,11,-100,40,40,-41,-23,15,-24,27,-34],#[53,-3,-50,18,-28,-28,-9,28,18,2,100,-76]],ps:=[(.pivot 417 11,5,19),(.pivot 2528 0,21,19),(.pivot 215 8,24,20),(.thin 485,25,0),(.pivot 213 8,24,20),(.paired 1348 27 #[50,50,100,50,50,50,68,50,33,50,46,50],0,0)],ts:=[28336128,44061699,25976835,110141955,109370883,125101059,136069638,110906886,217105929,35406348,304390668,45669900,46456335,355491858,11043858,44089362,82616853,127460373,115656216,5554203,51953694,88883745,3165729,52720161,239910945,11854884,100687911,43282983,70026279,9475623,10265127,199812135,40166442,97551405,18912813,7890480,59033136,83398707,3987507,23642166,27582006,28369977,23643708,7905855,27574335,62965314,155752005,153404997,11046984,28350024,22061640,44877384,35444808,15000648,49586763,15782475,261931086,35440206,102288465,24428628,32294487,18137178,12632157,107790432,162055779,148692582,281601126,30729327,51118081,40894468,78643200002,69047943173,38695600136,66865594379,47374663694,95158289]}) (.split 543 (.leaf {ix:=[2,3,5,6,7,12,17,20,21,24,26,29,30,32,34,35,37,38,39,41,42,43,46,51,53,57,58,59,60,61,62,63,64,65],sq:=[#[-94,88,29,-35,100,63,-41,-3,32,-68,-63,39],#[-41,-7,-69,100,32,-38,94,100,-82,-32,-54,64],#[94,71,-82,62,20,37,-56,27,1,-48,-19,-100]],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 1630 0,19,14),(.pivot 1630 11,19,5),(.pivot 2528 0,21,19),(.pivot 2528 10,21,26),(.pivot 215 8,24,20),(.pivot 485 11,25,19),(.pivot 213 8,24,20),(.pivot 453 4,25,20),(.pivot 481 11,25,19),(.pivot 3624 8,20,24),(.paired 1348 27 #[50,50,100,50,50,50,81,50,37,50,44,50],0,0)],ts:=[903628800,1247311872,1366866432,2598385155,489176067,331921923,1661770758,316159497,140786697,1546165257,589865481,430997004,656716812,957104655,520668690,712548885,1484825112,1548498459,1257521691,612659739,596934171,1962974235,707839515,1080582174,87323166,294942750,501794334,419971617,453795873,1683783201,959465508,587506215,868262442,384615981,221798448,121929264,382245936,769172016,727497267,611894835,9484854,375157305,1392803385,1576836153,116439609,1001177145,318537279,308321343,284729919,518300226,42508869,1140367944,229679691,1509203022,1603581006,2392376910,2548085844,1487193684,94418007,111721053,975226464,215482369,77070340,60555271,123975499778,309982396421,27662745608,252724641803,159270567950,563011387409,355936763924,133800394775,87707615258,250634305565,786432000032,111992635427,1900806182]}) (.split 287 (.leaf {ix:=[2,3,4,5,7,10,12,21,24,26,27,29,30,31,37,38,39,40,41,42,43,58,59,60,62,63,64,65,66],sq:=[#[-100,91,46,-76,54,18,-1,-19,52,-39,-43,80],#[43,90,-84,-35,19,-52,32,58,-100,-26,-27,18]],ps:=[(.pivot 1630 0,19,14),(.pivot 3626 4,20,25),(.pivot 2528 0,21,19),(.pivot 215 8,24,20),(.pivot 485 4,25,20),(.pivot 485 11,25,19),(.pivot 3552 9,26,0),(.pivot 1566 0,19,21),(.pivot 481 11,25,19),(.pivot 3488 9,26,22),(.pivot 3624 8,20,24),(.paired 449 30 #[100,50,50,50,50,50,73,42,48,50,50,50],0,0)],ts:=[324040704,213935619,132157443,732206595,322470918,2261024265,791970825,3087573513,1421094924,164385804,952406028,83374095,464022546,423121941,1245742101,191116824,1029462552,2190239256,2323152408,364161048,662988315,125085723,766797342,2286200862,216285729,77878305,430990881,145520673,848593953,229671972,22828071,852518442,1072725546,683443242,478193706,13400109,2331804717,14979117,516716592,146317872,1520985651,783318579,1053852723,1775804979,647262774,600078390,82612278,1705803321,1135641660,994093116,662208063,2368767039,1198559295,266643519,1059357762,1292937282,283152453,40148040,171483720,553691208,481339467,1001171025,548143105,717225988,84181254146,5582880773,127498715144,329461530635,293774032910,92653486097,33273151508,307209437207,786432000026,282071924765,348655976480,1989672995]}) (.split 1405 (.leaf {ix:=[4,5,13,14,15,18,19,20,21,23,24,27,28,30,31,33,34,36,37,38,39,40,41,42,43,46,47,50,51,52,53,57,58,59,62,63,65,66,67],sq:=[],ps:=[(.pivot 31 8,0,27),(.pivot 31 9,0,26),(.pivot 674 11,9,28),(.pivot 2464 0,14,19),(.pivot 2720 1,16,28),(.pivot 1630 0,19,14),(.pivot 2528 0,21,19),(.pivot 95 9,22,26),(.pivot 215 8,24,20),(.pivot 485 11,25,19),(.pivot 3552 0,26,19),(.pivot 3552 9,26,0)],ts:=[6553893567744000,573436362013810179,288603887735159814,212716317013195785,138044580003072009,336147433748751372,19844091995022354,39597718993125909,43190939220466197,39597718993135125,24458837750728728,157725380554280472,34564108015667736,40841608094072856,383812384755562011,498084277345351707,1514017716537687579,336057962990681118,454608686816481822,53980151087649825,70098226388166180,121457283082260516,133031671111907367,383580240561094698,28938120393183786,59187595220934186,507052302142588461,447154396732638768,512764475678450736,482365554775082547,47426257519936566,2709519071212089,9333681420271161,362659070940841020,170065539819952188,424344649243614780,427355001355012674,11589973652322882,27733408176193602,318014579948964930,2530629396782658,36671288512645701,329600089473466437,365598096966606405,5900589033120843,71939981338265166,163271882381780049,319131100604057172,43119092819616852,130891845461664855,112336534084044378,130048224618137181,283895945605997661,199649292460228608002,248953777319156121605,142157429051542732808,4033395274914201611,333378711118990540814,62339029058086502417,184393275509676441620,541903814236569623,103571513747177472026,67230796608228556829,166155811125460992032,15724474794403430435]}) (.split 2073 (.split 1787 (.leaf {ix:=[3,6,12,15,16,17,19,20,21,24,27,28,31,34,35,36,37,38,39,41,43,44,45,47,48,49,51,52,53,54,55,56,57,58,59,62,67,69],sq:=[],ps:=[(.defect #[0,2,0,0,2,0,0,0,3,4,0,1],0,0)],ts:=[310649856,3996655107,198998022,5295060489,2131247625,6282834441,5369809929,5478342153,280770060,1863860748,5062291980,913863183,1837906965,3860608536,226515480,468748827,5877043227,1070373915,553694235,5554203,791958561,3745026081,1048352289,966564897,1101046305,597737505,3550766628,438882852,2345197092,321679911,3616851495,2375841840,1894571568,1477738035,2826470451,4431579699,4164194355,3782779443,2544927798,3063975990,1742771766,537166905,674795577,159687225,534031929,9087254076,10745840700,1241045055,712558149,189582405,189585477,3207913029,2555168328,2986134600,6072884808,892652619,477419595,1222952526,865127502,136894542,1908721233,3210272337,638638164,3240156756,1417201242,179361882,1603591770,254860893,672450144,1296096864,78643200002]}) (.split 2580 (.leaf {ix:=[2,3,5,6,7,16,21,24,28,29,31,38,39,40,41,42,43,58,59,62,63,64,65,66,68,70],sq:=[#[-87,22,-61,17,100,17,-10,66,8,9,-59,11],#[-93,64,-100,45,77,-25,-3,97,-15,-7,-62,47],#[30,-6,-53,22,15,49,-89,14,23,42,-11,-100],#[-69,70,36,72,57,-67,-16,-100,21,25,70,-44],#[-62,33,-100,32,78,-10,-19,54,1,2,-15,4],#[49,-17,-3,-20,-3,34,-55,51,7,54,-70,-100]],ps:=[(.pivot 1630 11,19,5),(.pivot 95 8,22,27),(.pivot 95 9,22,26),(.pivot 215 8,24,20),(.pivot 485 11,25,19),(.pivot 3552 9,26,0),(.pivot 1566 0,19,21),(.pivot 3744 8,27,22),(.pivot 1566 11,19,25),(.pivot 481 11,25,19),(.tangent 31 448 40,20,0),(.tangent 31 672 40,17,0),(.pivot 3488 9,26,22),(.defect #[3,0,3,0,0,4,3,4,1,2,4,4],0,0)],ts:=[115666873344,255157086723,113333515779,188763357699,372991346691,339645058563,138164333571,5516070915,366548107782,90555310086,364951661574,187117369350,450646015494,121558828038,280070469129,626844519945,268118286345,409786149897,270339967497,84627174924,77783655948,81926582796,15891459087,373690501650,1079730252309,202942723605,327802176021,692664159765,2527966815765,84880419861,1147710242325,819966280725,301837346328,634556281368,320931133464,814550909976,411846597147,817735167003,305750644251,1025273783838,2600169925662,1273924710942,295038646302,954354141726,1213853101089,304378306602,1458530182698,607515608106,204001271853,2108042798637,1263516288045,975218182701,229653911091,300692304438,26862191670,117543310908,320824186434,109470547969,1143472132,85939716103,395985027082,1132311871501,519782006800,80499769344002,214238365483013,57300349353992,455218298891,786432000000014,244744677752849,99139349643284,366616123539479,38047153913882,27681277870109,7144209383456,30543211659299,26780364177446,537056772137]}) (.leaf {ix:=[3,6,16,20,21,23,24,26,28,29,31,32,33,37,38,40,41,42,43,58,59,61,62,63,66,67,70],sq:=[],ps:=[(.pivot 31 9,0,26),(.pivot 1630 0,19,14),(.pivot 95 8,22,27),(.pivot 485 4,25,20),(.pivot 485 11,25,19),(.pivot 3552 0,26,19),(.pivot 3552 9,26,0),(.pivot 3808 8,27,0)],ts:=[62157232128,6897020928,11775270912,53157315075,10241719302,9333396489,13186914825,16729797129,16729807881,5751195660,8988940812,71048653836,7356315660,27481116684,54062521356,6694935567,4254609426,3599516178,48489067026,616593426,24907906578,537957906,2540215314,1876451349,3663226392,3218893848,23392449048,13400088,3691545624,8035015704,8432146971,36612357150,13599791646,33647522334,3678177822,71080906782,11379711006,11237351463,28333098,17577564714,3678173226,537950253,4216100397,40227594288,45948891696,27565264944,537947187,43813728819,39695978547,6956817459,9350991052802,3025403904005,11687637811208,5315179315211,10014582374414,8790736896017,5173149696020,11148617318423]}))) (.leaf {ix:=[3,5,6,7,12,16,20,21,23,24,25,26,28,29,30,31,32,37,38,39,40,41,42,43,58,59,61,62,63,64,65,66,68],sq:=[],ps:=[(.pivot 31 9,0,26),(.pivot 1630 0,19,14),(.pivot 3626 4,20,25),(.pivot 95 8,22,27),(.pivot 485 4,25,20),(.pivot 485 11,25,19),(.pivot 3552 0,26,19),(.pivot 3552 9,26,0),(.pivot 3808 8,27,0)],ts:=[11173655040,11173662723,22361422854,54296862726,146189882886,11173659657,41335670796,2854771215,69087284754,54933087762,14695299090,32564614674,69087312402,91448721426,121311874581,51004879893,186382072341,2872098837,26043531288,247555442715,4157116443,21869139483,46894980123,21184954395,4142956065,43786200612,20364690468,63238605348,10695516708,114865520676,87791007783,11173655082,29447182893,2854777389,29852989485,147463901229,7840770093,100443142701,26504363571,98964633654,4621112886,4142956089,17726215740,17852055612,196320198207,14154240063,101842205247,213259948098,4142962242,86660132418,167416478274,460898370,61171354828802,11013822873605,2234725171208,40992925286411,17459734118414,33323954995217,40923090124820,1524419788823,39145753804826]})))))))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_2

namespace C2Child30_Chunk_3
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 3626, 2528, 95, 875]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 191 (.leaf {ix:=[3,5,6,12,13,19,22,23,24,27,29,30,31,37,38,39,40,41,42,43,58,59,62,63],sq:=[],ps:=[(.pivot 3392 9,17,24),(.pivot 1630 11,19,5),(.pivot 2528 0,21,19),(.pivot 191 9,24,17),(.paired 1348 27 #[50,50,100,50,50,50,66,50,45,50,29,50],0,0),(.atomTrim 31 9,0,0)],ts:=[706223616,577251840,622867971,2049466371,2191812099,1112045571,1532791299,2631416838,456946182,1559525382,1414823430,619742214,3028584966,1205615625,61358601,159665673,149451276,680297487,571765266,276071442,245380632,1366834200,677134872,390094872,1282696728,269775384,4250695704,493126680,1929939480,326398491,379094043,261115422,426273822,167539230,3502798878,609518622,445923873,534793761,612662820,1064070183,461666343,138447399,1587832362,222587946,51933738,404258346,449086506,174612525,727475757,59011629,865099824,2842200624,563900979,237533235,585925683,35418678,1661761590,1261470774,20482614,136871481,2430892092,233604159,541100610,538676822018,227159310341,786432000008,100051451915,4326948878,17697865745]}) (.split 3752 (.leaf {ix:=[2,3,5,6,12,16,19,21,24,26,27,28,29,30,33,34,35,36,37,38,40,41,42,43,52,58,59,62,63,64],sq:=[#[77,-50,-12,0,-26,16,-34,-39,25,15,89,-100],#[-38,55,100,0,-61,54,-58,-46,40,-31,33,28],#[45,24,40,0,57,16,-100,25,-96,-5,-38,-29],#[-22,-100,67,0,40,-40,-3,33,4,-64,36,20]],ps:=[(.pivot 417 11,5,19),(.pivot 1630 0,19,14),(.pivot 1630 11,19,5),(.pivot 2528 0,21,19),(.pivot 95 8,22,25),(.pivot 3752 8,25,22),(.paired 674 29 #[50,100,50,50,50,61,50,50,50,38,50,50],0,0),(.paired 1348 27 #[50,50,100,50,50,50,75,50,28,50,44,50],0,0)],ts:=[95980032,119579136,35400195,38555139,128209923,123500547,102273027,75535875,25207299,10268163,6299142,51929094,84976134,17315337,125058057,106206729,106208265,203727369,33835020,133705743,34641426,298102293,257181720,176189976,522229272,82603038,46430238,66101790,50376225,33050148,88114212,113281572,25996836,42511911,92837418,10265130,1611309,274507824,2403888,14200371,18906678,18909750,158111286,79469622,24411705,138445881,25205817,43296825,89697849,74743356,30710844,60599868,3181119,140809794,99915333,26778693,3976773,61380171,14197326,7119441,3976785,58982401,43253764,33030151,3932170,53511192578,7858814981,15472263176,78643200011,58830618638,3796107281,654311444,294912023]}) (.split 1272 (.split 3164 (.leaf {ix:=[2,3,5,6,19,22,24,27,29,30,33,37,38,39,40,41,42,43,58,59,62,63,64,65,66],sq:=[#[-59,62,49,39,-100,-26,68,53,26,-37,-22,60],#[-12,44,91,-24,99,28,-63,-33,-34,-67,-100,100],#[-4,-20,-10,-100,16,-43,49,23,-4,-9,-6,15]],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 1630 11,19,5),(.pivot 2528 0,21,19),(.pivot 343 7,25,20),(.paired 674 29 #[50,100,50,50,50,50,50,49,50,35,50,50],0,0),(.atomTrim 31 10,0,0),(.thin 931,27,0),(.tangent 2720 1280 40,22,0),(.paired 1348 27 #[50,50,100,50,50,50,79,50,37,50,45,50],0,0)],ts:=[1598976,428611587,1531210755,272126982,74734086,313815558,314603526,559188486,415272966,622078473,60567561,328745481,1949591049,1762421769,1968468489,1833203721,240683529,11817996,158880783,1058568207,2259431442,386950674,4215303186,199789074,314585109,739262997,135284757,136074261,88892949,70023189,961840149,243810840,98325528,2099798040,913073688,955536411,67657755,282350622,232805409,1075080225,37773348,379875876,254054439,342908970,573336618,1406956074,1108108845,384602157,900492336,191132208,96763440,638618160,628386867,893420595,445155891,1384148022,154169910,299667510,44069433,96763449,379095612,1068011583,337416258,176160769,354680836,784859143,158835671042,8574468101,292285317128,786432000011,395338579982,6431440913,11097341972,114795479063,45557219354,389283869]}) (.leaf {ix:=[3,5,6,8,16,19,20,22,24,26,27,29,31,32,33,34,35,37,38,39,40,41,42,43,50,58,59,62,63,64,65,66],sq:=[#[31,-49,-49,-87,100,-39,-76,-14,-49,66,35,-41],#[-98,-51,-51,75,8,100,-43,84,-91,59,-30,44],#[100,-46,-57,31,-59,-74,-37,35,-35,69,63,-66],#[41,86,-71,-100,10,-89,99,17,-11,-16,-50,0]],ps:=[(.pivot 1630 0,19,14),(.pivot 1630 11,19,5),(.pivot 2528 0,21,19),(.pivot 343 7,25,20),(.pivot 931 11,27,19),(.pivot 1628 11,19,27),(.atomTrim 31 10,0,0),(.paired 1348 27 #[50,50,100,50,50,50,80,50,26,50,49,50],0,0),(.defect #[2,2,0,0,0,4,0,4,1,1,3,1],0,0),(.paired 674 29 #[50,100,50,50,50,62,50,50,50,40,50,50],0,0)],ts:=[6096433152,7449113088,6656392704,3463484928,2879927811,2730533379,3456414723,4801179654,13606884870,25886235654,22307971590,13174356486,2239002633,5120494092,6193187343,1197774351,1044421647,291801618,1527286293,7080288789,946103832,6105885720,19490966040,21361890840,7070850072,10313313816,21112599576,22962289176,1918921758,5980846110,2392364574,910728222,14165256222,9331060254,21740960286,762087969,7724375073,452238372,169122855,2948372010,13448809005,8452609584,3111160371,11629794867,2507971635,4470912051,12924255798,11301058620,7958725692,8077475391,15200193087,16522974786,7784145474,7477443138,8619339333,4205098053,12117391941,14982216,1966118475,2353052238,235189329,10931450964,13783054938,2496135169,2075394052,406585351,2592866314,387425501186,398565310469,7864320000008,2659293855755,1788569714702,5142556704785,2327813554196,26250313751,126459838490,50506235933]})) (.split 1055 (.leaf {ix:=[1,2,3,14,15,19,22,24,26,27,29,30,34,35,37,38,39,40,41,42,43,46,49,51,57,58,59,60,61,62,64,65,66],sq:=[],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 1630 0,19,14),(.pivot 2528 9,21,27),(.pivot 343 7,25,20)],ts:=[80232960,65301504,48775683,17327619,9467907,28351491,53492742,43275270,81815046,85770246,8689161,11054604,40152591,34641426,8695317,6306840,72373272,25188888,87340056,60602904,66109464,18109467,51165723,33838110,56653854,90479646,16559646,110149662,50348577,15756321,51944481,16553508,49589796,18126375,5552679,55076394,9467946,121936938,12627498,46448682,49575981,114072621,30715437,120370221,811056,39349296,6332976,107767347,43298355,342147123,33847350,38575158,68461110,22064697,18922044,18923580,15767103,824898,13413957,78681672,21272139,59025483,32292939,14982222,25210446,105429582,110936142,9484887,17347674,236765280,17720672258,9920839685,13713014792,78643200011,31503679502]}) (.leaf {ix:=[2,3,5,6,8,9,16,22,24,26,27,29,30,34,35,37,38,39,40,41,42,43,58,59,62,64,65,66],sq:=[#[94,100,86,97,88,-15,-98,-30,-31,-22,-73,-83],#[4,-9,31,7,21,-35,73,-17,40,-100,30,-32],#[-51,-47,-32,-19,-23,36,-31,28,-26,100,26,18],#[-29,-24,-19,-27,-21,85,-28,65,55,-2,-100,83],#[-34,-42,9,-6,-1,-6,48,0,84,-100,43,-8],#[-64,-60,-45,-100,-25,66,75,91,4,5,-86,97],#[-76,-64,-2,11,-3,37,-60,22,-20,100,71,-20],#[55,37,45,52,47,-85,-28,-84,-40,9,83,-100],#[25,10,54,22,35,-28,13,-30,50,-100,7,-37],#[100,79,8,32,3,-89,15,-76,-49,-16,10,-33],#[6,-9,1,-5,-16,-13,38,-13,72,-100,9,15],#[-100,-95,-7,-15,-21,99,-24,80,90,-12,-9,44]],ps:=[(.pivot 1630 0,19,14),(.pivot 2528 0,21,19),(.pivot 95 10,22,27),(.pivot 343 7,25,20),(.pivot 3040 10,27,0),(.tangent 3392 672 40,0,0),(.tangent 163 2368 40,19,0),(.tangent 31 448 40,20,0),(.paired 2496 35 #[50,50,50,50,50,50,32,100,74,50,50,50],0,0),(.paired 2720 259 #[50,50,50,50,50,100,50,100,50,36,50,50],0,0),(.defect #[2,2,0,0,0,4,0,4,1,1,3,1],0,0),(.paired 2496 35 #[50,50,50,50,50,50,36,100,75,50,50,50],0,0),(.paired 674 29 #[50,100,50,50,50,53,50,50,50,32,50,50],0,0)],ts:=[152376735744,28007222787,15998413827,1340093958,16253211654,194280966,4586506758,106869063177,290666088969,190344892425,31318099980,34793358348,114034252812,75444810255,38298484239,130018483215,5043403794,104726017557,26470546965,190304781333,156905803797,47863839768,284347089432,373313012760,63982571544,60928859160,5780290587,13684726302,60702352926,88001770014,26222034462,46394803230,1946457630,27287657502,253537853982,23127421473,1620085281,38827749924,25691986983,30102283818,35843240490,822640173,473467437,1632672813,54237888048,98182138416,36523504179,189021322809,10476094521,267097506876,33899974716,1663337535,10535829505,4120903684,65711112199,27394572298,16568549389,838336528,68705845267,28314697750,10667163673,2695888924,24932253727,27400077346,45524643741698,33658234994693,25821491232776,621523501067,78643200000014,1571616718865,6191261417492,4496983326743,146123784218,88824348701,399258157088,10520887331,167322845222]})))))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_3

namespace C2Child30_Chunk_4
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 1144, 575]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 191 (.leaf {ix:=[5,6,12,13,19,21,22,23,24,29,30,31,33,34,35,40,42,45,46,47,48,50,51,53,54,55,56,57,58,61,62],sq:=[],ps:=[(.pivot 417 11,5,19),(.pivot 2496 10,15,22),(.pivot 3392 7,17,22),(.pivot 3392 9,17,23)],ts:=[68425728,10269696,9461763,265827846,55094790,11839497,34618380,148658700,107000847,9452562,8664597,50347029,51918360,37771800,80262168,10245150,20473374,5534238,5540382,18127902,11839521,11839524,22849575,8673837,68444205,89699373,69252144,24422454,29142582,25208889,25208892,6334527,17344578,7120965,8693832,40152651,33073233,91270737,8695383,48018519,146322522,41287680002,32317636613,18800443400,78643200011]}) (.split 3612 (.leaf {ix:=[5,6,13,15,19,22,23,24,27,29,30,33,34,38,39,40,41,42,43,46,48,51,53,55,57,58,60,61,62,63],sq:=[],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 2496 10,15,22),(.pivot 3392 7,17,22),(.thin 483,24,0)],ts:=[21256704,21261312,21273600,21258243,85733382,43298310,18912777,13407756,14956047,180903951,53489682,1592853,18106392,14175768,18114072,29918232,9481752,9451035,60579867,1615899,30715419,40909854,4741662,5532702,5544990,3973665,25990692,18129444,12602919,125087271,40129578,1595946,66104874,137670192,35430963,30709305,18915897,9475644,49586751,8692290,21272133,7119429,33068616,24417867,40152651,105426513,12370575362,12957253637,10902306824,36230135819,78643200014]}) (.leaf {ix:=[4,5,6,8,9,19,22,23,24,25,27,29,30,34,35,37,38,39,40,41,42,43,58,59,61,62,63],sq:=[#[-94,-100,69,73,75,-37,1,-34,18,29,42,14],#[21,26,-93,-81,-76,8,-17,6,-49,100,92,-41],#[14,1,-44,-50,-54,-19,78,-25,52,-46,100,-37],#[-32,-11,70,70,70,8,-30,11,-93,100,-27,-31],#[81,94,-23,-4,-10,59,-60,52,-33,-32,-100,-26],#[8,9,88,95,93,-7,-26,-6,-1,-47,-100,5],#[-69,-67,37,26,33,-19,-14,-9,-51,100,38,10],#[20,22,-30,-27,-29,99,-75,96,-77,71,-100,11]],ps:=[(.pivot 2464 0,14,19),(.pivot 2496 10,15,22),(.pivot 3392 7,17,22),(.pivot 1630 0,19,14),(.pivot 3904 7,23,22),(.pivot 483 11,24,19),(.pivot 481 11,24,19),(.pivot 63 7,22,23),(.tangent 2464 65 40,19,0),(.defect #[2,2,0,0,0,4,1,4,1,1,3,1],0,0)],ts:=[24762404352,1731744768,5925792768,1179684864,566158709763,1120502822406,130981051398,2505415093254,314617655814,264755512326,312883562505,336220151817,2180599014921,16312204809,3837823497,664531144713,955211355657,13735847436,963777953292,1916568591,842446444050,289500586005,399374561304,621541605912,1567796256792,749197616664,87112318488,2659310404632,53873773080,1727288610840,1910102596632,207093522462,1237358765598,1555566461982,26579864094,2098320936990,216779232798,70718364702,333197898273,70175706660,480083732007,84655504935,1829570380839,2123629891623,1445047604775,36022543914,487617069,10315660845,6657180717,504713212464,456569419824,119239638576,1725464115,1372201976886,952988110902,2304470713404,886199586876,1966901826,715144298497,131710058500,94101307399,92186345482,110426062861,400690249744,64358449171,230924746774,72465926848514,510123835397,11032479399944,226540713934859,786432000000014,611062068019217,1723463368724,121270571630615,34020243013658,1534498701341]})))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_4

namespace C2Child30_Chunk_5
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 1144, 3520, 835, 447]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[1,2,3,7,12,13,16,19,21,22,23,24,25,26,27,29,30,31,32,34,35,36,40,41,42,43,46,47,48,49,50,52,53,54,55,56,57,58,60,61,62,63],sq:=[],ps:=[(.pivot 3392 9,17,24),(.pivot 3520 9,22,24),(.pivot 447 6,24,18)],ts:=[5518848,18103299,60561414,1634310,127425033,46408716,250888716,65292300,19688460,11841036,74763276,64542732,32277519,23626770,2379285,226526229,3207189,81822744,47224344,64507422,102269982,45633057,11033124,18146340,50356263,76320807,67693095,49606698,63725616,53535792,33878064,10257459,94428723,3989049,24440892,72387135,25227327,92838978,63745602,25999938,17356866,24427077,113296965,6349893,114880584,14989899,121167438,111736398,20510289,55107156,82632279,125892183,22077018,19723866,29947485,55107168,22868067,86570595,6348393,63757932,98367084,28371570,149483637,78643200002,42509795333,27631288328]})
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_5

namespace C2Child30_Chunk_6
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 1144, 3520, 835, 3648, 886, 3676]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[13,14,15,16,17,19,20,21,22,23,24,27,31,32,33,34,36,38,41,42,45,47,48,49,50,51,52,54,57,58,62,65],sq:=[],ps:=[(.thin 2465,19,0),(.pivot 163 8,3,26),(.pivot 417 1,5,26),(.pivot 2464 0,14,19)],ts:=[16414740755486299141632,37565080667976754019328,73933889531656009695744,7668906055631942734848,35363862789929998250496,1258242352256624114691,7653945985664104295430,13128895429230603580422,22096471510631137196550,1258242352256624114697,16509387166387235994636,21302008823896709557260,25393201925709166033935,19405399986691620498447,22531877597554535316498,13676436416831403617298,3274050265408176436245,14906305190489229376536,5728963569860216908824,3448378050768795620379,109297752321586007926299,60660394777880303808027,4626986853813505261086,3971652295346513544222,5728963569860216927268,13346875563046292470311,10795580757207108596781,27677463278048174455341,3936396647921501647920,3986430200866721006646,2630802774363734054454,987817102710983924790,4139308774464159787062,6037647591847388820540,7240958325402107951676,6837966369390939386946,18460076600873661282882,9559730854821888044613,933628605176414254152,6811512199984585159755,6951497689086610684497,4779865427410944044628,2983835192635529671764,7912694632866014870100,38344530278159713566720002,21490450837905910372761605,5875504598788698695270408,8193690297614752284672011]})
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_6

namespace C2Child30_Chunk_7
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 1144, 3520, 835, 3648, 886, 419, 1119]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[1,4,5,6,7,12,13,15,19,21,22,23,24,25,27,28,29,30,31,32,33,34,35,36,37,39,40,41,42,43,45,46,47,48,49,50,52,55,57,58,59,60,62,63,64,66],sq:=[#[-39,25,25,12,-51,53,-27,-100,-35,78,58,5]],ps:=[(.pivot 2464 0,14,19),(.pivot 2464 9,14,27),(.pivot 2720 8,16,27),(.pivot 1630 0,19,14),(.pivot 1630 11,19,5),(.tangent 3328 672 36,27,0),(.paired 674 29 #[50,100,50,50,50,59,50,27,50,50,50,50],0,0),(.atomTrim 31 9,0,0)],ts:=[8675328,48777219,13406211,85788675,534027270,630786054,31475721,1820630025,533225484,313044495,101518866,103868949,744009240,168360984,295735323,847024158,243838494,1823800350,842337822,287072289,2308202532,721184292,345286692,208429095,565509162,73984557,894210096,857252400,360230448,3969075,127440435,629996595,1151405622,212396601,146313276,145534524,525401148,55119423,107785794,214760514,295767618,55881285,1359780936,108570696,692120136,314638920,2037685326,29159502,1793915982,423141969,76345425,102282327,237554775,6346839,166786647,659096151,1026353757,118034013,11856480,139267680,258796131,307564137,184094316,308345967,256436850,400363122,514391163,214695937,674972565506,158830166021,786432000008,19127599115,55450533902,54674325521,3247177748,154139885591]})
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_7

namespace C2Child30_Chunk_8
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 1144, 3520, 835, 3648, 886, 419, 2976, 4000]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[1,2,3,8,9,12,16,17,18,23,24,25,26,27,30,33,34,35,37,38,39,40,41,43,44,45,46,47,48,49,53,55,56,58,59,60,61,62,63,64,67],sq:=[],ps:=[(.pivot 31 6,0,28),(.pivot 2976 0,27,19),(.pivot 4000 0,28,19),(.pivot 4000 6,28,0),(.paired 674 29 #[50,100,50,50,50,83,50,39,50,50,50,50],0,0),(.cut 63,0,0)],ts:=[93639168,712539651,148697094,1437619209,366534153,228125193,1365262860,163599372,184045071,338987535,370463247,804581391,608749074,47247378,646497813,927264789,688163352,249329691,1576857627,1483226142,1700282910,397168158,1254388254,2262595614,483672609,316952097,397963809,677936673,400329249,400347681,483715617,178550820,609506343,84175911,909935655,511237671,975991338,528536106,434956842,158909997,16550448,90490416,695256627,155744313,478970940,548195388,66906684,1998356031,400353855,299664450,576508482,118024770,82613829,37788741,141602373,165199941,528537669,69256776,1293731406,408995409,285536340,66897495,142394970,497075805,156561501,258011232,44094051,265084521,157344873,75559017,886368876,786432000002,401212440581,135964655624,883163147,5053612046,177733649]})
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_8

namespace C2Child30_Chunk_9
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 1144, 3520, 835, 3648, 886, 419, 2976, 95]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 3612 (.leaf {ix:=[1,3,4,5,6,8,12,15,18,20,21,23,24,25,27,29,30,32,37,38,39,40,41,42,43,46,48,50,56,57,58,60,61,62,63,64,66,67,68],sq:=[#[-34,6,33,76,-100,92,-42,-51,25,-35,59,-36],#[63,-4,17,-76,23,-100,39,-5,-18,9,-33,35],#[64,-70,-6,85,64,-33,27,-40,62,-100,9,-43],#[65,95,23,22,28,12,-100,-41,-42,-32,-46,-5],#[41,-100,86,86,55,24,-21,-69,94,-69,-1,-53],#[-66,-93,-30,-41,0,-62,100,6,61,-9,66,53],#[-23,30,26,-100,27,-12,14,4,-7,82,-73,44],#[-6,20,-66,96,-24,53,-53,-77,38,-98,100,-33],#[-71,27,-20,10,-7,100,-47,37,-25,70,-11,-20],#[-70,-100,17,-3,3,30,79,12,82,5,32,-21]],ps:=[(.pivot 419 6,26,29),(.pivot 419 11,26,19),(.pivot 2976 10,27,28),(.pivot 95 10,28,27),(.pivot 1628 11,19,26),(.tangent 3392 672 40,0,0),(.paired 674 29 #[50,100,50,50,50,65,50,43,50,37,50,50],0,0)],ts:=[19090695168,9169030659,1215854595,3402161667,10228356102,1112062470,1322045958,11387581449,2298001932,5401238031,2971972623,453035535,5306898447,6582465042,4880643093,2025907224,5430349851,11168965662,7920202785,1207993380,6797939751,3372269607,28023768618,13989892650,11072208429,30302045229,12983262765,1591772208,137662512,4806726192,8882021424,9671599155,2270466102,1617726009,7028379708,4747723839,25747046463,10837874751,9924830271,7607980098,5258130498,8504534082,530895429,1470677064,9257141832,8856852552,10451739720,7289484363,10688443470,140031057,10269275220,7019738199,6908857434,15874188378,2998714461,14509721181,12954163293,5840102493,9594524256,1919738979,4340376681,514326529,1915748356,796655623,72351754,2415132685,10958143504,734527507,2224816150,16979853337,9053405212,6800380526594,7864320000005,6676383793160,6152816689163,473696305166,1120509100049,70778880020]}) (.split 1206 (.split 431 (.leaf {ix:=[3,4,6,7,8,12,23,24,26,27,29,30,37,38,39,40,41,42,43,58,59,60,61,62,64,66,67,68,69,70],sq:=[],ps:=[(.pivot 3648 4,24,31),(.pivot 2976 0,27,19),(.pivot 2976 10,27,28),(.pivot 95 10,28,27),(.pivot 483 11,29,19),(.pivot 431 4,31,24),(.pivot 431 11,31,19),(.pivot 481 11,29,19),(.paired 674 29 #[50,100,50,50,50,71,50,40,50,54,50,50],0,0)],ts:=[778607616,2370051,33839622,578056710,64515081,448290828,615811596,351571980,1922837007,617376786,285491733,675569685,332688405,4520440341,468748821,251698197,277651989,820293141,442785816,168327192,22056987,144735774,1637395998,721963044,850152996,611080740,1045982244,526941732,888705060,582789156,479768100,880045095,563900967,2390058,217884714,1450203693,917792301,677147181,601651245,864327213,522235437,854089776,1398303792,260341296,311460912,87321651,1184395827,11828787,515152947,177761334,1317302838,380677686,31488057,694453305,360228921,692090940,26775612,299672124,3975228,618957375,405057087,667717698,543467589,324053064,946122312,615032907,391687764,548974167,786432000002,194153545733,635916779528,413603463179,254259757070,99155705873,85261811732,68410933271,5057544218]}) (.split 4032 (.leaf {ix:=[3,7,8,12,16,21,22,23,24,25,27,29,30,32,33,37,38,40,41,42,43,45,58,59,60,61,62,64,66,67,68,69,70,71],sq:=[],ps:=[(.pivot 31 5,0,32),(.pivot 417 11,5,19),(.pivot 1630 11,19,5),(.pivot 419 11,26,19),(.pivot 2976 10,27,28),(.pivot 95 10,28,27),(.pivot 483 11,29,19),(.pivot 4032 5,32,0)],ts:=[111719424,14203395,83403270,25211913,136888329,25196556,14186511,143161362,85770258,42501141,118763544,16548888,102271512,120365592,152615448,92061720,72365595,224936475,101478939,94405659,7905819,3193371,42516507,141608475,9452574,11059230,195872286,53505057,11827233,15777825,1623585,45643812,59030055,22050858,39347757,25199661,27562029,30718509,59019312,110126643,28353075,2410035,101477430,63734838,6328374,832566,34650678,145523769,33848892,18123324,6331452,15770172,3194940,47236668,7111746,55094850,14204994,73966152,174638664,27566667,20494926,40942161,84198993,59030100,30717018,12632154,6342234,53528157,65324640,272942691,78643200002,19345440773,9525264392,15178924043,44402737166,27321434129,3280994324,42424860695]}) (.leaf {ix:=[4,5,6,8,20,22,23,24,25,27,29,30,31,32,36,37,38,40,41,42,43,46,56,57,58,59,60,61,62,64,66,68,69,70,71],sq:=[#[-25,77,77,-87,-16,-100,80,90,-23,-26,-77,87],#[39,4,4,-20,-22,-56,100,37,11,-37,-19,-21],#[-56,38,38,-48,52,-100,53,52,61,-92,1,85],#[100,3,3,13,31,-45,10,-20,1,-48,-24,-48],#[-41,-15,-15,-99,7,-86,100,96,-8,57,-25,51],#[26,38,38,1,-21,-44,57,-2,54,-100,9,-11],#[-48,-53,-53,60,-54,100,-67,-48,-17,81,44,-27],#[40,-27,-27,-17,46,-100,61,14,32,-45,-2,0],#[-81,-53,-53,-51,35,-24,1,52,-25,100,5,62]],ps:=[(.pivot 1630 0,19,14),(.pivot 2976 0,27,19),(.pivot 2976 10,27,28),(.pivot 483 11,29,19),(.pivot 63 9,32,22),(.pivot 481 11,29,19),(.tangent 3392 640 36,32,0),(.tangent 2720 1344 38,0,0),(.tangent 2720 1280 38,28,0),(.paired 674 29 #[50,100,50,50,50,65,50,45,50,39,50,50],0,0),(.tangent 417 14 36,31,0),(.paired 674 29 #[50,100,50,50,50,63,50,43,50,38,50,50],0,0),(.paired 674 29 #[50,100,50,50,50,64,50,45,50,36,50,50],0,0),(.tangent 2464 65 35,19,0)],ts:=[1852873728,17893737984,19481533443,629982723,27186193926,235969542,24496622598,9201297417,10064016393,739276812,1350334479,7542684690,10786728981,1482455061,6645388821,19524791829,19829930517,865125909,26382449688,9553612824,20197189659,9025119774,2246863902,3153629214,4444154913,3371484705,13793261604,727486503,15348037674,13765733421,6335526957,18124935213,14049652269,13646218797,7302836784,5363503152,22180565043,8397567027,6180610614,1410889785,27847594041,2732104761,3217340985,10705731132,9342059580,8531252796,7519117884,523806780,23677931583,9693597765,8913469512,9902804040,30227344977,17062477908,3968385114,200540161,13222281220,1638137863,6720061450,3924295693,3143368720,3485466643,6888357910,5552996377,3744554287106,2932200701957,3273504325640,7864320000011,2070511091726,5648679174161,725260173332,1046589210647,24243339290,31858360349,678670368800,69362516003,50153914406,83003965481]}))) (.split 247 (.leaf {ix:=[3,4,5,6,8,22,24,25,28,29,30,33,34,36,37,38,40,41,42,43,54,58,59,60,61,64,68,69,70],sq:=[#[-94,97,82,44,-100,17,-6,2,-8,-37,-71,92],#[-80,-100,61,43,70,42,-31,11,60,19,-7,21],#[56,-1,71,5,52,-83,3,0,24,-100,-31,4]],ps:=[(.pivot 2464 0,14,19),(.pivot 1630 0,19,14),(.pivot 1630 11,19,5),(.pivot 2976 10,27,28),(.pivot 483 11,29,19),(.thin 575,22,0),(.pivot 2824 10,30,31),(.paired 417 30 #[100,50,50,50,50,72,50,50,47,50,50,50],0,0)],ts:=[780948480,744783360,994845699,66092550,2148575238,608722953,941391369,255628812,1770272271,1509204495,203695122,1274832402,270560274,1014526482,651984402,1169462802,821862930,444377106,191903253,714106389,799839765,1036557333,558409752,464807451,790391835,1741189659,87335451,522233886,206077473,1014523428,401109540,4757945892,3184164,1690870308,59025447,217082922,195855402,461677098,905994285,202140717,1425830445,675581997,1129340976,174621744,267423792,1680631347,2691199539,2048692275,732209715,2276763699,3477634614,754220601,180914745,146313273,9477177,62957628,66879039,846234687,763668543,339775554,540321858,1620088392,854106696,221030475,343713870,489988689,729065553,45613057,92012548,792723463,448732594178,334239105029,283835105288,786432000011,494145896462,378581286929,74419273748,7511212055]}) (.split 191 (.leaf {ix:=[3,20,21,23,27,29,30,33,34,36,37,38,39,40,41,42,43,46,48,51,52,53,54,56,57,58,59,60,61,62,64,65,66,68,69,70,71],sq:=[],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 3392 9,17,32),(.pivot 3648 8,24,32),(.pivot 2976 10,27,28),(.pivot 483 11,29,19),(.pivot 3848 6,31,32)],ts:=[154146816,150216192,61386240,838656,832515,53529603,23648259,168334854,37788681,6340617,27577356,59036175,10277394,37014549,92067861,54309912,12629019,16568859,32299035,26778654,29933598,32299038,88126497,38588961,132953124,2411556,137680932,36215847,21287463,84974634,45659178,23642154,6331437,464044077,119589933,53517360,29933616,35443248,25204275,4757046,838713,81057849,4757052,62180412,28350015,43306047,64542783,47241282,17353797,136091208,9492552,6331467,26780238,12629070,12629073,51958353,160475220,832596,14208084,11065434,53528157,51171939,19965149186,1440743429,20344209416,78643200011,4757127182,32108445713,13987479572]}) (.split 3668 (.leaf {ix:=[8,9,12,13,15,22,23,24,25,26,27,29,34,37,38,40,41,42,43,44,47,49,52,56,58,59,60,61,62,63,64,65,67,69,70,71,72],sq:=[],ps:=[(.pivot 417 11,5,19),(.pivot 419 3,26,33),(.pivot 2976 0,27,19),(.pivot 2976 10,27,28),(.pivot 95 10,28,27),(.pivot 483 11,29,19)],ts:=[216314880,527751171,125079558,224183814,320088585,437297673,804530700,623651343,884004882,89682453,256407573,121930773,742427157,225749013,180142101,351585816,792775704,1655494680,854888475,431766558,633114654,524600862,350765601,1592865,1600545,223385121,983076900,531680292,872177703,507287079,235975719,77093418,74763306,999578157,812421165,1430572077,570218541,1450208304,578853936,1001169456,475055664,105437232,1638174771,216310323,52741683,507287094,399553590,665373750,239112252,65310783,245403720,997240392,865124424,164410446,665373774,445950033,164410449,1607514705,154979409,571789905,162055764,90495072,102286947,711776355,1120721004,54721511426,786432000005,318856495112,346526318603,143849422862,182151806993]}) (.split 2168 (.split 3022 (.leaf {ix:=[3,6,7,8,9,22,23,24,25,27,29,34,35,37,38,40,41,42,43,58,59,60,61,64,68,69,72,73,74],sq:=[#[39,36,70,94,64,-100,-24,-87,-38,-14,33,-42],#[-37,-31,63,-74,89,-67,100,0,-58,84,-1,-13],#[-77,-83,-13,-25,-22,26,72,4,100,-44,45,37],#[56,58,-87,73,-90,29,-100,10,46,-63,-14,21],#[78,70,42,-23,29,-34,57,-23,21,-100,-23,-53],#[-58,-51,68,-100,57,-5,92,19,-7,39,-5,-1],#[-100,-87,75,-31,91,6,20,18,-6,91,34,-36],#[30,33,38,100,42,-49,-56,-48,-68,30,8,-32]],ps:=[(.pivot 2976 0,27,19),(.pivot 2976 10,27,28),(.pivot 95 10,28,27),(.pivot 483 11,29,19),(.pivot 427 11,33,19),(.pivot 1628 11,19,26),(.tangent 3392 672 40,0,0),(.tangent 163 28 40,32,0),(.defect #[2,2,0,0,0,4,3,4,1,1,3,1],0,0),(.paired 674 29 #[50,100,50,50,50,50,50,50,50,30,50,50],0,0)],ts:=[657096208896,30953209344,3226041615360,140978201088,112545510915,321369168387,414708429315,99412114947,906509984259,56833115142,1050659817993,625921267209,628314384393,503517834252,396097522188,44813293068,236442396687,1262844670482,1284464457237,147290864661,1330344127509,2782605636117,320624428053,1384530874389,1102731056661,329274373656,157635598875,506086319643,123902396955,100650751515,1143837861915,1247384988705,3192609600033,156875131425,462805046817,792781690404,191700707364,935457741351,1879226477610,754358972970,151536831018,297617349165,93971575341,167065721901,825133148205,1065595726896,616314206256,1120877182512,179102847024,1501940459568,220495117875,168093590067,84456548403,13264777782,26014416438,13437797430,4496074815,10664053314,774954811393,6572212228,14531690503,942808498186,1023366660109,86096216080,263063863315,774453067798,95429976391682,672871257735173,371274002202632,136549898649611,549738765877262,786432000000017,43597442580500,78015910379543,4926907613210,2079227904029]}) (.leaf {ix:=[3,6,8,9,16,23,24,27,28,34,38,40,41,42,43,58,59,60,61,64,68,69,70,71,72,73,74],sq:=[#[1,40,-20,-65,-48,-36,100,60,-8,-36,23,-22],#[46,100,-29,41,-85,13,-19,-6,-24,-43,23,-43],#[-14,-35,5,100,4,25,-97,-47,19,18,8,21],#[-51,15,-59,-17,-37,25,-24,47,-60,100,6,24],#[87,71,71,-13,-65,25,-8,62,-100,-37,-36,-90],#[66,12,12,53,9,-40,-1,-65,54,-100,16,-14],#[50,38,38,27,-48,41,-24,-22,40,-72,52,-100],#[76,12,12,-68,23,-100,84,41,-24,-72,-15,-17]],ps:=[(.pivot 419 11,26,19),(.pivot 2976 0,27,19),(.pivot 2976 10,27,28),(.pivot 95 10,28,27),(.pivot 483 11,29,19),(.pivot 427 11,33,19),(.pivot 1628 11,19,26),(.tangent 2720 1344 40,0,0),(.tangent 3392 672 40,0,0),(.tangent 163 28 40,32,0),(.paired 1348 27 #[50,50,100,50,50,50,64,50,47,50,49,50],0,0),(.defect #[2,2,0,0,0,4,3,4,1,1,3,1],0,0),(.paired 674 29 #[50,100,50,50,50,50,50,50,50,32,50,50],0,0)],ts:=[851229304320,1092174769152,79439107584,1129387934211,187243975683,274036972035,805113730563,1082912956422,1721228358150,695137500678,2563403449350,1520164440582,259300028937,363120852489,1360066532364,2605040294412,634060035087,3188019190287,2648368753170,136107018258,1034075526162,3092183013906,41816976402,3315209631762,288513629202,82582468629,923521276440,1010895442971,5726843460123,1389331250715,1970027120670,1659963723294,2437734749214,93286603806,44649696801,1946793563172,1350744168996,1833834405924,1628511956004,877750161444,1407994845735,30725925927,608309105706,2378381154858,961649074218,11113897002,153596490285,95531861037,641866177581,537660791856,1665637839414,370582519350,581544483894,339396566073,277218892863,811222735938,97535695944,757931704321,981290188804,1091020259335,1352606416906,112015441933,1733379489808,156776792083,449959428118,172309269184514,651473156308997,533151555256328,375564949782539,537678852390926,631427948347409,786432000000020,32112616931351,22629299257370,67863030792221,2469103140896,1144069029923,9828115415078]})) (.leaf {ix:=[2,3,6,8,9,22,24,25,26,27,34,35,37,38,39,40,41,42,43,58,59,60,61,64,67,68,69,70,72,73],sq:=[#[89,91,-34,31,-6,4,-1,-23,13,-100,-35,-40],#[-1,0,-64,96,-50,-19,-100,-38,16,30,47,30],#[74,73,29,41,32,-29,-25,-31,-100,2,-45,-30],#[7,30,43,-94,64,-10,100,6,-30,-10,-44,-26],#[100,89,-35,33,-18,6,-21,-24,-50,-67,-34,-40]],ps:=[(.pivot 2976 0,27,19),(.pivot 2976 10,27,28),(.pivot 95 10,28,27),(.pivot 427 11,33,19),(.pivot 1620 11,19,33),(.pivot 1628 11,19,26),(.paired 1052 419 #[50,50,53,66,49,50,50,50,50,50,0,50],0,0),(.paired 674 29 #[50,100,50,50,50,51,50,49,50,34,50,50],0,0),(.defect #[2,2,0,0,0,4,3,4,1,1,3,1],0,0)],ts:=[1943290368,6050044416,3114299907,22786114563,2904333315,1038113286,12389478918,9916156425,13956060681,1458084873,390899721,5436648969,13053995532,9651924492,21211673103,6222273042,6340239378,10399804434,36731908626,8438447634,1778161170,16716438546,14243876373,4542454293,2784800277,924089880,8435298843,10864598043,1741188126,322475550,5433481764,7614259239,2552785959,12698546727,13120069674,21181782573,15687787053,2687282733,19160656944,6493598256,1045198896,7774699056,75534384,5440576560,1229236272,16923259443,7206114867,4751662131,38564406,5402033718,66880566,2292493878,11266457145,655916604,4505501247,259557951,1996002879,9326337087,3141054015,25987650,11499253320,2281483854,6994570836,19027722241,10450894852,11960844295,380633098,702283789,5902674690050,2626750513157,7864320000008,3051035295755,1590201679886,3084663914513,9397862420,34368651287,51633192986]})))))))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_9

namespace C2Child30_Chunk_10
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 1144, 3520, 835, 3648, 3209, 4000]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[1,2,7,8,9,12,15,17,19,23,24,25,26,27,28,29,30,34,35,37,38,39,40,41,43,45,47,48,51,55,57,58,59,60,62,64,65],sq:=[#[69,-100,-100,-54,21,33,71,-30,-73,83,14,-64],#[94,19,19,-37,21,-27,-80,-34,90,19,100,-62]],ps:=[(.pivot 31 6,0,26),(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 4000 6,26,0),(.pivot 2976 0,26,19),(.paired 674 29 #[50,100,50,50,50,70,50,38,50,57,50,50],0,0)],ts:=[22826496,118806528,32299011,54317574,99145734,65323017,56640012,823311,44874258,22037013,3985941,22854168,73155099,3161118,173818398,9457182,18898974,107773470,52727838,26006046,36982305,1599009,9467937,20481057,71616033,38588961,182507553,3165732,3956772,108559908,73959972,30721572,38588964,229693476,108564519,210029607,10257450,90475050,58232874,90490410,18928173,79460400,60589104,17352240,23640630,67680825,8703036,25219644,169116738,33067074,52741698,21285954,284743746,2408517,13420101,19713093,239917125,7901256,74763336,9491016,4766283,47233614,51952209,44087892,7912023,78690906,12636768,28363875,34658403,135321708,17301505,8650756,78643200002,4049338373,20634402824,37634703371,23421517838,521404433]})
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_10

namespace C2Child30_Chunk_11
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 1144, 3520, 835, 3648, 3209, 95, 3676]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[13,14,15,16,17,18,19,20,21,22,23,24,27,31,32,33,34,35,38,40,41,42,44,45,47,48,49,50,51,52,57,58,62,65,66],sq:=[],ps:=[(.thin 2465,19,0),(.pivot 163 8,3,27),(.pivot 417 1,5,27),(.pivot 2464 0,14,19)],ts:=[1457458100486352729553920,966537425829018457883136,2710606634024610111178752,240684966936452184168960,1355303317012305055612416,762611086125334051963395,235709470809133091438595,762611086125334051963398,1468897579433764596009990,762611086125334051963401,373688320544006215844364,892636947992260519163916,388922765581327836135951,627140800891865492671503,373688320544006215844370,892636947992260519163922,892636947992260519163925,130182736264967705608728,349009736160083932397592,503871056808973921436187,786802554577684562729502,4065909951036915166768158,134760431935604234695713,235709470809133091438631,72858634793428866616359,113300265350950841008170,698019472320167864746032,530193140177144547167283,282931497768710641334841,970257552165500564309052,505342475086198210606140,211030886425210807959621,1372652853058978342554693,122765349379756818481224,181775904250043714814027,488908562112822942157899,524865684176014501526094,37947205621577534721105,555856081529864277246036,181775904250043714814039,769376827282573767522906,216978582164419274394714,973332451573567712183901,1203424834682260920729600002,744433941614931805313433605,565737172992549123312844808,708458697266350468261478411]})
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_11

namespace C2Child30_Chunk_12
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 1144, 3520, 835, 3648, 3209, 95, 419]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 1119 (.leaf {ix:=[3,6,7,11,15,16,17,19,21,22,23,24,26,27,29,31,32,33,35,37,39,40,41,42,43,44,46,47,48,49,51,52,57,58,59,60,62,64,67],sq:=[],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 2464 9,14,28),(.pivot 2720 8,16,28),(.pivot 1630 0,19,14),(.tangent 3584 416 36,26,0),(.tangent 2464 1536 36,26,0),(.paired 674 29 #[50,100,50,50,50,50,50,31,50,49,50,50],0,0),(.atomTrim 31 9,0,0)],ts:=[648823296,238318080,210009600,49602048,390890499,1201689606,46428678,1535935494,161269254,707059206,258791433,1539105801,478209036,160469007,949260306,902074389,523032597,574918680,821071899,620550171,1034966046,2185516065,942177825,824231457,1002751524,998037543,2299556394,1040481834,548964906,211607082,1001965101,39380013,618972720,16551987,431020083,77107254,679532598,160461369,3009707577,533234745,1309460025,42522681,1236329529,449104956,2779283007,308333631,2180831295,750289986,699190338,127440456,325627464,25211976,129819723,310691406,6349902,115663953,544269396,118020183,539547738,81844317,228123741,1522583136,153406566,103865958,843896937,247078846466,701846519813,409646923784,786432000011,188208119822,52237959185,21790457876,6053167127,126860918810]}) (.split 3614 (.leaf {ix:=[1,2,7,9,12,13,14,15,16,20,21,23,24,25,26,27,29,30,31,32,34,35,37,40,41,43,46,47,48,49,50,51,52,54,55,57,58,60,62,64,65,66,67,68],sq:=[],ps:=[(.pivot 417 6,5,29),(.pivot 449 5,6,29),(.pivot 2464 0,14,19),(.pivot 469 5,20,29),(.pivot 95 10,26,28),(.pivot 419 11,27,19),(.pivot 2976 0,28,19),(.pivot 2976 10,28,26)],ts:=[241473024,99147264,353129475,843864579,670886403,143973894,280035849,990965772,501809679,148672530,968134677,153392661,570218517,151818264,316998168,331107867,689756190,11862561,164384292,525361191,50359335,42496551,217875495,379118631,1985803815,341333034,117236778,891088938,928012845,2040849453,879266352,700749360,424733232,939061296,308341299,1104992310,655922745,224190009,996469305,448303164,275317311,207654978,412128834,21289026,133750338,585140805,47242821,2173762629,215525448,274510920,294173256,246988872,370463304,295753803,236780619,272958030,1362952785,384620628,319357527,62969946,99932259,492361830,103875174,760535145,278453871,355525743,1310260335,557641842,273742965,815596149,61259907074,206981038085,83952402440,275947192331,459734777870,786432000017,55720280084,780337938455]}) (.split 2894 (.split 3668 (.leaf {ix:=[2,3,6,7,9,16,20,22,24,25,27,29,31,37,38,39,40,41,42,43,46,56,58,59,60,61,62,64,65,66,69,70],sq:=[],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 1630 0,19,14),(.pivot 419 3,27,31),(.pivot 2976 10,28,26),(.pivot 481 11,29,19),(.pivot 3668 3,31,27)],ts:=[8666112,44865024,33071616,97565184,73958403,56664579,40123398,95966214,32266758,30695430,53512710,25178121,815625,141603852,22053903,140018706,41693205,25199637,136065048,37762584,226509336,215508504,10252824,78677016,66883608,72393240,54311448,117198363,27566619,82621467,180927003,6306846,8692254,25998366,94388769,276063777,36205089,11830308,25191975,65303079,14979111,48780330,60602922,110931501,110913075,94401075,12618291,57446451,48800307,84195891,180126774,19702326,51938364,3179583,79468098,28359234,27560517,8690757,25996869,25998408,37009992,21275214,34646094,55096401,53525073,45659220,103856724,25998426,147896922,221035101,11023417346,2289303557,15645278216,78643200011,56579063822,17145790481,7103053844]}) (.split 763 (.leaf {ix:=[12,13,15,16,18,19,20,21,22,23,24,25,26,27,31,32,33,34,35,37,38,40,41,42,43,44,45,46,47,48,49,50,52,53,54,55,56,57,58,62,64,66,67,69,70,71],sq:=[],ps:=[(.thin 2465,19,0),(.pivot 1348 11,12,32),(.pivot 3392 2,17,32),(.pivot 3520 2,22,32),(.pivot 95 10,26,28),(.pivot 419 11,27,19),(.pivot 2976 0,28,19),(.pivot 2976 10,28,26),(.pivot 763 10,32,30)],ts:=[5956994940892258574077627484630016,104763449722889533988076419322756099,8774790909855938035616401682631171,14959252119967867569611791310814726,3696628467615948104288341113999369,6944862966621835285244501846670348,22241811529724008045117747828374543,4758092103725289806702943984975375,22291756872552186987867832389241359,8209287514746148397636105659236882,9527133598290677833235433290526738,33947111580532358981378440452705810,95691246465234173228944913627888661,23128321012574146418881479762267669,38055121999092884364036130367113749,61509692287077312273726786867597333,1388581562442584499336612050694165,18641733622680439727409284039851032,26952988982845490166128107151460888,28673594131061008916283748478122011,284117527013964671914961478818497563,35214131979561544154427822144815643,25458363941610910985452170793480734,28927054244486863092260689359710238,16650722983320155308668706868473374,19580354318434058802745608201879582,855901651521863438145175651643937,461944432022665997454151979695137,8185600763728633641838440056162337,10377965292285920445191475664284708,89352809209878982998400832442001959,21421767196925115067563112239533610,24011879882642567173419640566090285,331541447647795686215196126277677,93667764751881403458755091574586928,10740839811265884142725695432360499,1439830818019666667854825928068659,25893265168221324290723180124897846,27864983756256235668222963861192249,17852355816565123719270572652268089,12701035865082855068441459061493305,772510160504679895433017068386364,22679825999259070799460149860812351,3751934260918053707896339562548290,22617905346707538224628622273079874,25309783100549122245293995386515013,8606922532734193932663282067100229,41541565621618315527751180851648072,25621417431657962181967851867380808,3998786364394392150265158697013832,20769362213225458718589513004807752,21932579252950496850971402226961998,13945111529136832310705838941856849,1234363528850207289391661580346455,15857185045499549913102446297157207,401790343304599491090405949498458,15132010756170678927504591382187610,13279991569707750737317271155565661,445782110167637207367278985285222,9890776810182445522621132957355628,26656322906122005482497975733511279,1370079005660881545163594157330031,8081877748484026919381533131336306,6998157664558974517478068278331512,50095685675048875940173697022689280002,6085234918878404406343246037385216005,57202933940755693546968345219170304008,515204932322448724739396765692723211,11974623910655898338346057162817536014,10670726977854990919907105012554137617,6737455263790285922280299320206950420,29468909649880860601024319874033254423,237488619833931824872074355566182426]}) (.split 4056 (.leaf {ix:=[0,3,6,7,13,15,16,17,18,20,22,23,24,25,26,27,29,31,32,33,34,35,36,37,38,39,40,43,44,45,46,49,51,53,58,64,65,68,69,70,71,72],sq:=[],ps:=[(.pivot 95 10,26,28),(.pivot 427 2,31,33),(.pivot 4056 2,33,1),(.defect #[4,4,1,0,1,2,0,0,0,0,3,0],0,0)],ts:=[6177464832,11456753667,5551461891,5618325507,8344106499,31080619014,4375759878,18724961289,1259927052,954769935,2748621330,8370015765,12794499093,3374621208,17734869531,12794499102,1252827681,26527196193,6452694564,11960077863,29281253415,5265988647,834458151,626062890,1213487661,10391155245,11421388845,3576731181,1289791533,19306960941,6475537965,13514105901,219474477,16348385328,10825288755,5007252534,2094320694,5179478073,3233848377,4842900540,12794520639,5617546815,13420499010,5544397893,17793870408,4552713294,20842083918,2748641361,21707159127,10979440218,1539110493,3511471200,1281150051,1723135587,9740806758,10825298022,5242880262146,7864320000005,5242880262152,131072262155]}) (.split 4048 (.leaf {ix:=[3,6,7,8,16,17,19,20,22,23,24,25,27,28,29,31,32,33,34,35,36,37,38,40,41,43,45,48,49,50,51,54,55,56,57,58,62,64,65,67,69,70,71,72,73],sq:=[],ps:=[(.pivot 95 10,26,28),(.pivot 427 2,31,34),(.pivot 4048 2,34,1),(.pivot 4048 3,34,33),(.pivot 4048 5,34,0),(.defect #[4,4,1,0,1,2,0,0,0,0,3,0],0,0)],ts:=[3961311744,1086119424,2945991171,30418438659,12944686086,11495313414,7060643334,14842392585,489964044,15731802639,6724032018,6134208021,11636064792,1228440600,18033733659,5239277595,1590202398,1228463646,3988058142,119603742,14008740897,1009024545,7214776353,1436863521,19317147684,25976693796,23390908452,7060649508,867471399,20688700458,2360907309,12073357869,5690655792,1014551088,1429767219,8849000505,23347627068,361009212,4048605759,14696090178,10283447874,3988032069,2457656901,6445659717,4349030472,2457664584,700777032,16788817992,2637732939,7955601483,4681691211,4131978315,7362642507,3407677521,11448944724,1946473047,1202508378,1965361245,9141553248,887162979,1712116326,16190335593,12473662569,3054568041,2913010287,6144459387,4915200000002,7864320000005,961768587272,944693575691,2762977837070,122880000017]}) (.split 3920 (.leaf {ix:=[3,6,8,20,22,23,24,25,26,27,28,29,31,32,34,35,36,37,38,39,40,41,42,43,47,49,54,56,57,58,59,60,61,64,65,67,69,70,71,72,74],sq:=[],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 95 10,26,28),(.pivot 2976 0,28,19),(.pivot 427 2,31,35),(.pivot 3920 7,35,34),(.defect #[4,4,1,0,1,2,0,0,0,0,3,0],0,0)],ts:=[788820480,6239597568,4272737280,11894839296,6370129923,1845803523,604818435,15321323526,8483277321,8624040972,12696999951,243803154,2942092818,4287682578,8522574357,666155541,1021625877,8197817880,10143461400,6636728859,2828040219,13194015771,114067998,4763480094,9039284769,6488895012,810069543,2231944743,125873706,11852378154,946914861,1781303856,3608971827,1230007350,5909280822,5144870454,9086469174,1401457206,12148858422,99121212,6575391804,386188860,5460251196,376756284,15863963196,8234004540,4533029439,2109256767,4043882559,158910015,11477245503,5668663359,8803370562,11003031618,440448069,2327099973,15915866181,4005342792,521465928,4177571403,1765584462,2977493070,1477750353,7519907412,1270929495,5272298583,5936048739,3472158828,994111602,5878640760,1642741628930,829159636997,4292939612168,1693552214027,7864320000014,1704851669009,52149092372]}) (.split 1577 (.leaf {ix:=[2,3,6,7,8,9,16,24,26,27,29,34,35,37,38,40,41,42,43,58,59,60,62,64,67,69,75],sq:=[#[-2,27,65,-100,28,-40,38,22,4,-28,-33,13],#[-28,-100,57,-37,35,-10,34,-19,31,-9,14,14],#[-81,-45,-47,-7,-11,42,-13,61,-57,100,21,29],#[-78,-44,-38,-23,100,30,-14,10,-40,73,-34,34],#[48,100,38,2,58,-26,-57,12,-53,-8,-80,-16],#[-74,42,93,-95,40,-100,98,-9,26,-19,21,28],#[100,41,-25,38,-37,-22,-17,-18,3,-67,16,-34],#[21,39,100,-37,27,-48,-12,22,-11,-28,-60,14],#[34,-82,11,-55,100,-32,43,15,-50,-35,84,-83]],ps:=[(.pivot 2464 0,14,19),(.pivot 1630 0,19,14),(.pivot 95 10,26,28),(.pivot 419 11,27,19),(.pivot 2976 10,28,26),(.pivot 481 11,29,19),(.pivot 427 11,31,19),(.pivot 1620 11,19,31),(.pivot 1628 11,19,27),(.tangent 3392 672 40,0,0),(.paired 1348 27 #[50,50,100,50,50,50,72,50,44,50,49,50],0,0),(.defect #[4,4,2,4,2,1,0,1,3,3,0,3],0,0),(.paired 674 29 #[50,100,50,50,50,50,50,42,50,38,50,50],0,0)],ts:=[16055036928,39789540867,114749889027,9526864899,119703630339,72037988355,136894250499,46257179139,58978480134,128460544518,55204409862,24716024838,29904887817,7587523593,153895334409,78395509257,86132422668,31627183116,338990604,34875151887,2704567314,93809570322,7007121429,287624163861,145209980949,71045518869,231631789077,57158679579,15177381915,54743565339,147767465499,81122844702,35710331934,9556757022,30828950049,103517296164,3234622503,74045747751,127667039274,91095604266,18544106541,72428842032,96652522032,57885358128,10158380592,119054037555,269577122358,32781668406,3682893369,18660498489,93101790783,15785303103,2897250882,82109830725,24829271109,4141390926,23716429825,231987216388,136515158023,634650634,12305301517,42862903312,82535251987,32166641686,64207454233,12112952033282,1814573088773,31175535230984,15758201192459,78643200000014,4217472024593,46953817964564,50941839802391,26765407027226,3204434362397,70483968032,98830909475,333461323814]}) (.leaf {ix:=[3,6,7,8,16,24,25,26,27,29,37,40,41,42,43,58,59,60,62,64,67,69,71,75],sq:=[#[100,60,-7,76,-53,-22,-33,-30,-9,-45,1,-32],#[-6,-100,78,60,-4,17,-8,-67,39,-22,-5,5],#[-29,-100,-85,-89,86,0,-6,0,-98,74,29,35],#[97,-23,20,-52,69,-43,24,-30,-7,-100,21,-59],#[86,76,-60,88,42,-11,-94,33,-100,8,-56,-5],#[-15,87,-100,-33,-2,-42,43,-25,27,-26,17,40],#[-60,-64,-39,-32,27,29,-31,45,-78,100,51,-12],#[30,45,-57,100,-52,34,-76,26,-25,23,-30,13],#[17,-42,4,88,41,-32,-6,-100,-30,-5,63,-41],#[-61,-41,-41,-15,100,99,9,-78,-5,49,-92,14],#[-11,-54,-54,-13,51,-73,70,-82,100,-87,65,43]],ps:=[(.pivot 95 10,26,28),(.pivot 419 11,27,19),(.pivot 2976 10,28,26),(.pivot 481 11,29,19),(.pivot 427 11,31,19),(.pivot 1620 11,19,31),(.pivot 1628 11,19,27),(.tangent 3392 672 40,0,0),(.paired 674 29 #[50,100,50,50,50,50,50,46,50,38,50,50],0,0),(.tangent 31 416 40,24,0),(.defect #[4,4,2,4,2,1,0,1,3,3,0,3],0,0)],ts:=[564487537152,844552493568,866929631232,141702489600,142930899456,291631037952,311878519296,527905858563,367196908035,167451832323,525382205955,215403746307,1584591295494,1467416074758,155720638470,186722578950,74980800009,182921756169,233241598476,79207084047,2349321705999,999859448847,291319607823,267668436498,617569348626,556546152981,425695655448,2413575192,74302123032,1378215820824,514203863067,381879604251,272332780059,35478325278,941600560158,735956458014,63777306657,600391308324,328541428260,279844781604,308510231076,1001043024423,899822933034,526175722026,195172001322,2071939287594,191082553389,565396669485,1224909556269,145215482931,926446812723,425261560374,509040167478,693907521081,35663940159,597126021121,23841472516,44306006023,599772364810,70158385165,174400733200,817223958547,406951034902,372801011737,30916214812,33982513183,235609956286466,157859004284933,786432000000008,21494858514443,331581799268366,631059296550929,87425408827412,35444402159639,536544804890,24874296803357,564610203680]}))))))) (.leaf {ix:=[3,6,7,9,12,16,20,21,22,23,24,25,26,27,29,30,36,37,40,41,42,43,45,46,47,48,56,57,58,59,60,62,64,65,67,68,69],sq:=[#[-17,-10,-10,-93,87,-79,52,100,-63,25,-12,26],#[100,48,48,1,21,-25,-46,21,-62,-7,-60,-30],#[-86,-16,-16,-20,-35,47,-46,36,-52,100,23,45],#[-34,-79,-79,47,5,21,8,-60,35,-35,100,5],#[42,6,6,-48,55,-79,42,100,-22,-20,-12,-11],#[89,100,100,4,-13,-7,1,-66,58,-76,-94,-52]],ps:=[(.pivot 2464 0,14,19),(.pivot 95 10,26,28),(.pivot 419 11,27,19),(.pivot 2976 10,28,26),(.pivot 481 11,29,19),(.tangent 2720 1280 36,26,0),(.paired 674 29 #[50,100,50,50,50,59,50,43,50,45,50,50],0,0),(.tangent 2464 1536 35,26,0),(.tangent 3584 416 34,26,0),(.paired 1348 27 #[50,50,100,50,50,50,69,50,46,50,41,50],0,0),(.paired 674 29 #[50,100,50,50,50,62,50,51,50,42,50,50],0,0),(.tangent 3392 672 39,0,0),(.paired 674 29 #[50,100,50,50,50,58,50,49,50,42,50,50],0,0)],ts:=[353943552,898942464,2226405891,270560259,725119494,1535950854,7133190,390904329,724336140,276867084,399539727,13412367,765230610,5543602197,334265880,555242523,1501341723,388552731,174609438,121164318,1184421918,305948193,94416417,288668193,259574817,376722468,36991524,1106535975,3555506727,3179572266,2212283946,739278381,260341296,894991923,1084532787,642570291,2323172406,425492025,1065659961,1281145401,2861091897,1195431993,78689340,615023679,293385279,825801279,375183423,886351941,295741512,1143515211,831301710,663005265,477411924,162840663,609532506,460898397,721995357,1947261021,1510791270,81002497,275251204,725090311,382205962,224919565,479723536,786432000002,437220802565,524063342600,700902014987,89702793230,134008012817,3778805780,5080350743,14298120218,3716677661,4772855840,81539629091,979107878]}))))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_12

namespace C2Child30_Chunk_13
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 1144, 3520, 3260, 479]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[2,3,6,7,12,16,23,24,25,26,27,28,29,31,32,37,38,39,40,41,42,43,46,48,52,53,56,57,58,59,61,62,63],sq:=[#[-78,7,2,0,5,100,95,0,5,7,-80,9]],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 2720 10,16,24),(.pivot 3584 5,18,24),(.pivot 479 5,24,18),(.tangent 3392 672 40,0,0),(.tangent 3392 544 40,24,0),(.cut 431,0,0),(.atomTrim 3392 9,0,0)],ts:=[1006646784,33045504,125847552,466381824,818688,548149251,55079427,55094787,458537475,1237893123,365703174,59014662,2011699209,1822173705,1320436233,129808905,4430776332,561537036,541880844,497068044,926464524,936683535,230443026,1171831314,298070037,507277845,222607893,1610661909,383004696,88100376,203707416,276847128,1048344600,140032536,1033420824,79448091,1810415643,814758942,260328990,357849630,44066334,1843424286,640186398,59814942,1083752478,301251105,576503841,1122266148,1362129444,173058087,311474727,932756010,359428662,413710902,508870710,72384057,525385791,1082173506,159693381,328771656,147105867,742434894,724346961,446693377,775446331394,14326431749,786432000008,215006576651,414646272014,20907294737,64158695444,123945615383,110276640794]})
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_13

namespace C2Child30_Chunk_14
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 1144, 3520, 3260, 3616, 909, 471]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 487 (.leaf {ix:=[1,2,4,5,6,7,10,12,20,22,23,24,25,26,27,28,29,30,31,32,33,34,37,39,40,41,42,43,46,54,58,59,60,62,63,64,65,66],sq:=[#[64,-27,0,42,-71,38,100,31,-63,-65,31,-61],#[49,-100,-8,48,6,-7,33,1,13,-1,15,-62],#[-42,30,22,53,-26,42,-27,-11,100,-15,10,-43]],ps:=[(.pivot 3616 3,24,26),(.pivot 471 3,26,24),(.pivot 471 9,26,23),(.pivot 487 11,27,13),(.pivot 481 11,27,19),(.pivot 485 11,27,19),(.paired 554 21 #[50,100,50,100,50,55,50,50,50,47,50,50],0,0)],ts:=[81056256,4746243,14184963,134533635,11065350,217101321,48795660,37770255,14980623,144743439,5555727,4769298,46456338,117216789,70038552,3201051,121161246,8670753,72376353,214729761,11060769,110939169,331144737,10243620,23617572,11833380,4773924,837159,35426346,77121069,13426221,18912816,160487475,82621494,169133622,60612150,35426364,10269759,84183618,2405442,97569861,60612165,44863560,27563595,84188235,3187275,43299915,78693963,7918155,12638283,92069451,13420113,12629076,1619031,2413146,7919706,10277469,3199584,44095584,16568931,6346851,102293097,24436332,14155777,19660804,22806535,78643200002,5566365701,2662072328,7311458315,40930639886,6712197137,405798932]}) (.split 359 (.leaf {ix:=[2,3,7,8,10,12,19,22,23,24,25,26,29,30,31,32,37,38,39,40,41,42,51,52,54,57,58,59,60,62,63,64,65,66,67],sq:=[#[-2,100,17,-44,-65,-47,-70,48,-22,1,67,30],#[100,-93,3,74,-68,-58,12,58,5,-7,96,-89],#[58,10,15,-6,20,3,-35,-100,7,-65,36,7],#[20,-78,-80,73,38,62,81,24,7,-17,-4,-100],#[78,-100,79,80,-53,-92,-54,-39,92,-13,65,-36]],ps:=[(.pivot 3616 3,24,26),(.pivot 471 5,26,27),(.paired 674 29 #[50,100,50,50,50,78,50,1,50,50,50,50],0,0),(.thin 487,27,0),(.pivot 455 5,26,27),(.tangent 417 2112 35,19,0),(.paired 674 29 #[50,100,50,50,50,55,50,59,50,49,50,50],0,0)],ts:=[8358214656,536363520,11659670016,425502720,10890554880,5463390720,2148581376,2391570435,1616948742,5668652550,3898392585,3208661004,6216003084,16912272396,1766357007,10424205327,4392262674,4449672213,2311352856,16533204504,21209303067,27982863387,1966911003,15091676187,1009797150,5781894174,55885854,1121504286,4151600673,3090708513,5678088225,31529659428,2311372839,3277893162,1336963629,3305413680,2106115632,4834226739,13887642678,1568197686,6045332025,3959715897,10193763897,4207461945,7798290492,8752234044,3985681980,93631548,1874107458,159685701,6147578952,651205707,2730533454,545831502,7672479822,3414735444,3019161684,5432719959,2190262359,8197033047,5370596445,1898497632,1489552995,678690817,832831492,1535901703,1141899274,607125517,7864320000002,1729661239301,9931849736,526666432523,1425830313998,468024557585,33443020820]}) (.split 1125 (.leaf {ix:=[2,3,5,7,10,11,12,19,23,24,25,26,28,29,30,33,34,35,36,38,39,40,41,43,44,58,59,60,61,62,63,64,65,66,67,68],sq:=[#[-4,13,-14,77,-47,88,37,7,21,13,-65,-100],#[-65,50,55,-85,-5,68,26,-24,-70,25,-100,58],#[55,3,1,56,-81,22,0,-32,54,21,1,-100],#[-31,12,-77,33,7,75,32,73,-20,88,-97,-100],#[-86,34,89,-84,0,33,10,58,-74,34,-53,100]],ps:=[(.pivot 417 11,5,19),(.pivot 3616 3,24,26),(.pivot 471 5,26,27),(.tangent 2720 1344 38,0,0),(.tangent 3392 672 40,0,0),(.paired 674 29 #[50,100,50,50,50,61,50,50,50,54,50,50],0,0),(.tangent 43 324 38,28,0),(.paired 538 161 #[50,100,50,100,58,50,50,50,50,57,50,50],0,0),(.paired 1560 39 #[50,50,50,100,59,50,50,50,50,54,1,50],0,0),(.paired 674 29 #[50,100,50,50,50,63,50,22,50,53,50,50],0,0)],ts:=[45606799872,28855021056,41209870851,13282874886,55388421129,9853251081,8636648457,16948449801,95414693388,41338060815,25990038546,5559332370,2729754645,32147025432,277008895515,322408060443,11028180507,27181495323,34369491483,24874864158,31905578526,29182954014,2719526430,37823467041,492335649,2286191649,22105863201,30828940836,43022593572,224000243751,51240811047,3200030250,40684535850,758169645,36702819888,38443980339,5598658614,137259947580,35111089212,40457261628,643333695,43032020031,28232157762,6026466882,6585632322,9574861890,14400410178,7662256197,63557910600,29230931019,93311772747,66437823051,38291423307,5589224523,36116938833,55684938327,4074553431,38094818394,20888469597,15417266781,3859862112,10821358179,29469179905,17905483780,22237151239,21963472906,1143472141,14538902863874,78643200000005,7739975663624,1411902603275,2171785445390,12924223505,2354234523668,37232836631,1227620378,326318161949]}) (.leaf {ix:=[2,3,7,12,16,23,24,25,26,27,28,29,30,31,32,38,39,40,41,43,44,46,48,49,57,58,60,62,63,65,67,68],sq:=[#[-15,-64,-60,35,69,52,100,-1,-7,-4,-66,-19],#[58,-59,13,9,70,-34,-58,-100,21,4,-12,22],#[-23,-36,-4,100,-40,52,81,39,26,-5,-52,-52],#[25,-7,23,21,-72,-58,-45,100,38,51,92,-43]],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 3616 3,24,26),(.pivot 471 3,26,24),(.pivot 471 5,26,27),(.tangent 3392 672 40,0,0),(.tangent 43 324 40,28,0),(.paired 674 29 #[50,100,50,50,50,72,50,22,50,45,50,50],0,0),(.cut 303,0,0),(.tangent 163 324 38,27,0),(.cut 431,0,0)],ts:=[5240022528,2583456768,2358551040,3853529091,4580206083,2283041283,7731460611,1564224006,2470981638,5368212489,6771217932,11489011215,2485166607,1399105551,2405738514,15328363029,4666709013,10586187285,4584940053,14306029077,1069595157,25846891032,3795343896,1285843992,265855512,1683777051,5633241627,4293966363,9720316446,10837860894,14667761697,7462480929,27327773217,23096759844,1354277412,10414763556,6691788327,10450149927,741649962,4584153648,4860980784,3771754035,12254997555,748723251,2452136499,5620674099,8279603763,5663921718,2263397430,858041913,3733240377,1173401148,11400943167,5578987074,512792133,808490568,9873698379,1560327243,12419381835,3732450894,1288223313,3557079636,5696171607,806092801,1918107652,2709258247,1571291146,1500429680642,2727084294149,7864320000008,1765308629003,1328979640334,696073322513,740041162772,21604073495,1989388271642,3339190301,242107023392]}))))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_14

namespace C2Child30_Chunk_15
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 1144, 3520, 3260, 3616, 909, 3624]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 1269 (.split 447 (.leaf {ix:=[14,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,39,40,41,42,44,46,47,48,49,50,51,52,53,54,57,58,59,60,62,64,66,67],sq:=[],ps:=[(.pivot 3392 9,17,28),(.pivot 3584 6,18,28),(.pivot 469 1,20,26),(.pivot 3520 9,22,28),(.pivot 3616 6,24,28),(.pivot 3624 1,26,20),(.pivot 3624 6,26,28),(.pivot 447 9,28,17)],ts:=[48311802260074508217835619328,92178124830186120949694235651,352647582284198876708509613574,43914290063716991077913253894,210237619459526444917482117129,44295248168982570313627751436,194725585010056824496676964876,3022600344463066279710844431,64440476352788774597871825423,33454544703433232657739184143,139402784718777628105094762511,67960322086734872501878315026,80659373193682092425748691989,68424806352432587310454834197,31296557553489866028937704981,11136857606424829491180225048,27394341016745308438816401432,5484239184593989500716247576,24853743802485142778466596376,37461062507587833452191302171,50522227928808395459505744411,17345481695262930772596684315,18994519097059034021165560356,9366308885132244519437262372,18994519097059034021165589540,25114560822249210611088029220,21419704286160893123210833959,5014692818711869532150215722,115139130733693681923194927658,53224434895409351771298253866,42270214396653861783711315498,5163586544365980933855145005,48311802260074508217835645485,16370192587225648075433338416,14036454529257844704477734451,77078070696892982673090316857,65528784205469137755464325177,108128270163683626727768102463,39989816047048301528802719295,15665527474314992204926198338,27851765002312754766505619010,16879285120990728697538201154,15690473050215543041006026821,7408546999389722016850437189,81338191630830279155594090574,138556475999027328155733261390,56768378599348233181003831377,50231977943591233855291456593,101423600960992981395033348180,11156095982375465168339008599,267812619198817642948558912602,53315249404070777422302477405,85697636917808248611019216992,3699138421091438524681485408,9672911408492335156002871398,61781448619476403895068327014,37744743698697668319196016745,9450786764983635689575809024002,78431919358411497869520194764805,37251529435390209584742059212808,45695235529661223860100189388811,37215610537477803503289945292814,79140727873435288986925085491217,3205568451827959602847993036820,72486517410160060226081705164823]}) (.split 3614 (.leaf {ix:=[7,10,12,18,19,20,22,23,24,25,26,27,28,30,31,34,38,39,40,41,44,45,46,48,49,51,52,53,54,55,57,58,59,62,66,68],sq:=[],ps:=[(.pivot 417 6,5,29),(.pivot 417 11,5,19),(.pivot 449 5,6,29),(.pivot 469 1,20,26),(.pivot 3624 1,26,20)],ts:=[14180352,57421827,11026947,242245635,156549123,5518854,60584454,14968329,29127180,29111823,81028626,103051797,160479768,19691547,32277531,16550427,38573595,9477147,27566619,66104859,8696859,8698398,13416996,80243751,5552679,13417002,838701,18112560,1608243,9477171,62942262,5534262,36994617,823353,51156537,22851129,18920505,1623609,14989884,95212095,22067778,15780933,29938248,48024651,30723153,136100436,8703063,6345303,40946778,102290010,91273821,56676963,2411622,78643200002,37452251141,6061031432,9363259403,57485033486]}) (.leaf {ix:=[2,3,5,6,7,13,23,24,25,27,28,29,30,31,32,38,39,40,41,42,46,58,59,60,61,62,64,66,68],sq:=[#[84,48,74,44,33,43,-71,77,-51,27,-100,-97],#[-55,24,-83,0,-39,76,-74,51,-96,100,64,15],#[55,80,48,0,39,39,-100,-10,-36,5,-95,-71],#[-12,-51,-85,59,-60,-10,-74,-57,28,72,100,12],#[-33,-9,29,11,-34,18,-92,-100,4,0,67,82],#[10,70,-12,57,32,52,-100,-26,-2,26,-94,-56],#[26,-50,-39,14,-97,-12,43,-5,33,29,100,-43],#[95,-69,-41,-8,-21,-6,100,36,-72,4,43,-44],#[0,4,99,-24,39,-53,78,87,36,-44,-100,-18],#[28,68,-16,60,0,70,-73,100,-64,69,-70,-96],#[-83,0,21,2,-25,-20,-54,-31,23,-3,48,100],#[9,-53,-68,-5,-55,8,57,5,-18,26,100,-1],#[-24,31,-82,41,17,85,-100,17,-93,91,-15,-1]],ps:=[(.pivot 469 1,20,26),(.pivot 3624 1,26,20),(.pivot 481 11,29,19),(.paired 674 29 #[50,100,50,50,50,49,50,43,50,50,50,50],0,0),(.tangent 2720 1344 40,0,0),(.tangent 3392 672 40,0,0),(.paired 674 29 #[50,100,50,50,50,54,50,49,50,50,50,50],0,0),(.paired 674 29 #[50,100,50,50,50,52,50,54,50,50,50,50],0,0),(.defect #[3,0,3,0,0,2,1,0,1,2,4,4],0,0)],ts:=[386714582016,758824326147,83981523459,1601137041411,477066192387,174342572547,1071535661571,470748014595,159995690502,1793836475913,3501126090249,672467003916,155750532108,180446859276,1199278953996,206158471695,3054572699154,251228889618,1264404937749,1695736152597,1353227721237,108688860693,1754543193621,958396408341,938515408917,19618372632,244672390683,200563006491,608213157918,121860025374,356190813726,16048751646,83979967521,385752006183,408523940391,326666591274,458439553581,1046981680173,806601653808,862396640307,295311545907,206559542838,764211403830,1006588174902,444472533561,11202756156,2738526125631,350703092799,816387234879,1093025702478,468041902158,86609756161,41058041860,158381113351,85242937354,416665042957,71668334608,33652998163,206427389974,99620487193,80507043868,297822584863,218853015586,55225614373,86067946192898,475087730638853,786432000000008,452585324555,33336305123342,16432821436433,3713536622612,2760370028567,794754023450]}))) (.split 3668 (.leaf {ix:=[2,3,5,6,7,8,10,14,18,24,25,26,27,28,29,30,32,33,35,37,38,39,40,41,42,47,49,57,58,59,61,62,63,64,65,66,67],sq:=[#[-100,9,38,-34,34,34,14,30,-54,30,-16,83]],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 469 1,20,26),(.thin 427,28,0),(.paired 674 29 #[50,100,50,50,50,65,50,18,50,46,50,50],0,0),(.atomTrim 31 9,0,0)],ts:=[138436608,143947776,171475968,174643200,136889859,93611526,132165126,208425993,518313993,975997452,270580236,792774156,59811855,318558735,4769298,17355285,43296792,81804315,77091867,62937627,163602459,99125787,246955038,460896798,22070814,44878878,766027809,79483425,98322468,167542308,201360420,125882916,116427303,113293863,121139754,353144874,59819562,480565290,144754224,33083958,170691132,25989180,277661244,191135295,7910463,26781762,5552706,257217090,10259013,18922053,220254792,165193803,10277454,483698769,612673620,26790996,276877908,154971735,77902935,103859799,59824215,313841754,430232157,701552733,49599072,258791529,207618049,92857171970,185449316357,50433884168,786432000011,1727791118,50554208273]}) (.split 4000 (.leaf {ix:=[2,4,7,10,12,16,23,24,25,26,27,28,30,38,39,40,41,42,46,48,50,54,56,57,58,59,60,62,65,66,67,68],sq:=[],ps:=[(.pivot 31 6,0,29),(.pivot 469 1,20,26),(.pivot 427 11,28,19),(.pivot 4000 6,29,0)],ts:=[10229760,10245120,127426560,4763139,23608326,40911366,26760198,4756998,51158022,114860550,422361606,10245129,3978249,88872972,36212748,41725452,28359180,74747919,14979090,233581077,205271061,44845077,38556693,427057173,11056149,20485656,45657624,184831515,83400219,93629982,4735521,132931617,28336164,26758695,73159719,18912807,36221994,96778797,111697968,58232880,94410288,26783280,45659184,46447152,2403891,104632374,27562041,36212796,37785663,34639938,48009285,22851144,60601419,84979281,8695380,2406999,80262234,46447197,27337949186,29083041797,28519956488,78643200011]}) (.split 3872 (.leaf {ix:=[2,3,12,16,21,22,24,25,26,27,28,30,33,37,39,40,41,42,43,48,55,57,58,59,60,61,62,64,65,66,67,69],sq:=[#[15,91,0,-69,-33,-94,-80,74,-1,-13,100,8]],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 469 1,20,26),(.pivot 427 11,28,19),(.pivot 95 7,29,30),(.pivot 3872 7,30,29),(.thin 4000,29,0),(.thin 2529,19,0),(.paired 674 29 #[50,100,50,50,50,67,50,1,50,51,50,50],0,0),(.cut 571,0,0)],ts:=[103025664,49559040,801792,28328448,3955200,32268288,814080,83378691,117987843,32268291,14195715,22067715,49586694,5551110,146323974,206078985,50365452,18135567,39338514,16561170,73179669,2380824,26761752,40929816,159685656,32289816,49586715,70037019,217102875,203719710,92047902,5551134,122706465,109340193,30706209,3190305,13416993,7102500,21267495,197417517,8675373,93620781,1612845,164399664,59020848,14982192,66888240,27569712,334281264,331121715,24419379,212384307,7111734,11831862,2393145,73958460,1606719,18915906,31504962,31492677,9474117,182496846,99924558,19703889,25213521,28357719,29932125,17301505,4068999170,16644833285,7537950728,32710066187,56494915598,58727596049,78643200020,43043782679,197394458,3297509405]}) (.leaf {ix:=[2,3,6,7,12,15,23,24,25,26,27,28,29,30,37,40,41,42,43,46,48,54,55,57,58,59,62,64,65,66,67,68,69],sq:=[#[28,58,0,-50,-33,-82,-80,65,1,-7,100,-11],#[-25,-33,0,-100,25,22,24,63,-58,79,-14,-10],#[28,-3,-2,100,-21,24,-19,2,17,-24,8,-32],#[-100,-67,11,39,-42,77,-50,-17,-31,87,29,79],#[-9,-37,-56,-13,-82,-19,-39,18,-14,100,93,-10],#[-6,-50,51,15,-26,79,-40,-100,-5,93,-95,-20],#[-12,-93,-44,-2,-15,14,-26,-38,-25,100,20,1]],ps:=[(.pivot 2464 0,14,19),(.pivot 3616 8,24,30),(.pivot 3624 8,26,30),(.pivot 427 11,28,19),(.pivot 223 8,30,24),(.tangent 3392 672 39,0,0),(.paired 554 21 #[50,100,50,100,50,63,50,50,50,51,50,50],0,0),(.tangent 417 2112 38,19,0),(.tangent 2720 1280 36,29,0),(.tangent 289 2240 37,19,0),(.paired 674 29 #[50,100,50,50,50,52,50,27,50,48,50,50],0,0)],ts:=[405035520,960258048,439643136,245409792,438842883,928799235,2192596995,336619011,972844035,288658947,448307715,169883142,670060041,262691337,449866761,1380229641,191121420,77878284,1189125132,131371023,659048466,1277202450,20459541,769932309,529290264,520656408,295716891,94393371,380673051,817148955,38556702,711759390,1912647198,820267041,174609441,99916833,4445723172,754999332,1384164900,1991293476,3544498212,1193054250,45637680,2207553072,1425056304,438873648,250122294,1533579321,140021820,795906111,646484034,854888517,427860552,1370798664,778616904,1864670283,199008846,1855237710,323272782,917024340,32243713,165937156,1270874119,1223688202,1079771149,88866832,1011351571,90545061890,786432000005,502264233992,163639197707,423396900878,32832749585,1321992212,120064573463,76302778394,31171805213,2157183008]})))))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_15

namespace C2Child30_Chunk_16
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 1144, 3520, 3260, 3616, 3186, 4032]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[3,4,7,12,13,14,15,16,19,20,23,24,26,29,31,33,34,35,37,38,40,42,43,44,45,46,47,48,49,50,51,53,54,56,57,58,59,62,64,65],sq:=[],ps:=[(.pivot 31 5,0,26),(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 1630 0,19,14)],ts:=[468718080,44841984,2339652096,4737024,71619072,44095491,126647814,246958089,2003062281,255618057,125862921,167540748,556827660,29942796,302023695,315393042,583566357,110917656,288654360,29157912,110917659,735347742,1432109601,1208767521,3025433121,225759777,1531238433,1282727457,195841572,173832234,291820074,395633706,664594986,217895469,177007149,540338736,283169331,221832243,8678454,44095545,102274620,66100284,194294844,289454652,191152188,161270844,61377090,196666440,685036107,36234315,95216718,248566353,123528276,438889044,63759447,96791130,409789533,512027229,64545888,383052384,244640355,226546278,64545894,8707692,786432000002,481104494597,227856875528,14907605003]})
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_16

namespace C2Child30_Chunk_17
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 1144, 3520, 3260, 3616, 3186, 63, 471]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 543 (.leaf {ix:=[2,3,4,6,7,12,15,20,23,24,25,26,27,28,29,30,31,32,36,37,38,39,40,41,42,43,45,54,58,60,61,62,63,64,65,66,67],sq:=[],ps:=[(.pivot 2464 0,14,19),(.pivot 3520 5,22,28),(.pivot 3520 9,22,26),(.pivot 3616 3,24,27),(.pivot 63 9,26,22),(.pivot 471 3,27,24)],ts:=[249321984,601675779,47212038,47236614,239917065,2243698188,769148940,122720268,87332364,414497292,1108916751,1421125650,50374677,389331480,1344033819,1489545243,880038942,174621726,8698398,295752222,467974689,289433124,792775716,384620580,430221351,599308839,2058115626,2401795626,1502120490,1494276138,771512877,88112685,670860333,3328223277,115656237,1020842541,1043638320,304396848,702317619,795916851,486058038,142379577,158902329,47236665,771528252,74761788,1127777343,7128639,165971010,1070384706,44094018,1655474757,286298181,1556392005,37796421,766821957,371246664,244632651,84985422,52734033,125087316,1771885140,162055770,248563293,589092957,2514278496,487641702,766826598,295752297,877713516,392326545410,371037044741,531544670216,786432000011,363805016078,221712482321]}) (.leaf {ix:=[2,4,5,6,7,10,12,20,21,24,25,27,28,29,30,31,32,37,38,39,40,41,42,43,58,62,63,64,65,66,67],sq:=[#[-20,-19,-22,-3,46,-77,85,85,34,71,-2,-100],#[-12,-6,-30,-1,22,-72,74,78,45,69,-14,-100],#[33,-7,30,21,-22,65,-100,-50,-61,12,-14,15],#[-62,-36,-49,-33,1,-59,100,49,71,-25,50,37],#[34,-18,35,-19,-19,53,26,90,24,-56,-100,17],#[1,-15,11,-14,4,24,-40,-41,-50,-39,10,100],#[-18,-6,-16,14,16,-81,100,56,-20,81,-15,-56],#[-1,-23,-6,-31,-24,-76,98,-100,94,-73,100,9]],ps:=[(.pivot 3520 9,22,26),(.pivot 3616 3,24,27),(.pivot 63 9,26,22),(.pivot 471 3,27,24),(.pivot 3552 0,28,19),(.pivot 2528 0,28,19),(.tangent 2720 1032 40,27,0),(.defect #[3,0,3,0,0,0,1,4,1,2,4,4],0,0)],ts:=[4068243456,16189522944,7946915331,11430030339,10462726659,118906965510,35877053958,35818080774,241279733766,124589744646,108567768582,8417227782,6569081865,41511051273,84638988300,121840370700,30312265743,75951266322,12224328210,168331797,8358236181,36429926424,127052060184,42568006683,15722365467,419152547355,166716541467,405166657563,27628182555,48135971355,62836746267,41496115230,86923562532,20919112740,21124376100,68225372196,15489603108,32704605732,1929153066,3020729898,5568760365,30486859821,18134373933,11842924077,72833872941,9790336560,8708193843,20728022067,14809331766,21732297273,5921084985,5077246521,4120948281,97043395641,13246691388,50541657660,43382770239,42634090047,1362144837,7942963201,11917590532,9820176391,10268442634,6557270029,124269625360,1120665619,45586317334,24566399238146,78643200000005,37934779072520,21401441402891,11014113853454,54672970481681,2499110240276,728840798231]}))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_17

namespace C2Child30_Chunk_18
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 1144, 3520, 3260, 3616, 3186, 63, 3624]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 3610 (.leaf {ix:=[2,3,4,5,6,7,10,14,19,21,24,25,27,28,29,30,32,33,36,37,38,39,40,42,43,51,54,58,59,61,62,63,64,65,66,67],sq:=[#[17,-92,-91,55,100,-7,74,37,-6,11,-33,-17],#[-6,30,-66,81,-78,2,25,44,44,-49,100,-42],#[-100,71,-12,-31,1,-86,72,62,85,-9,-70,61]],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 469 1,20,27),(.pivot 3520 9,22,26),(.pivot 63 9,26,22),(.pivot 3624 1,27,20),(.pivot 453 5,20,28),(.paired 674 29 #[50,100,50,50,50,51,50,47,50,47,50,50],0,0)],ts:=[1068807168,69225987,233594883,211599363,243027462,921729030,1801752582,65324550,67674633,844677129,354729996,1193071116,766786575,1230802959,1031844879,77902866,1332257301,493913112,943759899,806112798,153384990,176209950,927229473,53523489,198202404,665346084,1731754023,705466407,865903143,1070387754,725113389,1509216816,309888051,398770227,828951603,642568755,92054070,95192121,845448252,788041788,239107647,291029055,26772546,471894594,285513282,1601218626,97562178,187216962,70041666,186438210,113287749,419996232,1010615880,873767502,327983697,1020831825,305971284,315408474,294177882,1076679258,974443101,147113571,324850275,635490918,1049940585,35389441,53477380,143130631,428683296770,22653173765,430119321608,65319469067,82323701774,77322780689,786432000020,2459172887]}) (.split 351 (.leaf {ix:=[2,3,4,5,6,7,12,14,16,20,23,24,25,26,27,28,29,30,31,32,33,37,39,40,41,42,43,50,54,57,58,59,61,62,64,66,68],sq:=[#[-78,39,-70,60,33,-7,60,100,26,21,-75,26],#[-13,12,89,-100,62,27,10,4,-20,48,-84,40],#[18,-76,70,-19,-46,-12,86,100,9,0,22,-77]],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 2720 10,16,29),(.pivot 469 1,20,27),(.pivot 3520 9,22,26),(.pivot 3616 7,24,29),(.pivot 63 9,26,22),(.pivot 485 11,28,19),(.pivot 351 7,29,24),(.pivot 481 11,28,19),(.paired 674 29 #[50,100,50,50,50,77,50,62,50,37,50,50],0,0),(.cut 431,0,0)],ts:=[198991872,58242048,30704643,47235075,12619782,55105542,56675337,105421836,84986892,123520527,213934098,42513426,74761746,39376917,7123992,84194331,143181342,243818529,372814881,105437217,13390884,17347620,73193511,182487594,44878890,77124138,286316589,41713200,91261488,298882608,43299888,13423152,142396467,84194358,94422582,47236665,10275900,116438079,6339135,26774085,128239173,21270600,217880136,11050056,147113544,12638280,12622923,77121099,4773969,10278996,254063703,149474394,18922077,1625181,64542816,26791011,13423203,111728739,53477377,2359300,95944711,17694720002,58993410053,78643200008,28368961547,3579052046,75010670609,15068037140,37204525079,10693115930,25923158045,480509984,16932667427]}) (.split 2680 (.split 1972 (.leaf {ix:=[3,4,5,7,20,21,23,24,27,28,29,30,31,32,38,39,40,41,42,58,59,62,64,66,68,69,70],sq:=[#[8,-47,37,-16,100,-71,91,15,5,38,-63,-29],#[-35,1,-19,4,100,-47,34,-2,-2,15,12,12],#[-91,41,-100,43,63,4,-14,7,-10,44,31,18],#[23,41,-28,5,-28,88,-72,87,-15,20,-100,-44],#[90,-52,97,-68,-47,-43,59,57,44,11,-100,-94],#[-67,-88,-69,-83,-91,5,6,-17,12,46,100,98],#[-86,27,-100,29,31,-11,30,84,25,67,-23,-33],#[18,-64,22,-68,-58,-77,100,48,93,-29,-13,-18],#[-67,-51,-60,-42,-48,-3,-3,-43,-6,25,100,96]],ps:=[(.pivot 469 1,20,27),(.pivot 63 9,26,22),(.pivot 3624 1,27,20),(.pivot 485 11,28,19),(.pivot 481 11,28,19),(.atomTrim 31 9,0,0),(.paired 449 30 #[100,50,50,50,50,50,52,36,50,50,50,50],0,0),(.paired 674 29 #[50,100,50,50,50,57,50,40,50,50,50,50],0,0),(.defect #[3,0,3,0,0,0,1,4,1,2,4,4],0,0)],ts:=[8061725184,2910598656,408179712,11139045888,13313531904,154179072,79437315,25966083,27677716998,15868658694,19487823366,2586602505,3756817929,5234528265,7549787145,236745228,26454011919,22135733775,2922407442,21244437,30863537685,2542551573,8705828373,16802148885,958691349,2831189013,12074130453,5515266072,2901161499,2579520027,572547099,15353541147,14118067227,94391838,374366241,24408609,13238820900,19692286500,1953529380,2531558436,4316762148,17925970980,824208423,269786151,153380403,9805261875,16975163955,11154791475,17012912694,3493366326,3507525174,14044929078,7113273,84973113,5545029,69246027,10223617,41680900,1001914375,13369354,3859021837,5291900944,7533232147,15519449110,1398276121,3630709604354,2450931843077,5050873675784,7864320000011,37963431950,2012611608593,662175764,85917696023,79304589338]}) (.split 343 (.leaf {ix:=[2,4,5,6,12,20,21,23,24,25,27,28,29,31,32,36,38,39,40,41,42,43,58,59,61,62,63,64,65,66,67,69,70,71],sq:=[#[-20,84,-100,3,-2,-2,-66,-91,-9,5,31,17],#[46,-100,-22,83,-5,30,-36,-100,83,-3,58,-86],#[-100,70,-99,40,26,29,-19,15,68,-10,-7,-10],#[4,23,96,-14,-100,22,-27,-50,3,-60,66,3],#[-100,42,56,-56,61,34,-44,40,-19,-15,-25,63],#[37,20,-58,-54,21,-53,-8,-89,-59,-14,29,100],#[-6,85,-76,69,10,91,-100,-52,-4,2,4,-34]],ps:=[(.pivot 2464 0,14,19),(.pivot 1630 0,19,14),(.pivot 469 1,20,27),(.pivot 3520 9,22,26),(.pivot 63 9,26,22),(.pivot 3624 7,27,32),(.pivot 485 11,28,19),(.pivot 3744 3,29,32),(.pivot 481 11,28,19),(.paired 674 29 #[50,100,50,50,50,68,50,39,50,50,50,50],0,0),(.defect #[3,0,3,0,0,0,1,0,1,2,4,4],0,0),(.paired 674 29 #[50,100,50,50,50,54,50,55,50,50,50,50],0,0)],ts:=[398740992,1586265603,15846623238,11676969990,28619867142,11243659782,2880711177,11127250953,6919062537,8988169737,446734857,4136679945,938264073,8050716684,297321999,10292050962,15831701010,445920792,4483467288,22129433112,18400969752,6774365208,5442150936,10926729240,7501819416,8909534232,1177339416,3362016798,7168375326,23658252321,31042864161,7442041377,6937136676,15319744548,33938506791,395610663,2747831847,793545258,5082737712,3469765683,1338534966,18953040441,2135980089,10014457401,27391460409,376751673,905217084,2065204287,534824511,14428712514,2957818434,1528873029,6631245381,2045557320,5788187211,4884578379,3932210787,905969665,3438280708,1064042503,2977431562,1366032397,205258768,2913730579,2886066241538,482960474117,2006204547080,3384107335691,779877089294,3225830817809,3668593606676,7864320000023,4425736519706,35755917341,29143597088,6819151907]}) (.split 2373 (.leaf {ix:=[2,3,5,6,7,20,21,24,25,27,28,29,30,31,32,33,36,37,38,39,40,41,42,43,50,58,59,62,64,66,67,69,71,72],sq:=[#[-4,61,86,-99,-20,-19,-7,45,-100,20,-37,82],#[-88,29,27,40,3,4,-100,-57,42,-27,8,79],#[58,-61,100,-5,-54,-36,3,-56,22,-32,33,-4],#[81,63,70,41,73,33,-100,11,-9,-38,-94,-100],#[-57,8,38,-65,35,-41,37,30,100,-18,-35,-32],#[-61,62,-37,-31,58,-40,26,68,-6,31,-100,48],#[-73,42,100,-36,-8,85,-83,-49,24,22,-39,9]],ps:=[(.pivot 469 1,20,27),(.pivot 3520 9,22,26),(.pivot 63 9,26,22),(.pivot 485 11,28,19),(.pivot 3752 1,32,20),(.pivot 481 11,28,19),(.pivot 1566 11,19,28),(.paired 674 29 #[50,100,50,50,50,45,50,49,50,50,50,50],0,0),(.defect #[0,2,0,2,2,1,0,1,3,4,1,1],0,0)],ts:=[3240935424,9539438595,221793795,15701144067,10139498499,1409324547,1079024643,8570585091,2123417091,1942503942,9894930438,1723871241,5567960073,8090855433,4076911113,1078995468,2835128844,3580674060,4579431951,10256659986,3751297554,692100114,37790226,685811730,7213171221,6228572181,9867394581,33160730133,9824938005,2236657173,37644186645,935887896,1034191899,1416399387,1692452379,3896808990,3567274017,8920548897,4001405988,30796715559,10089964071,162044973,10424194608,2670755379,10899981366,6487316025,13968643647,7839203391,3922773567,29645379138,13890003522,1667278914,1407759426,3029385282,1712887368,10597997643,12132337227,11398596174,2899625553,9691252314,1490288641,3089891332,10943987719,9035317258,1505230861,1310195728,540278803,997876039682,378071678981,1637997084680,7864320000011,7271575191566,3977745530897,614368542740,60561555479,69567774746]}) (.leaf {ix:=[3,4,5,6,7,12,20,21,23,24,25,27,28,29,31,33,37,38,39,40,41,42,43,58,59,62,64,67,69,70,71,72],sq:=[#[5,-24,59,-12,-26,56,-55,-100,32,-26,65,-15],#[99,-59,100,-96,-62,-4,-1,41,-8,13,-42,-45],#[12,47,9,34,32,69,-100,25,-31,23,-62,-43],#[-29,33,-33,18,28,-54,74,100,-28,47,-60,-17],#[75,81,75,80,80,18,-62,-30,-24,-32,-100,-99],#[15,-27,38,-18,-15,59,-56,-100,31,-44,40,14],#[100,-54,90,-58,-67,-20,-20,44,-35,22,-38,-28]],ps:=[(.pivot 469 1,20,27),(.pivot 3520 9,22,26),(.pivot 63 9,26,22),(.pivot 485 11,28,19),(.pivot 3752 1,32,20),(.pivot 1722 11,33,4),(.atomTrim 31 9,0,0),(.paired 674 29 #[50,100,50,50,50,43,50,41,50,50,50,50],0,0),(.paired 449 30 #[100,50,50,50,50,50,57,38,50,50,50,50],0,0),(.defect #[0,2,0,2,2,1,3,1,3,4,1,1],0,0),(.paired 674 29 #[50,100,50,50,50,47,50,40,50,50,50,50],0,0)],ts:=[84832433664,45510838272,92425448448,126210568704,80249856,1643678208,92845056,18322324995,69553654278,60341394438,43044612102,311442441,53966555145,11038390281,3504380937,28623023625,96884504076,51808605708,127966688268,19197639180,78678543,16298838546,17709679125,71224042005,1177324056,1637399064,23529279003,235142416923,270588486171,21125179419,34757196315,98592639012,19647450660,237415205412,38686199844,107412481578,6656389674,180989495850,45510858282,86402178090,189950114346,999598125,5891979312,67691378748,9268134972,184255547964,7234434108,35608115772,175913077311,57904240191,11438693439,16474219071,327200319,34912908351,75466848831,1869393477,228896328,696778753,1785200644,32367968263,4809031690,9324724237,32008568848,1432092691,6610480791554,12722473009157,4261391892488,78643200000011,43770629062670,592672456721,4275088392212,34383593495,111507406874,339441352733,333242695712]})))) (.split 463 (.leaf {ix:=[2,3,5,6,7,10,12,20,21,23,24,26,28,29,31,33,38,39,40,41,42,43,58,59,62,64,65,67,68,69,70],sq:=[#[16,100,14,44,-14,99,-84,-62,-73,20,-70,-6],#[61,-8,-54,-3,-38,-31,40,69,-6,68,22,-100],#[97,-47,100,-47,-84,32,34,-49,-23,-9,-23,0],#[-2,12,1,13,37,47,-75,-100,-18,-34,10,28],#[1,-55,4,-52,37,-78,42,-26,48,-84,100,43]],ps:=[(.pivot 469 1,20,27),(.pivot 63 9,26,22),(.pivot 3624 1,27,20),(.pivot 3624 4,27,31),(.pivot 485 11,28,19),(.pivot 3744 4,29,31),(.pivot 481 11,28,19),(.defect #[3,0,3,0,0,4,1,4,1,2,4,4],0,0),(.paired 674 29 #[50,100,50,50,50,47,50,25,50,50,50,50],0,0)],ts:=[1321230336,1940941824,4396173315,6323715,3953428995,31895356422,14029985286,88905225,4962410508,12614403084,7510462476,16987762188,2414380047,545828367,2476498962,2667612690,3674244117,1716031512,861176859,610309659,9199701534,1575247902,19598705694,1793101854,758945310,25191031326,946899489,10117479972,581208612,2916920868,10632582183,2271243303,2288563239,1997558826,1770283050,7131393066,15109751850,3951857706,5063087658,2701433898,3773328429,3299109936,1989703728,1927589427,5813333046,4030499382,4637626422,5162964534,4328566326,2931064377,9718760505,2466283068,5775593532,4028929596,2936578620,606374466,3961293381,961061445,11065144389,334279752,1982641236,4156339287,12582913,3932164,4116971527,7444365322,1523318797,794787053570,482949464069,2349103841288,1865526804491,7864320000014,2566848774161,3543662612,27107524631,53633875994]}) (.split 4000 (.leaf {ix:=[12,13,14,15,16,17,18,19,20,21,22,23,24,25,27,28,30,31,32,33,35,37,39,40,41,42,46,47,48,49,51,52,53,54,55,56,57,58,59,60,62,64,65,69,70,71],sq:=[],ps:=[(.pivot 31 6,0,32),(.pivot 469 1,20,27),(.pivot 3520 9,22,26),(.pivot 63 6,26,32),(.pivot 63 9,26,22),(.pivot 3624 1,27,20),(.pivot 485 11,28,19),(.pivot 4000 0,32,19),(.pivot 4000 6,32,0)],ts:=[74360691395936016894020089344,24735701615064065551314733059,20813138549514249834804045315,49442426511056461265331323907,8566199695402703440513615878,62180549856136778968996010502,120780957072803357271178364937,23489774367026431960761263625,59349306711563300919136292361,76158756189775195434274292748,151488730067087716042194063372,60015783708326275477709839884,52679228667152754910024470543,234570597142483033175026065426,75579866201237626237608814101,124402526305219098273462125589,45834604168829042068329366552,87157973919266387325119159832,58241300586743990933356841499,31303900884593438748158496798,1100573615750345785180440609,10024028301770829413908280865,41381571581839625821500252708,167972699653987998880820689956,83983805541677267998759518756,15586247540931534933472097319,4487136387795896435186122791,125411739451190299559353970727,16244285615362642011362491431,27231970956679133572204890666,19452358610184899733435230253,39293420872741157293309100589,38577922536430401862710119472,88593366647773027598296212528,57845766941484184247262571056,86483314201743862417519074867,4722951345855934646911560243,46693008036109274066177816115,113006617820453168368739986998,105706261626551949091405885494,14145294862472165382779109942,1534874221369246312411726905,73137534990136997684057244732,39319822402355650082453360700,64981691815975940138314292796,108896814996738466912596450879,49547508285175165993460239935,64542330820179093158717079618,44810901247242376206574740546,6868466209058476669519594050,141511125097435833982764779589,27231970956679133572204916808,15170521040617109851100739144,167644842685171287483998072907,111836497357978297543931524683,49617355358824610341601740875,74083120704459392497090616910,11550146928797107909794258516,137111701312901367682380664413,113434260827220203938578488931,72762200531798436173729042025,85546214707094857157050424940,164437316270539388977486302828,96456609617003299866113841561602,51841851268956959466513550540805,29532767916585797401434705100808,41785696844139854225834665574411,83369953124722302538671665971214,55048353741392774949767636582417,36678876493493791464833522073620,28797073696668240625904123904023,2552135465424975880419016704026]}) (.leaf {ix:=[2,3,5,7,12,20,21,24,26,28,29,31,32,38,39,40,41,42,43,58,59,62,64,65,66,67,69,70],sq:=[],ps:=[(.pivot 3520 9,22,26),(.pivot 63 9,26,22),(.pivot 3624 1,27,20),(.pivot 485 11,28,19),(.pivot 3744 8,29,32)],ts:=[11933974282752,1745002192896,267338930691,822835172358,7664508105222,102148898310,3009418920966,4757238091785,7664508115977,1332980233740,2425307553807,3587600563218,9782673824274,2539121578002,4148067841557,1080243801621,2209733959701,3112708108821,4665850756629,1242727744533,4380297300501,9613920474645,833596726293,3726851716632,54300797979,7475539505691,54997579803,5169299357211,3702785349147,5173195349019,3886834017822,65128384545,6087502745121,666513724449,13836236124705,9463897554465,3846977651745,5566515158049,2286514890279,3034740449322,2306463522864,4867235541552,209494505520,4656325492272,1033233269808,1033565936688,1162554928179,13568897217075,521541287475,2277205120563,1366352501811,3514510385715,218034811699202,1553331388416005,53467781529608,3828943631155211,4417825957478414]}))))))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_18

namespace C2Child30_Chunk_19
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 2951, 4048]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[13,14,15,16,17,19,20,21,22,23,24,25,26,27,31,32,33,34,35,36,40,41,43,45,46,47,48,49,50,51,52,53,54,55,56,57,58,60,61],sq:=[],ps:=[(.thin 2465,19,0),(.pivot 31 5,0,22),(.pivot 43 2,1,22),(.pivot 1630 0,19,14),(.pivot 4048 5,22,0)],ts:=[20096862582325359138401091814714368,40276655648200026516631149160183299,26947442596947416198383061516213763,95462858468120325691283312404890630,2839663391529036551883084275936265,48067752514908734239084451463201801,131694678053918730991312742372098572,6212509302779270029924397324732940,108869096359717272638384210863756812,18967332276455348668785355456551948,1862771266685020417077087122279436,10051295226957806418265839746735631,21884652559274674231791910278718479,448793465952170367926325661957650,502509490153748636537605217860629,11564497348725577345430136016634901,61861151469816667347976343003366424,24686644364265646615595784716966427,89021827252468071687168970142562843,90499992115288334789377337296214043,480537027680076850813870704448542,23772233238640750688593294314745377,7842018497874655745813356549787172,36893458126580225313195221009359914,1984175268454268353329687391402032,1970051639575201693683511342433328,6850580014622057059981969701525555,18231057883399152330934762459946547,16603637687161676183115349504859190,23071155170443500857208942782103606,5824512939004196237031371243573814,23443125856049911592067596078343225,5103097139880620197838902001705532,487818984730619965137310502128191,2376838765912920634104136335407679,3227250992286135018689832104790594,17336402081717215442563446394106946,16217679294483823967564034225002568,4986996288351696652299790850514504,38226183175004450314446863833556040,7234685575523336960322951000938574,6505044026974841158052050875244110,928193637290729031323457237866577,6967757386596187005926746993517649,11956253362614216714871521706040916,3389269718870232132345085388448852,25562416196236191902114463901344858,8545781212180791077986116894775389,288149920385746692713533833272925,12109069720275935058133088187245661,3707199602928834759618984699549792,10001377534470015968223638323256928,17987424519196027243248272729760864,8461918028617127071669309931576931,32567566419420778104134690616170601,42854725799992734743430032149767273,87126220261585224961091199062507520002,193671202482139363190236241303961605,95095525978124133305030803433560473608,3959325704872433523875506642590105611,1755726189711489215775398542757068814]})
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_19

namespace C2Child30_Chunk_20
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 2951, 47, 1206, 3880]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[2,3,8,9,18,19,22,23,24,25,26,27,28,30,32,33,34,35,37,38,39,40,41,42,43,58,59,60,62,63],sq:=[#[33,-38,-3,-100,78,-8,-60,-72,-59,36,28,40],#[-70,55,53,5,-3,6,-25,-17,-29,-99,10,100],#[-28,9,12,-70,100,-22,-76,-60,-5,-43,40,87]],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 1630 0,19,14),(.pivot 469 1,20,24),(.pivot 213 1,20,24),(.paired 674 29 #[50,100,50,50,50,60,50,43,50,53,50,50],0,0),(.paired 1348 27 #[50,50,100,50,50,50,52,50,28,50,57,50],0,0)],ts:=[26758656,30698496,162822144,59019264,21275136,66087939,99913731,24422403,234385926,148667910,170694150,45654534,56667654,280014345,105424908,35423247,45651474,66101781,83406357,10237464,117193752,149460504,114860568,121155096,48786459,235186203,35426334,397175841,106199073,305963553,6334500,81808935,6325287,23632935,94414890,7907373,79468080,48803376,19699251,23622198,161250870,52724790,363370038,362589750,78684729,103056444,158900796,46444092,33062463,64521279,44868159,55093311,94408770,69244482,292592706,213166146,99135042,276862533,372022347,215523915,85764171,44866638,109357137,405843537,58240596,129805911,11010049,3145732,53477383,2948333570,75296145413,9821749256,78643200011,55997104142,618922001,636223508]})
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_20

namespace C2Child30_Chunk_21
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 2951, 47, 1206, 215, 1117]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[2,3,7,16,17,23,24,25,26,27,28,29,30,32,34,37,38,39,40,41,42,43,48,49,56,57,58,59,60,62,63,64],sq:=[#[25,54,0,23,-67,15,-71,-95,62,-40,100,-7],#[-24,5,22,47,47,-20,-100,-48,64,-46,30,31],#[-100,10,-43,0,-56,63,-40,-43,-20,96,-3,64],#[87,100,-61,63,-29,38,-64,-41,-47,-1,-38,-67]],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 1117 5,25,21),(.thin 2978,25,0),(.thin 3880,24,0),(.atomTrim 3392 4,0,0),(.paired 1348 27 #[50,50,50,50,50,50,72,50,33,50,44,50],0,0),(.cut 95,0,0),(.tangent 2336 1544 36,24,0),(.paired 674 29 #[50,100,50,50,50,54,50,44,50,52,50,50],0,0)],ts:=[409741824,99107328,937454592,254062080,626833920,141577731,57435651,194276355,839949315,176168454,702294534,120347142,1316511750,411331590,270561798,394833414,2272836102,14985225,489990156,185614863,455387151,1035747858,495481362,1308662802,998785557,239102997,1018469397,529311765,41705496,711763992,122700315,52709403,204492315,105421851,136880667,189574686,1473802785,331917345,188001825,326415393,29927466,124285485,187200048,377535024,594571833,83394105,186425913,270575673,277653564,172268610,341351493,603233352,238328907,87337035,793549902,30715470,22851153,15774801,229685841,337423956,8698452,3145729,94371844,244580359,38535178,94025809922,168214659077,19069403144,786432000011,41017933838,515899409,551288852,2002255895,22549364762,2371092509]})
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_21

namespace C2Child30_Chunk_22
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 2951, 47, 1206, 215, 2978, 3624]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[2,3,7,8,12,16,17,19,23,24,25,26,27,29,30,32,34,37,38,39,40,41,43,53,57,58,59,60,61,62,63,64,65],sq:=[],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 1630 5,19,21),(.pivot 1630 11,19,5),(.pivot 469 1,20,26),(.pivot 215 8,24,26),(.pivot 2978 0,25,19),(.pivot 1116 0,19,25),(.paired 674 29 #[50,100,50,50,50,67,50,35,50,47,50,50],0,0)],ts:=[330318336,149442048,4572346368,266638848,243047424,1033416192,386167299,497055747,102268419,346830342,31483398,515943942,201372678,1724693001,62940684,10255887,557621778,411342357,1374730776,658269723,1816699419,306753051,760527387,1405380126,865903134,1293725214,918569505,685008417,1510780449,740052516,656690727,2292470823,1289003559,3870867495,93629994,20496429,3119038512,889486899,3829175859,1516282419,2846925366,774684726,748727865,428653113,1369208892,507280956,1085314620,1810407996,575715900,1128579132,1137212991,2546500671,1026333759,361016895,733779525,357078600,2627510859,2970398283,33864267,5549649,453032529,465616977,438878292,574931031,1631109216,701435215874,533627142149,73991454728,352088752139,641270808590,530138529809,252344795156,786432000023,10475274266]})
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_22

namespace C2Child30_Chunk_23
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 2951, 47, 1206, 215, 2978, 471, 2524]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 3924 (.leaf {ix:=[4,8,12,15,19,20,22,23,24,25,27,29,30,31,32,33,34,36,37,38,40,41,42,43,45,47,49,51,52,55,58,60,62,63,64,65,66,67],sq:=[],ps:=[(.pivot 43 7,1,28),(.pivot 163 3,3,28),(.pivot 2978 0,25,19),(.pivot 3924 3,28,3),(.pivot 3924 7,28,1)],ts:=[221787648,6322176,29916672,90473472,3981312,70834176,79486464,22823427,23609862,81030150,26793993,67680780,7113231,342901266,56669202,13415445,24396312,47990808,10251288,51939864,56669208,109327899,27540507,190333467,154168347,70809627,56658459,103856667,232799262,158089758,107759646,224163870,235975710,92846622,155768862,108562977,40154145,25213473,29128740,16564260,6348324,27552807,29153322,14989869,176993328,49600563,59799606,11050038,81047094,14201910,54311478,44877366,18909753,11844153,51935292,15776316,6326847,11057727,40157253,34655301,55890501,29153349,92855877,37796424,16561227,68474955,65320014,8706126,55105617,31512660,21289047,26786397,20156252162,78643200005,19770900488,23093575691,29463674894]}) (.split 447 (.leaf {ix:=[3,7,12,13,14,15,16,19,20,21,23,24,26,27,28,29,30,32,35,36,37,40,41,43,45,46,47,48,49,50,51,52,53,54,57,58,60,62,66,68],sq:=[],ps:=[(.pivot 3392 9,17,29),(.pivot 447 6,29,18),(.pivot 447 9,29,17)],ts:=[9492480,18898947,7136259,173031942,4737030,5524998,84965382,192708102,9480198,140803593,44880393,224193036,124288527,2391570,3967506,31512594,100681749,159677973,52723224,130581528,35424792,24433176,27548187,7110171,22841883,106973214,7116324,9487908,9489444,9472554,22049325,42504237,27568173,10268205,58243629,38588979,88920630,14211126,16553535,39373887,110931522,15776322,33867330,99144267,44100171,8704590,104655438,48812625,24434769,2419284,3199575,67687002,22075482,31511133,11065440,53531235,115659366,19716198,41740902,26007660,18931308,78643200002,41209036805,11220025352]}) (.split 3482 (.split 3668 (.leaf {ix:=[1,2,13,14,15,16,17,19,20,21,23,25,29,31,32,34,35,37,40,41,43,45,46,47,48,50,51,53,54,57,58,59,60,62,64,66,69,70],sq:=[],ps:=[(.pivot 171 8,28,31)],ts:=[11848704,3947523,22834182,14971398,5534217,3173388,10252812,3173391,7918095,42513426,25214994,11850258,30726162,11039253,40912920,814104,15757848,7895067,840222,196624929,23616036,11822628,5546532,3976740,93633060,11060772,288677412,6337575,18134058,7918125,19706928,3981363,11043894,8689206,14982198,3187254,5548086,5549622,13403193,5541945,6329913,3190329,27571263,40154178,14204994,5558850,7133250,38581317,14991429,36229701,15784005,37794888,14991432,10277448,15784008,3981390,25211991,7127127,3986007,14211159,41737833,196664943,78643200002]}) (.leaf {ix:=[2,3,6,7,8,12,16,23,24,25,26,27,29,30,34,35,37,38,39,40,41,42,43,44,58,60,62,64,65,66,69,70],sq:=[#[16,36,36,68,-100,25,-13,-25,1,-47,27,-10],#[-10,65,18,100,-93,44,-16,-34,41,-39,8,2],#[-46,-80,-2,53,6,-1,-100,-35,2,82,22,60],#[30,27,0,100,-80,8,-54,-67,25,-20,25,3],#[74,51,28,-15,4,-22,67,-5,15,-100,-22,-50]],ps:=[(.pivot 427 11,31,19),(.pivot 1116 0,19,25),(.pivot 1620 11,19,31),(.tangent 3584 84 35,31,0),(.tangent 1108 2560 34,31,0),(.cut 431,0,0),(.tangent 2592 1032 37,26,0),(.paired 538 161 #[50,100,50,99,51,50,50,50,50,54,50,50],0,0),(.tangent 417 30 36,29,0),(.paired 674 29 #[50,100,50,50,50,66,50,60,50,44,50,50],0,0),(.paired 1348 27 #[50,50,100,50,50,50,75,50,41,50,45,50],0,0),(.tangent 2720 1032 39,26,0)],ts:=[703895040,1785231363,1271694339,2648739843,160468998,2051034633,559182345,2130478089,185634825,979153929,150226956,257986575,839164431,625257999,1362923538,619739157,1517850645,1587843096,2313696795,32282139,338210331,902083611,2238990366,430209054,162831390,680309790,1755354657,674016801,145519140,265847844,1867035684,219452967,314612775,473468970,1206417453,84182064,359437875,121148982,929593401,651992121,691319865,201357372,714900540,9475644,90479676,1049144892,733000764,1102614591,746368575,1054639170,1600426050,385393218,1171040322,103855170,633902661,1076665416,1181267016,337423947,786478155,188004939,723562062,58982401,46399492,716439559,706215946,30670861,786432000002,523878531077,266013769736,54186737675,23357816846,48152444945,20265566228,950009879,14000848922,443547677,4172808224,106170679331]})) (.split 1225 (.split 3796 (.leaf {ix:=[2,3,7,13,15,16,17,18,20,23,24,25,29,31,32,37,41,43,44,46,47,48,49,51,53,54,55,57,58,60,62,64,66,67,68,69,70,71],sq:=[],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 1630 0,19,14),(.pivot 1630 5,19,21),(.pivot 171 8,28,32)],ts:=[130566144,31500288,25211904,3987456,18137091,266618886,125065734,36988422,51953670,134536710,37791753,62939148,27569679,14204943,51961359,108576786,77127186,46424085,22063128,22829595,55861275,41728539,85738014,19683870,33077790,62963742,62183454,407388705,75520545,101474337,22852641,192723489,144752673,51961377,9460263,10248231,3190311,29932071,42516519,66903591,29121066,4741677,11827245,2400813,5557293,4772397,3174960,23632944,29933616,7128624,31514160,14986806,3975225,9481785,89696316,17346108,835647,7907394,5549634,1617477,22064712,1617483,10268238,7127121,2410068,7910490,29935197,5560413,3202653,18931305,14111735810,9976676357,1698693128,6731857931,78643200014]}) (.split 3668 (.leaf {ix:=[2,3,12,14,15,16,17,23,24,25,29,31,35,37,40,41,42,43,46,47,48,49,53,54,55,57,58,60,61,62,64,65,66,69,70,71,72],sq:=[],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 1630 0,19,14),(.pivot 2978 0,25,19),(.pivot 171 8,28,33)],ts:=[51162624,39367680,45665280,29147139,806406,30693894,809481,33839628,21275151,44089359,56672274,2379285,47995413,60576792,35438616,28363800,220214811,10243611,53498907,32288283,6337563,18137115,62143518,45660702,41734686,376756254,8692257,17341476,6311463,32268327,3958311,26789415,137679399,104650791,73184298,20502570,22046253,13400109,20481069,7114797,23636013,12632109,39372333,11062317,26001456,10277427,1628211,28351542,11838006,19700793,26780217,40943673,835644,42507327,23634495,13410882,3187269,8690760,5546568,21273675,16555086,4769358,25218126,47241294,11841111,4764759,14208087,29150298,43309146,22860384,43309152,206887020,4434690050,9220128773,13249806344,8484814859,78643200014]}) (.leaf {ix:=[2,3,7,8,12,23,24,25,26,27,29,37,40,41,42,43,58,60,62,64,65,66,69,70,71,72],sq:=[#[-33,94,0,-61,-11,55,100,77,-4,-39,-14,-27],#[0,18,-16,-83,36,-7,68,100,0,-9,18,-61],#[54,-22,61,75,-91,7,-98,-61,43,-31,100,-50],#[47,85,14,49,-60,-1,97,35,-5,-100,-28,-18],#[-27,88,-100,19,-76,50,-20,-58,-22,62,-8,22],#[34,55,9,100,-52,0,-23,-10,31,-83,17,-3],#[58,65,89,20,10,8,-100,57,-39,85,-86,-21]],ps:=[(.pivot 2978 0,25,19),(.pivot 427 11,33,19),(.pivot 1116 0,19,25),(.paired 1348 27 #[50,50,100,50,50,50,76,50,37,50,45,50],0,0),(.pivot 1620 11,19,33),(.pivot 1628 11,19,33),(.paired 538 161 #[50,100,50,89,52,50,50,50,50,50,50,50],0,0),(.paired 674 29 #[50,100,50,50,50,64,50,44,50,53,50,50],0,0)],ts:=[1520183808,51141120,677930496,3560984067,73943046,2453690886,1498974726,1859140617,58228233,1183604748,3369099279,1601977362,2491441170,382232082,331908114,424684053,526138389,738485781,104630805,56638488,1218206232,1734107160,1126199832,592214040,17333784,1881171483,423134235,48794142,708593697,489967137,493902369,2473353249,503342625,880822308,552095268,111697956,1705010724,274498596,143937063,3748944423,135293991,1776580647,364936743,1215848490,1263825450,1087667754,1107320877,287863341,763656237,121142829,428631600,3758386224,331115571,825785907,3181107,496277043,1272479286,1694794806,38570553,121141308,113280060,1072727103,503353413,11796481,700710916,209977351,588251146,1354235917,1125384208,373555219,474126483458,782606794757,349524197384,6698041355,786432000014,243880427537,94371860,6480199703]}))) (.leaf {ix:=[1,2,3,7,8,12,19,20,22,24,25,26,27,28,29,30,37,40,41,42,43,49,55,58,59,60,62,63,65,66,67,69,70],sq:=[#[27,-18,-9,24,72,-58,-83,50,-39,100,-40,-12],#[38,52,13,-10,17,-22,100,31,-16,-87,-58,-4],#[28,-6,-6,-100,36,-45,67,52,-29,-16,9,-24],#[100,60,60,22,27,-39,-35,-19,91,-88,12,-76]],ps:=[(.pivot 2978 0,25,19),(.pivot 1116 0,19,25),(.paired 1348 27 #[50,50,100,50,50,50,70,50,31,50,49,50],0,0),(.cut 431,0,0),(.tangent 417 2112 38,19,0),(.paired 538 161 #[50,100,50,76,50,50,50,50,50,47,50,50],0,0),(.pivot 1628 0,19,25),(.tangent 417 30 37,29,0),(.paired 674 29 #[50,100,50,50,50,67,50,46,50,41,50,50],0,0)],ts:=[751070208,28349952,905232384,2870525955,1171828230,2691201033,7818728460,1605929484,818723340,474267660,162040335,709397010,124286997,388532760,1330673691,1684572699,204487710,1031824926,1544583198,737711646,133742622,1851282465,343698465,3528755745,2066781729,1119137313,559987236,126646311,1897688106,1198566954,1603629,381444144,1909483056,2118678576,1174964784,821870640,2198103603,2316856371,4669871667,568639539,1314155574,2854778934,1786023990,998022198,555265590,780189750,7032310329,925665852,563910204,519089724,939821631,1608258,2751765573,1638964299,1461235275,578075211,1032634443,1921297998,2352265806,2406993,206088276,13413972,964213335,1741996122,394002433,441974788,724303879,762052618,786432000002,390995116037,4235722760,215093084171,162593243150,3234594833,654975172628,142513274903,12349341722]})))))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_23

namespace C2Child30_Chunk_24
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 2951, 47, 1206, 215, 2978, 471, 1571]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 3792 (.leaf {ix:=[1,2,4,7,9,12,14,15,16,17,20,21,22,23,24,25,26,29,30,32,34,35,36,37,38,39,40,41,43,46,49,53,57,58,59,60,62,64,65,66,67],sq:=[#[-97,15,15,75,-33,6,-35,4,-46,-23,-46,100]],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 47 8,22,28),(.pivot 2978 0,25,19),(.thin 1117,25,0),(.paired 554 21 #[50,100,50,100,50,61,50,50,50,59,50,50],0,0),(.cut 571,0,0)],ts:=[109372416,36200451,165992451,92063238,20457993,162040329,125079561,30709257,176990220,11837967,51955218,120377874,43275285,153377301,25993752,44093976,147910680,4772379,10245150,69267486,28373025,61383204,7905831,24433191,132143658,82601514,11043882,51941418,70043178,90495018,7921194,102294570,59794989,9472557,3182637,2417709,97559088,86569011,11068470,3985977,26780220,18917436,14992956,11063868,107005503,5566530,245409861,1628229,27586629,58239048,41723979,13429323,85782606,33864273,30723153,29153361,50385492,105440340,67694676,51955287,11063895,45663834,11850333,3196512,74761827,36237414,54325359,7139448,43253761,25681723394,40139489285,78643200008,22122332171,6199443470,106954769,5083496468]}) (.split 1167 (.split 3926 (.leaf {ix:=[1,2,8,9,14,17,20,23,24,25,26,27,29,30,32,33,34,35,37,38,39,40,41,42,43,53,57,58,60,62,63,64,65,67,68,69],sq:=[#[-5,0,0,-4,-23,42,45,-73,-8,-100,42,4]],ps:=[(.pivot 43 7,1,30),(.pivot 163 3,3,30),(.pivot 2464 0,14,19),(.pivot 2978 0,25,19),(.paired 1108 11 #[50,50,50,50,100,50,39,50,50,50,64,50],0,0),(.cut 63,0,0),(.atomTrim 1560 0,0,0)],ts:=[4747776,1603584,18908160,129004035,83392515,110931459,334252038,6311430,91253766,7108614,95199750,313829382,137645577,112490505,47239692,108579855,305958930,250126869,57423384,64505880,101478936,84966936,17335320,106991640,105423384,160459803,179335707,44070939,253272603,84986907,81043998,14183457,7901220,93637668,58249764,86539815,2403879,832551,34655274,6343725,26792493,69259824,229679667,60592182,24420918,93639222,31509561,13403196,331120191,121938495,7124031,20496447,65326143,191926338,105423429,36218952,22069320,110154315,39375438,92840529,132953169,176213073,33083988,29150295,18928221,115654752,122735712,42519651,56623105,25508708354,78643200005,6694895624,73713057803,188743694,51576569873,25646333972]}) (.split 882 (.leaf {ix:=[1,2,6,8,9,12,13,16,22,23,24,25,26,27,29,30,35,37,38,39,40,41,42,43,49,58,60,62,66,68,70],sq:=[#[5,-72,-24,63,30,-39,-100,-36,-12,29,25,31],#[86,15,38,20,40,-61,-5,-14,33,-100,1,-34],#[52,21,21,-52,2,-24,100,46,-13,-56,-25,-49],#[21,52,52,57,-55,-16,-11,-55,98,-100,53,1],#[-32,-100,-100,-54,40,-70,68,-71,44,-34,81,29],#[53,64,64,-21,-10,-16,70,27,40,-100,-9,-48],#[-36,-78,-78,-73,55,-74,100,-7,43,-22,38,15]],ps:=[(.pivot 417 11,5,19),(.pivot 2978 0,25,19),(.pivot 1116 0,19,25),(.paired 1348 27 #[50,50,100,50,50,50,66,50,37,50,55,50],0,0),(.tangent 417 2112 36,19,0),(.tangent 2464 65 35,19,0),(.tangent 85 1032 36,25,0),(.tangent 81 1036 35,25,0),(.paired 538 165 #[50,100,50,82,46,50,50,50,50,48,50,50],0,0),(.tangent 29 1088 34,25,0),(.paired 674 29 #[50,100,50,50,50,68,50,44,50,47,50,50],0,0)],ts:=[2805235200,3323503104,89696256,1076656131,1698734595,976791555,97563651,822643206,4472460297,77093385,1257543177,2220923913,384608268,478185999,143952402,608736789,1125422616,606374427,184068123,784880670,584354334,1798608414,307516449,2226415137,261126177,1134070305,1200136737,2042406945,469544481,3045872676,248544804,3450115620,59025444,483700260,1961399847,2359328298,1285848624,962631216,245397555,1557957171,1266980403,112499763,1655482422,722774073,1602779196,1707383868,874555452,914666556,2074643007,1171038783,200583231,232043583,5052864066,114069573,1205644869,3189809739,1108125771,1616945742,1443148887,4718593,430964740,368836615,561512458,63701005,679477264,235929619,36918263810,786432000005,395746738184,6852968459,127206948878,8860729361,56966774804,11848384535,1441529882,6219104285,13235650592]}) (.leaf {ix:=[1,2,3,7,8,14,16,17,24,25,26,29,30,32,37,38,39,40,41,42,43,48,55,57,58,60,62,64,65,66,67,70],sq:=[#[-43,13,-55,59,6,-64,-81,-11,30,100,-13,68]],ps:=[(.pivot 417 11,5,19),(.pivot 2978 0,25,19),(.thin 1117,25,0),(.thin 3624,26,0),(.paired 1560 35 #[50,50,50,100,63,50,50,50,50,52,9,50],0,0),(.tangent 85 1032 37,25,0),(.tangent 81 1036 37,25,0),(.paired 674 29 #[50,100,50,50,50,63,50,40,50,52,50,50],0,0)],ts:=[1664898048,2814680064,1904779776,1056204291,888708099,202942467,1358212611,1493462022,852513801,73952265,162049545,1953544713,2202046476,98340879,136883730,540323349,639399960,302813208,144751128,1305494043,474240027,510420507,2243721243,637836315,704686107,1862315547,4838933022,575689758,1117547550,721986078,384609822,126661662,2222504478,357864993,53520417,2371926561,49588260,291024423,1043626026,405050922,119585322,1264627245,697609776,2607834675,533228595,2617284147,437283894,2924771382,688167990,116433462,822644793,117219900,92845116,180927036,1627164735,137662530,397185093,320114760,639407688,3137903688,1277210184,276871752,1814338635,278444619,1257549393,197442129,40939092,254065236,331874305,786432000002,749563281413,435003064328,666082738187,1127743502,180204601361,19076481044,11164975127]}))) (.leaf {ix:=[1,2,4,8,9,12,15,19,22,23,24,25,26,27,29,30,34,37,39,40,41,43,58,60,62,63,65,66,68],sq:=[],ps:=[(.pivot 2978 0,25,19),(.pivot 1116 0,19,25),(.pivot 1628 0,19,25),(.tangent 163 2368 39,19,0),(.tangent 417 2112 35,19,0),(.paired 674 29 #[50,100,50,50,50,66,50,40,50,35,50,50],0,0)],ts:=[3436738560,255625728,3071840256,324043779,1182830595,228106758,10612921353,1830053385,4171264521,2927917065,11645518857,953190921,712544265,3189808137,909943305,825796617,763659276,1306297359,1955888658,667722258,1850517525,1703428632,4006903320,4533814296,1401464856,837579291,206077467,2267317275,994070046,678713886,666134046,2710076958,1241023518,394824222,396398622,651182625,1465935393,2875224609,718834209,1350340641,641770017,559176228,747142695,302023719,812415018,1280342061,382242861,1492687917,100695600,533243952,1653892659,1955885619,1751416371,3666379827,1901627955,1048355379,1738057779,401899062,3328209465,121141305,4033645113,582002745,1037336124,2935001148,1172611644,1429768767,3099363906,4201156674,2706935877,953194053,1168681029,699181128,786432000002,530737790981,433084170248,86463479819,198670024718,21086601233]})))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_24

namespace C2Child30_Chunk_25
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 2951, 47, 2889, 4000]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.leaf {ix:=[13,14,15,16,17,18,20,21,22,23,24,25,27,31,33,36,37,38,39,40,41,42,44,45,46,48,49,50,51,52,53,57,58,62,63],sq:=[],ps:=[(.thin 2465,19,0),(.pivot 31 6,0,24)],ts:=[92497483940921131008,159090398807596234755,47818106937494489094,161198528981083650054,12424206677761376262,112715314666047849990,159090398807596234761,42958113907162007049,488107684386622473,14532336851248773132,206908505745090693135,130870173813260187663,206908505745090693138,93549458395685222418,31840773605274209298,99751865983954864149,2108130173487446037,211024157854056597528,351339748732472148507,608841635268585874971,351339748732472159259,351339748732472160795,867683900060136947739,1311521132733530127390,1311521132733530128926,1311521132733530139678,125266232372593999902,51445651362073838628,48429995638181111844,17416040805675617319,193044958154423846442,190936827980936431149,147978714073774474800,15796018316574755388,7568925443358764604,83957567177647766076,24848413355522703423,131186434280069580354,604899211981986250824,1097984465358079560,692663223389572353096,36331875395253093963,10328626899950028366,9325077338574081105,7823148195643442772,18904377429432781908,19158600181717453914,27840119088316466781,9579300090858753117,524608453093412044800002,262304226546706022400005]})
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_25

namespace C2Child30_Chunk_26
open C2Child30_TwelveFastC30 C2Child30_TwelveContextC30 C2Child30_TwelveRawC30 C2Child30_ErdosPhysicalShrink25 C2Child30_TwelvePhysicalC30
def path : List Nat := [1630, 469, 2951, 47, 2889, 95]
set_option maxRecDepth 100000 in
def tape : WitnessTree := (.split 3880 (.leaf {ix:=[2,3,6,8,9,22,23,24,27,29,31,34,35,37,38,39,40,41,42,43,50,52,57,58,59,60,62,64],sq:=[#[-6,-5,-100,-38,18,-38,39,42,17,61,6,-21],#[45,48,67,72,-7,-3,-62,-62,65,-100,28,-34],#[11,13,44,96,85,61,-100,-8,-86,94,-98,-23],#[-45,-26,-13,-95,-45,-37,100,23,35,2,70,17]],ps:=[(.pivot 2464 0,14,19),(.pivot 1630 0,19,14),(.pivot 1630 11,19,5),(.pivot 95 7,24,25),(.tangent 2720 321 40,19,0),(.pivot 213 1,20,25),(.pivot 87 7,24,25),(.tangent 3392 672 40,0,0),(.paired 2496 35 #[50,50,50,50,50,50,28,100,61,50,50,50],0,0),(.tangent 163 2304 40,19,0),(.tangent 2464 65 40,19,0),(.defect #[4,4,2,2,2,1,0,1,3,3,0,3],0,0),(.paired 31 160 #[100,100,45,64,50,50,50,50,50,50,50,50],0,0),(.paired 538 161 #[50,100,50,63,50,50,50,50,50,44,50,50],0,0),(.paired 1348 27 #[50,50,100,50,50,50,48,50,22,50,50,50],0,0),(.paired 1348 27 #[50,50,100,50,50,50,51,50,13,50,50,50],0,0)],ts:=[216906614784,112683929088,755625910272,780496049664,789828641280,47996752899,234002079747,3351582902790,2618187863049,2518242594825,2459959337484,1479007308303,209408007183,2033803603986,1071432632850,729547055634,1351958407701,3830275396629,1757677128213,511222519317,315300266520,4061419556376,1464721757208,1062365847576,3973546022424,4506895557144,1610696123931,293586900510,2654401497633,2597430795297,117643961892,62344436772,201497273895,969555872295,349503788583,1024006855719,3299545489959,1275588797994,96977327658,1082375050797,5476120290864,690462955056,1380638039088,2233617916464,449240658483,95811045939,2369201934387,3054241620531,4923146930742,23619740220,16612631103,939038274,240369833547,349794769995,3205146911307,1105944420945,500158955521,476501508100,657336041479,26181107722,345506413019138,499731679936517,337390338056,786432000000011,85862786531342,188090008731665,302466680487956,95275010752535,1093566726170,175325264216093,72253981851680,465484382243,1383902478374,16334979113,612750065708,1457355227183]}) (.split 1225 (.split 699 (.leaf {ix:=[7,9,12,15,16,17,18,20,22,23,24,25,27,30,31,34,35,37,38,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,62,64,65,66],sq:=[],ps:=[(.pivot 417 11,5,19),(.pivot 1348 11,12,27),(.pivot 3392 2,17,27),(.defect #[3,3,0,0,0,1,2,0,0,0,2,4],0,0)],ts:=[247787520,865870851,170697219,1296098307,6771995142,4573132806,173031945,1097888268,186445839,136857618,170672661,3295180821,2146189848,327957531,27571233,88919073,357060132,365723172,22848036,834084,1395185700,188802084,1841852970,910719018,149475882,2465527338,494696493,412930605,198237741,80246832,139255344,173074992,346091568,155770419,1098679350,361798710,545038902,443592246,898944054,368111670,3239347257,103057977,463253049,283954233,666926652,1956676668,112513605,808509000,1205663304,221827659,149478987,661452363,25222734,983093841,449115729,730658388,833671767,910745175,1351153239,433377882,354737754,124313181,519885408,699987552,353951331,1733349990,910745190,2281502310,102111903746,107366842373,786432000008,24897650699]}) (.split 191 (.leaf {ix:=[2,3,7,15,16,20,23,27,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,45,46,47,50,51,53,54,55,56,57,58,60,62,67],sq:=[],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 3392 9,17,28),(.pivot 1630 5,19,21)],ts:=[25171968,25195008,25218048,8664579,213146115,6319107,46405638,25175046,34627590,182481414,19691526,9469446,95996934,34653705,11034636,98333196,33868812,26002959,3961362,35441682,55848981,252476952,15762456,1626654,2410017,1626657,44881953,33870372,35443239,16568874,21258288,78672432,33847344,3982896,47238192,5558832,81057840,488405043,3198003,198210105,151812153,50363961,182504505,22858812,22861890,76334661,19714629,39376968,4769355,7918155,6342222,73978449,45668433,2413140,89708628,7915095,10277463,132962394,79480413,125096541,99927648,39376992,48024678,50387046,22236364802,49104814085,78643200008,5055971339]}) (.split 3668 (.leaf {ix:=[2,3,6,7,12,13,16,17,19,20,22,23,24,25,27,28,29,31,32,34,35,37,38,40,41,43,44,46,47,49,53,54,55,57,58,59,60,62,63,64,65,67,68],sq:=[#[-79,22,0,69,-12,-12,7,55,-55,-43,-52,100],#[63,-22,0,-96,43,43,96,22,-25,-70,-100,17]],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 1630 0,19,14),(.thin 427,29,0),(.paired 674 29 #[50,100,50,50,50,65,50,49,50,37,50,50],0,0)],ts:=[136874496,6329856,40948224,55111683,17358342,63719433,6348297,17362953,47990796,21252111,7919634,16571925,68481045,11861016,50350107,21298203,20504094,57443361,11824164,4758564,1615908,1629732,7140900,31486503,151028775,141593127,21272103,27581991,9469482,9498669,40140336,12638256,3989040,14217264,3198003,3210291,20502585,35446329,24431676,40163388,11828799,40143423,46451775,73202751,159679554,5540418,21270594,38590530,57467970,221051970,18911301,150263877,26009160,9498696,61406283,22858833,44092500,34655319,75562074,15006813,29936736,18140259,49597542,9498726,193526886,7918185,28366953,13430889,13433961,27585132,29945970,16515073,12582916,23791140866,66218360837,12363497480,78643200011,339738638]}) (.split 3412 (.leaf {ix:=[2,3,7,12,16,18,23,24,25,26,27,29,31,34,35,37,38,40,41,42,43,46,47,48,49,51,52,53,54,56,57,58,59,60,61,62,64,65,68,69],sq:=[],ps:=[(.pivot 417 11,5,19),(.pivot 1630 0,19,14),(.pivot 427 9,29,30),(.pivot 3412 9,30,29)],ts:=[4706809344,2727369216,1768736256,2462372352,19176382467,5211741699,13793289219,5075656710,19204694025,2123392521,6016255497,1416420873,3263751177,3204758028,3205547532,4812237327,35006473746,858831378,9902025234,23120326677,4428426261,95212053,3265277976,4344274968,8736526872,9158843928,17458051611,2949955611,2412830235,1232365086,10445437470,5706405918,5003337246,9879962145,714889761,1136444964,1032632871,7666186794,2621987373,323274285,4746170925,620525616,4123290675,1141146675,764447283,3692335155,18152471091,3388004403,6153074742,19464239673,3347897913,5564851257,1074324540,1060944447,3395077695,202172994,3089951301,3049837128,144754251,1775817291,2221721166,421581393,5616757332,2581123671,8424307290,713347674,1083754083,10862258790,1691672169,6145238121,543479916,2795825772,8550148719,860315713538,4489881845765,7864320000008,980761706507]}) (.split 3672 (.leaf {ix:=[0,3,12,13,14,15,16,17,19,21,22,23,24,25,26,27,31,33,34,35,36,37,38,39,40,41,42,43,44,46,47,48,50,52,53,54,56,57,58,59,60,61,62,64,66,67,68,69,70],sq:=[],ps:=[(.thin 2465,19,0),(.pivot 2464 0,14,19),(.pivot 1630 0,19,14),(.pivot 3396 4,27,30),(.pivot 427 2,29,31),(.pivot 427 11,29,19),(.pivot 683 4,30,27),(.pivot 3672 2,31,29),(.pivot 3672 5,31,21)],ts:=[982537748350954855526400,874559112733069808798211,113566510450222427083779,2046701096104990290780678,2714261207116940606195721,820240732855645199462409,2288257594892565432311817,357841596916131409489932,994286330830677061181967,2127878869975688187763218,710488101419377942897170,75356823261418283374101,535443319864125177223704,209211866520652401910299,1055132953003133113485342,5491153644011622047450145,1506729613663433392166433,2151168048292424916722721,260174432184832433880612,338325415919886532651044,157877759323928002607652,806466554218337009713188,1657094645434356879909924,2627682556124937270101031,1043587235239778404333095,874559112733069808796714,818555714626227913397802,103347340502953529206317,397295651709575957111853,145611175296662199396909,728947937436407609492013,227337706047777401803821,3857585366157509252946477,1763885303368823781499440,2367033416334491800117296,685745638323646994903094,327180891590529028005942,391715146905579159595065,67711871711865093548601,415132094115625555786809,75356823261418283397180,1303499488658946219085890,2839191885738532625507400,56003398106841895468107,1232237953807532729370699,709704243632979553870926,100963147784258416873041,659490816752123412553815,599235424924294447177818,77606761941358116937824,18826778379586830409827,838126610532482285629542,143216009352446607433830,357159186626899476541545,619656991993362972745833,120565636560551903305836,545683817944240717897839,303378830380429033399410,475802520552207663822450,2930973115582977713111040002,386097467423157362098176005,141940848726595910762496008,631189157941046075719680011,452033900026308046356480014,116520100477159103004672017,735389993427274045587456020,172512106607345575919616023,35370689759286436823040026]}) (.split 2202 (.leaf {ix:=[2,3,6,7,8,9,12,16,23,24,25,26,27,29,34,35,37,38,40,41,42,43,58,59,60,62,64,65,70,71],sq:=[#[-76,-93,100,-1,62,-77,85,-75,31,-22,97,-6],#[-17,-28,-98,-80,-97,40,7,28,66,4,-20,100],#[6,2,-98,-51,-100,9,12,5,88,-31,6,80],#[21,5,22,-22,8,28,75,16,-2,-100,9,-62],#[53,39,-15,100,-20,-53,-38,-72,67,-64,31,-5],#[92,92,-35,24,-34,83,-91,77,-46,-7,-100,-41],#[-23,-32,74,-41,65,-15,100,-9,-10,-58,4,-31],#[100,95,41,92,35,-71,-46,-69,34,-90,-1,-62]],ps:=[(.pivot 2464 0,14,19),(.pivot 1630 0,19,14),(.pivot 3396 4,27,30),(.pivot 427 11,29,19),(.pivot 683 4,30,27),(.pivot 1628 11,19,29),(.pivot 1620 11,19,29),(.pivot 419 11,29,19),(.tangent 3392 672 40,0,0),(.defect #[4,4,2,2,2,1,2,1,3,3,0,3],0,0),(.paired 1348 27 #[50,50,100,50,50,50,70,50,26,50,50,50],0,0)],ts:=[119629704192,401112576,51033965571,20500747779,139636546563,17191444995,92022812163,271692628998,41104479750,113966601225,82889961993,2019601929,61880421900,7187234319,28563247119,33321936402,415272981,6625726488,27934084635,8948047899,133908165147,94295588379,168082572315,18458380827,25160355867,135874254363,2552799771,15171078174,109621569054,575705118,48581079585,527740449,41934147108,4095770148,97004851236,45774312996,2207557668,28583686695,18096623658,42741826605,54683798061,82244309037,89637557805,30973653555,164328929331,79633350195,153615372339,86767867443,85271282742,24605130297,49705683513,84609896505,47520192057,136153433148,40706545212,1079804991,1381805631,1169424385,11607736324,113383047175,79095398410,12728401933,140369461264,36806590483,24528814102,31653521522690,8059723186181,18379720359944,2376021835787,78643200000014,31480530075665,41025485930516,17499095826455,3618980757530,228003151901,577749123104]}) (.leaf {ix:=[2,3,6,8,9,12,16,20,22,23,24,25,27,34,35,37,38,39,40,41,42,51,58,59,60,62,64,65,67,68,71],sq:=[#[65,-67,24,67,-100,73,-14,-50,-21,-32,33,-5],#[46,1,49,-64,-32,-13,100,55,-32,-89,-44,24],#[55,53,-27,-32,-17,90,-23,88,-42,60,-26,-100]],ps:=[(.pivot 2464 0,14,19),(.pivot 1630 0,19,14),(.pivot 683 4,30,27),(.pivot 1628 11,19,29),(.defect #[4,4,2,2,2,1,0,1,3,3,0,3],0,0),(.paired 1348 27 #[50,50,100,50,50,50,58,50,1,50,50,50],0,0)],ts:=[402671616,211571712,1094740992,375940611,599294979,830512131,918594051,1479312390,948461577,177768969,36999177,914666505,556030476,998805516,1749070860,585134607,2194174482,7114770,94401045,446717976,904430616,948475416,41725464,202922523,342134811,53523483,406608414,1169448990,236751390,276076062,132162078,107785758,154947105,3182625,1472225316,596938788,425498148,150250020,943741479,932754471,357852714,1463583786,244617258,1141937706,1201708074,1026321453,11043885,7124013,1373925936,593786928,1570532406,259556406,987795510,105421878,89694774,799061046,1226863161,504921657,1077448761,105420345,150251577,227323449,700757049,1755350076,820290,823362,3978306,786433,1572868,1109655559,407441768450,33704116229,786432000008,336196534283,11225530382,6229327889]}))))))) (.split 3668 (.leaf {ix:=[2,4,8,9,16,17,19,22,24,25,26,27,29,34,35,37,38,39,40,41,42,43,58,59,60,62,63,64,65,66],sq:=[#[-100,51,2,62,-17,35,-41,-10,1,-2,-44,93],#[13,-4,36,12,100,-47,-91,48,34,74,-41,-10],#[31,-1,-88,85,-48,65,-78,-59,-33,100,38,-74]],ps:=[(.pivot 417 11,5,19),(.pivot 2464 0,14,19),(.pivot 1630 0,19,14),(.thin 427,27,0),(.paired 674 29 #[50,100,50,50,50,71,50,47,50,44,50,50],0,0),(.tangent 2496 33 36,19,0),(.paired 2496 35 #[50,50,50,50,50,50,58,100,84,50,50,53],0,0)],ts:=[780152832,1972388352,2174512128,979140096,411342336,632334336,872984064,204484611,1676686854,1421885958,3826796550,309092358,2933419014,944537094,1955890182,2396301318,2887810569,1685362185,659856393,2313724425,838381065,17338380,1094750223,443586063,1783661586,663793170,92811285,449086485,861946392,1404586008,1432903704,899707416,3424158744,1456508952,2160348699,234379803,378299931,203722782,455382558,468736545,1529636385,1977910305,278435361,236757537,44078628,2721099303,244618794,148658733,526150701,1734116397,1305515565,276080685,1086878256,106991664,2737614387,1351119414,2043973686,166762038,348421689,1697154108,578850879,1006666818,3211832898,166760517,516725832,88908360,150251592,430219851,1053032449,524550148,103809031,786432000002,573900324869,547959865352,584259993611,8274051086,26041122833,2120220692]}) (.leaf {ix:=[1,2,6,8,9,12,23,24,25,26,27,29,34,37,38,39,40,41,43,58,59,60,62,64,65,66],sq:=[#[-29,9,13,-100,2,-37,77,47,-12,11,7,16],#[-28,-37,-24,73,35,15,-72,-19,19,100,23,-28],#[-53,-100,82,8,74,-50,58,-15,-59,54,28,-15],#[11,13,-14,-33,-46,12,33,-2,-1,-100,23,7],#[-29,-54,100,46,16,0,-7,-46,82,-44,20,16],#[-31,35,27,-100,-49,7,49,28,59,-75,36,26],#[65,57,-100,-2,-68,60,-53,30,-1,-28,-50,8],#[-28,15,-54,38,-6,33,-83,2,8,100,9,8],#[-3,57,37,25,-59,70,-79,-7,80,-100,26,4],#[68,89,-100,-81,-42,-18,22,66,40,4,-37,-13]],ps:=[(.pivot 417 11,5,19),(.pivot 427 11,27,19),(.pivot 1628 11,19,27),(.tangent 2720 321 40,19,0),(.tangent 3392 672 40,0,0),(.pivot 419 11,27,19),(.paired 1348 27 #[50,50,100,50,50,50,59,50,15,50,50,50],0,0),(.paired 674 29 #[50,100,50,50,50,51,50,50,50,32,50,50],0,0),(.defect #[2,2,0,0,0,4,3,4,1,1,3,1],0,0),(.paired 674 29 #[50,100,50,50,50,51,50,50,50,35,50,50],0,0)],ts:=[6742904832,98679155715,30512807427,32740773891,87861789702,112851436041,62004679689,184442707977,203958022665,78250014729,66634420233,159526196745,208856707596,185504400396,37546659852,11763471375,20216830479,68311080975,21324132879,480525330,217306919442,12328141842,247325801493,29694116373,232846027797,348921033237,35886498837,53914664472,135147574299,18927094299,73487374878,29610763806,14811689502,9323970078,15981120030,39819443745,58969059876,48757244964,61753029159,15955952679,41342767143,92249287722,2491450410,61755396141,243165586992,115609465392,92557573680,45659492400,73110678579,20573094963,129863551539,34125682227,20682410550,8236336191,13742937663,9187921989,12730799688,43403968513,3806330884,12119703559,53062926346,70778893,59652440080,252041232403,62690426902,28969009177,60569419804,6644706312194,46873658523653,78643200000008,5847051141131,5592873173006,17675008868369,107650744340,23745527831,51211665434,256564789277]}))))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 100000 in
theorem checked : checkCross path tape = true := by decide +kernel
theorem closed (w : Weights) (pr : Profile w) (bad : ¬Sol mat w) (h : PathSmall w path) : False :=
  soundCross w pr bad path h tape checked
end C2Child30_Chunk_26

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1_H3_R1.H2 := by
  intro w hprof _htrim hatom _hpair hreg
  by_contra bad0
  obtain ⟨nn, hpos, atom, alpha, hall, hord, hcut, hedit, _hpent⟩ := hprof
  have h2465 : C2Child30_H14Moment.totalW w ≤ 2 * C2Child30_HostPhysical29.mass 2465 w := by
    simpa only [C2Child30_HostPhysical29.massEq, C2Child30_HostPhysical29.sites, C2Child30_H14Moment.totalW] using hreg
  have h2464_ind : ∀ i ∈ (C2Child30_HostPhysical29.sites 2464 : Finset C2Child30_TwelveRawC30.Site),
      ∀ j ∈ (C2Child30_HostPhysical29.sites 2464 : Finset C2Child30_TwelveRawC30.Site), C2Child30_TwelveRawC30.adj i j = false := by
    decide +kernel
  have h417_ind : ∀ i ∈ (C2Child30_HostPhysical29.sites 417 : Finset C2Child30_TwelveRawC30.Site),
      ∀ j ∈ (C2Child30_HostPhysical29.sites 417 : Finset C2Child30_TwelveRawC30.Site), C2Child30_TwelveRawC30.adj i j = false := by
    decide +kernel
  have h2464_cap : 5 * C2Child30_HostPhysical29.mass 2464 w < 2 * C2Child30_H14Moment.totalW w := by
    have q := alpha (C2Child30_HostPhysical29.sites 2464) h2464_ind
    simpa only [C2Child30_HostPhysical29.massEq, C2Child30_HostPhysical29.sites, C2Child30_H14Moment.totalW] using q
  have h417_cap : 5 * C2Child30_HostPhysical29.mass 417 w < 2 * C2Child30_H14Moment.totalW w := by
    have q := alpha (C2Child30_HostPhysical29.sites 417) h417_ind
    simpa only [C2Child30_HostPhysical29.massEq, C2Child30_HostPhysical29.sites, C2Child30_H14Moment.totalW] using q
  have hw0 : 0 < w 0 := by
    have hp := C2Child30_TwelvePhysicalC30.pivotFull w 2464 0 (by decide)
    change C2Child30_HostPhysical29.mass 2465 w = C2Child30_HostPhysical29.mass 2464 w + w 0 at hp
    have ht : 0 < C2Child30_H14Moment.totalW w := hpos
    linarith only [h2465, h2464_cap, hp, ht]
  have hw11 : 0 < w 11 := by
    have hp := C2Child30_TwelvePhysicalC30.pivotFull w 417 11 (by decide)
    change C2Child30_HostPhysical29.mass 2465 w = C2Child30_HostPhysical29.mass 417 w + w 11 at hp
    have ht : 0 < C2Child30_H14Moment.totalW w := hpos
    linarith only [h2465, h417_cap, hp, ht]
  have pr : C2Child30_TwelveContextC30.Profile w := by
    refine ⟨nn, fun i => (atom i).le, ?_, ?_, ?_, ?_, ?_, ?_, hw0, hw11⟩
    · intro m hm
      have hind : ∀ i ∈ (C2Child30_HostPhysical29.sites m : Finset C2Child30_TwelveRawC30.Site),
          ∀ j ∈ (C2Child30_HostPhysical29.sites m : Finset C2Child30_TwelveRawC30.Site), C2Child30_TwelveRawC30.adj i j = false := by
        intro i hi j hj
        have q := hm i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
        unfold C2Child30_TwelveRawC30.mat at q
        cases h : C2Child30_TwelveRawC30.adj i j <;> simp [h] at q ⊢
      have q := alpha (C2Child30_HostPhysical29.sites m) hind
      simpa only [C2Child30_HostPhysical29.massEq, C2Child30_HostPhysical29.sites, C2Child30_H14Moment.totalW] using q.le
    · intro i j hij
      rcases hij with ⟨rfl, rfl⟩
      exact hord
    · intro C
      have hdef : ∀ i j : C2Child30_TwelveRawC30.Site,
          (if C2Child30_TwelveRawC30.adj i j = true ∧ (((C i).val + 1) % 5 == (C j).val || ((C j).val + 1) % 5 == (C i).val) = false then (1:ℤ) else 0) =
          (if C2Child30_TwelveRawC30.defectLabel C i j then (1:ℤ) else 0) := by
        intro i j
        unfold C2Child30_TwelveRawC30.defectLabel
        cases C2Child30_TwelveRawC30.adj i j <;> cases (((C i).val + 1) % 5 == (C j).val || ((C j).val + 1) % 5 == (C i).val) <;> rfl
      have q := hedit C
      refine lt_of_lt_of_eq q ?_
      unfold C2Child30_H14Moment.qval
      congr 1
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      dsimp only
      exact congrArg (fun z : ℤ => (z : ℝ) * w i * w j) (hdef i j)
    · intro I
      exact hcut I
    · intro I hI j
      have q := hatom I hI j
      dsimp only at q ⊢
      simp only [Finset.mem_singleton] at q
      exact q
    · intro I hI hIpos
      exact hall I hI hIpos
  have bad : ¬ C2Child30_ErdosPhysicalShrink25.Sol C2Child30_TwelveRawC30.mat w := by
    intro hsol
    apply bad0
    obtain ⟨x, hbox, hsum, hpay⟩ := hsol
    exact ⟨x, hbox, hsum, hpay⟩
  have h0 : C2Child30_TwelveContextC30.PathSmall w [1630] := by
    intro m hm
    have hm' : m = 1630 := List.mem_singleton.mp hm
    subst hm'
    have mc := C2Child30_TwelvePhysicalC30.massCompl w 1630
    change C2Child30_HostPhysical29.mass 2465 w = C2Child30_H14Moment.totalW w - C2Child30_HostPhysical29.mass 1630 w at mc
    unfold C2Child30_TwelvePhysicalC30.TwelveSmallC30
    linarith only [h2465, mc]
  rcases C2Child30_TwelveContextC30.branch w 3626 with hL_1 | hR_1
  · have gL_1 := C2Child30_TwelveContextC30.addPath w [1630] h0 3626 hL_1
    rcases C2Child30_TwelveContextC30.branch w 1567 with hL_2 | hR_2
    · have gL_2 := C2Child30_TwelveContextC30.addPath w [1630, 3626] gL_1 1567 hL_2
      exact C2Child30_Chunk_0.closed w pr bad gL_2
    · have gR_2 := C2Child30_TwelveContextC30.addPath w [1630, 3626] gL_1 2528 hR_2
      rcases C2Child30_TwelveContextC30.branch w 4000 with hL_3 | hR_3
      · have gL_3 := C2Child30_TwelveContextC30.addPath w [1630, 3626, 2528] gR_2 4000 hL_3
        exact C2Child30_Chunk_1.closed w pr bad gL_3
      · have gR_3 := C2Child30_TwelveContextC30.addPath w [1630, 3626, 2528] gR_2 95 hR_3
        rcases C2Child30_TwelveContextC30.branch w 3220 with hL_4 | hR_4
        · have gL_4 := C2Child30_TwelveContextC30.addPath w [1630, 3626, 2528, 95] gR_3 3220 hL_4
          exact C2Child30_Chunk_2.closed w pr bad gL_4
        · have gR_4 := C2Child30_TwelveContextC30.addPath w [1630, 3626, 2528, 95] gR_3 875 hR_4
          exact C2Child30_Chunk_3.closed w pr bad gR_4
  · have gR_1 := C2Child30_TwelveContextC30.addPath w [1630] h0 469 hR_1
    rcases C2Child30_TwelveContextC30.branch w 1144 with hL_5 | hR_5
    · have gL_5 := C2Child30_TwelveContextC30.addPath w [1630, 469] gR_1 1144 hL_5
      rcases C2Child30_TwelveContextC30.branch w 575 with hL_6 | hR_6
      · have gL_6 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144] gL_5 575 hL_6
        exact C2Child30_Chunk_4.closed w pr bad gL_6
      · have gR_6 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144] gL_5 3520 hR_6
        rcases C2Child30_TwelveContextC30.branch w 835 with hL_7 | hR_7
        · have gL_7 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520] gR_6 835 hL_7
          rcases C2Child30_TwelveContextC30.branch w 447 with hL_8 | hR_8
          · have gL_8 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 835] gL_7 447 hL_8
            exact C2Child30_Chunk_5.closed w pr bad gL_8
          · have gR_8 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 835] gL_7 3648 hR_8
            rcases C2Child30_TwelveContextC30.branch w 886 with hL_9 | hR_9
            · have gL_9 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 835, 3648] gR_8 886 hL_9
              rcases C2Child30_TwelveContextC30.branch w 3676 with hL_10 | hR_10
              · have gL_10 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 835, 3648, 886] gL_9 3676 hL_10
                exact C2Child30_Chunk_6.closed w pr bad gL_10
              · have gR_10 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 835, 3648, 886] gL_9 419 hR_10
                rcases C2Child30_TwelveContextC30.branch w 1119 with hL_11 | hR_11
                · have gL_11 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 835, 3648, 886, 419] gR_10 1119 hL_11
                  exact C2Child30_Chunk_7.closed w pr bad gL_11
                · have gR_11 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 835, 3648, 886, 419] gR_10 2976 hR_11
                  rcases C2Child30_TwelveContextC30.branch w 4000 with hL_12 | hR_12
                  · have gL_12 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 835, 3648, 886, 419, 2976] gR_11 4000 hL_12
                    exact C2Child30_Chunk_8.closed w pr bad gL_12
                  · have gR_12 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 835, 3648, 886, 419, 2976] gR_11 95 hR_12
                    exact C2Child30_Chunk_9.closed w pr bad gR_12
            · have gR_9 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 835, 3648] gR_8 3209 hR_9
              rcases C2Child30_TwelveContextC30.branch w 4000 with hL_13 | hR_13
              · have gL_13 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 835, 3648, 3209] gR_9 4000 hL_13
                exact C2Child30_Chunk_10.closed w pr bad gL_13
              · have gR_13 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 835, 3648, 3209] gR_9 95 hR_13
                rcases C2Child30_TwelveContextC30.branch w 3676 with hL_14 | hR_14
                · have gL_14 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 835, 3648, 3209, 95] gR_13 3676 hL_14
                  exact C2Child30_Chunk_11.closed w pr bad gL_14
                · have gR_14 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 835, 3648, 3209, 95] gR_13 419 hR_14
                  exact C2Child30_Chunk_12.closed w pr bad gR_14
        · have gR_7 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520] gR_6 3260 hR_7
          rcases C2Child30_TwelveContextC30.branch w 479 with hL_15 | hR_15
          · have gL_15 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 3260] gR_7 479 hL_15
            exact C2Child30_Chunk_13.closed w pr bad gL_15
          · have gR_15 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 3260] gR_7 3616 hR_15
            rcases C2Child30_TwelveContextC30.branch w 909 with hL_16 | hR_16
            · have gL_16 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 3260, 3616] gR_15 909 hL_16
              rcases C2Child30_TwelveContextC30.branch w 471 with hL_17 | hR_17
              · have gL_17 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 3260, 3616, 909] gL_16 471 hL_17
                exact C2Child30_Chunk_14.closed w pr bad gL_17
              · have gR_17 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 3260, 3616, 909] gL_16 3624 hR_17
                exact C2Child30_Chunk_15.closed w pr bad gR_17
            · have gR_16 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 3260, 3616] gR_15 3186 hR_16
              rcases C2Child30_TwelveContextC30.branch w 4032 with hL_18 | hR_18
              · have gL_18 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 3260, 3616, 3186] gR_16 4032 hL_18
                exact C2Child30_Chunk_16.closed w pr bad gL_18
              · have gR_18 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 3260, 3616, 3186] gR_16 63 hR_18
                rcases C2Child30_TwelveContextC30.branch w 471 with hL_19 | hR_19
                · have gL_19 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 3260, 3616, 3186, 63] gR_18 471 hL_19
                  exact C2Child30_Chunk_17.closed w pr bad gL_19
                · have gR_19 := C2Child30_TwelveContextC30.addPath w [1630, 469, 1144, 3520, 3260, 3616, 3186, 63] gR_18 3624 hR_19
                  exact C2Child30_Chunk_18.closed w pr bad gR_19
    · have gR_5 := C2Child30_TwelveContextC30.addPath w [1630, 469] gR_1 2951 hR_5
      rcases C2Child30_TwelveContextC30.branch w 4048 with hL_20 | hR_20
      · have gL_20 := C2Child30_TwelveContextC30.addPath w [1630, 469, 2951] gR_5 4048 hL_20
        exact C2Child30_Chunk_19.closed w pr bad gL_20
      · have gR_20 := C2Child30_TwelveContextC30.addPath w [1630, 469, 2951] gR_5 47 hR_20
        rcases C2Child30_TwelveContextC30.branch w 1206 with hL_21 | hR_21
        · have gL_21 := C2Child30_TwelveContextC30.addPath w [1630, 469, 2951, 47] gR_20 1206 hL_21
          rcases C2Child30_TwelveContextC30.branch w 3880 with hL_22 | hR_22
          · have gL_22 := C2Child30_TwelveContextC30.addPath w [1630, 469, 2951, 47, 1206] gL_21 3880 hL_22
            exact C2Child30_Chunk_20.closed w pr bad gL_22
          · have gR_22 := C2Child30_TwelveContextC30.addPath w [1630, 469, 2951, 47, 1206] gL_21 215 hR_22
            rcases C2Child30_TwelveContextC30.branch w 1117 with hL_23 | hR_23
            · have gL_23 := C2Child30_TwelveContextC30.addPath w [1630, 469, 2951, 47, 1206, 215] gR_22 1117 hL_23
              exact C2Child30_Chunk_21.closed w pr bad gL_23
            · have gR_23 := C2Child30_TwelveContextC30.addPath w [1630, 469, 2951, 47, 1206, 215] gR_22 2978 hR_23
              rcases C2Child30_TwelveContextC30.branch w 3624 with hL_24 | hR_24
              · have gL_24 := C2Child30_TwelveContextC30.addPath w [1630, 469, 2951, 47, 1206, 215, 2978] gR_23 3624 hL_24
                exact C2Child30_Chunk_22.closed w pr bad gL_24
              · have gR_24 := C2Child30_TwelveContextC30.addPath w [1630, 469, 2951, 47, 1206, 215, 2978] gR_23 471 hR_24
                rcases C2Child30_TwelveContextC30.branch w 2524 with hL_25 | hR_25
                · have gL_25 := C2Child30_TwelveContextC30.addPath w [1630, 469, 2951, 47, 1206, 215, 2978, 471] gR_24 2524 hL_25
                  exact C2Child30_Chunk_23.closed w pr bad gL_25
                · have gR_25 := C2Child30_TwelveContextC30.addPath w [1630, 469, 2951, 47, 1206, 215, 2978, 471] gR_24 1571 hR_25
                  exact C2Child30_Chunk_24.closed w pr bad gR_25
        · have gR_21 := C2Child30_TwelveContextC30.addPath w [1630, 469, 2951, 47] gR_20 2889 hR_21
          rcases C2Child30_TwelveContextC30.branch w 4000 with hL_26 | hR_26
          · have gL_26 := C2Child30_TwelveContextC30.addPath w [1630, 469, 2951, 47, 2889] gR_21 4000 hL_26
            exact C2Child30_Chunk_25.closed w pr bad gL_26
          · have gR_26 := C2Child30_TwelveContextC30.addPath w [1630, 469, 2951, 47, 2889] gR_21 95 hR_26
            exact C2Child30_Chunk_26.closed w pr bad gR_26
