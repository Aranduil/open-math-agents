import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
import Mathlib
/-! Exact 14-term heavy-atom exclusion for the Ramsey13 graph with weak singleton Hall and independent cap. The sum of 13 nonnegative products and one strictly positive antineighbour inequality is identically zero. No pentagon defect/stability assumption; no solver/native axiom. Credit @damred prior chart and independent anti-neighbour inequality, Razborov cap. -/
namespace Ramsey13SimpleFrame29
open Finset
abbrev Site:=Fin 13
abbrev P:=Fin 52
abbrev Mask:=Fin 39
def adj(i j:Site):Bool:=((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]:Array ℕ)[i.val]?.getD 0).testBit j.val
def mask(k:Mask):ℕ:=(#[85,170,340,581,585,649,680,1097,1105,1161,1162,1169,1170,1298,1360,2069,2193,2194,2210,2322,2324,2338,2340,2565,2596,2689,2720,4138,4386,4388,4420,4644,4648,4676,4680,5130,5192,5378,5440]:Array ℕ)[k.val]?.getD 0
def seed(b:Bool):ℕ:=if b then 581 else 85
def mass(m:ℕ)(w:Site→ℝ):ℝ:=∑i∈univ.filter (fun i:Site=> m.testBit i.val=true),w i
end Ramsey13SimpleFrame29
namespace Ramsey13Linear29
open Finset
abbrev Site:=Fin 13
abbrev Row:=Site→ℤ
abbrev Weights:=Site→ℝ
def val(w:Weights)(r:Row):ℝ:=∑i,(r i:ℝ)*w i
def good(w:Weights)(B:List Row):Prop:=∀r∈B,0≤ val w r
def zero:Row:=fun _=>0
def get(B:List Row)(k:ℕ):Row:=B[k]?.getD zero
def add(a b:Row):Row:=fun i=> a i+b i
def smul(n:ℤ)(a:Row):Row:=fun i=> n*a i

theorem val_zero(w:Weights):val w zero=0:=by simp[val,zero]
theorem val_add(w:Weights)(a b:Row):val w (add a b)=val w a+val w b:=by
 unfold val add;simp only[Int.cast_add,add_mul,sum_add_distrib]
theorem val_smul(w:Weights)(n:ℤ)(a:Row):val w (smul n a)=(n:ℝ)*val w a:=by
 unfold val smul;rw[mul_sum];apply sum_congr rfl;intro i _;push_cast;ring

theorem monotone(w:Weights)(nn:∀i,0≤ w i)(a b:Row)(le:∀i,a i≤ b i):val w a≤ val w b:=by
 unfold val;apply sum_le_sum;intro i _;exact mul_le_mul_of_nonneg_right (by exact_mod_cast le i) (nn i)

theorem get_good(w:Weights)(B:List Row)(h:good w B)(k:ℕ):0≤ val w (get B k):=by
 unfold get;cases e:B[k]?
 · simp[val_zero]
 · rename_i r;exact h r (List.mem_of_getElem? e)

def combo(B:List Row)(ys:List (ℕ×ℕ)):Row:=ys.foldr (fun q r=> add (smul q.2 (get B q.1)) r) zero

theorem combo_good(w:Weights)(B:List Row)(h:good w B)(ys:List (ℕ×ℕ)):0≤ val w (combo B ys):=by
 induction ys with
 | nil=> simp[combo,val_zero]
 | cons q qs ih=>
   change 0≤ val w (add (smul q.2 (get B q.1)) (combo B qs))
   rw[val_add,val_smul];exact add_nonneg (mul_nonneg (by positivity) (get_good w B h q.1)) ih

structure Guard where
 d:ℕ
 coeff:List (ℕ×ℕ)
 deriving Inhabited

def GuardOK(B:List Row)(r:Row)(g:Guard):Prop:=0< g.d ∧ ∀i,combo B g.coeff i≤(g.d:ℤ)*r i
instance(B:List Row)(r:Row)(g:Guard):Decidable (GuardOK B r g):=by unfold GuardOK;infer_instance

theorem guard_sound(w:Weights)(nn:∀i,0≤ w i)(B:List Row)(h:good w B)(r:Row)(g:Guard)(ok:GuardOK B r g):0≤ val w r:=by
 have u:=combo_good w B h g.coeff
 have v:=monotone w nn (combo B g.coeff) (smul g.d r) ok.2
 rw[val_smul]at v
 exact nonneg_of_mul_nonneg_right (u.trans v) (by exact_mod_cast ok.1 : 0<((g.d:ℤ):ℝ))

def ContrOK(B:List Row)(ys:List (ℕ×ℕ)):Prop:=∀i,combo B ys i<0
instance(B:List Row)(ys:List (ℕ×ℕ)):Decidable (ContrOK B ys):=by unfold ContrOK;infer_instance

theorem contr_sound(w:Weights)(pp:∀i,0< w i)(B:List Row)(h:good w B)(ys:List (ℕ×ℕ))(ok:ContrOK B ys):False:=by
 have u:=combo_good w B h ys
 have v:val w (combo B ys)<0:=by unfold val;apply sum_neg (fun i _=> mul_neg_of_neg_of_pos (by exact_mod_cast ok i) (pp i)) univ_nonempty
 exact (not_lt_of_ge u) v

def neg(r:Row):Row:=fun i=>-r i
theorem val_neg(w:Weights)(r:Row):val w (neg r)=-(val w r):=by unfold val neg;simp only[Int.cast_neg,neg_mul,sum_neg_distrib]

theorem strict_contr(w:Weights)(nn:∀i,0≤ w i)(B:List Row)(h:good w B)(k:ℕ)(p:0< val w (get B k))(g:Guard)(ok:GuardOK B (neg (get B k)) g):False:=by
 have z:=guard_sound w nn B h _ g ok
 rw[val_neg]at z;linarith

theorem good_append(w:Weights)(B:List Row)(h:good w B)(r:Row)(p:0≤ val w r):good w (B++[r]):=by
 intro a ha;rcases List.mem_append.mp ha with ha|ha
 · exact h a ha
 · simp only[List.mem_singleton]at ha;subst a;exact p
end Ramsey13Linear29
/- Exact fractional-knapsack dual witness, used only for the proof of
sparse halves. No optimization theorem or external calculation is assumed. -/
namespace SparseReservoirDual29
open Finset
variable {ι:Type} [Fintype ι]
theorem cutoff (w c:ι→ℝ)(_nn:∀i,0≤ w i)(t:ℝ)(tp:0< t)(cap:t≤∑i,w i):
 ∃j:ι,(∑i∈univ.filter (fun i=> c i< c j),w i)≤ t ∧ t≤∑i∈univ.filter (fun i=> c i≤ c j),w i:=by
 classical
 have un:(univ:Finset ι).Nonempty:=by
  by_contra! h;have hz:univ=(∅:Finset ι):=h
  rw[hz,sum_empty]at cap;linarith
 obtain ⟨k,_,hk⟩:=exists_max_image univ c un
 let Q:=univ.filter fun j=> t≤∑i∈univ.filter (fun i=> c i≤ c j),w i
 have qn:Q.Nonempty:=by
  refine ⟨k,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  have all:univ.filter (fun i=> c i≤ c k)=(univ:Finset ι):=by ext i; simp[hk i (mem_univ _)]
  rwa[all]
 obtain ⟨j,hj,hmin⟩:=exists_min_image Q c qn
 have hcap: t≤∑i∈univ.filter (fun i=> c i≤ c j),w i:=(mem_filter.mp hj).2
 refine ⟨j,?_,hcap⟩
 by_contra! h
 let L:=univ.filter fun i=> c i< c j
 have ln:L.Nonempty:=by
  by_contra! e;have hz:L=∅:=e
  change t<(∑i∈L,w i)at h;rw[hz,sum_empty]at h;linarith
 obtain ⟨u,hu,huMax⟩:=exists_max_image L c ln
 have lu:c u< c j:=(mem_filter.mp hu).2
 have eq:univ.filter (fun i=> c i≤ c u)=L:=by
  ext i;unfold L;simp only[mem_filter,mem_univ,true_and]
  exact ⟨fun z=> lt_of_le_of_lt z lu,fun z=> huMax i (mem_filter.mpr ⟨mem_univ _,z⟩)⟩
 have uq:u∈Q:=by
  apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩;rw[eq];exact h.le
 exact (not_le_of_gt lu) (hmin u uq)

theorem optimum (w c:ι→ℝ)(nn:∀i,0≤ w i)(t:ℝ)(tp:0< t)(cap:t≤∑i,w i):
 ∃j:ι,∃x:ι→ℝ,(∀i,0≤ x i∧x i≤ w i)∧(∑i,x i)=t ∧
  (∑i,c i*x i)=c j*t-∑i,max (c j-c i) 0*w i:=by
 classical
 obtain ⟨j,lo,hi⟩:=cutoff w c nn t tp cap
 let L:=univ.filter fun i=> c i< c j
 let E:=univ.filter fun i=> c i=c j
 let a:ℝ:=∑i∈L,w i
 let b:ℝ:=∑i∈E,w i
 have bn:0≤ b:=sum_nonneg (fun i _=> nn i)
 have hd:Disjoint L E:=by
  apply disjoint_left.mpr;intro i il ie
  exact ((mem_filter.mp il).2.ne) (mem_filter.mp ie).2
 have hu:L∪E=univ.filter (fun i=> c i≤ c j):=by
  ext i;simp only[L,E,mem_union,mem_filter,mem_univ,true_and,le_iff_lt_or_eq]
 have rb:t-a≤ b:=by
  rw[←hu,sum_union hd]at hi;change t≤ a+b at hi;linarith
 have rn:0≤ t-a:=sub_nonneg.mpr lo
 let r:ℝ:=if b=0 then 0 else (t-a)/b
 have rbd:0≤ r∧r≤1:=by
  unfold r;split
  · norm_num
  · rename_i h;have bp:0< b:=lt_of_le_of_ne bn (Ne.symm h)
    exact ⟨div_nonneg rn bp.le,(div_le_one₀ bp).mpr rb⟩
 have req:r*b=t-a:=by
  by_cases z:b=0
  · have rz:t-a=0:=le_antisymm (rb.trans_eq z) rn; simp[r,z,rz]
  · simp only[r,if_neg z];field_simp
 let x:ι→ℝ:=fun i=> if c i< c j then w i else if c i=c j then r*w i else 0
 have xb:∀i,0≤ x i∧x i≤ w i:=by
  intro i;unfold x;split
  · exact ⟨nn i,le_rfl⟩
  · split
    · exact ⟨mul_nonneg rbd.1 (nn i),by simpa only[one_mul] using mul_le_mul_of_nonneg_right rbd.2 (nn i)⟩
    · exact ⟨le_rfl,nn i⟩
 have xe:(∑i,x i)=a+r*b:=by
  unfold a b L E;rw[sum_filter,sum_filter,mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro i _;unfold x
  by_cases h:c i< c j
  · simp[h,h.ne]
  · by_cases eq:c i=c j <;> simp[h,eq]
 have xs:(∑i,x i)=t:=by rw[xe,req];ring
 have pay:(∑i,(c j*x i-c i*x i))=∑i,max (c j-c i) 0*w i:=by
  apply sum_congr rfl;intro i _
  by_cases h:c i< c j
  · simp only[x,if_pos h,max_eq_left (sub_nonneg.mpr h.le)];ring
  · have ge:c j≤ c i:=le_of_not_gt h
    rw[max_eq_right (sub_nonpos.mpr ge),zero_mul]
    by_cases q:c i=c j <;> simp[x,h,q]
 rw[sum_sub_distrib,←mul_sum,xs]at pay
 exact ⟨j,x,xb,xs,by linarith⟩

theorem fail (w c:ι→ℝ)(nn:∀i,0≤ w i)(t T:ℝ)(tp:0< t)
 (bad:∀x:ι→ℝ,(∀i,0≤ x i∧x i≤ w i)→(∑i,x i)=t→ T^2<50*(∑i,c i*x i)):
 (∑i,w i)< t ∨ ∃j:ι,T^2<50*(c j*t-∑i,max (c j-c i) 0*w i):=by
 by_cases h:t≤∑i,w i
 · right;obtain ⟨j,x,xb,xs,pay⟩:=optimum w c nn t tp h
   exact ⟨j,by rw[←pay];exact bad x xb xs⟩
 · exact Or.inl (lt_of_not_ge h)
end SparseReservoirDual29
namespace Ramsey13ReservoirPhysical29
open Finset
abbrev Site:=Fin 13
abbrev A:=Ramsey13SimpleFrame29.adj
def mass(m:ℕ)(w:Site→ℝ):ℝ:=∑i∈univ.filter (fun i:Site=> m.testBit i.val=true),w i
def price(m:ℕ)(w:Site→ℝ)(j:Site):ℝ:=∑i∈univ.filter (fun i:Site=> m.testBit i.val=true∧A i j=true),w i
def Indep(m:ℕ):Prop:=∀i j:Site,m.testBit i.val=true→ m.testBit j.val=true→ A i j=false
def disj(m r:ℕ):Prop:=∀i:Site,m.testBit i.val=true→ r.testBit i.val=false
abbrev Sol(w:Site→ℝ):Prop:=∃s:Site→ℝ,(∀i,0≤ s i∧s i≤ w i)∧(∑i,s i)=(∑i,w i)/2∧25*(∑i,∑j,if A i j then s i*s j else 0)≤(∑i,w i)^2
abbrev RType(r:ℕ):Type:={i:Site//r.testBit i.val=true}
noncomputable instance(r:ℕ):Fintype (RType r):=Fintype.ofFinite _
lemma sym:∀i j:Site,A i j=A j i:=by decide +kernel
lemma rsum(r:ℕ)(f:Site→ℝ):(∑i:RType r,f i.val)=∑i∈univ.filter (fun i:Site=> r.testBit i.val=true),f i:=by
 classical
 have q:(univ:Finset (RType r))=(univ:Finset Site).subtype (fun i=> r.testBit i.val=true):=by ext i;simp
 rw[q,sum_subtype_eq_sum_filter]

def ext(r:ℕ)(v:RType r→ℝ)(i:Site):ℝ:=if h:r.testBit i.val=true then v ⟨i,h⟩ else 0
lemma extSum(r:ℕ)(v:RType r→ℝ)(f:Site→ℝ):
 (∑i:Site,f i*ext r v i)=∑i:RType r,f i.val*v i:=by
 classical
 let g:Site→ℝ:=fun i=> f i*ext r v i
 have q:(∑i:RType r,g i.val)=∑i∈univ.filter (fun i:Site=> r.testBit i.val=true),g i:=rsum r g
 have q1:(∑i:RType r,g i.val)=∑i:RType r,f i.val*v i:=by
  apply sum_congr rfl;intro i _;simp only[g,ext,dif_pos i.property]
 have q2:(∑i∈univ.filter (fun i:Site=> r.testBit i.val=true),g i)=∑i:Site,f i*ext r v i:=by
  rw[sum_filter];apply sum_congr rfl;intro i _;by_cases h:r.testBit i.val=true <;> simp[g,ext,h]
 exact (q1.symm.trans (q.trans q2)).symm

theorem fill (m r:ℕ)(mi:Indep m)(ri:Indep r)(dj:disj m r)(w:Site→ℝ)(nn:∀i,0≤ w i)
 (v:RType r→ℝ)(bd:∀i,0≤ v i∧v i≤ w i.val)(sz:(∑i,v i)=(∑i,w i)/2-mass m w)
 (pay:50*(∑i:RType r,price m w i.val*v i)≤(∑i,w i)^2):Sol w:=by
 classical
 let a:Site→ℝ:=fun i=> if m.testBit i.val=true then w i else 0
 let y:=ext r v
 let x:Site→ℝ:=fun i=> a i+y i
 have xb:∀i,0≤ x i∧x i≤ w i:=by
  intro i;unfold x a y ext
  by_cases h:m.testBit i.val=true
  · have rr:¬r.testBit i.val=true:=by rw[dj i h];decide
    rw[if_pos h,dif_neg rr,add_zero];exact ⟨nn i,le_rfl⟩
  · rw[if_neg h,zero_add];split
    · rename_i hi;exact bd ⟨i,hi⟩
    · exact ⟨le_rfl,nn i⟩

 have asz:(∑i,a i)=mass m w:=by rw[mass,sum_filter]
 have ysz:(∑i,y i)=∑i,v i:=by simpa only[one_mul,y]using extSum r v (fun _=>1)
 have xsz:(∑i,x i)=(∑i,w i)/2:=by unfold x;rw[sum_add_distrib,asz,ysz,sz];ring
 have az:(∑i:Site,∑j:Site,if A i j then a i*a j else 0)=0:=by
  apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
  by_cases hi:m.testBit i.val=true <;> by_cases hj:m.testBit j.val=true
  · simp[mi i j hi hj]
  all_goals simp[a,hi,hj]
 have yz:(∑i:Site,∑j:Site,if A i j then y i*y j else 0)=0:=by
  apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
  by_cases hi:r.testBit i.val=true <;> by_cases hj:r.testBit j.val=true
  · simp[ri i j hi hj]
  all_goals simp[y,ext,hi,hj]
 have cross:(∑i:Site,∑j:Site,if A i j then a i*y j else 0)=∑j:Site,price m w j*y j:=by
  rw[sum_comm];apply sum_congr rfl;intro j _
  rw[price,sum_filter,sum_mul];apply sum_congr rfl;intro i _
  by_cases hi:m.testBit i.val=true <;> by_cases hj:A i j=true <;> simp[a,hi,hj]
 have rev:(∑i:Site,∑j:Site,if A i j then y i*a j else 0)=∑j:Site,price m w j*y j:=by
  rw[←cross,sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  rw[sym i j,mul_comm]
 have eQ:(∑i:Site,∑j:Site,if A i j then x i*x j else 0)=
  (∑i:Site,∑j:Site,if A i j then a i*a j else 0)+(∑i:Site,∑j:Site,if A i j then y i*y j else 0)+
  (∑i:Site,∑j:Site,if A i j then a i*y j else 0)+(∑i:Site,∑j:Site,if A i j then y i*a j else 0):=by
  simp only[←sum_add_distrib];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  unfold x;split_ifs <;> ring
 refine ⟨x,xb,xsz,?_⟩
 rw[eQ,az,yz,cross,rev,zero_add,zero_add]
 have c:∑j:Site,price m w j*y j=∑i:RType r,price m w i.val*v i:=extSum r v (price m w)
 rw[c];linarith only[pay]

def dualBad(m r:ℕ)(w:Site→ℝ)(j:Site):Prop:=
 (∑i,w i)^2<50*(price m w j*((∑i,w i)/2-mass m w)-∑i∈univ.filter (fun i:Site=> r.testBit i.val=true),max (price m w j-price m w i) 0*w i)

theorem failure (m r:ℕ)(mi:Indep m)(ri:Indep r)(dj:disj m r)(w:Site→ℝ)(nn:∀i,0≤ w i)
 (tp:0<(∑i,w i)/2-mass m w)(bad:¬Sol w):
 mass r w<(∑i,w i)/2-mass m w ∨ ∃j:Site,r.testBit j.val=true∧dualBad m r w j:=by
 classical
 let wr:RType r→ℝ:=fun i=> w i.val
 let cr:RType r→ℝ:=fun i=> price m w i.val
 let t:ℝ:=(∑i,w i)/2-mass m w
 have h:∀v:RType r→ℝ,(∀i,0≤ v i∧v i≤ wr i)→(∑i,v i)=t→(∑i,w i)^2<50*(∑i,cr i*v i):=by
  intro v bd sz;by_contra! p;exact bad (fill m r mi ri dj w nn v bd sz p)
 rcases SparseReservoirDual29.fail wr cr (fun i=> nn i.val) t (∑i,w i) tp h with small|⟨j,hj⟩
 · left;unfold wr at small;rw[rsum]at small;exact small
 · right;refine ⟨j.val,j.property,?_⟩;unfold dualBad;unfold cr wr t at hj
   have q:=rsum r (fun i=> max (price m w j.val-price m w i) 0*w i)
   rw[q]at hj;exact hj
end Ramsey13ReservoirPhysical29
namespace Ramsey13DualLinear29
open Finset Ramsey13Linear29
open Ramsey13ReservoirPhysical29 (A mass price dualBad)
def one:Row:=fun _=>1
def bit(m:ℕ):Row:=fun i=> if m.testBit i.val then 1 else 0
def C (m:ℕ)(j:Site):Row:=fun i=> if m.testBit i.val=true∧A i j=true then 1 else 0
def t2(m:ℕ):Row:=add one (neg (smul 2 (bit m)))
def hrow(m D:ℕ)(hi:ℤ):Row:=add (smul hi one) (neg (smul D (t2 m)))
def lrow(m D:ℕ)(j:Site)(lo:ℤ):Row:=add (smul D (C m j)) (neg (smul lo one))
def grow(m D:ℕ)(j i:Site)(q:ℤ):Row:=add (smul D (add (C m j) (neg (C m i)))) (neg (smul q one))
def caprow(m r:ℕ):Row:=add (t2 m) (neg (smul 2 (bit r)))
def raw(m D:ℕ)(j:Site)(hi lo:ℤ)(q:Row):Row:=
 add (smul 25 (add (add (smul ((D:ℤ)*hi) (C m j)) (smul ((D:ℤ)*lo) (t2 m))) (neg (smul (lo*hi) one))))
  (add (neg (smul ((D:ℤ)^2) one)) (neg (smul (50*(D:ℤ)) q)))

theorem vOne(w:Weights):Ramsey13Linear29.val w one=∑i,w i:=by simp[Ramsey13Linear29.val,one]
theorem vBit(w:Weights)(m:ℕ):Ramsey13Linear29.val w (bit m)=mass m w:=by
 rw[mass,sum_filter];unfold Ramsey13Linear29.val bit;apply sum_congr rfl;intro i _;split_ifs <;> simp

theorem vC(w:Weights)(m:ℕ)(j:Site):Ramsey13Linear29.val w (C m j)=price m w j:=by
 rw[price,sum_filter];unfold Ramsey13Linear29.val C;apply sum_congr rfl;intro i _;split_ifs <;> simp

theorem vT2(w:Weights)(m:ℕ):Ramsey13Linear29.val w (t2 m)=(∑i,w i)-2*mass m w:=by simp[t2,val_add,val_neg,val_smul,vOne,vBit,sub_eq_add_neg]

theorem vHi(w:Weights)(m D:ℕ)(hi:ℤ):Ramsey13Linear29.val w (hrow m D hi)=(hi:ℝ)*(∑i,w i)-D*((∑i,w i)-2*mass m w):=by simp[hrow,val_add,val_neg,val_smul,vOne,vT2,sub_eq_add_neg]

theorem vLo(w:Weights)(m D:ℕ)(j:Site)(lo:ℤ):Ramsey13Linear29.val w (lrow m D j lo)=D*price m w j-(lo:ℝ)*(∑i,w i):=by simp[lrow,val_add,val_neg,val_smul,vC,vOne,sub_eq_add_neg]

theorem vGap(w:Weights)(m D:ℕ)(j i:Site)(q:ℤ):Ramsey13Linear29.val w (grow m D j i q)=D*(price m w j-price m w i)-(q:ℝ)*(∑i,w i):=by simp[grow,val_add,val_neg,val_smul,vC,vOne,sub_eq_add_neg]

theorem capacity(w:Weights)(m r:ℕ)(small:mass r w<(∑i,w i)/2-mass m w):0< Ramsey13Linear29.val w (caprow m r):=by
 rw[caprow,val_add,val_neg,val_smul,vT2,vBit];norm_num;linarith

theorem vRaw(w:Weights)(m D:ℕ)(j:Site)(hi lo:ℤ)(q:Row):Ramsey13Linear29.val w (raw m D j hi lo q)=
 25*((D:ℝ)*(hi:ℝ)*price m w j+(D:ℝ)*(lo:ℝ)*((∑i,w i)-2*mass m w)-(lo:ℝ)*(hi:ℝ)*(∑i,w i))-(D:ℝ)^2*(∑i,w i)-50*D*Ramsey13Linear29.val w q:=by
 simp only[raw,val_add,val_neg,val_smul,vOne,vT2,vC];push_cast;ring

theorem necessity(w:Weights)(nn:∀i,0≤ w i)(tp:0<∑i,w i)(m r D:ℕ)(dp:0< D)(j:Site)(hi lo:ℤ)(q:Row)
 (hu:0≤ Ramsey13Linear29.val w (hrow m D hi))(hl:0≤ Ramsey13Linear29.val w (lrow m D j lo))
 (qnn:∀i,0≤ q i)(hq:∀i,0< q i→ r.testBit i.val=true∧0≤ Ramsey13Linear29.val w (grow m D j i (q i)))
 (bad:dualBad m r w j):0< Ramsey13Linear29.val w (raw m D j hi lo q):=by
 let T:ℝ:=∑i,w i
 let t:ℝ:=T-2*mass m w
 let l:ℝ:=price m w j
 let u:ℝ:=∑i∈univ.filter (fun i:Site=> r.testBit i.val=true),max (l-price m w i) 0*w i
 have ds:0<(D:ℝ):=by exact_mod_cast dp
 rw[vHi]at hu;change 0≤(hi:ℝ)*T-D*t at hu
 rw[vLo]at hl;change 0≤(D:ℝ)*l-(lo:ℝ)*T at hl
 have prod:=mul_nonneg hu hl
 have prod':(D:ℝ)^2*t*l≤((D:ℝ)*(hi:ℝ)*l+(D:ℝ)*(lo:ℝ)*t-(lo:ℝ)*(hi:ℝ)*T)*T:=by nlinarith only[prod]
 have penn:T*Ramsey13Linear29.val w q≤ D*u:=by
  unfold Ramsey13Linear29.val u;rw[sum_filter,mul_sum,mul_sum];apply sum_le_sum;intro i _
  by_cases z:q i=0
  · simp only[z,Int.cast_zero,zero_mul,mul_zero]
    apply mul_nonneg ds.le;split
    · exact mul_nonneg (le_max_right _ _) (nn i)
    · exact le_rfl
  · have p:0< q i:=lt_of_le_of_ne (qnn i) (Ne.symm z)
    obtain ⟨rm,h⟩:=hq i p;rw[vGap]at h;rw[if_pos rm]
    have h1:(q i:ℝ)*T≤ D*(l-price m w i):=by change 0≤ D*(l-price m w i)-(q i:ℝ)*T at h;linarith
    have h2: (q i:ℝ)*T≤ D*max (l-price m w i) 0:=h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) ds.le)
    calc T*((q i:ℝ)*w i)=((q i:ℝ)*T)*w i:=by ring
         _≤(D*max (l-price m w i) 0)*w i:=mul_le_mul_of_nonneg_right h2 (nn i)
         _=_:=by ring
 have pp:=mul_le_mul_of_nonneg_left penn ds.le
 have b:T^2<25*l*t-50*u:=by unfold dualBad at bad;change T^2<50*(l*(T/2-mass m w)-u) at bad;dsimp[t];nlinarith only[bad]
 have b2:=mul_lt_mul_of_pos_left b (sq_pos_of_pos ds)
 have out:0< T*Ramsey13Linear29.val w (raw m D j hi lo q):=by
  rw[vRaw];change 0< T*(25*(D*hi*l+D*lo*t-lo*hi*T)-D^2*T-50*D*Ramsey13Linear29.val w q)
  nlinarith only[prod',pp,b2]
 by_contra! z
 exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos tp.le z)) out
end Ramsey13DualLinear29
/- An integer coefficient checker can certify nonnegative quadratic inequalities on a simplex.
Arrays below use twice the symmetric polynomial matrix, avoiding any division in coefficient tests. -/
namespace H14Moment
open Finset
variable {n:ℕ}
abbrev Vec (n:ℕ):=Fin n→ℤ
abbrev Mat (n:ℕ):=Fin n→ Fin n→ℤ
def lval (a:Vec n)(w:Fin n→ℝ):ℝ:=∑i,(a i:ℝ)*w i
def qval (A:Mat n)(w:Fin n→ℝ):ℝ:=∑i,∑j,(A i j:ℝ)*w i*w j
def out (a b:Vec n):Mat n:=fun i j=> a i*b j
def sym (a b:Vec n):Mat n:=fun i j=> a i*b j+a j*b i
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
def lsum {K:Type} (t:List K)(g:K→ Vec n):Vec n:=fun i=>(t.map (fun k=> g k i)).sum
def qsum {K:Type} (t:List K)(g:K→ Mat n):Mat n:=fun i j=>(t.map (fun k=> g k i j)).sum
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
abbrev Wt (n:ℕ):=Fin n→ℝ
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
end H14Moment
namespace H14Moment
open Finset
variable {n:ℕ}
abbrev totalW (w:Wt n):ℝ:=∑i,w i
def normMat (n:ℕ):Mat n:=fun _ _=>1
theorem valNorm (w:Wt n):qval (normMat n) w=(totalW w)^2:=by
 have eq:normMat n=out (fun _=>1) (fun _=>1):=by funext i j;rfl
 rw[eq,valOut];simp [lval,pow_two]
theorem cubeContradiction {g:Vec n}(w:Wt n)(hw:∀i,0≤ w i)(pos:0< lval g w)(neg:∀i,g i≤0):False:=by
 have h:lval g w≤0:=by apply sum_nonpos;intro i _;exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg i) (hw i)
 exact (not_lt_of_ge h) pos
structure Pivot (n:ℕ) where
 s:Finset (Fin n)
 k:Fin n
 m:ℕ
def feasible (w:Wt n)(p:Pivot n):Prop:=p.k∉p.s ∧ 2*lval (indicator p.s) w≤ totalW w ∧ totalW w≤2*(lval (indicator p.s) w + w p.k)
def folded (A:Mat n)(l:List (Pivot n))(P:Mat n):Mat n:=fun i j=> qsum l (fun p u v=>(p.m:ℤ)*cand A p.k p.s u v) i j+P i j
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
abbrev Sol(A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2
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
/- Weighted paired shores for an arbitrary host: independently put the
reservoir site into each shore with fractions q/(p+q) and p/(p+q) so the
two cross energies agree.  No independence of the two outer shores is needed. -/
namespace ErdosPairedShore25
open Finset H14Moment ErdosPhysicalShrink25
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
end ErdosPairedShore25
/- Checkable integer matrix for each recorded paired-shore witness. An arbitrary
real input weighting is interpreted by the graph itself, never by trusting a
precomputed numerical entry. -/
namespace ErdosPairedMatrix25
open Finset H14Moment
variable {n:ℕ}
def rest(M L:Finset (Fin n)):=univ\(M∪L)
def cross(A:Mat n)(M L:Finset (Fin n))(t:Vec n):Mat n:=fun i j=> if i∈M ∧ j∈L then (t i)^2*A i j else 0
private theorem crossValue(A:Mat n)(M L:Finset (Fin n))(t:Vec n)(w:Wt n):qval (cross A M L t) w=
 ∑i,H14Moment.restrict M w i*(t i:ℝ)^2*dotA A i (H14Moment.restrict L w):=by
 unfold qval dotA;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _
 by_cases mm:i∈M <;> by_cases ll:j∈L <;> simp [cross,H14Moment.restrict,mm,ll]
 ring

def margin(A:Mat n)(M L:Finset (Fin n))(t:Vec n):Mat n:=fun i j=>
 10000*(masked A L i j+masked A (rest M L) i j)+2*(cross A M L t i j+cross A M (rest M L) (fun k=>100-t k) i j)+(-400)*normMat n i j

def Compatible(A:Mat n)(M L:Finset (Fin n)):Prop:=Disjoint M L ∧ ∀i∈M,∀j∈M,A i j=0
instance(A:Mat n)(M L:Finset (Fin n)):Decidable (Compatible A M L):=by unfold Compatible;infer_instance

theorem necessary(A:Mat n)(sy:∀i j,A i j=A j i)(an:∀i j,0≤ A i j)(M L:Finset (Fin n))(t:Vec n)(c:Compatible A M L)(w:Wt n)(nn:∀i,0≤ w i)(bad:¬ErdosPhysicalShrink25.Sol A w):0< qval (margin A M L t) w:=by
 let R:=rest M L
 have rn(X:Finset (Fin n))(i):0≤ H14Moment.restrict X w i:=by by_cases h:i∈X <;> simp[H14Moment.restrict,h,nn i]
 have partition(i):w i=H14Moment.restrict L w i+H14Moment.restrict R w i+H14Moment.restrict M w i:=by
  by_cases mm:i∈M
  · have ll:i∉L:=Finset.disjoint_left.mp c.1 mm;simp [H14Moment.restrict,R,rest,mm,ll]
  · by_cases ll:i∈L <;> simp [H14Moment.restrict,R,rest,mm,ll]
 have independent(i j):A i j=0 ∨ H14Moment.restrict M w i=0 ∨ H14Moment.restrict M w j=0:=by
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

namespace HostPhysical29
open Finset H14Moment ErdosPhysicalShrink25
variable {n:ℕ}
abbrev W := Wt n
def sites (s:ℕ) : Finset (Fin n):=univ.filter (fun i=> s.testBit i.val)
def vmask(s:ℕ):Vec n:=indicator (sites s)
def one : Vec n:=fun _=>1
def getrow(a:Array ℤ):Vec n:=fun i=> a[i.val]?.getD 0
def mass(s:ℕ)(w:Wt n):ℝ:=lval (vmask s) w
theorem massEq(s:ℕ)(w:Wt n):mass s w=∑i∈sites s,w i:=by
 unfold mass vmask lval indicator
 simp only[ite_mul,Int.cast_ite,Int.cast_one,Int.cast_zero,one_mul,zero_mul,←sum_filter]
 congr 1;ext i;simp
theorem lvalOne(w:Wt n):lval one w=totalW w:=by simp[lval,one,totalW]
theorem maskNonneg(s:ℕ)(w:Wt n)(nn:∀i,0≤ w i):0≤ mass s w:=by
 rw[massEq];exact sum_nonneg fun i _=> nn i
theorem subsetMass(s t:ℕ)(w:Wt n)(nn:∀i,0≤ w i)(sub:(sites s:Finset (Fin n))⊆sites t):mass s w≤ mass t w:=by
 rw[massEq,massEq];exact sum_le_sum_of_subset_of_nonneg sub fun i _ _=> nn i
theorem lvale (v:Vec n)(w:Wt n):lval v w=∑i,(v i:ℝ)*w i:=rfl
theorem lAdd (a b:Vec n)(w:Wt n):lval (fun i=> a i+b i) w=lval a w+lval b w:=by simp[lval,add_mul,sum_add_distrib]
theorem lScale (a:ℤ)(v:Vec n)(w:Wt n):lval (fun i=> a*v i) w=(a:ℝ)*lval v w:=by simp[lval,mul_sum,mul_assoc]
theorem lMono(a b:Vec n)(w:Wt n)(nn:∀i,0≤ w i)(le:∀i,a i≤ b i):lval a w≤ lval b w:=by
 unfold lval;apply sum_le_sum;intro i _;exact mul_le_mul_of_nonneg_right (by exact_mod_cast le i) (nn i)

theorem productSound (a b:Vec n)(w:Wt n)(pa:0≤ lval a w)(pb:0≤ lval b w):0≤ qval (sym a b) w:=by
 rw[valSym];positivity
theorem strictProduct(a b:Vec n)(w:Wt n)(pa:0< lval a w)(pb:0< lval b w):0< qval (sym a b) w:=by
 rw[valSym];positivity
theorem hallSound(s h:ℕ)(w:Wt n)(nn:∀i,0≤ w i)(gain:0< mass s w→23*mass s w+2*totalW w<25*mass h w):
 0≤ qval (sym (vmask s) (fun i=>25*vmask h i-23*vmask s i-2)) w:=by
 rw[valSym]
 have eq:lval (fun i=>25*vmask h i-23*vmask s i-2) w=25*mass h w-23*mass s w-2*totalW w:=by
  simp only[lval,mass,totalW,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]
 rw[eq];change 0≤2*mass s w*_
 rcases eq_or_lt_of_le (maskNonneg s w nn) with z|p
 · rw[←z];simp
 · have g:=gain p;positivity [show 0≤25*mass h w-23*mass s w-2*totalW w by linarith]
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
 qval (crossMask A s t) w=2*form A (H14Moment.restrict (sites s) w) (H14Moment.restrict (sites t) w):=by
 have de:crossMask A s t=fun i j=>(if i∈sites s ∧ j∈sites t then A i j else 0)+(if i∈sites t ∧ j∈sites s then A i j else 0):=by
  funext i j
  by_cases a:i∈sites s <;> by_cases b:i∈sites t <;> by_cases c:j∈sites s <;> by_cases d:j∈sites t <;> simp [crossMask,a,b,c,d]
  all_goals exact False.elim (disjoint_left.mp dis a b)
 rw[de,valAdd]
 have h(u v:ℕ):qval (fun i j=> if i∈sites u ∧ j∈sites v then A i j else 0) w=form A (H14Moment.restrict (sites u) w) (H14Moment.restrict (sites v) w):=by
  unfold qval form;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  by_cases a:i∈sites u <;> by_cases b:j∈sites v <;> simp[H14Moment.restrict,a,b]
 rw[h,h,formSwap A sy];ring
theorem indepZero(A:Mat n)(s:ℕ)(w:Wt n)(ind:∀i∈sites s,∀j∈sites s,A i j=0):qval A (H14Moment.restrict (sites s) w)=0:=by
 rw[←maskQ];have e:masked A (sites s)=fun _ _=>0:=by
  funext i j;by_cases a:i∈sites s <;> by_cases b:j∈sites s <;> simp [masked,a,b,ind]
 rw[e];simp[qval]

def tariffRow(A:Mat n)(s t:ℕ)(r d:ℤ):Mat n:=
 fun i j=>100*r*r*crossMask A s t i j+(-4*r*d)*sym (vmask t) one i j+
   d*d*sym (vmask t) (fun k=>1-2*vmask s k) i j
theorem tariffSound(A:Mat n)(sy:∀i j,A i j=A j i)
 (w:Wt n)(nn:∀i,0≤ w i)(bad:¬Sol A w)(s t:ℕ)(r d:ℤ)(rp:0< r)(_dp:0< d)
 (dis:Disjoint (sites s:Finset (Fin n)) (sites t))
 (ia:∀i∈sites s,∀j∈sites s,A i j=0)(ib:∀i∈sites t,∀j∈sites t,A i j=0)
 (cov:totalW w≤2*(mass s w+mass t w)):0< qval (tariffRow A s t r d) w:=by
 let u:=H14Moment.restrict (sites s) w
 let v:=H14Moment.restrict (sites t) w
 have un:∀i,0≤ u i:=by intro i;by_cases h:i∈sites s <;> simp[u,H14Moment.restrict,h,nn]
 have vn:∀i,0≤ v i:=by intro i;by_cases h:i∈sites t <;> simp[v,H14Moment.restrict,h,nn]
 have box(i):u i+v i≤ w i:=by
  by_cases h:i∈sites s
  · have no:i∉sites t:=fun q=> disjoint_left.mp dis h q
    simp[u,v,H14Moment.restrict,h,no]
  · by_cases j:i∈sites t <;> simp[u,v,H14Moment.restrict,h,j,nn]
 have um:totalW u=mass s w:=(indicatorL (sites s) w).symm
 have vm:totalW v=mass t w:=(indicatorL (sites t) w).symm
 obtain ⟨lo,p⟩:=ErdosPhysicalTangent25.product A sy w u v nn un vn box (indepZero A s w ia) (indepZero A t w ib) (by rwa[um,vm]) bad
 rw[um]at lo
 rw[um,vm]at p
 have ez:form A u v=form A (H14Moment.restrict (sites s) w) (H14Moment.restrict (sites t) w):=rfl
 rw[ez]at p
 have diff:0< totalW w-2*mass s w:=by linarith
 have pos:0<(r:ℝ):=by exact_mod_cast rp
 have b0:=maskNonneg t w nn
 have hA:=mul_lt_mul_of_pos_left p (show 0<(r:ℝ)^2 by positivity)
 have hsq:=mul_nonneg b0 (sq_nonneg ((r:ℝ)*totalW w-(d:ℝ)*(totalW w-2*mass s w)/2))
 have eq:lval (fun k=>1-2*vmask s k) w=totalW w-2*mass s w:=by
  simp only[lval,mass,totalW,Int.cast_sub,Int.cast_one,one_mul,Int.cast_mul,Int.cast_ofNat,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]
 unfold tariffRow;rw[valAdd,valAdd,valScale,valScale,valScale,valSym,valSym,crossEval A sy s t dis,lvalOne,eq]
 push_cast
 change 0<(100*(r:ℝ)*r)*(2*form A _ _)+(-4*(r:ℝ)*d)*(2*mass t w*totalW w)+(d:ℝ)*d*(2*mass t w*(totalW w-2*mass s w))
 by_contra! no
 have ub:=mul_nonpos_of_nonpos_of_nonneg no diff.le
 nlinarith only[hA,hsq,ub]
end HostPhysical29
namespace HostQuarter29
open Finset H14Moment ErdosPhysicalShrink25 HostPhysical29
variable {n:ℕ}
lemma sumMass (S:Finset (Fin n))(w:Wt n):totalW (H14Moment.restrict S w)=∑i∈S,w i:=by simp[totalW,H14Moment.restrict]
lemma qNonneg (A:Mat n)(nn:∀i j,0≤ A i j)(w:Wt n)(wn:∀i,0≤ w i):0≤ qval A w:=by
 unfold qval;apply sum_nonneg;intro i _;apply sum_nonneg;intro j _;exact mul_nonneg (mul_nonneg (by exact_mod_cast nn i j) (wn i)) (wn j)
theorem independentQuarter(A:Mat n)
 (binary:∀i j,A i j=0 ∨ A i j=1)
 (tri:∀i j k,A i j=1→ A i k=1→ A j k=0)
 (w:Wt n)(nn:∀i,0≤ w i)(pos:0< totalW w):
 ∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i)∧totalW x=3*totalW w/4∧4*qval A x≤(totalW w)^2:=by
 classical
 let d (i:Fin n):ℝ:=∑j,(A i j:ℝ)*w j
 have ne:(univ:Finset (Fin n)).Nonempty:=by
  by_contra ng
  have em: (univ:Finset (Fin n))=∅:=not_nonempty_iff_eq_empty.mp ng
  have z:totalW w=0:=by unfold totalW;rw[em,sum_empty]
  linarith
 obtain ⟨k,_,maxi⟩:=univ.exists_max_image d ne
 let S:=univ.filter (fun j:Fin n=> A k j=1)
 let D:ℝ:=d k
 have dm:(∑j∈S,w j)=D:=by
  unfold D d;rw[sum_filter];apply sum_congr rfl;intro j _
  rcases binary k j with h|h <;> simp[h]
 have non:0≤ D:=by rw[←dm];exact sum_nonneg fun i _=> nn i
 have total: qval A w≤ D*totalW w:=by
  calc
   qval A w=∑i,w i*d i:=by
    unfold qval d;apply sum_congr rfl;intro i _;rw[mul_sum]
    apply sum_congr rfl;intro j _;ring
   _≤∑i,w i*D:=sum_le_sum fun i _=> mul_le_mul_of_nonneg_left (maxi i (mem_univ i)) (nn i)
   _=_:=by rw[←sum_mul,mul_comm]
 have ind(i:Fin n)(hi:i∈S)(j:Fin n)(hj:j∈S):A i j=0:=tri k i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
 by_cases big:3*totalW w/4≤ D
 · have dp:0< D:=by linarith
   let c:ℝ:=3*totalW w/(4*D)
   let x:Wt n:=fun i=> if i∈S then c*w i else 0
   have c0:0≤ c:=by dsimp only[c];positivity
   have c1:c≤1:=by unfold c;apply (div_le_one₀ (by positivity)).mpr;linarith
   refine ⟨x,?_ ,?_ ,?_⟩
   · intro i;by_cases h:i∈S
     · simp[x,h,mul_nonneg c0 (nn i),mul_le_of_le_one_left (nn i) c1]
     · simp[x,h,nn i]
   · unfold x totalW
     rw[←sum_filter,←mul_sum]
     have eq:univ.filter (fun i:Fin n=> i∈S)=S:=by ext i;simp
     rw[eq,dm];change c*D=3*totalW w/4;unfold c;field_simp
   · have zero:qval A x=0:=by
      unfold qval;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
      by_cases a:i∈S <;> by_cases b:j∈S <;> simp[x,a,b,ind]
     rw[zero,mul_zero];positivity
 · have dp:0< totalW w-D:=by linarith
   let t:= (3*totalW w/4-D)/(totalW w-D)
   have t0:0≤ t:=div_nonneg (by linarith) dp.le
   have t1:t≤1:= (div_le_one₀ dp).mpr (by linarith)
   let x:Wt n:=fun i=> if i∈S then w i else t*w i
   have tsum:t*(totalW w-D)=3*totalW w/4-D:=by dsimp only[t];field_simp
   have boundScalar:4*t*D≤ totalW w:=by
    have hh:4*D*(3*totalW w/4-D)≤ totalW w*(totalW w-D):=by
     nlinarith only[sq_nonneg (totalW w-2*D)]
    unfold t
    rw[show 4*((3*totalW w/4-D)/(totalW w-D))*D=4*D*(3*totalW w/4-D)/(totalW w-D) by ring]
    exact (div_le_iff₀ dp).mpr hh
   refine ⟨x,?_ ,?_ ,?_⟩
   · intro i;by_cases h:i∈S <;> simp[x,h,nn,mul_nonneg t0 (nn i),mul_le_of_le_one_left (nn i) t1]
   · unfold totalW
     rw[←sum_add_sum_compl S x]
     have f1:(∑i∈S,x i)=D:=by
      rw[←dm];apply sum_congr rfl;intro i hi;simp[x,hi]
     have f2:(∑i∈Sᶜ,x i)=t*(∑i∈Sᶜ,w i):=by
      rw[mul_sum];apply sum_congr rfl;intro i hi;simp[x,mem_compl.mp hi]
     rw[f1,f2]
     have hz:(∑i∈Sᶜ,w i)=totalW w-D:=by
      have q:=sum_add_sum_compl S w;rw[dm]at q;change D+_ =totalW w at q;linarith
     rw[hz];linarith only[tsum]
   · have qle:qval A x≤ t*qval A w:=by
      unfold qval;simp only[mul_sum];apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
      rcases binary i j with z|e
      · simp[z]
      · by_cases s:i∈S <;> by_cases r:j∈S
        · exact False.elim (Int.zero_ne_one ((ind i s j r).symm.trans e))
        · simp[x,s,r,e];nlinarith only
        · simp[x,s,r,e];nlinarith only
        · simp only[x,s,r,if_false,e,Int.cast_one,one_mul];nlinarith only[mul_le_mul_of_nonneg_right (show t*t≤ t by nlinarith only[mul_nonneg t0 (sub_nonneg.mpr t1)]) (mul_nonneg (nn i) (nn j))]
     have h:=mul_le_mul_of_nonneg_left total t0
     have a:=mul_le_mul_of_nonneg_right boundScalar pos.le
     nlinarith only[qle,h,a]
theorem boundedFill(A:Mat n)
 (binary:∀i j,A i j=0 ∨ A i j=1)
 (tri:∀i j k,A i j=1→ A i k=1→ A j k=0)
 (w:Wt n)(nn:∀i,0≤ w i)(pos:0< totalW w)(target r:ℝ)(tp:0< target)(tc:target≤ totalW w)
 (hq:target*totalW w+r^2≤2*r*totalW w):
 ∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i)∧totalW x=target∧qval A x≤ r^2:=by
 classical
 let d (i:Fin n):ℝ:=∑j,(A i j:ℝ)*w j
 have ne:(univ:Finset (Fin n)).Nonempty:=by
  by_contra ng
  have em: (univ:Finset (Fin n))=∅:=not_nonempty_iff_eq_empty.mp ng
  have z:totalW w=0:=by unfold totalW;rw[em,sum_empty]
  linarith
 obtain ⟨k,_,maxi⟩:=univ.exists_max_image d ne
 let S:=univ.filter (fun j:Fin n=> A k j=1)
 let D:ℝ:=d k
 have dm:(∑j∈S,w j)=D:=by
  unfold D d;rw[sum_filter];apply sum_congr rfl;intro j _
  rcases binary k j with h|h <;> simp[h]
 have non:0≤ D:=by rw[←dm];exact sum_nonneg fun i _=> nn i
 have total: qval A w≤ D*totalW w:=by
  calc
   qval A w=∑i,w i*d i:=by
    unfold qval d;apply sum_congr rfl;intro i _;rw[mul_sum]
    apply sum_congr rfl;intro j _;ring
   _≤∑i,w i*D:=sum_le_sum fun i _=> mul_le_mul_of_nonneg_left (maxi i (mem_univ i)) (nn i)
   _=_:=by rw[←sum_mul,mul_comm]
 have ind(i:Fin n)(hi:i∈S)(j:Fin n)(hj:j∈S):A i j=0:=tri k i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
 by_cases big:target≤ D
 · have dp:0< D:=by linarith
   let c:ℝ:=target/D
   let x:Wt n:=fun i=> if i∈S then c*w i else 0
   have c0:0≤ c:=by dsimp only[c];positivity
   have c1:c≤1:=by unfold c;apply (div_le_one₀ (by positivity)).mpr;linarith
   refine ⟨x,?_ ,?_ ,?_⟩
   · intro i;by_cases h:i∈S
     · simp[x,h,mul_nonneg c0 (nn i),mul_le_of_le_one_left (nn i) c1]
     · simp[x,h,nn i]
   · unfold x totalW
     rw[←sum_filter,←mul_sum]
     have eq:univ.filter (fun i:Fin n=> i∈S)=S:=by ext i;simp
     rw[eq,dm];change c*D=target;unfold c;field_simp
   · have zero:qval A x=0:=by
      unfold qval;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
      by_cases a:i∈S <;> by_cases b:j∈S <;> simp[x,a,b,ind]
     rw[zero];positivity
 · have dp:0< totalW w-D:=by linarith
   let t:= (target-D)/(totalW w-D)
   have t0:0≤ t:=div_nonneg (by linarith) dp.le
   have t1:t≤1:= (div_le_one₀ dp).mpr (by linarith)
   let x:Wt n:=fun i=> if i∈S then w i else t*w i
   have tsum:t*(totalW w-D)=target-D:=by dsimp only[t];field_simp
   have boundScalar:t*D*totalW w≤ r^2:=by
    have mul:=mul_le_mul_of_nonneg_right hq non
    have sq:=mul_nonneg pos.le (sq_nonneg (D-r))
    have hh:D*(target-D)*totalW w≤ r^2*(totalW w-D):=by nlinarith only[mul,sq]
    unfold t
    rw[show ((target-D)/(totalW w-D))*D*totalW w=D*(target-D)*totalW w/(totalW w-D) by ring]
    exact (div_le_iff₀ dp).mpr hh
   refine ⟨x,?_ ,?_ ,?_⟩
   · intro i;by_cases h:i∈S <;> simp[x,h,nn,mul_nonneg t0 (nn i),mul_le_of_le_one_left (nn i) t1]
   · unfold totalW
     rw[←sum_add_sum_compl S x]
     have f1:(∑i∈S,x i)=D:=by
      rw[←dm];apply sum_congr rfl;intro i hi;simp[x,hi]
     have f2:(∑i∈Sᶜ,x i)=t*(∑i∈Sᶜ,w i):=by
      rw[mul_sum];apply sum_congr rfl;intro i hi;simp[x,mem_compl.mp hi]
     rw[f1,f2]
     have hz:(∑i∈Sᶜ,w i)=totalW w-D:=by
      have q:=sum_add_sum_compl S w;rw[dm]at q;change D+_ =totalW w at q;linarith
     rw[hz];linarith only[tsum]
   · have qle:qval A x≤ t*qval A w:=by
      unfold qval;simp only[mul_sum];apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
      rcases binary i j with z|e
      · simp[z]
      · by_cases s:i∈S <;> by_cases r:j∈S
        · exact False.elim (Int.zero_ne_one ((ind i s j r).symm.trans e))
        · simp[x,s,r,e];nlinarith only
        · simp[x,s,r,e];nlinarith only
        · simp only[x,s,r,if_false,e,Int.cast_one,one_mul];nlinarith only[mul_le_mul_of_nonneg_right (show t*t≤ t by nlinarith only[mul_nonneg t0 (sub_nonneg.mpr t1)]) (mul_nonneg (nn i) (nn j))]
     have h:=mul_le_mul_of_nonneg_left total t0
     nlinarith only[qle,h,boundScalar]
theorem antineighbour(A:Mat n)
 (binary:∀i j,A i j=0 ∨ A i j=1)(sy:∀i j,A i j=A j i)
 (tri:∀i j k,A i j=1→ A i k=1→ A j k=0)
 (w:Wt n)(nn:∀i,0≤ w i)(pos:0< totalW w)(bad:¬Sol A w)
 (s t:ℕ)(dis:Disjoint (sites s:Finset (Fin n)) (sites t))
 (ind:∀i∈sites s,∀j∈sites s,A i j=0)
 (anti:∀i∈sites s,∀j∈sites t,A i j=0):
 5*mass t w*(10*mass s w-totalW w)<2*(totalW w)^2:=by
 classical
 let u:=H14Moment.restrict (sites s) w
 let v:=H14Moment.restrict (sites t) w
 have un(i):0≤ u i:=by by_cases h:i∈sites s <;> simp[u,H14Moment.restrict,h,nn]
 have ub(i):u i≤ w i:=by by_cases h:i∈sites s <;> simp[u,H14Moment.restrict,h,nn]
 have vn(i):0≤ v i:=by by_cases h:i∈sites t <;> simp[v,H14Moment.restrict,h,nn]
 have vm:totalW v=mass t w:=(indicatorL (sites t) w).symm
 have um:totalW u=mass s w:=(indicatorL (sites s) w).symm
 have zero:qval A u=0:=indepZero A s w ind
 have au:2*mass s w< totalW w:=by
  by_contra! h
  apply bad
  exact scaleDown A w u nn (fun i=>⟨un i,ub i⟩) (by rwa[um]) (by rw[zero,mul_zero];positivity)
 by_contra! h
 let d:=totalW w/2-mass s w
 let r:=totalW w/5
 have dpos:0< d:=by dsimp only[d];linarith
 have cnon:=maskNonneg t w nn
 have pro:0<(mass t w)*(mass s w-totalW w/10):=by nlinarith only[h,sq_pos_of_pos pos]
 have cpos:0< mass t w:=by
  by_contra! q
  have z:mass t w=0:=le_antisymm q cnon
  rw[z,zero_mul]at pro;exact lt_irrefl _ pro
 have ap:0< mass s w-totalW w/10:=by
  by_contra! q;exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos cpos.le q)) pro
 have dc:d≤ mass t w:=by
  by_contra! nb
  have mul:=mul_lt_mul_of_pos_right nb ap
  have sq:=sq_nonneg (mass s w-3*totalW w/10)
  dsimp only[d]at mul;nlinarith only[h,mul,sq]
 have hq:d*mass t w+r^2≤2*r*mass t w:=by dsimp only[d,r];nlinarith only[h]
 obtain ⟨y,yb,ym,yc⟩:=boundedFill A binary tri v vn (by rwa[vm]) d r dpos (by rwa[vm]) (by rwa[vm])
 let x:Wt n:=fun i=> u i+y i
 have yn(i):0≤ y i:=(yb i).1
 have y0(i)(h:i∉sites t):y i=0:=le_antisymm (by simpa only[v,H14Moment.restrict,if_neg h] using (yb i).2) (yn i)
 have cap(i):0≤ x i ∧ x i≤ w i:=by
  refine ⟨add_nonneg (un i) (yn i),?_⟩
  by_cases a:i∈sites s
  · have nt:i∉sites t:=fun q=> disjoint_left.mp dis a q
    simp[x,u,H14Moment.restrict,a,y0 i nt]
  · have b:(v i)≤ w i:=by by_cases c:i∈sites t <;> simp[v,H14Moment.restrict,c,nn]
    simpa [x,u,H14Moment.restrict,a] using (yb i).2.trans b
 have cross:form A u y=0:=by
  unfold form;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
  by_cases a:i∈sites s <;> by_cases b:j∈sites t
  · simp[anti i a j b]
  · simp[y0 j b]
  · simp[u,H14Moment.restrict,a]
  · simp[u,H14Moment.restrict,a]
 have eq:qval A x=qval A y:=by
  change form A (fun i=> u i+y i) (fun i=> u i+y i)=form A y y
  rw[formAddL,formAddR,formAddR,formSwap A sy y u,cross]
  change qval A u+0+(0+qval A y)=qval A y
  rw[zero];ring
 apply bad
 refine ⟨x,cap,?_ ,?_⟩
 · change (∑i,(u i+y i))=totalW w/2
   rw[sum_add_distrib];change totalW u+totalW y=totalW w/2
   rw[um,ym];dsimp only[d];ring
 · rw[eq];dsimp only[r]at yc;nlinarith only[yc]

def antiRow(s t:ℕ):Mat n:=fun i j=>2*sym one one i j+(-5)*sym (vmask t) (fun k=>10*vmask s k-1) i j
theorem antiSound(A:Mat n)
 (binary:∀i j,A i j=0 ∨ A i j=1)(sy:∀i j,A i j=A j i)
 (tri:∀i j k,A i j=1→ A i k=1→ A j k=0)
 (w:Wt n)(nn:∀i,0≤ w i)(pos:0< totalW w)(bad:¬Sol A w)
 (s t:ℕ)(dis:Disjoint (sites s:Finset (Fin n)) (sites t))
 (ind:∀i∈sites s,∀j∈sites s,A i j=0)
 (anti:∀i∈sites s,∀j∈sites t,A i j=0):0< qval (antiRow s t) w:=by
 have h:=antineighbour A binary sy tri w nn pos bad s t dis ind anti
 have eq:lval (fun k=>10*vmask s k-1) w=10*mass s w-totalW w:=by
  simp only[lval,mass,totalW,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_one,sub_mul,sum_sub_distrib,mul_assoc,mul_sum,one_mul]
 unfold antiRow;rw[valAdd,valScale,valScale,valSym,valSym,lvalOne,eq]
 push_cast
 change 0<2*(2*totalW w*totalW w)+(-5)*(2*mass t w*(10*mass s w-totalW w))
 nlinarith only[h]

theorem fractionalAnti(A:Mat n)
 (binary:∀i j,A i j=0 ∨ A i j=1)(sy:∀i j,A i j=A j i)
 (tri:∀i j k,A i j=1→ A i k=1→ A j k=0)
 (w:Wt n)(nn:∀i,0≤ w i)(pos:0< totalW w)(bad:¬Sol A w)
 (u v:Wt n)(un:∀i,0≤ u i)(vn:∀i,0≤ v i)
 (box:∀i,u i+v i≤ w i)(zero:qval A u=0)
 (anti:∀i j,A i j≠0→ u i*v j=0):
 5*totalW v*(10*totalW u-totalW w)<2*(totalW w)^2:=by
 classical
 have ub(i):u i≤ w i:=by linarith only[box i,vn i]
 have au:2*totalW u< totalW w:=by
  by_contra! h
  apply bad
  exact scaleDown A w u nn (fun i=>⟨un i,ub i⟩) h (by rw[zero,mul_zero];positivity)
 by_contra! h
 let d:=totalW w/2-totalW u
 let r:=totalW w/5
 have dpos:0< d:=by dsimp only[d];linarith
 have cnon:0≤ totalW v:=sum_nonneg fun i _=> vn i
 have pro:0<(totalW v)*(totalW u-totalW w/10):=by nlinarith only[h,sq_pos_of_pos pos]
 have cpos:0< totalW v:=by
  by_contra! q
  have z:totalW v=0:=le_antisymm q cnon
  rw[z,zero_mul]at pro;exact lt_irrefl _ pro
 have ap:0< totalW u-totalW w/10:=by
  by_contra! q;exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos cpos.le q)) pro
 have dc:d≤ totalW v:=by
  by_contra! nb
  have mul:=mul_lt_mul_of_pos_right nb ap
  have sq:=sq_nonneg (totalW u-3*totalW w/10)
  dsimp only[d]at mul;nlinarith only[h,mul,sq]
 have hq:d*totalW v+r^2≤2*r*totalW v:=by dsimp only[d,r];nlinarith only[h]
 obtain ⟨y,yb,ym,yc⟩:=boundedFill A binary tri v vn cpos d r dpos dc hq
 let x:Wt n:=fun i=> u i+y i
 have yn(i):0≤ y i:=(yb i).1
 have cap(i):0≤ x i ∧ x i≤ w i:=
  ⟨add_nonneg (un i) (yn i),by dsimp only[x];linarith only[(yb i).2,box i]⟩
 have cross:form A u y=0:=by
  unfold form;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
  by_cases a:A i j=0
  · simp[a]
  · have eq:=anti i j a
    rcases mul_eq_zero.mp eq with z|z
    · simp[z]
    · have yz:y j=0:=le_antisymm (by simpa only[z] using (yb j).2) (yn j)
      simp[yz]
 have eq:qval A x=qval A y:=by
  change form A (fun i=> u i+y i) (fun i=> u i+y i)=form A y y
  rw[formAddL,formAddR,formAddR,formSwap A sy y u,cross]
  change qval A u+0+(0+qval A y)=qval A y
  rw[zero];ring
 apply bad
 refine ⟨x,cap,?_ ,?_⟩
 · change (∑i,(u i+y i))=totalW w/2
   rw[sum_add_distrib];change totalW u+totalW y=totalW w/2
   rw[ym];dsimp only[d];ring
 · rw[eq];dsimp only[r]at yc;nlinarith only[yc]

def scaledAntiRow(s t:ℕ)(r d:ℤ):Mat n:=
 fun i j=>2*d*d*sym one one i j+(-5)*sym (fun k=> d*vmask t k+(d-r)*vmask s k) (fun k=>10*r*vmask s k-d) i j

theorem scaledAntiSound(A:Mat n)
 (binary:∀i j,A i j=0 ∨ A i j=1)(sy:∀i j,A i j=A j i)
 (tri:∀i j k,A i j=1→ A i k=1→ A j k=0)
 (w:Wt n)(nn:∀i,0≤ w i)(pos:0< totalW w)(bad:¬Sol A w)
 (s t:ℕ)(dis:Disjoint (sites s:Finset (Fin n)) (sites t))
 (ind:∀i∈sites s,∀j∈sites s,A i j=0)
 (anti:∀i∈sites s,∀j∈sites t,A i j=0)
 (r d:ℤ)(rp:0≤ r)(dp:0< d)(rd:r≤ d):
 0< qval (scaledAntiRow s t r d) w:=by
 classical
 let f:ℝ:=(r:ℝ)/(d:ℝ)
 let I:=H14Moment.restrict (sites s) w
 let C:=H14Moment.restrict (sites t) w
 let u:Wt n:=fun i=> f*I i
 let v:Wt n:=fun i=> C i+(1-f)*I i
 have pr:0≤(r:ℝ):=by exact_mod_cast rp
 have pd:0<(d:ℝ):=by exact_mod_cast dp
 have fr:0≤ f:=div_nonneg pr pd.le
 have fl:f≤1:=(div_le_one₀ pd).mpr (by exact_mod_cast rd)
 have inon(i):0≤ I i:=by by_cases h:i∈sites s <;> simp[I,H14Moment.restrict,h,nn]
 have cnon(i):0≤ C i:=by by_cases h:i∈sites t <;> simp[C,H14Moment.restrict,h,nn]
 have un(i):0≤ u i:=mul_nonneg fr (inon i)
 have vn(i):0≤ v i:=add_nonneg (cnon i) (mul_nonneg (sub_nonneg.mpr fl) (inon i))
 have bc(i):I i+C i≤ w i:=by
  by_cases a:i∈sites s
  · have nt:i∉sites t:=fun q=> disjoint_left.mp dis a q
    simp[I,C,H14Moment.restrict,a,nt]
  · by_cases b:i∈sites t <;> simp[I,C,H14Moment.restrict,a,b,nn]
 have bx(i):u i+v i≤ w i:=by
  have eq:u i+v i=I i+C i:=by dsimp only[u,v];ring
  rw[eq];exact bc i
 have zero:qval A u=0:=by dsimp only[u];rw[scaleQ,indepZero A s w ind];simp
 have cross(i j)(ne:A i j≠0):u i*v j=0:=by
  by_cases a:i∈sites s
  · have b:j∉sites s:=fun z=> ne (ind i a j z)
    have c:j∉sites t:=fun z=> ne (anti i a j z)
    simp[u,v,I,C,H14Moment.restrict,a,b,c]
  · simp[u,I,H14Moment.restrict,a]
 have eqI:totalW I=mass s w:=(indicatorL (sites s) w).symm
 have eqC:totalW C=mass t w:=(indicatorL (sites t) w).symm
 have eqU:totalW u=f*mass s w:=by
  dsimp only[u,totalW];rw[←mul_sum];change f*totalW I=_;rw[eqI]
 have eqV:totalW v=mass t w+(1-f)*mass s w:=by
  simp only[v,totalW,sum_add_distrib,←mul_sum];change totalW C+(1-f)*totalW I=_
  rw[eqC,eqI]
 have h:=fractionalAnti A binary sy tri w nn pos bad u v un vn bx zero cross
 rw[eqU,eqV]at h
 have uf:f*(d:ℝ)=r:=div_mul_cancel₀ _ pd.ne'
 have efv:(mass t w+(1-f)*mass s w)*(d:ℝ)=(d:ℝ)*mass t w+((d:ℝ)-r)*mass s w:=by nlinarith only[congrArg (fun z:ℝ=> z*mass s w) uf]
 have efu:(10*(f*mass s w)-totalW w)*(d:ℝ)=10*(r:ℝ)*mass s w-(d:ℝ)*totalW w:=by nlinarith only[congrArg (fun z:ℝ=> z*mass s w) uf]
 have h2:=mul_lt_mul_of_pos_right h (sq_pos_of_pos pd)
 have e1:lval (fun k=> d*vmask t k+(d-r)*vmask s k) w=(d:ℝ)*mass t w+((d:ℝ)-r)*mass s w:=by
  simp only[lval,mass,Int.cast_add,Int.cast_mul,Int.cast_sub,add_mul,sum_add_distrib,mul_assoc,mul_sum]
 have e2:lval (fun k=>10*r*vmask s k-d) w=10*(r:ℝ)*mass s w-(d:ℝ)*totalW w:=by
  simp only[lval,mass,totalW,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]
 unfold scaledAntiRow;rw[valAdd,valScale,valScale,valSym,valSym,lvalOne,e1,e2]
 push_cast
 nlinarith only[h2,congrArg₂ (·*·) efv efu]

end HostQuarter29


namespace Ramsey13AntiLinear29
open Finset Ramsey13Linear29 Ramsey13DualLinear29
open Ramsey13ReservoirPhysical29 (A Indep mass Sol)
open H14Moment

def mat:Mat 13:=fun i j=> if A i j then 1 else 0
lemma binary:∀i j,mat i j=0∨mat i j=1:=by decide +kernel
lemma sym:∀i j,mat i j=mat j i:=by decide +kernel
lemma tri:∀i j k,mat i j=1→ mat i k=1→ mat j k=0:=by decide +kernel

def Hoods(m h:ℕ):Prop:=(∀i:Site,m.testBit i.val=true→ h.testBit i.val=false)∧
 (∀i j:Site,m.testBit i.val=true→ A i j=true→ h.testBit j.val=true)
instance(m h:ℕ):Decidable (Hoods m h):=by unfold Hoods;infer_instance

theorem matrixBad(w:Weights)(bad:¬Sol w):¬ErdosPhysicalShrink25.Sol mat w:=by
 intro ⟨x,bd,sz,pay⟩;apply bad;refine ⟨x,bd,sz,?_⟩
 have eq:qval mat x=∑i:Site,∑j:Site,if A i j then x i*x j else 0:=by
  unfold qval mat;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;split_ifs <;> simp
 rwa[←eq]

theorem fraction(w:Weights)(nn:∀i,0≤ w i)(tp:0< totalW w)(bad:¬Sol w)
 (m h:ℕ)(mi:Indep m)(hh:Hoods m h)(t:ℝ)(tn:0≤ t)(ta:t≤ mass m w):
 5*(totalW w-mass h w-t)*(10*t-totalW w)<2*(totalW w)^2:=by
 classical
 let a:=mass m w
 let r:ℝ:=if a=0 then 0 else t/a
 have an:0≤ a:=sum_nonneg (fun i _=> nn i)
 have rb:0≤ r∧r≤1:=by
  unfold r;split
  · norm_num
  · rename_i z;have ap:0< a:=lt_of_le_of_ne an (Ne.symm z);exact ⟨div_nonneg tn ap.le,(div_le_one₀ ap).mpr ta⟩
 have ra:r*a=t:=by
  by_cases z:a=0
  · have zt:t=0:=le_antisymm (ta.trans_eq z) tn;simp[r,z,zt]
  · simp only[r,if_neg z];field_simp
 let u:Weights:=fun i=> if m.testBit i.val=true then r*w i else 0
 let v:Weights:=fun i=> if h.testBit i.val=true then 0 else w i-u i
 have un(i):0≤ u i:=by unfold u;split <;> positivity [nn i,rb.1]
 have ub(i):u i≤ w i:=by
  unfold u;split
  · simpa only[one_mul] using mul_le_mul_of_nonneg_right rb.2 (nn i)
  · exact nn i
 have vn(i):0≤ v i:=by
  unfold v;split
  · exact le_rfl
  · exact sub_nonneg.mpr (ub i)
 have box(i):u i+v i≤ w i:=by
  unfold v;split
  · simpa only[add_zero] using ub i
  · ring_nf;exact le_rfl
 have uz:qval mat u=0:=by
  unfold qval;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
  by_cases hi:m.testBit i.val=true <;> by_cases hj:m.testBit j.val=true
  · simp[mat,mi i j hi hj]
  all_goals simp[u,hi,hj]
 have anti:∀i j,mat i j≠0→ u i*v j=0:=by
  intro i j e;by_cases hi:m.testBit i.val=true
  · have ed:A i j=true:=by by_contra! p;simp[mat,p]at e
    have hb:=hh.2 i j hi ed;simp[v,hb]
  · simp[u,hi]
 have um:totalW u=t:=by
  change (∑i,u i)=t;unfold u
  simp only[←mul_ite_zero];rw[←mul_sum,←sum_filter];exact ra
 have vm:totalW v=totalW w-mass h w-t:=by
  have z(i:Site):v i=w i-(if h.testBit i.val=true then w i else 0)-u i:=by
   by_cases hh':h.testBit i.val=true
   · have mn:¬m.testBit i.val=true:=fun p=> by have z:=hh.1 i p;rw[hh']at z;contradiction
     simp[v,u,hh',mn]
   · simp[v,hh']
  change (∑i,v i)=totalW w-mass h w-t
  simp_rw[z];rw[sum_sub_distrib,sum_sub_distrib,←sum_filter];rw[←um];rfl
 have z:=HostQuarter29.fractionalAnti mat binary sym tri w nn tp (matrixBad w bad) u v un vn box uz anti
 rwa[um,vm]at z

def antiSmall(m p q:ℕ):Row:=add (smul p one) (neg (smul q (bit m)))
def antiLarge(h p q:ℕ):Row:=add (smul (5*(q:ℤ)*(10*(p:ℤ)-q)) (bit h)) (neg (smul (5*((q:ℤ)-p)*(10*(p:ℤ)-q)-2*(q:ℤ)^2) one))

theorem antiBranch(w:Weights)(nn:∀i,0≤ w i)(tp:0< totalW w)(bad:¬Sol w)
 (m h p q:ℕ)(mi:Indep m)(hh:Hoods m h)(qp:0< q)(_pq:5*p≥ q)(_up:10*p≤3*q):
 0< Ramsey13Linear29.val w (antiSmall m p q)∨0< Ramsey13Linear29.val w (antiLarge h p q):=by
 let T:=totalW w
 have qP:0<(q:ℝ):=by exact_mod_cast qp
 have pP:0≤(p:ℝ):=by positivity
 by_cases u: (q:ℝ)*mass m w<(p:ℝ)*T
 · left;unfold antiSmall;rw[val_add,val_neg,val_smul,val_smul,vOne,vBit];push_cast;exact sub_pos.mpr u
 · right
   have ta:(p:ℝ)*T/q≤ mass m w:=by apply (div_le_iff₀ qP).mpr;rw[mul_comm (mass m w)];exact le_of_not_gt u
   have tn:0≤(p:ℝ)*T/q:=div_nonneg (mul_nonneg pP tp.le) qP.le
   have f:=fraction w nn tp bad m h mi hh ((p:ℝ)*T/q) tn ta
   have k:=mul_lt_mul_of_pos_left f (sq_pos_of_pos qP)
   field_simp [qP.ne'] at k
   -- Clearing denominators is exact, with q>0. Factor total mass on both sides.
   have z:0< T*(5*(q:ℝ)*(10*(p:ℝ)-q)*mass h w-(5*((q:ℝ)-p)*(10*(p:ℝ)-q)-2*(q:ℝ)^2)*T):=by
    nlinarith only[k]
   have valEq:Ramsey13Linear29.val w (antiLarge h p q)=5*(q:ℝ)*(10*(p:ℝ)-q)*mass h w-(5*((q:ℝ)-p)*(10*(p:ℝ)-q)-2*(q:ℝ)^2)*T:=by
    unfold antiLarge;rw[val_add,val_neg,val_smul,val_smul,vBit,vOne];push_cast;ring
   rw[valEq];by_contra! g;exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos tp.le g)) z
end Ramsey13AntiLinear29
namespace Ramsey13OriginalHeavy30
open Finset Ramsey13Linear29
open Ramsey13ReservoirPhysical29 (A Sol mass Indep)
local instance(m:ℕ):Decidable (Indep m):=by unfold Indep;infer_instance
def hood(i:Site):ℕ:=(#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]:Array ℕ)[i.val]?.getD 0
lemma massOne(w:Weights):mass 1 w=w 0:=by
 have q:(univ:Finset Site).filter (fun i=>(1:ℕ).testBit i.val=true)={0}:=by decide +kernel
 rw[mass,q,sum_singleton]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem heavy0(w:Weights)(nn:∀i,0≤ w i)(tp:0<∑i,w i)(bad:¬Sol w)
 (cap:∀m:ℕ,Indep m→5*mass m w≤2*(∑i,w i))
 (hall:∀i:Site,w i≤ mass (hood i) w):5*w 0<(∑i,w i):=by
 by_contra! h
 let T:ℝ:=∑i,w i
 let H:=5*w 0-T
 have hn:0≤ H:=sub_nonneg.mpr h
 have c85:0≤2*T-5*mass 85 w:=sub_nonneg.mpr (cap 85 (by decide +kernel))
 have c649:0≤2*T-5*mass 649 w:=sub_nonneg.mpr (cap 649 (by decide +kernel))
 have c1097:0≤2*T-5*mass 1097 w:=sub_nonneg.mpr (cap 1097 (by decide +kernel))
 have c1105:0≤2*T-5*mass 1105 w:=sub_nonneg.mpr (cap 1105 (by decide +kernel))
 have c1161:0≤2*T-5*mass 1161 w:=sub_nonneg.mpr (cap 1161 (by decide +kernel))
 have c2193:0≤2*T-5*mass 2193 w:=sub_nonneg.mpr (cap 2193 (by decide +kernel))
 have c2565:0≤2*T-5*mass 2565 w:=sub_nonneg.mpr (cap 2565 (by decide +kernel))
 have c4386:0≤2*T-5*mass 4386 w:=sub_nonneg.mpr (cap 4386 (by decide +kernel))
 have h2:0≤ mass 1162 w-w 2:=sub_nonneg.mpr (hall 2)
 have h3:0≤ mass 2324 w-w 3:=sub_nonneg.mpr (hall 3)
 have h10:0≤ mass 2596 w-w 10:=sub_nonneg.mpr (hall 10)
 have h11:0≤ mass 5192 w-w 11:=sub_nonneg.mpr (hall 11)
 have q:=Ramsey13AntiLinear29.fraction w nn tp bad 1 4386 (by decide +kernel) (by decide +kernel) (mass 1 w) (sum_nonneg (fun i _=> nn i)) le_rfl
 change 5*((∑i,w i)-mass 4386 w-mass 1 w)*(10*mass 1 w-(∑i,w i))<2*(∑i,w i)^2 at q
 rw[massOne]at q
 have strict:0<2*T^2-5*(T-w 0-mass 4386 w)*(10*w 0-T):=by unfold T;linarith only[q]
 have p0:0≤(2*T-5*mass 85 w)*H:=mul_nonneg c85 hn
 have p1:0≤(2*T-5*mass 649 w)*H:=mul_nonneg c649 hn
 have p2:0≤(2*T-5*mass 1097 w)*H:=mul_nonneg c1097 hn
 have p3:0≤(2*T-5*mass 1105 w)*H:=mul_nonneg c1105 hn
 have p4:0≤(2*T-5*mass 1161 w)*H:=mul_nonneg c1161 hn
 have p5:0≤(2*T-5*mass 2193 w)*H:=mul_nonneg c2193 hn
 have p6:0≤(2*T-5*mass 2565 w)*H:=mul_nonneg c2565 hn
 have p7:0≤(2*T-5*mass 4386 w)*w 0:=mul_nonneg c4386 (nn 0)
 have p8:0≤(2*T-5*mass 4386 w)*H:=mul_nonneg c4386 hn
 have p9:0≤(mass 1162 w-w 2)*H:=mul_nonneg h2 hn
 have p10:0≤(mass 2324 w-w 3)*H:=mul_nonneg h3 hn
 have p11:0≤(mass 2596 w-w 10)*H:=mul_nonneg h10 hn
 have p12:0≤(mass 5192 w-w 11)*H:=mul_nonneg h11 hn
 have identity:5*(2*T-5*mass 85 w)*H+5*(2*T-5*mass 649 w)*H+5*(2*T-5*mass 1097 w)*H+5*(2*T-5*mass 1105 w)*H+5*(2*T-5*mass 1161 w)*H+5*(2*T-5*mass 2193 w)*H+10*(2*T-5*mass 2565 w)*H+90*(2*T-5*mass 4386 w)*w 0+33*(2*T-5*mass 4386 w)*H+55*(mass 1162 w-w 2)*H+55*(mass 2324 w-w 3)*H+55*(mass 2596 w-w 10)*H+55*(mass 5192 w-w 11)*H+18*(2*T^2-5*(T-w 0-mass 4386 w)*(10*w 0-T))=0:=by
  have et:T=w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7+w 8+w 9+w 10+w 11+w 12:=by
   unfold T
   have eq:(univ:Finset Site)={0,1,2,3,4,5,6,7,8,9,10,11,12}:=by decide +kernel
   rw[eq,Finset.sum_insert (by decide : (0:Site)∉ ({1,2,3,4,5,6,7,8,9,10,11,12}:Finset Site)),Finset.sum_insert (by decide : (1:Site)∉ ({2,3,4,5,6,7,8,9,10,11,12}:Finset Site)),Finset.sum_insert (by decide : (2:Site)∉ ({3,4,5,6,7,8,9,10,11,12}:Finset Site)),Finset.sum_insert (by decide : (3:Site)∉ ({4,5,6,7,8,9,10,11,12}:Finset Site)),Finset.sum_insert (by decide : (4:Site)∉ ({5,6,7,8,9,10,11,12}:Finset Site)),Finset.sum_insert (by decide : (5:Site)∉ ({6,7,8,9,10,11,12}:Finset Site)),Finset.sum_insert (by decide : (6:Site)∉ ({7,8,9,10,11,12}:Finset Site)),Finset.sum_insert (by decide : (7:Site)∉ ({8,9,10,11,12}:Finset Site)),Finset.sum_insert (by decide : (8:Site)∉ ({9,10,11,12}:Finset Site)),Finset.sum_insert (by decide : (9:Site)∉ ({10,11,12}:Finset Site)),Finset.sum_insert (by decide : (10:Site)∉ ({11,12}:Finset Site)),Finset.sum_insert (by decide : (11:Site)∉ ({12}:Finset Site)),Finset.sum_singleton];ring
  have em85:mass 85 w=w 0+w 2+w 4+w 6:=by
   unfold mass
   have eq:(univ:Finset Site).filter (fun i=>(85:ℕ).testBit i.val=true)={0,2,4,6}:=by decide +kernel
   rw[eq,Finset.sum_insert (by decide : (0:Site)∉ ({2,4,6}:Finset Site)),Finset.sum_insert (by decide : (2:Site)∉ ({4,6}:Finset Site)),Finset.sum_insert (by decide : (4:Site)∉ ({6}:Finset Site)),Finset.sum_singleton];ring
  have em649:mass 649 w=w 0+w 3+w 7+w 9:=by
   unfold mass
   have eq:(univ:Finset Site).filter (fun i=>(649:ℕ).testBit i.val=true)={0,3,7,9}:=by decide +kernel
   rw[eq,Finset.sum_insert (by decide : (0:Site)∉ ({3,7,9}:Finset Site)),Finset.sum_insert (by decide : (3:Site)∉ ({7,9}:Finset Site)),Finset.sum_insert (by decide : (7:Site)∉ ({9}:Finset Site)),Finset.sum_singleton];ring
  have em1097:mass 1097 w=w 0+w 3+w 6+w 10:=by
   unfold mass
   have eq:(univ:Finset Site).filter (fun i=>(1097:ℕ).testBit i.val=true)={0,3,6,10}:=by decide +kernel
   rw[eq,Finset.sum_insert (by decide : (0:Site)∉ ({3,6,10}:Finset Site)),Finset.sum_insert (by decide : (3:Site)∉ ({6,10}:Finset Site)),Finset.sum_insert (by decide : (6:Site)∉ ({10}:Finset Site)),Finset.sum_singleton];ring
  have em1105:mass 1105 w=w 0+w 4+w 6+w 10:=by
   unfold mass
   have eq:(univ:Finset Site).filter (fun i=>(1105:ℕ).testBit i.val=true)={0,4,6,10}:=by decide +kernel
   rw[eq,Finset.sum_insert (by decide : (0:Site)∉ ({4,6,10}:Finset Site)),Finset.sum_insert (by decide : (4:Site)∉ ({6,10}:Finset Site)),Finset.sum_insert (by decide : (6:Site)∉ ({10}:Finset Site)),Finset.sum_singleton];ring
  have em1161:mass 1161 w=w 0+w 3+w 7+w 10:=by
   unfold mass
   have eq:(univ:Finset Site).filter (fun i=>(1161:ℕ).testBit i.val=true)={0,3,7,10}:=by decide +kernel
   rw[eq,Finset.sum_insert (by decide : (0:Site)∉ ({3,7,10}:Finset Site)),Finset.sum_insert (by decide : (3:Site)∉ ({7,10}:Finset Site)),Finset.sum_insert (by decide : (7:Site)∉ ({10}:Finset Site)),Finset.sum_singleton];ring
  have em1162:mass 1162 w=w 1+w 3+w 7+w 10:=by
   unfold mass
   have eq:(univ:Finset Site).filter (fun i=>(1162:ℕ).testBit i.val=true)={1,3,7,10}:=by decide +kernel
   rw[eq,Finset.sum_insert (by decide : (1:Site)∉ ({3,7,10}:Finset Site)),Finset.sum_insert (by decide : (3:Site)∉ ({7,10}:Finset Site)),Finset.sum_insert (by decide : (7:Site)∉ ({10}:Finset Site)),Finset.sum_singleton];ring
  have em2193:mass 2193 w=w 0+w 4+w 7+w 11:=by
   unfold mass
   have eq:(univ:Finset Site).filter (fun i=>(2193:ℕ).testBit i.val=true)={0,4,7,11}:=by decide +kernel
   rw[eq,Finset.sum_insert (by decide : (0:Site)∉ ({4,7,11}:Finset Site)),Finset.sum_insert (by decide : (4:Site)∉ ({7,11}:Finset Site)),Finset.sum_insert (by decide : (7:Site)∉ ({11}:Finset Site)),Finset.sum_singleton];ring
  have em2324:mass 2324 w=w 2+w 4+w 8+w 11:=by
   unfold mass
   have eq:(univ:Finset Site).filter (fun i=>(2324:ℕ).testBit i.val=true)={2,4,8,11}:=by decide +kernel
   rw[eq,Finset.sum_insert (by decide : (2:Site)∉ ({4,8,11}:Finset Site)),Finset.sum_insert (by decide : (4:Site)∉ ({8,11}:Finset Site)),Finset.sum_insert (by decide : (8:Site)∉ ({11}:Finset Site)),Finset.sum_singleton];ring
  have em2565:mass 2565 w=w 0+w 2+w 9+w 11:=by
   unfold mass
   have eq:(univ:Finset Site).filter (fun i=>(2565:ℕ).testBit i.val=true)={0,2,9,11}:=by decide +kernel
   rw[eq,Finset.sum_insert (by decide : (0:Site)∉ ({2,9,11}:Finset Site)),Finset.sum_insert (by decide : (2:Site)∉ ({9,11}:Finset Site)),Finset.sum_insert (by decide : (9:Site)∉ ({11}:Finset Site)),Finset.sum_singleton];ring
  have em2596:mass 2596 w=w 2+w 5+w 9+w 11:=by
   unfold mass
   have eq:(univ:Finset Site).filter (fun i=>(2596:ℕ).testBit i.val=true)={2,5,9,11}:=by decide +kernel
   rw[eq,Finset.sum_insert (by decide : (2:Site)∉ ({5,9,11}:Finset Site)),Finset.sum_insert (by decide : (5:Site)∉ ({9,11}:Finset Site)),Finset.sum_insert (by decide : (9:Site)∉ ({11}:Finset Site)),Finset.sum_singleton];ring
  have em4386:mass 4386 w=w 1+w 5+w 8+w 12:=by
   unfold mass
   have eq:(univ:Finset Site).filter (fun i=>(4386:ℕ).testBit i.val=true)={1,5,8,12}:=by decide +kernel
   rw[eq,Finset.sum_insert (by decide : (1:Site)∉ ({5,8,12}:Finset Site)),Finset.sum_insert (by decide : (5:Site)∉ ({8,12}:Finset Site)),Finset.sum_insert (by decide : (8:Site)∉ ({12}:Finset Site)),Finset.sum_singleton];ring
  have em5192:mass 5192 w=w 3+w 6+w 10+w 12:=by
   unfold mass
   have eq:(univ:Finset Site).filter (fun i=>(5192:ℕ).testBit i.val=true)={3,6,10,12}:=by decide +kernel
   rw[eq,Finset.sum_insert (by decide : (3:Site)∉ ({6,10,12}:Finset Site)),Finset.sum_insert (by decide : (6:Site)∉ ({10,12}:Finset Site)),Finset.sum_insert (by decide : (10:Site)∉ ({12}:Finset Site)),Finset.sum_singleton];ring
  unfold H
  rw[et,em85,em649,em1097,em1105,em1161,em1162,em2193,em2324,em2565,em2596,em4386,em5192];ring
 nlinarith only[p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,strict,identity]

def rot(i j:Site):Site:=j+i
lemma bij:∀i:Site,Function.Bijective (rot i):=by decide +kernel
noncomputable def e(i:Site):Site≃Site:=Equiv.ofBijective (rot i) (bij i)
lemma aut:∀i j k:Site,A (rot i j) (rot i k)=A j k:=by decide +kernel

set_option maxHeartbeats 3000000 in
theorem all(w:Weights)(nn:∀i,0≤ w i)(tp:0<∑i,w i)(bad:¬Sol w)
 (cap:∀I:Finset Site,(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)≤2*(∑i,w i))
 (hall:∀i:Site,w i≤ mass (hood i) w):
 ∀i,5*w i<(∑i,w i):=by
 classical
 intro i
 let E:=e i
 let v:=fun j=> w (E j)
 have tv:(∑j,v j)=∑j,w j:=Equiv.sum_comp E w
 have vn(j:Site):0≤ v j:=nn _
 have vt:0<∑j,v j:=by rwa[tv]
 have vbad:¬Sol v:=by
  intro h;apply bad
  obtain ⟨x,bd,sz,pay⟩:=h
  let y:Site→ℝ:=fun j=> x (E.symm j)
  have yt:(∑j,y j)=∑j,x j:=Equiv.sum_comp E.symm x
  refine ⟨y,?_,?_,?_⟩
  · intro j;have h:=bd (E.symm j);change 0≤ y j∧y j≤ v (E.symm j) at h
    have t:v (E.symm j)=w j:=congrArg w (E.apply_symm_apply j)
    rwa[t]at h
  · rw[yt,sz,tv]
  · have en:(∑j:Site,∑k:Site,if A j k then y j*y k else 0)=∑j:Site,∑k:Site,if A j k then x j*x k else 0:=by
     rw[←Equiv.sum_comp E (fun j:Site=>∑k:Site,if A j k then y j*y k else 0)]
     apply sum_congr rfl;intro j _
     rw[←Equiv.sum_comp E (fun k:Site=> if A (E j) k then y (E j)*y k else 0)]
     apply sum_congr rfl;intro k _
     have h:A (E j) (E k)=A j k:=aut i j k
     simp[h,y]
    change 25*(∑j:Site,∑k:Site,if A j k then y j*y k else 0)≤(∑j,w j)^2
    rw[en,←tv];exact pay
 have vc(m:ℕ)(hm:Indep m):5*mass m v≤2*(∑j,v j):=by
  let I:Finset Site:=univ.filter (fun j=> m.testBit j.val=true)
  let J:=I.image E
  have ji:∀j∈J,∀k∈J,A j k=false:=by
   intro j hj k hk;obtain ⟨a,ha,rfl⟩:=mem_image.mp hj;obtain ⟨b,hb,rfl⟩:=mem_image.mp hk
   change A (rot i a) (rot i b)=false
   rw[aut];exact hm a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have q:=cap J ji
  unfold J at q;rw[sum_image E.injective.injOn]at q
  change 5*mass m v≤2*(∑j,w j)at q
  rwa[tv]
 have vh(j:Site):v j≤ mass (hood j) v:=by
  let N:=univ.filter (fun k:Site=>(hood j).testBit k.val=true)
  have en:N.image E=univ.filter (fun k:Site=>(hood (E j)).testBit k.val=true):=by
   ext k;obtain ⟨l,rfl⟩:=E.surjective k
   simp only[mem_image,mem_filter,mem_univ,true_and]
   have a:A (E j) (E l)=A j l:=aut i j l
   change (hood (E j)).testBit (E l).val=(hood j).testBit l.val at a
   rw[a]
   constructor
   · rintro ⟨x,hx,he⟩;rw[←E.injective he];exact (mem_filter.mp hx).2
   · exact fun h=>⟨l,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have q:=hall (E j);unfold mass at q;rw[←en,sum_image E.injective.injOn]at q;exact q
 have h:=heavy0 v vn vt vbad vc vh
 rw[tv]at h
 have eq:v 0=w i:=by change w (rot i 0)=w i;simp[rot]
 rwa[eq]at h
end Ramsey13OriginalHeavy30

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3:=by
 classical
 intro w nn tot cap hall ex
 by_contra h
 have bad:¬Ramsey13ReservoirPhysical29.Sol w:=by
  intro good;apply h
  obtain ⟨x,bd,sz,pay⟩:=good
  rw[tot]at sz pay
  exact ⟨x,bd,sz,by simpa only[Ramsey13SimpleFrame29.adj,one_pow]using pay⟩
 have tp:0<∑i,w i:=by rw[tot];norm_num
 have c:∀I:Finset (Fin 13),(∀i∈I,∀j∈I,Ramsey13ReservoirPhysical29.A i j=false)→5*(∑i∈I,w i)≤2*(∑i,w i):=by rw[tot];simpa only[Ramsey13SimpleFrame29.adj,mul_one]using cap
 obtain ⟨i,ge⟩:=ex
 have q:=Ramsey13OriginalHeavy30.all w nn tp bad c hall i
 rw[tot]at q;linarith
