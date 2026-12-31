import FormalConjectures.ErdosProblems.«128»
import Mathlib
/-
# Sparse halves near a three-colour model with two biregular channels

Every properly 3-coloured triangle-free finite graph whose two cross
channels incident with a largest colour class are biregular admits a
floor-half of cost at most 199 n²/10000. No balance or equality of the
valencies is assumed. The opposite channel is completely unrestricted.
Two-variable rounding takes an actual half; at most n²/10000 arbitrary
added edges and unlimited missing model edges preserve the 1/50 bound.
The edited graph itself need not be triangle-free for the edit theorem.

The rectangular common-neighbour second moment is combined with a capped
linear occupancy discount. Both four-variable scalar estimates are checked
in the kernel by homogeneous integer polynomial encoding: complete exact
signed radix digit proofs over the unit box, with structural degree, mass,
and no-carry soundness established in Lean. No native_decide or external
numerical assumption. The two remaining hypotheses distinguish 3-colourable
and non-3-colourable triangle-free graphs outside this explicit model zone.
Credit @damred's earlier common-channel moment PR #346689 (19/1000 there
assumes equal sizes and one common valency), and @bigdegenenergy #260573
for the finite rounding method. No claim of mathematical priority or full
solution of unrestricted Erdős #128.
-/
namespace BiregularPoly30

private structure Ex where
 a0 : ℕ
 a1 : ℕ
 b0 : ℕ
 b1 : ℕ
 c0 : ℕ
 c1 : ℕ
 d0 : ℕ
 d1 : ℕ
 deriving DecidableEq, Repr
private abbrev Term:=Ex×ℤ
private abbrev Poly:=List Term

private def zeroEx:Ex:=⟨0,0,0,0,0,0,0,0⟩
private def plusEx (a b:Ex):Ex:=⟨a.a0+b.a0,a.a1+b.a1,a.b0+b.b0,a.b1+b.b1,a.c0+b.c0,a.c1+b.c1,a.d0+b.d0,a.d1+b.d1⟩
private def key(a:Ex):ℕ:=a.a0+32*(a.a1+32*(a.b0+32*(a.b1+32*(a.c0+32*(a.c1+32*(a.d0+32*a.d1))))))
private def unitEx(i:Fin 8):Ex:=⟨if i=0 then 1 else 0,if i=1 then 1 else 0,if i=2 then 1 else 0,if i=3 then 1 else 0,if i=4 then 1 else 0,if i=5 then 1 else 0,if i=6 then 1 else 0,if i=7 then 1 else 0⟩

private def mon(u:Fin 8→ℚ)(a:Ex):ℚ:=u 0^a.a0*u 1^a.a1*u 2^a.b0*u 3^a.b1*u 4^a.c0*u 5^a.c1*u 6^a.d0*u 7^a.d1
lemma monPlus(u:Fin 8→ℚ)(a b:Ex):mon u (plusEx a b)=mon u a*mon u b:=by simp only[mon,plusEx,pow_add];ring
lemma monZero(u:Fin 8→ℚ):mon u zeroEx=1:=by simp[mon,zeroEx]
lemma monUnit(u:Fin 8→ℚ)(i:Fin 8):mon u (unitEx i)=u i:=by fin_cases i <;> simp[mon,unitEx]
lemma monNonneg(u:Fin 8→ℚ)(h:∀i,0≤ u i)(a:Ex):0≤ mon u a:=by
 unfold mon
 exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (h 0) _) (pow_nonneg (h 1) _)) (pow_nonneg (h 2) _)) (pow_nonneg (h 3) _)) (pow_nonneg (h 4) _)) (pow_nonneg (h 5) _)) (pow_nonneg (h 6) _)) (pow_nonneg (h 7) _)

private def termVal(u:Fin 8→ℚ)(a:Term):ℚ:=(a.2:ℚ)*mon u a.1
private def ev(u:Fin 8→ℚ)(p:Poly):ℚ:=(p.map (termVal u)).sum

-- A fuel-bounded merge is structurally recursive on a natural number;
-- unlike a general well-founded sort it is directly kernel-computable.
private def mergeRec : ℕ→ Poly→ Poly→ Poly
 | 0,p,q=> p++q
 | _+1,[],q=> q
 | _+1,p,[]=> p
 | n+1,a::p,b::q=>
   if a.1=b.1 then (a.1,a.2+b.2)::mergeRec n p q
   else if key a.1≤ key b.1 then a::mergeRec n p (b::q)
   else b::mergeRec n (a::p) q
lemma evMergeRec(u:Fin 8→ℚ)(n:ℕ)(p q:Poly):ev u (mergeRec n p q)=ev u p+ev u q:=by
 induction n generalizing p q with
 | zero=> simp[mergeRec,ev]
 | succ n ih=>
  cases p with
  | nil=> simp[mergeRec,ev]
  | cons a p=>
   cases q with
   | nil=> simp[mergeRec,ev]
   | cons b q=>
    simp only[mergeRec];split_ifs with h k
    · have t:=ih p q
      simp only[ev,List.map_cons,List.sum_cons,termVal,Int.cast_add,h]at t ⊢
      rw[t];ring
    · have t:=ih p (b::q)
      simp only[ev,List.map_cons,List.sum_cons]at t ⊢;rw[t];ring
    · have t:=ih (a::p) q
      simp only[ev,List.map_cons,List.sum_cons]at t ⊢;rw[t];ring

private def merge(p q:Poly):Poly:=mergeRec (p.length+q.length) p q
lemma evMerge(u:Fin 8→ℚ)(p q:Poly):ev u (merge p q)=ev u p+ev u q:=evMergeRec u _ p q

private def constant(z:ℤ):Poly:=[(zeroEx,z)]
private def variableP(i:Fin 8):Poly:=[(unitEx i,1)]
private def addP(p q:Poly):Poly:=merge p q
private def negP(p:Poly):Poly:=p.map (fun a=>(a.1,-a.2))
private def mulT(a b:Term):Term:=(plusEx a.1 b.1,a.2*b.2)
private def mulP : Poly→ Poly→ Poly
 | [],_=>[]
 | a::p,q=> merge (q.map (mulT a)) (mulP p q)
private def powP(p:Poly):ℕ→ Poly
 | 0=> constant 1
 | n+1=> mulP p (powP p n)
lemma evConst(u:Fin 8→ℚ)(z:ℤ):ev u (constant z)=z:=by simp[ev,constant,termVal,monZero]
lemma evVar(u:Fin 8→ℚ)(i:Fin 8):ev u (variableP i)=u i:=by simp[ev,variableP,termVal,monUnit]
lemma evAdd(u:Fin 8→ℚ)(p q:Poly):ev u (addP p q)=ev u p+ev u q:=evMerge u p q
lemma evNeg(u:Fin 8→ℚ)(p:Poly):ev u (negP p)= - ev u p:=by
 induction p with
 | nil=> simp[negP,ev]
 | cons a p ih=> simp only[negP,List.map_cons,ev,List.sum_cons,termVal,Int.cast_neg]at ih ⊢;rw[ih];ring
lemma evMulT(u:Fin 8→ℚ)(a b:Term):termVal u (mulT a b)=termVal u a*termVal u b:=by simp only[mulT,termVal,Int.cast_mul,monPlus];ring
lemma evMulRow(u:Fin 8→ℚ)(a:Term)(p:Poly):ev u (p.map (mulT a))=termVal u a*ev u p:=by
 induction p with
 | nil=> simp[ev]
 | cons b p ih=>
  simp only[List.map_cons,ev,List.sum_cons]at ih ⊢
  rw[evMulT,ih];ring
lemma evMul(u:Fin 8→ℚ)(p q:Poly):ev u (mulP p q)=ev u p*ev u q:=by
 induction p with
 | nil=> simp[mulP,ev]
 | cons a p ih=> rw[mulP,evMerge,evMulRow,ih];simp only[ev,List.map_cons,List.sum_cons];ring
lemma evPow(u:Fin 8→ℚ)(p:Poly)(n:ℕ):ev u (powP p n)=(ev u p)^n:=by
 induction n with
 | zero=> simp[powP,evConst]
 | succ n ih=> rw[powP,evMul,ih,pow_succ];ring
lemma evNonneg(u:Fin 8→ℚ)(hu:∀i,0≤ u i)(p:Poly)(hp:∀a∈p,0≤ a.2):0≤ ev u p:=by
 induction p with
 | nil=> simp[ev]
 | cons a p ih=>
  have ha:0≤ termVal u a:=mul_nonneg (by exact_mod_cast hp a (by simp)) (monNonneg u hu a.1)
  have ht:=ih (fun b hb=> hp b (by simp[hb]))
  unfold ev at ht ⊢;simp only[List.map_cons,List.sum_cons];exact add_nonneg ha ht

private structure HP where
 d0 : ℕ
 d1 : ℕ
 d2 : ℕ
 d3 : ℕ
 p : Poly
 deriving DecidableEq

private def cH(z:ℤ):HP:=⟨0,0,0,0,constant z⟩
private def vH(i:Fin 4):HP:=⟨if i=0 then 1 else 0,if i=1 then 1 else 0,if i=2 then 1 else 0,if i=3 then 1 else 0,variableP ⟨2*i.val+1,by omega⟩⟩
private def pair(i:Fin 4):Poly:=addP (variableP ⟨2*i.val,by omega⟩) (variableP ⟨2*i.val+1,by omega⟩)
private def raiseH(a:HP)(d0 d1 d2 d3:ℕ):Poly:=mulP (mulP (mulP (mulP a.p (powP (pair 0) (d0-a.d0))) (powP (pair 1) (d1-a.d1))) (powP (pair 2) (d2-a.d2))) (powP (pair 3) (d3-a.d3))
private def addH(a b:HP):HP:=
 let d0:=max a.d0 b.d0;let d1:=max a.d1 b.d1;let d2:=max a.d2 b.d2;let d3:=max a.d3 b.d3
 ⟨d0,d1,d2,d3,addP (raiseH a d0 d1 d2 d3) (raiseH b d0 d1 d2 d3)⟩
private def negH(a:HP):HP:={a with p:=negP a.p}
private def subH(a b:HP):HP:=addH a (negH b)
private def mulH(a b:HP):HP:=⟨a.d0+b.d0,a.d1+b.d1,a.d2+b.d2,a.d3+b.d3,mulP a.p b.p⟩
private def powH(a:HP)(n:ℕ):HP:=⟨a.d0*n,a.d1*n,a.d2*n,a.d3*n,powP a.p n⟩
instance(n:ℕ):OfNat HP n:=⟨cH n⟩
instance:Add HP:=⟨addH⟩
instance:Neg HP:=⟨negH⟩
instance:Sub HP:=⟨subH⟩
instance:Mul HP:=⟨mulH⟩
instance:Pow HP ℕ:=⟨powH⟩

private def weights(x y s u:ℚ):Fin 8→ℚ:=fun i=> if i.val=0 then 1-x else if i.val=1 then x else if i.val=2 then 1-y else if i.val=3 then y else if i.val=4 then 1-s else if i.val=5 then s else if i.val=6 then 1-u else u
private def evalH(x y s u:ℚ)(a:HP):ℚ:=ev (weights x y s u) a.p
@[simp] lemma pairVal(x y s u:ℚ)(i:Fin 4):ev (weights x y s u) (pair i)=1:=by fin_cases i <;> norm_num[pair,evAdd,evVar,weights]
lemma raiseVal(x y s u:ℚ)(a:HP)(d0 d1 d2 d3:ℕ):ev (weights x y s u) (raiseH a d0 d1 d2 d3)=evalH x y s u a:=by simp[raiseH,evalH,evMul,evPow]
@[simp] lemma evalConst(x y s u:ℚ)(z:ℤ):evalH x y s u (cH z)=z:=evConst _ _
@[simp] lemma evalVar0(x y s u:ℚ):evalH x y s u (vH 0)=x:=by norm_num[evalH,vH,evVar,weights]
@[simp] lemma evalVar1(x y s u:ℚ):evalH x y s u (vH 1)=y:=by norm_num[evalH,vH,evVar,weights]
@[simp] lemma evalVar2(x y s u:ℚ):evalH x y s u (vH 2)=s:=by norm_num[evalH,vH,evVar,weights]
@[simp] lemma evalVar3(x y s u:ℚ):evalH x y s u (vH 3)=u:=by norm_num[evalH,vH,evVar,weights]
@[simp] lemma evalAdd(x y s u:ℚ)(a b:HP):evalH x y s u (a+b)=evalH x y s u a+evalH x y s u b:=by change ev _ (addH a b).p=_;simp only[addH,evAdd,raiseVal]
@[simp] lemma evalNeg(x y s u:ℚ)(a:HP):evalH x y s u (-a)= -evalH x y s u a:=by change ev _ (negP a.p)=_;exact evNeg _ _
@[simp] lemma evalSub(x y s u:ℚ)(a b:HP):evalH x y s u (a-b)=evalH x y s u a-evalH x y s u b:=by change evalH x y s u (a+(-b))=_;rw[evalAdd,evalNeg,sub_eq_add_neg]
@[simp] lemma evalMul(x y s u:ℚ)(a b:HP):evalH x y s u (a*b)=evalH x y s u a*evalH x y s u b:=by change ev _ (mulP a.p b.p)=_;exact evMul _ _ _
@[simp] lemma evalPow(x y s u:ℚ)(a:HP)(k:ℕ):evalH x y s u (a^k)=evalH x y s u a^k:=by change ev _ (powP a.p k)=_;exact evPow _ _ _
lemma hpNonneg(x y s u:ℚ)(hx:0≤ x∧x≤1)(hy:0≤ y∧y≤1)(hs:0≤ s∧s≤1)(hu:0≤ u∧u≤1)(a:HP)(ok:∀t∈a.p,0≤ t.2):0≤ evalH x y s u a:=by
 apply evNonneg _ _ _ ok
 intro i;fin_cases i <;> simp[weights] <;> linarith [hx.1,hx.2,hy.1,hy.2,hs.1,hs.2,hu.1,hu.2]
end BiregularPoly30
namespace BiregularPackedRaw30
open BiregularPoly30

private def pKey(a:Ex):ℕ:=a.a1+16*a.b1+96*a.c1+576*a.d1
lemma keyPlus(a b:Ex):pKey (plusEx a b)=pKey a+pKey b:=by simp[pKey,plusEx];omega
private structure Deg where
 a : ℕ
 b : ℕ
 c : ℕ
 d : ℕ
 deriving DecidableEq

private def degEx(a:Ex):Deg:=⟨a.a0+a.a1,a.b0+a.b1,a.c0+a.c1,a.d0+a.d1⟩
private def dplus(a b:Deg):Deg:=⟨a.a+b.a,a.b+b.b,a.c+b.c,a.d+b.d⟩
private def dscale(a:Deg)(n:ℕ):Deg:=⟨a.a*n,a.b*n,a.c*n,a.d*n⟩
private def dzero:Deg:=⟨0,0,0,0⟩
lemma exPlus(a b:Ex):degEx (plusEx a b)=dplus (degEx a) (degEx b):=by cases a;cases b;simp[degEx,plusEx,dplus];constructor <;> omega
lemma dscale0(d:Deg):dscale d 0=dzero:=by cases d;simp[dscale,dzero]
lemma dscaleSucc(d:Deg)(n:ℕ):dscale d (n+1)=dplus d (dscale d n):=by cases d;simp[dscale,dplus,Nat.mul_succ,Nat.add_comm]

private def valid(d:Deg)(p:Poly):Prop:=∀t∈p,degEx t.1=d

private def rawMul(p q:Poly):Poly:=p.flatMap (fun a=> q.map (mulT a))
private def rawPow(p:Poly):ℕ→ Poly
 | 0=> constant 1
 | n+1=> rawMul p (rawPow p n)
lemma validConst(z:ℤ):valid dzero (constant z):=by intro t h;simp[constant]at h;rcases h with rfl;rfl
lemma validVar(i:Fin 8):valid (degEx (unitEx i)) (variableP i):=by intro t h;simp[variableP]at h;rcases h with rfl;rfl
lemma validAdd(d:Deg)(p q:Poly)(hp:valid d p)(hq:valid d q):valid d (p++q):=by intro t h;rcases List.mem_append.mp h with h|h;exact hp t h;exact hq t h
lemma validNeg(d:Deg)(p:Poly)(hp:valid d p):valid d (negP p):=by intro t ht;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp ht;exact hp a ha
lemma validMul(d e:Deg)(p q:Poly)(hp:valid d p)(hq:valid e q):valid (dplus d e) (rawMul p q):=by
 intro t ht;obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp ht;obtain ⟨b,hb,rfl⟩:=List.mem_map.mp h
 change degEx (plusEx a.1 b.1)=_;rw[exPlus,hp a ha,hq b hb]
lemma validPow(d:Deg)(p:Poly)(hp:valid d p)(n:ℕ):valid (dscale d n) (rawPow p n):=by
 induction n with
 | zero=> rw[dscale0,rawPow];exact validConst _
 | succ n ih=> rw[dscaleSucc,rawPow];exact validMul _ _ _ _ hp ih
lemma evRawMul(u:Fin 8→ℚ)(p q:Poly):ev u (rawMul p q)=ev u p*ev u q:=by
 induction p with
 | nil=> simp[rawMul,ev]
 | cons a p ih=>
  change ev u (q.map (mulT a)++rawMul p q)=_
  rw[show ev u (q.map (mulT a)++rawMul p q)=ev u (q.map (mulT a))+ev u (rawMul p q) by simp[ev],evMulRow,ih]
  simp only[ev,List.map_cons,List.sum_cons];ring
lemma evRawPow(u:Fin 8→ℚ)(p:Poly)(n:ℕ):ev u (rawPow p n)=ev u p^n:=by
 induction n with
 | zero=> simp[rawPow,evConst]
 | succ n ih=> rw[rawPow,evRawMul,ih,pow_succ];ring

private def pCode(B:ℤ)(p:Poly):ℤ:=(p.map (fun t=> t.2*B^pKey t.1)).sum
private def mass(p:Poly):ℤ:=(p.map (fun t=>|t.2|)).sum
lemma codeAdd(B:ℤ)(p q:Poly):pCode B (p++q)=pCode B p+pCode B q:=by simp[pCode]
lemma codeNeg(B:ℤ)(p:Poly):pCode B (negP p)= -pCode B p:=by
 induction p with
 | nil=> rfl
 | cons a p ih=> simp only[negP,List.map_cons,pCode,List.sum_cons]at ih ⊢;rw[ih];ring
lemma codeTerm(B:ℤ)(a b:Term):(mulT a b).2*B^pKey (mulT a b).1=(a.2*B^pKey a.1)*(b.2*B^pKey b.1):=by simp only[mulT,keyPlus,pow_add];ring
lemma codeRow(B:ℤ)(a:Term)(q:Poly):pCode B (q.map (mulT a))=(a.2*B^pKey a.1)*pCode B q:=by
 induction q with
 | nil=> simp[pCode]
 | cons b q ih=> simp only[List.map_cons,pCode,List.sum_cons]at ih ⊢;rw[codeTerm,ih];ring
lemma codeMul(B:ℤ)(p q:Poly):pCode B (rawMul p q)=pCode B p*pCode B q:=by
 induction p with
 | nil=> simp[rawMul,pCode]
 | cons a p ih=> change pCode B (q.map (mulT a)++rawMul p q)=_;rw[codeAdd,codeRow,ih];simp only[pCode,List.map_cons,List.sum_cons];ring
lemma codePow(B:ℤ)(p:Poly)(n:ℕ):pCode B (rawPow p n)=pCode B p^n:=by
 induction n with
 | zero=> simp[rawPow,constant,zeroEx,pKey,pCode]
 | succ n ih=> rw[rawPow,codeMul,ih,pow_succ];ring
lemma massAdd(p q:Poly):mass (p++q)=mass p+mass q:=by simp[mass]
lemma massNeg(p:Poly):mass (negP p)=mass p:=by
 induction p with
 | nil=> rfl
 | cons a p ih=> simp only[negP,List.map_cons,mass,List.sum_cons,abs_neg]at ih ⊢;rw[ih]
lemma massRow(a:Term)(q:Poly):mass (q.map (mulT a))=|a.2| * mass q:=by
 induction q with
 | nil=> simp[mass]
 | cons b q ih=> simp only[List.map_cons,mass,List.sum_cons,mulT,abs_mul]at ih ⊢;rw[ih];ring
lemma massMul(p q:Poly):mass (rawMul p q)=mass p*mass q:=by
 induction p with
 | nil=> simp[rawMul,mass]
 | cons a p ih=> change mass (q.map (mulT a)++rawMul p q)=_;rw[massAdd,massRow,ih];simp only[mass,List.map_cons,List.sum_cons];ring
lemma massPow(p:Poly)(n:ℕ):mass (rawPow p n)=mass p^n:=by
 induction n with
 | zero=> simp[rawPow,constant,mass]
 | succ n ih=> rw[rawPow,massMul,ih,pow_succ];ring
lemma massNonneg(p:Poly):0≤ mass p:=by induction p with | nil=> simp[mass] | cons a p ih=> simp only[mass,List.map_cons,List.sum_cons]at ih ⊢;exact add_nonneg (abs_nonneg _) ih

private inductive Expr where
 | lit (z:ℤ)
 | var (i:Fin 8)
 | add (p q:Expr)
 | sub (p q:Expr)
 | mul (p q:Expr)
 | pow (p:Expr) (n:ℕ)

private def degree:Expr→ Deg
 | .lit _=> dzero
 | .var i=> degEx (unitEx i)
 | .add p _|.sub p _=> degree p
 | .mul p q=> dplus (degree p) (degree q)
 | .pow p n=> dscale (degree p) n

private def typed:Expr→ Bool
 | .lit _|.var _=> true
 | .add p q|.sub p q=> typed p && typed q && decide (degree p=degree q)
 | .mul p q=> typed p && typed q
 | .pow p _=> typed p

private def raw:Expr→ Poly
 | .lit z=> constant z
 | .var i=> variableP i
 | .add p q=> raw p++raw q
 | .sub p q=> raw p++negP (raw q)
 | .mul p q=> rawMul (raw p) (raw q)
 | .pow p n=> rawPow (raw p) n

private def value(u:Fin 8→ℚ):Expr→ℚ
 | .lit z=> z
 | .var i=> u i
 | .add p q=> value u p+value u q
 | .sub p q=> value u p-value u q
 | .mul p q=> value u p*value u q
 | .pow p n=> value u p^n

private def packed(B:ℤ):Expr→ℤ
 | .lit z=> z
 | .var i=> B^pKey (unitEx i)
 | .add p q=> packed B p+packed B q
 | .sub p q=> packed B p-packed B q
 | .mul p q=> packed B p*packed B q
 | .pow p n=> packed B p^n

private def bound:Expr→ℤ
 | .lit z=>|z|
 | .var _=>1
 | .add p q|.sub p q=> bound p+bound q
 | .mul p q=> bound p*bound q
 | .pow p n=> bound p^n

theorem rawValid(e:Expr)(h:typed e=true):valid (degree e) (raw e):=by
 induction e with
 | lit z=> exact validConst z
 | var i=> exact validVar i
 | add p q ip iq=>
  simp only[typed,Bool.and_eq_true,decide_eq_true_eq]at h
  exact validAdd _ _ _ (ip h.1.1) (h.2.symm ▸ iq h.1.2)
 | sub p q ip iq=>
  simp only[typed,Bool.and_eq_true,decide_eq_true_eq]at h
  apply validAdd _ _ _ (ip h.1.1)
  exact validNeg _ _ (h.2.symm ▸ iq h.1.2)
 | mul p q ip iq=>
  simp only[typed,Bool.and_eq_true]at h
  exact validMul _ _ _ _ (ip h.1) (iq h.2)
 | pow p n ip=> exact validPow _ _ (ip h) n

theorem evalRaw(u:Fin 8→ℚ)(e:Expr):ev u (raw e)=value u e:=by
 induction e with
 | lit z=> exact evConst _ _
 | var i=> exact evVar _ _
 | add p q ip iq=> simp only[raw,value];rw[show ev u (raw p++raw q)=ev u (raw p)+ev u (raw q) by simp[ev],ip,iq]
 | sub p q ip iq=> simp only[raw,value];rw[show ev u (raw p++negP (raw q))=ev u (raw p)+ev u (negP (raw q)) by simp[ev],evNeg,ip,iq,sub_eq_add_neg]
 | mul p q ip iq=> simp only[raw,value,evRawMul,ip,iq]
 | pow p n ip=> simp only[raw,value,evRawPow,ip]

theorem packRaw(B:ℤ)(e:Expr):pCode B (raw e)=packed B e:=by
 induction e with
 | lit z=> simp[raw,packed,pCode,constant,zeroEx,pKey]
 | var i=> simp[raw,packed,pCode,variableP]
 | add p q ip iq=> simp only[raw,packed,codeAdd,ip,iq]
 | sub p q ip iq=> simp only[raw,packed,codeAdd,codeNeg,ip,iq,sub_eq_add_neg]
 | mul p q ip iq=> simp only[raw,packed,codeMul,ip,iq]
 | pow p n ip=> simp only[raw,packed,codePow,ip]

theorem boundRaw(e:Expr):mass (raw e)=bound e:=by
 induction e with
 | lit z=> simp[raw,bound,mass,constant]
 | var i=> simp[raw,bound,mass,variableP]
 | add p q ip iq=> simp only[raw,bound,massAdd,ip,iq]
 | sub p q ip iq=> simp only[raw,bound,massAdd,massNeg,ip,iq]
 | mul p q ip iq=> simp only[raw,bound,massMul,ip,iq]
 | pow p n ip=> simp only[raw,bound,massPow,ip]
end BiregularPackedRaw30
namespace BiregularPackedSound30
open Finset BiregularPoly30 BiregularPackedRaw30
private abbrev N:ℕ:=3456

private def box(d:Deg):Prop:=d.a≤15∧d.b≤5∧d.c≤5∧d.d≤5
instance(d:Deg):Decidable (box d):=by unfold box;infer_instance
lemma fits(a:Ex)(d:Deg)(eq:degEx a=d)(size:box d):pKey a< N:=by
 have ha: a.a0+a.a1=d.a:=congrArg Deg.a eq
 have hb: a.b0+a.b1=d.b:=congrArg Deg.b eq
 have hc: a.c0+a.c1=d.c:=congrArg Deg.c eq
 have hd: a.d0+a.d1=d.d:=congrArg Deg.d eq
 obtain ⟨i,j,k,l⟩:=size
 unfold pKey N;omega

private def reconstruct(d:Deg)(n:ℕ):Ex:=⟨d.a-n%16,n%16,d.b-n/16%6,n/16%6,d.c-n/96%6,n/96%6,d.d-n/576,n/576⟩
lemma reconstructEq(a:Ex)(d:Deg)(eq:degEx a=d)(size:box d):reconstruct d (pKey a)=a:=by
 cases a with
 | mk a0 a1 b0 b1 c0 c1 d0 d1=>
  cases d with
  | mk A B C D=>
   simp only[degEx,Deg.mk.injEq]at eq
   obtain ⟨ha,hb,hc,hd⟩:=eq
   simp only[box]at size
   obtain ⟨h0,h1,h2,h3⟩:=size
   simp only[reconstruct,pKey,Ex.mk.injEq]
   omega

private def coeff(p:Poly)(i:Fin N):ℤ:=(p.map fun t=> if pKey t.1=i.val then t.2 else 0).sum
lemma coeffBound(p:Poly)(i:Fin N):|coeff p i|≤ mass p:=by
 induction p with
 | nil=> simp[coeff,mass]
 | cons a p ih=>
  change |(if pKey a.1=i.val then a.2 else 0)+coeff p i|≤|a.2|+mass p
  have h:|(if pKey a.1=i.val then a.2 else 0)|≤|a.2|:=by split_ifs;exact le_rfl;exact abs_nonneg _
  exact (abs_add_le _ _).trans (add_le_add h ih)

private def enc(B:ℤ)(f:Fin N→ℤ):ℤ:=∑i,f i*B^i.val
lemma encAdd(B:ℤ)(f g:Fin N→ℤ):enc B (fun i=> f i+g i)=enc B f+enc B g:=by simp[enc,add_mul,sum_add_distrib]
lemma encCoeff(B:ℤ)(p:Poly)(d:Deg)(v:valid d p)(size:box d):enc B (coeff p)=pCode B p:=by
 induction p with
 | nil=> simp[enc,coeff,pCode]
 | cons a p ih=>
  have dv:valid d p:=fun t ht=> v t (by simp[ht]);have da:degEx a.1=d:=v a (by simp)
  let k:Fin N:=⟨pKey a.1,fits a.1 d da size⟩
  have e:coeff (a::p)=(fun i=>(if i=k then a.2 else 0)+coeff p i):=by
   funext i;have h:(pKey a.1=i.val)↔i=k:=by rw[Fin.ext_iff];simp[k,eq_comm]
   simp only[coeff,List.map_cons,List.sum_cons,h]
  rw[e,encAdd,ih dv]
  have e0:enc B (fun i=> if i=k then a.2 else 0)=a.2*B^pKey a.1:=by
   unfold enc
   have q(i:Fin N):(if i=k then a.2 else 0)*B^i.val=if i=k then a.2*B^k.val else 0:=by
    split_ifs with h
    · rw[h]
    · simp
   simp_rw[q];rw[sum_ite_eq'];simp[k]
  rw[e0];rfl

lemma semCoeff(u:Fin 8→ℚ)(p:Poly)(d:Deg)(v:valid d p)(size:box d):
 (∑i:Fin N,(coeff p i:ℚ)*mon u (reconstruct d i.val))=ev u p:=by
 induction p with
 | nil=> simp[coeff,ev]
 | cons a p ih=>
  have dv:valid d p:=fun t ht=> v t (by simp[ht]);have da:degEx a.1=d:=v a (by simp)
  let k:Fin N:=⟨pKey a.1,fits a.1 d da size⟩
  have e:coeff (a::p)=(fun i=>(if i=k then a.2 else 0)+coeff p i):=by
   funext i;have h:(pKey a.1=i.val)↔i=k:=by rw[Fin.ext_iff];simp[k,eq_comm]
   simp only[coeff,List.map_cons,List.sum_cons,h]
  rw[e];simp only[Int.cast_add,add_mul,sum_add_distrib,ih dv]
  have e0:(∑i:Fin N,((if i=k then a.2 else 0:ℤ):ℚ)*mon u (reconstruct d i.val))=termVal u a:=by
   have q(i:Fin N):((if i=k then a.2 else 0:ℤ):ℚ)*mon u (reconstruct d i.val)=if i=k then (a.2:ℚ)*mon u (reconstruct d k.val) else 0:=by split_ifs with h;rw[h];simp
   simp_rw[q];rw[sum_ite_eq'];simp only[mem_univ,if_true];unfold termVal;change _*mon u (reconstruct d (pKey a.1))=_;rw[reconstructEq a.1 d da size]
  rw[e0];rfl

-- A general signed-radix digit checker, proved independently of all scalar data.
private def digits:(n:ℕ)→ℤ→(ℤ→ Bool)→ℤ→ Bool
 | 0,_,_,_=> true
 | n+1,B,P,z=> P (z%B)&&digits n B P (z/B)
private def encN {n:ℕ}(B:ℤ)(f:Fin n→ℤ):ℤ:=∑i,f i*B^i.val
lemma encSucc {n:ℕ}(B:ℤ)(f:Fin (n+1)→ℤ):encN B f=f 0+encN B (fun i:Fin n=> f i.succ)*B:=by
 unfold encN;rw[Fin.sum_univ_succ,sum_mul];simp only[Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
 congr 1;apply sum_congr rfl;intro i _;ring
lemma digitSound {n:ℕ}(B:ℤ)(bp:0< B)(P:ℤ→ Bool)(f:Fin n→ℤ)(valid:∀i,0≤ f i∧f i< B)(ok:digits n B P (encN B f)=true):∀i,P (f i)=true:=by
 induction n with
 | zero=> exact fun i=> Fin.elim0 i
 | succ n ih=>
  rw[encSucc]at ok;have h:=valid 0
  simp only[digits,Bool.and_eq_true,Int.add_mul_emod_self_right,Int.emod_eq_of_lt h.1 h.2,Int.add_mul_ediv_right _ _ bp.ne',Int.ediv_eq_zero_of_lt h.1 h.2,zero_add]at ok
  intro i;exact Fin.cases ok.1 (fun j=> ih (fun k:Fin n=> f k.succ) (fun k=> valid k.succ) ok.2 j) i

private def rep(B:ℤ)(n:ℕ):ℤ:=(B^n-1)/(B-1)
lemma repEq(B:ℤ)(bp:1< B)(n:ℕ):encN B (fun _:Fin n=> (1:ℤ))=rep B n:=by
 unfold rep
 have e:encN B (fun _:Fin n=>(1:ℤ))*(B-1)=B^n-1:=by
  induction n with
  | zero=> simp[encN]
  | succ n ih=> rw[encSucc,pow_succ];linear_combination B*ih
 exact Int.eq_ediv_of_mul_eq_left (by omega) e

lemma shiftEq(B k:ℤ)(bp:1< B)(f:Fin N→ℤ):enc B (fun i=> f i+k)=enc B f+k*rep B N:=by
 rw[encAdd]
 have h:enc B (fun _:Fin N=> k)=k*encN B (fun _:Fin N=>(1:ℤ)):=by simp[enc,encN,Finset.mul_sum]
 rw[h,repEq B bp N]

set_option maxHeartbeats 3000000 in
theorem packedSound(e:Expr)(ht:typed e=true)(sz:box (degree e))(B pad:ℤ)(bp:1< B)(bd:bound e≤ pad)(p0:2*pad< B)
 (ok:digits N B (fun k=> decide (pad≤ k)) (packed B e+pad*rep B N)=true)(u:Fin 8→ℚ)(un:∀i,0≤ u i):0≤ value u e:=by
 have vv:=rawValid e ht
 have cb(i:Fin N):|coeff (raw e) i|≤ pad:=by rw[←boundRaw e]at bd;exact (coeffBound _ _).trans bd
 have enc0:=encCoeff B (raw e) (degree e) vv sz
 rw[packRaw]at enc0
 have h:digits N B (fun k=> decide (pad≤ k)) (encN B (fun i=> coeff (raw e) i+pad))=true:=by
  change digits N B (fun k=> decide (pad≤ k)) (enc B (fun i=> coeff (raw e) i+pad))=true
  rw[shiftEq B pad bp,enc0];exact ok
 have v(i:Fin N):0≤ coeff (raw e) i+pad ∧ coeff (raw e) i+pad< B:=by
  have b:=abs_le.mp (cb i);constructor <;> omega
 have non(i:Fin N):0≤ coeff (raw e) i:=by
  have k:=of_decide_eq_true (digitSound B (by omega) (fun k=> decide (pad≤ k)) _ v h i);omega
 rw[←evalRaw u e,←semCoeff u (raw e) (degree e) vv sz]
 exact sum_nonneg (fun i _=> mul_nonneg (by exact_mod_cast non i) (monNonneg u un _))
end BiregularPackedSound30
namespace BiregularPackedData30
open BiregularPoly30 BiregularPackedRaw30 BiregularPackedSound30

private def pairE(i:Fin 4):Expr:=.add (.var ⟨2*i.val,by omega⟩) (.var ⟨2*i.val+1,by omega⟩)
@[simp] lemma pairValue(x y s u:ℚ)(i:Fin 4):value (weights x y s u) (pairE i)=1:=by fin_cases i <;> norm_num[pairE,value,weights]
lemma weightsNonneg(x y s u:ℚ)(hx:0≤ x∧x≤1)(hy:0≤ y∧y≤1)(hs:0≤ s∧s≤1)(hu:0≤ u∧u≤1):∀i,0≤ weights x y s u i:=by intro i;fin_cases i <;> simp[weights] <;> linarith [hx.1,hx.2,hy.1,hy.2,hs.1,hs.2,hu.1,hu.2]
private def ex0:Expr:=.mul (.lit (406)) (.var 1)
private def r0(x _y _s _u:ℚ):ℚ:=(406:ℚ)*x
theorem es0(x y s u:ℚ):value (weights x y s u) ex0=r0 x y s u:=by
 norm_num[ex0,value,pairValue,r0,weights]
private def ex1:Expr:=.add (.mul (.lit (2000)) (.pow (pairE 0) 1)) ex0
private def r1(x y s u:ℚ):ℚ:=(2000:ℚ)+(r0 x y s u)
theorem es1(x y s u:ℚ):value (weights x y s u) ex1=r1 x y s u:=by
 norm_num[ex1,value,pairValue,r1,weights,es0]
private def ex2:Expr:=.mul (.lit (203)) (.var 1)
private def r2(x _y _s _u:ℚ):ℚ:=(203:ℚ)*x
theorem es2(x y s u:ℚ):value (weights x y s u) ex2=r2 x y s u:=by
 norm_num[ex2,value,pairValue,r2,weights]
private def ex3:Expr:=.sub (.mul (.lit (2000)) (.pow (pairE 0) 1)) ex2
private def r3(x y s u:ℚ):ℚ:=(2000:ℚ)-(r2 x y s u)
theorem es3(x y s u:ℚ):value (weights x y s u) ex3=r3 x y s u:=by
 norm_num[ex3,value,pairValue,r3,weights,es2]
private def ex4:Expr:=.mul (.lit (609)) (.var 1)
private def r4(x _y _s _u:ℚ):ℚ:=(609:ℚ)*x
theorem es4(x y s u:ℚ):value (weights x y s u) ex4=r4 x y s u:=by
 norm_num[ex4,value,pairValue,r4,weights]
private def ex5:Expr:=.mul ex4 (.var 3)
private def r5(x y s u:ℚ):ℚ:=(r4 x y s u)*y
theorem es5(x y s u:ℚ):value (weights x y s u) ex5=r5 x y s u:=by
 norm_num[ex5,value,pairValue,r5,weights,es4]
private def ex6:Expr:=.add (.mul ex3 (.pow (pairE 1) 1)) ex5
private def r6(x y s u:ℚ):ℚ:=(r3 x y s u)+(r5 x y s u)
theorem es6(x y s u:ℚ):value (weights x y s u) ex6=r6 x y s u:=by
 norm_num[ex6,value,pairValue,r6,weights,es3,es5]
private def ex7:Expr:=.sub (.mul (.lit (6000)) (.pow (pairE 0) 1)) ex1
private def r7(x y s u:ℚ):ℚ:=(6000:ℚ)-(r1 x y s u)
theorem es7(x y s u:ℚ):value (weights x y s u) ex7=r7 x y s u:=by
 norm_num[ex7,value,pairValue,r7,weights,es1]
private def ex8:Expr:=.sub (.mul ex7 (.pow (pairE 1) 1)) ex6
private def r8(x y s u:ℚ):ℚ:=(r7 x y s u)-(r6 x y s u)
theorem es8(x y s u:ℚ):value (weights x y s u) ex8=r8 x y s u:=by
 norm_num[ex8,value,pairValue,r8,weights,es7,es6]
private def ex9:Expr:=.mul (.lit (2)) ex1
private def r9(x y s u:ℚ):ℚ:=(2:ℚ)*(r1 x y s u)
theorem es9(x y s u:ℚ):value (weights x y s u) ex9=r9 x y s u:=by
 norm_num[ex9,value,pairValue,r9,weights,es1]
private def ex10:Expr:=.sub (.mul (.lit (6000)) (.pow (pairE 0) 1)) ex9
private def r10(x y s u:ℚ):ℚ:=(6000:ℚ)-(r9 x y s u)
theorem es10(x y s u:ℚ):value (weights x y s u) ex10=r10 x y s u:=by
 norm_num[ex10,value,pairValue,r10,weights,es9]
private def ex11:Expr:=.mul ex1 ex10
private def r11(x y s u:ℚ):ℚ:=(r1 x y s u)*(r10 x y s u)
theorem es11(x y s u:ℚ):value (weights x y s u) ex11=r11 x y s u:=by
 norm_num[ex11,value,pairValue,r11,weights,es1,es10]
private def ex12:Expr:=.mul (.lit (2)) ex6
private def r12(x y s u:ℚ):ℚ:=(2:ℚ)*(r6 x y s u)
theorem es12(x y s u:ℚ):value (weights x y s u) ex12=r12 x y s u:=by
 norm_num[ex12,value,pairValue,r12,weights,es6]
private def ex13:Expr:=.sub (.mul (.mul (.lit (6000)) (.pow (pairE 0) 1)) (.pow (pairE 1) 1)) ex12
private def r13(x y s u:ℚ):ℚ:=(6000:ℚ)-(r12 x y s u)
theorem es13(x y s u:ℚ):value (weights x y s u) ex13=r13 x y s u:=by
 norm_num[ex13,value,pairValue,r13,weights,es12]
private def ex14:Expr:=.mul ex6 ex13
private def r14(x y s u:ℚ):ℚ:=(r6 x y s u)*(r13 x y s u)
theorem es14(x y s u:ℚ):value (weights x y s u) ex14=r14 x y s u:=by
 norm_num[ex14,value,pairValue,r14,weights,es6,es13]
private def ex15:Expr:=.sub ex11 (.mul (.lit (2865600)) (.pow (pairE 0) 2))
private def r15(x y s u:ℚ):ℚ:=(r11 x y s u)-(2865600:ℚ)
theorem es15(x y s u:ℚ):value (weights x y s u) ex15=r15 x y s u:=by
 norm_num[ex15,value,pairValue,r15,weights,es11]
private def ex16:Expr:=.mul (.var 5) ex15
private def r16(x y s u:ℚ):ℚ:=s*(r15 x y s u)
theorem es16(x y s u:ℚ):value (weights x y s u) ex16=r16 x y s u:=by
 norm_num[ex16,value,pairValue,r16,weights,es15]
private def ex17:Expr:=.add (.mul (.mul (.lit (1432800)) (.pow (pairE 0) 2)) (.pow (pairE 2) 1)) ex16
private def r17(x y s u:ℚ):ℚ:=(1432800:ℚ)+(r16 x y s u)
theorem es17(x y s u:ℚ):value (weights x y s u) ex17=r17 x y s u:=by
 norm_num[ex17,value,pairValue,r17,weights,es16]
private def ex18:Expr:=.sub (.mul (.lit (1)) (.pow (pairE 2) 1)) (.var 5)
private def r18(_x _y s _u:ℚ):ℚ:=(1:ℚ)-s
theorem es18(x y s u:ℚ):value (weights x y s u) ex18=r18 x y s u:=by
 norm_num[ex18,value,pairValue,r18,weights]
private def ex19:Expr:=.mul ex18 (.var 7)
private def r19(x y s u:ℚ):ℚ:=(r18 x y s u)*u
theorem es19(x y s u:ℚ):value (weights x y s u) ex19=r19 x y s u:=by
 norm_num[ex19,value,pairValue,r19,weights,es18]
private def ex20:Expr:=.mul ex19 ex15
private def r20(x y s u:ℚ):ℚ:=(r19 x y s u)*(r15 x y s u)
theorem es20(x y s u:ℚ):value (weights x y s u) ex20=r20 x y s u:=by
 norm_num[ex20,value,pairValue,r20,weights,es19,es15]
private def ex21:Expr:=.add (.mul (.mul (.mul (.lit (1432800)) (.pow (pairE 0) 2)) (.pow (pairE 2) 1)) (.pow (pairE 3) 1)) ex20
private def r21(x y s u:ℚ):ℚ:=(1432800:ℚ)+(r20 x y s u)
theorem es21(x y s u:ℚ):value (weights x y s u) ex21=r21 x y s u:=by
 norm_num[ex21,value,pairValue,r21,weights,es20]
private def ex22:Expr:=.mul ex6 ex17
private def r22(x y s u:ℚ):ℚ:=(r6 x y s u)*(r17 x y s u)
theorem es22(x y s u:ℚ):value (weights x y s u) ex22=r22 x y s u:=by
 norm_num[ex22,value,pairValue,r22,weights,es6,es17]
private def ex23:Expr:=.mul ex8 ex21
private def r23(x y s u:ℚ):ℚ:=(r8 x y s u)*(r21 x y s u)
theorem es23(x y s u:ℚ):value (weights x y s u) ex23=r23 x y s u:=by
 norm_num[ex23,value,pairValue,r23,weights,es8,es21]
private def ex24:Expr:=.add (.mul ex22 (.pow (pairE 3) 1)) ex23
private def r24(x y s u:ℚ):ℚ:=(r22 x y s u)+(r23 x y s u)
theorem es24(x y s u:ℚ):value (weights x y s u) ex24=r24 x y s u:=by
 norm_num[ex24,value,pairValue,r24,weights,es22,es23]
private def ex25:Expr:=.pow ex17 2
private def r25(x y s u:ℚ):ℚ:=(r17 x y s u)^2
theorem es25(x y s u:ℚ):value (weights x y s u) ex25=r25 x y s u:=by
 norm_num[ex25,value,pairValue,r25,weights,es17]
private def ex26:Expr:=.mul ex6 ex25
private def r26(x y s u:ℚ):ℚ:=(r6 x y s u)*(r25 x y s u)
theorem es26(x y s u:ℚ):value (weights x y s u) ex26=r26 x y s u:=by
 norm_num[ex26,value,pairValue,r26,weights,es6,es25]
private def ex27:Expr:=.pow ex21 2
private def r27(x y s u:ℚ):ℚ:=(r21 x y s u)^2
theorem es27(x y s u:ℚ):value (weights x y s u) ex27=r27 x y s u:=by
 norm_num[ex27,value,pairValue,r27,weights,es21]
private def ex28:Expr:=.mul ex8 ex27
private def r28(x y s u:ℚ):ℚ:=(r8 x y s u)*(r27 x y s u)
theorem es28(x y s u:ℚ):value (weights x y s u) ex28=r28 x y s u:=by
 norm_num[ex28,value,pairValue,r28,weights,es8,es27]
private def ex29:Expr:=.add (.mul ex26 (.pow (pairE 3) 2)) ex28
private def r29(x y s u:ℚ):ℚ:=(r26 x y s u)+(r28 x y s u)
theorem es29(x y s u:ℚ):value (weights x y s u) ex29=r29 x y s u:=by
 norm_num[ex29,value,pairValue,r29,weights,es26,es28]
private def ex30:Expr:=.pow ex11 3
private def r30(x y s u:ℚ):ℚ:=(r11 x y s u)^3
theorem es30(x y s u:ℚ):value (weights x y s u) ex30=r30 x y s u:=by
 norm_num[ex30,value,pairValue,r30,weights,es11]
private def ex31:Expr:=.mul (.lit (1432800)) ex30
private def r31(x y s u:ℚ):ℚ:=(1432800:ℚ)*(r30 x y s u)
theorem es31(x y s u:ℚ):value (weights x y s u) ex31=r31 x y s u:=by
 norm_num[ex31,value,pairValue,r31,weights,es30]
private def ex32:Expr:=.sub ex14 (.mul (.mul (.lit (1432800)) (.pow (pairE 0) 2)) (.pow (pairE 1) 2))
private def r32(x y s u:ℚ):ℚ:=(r14 x y s u)-(1432800:ℚ)
theorem es32(x y s u:ℚ):value (weights x y s u) ex32=r32 x y s u:=by
 norm_num[ex32,value,pairValue,r32,weights,es14]
private def ex33:Expr:=.mul ex31 ex32
private def r33(x y s u:ℚ):ℚ:=(r31 x y s u)*(r32 x y s u)
theorem es33(x y s u:ℚ):value (weights x y s u) ex33=r33 x y s u:=by
 norm_num[ex33,value,pairValue,r33,weights,es31,es32]
private def ex34:Expr:=.mul ex33 ex29
private def r34(x y s u:ℚ):ℚ:=(r33 x y s u)*(r29 x y s u)
theorem es34(x y s u:ℚ):value (weights x y s u) ex34=r34 x y s u:=by
 norm_num[ex34,value,pairValue,r34,weights,es33,es29]
private def ex35:Expr:=.pow ex29 2
private def r35(x y s u:ℚ):ℚ:=(r29 x y s u)^2
theorem es35(x y s u:ℚ):value (weights x y s u) ex35=r35 x y s u:=by
 norm_num[ex35,value,pairValue,r35,weights,es29]
private def ex36:Expr:=.mul (.lit (6000)) ex11
private def r36(x y s u:ℚ):ℚ:=(6000:ℚ)*(r11 x y s u)
theorem es36(x y s u:ℚ):value (weights x y s u) ex36=r36 x y s u:=by
 norm_num[ex36,value,pairValue,r36,weights,es11]
private def ex37:Expr:=.mul (.lit (2)) ex24
private def r37(x y s u:ℚ):ℚ:=(2:ℚ)*(r24 x y s u)
theorem es37(x y s u:ℚ):value (weights x y s u) ex37=r37 x y s u:=by
 norm_num[ex37,value,pairValue,r37,weights,es24]
private def ex38:Expr:=.sub (.mul (.mul (.mul (.mul ex36 (.pow (pairE 0) 1)) (.pow (pairE 1) 1)) (.pow (pairE 2) 1)) (.pow (pairE 3) 1)) ex37
private def r38(x y s u:ℚ):ℚ:=(r36 x y s u)-(r37 x y s u)
theorem es38(x y s u:ℚ):value (weights x y s u) ex38=r38 x y s u:=by
 norm_num[ex38,value,pairValue,r38,weights,es36,es37]
private def ex39:Expr:=.mul ex35 ex38
private def r39(x y s u:ℚ):ℚ:=(r35 x y s u)*(r38 x y s u)
theorem es39(x y s u:ℚ):value (weights x y s u) ex39=r39 x y s u:=by
 norm_num[ex39,value,pairValue,r39,weights,es35,es38]
private def ex40:Expr:=.mul ex39 ex32
private def r40(x y s u:ℚ):ℚ:=(r39 x y s u)*(r32 x y s u)
theorem es40(x y s u:ℚ):value (weights x y s u) ex40=r40 x y s u:=by
 norm_num[ex40,value,pairValue,r40,weights,es39,es32]
private def ex41:Expr:=.sub (.mul (.mul (.mul (.mul ex34 (.pow (pairE 0) 2)) (.pow (pairE 1) 2)) (.pow (pairE 2) 3)) (.pow (pairE 3) 3)) ex40
private def r41(x y s u:ℚ):ℚ:=(r34 x y s u)-(r40 x y s u)
theorem es41(x y s u:ℚ):value (weights x y s u) ex41=r41 x y s u:=by
 norm_num[ex41,value,pairValue,r41,weights,es34,es40]
private def ex42:Expr:=.mul ex9 ex11
private def r42(x y s u:ℚ):ℚ:=(r9 x y s u)*(r11 x y s u)
theorem es42(x y s u:ℚ):value (weights x y s u) ex42=r42 x y s u:=by
 norm_num[ex42,value,pairValue,r42,weights,es9,es11]
private def ex43:Expr:=.add (.mul (.mul (.mul ex42 (.pow (pairE 1) 1)) (.pow (pairE 2) 1)) (.pow (pairE 3) 1)) ex37
private def r43(x y s u:ℚ):ℚ:=(r42 x y s u)+(r37 x y s u)
theorem es43(x y s u:ℚ):value (weights x y s u) ex43=r43 x y s u:=by
 norm_num[ex43,value,pairValue,r43,weights,es42,es37]
private def ex44:Expr:=.sub ex43 (.mul (.mul (.mul (.mul ex36 (.pow (pairE 0) 1)) (.pow (pairE 1) 1)) (.pow (pairE 2) 1)) (.pow (pairE 3) 1))
private def r44(x y s u:ℚ):ℚ:=(r43 x y s u)-(r36 x y s u)
theorem es44(x y s u:ℚ):value (weights x y s u) ex44=r44 x y s u:=by
 norm_num[ex44,value,pairValue,r44,weights,es43,es36]
private def ex45:Expr:=.mul (.lit (4)) ex44
private def r45(x y s u:ℚ):ℚ:=(4:ℚ)*(r44 x y s u)
theorem es45(x y s u:ℚ):value (weights x y s u) ex45=r45 x y s u:=by
 norm_num[ex45,value,pairValue,r45,weights,es44]
private def ex46:Expr:=.mul ex45 ex6
private def r46(x y s u:ℚ):ℚ:=(r45 x y s u)*(r6 x y s u)
theorem es46(x y s u:ℚ):value (weights x y s u) ex46=r46 x y s u:=by
 norm_num[ex46,value,pairValue,r46,weights,es45,es6]
private def ex47:Expr:=.mul ex46 ex8
private def r47(x y s u:ℚ):ℚ:=(r46 x y s u)*(r8 x y s u)
theorem es47(x y s u:ℚ):value (weights x y s u) ex47=r47 x y s u:=by
 norm_num[ex47,value,pairValue,r47,weights,es46,es8]
private def ex48:Expr:=.mul ex47 ex25
private def r48(x y s u:ℚ):ℚ:=(r47 x y s u)*(r25 x y s u)
theorem es48(x y s u:ℚ):value (weights x y s u) ex48=r48 x y s u:=by
 norm_num[ex48,value,pairValue,r48,weights,es47,es25]
private def ex49:Expr:=.mul ex48 ex27
private def r49(x y s u:ℚ):ℚ:=(r48 x y s u)*(r27 x y s u)
theorem es49(x y s u:ℚ):value (weights x y s u) ex49=r49 x y s u:=by
 norm_num[ex49,value,pairValue,r49,weights,es48,es27]
private def ex50:Expr:=.mul ex49 (.lit (1432800))
private def r50(x y s u:ℚ):ℚ:=(r49 x y s u)*(1432800:ℚ)
theorem es50(x y s u:ℚ):value (weights x y s u) ex50=r50 x y s u:=by
 norm_num[ex50,value,pairValue,r50,weights,es49]
private def ex51:Expr:=.add ex41 (.mul (.mul (.mul ex50 (.pow (pairE 0) 2)) (.pow (pairE 1) 2)) (.pow (pairE 3) 2))
private def r51(x y s u:ℚ):ℚ:=(r41 x y s u)+(r50 x y s u)
theorem es51(x y s u:ℚ):value (weights x y s u) ex51=r51 x y s u:=by
 norm_num[ex51,value,pairValue,r51,weights,es41,es50]
private def ex52:Expr:=.mul ex31 ex24
private def r52(x y s u:ℚ):ℚ:=(r31 x y s u)*(r24 x y s u)
theorem es52(x y s u:ℚ):value (weights x y s u) ex52=r52 x y s u:=by
 norm_num[ex52,value,pairValue,r52,weights,es31,es24]
private def ex53:Expr:=.mul ex52 ex32
private def r53(x y s u:ℚ):ℚ:=(r52 x y s u)*(r32 x y s u)
theorem es53(x y s u:ℚ):value (weights x y s u) ex53=r53 x y s u:=by
 norm_num[ex53,value,pairValue,r53,weights,es52,es32]
private def ex54:Expr:=.mul ex9 ex29
private def r54(x y s u:ℚ):ℚ:=(r9 x y s u)*(r29 x y s u)
theorem es54(x y s u:ℚ):value (weights x y s u) ex54=r54 x y s u:=by
 norm_num[ex54,value,pairValue,r54,weights,es9,es29]
private def ex55:Expr:=.mul ex54 ex11
private def r55(x y s u:ℚ):ℚ:=(r54 x y s u)*(r11 x y s u)
theorem es55(x y s u:ℚ):value (weights x y s u) ex55=r55 x y s u:=by
 norm_num[ex55,value,pairValue,r55,weights,es54,es11]
private def ex56:Expr:=.mul ex55 ex24
private def r56(x y s u:ℚ):ℚ:=(r55 x y s u)*(r24 x y s u)
theorem es56(x y s u:ℚ):value (weights x y s u) ex56=r56 x y s u:=by
 norm_num[ex56,value,pairValue,r56,weights,es55,es24]
private def ex57:Expr:=.mul ex56 ex32
private def r57(x y s u:ℚ):ℚ:=(r56 x y s u)*(r32 x y s u)
theorem es57(x y s u:ℚ):value (weights x y s u) ex57=r57 x y s u:=by
 norm_num[ex57,value,pairValue,r57,weights,es56,es32]
private def ex58:Expr:=.sub (.mul (.mul (.mul (.mul ex53 (.pow (pairE 0) 2)) (.pow (pairE 1) 1)) (.pow (pairE 2) 2)) (.pow (pairE 3) 2)) ex57
private def r58(x y s u:ℚ):ℚ:=(r53 x y s u)-(r57 x y s u)
theorem es58(x y s u:ℚ):value (weights x y s u) ex58=r58 x y s u:=by
 norm_num[ex58,value,pairValue,r58,weights,es53,es57]
private def ex59:Expr:=.mul ex35 ex32
private def r59(x y s u:ℚ):ℚ:=(r35 x y s u)*(r32 x y s u)
theorem es59(x y s u:ℚ):value (weights x y s u) ex59=r59 x y s u:=by
 norm_num[ex59,value,pairValue,r59,weights,es35,es32]
private def ex60:Expr:=.mul (.lit (4)) ex6
private def r60(x y s u:ℚ):ℚ:=(4:ℚ)*(r6 x y s u)
theorem es60(x y s u:ℚ):value (weights x y s u) ex60=r60 x y s u:=by
 norm_num[ex60,value,pairValue,r60,weights,es6]
private def ex61:Expr:=.mul ex60 ex8
private def r61(x y s u:ℚ):ℚ:=(r60 x y s u)*(r8 x y s u)
theorem es61(x y s u:ℚ):value (weights x y s u) ex61=r61 x y s u:=by
 norm_num[ex61,value,pairValue,r61,weights,es60,es8]
private def ex62:Expr:=.mul ex61 ex25
private def r62(x y s u:ℚ):ℚ:=(r61 x y s u)*(r25 x y s u)
theorem es62(x y s u:ℚ):value (weights x y s u) ex62=r62 x y s u:=by
 norm_num[ex62,value,pairValue,r62,weights,es61,es25]
private def ex63:Expr:=.mul ex62 ex27
private def r63(x y s u:ℚ):ℚ:=(r62 x y s u)*(r27 x y s u)
theorem es63(x y s u:ℚ):value (weights x y s u) ex63=r63 x y s u:=by
 norm_num[ex63,value,pairValue,r63,weights,es62,es27]
private def ex64:Expr:=.mul ex63 (.lit (1432800))
private def r64(x y s u:ℚ):ℚ:=(r63 x y s u)*(1432800:ℚ)
theorem es64(x y s u:ℚ):value (weights x y s u) ex64=r64 x y s u:=by
 norm_num[ex64,value,pairValue,r64,weights,es63]
private def ex65:Expr:=.add ex59 (.mul (.mul (.mul ex64 (.pow (pairE 0) 2)) (.pow (pairE 1) 2)) (.pow (pairE 3) 2))
private def r65(x y s u:ℚ):ℚ:=(r59 x y s u)+(r64 x y s u)
theorem es65(x y s u:ℚ):value (weights x y s u) ex65=r65 x y s u:=by
 norm_num[ex65,value,pairValue,r65,weights,es59,es64]
private def ex66:Expr:=.mul ex9 ex65
private def r66(x y s u:ℚ):ℚ:=(r9 x y s u)*(r65 x y s u)
theorem es66(x y s u:ℚ):value (weights x y s u) ex66=r66 x y s u:=by
 norm_num[ex66,value,pairValue,r66,weights,es9,es65]
private def ex67:Expr:=.add (.mul (.mul ex58 (.pow (pairE 2) 1)) (.pow (pairE 3) 1)) ex66
private def r67(x y s u:ℚ):ℚ:=(r58 x y s u)+(r66 x y s u)
theorem es67(x y s u:ℚ):value (weights x y s u) ex67=r67 x y s u:=by
 norm_num[ex67,value,pairValue,r67,weights,es58,es66]
private def A(x:ℚ):ℚ:=2000+406*x
private def B(x y:ℚ):ℚ:=2000-203*x+609*x*y
private def C (x y:ℚ):ℚ:=6000-A x-B x y
private def D(x:ℚ):ℚ:=A x*(6000-2*A x)
private def E(x y:ℚ):ℚ:=B x y*(6000-2*B x y)
private def P(x s:ℚ):ℚ:=1432800+s*(D x-2*1432800)
private def Q(x s u:ℚ):ℚ:=1432800+(1-s)*u*(D x-2*1432800)
private def L(x y s u:ℚ):ℚ:=B x y*P x s+C x y*Q x s u
private def Z(x y s u:ℚ):ℚ:=B x y*(P x s)^2+C x y*(Q x s u)^2

private def Fpositive:Prop:=∀x y s u:ℚ, (0≤ x∧x≤1)→(0≤ y∧y≤1)→(0≤ s∧s≤1)→(0≤ u∧u≤1)→
 0≤1432800*(D x)^3*(E x y-1432800)*Z x y s u-(Z x y s u)^2*(6000*D x-2*L x y s u)*(E x y-1432800)+4*(2*A x*D x+2*L x y s u-6000*D x)*B x y*C x y*(P x s)^2*(Q x s u)^2*1432800
private def Gpositive:Prop:=∀x y s u:ℚ, (0≤ x∧x≤1)→(0≤ y∧y≤1)→(0≤ s∧s≤1)→(0≤ u∧u≤1)→
 0≤1432800*(D x)^3*L x y s u*(E x y-1432800)-2*A x*Z x y s u*D x*L x y s u*(E x y-1432800)+2*A x*((Z x y s u)^2*(E x y-1432800)+4*B x y*C x y*(P x s)^2*(Q x s u)^2*1432800)

private def fBase:ℤ:=2^221
private def fPad:ℤ:=2^220-1
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 30000 in
theorem fNum:typed ex51=true∧box (degree ex51)∧bound ex51≤ fPad∧digits N fBase (fun k=> decide (fPad≤ k)) (packed fBase ex51+fPad*rep fBase N)=true:=by decide +kernel
set_option maxHeartbeats 8000000 in
theorem fFinal:Fpositive:=by
 intro x y s u hx hy hs hu
 obtain ⟨a,b,c,h⟩:=fNum
 have z:=packedSound ex51 a b fBase fPad (by norm_num[fBase]) c (by norm_num[fBase,fPad]) h (weights x y s u) (weightsNonneg x y s u hx hy hs hu)
 rw[es51]at z
 norm_num [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,A,B,C,D,E,P,Q,L,Z]at z ⊢
 exact z
private def gBase:ℤ:=2^190
private def gPad:ℤ:=2^189-1
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 30000 in
theorem gNum:typed ex67=true∧box (degree ex67)∧bound ex67≤ gPad∧digits N gBase (fun k=> decide (gPad≤ k)) (packed gBase ex67+gPad*rep gBase N)=true:=by decide +kernel
set_option maxHeartbeats 8000000 in
theorem gFinal:Gpositive:=by
 intro x y s u hx hy hs hu
 obtain ⟨a,b,c,h⟩:=gNum
 have z:=packedSound ex67 a b gBase gPad (by norm_num[gBase]) c (by norm_num[gBase,gPad]) h (weights x y s u) (weightsNonneg x y s u hx hy hs hu)
 rw[es67]at z
 norm_num [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,A,B,C,D,E,P,Q,L,Z]at z ⊢
 exact z
end BiregularPackedData30
namespace BiregularScalarBridge30
open BiregularPoly30
private abbrev t:ℚ:=199/10000

private def normalPrice(a b c p q r:ℚ):ℚ:=
 let d:=b*p+c*q;let S:=b*p^2+c*q^2
 S*(1/2-d)-(a+d-1/2)*(4*b*c*p^2*q^2/S)*(r/(1-r))
private def capPrice(a b c p q r:ℚ):ℚ:=
 let d:=b*p+c*q;let S:=b*p^2+c*q^2
 a*S-a*(S^2+4*b*c*p^2*q^2*(r/(1-r)))/d

private def A(x:ℚ):ℚ:=2000+406*x
private def B(x y:ℚ):ℚ:=2000-203*x+609*x*y
private def C (x y:ℚ):ℚ:=6000-A x-B x y
private def D(x:ℚ):ℚ:=A x*(6000-2*A x)
private def E(x y:ℚ):ℚ:=B x y*(6000-2*B x y)
private def P(x s:ℚ):ℚ:=1432800+s*(D x-2*1432800)
private def Q(x s u:ℚ):ℚ:=1432800+(1-s)*u*(D x-2*1432800)
private def L(x y s u:ℚ):ℚ:=B x y*P x s+C x y*Q x s u
private def Z(x y s u:ℚ):ℚ:=B x y*(P x s)^2+C x y*(Q x s u)^2

private def Fpositive:Prop:=∀x y s u:ℚ, (0≤ x∧x≤1)→(0≤ y∧y≤1)→(0≤ s∧s≤1)→(0≤ u∧u≤1)→
 0≤1432800*(D x)^3*(E x y-1432800)*Z x y s u-(Z x y s u)^2*(6000*D x-2*L x y s u)*(E x y-1432800)+4*(2*A x*D x+2*L x y s u-6000*D x)*B x y*C x y*(P x s)^2*(Q x s u)^2*1432800
private def Gpositive:Prop:=∀x y s u:ℚ, (0≤ x∧x≤1)→(0≤ y∧y≤1)→(0≤ s∧s≤1)→(0≤ u∧u≤1)→
 0≤1432800*(D x)^3*L x y s u*(E x y-1432800)-2*A x*Z x y s u*D x*L x y s u*(E x y-1432800)+2*A x*((Z x y s u)^2*(E x y-1432800)+4*B x y*C x y*(P x s)^2*(Q x s u)^2*1432800)

set_option maxHeartbeats 3000000 in
theorem parameterBound(a b c p q r:ℚ)(ab:b≤ a)(bc:c≤ b)(cp:0< c)(tot:a+b+c=1)(aHalf:a<1/2)
 (_p0:0≤ p)(_q0:0≤ q)(_r0:0≤ r)(r1:r<1)(pq:p+q≤1)
 (ap:t< p*a*(1/2-a))(aq:t< q*a*(1/2-a))(br:t< r*b*(1/2-b)):
 ∃ x y s u:ℚ,(0≤ x∧x≤1)∧(0≤ y∧y≤1)∧(0≤ s∧s≤1)∧(0≤ u∧u≤1)∧
 A x=6000*a∧B x y=6000*b∧C x y=6000*c∧P x s=D x*p∧Q x s u=D x*q∧
 0< D x∧0< E x y-1432800∧0< b*p+c*q∧0< b*p^2+c*q^2∧1/2≤ a+(b*p+c*q):=by
 have bp:0< b:=lt_of_lt_of_le cp bc
 have aa:0< a:=lt_of_lt_of_le bp ab
 have ha:1/3≤ a:=by linarith
 have gb:0< b*(1/2-b):=mul_pos bp (by linarith)
 have ga:0< a*(1/2-a):=mul_pos aa (by linarith)
 let R:=t/(a*(1/2-a))
 have pp:R< p:=by apply (div_lt_iff₀ ga).2;simpa only[mul_assoc]using ap
 have qq:R< q:=by apply (div_lt_iff₀ ga).2;simpa only[mul_assoc]using aq
 have rhalf:R<1/2:=by linarith
 have aa2:a<401/1000:=by
  have t0: t<1/2*(a*(1/2-a)):=(div_lt_iff₀ ga).1 rhalf
  by_contra! h
  have r:=mul_nonneg (sub_nonneg.mpr h) (show 0≤ a+401/1000-1/2 by linarith)
  norm_num[t]at t0
  nlinarith only[r,t0]
 let x:ℚ:=(a-1/3)/(203/3000)
 have hx:0≤ x∧x≤1:=by dsimp[x];constructor <;> linarith
 have ax:A x=6000*a:=by unfold A x;ring
 have Bmin:(1-a)/2≤ b:=by linarith
 obtain ⟨y,hy,by0⟩:∃y:ℚ,(0≤ y∧y≤1)∧b=(1-a)/2+y*((3*a-1)/2):=by
  by_cases e:3*a-1=0
  · refine ⟨0,by norm_num,?_⟩;linarith
  · have den:0<(3*a-1)/2:=by
     have hp:0≤3*a-1:=by linarith
     have hq:=lt_of_le_of_ne hp (Ne.symm e)
     linarith
    let y:ℚ:=(b-(1-a)/2)/((3*a-1)/2)
    have y0:0≤ y:=div_nonneg (by linarith) den.le
    have y1:y≤1:=by apply (div_le_iff₀ den).2;linarith
    refine ⟨y,⟨y0,y1⟩,?_⟩
    have z:y*((3*a-1)/2)=b-(1-a)/2:=div_mul_cancel₀ _ den.ne'
    linarith only[z]
 have bx:B x y=6000*b:=by rw[by0];unfold B x;ring
 have cx:C x y=6000*c:=by unfold C;rw[ax,bx];linarith
 have dx:D x=72000000*(a*(1/2-a)):=by unfold D;rw[ax];ring
 have ex:E x y=72000000*(b*(1/2-b)):=by unfold E;rw[bx];ring
 have dp:0< D x:=by rw[dx];positivity
 have ep:0< E x y-1432800:=by
  have v:=mul_lt_mul_of_pos_right r1 gb
  rw[ex];norm_num[t]at br;nlinarith only[v,br]
 have DR:D x*R=1432800:=by
  rw[dx]
  have z:R*(a*(1/2-a))=t:=div_mul_cancel₀ _ ga.ne'
  rw[mul_assoc,mul_comm (a*(1/2-a)) R,z];norm_num[t]
 let s:ℚ:=(p-R)/(1-2*R)
 have den:0<1-2*R:=by linarith
 have s0:0≤ s:=div_nonneg (by linarith) den.le
 have s1:s<1:=by apply (div_lt_iff₀ den).2;linarith
 have sEq:s*(1-2*R)=p-R:=div_mul_cancel₀ _ den.ne'
 have rem:0<(1-s)*(1-2*R):=mul_pos (by linarith) den
 let u:ℚ:=(q-R)/((1-s)*(1-2*R))
 have u0:0≤ u:=div_nonneg (by linarith) rem.le
 have u1:u≤1:=by apply(div_le_iff₀ rem).2;nlinarith only[pq,sEq]
 have uEq:u*((1-s)*(1-2*R))=q-R:=div_mul_cancel₀ _ rem.ne'
 have px:P x s=D x*p:=by
  unfold P;rw[←DR]
  linear_combination (D x)*sEq
 have qx:Q x s u=D x*q:=by
  unfold Q;rw[←DR]
  linear_combination (D x)*uEq
 have Rbig:1/3< R:=by
  apply (lt_div_iff₀ ga).2
  have h:=mul_nonneg (show 0≤ a-1/3 by linarith) (show 0≤ a-1/6 by linarith)
  norm_num[t];nlinarith only[h]
 have pb:1/3< p:=lt_trans Rbig pp
 have qb:1/3< q:=lt_trans Rbig qq
 have d0:0< b*p+c*q:=add_pos (mul_pos bp (by linarith)) (mul_pos cp (by linarith))
 have S0:0< b*p^2+c*q^2:=add_pos (mul_pos bp (sq_pos_of_pos (by linarith))) (mul_pos cp (sq_pos_of_pos (by linarith)))
 have dd:1/2≤ a+(b*p+c*q):=by
  have z:=mul_nonneg bp.le (show 0≤ p-1/3 by linarith)
  have w:=mul_nonneg cp.le (show 0≤ q-1/3 by linarith)
  nlinarith only[z,w,tot,ha]
 exact ⟨x,y,s,u,hx,hy,⟨s0,s1.le⟩,⟨u0,u1⟩,ax,bx,cx,px,qx,dp,ep,d0,S0,dd⟩
end BiregularScalarBridge30
namespace BiregularScalarBound30
open BiregularScalarBridge30
set_option maxHeartbeats 3000000 in
lemma normalIdentity(a b c p q d S D0 e:ℚ)(ep:0< e)(Sp:0< S):
 1432800*D0^3*e*(6000*D0^2*S)-(6000*D0^2*S)^2*(6000*D0-2*(6000*D0*d))*e+
 4*(2*(6000*a)*D0+2*(6000*D0*d)-6000*D0)*(6000*b)*(6000*c)*(D0*p)^2*(D0*q)^2*1432800=
 (2*6000^2*D0^3*e*(6000*D0^2*S))*(t-(S*(1/2-d)-(a+d-1/2)*(4*b*c*p^2*q^2/S)*(1432800/e))):=by
 unfold t;field_simp[ep.ne',Sp.ne'];ring
set_option maxHeartbeats 3000000 in
lemma capIdentity(a b c p q d S D0 e:ℚ)(ep:0< e)(dp:0< d):
 1432800*D0^3*(6000*D0*d)*e-2*(6000*a)*(6000*D0^2*S)*D0*(6000*D0*d)*e+
 2*(6000*a)*((6000*D0^2*S)^2*e+4*(6000*b)*(6000*c)*(D0*p)^2*(D0*q)^2*1432800)=
 (2*6000^2*D0^3*(6000*D0*d)*e)*(t-(a*S-a*(S^2+4*b*c*p^2*q^2*(1432800/e))/d)):=by
 unfold t;field_simp[ep.ne',dp.ne'];ring

set_option maxHeartbeats 4000000 in
theorem bound(hF:Fpositive)(hG:Gpositive)(a b c p q r:ℚ)(ab:b≤ a)(bc:c≤ b)(cp:0< c)(tot:a+b+c=1)(aHalf:a<1/2)
 (p0:0≤ p)(q0:0≤ q)(r0:0≤ r)(r1:r<1)(pq:p+q≤1)
 (ap:t< p*a*(1/2-a))(aq:t< q*a*(1/2-a))(br:t< r*b*(1/2-b)):
 0< b*p+c*q∧0< b*p^2+c*q^2∧1/2≤ a+(b*p+c*q)∧normalPrice a b c p q r≤ t∧capPrice a b c p q r≤ t:=by
 obtain ⟨x,y,s,u,hx,hy,hs,hu,ax,bx,cx,px,qx,Dp,Ep,dp,Sp,df⟩:=parameterBound a b c p q r ab bc cp tot aHalf p0 q0 r0 r1 pq ap aq br
 let d:=b*p+c*q;let S:=b*p^2+c*q^2;let E0:=E x y-1432800;let D0:=D x
 have e0:0< E0:=Ep;have D0p:0< D0:=Dp;have d0:0< d:=dp;have S0:0< S:=Sp
 have lx:L x y s u=6000*D0*d:=by unfold L D0 d;rw[bx,cx,px,qx];ring
 have zx:Z x y s u=6000*D0^2*S:=by unfold Z D0 S;rw[bx,cx,px,qx];ring
 have f:=hF x y s u hx hy hs hu
 rw[ax,bx,cx,px,qx,lx,zx]at f
 change 0≤1432800*D0^3*E0*(6000*D0^2*S)-(6000*D0^2*S)^2*(6000*D0-2*(6000*D0*d))*E0+
 4*(2*(6000*a)*D0+2*(6000*D0*d)-6000*D0)*(6000*b)*(6000*c)*(D0*p)^2*(D0*q)^2*1432800 at f
 rw[normalIdentity a b c p q d S D0 E0 e0 S0]at f
 have fpos:0<2*6000^2*D0^3*E0*(6000*D0^2*S):=by positivity
 have fn:S*(1/2-d)-(a+d-1/2)*(4*b*c*p^2*q^2/S)*(1432800/E0)≤ t:=by
  have p:=nonneg_of_mul_nonneg_right f fpos;linarith
 have g:=hG x y s u hx hy hs hu
 rw[ax,bx,cx,px,qx,lx,zx]at g
 change 0≤1432800*D0^3*(6000*D0*d)*E0-2*(6000*a)*(6000*D0^2*S)*D0*(6000*D0*d)*E0+
 2*(6000*a)*((6000*D0^2*S)^2*E0+4*(6000*b)*(6000*c)*(D0*p)^2*(D0*q)^2*1432800)at g
 rw[capIdentity a b c p q d S D0 E0 e0 d0]at g
 have gpos:0<2*6000^2*D0^3*(6000*D0*d)*E0:=by positivity
 have gn:a*S-a*(S^2+4*b*c*p^2*q^2*(1432800/E0))/d≤ t:=by
  have p:=nonneg_of_mul_nonneg_right g gpos;linarith
 have Eeq:E x y=72000000*(b*(1/2-b)):=by unfold E;rw[bx];ring
 have b0:0< b:=lt_of_lt_of_le cp bc
 have aa:0< a:=lt_of_lt_of_le b0 ab
 have rr:0<1-r:=by linarith
 have m:1432800/E0≤ r/(1-r):=by
  apply(div_le_div_iff₀ e0 rr).2
  unfold E0;rw[Eeq];norm_num[t]at br;nlinarith only[br]
 have v:0≤(a+d-1/2)*(4*b*c*p^2*q^2/S):=mul_nonneg (by linarith) (by positivity)
 have n0:=mul_le_mul_of_nonneg_left m v
 have C0:0≤4*b*c*p^2*q^2:=by positivity
 have n1:=mul_le_mul_of_nonneg_left m C0
 have n2:=div_le_div_of_nonneg_right (add_le_add (le_refl (S^2)) n1) d0.le
 have n3:=mul_le_mul_of_nonneg_left n2 aa.le
 refine ⟨dp,Sp,df,?_,?_⟩
 · change S*(1/2-d)-(a+d-1/2)*(4*b*c*p^2*q^2/S)*(r/(1-r))≤ t
   linarith only[fn,n0]
 · change a*S-a*(S^2+4*b*c*p^2*q^2*(r/(1-r)))/d≤ t
   have n3':a*(S^2+4*b*c*p^2*q^2*(1432800/E0))/d≤ a*(S^2+4*b*c*p^2*q^2*(r/(1-r)))/d:=by simpa only[mul_div_assoc]using n3
   linarith only[gn,n3']
end BiregularScalarBound30
namespace BiregularMoment30
open Finset
variable {I J K:Type} [Fintype I] [Fintype J] [Fintype K]

private def bill {U V:Type}[Fintype U][Fintype V](A:U→ V→ℚ)(f:U→ℚ)(g:V→ℚ):ℚ:=∑i,∑j,A i j*f i*g j
private def common {U V:Type}[Fintype V](A:U→ V→ℚ)(v i:U):ℚ:=∑j,A v j*A i j
private def cross(A:I→ J→ℚ)(C:I→ K→ℚ)(j:J)(k:K):ℚ:=∑v,A v j*C v k
lemma bitBox(z:ℚ)(h:z=0∨z=1):0≤ z∧z≤1:=by rcases h with rfl|rfl <;> norm_num
lemma transpose {U V:Type}[Fintype U][Fintype V](M:U→ V→ℚ)(f:U→ℚ)(g:V→ℚ):(∑j,∑i,M i j*g j*f i)=bill M f g:=by
 unfold bill;rw[sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
lemma swapFour(F:I→ I→ J→ K→ℚ):(∑v,∑i,∑j,∑k,F v i j k)=(∑j,∑k,∑v,∑i,F v i j k):=by
 calc _ = ∑v,∑j,∑i,∑k,F v i j k:=by apply sum_congr rfl;intro v _;rw[sum_comm]
      _ = ∑j,∑v,∑i,∑k,F v i j k:=sum_comm
      _ = ∑j,∑v,∑k,∑i,F v i j k:=by apply sum_congr rfl;intro j _;apply sum_congr rfl;intro v _;rw[sum_comm]
      _ = _:=by apply sum_congr rfl;intro j _;rw[sum_comm]
lemma rectangles(A:I→ J→ℚ)(C:I→ K→ℚ):(∑v,∑i,common A v i*common C v i)=(∑j,∑k,(cross A C j k)^2):=by
 simp only[common,cross,pow_two,Finset.sum_mul,Finset.mul_sum]
 rw[swapFour]
 conv_lhs=> rw[sum_comm]
 apply sum_congr rfl;intro j _;apply sum_congr rfl;intro k _;apply sum_congr rfl;intro v _;apply sum_congr rfl;intro i _;ring
lemma rowCross(A:I→ J→ℚ)(C:I→ K→ℚ)(p q:ℚ)(ar:∀v,∑j,A v j=(Fintype.card J:ℚ)*p)(cr:∀v,∑k,C v k=(Fintype.card K:ℚ)*q):
 (∑j,∑k,cross A C j k)=(Fintype.card I:ℚ)*(Fintype.card J:ℚ)*(Fintype.card K:ℚ)*p*q:=by
 unfold cross
 have t(j:J):(∑k,∑v,A v j*C v k)=∑v,A v j*((Fintype.card K:ℚ)*q):=by rw[sum_comm];simp_rw[←mul_sum,cr]
 simp_rw[t];rw[sum_comm];simp_rw[←sum_mul,ar];simp;ring
lemma cauchyNonedges(A:I→ J→ℚ)(B:J→ K→ℚ)(C:I→ K→ℚ)(p q r:ℚ)
 (ar:∀v,∑j,A v j=(Fintype.card J:ℚ)*p)(cr:∀v,∑k,C v k=(Fintype.card K:ℚ)*q)
 (br:(∑j,∑k,B j k)=(Fintype.card J:ℚ)*(Fintype.card K:ℚ)*r)(bits:∀j k,B j k=0∨B j k=1)
 (tri:∀v j k,A v j*C v k*B j k=0):
 ((Fintype.card I:ℚ)*(Fintype.card J:ℚ)*(Fintype.card K:ℚ)*p*q)^2≤
 ((Fintype.card J:ℚ)*(Fintype.card K:ℚ)*(1-r))*(∑j,∑k,(cross A C j k)^2):=by
 have van(j k):cross A C j k*B j k=0:=by unfold cross;rw[sum_mul];simp_rw[tri];simp
 have mask(j k):cross A C j k*(1-B j k)=cross A C j k:=by rw[mul_sub,mul_one,van,sub_zero]
 have bit(j k):(1-B j k)^2=1-B j k:=by rcases bits j k with h|h <;> simp[h]
 have h:=sum_mul_sq_le_sq_mul_sq (univ:Finset (J×K)) (fun e=> cross A C e.1 e.2) (fun e=>1-B e.1 e.2)
 simp only[Fintype.sum_prod_type,mask,bit]at h
 simp_rw[sum_sub_distrib]at h
 rw[br]at h
 rw[rowCross A C p q ar cr]at h
 calc _ ≤ _:=h
      _ = _:=by simp;ring
lemma commonRows {U V:Type}[Fintype U][Fintype V](A:U→ V→ℚ)(p:ℚ)
 (rows:∀i,∑j,A i j=(Fintype.card V:ℚ)*p)(cols:∀j,∑i,A i j=(Fintype.card U:ℚ)*p)(v:U):
 ∑i,common A v i=(Fintype.card U:ℚ)*(Fintype.card V:ℚ)*p^2:=by
 unfold common;rw[sum_comm];simp_rw[←mul_sum,cols];rw[←sum_mul,rows];ring
lemma commonBox {U V:Type}[Fintype V](A:U→ V→ℚ)(r:ℚ)(rows:∀i,∑j,A i j=r)(bits:∀i j,A i j=0∨A i j=1)(v i:U):0≤ common A v i∧common A v i≤ r:=by
 constructor
 · apply sum_nonneg;intro j _;exact mul_nonneg (bitBox _ (bits _ _)).1 (bitBox _ (bits _ _)).1
 · rw[←rows v];apply sum_le_sum;intro j _;exact mul_le_of_le_one_right (bitBox _ (bits _ _)).1 (bitBox _ (bits _ _)).2

set_option maxHeartbeats 3000000 in
theorem largeSecond(A:I→ J→ℚ)(B:J→ K→ℚ)(C:I→ K→ℚ)(p q r:ℚ)
 (ap:0<(Fintype.card I:ℚ))(bp:0<(Fintype.card J:ℚ))(cp:0<(Fintype.card K:ℚ))(rr:r<1)
 (ar:∀v,∑j,A v j=(Fintype.card J:ℚ)*p)(ac:∀j,∑v,A v j=(Fintype.card I:ℚ)*p)
 (cr:∀v,∑k,C v k=(Fintype.card K:ℚ)*q)(cc:∀k,∑v,C v k=(Fintype.card I:ℚ)*q)
 (br:(∑j,∑k,B j k)=(Fintype.card J:ℚ)*(Fintype.card K:ℚ)*r)(bits:∀j k,B j k=0∨B j k=1)
 (tri:∀v j k,A v j*C v k*B j k=0):
 ∃v, (Fintype.card I:ℚ)*(((Fintype.card J:ℚ)*p^2+(Fintype.card K:ℚ)*q^2)^2+
   4*(Fintype.card J:ℚ)*(Fintype.card K:ℚ)*p^2*q^2*r/(1-r))≤∑i,(common A v i+common C v i)^2:=by
 let a:ℚ:=Fintype.card I;let b:ℚ:=Fintype.card J;let c:ℚ:=Fintype.card K
 have a0:0< a:=ap;have b0:0< b:=bp;have c0:0< c:=cp;have r0:0<1-r:=by linarith
 have C0:=cauchyNonedges A B C p q r ar cr br bits tri
 change (a*b*c*p*q)^2≤(b*c*(1-r))*(∑j,∑k,(cross A C j k)^2) at C0
 have m0:a^2*b*c*p^2*q^2/(1-r)≤∑j,∑k,(cross A C j k)^2:=by
  apply (div_le_iff₀ r0).2
  apply le_of_mul_le_mul_left (a:=b*c) _ (mul_pos b0 c0)
  nlinarith only[C0]
 have dif(v:I):a*(b*p^2-c*q^2)^2≤∑i,(common A v i-common C v i)^2:=by
  have h:=sum_mul_sq_le_sq_mul_sq (univ:Finset I) (fun i=> common A v i-common C v i) (fun _=> (1:ℚ))
  simp only[mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul]at h
  rw[sum_sub_distrib,commonRows A p ar ac,commonRows C q cr cc]at h
  change (a*b*p^2-a*c*q^2)^2≤(∑i,(common A v i-common C v i)^2)*a at h
  apply le_of_mul_le_mul_left (a:=a) _ a0
  nlinarith only[h]
 have d1:(∑v, a*(b*p^2-c*q^2)^2)≤∑v,∑i,(common A v i-common C v i)^2:=sum_le_sum (fun v _=> dif v)
 have d2:(∑v,∑i,(common A v i+common C v i)^2)=(∑v,∑i,(common A v i-common C v i)^2)+4*(∑v,∑i,common A v i*common C v i):=by
  simp_rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro v _;apply sum_congr rfl;intro i _;ring
 simp only[sum_const,card_univ,nsmul_eq_mul]at d1
 change a*(a*(b*p^2-c*q^2)^2)≤_ at d1
 rw[rectangles]at d2
 have d3:a*(a*((b*p^2+c*q^2)^2+4*b*c*p^2*q^2*r/(1-r)))≤∑v,∑i,(common A v i+common C v i)^2:=by
  rw[d2]
  have t:a*(a*((b*p^2+c*q^2)^2+4*b*c*p^2*q^2*r/(1-r)))=a*(a*(b*p^2-c*q^2)^2)+4*(a^2*b*c*p^2*q^2/(1-r)):=by field_simp[r0.ne'];ring
  rw[t];linarith only[d1,m0]
 let :Nonempty I:=Fintype.card_pos_iff.mp (by exact_mod_cast ap)
 by_contra! h
 have s:(∑v,∑i,(common A v i+common C v i)^2)<∑_v:I,a*((b*p^2+c*q^2)^2+4*b*c*p^2*q^2*r/(1-r)):=sum_lt_sum_of_nonempty univ_nonempty (fun v _=> h v)
 simp only[sum_const,card_univ,nsmul_eq_mul]at s;change _< a*(a*((b*p^2+c*q^2)^2+4*b*c*p^2*q^2*r/(1-r)))at s
 linarith only[d3,s]

lemma triangleBills(A:I→ J→ℚ)(B:J→ K→ℚ)(C:I→ K→ℚ)(tri:∀v j k,A v j*C v k*B j k=0)(v:I)(f:I→ℚ):
 bill A f (A v)+bill B (A v) (C v)+bill C f (C v)=∑i,f i*(common A v i+common C v i):=by
 have edge {U W:Type}[Fintype U][Fintype W](M:U→ W→ℚ)(f:U→ℚ)(v:U):bill M f (M v)=∑i,f i*common M v i:=by
  unfold bill common;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
 have nob:bill B (A v) (C v)=0:=by
  have e(j k):B j k*A v j*C v k=0:=by rw[←tri v j k];ring
  simp[bill,e]
 rw[nob,add_zero,edge A f v,edge C f v,←sum_add_distrib]
 apply sum_congr rfl;intro i _;ring
end BiregularMoment30
namespace BiregularPlan30
open Finset BiregularMoment30 BiregularScalarBridge30
variable {I J K:Type} [Fintype I] [Fintype J] [Fintype K]

private def Plan(A:I→ J→ℚ)(B:J→ K→ℚ)(C:I→ K→ℚ)(budget:ℚ):Prop:=
 ∃ f:I→ℚ,∃g:J→ℚ,∃h:K→ℚ,(∀i,0≤ f i∧f i≤1)∧(∀j,0≤ g j∧g j≤1)∧(∀k,0≤ h k∧h k≤1)∧
 ((∑i,f i)+(∑j,g j)+(∑k,h k))≥((Fintype.card I:ℚ)+(Fintype.card J:ℚ)+(Fintype.card K:ℚ))/2∧
 bill A f g+bill B g h+bill C f h≤ budget

set_option maxHeartbeats 3000000 in
theorem momentPlan(A:I→ J→ℚ)(B:J→ K→ℚ)(C:I→ K→ℚ)(p q r budget:ℚ)
 (ar:∀i,∑j,A i j=(Fintype.card J:ℚ)*p)(ac:∀j,∑i,A i j=(Fintype.card I:ℚ)*p)
 (br:(∑j,∑k,B j k)=(Fintype.card J:ℚ)*(Fintype.card K:ℚ)*r)(cr:∀i,∑k,C i k=(Fintype.card K:ℚ)*q)(cc:∀k,∑i,C i k=(Fintype.card I:ℚ)*q)
 (ab:∀i j,A i j=0∨A i j=1)(bb:∀j k,B j k=0∨B j k=1)(cb:∀i k,C i k=0∨C i k=1)(tri:∀i j k,A i j*C i k*B j k=0)
 (ap:0<(Fintype.card I:ℚ))(bp:0<(Fintype.card J:ℚ))(cp:0<(Fintype.card K:ℚ))(rr:r<1)
 (dpos:0<(Fintype.card J:ℚ)*p+(Fintype.card K:ℚ)*q)(Spos:0<(Fintype.card J:ℚ)*p^2+(Fintype.card K:ℚ)*q^2)
 (mass:(Fintype.card I:ℚ)+(Fintype.card J:ℚ)*p+(Fintype.card K:ℚ)*q≥((Fintype.card I:ℚ)+(Fintype.card J:ℚ)+(Fintype.card K:ℚ))/2)
 (normBound:let a:ℚ:=Fintype.card I;let b:ℚ:=Fintype.card J;let c:ℚ:=Fintype.card K;let n:=a+b+c;let d:=b*p+c*q;let S:=b*p^2+c*q^2
  S*(n/2-d)-(a+d-n/2)*(4*b*c*p^2*q^2/S)*(r/(1-r))≤ budget)
 (capBound:let a:ℚ:=Fintype.card I;let b:ℚ:=Fintype.card J;let c:ℚ:=Fintype.card K;let d:=b*p+c*q;let S:=b*p^2+c*q^2
  a*S-a*(S^2+4*b*c*p^2*q^2*(r/(1-r)))/d≤ budget):Plan A B C budget:=by
 let a:ℚ:=Fintype.card I;let b:ℚ:=Fintype.card J;let c:ℚ:=Fintype.card K;let n:=a+b+c;let d:=b*p+c*q;let S:=b*p^2+c*q^2
 have a0:0< a:=ap;have d0:0< d:=dpos;have S0:0< S:=Spos;have r0:0<1-r:=by linarith
 have m0:n/2≤ a+d:=by simpa only[n,a,b,c,d,add_assoc]using mass
 obtain ⟨v,vcheap⟩:=largeSecond A B C p q r ap bp cp rr ar ac cr cc br bb tri
 let M(i:I):ℚ:=common A v i+common C v i
 have sumM:(∑i,M i)=a*S:=by unfold M;rw[sum_add_distrib,commonRows A p ar ac,commonRows C q cr cc];unfold a S b c;ring
 have box(i:I):0≤ M i∧M i≤ d:=by
  have j:=commonBox A (b*p) ar ab v i;have k:=commonBox C (c*q) cr cb v i;dsimp[M,d];constructor <;> linarith [j.1,j.2,k.1,k.2]
 have vgood:a*(S^2+4*b*c*p^2*q^2*(r/(1-r)))≤∑i,(M i)^2:=by
  have e:4*b*c*p^2*q^2*(r/(1-r))=4*b*c*p^2*q^2*r/(1-r):=by ring
  rw[e];exact vcheap
 let θ0:ℚ:=(a+d-n/2)/(a*S)
 let θ:ℚ:=min θ0 (1/d)
 have theta0:0≤θ0:=div_nonneg (by linarith) (mul_pos a0 S0).le
 have thetap:0≤θ:=le_min theta0 (by positivity)
 have thetale:θ≤1/d:=min_le_right _ _
 have th0:θ≤θ0:=min_le_left _ _
 let f(i:I):ℚ:=1-θ*M i
 have fbox(i:I):0≤ f i∧f i≤1:=by
  have t:θ*M i≤(1/d)*d:=mul_le_mul thetale (box i).2 (box i).1 (by positivity)
  have t':(1/d)*d=1:=by field_simp[d0.ne']
  rw[t']at t;have u:=mul_nonneg thetap (box i).1;unfold f;constructor <;> linarith
 have sumf:(∑i,f i)=a-θ*(a*S):=by unfold f;rw[sum_sub_distrib,←mul_sum,sumM];simp[a]
 have fmass:n/2≤(∑i,f i)+(∑j,A v j)+(∑k,C v k):=by
  rw[sumf,ar,cr]
  have u:=mul_le_mul_of_nonneg_right th0 (mul_pos a0 S0).le
  have v:θ0*(a*S)=a+d-n/2:=by unfold θ0;exact div_mul_cancel₀ _ (mul_pos a0 S0).ne'
  rw[v]at u;change n/2≤ a-θ*(a*S)+b*p+c*q;unfold d at u;linarith
 have cost:bill A f (A v)+bill B (A v) (C v)+bill C f (C v)=a*S-θ*∑i,(M i)^2:=by
  rw[triangleBills A B C tri];change (∑i,(1-θ*M i)*M i)=_
  simp_rw[show ∀i,(1-θ*M i)*M i=M i-θ*(M i)^2 by intro i;ring]
  rw[sum_sub_distrib,sumM,mul_sum]
 refine ⟨f,A v,C v,fbox,fun j=> bitBox _ (ab _ _),fun k=> bitBox _ (cb _ _),fmass,?_⟩
 rw[cost]
 have h:a*S-θ*∑i,(M i)^2≤ a*S-θ*(a*(S^2+4*b*c*p^2*q^2*(r/(1-r)))):=sub_le_sub_left (mul_le_mul_of_nonneg_left vgood thetap) _
 apply h.trans
 by_cases e:θ0≤1/d
 · have et:θ=θ0:=min_eq_left e
   rw[et]
   have eq:a*S-θ0*(a*(S^2+4*b*c*p^2*q^2*(r/(1-r))))=S*(n/2-d)-(a+d-n/2)*(4*b*c*p^2*q^2/S)*(r/(1-r)):=by unfold θ0;field_simp[a0.ne',S0.ne',r0.ne'];ring
   rw[eq];exact normBound
 · have et:θ=1/d:=min_eq_right (le_of_not_ge e)
   rw[et]
   have eq:a*S-(1/d)*(a*(S^2+4*b*c*p^2*q^2*(r/(1-r))))=a*S-a*(S^2+4*b*c*p^2*q^2*(r/(1-r)))/d:=by ring
   rw[eq];exact capBound

lemma billConst {U V:Type}[Fintype U][Fintype V](A:U→ V→ℚ)(p f g:ℚ)(rows:∀i,∑j,A i j=(Fintype.card V:ℚ)*p):
 bill A (fun _=> f) (fun _=> g)=(Fintype.card U:ℚ)*(Fintype.card V:ℚ)*p*f*g:=by
 unfold bill
 simp_rw[←sum_mul,rows]
 simp only[sum_const,card_univ,nsmul_eq_mul]
 ring
lemma billLeftZero {U V:Type}[Fintype U][Fintype V](A:U→ V→ℚ)(g:V→ℚ):bill A (fun _=>0) g=0:=by simp[bill]
lemma billRightZero {U V:Type}[Fintype U][Fintype V](A:U→ V→ℚ)(f:U→ℚ):bill A f (fun _=>0)=0:=by simp[bill]
end BiregularPlan30
namespace BiregularAllPlan30
open Finset BiregularMoment30 BiregularPlan30 BiregularScalarBridge30
variable {I J K:Type} [Fintype I] [Fintype J] [Fintype K]
lemma densitySum {U W:Type}[Fintype U][Fintype W](A:U→ W→ℚ)(d:ℚ)(rows:∀i,∑j,A i j=(Fintype.card W:ℚ)*d)(bits:∀i j,A i j=0∨A i j=1)
 (up:0<(Fintype.card U:ℚ))(wp:0<(Fintype.card W:ℚ)):0≤ d∧d≤1:=by
 have u:Nonempty U:=Fintype.card_pos_iff.mp (by exact_mod_cast up)
 obtain ⟨i⟩:=u
 have lo:0≤∑j,A i j:=sum_nonneg (fun j _=>(bitBox _ (bits _ _)).1)
 have hi:(∑j,A i j)≤∑_j:W,(1:ℚ):=sum_le_sum (fun j _=>(bitBox _ (bits _ _)).2)
 rw[rows]at lo hi;simp only[sum_const,card_univ,nsmul_eq_mul,mul_one]at hi
 refine ⟨nonneg_of_mul_nonneg_right lo wp,?_⟩
 apply le_of_mul_le_mul_left (a:=(Fintype.card W:ℚ)) _ wp
 simpa only[mul_one]using hi

-- Existence of an edge in a nonzero channel permits the triangle-free
-- disjoint-neighbour degree inequality on its third class.
lemma capChannels(A:I→ J→ℚ)(B:J→ K→ℚ)(C:I→ K→ℚ)(p q r:ℚ)
 (ap:0<(Fintype.card I:ℚ))(bp:0<(Fintype.card J:ℚ))(cp:0<(Fintype.card K:ℚ))(pp:0< p)(qp:0< q)(rp:0< r)
 (ar:∀i,∑j,A i j=(Fintype.card J:ℚ)*p)(ac:∀j,∑i,A i j=(Fintype.card I:ℚ)*p)
 (br:(∑j,∑k,B j k)=(Fintype.card J:ℚ)*(Fintype.card K:ℚ)*r)(cr:∀i,∑k,C i k=(Fintype.card K:ℚ)*q)(cc:∀k,∑i,C i k=(Fintype.card I:ℚ)*q)
 (ab:∀i j,A i j=0∨A i j=1)(bb:∀j k,B j k=0∨B j k=1)(cb:∀i k,C i k=0∨C i k=1)(tri:∀i j k,A i j*C i k*B j k=0):p+q≤1∧r<1:=by
 have ii:Nonempty I:=Fintype.card_pos_iff.mp (by exact_mod_cast ap)
 obtain ⟨i⟩:=ii
 have bEdge:∃j k,B j k=1:=by
  by_contra! h
  have z(j:J)(k:K):B j k=0:=(bb j k).resolve_right (h j k)
  simp only[z,sum_const_zero]at br
  have p:=mul_pos (mul_pos bp cp) rp;linarith
 have aEdge:∃j,A i j=1:=by
  by_contra! h
  have z(j:J):A i j=0:=(ab i j).resolve_right (h j)
  have t:=ar i;simp only[z,sum_const_zero]at t;have p:=mul_pos bp pp;linarith
 have cEdge:∃k,C i k=1:=by
  by_contra! h
  have z(k:K):C i k=0:=(cb i k).resolve_right (h k)
  have t:=cr i;simp only[z,sum_const_zero]at t;have p:=mul_pos cp qp;linarith
 have bits2(x y:ℚ)(hx:x=0∨x=1)(hy:y=0∨y=1)(h:x*y=0):x+y≤1:=by rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num at *
 constructor
 · obtain ⟨j,k,ek⟩:=bEdge
   have u(v:I):A v j+C v k≤1:=bits2 _ _ (ab _ _) (cb _ _) (by simpa only[ek,mul_one]using tri v j k)
   have s:∑v,(A v j+C v k)≤∑_v:I,(1:ℚ):=sum_le_sum (fun v _=> u v)
   rw[sum_add_distrib,ac,cc]at s;simp only[sum_const,card_univ,nsmul_eq_mul,mul_one]at s
   apply le_of_mul_le_mul_left (a:=(Fintype.card I:ℚ)) _ ap;nlinarith only[s]
 · obtain ⟨j,ej⟩:=aEdge
   obtain ⟨k,ek⟩:=cEdge
   have z:B j k=0:=by simpa only[ej,ek,one_mul]using tri i j k
   have hrow(j0:J):(∑k0,B j0 k0)≤(Fintype.card K:ℚ):=by
    calc _ ≤ ∑_k0:K,(1:ℚ):=sum_le_sum (fun k0 _=>(bitBox _ (bb _ _)).2)
         _ = _:=by simp
   have hj:(∑k0,B j k0)<(Fintype.card K:ℚ):=by
    calc _ < ∑_k0:K,(1:ℚ):=sum_lt_sum (fun k0 _=>(bitBox _ (bb _ _)).2) ⟨k,mem_univ _,by rw[z];norm_num⟩
         _ = _:=by simp
   have all:(∑j0,∑k0,B j0 k0)<∑_j0:J,(Fintype.card K:ℚ):=sum_lt_sum (fun j0 _=> hrow j0) ⟨j,mem_univ _,hj⟩
   rw[br]at all;simp only[sum_const,card_univ,nsmul_eq_mul]at all
   apply lt_of_mul_lt_mul_left (a:=(Fintype.card J:ℚ)*(Fintype.card K:ℚ)) _ (mul_pos bp cp).le
   simpa only[mul_one]using all

lemma billAggregate {U W:Type}[Fintype U][Fintype W](A:U→ W→ℚ)(p f g:ℚ)(rows:(∑i,∑j,A i j)=(Fintype.card U:ℚ)*(Fintype.card W:ℚ)*p):
 bill A (fun _=> f) (fun _=> g)=(Fintype.card U:ℚ)*(Fintype.card W:ℚ)*p*f*g:=by
 unfold bill;simp_rw[←sum_mul];rw[rows]

set_option maxHeartbeats 4000000 in
theorem allPlan(hF:Fpositive)(hG:Gpositive)(A:I→ J→ℚ)(B:J→ K→ℚ)(C:I→ K→ℚ)(p q r:ℚ)
 (abSize:Fintype.card J≤ Fintype.card I)(bcSize:Fintype.card K≤ Fintype.card J)
 (ar:∀i,∑j,A i j=(Fintype.card J:ℚ)*p)(ac:∀j,∑i,A i j=(Fintype.card I:ℚ)*p)
 (br:(∑j,∑k,B j k)=(Fintype.card J:ℚ)*(Fintype.card K:ℚ)*r)(cr:∀i,∑k,C i k=(Fintype.card K:ℚ)*q)(cc:∀k,∑i,C i k=(Fintype.card I:ℚ)*q)
 (ab:∀i j,A i j=0∨A i j=1)(bb:∀j k,B j k=0∨B j k=1)(cb:∀i k,C i k=0∨C i k=1)(tri:∀i j k,A i j*C i k*B j k=0):
 Plan A B C (t*((Fintype.card I:ℚ)+(Fintype.card J:ℚ)+(Fintype.card K:ℚ))^2):=by
 let a:ℚ:=Fintype.card I;let b:ℚ:=Fintype.card J;let c:ℚ:=Fintype.card K;let n:=a+b+c
 have a0:0≤ a:=by positivity
 have b0:0≤ b:=by positivity
 have c0:0≤ c:=by positivity
 have ab0:b≤ a:=by unfold a b;exact_mod_cast abSize
 have bc0:c≤ b:=by unfold b c;exact_mod_cast bcSize
 change Plan A B C (t*n^2)
 by_cases ah:n/2≤ a
 · refine ⟨fun _=>1,fun _=>0,fun _=>0,by simp,by simp,by simp,?_,?_⟩
   · simpa only[sum_const,card_univ,nsmul_eq_mul,mul_one,mul_zero,add_zero]using ah
   · rw[billRightZero,billLeftZero,billRightZero,zero_add,zero_add];unfold t;positivity
 have ap:0< a:=by by_contra! h;linarith
 have bp:0< b:=by by_contra! h;unfold n at ah;linarith
 have cp:0< c:=by by_contra! h;unfold n at ah;linarith
 have np:0< n:=by unfold n;positivity
 have p0:0≤ p:= (densitySum A p ar ab ap bp).1
 have q0:0≤ q:= (densitySum C q cr cb ap cp).1
 have r0:0≤ r:=by
  have h:0≤∑j,∑k,B j k:=sum_nonneg (fun j _=> sum_nonneg (fun k _=>(bitBox _ (bb _ _)).1))
  rw[br]at h
  exact nonneg_of_mul_nonneg_right h (mul_pos bp cp)
 have acap:0≤ n/2-a:=by linarith
 have acapB:n/2-a≤ b:=by unfold n;linarith
 have acapC:n/2-a≤ c:=by unfold n;linarith
 have bcap:0≤ n/2-b:=by linarith
 have bcapC:n/2-b≤ c:=by linarith
 have pbox:0≤(n/2-a)/b∧(n/2-a)/b≤1:=⟨div_nonneg acap bp.le,(div_le_iff₀ bp).2 (by linarith)⟩
 have qbox:0≤(n/2-a)/c∧(n/2-a)/c≤1:=⟨div_nonneg acap cp.le,(div_le_iff₀ cp).2 (by linarith)⟩
 have rbox:0≤(n/2-b)/c∧(n/2-b)/c≤1:=⟨div_nonneg bcap cp.le,(div_le_iff₀ cp).2 (by linarith)⟩
 by_cases ph:p*a*(n/2-a)≤ t*n^2
 · refine ⟨fun _=>1,fun _=>(n/2-a)/b,fun _=>0,by simp,fun _=> pbox,by simp,?_,?_⟩
   · simp only[sum_const,card_univ,nsmul_eq_mul,mul_one,mul_zero,add_zero]
     change n/2≤ a+b*((n/2-a)/b)
     rw[mul_comm b,div_mul_cancel₀ _ bp.ne'];linarith
   · rw[billRightZero B,billRightZero C,add_zero,add_zero,billConst A p 1 _ ar]
     have h:a*b*p*1*((n/2-a)/b)=p*a*(n/2-a):=by field_simp[bp.ne']
     change a*b*p*1*((n/2-a)/b)≤ t*n^2;rw[h];exact ph
 by_cases qh:q*a*(n/2-a)≤ t*n^2
 · refine ⟨fun _=>1,fun _=>0,fun _=>(n/2-a)/c,by simp,by simp,fun _=> qbox,?_,?_⟩
   · simp only[sum_const,card_univ,nsmul_eq_mul,mul_one,mul_zero,add_zero]
     change n/2≤ a+c*((n/2-a)/c)
     rw[mul_comm c,div_mul_cancel₀ _ cp.ne'];linarith
   · rw[billRightZero A,billLeftZero B,zero_add,zero_add,billConst C q 1 _ cr]
     change a*c*q*1*((n/2-a)/c)≤ t*n^2
     have h:a*c*q*1*((n/2-a)/c)=q*a*(n/2-a):=by field_simp[cp.ne']
     rw[h];exact qh
 by_cases rh:r*b*(n/2-b)≤ t*n^2
 · refine ⟨fun _=>0,fun _=>1,fun _=>(n/2-b)/c,by simp,by simp,fun _=> rbox,?_,?_⟩
   · simp only[sum_const,card_univ,nsmul_eq_mul,mul_one,mul_zero,zero_add]
     change n/2≤ b+c*((n/2-b)/c)
     rw[mul_comm c,div_mul_cancel₀ _ cp.ne'];linarith
   · rw[billLeftZero A,billLeftZero C,zero_add,add_zero,billAggregate B r 1 _ br]
     change b*c*r*1*((n/2-b)/c)≤ t*n^2
     have h:b*c*r*1*((n/2-b)/c)=r*b*(n/2-b):=by field_simp[cp.ne']
     rw[h];exact rh
 have B0:0< t*n^2:=by unfold t;positivity
 have pp:0< p:=by by_contra! hp;have z: p=0:=le_antisymm hp p0;rw[z,zero_mul,zero_mul]at ph;linarith
 have qp:0< q:=by by_contra! hq;have z:q=0:=le_antisymm hq q0;rw[z,zero_mul,zero_mul]at qh;linarith
 have rp:0< r:=by by_contra! hr;have z:r=0:=le_antisymm hr r0;rw[z,zero_mul,zero_mul]at rh;linarith
 obtain ⟨pq,rr⟩:=capChannels A B C p q r ap bp cp pp qp rp ar ac br cr cc ab bb cb tri
 let a1:=a/n;let b1:=b/n;let c1:=c/n
 have an:a1*n=a:=div_mul_cancel₀ _ np.ne'
 have bn:b1*n=b:=div_mul_cancel₀ _ np.ne'
 have cn:c1*n=c:=div_mul_cancel₀ _ np.ne'
 have t1:a1+b1+c1=1:=by unfold a1 b1 c1;rw[←add_div,←add_div];change n/n=1;rw[div_self np.ne']
 have ab1:b1≤ a1:=div_le_div_of_nonneg_right ab0 np.le
 have bc1:c1≤ b1:=div_le_div_of_nonneg_right bc0 np.le
 have cp1:0< c1:=div_pos cp np
 have ah1:a1<1/2:=(div_lt_iff₀ np).2 (by linarith)
 have ph1:t< p*a1*(1/2-a1):=by
  apply lt_of_mul_lt_mul_right (a:=n^2) _ (sq_nonneg n)
  have e:p*a1*(1/2-a1)*n^2=p*a*(n/2-a):=by rw[←an];ring
  rw[e];exact lt_of_not_ge ph
 have qh1:t< q*a1*(1/2-a1):=by
  apply lt_of_mul_lt_mul_right (a:=n^2) _ (sq_nonneg n)
  have e:q*a1*(1/2-a1)*n^2=q*a*(n/2-a):=by rw[←an];ring
  rw[e];exact lt_of_not_ge qh
 have rh1:t< r*b1*(1/2-b1):=by
  apply lt_of_mul_lt_mul_right (a:=n^2) _ (sq_nonneg n)
  have e:r*b1*(1/2-b1)*n^2=r*b*(n/2-b):=by rw[←bn];ring
  rw[e];exact lt_of_not_ge rh
 obtain ⟨d1p,S1p,m1,normal,cap⟩:=BiregularScalarBound30.bound hF hG a1 b1 c1 p q r ab1 bc1 cp1 t1 ah1 p0 q0 r0 rr pq ph1 qh1 rh1
 let d:=b*p+c*q;let S:=b*p^2+c*q^2
 let d1:=b1*p+c1*q;let S1:=b1*p^2+c1*q^2
 have dE:d1*n=d:=by unfold d1 d;rw[←bn,←cn];ring
 have SE:S1*n=S:=by unfold S1 S;rw[←bn,←cn];ring
 have d0:0< d:=by rw[←dE];exact mul_pos d1p np
 have S0:0< S:=by rw[←SE];exact mul_pos S1p np
 have m0:n/2≤ a+d:=by have z:=mul_le_mul_of_nonneg_right m1 np.le;rw[add_mul,an,dE]at z;linarith
 have nB:S*(n/2-d)-(a+d-n/2)*(4*b*c*p^2*q^2/S)*(r/(1-r))≤ t*n^2:=by
  have e:S*(n/2-d)-(a+d-n/2)*(4*b*c*p^2*q^2/S)*(r/(1-r))=normalPrice a1 b1 c1 p q r*n^2:=by
   rw[←an,←bn,←cn,←dE,←SE]
   unfold normalPrice;change _=(S1*(1/2-d1)-(a1+d1-1/2)*(4*b1*c1*p^2*q^2/S1)*(r/(1-r)))*n^2
   field_simp[np.ne',(show 0< S1 from S1p).ne',(show 0<1-r by linarith).ne']
  rw[e];exact mul_le_mul_of_nonneg_right normal (sq_nonneg n)
 have cB:a*S-a*(S^2+4*b*c*p^2*q^2*(r/(1-r)))/d≤ t*n^2:=by
  have e:a*S-a*(S^2+4*b*c*p^2*q^2*(r/(1-r)))/d=capPrice a1 b1 c1 p q r*n^2:=by
   rw[←an,←bn,←cn,←dE,←SE]
   unfold capPrice;change _=(a1*S1-a1*(S1^2+4*b1*c1*p^2*q^2*(r/(1-r)))/d1)*n^2
   field_simp[np.ne',(show 0< d1 from d1p).ne',(show 0<1-r by linarith).ne']
  rw[e];exact mul_le_mul_of_nonneg_right cap (sq_nonneg n)
 exact momentPlan A B C p q r _ ar ac br cr cc ab bb cb tri ap bp cp rr d0 S0 (by simpa only[n,a,b,c,d,add_assoc]using m0) nB cB
end BiregularAllPlan30
namespace BalancedPentagonCoreRound29
open Finset SimpleGraph
open scoped Classical
section Count
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- Twice the number of edges of the induced graph on S is the sum of degrees inside S.
omit [Fintype V] [DecidableEq V] in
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

end BalancedPentagonCoreRound29

namespace BiregularGraph30
open Finset SimpleGraph BiregularMoment30 BiregularPlan30 BiregularScalarBridge30
open scoped Classical
noncomputable section

private abbrev Role (i j k:ℕ):Type:=Fin i ⊕ (Fin j ⊕ Fin k)
private def left {i j k:ℕ}(a:Fin i):Role i j k:=Sum.inl a
private def mid {i j k:ℕ}(b:Fin j):Role i j k:=Sum.inr (Sum.inl b)
private def right {i j k:ℕ}(c:Fin k):Role i j k:=Sum.inr (Sum.inr c)
private def EVal {V:Type}(G:SimpleGraph V)(u v:V):ℚ:=if G.Adj u v then 1 else 0
lemma EValBit {V:Type}(G:SimpleGraph V)(u v:V):EVal G u v=0∨EVal G u v=1:=by unfold EVal;split_ifs <;> simp

lemma EValSym {V:Type}(G:SimpleGraph V)(u v:V):EVal G u v=EVal G v u:=by
 unfold EVal
 by_cases h:G.Adj u v
 · simp[h,h.symm]
 · have k:¬G.Adj v u:=fun e=> h e.symm;simp[h,k]

private def Model {V:Type}(H:SimpleGraph V):Prop:=
 ∃ i j k : ℕ, k ≤ j ∧ j ≤ i ∧ ∃ e : Role i j k ≃ V,
 (∀a a':Fin i,¬H.Adj (e (left a)) (e (left a')))∧
 (∀b b':Fin j,¬H.Adj (e (mid b)) (e (mid b')))∧
 (∀c c':Fin k,¬H.Adj (e (right c)) (e (right c')))∧
 ∃p q r:ℚ,
  (∀a:Fin i,∑b:Fin j,EVal H (e (left a)) (e (mid b))=(j:ℚ)*p)∧
  (∀b:Fin j,∑a:Fin i,EVal H (e (left a)) (e (mid b))=(i:ℚ)*p)∧
  (∀a:Fin i,∑c:Fin k,EVal H (e (left a)) (e (right c))=(k:ℚ)*q)∧
  (∀c:Fin k,∑a:Fin i,EVal H (e (left a)) (e (right c))=(i:ℚ)*q)∧
  ((∑b:Fin j,∑c:Fin k,EVal H (e (mid b)) (e (right c)))=(j:ℚ)*(k:ℚ)*r)
-- The entire opposite BC channel is arbitrary. Only its aggregate edge
-- density enters the argument; no row or column regularity is needed there.

private def plan {I J K:Type}(f:I→ℚ)(g:J→ℚ)(h:K→ℚ):I⊕(J⊕K)→ℚ:=Sum.elim f (Sum.elim g h)
private def block {I J K:Type}(A:I→ J→ℚ)(B:J→ K→ℚ)(C:I→ K→ℚ):(I⊕(J⊕K))→(I⊕(J⊕K))→ℚ
 | .inl i,.inr (.inl j)=> A i j
 | .inr (.inl j),.inl i=> A i j
 | .inr (.inl j),.inr (.inr k)=> B j k
 | .inr (.inr k),.inr (.inl j)=> B j k
 | .inl i,.inr (.inr k)=> C i k
 | .inr (.inr k),.inl i=> C i k
 | _,_=>0
lemma blockBill {I J K:Type}[Fintype I][Fintype J][Fintype K](A:I→ J→ℚ)(B:J→ K→ℚ)(C:I→ K→ℚ)(f:I→ℚ)(g:J→ℚ)(h:K→ℚ):
 (∑s:I⊕(J⊕K),∑v:I⊕(J⊕K),block A B C s v*plan f g h s*plan f g h v)=2*(bill A f g+bill B g h+bill C f h):=by
 simp only[Fintype.sum_sum_type,block,plan,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,Finset.sum_add_distrib,zero_add,add_zero]
 rw[transpose A f g,transpose B g h,transpose C f h]
 change _=2*((∑i,∑j,A i j*f i*g j)+(∑j,∑k,B j k*g j*h k)+(∑i,∑k,C i k*f i*h k))
 unfold bill;ring

set_option maxHeartbeats 6000000 in
theorem natural {V:Type}[Fintype V](hF:Fpositive)(hG:Gpositive)(H:SimpleGraph V)(tri:H.CliqueFree 3)(model:Model H):
 ∃S:Finset V,S.card=Fintype.card V/2∧10000*(H.induce (S:Set V)).edgeSet.ncard≤199*(Fintype.card V)^2:=by
 classical
 obtain ⟨i,j,k,hkj,hji,e,hi,hj,hk,p,q,r,ar,ac,cr,cc,br⟩:=model
 let A:=fun a:Fin i=> fun b:Fin j=> EVal H (e (left a)) (e (mid b))
 let B:=fun b:Fin j=> fun c:Fin k=> EVal H (e (mid b)) (e (right c))
 let C:=fun a:Fin i=> fun c:Fin k=> EVal H (e (left a)) (e (right c))
 have ab(a b):A a b=0∨A a b=1:=EValBit _ _ _
 have bb(b c):B b c=0∨B b c=1:=EValBit _ _ _
 have cb(a c):C a c=0∨C a c=1:=EValBit _ _ _
 have nt(a:Fin i)(b:Fin j)(c:Fin k):A a b*C a c*B b c=0:=by
  unfold A B C EVal
  split_ifs with h1 h2 h3
  all_goals first | exact (H.isIndepSet_neighborSet_of_triangleFree tri (e (left a)) h1 h2 h3.ne h3).elim | norm_num
 obtain ⟨f,g,h,fb,gb,hb,hm,price⟩:=BiregularAllPlan30.allPlan hF hG A B C p q r (by simpa using hji) (by simpa using hkj)
  (by simpa only[Fintype.card_fin,A]using ar) (by simpa only[Fintype.card_fin,A]using ac) (by simpa only[Fintype.card_fin,B]using br)
  (by simpa only[Fintype.card_fin,C]using cr) (by simpa only[Fintype.card_fin,C]using cc) ab bb cb nt
 let P:=plan f g h
 let x:V→ℚ:=fun v=> P (e.symm v)
 have xeq(s:Role i j k):x (e s)=P s:=by simp[x]
 have pb(s:Role i j k):0≤ P s∧P s≤1:=by rcases s with a|(b|c);exact fb a;exact gb b;exact hb c
 have xb(v:V):0≤ x v∧x v≤1:=pb _
 have n:Fintype.card V=i+j+k:=by rw[←Fintype.card_congr e];simp[Role,add_assoc]
 have nq:(Fintype.card V:ℚ)=(i:ℚ)+j+k:=by exact_mod_cast n
 have s1:(∑v:V,x v)=∑s:Role i j k,P s:=by rw[←Equiv.sum_comp e x];simp only[xeq]
 have sm:(Fintype.card V:ℚ)/2≤∑v,x v:=by rw[s1,nq];simpa only[P,plan,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.card_fin,add_assoc]using hm
 have blockEq(s v:Role i j k):EVal H (e s) (e v)=block A B C s v:=by
  rcases s with a|(b|c) <;> rcases v with a'|(b'|c')
  all_goals first | exact if_neg (hi a a') | exact if_neg (hj b b') | exact if_neg (hk c c') | rfl | exact EValSym H _ _
 have en:(∑v:V,∑w:V,if H.Adj v w then x v*x w else 0)=2*(bill A f g+bill B g h+bill C f h):=by
  have trans(v w:V):(if H.Adj v w then x v*x w else 0)=EVal H v w*x v*x w:=by unfold EVal;split_ifs <;> ring
  simp_rw[trans]
  rw[←Equiv.sum_comp e (fun v=>∑w:V,EVal H v w*x v*x w)]
  calc _ = ∑s:Role i j k,∑v:Role i j k,EVal H (e s) (e v)*x (e s)*x (e v):=by
         apply sum_congr rfl;intro s _;rw[Equiv.sum_comp e (fun w:V=> EVal H (e s) w*x (e s)*x w)]
       _ = _:=by simp_rw[xeq,blockEq];exact blockBill A B C f g h
 have price0:bill A f g+bill B g h+bill C f h≤ t*(Fintype.card V:ℚ)^2:=by rw[nq];simpa only[Fintype.card_fin]using price
 obtain ⟨S,hs,cost⟩:=BalancedPentagonCoreRound29.round_to H x (t*(Fintype.card V:ℚ)^2) (by unfold t;positivity) xb sm (by rw[en];linarith)
 refine ⟨S,hs,?_⟩
 exact_mod_cast (show (10000:ℚ)*(H.induce (S:Set V)).edgeSet.ncard≤199*(Fintype.card V:ℚ)^2 by norm_num[t]at cost;linarith)

lemma induceLe {V:Type}[Fintype V](G:SimpleGraph V)(S:Finset V):(G.induce (S:Set V)).edgeSet.ncard≤ G.edgeSet.ncard:=by
 classical
 have e:=BalancedPentagonCoreRound29.two_mul_induce G S
 have q:(∑v∈S,(S.filter (G.Adj v)).card)≤∑v∈S,G.degree v:=by
  apply sum_le_sum;intro v hv
  rw[←SimpleGraph.card_neighborFinset_eq_degree]
  apply card_le_card;intro w hw
  exact (SimpleGraph.mem_neighborFinset G v w).mpr (mem_filter.mp hw).2
 have r:(∑v∈S,G.degree v)≤∑v:V,G.degree v:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=> Nat.zero_le _)
 have z:=G.sum_degrees_eq_twice_card_edges
 have eq:G.edgeSet.ncard=G.edgeFinset.card:=by rw[SimpleGraph.edgeFinset,Set.ncard_eq_toFinset_card']
 omega
lemma inducedDiff {V:Type}[Fintype V](G H:SimpleGraph V)(S:Finset V):
 (G.induce (S:Set V)).edgeSet.ncard≤(H.induce (S:Set V)).edgeSet.ncard+((G\H).induce (S:Set V)).edgeSet.ncard:=by
 have e:(G\H).induce (S:Set V)=(G.induce (S:Set V))\(H.induce (S:Set V)):=by ext;rfl
 rw[e,SimpleGraph.edgeSet_sdiff,add_comm]
 exact Set.ncard_le_ncard_sdiff_add_ncard _ _

theorem edit {V:Type}[Fintype V](hF:Fpositive)(hG:Gpositive)(G H:SimpleGraph V)(tri:H.CliqueFree 3)(model:Model H)
 (budget:10000*(G\H).edgeSet.ncard≤(Fintype.card V)^2):∃S:Set V,2*S.ncard+1≥ Fintype.card V∧50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 obtain ⟨S,hs,cost⟩:=natural hF hG H tri model
 have m:=inducedDiff G H S
 have t:=induceLe (G\H) S
 exact ⟨(S:Set V),by rw[Set.ncard_coe_finset,hs];omega,by omega⟩
end
end BiregularGraph30
namespace BiregularComplete30
open Finset SimpleGraph

theorem natural {V:Type}[Fintype V](H:SimpleGraph V)(tri:H.CliqueFree 3)(model:BiregularGraph30.Model H):
 ∃S:Finset V,S.card=Fintype.card V/2∧10000*(H.induce (S:Set V)).edgeSet.ncard≤199*(Fintype.card V)^2:=
 BiregularGraph30.natural BiregularPackedData30.fFinal BiregularPackedData30.gFinal H tri model

theorem edit {V:Type}[Fintype V](G H:SimpleGraph V)(tri:H.CliqueFree 3)(model:BiregularGraph30.Model H)
 (budget:10000*(G\H).edgeSet.ncard≤(Fintype.card V)^2):∃S:Set V,2*S.ncard+1≥ Fintype.card V∧50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2:=
 BiregularGraph30.edit BiregularPackedData30.fFinal BiregularPackedData30.gFinal G H tri model budget
end BiregularComplete30
namespace OMA.R_Erdos128_erdos_128_R21
open Finset SimpleGraph

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 → G.Colorable 3 →
 ¬(∃ H : SimpleGraph V, H.CliqueFree 3 ∧ BiregularGraph30.Model H ∧
      10000*(G\H).edgeSet.ncard≤(Fintype.card V)^2) →
 ∃ S : Set V, 2*S.ncard+1≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 → ¬G.Colorable 3 →
 ¬(∃ H : SimpleGraph V, H.CliqueFree 3 ∧ BiregularGraph30.Model H ∧
      10000*(G\H).edgeSet.ncard≤(Fintype.card V)^2) →
 ∃ S : Set V, 2*S.ncard+1≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2

theorem main : H1 → H2 → type_of% @Erdos128.erdos_128 :=by
 classical
 intro three other V _ G bad tri
 by_cases near:∃ H : SimpleGraph V, H.CliqueFree 3 ∧ BiregularGraph30.Model H ∧
      10000*(G\H).edgeSet.ncard≤(Fintype.card V)^2
 · obtain ⟨H,ht,model,bd⟩:=near
   obtain ⟨S,hs,cost⟩:=BiregularComplete30.edit G H ht model bd
   exact (not_lt_of_ge cost) (bad S hs)
 · by_cases col:G.Colorable 3
   · obtain ⟨S,hs,cost⟩:=three V G tri col near
     exact (not_lt_of_ge cost) (bad S hs)
   · obtain ⟨S,hs,cost⟩:=other V G tri col near
     exact (not_lt_of_ge cost) (bad S hs)
end OMA.R_Erdos128_erdos_128_R21
