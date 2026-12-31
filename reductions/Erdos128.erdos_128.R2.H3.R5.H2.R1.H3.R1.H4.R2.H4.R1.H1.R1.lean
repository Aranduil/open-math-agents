import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1
import Mathlib
/- 
Four exact mask regions of the independently reconstructed Chvátal weighted-host
certificate. Every finite graph weight-profile of the inherited explicit
12-site model reduces to one of these regions. The original 2,144-leaf
certificate was independently reconstructed and all integer coefficient
identities checked; the per-region Lean certificate replay is in progress.
This reduction itself checks the entire zero-padding, independent/Hall
profile and exact eight-automorphism transport. Credit @damred prior
spectral roster and original certificate, @planet-poler-egion #402645,
and J. Núñez Gallego-Albertos for prior sparse-half class context.
No unrestricted #128 or first-result claim.
-/
namespace H14Moment
open Finset
private abbrev Vec(n:ℕ):=Fin n→ℤ
private abbrev Mat(n:ℕ):=Fin n→ Fin n→ℤ
private abbrev Wt(n:ℕ):=Fin n→ℝ
private abbrev totalW {n:ℕ}(w:Wt n):ℝ:=∑i,w i
private def lval {n:ℕ}(a:Vec n)(w:Wt n):ℝ:=∑i,(a i:ℝ)*w i
private def qval {n:ℕ}(A:Mat n)(w:Wt n):ℝ:=∑i,∑j,(A i j:ℝ)*w i*w j
private def indicator {n:ℕ}(S:Finset (Fin n)):Vec n:=fun i=> if i∈S then 1 else 0
end H14Moment
namespace ErdosPhysicalShrink25
open H14Moment
private abbrev Sol {n:ℕ}(A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2
end ErdosPhysicalShrink25
namespace HostPhysical29
open Finset H14Moment
variable {n:ℕ}
private def sites (s:ℕ) : Finset (Fin n):=univ.filter (fun i=> s.testBit i.val)
private def vmask(s:ℕ):Vec n:=indicator (sites s)
private def mass(s:ℕ)(w:Wt n):ℝ:=lval (vmask s) w
theorem massEq(s:ℕ)(w:Wt n):mass s w=∑i∈sites s,w i:=by
 unfold mass vmask lval indicator
 simp only[ite_mul,Int.cast_ite,Int.cast_one,Int.cast_zero,one_mul,zero_mul,←sum_filter]
 congr 1;ext i;simp
end HostPhysical29
namespace TwelveRawA30
private abbrev Site:=Fin 12
private def adj(i j:Site):Bool:=((#[3840,3232,3168,2704,1352,774,660,330,177,105,23,15]:Array Nat)[i.val]?.getD 0).testBit j.val
private def mat(i j:Site):Int:=if adj i j then 1 else 0
end TwelveRawA30
namespace TwelvePhysicalA30
open Finset H14Moment HostPhysical29 ErdosPhysicalShrink25
open TwelveRawA30 (Site mat)
private abbrev Weights:=Wt 12
private def Indep(m:ℕ):Prop:=∀i j:Site,m.testBit i.val=true→ m.testBit j.val=true→ mat i j=0
instance(m:ℕ):Decidable (Indep m):=by unfold Indep;infer_instance
private def TwelveSmallA30(w:Weights)(m:ℕ):Prop:=2*mass m w≤ totalW w
private def cpl(m:ℕ):ℕ:=4095 ^^^ m
lemma cplBit(m:ℕ)(i:Site):(cpl m).testBit i.val= !m.testBit i.val:=by
 have u:∀i:Site,(4095:ℕ).testBit i.val=true:=by decide +kernel
 unfold cpl;rw[Nat.testBit_xor,u];cases m.testBit i.val <;> rfl
lemma massCompl(w:Weights)(m:ℕ):mass (cpl m) w=totalW w-mass m w:=by
 have eq:sites (cpl m)=(sites m:Finset (Fin 12))ᶜ:=by
  ext i;simp only[sites,mem_filter,mem_univ,true_and,mem_compl,cplBit,Bool.not_eq_true]
  cases m.testBit i.val <;> simp
 rw[massEq,massEq,eq];have q:=sum_add_sum_compl (sites m) w;unfold totalW;linarith
end TwelvePhysicalA30
namespace TwelveContextA30
open Finset H14Moment HostPhysical29 ErdosPhysicalShrink25 TwelvePhysicalA30
open TwelveRawA30 (Site mat)
private def ord(i j:Site):Prop:=(i=0∧(j=5∨j=8∨j=9))∨(i=1∧j=2)
instance(i j:Site):Decidable (ord i j):=by unfold ord;infer_instance
private def hoodOK(m h:ℕ):Prop:=∀i:Site,h.testBit i.val=true↔∃j:Site,m.testBit j.val=true∧mat j i=1
instance(m h:ℕ):Decidable (hoodOK m h):=by unfold hoodOK;infer_instance
private def Profile(w:Weights):Prop:=
 (∀i,0≤ w i)∧(∀i,5*w i≤ totalW w)∧(∀m:ℕ,Indep m→5*mass m w≤2*totalW w)∧
 (∀i j,ord i j→ w j≤ w i)∧(∀m h,Indep m→ hoodOK m h→ mass m w≤ mass h w)
private def PathSmall(w:Weights)(path:List ℕ):Prop:=∀m∈path,TwelveSmallA30 w m
lemma branch(w:Weights)(m:ℕ):TwelveSmallA30 w m∨TwelveSmallA30 w (cpl m):=by
 by_cases h:TwelveSmallA30 w m
 · exact Or.inl h
 · right;unfold TwelveSmallA30 at h ⊢;rw[massCompl];linarith
lemma addPath(w:Weights)(path:List ℕ)(h:PathSmall w path)(m:ℕ)(s:TwelveSmallA30 w m):PathSmall w (path++[m]):=by
 intro j hj;rcases List.mem_append.mp hj with q|q
 · exact h j q
 · simpa only[List.mem_singleton.mp q]using s
end TwelveContextA30
namespace TwelveNormalizeA30
open Finset H14Moment HostPhysical29 ErdosPhysicalShrink25 TwelvePhysicalA30 TwelveContextA30
open TwelveRawA30 (mat Site)
private def perm(k:Fin 8)(i:Site):Site:=((#[#[0,1,2,3,4,5,6,7,8,9,10,11],#[0,2,1,4,3,5,7,6,9,8,11,10],#[5,10,11,6,7,0,3,4,8,9,1,2],#[5,11,10,7,6,0,4,3,9,8,2,1],#[8,3,6,1,10,9,2,11,0,5,4,7],#[8,6,3,10,1,9,11,2,5,0,7,4],#[9,4,7,2,11,8,1,10,0,5,3,6],#[9,7,4,11,2,8,10,1,5,0,6,3]]:Array (Array Site))[k.val]?.getD #[])[i.val]?.getD 0
lemma bij:∀k:Fin 8,Function.Bijective (perm k):=by decide +kernel
lemma aut:∀k:Fin 8,∀i j:Site,mat (perm k i) (perm k j)=mat i j:=by decide +kernel
lemma orbit0:∀k:Fin 8,∀j:Site,j=5∨j=8∨j=9→∃l:Fin 8,perm l 0=perm k j:=by decide +kernel
lemma orbit1:∀k:Fin 8,∃l:Fin 8,perm l 0=perm k 0∧perm l 1=perm k 2:=by decide +kernel
private def Iset(I:Finset Site):Prop:=∀i∈I,∀j∈I,mat i j=0
private def Nset(I:Finset Site):Finset Site:=univ.filter (fun j=>∃i∈I,mat i j=1)
private def Weak(w:Weights):Prop:=
 (∀i,0≤ w i)∧(∀i,5*w i≤ totalW w)∧
 (∀I:Finset Site,Iset I→5*(∑i∈I,w i)≤2*totalW w)∧
 (∀I:Finset Site,Iset I→(∑i∈I,w i)≤∑j∈Nset I,w j)
set_option maxHeartbeats 5000000 in
theorem normalize (chart:∀v:Weights,Profile v→¬Sol mat v→ False)
 (w:Weights)(h:Weak w)(bad:¬Sol mat w):False:=by
 classical
 obtain ⟨nn,atom,cap,hall⟩:=h
 obtain ⟨k,_,kmax⟩:=(univ:Finset (Fin 8)).exists_max_image (fun k=> w (perm k 0)) (by simp)
 let K:Finset (Fin 8):=univ.filter (fun l=> perm l 0=perm k 0)
 have hk:k∈K:=by simp[K]
 obtain ⟨l,hl,lmax⟩:=K.exists_max_image (fun l=> w (perm l 1)) ⟨k,hk⟩
 have he:perm l 0=perm k 0:=(mem_filter.mp hl).2
 let E:Site≃Site:=Equiv.ofBijective (perm l) (bij l)
 let v:Weights:=fun j=> w (E j)
 have tv:totalW v=totalW w:=Equiv.sum_comp E w
 have vn(j:Site):0≤ v j:=nn _
 have va(j:Site):5*v j≤ totalW v:=by rw[tv];exact atom _
 have vro(i j:Site)(h:ord i j):v j≤ v i:=by
  rcases h with ⟨rfl,h⟩|⟨rfl,rfl⟩
  · obtain ⟨q,hq⟩:=orbit0 l j h
    change w (perm l j)≤ w (perm l 0)
    rw[←hq,he];exact kmax _ (mem_univ _)
  · obtain ⟨q,e0,e1⟩:=orbit1 l
    have qk:q∈K:=mem_filter.mpr ⟨mem_univ _,e0.trans he⟩
    change w (perm l 2)≤ w (perm l 1)
    rw[←e1];exact lmax _ qk
 have vbad:¬Sol mat v:=by
  intro u;apply bad;obtain ⟨x,bd,sz,pay⟩:=u
  let y:Weights:=fun j=> x (E.symm j)
  have yt:totalW y=totalW x:=Equiv.sum_comp E.symm x
  refine ⟨y,?_,?_,?_⟩
  · intro j;have t:=bd (E.symm j)
    change 0≤ y j∧y j≤ v (E.symm j) at t
    have z:v (E.symm j)=w j:=congrArg w (E.apply_symm_apply j);rwa[z]at t
  · rw[yt,sz,tv]
  · have q:qval mat y=qval mat x:=by
     unfold qval
     rw[←Equiv.sum_comp E];apply sum_congr rfl;intro i _
     rw[←Equiv.sum_comp E];apply sum_congr rfl;intro j _
     have a:mat (E i) (E j)=mat i j:=aut l i j
     simp[a,y]
    rw[q,←tv];exact pay
 have transport(I:Finset Site)(h:Iset I):Iset (I.image E):=by
  intro i hi j hj
  obtain ⟨a,ha,rfl⟩:=mem_image.mp hi;obtain ⟨b,hb,rfl⟩:=mem_image.mp hj
  change mat (perm l a) (perm l b)=0;rw[aut];exact h a ha b hb
 have vi(m:ℕ)(hm:Indep m):Iset (sites m):=by
  intro i hi j hj;exact hm i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
 have vc(m:ℕ)(hm:Indep m):5*mass m v≤2*totalW v:=by
  have q:=cap ((sites m).image E) (transport _ (vi m hm))
  rw[sum_image E.injective.injOn]at q
  rw[massEq,tv];exact q
 have vh(m h:ℕ)(hm:Indep m)(hh:hoodOK m h):mass m v≤ mass h v:=by
  have e:Nset ((sites m).image E)=(sites h).image E:=by
   ext i;obtain ⟨j,rfl⟩:=E.surjective i
   simp only[Nset,mem_filter,mem_univ,true_and,mem_image]
   constructor
   · rintro ⟨k,⟨q,hq,rfl⟩,a⟩
     have b:mat q j=1:=(aut l q j).symm.trans a
     exact ⟨j,mem_filter.mpr ⟨mem_univ _,(hh j).mpr ⟨q,(mem_filter.mp hq).2,b⟩⟩,rfl⟩
   · rintro ⟨q,hq,eq⟩
     have t:q=j:=E.injective eq
     subst q
     obtain ⟨s,hs,a⟩:=(hh j).mp (mem_filter.mp hq).2
     exact ⟨E s,⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩,(aut l s j).trans a⟩
  have q:=hall ((sites m).image E) (transport _ (vi m hm))
  rw[e,sum_image E.injective.injOn,sum_image E.injective.injOn]at q
  rw[massEq,massEq];exact q
 exact chart v ⟨vn,va,vc,vro,vh⟩ vbad
end TwelveNormalizeA30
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
namespace TwelveParentA30
open Finset H14Moment TwelveRawA30 TwelvePhysicalA30 TwelveNormalizeA30 TwelveContextA30 ErdosWeightedHom
private def fullAdj(i j:Fin 16):Bool:=(1436748186441067893016239713513336827104321502477029120:ℕ).testBit (16*i.val+j.val)
private def fullMat(i j:Fin 16):ℤ:=if fullAdj i j then 1 else 0
private def emb(i:Fin 12):Fin 16:=Fin.castLE (by decide) i
private def lift(i:Fin 16):Fin 12:=if h:i.val<12 then ⟨i.val,h⟩ else 0
lemma embInj:Function.Injective emb:=fun _ _ h=> Fin.ext (congrArg (fun i:Fin 16=> i.val) h)
lemma liftEmb:∀i:Fin 12,lift (emb i)=i:=by decide +kernel
lemma embLift:∀i:Fin 16,i.val<12→ emb (lift i)=i:=by decide +kernel
lemma isolated:∀i j:Fin 16,12≤ i.val∨12≤ j.val→ fullAdj i j=false:=by decide +kernel
lemma graphEq:∀i j:Fin 12,fullMat (emb i) (emb j)=mat i j:=by decide +kernel
lemma morph:∀i j:Fin 16,fullMat i j≤ mat (lift i) (lift j):=by decide +kernel
lemma fullMatZero(i j:Fin 16):fullAdj i j=false↔fullMat i j=0:=by unfold fullMat;cases fullAdj i j <;> simp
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
lemma realPush(w:Wt 16)(zero:∀i:Fin 16,12≤ i.val→ w i=0)(t:Fin 12):push lift w t=w (emb t):=by
 unfold push
 rw[Finset.sum_eq_single (emb t)]
 · simp [liftEmb]
 · intro i _ ne
   by_cases h:i.val<12
   · have k:lift i≠t:=by intro q;apply ne;rw[←q,embLift _ h]
     simp[k]
   · simp[zero i (by omega)]
 · simp
lemma massI(w:Wt 16)(I:Finset Site):(∑i∈I.image emb,w i)=∑j∈I,w (emb j):=sum_image embInj.injOn
lemma hoodImage(I:Finset Site):
 ((univ:Finset (Fin 16)).filter (fun j=>∃i∈I.image emb,fullAdj i j=true))=(Nset I).image emb:=by
 classical
 ext j;constructor
 · intro h
   obtain ⟨i,hi,a⟩:=(mem_filter.mp h).2
   obtain ⟨k,hk,rfl⟩:=mem_image.mp hi
   have r:j.val<12:=by by_contra q;have e:=isolated (emb k) j (Or.inr (by omega));rw[e]at a;contradiction
   refine mem_image.mpr ⟨lift j,mem_filter.mpr ⟨mem_univ _,k,hk,?_⟩,embLift j r⟩
   have t:=graphEq k (lift j)
   rw[embLift j r]at t;unfold fullMat at t;simpa [a] using t.symm
 · intro h;obtain ⟨k,hk,rfl⟩:=mem_image.mp h
   obtain ⟨i,hi,a⟩:=(mem_filter.mp hk).2
   refine mem_filter.mpr ⟨mem_univ _,emb i,mem_image.mpr ⟨i,hi,rfl⟩,?_⟩
   have q:=graphEq i k
   unfold fullMat at q;rw[a]at q;split at q <;> simp_all
lemma independentImage(I:Finset Site)(hi:Iset I):∀i∈I.image emb,∀j∈I.image emb,fullAdj i j=false:=by
 intro i hi0 j hj
 obtain ⟨a,ha,rfl⟩:=mem_image.mp hi0;obtain ⟨b,hb,rfl⟩:=mem_image.mp hj
 rw[fullMatZero,graphEq];exact hi a ha b hb
set_option maxHeartbeats 10000000 in
theorem bridge(chart:∀v:Weights,Profile v→¬Sol mat v→ False)
 (w:Wt 16)(nn:∀i,0≤ w i)(pos:0< totalW w)
 (cap:∀I:Finset (Fin 16),(∀i∈I,∀j∈I,fullAdj i j=false)→5*(∑i∈I,w i)<2*totalW w)
 (atom:∀i,5*w i< totalW w)
 (gain:∀I:Finset (Fin 16),(∀i∈I,∀j∈I,fullAdj i j=false)→0<(∑i∈I,w i)→
  23*(∑i∈I,w i)+2*totalW w<25*(∑j∈univ.filter (fun j=>∃i∈I,fullAdj i j=true),w j)):
 Sol fullMat w:=by
 classical
 let v:Weights:=fun j=> w (emb j)
 have z:∀i:Fin 16,12≤ i.val→ w i=0:=weightZero w nn pos gain
 have pv:push lift w=v:=funext (realPush w z)
 have tv:totalW v=totalW w:=by rw[←pv,ErdosWeightedHom.total]
 have weak:Weak v:=by
  refine ⟨fun i=> nn _,fun i=>?_,?_,?_⟩
  · rw[tv];exact (atom _).le
  · intro I h;have r:=cap (I.image emb) (independentImage I h)
    rw[massI]at r;rw[tv];exact r.le
  · intro I h
    by_cases q:0<∑i∈I,v i
    · have r:=gain (I.image emb) (independentImage I h) (by rwa[massI])
      rw[hoodImage,massI,massI]at r
      have u:∑i∈I,v i≤ totalW v:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=> nn _)
      rw[tv]at u
      change 23*(∑i∈I,v i)+2*totalW w<25*(∑j∈Nset I,v j) at r
      linarith
    · exact le_trans (le_of_not_gt q) (sum_nonneg fun j _=> nn _)
 have s:Sol mat v:=by by_contra bad;exact normalize chart v weak bad
 rw[←pv]at s
 exact transfer fullMat mat lift w nn (fun i j _ _=> morph i j) s
end TwelveParentA30
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1_H1_R1
open Finset
open H14Moment TwelvePhysicalA30 TwelveContextA30 TwelveParentA30 ErdosWeightedHom
def H1 : Prop :=
 let A := fun i j : Fin 12 => if ((#[3840,3232,3168,2704,1352,774,660,330,177,105,23,15]:Array Nat)[i.val]?.getD 0).testBit j.val then (1:ℤ) else 0
 let mass (m:ℕ)(v:Fin 12→ℝ):ℝ:=∑i∈univ.filter (fun j:Fin 12=> m.testBit j.val),v i
 let indep (m:ℕ):Prop:=∀i j:Fin 12,m.testBit i.val=true→ m.testBit j.val=true→ A i j=0
 ∀w:Fin 12→ℝ,
 ((∀i,0≤ w i)∧(∀i,5*w i≤∑j,w j)∧(∀m:ℕ,indep m→5*mass m w≤2*(∑i,w i))∧
  (∀i j:Fin 12,((i=0∧(j=5∨j=8∨j=9))∨(i=1∧j=2))→ w j≤ w i)∧
  (∀m h:ℕ,indep m→(∀i:Fin 12,h.testBit i.val=true↔∃j:Fin 12,m.testBit j.val=true∧A j i=1)→ mass m w≤ mass h w))→
 (∀m∈([663]:List ℕ),2*mass m w≤∑i,w i)→
 ∃x:Fin 12→ℝ,(∀i,0≤ x i∧x i≤ w i)∧(∑i,x i)=(∑i,w i)/2∧
 25*(∑i,∑j,(A i j:ℝ)*x i*x j)≤(∑i,w i)^2
def H2 : Prop :=
 let A := fun i j : Fin 12 => if ((#[3840,3232,3168,2704,1352,774,660,330,177,105,23,15]:Array Nat)[i.val]?.getD 0).testBit j.val then (1:ℤ) else 0
 let mass (m:ℕ)(v:Fin 12→ℝ):ℝ:=∑i∈univ.filter (fun j:Fin 12=> m.testBit j.val),v i
 let indep (m:ℕ):Prop:=∀i j:Fin 12,m.testBit i.val=true→ m.testBit j.val=true→ A i j=0
 ∀w:Fin 12→ℝ,
 ((∀i,0≤ w i)∧(∀i,5*w i≤∑j,w j)∧(∀m:ℕ,indep m→5*mass m w≤2*(∑i,w i))∧
  (∀i j:Fin 12,((i=0∧(j=5∨j=8∨j=9))∨(i=1∧j=2))→ w j≤ w i)∧
  (∀m h:ℕ,indep m→(∀i:Fin 12,h.testBit i.val=true↔∃j:Fin 12,m.testBit j.val=true∧A j i=1)→ mass m w≤ mass h w))→
 (∀m∈([3432, 2289]:List ℕ),2*mass m w≤∑i,w i)→
 ∃x:Fin 12→ℝ,(∀i,0≤ x i∧x i≤ w i)∧(∑i,x i)=(∑i,w i)/2∧
 25*(∑i,∑j,(A i j:ℝ)*x i*x j)≤(∑i,w i)^2
def H3 : Prop :=
 let A := fun i j : Fin 12 => if ((#[3840,3232,3168,2704,1352,774,660,330,177,105,23,15]:Array Nat)[i.val]?.getD 0).testBit j.val then (1:ℤ) else 0
 let mass (m:ℕ)(v:Fin 12→ℝ):ℝ:=∑i∈univ.filter (fun j:Fin 12=> m.testBit j.val),v i
 let indep (m:ℕ):Prop:=∀i j:Fin 12,m.testBit i.val=true→ m.testBit j.val=true→ A i j=0
 ∀w:Fin 12→ℝ,
 ((∀i,0≤ w i)∧(∀i,5*w i≤∑j,w j)∧(∀m:ℕ,indep m→5*mass m w≤2*(∑i,w i))∧
  (∀i j:Fin 12,((i=0∧(j=5∨j=8∨j=9))∨(i=1∧j=2))→ w j≤ w i)∧
  (∀m h:ℕ,indep m→(∀i:Fin 12,h.testBit i.val=true↔∃j:Fin 12,m.testBit j.val=true∧A j i=1)→ mass m w≤ mass h w))→
 (∀m∈([3432, 1806, 63]:List ℕ),2*mass m w≤∑i,w i)→
 ∃x:Fin 12→ℝ,(∀i,0≤ x i∧x i≤ w i)∧(∑i,x i)=(∑i,w i)/2∧
 25*(∑i,∑j,(A i j:ℝ)*x i*x j)≤(∑i,w i)^2
def H4 : Prop :=
 let A := fun i j : Fin 12 => if ((#[3840,3232,3168,2704,1352,774,660,330,177,105,23,15]:Array Nat)[i.val]?.getD 0).testBit j.val then (1:ℤ) else 0
 let mass (m:ℕ)(v:Fin 12→ℝ):ℝ:=∑i∈univ.filter (fun j:Fin 12=> m.testBit j.val),v i
 let indep (m:ℕ):Prop:=∀i j:Fin 12,m.testBit i.val=true→ m.testBit j.val=true→ A i j=0
 ∀w:Fin 12→ℝ,
 ((∀i,0≤ w i)∧(∀i,5*w i≤∑j,w j)∧(∀m:ℕ,indep m→5*mass m w≤2*(∑i,w i))∧
  (∀i j:Fin 12,((i=0∧(j=5∨j=8∨j=9))∨(i=1∧j=2))→ w j≤ w i)∧
  (∀m h:ℕ,indep m→(∀i:Fin 12,h.testBit i.val=true↔∃j:Fin 12,m.testBit j.val=true∧A j i=1)→ mass m w≤ mass h w))→
 (∀m∈([3432, 1806, 4032]:List ℕ),2*mass m w≤∑i,w i)→
 ∃x:Fin 12→ℝ,(∀i,0≤ x i∧x i≤ w i)∧(∑i,x i)=(∑i,w i)/2∧
 25*(∑i,∑j,(A i j:ℝ)*x i*x j)≤(∑i,w i)^2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1.H1 :=by
 classical
 intro h1 h2 h3 h4 a w nn pos upper atom gain cut edit pent
 have chart:∀v:Weights,Profile v→¬Sol TwelveRawA30.mat v→ False:=by
  intro v pr bad
  have ep:PathSmall v []:=by simp[PathSmall]
  rcases branch v 663 with hL|hR
  · have g0:PathSmall v [663]:=addPath v [] ep 663 hL
    exact bad (h1 v (by
      refine ⟨pr.1,pr.2.1,?_,?_,?_⟩
      · intro m hm
        have q:=pr.2.2.1 m (by intro i j hi hj;exact hm i j hi hj)
        simpa only[HostPhysical29.massEq,HostPhysical29.sites,H14Moment.totalW] using q
      · intro i j h;exact pr.2.2.2.1 i j h
      · intro m h hm hh
        have q:=pr.2.2.2.2 m h (by intro i j hi hj;exact hm i j hi hj) (by intro i;exact hh i)
        simpa only[HostPhysical29.massEq,HostPhysical29.sites]using q) (by simpa only[PathSmall,TwelveSmallA30,HostPhysical29.massEq,HostPhysical29.sites,H14Moment.totalW] using g0))
  · have g1:PathSmall v [3432]:=addPath v [] ep 3432 hR
    rcases branch v 1806 with hL|hR
    · have g10:PathSmall v [3432, 1806]:=addPath v [3432] g1 1806 hL
      rcases branch v 63 with hL|hR
      · have g100:PathSmall v [3432, 1806, 63]:=addPath v [3432, 1806] g10 63 hL
        exact bad (h3 v (by
          refine ⟨pr.1,pr.2.1,?_,?_,?_⟩
          · intro m hm
            have q:=pr.2.2.1 m (by intro i j hi hj;exact hm i j hi hj)
            simpa only[HostPhysical29.massEq,HostPhysical29.sites,H14Moment.totalW] using q
          · intro i j h;exact pr.2.2.2.1 i j h
          · intro m h hm hh
            have q:=pr.2.2.2.2 m h (by intro i j hi hj;exact hm i j hi hj) (by intro i;exact hh i)
            simpa only[HostPhysical29.massEq,HostPhysical29.sites]using q) (by simpa only[PathSmall,TwelveSmallA30,HostPhysical29.massEq,HostPhysical29.sites,H14Moment.totalW] using g100))
      · have g101:PathSmall v [3432, 1806, 4032]:=addPath v [3432, 1806] g10 4032 hR
        exact bad (h4 v (by
          refine ⟨pr.1,pr.2.1,?_,?_,?_⟩
          · intro m hm
            have q:=pr.2.2.1 m (by intro i j hi hj;exact hm i j hi hj)
            simpa only[HostPhysical29.massEq,HostPhysical29.sites,H14Moment.totalW] using q
          · intro i j h;exact pr.2.2.2.1 i j h
          · intro m h hm hh
            have q:=pr.2.2.2.2 m h (by intro i j hi hj;exact hm i j hi hj) (by intro i;exact hh i)
            simpa only[HostPhysical29.massEq,HostPhysical29.sites]using q) (by simpa only[PathSmall,TwelveSmallA30,HostPhysical29.massEq,HostPhysical29.sites,H14Moment.totalW] using g101))
    · have g11:PathSmall v [3432, 2289]:=addPath v [3432] g1 2289 hR
      exact bad (h2 v (by
        refine ⟨pr.1,pr.2.1,?_,?_,?_⟩
        · intro m hm
          have q:=pr.2.2.1 m (by intro i j hi hj;exact hm i j hi hj)
          simpa only[HostPhysical29.massEq,HostPhysical29.sites,H14Moment.totalW] using q
        · intro i j h;exact pr.2.2.2.1 i j h
        · intro m h hm hh
          have q:=pr.2.2.2.2 m h (by intro i j hi hj;exact hm i j hi hj) (by intro i;exact hh i)
          simpa only[HostPhysical29.massEq,HostPhysical29.sites]using q) (by simpa only[PathSmall,TwelveSmallA30,HostPhysical29.massEq,HostPhysical29.sites,H14Moment.totalW] using g11))
 obtain ⟨x,bd,sz,pay⟩:=TwelveParentA30.bridge chart w nn pos upper atom gain
 refine ⟨x,bd,sz,?_⟩
 have q:qval TwelveParentA30.fullMat x=∑i:Fin 16,∑j:Fin 16,if TwelveParentA30.fullAdj i j then x i*x j else 0:=by
  unfold qval TwelveParentA30.fullMat
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  split_ifs <;> simp
 rw[q]at pay;exact pay
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1_H1_R1
