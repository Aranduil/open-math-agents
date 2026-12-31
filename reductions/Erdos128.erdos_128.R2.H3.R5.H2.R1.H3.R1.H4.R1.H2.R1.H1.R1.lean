import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib
/-!
# Reduce the Ramsey13 branch to its genuine weak-Hall normalized atlas

This reduction proves a stronger all-weight route than the parent H1.
A minimum-positive-support bad weighting has weak singleton Hall even
with zero weights: restrict to the antineighbourhood, normalize and use a
sparse half of smaller support, then add the singleton. H2 isolates the
real-weight Razborov independent-set cap, already independently checked.
H3 excludes a heavy atom after weak Hall and the independent cap; an exact
14-term certificate has been independently checked. H1 is the normalized
weak-Hall 651-leaf original Ramsey atlas. The latter uses only nonnegative
rows and actual strict physical half failures; no genericity, no pending
proofs or unverified numerical premises. Credit @damred prior Ramsey13
certificate, @planet-poler-egion #402645, @iskamag's R2 for Razborov's
finite theorem, Núñez Gallego-Albertos for the independent deletion idea.
Not unrestricted Erdős #128 or a first mathematical result claim.
-/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
open Finset

def H1 : Prop := let A := fun i j:Fin 13=>((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]:Array ℕ)[i.val]?.getD 0).testBit j.val
∀w:Fin 13→ℝ, (∀i,0≤ w i)→(∑i,w i)=1→
 (∀i,5*w i≤1)→
 (∀I:Finset (Fin 13),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)≤2)→
 (∀i:Fin 13,w i≤∑j∈univ.filter (fun j=> A i j=true),w j)→
 ∃x:Fin 13→ℝ,(∀i,0≤ x i∧x i≤ w i)∧(∑i,x i)=1/2∧25*(∑i,∑j,if A i j then x i*x j else 0)≤1
def H2 : Prop := let A := fun i j:Fin 13=>((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]:Array ℕ)[i.val]?.getD 0).testBit j.val
∀w:Fin 13→ℝ, (∀i,0≤ w i)→(∑i,w i)=1→
 (∃I:Finset (Fin 13),(∀i∈I,∀j∈I,A i j=false)∧2<5*(∑i∈I,w i))→
 ∃x:Fin 13→ℝ,(∀i,0≤ x i∧x i≤ w i)∧(∑i,x i)=1/2∧25*(∑i,∑j,if A i j then x i*x j else 0)≤1
def H3 : Prop := let A := fun i j:Fin 13=>((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]:Array ℕ)[i.val]?.getD 0).testBit j.val
∀w:Fin 13→ℝ, (∀i,0≤ w i)→(∑i,w i)=1→
 (∀I:Finset (Fin 13),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)≤2)→
 (∀i:Fin 13,w i≤∑j∈univ.filter (fun j=> A i j=true),w j)→ (∃i:Fin 13,1<5*w i)→
 ∃x:Fin 13→ℝ,(∀i,0≤ x i∧x i≤ w i)∧(∑i,x i)=1/2∧25*(∑i,∑j,if A i j then x i*x j else 0)≤1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1.H1:=by
 classical
 intro h1 h2 h3 w wcap wt _ _
 let A:=fun i j:Fin 13=>((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]:Array ℕ)[i.val]?.getD 0).testBit j.val
 let hood:=fun i:Fin 13=>(#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]:Array ℕ)[i.val]?.getD 0
 let mass (m:ℕ)(v:Fin 13→ℝ):ℝ:=∑i∈univ.filter (fun i=> m.testBit i.val=true),v i
 let qval(v:Fin 13→ℝ):ℝ:=∑i,∑j,if A i j then v i*v j else 0
 let form(u v:Fin 13→ℝ):ℝ:=∑i,∑j,if A i j then u i*v j else 0
 let Sol(v:Fin 13→ℝ):Prop:=∃x:Fin 13→ℝ,(∀i,0≤ x i∧x i≤ v i)∧(∑i,x i)=(∑i,v i)/2∧25*qval x≤(∑i,v i)^2
 let Bad(v:Fin 13→ℝ):Prop:=(∀i,0≤ v i)∧(∑i,v i)=1∧¬Sol v
 let supp(v:Fin 13→ℝ):Finset (Fin 13):=univ.filter (fun i=>0< v i)
 let CapOK(w:Fin 13→ℝ):Prop:=(∀i,5*w i≤1)∧(∀I:Finset (Fin 13),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)≤2)
 have hoodEq(i j:Fin 13):A i j=(hood i).testBit j.val:=rfl
 have loop:∀i:Fin 13,A i i=false:=by decide +kernel
 have sy:∀i j:Fin 13,A i j=A j i:=by decide +kernel
 have scaleQ(x:Fin 13→ℝ)(k:ℝ):qval (fun j=> k*x j)=k^2*qval x:=by
  unfold qval;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;split <;> ring
 have symForm(u v:Fin 13→ℝ):form u v=form v u:=by
  unfold form;rw[sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw[sy];ring_nf
 have addEnergy(u v:Fin 13→ℝ):qval (fun i=> u i+v i)=qval u+2*form u v+qval v:=by
  have e(i j:Fin 13):(if A i j then (u i+v i)*(u j+v j) else 0)=(if A i j then u i*u j else 0)+(if A i j then u i*v j else 0)+(if A i j then v i*u j else 0)+(if A i j then v i*v j else 0):=by
   by_cases h:A i j=true
   · simp[h];ring
   · simp[h]
  unfold qval; simp_rw[e,sum_add_distrib]
  change qval u+form u v+form v u+qval v=qval u+2*form u v+qval v
  rw[symForm v u];ring
 have weakHall(w:(Fin 13→ℝ))(h:Bad w)(cap:∀i,5*w i≤2)
 (proper:∀z:(Fin 13→ℝ),(∀j,0≤ z j)→(∑j,z j)=1→(supp z).card<(supp w).card→ Sol z)(i:(Fin 13)):w i≤ mass (hood i) w:=by
  classical
  obtain ⟨nn,tot,bad⟩:=h
  let a:=w i
  let N:=univ.filter (fun j:(Fin 13)=> A i j=true)
  let b:=∑j∈N,w j
  have bm:b=mass (hood i) w:=by unfold b N mass;simp_rw[hoodEq]
  by_contra! hle
  have bp:0≤ b:=sum_nonneg (fun j _=> nn j)
  have ba:b< a:=by rw[bm];exact hle
  have ap:0< a:=bp.trans_lt ba
  let R:Finset (Fin 13):=(insert i N)ᶜ
  let c:=∑j∈R,w j
  have ni:i∉N:=by simp[N,loop]
  have abc:a+b+c=1:=by
   have q:=sum_add_sum_compl (insert i N) w;rw[sum_insert ni,tot]at q;exact q
  have cp:0< c:=by have ca:=cap i;change 5*a≤2 at ca;linarith only[abc,ba,ca]
  let k:=1-2*a
  have kn:0≤ k:=by have ca:=cap i;change 5*a≤2 at ca;dsimp only[k];linarith
  have kc:k≤ c:=by dsimp only[k];linarith only[abc,ba]
  have k1:k≤1:=by dsimp only[k];linarith [ap]
  let z:(Fin 13→ℝ):=fun j=> if j∈R then w j/c else 0
  have zn(j:(Fin 13)):0≤ z j:=by by_cases hj:j∈R <;> simp[z,hj,div_nonneg (nn j) cp.le]
  have zt:∑j,z j=1:=by
   have e(j:(Fin 13)):z j=(if j∈R then w j else 0)*c⁻¹:=by by_cases h:j∈R <;> simp[z,h,div_eq_mul_inv]
   simp_rw[e];rw[←sum_mul,←sum_filter]
   have eq:univ.filter (fun j:(Fin 13)=> j∈R)=R:=by ext j;simp
   rw[eq];change c*c⁻¹=1;exact mul_inv_cancel₀ cp.ne'
  have sub:supp z⊆supp w:=by
   intro j hj;have zpos:0< z j:=(mem_filter.mp hj).2
   apply mem_filter.mpr ⟨mem_univ _,?_⟩
   by_cases e:j∈R
   · have q:0< w j/c:=by simpa[z,e]using zpos
     exact (div_pos_iff.mp q).resolve_right (fun k=> not_lt_of_ge cp.le k.2)|>.1
   · simp[z,e]at zpos
  have st:(supp z).card<(supp w).card:=by
   apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩)
   intro eq;have hi:i∈supp w:=mem_filter.mpr ⟨mem_univ _,ap⟩
   rw[←eq]at hi;have p:0< z i:=(mem_filter.mp hi).2
   have e:i∉R:=by simp[R]
   simp[z,e]at p
  obtain ⟨x,bd,xt,px⟩:=proper z zn zt st
  have xm:∑j,x j=1/2:=by rw[xt,zt]
  have xe:(25*qval x)≤1:=by simpa only[qval,zt,one_pow]using px
  let u:(Fin 13→ℝ):=fun j=> if j=i then a else 0
  let y:(Fin 13→ℝ):=fun j=> k*x j
  have un(j:(Fin 13)):0≤ u j:=by unfold u;split <;> positivity [ap]
  have yn(j:(Fin 13)):0≤ y j:=mul_nonneg kn (bd j).1
  have xzero(j:(Fin 13))(hj:j∉R):x j=0:=le_antisymm ((bd j).2.trans_eq (by simp[z,hj])) (bd j).1
  have bx(j:(Fin 13)):u j+y j≤ w j:=by
   by_cases e:j=i
   · subst j
     have ni:i∉R:=by simp[R]
     simp[u,y,a,xzero i ni]
   · have uz:u j=0:=by simp[u,e]
     rw[uz,zero_add];unfold y
     by_cases hj:j∈R
     · have h1:=mul_le_mul_of_nonneg_left (bd j).2 kn
       have zval:z j=w j/c:=by simp[z,hj]
       rw[zval]at h1
       have z1:k*(w j/c)≤ w j:=by
        rw[←mul_div_assoc];apply (div_le_iff₀ cp).mpr;simpa only[mul_comm]using mul_le_mul_of_nonneg_right kc (nn j)
       exact h1.trans z1
     · simp[xzero j hj,nn j]
  have mu:∑j,u j=a:=by simp[u]
  have my:∑j,y j=k/2:=by unfold y;rw[←mul_sum,xm];ring
  have qu:qval u=0:=by
   unfold qval;apply sum_eq_zero;intro j _;apply sum_eq_zero;intro l _
   by_cases hj:j=i <;> by_cases hl:l=i <;> simp [u,hj,hl,loop]
  have cross:form u y=0:=by
   unfold form;apply sum_eq_zero;intro j _;apply sum_eq_zero;intro l _
   by_cases e:j=i
   · subst j;by_cases adj:A i l=true
     · have hn:l∈N:=mem_filter.mpr ⟨mem_univ _,adj⟩
       have hr:l∉R:=by simp[R,hn]
       simp[adj,u,y,xzero l hr]
     · simp[adj]
   · simp [u,e]
  have qy:qval y=k^2*qval x:=scaleQ x k
  have endp:k^2≤1:=by nlinarith only[mul_nonneg (sub_nonneg.mpr k1) (show 0≤1+k by positivity)]
  have pp:=mul_le_mul_of_nonneg_left xe (sq_nonneg k)
  apply bad;refine ⟨fun j=> u j+y j,fun j=>⟨add_nonneg (un j) (yn j),bx j⟩,?_,?_⟩
  · rw[sum_add_distrib,mu,my,tot];dsimp only[k];ring
  · rw[addEnergy,qu,cross,qy,tot];nlinarith only[pp,endp]
 have ic(v:Fin 13→ℝ)(h:Bad v):∀I:Finset (Fin 13),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,v i)≤2:=by
  intro I ind;by_contra! ge
  obtain ⟨x,bd,sz,pay⟩:=h2 v h.1 h.2.1 ⟨I,ind,ge⟩
  apply h.2.2;refine ⟨x,bd,?_,?_⟩
  · rwa[h.2.1]
  · simpa only[qval,h.2.1,one_pow]using pay
 have ac(v:Fin 13→ℝ)(h:Bad v)(ind:∀I:Finset (Fin 13),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,v i)≤2)(hall:∀i,v i≤ mass (hood i) v):∀i,5*v i≤1:=by
  intro i;by_contra! ge
  obtain ⟨x,bd,sz,pay⟩:=h3 v h.1 h.2.1 ind hall ⟨i,ge⟩
  apply h.2.2;refine ⟨x,bd,?_,?_⟩
  · rwa[h.2.1]
  · simpa only[qval,h.2.1,one_pow]using pay
 have chart(v:Fin 13→ℝ)(h:Bad v)(cp:CapOK v)(hall:∀i,v i≤ mass (hood i) v):False:=by
  obtain ⟨x,bd,sz,pay⟩:=h1 v h.1 h.2.1 cp.1 cp.2 hall
  apply h.2.2;refine ⟨x,bd,?_,?_⟩
  · rwa[h.2.1]
  · simpa only[qval,h.2.1,one_pow]using pay
 have full:∀w:Fin 13→ℝ,(∀i,0≤ w i)→(∑i,w i)=1→ Sol w:=by
  intro w nn tot
  by_contra h
  let P(n:ℕ):Prop:=∃v:(Fin 13→ℝ),Bad v∧(supp v).card=n
  have ex:∃n:ℕ,P n:=⟨(supp w).card,w,⟨nn,tot,h⟩,rfl⟩
  obtain ⟨v,hv,sz⟩:=Nat.find_spec ex
  have proper(z:(Fin 13→ℝ))(zn:∀j,0≤ z j)(zt:(∑j,z j)=1)(lt:(supp z).card<(supp v).card):Sol z:=by
   by_contra bad
   have q:Nat.find ex≤(supp z).card:=Nat.find_min' ex ⟨z,⟨zn,zt,bad⟩,rfl⟩
   omega
  have iv:=ic v hv
  have single(i:(Fin 13)):5*v i≤2:=by
   have c:=iv {i} (by
    intro j hj l hl
    have e:j=i:=by simpa using hj
    have f:l=i:=by simpa using hl
    rw[e,f,loop])
   simpa using c
  have hall(i:(Fin 13)):v i≤ mass (hood i) v:=weakHall v hv single proper i
  exact chart v hv ⟨ac v hv iv hall,iv⟩ hall
 obtain ⟨x,bd,sz,pay⟩:=full w (fun i=>(wcap i).1) wt
 refine ⟨x,bd,?_,?_⟩
 · rwa[wt]at sz
 · change 25*qval x≤1
   simpa only[wt,one_pow]using pay

end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
