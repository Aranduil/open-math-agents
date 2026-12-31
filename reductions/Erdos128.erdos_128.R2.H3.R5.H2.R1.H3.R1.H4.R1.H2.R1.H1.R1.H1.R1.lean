import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
import Mathlib
/-!
# Three exact initial mask regions of the Ramsey13 atlas
The affine automorphism group transports every normalized weak-Hall
counterexample into the order w0≥ all, w1≥ other neighbours of 0.
The 651-leaf exact original chart is cut along its first two masks,
leaving three independent real-weight chamber statements. No new axiom,
large proof-size assumption, genericity or pending batch dependencies.
Credit the original @damred 651-leaf Ramsey13 certificate and prior
merged @planet-poler-egion #402645; this is a class proof, not full #128.
-/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
open Finset
def H1 : Prop := let A := fun i j:Fin 13=>((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]:Array ℕ)[i.val]?.getD 0).testBit j.val
let mass (m:ℕ)(v:Fin 13→ℝ):ℝ:=∑i∈univ.filter (fun i=> m.testBit i.val=true),v i
∀w:Fin 13→ℝ, (∀i,0≤ w i)→(∑i,w i)=1→
 (∀i,5*w i≤1)→
 (∀I:Finset (Fin 13),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)≤2)→
 (∀i:Fin 13,w i≤∑j∈univ.filter (fun j=> A i j=true),w j)→
 (∀i,w i≤ w 0)→(∀i:Fin 13,i=1∨i=5∨i=8∨i=12→ w i≤ w 1)→
 (∀m∈( [2482,1241]:List ℕ),2*mass m w≤1)→
 ∃x:Fin 13→ℝ,(∀i,0≤ x i∧x i≤ w i)∧(∑i,x i)=1/2∧25*(∑i,∑j,if A i j then x i*x j else 0)≤1
def H2 : Prop := let A := fun i j:Fin 13=>((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]:Array ℕ)[i.val]?.getD 0).testBit j.val
let mass (m:ℕ)(v:Fin 13→ℝ):ℝ:=∑i∈univ.filter (fun i=> m.testBit i.val=true),v i
∀w:Fin 13→ℝ, (∀i,0≤ w i)→(∑i,w i)=1→
 (∀i,5*w i≤1)→
 (∀I:Finset (Fin 13),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)≤2)→
 (∀i:Fin 13,w i≤∑j∈univ.filter (fun j=> A i j=true),w j)→
 (∀i,w i≤ w 0)→(∀i:Fin 13,i=1∨i=5∨i=8∨i=12→ w i≤ w 1)→
 (∀m∈( [2482,6950]:List ℕ),2*mass m w≤1)→
 ∃x:Fin 13→ℝ,(∀i,0≤ x i∧x i≤ w i)∧(∑i,x i)=1/2∧25*(∑i,∑j,if A i j then x i*x j else 0)≤1
def H3 : Prop := let A := fun i j:Fin 13=>((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]:Array ℕ)[i.val]?.getD 0).testBit j.val
let mass (m:ℕ)(v:Fin 13→ℝ):ℝ:=∑i∈univ.filter (fun i=> m.testBit i.val=true),v i
∀w:Fin 13→ℝ, (∀i,0≤ w i)→(∑i,w i)=1→
 (∀i,5*w i≤1)→
 (∀I:Finset (Fin 13),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)≤2)→
 (∀i:Fin 13,w i≤∑j∈univ.filter (fun j=> A i j=true),w j)→
 (∀i,w i≤ w 0)→(∀i:Fin 13,i=1∨i=5∨i=8∨i=12→ w i≤ w 1)→
 (∀m∈( [5709]:List ℕ),2*mass m w≤1)→
 ∃x:Fin 13→ℝ,(∀i,0≤ x i∧x i≤ w i)∧(∑i,x i)=1/2∧25*(∑i,∑j,if A i j then x i*x j else 0)≤1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1:=by
 classical
 intro h1 h2 h3 w nn wt atom cap hall
 let A:=fun i j:Fin 13=>((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]:Array ℕ)[i.val]?.getD 0).testBit j.val
 let hood:=fun i:Fin 13=>(#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]:Array ℕ)[i.val]?.getD 0
 let mass (m:ℕ)(v:Fin 13→ℝ):ℝ:=∑i∈univ.filter (fun i=> m.testBit i.val=true),v i
 let Sol(v:Fin 13→ℝ):Prop:=∃x:Fin 13→ℝ,(∀i,0≤ x i∧x i≤ v i)∧(∑i,x i)=(∑i,v i)/2∧25*(∑i,∑j,if A i j then x i*x j else 0)≤(∑i,v i)^2
 by_contra no
 have bad:¬Sol w:=by
  intro h;obtain ⟨x,bd,sz,pay⟩:=h;apply no
  rw[wt]at sz pay;exact ⟨x,bd,sz,by simpa only[one_pow]using pay⟩
 let multiplier(k:Fin 4):(Fin 13):=((#[1,5,8,12]:Array (Fin 13))[k.val]?).getD 0
 let aff(c:(Fin 13))(k:Fin 4)(i:(Fin 13)):(Fin 13):=c+multiplier k*i
 have bij:∀c:(Fin 13),∀k:Fin 4,Function.Bijective (aff c k):=by decide +kernel
 have aut:∀c:(Fin 13),∀k:Fin 4,∀i j:(Fin 13),A (aff c k i) (aff c k j)=A i j:=by decide +kernel
 have first:∀c:(Fin 13),∀k:Fin 4,aff c k 0=c:=by decide +kernel
 have second:∀c:(Fin 13),∀k:Fin 4,aff c k 1=c+multiplier k:=by decide +kernel
 have compose:∀k:Fin 4,∀i:(Fin 13),i=1∨i=5∨i=8∨i=12→∃j:Fin 4,multiplier k*i=multiplier j:=by decide +kernel
 obtain ⟨c,_,cmax⟩:=(univ:Finset (Fin 13)).exists_max_image w (by simp)
 obtain ⟨k,_,kmax⟩:=(univ:Finset (Fin 4)).exists_max_image (fun k=> w (c+multiplier k)) (by simp)
 let E:(Fin 13)≃(Fin 13):=Equiv.ofBijective (aff c k) (bij c k)
 let v:(Fin 13→ℝ):=fun j=> w (E j)
 have tv:(∑j,v j)=∑j,w j:=Equiv.sum_comp E w
 have vn(j:(Fin 13)):0≤ v j:=nn _
 have vbad:¬Sol v:=by
  intro h;apply bad
  obtain ⟨x,bd,sz,pay⟩:=h
  let y:(Fin 13)→ℝ:=fun j=> x (E.symm j)
  have yt:(∑j,y j)=∑j,x j:=Equiv.sum_comp E.symm x
  refine ⟨y,?_,?_,?_⟩
  · intro j;have h:=bd (E.symm j);change 0≤ y j∧y j≤ v (E.symm j) at h
    have t:v (E.symm j)=w j:=congrArg w (E.apply_symm_apply j)
    rwa[t]at h
  · rw[yt,sz,tv]
  · have en:(∑j:(Fin 13),∑l:(Fin 13),if A j l then y j*y l else 0)=∑j:(Fin 13),∑l:(Fin 13),if A j l then x j*x l else 0:=by
     rw[←Equiv.sum_comp E (fun j:(Fin 13)=>∑l:(Fin 13),if A j l then y j*y l else 0)]
     apply sum_congr rfl;intro j _
     rw[←Equiv.sum_comp E (fun l:(Fin 13)=> if A (E j) l then y (E j)*y l else 0)]
     apply sum_congr rfl;intro l _
     have h:A (E j) (E l)=A j l:=aut c k j l
     simp[h,y]
    change 25*(∑j:(Fin 13),∑l:(Fin 13),if A j l then y j*y l else 0)≤(∑j,w j)^2
    rw[en,←tv];exact pay
 have vc(I:Finset (Fin 13))(hm:∀i∈I,∀j∈I,A i j=false):5*(∑i∈I,v i)≤2:=by
  let J:=I.image E
  have ji:∀j∈J,∀l∈J,A j l=false:=by
   intro j hj l hl;obtain ⟨a,ha,rfl⟩:=mem_image.mp hj;obtain ⟨b,hb,rfl⟩:=mem_image.mp hl
   change A (aff c k a) (aff c k b)=false
   rw[aut];exact hm a ha b hb
  have q:=cap J ji
  unfold J at q;rw[sum_image E.injective.injOn]at q;exact q
 have va(j:(Fin 13)):5*v j≤1:=atom _
 have v0(j:(Fin 13)):v j≤ v 0:=by
  change w (E j)≤ w (aff c k 0);rw[first];exact cmax _ (mem_univ _)
 have v1(j:(Fin 13))(h:j=1∨j=5∨j=8∨j=12):v j≤ v 1:=by
  obtain ⟨l,e⟩:=compose k j h
  change w (aff c k j)≤ w (aff c k 1)
  rw[second];unfold aff;rw[e];exact kmax _ (mem_univ _)
 have vh(i:(Fin 13)):v i≤∑j∈univ.filter (fun j=> A i j=true),v j:=by
  change v i≤ mass (hood i) v
  let N:=univ.filter (fun j:(Fin 13)=>(hood i).testBit j.val=true)
  have eq:N.image E=univ.filter (fun j:(Fin 13)=>(hood (E i)).testBit j.val=true):=by
   ext j;obtain ⟨l,rfl⟩:=E.surjective j
   simp only[mem_image,mem_filter,mem_univ,true_and]
   have a:A (E i) (E l)=A i l:=aut c k i l
   change (hood (E i)).testBit (E l).val=(hood i).testBit l.val at a
   rw[a]
   constructor
   · rintro ⟨x,hx,he⟩;rw[←E.injective he];exact (mem_filter.mp hx).2
   · exact fun h=>⟨l,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

  have q:=hall (E i)
  change w (E i)≤ mass (hood (E i)) w at q
  unfold mass at q;rw[←eq]at q
  rw[sum_image E.injective.injOn]at q;exact q
 have vtot:(∑i,v i)=1:=tv.trans wt
 have compBit(m:ℕ)(i:Fin 13):(8191^^^m).testBit i.val= !m.testBit i.val:=by
  have u:∀i:Fin 13,(8191:ℕ).testBit i.val=true:=by decide +kernel
  rw[Nat.testBit_xor,u];cases m.testBit i.val <;> rfl
 have massCompl(m:ℕ):mass (8191^^^m) v=1-mass m v:=by
  have eq:univ.filter (fun i:Fin 13=>(8191^^^m).testBit i.val=true)=(univ.filter fun i:Fin 13=> m.testBit i.val=true)ᶜ:=by
   ext i;simp only[mem_filter,mem_univ,true_and,mem_compl,compBit,Bool.not_eq_true]
   cases m.testBit i.val <;> simp
  unfold mass;rw[eq];have q:=sum_add_sum_compl (univ.filter fun i:Fin 13=> m.testBit i.val=true) v;rw[vtot]at q;linarith
 have branch(m:ℕ):2*mass m v≤1∨2*mass (8191^^^m) v≤1:=by
  by_cases h:2*mass m v≤1
  · exact Or.inl h
  · right;rw[massCompl];linarith
 have endp: (∃x:Fin 13→ℝ,(∀i,0≤ x i∧x i≤ v i)∧(∑i,x i)=1/2∧25*(∑i,∑j,if A i j then x i*x j else 0)≤1)→ False:=by
  rintro ⟨x,bd,sz,pay⟩;apply vbad
  rw[←vtot]at sz
  refine ⟨x,bd,sz,?_⟩;simpa only[vtot,one_pow]using pay
 rcases branch 2482 with h0|h1'
 · rcases branch 1241 with h00|h01
   · apply endp (h1 v vn vtot va vc vh v0 v1 _)
     intro m hm;simp at hm;rcases hm with rfl|rfl
     · exact h0
     · exact h00
   · apply endp (h2 v vn vtot va vc vh v0 v1 _)
     intro m hm;simp at hm;rcases hm with rfl|rfl
     · exact h0
     · exact h01
 · apply endp (h3 v vn vtot va vc vh v0 v1 _)
   intro j hj;have e:j=5709:=List.mem_singleton.mp hj;rw[e];exact h1'
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
