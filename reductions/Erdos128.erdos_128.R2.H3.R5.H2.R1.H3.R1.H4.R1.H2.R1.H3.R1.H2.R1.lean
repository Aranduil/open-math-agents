import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
import Mathlib
/-!
# H9 interior: exact automorphisms and first exhaustive atlas split
Two verified involutive automorphisms normalize the loads so w₁≤ w₀ and w₃≤ w₂.
The first exact atlas cut then separates the mass of sites 2,3,4,6,8,10,11,12
at half the total. The near-pentagon physical theorem is isolated once rather
than repeatedly inlining it into the numerical subtrees. These are precisely
the hypotheses of the existing complete strict modular H9 atlas, without
assuming any numerical result as an axiom.
Credit @damred for the H9 atlas, @planet-poler-egion for the merged expansion
parent #402645. This is a decomposition, not a proof of unrestricted #128.
-/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
open Finset
def H1 : Prop :=
 let A := fun i j:Fin 13=>((#[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63]:Array ℕ)[i.val]?.getD 0).testBit j.val
 ∀l:Fin 13→ Fin 5,∀w:Fin 13→ℝ,(∀i,0≤ w i)→
 20000*(∑i,∑j,if A i j=true ∧ ¬(l i+1=l j ∨ l j+1=l i) then w i*w j else 0)≤(∑i,w i)^2→
 ∃s:Fin 13→ℝ,(∀i,0≤ s i∧s i≤ w i)∧(∑i,s i)=(∑i,w i)/2∧
 25*(∑i,∑j,if A i j then s i*s j else 0)≤(∑i,w i)^2

def H2 : Prop :=
 (let A := fun i j:Fin 13=>((#[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63]:Array ℕ)[i.val]?.getD 0).testBit j.val
 ∀l:Fin 13→ Fin 5,∀w:Fin 13→ℝ,(∀i,0≤ w i)→
 20000*(∑i,∑j,if A i j=true ∧ ¬(l i+1=l j ∨ l j+1=l i) then w i*w j else 0)≤(∑i,w i)^2→
 ∃s:Fin 13→ℝ,(∀i,0≤ s i∧s i≤ w i)∧(∑i,s i)=(∑i,w i)/2∧
 25*(∑i,∑j,if A i j then s i*s j else 0)≤(∑i,w i)^2) → let A := fun i j:Fin 13=>((#[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63]:Array ℕ)[i.val]?.getD 0).testBit j.val
 ∀w:Fin 13→ℝ,(∀i,0≤ w i)→0<(∑i,w i)→
 (∀i,5*w i≤(∑j,w j))→
 (∀I:Finset (Fin 13),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)≤2*(∑i,w i))→
 (∀i:Fin 13,2*(∑j,w j)≤25*(∑j∈univ.filter (fun j=> A i j=true),w j))→
 (∀I:Finset (Fin 13),I.Nonempty→(∀i∈I,∀j∈I,A i j=false)→
  23*(∑i∈I,w i)+2*(∑i,w i)≤25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),w j))→
 w 1≤ w 0→ w 3≤ w 2→
 (∑i,w i)≤2*(∑i∈univ.filter (fun i=>(7516:ℕ).testBit i.val=true),w i)→
 ∃s:Fin 13→ℝ,(∀i,0≤ s i∧s i≤ w i)∧(∑i,s i)=(∑i,w i)/2∧
 25*(∑i,∑j,if A i j then s i*s j else 0)≤(∑i,w i)^2

def H3 : Prop :=
 (let A := fun i j:Fin 13=>((#[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63]:Array ℕ)[i.val]?.getD 0).testBit j.val
 ∀l:Fin 13→ Fin 5,∀w:Fin 13→ℝ,(∀i,0≤ w i)→
 20000*(∑i,∑j,if A i j=true ∧ ¬(l i+1=l j ∨ l j+1=l i) then w i*w j else 0)≤(∑i,w i)^2→
 ∃s:Fin 13→ℝ,(∀i,0≤ s i∧s i≤ w i)∧(∑i,s i)=(∑i,w i)/2∧
 25*(∑i,∑j,if A i j then s i*s j else 0)≤(∑i,w i)^2) → let A := fun i j:Fin 13=>((#[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63]:Array ℕ)[i.val]?.getD 0).testBit j.val
 ∀w:Fin 13→ℝ,(∀i,0≤ w i)→0<(∑i,w i)→
 (∀i,5*w i≤(∑j,w j))→
 (∀I:Finset (Fin 13),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)≤2*(∑i,w i))→
 (∀i:Fin 13,2*(∑j,w j)≤25*(∑j∈univ.filter (fun j=> A i j=true),w j))→
 (∀I:Finset (Fin 13),I.Nonempty→(∀i∈I,∀j∈I,A i j=false)→
  23*(∑i∈I,w i)+2*(∑i,w i)≤25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),w j))→
 w 1≤ w 0→ w 3≤ w 2→
 2*(∑i∈univ.filter (fun i=>(7516:ℕ).testBit i.val=true),w i)≤(∑i,w i)→
 ∃s:Fin 13→ℝ,(∀i,0≤ s i∧s i≤ w i)∧(∑i,s i)=(∑i,w i)/2∧
 25*(∑i,∑j,if A i j then s i*s j else 0)≤(∑i,w i)^2
namespace WeightedPermutationLemma29
open Finset
variable {m:ℕ}
lemma mapMass (p:Equiv.Perm (Fin m))(I:Finset (Fin m))(w:Fin m→ℝ):
 (∑i∈I,w (p i))=∑j∈I.map p.toEmbedding,w j:=by rw[Finset.sum_map];rfl
lemma mapHood (A:Fin m→ Fin m→ Bool)(p:Equiv.Perm (Fin m))(sym:∀i j,A (p i) (p j)=A i j)(I:Finset (Fin m)):
 (univ.filter (fun j=>∃i∈I,A i j=true)).map p.toEmbedding=univ.filter (fun j=>∃i∈I.map p.toEmbedding,A i j=true):=by
 ext j;constructor
 · intro h
   obtain ⟨v,hv,rfl⟩:=mem_map.mp h
   obtain ⟨i,hi,e⟩:=(mem_filter.mp hv).2
   exact mem_filter.mpr ⟨mem_univ _,p i,mem_map.mpr ⟨i,hi,rfl⟩,(sym i v).trans e⟩
 · intro h
   obtain ⟨i,hi,e⟩:=(mem_filter.mp h).2
   obtain ⟨u,hu,rfl⟩:=mem_map.mp hi
   refine mem_map.mpr ⟨p.symm j,mem_filter.mpr ⟨mem_univ _,u,hu,?_⟩,p.apply_symm_apply j⟩
   rw[←sym,p.apply_symm_apply];exact e
lemma mapIndep (A:Fin m→ Fin m→ Bool)(p:Equiv.Perm (Fin m))(sym:∀i j,A (p i) (p j)=A i j)(I:Finset (Fin m))
 (ind:∀i∈I,∀j∈I,A i j=false):∀i∈I.map p.toEmbedding,∀j∈I.map p.toEmbedding,A i j=false:=by
 intro i hi j hj
 obtain ⟨a,ha,rfl⟩:=mem_map.mp hi
 obtain ⟨b,hb,rfl⟩:=mem_map.mp hj
 exact (sym a b).trans (ind a ha b hb)
set_option maxHeartbeats 15000000 in
lemma permutedProfile (A:Fin m→ Fin m→ Bool)(p:Equiv.Perm (Fin m))(sym:∀i j,A (p i) (p j)=A i j)
 (w:Fin m→ℝ)(nn:∀i,0≤ w i)(pos:0<(∑i,w i))
 (single:∀i,5*w i≤(∑j,w j))
 (indep:∀I:Finset (Fin m),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)≤2*(∑i,w i))
 (degree:∀i,2*(∑j,w j)≤25*(∑j∈univ.filter (fun j=> A i j=true),w j))
 (gain:∀I:Finset (Fin m),I.Nonempty→(∀i∈I,∀j∈I,A i j=false)→
  23*(∑i∈I,w i)+2*(∑i,w i)≤25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),w j)):
 let v:Fin m→ℝ:=fun i=> w (p i)
 (∀i,0≤ v i) ∧ 0<(∑i,v i) ∧ (∀i,5*v i≤(∑j,v j)) ∧
 (∀I:Finset (Fin m),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,v i)≤2*(∑i,v i)) ∧
 (∀i,2*(∑j,v j)≤25*(∑j∈univ.filter (fun j=> A i j=true),v j)) ∧
 (∀I:Finset (Fin m),I.Nonempty→(∀i∈I,∀j∈I,A i j=false)→
  23*(∑i∈I,v i)+2*(∑i,v i)≤25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),v j)):=by
 classical
 intro v
 have sv:(∑i,v i)=∑i,w i:=Equiv.sum_comp p w
 refine ⟨fun i=> nn _,by rwa[sv],?_,?_,?_,?_⟩
 · intro i;rw[sv];exact single (p i)
 · intro I ind;rw[sv,show (∑i∈I,v i)=∑j∈I.map p.toEmbedding,w j from mapMass p I w]
   exact indep _ (mapIndep A p sym I ind)
 · intro i;rw[sv,show (∑j∈univ.filter (fun j=> A i j=true),v j)=∑j∈(univ.filter (fun j=> A i j=true)).map p.toEmbedding,w j from mapMass p _ w]
   have e:univ.filter (fun j=> A i j=true)=univ.filter (fun j=>∃a∈({i}:Finset (Fin m)),A a j=true):=by ext j;simp
   rw[e,mapHood A p sym,Finset.map_singleton]
   simpa using degree (p i)
 · intro I ne ind
   rw[sv,show (∑i∈I,v i)=∑j∈I.map p.toEmbedding,w j from mapMass p I w,
      show (∑j∈univ.filter (fun j=>∃i∈I,A i j=true),v j)=∑j∈(univ.filter (fun j=>∃i∈I,A i j=true)).map p.toEmbedding,w j from mapMass p _ w,mapHood A p sym]
   exact gain _ ne.map (mapIndep A p sym I ind)
set_option maxHeartbeats 15000000 in
lemma unpermuteSolution (A:Fin m→ Fin m→ Bool)(p:Equiv.Perm (Fin m))(sym:∀i j,A (p i) (p j)=A i j)(w:Fin m→ℝ)
 (sol:∃s:Fin m→ℝ,(∀i,0≤ s i∧s i≤ w (p i))∧(∑i,s i)=(∑i,w (p i))/2∧
 25*(∑i,∑j,if A i j then s i*s j else 0)≤(∑i,w (p i))^2):
 ∃x:Fin m→ℝ,(∀i,0≤ x i∧x i≤ w i)∧(∑i,x i)=(∑i,w i)/2∧
 25*(∑i,∑j,if A i j then x i*x j else 0)≤(∑i,w i)^2:=by
 obtain ⟨s,bd,sz,pay⟩:=sol
 let x:Fin m→ℝ:=fun i=> s (p.symm i)
 have mass:(∑i,w (p i))=∑i,w i:=Equiv.sum_comp p w
 refine ⟨x,fun i=>⟨(bd (p.symm i)).1,by simpa[x] using (bd (p.symm i)).2⟩,?_,?_⟩
 · change (∑i,s (p.symm i))=_
   rw[Equiv.sum_comp p.symm s,sz,mass]
 · rw[mass]at pay
   have h:(∑i:Fin m,∑j:Fin m,if A i j then x i*x j else 0)=∑i:Fin m,∑j:Fin m,if A i j then s i*s j else 0:=by
    calc
     _=(∑i:Fin m,∑j:Fin m,if A (p i) j then x (p i)*x j else 0):=(Equiv.sum_comp p (fun i=>∑j,if A i j then x i*x j else 0)).symm
     _=(∑i:Fin m,∑j:Fin m,if A (p i) (p j) then x (p i)*x (p j) else 0):=sum_congr rfl (fun i _=>(Equiv.sum_comp p (fun j=> if A (p i) j then x (p i)*x j else 0)).symm)
     _=_:=by simp[x,sym]
   rwa[h]
end WeightedPermutationLemma29
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
 intro near left right w nn pos single indep degree gain
 classical
 let A : Fin 13→ Fin 13→ Bool := fun i j=>((#[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63]:Array ℕ)[i.val]?.getD 0).testBit j.val
 let f : Fin 13→ Fin 13 := fun i=>(#[1,0,4,5,2,3,6,7,9,8,10,11,12]:Array (Fin 13))[i.val]?.getD 0
 let g : Fin 13→ Fin 13 := fun i=>(#[0,1,3,2,5,4,7,6,8,9,11,10,12]:Array (Fin 13))[i.val]?.getD 0
 have fi:∀i,f (f i)=i:=by decide +kernel
 have gi:∀i,g (g i)=i:=by decide +kernel
 let p:Equiv.Perm (Fin 13):=⟨f,f,fi,fi⟩
 let q:Equiv.Perm (Fin 13):=⟨g,g,gi,gi⟩
 have ps:∀i j,A (p i) (p j)=A i j:=by change ∀i j,A (f i) (f j)=A i j;decide +kernel
 have qs:∀i j,A (q i) (q j)=A i j:=by change ∀i j,A (g i) (g j)=A i j;decide +kernel
 have orient1:∃r:Equiv.Perm (Fin 13),(∀i j,A (r i) (r j)=A i j)∧w (r 1)≤ w (r 0):=by
  by_cases h:w 1≤ w 0
  · exact ⟨Equiv.refl _,fun _ _=> rfl,h⟩
  · refine ⟨p,ps,?_⟩
    change w 0≤ w 1;linarith
 obtain ⟨r,rs,r1⟩:=orient1
 have orient:∃t:Equiv.Perm (Fin 13),(∀i j,A (t i) (t j)=A i j)∧w (t 1)≤ w (t 0)∧w (t 3)≤ w (t 2):=by
  by_cases h:w (r 3)≤ w (r 2)
  · exact ⟨r,rs,r1,h⟩
  · refine ⟨q.trans r,?_,?_,?_⟩
    · intro i j;change A (r (q i)) (r (q j))=A i j
      rw[rs,qs]
    · change w (r 1)≤ w (r 0);exact r1
    · change w (r 2)≤ w (r 3);linarith
 obtain ⟨t,ts,t1,t2⟩:=orient
 obtain ⟨vn,vp,vs,vi,vd,vg⟩:=WeightedPermutationLemma29.permutedProfile A t ts w nn pos single indep degree gain
 apply WeightedPermutationLemma29.unpermuteSolution A t ts w
 by_cases h:(∑i,w (t i))≤2*(∑i∈univ.filter (fun i=>(7516:ℕ).testBit i.val=true),w (t i))
 · exact left near (fun i=> w (t i)) vn vp vs vi vd vg t1 t2 h
 · exact right near (fun i=> w (t i)) vn vp vs vi vd vg t1 t2 (le_of_not_ge h)
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
