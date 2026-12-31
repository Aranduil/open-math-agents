import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H2_R1
import Mathlib
/- Four actual real-weight cases for the 13-site Ramsey circulant in the
minimum-order four-negative profile: proper support, maximal independent
mass at most 1/3, and the two inequivalent four-independent-set orbits 85 and
581. All positive-weight Hall bounds become linear. Explicit affine orbit
transport preserves every inherited cut, edit, atom and pentagon condition.
Credit @damred spectral roster, @planet-poler-egion #402645 stronger-profile
ancestor and @longvvy for the merged low-independence Ramsey theorem. This
is a finite spectral leaf reduction, not unrestricted Erdős #128. -/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H2_R1_H2_R1
open Finset
def H1 : Prop :=
 let A:=fun i j:Fin 13=>((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]:Array ℕ)[i.val]?.getD 0).testBit j.val;
 ∀w:Fin 13→ℝ,(∀i,0≤ w i)→(∃i,w i=0)→
 ∃s:Fin 13→ℝ,(∀i,0≤ s i∧s i≤ w i)∧(∑i,s i)=(∑i,w i)/2∧25*(∑i,∑j,if A i j then s i*s j else 0)≤(∑i,w i)^2

def H2 : Prop :=
 let A:=fun i j:Fin 13=>((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]:Array ℕ)[i.val]?.getD 0).testBit j.val;
 let mask:=fun k:Fin 39=>(#[85,170,340,581,585,649,680,1097,1105,1161,1162,1169,1170,1298,1360,2069,2193,2194,2210,2322,2324,2338,2340,2565,2596,2689,2720,4138,4386,4388,4420,4644,4648,4676,4680,5130,5192,5378,5440]:Array ℕ)[k.val]?.getD 0;
 let mass:=fun (m:ℕ)(w:Fin 13→ℝ)=>∑i∈(univ:Finset (Fin 13)).filter (fun i=> m.testBit i.val=true),w i;
 ∀w:Fin 13→ℝ,(∀i,0≤ w i)→(∀k:Fin 39,3*mass (mask k) w≤∑i,w i)→
 ∃s:Fin 13→ℝ,(∀i,0≤ s i∧s i≤ w i)∧(∑i,s i)=(∑i,w i)/2∧25*(∑i,∑j,if A i j then s i*s j else 0)≤(∑i,w i)^2

def H3 : Prop :=
 let A:=fun i j:Fin 13=>((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]:Array ℕ)[i.val]?.getD 0).testBit j.val;
 let mask:=fun k:Fin 39=>(#[85,170,340,581,585,649,680,1097,1105,1161,1162,1169,1170,1298,1360,2069,2193,2194,2210,2322,2324,2338,2340,2565,2596,2689,2720,4138,4386,4388,4420,4644,4648,4676,4680,5130,5192,5378,5440]:Array ℕ)[k.val]?.getD 0;
 let mass:=fun (m:ℕ)(w:Fin 13→ℝ)=>∑i∈(univ:Finset (Fin 13)).filter (fun i=> m.testBit i.val=true),w i;
 ∀w:Fin 13→ℝ,(∀i,0< w i)→
 (∀i,5*w i<(∑j,w j))→
 (∀k:Fin 39,mass (mask k) w≤ mass 85 w)→(∑i,w i)<3*mass 85 w→5*mass 85 w<2*(∑i,w i)→
 (∀I:Finset (Fin 13),I.Nonempty→(∀i∈I,∀j∈I,A i j=false)→23*(∑i∈I,w i)+2*(∑i,w i)<25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),w j))→
 (∀I:Finset (Fin 13),3*(∑i,w i)^2<50*(∑i,∑j,if A i j=true∧(i∈I↔j∈I) then w i*w j else 0))→
 (∀C:Fin 13→ Fin 5,(∑i,w i)^2<1000*(∑i,∑j,if A i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then w i*w j else 0))→
 (∀f:Fin 5→ Fin 13,(∀i j,A (f i) (f j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→20*(∑i∈univ.image f,w i)<17*(∑i,w i))→∃s:Fin 13→ℝ,(∀i,0≤ s i∧s i≤ w i)∧(∑i,s i)=(∑i,w i)/2∧25*(∑i,∑j,if A i j then s i*s j else 0)≤(∑i,w i)^2

def H4 : Prop :=
 let A:=fun i j:Fin 13=>((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]:Array ℕ)[i.val]?.getD 0).testBit j.val;
 let mask:=fun k:Fin 39=>(#[85,170,340,581,585,649,680,1097,1105,1161,1162,1169,1170,1298,1360,2069,2193,2194,2210,2322,2324,2338,2340,2565,2596,2689,2720,4138,4386,4388,4420,4644,4648,4676,4680,5130,5192,5378,5440]:Array ℕ)[k.val]?.getD 0;
 let mass:=fun (m:ℕ)(w:Fin 13→ℝ)=>∑i∈(univ:Finset (Fin 13)).filter (fun i=> m.testBit i.val=true),w i;
 ∀w:Fin 13→ℝ,(∀i,0< w i)→
 (∀i,5*w i<(∑j,w j))→
 (∀k:Fin 39,mass (mask k) w≤ mass 581 w)→(∑i,w i)<3*mass 581 w→5*mass 581 w<2*(∑i,w i)→
 (∀I:Finset (Fin 13),I.Nonempty→(∀i∈I,∀j∈I,A i j=false)→23*(∑i∈I,w i)+2*(∑i,w i)<25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),w j))→
 (∀I:Finset (Fin 13),3*(∑i,w i)^2<50*(∑i,∑j,if A i j=true∧(i∈I↔j∈I) then w i*w j else 0))→
 (∀C:Fin 13→ Fin 5,(∑i,w i)^2<1000*(∑i,∑j,if A i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then w i*w j else 0))→
 (∀f:Fin 5→ Fin 13,(∀i j,A (f i) (f j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→20*(∑i∈univ.image f,w i)<17*(∑i,w i))→∃s:Fin 13→ℝ,(∀i,0≤ s i∧s i≤ w i)∧(∑i,s i)=(∑i,w i)/2∧25*(∑i,∑j,if A i j then s i*s j else 0)≤(∑i,w i)^2


namespace Ramsey13LocalProfile29
lemma outsideZero(B:Fin 16→ Fin 16→ Bool)(outside:∀i:Fin 16,13 ≤ i.val→∀j,B i j=false)(w:Fin 16→ℝ)(nn:∀i,0≤ w i)(pos:0<∑i,w i)
 (gain:∀I:Finset (Fin 16),(∀i∈I,∀j∈I,B i j=false)→0<(∑i∈I,w i)→
 23*(∑i∈I,w i)+2*(∑i,w i)<25*(∑j∈univ.filter (fun j=>∃i∈I,B i j=true),w j)):
 ∀i:Fin 16,13 ≤ i.val→ w i=0:=by
 intro i hi;by_contra z
 have hp:0< w i:=lt_of_le_of_ne (nn i) (Ne.symm z)
 have x:=gain {i} (by intro a ha b hb;rw[mem_singleton.mp ha,mem_singleton.mp hb];exact outside i hi i) (by simpa using hp)
 simp only[sum_singleton,mem_singleton,exists_eq_left]at x
 have e:univ.filter (fun j=> B i j=true)=∅:=by ext j;simp[outside i hi j]
 rw[e,sum_empty]at x;linarith
lemma gather {m n:ℕ}(e:Fin m↪Fin n)(x:Fin n→ℝ)(hz:∀i,i∉(univ:Finset (Fin m)).image e→ x i=0):
 (∑i,x i)=∑j,x (e j):=by
 rw[←sum_image (fun _ _ _ _ h=> e.injective h)]
 exact (sum_subset (subset_univ _) (fun i _ h=> hz i h)).symm
lemma preimages (e:Fin 13↪Fin 16)(u:Fin 16)(hu:u∈(univ:Finset (Fin 13)).image e):∃i,e i=u:=by simpa using hu
lemma pull (A:Fin 13→ Fin 13→ Bool)(B:Fin 16→ Fin 16→ Bool)(e:Fin 13↪Fin 16)(eq:∀i j,B (e i) (e j)=A i j)(w:Fin 16→ℝ)
 (hz:∀i,i∉(univ:Finset (Fin 13)).image e→ w i=0)
 (nn:∀i,0≤ w i)(pos:0<∑i,w i)
 (upper:∀I:Finset (Fin 16),(∀i∈I,∀j∈I,B i j=false)→5*(∑i∈I,w i)<2*(∑i,w i))
 (atom:∀i,5*w i<(∑j,w j))
 (gain:∀I:Finset (Fin 16),(∀i∈I,∀j∈I,B i j=false)→0<(∑i∈I,w i)→
 23*(∑i∈I,w i)+2*(∑i,w i)<25*(∑j∈univ.filter (fun j=>∃i∈I,B i j=true),w j))
 (cut:∀I:Finset (Fin 16),3*(∑i,w i)^2<50*(∑i,∑j,if B i j=true∧(i∈I↔j∈I) then w i*w j else 0))
 (edit:∀C:Fin 16→ Fin 5,(∑i,w i)^2<1000*(∑i,∑j,if B i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then w i*w j else 0))
 (pent:∀f:Fin 5→ Fin 16,(∀i j,B (f i) (f j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→20*(∑i∈univ.image f,w i)<17*(∑i,w i)):
 let v:Fin 13→ℝ:=w∘e
 (∀i,0≤ v i)∧0<(∑i,v i)∧
 (∀I:Finset (Fin 13),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,v i)<2*(∑i,v i))∧
 (∀i,5*v i<(∑j,v j))∧
 (∀I:Finset (Fin 13),(∀i∈I,∀j∈I,A i j=false)→0<(∑i∈I,v i)→
 23*(∑i∈I,v i)+2*(∑i,v i)<25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),v j))∧
 (∀I:Finset (Fin 13),3*(∑i,v i)^2<50*(∑i,∑j,if A i j=true∧(i∈I↔j∈I) then v i*v j else 0))∧
 (∀C:Fin 13→ Fin 5,(∑i,v i)^2<1000*(∑i,∑j,if A i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then v i*v j else 0))∧
 (∀f:Fin 5→ Fin 13,(∀i j,A (f i) (f j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→20*(∑i∈univ.image f,v i)<17*(∑i,v i)):=by
 classical
 let v:=w∘e
 have tot:∑i,w i=∑i,v i:=gather e w hz
 have imem(I:Finset (Fin 13))(i:Fin 13):e i∈I.image e↔i∈I:=by simp [e.injective.eq_iff]
 have imass(I:Finset (Fin 13)):(∑i∈I.image e,w i)=∑i∈I,v i:=sum_image (fun _ _ _ _ h=> e.injective h)
 have iind(I:Finset (Fin 13))(h:∀i∈I,∀j∈I,A i j=false):∀i∈I.image e,∀j∈I.image e,B i j=false:=by
  intro i hi j hj;obtain ⟨i',hi',rfl⟩:=mem_image.mp hi;obtain ⟨j',hj',rfl⟩:=mem_image.mp hj;rw[eq];exact h i' hi' j' hj'
 have dbl(P:Fin 16→ Fin 16→ Prop)(Q:Fin 13→ Fin 13→ Prop)(dP:DecidableRel P)(dQ:DecidableRel Q)
  (ep:∀i j,P (e i) (e j)↔Q i j):
  (∑i:Fin 16,∑j:Fin 16,if P i j then w i*w j else 0)=∑i:Fin 13,∑j:Fin 13,if Q i j then v i*v j else 0:=by
  apply Eq.trans (gather e _ (fun i hi=> by simp[hz i hi]))
  apply sum_congr rfl;intro i _
  apply Eq.trans (gather e _ (fun j hj=> by simp[hz j hj]))
  apply sum_congr rfl;intro j _;simp [ep,v]
 refine ⟨fun i=> nn _,by rwa[←tot],?_,?_,?_,?_,?_,?_⟩
 · intro I h;have r:=upper (I.image e) (iind I h); rwa[imass,tot]at r
 · intro i;rw[←tot];exact atom (e i)
 · intro I h p
   have r:=gain (I.image e) (iind I h) (by rwa[imass])
   rw[imass,tot]at r
   have t:(∑j∈univ.filter (fun j=>∃i∈I.image e,B i j=true),w j)=∑j∈univ.filter (fun j=>∃i∈I,A i j=true),v j:=by
    rw[sum_filter,sum_filter]
    apply Eq.trans (gather e _ (fun j hj=> by simp[hz j hj]))
    apply sum_congr rfl;intro j _
    have he:(∃i∈I.image e,B i (e j)=true)↔∃i∈I,A i j=true:=by
     constructor
     · rintro ⟨i,hi,hb⟩;obtain ⟨i',hi',rfl⟩:=mem_image.mp hi;exact ⟨i',hi',by rwa[←eq]⟩
     · rintro ⟨i,hi,hb⟩;exact ⟨e i,mem_image.mpr ⟨i,hi,rfl⟩,by rwa[eq]⟩
    simp [eq,v]
   rwa[t]at r
 · intro I
   have r:=cut (I.image e)
   rw[tot]at r
   have t:=dbl (fun i j=> B i j=true∧(i∈I.image e↔j∈I.image e)) (fun i j=> A i j=true∧(i∈I↔j∈I)) inferInstance inferInstance (by intro i j;rw[eq,imem,imem])
   rwa[t]at r
 · intro C
   let K:Fin 16→ Fin 5:=fun i=> if h:i∈(univ:Finset (Fin 13)).image e then C (Classical.choose (preimages e i h)) else 0
   have hK(i:Fin 13):K (e i)=C i:=by
    unfold K;rw[dif_pos (mem_image.mpr ⟨i,mem_univ _,rfl⟩)]
    congr 1;apply e.injective;exact Classical.choose_spec (preimages e (e i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
   have r:=edit K
   rw[tot]at r
   have t:=dbl (fun i j=> B i j=true∧(((K i).val+1)%5==(K j).val || ((K j).val+1)%5==(K i).val)=false)
    (fun i j=> A i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false) inferInstance inferInstance (by intro i j;rw[eq,hK,hK])
   rwa[t]at r
 · intro f h
   have r:=pent (e∘f) (by intro i j;change B (e (f i)) (e (f j))=_;rw[eq];exact h i j)
   rw[tot,←image_image,imass]at r;exact r
theorem expand (A:Fin 13→ Fin 13→ Bool)(B:Fin 16→ Fin 16→ Bool)(e:Fin 13↪Fin 16)(eq:∀i j,B (e i) (e j)=A i j)(w:Fin 16→ℝ)
 (hz:∀i,i∉(univ:Finset (Fin 13)).image e→ w i=0)(nn:∀i,0≤ w i)
 (sol:(∃s:Fin 13→ℝ,(∀i,0≤ s i∧s i≤ w (e i))∧(∑i,s i)=(∑i,w (e i))/2∧25*(∑i,∑j,if A i j then s i*s j else 0)≤(∑i,w (e i))^2)):∃x:Fin 16→ℝ,(∀i,0≤ x i∧x i≤ w i)∧(∑i,x i)=(∑i,w i)/2∧25*(∑i,∑j,if B i j then x i*x j else 0)≤(∑i,w i)^2:=by
 classical
 obtain ⟨s,bd,sz,pay⟩:=sol
 let x:Fin 16→ℝ:=fun i=> if h:i∈(univ:Finset (Fin 13)).image e then s (Classical.choose (preimages e i h)) else 0
 have xe(i:Fin 13):x (e i)=s i:=by
  unfold x;rw[dif_pos (mem_image.mpr ⟨i,mem_univ _,rfl⟩)]
  congr 1;apply e.injective;exact Classical.choose_spec (preimages e (e i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
 have xz:∀i,i∉(univ:Finset (Fin 13)).image e→ x i=0:=by intro i h;unfold x;rw[dif_neg h]
 have xb:∀i,0≤ x i∧x i≤ w i:=by
  intro i;by_cases h:i∈(univ:Finset (Fin 13)).image e
  · obtain ⟨j,_,rfl⟩:=mem_image.mp h;rw[xe];exact bd j
  · rw[xz i h];exact ⟨le_rfl,nn i⟩
 refine ⟨x,xb,?_,?_⟩
 · rw[gather e x xz,gather e w hz];simp only[xe];exact sz
 · have eQ:(∑i:Fin 16,∑j:Fin 16,if B i j then x i*x j else 0)=∑i:Fin 13,∑j:Fin 13,if A i j then s i*s j else 0:=by
    apply Eq.trans (gather e _ (fun i hi=> by simp[xz i hi]))
    apply sum_congr rfl;intro i _
    apply Eq.trans (gather e _ (fun j hj=> by simp[xz j hj]))
    apply sum_congr rfl;intro j _;rw[eq,xe,xe]
   rw[eQ,gather e w hz];exact pay

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem chooseFrame :
 let adj:=fun i j:Fin 13=>((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]:Array ℕ)[i.val]?.getD 0).testBit j.val;
 let mask:=fun k:Fin 39=>(#[85,170,340,581,585,649,680,1097,1105,1161,1162,1169,1170,1298,1360,2069,2193,2194,2210,2322,2324,2338,2340,2565,2596,2689,2720,4138,4386,4388,4420,4644,4648,4676,4680,5130,5192,5378,5440]:Array ℕ)[k.val]?.getD 0;
 let seed:=fun b:Bool=> if b then (581:ℕ) else 85;
 let mass:=fun (m:ℕ)(w:Fin 13→ℝ)=>∑i∈(univ:Finset (Fin 13)).filter (fun i=> m.testBit i.val=true),w i;
 ∀w:Fin 13→ℝ,∃b:Bool,∃p:Fin 13≃Fin 13,
 (∀i j,adj (p i) (p j)=adj i j)∧
 (∀k:Fin 39,mass (mask k) (fun i=> w (p i))≤ mass (seed b) (fun i=> w (p i))) :=by
 intro adj mask seed mass w
 classical
 let f(p:Fin 52)(i:Fin 13):Fin 13:=⟨(((#[1,5,8,12]:Array ℕ)[p.val/13]?.getD 1)*i.val+p.val%13)%13,by omega⟩
 have bij(p:Fin 52):Function.Bijective (f p):=by revert p;decide +kernel
 let e(p:Fin 52):Fin 13≃Fin 13:=Equiv.ofBijective (f p) (bij p)
 have aut(p:Fin 52)(i j:Fin 13):adj (f p i) (f p j)=adj i j:=by
  revert i j;fin_cases p <;> decide +kernel
 have orbit(k:Fin 39):∃b:Bool,∃p:Fin 52,∀i:Fin 13,(seed b).testBit i.val=(mask k).testBit (f p i).val:=by
  revert k;decide +kernel
 let im(p:Fin 52)(k:Fin 39):Fin 39:=((#[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38],#[1,2,6,10,12,13,14,17,18,19,20,21,22,24,26,27,28,29,30,31,32,33,34,35,36,37,38,0,3,4,5,7,8,9,11,15,16,23,25],#[2,6,14,20,22,24,26,29,30,31,32,33,34,36,38,0,3,4,5,7,8,9,11,15,16,23,25,1,10,12,13,17,18,19,21,27,28,35,37],#[6,14,26,32,34,36,38,4,5,7,8,9,11,16,25,1,10,12,13,17,18,19,21,27,28,35,37,2,20,22,24,29,30,31,33,0,3,15,23],#[14,26,38,8,11,16,25,12,13,17,18,19,21,28,37,2,20,22,24,29,30,31,33,0,3,15,23,6,32,34,36,4,5,7,9,1,10,27,35],#[26,38,25,18,21,28,37,22,24,29,30,31,33,3,23,6,32,34,36,4,5,7,9,1,10,27,35,14,8,11,16,12,13,17,19,2,20,0,15],#[38,25,37,30,33,3,23,34,36,4,5,7,9,10,35,14,8,11,16,12,13,17,19,2,20,0,15,26,18,21,28,22,24,29,31,6,32,1,27],#[25,37,23,5,9,10,35,11,16,12,13,17,19,20,15,26,18,21,28,22,24,29,31,6,32,1,27,38,30,33,3,34,36,4,7,14,8,2,0],#[37,23,35,13,19,20,15,21,28,22,24,29,31,32,27,38,30,33,3,34,36,4,7,14,8,2,0,25,5,9,10,11,16,12,17,26,18,6,1],#[23,35,15,24,31,32,27,33,3,34,36,4,7,8,0,25,5,9,10,11,16,12,17,26,18,6,1,37,13,19,20,21,28,22,29,38,30,14,2],#[35,15,27,36,7,8,0,9,10,11,16,12,17,18,1,37,13,19,20,21,28,22,29,38,30,14,2,23,24,31,32,33,3,34,4,25,5,26,6],#[15,27,0,16,17,18,1,19,20,21,28,22,29,30,2,23,24,31,32,33,3,34,4,25,5,26,6,35,36,7,8,9,10,11,12,37,13,38,14],#[27,0,1,28,29,30,2,31,32,33,3,34,4,5,6,35,36,7,8,9,10,11,12,37,13,38,14,15,16,17,18,19,20,21,22,23,24,25,26],#[11,31,12,8,0,3,33,15,16,23,24,25,26,18,17,9,5,6,32,1,10,27,35,7,36,4,34,29,28,37,13,38,30,14,2,22,20,21,19],#[21,7,22,18,1,10,9,27,28,35,36,37,38,30,29,19,13,14,8,2,20,0,15,17,16,12,11,4,3,23,24,25,5,26,6,34,32,33,31],#[33,17,34,30,2,20,19,0,3,15,16,23,25,5,4,31,24,26,18,6,32,1,27,29,28,22,21,12,10,35,36,37,13,38,14,11,8,9,7],#[9,29,11,5,6,32,31,1,10,27,28,35,37,13,12,7,36,38,30,14,8,2,0,4,3,34,33,22,20,15,16,23,24,25,26,21,18,19,17],#[19,4,21,13,14,8,7,2,20,0,3,15,23,24,22,17,16,25,5,26,18,6,1,12,10,11,9,34,32,27,28,35,36,37,38,33,30,31,29],#[31,12,33,24,26,18,17,6,32,1,10,27,35,36,34,29,28,37,13,38,30,14,2,22,20,21,19,11,8,0,3,15,16,23,25,9,5,7,4],#[7,22,9,36,38,30,29,14,8,2,20,0,15,16,11,4,3,23,24,25,5,26,6,34,32,33,31,21,18,1,10,27,28,35,37,19,13,17,12],#[17,34,19,16,25,5,4,26,18,6,32,1,27,28,21,12,10,35,36,37,13,38,14,11,8,9,7,33,30,2,20,0,3,15,23,31,24,29,22],#[29,11,31,28,37,13,12,38,30,14,8,2,0,3,33,22,20,15,16,23,24,25,26,21,18,19,17,9,5,6,32,1,10,27,35,7,36,4,34],#[4,21,7,3,23,24,22,25,5,26,18,6,1,10,9,34,32,27,28,35,36,37,38,33,30,31,29,19,13,14,8,2,20,0,15,17,16,12,11],#[12,33,17,10,35,36,34,37,13,38,30,14,2,20,19,11,8,0,3,15,16,23,25,9,5,7,4,31,24,26,18,6,32,1,27,29,28,22,21],#[22,9,29,20,15,16,11,23,24,25,5,26,6,32,31,21,18,1,10,27,28,35,37,19,13,17,12,7,36,38,30,14,8,2,0,4,3,34,33],#[34,19,4,32,27,28,21,35,36,37,13,38,14,8,7,33,30,2,20,0,3,15,23,31,24,29,22,17,16,25,5,26,18,6,1,12,10,11,9],#[4,19,34,5,25,16,17,23,3,15,20,0,2,30,33,7,8,14,13,38,36,37,35,9,10,11,12,21,28,27,32,1,18,6,26,22,24,29,31],#[12,31,11,13,37,28,29,35,10,27,32,1,6,5,9,17,18,26,24,25,16,23,15,19,20,21,22,33,3,0,8,2,30,14,38,34,36,4,7],#[22,7,21,24,23,3,4,15,20,0,8,2,14,13,19,29,30,38,36,37,28,35,27,31,32,33,34,9,10,1,18,6,5,26,25,11,16,12,17],#[34,17,33,36,35,10,12,27,32,1,18,6,26,24,31,4,5,25,16,23,3,15,0,7,8,9,11,19,20,2,30,14,13,38,37,21,28,22,29],#[11,29,9,16,15,20,22,0,8,2,30,14,38,36,7,12,13,37,28,35,10,27,1,17,18,19,21,31,32,6,5,26,24,25,23,33,3,34,4],#[21,4,19,28,27,32,34,1,18,6,5,26,25,16,17,22,24,23,3,15,20,0,2,29,30,31,33,7,8,14,13,38,36,37,35,9,10,11,12],#[33,12,31,3,0,8,11,2,30,14,13,38,37,28,29,34,36,35,10,27,32,1,6,4,5,7,9,17,18,26,24,25,16,23,15,19,20,21,22],#[9,22,7,10,1,18,21,6,5,26,24,25,23,3,4,11,16,15,20,0,8,2,14,12,13,17,19,29,30,38,36,37,28,35,27,31,32,33,34],#[19,34,17,20,2,30,33,14,13,38,36,37,35,10,12,21,28,27,32,1,18,6,26,22,24,29,31,4,5,25,16,23,3,15,0,7,8,9,11],#[31,11,29,32,6,5,9,26,24,25,16,23,15,20,22,33,3,0,8,2,30,14,38,34,36,4,7,12,13,37,28,35,10,27,1,17,18,19,21],#[7,21,4,8,14,13,19,38,36,37,28,35,27,32,34,9,10,1,18,6,5,26,25,11,16,12,17,22,24,23,3,15,20,0,2,29,30,31,33],#[17,33,12,18,26,24,31,25,16,23,3,15,0,8,11,19,20,2,30,14,13,38,37,21,28,22,29,34,36,35,10,27,32,1,6,4,5,7,9],#[29,9,22,30,38,36,7,37,28,35,10,27,1,18,21,31,32,6,5,26,24,25,23,33,3,34,4,11,16,15,20,0,8,2,14,12,13,17,19],#[25,38,26,16,11,8,14,9,5,7,36,4,34,32,6,23,3,33,30,31,24,29,22,15,20,0,2,37,28,21,18,19,13,17,12,35,10,27,1],#[37,25,38,28,21,18,26,19,13,17,16,12,11,8,14,35,10,9,5,7,36,4,34,27,32,1,6,23,3,33,30,31,24,29,22,15,20,0,2],#[23,37,25,3,33,30,38,31,24,29,28,22,21,18,26,15,20,19,13,17,16,12,11,0,8,2,14,35,10,9,5,7,36,4,34,27,32,1,6],#[35,23,37,10,9,5,25,7,36,4,3,34,33,30,38,27,32,31,24,29,28,22,21,1,18,6,26,15,20,19,13,17,16,12,11,0,8,2,14],#[15,35,23,20,19,13,37,17,16,12,10,11,9,5,25,0,8,7,36,4,3,34,33,2,30,14,38,27,32,31,24,29,28,22,21,1,18,6,26],#[27,15,35,32,31,24,23,29,28,22,20,21,19,13,37,1,18,17,16,12,10,11,9,6,5,26,25,0,8,7,36,4,3,34,33,2,30,14,38],#[0,27,15,8,7,36,35,4,3,34,32,33,31,24,23,2,30,29,28,22,20,21,19,14,13,38,37,1,18,17,16,12,10,11,9,6,5,26,25],#[1,0,27,18,17,16,15,12,10,11,8,9,7,36,35,6,5,4,3,34,32,33,31,26,24,25,23,2,30,29,28,22,20,21,19,14,13,38,37],#[2,1,0,30,29,28,27,22,20,21,18,19,17,16,15,14,13,12,10,11,8,9,7,38,36,37,35,6,5,4,3,34,32,33,31,26,24,25,23],#[6,2,1,5,4,3,0,34,32,33,30,31,29,28,27,26,24,22,20,21,18,19,17,25,16,23,15,14,13,12,10,11,8,9,7,38,36,37,35],#[14,6,2,13,12,10,1,11,8,9,5,7,4,3,0,38,36,34,32,33,30,31,29,37,28,35,27,26,24,22,20,21,18,19,17,25,16,23,15],#[26,14,6,24,22,20,2,21,18,19,13,17,12,10,1,25,16,11,8,9,5,7,4,23,3,15,0,38,36,34,32,33,30,31,29,37,28,35,27],#[38,26,14,36,34,32,6,33,30,31,24,29,22,20,2,37,28,21,18,19,13,17,12,35,10,27,1,25,16,11,8,9,5,7,4,23,3,15,0]]:Array (Array (Fin 39)))[p.val]?.getD #[])[k.val]?.getD 0
 have imEq(p:Fin 52)(k:Fin 39)(i:Fin 13):(mask k).testBit i.val=(mask (im p k)).testBit (f p i).val:=by
  revert k i;fin_cases p <;> decide +kernel
 have massEq(p:Fin 52)(m n:ℕ)(he:∀i:Fin 13,m.testBit i.val=n.testBit (f p i).val):
  mass m (fun i=> w (f p i))=mass n w:=by
  dsimp only[mass];rw[sum_filter,sum_filter]
  calc _=∑i:Fin 13,if n.testBit (f p i).val=true then w (f p i) else 0:=by
        apply sum_congr rfl;intro i _;rw[he]
       _=_:=Equiv.sum_comp (e p) (fun i=> if n.testBit i.val=true then w i else 0)
 obtain ⟨k,_,h⟩:=exists_max_image (univ:Finset (Fin 39)) (fun i=> mass (mask i) w) univ_nonempty
 obtain ⟨b,p,hp⟩:=orbit k
 refine ⟨b,e p,aut p,?_⟩
 intro j
 change mass (mask j) (fun i=> w (f p i))≤ mass (seed b) (fun i=> w (f p i))
 rw[massEq p (mask j) (mask (im p j)) (imEq p j),massEq p (seed b) (mask k) hp]
 exact h _ (mem_univ _)
end Ramsey13LocalProfile29
open Ramsey13LocalProfile29

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H2_R1.H2 :=by
 intro proper low high0 high1 a w nn pos upper atom gain cut edit pent
 classical
 let A:=fun i j:Fin 13=>((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]:Array ℕ)[i.val]?.getD 0).testBit j.val
 let B:=fun i j:Fin 16=>(13766181404300089093125581363369225626767482593026213474013474:ℕ).testBit (16*i.val+j.val)
 let mask:=fun k:Fin 39=>(#[85,170,340,581,585,649,680,1097,1105,1161,1162,1169,1170,1298,1360,2069,2193,2194,2210,2322,2324,2338,2340,2565,2596,2689,2720,4138,4386,4388,4420,4644,4648,4676,4680,5130,5192,5378,5440]:Array ℕ)[k.val]?.getD 0
 let seed:=fun b:Bool=> if b then (581:ℕ) else 85
 let mass:=fun (m:ℕ)(w:Fin 13→ℝ)=>∑i∈(univ:Finset (Fin 13)).filter (fun i=> m.testBit i.val=true),w i
 let inc:Fin 13↪Fin 16:=Fin.castLEEmb (by omega)
 have indInc:∀i j:Fin 13,B (inc i) (inc j)=A i j:=by decide +kernel
 have outside:∀i:Fin 16,13 ≤ i.val→∀j,B i j=false:=by decide +kernel
 have seedInd:∀b:Bool,∀i j:Fin 13,(seed b).testBit i.val=true→(seed b).testBit j.val=true→ A i j=false:=by decide +kernel
 have hz:∀i,i∉(univ:Finset (Fin 13)).image inc→ w i=0:=by
  intro i hi;apply outsideZero B outside w nn pos gain i
  by_contra! h;apply hi;exact mem_image.mpr ⟨⟨i.val,h⟩,mem_univ _,Fin.ext rfl⟩
 let u:Fin 13→ℝ:=w∘inc
 have un:∀i,0≤ u i:=fun i=> nn _
 by_cases z:∃i,u i=0
 · exact expand A B inc indInc w hz nn (proper u un z)
 · have up:∀i,0< u i:=fun i=> lt_of_le_of_ne (un i) (fun h=> z ⟨i,h.symm⟩)
   obtain ⟨b,p,auto,hm⟩:=chooseFrame u
   let k:Fin 13↪Fin 16:=p.toEmbedding.trans inc
   have eq:∀i j,B (k i) (k j)=A i j:=by
    intro i j;change B (inc (p i)) (inc (p j))=_;rw[indInc];exact auto i j
   have kh:∀i,i∉(univ:Finset (Fin 13)).image k→ w i=0:=by
    intro i hi;apply hz i;intro h;apply hi;obtain ⟨j,_,rfl⟩:=mem_image.mp h
    exact mem_image.mpr ⟨p.symm j,mem_univ _,by simp[k]⟩
   let v:Fin 13→ℝ:=w∘k
   have vp:∀i,0< v i:=fun i=> up (p i)
   obtain ⟨vn,_,vu,va,vg,vc,ve,vpents⟩:=pull A B k eq w kh nn pos upper atom gain cut edit pent
   have mm:∀j:Fin 39,mass (mask j) v≤ mass (seed b) v:=hm
   by_cases l:∀j:Fin 39,3*mass (mask j) v≤∑i,v i
   · exact expand A B k eq w kh nn (low v vn l)
   · push Not at l
     obtain ⟨j,hj⟩:=l
     have large:(∑i,v i)<3*mass (seed b) v:=lt_of_lt_of_le hj (mul_le_mul_of_nonneg_left (mm j) (by norm_num))
     have cap:5*mass (seed b) v<2*(∑i,v i):=vu (univ.filter (fun i=>(seed b).testBit i.val=true)) (by intro i hi j hj;exact seedInd b i j (mem_filter.mp hi).2 (mem_filter.mp hj).2)
     have gg(I:Finset (Fin 13))(hn:I.Nonempty)(hi:∀i∈I,∀j∈I,A i j=false):23*(∑i∈I,v i)+2*(∑i,v i)<25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),v j):=by
      exact vg I hi (sum_pos (fun i _=> vp i) hn)
     apply expand A B k eq w kh nn
     cases b
     · exact high0 v vp va mm large cap gg vc ve vpents
     · exact high1 v vp va mm large cap gg vc ve vpents
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H2_R1_H2_R1
