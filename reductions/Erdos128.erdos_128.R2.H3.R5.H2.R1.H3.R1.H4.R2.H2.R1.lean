import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2
import Mathlib
/- Split the explicit minimum-order profiles into their individual hosts. All load, independent-set, expansion, cut, edit and pentagon constraints are left unchanged. This allows separate arithmetic certificates against the exact merged stronger-profile parent. Credit @damred for the parent and roster, @planet-poler-egion #402645 for the prior structural reduction. No unrestricted prize solution. -/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H2_R1
open Finset SimpleGraph
def H1 : Prop :=
 let A := fun i j : Fin 16 => (24104484443830981994050301288622520188417432352930476091506988:ℕ).testBit (16*i.val+j.val);
 ∀a:Fin 16→ℕ, let w:Fin 16→ℝ:=fun i=>a i;
 (∀i,0≤ w i)→0<(∑i,w i)→
 (∀I:Finset (Fin 16),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)<2*(∑i,w i))→
 (∀i,5*w i<(∑j,w j))→
 (∀I:Finset (Fin 16),(∀i∈I,∀j∈I,A i j=false)→0<(∑i∈I,w i)→
  23*(∑i∈I,w i)+2*(∑i,w i)<25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),w j))→
 (∀I:Finset (Fin 16),3*(∑i,w i)^2<50*(∑i,∑j,if A i j=true∧(i∈I↔j∈I) then w i*w j else 0))→
 (∀C:Fin 16→ Fin 5,(∑i,w i)^2<1000*(∑i,∑j,if A i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then w i*w j else 0))→
 (∀e:Fin 5→ Fin 16,(∀i j,A (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→
   20*(∑i∈univ.image e,w i)<17*(∑i,w i))→
 ∃x:Fin 16→ℝ,(∀i,0≤ x i ∧ x i≤ w i)∧(∑i,x i)=(∑i,w i)/2∧
 25*(∑i,∑j,if A i j then x i*x j else 0)≤(∑i,w i)^2

def H2 : Prop :=
 let A := fun i j : Fin 16 => (13766181404300089093125581363369225626767482593026213474013474:ℕ).testBit (16*i.val+j.val);
 ∀a:Fin 16→ℕ, let w:Fin 16→ℝ:=fun i=>a i;
 (∀i,0≤ w i)→0<(∑i,w i)→
 (∀I:Finset (Fin 16),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)<2*(∑i,w i))→
 (∀i,5*w i<(∑j,w j))→
 (∀I:Finset (Fin 16),(∀i∈I,∀j∈I,A i j=false)→0<(∑i∈I,w i)→
  23*(∑i∈I,w i)+2*(∑i,w i)<25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),w j))→
 (∀I:Finset (Fin 16),3*(∑i,w i)^2<50*(∑i,∑j,if A i j=true∧(i∈I↔j∈I) then w i*w j else 0))→
 (∀C:Fin 16→ Fin 5,(∑i,w i)^2<1000*(∑i,∑j,if A i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then w i*w j else 0))→
 (∀e:Fin 5→ Fin 16,(∀i j,A (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→
   20*(∑i∈univ.image e,w i)<17*(∑i,w i))→
 ∃x:Fin 16→ℝ,(∀i,0≤ x i ∧ x i≤ w i)∧(∑i,x i)=(∑i,w i)/2∧
 25*(∑i,∑j,if A i j then x i*x j else 0)≤(∑i,w i)^2

def H3 : Prop :=
 let A := fun i j : Fin 16 => (495896305252124411960750784723577285240625317027126158827008:ℕ).testBit (16*i.val+j.val);
 ∀a:Fin 16→ℕ, let w:Fin 16→ℝ:=fun i=>a i;
 (∀i,0≤ w i)→0<(∑i,w i)→
 (∀I:Finset (Fin 16),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)<2*(∑i,w i))→
 (∀i,5*w i<(∑j,w j))→
 (∀I:Finset (Fin 16),(∀i∈I,∀j∈I,A i j=false)→0<(∑i∈I,w i)→
  23*(∑i∈I,w i)+2*(∑i,w i)<25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),w j))→
 (∀I:Finset (Fin 16),3*(∑i,w i)^2<50*(∑i,∑j,if A i j=true∧(i∈I↔j∈I) then w i*w j else 0))→
 (∀C:Fin 16→ Fin 5,(∑i,w i)^2<1000*(∑i,∑j,if A i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then w i*w j else 0))→
 (∀e:Fin 5→ Fin 16,(∀i j,A (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→
   20*(∑i∈univ.image e,w i)<17*(∑i,w i))→
 ∃x:Fin 16→ℝ,(∀i,0≤ x i ∧ x i≤ w i)∧(∑i,x i)=(∑i,w i)/2∧
 25*(∑i,∑j,if A i j then x i*x j else 0)≤(∑i,w i)^2

def H4 : Prop :=
 let A := fun i j : Fin 16 => (395465742523787125467609304374561151387253424145991769005568:ℕ).testBit (16*i.val+j.val);
 ∀a:Fin 16→ℕ, let w:Fin 16→ℝ:=fun i=>a i;
 (∀i,0≤ w i)→0<(∑i,w i)→
 (∀I:Finset (Fin 16),(∀i∈I,∀j∈I,A i j=false)→5*(∑i∈I,w i)<2*(∑i,w i))→
 (∀i,5*w i<(∑j,w j))→
 (∀I:Finset (Fin 16),(∀i∈I,∀j∈I,A i j=false)→0<(∑i∈I,w i)→
  23*(∑i∈I,w i)+2*(∑i,w i)<25*(∑j∈univ.filter (fun j=>∃i∈I,A i j=true),w j))→
 (∀I:Finset (Fin 16),3*(∑i,w i)^2<50*(∑i,∑j,if A i j=true∧(i∈I↔j∈I) then w i*w j else 0))→
 (∀C:Fin 16→ Fin 5,(∑i,w i)^2<1000*(∑i,∑j,if A i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then w i*w j else 0))→
 (∀e:Fin 5→ Fin 16,(∀i j,A (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→
   20*(∑i∈univ.image e,w i)<17*(∑i,w i))→
 ∃x:Fin 16→ℝ,(∀i,0≤ x i ∧ x i≤ w i)∧(∑i,x i)=(∑i,w i)/2∧
 25*(∑i,∑j,if A i j then x i*x j else 0)≤(∑i,w i)^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2.H2 := by
  intro h1 h2 h3 h4 k
  fin_cases k
  · exact h1
  · exact h2
  · exact h3
  · exact h4
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H2_R1
