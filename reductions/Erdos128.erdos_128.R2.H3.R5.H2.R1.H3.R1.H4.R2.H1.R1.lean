import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2
import Mathlib
/- Convert the exact merged minimum-order Clebsch profile to three normalized
weighted regions with just the actual atom and independent-set caps. The
complete independently kernel-checked Clebsch atlas establishes these regions;
this reduction allows stock-sized verification of their individual sources.
Credit Ivan Reznikov (hexagon:2612.03191v1) for the known weighted Clebsch theorem,
@damred for the atlas and stronger-profile parent, and @planet-poler-egion #402645.
No first mathematical result or unrestricted Erdős #128 claim. -/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H1_R1
open Finset
def H1 : Prop :=
    let R := fun i j:Fin 16=>((#[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]:Array ℕ)[i.val]?.getD 0).testBit j.val = true;
    ∀ w : Fin 16 → ℝ,
      (∀i,0≤ w i)→(∑i,w i)=1→(∀i,5*w i≤1)→
      (∀ I : Finset (Fin 16),(∀i∈I,∀j∈I,¬R i j)→5*(∑i∈I,w i)≤2)→
    (∀i,1000*w i≤101)→
    ∃s:Fin 16→ℝ,(∀i,0≤ s i∧s i≤ w i)∧(∑i,s i)=1/2∧25*(∑i,∑j,if R i j then s i*s j else 0)≤1

def H2 : Prop :=
    let R := fun i j:Fin 16=>((#[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]:Array ℕ)[i.val]?.getD 0).testBit j.val = true;
    ∀ w : Fin 16 → ℝ,
      (∀i,0≤ w i)→(∑i,w i)=1→(∀i,5*w i≤1)→
      (∀ I : Finset (Fin 16),(∀i∈I,∀j∈I,¬R i j)→5*(∑i∈I,w i)≤2)→
    (∃f:Fin 5→ Fin 16,Function.Injective f ∧ (∀i j,R (f i) (f j)↔i+1=j∨j+1=i) ∧39<40*(∑i,w (f i)))→
    ∃s:Fin 16→ℝ,(∀i,0≤ s i∧s i≤ w i)∧(∑i,s i)=1/2∧25*(∑i,∑j,if R i j then s i*s j else 0)≤1

def H3 : Prop :=
    let R := fun i j:Fin 16=>((#[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]:Array ℕ)[i.val]?.getD 0).testBit j.val = true;
    ∀ w : Fin 16 → ℝ,
      (∀i,0≤ w i)→(∑i,w i)=1→(∀i,5*w i≤1)→
      (∀ I : Finset (Fin 16),(∀i∈I,∀j∈I,¬R i j)→5*(∑i∈I,w i)≤2)→
    ¬(∀i,1000*w i≤101)→¬(∃f:Fin 5→ Fin 16,Function.Injective f ∧ (∀i j,R (f i) (f j)↔i+1=j∨j+1=i) ∧39<40*(∑i,w (f i)))→
    ∃s:Fin 16→ℝ,(∀i,0≤ s i∧s i≤ w i)∧(∑i,s i)=1/2∧25*(∑i,∑j,if R i j then s i*s j else 0)≤1

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2.H1 :=by
 intro h1 h2 h3 k A a w nn pos upper atom gain cut edit pent
 classical
 fin_cases k
 let R := fun i j:Fin 16=>((#[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]:Array ℕ)[i.val]?.getD 0).testBit j.val = true
 have eq:∀i j:Fin 16,A i j=true↔R i j:=by decide +kernel
 let T:ℝ:=∑i,w i
 have tp:0< T:=pos
 let v:Fin 16→ℝ:=fun i=> w i/T
 have vn:∀i,0≤ v i:=fun i=> div_nonneg (nn i) tp.le
 have vm:(∑i,v i)=1:=by unfold v;rw[←Finset.sum_div];exact div_self tp.ne'
 have vc:∀i,5*v i≤1:=by intro i;unfold v;rw[←mul_div_assoc,div_le_iff₀ tp,one_mul];exact (atom i).le
 have vi:∀I:Finset (Fin 16),(∀i∈I,∀j∈I,¬R i j)→5*(∑i∈I,v i)≤2:=by
  intro I h
  have t:=upper I (fun i hi j hj=> by
   cases e:A i j
   · rfl
   · exact False.elim (h i hi j hj ((eq i j).mp e)))
  unfold v;rw[←Finset.sum_div,←mul_div_assoc,div_le_iff₀ tp];exact t.le
 have sol:∃s:Fin 16→ℝ,(∀i,0≤ s i∧s i≤ v i)∧(∑i,s i)=1/2∧25*(∑i,∑j,if R i j then s i*s j else 0)≤1:=by
  by_cases u:∀i,1000*v i≤101
  · exact h1 v vn vm vc vi u
  · by_cases near:∃f:Fin 5→ Fin 16,Function.Injective f∧(∀i j,R (f i) (f j)↔i+1=j∨j+1=i)∧39<40*(∑i,v (f i))
    · exact h2 v vn vm vc vi near
    · exact h3 v vn vm vc vi u near
 obtain ⟨s,bd,sz,pay⟩:=sol
 let x:Fin 16→ℝ:=fun i=> T*s i
 refine ⟨x,fun i=>⟨mul_nonneg tp.le (bd i).1,?_⟩,?_,?_⟩
 · have q:=mul_le_mul_of_nonneg_left (bd i).2 tp.le
   change T*s i≤ w i
   apply q.trans_eq
   unfold v;field_simp [tp.ne'] <;> ring
 · change (∑i,T*s i)=T/2
   rw[←mul_sum,sz];ring
 · have q:(∑i:Fin 16,∑j:Fin 16,if A i j then x i*x j else 0)=T^2*(∑i:Fin 16,∑j:Fin 16,if R i j then s i*s j else 0):=by
    rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum]
    apply sum_congr rfl;intro j _;by_cases e:A i j=true
    · have h: R i j:=(eq i j).mp e;simp only[e,h,if_true,x];ring
    · have h:¬R i j:=fun z=> e ((eq i j).mpr z);simp[e,h]
   rw[q];change 25*(T^2*_)≤ T^2
   nlinarith only[mul_le_mul_of_nonneg_left pay (sq_nonneg T)]
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H1_R1
