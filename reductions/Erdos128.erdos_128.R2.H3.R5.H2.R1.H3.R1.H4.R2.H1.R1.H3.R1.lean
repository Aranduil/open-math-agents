import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H1_R1
import Mathlib
/-!
# Canonical heaviest rooted pentagon in the actual Clebsch host
Separate the exact finite automorphism/maximum-weight relabeling,
the complete ten-site near-pentagon region, and the residual region.
The ten-site condition is Reznikov's local argument (not the narrower
complete-five-site blowup condition). The remaining numerical region
has since been fully checked modularly; this split enables stock-sized proofs. Credit Ivan Reznikov, hexagon:2612.03191v1,
§4–5; @planet-poler-egion #402645; @damred spectral host reduction.
No claim of mathematical priority, full Clebsch or unrestricted #128.
-/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H1_R1_H3_R1
open Finset
def H1 : Prop :=
    let A : Array ℕ := #[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]
    let R := fun i j : Fin 16 => ((A[i.val]?).getD 0).testBit j.val = true
    let c := fun i : Fin 5 => (#[3,6,12,8,1]:Array (Fin 16))[i.val]?.getD 0
    let a := fun i : Fin 5 => (#[7,15,14,13,11]:Array (Fin 16))[i.val]?.getD 0
    ∀ w : Fin 16 → ℝ, ∃ P : Equiv.Perm (Fin 16),
      (∀ i j,R (P i) (P j) ↔ R i j) ∧
      (∀ j,w (P j)≤ w (P (c 0))) ∧ w (P (c 4))≤ w (P (c 1)) ∧
      (∀ i,w (P (a i))≤ w (P (c i))) ∧
      (∀ f:Fin 5→ Fin 16,Function.Injective f → (∀ i j,R (f i) (f j) ↔ i+2=j ∨ j+2=i) → f 0=c 0 →
        (∑i,w (P (f i)))≤∑i,w (P (c i)))

def H2 : Prop :=
    let A : Array ℕ := #[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]
    let R := fun i j : Fin 16 => ((A[i.val]?).getD 0).testBit j.val = true
    let c := fun i : Fin 5 => (#[3,6,12,8,1]:Array (Fin 16))[i.val]?.getD 0
    let a := fun i : Fin 5 => (#[7,15,14,13,11]:Array (Fin 16))[i.val]?.getD 0
    ∀ w : Fin 16 → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ I : Finset (Fin 16), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) → 5*(∑ i ∈ I, w i) ≤ 2) →
      (∀ i,w (a i)≤ w (c i)) → 50*(w 0+w 4+w 9+w 2+w 5+w 10)≤1 →
      ∃ s : Fin 16 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

def H3 : Prop :=
    let A : Array ℕ := #[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]
    let R := fun i j : Fin 16 => ((A[i.val]?).getD 0).testBit j.val = true
    let c := fun i : Fin 5 => (#[3,6,12,8,1]:Array (Fin 16))[i.val]?.getD 0
    let a := fun i : Fin 5 => (#[7,15,14,13,11]:Array (Fin 16))[i.val]?.getD 0
    ∀ w : Fin 16 → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ I : Finset (Fin 16), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) → 5*(∑ i ∈ I, w i) ≤ 2) →
      (∀ i,5*w i≤1) → 101≤1000*w (c 0) →
      (∀ j, w j≤ w (c 0)) → w (c 4)≤ w (c 1) →
      (∀ i, w (a i)≤ w (c i)) →
      (∀ f:Fin 5→ Fin 16,Function.Injective f → (∀ i j,R (f i) (f j) ↔ i+2=j ∨ j+2=i) → f 0=c 0 →
        (∑i,w (f i))≤∑i,w (c i)) →
      1≤50*(w 0+w 4+w 9+w 2+w 5+w 10) →
      ∃ s : Fin 16 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H1_R1.H3 := by
 intro h1 h2 h3 w nn normal cap indep nonuniform nonpent
 classical
 let A : Array ℕ := #[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]
 let R := fun i j : Fin 16 => ((A[i.val]?).getD 0).testBit j.val = true
 let c := fun i : Fin 5 => (#[3,6,12,8,1]:Array (Fin 16))[i.val]?.getD 0
 let a := fun i : Fin 5 => (#[7,15,14,13,11]:Array (Fin 16))[i.val]?.getD 0
 obtain ⟨P,gp,mx,ord,dom,root⟩:=h1 w
 let v:=fun i:Fin 16=> w (P i)
 have vn:∀i,0≤ v i:=fun i=>nn (P i)
 have norm:∑i,v i=1:=by unfold v;rw[Equiv.sum_comp P w,normal]
 have vi:∀ I : Finset (Fin 16), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) → 5*(∑ i ∈ I, v i) ≤ 2:=by
  intro I q
  have jn:∀ i ∈ I.map P.toEmbedding,∀ j ∈ I.map P.toEmbedding,¬R i j:=by
   intro i hi j hj e
   obtain ⟨a,ha,rfl⟩:=mem_map.mp hi;obtain ⟨b,hb,rfl⟩:=mem_map.mp hj
   exact q a ha b hb ((gp a b).mp e)
  have f:5*(∑ i∈I.map P.toEmbedding,w i)≤2:=indep _ jn
  unfold v;rw[sum_map]at f;exact f
 have hmax:101≤1000*v (c 0):=by
  push Not at nonuniform
  obtain ⟨i,hi⟩:=nonuniform
  have j:=mx (P.symm i)
  rw[Equiv.apply_symm_apply]at j
  unfold v;linarith
 have havehalf:∃ s : Fin 16 → ℝ, (∀ i, 0≤ s i ∧ s i≤ v i) ∧
    (∑i,s i)=1/2 ∧ 25*(∑i,∑j,if R i j then s i*s j else 0)≤1:=by
  by_cases sm:50*(v 0+v 4+v 9+v 2+v 5+v 10)≤1
  · exact h2 v vn norm vi dom sm
  · exact h3 v vn norm vi (fun i=>cap (P i)) hmax mx ord dom root (le_of_not_ge sm)
 obtain ⟨s,bd,sz,pay⟩:=havehalf
 let t:=fun i:Fin 16=> s (P.symm i)
 refine ⟨t,fun i=>⟨(bd (P.symm i)).1,?_⟩,?_,?_⟩
 · simpa only[v,Equiv.apply_symm_apply]using (bd (P.symm i)).2
 · unfold t;rw[Equiv.sum_comp P.symm s,sz]
 · have inv:∀i j,R (P.symm i) (P.symm j) ↔ R i j:=by
    intro i j;simpa only[Equiv.apply_symm_apply]using (gp (P.symm i) (P.symm j)).symm
   have e:(∑i,∑j,if R i j then t i*t j else 0)=(∑i,∑j,if R i j then s i*s j else 0):=by
    unfold t
    calc _=(∑i,∑j,if R (P.symm i) (P.symm j) then s (P.symm i)*s (P.symm j) else 0):=by simp only[inv]
         _=(∑i,∑j,if R (P.symm i) j then s (P.symm i)*s j else 0):=sum_congr rfl fun i _=> Equiv.sum_comp P.symm (fun j=> if R (P.symm i) j then s (P.symm i)*s j else 0)
         _=_:=Equiv.sum_comp P.symm (fun i=>∑j,if R i j then s i*s j else 0)
   change 25*(∑i,∑j,if R i j then t i*t j else 0)≤1
   rwa[e]
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H1_R1_H3_R1
