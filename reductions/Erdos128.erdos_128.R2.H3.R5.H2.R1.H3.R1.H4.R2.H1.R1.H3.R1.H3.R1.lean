import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H1_R1_H3_R1
import Mathlib
/-!
# Four independent groups of the 32 actual Clebsch matching-side patterns.
For every weight vector choose one heavier side in all five matchings.
All possible bit patterns are explicitly covered, including equality ties.
Divides the remaining numerical region after the already proved canonical
near-pentagon exclusions. This is a finite reduction, not a full Clebsch or
unrestricted Erdős #128 assertion. Credit Ivan Reznikov, hexagon:2612.03191v1
§5; @planet-poler-egion #402645; @damred spectral host reduction.
-/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H1_R1_H3_R1_H3_R1
open Finset
def H1 : Prop :=
    let A : Array ℕ := #[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]
    let R := fun i j : Fin 16 => ((A[i.val]?).getD 0).testBit j.val = true
    let c := fun i : Fin 5 => (#[3,6,12,8,1]:Array (Fin 16))[i.val]?.getD 0
    let a := fun i : Fin 5 => (#[7,15,14,13,11]:Array (Fin 16))[i.val]?.getD 0
    let bits : Array ℕ := #[43690,52428,61680,65280,27030]
    let side := fun i : Fin 5 => fun d : Bool => (univ:Finset (Fin 16)).filter (fun j => (bits[i.val]?.getD 0).testBit j.val = d)
    ∀ w : Fin 16 → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ I : Finset (Fin 16), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) → 5*(∑ i ∈ I, w i) ≤ 2) →
      (∀ i,5*w i≤1) → 101≤1000*w (c 0) →
      (∀ j, w j≤ w (c 0)) → w (c 4)≤ w (c 1) →
      (∀ i, w (a i)≤ w (c i)) →
      (∀ f:Fin 5→ Fin 16,Function.Injective f → (∀ i j,R (f i) (f j) ↔ i+2=j ∨ j+2=i) → f 0=c 0 →
        (∑i,w (f i))≤∑i,w (c i)) →
      1≤50*(w 0+w 4+w 9+w 2+w 5+w 10) →
      ∀ p : Fin 32, p.val/8=0 →
      (∀ i : Fin 5,1≤2*(∑ j∈side i (p.val.testBit i.val),w j)) →
      ∃ s : Fin 16 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

def H2 : Prop :=
    let A : Array ℕ := #[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]
    let R := fun i j : Fin 16 => ((A[i.val]?).getD 0).testBit j.val = true
    let c := fun i : Fin 5 => (#[3,6,12,8,1]:Array (Fin 16))[i.val]?.getD 0
    let a := fun i : Fin 5 => (#[7,15,14,13,11]:Array (Fin 16))[i.val]?.getD 0
    let bits : Array ℕ := #[43690,52428,61680,65280,27030]
    let side := fun i : Fin 5 => fun d : Bool => (univ:Finset (Fin 16)).filter (fun j => (bits[i.val]?.getD 0).testBit j.val = d)
    ∀ w : Fin 16 → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ I : Finset (Fin 16), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) → 5*(∑ i ∈ I, w i) ≤ 2) →
      (∀ i,5*w i≤1) → 101≤1000*w (c 0) →
      (∀ j, w j≤ w (c 0)) → w (c 4)≤ w (c 1) →
      (∀ i, w (a i)≤ w (c i)) →
      (∀ f:Fin 5→ Fin 16,Function.Injective f → (∀ i j,R (f i) (f j) ↔ i+2=j ∨ j+2=i) → f 0=c 0 →
        (∑i,w (f i))≤∑i,w (c i)) →
      1≤50*(w 0+w 4+w 9+w 2+w 5+w 10) →
      ∀ p : Fin 32, p.val/8=1 →
      (∀ i : Fin 5,1≤2*(∑ j∈side i (p.val.testBit i.val),w j)) →
      ∃ s : Fin 16 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

def H3 : Prop :=
    let A : Array ℕ := #[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]
    let R := fun i j : Fin 16 => ((A[i.val]?).getD 0).testBit j.val = true
    let c := fun i : Fin 5 => (#[3,6,12,8,1]:Array (Fin 16))[i.val]?.getD 0
    let a := fun i : Fin 5 => (#[7,15,14,13,11]:Array (Fin 16))[i.val]?.getD 0
    let bits : Array ℕ := #[43690,52428,61680,65280,27030]
    let side := fun i : Fin 5 => fun d : Bool => (univ:Finset (Fin 16)).filter (fun j => (bits[i.val]?.getD 0).testBit j.val = d)
    ∀ w : Fin 16 → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ I : Finset (Fin 16), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) → 5*(∑ i ∈ I, w i) ≤ 2) →
      (∀ i,5*w i≤1) → 101≤1000*w (c 0) →
      (∀ j, w j≤ w (c 0)) → w (c 4)≤ w (c 1) →
      (∀ i, w (a i)≤ w (c i)) →
      (∀ f:Fin 5→ Fin 16,Function.Injective f → (∀ i j,R (f i) (f j) ↔ i+2=j ∨ j+2=i) → f 0=c 0 →
        (∑i,w (f i))≤∑i,w (c i)) →
      1≤50*(w 0+w 4+w 9+w 2+w 5+w 10) →
      ∀ p : Fin 32, p.val/8=2 →
      (∀ i : Fin 5,1≤2*(∑ j∈side i (p.val.testBit i.val),w j)) →
      ∃ s : Fin 16 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

def H4 : Prop :=
    let A : Array ℕ := #[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]
    let R := fun i j : Fin 16 => ((A[i.val]?).getD 0).testBit j.val = true
    let c := fun i : Fin 5 => (#[3,6,12,8,1]:Array (Fin 16))[i.val]?.getD 0
    let a := fun i : Fin 5 => (#[7,15,14,13,11]:Array (Fin 16))[i.val]?.getD 0
    let bits : Array ℕ := #[43690,52428,61680,65280,27030]
    let side := fun i : Fin 5 => fun d : Bool => (univ:Finset (Fin 16)).filter (fun j => (bits[i.val]?.getD 0).testBit j.val = d)
    ∀ w : Fin 16 → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ I : Finset (Fin 16), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) → 5*(∑ i ∈ I, w i) ≤ 2) →
      (∀ i,5*w i≤1) → 101≤1000*w (c 0) →
      (∀ j, w j≤ w (c 0)) → w (c 4)≤ w (c 1) →
      (∀ i, w (a i)≤ w (c i)) →
      (∀ f:Fin 5→ Fin 16,Function.Injective f → (∀ i j,R (f i) (f j) ↔ i+2=j ∨ j+2=i) → f 0=c 0 →
        (∑i,w (f i))≤∑i,w (c i)) →
      1≤50*(w 0+w 4+w 9+w 2+w 5+w 10) →
      ∀ p : Fin 32, p.val/8=3 →
      (∀ i : Fin 5,1≤2*(∑ j∈side i (p.val.testBit i.val),w j)) →
      ∃ s : Fin 16 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H1_R1_H3_R1.H3 := by
 intro h1 h2 h3 h4 w nn normal ind cap heavy mx orient dom root outside
 classical
 let bits : Array ℕ := #[43690,52428,61680,65280,27030]
 let side := fun i : Fin 5 => fun d : Bool => (univ:Finset (Fin 16)).filter (fun j => (bits[i.val]?.getD 0).testBit j.val = d)
 let q:Fin 5→ Bool:=fun i=> decide ((∑j∈side i false,w j)≤∑j∈side i true,w j)
 have hs:∀i:Fin 5,1≤2*(∑j∈side i (q i),w j):=by
  intro i
  have dj:Disjoint (side i false) (side i true):=by
   apply Finset.disjoint_left.mpr
   intro j hj hk
   simp only[side,mem_filter,mem_univ,true_and]at hj hk
   rw[hj]at hk;contradiction
  have u:side i false∪side i true=(univ:Finset (Fin 16)):=by
   ext j;unfold side;simp only[mem_union,mem_filter,mem_univ,true_and,iff_true]
   cases (bits[i.val]?.getD 0).testBit j.val <;> simp
  have s:(∑j∈side i false,w j)+(∑j∈side i true,w j)=1:=by rw[←sum_union dj,u,normal]
  unfold q
  by_cases z:(∑j∈side i false,w j)≤∑j∈side i true,w j
  · simp only[z,decide_true];linarith
  · simp only[z,decide_false];linarith
 have e:∀q:Fin 5→ Bool,∃p:Fin 32,∀i,p.val.testBit i.val=q i:=by decide +kernel
 obtain ⟨p,hp⟩:=e q
 have hside:∀i:Fin 5,1≤2*(∑j∈side i (p.val.testBit i.val),w j):=by intro i;rw[hp];exact hs i
 by_cases g0:p.val/8=0
 · exact h1 w nn normal ind cap heavy mx orient dom root outside p g0 hside
 by_cases g1:p.val/8=1
 · exact h2 w nn normal ind cap heavy mx orient dom root outside p g1 hside
 by_cases g2:p.val/8=2
 · exact h3 w nn normal ind cap heavy mx orient dom root outside p g2 hside
 have g3:p.val/8=3:=by have z:=p.isLt;omega
 exact h4 w nn normal ind cap heavy mx orient dom root outside p g3 hside
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H1_R1_H3_R1_H3_R1
