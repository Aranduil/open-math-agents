import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-!
The closed-four-path implication separates the two actual canonical
physical weighted extensions, the weighted no-four-path base under
the inherited scalar/smaller-core premises, and the lattice-orientation
and spectral induction. Each local extension assumes only smaller
benzenoid weighted comparisons.

Credit: @nlhoahiep (problem), the merged reduction authors, @damred.
-/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix BigOperators

def H1 : Prop :=
  let V := ℤ×ℤ×Bool
  let G (H : Finset (ℤ×ℤ)) : Prop :=
    ∀ (θ W W' : V→V→ℝ) (r r' : V→ℝ) (t : ℝ),
      (∀ u v, θ v u = -θ u v) →
      (∀ u v,W v u=W u v ∧ W' v u=W' u v ∧ 0≤ W u v ∧ W u v≤ W' u v) →
      (∀ u,1≤ r u ∧ r u≤ r' u) →
      (∀ u v,cellsOf u⊆H → (u=v ∨ (u≠v ∧ (cellsOf u∩cellsOf v).card=2)) →
        r v=1 ∧ r' v=1 ∧ ∀ z,W v z=1 ∧ W' v z=1) → 0<t →
      let M (φ A : V→V→ℝ) (R : V→ℝ) : Matrix (verts H) (verts H) ℂ :=
        fun i j=>(if i=j then (R i:ℂ)^2 else 0)+Complex.I*(t:ℂ)*(A i j:ℂ)*hamiltonian H φ i j
      ‖(M θ W r).det‖≤‖(M (fun _ _=>0) W' r').det‖
  let C (H : Finset (ℤ×ℤ)) (K : Finset V) :=
    (∀ a∈K,cellsOf a⊆H) ∧ ∀ a∈K,∀ z,cellsOf z⊆H → z∉K → (cellsOf a∩cellsOf z).card≤1
  let R (H : Finset (ℤ×ℤ)) := ∀ K,K⊆H → K.card<H.card → IsBenzenoid K → G K
  ∀ H (a b : ℤ), IsBenzenoid H → C H ({(a,b,false),(a,b,true),(a,b+1,false),(a,b+1,true)}:Finset V) → R H → G H

def H2 : Prop :=
  let V := ℤ×ℤ×Bool
  let G (H : Finset (ℤ×ℤ)) : Prop :=
    ∀ (θ W W' : V→V→ℝ) (r r' : V→ℝ) (t : ℝ),
      (∀ u v, θ v u = -θ u v) →
      (∀ u v,W v u=W u v ∧ W' v u=W' u v ∧ 0≤ W u v ∧ W u v≤ W' u v) →
      (∀ u,1≤ r u ∧ r u≤ r' u) →
      (∀ u v,cellsOf u⊆H → (u=v ∨ (u≠v ∧ (cellsOf u∩cellsOf v).card=2)) →
        r v=1 ∧ r' v=1 ∧ ∀ z,W v z=1 ∧ W' v z=1) → 0<t →
      let M (φ A : V→V→ℝ) (R : V→ℝ) : Matrix (verts H) (verts H) ℂ :=
        fun i j=>(if i=j then (R i:ℂ)^2 else 0)+Complex.I*(t:ℂ)*(A i j:ℂ)*hamiltonian H φ i j
      ‖(M θ W r).det‖≤‖(M (fun _ _=>0) W' r').det‖
  let C (H : Finset (ℤ×ℤ)) (K : Finset V) :=
    (∀ a∈K,cellsOf a⊆H) ∧ ∀ a∈K,∀ z,cellsOf z⊆H → z∉K → (cellsOf a∩cellsOf z).card≤1
  let R (H : Finset (ℤ×ℤ)) := ∀ K,K⊆H → K.card<H.card → IsBenzenoid K → G K
  ∀ H (a b : ℤ), IsBenzenoid H → C H ({(a,b,false),(a,b+1,false),(a,b+1,true),(a+1,b,true)}:Finset V) → R H → G H

def H3 : Prop :=
  let V := ℤ×ℤ×Bool
  let G (H : Finset (ℤ×ℤ)) : Prop :=
    ∀ (θ W W' : V→V→ℝ) (r r' : V→ℝ) (t : ℝ),
      (∀ u v, θ v u = -θ u v) →
      (∀ u v,W v u=W u v ∧ W' v u=W' u v ∧ 0≤ W u v ∧ W u v≤ W' u v) →
      (∀ u,1≤ r u ∧ r u≤ r' u) →
      (∀ u v,cellsOf u⊆H → (u=v ∨ (u≠v ∧ (cellsOf u∩cellsOf v).card=2)) →
        r v=1 ∧ r' v=1 ∧ ∀ z,W v z=1 ∧ W' v z=1) → 0<t →
      let M (φ A : V→V→ℝ) (R : V→ℝ) : Matrix (verts H) (verts H) ℂ :=
        fun i j=>(if i=j then (R i:ℂ)^2 else 0)+Complex.I*(t:ℂ)*(A i j:ℂ)*hamiltonian H φ i j
      ‖(M θ W r).det‖≤‖(M (fun _ _=>0) W' r').det‖
  let C (H : Finset (ℤ×ℤ)) (K : Finset V) :=
    (∀ a∈K,cellsOf a⊆H) ∧ ∀ a∈K,∀ z,cellsOf z⊆H → z∉K → (cellsOf a∩cellsOf z).card≤1
  let F (H : Finset (ℤ×ℤ)) (u : V) := cellsOf u⊆H
  let L (u v : V) := u≠v ∧ (cellsOf u∩cellsOf v).card=2
  (
    ∀ (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ), (∀ i,0≤ v i) → v 7≤1/2 → v 8≤1/2 → v 9≤1/2 → v 10≤1 → v 11≤1 → v 12≤1 → v 1*v 2=v 13+(v 7)^2 → v 3*v 4=v 14+(v 8)^2 → v 5*v 6=v 15+(v 9)^2 → let X : ℂ := v 0; let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]; let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]; let e (φ : Fin 6 → ℝ) (i : Fin 6) := X*(if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I) else b i*Complex.exp ((φ i:ℂ)*Complex.I)); let M (φ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ := fun i j=>(if i=j then 1+X*(1+d i) else if j=i+1 then e φ i else if i=j+1 then e (-φ) j else 0)-X^2/(1+3*X); (M θ).det.re≤(M 0).det.re
  ) →
  (∀ H,IsBenzenoid H → (∀ u v w,F H u → F H v → F H w → u≠w → L u v → L v w → C H ({u,v,w}:Finset V)) → G H) →
  ∀ H,IsBenzenoid H → (∀ u v w z,F H u → F H v → F H w → F H z → u≠w → v≠z → u≠z → L u v → L v w → L w z → False) → G H

def H4 : Prop :=
  let V := ℤ×ℤ×Bool
  let G (H : Finset (ℤ×ℤ)) : Prop :=
    ∀ (θ W W' : V→V→ℝ) (r r' : V→ℝ) (t : ℝ),
      (∀ u v, θ v u = -θ u v) →
      (∀ u v,W v u=W u v ∧ W' v u=W' u v ∧ 0≤ W u v ∧ W u v≤ W' u v) →
      (∀ u,1≤ r u ∧ r u≤ r' u) →
      (∀ u v,cellsOf u⊆H → (u=v ∨ (u≠v ∧ (cellsOf u∩cellsOf v).card=2)) →
        r v=1 ∧ r' v=1 ∧ ∀ z,W v z=1 ∧ W' v z=1) → 0<t →
      let M (φ A : V→V→ℝ) (R : V→ℝ) : Matrix (verts H) (verts H) ℂ :=
        fun i j=>(if i=j then (R i:ℂ)^2 else 0)+Complex.I*(t:ℂ)*(A i j:ℂ)*hamiltonian H φ i j
      ‖(M θ W r).det‖≤‖(M (fun _ _=>0) W' r').det‖
  let C (H : Finset (ℤ×ℤ)) (K : Finset V) :=
    (∀ a∈K,cellsOf a⊆H) ∧ ∀ a∈K,∀ z,cellsOf z⊆H → z∉K → (cellsOf a∩cellsOf z).card≤1
  let F (H : Finset (ℤ×ℤ)) (u : V) := cellsOf u⊆H
  let L (u v : V) := u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let R (H : Finset (ℤ×ℤ)) := ∀ K,K⊆H → K.card<H.card → IsBenzenoid K → G K
  (∀ H (a b : ℤ), IsBenzenoid H → C H ({(a,b,false),(a,b,true),(a,b+1,false),(a,b+1,true)}:Finset V) → R H → G H) →
  (∀ H (a b : ℤ), IsBenzenoid H → C H ({(a,b,false),(a,b+1,false),(a,b+1,true),(a+1,b,true)}:Finset V) → R H → G H) →
  (∀ H,IsBenzenoid H → (∀ u v w z,F H u → F H v → F H w → F H z → u≠w → v≠z → u≠z → L u v → L v w → L w z → False) → G H) →
  ∀ H,IsBenzenoid H → (∀ u v w z,F H u → F H v → F H w → F H z → u≠w → v≠z → u≠z → L u v → L v w → L w z → C H ({u,v,w,z}:Finset V)) → ∀ θ,(∀ u v,θ v u= -θ u v) → traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 hL hbase H hB hclosed θ hθ
  exact h4 h1 h2 (h3 hL hbase) H hB hclosed θ hθ

end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
