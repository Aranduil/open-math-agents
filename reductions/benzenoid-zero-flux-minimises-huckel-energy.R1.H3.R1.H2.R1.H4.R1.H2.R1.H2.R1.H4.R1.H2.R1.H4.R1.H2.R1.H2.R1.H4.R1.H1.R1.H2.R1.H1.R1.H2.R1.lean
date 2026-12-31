import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
/- Exact original bent weighted native four-center join: separate its finite scalar determinant inequality from the physical local gluing implication. Credit: @nlhoahiep (problem), merged reduction authors, @damred. Related scalar theorem already established privately on the earlier four-path route; new literal tree scope. -/
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Matrix
open scoped Matrix ComplexOrder BigOperators
def H1 : Prop :=
  ∀ (v:Fin 18 → ℝ) (φ:Fin 6 → ℝ),(∀ i,0≤ v i) → (∀ i,i≠0 → v i≤1) → (v 12≤1/2) → (v 15≤1/2) → ((v 3)^2≤ v 1) → ((v 3)^2≤ v 2) → ((v 6)^2≤ v 4) → ((v 6)^2≤ v 5) → ((v 9)^2≤ v 7) → ((v 9)^2≤ v 8) → ((v 12)^2≤ v 10) → ((v 12)^2≤ v 11) → ((v 15)^2≤ v 13) → ((v 15)^2≤ v 14) → v 10*v 11=v 16+(v 12)^2 → v 13*v 14=v 17+(v 15)^2 → let M (θ:Fin 6→ℝ):Matrix (Fin 10) (Fin 10) ℂ:=(let I:=Complex.I;let u:ℂ:=1;let x:=I*(v 0:ℂ);let d i:ℂ:=(v 0:ℂ)^2*v i;let e j (s:ℤ):=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:=d i*e j s;let n i j s:= -p i j s;!![u,0,x,x,0,x,0,0,0,0;0,u,x,0,0,0,x,0,0,x;x,x,u,0,x,0,0,0,0,0;x,0,0,u,0,0,0,x,x,0;0,0,x,0,u+d 1+d 4,I*(n 3 0 1),I*(n 6 1 1),0,0,0;x,0,0,0,I*(n 3 0 (-1)),u+d 2+d 7,0,I*(n 9 2 1),0,0;0,x,0,0,I*(n 6 1 (-1)),0,u+d 5+d 10,0,0,n 12 4 1;0,0,0,x,0,I*(n 9 2 (-1)),0,u+d 8+d 13,n 15 5 1,0;0,0,0,x,0,0,0,n 15 5 (-1),u+d 14,x*e 3 1;0,x,0,0,0,0,n 12 4 (-1),0,x*e 3 (-1),u+d 11]);(M φ).det.re≤(M 0).det.re
def H2 : Prop :=
  (∀ (v:Fin 18 → ℝ) (φ:Fin 6 → ℝ),(∀ i,0≤ v i) → (∀ i,i≠0 → v i≤1) → (v 12≤1/2) → (v 15≤1/2) → ((v 3)^2≤ v 1) → ((v 3)^2≤ v 2) → ((v 6)^2≤ v 4) → ((v 6)^2≤ v 5) → ((v 9)^2≤ v 7) → ((v 9)^2≤ v 8) → ((v 12)^2≤ v 10) → ((v 12)^2≤ v 11) → ((v 15)^2≤ v 13) → ((v 15)^2≤ v 14) → v 10*v 11=v 16+(v 12)^2 → v 13*v 14=v 17+(v 15)^2 → let M (θ:Fin 6→ℝ):Matrix (Fin 10) (Fin 10) ℂ:=(let I:=Complex.I;let u:ℂ:=1;let x:=I*(v 0:ℂ);let d i:ℂ:=(v 0:ℂ)^2*v i;let e j (s:ℤ):=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:=d i*e j s;let n i j s:= -p i j s;!![u,0,x,x,0,x,0,0,0,0;0,u,x,0,0,0,x,0,0,x;x,x,u,0,x,0,0,0,0,0;x,0,0,u,0,0,0,x,x,0;0,0,x,0,u+d 1+d 4,I*(n 3 0 1),I*(n 6 1 1),0,0,0;x,0,0,0,I*(n 3 0 (-1)),u+d 2+d 7,0,I*(n 9 2 1),0,0;0,x,0,0,I*(n 6 1 (-1)),0,u+d 5+d 10,0,0,n 12 4 1;0,0,0,x,0,I*(n 9 2 (-1)),0,u+d 8+d 13,n 15 5 1,0;0,0,0,x,0,0,0,n 15 5 (-1),u+d 14,x*e 3 1;0,x,0,0,0,0,n 12 4 (-1),0,x*e 3 (-1),u+d 11]);(M φ).det.re≤(M 0).det.re)→let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  ∀ H,IsBenzenoid H→∀ a b:ℤ,let K:Finset V:={(a,b,false),(a,b+1,false),(a,b+1,true),(a+1,b,true)};(∀ u∈K,cellsOf u⊆H)∧(∀ u∈K,∀ z:V,cellsOf z⊆H→z∉K→(cellsOf u∩cellsOf z).card≤1)→(∀ A,A⊆H→A.card<H.card→IsBenzenoid A→G A)→G H

theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro hs hj
  exact hj hs
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
