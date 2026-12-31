import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib
/-! The exact original sparse twelve-vertex scalar and genuine native weighted physical join. All original matrix entries and both PSD slacks retained. Credit: @nlhoahiep (problem), merged reduction authors, @damred. -/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Matrix
open scoped Matrix ComplexOrder BigOperators
def H1 : Prop :=
  ∀ (v:Fin 18→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→(∀ q∈([(1,3),(2,3),(4,6),(5,6),(10,12),(11,12),(13,15),(14,15)]:List (Fin 18×Fin 18)),(v q.2)^2≤v q.1)→(∀ i,i≠0→v i≤((if i=3∨i=15 then 1/2 else 1:ℚ):ℝ))→v 1*v 2=v 16+(v 3)^2→v 13*v 14=v 17+(v 15)^2→let M (φ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 18):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*φ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0;(M φ).det.re≤(M 0).det.re

def H2 : Prop :=
  (∀ (v:Fin 18→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→(∀ q∈([(1,3),(2,3),(4,6),(5,6),(10,12),(11,12),(13,15),(14,15)]:List (Fin 18×Fin 18)),(v q.2)^2≤v q.1)→(∀ i,i≠0→v i≤((if i=3∨i=15 then 1/2 else 1:ℚ):ℝ))→v 1*v 2=v 16+(v 3)^2→v 13*v 14=v 17+(v 15)^2→let M (φ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 18):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*φ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0;(M φ).det.re≤(M 0).det.re) → (let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let J (S : ℤ→ℤ→Finset V):Prop:=∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,let A:Finset V:=S a b;((∀ u∈A,cellsOf u⊆H)∧∀ u∈A,∀ z:V,cellsOf z⊆H→z∉A→(cellsOf u∩cellsOf z).card≤1)→(∀ K:Finset (ℤ×ℤ),K⊆H→K.card<H.card→IsBenzenoid K→G K)→G H
  J (fun a b:ℤ=>{(a,b,true),(a,b,false),(a+1,b,true),(a+1,b,false),(a+2,b,true)}))

theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := fun a b => b a
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
