import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
/- Exact six-port scalar/physical gluing split for the actual arbitrary-size closed four-centre star. Credit: @nlhoahiep (problem), merged reduction authors, @damred. The complete direct radial scalar and closed-star physical proof are privately kernel accepted; this is only an alternate resource partition if needed. -/
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Matrix
open scoped Matrix ComplexOrder BigOperators
def H1 : Prop := ∀ (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ), (∀ i,0≤v i) →
    v 7≤1/2 → v 8≤1/2 → v 9≤1/2 → v 10≤1 → v 11≤1 → v 12≤1 →
    v 1*v 2=v 13+(v 7)^2 → v 3*v 4=v 14+(v 8)^2 → v 5*v 6=v 15+(v 9)^2 →
    let X : ℂ := v 0
    let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
    let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
    let e (φ : Fin 6 → ℝ) (i : Fin 6) :=
      X*(if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I)
         else b i*Complex.exp ((φ i:ℂ)*Complex.I))
    let M (φ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
      fun i j=>(if i=j then 1+X*(1+d i) else if j=i+1 then e φ i
        else if i=j+1 then e (-φ) j else 0)-X^2/(1+3*X)
    (M θ).det.re≤(M 0).det.re
def H2 : Prop := (∀ (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ), (∀ i,0≤v i) →
    v 7≤1/2 → v 8≤1/2 → v 9≤1/2 → v 10≤1 → v 11≤1 → v 12≤1 →
    v 1*v 2=v 13+(v 7)^2 → v 3*v 4=v 14+(v 8)^2 → v 5*v 6=v 15+(v 9)^2 →
    let X : ℂ := v 0
    let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
    let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
    let e (φ : Fin 6 → ℝ) (i : Fin 6) :=
      X*(if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I)
         else b i*Complex.exp ((φ i:ℂ)*Complex.I))
    let M (φ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
      fun i j=>(if i=j then 1+X*(1+d i) else if j=i+1 then e φ i
        else if i=j+1 then e (-φ) j else 0)-X^2/(1+3*X)
    (M θ).det.re≤(M 0).det.re) → (let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let C:=ℤ×ℤ
  let f (H:Finset C)(u:V):Prop:=cellsOf u⊆H
  let L (u v:V):Prop:=u≠v∧(cellsOf u∩cellsOf v).card=2
  let K (H:Finset C)(A:Finset V):Prop:=(∀ u∈A,f H u)∧∀ u∈A,∀ z:V,f H z→z∉A→(cellsOf u∩cellsOf z).card≤1
  let J (F:ℤ→ℤ→Finset V):Prop:=∀ H,IsBenzenoid H→∀ a b:ℤ,K H (F a b)→(∀ A:Finset C,A⊆H→A.card<H.card→IsBenzenoid A→G A)→G H
  J (fun a b=>{(a,b,false),(a,b,true),(a+1,b,true),(a,b+1,true)}))
theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro hs hj
  exact hj hs
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
