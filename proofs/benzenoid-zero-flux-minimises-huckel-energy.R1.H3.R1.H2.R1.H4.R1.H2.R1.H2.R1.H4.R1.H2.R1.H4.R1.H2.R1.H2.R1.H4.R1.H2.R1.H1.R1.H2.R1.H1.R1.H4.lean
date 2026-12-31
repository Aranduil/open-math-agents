import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
/-! Exact original normalized weighted PathA/B physical cofactor gap and independent PSD cone. Credit: @nlhoahiep (problem), merged reduction authors, @damred; prior credited @yhay81 and @SirMacke analytic/topological helpers preserved. Private exact kernel receipt graph; this prospective standalone must pass official current-main scope separately. -/

section
/-!
Separate the full closed-five family, including both native simple five-path
representatives as well as native forks, from genuinely nonclosed higher
components. The first hypothesis permits arbitrary physical size and all
antisymmetric phases.
Credit: @nlhoahiep (problem), the merged reduction authors, @damred.
-/
namespace Astra2.ExtendedClosedFiveComplementV1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

def ParentLiteral : Prop :=
  let V := ℤ×ℤ×Bool
  let F (H : Finset (ℤ×ℤ)) (u:V) : Prop := cellsOf u⊆H
  let L (u v:V) : Prop := u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop := (∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z → z∉K → (cellsOf a∩cellsOf z).card≤1
  let E (H:Finset (ℤ×ℤ)):Prop := ∀ u v w z p,F H u→F H v→F H w→F H z→F H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→C H ({u,v,w,z,p}:Finset V)
  let N (H:Finset (ℤ×ℤ)):Prop := ∀ u v w z p,F H u→F H v→F H w→F H z→F H p→u≠w→v≠z→w≠p→u≠p→L u v→L v w→L w z→L z p→False
  ∀ H,IsBenzenoid H→7≤H.card→(8≤H.card∨27≤(verts H).card)→
    (∃ u v:V,u≠v ∧ F H u ∧ F H v)→
    (¬∃ u v:V,F H u ∧ F H v ∧ L u v ∧ ∀ w,F H w→w=u∨w=v)→
    (∃ u v:V,F H u∧F H v∧u≠v∧2≤(cellsOf u∩cellsOf v).card)→
    ¬(∀ u v:V,F H u→F H v→L u v→∀ w,F H w→w≠u→w≠v→(cellsOf u∩cellsOf w).card≤1 ∧ (cellsOf v∩cellsOf w).card≤1)→
    ¬(∀ u v w:V,F H u→F H v→F H w→u≠w→L u v→L v w→C H ({u,v,w}:Finset V))→
    ¬(∀ u v w z:V,F H u→F H v→F H w→F H z→u≠w→v≠z→u≠z→L u v→L v w→L w z→C H ({u,v,w,z}:Finset V))→
    ¬(E H ∧ N H)→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→(∀ u v,-Real.pi≤θ u v ∧ θ u v≤Real.pi)→traceAbs (hamiltonian H θ)≤traceAbs (hamiltonian H fun _ _=>0)

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

def H1 : Prop :=
  let V := ℤ×ℤ×Bool
  let F (H : Finset (ℤ×ℤ)) (u:V) : Prop := cellsOf u⊆H
  let L (u v:V) : Prop := u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop := (∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z → z∉K → (cellsOf a∩cellsOf z).card≤1
  let E (H:Finset (ℤ×ℤ)):Prop := ∀ u v w z p,F H u→F H v→F H w→F H z→F H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→C H ({u,v,w,z,p}:Finset V)
  ∀ H,IsBenzenoid H→E H→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

def H2 : Prop :=
  let V := ℤ×ℤ×Bool
  let F (H : Finset (ℤ×ℤ)) (u:V) : Prop := cellsOf u⊆H
  let L (u v:V) : Prop := u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop := (∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z → z∉K → (cellsOf a∩cellsOf z).card≤1
  let E (H:Finset (ℤ×ℤ)):Prop := ∀ u v w z p,F H u→F H v→F H w→F H z→F H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→C H ({u,v,w,z,p}:Finset V)
  ∀ H,IsBenzenoid H→7≤H.card→(8≤H.card∨27≤(verts H).card)→
    (∃ u v:V,u≠v ∧ F H u ∧ F H v)→
    (¬∃ u v:V,F H u ∧ F H v ∧ L u v ∧ ∀ w,F H w→w=u∨w=v)→
    (∃ u v:V,F H u∧F H v∧u≠v∧2≤(cellsOf u∩cellsOf v).card)→
    ¬(∀ u v:V,F H u→F H v→L u v→∀ w,F H w→w≠u→w≠v→(cellsOf u∩cellsOf w).card≤1 ∧ (cellsOf v∩cellsOf w).card≤1)→
    ¬(∀ u v w:V,F H u→F H v→F H w→u≠w→L u v→L v w→C H ({u,v,w}:Finset V))→
    ¬(∀ u v w z:V,F H u→F H v→F H w→F H z→u≠w→v≠z→u≠z→L u v→L v w→L w z→C H ({u,v,w,z}:Finset V))→
    ¬E H→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→(∀ u v,-Real.pi≤θ u v ∧ θ u v≤Real.pi)→traceAbs (hamiltonian H θ)≤traceAbs (hamiltonian H fun _ _=>0)

theorem main : H1 → H2 → ParentLiteral := by
  intro h1 h2 H hb hsize hlarge hm hno hAdj hNM h3 h4 hEN θ hs hbd
  unfold H1 at h1
  unfold H2 at h2
  dsimp only at h1 h2
  let V := ℤ×ℤ×Bool
  let F (H : Finset (ℤ×ℤ)) (u:V) : Prop := cellsOf u⊆H
  let L (u v:V) : Prop := u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop := (∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z → z∉K → (cellsOf a∩cellsOf z).card≤1
  let E (H:Finset (ℤ×ℤ)):Prop := ∀ u v w z p,F H u→F H v→F H w→F H z→F H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→C H ({u,v,w,z,p}:Finset V)
  by_cases h : E H
  · exact h1 H hb h θ hs
  · exact h2 H hb hsize hlarge hm hno hAdj hNM h3 h4 h θ hs hbd

end Astra2.ExtendedClosedFiveComplementV1
end

section
/-! The three literal native weighted joining theorems, for PathA, PathB and ForkA, plus the original arbitrary-size induction converting all three loaded inequalities to physical Hückel-energy minimization. Credit: @nlhoahiep (problem), merged reduction authors, @damred. -/
namespace Astra2.ExtendedClosedFiveNativeSplitV1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix

def H1 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let J (S : ℤ→ℤ→Finset V):Prop:=∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,let A:Finset V:=S a b;((∀ u∈A,cellsOf u⊆H)∧∀ u∈A,∀ z:V,cellsOf z⊆H→z∉A→(cellsOf u∩cellsOf z).card≤1)→(∀ K:Finset (ℤ×ℤ),K⊆H→K.card<H.card→IsBenzenoid K→G K)→G H
  J (fun a b:ℤ=>{(a,b,true),(a,b,false),(a+1,b,true),(a+1,b,false),(a+1,b+1,true)})

def H2 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let J (S : ℤ→ℤ→Finset V):Prop:=∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,let A:Finset V:=S a b;((∀ u∈A,cellsOf u⊆H)∧∀ u∈A,∀ z:V,cellsOf z⊆H→z∉A→(cellsOf u∩cellsOf z).card≤1)→(∀ K:Finset (ℤ×ℤ),K⊆H→K.card<H.card→IsBenzenoid K→G K)→G H
  J (fun a b:ℤ=>{(a,b,true),(a,b,false),(a+1,b,true),(a+1,b,false),(a+2,b,true)})

def H3 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let J (S : ℤ→ℤ→Finset V):Prop:=∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,let A:Finset V:=S a b;((∀ u∈A,cellsOf u⊆H)∧∀ u∈A,∀ z:V,cellsOf z⊆H→z∉A→(cellsOf u∩cellsOf z).card≤1)→(∀ K:Finset (ℤ×ℤ),K⊆H→K.card<H.card→IsBenzenoid K→G K)→G H
  J (fun a b:ℤ=>{(a,b,true),(a,b,false),(a+1,b,true),(a,b+1,true),(a+1,b,false)})

def H4 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let J (S : ℤ→ℤ→Finset V):Prop:=∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,let A:Finset V:=S a b;((∀ u∈A,cellsOf u⊆H)∧∀ u∈A,∀ z:V,cellsOf z⊆H→z∉A→(cellsOf u∩cellsOf z).card≤1)→(∀ K:Finset (ℤ×ℤ),K⊆H→K.card<H.card→IsBenzenoid K→G K)→G H
  J (fun a b:ℤ=>{(a,b,true),(a,b,false),(a+1,b,true),(a+1,b,false),(a+1,b+1,true)})→
  J (fun a b:ℤ=>{(a,b,true),(a,b,false),(a+1,b,true),(a+1,b,false),(a+2,b,true)})→
  J (fun a b:ℤ=>{(a,b,true),(a,b,false),(a+1,b,true),(a,b+1,true),(a+1,b,false)})→
  (let V := ℤ×ℤ×Bool
  let F (H : Finset (ℤ×ℤ)) (u:V) : Prop := cellsOf u⊆H
  let L (u v:V) : Prop := u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop := (∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z → z∉K → (cellsOf a∩cellsOf z).card≤1
  let E (H:Finset (ℤ×ℤ)):Prop := ∀ u v w z p,F H u→F H v→F H w→F H z→F H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→C H ({u,v,w,z,p}:Finset V)
  ∀ H,IsBenzenoid H→E H→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0))

theorem main : H1 → H2 → H3 → H4 → Astra2.ExtendedClosedFiveComplementV1.H1 := by
  intro a b c d
  exact d a b c
end Astra2.ExtendedClosedFiveNativeSplitV1
end

section
namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Matrix
open scoped Matrix ComplexOrder BigOperators
noncomputable def compactMatrix (v:Fin 18→ℝ) (φ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ :=
  fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 18):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*φ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0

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

theorem main : H1 → H2 → Astra2.ExtendedClosedFiveNativeSplitV1.H2 := fun a b => b a
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathBCompactNormalizedFourPartSplitV7
/-! Exact generic normalized determinant evaluation and independent zero-slack base plus the two original mixed-diagonal cofactor restorations. All actual weights, signs and PSD slack coordinates retained. Credit: @nlhoahiep (problem), merged reduction authors, @damred. -/
open Matrix MvPolynomial
open scoped Matrix BigOperators
private lemma literal_matrix_eval (v:Fin 18→ℝ)(φ:Fin 7→ℝ):
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 18):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  (P φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))=M φ := by
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 18):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  change (P φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))=M φ
  funext i j
  change MvPolynomial.eval (fun k=>(v k:ℂ)) (P φ i j)=M φ i j
  simp only [P,M]
  split <;> simp_all
  all_goals split <;> simp_all
  all_goals split <;> simp_all
private lemma literal_gap_eval (v:Fin 18→ℝ)(φ:Fin 7→ℝ):
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 18):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  (MvPolynomial.eval (fun i=>(v i:ℂ)) ((P 0).det-(P φ).det)).re=(M 0).det.re-(M φ).det.re := by
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 18):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  change (MvPolynomial.eval (fun i=>(v i:ℂ)) ((P 0).det-(P φ).det)).re=(M 0).det.re-(M φ).det.re
  rw [map_sub,RingHom.map_det,RingHom.map_det]
  change (((P 0).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det-
    ((P φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det).re=_
  have E0 := literal_matrix_eval v 0
  have Eφ := literal_matrix_eval v φ
  change ((P 0).map (MvPolynomial.eval (fun i=>(v i:ℂ))))=M 0 at E0
  change ((P φ).map (MvPolynomial.eval (fun i=>(v i:ℂ))))=M φ at Eφ
  rw [E0,Eφ,Complex.sub_re]
def H1 : Prop :=
  ∀ (g:MvPolynomial (Fin 18) ℂ)(v:Fin 18→ℝ),
    v 1*v 2=v 16+(v 3)^2→v 13*v 14=v 17+(v 15)^2→
  let k (e:Fin 18→₀ℕ)(i:Fin 18):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=13∨i=14 then min (e 13) (e 14) else 0
  (MvPolynomial.eval (fun i=>(v i:ℂ)) g).re=∑ e∈g.support,(g.coeff e).re*((∏ i,v i^(e i-k e i))*(v 16+(v 3)^2)^(min (e 1) (e 2))*(v 17+(v 15)^2)^(min (e 13) (e 14)))

def H2 : Prop :=
  ∀ (v:Fin 18→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→
    (∀ q∈([(1,3),(2,3),(4,6),(5,6),(10,12),(11,12),(13,15),(14,15)]:List (Fin 18×Fin 18)),(v q.2)^2≤v q.1)→
    (∀ i,i≠0→v i≤((if i=3∨i=15 then (1:ℚ)/2 else 1):ℝ))→
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  let g:=(P 0).det-(P φ).det
  let k (e:Fin 18→₀ℕ)(i:Fin 18):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=13∨i=14 then min (e 13) (e 14) else 0
  let F (w:Fin 18→ℝ):ℝ:=∑ e∈g.support,(g.coeff e).re*((∏ i,w i^(e i-k e i))*(w 16+(w 3)^2)^(min (e 1) (e 2))*(w 17+(w 15)^2)^(min (e 13) (e 14)))
  0≤F (fun i=>if i=16∨i=17 then 0 else v i)

def H3 : Prop :=
  ∀ (v:Fin 18→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→
    (∀ q∈([(1,3),(2,3),(4,6),(5,6),(10,12),(11,12),(13,15),(14,15)]:List (Fin 18×Fin 18)),(v q.2)^2≤v q.1)→
    (∀ i,i≠0→v i≤((if i=3∨i=15 then (1:ℚ)/2 else 1):ℝ))→
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  let g:=(P 0).det-(P φ).det
  let k (e:Fin 18→₀ℕ)(i:Fin 18):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=13∨i=14 then min (e 13) (e 14) else 0
  let F (w:Fin 18→ℝ):ℝ:=∑ e∈g.support,(g.coeff e).re*((∏ i,w i^(e i-k e i))*(w 16+(w 3)^2)^(min (e 1) (e 2))*(w 17+(w 15)^2)^(min (e 13) (e 14)))
  F (fun i=>if i=16∨i=17 then 0 else v i)≤F (fun i=>if i=17 then 0 else v i)

def H4 : Prop :=
  ∀ (v:Fin 18→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→
    (∀ q∈([(1,3),(2,3),(4,6),(5,6),(10,12),(11,12),(13,15),(14,15)]:List (Fin 18×Fin 18)),(v q.2)^2≤v q.1)→
    (∀ i,i≠0→v i≤((if i=3∨i=15 then (1:ℚ)/2 else 1):ℝ))→
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  let g:=(P 0).det-(P φ).det
  let k (e:Fin 18→₀ℕ)(i:Fin 18):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=13∨i=14 then min (e 13) (e 14) else 0
  let F (w:Fin 18→ℝ):ℝ:=∑ e∈g.support,(g.coeff e).re*((∏ i,w i^(e i-k e i))*(w 16+(w 3)^2)^(min (e 1) (e 2))*(w 17+(w 15)^2)^(min (e 13) (e 14)))
  F (fun i=>if i=17 then 0 else v i)≤F v

theorem main : H1 → H2 → H3 → H4 → Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2.H1 := by
  intro hnrm hbase hfirst hsecond v φ hn hl hc h0 h1
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  let g:=(P 0).det-(P φ).det
  have E := hnrm g v h0 h1
  have A := hbase v φ hn hl (by
    intro i hi
    by_cases h : i=3∨i=15 <;> simpa [h] using hc i hi)
  have B := hfirst v φ hn hl (by
    intro i hi
    by_cases h : i=3∨i=15 <;> simpa [h] using hc i hi)
  have C := hsecond v φ hn hl (by
    intro i hi
    by_cases h : i=3∨i=15 <;> simpa [h] using hc i hi)
  have G := (A.trans B).trans C
  have Q : 0≤(MvPolynomial.eval (fun i=>(v i:ℂ)) g).re := by
    rw [E]
    exact G
  have L := literal_gap_eval v φ
  have L' : (MvPolynomial.eval (fun i=>(v i:ℂ)) g).re=_ := L
  rw [L'] at Q
  exact sub_nonneg.mp Q
end Astra2.ExtendedClosedFivePathBCompactNormalizedFourPartSplitV7
end

section
namespace Astra2.FivePathBOriginalNormalizedPolynomialV1
open MvPolynomial
open scoped BigOperators
def take (e:Fin 18→₀ ℕ)(i:Fin 18):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=13∨i=14 then min (e 13) (e 14) else 0
noncomputable def normWeight (v:Fin 18→ℝ)(e:Fin 18→₀ ℕ):ℝ:=((∏ i,v i^(e i-take e i))*(v 16+(v 3)^2)^(min (e 1) (e 2))*(v 17+(v 15)^2)^(min (e 13) (e 14)))
lemma take_le (e : Fin 18→₀ ℕ)(i:Fin 18):take e i≤e i := by
  fin_cases i <;> simp [take,min_le_left,min_le_right]
lemma normWeight_eq (v:Fin 18→ℝ)(e:Fin 18→₀ ℕ)
    (h0:v 1*v 2=v 16+(v 3)^2) (h1:v 13*v 14=v 17+(v 15)^2) : (∏ i,v i^(e i))=normWeight v e := by
  have P : (∏ i,v i^(e i))=(∏ i,v i^(e i-take e i))*(∏ i,v i^(take e i)) := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [←pow_add,Nat.sub_add_cancel (take_le e i)]
  have Q : (∏ i,v i^(take e i))=(v 1*v 2)^(min (e 1) (e 2))*(v 13*v 14)^(min (e 13) (e 14)) := by
    simp [Fin.prod_univ_succ,take,mul_pow,mul_assoc]
  rw [P,Q,h0,h1,normWeight]
  ring
theorem normalized_eval_eq (p:MvPolynomial (Fin 18) ℂ)(v:Fin 18→ℝ)
    (h0:v 1*v 2=v 16+(v 3)^2) (h1:v 13*v 14=v 17+(v 15)^2) :
    (MvPolynomial.eval (fun i=>(v i:ℂ)) p).re=∑ e∈p.support,(p.coeff e).re*normWeight v e := by
  classical
  rw [MvPolynomial.eval_eq',Complex.re_sum]
  apply Finset.sum_congr rfl
  intro e he
  have H : (∏ i,(v i:ℂ)^e i)=((∏ i,v i^e i:ℝ):ℂ) := by
    push_cast
    rfl
  rw [H,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [normWeight_eq v e h0 h1]
end Astra2.FivePathBOriginalNormalizedPolynomialV1
end

section
namespace Astra2.FivePathBOriginalNormalizedPolynomialV1
open scoped BigOperators
lemma prod_single_power (v:Fin 18→ℝ) (j:Fin 18) :
    (∏ i, v i^(Finsupp.single j (1:ℕ) i))=v j := by
  rw [←Finsupp.prod_fintype (Finsupp.single j (1:ℕ)) (fun i n=>v i^n) (fun _=>pow_zero _)]
  simp

lemma take_add_free (e:Fin 18→₀ ℕ) (j i:Fin 18)
    (h1:j≠1) (h2:j≠2) (h5:j≠13) (h6:j≠14) :
    take (e+Finsupp.single j 1) i=take e i := by
  simp [take,Finsupp.add_apply,Finsupp.single_apply,h1,h2,h5,h6,
    Ne.symm h1,Ne.symm h2,Ne.symm h5,Ne.symm h6]

theorem normWeight_mul_free (v:Fin 18→ℝ) (e:Fin 18→₀ ℕ) (j:Fin 18)
    (h1:j≠1) (h2:j≠2) (h5:j≠13) (h6:j≠14) :
    normWeight v (e+Finsupp.single j 1)=normWeight v e*v j := by
  let f : Fin 18→₀ℕ := e+Finsupp.single j 1
  have A (i:Fin 18) : f i-take f i=
      e i-take e i+Finsupp.single j 1 i := by
    dsimp only [f]
    rw [Finsupp.add_apply,take_add_free e j i h1 h2 h5 h6]
    have h := take_le e i
    omega
  have P : (∏ i,v i^(f i-take f i))=
      (∏ i,v i^(e i-take e i))*v j := by
    simp_rw [A,pow_add]
    rw [Finset.prod_mul_distrib,prod_single_power]
  change normWeight v f=_
  unfold normWeight
  rw [P]
  simp only [f,Finsupp.add_apply,Finsupp.single_apply,h1,h2,h5,h6,
    Ne.symm h1,Ne.symm h2,Ne.symm h5,Ne.symm h6,if_false,add_zero]
  ring

/-- Adding the actual pair of physical PSD variables multiplies the normalized
weight by its substituted polynomial, with no PSD equality assumption. -/
theorem normWeight_mul_pair_1_2 (v:Fin 18→ℝ) (e:Fin 18→₀ ℕ) :
    normWeight v (e+Finsupp.single 1 1+Finsupp.single 2 1)=
      normWeight v e*(v 16+(v 3)^2) := by
  let f := e+Finsupp.single 1 (1:ℕ)+Finsupp.single 2 (1:ℕ)
  have A (i:Fin 18) : f i-take f i=e i-take e i := by
    fin_cases i <;> simp [f,take,Finsupp.add_apply,Finsupp.single_apply] <;> omega
  have P : (∏ i,v i^(f i-take f i))=∏ i,v i^(e i-take e i) := by
    simp_rw [A]
  change normWeight v f=_
  unfold normWeight
  rw [P]
  have M : min (f 1) (f 2)=min (e 1) (e 2)+1 := by
    simp [f,Finsupp.add_apply,Finsupp.single_apply] <;> omega
  rw [M,pow_succ]
  have M5 : min (f 13) (f 14)=min (e 13) (e 14) := by
    simp [f,Finsupp.add_apply,Finsupp.single_apply]
  rw [M5]
  ring

/-- Adding the actual pair of physical PSD variables multiplies the normalized
weight by its substituted polynomial, with no PSD equality assumption. -/
theorem normWeight_mul_pair_13_14 (v:Fin 18→ℝ) (e:Fin 18→₀ ℕ) :
    normWeight v (e+Finsupp.single 13 1+Finsupp.single 14 1)=
      normWeight v e*(v 17+(v 15)^2) := by
  let f := e+Finsupp.single 13 (1:ℕ)+Finsupp.single 14 (1:ℕ)
  have A (i:Fin 18) : f i-take f i=e i-take e i := by
    fin_cases i <;> simp [f,take,Finsupp.add_apply,Finsupp.single_apply] <;> omega
  have P : (∏ i,v i^(f i-take f i))=∏ i,v i^(e i-take e i) := by
    simp_rw [A]
  change normWeight v f=_
  unfold normWeight
  rw [P]
  have M : min (f 13) (f 14)=min (e 13) (e 14)+1 := by
    simp [f,Finsupp.add_apply,Finsupp.single_apply] <;> omega
  rw [M,pow_succ]
  have M1 : min (f 1) (f 2)=min (e 1) (e 2) := by
    simp [f,Finsupp.add_apply,Finsupp.single_apply]
  rw [M1]
  ring

end Astra2.FivePathBOriginalNormalizedPolynomialV1
end

section
namespace Astra2.FivePathBOriginalNormalizedPolynomialV1
open MvPolynomial
open scoped BigOperators
noncomputable def normLinear (v:Fin 18→ℝ) : MvPolynomial (Fin 18) ℝ →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (normWeight v)).comp (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

lemma normLinear_apply (v:Fin 18→ℝ) (P:MvPolynomial (Fin 18) ℝ) :
    normLinear v P=∑ e∈P.support,P.coeff e*normWeight v e := by
  change Finsupp.linearCombination ℝ (normWeight v) (AddMonoidAlgebra.coeff P)=_
  rw [Finsupp.linearCombination_apply]
  rfl
lemma normLinear_monomial (v:Fin 18→ℝ) (e:Fin 18→₀ℕ) (c:ℝ) :
    normLinear v (monomial e c)=c*normWeight v e := by
  change Finsupp.linearCombination ℝ (normWeight v) (Finsupp.single e c)=_
  rw [Finsupp.linearCombination_single]
  rfl

lemma normLinear_mul_monomial (v:Fin 18→ℝ) (P:MvPolynomial (Fin 18) ℝ)
    (e:Fin 18→₀ℕ) (c a:ℝ) (h:∀ k,normWeight v (k+e)=normWeight v k*a) :
    normLinear v (P*monomial e c)=normLinear v P*c*a := by
  conv_lhs=>rw [P.as_sum]
  simp only [Finset.sum_mul,map_sum,monomial_mul,normLinear_monomial]
  rw [normLinear_apply,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [h]
  ring

theorem normLinear_mul_free (v:Fin 18→ℝ) (P:MvPolynomial (Fin 18) ℝ) (j:Fin 18)
    (h1:j≠1) (h2:j≠2) (h5:j≠13) (h6:j≠14) :
    normLinear v (P*X j)=normLinear v P*v j := by
  unfold X
  have E := normLinear_mul_monomial v P (Finsupp.single j 1) 1 (v j)
    (fun k=>normWeight_mul_free v k j h1 h2 h5 h6)
  simpa only [mul_one] using E

lemma normLinear_mul_pair_1_2 (v:Fin 18→ℝ) (P:MvPolynomial (Fin 18) ℝ):
    normLinear v (P*X 1*X 2)=normLinear v P*(v 16+(v 3)^2) := by
  rw [mul_assoc]
  unfold X
  rw [monomial_mul,mul_one]
  have E := normLinear_mul_monomial v P (Finsupp.single 1 1+Finsupp.single 2 1) 1 (v 16+(v 3)^2)
    (fun k=>by simpa only [add_assoc] using normWeight_mul_pair_1_2 v k)
  simpa only [mul_one] using E

lemma normLinear_mul_pair_13_14 (v:Fin 18→ℝ) (P:MvPolynomial (Fin 18) ℝ):
    normLinear v (P*X 13*X 14)=normLinear v P*(v 17+(v 15)^2) := by
  rw [mul_assoc]
  unfold X
  rw [monomial_mul,mul_one]
  have E := normLinear_mul_monomial v P (Finsupp.single 13 1+Finsupp.single 14 1) 1 (v 17+(v 15)^2)
    (fun k=>by simpa only [add_assoc] using normWeight_mul_pair_13_14 v k)
  simpa only [mul_one] using E


end Astra2.FivePathBOriginalNormalizedPolynomialV1
end

section
namespace Astra2.FivePathBOriginalNormalizedPolynomialV1
open MvPolynomial
open scoped BigOperators
/-- Original two-sector substitution, preserving the normalized linear
functional despite not preserving ordinary evaluation on arbitrary magnitudes. -/
noncomputable def psdSub (i:Fin 18):MvPolynomial (Fin 18) ℝ :=
  if i=16 then X 1*X 2-X 3^2 else if i=17 then X 13*X 14-X 15^2 else X i
noncomputable def psdSpecialize : MvPolynomial (Fin 18) ℝ →+* MvPolynomial (Fin 18) ℝ :=
  MvPolynomial.eval₂Hom C psdSub

lemma normLinear_mul_sub (v:Fin 18→ℝ) (P:MvPolynomial (Fin 18) ℝ) (i:Fin 18) :
    normLinear v (P*psdSub i)=normLinear v (P*X i) := by
  by_cases h15:i=16
  · subst i
    unfold psdSub
    rw [if_pos rfl,mul_sub,map_sub,pow_two,←mul_assoc,←mul_assoc]
    rw [normLinear_mul_pair_1_2,
      normLinear_mul_free v (P*X 3) 3 (by decide) (by decide) (by decide) (by decide),
      normLinear_mul_free v P 3 (by decide) (by decide) (by decide) (by decide),
      normLinear_mul_free v P 16 (by decide) (by decide) (by decide) (by decide)]
    ring
  by_cases h16:i=17
  · subst i
    unfold psdSub
    rw [if_neg h15,if_pos rfl,mul_sub,map_sub,pow_two,←mul_assoc,←mul_assoc]
    rw [normLinear_mul_pair_13_14,
      normLinear_mul_free v (P*X 15) 15 (by decide) (by decide) (by decide) (by decide),
      normLinear_mul_free v P 15 (by decide) (by decide) (by decide) (by decide),
      normLinear_mul_free v P 17 (by decide) (by decide) (by decide) (by decide)]
    ring
  simp [psdSub,h15,h16]

end Astra2.FivePathBOriginalNormalizedPolynomialV1
end

section
namespace Astra2.FivePathBOriginalNormalizedPolynomialV1
open MvPolynomial
open scoped BigOperators
lemma normLinear_pow_sub (v:Fin 18→ℝ) (P:MvPolynomial (Fin 18) ℝ) (i:Fin 18) (n:ℕ) :
    normLinear v (P*(psdSub i)^n)=normLinear v (P*(X i)^n) := by
  induction n generalizing P with
  | zero=>simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    calc
      _=normLinear v ((P*psdSub i)*(psdSub i)^n) := by congr 1;ac_rfl
      _=normLinear v ((P*psdSub i)*(X i)^n) := ih _
      _=normLinear v ((P*(X i)^n)*psdSub i) := by congr 1;ac_rfl
      _=normLinear v ((P*(X i)^n)*X i) := normLinear_mul_sub v _ i
      _=_ := by rw [mul_assoc]

lemma normLinear_prod_sub (v:Fin 18→ℝ) (S:Finset (Fin 18)) (e:Fin 18→ℕ)
    (P:MvPolynomial (Fin 18) ℝ) :
    normLinear v (P*∏ i∈S,(psdSub i)^e i)=normLinear v (P*∏ i∈S,(X i)^e i) := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty=>simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    calc
      _=normLinear v ((P*(psdSub i)^e i)*∏ j∈S,(psdSub j)^e j) := by congr 1;ac_rfl
      _=normLinear v ((P*(psdSub i)^e i)*∏ j∈S,(X j)^e j) := ih _
      _=normLinear v ((P*∏ j∈S,(X j)^e j)*(psdSub i)^e i) := by congr 1;ac_rfl
      _=normLinear v ((P*∏ j∈S,(X j)^e j)*(X i)^e i) := normLinear_pow_sub v _ i (e i)
      _=_ := by congr 1;ac_rfl

theorem normLinear_psdSpecialize (v:Fin 18→ℝ) (P:MvPolynomial (Fin 18) ℝ) :
    normLinear v (psdSpecialize P)=normLinear v P := by
  conv_lhs=>rw [P.as_sum]
  conv_rhs=>rw [P.as_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro e he
  change normLinear v (MvPolynomial.eval₂ C psdSub (monomial e (P.coeff e)))=_
  rw [MvPolynomial.eval₂_monomial,monomial_eq]
  rw [Finsupp.prod_fintype e (fun i n=>(psdSub i)^n) (fun _=>pow_zero _),
      Finsupp.prod_fintype e (fun i n=>(X i: MvPolynomial (Fin 18) ℝ)^n) (fun _=>pow_zero _)]
  exact normLinear_prod_sub v Finset.univ e (C (P.coeff e))
end Astra2.FivePathBOriginalNormalizedPolynomialV1
end

section
namespace Astra2.BenzenoidScalarCertificate
open scoped BigOperators

/-- Monomials represented by genuine finite exponent vectors, avoiding
the repeated long factor lists of earlier finite four-core certificates. -/
noncomputable def expMono {n : ℕ} (v : Fin n→ℝ) (k : Fin n→ℕ) : ℝ :=
  ∏ i, v i^(k i)

def expSingle {n : ℕ} (i : Fin n) (d : ℕ) : Fin n→ℕ := fun j=>if j=i then d else 0

lemma expMono_nonneg {n : ℕ} (v : Fin n→ℝ) (k : Fin n→ℕ)
    (h : ∀ i,0≤v i) : 0≤expMono v k :=
  Finset.prod_nonneg (fun i _=>pow_nonneg (h i) _)

lemma expMono_add {n : ℕ} (v : Fin n→ℝ) (k l : Fin n→ℕ) :
    expMono v (fun i=>k i+l i)=expMono v k*expMono v l := by
  simp [expMono,pow_add,Finset.prod_mul_distrib]

lemma expMono_single {n : ℕ} (v : Fin n→ℝ) (i : Fin n) (d : ℕ) :
    expMono v (expSingle i d)=v i^d := by
  classical
  unfold expMono expSingle
  rw [Finset.prod_eq_single i]
  · simp
  · intro j hj hji; simp [hji]
  · simp

/-- Replace only the excess donor power at a diagonal by twice its
power at the phase modulus, using the true local m²≤a inequality. -/
def expLowerStep {n : ℕ} (k l : Fin n→ℕ) (a m : Fin n) : Fin n→ℕ :=
  let d := l a-k a
  fun i=>l i-expSingle a d i+expSingle m (2*d) i

lemma expLowerStep_bound {n : ℕ} (v : Fin n→ℝ) (k l : Fin n→ℕ) (a m : Fin n)
    (hn : ∀ i,0≤v i) (h : (v m)^2≤v a) :
    expMono v (expLowerStep k l a m)≤expMono v l := by
  let d := l a-k a
  let base : Fin n→ℕ := fun i=>l i-expSingle a d i
  have he : l=(fun i=>base i+expSingle a d i) := by
    funext i
    by_cases hi : i=a
    · subst i
      simp [base,expSingle,d]
    · simp [base,expSingle,hi]
  change expMono v (fun i=>base i+expSingle m (2*d) i)≤_
  calc
    _ = expMono v base*(v m)^(2*d) := by rw [expMono_add,expMono_single]
    _ = expMono v base*((v m)^2)^d := by rw [pow_mul]
    _ ≤ expMono v base*(v a)^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h _) (expMono_nonneg v _ hn)
    _ = expMono v l := by rw [he,expMono_add,expMono_single]

def expLowerAll {n : ℕ} (k : Fin n→ℕ) : List (Fin n×Fin n)→(Fin n→ℕ)→Fin n→ℕ
  | [],l=>l
  | p::ps,l=>expLowerAll k ps (expLowerStep k l p.1 p.2)

lemma expLowerAll_bound {n : ℕ} (v : Fin n→ℝ) (k l : Fin n→ℕ)
    (R : List (Fin n×Fin n)) (hn : ∀ i,0≤v i)
    (h : ∀ p∈R,(v p.2)^2≤v p.1) :
    expMono v (expLowerAll k R l)≤expMono v l := by
  induction R generalizing l with
  | nil => exact le_rfl
  | cons p ps ih =>
    exact (ih (expLowerStep k l p.1 p.2) (fun q hq=>h q (List.mem_cons_of_mem _ hq))).trans
      (expLowerStep_bound v k l p.1 p.2 hn (h p (by simp)))

/-- Universal exact normalized exponent-ratio certificate. The finite
arithmetic checks are dominance of transformed donor exponents and the
rational product of the unused unit/half factors. No division by a
possibly zero physical variable occurs. -/
theorem expRatio_bound {n : ℕ} (v : Fin n→ℝ) (k l : Fin n→ℕ)
    (R : List (Fin n×Fin n)) (cap : Fin n→ℚ)
    (hn : ∀ i,0≤v i) (hR : ∀ p∈R,(v p.2)^2≤v p.1)
    (hdom : ∀ i,expLowerAll k R l i≤k i)
    (hcap : ∀ i,k i-expLowerAll k R l i≠0→v i≤(cap i:ℝ)) :
    expMono v k≤((∏ i,cap i^(k i-expLowerAll k R l i):ℚ):ℝ)*expMono v l := by
  let m := expLowerAll k R l
  let extra : Fin n→ℕ := fun i=>k i-m i
  have hm : expMono v m≤expMono v l := expLowerAll_bound v k l R hn hR
  have he : k=(fun i=>m i+extra i) := by
    funext i
    change k i=m i+(k i-m i)
    exact (Nat.add_sub_of_le (hdom i)).symm
  have hx : expMono v extra≤((∏ i,cap i^(extra i):ℚ):ℝ) := by
    unfold expMono
    push_cast
    apply Finset.prod_le_prod
    · intro i hi; exact pow_nonneg (hn i) _
    · intro i hi
      by_cases h0 : extra i=0
      · simp [h0]
      · exact pow_le_pow_left₀ (hn i) (hcap i h0) _
  change expMono v k≤((∏ i,cap i^(extra i):ℚ):ℝ)*expMono v l
  calc
    _ = expMono v m*expMono v extra := by rw [he,expMono_add]
    _ ≤ expMono v m*((∏ i,cap i^(extra i):ℚ):ℝ) :=
      mul_le_mul_of_nonneg_left hx (expMono_nonneg v m hn)
    _ ≤ expMono v l*((∏ i,cap i^(extra i):ℚ):ℝ) :=
      mul_le_mul_of_nonneg_right hm ((expMono_nonneg v extra hn).trans hx)
    _ = _ := mul_comm _ _

end Astra2.BenzenoidScalarCertificate
end

section
/-! Sparse determinant engine adapted to five phase coordinates from @yhay81,
actual public blob fd23e019309a3c76add4d9cdb9d6c917a3dc7569. -/
namespace Astra2.BenzenoidFive
open scoped BigOperators Matrix ComplexConjugate

-- ===== Part 3: Sparse determinant & cosine-polynomial engine =====

abbrev Exp5 := ℤ × ℤ × ℤ × ℤ × ℤ
abbrev LPoly := List (ℤ × Exp5)
abbrev UPoly := List (ℕ × LPoly)

inductive Entry
  | zero
  | diag (d : ℤ)
  | off (e : Exp5)
  deriving DecidableEq

def dotVec (v : Exp5) (φ : Fin 5 → ℝ) : ℝ :=
  (v.1 : ℝ) * φ 0 + (v.2.1 : ℝ) * φ 1 + (v.2.2.1 : ℝ) * φ 2 + (v.2.2.2.1 : ℝ) * φ 3 + (v.2.2.2.2 : ℝ) * φ 4

def addVec (a b : Exp5) : Exp5 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

def negVec (a : Exp5) : Exp5 :=
  (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2.1, -a.2.2.2.2)

def ltVec (a b : Exp5) : Bool :=
  if a.1 != b.1 then a.1 < b.1
  else if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1
  else if a.2.2.2.1 != b.2.2.2.1 then a.2.2.2.1 < b.2.2.2.1
  else a.2.2.2.2 < b.2.2.2.2

def insertLP (c : ℤ) (v : Exp5) : LPoly → LPoly
  | [] => if c == 0 then [] else [(c, v)]
  | (c', v') :: rest =>
    if v == v' then
      let s := c + c'
      if s == 0 then rest else (s, v') :: rest
    else if ltVec v v' then
      if c == 0 then (c', v') :: rest else (c, v) :: (c', v') :: rest
    else
      (c', v') :: insertLP c v rest

def addLP (p q : LPoly) : LPoly :=
  p.foldl (fun acc x => insertLP x.1 x.2 acc) q

def insertUP (k : ℕ) (lp : LPoly) : UPoly → UPoly
  | [] => if lp.isEmpty then [] else [(k, lp)]
  | (k', lp') :: rest =>
    if k == k' then
      let s := addLP lp lp'
      if s.isEmpty then rest else (k', s) :: rest
    else if k < k' then
      if lp.isEmpty then (k', lp') :: rest else (k, lp) :: (k', lp') :: rest
    else
      (k', lp') :: insertUP k lp rest

def addUP (p q : UPoly) : UPoly :=
  p.foldl (fun acc x => insertUP x.1 x.2 acc) q

def negUP (p : UPoly) : UPoly :=
  p.map fun (k, lp) => (k, lp.map fun (c, v) => (-c, v))

def shiftScaleUP (sh : ℕ) (sc : ℤ) (e : Exp5) (p : UPoly) : UPoly :=
  if sc == 0 then [] else
  p.map fun (k, lp) => (k + sh, lp.map fun (c, v) => (c * sc, addVec v e))

noncomputable def evalLP (φ : Fin 5 → ℝ) : LPoly → ℂ
  | [] => 0
  | (c, v) :: rest => (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ rest

noncomputable def evalUP (φ : Fin 5 → ℝ) (u : ℂ) : UPoly → ℂ
  | [] => 0
  | (k, lp) :: rest => u ^ k * evalLP φ lp + evalUP φ u rest

noncomputable def evalEntryOff (φ : Fin 5 → ℝ) : Entry → ℂ
  | Entry.zero => 0
  | Entry.diag d => (d : ℂ)
  | Entry.off e => Complex.exp (Complex.I * (dotVec e φ : ℝ))

noncomputable def evalEntry (φ : Fin 5 → ℝ) (u : ℂ) (e : Entry) : ℂ :=
  match e with
  | Entry.zero => 0
  | Entry.diag d => 1 + u * (d : ℂ)
  | Entry.off v => u * Complex.exp (Complex.I * (dotVec v φ : ℝ))

lemma dotVec_add (a b : Exp5) (φ : Fin 5 → ℝ) :
    dotVec (addVec a b) φ = dotVec a φ + dotVec b φ := by
  simp only [dotVec, addVec]; push_cast; ring

lemma dotVec_neg (a : Exp5) (φ : Fin 5 → ℝ) :
    dotVec (negVec a) φ = -dotVec a φ := by
  simp only [dotVec, negVec]; push_cast; ring

lemma dotVec_zero (φ : Fin 5 → ℝ) : dotVec (0, 0, 0, 0, 0) φ = 0 := by
  simp [dotVec]

lemma evalLP_insertLP (φ : Fin 5 → ℝ) (c : ℤ) (v : Exp5) (p : LPoly) :
    evalLP φ (insertLP c v p) = (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c = 0
    · simp [hc, evalLP]
    · simp [hc, evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c', v'⟩
    unfold insertLP
    by_cases hv : v = v'
    · subst hv
      by_cases hs : c + c' = 0
      · simp [hs, evalLP]
        have : (c : ℂ) + (c' : ℂ) = 0 := by exact_mod_cast hs
        linear_combination -this * Complex.exp (Complex.I * (dotVec v φ : ℝ))
      · simp [hs, evalLP]; push_cast; ring
    · by_cases hlt : ltVec v v' = true
      · by_cases hc : c = 0
        · simp [hv, hlt, hc, evalLP]
        · simp [hv, hlt, hc, evalLP]
      · simp [hv, hlt, evalLP, ih]; ring

lemma evalLP_addLP (φ : Fin 5 → ℝ) (p q : LPoly) :
    evalLP φ (addLP p q) = evalLP φ p + evalLP φ q := by
  unfold addLP
  induction p generalizing q with
  | nil => simp [evalLP]
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, evalLP_insertLP, evalLP]
    ring

lemma evalUP_insertUP (φ : Fin 5 → ℝ) (u : ℂ) (k : ℕ) (lp : LPoly) (p : UPoly) :
    evalUP φ u (insertUP k lp p) = u ^ k * evalLP φ lp + evalUP φ u p := by
  induction p with
  | nil =>
    unfold insertUP
    cases lp with
    | nil => simp [evalUP, evalLP]
    | cons hd tl => simp [evalUP]
  | cons hd tl ih =>
    rcases hd with ⟨k', lp'⟩
    unfold insertUP
    by_cases hk : k = k'
    · subst hk
      cases hs : addLP lp lp' with
      | nil =>
        have h0 : evalLP φ lp + evalLP φ lp' = 0 := by
          rw [← evalLP_addLP, hs]; rfl
        simp [hs, evalUP]
        linear_combination -u ^ k * h0
      | cons hd' tl' =>
        have h0 : evalLP φ (hd' :: tl') = evalLP φ lp + evalLP φ lp' := by
          rw [← hs, evalLP_addLP]
        simp [hs, evalUP, h0]; ring
    · by_cases hlt : k < k'
      · cases lp with
        | nil => simp [hk, hlt, evalUP, evalLP]
        | cons hd' tl' => simp [hk, hlt, evalUP]
      · simp [hk, hlt, evalUP, ih]; ring

lemma evalUP_addUP (φ : Fin 5 → ℝ) (u : ℂ) (p q : UPoly) :
    evalUP φ u (addUP p q) = evalUP φ u p + evalUP φ u q := by
  unfold addUP
  induction p generalizing q with
  | nil => simp [evalUP]
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, evalUP_insertUP, evalUP]
    ring

lemma evalLP_neg (φ : Fin 5 → ℝ) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (-c, v)) = -evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih => rcases hd with ⟨c, v⟩; simp [evalLP, ih]; ring

lemma evalUP_negUP (φ : Fin 5 → ℝ) (u : ℂ) (p : UPoly) :
    evalUP φ u (negUP p) = -evalUP φ u p := by
  unfold negUP
  induction p with
  | nil => simp [evalUP]
  | cons hd tl ih => rcases hd with ⟨k, lp⟩; simp [evalUP, evalLP_neg, ih]; ring

lemma evalLP_shiftScale (φ : Fin 5 → ℝ) (sc : ℤ) (e : Exp5) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (c * sc, addVec v e)) =
    (sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ)) * evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [List.map_cons, evalLP, ih, dotVec_add, Complex.ofReal_add, mul_add, Complex.exp_add]
    push_cast; ring

lemma evalUP_shiftScaleUP (φ : Fin 5 → ℝ) (u : ℂ) (sh : ℕ) (sc : ℤ) (e : Exp5) (p : UPoly) :
    evalUP φ u (shiftScaleUP sh sc e p) =
    u ^ sh * ((sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ))) * evalUP φ u p := by
  unfold shiftScaleUP
  by_cases hsc : sc = 0
  · simp [hsc, evalUP]
  · simp only [beq_iff_eq, hsc, ↓reduceIte]
    induction p with
    | nil => simp [evalUP]
    | cons hd tl ih =>
      rcases hd with ⟨k, lp⟩
      simp only [List.map_cons, evalUP, evalLP_shiftScale, ih, pow_add]
      ring

def mulEntry (e : Entry) (p : UPoly) : UPoly :=
  match e with
  | Entry.zero => []
  | Entry.diag d => addUP p (shiftScaleUP 1 d (0, 0, 0, 0, 0) p)
  | Entry.off v => shiftScaleUP 1 1 v p

lemma evalUP_mulEntry (φ : Fin 5 → ℝ) (u : ℂ) (e : Entry) (p : UPoly) :
    evalUP φ u (mulEntry e p) = evalEntry φ u e * evalUP φ u p := by
  cases e with
  | zero => simp [mulEntry, evalUP, evalEntry]
  | diag d =>
    simp [mulEntry, evalUP_addUP, evalUP_shiftScaleUP, evalEntry, dotVec_zero]
    ring
  | off v =>
    simp [mulEntry, evalUP_shiftScaleUP, evalEntry]


def detAuxGo {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (j : ℕ) (pre : List (Fin m)) : List (Fin m) → UPoly
  | [] => []
  | r :: rest =>
    let tail := detAuxGo detRec M j (pre ++ [r]) rest
    let ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    match ent with
    | Entry.zero => tail
    | _ =>
      let term := mulEntry ent (detRec (pre ++ rest) (j + 1))
      let signed := if pre.length % 2 == 0 then term else negUP term
      addUP signed tail

def detFuel {m : ℕ} : ℕ → (Fin m → Fin m → Entry) → List (Fin m) → ℕ → UPoly
  | 0, _, _, _ => [(0, [(1, (0, 0, 0, 0, 0))])]
  | k + 1, M, rows, j => detAuxGo (detFuel k M) M j [] rows

lemma detAuxGo_eval {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (φ : Fin 5 → ℝ) (u : ℂ) (j : ℕ) (pre cur : List (Fin m)) :
    evalUP φ u (detAuxGo detRec M j pre cur) =
    ∑ a : Fin cur.length,
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M (cur.get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ cur.eraseIdx a.val) (j + 1)) := by
  induction cur generalizing pre with
  | nil => simp [detAuxGo, evalUP]
  | cons r rs ih =>
    simp only [detAuxGo]
    have hsum := Fin.sum_univ_succ (n := rs.length) (fun a : Fin (rs.length + 1) =>
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M ((r :: rs).get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.val) (j + 1)))
    change _ = ∑ a : Fin (rs.length + 1), _
    rw [hsum]
    have hih := ih (pre ++ [r])
    have htail :
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ ((pre ++ [r]).length + a.val) *
          (if hj : j < m then evalEntry φ u (M (rs.get a) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec ((pre ++ [r]) ++ rs.eraseIdx a.val) (j + 1))) =
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ (pre.length + a.succ.val) *
          (if hj : j < m then evalEntry φ u (M ((r :: rs).get a.succ) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.succ.val) (j + 1))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [List.length_append, List.eraseIdx_cons_succ, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [htail] at hih
    have hhead :
        (-1 : ℂ) ^ (pre.length + (0 : Fin (rs.length + 1)).val) *
        (if hj : j < m then evalEntry φ u (M ((r :: rs).get 0) ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx (0 : Fin (rs.length + 1)).val) (j + 1)) =
        (if pre.length % 2 == 0 then 1 else -1) *
        (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ rs) (j + 1)) := by
      simp only [Fin.val_zero, add_zero, List.get_eq_getElem, List.getElem_cons_zero, List.eraseIdx_zero, List.tail_cons]
      rcases Nat.mod_two_eq_zero_or_one pre.length with h | h
      · simp [h, (Nat.even_iff.mpr h).neg_one_pow]
      · simp [h, (Nat.odd_iff.mpr h).neg_one_pow]
    rw [hhead]
    set ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    have hent : (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) = evalEntry φ u ent := by
      dsimp only [ent]; split_ifs <;> simp [evalEntry]
    rw [hent]
    cases ent with
    | zero => simp [evalEntry, hih]
    | diag d =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]
    | off v =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]

lemma detFuel_eval {m : ℕ} (k : ℕ) (M : Fin m → Fin m → Entry) (φ : Fin 5 → ℝ) (u : ℂ) :
    ∀ (rows : List (Fin m)) (j : ℕ) (hlen : rows.length = k) (hj : j + k = m),
      evalUP φ u (detFuel k M rows j) =
      (Matrix.of fun (a b : Fin k) =>
        evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩)).det := by
  induction k with
  | zero =>
    intro rows j hlen hj
    have hr : rows = [] := List.eq_nil_of_length_eq_zero hlen
    subst hr
    simp [detFuel, evalUP, evalLP, dotVec_zero, Matrix.det_isEmpty]
  | succ k ih =>
    intro rows j hlen hj
    rw [detFuel, detAuxGo_eval]
    simp only [List.nil_append, List.length_nil, zero_add]
    have hdet := Matrix.det_succ_column_zero (Matrix.of fun (a b : Fin (k + 1)) =>
      evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩))
    rw [hdet]
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun a => ?_
    have hlen' : rows.length = k + 1 := hlen
    have ha_lt : a.val < rows.length := a.isLt
    have hsub_len : (rows.eraseIdx a.val).length = k := by
      rw [List.length_eraseIdx_of_lt ha_lt]; omega
    have hih := ih (rows.eraseIdx a.val) (j + 1) hsub_len (by omega)
    rw [hih]
    have hjlt : j < m := by omega
    simp only [hjlt, ↓reduceDIte, finCongr_apply, Fin.val_cast, Matrix.of_apply]
    have hrow : rows.get a = rows.get ((finCongr hlen' a).cast hlen'.symm) := by
      congr 1
    rw [hrow]
    congr 1
    congr 1
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ, add_assoc, Nat.add_comm 1 c.val]
    have hget : (rows.eraseIdx a.val).get (r.cast hsub_len.symm) =
        rows.get (((finCongr hlen' a).succAbove r).cast hlen'.symm) := by
      simp only [List.get_eq_getElem, Fin.val_cast, finCongr_apply]
      rw [List.getElem_eraseIdx]
      simp only [Fin.succAbove]
      by_cases hlt : r.val < a.val
      · have hlt' : r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
      · have hlt' : ¬ r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
    rw [hget]; rfl

lemma detFuel_eq_det {m : ℕ} (M : Fin m → Fin m → Entry) (φ : Fin 5 → ℝ) (u : ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ)
    (hdiag : ∀ i : Fin m, ∃ d, M i i = Entry.diag d)
    (hno_diag : ∀ i k : Fin m, ∀ d, M i k = Entry.diag d → i = k)
    (hA : ∀ i k : Fin m, A i k = evalEntryOff φ (M i k)) :
    evalUP φ u (detFuel m M (List.finRange m) 0) =
    ((1 : Matrix (Fin m) (Fin m) ℂ) + u • A).det := by
  have hlen : (List.finRange m).length = m := List.length_finRange
  rw [detFuel_eval m M φ u (List.finRange m) 0 hlen (by omega)]
  congr 1
  ext i k
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    zero_add, List.get_eq_getElem, List.getElem_finRange, Fin.val_cast, Fin.cast_mk, hA i k]
  by_cases hik : i = k
  · subst hik
    have hdi : ∃ d, M i i = Entry.diag d := hdiag i
    obtain ⟨d, hd⟩ := hdi
    simp [hd, evalEntry, evalEntryOff]
  · cases hM : M i k with
    | zero => simp [evalEntry, evalEntryOff, hik]
    | diag d => exact (hik (hno_diag i k d hM)).elim
    | off v => simp [evalEntry, evalEntryOff, hik]

noncomputable def evalLPR (φ : Fin 5 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c, v) :: rest => (c : ℝ) * Real.cos (dotVec v φ) + evalLPR φ rest

noncomputable def evalUPR (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | (k, lp) :: rest => x ^ k * evalLPR φ lp + evalUPR φ rest x

lemma evalLP_re (φ : Fin 5 → ℝ) (lp : LPoly) :
    (evalLP φ lp).re = evalLPR φ lp := by
  induction lp with
  | nil => simp [evalLP, evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [evalLP, evalLPR, Complex.add_re, ih]
    have h1 : Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        Complex.cos (dotVec v φ : ℂ) + Complex.sin (dotVec v φ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
    rw [show (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        ((c : ℝ) : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) by push_cast; rfl]
    rw [Complex.re_ofReal_mul, h1, Complex.add_re, Complex.mul_I_re]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma evalUP_re (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) :
    (evalUP φ (x : ℂ) p).re = evalUPR φ p x := by
  induction p with
  | nil => simp [evalUP, evalUPR]
  | cons hd tl ih =>
    rcases hd with ⟨k, lp⟩
    simp only [evalUP, evalUPR, Complex.add_re, ih]
    rw [show (x : ℂ) ^ k = ((x ^ k : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, evalLP_re]

lemma evalUPR_le_of_rows (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) (hx : 0 ≤ x)
    (h : ∀ q ∈ p, evalLPR φ q.2 ≤ evalLPR (fun _ => 0) q.2) :
    evalUPR φ p x ≤ evalUPR (fun _ => 0) p x := by
  induction p with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    simp only [evalUPR]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (h hd (List.mem_cons_self ..)) (pow_nonneg hx _)
    · exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)


end Astra2.BenzenoidFive
end

section
namespace Astra2.BenzenoidFive

lemma one_sub_cos_add_le_narrow (a b : ℝ) :
    1 - Real.cos (a + b) ≤ 2 * (1 - Real.cos a) + 2 * (1 - Real.cos b) := by
  have h1 : 1 - Real.cos (a + b) = 2 * Real.sin ((a + b) / 2) ^ 2 := by
    have := Real.cos_two_mul ((a + b) / 2)
    have hsq := Real.sin_sq_add_cos_sq ((a + b) / 2)
    rw [show 2 * ((a + b) / 2) = a + b by ring] at this
    linarith
  have h2 : 1 - Real.cos a = 2 * Real.sin (a / 2) ^ 2 := by
    have := Real.cos_two_mul (a / 2)
    have hsq := Real.sin_sq_add_cos_sq (a / 2)
    rw [show 2 * (a / 2) = a by ring] at this
    linarith
  have h3 : 1 - Real.cos b = 2 * Real.sin (b / 2) ^ 2 := by
    have := Real.cos_two_mul (b / 2)
    have hsq := Real.sin_sq_add_cos_sq (b / 2)
    rw [show 2 * (b / 2) = b by ring] at this
    linarith
  rw [h1, h2, h3, show (a + b) / 2 = a / 2 + b / 2 by ring, Real.sin_add]
  nlinarith [sq_nonneg (Real.sin (a / 2) * Real.cos (b / 2) - Real.cos (a / 2) * Real.sin (b / 2)),
    sq_nonneg (Real.sin (a / 2)), sq_nonneg (Real.sin (b / 2)),
    Real.cos_sq_le_one (a / 2), Real.cos_sq_le_one (b / 2)]



def zeroVec : Exp5 := (0,0,0,0,0)

noncomputable def gap (φ : Fin 5 → ℝ) (v : Exp5) : ℝ :=
  1 - Real.cos (dotVec v φ)

lemma gap_nonneg (φ : Fin 5 → ℝ) (v : Exp5) : 0 ≤ gap φ v :=
  sub_nonneg.mpr (Real.cos_le_one _)

lemma gap_zero (φ : Fin 5 → ℝ) : gap φ zeroVec = 0 := by
  simp [gap,zeroVec,dotVec_zero]

lemma gap_neg (φ : Fin 5 → ℝ) (v : Exp5) : gap φ (negVec v) = gap φ v := by
  simp [gap,dotVec_neg,Real.cos_neg]

lemma gap_add (φ : Fin 5 → ℝ) (a b : Exp5) :
    gap φ (addVec a b) ≤ 2*gap φ a + 2*gap φ b := by
  simpa [gap,dotVec_add] using one_sub_cos_add_le_narrow (dotVec a φ) (dotVec b φ)

noncomputable def evalGap (φ : Fin 5 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c,v)::tl => (c:ℝ)*gap φ v + evalGap φ tl

lemma evalGap_insertLP (φ : Fin 5 → ℝ) (c : ℤ) (v : Exp5) (p : LPoly) :
    evalGap φ (insertLP c v p) = (c:ℝ)*gap φ v + evalGap φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c=0
    · simp [hc,evalGap]
    · simp [hc,evalGap]
  | cons hd tl ih =>
    rcases hd with ⟨c',v'⟩
    unfold insertLP
    by_cases hv : v=v'
    · subst hv
      by_cases hs : c+c'=0
      · simp [hs,evalGap]
        have H : (c:ℝ)+(c':ℝ)=0 := by exact_mod_cast hs
        linear_combination -H * gap φ v
      · simp [hs,evalGap];push_cast;ring
    · by_cases hlt : ltVec v v'=true
      · by_cases hc : c=0
        · simp [hv,hlt,hc,evalGap]
        · simp [hv,hlt,hc,evalGap]
      · simp [hv,hlt,evalGap,ih];ring

def gapCanon (v : Exp5) : Exp5 :=
  if ltVec v zeroVec then negVec v else v

lemma gapCanon_eq (φ : Fin 5 → ℝ) (v : Exp5) :
    gap φ (gapCanon v)=gap φ v := by
  unfold gapCanon
  split_ifs
  · exact gap_neg _ _
  · rfl

def normGapLP : LPoly → LPoly
  | [] => []
  | (c,v)::tl =>
    if v=zeroVec then normGapLP tl else insertLP c (gapCanon v) (normGapLP tl)

lemma evalGap_norm (φ : Fin 5 → ℝ) (p : LPoly) :
    evalGap φ (normGapLP p)=evalGap φ p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    by_cases hv : v=zeroVec
    · simp [normGapLP,hv,evalGap,gap_zero,ih]
    · simp [normGapLP,hv,evalGap_insertLP,gapCanon_eq,evalGap,ih]

lemma evalGap_eq (φ : Fin 5 → ℝ) (p : LPoly) :
    evalGap φ p=evalLPR (fun _ => 0) p-evalLPR φ p := by
  induction p with
  | nil => simp [evalGap,evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    simp [evalGap,evalLPR,gap,dotVec,ih]
    ring

abbrev CompList := List (ℕ × Exp5 × Exp5)
abbrev Residual := List (ℕ × Exp5)
abbrev CertRow := CompList × Residual

def compLP : CompList → Residual → LPoly
  | [], R => R.map fun (c,v) => ((c:ℤ),v)
  | (c,a,b)::cs, R =>
    (2*(c:ℤ),a)::(2*(c:ℤ),b)::(-(c:ℤ),addVec a b)::compLP cs R

lemma evalGap_residual (φ : Fin 5 → ℝ) (R : Residual) :
    0 ≤ evalGap φ (R.map fun (c,v) => ((c:ℤ),v)) := by
  induction R with
  | nil => simp [evalGap]
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    simp only [List.map_cons,evalGap,Int.cast_natCast]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (gap_nonneg _ _)) ih

lemma compLP_nonneg (φ : Fin 5 → ℝ) (C : CompList) (R : Residual) :
    0 ≤ evalGap φ (compLP C R) := by
  induction C with
  | nil => exact evalGap_residual φ R
  | cons hd tl ih =>
    rcases hd with ⟨c,a,b⟩
    simp only [compLP,evalGap,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,Int.cast_natCast]
    have H := mul_le_mul_of_nonneg_left (gap_add φ a b) (Nat.cast_nonneg c : (0:ℝ)≤c)
    nlinarith [ih]

lemma evalLPR_le_cert (φ : Fin 5 → ℝ) (p : LPoly) (C : CertRow)
    (h : normGapLP p=normGapLP (compLP C.1 C.2)) :
    evalLPR φ p ≤ evalLPR (fun _=>0) p := by
  have H := congrArg (evalGap φ) h
  rw [evalGap_norm,evalGap_norm] at H
  have G := compLP_nonneg φ C.1 C.2
  rw [← H,evalGap_eq] at G
  linarith

def normUP (p : UPoly) : List LPoly := p.map fun r => normGapLP r.2

def normCert (C : List CertRow) : List LPoly :=
  C.map fun r => normGapLP (compLP r.1 r.2)

lemma evalUPR_le_cert (φ : Fin 5 → ℝ) (p : UPoly) (C : List CertRow) (x : ℝ) (hx : 0≤x)
    (h : normUP p=normCert C) :
    evalUPR φ p x ≤ evalUPR (fun _=>0) p x := by
  induction p generalizing C with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    cases C with
    | nil => simp [normUP,normCert] at h
    | cons cd ct =>
      have H : normGapLP hd.2::normUP tl = normGapLP (compLP cd.1 cd.2)::normCert ct := h
      obtain ⟨hp, ht⟩ := List.cons.inj H
      simp only [evalUPR]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (evalLPR_le_cert φ hd.2 cd hp) (pow_nonneg hx _))
        (ih ct ht)

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

open Finset
open scoped BigOperators Matrix ComplexConjugate

noncomputable def phaseEntry (φ : Fin 5 → ℝ) (v : Exp5) : ℂ :=
  Complex.exp (Complex.I * (dotVec v φ : ℝ))

lemma phaseEntry_mul_star (φ : Fin 5 → ℝ) (v w : Exp5) :
    phaseEntry φ v * star (phaseEntry φ w) = phaseEntry φ (addVec v (negVec w)) := by
  simp only [phaseEntry,Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp [dotVec_add,dotVec_neg]
  ring

def common {m n : ℕ} (adj : Fin m → Fin n → Bool) (i k : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun j => adj i j = true ∧ adj k j = true

noncomputable def codedB {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp5) (φ : Fin 5 → ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j => if adj i j=true then phaseEntry φ (vec i j) else 0

lemma BBH_sum {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp5) (φ : Fin 5 → ℝ) (i k : Fin m) :
    (codedB adj vec φ * (codedB adj vec φ)ᴴ) i k =
      ∑ j ∈ common adj i k, phaseEntry φ (addVec (vec i j) (negVec (vec k j))) := by
  classical
  rw [Matrix.mul_apply,common,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [codedB,Matrix.conjTranspose_apply]
  by_cases hi : adj i j=true <;> by_cases hk : adj k j=true <;> simp [hi,hk]
  exact phaseEntry_mul_star φ (vec i j) (vec k j)

lemma BBH_eq {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp5) (M : Fin m → Fin m → Entry)
    (hd : ∀ i, M i i=Entry.diag ((common adj i i).card : ℤ))
    (hoff : ∀ i k, i≠k →
      (common adj i k=∅ ∧ M i k=Entry.zero) ∨
      ∃ j : Fin n, common adj i k={j} ∧ M i k=Entry.off (addVec (vec i j) (negVec (vec k j))))
    (φ : Fin 5 → ℝ) (i k : Fin m) :
    (codedB adj vec φ * (codedB adj vec φ)ᴴ) i k = evalEntryOff φ (M i k) := by
  rw [BBH_sum]
  by_cases h : i=k
  · subst k
    rw [hd]
    simp only [evalEntryOff]
    have E (j : Fin n) : phaseEntry φ (addVec (vec i j) (negVec (vec i j)))=1 := by
      simp only [phaseEntry,dotVec_add,dotVec_neg,add_neg_cancel,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    simp only [E,Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
  · rcases hoff i k h with ⟨he,hM⟩|⟨j,hj,hM⟩
    · simp [he,hM,evalEntryOff]
    · simp [hj,hM,evalEntryOff,phaseEntry]

end Astra2.BenzenoidFive
end

section
namespace Astra2.BenzenoidOneInterior

open Astra2.BenzenoidFive

noncomputable def rgap (φ : ℝ) : ℝ := 1 - Real.cos φ

lemma rgap_nonneg (φ : ℝ) : 0 ≤ rgap φ := by
  exact sub_nonneg.mpr (Real.cos_le_one _)

lemma rgap_add (a b : ℝ) : rgap (a + b) ≤ 2 * rgap a + 2 * rgap b := by
  simpa [rgap] using one_sub_cos_add_le_narrow a b

noncomputable def coreDet
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ) : ℝ :=
  d₁ * d₂ * d₃ -
    d₃ * (x^2 + b₁^2 - 2*x*b₁*Real.cos φ₁) -
    d₁ * (x^2 + b₂^2 - 2*x*b₂*Real.cos φ₂) -
    d₂ * (x^2 + b₃^2 - 2*x*b₃*Real.cos φ₃) +
  2 * (x^3 - x^2 * (b₁*Real.cos φ₁ + b₂*Real.cos φ₂ + b₃*Real.cos φ₃) +
    x * (b₁*b₂*Real.cos (φ₁+φ₂) + b₂*b₃*Real.cos (φ₂+φ₃) +
         b₃*b₁*Real.cos (φ₃+φ₁)) - b₁*b₂*b₃*Real.cos (φ₁+(φ₂+φ₃)))

/-- Actual expanded three-sector determinant difference, with quantitative
    strict residuals of the inner one-vertex compensation. -/
lemma core_align_quantitative
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ)
    (hx : 0 ≤ x) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃)
    (hd₁ : x ≤ d₁) (hd₂ : x ≤ d₂) (hd₃ : x + 1 ≤ d₃)
    (hhalf : 2*b₁ ≤ x) (hcomp : x + 2*b₂*b₃ ≤ x*(d₃-x)) :
    2*(x*b₁*rgap φ₁ + x*b₂*(d₁-x)*rgap φ₂ +
      x*b₃*(d₂-x)*rgap φ₃) ≤
    coreDet x d₁ d₂ d₃ b₁ b₂ b₃ 0 0 0 -
      coreDet x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ := by
  have hB : 0 ≤ b₁*b₂*b₃ := by positivity
  have h1 : 0 ≤ x*b₁*(d₃-x) - 2*b₁*b₂*b₃ - x*b₁ := by
    calc
      0 ≤ x*(d₃-x)*b₁ - (x+2*b₂*b₃)*b₁ :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_right hcomp hb₁)
      _ = _ := by ring
  have h23 : 0 ≤ x*b₂*b₃ - 2*b₁*b₂*b₃ := by
    calc
      0 ≤ x*(b₂*b₃) - (2*b₁)*(b₂*b₃) :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_right hhalf (mul_nonneg hb₂ hb₃))
      _ = _ := by ring
  have ha := mul_nonneg h1 (rgap_nonneg φ₁)
  have hc := mul_nonneg h23 (rgap_nonneg (φ₂+φ₃))
  have hd := mul_nonneg (mul_nonneg (mul_nonneg hx hb₁) hb₂) (rgap_nonneg (φ₁+φ₂))
  have he := mul_nonneg (mul_nonneg (mul_nonneg hx hb₃) hb₁) (rgap_nonneg (φ₃+φ₁))
  have hf := mul_nonneg hB (sub_nonneg.mpr (rgap_add φ₁ (φ₂+φ₃)))
  let R := (x*b₁*(d₃-x)-2*b₁*b₂*b₃-x*b₁)*rgap φ₁ +
      (x*b₂*b₃-2*b₁*b₂*b₃)*rgap (φ₂+φ₃) +
      (x*b₁*b₂)*rgap (φ₁+φ₂) + (x*b₃*b₁)*rgap (φ₃+φ₁) +
      (b₁*b₂*b₃)*(2*rgap φ₁+2*rgap (φ₂+φ₃)-rgap (φ₁+(φ₂+φ₃)))
  have hR : 0 ≤ R := add_nonneg (add_nonneg (add_nonneg (add_nonneg ha hc) hd) he) hf
  calc
    _ ≤ 2*(x*b₁*rgap φ₁ + x*b₂*(d₁-x)*rgap φ₂ +
        x*b₃*(d₂-x)*rgap φ₃) + 2*R :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) hR)
    _ = _ := by
      unfold R coreDet rgap
      simp only [add_zero, Real.cos_zero]
      ring

/-- Actual real three-terminal Schur determinant after effective alignment. -/
lemma core_glue_det
    (x da db dc p q u v b : ℝ) :
    Matrix.det (!![da+u,x-b,p; x-b,db+v,q; p,q,dc] : Matrix (Fin 3) (Fin 3) ℝ) =
     Matrix.det (!![da,x,p; x,db,q; p,q,dc] : Matrix (Fin 3) (Fin 3) ℝ)
       + (db*dc-q^2)*u + (da*dc-p^2)*v + dc*(u*v-b^2) + 2*(x*dc-p*q)*b := by
  simp [Matrix.det_fin_three]
  ring

lemma core_glue_nonnegative_coefficient
    (x dc p q : ℝ) (hx : 0 ≤ x) (hd : x ≤ dc)
    (hp : 0 ≤ p) (hpp : p ≤ x) (hq : 0 ≤ q) (hqq : q ≤ x) :
    0 ≤ x*dc-p*q := by
  have h₁ := mul_le_mul_of_nonneg_right hpp hq
  have h₂ := mul_le_mul_of_nonneg_left hqq hx
  have h₃ := mul_le_mul_of_nonneg_left hd hx
  linarith


end Astra2.BenzenoidOneInterior
end

section
namespace Astra2.BenzenoidTwoAdjacent

open Astra2.BenzenoidOneInterior

lemma rgap_neg (φ : ℝ) : rgap (-φ)=rgap φ := by simp [rgap]

lemma weighted_square_le (k l A B : ℝ) (hk : 1<k) (hl : (k-1)*(l-1)=1) :
    (A+B)^2≤k*A^2+l*B^2 := by
  have hh : 0≤(k-1)*(k*A^2+l*B^2-(A+B)^2) := by
    calc
      _ = ((k-1)*A-B)^2 + ((k-1)*(l-1)-1)*B^2 := by ring
      _ ≥ 0 := by rw [hl,sub_self,zero_mul,add_zero]; exact sq_nonneg _
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by linarith))

lemma rgap_weighted_add (k l u v : ℝ) (hk : 1<k) (hl : 1<l)
    (hrel : (k-1)*(l-1)=1) :
    rgap (u+v)≤k*rgap u+l*rgap v := by
  have h (x : ℝ) : rgap x=2*Real.sin (x/2)^2 := by
    have hc := Real.cos_two_mul (x/2)
    have hs := Real.sin_sq_add_cos_sq (x/2)
    rw [show 2*(x/2)=x by ring] at hc
    unfold rgap
    linarith
  rw [h,h,h,show (u+v)/2=u/2+v/2 by ring,Real.sin_add]
  have hw := weighted_square_le k l
      (Real.sin (u/2)*Real.cos (v/2)) (Real.cos (u/2)*Real.sin (v/2)) hk hrel
  have h₁ : (Real.sin (u/2)*Real.cos (v/2))^2≤Real.sin (u/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_left (Real.cos_sq_le_one (v/2)) (sq_nonneg (Real.sin (u/2)))
  have h₂ : (Real.cos (u/2)*Real.sin (v/2))^2≤Real.sin (v/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_right (Real.cos_sq_le_one (u/2)) (sq_nonneg (Real.sin (v/2)))
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0≤k)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0≤l)
  linarith

noncomputable def centerA (x : ℝ) : ℝ := x/(1+x)
noncomputable def weightK (x : ℝ) : ℝ := max 2 (1+4/(1+x))
noncomputable def weightL (x : ℝ) : ℝ := weightK x/(weightK x-1)

lemma pair_budget_corner (x a l b e : ℝ) (hx : 0<x) (ha : 0≤a) (hl : 0≤l)
    (hl2 : l≤2) (hcorner : l*a*x≤a*x+x^2/4)
    (hb : 0≤b) (hbb : b≤x/2) (he : 0≤e) (hee : e≤x/2) :
    l*a*(b+e)≤a*x+b*e := by
  let G (u v : ℝ) := a*x-l*a*(u+v)+u*v
  have g00 : 0≤G 0 0 := by unfold G; simp; positivity
  have g10 : 0≤G (x/2) 0 := by
    unfold G
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 ha) (by linarith : 0≤x/2)
    linarith
  have g01 : 0≤G 0 (x/2) := by
    unfold G
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 ha) (by linarith : 0≤x/2)
    linarith
  have g11 : 0≤G (x/2) (x/2) := by unfold G; nlinarith only [hcorner]
  have hform : (x/2)^2*G b e =
      (x/2-b)*(x/2-e)*G 0 0 + b*(x/2-e)*G (x/2) 0 +
      (x/2-b)*e*G 0 (x/2) + b*e*G (x/2) (x/2) := by unfold G; ring
  have hh : 0≤(x/2)^2*G b e := by
    rw [hform]
    have h₁ := sub_nonneg.mpr hbb
    have h₂ := sub_nonneg.mpr hee
    positivity
  have hg := nonneg_of_mul_nonneg_right hh (by positivity : 0<(x/2)^2)
  unfold G at hg
  linarith

theorem weight_properties (x : ℝ) (hx : 0<x) :
    1<weightK x ∧ 1<weightL x ∧ weightL x≤2 ∧
    (weightK x-1)*(weightL x-1)=1 ∧ centerA x*weightK x≤2 ∧
    weightL x*centerA x*x≤centerA x*x+x^2/4 := by
  let a := centerA x
  let k := weightK x
  let l := weightL x
  have hden : 0<1+x := by linarith
  have hk2 : 2≤k := le_max_left _ _
  have hk : 1<k := by linarith
  have hkm : 0<k-1 := by linarith
  have hrel : (k-1)*(l-1)=1 := by
    change (k-1)*(k/(k-1)-1)=1
    field_simp [ne_of_gt hkm] <;> ring
  have hl : 1<l := by
    unfold l weightL
    exact (lt_div_iff₀ hkm).mpr (by linarith)
  have hl2 : l≤2 := by
    unfold l weightL
    exact (div_le_iff₀ hkm).mpr (by linarith)
  have ha0 : 0≤a := div_nonneg hx.le hden.le
  have ha1 : a≤1 := (div_le_iff₀ hden).mpr (by linarith)
  have hak : a*k≤2 := by
    by_cases h : 1+4/(1+x)≤2
    · have h' : k=2 := max_eq_left h
      rw [h']; linarith
    · have h' : k=1+4/(1+x) := max_eq_right (le_of_not_ge h)
      rw [h']; unfold a centerA
      -- Clear the positive denominator after combining fractions.
      field_simp [ne_of_gt hden]
      nlinarith only [sq_nonneg (x-1/2)]
  have hc : l*a*x≤a*x+x^2/4 := by
    by_cases h : 3≤x
    · have hk' : k=2 := by
        unfold k weightK
        apply max_eq_left
        have hh : 4/(1+x)≤1 := (div_le_iff₀ hden).mpr (by linarith)
        linarith
      have hl' : l=2 := by unfold l weightL; rw [show weightK x=2 from hk']; norm_num
      rw [hl']
      have hax : a≤x/4 := by
        unfold a centerA
        apply (div_le_iff₀ hden).mpr
        have hp := mul_nonneg hx.le (sub_nonneg.mpr h)
        nlinarith only [hp]
      have hmul := mul_le_mul_of_nonneg_right hax hx.le
      linarith
    · have hk' : k=1+4/(1+x) := by
        unfold k weightK
        apply max_eq_right
        have hh : 1≤4/(1+x) := (le_div_iff₀ hden).mpr (by linarith)
        linarith
      have hl' : l=(5+x)/4 := by
        unfold l weightL
        rw [show weightK x=1+4/(1+x) from hk']
        field_simp [ne_of_gt hden]
        ring
      rw [hl']
      unfold a centerA
      field_simp [ne_of_gt hden]
      ring_nf
      linarith
  exact ⟨hk,hl,hl2,hrel,hak,hc⟩

/-- Entire compensation budget with exactly the two negative Fourier pairs.
The balanced rerouting produces the same single-angle coefficients on both
terminal pairs, independent of how much phase difference is reallocated. -/
theorem adjacent_negative_budget (x b e f g φ ψ η ξ : ℝ)
    (hx : 0<x) (hb : 0≤b) (hbb : b≤x/2) (he : 0≤e) (hee : e≤x/2)
    (hf : 0≤f) (hg : 0≤g) :
    centerA x*f*g*(b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ)) ≤
      2*b*f*g*rgap φ + 2*e*f*g*rgap ψ +
      centerA x*x*f*g*rgap (η-ξ) + b*e*f*g*rgap (φ-ψ-η+ξ) := by
  let a := centerA x
  let k := weightK x
  let l := weightL x
  let δ := η-ξ
  let ε := φ-ψ-δ
  obtain ⟨hk,hl,hl2,hrel,hak,hcorner⟩ := weight_properties x hx
  have ha : 0≤a := div_nonneg hx.le (by linarith)
  have hl0 : 0<l := by linarith
  have hcapacity := pair_budget_corner x a l b e hx ha hl0.le hl2 hcorner hb hbb he hee
  let h := max 0 (b+e-x/l)
  have hh0 : 0≤h := le_max_left _ _
  have hxl : x/2≤x/l := by
    apply (le_div_iff₀ hl0).mpr
    have hh := mul_le_mul_of_nonneg_left hl2 (by linarith : 0≤x/2)
    linarith
  have hhb : h≤b := max_le hb (by linarith)
  have hhe : h≤e := max_le he (by linarith)
  have hδ : l*(b+e-h)≤x := by
    have hh : b+e-h≤x/l := by have := le_max_right 0 (b+e-x/l); linarith
    have h' := (le_div_iff₀ hl0).mp hh
    simpa [mul_comm] using h'
  have hε : l*a*h≤b*e := by
    by_cases hz : b+e-x/l≤0
    · have hz' : h=0 := max_eq_left hz
      rw [hz',mul_zero]; positivity
    · have hz' : h=b+e-x/l := max_eq_right (le_of_not_ge hz)
      rw [hz']
      have hh : l*a*(b+e-x/l)=l*a*(b+e)-a*x := by
        field_simp [ne_of_gt hl0]
      rw [hh]
      linarith only [hcapacity]
  have haδ : rgap (φ-η+ξ)≤k*rgap φ+l*rgap δ := by
    rw [show φ-η+ξ=φ+(-δ) by unfold δ; ring]
    simpa [rgap_neg] using rgap_weighted_add k l φ (-δ) hk hl hrel
  have heδ : rgap (ψ+η-ξ)≤k*rgap ψ+l*rgap δ := by
    rw [show ψ+η-ξ=ψ+δ by unfold δ; ring]
    exact rgap_weighted_add k l ψ δ hk hl hrel
  have haε : rgap (φ-η+ξ)≤k*rgap ψ+l*rgap ε := by
    rw [show φ-η+ξ=ψ+ε by unfold ε δ; ring]
    exact rgap_weighted_add k l ψ ε hk hl hrel
  have heε : rgap (ψ+η-ξ)≤k*rgap φ+l*rgap ε := by
    rw [show ψ+η-ξ=φ+(-ε) by unfold ε δ; ring]
    simpa [rgap_neg] using rgap_weighted_add k l φ (-ε) hk hl hrel
  have ha₁ := mul_le_mul_of_nonneg_left haδ (show 0≤b-h/2 by linarith)
  have he₁ := mul_le_mul_of_nonneg_left heδ (show 0≤e-h/2 by linarith)
  have ha₂ := mul_le_mul_of_nonneg_left haε (show 0≤h/2 by linarith)
  have he₂ := mul_le_mul_of_nonneg_left heε (show 0≤h/2 by linarith)
  have hcombined : b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ) ≤
      k*(b*rgap φ+e*rgap ψ)+l*(b+e-h)*rgap δ+l*h*rgap ε := by
    linarith only [ha₁,he₁,ha₂,he₂]
  have hh := mul_le_mul_of_nonneg_left hcombined (mul_nonneg (mul_nonneg ha hf) hg)
  have hpφ := rgap_nonneg φ
  have hpψ := rgap_nonneg ψ
  have hpδ := rgap_nonneg δ
  have hpε := rgap_nonneg ε
  have hφ := mul_le_mul_of_nonneg_right hak (by positivity : 0≤b*f*g*rgap φ)
  have hψ := mul_le_mul_of_nonneg_right hak (by positivity : 0≤e*f*g*rgap ψ)
  have hδ' := mul_le_mul_of_nonneg_right hδ (by positivity : 0≤a*f*g*rgap δ)
  have hε' := mul_le_mul_of_nonneg_right hε (by positivity : 0≤f*g*rgap ε)
  change a*f*g*(b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ)) ≤
      2*b*f*g*rgap φ+2*e*f*g*rgap ψ+a*x*f*g*rgap (η-ξ)+b*e*f*g*rgap (φ-ψ-η+ξ)
  rw [show η-ξ=δ from rfl,show φ-ψ-η+ξ=ε by unfold ε δ; ring]
  linarith only [hh,hφ,hψ,hδ',hε']


end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Weighted angular triangle bound; the exact coefficient is the sum
of positive weights divided by the particular weight. -/
lemma star_gap_two (a b u v : ℝ) (ha : 0<a) (hb : 0<b) :
    rgap (u+v)≤((a+b)/a)*rgap u+((a+b)/b)*rgap v := by
  apply rgap_weighted_add
  · exact (lt_div_iff₀ ha).mpr (by linarith)
  · exact (lt_div_iff₀ hb).mpr (by linarith)
  · field_simp [ha.ne', hb.ne'] <;> ring

/-- Genuine signed three-angle compensation uses the same weighted
Cauchy inequality, not an unweighted replacement. -/
lemma star_gap_three (a b c u v w : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    rgap (u+v+w)≤((a+b+c)/a)*rgap u+((a+b+c)/b)*rgap v+((a+b+c)/c)*rgap w := by
  have H := star_gap_two (a+b) c (u+v) w (by positivity) hc
  have G := star_gap_two a b u v ha hb
  have hp : 0≤(a+b+c)/(a+b) := by positivity
  calc
    _ ≤ _ := H
    _ ≤ ((a+b+c)/(a+b))*(((a+b)/a)*rgap u+((a+b)/b)*rgap v)+((a+b+c)/c)*rgap w :=
      add_le_add (mul_le_mul_of_nonneg_left G hp) le_rfl
    _ = _ := by
      have hab : a+b ≠ 0 := by positivity
      field_simp [ha.ne',hb.ne',hc.ne',hab] <;> ring

/-- Scale a donor with an exact real capacity and nonnegative gap. -/
lemma star_scaled_charge (n p c w z : ℝ) (hn : 0≤n) (hp : 0≤p) (hc : 0≤c)
    (hw : 0≤w) (h : n≤c*p) :
    w*n*rgap z ≤ (w*c)*p*rgap z := by
  have g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hw) (rgap_nonneg z)
  simpa [mul_assoc] using g

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidFourAdjacent
open scoped BigOperators

noncomputable def expAngle {n : ℕ} (θ : Fin n→ℝ) (q : Fin n→ℤ) : ℝ :=
  ∑ i,(q i:ℝ)*θ i

lemma expAngle_add {n : ℕ} (θ : Fin n→ℝ) (q r : Fin n→ℤ) :
    expAngle θ (fun i=>q i+r i)=expAngle θ q+expAngle θ r := by
  simp [expAngle,Int.cast_add,add_mul,Finset.sum_add_distrib]

lemma expAngle_neg {n : ℕ} (θ : Fin n→ℝ) (q : Fin n→ℤ) :
    expAngle θ (fun i=> -q i)= -expAngle θ q := by
  simp [expAngle,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]

lemma expAngle_scale_sign {n : ℕ} (θ : Fin n→ℝ) (q : Fin n→ℤ)
    (s : ℤ) (hs : s=1 ∨ s= -1) :
    rgap (expAngle θ (fun i=>s*q i))=rgap (expAngle θ q) := by
  rcases hs with rfl|rfl
  · simp
  · simp [expAngle_neg,rgap]

theorem expAngle_gap_two {n : ℕ} (θ : Fin n→ℝ) (q p r : Fin n→ℤ)
    (s t : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1)
    (h : ∀ i,q i=s*p i+t*r i) :
    rgap (expAngle θ q)≤2*rgap (expAngle θ p)+2*rgap (expAngle θ r) := by
  have he : q=(fun i=>s*p i+t*r i) := funext h
  rw [he,expAngle_add]
  have H := star_gap_two 1 1 (expAngle θ (fun i=>s*p i)) (expAngle θ (fun i=>t*r i)) (by norm_num) (by norm_num)
  rw [expAngle_scale_sign θ p s hs,expAngle_scale_sign θ r t ht] at H
  norm_num at H
  exact H

theorem expAngle_gap_three {n : ℕ} (θ : Fin n→ℝ) (q p r u : Fin n→ℤ)
    (s t w : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (hw : w=1 ∨ w= -1)
    (h : ∀ i,q i=s*p i+t*r i+w*u i) :
    rgap (expAngle θ q)≤3*rgap (expAngle θ p)+3*rgap (expAngle θ r)+3*rgap (expAngle θ u) := by
  have he : q=(fun i=>s*p i+t*r i+w*u i) := funext h
  rw [he,expAngle_add,expAngle_add]
  have H := star_gap_three 1 1 1 (expAngle θ (fun i=>s*p i)) (expAngle θ (fun i=>t*r i)) (expAngle θ (fun i=>w*u i)) (by norm_num) (by norm_num) (by norm_num)
  rw [expAngle_scale_sign θ p s hs,expAngle_scale_sign θ r t ht,expAngle_scale_sign θ u w hw] at H
  norm_num at H
  exact H

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Precisely the normalized physical scalar cone for the straight
four-center path. T is unbounded, all other diagonal/mass/gap loads
are in [0,1], distinct endpoint moduli have the half bound, and the
four actual two-port contractions lower-bound both diagonal loads. -/
structure StraightScalarData where
  v : Fin 17 → ℝ
  nonneg : ∀ i,0≤v i
  unitBound : ∀ i, i≠0 → v i≤1
  hs0 : v 3≤1/2
  hs5 : v 14≤1/2
  h0a : (v 3)^2≤v 1
  h0b : (v 3)^2≤v 2
  h2a : (v 7)^2≤v 5
  h2b : (v 7)^2≤v 6
  h3a : (v 10)^2≤v 8
  h3b : (v 10)^2≤v 9
  h5a : (v 14)^2≤v 12
  h5b : (v 14)^2≤v 13

noncomputable def straightProd (v : Fin 17 → ℝ) : List (Fin 17) → ℝ
  | [] => 1
  | i::l => v i*straightProd v l

lemma straightProd_nonneg (d : StraightScalarData) (l : List (Fin 17)) : 0≤ straightProd d.v l := by
  induction l with
  | nil => simp [straightProd]
  | cons i l ih => exact mul_nonneg (d.nonneg i) ih

noncomputable def straightCap (d : StraightScalarData) (i : Fin 17) : ℝ :=
  if i=3 ∨ i=14 then 1/2 else if i=0 then d.v i else 1

lemma straightCap_bound (d : StraightScalarData) (i : Fin 17) : d.v i≤ straightCap d i := by
  by_cases h : i=3 ∨ i=14
  · rw [straightCap,if_pos h]
    rcases h with rfl|rfl
    · exact d.hs0
    · exact d.hs5
  · rw [straightCap,if_neg h]
    split
    · exact le_rfl
    · exact d.unitBound i ‹i≠0›

lemma straightCap_nonneg (d : StraightScalarData) (i : Fin 17) : 0≤ straightCap d i :=
  (d.nonneg i).trans (straightCap_bound d i)

lemma straightProd_cap (d : StraightScalarData) (l : List (Fin 17)) :
    straightProd d.v l≤ straightProd (straightCap d) l := by
  induction l with
  | nil => simp [straightProd]
  | cons i l ih =>
    exact mul_le_mul (straightCap_bound d i) ih (straightProd_nonneg d l) (straightCap_nonneg d i)

lemma straightProduct_drop (d : StraightScalarData) (l q e : List (Fin 17)) (c : ℝ)
    (h : straightProd d.v l=straightProd d.v q*straightProd d.v e)
    (hc : straightProd (straightCap d) e≤c) :
    straightProd d.v l≤c*straightProd d.v q := by
  rw [h,mul_comm c]
  exact mul_le_mul_of_nonneg_left ((straightProd_cap d e).trans hc) (straightProd_nonneg d q)

/-- Replacing one actual diagonal with the square of its physical
cross modulus preserves a lower bound on the donor monomial. -/
lemma straightProduct_lower_replace (d : StraightScalarData) (l k c : List (Fin 17))
    (a m : Fin 17) (h : (d.v m)^2≤d.v a)
    (hl : straightProd d.v l=d.v a*straightProd d.v c)
    (hk : straightProd d.v k=(d.v m)^2*straightProd d.v c) :
    straightProd d.v k≤ straightProd d.v l := by
  rw [hl,hk]
  exact mul_le_mul_of_nonneg_right h (straightProd_nonneg d c)

/-- Exact weighted AM-GM scalar capacity used by the straight-path
angular certificate; the two donors carry the same physical angle.
It permits different T degrees and the true cross-contraction factors. -/
theorem straightAMGM_capacity (n p q r w : ℝ) (hn : 0≤n) (hp : 0≤p) (hq : 0≤q)
    (hr : 0≤r) (hw : 0<w) (h : n^2≤r*p*q) :
    n≤(w/2)*p+(r/(2*w))*q := by
  let A := (w/2)*p
  let B := (r/(2*w))*q
  have hA : 0≤A := by unfold A;positivity
  have hB : 0≤B := by unfold B;positivity
  have hAB : 4*A*B=r*p*q := by
    unfold A B
    field_simp [hw.ne'] <;> ring
  have hsq : n^2≤(A+B)^2 := by
    nlinarith only [h,hAB,sq_nonneg (A-B)]
  by_contra hn'
  have hlt : A+B<n := lt_of_not_ge hn'
  have hpos := mul_pos (sub_pos.mpr hlt) (show 0<n+(A+B) by linarith)
  nlinarith only [hsq,hpos]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Exact normalized variables: X,a0,b0,a1,b1,a2,b2,s0,s1,s2,m0,m1,m2,p0,p1,p2.
p_i are nonnegative PSD gaps. Algebraic relation to a_i b_i-s_i² is
not required for this angular certificate; it is used separately. -/
structure StarScalarData where
  v : Fin 16 → ℝ
  nonneg : ∀ i, 0≤v i
  hs0 : v 7 ≤ 1/2
  hs1 : v 8 ≤ 1/2
  hs2 : v 9 ≤ 1/2
  hm0 : v 10 ≤ 1
  hm1 : v 11 ≤ 1
  hm2 : v 12 ≤ 1

noncomputable def starProd (v : Fin 16 → ℝ) : List (Fin 16) → ℝ
  | [] => 1
  | i::l => v i * starProd v l

lemma starProd_nonneg (d : StarScalarData) (l : List (Fin 16)) : 0≤ starProd d.v l := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih => exact mul_nonneg (d.nonneg i) ih

noncomputable def starCap (d : StarScalarData) (i : Fin 16) : ℝ :=
  if 7 ≤ i.val ∧ i.val < 10 then 1/2 else if 10 ≤ i.val ∧ i.val < 13 then 1 else d.v i

lemma starCap_bound (d : StarScalarData) (i : Fin 16) : d.v i ≤ starCap d i := by
  fin_cases i <;> norm_num [starCap]
  all_goals first | exact d.hs0 | exact d.hs1 | exact d.hs2 | exact d.hm0 | exact d.hm1 | exact d.hm2

lemma starCap_nonneg (d : StarScalarData) (i : Fin 16) : 0≤ starCap d i :=
  (d.nonneg i).trans (starCap_bound d i)

lemma starProd_cap (d : StarScalarData) (l : List (Fin 16)) :
    starProd d.v l ≤ starProd (starCap d) l := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih =>
    exact mul_le_mul (starCap_bound d i) ih (starProd_nonneg d l) (starCap_nonneg d i)

noncomputable def starAngle (θ : Fin 6 → ℝ) : List (Fin 6 × ℤ) → ℝ
  | [] => 0
  | (i,j)::l => (j:ℝ)*θ i + starAngle θ l

noncomputable def starTerm (d : StarScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 16)) (q : List (Fin 6 × ℤ)) : ℝ :=
  starProd d.v l * rgap (starAngle θ q)

lemma starTerm_nonneg (d : StarScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 16)) (q : List (Fin 6 × ℤ)) : 0≤ starTerm d θ l q :=
  mul_nonneg (starProd_nonneg d l) (rgap_nonneg _)

lemma starProduct_drop (d : StarScalarData) (l q e : List (Fin 16)) (c : ℝ)
    (h : starProd d.v l = starProd d.v q * starProd d.v e)
    (hc : starProd (starCap d) e ≤ c) :
    starProd d.v l ≤ c*starProd d.v q := by
  rw [h,mul_comm c]
  exact mul_le_mul_of_nonneg_left ((starProd_cap d e).trans hc) (starProd_nonneg d q)

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

lemma straightProd_append (v : Fin 17 → ℝ) (l r : List (Fin 17)) :
    straightProd v (l++r)=straightProd v l*straightProd v r := by
  induction l with
  | nil => simp [straightProd]
  | cons i l ih => simp [straightProd,ih,mul_assoc]

lemma straightProd_perm (v : Fin 17 → ℝ) {l r : List (Fin 17)} (h : l.Perm r) :
    straightProd v l=straightProd v r := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [straightProd,ih]
  | swap i j l => simp [straightProd]; ring
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

lemma straightProd_lower_perms (d : StraightScalarData) (l k c : List (Fin 17))
    (a m : Fin 17) (h : (d.v m)^2≤d.v a)
    (hl : l.Perm (a::c)) (hk : k.Perm (m::m::c)) :
    straightProd d.v k≤ straightProd d.v l := by
  apply straightProduct_lower_replace d l k c a m h
  · simpa [straightProd] using straightProd_perm d.v hl
  · calc
      _ = straightProd d.v (m::m::c) := straightProd_perm d.v hk
      _ = _ := by simp [straightProd] <;> ring

lemma straightProd_drop_perm (d : StraightScalarData) (l q e : List (Fin 17))
    (c : ℝ) (h : l.Perm (q++e)) (hc : straightProd (straightCap d) e≤c) :
    straightProd d.v l≤c*straightProd d.v q := by
  exact straightProduct_drop d l q e c
    ((straightProd_perm _ h).trans (straightProd_append _ _ _)) hc

lemma straightProd_pair_perm (v : Fin 17 → ℝ) (p q r : List (Fin 17))
    (h : (p++q).Perm r) :
    straightProd v p*straightProd v q=straightProd v r := by
  rw [←straightProd_append,straightProd_perm _ h]

noncomputable def straightTerm (d : StraightScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 17)) (q : List (Fin 6 × ℤ)) : ℝ :=
  straightProd d.v l*rgap (starAngle θ q)

lemma straightTerm_nonneg (d : StraightScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 17)) (q : List (Fin 6 × ℤ)) : 0≤ straightTerm d θ l q :=
  mul_nonneg (straightProd_nonneg d l) (rgap_nonneg _)

lemma straight_scaled_AMGM_charge (n p q r u w z : ℝ)
    (hn : 0≤n) (hp : 0≤p) (hq : 0≤q) (hr : 0≤r) (hu : 0<u) (hw : 0≤w)
    (h : n^2≤r*p*q) :
    w*n*rgap z≤(w*(u/2))*p*rgap z+(w*(r/(2*u)))*q*rgap z := by
  calc
    _ ≤ w*((u/2)*p+(r/(2*u))*q)*rgap z :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (straightAMGM_capacity n p q r u hn hp hq hr hu h) hw)
        (rgap_nonneg z)
    _ = _ := by ring
end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidFourAdjacent
open scoped BigOperators

structure ExpTerm (n m : ℕ) where
  power : Fin n→ℕ
  phase : Fin m→ℤ

noncomputable def expTermValue {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpTerm n m) : ℝ := expMono v p.power*rgap (expAngle θ p.phase)

lemma expTermValue_nonneg {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (hn : ∀ i,0≤v i) (p : ExpTerm n m) : 0≤expTermValue v θ p :=
  mul_nonneg (expMono_nonneg v _ hn) (rgap_nonneg _)

lemma expMono_double {n : ℕ} (v : Fin n→ℝ) (k : Fin n→ℕ) :
    expMono v (fun i=>2*k i)=(expMono v k)^2 := by
  have he : (fun i=>2*k i)=(fun i=>k i+k i) := by
    funext i; omega
  rw [he,expMono_add,pow_two]

/-- The rational limits apply to all bounded coordinates; one explicitly
unbounded coordinate (the physical imaginary spectral parameter) can
never have an unpaid residual exponent. -/
structure ExpCone (n : ℕ) where
  v : Fin n→ℝ
  lower : List (Fin n×Fin n)
  cap : Fin n→ℚ
  unbounded : Fin n
  nonnegative : ∀ i,0≤v i
  lower_valid : ∀ p∈lower,(v p.2)^2≤v p.1
  cap_valid : ∀ i,i≠unbounded→v i≤(cap i:ℝ)

def expRatioValid {n : ℕ} (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n)
    (k l : Fin n→ℕ) (r : ℚ) : Prop :=
  (∀ i,expLowerAll k R l i≤k i) ∧ k u=expLowerAll k R l u ∧
  (∏ i,c i^(k i-expLowerAll k R l i))≤r

instance {n : ℕ} (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n)
    (k l : Fin n→ℕ) (r : ℚ) : Decidable (expRatioValid R c u k l r) := by
  unfold expRatioValid
  infer_instance

lemma expRatioValid_bound {n : ℕ} (d : ExpCone n) (k l : Fin n→ℕ) (r : ℚ)
    (h : expRatioValid d.lower d.cap d.unbounded k l r) :
    expMono d.v k≤(r:ℝ)*expMono d.v l := by
  rcases h with ⟨hd,hu,hc⟩
  apply (expRatio_bound d.v k l d.lower d.cap d.nonnegative d.lower_valid hd ?_).trans
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (expMono_nonneg d.v _ d.nonnegative)
  · intro i hi
    apply d.cap_valid i
    intro he; subst i
    exact hi (by rw [hu,Nat.sub_self])

lemma expDirectPayment {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (k : Fin n→ℕ) (p : ExpTerm n m) (r w : ℚ)
    (hw : 0≤w) (h : expRatioValid d.lower d.cap d.unbounded k p.power r) :
    (w:ℝ)*expMono d.v k*rgap (expAngle θ p.phase)≤
      ((w*r:ℚ):ℝ)*expTermValue d.v θ p := by
  have H := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (expRatioValid_bound d k p.power r h) (show (0:ℝ)≤(w:ℝ) by exact_mod_cast hw))
    (rgap_nonneg (expAngle θ p.phase))
  push_cast
  unfold expTermValue
  calc
    _ ≤ _ := H
    _ = _ := by ring

lemma expAMGMPayment {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (k : Fin n→ℕ) (p q : ExpTerm n m) (r u w : ℚ)
    (hr : 0≤r) (hu : 0<u) (hw : 0≤w)
    (h : expRatioValid d.lower d.cap d.unbounded (fun i=>2*k i) (fun i=>p.power i+q.power i) r)
    (hphase : q.phase=p.phase) :
    (w:ℝ)*expMono d.v k*rgap (expAngle θ p.phase)≤
      ((w*(u/2):ℚ):ℝ)*expTermValue d.v θ p+
      ((w*(r/(2*u)):ℚ):ℝ)*expTermValue d.v θ q := by
  have H := expRatioValid_bound d (fun i=>2*k i) (fun i=>p.power i+q.power i) r h
  rw [expMono_double,expMono_add] at H
  have G := straight_scaled_AMGM_charge (expMono d.v k) (expMono d.v p.power) (expMono d.v q.power)
    (r:ℝ) (u:ℝ) (w:ℝ) (expAngle θ p.phase)
    (expMono_nonneg d.v _ d.nonnegative) (expMono_nonneg d.v _ d.nonnegative)
    (expMono_nonneg d.v _ d.nonnegative) (by exact_mod_cast hr) (by exact_mod_cast hu)
    (by exact_mod_cast hw) (by simpa [mul_assoc] using H)
  unfold expTermValue
  rw [hphase]
  push_cast
  calc
    _ ≤ _ := G
    _ = _ := by ring

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidFourAdjacent

/-- Finite receipts name either one donor or two literal AMGM donors. -/
inductive ExpRep where
  | direct (i : ℕ) (ratio : ℚ)
  | amgm (i j : ℕ) (ratio scale : ℚ)
  deriving DecidableEq

def expRepPhase {n m : ℕ} (p : ℕ→ExpTerm n m) (r : ExpRep) : Fin m→ℤ :=
  match r with
  | .direct i _ => (p i).phase
  | .amgm i _ _ _ => (p i).phase

def expRepValid {n m : ℕ} (p : ℕ→ExpTerm n m)
    (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n) (k : Fin n→ℕ)
    (r : ExpRep) : Prop :=
  match r with
  | .direct i a => 0≤a ∧ expRatioValid R c u k (p i).power a
  | .amgm i j a b => 0≤a ∧ 0<b ∧ (∀ t,(p j).phase t=(p i).phase t) ∧
    expRatioValid R c u (fun t=>2*k t) (fun t=>(p i).power t+(p j).power t) a

instance {n m : ℕ} (p : ℕ→ExpTerm n m)
    (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n) (k : Fin n→ℕ)
    (r : ExpRep) : Decidable (expRepValid p R c u k r) := by
  cases r <;> unfold expRepValid <;> infer_instance

abbrev ExpCosts := List (ℕ×ℚ)

def expRepCosts (w : ℚ) (r : ExpRep) : ExpCosts :=
  match r with
  | .direct i a => [(i,w*a)]
  | .amgm i j a b => [(i,w*(b/2)),(j,w*(a/(2*b)))]

noncomputable def expCostsValue (v : ℕ→ℝ) (r : ExpCosts) : ℝ :=
  (r.map (fun p=>(p.2:ℝ)*v p.1)).sum

lemma expCostsValue_nil (v : ℕ→ℝ) : expCostsValue v []=0 := rfl
lemma expCostsValue_cons (v : ℕ→ℝ) (p : ℕ×ℚ) (r : ExpCosts) :
    expCostsValue v (p::r)=(p.2:ℝ)*v p.1+expCostsValue v r := rfl
lemma expCostsValue_append (v : ℕ→ℝ) (p r : ExpCosts) :
    expCostsValue v (p++r)=expCostsValue v p+expCostsValue v r := by
  simp [expCostsValue]

lemma expCostsValue_nonneg (v : ℕ→ℝ) (r : ExpCosts) (hv : ∀ i,0≤v i)
    (hr : ∀ p∈r,0≤p.2) : 0≤expCostsValue v r := by
  induction r with
  | nil => simp [expCostsValue]
  | cons p r ih =>
    rw [expCostsValue_cons]
    exact add_nonneg (mul_nonneg (by exact_mod_cast hr p (by simp)) (hv p.1))
      (ih (fun q hq=>hr q (List.mem_cons_of_mem _ hq)))

theorem expRepValid_sound {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (p : ℕ→ExpTerm n m) (k : Fin n→ℕ) (r : ExpRep) (w : ℚ)
    (hw : 0≤w) (h : expRepValid p d.lower d.cap d.unbounded k r) :
    (w:ℝ)*expMono d.v k*rgap (expAngle θ (expRepPhase p r))≤
      expCostsValue (fun i=>expTermValue d.v θ (p i)) (expRepCosts w r) := by
  cases r with
  | direct i a =>
    rcases h with ⟨ha,h⟩
    simpa [expRepPhase,expRepCosts,expCostsValue] using expDirectPayment d θ k (p i) a w hw h
  | amgm i j a b =>
    rcases h with ⟨ha,hb,hp,h⟩
    simpa [expRepPhase,expRepCosts,expCostsValue] using
      expAMGMPayment d θ k (p i) (p j) a b w ha hb hw h (funext hp)

inductive ExpCharge where
  | two (amount : ℚ) (s t : ℤ) (p q : ExpRep)
  | three (amount : ℚ) (s t u : ℤ) (p q r : ExpRep)
  deriving DecidableEq

def expChargeAmount : ExpCharge→ℚ
  | .two a _ _ _ _=>a
  | .three a _ _ _ _ _ _=>a

def expChargeCosts : ExpCharge→ExpCosts
  | .two a _ _ p q=>expRepCosts (2*a) p++expRepCosts (2*a) q
  | .three a _ _ _ p q r=>expRepCosts (3*a) p++expRepCosts (3*a) q++expRepCosts (3*a) r

def expChargeValid {n m : ℕ} (p : ℕ→ExpTerm n m)
    (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n) (k : ExpTerm n m) :
    ExpCharge→Prop
  | .two a s t x y=>0≤a ∧ (s=1∨s= -1) ∧ (t=1∨t= -1) ∧
     (∀ i,k.phase i=s*expRepPhase p x i+t*expRepPhase p y i) ∧
     expRepValid p R c u k.power x ∧ expRepValid p R c u k.power y
  | .three a s t z x y w=>0≤a ∧ (s=1∨s= -1) ∧ (t=1∨t= -1) ∧ (z=1∨z= -1) ∧
     (∀ i,k.phase i=s*expRepPhase p x i+t*expRepPhase p y i+z*expRepPhase p w i) ∧
     expRepValid p R c u k.power x ∧ expRepValid p R c u k.power y ∧
     expRepValid p R c u k.power w

instance {n m : ℕ} (p : ℕ→ExpTerm n m) (R : List (Fin n×Fin n))
    (c : Fin n→ℚ) (u : Fin n) (k : ExpTerm n m) (a : ExpCharge) :
    Decidable (expChargeValid p R c u k a) := by
  cases a <;> unfold expChargeValid <;> infer_instance

theorem expChargeValid_sound {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (p : ℕ→ExpTerm n m) (k : ExpTerm n m) (a : ExpCharge)
    (h : expChargeValid p d.lower d.cap d.unbounded k a) :
    (expChargeAmount a:ℝ)*expTermValue d.v θ k≤
      expCostsValue (fun i=>expTermValue d.v θ (p i)) (expChargeCosts a) := by
  cases a with
  | two a s t x y =>
    rcases h with ⟨ha,hs,ht,hphase,hx,hy⟩
    have H := expAngle_gap_two θ k.phase (expRepPhase p x) (expRepPhase p y) s t hs ht hphase
    have ha0 : (0:ℝ)≤a := by exact_mod_cast ha
    have H' := mul_le_mul_of_nonneg_left H (mul_nonneg ha0 (expMono_nonneg d.v k.power d.nonnegative))
    have Gx := expRepValid_sound d θ p k.power x (2*a) (by positivity) hx
    have Gy := expRepValid_sound d θ p k.power y (2*a) (by positivity) hy
    simp only [expChargeAmount,expChargeCosts,expCostsValue_append]
    change (a:ℝ)*(expMono d.v k.power*rgap (expAngle θ k.phase))≤_
    push_cast at Gx Gy
    nlinarith only [H',Gx,Gy]
  | three a s t z x y w =>
    rcases h with ⟨ha,hs,ht,hz,hphase,hx,hy,hw⟩
    have H := expAngle_gap_three θ k.phase (expRepPhase p x) (expRepPhase p y) (expRepPhase p w) s t z hs ht hz hphase
    have ha0 : (0:ℝ)≤a := by exact_mod_cast ha
    have H' := mul_le_mul_of_nonneg_left H (mul_nonneg ha0 (expMono_nonneg d.v k.power d.nonnegative))
    have Gx := expRepValid_sound d θ p k.power x (3*a) (by positivity) hx
    have Gy := expRepValid_sound d θ p k.power y (3*a) (by positivity) hy
    have Gw := expRepValid_sound d θ p k.power w (3*a) (by positivity) hw
    simp only [expChargeAmount,expChargeCosts,expCostsValue_append]
    change (a:ℝ)*(expMono d.v k.power*rgap (expAngle θ k.phase))≤_
    push_cast at Gx Gy Gw
    nlinarith only [H',Gx,Gy,Gw]

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior

/-- Each physical debt is paid by a literal list of angular charges. -/
theorem expCharges_sound {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (p : ℕ→ExpTerm n m) (k : ExpTerm n m) (a : List ExpCharge)
    (h : ∀ x∈a,expChargeValid p d.lower d.cap d.unbounded k x) :
    (((a.map expChargeAmount).sum:ℚ):ℝ)*expTermValue d.v θ k≤
      expCostsValue (fun i=>expTermValue d.v θ (p i)) (a.flatMap expChargeCosts) := by
  induction a with
  | nil => simp [expCostsValue]
  | cons x a ih =>
    have H := expChargeValid_sound d θ p k x (h x (by simp))
    have G := ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,expCostsValue_append,Rat.cast_add]
    rw [add_mul]
    exact add_le_add H G

structure ExpDebt where
  index : ℕ
  charges : List ExpCharge

def expDebtAmount (a : ExpDebt) : ℚ := (a.charges.map expChargeAmount).sum
def expDebtCosts (a : ExpDebt) : ExpCosts := a.charges.flatMap expChargeCosts

/-- Independent debt pages may be joined without repeating any scalar
ratio or angle check. -/
theorem expDebtBook_sound {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (p k : ℕ→ExpTerm n m) (a : List ExpDebt)
    (h : ∀ e∈a,∀ x∈e.charges,expChargeValid p d.lower d.cap d.unbounded (k e.index) x) :
    expCostsValue (fun i=>expTermValue d.v θ (k i)) (a.map (fun e=>(e.index,expDebtAmount e)))≤
      expCostsValue (fun i=>expTermValue d.v θ (p i)) (a.flatMap expDebtCosts) := by
  induction a with
  | nil => simp [expCostsValue]
  | cons e a ih =>
    simp only [List.map_cons,List.flatMap_cons,expCostsValue_cons,expCostsValue_append]
    exact add_le_add (expCharges_sound d θ p (k e.index) e.charges (h e (by simp)))
      (ih (fun f hf=>h f (List.mem_cons_of_mem _ hf)))

lemma expCostsValue_perm (v : ℕ→ℝ) {a b : ExpCosts} (h : a.Perm b) :
    expCostsValue v a=expCostsValue v b := by
  unfold expCostsValue
  exact (h.map _).sum_eq

/-- Collapse adjacent payments at the same actual donor, exactly over ℚ. -/
def expCostsCollapseAux (p : ℕ×ℚ) : ExpCosts→ExpCosts
  | []=>[p]
  | q::qs=>if p.1=q.1 then expCostsCollapseAux (p.1,p.2+q.2) qs
    else p::expCostsCollapseAux q qs

def expCostsCollapse : ExpCosts→ExpCosts
  | []=>[]
  | p::ps=>expCostsCollapseAux p ps

lemma expCostsCollapseAux_sound (v : ℕ→ℝ) (p : ℕ×ℚ) (a : ExpCosts) :
    expCostsValue v (expCostsCollapseAux p a)=expCostsValue v (p::a) := by
  induction a generalizing p with
  | nil => rfl
  | cons q a ih =>
    unfold expCostsCollapseAux
    by_cases h : p.1=q.1
    · rw [if_pos h,ih]
      simp only [expCostsValue_cons,Prod.fst,Prod.snd,Rat.cast_add,h]
      ring
    · rw [if_neg h,expCostsValue_cons,ih]
      rfl

lemma expCostsCollapse_sound (v : ℕ→ℝ) (a : ExpCosts) :
    expCostsValue v (expCostsCollapse a)=expCostsValue v a := by
  cases a with
  | nil => rfl
  | cons p a => exact expCostsCollapseAux_sound v p a

def expCostsSortedCompact (a : ExpCosts) : ExpCosts :=
  expCostsCollapse (a.mergeSort (fun p q=>p.1≤q.1))

lemma expCostsSortedCompact_sound (v : ℕ→ℝ) (a : ExpCosts) :
    expCostsValue v (expCostsSortedCompact a)=expCostsValue v a := by
  rw [expCostsSortedCompact,expCostsCollapse_sound]
  exact expCostsValue_perm v (List.mergeSort_perm _ _)

/-- Equality of an exact compact payment book plus nonnegative unused
capacity with the original coefficient list verifies no donor overspent. -/
theorem expCostsBudget_sound (v : ℕ→ℝ) (pay spare capacity : ExpCosts)
    (hv : ∀ i,0≤v i) (hs : ∀ p∈spare,0≤p.2)
    (h : expCostsSortedCompact (pay++spare)=capacity) :
    expCostsValue v pay≤expCostsValue v capacity := by
  have H := expCostsSortedCompact_sound v (pay++spare)
  rw [h,expCostsValue_append] at H
  rw [H]
  exact le_add_of_nonneg_right (expCostsValue_nonneg v spare hv hs)

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.FivePathBOriginalNormalizedPolynomialV1
open Matrix MvPolynomial Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior
open scoped BigOperators
noncomputable def powerFinsupp (t:ExpTerm 18 7):Fin 18→₀ℕ :=
  (Finsupp.equivFunOnFinite : (Fin 18→₀ℕ) ≃ (Fin 18→ℕ)).symm t.power
lemma powerFinsupp_apply (t:ExpTerm 18 7) (i:Fin 18) : powerFinsupp t i=t.power i := rfl
noncomputable def expectedTerm (θ:Fin 7→ℝ)(c:ℚ)(t:ExpTerm 18 7):MvPolynomial (Fin 18) ℝ :=
  monomial (powerFinsupp t) ((c:ℝ)*rgap (expAngle θ t.phase))
lemma expectedTerm_eval (v:Fin 18→ℝ)(θ:Fin 7→ℝ)(c:ℚ)(t:ExpTerm 18 7):
    MvPolynomial.eval v (expectedTerm θ c t)=(c:ℝ)*expTermValue v θ t := by
  rw [expectedTerm,eval_monomial,Finsupp.prod_fintype (powerFinsupp t) (fun i n=>v i^n) (fun _=>pow_zero _)]
  simp only [powerFinsupp_apply,expTermValue,expMono]
  ring
def cleanTerm (t:ExpTerm 18 7):Prop := min (t.power 1) (t.power 2)=0 ∧ min (t.power 13) (t.power 14)=0
instance (t:ExpTerm 18 7):Decidable (cleanTerm t) := by unfold cleanTerm;infer_instance
lemma normWeight_clean (v:Fin 18→ℝ)(t:ExpTerm 18 7)(h:cleanTerm t):
    normWeight v (powerFinsupp t)=expMono v t.power := by
  rcases h with ⟨h0,h1⟩
  have H (i:Fin 18):take (powerFinsupp t) i=0 := by
    simp [take,powerFinsupp_apply,h0,h1]
  unfold normWeight expMono
  simp only [H,Nat.sub_zero,powerFinsupp_apply,h0,h1,pow_zero,mul_one]
lemma normLinear_expectedTerm_of_clean (v:Fin 18→ℝ)(θ:Fin 7→ℝ)(c:ℚ)(t:ExpTerm 18 7)(h:cleanTerm t):
    normLinear v (expectedTerm θ c t)=(c:ℝ)*expTermValue v θ t := by
  rw [expectedTerm,normLinear_monomial,normWeight_clean v t h,expTermValue]
  ring
end Astra2.FivePathBOriginalNormalizedPolynomialV1
end

section
namespace Astra2.BenzenoidTwoAdjacent

open Matrix

/-- Literal four-by-four determinant expansion, used to authenticate the exact
    four-terminal Fourier gap table. -/
theorem det_four_literal (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det =
    M 0 0*(M 1 1*(M 2 2*M 3 3-M 2 3*M 3 2)-M 1 2*(M 2 1*M 3 3-M 2 3*M 3 1)+M 1 3*(M 2 1*M 3 2-M 2 2*M 3 1)) -
    M 0 1*(M 1 0*(M 2 2*M 3 3-M 2 3*M 3 2)-M 1 2*(M 2 0*M 3 3-M 2 3*M 3 0)+M 1 3*(M 2 0*M 3 2-M 2 2*M 3 0)) +
    M 0 2*(M 1 0*(M 2 1*M 3 3-M 2 3*M 3 1)-M 1 1*(M 2 0*M 3 3-M 2 3*M 3 0)+M 1 3*(M 2 0*M 3 1-M 2 1*M 3 0)) -
    M 0 3*(M 1 0*(M 2 1*M 3 2-M 2 2*M 3 1)-M 1 1*(M 2 0*M 3 2-M 2 2*M 3 0)+M 1 2*(M 2 0*M 3 1-M 2 1*M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove] <;> ring


end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_0 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    ((d1 * ((d2 * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + g) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))))))) + ((-1) * (d1 * ((d2 * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + (g * y)) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))))))))) = (((((2 * d1) * (e * (c ^ 2))) + ((((-1) * V) * (d1 * (e * (c ^ 2)))) + (((-1) * d1) * (e * (v * (c ^ 2)))))) + (((((-2) * a) * (c * (d1 * g))) + ((2 * a) * (d1 * (d2 * e)))) + (((2 * c) * (d1 * (d3 * g))) + ((2 * c) * (d1 * (e * g)))))) + (((((Y * a) * (c * (d1 * g))) + ((a * c) * (d1 * (g * y)))) + ((((-1) * (V * a)) * (d1 * (d2 * e))) + (((-1) * (Y * c)) * (d1 * (d3 * g))))) + (((((-1) * (a * d1)) * (d2 * (e * v))) + (((-1) * (c * d1)) * (d3 * (g * y)))) + ((((-1) * (V * c)) * ((d1 * e) * (g * y))) + (((-1) * (Y * c)) * ((d1 * e) * (g * v))))))) := by
  calc
    _ = (((((2 * d1) * (e * (c ^ 2))) + ((((-1) * V) * (d1 * (e * (c ^ 2)))) + (((-1) * d1) * (e * (v * (c ^ 2)))))) + (((((-2) * a) * (c * (d1 * g))) + ((2 * a) * (d1 * (d2 * e)))) + (((2 * c) * (d1 * (d3 * g))) + ((2 * c) * (d1 * (e * g)))))) + (((((Y * a) * (c * (d1 * g))) + ((a * c) * (d1 * (g * y)))) + ((((-1) * (V * a)) * (d1 * (d2 * e))) + (((-1) * (Y * c)) * (d1 * (d3 * g))))) + (((((-1) * (a * d1)) * (d2 * (e * v))) + (((-1) * (c * d1)) * (d3 * (g * y)))) + ((((-1) * (V * c)) * ((d1 * e) * (g * y))) + (((-1) * (Y * c)) * ((d1 * e) * (g * v))))))) + (((d1 * (d2 * (e ^ 2))) * (v*V-1)) + ((((d1 * d3) * ((J ^ 2) * (g ^ 2))) * (y*Y-1)) + (((((((-2) * d1) * (e * (c ^ 2))) + (((V * d1) * (e * (c ^ 2))) + ((d1 * e) * (v * (c ^ 2))))) + ((((-2) * c) * (d1 * (d3 * g))) + ((((-2) * c) * (d1 * (e * g))) + ((2 * a) * (c * (d1 * g)))))) + ((((Y * c) * (d1 * (d3 * g))) + (((c * d1) * (d3 * (g * y))) + (((-1) * (Y * a)) * (c * (d1 * g))))) + ((((-1) * (a * c)) * (d1 * (g * y))) + (((V * (c * d1)) * (e * (g * y))) + ((Y * (c * d1)) * (e * (g * v))))))) * (J^2+1)))) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_1 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    (((b + ((-1) * a)) * (((a + ((-1) * b)) * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f))))))))) + ((-1) * ((((-1) * a) + (b * z)) * (((a + ((-1) * (Z * b))) * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f)))))))))))) = ((((((((-2) * (b * (a ^ 3))) + ((-2) * (e * (a ^ 3)))) + ((V * (e * (a ^ 3))) + (Z * (b * (a ^ 3))))) + (((b * (d3 * (c ^ 2))) + (b * (d4 * (c ^ 2)))) + ((b * (z * (a ^ 3))) + (c * (f * (a ^ 2)))))) + ((((c * (g * (a ^ 2))) + (e * (v * (a ^ 3)))) + ((f * (g * (a ^ 2))) + (((-2) * a) * (b * (c ^ 2))))) + (((((-2) * a) * (b * (e ^ 2))) + (((-2) * a) * (e * (b ^ 2)))) + ((((-2) * a) * (e * (c ^ 2))) + ((2 * b) * (e * (c ^ 2))))))) + ((((((4 * b) * (e * (a ^ 2))) + ((V * a) * (e * (b ^ 2)))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (e ^ 2))))) + ((((a * b) * (z * (e ^ 2))) + ((a * e) * (v * (b ^ 2)))) + (((a * e) * (v * (c ^ 2))) + ((b * c) * (d3 * g))))) + (((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g)))) + (((((-1) * W) * (c * (f * (a ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + ((((((((-1) * a) * (c * (d3 * g))) + (((-1) * a) * (c * (d4 * f)))) + ((((-1) * a) * (c * (e * f))) + (((-1) * a) * (c * (e * g))))) + (((((-1) * a) * (e * (f * g))) + (((-1) * b) * (d3 * (z * (c ^ 2))))) + ((((-1) * b) * (d4 * (z * (c ^ 2)))) + (((-1) * c) * (g * (y * (a ^ 2))))))) + (((((2 * a) * (b * (d3 * d4))) + ((2 * a) * (b * (z * (c ^ 2))))) + (((W * a) * (c * (d4 * f))) + ((a * c) * (d3 * (g * y))))) + (((((-1) * (V * Z)) * (b * (e * (a ^ 2)))) + (((-1) * (V * b)) * (e * (z * (a ^ 2))))) + ((((-1) * (V * b)) * (e * (z * (c ^ 2)))) + (((-1) * (W * f)) * (g * (y * (a ^ 2)))))))) + (((((((-1) * (Z * a)) * (b * (d3 * d4))) + (((-1) * (Z * b)) * (e * (v * (a ^ 2))))) + ((((-1) * (a * b)) * (d3 * (d4 * z))) + (((-1) * (b * e)) * (v * (z * (a ^ 2)))))) + (((((-1) * (b * e)) * (v * (z * (c ^ 2)))) + ((V * (W * a)) * (c * (e * f)))) + (((V * (a * c)) * (e * (g * y))) + ((W * (a * b)) * (c * (f * z)))))) + (((((a * (b * c)) * (g * (y * z))) + (((-1) * (W * b)) * ((c * d4) * (f * z)))) + ((((-1) * (b * c)) * ((d3 * g) * (y * z))) + ((V * (W * a)) * ((e * f) * (g * y))))) + ((((W * (a * b)) * ((f * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((c * e) * (f * z)))) + (((((-1) * V) * (b * c)) * ((e * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((e * f) * (g * (y * z)))))))))) := by
  calc
    _ = ((((((((-2) * (b * (a ^ 3))) + ((-2) * (e * (a ^ 3)))) + ((V * (e * (a ^ 3))) + (Z * (b * (a ^ 3))))) + (((b * (d3 * (c ^ 2))) + (b * (d4 * (c ^ 2)))) + ((b * (z * (a ^ 3))) + (c * (f * (a ^ 2)))))) + ((((c * (g * (a ^ 2))) + (e * (v * (a ^ 3)))) + ((f * (g * (a ^ 2))) + (((-2) * a) * (b * (c ^ 2))))) + (((((-2) * a) * (b * (e ^ 2))) + (((-2) * a) * (e * (b ^ 2)))) + ((((-2) * a) * (e * (c ^ 2))) + ((2 * b) * (e * (c ^ 2))))))) + ((((((4 * b) * (e * (a ^ 2))) + ((V * a) * (e * (b ^ 2)))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (e ^ 2))))) + ((((a * b) * (z * (e ^ 2))) + ((a * e) * (v * (b ^ 2)))) + (((a * e) * (v * (c ^ 2))) + ((b * c) * (d3 * g))))) + (((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g)))) + (((((-1) * W) * (c * (f * (a ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + ((((((((-1) * a) * (c * (d3 * g))) + (((-1) * a) * (c * (d4 * f)))) + ((((-1) * a) * (c * (e * f))) + (((-1) * a) * (c * (e * g))))) + (((((-1) * a) * (e * (f * g))) + (((-1) * b) * (d3 * (z * (c ^ 2))))) + ((((-1) * b) * (d4 * (z * (c ^ 2)))) + (((-1) * c) * (g * (y * (a ^ 2))))))) + (((((2 * a) * (b * (d3 * d4))) + ((2 * a) * (b * (z * (c ^ 2))))) + (((W * a) * (c * (d4 * f))) + ((a * c) * (d3 * (g * y))))) + (((((-1) * (V * Z)) * (b * (e * (a ^ 2)))) + (((-1) * (V * b)) * (e * (z * (a ^ 2))))) + ((((-1) * (V * b)) * (e * (z * (c ^ 2)))) + (((-1) * (W * f)) * (g * (y * (a ^ 2)))))))) + (((((((-1) * (Z * a)) * (b * (d3 * d4))) + (((-1) * (Z * b)) * (e * (v * (a ^ 2))))) + ((((-1) * (a * b)) * (d3 * (d4 * z))) + (((-1) * (b * e)) * (v * (z * (a ^ 2)))))) + (((((-1) * (b * e)) * (v * (z * (c ^ 2)))) + ((V * (W * a)) * (c * (e * f)))) + (((V * (a * c)) * (e * (g * y))) + ((W * (a * b)) * (c * (f * z)))))) + (((((a * (b * c)) * (g * (y * z))) + (((-1) * (W * b)) * ((c * d4) * (f * z)))) + ((((-1) * (b * c)) * ((d3 * g) * (y * z))) + ((V * (W * a)) * ((e * f) * (g * y))))) + ((((W * (a * b)) * ((f * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((c * e) * (f * z)))) + (((((-1) * V) * (b * c)) * ((e * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((e * f) * (g * (y * z)))))))))) + ((((((-1) * ((a ^ 2) * (b ^ 2))) + (d3 * (d4 * (b ^ 2)))) + (((V * a) * (e * (b ^ 2))) + (((a * e) * (v * (b ^ 2))) + (((-1) * V) * (v * ((b ^ 2) * (e ^ 2))))))) * (z*Z-1)) + ((((((-1) * ((a ^ 2) * (e ^ 2))) + ((-1) * ((b ^ 2) * (e ^ 2)))) + (((Z * a) * (b * (e ^ 2))) + ((a * b) * (z * (e ^ 2))))) * (v*V-1)) + (((((((((-1) * b) * (d3 * (c ^ 2))) + (((-1) * b) * (d4 * (c ^ 2)))) + ((((-1) * c) * (f * (a ^ 2))) + ((((-1) * c) * (g * (a ^ 2))) + (((-1) * f) * (g * (a ^ 2)))))) + (((((-2) * b) * (e * (c ^ 2))) + (((2 * a) * (b * (c ^ 2))) + ((2 * a) * (e * (c ^ 2))))) + (((W * c) * (f * (a ^ 2))) + (((a * b) * (c * f)) + ((a * b) * (c * g)))))) + (((((a * b) * (f * g)) + ((a * c) * (d3 * g))) + (((a * c) * (d4 * f)) + (((a * c) * (e * f)) + ((a * c) * (e * g))))) + ((((a * e) * (f * g)) + (((b * d3) * (z * (c ^ 2))) + ((b * d4) * (z * (c ^ 2))))) + (((c * g) * (y * (a ^ 2))) + ((((-1) * V) * (a * (e * (c ^ 2)))) + (((-1) * a) * (e * (v * (c ^ 2))))))))) + (((((((-1) * b) * (c * (d3 * g))) + (((-1) * b) * (c * (d4 * f)))) + ((((-1) * b) * (c * (e * f))) + ((((-1) * b) * (c * (e * g))) + (((-1) * b) * (e * (f * g)))))) + (((((-2) * a) * (b * (z * (c ^ 2)))) + (((V * b) * (e * (z * (c ^ 2)))) + ((W * f) * (g * (y * (a ^ 2)))))) + (((b * e) * (v * (z * (c ^ 2)))) + ((((-1) * (W * a)) * (c * (d4 * f))) + (((-1) * (a * c)) * (d3 * (g * y))))))) + (((((W * (b * c)) * (d4 * (f * z))) + ((b * (c * d3)) * (g * (y * z)))) + ((((-1) * (V * W)) * ((a * c) * (e * f))) + ((((-1) * (V * a)) * ((c * e) * (g * y))) + (((-1) * (W * a)) * ((b * c) * (f * z)))))) + (((((-1) * (a * b)) * ((c * g) * (y * z))) + (((V * (W * b)) * ((c * e) * (f * z))) + ((V * (b * c)) * ((e * g) * (y * z))))) + (((((-1) * V) * (W * a)) * ((e * f) * (g * y))) + (((((-1) * W) * (a * b)) * ((f * g) * (y * z))) + (((V * W) * (b * e)) * ((f * g) * (y * z))))))))) * (J^2+1)))) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_2 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    ((J * ((c + (f * w)) * (((a + ((-1) * (Z * b))) * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g))))))))))) + (((-1) * J) * ((c + f) * (((a + ((-1) * b)) * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g))))))))))) = ((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (b * (d4 * (c ^ 2))))) + (((b * (e * (c ^ 2))) + (c * (f * (a ^ 2)))) + ((c * (g * (a ^ 2))) + (d2 * (e * (c ^ 2)))))) + (((f * (g * (a ^ 2))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3))))) + (((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2)))) + (((2 * c) * (f * (g ^ 2))) + ((2 * c) * (g * (f ^ 2))))))) + (((((3 * f) * (g * (c ^ 2))) + (((Z * a) * (b * (c ^ 2))) + ((a * e) * (v * (c ^ 2))))) + ((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g))))) + (((((c * d2) * (e * f)) + (((-1) * W) * (c * (f * (g ^ 2))))) + ((((-1) * Y) * (c * (g * (a ^ 2)))) + (((-1) * Y) * (c * (g * (f ^ 2)))))) + (((((-1) * Z) * (b * (d4 * (c ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + (((((((-1) * a) * (c * (d2 * f))) + ((((-1) * a) * (c * (d4 * f))) + (((-1) * a) * (c * (e * f))))) + (((((-1) * a) * (c * (e * g))) + (((-1) * a) * (e * (f * g)))) + ((((-1) * c) * (f * (w * (a ^ 2)))) + (((-1) * c) * (f * (w * (g ^ 2))))))) + ((((((-1) * c) * (g * (y * (f ^ 2)))) + (((-1) * d2) * (e * (v * (c ^ 2))))) + (((2 * c) * (d2 * (d4 * f))) + ((a * c) * (d2 * (f * w))))) + ((((a * c) * (d4 * (f * w))) + (((-1) * (W * Y)) * (f * (g * (c ^ 2))))) + ((((-1) * (W * c)) * (d2 * (d4 * f))) + (((-1) * (W * f)) * (g * (y * (c ^ 2)))))))) + ((((((-1) * (Y * f)) * (g * (w * (a ^ 2)))) + ((((-1) * (Y * f)) * (g * (w * (c ^ 2)))) + (((-1) * (Z * b)) * (e * (v * (c ^ 2)))))) + (((((-1) * (c * d2)) * (d4 * (f * w))) + ((Y * (Z * a)) * (b * (c * g)))) + (((Y * (a * c)) * (e * (g * v))) + ((Z * (a * b)) * (c * (f * w)))))) + (((((a * (c * e)) * (f * (v * w))) + (((-1) * (Z * b)) * ((c * d4) * (f * w)))) + ((((-1) * (c * d2)) * ((e * f) * (v * w))) + ((Y * (Z * a)) * ((b * f) * (g * w))))) + ((((Y * (a * e)) * ((f * g) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((c * e) * (g * v)))) + (((((-1) * Z) * (b * c)) * ((e * f) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((e * f) * (g * (v * w)))))))))) := by
  calc
    _ = ((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (b * (d4 * (c ^ 2))))) + (((b * (e * (c ^ 2))) + (c * (f * (a ^ 2)))) + ((c * (g * (a ^ 2))) + (d2 * (e * (c ^ 2)))))) + (((f * (g * (a ^ 2))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3))))) + (((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2)))) + (((2 * c) * (f * (g ^ 2))) + ((2 * c) * (g * (f ^ 2))))))) + (((((3 * f) * (g * (c ^ 2))) + (((Z * a) * (b * (c ^ 2))) + ((a * e) * (v * (c ^ 2))))) + ((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g))))) + (((((c * d2) * (e * f)) + (((-1) * W) * (c * (f * (g ^ 2))))) + ((((-1) * Y) * (c * (g * (a ^ 2)))) + (((-1) * Y) * (c * (g * (f ^ 2)))))) + (((((-1) * Z) * (b * (d4 * (c ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + (((((((-1) * a) * (c * (d2 * f))) + ((((-1) * a) * (c * (d4 * f))) + (((-1) * a) * (c * (e * f))))) + (((((-1) * a) * (c * (e * g))) + (((-1) * a) * (e * (f * g)))) + ((((-1) * c) * (f * (w * (a ^ 2)))) + (((-1) * c) * (f * (w * (g ^ 2))))))) + ((((((-1) * c) * (g * (y * (f ^ 2)))) + (((-1) * d2) * (e * (v * (c ^ 2))))) + (((2 * c) * (d2 * (d4 * f))) + ((a * c) * (d2 * (f * w))))) + ((((a * c) * (d4 * (f * w))) + (((-1) * (W * Y)) * (f * (g * (c ^ 2))))) + ((((-1) * (W * c)) * (d2 * (d4 * f))) + (((-1) * (W * f)) * (g * (y * (c ^ 2)))))))) + ((((((-1) * (Y * f)) * (g * (w * (a ^ 2)))) + ((((-1) * (Y * f)) * (g * (w * (c ^ 2)))) + (((-1) * (Z * b)) * (e * (v * (c ^ 2)))))) + (((((-1) * (c * d2)) * (d4 * (f * w))) + ((Y * (Z * a)) * (b * (c * g)))) + (((Y * (a * c)) * (e * (g * v))) + ((Z * (a * b)) * (c * (f * w)))))) + (((((a * (c * e)) * (f * (v * w))) + (((-1) * (Z * b)) * ((c * d4) * (f * w)))) + ((((-1) * (c * d2)) * ((e * f) * (v * w))) + ((Y * (Z * a)) * ((b * f) * (g * w))))) + ((((Y * (a * e)) * ((f * g) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((c * e) * (g * v)))) + (((((-1) * Z) * (b * c)) * ((e * f) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((e * f) * (g * (v * w)))))))))) + (((((((-1) * (J ^ 4)) * ((c ^ 2) * (f ^ 2))) + ((d2 * d4) * ((J ^ 2) * (f ^ 2)))) + ((((-1) * (Y * c)) * (g * ((J ^ 4) * (f ^ 2)))) + ((((-1) * (Y * y)) * ((J ^ 4) * ((f ^ 2) * (g ^ 2)))) + (((-1) * (c * g)) * (y * ((J ^ 4) * (f ^ 2))))))) * (w*W-1)) + (((((((-1) * (J ^ 4)) * ((c ^ 2) * (g ^ 2))) + (((-1) * (J ^ 4)) * ((f ^ 2) * (g ^ 2)))) + ((((-1) * (W * c)) * (f * ((J ^ 4) * (g ^ 2)))) + (((-1) * (c * f)) * (w * ((J ^ 4) * (g ^ 2)))))) * (y*Y-1)) + (((((((((-1) * (f * (c ^ 3))) + ((-1) * (g * (c ^ 3)))) + ((W * (f * (c ^ 3))) + (Y * (g * (c ^ 3))))) + (((a * (b * (c ^ 2))) + (a * (e * (c ^ 2)))) + ((f * ((J ^ 2) * (c ^ 3))) + ((g * ((J ^ 2) * (c ^ 3))) + (((-1) * b) * (d4 * (c ^ 2))))))) + ((((((-1) * b) * (e * (c ^ 2))) + (((-1) * c) * (f * (a ^ 2)))) + ((((-1) * c) * (g * (a ^ 2))) + (((-1) * d2) * (e * (c ^ 2))))) + (((((-1) * f) * (g * (a ^ 2))) + (((-3) * f) * (g * (c ^ 2)))) + ((((-2) * c) * (f * (g ^ 2))) + ((((-2) * c) * (g * (f ^ 2))) + ((W * c) * (f * (g ^ 2)))))))) + ((((((Y * c) * (g * (a ^ 2))) + ((Y * c) * (g * (f ^ 2)))) + (((Z * b) * (d4 * (c ^ 2))) + ((a * b) * (c * f)))) + ((((a * b) * (c * g)) + ((a * b) * (f * g))) + (((a * c) * (d2 * f)) + (((a * c) * (d4 * f)) + ((a * c) * (e * f)))))) + (((((a * c) * (e * g)) + ((a * e) * (f * g))) + (((c * f) * (w * (a ^ 2))) + ((c * f) * (w * (g ^ 2))))) + ((((c * g) * (y * (f ^ 2))) + ((d2 * e) * (v * (c ^ 2)))) + ((((-1) * W) * (f * ((J ^ 2) * (c ^ 3)))) + ((((-1) * Y) * (g * ((J ^ 2) * (c ^ 3)))) + (((-1) * Z) * (a * (b * (c ^ 2)))))))))) + ((((((((-1) * a) * (e * (v * (c ^ 2)))) + (((-1) * b) * (c * (d4 * f)))) + ((((-1) * b) * (c * (e * f))) + (((-1) * b) * (c * (e * g))))) + (((((-1) * b) * (e * (f * g))) + (((-1) * c) * (d2 * (e * f)))) + ((((-2) * c) * (d2 * (d4 * f))) + (((2 * c) * (f * ((J ^ 2) * (g ^ 2)))) + ((2 * c) * (g * ((J ^ 2) * (f ^ 2)))))))) + (((((3 * f) * (g * ((J ^ 2) * (c ^ 2)))) + ((W * Y) * (f * (g * (c ^ 2))))) + (((W * c) * (d2 * (d4 * f))) + ((W * f) * (g * (y * (c ^ 2)))))) + ((((Y * f) * (g * (w * (a ^ 2)))) + ((Y * f) * (g * (w * (c ^ 2))))) + (((Z * b) * (e * (v * (c ^ 2)))) + (((c * d2) * (d4 * (f * w))) + (((-1) * (W * c)) * (f * ((J ^ 2) * (g ^ 2))))))))) + (((((((-1) * (Y * c)) * (g * ((J ^ 2) * (f ^ 2)))) + (((-1) * (a * c)) * (d2 * (f * w)))) + ((((-1) * (a * c)) * (d4 * (f * w))) + (((-1) * (c * f)) * (w * ((J ^ 2) * (g ^ 2)))))) + (((((-1) * (c * g)) * (y * ((J ^ 2) * (f ^ 2)))) + ((Z * (b * c)) * (d4 * (f * w)))) + (((c * (d2 * e)) * (f * (v * w))) + ((((-1) * (W * Y)) * ((f * g) * ((J ^ 2) * (c ^ 2)))) + (((-1) * (W * f)) * ((g * y) * ((J ^ 2) * (c ^ 2)))))))) + ((((((-1) * (Y * Z)) * ((a * b) * (c * g))) + (((-1) * (Y * a)) * ((c * e) * (g * v)))) + ((((-1) * (Y * f)) * ((g * w) * ((J ^ 2) * (c ^ 2)))) + ((((-1) * (Z * a)) * ((b * c) * (f * w))) + (((-1) * (a * c)) * ((e * f) * (v * w)))))) + ((((Y * (Z * b)) * ((c * e) * (g * v))) + ((Z * (b * c)) * ((e * f) * (v * w)))) + (((((-1) * Y) * (Z * a)) * ((b * f) * (g * w))) + (((((-1) * Y) * (a * e)) * ((f * g) * (v * w))) + (((Y * Z) * (b * e)) * ((f * g) * (v * w)))))))))) * (J^2+1)))) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_3 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    ((J * (c * (((a + ((-1) * b)) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f)))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g)))))))))) + (((-1) * J) * (c * (((a + ((-1) * (Z * b))) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f))))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g)))))))))))) = ((((((-1) * (f * (c ^ 3))) + (((-1) * (g * (c ^ 3))) + (W * (f * (c ^ 3))))) + ((Y * (g * (c ^ 3))) + ((b * (d3 * (c ^ 2))) + (b * (e * (c ^ 2)))))) + (((d2 * (e * (c ^ 2))) + ((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2))))) + ((((-1) * f) * (g * (c ^ 2))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (c ^ 2))))))) + (((((b * c) * (d3 * g)) + (((c * d2) * (e * f)) + (((-1) * V) * (d2 * (e * (c ^ 2)))))) + ((((-1) * Z) * (b * (d3 * (c ^ 2)))) + ((((-1) * a) * (c * (d2 * f))) + (((-1) * a) * (c * (d3 * g)))))) + ((((W * Y) * (f * (g * (c ^ 2)))) + (((W * a) * (c * (d2 * f))) + ((Y * a) * (c * (d3 * g))))) + ((((-1) * (V * Z)) * (b * (e * (c ^ 2)))) + ((((-1) * (V * W)) * ((c * d2) * (e * f))) + (((-1) * (Y * Z)) * ((b * c) * (d3 * g)))))))) := by
  calc
    _ = ((((((-1) * (f * (c ^ 3))) + (((-1) * (g * (c ^ 3))) + (W * (f * (c ^ 3))))) + ((Y * (g * (c ^ 3))) + ((b * (d3 * (c ^ 2))) + (b * (e * (c ^ 2)))))) + (((d2 * (e * (c ^ 2))) + ((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2))))) + ((((-1) * f) * (g * (c ^ 2))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (c ^ 2))))))) + (((((b * c) * (d3 * g)) + (((c * d2) * (e * f)) + (((-1) * V) * (d2 * (e * (c ^ 2)))))) + ((((-1) * Z) * (b * (d3 * (c ^ 2)))) + ((((-1) * a) * (c * (d2 * f))) + (((-1) * a) * (c * (d3 * g)))))) + ((((W * Y) * (f * (g * (c ^ 2)))) + (((W * a) * (c * (d2 * f))) + ((Y * a) * (c * (d3 * g))))) + ((((-1) * (V * Z)) * (b * (e * (c ^ 2)))) + ((((-1) * (V * W)) * ((c * d2) * (e * f))) + (((-1) * (Y * Z)) * ((b * c) * (d3 * g)))))))) + ((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (a * (b * (c ^ 2))))) + (((a * (e * (c ^ 2))) + (f * (g * (c ^ 2)))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3)))))) + ((((((-1) * b) * (d3 * (c ^ 2))) + (((-1) * b) * (e * (c ^ 2)))) + ((((-1) * d2) * (e * (c ^ 2))) + (((-1) * f) * ((J ^ 2) * (c ^ 3))))) + (((((-1) * g) * ((J ^ 2) * (c ^ 3))) + ((V * d2) * (e * (c ^ 2)))) + (((W * f) * ((J ^ 2) * (c ^ 3))) + ((Y * g) * ((J ^ 2) * (c ^ 3))))))) + (((((Z * b) * (d3 * (c ^ 2))) + (((a * c) * (d2 * f)) + ((a * c) * (d3 * g)))) + (((((-1) * V) * (a * (e * (c ^ 2)))) + (((-1) * Z) * (a * (b * (c ^ 2))))) + ((((-1) * b) * (c * (d3 * g))) + (((-1) * c) * (d2 * (e * f)))))) + ((((((-1) * f) * (g * ((J ^ 2) * (c ^ 2)))) + ((V * Z) * (b * (e * (c ^ 2))))) + ((((-1) * (W * Y)) * (f * (g * (c ^ 2)))) + (((-1) * (W * a)) * (c * (d2 * f))))) + (((((-1) * (Y * a)) * (c * (d3 * g))) + ((V * (W * c)) * (d2 * (e * f)))) + (((W * (Y * f)) * (g * ((J ^ 2) * (c ^ 2)))) + ((Y * (Z * b)) * (c * (d3 * g)))))))) * (J^2+1)) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidTwoAdjacent
open Matrix

/-- Join the independently checked four exact pages. -/
theorem four_terminal_fourier (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    (!![d1, a - b, -J * (c + f), -J * c;
      a - b, d2, -J * c, -J * (c + g);
      -J * (c + f), -J * c, d3, a - e;
      -J * c, -J * (c + g), a - e, d4] : Matrix (Fin 4) (Fin 4) ℂ).det -
    (!![d1, a - b * z, -J * (c + f * w), -J * c;
      -Z * b + a, d2, -J * c, -J * (c + g * y);
      -J * (W * f + c), -J * c, d3, a - e * v;
      -J * c, -J * (Y * g + c), -V * e + a, d4] : Matrix (Fin 4) (Fin 4) ℂ).det =
    (c * g * (a ^ 2 - a * d1 - a * d3 + d1 * d3 + f ^ 2)) * (2 - y - Y) +
    (f * g * (a ^ 2 + c ^ 2)) * (2 - Y * w - W * y) +
    (c * f * (a ^ 2 - a * d2 - a * d4 + d2 * d4 + g ^ 2)) * (2 - w - W) +
    (-c * e * g * (a - d1)) * (2 - Y * v - V * y) +
    (-e * (a ^ 3 + a * b ^ 2 + 2 * a * c ^ 2 - a * d1 * d2 - c ^ 2 * d1 - c ^ 2 * d2)) * (2 - v - V) +
    (-a * e * f * g) * (2 - Y * v * w - V * W * y) +
    (-c * e * f * (a - d2)) * (2 - v * w - V * W) +
    (b * c * e * f) * (2 - V * W * z - Z * v * w) +
    (b * e * f * g) * (2 - V * W * y * z - Y * Z * v * w) +
    (b * e * (a ^ 2 + c ^ 2)) * (2 - V * z - Z * v) +
    (b * c * e * g) * (2 - V * y * z - Y * Z * v) +
    (-b * c * f * (a - d4)) * (2 - W * z - Z * w) +
    (-a * b * f * g) * (2 - W * y * z - Y * Z * w) +
    (-b * (a ^ 3 + 2 * a * c ^ 2 - a * d3 * d4 + a * e ^ 2 - c ^ 2 * d3 - c ^ 2 * d4)) * (2 - z - Z) +
    (-b * c * g * (a - d3)) * (2 - y * z - Y * Z) +
    (b * e * (a ^ 2 + c ^ 2)) * (2 - v * z - V * Z) := by
  rw [det_four_literal,det_four_literal]
  change ( (d1)*((d2)*((d3)*(d4)-(a - e)*(a - e))-(-J * c)*((-J * c)*(d4)-(a - e)*(-J * (c + g)))+(-J * (c + g))*((-J * c)*(a - e)-(d3)*(-J * (c + g)))) - (a - b)*((a - b)*((d3)*(d4)-(a - e)*(a - e))-(-J * c)*((-J * (c + f))*(d4)-(a - e)*(-J * c))+(-J * (c + g))*((-J * (c + f))*(a - e)-(d3)*(-J * c))) + (-J * (c + f))*((a - b)*((-J * c)*(d4)-(a - e)*(-J * (c + g)))-(d2)*((-J * (c + f))*(d4)-(a - e)*(-J * c))+(-J * (c + g))*((-J * (c + f))*(-J * (c + g))-(-J * c)*(-J * c))) - (-J * c)*((a - b)*((-J * c)*(a - e)-(d3)*(-J * (c + g)))-(d2)*((-J * (c + f))*(a - e)-(d3)*(-J * c))+(-J * c)*((-J * (c + f))*(-J * (c + g))-(-J * c)*(-J * c)))) - ( (d1)*((d2)*((d3)*(d4)-(a - e * v)*(-V * e + a))-(-J * c)*((-J * c)*(d4)-(a - e * v)*(-J * (Y * g + c)))+(-J * (c + g * y))*((-J * c)*(-V * e + a)-(d3)*(-J * (Y * g + c)))) - (a - b * z)*((-Z * b + a)*((d3)*(d4)-(a - e * v)*(-V * e + a))-(-J * c)*((-J * (W * f + c))*(d4)-(a - e * v)*(-J * c))+(-J * (c + g * y))*((-J * (W * f + c))*(-V * e + a)-(d3)*(-J * c))) + (-J * (c + f * w))*((-Z * b + a)*((-J * c)*(d4)-(a - e * v)*(-J * (Y * g + c)))-(d2)*((-J * (W * f + c))*(d4)-(a - e * v)*(-J * c))+(-J * (c + g * y))*((-J * (W * f + c))*(-J * (Y * g + c))-(-J * c)*(-J * c))) - (-J * c)*((-Z * b + a)*((-J * c)*(-V * e + a)-(d3)*(-J * (Y * g + c)))-(d2)*((-J * (W * f + c))*(-V * e + a)-(d3)*(-J * c))+(-J * c)*((-J * (W * f + c))*(-J * (Y * g + c))-(-J * c)*(-J * c)))) = _
  calc
    _ = ((((d1 * ((d2 * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + g) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))))))) + ((-1) * (d1 * ((d2 * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + (g * y)) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))))))))) + (((b + ((-1) * a)) * (((a + ((-1) * b)) * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f))))))))) + ((-1) * ((((-1) * a) + (b * z)) * (((a + ((-1) * (Z * b))) * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f))))))))))))) + (((J * ((c + (f * w)) * (((a + ((-1) * (Z * b))) * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g))))))))))) + (((-1) * J) * ((c + f) * (((a + ((-1) * b)) * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g))))))))))) + ((J * (c * (((a + ((-1) * b)) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f)))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g)))))))))) + (((-1) * J) * (c * (((a + ((-1) * (Z * b))) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f))))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g)))))))))))))) := by ring
    _ = (((((((2 * d1) * (e * (c ^ 2))) + ((((-1) * V) * (d1 * (e * (c ^ 2)))) + (((-1) * d1) * (e * (v * (c ^ 2)))))) + (((((-2) * a) * (c * (d1 * g))) + ((2 * a) * (d1 * (d2 * e)))) + (((2 * c) * (d1 * (d3 * g))) + ((2 * c) * (d1 * (e * g)))))) + (((((Y * a) * (c * (d1 * g))) + ((a * c) * (d1 * (g * y)))) + ((((-1) * (V * a)) * (d1 * (d2 * e))) + (((-1) * (Y * c)) * (d1 * (d3 * g))))) + (((((-1) * (a * d1)) * (d2 * (e * v))) + (((-1) * (c * d1)) * (d3 * (g * y)))) + ((((-1) * (V * c)) * ((d1 * e) * (g * y))) + (((-1) * (Y * c)) * ((d1 * e) * (g * v))))))) + ((((((((-2) * (b * (a ^ 3))) + ((-2) * (e * (a ^ 3)))) + ((V * (e * (a ^ 3))) + (Z * (b * (a ^ 3))))) + (((b * (d3 * (c ^ 2))) + (b * (d4 * (c ^ 2)))) + ((b * (z * (a ^ 3))) + (c * (f * (a ^ 2)))))) + ((((c * (g * (a ^ 2))) + (e * (v * (a ^ 3)))) + ((f * (g * (a ^ 2))) + (((-2) * a) * (b * (c ^ 2))))) + (((((-2) * a) * (b * (e ^ 2))) + (((-2) * a) * (e * (b ^ 2)))) + ((((-2) * a) * (e * (c ^ 2))) + ((2 * b) * (e * (c ^ 2))))))) + ((((((4 * b) * (e * (a ^ 2))) + ((V * a) * (e * (b ^ 2)))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (e ^ 2))))) + ((((a * b) * (z * (e ^ 2))) + ((a * e) * (v * (b ^ 2)))) + (((a * e) * (v * (c ^ 2))) + ((b * c) * (d3 * g))))) + (((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g)))) + (((((-1) * W) * (c * (f * (a ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + ((((((((-1) * a) * (c * (d3 * g))) + (((-1) * a) * (c * (d4 * f)))) + ((((-1) * a) * (c * (e * f))) + (((-1) * a) * (c * (e * g))))) + (((((-1) * a) * (e * (f * g))) + (((-1) * b) * (d3 * (z * (c ^ 2))))) + ((((-1) * b) * (d4 * (z * (c ^ 2)))) + (((-1) * c) * (g * (y * (a ^ 2))))))) + (((((2 * a) * (b * (d3 * d4))) + ((2 * a) * (b * (z * (c ^ 2))))) + (((W * a) * (c * (d4 * f))) + ((a * c) * (d3 * (g * y))))) + (((((-1) * (V * Z)) * (b * (e * (a ^ 2)))) + (((-1) * (V * b)) * (e * (z * (a ^ 2))))) + ((((-1) * (V * b)) * (e * (z * (c ^ 2)))) + (((-1) * (W * f)) * (g * (y * (a ^ 2)))))))) + (((((((-1) * (Z * a)) * (b * (d3 * d4))) + (((-1) * (Z * b)) * (e * (v * (a ^ 2))))) + ((((-1) * (a * b)) * (d3 * (d4 * z))) + (((-1) * (b * e)) * (v * (z * (a ^ 2)))))) + (((((-1) * (b * e)) * (v * (z * (c ^ 2)))) + ((V * (W * a)) * (c * (e * f)))) + (((V * (a * c)) * (e * (g * y))) + ((W * (a * b)) * (c * (f * z)))))) + (((((a * (b * c)) * (g * (y * z))) + (((-1) * (W * b)) * ((c * d4) * (f * z)))) + ((((-1) * (b * c)) * ((d3 * g) * (y * z))) + ((V * (W * a)) * ((e * f) * (g * y))))) + ((((W * (a * b)) * ((f * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((c * e) * (f * z)))) + (((((-1) * V) * (b * c)) * ((e * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((e * f) * (g * (y * z))))))))))) + (((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (b * (d4 * (c ^ 2))))) + (((b * (e * (c ^ 2))) + (c * (f * (a ^ 2)))) + ((c * (g * (a ^ 2))) + (d2 * (e * (c ^ 2)))))) + (((f * (g * (a ^ 2))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3))))) + (((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2)))) + (((2 * c) * (f * (g ^ 2))) + ((2 * c) * (g * (f ^ 2))))))) + (((((3 * f) * (g * (c ^ 2))) + (((Z * a) * (b * (c ^ 2))) + ((a * e) * (v * (c ^ 2))))) + ((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g))))) + (((((c * d2) * (e * f)) + (((-1) * W) * (c * (f * (g ^ 2))))) + ((((-1) * Y) * (c * (g * (a ^ 2)))) + (((-1) * Y) * (c * (g * (f ^ 2)))))) + (((((-1) * Z) * (b * (d4 * (c ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + (((((((-1) * a) * (c * (d2 * f))) + ((((-1) * a) * (c * (d4 * f))) + (((-1) * a) * (c * (e * f))))) + (((((-1) * a) * (c * (e * g))) + (((-1) * a) * (e * (f * g)))) + ((((-1) * c) * (f * (w * (a ^ 2)))) + (((-1) * c) * (f * (w * (g ^ 2))))))) + ((((((-1) * c) * (g * (y * (f ^ 2)))) + (((-1) * d2) * (e * (v * (c ^ 2))))) + (((2 * c) * (d2 * (d4 * f))) + ((a * c) * (d2 * (f * w))))) + ((((a * c) * (d4 * (f * w))) + (((-1) * (W * Y)) * (f * (g * (c ^ 2))))) + ((((-1) * (W * c)) * (d2 * (d4 * f))) + (((-1) * (W * f)) * (g * (y * (c ^ 2)))))))) + ((((((-1) * (Y * f)) * (g * (w * (a ^ 2)))) + ((((-1) * (Y * f)) * (g * (w * (c ^ 2)))) + (((-1) * (Z * b)) * (e * (v * (c ^ 2)))))) + (((((-1) * (c * d2)) * (d4 * (f * w))) + ((Y * (Z * a)) * (b * (c * g)))) + (((Y * (a * c)) * (e * (g * v))) + ((Z * (a * b)) * (c * (f * w)))))) + (((((a * (c * e)) * (f * (v * w))) + (((-1) * (Z * b)) * ((c * d4) * (f * w)))) + ((((-1) * (c * d2)) * ((e * f) * (v * w))) + ((Y * (Z * a)) * ((b * f) * (g * w))))) + ((((Y * (a * e)) * ((f * g) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((c * e) * (g * v)))) + (((((-1) * Z) * (b * c)) * ((e * f) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((e * f) * (g * (v * w)))))))))) + ((((((-1) * (f * (c ^ 3))) + (((-1) * (g * (c ^ 3))) + (W * (f * (c ^ 3))))) + ((Y * (g * (c ^ 3))) + ((b * (d3 * (c ^ 2))) + (b * (e * (c ^ 2)))))) + (((d2 * (e * (c ^ 2))) + ((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2))))) + ((((-1) * f) * (g * (c ^ 2))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (c ^ 2))))))) + (((((b * c) * (d3 * g)) + (((c * d2) * (e * f)) + (((-1) * V) * (d2 * (e * (c ^ 2)))))) + ((((-1) * Z) * (b * (d3 * (c ^ 2)))) + ((((-1) * a) * (c * (d2 * f))) + (((-1) * a) * (c * (d3 * g)))))) + ((((W * Y) * (f * (g * (c ^ 2)))) + (((W * a) * (c * (d2 * f))) + ((Y * a) * (c * (d3 * g))))) + ((((-1) * (V * Z)) * (b * (e * (c ^ 2)))) + ((((-1) * (V * W)) * ((c * d2) * (e * f))) + (((-1) * (Y * Z)) * ((b * c) * (d3 * g)))))))))) := by
      rw [fourier_page_0 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ, fourier_page_1 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ, fourier_page_2 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ, fourier_page_3 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ]
    _ = _ := by ring

end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior

noncomputable def phase (u : ℝ) : ℂ := Complex.exp ((u : ℂ)*Complex.I)
lemma phase_add (u v : ℝ) : phase (u+v)=phase u*phase v := by
  unfold phase
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]
lemma phase_zero : phase 0=1 := by simp [phase]
lemma phase_unit (u : ℝ) : phase u*phase (-u)=1 := by
  rw [← phase_add,add_neg_cancel,phase_zero]
lemma phase_re (u : ℝ) : (phase u).re=Real.cos u := by simp [phase,Complex.exp_re,Complex.mul_re,Complex.mul_im]
lemma phase_im (u : ℝ) : (phase u).im=Real.sin u := by simp [phase,Complex.exp_im,Complex.mul_re,Complex.mul_im]
lemma phase_gap (u : ℝ) : (2:ℂ)-phase u-phase (-u)=((2*rgap u:ℝ):ℂ) := by
  apply Complex.ext
  · simp only [Complex.sub_re,Complex.re_ofNat,phase_re,Real.cos_neg,Complex.ofReal_re,rgap]
    ring
  · simp only [Complex.sub_im,Complex.im_ofNat,phase_im,Real.sin_neg,Complex.ofReal_im]
    ring

noncomputable def coreMatrix (a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
    !![(d1 : ℂ), (a : ℂ) - (b : ℂ) * phase (φ), -Complex.I * ((c : ℂ) + (f : ℂ) * phase (η)), -Complex.I * (c : ℂ);
      -phase (-φ) * (b : ℂ) + (a : ℂ), (d2 : ℂ), -Complex.I * (c : ℂ), -Complex.I * ((c : ℂ) + (g : ℂ) * phase (ξ));
      -Complex.I * (phase (-η) * (f : ℂ) + (c : ℂ)), -Complex.I * (c : ℂ), (d3 : ℂ), (a : ℂ) - (e : ℂ) * phase (ψ);
      -Complex.I * (c : ℂ), -Complex.I * (phase (-ξ) * (g : ℂ) + (c : ℂ)), -phase (-ψ) * (e : ℂ) + (a : ℂ), (d4 : ℂ)]

noncomputable def gapTable (a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ) : ℝ :=
    (c * g * (a ^ 2 - a * d1 - a * d3 + d1 * d3 + f ^ 2)) * rgap (ξ) +
    (f * g * (a ^ 2 + c ^ 2)) * rgap (η - ξ) +
    (c * f * (a ^ 2 - a * d2 - a * d4 + d2 * d4 + g ^ 2)) * rgap (η) +
    (-c * e * g * (a - d1)) * rgap (-ξ + ψ) +
    (-e * (a ^ 3 + a * b ^ 2 + 2 * a * c ^ 2 - a * d1 * d2 - c ^ 2 * d1 - c ^ 2 * d2)) * rgap (ψ) +
    (-a * e * f * g) * rgap (η - ξ + ψ) +
    (-c * e * f * (a - d2)) * rgap (η + ψ) +
    (b * c * e * f) * rgap (-η + φ - ψ) +
    (b * e * f * g) * rgap (-η + ξ + φ - ψ) +
    (b * e * (a ^ 2 + c ^ 2)) * rgap (φ - ψ) +
    (b * c * e * g) * rgap (ξ + φ - ψ) +
    (-b * c * f * (a - d4)) * rgap (-η + φ) +
    (-a * b * f * g) * rgap (-η + ξ + φ) +
    (-b * (a ^ 3 + 2 * a * c ^ 2 - a * d3 * d4 + a * e ^ 2 - c ^ 2 * d3 - c ^ 2 * d4)) * rgap (φ) +
    (-b * c * g * (a - d3)) * rgap (ξ + φ) +
    (b * e * (a ^ 2 + c ^ 2)) * rgap (φ + ψ)

theorem four_terminal_real_gap (a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ) :
    (coreMatrix a b e c f g d1 d2 d3 d4 0 0 0 0).det.re -
      (coreMatrix a b e c f g d1 d2 d3 d4 φ ψ η ξ).det.re =
    2*gapTable a b e c f g d1 d2 d3 d4 φ ψ η ξ := by
  have H := four_terminal_fourier (a:ℂ) (b:ℂ) (e:ℂ) (c:ℂ) (f:ℂ) (g:ℂ)
    (d1:ℂ) (d2:ℂ) (d3:ℂ) (d4:ℂ)
    (phase φ) (phase (-φ)) (phase ψ) (phase (-ψ))
    (phase η) (phase (-η)) (phase ξ) (phase (-ξ)) Complex.I
    (phase_unit φ) (phase_unit ψ) (phase_unit η) (phase_unit ξ) Complex.I_sq
  have h0 : (2:ℂ)-phase (ξ)-phase (-ξ) = ((2*rgap (ξ):ℝ):ℂ) := by
    exact phase_gap (ξ)
  have h1 : (2:ℂ)-phase (-ξ) * phase (η)-phase (-η) * phase (ξ) = ((2*rgap (η - ξ):ℝ):ℂ) := by
    rw [show phase (-ξ) * phase (η)=phase (η - ξ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-η) * phase (ξ)=phase (-(η - ξ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (η - ξ)
  have h2 : (2:ℂ)-phase (η)-phase (-η) = ((2*rgap (η):ℝ):ℂ) := by
    exact phase_gap (η)
  have h3 : (2:ℂ)-phase (-ξ) * phase (ψ)-phase (-ψ) * phase (ξ) = ((2*rgap (-ξ + ψ):ℝ):ℂ) := by
    rw [show phase (-ξ) * phase (ψ)=phase (-ξ + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (ξ)=phase (-(-ξ + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-ξ + ψ)
  have h4 : (2:ℂ)-phase (ψ)-phase (-ψ) = ((2*rgap (ψ):ℝ):ℂ) := by
    exact phase_gap (ψ)
  have h5 : (2:ℂ)-phase (-ξ) * phase (ψ) * phase (η)-phase (-ψ) * phase (-η) * phase (ξ) = ((2*rgap (η - ξ + ψ):ℝ):ℂ) := by
    rw [show phase (-ξ) * phase (ψ) * phase (η)=phase (η - ξ + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (-η) * phase (ξ)=phase (-(η - ξ + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (η - ξ + ψ)
  have h6 : (2:ℂ)-phase (ψ) * phase (η)-phase (-ψ) * phase (-η) = ((2*rgap (η + ψ):ℝ):ℂ) := by
    rw [show phase (ψ) * phase (η)=phase (η + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (-η)=phase (-(η + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (η + ψ)
  have h7 : (2:ℂ)-phase (-ψ) * phase (-η) * phase (φ)-phase (-φ) * phase (ψ) * phase (η) = ((2*rgap (-η + φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (-η) * phase (φ)=phase (-η + φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-φ) * phase (ψ) * phase (η)=phase (-(-η + φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + φ - ψ)
  have h8 : (2:ℂ)-phase (-ψ) * phase (-η) * phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) * phase (ψ) * phase (η) = ((2*rgap (-η + ξ + φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (-η) * phase (ξ) * phase (φ)=phase (-η + ξ + φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ) * phase (ψ) * phase (η)=phase (-(-η + ξ + φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + ξ + φ - ψ)
  have h9 : (2:ℂ)-phase (-ψ) * phase (φ)-phase (-φ) * phase (ψ) = ((2*rgap (φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (φ)=phase (φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-φ) * phase (ψ)=phase (-(φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (φ - ψ)
  have h10 : (2:ℂ)-phase (-ψ) * phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) * phase (ψ) = ((2*rgap (ξ + φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (ξ) * phase (φ)=phase (ξ + φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ) * phase (ψ)=phase (-(ξ + φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (ξ + φ - ψ)
  have h11 : (2:ℂ)-phase (-η) * phase (φ)-phase (-φ) * phase (η) = ((2*rgap (-η + φ):ℝ):ℂ) := by
    rw [show phase (-η) * phase (φ)=phase (-η + φ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-φ) * phase (η)=phase (-(-η + φ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + φ)
  have h12 : (2:ℂ)-phase (-η) * phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) * phase (η) = ((2*rgap (-η + ξ + φ):ℝ):ℂ) := by
    rw [show phase (-η) * phase (ξ) * phase (φ)=phase (-η + ξ + φ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ) * phase (η)=phase (-(-η + ξ + φ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + ξ + φ)
  have h13 : (2:ℂ)-phase (φ)-phase (-φ) = ((2*rgap (φ):ℝ):ℂ) := by
    exact phase_gap (φ)
  have h14 : (2:ℂ)-phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) = ((2*rgap (ξ + φ):ℝ):ℂ) := by
    rw [show phase (ξ) * phase (φ)=phase (ξ + φ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ)=phase (-(ξ + φ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (ξ + φ)
  have h15 : (2:ℂ)-phase (ψ) * phase (φ)-phase (-ψ) * phase (-φ) = ((2*rgap (φ + ψ):ℝ):ℂ) := by
    rw [show phase (ψ) * phase (φ)=phase (φ + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (-φ)=phase (-(φ + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (φ + ψ)
  rw [h0] at H
  rw [h1] at H
  rw [h2] at H
  rw [h3] at H
  rw [h4] at H
  rw [h5] at H
  rw [h6] at H
  rw [h7] at H
  rw [h8] at H
  rw [h9] at H
  rw [h10] at H
  rw [h11] at H
  rw [h12] at H
  rw [h13] at H
  rw [h14] at H
  rw [h15] at H
  have HH : (coreMatrix a b e c f g d1 d2 d3 d4 0 0 0 0).det -
      (coreMatrix a b e c f g d1 d2 d3 d4 φ ψ η ξ).det =
      ((2*gapTable a b e c f g d1 d2 d3 d4 φ ψ η ξ:ℝ):ℂ) := by
    convert H using 1
    · congr 1
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [coreMatrix,phase_zero] <;> ring
    · unfold gapTable
      push_cast
      ring
  simpa only [Complex.sub_re,Complex.ofReal_re] using congrArg Complex.re HH

end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators

lemma ExpTerm.ext {n m : ℕ} {a b : ExpTerm n m}
    (hp : ∀ i,a.power i=b.power i) (hq : ∀ i,a.phase i=b.phase i) : a=b := by
  cases a; cases b
  congr
  · exact funext hp
  · exact funext hq

instance {n m : ℕ} : DecidableEq (ExpTerm n m) := fun a b =>
  if h : (∀ i,a.power i=b.power i)∧(∀ i,a.phase i=b.phase i) then
    isTrue (ExpTerm.ext h.1 h.2)
  else isFalse (fun e=>h (by subst b; exact ⟨fun _=>rfl,fun _=>rfl⟩))

def expKeyZero (n m : ℕ) : ExpTerm n m := ⟨fun _=>0,fun _=>0⟩
def expKeyAdd {n m : ℕ} (a b : ExpTerm n m) : ExpTerm n m :=
  ⟨fun i=>a.power i+b.power i,fun i=>a.phase i+b.phase i⟩

/-- Gaussian integer coefficients track the physical imaginary diagonal/bond
factors exactly, without assuming the real determinant property. -/
structure ExpGaussian where
  re : ℤ
  im : ℤ
  deriving DecidableEq

def expGAdd (a b : ExpGaussian) : ExpGaussian := ⟨a.re+b.re,a.im+b.im⟩
def expGMul (a b : ExpGaussian) : ExpGaussian :=
  ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩
def expGScale (a : ℤ) (b : ExpGaussian) : ExpGaussian := ⟨a*b.re,a*b.im⟩
def expGZero : ExpGaussian := ⟨0,0⟩

noncomputable def expGEval (a : ExpGaussian) : ℂ := (a.re:ℂ)+(a.im:ℂ)*Complex.I

lemma expGAdd_eval (a b : ExpGaussian) : expGEval (expGAdd a b)=expGEval a+expGEval b := by
  simp [expGEval,expGAdd]; ring
lemma expGMul_eval (a b : ExpGaussian) : expGEval (expGMul a b)=expGEval a*expGEval b := by
  simp [expGEval,expGMul]
  ring_nf
  rw [Complex.I_sq]
  ring
lemma expGScale_eval (a : ℤ) (b : ExpGaussian) : expGEval (expGScale a b)=(a:ℂ)*expGEval b := by
  simp [expGEval,expGScale]; ring

structure ExpRawTerm (n m : ℕ) where
  coeff : ExpGaussian
  key : ExpTerm n m
  deriving DecidableEq

def expRawOne (n m : ℕ) : ExpRawTerm n m := ⟨⟨1,0⟩,expKeyZero n m⟩
def expRawMul {n m : ℕ} (a b : ExpRawTerm n m) : ExpRawTerm n m :=
  ⟨expGMul a.coeff b.coeff,expKeyAdd a.key b.key⟩
def expRawScale {n m : ℕ} (c : ℤ) (a : ExpRawTerm n m) : ExpRawTerm n m :=
  ⟨expGScale c a.coeff,a.key⟩

noncomputable def expRawEval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a : ExpRawTerm n m) : ℂ :=
  expGEval a.coeff*((expMono v a.key.power:ℝ):ℂ)*phase (expAngle θ a.key.phase)

lemma expRawOne_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) :
    expRawEval v θ (expRawOne n m)=1 := by
  simp [expRawEval,expRawOne,expGEval,expKeyZero,expMono,expAngle,phase_zero]

lemma expRawMul_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (a b : ExpRawTerm n m) :
    expRawEval v θ (expRawMul a b)=expRawEval v θ a*expRawEval v θ b := by
  simp only [expRawEval,expRawMul,expKeyAdd,expGMul_eval,expMono_add,expAngle_add,phase_add]
  push_cast
  ring

lemma expRawScale_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (c : ℤ) (a : ExpRawTerm n m) :
    expRawEval v θ (expRawScale c a)=(c:ℂ)*expRawEval v θ a := by
  simp only [expRawEval,expRawScale,expGScale_eval]
  ring

abbrev ExpRawPoly (n m : ℕ) := List (ExpRawTerm n m)

noncomputable def expRawSum {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a : ExpRawPoly n m) : ℂ := (a.map (expRawEval v θ)).sum

lemma expRawSum_append {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (a b : ExpRawPoly n m) :
    expRawSum v θ (a++b)=expRawSum v θ a+expRawSum v θ b := by simp [expRawSum]

lemma expRawSum_perm {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) {a b : ExpRawPoly n m}
    (h : a.Perm b) : expRawSum v θ a=expRawSum v θ b := (h.map _).sum_eq

def expRawPolyMul {n m : ℕ} (a b : ExpRawPoly n m) : ExpRawPoly n m :=
  a.flatMap fun p=>b.map (expRawMul p)

lemma expRawSum_map_mul {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a : ExpRawTerm n m) (b : ExpRawPoly n m) :
    expRawSum v θ (b.map (expRawMul a))=expRawEval v θ a*expRawSum v θ b := by
  induction b with
  | nil => simp [expRawSum]
  | cons p b ih =>
    change expRawEval v θ (expRawMul a p)+expRawSum v θ (b.map (expRawMul a))=
      expRawEval v θ a*(expRawEval v θ p+expRawSum v θ b)
    rw [expRawMul_eval,ih,mul_add]

lemma expRawPolyMul_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (a b : ExpRawPoly n m) :
    expRawSum v θ (expRawPolyMul a b)=expRawSum v θ a*expRawSum v θ b := by
  induction a with
  | nil => simp [expRawPolyMul,expRawSum]
  | cons p a ih =>
    change expRawSum v θ (b.map (expRawMul p)++expRawPolyMul a b)=_
    rw [expRawSum_append,expRawSum_map_mul,ih]
    simp [expRawSum,add_mul]

lemma expRawPolyScale_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (c : ℤ) (a : ExpRawPoly n m) :
    expRawSum v θ (a.map (expRawScale c))=(c:ℂ)*expRawSum v θ a := by
  induction a with
  | nil => simp [expRawSum]
  | cons p a ih =>
    change expRawEval v θ (expRawScale c p)+expRawSum v θ (a.map (expRawScale c))=
      (c:ℂ)*(expRawEval v θ p+expRawSum v θ a)
    rw [expRawScale_eval,ih,mul_add]

lemma expRawSum_flatten {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (a : List (ExpRawPoly n m)) :
    expRawSum v θ a.flatten=(a.map (expRawSum v θ)).sum := by
  induction a with
  | nil => rfl
  | cons p a ih => simp [List.flatten_cons,expRawSum_append,ih]

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open scoped BigOperators

/-- Little-endian radix 32 words, used for both nonnegative exponents
and degree-shifted angular exponents. The addition lemma proves exactly
when arithmetic addition is componentwise, rather than assuming it. -/
def expRadixEncode : (n : ℕ) → (Fin n→ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => f 0+32*expRadixEncode n (fun j=>f j.succ)

def expRadixDigit : ℕ→ℕ→ℕ
  | a,0 => a%32
  | a,i+1 => expRadixDigit (a/32) i

def expRadixDecode (n a : ℕ) : Fin n→ℕ := fun i=>expRadixDigit a i.val

lemma expRadixEncode_add (n : ℕ) (a b : Fin n→ℕ) :
    expRadixEncode n (fun i=>a i+b i)=expRadixEncode n a+expRadixEncode n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [expRadixEncode,ih]
    omega

lemma expRadixDecode_encode (n : ℕ) (a : Fin n→ℕ) (h : ∀ i,a i<32) :
    expRadixDecode n (expRadixEncode n a)=a := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · change (a 0+32*expRadixEncode n (fun j=>a j.succ))%32=a 0
      have K:=h 0
      omega
    · change expRadixDigit ((a 0+32*expRadixEncode n (fun j=>a j.succ))/32) j.val=a j.succ
      have K:=h 0
      have D : (a 0+32*expRadixEncode n (fun j=>a j.succ))/32=
          expRadixEncode n (fun j=>a j.succ) := by omega
      rw [D]
      exact congrFun (ih (fun j=>a j.succ) (fun j=>h j.succ)) j

def expRadixFits (n a : ℕ) : Prop := expRadixEncode n (expRadixDecode n a)=a

lemma expRadixDecode_add (n a b : ℕ)
    (ha : expRadixFits n a) (hb : expRadixFits n b)
    (h : ∀ i,expRadixDecode n a i+expRadixDecode n b i<32) :
    expRadixDecode n (a+b)=fun i=>expRadixDecode n a i+expRadixDecode n b i := by
  have E := expRadixDecode_encode n (fun i=>expRadixDecode n a i+expRadixDecode n b i) h
  rw [expRadixEncode_add,ha,hb] at E
  exact E

lemma expRadixFits_add (n a b : ℕ)
    (ha : expRadixFits n a) (hb : expRadixFits n b)
    (h : ∀ i,expRadixDecode n a i+expRadixDecode n b i<32) :
    expRadixFits n (a+b) := by
  unfold expRadixFits
  rw [expRadixDecode_add n a b ha hb h,expRadixEncode_add,ha,hb]

lemma expRadixEncode_zero (n : ℕ) : expRadixEncode n (fun _=>0)=0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [expRadixEncode,ih]

lemma expRadixDecode_zero (n : ℕ) : expRadixDecode n 0=fun _=>0 := by
  have E := expRadixDecode_encode n (fun _=>0) (fun _=>by decide)
  rw [expRadixEncode_zero] at E
  exact E

lemma expRadixFits_zero (n : ℕ) : expRadixFits n 0 := by
  simp [expRadixFits,expRadixDecode_zero,expRadixEncode_zero]

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open scoped BigOperators

/-- Only compact integers in a computational term. At multiplication
degree d, each angle digit stores the actual exponent plus d. Thus
ordinary natural-word addition is signed-phase addition whenever the
proved digit bound is within the radix. -/
structure ExpRadixTerm where
  powerCode : ℕ
  angleCode : ℕ
  coeff : ExpGaussian
  deriving DecidableEq

abbrev ExpRadixPoly := List ExpRadixTerm

def expRadixRaw (n m d : ℕ) (a : ExpRadixTerm) : ExpRawTerm n m :=
  ⟨a.coeff,⟨expRadixDecode n a.powerCode,fun i=>(expRadixDecode m a.angleCode i:ℤ)-(d:ℤ)⟩⟩

def expRadixGood (n m d : ℕ) (a : ExpRadixTerm) : Prop :=
  expRadixFits n a.powerCode ∧ expRadixFits m a.angleCode ∧
  (∀ i,expRadixDecode n a.powerCode i≤2*d) ∧ (∀ i,expRadixDecode m a.angleCode i≤2*d)

def expRadixMul (a b : ExpRadixTerm) : ExpRadixTerm :=
  ⟨a.powerCode+b.powerCode,a.angleCode+b.angleCode,expGMul a.coeff b.coeff⟩

def expRadixScale (c : ℤ) (a : ExpRadixTerm) : ExpRadixTerm :=
  ⟨a.powerCode,a.angleCode,expGScale c a.coeff⟩

def expRadixOne : ExpRadixTerm := ⟨0,0,⟨1,0⟩⟩

lemma expRadixOne_good (n m : ℕ) : expRadixGood n m 0 expRadixOne := by
  simp [expRadixGood,expRadixOne,expRadixFits_zero,expRadixDecode_zero]

lemma expRadixScale_good (n m d : ℕ) (c : ℤ) (a : ExpRadixTerm)
    (h : expRadixGood n m d a) : expRadixGood n m d (expRadixScale c a) := h

lemma expRadixMul_key_add (n m aDegree bDegree : ℕ) (a b : ExpRadixTerm)
    (ha : expRadixGood n m aDegree a) (hb : expRadixGood n m bDegree b)
    (hd : aDegree+bDegree≤15) :
    expRadixDecode n (a.powerCode+b.powerCode)=(fun i=>expRadixDecode n a.powerCode i+expRadixDecode n b.powerCode i) ∧
    expRadixDecode m (a.angleCode+b.angleCode)=(fun i=>expRadixDecode m a.angleCode i+expRadixDecode m b.angleCode i) := by
  constructor
  · apply expRadixDecode_add n _ _ ha.1 hb.1
    intro i
    have H:=ha.2.2.1 i
    have J:=hb.2.2.1 i
    omega
  · apply expRadixDecode_add m _ _ ha.2.1 hb.2.1
    intro i
    have H:=ha.2.2.2 i
    have J:=hb.2.2.2 i
    omega

lemma expRadixMul_good (n m aDegree bDegree : ℕ) (a b : ExpRadixTerm)
    (ha : expRadixGood n m aDegree a) (hb : expRadixGood n m bDegree b)
    (hd : aDegree+bDegree≤15) :
    expRadixGood n m (aDegree+bDegree) (expRadixMul a b) := by
  have E:=expRadixMul_key_add n m aDegree bDegree a b ha hb hd
  refine ⟨?_,?_,?_,?_⟩
  · apply expRadixFits_add n _ _ ha.1 hb.1
    intro i
    have A:=ha.2.2.1 i; have B:=hb.2.2.1 i
    omega
  · apply expRadixFits_add m _ _ ha.2.1 hb.2.1
    intro i
    have A:=ha.2.2.2 i; have B:=hb.2.2.2 i
    omega
  · intro i
    change expRadixDecode n (a.powerCode+b.powerCode) i≤_
    rw [E.1]
    have A:=ha.2.2.1 i; have B:=hb.2.2.1 i
    dsimp only
    omega
  · intro i
    change expRadixDecode m (a.angleCode+b.angleCode) i≤_
    rw [E.2]
    have A:=ha.2.2.2 i; have B:=hb.2.2.2 i
    dsimp only
    omega

lemma expRadixMul_raw (n m aDegree bDegree : ℕ) (a b : ExpRadixTerm)
    (ha : expRadixGood n m aDegree a) (hb : expRadixGood n m bDegree b)
    (hd : aDegree+bDegree≤15) :
    expRadixRaw n m (aDegree+bDegree) (expRadixMul a b)=
      expRawMul (expRadixRaw n m aDegree a) (expRadixRaw n m bDegree b) := by
  have E:=expRadixMul_key_add n m aDegree bDegree a b ha hb hd
  unfold expRadixRaw expRawMul expRadixMul expKeyAdd
  congr 1
  apply ExpTerm.ext
  · intro i
    exact congrFun E.1 i
  · intro i
    dsimp only
    rw [E.2]
    push_cast
    ring

lemma expRadixScale_raw (n m d : ℕ) (c : ℤ) (a : ExpRadixTerm) :
    expRadixRaw n m d (expRadixScale c a)=expRawScale c (expRadixRaw n m d a) := rfl

lemma expRadixOne_raw (n m : ℕ) : expRadixRaw n m 0 expRadixOne=expRawOne n m := by
  simp [expRadixRaw,expRadixOne,expRadixDecode_zero,expRawOne,expKeyZero]

noncomputable def expRadixEval {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a : ExpRadixTerm) : ℂ := expRawEval v θ (expRadixRaw n m d a)

lemma expRadixMul_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (aDegree bDegree : ℕ) (a b : ExpRadixTerm)
    (ha : expRadixGood n m aDegree a) (hb : expRadixGood n m bDegree b) (hd : aDegree+bDegree≤15) :
    expRadixEval (aDegree+bDegree) v θ (expRadixMul a b)=expRadixEval aDegree v θ a*expRadixEval bDegree v θ b := by
  unfold expRadixEval
  rw [expRadixMul_raw n m aDegree bDegree a b ha hb hd,expRawMul_eval]

lemma expRadixScale_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (d : ℕ) (c : ℤ) (a : ExpRadixTerm) :
    expRadixEval d v θ (expRadixScale c a)=(c:ℂ)*expRadixEval d v θ a := by
  unfold expRadixEval
  rw [expRadixScale_raw,expRawScale_eval]

lemma expRadixOne_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) :
    expRadixEval 0 v θ expRadixOne=1 := by
  unfold expRadixEval
  rw [expRadixOne_raw,expRawOne_eval]

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators

lemma starProd_append (v : Fin 16 → ℝ) (l r : List (Fin 16)) :
    starProd v (l++r)=starProd v l*starProd v r := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih => simp [starProd,ih,mul_assoc]

lemma starProd_perm (v : Fin 16 → ℝ) {l r : List (Fin 16)} (h : l.Perm r) :
    starProd v l=starProd v r := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [starProd,ih]
  | swap i j l => simp [starProd]; ring
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

def starPhaseCoeff (r : List (Fin 6 × ℤ)) (i : Fin 6) : ℤ :=
  ((r.filter fun p => p.1=i).map Prod.snd).sum

lemma starPhaseCoeff_append (l r : List (Fin 6 × ℤ)) (i : Fin 6) :
    starPhaseCoeff (l++r) i=starPhaseCoeff l i+starPhaseCoeff r i := by
  simp [starPhaseCoeff,List.filter_append,List.map_append,List.sum_append]

/-- Relation between literal signed angular words and their canonical
integer coefficient vector, useful as an independently checked
certificate normalization. -/
lemma starAngle_coeff_sum (θ : Fin 6 → ℝ) (r : List (Fin 6 × ℤ)) :
    starAngle θ r = ∑ i, (starPhaseCoeff r i:ℝ)*θ i := by
  induction r with
  | nil => simp [starAngle,starPhaseCoeff]
  | cons h r ih =>
    rcases h with ⟨j,k⟩
    have H (i : Fin 6) : starPhaseCoeff ((j,k)::r) i =
        (if j=i then k else 0)+starPhaseCoeff r i := by
      by_cases e : j=i <;> simp [starPhaseCoeff,e]
    rw [starAngle,ih]
    simp_rw [H,Int.cast_add,add_mul,Finset.sum_add_distrib]
    simp [Int.cast_ite,ite_mul,Finset.sum_ite_eq',eq_comm]

def starPhaseNorm (r : List (Fin 6 × ℤ)) : List (Fin 6 × ℤ) :=
  [(0,starPhaseCoeff r 0),(1,starPhaseCoeff r 1),(2,starPhaseCoeff r 2),
    (3,starPhaseCoeff r 3),(4,starPhaseCoeff r 4),(5,starPhaseCoeff r 5)]

lemma starPhaseNorm_coeff (r : List (Fin 6 × ℤ)) (i : Fin 6) :
    starPhaseCoeff (starPhaseNorm r) i=starPhaseCoeff r i := by
  fin_cases i <;> simp [starPhaseCoeff,starPhaseNorm]

lemma starAngle_norm (θ : Fin 6 → ℝ) (r : List (Fin 6 × ℤ)) :
    starAngle θ (starPhaseNorm r)=starAngle θ r := by
  rw [starAngle_coeff_sum,starAngle_coeff_sum]
  simp only [starPhaseNorm_coeff]

lemma starAngle_append (θ : Fin 6 → ℝ) (l r : List (Fin 6 × ℤ)) :
    starAngle θ (l++r)=starAngle θ l+starAngle θ r := by
  induction l with
  | nil => simp [starAngle]
  | cons h l ih =>
    rcases h with ⟨i,j⟩
    simp [starAngle,ih,add_assoc]

structure StarRawKey where
  scalar : List (Fin 16)
  angle : List (Fin 6 × ℤ)
  deriving DecidableEq

def starRawKeyCompare (a b : StarRawKey) : Ordering :=
  match compare a.scalar b.scalar with
  | .eq => compare (a.angle.map Prod.snd) (b.angle.map Prod.snd)
  | o => o

structure StarRawTerm where
  coeff : ℤ
  key : StarRawKey
  deriving DecidableEq

def starRawNorm (t : StarRawTerm) : StarRawTerm :=
  ⟨t.coeff,⟨t.key.scalar.mergeSort (fun a b => decide (a ≤ b)),starPhaseNorm t.key.angle⟩⟩

noncomputable def starRawEval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm) : ℂ :=
  (t.coeff:ℂ)*((starProd v t.key.scalar:ℝ):ℂ)*phase (starAngle θ t.key.angle)

lemma starRawNorm_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm) :
    starRawEval v θ (starRawNorm t)=starRawEval v θ t := by
  unfold starRawEval starRawNorm
  dsimp only
  rw [starProd_perm v (List.mergeSort_perm _ _),starAngle_norm]

def starRawMul (p q : StarRawTerm) : StarRawTerm :=
  ⟨p.coeff*q.coeff,⟨p.key.scalar++q.key.scalar,p.key.angle++q.key.angle⟩⟩

lemma starRawMul_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p q : StarRawTerm) :
    starRawEval v θ (starRawMul p q)=starRawEval v θ p*starRawEval v θ q := by
  unfold starRawEval starRawMul
  dsimp only
  rw [starProd_append,starAngle_append,phase_add]
  push_cast
  ring

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

noncomputable def starRawSum (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) : List StarRawTerm → ℂ
  | [] => 0
  | a::r => starRawEval v θ a + starRawSum v θ r

lemma starRawSum_append (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (l r : List StarRawTerm) :
    starRawSum v θ (l++r)=starRawSum v θ l+starRawSum v θ r := by
  induction l with
  | nil => simp [starRawSum]
  | cons a l ih => simp [starRawSum,ih,add_assoc]

lemma starRawSum_perm (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) {l r : List StarRawTerm}
    (h : l.Perm r) : starRawSum v θ l=starRawSum v θ r := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [starRawSum,ih]
  | swap i j l => simp [starRawSum]; ring
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

def starRawPolyMul (p q : List StarRawTerm) : List StarRawTerm :=
  p.flatMap fun a => q.map (starRawMul a)

lemma starRawSum_map_mul (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (a : StarRawTerm) (q : List StarRawTerm) :
    starRawSum v θ (q.map (starRawMul a))=starRawEval v θ a*starRawSum v θ q := by
  induction q with
  | nil => simp [starRawSum]
  | cons b q ih =>
    simp [starRawSum,starRawMul_eval,ih,mul_add]

lemma starRawPolyMul_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (p q : List StarRawTerm) :
    starRawSum v θ (starRawPolyMul p q)=starRawSum v θ p*starRawSum v θ q := by
  induction p with
  | nil => simp [starRawPolyMul,starRawSum]
  | cons a p ih =>
    change starRawSum v θ (q.map (starRawMul a) ++ starRawPolyMul p q) = _
    rw [starRawSum_append,starRawSum_map_mul,ih,starRawSum,add_mul]

lemma starRawSum_map_norm (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawSum v θ (p.map starRawNorm)=starRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [starRawSum,starRawNorm_eval,ih]

/-- Add adjacent equal normalized keys, after exact finite sorting. -/
def starRawCollect : List StarRawTerm → List StarRawTerm
  | [] => []
  | a::r =>
    match starRawCollect r with
    | [] => [a]
    | b::q =>
      if a.key=b.key then ⟨a.coeff+b.coeff,a.key⟩::q else a::b::q

lemma starRawEval_join (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (a b : StarRawTerm)
    (h : a.key=b.key) :
    starRawEval v θ ⟨a.coeff+b.coeff,a.key⟩=starRawEval v θ a+starRawEval v θ b := by
  unfold starRawEval
  dsimp only
  rw [←h]
  push_cast
  ring

lemma starRawCollect_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawSum v θ (starRawCollect p)=starRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [starRawSum,←ih]
    simp only [starRawCollect]
    cases hp : starRawCollect p with
    | nil => simp [starRawSum]
    | cons b q =>
      by_cases h : a.key=b.key
      · simp only [if_pos h,starRawSum]
        rw [starRawEval_join v θ a b h,add_assoc]
      · simp [h,starRawSum]

lemma starRawSum_filter_nonzero (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawSum v θ (p.filter fun a => a.coeff≠0)=starRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have I : starRawSum v θ (p.filter fun a => !decide (a.coeff=0))=starRawSum v θ p := by
      simpa only [decide_not] using ih
    by_cases h : a.coeff=0
    · simp [h,starRawSum,I,starRawEval]
    · simp [h,starRawSum,I]

def starRawNormalize (p : List StarRawTerm) : List StarRawTerm :=
  (starRawCollect ((p.map starRawNorm).mergeSort fun a b => starRawKeyCompare a.key b.key != .gt)).filter
    (fun a => a.coeff≠0)

/-- Verified normalization of actual polynomial certificates; it is a
real algebraic theorem and the finite equality is checked separately
by kernel reduction. -/
theorem starRawNormalize_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawSum v θ (starRawNormalize p)=starRawSum v θ p := by
  unfold starRawNormalize
  rw [starRawSum_filter_nonzero,starRawCollect_eval,
    starRawSum_perm v θ (List.mergeSort_perm _ _),starRawSum_map_norm]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent

/-- Structurally recursive merge with explicit fuel, preserving every
term even if fuel is exhausted. This uses transparent kernel recursion
rather than the library's optimized well-founded sort. -/
def starMergeFuel {α : Type*} (cmp : α → α → Bool) : ℕ → List α → List α → List α
  | 0,l,r => l++r
  | _+1,[],r => r
  | _+1,l,[] => l
  | n+1,a::l,b::r =>
    if cmp a b then a::starMergeFuel cmp n l (b::r)
    else b::starMergeFuel cmp n (a::l) r

lemma starMergeFuel_perm {α : Type*} (cmp : α → α → Bool) (n : ℕ) (l r : List α) :
    (starMergeFuel cmp n l r).Perm (l++r) := by
  induction n generalizing l r with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => simp [starMergeFuel]
    | cons a l =>
      cases r with
      | nil => simp [starMergeFuel]
      | cons b r =>
        by_cases h : cmp a b
        · simp only [starMergeFuel,h,if_pos,List.cons_append]
          exact (ih l (b::r)).cons a
        · simp only [starMergeFuel,h,if_neg,List.cons_append]
          exact ((ih (a::l) r).cons b).trans List.perm_middle.symm

def starSortFuel {α : Type*} (cmp : α → α → Bool) : ℕ → List α → List α
  | 0,l => l
  | n+1,l =>
    if l.length≤1 then l
    else starMergeFuel cmp l.length (starSortFuel cmp n (l.take (l.length/2)))
      (starSortFuel cmp n (l.drop (l.length/2)))

lemma starSortFuel_perm {α : Type*} (cmp : α → α → Bool) (n : ℕ) (l : List α) :
    (starSortFuel cmp n l).Perm l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    by_cases h : l.length≤1
    · simp [starSortFuel,h]
    · rw [starSortFuel,if_neg h]
      exact (starMergeFuel_perm cmp _ _ _).trans (((ih _).append (ih _)).trans (by rw [List.take_append_drop]))

/-- Transparent scalar word and signed-key sorting. The proof of
preserved evaluation requires permutation only, not a completeness
claim for unbounded list normalization. -/
def starRawTransparentNorm (t : StarRawTerm) : StarRawTerm :=
  ⟨t.coeff,⟨starSortFuel (fun a b=>decide (a≤b)) t.key.scalar.length t.key.scalar,
    starPhaseNorm t.key.angle⟩⟩

lemma starRawTransparentNorm_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm) :
    starRawEval v θ (starRawTransparentNorm t)=starRawEval v θ t := by
  unfold starRawTransparentNorm starRawEval
  dsimp only
  rw [starProd_perm v (starSortFuel_perm _ _ _),starAngle_norm]

lemma starRawSum_map_transparentNorm (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (p : List StarRawTerm) :
    starRawSum v θ (p.map starRawTransparentNorm)=starRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [starRawSum,starRawTransparentNorm_eval,ih]

def starRawTransparentNormalize (p : List StarRawTerm) : List StarRawTerm :=
  (starRawCollect (starSortFuel (fun a b=>starRawKeyCompare a.key b.key != .gt)
    p.length (p.map starRawTransparentNorm))).filter (fun a=>a.coeff≠0)

theorem starRawTransparentNormalize_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (p : List StarRawTerm) :
    starRawSum v θ (starRawTransparentNormalize p)=starRawSum v θ p := by
  unfold starRawTransparentNormalize
  rw [starRawSum_filter_nonzero,starRawCollect_eval,
    starRawSum_perm v θ (starSortFuel_perm _ _ _),starRawSum_map_transparentNorm]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix Astra2.BenzenoidFourAdjacent
open scoped Matrix BigOperators

def expRawKeyCompare {n m : ℕ} (a b : ExpTerm n m) : Ordering :=
  match compare (List.ofFn a.power) (List.ofFn b.power) with
  | .eq => compare (List.ofFn a.phase) (List.ofFn b.phase)
  | o=>o

def expRawCollect {n m : ℕ} : ExpRawPoly n m→ExpRawPoly n m
  | []=>[]
  | a::r=>match expRawCollect r with
    | []=>[a]
    | b::q=>if a.key=b.key then ⟨expGAdd a.coeff b.coeff,a.key⟩::q else a::b::q

lemma expRawEval_coeff_add {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a b : ExpRawTerm n m) (h : a.key=b.key) :
    expRawEval v θ ⟨expGAdd a.coeff b.coeff,a.key⟩=expRawEval v θ a+expRawEval v θ b := by
  simp only [expRawEval,expGAdd_eval]
  rw [h]
  ring

lemma expRawCollect_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpRawPoly n m) : expRawSum v θ (expRawCollect p)=expRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change expRawSum v θ (expRawCollect (a::p))=expRawEval v θ a+expRawSum v θ p
    rw [←ih]
    simp only [expRawCollect]
    cases hp : expRawCollect p with
    | nil => simp [expRawSum]
    | cons b q =>
      by_cases h : a.key=b.key
      · simp only [if_pos h,expRawSum,List.map_cons,List.sum_cons]
        rw [expRawEval_coeff_add v θ a b h,add_assoc]
      · simp [h,expRawSum]

lemma expRawSum_filter_nonzero {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpRawPoly n m) : expRawSum v θ (p.filter fun a=>a.coeff≠expGZero)=expRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have E : (a::p).filter (fun t=>t.coeff≠expGZero)=
      if a.coeff=expGZero then p.filter (fun t=>t.coeff≠expGZero)
      else a::p.filter (fun t=>t.coeff≠expGZero) := by
      by_cases h : a.coeff=expGZero <;> simp [h]
    rw [E]
    by_cases h : a.coeff=expGZero
    · rw [if_pos h,ih]
      change expRawSum v θ p=expRawEval v θ a+expRawSum v θ p
      have Z : expRawEval v θ a=0 := by simp [expRawEval,h,expGZero,expGEval]
      rw [Z,zero_add]
    · rw [if_neg h]
      change expRawEval v θ a+expRawSum v θ (p.filter (fun t=>t.coeff≠expGZero))=
        expRawEval v θ a+expRawSum v θ p
      rw [ih]

def expRawNormalize {n m : ℕ} (p : ExpRawPoly n m) : ExpRawPoly n m :=
  (expRawCollect (starSortFuel (fun a b=>expRawKeyCompare a.key b.key != .gt) p.length p)).filter
    (fun a=>a.coeff≠expGZero)

theorem expRawNormalize_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpRawPoly n m) : expRawSum v θ (expRawNormalize p)=expRawSum v θ p := by
  rw [expRawNormalize,expRawSum_filter_nonzero,expRawCollect_eval]
  exact expRawSum_perm v θ (starSortFuel_perm _ _ _)

/-- Genuine sparse row-zero Laplace expansion, now normalized at each
smaller minor. All complex coefficients and every physical monomial
have an exact arithmetic representation. -/
def expRawSparseDet {n m : ℕ} : (k : ℕ)→Matrix (Fin k) (Fin k) (ExpRawPoly n m)→ExpRawPoly n m
  | 0,_ => [expRawOne n m]
  | k+1,A=>expRawNormalize
      ((List.ofFn fun j : Fin (k+1)=>
        if A 0 j=[] then []
        else (expRawPolyMul (A 0 j) (expRawSparseDet k (A.submatrix Fin.succ j.succAbove))).map
          (expRawScale ((-1:ℤ)^j.val))).flatten)

noncomputable def expRawMatrixEval {n m k : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (A : Matrix (Fin k) (Fin k) (ExpRawPoly n m)) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j=>expRawSum v θ (A i j)

theorem expRawSparseDet_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (k : ℕ) (A : Matrix (Fin k) (Fin k) (ExpRawPoly n m)) :
    expRawSum v θ (expRawSparseDet k A)=(expRawMatrixEval v θ A).det := by
  induction k with
  | zero => simp [expRawSparseDet,expRawSum,expRawOne_eval]
  | succ k ih =>
    unfold expRawSparseDet
    rw [expRawNormalize_eval,expRawSum_flatten]
    simp only [List.map_ofFn,List.sum_ofFn,id_eq]
    rw [Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : A 0 j=[]
    · simp [h,expRawSum,expRawMatrixEval]
    · dsimp only [Function.comp_apply]
      rw [if_neg h,expRawPolyScale_eval,expRawPolyMul_eval,ih]
      have hM : expRawMatrixEval v θ (A.submatrix Fin.succ j.succAbove)=
        (expRawMatrixEval v θ A).submatrix Fin.succ j.succAbove := rfl
      rw [hM]
      change (((-1:ℤ)^j.val:ℤ):ℂ)*
          (expRawSum v θ (A 0 j)*((expRawMatrixEval v θ A).submatrix Fin.succ j.succAbove).det)=_
      push_cast
      simp only [expRawMatrixEval]
      ring

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidFourAdjacent
open scoped BigOperators

noncomputable def expRadixSum {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpRadixPoly) : ℂ := (p.map (expRadixEval d v θ)).sum

def expRadixPolyGood (n m d : ℕ) (p : ExpRadixPoly) : Prop :=
  ∀ a∈p,expRadixGood n m d a

lemma expRadixSum_erase {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRadixPoly) :
    expRadixSum d v θ p=expRawSum v θ (p.map (expRadixRaw n m d)) := by
  simp only [expRadixSum,expRawSum,List.map_map]
  rfl

lemma expRadixSum_append {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (a b : ExpRadixPoly) :
    expRadixSum d v θ (a++b)=expRadixSum d v θ a+expRadixSum d v θ b := by simp [expRadixSum]

lemma expRadixSum_perm {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ)
    {a b : ExpRadixPoly} (h : a.Perm b) : expRadixSum d v θ a=expRadixSum d v θ b := (h.map _).sum_eq

lemma expRadixSum_flatten {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (a : List ExpRadixPoly) :
    expRadixSum d v θ a.flatten=(a.map (expRadixSum d v θ)).sum := by
  induction a with
  | nil=>rfl
  | cons p a ih=>simp [List.flatten_cons,expRadixSum_append,ih]

def expRadixPolyMul (a b : ExpRadixPoly) : ExpRadixPoly :=
  a.flatMap fun p=>b.map (expRadixMul p)

lemma expRadixPolyMul_good (n m aDegree bDegree : ℕ) (a b : ExpRadixPoly)
    (ha : expRadixPolyGood n m aDegree a) (hb : expRadixPolyGood n m bDegree b)
    (hd : aDegree+bDegree≤15) : expRadixPolyGood n m (aDegree+bDegree) (expRadixPolyMul a b) := by
  intro t ht
  simp only [expRadixPolyMul,List.mem_flatMap,List.mem_map] at ht
  obtain ⟨p,hp,q,hq,rfl⟩:=ht
  exact expRadixMul_good n m aDegree bDegree p q (ha p hp) (hb q hq) hd

lemma expRadixSum_map_mul {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (aDegree bDegree : ℕ)
    (a : ExpRadixTerm) (b : ExpRadixPoly) (ha : expRadixGood n m aDegree a)
    (hb : expRadixPolyGood n m bDegree b) (hd : aDegree+bDegree≤15) :
    expRadixSum (aDegree+bDegree) v θ (b.map (expRadixMul a))=expRadixEval aDegree v θ a*expRadixSum bDegree v θ b := by
  induction b with
  | nil=>simp [expRadixSum]
  | cons p b ih=>
    change expRadixEval (aDegree+bDegree) v θ (expRadixMul a p)+expRadixSum (aDegree+bDegree) v θ (b.map (expRadixMul a))=
      expRadixEval aDegree v θ a*(expRadixEval bDegree v θ p+expRadixSum bDegree v θ b)
    rw [expRadixMul_eval v θ aDegree bDegree a p ha (hb p (by simp)) hd,
      ih (fun q hq=>hb q (by simp [hq])),mul_add]

lemma expRadixPolyMul_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (aDegree bDegree : ℕ)
    (a b : ExpRadixPoly) (ha : expRadixPolyGood n m aDegree a) (hb : expRadixPolyGood n m bDegree b)
    (hd : aDegree+bDegree≤15) :
    expRadixSum (aDegree+bDegree) v θ (expRadixPolyMul a b)=expRadixSum aDegree v θ a*expRadixSum bDegree v θ b := by
  induction a with
  | nil=>simp [expRadixPolyMul,expRadixSum]
  | cons p a ih=>
    change expRadixSum (aDegree+bDegree) v θ (b.map (expRadixMul p)++expRadixPolyMul a b)=_
    rw [expRadixSum_append,expRadixSum_map_mul v θ aDegree bDegree p b (ha p (by simp)) hb hd,
      ih (fun q hq=>ha q (by simp [hq]))]
    simp [expRadixSum,add_mul]

lemma expRadixPolyScale_good (n m d : ℕ) (c : ℤ) (p : ExpRadixPoly)
    (h : expRadixPolyGood n m d p) : expRadixPolyGood n m d (p.map (expRadixScale c)) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
  exact expRadixScale_good n m d c b (h b hb)

lemma expRadixPolyScale_eval {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (c : ℤ) (a : ExpRadixPoly) :
    expRadixSum d v θ (a.map (expRadixScale c))=(c:ℂ)*expRadixSum d v θ a := by
  induction a with
  | nil=>simp [expRadixSum]
  | cons p a ih=>
    change expRadixEval d v θ (expRadixScale c p)+expRadixSum d v θ (a.map (expRadixScale c))=
      (c:ℂ)*(expRadixEval d v θ p+expRadixSum d v θ a)
    rw [expRadixScale_eval,ih,mul_add]

/-- Comparison and equality both use only compact exact natural words.
Identical words imply identical actual decoded keys, independently of
any bounds; the digit invariant is needed only for multiplication. -/
def expRadixKey (a : ExpRadixTerm) : ℕ×ℕ := (a.angleCode,a.powerCode)

def expRadixCollect : ExpRadixPoly→ExpRadixPoly
  | []=>[]
  | a::r=>match expRadixCollect r with
    | []=>[a]
    | b::q=>if expRadixKey a=expRadixKey b then
        ⟨a.powerCode,a.angleCode,expGAdd a.coeff b.coeff⟩::q
      else a::b::q

lemma expRadixCollect_eval {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRadixPoly) :
    expRadixSum d v θ (expRadixCollect p)=expRadixSum d v θ p := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    change expRadixSum d v θ (expRadixCollect (a::p))=expRadixEval d v θ a+expRadixSum d v θ p
    rw [←ih]
    simp only [expRadixCollect]
    cases hp : expRadixCollect p with
    | nil=>simp [expRadixSum]
    | cons b q=>
      by_cases h : expRadixKey a=expRadixKey b
      · have hk : (expRadixRaw n m d a).key=(expRadixRaw n m d b).key := by
          simp only [expRadixKey,Prod.mk.injEq] at h
          simp only [expRadixRaw,h.1,h.2]
        simp only [if_pos h,expRadixSum,List.map_cons,List.sum_cons,expRadixEval]
        have E := expRawEval_coeff_add v θ (expRadixRaw n m d a) (expRadixRaw n m d b) hk
        exact (congrArg (fun z=>z+(q.map (expRadixEval d v θ)).sum) E).trans (add_assoc _ _ _)
      · simp [h,expRadixSum]

lemma expRadixCollect_good (n m d : ℕ) (p : ExpRadixPoly) (h : expRadixPolyGood n m d p) :
    expRadixPolyGood n m d (expRadixCollect p) := by
  induction p with
  | nil=>exact h
  | cons a p ih=>
    have H:=ih (fun q hq=>h q (by simp [hq]))
    have A:=h a (by simp)
    simp only [expRadixCollect]
    cases hp : expRadixCollect p with
    | nil=>
      intro b hb
      simp only [List.mem_singleton] at hb
      simpa [hb] using A
    | cons b q=>
      rw [hp] at H
      change expRadixPolyGood n m d (if expRadixKey a=expRadixKey b then
        ⟨a.powerCode,a.angleCode,expGAdd a.coeff b.coeff⟩::q else a::b::q)
      by_cases K : expRadixKey a=expRadixKey b
      · rw [if_pos K]
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact A
        · exact H t (List.mem_cons_of_mem _ ht)
      · rw [if_neg K]
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact A
        · exact H t ht

lemma expRadixSum_filter_nonzero {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRadixPoly) :
    expRadixSum d v θ (p.filter fun a=>a.coeff≠expGZero)=expRadixSum d v θ p := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    have E : (a::p).filter (fun t=>t.coeff≠expGZero)=
      if a.coeff=expGZero then p.filter (fun t=>t.coeff≠expGZero)
      else a::p.filter (fun t=>t.coeff≠expGZero) := by
      by_cases h : a.coeff=expGZero <;> simp [h]
    rw [E]
    by_cases h : a.coeff=expGZero
    · rw [if_pos h,ih]
      change expRadixSum d v θ p=expRadixEval d v θ a+expRadixSum d v θ p
      have Z : expRadixEval d v θ a=0 := by simp [expRadixEval,expRawEval,expRadixRaw,h,expGZero,expGEval]
      rw [Z,zero_add]
    · rw [if_neg h]
      change expRadixEval d v θ a+expRadixSum d v θ (p.filter (fun t=>t.coeff≠expGZero))=
        expRadixEval d v θ a+expRadixSum d v θ p
      rw [ih]

def expRadixKeyLE (a b : ExpRadixTerm) : Bool :=
  if a.angleCode=b.angleCode then decide (a.powerCode≤b.powerCode) else decide (a.angleCode≤b.angleCode)

def expRadixNormalize (p : ExpRadixPoly) : ExpRadixPoly :=
  (expRadixCollect (starSortFuel expRadixKeyLE p.length p)).filter
    (fun a=>a.coeff≠expGZero)

theorem expRadixNormalize_eval {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRadixPoly) :
    expRadixSum d v θ (expRadixNormalize p)=expRadixSum d v θ p := by
  rw [expRadixNormalize,expRadixSum_filter_nonzero,expRadixCollect_eval]
  exact expRadixSum_perm d v θ (starSortFuel_perm _ _ _)

theorem expRadixNormalize_good (n m d : ℕ) (p : ExpRadixPoly) (h : expRadixPolyGood n m d p) :
    expRadixPolyGood n m d (expRadixNormalize p) := by
  intro a ha
  unfold expRadixNormalize at ha
  apply expRadixCollect_good n m d (starSortFuel expRadixKeyLE p.length p)
  · intro b hb
    exact h b ((starSortFuel_perm expRadixKeyLE p.length p).mem_iff.mp hb)
  · exact (List.mem_filter.mp ha).1

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix
open scoped Matrix BigOperators

def expRadixExpand {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i : Fin (k+1)) (C : Fin (k+1)→ExpRadixPoly) : ExpRadixPoly :=
  expRadixNormalize ((List.ofFn fun j : Fin (k+1)=>
    if A i j=[] then []
    else (expRadixPolyMul (C j) (A i j)).map (expRadixScale ((-1:ℤ)^(i.val+j.val)))).flatten)

def expRadixMatrixGood (n m k : ℕ) (A : Matrix (Fin k) (Fin k) ExpRadixPoly) : Prop :=
  ∀ i j,expRadixPolyGood n m 1 (A i j)

noncomputable def expRadixMatrixEval {n m k : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (A : Matrix (Fin k) (Fin k) ExpRadixPoly) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j=>expRadixSum 1 v θ (A i j)

lemma expRadixExpand_good {n m k : ℕ}
    (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i : Fin (k+1)) (C : Fin (k+1)→ExpRadixPoly)
    (HA : expRadixMatrixGood n m (k+1) A) (HC : ∀ j,A i j≠[]→expRadixPolyGood n m k (C j))
    (hk : k+1≤15) : expRadixPolyGood n m (k+1) (expRadixExpand A i C) := by
  apply expRadixNormalize_good
  intro t ht
  obtain ⟨p,hp,ht⟩:=List.mem_flatten.mp ht
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hp
  by_cases h : A i j=[]
  · simp [h] at ht
  · rw [if_neg h] at ht
    exact expRadixPolyScale_good n m (k+1) _ _ (expRadixPolyMul_good n m k 1 _ _ (HC j h) (HA i j) hk) t ht

theorem expRadixExpand_eval {n m k : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i : Fin (k+1)) (C : Fin (k+1)→ExpRadixPoly)
    (HA : expRadixMatrixGood n m (k+1) A)
    (HC : ∀ j,A i j≠[]→expRadixPolyGood n m k (C j))
    (H : ∀ j,A i j≠[]→expRadixSum k v θ (C j)=
      ((expRadixMatrixEval v θ A).submatrix i.succAbove j.succAbove).det)
    (hk : k+1≤15) : expRadixSum (k+1) v θ (expRadixExpand A i C)=(expRadixMatrixEval v θ A).det := by
  unfold expRadixExpand
  rw [expRadixNormalize_eval,expRadixSum_flatten]
  simp only [List.map_ofFn,List.sum_ofFn,id_eq]
  rw [Matrix.det_succ_row _ i]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : A i j=[]
  · simp [h,expRadixSum,expRadixMatrixEval]
  · dsimp only [Function.comp_apply]
    rw [if_neg h,expRadixPolyScale_eval,expRadixPolyMul_eval v θ k 1 _ _ (HC j h) (HA i j) hk,H j h]
    push_cast
    simp only [expRadixMatrixEval]
    ring

def expRadixRowScore {k : ℕ} (A : Matrix (Fin k) (Fin k) ExpRadixPoly) (i : Fin k) : ℕ×ℕ :=
  let e:=List.ofFn (A i)
  ((e.filter fun r=>r≠[]).length,(e.map List.length).sum)

def expRadixPickRow {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly) : Fin (k+1) :=
  (List.finRange (k+1)).foldl (fun i j=>if (expRadixRowScore A j).1<(expRadixRowScore A i).1 ∨
    ((expRadixRowScore A j).1=(expRadixRowScore A i).1 ∧ (expRadixRowScore A j).2<(expRadixRowScore A i).2) then j else i) 0

def expRadixSparseDet : (k : ℕ)→Matrix (Fin k) (Fin k) ExpRadixPoly→ExpRadixPoly
  | 0,_=>[expRadixOne]
  | k+1,A=>
    let i:=expRadixPickRow A
    expRadixExpand A i (fun j=>if A i j=[] then [] else expRadixSparseDet k (A.submatrix i.succAbove j.succAbove))

theorem expRadixSparseDet_correct {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (k : ℕ) (A : Matrix (Fin k) (Fin k) ExpRadixPoly) (HA : expRadixMatrixGood n m k A) (hk : k≤15) :
    expRadixPolyGood n m k (expRadixSparseDet k A) ∧ expRadixSum k v θ (expRadixSparseDet k A)=(expRadixMatrixEval v θ A).det := by
  induction k with
  | zero=>
    constructor
    · intro a ha
      simp only [expRadixSparseDet,List.mem_singleton] at ha
      subst a
      exact expRadixOne_good n m
    · simp [expRadixSparseDet,expRadixSum,expRadixOne_eval]
  | succ k ih =>
    let i:=expRadixPickRow A
    let C : Fin (k+1)→ExpRadixPoly := fun j=>if A i j=[] then [] else expRadixSparseDet k (A.submatrix i.succAbove j.succAbove)
    have H (j : Fin (k+1)) (h : A i j≠[]) :
        expRadixPolyGood n m k (C j) ∧ expRadixSum k v θ (C j)=((expRadixMatrixEval v θ A).submatrix i.succAbove j.succAbove).det := by
      dsimp only [C]
      rw [if_neg h]
      exact ih (A.submatrix i.succAbove j.succAbove) (fun u w=>HA (i.succAbove u) (j.succAbove w)) (by omega)
    change expRadixPolyGood n m (k+1) (expRadixExpand A i C) ∧ expRadixSum (k+1) v θ (expRadixExpand A i C)=(expRadixMatrixEval v θ A).det
    exact ⟨expRadixExpand_good A i C HA (fun j h=>(H j h).1) hk,
      expRadixExpand_eval v θ A i C HA (fun j h=>(H j h).1) (fun j h=>(H j h).2) hk⟩

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

def expPSDBase {n : ℕ} (k : Fin n→ℕ) (a b : Fin n) : Fin n→ℕ :=
  fun i=>k i-expSingle a 1 i-expSingle b 1 i

def expPSDStep {n m : ℕ} (a b s p : Fin n) (r : ExpRawTerm n m) : ExpRawPoly n m :=
  if 0<r.key.power a ∧ 0<r.key.power b then
    let base := expPSDBase r.key.power a b
    [⟨r.coeff,⟨fun i=>base i+expSingle p 1 i,r.key.phase⟩⟩,
     ⟨r.coeff,⟨fun i=>base i+expSingle s 2 i,r.key.phase⟩⟩]
  else [r]

lemma expPSDBase_eq {n : ℕ} (k : Fin n→ℕ) (a b : Fin n)
    (hab : a≠b) (ha : 0<k a) (hb : 0<k b) :
    k=(fun i=>(expPSDBase k a b i+expSingle a 1 i)+expSingle b 1 i) := by
  funext i
  by_cases hia : i=a
  · subst i; simp [expPSDBase,expSingle,hab] <;> omega
  · by_cases hib : i=b
    · subst i; simp [expPSDBase,expSingle,hab.symm] <;> omega
    · simp [expPSDBase,expSingle,hia,hib]

lemma expPSDStep_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a b s p : Fin n) (hab : a≠b) (h : v a*v b=v p+(v s)^2)
    (r : ExpRawTerm n m) : expRawSum v θ (expPSDStep a b s p r)=expRawEval v θ r := by
  by_cases H : 0<r.key.power a ∧ 0<r.key.power b
  · have E := expPSDBase_eq r.key.power a b hab H.1 H.2
    have G : expMono v r.key.power=expMono v (expPSDBase r.key.power a b)*(v p+(v s)^2) := by
      conv_lhs=>rw [E]
      rw [expMono_add,expMono_add,expMono_single,expMono_single,pow_one,pow_one,mul_assoc,h]
    rw [expPSDStep,if_pos H]
    simp only [expRawSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,expRawEval,
      expMono_add,expMono_single,pow_one,G]
    push_cast
    ring
  · simp [expPSDStep,H,expRawSum]

def expPSDPolyStep {n m : ℕ} (a b s p : Fin n) (r : ExpRawPoly n m) : ExpRawPoly n m :=
  r.flatMap (expPSDStep a b s p)

lemma expPSDPolyStep_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a b s p : Fin n) (hab : a≠b) (h : v a*v b=v p+(v s)^2)
    (r : ExpRawPoly n m) : expRawSum v θ (expPSDPolyStep a b s p r)=expRawSum v θ r := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    change expRawSum v θ (expPSDStep a b s p t++expPSDPolyStep a b s p r)=_
    rw [expRawSum_append,expPSDStep_eval v θ a b s p hab h,ih]
    rfl

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

noncomputable def expRawGap {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRawPoly n m) : ℂ :=
  expRawSum v 0 p-expRawSum v θ p

lemma expAngle_zero {m : ℕ} (q : Fin m→ℤ) : expAngle 0 q=0 := by simp [expAngle]

lemma expRawEval_re_pure {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (t : ExpRawTerm n m)
    (h : t.coeff.im=0) :
    (expRawEval v θ t).re=(t.coeff.re:ℝ)*expMono v t.key.power*Real.cos (expAngle θ t.key.phase) := by
  simp [expRawEval,expGEval,h,Complex.mul_re,Complex.mul_im,phase_re]

noncomputable def expRawGapTerm {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (t : ExpRawTerm n m) : ℝ :=
  (t.coeff.re:ℝ)*expTermValue v θ t.key

noncomputable def expRawGapSum {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRawPoly n m) : ℝ :=
  (p.map (expRawGapTerm v θ)).sum

theorem expRawGap_re_eq {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRawPoly n m)
    (h : ∀ a∈p,a.coeff.im=0) :
    (expRawGap v θ p).re=expRawGapSum v θ p := by
  induction p with
  | nil => simp [expRawGap,expRawSum,expRawGapSum]
  | cons a p ih =>
    have H := h a (by simp)
    have G := ih (fun t ht=>h t (List.mem_cons_of_mem _ ht))
    simp only [expRawGap,expRawSum,expRawGapSum,List.map_cons,List.sum_cons,Complex.sub_re,
      Complex.add_re,expRawEval_re_pure v 0 a H,expRawEval_re_pure v θ a H,expAngle_zero,
      Real.cos_zero,mul_one,expRawGapTerm,expTermValue,rgap] at G ⊢
    linear_combination G

def expRawCanonical {n m : ℕ} (t : ExpRawTerm n m) : ExpRawTerm n m :=
  let q := t.key.phase
  let r := fun i=> -q i
  ⟨t.coeff,⟨t.key.power,if compare (List.ofFn q) (List.ofFn r)=.lt then r else q⟩⟩

lemma expRawCanonical_gap_term {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (t : ExpRawTerm n m) :
    expRawGapTerm v θ (expRawCanonical t)=expRawGapTerm v θ t := by
  unfold expRawCanonical expRawGapTerm expTermValue
  dsimp only
  split
  · rw [expAngle_neg,rgap_neg]
  · rfl

theorem expRawCanonical_gap {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRawPoly n m) :
    expRawGapSum v θ (p.map expRawCanonical)=expRawGapSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change expRawGapTerm v θ (expRawCanonical a)+expRawGapSum v θ (p.map expRawCanonical)=_
    rw [expRawCanonical_gap_term,ih]
    rfl

def expRawNonconstant {n m : ℕ} (t : ExpRawTerm n m) : Prop := ∃ i,t.key.phase i≠0
instance {n m : ℕ} (t : ExpRawTerm n m) : Decidable (expRawNonconstant t) := by
  unfold expRawNonconstant; infer_instance

def expRawNonconstantTerms {n m : ℕ} (p : ExpRawPoly n m) : ExpRawPoly n m :=
  p.filter fun t=>decide (expRawNonconstant t)

lemma expRawGapTerm_constant {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (t : ExpRawTerm n m)
    (h : ¬expRawNonconstant t) : expRawGapTerm v θ t=0 := by
  have H (i : Fin m) : t.key.phase i=0 := by
    by_contra hn
    exact h ⟨i,hn⟩
  have E : expAngle θ t.key.phase=0 := by simp [expAngle,H]
  simp [expRawGapTerm,expTermValue,E,rgap]

theorem expRawNonconstant_gap {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRawPoly n m) :
    expRawGapSum v θ (expRawNonconstantTerms p)=expRawGapSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    by_cases h : expRawNonconstant a
    · simp [expRawNonconstantTerms,expRawGapSum,h] at ih ⊢
      rw [ih]
    · simp [expRawNonconstantTerms,expRawGapSum,h,expRawGapTerm_constant v θ a h] at ih ⊢
      exact ih

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix Astra2.BenzenoidTwoAdjacent
open scoped Matrix BigOperators

noncomputable def expRadixGap {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRadixPoly) : ℂ :=
  expRadixSum d v (0 : Fin m→ℝ) p-expRadixSum d v θ p

def expRadixZeroPhase (m d : ℕ) : ℕ := expRadixEncode m (fun _=>d)

def expRadixNonconstant (m d : ℕ) (p : ExpRadixPoly) : ExpRadixPoly :=
  p.filter fun t=>t.angleCode≠expRadixZeroPhase m d

lemma expRadixZeroPhase_eval {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (a : ExpRadixTerm)
    (hd : d<32) (h : a.angleCode=expRadixZeroPhase m d) :
    expRadixEval d v (0 : Fin m→ℝ) a=expRadixEval d v θ a := by
  have E : (expRadixRaw n m d a).key.phase=fun _=>0 := by
    funext i
    change (expRadixDecode m a.angleCode i:ℤ)-(d:ℤ)=0
    rw [h,expRadixZeroPhase,expRadixDecode_encode m (fun _=>d) (fun _=>hd)]
    simp
  unfold expRadixEval
  simp [expRawEval,E,expAngle,phase_zero]

lemma expRadixGap_cons {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (a : ExpRadixTerm) (p : ExpRadixPoly) :
    expRadixGap d v θ (a::p)=expRadixEval d v (0 : Fin m→ℝ) a-expRadixEval d v θ a+expRadixGap d v θ p := by
  unfold expRadixGap expRadixSum
  simp only [List.map_cons,List.sum_cons]
  ring

theorem expRadixNonconstant_gap {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpRadixPoly) (hd : d<32) : expRadixGap d v θ (expRadixNonconstant m d p)=expRadixGap d v θ p := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    have E : expRadixNonconstant m d (a::p)=if a.angleCode=expRadixZeroPhase m d then expRadixNonconstant m d p
      else a::expRadixNonconstant m d p := by
      by_cases h : a.angleCode=expRadixZeroPhase m d <;> simp [expRadixNonconstant,h]
    rw [E,expRadixGap_cons]
    by_cases h : a.angleCode=expRadixZeroPhase m d
    · rw [if_pos h,ih,expRadixZeroPhase_eval d v θ a hd h,sub_self,zero_add]
    · rw [if_neg h,expRadixGap_cons,ih]

/-- At the final row only, exact degree-shifted zero phase may be
omitted before numeric sorting and merging. -/
def expRadixExpandGap (m : ℕ) {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i : Fin (k+1)) (C : Fin (k+1)→ExpRadixPoly) : ExpRadixPoly :=
  expRadixNormalize (expRadixNonconstant m (k+1) ((List.ofFn fun j : Fin (k+1)=>
    if A i j=[] then []
    else (expRadixPolyMul (C j) (A i j)).map (expRadixScale ((-1:ℤ)^(i.val+j.val)))).flatten))

lemma expRadixExpandGap_eq {n m k : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i : Fin (k+1)) (C : Fin (k+1)→ExpRadixPoly) (hk : k+1<32) :
    expRadixGap (k+1) v θ (expRadixExpandGap m A i C)=expRadixGap (k+1) v θ (expRadixExpand A i C) := by
  unfold expRadixExpandGap expRadixExpand
  have norm (p : ExpRadixPoly) : expRadixGap (k+1) v θ (expRadixNormalize p)=expRadixGap (k+1) v θ p := by
    unfold expRadixGap
    rw [expRadixNormalize_eval,expRadixNormalize_eval]
  rw [norm,norm,expRadixNonconstant_gap _ v θ _ hk]

def expRadixRootGapPoly (m : ℕ) {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly) : ExpRadixPoly :=
  let i:=expRadixPickRow A
  expRadixExpandGap m A i (fun j=>if A i j=[] then [] else expRadixSparseDet k (A.submatrix i.succAbove j.succAbove))

theorem expRadixRootGapPoly_eval {n m k : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (HA : expRadixMatrixGood n m (k+1) A) (hk : k+1≤15) :
    expRadixGap (k+1) v θ (expRadixRootGapPoly m A)=
      (expRadixMatrixEval v (0 : Fin m→ℝ) A).det-(expRadixMatrixEval v θ A).det := by
  unfold expRadixRootGapPoly
  rw [expRadixExpandGap_eq v θ _ _ _ (by omega)]
  change expRadixGap (k+1) v θ (expRadixSparseDet (k+1) A)=_
  unfold expRadixGap
  rw [(expRadixSparseDet_correct v (0 : Fin m→ℝ) (k+1) A HA hk).2,
    (expRadixSparseDet_correct v θ (k+1) A HA hk).2]

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
def pathACofactor10ReducedTerm {n m:ℕ}(a s:Fin n)(t:ExpTerm n m):ExpTerm n m :=
  ⟨fun i=>t.power i-(if i=a then 4 else if i=s then 1 else 0),t.phase⟩
lemma pathACofactor10ReducedTerm_scale {n m:ℕ}(v:Fin n→ℝ)(θ:Fin m→ℝ)(a s:Fin n)
    (has:a≠s)(t:ExpTerm n m)(ha:4≤t.power a)(hs:t.power s=1):
    (v a)^4*v s*expTermValue v θ (pathACofactor10ReducedTerm a s t)=expTermValue v θ t := by
  have E:(fun i=>((expSingle a 4 i+expSingle s 1 i)+(pathACofactor10ReducedTerm a s t).power i))=t.power := by
    funext i
    by_cases h:i=a
    · subst i; simp [expSingle,pathACofactor10ReducedTerm,has,Ne.symm has]; omega
    · by_cases j:i=s
      · subst i; simp [expSingle,pathACofactor10ReducedTerm,h,hs]
      · simp [expSingle,pathACofactor10ReducedTerm,h,j]
  unfold expTermValue
  rw [←E,expMono_add,expMono_add,expMono_single,expMono_single,pow_one]
  exact (mul_assoc ((v a)^4*v s) (expMono v (pathACofactor10ReducedTerm a s t).power)
    (rgap (expAngle θ t.phase))).symm
lemma pathACofactor10ReducedTerm_fits {n m:ℕ}(a s:Fin n)(t:ExpTerm n m)(h:∀ i,t.power i<32):
    ∀ i,(pathACofactor10ReducedTerm a s t).power i<32 := by
  intro i
  exact lt_of_le_of_lt (Nat.sub_le _ _) (h i)
def pathACofactor10PairRadix {n m:ℕ}(a s:Fin n)(sign coeff:ℤ)(t:ExpTerm n m):ExpRadixPoly :=
  let u:=pathACofactor10ReducedTerm a s t
  [⟨expRadixEncode n u.power,expRadixEncode m (fun i=>(10+t.phase i).toNat),⟨sign*coeff,0⟩⟩,
   ⟨expRadixEncode n u.power,expRadixEncode m (fun i=>(10-t.phase i).toNat),⟨sign*coeff,0⟩⟩]
lemma pathACofactor10PairRadix_positive_raw {n m:ℕ}(a s:Fin n)(sign coeff:ℤ)(t:ExpTerm n m)
    (h:∀ i,t.power i<32)(hq:∀ i,-1≤t.phase i ∧ t.phase i≤1):
    expRadixRaw n m 10 ⟨expRadixEncode n (pathACofactor10ReducedTerm a s t).power,
      expRadixEncode m (fun i=>(10+t.phase i).toNat),⟨sign*coeff,0⟩⟩=
      ⟨⟨sign*coeff,0⟩,pathACofactor10ReducedTerm a s t⟩ := by
  have P : ∀ i:Fin m,(10+t.phase i).toNat<32 := by
    intro i; have H:=hq i; omega
  change (⟨⟨sign*coeff,0⟩,⟨expRadixDecode n (expRadixEncode n (pathACofactor10ReducedTerm a s t).power),
    fun i=>(expRadixDecode m (expRadixEncode m (fun j=>(10+t.phase j).toNat)) i:ℤ)-10⟩⟩:ExpRawTerm n m)=_
  rw [expRadixDecode_encode _ _ (pathACofactor10ReducedTerm_fits a s t h),expRadixDecode_encode _ _ P]
  congr 1
  apply ExpTerm.ext
  · intro i; rfl
  · intro i; have H:=hq i; change ((10+t.phase i).toNat:ℤ)-10=t.phase i; omega
lemma pathACofactor10PairRadix_negative_raw {n m:ℕ}(a s:Fin n)(sign coeff:ℤ)(t:ExpTerm n m)
    (h:∀ i,t.power i<32)(hq:∀ i,-1≤t.phase i ∧ t.phase i≤1):
    expRadixRaw n m 10 ⟨expRadixEncode n (pathACofactor10ReducedTerm a s t).power,
      expRadixEncode m (fun i=>(10-t.phase i).toNat),⟨sign*coeff,0⟩⟩=
      ⟨⟨sign*coeff,0⟩,⟨(pathACofactor10ReducedTerm a s t).power,fun i=> -t.phase i⟩⟩ := by
  have P : ∀ i:Fin m,(10-t.phase i).toNat<32 := by
    intro i; have H:=hq i; omega
  change (⟨⟨sign*coeff,0⟩,⟨expRadixDecode n (expRadixEncode n (pathACofactor10ReducedTerm a s t).power),
    fun i=>(expRadixDecode m (expRadixEncode m (fun j=>(10-t.phase j).toNat)) i:ℤ)-10⟩⟩:ExpRawTerm n m)=_
  rw [expRadixDecode_encode _ _ (pathACofactor10ReducedTerm_fits a s t h),expRadixDecode_encode _ _ P]
  congr 1
  apply ExpTerm.ext
  · intro i; rfl
  · intro i; have H:=hq i; change ((10-t.phase i).toNat:ℤ)-10= -t.phase i; omega
lemma pathACofactor10RadixRawGap {n m:ℕ}(v:Fin n→ℝ)(θ:Fin m→ℝ)(p:ExpRadixPoly):
    expRadixGap 10 v θ p=expRawGap v θ (p.map (expRadixRaw n m 10)) := by
  unfold expRadixGap expRawGap
  rw [expRadixSum_erase,expRadixSum_erase]
theorem pathACofactor10PairRadix_gap {n m:ℕ}(v:Fin n→ℝ)(θ:Fin m→ℝ)(a s:Fin n)(sign coeff:ℤ)(t:ExpTerm n m)
    (h:∀ i,t.power i<32)(hq:∀ i,-1≤t.phase i ∧ t.phase i≤1):
    (expRadixGap 10 v θ (pathACofactor10PairRadix a s sign coeff t)).re=
      2*(sign:ℝ)*(coeff:ℝ)*expTermValue v θ (pathACofactor10ReducedTerm a s t) := by
  rw [pathACofactor10RadixRawGap]
  simp only [pathACofactor10PairRadix,List.map_cons,List.map_nil,
    pathACofactor10PairRadix_positive_raw a s sign coeff t h hq,pathACofactor10PairRadix_negative_raw a s sign coeff t h hq]
  rw [expRawGap_re_eq _ _ _ (by simp)]
  simp only [expRawGapSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    expRawGapTerm,expTermValue,pathACofactor10ReducedTerm,expAngle_neg,rgap_neg,Int.cast_mul]
  ring
def pathACofactor10ValidTerm {n m:ℕ}(a s:Fin n)(t:ExpTerm n m):Prop :=
  4≤t.power a ∧ t.power s=1 ∧ (∀ i,t.power i<32) ∧ (∀ i,-1≤t.phase i∧t.phase i≤1)
instance {n m:ℕ}(a s:Fin n)(t:ExpTerm n m):Decidable (pathACofactor10ValidTerm a s t) := by
  unfold pathACofactor10ValidTerm; infer_instance
lemma pathACofactor10RadixGap_append {n m:ℕ}(v:Fin n→ℝ)(θ:Fin m→ℝ)(p q:ExpRadixPoly):
    expRadixGap 10 v θ (p++q)=expRadixGap 10 v θ p+expRadixGap 10 v θ q := by
  simp only [expRadixGap,expRadixSum,List.map_append,List.sum_append]
  ring
lemma pathACofactor10RadixGap_normalize {n m:ℕ}(v:Fin n→ℝ)(θ:Fin m→ℝ)(p:ExpRadixPoly):
    expRadixGap 10 v θ (expRadixNormalize p)=expRadixGap 10 v θ p := by
  unfold expRadixGap
  rw [expRadixNormalize_eval,expRadixNormalize_eval]
lemma pathACofactor10PairRadix_flatMap_gap {n m:ℕ}(v:Fin n→ℝ)(θ:Fin m→ℝ)(a s:Fin n)(sign:ℤ)(l:ExpCosts)
    (t:ℕ→ExpTerm n m)(h:∀ p∈l,p.2.den=1∧pathACofactor10ValidTerm a s (t p.1)):
    (expRadixGap 10 v θ (l.flatMap fun p=>pathACofactor10PairRadix a s sign p.2.num (t p.1))).re=
      2*(sign:ℝ)*expCostsValue (fun i=>expTermValue v θ (pathACofactor10ReducedTerm a s (t i))) l := by
  induction l with
  | nil=>simp [expRadixGap,expRadixSum,expCostsValue]
  | cons p l ih=>
    have H:=h p (by simp)
    have G:=ih (fun q hp=>h q (List.mem_cons_of_mem _ hp))
    have R : (p.2.num:ℝ)=(p.2:ℝ) := by
      rw [Rat.cast_def,H.1,Nat.cast_one,div_one]
    rw [List.flatMap_cons,pathACofactor10RadixGap_append,Complex.add_re,
      pathACofactor10PairRadix_gap v θ a s sign p.2.num _ H.2.2.2.1 H.2.2.2.2,G,
      expCostsValue_cons,R]
    ring
lemma pathACofactor10ReducedCosts_scale {n m:ℕ}(v:Fin n→ℝ)(θ:Fin m→ℝ)(a s:Fin n)(has:a≠s)
    (l:ExpCosts)(t:ℕ→ExpTerm n m)(h:∀ p∈l,pathACofactor10ValidTerm a s (t p.1)):
    (v a)^4*v s*expCostsValue (fun i=>expTermValue v θ (pathACofactor10ReducedTerm a s (t i))) l=
      expCostsValue (fun i=>expTermValue v θ (t i)) l := by
  induction l with
  | nil=>simp [expCostsValue]
  | cons p l ih=>
    have H:=h p (by simp)
    have G:=ih (fun q hp=>h q (List.mem_cons_of_mem _ hp))
    rw [expCostsValue_cons,expCostsValue_cons,mul_add,G]
    have E:=pathACofactor10ReducedTerm_scale v θ a s has (t p.1) H.1 H.2.1
    linear_combination (p.2:ℝ)*E
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate

abbrev PathBPackedTerm := ℕ×ℕ×ℕ
def pathBUnpack (r : PathBPackedTerm) : ExpTerm 18 7 :=
  ⟨fun i=>r.1 / 32^i.val % 32, fun i=>(Int.ofNat (r.2.1 / 3^i.val % 3))-1⟩
def pathBLower : List (Fin 18×Fin 18) := [(1,3),(2,3),(4,6),(5,6),(10,12),(11,12),(13,15),(14,15)]
def pathBCap (i : Fin 18) : ℚ := if i=3∨i=15 then 1/2 else 1
def pathBUnbounded : Fin 18 := 0

def pathBCone (v : Fin 18→ℝ) (hn : ∀ i,0≤v i)
    (hl : ∀ p∈pathBLower,(v p.2)^2≤v p.1)
    (hc : ∀ i,i≠pathBUnbounded→v i≤(pathBCap i:ℝ)) : ExpCone 18 :=
  ⟨v,pathBLower,pathBCap,pathBUnbounded,hn,hl,hc⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathBFirstSlackRemainingPosPage00 : List PathBPackedTerm := [
  (1208925819615728686333962,1120,1),
  (1208925819615728686333964,1120,2),
  (1208925819615763046072332,1120,1),
  (1208925819615763046072334,1120,2),
  (1208925819649813546795018,1174,1),
  (1208925819649813580349452,1174,1),
  (1208925819649813580349454,1174,1),
  (1208925819650913058422796,1120,2),
  (1208925819650913058422796,1174,2),
  (1208925819650913058422798,1039,1),
  (1208925819650913058422798,1120,3),
  (1208925819650913058422798,1174,3),
  (1208925819650913091977230,1174,1),
  (1208925819650913091977232,1174,1),
  (1208925819650947418161166,1120,1),
  (1208925819650947418161168,1120,1),
  (1208925820775713453637644,1174,1),
  (1208925820775713453637646,1174,2),
  (1208925820775713487192078,1174,1),
  (1208925820775713487192080,1174,1),
  (1208925820776812965265422,1174,1),
  (1208925820776812965265424,1174,1),
  (1208925855644525705297932,1120,1),
  (1208925855644525705297934,1120,1),
  (1208925855644560065036302,1120,1),
  (1208925855644560065036304,1120,1),
  (1208925855678610565758988,1174,1),
  (1208925855678610565758990,1174,2),
  (1208925855678610599313422,1174,1),
  (1208925855678610599313424,1174,1),
  (1208925855679710077386766,1120,2),
  (1208925855679710077386766,1174,2),
  (1208925855679710077386768,1039,1),
  (1208925855679710077386768,1120,1),
  (1208925855679710077386768,1174,3),
  (1208925855679710110941200,1174,1),
  (1208925855679710110941202,1174,1),
  (1208925855679744437125136,1120,1),
  (1208925856804510472601614,1174,1),
  (1208925856804510472601616,1174,2)]
def pathBFirstSlackRemainingPosPage01 : List PathBPackedTerm := [
  (1208925856804510506156048,1174,1),
  (1208925856804510506156050,1174,1),
  (1208925856805609984229392,1174,1),
  (1208925856805609984229394,1174,1),
  (1208926972536133781553161,1336,1),
  (1208926972536133781553163,1336,4),
  (1208926972536133781553165,1336,2),
  (1208926972536133815107595,1336,1),
  (1208926972536133815107597,1336,3),
  (1208926972536133815107599,1336,1),
  (1208926972536168141291531,1336,1),
  (1208926972536168141291533,1336,3),
  (1208926972536168174845965,1336,1),
  (1208926972536168174845967,1336,2),
  (1208926972537233293180939,1336,1),
  (1208926972537233293180941,1336,3),
  (1208926972537233293180941,1363,1),
  (1208926972537233293180943,1336,1),
  (1208926972537267652919309,1336,1),
  (1208926972537267652919311,1336,2),
  (1208926972537267652919311,1363,1),
  (1208926972571318153641995,1336,2),
  (1208926972571318153641997,1336,7),
  (1208926972571318187196429,1336,2),
  (1208926972571318187196431,1336,5),
  (1208926972571352513380365,1336,1),
  (1208926972571352513380367,1336,3),
  (1208926972571352546934799,1336,1),
  (1208926972571352546934801,1336,2),
  (1208926972572417665269773,1336,2),
  (1208926972572417665269775,1336,5),
  (1208926972572452025008143,1336,1),
  (1208926972572452025008145,1336,2),
  (1208926972572452025008145,1363,1),
  (1208928125492822760488974,1174,1),
  (1208928125492822760488976,1174,2),
  (1208928125492822794043408,1174,1),
  (1208928125493922272116752,1174,1),
  (1208962713103876105437196,1120,1),
  (1208962713103876105437198,1120,1)]
def pathBFirstSlackRemainingPosPage02 : List PathBPackedTerm := [
  (1208962713103910465175566,1120,1),
  (1208962713103910465175568,1120,1),
  (1208962713139060477526030,1120,1),
  (1208962713139060477526032,1120,1),
  (1208962749132673124401166,1120,1),
  (1208962749132707484139536,1120,1),
  (1208962749167857496490000,1120,1),
  (1208963866024281200656395,1336,1),
  (1208963866024281200656397,1336,4),
  (1208963866024281200656399,1336,2),
  (1208963866024281234210829,1336,1),
  (1208963866024281234210831,1336,3),
  (1208963866024281234210833,1336,1),
  (1208963866024315560394765,1336,1),
  (1208963866024315560394767,1336,3),
  (1208963866024315593949199,1336,1),
  (1208963866024315593949201,1336,2),
  (1208963866025380712284173,1336,1),
  (1208963866025380712284175,1336,3),
  (1208963866025380712284175,1363,1),
  (1208963866025380712284177,1336,1),
  (1208963866025415072022543,1336,1),
  (1208963866025415072022545,1336,2),
  (1208963866025415072022545,1363,1),
  (1208963866059465572745229,1336,1),
  (1208963866059465606299663,1336,1),
  (1208963866060565084373007,1336,1),
  (1208963866060565084373009,1363,1),
  (1210106411236446097637388,1120,1),
  (1210106411236446097637390,1120,1),
  (1210106411236480457375758,1120,1),
  (1210106411236480457375760,1120,1),
  (1210106411270530958098444,1174,1),
  (1210106411270530958098446,1174,2),
  (1210106411270530991652878,1174,1),
  (1210106411271630469726222,1120,2),
  (1210106411271630469726222,1174,2),
  (1210106411271630469726224,1039,1),
  (1210106411271630469726224,1120,1),
  (1210106411271630469726224,1174,3)]
def pathBFirstSlackRemainingPosPage03 : List PathBPackedTerm := [
  (1210106411271630503280656,1174,1),
  (1210106411271630503280658,1174,1),
  (1210106411271664829464592,1120,1),
  (1210106412396430864941070,1174,1),
  (1210106412396430864941072,1174,2),
  (1210106412396430898495504,1174,1),
  (1210106412396430898495506,1174,1),
  (1210106412397530376568848,1174,1),
  (1210106412397530376568850,1174,1),
  (1246704751477586336415752,1822,1),
  (1246704751477586336415754,1822,6),
  (1246704751477586336415758,1822,2),
  (1246704751477586369970186,1822,1),
  (1246704751477586369970190,1822,5),
  (1246704751477620696154122,1822,1),
  (1246704751477620696154124,1822,5),
  (1246704751477620696154126,1822,5),
  (1246704751477620729708556,1822,1),
  (1246704751477620729708558,1822,4),
  (1246704751477620729708560,1822,3),
  (1246704751478685848043530,1822,2),
  (1246704751478685848043534,391,1),
  (1246704751478685848043534,1822,9),
  (1246704751478685848043534,1849,1),
  (1246704751478685848043536,1822,1),
  (1246704751478685881597964,1822,1),
  (1246704751478685881597966,1822,4),
  (1246704751478685881597968,1822,2),
  (1246704751478720207781900,1822,2),
  (1246704751478720207781902,1822,8),
  (1246704751478720207781904,391,1),
  (1246704751478720207781904,1822,5),
  (1246704751478720207781904,1849,1),
  (1246704751478720241336334,1822,1),
  (1246704751478720241336336,1822,3),
  (1246704751478720241336338,1822,1),
  (1246704751512770708504586,1822,1),
  (1246704751512770708504588,1822,5),
  (1246704751512770708504588,1903,1),
  (1246704751512770742059020,1822,1)]
def pathBFirstSlackRemainingPosPage04 : List PathBPackedTerm := [
  (1246704751512770742059022,1822,4),
  (1246704751512770742059022,1903,1),
  (1246704751512770742059024,1822,3),
  (1246704751513870220132364,1822,2),
  (1246704751513870220132366,1822,8),
  (1246704751513870220132366,1903,2),
  (1246704751513870220132368,310,1),
  (1246704751513870220132368,391,1),
  (1246704751513870220132368,1849,1),
  (1246704751513870253686798,1822,1),
  (1246704751513870253686800,1822,3),
  (1246704751513870253686800,1903,1),
  (1246704751513870253686802,1822,1),
  (1246704751513870253686802,1903,1),
  (1246704752603486243258378,1822,1),
  (1246704752603486243258380,1822,5),
  (1246704752603486276812812,1822,1),
  (1246704752603486276812814,1822,4),
  (1246704752603486276812816,1822,2),
  (1246704752603520602996748,1822,1),
  (1246704752603520602996750,1822,4),
  (1246704752603520602996752,1822,2),
  (1246704752603520636551182,1822,1),
  (1246704752603520636551184,1822,3),
  (1246704752603520636551186,1822,1),
  (1246704752604585754886156,1822,1),
  (1246704752604585754886158,1822,4),
  (1246704752604585754886160,1822,2),
  (1246704752604620114624526,1822,1),
  (1246704752604620114624528,1822,3),
  (1246704752604620114624530,1822,1),
  (1246704752638670615347212,1822,1),
  (1246704752638670615347214,1822,4),
  (1246704752638670615347214,1903,1),
  (1246704752638670648901646,1822,1),
  (1246704752638670648901648,1822,3),
  (1246704752638670648901648,1903,1),
  (1246704752639770126974990,1822,1),
  (1246704752639770126974992,1822,3),
  (1246704752639770126974992,1903,1)]
def pathBFirstSlackRemainingPosPage05 : List PathBPackedTerm := [
  (1246705904399090943262731,607,1),
  (1246705904399090943262733,607,4),
  (1246705904399090943262735,607,2),
  (1246705904399090976817165,607,1),
  (1246705904399090976817167,607,3),
  (1246705904399125303001101,607,1),
  (1246705904399125303001103,607,3),
  (1246705904399125336555535,607,1),
  (1246705904399125336555537,607,2),
  (1246705904400190454890509,607,1),
  (1246705904400190454890511,607,3),
  (1246705904400190454890511,634,1),
  (1246705904400190454890513,607,1),
  (1246705904400224814628879,607,1),
  (1246705904400224814628881,607,2),
  (1246705904400224814628881,634,1),
  (1246705904434275315351565,607,1),
  (1246705904434275315351567,607,3),
  (1246705904434275348905999,607,1),
  (1246705904435374826979343,553,1),
  (1246705904435374826979343,607,1),
  (1246705904435374826979345,553,1),
  (1246705904435374826979345,607,2),
  (1246705904435374826979345,634,1),
  (39894552047283862276931598,1120,1),
  (39894552047283896636669968,1120,1),
  (39894552047319046649020432,1120,1)]
def pathBFirstSlackRemainingPos : List PathBPackedTerm :=
  pathBFirstSlackRemainingPosPage00++pathBFirstSlackRemainingPosPage01++pathBFirstSlackRemainingPosPage02++pathBFirstSlackRemainingPosPage03++pathBFirstSlackRemainingPosPage04++pathBFirstSlackRemainingPosPage05
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate

/-- Standalone purely integer data kernel for the same degree-shifted
radix determinant algorithm. It needs no real/complex analytic imports.
The separately checked bridge identifies these computations with the
mathematically proved radix determinant, rather than assuming a native
result. -/
structure PureRadixTerm where
  powerCode : ℕ
  angleCode : ℕ
  re : ℤ
  im : ℤ
  deriving DecidableEq

abbrev PureRadixPoly := List PureRadixTerm
abbrev PureRadixMatrix (k : ℕ) := Fin k→Fin k→PureRadixPoly

def pureRadixMul (a b : PureRadixTerm) : PureRadixTerm :=
  ⟨a.powerCode+b.powerCode,a.angleCode+b.angleCode,a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩

def pureRadixScale (c : ℤ) (a : PureRadixTerm) : PureRadixTerm :=
  ⟨a.powerCode,a.angleCode,c*a.re,c*a.im⟩

def pureRadixOne : PureRadixTerm := ⟨0,0,1,0⟩

def pureRadixKey (a : PureRadixTerm) : ℕ×ℕ := (a.angleCode,a.powerCode)

def pureRadixKeyLE (a b : PureRadixTerm) : Bool :=
  if a.angleCode=b.angleCode then decide (a.powerCode≤b.powerCode) else decide (a.angleCode≤b.angleCode)

def pureRadixMergeFuel {α : Type*} (cmp : α→α→Bool) : ℕ→List α→List α→List α
  | 0,l,r=>l++r
  | _+1,[],r=>r
  | _+1,l,[]=>l
  | n+1,a::l,b::r=>if cmp a b then a::pureRadixMergeFuel cmp n l (b::r)
    else b::pureRadixMergeFuel cmp n (a::l) r

def pureRadixSortFuel {α : Type*} (cmp : α→α→Bool) : ℕ→List α→List α
  | 0,l=>l
  | n+1,l=>if l.length≤1 then l else
    pureRadixMergeFuel cmp l.length (pureRadixSortFuel cmp n (l.take (l.length/2)))
      (pureRadixSortFuel cmp n (l.drop (l.length/2)))

def pureRadixCollect : PureRadixPoly→PureRadixPoly
  | []=>[]
  | a::r=>match pureRadixCollect r with
    | []=>[a]
    | b::q=>if pureRadixKey a=pureRadixKey b then
        ⟨a.powerCode,a.angleCode,a.re+b.re,a.im+b.im⟩::q
      else a::b::q

def pureRadixNormalize (p : PureRadixPoly) : PureRadixPoly :=
  (pureRadixCollect (pureRadixSortFuel pureRadixKeyLE p.length p)).filter
    (fun a=>a.re≠0∨a.im≠0)

def pureRadixPolyMul (a b : PureRadixPoly) : PureRadixPoly :=
  a.flatMap fun p=>b.map (pureRadixMul p)

def pureRadixRowScore {k : ℕ} (A : PureRadixMatrix k) (i : Fin k) : ℕ×ℕ :=
  let e:=List.ofFn (A i)
  ((e.filter fun r=>r≠[]).length,(e.map List.length).sum)

def pureRadixPickRow {k : ℕ} (A : PureRadixMatrix (k+1)) : Fin (k+1) :=
  (List.finRange (k+1)).foldl (fun i j=>if (pureRadixRowScore A j).1<(pureRadixRowScore A i).1 ∨
    ((pureRadixRowScore A j).1=(pureRadixRowScore A i).1 ∧ (pureRadixRowScore A j).2<(pureRadixRowScore A i).2) then j else i) 0

def pureRadixExpand {k : ℕ} (A : PureRadixMatrix (k+1)) (i : Fin (k+1))
    (C : Fin (k+1)→PureRadixPoly) : PureRadixPoly :=
  pureRadixNormalize ((List.ofFn fun j : Fin (k+1)=>
    if A i j=[] then []
    else (pureRadixPolyMul (C j) (A i j)).map (pureRadixScale ((-1:ℤ)^(i.val+j.val)))).flatten)

def pureRadixSparseDet : (k : ℕ)→PureRadixMatrix k→PureRadixPoly
  | 0,_=>[pureRadixOne]
  | k+1,A=>
    let i:=pureRadixPickRow A
    pureRadixExpand A i (fun j=>if A i j=[] then [] else
      pureRadixSparseDet k (fun u v=>A (i.succAbove u) (j.succAbove v)))

def pureRadixZeroPhase (d : ℕ) : ℕ→ℕ
  | 0=>0
  | m+1=>d+32*pureRadixZeroPhase d m

def pureRadixNonconstant (m d : ℕ) (p : PureRadixPoly) : PureRadixPoly :=
  p.filter fun a=>a.angleCode≠pureRadixZeroPhase d m

def pureRadixExpandGap (m : ℕ) {k : ℕ} (A : PureRadixMatrix (k+1)) (i : Fin (k+1))
    (C : Fin (k+1)→PureRadixPoly) : PureRadixPoly :=
  pureRadixNormalize (pureRadixNonconstant m (k+1) ((List.ofFn fun j : Fin (k+1)=>
    if A i j=[] then []
    else (pureRadixPolyMul (C j) (A i j)).map (pureRadixScale ((-1:ℤ)^(i.val+j.val)))).flatten))

def pureRadixRootGapPoly (m : ℕ) {k : ℕ} (A : PureRadixMatrix (k+1)) : PureRadixPoly :=
  let i:=pureRadixPickRow A
  pureRadixExpandGap m A i (fun j=>if A i j=[] then [] else
    pureRadixSparseDet k (fun u v=>A (i.succAbove u) (j.succAbove v)))

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate

def pureRadixWordEncode : (n : ℕ)→(Fin n→ℕ)→ℕ
  | 0,_=>0
  | n+1,f=>f 0+32*pureRadixWordEncode n (fun j=>f j.succ)

def pureRadixWordDigit : ℕ→ℕ→ℕ
  | a,0=>a%32
  | a,i+1=>pureRadixWordDigit (a/32) i

def pureRadixWordDecode (n a : ℕ) : Fin n→ℕ := fun i=>pureRadixWordDigit a i.val

def pureRadixTargetAdmissible (m d q : ℕ) : Prop :=
  pureRadixWordEncode m (pureRadixWordDecode m q)=q ∧
    ∀ i,pureRadixWordDecode m q i≤2*d

instance (m d q : ℕ) : Decidable (pureRadixTargetAdmissible m d q) := by
  unfold pureRadixTargetAdmissible
  infer_instance

def pureRadixTargetExpand {k : ℕ} (q : ℕ) (A : PureRadixMatrix (k+1))
    (i : Fin (k+1)) (C : Fin (k+1)→ℕ→PureRadixPoly) : PureRadixPoly :=
  pureRadixNormalize ((List.ofFn fun j : Fin (k+1)=>
    (A i j).flatMap (fun a=>if a.angleCode≤q then
      ((C j (q-a.angleCode)).map (fun b=>pureRadixScale ((-1:ℤ)^(i.val+j.val)) (pureRadixMul b a)))
      else [])).flatten)

def pureRadixSparseDetAtPruned (m : ℕ) : (k : ℕ)→ℕ→PureRadixMatrix k→PureRadixPoly
  | 0,q,_=>if q=0 then [pureRadixOne] else []
  | k+1,q,A=>
    if pureRadixTargetAdmissible m (k+1) q then
      let i:=pureRadixPickRow A
      pureRadixTargetExpand q A i (fun j r=>pureRadixSparseDetAtPruned m k r (fun u v=>A (i.succAbove u) (j.succAbove v)))
    else []

def purePhaseCollect : List ℕ→List ℕ
  | []=>[]
  | a::r=>match purePhaseCollect r with
    | []=>[a]
    | b::q=>if a=b then b::q else a::b::q

def purePhaseNormalize (p : List ℕ) : List ℕ :=
  purePhaseCollect (pureRadixSortFuel (fun a b=>decide (a≤b)) p.length p)

def pureRadixPhaseExpand {k : ℕ} (A : PureRadixMatrix (k+1)) (i : Fin (k+1)) (C : Fin (k+1)→List ℕ) : List ℕ :=
  purePhaseNormalize ((List.ofFn fun j : Fin (k+1)=>
    if A i j=[] then [] else (C j).flatMap (fun q=>(A i j).map (fun a=>q+a.angleCode))).flatten)

def pureRadixPhaseCandidates : (k : ℕ)→PureRadixMatrix k→List ℕ
  | 0,_=>[0]
  | k+1,A=>
    let i:=pureRadixPickRow A
    pureRadixPhaseExpand A i (fun j=>if A i j=[] then [] else
      pureRadixPhaseCandidates k (fun u v=>A (i.succAbove u) (j.succAbove v)))

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate

lemma pureRadixMerge_perm {α : Type*} (cmp : α→α→Bool) (n : ℕ) (l r : List α) :
    (pureRadixMergeFuel cmp n l r).Perm (l++r) := by
  induction n generalizing l r with
  | zero=>rfl
  | succ n ih=>
    cases l with
    | nil=>simp [pureRadixMergeFuel]
    | cons a l=>
      cases r with
      | nil=>simp [pureRadixMergeFuel]
      | cons b r=>
        by_cases h : cmp a b
        · simp only [pureRadixMergeFuel,h,if_pos,List.cons_append]
          exact (ih l (b::r)).cons a
        · simp only [pureRadixMergeFuel,h,if_neg,List.cons_append]
          exact ((ih (a::l) r).cons b).trans List.perm_middle.symm

lemma pureRadixSort_perm {α : Type*} (cmp : α→α→Bool) (n : ℕ) (l : List α) :
    (pureRadixSortFuel cmp n l).Perm l := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>
    by_cases h : l.length≤1
    · simp [pureRadixSortFuel,h]
    · rw [pureRadixSortFuel,if_neg h]
      exact (pureRadixMerge_perm cmp _ _ _).trans (((ih _).append (ih _)).trans (by rw [List.take_append_drop]))

lemma purePhaseCollect_mem (x : ℕ) (p : List ℕ) : x∈purePhaseCollect p↔x∈p := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    simp only [purePhaseCollect]
    cases hp : purePhaseCollect p with
    | nil=>
      rw [hp] at ih
      simp only [List.not_mem_nil,List.mem_cons] at ih ⊢
      tauto
    | cons b q=>
      rw [hp] at ih
      by_cases h : a=b
      · subst b
        simp only [if_true,List.mem_cons] at ih ⊢
        tauto
      · simp only [if_neg h,List.mem_cons] at ih ⊢
        tauto

lemma purePhaseNormalize_mem (x : ℕ) (p : List ℕ) : x∈purePhaseNormalize p↔x∈p := by
  rw [purePhaseNormalize,purePhaseCollect_mem]
  exact (pureRadixSort_perm _ _ _).mem_iff

lemma pureRadixCollect_phase_mem (p : PureRadixPoly) (a : PureRadixTerm)
    (h : a∈pureRadixCollect p) : a.angleCode∈p.map PureRadixTerm.angleCode := by
  induction p with
  | nil=>simpa [pureRadixCollect] using h
  | cons b p ih=>
    simp only [pureRadixCollect] at h
    cases hp : pureRadixCollect p with
    | nil=>
      rw [hp] at h
      simp only [List.mem_singleton] at h
      subst a
      simp
    | cons c q=>
      rw [hp] at ih h
      change a∈(if pureRadixKey b=pureRadixKey c then
        ⟨b.powerCode,b.angleCode,b.re+c.re,b.im+c.im⟩::q else b::c::q) at h
      by_cases K : pureRadixKey b=pureRadixKey c
      · rw [if_pos K] at h
        rcases List.mem_cons.mp h with rfl|h
        · simp
        · exact List.mem_cons_of_mem _ (ih (List.mem_cons_of_mem _ h))
      · rw [if_neg K] at h
        rcases List.mem_cons.mp h with rfl|h
        · simp
        · exact List.mem_cons_of_mem _ (ih h)

lemma pureRadixNormalize_phase_mem (p : PureRadixPoly) (a : PureRadixTerm)
    (h : a∈pureRadixNormalize p) : a.angleCode∈p.map PureRadixTerm.angleCode := by
  unfold pureRadixNormalize at h
  have H := pureRadixCollect_phase_mem _ a (List.mem_filter.mp h).1
  exact ((pureRadixSort_perm pureRadixKeyLE p.length p).map PureRadixTerm.angleCode).mem_iff.mp H

/-- Target recursion creates terms at only the requested exact phase;
if any is present, the coefficient-independent support contains it.
Both facts are proved by induction over actual row/column minors. -/
theorem pureRadixTarget_admits_support (m k q : ℕ) (A : PureRadixMatrix k) :
    (∀ a∈pureRadixSparseDetAtPruned m k q A,a.angleCode=q) ∧
    (pureRadixSparseDetAtPruned m k q A≠[]→q∈pureRadixPhaseCandidates k A) := by
  induction k generalizing q with
  | zero=>
    by_cases h : q=0
    · subst q
      simp [pureRadixSparseDetAtPruned,pureRadixPhaseCandidates,pureRadixOne]
    · simp [pureRadixSparseDetAtPruned,pureRadixPhaseCandidates,h]
  | succ k ih=>
    by_cases h : pureRadixTargetAdmissible m (k+1) q
    · let i:=pureRadixPickRow A
      let F : Fin (k+1)→ℕ→PureRadixPoly :=
        fun j r=>pureRadixSparseDetAtPruned m k r (fun u v=>A (i.succAbove u) (j.succAbove v))
      let C : Fin (k+1)→List ℕ := fun j=>if A i j=[] then [] else
        pureRadixPhaseCandidates k (fun u v=>A (i.succAbove u) (j.succAbove v))
      simp only [pureRadixSparseDetAtPruned,if_pos h,pureRadixPhaseCandidates]
      change (∀ a∈pureRadixTargetExpand q A i F,a.angleCode=q) ∧
        (pureRadixTargetExpand q A i F≠[]→q∈pureRadixPhaseExpand A i C)
      have H (t : PureRadixTerm) (ht : t∈pureRadixTargetExpand q A i F) :
          t.angleCode=q ∧ q∈pureRadixPhaseExpand A i C := by
        have E := pureRadixNormalize_phase_mem _ t ht
        obtain ⟨b,hb,hbq⟩:=List.mem_map.mp E
        obtain ⟨p,hp,hb⟩:=List.mem_flatten.mp hb
        obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hp
        obtain ⟨a,ha,hb⟩:=List.mem_flatMap.mp hb
        by_cases Hq : a.angleCode≤q
        · rw [if_pos Hq] at hb
          obtain ⟨c,hc,he⟩:=List.mem_map.mp hb
          subst b
          have I:=ih (q-a.angleCode) (fun u v=>A (i.succAbove u) (j.succAbove v))
          have B : c.angleCode=q-a.angleCode := I.1 c hc
          have J : F j (q-a.angleCode)≠[] := by intro J;rw [J] at hc;cases hc
          have K:=I.2 J
          have Aj : A i j≠[] := by intro Aj;rw [Aj] at ha;cases ha
          change c.angleCode+a.angleCode=t.angleCode at hbq
          refine ⟨by omega,?_⟩
          rw [pureRadixPhaseExpand,purePhaseNormalize_mem]
          apply List.mem_flatten.mpr
          refine ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩
          rw [if_neg Aj]
          apply List.mem_flatMap.mpr
          refine ⟨q-a.angleCode,?_,?_⟩
          · dsimp only [C]
            rw [if_neg Aj]
            exact K
          · apply List.mem_map.mpr
            exact ⟨a,ha,by omega⟩
        · simp [Hq] at hb
      refine ⟨fun t ht=>(H t ht).1,?_⟩
      intro N
      have E : ∃ t,t∈pureRadixTargetExpand q A i F := by
        cases hp : pureRadixTargetExpand q A i F with
        | nil=>exact False.elim (N hp)
        | cons a r=>exact ⟨a,by simp [hp]⟩
      obtain ⟨t,ht⟩:=E
      exact (H t ht).2
    · simp [pureRadixSparseDetAtPruned,h]

/-- Further target pruning uses proven complete actual cofactor
support. A missing phase is rejected before doing any coefficients. -/
def pureRadixSparseDetAtSupported (m : ℕ) : (k : ℕ)→ℕ→PureRadixMatrix k→PureRadixPoly
  | 0,q,_=>if q=0 then [pureRadixOne] else []
  | k+1,q,A=>
    if q∈pureRadixPhaseCandidates (k+1) A then
      if pureRadixTargetAdmissible m (k+1) q then
        let i:=pureRadixPickRow A
        pureRadixTargetExpand q A i (fun j r=>pureRadixSparseDetAtSupported m k r (fun u v=>A (i.succAbove u) (j.succAbove v)))
      else []
    else []

theorem pureRadixSparseDetAtSupported_exact (m k q : ℕ) (A : PureRadixMatrix k) :
    pureRadixSparseDetAtSupported m k q A=pureRadixSparseDetAtPruned m k q A := by
  induction k generalizing q with
  | zero=>rfl
  | succ k ih=>
    by_cases H : q∈pureRadixPhaseCandidates (k+1) A
    · by_cases h : pureRadixTargetAdmissible m (k+1) q
      · simp only [pureRadixSparseDetAtSupported,pureRadixSparseDetAtPruned,if_pos H,if_pos h]
        congr 1
        funext j r
        exact ih r _
      · simp [pureRadixSparseDetAtSupported,pureRadixSparseDetAtPruned,H,h]
    · rw [pureRadixSparseDetAtSupported,if_neg H]
      symm
      by_contra N
      exact H ((pureRadixTarget_admits_support m (k+1) q A).2 N)

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate

/-- Literal coefficient-independent cofactor memo node for a fixed
physical twelve-row matrix. Child indices, row/column deletion and
the local phase support arithmetic are all checked. -/
structure PurePhaseMemoNode where
  rows : List (Fin 12)
  cols : List (Fin 12)
  support : List ℕ
  children : List ℕ
  deriving Inhabited

def pureMemoGet (T : Array PurePhaseMemoNode) (i : ℕ) : PurePhaseMemoNode := T.getD i default

def pureMemoMinor (A : PureRadixMatrix 12) (k : ℕ) (rows cols : List (Fin 12)) : PureRadixMatrix k :=
  fun i j=>A (rows.getD i.val 0) (cols.getD j.val 0)

def pureMemoDelete (k : ℕ) (rows : List (Fin 12)) (i : Fin (k+1)) : List (Fin 12) :=
  List.ofFn (fun j : Fin k=>rows.getD (i.succAbove j).val 0)

lemma pureMemoDelete_length (k : ℕ) (rows : List (Fin 12)) (i : Fin (k+1)) :
    (pureMemoDelete k rows i).length=k := by simp [pureMemoDelete]

lemma pureMemoDelete_getD (k : ℕ) (rows : List (Fin 12)) (i : Fin (k+1)) (j : Fin k) :
    (pureMemoDelete k rows i).getD j.val 0=rows.getD (i.succAbove j).val 0 := by
  unfold pureMemoDelete
  have H : j.val<(List.ofFn (fun u : Fin k=>rows.getD (i.succAbove u).val 0)).length := by simpa using j.isLt
  rw [List.getD_eq_getElem _ _ H,List.getElem_ofFn]

lemma pureMemoMinor_delete (A : PureRadixMatrix 12) (k : ℕ) (rows cols : List (Fin 12)) (i j : Fin (k+1)) :
    pureMemoMinor A k (pureMemoDelete k rows i) (pureMemoDelete k cols j)=
      (fun u v=>pureMemoMinor A (k+1) rows cols (i.succAbove u) (j.succAbove v)) := by
  funext u v
  simp only [pureMemoMinor,pureMemoDelete_getD]

def pureMemoNodeCorrect (A : PureRadixMatrix 12) (T : Array PurePhaseMemoNode) (idx : ℕ) : Prop :=
  let N:=pureMemoGet T idx
  match N.rows.length with
  | 0=>N.support=[0]
  | k+1=>
    let M:=pureMemoMinor A (k+1) N.rows N.cols
    let i:=pureRadixPickRow M
    (∀ j : Fin (k+1),M i j≠[]→
      let c:=N.children.getD j.val 0
      c<T.size ∧ (pureMemoGet T c).rows=pureMemoDelete k N.rows i ∧
        (pureMemoGet T c).cols=pureMemoDelete k N.cols j) ∧
    N.support=pureRadixPhaseExpand M i (fun j=>if M i j=[] then [] else (pureMemoGet T (N.children.getD j.val 0)).support)

def pureMemoNodeCheck (A : PureRadixMatrix 12) (T : Array PurePhaseMemoNode) (idx : ℕ) : Bool :=
  let N:=pureMemoGet T idx
  match N.rows.length with
  | 0=>decide (N.support=[0])
  | k+1=>
    let M:=pureMemoMinor A (k+1) N.rows N.cols
    let i:=pureRadixPickRow M
    decide ((∀ j : Fin (k+1),M i j≠[]→
      let c:=N.children.getD j.val 0
      c<T.size ∧ (pureMemoGet T c).rows=pureMemoDelete k N.rows i ∧
        (pureMemoGet T c).cols=pureMemoDelete k N.cols j) ∧
    N.support=pureRadixPhaseExpand M i (fun j=>if M i j=[] then [] else (pureMemoGet T (N.children.getD j.val 0)).support))

lemma pureMemoNodeCheck_sound (A : PureRadixMatrix 12) (T : Array PurePhaseMemoNode) (idx : ℕ)
    (h : pureMemoNodeCheck A T idx=true) : pureMemoNodeCorrect A T idx := by
  unfold pureMemoNodeCheck at h
  unfold pureMemoNodeCorrect
  dsimp only at h ⊢
  cases H : (pureMemoGet T idx).rows.length <;> simp only [H] at h ⊢ <;> exact of_decide_eq_true h

/-- Exact support of every memo node follows by strict matrix degree
induction from the complete literal local checks. It is not assumed
that an arbitrary proposed support table is correct. -/
theorem pureMemoNodeSound (A : PureRadixMatrix 12) (T : Array PurePhaseMemoNode)
    (h : ∀ idx,idx<T.size→pureMemoNodeCorrect A T idx)
    (k idx : ℕ) (hi : idx<T.size) (hk : (pureMemoGet T idx).rows.length=k) :
    pureRadixPhaseCandidates k (pureMemoMinor A k (pureMemoGet T idx).rows (pureMemoGet T idx).cols)=
      (pureMemoGet T idx).support := by
  induction k using Nat.strong_induction_on generalizing idx with
  | _ k ih=>
    have H:=h idx hi
    let N:=pureMemoGet T idx
    cases k with
    | zero=>
      unfold pureMemoNodeCorrect at H
      dsimp only at H
      rw [hk] at H
      exact H.symm
    | succ k=>
      let M:=pureMemoMinor A (k+1) N.rows N.cols
      let i:=pureRadixPickRow M
      unfold pureMemoNodeCorrect at H
      dsimp only at H
      rw [hk] at H
      change ((∀ j : Fin (k+1),M i j≠[]→
        let c:=N.children.getD j.val 0
        c<T.size ∧ (pureMemoGet T c).rows=pureMemoDelete k N.rows i ∧
          (pureMemoGet T c).cols=pureMemoDelete k N.cols j) ∧
        N.support=pureRadixPhaseExpand M i (fun j=>if M i j=[] then [] else (pureMemoGet T (N.children.getD j.val 0)).support)) at H
      have E :
          (fun j : Fin (k+1)=>if M i j=[] then [] else pureRadixPhaseCandidates k (fun u v=>M (i.succAbove u) (j.succAbove v)))=
          (fun j : Fin (k+1)=>if M i j=[] then [] else (pureMemoGet T (N.children.getD j.val 0)).support) := by
        funext j
        by_cases HJ : M i j=[]
        · simp [HJ]
        · simp only [if_neg HJ]
          let c:=N.children.getD j.val 0
          have HC:=H.1 j HJ
          have hlen : (pureMemoGet T c).rows.length=k := by rw [HC.2.1,pureMemoDelete_length]
          have I:=ih k (by omega) c HC.1 hlen
          rw [HC.2.1,HC.2.2,pureMemoMinor_delete] at I
          exact I
      change pureRadixPhaseCandidates (k+1) M=N.support
      unfold pureRadixPhaseCandidates
      dsimp only
      rw [E,←H.2]

/-- Memoized target computation reads previously certified whole phase
support and uses the exact physical cofactor row/column data. -/
def pureMemoTarget (A : PureRadixMatrix 12) (T : Array PurePhaseMemoNode) (m : ℕ) : (k : ℕ)→ℕ→ℕ→PureRadixPoly
  | 0,_,q=>if q=0 then [pureRadixOne] else []
  | k+1,idx,q=>
    let N:=pureMemoGet T idx
    if q∈N.support then
      if pureRadixTargetAdmissible m (k+1) q then
        let M:=pureMemoMinor A (k+1) N.rows N.cols
        let i:=pureRadixPickRow M
        pureRadixTargetExpand q M i (fun j r=>pureMemoTarget A T m k (N.children.getD j.val 0) r)
      else []
    else []

/-- A target expands only over actual nonempty entries and only the
specific complementary target needed by that physical monomial. -/
lemma pureRadixTargetExpand_congr {k : ℕ} (q : ℕ) (M : PureRadixMatrix (k+1)) (i : Fin (k+1))
    (C D : Fin (k+1)→ℕ→PureRadixPoly)
    (h : ∀ j a,a∈M i j→a.angleCode≤q→C j (q-a.angleCode)=D j (q-a.angleCode)) :
    pureRadixTargetExpand q M i C=pureRadixTargetExpand q M i D := by
  unfold pureRadixTargetExpand
  congr 2
  congr 1
  funext j
  apply List.flatMap_congr
  intro a ha
  by_cases H : a.angleCode≤q
  · rw [if_pos H,if_pos H,h j a ha H]
  · simp [H]

theorem pureMemoTarget_exact (A : PureRadixMatrix 12) (T : Array PurePhaseMemoNode)
    (h : ∀ idx,idx<T.size→pureMemoNodeCorrect A T idx)
    (m k idx q : ℕ) (hi : idx<T.size) (hk : (pureMemoGet T idx).rows.length=k) :
    pureMemoTarget A T m k idx q=
      pureRadixSparseDetAtSupported m k q (pureMemoMinor A k (pureMemoGet T idx).rows (pureMemoGet T idx).cols) := by
  induction k using Nat.strong_induction_on generalizing idx q with
  | _ k ih=>
    have H:=h idx hi
    let N:=pureMemoGet T idx
    cases k with
    | zero=>rfl
    | succ k=>
      let M:=pureMemoMinor A (k+1) N.rows N.cols
      let i:=pureRadixPickRow M
      have HS:=pureMemoNodeSound A T h (k+1) idx hi hk
      unfold pureMemoNodeCorrect at H
      dsimp only at H
      rw [hk] at H
      change ((∀ j : Fin (k+1),M i j≠[]→
        let c:=N.children.getD j.val 0
        c<T.size ∧ (pureMemoGet T c).rows=pureMemoDelete k N.rows i ∧
          (pureMemoGet T c).cols=pureMemoDelete k N.cols j) ∧
        N.support=pureRadixPhaseExpand M i (fun j=>if M i j=[] then [] else (pureMemoGet T (N.children.getD j.val 0)).support)) at H
      change pureMemoTarget A T m (k+1) idx q=pureRadixSparseDetAtSupported m (k+1) q M
      change pureRadixPhaseCandidates (k+1) M=N.support at HS
      unfold pureMemoTarget pureRadixSparseDetAtSupported
      dsimp only
      rw [HS]
      by_cases HQ : q∈N.support
      · rw [if_pos HQ,if_pos HQ]
        by_cases Hq : pureRadixTargetAdmissible m (k+1) q
        · rw [if_pos Hq,if_pos Hq]
          apply pureRadixTargetExpand_congr
          intro j a ha haq
          change a∈M i j at ha
          have HJ : M i j≠[] := by intro HJ;rw [HJ] at ha;cases ha
          let c:=N.children.getD j.val 0
          have HC:=H.1 j HJ
          have hlen : (pureMemoGet T c).rows.length=k := by rw [HC.2.1,pureMemoDelete_length]
          have I:=ih k (by omega) c (q-a.angleCode) HC.1 hlen
          rw [HC.2.1,HC.2.2,pureMemoMinor_delete] at I
          exact I
        · rw [if_neg Hq,if_neg Hq]
      · rw [if_neg HQ,if_neg HQ]

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
structure PureFullMemoNode where
  rows : List (Fin 12)
  cols : List (Fin 12)
  value : PureRadixPoly
  children : List ℕ
  direct : Bool
  deriving Inhabited

def pureFullMemoNodeCorrect (A : PureRadixMatrix 12) (T : ℕ→PureFullMemoNode) (count idx : ℕ) : Prop :=
  let N:=T idx
  if N.direct then N.value=pureRadixSparseDet N.rows.length (pureMemoMinor A N.rows.length N.rows N.cols)
  else match N.rows.length with
  | 0=>N.value=[pureRadixOne]
  | k+1=>
    let M:=pureMemoMinor A (k+1) N.rows N.cols
    let i:=pureRadixPickRow M
    (∀ j : Fin (k+1),M i j≠[]→
      let c:=N.children.getD j.val 0
      c<count ∧ (T c).rows=pureMemoDelete k N.rows i ∧
        (T c).cols=pureMemoDelete k N.cols j) ∧
    N.value=pureRadixExpand M i (fun j=>if M i j=[] then [] else (T (N.children.getD j.val 0)).value)

def pureFullMemoNodeCheck (A : PureRadixMatrix 12) (T : ℕ→PureFullMemoNode) (count idx : ℕ) : Bool :=
  let N:=T idx
  if N.direct then decide (N.value=pureRadixSparseDet N.rows.length (pureMemoMinor A N.rows.length N.rows N.cols))
  else match N.rows.length with
  | 0=>decide (N.value=[pureRadixOne])
  | k+1=>
    let M:=pureMemoMinor A (k+1) N.rows N.cols
    let i:=pureRadixPickRow M
    decide ((∀ j : Fin (k+1),M i j≠[]→
      let c:=N.children.getD j.val 0
      c<count ∧ (T c).rows=pureMemoDelete k N.rows i ∧
        (T c).cols=pureMemoDelete k N.cols j) ∧
    N.value=pureRadixExpand M i (fun j=>if M i j=[] then [] else (T (N.children.getD j.val 0)).value))

lemma pureFullMemoNodeCheck_sound (A : PureRadixMatrix 12) (T : ℕ→PureFullMemoNode) (count idx : ℕ)
    (h : pureFullMemoNodeCheck A T count idx=true) : pureFullMemoNodeCorrect A T count idx := by
  unfold pureFullMemoNodeCheck at h
  unfold pureFullMemoNodeCorrect
  dsimp only at h ⊢
  by_cases Hd : (T idx).direct
  · simp only [Hd,if_true] at h ⊢
    exact of_decide_eq_true h
  · simp only [Hd,if_false] at h ⊢
    cases H : (T idx).rows.length <;> simp only [H] at h ⊢ <;> exact of_decide_eq_true h

/-- Exact whole coefficients of every node follow from independently
checked direct leaves and literal local cofactor recurrences. -/
theorem pureFullMemoNodeSound (A : PureRadixMatrix 12) (T : ℕ→PureFullMemoNode) (count : ℕ)
    (h : ∀ idx,idx<count→pureFullMemoNodeCorrect A T count idx)
    (k idx : ℕ) (hi : idx<count) (hk : (T idx).rows.length=k) :
    pureRadixSparseDet k (pureMemoMinor A k (T idx).rows (T idx).cols)=
      (T idx).value := by
  induction k using Nat.strong_induction_on generalizing idx with
  | _ k ih=>
    have H:=h idx hi
    let N:=T idx
    unfold pureFullMemoNodeCorrect at H
    dsimp only at H
    by_cases Hd : N.direct
    · change (T idx).direct=true at Hd
      simp only [Hd,if_true] at H
      subst k
      exact H.symm
    · change ¬(T idx).direct=true at Hd
      simp only [Hd,if_false] at H
      rw [hk] at H
      cases k with
      | zero=>exact H.symm
      | succ k=>
        let M:=pureMemoMinor A (k+1) N.rows N.cols
        let i:=pureRadixPickRow M
        change ((∀ j : Fin (k+1),M i j≠[]→
          let c:=N.children.getD j.val 0
          c<count ∧ (T c).rows=pureMemoDelete k N.rows i ∧
            (T c).cols=pureMemoDelete k N.cols j) ∧
          N.value=pureRadixExpand M i (fun j=>if M i j=[] then [] else (T (N.children.getD j.val 0)).value)) at H
        have E :
            (fun j : Fin (k+1)=>if M i j=[] then [] else pureRadixSparseDet k (fun u v=>M (i.succAbove u) (j.succAbove v)))=
            (fun j : Fin (k+1)=>if M i j=[] then [] else (T (N.children.getD j.val 0)).value) := by
          funext j
          by_cases HJ : M i j=[]
          · simp [HJ]
          · simp only [if_neg HJ]
            let c:=N.children.getD j.val 0
            have HC:=H.1 j HJ
            have hlen : (T c).rows.length=k := by rw [HC.2.1,pureMemoDelete_length]
            have I:=ih k (by omega) c HC.1 hlen
            rw [HC.2.1,HC.2.2,pureMemoMinor_delete] at I
            exact I
        change pureRadixSparseDet (k+1) M=N.value
        unfold pureRadixSparseDet
        dsimp only
        rw [E,←H.2]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathBFirstSlackPureMemoNode00 : PureFullMemoNode := ⟨[2, 4, 8, 10, 11],[3, 4, 8, 9, 10],[⟨37778931898141533798406,4467102885,1,0⟩,
  ⟨1152956688978935815,5507290277,(-1),0⟩,
  ⟨1152921504606846979,5508338853,(-1),0⟩,
  ⟨1152921504606846981,5508338853,(-1),0⟩,
  ⟨1152921538966585349,5508338853,(-1),0⟩,
  ⟨1152921538966585351,5508338853,(-1),0⟩,
  ⟨1152956688978935813,5508338853,(-2),0⟩,
  ⟨1152956688978935815,5508338853,(-1),0⟩,
  ⟨1152956723338674183,5508338853,(-1),0⟩,
  ⟨38046409652025950213,5508338853,(-1),0⟩,
  ⟨38046409686385688583,5508338853,(-1),0⟩,
  ⟨38046444836398039047,5508338853,(-1),0⟩,
  ⟨35184372088838,5540844709,(-1),0⟩],[0, 0, 0, 0, 0],true⟩
def pathBFirstSlackPureMemoNode01 : PureFullMemoNode := ⟨[2, 4, 8, 10, 11],[3, 4, 8, 10, 11],[⟨37778931898141533798407,4467102885,0,1⟩,
  ⟨37778931862957161709573,4468151461,0,1⟩,
  ⟨37778931862991521447943,4468151461,0,1⟩,
  ⟨37778931898141533798407,4468151461,0,1⟩,
  ⟨35184372088837,5540844709,0,1⟩,
  ⟨36063981391052807,5540844709,0,1⟩,
  ⟨1180591655901783392263,5540844709,0,1⟩,
  ⟨1,5541893285,0,1⟩,
  ⟨3,5541893285,0,2⟩,
  ⟨34359738371,5541893285,0,1⟩,
  ⟨34359738373,5541893285,0,2⟩,
  ⟨35184372088835,5541893285,0,2⟩,
  ⟨35184372088837,5541893285,0,3⟩,
  ⟨35218731827205,5541893285,0,1⟩,
  ⟨35218731827207,5541893285,0,1⟩,
  ⟨36028797018963971,5541893285,0,1⟩,
  ⟨36028797018963973,5541893285,0,1⟩,
  ⟨36028831378702341,5541893285,0,1⟩,
  ⟨36028831378702343,5541893285,0,1⟩,
  ⟨36063981391052805,5541893285,0,2⟩,
  ⟨36063981391052807,5541893285,0,1⟩,
  ⟨36064015750791175,5541893285,0,1⟩,
  ⟨36893488147419103235,5541893285,0,1⟩,
  ⟨36893488147419103237,5541893285,0,1⟩,
  ⟨36893488181778841605,5541893285,0,1⟩,
  ⟨36893488181778841607,5541893285,0,1⟩,
  ⟨36893523331791192069,5541893285,0,1⟩,
  ⟨36893523331791192071,5541893285,0,1⟩,
  ⟨36929516944438067205,5541893285,0,1⟩,
  ⟨36929516978797805575,5541893285,0,1⟩,
  ⟨36929552128810156039,5541893285,0,1⟩,
  ⟨1180591620717411303427,5541893285,0,1⟩,
  ⟨1180591620717411303429,5541893285,0,1⟩,
  ⟨1180591620751771041797,5541893285,0,1⟩,
  ⟨1180591620751771041799,5541893285,0,1⟩,
  ⟨1180591655901783392261,5541893285,0,2⟩,
  ⟨1180591655901783392263,5541893285,0,1⟩,
  ⟨1180591655936143130631,5541893285,0,1⟩,
  ⟨1217485108864830406661,5541893285,0,1⟩,
  ⟨1217485108899190145031,5541893285,0,1⟩,
  ⟨1217485144049202495495,5541893285,0,1⟩,
  ⟨75557863725914323419141,5541893285,0,(-1)⟩,
  ⟨75557863725948683157511,5541893285,0,(-1)⟩,
  ⟨75557863761098695507975,5541893285,0,(-1)⟩,
  ⟨37778931862957161709573,6615635109,0,1⟩,
  ⟨37778931862991521447943,6615635109,0,1⟩,
  ⟨37778931898141533798407,6615635109,0,1⟩],[0, 0, 0, 0, 0],true⟩
def pathBFirstSlackPureMemoNode02 : PureFullMemoNode := ⟨[2, 4, 9, 10, 11],[2, 3, 4, 9, 11],[⟨1152921504606846982,5508338853,0,(-1)⟩,
  ⟨3,5541893285,0,(-1)⟩,
  ⟨1099511627781,5541893285,0,(-1)⟩,
  ⟨1125899906842629,5541893285,0,(-1)⟩,
  ⟨36028797018963973,5541893285,0,(-1)⟩,
  ⟨36029896530591751,5541893285,0,(-1)⟩,
  ⟨37154696925806599,5541893285,0,(-1)⟩,
  ⟨2305843009213693959,5541893285,0,(-1)⟩,
  ⟨1180591620717411303429,5541893285,0,(-1)⟩,
  ⟨1180591621816922931207,5541893285,0,(-1)⟩,
  ⟨1180592746617318146055,5541893285,0,(-1)⟩,
  ⟨37780084784461768556550,6582080677,0,1⟩,
  ⟨37778931862957161709573,6615635109,0,(-1)⟩,
  ⟨37778931864056673337351,6615635109,0,(-1)⟩,
  ⟨37778932988857068552199,6615635109,0,(-1)⟩],[0, 0, 0, 0, 0],true⟩
def pathBFirstSlackPureMemoNode03 : PureFullMemoNode := ⟨[2, 4, 9, 10, 11],[2, 4, 7, 10, 11],[⟨37778931864056673337350,4468118693,1,0⟩,
  ⟨1099511627778,5541860517,1,0⟩,
  ⟨1099511627780,5541860517,3,0⟩,
  ⟨36283883716612,5541860517,1,0⟩,
  ⟨36283883716614,5541860517,2,0⟩,
  ⟨36029896530591748,5541860517,1,0⟩,
  ⟨36029896530591750,5541860517,2,0⟩,
  ⟨36065080902680582,5541860517,1,0⟩,
  ⟨36065080902680584,5541860517,1,0⟩,
  ⟨36893489246930731012,5541860517,1,0⟩,
  ⟨36893489246930731014,5541860517,2,0⟩,
  ⟨36929518043949694982,5541860517,1,0⟩,
  ⟨36929518043949694984,5541860517,1,0⟩,
  ⟨1180591621816922931204,5541860517,1,0⟩,
  ⟨1180591621816922931206,5541860517,2,0⟩,
  ⟨1180591657001295020038,5541860517,1,0⟩,
  ⟨1180591657001295020040,5541860517,1,0⟩,
  ⟨1217485109964342034438,5541860517,1,0⟩,
  ⟨1217485109964342034440,5541860517,1,0⟩,
  ⟨75557863727013835046918,5541860517,(-1),0⟩,
  ⟨75557863727013835046920,5541860517,(-1),0⟩,
  ⟨37778931864056673337350,6615602341,1,0⟩],[0, 0, 0, 0, 0],true⟩
def pathBFirstSlackPureMemoNode04 : PureFullMemoNode := ⟨[2, 4, 9, 10, 11],[2, 4, 8, 9, 11],[⟨1152956688978935815,5507290277,(-1),0⟩,
  ⟨35184372088834,5540844709,(-1),0⟩,
  ⟨35184372088836,5540844709,(-3),0⟩,
  ⟨35184372088838,5540844709,(-1),0⟩,
  ⟨36283883716612,5540844709,(-1),0⟩,
  ⟨36283883716614,5540844709,(-2),0⟩,
  ⟨1161084278931460,5540844709,(-1),0⟩,
  ⟨1161084278931462,5540844709,(-2),0⟩,
  ⟨36063981391052804,5540844709,(-1),0⟩,
  ⟨36063981391052806,5540844709,(-2),0⟩,
  ⟨36065080902680582,5540844709,(-1),0⟩,
  ⟨36065080902680584,5540844709,(-1),0⟩,
  ⟨37189881297895430,5540844709,(-1),0⟩,
  ⟨37189881297895432,5540844709,(-1),0⟩,
  ⟨2305878193585782790,5540844709,(-1),0⟩,
  ⟨2305878193585782792,5540844709,(-1),0⟩,
  ⟨1180591655901783392260,5540844709,(-1),0⟩,
  ⟨1180591655901783392262,5540844709,(-2),0⟩,
  ⟨1180591657001295020038,5540844709,(-1),0⟩,
  ⟨1180591657001295020040,5540844709,(-1),0⟩,
  ⟨1180592781801690234886,5540844709,(-1),0⟩,
  ⟨1180592781801690234888,5540844709,(-1),0⟩,
  ⟨1152956688978935815,5574399141,(-1),0⟩],[0, 0, 0, 0, 0],true⟩
def pathBFirstSlackPureMemoNode05 : PureFullMemoNode := ⟨[2, 4, 9, 10, 11],[2, 4, 9, 10, 11],[⟨37778931862957161709572,4468151461,1,0⟩,
  ⟨37778931862957161709574,4468151461,1,0⟩,
  ⟨37778931864056673337350,4468151461,1,0⟩,
  ⟨37778932988857068552198,4468151461,1,0⟩,
  ⟨37780084784461768556551,4501705893,1,0⟩,
  ⟨1152921504606846981,5508338853,1,0⟩,
  ⟨1152956688978935815,5508338853,1,0⟩,
  ⟨38046409652025950215,5508338853,1,0⟩,
  ⟨0,5541893285,1,0⟩,
  ⟨2,5541893285,4,0⟩,
  ⟨4,5541893285,2,0⟩,
  ⟨1099511627778,5541893285,1,0⟩,
  ⟨1099511627780,5541893285,3,0⟩,
  ⟨35184372088834,5541893285,1,0⟩,
  ⟨35184372088836,5541893285,3,0⟩,
  ⟨35184372088838,5541893285,1,0⟩,
  ⟨36283883716612,5541893285,1,0⟩,
  ⟨36283883716614,5541893285,2,0⟩,
  ⟨1125899906842626,5541893285,1,0⟩,
  ⟨1125899906842628,5541893285,3,0⟩,
  ⟨1161084278931460,5541893285,1,0⟩,
  ⟨1161084278931462,5541893285,2,0⟩,
  ⟨36028797018963970,5541893285,1,0⟩,
  ⟨36028797018963972,5541893285,3,0⟩,
  ⟨36028797018963974,5541893285,1,0⟩,
  ⟨36029896530591748,5541893285,1,0⟩,
  ⟨36029896530591750,5541893285,2,0⟩,
  ⟨36063981391052804,5541893285,1,0⟩,
  ⟨36063981391052806,5541893285,2,0⟩,
  ⟨36065080902680582,5541893285,1,0⟩,
  ⟨36065080902680584,5541893285,1,0⟩,
  ⟨37154696925806596,5541893285,1,0⟩,
  ⟨37154696925806598,5541893285,2,0⟩,
  ⟨37189881297895430,5541893285,1,0⟩,
  ⟨37189881297895432,5541893285,1,0⟩,
  ⟨2305843009213693956,5541893285,1,0⟩,
  ⟨2305843009213693958,5541893285,2,0⟩,
  ⟨2305878193585782790,5541893285,1,0⟩,
  ⟨2305878193585782792,5541893285,1,0⟩,
  ⟨36893488147419103234,5541893285,1,0⟩,
  ⟨36893488147419103236,5541893285,3,0⟩,
  ⟨36893488147419103238,5541893285,1,0⟩,
  ⟨36893489246930731012,5541893285,1,0⟩,
  ⟨36893489246930731014,5541893285,2,0⟩,
  ⟨36894614047325945860,5541893285,1,0⟩,
  ⟨36894614047325945862,5541893285,2,0⟩,
  ⟨36929516944438067204,5541893285,1,0⟩,
  ⟨36929516944438067206,5541893285,2,0⟩,
  ⟨36929518043949694982,5541893285,1,0⟩,
  ⟨36929518043949694984,5541893285,1,0⟩,
  ⟨36930642844344909830,5541893285,1,0⟩,
  ⟨36930642844344909832,5541893285,1,0⟩,
  ⟨39199331156632797190,5541893285,1,0⟩,
  ⟨39199331156632797192,5541893285,1,0⟩,
  ⟨1180591620717411303426,5541893285,1,0⟩,
  ⟨1180591620717411303428,5541893285,3,0⟩,
  ⟨1180591620717411303430,5541893285,1,0⟩,
  ⟨1180591621816922931204,5541893285,1,0⟩,
  ⟨1180591621816922931206,5541893285,2,0⟩,
  ⟨1180591655901783392260,5541893285,1,0⟩,
  ⟨1180591655901783392262,5541893285,2,0⟩,
  ⟨1180591657001295020038,5541893285,1,0⟩,
  ⟨1180591657001295020040,5541893285,1,0⟩,
  ⟨1180592746617318146052,5541893285,1,0⟩,
  ⟨1180592746617318146054,5541893285,2,0⟩,
  ⟨1180592781801690234886,5541893285,1,0⟩,
  ⟨1180592781801690234888,5541893285,1,0⟩,
  ⟨1217485108864830406660,5541893285,1,0⟩,
  ⟨1217485108864830406662,5541893285,2,0⟩,
  ⟨1217485109964342034438,5541893285,1,0⟩,
  ⟨1217485109964342034440,5541893285,1,0⟩,
  ⟨1217486234764737249286,5541893285,1,0⟩,
  ⟨1217486234764737249288,5541893285,1,0⟩,
  ⟨75557863725914323419140,5541893285,(-1),0⟩,
  ⟨75557863725914323419142,5541893285,(-2),0⟩,
  ⟨75557863727013835046918,5541893285,(-1),0⟩,
  ⟨75557863727013835046920,5541893285,(-1),0⟩,
  ⟨75557864851814230261766,5541893285,(-1),0⟩,
  ⟨75557864851814230261768,5541893285,(-1),0⟩,
  ⟨1152921504606846981,5575447717,1,0⟩,
  ⟨1152956688978935815,5575447717,1,0⟩,
  ⟨38046409652025950215,5575447717,1,0⟩,
  ⟨37780084784461768556551,6582080677,1,0⟩,
  ⟨37778931862957161709572,6615635109,1,0⟩,
  ⟨37778931862957161709574,6615635109,1,0⟩,
  ⟨37778931864056673337350,6615635109,1,0⟩,
  ⟨37778932988857068552198,6615635109,1,0⟩],[0, 0, 0, 0, 0],true⟩
def pathBFirstSlackPureMemoNode06 : PureFullMemoNode := ⟨[2, 4, 7, 9, 10, 11],[0, 4, 7, 9, 10, 11],[⟨37778931864056673337352,5576497350,(-1),0⟩,
  ⟨1152922604118474759,6616684742,(-1),0⟩,
  ⟨1152957788490563593,6616684742,(-1),0⟩,
  ⟨38046410751537577993,6616684742,(-1),0⟩,
  ⟨1099511627780,6650239174,(-1),0⟩,
  ⟨1099511627782,6650239174,(-2),0⟩,
  ⟨36283883716614,6650239174,(-1),0⟩,
  ⟨36283883716616,6650239174,(-1),0⟩,
  ⟨36029896530591750,6650239174,(-1),0⟩,
  ⟨36029896530591752,6650239174,(-1),0⟩,
  ⟨36065080902680584,6650239174,(-1),0⟩,
  ⟨36893489246930731014,6650239174,(-1),0⟩,
  ⟨36893489246930731016,6650239174,(-1),0⟩,
  ⟨36929518043949694984,6650239174,(-1),0⟩,
  ⟨1180591621816922931206,6650239174,(-1),0⟩,
  ⟨1180591621816922931208,6650239174,(-1),0⟩,
  ⟨1180591657001295020040,6650239174,(-1),0⟩,
  ⟨1217485109964342034440,6650239174,(-1),0⟩,
  ⟨75557863727013835046920,6650239174,1,0⟩,
  ⟨37780084785561280184329,7690426566,(-1),0⟩,
  ⟨37778931864056673337352,7723980998,(-1),0⟩],[0, 0, 0, 0, 0, 0],true⟩
def pathBFirstSlackPureMemoNode07 : PureFullMemoNode := ⟨[2, 4, 7, 9, 10, 11],[2, 4, 7, 9, 10, 11],[⟨37778931862957161709572,5576530118,1,0⟩,
  ⟨37778931862957161709574,5576530118,1,0⟩,
  ⟨37778931862957195264006,5576530118,1,0⟩,
  ⟨37778931862957195264008,5576530118,1,0⟩,
  ⟨37778931864056673337350,5576530118,2,0⟩,
  ⟨37778931864056673337352,5576530118,1,0⟩,
  ⟨37778931864056706891784,5576530118,1,0⟩,
  ⟨37778932988857068552198,5576530118,1,0⟩,
  ⟨37778932988857102106632,5576530118,1,0⟩,
  ⟨37778932989956580179976,5576530118,1,0⟩,
  ⟨37780084784461768556551,5610084550,1,0⟩,
  ⟨37780084784461802110985,5610084550,1,0⟩,
  ⟨37780084785561280184329,5610084550,1,0⟩,
  ⟨1152921504606846981,6616717510,1,0⟩,
  ⟨1152921504640401415,6616717510,1,0⟩,
  ⟨1152922604118474759,6616717510,1,0⟩,
  ⟨1152956688978935815,6616717510,1,0⟩,
  ⟨1152956689012490249,6616717510,1,0⟩,
  ⟨1152957788490563593,6616717510,1,0⟩,
  ⟨38046409652025950215,6616717510,1,0⟩,
  ⟨38046409652059504649,6616717510,1,0⟩,
  ⟨38046410751537577993,6616717510,1,0⟩,
  ⟨0,6650271942,1,0⟩,
  ⟨2,6650271942,4,0⟩,
  ⟨4,6650271942,2,0⟩,
  ⟨33554434,6650271942,1,0⟩,
  ⟨33554436,6650271942,4,0⟩,
  ⟨33554438,6650271942,2,0⟩,
  ⟨1099511627778,6650271942,2,0⟩,
  ⟨1099511627780,6650271942,7,0⟩,
  ⟨1099511627782,6650271942,2,0⟩,
  ⟨1099545182212,6650271942,1,0⟩,
  ⟨1099545182214,6650271942,3,0⟩,
  ⟨35184372088834,6650271942,1,0⟩,
  ⟨35184372088836,6650271942,3,0⟩,
  ⟨35184372088838,6650271942,1,0⟩,
  ⟨35184405643268,6650271942,1,0⟩,
  ⟨35184405643270,6650271942,3,0⟩,
  ⟨35184405643272,6650271942,1,0⟩,
  ⟨36283883716612,6650271942,2,0⟩,
  ⟨36283883716614,6650271942,5,0⟩,
  ⟨36283883716616,6650271942,1,0⟩,
  ⟨36283917271046,6650271942,1,0⟩,
  ⟨36283917271048,6650271942,2,0⟩,
  ⟨1125899906842626,6650271942,1,0⟩,
  ⟨1125899906842628,6650271942,3,0⟩,
  ⟨1125899940397060,6650271942,1,0⟩,
  ⟨1125899940397062,6650271942,3,0⟩,
  ⟨1126999418470404,6650271942,1,0⟩,
  ⟨1126999418470406,6650271942,3,0⟩,
  ⟨1161084278931460,6650271942,1,0⟩,
  ⟨1161084278931462,6650271942,2,0⟩,
  ⟨1161084312485894,6650271942,1,0⟩,
  ⟨1161084312485896,6650271942,2,0⟩,
  ⟨1162183790559238,6650271942,1,0⟩,
  ⟨1162183790559240,6650271942,2,0⟩,
  ⟨36028797018963970,6650271942,1,0⟩,
  ⟨36028797018963972,6650271942,3,0⟩,
  ⟨36028797018963974,6650271942,1,0⟩,
  ⟨36028797052518404,6650271942,1,0⟩,
  ⟨36028797052518406,6650271942,3,0⟩,
  ⟨36028797052518408,6650271942,1,0⟩,
  ⟨36029896530591748,6650271942,2,0⟩,
  ⟨36029896530591750,6650271942,5,0⟩,
  ⟨36029896530591752,6650271942,1,0⟩,
  ⟨36029896564146182,6650271942,1,0⟩,
  ⟨36029896564146184,6650271942,2,0⟩,
  ⟨36063981391052804,6650271942,1,0⟩,
  ⟨36063981391052806,6650271942,2,0⟩,
  ⟨36063981424607238,6650271942,1,0⟩,
  ⟨36063981424607240,6650271942,2,0⟩,
  ⟨36065080902680582,6650271942,2,0⟩,
  ⟨36065080902680584,6650271942,3,0⟩,
  ⟨36065080936235016,6650271942,1,0⟩,
  ⟨36065080936235018,6650271942,1,0⟩,
  ⟨37154696925806596,6650271942,1,0⟩,
  ⟨37154696925806598,6650271942,2,0⟩,
  ⟨37154696959361030,6650271942,1,0⟩,
  ⟨37154696959361032,6650271942,2,0⟩,
  ⟨37155796437434374,6650271942,1,0⟩,
  ⟨37155796437434376,6650271942,2,0⟩,
  ⟨37189881297895430,6650271942,1,0⟩,
  ⟨37189881297895432,6650271942,1,0⟩,
  ⟨37189881331449864,6650271942,1,0⟩,
  ⟨37189881331449866,6650271942,1,0⟩,
  ⟨37190980809523208,6650271942,1,0⟩,
  ⟨37190980809523210,6650271942,1,0⟩,
  ⟨2305843009213693956,6650271942,1,0⟩,
  ⟨2305843009213693958,6650271942,2,0⟩,
  ⟨2305843009247248390,6650271942,1,0⟩,
  ⟨2305843009247248392,6650271942,2,0⟩,
  ⟨2305844108725321734,6650271942,1,0⟩,
  ⟨2305844108725321736,6650271942,2,0⟩,
  ⟨2305878193585782790,6650271942,1,0⟩,
  ⟨2305878193585782792,6650271942,1,0⟩,
  ⟨2305878193619337224,6650271942,1,0⟩,
  ⟨2305878193619337226,6650271942,1,0⟩,
  ⟨2305879293097410568,6650271942,1,0⟩,
  ⟨2305879293097410570,6650271942,1,0⟩,
  ⟨36893488147419103234,6650271942,1,0⟩,
  ⟨36893488147419103236,6650271942,3,0⟩,
  ⟨36893488147419103238,6650271942,1,0⟩,
  ⟨36893488147452657668,6650271942,1,0⟩,
  ⟨36893488147452657670,6650271942,3,0⟩,
  ⟨36893488147452657672,6650271942,1,0⟩,
  ⟨36893489246930731012,6650271942,2,0⟩,
  ⟨36893489246930731014,6650271942,5,0⟩,
  ⟨36893489246930731016,6650271942,1,0⟩,
  ⟨36893489246964285446,6650271942,1,0⟩,
  ⟨36893489246964285448,6650271942,2,0⟩,
  ⟨36894614047325945860,6650271942,1,0⟩,
  ⟨36894614047325945862,6650271942,2,0⟩,
  ⟨36894614047359500294,6650271942,1,0⟩,
  ⟨36894614047359500296,6650271942,2,0⟩,
  ⟨36894615146837573638,6650271942,1,0⟩,
  ⟨36894615146837573640,6650271942,2,0⟩,
  ⟨36929516944438067204,6650271942,1,0⟩,
  ⟨36929516944438067206,6650271942,2,0⟩,
  ⟨36929516944471621638,6650271942,1,0⟩,
  ⟨36929516944471621640,6650271942,2,0⟩,
  ⟨36929518043949694982,6650271942,2,0⟩,
  ⟨36929518043949694984,6650271942,3,0⟩,
  ⟨36929518043983249416,6650271942,1,0⟩,
  ⟨36929518043983249418,6650271942,1,0⟩,
  ⟨36930642844344909830,6650271942,1,0⟩,
  ⟨36930642844344909832,6650271942,1,0⟩,
  ⟨36930642844378464264,6650271942,1,0⟩,
  ⟨36930642844378464266,6650271942,1,0⟩,
  ⟨36930643943856537608,6650271942,1,0⟩,
  ⟨36930643943856537610,6650271942,1,0⟩,
  ⟨39199331156632797190,6650271942,1,0⟩,
  ⟨39199331156632797192,6650271942,1,0⟩,
  ⟨39199331156666351624,6650271942,1,0⟩,
  ⟨39199331156666351626,6650271942,1,0⟩,
  ⟨39199332256144424968,6650271942,1,0⟩,
  ⟨39199332256144424970,6650271942,1,0⟩,
  ⟨1180591620717411303426,6650271942,1,0⟩,
  ⟨1180591620717411303428,6650271942,3,0⟩,
  ⟨1180591620717411303430,6650271942,1,0⟩,
  ⟨1180591620717444857860,6650271942,1,0⟩,
  ⟨1180591620717444857862,6650271942,3,0⟩,
  ⟨1180591620717444857864,6650271942,1,0⟩,
  ⟨1180591621816922931204,6650271942,2,0⟩,
  ⟨1180591621816922931206,6650271942,5,0⟩,
  ⟨1180591621816922931208,6650271942,1,0⟩,
  ⟨1180591621816956485638,6650271942,1,0⟩,
  ⟨1180591621816956485640,6650271942,2,0⟩,
  ⟨1180591655901783392260,6650271942,1,0⟩,
  ⟨1180591655901783392262,6650271942,2,0⟩,
  ⟨1180591655901816946694,6650271942,1,0⟩,
  ⟨1180591655901816946696,6650271942,2,0⟩,
  ⟨1180591657001295020038,6650271942,2,0⟩,
  ⟨1180591657001295020040,6650271942,3,0⟩,
  ⟨1180591657001328574472,6650271942,1,0⟩,
  ⟨1180591657001328574474,6650271942,1,0⟩,
  ⟨1180592746617318146052,6650271942,1,0⟩,
  ⟨1180592746617318146054,6650271942,2,0⟩,
  ⟨1180592746617351700486,6650271942,1,0⟩,
  ⟨1180592746617351700488,6650271942,2,0⟩,
  ⟨1180592747716829773830,6650271942,1,0⟩,
  ⟨1180592747716829773832,6650271942,2,0⟩,
  ⟨1180592781801690234886,6650271942,1,0⟩,
  ⟨1180592781801690234888,6650271942,1,0⟩,
  ⟨1180592781801723789320,6650271942,1,0⟩,
  ⟨1180592781801723789322,6650271942,1,0⟩,
  ⟨1180592782901201862664,6650271942,1,0⟩,
  ⟨1180592782901201862666,6650271942,1,0⟩,
  ⟨1217485108864830406660,6650271942,1,0⟩,
  ⟨1217485108864830406662,6650271942,2,0⟩,
  ⟨1217485108864863961094,6650271942,1,0⟩,
  ⟨1217485108864863961096,6650271942,2,0⟩,
  ⟨1217485109964342034438,6650271942,2,0⟩,
  ⟨1217485109964342034440,6650271942,3,0⟩,
  ⟨1217485109964375588872,6650271942,1,0⟩,
  ⟨1217485109964375588874,6650271942,1,0⟩,
  ⟨1217486234764737249286,6650271942,1,0⟩,
  ⟨1217486234764737249288,6650271942,1,0⟩,
  ⟨1217486234764770803720,6650271942,1,0⟩,
  ⟨1217486234764770803722,6650271942,1,0⟩,
  ⟨1217486235864248877064,6650271942,1,0⟩,
  ⟨1217486235864248877066,6650271942,1,0⟩,
  ⟨75557863725914323419140,6650271942,(-1),0⟩,
  ⟨75557863725914323419142,6650271942,(-2),0⟩,
  ⟨75557863725914356973574,6650271942,(-1),0⟩,
  ⟨75557863725914356973576,6650271942,(-2),0⟩,
  ⟨75557863727013835046918,6650271942,(-2),0⟩,
  ⟨75557863727013835046920,6650271942,(-3),0⟩,
  ⟨75557863727013868601352,6650271942,(-1),0⟩,
  ⟨75557863727013868601354,6650271942,(-1),0⟩,
  ⟨75557864851814230261766,6650271942,(-1),0⟩,
  ⟨75557864851814230261768,6650271942,(-1),0⟩,
  ⟨75557864851814263816200,6650271942,(-1),0⟩,
  ⟨75557864851814263816202,6650271942,(-1),0⟩,
  ⟨75557864852913741889544,6650271942,(-1),0⟩,
  ⟨75557864852913741889546,6650271942,(-1),0⟩,
  ⟨1152921504606846981,6683826374,1,0⟩,
  ⟨1152921504640401415,6683826374,1,0⟩,
  ⟨1152922604118474759,6683826374,1,0⟩,
  ⟨1152956688978935815,6683826374,1,0⟩,
  ⟨1152956689012490249,6683826374,1,0⟩,
  ⟨1152957788490563593,6683826374,1,0⟩,
  ⟨38046409652025950215,6683826374,1,0⟩,
  ⟨38046409652059504649,6683826374,1,0⟩,
  ⟨38046410751537577993,6683826374,1,0⟩,
  ⟨37780084784461768556551,7690459334,1,0⟩,
  ⟨37780084784461802110985,7690459334,1,0⟩,
  ⟨37780084785561280184329,7690459334,1,0⟩,
  ⟨37778931862957161709572,7724013766,1,0⟩,
  ⟨37778931862957161709574,7724013766,1,0⟩,
  ⟨37778931862957195264006,7724013766,1,0⟩,
  ⟨37778931862957195264008,7724013766,1,0⟩,
  ⟨37778931864056673337350,7724013766,2,0⟩,
  ⟨37778931864056673337352,7724013766,1,0⟩,
  ⟨37778931864056706891784,7724013766,1,0⟩,
  ⟨37778932988857068552198,7724013766,1,0⟩,
  ⟨37778932988857102106632,7724013766,1,0⟩,
  ⟨37778932989956580179976,7724013766,1,0⟩],[0, 0, 5, 3, 0, 0],false⟩
def pathBFirstSlackPureMemoNode08 : PureFullMemoNode := ⟨[2, 4, 8, 9, 10, 11],[2, 3, 4, 9, 10, 11],[⟨37778931862957161709573,5576530118,0,(-1)⟩,
  ⟨37778931862957161709575,5576530118,0,(-1)⟩,
  ⟨37778931864056673337351,5576530118,0,(-1)⟩,
  ⟨37778932988857068552199,5576530118,0,(-1)⟩,
  ⟨37780084784461768556552,5610084550,0,(-1)⟩,
  ⟨1152921504606846982,6616717510,0,(-1)⟩,
  ⟨1152956688978935816,6616717510,0,(-1)⟩,
  ⟨38046409652025950216,6616717510,0,(-1)⟩,
  ⟨1152956688978935816,6617766086,0,(-1)⟩,
  ⟨1,6650271942,0,(-1)⟩,
  ⟨3,6650271942,0,(-4)⟩,
  ⟨5,6650271942,0,(-2)⟩,
  ⟨1099511627779,6650271942,0,(-1)⟩,
  ⟨1099511627781,6650271942,0,(-3)⟩,
  ⟨35184372088835,6650271942,0,(-1)⟩,
  ⟨35184372088837,6650271942,0,(-3)⟩,
  ⟨35184372088839,6650271942,0,(-1)⟩,
  ⟨36283883716613,6650271942,0,(-1)⟩,
  ⟨36283883716615,6650271942,0,(-2)⟩,
  ⟨1125899906842627,6650271942,0,(-1)⟩,
  ⟨1125899906842629,6650271942,0,(-3)⟩,
  ⟨1161084278931461,6650271942,0,(-1)⟩,
  ⟨1161084278931463,6650271942,0,(-2)⟩,
  ⟨36028797018963971,6650271942,0,(-1)⟩,
  ⟨36028797018963973,6650271942,0,(-3)⟩,
  ⟨36028797018963975,6650271942,0,(-1)⟩,
  ⟨36029896530591749,6650271942,0,(-1)⟩,
  ⟨36029896530591751,6650271942,0,(-2)⟩,
  ⟨36063981391052805,6650271942,0,(-1)⟩,
  ⟨36063981391052807,6650271942,0,(-2)⟩,
  ⟨36065080902680583,6650271942,0,(-1)⟩,
  ⟨36065080902680585,6650271942,0,(-1)⟩,
  ⟨37154696925806597,6650271942,0,(-1)⟩,
  ⟨37154696925806599,6650271942,0,(-2)⟩,
  ⟨37189881297895431,6650271942,0,(-1)⟩,
  ⟨37189881297895433,6650271942,0,(-1)⟩,
  ⟨2305843009213693957,6650271942,0,(-1)⟩,
  ⟨2305843009213693959,6650271942,0,(-2)⟩,
  ⟨2305878193585782791,6650271942,0,(-1)⟩,
  ⟨2305878193585782793,6650271942,0,(-1)⟩,
  ⟨36893488147419103235,6650271942,0,(-1)⟩,
  ⟨36893488147419103237,6650271942,0,(-3)⟩,
  ⟨36893488147419103239,6650271942,0,(-1)⟩,
  ⟨36893489246930731013,6650271942,0,(-1)⟩,
  ⟨36893489246930731015,6650271942,0,(-2)⟩,
  ⟨36894614047325945861,6650271942,0,(-1)⟩,
  ⟨36894614047325945863,6650271942,0,(-2)⟩,
  ⟨36929516944438067205,6650271942,0,(-1)⟩,
  ⟨36929516944438067207,6650271942,0,(-2)⟩,
  ⟨36929518043949694983,6650271942,0,(-1)⟩,
  ⟨36929518043949694985,6650271942,0,(-1)⟩,
  ⟨36930642844344909831,6650271942,0,(-1)⟩,
  ⟨36930642844344909833,6650271942,0,(-1)⟩,
  ⟨39199331156632797191,6650271942,0,(-1)⟩,
  ⟨39199331156632797193,6650271942,0,(-1)⟩,
  ⟨1180591620717411303427,6650271942,0,(-1)⟩,
  ⟨1180591620717411303429,6650271942,0,(-3)⟩,
  ⟨1180591620717411303431,6650271942,0,(-1)⟩,
  ⟨1180591621816922931205,6650271942,0,(-1)⟩,
  ⟨1180591621816922931207,6650271942,0,(-2)⟩,
  ⟨1180591655901783392261,6650271942,0,(-1)⟩,
  ⟨1180591655901783392263,6650271942,0,(-2)⟩,
  ⟨1180591657001295020039,6650271942,0,(-1)⟩,
  ⟨1180591657001295020041,6650271942,0,(-1)⟩,
  ⟨1180592746617318146053,6650271942,0,(-1)⟩,
  ⟨1180592746617318146055,6650271942,0,(-2)⟩,
  ⟨1180592781801690234887,6650271942,0,(-1)⟩,
  ⟨1180592781801690234889,6650271942,0,(-1)⟩,
  ⟨1217485108864830406661,6650271942,0,(-1)⟩,
  ⟨1217485108864830406663,6650271942,0,(-2)⟩,
  ⟨1217485109964342034439,6650271942,0,(-1)⟩,
  ⟨1217485109964342034441,6650271942,0,(-1)⟩,
  ⟨1217486234764737249287,6650271942,0,(-1)⟩,
  ⟨1217486234764737249289,6650271942,0,(-1)⟩,
  ⟨75557863725914323419141,6650271942,0,1⟩,
  ⟨75557863725914323419143,6650271942,0,2⟩,
  ⟨75557863727013835046919,6650271942,0,1⟩,
  ⟨75557863727013835046921,6650271942,0,1⟩,
  ⟨75557864851814230261767,6650271942,0,1⟩,
  ⟨75557864851814230261769,6650271942,0,1⟩,
  ⟨35184372088837,6651320518,0,(-1)⟩,
  ⟨36283883716615,6651320518,0,(-1)⟩,
  ⟨1161084278931463,6651320518,0,(-1)⟩,
  ⟨36063981391052807,6651320518,0,(-1)⟩,
  ⟨36065080902680585,6651320518,0,(-1)⟩,
  ⟨37189881297895433,6651320518,0,(-1)⟩,
  ⟨2305878193585782793,6651320518,0,(-1)⟩,
  ⟨1180591655901783392263,6651320518,0,(-1)⟩,
  ⟨1180591657001295020041,6651320518,0,(-1)⟩,
  ⟨1180592781801690234889,6651320518,0,(-1)⟩,
  ⟨1152921504606846982,6683826374,0,(-1)⟩,
  ⟨1152956688978935816,6683826374,0,(-1)⟩,
  ⟨38046409652025950216,6683826374,0,(-1)⟩,
  ⟨37780084784461768556552,7690459334,0,(-1)⟩,
  ⟨37780084819646140645384,7691507910,0,1⟩,
  ⟨37778931862957161709573,7724013766,0,(-1)⟩,
  ⟨37778931862957161709575,7724013766,0,(-1)⟩,
  ⟨37778931864056673337351,7724013766,0,(-1)⟩,
  ⟨37778932988857068552199,7724013766,0,(-1)⟩,
  ⟨37778931898141533798407,7725062342,0,(-1)⟩,
  ⟨37778931899241045426185,7725062342,0,(-1)⟩,
  ⟨37778933024041440641033,7725062342,0,(-1)⟩],[0, 5, 0, 0, 2, 0],false⟩
def pathBFirstSlackPureMemoNode09 : PureFullMemoNode := ⟨[2, 4, 8, 9, 10, 11],[2, 4, 8, 9, 10, 11],[⟨37778931862957161709572,5576530118,1,0⟩,
  ⟨37778931862957161709574,5576530118,1,0⟩,
  ⟨37778931862991521447942,5576530118,1,0⟩,
  ⟨37778931862991521447944,5576530118,1,0⟩,
  ⟨37778931864056673337350,5576530118,1,0⟩,
  ⟨37778931864091033075720,5576530118,1,0⟩,
  ⟨37778931898141533798406,5576530118,1,0⟩,
  ⟨37778931898141533798408,5576530118,1,0⟩,
  ⟨37778931899241045426184,5576530118,1,0⟩,
  ⟨37778932988857068552198,5576530118,1,0⟩,
  ⟨37778932988891428290568,5576530118,1,0⟩,
  ⟨37778933024041440641032,5576530118,1,0⟩,
  ⟨37780084784461768556551,5610084550,1,0⟩,
  ⟨37780084784496128294921,5610084550,1,0⟩,
  ⟨37780084819646140645385,5610084550,1,0⟩,
  ⟨1152921504606846981,6616717510,1,0⟩,
  ⟨1152921538966585351,6616717510,1,0⟩,
  ⟨1152956688978935815,6616717510,2,0⟩,
  ⟨1152956723338674185,6616717510,1,0⟩,
  ⟨38046409652025950215,6616717510,1,0⟩,
  ⟨38046409686385688585,6616717510,1,0⟩,
  ⟨38046444836398039049,6616717510,1,0⟩,
  ⟨0,6650271942,1,0⟩,
  ⟨2,6650271942,4,0⟩,
  ⟨4,6650271942,2,0⟩,
  ⟨34359738370,6650271942,1,0⟩,
  ⟨34359738372,6650271942,4,0⟩,
  ⟨34359738374,6650271942,2,0⟩,
  ⟨1099511627778,6650271942,1,0⟩,
  ⟨1099511627780,6650271942,3,0⟩,
  ⟨1133871366148,6650271942,1,0⟩,
  ⟨1133871366150,6650271942,3,0⟩,
  ⟨35184372088834,6650271942,2,0⟩,
  ⟨35184372088836,6650271942,7,0⟩,
  ⟨35184372088838,6650271942,3,0⟩,
  ⟨35218731827204,6650271942,1,0⟩,
  ⟨35218731827206,6650271942,3,0⟩,
  ⟨35218731827208,6650271942,1,0⟩,
  ⟨36283883716612,6650271942,2,0⟩,
  ⟨36283883716614,6650271942,5,0⟩,
  ⟨36318243454982,6650271942,1,0⟩,
  ⟨36318243454984,6650271942,2,0⟩,
  ⟨1125899906842626,6650271942,1,0⟩,
  ⟨1125899906842628,6650271942,3,0⟩,
  ⟨1125934266580996,6650271942,1,0⟩,
  ⟨1125934266580998,6650271942,3,0⟩,
  ⟨1161084278931460,6650271942,2,0⟩,
  ⟨1161084278931462,6650271942,5,0⟩,
  ⟨1161118638669830,6650271942,1,0⟩,
  ⟨1161118638669832,6650271942,2,0⟩,
  ⟨36028797018963970,6650271942,1,0⟩,
  ⟨36028797018963972,6650271942,3,0⟩,
  ⟨36028797018963974,6650271942,1,0⟩,
  ⟨36028831378702340,6650271942,1,0⟩,
  ⟨36028831378702342,6650271942,3,0⟩,
  ⟨36028831378702344,6650271942,1,0⟩,
  ⟨36029896530591748,6650271942,1,0⟩,
  ⟨36029896530591750,6650271942,2,0⟩,
  ⟨36029930890330118,6650271942,1,0⟩,
  ⟨36029930890330120,6650271942,2,0⟩,
  ⟨36063981391052804,6650271942,2,0⟩,
  ⟨36063981391052806,6650271942,5,0⟩,
  ⟨36063981391052808,6650271942,1,0⟩,
  ⟨36064015750791174,6650271942,1,0⟩,
  ⟨36064015750791176,6650271942,2,0⟩,
  ⟨36065080902680582,6650271942,2,0⟩,
  ⟨36065080902680584,6650271942,3,0⟩,
  ⟨36065115262418952,6650271942,1,0⟩,
  ⟨36065115262418954,6650271942,1,0⟩,
  ⟨37154696925806596,6650271942,1,0⟩,
  ⟨37154696925806598,6650271942,2,0⟩,
  ⟨37154731285544966,6650271942,1,0⟩,
  ⟨37154731285544968,6650271942,2,0⟩,
  ⟨37189881297895430,6650271942,2,0⟩,
  ⟨37189881297895432,6650271942,3,0⟩,
  ⟨37189915657633800,6650271942,1,0⟩,
  ⟨37189915657633802,6650271942,1,0⟩,
  ⟨2305843009213693956,6650271942,1,0⟩,
  ⟨2305843009213693958,6650271942,2,0⟩,
  ⟨2305843043573432326,6650271942,1,0⟩,
  ⟨2305843043573432328,6650271942,2,0⟩,
  ⟨2305878193585782790,6650271942,2,0⟩,
  ⟨2305878193585782792,6650271942,3,0⟩,
  ⟨2305878227945521160,6650271942,1,0⟩,
  ⟨2305878227945521162,6650271942,1,0⟩,
  ⟨36893488147419103234,6650271942,1,0⟩,
  ⟨36893488147419103236,6650271942,3,0⟩,
  ⟨36893488147419103238,6650271942,1,0⟩,
  ⟨36893488181778841604,6650271942,1,0⟩,
  ⟨36893488181778841606,6650271942,3,0⟩,
  ⟨36893488181778841608,6650271942,1,0⟩,
  ⟨36893489246930731012,6650271942,1,0⟩,
  ⟨36893489246930731014,6650271942,2,0⟩,
  ⟨36893489281290469382,6650271942,1,0⟩,
  ⟨36893489281290469384,6650271942,2,0⟩,
  ⟨36893523331791192068,6650271942,1,0⟩,
  ⟨36893523331791192070,6650271942,3,0⟩,
  ⟨36893523331791192072,6650271942,1,0⟩,
  ⟨36893524431302819846,6650271942,1,0⟩,
  ⟨36893524431302819848,6650271942,2,0⟩,
  ⟨36894614047325945860,6650271942,1,0⟩,
  ⟨36894614047325945862,6650271942,2,0⟩,
  ⟨36894614081685684230,6650271942,1,0⟩,
  ⟨36894614081685684232,6650271942,2,0⟩,
  ⟨36894649231698034694,6650271942,1,0⟩,
  ⟨36894649231698034696,6650271942,2,0⟩,
  ⟨36929516944438067204,6650271942,1,0⟩,
  ⟨36929516944438067206,6650271942,2,0⟩,
  ⟨36929516978797805574,6650271942,1,0⟩,
  ⟨36929516978797805576,6650271942,2,0⟩,
  ⟨36929518043949694982,6650271942,1,0⟩,
  ⟨36929518043949694984,6650271942,1,0⟩,
  ⟨36929518078309433352,6650271942,1,0⟩,
  ⟨36929518078309433354,6650271942,1,0⟩,
  ⟨36929552128810156038,6650271942,1,0⟩,
  ⟨36929552128810156040,6650271942,2,0⟩,
  ⟨36929553228321783816,6650271942,1,0⟩,
  ⟨36929553228321783818,6650271942,1,0⟩,
  ⟨36930642844344909830,6650271942,1,0⟩,
  ⟨36930642844344909832,6650271942,1,0⟩,
  ⟨36930642878704648200,6650271942,1,0⟩,
  ⟨36930642878704648202,6650271942,1,0⟩,
  ⟨36930678028716998664,6650271942,1,0⟩,
  ⟨36930678028716998666,6650271942,1,0⟩,
  ⟨39199331156632797190,6650271942,1,0⟩,
  ⟨39199331156632797192,6650271942,1,0⟩,
  ⟨39199331190992535560,6650271942,1,0⟩,
  ⟨39199331190992535562,6650271942,1,0⟩,
  ⟨39199366341004886024,6650271942,1,0⟩,
  ⟨39199366341004886026,6650271942,1,0⟩,
  ⟨1180591620717411303426,6650271942,1,0⟩,
  ⟨1180591620717411303428,6650271942,3,0⟩,
  ⟨1180591620717411303430,6650271942,1,0⟩,
  ⟨1180591620751771041796,6650271942,1,0⟩,
  ⟨1180591620751771041798,6650271942,3,0⟩,
  ⟨1180591620751771041800,6650271942,1,0⟩,
  ⟨1180591621816922931204,6650271942,1,0⟩,
  ⟨1180591621816922931206,6650271942,2,0⟩,
  ⟨1180591621851282669574,6650271942,1,0⟩,
  ⟨1180591621851282669576,6650271942,2,0⟩,
  ⟨1180591655901783392260,6650271942,2,0⟩,
  ⟨1180591655901783392262,6650271942,5,0⟩,
  ⟨1180591655901783392264,6650271942,1,0⟩,
  ⟨1180591655936143130630,6650271942,1,0⟩,
  ⟨1180591655936143130632,6650271942,2,0⟩,
  ⟨1180591657001295020038,6650271942,2,0⟩,
  ⟨1180591657001295020040,6650271942,3,0⟩,
  ⟨1180591657035654758408,6650271942,1,0⟩,
  ⟨1180591657035654758410,6650271942,1,0⟩,
  ⟨1180592746617318146052,6650271942,1,0⟩,
  ⟨1180592746617318146054,6650271942,2,0⟩,
  ⟨1180592746651677884422,6650271942,1,0⟩,
  ⟨1180592746651677884424,6650271942,2,0⟩,
  ⟨1180592781801690234886,6650271942,2,0⟩,
  ⟨1180592781801690234888,6650271942,3,0⟩,
  ⟨1180592781836049973256,6650271942,1,0⟩,
  ⟨1180592781836049973258,6650271942,1,0⟩,
  ⟨1217485108864830406660,6650271942,1,0⟩,
  ⟨1217485108864830406662,6650271942,2,0⟩,
  ⟨1217485108899190145030,6650271942,1,0⟩,
  ⟨1217485108899190145032,6650271942,2,0⟩,
  ⟨1217485109964342034438,6650271942,1,0⟩,
  ⟨1217485109964342034440,6650271942,1,0⟩,
  ⟨1217485109998701772808,6650271942,1,0⟩,
  ⟨1217485109998701772810,6650271942,1,0⟩,
  ⟨1217485144049202495494,6650271942,1,0⟩,
  ⟨1217485144049202495496,6650271942,2,0⟩,
  ⟨1217485145148714123272,6650271942,1,0⟩,
  ⟨1217485145148714123274,6650271942,1,0⟩,
  ⟨1217486234764737249286,6650271942,1,0⟩,
  ⟨1217486234764737249288,6650271942,1,0⟩,
  ⟨1217486234799096987656,6650271942,1,0⟩,
  ⟨1217486234799096987658,6650271942,1,0⟩,
  ⟨1217486269949109338120,6650271942,1,0⟩,
  ⟨1217486269949109338122,6650271942,1,0⟩,
  ⟨75557863725914323419140,6650271942,(-1),0⟩,
  ⟨75557863725914323419142,6650271942,(-2),0⟩,
  ⟨75557863725948683157510,6650271942,(-1),0⟩,
  ⟨75557863725948683157512,6650271942,(-2),0⟩,
  ⟨75557863727013835046918,6650271942,(-1),0⟩,
  ⟨75557863727013835046920,6650271942,(-1),0⟩,
  ⟨75557863727048194785288,6650271942,(-1),0⟩,
  ⟨75557863727048194785290,6650271942,(-1),0⟩,
  ⟨75557863761098695507974,6650271942,(-1),0⟩,
  ⟨75557863761098695507976,6650271942,(-2),0⟩,
  ⟨75557863762198207135752,6650271942,(-1),0⟩,
  ⟨75557863762198207135754,6650271942,(-1),0⟩,
  ⟨75557864851814230261766,6650271942,(-1),0⟩,
  ⟨75557864851814230261768,6650271942,(-1),0⟩,
  ⟨75557864851848590000136,6650271942,(-1),0⟩,
  ⟨75557864851848590000138,6650271942,(-1),0⟩,
  ⟨75557864886998602350600,6650271942,(-1),0⟩,
  ⟨75557864886998602350602,6650271942,(-1),0⟩,
  ⟨1152921504606846981,6683826374,1,0⟩,
  ⟨1152921538966585351,6683826374,1,0⟩,
  ⟨1152956688978935815,6683826374,2,0⟩,
  ⟨1152956723338674185,6683826374,1,0⟩,
  ⟨38046409652025950215,6683826374,1,0⟩,
  ⟨38046409686385688585,6683826374,1,0⟩,
  ⟨38046444836398039049,6683826374,1,0⟩,
  ⟨37780084784461768556551,7690459334,1,0⟩,
  ⟨37780084784496128294921,7690459334,1,0⟩,
  ⟨37780084819646140645385,7690459334,1,0⟩,
  ⟨37778931862957161709572,7724013766,1,0⟩,
  ⟨37778931862957161709574,7724013766,1,0⟩,
  ⟨37778931862991521447942,7724013766,1,0⟩,
  ⟨37778931862991521447944,7724013766,1,0⟩,
  ⟨37778931864056673337350,7724013766,1,0⟩,
  ⟨37778931864091033075720,7724013766,1,0⟩,
  ⟨37778931898141533798406,7724013766,1,0⟩,
  ⟨37778931898141533798408,7724013766,1,0⟩,
  ⟨37778931899241045426184,7724013766,1,0⟩,
  ⟨37778932988857068552198,7724013766,1,0⟩,
  ⟨37778932988891428290568,7724013766,1,0⟩,
  ⟨37778933024041440641032,7724013766,1,0⟩],[0, 0, 5, 0, 4, 0],false⟩
def pathBFirstSlackPureMemoNode10 : PureFullMemoNode := ⟨[2, 4, 8, 9, 10, 11],[3, 4, 8, 9, 10, 11],[⟨37778931898141533798407,5575481542,0,1⟩,
  ⟨37778931899241045426185,5575481542,0,1⟩,
  ⟨37778933024041440641033,5575481542,0,1⟩,
  ⟨37778931862957161709573,5576530118,0,1⟩,
  ⟨37778931862991521447943,5576530118,0,1⟩,
  ⟨37778931864056673337351,5576530118,0,1⟩,
  ⟨37778931864091033075721,5576530118,0,1⟩,
  ⟨37778931898141533798407,5576530118,0,1⟩,
  ⟨37778931899241045426185,5576530118,0,1⟩,
  ⟨37778932988857068552199,5576530118,0,1⟩,
  ⟨37778932988891428290569,5576530118,0,1⟩,
  ⟨37778933024041440641033,5576530118,0,1⟩,
  ⟨37780084819646140645384,5609035974,0,(-1)⟩,
  ⟨35184372088837,6649223366,0,1⟩,
  ⟨36283883716615,6649223366,0,1⟩,
  ⟨1161084278931463,6649223366,0,1⟩,
  ⟨36063981391052807,6649223366,0,1⟩,
  ⟨36065080902680585,6649223366,0,1⟩,
  ⟨37189881297895433,6649223366,0,1⟩,
  ⟨2305878193585782793,6649223366,0,1⟩,
  ⟨1180591655901783392263,6649223366,0,1⟩,
  ⟨1180591657001295020041,6649223366,0,1⟩,
  ⟨1180592781801690234889,6649223366,0,1⟩,
  ⟨1,6650271942,0,1⟩,
  ⟨3,6650271942,0,2⟩,
  ⟨34359738371,6650271942,0,1⟩,
  ⟨34359738373,6650271942,0,2⟩,
  ⟨1099511627779,6650271942,0,1⟩,
  ⟨1099511627781,6650271942,0,2⟩,
  ⟨1133871366149,6650271942,0,1⟩,
  ⟨1133871366151,6650271942,0,2⟩,
  ⟨35184372088835,6650271942,0,2⟩,
  ⟨35184372088837,6650271942,0,3⟩,
  ⟨35218731827205,6650271942,0,1⟩,
  ⟨35218731827207,6650271942,0,1⟩,
  ⟨36283883716613,6650271942,0,2⟩,
  ⟨36283883716615,6650271942,0,3⟩,
  ⟨36318243454983,6650271942,0,1⟩,
  ⟨36318243454985,6650271942,0,1⟩,
  ⟨1125899906842627,6650271942,0,1⟩,
  ⟨1125899906842629,6650271942,0,2⟩,
  ⟨1125934266580997,6650271942,0,1⟩,
  ⟨1125934266580999,6650271942,0,2⟩,
  ⟨1161084278931461,6650271942,0,2⟩,
  ⟨1161084278931463,6650271942,0,3⟩,
  ⟨1161118638669831,6650271942,0,1⟩,
  ⟨1161118638669833,6650271942,0,1⟩,
  ⟨36028797018963971,6650271942,0,1⟩,
  ⟨36028797018963973,6650271942,0,1⟩,
  ⟨36028831378702341,6650271942,0,1⟩,
  ⟨36028831378702343,6650271942,0,1⟩,
  ⟨36029896530591749,6650271942,0,1⟩,
  ⟨36029896530591751,6650271942,0,1⟩,
  ⟨36029930890330119,6650271942,0,1⟩,
  ⟨36029930890330121,6650271942,0,1⟩,
  ⟨36063981391052805,6650271942,0,2⟩,
  ⟨36063981391052807,6650271942,0,1⟩,
  ⟨36064015750791175,6650271942,0,1⟩,
  ⟨36065080902680583,6650271942,0,2⟩,
  ⟨36065080902680585,6650271942,0,1⟩,
  ⟨36065115262418953,6650271942,0,1⟩,
  ⟨37154696925806597,6650271942,0,1⟩,
  ⟨37154696925806599,6650271942,0,1⟩,
  ⟨37154731285544967,6650271942,0,1⟩,
  ⟨37154731285544969,6650271942,0,1⟩,
  ⟨37189881297895431,6650271942,0,2⟩,
  ⟨37189881297895433,6650271942,0,1⟩,
  ⟨37189915657633801,6650271942,0,1⟩,
  ⟨2305843009213693957,6650271942,0,1⟩,
  ⟨2305843009213693959,6650271942,0,1⟩,
  ⟨2305843043573432327,6650271942,0,1⟩,
  ⟨2305843043573432329,6650271942,0,1⟩,
  ⟨2305878193585782791,6650271942,0,2⟩,
  ⟨2305878193585782793,6650271942,0,1⟩,
  ⟨2305878227945521161,6650271942,0,1⟩,
  ⟨36893488147419103235,6650271942,0,1⟩,
  ⟨36893488147419103237,6650271942,0,1⟩,
  ⟨36893488181778841605,6650271942,0,1⟩,
  ⟨36893488181778841607,6650271942,0,1⟩,
  ⟨36893489246930731013,6650271942,0,1⟩,
  ⟨36893489246930731015,6650271942,0,1⟩,
  ⟨36893489281290469383,6650271942,0,1⟩,
  ⟨36893489281290469385,6650271942,0,1⟩,
  ⟨36893523331791192069,6650271942,0,1⟩,
  ⟨36893523331791192071,6650271942,0,1⟩,
  ⟨36893524431302819847,6650271942,0,1⟩,
  ⟨36893524431302819849,6650271942,0,1⟩,
  ⟨36894614047325945861,6650271942,0,1⟩,
  ⟨36894614047325945863,6650271942,0,1⟩,
  ⟨36894614081685684231,6650271942,0,1⟩,
  ⟨36894614081685684233,6650271942,0,1⟩,
  ⟨36894649231698034695,6650271942,0,1⟩,
  ⟨36894649231698034697,6650271942,0,1⟩,
  ⟨36929516944438067205,6650271942,0,1⟩,
  ⟨36929516978797805575,6650271942,0,1⟩,
  ⟨36929518043949694983,6650271942,0,1⟩,
  ⟨36929518078309433353,6650271942,0,1⟩,
  ⟨36929552128810156039,6650271942,0,1⟩,
  ⟨36929553228321783817,6650271942,0,1⟩,
  ⟨36930642844344909831,6650271942,0,1⟩,
  ⟨36930642878704648201,6650271942,0,1⟩,
  ⟨36930678028716998665,6650271942,0,1⟩,
  ⟨39199331156632797191,6650271942,0,1⟩,
  ⟨39199331190992535561,6650271942,0,1⟩,
  ⟨39199366341004886025,6650271942,0,1⟩,
  ⟨1180591620717411303427,6650271942,0,1⟩,
  ⟨1180591620717411303429,6650271942,0,1⟩,
  ⟨1180591620751771041797,6650271942,0,1⟩,
  ⟨1180591620751771041799,6650271942,0,1⟩,
  ⟨1180591621816922931205,6650271942,0,1⟩,
  ⟨1180591621816922931207,6650271942,0,1⟩,
  ⟨1180591621851282669575,6650271942,0,1⟩,
  ⟨1180591621851282669577,6650271942,0,1⟩,
  ⟨1180591655901783392261,6650271942,0,2⟩,
  ⟨1180591655901783392263,6650271942,0,1⟩,
  ⟨1180591655936143130631,6650271942,0,1⟩,
  ⟨1180591657001295020039,6650271942,0,2⟩,
  ⟨1180591657001295020041,6650271942,0,1⟩,
  ⟨1180591657035654758409,6650271942,0,1⟩,
  ⟨1180592746617318146053,6650271942,0,1⟩,
  ⟨1180592746617318146055,6650271942,0,1⟩,
  ⟨1180592746651677884423,6650271942,0,1⟩,
  ⟨1180592746651677884425,6650271942,0,1⟩,
  ⟨1180592781801690234887,6650271942,0,2⟩,
  ⟨1180592781801690234889,6650271942,0,1⟩,
  ⟨1180592781836049973257,6650271942,0,1⟩,
  ⟨1217485108864830406661,6650271942,0,1⟩,
  ⟨1217485108899190145031,6650271942,0,1⟩,
  ⟨1217485109964342034439,6650271942,0,1⟩,
  ⟨1217485109998701772809,6650271942,0,1⟩,
  ⟨1217485144049202495495,6650271942,0,1⟩,
  ⟨1217485145148714123273,6650271942,0,1⟩,
  ⟨1217486234764737249287,6650271942,0,1⟩,
  ⟨1217486234799096987657,6650271942,0,1⟩,
  ⟨1217486269949109338121,6650271942,0,1⟩,
  ⟨75557863725914323419141,6650271942,0,(-1)⟩,
  ⟨75557863725948683157511,6650271942,0,(-1)⟩,
  ⟨75557863727013835046919,6650271942,0,(-1)⟩,
  ⟨75557863727048194785289,6650271942,0,(-1)⟩,
  ⟨75557863761098695507975,6650271942,0,(-1)⟩,
  ⟨75557863762198207135753,6650271942,0,(-1)⟩,
  ⟨75557864851814230261767,6650271942,0,(-1)⟩,
  ⟨75557864851848590000137,6650271942,0,(-1)⟩,
  ⟨75557864886998602350601,6650271942,0,(-1)⟩,
  ⟨1152956688978935816,6682777798,0,1⟩,
  ⟨37778931862957161709573,7724013766,0,1⟩,
  ⟨37778931862991521447943,7724013766,0,1⟩,
  ⟨37778931864056673337351,7724013766,0,1⟩,
  ⟨37778931864091033075721,7724013766,0,1⟩,
  ⟨37778931898141533798407,7724013766,0,1⟩,
  ⟨37778931899241045426185,7724013766,0,1⟩,
  ⟨37778932988857068552199,7724013766,0,1⟩,
  ⟨37778932988891428290569,7724013766,0,1⟩,
  ⟨37778933024041440641033,7724013766,0,1⟩],[0, 0, 0, 1, 0, 0],false⟩
def pathBFirstSlackPureMemoNode11 : PureFullMemoNode := ⟨[3, 4, 7, 9, 10, 11],[0, 2, 4, 7, 8, 11],[⟨36283883716614,6649190598,(-1),0⟩,
  ⟨36283883716616,6649190598,(-1),0⟩,
  ⟨36065080902680584,6649190598,(-1),0⟩,
  ⟨1180591657001295020040,6649190598,(-1),0⟩,
  ⟨35184372088836,6649223366,(-1),0⟩,
  ⟨35184372088838,6649223366,(-1),0⟩,
  ⟨35184405643270,6649223366,(-1),0⟩,
  ⟨35184405643272,6649223366,(-1),0⟩,
  ⟨36283883716614,6649223366,(-1),0⟩,
  ⟨36283883716616,6649223366,(-1),0⟩,
  ⟨36063981391052806,6649223366,(-1),0⟩,
  ⟨36063981424607240,6649223366,(-1),0⟩,
  ⟨36065080902680584,6649223366,(-1),0⟩,
  ⟨1180591655901783392262,6649223366,(-1),0⟩,
  ⟨1180591655901816946696,6649223366,(-1),0⟩,
  ⟨1180591657001295020040,6649223366,(-1),0⟩,
  ⟨1099511627782,6650239174,1,0⟩,
  ⟨36029896530591752,6650239174,1,0⟩,
  ⟨1180591621816922931208,6650239174,1,0⟩,
  ⟨1152956688978935815,6682777798,(-1),0⟩,
  ⟨1152956689012490249,6682777798,(-1),0⟩,
  ⟨1152957788490563593,6682777798,(-1),0⟩,
  ⟨37778931864056673337352,7723980998,1,0⟩],[0, 0, 0, 0, 0, 0],true⟩
def pathBFirstSlackPureMemoNode12 : PureFullMemoNode := ⟨[3, 4, 7, 9, 10, 11],[0, 2, 7, 8, 9, 11],[⟨1152957788490563593,6615636166,1,0⟩,
  ⟨1152956688978935815,6615668934,1,0⟩,
  ⟨1152956689012490249,6615668934,1,0⟩,
  ⟨1152957788490563593,6615668934,1,0⟩,
  ⟨35184372088836,6649223366,1,0⟩,
  ⟨35184405643270,6649223366,1,0⟩,
  ⟨36283883716614,6649223366,2,0⟩,
  ⟨36283917271048,6649223366,1,0⟩,
  ⟨1161084278931462,6649223366,1,0⟩,
  ⟨1161084312485896,6649223366,1,0⟩,
  ⟨1162183790559240,6649223366,1,0⟩,
  ⟨36063981391052806,6649223366,1,0⟩,
  ⟨36063981424607240,6649223366,1,0⟩,
  ⟨36065080902680584,6649223366,2,0⟩,
  ⟨36065080936235018,6649223366,1,0⟩,
  ⟨37189881297895432,6649223366,1,0⟩,
  ⟨37189881331449866,6649223366,1,0⟩,
  ⟨37190980809523210,6649223366,1,0⟩,
  ⟨2305878193585782792,6649223366,1,0⟩,
  ⟨2305878193619337226,6649223366,1,0⟩,
  ⟨2305879293097410570,6649223366,1,0⟩,
  ⟨1180591655901783392262,6649223366,1,0⟩,
  ⟨1180591655901816946696,6649223366,1,0⟩,
  ⟨1180591657001295020040,6649223366,2,0⟩,
  ⟨1180591657001328574474,6649223366,1,0⟩,
  ⟨1180592781801690234888,6649223366,1,0⟩,
  ⟨1180592781801723789322,6649223366,1,0⟩,
  ⟨1180592782901201862666,6649223366,1,0⟩,
  ⟨37780084785561280184329,7690426566,(-1),0⟩],[0, 0, 0, 0, 0, 0],true⟩
def pathBFirstSlackPureMemoNode13 : PureFullMemoNode := ⟨[3, 4, 7, 9, 10, 11],[0, 4, 7, 8, 9, 11],[⟨1152922604118474760,6616684742,0,(-1)⟩,
  ⟨35184372088835,6649223366,0,(-1)⟩,
  ⟨35184372088837,6649223366,0,(-1)⟩,
  ⟨35184405643269,6649223366,0,(-1)⟩,
  ⟨35184405643271,6649223366,0,(-1)⟩,
  ⟨36283883716613,6649223366,0,(-2)⟩,
  ⟨36283883716615,6649223366,0,(-2)⟩,
  ⟨36283917271047,6649223366,0,(-1)⟩,
  ⟨36283917271049,6649223366,0,(-1)⟩,
  ⟨1161084278931461,6649223366,0,(-1)⟩,
  ⟨1161084278931463,6649223366,0,(-1)⟩,
  ⟨1161084312485895,6649223366,0,(-1)⟩,
  ⟨1161084312485897,6649223366,0,(-1)⟩,
  ⟨1162183790559239,6649223366,0,(-1)⟩,
  ⟨1162183790559241,6649223366,0,(-1)⟩,
  ⟨36063981391052805,6649223366,0,(-1)⟩,
  ⟨36063981424607239,6649223366,0,(-1)⟩,
  ⟨36065080902680583,6649223366,0,(-2)⟩,
  ⟨36065080936235017,6649223366,0,(-1)⟩,
  ⟨37189881297895431,6649223366,0,(-1)⟩,
  ⟨37189881331449865,6649223366,0,(-1)⟩,
  ⟨37190980809523209,6649223366,0,(-1)⟩,
  ⟨2305878193585782791,6649223366,0,(-1)⟩,
  ⟨2305878193619337225,6649223366,0,(-1)⟩,
  ⟨2305879293097410569,6649223366,0,(-1)⟩,
  ⟨1180591655901783392261,6649223366,0,(-1)⟩,
  ⟨1180591655901816946695,6649223366,0,(-1)⟩,
  ⟨1180591657001295020039,6649223366,0,(-2)⟩,
  ⟨1180591657001328574473,6649223366,0,(-1)⟩,
  ⟨1180592781801690234887,6649223366,0,(-1)⟩,
  ⟨1180592781801723789321,6649223366,0,(-1)⟩,
  ⟨1180592782901201862665,6649223366,0,(-1)⟩,
  ⟨37780084785561280184328,7690426566,0,1⟩],[0, 0, 0, 0, 0, 0],true⟩
def pathBFirstSlackPureMemoNode14 : PureFullMemoNode := ⟨[3, 4, 8, 9, 10, 11],[2, 3, 7, 8, 10, 11],[⟨37778931899241045426185,5575448774,0,1⟩,
  ⟨36283883716615,6649190598,0,1⟩,
  ⟨36065080902680585,6649190598,0,1⟩,
  ⟨1180591657001295020041,6649190598,0,1⟩,
  ⟨1099511627779,6650239174,0,1⟩,
  ⟨1099511627781,6650239174,0,1⟩,
  ⟨1133871366149,6650239174,0,1⟩,
  ⟨36283883716613,6650239174,0,2⟩,
  ⟨36283883716615,6650239174,0,1⟩,
  ⟨36318243454983,6650239174,0,1⟩,
  ⟨36029896530591749,6650239174,0,1⟩,
  ⟨36029896530591751,6650239174,0,1⟩,
  ⟨36029930890330119,6650239174,0,1⟩,
  ⟨36065080902680583,6650239174,0,2⟩,
  ⟨36065080902680585,6650239174,0,1⟩,
  ⟨36065115262418953,6650239174,0,1⟩,
  ⟨36893489246930731013,6650239174,0,1⟩,
  ⟨36893489246930731015,6650239174,0,1⟩,
  ⟨36893489281290469383,6650239174,0,1⟩,
  ⟨36893524431302819847,6650239174,0,1⟩,
  ⟨36929518043949694983,6650239174,0,1⟩,
  ⟨36929518043949694985,6650239174,0,1⟩,
  ⟨36929518078309433353,6650239174,0,1⟩,
  ⟨36929553228321783817,6650239174,0,1⟩,
  ⟨1180591621816922931205,6650239174,0,1⟩,
  ⟨1180591621816922931207,6650239174,0,1⟩,
  ⟨1180591621851282669575,6650239174,0,1⟩,
  ⟨1180591657001295020039,6650239174,0,2⟩,
  ⟨1180591657001295020041,6650239174,0,1⟩,
  ⟨1180591657035654758409,6650239174,0,1⟩,
  ⟨1217485109964342034439,6650239174,0,1⟩,
  ⟨1217485109964342034441,6650239174,0,1⟩,
  ⟨1217485109998701772809,6650239174,0,1⟩,
  ⟨1217485145148714123273,6650239174,0,1⟩,
  ⟨75557863727013835046919,6650239174,0,(-1)⟩,
  ⟨75557863727013835046921,6650239174,0,(-1)⟩,
  ⟨75557863727048194785289,6650239174,0,(-1)⟩,
  ⟨75557863762198207135753,6650239174,0,(-1)⟩],[0, 0, 0, 0, 0, 0],true⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathBFirstSlackPureMemoNode15 : PureFullMemoNode := ⟨[3, 4, 8, 9, 10, 11],[2, 4, 7, 8, 10, 11],[⟨37778931864056673337351,5576497350,0,(-1)⟩,
  ⟨37778931864091033075721,5576497350,0,(-1)⟩,
  ⟨37778931899241045426185,5576497350,0,(-1)⟩,
  ⟨1099511627779,6650239174,0,(-1)⟩,
  ⟨1099511627781,6650239174,0,(-2)⟩,
  ⟨1133871366149,6650239174,0,(-1)⟩,
  ⟨1133871366151,6650239174,0,(-2)⟩,
  ⟨36283883716613,6650239174,0,(-2)⟩,
  ⟨36283883716615,6650239174,0,(-3)⟩,
  ⟨36318243454983,6650239174,0,(-1)⟩,
  ⟨36318243454985,6650239174,0,(-1)⟩,
  ⟨36029896530591749,6650239174,0,(-1)⟩,
  ⟨36029896530591751,6650239174,0,(-1)⟩,
  ⟨36029930890330119,6650239174,0,(-1)⟩,
  ⟨36029930890330121,6650239174,0,(-1)⟩,
  ⟨36065080902680583,6650239174,0,(-2)⟩,
  ⟨36065080902680585,6650239174,0,(-1)⟩,
  ⟨36065115262418953,6650239174,0,(-1)⟩,
  ⟨36893489246930731013,6650239174,0,(-1)⟩,
  ⟨36893489246930731015,6650239174,0,(-1)⟩,
  ⟨36893489281290469383,6650239174,0,(-1)⟩,
  ⟨36893489281290469385,6650239174,0,(-1)⟩,
  ⟨36893524431302819847,6650239174,0,(-1)⟩,
  ⟨36893524431302819849,6650239174,0,(-1)⟩,
  ⟨36929518043949694983,6650239174,0,(-1)⟩,
  ⟨36929518078309433353,6650239174,0,(-1)⟩,
  ⟨36929553228321783817,6650239174,0,(-1)⟩,
  ⟨1180591621816922931205,6650239174,0,(-1)⟩,
  ⟨1180591621816922931207,6650239174,0,(-1)⟩,
  ⟨1180591621851282669575,6650239174,0,(-1)⟩,
  ⟨1180591621851282669577,6650239174,0,(-1)⟩,
  ⟨1180591657001295020039,6650239174,0,(-2)⟩,
  ⟨1180591657001295020041,6650239174,0,(-1)⟩,
  ⟨1180591657035654758409,6650239174,0,(-1)⟩,
  ⟨1217485109964342034439,6650239174,0,(-1)⟩,
  ⟨1217485109998701772809,6650239174,0,(-1)⟩,
  ⟨1217485145148714123273,6650239174,0,(-1)⟩,
  ⟨75557863727013835046919,6650239174,0,1⟩,
  ⟨75557863727048194785289,6650239174,0,1⟩,
  ⟨75557863762198207135753,6650239174,0,1⟩,
  ⟨36283883716615,6651287750,0,(-1)⟩,
  ⟨36065080902680585,6651287750,0,(-1)⟩,
  ⟨1180591657001295020041,6651287750,0,(-1)⟩,
  ⟨37778931864056673337351,7723980998,0,(-1)⟩,
  ⟨37778931864091033075721,7723980998,0,(-1)⟩,
  ⟨37778931899241045426185,7723980998,0,(-1)⟩,
  ⟨37778931899241045426185,7725029574,0,(-1)⟩],[0, 0, 0, 0, 0, 0],true⟩
def pathBFirstSlackPureMemoNode16 : PureFullMemoNode := ⟨[3, 4, 8, 9, 10, 11],[3, 4, 7, 8, 10, 11],[⟨37778931864056673337350,5576497350,(-1),0⟩,
  ⟨37778931864056673337352,5576497350,(-1),0⟩,
  ⟨37778931864091033075720,5576497350,(-1),0⟩,
  ⟨37778931899241045426184,5576497350,(-1),0⟩,
  ⟨1099511627778,6650239174,(-1),0⟩,
  ⟨1099511627780,6650239174,(-3),0⟩,
  ⟨1099511627782,6650239174,(-2),0⟩,
  ⟨1133871366148,6650239174,(-1),0⟩,
  ⟨1133871366150,6650239174,(-2),0⟩,
  ⟨36283883716612,6650239174,(-2),0⟩,
  ⟨36283883716614,6650239174,(-4),0⟩,
  ⟨36283883716616,6650239174,(-1),0⟩,
  ⟨36318243454982,6650239174,(-1),0⟩,
  ⟨36318243454984,6650239174,(-1),0⟩,
  ⟨36029896530591748,6650239174,(-1),0⟩,
  ⟨36029896530591750,6650239174,(-2),0⟩,
  ⟨36029896530591752,6650239174,(-1),0⟩,
  ⟨36029930890330118,6650239174,(-1),0⟩,
  ⟨36029930890330120,6650239174,(-1),0⟩,
  ⟨36065080902680582,6650239174,(-2),0⟩,
  ⟨36065080902680584,6650239174,(-2),0⟩,
  ⟨36065115262418952,6650239174,(-1),0⟩,
  ⟨36893489246930731012,6650239174,(-1),0⟩,
  ⟨36893489246930731014,6650239174,(-2),0⟩,
  ⟨36893489246930731016,6650239174,(-1),0⟩,
  ⟨36893489281290469382,6650239174,(-1),0⟩,
  ⟨36893489281290469384,6650239174,(-1),0⟩,
  ⟨36893524431302819846,6650239174,(-1),0⟩,
  ⟨36893524431302819848,6650239174,(-1),0⟩,
  ⟨36929518043949694982,6650239174,(-1),0⟩,
  ⟨36929518043949694984,6650239174,(-1),0⟩,
  ⟨36929518078309433352,6650239174,(-1),0⟩,
  ⟨36929553228321783816,6650239174,(-1),0⟩,
  ⟨1180591621816922931204,6650239174,(-1),0⟩,
  ⟨1180591621816922931206,6650239174,(-2),0⟩,
  ⟨1180591621816922931208,6650239174,(-1),0⟩,
  ⟨1180591621851282669574,6650239174,(-1),0⟩,
  ⟨1180591621851282669576,6650239174,(-1),0⟩,
  ⟨1180591657001295020038,6650239174,(-2),0⟩,
  ⟨1180591657001295020040,6650239174,(-2),0⟩,
  ⟨1180591657035654758408,6650239174,(-1),0⟩,
  ⟨1217485109964342034438,6650239174,(-1),0⟩,
  ⟨1217485109964342034440,6650239174,(-1),0⟩,
  ⟨1217485109998701772808,6650239174,(-1),0⟩,
  ⟨1217485145148714123272,6650239174,(-1),0⟩,
  ⟨75557863727013835046918,6650239174,1,0⟩,
  ⟨75557863727013835046920,6650239174,1,0⟩,
  ⟨75557863727048194785288,6650239174,1,0⟩,
  ⟨75557863762198207135752,6650239174,1,0⟩,
  ⟨37778931864056673337350,7723980998,(-1),0⟩,
  ⟨37778931864056673337352,7723980998,(-1),0⟩,
  ⟨37778931864091033075720,7723980998,(-1),0⟩,
  ⟨37778931899241045426184,7723980998,(-1),0⟩],[0, 0, 0, 0, 0, 0],true⟩
def pathBFirstSlackPureMemoNode17 : PureFullMemoNode := ⟨[2, 3, 4, 7, 9, 10, 11],[0, 2, 4, 7, 8, 9, 11],[⟨1152957788490563594,7724014823,0,1⟩,
  ⟨1152956688978935816,7724047591,0,1⟩,
  ⟨1152956689012490250,7724047591,0,1⟩,
  ⟨1152957788490563594,7724047591,0,1⟩,
  ⟨1152922604118474760,7725063399,0,1⟩,
  ⟨36283883716615,7757569255,0,1⟩,
  ⟨36283883716617,7757569255,0,1⟩,
  ⟨36065080902680585,7757569255,0,1⟩,
  ⟨1180591657001295020041,7757569255,0,1⟩,
  ⟨35184372088835,7757602023,0,1⟩,
  ⟨35184372088837,7757602023,0,3⟩,
  ⟨35184372088839,7757602023,0,1⟩,
  ⟨35184405643269,7757602023,0,1⟩,
  ⟨35184405643271,7757602023,0,3⟩,
  ⟨35184405643273,7757602023,0,1⟩,
  ⟨36283883716613,7757602023,0,2⟩,
  ⟨36283883716615,7757602023,0,5⟩,
  ⟨36283883716617,7757602023,0,1⟩,
  ⟨36283917271047,7757602023,0,1⟩,
  ⟨36283917271049,7757602023,0,2⟩,
  ⟨1161084278931461,7757602023,0,1⟩,
  ⟨1161084278931463,7757602023,0,2⟩,
  ⟨1161084312485895,7757602023,0,1⟩,
  ⟨1161084312485897,7757602023,0,2⟩,
  ⟨1162183790559239,7757602023,0,1⟩,
  ⟨1162183790559241,7757602023,0,2⟩,
  ⟨36063981391052805,7757602023,0,1⟩,
  ⟨36063981391052807,7757602023,0,2⟩,
  ⟨36063981424607239,7757602023,0,1⟩,
  ⟨36063981424607241,7757602023,0,2⟩,
  ⟨36065080902680583,7757602023,0,2⟩,
  ⟨36065080902680585,7757602023,0,3⟩,
  ⟨36065080936235017,7757602023,0,1⟩,
  ⟨36065080936235019,7757602023,0,1⟩,
  ⟨37189881297895431,7757602023,0,1⟩,
  ⟨37189881297895433,7757602023,0,1⟩,
  ⟨37189881331449865,7757602023,0,1⟩,
  ⟨37189881331449867,7757602023,0,1⟩,
  ⟨37190980809523209,7757602023,0,1⟩,
  ⟨37190980809523211,7757602023,0,1⟩,
  ⟨2305878193585782791,7757602023,0,1⟩,
  ⟨2305878193585782793,7757602023,0,1⟩,
  ⟨2305878193619337225,7757602023,0,1⟩,
  ⟨2305878193619337227,7757602023,0,1⟩,
  ⟨2305879293097410569,7757602023,0,1⟩,
  ⟨2305879293097410571,7757602023,0,1⟩,
  ⟨1180591655901783392261,7757602023,0,1⟩,
  ⟨1180591655901783392263,7757602023,0,2⟩,
  ⟨1180591655901816946695,7757602023,0,1⟩,
  ⟨1180591655901816946697,7757602023,0,2⟩,
  ⟨1180591657001295020039,7757602023,0,2⟩,
  ⟨1180591657001295020041,7757602023,0,3⟩,
  ⟨1180591657001328574473,7757602023,0,1⟩,
  ⟨1180591657001328574475,7757602023,0,1⟩,
  ⟨1180592781801690234887,7757602023,0,1⟩,
  ⟨1180592781801690234889,7757602023,0,1⟩,
  ⟨1180592781801723789321,7757602023,0,1⟩,
  ⟨1180592781801723789323,7757602023,0,1⟩,
  ⟨1180592782901201862665,7757602023,0,1⟩,
  ⟨1180592782901201862667,7757602023,0,1⟩,
  ⟨1099511627783,7758617831,0,(-1)⟩,
  ⟨36029896530591753,7758617831,0,(-1)⟩,
  ⟨1180591621816922931209,7758617831,0,(-1)⟩,
  ⟨1152956688978935816,7791156455,0,1⟩,
  ⟨1152956689012490250,7791156455,0,1⟩,
  ⟨1152957788490563594,7791156455,0,1⟩,
  ⟨37780084785561280184328,8798805223,0,(-1)⟩,
  ⟨37780084785561280184330,8798805223,0,(-1)⟩,
  ⟨37778931864056673337353,8832359655,0,(-1)⟩],[0, 13, 12, 0, 0, 11, 0],false⟩
def pathBFirstSlackPureMemoNode18 : PureFullMemoNode := ⟨[2, 3, 4, 7, 9, 10, 11],[0, 2, 4, 7, 9, 10, 11],[⟨37778931864056673337353,6684876007,0,(-1)⟩,
  ⟨37778931862957161709573,6684908775,0,(-1)⟩,
  ⟨37778931862957161709575,6684908775,0,(-1)⟩,
  ⟨37778931862957195264007,6684908775,0,(-1)⟩,
  ⟨37778931862957195264009,6684908775,0,(-1)⟩,
  ⟨37778931864056673337351,6684908775,0,(-2)⟩,
  ⟨37778931864056673337353,6684908775,0,(-1)⟩,
  ⟨37778931864056706891785,6684908775,0,(-1)⟩,
  ⟨37778932988857068552199,6684908775,0,(-1)⟩,
  ⟨37778932988857102106633,6684908775,0,(-1)⟩,
  ⟨37778932989956580179977,6684908775,0,(-1)⟩,
  ⟨37780084784461768556552,6718463207,0,(-1)⟩,
  ⟨37780084784461802110986,6718463207,0,(-1)⟩,
  ⟨37780084785561280184330,6718463207,0,(-1)⟩,
  ⟨1152922604118474760,7725063399,0,(-1)⟩,
  ⟨1152957788490563594,7725063399,0,(-1)⟩,
  ⟨38046410751537577994,7725063399,0,(-1)⟩,
  ⟨1152921504606846982,7725096167,0,(-1)⟩,
  ⟨1152921504640401416,7725096167,0,(-1)⟩,
  ⟨1152922604118474760,7725096167,0,(-1)⟩,
  ⟨1152956688978935816,7725096167,0,(-1)⟩,
  ⟨1152956689012490250,7725096167,0,(-1)⟩,
  ⟨1152957788490563594,7725096167,0,(-1)⟩,
  ⟨38046409652025950216,7725096167,0,(-1)⟩,
  ⟨38046409652059504650,7725096167,0,(-1)⟩,
  ⟨38046410751537577994,7725096167,0,(-1)⟩,
  ⟨1099511627781,7758617831,0,(-1)⟩,
  ⟨1099511627783,7758617831,0,(-2)⟩,
  ⟨36283883716615,7758617831,0,(-1)⟩,
  ⟨36283883716617,7758617831,0,(-1)⟩,
  ⟨36029896530591751,7758617831,0,(-1)⟩,
  ⟨36029896530591753,7758617831,0,(-1)⟩,
  ⟨36065080902680585,7758617831,0,(-1)⟩,
  ⟨36893489246930731015,7758617831,0,(-1)⟩,
  ⟨36893489246930731017,7758617831,0,(-1)⟩,
  ⟨36929518043949694985,7758617831,0,(-1)⟩,
  ⟨1180591621816922931207,7758617831,0,(-1)⟩,
  ⟨1180591621816922931209,7758617831,0,(-1)⟩,
  ⟨1180591657001295020041,7758617831,0,(-1)⟩,
  ⟨1217485109964342034441,7758617831,0,(-1)⟩,
  ⟨75557863727013835046921,7758617831,0,1⟩,
  ⟨1,7758650599,0,(-1)⟩,
  ⟨3,7758650599,0,(-4)⟩,
  ⟨5,7758650599,0,(-2)⟩,
  ⟨33554435,7758650599,0,(-1)⟩,
  ⟨33554437,7758650599,0,(-4)⟩,
  ⟨33554439,7758650599,0,(-2)⟩,
  ⟨1099511627779,7758650599,0,(-2)⟩,
  ⟨1099511627781,7758650599,0,(-7)⟩,
  ⟨1099511627783,7758650599,0,(-2)⟩,
  ⟨1099545182213,7758650599,0,(-1)⟩,
  ⟨1099545182215,7758650599,0,(-3)⟩,
  ⟨35184372088835,7758650599,0,(-1)⟩,
  ⟨35184372088837,7758650599,0,(-3)⟩,
  ⟨35184372088839,7758650599,0,(-1)⟩,
  ⟨35184405643269,7758650599,0,(-1)⟩,
  ⟨35184405643271,7758650599,0,(-3)⟩,
  ⟨35184405643273,7758650599,0,(-1)⟩,
  ⟨36283883716613,7758650599,0,(-2)⟩,
  ⟨36283883716615,7758650599,0,(-5)⟩,
  ⟨36283883716617,7758650599,0,(-1)⟩,
  ⟨36283917271047,7758650599,0,(-1)⟩,
  ⟨36283917271049,7758650599,0,(-2)⟩,
  ⟨1125899906842627,7758650599,0,(-1)⟩,
  ⟨1125899906842629,7758650599,0,(-3)⟩,
  ⟨1125899940397061,7758650599,0,(-1)⟩,
  ⟨1125899940397063,7758650599,0,(-3)⟩,
  ⟨1126999418470405,7758650599,0,(-1)⟩,
  ⟨1126999418470407,7758650599,0,(-3)⟩,
  ⟨1161084278931461,7758650599,0,(-1)⟩,
  ⟨1161084278931463,7758650599,0,(-2)⟩,
  ⟨1161084312485895,7758650599,0,(-1)⟩,
  ⟨1161084312485897,7758650599,0,(-2)⟩,
  ⟨1162183790559239,7758650599,0,(-1)⟩,
  ⟨1162183790559241,7758650599,0,(-2)⟩,
  ⟨36028797018963971,7758650599,0,(-1)⟩,
  ⟨36028797018963973,7758650599,0,(-3)⟩,
  ⟨36028797018963975,7758650599,0,(-1)⟩,
  ⟨36028797052518405,7758650599,0,(-1)⟩,
  ⟨36028797052518407,7758650599,0,(-3)⟩,
  ⟨36028797052518409,7758650599,0,(-1)⟩,
  ⟨36029896530591749,7758650599,0,(-2)⟩,
  ⟨36029896530591751,7758650599,0,(-5)⟩,
  ⟨36029896530591753,7758650599,0,(-1)⟩,
  ⟨36029896564146183,7758650599,0,(-1)⟩,
  ⟨36029896564146185,7758650599,0,(-2)⟩,
  ⟨36063981391052805,7758650599,0,(-1)⟩,
  ⟨36063981391052807,7758650599,0,(-2)⟩,
  ⟨36063981424607239,7758650599,0,(-1)⟩,
  ⟨36063981424607241,7758650599,0,(-2)⟩,
  ⟨36065080902680583,7758650599,0,(-2)⟩,
  ⟨36065080902680585,7758650599,0,(-3)⟩,
  ⟨36065080936235017,7758650599,0,(-1)⟩,
  ⟨36065080936235019,7758650599,0,(-1)⟩,
  ⟨37154696925806597,7758650599,0,(-1)⟩,
  ⟨37154696925806599,7758650599,0,(-2)⟩,
  ⟨37154696959361031,7758650599,0,(-1)⟩,
  ⟨37154696959361033,7758650599,0,(-2)⟩,
  ⟨37155796437434375,7758650599,0,(-1)⟩,
  ⟨37155796437434377,7758650599,0,(-2)⟩,
  ⟨37189881297895431,7758650599,0,(-1)⟩,
  ⟨37189881297895433,7758650599,0,(-1)⟩,
  ⟨37189881331449865,7758650599,0,(-1)⟩,
  ⟨37189881331449867,7758650599,0,(-1)⟩,
  ⟨37190980809523209,7758650599,0,(-1)⟩,
  ⟨37190980809523211,7758650599,0,(-1)⟩,
  ⟨2305843009213693957,7758650599,0,(-1)⟩,
  ⟨2305843009213693959,7758650599,0,(-2)⟩,
  ⟨2305843009247248391,7758650599,0,(-1)⟩,
  ⟨2305843009247248393,7758650599,0,(-2)⟩,
  ⟨2305844108725321735,7758650599,0,(-1)⟩,
  ⟨2305844108725321737,7758650599,0,(-2)⟩,
  ⟨2305878193585782791,7758650599,0,(-1)⟩,
  ⟨2305878193585782793,7758650599,0,(-1)⟩,
  ⟨2305878193619337225,7758650599,0,(-1)⟩,
  ⟨2305878193619337227,7758650599,0,(-1)⟩,
  ⟨2305879293097410569,7758650599,0,(-1)⟩,
  ⟨2305879293097410571,7758650599,0,(-1)⟩,
  ⟨36893488147419103235,7758650599,0,(-1)⟩,
  ⟨36893488147419103237,7758650599,0,(-3)⟩,
  ⟨36893488147419103239,7758650599,0,(-1)⟩,
  ⟨36893488147452657669,7758650599,0,(-1)⟩,
  ⟨36893488147452657671,7758650599,0,(-3)⟩,
  ⟨36893488147452657673,7758650599,0,(-1)⟩,
  ⟨36893489246930731013,7758650599,0,(-2)⟩,
  ⟨36893489246930731015,7758650599,0,(-5)⟩,
  ⟨36893489246930731017,7758650599,0,(-1)⟩,
  ⟨36893489246964285447,7758650599,0,(-1)⟩,
  ⟨36893489246964285449,7758650599,0,(-2)⟩,
  ⟨36894614047325945861,7758650599,0,(-1)⟩,
  ⟨36894614047325945863,7758650599,0,(-2)⟩,
  ⟨36894614047359500295,7758650599,0,(-1)⟩,
  ⟨36894614047359500297,7758650599,0,(-2)⟩,
  ⟨36894615146837573639,7758650599,0,(-1)⟩,
  ⟨36894615146837573641,7758650599,0,(-2)⟩,
  ⟨36929516944438067205,7758650599,0,(-1)⟩,
  ⟨36929516944438067207,7758650599,0,(-2)⟩,
  ⟨36929516944471621639,7758650599,0,(-1)⟩,
  ⟨36929516944471621641,7758650599,0,(-2)⟩,
  ⟨36929518043949694983,7758650599,0,(-2)⟩,
  ⟨36929518043949694985,7758650599,0,(-3)⟩,
  ⟨36929518043983249417,7758650599,0,(-1)⟩,
  ⟨36929518043983249419,7758650599,0,(-1)⟩,
  ⟨36930642844344909831,7758650599,0,(-1)⟩,
  ⟨36930642844344909833,7758650599,0,(-1)⟩,
  ⟨36930642844378464265,7758650599,0,(-1)⟩,
  ⟨36930642844378464267,7758650599,0,(-1)⟩,
  ⟨36930643943856537609,7758650599,0,(-1)⟩,
  ⟨36930643943856537611,7758650599,0,(-1)⟩,
  ⟨39199331156632797191,7758650599,0,(-1)⟩,
  ⟨39199331156632797193,7758650599,0,(-1)⟩,
  ⟨39199331156666351625,7758650599,0,(-1)⟩,
  ⟨39199331156666351627,7758650599,0,(-1)⟩,
  ⟨39199332256144424969,7758650599,0,(-1)⟩,
  ⟨39199332256144424971,7758650599,0,(-1)⟩,
  ⟨1180591620717411303427,7758650599,0,(-1)⟩,
  ⟨1180591620717411303429,7758650599,0,(-3)⟩,
  ⟨1180591620717411303431,7758650599,0,(-1)⟩,
  ⟨1180591620717444857861,7758650599,0,(-1)⟩,
  ⟨1180591620717444857863,7758650599,0,(-3)⟩,
  ⟨1180591620717444857865,7758650599,0,(-1)⟩,
  ⟨1180591621816922931205,7758650599,0,(-2)⟩,
  ⟨1180591621816922931207,7758650599,0,(-5)⟩,
  ⟨1180591621816922931209,7758650599,0,(-1)⟩,
  ⟨1180591621816956485639,7758650599,0,(-1)⟩,
  ⟨1180591621816956485641,7758650599,0,(-2)⟩,
  ⟨1180591655901783392261,7758650599,0,(-1)⟩,
  ⟨1180591655901783392263,7758650599,0,(-2)⟩,
  ⟨1180591655901816946695,7758650599,0,(-1)⟩,
  ⟨1180591655901816946697,7758650599,0,(-2)⟩,
  ⟨1180591657001295020039,7758650599,0,(-2)⟩,
  ⟨1180591657001295020041,7758650599,0,(-3)⟩,
  ⟨1180591657001328574473,7758650599,0,(-1)⟩,
  ⟨1180591657001328574475,7758650599,0,(-1)⟩,
  ⟨1180592746617318146053,7758650599,0,(-1)⟩,
  ⟨1180592746617318146055,7758650599,0,(-2)⟩,
  ⟨1180592746617351700487,7758650599,0,(-1)⟩,
  ⟨1180592746617351700489,7758650599,0,(-2)⟩,
  ⟨1180592747716829773831,7758650599,0,(-1)⟩,
  ⟨1180592747716829773833,7758650599,0,(-2)⟩,
  ⟨1180592781801690234887,7758650599,0,(-1)⟩,
  ⟨1180592781801690234889,7758650599,0,(-1)⟩,
  ⟨1180592781801723789321,7758650599,0,(-1)⟩,
  ⟨1180592781801723789323,7758650599,0,(-1)⟩,
  ⟨1180592782901201862665,7758650599,0,(-1)⟩,
  ⟨1180592782901201862667,7758650599,0,(-1)⟩,
  ⟨1217485108864830406661,7758650599,0,(-1)⟩,
  ⟨1217485108864830406663,7758650599,0,(-2)⟩,
  ⟨1217485108864863961095,7758650599,0,(-1)⟩,
  ⟨1217485108864863961097,7758650599,0,(-2)⟩,
  ⟨1217485109964342034439,7758650599,0,(-2)⟩,
  ⟨1217485109964342034441,7758650599,0,(-3)⟩,
  ⟨1217485109964375588873,7758650599,0,(-1)⟩,
  ⟨1217485109964375588875,7758650599,0,(-1)⟩,
  ⟨1217486234764737249287,7758650599,0,(-1)⟩,
  ⟨1217486234764737249289,7758650599,0,(-1)⟩,
  ⟨1217486234764770803721,7758650599,0,(-1)⟩,
  ⟨1217486234764770803723,7758650599,0,(-1)⟩,
  ⟨1217486235864248877065,7758650599,0,(-1)⟩,
  ⟨1217486235864248877067,7758650599,0,(-1)⟩,
  ⟨75557863725914323419141,7758650599,0,1⟩,
  ⟨75557863725914323419143,7758650599,0,2⟩,
  ⟨75557863725914356973575,7758650599,0,1⟩,
  ⟨75557863725914356973577,7758650599,0,2⟩,
  ⟨75557863727013835046919,7758650599,0,2⟩,
  ⟨75557863727013835046921,7758650599,0,3⟩,
  ⟨75557863727013868601353,7758650599,0,1⟩,
  ⟨75557863727013868601355,7758650599,0,1⟩,
  ⟨75557864851814230261767,7758650599,0,1⟩,
  ⟨75557864851814230261769,7758650599,0,1⟩,
  ⟨75557864851814263816201,7758650599,0,1⟩,
  ⟨75557864851814263816203,7758650599,0,1⟩,
  ⟨75557864852913741889545,7758650599,0,1⟩,
  ⟨75557864852913741889547,7758650599,0,1⟩,
  ⟨1152921504606846982,7792205031,0,(-1)⟩,
  ⟨1152921504640401416,7792205031,0,(-1)⟩,
  ⟨1152922604118474760,7792205031,0,(-1)⟩,
  ⟨1152956688978935816,7792205031,0,(-1)⟩,
  ⟨1152956689012490250,7792205031,0,(-1)⟩,
  ⟨1152957788490563594,7792205031,0,(-1)⟩,
  ⟨38046409652025950216,7792205031,0,(-1)⟩,
  ⟨38046409652059504650,7792205031,0,(-1)⟩,
  ⟨38046410751537577994,7792205031,0,(-1)⟩,
  ⟨37780084785561280184330,8798805223,0,(-1)⟩,
  ⟨37780084784461768556552,8798837991,0,(-1)⟩,
  ⟨37780084784461802110986,8798837991,0,(-1)⟩,
  ⟨37780084785561280184330,8798837991,0,(-1)⟩,
  ⟨37778931864056673337353,8832359655,0,(-1)⟩,
  ⟨37778931862957161709573,8832392423,0,(-1)⟩,
  ⟨37778931862957161709575,8832392423,0,(-1)⟩,
  ⟨37778931862957195264007,8832392423,0,(-1)⟩,
  ⟨37778931862957195264009,8832392423,0,(-1)⟩,
  ⟨37778931864056673337351,8832392423,0,(-2)⟩,
  ⟨37778931864056673337353,8832392423,0,(-1)⟩,
  ⟨37778931864056706891785,8832392423,0,(-1)⟩,
  ⟨37778932988857068552199,8832392423,0,(-1)⟩,
  ⟨37778932988857102106633,8832392423,0,(-1)⟩,
  ⟨37778932989956580179977,8832392423,0,(-1)⟩],[7, 6, 0, 0, 0, 0, 0],false⟩
def pathBFirstSlackPureMemoNode19 : PureFullMemoNode := ⟨[2, 3, 4, 8, 9, 10, 11],[0, 2, 3, 4, 8, 10, 11],[⟨37778931898141533798409,6683860199,0,(-1)⟩,
  ⟨37778931862957161709575,6684908775,0,(-1)⟩,
  ⟨37778931862991521447945,6684908775,0,(-1)⟩,
  ⟨37778931898141533798409,6684908775,0,(-1)⟩,
  ⟨37780084819646140645384,6717414631,0,(-1)⟩,
  ⟨37780084819646140645386,6717414631,0,(-1)⟩,
  ⟨37780084784461768556552,6718463207,0,(-1)⟩,
  ⟨37780084784496128294922,6718463207,0,(-1)⟩,
  ⟨37780084819646140645386,6718463207,0,(-1)⟩,
  ⟨35184372088839,7757602023,0,(-1)⟩,
  ⟨36063981391052809,7757602023,0,(-1)⟩,
  ⟨1180591655901783392265,7757602023,0,(-1)⟩,
  ⟨3,7758650599,0,(-1)⟩,
  ⟨5,7758650599,0,(-2)⟩,
  ⟨34359738373,7758650599,0,(-1)⟩,
  ⟨34359738375,7758650599,0,(-2)⟩,
  ⟨35184372088837,7758650599,0,(-2)⟩,
  ⟨35184372088839,7758650599,0,(-3)⟩,
  ⟨35218731827207,7758650599,0,(-1)⟩,
  ⟨35218731827209,7758650599,0,(-1)⟩,
  ⟨36028797018963973,7758650599,0,(-1)⟩,
  ⟨36028797018963975,7758650599,0,(-1)⟩,
  ⟨36028831378702343,7758650599,0,(-1)⟩,
  ⟨36028831378702345,7758650599,0,(-1)⟩,
  ⟨36063981391052807,7758650599,0,(-2)⟩,
  ⟨36063981391052809,7758650599,0,(-1)⟩,
  ⟨36064015750791177,7758650599,0,(-1)⟩,
  ⟨36893488147419103237,7758650599,0,(-1)⟩,
  ⟨36893488147419103239,7758650599,0,(-1)⟩,
  ⟨36893488181778841607,7758650599,0,(-1)⟩,
  ⟨36893488181778841609,7758650599,0,(-1)⟩,
  ⟨36893523331791192071,7758650599,0,(-1)⟩,
  ⟨36893523331791192073,7758650599,0,(-1)⟩,
  ⟨36929516944438067207,7758650599,0,(-1)⟩,
  ⟨36929516978797805577,7758650599,0,(-1)⟩,
  ⟨36929552128810156041,7758650599,0,(-1)⟩,
  ⟨1180591620717411303429,7758650599,0,(-1)⟩,
  ⟨1180591620717411303431,7758650599,0,(-1)⟩,
  ⟨1180591620751771041799,7758650599,0,(-1)⟩,
  ⟨1180591620751771041801,7758650599,0,(-1)⟩,
  ⟨1180591655901783392263,7758650599,0,(-2)⟩,
  ⟨1180591655901783392265,7758650599,0,(-1)⟩,
  ⟨1180591655936143130633,7758650599,0,(-1)⟩,
  ⟨1217485108864830406663,7758650599,0,(-1)⟩,
  ⟨1217485108899190145033,7758650599,0,(-1)⟩,
  ⟨1217485144049202495497,7758650599,0,(-1)⟩,
  ⟨75557863725914323419143,7758650599,0,1⟩,
  ⟨75557863725948683157513,7758650599,0,1⟩,
  ⟨75557863761098695507977,7758650599,0,1⟩,
  ⟨1152956688978935816,7791156455,0,1⟩,
  ⟨1152921504606846982,7792205031,0,(-1)⟩,
  ⟨1152921538966585352,7792205031,0,(-1)⟩,
  ⟨1152956688978935816,7792205031,0,(-2)⟩,
  ⟨1152956723338674186,7792205031,0,(-1)⟩,
  ⟨38046409652025950216,7792205031,0,(-1)⟩,
  ⟨38046409686385688586,7792205031,0,(-1)⟩,
  ⟨38046444836398039050,7792205031,0,(-1)⟩,
  ⟨37778931862957161709575,8832392423,0,(-1)⟩,
  ⟨37778931862991521447945,8832392423,0,(-1)⟩,
  ⟨37778931898141533798409,8832392423,0,(-1)⟩],[0, 0, 0, 0, 0, 0, 0],true⟩
def pathBFirstSlackPureMemoNode20 : PureFullMemoNode := ⟨[2, 3, 4, 8, 9, 10, 11],[1, 2, 3, 4, 8, 10, 11],[],[0, 0, 0, 0, 0, 0, 0],true⟩
def pathBFirstSlackPureMemoNode21 : PureFullMemoNode := ⟨[2, 3, 4, 8, 9, 10, 11],[1, 2, 4, 7, 8, 10, 11],[],[0, 0, 0, 0, 0, 0, 0],true⟩
def pathBFirstSlackPureMemoNode22 : PureFullMemoNode := ⟨[2, 3, 4, 8, 9, 10, 11],[1, 2, 4, 8, 9, 10, 11],[],[0, 0, 0, 0, 0, 0, 0],true⟩
def pathBFirstSlackPureMemoNode23 : PureFullMemoNode := ⟨[2, 3, 4, 8, 9, 10, 11],[2, 3, 4, 7, 8, 10, 11],[⟨37778931899241045426186,6683827431,(-1),0⟩,
  ⟨37778931864056673337350,6684876007,(-1),0⟩,
  ⟨37778931864056673337352,6684876007,(-2),0⟩,
  ⟨37778931864091033075720,6684876007,(-1),0⟩,
  ⟨37778931864091033075722,6684876007,(-1),0⟩,
  ⟨37778931899241045426184,6684876007,(-1),0⟩,
  ⟨37778931899241045426186,6684876007,(-1),0⟩,
  ⟨36283883716616,7757569255,(-1),0⟩,
  ⟨36065080902680586,7757569255,(-1),0⟩,
  ⟨1180591657001295020042,7757569255,(-1),0⟩,
  ⟨1099511627778,7758617831,(-1),0⟩,
  ⟨1099511627780,7758617831,(-5),0⟩,
  ⟨1099511627782,7758617831,(-5),0⟩,
  ⟨1133871366148,7758617831,(-1),0⟩,
  ⟨1133871366150,7758617831,(-4),0⟩,
  ⟨1133871366152,7758617831,(-2),0⟩,
  ⟨36283883716612,7758617831,(-2),0⟩,
  ⟨36283883716614,7758617831,(-8),0⟩,
  ⟨36283883716616,7758617831,(-5),0⟩,
  ⟨36318243454982,7758617831,(-1),0⟩,
  ⟨36318243454984,7758617831,(-3),0⟩,
  ⟨36318243454986,7758617831,(-1),0⟩,
  ⟨36029896530591748,7758617831,(-1),0⟩,
  ⟨36029896530591750,7758617831,(-4),0⟩,
  ⟨36029896530591752,7758617831,(-3),0⟩,
  ⟨36029930890330118,7758617831,(-1),0⟩,
  ⟨36029930890330120,7758617831,(-3),0⟩,
  ⟨36029930890330122,7758617831,(-1),0⟩,
  ⟨36065080902680582,7758617831,(-2),0⟩,
  ⟨36065080902680584,7758617831,(-6),0⟩,
  ⟨36065080902680586,7758617831,(-2),0⟩,
  ⟨36065115262418952,7758617831,(-1),0⟩,
  ⟨36065115262418954,7758617831,(-2),0⟩,
  ⟨36893489246930731012,7758617831,(-1),0⟩,
  ⟨36893489246930731014,7758617831,(-4),0⟩,
  ⟨36893489246930731016,7758617831,(-3),0⟩,
  ⟨36893489281290469382,7758617831,(-1),0⟩,
  ⟨36893489281290469384,7758617831,(-3),0⟩,
  ⟨36893489281290469386,7758617831,(-1),0⟩,
  ⟨36893524431302819846,7758617831,(-1),0⟩,
  ⟨36893524431302819848,7758617831,(-3),0⟩,
  ⟨36893524431302819850,7758617831,(-1),0⟩,
  ⟨36929518043949694982,7758617831,(-1),0⟩,
  ⟨36929518043949694984,7758617831,(-3),0⟩,
  ⟨36929518043949694986,7758617831,(-1),0⟩,
  ⟨36929518078309433352,7758617831,(-1),0⟩,
  ⟨36929518078309433354,7758617831,(-2),0⟩,
  ⟨36929553228321783816,7758617831,(-1),0⟩,
  ⟨36929553228321783818,7758617831,(-2),0⟩,
  ⟨1180591621816922931204,7758617831,(-1),0⟩,
  ⟨1180591621816922931206,7758617831,(-4),0⟩,
  ⟨1180591621816922931208,7758617831,(-3),0⟩,
  ⟨1180591621851282669574,7758617831,(-1),0⟩,
  ⟨1180591621851282669576,7758617831,(-3),0⟩,
  ⟨1180591621851282669578,7758617831,(-1),0⟩,
  ⟨1180591657001295020038,7758617831,(-2),0⟩,
  ⟨1180591657001295020040,7758617831,(-6),0⟩,
  ⟨1180591657001295020042,7758617831,(-2),0⟩,
  ⟨1180591657035654758408,7758617831,(-1),0⟩,
  ⟨1180591657035654758410,7758617831,(-2),0⟩,
  ⟨1217485109964342034438,7758617831,(-1),0⟩,
  ⟨1217485109964342034440,7758617831,(-3),0⟩,
  ⟨1217485109964342034442,7758617831,(-1),0⟩,
  ⟨1217485109998701772808,7758617831,(-1),0⟩,
  ⟨1217485109998701772810,7758617831,(-2),0⟩,
  ⟨1217485145148714123272,7758617831,(-1),0⟩,
  ⟨1217485145148714123274,7758617831,(-2),0⟩,
  ⟨75557863727013835046918,7758617831,1,0⟩,
  ⟨75557863727013835046920,7758617831,3,0⟩,
  ⟨75557863727013835046922,7758617831,1,0⟩,
  ⟨75557863727048194785288,7758617831,1,0⟩,
  ⟨75557863727048194785290,7758617831,2,0⟩,
  ⟨75557863762198207135752,7758617831,1,0⟩,
  ⟨75557863762198207135754,7758617831,2,0⟩,
  ⟨36283883716616,7759666407,(-1),0⟩,
  ⟨36065080902680586,7759666407,(-1),0⟩,
  ⟨1180591657001295020042,7759666407,(-1),0⟩,
  ⟨37778931864056673337350,8832359655,(-1),0⟩,
  ⟨37778931864056673337352,8832359655,(-2),0⟩,
  ⟨37778931864091033075720,8832359655,(-1),0⟩,
  ⟨37778931864091033075722,8832359655,(-1),0⟩,
  ⟨37778931899241045426184,8832359655,(-1),0⟩,
  ⟨37778931899241045426186,8832359655,(-1),0⟩,
  ⟨37778931899241045426186,8833408231,(-1),0⟩],[16, 15, 14, 0, 0, 0, 0],false⟩
def pathBFirstSlackPureMemoNode24 : PureFullMemoNode := ⟨[2, 3, 4, 8, 9, 10, 11],[2, 3, 4, 8, 9, 10, 11],[⟨37778931898141533798408,6683860199,1,0⟩,
  ⟨37778931899241045426186,6683860199,1,0⟩,
  ⟨37778933024041440641034,6683860199,1,0⟩,
  ⟨37778931862957161709572,6684908775,1,0⟩,
  ⟨37778931862957161709574,6684908775,3,0⟩,
  ⟨37778931862957161709576,6684908775,1,0⟩,
  ⟨37778931862991521447942,6684908775,1,0⟩,
  ⟨37778931862991521447944,6684908775,2,0⟩,
  ⟨37778931864056673337350,6684908775,1,0⟩,
  ⟨37778931864056673337352,6684908775,2,0⟩,
  ⟨37778931864091033075720,6684908775,1,0⟩,
  ⟨37778931864091033075722,6684908775,1,0⟩,
  ⟨37778931898141533798406,6684908775,1,0⟩,
  ⟨37778931898141533798408,6684908775,2,0⟩,
  ⟨37778931899241045426184,6684908775,1,0⟩,
  ⟨37778931899241045426186,6684908775,1,0⟩,
  ⟨37778932988857068552198,6684908775,1,0⟩,
  ⟨37778932988857068552200,6684908775,2,0⟩,
  ⟨37778932988891428290568,6684908775,1,0⟩,
  ⟨37778932988891428290570,6684908775,1,0⟩,
  ⟨37778933024041440641032,6684908775,1,0⟩,
  ⟨37778933024041440641034,6684908775,1,0⟩,
  ⟨37780084819646140645385,6717414631,(-1),0⟩,
  ⟨37780084784461768556551,6718463207,1,0⟩,
  ⟨37780084784461768556553,6718463207,1,0⟩,
  ⟨37780084784496128294921,6718463207,1,0⟩,
  ⟨37780084819646140645385,6718463207,1,0⟩,
  ⟨1152921504606846981,7725096167,1,0⟩,
  ⟨1152921504606846983,7725096167,1,0⟩,
  ⟨1152921538966585351,7725096167,1,0⟩,
  ⟨1152956688978935815,7725096167,2,0⟩,
  ⟨1152956688978935817,7725096167,1,0⟩,
  ⟨1152956723338674185,7725096167,1,0⟩,
  ⟨38046409652025950215,7725096167,1,0⟩,
  ⟨38046409652025950217,7725096167,1,0⟩,
  ⟨38046409686385688585,7725096167,1,0⟩,
  ⟨38046444836398039049,7725096167,1,0⟩,
  ⟨1152956688978935817,7726144743,1,0⟩,
  ⟨35184372088838,7757602023,1,0⟩,
  ⟨36283883716616,7757602023,1,0⟩,
  ⟨1161084278931464,7757602023,1,0⟩,
  ⟨36063981391052808,7757602023,1,0⟩,
  ⟨36065080902680586,7757602023,1,0⟩,
  ⟨37189881297895434,7757602023,1,0⟩,
  ⟨2305878193585782794,7757602023,1,0⟩,
  ⟨1180591655901783392264,7757602023,1,0⟩,
  ⟨1180591657001295020042,7757602023,1,0⟩,
  ⟨1180592781801690234890,7757602023,1,0⟩,
  ⟨0,7758650599,1,0⟩,
  ⟨2,7758650599,6,0⟩,
  ⟨4,7758650599,8,0⟩,
  ⟨6,7758650599,2,0⟩,
  ⟨34359738370,7758650599,1,0⟩,
  ⟨34359738372,7758650599,5,0⟩,
  ⟨34359738374,7758650599,4,0⟩,
  ⟨1099511627778,7758650599,1,0⟩,
  ⟨1099511627780,7758650599,5,0⟩,
  ⟨1099511627782,7758650599,5,0⟩,
  ⟨1133871366148,7758650599,1,0⟩,
  ⟨1133871366150,7758650599,4,0⟩,
  ⟨1133871366152,7758650599,2,0⟩,
  ⟨35184372088834,7758650599,2,0⟩,
  ⟨35184372088836,7758650599,10,0⟩,
  ⟨35184372088838,7758650599,9,0⟩,
  ⟨35184372088840,7758650599,1,0⟩,
  ⟨35218731827204,7758650599,1,0⟩,
  ⟨35218731827206,7758650599,4,0⟩,
  ⟨35218731827208,7758650599,2,0⟩,
  ⟨36283883716612,7758650599,2,0⟩,
  ⟨36283883716614,7758650599,8,0⟩,
  ⟨36283883716616,7758650599,5,0⟩,
  ⟨36318243454982,7758650599,1,0⟩,
  ⟨36318243454984,7758650599,3,0⟩,
  ⟨36318243454986,7758650599,1,0⟩,
  ⟨1125899906842626,7758650599,1,0⟩,
  ⟨1125899906842628,7758650599,5,0⟩,
  ⟨1125899906842630,7758650599,5,0⟩,
  ⟨1125934266580996,7758650599,1,0⟩,
  ⟨1125934266580998,7758650599,4,0⟩,
  ⟨1125934266581000,7758650599,2,0⟩,
  ⟨1161084278931460,7758650599,2,0⟩,
  ⟨1161084278931462,7758650599,8,0⟩,
  ⟨1161084278931464,7758650599,5,0⟩,
  ⟨1161118638669830,7758650599,1,0⟩,
  ⟨1161118638669832,7758650599,3,0⟩,
  ⟨1161118638669834,7758650599,1,0⟩,
  ⟨36028797018963970,7758650599,1,0⟩,
  ⟨36028797018963972,7758650599,5,0⟩,
  ⟨36028797018963974,7758650599,5,0⟩,
  ⟨36028797018963976,7758650599,1,0⟩,
  ⟨36028831378702340,7758650599,1,0⟩,
  ⟨36028831378702342,7758650599,4,0⟩,
  ⟨36028831378702344,7758650599,2,0⟩,
  ⟨36029896530591748,7758650599,1,0⟩,
  ⟨36029896530591750,7758650599,4,0⟩,
  ⟨36029896530591752,7758650599,3,0⟩,
  ⟨36029930890330118,7758650599,1,0⟩,
  ⟨36029930890330120,7758650599,3,0⟩,
  ⟨36029930890330122,7758650599,1,0⟩,
  ⟨36063981391052804,7758650599,2,0⟩,
  ⟨36063981391052806,7758650599,8,0⟩,
  ⟨36063981391052808,7758650599,4,0⟩,
  ⟨36064015750791174,7758650599,1,0⟩,
  ⟨36064015750791176,7758650599,3,0⟩,
  ⟨36065080902680582,7758650599,2,0⟩,
  ⟨36065080902680584,7758650599,6,0⟩,
  ⟨36065080902680586,7758650599,2,0⟩,
  ⟨36065115262418952,7758650599,1,0⟩,
  ⟨36065115262418954,7758650599,2,0⟩,
  ⟨37154696925806596,7758650599,1,0⟩,
  ⟨37154696925806598,7758650599,4,0⟩,
  ⟨37154696925806600,7758650599,3,0⟩,
  ⟨37154731285544966,7758650599,1,0⟩,
  ⟨37154731285544968,7758650599,3,0⟩,
  ⟨37154731285544970,7758650599,1,0⟩,
  ⟨37189881297895430,7758650599,2,0⟩,
  ⟨37189881297895432,7758650599,6,0⟩,
  ⟨37189881297895434,7758650599,2,0⟩,
  ⟨37189915657633800,7758650599,1,0⟩,
  ⟨37189915657633802,7758650599,2,0⟩,
  ⟨2305843009213693956,7758650599,1,0⟩,
  ⟨2305843009213693958,7758650599,4,0⟩,
  ⟨2305843009213693960,7758650599,3,0⟩,
  ⟨2305843043573432326,7758650599,1,0⟩,
  ⟨2305843043573432328,7758650599,3,0⟩,
  ⟨2305843043573432330,7758650599,1,0⟩,
  ⟨2305878193585782790,7758650599,2,0⟩,
  ⟨2305878193585782792,7758650599,6,0⟩,
  ⟨2305878193585782794,7758650599,2,0⟩,
  ⟨2305878227945521160,7758650599,1,0⟩,
  ⟨2305878227945521162,7758650599,2,0⟩,
  ⟨36893488147419103234,7758650599,1,0⟩,
  ⟨36893488147419103236,7758650599,5,0⟩,
  ⟨36893488147419103238,7758650599,5,0⟩,
  ⟨36893488147419103240,7758650599,1,0⟩,
  ⟨36893488181778841604,7758650599,1,0⟩,
  ⟨36893488181778841606,7758650599,4,0⟩,
  ⟨36893488181778841608,7758650599,2,0⟩,
  ⟨36893489246930731012,7758650599,1,0⟩,
  ⟨36893489246930731014,7758650599,4,0⟩,
  ⟨36893489246930731016,7758650599,3,0⟩,
  ⟨36893489281290469382,7758650599,1,0⟩,
  ⟨36893489281290469384,7758650599,3,0⟩,
  ⟨36893489281290469386,7758650599,1,0⟩,
  ⟨36893523331791192068,7758650599,1,0⟩,
  ⟨36893523331791192070,7758650599,4,0⟩,
  ⟨36893523331791192072,7758650599,2,0⟩,
  ⟨36893524431302819846,7758650599,1,0⟩,
  ⟨36893524431302819848,7758650599,3,0⟩,
  ⟨36893524431302819850,7758650599,1,0⟩,
  ⟨36894614047325945860,7758650599,1,0⟩,
  ⟨36894614047325945862,7758650599,4,0⟩,
  ⟨36894614047325945864,7758650599,3,0⟩,
  ⟨36894614081685684230,7758650599,1,0⟩,
  ⟨36894614081685684232,7758650599,3,0⟩,
  ⟨36894614081685684234,7758650599,1,0⟩,
  ⟨36894649231698034694,7758650599,1,0⟩,
  ⟨36894649231698034696,7758650599,3,0⟩,
  ⟨36894649231698034698,7758650599,1,0⟩,
  ⟨36929516944438067204,7758650599,1,0⟩,
  ⟨36929516944438067206,7758650599,4,0⟩,
  ⟨36929516944438067208,7758650599,2,0⟩,
  ⟨36929516978797805574,7758650599,1,0⟩,
  ⟨36929516978797805576,7758650599,3,0⟩,
  ⟨36929518043949694982,7758650599,1,0⟩,
  ⟨36929518043949694984,7758650599,3,0⟩,
  ⟨36929518043949694986,7758650599,1,0⟩,
  ⟨36929518078309433352,7758650599,1,0⟩,
  ⟨36929518078309433354,7758650599,2,0⟩,
  ⟨36929552128810156038,7758650599,1,0⟩,
  ⟨36929552128810156040,7758650599,3,0⟩,
  ⟨36929553228321783816,7758650599,1,0⟩,
  ⟨36929553228321783818,7758650599,2,0⟩,
  ⟨36930642844344909830,7758650599,1,0⟩,
  ⟨36930642844344909832,7758650599,3,0⟩,
  ⟨36930642844344909834,7758650599,1,0⟩,
  ⟨36930642878704648200,7758650599,1,0⟩,
  ⟨36930642878704648202,7758650599,2,0⟩,
  ⟨36930678028716998664,7758650599,1,0⟩,
  ⟨36930678028716998666,7758650599,2,0⟩,
  ⟨39199331156632797190,7758650599,1,0⟩,
  ⟨39199331156632797192,7758650599,3,0⟩,
  ⟨39199331156632797194,7758650599,1,0⟩,
  ⟨39199331190992535560,7758650599,1,0⟩,
  ⟨39199331190992535562,7758650599,2,0⟩,
  ⟨39199366341004886024,7758650599,1,0⟩,
  ⟨39199366341004886026,7758650599,2,0⟩,
  ⟨1180591620717411303426,7758650599,1,0⟩,
  ⟨1180591620717411303428,7758650599,5,0⟩,
  ⟨1180591620717411303430,7758650599,5,0⟩,
  ⟨1180591620717411303432,7758650599,1,0⟩,
  ⟨1180591620751771041796,7758650599,1,0⟩,
  ⟨1180591620751771041798,7758650599,4,0⟩,
  ⟨1180591620751771041800,7758650599,2,0⟩,
  ⟨1180591621816922931204,7758650599,1,0⟩,
  ⟨1180591621816922931206,7758650599,4,0⟩,
  ⟨1180591621816922931208,7758650599,3,0⟩,
  ⟨1180591621851282669574,7758650599,1,0⟩,
  ⟨1180591621851282669576,7758650599,3,0⟩,
  ⟨1180591621851282669578,7758650599,1,0⟩,
  ⟨1180591655901783392260,7758650599,2,0⟩,
  ⟨1180591655901783392262,7758650599,8,0⟩,
  ⟨1180591655901783392264,7758650599,4,0⟩,
  ⟨1180591655936143130630,7758650599,1,0⟩,
  ⟨1180591655936143130632,7758650599,3,0⟩,
  ⟨1180591657001295020038,7758650599,2,0⟩,
  ⟨1180591657001295020040,7758650599,6,0⟩,
  ⟨1180591657001295020042,7758650599,2,0⟩,
  ⟨1180591657035654758408,7758650599,1,0⟩,
  ⟨1180591657035654758410,7758650599,2,0⟩,
  ⟨1180592746617318146052,7758650599,1,0⟩,
  ⟨1180592746617318146054,7758650599,4,0⟩,
  ⟨1180592746617318146056,7758650599,3,0⟩,
  ⟨1180592746651677884422,7758650599,1,0⟩,
  ⟨1180592746651677884424,7758650599,3,0⟩,
  ⟨1180592746651677884426,7758650599,1,0⟩,
  ⟨1180592781801690234886,7758650599,2,0⟩,
  ⟨1180592781801690234888,7758650599,6,0⟩,
  ⟨1180592781801690234890,7758650599,2,0⟩,
  ⟨1180592781836049973256,7758650599,1,0⟩,
  ⟨1180592781836049973258,7758650599,2,0⟩,
  ⟨1217485108864830406660,7758650599,1,0⟩,
  ⟨1217485108864830406662,7758650599,4,0⟩,
  ⟨1217485108864830406664,7758650599,2,0⟩,
  ⟨1217485108899190145030,7758650599,1,0⟩,
  ⟨1217485108899190145032,7758650599,3,0⟩,
  ⟨1217485109964342034438,7758650599,1,0⟩,
  ⟨1217485109964342034440,7758650599,3,0⟩,
  ⟨1217485109964342034442,7758650599,1,0⟩,
  ⟨1217485109998701772808,7758650599,1,0⟩,
  ⟨1217485109998701772810,7758650599,2,0⟩,
  ⟨1217485144049202495494,7758650599,1,0⟩,
  ⟨1217485144049202495496,7758650599,3,0⟩,
  ⟨1217485145148714123272,7758650599,1,0⟩,
  ⟨1217485145148714123274,7758650599,2,0⟩,
  ⟨1217486234764737249286,7758650599,1,0⟩,
  ⟨1217486234764737249288,7758650599,3,0⟩,
  ⟨1217486234764737249290,7758650599,1,0⟩,
  ⟨1217486234799096987656,7758650599,1,0⟩,
  ⟨1217486234799096987658,7758650599,2,0⟩,
  ⟨1217486269949109338120,7758650599,1,0⟩,
  ⟨1217486269949109338122,7758650599,2,0⟩,
  ⟨75557863725914323419140,7758650599,(-1),0⟩,
  ⟨75557863725914323419142,7758650599,(-4),0⟩,
  ⟨75557863725914323419144,7758650599,(-2),0⟩,
  ⟨75557863725948683157510,7758650599,(-1),0⟩,
  ⟨75557863725948683157512,7758650599,(-3),0⟩,
  ⟨75557863727013835046918,7758650599,(-1),0⟩,
  ⟨75557863727013835046920,7758650599,(-3),0⟩,
  ⟨75557863727013835046922,7758650599,(-1),0⟩,
  ⟨75557863727048194785288,7758650599,(-1),0⟩,
  ⟨75557863727048194785290,7758650599,(-2),0⟩,
  ⟨75557863761098695507974,7758650599,(-1),0⟩,
  ⟨75557863761098695507976,7758650599,(-3),0⟩,
  ⟨75557863762198207135752,7758650599,(-1),0⟩,
  ⟨75557863762198207135754,7758650599,(-2),0⟩,
  ⟨75557864851814230261766,7758650599,(-1),0⟩,
  ⟨75557864851814230261768,7758650599,(-3),0⟩,
  ⟨75557864851814230261770,7758650599,(-1),0⟩,
  ⟨75557864851848590000136,7758650599,(-1),0⟩,
  ⟨75557864851848590000138,7758650599,(-2),0⟩,
  ⟨75557864886998602350600,7758650599,(-1),0⟩,
  ⟨75557864886998602350602,7758650599,(-2),0⟩,
  ⟨35184372088838,7759699175,1,0⟩,
  ⟨36283883716616,7759699175,1,0⟩,
  ⟨1161084278931464,7759699175,1,0⟩,
  ⟨36063981391052808,7759699175,1,0⟩,
  ⟨36065080902680586,7759699175,1,0⟩,
  ⟨37189881297895434,7759699175,1,0⟩,
  ⟨2305878193585782794,7759699175,1,0⟩,
  ⟨1180591655901783392264,7759699175,1,0⟩,
  ⟨1180591657001295020042,7759699175,1,0⟩,
  ⟨1180592781801690234890,7759699175,1,0⟩,
  ⟨1152956688978935817,7791156455,1,0⟩,
  ⟨1152921504606846981,7792205031,1,0⟩,
  ⟨1152921504606846983,7792205031,1,0⟩,
  ⟨1152921538966585351,7792205031,1,0⟩,
  ⟨1152956688978935815,7792205031,2,0⟩,
  ⟨1152956688978935817,7792205031,1,0⟩,
  ⟨1152956723338674185,7792205031,1,0⟩,
  ⟨38046409652025950215,7792205031,1,0⟩,
  ⟨38046409652025950217,7792205031,1,0⟩,
  ⟨38046409686385688585,7792205031,1,0⟩,
  ⟨38046444836398039049,7792205031,1,0⟩,
  ⟨37780084784461768556551,8798837991,1,0⟩,
  ⟨37780084784461768556553,8798837991,1,0⟩,
  ⟨37780084784496128294921,8798837991,1,0⟩,
  ⟨37780084819646140645385,8798837991,1,0⟩,
  ⟨37780084819646140645385,8799886567,(-1),0⟩,
  ⟨37778931862957161709572,8832392423,1,0⟩,
  ⟨37778931862957161709574,8832392423,3,0⟩,
  ⟨37778931862957161709576,8832392423,1,0⟩,
  ⟨37778931862991521447942,8832392423,1,0⟩,
  ⟨37778931862991521447944,8832392423,2,0⟩,
  ⟨37778931864056673337350,8832392423,1,0⟩,
  ⟨37778931864056673337352,8832392423,2,0⟩,
  ⟨37778931864091033075720,8832392423,1,0⟩,
  ⟨37778931864091033075722,8832392423,1,0⟩,
  ⟨37778931898141533798406,8832392423,1,0⟩,
  ⟨37778931898141533798408,8832392423,2,0⟩,
  ⟨37778931899241045426184,8832392423,1,0⟩,
  ⟨37778931899241045426186,8832392423,1,0⟩,
  ⟨37778932988857068552198,8832392423,1,0⟩,
  ⟨37778932988857068552200,8832392423,2,0⟩,
  ⟨37778932988891428290568,8832392423,1,0⟩,
  ⟨37778932988891428290570,8832392423,1,0⟩,
  ⟨37778933024041440641032,8832392423,1,0⟩,
  ⟨37778933024041440641034,8832392423,1,0⟩,
  ⟨37778931898141533798408,8833440999,1,0⟩,
  ⟨37778931899241045426186,8833440999,1,0⟩,
  ⟨37778933024041440641034,8833440999,1,0⟩],[10, 9, 0, 8, 0, 0, 0],false⟩
def pathBFirstSlackPureMemoNode25 : PureFullMemoNode := ⟨[0, 2, 3, 4, 8, 9, 10, 11],[1, 2, 3, 4, 7, 8, 10, 11],[⟨37778931899241045426187,7792206088,0,(-1)⟩,
  ⟨37778931864056673337351,7793254664,0,(-1)⟩,
  ⟨37778931864056673337353,7793254664,0,(-2)⟩,
  ⟨37778931864091033075721,7793254664,0,(-1)⟩,
  ⟨37778931864091033075723,7793254664,0,(-1)⟩,
  ⟨37778931899241045426185,7793254664,0,(-1)⟩,
  ⟨37778931899241045426187,7793254664,0,(-1)⟩,
  ⟨36283883716617,8865947912,0,(-1)⟩,
  ⟨36065080902680587,8865947912,0,(-1)⟩,
  ⟨1180591657001295020043,8865947912,0,(-1)⟩,
  ⟨1099511627779,8866996488,0,(-1)⟩,
  ⟨1099511627781,8866996488,0,(-5)⟩,
  ⟨1099511627783,8866996488,0,(-5)⟩,
  ⟨1133871366149,8866996488,0,(-1)⟩,
  ⟨1133871366151,8866996488,0,(-4)⟩,
  ⟨1133871366153,8866996488,0,(-2)⟩,
  ⟨36283883716613,8866996488,0,(-2)⟩,
  ⟨36283883716615,8866996488,0,(-8)⟩,
  ⟨36283883716617,8866996488,0,(-5)⟩,
  ⟨36318243454983,8866996488,0,(-1)⟩,
  ⟨36318243454985,8866996488,0,(-3)⟩,
  ⟨36318243454987,8866996488,0,(-1)⟩,
  ⟨36029896530591749,8866996488,0,(-1)⟩,
  ⟨36029896530591751,8866996488,0,(-4)⟩,
  ⟨36029896530591753,8866996488,0,(-3)⟩,
  ⟨36029930890330119,8866996488,0,(-1)⟩,
  ⟨36029930890330121,8866996488,0,(-3)⟩,
  ⟨36029930890330123,8866996488,0,(-1)⟩,
  ⟨36065080902680583,8866996488,0,(-2)⟩,
  ⟨36065080902680585,8866996488,0,(-6)⟩,
  ⟨36065080902680587,8866996488,0,(-2)⟩,
  ⟨36065115262418953,8866996488,0,(-1)⟩,
  ⟨36065115262418955,8866996488,0,(-2)⟩,
  ⟨36893489246930731013,8866996488,0,(-1)⟩,
  ⟨36893489246930731015,8866996488,0,(-4)⟩,
  ⟨36893489246930731017,8866996488,0,(-3)⟩,
  ⟨36893489281290469383,8866996488,0,(-1)⟩,
  ⟨36893489281290469385,8866996488,0,(-3)⟩,
  ⟨36893489281290469387,8866996488,0,(-1)⟩,
  ⟨36893524431302819847,8866996488,0,(-1)⟩,
  ⟨36893524431302819849,8866996488,0,(-3)⟩,
  ⟨36893524431302819851,8866996488,0,(-1)⟩,
  ⟨36929518043949694983,8866996488,0,(-1)⟩,
  ⟨36929518043949694985,8866996488,0,(-3)⟩,
  ⟨36929518043949694987,8866996488,0,(-1)⟩,
  ⟨36929518078309433353,8866996488,0,(-1)⟩,
  ⟨36929518078309433355,8866996488,0,(-2)⟩,
  ⟨36929553228321783817,8866996488,0,(-1)⟩,
  ⟨36929553228321783819,8866996488,0,(-2)⟩,
  ⟨1180591621816922931205,8866996488,0,(-1)⟩,
  ⟨1180591621816922931207,8866996488,0,(-4)⟩,
  ⟨1180591621816922931209,8866996488,0,(-3)⟩,
  ⟨1180591621851282669575,8866996488,0,(-1)⟩,
  ⟨1180591621851282669577,8866996488,0,(-3)⟩,
  ⟨1180591621851282669579,8866996488,0,(-1)⟩,
  ⟨1180591657001295020039,8866996488,0,(-2)⟩,
  ⟨1180591657001295020041,8866996488,0,(-6)⟩,
  ⟨1180591657001295020043,8866996488,0,(-2)⟩,
  ⟨1180591657035654758409,8866996488,0,(-1)⟩,
  ⟨1180591657035654758411,8866996488,0,(-2)⟩,
  ⟨1217485109964342034439,8866996488,0,(-1)⟩,
  ⟨1217485109964342034441,8866996488,0,(-3)⟩,
  ⟨1217485109964342034443,8866996488,0,(-1)⟩,
  ⟨1217485109998701772809,8866996488,0,(-1)⟩,
  ⟨1217485109998701772811,8866996488,0,(-2)⟩,
  ⟨1217485145148714123273,8866996488,0,(-1)⟩,
  ⟨1217485145148714123275,8866996488,0,(-2)⟩,
  ⟨75557863727013835046919,8866996488,0,1⟩,
  ⟨75557863727013835046921,8866996488,0,3⟩,
  ⟨75557863727013835046923,8866996488,0,1⟩,
  ⟨75557863727048194785289,8866996488,0,1⟩,
  ⟨75557863727048194785291,8866996488,0,2⟩,
  ⟨75557863762198207135753,8866996488,0,1⟩,
  ⟨75557863762198207135755,8866996488,0,2⟩,
  ⟨36283883716617,8868045064,0,(-1)⟩,
  ⟨36065080902680587,8868045064,0,(-1)⟩,
  ⟨1180591657001295020043,8868045064,0,(-1)⟩,
  ⟨37778931864056673337351,9940738312,0,(-1)⟩,
  ⟨37778931864056673337353,9940738312,0,(-2)⟩,
  ⟨37778931864091033075721,9940738312,0,(-1)⟩,
  ⟨37778931864091033075723,9940738312,0,(-1)⟩,
  ⟨37778931899241045426185,9940738312,0,(-1)⟩,
  ⟨37778931899241045426187,9940738312,0,(-1)⟩,
  ⟨37778931899241045426187,9941786888,0,(-1)⟩],[23, 0, 21, 0, 20, 0, 0, 0],false⟩
def pathBFirstSlackPureMemoNode26 : PureFullMemoNode := ⟨[0, 2, 3, 4, 8, 9, 10, 11],[1, 2, 3, 4, 8, 9, 10, 11],[⟨37778931898141533798409,7792238856,0,1⟩,
  ⟨37778931899241045426187,7792238856,0,1⟩,
  ⟨37778933024041440641035,7792238856,0,1⟩,
  ⟨37778931862957161709573,7793287432,0,1⟩,
  ⟨37778931862957161709575,7793287432,0,3⟩,
  ⟨37778931862957161709577,7793287432,0,1⟩,
  ⟨37778931862991521447943,7793287432,0,1⟩,
  ⟨37778931862991521447945,7793287432,0,2⟩,
  ⟨37778931864056673337351,7793287432,0,1⟩,
  ⟨37778931864056673337353,7793287432,0,2⟩,
  ⟨37778931864091033075721,7793287432,0,1⟩,
  ⟨37778931864091033075723,7793287432,0,1⟩,
  ⟨37778931898141533798407,7793287432,0,1⟩,
  ⟨37778931898141533798409,7793287432,0,2⟩,
  ⟨37778931899241045426185,7793287432,0,1⟩,
  ⟨37778931899241045426187,7793287432,0,1⟩,
  ⟨37778932988857068552199,7793287432,0,1⟩,
  ⟨37778932988857068552201,7793287432,0,2⟩,
  ⟨37778932988891428290569,7793287432,0,1⟩,
  ⟨37778932988891428290571,7793287432,0,1⟩,
  ⟨37778933024041440641033,7793287432,0,1⟩,
  ⟨37778933024041440641035,7793287432,0,1⟩,
  ⟨37780084819646140645386,7825793288,0,(-1)⟩,
  ⟨37780084784461768556552,7826841864,0,1⟩,
  ⟨37780084784461768556554,7826841864,0,1⟩,
  ⟨37780084784496128294922,7826841864,0,1⟩,
  ⟨37780084819646140645386,7826841864,0,1⟩,
  ⟨1152921504606846982,8833474824,0,1⟩,
  ⟨1152921504606846984,8833474824,0,1⟩,
  ⟨1152921538966585352,8833474824,0,1⟩,
  ⟨1152956688978935816,8833474824,0,2⟩,
  ⟨1152956688978935818,8833474824,0,1⟩,
  ⟨1152956723338674186,8833474824,0,1⟩,
  ⟨38046409652025950216,8833474824,0,1⟩,
  ⟨38046409652025950218,8833474824,0,1⟩,
  ⟨38046409686385688586,8833474824,0,1⟩,
  ⟨38046444836398039050,8833474824,0,1⟩,
  ⟨1152956688978935818,8834523400,0,1⟩,
  ⟨35184372088839,8865980680,0,1⟩,
  ⟨36283883716617,8865980680,0,1⟩,
  ⟨1161084278931465,8865980680,0,1⟩,
  ⟨36063981391052809,8865980680,0,1⟩,
  ⟨36065080902680587,8865980680,0,1⟩,
  ⟨37189881297895435,8865980680,0,1⟩,
  ⟨2305878193585782795,8865980680,0,1⟩,
  ⟨1180591655901783392265,8865980680,0,1⟩,
  ⟨1180591657001295020043,8865980680,0,1⟩,
  ⟨1180592781801690234891,8865980680,0,1⟩,
  ⟨1,8867029256,0,1⟩,
  ⟨3,8867029256,0,6⟩,
  ⟨5,8867029256,0,8⟩,
  ⟨7,8867029256,0,2⟩,
  ⟨34359738371,8867029256,0,1⟩,
  ⟨34359738373,8867029256,0,5⟩,
  ⟨34359738375,8867029256,0,4⟩,
  ⟨1099511627779,8867029256,0,1⟩,
  ⟨1099511627781,8867029256,0,5⟩,
  ⟨1099511627783,8867029256,0,5⟩,
  ⟨1133871366149,8867029256,0,1⟩,
  ⟨1133871366151,8867029256,0,4⟩,
  ⟨1133871366153,8867029256,0,2⟩,
  ⟨35184372088835,8867029256,0,2⟩,
  ⟨35184372088837,8867029256,0,10⟩,
  ⟨35184372088839,8867029256,0,9⟩,
  ⟨35184372088841,8867029256,0,1⟩,
  ⟨35218731827205,8867029256,0,1⟩,
  ⟨35218731827207,8867029256,0,4⟩,
  ⟨35218731827209,8867029256,0,2⟩,
  ⟨36283883716613,8867029256,0,2⟩,
  ⟨36283883716615,8867029256,0,8⟩,
  ⟨36283883716617,8867029256,0,5⟩,
  ⟨36318243454983,8867029256,0,1⟩,
  ⟨36318243454985,8867029256,0,3⟩,
  ⟨36318243454987,8867029256,0,1⟩,
  ⟨1125899906842627,8867029256,0,1⟩,
  ⟨1125899906842629,8867029256,0,5⟩,
  ⟨1125899906842631,8867029256,0,5⟩,
  ⟨1125934266580997,8867029256,0,1⟩,
  ⟨1125934266580999,8867029256,0,4⟩,
  ⟨1125934266581001,8867029256,0,2⟩,
  ⟨1161084278931461,8867029256,0,2⟩,
  ⟨1161084278931463,8867029256,0,8⟩,
  ⟨1161084278931465,8867029256,0,5⟩,
  ⟨1161118638669831,8867029256,0,1⟩,
  ⟨1161118638669833,8867029256,0,3⟩,
  ⟨1161118638669835,8867029256,0,1⟩,
  ⟨36028797018963971,8867029256,0,1⟩,
  ⟨36028797018963973,8867029256,0,5⟩,
  ⟨36028797018963975,8867029256,0,5⟩,
  ⟨36028797018963977,8867029256,0,1⟩,
  ⟨36028831378702341,8867029256,0,1⟩,
  ⟨36028831378702343,8867029256,0,4⟩,
  ⟨36028831378702345,8867029256,0,2⟩,
  ⟨36029896530591749,8867029256,0,1⟩,
  ⟨36029896530591751,8867029256,0,4⟩,
  ⟨36029896530591753,8867029256,0,3⟩,
  ⟨36029930890330119,8867029256,0,1⟩,
  ⟨36029930890330121,8867029256,0,3⟩,
  ⟨36029930890330123,8867029256,0,1⟩,
  ⟨36063981391052805,8867029256,0,2⟩,
  ⟨36063981391052807,8867029256,0,8⟩,
  ⟨36063981391052809,8867029256,0,4⟩,
  ⟨36064015750791175,8867029256,0,1⟩,
  ⟨36064015750791177,8867029256,0,3⟩,
  ⟨36065080902680583,8867029256,0,2⟩,
  ⟨36065080902680585,8867029256,0,6⟩,
  ⟨36065080902680587,8867029256,0,2⟩,
  ⟨36065115262418953,8867029256,0,1⟩,
  ⟨36065115262418955,8867029256,0,2⟩,
  ⟨37154696925806597,8867029256,0,1⟩,
  ⟨37154696925806599,8867029256,0,4⟩,
  ⟨37154696925806601,8867029256,0,3⟩,
  ⟨37154731285544967,8867029256,0,1⟩,
  ⟨37154731285544969,8867029256,0,3⟩,
  ⟨37154731285544971,8867029256,0,1⟩,
  ⟨37189881297895431,8867029256,0,2⟩,
  ⟨37189881297895433,8867029256,0,6⟩,
  ⟨37189881297895435,8867029256,0,2⟩,
  ⟨37189915657633801,8867029256,0,1⟩,
  ⟨37189915657633803,8867029256,0,2⟩,
  ⟨2305843009213693957,8867029256,0,1⟩,
  ⟨2305843009213693959,8867029256,0,4⟩,
  ⟨2305843009213693961,8867029256,0,3⟩,
  ⟨2305843043573432327,8867029256,0,1⟩,
  ⟨2305843043573432329,8867029256,0,3⟩,
  ⟨2305843043573432331,8867029256,0,1⟩,
  ⟨2305878193585782791,8867029256,0,2⟩,
  ⟨2305878193585782793,8867029256,0,6⟩,
  ⟨2305878193585782795,8867029256,0,2⟩,
  ⟨2305878227945521161,8867029256,0,1⟩,
  ⟨2305878227945521163,8867029256,0,2⟩,
  ⟨36893488147419103235,8867029256,0,1⟩,
  ⟨36893488147419103237,8867029256,0,5⟩,
  ⟨36893488147419103239,8867029256,0,5⟩,
  ⟨36893488147419103241,8867029256,0,1⟩,
  ⟨36893488181778841605,8867029256,0,1⟩,
  ⟨36893488181778841607,8867029256,0,4⟩,
  ⟨36893488181778841609,8867029256,0,2⟩,
  ⟨36893489246930731013,8867029256,0,1⟩,
  ⟨36893489246930731015,8867029256,0,4⟩,
  ⟨36893489246930731017,8867029256,0,3⟩,
  ⟨36893489281290469383,8867029256,0,1⟩,
  ⟨36893489281290469385,8867029256,0,3⟩,
  ⟨36893489281290469387,8867029256,0,1⟩,
  ⟨36893523331791192069,8867029256,0,1⟩,
  ⟨36893523331791192071,8867029256,0,4⟩,
  ⟨36893523331791192073,8867029256,0,2⟩,
  ⟨36893524431302819847,8867029256,0,1⟩,
  ⟨36893524431302819849,8867029256,0,3⟩,
  ⟨36893524431302819851,8867029256,0,1⟩,
  ⟨36894614047325945861,8867029256,0,1⟩,
  ⟨36894614047325945863,8867029256,0,4⟩,
  ⟨36894614047325945865,8867029256,0,3⟩,
  ⟨36894614081685684231,8867029256,0,1⟩,
  ⟨36894614081685684233,8867029256,0,3⟩,
  ⟨36894614081685684235,8867029256,0,1⟩,
  ⟨36894649231698034695,8867029256,0,1⟩,
  ⟨36894649231698034697,8867029256,0,3⟩,
  ⟨36894649231698034699,8867029256,0,1⟩,
  ⟨36929516944438067205,8867029256,0,1⟩,
  ⟨36929516944438067207,8867029256,0,4⟩,
  ⟨36929516944438067209,8867029256,0,2⟩,
  ⟨36929516978797805575,8867029256,0,1⟩,
  ⟨36929516978797805577,8867029256,0,3⟩,
  ⟨36929518043949694983,8867029256,0,1⟩,
  ⟨36929518043949694985,8867029256,0,3⟩,
  ⟨36929518043949694987,8867029256,0,1⟩,
  ⟨36929518078309433353,8867029256,0,1⟩,
  ⟨36929518078309433355,8867029256,0,2⟩,
  ⟨36929552128810156039,8867029256,0,1⟩,
  ⟨36929552128810156041,8867029256,0,3⟩,
  ⟨36929553228321783817,8867029256,0,1⟩,
  ⟨36929553228321783819,8867029256,0,2⟩,
  ⟨36930642844344909831,8867029256,0,1⟩,
  ⟨36930642844344909833,8867029256,0,3⟩,
  ⟨36930642844344909835,8867029256,0,1⟩,
  ⟨36930642878704648201,8867029256,0,1⟩,
  ⟨36930642878704648203,8867029256,0,2⟩,
  ⟨36930678028716998665,8867029256,0,1⟩,
  ⟨36930678028716998667,8867029256,0,2⟩,
  ⟨39199331156632797191,8867029256,0,1⟩,
  ⟨39199331156632797193,8867029256,0,3⟩,
  ⟨39199331156632797195,8867029256,0,1⟩,
  ⟨39199331190992535561,8867029256,0,1⟩,
  ⟨39199331190992535563,8867029256,0,2⟩,
  ⟨39199366341004886025,8867029256,0,1⟩,
  ⟨39199366341004886027,8867029256,0,2⟩,
  ⟨1180591620717411303427,8867029256,0,1⟩,
  ⟨1180591620717411303429,8867029256,0,5⟩,
  ⟨1180591620717411303431,8867029256,0,5⟩,
  ⟨1180591620717411303433,8867029256,0,1⟩,
  ⟨1180591620751771041797,8867029256,0,1⟩,
  ⟨1180591620751771041799,8867029256,0,4⟩,
  ⟨1180591620751771041801,8867029256,0,2⟩,
  ⟨1180591621816922931205,8867029256,0,1⟩,
  ⟨1180591621816922931207,8867029256,0,4⟩,
  ⟨1180591621816922931209,8867029256,0,3⟩,
  ⟨1180591621851282669575,8867029256,0,1⟩,
  ⟨1180591621851282669577,8867029256,0,3⟩,
  ⟨1180591621851282669579,8867029256,0,1⟩,
  ⟨1180591655901783392261,8867029256,0,2⟩,
  ⟨1180591655901783392263,8867029256,0,8⟩,
  ⟨1180591655901783392265,8867029256,0,4⟩,
  ⟨1180591655936143130631,8867029256,0,1⟩,
  ⟨1180591655936143130633,8867029256,0,3⟩,
  ⟨1180591657001295020039,8867029256,0,2⟩,
  ⟨1180591657001295020041,8867029256,0,6⟩,
  ⟨1180591657001295020043,8867029256,0,2⟩,
  ⟨1180591657035654758409,8867029256,0,1⟩,
  ⟨1180591657035654758411,8867029256,0,2⟩,
  ⟨1180592746617318146053,8867029256,0,1⟩,
  ⟨1180592746617318146055,8867029256,0,4⟩,
  ⟨1180592746617318146057,8867029256,0,3⟩,
  ⟨1180592746651677884423,8867029256,0,1⟩,
  ⟨1180592746651677884425,8867029256,0,3⟩,
  ⟨1180592746651677884427,8867029256,0,1⟩,
  ⟨1180592781801690234887,8867029256,0,2⟩,
  ⟨1180592781801690234889,8867029256,0,6⟩,
  ⟨1180592781801690234891,8867029256,0,2⟩,
  ⟨1180592781836049973257,8867029256,0,1⟩,
  ⟨1180592781836049973259,8867029256,0,2⟩,
  ⟨1217485108864830406661,8867029256,0,1⟩,
  ⟨1217485108864830406663,8867029256,0,4⟩,
  ⟨1217485108864830406665,8867029256,0,2⟩,
  ⟨1217485108899190145031,8867029256,0,1⟩,
  ⟨1217485108899190145033,8867029256,0,3⟩,
  ⟨1217485109964342034439,8867029256,0,1⟩,
  ⟨1217485109964342034441,8867029256,0,3⟩,
  ⟨1217485109964342034443,8867029256,0,1⟩,
  ⟨1217485109998701772809,8867029256,0,1⟩,
  ⟨1217485109998701772811,8867029256,0,2⟩,
  ⟨1217485144049202495495,8867029256,0,1⟩,
  ⟨1217485144049202495497,8867029256,0,3⟩,
  ⟨1217485145148714123273,8867029256,0,1⟩,
  ⟨1217485145148714123275,8867029256,0,2⟩,
  ⟨1217486234764737249287,8867029256,0,1⟩,
  ⟨1217486234764737249289,8867029256,0,3⟩,
  ⟨1217486234764737249291,8867029256,0,1⟩,
  ⟨1217486234799096987657,8867029256,0,1⟩,
  ⟨1217486234799096987659,8867029256,0,2⟩,
  ⟨1217486269949109338121,8867029256,0,1⟩,
  ⟨1217486269949109338123,8867029256,0,2⟩,
  ⟨75557863725914323419141,8867029256,0,(-1)⟩,
  ⟨75557863725914323419143,8867029256,0,(-4)⟩,
  ⟨75557863725914323419145,8867029256,0,(-2)⟩,
  ⟨75557863725948683157511,8867029256,0,(-1)⟩,
  ⟨75557863725948683157513,8867029256,0,(-3)⟩,
  ⟨75557863727013835046919,8867029256,0,(-1)⟩,
  ⟨75557863727013835046921,8867029256,0,(-3)⟩,
  ⟨75557863727013835046923,8867029256,0,(-1)⟩,
  ⟨75557863727048194785289,8867029256,0,(-1)⟩,
  ⟨75557863727048194785291,8867029256,0,(-2)⟩,
  ⟨75557863761098695507975,8867029256,0,(-1)⟩,
  ⟨75557863761098695507977,8867029256,0,(-3)⟩,
  ⟨75557863762198207135753,8867029256,0,(-1)⟩,
  ⟨75557863762198207135755,8867029256,0,(-2)⟩,
  ⟨75557864851814230261767,8867029256,0,(-1)⟩,
  ⟨75557864851814230261769,8867029256,0,(-3)⟩,
  ⟨75557864851814230261771,8867029256,0,(-1)⟩,
  ⟨75557864851848590000137,8867029256,0,(-1)⟩,
  ⟨75557864851848590000139,8867029256,0,(-2)⟩,
  ⟨75557864886998602350601,8867029256,0,(-1)⟩,
  ⟨75557864886998602350603,8867029256,0,(-2)⟩,
  ⟨35184372088839,8868077832,0,1⟩,
  ⟨36283883716617,8868077832,0,1⟩,
  ⟨1161084278931465,8868077832,0,1⟩,
  ⟨36063981391052809,8868077832,0,1⟩,
  ⟨36065080902680587,8868077832,0,1⟩,
  ⟨37189881297895435,8868077832,0,1⟩,
  ⟨2305878193585782795,8868077832,0,1⟩,
  ⟨1180591655901783392265,8868077832,0,1⟩,
  ⟨1180591657001295020043,8868077832,0,1⟩,
  ⟨1180592781801690234891,8868077832,0,1⟩,
  ⟨1152956688978935818,8899535112,0,1⟩,
  ⟨1152921504606846982,8900583688,0,1⟩,
  ⟨1152921504606846984,8900583688,0,1⟩,
  ⟨1152921538966585352,8900583688,0,1⟩,
  ⟨1152956688978935816,8900583688,0,2⟩,
  ⟨1152956688978935818,8900583688,0,1⟩,
  ⟨1152956723338674186,8900583688,0,1⟩,
  ⟨38046409652025950216,8900583688,0,1⟩,
  ⟨38046409652025950218,8900583688,0,1⟩,
  ⟨38046409686385688586,8900583688,0,1⟩,
  ⟨38046444836398039050,8900583688,0,1⟩,
  ⟨37780084784461768556552,9907216648,0,1⟩,
  ⟨37780084784461768556554,9907216648,0,1⟩,
  ⟨37780084784496128294922,9907216648,0,1⟩,
  ⟨37780084819646140645386,9907216648,0,1⟩,
  ⟨37780084819646140645386,9908265224,0,(-1)⟩,
  ⟨37778931862957161709573,9940771080,0,1⟩,
  ⟨37778931862957161709575,9940771080,0,3⟩,
  ⟨37778931862957161709577,9940771080,0,1⟩,
  ⟨37778931862991521447943,9940771080,0,1⟩,
  ⟨37778931862991521447945,9940771080,0,2⟩,
  ⟨37778931864056673337351,9940771080,0,1⟩,
  ⟨37778931864056673337353,9940771080,0,2⟩,
  ⟨37778931864091033075721,9940771080,0,1⟩,
  ⟨37778931864091033075723,9940771080,0,1⟩,
  ⟨37778931898141533798407,9940771080,0,1⟩,
  ⟨37778931898141533798409,9940771080,0,2⟩,
  ⟨37778931899241045426185,9940771080,0,1⟩,
  ⟨37778931899241045426187,9940771080,0,1⟩,
  ⟨37778932988857068552199,9940771080,0,1⟩,
  ⟨37778932988857068552201,9940771080,0,2⟩,
  ⟨37778932988891428290569,9940771080,0,1⟩,
  ⟨37778932988891428290571,9940771080,0,1⟩,
  ⟨37778933024041440641033,9940771080,0,1⟩,
  ⟨37778933024041440641035,9940771080,0,1⟩,
  ⟨37778931898141533798409,9941819656,0,1⟩,
  ⟨37778931899241045426187,9941819656,0,1⟩,
  ⟨37778933024041440641035,9941819656,0,1⟩],[24, 0, 22, 0, 0, 0, 0, 0],false⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathBFirstSlackPureMemoNode27 : PureFullMemoNode := ⟨[2, 3, 4, 7, 8, 9, 10, 11],[0, 2, 3, 4, 8, 9, 10, 11],[⟨37778931898141533798409,7792238856,0,(-1)⟩,
  ⟨37778931899241045426187,7792238856,0,(-1)⟩,
  ⟨37778933024041440641035,7792238856,0,(-1)⟩,
  ⟨37778931899241045426187,7792271624,0,(-1)⟩,
  ⟨37778931862957161709573,7793287432,0,(-1)⟩,
  ⟨37778931862957161709575,7793287432,0,(-3)⟩,
  ⟨37778931862957161709577,7793287432,0,(-1)⟩,
  ⟨37778931862991521447943,7793287432,0,(-1)⟩,
  ⟨37778931862991521447945,7793287432,0,(-2)⟩,
  ⟨37778931864056673337351,7793287432,0,(-1)⟩,
  ⟨37778931864056673337353,7793287432,0,(-2)⟩,
  ⟨37778931864091033075721,7793287432,0,(-1)⟩,
  ⟨37778931864091033075723,7793287432,0,(-1)⟩,
  ⟨37778931898141533798407,7793287432,0,(-1)⟩,
  ⟨37778931898141533798409,7793287432,0,(-2)⟩,
  ⟨37778931899241045426185,7793287432,0,(-1)⟩,
  ⟨37778931899241045426187,7793287432,0,(-1)⟩,
  ⟨37778932988857068552199,7793287432,0,(-1)⟩,
  ⟨37778932988857068552201,7793287432,0,(-2)⟩,
  ⟨37778932988891428290569,7793287432,0,(-1)⟩,
  ⟨37778932988891428290571,7793287432,0,(-1)⟩,
  ⟨37778933024041440641033,7793287432,0,(-1)⟩,
  ⟨37778933024041440641035,7793287432,0,(-1)⟩,
  ⟨37778931864056673337353,7793320200,0,(-1)⟩,
  ⟨37778931864091033075723,7793320200,0,(-1)⟩,
  ⟨37778931899241045426187,7793320200,0,(-1)⟩,
  ⟨37780084819646140645386,7825793288,0,1⟩,
  ⟨37780084820745652273162,7825826056,0,(-1)⟩,
  ⟨37780084820745652273164,7825826056,0,(-1)⟩,
  ⟨37780084784461768556552,7826841864,0,(-1)⟩,
  ⟨37780084784461768556554,7826841864,0,(-1)⟩,
  ⟨37780084784496128294922,7826841864,0,(-1)⟩,
  ⟨37780084819646140645386,7826841864,0,(-1)⟩,
  ⟨37780084785561280184330,7826874632,0,(-1)⟩,
  ⟨37780084785595639922700,7826874632,0,(-1)⟩,
  ⟨37780084820745652273164,7826874632,0,(-1)⟩,
  ⟨1152921504606846982,8833474824,0,(-1)⟩,
  ⟨1152921504606846984,8833474824,0,(-1)⟩,
  ⟨1152921538966585352,8833474824,0,(-1)⟩,
  ⟨1152956688978935816,8833474824,0,(-2)⟩,
  ⟨1152956688978935818,8833474824,0,(-1)⟩,
  ⟨1152956723338674186,8833474824,0,(-1)⟩,
  ⟨38046409652025950216,8833474824,0,(-1)⟩,
  ⟨38046409652025950218,8833474824,0,(-1)⟩,
  ⟨38046409686385688586,8833474824,0,(-1)⟩,
  ⟨38046444836398039050,8833474824,0,(-1)⟩,
  ⟨1152956688978935818,8834523400,0,(-1)⟩,
  ⟨35184372088839,8865980680,0,(-1)⟩,
  ⟨36283883716617,8865980680,0,(-1)⟩,
  ⟨1161084278931465,8865980680,0,(-1)⟩,
  ⟨36063981391052809,8865980680,0,(-1)⟩,
  ⟨36065080902680587,8865980680,0,(-1)⟩,
  ⟨37189881297895435,8865980680,0,(-1)⟩,
  ⟨2305878193585782795,8865980680,0,(-1)⟩,
  ⟨1180591655901783392265,8865980680,0,(-1)⟩,
  ⟨1180591657001295020043,8865980680,0,(-1)⟩,
  ⟨1180592781801690234891,8865980680,0,(-1)⟩,
  ⟨36283883716617,8866013448,0,(-1)⟩,
  ⟨36065080902680587,8866013448,0,(-1)⟩,
  ⟨1180591657001295020043,8866013448,0,(-1)⟩,
  ⟨1,8867029256,0,(-1)⟩,
  ⟨3,8867029256,0,(-6)⟩,
  ⟨5,8867029256,0,(-8)⟩,
  ⟨7,8867029256,0,(-2)⟩,
  ⟨34359738371,8867029256,0,(-1)⟩,
  ⟨34359738373,8867029256,0,(-5)⟩,
  ⟨34359738375,8867029256,0,(-4)⟩,
  ⟨1099511627779,8867029256,0,(-1)⟩,
  ⟨1099511627781,8867029256,0,(-5)⟩,
  ⟨1099511627783,8867029256,0,(-5)⟩,
  ⟨1133871366149,8867029256,0,(-1)⟩,
  ⟨1133871366151,8867029256,0,(-4)⟩,
  ⟨1133871366153,8867029256,0,(-2)⟩,
  ⟨35184372088835,8867029256,0,(-2)⟩,
  ⟨35184372088837,8867029256,0,(-10)⟩,
  ⟨35184372088839,8867029256,0,(-9)⟩,
  ⟨35184372088841,8867029256,0,(-1)⟩,
  ⟨35218731827205,8867029256,0,(-1)⟩,
  ⟨35218731827207,8867029256,0,(-4)⟩,
  ⟨35218731827209,8867029256,0,(-2)⟩,
  ⟨36283883716613,8867029256,0,(-2)⟩,
  ⟨36283883716615,8867029256,0,(-8)⟩,
  ⟨36283883716617,8867029256,0,(-5)⟩,
  ⟨36318243454983,8867029256,0,(-1)⟩,
  ⟨36318243454985,8867029256,0,(-3)⟩,
  ⟨36318243454987,8867029256,0,(-1)⟩,
  ⟨1125899906842627,8867029256,0,(-1)⟩,
  ⟨1125899906842629,8867029256,0,(-5)⟩,
  ⟨1125899906842631,8867029256,0,(-5)⟩,
  ⟨1125934266580997,8867029256,0,(-1)⟩,
  ⟨1125934266580999,8867029256,0,(-4)⟩,
  ⟨1125934266581001,8867029256,0,(-2)⟩,
  ⟨1161084278931461,8867029256,0,(-2)⟩,
  ⟨1161084278931463,8867029256,0,(-8)⟩,
  ⟨1161084278931465,8867029256,0,(-5)⟩,
  ⟨1161118638669831,8867029256,0,(-1)⟩,
  ⟨1161118638669833,8867029256,0,(-3)⟩,
  ⟨1161118638669835,8867029256,0,(-1)⟩,
  ⟨36028797018963971,8867029256,0,(-1)⟩,
  ⟨36028797018963973,8867029256,0,(-5)⟩,
  ⟨36028797018963975,8867029256,0,(-5)⟩,
  ⟨36028797018963977,8867029256,0,(-1)⟩,
  ⟨36028831378702341,8867029256,0,(-1)⟩,
  ⟨36028831378702343,8867029256,0,(-4)⟩,
  ⟨36028831378702345,8867029256,0,(-2)⟩,
  ⟨36029896530591749,8867029256,0,(-1)⟩,
  ⟨36029896530591751,8867029256,0,(-4)⟩,
  ⟨36029896530591753,8867029256,0,(-3)⟩,
  ⟨36029930890330119,8867029256,0,(-1)⟩,
  ⟨36029930890330121,8867029256,0,(-3)⟩,
  ⟨36029930890330123,8867029256,0,(-1)⟩,
  ⟨36063981391052805,8867029256,0,(-2)⟩,
  ⟨36063981391052807,8867029256,0,(-8)⟩,
  ⟨36063981391052809,8867029256,0,(-4)⟩,
  ⟨36064015750791175,8867029256,0,(-1)⟩,
  ⟨36064015750791177,8867029256,0,(-3)⟩,
  ⟨36065080902680583,8867029256,0,(-2)⟩,
  ⟨36065080902680585,8867029256,0,(-6)⟩,
  ⟨36065080902680587,8867029256,0,(-2)⟩,
  ⟨36065115262418953,8867029256,0,(-1)⟩,
  ⟨36065115262418955,8867029256,0,(-2)⟩,
  ⟨37154696925806597,8867029256,0,(-1)⟩,
  ⟨37154696925806599,8867029256,0,(-4)⟩,
  ⟨37154696925806601,8867029256,0,(-3)⟩,
  ⟨37154731285544967,8867029256,0,(-1)⟩,
  ⟨37154731285544969,8867029256,0,(-3)⟩,
  ⟨37154731285544971,8867029256,0,(-1)⟩,
  ⟨37189881297895431,8867029256,0,(-2)⟩,
  ⟨37189881297895433,8867029256,0,(-6)⟩,
  ⟨37189881297895435,8867029256,0,(-2)⟩,
  ⟨37189915657633801,8867029256,0,(-1)⟩,
  ⟨37189915657633803,8867029256,0,(-2)⟩,
  ⟨2305843009213693957,8867029256,0,(-1)⟩,
  ⟨2305843009213693959,8867029256,0,(-4)⟩,
  ⟨2305843009213693961,8867029256,0,(-3)⟩,
  ⟨2305843043573432327,8867029256,0,(-1)⟩,
  ⟨2305843043573432329,8867029256,0,(-3)⟩,
  ⟨2305843043573432331,8867029256,0,(-1)⟩,
  ⟨2305878193585782791,8867029256,0,(-2)⟩,
  ⟨2305878193585782793,8867029256,0,(-6)⟩,
  ⟨2305878193585782795,8867029256,0,(-2)⟩,
  ⟨2305878227945521161,8867029256,0,(-1)⟩,
  ⟨2305878227945521163,8867029256,0,(-2)⟩,
  ⟨36893488147419103235,8867029256,0,(-1)⟩,
  ⟨36893488147419103237,8867029256,0,(-5)⟩,
  ⟨36893488147419103239,8867029256,0,(-5)⟩,
  ⟨36893488147419103241,8867029256,0,(-1)⟩,
  ⟨36893488181778841605,8867029256,0,(-1)⟩,
  ⟨36893488181778841607,8867029256,0,(-4)⟩,
  ⟨36893488181778841609,8867029256,0,(-2)⟩,
  ⟨36893489246930731013,8867029256,0,(-1)⟩,
  ⟨36893489246930731015,8867029256,0,(-4)⟩,
  ⟨36893489246930731017,8867029256,0,(-3)⟩,
  ⟨36893489281290469383,8867029256,0,(-1)⟩,
  ⟨36893489281290469385,8867029256,0,(-3)⟩,
  ⟨36893489281290469387,8867029256,0,(-1)⟩,
  ⟨36893523331791192069,8867029256,0,(-1)⟩,
  ⟨36893523331791192071,8867029256,0,(-4)⟩,
  ⟨36893523331791192073,8867029256,0,(-2)⟩,
  ⟨36893524431302819847,8867029256,0,(-1)⟩,
  ⟨36893524431302819849,8867029256,0,(-3)⟩,
  ⟨36893524431302819851,8867029256,0,(-1)⟩,
  ⟨36894614047325945861,8867029256,0,(-1)⟩,
  ⟨36894614047325945863,8867029256,0,(-4)⟩,
  ⟨36894614047325945865,8867029256,0,(-3)⟩,
  ⟨36894614081685684231,8867029256,0,(-1)⟩,
  ⟨36894614081685684233,8867029256,0,(-3)⟩,
  ⟨36894614081685684235,8867029256,0,(-1)⟩,
  ⟨36894649231698034695,8867029256,0,(-1)⟩,
  ⟨36894649231698034697,8867029256,0,(-3)⟩,
  ⟨36894649231698034699,8867029256,0,(-1)⟩,
  ⟨36929516944438067205,8867029256,0,(-1)⟩,
  ⟨36929516944438067207,8867029256,0,(-4)⟩,
  ⟨36929516944438067209,8867029256,0,(-2)⟩,
  ⟨36929516978797805575,8867029256,0,(-1)⟩,
  ⟨36929516978797805577,8867029256,0,(-3)⟩,
  ⟨36929518043949694983,8867029256,0,(-1)⟩,
  ⟨36929518043949694985,8867029256,0,(-3)⟩,
  ⟨36929518043949694987,8867029256,0,(-1)⟩,
  ⟨36929518078309433353,8867029256,0,(-1)⟩,
  ⟨36929518078309433355,8867029256,0,(-2)⟩,
  ⟨36929552128810156039,8867029256,0,(-1)⟩,
  ⟨36929552128810156041,8867029256,0,(-3)⟩,
  ⟨36929553228321783817,8867029256,0,(-1)⟩,
  ⟨36929553228321783819,8867029256,0,(-2)⟩,
  ⟨36930642844344909831,8867029256,0,(-1)⟩,
  ⟨36930642844344909833,8867029256,0,(-3)⟩,
  ⟨36930642844344909835,8867029256,0,(-1)⟩,
  ⟨36930642878704648201,8867029256,0,(-1)⟩,
  ⟨36930642878704648203,8867029256,0,(-2)⟩,
  ⟨36930678028716998665,8867029256,0,(-1)⟩,
  ⟨36930678028716998667,8867029256,0,(-2)⟩,
  ⟨39199331156632797191,8867029256,0,(-1)⟩,
  ⟨39199331156632797193,8867029256,0,(-3)⟩,
  ⟨39199331156632797195,8867029256,0,(-1)⟩,
  ⟨39199331190992535561,8867029256,0,(-1)⟩,
  ⟨39199331190992535563,8867029256,0,(-2)⟩,
  ⟨39199366341004886025,8867029256,0,(-1)⟩,
  ⟨39199366341004886027,8867029256,0,(-2)⟩,
  ⟨1180591620717411303427,8867029256,0,(-1)⟩,
  ⟨1180591620717411303429,8867029256,0,(-5)⟩,
  ⟨1180591620717411303431,8867029256,0,(-5)⟩,
  ⟨1180591620717411303433,8867029256,0,(-1)⟩,
  ⟨1180591620751771041797,8867029256,0,(-1)⟩,
  ⟨1180591620751771041799,8867029256,0,(-4)⟩,
  ⟨1180591620751771041801,8867029256,0,(-2)⟩,
  ⟨1180591621816922931205,8867029256,0,(-1)⟩,
  ⟨1180591621816922931207,8867029256,0,(-4)⟩,
  ⟨1180591621816922931209,8867029256,0,(-3)⟩,
  ⟨1180591621851282669575,8867029256,0,(-1)⟩,
  ⟨1180591621851282669577,8867029256,0,(-3)⟩,
  ⟨1180591621851282669579,8867029256,0,(-1)⟩,
  ⟨1180591655901783392261,8867029256,0,(-2)⟩,
  ⟨1180591655901783392263,8867029256,0,(-8)⟩,
  ⟨1180591655901783392265,8867029256,0,(-4)⟩,
  ⟨1180591655936143130631,8867029256,0,(-1)⟩,
  ⟨1180591655936143130633,8867029256,0,(-3)⟩,
  ⟨1180591657001295020039,8867029256,0,(-2)⟩,
  ⟨1180591657001295020041,8867029256,0,(-6)⟩,
  ⟨1180591657001295020043,8867029256,0,(-2)⟩,
  ⟨1180591657035654758409,8867029256,0,(-1)⟩,
  ⟨1180591657035654758411,8867029256,0,(-2)⟩,
  ⟨1180592746617318146053,8867029256,0,(-1)⟩,
  ⟨1180592746617318146055,8867029256,0,(-4)⟩,
  ⟨1180592746617318146057,8867029256,0,(-3)⟩,
  ⟨1180592746651677884423,8867029256,0,(-1)⟩,
  ⟨1180592746651677884425,8867029256,0,(-3)⟩,
  ⟨1180592746651677884427,8867029256,0,(-1)⟩,
  ⟨1180592781801690234887,8867029256,0,(-2)⟩,
  ⟨1180592781801690234889,8867029256,0,(-6)⟩,
  ⟨1180592781801690234891,8867029256,0,(-2)⟩,
  ⟨1180592781836049973257,8867029256,0,(-1)⟩,
  ⟨1180592781836049973259,8867029256,0,(-2)⟩,
  ⟨1217485108864830406661,8867029256,0,(-1)⟩,
  ⟨1217485108864830406663,8867029256,0,(-4)⟩,
  ⟨1217485108864830406665,8867029256,0,(-2)⟩,
  ⟨1217485108899190145031,8867029256,0,(-1)⟩,
  ⟨1217485108899190145033,8867029256,0,(-3)⟩,
  ⟨1217485109964342034439,8867029256,0,(-1)⟩,
  ⟨1217485109964342034441,8867029256,0,(-3)⟩,
  ⟨1217485109964342034443,8867029256,0,(-1)⟩,
  ⟨1217485109998701772809,8867029256,0,(-1)⟩,
  ⟨1217485109998701772811,8867029256,0,(-2)⟩,
  ⟨1217485144049202495495,8867029256,0,(-1)⟩,
  ⟨1217485144049202495497,8867029256,0,(-3)⟩,
  ⟨1217485145148714123273,8867029256,0,(-1)⟩,
  ⟨1217485145148714123275,8867029256,0,(-2)⟩,
  ⟨1217486234764737249287,8867029256,0,(-1)⟩,
  ⟨1217486234764737249289,8867029256,0,(-3)⟩,
  ⟨1217486234764737249291,8867029256,0,(-1)⟩,
  ⟨1217486234799096987657,8867029256,0,(-1)⟩,
  ⟨1217486234799096987659,8867029256,0,(-2)⟩,
  ⟨1217486269949109338121,8867029256,0,(-1)⟩,
  ⟨1217486269949109338123,8867029256,0,(-2)⟩,
  ⟨75557863725914323419141,8867029256,0,1⟩,
  ⟨75557863725914323419143,8867029256,0,4⟩,
  ⟨75557863725914323419145,8867029256,0,2⟩,
  ⟨75557863725948683157511,8867029256,0,1⟩,
  ⟨75557863725948683157513,8867029256,0,3⟩,
  ⟨75557863727013835046919,8867029256,0,1⟩,
  ⟨75557863727013835046921,8867029256,0,3⟩,
  ⟨75557863727013835046923,8867029256,0,1⟩,
  ⟨75557863727048194785289,8867029256,0,1⟩,
  ⟨75557863727048194785291,8867029256,0,2⟩,
  ⟨75557863761098695507975,8867029256,0,1⟩,
  ⟨75557863761098695507977,8867029256,0,3⟩,
  ⟨75557863762198207135753,8867029256,0,1⟩,
  ⟨75557863762198207135755,8867029256,0,2⟩,
  ⟨75557864851814230261767,8867029256,0,1⟩,
  ⟨75557864851814230261769,8867029256,0,3⟩,
  ⟨75557864851814230261771,8867029256,0,1⟩,
  ⟨75557864851848590000137,8867029256,0,1⟩,
  ⟨75557864851848590000139,8867029256,0,2⟩,
  ⟨75557864886998602350601,8867029256,0,1⟩,
  ⟨75557864886998602350603,8867029256,0,2⟩,
  ⟨1099511627781,8867062024,0,(-1)⟩,
  ⟨1099511627783,8867062024,0,(-2)⟩,
  ⟨1133871366151,8867062024,0,(-1)⟩,
  ⟨1133871366153,8867062024,0,(-2)⟩,
  ⟨36283883716615,8867062024,0,(-2)⟩,
  ⟨36283883716617,8867062024,0,(-3)⟩,
  ⟨36318243454985,8867062024,0,(-1)⟩,
  ⟨36318243454987,8867062024,0,(-1)⟩,
  ⟨36029896530591751,8867062024,0,(-1)⟩,
  ⟨36029896530591753,8867062024,0,(-1)⟩,
  ⟨36029930890330121,8867062024,0,(-1)⟩,
  ⟨36029930890330123,8867062024,0,(-1)⟩,
  ⟨36065080902680585,8867062024,0,(-2)⟩,
  ⟨36065080902680587,8867062024,0,(-1)⟩,
  ⟨36065115262418955,8867062024,0,(-1)⟩,
  ⟨36893489246930731015,8867062024,0,(-1)⟩,
  ⟨36893489246930731017,8867062024,0,(-1)⟩,
  ⟨36893489281290469385,8867062024,0,(-1)⟩,
  ⟨36893489281290469387,8867062024,0,(-1)⟩,
  ⟨36893524431302819849,8867062024,0,(-1)⟩,
  ⟨36893524431302819851,8867062024,0,(-1)⟩,
  ⟨36929518043949694985,8867062024,0,(-1)⟩,
  ⟨36929518078309433355,8867062024,0,(-1)⟩,
  ⟨36929553228321783819,8867062024,0,(-1)⟩,
  ⟨1180591621816922931207,8867062024,0,(-1)⟩,
  ⟨1180591621816922931209,8867062024,0,(-1)⟩,
  ⟨1180591621851282669577,8867062024,0,(-1)⟩,
  ⟨1180591621851282669579,8867062024,0,(-1)⟩,
  ⟨1180591657001295020041,8867062024,0,(-2)⟩,
  ⟨1180591657001295020043,8867062024,0,(-1)⟩,
  ⟨1180591657035654758411,8867062024,0,(-1)⟩,
  ⟨1217485109964342034441,8867062024,0,(-1)⟩,
  ⟨1217485109998701772811,8867062024,0,(-1)⟩,
  ⟨1217485145148714123275,8867062024,0,(-1)⟩,
  ⟨75557863727013835046921,8867062024,0,1⟩,
  ⟨75557863727048194785291,8867062024,0,1⟩,
  ⟨75557863762198207135755,8867062024,0,1⟩,
  ⟨35184372088839,8868077832,0,(-1)⟩,
  ⟨36283883716617,8868077832,0,(-1)⟩,
  ⟨1161084278931465,8868077832,0,(-1)⟩,
  ⟨36063981391052809,8868077832,0,(-1)⟩,
  ⟨36065080902680587,8868077832,0,(-1)⟩,
  ⟨37189881297895435,8868077832,0,(-1)⟩,
  ⟨2305878193585782795,8868077832,0,(-1)⟩,
  ⟨1180591655901783392265,8868077832,0,(-1)⟩,
  ⟨1180591657001295020043,8868077832,0,(-1)⟩,
  ⟨1180592781801690234891,8868077832,0,(-1)⟩,
  ⟨1152956688978935818,8899535112,0,(-1)⟩,
  ⟨1152957788490563594,8899567880,0,1⟩,
  ⟨1152921504606846982,8900583688,0,(-1)⟩,
  ⟨1152921504606846984,8900583688,0,(-1)⟩,
  ⟨1152921538966585352,8900583688,0,(-1)⟩,
  ⟨1152956688978935816,8900583688,0,(-2)⟩,
  ⟨1152956688978935818,8900583688,0,(-1)⟩,
  ⟨1152956723338674186,8900583688,0,(-1)⟩,
  ⟨38046409652025950216,8900583688,0,(-1)⟩,
  ⟨38046409652025950218,8900583688,0,(-1)⟩,
  ⟨38046409686385688586,8900583688,0,(-1)⟩,
  ⟨38046444836398039050,8900583688,0,(-1)⟩,
  ⟨1152922604118474760,8900616456,0,(-1)⟩,
  ⟨1152922638478213130,8900616456,0,(-1)⟩,
  ⟨1152957788490563594,8900616456,0,(-2)⟩,
  ⟨1152957822850301964,8900616456,0,(-1)⟩,
  ⟨38046410751537577994,8900616456,0,(-1)⟩,
  ⟨38046410785897316364,8900616456,0,(-1)⟩,
  ⟨38046445935909666828,8900616456,0,(-1)⟩,
  ⟨37780084784461768556552,9907216648,0,(-1)⟩,
  ⟨37780084784461768556554,9907216648,0,(-1)⟩,
  ⟨37780084784496128294922,9907216648,0,(-1)⟩,
  ⟨37780084819646140645386,9907216648,0,(-1)⟩,
  ⟨37780084819646140645386,9908265224,0,1⟩,
  ⟨37778931862957161709573,9940771080,0,(-1)⟩,
  ⟨37778931862957161709575,9940771080,0,(-3)⟩,
  ⟨37778931862957161709577,9940771080,0,(-1)⟩,
  ⟨37778931862991521447943,9940771080,0,(-1)⟩,
  ⟨37778931862991521447945,9940771080,0,(-2)⟩,
  ⟨37778931864056673337351,9940771080,0,(-1)⟩,
  ⟨37778931864056673337353,9940771080,0,(-2)⟩,
  ⟨37778931864091033075721,9940771080,0,(-1)⟩,
  ⟨37778931864091033075723,9940771080,0,(-1)⟩,
  ⟨37778931898141533798407,9940771080,0,(-1)⟩,
  ⟨37778931898141533798409,9940771080,0,(-2)⟩,
  ⟨37778931899241045426185,9940771080,0,(-1)⟩,
  ⟨37778931899241045426187,9940771080,0,(-1)⟩,
  ⟨37778932988857068552199,9940771080,0,(-1)⟩,
  ⟨37778932988857068552201,9940771080,0,(-2)⟩,
  ⟨37778932988891428290569,9940771080,0,(-1)⟩,
  ⟨37778932988891428290571,9940771080,0,(-1)⟩,
  ⟨37778933024041440641033,9940771080,0,(-1)⟩,
  ⟨37778933024041440641035,9940771080,0,(-1)⟩,
  ⟨37778931864056673337353,9940803848,0,(-1)⟩,
  ⟨37778931864091033075723,9940803848,0,(-1)⟩,
  ⟨37778931899241045426187,9940803848,0,(-1)⟩,
  ⟨37778931898141533798409,9941819656,0,(-1)⟩,
  ⟨37778931899241045426187,9941819656,0,(-1)⟩,
  ⟨37778933024041440641035,9941819656,0,(-1)⟩],[24, 0, 0, 0, 0, 19, 0, 0],false⟩
def pathBFirstSlackPureMemoNode28 : PureFullMemoNode := ⟨[2, 3, 4, 7, 8, 9, 10, 11],[0, 2, 4, 7, 8, 9, 10, 11],[⟨37778931864056673337353,7793254664,0,(-1)⟩,
  ⟨37778931864091033075723,7793254664,0,(-1)⟩,
  ⟨37778931899241045426187,7793254664,0,(-1)⟩,
  ⟨37778931862957161709573,7793287432,0,(-1)⟩,
  ⟨37778931862957161709575,7793287432,0,(-1)⟩,
  ⟨37778931862957195264007,7793287432,0,(-1)⟩,
  ⟨37778931862957195264009,7793287432,0,(-1)⟩,
  ⟨37778931862991521447943,7793287432,0,(-1)⟩,
  ⟨37778931862991521447945,7793287432,0,(-1)⟩,
  ⟨37778931862991555002377,7793287432,0,(-1)⟩,
  ⟨37778931862991555002379,7793287432,0,(-1)⟩,
  ⟨37778931864056673337351,7793287432,0,(-2)⟩,
  ⟨37778931864056673337353,7793287432,0,(-1)⟩,
  ⟨37778931864056706891785,7793287432,0,(-1)⟩,
  ⟨37778931864091033075721,7793287432,0,(-2)⟩,
  ⟨37778931864091033075723,7793287432,0,(-1)⟩,
  ⟨37778931864091066630155,7793287432,0,(-1)⟩,
  ⟨37778931898141533798407,7793287432,0,(-1)⟩,
  ⟨37778931898141533798409,7793287432,0,(-1)⟩,
  ⟨37778931898141567352841,7793287432,0,(-1)⟩,
  ⟨37778931898141567352843,7793287432,0,(-1)⟩,
  ⟨37778931899241045426185,7793287432,0,(-2)⟩,
  ⟨37778931899241045426187,7793287432,0,(-1)⟩,
  ⟨37778931899241078980619,7793287432,0,(-1)⟩,
  ⟨37778932988857068552199,7793287432,0,(-1)⟩,
  ⟨37778932988857102106633,7793287432,0,(-1)⟩,
  ⟨37778932988891428290569,7793287432,0,(-1)⟩,
  ⟨37778932988891461845003,7793287432,0,(-1)⟩,
  ⟨37778932989956580179977,7793287432,0,(-1)⟩,
  ⟨37778932989990939918347,7793287432,0,(-1)⟩,
  ⟨37778933024041440641033,7793287432,0,(-1)⟩,
  ⟨37778933024041474195467,7793287432,0,(-1)⟩,
  ⟨37778933025140952268811,7793287432,0,(-1)⟩,
  ⟨37780084784461768556552,7826841864,0,(-1)⟩,
  ⟨37780084784461802110986,7826841864,0,(-1)⟩,
  ⟨37780084784496128294922,7826841864,0,(-1)⟩,
  ⟨37780084784496161849356,7826841864,0,(-1)⟩,
  ⟨37780084785561280184330,7826841864,0,(-1)⟩,
  ⟨37780084785595639922700,7826841864,0,(-1)⟩,
  ⟨37780084819646140645386,7826841864,0,(-1)⟩,
  ⟨37780084819646174199820,7826841864,0,(-1)⟩,
  ⟨37780084820745652273164,7826841864,0,(-1)⟩,
  ⟨1152922604118474760,8833442056,0,(-1)⟩,
  ⟨1152922638478213130,8833442056,0,(-1)⟩,
  ⟨1152957788490563594,8833442056,0,(-2)⟩,
  ⟨1152957822850301964,8833442056,0,(-1)⟩,
  ⟨38046410751537577994,8833442056,0,(-1)⟩,
  ⟨38046410785897316364,8833442056,0,(-1)⟩,
  ⟨38046445935909666828,8833442056,0,(-1)⟩,
  ⟨1152921504606846982,8833474824,0,(-1)⟩,
  ⟨1152921504640401416,8833474824,0,(-1)⟩,
  ⟨1152921538966585352,8833474824,0,(-1)⟩,
  ⟨1152921539000139786,8833474824,0,(-1)⟩,
  ⟨1152922604118474760,8833474824,0,(-1)⟩,
  ⟨1152922638478213130,8833474824,0,(-1)⟩,
  ⟨1152956688978935816,8833474824,0,(-2)⟩,
  ⟨1152956689012490250,8833474824,0,(-2)⟩,
  ⟨1152956723338674186,8833474824,0,(-1)⟩,
  ⟨1152956723372228620,8833474824,0,(-1)⟩,
  ⟨1152957788490563594,8833474824,0,(-2)⟩,
  ⟨1152957822850301964,8833474824,0,(-1)⟩,
  ⟨38046409652025950216,8833474824,0,(-1)⟩,
  ⟨38046409652059504650,8833474824,0,(-1)⟩,
  ⟨38046409686385688586,8833474824,0,(-1)⟩,
  ⟨38046409686419243020,8833474824,0,(-1)⟩,
  ⟨38046410751537577994,8833474824,0,(-1)⟩,
  ⟨38046410785897316364,8833474824,0,(-1)⟩,
  ⟨38046444836398039050,8833474824,0,(-1)⟩,
  ⟨38046444836431593484,8833474824,0,(-1)⟩,
  ⟨38046445935909666828,8833474824,0,(-1)⟩,
  ⟨1152957788490563594,8834490632,0,1⟩,
  ⟨1099511627781,8866996488,0,(-1)⟩,
  ⟨1099511627783,8866996488,0,(-2)⟩,
  ⟨1133871366151,8866996488,0,(-1)⟩,
  ⟨1133871366153,8866996488,0,(-2)⟩,
  ⟨36283883716615,8866996488,0,(-2)⟩,
  ⟨36283883716617,8866996488,0,(-3)⟩,
  ⟨36318243454985,8866996488,0,(-1)⟩,
  ⟨36318243454987,8866996488,0,(-1)⟩,
  ⟨36029896530591751,8866996488,0,(-1)⟩,
  ⟨36029896530591753,8866996488,0,(-1)⟩,
  ⟨36029930890330121,8866996488,0,(-1)⟩,
  ⟨36029930890330123,8866996488,0,(-1)⟩,
  ⟨36065080902680585,8866996488,0,(-2)⟩,
  ⟨36065080902680587,8866996488,0,(-1)⟩,
  ⟨36065115262418955,8866996488,0,(-1)⟩,
  ⟨36893489246930731015,8866996488,0,(-1)⟩,
  ⟨36893489246930731017,8866996488,0,(-1)⟩,
  ⟨36893489281290469385,8866996488,0,(-1)⟩,
  ⟨36893489281290469387,8866996488,0,(-1)⟩,
  ⟨36893524431302819849,8866996488,0,(-1)⟩,
  ⟨36893524431302819851,8866996488,0,(-1)⟩,
  ⟨36929518043949694985,8866996488,0,(-1)⟩,
  ⟨36929518078309433355,8866996488,0,(-1)⟩,
  ⟨36929553228321783819,8866996488,0,(-1)⟩,
  ⟨1180591621816922931207,8866996488,0,(-1)⟩,
  ⟨1180591621816922931209,8866996488,0,(-1)⟩,
  ⟨1180591621851282669577,8866996488,0,(-1)⟩,
  ⟨1180591621851282669579,8866996488,0,(-1)⟩,
  ⟨1180591657001295020041,8866996488,0,(-2)⟩,
  ⟨1180591657001295020043,8866996488,0,(-1)⟩,
  ⟨1180591657035654758411,8866996488,0,(-1)⟩,
  ⟨1217485109964342034441,8866996488,0,(-1)⟩,
  ⟨1217485109998701772811,8866996488,0,(-1)⟩,
  ⟨1217485145148714123275,8866996488,0,(-1)⟩,
  ⟨75557863727013835046921,8866996488,0,1⟩,
  ⟨75557863727048194785291,8866996488,0,1⟩,
  ⟨75557863762198207135755,8866996488,0,1⟩,
  ⟨1,8867029256,0,(-1)⟩,
  ⟨3,8867029256,0,(-4)⟩,
  ⟨5,8867029256,0,(-2)⟩,
  ⟨33554435,8867029256,0,(-1)⟩,
  ⟨33554437,8867029256,0,(-4)⟩,
  ⟨33554439,8867029256,0,(-2)⟩,
  ⟨34359738371,8867029256,0,(-1)⟩,
  ⟨34359738373,8867029256,0,(-4)⟩,
  ⟨34359738375,8867029256,0,(-2)⟩,
  ⟨34393292805,8867029256,0,(-1)⟩,
  ⟨34393292807,8867029256,0,(-4)⟩,
  ⟨34393292809,8867029256,0,(-2)⟩,
  ⟨1099511627779,8867029256,0,(-2)⟩,
  ⟨1099511627781,8867029256,0,(-7)⟩,
  ⟨1099511627783,8867029256,0,(-2)⟩,
  ⟨1099545182213,8867029256,0,(-1)⟩,
  ⟨1099545182215,8867029256,0,(-3)⟩,
  ⟨1133871366149,8867029256,0,(-2)⟩,
  ⟨1133871366151,8867029256,0,(-7)⟩,
  ⟨1133871366153,8867029256,0,(-2)⟩,
  ⟨1133904920583,8867029256,0,(-1)⟩,
  ⟨1133904920585,8867029256,0,(-3)⟩,
  ⟨35184372088835,8867029256,0,(-2)⟩,
  ⟨35184372088837,8867029256,0,(-7)⟩,
  ⟨35184372088839,8867029256,0,(-3)⟩,
  ⟨35184405643269,8867029256,0,(-2)⟩,
  ⟨35184405643271,8867029256,0,(-7)⟩,
  ⟨35184405643273,8867029256,0,(-3)⟩,
  ⟨35218731827205,8867029256,0,(-1)⟩,
  ⟨35218731827207,8867029256,0,(-3)⟩,
  ⟨35218731827209,8867029256,0,(-1)⟩,
  ⟨35218765381639,8867029256,0,(-1)⟩,
  ⟨35218765381641,8867029256,0,(-3)⟩,
  ⟨35218765381643,8867029256,0,(-1)⟩,
  ⟨36283883716613,8867029256,0,(-4)⟩,
  ⟨36283883716615,8867029256,0,(-12)⟩,
  ⟨36283883716617,8867029256,0,(-3)⟩,
  ⟨36283917271047,8867029256,0,(-2)⟩,
  ⟨36283917271049,8867029256,0,(-5)⟩,
  ⟨36318243454983,8867029256,0,(-2)⟩,
  ⟨36318243454985,8867029256,0,(-5)⟩,
  ⟨36318243454987,8867029256,0,(-1)⟩,
  ⟨36318277009417,8867029256,0,(-1)⟩,
  ⟨36318277009419,8867029256,0,(-2)⟩,
  ⟨1125899906842627,8867029256,0,(-1)⟩,
  ⟨1125899906842629,8867029256,0,(-3)⟩,
  ⟨1125899940397061,8867029256,0,(-1)⟩,
  ⟨1125899940397063,8867029256,0,(-3)⟩,
  ⟨1125934266580997,8867029256,0,(-1)⟩,
  ⟨1125934266580999,8867029256,0,(-3)⟩,
  ⟨1125934300135431,8867029256,0,(-1)⟩,
  ⟨1125934300135433,8867029256,0,(-3)⟩,
  ⟨1126999418470405,8867029256,0,(-1)⟩,
  ⟨1126999418470407,8867029256,0,(-3)⟩,
  ⟨1127033778208775,8867029256,0,(-1)⟩,
  ⟨1127033778208777,8867029256,0,(-3)⟩,
  ⟨1161084278931461,8867029256,0,(-2)⟩,
  ⟨1161084278931463,8867029256,0,(-5)⟩,
  ⟨1161084312485895,8867029256,0,(-2)⟩,
  ⟨1161084312485897,8867029256,0,(-5)⟩,
  ⟨1161118638669831,8867029256,0,(-1)⟩,
  ⟨1161118638669833,8867029256,0,(-2)⟩,
  ⟨1161118672224265,8867029256,0,(-1)⟩,
  ⟨1161118672224267,8867029256,0,(-2)⟩,
  ⟨1162183790559239,8867029256,0,(-2)⟩,
  ⟨1162183790559241,8867029256,0,(-5)⟩,
  ⟨1162218150297609,8867029256,0,(-1)⟩,
  ⟨1162218150297611,8867029256,0,(-2)⟩,
  ⟨36028797018963971,8867029256,0,(-1)⟩,
  ⟨36028797018963973,8867029256,0,(-3)⟩,
  ⟨36028797018963975,8867029256,0,(-1)⟩,
  ⟨36028797052518405,8867029256,0,(-1)⟩,
  ⟨36028797052518407,8867029256,0,(-3)⟩,
  ⟨36028797052518409,8867029256,0,(-1)⟩,
  ⟨36028831378702341,8867029256,0,(-1)⟩,
  ⟨36028831378702343,8867029256,0,(-3)⟩,
  ⟨36028831378702345,8867029256,0,(-1)⟩,
  ⟨36028831412256775,8867029256,0,(-1)⟩,
  ⟨36028831412256777,8867029256,0,(-3)⟩,
  ⟨36028831412256779,8867029256,0,(-1)⟩,
  ⟨36029896530591749,8867029256,0,(-2)⟩,
  ⟨36029896530591751,8867029256,0,(-5)⟩,
  ⟨36029896530591753,8867029256,0,(-1)⟩,
  ⟨36029896564146183,8867029256,0,(-1)⟩,
  ⟨36029896564146185,8867029256,0,(-2)⟩,
  ⟨36029930890330119,8867029256,0,(-2)⟩,
  ⟨36029930890330121,8867029256,0,(-5)⟩,
  ⟨36029930890330123,8867029256,0,(-1)⟩,
  ⟨36029930923884553,8867029256,0,(-1)⟩,
  ⟨36029930923884555,8867029256,0,(-2)⟩,
  ⟨36063981391052805,8867029256,0,(-2)⟩,
  ⟨36063981391052807,8867029256,0,(-5)⟩,
  ⟨36063981391052809,8867029256,0,(-1)⟩,
  ⟨36063981424607239,8867029256,0,(-2)⟩,
  ⟨36063981424607241,8867029256,0,(-5)⟩,
  ⟨36063981424607243,8867029256,0,(-1)⟩,
  ⟨36064015750791175,8867029256,0,(-1)⟩,
  ⟨36064015750791177,8867029256,0,(-2)⟩,
  ⟨36064015784345609,8867029256,0,(-1)⟩,
  ⟨36064015784345611,8867029256,0,(-2)⟩,
  ⟨36065080902680583,8867029256,0,(-4)⟩,
  ⟨36065080902680585,8867029256,0,(-8)⟩,
  ⟨36065080902680587,8867029256,0,(-1)⟩,
  ⟨36065080936235017,8867029256,0,(-2)⟩,
  ⟨36065080936235019,8867029256,0,(-3)⟩,
  ⟨36065115262418953,8867029256,0,(-2)⟩,
  ⟨36065115262418955,8867029256,0,(-3)⟩,
  ⟨36065115295973387,8867029256,0,(-1)⟩,
  ⟨36065115295973389,8867029256,0,(-1)⟩,
  ⟨37154696925806597,8867029256,0,(-1)⟩,
  ⟨37154696925806599,8867029256,0,(-2)⟩,
  ⟨37154696959361031,8867029256,0,(-1)⟩,
  ⟨37154696959361033,8867029256,0,(-2)⟩,
  ⟨37154731285544967,8867029256,0,(-1)⟩,
  ⟨37154731285544969,8867029256,0,(-2)⟩,
  ⟨37154731319099401,8867029256,0,(-1)⟩,
  ⟨37154731319099403,8867029256,0,(-2)⟩,
  ⟨37155796437434375,8867029256,0,(-1)⟩,
  ⟨37155796437434377,8867029256,0,(-2)⟩,
  ⟨37155830797172745,8867029256,0,(-1)⟩,
  ⟨37155830797172747,8867029256,0,(-2)⟩,
  ⟨37189881297895431,8867029256,0,(-2)⟩,
  ⟨37189881297895433,8867029256,0,(-3)⟩,
  ⟨37189881331449865,8867029256,0,(-2)⟩,
  ⟨37189881331449867,8867029256,0,(-3)⟩,
  ⟨37189915657633801,8867029256,0,(-1)⟩,
  ⟨37189915657633803,8867029256,0,(-1)⟩,
  ⟨37189915691188235,8867029256,0,(-1)⟩,
  ⟨37189915691188237,8867029256,0,(-1)⟩,
  ⟨37190980809523209,8867029256,0,(-2)⟩,
  ⟨37190980809523211,8867029256,0,(-3)⟩,
  ⟨37191015169261579,8867029256,0,(-1)⟩,
  ⟨37191015169261581,8867029256,0,(-1)⟩,
  ⟨2305843009213693957,8867029256,0,(-1)⟩,
  ⟨2305843009213693959,8867029256,0,(-2)⟩,
  ⟨2305843009247248391,8867029256,0,(-1)⟩,
  ⟨2305843009247248393,8867029256,0,(-2)⟩,
  ⟨2305843043573432327,8867029256,0,(-1)⟩,
  ⟨2305843043573432329,8867029256,0,(-2)⟩,
  ⟨2305843043606986761,8867029256,0,(-1)⟩,
  ⟨2305843043606986763,8867029256,0,(-2)⟩,
  ⟨2305844108725321735,8867029256,0,(-1)⟩,
  ⟨2305844108725321737,8867029256,0,(-2)⟩,
  ⟨2305844143085060105,8867029256,0,(-1)⟩,
  ⟨2305844143085060107,8867029256,0,(-2)⟩,
  ⟨2305878193585782791,8867029256,0,(-2)⟩,
  ⟨2305878193585782793,8867029256,0,(-3)⟩,
  ⟨2305878193619337225,8867029256,0,(-2)⟩,
  ⟨2305878193619337227,8867029256,0,(-3)⟩,
  ⟨2305878227945521161,8867029256,0,(-1)⟩,
  ⟨2305878227945521163,8867029256,0,(-1)⟩,
  ⟨2305878227979075595,8867029256,0,(-1)⟩,
  ⟨2305878227979075597,8867029256,0,(-1)⟩,
  ⟨2305879293097410569,8867029256,0,(-2)⟩,
  ⟨2305879293097410571,8867029256,0,(-3)⟩,
  ⟨2305879327457148939,8867029256,0,(-1)⟩,
  ⟨2305879327457148941,8867029256,0,(-1)⟩,
  ⟨36893488147419103235,8867029256,0,(-1)⟩,
  ⟨36893488147419103237,8867029256,0,(-3)⟩,
  ⟨36893488147419103239,8867029256,0,(-1)⟩,
  ⟨36893488147452657669,8867029256,0,(-1)⟩,
  ⟨36893488147452657671,8867029256,0,(-3)⟩,
  ⟨36893488147452657673,8867029256,0,(-1)⟩,
  ⟨36893488181778841605,8867029256,0,(-1)⟩,
  ⟨36893488181778841607,8867029256,0,(-3)⟩,
  ⟨36893488181778841609,8867029256,0,(-1)⟩,
  ⟨36893488181812396039,8867029256,0,(-1)⟩,
  ⟨36893488181812396041,8867029256,0,(-3)⟩,
  ⟨36893488181812396043,8867029256,0,(-1)⟩,
  ⟨36893489246930731013,8867029256,0,(-2)⟩,
  ⟨36893489246930731015,8867029256,0,(-5)⟩,
  ⟨36893489246930731017,8867029256,0,(-1)⟩,
  ⟨36893489246964285447,8867029256,0,(-1)⟩,
  ⟨36893489246964285449,8867029256,0,(-2)⟩,
  ⟨36893489281290469383,8867029256,0,(-2)⟩,
  ⟨36893489281290469385,8867029256,0,(-5)⟩,
  ⟨36893489281290469387,8867029256,0,(-1)⟩,
  ⟨36893489281324023817,8867029256,0,(-1)⟩,
  ⟨36893489281324023819,8867029256,0,(-2)⟩,
  ⟨36893523331791192069,8867029256,0,(-1)⟩,
  ⟨36893523331791192071,8867029256,0,(-3)⟩,
  ⟨36893523331791192073,8867029256,0,(-1)⟩,
  ⟨36893523331824746503,8867029256,0,(-1)⟩,
  ⟨36893523331824746505,8867029256,0,(-3)⟩,
  ⟨36893523331824746507,8867029256,0,(-1)⟩,
  ⟨36893524431302819847,8867029256,0,(-2)⟩,
  ⟨36893524431302819849,8867029256,0,(-5)⟩,
  ⟨36893524431302819851,8867029256,0,(-1)⟩,
  ⟨36893524431336374281,8867029256,0,(-1)⟩,
  ⟨36893524431336374283,8867029256,0,(-2)⟩,
  ⟨36894614047325945861,8867029256,0,(-1)⟩,
  ⟨36894614047325945863,8867029256,0,(-2)⟩,
  ⟨36894614047359500295,8867029256,0,(-1)⟩,
  ⟨36894614047359500297,8867029256,0,(-2)⟩,
  ⟨36894614081685684231,8867029256,0,(-1)⟩,
  ⟨36894614081685684233,8867029256,0,(-2)⟩,
  ⟨36894614081719238665,8867029256,0,(-1)⟩,
  ⟨36894614081719238667,8867029256,0,(-2)⟩,
  ⟨36894615146837573639,8867029256,0,(-1)⟩,
  ⟨36894615146837573641,8867029256,0,(-2)⟩,
  ⟨36894615181197312009,8867029256,0,(-1)⟩,
  ⟨36894615181197312011,8867029256,0,(-2)⟩,
  ⟨36894649231698034695,8867029256,0,(-1)⟩,
  ⟨36894649231698034697,8867029256,0,(-2)⟩,
  ⟨36894649231731589129,8867029256,0,(-1)⟩,
  ⟨36894649231731589131,8867029256,0,(-2)⟩,
  ⟨36894650331209662473,8867029256,0,(-1)⟩,
  ⟨36894650331209662475,8867029256,0,(-2)⟩,
  ⟨36929516944438067205,8867029256,0,(-1)⟩,
  ⟨36929516944438067207,8867029256,0,(-2)⟩,
  ⟨36929516944471621639,8867029256,0,(-1)⟩,
  ⟨36929516944471621641,8867029256,0,(-2)⟩,
  ⟨36929516978797805575,8867029256,0,(-1)⟩,
  ⟨36929516978797805577,8867029256,0,(-2)⟩,
  ⟨36929516978831360009,8867029256,0,(-1)⟩,
  ⟨36929516978831360011,8867029256,0,(-2)⟩,
  ⟨36929518043949694983,8867029256,0,(-2)⟩,
  ⟨36929518043949694985,8867029256,0,(-3)⟩,
  ⟨36929518043983249417,8867029256,0,(-1)⟩,
  ⟨36929518043983249419,8867029256,0,(-1)⟩,
  ⟨36929518078309433353,8867029256,0,(-2)⟩,
  ⟨36929518078309433355,8867029256,0,(-3)⟩,
  ⟨36929518078342987787,8867029256,0,(-1)⟩,
  ⟨36929518078342987789,8867029256,0,(-1)⟩,
  ⟨36929552128810156039,8867029256,0,(-1)⟩,
  ⟨36929552128810156041,8867029256,0,(-2)⟩,
  ⟨36929552128843710473,8867029256,0,(-1)⟩,
  ⟨36929552128843710475,8867029256,0,(-2)⟩,
  ⟨36929553228321783817,8867029256,0,(-2)⟩,
  ⟨36929553228321783819,8867029256,0,(-3)⟩,
  ⟨36929553228355338251,8867029256,0,(-1)⟩,
  ⟨36929553228355338253,8867029256,0,(-1)⟩,
  ⟨36930642844344909831,8867029256,0,(-1)⟩,
  ⟨36930642844344909833,8867029256,0,(-1)⟩,
  ⟨36930642844378464265,8867029256,0,(-1)⟩,
  ⟨36930642844378464267,8867029256,0,(-1)⟩,
  ⟨36930642878704648201,8867029256,0,(-1)⟩,
  ⟨36930642878704648203,8867029256,0,(-1)⟩,
  ⟨36930642878738202635,8867029256,0,(-1)⟩,
  ⟨36930642878738202637,8867029256,0,(-1)⟩,
  ⟨36930643943856537609,8867029256,0,(-1)⟩,
  ⟨36930643943856537611,8867029256,0,(-1)⟩,
  ⟨36930643978216275979,8867029256,0,(-1)⟩,
  ⟨36930643978216275981,8867029256,0,(-1)⟩,
  ⟨36930678028716998665,8867029256,0,(-1)⟩,
  ⟨36930678028716998667,8867029256,0,(-1)⟩,
  ⟨36930678028750553099,8867029256,0,(-1)⟩,
  ⟨36930678028750553101,8867029256,0,(-1)⟩,
  ⟨36930679128228626443,8867029256,0,(-1)⟩,
  ⟨36930679128228626445,8867029256,0,(-1)⟩,
  ⟨39199331156632797191,8867029256,0,(-1)⟩,
  ⟨39199331156632797193,8867029256,0,(-1)⟩,
  ⟨39199331156666351625,8867029256,0,(-1)⟩,
  ⟨39199331156666351627,8867029256,0,(-1)⟩,
  ⟨39199331190992535561,8867029256,0,(-1)⟩,
  ⟨39199331190992535563,8867029256,0,(-1)⟩,
  ⟨39199331191026089995,8867029256,0,(-1)⟩,
  ⟨39199331191026089997,8867029256,0,(-1)⟩,
  ⟨39199332256144424969,8867029256,0,(-1)⟩,
  ⟨39199332256144424971,8867029256,0,(-1)⟩,
  ⟨39199332290504163339,8867029256,0,(-1)⟩,
  ⟨39199332290504163341,8867029256,0,(-1)⟩,
  ⟨39199366341004886025,8867029256,0,(-1)⟩,
  ⟨39199366341004886027,8867029256,0,(-1)⟩,
  ⟨39199366341038440459,8867029256,0,(-1)⟩,
  ⟨39199366341038440461,8867029256,0,(-1)⟩,
  ⟨39199367440516513803,8867029256,0,(-1)⟩,
  ⟨39199367440516513805,8867029256,0,(-1)⟩,
  ⟨1180591620717411303427,8867029256,0,(-1)⟩,
  ⟨1180591620717411303429,8867029256,0,(-3)⟩,
  ⟨1180591620717411303431,8867029256,0,(-1)⟩,
  ⟨1180591620717444857861,8867029256,0,(-1)⟩,
  ⟨1180591620717444857863,8867029256,0,(-3)⟩,
  ⟨1180591620717444857865,8867029256,0,(-1)⟩,
  ⟨1180591620751771041797,8867029256,0,(-1)⟩,
  ⟨1180591620751771041799,8867029256,0,(-3)⟩,
  ⟨1180591620751771041801,8867029256,0,(-1)⟩,
  ⟨1180591620751804596231,8867029256,0,(-1)⟩,
  ⟨1180591620751804596233,8867029256,0,(-3)⟩,
  ⟨1180591620751804596235,8867029256,0,(-1)⟩,
  ⟨1180591621816922931205,8867029256,0,(-2)⟩,
  ⟨1180591621816922931207,8867029256,0,(-5)⟩,
  ⟨1180591621816922931209,8867029256,0,(-1)⟩,
  ⟨1180591621816956485639,8867029256,0,(-1)⟩,
  ⟨1180591621816956485641,8867029256,0,(-2)⟩,
  ⟨1180591621851282669575,8867029256,0,(-2)⟩,
  ⟨1180591621851282669577,8867029256,0,(-5)⟩,
  ⟨1180591621851282669579,8867029256,0,(-1)⟩,
  ⟨1180591621851316224009,8867029256,0,(-1)⟩,
  ⟨1180591621851316224011,8867029256,0,(-2)⟩,
  ⟨1180591655901783392261,8867029256,0,(-2)⟩,
  ⟨1180591655901783392263,8867029256,0,(-5)⟩,
  ⟨1180591655901783392265,8867029256,0,(-1)⟩,
  ⟨1180591655901816946695,8867029256,0,(-2)⟩,
  ⟨1180591655901816946697,8867029256,0,(-5)⟩,
  ⟨1180591655901816946699,8867029256,0,(-1)⟩,
  ⟨1180591655936143130631,8867029256,0,(-1)⟩,
  ⟨1180591655936143130633,8867029256,0,(-2)⟩,
  ⟨1180591655936176685065,8867029256,0,(-1)⟩,
  ⟨1180591655936176685067,8867029256,0,(-2)⟩,
  ⟨1180591657001295020039,8867029256,0,(-4)⟩,
  ⟨1180591657001295020041,8867029256,0,(-8)⟩,
  ⟨1180591657001295020043,8867029256,0,(-1)⟩,
  ⟨1180591657001328574473,8867029256,0,(-2)⟩,
  ⟨1180591657001328574475,8867029256,0,(-3)⟩,
  ⟨1180591657035654758409,8867029256,0,(-2)⟩,
  ⟨1180591657035654758411,8867029256,0,(-3)⟩,
  ⟨1180591657035688312843,8867029256,0,(-1)⟩,
  ⟨1180591657035688312845,8867029256,0,(-1)⟩,
  ⟨1180592746617318146053,8867029256,0,(-1)⟩,
  ⟨1180592746617318146055,8867029256,0,(-2)⟩,
  ⟨1180592746617351700487,8867029256,0,(-1)⟩,
  ⟨1180592746617351700489,8867029256,0,(-2)⟩,
  ⟨1180592746651677884423,8867029256,0,(-1)⟩,
  ⟨1180592746651677884425,8867029256,0,(-2)⟩,
  ⟨1180592746651711438857,8867029256,0,(-1)⟩,
  ⟨1180592746651711438859,8867029256,0,(-2)⟩,
  ⟨1180592747716829773831,8867029256,0,(-1)⟩,
  ⟨1180592747716829773833,8867029256,0,(-2)⟩,
  ⟨1180592747751189512201,8867029256,0,(-1)⟩,
  ⟨1180592747751189512203,8867029256,0,(-2)⟩,
  ⟨1180592781801690234887,8867029256,0,(-2)⟩,
  ⟨1180592781801690234889,8867029256,0,(-3)⟩,
  ⟨1180592781801723789321,8867029256,0,(-2)⟩,
  ⟨1180592781801723789323,8867029256,0,(-3)⟩,
  ⟨1180592781836049973257,8867029256,0,(-1)⟩,
  ⟨1180592781836049973259,8867029256,0,(-1)⟩,
  ⟨1180592781836083527691,8867029256,0,(-1)⟩,
  ⟨1180592781836083527693,8867029256,0,(-1)⟩,
  ⟨1180592782901201862665,8867029256,0,(-2)⟩,
  ⟨1180592782901201862667,8867029256,0,(-3)⟩,
  ⟨1180592782935561601035,8867029256,0,(-1)⟩,
  ⟨1180592782935561601037,8867029256,0,(-1)⟩,
  ⟨1217485108864830406661,8867029256,0,(-1)⟩,
  ⟨1217485108864830406663,8867029256,0,(-2)⟩,
  ⟨1217485108864863961095,8867029256,0,(-1)⟩,
  ⟨1217485108864863961097,8867029256,0,(-2)⟩,
  ⟨1217485108899190145031,8867029256,0,(-1)⟩,
  ⟨1217485108899190145033,8867029256,0,(-2)⟩,
  ⟨1217485108899223699465,8867029256,0,(-1)⟩,
  ⟨1217485108899223699467,8867029256,0,(-2)⟩,
  ⟨1217485109964342034439,8867029256,0,(-2)⟩,
  ⟨1217485109964342034441,8867029256,0,(-3)⟩,
  ⟨1217485109964375588873,8867029256,0,(-1)⟩,
  ⟨1217485109964375588875,8867029256,0,(-1)⟩,
  ⟨1217485109998701772809,8867029256,0,(-2)⟩,
  ⟨1217485109998701772811,8867029256,0,(-3)⟩,
  ⟨1217485109998735327243,8867029256,0,(-1)⟩,
  ⟨1217485109998735327245,8867029256,0,(-1)⟩,
  ⟨1217485144049202495495,8867029256,0,(-1)⟩,
  ⟨1217485144049202495497,8867029256,0,(-2)⟩,
  ⟨1217485144049236049929,8867029256,0,(-1)⟩,
  ⟨1217485144049236049931,8867029256,0,(-2)⟩,
  ⟨1217485145148714123273,8867029256,0,(-2)⟩,
  ⟨1217485145148714123275,8867029256,0,(-3)⟩,
  ⟨1217485145148747677707,8867029256,0,(-1)⟩,
  ⟨1217485145148747677709,8867029256,0,(-1)⟩,
  ⟨1217486234764737249287,8867029256,0,(-1)⟩,
  ⟨1217486234764737249289,8867029256,0,(-1)⟩,
  ⟨1217486234764770803721,8867029256,0,(-1)⟩,
  ⟨1217486234764770803723,8867029256,0,(-1)⟩,
  ⟨1217486234799096987657,8867029256,0,(-1)⟩,
  ⟨1217486234799096987659,8867029256,0,(-1)⟩,
  ⟨1217486234799130542091,8867029256,0,(-1)⟩,
  ⟨1217486234799130542093,8867029256,0,(-1)⟩,
  ⟨1217486235864248877065,8867029256,0,(-1)⟩,
  ⟨1217486235864248877067,8867029256,0,(-1)⟩,
  ⟨1217486235898608615435,8867029256,0,(-1)⟩,
  ⟨1217486235898608615437,8867029256,0,(-1)⟩,
  ⟨1217486269949109338121,8867029256,0,(-1)⟩,
  ⟨1217486269949109338123,8867029256,0,(-1)⟩,
  ⟨1217486269949142892555,8867029256,0,(-1)⟩,
  ⟨1217486269949142892557,8867029256,0,(-1)⟩,
  ⟨1217486271048620965899,8867029256,0,(-1)⟩,
  ⟨1217486271048620965901,8867029256,0,(-1)⟩,
  ⟨75557863725914323419141,8867029256,0,1⟩,
  ⟨75557863725914323419143,8867029256,0,2⟩,
  ⟨75557863725914356973575,8867029256,0,1⟩,
  ⟨75557863725914356973577,8867029256,0,2⟩,
  ⟨75557863725948683157511,8867029256,0,1⟩,
  ⟨75557863725948683157513,8867029256,0,2⟩,
  ⟨75557863725948716711945,8867029256,0,1⟩,
  ⟨75557863725948716711947,8867029256,0,2⟩,
  ⟨75557863727013835046919,8867029256,0,2⟩,
  ⟨75557863727013835046921,8867029256,0,3⟩,
  ⟨75557863727013868601353,8867029256,0,1⟩,
  ⟨75557863727013868601355,8867029256,0,1⟩,
  ⟨75557863727048194785289,8867029256,0,2⟩,
  ⟨75557863727048194785291,8867029256,0,3⟩,
  ⟨75557863727048228339723,8867029256,0,1⟩,
  ⟨75557863727048228339725,8867029256,0,1⟩,
  ⟨75557863761098695507975,8867029256,0,1⟩,
  ⟨75557863761098695507977,8867029256,0,2⟩,
  ⟨75557863761098729062409,8867029256,0,1⟩,
  ⟨75557863761098729062411,8867029256,0,2⟩,
  ⟨75557863762198207135753,8867029256,0,2⟩,
  ⟨75557863762198207135755,8867029256,0,3⟩,
  ⟨75557863762198240690187,8867029256,0,1⟩,
  ⟨75557863762198240690189,8867029256,0,1⟩,
  ⟨75557864851814230261767,8867029256,0,1⟩,
  ⟨75557864851814230261769,8867029256,0,1⟩,
  ⟨75557864851814263816201,8867029256,0,1⟩,
  ⟨75557864851814263816203,8867029256,0,1⟩,
  ⟨75557864851848590000137,8867029256,0,1⟩,
  ⟨75557864851848590000139,8867029256,0,1⟩,
  ⟨75557864851848623554571,8867029256,0,1⟩,
  ⟨75557864851848623554573,8867029256,0,1⟩,
  ⟨75557864852913741889545,8867029256,0,1⟩,
  ⟨75557864852913741889547,8867029256,0,1⟩,
  ⟨75557864852948101627915,8867029256,0,1⟩,
  ⟨75557864852948101627917,8867029256,0,1⟩,
  ⟨75557864886998602350601,8867029256,0,1⟩,
  ⟨75557864886998602350603,8867029256,0,1⟩,
  ⟨75557864886998635905035,8867029256,0,1⟩,
  ⟨75557864886998635905037,8867029256,0,1⟩,
  ⟨75557864888098113978379,8867029256,0,1⟩,
  ⟨75557864888098113978381,8867029256,0,1⟩,
  ⟨36283883716617,8868045064,0,(-1)⟩,
  ⟨36065080902680587,8868045064,0,(-1)⟩,
  ⟨1180591657001295020043,8868045064,0,(-1)⟩,
  ⟨1152921504606846982,8900583688,0,(-1)⟩,
  ⟨1152921504640401416,8900583688,0,(-1)⟩,
  ⟨1152921538966585352,8900583688,0,(-1)⟩,
  ⟨1152921539000139786,8900583688,0,(-1)⟩,
  ⟨1152922604118474760,8900583688,0,(-1)⟩,
  ⟨1152922638478213130,8900583688,0,(-1)⟩,
  ⟨1152956688978935816,8900583688,0,(-2)⟩,
  ⟨1152956689012490250,8900583688,0,(-2)⟩,
  ⟨1152956723338674186,8900583688,0,(-1)⟩,
  ⟨1152956723372228620,8900583688,0,(-1)⟩,
  ⟨1152957788490563594,8900583688,0,(-2)⟩,
  ⟨1152957822850301964,8900583688,0,(-1)⟩,
  ⟨38046409652025950216,8900583688,0,(-1)⟩,
  ⟨38046409652059504650,8900583688,0,(-1)⟩,
  ⟨38046409686385688586,8900583688,0,(-1)⟩,
  ⟨38046409686419243020,8900583688,0,(-1)⟩,
  ⟨38046410751537577994,8900583688,0,(-1)⟩,
  ⟨38046410785897316364,8900583688,0,(-1)⟩,
  ⟨38046444836398039050,8900583688,0,(-1)⟩,
  ⟨38046444836431593484,8900583688,0,(-1)⟩,
  ⟨38046445935909666828,8900583688,0,(-1)⟩,
  ⟨37780084785561280184330,9907183880,0,(-1)⟩,
  ⟨37780084785595639922700,9907183880,0,(-1)⟩,
  ⟨37780084820745652273164,9907183880,0,(-1)⟩,
  ⟨37780084784461768556552,9907216648,0,(-1)⟩,
  ⟨37780084784461802110986,9907216648,0,(-1)⟩,
  ⟨37780084784496128294922,9907216648,0,(-1)⟩,
  ⟨37780084784496161849356,9907216648,0,(-1)⟩,
  ⟨37780084785561280184330,9907216648,0,(-1)⟩,
  ⟨37780084785595639922700,9907216648,0,(-1)⟩,
  ⟨37780084819646140645386,9907216648,0,(-1)⟩,
  ⟨37780084819646174199820,9907216648,0,(-1)⟩,
  ⟨37780084820745652273164,9907216648,0,(-1)⟩,
  ⟨37780084820745652273162,9908232456,0,(-1)⟩,
  ⟨37780084820745652273164,9908232456,0,(-1)⟩,
  ⟨37778931864056673337353,9940738312,0,(-1)⟩,
  ⟨37778931864091033075723,9940738312,0,(-1)⟩,
  ⟨37778931899241045426187,9940738312,0,(-1)⟩,
  ⟨37778931862957161709573,9940771080,0,(-1)⟩,
  ⟨37778931862957161709575,9940771080,0,(-1)⟩,
  ⟨37778931862957195264007,9940771080,0,(-1)⟩,
  ⟨37778931862957195264009,9940771080,0,(-1)⟩,
  ⟨37778931862991521447943,9940771080,0,(-1)⟩,
  ⟨37778931862991521447945,9940771080,0,(-1)⟩,
  ⟨37778931862991555002377,9940771080,0,(-1)⟩,
  ⟨37778931862991555002379,9940771080,0,(-1)⟩,
  ⟨37778931864056673337351,9940771080,0,(-2)⟩,
  ⟨37778931864056673337353,9940771080,0,(-1)⟩,
  ⟨37778931864056706891785,9940771080,0,(-1)⟩,
  ⟨37778931864091033075721,9940771080,0,(-2)⟩,
  ⟨37778931864091033075723,9940771080,0,(-1)⟩,
  ⟨37778931864091066630155,9940771080,0,(-1)⟩,
  ⟨37778931898141533798407,9940771080,0,(-1)⟩,
  ⟨37778931898141533798409,9940771080,0,(-1)⟩,
  ⟨37778931898141567352841,9940771080,0,(-1)⟩,
  ⟨37778931898141567352843,9940771080,0,(-1)⟩,
  ⟨37778931899241045426185,9940771080,0,(-2)⟩,
  ⟨37778931899241045426187,9940771080,0,(-1)⟩,
  ⟨37778931899241078980619,9940771080,0,(-1)⟩,
  ⟨37778932988857068552199,9940771080,0,(-1)⟩,
  ⟨37778932988857102106633,9940771080,0,(-1)⟩,
  ⟨37778932988891428290569,9940771080,0,(-1)⟩,
  ⟨37778932988891461845003,9940771080,0,(-1)⟩,
  ⟨37778932989956580179977,9940771080,0,(-1)⟩,
  ⟨37778932989990939918347,9940771080,0,(-1)⟩,
  ⟨37778933024041440641033,9940771080,0,(-1)⟩,
  ⟨37778933024041474195467,9940771080,0,(-1)⟩,
  ⟨37778933025140952268811,9940771080,0,(-1)⟩,
  ⟨37778931899241045426187,9941786888,0,(-1)⟩],[0, 0, 0, 0, 18, 0, 17, 0],false⟩
def pathBFirstSlackPureMemoNode29 : PureFullMemoNode := ⟨[2, 3, 4, 7, 8, 9, 10, 11],[2, 3, 4, 7, 8, 9, 10, 11],[⟨37778931898141533798408,7792238856,1,0⟩,
  ⟨37778931898141567352842,7792238856,1,0⟩,
  ⟨37778931899241045426186,7792238856,2,0⟩,
  ⟨37778931899241078980620,7792238856,1,0⟩,
  ⟨37778933024041440641034,7792238856,1,0⟩,
  ⟨37778933024041474195468,7792238856,1,0⟩,
  ⟨37778933025140952268812,7792238856,1,0⟩,
  ⟨37778931862957161709572,7793287432,1,0⟩,
  ⟨37778931862957161709574,7793287432,3,0⟩,
  ⟨37778931862957161709576,7793287432,1,0⟩,
  ⟨37778931862957195264006,7793287432,1,0⟩,
  ⟨37778931862957195264008,7793287432,3,0⟩,
  ⟨37778931862957195264010,7793287432,1,0⟩,
  ⟨37778931862991521447942,7793287432,1,0⟩,
  ⟨37778931862991521447944,7793287432,2,0⟩,
  ⟨37778931862991555002376,7793287432,1,0⟩,
  ⟨37778931862991555002378,7793287432,2,0⟩,
  ⟨37778931864056673337350,7793287432,2,0⟩,
  ⟨37778931864056673337352,7793287432,5,0⟩,
  ⟨37778931864056673337354,7793287432,1,0⟩,
  ⟨37778931864056706891784,7793287432,1,0⟩,
  ⟨37778931864056706891786,7793287432,2,0⟩,
  ⟨37778931864091033075720,7793287432,2,0⟩,
  ⟨37778931864091033075722,7793287432,3,0⟩,
  ⟨37778931864091066630154,7793287432,1,0⟩,
  ⟨37778931864091066630156,7793287432,1,0⟩,
  ⟨37778931898141533798406,7793287432,1,0⟩,
  ⟨37778931898141533798408,7793287432,2,0⟩,
  ⟨37778931898141567352840,7793287432,1,0⟩,
  ⟨37778931898141567352842,7793287432,2,0⟩,
  ⟨37778931899241045426184,7793287432,2,0⟩,
  ⟨37778931899241045426186,7793287432,3,0⟩,
  ⟨37778931899241078980618,7793287432,1,0⟩,
  ⟨37778931899241078980620,7793287432,1,0⟩,
  ⟨37778932988857068552198,7793287432,1,0⟩,
  ⟨37778932988857068552200,7793287432,2,0⟩,
  ⟨37778932988857102106632,7793287432,1,0⟩,
  ⟨37778932988857102106634,7793287432,2,0⟩,
  ⟨37778932988891428290568,7793287432,1,0⟩,
  ⟨37778932988891428290570,7793287432,1,0⟩,
  ⟨37778932988891461845002,7793287432,1,0⟩,
  ⟨37778932988891461845004,7793287432,1,0⟩,
  ⟨37778932989956580179976,7793287432,1,0⟩,
  ⟨37778932989956580179978,7793287432,2,0⟩,
  ⟨37778932989990939918346,7793287432,1,0⟩,
  ⟨37778932989990939918348,7793287432,1,0⟩,
  ⟨37778933024041440641032,7793287432,1,0⟩,
  ⟨37778933024041440641034,7793287432,1,0⟩,
  ⟨37778933024041474195466,7793287432,1,0⟩,
  ⟨37778933024041474195468,7793287432,1,0⟩,
  ⟨37778933025140952268810,7793287432,1,0⟩,
  ⟨37778933025140952268812,7793287432,1,0⟩,
  ⟨37780084819646140645385,7825793288,(-1),0⟩,
  ⟨37780084819646174199819,7825793288,(-1),0⟩,
  ⟨37780084820745652273163,7825793288,(-1),0⟩,
  ⟨37780084784461768556551,7826841864,1,0⟩,
  ⟨37780084784461768556553,7826841864,1,0⟩,
  ⟨37780084784461802110985,7826841864,1,0⟩,
  ⟨37780084784461802110987,7826841864,1,0⟩,
  ⟨37780084784496128294921,7826841864,1,0⟩,
  ⟨37780084784496161849355,7826841864,1,0⟩,
  ⟨37780084785561280184329,7826841864,1,0⟩,
  ⟨37780084785561280184331,7826841864,1,0⟩,
  ⟨37780084785595639922699,7826841864,1,0⟩,
  ⟨37780084819646140645385,7826841864,1,0⟩,
  ⟨37780084819646174199819,7826841864,1,0⟩,
  ⟨37780084820745652273163,7826841864,1,0⟩,
  ⟨1152921504606846981,8833474824,1,0⟩,
  ⟨1152921504606846983,8833474824,1,0⟩,
  ⟨1152921504640401415,8833474824,1,0⟩,
  ⟨1152921504640401417,8833474824,1,0⟩,
  ⟨1152921538966585351,8833474824,1,0⟩,
  ⟨1152921539000139785,8833474824,1,0⟩,
  ⟨1152922604118474759,8833474824,1,0⟩,
  ⟨1152922604118474761,8833474824,1,0⟩,
  ⟨1152922638478213129,8833474824,1,0⟩,
  ⟨1152956688978935815,8833474824,2,0⟩,
  ⟨1152956688978935817,8833474824,1,0⟩,
  ⟨1152956689012490249,8833474824,2,0⟩,
  ⟨1152956689012490251,8833474824,1,0⟩,
  ⟨1152956723338674185,8833474824,1,0⟩,
  ⟨1152956723372228619,8833474824,1,0⟩,
  ⟨1152957788490563593,8833474824,2,0⟩,
  ⟨1152957788490563595,8833474824,1,0⟩,
  ⟨1152957822850301963,8833474824,1,0⟩,
  ⟨38046409652025950215,8833474824,1,0⟩,
  ⟨38046409652025950217,8833474824,1,0⟩,
  ⟨38046409652059504649,8833474824,1,0⟩,
  ⟨38046409652059504651,8833474824,1,0⟩,
  ⟨38046409686385688585,8833474824,1,0⟩,
  ⟨38046409686419243019,8833474824,1,0⟩,
  ⟨38046410751537577993,8833474824,1,0⟩,
  ⟨38046410751537577995,8833474824,1,0⟩,
  ⟨38046410785897316363,8833474824,1,0⟩,
  ⟨38046444836398039049,8833474824,1,0⟩,
  ⟨38046444836431593483,8833474824,1,0⟩,
  ⟨38046445935909666827,8833474824,1,0⟩,
  ⟨1152956688978935817,8834523400,1,0⟩,
  ⟨1152956689012490251,8834523400,1,0⟩,
  ⟨1152957788490563595,8834523400,1,0⟩,
  ⟨35184372088838,8865980680,1,0⟩,
  ⟨35184405643272,8865980680,1,0⟩,
  ⟨36283883716616,8865980680,2,0⟩,
  ⟨36283917271050,8865980680,1,0⟩,
  ⟨1161084278931464,8865980680,1,0⟩,
  ⟨1161084312485898,8865980680,1,0⟩,
  ⟨1162183790559242,8865980680,1,0⟩,
  ⟨36063981391052808,8865980680,1,0⟩,
  ⟨36063981424607242,8865980680,1,0⟩,
  ⟨36065080902680586,8865980680,2,0⟩,
  ⟨36065080936235020,8865980680,1,0⟩,
  ⟨37189881297895434,8865980680,1,0⟩,
  ⟨37189881331449868,8865980680,1,0⟩,
  ⟨37190980809523212,8865980680,1,0⟩,
  ⟨2305878193585782794,8865980680,1,0⟩,
  ⟨2305878193619337228,8865980680,1,0⟩,
  ⟨2305879293097410572,8865980680,1,0⟩,
  ⟨1180591655901783392264,8865980680,1,0⟩,
  ⟨1180591655901816946698,8865980680,1,0⟩,
  ⟨1180591657001295020042,8865980680,2,0⟩,
  ⟨1180591657001328574476,8865980680,1,0⟩,
  ⟨1180592781801690234890,8865980680,1,0⟩,
  ⟨1180592781801723789324,8865980680,1,0⟩,
  ⟨1180592782901201862668,8865980680,1,0⟩,
  ⟨0,8867029256,1,0⟩,
  ⟨2,8867029256,6,0⟩,
  ⟨4,8867029256,8,0⟩,
  ⟨6,8867029256,2,0⟩,
  ⟨33554434,8867029256,1,0⟩,
  ⟨33554436,8867029256,6,0⟩,
  ⟨33554438,8867029256,8,0⟩,
  ⟨33554440,8867029256,2,0⟩,
  ⟨34359738370,8867029256,1,0⟩,
  ⟨34359738372,8867029256,5,0⟩,
  ⟨34359738374,8867029256,4,0⟩,
  ⟨34393292804,8867029256,1,0⟩,
  ⟨34393292806,8867029256,5,0⟩,
  ⟨34393292808,8867029256,4,0⟩,
  ⟨1099511627778,8867029256,2,0⟩,
  ⟨1099511627780,8867029256,11,0⟩,
  ⟨1099511627782,8867029256,13,0⟩,
  ⟨1099511627784,8867029256,2,0⟩,
  ⟨1099545182212,8867029256,1,0⟩,
  ⟨1099545182214,8867029256,5,0⟩,
  ⟨1099545182216,8867029256,5,0⟩,
  ⟨1133871366148,8867029256,2,0⟩,
  ⟨1133871366150,8867029256,9,0⟩,
  ⟨1133871366152,8867029256,6,0⟩,
  ⟨1133904920582,8867029256,1,0⟩,
  ⟨1133904920584,8867029256,4,0⟩,
  ⟨1133904920586,8867029256,2,0⟩,
  ⟨35184372088834,8867029256,2,0⟩,
  ⟨35184372088836,8867029256,10,0⟩,
  ⟨35184372088838,8867029256,9,0⟩,
  ⟨35184372088840,8867029256,1,0⟩,
  ⟨35184405643268,8867029256,2,0⟩,
  ⟨35184405643270,8867029256,10,0⟩,
  ⟨35184405643272,8867029256,9,0⟩,
  ⟨35184405643274,8867029256,1,0⟩,
  ⟨35218731827204,8867029256,1,0⟩,
  ⟨35218731827206,8867029256,4,0⟩,
  ⟨35218731827208,8867029256,2,0⟩,
  ⟨35218765381638,8867029256,1,0⟩,
  ⟨35218765381640,8867029256,4,0⟩,
  ⟨35218765381642,8867029256,2,0⟩,
  ⟨36283883716612,8867029256,4,0⟩,
  ⟨36283883716614,8867029256,18,0⟩,
  ⟨36283883716616,8867029256,14,0⟩,
  ⟨36283883716618,8867029256,1,0⟩,
  ⟨36283917271046,8867029256,2,0⟩,
  ⟨36283917271048,8867029256,8,0⟩,
  ⟨36283917271050,8867029256,5,0⟩,
  ⟨36318243454982,8867029256,2,0⟩,
  ⟨36318243454984,8867029256,7,0⟩,
  ⟨36318243454986,8867029256,3,0⟩,
  ⟨36318277009416,8867029256,1,0⟩,
  ⟨36318277009418,8867029256,3,0⟩,
  ⟨36318277009420,8867029256,1,0⟩,
  ⟨1125899906842626,8867029256,1,0⟩,
  ⟨1125899906842628,8867029256,5,0⟩,
  ⟨1125899906842630,8867029256,5,0⟩,
  ⟨1125899940397060,8867029256,1,0⟩,
  ⟨1125899940397062,8867029256,5,0⟩,
  ⟨1125899940397064,8867029256,5,0⟩,
  ⟨1125934266580996,8867029256,1,0⟩,
  ⟨1125934266580998,8867029256,4,0⟩,
  ⟨1125934266581000,8867029256,2,0⟩,
  ⟨1125934300135430,8867029256,1,0⟩,
  ⟨1125934300135432,8867029256,4,0⟩,
  ⟨1125934300135434,8867029256,2,0⟩,
  ⟨1126999418470404,8867029256,1,0⟩,
  ⟨1126999418470406,8867029256,5,0⟩,
  ⟨1126999418470408,8867029256,5,0⟩,
  ⟨1127033778208774,8867029256,1,0⟩,
  ⟨1127033778208776,8867029256,4,0⟩,
  ⟨1127033778208778,8867029256,2,0⟩,
  ⟨1161084278931460,8867029256,2,0⟩,
  ⟨1161084278931462,8867029256,8,0⟩,
  ⟨1161084278931464,8867029256,5,0⟩,
  ⟨1161084312485894,8867029256,2,0⟩,
  ⟨1161084312485896,8867029256,8,0⟩,
  ⟨1161084312485898,8867029256,5,0⟩,
  ⟨1161118638669830,8867029256,1,0⟩,
  ⟨1161118638669832,8867029256,3,0⟩,
  ⟨1161118638669834,8867029256,1,0⟩,
  ⟨1161118672224264,8867029256,1,0⟩,
  ⟨1161118672224266,8867029256,3,0⟩,
  ⟨1161118672224268,8867029256,1,0⟩,
  ⟨1162183790559238,8867029256,2,0⟩,
  ⟨1162183790559240,8867029256,8,0⟩,
  ⟨1162183790559242,8867029256,5,0⟩,
  ⟨1162218150297608,8867029256,1,0⟩,
  ⟨1162218150297610,8867029256,3,0⟩,
  ⟨1162218150297612,8867029256,1,0⟩,
  ⟨36028797018963970,8867029256,1,0⟩,
  ⟨36028797018963972,8867029256,5,0⟩,
  ⟨36028797018963974,8867029256,5,0⟩,
  ⟨36028797018963976,8867029256,1,0⟩,
  ⟨36028797052518404,8867029256,1,0⟩,
  ⟨36028797052518406,8867029256,5,0⟩,
  ⟨36028797052518408,8867029256,5,0⟩,
  ⟨36028797052518410,8867029256,1,0⟩,
  ⟨36028831378702340,8867029256,1,0⟩,
  ⟨36028831378702342,8867029256,4,0⟩,
  ⟨36028831378702344,8867029256,2,0⟩,
  ⟨36028831412256774,8867029256,1,0⟩,
  ⟨36028831412256776,8867029256,4,0⟩,
  ⟨36028831412256778,8867029256,2,0⟩,
  ⟨36029896530591748,8867029256,2,0⟩,
  ⟨36029896530591750,8867029256,9,0⟩,
  ⟨36029896530591752,8867029256,8,0⟩,
  ⟨36029896530591754,8867029256,1,0⟩,
  ⟨36029896564146182,8867029256,1,0⟩,
  ⟨36029896564146184,8867029256,4,0⟩,
  ⟨36029896564146186,8867029256,3,0⟩,
  ⟨36029930890330118,8867029256,2,0⟩,
  ⟨36029930890330120,8867029256,7,0⟩,
  ⟨36029930890330122,8867029256,3,0⟩,
  ⟨36029930923884552,8867029256,1,0⟩,
  ⟨36029930923884554,8867029256,3,0⟩,
  ⟨36029930923884556,8867029256,1,0⟩,
  ⟨36063981391052804,8867029256,2,0⟩,
  ⟨36063981391052806,8867029256,8,0⟩,
  ⟨36063981391052808,8867029256,4,0⟩,
  ⟨36063981424607238,8867029256,2,0⟩,
  ⟨36063981424607240,8867029256,8,0⟩,
  ⟨36063981424607242,8867029256,4,0⟩,
  ⟨36064015750791174,8867029256,1,0⟩,
  ⟨36064015750791176,8867029256,3,0⟩,
  ⟨36064015784345608,8867029256,1,0⟩,
  ⟨36064015784345610,8867029256,3,0⟩,
  ⟨36065080902680582,8867029256,4,0⟩,
  ⟨36065080902680584,8867029256,14,0⟩,
  ⟨36065080902680586,8867029256,6,0⟩,
  ⟨36065080936235016,8867029256,2,0⟩,
  ⟨36065080936235018,8867029256,6,0⟩,
  ⟨36065080936235020,8867029256,2,0⟩,
  ⟨36065115262418952,8867029256,2,0⟩,
  ⟨36065115262418954,8867029256,5,0⟩,
  ⟨36065115295973386,8867029256,1,0⟩,
  ⟨36065115295973388,8867029256,2,0⟩,
  ⟨37154696925806596,8867029256,1,0⟩,
  ⟨37154696925806598,8867029256,4,0⟩,
  ⟨37154696925806600,8867029256,3,0⟩,
  ⟨37154696959361030,8867029256,1,0⟩,
  ⟨37154696959361032,8867029256,4,0⟩,
  ⟨37154696959361034,8867029256,3,0⟩,
  ⟨37154731285544966,8867029256,1,0⟩,
  ⟨37154731285544968,8867029256,3,0⟩,
  ⟨37154731285544970,8867029256,1,0⟩,
  ⟨37154731319099400,8867029256,1,0⟩,
  ⟨37154731319099402,8867029256,3,0⟩,
  ⟨37154731319099404,8867029256,1,0⟩,
  ⟨37155796437434374,8867029256,1,0⟩,
  ⟨37155796437434376,8867029256,4,0⟩,
  ⟨37155796437434378,8867029256,3,0⟩,
  ⟨37155830797172744,8867029256,1,0⟩,
  ⟨37155830797172746,8867029256,3,0⟩,
  ⟨37155830797172748,8867029256,1,0⟩,
  ⟨37189881297895430,8867029256,2,0⟩,
  ⟨37189881297895432,8867029256,6,0⟩,
  ⟨37189881297895434,8867029256,2,0⟩,
  ⟨37189881331449864,8867029256,2,0⟩,
  ⟨37189881331449866,8867029256,6,0⟩,
  ⟨37189881331449868,8867029256,2,0⟩,
  ⟨37189915657633800,8867029256,1,0⟩,
  ⟨37189915657633802,8867029256,2,0⟩,
  ⟨37189915691188234,8867029256,1,0⟩,
  ⟨37189915691188236,8867029256,2,0⟩,
  ⟨37190980809523208,8867029256,2,0⟩,
  ⟨37190980809523210,8867029256,6,0⟩,
  ⟨37190980809523212,8867029256,2,0⟩,
  ⟨37191015169261578,8867029256,1,0⟩,
  ⟨37191015169261580,8867029256,2,0⟩,
  ⟨2305843009213693956,8867029256,1,0⟩,
  ⟨2305843009213693958,8867029256,4,0⟩,
  ⟨2305843009213693960,8867029256,3,0⟩,
  ⟨2305843009247248390,8867029256,1,0⟩,
  ⟨2305843009247248392,8867029256,4,0⟩,
  ⟨2305843009247248394,8867029256,3,0⟩,
  ⟨2305843043573432326,8867029256,1,0⟩,
  ⟨2305843043573432328,8867029256,3,0⟩,
  ⟨2305843043573432330,8867029256,1,0⟩,
  ⟨2305843043606986760,8867029256,1,0⟩,
  ⟨2305843043606986762,8867029256,3,0⟩,
  ⟨2305843043606986764,8867029256,1,0⟩,
  ⟨2305844108725321734,8867029256,1,0⟩,
  ⟨2305844108725321736,8867029256,4,0⟩,
  ⟨2305844108725321738,8867029256,3,0⟩,
  ⟨2305844143085060104,8867029256,1,0⟩,
  ⟨2305844143085060106,8867029256,3,0⟩,
  ⟨2305844143085060108,8867029256,1,0⟩,
  ⟨2305878193585782790,8867029256,2,0⟩,
  ⟨2305878193585782792,8867029256,6,0⟩,
  ⟨2305878193585782794,8867029256,2,0⟩,
  ⟨2305878193619337224,8867029256,2,0⟩,
  ⟨2305878193619337226,8867029256,6,0⟩,
  ⟨2305878193619337228,8867029256,2,0⟩,
  ⟨2305878227945521160,8867029256,1,0⟩,
  ⟨2305878227945521162,8867029256,2,0⟩,
  ⟨2305878227979075594,8867029256,1,0⟩,
  ⟨2305878227979075596,8867029256,2,0⟩,
  ⟨2305879293097410568,8867029256,2,0⟩,
  ⟨2305879293097410570,8867029256,6,0⟩,
  ⟨2305879293097410572,8867029256,2,0⟩,
  ⟨2305879327457148938,8867029256,1,0⟩,
  ⟨2305879327457148940,8867029256,2,0⟩,
  ⟨36893488147419103234,8867029256,1,0⟩,
  ⟨36893488147419103236,8867029256,5,0⟩,
  ⟨36893488147419103238,8867029256,5,0⟩,
  ⟨36893488147419103240,8867029256,1,0⟩,
  ⟨36893488147452657668,8867029256,1,0⟩,
  ⟨36893488147452657670,8867029256,5,0⟩,
  ⟨36893488147452657672,8867029256,5,0⟩,
  ⟨36893488147452657674,8867029256,1,0⟩,
  ⟨36893488181778841604,8867029256,1,0⟩,
  ⟨36893488181778841606,8867029256,4,0⟩,
  ⟨36893488181778841608,8867029256,2,0⟩,
  ⟨36893488181812396038,8867029256,1,0⟩,
  ⟨36893488181812396040,8867029256,4,0⟩,
  ⟨36893488181812396042,8867029256,2,0⟩,
  ⟨36893489246930731012,8867029256,2,0⟩,
  ⟨36893489246930731014,8867029256,9,0⟩,
  ⟨36893489246930731016,8867029256,8,0⟩,
  ⟨36893489246930731018,8867029256,1,0⟩,
  ⟨36893489246964285446,8867029256,1,0⟩,
  ⟨36893489246964285448,8867029256,4,0⟩,
  ⟨36893489246964285450,8867029256,3,0⟩,
  ⟨36893489281290469382,8867029256,2,0⟩,
  ⟨36893489281290469384,8867029256,7,0⟩,
  ⟨36893489281290469386,8867029256,3,0⟩,
  ⟨36893489281324023816,8867029256,1,0⟩,
  ⟨36893489281324023818,8867029256,3,0⟩,
  ⟨36893489281324023820,8867029256,1,0⟩,
  ⟨36893523331791192068,8867029256,1,0⟩,
  ⟨36893523331791192070,8867029256,4,0⟩,
  ⟨36893523331791192072,8867029256,2,0⟩,
  ⟨36893523331824746502,8867029256,1,0⟩,
  ⟨36893523331824746504,8867029256,4,0⟩,
  ⟨36893523331824746506,8867029256,2,0⟩,
  ⟨36893524431302819846,8867029256,2,0⟩,
  ⟨36893524431302819848,8867029256,7,0⟩,
  ⟨36893524431302819850,8867029256,3,0⟩,
  ⟨36893524431336374280,8867029256,1,0⟩,
  ⟨36893524431336374282,8867029256,3,0⟩,
  ⟨36893524431336374284,8867029256,1,0⟩,
  ⟨36894614047325945860,8867029256,1,0⟩,
  ⟨36894614047325945862,8867029256,4,0⟩,
  ⟨36894614047325945864,8867029256,3,0⟩,
  ⟨36894614047359500294,8867029256,1,0⟩,
  ⟨36894614047359500296,8867029256,4,0⟩,
  ⟨36894614047359500298,8867029256,3,0⟩,
  ⟨36894614081685684230,8867029256,1,0⟩,
  ⟨36894614081685684232,8867029256,3,0⟩,
  ⟨36894614081685684234,8867029256,1,0⟩,
  ⟨36894614081719238664,8867029256,1,0⟩,
  ⟨36894614081719238666,8867029256,3,0⟩,
  ⟨36894614081719238668,8867029256,1,0⟩,
  ⟨36894615146837573638,8867029256,1,0⟩,
  ⟨36894615146837573640,8867029256,4,0⟩,
  ⟨36894615146837573642,8867029256,3,0⟩,
  ⟨36894615181197312008,8867029256,1,0⟩,
  ⟨36894615181197312010,8867029256,3,0⟩,
  ⟨36894615181197312012,8867029256,1,0⟩,
  ⟨36894649231698034694,8867029256,1,0⟩,
  ⟨36894649231698034696,8867029256,3,0⟩,
  ⟨36894649231698034698,8867029256,1,0⟩,
  ⟨36894649231731589128,8867029256,1,0⟩,
  ⟨36894649231731589130,8867029256,3,0⟩,
  ⟨36894649231731589132,8867029256,1,0⟩,
  ⟨36894650331209662472,8867029256,1,0⟩,
  ⟨36894650331209662474,8867029256,3,0⟩,
  ⟨36894650331209662476,8867029256,1,0⟩,
  ⟨36929516944438067204,8867029256,1,0⟩,
  ⟨36929516944438067206,8867029256,4,0⟩,
  ⟨36929516944438067208,8867029256,2,0⟩,
  ⟨36929516944471621638,8867029256,1,0⟩,
  ⟨36929516944471621640,8867029256,4,0⟩,
  ⟨36929516944471621642,8867029256,2,0⟩,
  ⟨36929516978797805574,8867029256,1,0⟩,
  ⟨36929516978797805576,8867029256,3,0⟩,
  ⟨36929516978831360008,8867029256,1,0⟩,
  ⟨36929516978831360010,8867029256,3,0⟩,
  ⟨36929518043949694982,8867029256,2,0⟩,
  ⟨36929518043949694984,8867029256,7,0⟩,
  ⟨36929518043949694986,8867029256,3,0⟩,
  ⟨36929518043983249416,8867029256,1,0⟩,
  ⟨36929518043983249418,8867029256,3,0⟩,
  ⟨36929518043983249420,8867029256,1,0⟩,
  ⟨36929518078309433352,8867029256,2,0⟩,
  ⟨36929518078309433354,8867029256,5,0⟩,
  ⟨36929518078342987786,8867029256,1,0⟩,
  ⟨36929518078342987788,8867029256,2,0⟩,
  ⟨36929552128810156038,8867029256,1,0⟩,
  ⟨36929552128810156040,8867029256,3,0⟩,
  ⟨36929552128843710472,8867029256,1,0⟩,
  ⟨36929552128843710474,8867029256,3,0⟩,
  ⟨36929553228321783816,8867029256,2,0⟩,
  ⟨36929553228321783818,8867029256,5,0⟩,
  ⟨36929553228355338250,8867029256,1,0⟩,
  ⟨36929553228355338252,8867029256,2,0⟩,
  ⟨36930642844344909830,8867029256,1,0⟩,
  ⟨36930642844344909832,8867029256,3,0⟩,
  ⟨36930642844344909834,8867029256,1,0⟩,
  ⟨36930642844378464264,8867029256,1,0⟩,
  ⟨36930642844378464266,8867029256,3,0⟩,
  ⟨36930642844378464268,8867029256,1,0⟩,
  ⟨36930642878704648200,8867029256,1,0⟩,
  ⟨36930642878704648202,8867029256,2,0⟩,
  ⟨36930642878738202634,8867029256,1,0⟩,
  ⟨36930642878738202636,8867029256,2,0⟩,
  ⟨36930643943856537608,8867029256,1,0⟩,
  ⟨36930643943856537610,8867029256,3,0⟩,
  ⟨36930643943856537612,8867029256,1,0⟩,
  ⟨36930643978216275978,8867029256,1,0⟩,
  ⟨36930643978216275980,8867029256,2,0⟩,
  ⟨36930678028716998664,8867029256,1,0⟩,
  ⟨36930678028716998666,8867029256,2,0⟩,
  ⟨36930678028750553098,8867029256,1,0⟩,
  ⟨36930678028750553100,8867029256,2,0⟩,
  ⟨36930679128228626442,8867029256,1,0⟩,
  ⟨36930679128228626444,8867029256,2,0⟩,
  ⟨39199331156632797190,8867029256,1,0⟩,
  ⟨39199331156632797192,8867029256,3,0⟩,
  ⟨39199331156632797194,8867029256,1,0⟩,
  ⟨39199331156666351624,8867029256,1,0⟩,
  ⟨39199331156666351626,8867029256,3,0⟩,
  ⟨39199331156666351628,8867029256,1,0⟩,
  ⟨39199331190992535560,8867029256,1,0⟩,
  ⟨39199331190992535562,8867029256,2,0⟩,
  ⟨39199331191026089994,8867029256,1,0⟩,
  ⟨39199331191026089996,8867029256,2,0⟩,
  ⟨39199332256144424968,8867029256,1,0⟩,
  ⟨39199332256144424970,8867029256,3,0⟩,
  ⟨39199332256144424972,8867029256,1,0⟩,
  ⟨39199332290504163338,8867029256,1,0⟩,
  ⟨39199332290504163340,8867029256,2,0⟩,
  ⟨39199366341004886024,8867029256,1,0⟩,
  ⟨39199366341004886026,8867029256,2,0⟩,
  ⟨39199366341038440458,8867029256,1,0⟩,
  ⟨39199366341038440460,8867029256,2,0⟩,
  ⟨39199367440516513802,8867029256,1,0⟩,
  ⟨39199367440516513804,8867029256,2,0⟩,
  ⟨1180591620717411303426,8867029256,1,0⟩,
  ⟨1180591620717411303428,8867029256,5,0⟩,
  ⟨1180591620717411303430,8867029256,5,0⟩,
  ⟨1180591620717411303432,8867029256,1,0⟩,
  ⟨1180591620717444857860,8867029256,1,0⟩,
  ⟨1180591620717444857862,8867029256,5,0⟩,
  ⟨1180591620717444857864,8867029256,5,0⟩,
  ⟨1180591620717444857866,8867029256,1,0⟩,
  ⟨1180591620751771041796,8867029256,1,0⟩,
  ⟨1180591620751771041798,8867029256,4,0⟩,
  ⟨1180591620751771041800,8867029256,2,0⟩,
  ⟨1180591620751804596230,8867029256,1,0⟩,
  ⟨1180591620751804596232,8867029256,4,0⟩,
  ⟨1180591620751804596234,8867029256,2,0⟩,
  ⟨1180591621816922931204,8867029256,2,0⟩,
  ⟨1180591621816922931206,8867029256,9,0⟩,
  ⟨1180591621816922931208,8867029256,8,0⟩,
  ⟨1180591621816922931210,8867029256,1,0⟩,
  ⟨1180591621816956485638,8867029256,1,0⟩,
  ⟨1180591621816956485640,8867029256,4,0⟩,
  ⟨1180591621816956485642,8867029256,3,0⟩,
  ⟨1180591621851282669574,8867029256,2,0⟩,
  ⟨1180591621851282669576,8867029256,7,0⟩,
  ⟨1180591621851282669578,8867029256,3,0⟩,
  ⟨1180591621851316224008,8867029256,1,0⟩,
  ⟨1180591621851316224010,8867029256,3,0⟩,
  ⟨1180591621851316224012,8867029256,1,0⟩,
  ⟨1180591655901783392260,8867029256,2,0⟩,
  ⟨1180591655901783392262,8867029256,8,0⟩,
  ⟨1180591655901783392264,8867029256,4,0⟩,
  ⟨1180591655901816946694,8867029256,2,0⟩,
  ⟨1180591655901816946696,8867029256,8,0⟩,
  ⟨1180591655901816946698,8867029256,4,0⟩,
  ⟨1180591655936143130630,8867029256,1,0⟩,
  ⟨1180591655936143130632,8867029256,3,0⟩,
  ⟨1180591655936176685064,8867029256,1,0⟩,
  ⟨1180591655936176685066,8867029256,3,0⟩,
  ⟨1180591657001295020038,8867029256,4,0⟩,
  ⟨1180591657001295020040,8867029256,14,0⟩,
  ⟨1180591657001295020042,8867029256,6,0⟩,
  ⟨1180591657001328574472,8867029256,2,0⟩,
  ⟨1180591657001328574474,8867029256,6,0⟩,
  ⟨1180591657001328574476,8867029256,2,0⟩,
  ⟨1180591657035654758408,8867029256,2,0⟩,
  ⟨1180591657035654758410,8867029256,5,0⟩,
  ⟨1180591657035688312842,8867029256,1,0⟩,
  ⟨1180591657035688312844,8867029256,2,0⟩,
  ⟨1180592746617318146052,8867029256,1,0⟩,
  ⟨1180592746617318146054,8867029256,4,0⟩,
  ⟨1180592746617318146056,8867029256,3,0⟩,
  ⟨1180592746617351700486,8867029256,1,0⟩,
  ⟨1180592746617351700488,8867029256,4,0⟩,
  ⟨1180592746617351700490,8867029256,3,0⟩,
  ⟨1180592746651677884422,8867029256,1,0⟩,
  ⟨1180592746651677884424,8867029256,3,0⟩,
  ⟨1180592746651677884426,8867029256,1,0⟩,
  ⟨1180592746651711438856,8867029256,1,0⟩,
  ⟨1180592746651711438858,8867029256,3,0⟩,
  ⟨1180592746651711438860,8867029256,1,0⟩,
  ⟨1180592747716829773830,8867029256,1,0⟩,
  ⟨1180592747716829773832,8867029256,4,0⟩,
  ⟨1180592747716829773834,8867029256,3,0⟩,
  ⟨1180592747751189512200,8867029256,1,0⟩,
  ⟨1180592747751189512202,8867029256,3,0⟩,
  ⟨1180592747751189512204,8867029256,1,0⟩,
  ⟨1180592781801690234886,8867029256,2,0⟩,
  ⟨1180592781801690234888,8867029256,6,0⟩,
  ⟨1180592781801690234890,8867029256,2,0⟩,
  ⟨1180592781801723789320,8867029256,2,0⟩,
  ⟨1180592781801723789322,8867029256,6,0⟩,
  ⟨1180592781801723789324,8867029256,2,0⟩,
  ⟨1180592781836049973256,8867029256,1,0⟩,
  ⟨1180592781836049973258,8867029256,2,0⟩,
  ⟨1180592781836083527690,8867029256,1,0⟩,
  ⟨1180592781836083527692,8867029256,2,0⟩,
  ⟨1180592782901201862664,8867029256,2,0⟩,
  ⟨1180592782901201862666,8867029256,6,0⟩,
  ⟨1180592782901201862668,8867029256,2,0⟩,
  ⟨1180592782935561601034,8867029256,1,0⟩,
  ⟨1180592782935561601036,8867029256,2,0⟩,
  ⟨1217485108864830406660,8867029256,1,0⟩,
  ⟨1217485108864830406662,8867029256,4,0⟩,
  ⟨1217485108864830406664,8867029256,2,0⟩,
  ⟨1217485108864863961094,8867029256,1,0⟩,
  ⟨1217485108864863961096,8867029256,4,0⟩,
  ⟨1217485108864863961098,8867029256,2,0⟩,
  ⟨1217485108899190145030,8867029256,1,0⟩,
  ⟨1217485108899190145032,8867029256,3,0⟩,
  ⟨1217485108899223699464,8867029256,1,0⟩,
  ⟨1217485108899223699466,8867029256,3,0⟩,
  ⟨1217485109964342034438,8867029256,2,0⟩,
  ⟨1217485109964342034440,8867029256,7,0⟩,
  ⟨1217485109964342034442,8867029256,3,0⟩,
  ⟨1217485109964375588872,8867029256,1,0⟩,
  ⟨1217485109964375588874,8867029256,3,0⟩,
  ⟨1217485109964375588876,8867029256,1,0⟩,
  ⟨1217485109998701772808,8867029256,2,0⟩,
  ⟨1217485109998701772810,8867029256,5,0⟩,
  ⟨1217485109998735327242,8867029256,1,0⟩,
  ⟨1217485109998735327244,8867029256,2,0⟩,
  ⟨1217485144049202495494,8867029256,1,0⟩,
  ⟨1217485144049202495496,8867029256,3,0⟩,
  ⟨1217485144049236049928,8867029256,1,0⟩,
  ⟨1217485144049236049930,8867029256,3,0⟩,
  ⟨1217485145148714123272,8867029256,2,0⟩,
  ⟨1217485145148714123274,8867029256,5,0⟩,
  ⟨1217485145148747677706,8867029256,1,0⟩,
  ⟨1217485145148747677708,8867029256,2,0⟩,
  ⟨1217486234764737249286,8867029256,1,0⟩,
  ⟨1217486234764737249288,8867029256,3,0⟩,
  ⟨1217486234764737249290,8867029256,1,0⟩,
  ⟨1217486234764770803720,8867029256,1,0⟩,
  ⟨1217486234764770803722,8867029256,3,0⟩,
  ⟨1217486234764770803724,8867029256,1,0⟩,
  ⟨1217486234799096987656,8867029256,1,0⟩,
  ⟨1217486234799096987658,8867029256,2,0⟩,
  ⟨1217486234799130542090,8867029256,1,0⟩,
  ⟨1217486234799130542092,8867029256,2,0⟩,
  ⟨1217486235864248877064,8867029256,1,0⟩,
  ⟨1217486235864248877066,8867029256,3,0⟩,
  ⟨1217486235864248877068,8867029256,1,0⟩,
  ⟨1217486235898608615434,8867029256,1,0⟩,
  ⟨1217486235898608615436,8867029256,2,0⟩,
  ⟨1217486269949109338120,8867029256,1,0⟩,
  ⟨1217486269949109338122,8867029256,2,0⟩,
  ⟨1217486269949142892554,8867029256,1,0⟩,
  ⟨1217486269949142892556,8867029256,2,0⟩,
  ⟨1217486271048620965898,8867029256,1,0⟩,
  ⟨1217486271048620965900,8867029256,2,0⟩,
  ⟨75557863725914323419140,8867029256,(-1),0⟩,
  ⟨75557863725914323419142,8867029256,(-4),0⟩,
  ⟨75557863725914323419144,8867029256,(-2),0⟩,
  ⟨75557863725914356973574,8867029256,(-1),0⟩,
  ⟨75557863725914356973576,8867029256,(-4),0⟩,
  ⟨75557863725914356973578,8867029256,(-2),0⟩,
  ⟨75557863725948683157510,8867029256,(-1),0⟩,
  ⟨75557863725948683157512,8867029256,(-3),0⟩,
  ⟨75557863725948716711944,8867029256,(-1),0⟩,
  ⟨75557863725948716711946,8867029256,(-3),0⟩,
  ⟨75557863727013835046918,8867029256,(-2),0⟩,
  ⟨75557863727013835046920,8867029256,(-7),0⟩,
  ⟨75557863727013835046922,8867029256,(-3),0⟩,
  ⟨75557863727013868601352,8867029256,(-1),0⟩,
  ⟨75557863727013868601354,8867029256,(-3),0⟩,
  ⟨75557863727013868601356,8867029256,(-1),0⟩,
  ⟨75557863727048194785288,8867029256,(-2),0⟩,
  ⟨75557863727048194785290,8867029256,(-5),0⟩,
  ⟨75557863727048228339722,8867029256,(-1),0⟩,
  ⟨75557863727048228339724,8867029256,(-2),0⟩,
  ⟨75557863761098695507974,8867029256,(-1),0⟩,
  ⟨75557863761098695507976,8867029256,(-3),0⟩,
  ⟨75557863761098729062408,8867029256,(-1),0⟩,
  ⟨75557863761098729062410,8867029256,(-3),0⟩,
  ⟨75557863762198207135752,8867029256,(-2),0⟩,
  ⟨75557863762198207135754,8867029256,(-5),0⟩,
  ⟨75557863762198240690186,8867029256,(-1),0⟩,
  ⟨75557863762198240690188,8867029256,(-2),0⟩,
  ⟨75557864851814230261766,8867029256,(-1),0⟩,
  ⟨75557864851814230261768,8867029256,(-3),0⟩,
  ⟨75557864851814230261770,8867029256,(-1),0⟩,
  ⟨75557864851814263816200,8867029256,(-1),0⟩,
  ⟨75557864851814263816202,8867029256,(-3),0⟩,
  ⟨75557864851814263816204,8867029256,(-1),0⟩,
  ⟨75557864851848590000136,8867029256,(-1),0⟩,
  ⟨75557864851848590000138,8867029256,(-2),0⟩,
  ⟨75557864851848623554570,8867029256,(-1),0⟩,
  ⟨75557864851848623554572,8867029256,(-2),0⟩,
  ⟨75557864852913741889544,8867029256,(-1),0⟩,
  ⟨75557864852913741889546,8867029256,(-3),0⟩,
  ⟨75557864852913741889548,8867029256,(-1),0⟩,
  ⟨75557864852948101627914,8867029256,(-1),0⟩,
  ⟨75557864852948101627916,8867029256,(-2),0⟩,
  ⟨75557864886998602350600,8867029256,(-1),0⟩,
  ⟨75557864886998602350602,8867029256,(-2),0⟩,
  ⟨75557864886998635905034,8867029256,(-1),0⟩,
  ⟨75557864886998635905036,8867029256,(-2),0⟩,
  ⟨75557864888098113978378,8867029256,(-1),0⟩,
  ⟨75557864888098113978380,8867029256,(-2),0⟩,
  ⟨35184372088838,8868077832,1,0⟩,
  ⟨35184405643272,8868077832,1,0⟩,
  ⟨36283883716616,8868077832,2,0⟩,
  ⟨36283917271050,8868077832,1,0⟩,
  ⟨1161084278931464,8868077832,1,0⟩,
  ⟨1161084312485898,8868077832,1,0⟩,
  ⟨1162183790559242,8868077832,1,0⟩,
  ⟨36063981391052808,8868077832,1,0⟩,
  ⟨36063981424607242,8868077832,1,0⟩,
  ⟨36065080902680586,8868077832,2,0⟩,
  ⟨36065080936235020,8868077832,1,0⟩,
  ⟨37189881297895434,8868077832,1,0⟩,
  ⟨37189881331449868,8868077832,1,0⟩,
  ⟨37190980809523212,8868077832,1,0⟩,
  ⟨2305878193585782794,8868077832,1,0⟩,
  ⟨2305878193619337228,8868077832,1,0⟩,
  ⟨2305879293097410572,8868077832,1,0⟩,
  ⟨1180591655901783392264,8868077832,1,0⟩,
  ⟨1180591655901816946698,8868077832,1,0⟩,
  ⟨1180591657001295020042,8868077832,2,0⟩,
  ⟨1180591657001328574476,8868077832,1,0⟩,
  ⟨1180592781801690234890,8868077832,1,0⟩,
  ⟨1180592781801723789324,8868077832,1,0⟩,
  ⟨1180592782901201862668,8868077832,1,0⟩,
  ⟨1152956688978935817,8899535112,1,0⟩,
  ⟨1152956689012490251,8899535112,1,0⟩,
  ⟨1152957788490563595,8899535112,1,0⟩,
  ⟨1152921504606846981,8900583688,1,0⟩,
  ⟨1152921504606846983,8900583688,1,0⟩,
  ⟨1152921504640401415,8900583688,1,0⟩,
  ⟨1152921504640401417,8900583688,1,0⟩,
  ⟨1152921538966585351,8900583688,1,0⟩,
  ⟨1152921539000139785,8900583688,1,0⟩,
  ⟨1152922604118474759,8900583688,1,0⟩,
  ⟨1152922604118474761,8900583688,1,0⟩,
  ⟨1152922638478213129,8900583688,1,0⟩,
  ⟨1152956688978935815,8900583688,2,0⟩,
  ⟨1152956688978935817,8900583688,1,0⟩,
  ⟨1152956689012490249,8900583688,2,0⟩,
  ⟨1152956689012490251,8900583688,1,0⟩,
  ⟨1152956723338674185,8900583688,1,0⟩,
  ⟨1152956723372228619,8900583688,1,0⟩,
  ⟨1152957788490563593,8900583688,2,0⟩,
  ⟨1152957788490563595,8900583688,1,0⟩,
  ⟨1152957822850301963,8900583688,1,0⟩,
  ⟨38046409652025950215,8900583688,1,0⟩,
  ⟨38046409652025950217,8900583688,1,0⟩,
  ⟨38046409652059504649,8900583688,1,0⟩,
  ⟨38046409652059504651,8900583688,1,0⟩,
  ⟨38046409686385688585,8900583688,1,0⟩,
  ⟨38046409686419243019,8900583688,1,0⟩,
  ⟨38046410751537577993,8900583688,1,0⟩,
  ⟨38046410751537577995,8900583688,1,0⟩,
  ⟨38046410785897316363,8900583688,1,0⟩,
  ⟨38046444836398039049,8900583688,1,0⟩,
  ⟨38046444836431593483,8900583688,1,0⟩,
  ⟨38046445935909666827,8900583688,1,0⟩,
  ⟨37780084784461768556551,9907216648,1,0⟩,
  ⟨37780084784461768556553,9907216648,1,0⟩,
  ⟨37780084784461802110985,9907216648,1,0⟩,
  ⟨37780084784461802110987,9907216648,1,0⟩,
  ⟨37780084784496128294921,9907216648,1,0⟩,
  ⟨37780084784496161849355,9907216648,1,0⟩,
  ⟨37780084785561280184329,9907216648,1,0⟩,
  ⟨37780084785561280184331,9907216648,1,0⟩,
  ⟨37780084785595639922699,9907216648,1,0⟩,
  ⟨37780084819646140645385,9907216648,1,0⟩,
  ⟨37780084819646174199819,9907216648,1,0⟩,
  ⟨37780084820745652273163,9907216648,1,0⟩,
  ⟨37780084819646140645385,9908265224,(-1),0⟩,
  ⟨37780084819646174199819,9908265224,(-1),0⟩,
  ⟨37780084820745652273163,9908265224,(-1),0⟩,
  ⟨37778931862957161709572,9940771080,1,0⟩,
  ⟨37778931862957161709574,9940771080,3,0⟩,
  ⟨37778931862957161709576,9940771080,1,0⟩,
  ⟨37778931862957195264006,9940771080,1,0⟩,
  ⟨37778931862957195264008,9940771080,3,0⟩,
  ⟨37778931862957195264010,9940771080,1,0⟩,
  ⟨37778931862991521447942,9940771080,1,0⟩,
  ⟨37778931862991521447944,9940771080,2,0⟩,
  ⟨37778931862991555002376,9940771080,1,0⟩,
  ⟨37778931862991555002378,9940771080,2,0⟩,
  ⟨37778931864056673337350,9940771080,2,0⟩,
  ⟨37778931864056673337352,9940771080,5,0⟩,
  ⟨37778931864056673337354,9940771080,1,0⟩,
  ⟨37778931864056706891784,9940771080,1,0⟩,
  ⟨37778931864056706891786,9940771080,2,0⟩,
  ⟨37778931864091033075720,9940771080,2,0⟩,
  ⟨37778931864091033075722,9940771080,3,0⟩,
  ⟨37778931864091066630154,9940771080,1,0⟩,
  ⟨37778931864091066630156,9940771080,1,0⟩,
  ⟨37778931898141533798406,9940771080,1,0⟩,
  ⟨37778931898141533798408,9940771080,2,0⟩,
  ⟨37778931898141567352840,9940771080,1,0⟩,
  ⟨37778931898141567352842,9940771080,2,0⟩,
  ⟨37778931899241045426184,9940771080,2,0⟩,
  ⟨37778931899241045426186,9940771080,3,0⟩,
  ⟨37778931899241078980618,9940771080,1,0⟩,
  ⟨37778931899241078980620,9940771080,1,0⟩,
  ⟨37778932988857068552198,9940771080,1,0⟩,
  ⟨37778932988857068552200,9940771080,2,0⟩,
  ⟨37778932988857102106632,9940771080,1,0⟩,
  ⟨37778932988857102106634,9940771080,2,0⟩,
  ⟨37778932988891428290568,9940771080,1,0⟩,
  ⟨37778932988891428290570,9940771080,1,0⟩,
  ⟨37778932988891461845002,9940771080,1,0⟩,
  ⟨37778932988891461845004,9940771080,1,0⟩,
  ⟨37778932989956580179976,9940771080,1,0⟩,
  ⟨37778932989956580179978,9940771080,2,0⟩,
  ⟨37778932989990939918346,9940771080,1,0⟩,
  ⟨37778932989990939918348,9940771080,1,0⟩,
  ⟨37778933024041440641032,9940771080,1,0⟩,
  ⟨37778933024041440641034,9940771080,1,0⟩,
  ⟨37778933024041474195466,9940771080,1,0⟩,
  ⟨37778933024041474195468,9940771080,1,0⟩,
  ⟨37778933025140952268810,9940771080,1,0⟩,
  ⟨37778933025140952268812,9940771080,1,0⟩,
  ⟨37778931898141533798408,9941819656,1,0⟩,
  ⟨37778931898141567352842,9941819656,1,0⟩,
  ⟨37778931899241045426186,9941819656,2,0⟩,
  ⟨37778931899241078980620,9941819656,1,0⟩,
  ⟨37778933024041440641034,9941819656,1,0⟩,
  ⟨37778933024041474195468,9941819656,1,0⟩,
  ⟨37778933025140952268812,9941819656,1,0⟩],[0, 0, 0, 24, 0, 23, 0, 0],false⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathBFirstSlackPureMemoNode30 : PureFullMemoNode := ⟨[0, 2, 3, 4, 7, 8, 9, 10, 11],[0, 2, 3, 4, 7, 8, 9, 10, 11],[⟨37778931898141533798408,8900617513,1,0⟩,
  ⟨37778931898141533798410,8900617513,1,0⟩,
  ⟨37778931898141567352842,8900617513,1,0⟩,
  ⟨37778931899241045426186,8900617513,2,0⟩,
  ⟨37778931899241045426188,8900617513,1,0⟩,
  ⟨37778931899241078980620,8900617513,1,0⟩,
  ⟨37778933024041440641034,8900617513,1,0⟩,
  ⟨37778933024041440641036,8900617513,1,0⟩,
  ⟨37778933024041474195468,8900617513,1,0⟩,
  ⟨37778933025140952268812,8900617513,1,0⟩,
  ⟨37778931899241045426188,8900650281,1,0⟩,
  ⟨37778931864056673337354,8901633321,1,0⟩,
  ⟨37778931864091033075724,8901633321,1,0⟩,
  ⟨37778931899241045426188,8901633321,1,0⟩,
  ⟨37778931862957161709572,8901666089,1,0⟩,
  ⟨37778931862957161709574,8901666089,5,0⟩,
  ⟨37778931862957161709576,8901666089,5,0⟩,
  ⟨37778931862957161709578,8901666089,1,0⟩,
  ⟨37778931862957195264006,8901666089,1,0⟩,
  ⟨37778931862957195264008,8901666089,4,0⟩,
  ⟨37778931862957195264010,8901666089,2,0⟩,
  ⟨37778931862991521447942,8901666089,1,0⟩,
  ⟨37778931862991521447944,8901666089,4,0⟩,
  ⟨37778931862991521447946,8901666089,3,0⟩,
  ⟨37778931862991555002376,8901666089,1,0⟩,
  ⟨37778931862991555002378,8901666089,3,0⟩,
  ⟨37778931862991555002380,8901666089,1,0⟩,
  ⟨37778931864056673337350,8901666089,2,0⟩,
  ⟨37778931864056673337352,8901666089,8,0⟩,
  ⟨37778931864056673337354,8901666089,4,0⟩,
  ⟨37778931864056706891784,8901666089,1,0⟩,
  ⟨37778931864056706891786,8901666089,3,0⟩,
  ⟨37778931864091033075720,8901666089,2,0⟩,
  ⟨37778931864091033075722,8901666089,6,0⟩,
  ⟨37778931864091033075724,8901666089,2,0⟩,
  ⟨37778931864091066630154,8901666089,1,0⟩,
  ⟨37778931864091066630156,8901666089,2,0⟩,
  ⟨37778931898141533798406,8901666089,1,0⟩,
  ⟨37778931898141533798408,8901666089,4,0⟩,
  ⟨37778931898141533798410,8901666089,3,0⟩,
  ⟨37778931898141567352840,8901666089,1,0⟩,
  ⟨37778931898141567352842,8901666089,3,0⟩,
  ⟨37778931898141567352844,8901666089,1,0⟩,
  ⟨37778931899241045426184,8901666089,2,0⟩,
  ⟨37778931899241045426186,8901666089,6,0⟩,
  ⟨37778931899241045426188,8901666089,2,0⟩,
  ⟨37778931899241078980618,8901666089,1,0⟩,
  ⟨37778931899241078980620,8901666089,2,0⟩,
  ⟨37778932988857068552198,8901666089,1,0⟩,
  ⟨37778932988857068552200,8901666089,4,0⟩,
  ⟨37778932988857068552202,8901666089,2,0⟩,
  ⟨37778932988857102106632,8901666089,1,0⟩,
  ⟨37778932988857102106634,8901666089,3,0⟩,
  ⟨37778932988891428290568,8901666089,1,0⟩,
  ⟨37778932988891428290570,8901666089,3,0⟩,
  ⟨37778932988891428290572,8901666089,1,0⟩,
  ⟨37778932988891461845002,8901666089,1,0⟩,
  ⟨37778932988891461845004,8901666089,2,0⟩,
  ⟨37778932989956580179976,8901666089,1,0⟩,
  ⟨37778932989956580179978,8901666089,3,0⟩,
  ⟨37778932989990939918346,8901666089,1,0⟩,
  ⟨37778932989990939918348,8901666089,2,0⟩,
  ⟨37778933024041440641032,8901666089,1,0⟩,
  ⟨37778933024041440641034,8901666089,3,0⟩,
  ⟨37778933024041440641036,8901666089,1,0⟩,
  ⟨37778933024041474195466,8901666089,1,0⟩,
  ⟨37778933024041474195468,8901666089,2,0⟩,
  ⟨37778933025140952268810,8901666089,1,0⟩,
  ⟨37778933025140952268812,8901666089,2,0⟩,
  ⟨37778931864056673337354,8901698857,1,0⟩,
  ⟨37778931864091033075724,8901698857,1,0⟩,
  ⟨37778931899241045426188,8901698857,1,0⟩,
  ⟨37780084819646140645385,8934171945,(-1),0⟩,
  ⟨37780084819646140645387,8934171945,(-1),0⟩,
  ⟨37780084819646174199819,8934171945,(-1),0⟩,
  ⟨37780084820745652273163,8934171945,(-1),0⟩,
  ⟨37780084820745652273163,8934204713,1,0⟩,
  ⟨37780084820745652273165,8934204713,1,0⟩,
  ⟨37780084784461768556551,8935220521,1,0⟩,
  ⟨37780084784461768556553,8935220521,3,0⟩,
  ⟨37780084784461768556555,8935220521,1,0⟩,
  ⟨37780084784461802110985,8935220521,1,0⟩,
  ⟨37780084784461802110987,8935220521,2,0⟩,
  ⟨37780084784496128294921,8935220521,1,0⟩,
  ⟨37780084784496128294923,8935220521,2,0⟩,
  ⟨37780084784496161849355,8935220521,1,0⟩,
  ⟨37780084784496161849357,8935220521,1,0⟩,
  ⟨37780084785561280184329,8935220521,1,0⟩,
  ⟨37780084785561280184331,8935220521,2,0⟩,
  ⟨37780084785595639922699,8935220521,1,0⟩,
  ⟨37780084785595639922701,8935220521,1,0⟩,
  ⟨37780084819646140645385,8935220521,1,0⟩,
  ⟨37780084819646140645387,8935220521,2,0⟩,
  ⟨37780084819646174199819,8935220521,1,0⟩,
  ⟨37780084819646174199821,8935220521,1,0⟩,
  ⟨37780084820745652273163,8935220521,1,0⟩,
  ⟨37780084820745652273165,8935220521,1,0⟩,
  ⟨37780084785561280184331,8935253289,1,0⟩,
  ⟨37780084785595639922701,8935253289,1,0⟩,
  ⟨37780084820745652273165,8935253289,1,0⟩,
  ⟨1152922604118474761,9941820713,1,0⟩,
  ⟨1152922638478213131,9941820713,1,0⟩,
  ⟨1152957788490563595,9941820713,2,0⟩,
  ⟨1152957822850301965,9941820713,1,0⟩,
  ⟨38046410751537577995,9941820713,1,0⟩,
  ⟨38046410785897316365,9941820713,1,0⟩,
  ⟨38046445935909666829,9941820713,1,0⟩,
  ⟨1152921504606846981,9941853481,1,0⟩,
  ⟨1152921504606846983,9941853481,3,0⟩,
  ⟨1152921504606846985,9941853481,1,0⟩,
  ⟨1152921504640401415,9941853481,1,0⟩,
  ⟨1152921504640401417,9941853481,2,0⟩,
  ⟨1152921538966585351,9941853481,1,0⟩,
  ⟨1152921538966585353,9941853481,2,0⟩,
  ⟨1152921539000139785,9941853481,1,0⟩,
  ⟨1152921539000139787,9941853481,1,0⟩,
  ⟨1152922604118474759,9941853481,1,0⟩,
  ⟨1152922604118474761,9941853481,2,0⟩,
  ⟨1152922638478213129,9941853481,1,0⟩,
  ⟨1152922638478213131,9941853481,1,0⟩,
  ⟨1152956688978935815,9941853481,2,0⟩,
  ⟨1152956688978935817,9941853481,5,0⟩,
  ⟨1152956688978935819,9941853481,1,0⟩,
  ⟨1152956689012490249,9941853481,2,0⟩,
  ⟨1152956689012490251,9941853481,3,0⟩,
  ⟨1152956723338674185,9941853481,1,0⟩,
  ⟨1152956723338674187,9941853481,2,0⟩,
  ⟨1152956723372228619,9941853481,1,0⟩,
  ⟨1152956723372228621,9941853481,1,0⟩,
  ⟨1152957788490563593,9941853481,2,0⟩,
  ⟨1152957788490563595,9941853481,3,0⟩,
  ⟨1152957822850301963,9941853481,1,0⟩,
  ⟨1152957822850301965,9941853481,1,0⟩,
  ⟨38046409652025950215,9941853481,1,0⟩,
  ⟨38046409652025950217,9941853481,3,0⟩,
  ⟨38046409652025950219,9941853481,1,0⟩,
  ⟨38046409652059504649,9941853481,1,0⟩,
  ⟨38046409652059504651,9941853481,2,0⟩,
  ⟨38046409686385688585,9941853481,1,0⟩,
  ⟨38046409686385688587,9941853481,2,0⟩,
  ⟨38046409686419243019,9941853481,1,0⟩,
  ⟨38046409686419243021,9941853481,1,0⟩,
  ⟨38046410751537577993,9941853481,1,0⟩,
  ⟨38046410751537577995,9941853481,2,0⟩,
  ⟨38046410785897316363,9941853481,1,0⟩,
  ⟨38046410785897316365,9941853481,1,0⟩,
  ⟨38046444836398039049,9941853481,1,0⟩,
  ⟨38046444836398039051,9941853481,2,0⟩,
  ⟨38046444836431593483,9941853481,1,0⟩,
  ⟨38046444836431593485,9941853481,1,0⟩,
  ⟨38046445935909666827,9941853481,1,0⟩,
  ⟨38046445935909666829,9941853481,1,0⟩,
  ⟨1152957788490563595,9942869289,(-1),0⟩,
  ⟨1152956688978935817,9942902057,1,0⟩,
  ⟨1152956688978935819,9942902057,1,0⟩,
  ⟨1152956689012490251,9942902057,1,0⟩,
  ⟨1152957788490563595,9942902057,1,0⟩,
  ⟨35184372088838,9974359337,1,0⟩,
  ⟨35184372088840,9974359337,1,0⟩,
  ⟨35184405643272,9974359337,1,0⟩,
  ⟨36283883716616,9974359337,2,0⟩,
  ⟨36283883716618,9974359337,1,0⟩,
  ⟨36283917271050,9974359337,1,0⟩,
  ⟨1161084278931464,9974359337,1,0⟩,
  ⟨1161084278931466,9974359337,1,0⟩,
  ⟨1161084312485898,9974359337,1,0⟩,
  ⟨1162183790559242,9974359337,1,0⟩,
  ⟨36063981391052808,9974359337,1,0⟩,
  ⟨36063981391052810,9974359337,1,0⟩,
  ⟨36063981424607242,9974359337,1,0⟩,
  ⟨36065080902680586,9974359337,2,0⟩,
  ⟨36065080902680588,9974359337,1,0⟩,
  ⟨36065080936235020,9974359337,1,0⟩,
  ⟨37189881297895434,9974359337,1,0⟩,
  ⟨37189881297895436,9974359337,1,0⟩,
  ⟨37189881331449868,9974359337,1,0⟩,
  ⟨37190980809523212,9974359337,1,0⟩,
  ⟨2305878193585782794,9974359337,1,0⟩,
  ⟨2305878193585782796,9974359337,1,0⟩,
  ⟨2305878193619337228,9974359337,1,0⟩,
  ⟨2305879293097410572,9974359337,1,0⟩,
  ⟨1180591655901783392264,9974359337,1,0⟩,
  ⟨1180591655901783392266,9974359337,1,0⟩,
  ⟨1180591655901816946698,9974359337,1,0⟩,
  ⟨1180591657001295020042,9974359337,2,0⟩,
  ⟨1180591657001295020044,9974359337,1,0⟩,
  ⟨1180591657001328574476,9974359337,1,0⟩,
  ⟨1180592781801690234890,9974359337,1,0⟩,
  ⟨1180592781801690234892,9974359337,1,0⟩,
  ⟨1180592781801723789324,9974359337,1,0⟩,
  ⟨1180592782901201862668,9974359337,1,0⟩,
  ⟨36283883716618,9974392105,1,0⟩,
  ⟨36065080902680588,9974392105,1,0⟩,
  ⟨1180591657001295020044,9974392105,1,0⟩,
  ⟨1099511627782,9975375145,1,0⟩,
  ⟨1099511627784,9975375145,2,0⟩,
  ⟨1133871366152,9975375145,1,0⟩,
  ⟨1133871366154,9975375145,2,0⟩,
  ⟨36283883716616,9975375145,2,0⟩,
  ⟨36283883716618,9975375145,3,0⟩,
  ⟨36318243454986,9975375145,1,0⟩,
  ⟨36318243454988,9975375145,1,0⟩,
  ⟨36029896530591752,9975375145,1,0⟩,
  ⟨36029896530591754,9975375145,1,0⟩,
  ⟨36029930890330122,9975375145,1,0⟩,
  ⟨36029930890330124,9975375145,1,0⟩,
  ⟨36065080902680586,9975375145,2,0⟩,
  ⟨36065080902680588,9975375145,1,0⟩,
  ⟨36065115262418956,9975375145,1,0⟩,
  ⟨36893489246930731016,9975375145,1,0⟩,
  ⟨36893489246930731018,9975375145,1,0⟩,
  ⟨36893489281290469386,9975375145,1,0⟩,
  ⟨36893489281290469388,9975375145,1,0⟩,
  ⟨36893524431302819850,9975375145,1,0⟩,
  ⟨36893524431302819852,9975375145,1,0⟩,
  ⟨36929518043949694986,9975375145,1,0⟩,
  ⟨36929518078309433356,9975375145,1,0⟩,
  ⟨36929553228321783820,9975375145,1,0⟩,
  ⟨1180591621816922931208,9975375145,1,0⟩,
  ⟨1180591621816922931210,9975375145,1,0⟩,
  ⟨1180591621851282669578,9975375145,1,0⟩,
  ⟨1180591621851282669580,9975375145,1,0⟩,
  ⟨1180591657001295020042,9975375145,2,0⟩,
  ⟨1180591657001295020044,9975375145,1,0⟩,
  ⟨1180591657035654758412,9975375145,1,0⟩,
  ⟨1217485109964342034442,9975375145,1,0⟩,
  ⟨1217485109998701772812,9975375145,1,0⟩,
  ⟨1217485145148714123276,9975375145,1,0⟩,
  ⟨75557863727013835046922,9975375145,(-1),0⟩,
  ⟨75557863727048194785292,9975375145,(-1),0⟩,
  ⟨75557863762198207135756,9975375145,(-1),0⟩,
  ⟨0,9975407913,1,0⟩,
  ⟨2,9975407913,8,0⟩,
  ⟨4,9975407913,18,0⟩,
  ⟨6,9975407913,12,0⟩,
  ⟨8,9975407913,2,0⟩,
  ⟨33554434,9975407913,1,0⟩,
  ⟨33554436,9975407913,7,0⟩,
  ⟨33554438,9975407913,12,0⟩,
  ⟨33554440,9975407913,4,0⟩,
  ⟨34359738370,9975407913,1,0⟩,
  ⟨34359738372,9975407913,7,0⟩,
  ⟨34359738374,9975407913,13,0⟩,
  ⟨34359738376,9975407913,6,0⟩,
  ⟨34393292804,9975407913,1,0⟩,
  ⟨34393292806,9975407913,6,0⟩,
  ⟨34393292808,9975407913,8,0⟩,
  ⟨34393292810,9975407913,2,0⟩,
  ⟨1099511627778,9975407913,2,0⟩,
  ⟨1099511627780,9975407913,14,0⟩,
  ⟨1099511627782,9975407913,25,0⟩,
  ⟨1099511627784,9975407913,9,0⟩,
  ⟨1099545182212,9975407913,1,0⟩,
  ⟨1099545182214,9975407913,6,0⟩,
  ⟨1099545182216,9975407913,8,0⟩,
  ⟨1133871366148,9975407913,2,0⟩,
  ⟨1133871366150,9975407913,12,0⟩,
  ⟨1133871366152,9975407913,17,0⟩,
  ⟨1133871366154,9975407913,4,0⟩,
  ⟨1133904920582,9975407913,1,0⟩,
  ⟨1133904920584,9975407913,5,0⟩,
  ⟨1133904920586,9975407913,5,0⟩,
  ⟨35184372088834,9975407913,2,0⟩,
  ⟨35184372088836,9975407913,14,0⟩,
  ⟨35184372088838,9975407913,26,0⟩,
  ⟨35184372088840,9975407913,13,0⟩,
  ⟨35184372088842,9975407913,1,0⟩,
  ⟨35184405643268,9975407913,2,0⟩,
  ⟨35184405643270,9975407913,12,0⟩,
  ⟨35184405643272,9975407913,16,0⟩,
  ⟨35184405643274,9975407913,4,0⟩,
  ⟨35218731827204,9975407913,1,0⟩,
  ⟨35218731827206,9975407913,6,0⟩,
  ⟨35218731827208,9975407913,9,0⟩,
  ⟨35218731827210,9975407913,3,0⟩,
  ⟨35218765381638,9975407913,1,0⟩,
  ⟨35218765381640,9975407913,5,0⟩,
  ⟨35218765381642,9975407913,5,0⟩,
  ⟨35218765381644,9975407913,1,0⟩,
  ⟨36283883716612,9975407913,4,0⟩,
  ⟨36283883716614,9975407913,24,0⟩,
  ⟨36283883716616,9975407913,34,0⟩,
  ⟨36283883716618,9975407913,9,0⟩,
  ⟨36283917271046,9975407913,2,0⟩,
  ⟨36283917271048,9975407913,10,0⟩,
  ⟨36283917271050,9975407913,10,0⟩,
  ⟨36318243454982,9975407913,2,0⟩,
  ⟨36318243454984,9975407913,10,0⟩,
  ⟨36318243454986,9975407913,11,0⟩,
  ⟨36318243454988,9975407913,2,0⟩,
  ⟨36318277009416,9975407913,1,0⟩,
  ⟨36318277009418,9975407913,4,0⟩,
  ⟨36318277009420,9975407913,3,0⟩,
  ⟨1125899906842626,9975407913,1,0⟩,
  ⟨1125899906842628,9975407913,7,0⟩,
  ⟨1125899906842630,9975407913,13,0⟩,
  ⟨1125899906842632,9975407913,5,0⟩,
  ⟨1125899940397060,9975407913,1,0⟩,
  ⟨1125899940397062,9975407913,6,0⟩,
  ⟨1125899940397064,9975407913,8,0⟩,
  ⟨1125934266580996,9975407913,1,0⟩,
  ⟨1125934266580998,9975407913,6,0⟩,
  ⟨1125934266581000,9975407913,9,0⟩,
  ⟨1125934266581002,9975407913,2,0⟩,
  ⟨1125934300135430,9975407913,1,0⟩,
  ⟨1125934300135432,9975407913,5,0⟩,
  ⟨1125934300135434,9975407913,5,0⟩,
  ⟨1126999418470404,9975407913,1,0⟩,
  ⟨1126999418470406,9975407913,6,0⟩,
  ⟨1126999418470408,9975407913,8,0⟩,
  ⟨1127033778208774,9975407913,1,0⟩,
  ⟨1127033778208776,9975407913,5,0⟩,
  ⟨1127033778208778,9975407913,5,0⟩,
  ⟨1161084278931460,9975407913,2,0⟩,
  ⟨1161084278931462,9975407913,12,0⟩,
  ⟨1161084278931464,9975407913,18,0⟩,
  ⟨1161084278931466,9975407913,5,0⟩,
  ⟨1161084312485894,9975407913,2,0⟩,
  ⟨1161084312485896,9975407913,10,0⟩,
  ⟨1161084312485898,9975407913,10,0⟩,
  ⟨1161118638669830,9975407913,1,0⟩,
  ⟨1161118638669832,9975407913,5,0⟩,
  ⟨1161118638669834,9975407913,6,0⟩,
  ⟨1161118638669836,9975407913,1,0⟩,
  ⟨1161118672224264,9975407913,1,0⟩,
  ⟨1161118672224266,9975407913,4,0⟩,
  ⟨1161118672224268,9975407913,3,0⟩,
  ⟨1162183790559238,9975407913,2,0⟩,
  ⟨1162183790559240,9975407913,10,0⟩,
  ⟨1162183790559242,9975407913,10,0⟩,
  ⟨1162218150297608,9975407913,1,0⟩,
  ⟨1162218150297610,9975407913,4,0⟩,
  ⟨1162218150297612,9975407913,3,0⟩,
  ⟨36028797018963970,9975407913,1,0⟩,
  ⟨36028797018963972,9975407913,7,0⟩,
  ⟨36028797018963974,9975407913,13,0⟩,
  ⟨36028797018963976,9975407913,7,0⟩,
  ⟨36028797018963978,9975407913,1,0⟩,
  ⟨36028797052518404,9975407913,1,0⟩,
  ⟨36028797052518406,9975407913,6,0⟩,
  ⟨36028797052518408,9975407913,8,0⟩,
  ⟨36028797052518410,9975407913,2,0⟩,
  ⟨36028831378702340,9975407913,1,0⟩,
  ⟨36028831378702342,9975407913,6,0⟩,
  ⟨36028831378702344,9975407913,9,0⟩,
  ⟨36028831378702346,9975407913,3,0⟩,
  ⟨36028831412256774,9975407913,1,0⟩,
  ⟨36028831412256776,9975407913,5,0⟩,
  ⟨36028831412256778,9975407913,5,0⟩,
  ⟨36028831412256780,9975407913,1,0⟩,
  ⟨36029896530591748,9975407913,2,0⟩,
  ⟨36029896530591750,9975407913,12,0⟩,
  ⟨36029896530591752,9975407913,17,0⟩,
  ⟨36029896530591754,9975407913,5,0⟩,
  ⟨36029896564146182,9975407913,1,0⟩,
  ⟨36029896564146184,9975407913,5,0⟩,
  ⟨36029896564146186,9975407913,5,0⟩,
  ⟨36029930890330118,9975407913,2,0⟩,
  ⟨36029930890330120,9975407913,10,0⟩,
  ⟨36029930890330122,9975407913,11,0⟩,
  ⟨36029930890330124,9975407913,2,0⟩,
  ⟨36029930923884552,9975407913,1,0⟩,
  ⟨36029930923884554,9975407913,4,0⟩,
  ⟨36029930923884556,9975407913,3,0⟩,
  ⟨36063981391052804,9975407913,2,0⟩,
  ⟨36063981391052806,9975407913,12,0⟩,
  ⟨36063981391052808,9975407913,17,0⟩,
  ⟨36063981391052810,9975407913,5,0⟩,
  ⟨36063981424607238,9975407913,2,0⟩,
  ⟨36063981424607240,9975407913,10,0⟩,
  ⟨36063981424607242,9975407913,9,0⟩,
  ⟨36063981424607244,9975407913,1,0⟩,
  ⟨36064015750791174,9975407913,1,0⟩,
  ⟨36064015750791176,9975407913,5,0⟩,
  ⟨36064015750791178,9975407913,5,0⟩,
  ⟨36064015784345608,9975407913,1,0⟩,
  ⟨36064015784345610,9975407913,4,0⟩,
  ⟨36064015784345612,9975407913,2,0⟩,
  ⟨36065080902680582,9975407913,4,0⟩,
  ⟨36065080902680584,9975407913,20,0⟩,
  ⟨36065080902680586,9975407913,20,0⟩,
  ⟨36065080902680588,9975407913,3,0⟩,
  ⟨36065080936235016,9975407913,2,0⟩,
  ⟨36065080936235018,9975407913,8,0⟩,
  ⟨36065080936235020,9975407913,5,0⟩,
  ⟨36065115262418952,9975407913,2,0⟩,
  ⟨36065115262418954,9975407913,8,0⟩,
  ⟨36065115262418956,9975407913,5,0⟩,
  ⟨36065115295973386,9975407913,1,0⟩,
  ⟨36065115295973388,9975407913,3,0⟩,
  ⟨36065115295973390,9975407913,1,0⟩,
  ⟨37154696925806596,9975407913,1,0⟩,
  ⟨37154696925806598,9975407913,6,0⟩,
  ⟨37154696925806600,9975407913,9,0⟩,
  ⟨37154696925806602,9975407913,3,0⟩,
  ⟨37154696959361030,9975407913,1,0⟩,
  ⟨37154696959361032,9975407913,5,0⟩,
  ⟨37154696959361034,9975407913,5,0⟩,
  ⟨37154731285544966,9975407913,1,0⟩,
  ⟨37154731285544968,9975407913,5,0⟩,
  ⟨37154731285544970,9975407913,6,0⟩,
  ⟨37154731285544972,9975407913,1,0⟩,
  ⟨37154731319099400,9975407913,1,0⟩,
  ⟨37154731319099402,9975407913,4,0⟩,
  ⟨37154731319099404,9975407913,3,0⟩,
  ⟨37155796437434374,9975407913,1,0⟩,
  ⟨37155796437434376,9975407913,5,0⟩,
  ⟨37155796437434378,9975407913,5,0⟩,
  ⟨37155830797172744,9975407913,1,0⟩,
  ⟨37155830797172746,9975407913,4,0⟩,
  ⟨37155830797172748,9975407913,3,0⟩,
  ⟨37189881297895430,9975407913,2,0⟩,
  ⟨37189881297895432,9975407913,10,0⟩,
  ⟨37189881297895434,9975407913,11,0⟩,
  ⟨37189881297895436,9975407913,2,0⟩,
  ⟨37189881331449864,9975407913,2,0⟩,
  ⟨37189881331449866,9975407913,8,0⟩,
  ⟨37189881331449868,9975407913,5,0⟩,
  ⟨37189915657633800,9975407913,1,0⟩,
  ⟨37189915657633802,9975407913,4,0⟩,
  ⟨37189915657633804,9975407913,3,0⟩,
  ⟨37189915691188234,9975407913,1,0⟩,
  ⟨37189915691188236,9975407913,3,0⟩,
  ⟨37189915691188238,9975407913,1,0⟩,
  ⟨37190980809523208,9975407913,2,0⟩,
  ⟨37190980809523210,9975407913,8,0⟩,
  ⟨37190980809523212,9975407913,5,0⟩,
  ⟨37191015169261578,9975407913,1,0⟩,
  ⟨37191015169261580,9975407913,3,0⟩,
  ⟨37191015169261582,9975407913,1,0⟩,
  ⟨2305843009213693956,9975407913,1,0⟩,
  ⟨2305843009213693958,9975407913,6,0⟩,
  ⟨2305843009213693960,9975407913,9,0⟩,
  ⟨2305843009213693962,9975407913,3,0⟩,
  ⟨2305843009247248390,9975407913,1,0⟩,
  ⟨2305843009247248392,9975407913,5,0⟩,
  ⟨2305843009247248394,9975407913,5,0⟩,
  ⟨2305843043573432326,9975407913,1,0⟩,
  ⟨2305843043573432328,9975407913,5,0⟩,
  ⟨2305843043573432330,9975407913,6,0⟩,
  ⟨2305843043573432332,9975407913,1,0⟩,
  ⟨2305843043606986760,9975407913,1,0⟩,
  ⟨2305843043606986762,9975407913,4,0⟩,
  ⟨2305843043606986764,9975407913,3,0⟩,
  ⟨2305844108725321734,9975407913,1,0⟩,
  ⟨2305844108725321736,9975407913,5,0⟩,
  ⟨2305844108725321738,9975407913,5,0⟩,
  ⟨2305844143085060104,9975407913,1,0⟩,
  ⟨2305844143085060106,9975407913,4,0⟩,
  ⟨2305844143085060108,9975407913,3,0⟩,
  ⟨2305878193585782790,9975407913,2,0⟩,
  ⟨2305878193585782792,9975407913,10,0⟩,
  ⟨2305878193585782794,9975407913,11,0⟩,
  ⟨2305878193585782796,9975407913,2,0⟩,
  ⟨2305878193619337224,9975407913,2,0⟩,
  ⟨2305878193619337226,9975407913,8,0⟩,
  ⟨2305878193619337228,9975407913,5,0⟩,
  ⟨2305878227945521160,9975407913,1,0⟩,
  ⟨2305878227945521162,9975407913,4,0⟩,
  ⟨2305878227945521164,9975407913,3,0⟩,
  ⟨2305878227979075594,9975407913,1,0⟩,
  ⟨2305878227979075596,9975407913,3,0⟩,
  ⟨2305878227979075598,9975407913,1,0⟩,
  ⟨2305879293097410568,9975407913,2,0⟩,
  ⟨2305879293097410570,9975407913,8,0⟩,
  ⟨2305879293097410572,9975407913,5,0⟩,
  ⟨2305879327457148938,9975407913,1,0⟩,
  ⟨2305879327457148940,9975407913,3,0⟩,
  ⟨2305879327457148942,9975407913,1,0⟩,
  ⟨36893488147419103234,9975407913,1,0⟩,
  ⟨36893488147419103236,9975407913,7,0⟩,
  ⟨36893488147419103238,9975407913,13,0⟩,
  ⟨36893488147419103240,9975407913,7,0⟩,
  ⟨36893488147419103242,9975407913,1,0⟩,
  ⟨36893488147452657668,9975407913,1,0⟩,
  ⟨36893488147452657670,9975407913,6,0⟩,
  ⟨36893488147452657672,9975407913,8,0⟩,
  ⟨36893488147452657674,9975407913,2,0⟩,
  ⟨36893488181778841604,9975407913,1,0⟩,
  ⟨36893488181778841606,9975407913,6,0⟩,
  ⟨36893488181778841608,9975407913,9,0⟩,
  ⟨36893488181778841610,9975407913,3,0⟩,
  ⟨36893488181812396038,9975407913,1,0⟩,
  ⟨36893488181812396040,9975407913,5,0⟩,
  ⟨36893488181812396042,9975407913,5,0⟩,
  ⟨36893488181812396044,9975407913,1,0⟩,
  ⟨36893489246930731012,9975407913,2,0⟩,
  ⟨36893489246930731014,9975407913,12,0⟩,
  ⟨36893489246930731016,9975407913,17,0⟩,
  ⟨36893489246930731018,9975407913,5,0⟩,
  ⟨36893489246964285446,9975407913,1,0⟩,
  ⟨36893489246964285448,9975407913,5,0⟩,
  ⟨36893489246964285450,9975407913,5,0⟩,
  ⟨36893489281290469382,9975407913,2,0⟩,
  ⟨36893489281290469384,9975407913,10,0⟩,
  ⟨36893489281290469386,9975407913,11,0⟩,
  ⟨36893489281290469388,9975407913,2,0⟩,
  ⟨36893489281324023816,9975407913,1,0⟩,
  ⟨36893489281324023818,9975407913,4,0⟩,
  ⟨36893489281324023820,9975407913,3,0⟩,
  ⟨36893523331791192068,9975407913,1,0⟩,
  ⟨36893523331791192070,9975407913,6,0⟩,
  ⟨36893523331791192072,9975407913,9,0⟩,
  ⟨36893523331791192074,9975407913,3,0⟩,
  ⟨36893523331824746502,9975407913,1,0⟩,
  ⟨36893523331824746504,9975407913,5,0⟩,
  ⟨36893523331824746506,9975407913,5,0⟩,
  ⟨36893523331824746508,9975407913,1,0⟩,
  ⟨36893524431302819846,9975407913,2,0⟩,
  ⟨36893524431302819848,9975407913,10,0⟩,
  ⟨36893524431302819850,9975407913,11,0⟩,
  ⟨36893524431302819852,9975407913,2,0⟩,
  ⟨36893524431336374280,9975407913,1,0⟩,
  ⟨36893524431336374282,9975407913,4,0⟩,
  ⟨36893524431336374284,9975407913,3,0⟩,
  ⟨36894614047325945860,9975407913,1,0⟩,
  ⟨36894614047325945862,9975407913,6,0⟩,
  ⟨36894614047325945864,9975407913,9,0⟩,
  ⟨36894614047325945866,9975407913,3,0⟩,
  ⟨36894614047359500294,9975407913,1,0⟩,
  ⟨36894614047359500296,9975407913,5,0⟩,
  ⟨36894614047359500298,9975407913,5,0⟩,
  ⟨36894614081685684230,9975407913,1,0⟩,
  ⟨36894614081685684232,9975407913,5,0⟩,
  ⟨36894614081685684234,9975407913,6,0⟩,
  ⟨36894614081685684236,9975407913,1,0⟩,
  ⟨36894614081719238664,9975407913,1,0⟩,
  ⟨36894614081719238666,9975407913,4,0⟩,
  ⟨36894614081719238668,9975407913,3,0⟩,
  ⟨36894615146837573638,9975407913,1,0⟩,
  ⟨36894615146837573640,9975407913,5,0⟩,
  ⟨36894615146837573642,9975407913,5,0⟩,
  ⟨36894615181197312008,9975407913,1,0⟩,
  ⟨36894615181197312010,9975407913,4,0⟩,
  ⟨36894615181197312012,9975407913,3,0⟩,
  ⟨36894649231698034694,9975407913,1,0⟩,
  ⟨36894649231698034696,9975407913,5,0⟩,
  ⟨36894649231698034698,9975407913,6,0⟩,
  ⟨36894649231698034700,9975407913,1,0⟩,
  ⟨36894649231731589128,9975407913,1,0⟩,
  ⟨36894649231731589130,9975407913,4,0⟩,
  ⟨36894649231731589132,9975407913,3,0⟩,
  ⟨36894650331209662472,9975407913,1,0⟩,
  ⟨36894650331209662474,9975407913,4,0⟩,
  ⟨36894650331209662476,9975407913,3,0⟩,
  ⟨36929516944438067204,9975407913,1,0⟩,
  ⟨36929516944438067206,9975407913,6,0⟩,
  ⟨36929516944438067208,9975407913,8,0⟩,
  ⟨36929516944438067210,9975407913,2,0⟩,
  ⟨36929516944471621638,9975407913,1,0⟩,
  ⟨36929516944471621640,9975407913,5,0⟩,
  ⟨36929516944471621642,9975407913,4,0⟩,
  ⟨36929516978797805574,9975407913,1,0⟩,
  ⟨36929516978797805576,9975407913,5,0⟩,
  ⟨36929516978797805578,9975407913,5,0⟩,
  ⟨36929516978831360008,9975407913,1,0⟩,
  ⟨36929516978831360010,9975407913,4,0⟩,
  ⟨36929516978831360012,9975407913,2,0⟩,
  ⟨36929518043949694982,9975407913,2,0⟩,
  ⟨36929518043949694984,9975407913,10,0⟩,
  ⟨36929518043949694986,9975407913,9,0⟩,
  ⟨36929518043949694988,9975407913,1,0⟩,
  ⟨36929518043983249416,9975407913,1,0⟩,
  ⟨36929518043983249418,9975407913,4,0⟩,
  ⟨36929518043983249420,9975407913,2,0⟩,
  ⟨36929518078309433352,9975407913,2,0⟩,
  ⟨36929518078309433354,9975407913,8,0⟩,
  ⟨36929518078309433356,9975407913,5,0⟩,
  ⟨36929518078342987786,9975407913,1,0⟩,
  ⟨36929518078342987788,9975407913,3,0⟩,
  ⟨36929518078342987790,9975407913,1,0⟩,
  ⟨36929552128810156038,9975407913,1,0⟩,
  ⟨36929552128810156040,9975407913,5,0⟩,
  ⟨36929552128810156042,9975407913,5,0⟩,
  ⟨36929552128843710472,9975407913,1,0⟩,
  ⟨36929552128843710474,9975407913,4,0⟩,
  ⟨36929552128843710476,9975407913,2,0⟩,
  ⟨36929553228321783816,9975407913,2,0⟩,
  ⟨36929553228321783818,9975407913,8,0⟩,
  ⟨36929553228321783820,9975407913,5,0⟩,
  ⟨36929553228355338250,9975407913,1,0⟩,
  ⟨36929553228355338252,9975407913,3,0⟩,
  ⟨36929553228355338254,9975407913,1,0⟩,
  ⟨36930642844344909830,9975407913,1,0⟩,
  ⟨36930642844344909832,9975407913,5,0⟩,
  ⟨36930642844344909834,9975407913,5,0⟩,
  ⟨36930642844344909836,9975407913,1,0⟩,
  ⟨36930642844378464264,9975407913,1,0⟩,
  ⟨36930642844378464266,9975407913,4,0⟩,
  ⟨36930642844378464268,9975407913,2,0⟩,
  ⟨36930642878704648200,9975407913,1,0⟩,
  ⟨36930642878704648202,9975407913,4,0⟩,
  ⟨36930642878704648204,9975407913,3,0⟩,
  ⟨36930642878738202634,9975407913,1,0⟩,
  ⟨36930642878738202636,9975407913,3,0⟩,
  ⟨36930642878738202638,9975407913,1,0⟩,
  ⟨36930643943856537608,9975407913,1,0⟩,
  ⟨36930643943856537610,9975407913,4,0⟩,
  ⟨36930643943856537612,9975407913,2,0⟩,
  ⟨36930643978216275978,9975407913,1,0⟩,
  ⟨36930643978216275980,9975407913,3,0⟩,
  ⟨36930643978216275982,9975407913,1,0⟩,
  ⟨36930678028716998664,9975407913,1,0⟩,
  ⟨36930678028716998666,9975407913,4,0⟩,
  ⟨36930678028716998668,9975407913,3,0⟩,
  ⟨36930678028750553098,9975407913,1,0⟩,
  ⟨36930678028750553100,9975407913,3,0⟩,
  ⟨36930678028750553102,9975407913,1,0⟩,
  ⟨36930679128228626442,9975407913,1,0⟩,
  ⟨36930679128228626444,9975407913,3,0⟩,
  ⟨36930679128228626446,9975407913,1,0⟩,
  ⟨39199331156632797190,9975407913,1,0⟩,
  ⟨39199331156632797192,9975407913,5,0⟩,
  ⟨39199331156632797194,9975407913,5,0⟩,
  ⟨39199331156632797196,9975407913,1,0⟩,
  ⟨39199331156666351624,9975407913,1,0⟩,
  ⟨39199331156666351626,9975407913,4,0⟩,
  ⟨39199331156666351628,9975407913,2,0⟩,
  ⟨39199331190992535560,9975407913,1,0⟩,
  ⟨39199331190992535562,9975407913,4,0⟩,
  ⟨39199331190992535564,9975407913,3,0⟩,
  ⟨39199331191026089994,9975407913,1,0⟩,
  ⟨39199331191026089996,9975407913,3,0⟩,
  ⟨39199331191026089998,9975407913,1,0⟩,
  ⟨39199332256144424968,9975407913,1,0⟩,
  ⟨39199332256144424970,9975407913,4,0⟩,
  ⟨39199332256144424972,9975407913,2,0⟩,
  ⟨39199332290504163338,9975407913,1,0⟩,
  ⟨39199332290504163340,9975407913,3,0⟩,
  ⟨39199332290504163342,9975407913,1,0⟩,
  ⟨39199366341004886024,9975407913,1,0⟩,
  ⟨39199366341004886026,9975407913,4,0⟩,
  ⟨39199366341004886028,9975407913,3,0⟩,
  ⟨39199366341038440458,9975407913,1,0⟩,
  ⟨39199366341038440460,9975407913,3,0⟩,
  ⟨39199366341038440462,9975407913,1,0⟩,
  ⟨39199367440516513802,9975407913,1,0⟩,
  ⟨39199367440516513804,9975407913,3,0⟩,
  ⟨39199367440516513806,9975407913,1,0⟩,
  ⟨1180591620717411303426,9975407913,1,0⟩,
  ⟨1180591620717411303428,9975407913,7,0⟩,
  ⟨1180591620717411303430,9975407913,13,0⟩,
  ⟨1180591620717411303432,9975407913,7,0⟩,
  ⟨1180591620717411303434,9975407913,1,0⟩,
  ⟨1180591620717444857860,9975407913,1,0⟩,
  ⟨1180591620717444857862,9975407913,6,0⟩,
  ⟨1180591620717444857864,9975407913,8,0⟩,
  ⟨1180591620717444857866,9975407913,2,0⟩,
  ⟨1180591620751771041796,9975407913,1,0⟩,
  ⟨1180591620751771041798,9975407913,6,0⟩,
  ⟨1180591620751771041800,9975407913,9,0⟩,
  ⟨1180591620751771041802,9975407913,3,0⟩,
  ⟨1180591620751804596230,9975407913,1,0⟩,
  ⟨1180591620751804596232,9975407913,5,0⟩,
  ⟨1180591620751804596234,9975407913,5,0⟩,
  ⟨1180591620751804596236,9975407913,1,0⟩,
  ⟨1180591621816922931204,9975407913,2,0⟩,
  ⟨1180591621816922931206,9975407913,12,0⟩,
  ⟨1180591621816922931208,9975407913,17,0⟩,
  ⟨1180591621816922931210,9975407913,5,0⟩,
  ⟨1180591621816956485638,9975407913,1,0⟩,
  ⟨1180591621816956485640,9975407913,5,0⟩,
  ⟨1180591621816956485642,9975407913,5,0⟩,
  ⟨1180591621851282669574,9975407913,2,0⟩,
  ⟨1180591621851282669576,9975407913,10,0⟩,
  ⟨1180591621851282669578,9975407913,11,0⟩,
  ⟨1180591621851282669580,9975407913,2,0⟩,
  ⟨1180591621851316224008,9975407913,1,0⟩,
  ⟨1180591621851316224010,9975407913,4,0⟩,
  ⟨1180591621851316224012,9975407913,3,0⟩,
  ⟨1180591655901783392260,9975407913,2,0⟩,
  ⟨1180591655901783392262,9975407913,12,0⟩,
  ⟨1180591655901783392264,9975407913,17,0⟩,
  ⟨1180591655901783392266,9975407913,5,0⟩,
  ⟨1180591655901816946694,9975407913,2,0⟩,
  ⟨1180591655901816946696,9975407913,10,0⟩,
  ⟨1180591655901816946698,9975407913,9,0⟩,
  ⟨1180591655901816946700,9975407913,1,0⟩,
  ⟨1180591655936143130630,9975407913,1,0⟩,
  ⟨1180591655936143130632,9975407913,5,0⟩,
  ⟨1180591655936143130634,9975407913,5,0⟩,
  ⟨1180591655936176685064,9975407913,1,0⟩,
  ⟨1180591655936176685066,9975407913,4,0⟩,
  ⟨1180591655936176685068,9975407913,2,0⟩,
  ⟨1180591657001295020038,9975407913,4,0⟩,
  ⟨1180591657001295020040,9975407913,20,0⟩,
  ⟨1180591657001295020042,9975407913,20,0⟩,
  ⟨1180591657001295020044,9975407913,3,0⟩,
  ⟨1180591657001328574472,9975407913,2,0⟩,
  ⟨1180591657001328574474,9975407913,8,0⟩,
  ⟨1180591657001328574476,9975407913,5,0⟩,
  ⟨1180591657035654758408,9975407913,2,0⟩,
  ⟨1180591657035654758410,9975407913,8,0⟩,
  ⟨1180591657035654758412,9975407913,5,0⟩,
  ⟨1180591657035688312842,9975407913,1,0⟩,
  ⟨1180591657035688312844,9975407913,3,0⟩,
  ⟨1180591657035688312846,9975407913,1,0⟩,
  ⟨1180592746617318146052,9975407913,1,0⟩,
  ⟨1180592746617318146054,9975407913,6,0⟩,
  ⟨1180592746617318146056,9975407913,9,0⟩,
  ⟨1180592746617318146058,9975407913,3,0⟩,
  ⟨1180592746617351700486,9975407913,1,0⟩,
  ⟨1180592746617351700488,9975407913,5,0⟩,
  ⟨1180592746617351700490,9975407913,5,0⟩,
  ⟨1180592746651677884422,9975407913,1,0⟩,
  ⟨1180592746651677884424,9975407913,5,0⟩,
  ⟨1180592746651677884426,9975407913,6,0⟩,
  ⟨1180592746651677884428,9975407913,1,0⟩,
  ⟨1180592746651711438856,9975407913,1,0⟩,
  ⟨1180592746651711438858,9975407913,4,0⟩,
  ⟨1180592746651711438860,9975407913,3,0⟩,
  ⟨1180592747716829773830,9975407913,1,0⟩,
  ⟨1180592747716829773832,9975407913,5,0⟩,
  ⟨1180592747716829773834,9975407913,5,0⟩,
  ⟨1180592747751189512200,9975407913,1,0⟩,
  ⟨1180592747751189512202,9975407913,4,0⟩,
  ⟨1180592747751189512204,9975407913,3,0⟩,
  ⟨1180592781801690234886,9975407913,2,0⟩,
  ⟨1180592781801690234888,9975407913,10,0⟩,
  ⟨1180592781801690234890,9975407913,11,0⟩,
  ⟨1180592781801690234892,9975407913,2,0⟩,
  ⟨1180592781801723789320,9975407913,2,0⟩,
  ⟨1180592781801723789322,9975407913,8,0⟩,
  ⟨1180592781801723789324,9975407913,5,0⟩,
  ⟨1180592781836049973256,9975407913,1,0⟩,
  ⟨1180592781836049973258,9975407913,4,0⟩,
  ⟨1180592781836049973260,9975407913,3,0⟩,
  ⟨1180592781836083527690,9975407913,1,0⟩,
  ⟨1180592781836083527692,9975407913,3,0⟩,
  ⟨1180592781836083527694,9975407913,1,0⟩,
  ⟨1180592782901201862664,9975407913,2,0⟩,
  ⟨1180592782901201862666,9975407913,8,0⟩,
  ⟨1180592782901201862668,9975407913,5,0⟩,
  ⟨1180592782935561601034,9975407913,1,0⟩,
  ⟨1180592782935561601036,9975407913,3,0⟩,
  ⟨1180592782935561601038,9975407913,1,0⟩,
  ⟨1217485108864830406660,9975407913,1,0⟩,
  ⟨1217485108864830406662,9975407913,6,0⟩,
  ⟨1217485108864830406664,9975407913,8,0⟩,
  ⟨1217485108864830406666,9975407913,2,0⟩,
  ⟨1217485108864863961094,9975407913,1,0⟩,
  ⟨1217485108864863961096,9975407913,5,0⟩,
  ⟨1217485108864863961098,9975407913,4,0⟩,
  ⟨1217485108899190145030,9975407913,1,0⟩,
  ⟨1217485108899190145032,9975407913,5,0⟩,
  ⟨1217485108899190145034,9975407913,5,0⟩,
  ⟨1217485108899223699464,9975407913,1,0⟩,
  ⟨1217485108899223699466,9975407913,4,0⟩,
  ⟨1217485108899223699468,9975407913,2,0⟩,
  ⟨1217485109964342034438,9975407913,2,0⟩,
  ⟨1217485109964342034440,9975407913,10,0⟩,
  ⟨1217485109964342034442,9975407913,9,0⟩,
  ⟨1217485109964342034444,9975407913,1,0⟩,
  ⟨1217485109964375588872,9975407913,1,0⟩,
  ⟨1217485109964375588874,9975407913,4,0⟩,
  ⟨1217485109964375588876,9975407913,2,0⟩,
  ⟨1217485109998701772808,9975407913,2,0⟩,
  ⟨1217485109998701772810,9975407913,8,0⟩,
  ⟨1217485109998701772812,9975407913,5,0⟩,
  ⟨1217485109998735327242,9975407913,1,0⟩,
  ⟨1217485109998735327244,9975407913,3,0⟩,
  ⟨1217485109998735327246,9975407913,1,0⟩,
  ⟨1217485144049202495494,9975407913,1,0⟩,
  ⟨1217485144049202495496,9975407913,5,0⟩,
  ⟨1217485144049202495498,9975407913,5,0⟩,
  ⟨1217485144049236049928,9975407913,1,0⟩,
  ⟨1217485144049236049930,9975407913,4,0⟩,
  ⟨1217485144049236049932,9975407913,2,0⟩,
  ⟨1217485145148714123272,9975407913,2,0⟩,
  ⟨1217485145148714123274,9975407913,8,0⟩,
  ⟨1217485145148714123276,9975407913,5,0⟩,
  ⟨1217485145148747677706,9975407913,1,0⟩,
  ⟨1217485145148747677708,9975407913,3,0⟩,
  ⟨1217485145148747677710,9975407913,1,0⟩,
  ⟨1217486234764737249286,9975407913,1,0⟩,
  ⟨1217486234764737249288,9975407913,5,0⟩,
  ⟨1217486234764737249290,9975407913,5,0⟩,
  ⟨1217486234764737249292,9975407913,1,0⟩,
  ⟨1217486234764770803720,9975407913,1,0⟩,
  ⟨1217486234764770803722,9975407913,4,0⟩,
  ⟨1217486234764770803724,9975407913,2,0⟩,
  ⟨1217486234799096987656,9975407913,1,0⟩,
  ⟨1217486234799096987658,9975407913,4,0⟩,
  ⟨1217486234799096987660,9975407913,3,0⟩,
  ⟨1217486234799130542090,9975407913,1,0⟩,
  ⟨1217486234799130542092,9975407913,3,0⟩,
  ⟨1217486234799130542094,9975407913,1,0⟩,
  ⟨1217486235864248877064,9975407913,1,0⟩,
  ⟨1217486235864248877066,9975407913,4,0⟩,
  ⟨1217486235864248877068,9975407913,2,0⟩,
  ⟨1217486235898608615434,9975407913,1,0⟩,
  ⟨1217486235898608615436,9975407913,3,0⟩,
  ⟨1217486235898608615438,9975407913,1,0⟩,
  ⟨1217486269949109338120,9975407913,1,0⟩,
  ⟨1217486269949109338122,9975407913,4,0⟩,
  ⟨1217486269949109338124,9975407913,3,0⟩,
  ⟨1217486269949142892554,9975407913,1,0⟩,
  ⟨1217486269949142892556,9975407913,3,0⟩,
  ⟨1217486269949142892558,9975407913,1,0⟩,
  ⟨1217486271048620965898,9975407913,1,0⟩,
  ⟨1217486271048620965900,9975407913,3,0⟩,
  ⟨1217486271048620965902,9975407913,1,0⟩,
  ⟨75557863725914323419140,9975407913,(-1),0⟩,
  ⟨75557863725914323419142,9975407913,(-6),0⟩,
  ⟨75557863725914323419144,9975407913,(-8),0⟩,
  ⟨75557863725914323419146,9975407913,(-2),0⟩,
  ⟨75557863725914356973574,9975407913,(-1),0⟩,
  ⟨75557863725914356973576,9975407913,(-5),0⟩,
  ⟨75557863725914356973578,9975407913,(-4),0⟩,
  ⟨75557863725948683157510,9975407913,(-1),0⟩,
  ⟨75557863725948683157512,9975407913,(-5),0⟩,
  ⟨75557863725948683157514,9975407913,(-5),0⟩,
  ⟨75557863725948716711944,9975407913,(-1),0⟩,
  ⟨75557863725948716711946,9975407913,(-4),0⟩,
  ⟨75557863725948716711948,9975407913,(-2),0⟩,
  ⟨75557863727013835046918,9975407913,(-2),0⟩,
  ⟨75557863727013835046920,9975407913,(-10),0⟩,
  ⟨75557863727013835046922,9975407913,(-9),0⟩,
  ⟨75557863727013835046924,9975407913,(-1),0⟩,
  ⟨75557863727013868601352,9975407913,(-1),0⟩,
  ⟨75557863727013868601354,9975407913,(-4),0⟩,
  ⟨75557863727013868601356,9975407913,(-2),0⟩,
  ⟨75557863727048194785288,9975407913,(-2),0⟩,
  ⟨75557863727048194785290,9975407913,(-8),0⟩,
  ⟨75557863727048194785292,9975407913,(-5),0⟩,
  ⟨75557863727048228339722,9975407913,(-1),0⟩,
  ⟨75557863727048228339724,9975407913,(-3),0⟩,
  ⟨75557863727048228339726,9975407913,(-1),0⟩,
  ⟨75557863761098695507974,9975407913,(-1),0⟩,
  ⟨75557863761098695507976,9975407913,(-5),0⟩,
  ⟨75557863761098695507978,9975407913,(-5),0⟩,
  ⟨75557863761098729062408,9975407913,(-1),0⟩,
  ⟨75557863761098729062410,9975407913,(-4),0⟩,
  ⟨75557863761098729062412,9975407913,(-2),0⟩,
  ⟨75557863762198207135752,9975407913,(-2),0⟩,
  ⟨75557863762198207135754,9975407913,(-8),0⟩,
  ⟨75557863762198207135756,9975407913,(-5),0⟩,
  ⟨75557863762198240690186,9975407913,(-1),0⟩,
  ⟨75557863762198240690188,9975407913,(-3),0⟩,
  ⟨75557863762198240690190,9975407913,(-1),0⟩,
  ⟨75557864851814230261766,9975407913,(-1),0⟩,
  ⟨75557864851814230261768,9975407913,(-5),0⟩,
  ⟨75557864851814230261770,9975407913,(-5),0⟩,
  ⟨75557864851814230261772,9975407913,(-1),0⟩,
  ⟨75557864851814263816200,9975407913,(-1),0⟩,
  ⟨75557864851814263816202,9975407913,(-4),0⟩,
  ⟨75557864851814263816204,9975407913,(-2),0⟩,
  ⟨75557864851848590000136,9975407913,(-1),0⟩,
  ⟨75557864851848590000138,9975407913,(-4),0⟩,
  ⟨75557864851848590000140,9975407913,(-3),0⟩,
  ⟨75557864851848623554570,9975407913,(-1),0⟩,
  ⟨75557864851848623554572,9975407913,(-3),0⟩,
  ⟨75557864851848623554574,9975407913,(-1),0⟩,
  ⟨75557864852913741889544,9975407913,(-1),0⟩,
  ⟨75557864852913741889546,9975407913,(-4),0⟩,
  ⟨75557864852913741889548,9975407913,(-2),0⟩,
  ⟨75557864852948101627914,9975407913,(-1),0⟩,
  ⟨75557864852948101627916,9975407913,(-3),0⟩,
  ⟨75557864852948101627918,9975407913,(-1),0⟩,
  ⟨75557864886998602350600,9975407913,(-1),0⟩,
  ⟨75557864886998602350602,9975407913,(-4),0⟩,
  ⟨75557864886998602350604,9975407913,(-3),0⟩,
  ⟨75557864886998635905034,9975407913,(-1),0⟩,
  ⟨75557864886998635905036,9975407913,(-3),0⟩,
  ⟨75557864886998635905038,9975407913,(-1),0⟩,
  ⟨75557864888098113978378,9975407913,(-1),0⟩,
  ⟨75557864888098113978380,9975407913,(-3),0⟩,
  ⟨75557864888098113978382,9975407913,(-1),0⟩,
  ⟨1099511627782,9975440681,1,0⟩,
  ⟨1099511627784,9975440681,2,0⟩,
  ⟨1133871366152,9975440681,1,0⟩,
  ⟨1133871366154,9975440681,2,0⟩,
  ⟨36283883716616,9975440681,2,0⟩,
  ⟨36283883716618,9975440681,3,0⟩,
  ⟨36318243454986,9975440681,1,0⟩,
  ⟨36318243454988,9975440681,1,0⟩,
  ⟨36029896530591752,9975440681,1,0⟩,
  ⟨36029896530591754,9975440681,1,0⟩,
  ⟨36029930890330122,9975440681,1,0⟩,
  ⟨36029930890330124,9975440681,1,0⟩,
  ⟨36065080902680586,9975440681,2,0⟩,
  ⟨36065080902680588,9975440681,1,0⟩,
  ⟨36065115262418956,9975440681,1,0⟩,
  ⟨36893489246930731016,9975440681,1,0⟩,
  ⟨36893489246930731018,9975440681,1,0⟩,
  ⟨36893489281290469386,9975440681,1,0⟩,
  ⟨36893489281290469388,9975440681,1,0⟩,
  ⟨36893524431302819850,9975440681,1,0⟩,
  ⟨36893524431302819852,9975440681,1,0⟩,
  ⟨36929518043949694986,9975440681,1,0⟩,
  ⟨36929518078309433356,9975440681,1,0⟩,
  ⟨36929553228321783820,9975440681,1,0⟩,
  ⟨1180591621816922931208,9975440681,1,0⟩,
  ⟨1180591621816922931210,9975440681,1,0⟩,
  ⟨1180591621851282669578,9975440681,1,0⟩,
  ⟨1180591621851282669580,9975440681,1,0⟩,
  ⟨1180591657001295020042,9975440681,2,0⟩,
  ⟨1180591657001295020044,9975440681,1,0⟩,
  ⟨1180591657035654758412,9975440681,1,0⟩,
  ⟨1217485109964342034442,9975440681,1,0⟩,
  ⟨1217485109998701772812,9975440681,1,0⟩,
  ⟨1217485145148714123276,9975440681,1,0⟩,
  ⟨75557863727013835046922,9975440681,(-1),0⟩,
  ⟨75557863727048194785292,9975440681,(-1),0⟩,
  ⟨75557863762198207135756,9975440681,(-1),0⟩,
  ⟨36283883716618,9976423721,1,0⟩,
  ⟨36065080902680588,9976423721,1,0⟩,
  ⟨1180591657001295020044,9976423721,1,0⟩,
  ⟨35184372088838,9976456489,1,0⟩,
  ⟨35184372088840,9976456489,1,0⟩,
  ⟨35184405643272,9976456489,1,0⟩,
  ⟨36283883716616,9976456489,2,0⟩,
  ⟨36283883716618,9976456489,1,0⟩,
  ⟨36283917271050,9976456489,1,0⟩,
  ⟨1161084278931464,9976456489,1,0⟩,
  ⟨1161084278931466,9976456489,1,0⟩,
  ⟨1161084312485898,9976456489,1,0⟩,
  ⟨1162183790559242,9976456489,1,0⟩,
  ⟨36063981391052808,9976456489,1,0⟩,
  ⟨36063981391052810,9976456489,1,0⟩,
  ⟨36063981424607242,9976456489,1,0⟩,
  ⟨36065080902680586,9976456489,2,0⟩,
  ⟨36065080902680588,9976456489,1,0⟩,
  ⟨36065080936235020,9976456489,1,0⟩,
  ⟨37189881297895434,9976456489,1,0⟩,
  ⟨37189881297895436,9976456489,1,0⟩,
  ⟨37189881331449868,9976456489,1,0⟩,
  ⟨37190980809523212,9976456489,1,0⟩,
  ⟨2305878193585782794,9976456489,1,0⟩,
  ⟨2305878193585782796,9976456489,1,0⟩,
  ⟨2305878193619337228,9976456489,1,0⟩,
  ⟨2305879293097410572,9976456489,1,0⟩,
  ⟨1180591655901783392264,9976456489,1,0⟩,
  ⟨1180591655901783392266,9976456489,1,0⟩,
  ⟨1180591655901816946698,9976456489,1,0⟩,
  ⟨1180591657001295020042,9976456489,2,0⟩,
  ⟨1180591657001295020044,9976456489,1,0⟩,
  ⟨1180591657001328574476,9976456489,1,0⟩,
  ⟨1180592781801690234890,9976456489,1,0⟩,
  ⟨1180592781801690234892,9976456489,1,0⟩,
  ⟨1180592781801723789324,9976456489,1,0⟩,
  ⟨1180592782901201862668,9976456489,1,0⟩,
  ⟨1152956688978935817,10007913769,1,0⟩,
  ⟨1152956688978935819,10007913769,1,0⟩,
  ⟨1152956689012490251,10007913769,1,0⟩,
  ⟨1152957788490563595,10007913769,1,0⟩,
  ⟨1152957788490563595,10007946537,(-1),0⟩,
  ⟨1152921504606846981,10008962345,1,0⟩,
  ⟨1152921504606846983,10008962345,3,0⟩,
  ⟨1152921504606846985,10008962345,1,0⟩,
  ⟨1152921504640401415,10008962345,1,0⟩,
  ⟨1152921504640401417,10008962345,2,0⟩,
  ⟨1152921538966585351,10008962345,1,0⟩,
  ⟨1152921538966585353,10008962345,2,0⟩,
  ⟨1152921539000139785,10008962345,1,0⟩,
  ⟨1152921539000139787,10008962345,1,0⟩,
  ⟨1152922604118474759,10008962345,1,0⟩,
  ⟨1152922604118474761,10008962345,2,0⟩,
  ⟨1152922638478213129,10008962345,1,0⟩,
  ⟨1152922638478213131,10008962345,1,0⟩,
  ⟨1152956688978935815,10008962345,2,0⟩,
  ⟨1152956688978935817,10008962345,5,0⟩,
  ⟨1152956688978935819,10008962345,1,0⟩,
  ⟨1152956689012490249,10008962345,2,0⟩,
  ⟨1152956689012490251,10008962345,3,0⟩,
  ⟨1152956723338674185,10008962345,1,0⟩,
  ⟨1152956723338674187,10008962345,2,0⟩,
  ⟨1152956723372228619,10008962345,1,0⟩,
  ⟨1152956723372228621,10008962345,1,0⟩,
  ⟨1152957788490563593,10008962345,2,0⟩,
  ⟨1152957788490563595,10008962345,3,0⟩,
  ⟨1152957822850301963,10008962345,1,0⟩,
  ⟨1152957822850301965,10008962345,1,0⟩,
  ⟨38046409652025950215,10008962345,1,0⟩,
  ⟨38046409652025950217,10008962345,3,0⟩,
  ⟨38046409652025950219,10008962345,1,0⟩,
  ⟨38046409652059504649,10008962345,1,0⟩,
  ⟨38046409652059504651,10008962345,2,0⟩,
  ⟨38046409686385688585,10008962345,1,0⟩,
  ⟨38046409686385688587,10008962345,2,0⟩,
  ⟨38046409686419243019,10008962345,1,0⟩,
  ⟨38046409686419243021,10008962345,1,0⟩,
  ⟨38046410751537577993,10008962345,1,0⟩,
  ⟨38046410751537577995,10008962345,2,0⟩,
  ⟨38046410785897316363,10008962345,1,0⟩,
  ⟨38046410785897316365,10008962345,1,0⟩,
  ⟨38046444836398039049,10008962345,1,0⟩,
  ⟨38046444836398039051,10008962345,2,0⟩,
  ⟨38046444836431593483,10008962345,1,0⟩,
  ⟨38046444836431593485,10008962345,1,0⟩,
  ⟨38046445935909666827,10008962345,1,0⟩,
  ⟨38046445935909666829,10008962345,1,0⟩,
  ⟨1152922604118474761,10008995113,1,0⟩,
  ⟨1152922638478213131,10008995113,1,0⟩,
  ⟨1152957788490563595,10008995113,2,0⟩,
  ⟨1152957822850301965,10008995113,1,0⟩,
  ⟨38046410751537577995,10008995113,1,0⟩,
  ⟨38046410785897316365,10008995113,1,0⟩,
  ⟨38046445935909666829,10008995113,1,0⟩,
  ⟨37780084785561280184331,11015562537,1,0⟩,
  ⟨37780084785595639922701,11015562537,1,0⟩,
  ⟨37780084820745652273165,11015562537,1,0⟩,
  ⟨37780084784461768556551,11015595305,1,0⟩,
  ⟨37780084784461768556553,11015595305,3,0⟩,
  ⟨37780084784461768556555,11015595305,1,0⟩,
  ⟨37780084784461802110985,11015595305,1,0⟩,
  ⟨37780084784461802110987,11015595305,2,0⟩,
  ⟨37780084784496128294921,11015595305,1,0⟩,
  ⟨37780084784496128294923,11015595305,2,0⟩,
  ⟨37780084784496161849355,11015595305,1,0⟩,
  ⟨37780084784496161849357,11015595305,1,0⟩,
  ⟨37780084785561280184329,11015595305,1,0⟩,
  ⟨37780084785561280184331,11015595305,2,0⟩,
  ⟨37780084785595639922699,11015595305,1,0⟩,
  ⟨37780084785595639922701,11015595305,1,0⟩,
  ⟨37780084819646140645385,11015595305,1,0⟩,
  ⟨37780084819646140645387,11015595305,2,0⟩,
  ⟨37780084819646174199819,11015595305,1,0⟩,
  ⟨37780084819646174199821,11015595305,1,0⟩,
  ⟨37780084820745652273163,11015595305,1,0⟩,
  ⟨37780084820745652273165,11015595305,1,0⟩,
  ⟨37780084820745652273163,11016611113,1,0⟩,
  ⟨37780084820745652273165,11016611113,1,0⟩,
  ⟨37780084819646140645385,11016643881,(-1),0⟩,
  ⟨37780084819646140645387,11016643881,(-1),0⟩,
  ⟨37780084819646174199819,11016643881,(-1),0⟩,
  ⟨37780084820745652273163,11016643881,(-1),0⟩,
  ⟨37778931864056673337354,11049116969,1,0⟩,
  ⟨37778931864091033075724,11049116969,1,0⟩,
  ⟨37778931899241045426188,11049116969,1,0⟩,
  ⟨37778931862957161709572,11049149737,1,0⟩,
  ⟨37778931862957161709574,11049149737,5,0⟩,
  ⟨37778931862957161709576,11049149737,5,0⟩,
  ⟨37778931862957161709578,11049149737,1,0⟩,
  ⟨37778931862957195264006,11049149737,1,0⟩,
  ⟨37778931862957195264008,11049149737,4,0⟩,
  ⟨37778931862957195264010,11049149737,2,0⟩,
  ⟨37778931862991521447942,11049149737,1,0⟩,
  ⟨37778931862991521447944,11049149737,4,0⟩,
  ⟨37778931862991521447946,11049149737,3,0⟩,
  ⟨37778931862991555002376,11049149737,1,0⟩,
  ⟨37778931862991555002378,11049149737,3,0⟩,
  ⟨37778931862991555002380,11049149737,1,0⟩,
  ⟨37778931864056673337350,11049149737,2,0⟩,
  ⟨37778931864056673337352,11049149737,8,0⟩,
  ⟨37778931864056673337354,11049149737,4,0⟩,
  ⟨37778931864056706891784,11049149737,1,0⟩,
  ⟨37778931864056706891786,11049149737,3,0⟩,
  ⟨37778931864091033075720,11049149737,2,0⟩,
  ⟨37778931864091033075722,11049149737,6,0⟩,
  ⟨37778931864091033075724,11049149737,2,0⟩,
  ⟨37778931864091066630154,11049149737,1,0⟩,
  ⟨37778931864091066630156,11049149737,2,0⟩,
  ⟨37778931898141533798406,11049149737,1,0⟩,
  ⟨37778931898141533798408,11049149737,4,0⟩,
  ⟨37778931898141533798410,11049149737,3,0⟩,
  ⟨37778931898141567352840,11049149737,1,0⟩,
  ⟨37778931898141567352842,11049149737,3,0⟩,
  ⟨37778931898141567352844,11049149737,1,0⟩,
  ⟨37778931899241045426184,11049149737,2,0⟩,
  ⟨37778931899241045426186,11049149737,6,0⟩,
  ⟨37778931899241045426188,11049149737,2,0⟩,
  ⟨37778931899241078980618,11049149737,1,0⟩,
  ⟨37778931899241078980620,11049149737,2,0⟩,
  ⟨37778932988857068552198,11049149737,1,0⟩,
  ⟨37778932988857068552200,11049149737,4,0⟩,
  ⟨37778932988857068552202,11049149737,2,0⟩,
  ⟨37778932988857102106632,11049149737,1,0⟩,
  ⟨37778932988857102106634,11049149737,3,0⟩,
  ⟨37778932988891428290568,11049149737,1,0⟩,
  ⟨37778932988891428290570,11049149737,3,0⟩,
  ⟨37778932988891428290572,11049149737,1,0⟩,
  ⟨37778932988891461845002,11049149737,1,0⟩,
  ⟨37778932988891461845004,11049149737,2,0⟩,
  ⟨37778932989956580179976,11049149737,1,0⟩,
  ⟨37778932989956580179978,11049149737,3,0⟩,
  ⟨37778932989990939918346,11049149737,1,0⟩,
  ⟨37778932989990939918348,11049149737,2,0⟩,
  ⟨37778933024041440641032,11049149737,1,0⟩,
  ⟨37778933024041440641034,11049149737,3,0⟩,
  ⟨37778933024041440641036,11049149737,1,0⟩,
  ⟨37778933024041474195466,11049149737,1,0⟩,
  ⟨37778933024041474195468,11049149737,2,0⟩,
  ⟨37778933025140952268810,11049149737,1,0⟩,
  ⟨37778933025140952268812,11049149737,2,0⟩,
  ⟨37778931864056673337354,11049182505,1,0⟩,
  ⟨37778931864091033075724,11049182505,1,0⟩,
  ⟨37778931899241045426188,11049182505,1,0⟩,
  ⟨37778931899241045426188,11050165545,1,0⟩,
  ⟨37778931898141533798408,11050198313,1,0⟩,
  ⟨37778931898141533798410,11050198313,1,0⟩,
  ⟨37778931898141567352842,11050198313,1,0⟩,
  ⟨37778931899241045426186,11050198313,2,0⟩,
  ⟨37778931899241045426188,11050198313,1,0⟩,
  ⟨37778931899241078980620,11050198313,1,0⟩,
  ⟨37778933024041440641034,11050198313,1,0⟩,
  ⟨37778933024041440641036,11050198313,1,0⟩,
  ⟨37778933024041474195468,11050198313,1,0⟩,
  ⟨37778933025140952268812,11050198313,1,0⟩],[29, 0, 28, 0, 27, 0, 0, 0, 0],false⟩
def pathBFirstSlackPureMemoNode31 : PureFullMemoNode := ⟨[0, 2, 3, 4, 7, 8, 9, 10, 11],[1, 2, 3, 4, 7, 8, 9, 10, 11],[⟨37778931898141533798409,8900617513,0,1⟩,
  ⟨37778931898141567352843,8900617513,0,1⟩,
  ⟨37778931899241045426187,8900617513,0,2⟩,
  ⟨37778931899241078980621,8900617513,0,1⟩,
  ⟨37778933024041440641035,8900617513,0,1⟩,
  ⟨37778933024041474195469,8900617513,0,1⟩,
  ⟨37778933025140952268813,8900617513,0,1⟩,
  ⟨37778931862957161709573,8901666089,0,1⟩,
  ⟨37778931862957161709575,8901666089,0,3⟩,
  ⟨37778931862957161709577,8901666089,0,1⟩,
  ⟨37778931862957195264007,8901666089,0,1⟩,
  ⟨37778931862957195264009,8901666089,0,3⟩,
  ⟨37778931862957195264011,8901666089,0,1⟩,
  ⟨37778931862991521447943,8901666089,0,1⟩,
  ⟨37778931862991521447945,8901666089,0,2⟩,
  ⟨37778931862991555002377,8901666089,0,1⟩,
  ⟨37778931862991555002379,8901666089,0,2⟩,
  ⟨37778931864056673337351,8901666089,0,2⟩,
  ⟨37778931864056673337353,8901666089,0,5⟩,
  ⟨37778931864056673337355,8901666089,0,1⟩,
  ⟨37778931864056706891785,8901666089,0,1⟩,
  ⟨37778931864056706891787,8901666089,0,2⟩,
  ⟨37778931864091033075721,8901666089,0,2⟩,
  ⟨37778931864091033075723,8901666089,0,3⟩,
  ⟨37778931864091066630155,8901666089,0,1⟩,
  ⟨37778931864091066630157,8901666089,0,1⟩,
  ⟨37778931898141533798407,8901666089,0,1⟩,
  ⟨37778931898141533798409,8901666089,0,2⟩,
  ⟨37778931898141567352841,8901666089,0,1⟩,
  ⟨37778931898141567352843,8901666089,0,2⟩,
  ⟨37778931899241045426185,8901666089,0,2⟩,
  ⟨37778931899241045426187,8901666089,0,3⟩,
  ⟨37778931899241078980619,8901666089,0,1⟩,
  ⟨37778931899241078980621,8901666089,0,1⟩,
  ⟨37778932988857068552199,8901666089,0,1⟩,
  ⟨37778932988857068552201,8901666089,0,2⟩,
  ⟨37778932988857102106633,8901666089,0,1⟩,
  ⟨37778932988857102106635,8901666089,0,2⟩,
  ⟨37778932988891428290569,8901666089,0,1⟩,
  ⟨37778932988891428290571,8901666089,0,1⟩,
  ⟨37778932988891461845003,8901666089,0,1⟩,
  ⟨37778932988891461845005,8901666089,0,1⟩,
  ⟨37778932989956580179977,8901666089,0,1⟩,
  ⟨37778932989956580179979,8901666089,0,2⟩,
  ⟨37778932989990939918347,8901666089,0,1⟩,
  ⟨37778932989990939918349,8901666089,0,1⟩,
  ⟨37778933024041440641033,8901666089,0,1⟩,
  ⟨37778933024041440641035,8901666089,0,1⟩,
  ⟨37778933024041474195467,8901666089,0,1⟩,
  ⟨37778933024041474195469,8901666089,0,1⟩,
  ⟨37778933025140952268811,8901666089,0,1⟩,
  ⟨37778933025140952268813,8901666089,0,1⟩,
  ⟨37780084819646140645386,8934171945,0,(-1)⟩,
  ⟨37780084819646174199820,8934171945,0,(-1)⟩,
  ⟨37780084820745652273164,8934171945,0,(-1)⟩,
  ⟨37780084784461768556552,8935220521,0,1⟩,
  ⟨37780084784461768556554,8935220521,0,1⟩,
  ⟨37780084784461802110986,8935220521,0,1⟩,
  ⟨37780084784461802110988,8935220521,0,1⟩,
  ⟨37780084784496128294922,8935220521,0,1⟩,
  ⟨37780084784496161849356,8935220521,0,1⟩,
  ⟨37780084785561280184330,8935220521,0,1⟩,
  ⟨37780084785561280184332,8935220521,0,1⟩,
  ⟨37780084785595639922700,8935220521,0,1⟩,
  ⟨37780084819646140645386,8935220521,0,1⟩,
  ⟨37780084819646174199820,8935220521,0,1⟩,
  ⟨37780084820745652273164,8935220521,0,1⟩,
  ⟨1152921504606846982,9941853481,0,1⟩,
  ⟨1152921504606846984,9941853481,0,1⟩,
  ⟨1152921504640401416,9941853481,0,1⟩,
  ⟨1152921504640401418,9941853481,0,1⟩,
  ⟨1152921538966585352,9941853481,0,1⟩,
  ⟨1152921539000139786,9941853481,0,1⟩,
  ⟨1152922604118474760,9941853481,0,1⟩,
  ⟨1152922604118474762,9941853481,0,1⟩,
  ⟨1152922638478213130,9941853481,0,1⟩,
  ⟨1152956688978935816,9941853481,0,2⟩,
  ⟨1152956688978935818,9941853481,0,1⟩,
  ⟨1152956689012490250,9941853481,0,2⟩,
  ⟨1152956689012490252,9941853481,0,1⟩,
  ⟨1152956723338674186,9941853481,0,1⟩,
  ⟨1152956723372228620,9941853481,0,1⟩,
  ⟨1152957788490563594,9941853481,0,2⟩,
  ⟨1152957788490563596,9941853481,0,1⟩,
  ⟨1152957822850301964,9941853481,0,1⟩,
  ⟨38046409652025950216,9941853481,0,1⟩,
  ⟨38046409652025950218,9941853481,0,1⟩,
  ⟨38046409652059504650,9941853481,0,1⟩,
  ⟨38046409652059504652,9941853481,0,1⟩,
  ⟨38046409686385688586,9941853481,0,1⟩,
  ⟨38046409686419243020,9941853481,0,1⟩,
  ⟨38046410751537577994,9941853481,0,1⟩,
  ⟨38046410751537577996,9941853481,0,1⟩,
  ⟨38046410785897316364,9941853481,0,1⟩,
  ⟨38046444836398039050,9941853481,0,1⟩,
  ⟨38046444836431593484,9941853481,0,1⟩,
  ⟨38046445935909666828,9941853481,0,1⟩,
  ⟨1152956688978935818,9942902057,0,1⟩,
  ⟨1152956689012490252,9942902057,0,1⟩,
  ⟨1152957788490563596,9942902057,0,1⟩,
  ⟨35184372088839,9974359337,0,1⟩,
  ⟨35184405643273,9974359337,0,1⟩,
  ⟨36283883716617,9974359337,0,2⟩,
  ⟨36283917271051,9974359337,0,1⟩,
  ⟨1161084278931465,9974359337,0,1⟩,
  ⟨1161084312485899,9974359337,0,1⟩,
  ⟨1162183790559243,9974359337,0,1⟩,
  ⟨36063981391052809,9974359337,0,1⟩,
  ⟨36063981424607243,9974359337,0,1⟩,
  ⟨36065080902680587,9974359337,0,2⟩,
  ⟨36065080936235021,9974359337,0,1⟩,
  ⟨37189881297895435,9974359337,0,1⟩,
  ⟨37189881331449869,9974359337,0,1⟩,
  ⟨37190980809523213,9974359337,0,1⟩,
  ⟨2305878193585782795,9974359337,0,1⟩,
  ⟨2305878193619337229,9974359337,0,1⟩,
  ⟨2305879293097410573,9974359337,0,1⟩,
  ⟨1180591655901783392265,9974359337,0,1⟩,
  ⟨1180591655901816946699,9974359337,0,1⟩,
  ⟨1180591657001295020043,9974359337,0,2⟩,
  ⟨1180591657001328574477,9974359337,0,1⟩,
  ⟨1180592781801690234891,9974359337,0,1⟩,
  ⟨1180592781801723789325,9974359337,0,1⟩,
  ⟨1180592782901201862669,9974359337,0,1⟩,
  ⟨1,9975407913,0,1⟩,
  ⟨3,9975407913,0,6⟩,
  ⟨5,9975407913,0,8⟩,
  ⟨7,9975407913,0,2⟩,
  ⟨33554435,9975407913,0,1⟩,
  ⟨33554437,9975407913,0,6⟩,
  ⟨33554439,9975407913,0,8⟩,
  ⟨33554441,9975407913,0,2⟩,
  ⟨34359738371,9975407913,0,1⟩,
  ⟨34359738373,9975407913,0,5⟩,
  ⟨34359738375,9975407913,0,4⟩,
  ⟨34393292805,9975407913,0,1⟩,
  ⟨34393292807,9975407913,0,5⟩,
  ⟨34393292809,9975407913,0,4⟩,
  ⟨1099511627779,9975407913,0,2⟩,
  ⟨1099511627781,9975407913,0,11⟩,
  ⟨1099511627783,9975407913,0,13⟩,
  ⟨1099511627785,9975407913,0,2⟩,
  ⟨1099545182213,9975407913,0,1⟩,
  ⟨1099545182215,9975407913,0,5⟩,
  ⟨1099545182217,9975407913,0,5⟩,
  ⟨1133871366149,9975407913,0,2⟩,
  ⟨1133871366151,9975407913,0,9⟩,
  ⟨1133871366153,9975407913,0,6⟩,
  ⟨1133904920583,9975407913,0,1⟩,
  ⟨1133904920585,9975407913,0,4⟩,
  ⟨1133904920587,9975407913,0,2⟩,
  ⟨35184372088835,9975407913,0,2⟩,
  ⟨35184372088837,9975407913,0,10⟩,
  ⟨35184372088839,9975407913,0,9⟩,
  ⟨35184372088841,9975407913,0,1⟩,
  ⟨35184405643269,9975407913,0,2⟩,
  ⟨35184405643271,9975407913,0,10⟩,
  ⟨35184405643273,9975407913,0,9⟩,
  ⟨35184405643275,9975407913,0,1⟩,
  ⟨35218731827205,9975407913,0,1⟩,
  ⟨35218731827207,9975407913,0,4⟩,
  ⟨35218731827209,9975407913,0,2⟩,
  ⟨35218765381639,9975407913,0,1⟩,
  ⟨35218765381641,9975407913,0,4⟩,
  ⟨35218765381643,9975407913,0,2⟩,
  ⟨36283883716613,9975407913,0,4⟩,
  ⟨36283883716615,9975407913,0,18⟩,
  ⟨36283883716617,9975407913,0,14⟩,
  ⟨36283883716619,9975407913,0,1⟩,
  ⟨36283917271047,9975407913,0,2⟩,
  ⟨36283917271049,9975407913,0,8⟩,
  ⟨36283917271051,9975407913,0,5⟩,
  ⟨36318243454983,9975407913,0,2⟩,
  ⟨36318243454985,9975407913,0,7⟩,
  ⟨36318243454987,9975407913,0,3⟩,
  ⟨36318277009417,9975407913,0,1⟩,
  ⟨36318277009419,9975407913,0,3⟩,
  ⟨36318277009421,9975407913,0,1⟩,
  ⟨1125899906842627,9975407913,0,1⟩,
  ⟨1125899906842629,9975407913,0,5⟩,
  ⟨1125899906842631,9975407913,0,5⟩,
  ⟨1125899940397061,9975407913,0,1⟩,
  ⟨1125899940397063,9975407913,0,5⟩,
  ⟨1125899940397065,9975407913,0,5⟩,
  ⟨1125934266580997,9975407913,0,1⟩,
  ⟨1125934266580999,9975407913,0,4⟩,
  ⟨1125934266581001,9975407913,0,2⟩,
  ⟨1125934300135431,9975407913,0,1⟩,
  ⟨1125934300135433,9975407913,0,4⟩,
  ⟨1125934300135435,9975407913,0,2⟩,
  ⟨1126999418470405,9975407913,0,1⟩,
  ⟨1126999418470407,9975407913,0,5⟩,
  ⟨1126999418470409,9975407913,0,5⟩,
  ⟨1127033778208775,9975407913,0,1⟩,
  ⟨1127033778208777,9975407913,0,4⟩,
  ⟨1127033778208779,9975407913,0,2⟩,
  ⟨1161084278931461,9975407913,0,2⟩,
  ⟨1161084278931463,9975407913,0,8⟩,
  ⟨1161084278931465,9975407913,0,5⟩,
  ⟨1161084312485895,9975407913,0,2⟩,
  ⟨1161084312485897,9975407913,0,8⟩,
  ⟨1161084312485899,9975407913,0,5⟩,
  ⟨1161118638669831,9975407913,0,1⟩,
  ⟨1161118638669833,9975407913,0,3⟩,
  ⟨1161118638669835,9975407913,0,1⟩,
  ⟨1161118672224265,9975407913,0,1⟩,
  ⟨1161118672224267,9975407913,0,3⟩,
  ⟨1161118672224269,9975407913,0,1⟩,
  ⟨1162183790559239,9975407913,0,2⟩,
  ⟨1162183790559241,9975407913,0,8⟩,
  ⟨1162183790559243,9975407913,0,5⟩,
  ⟨1162218150297609,9975407913,0,1⟩,
  ⟨1162218150297611,9975407913,0,3⟩,
  ⟨1162218150297613,9975407913,0,1⟩,
  ⟨36028797018963971,9975407913,0,1⟩,
  ⟨36028797018963973,9975407913,0,5⟩,
  ⟨36028797018963975,9975407913,0,5⟩,
  ⟨36028797018963977,9975407913,0,1⟩,
  ⟨36028797052518405,9975407913,0,1⟩,
  ⟨36028797052518407,9975407913,0,5⟩,
  ⟨36028797052518409,9975407913,0,5⟩,
  ⟨36028797052518411,9975407913,0,1⟩,
  ⟨36028831378702341,9975407913,0,1⟩,
  ⟨36028831378702343,9975407913,0,4⟩,
  ⟨36028831378702345,9975407913,0,2⟩,
  ⟨36028831412256775,9975407913,0,1⟩,
  ⟨36028831412256777,9975407913,0,4⟩,
  ⟨36028831412256779,9975407913,0,2⟩,
  ⟨36029896530591749,9975407913,0,2⟩,
  ⟨36029896530591751,9975407913,0,9⟩,
  ⟨36029896530591753,9975407913,0,8⟩,
  ⟨36029896530591755,9975407913,0,1⟩,
  ⟨36029896564146183,9975407913,0,1⟩,
  ⟨36029896564146185,9975407913,0,4⟩,
  ⟨36029896564146187,9975407913,0,3⟩,
  ⟨36029930890330119,9975407913,0,2⟩,
  ⟨36029930890330121,9975407913,0,7⟩,
  ⟨36029930890330123,9975407913,0,3⟩,
  ⟨36029930923884553,9975407913,0,1⟩,
  ⟨36029930923884555,9975407913,0,3⟩,
  ⟨36029930923884557,9975407913,0,1⟩,
  ⟨36063981391052805,9975407913,0,2⟩,
  ⟨36063981391052807,9975407913,0,8⟩,
  ⟨36063981391052809,9975407913,0,4⟩,
  ⟨36063981424607239,9975407913,0,2⟩,
  ⟨36063981424607241,9975407913,0,8⟩,
  ⟨36063981424607243,9975407913,0,4⟩,
  ⟨36064015750791175,9975407913,0,1⟩,
  ⟨36064015750791177,9975407913,0,3⟩,
  ⟨36064015784345609,9975407913,0,1⟩,
  ⟨36064015784345611,9975407913,0,3⟩,
  ⟨36065080902680583,9975407913,0,4⟩,
  ⟨36065080902680585,9975407913,0,14⟩,
  ⟨36065080902680587,9975407913,0,6⟩,
  ⟨36065080936235017,9975407913,0,2⟩,
  ⟨36065080936235019,9975407913,0,6⟩,
  ⟨36065080936235021,9975407913,0,2⟩,
  ⟨36065115262418953,9975407913,0,2⟩,
  ⟨36065115262418955,9975407913,0,5⟩,
  ⟨36065115295973387,9975407913,0,1⟩,
  ⟨36065115295973389,9975407913,0,2⟩,
  ⟨37154696925806597,9975407913,0,1⟩,
  ⟨37154696925806599,9975407913,0,4⟩,
  ⟨37154696925806601,9975407913,0,3⟩,
  ⟨37154696959361031,9975407913,0,1⟩,
  ⟨37154696959361033,9975407913,0,4⟩,
  ⟨37154696959361035,9975407913,0,3⟩,
  ⟨37154731285544967,9975407913,0,1⟩,
  ⟨37154731285544969,9975407913,0,3⟩,
  ⟨37154731285544971,9975407913,0,1⟩,
  ⟨37154731319099401,9975407913,0,1⟩,
  ⟨37154731319099403,9975407913,0,3⟩,
  ⟨37154731319099405,9975407913,0,1⟩,
  ⟨37155796437434375,9975407913,0,1⟩,
  ⟨37155796437434377,9975407913,0,4⟩,
  ⟨37155796437434379,9975407913,0,3⟩,
  ⟨37155830797172745,9975407913,0,1⟩,
  ⟨37155830797172747,9975407913,0,3⟩,
  ⟨37155830797172749,9975407913,0,1⟩,
  ⟨37189881297895431,9975407913,0,2⟩,
  ⟨37189881297895433,9975407913,0,6⟩,
  ⟨37189881297895435,9975407913,0,2⟩,
  ⟨37189881331449865,9975407913,0,2⟩,
  ⟨37189881331449867,9975407913,0,6⟩,
  ⟨37189881331449869,9975407913,0,2⟩,
  ⟨37189915657633801,9975407913,0,1⟩,
  ⟨37189915657633803,9975407913,0,2⟩,
  ⟨37189915691188235,9975407913,0,1⟩,
  ⟨37189915691188237,9975407913,0,2⟩,
  ⟨37190980809523209,9975407913,0,2⟩,
  ⟨37190980809523211,9975407913,0,6⟩,
  ⟨37190980809523213,9975407913,0,2⟩,
  ⟨37191015169261579,9975407913,0,1⟩,
  ⟨37191015169261581,9975407913,0,2⟩,
  ⟨2305843009213693957,9975407913,0,1⟩,
  ⟨2305843009213693959,9975407913,0,4⟩,
  ⟨2305843009213693961,9975407913,0,3⟩,
  ⟨2305843009247248391,9975407913,0,1⟩,
  ⟨2305843009247248393,9975407913,0,4⟩,
  ⟨2305843009247248395,9975407913,0,3⟩,
  ⟨2305843043573432327,9975407913,0,1⟩,
  ⟨2305843043573432329,9975407913,0,3⟩,
  ⟨2305843043573432331,9975407913,0,1⟩,
  ⟨2305843043606986761,9975407913,0,1⟩,
  ⟨2305843043606986763,9975407913,0,3⟩,
  ⟨2305843043606986765,9975407913,0,1⟩,
  ⟨2305844108725321735,9975407913,0,1⟩,
  ⟨2305844108725321737,9975407913,0,4⟩,
  ⟨2305844108725321739,9975407913,0,3⟩,
  ⟨2305844143085060105,9975407913,0,1⟩,
  ⟨2305844143085060107,9975407913,0,3⟩,
  ⟨2305844143085060109,9975407913,0,1⟩,
  ⟨2305878193585782791,9975407913,0,2⟩,
  ⟨2305878193585782793,9975407913,0,6⟩,
  ⟨2305878193585782795,9975407913,0,2⟩,
  ⟨2305878193619337225,9975407913,0,2⟩,
  ⟨2305878193619337227,9975407913,0,6⟩,
  ⟨2305878193619337229,9975407913,0,2⟩,
  ⟨2305878227945521161,9975407913,0,1⟩,
  ⟨2305878227945521163,9975407913,0,2⟩,
  ⟨2305878227979075595,9975407913,0,1⟩,
  ⟨2305878227979075597,9975407913,0,2⟩,
  ⟨2305879293097410569,9975407913,0,2⟩,
  ⟨2305879293097410571,9975407913,0,6⟩,
  ⟨2305879293097410573,9975407913,0,2⟩,
  ⟨2305879327457148939,9975407913,0,1⟩,
  ⟨2305879327457148941,9975407913,0,2⟩,
  ⟨36893488147419103235,9975407913,0,1⟩,
  ⟨36893488147419103237,9975407913,0,5⟩,
  ⟨36893488147419103239,9975407913,0,5⟩,
  ⟨36893488147419103241,9975407913,0,1⟩,
  ⟨36893488147452657669,9975407913,0,1⟩,
  ⟨36893488147452657671,9975407913,0,5⟩,
  ⟨36893488147452657673,9975407913,0,5⟩,
  ⟨36893488147452657675,9975407913,0,1⟩,
  ⟨36893488181778841605,9975407913,0,1⟩,
  ⟨36893488181778841607,9975407913,0,4⟩,
  ⟨36893488181778841609,9975407913,0,2⟩,
  ⟨36893488181812396039,9975407913,0,1⟩,
  ⟨36893488181812396041,9975407913,0,4⟩,
  ⟨36893488181812396043,9975407913,0,2⟩,
  ⟨36893489246930731013,9975407913,0,2⟩,
  ⟨36893489246930731015,9975407913,0,9⟩,
  ⟨36893489246930731017,9975407913,0,8⟩,
  ⟨36893489246930731019,9975407913,0,1⟩,
  ⟨36893489246964285447,9975407913,0,1⟩,
  ⟨36893489246964285449,9975407913,0,4⟩,
  ⟨36893489246964285451,9975407913,0,3⟩,
  ⟨36893489281290469383,9975407913,0,2⟩,
  ⟨36893489281290469385,9975407913,0,7⟩,
  ⟨36893489281290469387,9975407913,0,3⟩,
  ⟨36893489281324023817,9975407913,0,1⟩,
  ⟨36893489281324023819,9975407913,0,3⟩,
  ⟨36893489281324023821,9975407913,0,1⟩,
  ⟨36893523331791192069,9975407913,0,1⟩,
  ⟨36893523331791192071,9975407913,0,4⟩,
  ⟨36893523331791192073,9975407913,0,2⟩,
  ⟨36893523331824746503,9975407913,0,1⟩,
  ⟨36893523331824746505,9975407913,0,4⟩,
  ⟨36893523331824746507,9975407913,0,2⟩,
  ⟨36893524431302819847,9975407913,0,2⟩,
  ⟨36893524431302819849,9975407913,0,7⟩,
  ⟨36893524431302819851,9975407913,0,3⟩,
  ⟨36893524431336374281,9975407913,0,1⟩,
  ⟨36893524431336374283,9975407913,0,3⟩,
  ⟨36893524431336374285,9975407913,0,1⟩,
  ⟨36894614047325945861,9975407913,0,1⟩,
  ⟨36894614047325945863,9975407913,0,4⟩,
  ⟨36894614047325945865,9975407913,0,3⟩,
  ⟨36894614047359500295,9975407913,0,1⟩,
  ⟨36894614047359500297,9975407913,0,4⟩,
  ⟨36894614047359500299,9975407913,0,3⟩,
  ⟨36894614081685684231,9975407913,0,1⟩,
  ⟨36894614081685684233,9975407913,0,3⟩,
  ⟨36894614081685684235,9975407913,0,1⟩,
  ⟨36894614081719238665,9975407913,0,1⟩,
  ⟨36894614081719238667,9975407913,0,3⟩,
  ⟨36894614081719238669,9975407913,0,1⟩,
  ⟨36894615146837573639,9975407913,0,1⟩,
  ⟨36894615146837573641,9975407913,0,4⟩,
  ⟨36894615146837573643,9975407913,0,3⟩,
  ⟨36894615181197312009,9975407913,0,1⟩,
  ⟨36894615181197312011,9975407913,0,3⟩,
  ⟨36894615181197312013,9975407913,0,1⟩,
  ⟨36894649231698034695,9975407913,0,1⟩,
  ⟨36894649231698034697,9975407913,0,3⟩,
  ⟨36894649231698034699,9975407913,0,1⟩,
  ⟨36894649231731589129,9975407913,0,1⟩,
  ⟨36894649231731589131,9975407913,0,3⟩,
  ⟨36894649231731589133,9975407913,0,1⟩,
  ⟨36894650331209662473,9975407913,0,1⟩,
  ⟨36894650331209662475,9975407913,0,3⟩,
  ⟨36894650331209662477,9975407913,0,1⟩,
  ⟨36929516944438067205,9975407913,0,1⟩,
  ⟨36929516944438067207,9975407913,0,4⟩,
  ⟨36929516944438067209,9975407913,0,2⟩,
  ⟨36929516944471621639,9975407913,0,1⟩,
  ⟨36929516944471621641,9975407913,0,4⟩,
  ⟨36929516944471621643,9975407913,0,2⟩,
  ⟨36929516978797805575,9975407913,0,1⟩,
  ⟨36929516978797805577,9975407913,0,3⟩,
  ⟨36929516978831360009,9975407913,0,1⟩,
  ⟨36929516978831360011,9975407913,0,3⟩,
  ⟨36929518043949694983,9975407913,0,2⟩,
  ⟨36929518043949694985,9975407913,0,7⟩,
  ⟨36929518043949694987,9975407913,0,3⟩,
  ⟨36929518043983249417,9975407913,0,1⟩,
  ⟨36929518043983249419,9975407913,0,3⟩,
  ⟨36929518043983249421,9975407913,0,1⟩,
  ⟨36929518078309433353,9975407913,0,2⟩,
  ⟨36929518078309433355,9975407913,0,5⟩,
  ⟨36929518078342987787,9975407913,0,1⟩,
  ⟨36929518078342987789,9975407913,0,2⟩,
  ⟨36929552128810156039,9975407913,0,1⟩,
  ⟨36929552128810156041,9975407913,0,3⟩,
  ⟨36929552128843710473,9975407913,0,1⟩,
  ⟨36929552128843710475,9975407913,0,3⟩,
  ⟨36929553228321783817,9975407913,0,2⟩,
  ⟨36929553228321783819,9975407913,0,5⟩,
  ⟨36929553228355338251,9975407913,0,1⟩,
  ⟨36929553228355338253,9975407913,0,2⟩,
  ⟨36930642844344909831,9975407913,0,1⟩,
  ⟨36930642844344909833,9975407913,0,3⟩,
  ⟨36930642844344909835,9975407913,0,1⟩,
  ⟨36930642844378464265,9975407913,0,1⟩,
  ⟨36930642844378464267,9975407913,0,3⟩,
  ⟨36930642844378464269,9975407913,0,1⟩,
  ⟨36930642878704648201,9975407913,0,1⟩,
  ⟨36930642878704648203,9975407913,0,2⟩,
  ⟨36930642878738202635,9975407913,0,1⟩,
  ⟨36930642878738202637,9975407913,0,2⟩,
  ⟨36930643943856537609,9975407913,0,1⟩,
  ⟨36930643943856537611,9975407913,0,3⟩,
  ⟨36930643943856537613,9975407913,0,1⟩,
  ⟨36930643978216275979,9975407913,0,1⟩,
  ⟨36930643978216275981,9975407913,0,2⟩,
  ⟨36930678028716998665,9975407913,0,1⟩,
  ⟨36930678028716998667,9975407913,0,2⟩,
  ⟨36930678028750553099,9975407913,0,1⟩,
  ⟨36930678028750553101,9975407913,0,2⟩,
  ⟨36930679128228626443,9975407913,0,1⟩,
  ⟨36930679128228626445,9975407913,0,2⟩,
  ⟨39199331156632797191,9975407913,0,1⟩,
  ⟨39199331156632797193,9975407913,0,3⟩,
  ⟨39199331156632797195,9975407913,0,1⟩,
  ⟨39199331156666351625,9975407913,0,1⟩,
  ⟨39199331156666351627,9975407913,0,3⟩,
  ⟨39199331156666351629,9975407913,0,1⟩,
  ⟨39199331190992535561,9975407913,0,1⟩,
  ⟨39199331190992535563,9975407913,0,2⟩,
  ⟨39199331191026089995,9975407913,0,1⟩,
  ⟨39199331191026089997,9975407913,0,2⟩,
  ⟨39199332256144424969,9975407913,0,1⟩,
  ⟨39199332256144424971,9975407913,0,3⟩,
  ⟨39199332256144424973,9975407913,0,1⟩,
  ⟨39199332290504163339,9975407913,0,1⟩,
  ⟨39199332290504163341,9975407913,0,2⟩,
  ⟨39199366341004886025,9975407913,0,1⟩,
  ⟨39199366341004886027,9975407913,0,2⟩,
  ⟨39199366341038440459,9975407913,0,1⟩,
  ⟨39199366341038440461,9975407913,0,2⟩,
  ⟨39199367440516513803,9975407913,0,1⟩,
  ⟨39199367440516513805,9975407913,0,2⟩,
  ⟨1180591620717411303427,9975407913,0,1⟩,
  ⟨1180591620717411303429,9975407913,0,5⟩,
  ⟨1180591620717411303431,9975407913,0,5⟩,
  ⟨1180591620717411303433,9975407913,0,1⟩,
  ⟨1180591620717444857861,9975407913,0,1⟩,
  ⟨1180591620717444857863,9975407913,0,5⟩,
  ⟨1180591620717444857865,9975407913,0,5⟩,
  ⟨1180591620717444857867,9975407913,0,1⟩,
  ⟨1180591620751771041797,9975407913,0,1⟩,
  ⟨1180591620751771041799,9975407913,0,4⟩,
  ⟨1180591620751771041801,9975407913,0,2⟩,
  ⟨1180591620751804596231,9975407913,0,1⟩,
  ⟨1180591620751804596233,9975407913,0,4⟩,
  ⟨1180591620751804596235,9975407913,0,2⟩,
  ⟨1180591621816922931205,9975407913,0,2⟩,
  ⟨1180591621816922931207,9975407913,0,9⟩,
  ⟨1180591621816922931209,9975407913,0,8⟩,
  ⟨1180591621816922931211,9975407913,0,1⟩,
  ⟨1180591621816956485639,9975407913,0,1⟩,
  ⟨1180591621816956485641,9975407913,0,4⟩,
  ⟨1180591621816956485643,9975407913,0,3⟩,
  ⟨1180591621851282669575,9975407913,0,2⟩,
  ⟨1180591621851282669577,9975407913,0,7⟩,
  ⟨1180591621851282669579,9975407913,0,3⟩,
  ⟨1180591621851316224009,9975407913,0,1⟩,
  ⟨1180591621851316224011,9975407913,0,3⟩,
  ⟨1180591621851316224013,9975407913,0,1⟩,
  ⟨1180591655901783392261,9975407913,0,2⟩,
  ⟨1180591655901783392263,9975407913,0,8⟩,
  ⟨1180591655901783392265,9975407913,0,4⟩,
  ⟨1180591655901816946695,9975407913,0,2⟩,
  ⟨1180591655901816946697,9975407913,0,8⟩,
  ⟨1180591655901816946699,9975407913,0,4⟩,
  ⟨1180591655936143130631,9975407913,0,1⟩,
  ⟨1180591655936143130633,9975407913,0,3⟩,
  ⟨1180591655936176685065,9975407913,0,1⟩,
  ⟨1180591655936176685067,9975407913,0,3⟩,
  ⟨1180591657001295020039,9975407913,0,4⟩,
  ⟨1180591657001295020041,9975407913,0,14⟩,
  ⟨1180591657001295020043,9975407913,0,6⟩,
  ⟨1180591657001328574473,9975407913,0,2⟩,
  ⟨1180591657001328574475,9975407913,0,6⟩,
  ⟨1180591657001328574477,9975407913,0,2⟩,
  ⟨1180591657035654758409,9975407913,0,2⟩,
  ⟨1180591657035654758411,9975407913,0,5⟩,
  ⟨1180591657035688312843,9975407913,0,1⟩,
  ⟨1180591657035688312845,9975407913,0,2⟩,
  ⟨1180592746617318146053,9975407913,0,1⟩,
  ⟨1180592746617318146055,9975407913,0,4⟩,
  ⟨1180592746617318146057,9975407913,0,3⟩,
  ⟨1180592746617351700487,9975407913,0,1⟩,
  ⟨1180592746617351700489,9975407913,0,4⟩,
  ⟨1180592746617351700491,9975407913,0,3⟩,
  ⟨1180592746651677884423,9975407913,0,1⟩,
  ⟨1180592746651677884425,9975407913,0,3⟩,
  ⟨1180592746651677884427,9975407913,0,1⟩,
  ⟨1180592746651711438857,9975407913,0,1⟩,
  ⟨1180592746651711438859,9975407913,0,3⟩,
  ⟨1180592746651711438861,9975407913,0,1⟩,
  ⟨1180592747716829773831,9975407913,0,1⟩,
  ⟨1180592747716829773833,9975407913,0,4⟩,
  ⟨1180592747716829773835,9975407913,0,3⟩,
  ⟨1180592747751189512201,9975407913,0,1⟩,
  ⟨1180592747751189512203,9975407913,0,3⟩,
  ⟨1180592747751189512205,9975407913,0,1⟩,
  ⟨1180592781801690234887,9975407913,0,2⟩,
  ⟨1180592781801690234889,9975407913,0,6⟩,
  ⟨1180592781801690234891,9975407913,0,2⟩,
  ⟨1180592781801723789321,9975407913,0,2⟩,
  ⟨1180592781801723789323,9975407913,0,6⟩,
  ⟨1180592781801723789325,9975407913,0,2⟩,
  ⟨1180592781836049973257,9975407913,0,1⟩,
  ⟨1180592781836049973259,9975407913,0,2⟩,
  ⟨1180592781836083527691,9975407913,0,1⟩,
  ⟨1180592781836083527693,9975407913,0,2⟩,
  ⟨1180592782901201862665,9975407913,0,2⟩,
  ⟨1180592782901201862667,9975407913,0,6⟩,
  ⟨1180592782901201862669,9975407913,0,2⟩,
  ⟨1180592782935561601035,9975407913,0,1⟩,
  ⟨1180592782935561601037,9975407913,0,2⟩,
  ⟨1217485108864830406661,9975407913,0,1⟩,
  ⟨1217485108864830406663,9975407913,0,4⟩,
  ⟨1217485108864830406665,9975407913,0,2⟩,
  ⟨1217485108864863961095,9975407913,0,1⟩,
  ⟨1217485108864863961097,9975407913,0,4⟩,
  ⟨1217485108864863961099,9975407913,0,2⟩,
  ⟨1217485108899190145031,9975407913,0,1⟩,
  ⟨1217485108899190145033,9975407913,0,3⟩,
  ⟨1217485108899223699465,9975407913,0,1⟩,
  ⟨1217485108899223699467,9975407913,0,3⟩,
  ⟨1217485109964342034439,9975407913,0,2⟩,
  ⟨1217485109964342034441,9975407913,0,7⟩,
  ⟨1217485109964342034443,9975407913,0,3⟩,
  ⟨1217485109964375588873,9975407913,0,1⟩,
  ⟨1217485109964375588875,9975407913,0,3⟩,
  ⟨1217485109964375588877,9975407913,0,1⟩,
  ⟨1217485109998701772809,9975407913,0,2⟩,
  ⟨1217485109998701772811,9975407913,0,5⟩,
  ⟨1217485109998735327243,9975407913,0,1⟩,
  ⟨1217485109998735327245,9975407913,0,2⟩,
  ⟨1217485144049202495495,9975407913,0,1⟩,
  ⟨1217485144049202495497,9975407913,0,3⟩,
  ⟨1217485144049236049929,9975407913,0,1⟩,
  ⟨1217485144049236049931,9975407913,0,3⟩,
  ⟨1217485145148714123273,9975407913,0,2⟩,
  ⟨1217485145148714123275,9975407913,0,5⟩,
  ⟨1217485145148747677707,9975407913,0,1⟩,
  ⟨1217485145148747677709,9975407913,0,2⟩,
  ⟨1217486234764737249287,9975407913,0,1⟩,
  ⟨1217486234764737249289,9975407913,0,3⟩,
  ⟨1217486234764737249291,9975407913,0,1⟩,
  ⟨1217486234764770803721,9975407913,0,1⟩,
  ⟨1217486234764770803723,9975407913,0,3⟩,
  ⟨1217486234764770803725,9975407913,0,1⟩,
  ⟨1217486234799096987657,9975407913,0,1⟩,
  ⟨1217486234799096987659,9975407913,0,2⟩,
  ⟨1217486234799130542091,9975407913,0,1⟩,
  ⟨1217486234799130542093,9975407913,0,2⟩,
  ⟨1217486235864248877065,9975407913,0,1⟩,
  ⟨1217486235864248877067,9975407913,0,3⟩,
  ⟨1217486235864248877069,9975407913,0,1⟩,
  ⟨1217486235898608615435,9975407913,0,1⟩,
  ⟨1217486235898608615437,9975407913,0,2⟩,
  ⟨1217486269949109338121,9975407913,0,1⟩,
  ⟨1217486269949109338123,9975407913,0,2⟩,
  ⟨1217486269949142892555,9975407913,0,1⟩,
  ⟨1217486269949142892557,9975407913,0,2⟩,
  ⟨1217486271048620965899,9975407913,0,1⟩,
  ⟨1217486271048620965901,9975407913,0,2⟩,
  ⟨75557863725914323419141,9975407913,0,(-1)⟩,
  ⟨75557863725914323419143,9975407913,0,(-4)⟩,
  ⟨75557863725914323419145,9975407913,0,(-2)⟩,
  ⟨75557863725914356973575,9975407913,0,(-1)⟩,
  ⟨75557863725914356973577,9975407913,0,(-4)⟩,
  ⟨75557863725914356973579,9975407913,0,(-2)⟩,
  ⟨75557863725948683157511,9975407913,0,(-1)⟩,
  ⟨75557863725948683157513,9975407913,0,(-3)⟩,
  ⟨75557863725948716711945,9975407913,0,(-1)⟩,
  ⟨75557863725948716711947,9975407913,0,(-3)⟩,
  ⟨75557863727013835046919,9975407913,0,(-2)⟩,
  ⟨75557863727013835046921,9975407913,0,(-7)⟩,
  ⟨75557863727013835046923,9975407913,0,(-3)⟩,
  ⟨75557863727013868601353,9975407913,0,(-1)⟩,
  ⟨75557863727013868601355,9975407913,0,(-3)⟩,
  ⟨75557863727013868601357,9975407913,0,(-1)⟩,
  ⟨75557863727048194785289,9975407913,0,(-2)⟩,
  ⟨75557863727048194785291,9975407913,0,(-5)⟩,
  ⟨75557863727048228339723,9975407913,0,(-1)⟩,
  ⟨75557863727048228339725,9975407913,0,(-2)⟩,
  ⟨75557863761098695507975,9975407913,0,(-1)⟩,
  ⟨75557863761098695507977,9975407913,0,(-3)⟩,
  ⟨75557863761098729062409,9975407913,0,(-1)⟩,
  ⟨75557863761098729062411,9975407913,0,(-3)⟩,
  ⟨75557863762198207135753,9975407913,0,(-2)⟩,
  ⟨75557863762198207135755,9975407913,0,(-5)⟩,
  ⟨75557863762198240690187,9975407913,0,(-1)⟩,
  ⟨75557863762198240690189,9975407913,0,(-2)⟩,
  ⟨75557864851814230261767,9975407913,0,(-1)⟩,
  ⟨75557864851814230261769,9975407913,0,(-3)⟩,
  ⟨75557864851814230261771,9975407913,0,(-1)⟩,
  ⟨75557864851814263816201,9975407913,0,(-1)⟩,
  ⟨75557864851814263816203,9975407913,0,(-3)⟩,
  ⟨75557864851814263816205,9975407913,0,(-1)⟩,
  ⟨75557864851848590000137,9975407913,0,(-1)⟩,
  ⟨75557864851848590000139,9975407913,0,(-2)⟩,
  ⟨75557864851848623554571,9975407913,0,(-1)⟩,
  ⟨75557864851848623554573,9975407913,0,(-2)⟩,
  ⟨75557864852913741889545,9975407913,0,(-1)⟩,
  ⟨75557864852913741889547,9975407913,0,(-3)⟩,
  ⟨75557864852913741889549,9975407913,0,(-1)⟩,
  ⟨75557864852948101627915,9975407913,0,(-1)⟩,
  ⟨75557864852948101627917,9975407913,0,(-2)⟩,
  ⟨75557864886998602350601,9975407913,0,(-1)⟩,
  ⟨75557864886998602350603,9975407913,0,(-2)⟩,
  ⟨75557864886998635905035,9975407913,0,(-1)⟩,
  ⟨75557864886998635905037,9975407913,0,(-2)⟩,
  ⟨75557864888098113978379,9975407913,0,(-1)⟩,
  ⟨75557864888098113978381,9975407913,0,(-2)⟩,
  ⟨35184372088839,9976456489,0,1⟩,
  ⟨35184405643273,9976456489,0,1⟩,
  ⟨36283883716617,9976456489,0,2⟩,
  ⟨36283917271051,9976456489,0,1⟩,
  ⟨1161084278931465,9976456489,0,1⟩,
  ⟨1161084312485899,9976456489,0,1⟩,
  ⟨1162183790559243,9976456489,0,1⟩,
  ⟨36063981391052809,9976456489,0,1⟩,
  ⟨36063981424607243,9976456489,0,1⟩,
  ⟨36065080902680587,9976456489,0,2⟩,
  ⟨36065080936235021,9976456489,0,1⟩,
  ⟨37189881297895435,9976456489,0,1⟩,
  ⟨37189881331449869,9976456489,0,1⟩,
  ⟨37190980809523213,9976456489,0,1⟩,
  ⟨2305878193585782795,9976456489,0,1⟩,
  ⟨2305878193619337229,9976456489,0,1⟩,
  ⟨2305879293097410573,9976456489,0,1⟩,
  ⟨1180591655901783392265,9976456489,0,1⟩,
  ⟨1180591655901816946699,9976456489,0,1⟩,
  ⟨1180591657001295020043,9976456489,0,2⟩,
  ⟨1180591657001328574477,9976456489,0,1⟩,
  ⟨1180592781801690234891,9976456489,0,1⟩,
  ⟨1180592781801723789325,9976456489,0,1⟩,
  ⟨1180592782901201862669,9976456489,0,1⟩,
  ⟨1152956688978935818,10007913769,0,1⟩,
  ⟨1152956689012490252,10007913769,0,1⟩,
  ⟨1152957788490563596,10007913769,0,1⟩,
  ⟨1152921504606846982,10008962345,0,1⟩,
  ⟨1152921504606846984,10008962345,0,1⟩,
  ⟨1152921504640401416,10008962345,0,1⟩,
  ⟨1152921504640401418,10008962345,0,1⟩,
  ⟨1152921538966585352,10008962345,0,1⟩,
  ⟨1152921539000139786,10008962345,0,1⟩,
  ⟨1152922604118474760,10008962345,0,1⟩,
  ⟨1152922604118474762,10008962345,0,1⟩,
  ⟨1152922638478213130,10008962345,0,1⟩,
  ⟨1152956688978935816,10008962345,0,2⟩,
  ⟨1152956688978935818,10008962345,0,1⟩,
  ⟨1152956689012490250,10008962345,0,2⟩,
  ⟨1152956689012490252,10008962345,0,1⟩,
  ⟨1152956723338674186,10008962345,0,1⟩,
  ⟨1152956723372228620,10008962345,0,1⟩,
  ⟨1152957788490563594,10008962345,0,2⟩,
  ⟨1152957788490563596,10008962345,0,1⟩,
  ⟨1152957822850301964,10008962345,0,1⟩,
  ⟨38046409652025950216,10008962345,0,1⟩,
  ⟨38046409652025950218,10008962345,0,1⟩,
  ⟨38046409652059504650,10008962345,0,1⟩,
  ⟨38046409652059504652,10008962345,0,1⟩,
  ⟨38046409686385688586,10008962345,0,1⟩,
  ⟨38046409686419243020,10008962345,0,1⟩,
  ⟨38046410751537577994,10008962345,0,1⟩,
  ⟨38046410751537577996,10008962345,0,1⟩,
  ⟨38046410785897316364,10008962345,0,1⟩,
  ⟨38046444836398039050,10008962345,0,1⟩,
  ⟨38046444836431593484,10008962345,0,1⟩,
  ⟨38046445935909666828,10008962345,0,1⟩,
  ⟨37780084784461768556552,11015595305,0,1⟩,
  ⟨37780084784461768556554,11015595305,0,1⟩,
  ⟨37780084784461802110986,11015595305,0,1⟩,
  ⟨37780084784461802110988,11015595305,0,1⟩,
  ⟨37780084784496128294922,11015595305,0,1⟩,
  ⟨37780084784496161849356,11015595305,0,1⟩,
  ⟨37780084785561280184330,11015595305,0,1⟩,
  ⟨37780084785561280184332,11015595305,0,1⟩,
  ⟨37780084785595639922700,11015595305,0,1⟩,
  ⟨37780084819646140645386,11015595305,0,1⟩,
  ⟨37780084819646174199820,11015595305,0,1⟩,
  ⟨37780084820745652273164,11015595305,0,1⟩,
  ⟨37780084819646140645386,11016643881,0,(-1)⟩,
  ⟨37780084819646174199820,11016643881,0,(-1)⟩,
  ⟨37780084820745652273164,11016643881,0,(-1)⟩,
  ⟨37778931862957161709573,11049149737,0,1⟩,
  ⟨37778931862957161709575,11049149737,0,3⟩,
  ⟨37778931862957161709577,11049149737,0,1⟩,
  ⟨37778931862957195264007,11049149737,0,1⟩,
  ⟨37778931862957195264009,11049149737,0,3⟩,
  ⟨37778931862957195264011,11049149737,0,1⟩,
  ⟨37778931862991521447943,11049149737,0,1⟩,
  ⟨37778931862991521447945,11049149737,0,2⟩,
  ⟨37778931862991555002377,11049149737,0,1⟩,
  ⟨37778931862991555002379,11049149737,0,2⟩,
  ⟨37778931864056673337351,11049149737,0,2⟩,
  ⟨37778931864056673337353,11049149737,0,5⟩,
  ⟨37778931864056673337355,11049149737,0,1⟩,
  ⟨37778931864056706891785,11049149737,0,1⟩,
  ⟨37778931864056706891787,11049149737,0,2⟩,
  ⟨37778931864091033075721,11049149737,0,2⟩,
  ⟨37778931864091033075723,11049149737,0,3⟩,
  ⟨37778931864091066630155,11049149737,0,1⟩,
  ⟨37778931864091066630157,11049149737,0,1⟩,
  ⟨37778931898141533798407,11049149737,0,1⟩,
  ⟨37778931898141533798409,11049149737,0,2⟩,
  ⟨37778931898141567352841,11049149737,0,1⟩,
  ⟨37778931898141567352843,11049149737,0,2⟩,
  ⟨37778931899241045426185,11049149737,0,2⟩,
  ⟨37778931899241045426187,11049149737,0,3⟩,
  ⟨37778931899241078980619,11049149737,0,1⟩,
  ⟨37778931899241078980621,11049149737,0,1⟩,
  ⟨37778932988857068552199,11049149737,0,1⟩,
  ⟨37778932988857068552201,11049149737,0,2⟩,
  ⟨37778932988857102106633,11049149737,0,1⟩,
  ⟨37778932988857102106635,11049149737,0,2⟩,
  ⟨37778932988891428290569,11049149737,0,1⟩,
  ⟨37778932988891428290571,11049149737,0,1⟩,
  ⟨37778932988891461845003,11049149737,0,1⟩,
  ⟨37778932988891461845005,11049149737,0,1⟩,
  ⟨37778932989956580179977,11049149737,0,1⟩,
  ⟨37778932989956580179979,11049149737,0,2⟩,
  ⟨37778932989990939918347,11049149737,0,1⟩,
  ⟨37778932989990939918349,11049149737,0,1⟩,
  ⟨37778933024041440641033,11049149737,0,1⟩,
  ⟨37778933024041440641035,11049149737,0,1⟩,
  ⟨37778933024041474195467,11049149737,0,1⟩,
  ⟨37778933024041474195469,11049149737,0,1⟩,
  ⟨37778933025140952268811,11049149737,0,1⟩,
  ⟨37778933025140952268813,11049149737,0,1⟩,
  ⟨37778931898141533798409,11050198313,0,1⟩,
  ⟨37778931898141567352843,11050198313,0,1⟩,
  ⟨37778931899241045426187,11050198313,0,2⟩,
  ⟨37778931899241078980621,11050198313,0,1⟩,
  ⟨37778933024041440641035,11050198313,0,1⟩,
  ⟨37778933024041474195469,11050198313,0,1⟩,
  ⟨37778933025140952268813,11050198313,0,1⟩],[0, 0, 0, 0, 26, 0, 25, 0, 0],false⟩
def pathBFirstSlackPureMemoNode32 : PureFullMemoNode := ⟨[0, 1, 2, 3, 4, 7, 8, 9, 10, 11],[0, 1, 2, 3, 4, 7, 8, 9, 10, 11],[⟨37778931898141533798408,10008996170,1,0⟩,
  ⟨37778931898141533798410,10008996170,2,0⟩,
  ⟨37778931898141567352842,10008996170,1,0⟩,
  ⟨37778931898141567352844,10008996170,1,0⟩,
  ⟨37778931899241045426186,10008996170,2,0⟩,
  ⟨37778931899241045426188,10008996170,3,0⟩,
  ⟨37778931899241078980620,10008996170,1,0⟩,
  ⟨37778931899241078980622,10008996170,1,0⟩,
  ⟨37778933024041440641034,10008996170,1,0⟩,
  ⟨37778933024041440641036,10008996170,2,0⟩,
  ⟨37778933024041474195468,10008996170,1,0⟩,
  ⟨37778933024041474195470,10008996170,1,0⟩,
  ⟨37778933025140952268812,10008996170,1,0⟩,
  ⟨37778933025140952268814,10008996170,1,0⟩,
  ⟨37778931899241045426188,10009028938,1,0⟩,
  ⟨37778931864056673337354,10010011978,1,0⟩,
  ⟨37778931864091033075724,10010011978,1,0⟩,
  ⟨37778931899241045426188,10010011978,1,0⟩,
  ⟨37778931862957161709572,10010044746,1,0⟩,
  ⟨37778931862957161709574,10010044746,6,0⟩,
  ⟨37778931862957161709576,10010044746,8,0⟩,
  ⟨37778931862957161709578,10010044746,2,0⟩,
  ⟨37778931862957195264006,10010044746,1,0⟩,
  ⟨37778931862957195264008,10010044746,5,0⟩,
  ⟨37778931862957195264010,10010044746,5,0⟩,
  ⟨37778931862957195264012,10010044746,1,0⟩,
  ⟨37778931862991521447942,10010044746,1,0⟩,
  ⟨37778931862991521447944,10010044746,5,0⟩,
  ⟨37778931862991521447946,10010044746,5,0⟩,
  ⟨37778931862991555002376,10010044746,1,0⟩,
  ⟨37778931862991555002378,10010044746,4,0⟩,
  ⟨37778931862991555002380,10010044746,3,0⟩,
  ⟨37778931864056673337350,10010044746,2,0⟩,
  ⟨37778931864056673337352,10010044746,10,0⟩,
  ⟨37778931864056673337354,10010044746,9,0⟩,
  ⟨37778931864056673337356,10010044746,1,0⟩,
  ⟨37778931864056706891784,10010044746,1,0⟩,
  ⟨37778931864056706891786,10010044746,4,0⟩,
  ⟨37778931864056706891788,10010044746,2,0⟩,
  ⟨37778931864091033075720,10010044746,2,0⟩,
  ⟨37778931864091033075722,10010044746,8,0⟩,
  ⟨37778931864091033075724,10010044746,5,0⟩,
  ⟨37778931864091066630154,10010044746,1,0⟩,
  ⟨37778931864091066630156,10010044746,3,0⟩,
  ⟨37778931864091066630158,10010044746,1,0⟩,
  ⟨37778931898141533798406,10010044746,1,0⟩,
  ⟨37778931898141533798408,10010044746,5,0⟩,
  ⟨37778931898141533798410,10010044746,5,0⟩,
  ⟨37778931898141567352840,10010044746,1,0⟩,
  ⟨37778931898141567352842,10010044746,4,0⟩,
  ⟨37778931898141567352844,10010044746,3,0⟩,
  ⟨37778931899241045426184,10010044746,2,0⟩,
  ⟨37778931899241045426186,10010044746,8,0⟩,
  ⟨37778931899241045426188,10010044746,5,0⟩,
  ⟨37778931899241078980618,10010044746,1,0⟩,
  ⟨37778931899241078980620,10010044746,3,0⟩,
  ⟨37778931899241078980622,10010044746,1,0⟩,
  ⟨37778932988857068552198,10010044746,1,0⟩,
  ⟨37778932988857068552200,10010044746,5,0⟩,
  ⟨37778932988857068552202,10010044746,4,0⟩,
  ⟨37778932988857102106632,10010044746,1,0⟩,
  ⟨37778932988857102106634,10010044746,4,0⟩,
  ⟨37778932988857102106636,10010044746,2,0⟩,
  ⟨37778932988891428290568,10010044746,1,0⟩,
  ⟨37778932988891428290570,10010044746,4,0⟩,
  ⟨37778932988891428290572,10010044746,2,0⟩,
  ⟨37778932988891461845002,10010044746,1,0⟩,
  ⟨37778932988891461845004,10010044746,3,0⟩,
  ⟨37778932988891461845006,10010044746,1,0⟩,
  ⟨37778932989956580179976,10010044746,1,0⟩,
  ⟨37778932989956580179978,10010044746,4,0⟩,
  ⟨37778932989956580179980,10010044746,2,0⟩,
  ⟨37778932989990939918346,10010044746,1,0⟩,
  ⟨37778932989990939918348,10010044746,3,0⟩,
  ⟨37778932989990939918350,10010044746,1,0⟩,
  ⟨37778933024041440641032,10010044746,1,0⟩,
  ⟨37778933024041440641034,10010044746,4,0⟩,
  ⟨37778933024041440641036,10010044746,2,0⟩,
  ⟨37778933024041474195466,10010044746,1,0⟩,
  ⟨37778933024041474195468,10010044746,3,0⟩,
  ⟨37778933024041474195470,10010044746,1,0⟩,
  ⟨37778933025140952268810,10010044746,1,0⟩,
  ⟨37778933025140952268812,10010044746,3,0⟩,
  ⟨37778933025140952268814,10010044746,1,0⟩,
  ⟨37778931864056673337354,10010077514,1,0⟩,
  ⟨37778931864091033075724,10010077514,1,0⟩,
  ⟨37778931899241045426188,10010077514,1,0⟩,
  ⟨37780084819646140645385,10042550602,(-1),0⟩,
  ⟨37780084819646140645387,10042550602,(-2),0⟩,
  ⟨37780084819646174199819,10042550602,(-1),0⟩,
  ⟨37780084819646174199821,10042550602,(-1),0⟩,
  ⟨37780084820745652273163,10042550602,(-1),0⟩,
  ⟨37780084820745652273165,10042550602,(-1),0⟩,
  ⟨37780084820745652273163,10042583370,1,0⟩,
  ⟨37780084820745652273165,10042583370,1,0⟩,
  ⟨37780084784461768556551,10043599178,1,0⟩,
  ⟨37780084784461768556553,10043599178,4,0⟩,
  ⟨37780084784461768556555,10043599178,2,0⟩,
  ⟨37780084784461802110985,10043599178,1,0⟩,
  ⟨37780084784461802110987,10043599178,3,0⟩,
  ⟨37780084784461802110989,10043599178,1,0⟩,
  ⟨37780084784496128294921,10043599178,1,0⟩,
  ⟨37780084784496128294923,10043599178,3,0⟩,
  ⟨37780084784496161849355,10043599178,1,0⟩,
  ⟨37780084784496161849357,10043599178,2,0⟩,
  ⟨37780084785561280184329,10043599178,1,0⟩,
  ⟨37780084785561280184331,10043599178,3,0⟩,
  ⟨37780084785561280184333,10043599178,1,0⟩,
  ⟨37780084785595639922699,10043599178,1,0⟩,
  ⟨37780084785595639922701,10043599178,2,0⟩,
  ⟨37780084819646140645385,10043599178,1,0⟩,
  ⟨37780084819646140645387,10043599178,3,0⟩,
  ⟨37780084819646174199819,10043599178,1,0⟩,
  ⟨37780084819646174199821,10043599178,2,0⟩,
  ⟨37780084820745652273163,10043599178,1,0⟩,
  ⟨37780084820745652273165,10043599178,2,0⟩,
  ⟨37780084785561280184331,10043631946,1,0⟩,
  ⟨37780084785595639922701,10043631946,1,0⟩,
  ⟨37780084820745652273165,10043631946,1,0⟩,
  ⟨1152922604118474761,11050199370,1,0⟩,
  ⟨1152922638478213131,11050199370,1,0⟩,
  ⟨1152957788490563595,11050199370,2,0⟩,
  ⟨1152957822850301965,11050199370,1,0⟩,
  ⟨38046410751537577995,11050199370,1,0⟩,
  ⟨38046410785897316365,11050199370,1,0⟩,
  ⟨38046445935909666829,11050199370,1,0⟩,
  ⟨1152921504606846981,11050232138,1,0⟩,
  ⟨1152921504606846983,11050232138,4,0⟩,
  ⟨1152921504606846985,11050232138,2,0⟩,
  ⟨1152921504640401415,11050232138,1,0⟩,
  ⟨1152921504640401417,11050232138,3,0⟩,
  ⟨1152921504640401419,11050232138,1,0⟩,
  ⟨1152921538966585351,11050232138,1,0⟩,
  ⟨1152921538966585353,11050232138,3,0⟩,
  ⟨1152921539000139785,11050232138,1,0⟩,
  ⟨1152921539000139787,11050232138,2,0⟩,
  ⟨1152922604118474759,11050232138,1,0⟩,
  ⟨1152922604118474761,11050232138,3,0⟩,
  ⟨1152922604118474763,11050232138,1,0⟩,
  ⟨1152922638478213129,11050232138,1,0⟩,
  ⟨1152922638478213131,11050232138,2,0⟩,
  ⟨1152956688978935815,11050232138,2,0⟩,
  ⟨1152956688978935817,11050232138,7,0⟩,
  ⟨1152956688978935819,11050232138,2,0⟩,
  ⟨1152956689012490249,11050232138,2,0⟩,
  ⟨1152956689012490251,11050232138,5,0⟩,
  ⟨1152956689012490253,11050232138,1,0⟩,
  ⟨1152956723338674185,11050232138,1,0⟩,
  ⟨1152956723338674187,11050232138,3,0⟩,
  ⟨1152956723372228619,11050232138,1,0⟩,
  ⟨1152956723372228621,11050232138,2,0⟩,
  ⟨1152957788490563593,11050232138,2,0⟩,
  ⟨1152957788490563595,11050232138,5,0⟩,
  ⟨1152957788490563597,11050232138,1,0⟩,
  ⟨1152957822850301963,11050232138,1,0⟩,
  ⟨1152957822850301965,11050232138,2,0⟩,
  ⟨38046409652025950215,11050232138,1,0⟩,
  ⟨38046409652025950217,11050232138,4,0⟩,
  ⟨38046409652025950219,11050232138,2,0⟩,
  ⟨38046409652059504649,11050232138,1,0⟩,
  ⟨38046409652059504651,11050232138,3,0⟩,
  ⟨38046409652059504653,11050232138,1,0⟩,
  ⟨38046409686385688585,11050232138,1,0⟩,
  ⟨38046409686385688587,11050232138,3,0⟩,
  ⟨38046409686419243019,11050232138,1,0⟩,
  ⟨38046409686419243021,11050232138,2,0⟩,
  ⟨38046410751537577993,11050232138,1,0⟩,
  ⟨38046410751537577995,11050232138,3,0⟩,
  ⟨38046410751537577997,11050232138,1,0⟩,
  ⟨38046410785897316363,11050232138,1,0⟩,
  ⟨38046410785897316365,11050232138,2,0⟩,
  ⟨38046444836398039049,11050232138,1,0⟩,
  ⟨38046444836398039051,11050232138,3,0⟩,
  ⟨38046444836431593483,11050232138,1,0⟩,
  ⟨38046444836431593485,11050232138,2,0⟩,
  ⟨38046445935909666827,11050232138,1,0⟩,
  ⟨38046445935909666829,11050232138,2,0⟩,
  ⟨1152957788490563595,11051247946,(-1),0⟩,
  ⟨1152956688978935817,11051280714,1,0⟩,
  ⟨1152956688978935819,11051280714,2,0⟩,
  ⟨1152956689012490251,11051280714,1,0⟩,
  ⟨1152956689012490253,11051280714,1,0⟩,
  ⟨1152957788490563595,11051280714,1,0⟩,
  ⟨1152957788490563597,11051280714,1,0⟩,
  ⟨35184372088838,11082737994,1,0⟩,
  ⟨35184372088840,11082737994,2,0⟩,
  ⟨35184405643272,11082737994,1,0⟩,
  ⟨35184405643274,11082737994,1,0⟩,
  ⟨36283883716616,11082737994,2,0⟩,
  ⟨36283883716618,11082737994,3,0⟩,
  ⟨36283917271050,11082737994,1,0⟩,
  ⟨36283917271052,11082737994,1,0⟩,
  ⟨1161084278931464,11082737994,1,0⟩,
  ⟨1161084278931466,11082737994,2,0⟩,
  ⟨1161084312485898,11082737994,1,0⟩,
  ⟨1161084312485900,11082737994,1,0⟩,
  ⟨1162183790559242,11082737994,1,0⟩,
  ⟨1162183790559244,11082737994,1,0⟩,
  ⟨36063981391052808,11082737994,1,0⟩,
  ⟨36063981391052810,11082737994,2,0⟩,
  ⟨36063981424607242,11082737994,1,0⟩,
  ⟨36063981424607244,11082737994,1,0⟩,
  ⟨36065080902680586,11082737994,2,0⟩,
  ⟨36065080902680588,11082737994,3,0⟩,
  ⟨36065080936235020,11082737994,1,0⟩,
  ⟨36065080936235022,11082737994,1,0⟩,
  ⟨37189881297895434,11082737994,1,0⟩,
  ⟨37189881297895436,11082737994,2,0⟩,
  ⟨37189881331449868,11082737994,1,0⟩,
  ⟨37189881331449870,11082737994,1,0⟩,
  ⟨37190980809523212,11082737994,1,0⟩,
  ⟨37190980809523214,11082737994,1,0⟩,
  ⟨2305878193585782794,11082737994,1,0⟩,
  ⟨2305878193585782796,11082737994,2,0⟩,
  ⟨2305878193619337228,11082737994,1,0⟩,
  ⟨2305878193619337230,11082737994,1,0⟩,
  ⟨2305879293097410572,11082737994,1,0⟩,
  ⟨2305879293097410574,11082737994,1,0⟩,
  ⟨1180591655901783392264,11082737994,1,0⟩,
  ⟨1180591655901783392266,11082737994,2,0⟩,
  ⟨1180591655901816946698,11082737994,1,0⟩,
  ⟨1180591655901816946700,11082737994,1,0⟩,
  ⟨1180591657001295020042,11082737994,2,0⟩,
  ⟨1180591657001295020044,11082737994,3,0⟩,
  ⟨1180591657001328574476,11082737994,1,0⟩,
  ⟨1180591657001328574478,11082737994,1,0⟩,
  ⟨1180592781801690234890,11082737994,1,0⟩,
  ⟨1180592781801690234892,11082737994,2,0⟩,
  ⟨1180592781801723789324,11082737994,1,0⟩,
  ⟨1180592781801723789326,11082737994,1,0⟩,
  ⟨1180592782901201862668,11082737994,1,0⟩,
  ⟨1180592782901201862670,11082737994,1,0⟩,
  ⟨36283883716618,11082770762,1,0⟩,
  ⟨36065080902680588,11082770762,1,0⟩,
  ⟨1180591657001295020044,11082770762,1,0⟩,
  ⟨1099511627782,11083753802,1,0⟩,
  ⟨1099511627784,11083753802,2,0⟩,
  ⟨1133871366152,11083753802,1,0⟩,
  ⟨1133871366154,11083753802,2,0⟩,
  ⟨36283883716616,11083753802,2,0⟩,
  ⟨36283883716618,11083753802,3,0⟩,
  ⟨36318243454986,11083753802,1,0⟩,
  ⟨36318243454988,11083753802,1,0⟩,
  ⟨36029896530591752,11083753802,1,0⟩,
  ⟨36029896530591754,11083753802,1,0⟩,
  ⟨36029930890330122,11083753802,1,0⟩,
  ⟨36029930890330124,11083753802,1,0⟩,
  ⟨36065080902680586,11083753802,2,0⟩,
  ⟨36065080902680588,11083753802,1,0⟩,
  ⟨36065115262418956,11083753802,1,0⟩,
  ⟨36893489246930731016,11083753802,1,0⟩,
  ⟨36893489246930731018,11083753802,1,0⟩,
  ⟨36893489281290469386,11083753802,1,0⟩,
  ⟨36893489281290469388,11083753802,1,0⟩,
  ⟨36893524431302819850,11083753802,1,0⟩,
  ⟨36893524431302819852,11083753802,1,0⟩,
  ⟨36929518043949694986,11083753802,1,0⟩,
  ⟨36929518078309433356,11083753802,1,0⟩,
  ⟨36929553228321783820,11083753802,1,0⟩,
  ⟨1180591621816922931208,11083753802,1,0⟩,
  ⟨1180591621816922931210,11083753802,1,0⟩,
  ⟨1180591621851282669578,11083753802,1,0⟩,
  ⟨1180591621851282669580,11083753802,1,0⟩,
  ⟨1180591657001295020042,11083753802,2,0⟩,
  ⟨1180591657001295020044,11083753802,1,0⟩,
  ⟨1180591657035654758412,11083753802,1,0⟩,
  ⟨1217485109964342034442,11083753802,1,0⟩,
  ⟨1217485109998701772812,11083753802,1,0⟩,
  ⟨1217485145148714123276,11083753802,1,0⟩,
  ⟨75557863727013835046922,11083753802,(-1),0⟩,
  ⟨75557863727048194785292,11083753802,(-1),0⟩,
  ⟨75557863762198207135756,11083753802,(-1),0⟩,
  ⟨0,11083786570,1,0⟩,
  ⟨2,11083786570,9,0⟩,
  ⟨4,11083786570,24,0⟩,
  ⟨6,11083786570,20,0⟩,
  ⟨8,11083786570,4,0⟩,
  ⟨33554434,11083786570,1,0⟩,
  ⟨33554436,11083786570,8,0⟩,
  ⟨33554438,11083786570,18,0⟩,
  ⟨33554440,11083786570,12,0⟩,
  ⟨33554442,11083786570,2,0⟩,
  ⟨34359738370,11083786570,1,0⟩,
  ⟨34359738372,11083786570,8,0⟩,
  ⟨34359738374,11083786570,18,0⟩,
  ⟨34359738376,11083786570,10,0⟩,
  ⟨34393292804,11083786570,1,0⟩,
  ⟨34393292806,11083786570,7,0⟩,
  ⟨34393292808,11083786570,13,0⟩,
  ⟨34393292810,11083786570,6,0⟩,
  ⟨1099511627778,11083786570,2,0⟩,
  ⟨1099511627780,11083786570,16,0⟩,
  ⟨1099511627782,11083786570,36,0⟩,
  ⟨1099511627784,11083786570,22,0⟩,
  ⟨1099511627786,11083786570,2,0⟩,
  ⟨1099545182212,11083786570,1,0⟩,
  ⟨1099545182214,11083786570,7,0⟩,
  ⟨1099545182216,11083786570,13,0⟩,
  ⟨1099545182218,11083786570,5,0⟩,
  ⟨1133871366148,11083786570,2,0⟩,
  ⟨1133871366150,11083786570,14,0⟩,
  ⟨1133871366152,11083786570,26,0⟩,
  ⟨1133871366154,11083786570,10,0⟩,
  ⟨1133904920582,11083786570,1,0⟩,
  ⟨1133904920584,11083786570,6,0⟩,
  ⟨1133904920586,11083786570,9,0⟩,
  ⟨1133904920588,11083786570,2,0⟩,
  ⟨35184372088834,11083786570,2,0⟩,
  ⟨35184372088836,11083786570,16,0⟩,
  ⟨35184372088838,11083786570,36,0⟩,
  ⟨35184372088840,11083786570,22,0⟩,
  ⟨35184372088842,11083786570,2,0⟩,
  ⟨35184405643268,11083786570,2,0⟩,
  ⟨35184405643270,11083786570,14,0⟩,
  ⟨35184405643272,11083786570,26,0⟩,
  ⟨35184405643274,11083786570,13,0⟩,
  ⟨35184405643276,11083786570,1,0⟩,
  ⟨35218731827204,11083786570,1,0⟩,
  ⟨35218731827206,11083786570,7,0⟩,
  ⟨35218731827208,11083786570,13,0⟩,
  ⟨35218731827210,11083786570,5,0⟩,
  ⟨35218765381638,11083786570,1,0⟩,
  ⟨35218765381640,11083786570,6,0⟩,
  ⟨35218765381642,11083786570,9,0⟩,
  ⟨35218765381644,11083786570,3,0⟩,
  ⟨36283883716612,11083786570,4,0⟩,
  ⟨36283883716614,11083786570,28,0⟩,
  ⟨36283883716616,11083786570,52,0⟩,
  ⟨36283883716618,11083786570,23,0⟩,
  ⟨36283883716620,11083786570,1,0⟩,
  ⟨36283917271046,11083786570,2,0⟩,
  ⟨36283917271048,11083786570,12,0⟩,
  ⟨36283917271050,11083786570,18,0⟩,
  ⟨36283917271052,11083786570,5,0⟩,
  ⟨36318243454982,11083786570,2,0⟩,
  ⟨36318243454984,11083786570,12,0⟩,
  ⟨36318243454986,11083786570,18,0⟩,
  ⟨36318243454988,11083786570,5,0⟩,
  ⟨36318277009416,11083786570,1,0⟩,
  ⟨36318277009418,11083786570,5,0⟩,
  ⟨36318277009420,11083786570,6,0⟩,
  ⟨36318277009422,11083786570,1,0⟩,
  ⟨1125899906842626,11083786570,1,0⟩,
  ⟨1125899906842628,11083786570,8,0⟩,
  ⟨1125899906842630,11083786570,18,0⟩,
  ⟨1125899906842632,11083786570,10,0⟩,
  ⟨1125899940397060,11083786570,1,0⟩,
  ⟨1125899940397062,11083786570,7,0⟩,
  ⟨1125899940397064,11083786570,13,0⟩,
  ⟨1125899940397066,11083786570,5,0⟩,
  ⟨1125934266580996,11083786570,1,0⟩,
  ⟨1125934266580998,11083786570,7,0⟩,
  ⟨1125934266581000,11083786570,13,0⟩,
  ⟨1125934266581002,11083786570,4,0⟩,
  ⟨1125934300135430,11083786570,1,0⟩,
  ⟨1125934300135432,11083786570,6,0⟩,
  ⟨1125934300135434,11083786570,9,0⟩,
  ⟨1125934300135436,11083786570,2,0⟩,
  ⟨1126999418470404,11083786570,1,0⟩,
  ⟨1126999418470406,11083786570,7,0⟩,
  ⟨1126999418470408,11083786570,13,0⟩,
  ⟨1126999418470410,11083786570,5,0⟩,
  ⟨1127033778208774,11083786570,1,0⟩,
  ⟨1127033778208776,11083786570,6,0⟩,
  ⟨1127033778208778,11083786570,9,0⟩,
  ⟨1127033778208780,11083786570,2,0⟩,
  ⟨1161084278931460,11083786570,2,0⟩,
  ⟨1161084278931462,11083786570,14,0⟩,
  ⟨1161084278931464,11083786570,26,0⟩,
  ⟨1161084278931466,11083786570,10,0⟩,
  ⟨1161084312485894,11083786570,2,0⟩,
  ⟨1161084312485896,11083786570,12,0⟩,
  ⟨1161084312485898,11083786570,18,0⟩,
  ⟨1161084312485900,11083786570,5,0⟩,
  ⟨1161118638669830,11083786570,1,0⟩,
  ⟨1161118638669832,11083786570,6,0⟩,
  ⟨1161118638669834,11083786570,9,0⟩,
  ⟨1161118638669836,11083786570,2,0⟩,
  ⟨1161118672224264,11083786570,1,0⟩,
  ⟨1161118672224266,11083786570,5,0⟩,
  ⟨1161118672224268,11083786570,6,0⟩,
  ⟨1161118672224270,11083786570,1,0⟩,
  ⟨1162183790559238,11083786570,2,0⟩,
  ⟨1162183790559240,11083786570,12,0⟩,
  ⟨1162183790559242,11083786570,18,0⟩,
  ⟨1162183790559244,11083786570,5,0⟩,
  ⟨1162218150297608,11083786570,1,0⟩,
  ⟨1162218150297610,11083786570,5,0⟩,
  ⟨1162218150297612,11083786570,6,0⟩,
  ⟨1162218150297614,11083786570,1,0⟩,
  ⟨36028797018963970,11083786570,1,0⟩,
  ⟨36028797018963972,11083786570,8,0⟩,
  ⟨36028797018963974,11083786570,18,0⟩,
  ⟨36028797018963976,11083786570,12,0⟩,
  ⟨36028797018963978,11083786570,2,0⟩,
  ⟨36028797052518404,11083786570,1,0⟩,
  ⟨36028797052518406,11083786570,7,0⟩,
  ⟨36028797052518408,11083786570,13,0⟩,
  ⟨36028797052518410,11083786570,7,0⟩,
  ⟨36028797052518412,11083786570,1,0⟩,
  ⟨36028831378702340,11083786570,1,0⟩,
  ⟨36028831378702342,11083786570,7,0⟩,
  ⟨36028831378702344,11083786570,13,0⟩,
  ⟨36028831378702346,11083786570,5,0⟩,
  ⟨36028831412256774,11083786570,1,0⟩,
  ⟨36028831412256776,11083786570,6,0⟩,
  ⟨36028831412256778,11083786570,9,0⟩,
  ⟨36028831412256780,11083786570,3,0⟩,
  ⟨36029896530591748,11083786570,2,0⟩,
  ⟨36029896530591750,11083786570,14,0⟩,
  ⟨36029896530591752,11083786570,26,0⟩,
  ⟨36029896530591754,11083786570,13,0⟩,
  ⟨36029896530591756,11083786570,1,0⟩,
  ⟨36029896564146182,11083786570,1,0⟩,
  ⟨36029896564146184,11083786570,6,0⟩,
  ⟨36029896564146186,11083786570,9,0⟩,
  ⟨36029896564146188,11083786570,3,0⟩,
  ⟨36029930890330118,11083786570,2,0⟩,
  ⟨36029930890330120,11083786570,12,0⟩,
  ⟨36029930890330122,11083786570,18,0⟩,
  ⟨36029930890330124,11083786570,5,0⟩,
  ⟨36029930923884552,11083786570,1,0⟩,
  ⟨36029930923884554,11083786570,5,0⟩,
  ⟨36029930923884556,11083786570,6,0⟩,
  ⟨36029930923884558,11083786570,1,0⟩,
  ⟨36063981391052804,11083786570,2,0⟩,
  ⟨36063981391052806,11083786570,14,0⟩,
  ⟨36063981391052808,11083786570,25,0⟩,
  ⟨36063981391052810,11083786570,9,0⟩,
  ⟨36063981424607238,11083786570,2,0⟩,
  ⟨36063981424607240,11083786570,12,0⟩,
  ⟨36063981424607242,11083786570,17,0⟩,
  ⟨36063981424607244,11083786570,5,0⟩,
  ⟨36064015750791174,11083786570,1,0⟩,
  ⟨36064015750791176,11083786570,6,0⟩,
  ⟨36064015750791178,11083786570,8,0⟩,
  ⟨36064015784345608,11083786570,1,0⟩,
  ⟨36064015784345610,11083786570,5,0⟩,
  ⟨36064015784345612,11083786570,5,0⟩,
  ⟨36065080902680582,11083786570,4,0⟩,
  ⟨36065080902680584,11083786570,24,0⟩,
  ⟨36065080902680586,11083786570,34,0⟩,
  ⟨36065080902680588,11083786570,9,0⟩,
  ⟨36065080936235016,11083786570,2,0⟩,
  ⟨36065080936235018,11083786570,10,0⟩,
  ⟨36065080936235020,11083786570,11,0⟩,
  ⟨36065080936235022,11083786570,2,0⟩,
  ⟨36065115262418952,11083786570,2,0⟩,
  ⟨36065115262418954,11083786570,10,0⟩,
  ⟨36065115262418956,11083786570,10,0⟩,
  ⟨36065115295973386,11083786570,1,0⟩,
  ⟨36065115295973388,11083786570,4,0⟩,
  ⟨36065115295973390,11083786570,3,0⟩,
  ⟨37154696925806596,11083786570,1,0⟩,
  ⟨37154696925806598,11083786570,7,0⟩,
  ⟨37154696925806600,11083786570,13,0⟩,
  ⟨37154696925806602,11083786570,6,0⟩,
  ⟨37154696959361030,11083786570,1,0⟩,
  ⟨37154696959361032,11083786570,6,0⟩,
  ⟨37154696959361034,11083786570,9,0⟩,
  ⟨37154696959361036,11083786570,3,0⟩,
  ⟨37154731285544966,11083786570,1,0⟩,
  ⟨37154731285544968,11083786570,6,0⟩,
  ⟨37154731285544970,11083786570,9,0⟩,
  ⟨37154731285544972,11083786570,2,0⟩,
  ⟨37154731319099400,11083786570,1,0⟩,
  ⟨37154731319099402,11083786570,5,0⟩,
  ⟨37154731319099404,11083786570,6,0⟩,
  ⟨37154731319099406,11083786570,1,0⟩,
  ⟨37155796437434374,11083786570,1,0⟩,
  ⟨37155796437434376,11083786570,6,0⟩,
  ⟨37155796437434378,11083786570,9,0⟩,
  ⟨37155796437434380,11083786570,3,0⟩,
  ⟨37155830797172744,11083786570,1,0⟩,
  ⟨37155830797172746,11083786570,5,0⟩,
  ⟨37155830797172748,11083786570,6,0⟩,
  ⟨37155830797172750,11083786570,1,0⟩,
  ⟨37189881297895430,11083786570,2,0⟩,
  ⟨37189881297895432,11083786570,12,0⟩,
  ⟨37189881297895434,11083786570,17,0⟩,
  ⟨37189881297895436,11083786570,4,0⟩,
  ⟨37189881331449864,11083786570,2,0⟩,
  ⟨37189881331449866,11083786570,10,0⟩,
  ⟨37189881331449868,11083786570,11,0⟩,
  ⟨37189881331449870,11083786570,2,0⟩,
  ⟨37189915657633800,11083786570,1,0⟩,
  ⟨37189915657633802,11083786570,5,0⟩,
  ⟨37189915657633804,11083786570,5,0⟩,
  ⟨37189915691188234,11083786570,1,0⟩,
  ⟨37189915691188236,11083786570,4,0⟩,
  ⟨37189915691188238,11083786570,3,0⟩,
  ⟨37190980809523208,11083786570,2,0⟩,
  ⟨37190980809523210,11083786570,10,0⟩,
  ⟨37190980809523212,11083786570,11,0⟩,
  ⟨37190980809523214,11083786570,2,0⟩,
  ⟨37191015169261578,11083786570,1,0⟩,
  ⟨37191015169261580,11083786570,4,0⟩,
  ⟨37191015169261582,11083786570,3,0⟩,
  ⟨2305843009213693956,11083786570,1,0⟩,
  ⟨2305843009213693958,11083786570,7,0⟩,
  ⟨2305843009213693960,11083786570,13,0⟩,
  ⟨2305843009213693962,11083786570,6,0⟩,
  ⟨2305843009247248390,11083786570,1,0⟩,
  ⟨2305843009247248392,11083786570,6,0⟩,
  ⟨2305843009247248394,11083786570,9,0⟩,
  ⟨2305843009247248396,11083786570,3,0⟩,
  ⟨2305843043573432326,11083786570,1,0⟩,
  ⟨2305843043573432328,11083786570,6,0⟩,
  ⟨2305843043573432330,11083786570,9,0⟩,
  ⟨2305843043573432332,11083786570,2,0⟩,
  ⟨2305843043606986760,11083786570,1,0⟩,
  ⟨2305843043606986762,11083786570,5,0⟩,
  ⟨2305843043606986764,11083786570,6,0⟩,
  ⟨2305843043606986766,11083786570,1,0⟩,
  ⟨2305844108725321734,11083786570,1,0⟩,
  ⟨2305844108725321736,11083786570,6,0⟩,
  ⟨2305844108725321738,11083786570,9,0⟩,
  ⟨2305844108725321740,11083786570,3,0⟩,
  ⟨2305844143085060104,11083786570,1,0⟩,
  ⟨2305844143085060106,11083786570,5,0⟩,
  ⟨2305844143085060108,11083786570,6,0⟩,
  ⟨2305844143085060110,11083786570,1,0⟩,
  ⟨2305878193585782790,11083786570,2,0⟩,
  ⟨2305878193585782792,11083786570,12,0⟩,
  ⟨2305878193585782794,11083786570,17,0⟩,
  ⟨2305878193585782796,11083786570,4,0⟩,
  ⟨2305878193619337224,11083786570,2,0⟩,
  ⟨2305878193619337226,11083786570,10,0⟩,
  ⟨2305878193619337228,11083786570,11,0⟩,
  ⟨2305878193619337230,11083786570,2,0⟩,
  ⟨2305878227945521160,11083786570,1,0⟩,
  ⟨2305878227945521162,11083786570,5,0⟩,
  ⟨2305878227945521164,11083786570,5,0⟩,
  ⟨2305878227979075594,11083786570,1,0⟩,
  ⟨2305878227979075596,11083786570,4,0⟩,
  ⟨2305878227979075598,11083786570,3,0⟩,
  ⟨2305879293097410568,11083786570,2,0⟩,
  ⟨2305879293097410570,11083786570,10,0⟩,
  ⟨2305879293097410572,11083786570,11,0⟩,
  ⟨2305879293097410574,11083786570,2,0⟩,
  ⟨2305879327457148938,11083786570,1,0⟩,
  ⟨2305879327457148940,11083786570,4,0⟩,
  ⟨2305879327457148942,11083786570,3,0⟩,
  ⟨36893488147419103234,11083786570,1,0⟩,
  ⟨36893488147419103236,11083786570,8,0⟩,
  ⟨36893488147419103238,11083786570,18,0⟩,
  ⟨36893488147419103240,11083786570,12,0⟩,
  ⟨36893488147419103242,11083786570,2,0⟩,
  ⟨36893488147452657668,11083786570,1,0⟩,
  ⟨36893488147452657670,11083786570,7,0⟩,
  ⟨36893488147452657672,11083786570,13,0⟩,
  ⟨36893488147452657674,11083786570,7,0⟩,
  ⟨36893488147452657676,11083786570,1,0⟩,
  ⟨36893488181778841604,11083786570,1,0⟩,
  ⟨36893488181778841606,11083786570,7,0⟩,
  ⟨36893488181778841608,11083786570,13,0⟩,
  ⟨36893488181778841610,11083786570,5,0⟩,
  ⟨36893488181812396038,11083786570,1,0⟩,
  ⟨36893488181812396040,11083786570,6,0⟩,
  ⟨36893488181812396042,11083786570,9,0⟩,
  ⟨36893488181812396044,11083786570,3,0⟩,
  ⟨36893489246930731012,11083786570,2,0⟩,
  ⟨36893489246930731014,11083786570,14,0⟩,
  ⟨36893489246930731016,11083786570,26,0⟩,
  ⟨36893489246930731018,11083786570,13,0⟩,
  ⟨36893489246930731020,11083786570,1,0⟩,
  ⟨36893489246964285446,11083786570,1,0⟩,
  ⟨36893489246964285448,11083786570,6,0⟩,
  ⟨36893489246964285450,11083786570,9,0⟩,
  ⟨36893489246964285452,11083786570,3,0⟩,
  ⟨36893489281290469382,11083786570,2,0⟩,
  ⟨36893489281290469384,11083786570,12,0⟩,
  ⟨36893489281290469386,11083786570,18,0⟩,
  ⟨36893489281290469388,11083786570,5,0⟩,
  ⟨36893489281324023816,11083786570,1,0⟩,
  ⟨36893489281324023818,11083786570,5,0⟩,
  ⟨36893489281324023820,11083786570,6,0⟩,
  ⟨36893489281324023822,11083786570,1,0⟩,
  ⟨36893523331791192068,11083786570,1,0⟩,
  ⟨36893523331791192070,11083786570,7,0⟩,
  ⟨36893523331791192072,11083786570,13,0⟩,
  ⟨36893523331791192074,11083786570,5,0⟩,
  ⟨36893523331824746502,11083786570,1,0⟩,
  ⟨36893523331824746504,11083786570,6,0⟩,
  ⟨36893523331824746506,11083786570,9,0⟩,
  ⟨36893523331824746508,11083786570,3,0⟩,
  ⟨36893524431302819846,11083786570,2,0⟩,
  ⟨36893524431302819848,11083786570,12,0⟩,
  ⟨36893524431302819850,11083786570,18,0⟩,
  ⟨36893524431302819852,11083786570,5,0⟩,
  ⟨36893524431336374280,11083786570,1,0⟩,
  ⟨36893524431336374282,11083786570,5,0⟩,
  ⟨36893524431336374284,11083786570,6,0⟩,
  ⟨36893524431336374286,11083786570,1,0⟩,
  ⟨36894614047325945860,11083786570,1,0⟩,
  ⟨36894614047325945862,11083786570,7,0⟩,
  ⟨36894614047325945864,11083786570,13,0⟩,
  ⟨36894614047325945866,11083786570,6,0⟩,
  ⟨36894614047359500294,11083786570,1,0⟩,
  ⟨36894614047359500296,11083786570,6,0⟩,
  ⟨36894614047359500298,11083786570,9,0⟩,
  ⟨36894614047359500300,11083786570,3,0⟩,
  ⟨36894614081685684230,11083786570,1,0⟩,
  ⟨36894614081685684232,11083786570,6,0⟩,
  ⟨36894614081685684234,11083786570,9,0⟩,
  ⟨36894614081685684236,11083786570,2,0⟩,
  ⟨36894614081719238664,11083786570,1,0⟩,
  ⟨36894614081719238666,11083786570,5,0⟩,
  ⟨36894614081719238668,11083786570,6,0⟩,
  ⟨36894614081719238670,11083786570,1,0⟩,
  ⟨36894615146837573638,11083786570,1,0⟩,
  ⟨36894615146837573640,11083786570,6,0⟩,
  ⟨36894615146837573642,11083786570,9,0⟩,
  ⟨36894615146837573644,11083786570,3,0⟩,
  ⟨36894615181197312008,11083786570,1,0⟩,
  ⟨36894615181197312010,11083786570,5,0⟩,
  ⟨36894615181197312012,11083786570,6,0⟩,
  ⟨36894615181197312014,11083786570,1,0⟩,
  ⟨36894649231698034694,11083786570,1,0⟩,
  ⟨36894649231698034696,11083786570,6,0⟩,
  ⟨36894649231698034698,11083786570,9,0⟩,
  ⟨36894649231698034700,11083786570,2,0⟩,
  ⟨36894649231731589128,11083786570,1,0⟩,
  ⟨36894649231731589130,11083786570,5,0⟩,
  ⟨36894649231731589132,11083786570,6,0⟩,
  ⟨36894649231731589134,11083786570,1,0⟩,
  ⟨36894650331209662472,11083786570,1,0⟩,
  ⟨36894650331209662474,11083786570,5,0⟩,
  ⟨36894650331209662476,11083786570,6,0⟩,
  ⟨36894650331209662478,11083786570,1,0⟩,
  ⟨36929516944438067204,11083786570,1,0⟩,
  ⟨36929516944438067206,11083786570,7,0⟩,
  ⟨36929516944438067208,11083786570,12,0⟩,
  ⟨36929516944438067210,11083786570,4,0⟩,
  ⟨36929516944471621638,11083786570,1,0⟩,
  ⟨36929516944471621640,11083786570,6,0⟩,
  ⟨36929516944471621642,11083786570,8,0⟩,
  ⟨36929516944471621644,11083786570,2,0⟩,
  ⟨36929516978797805574,11083786570,1,0⟩,
  ⟨36929516978797805576,11083786570,6,0⟩,
  ⟨36929516978797805578,11083786570,8,0⟩,
  ⟨36929516978831360008,11083786570,1,0⟩,
  ⟨36929516978831360010,11083786570,5,0⟩,
  ⟨36929516978831360012,11083786570,5,0⟩,
  ⟨36929518043949694982,11083786570,2,0⟩,
  ⟨36929518043949694984,11083786570,12,0⟩,
  ⟨36929518043949694986,11083786570,16,0⟩,
  ⟨36929518043949694988,11083786570,4,0⟩,
  ⟨36929518043983249416,11083786570,1,0⟩,
  ⟨36929518043983249418,11083786570,5,0⟩,
  ⟨36929518043983249420,11083786570,5,0⟩,
  ⟨36929518043983249422,11083786570,1,0⟩,
  ⟨36929518078309433352,11083786570,2,0⟩,
  ⟨36929518078309433354,11083786570,10,0⟩,
  ⟨36929518078309433356,11083786570,10,0⟩,
  ⟨36929518078342987786,11083786570,1,0⟩,
  ⟨36929518078342987788,11083786570,4,0⟩,
  ⟨36929518078342987790,11083786570,3,0⟩,
  ⟨36929552128810156038,11083786570,1,0⟩,
  ⟨36929552128810156040,11083786570,6,0⟩,
  ⟨36929552128810156042,11083786570,8,0⟩,
  ⟨36929552128843710472,11083786570,1,0⟩,
  ⟨36929552128843710474,11083786570,5,0⟩,
  ⟨36929552128843710476,11083786570,5,0⟩,
  ⟨36929553228321783816,11083786570,2,0⟩,
  ⟨36929553228321783818,11083786570,10,0⟩,
  ⟨36929553228321783820,11083786570,10,0⟩,
  ⟨36929553228355338250,11083786570,1,0⟩,
  ⟨36929553228355338252,11083786570,4,0⟩,
  ⟨36929553228355338254,11083786570,3,0⟩,
  ⟨36930642844344909830,11083786570,1,0⟩,
  ⟨36930642844344909832,11083786570,6,0⟩,
  ⟨36930642844344909834,11083786570,8,0⟩,
  ⟨36930642844344909836,11083786570,2,0⟩,
  ⟨36930642844378464264,11083786570,1,0⟩,
  ⟨36930642844378464266,11083786570,5,0⟩,
  ⟨36930642844378464268,11083786570,5,0⟩,
  ⟨36930642844378464270,11083786570,1,0⟩,
  ⟨36930642878704648200,11083786570,1,0⟩,
  ⟨36930642878704648202,11083786570,5,0⟩,
  ⟨36930642878704648204,11083786570,5,0⟩,
  ⟨36930642878738202634,11083786570,1,0⟩,
  ⟨36930642878738202636,11083786570,4,0⟩,
  ⟨36930642878738202638,11083786570,3,0⟩,
  ⟨36930643943856537608,11083786570,1,0⟩,
  ⟨36930643943856537610,11083786570,5,0⟩,
  ⟨36930643943856537612,11083786570,5,0⟩,
  ⟨36930643943856537614,11083786570,1,0⟩,
  ⟨36930643978216275978,11083786570,1,0⟩,
  ⟨36930643978216275980,11083786570,4,0⟩,
  ⟨36930643978216275982,11083786570,3,0⟩,
  ⟨36930678028716998664,11083786570,1,0⟩,
  ⟨36930678028716998666,11083786570,5,0⟩,
  ⟨36930678028716998668,11083786570,5,0⟩,
  ⟨36930678028750553098,11083786570,1,0⟩,
  ⟨36930678028750553100,11083786570,4,0⟩,
  ⟨36930678028750553102,11083786570,3,0⟩,
  ⟨36930679128228626442,11083786570,1,0⟩,
  ⟨36930679128228626444,11083786570,4,0⟩,
  ⟨36930679128228626446,11083786570,3,0⟩,
  ⟨39199331156632797190,11083786570,1,0⟩,
  ⟨39199331156632797192,11083786570,6,0⟩,
  ⟨39199331156632797194,11083786570,8,0⟩,
  ⟨39199331156632797196,11083786570,2,0⟩,
  ⟨39199331156666351624,11083786570,1,0⟩,
  ⟨39199331156666351626,11083786570,5,0⟩,
  ⟨39199331156666351628,11083786570,5,0⟩,
  ⟨39199331156666351630,11083786570,1,0⟩,
  ⟨39199331190992535560,11083786570,1,0⟩,
  ⟨39199331190992535562,11083786570,5,0⟩,
  ⟨39199331190992535564,11083786570,5,0⟩,
  ⟨39199331191026089994,11083786570,1,0⟩,
  ⟨39199331191026089996,11083786570,4,0⟩,
  ⟨39199331191026089998,11083786570,3,0⟩,
  ⟨39199332256144424968,11083786570,1,0⟩,
  ⟨39199332256144424970,11083786570,5,0⟩,
  ⟨39199332256144424972,11083786570,5,0⟩,
  ⟨39199332256144424974,11083786570,1,0⟩,
  ⟨39199332290504163338,11083786570,1,0⟩,
  ⟨39199332290504163340,11083786570,4,0⟩,
  ⟨39199332290504163342,11083786570,3,0⟩,
  ⟨39199366341004886024,11083786570,1,0⟩,
  ⟨39199366341004886026,11083786570,5,0⟩,
  ⟨39199366341004886028,11083786570,5,0⟩,
  ⟨39199366341038440458,11083786570,1,0⟩,
  ⟨39199366341038440460,11083786570,4,0⟩,
  ⟨39199366341038440462,11083786570,3,0⟩,
  ⟨39199367440516513802,11083786570,1,0⟩,
  ⟨39199367440516513804,11083786570,4,0⟩,
  ⟨39199367440516513806,11083786570,3,0⟩,
  ⟨1180591620717411303426,11083786570,1,0⟩,
  ⟨1180591620717411303428,11083786570,8,0⟩,
  ⟨1180591620717411303430,11083786570,18,0⟩,
  ⟨1180591620717411303432,11083786570,12,0⟩,
  ⟨1180591620717411303434,11083786570,2,0⟩,
  ⟨1180591620717444857860,11083786570,1,0⟩,
  ⟨1180591620717444857862,11083786570,7,0⟩,
  ⟨1180591620717444857864,11083786570,13,0⟩,
  ⟨1180591620717444857866,11083786570,7,0⟩,
  ⟨1180591620717444857868,11083786570,1,0⟩,
  ⟨1180591620751771041796,11083786570,1,0⟩,
  ⟨1180591620751771041798,11083786570,7,0⟩,
  ⟨1180591620751771041800,11083786570,13,0⟩,
  ⟨1180591620751771041802,11083786570,5,0⟩,
  ⟨1180591620751804596230,11083786570,1,0⟩,
  ⟨1180591620751804596232,11083786570,6,0⟩,
  ⟨1180591620751804596234,11083786570,9,0⟩,
  ⟨1180591620751804596236,11083786570,3,0⟩,
  ⟨1180591621816922931204,11083786570,2,0⟩,
  ⟨1180591621816922931206,11083786570,14,0⟩,
  ⟨1180591621816922931208,11083786570,26,0⟩,
  ⟨1180591621816922931210,11083786570,13,0⟩,
  ⟨1180591621816922931212,11083786570,1,0⟩,
  ⟨1180591621816956485638,11083786570,1,0⟩,
  ⟨1180591621816956485640,11083786570,6,0⟩,
  ⟨1180591621816956485642,11083786570,9,0⟩,
  ⟨1180591621816956485644,11083786570,3,0⟩,
  ⟨1180591621851282669574,11083786570,2,0⟩,
  ⟨1180591621851282669576,11083786570,12,0⟩,
  ⟨1180591621851282669578,11083786570,18,0⟩,
  ⟨1180591621851282669580,11083786570,5,0⟩,
  ⟨1180591621851316224008,11083786570,1,0⟩,
  ⟨1180591621851316224010,11083786570,5,0⟩,
  ⟨1180591621851316224012,11083786570,6,0⟩,
  ⟨1180591621851316224014,11083786570,1,0⟩,
  ⟨1180591655901783392260,11083786570,2,0⟩,
  ⟨1180591655901783392262,11083786570,14,0⟩,
  ⟨1180591655901783392264,11083786570,25,0⟩,
  ⟨1180591655901783392266,11083786570,9,0⟩,
  ⟨1180591655901816946694,11083786570,2,0⟩,
  ⟨1180591655901816946696,11083786570,12,0⟩,
  ⟨1180591655901816946698,11083786570,17,0⟩,
  ⟨1180591655901816946700,11083786570,5,0⟩,
  ⟨1180591655936143130630,11083786570,1,0⟩,
  ⟨1180591655936143130632,11083786570,6,0⟩,
  ⟨1180591655936143130634,11083786570,8,0⟩,
  ⟨1180591655936176685064,11083786570,1,0⟩,
  ⟨1180591655936176685066,11083786570,5,0⟩,
  ⟨1180591655936176685068,11083786570,5,0⟩,
  ⟨1180591657001295020038,11083786570,4,0⟩,
  ⟨1180591657001295020040,11083786570,24,0⟩,
  ⟨1180591657001295020042,11083786570,34,0⟩,
  ⟨1180591657001295020044,11083786570,9,0⟩,
  ⟨1180591657001328574472,11083786570,2,0⟩,
  ⟨1180591657001328574474,11083786570,10,0⟩,
  ⟨1180591657001328574476,11083786570,11,0⟩,
  ⟨1180591657001328574478,11083786570,2,0⟩,
  ⟨1180591657035654758408,11083786570,2,0⟩,
  ⟨1180591657035654758410,11083786570,10,0⟩,
  ⟨1180591657035654758412,11083786570,10,0⟩,
  ⟨1180591657035688312842,11083786570,1,0⟩,
  ⟨1180591657035688312844,11083786570,4,0⟩,
  ⟨1180591657035688312846,11083786570,3,0⟩,
  ⟨1180592746617318146052,11083786570,1,0⟩,
  ⟨1180592746617318146054,11083786570,7,0⟩,
  ⟨1180592746617318146056,11083786570,13,0⟩,
  ⟨1180592746617318146058,11083786570,6,0⟩,
  ⟨1180592746617351700486,11083786570,1,0⟩,
  ⟨1180592746617351700488,11083786570,6,0⟩,
  ⟨1180592746617351700490,11083786570,9,0⟩,
  ⟨1180592746617351700492,11083786570,3,0⟩,
  ⟨1180592746651677884422,11083786570,1,0⟩,
  ⟨1180592746651677884424,11083786570,6,0⟩,
  ⟨1180592746651677884426,11083786570,9,0⟩,
  ⟨1180592746651677884428,11083786570,2,0⟩,
  ⟨1180592746651711438856,11083786570,1,0⟩,
  ⟨1180592746651711438858,11083786570,5,0⟩,
  ⟨1180592746651711438860,11083786570,6,0⟩,
  ⟨1180592746651711438862,11083786570,1,0⟩,
  ⟨1180592747716829773830,11083786570,1,0⟩,
  ⟨1180592747716829773832,11083786570,6,0⟩,
  ⟨1180592747716829773834,11083786570,9,0⟩,
  ⟨1180592747716829773836,11083786570,3,0⟩,
  ⟨1180592747751189512200,11083786570,1,0⟩,
  ⟨1180592747751189512202,11083786570,5,0⟩,
  ⟨1180592747751189512204,11083786570,6,0⟩,
  ⟨1180592747751189512206,11083786570,1,0⟩,
  ⟨1180592781801690234886,11083786570,2,0⟩,
  ⟨1180592781801690234888,11083786570,12,0⟩,
  ⟨1180592781801690234890,11083786570,17,0⟩,
  ⟨1180592781801690234892,11083786570,4,0⟩,
  ⟨1180592781801723789320,11083786570,2,0⟩,
  ⟨1180592781801723789322,11083786570,10,0⟩,
  ⟨1180592781801723789324,11083786570,11,0⟩,
  ⟨1180592781801723789326,11083786570,2,0⟩,
  ⟨1180592781836049973256,11083786570,1,0⟩,
  ⟨1180592781836049973258,11083786570,5,0⟩,
  ⟨1180592781836049973260,11083786570,5,0⟩,
  ⟨1180592781836083527690,11083786570,1,0⟩,
  ⟨1180592781836083527692,11083786570,4,0⟩,
  ⟨1180592781836083527694,11083786570,3,0⟩,
  ⟨1180592782901201862664,11083786570,2,0⟩,
  ⟨1180592782901201862666,11083786570,10,0⟩,
  ⟨1180592782901201862668,11083786570,11,0⟩,
  ⟨1180592782901201862670,11083786570,2,0⟩,
  ⟨1180592782935561601034,11083786570,1,0⟩,
  ⟨1180592782935561601036,11083786570,4,0⟩,
  ⟨1180592782935561601038,11083786570,3,0⟩,
  ⟨1217485108864830406660,11083786570,1,0⟩,
  ⟨1217485108864830406662,11083786570,7,0⟩,
  ⟨1217485108864830406664,11083786570,12,0⟩,
  ⟨1217485108864830406666,11083786570,4,0⟩,
  ⟨1217485108864863961094,11083786570,1,0⟩,
  ⟨1217485108864863961096,11083786570,6,0⟩,
  ⟨1217485108864863961098,11083786570,8,0⟩,
  ⟨1217485108864863961100,11083786570,2,0⟩,
  ⟨1217485108899190145030,11083786570,1,0⟩,
  ⟨1217485108899190145032,11083786570,6,0⟩,
  ⟨1217485108899190145034,11083786570,8,0⟩,
  ⟨1217485108899223699464,11083786570,1,0⟩,
  ⟨1217485108899223699466,11083786570,5,0⟩,
  ⟨1217485108899223699468,11083786570,5,0⟩,
  ⟨1217485109964342034438,11083786570,2,0⟩,
  ⟨1217485109964342034440,11083786570,12,0⟩,
  ⟨1217485109964342034442,11083786570,16,0⟩,
  ⟨1217485109964342034444,11083786570,4,0⟩,
  ⟨1217485109964375588872,11083786570,1,0⟩,
  ⟨1217485109964375588874,11083786570,5,0⟩,
  ⟨1217485109964375588876,11083786570,5,0⟩,
  ⟨1217485109964375588878,11083786570,1,0⟩,
  ⟨1217485109998701772808,11083786570,2,0⟩,
  ⟨1217485109998701772810,11083786570,10,0⟩,
  ⟨1217485109998701772812,11083786570,10,0⟩,
  ⟨1217485109998735327242,11083786570,1,0⟩,
  ⟨1217485109998735327244,11083786570,4,0⟩,
  ⟨1217485109998735327246,11083786570,3,0⟩,
  ⟨1217485144049202495494,11083786570,1,0⟩,
  ⟨1217485144049202495496,11083786570,6,0⟩,
  ⟨1217485144049202495498,11083786570,8,0⟩,
  ⟨1217485144049236049928,11083786570,1,0⟩,
  ⟨1217485144049236049930,11083786570,5,0⟩,
  ⟨1217485144049236049932,11083786570,5,0⟩,
  ⟨1217485145148714123272,11083786570,2,0⟩,
  ⟨1217485145148714123274,11083786570,10,0⟩,
  ⟨1217485145148714123276,11083786570,10,0⟩,
  ⟨1217485145148747677706,11083786570,1,0⟩,
  ⟨1217485145148747677708,11083786570,4,0⟩,
  ⟨1217485145148747677710,11083786570,3,0⟩,
  ⟨1217486234764737249286,11083786570,1,0⟩,
  ⟨1217486234764737249288,11083786570,6,0⟩,
  ⟨1217486234764737249290,11083786570,8,0⟩,
  ⟨1217486234764737249292,11083786570,2,0⟩,
  ⟨1217486234764770803720,11083786570,1,0⟩,
  ⟨1217486234764770803722,11083786570,5,0⟩,
  ⟨1217486234764770803724,11083786570,5,0⟩,
  ⟨1217486234764770803726,11083786570,1,0⟩,
  ⟨1217486234799096987656,11083786570,1,0⟩,
  ⟨1217486234799096987658,11083786570,5,0⟩,
  ⟨1217486234799096987660,11083786570,5,0⟩,
  ⟨1217486234799130542090,11083786570,1,0⟩,
  ⟨1217486234799130542092,11083786570,4,0⟩,
  ⟨1217486234799130542094,11083786570,3,0⟩,
  ⟨1217486235864248877064,11083786570,1,0⟩,
  ⟨1217486235864248877066,11083786570,5,0⟩,
  ⟨1217486235864248877068,11083786570,5,0⟩,
  ⟨1217486235864248877070,11083786570,1,0⟩,
  ⟨1217486235898608615434,11083786570,1,0⟩,
  ⟨1217486235898608615436,11083786570,4,0⟩,
  ⟨1217486235898608615438,11083786570,3,0⟩,
  ⟨1217486269949109338120,11083786570,1,0⟩,
  ⟨1217486269949109338122,11083786570,5,0⟩,
  ⟨1217486269949109338124,11083786570,5,0⟩,
  ⟨1217486269949142892554,11083786570,1,0⟩,
  ⟨1217486269949142892556,11083786570,4,0⟩,
  ⟨1217486269949142892558,11083786570,3,0⟩,
  ⟨1217486271048620965898,11083786570,1,0⟩,
  ⟨1217486271048620965900,11083786570,4,0⟩,
  ⟨1217486271048620965902,11083786570,3,0⟩,
  ⟨75557863725914323419140,11083786570,(-1),0⟩,
  ⟨75557863725914323419142,11083786570,(-7),0⟩,
  ⟨75557863725914323419144,11083786570,(-12),0⟩,
  ⟨75557863725914323419146,11083786570,(-4),0⟩,
  ⟨75557863725914356973574,11083786570,(-1),0⟩,
  ⟨75557863725914356973576,11083786570,(-6),0⟩,
  ⟨75557863725914356973578,11083786570,(-8),0⟩,
  ⟨75557863725914356973580,11083786570,(-2),0⟩,
  ⟨75557863725948683157510,11083786570,(-1),0⟩,
  ⟨75557863725948683157512,11083786570,(-6),0⟩,
  ⟨75557863725948683157514,11083786570,(-8),0⟩,
  ⟨75557863725948716711944,11083786570,(-1),0⟩,
  ⟨75557863725948716711946,11083786570,(-5),0⟩,
  ⟨75557863725948716711948,11083786570,(-5),0⟩,
  ⟨75557863727013835046918,11083786570,(-2),0⟩,
  ⟨75557863727013835046920,11083786570,(-12),0⟩,
  ⟨75557863727013835046922,11083786570,(-16),0⟩,
  ⟨75557863727013835046924,11083786570,(-4),0⟩,
  ⟨75557863727013868601352,11083786570,(-1),0⟩,
  ⟨75557863727013868601354,11083786570,(-5),0⟩,
  ⟨75557863727013868601356,11083786570,(-5),0⟩,
  ⟨75557863727013868601358,11083786570,(-1),0⟩,
  ⟨75557863727048194785288,11083786570,(-2),0⟩,
  ⟨75557863727048194785290,11083786570,(-10),0⟩,
  ⟨75557863727048194785292,11083786570,(-10),0⟩,
  ⟨75557863727048228339722,11083786570,(-1),0⟩,
  ⟨75557863727048228339724,11083786570,(-4),0⟩,
  ⟨75557863727048228339726,11083786570,(-3),0⟩,
  ⟨75557863761098695507974,11083786570,(-1),0⟩,
  ⟨75557863761098695507976,11083786570,(-6),0⟩,
  ⟨75557863761098695507978,11083786570,(-8),0⟩,
  ⟨75557863761098729062408,11083786570,(-1),0⟩,
  ⟨75557863761098729062410,11083786570,(-5),0⟩,
  ⟨75557863761098729062412,11083786570,(-5),0⟩,
  ⟨75557863762198207135752,11083786570,(-2),0⟩,
  ⟨75557863762198207135754,11083786570,(-10),0⟩,
  ⟨75557863762198207135756,11083786570,(-10),0⟩,
  ⟨75557863762198240690186,11083786570,(-1),0⟩,
  ⟨75557863762198240690188,11083786570,(-4),0⟩,
  ⟨75557863762198240690190,11083786570,(-3),0⟩,
  ⟨75557864851814230261766,11083786570,(-1),0⟩,
  ⟨75557864851814230261768,11083786570,(-6),0⟩,
  ⟨75557864851814230261770,11083786570,(-8),0⟩,
  ⟨75557864851814230261772,11083786570,(-2),0⟩,
  ⟨75557864851814263816200,11083786570,(-1),0⟩,
  ⟨75557864851814263816202,11083786570,(-5),0⟩,
  ⟨75557864851814263816204,11083786570,(-5),0⟩,
  ⟨75557864851814263816206,11083786570,(-1),0⟩,
  ⟨75557864851848590000136,11083786570,(-1),0⟩,
  ⟨75557864851848590000138,11083786570,(-5),0⟩,
  ⟨75557864851848590000140,11083786570,(-5),0⟩,
  ⟨75557864851848623554570,11083786570,(-1),0⟩,
  ⟨75557864851848623554572,11083786570,(-4),0⟩,
  ⟨75557864851848623554574,11083786570,(-3),0⟩,
  ⟨75557864852913741889544,11083786570,(-1),0⟩,
  ⟨75557864852913741889546,11083786570,(-5),0⟩,
  ⟨75557864852913741889548,11083786570,(-5),0⟩,
  ⟨75557864852913741889550,11083786570,(-1),0⟩,
  ⟨75557864852948101627914,11083786570,(-1),0⟩,
  ⟨75557864852948101627916,11083786570,(-4),0⟩,
  ⟨75557864852948101627918,11083786570,(-3),0⟩,
  ⟨75557864886998602350600,11083786570,(-1),0⟩,
  ⟨75557864886998602350602,11083786570,(-5),0⟩,
  ⟨75557864886998602350604,11083786570,(-5),0⟩,
  ⟨75557864886998635905034,11083786570,(-1),0⟩,
  ⟨75557864886998635905036,11083786570,(-4),0⟩,
  ⟨75557864886998635905038,11083786570,(-3),0⟩,
  ⟨75557864888098113978378,11083786570,(-1),0⟩,
  ⟨75557864888098113978380,11083786570,(-4),0⟩,
  ⟨75557864888098113978382,11083786570,(-3),0⟩,
  ⟨1099511627782,11083819338,1,0⟩,
  ⟨1099511627784,11083819338,2,0⟩,
  ⟨1133871366152,11083819338,1,0⟩,
  ⟨1133871366154,11083819338,2,0⟩,
  ⟨36283883716616,11083819338,2,0⟩,
  ⟨36283883716618,11083819338,3,0⟩,
  ⟨36318243454986,11083819338,1,0⟩,
  ⟨36318243454988,11083819338,1,0⟩,
  ⟨36029896530591752,11083819338,1,0⟩,
  ⟨36029896530591754,11083819338,1,0⟩,
  ⟨36029930890330122,11083819338,1,0⟩,
  ⟨36029930890330124,11083819338,1,0⟩,
  ⟨36065080902680586,11083819338,2,0⟩,
  ⟨36065080902680588,11083819338,1,0⟩,
  ⟨36065115262418956,11083819338,1,0⟩,
  ⟨36893489246930731016,11083819338,1,0⟩,
  ⟨36893489246930731018,11083819338,1,0⟩,
  ⟨36893489281290469386,11083819338,1,0⟩,
  ⟨36893489281290469388,11083819338,1,0⟩,
  ⟨36893524431302819850,11083819338,1,0⟩,
  ⟨36893524431302819852,11083819338,1,0⟩,
  ⟨36929518043949694986,11083819338,1,0⟩,
  ⟨36929518078309433356,11083819338,1,0⟩,
  ⟨36929553228321783820,11083819338,1,0⟩,
  ⟨1180591621816922931208,11083819338,1,0⟩,
  ⟨1180591621816922931210,11083819338,1,0⟩,
  ⟨1180591621851282669578,11083819338,1,0⟩,
  ⟨1180591621851282669580,11083819338,1,0⟩,
  ⟨1180591657001295020042,11083819338,2,0⟩,
  ⟨1180591657001295020044,11083819338,1,0⟩,
  ⟨1180591657035654758412,11083819338,1,0⟩,
  ⟨1217485109964342034442,11083819338,1,0⟩,
  ⟨1217485109998701772812,11083819338,1,0⟩,
  ⟨1217485145148714123276,11083819338,1,0⟩,
  ⟨75557863727013835046922,11083819338,(-1),0⟩,
  ⟨75557863727048194785292,11083819338,(-1),0⟩,
  ⟨75557863762198207135756,11083819338,(-1),0⟩,
  ⟨36283883716618,11084802378,1,0⟩,
  ⟨36065080902680588,11084802378,1,0⟩,
  ⟨1180591657001295020044,11084802378,1,0⟩,
  ⟨35184372088838,11084835146,1,0⟩,
  ⟨35184372088840,11084835146,2,0⟩,
  ⟨35184405643272,11084835146,1,0⟩,
  ⟨35184405643274,11084835146,1,0⟩,
  ⟨36283883716616,11084835146,2,0⟩,
  ⟨36283883716618,11084835146,3,0⟩,
  ⟨36283917271050,11084835146,1,0⟩,
  ⟨36283917271052,11084835146,1,0⟩,
  ⟨1161084278931464,11084835146,1,0⟩,
  ⟨1161084278931466,11084835146,2,0⟩,
  ⟨1161084312485898,11084835146,1,0⟩,
  ⟨1161084312485900,11084835146,1,0⟩,
  ⟨1162183790559242,11084835146,1,0⟩,
  ⟨1162183790559244,11084835146,1,0⟩,
  ⟨36063981391052808,11084835146,1,0⟩,
  ⟨36063981391052810,11084835146,2,0⟩,
  ⟨36063981424607242,11084835146,1,0⟩,
  ⟨36063981424607244,11084835146,1,0⟩,
  ⟨36065080902680586,11084835146,2,0⟩,
  ⟨36065080902680588,11084835146,3,0⟩,
  ⟨36065080936235020,11084835146,1,0⟩,
  ⟨36065080936235022,11084835146,1,0⟩,
  ⟨37189881297895434,11084835146,1,0⟩,
  ⟨37189881297895436,11084835146,2,0⟩,
  ⟨37189881331449868,11084835146,1,0⟩,
  ⟨37189881331449870,11084835146,1,0⟩,
  ⟨37190980809523212,11084835146,1,0⟩,
  ⟨37190980809523214,11084835146,1,0⟩,
  ⟨2305878193585782794,11084835146,1,0⟩,
  ⟨2305878193585782796,11084835146,2,0⟩,
  ⟨2305878193619337228,11084835146,1,0⟩,
  ⟨2305878193619337230,11084835146,1,0⟩,
  ⟨2305879293097410572,11084835146,1,0⟩,
  ⟨2305879293097410574,11084835146,1,0⟩,
  ⟨1180591655901783392264,11084835146,1,0⟩,
  ⟨1180591655901783392266,11084835146,2,0⟩,
  ⟨1180591655901816946698,11084835146,1,0⟩,
  ⟨1180591655901816946700,11084835146,1,0⟩,
  ⟨1180591657001295020042,11084835146,2,0⟩,
  ⟨1180591657001295020044,11084835146,3,0⟩,
  ⟨1180591657001328574476,11084835146,1,0⟩,
  ⟨1180591657001328574478,11084835146,1,0⟩,
  ⟨1180592781801690234890,11084835146,1,0⟩,
  ⟨1180592781801690234892,11084835146,2,0⟩,
  ⟨1180592781801723789324,11084835146,1,0⟩,
  ⟨1180592781801723789326,11084835146,1,0⟩,
  ⟨1180592782901201862668,11084835146,1,0⟩,
  ⟨1180592782901201862670,11084835146,1,0⟩,
  ⟨1152956688978935817,11116292426,1,0⟩,
  ⟨1152956688978935819,11116292426,2,0⟩,
  ⟨1152956689012490251,11116292426,1,0⟩,
  ⟨1152956689012490253,11116292426,1,0⟩,
  ⟨1152957788490563595,11116292426,1,0⟩,
  ⟨1152957788490563597,11116292426,1,0⟩,
  ⟨1152957788490563595,11116325194,(-1),0⟩,
  ⟨1152921504606846981,11117341002,1,0⟩,
  ⟨1152921504606846983,11117341002,4,0⟩,
  ⟨1152921504606846985,11117341002,2,0⟩,
  ⟨1152921504640401415,11117341002,1,0⟩,
  ⟨1152921504640401417,11117341002,3,0⟩,
  ⟨1152921504640401419,11117341002,1,0⟩,
  ⟨1152921538966585351,11117341002,1,0⟩,
  ⟨1152921538966585353,11117341002,3,0⟩,
  ⟨1152921539000139785,11117341002,1,0⟩,
  ⟨1152921539000139787,11117341002,2,0⟩,
  ⟨1152922604118474759,11117341002,1,0⟩,
  ⟨1152922604118474761,11117341002,3,0⟩,
  ⟨1152922604118474763,11117341002,1,0⟩,
  ⟨1152922638478213129,11117341002,1,0⟩,
  ⟨1152922638478213131,11117341002,2,0⟩,
  ⟨1152956688978935815,11117341002,2,0⟩,
  ⟨1152956688978935817,11117341002,7,0⟩,
  ⟨1152956688978935819,11117341002,2,0⟩,
  ⟨1152956689012490249,11117341002,2,0⟩,
  ⟨1152956689012490251,11117341002,5,0⟩,
  ⟨1152956689012490253,11117341002,1,0⟩,
  ⟨1152956723338674185,11117341002,1,0⟩,
  ⟨1152956723338674187,11117341002,3,0⟩,
  ⟨1152956723372228619,11117341002,1,0⟩,
  ⟨1152956723372228621,11117341002,2,0⟩,
  ⟨1152957788490563593,11117341002,2,0⟩,
  ⟨1152957788490563595,11117341002,5,0⟩,
  ⟨1152957788490563597,11117341002,1,0⟩,
  ⟨1152957822850301963,11117341002,1,0⟩,
  ⟨1152957822850301965,11117341002,2,0⟩,
  ⟨38046409652025950215,11117341002,1,0⟩,
  ⟨38046409652025950217,11117341002,4,0⟩,
  ⟨38046409652025950219,11117341002,2,0⟩,
  ⟨38046409652059504649,11117341002,1,0⟩,
  ⟨38046409652059504651,11117341002,3,0⟩,
  ⟨38046409652059504653,11117341002,1,0⟩,
  ⟨38046409686385688585,11117341002,1,0⟩,
  ⟨38046409686385688587,11117341002,3,0⟩,
  ⟨38046409686419243019,11117341002,1,0⟩,
  ⟨38046409686419243021,11117341002,2,0⟩,
  ⟨38046410751537577993,11117341002,1,0⟩,
  ⟨38046410751537577995,11117341002,3,0⟩,
  ⟨38046410751537577997,11117341002,1,0⟩,
  ⟨38046410785897316363,11117341002,1,0⟩,
  ⟨38046410785897316365,11117341002,2,0⟩,
  ⟨38046444836398039049,11117341002,1,0⟩,
  ⟨38046444836398039051,11117341002,3,0⟩,
  ⟨38046444836431593483,11117341002,1,0⟩,
  ⟨38046444836431593485,11117341002,2,0⟩,
  ⟨38046445935909666827,11117341002,1,0⟩,
  ⟨38046445935909666829,11117341002,2,0⟩,
  ⟨1152922604118474761,11117373770,1,0⟩,
  ⟨1152922638478213131,11117373770,1,0⟩,
  ⟨1152957788490563595,11117373770,2,0⟩,
  ⟨1152957822850301965,11117373770,1,0⟩,
  ⟨38046410751537577995,11117373770,1,0⟩,
  ⟨38046410785897316365,11117373770,1,0⟩,
  ⟨38046445935909666829,11117373770,1,0⟩,
  ⟨37780084785561280184331,12123941194,1,0⟩,
  ⟨37780084785595639922701,12123941194,1,0⟩,
  ⟨37780084820745652273165,12123941194,1,0⟩,
  ⟨37780084784461768556551,12123973962,1,0⟩,
  ⟨37780084784461768556553,12123973962,4,0⟩,
  ⟨37780084784461768556555,12123973962,2,0⟩,
  ⟨37780084784461802110985,12123973962,1,0⟩,
  ⟨37780084784461802110987,12123973962,3,0⟩,
  ⟨37780084784461802110989,12123973962,1,0⟩,
  ⟨37780084784496128294921,12123973962,1,0⟩,
  ⟨37780084784496128294923,12123973962,3,0⟩,
  ⟨37780084784496161849355,12123973962,1,0⟩,
  ⟨37780084784496161849357,12123973962,2,0⟩,
  ⟨37780084785561280184329,12123973962,1,0⟩,
  ⟨37780084785561280184331,12123973962,3,0⟩,
  ⟨37780084785561280184333,12123973962,1,0⟩,
  ⟨37780084785595639922699,12123973962,1,0⟩,
  ⟨37780084785595639922701,12123973962,2,0⟩,
  ⟨37780084819646140645385,12123973962,1,0⟩,
  ⟨37780084819646140645387,12123973962,3,0⟩,
  ⟨37780084819646174199819,12123973962,1,0⟩,
  ⟨37780084819646174199821,12123973962,2,0⟩,
  ⟨37780084820745652273163,12123973962,1,0⟩,
  ⟨37780084820745652273165,12123973962,2,0⟩,
  ⟨37780084820745652273163,12124989770,1,0⟩,
  ⟨37780084820745652273165,12124989770,1,0⟩,
  ⟨37780084819646140645385,12125022538,(-1),0⟩,
  ⟨37780084819646140645387,12125022538,(-2),0⟩,
  ⟨37780084819646174199819,12125022538,(-1),0⟩,
  ⟨37780084819646174199821,12125022538,(-1),0⟩,
  ⟨37780084820745652273163,12125022538,(-1),0⟩,
  ⟨37780084820745652273165,12125022538,(-1),0⟩,
  ⟨37778931864056673337354,12157495626,1,0⟩,
  ⟨37778931864091033075724,12157495626,1,0⟩,
  ⟨37778931899241045426188,12157495626,1,0⟩,
  ⟨37778931862957161709572,12157528394,1,0⟩,
  ⟨37778931862957161709574,12157528394,6,0⟩,
  ⟨37778931862957161709576,12157528394,8,0⟩,
  ⟨37778931862957161709578,12157528394,2,0⟩,
  ⟨37778931862957195264006,12157528394,1,0⟩,
  ⟨37778931862957195264008,12157528394,5,0⟩,
  ⟨37778931862957195264010,12157528394,5,0⟩,
  ⟨37778931862957195264012,12157528394,1,0⟩,
  ⟨37778931862991521447942,12157528394,1,0⟩,
  ⟨37778931862991521447944,12157528394,5,0⟩,
  ⟨37778931862991521447946,12157528394,5,0⟩,
  ⟨37778931862991555002376,12157528394,1,0⟩,
  ⟨37778931862991555002378,12157528394,4,0⟩,
  ⟨37778931862991555002380,12157528394,3,0⟩,
  ⟨37778931864056673337350,12157528394,2,0⟩,
  ⟨37778931864056673337352,12157528394,10,0⟩,
  ⟨37778931864056673337354,12157528394,9,0⟩,
  ⟨37778931864056673337356,12157528394,1,0⟩,
  ⟨37778931864056706891784,12157528394,1,0⟩,
  ⟨37778931864056706891786,12157528394,4,0⟩,
  ⟨37778931864056706891788,12157528394,2,0⟩,
  ⟨37778931864091033075720,12157528394,2,0⟩,
  ⟨37778931864091033075722,12157528394,8,0⟩,
  ⟨37778931864091033075724,12157528394,5,0⟩,
  ⟨37778931864091066630154,12157528394,1,0⟩,
  ⟨37778931864091066630156,12157528394,3,0⟩,
  ⟨37778931864091066630158,12157528394,1,0⟩,
  ⟨37778931898141533798406,12157528394,1,0⟩,
  ⟨37778931898141533798408,12157528394,5,0⟩,
  ⟨37778931898141533798410,12157528394,5,0⟩,
  ⟨37778931898141567352840,12157528394,1,0⟩,
  ⟨37778931898141567352842,12157528394,4,0⟩,
  ⟨37778931898141567352844,12157528394,3,0⟩,
  ⟨37778931899241045426184,12157528394,2,0⟩,
  ⟨37778931899241045426186,12157528394,8,0⟩,
  ⟨37778931899241045426188,12157528394,5,0⟩,
  ⟨37778931899241078980618,12157528394,1,0⟩,
  ⟨37778931899241078980620,12157528394,3,0⟩,
  ⟨37778931899241078980622,12157528394,1,0⟩,
  ⟨37778932988857068552198,12157528394,1,0⟩,
  ⟨37778932988857068552200,12157528394,5,0⟩,
  ⟨37778932988857068552202,12157528394,4,0⟩,
  ⟨37778932988857102106632,12157528394,1,0⟩,
  ⟨37778932988857102106634,12157528394,4,0⟩,
  ⟨37778932988857102106636,12157528394,2,0⟩,
  ⟨37778932988891428290568,12157528394,1,0⟩,
  ⟨37778932988891428290570,12157528394,4,0⟩,
  ⟨37778932988891428290572,12157528394,2,0⟩,
  ⟨37778932988891461845002,12157528394,1,0⟩,
  ⟨37778932988891461845004,12157528394,3,0⟩,
  ⟨37778932988891461845006,12157528394,1,0⟩,
  ⟨37778932989956580179976,12157528394,1,0⟩,
  ⟨37778932989956580179978,12157528394,4,0⟩,
  ⟨37778932989956580179980,12157528394,2,0⟩,
  ⟨37778932989990939918346,12157528394,1,0⟩,
  ⟨37778932989990939918348,12157528394,3,0⟩,
  ⟨37778932989990939918350,12157528394,1,0⟩,
  ⟨37778933024041440641032,12157528394,1,0⟩,
  ⟨37778933024041440641034,12157528394,4,0⟩,
  ⟨37778933024041440641036,12157528394,2,0⟩,
  ⟨37778933024041474195466,12157528394,1,0⟩,
  ⟨37778933024041474195468,12157528394,3,0⟩,
  ⟨37778933024041474195470,12157528394,1,0⟩,
  ⟨37778933025140952268810,12157528394,1,0⟩,
  ⟨37778933025140952268812,12157528394,3,0⟩,
  ⟨37778933025140952268814,12157528394,1,0⟩,
  ⟨37778931864056673337354,12157561162,1,0⟩,
  ⟨37778931864091033075724,12157561162,1,0⟩,
  ⟨37778931899241045426188,12157561162,1,0⟩,
  ⟨37778931899241045426188,12158544202,1,0⟩,
  ⟨37778931898141533798408,12158576970,1,0⟩,
  ⟨37778931898141533798410,12158576970,2,0⟩,
  ⟨37778931898141567352842,12158576970,1,0⟩,
  ⟨37778931898141567352844,12158576970,1,0⟩,
  ⟨37778931899241045426186,12158576970,2,0⟩,
  ⟨37778931899241045426188,12158576970,3,0⟩,
  ⟨37778931899241078980620,12158576970,1,0⟩,
  ⟨37778931899241078980622,12158576970,1,0⟩,
  ⟨37778933024041440641034,12158576970,1,0⟩,
  ⟨37778933024041440641036,12158576970,2,0⟩,
  ⟨37778933024041474195468,12158576970,1,0⟩,
  ⟨37778933024041474195470,12158576970,1,0⟩,
  ⟨37778933025140952268812,12158576970,1,0⟩,
  ⟨37778933025140952268814,12158576970,1,0⟩],[31, 30, 0, 0, 0, 0, 0, 0, 0, 0],false⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathBFirstSlackPureOriginal : PureRadixMatrix 12 := fun i j=>match i.val,j.val with
  | 0,0=>[⟨0,1108378657,1,0⟩]
  | 0,1=>[⟨1,1108378657,0,1⟩]
  | 0,3=>[⟨1,1108378657,0,1⟩]
  | 0,7=>[⟨1,1108378657,0,1⟩]
  | 1,0=>[⟨1,1108378657,0,1⟩]
  | 1,1=>[⟨0,1108378657,1,0⟩]
  | 1,5=>[⟨1,1108378657,0,1⟩]
  | 1,6=>[⟨1,1108378657,0,1⟩]
  | 2,2=>[⟨0,1108378657,1,0⟩]
  | 2,3=>[⟨1,1108378657,0,1⟩]
  | 2,4=>[⟨1,1108378657,0,1⟩]
  | 2,9=>[⟨1,1108378657,0,1⟩]
  | 3,0=>[⟨1,1108378657,0,1⟩]
  | 3,2=>[⟨1,1108378657,0,1⟩]
  | 3,3=>[⟨0,1108378657,1,0⟩]
  | 3,8=>[⟨1,1108378657,0,1⟩]
  | 4,2=>[⟨1,1108378657,0,1⟩]
  | 4,4=>[⟨0,1108378657,1,0⟩]
  | 4,10=>[⟨1,1108378657,0,1⟩]
  | 4,11=>[⟨1,1108378657,0,1⟩]
  | 5,1=>[⟨1,1108378657,0,1⟩]
  | 5,5=>[⟨0,1108378657,1,0⟩,
  ⟨34,1108378657,1,0⟩,
  ⟨1048578,1108378657,1,0⟩]
  | 5,6=>[⟨32770,1108378658,(-1),0⟩]
  | 5,7=>[⟨1073741826,1108378689,0,(-1)⟩]
  | 6,1=>[⟨1,1108378657,0,1⟩]
  | 6,5=>[⟨32770,1108378656,(-1),0⟩]
  | 6,6=>[⟨0,1108378657,1,0⟩,
  ⟨1026,1108378657,1,0⟩,
  ⟨34359738370,1108378657,1,0⟩]
  | 6,8=>[⟨34359738370,1108379681,1,0⟩]
  | 7,0=>[⟨1,1108378657,0,1⟩]
  | 7,5=>[⟨1073741826,1108378625,0,(-1)⟩]
  | 7,7=>[⟨0,1108378657,1,0⟩,
  ⟨33554434,1108378657,1,0⟩,
  ⟨1099511627778,1108378657,1,0⟩]
  | 7,9=>[⟨1099511627778,1108411425,1,0⟩]
  | 8,3=>[⟨1,1108378657,0,1⟩]
  | 8,6=>[⟨34359738370,1108377633,1,0⟩]
  | 8,8=>[⟨0,1108378657,1,0⟩,
  ⟨34359738370,1108378657,1,0⟩,
  ⟨35184372088834,1108378657,1,0⟩]
  | 8,10=>[⟨35184372088834,1109427233,1,0⟩]
  | 9,2=>[⟨1,1108378657,0,1⟩]
  | 9,7=>[⟨1099511627778,1108345889,1,0⟩]
  | 9,9=>[⟨0,1108378657,1,0⟩,
  ⟨1099511627778,1108378657,1,0⟩,
  ⟨1125899906842626,1108378657,1,0⟩]
  | 9,11=>[⟨1152921504606846978,1141933089,0,(-1)⟩]
  | 10,4=>[⟨1,1108378657,0,1⟩]
  | 10,8=>[⟨35184372088834,1107330081,1,0⟩]
  | 10,10=>[⟨0,1108378657,1,0⟩,
  ⟨35184372088834,1108378657,1,0⟩,
  ⟨36893488147419103234,1108378657,1,0⟩]
  | 10,11=>[⟨37778931862957161709570,2182120481,(-1),0⟩]
  | 11,4=>[⟨1,1108378657,0,1⟩]
  | 11,9=>[⟨1152921504606846978,1074824225,0,(-1)⟩]
  | 11,10=>[⟨37778931862957161709570,34636833,(-1),0⟩]
  | 11,11=>[⟨0,1108378657,1,0⟩,
  ⟨36028797018963970,1108378657,1,0⟩,
  ⟨1180591620717411303426,1108378657,1,0⟩]
  | _,_=>[]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathBFirstSlackPureMemoTable : ℕ→PureFullMemoNode
  | 0=>pathBFirstSlackPureMemoNode00
  | 1=>pathBFirstSlackPureMemoNode01
  | 2=>pathBFirstSlackPureMemoNode02
  | 3=>pathBFirstSlackPureMemoNode03
  | 4=>pathBFirstSlackPureMemoNode04
  | 5=>pathBFirstSlackPureMemoNode05
  | 6=>pathBFirstSlackPureMemoNode06
  | 7=>pathBFirstSlackPureMemoNode07
  | 8=>pathBFirstSlackPureMemoNode08
  | 9=>pathBFirstSlackPureMemoNode09
  | 10=>pathBFirstSlackPureMemoNode10
  | 11=>pathBFirstSlackPureMemoNode11
  | 12=>pathBFirstSlackPureMemoNode12
  | 13=>pathBFirstSlackPureMemoNode13
  | 14=>pathBFirstSlackPureMemoNode14
  | 15=>pathBFirstSlackPureMemoNode15
  | 16=>pathBFirstSlackPureMemoNode16
  | 17=>pathBFirstSlackPureMemoNode17
  | 18=>pathBFirstSlackPureMemoNode18
  | 19=>pathBFirstSlackPureMemoNode19
  | 20=>pathBFirstSlackPureMemoNode20
  | 21=>pathBFirstSlackPureMemoNode21
  | 22=>pathBFirstSlackPureMemoNode22
  | 23=>pathBFirstSlackPureMemoNode23
  | 24=>pathBFirstSlackPureMemoNode24
  | 25=>pathBFirstSlackPureMemoNode25
  | 26=>pathBFirstSlackPureMemoNode26
  | 27=>pathBFirstSlackPureMemoNode27
  | 28=>pathBFirstSlackPureMemoNode28
  | 29=>pathBFirstSlackPureMemoNode29
  | 30=>pathBFirstSlackPureMemoNode30
  | 31=>pathBFirstSlackPureMemoNode31
  | 32=>pathBFirstSlackPureMemoNode32
  | _=>default
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathBFirstSlackPureMemoCheck00 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 0=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck01 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 1=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck02 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 2=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck03 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 3=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck04 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 4=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck05 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 5=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck06 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 6=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck07 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 7=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathBFirstSlackPureMemoCheck08 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 8=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck09 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 9=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck10 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 10=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck11 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 11=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck12 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 12=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck13 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 13=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck14 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 14=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck15 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 15=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathBFirstSlackPureMemoCheck16 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 16=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck17 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 17=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck18 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 18=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck19 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 19=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck20 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 20=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck21 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 21=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck22 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 22=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck23 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 23=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathBFirstSlackPureMemoCheck24 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 24=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck25 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 25=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck26 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 26=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck27 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 27=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathBFirstSlackPureMemoCheck28 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 28=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck29 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 29=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathBFirstSlackPureMemoCheck30 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 30=true := by
  decide +kernel
theorem pathBFirstSlackPureMemoCheck31 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 31=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathBFirstSlackPureMemoCheck32 : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 32=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathBFirstSlackPureMemo_all : ∀ i,i<33→pureFullMemoNodeCorrect pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 i := by
  intro i hi
  have E : pureFullMemoNodeCheck pathBFirstSlackPureOriginal pathBFirstSlackPureMemoTable 33 i=true := by
    by_cases h0:i=0
    · subst i; exact pathBFirstSlackPureMemoCheck00
    by_cases h1:i=1
    · subst i; exact pathBFirstSlackPureMemoCheck01
    by_cases h2:i=2
    · subst i; exact pathBFirstSlackPureMemoCheck02
    by_cases h3:i=3
    · subst i; exact pathBFirstSlackPureMemoCheck03
    by_cases h4:i=4
    · subst i; exact pathBFirstSlackPureMemoCheck04
    by_cases h5:i=5
    · subst i; exact pathBFirstSlackPureMemoCheck05
    by_cases h6:i=6
    · subst i; exact pathBFirstSlackPureMemoCheck06
    by_cases h7:i=7
    · subst i; exact pathBFirstSlackPureMemoCheck07
    by_cases h8:i=8
    · subst i; exact pathBFirstSlackPureMemoCheck08
    by_cases h9:i=9
    · subst i; exact pathBFirstSlackPureMemoCheck09
    by_cases h10:i=10
    · subst i; exact pathBFirstSlackPureMemoCheck10
    by_cases h11:i=11
    · subst i; exact pathBFirstSlackPureMemoCheck11
    by_cases h12:i=12
    · subst i; exact pathBFirstSlackPureMemoCheck12
    by_cases h13:i=13
    · subst i; exact pathBFirstSlackPureMemoCheck13
    by_cases h14:i=14
    · subst i; exact pathBFirstSlackPureMemoCheck14
    by_cases h15:i=15
    · subst i; exact pathBFirstSlackPureMemoCheck15
    by_cases h16:i=16
    · subst i; exact pathBFirstSlackPureMemoCheck16
    by_cases h17:i=17
    · subst i; exact pathBFirstSlackPureMemoCheck17
    by_cases h18:i=18
    · subst i; exact pathBFirstSlackPureMemoCheck18
    by_cases h19:i=19
    · subst i; exact pathBFirstSlackPureMemoCheck19
    by_cases h20:i=20
    · subst i; exact pathBFirstSlackPureMemoCheck20
    by_cases h21:i=21
    · subst i; exact pathBFirstSlackPureMemoCheck21
    by_cases h22:i=22
    · subst i; exact pathBFirstSlackPureMemoCheck22
    by_cases h23:i=23
    · subst i; exact pathBFirstSlackPureMemoCheck23
    by_cases h24:i=24
    · subst i; exact pathBFirstSlackPureMemoCheck24
    by_cases h25:i=25
    · subst i; exact pathBFirstSlackPureMemoCheck25
    by_cases h26:i=26
    · subst i; exact pathBFirstSlackPureMemoCheck26
    by_cases h27:i=27
    · subst i; exact pathBFirstSlackPureMemoCheck27
    by_cases h28:i=28
    · subst i; exact pathBFirstSlackPureMemoCheck28
    by_cases h29:i=29
    · subst i; exact pathBFirstSlackPureMemoCheck29
    by_cases h30:i=30
    · subst i; exact pathBFirstSlackPureMemoCheck30
    by_cases h31:i=31
    · subst i; exact pathBFirstSlackPureMemoCheck31
    have h:i=32:=by omega
    subst i; exact pathBFirstSlackPureMemoCheck32
  exact pureFullMemoNodeCheck_sound _ _ _ _ E
theorem pathBFirstSlackPureMemo_root : pureRadixSparseDet 10 (pureMemoMinor pathBFirstSlackPureOriginal 10 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11] [0, 1, 2, 3, 4, 7, 8, 9, 10, 11])=pathBFirstSlackPureMemoNode32.value := by
  exact pureFullMemoNodeSound _ _ _ pathBFirstSlackPureMemo_all 10 32 (by decide) (by decide)
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix Astra2.BenzenoidFourAdjacent

/-- The narrow implementation is a lossless change of record layout,
with the same numeric keys and Gaussian integer coefficients. -/
def expRadixToPure (a : ExpRadixTerm) : PureRadixTerm :=
  ⟨a.powerCode,a.angleCode,a.coeff.re,a.coeff.im⟩
def pureRadixToExp (a : PureRadixTerm) : ExpRadixTerm :=
  ⟨a.powerCode,a.angleCode,⟨a.re,a.im⟩⟩

@[simp] lemma pureRadixToExp_toPure (a : ExpRadixTerm) : pureRadixToExp (expRadixToPure a)=a := by
  cases a with
  | mk p q c=>cases c;rfl

lemma expRadixToPure_list_injective : Function.Injective (List.map expRadixToPure) := by
  intro a b h
  have E := congrArg (List.map pureRadixToExp) h
  simpa [List.map_map,Function.comp_def] using E

lemma expRadixToPure_mul (a b : ExpRadixTerm) :
    expRadixToPure (expRadixMul a b)=pureRadixMul (expRadixToPure a) (expRadixToPure b) := rfl
lemma expRadixToPure_scale (c : ℤ) (a : ExpRadixTerm) :
    expRadixToPure (expRadixScale c a)=pureRadixScale c (expRadixToPure a) := rfl
lemma expRadixToPure_key (a : ExpRadixTerm) : pureRadixKey (expRadixToPure a)=expRadixKey a := rfl
lemma expRadixToPure_keyLE (a b : ExpRadixTerm) :
    pureRadixKeyLE (expRadixToPure a) (expRadixToPure b)=expRadixKeyLE a b := rfl

lemma pureRadixMerge_map {α β : Type*} (f : α→β) (ca : α→α→Bool) (cb : β→β→Bool)
    (h : ∀ a b,cb (f a) (f b)=ca a b) (n : ℕ) (l r : List α) :
    (starMergeFuel ca n l r).map f=pureRadixMergeFuel cb n (l.map f) (r.map f) := by
  induction n generalizing l r with
  | zero=>simp [starMergeFuel,pureRadixMergeFuel]
  | succ n ih=>
    cases l with
    | nil=>simp [starMergeFuel,pureRadixMergeFuel]
    | cons a l=>
      cases r with
      | nil=>simp [starMergeFuel,pureRadixMergeFuel]
      | cons b r=>
        by_cases H : ca a b
        · simp only [starMergeFuel,pureRadixMergeFuel,List.map_cons,h,H,if_pos,ih]
        · simp [starMergeFuel,pureRadixMergeFuel,h,H,ih]

lemma pureRadixSort_map {α β : Type*} (f : α→β) (ca : α→α→Bool) (cb : β→β→Bool)
    (h : ∀ a b,cb (f a) (f b)=ca a b) (n : ℕ) (l : List α) :
    (starSortFuel ca n l).map f=pureRadixSortFuel cb n (l.map f) := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>
    by_cases H : l.length≤1
    · simp [starSortFuel,pureRadixSortFuel,H]
    · simp only [starSortFuel,pureRadixSortFuel,List.length_map,if_neg H]
      rw [pureRadixMerge_map f ca cb h,ih,ih]
      simp [List.map_take,List.map_drop]

lemma expRadixCollect_map (p : ExpRadixPoly) :
    (expRadixCollect p).map expRadixToPure=pureRadixCollect (p.map expRadixToPure) := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    simp only [expRadixCollect,List.map_cons,pureRadixCollect,←ih]
    cases hp : expRadixCollect p with
    | nil=>rfl
    | cons b q=>
      by_cases h : expRadixKey a=expRadixKey b
      · have H : pureRadixKey (expRadixToPure a)=pureRadixKey (expRadixToPure b) := h
        simp only [if_pos h,if_pos H,List.map_cons]
        rfl
      · have H : pureRadixKey (expRadixToPure a)≠pureRadixKey (expRadixToPure b) := h
        simp only [if_neg h,if_neg H,List.map_cons]

lemma expRadixToPure_nonzero (a : ExpRadixTerm) :
    a.coeff≠expGZero ↔ (expRadixToPure a).re≠0∨(expRadixToPure a).im≠0 := by
  cases a with
  | mk p q c=>
    cases c with
    | mk r i=>simp [expRadixToPure,expGZero,ExpGaussian.mk.injEq] <;> tauto

lemma expRadixToPure_filter (p : ExpRadixPoly) :
    (p.filter (fun a=>a.coeff≠expGZero)).map expRadixToPure=
      (p.map expRadixToPure).filter (fun a=>a.re≠0∨a.im≠0) := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    by_cases h : a.coeff≠expGZero
    · have h' := (expRadixToPure_nonzero a).mp h
      simp [h,h'] at ih ⊢ <;> exact ih
    · have h' : ¬((expRadixToPure a).re≠0∨(expRadixToPure a).im≠0) := fun H=>h ((expRadixToPure_nonzero a).mpr H)
      simp [h,h'] at ih ⊢ <;> exact ih

theorem expRadixNormalize_map (p : ExpRadixPoly) :
    (expRadixNormalize p).map expRadixToPure=pureRadixNormalize (p.map expRadixToPure) := by
  unfold expRadixNormalize pureRadixNormalize
  rw [expRadixToPure_filter,expRadixCollect_map,pureRadixSort_map expRadixToPure expRadixKeyLE pureRadixKeyLE expRadixToPure_keyLE,
    List.length_map]

lemma expRadixPolyMul_map (a b : ExpRadixPoly) :
    (expRadixPolyMul a b).map expRadixToPure=pureRadixPolyMul (a.map expRadixToPure) (b.map expRadixToPure) := by
  induction a with
  | nil=>rfl
  | cons p a ih=>
    change ((b.map (expRadixMul p)++expRadixPolyMul a b).map expRadixToPure)=
      (b.map expRadixToPure).map (pureRadixMul (expRadixToPure p))++pureRadixPolyMul (a.map expRadixToPure) (b.map expRadixToPure)
    simp only [List.map_append,ih,List.map_map,Function.comp_def,expRadixToPure_mul]

lemma expRadixPolyScale_map (c : ℤ) (p : ExpRadixPoly) :
    (p.map (expRadixScale c)).map expRadixToPure=(p.map expRadixToPure).map (pureRadixScale c) := by
  simp [List.map_map,Function.comp_def,expRadixToPure_scale]

def expRadixMatrixToPure {k : ℕ} (A : Matrix (Fin k) (Fin k) ExpRadixPoly) : PureRadixMatrix k :=
  fun i j=>(A i j).map expRadixToPure

lemma expRadixMatrixToPure_submatrix {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i j : Fin (k+1)) (u v : Fin k) :
    expRadixMatrixToPure (A.submatrix i.succAbove j.succAbove) u v=
      expRadixMatrixToPure A (i.succAbove u) (j.succAbove v) := rfl

lemma expRadixMap_nil (p : ExpRadixPoly) : p.map expRadixToPure=[]↔p=[] := by simp

lemma expRadixPure_rowScore {k : ℕ} (A : Matrix (Fin k) (Fin k) ExpRadixPoly) (i : Fin k) :
    pureRadixRowScore (expRadixMatrixToPure A) i=expRadixRowScore A i := by
  unfold pureRadixRowScore expRadixRowScore expRadixMatrixToPure
  have E : List.ofFn (fun j=>(A i j).map expRadixToPure)=(List.ofFn (A i)).map (fun p=>p.map expRadixToPure) := by
    simp [List.map_ofFn,Function.comp_def]
  rw [E]
  dsimp only
  apply Prod.ext
  · have H (p : List ExpRadixPoly) : ((p.map (fun q=>q.map expRadixToPure)).filter (fun r=>r≠[])).length=
        (p.filter (fun r=>r≠[])).length := by
      induction p with
      | nil=>rfl
      | cons a p ih=>
        by_cases h : a=[]
        · simp [h] at ih ⊢ <;> exact ih
        · simp [h,expRadixMap_nil] at ih ⊢ <;> exact ih
    exact H _
  · simp [List.map_map,Function.comp_def]

lemma expRadixPure_pickRow {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly) :
    pureRadixPickRow (expRadixMatrixToPure A)=expRadixPickRow A := by
  simp only [pureRadixPickRow,expRadixPickRow,expRadixPure_rowScore]

lemma expRadixExpand_map {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i : Fin (k+1)) (C : Fin (k+1)→ExpRadixPoly) :
    (expRadixExpand A i C).map expRadixToPure=
      pureRadixExpand (expRadixMatrixToPure A) i (fun j=>(C j).map expRadixToPure) := by
  unfold expRadixExpand pureRadixExpand
  rw [expRadixNormalize_map,List.map_flatten,List.map_ofFn]
  congr 2
  congr 1
  funext j
  dsimp only [Function.comp_apply]
  by_cases h : A i j=[]
  · simp [h,expRadixMatrixToPure]
  · have H : expRadixMatrixToPure A i j≠[] := fun H=>h ((expRadixMap_nil _).mp H)
    rw [if_neg h,if_neg H,expRadixPolyScale_map,expRadixPolyMul_map]
    rfl

theorem expRadixSparseDet_map (k : ℕ) (A : Matrix (Fin k) (Fin k) ExpRadixPoly) :
    (expRadixSparseDet k A).map expRadixToPure=pureRadixSparseDet k (expRadixMatrixToPure A) := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    unfold expRadixSparseDet pureRadixSparseDet
    dsimp only
    rw [expRadixPure_pickRow,expRadixExpand_map]
    congr 1
    funext j
    by_cases h : A (expRadixPickRow A) j=[]
    · simp [h,expRadixMatrixToPure]
    · have H : expRadixMatrixToPure A (expRadixPickRow A) j≠[] := fun H=>h ((expRadixMap_nil _).mp H)
      rw [if_neg h,if_neg H,ih]
      rfl

lemma pureRadixZeroPhase_eq (m d : ℕ) : pureRadixZeroPhase d m=expRadixZeroPhase m d := by
  unfold expRadixZeroPhase
  induction m with
  | zero=>rfl
  | succ m ih=>simp [pureRadixZeroPhase,expRadixEncode,ih]

lemma expRadixNonconstant_map (m d : ℕ) (p : ExpRadixPoly) :
    (expRadixNonconstant m d p).map expRadixToPure=pureRadixNonconstant m d (p.map expRadixToPure) := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    by_cases H : a.angleCode=expRadixZeroPhase m d
    · simp [expRadixNonconstant,pureRadixNonconstant,pureRadixZeroPhase_eq,expRadixToPure,H] at ih ⊢ <;> exact ih
    · simp [expRadixNonconstant,pureRadixNonconstant,pureRadixZeroPhase_eq,expRadixToPure,H] at ih ⊢ <;> exact ih

lemma expRadixExpandGap_map (m : ℕ) {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i : Fin (k+1)) (C : Fin (k+1)→ExpRadixPoly) :
    (expRadixExpandGap m A i C).map expRadixToPure=
      pureRadixExpandGap m (expRadixMatrixToPure A) i (fun j=>(C j).map expRadixToPure) := by
  unfold expRadixExpandGap pureRadixExpandGap
  rw [expRadixNormalize_map,expRadixNonconstant_map,List.map_flatten,List.map_ofFn]
  congr 3
  congr 1
  funext j
  dsimp only [Function.comp_apply]
  by_cases h : A i j=[]
  · simp [h,expRadixMatrixToPure]
  · have H : expRadixMatrixToPure A i j≠[] := fun H=>h ((expRadixMap_nil _).mp H)
    rw [if_neg h,if_neg H,expRadixPolyScale_map,expRadixPolyMul_map]
    rfl

theorem expRadixRootGapPoly_map (m : ℕ) {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly) :
    (expRadixRootGapPoly m A).map expRadixToPure=pureRadixRootGapPoly m (expRadixMatrixToPure A) := by
  unfold expRadixRootGapPoly pureRadixRootGapPoly
  dsimp only
  rw [expRadixPure_pickRow,expRadixExpandGap_map]
  congr 1
  funext j
  by_cases h : A (expRadixPickRow A) j=[]
  · simp [h,expRadixMatrixToPure]
  · have H : expRadixMatrixToPure A (expRadixPickRow A) j≠[] := fun H=>h ((expRadixMap_nil _).mp H)
    rw [if_neg h,if_neg H,expRadixSparseDet_map]
    rfl

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix
open scoped Matrix BigOperators
def fivePathBUnpack (k q : ℕ) : ExpTerm 18 7 :=
  ⟨fun i=>k / 32^i.val % 32, fun i=>(Int.ofNat (q / 3^i.val % 3))-1⟩
def fivePathBRawPacked (k q : ℕ) (a b : ℤ) : ExpRawTerm 18 7 :=
  ⟨⟨a,b⟩,fivePathBUnpack k q⟩
def fivePathBOriginalRaw (i j : Fin 12) : ExpRawPoly 18 7 :=
  match i.val,j.val with
  | 0,0 => [expRawOne 18 7]
  | 0,1 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 0,3 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 0,7 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 1,0 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 1,1 => [expRawOne 18 7]
  | 1,5 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 1,6 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 2,2 => [expRawOne 18 7]
  | 2,3 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 2,4 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 2,9 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 3,0 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 3,2 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 3,3 => [expRawOne 18 7]
  | 3,8 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 4,2 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 4,4 => [expRawOne 18 7]
  | 4,10 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 4,11 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 5,1 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 5,5 => [expRawOne 18 7, fivePathBRawPacked 34 1093 (1) (0), fivePathBRawPacked 1048578 1093 (1) (0)]
  | 5,6 => [fivePathBRawPacked 32770 1094 (-1) (0)]
  | 5,7 => [fivePathBRawPacked 1073741826 1096 (0) (-1)]
  | 6,1 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 6,5 => [fivePathBRawPacked 32770 1092 (-1) (0)]
  | 6,6 => [expRawOne 18 7, fivePathBRawPacked 1026 1093 (1) (0), fivePathBRawPacked 34359738370 1093 (1) (0)]
  | 6,8 => [fivePathBRawPacked 34359738370 1102 (1) (0)]
  | 7,0 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 7,5 => [fivePathBRawPacked 1073741826 1090 (0) (-1)]
  | 7,7 => [expRawOne 18 7, fivePathBRawPacked 33554434 1093 (1) (0), fivePathBRawPacked 1099511627778 1093 (1) (0)]
  | 7,9 => [fivePathBRawPacked 1099511627778 1120 (1) (0)]
  | 8,3 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 8,6 => [fivePathBRawPacked 34359738370 1084 (1) (0)]
  | 8,8 => [expRawOne 18 7, fivePathBRawPacked 34359738370 1093 (1) (0), fivePathBRawPacked 35184372088834 1093 (1) (0)]
  | 8,10 => [fivePathBRawPacked 35184372088834 1174 (1) (0)]
  | 9,2 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 9,7 => [fivePathBRawPacked 1099511627778 1066 (1) (0)]
  | 9,9 => [expRawOne 18 7, fivePathBRawPacked 1099511627778 1093 (1) (0), fivePathBRawPacked 1125899906842626 1093 (1) (0)]
  | 9,11 => [fivePathBRawPacked 1152921504606846978 1336 (0) (-1)]
  | 10,4 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 10,8 => [fivePathBRawPacked 35184372088834 1012 (1) (0)]
  | 10,10 => [expRawOne 18 7, fivePathBRawPacked 35184372088834 1093 (1) (0), fivePathBRawPacked 36893488147419103234 1093 (1) (0)]
  | 10,11 => [fivePathBRawPacked 37778931862957161709570 1822 (-1) (0)]
  | 11,4 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 11,9 => [fivePathBRawPacked 1152921504606846978 850 (0) (-1)]
  | 11,10 => [fivePathBRawPacked 37778931862957161709570 364 (-1) (0)]
  | 11,11 => [expRawOne 18 7, fivePathBRawPacked 36028797018963970 1093 (1) (0), fivePathBRawPacked 1180591620717411303426 1093 (1) (0)]
  | _,_ => []

def fivePathBSchurCenter9 : Fin 3→Fin 12 := ![1,3,4]
def fivePathBSchurRetained9 : Fin 9→Fin 12 := ![0,5,6,7,2,8,9,10,11]
noncomputable def fivePathBSchurCenterRetained9 : Fin 3 ⊕ Fin 9 ≃ Fin 12 :=
  Equiv.ofBijective (Sum.elim fivePathBSchurCenter9 fivePathBSchurRetained9) (by decide +kernel)
def fivePathBSchurSourceRaw9 (i j : Fin 9) : ExpRawPoly 18 7 :=
  expRawNormalize (fivePathBOriginalRaw (fivePathBSchurRetained9 i) (fivePathBSchurRetained9 j) ++
    (expRawPolyMul (fivePathBOriginalRaw (fivePathBSchurRetained9 i) (fivePathBSchurCenter9 0))
      (fivePathBOriginalRaw (fivePathBSchurCenter9 0) (fivePathBSchurRetained9 j))).map (expRawScale (-1)) ++
    (expRawPolyMul (fivePathBOriginalRaw (fivePathBSchurRetained9 i) (fivePathBSchurCenter9 1))
      (fivePathBOriginalRaw (fivePathBSchurCenter9 1) (fivePathBSchurRetained9 j))).map (expRawScale (-1)) ++
    (expRawPolyMul (fivePathBOriginalRaw (fivePathBSchurRetained9 i) (fivePathBSchurCenter9 2))
      (fivePathBOriginalRaw (fivePathBSchurCenter9 2) (fivePathBSchurRetained9 j))).map (expRawScale (-1)))
def fivePathBSchurRaw9 (i j : Fin 9) : ExpRawPoly 18 7 :=
  match i.val,j.val with
  | 0,0 => [expRawOne 18 7, fivePathBRawPacked 2 1093 (2) (0)]
  | 0,1 => [fivePathBRawPacked 2 1093 (1) (0)]
  | 0,2 => [fivePathBRawPacked 2 1093 (1) (0)]
  | 0,3 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 0,4 => [fivePathBRawPacked 2 1093 (1) (0)]
  | 0,5 => [fivePathBRawPacked 2 1093 (1) (0)]
  | 1,0 => [fivePathBRawPacked 2 1093 (1) (0)]
  | 1,1 => [expRawOne 18 7, fivePathBRawPacked 2 1093 (1) (0), fivePathBRawPacked 1048578 1093 (1) (0), fivePathBRawPacked 34 1093 (1) (0)]
  | 1,2 => [fivePathBRawPacked 2 1093 (1) (0), fivePathBRawPacked 32770 1094 (-1) (0)]
  | 1,3 => [fivePathBRawPacked 1073741826 1096 (0) (-1)]
  | 2,0 => [fivePathBRawPacked 2 1093 (1) (0)]
  | 2,1 => [fivePathBRawPacked 2 1093 (1) (0), fivePathBRawPacked 32770 1092 (-1) (0)]
  | 2,2 => [expRawOne 18 7, fivePathBRawPacked 2 1093 (1) (0), fivePathBRawPacked 34359738370 1093 (1) (0), fivePathBRawPacked 1026 1093 (1) (0)]
  | 2,5 => [fivePathBRawPacked 34359738370 1102 (1) (0)]
  | 3,0 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 3,1 => [fivePathBRawPacked 1073741826 1090 (0) (-1)]
  | 3,3 => [expRawOne 18 7, fivePathBRawPacked 1099511627778 1093 (1) (0), fivePathBRawPacked 33554434 1093 (1) (0)]
  | 3,6 => [fivePathBRawPacked 1099511627778 1120 (1) (0)]
  | 4,0 => [fivePathBRawPacked 2 1093 (1) (0)]
  | 4,4 => [expRawOne 18 7, fivePathBRawPacked 2 1093 (2) (0)]
  | 4,5 => [fivePathBRawPacked 2 1093 (1) (0)]
  | 4,6 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 4,7 => [fivePathBRawPacked 2 1093 (1) (0)]
  | 4,8 => [fivePathBRawPacked 2 1093 (1) (0)]
  | 5,0 => [fivePathBRawPacked 2 1093 (1) (0)]
  | 5,2 => [fivePathBRawPacked 34359738370 1084 (1) (0)]
  | 5,4 => [fivePathBRawPacked 2 1093 (1) (0)]
  | 5,5 => [expRawOne 18 7, fivePathBRawPacked 2 1093 (1) (0), fivePathBRawPacked 35184372088834 1093 (1) (0), fivePathBRawPacked 34359738370 1093 (1) (0)]
  | 5,7 => [fivePathBRawPacked 35184372088834 1174 (1) (0)]
  | 6,3 => [fivePathBRawPacked 1099511627778 1066 (1) (0)]
  | 6,4 => [fivePathBRawPacked 1 1093 (0) (1)]
  | 6,6 => [expRawOne 18 7, fivePathBRawPacked 1125899906842626 1093 (1) (0), fivePathBRawPacked 1099511627778 1093 (1) (0)]
  | 6,8 => [fivePathBRawPacked 1152921504606846978 1336 (0) (-1)]
  | 7,4 => [fivePathBRawPacked 2 1093 (1) (0)]
  | 7,5 => [fivePathBRawPacked 35184372088834 1012 (1) (0)]
  | 7,7 => [expRawOne 18 7, fivePathBRawPacked 2 1093 (1) (0), fivePathBRawPacked 36893488147419103234 1093 (1) (0), fivePathBRawPacked 35184372088834 1093 (1) (0)]
  | 7,8 => [fivePathBRawPacked 2 1093 (1) (0), fivePathBRawPacked 37778931862957161709570 1822 (-1) (0)]
  | 8,4 => [fivePathBRawPacked 2 1093 (1) (0)]
  | 8,6 => [fivePathBRawPacked 1152921504606846978 850 (0) (-1)]
  | 8,7 => [fivePathBRawPacked 2 1093 (1) (0), fivePathBRawPacked 37778931862957161709570 364 (-1) (0)]
  | 8,8 => [expRawOne 18 7, fivePathBRawPacked 2 1093 (1) (0), fivePathBRawPacked 1180591620717411303426 1093 (1) (0), fivePathBRawPacked 36028797018963970 1093 (1) (0)]
  | _,_ => []

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix
local instance (n m d:ℕ)(a:ExpRadixTerm):Decidable (expRadixGood n m d a) := by
  unfold expRadixGood expRadixFits
  infer_instance
def pathBFirstSlackOriginalRadix : Matrix (Fin 12) (Fin 12) ExpRadixPoly :=
  fun i j=>(pathBFirstSlackPureOriginal i j).map pureRadixToExp
theorem pathBFirstSlackOriginalRadix_good : expRadixMatrixGood 18 7 12 pathBFirstSlackOriginalRadix := by
  have H : ∀ i j:Fin 12,(pathBFirstSlackOriginalRadix i j).all (fun a=>decide (expRadixGood 18 7 1 a))=true := by
    decide +kernel
  intro i j a ha
  exact of_decide_eq_true (List.all_eq_true.mp (H i j) a ha)
lemma pathBFirstSlackRadixDigit_div_pow (a i:ℕ): expRadixDigit a i=a/32^i%32 := by
  induction i generalizing a with
  | zero=>simp [expRadixDigit]
  | succ i ih=>
    rw [expRadixDigit,ih,Nat.div_div_eq_div_mul,pow_succ]
    rw [Nat.mul_comm 32]
lemma pathBFirstSlackRadixTerm_raw (p q r:ℕ)(a b:ℤ)
    (h:∀ i:Fin 7,(expRadixDecode 7 r i:ℤ)-1=((q/3^i.val%3:ℕ):ℤ)-1):
    expRadixRaw 18 7 1 ⟨p,r,⟨a,b⟩⟩=fivePathBRawPacked p q a b := by
  unfold expRadixRaw fivePathBRawPacked fivePathBUnpack
  congr 1
  apply ExpTerm.ext
  · intro i
    exact pathBFirstSlackRadixDigit_div_pow p i.val
  · exact h
lemma pathBFirstSlackRawOne : expRawOne 18 7=fivePathBRawPacked 0 1093 1 0 := by
  unfold expRawOne expKeyZero fivePathBRawPacked fivePathBUnpack
  congr 1
  apply ExpTerm.ext
  · intro i; simp
  · intro i; fin_cases i <;> rfl
lemma pathBFirstSlackOriginalRadixTerm00_raw : expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩=fivePathBRawPacked 0 1093 (1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm01_raw : expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩=fivePathBRawPacked 1 1093 (0) (1) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm02_raw : expRadixRaw 18 7 1 ⟨34,1108378657,⟨(1),(0)⟩⟩=fivePathBRawPacked 34 1093 (1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm03_raw : expRadixRaw 18 7 1 ⟨1026,1108378657,⟨(1),(0)⟩⟩=fivePathBRawPacked 1026 1093 (1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm04_raw : expRadixRaw 18 7 1 ⟨32770,1108378656,⟨(-1),(0)⟩⟩=fivePathBRawPacked 32770 1092 (-1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm05_raw : expRadixRaw 18 7 1 ⟨32770,1108378658,⟨(-1),(0)⟩⟩=fivePathBRawPacked 32770 1094 (-1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm06_raw : expRadixRaw 18 7 1 ⟨1048578,1108378657,⟨(1),(0)⟩⟩=fivePathBRawPacked 1048578 1093 (1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm07_raw : expRadixRaw 18 7 1 ⟨33554434,1108378657,⟨(1),(0)⟩⟩=fivePathBRawPacked 33554434 1093 (1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm08_raw : expRadixRaw 18 7 1 ⟨1073741826,1108378625,⟨(0),(-1)⟩⟩=fivePathBRawPacked 1073741826 1090 (0) (-1) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm09_raw : expRadixRaw 18 7 1 ⟨1073741826,1108378689,⟨(0),(-1)⟩⟩=fivePathBRawPacked 1073741826 1096 (0) (-1) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm10_raw : expRadixRaw 18 7 1 ⟨34359738370,1108377633,⟨(1),(0)⟩⟩=fivePathBRawPacked 34359738370 1084 (1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm11_raw : expRadixRaw 18 7 1 ⟨34359738370,1108378657,⟨(1),(0)⟩⟩=fivePathBRawPacked 34359738370 1093 (1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm12_raw : expRadixRaw 18 7 1 ⟨34359738370,1108379681,⟨(1),(0)⟩⟩=fivePathBRawPacked 34359738370 1102 (1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm13_raw : expRadixRaw 18 7 1 ⟨1099511627778,1108345889,⟨(1),(0)⟩⟩=fivePathBRawPacked 1099511627778 1066 (1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm14_raw : expRadixRaw 18 7 1 ⟨1099511627778,1108378657,⟨(1),(0)⟩⟩=fivePathBRawPacked 1099511627778 1093 (1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm15_raw : expRadixRaw 18 7 1 ⟨1099511627778,1108411425,⟨(1),(0)⟩⟩=fivePathBRawPacked 1099511627778 1120 (1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm16_raw : expRadixRaw 18 7 1 ⟨35184372088834,1107330081,⟨(1),(0)⟩⟩=fivePathBRawPacked 35184372088834 1012 (1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm17_raw : expRadixRaw 18 7 1 ⟨35184372088834,1108378657,⟨(1),(0)⟩⟩=fivePathBRawPacked 35184372088834 1093 (1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm18_raw : expRadixRaw 18 7 1 ⟨35184372088834,1109427233,⟨(1),(0)⟩⟩=fivePathBRawPacked 35184372088834 1174 (1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm19_raw : expRadixRaw 18 7 1 ⟨1125899906842626,1108378657,⟨(1),(0)⟩⟩=fivePathBRawPacked 1125899906842626 1093 (1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm20_raw : expRadixRaw 18 7 1 ⟨36028797018963970,1108378657,⟨(1),(0)⟩⟩=fivePathBRawPacked 36028797018963970 1093 (1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm21_raw : expRadixRaw 18 7 1 ⟨1152921504606846978,1074824225,⟨(0),(-1)⟩⟩=fivePathBRawPacked 1152921504606846978 850 (0) (-1) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm22_raw : expRadixRaw 18 7 1 ⟨1152921504606846978,1141933089,⟨(0),(-1)⟩⟩=fivePathBRawPacked 1152921504606846978 1336 (0) (-1) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm23_raw : expRadixRaw 18 7 1 ⟨36893488147419103234,1108378657,⟨(1),(0)⟩⟩=fivePathBRawPacked 36893488147419103234 1093 (1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm24_raw : expRadixRaw 18 7 1 ⟨1180591620717411303426,1108378657,⟨(1),(0)⟩⟩=fivePathBRawPacked 1180591620717411303426 1093 (1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm25_raw : expRadixRaw 18 7 1 ⟨37778931862957161709570,34636833,⟨(-1),(0)⟩⟩=fivePathBRawPacked 37778931862957161709570 364 (-1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathBFirstSlackOriginalRadixTerm26_raw : expRadixRaw 18 7 1 ⟨37778931862957161709570,2182120481,⟨(-1),(0)⟩⟩=fivePathBRawPacked 37778931862957161709570 1822 (-1) (0) :=
  pathBFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
theorem pathBFirstSlackOriginalRadix_erase (i j:Fin 12) :
    (pathBFirstSlackOriginalRadix i j).map (expRadixRaw 18 7 1)=fivePathBOriginalRaw i j := by
  fin_cases i
  · fin_cases j
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 18 7]
      simp only [pathBFirstSlackOriginalRadixTerm00_raw,pathBFirstSlackRawOne]
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
    · rfl
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 18 7]
      simp only [pathBFirstSlackOriginalRadixTerm00_raw,pathBFirstSlackRawOne]
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 18 7]
      simp only [pathBFirstSlackOriginalRadixTerm00_raw,pathBFirstSlackRawOne]
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
    · rfl
    · rfl
  · fin_cases j
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 18 7]
      simp only [pathBFirstSlackOriginalRadixTerm00_raw,pathBFirstSlackRawOne]
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 18 7]
      simp only [pathBFirstSlackOriginalRadixTerm00_raw,pathBFirstSlackRawOne]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
  · fin_cases j
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨34,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨1048578,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 18 7, fivePathBRawPacked 34 1093 (1) (0), fivePathBRawPacked 1048578 1093 (1) (0)]
      simp only [pathBFirstSlackOriginalRadixTerm00_raw,pathBFirstSlackOriginalRadixTerm02_raw,pathBFirstSlackOriginalRadixTerm06_raw,pathBFirstSlackRawOne]
    · change [expRadixRaw 18 7 1 ⟨32770,1108378658,⟨(-1),(0)⟩⟩] = [fivePathBRawPacked 32770 1094 (-1) (0)]
      simp only [pathBFirstSlackOriginalRadixTerm05_raw]
    · change [expRadixRaw 18 7 1 ⟨1073741826,1108378689,⟨(0),(-1)⟩⟩] = [fivePathBRawPacked 1073741826 1096 (0) (-1)]
      simp only [pathBFirstSlackOriginalRadixTerm09_raw]
    · rfl
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨32770,1108378656,⟨(-1),(0)⟩⟩] = [fivePathBRawPacked 32770 1092 (-1) (0)]
      simp only [pathBFirstSlackOriginalRadixTerm04_raw]
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨1026,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨34359738370,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 18 7, fivePathBRawPacked 1026 1093 (1) (0), fivePathBRawPacked 34359738370 1093 (1) (0)]
      simp only [pathBFirstSlackOriginalRadixTerm00_raw,pathBFirstSlackOriginalRadixTerm03_raw,pathBFirstSlackOriginalRadixTerm11_raw,pathBFirstSlackRawOne]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨34359738370,1108379681,⟨(1),(0)⟩⟩] = [fivePathBRawPacked 34359738370 1102 (1) (0)]
      simp only [pathBFirstSlackOriginalRadixTerm12_raw]
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1073741826,1108378625,⟨(0),(-1)⟩⟩] = [fivePathBRawPacked 1073741826 1090 (0) (-1)]
      simp only [pathBFirstSlackOriginalRadixTerm08_raw]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨33554434,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨1099511627778,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 18 7, fivePathBRawPacked 33554434 1093 (1) (0), fivePathBRawPacked 1099511627778 1093 (1) (0)]
      simp only [pathBFirstSlackOriginalRadixTerm00_raw,pathBFirstSlackOriginalRadixTerm07_raw,pathBFirstSlackOriginalRadixTerm14_raw,pathBFirstSlackRawOne]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1099511627778,1108411425,⟨(1),(0)⟩⟩] = [fivePathBRawPacked 1099511627778 1120 (1) (0)]
      simp only [pathBFirstSlackOriginalRadixTerm15_raw]
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨34359738370,1108377633,⟨(1),(0)⟩⟩] = [fivePathBRawPacked 34359738370 1084 (1) (0)]
      simp only [pathBFirstSlackOriginalRadixTerm10_raw]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨34359738370,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨35184372088834,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 18 7, fivePathBRawPacked 34359738370 1093 (1) (0), fivePathBRawPacked 35184372088834 1093 (1) (0)]
      simp only [pathBFirstSlackOriginalRadixTerm00_raw,pathBFirstSlackOriginalRadixTerm11_raw,pathBFirstSlackOriginalRadixTerm17_raw,pathBFirstSlackRawOne]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨35184372088834,1109427233,⟨(1),(0)⟩⟩] = [fivePathBRawPacked 35184372088834 1174 (1) (0)]
      simp only [pathBFirstSlackOriginalRadixTerm18_raw]
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1099511627778,1108345889,⟨(1),(0)⟩⟩] = [fivePathBRawPacked 1099511627778 1066 (1) (0)]
      simp only [pathBFirstSlackOriginalRadixTerm13_raw]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨1099511627778,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨1125899906842626,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 18 7, fivePathBRawPacked 1099511627778 1093 (1) (0), fivePathBRawPacked 1125899906842626 1093 (1) (0)]
      simp only [pathBFirstSlackOriginalRadixTerm00_raw,pathBFirstSlackOriginalRadixTerm14_raw,pathBFirstSlackOriginalRadixTerm19_raw,pathBFirstSlackRawOne]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1152921504606846978,1141933089,⟨(0),(-1)⟩⟩] = [fivePathBRawPacked 1152921504606846978 1336 (0) (-1)]
      simp only [pathBFirstSlackOriginalRadixTerm22_raw]
  · fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨35184372088834,1107330081,⟨(1),(0)⟩⟩] = [fivePathBRawPacked 35184372088834 1012 (1) (0)]
      simp only [pathBFirstSlackOriginalRadixTerm16_raw]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨35184372088834,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨36893488147419103234,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 18 7, fivePathBRawPacked 35184372088834 1093 (1) (0), fivePathBRawPacked 36893488147419103234 1093 (1) (0)]
      simp only [pathBFirstSlackOriginalRadixTerm00_raw,pathBFirstSlackOriginalRadixTerm17_raw,pathBFirstSlackOriginalRadixTerm23_raw,pathBFirstSlackRawOne]
    · change [expRadixRaw 18 7 1 ⟨37778931862957161709570,2182120481,⟨(-1),(0)⟩⟩] = [fivePathBRawPacked 37778931862957161709570 1822 (-1) (0)]
      simp only [pathBFirstSlackOriginalRadixTerm26_raw]
  · fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathBRawPacked 1 1093 (0) (1)]
      simp only [pathBFirstSlackOriginalRadixTerm01_raw]
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1152921504606846978,1074824225,⟨(0),(-1)⟩⟩] = [fivePathBRawPacked 1152921504606846978 850 (0) (-1)]
      simp only [pathBFirstSlackOriginalRadixTerm21_raw]
    · change [expRadixRaw 18 7 1 ⟨37778931862957161709570,34636833,⟨(-1),(0)⟩⟩] = [fivePathBRawPacked 37778931862957161709570 364 (-1) (0)]
      simp only [pathBFirstSlackOriginalRadixTerm25_raw]
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨36028797018963970,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨1180591620717411303426,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 18 7, fivePathBRawPacked 36028797018963970 1093 (1) (0), fivePathBRawPacked 1180591620717411303426 1093 (1) (0)]
      simp only [pathBFirstSlackOriginalRadixTerm00_raw,pathBFirstSlackOriginalRadixTerm20_raw,pathBFirstSlackOriginalRadixTerm24_raw,pathBFirstSlackRawOne]
theorem pathBFirstSlackOriginalRadix_eval (v:Fin 18→ℝ)(φ:Fin 7→ℝ):
    expRadixMatrixEval v φ pathBFirstSlackOriginalRadix=expRawMatrixEval v φ fivePathBOriginalRaw := by
  ext i j
  change expRadixSum 1 v φ (pathBFirstSlackOriginalRadix i j)=expRawSum v φ (fivePathBOriginalRaw i j)
  rw [expRadixSum_erase,pathBFirstSlackOriginalRadix_erase]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix
def pathBFirstSlackCofactorMatrix : Matrix (Fin 10) (Fin 10) ExpRadixPoly :=
  pathBFirstSlackOriginalRadix.submatrix ![0,1,2,3,4,7,8,9,10,11] ![0,1,2,3,4,7,8,9,10,11]
def pathBFirstSlackCofactorPoly : ExpRadixPoly :=
  pathBFirstSlackPureMemoNode32.value.map pureRadixToExp
lemma pathBFirstSlackPureExpInverse (p:PureRadixTerm) : expRadixToPure (pureRadixToExp p)=p := by
  cases p
  rfl
theorem pathBFirstSlackCofactorRadix_exact :
    expRadixSparseDet 10 pathBFirstSlackCofactorMatrix=pathBFirstSlackCofactorPoly := by
  apply expRadixToPure_list_injective
  rw [expRadixSparseDet_map]
  have H : expRadixMatrixToPure pathBFirstSlackCofactorMatrix=pureMemoMinor pathBFirstSlackPureOriginal 10 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11] [0, 1, 2, 3, 4, 7, 8, 9, 10, 11] := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [H,pathBFirstSlackPureMemo_root]
  simp [pathBFirstSlackCofactorPoly,List.map_map,Function.comp_def,pathBFirstSlackPureExpInverse]
theorem pathBFirstSlackCofactorRadix_eval (v:Fin 18→ℝ)(φ:Fin 7→ℝ):
    expRadixSum 10 v φ pathBFirstSlackCofactorPoly=(expRadixMatrixEval v φ pathBFirstSlackCofactorMatrix).det := by
  rw [←pathBFirstSlackCofactorRadix_exact]
  exact (expRadixSparseDet_correct v φ 10 _ (fun i j=>pathBFirstSlackOriginalRadix_good (![0,1,2,3,4,7,8,9,10,11] i) (![0,1,2,3,4,7,8,9,10,11] j)) (by decide)).2
theorem pathBFirstSlackCofactorRaw_eval (v:Fin 18→ℝ)(φ:Fin 7→ℝ):
    expRadixSum 10 v φ pathBFirstSlackCofactorPoly=((expRawMatrixEval v φ fivePathBOriginalRaw).submatrix ![0,1,2,3,4,7,8,9,10,11] ![0,1,2,3,4,7,8,9,10,11]).det := by
  rw [pathBFirstSlackCofactorRadix_eval]
  have E : expRadixMatrixEval v φ pathBFirstSlackCofactorMatrix=
      (expRadixMatrixEval v φ pathBFirstSlackOriginalRadix).submatrix ![0,1,2,3,4,7,8,9,10,11] ![0,1,2,3,4,7,8,9,10,11] := rfl
  rw [E,pathBFirstSlackOriginalRadix_eval]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidFourAdjacent

/-- Kernel-transparent exact sort for the real finite rational budget;
the optimized library well-founded sort is not kernel-computable. -/
def expCostsTransparentCompact (a : ExpCosts) : ExpCosts :=
  expCostsCollapse (starSortFuel (fun p q=>decide (p.1≤q.1)) a.length a)

lemma expCostsTransparentCompact_sound (v : ℕ→ℝ) (a : ExpCosts) :
    expCostsValue v (expCostsTransparentCompact a)=expCostsValue v a := by
  rw [expCostsTransparentCompact,expCostsCollapse_sound]
  exact expCostsValue_perm v (starSortFuel_perm _ _ _)

theorem expCostsBudget_transparent (v : ℕ→ℝ) (pay spare capacity : ExpCosts)
    (hv : ∀ i,0≤v i) (hs : ∀ p∈spare,0≤p.2)
    (h : expCostsTransparentCompact (pay++spare)=capacity) :
    expCostsValue v pay≤expCostsValue v capacity := by
  have H := expCostsTransparentCompact_sound v (pay++spare)
  rw [h,expCostsValue_append] at H
  rw [H]
  exact le_add_of_nonneg_right (expCostsValue_nonneg v spare hv hs)
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathBIndependentSector16PosTable : List (ℕ×PathBPackedTerm) := [
  (138,(1246704751477586336415756,1822,8)),
  (146,(1246704751478685848043532,1822,10)),
  (174,(1246704751477586369970188,1822,5)),
  (282,(1246704752603486243258382,1822,4)),
  (283,(1246704751512770708504590,1822,5)),
  (441,(1246704752638670615347216,1822,2)),
  (444,(1246704751513870220132368,1822,5)),
  (461,(1246704751477586369970192,1822,1)),
  (547,(1246704752639770126974994,1822,1)),
  (551,(1246704752638670648901650,1822,1)),
  (736,(1246705904399090976817169,607,1)),
  (737,(1246705904434275348906001,607,2)),
  (1023,(1208926972571318153641999,1336,2)),
  (1024,(1208963866059465572745231,1336,3)),
  (1143,(1208926972572417665269777,1336,1)),
  (1144,(1208963866060565084373009,1336,2)),
  (1153,(1208926972571318187196433,1336,1)),
  (1154,(1208963866059465606299665,1336,2)),
  (1204,(1208926972571318153641997,931,1)),
  (1223,(1208926972571318153641999,931,2)),
  (1224,(1208926972572417665269775,931,1)),
  (1229,(1208926972571318187196431,931,1)),
  (1250,(1208926972572417665269777,931,1)),
  (1252,(1208926972571318187196433,931,1)),
  (1316,(1208925819649813546795020,1174,2)),
  (1644,(1210106411270530991652880,1174,1)),
  (1760,(1208928125493922272116754,1174,1)),
  (1768,(1208928125492822794043410,1174,1)),
  (1839,(1246704751512770708504590,1903,2)),
  (1893,(1246704752638670615347216,1903,2)),
  (1894,(1246704751513870220132368,1903,3)),
  (1904,(1246704751512770742059024,1903,1)),
  (1945,(1246704752639770126974994,1903,1)),
  (1948,(1246704752638670648901650,1903,1)),
  (2476,(1208926972572417665269775,1363,2))]
def pathBIndependentSector16PosPacked (i:ℕ):PathBPackedTerm := ((pathBIndependentSector16PosTable.find? fun p=>p.1==i).map Prod.snd).getD (0,0,0)
def pathBIndependentSector16PosTerm (i:ℕ):ExpTerm 18 7 := pathBUnpack (pathBIndependentSector16PosPacked i)
def pathBIndependentSector16PosCapacity : ExpCosts := [(138,8), (146,10), (174,5), (282,4), (283,5), (441,2), (444,5), (461,1), (547,1), (551,1), (736,1), (737,2), (1023,2), (1024,3), (1143,1), (1144,2), (1153,1), (1154,2), (1204,1), (1223,2), (1224,1), (1229,1), (1250,1), (1252,1), (1316,2), (1644,1), (1760,1), (1768,1), (1839,2), (1893,2), (1894,3), (1904,1), (1945,1), (1948,1), (2476,2)]
def pathBIndependentSector16NegTable : List (ℕ×PathBPackedTerm) := [
  (9,(1246705904434275315351565,1660,1)),
  (28,(1246705904434275315351567,1660,2)),
  (29,(1246705904435374826979343,1660,1)),
  (34,(1246705904434275348905999,1660,1)),
  (55,(1246705904435374826979345,1660,1)),
  (57,(1246705904434275348906001,1660,1)),
  (71,(1208926972572417665269775,1282,1))]
def pathBIndependentSector16NegPacked (i:ℕ):PathBPackedTerm := ((pathBIndependentSector16NegTable.find? fun p=>p.1==i).map Prod.snd).getD (0,0,0)
def pathBIndependentSector16NegTerm (i:ℕ):ExpTerm 18 7 := pathBUnpack (pathBIndependentSector16NegPacked i)
def pathBIndependentSector16NegCapacity : ExpCosts := [(9,1), (28,2), (29,1), (34,1), (55,1), (57,1), (71,1)]
def pathBIndependentSector16Debt009 : ExpDebt := ⟨9,[.two 1 (1) (1) (.amgm 138 282 1 2) (.direct 1204 (1/2))]⟩
def pathBIndependentSector16Debt028 : ExpDebt := ⟨28,[.two 1 (1) (1) (.amgm 283 441 1 (1/2)) (.direct 1223 (1/2)), .two 1 (-1) (1) (.amgm 1023 1024 1 (1/2)) (.amgm 1839 1893 1 (1/2))]⟩
def pathBIndependentSector16Debt029 : ExpDebt := ⟨29,[.two 1 (1) (1) (.amgm 146 547 1 4) (.amgm 1223 1224 (1/4) (1/2))]⟩
def pathBIndependentSector16Debt034 : ExpDebt := ⟨34,[.two 1 (1) (1) (.amgm 174 551 1 2) (.amgm 1223 1229 (1/4) (1/2))]⟩
def pathBIndependentSector16Debt055 : ExpDebt := ⟨55,[.two (1/2) (1) (1) (.amgm 444 547 1 4) (.direct 1250 (1/2)), .two (1/2) (-1) (1) (.amgm 1143 1144 1 (1/4)) (.amgm 1894 1945 1 (1/2))]⟩
def pathBIndependentSector16Debt057 : ExpDebt := ⟨57,[.two (7/60) (1) (1) (.amgm 461 551 1 (1/4)) (.direct 1252 (1/2)), .two (2/15) (1) (1) (.amgm 461 551 1 4) (.direct 1252 (1/2)), .two (1/4) (-1) (1) (.amgm 736 737 1 4) (.amgm 1644 1768 1 2), .two (1/2) (-1) (1) (.amgm 1153 1154 1 1) (.amgm 1904 1948 1 2)]⟩
def pathBIndependentSector16Debt071 : ExpDebt := ⟨71,[.two 1 (-1) (1) (.amgm 1316 1760 1 1) (.direct 2476 1)]⟩
def pathBIndependentSector16DebtBook : List ExpDebt := [pathBIndependentSector16Debt009, pathBIndependentSector16Debt028, pathBIndependentSector16Debt029, pathBIndependentSector16Debt034, pathBIndependentSector16Debt055, pathBIndependentSector16Debt057, pathBIndependentSector16Debt071]
def pathBIndependentSector16Spare : ExpCosts := [(138,6), (146,6), (174,3), (282,(7/2)), (283,(9/2)), (444,3), (461,(7/16)), (547,(5/8)), (737,(31/16)), (1023,(3/2)), (1024,1), (1143,(7/8)), (1153,(1/2)), (1154,(3/2)), (1224,(1/2)), (1229,(1/2)), (1250,(1/2)), (1252,(3/4)), (1316,1), (1644,(1/2)), (1768,(7/8)), (1839,(3/2)), (1894,(11/4)), (1948,(3/4))]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathBIndependentSector16Debt009_valid : ∀ a∈pathBIndependentSector16Debt009.charges, expChargeValid pathBIndependentSector16PosTerm pathBLower pathBCap pathBUnbounded (pathBIndependentSector16NegTerm 9) a := by
  decide +kernel
theorem pathBIndependentSector16Debt028_valid : ∀ a∈pathBIndependentSector16Debt028.charges, expChargeValid pathBIndependentSector16PosTerm pathBLower pathBCap pathBUnbounded (pathBIndependentSector16NegTerm 28) a := by
  decide +kernel
theorem pathBIndependentSector16Debt029_valid : ∀ a∈pathBIndependentSector16Debt029.charges, expChargeValid pathBIndependentSector16PosTerm pathBLower pathBCap pathBUnbounded (pathBIndependentSector16NegTerm 29) a := by
  decide +kernel
theorem pathBIndependentSector16Debt034_valid : ∀ a∈pathBIndependentSector16Debt034.charges, expChargeValid pathBIndependentSector16PosTerm pathBLower pathBCap pathBUnbounded (pathBIndependentSector16NegTerm 34) a := by
  decide +kernel
theorem pathBIndependentSector16Debt055_valid : ∀ a∈pathBIndependentSector16Debt055.charges, expChargeValid pathBIndependentSector16PosTerm pathBLower pathBCap pathBUnbounded (pathBIndependentSector16NegTerm 55) a := by
  decide +kernel
theorem pathBIndependentSector16Debt057_valid : ∀ a∈pathBIndependentSector16Debt057.charges, expChargeValid pathBIndependentSector16PosTerm pathBLower pathBCap pathBUnbounded (pathBIndependentSector16NegTerm 57) a := by
  decide +kernel
theorem pathBIndependentSector16Debt071_valid : ∀ a∈pathBIndependentSector16Debt071.charges, expChargeValid pathBIndependentSector16PosTerm pathBLower pathBCap pathBUnbounded (pathBIndependentSector16NegTerm 71) a := by
  decide +kernel
theorem pathBIndependentSector16DebtBook_valid : ∀ e∈pathBIndependentSector16DebtBook,∀ a∈e.charges,
    expChargeValid pathBIndependentSector16PosTerm pathBLower pathBCap pathBUnbounded (pathBIndependentSector16NegTerm e.index) a := by
  intro e he
  simp only [pathBIndependentSector16DebtBook,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pathBIndependentSector16Debt009_valid
  · exact pathBIndependentSector16Debt028_valid
  · exact pathBIndependentSector16Debt029_valid
  · exact pathBIndependentSector16Debt034_valid
  · exact pathBIndependentSector16Debt055_valid
  · exact pathBIndependentSector16Debt057_valid
  · exact pathBIndependentSector16Debt071_valid
theorem pathBIndependentSector16DebtBook_debt : pathBIndependentSector16DebtBook.map (fun e=>(e.index,expDebtAmount e))=pathBIndependentSector16NegCapacity := by
  decide +kernel
theorem pathBIndependentSector16DebtBook_budget : expCostsTransparentCompact (pathBIndependentSector16DebtBook.flatMap expDebtCosts++pathBIndependentSector16Spare)=pathBIndependentSector16PosCapacity := by
  decide +kernel
theorem pathBIndependentSector16Spare_nonneg : ∀ p∈pathBIndependentSector16Spare,0≤p.2 := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathBIndependentSector16_angular_budget (v:Fin 18→ℝ)(θ:Fin 7→ℝ)
    (hn:∀ i,0≤v i)(hl:∀ p∈pathBLower,(v p.2)^2≤v p.1)
    (hc:∀ i,i≠pathBUnbounded→v i≤(pathBCap i:ℝ)):
    expCostsValue (fun i=>expTermValue v θ (pathBIndependentSector16NegTerm i)) pathBIndependentSector16NegCapacity≤
      expCostsValue (fun i=>expTermValue v θ (pathBIndependentSector16PosTerm i)) pathBIndependentSector16PosCapacity := by
  have H := expDebtBook_sound (pathBCone v hn hl hc) θ pathBIndependentSector16PosTerm pathBIndependentSector16NegTerm pathBIndependentSector16DebtBook pathBIndependentSector16DebtBook_valid
  rw [pathBIndependentSector16DebtBook_debt] at H
  exact H.trans (expCostsBudget_transparent _ _ _ _ (fun i=>expTermValue_nonneg v θ hn _) pathBIndependentSector16Spare_nonneg pathBIndependentSector16DebtBook_budget)
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior

/-- An in-range word is the exact numerical encoding of its decoded digits. -/
lemma expRadixFits_of_lt (n a : ℕ) (h : a<32^n) : expRadixFits n a := by
  induction n generalizing a with
  | zero =>
    simp [expRadixFits,expRadixEncode] at ⊢
    norm_num at h
    omega
  | succ n ih =>
    have H : a/32<32^n := by rw [pow_succ] at h;omega
    have I:=ih (a/32) H
    unfold expRadixFits at I ⊢
    change a%32+32*expRadixEncode n (expRadixDecode n (a/32))=a
    rw [I]
    omega

lemma expRadixDigit_lt (a i : ℕ) : expRadixDigit a i<32 := by
  induction i generalizing a with
  | zero=>exact Nat.mod_lt _ (by decide)
  | succ i ih=>exact ih (a/32)

lemma expRadixEncode_single (n : ℕ) (i : Fin n) (k : ℕ) :
    expRadixEncode n (expSingle i k)=k*32^i.val := by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · change k+32*expRadixEncode n (fun j=>expSingle (0:Fin (n+1)) k j.succ)=k*32^0
      have E : (fun j : Fin n=>expSingle (0:Fin (n+1)) k j.succ)=(fun _=>0) := by
        funext j
        simp [expSingle]
      rw [E,expRadixEncode_zero]
      simp
    · change expSingle j.succ k 0+32*expRadixEncode n (fun v=>expSingle j.succ k v.succ)=k*32^(j.val+1)
      have E : (fun v : Fin n=>expSingle j.succ k v.succ)=expSingle j k := by
        funext v
        simp [expSingle]
      rw [E,ih]
      have nz : (0:Fin (n+1))≠j.succ := by
        intro h
        have hh:=congrArg Fin.val h
        change (0:ℕ)=j.val+1 at hh
        omega
      simp [expSingle,nz,pow_succ] <;> ring

/-- Radix subtraction of two distinct present exponents followed by
two bounded replacements. No vector encoding occurs in the numeric
algorithm. Outside the tested range the original monomial is kept. -/
def expRadixFastPSDStep (a b s p : ℕ) (r : ExpRadixTerm) : ExpRadixPoly :=
  if r.powerCode<32^18 ∧ 0<expRadixDigit r.powerCode a ∧ 0<expRadixDigit r.powerCode b ∧
      expRadixDigit r.powerCode s+2<32 ∧ expRadixDigit r.powerCode p+1<32 then
    let x := r.powerCode-32^a-32^b
    [⟨x+32^p,r.angleCode,r.coeff⟩,⟨x+2*32^s,r.angleCode,r.coeff⟩]
  else [r]

theorem expRadixFastPSDStep_eval {m : ℕ} (d : ℕ) (v : Fin 18→ℝ) (θ : Fin m→ℝ)
    (a b s p : Fin 18) (hab : a≠b) (hsa : s≠a) (hsb : s≠b)
    (hpa : p≠a) (hpb : p≠b)
    (h : v a*v b=v p+(v s)^2) (r : ExpRadixTerm) :
    expRadixSum d v θ (expRadixFastPSDStep a.val b.val s.val p.val r)=expRadixEval d v θ r := by
  let k := expRadixDecode 18 r.powerCode
  let base := expPSDBase k a b
  let u := fun i=>base i+expSingle p 1 i
  let w := fun i=>base i+expSingle s 2 i
  by_cases H : r.powerCode<32^18 ∧ 0<k a ∧ 0<k b ∧ k s+2<32 ∧ k p+1<32
  · have K:=expRadixFits_of_lt 18 _ H.1
    have X:=congrArg (expRadixEncode 18) (expPSDBase_eq k a b hab H.2.1 H.2.2.1)
    rw [expRadixEncode_add,expRadixEncode_add,expRadixEncode_single,expRadixEncode_single] at X
    change expRadixEncode 18 k=expRadixEncode 18 base+1*32^a.val+1*32^b.val at X
    have K' : expRadixEncode 18 k=r.powerCode := K
    rw [K'] at X
    have B : expRadixEncode 18 base=r.powerCode-32^a.val-32^b.val := by omega
    have U : expRadixEncode 18 u=expRadixEncode 18 base+32^p.val := by
      unfold u
      rw [expRadixEncode_add,expRadixEncode_single,one_mul]
    have W : expRadixEncode 18 w=expRadixEncode 18 base+2*32^s.val := by
      unfold w
      rw [expRadixEncode_add,expRadixEncode_single]
    have hu : ∀ i,u i<32 := by
      intro i
      have hk : k i<32 := expRadixDigit_lt _ _
      by_cases hp : i=p
      · subst i; simpa [u,base,expPSDBase,expSingle,hpa,hpb] using H.2.2.2.2
      · simp only [u,base,expPSDBase,expSingle,if_neg hp,add_zero]
        split <;> split <;> omega
    have hw : ∀ i,w i<32 := by
      intro i
      have hk : k i<32 := expRadixDigit_lt _ _
      by_cases hs : i=s
      · subst i; simpa [w,base,expPSDBase,expSingle,hsa,hsb] using H.2.2.2.1
      · simp only [w,base,expPSDBase,expSingle,if_neg hs,add_zero]
        split <;> split <;> omega
    have E : (expRadixFastPSDStep a.val b.val s.val p.val r).map (expRadixRaw 18 m d)=
        expPSDStep a b s p (expRadixRaw 18 m d r) := by
      unfold expRadixFastPSDStep
      have HH : r.powerCode<32^18 ∧ 0<expRadixDigit r.powerCode a.val ∧
          0<expRadixDigit r.powerCode b.val ∧ expRadixDigit r.powerCode s.val+2<32 ∧
          expRadixDigit r.powerCode p.val+1<32 := H
      rw [if_pos HH]
      rw [←B]
      dsimp only
      rw [←U,←W]
      simp only [List.map_cons,List.map_nil,expRadixRaw,expRadixDecode_encode 18 u hu,expRadixDecode_encode 18 w hw]
      change _=(if 0<k a ∧ 0<k b then _ else _)
      rw [if_pos ⟨H.2.1,H.2.2.1⟩]
    rw [expRadixSum_erase,E,expPSDStep_eval v θ a b s p hab h]
    rfl
  · have E : ¬(r.powerCode<32^18 ∧ 0<expRadixDigit r.powerCode a.val ∧
      0<expRadixDigit r.powerCode b.val ∧ expRadixDigit r.powerCode s.val+2<32 ∧
      expRadixDigit r.powerCode p.val+1<32) := H
    unfold expRadixFastPSDStep
    rw [if_neg E]
    simp [expRadixSum]

def expRadixFastPSDPolyStep (a b s p : ℕ) (r : ExpRadixPoly) : ExpRadixPoly :=
  r.flatMap (expRadixFastPSDStep a b s p)

theorem expRadixFastPSDPolyStep_eval {m : ℕ} (d : ℕ) (v : Fin 18→ℝ) (θ : Fin m→ℝ)
    (a b s p : Fin 18) (hab : a≠b) (hsa : s≠a) (hsb : s≠b) (hpa : p≠a) (hpb : p≠b)
    (h : v a*v b=v p+(v s)^2) (r : ExpRadixPoly) :
    expRadixSum d v θ (expRadixFastPSDPolyStep a.val b.val s.val p.val r)=expRadixSum d v θ r := by
  induction r with
  | nil=>rfl
  | cons t r ih=>
    change expRadixSum d v θ (expRadixFastPSDStep a.val b.val s.val p.val t++expRadixFastPSDPolyStep a.val b.val s.val p.val r)=_
    rw [expRadixSum_append,expRadixFastPSDStep_eval d v θ a b s p hab hsa hsb hpa hpb h,ih]
    rfl

def forkARadixFastPSDNormalize (r : ExpRadixPoly) : ExpRadixPoly :=
  expRadixNormalize (expRadixFastPSDPolyStep 12 13 14 17
    (expRadixFastPSDPolyStep 5 6 7 16 (expRadixFastPSDPolyStep 1 2 3 15 r)))

theorem forkARadixFastPSDNormalize_eval (d : ℕ) (v : Fin 18→ℝ) {m : ℕ} (θ : Fin m→ℝ) (r : ExpRadixPoly)
    (h0 : v 1*v 2=v 15+(v 3)^2)
    (h2 : v 5*v 6=v 16+(v 7)^2)
    (h6 : v 12*v 13=v 17+(v 14)^2) :
    expRadixSum d v θ (forkARadixFastPSDNormalize r)=expRadixSum d v θ r := by
  rw [forkARadixFastPSDNormalize,expRadixNormalize_eval]
  exact (expRadixFastPSDPolyStep_eval d v θ 12 13 14 17 (by decide) (by decide) (by decide) (by decide) (by decide) h6
      (expRadixFastPSDPolyStep 5 6 7 16 (expRadixFastPSDPolyStep 1 2 3 15 r))).trans
    ((expRadixFastPSDPolyStep_eval d v θ 5 6 7 16 (by decide) (by decide) (by decide) (by decide) (by decide) h2
      (expRadixFastPSDPolyStep 1 2 3 15 r)).trans
      (expRadixFastPSDPolyStep_eval d v θ 1 2 3 15 (by decide) (by decide) (by decide) (by decide) (by decide) h0 r))
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior
def sepRadixFastPSDStepN (n a b s p : ℕ) (r : ExpRadixTerm) : ExpRadixPoly :=
  if r.powerCode<32^n ∧ 0<expRadixDigit r.powerCode a ∧ 0<expRadixDigit r.powerCode b ∧
      expRadixDigit r.powerCode s+2<32 ∧ expRadixDigit r.powerCode p+1<32 then
    let x := r.powerCode-32^a-32^b
    [⟨x+32^p,r.angleCode,r.coeff⟩,⟨x+2*32^s,r.angleCode,r.coeff⟩]
  else [r]

theorem sepRadixFastPSDStepN_eval {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a b s p : Fin n) (hab : a≠b) (hsa : s≠a) (hsb : s≠b)
    (hpa : p≠a) (hpb : p≠b)
    (h : v a*v b=v p+(v s)^2) (r : ExpRadixTerm) :
    expRadixSum d v θ (sepRadixFastPSDStepN n a.val b.val s.val p.val r)=expRadixEval d v θ r := by
  let k := expRadixDecode n r.powerCode
  let base := expPSDBase k a b
  let u := fun i=>base i+expSingle p 1 i
  let w := fun i=>base i+expSingle s 2 i
  by_cases H : r.powerCode<32^n ∧ 0<k a ∧ 0<k b ∧ k s+2<32 ∧ k p+1<32
  · have K:=expRadixFits_of_lt n _ H.1
    have X:=congrArg (expRadixEncode n) (expPSDBase_eq k a b hab H.2.1 H.2.2.1)
    rw [expRadixEncode_add,expRadixEncode_add,expRadixEncode_single,expRadixEncode_single] at X
    change expRadixEncode n k=expRadixEncode n base+1*32^a.val+1*32^b.val at X
    have K' : expRadixEncode n k=r.powerCode := K
    rw [K'] at X
    have B : expRadixEncode n base=r.powerCode-32^a.val-32^b.val := by omega
    have U : expRadixEncode n u=expRadixEncode n base+32^p.val := by
      unfold u
      rw [expRadixEncode_add,expRadixEncode_single,one_mul]
    have W : expRadixEncode n w=expRadixEncode n base+2*32^s.val := by
      unfold w
      rw [expRadixEncode_add,expRadixEncode_single]
    have hu : ∀ i,u i<32 := by
      intro i
      have hk : k i<32 := expRadixDigit_lt _ _
      by_cases hp : i=p
      · subst i; simpa [u,base,expPSDBase,expSingle,hpa,hpb] using H.2.2.2.2
      · simp only [u,base,expPSDBase,expSingle,if_neg hp,add_zero]
        split <;> split <;> omega
    have hw : ∀ i,w i<32 := by
      intro i
      have hk : k i<32 := expRadixDigit_lt _ _
      by_cases hs : i=s
      · subst i; simpa [w,base,expPSDBase,expSingle,hsa,hsb] using H.2.2.2.1
      · simp only [w,base,expPSDBase,expSingle,if_neg hs,add_zero]
        split <;> split <;> omega
    have E : (sepRadixFastPSDStepN n a.val b.val s.val p.val r).map (expRadixRaw n m d)=
        expPSDStep a b s p (expRadixRaw n m d r) := by
      unfold sepRadixFastPSDStepN
      have HH : r.powerCode<32^n ∧ 0<expRadixDigit r.powerCode a.val ∧
          0<expRadixDigit r.powerCode b.val ∧ expRadixDigit r.powerCode s.val+2<32 ∧
          expRadixDigit r.powerCode p.val+1<32 := H
      rw [if_pos HH]
      rw [←B]
      dsimp only
      rw [←U,←W]
      simp only [List.map_cons,List.map_nil,expRadixRaw,expRadixDecode_encode n u hu,expRadixDecode_encode n w hw]
      change _=(if 0<k a ∧ 0<k b then _ else _)
      rw [if_pos ⟨H.2.1,H.2.2.1⟩]
    rw [expRadixSum_erase,E,expPSDStep_eval v θ a b s p hab h]
    rfl
  · have E : ¬(r.powerCode<32^n ∧ 0<expRadixDigit r.powerCode a.val ∧
      0<expRadixDigit r.powerCode b.val ∧ expRadixDigit r.powerCode s.val+2<32 ∧
      expRadixDigit r.powerCode p.val+1<32) := H
    unfold sepRadixFastPSDStepN
    rw [if_neg E]
    simp [expRadixSum]

def sepRadixFastPSDPolyStepN (n a b s p : ℕ) (r : ExpRadixPoly) : ExpRadixPoly :=
  r.flatMap (sepRadixFastPSDStepN n a b s p)

theorem sepRadixFastPSDPolyStepN_eval {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a b s p : Fin n) (hab : a≠b) (hsa : s≠a) (hsb : s≠b) (hpa : p≠a) (hpb : p≠b)
    (h : v a*v b=v p+(v s)^2) (r : ExpRadixPoly) :
    expRadixSum d v θ (sepRadixFastPSDPolyStepN n a.val b.val s.val p.val r)=expRadixSum d v θ r := by
  induction r with
  | nil=>rfl
  | cons t r ih=>
    change expRadixSum d v θ (sepRadixFastPSDStepN n a.val b.val s.val p.val t++sepRadixFastPSDPolyStepN n a.val b.val s.val p.val r)=_
    rw [expRadixSum_append,sepRadixFastPSDStepN_eval d v θ a b s p hab hsa hsb hpa hpb h,ih]
    rfl

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def sepPureFastPSDStepN (n a b s p : ℕ) (r : PureRadixTerm) : PureRadixPoly :=
  if r.powerCode<32^n ∧ 0<pureRadixWordDigit r.powerCode a ∧ 0<pureRadixWordDigit r.powerCode b ∧
      pureRadixWordDigit r.powerCode s+2<32 ∧ pureRadixWordDigit r.powerCode p+1<32 then
    let x := r.powerCode-32^a-32^b
    [⟨x+32^p,r.angleCode,r.re,r.im⟩,⟨x+2*32^s,r.angleCode,r.re,r.im⟩]
  else [r]
def sepPureFastPSDPolyStepN (n a b s p : ℕ) (r : PureRadixPoly) : PureRadixPoly :=
  r.flatMap (sepPureFastPSDStepN n a b s p)
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pureRadixFastPSDStep (a b s p : ℕ) (r : PureRadixTerm) : PureRadixPoly :=
  if r.powerCode<32^18 ∧ 0<pureRadixWordDigit r.powerCode a ∧ 0<pureRadixWordDigit r.powerCode b ∧
      pureRadixWordDigit r.powerCode s+2<32 ∧ pureRadixWordDigit r.powerCode p+1<32 then
    let x := r.powerCode-32^a-32^b
    [⟨x+32^p,r.angleCode,r.re,r.im⟩,⟨x+2*32^s,r.angleCode,r.re,r.im⟩]
  else [r]
def pureRadixFastPSDPolyStep (a b s p : ℕ) (r : PureRadixPoly) : PureRadixPoly :=
  r.flatMap (pureRadixFastPSDStep a b s p)
def pureForkARadixFastPSDNormalize (r : PureRadixPoly) : PureRadixPoly :=
  pureRadixNormalize (pureRadixFastPSDPolyStep 12 13 14 17
    (pureRadixFastPSDPolyStep 5 6 7 16 (pureRadixFastPSDPolyStep 1 2 3 15 r)))
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
lemma pureRadixFastPSDDigit_eq (a i : ℕ) : pureRadixWordDigit a i=expRadixDigit a i := by
  induction i generalizing a with
  | zero=>rfl
  | succ i ih=>exact ih (a/32)
lemma expRadixFastPSDStep_map (a b s p : ℕ) (r : ExpRadixTerm) :
    (expRadixFastPSDStep a b s p r).map expRadixToPure=
      pureRadixFastPSDStep a b s p (expRadixToPure r) := by
  unfold expRadixFastPSDStep pureRadixFastPSDStep
  simp only [expRadixToPure,pureRadixFastPSDDigit_eq]
  split <;> rfl
lemma expRadixFastPSDPolyStep_map (a b s p : ℕ) (r : ExpRadixPoly) :
    (expRadixFastPSDPolyStep a b s p r).map expRadixToPure=
      pureRadixFastPSDPolyStep a b s p (r.map expRadixToPure) := by
  unfold expRadixFastPSDPolyStep pureRadixFastPSDPolyStep
  rw [List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro t ht
  exact expRadixFastPSDStep_map a b s p t
theorem forkARadixFastPSDNormalize_map (r : ExpRadixPoly) :
    (forkARadixFastPSDNormalize r).map expRadixToPure=
      pureForkARadixFastPSDNormalize (r.map expRadixToPure) := by
  simp only [forkARadixFastPSDNormalize,pureForkARadixFastPSDNormalize,
    expRadixNormalize_map,expRadixFastPSDPolyStep_map]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
lemma sepRadixFastPSDStepN_map (n a b s p : ℕ) (r : ExpRadixTerm) :
    (sepRadixFastPSDStepN n a b s p r).map expRadixToPure=
      sepPureFastPSDStepN n a b s p (expRadixToPure r) := by
  unfold sepRadixFastPSDStepN sepPureFastPSDStepN
  simp only [expRadixToPure,pureRadixFastPSDDigit_eq]
  split <;> rfl
lemma sepRadixFastPSDPolyStepN_map (n a b s p : ℕ) (r : ExpRadixPoly) :
    (sepRadixFastPSDPolyStepN n a b s p r).map expRadixToPure=
      sepPureFastPSDPolyStepN n a b s p (r.map expRadixToPure) := by
  unfold sepRadixFastPSDPolyStepN sepPureFastPSDPolyStepN
  rw [List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro t ht
  exact sepRadixFastPSDStepN_map n a b s p t
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior
def pathBFirstSlackCofactorFullNormPhases : ExpRadixPoly := expRadixNonconstant 7 10 (expRadixNormalize (sepRadixFastPSDPolyStepN 18 13 14 15 17 pathBFirstSlackCofactorPoly))
def pathBFirstSlackCofactorFullSelectedRadix : ExpRadixPoly :=
  (pathBIndependentSector16PosCapacity.flatMap fun p=>pathACofactor10PairRadix 0 16 1 p.2.num (pathBIndependentSector16PosTerm p.1))++
  (pathBIndependentSector16NegCapacity.flatMap fun p=>pathACofactor10PairRadix 0 16 (-1) p.2.num (pathBIndependentSector16NegTerm p.1))++
  (pathBFirstSlackRemainingPos.flatMap fun p=>pathACofactor10PairRadix 0 16 1 p.2.2 (pathBUnpack p))
theorem pathBFirstSlackCofactorFullPos_valid : ∀ p∈pathBIndependentSector16PosCapacity,p.2.den=1∧pathACofactor10ValidTerm (0:Fin 18) 16 (pathBIndependentSector16PosTerm p.1) := by
  decide +kernel
theorem pathBFirstSlackCofactorFullNeg_valid : ∀ p∈pathBIndependentSector16NegCapacity,p.2.den=1∧pathACofactor10ValidTerm (0:Fin 18) 16 (pathBIndependentSector16NegTerm p.1) := by
  decide +kernel
theorem pathBFirstSlackCofactorRemaining_valid : ∀ p∈pathBFirstSlackRemainingPos,pathACofactor10ValidTerm (0:Fin 18) 16 (pathBUnpack p) := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathBFirstSlackSelectedPure : PureRadixPoly := [
  ⟨37778931862957161709576,12157528394,8,0⟩,
  ⟨37778931862957161709576,10010044746,8,0⟩,
  ⟨37778931864056673337352,12157528394,10,0⟩,
  ⟨37778931864056673337352,10010044746,10,0⟩,
  ⟨37778931862957195264008,12157528394,5,0⟩,
  ⟨37778931862957195264008,10010044746,5,0⟩,
  ⟨37778932988857068552202,12157528394,4,0⟩,
  ⟨37778932988857068552202,10010044746,4,0⟩,
  ⟨37778931898141533798410,12157528394,5,0⟩,
  ⟨37778931898141533798410,10010044746,5,0⟩,
  ⟨37778933024041440641036,12157528394,2,0⟩,
  ⟨37778933024041440641036,10010044746,2,0⟩,
  ⟨37778931899241045426188,12157528394,5,0⟩,
  ⟨37778931899241045426188,10010044746,5,0⟩,
  ⟨37778931862957195264012,12157528394,1,0⟩,
  ⟨37778931862957195264012,10010044746,1,0⟩,
  ⟨37778933025140952268814,12157528394,1,0⟩,
  ⟨37778933025140952268814,10010044746,1,0⟩,
  ⟨37778933024041474195470,12157528394,1,0⟩,
  ⟨37778933024041474195470,10010044746,1,0⟩,
  ⟨37780084784461802110989,10043599178,1,0⟩,
  ⟨37780084784461802110989,12123973962,1,0⟩,
  ⟨37780084819646174199821,10043599178,2,0⟩,
  ⟨37780084819646174199821,12123973962,2,0⟩,
  ⟨1152956688978935819,11117341002,2,0⟩,
  ⟨1152956688978935819,11050232138,2,0⟩,
  ⟨38046444836398039051,11117341002,3,0⟩,
  ⟨38046444836398039051,11050232138,3,0⟩,
  ⟨1152957788490563597,11117341002,1,0⟩,
  ⟨1152957788490563597,11050232138,1,0⟩,
  ⟨38046445935909666829,11117341002,2,0⟩,
  ⟨38046445935909666829,11050232138,2,0⟩,
  ⟨1152956689012490253,11117341002,1,0⟩,
  ⟨1152956689012490253,11050232138,1,0⟩,
  ⟨38046444836431593485,11117341002,2,0⟩,
  ⟨38046444836431593485,11050232138,2,0⟩,
  ⟨1152956688978935817,11051280714,1,0⟩,
  ⟨1152956688978935817,11116292426,1,0⟩,
  ⟨1152956688978935819,11051280714,2,0⟩,
  ⟨1152956688978935819,11116292426,2,0⟩,
  ⟨1152957788490563595,11051280714,1,0⟩,
  ⟨1152957788490563595,11116292426,1,0⟩,
  ⟨1152956689012490251,11051280714,1,0⟩,
  ⟨1152956689012490251,11116292426,1,0⟩,
  ⟨1152957788490563597,11051280714,1,0⟩,
  ⟨1152957788490563597,11116292426,1,0⟩,
  ⟨1152956689012490253,11051280714,1,0⟩,
  ⟨1152956689012490253,11116292426,1,0⟩,
  ⟨35184372088840,11084835146,2,0⟩,
  ⟨35184372088840,11082737994,2,0⟩,
  ⟨1180591655901816946700,11084835146,1,0⟩,
  ⟨1180591655901816946700,11082737994,1,0⟩,
  ⟨2305879293097410574,11084835146,1,0⟩,
  ⟨2305879293097410574,11082737994,1,0⟩,
  ⟨2305878193619337230,11084835146,1,0⟩,
  ⟨2305878193619337230,11082737994,1,0⟩,
  ⟨37778931898141533798410,12158576970,2,0⟩,
  ⟨37778931898141533798410,10008996170,2,0⟩,
  ⟨37778933024041440641036,12158576970,2,0⟩,
  ⟨37778933024041440641036,10008996170,2,0⟩,
  ⟨37778931899241045426188,12158576970,3,0⟩,
  ⟨37778931899241045426188,10008996170,3,0⟩,
  ⟨37778931898141567352844,12158576970,1,0⟩,
  ⟨37778931898141567352844,10008996170,1,0⟩,
  ⟨37778933025140952268814,12158576970,1,0⟩,
  ⟨37778933025140952268814,10008996170,1,0⟩,
  ⟨37778933024041474195470,12158576970,1,0⟩,
  ⟨37778933024041474195470,10008996170,1,0⟩,
  ⟨1152957788490563595,11117373770,2,0⟩,
  ⟨1152957788490563595,11050199370,2,0⟩,
  ⟨37780084819646140645385,12125022538,(-1),0⟩,
  ⟨37780084819646140645385,10042550602,(-1),0⟩,
  ⟨37780084819646140645387,12125022538,(-2),0⟩,
  ⟨37780084819646140645387,10042550602,(-2),0⟩,
  ⟨37780084820745652273163,12125022538,(-1),0⟩,
  ⟨37780084820745652273163,10042550602,(-1),0⟩,
  ⟨37780084819646174199819,12125022538,(-1),0⟩,
  ⟨37780084819646174199819,10042550602,(-1),0⟩,
  ⟨37780084820745652273165,12125022538,(-1),0⟩,
  ⟨37780084820745652273165,10042550602,(-1),0⟩,
  ⟨37780084819646174199821,12125022538,(-1),0⟩,
  ⟨37780084819646174199821,10042550602,(-1),0⟩,
  ⟨1152957788490563595,11116325194,(-1),0⟩,
  ⟨1152957788490563595,11051247946,(-1),0⟩,
  ⟨1099511627782,11083819338,1,0⟩,
  ⟨1099511627782,11083753802,1,0⟩,
  ⟨1099511627784,11083819338,2,0⟩,
  ⟨1099511627784,11083753802,2,0⟩,
  ⟨1133871366152,11083819338,1,0⟩,
  ⟨1133871366152,11083753802,1,0⟩,
  ⟨1133871366154,11083819338,2,0⟩,
  ⟨1133871366154,11083753802,2,0⟩,
  ⟨35184372088838,11084835146,1,0⟩,
  ⟨35184372088838,11082737994,1,0⟩,
  ⟨35184405643272,11084835146,1,0⟩,
  ⟨35184405643272,11082737994,1,0⟩,
  ⟨35184405643274,11084835146,1,0⟩,
  ⟨35184405643274,11082737994,1,0⟩,
  ⟨36283883716616,11083819338,2,0⟩,
  ⟨36283883716616,11083753802,2,0⟩,
  ⟨36283883716616,11084835146,2,0⟩,
  ⟨36283883716616,11082737994,2,0⟩,
  ⟨36283883716618,11082770762,1,0⟩,
  ⟨36283883716618,11084802378,1,0⟩,
  ⟨36283883716618,11083819338,3,0⟩,
  ⟨36283883716618,11083753802,3,0⟩,
  ⟨36283883716618,11084835146,3,0⟩,
  ⟨36283883716618,11082737994,3,0⟩,
  ⟨36283917271050,11084835146,1,0⟩,
  ⟨36283917271050,11082737994,1,0⟩,
  ⟨36283917271052,11084835146,1,0⟩,
  ⟨36283917271052,11082737994,1,0⟩,
  ⟨36318243454986,11083819338,1,0⟩,
  ⟨36318243454986,11083753802,1,0⟩,
  ⟨36318243454988,11083819338,1,0⟩,
  ⟨36318243454988,11083753802,1,0⟩,
  ⟨1161084278931464,11084835146,1,0⟩,
  ⟨1161084278931464,11082737994,1,0⟩,
  ⟨1161084278931466,11084835146,2,0⟩,
  ⟨1161084278931466,11082737994,2,0⟩,
  ⟨1161084312485898,11084835146,1,0⟩,
  ⟨1161084312485898,11082737994,1,0⟩,
  ⟨1161084312485900,11084835146,1,0⟩,
  ⟨1161084312485900,11082737994,1,0⟩,
  ⟨1162183790559242,11084835146,1,0⟩,
  ⟨1162183790559242,11082737994,1,0⟩,
  ⟨1162183790559244,11084835146,1,0⟩,
  ⟨1162183790559244,11082737994,1,0⟩,
  ⟨36029896530591752,11083819338,1,0⟩,
  ⟨36029896530591752,11083753802,1,0⟩,
  ⟨36029896530591754,11083819338,1,0⟩,
  ⟨36029896530591754,11083753802,1,0⟩,
  ⟨36029930890330122,11083819338,1,0⟩,
  ⟨36029930890330122,11083753802,1,0⟩,
  ⟨36029930890330124,11083819338,1,0⟩,
  ⟨36029930890330124,11083753802,1,0⟩,
  ⟨36063981391052808,11084835146,1,0⟩,
  ⟨36063981391052808,11082737994,1,0⟩,
  ⟨36063981391052810,11084835146,2,0⟩,
  ⟨36063981391052810,11082737994,2,0⟩,
  ⟨36063981424607242,11084835146,1,0⟩,
  ⟨36063981424607242,11082737994,1,0⟩,
  ⟨36063981424607244,11084835146,1,0⟩,
  ⟨36063981424607244,11082737994,1,0⟩,
  ⟨36065080902680586,11083819338,2,0⟩,
  ⟨36065080902680586,11083753802,2,0⟩,
  ⟨36065080902680586,11084835146,2,0⟩,
  ⟨36065080902680586,11082737994,2,0⟩,
  ⟨36065080902680588,11082770762,1,0⟩,
  ⟨36065080902680588,11084802378,1,0⟩,
  ⟨36065080902680588,11083819338,1,0⟩,
  ⟨36065080902680588,11083753802,1,0⟩,
  ⟨36065080902680588,11084835146,3,0⟩,
  ⟨36065080902680588,11082737994,3,0⟩,
  ⟨36065080936235020,11084835146,1,0⟩,
  ⟨36065080936235020,11082737994,1,0⟩,
  ⟨36065080936235022,11084835146,1,0⟩,
  ⟨36065080936235022,11082737994,1,0⟩,
  ⟨36065115262418956,11083819338,1,0⟩,
  ⟨36065115262418956,11083753802,1,0⟩,
  ⟨37189881297895434,11084835146,1,0⟩,
  ⟨37189881297895434,11082737994,1,0⟩,
  ⟨37189881297895436,11084835146,2,0⟩,
  ⟨37189881297895436,11082737994,2,0⟩,
  ⟨37189881331449868,11084835146,1,0⟩,
  ⟨37189881331449868,11082737994,1,0⟩,
  ⟨37189881331449870,11084835146,1,0⟩,
  ⟨37189881331449870,11082737994,1,0⟩,
  ⟨37190980809523212,11084835146,1,0⟩,
  ⟨37190980809523212,11082737994,1,0⟩,
  ⟨37190980809523214,11084835146,1,0⟩,
  ⟨37190980809523214,11082737994,1,0⟩,
  ⟨1152921504606846981,11117341002,1,0⟩,
  ⟨1152921504606846981,11050232138,1,0⟩,
  ⟨1152921504606846983,11117341002,4,0⟩,
  ⟨1152921504606846983,11050232138,4,0⟩,
  ⟨1152921504606846985,11117341002,2,0⟩,
  ⟨1152921504606846985,11050232138,2,0⟩,
  ⟨1152921504640401415,11117341002,1,0⟩,
  ⟨1152921504640401415,11050232138,1,0⟩,
  ⟨1152921504640401417,11117341002,3,0⟩,
  ⟨1152921504640401417,11050232138,3,0⟩,
  ⟨1152921504640401419,11117341002,1,0⟩,
  ⟨1152921504640401419,11050232138,1,0⟩,
  ⟨1152921538966585351,11117341002,1,0⟩,
  ⟨1152921538966585351,11050232138,1,0⟩,
  ⟨1152921538966585353,11117341002,3,0⟩,
  ⟨1152921538966585353,11050232138,3,0⟩,
  ⟨1152921539000139785,11117341002,1,0⟩,
  ⟨1152921539000139785,11050232138,1,0⟩,
  ⟨1152921539000139787,11117341002,2,0⟩,
  ⟨1152921539000139787,11050232138,2,0⟩,
  ⟨1152922604118474759,11117341002,1,0⟩,
  ⟨1152922604118474759,11050232138,1,0⟩,
  ⟨1152922604118474761,11117341002,3,0⟩,
  ⟨1152922604118474761,11050232138,3,0⟩,
  ⟨1152922604118474761,11117373770,1,0⟩,
  ⟨1152922604118474761,11050199370,1,0⟩,
  ⟨1152922604118474763,11117341002,1,0⟩,
  ⟨1152922604118474763,11050232138,1,0⟩,
  ⟨1152922638478213129,11117341002,1,0⟩,
  ⟨1152922638478213129,11050232138,1,0⟩,
  ⟨1152922638478213131,11117341002,2,0⟩,
  ⟨1152922638478213131,11050232138,2,0⟩,
  ⟨1152922638478213131,11117373770,1,0⟩,
  ⟨1152922638478213131,11050199370,1,0⟩,
  ⟨1152956688978935815,11117341002,2,0⟩,
  ⟨1152956688978935815,11050232138,2,0⟩,
  ⟨1152956688978935817,11117341002,7,0⟩,
  ⟨1152956688978935817,11050232138,7,0⟩,
  ⟨1152956689012490249,11117341002,2,0⟩,
  ⟨1152956689012490249,11050232138,2,0⟩,
  ⟨1152956689012490251,11117341002,5,0⟩,
  ⟨1152956689012490251,11050232138,5,0⟩,
  ⟨1152956723338674185,11117341002,1,0⟩,
  ⟨1152956723338674185,11050232138,1,0⟩,
  ⟨1152956723338674187,11117341002,3,0⟩,
  ⟨1152956723338674187,11050232138,3,0⟩,
  ⟨1152956723372228619,11117341002,1,0⟩,
  ⟨1152956723372228619,11050232138,1,0⟩,
  ⟨1152956723372228621,11117341002,2,0⟩,
  ⟨1152956723372228621,11050232138,2,0⟩,
  ⟨1152957788490563593,11117341002,2,0⟩,
  ⟨1152957788490563593,11050232138,2,0⟩,
  ⟨1152957788490563595,11117341002,5,0⟩,
  ⟨1152957788490563595,11050232138,5,0⟩,
  ⟨1152957822850301963,11117341002,1,0⟩,
  ⟨1152957822850301963,11050232138,1,0⟩,
  ⟨1152957822850301965,11117341002,2,0⟩,
  ⟨1152957822850301965,11050232138,2,0⟩,
  ⟨1152957822850301965,11117373770,1,0⟩,
  ⟨1152957822850301965,11050199370,1,0⟩,
  ⟨2305878193585782794,11084835146,1,0⟩,
  ⟨2305878193585782794,11082737994,1,0⟩,
  ⟨2305878193585782796,11084835146,2,0⟩,
  ⟨2305878193585782796,11082737994,2,0⟩,
  ⟨2305878193619337228,11084835146,1,0⟩,
  ⟨2305878193619337228,11082737994,1,0⟩,
  ⟨2305879293097410572,11084835146,1,0⟩,
  ⟨2305879293097410572,11082737994,1,0⟩,
  ⟨36893489246930731016,11083819338,1,0⟩,
  ⟨36893489246930731016,11083753802,1,0⟩,
  ⟨36893489246930731018,11083819338,1,0⟩,
  ⟨36893489246930731018,11083753802,1,0⟩,
  ⟨36893489281290469386,11083819338,1,0⟩,
  ⟨36893489281290469386,11083753802,1,0⟩,
  ⟨36893489281290469388,11083819338,1,0⟩,
  ⟨36893489281290469388,11083753802,1,0⟩,
  ⟨36893524431302819850,11083819338,1,0⟩,
  ⟨36893524431302819850,11083753802,1,0⟩,
  ⟨36893524431302819852,11083819338,1,0⟩,
  ⟨36893524431302819852,11083753802,1,0⟩,
  ⟨36929518043949694986,11083819338,1,0⟩,
  ⟨36929518043949694986,11083753802,1,0⟩,
  ⟨36929518078309433356,11083819338,1,0⟩,
  ⟨36929518078309433356,11083753802,1,0⟩,
  ⟨36929553228321783820,11083819338,1,0⟩,
  ⟨36929553228321783820,11083753802,1,0⟩,
  ⟨38046409652025950215,11117341002,1,0⟩,
  ⟨38046409652025950215,11050232138,1,0⟩,
  ⟨38046409652025950217,11117341002,4,0⟩,
  ⟨38046409652025950217,11050232138,4,0⟩,
  ⟨38046409652025950219,11117341002,2,0⟩,
  ⟨38046409652025950219,11050232138,2,0⟩,
  ⟨38046409652059504649,11117341002,1,0⟩,
  ⟨38046409652059504649,11050232138,1,0⟩,
  ⟨38046409652059504651,11117341002,3,0⟩,
  ⟨38046409652059504651,11050232138,3,0⟩,
  ⟨38046409652059504653,11117341002,1,0⟩,
  ⟨38046409652059504653,11050232138,1,0⟩,
  ⟨38046409686385688585,11117341002,1,0⟩,
  ⟨38046409686385688585,11050232138,1,0⟩,
  ⟨38046409686385688587,11117341002,3,0⟩,
  ⟨38046409686385688587,11050232138,3,0⟩,
  ⟨38046409686419243019,11117341002,1,0⟩,
  ⟨38046409686419243019,11050232138,1,0⟩,
  ⟨38046409686419243021,11117341002,2,0⟩,
  ⟨38046409686419243021,11050232138,2,0⟩,
  ⟨38046410751537577993,11117341002,1,0⟩,
  ⟨38046410751537577993,11050232138,1,0⟩,
  ⟨38046410751537577995,11117341002,3,0⟩,
  ⟨38046410751537577995,11050232138,3,0⟩,
  ⟨38046410751537577995,11117373770,1,0⟩,
  ⟨38046410751537577995,11050199370,1,0⟩,
  ⟨38046410751537577997,11117341002,1,0⟩,
  ⟨38046410751537577997,11050232138,1,0⟩,
  ⟨38046410785897316363,11117341002,1,0⟩,
  ⟨38046410785897316363,11050232138,1,0⟩,
  ⟨38046410785897316365,11117341002,2,0⟩,
  ⟨38046410785897316365,11050232138,2,0⟩,
  ⟨38046410785897316365,11117373770,1,0⟩,
  ⟨38046410785897316365,11050199370,1,0⟩,
  ⟨38046444836398039049,11117341002,1,0⟩,
  ⟨38046444836398039049,11050232138,1,0⟩,
  ⟨38046444836431593483,11117341002,1,0⟩,
  ⟨38046444836431593483,11050232138,1,0⟩,
  ⟨38046445935909666827,11117341002,1,0⟩,
  ⟨38046445935909666827,11050232138,1,0⟩,
  ⟨38046445935909666829,11117373770,1,0⟩,
  ⟨38046445935909666829,11050199370,1,0⟩,
  ⟨1180591621816922931208,11083819338,1,0⟩,
  ⟨1180591621816922931208,11083753802,1,0⟩,
  ⟨1180591621816922931210,11083819338,1,0⟩,
  ⟨1180591621816922931210,11083753802,1,0⟩,
  ⟨1180591621851282669578,11083819338,1,0⟩,
  ⟨1180591621851282669578,11083753802,1,0⟩,
  ⟨1180591621851282669580,11083819338,1,0⟩,
  ⟨1180591621851282669580,11083753802,1,0⟩,
  ⟨1180591655901783392264,11084835146,1,0⟩,
  ⟨1180591655901783392264,11082737994,1,0⟩,
  ⟨1180591655901783392266,11084835146,2,0⟩,
  ⟨1180591655901783392266,11082737994,2,0⟩,
  ⟨1180591655901816946698,11084835146,1,0⟩,
  ⟨1180591655901816946698,11082737994,1,0⟩,
  ⟨1180591657001295020042,11083819338,2,0⟩,
  ⟨1180591657001295020042,11083753802,2,0⟩,
  ⟨1180591657001295020042,11084835146,2,0⟩,
  ⟨1180591657001295020042,11082737994,2,0⟩,
  ⟨1180591657001295020044,11082770762,1,0⟩,
  ⟨1180591657001295020044,11084802378,1,0⟩,
  ⟨1180591657001295020044,11083819338,1,0⟩,
  ⟨1180591657001295020044,11083753802,1,0⟩,
  ⟨1180591657001295020044,11084835146,3,0⟩,
  ⟨1180591657001295020044,11082737994,3,0⟩,
  ⟨1180591657001328574476,11084835146,1,0⟩,
  ⟨1180591657001328574476,11082737994,1,0⟩,
  ⟨1180591657001328574478,11084835146,1,0⟩,
  ⟨1180591657001328574478,11082737994,1,0⟩,
  ⟨1180591657035654758412,11083819338,1,0⟩,
  ⟨1180591657035654758412,11083753802,1,0⟩,
  ⟨1180592781801690234890,11084835146,1,0⟩,
  ⟨1180592781801690234890,11082737994,1,0⟩,
  ⟨1180592781801690234892,11084835146,2,0⟩,
  ⟨1180592781801690234892,11082737994,2,0⟩,
  ⟨1180592781801723789324,11084835146,1,0⟩,
  ⟨1180592781801723789324,11082737994,1,0⟩,
  ⟨1180592781801723789326,11084835146,1,0⟩,
  ⟨1180592781801723789326,11082737994,1,0⟩,
  ⟨1180592782901201862668,11084835146,1,0⟩,
  ⟨1180592782901201862668,11082737994,1,0⟩,
  ⟨1180592782901201862670,11084835146,1,0⟩,
  ⟨1180592782901201862670,11082737994,1,0⟩,
  ⟨37778931862957161709572,12157528394,1,0⟩,
  ⟨37778931862957161709572,10010044746,1,0⟩,
  ⟨37778931862957161709574,12157528394,6,0⟩,
  ⟨37778931862957161709574,10010044746,6,0⟩,
  ⟨37778931862957161709578,12157528394,2,0⟩,
  ⟨37778931862957161709578,10010044746,2,0⟩,
  ⟨37778931862957195264006,12157528394,1,0⟩,
  ⟨37778931862957195264006,10010044746,1,0⟩,
  ⟨37778931862957195264010,12157528394,5,0⟩,
  ⟨37778931862957195264010,10010044746,5,0⟩,
  ⟨37778931862991521447942,12157528394,1,0⟩,
  ⟨37778931862991521447942,10010044746,1,0⟩,
  ⟨37778931862991521447944,12157528394,5,0⟩,
  ⟨37778931862991521447944,10010044746,5,0⟩,
  ⟨37778931862991521447946,12157528394,5,0⟩,
  ⟨37778931862991521447946,10010044746,5,0⟩,
  ⟨37778931862991555002376,12157528394,1,0⟩,
  ⟨37778931862991555002376,10010044746,1,0⟩,
  ⟨37778931862991555002378,12157528394,4,0⟩,
  ⟨37778931862991555002378,10010044746,4,0⟩,
  ⟨37778931862991555002380,12157528394,3,0⟩,
  ⟨37778931862991555002380,10010044746,3,0⟩,
  ⟨37778931864056673337350,12157528394,2,0⟩,
  ⟨37778931864056673337350,10010044746,2,0⟩,
  ⟨37778931864056673337354,10010077514,1,0⟩,
  ⟨37778931864056673337354,12157495626,1,0⟩,
  ⟨37778931864056673337354,12157528394,9,0⟩,
  ⟨37778931864056673337354,10010044746,9,0⟩,
  ⟨37778931864056673337354,12157561162,1,0⟩,
  ⟨37778931864056673337354,10010011978,1,0⟩,
  ⟨37778931864056673337356,12157528394,1,0⟩,
  ⟨37778931864056673337356,10010044746,1,0⟩,
  ⟨37778931864056706891784,12157528394,1,0⟩,
  ⟨37778931864056706891784,10010044746,1,0⟩,
  ⟨37778931864056706891786,12157528394,4,0⟩,
  ⟨37778931864056706891786,10010044746,4,0⟩,
  ⟨37778931864056706891788,12157528394,2,0⟩,
  ⟨37778931864056706891788,10010044746,2,0⟩,
  ⟨37778931864091033075720,12157528394,2,0⟩,
  ⟨37778931864091033075720,10010044746,2,0⟩,
  ⟨37778931864091033075722,12157528394,8,0⟩,
  ⟨37778931864091033075722,10010044746,8,0⟩,
  ⟨37778931864091033075724,10010077514,1,0⟩,
  ⟨37778931864091033075724,12157495626,1,0⟩,
  ⟨37778931864091033075724,12157528394,5,0⟩,
  ⟨37778931864091033075724,10010044746,5,0⟩,
  ⟨37778931864091033075724,12157561162,1,0⟩,
  ⟨37778931864091033075724,10010011978,1,0⟩,
  ⟨37778931864091066630154,12157528394,1,0⟩,
  ⟨37778931864091066630154,10010044746,1,0⟩,
  ⟨37778931864091066630156,12157528394,3,0⟩,
  ⟨37778931864091066630156,10010044746,3,0⟩,
  ⟨37778931864091066630158,12157528394,1,0⟩,
  ⟨37778931864091066630158,10010044746,1,0⟩,
  ⟨37778931898141533798406,12157528394,1,0⟩,
  ⟨37778931898141533798406,10010044746,1,0⟩,
  ⟨37778931898141533798408,12157528394,5,0⟩,
  ⟨37778931898141533798408,10010044746,5,0⟩,
  ⟨37778931898141533798408,12158576970,1,0⟩,
  ⟨37778931898141533798408,10008996170,1,0⟩,
  ⟨37778931898141567352840,12157528394,1,0⟩,
  ⟨37778931898141567352840,10010044746,1,0⟩,
  ⟨37778931898141567352842,12157528394,4,0⟩,
  ⟨37778931898141567352842,10010044746,4,0⟩,
  ⟨37778931898141567352842,12158576970,1,0⟩,
  ⟨37778931898141567352842,10008996170,1,0⟩,
  ⟨37778931898141567352844,12157528394,3,0⟩,
  ⟨37778931898141567352844,10010044746,3,0⟩,
  ⟨37778931899241045426184,12157528394,2,0⟩,
  ⟨37778931899241045426184,10010044746,2,0⟩,
  ⟨37778931899241045426186,12157528394,8,0⟩,
  ⟨37778931899241045426186,10010044746,8,0⟩,
  ⟨37778931899241045426186,12158576970,2,0⟩,
  ⟨37778931899241045426186,10008996170,2,0⟩,
  ⟨37778931899241045426188,10009028938,1,0⟩,
  ⟨37778931899241045426188,12158544202,1,0⟩,
  ⟨37778931899241045426188,10010077514,1,0⟩,
  ⟨37778931899241045426188,12157495626,1,0⟩,
  ⟨37778931899241045426188,12157561162,1,0⟩,
  ⟨37778931899241045426188,10010011978,1,0⟩,
  ⟨37778931899241078980618,12157528394,1,0⟩,
  ⟨37778931899241078980618,10010044746,1,0⟩,
  ⟨37778931899241078980620,12157528394,3,0⟩,
  ⟨37778931899241078980620,10010044746,3,0⟩,
  ⟨37778931899241078980620,12158576970,1,0⟩,
  ⟨37778931899241078980620,10008996170,1,0⟩,
  ⟨37778931899241078980622,12157528394,1,0⟩,
  ⟨37778931899241078980622,10010044746,1,0⟩,
  ⟨37778931899241078980622,12158576970,1,0⟩,
  ⟨37778931899241078980622,10008996170,1,0⟩,
  ⟨37778932988857068552198,12157528394,1,0⟩,
  ⟨37778932988857068552198,10010044746,1,0⟩,
  ⟨37778932988857068552200,12157528394,5,0⟩,
  ⟨37778932988857068552200,10010044746,5,0⟩,
  ⟨37778932988857102106632,12157528394,1,0⟩,
  ⟨37778932988857102106632,10010044746,1,0⟩,
  ⟨37778932988857102106634,12157528394,4,0⟩,
  ⟨37778932988857102106634,10010044746,4,0⟩,
  ⟨37778932988857102106636,12157528394,2,0⟩,
  ⟨37778932988857102106636,10010044746,2,0⟩,
  ⟨37778932988891428290568,12157528394,1,0⟩,
  ⟨37778932988891428290568,10010044746,1,0⟩,
  ⟨37778932988891428290570,12157528394,4,0⟩,
  ⟨37778932988891428290570,10010044746,4,0⟩,
  ⟨37778932988891428290572,12157528394,2,0⟩,
  ⟨37778932988891428290572,10010044746,2,0⟩,
  ⟨37778932988891461845002,12157528394,1,0⟩,
  ⟨37778932988891461845002,10010044746,1,0⟩,
  ⟨37778932988891461845004,12157528394,3,0⟩,
  ⟨37778932988891461845004,10010044746,3,0⟩,
  ⟨37778932988891461845006,12157528394,1,0⟩,
  ⟨37778932988891461845006,10010044746,1,0⟩,
  ⟨37778932989956580179976,12157528394,1,0⟩,
  ⟨37778932989956580179976,10010044746,1,0⟩,
  ⟨37778932989956580179978,12157528394,4,0⟩,
  ⟨37778932989956580179978,10010044746,4,0⟩,
  ⟨37778932989956580179980,12157528394,2,0⟩,
  ⟨37778932989956580179980,10010044746,2,0⟩,
  ⟨37778932989990939918346,12157528394,1,0⟩,
  ⟨37778932989990939918346,10010044746,1,0⟩,
  ⟨37778932989990939918348,12157528394,3,0⟩,
  ⟨37778932989990939918348,10010044746,3,0⟩,
  ⟨37778932989990939918350,12157528394,1,0⟩,
  ⟨37778932989990939918350,10010044746,1,0⟩,
  ⟨37778933024041440641032,12157528394,1,0⟩,
  ⟨37778933024041440641032,10010044746,1,0⟩,
  ⟨37778933024041440641034,12157528394,4,0⟩,
  ⟨37778933024041440641034,10010044746,4,0⟩,
  ⟨37778933024041440641034,12158576970,1,0⟩,
  ⟨37778933024041440641034,10008996170,1,0⟩,
  ⟨37778933024041474195466,12157528394,1,0⟩,
  ⟨37778933024041474195466,10010044746,1,0⟩,
  ⟨37778933024041474195468,12157528394,3,0⟩,
  ⟨37778933024041474195468,10010044746,3,0⟩,
  ⟨37778933024041474195468,12158576970,1,0⟩,
  ⟨37778933024041474195468,10008996170,1,0⟩,
  ⟨37778933025140952268810,12157528394,1,0⟩,
  ⟨37778933025140952268810,10010044746,1,0⟩,
  ⟨37778933025140952268812,12157528394,3,0⟩,
  ⟨37778933025140952268812,10010044746,3,0⟩,
  ⟨37778933025140952268812,12158576970,1,0⟩,
  ⟨37778933025140952268812,10008996170,1,0⟩,
  ⟨37780084784461768556551,10043599178,1,0⟩,
  ⟨37780084784461768556551,12123973962,1,0⟩,
  ⟨37780084784461768556553,10043599178,4,0⟩,
  ⟨37780084784461768556553,12123973962,4,0⟩,
  ⟨37780084784461768556555,10043599178,2,0⟩,
  ⟨37780084784461768556555,12123973962,2,0⟩,
  ⟨37780084784461802110985,10043599178,1,0⟩,
  ⟨37780084784461802110985,12123973962,1,0⟩,
  ⟨37780084784461802110987,10043599178,3,0⟩,
  ⟨37780084784461802110987,12123973962,3,0⟩,
  ⟨37780084784496128294921,10043599178,1,0⟩,
  ⟨37780084784496128294921,12123973962,1,0⟩,
  ⟨37780084784496128294923,10043599178,3,0⟩,
  ⟨37780084784496128294923,12123973962,3,0⟩,
  ⟨37780084784496161849355,10043599178,1,0⟩,
  ⟨37780084784496161849355,12123973962,1,0⟩,
  ⟨37780084784496161849357,10043599178,2,0⟩,
  ⟨37780084784496161849357,12123973962,2,0⟩,
  ⟨37780084785561280184329,10043599178,1,0⟩,
  ⟨37780084785561280184329,12123973962,1,0⟩,
  ⟨37780084785561280184331,10043599178,3,0⟩,
  ⟨37780084785561280184331,12123973962,3,0⟩,
  ⟨37780084785561280184331,10043631946,1,0⟩,
  ⟨37780084785561280184331,12123941194,1,0⟩,
  ⟨37780084785561280184333,10043599178,1,0⟩,
  ⟨37780084785561280184333,12123973962,1,0⟩,
  ⟨37780084785595639922699,10043599178,1,0⟩,
  ⟨37780084785595639922699,12123973962,1,0⟩,
  ⟨37780084785595639922701,10043599178,2,0⟩,
  ⟨37780084785595639922701,12123973962,2,0⟩,
  ⟨37780084785595639922701,10043631946,1,0⟩,
  ⟨37780084785595639922701,12123941194,1,0⟩,
  ⟨37780084819646140645385,10043599178,1,0⟩,
  ⟨37780084819646140645385,12123973962,1,0⟩,
  ⟨37780084819646140645387,10043599178,3,0⟩,
  ⟨37780084819646140645387,12123973962,3,0⟩,
  ⟨37780084819646174199819,10043599178,1,0⟩,
  ⟨37780084819646174199819,12123973962,1,0⟩,
  ⟨37780084820745652273163,10042583370,1,0⟩,
  ⟨37780084820745652273163,12124989770,1,0⟩,
  ⟨37780084820745652273163,10043599178,1,0⟩,
  ⟨37780084820745652273163,12123973962,1,0⟩,
  ⟨37780084820745652273165,10042583370,1,0⟩,
  ⟨37780084820745652273165,12124989770,1,0⟩,
  ⟨37780084820745652273165,10043599178,2,0⟩,
  ⟨37780084820745652273165,12123973962,2,0⟩,
  ⟨37780084820745652273165,10043631946,1,0⟩,
  ⟨37780084820745652273165,12123941194,1,0⟩,
  ⟨38685626227669233102225418,11083819338,1,0⟩,
  ⟨38685626227669233102225418,11083753802,1,0⟩,
  ⟨38685626227669267461963788,11083819338,1,0⟩,
  ⟨38685626227669267461963788,11083753802,1,0⟩,
  ⟨38685626227704417474314252,11083819338,1,0⟩,
  ⟨38685626227704417474314252,11083753802,1,0⟩]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathBFirstSlackSelectedPure_map : pathBFirstSlackCofactorFullSelectedRadix.map expRadixToPure=pathBFirstSlackSelectedPure := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathBFirstSlackCofactorPureSelected_exact : pureRadixNormalize pathBFirstSlackSelectedPure=
    pureRadixNormalize (pureRadixNonconstant 7 10 (pureRadixNormalize (sepPureFastPSDPolyStepN 18 13 14 15 17 pathBFirstSlackPureMemoNode32.value))) := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathBFirstSlackCofactorFullSelected_exact : expRadixNormalize pathBFirstSlackCofactorFullSelectedRadix=expRadixNormalize pathBFirstSlackCofactorFullNormPhases := by
  apply expRadixToPure_list_injective
  have F : (expRadixToPure ∘ pureRadixToExp) = (id : PureRadixTerm→PureRadixTerm) := by
    funext p
    exact pathBFirstSlackPureExpInverse p
  have E : (pathBFirstSlackCofactorPoly).map expRadixToPure=pathBFirstSlackPureMemoNode32.value := by
    unfold pathBFirstSlackCofactorPoly
    rw [List.map_map,F,List.map_id]
  rw [expRadixNormalize_map,expRadixNormalize_map,pathBFirstSlackSelectedPure_map]
  unfold pathBFirstSlackCofactorFullNormPhases
  rw [expRadixNonconstant_map,expRadixNormalize_map,sepRadixFastPSDPolyStepN_map,E]
  exact pathBFirstSlackCofactorPureSelected_exact
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.FivePathBOriginalNormalizedPolynomialV1.FirstSlack
open Matrix MvPolynomial Astra2.FivePathBOriginalNormalizedPolynomialV1 Astra2.BenzenoidScalarCertificate
open scoped BigOperators
lemma normalizedGap_on_psd (v:Fin 18→ℝ)(θ:Fin 7→ℝ)(h:v 13*v 14=v 17+(v 15)^2):
    expRadixGap 10 v θ pathBFirstSlackCofactorFullNormPhases=expRadixGap 10 v θ pathBFirstSlackCofactorPoly := by
  rw [pathBFirstSlackCofactorFullNormPhases,expRadixNonconstant_gap _ _ _ _ (by decide)]
  unfold expRadixGap
  rw [expRadixNormalize_eval,expRadixNormalize_eval]
  have E (φ:Fin 7→ℝ):
      expRadixSum 10 v φ (sepRadixFastPSDPolyStepN 18 13 14 15 17 pathBFirstSlackCofactorPoly)=
      expRadixSum 10 v φ pathBFirstSlackCofactorPoly := by
    exact sepRadixFastPSDPolyStepN_eval 10 v φ (13:Fin 18) 14 15 17
      (by decide) (by decide) (by decide) (by decide) (by decide) h pathBFirstSlackCofactorPoly
  rw [E,E]
lemma selectedRadix_real : ∀ r∈pathBFirstSlackCofactorFullSelectedRadix,
    (expRadixRaw 18 7 10 r).coeff.im=0 := by
  decide +kernel
lemma selectedRadix_clean : ∀ r∈pathBFirstSlackCofactorFullSelectedRadix,
    cleanTerm (expRadixRaw 18 7 10 r).key := by
  decide +kernel
noncomputable def expectedReducedPoly (θ:Fin 7→ℝ):MvPolynomial (Fin 18) ℝ :=
  (pathBFirstSlackCofactorFullSelectedRadix.map fun r=>
    let a:=expRadixRaw 18 7 10 r;expectedTerm θ ((a.coeff.re:ℤ):ℚ) a.key).sum
lemma expectedReducedPoly_eval (v:Fin 18→ℝ)(θ:Fin 7→ℝ):
    MvPolynomial.eval v (expectedReducedPoly θ)=(expRadixGap 10 v θ pathBFirstSlackCofactorFullNormPhases).re := by
  rw [←pathACofactor10RadixGap_normalize v θ pathBFirstSlackCofactorFullNormPhases,
    ←pathBFirstSlackCofactorFullSelected_exact,pathACofactor10RadixGap_normalize,pathACofactor10RadixRawGap]
  rw [expRawGap_re_eq _ _ _ (by
    intro a ha
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp ha
    exact selectedRadix_real r hr)]
  unfold expectedReducedPoly expRawGapSum
  simp only [map_list_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [Function.comp_apply,Function.comp_apply,expectedTerm_eval,expRawGapTerm,Rat.cast_intCast]
lemma expectedReducedPoly_norm (v:Fin 18→ℝ)(θ:Fin 7→ℝ):
    normLinear v (expectedReducedPoly θ)=MvPolynomial.eval v (expectedReducedPoly θ) := by
  unfold expectedReducedPoly
  simp only [map_list_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [Function.comp_apply,Function.comp_apply,
    normLinear_expectedTerm_of_clean v θ _ _ (selectedRadix_clean r hr),expectedTerm_eval]
end Astra2.FivePathBOriginalNormalizedPolynomialV1.FirstSlack
end

section
namespace Astra2.FivePathBOriginalNormalizedPolynomialV1
open Matrix MvPolynomial
open scoped BigOperators
noncomputable def polyRealPart (P:MvPolynomial (Fin 18) ℂ):MvPolynomial (Fin 18) ℝ :=
  ∑ e∈P.support,monomial e (P.coeff e).re
theorem eval_polyRealPart (v:Fin 18→ℝ)(P:MvPolynomial (Fin 18) ℂ):
    MvPolynomial.eval v (polyRealPart P)=(MvPolynomial.eval (fun i=>(v i:ℂ)) P).re := by
  classical
  rw [polyRealPart,map_sum,MvPolynomial.eval_eq' (fun i=>(v i:ℂ)) P,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [eval_monomial,Finsupp.prod_fintype e (fun i n=>v i^n) (fun _=>pow_zero _)]
  have H : (∏ i,(v i:ℂ)^e i)=((∏ i,v i^e i:ℝ):ℂ) := by
    push_cast
    rfl
  rw [Complex.mul_re,H]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
lemma polyRealPart_add (P Q:MvPolynomial (Fin 18) ℂ):
    polyRealPart (P+Q)=polyRealPart P+polyRealPart Q := by
  apply MvPolynomial.funext
  intro v
  rw [map_add,eval_polyRealPart,eval_polyRealPart,eval_polyRealPart,map_add,Complex.add_re]
lemma polyRealPart_sub (P Q:MvPolynomial (Fin 18) ℂ):
    polyRealPart (P-Q)=polyRealPart P-polyRealPart Q := by
  apply MvPolynomial.funext
  intro v
  rw [map_sub,eval_polyRealPart,eval_polyRealPart,eval_polyRealPart,map_sub,Complex.sub_re]
lemma polyRealPart_mul_X (P:MvPolynomial (Fin 18) ℂ)(i:Fin 18):
    polyRealPart (P*X i)=polyRealPart P*X i := by
  apply MvPolynomial.funext
  intro v
  rw [map_mul,eval_polyRealPart,eval_polyRealPart,map_mul,MvPolynomial.eval_X,
    MvPolynomial.eval_X,Complex.mul_re]
  simp
lemma polyRealPart_mul_Xpow (P:MvPolynomial (Fin 18) ℂ)(i:Fin 18)(n:ℕ):
    polyRealPart (P*(X i)^n)=polyRealPart P*(X i)^n := by
  induction n with
  | zero=>simp
  | succ n ih=>rw [pow_succ,←mul_assoc,polyRealPart_mul_X,ih,mul_assoc,pow_succ]

noncomputable def polyMatrix (φ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=
  fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*φ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
lemma polyMatrix_eval (v:Fin 18→ℝ)(φ:Fin 7→ℝ):
    (polyMatrix φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))=Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2.compactMatrix v φ := by
  ext i j
  simp only [Matrix.map_apply,polyMatrix,Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2.compactMatrix]
  split <;> simp_all
  all_goals split <;> simp_all
  all_goals split <;> simp_all
noncomputable def gap (φ:Fin 7→ℝ):MvPolynomial (Fin 18) ℂ:=(polyMatrix 0).det-(polyMatrix φ).det
noncomputable def realGap (φ:Fin 7→ℝ):MvPolynomial (Fin 18) ℝ := polyRealPart (gap φ)
lemma gap_eval (v:Fin 18→ℝ)(φ:Fin 7→ℝ):
    (MvPolynomial.eval (fun i=>(v i:ℂ)) (gap φ)).re=
    (Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2.compactMatrix v 0).det.re-(Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2.compactMatrix v φ).det.re := by
  rw [gap,map_sub,RingHom.map_det,RingHom.map_det]
  change (((polyMatrix 0).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det-
    ((polyMatrix φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det).re=_
  rw [polyMatrix_eval,polyMatrix_eval,Complex.sub_re]
lemma normLinear_realGap_sum (v:Fin 18→ℝ)(φ:Fin 7→ℝ):
    normLinear v (realGap φ)=∑ e∈(gap φ).support,((gap φ).coeff e).re*normWeight v e := by
  rw [realGap,polyRealPart,map_sum]
  simp only [normLinear_monomial]
def NormalizedGapClaim : Prop :=
  ∀ (v:Fin 18→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→
    (∀ p∈([(1,3),(2,3),(4,6),(5,6),(10,12),(11,12),(13,15),(14,15)]:List (Fin 18×Fin 18)),(v p.2)^2≤v p.1)→
    (∀ i,i≠0→v i≤((((if i=3∨i=15 then (1:ℚ)/2 else 1):ℚ)):ℝ))→
    0≤normLinear v (realGap φ)
theorem original_scalar_of_normalized_gap (h:NormalizedGapClaim) : Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2.H1 := by
  intro v φ hn hl hc h0 h1
  change (Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2.compactMatrix v φ).det.re≤(Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2.compactMatrix v 0).det.re
  have E := normalized_eval_eq (gap φ) v h0 h1
  rw [gap_eval,←normLinear_realGap_sum] at E
  have G:=h v φ hn hl hc
  linarith only [E,G]
end Astra2.FivePathBOriginalNormalizedPolynomialV1
end

section
namespace Astra2.BenzenoidTwoDiagonalCofactor
open Matrix
variable {R : Type*} [CommRing R] {n : ℕ}
def diagUnit (i:Fin n) : Fin n→R := fun j=>if j=i then 1 else 0
def diagonalBump (A:Matrix (Fin n) (Fin n) R)(i:Fin n)(x:R) : Matrix (Fin n) (Fin n) R :=
  A.updateRow i (A i + x • diagUnit i)
def unitRow (A:Matrix (Fin n) (Fin n) R)(i:Fin n) : Matrix (Fin n) (Fin n) R :=
  A.updateRow i (diagUnit i)
lemma det_diagonalBump (A:Matrix (Fin n) (Fin n) R)(i:Fin n)(x:R) :
    (diagonalBump A i x).det=A.det+x*(unitRow A i).det := by
  rw [diagonalBump,Matrix.det_updateRow_add,Matrix.updateRow_eq_self,Matrix.det_updateRow_smul]
  rfl
lemma unitRow_diagonalBump_comm (A:Matrix (Fin n) (Fin n) R)(i j:Fin n)(h:i≠j)(x:R) :
    unitRow (diagonalBump A i x) j=diagonalBump (unitRow A j) i x := by
  ext r c
  by_cases hr:r=i
  · subst r
    simp [unitRow,diagonalBump,Matrix.updateRow_apply,h,Ne.symm h]
  · by_cases hrj:r=j
    · subst r
      simp [unitRow,diagonalBump,Matrix.updateRow_apply,h,Ne.symm h]
    · simp [unitRow,diagonalBump,Matrix.updateRow_apply,hr,hrj]
/-- Exact two-diagonal perturbation: the mixed coefficient is the
determinant with the two corresponding rows replaced by unit rows. -/
theorem det_two_diagonal_bumps (A:Matrix (Fin n) (Fin n) R)(i j:Fin n)(h:i≠j)(x y:R) :
    (diagonalBump (diagonalBump A i x) j y).det=
      A.det+x*(unitRow A i).det+y*(unitRow A j).det+x*y*(unitRow (unitRow A j) i).det := by
  rw [det_diagonalBump,det_diagonalBump,unitRow_diagonalBump_comm A i j h x,det_diagonalBump]
  ring
end Astra2.BenzenoidTwoDiagonalCofactor
end

section
namespace Astra2.FivePathBOriginalNormalizedPolynomialV1.FirstSlack
open Matrix MvPolynomial Astra2.FivePathBOriginalNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
/-- Removing the two exact original diagonal magnitude summands at
rows five and six leaves all other physical entries unchanged. -/
noncomputable def baseMatrix (φ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ) :=
  fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*φ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 4|6=>1+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
theorem polyMatrix_firstSlack_bumps (φ:Fin 7→ℝ):
    polyMatrix φ=diagonalBump (diagonalBump (baseMatrix φ) 5 (X 0^2*X 1)) 6 (X 0^2*X 2) := by
  apply Matrix.ext
  intro i j
  by_cases a:i=5
  · subst i
    by_cases b:j=5
    · subst j
      simp [polyMatrix,baseMatrix,diagonalBump,diagUnit,Matrix.updateRow_apply]
      all_goals ring
    · simp [polyMatrix,baseMatrix,diagonalBump,diagUnit,Matrix.updateRow_apply,b,Ne.symm b] <;> rfl
  · by_cases c:i=6
    · subst i
      by_cases d:j=6
      · subst j
        simp [polyMatrix,baseMatrix,diagonalBump,diagUnit,Matrix.updateRow_apply]
        all_goals ring
      · simp [polyMatrix,baseMatrix,diagonalBump,diagUnit,Matrix.updateRow_apply,d,Ne.symm d] <;> rfl
    · have h5 : i.val≠5 := fun h=>a (Fin.ext h)
      have h6 : i.val≠6 := fun h=>c (Fin.ext h)
      have E : polyMatrix φ i j=baseMatrix φ i j := by
        simp only [polyMatrix,baseMatrix]
        split
        · split <;> simp_all
        · rfl
      simpa [diagonalBump,Matrix.updateRow_apply,a,c] using E
theorem polyMatrix_det (φ:Fin 7→ℝ):
    (polyMatrix φ).det=(baseMatrix φ).det+
      (X 0^2*X 1)*(unitRow (baseMatrix φ) 5).det+
      (X 0^2*X 2)*(unitRow (baseMatrix φ) 6).det+
      (X 0^2*X 1)*(X 0^2*X 2)*(unitRow (unitRow (baseMatrix φ) 6) 5).det := by
  rw [polyMatrix_firstSlack_bumps,det_two_diagonal_bumps _ 5 6 (by decide)]
end Astra2.FivePathBOriginalNormalizedPolynomialV1.FirstSlack
end

section
namespace Astra2.FivePathBOriginalNormalizedPolynomialV1.FirstSlack
open Matrix MvPolynomial Astra2.FivePathBOriginalNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
noncomputable def minor (θ:Fin 7→ℝ):
    Matrix (Fin 10) (Fin 10) (MvPolynomial (Fin 18) ℂ) :=
  (polyMatrix θ).submatrix ![0,1,2,3,4,7,8,9,10,11] ![0,1,2,3,4,7,8,9,10,11]
lemma base_minor (θ:Fin 7→ℝ):
    (baseMatrix θ).submatrix ![0,1,2,3,4,7,8,9,10,11] ![0,1,2,3,4,7,8,9,10,11]=
    minor θ := by
  unfold minor
  rw [polyMatrix_firstSlack_bumps]
  ext i j
  have ha : (![0,1,2,3,4,7,8,9,10,11]:Fin 10→Fin 12) i≠5 := by fin_cases i <;> decide
  have hb : (![0,1,2,3,4,7,8,9,10,11]:Fin 10→Fin 12) i≠6 := by fin_cases i <;> decide
  simp [Matrix.submatrix_apply,diagonalBump,Matrix.updateRow_apply,ha,hb]
end Astra2.FivePathBOriginalNormalizedPolynomialV1.FirstSlack
end

section
namespace Astra2.FivePathBOriginalNormalizedPolynomialV1.FirstSlack
open MvPolynomial Astra2.FivePathBOriginalNormalizedPolynomialV1
open scoped BigOperators
def zeroSlack (v:Fin 18→ℝ)(i:Fin 18):ℝ := if i=16 then 0 else v i
noncomputable def zeroPairSub (i:Fin 18):MvPolynomial (Fin 18) ℝ :=
  if i=1∨i=2∨i=16 then 0 else X i
noncomputable def zeroPairSpecialize : MvPolynomial (Fin 18) ℝ→+*MvPolynomial (Fin 18) ℝ :=
  MvPolynomial.eval₂Hom C zeroPairSub
lemma zeroPairSpecialize_monomial_clean (e:Fin 18→₀ℕ)(c:ℝ)
    (h1:e 1=0)(h2:e 2=0)(h15:e 16=0) :
    zeroPairSpecialize (monomial e c)=monomial e c := by
  change MvPolynomial.eval₂ C zeroPairSub (monomial e c)=_
  rw [MvPolynomial.eval₂_monomial,monomial_eq]
  rw [Finsupp.prod_fintype e (fun i n=>(zeroPairSub i)^n) (fun _=>pow_zero _),
      Finsupp.prod_fintype e (fun i n=>(X i:MvPolynomial (Fin 18) ℝ)^n) (fun _=>pow_zero _)]
  refine congrArg (fun z : MvPolynomial (Fin 18) ℝ => C c * z) ?_
  apply Finset.prod_congr rfl
  intro i hi
  by_cases a:i=1
  · subst i; simp [h1]
  by_cases b:i=2
  · subst i; simp [h2]
  by_cases c:i=16
  · subst i; simp [h15]
  · simp [zeroPairSub,a,b,c]
lemma zeroPairSpecialize_monomial_dirty (e:Fin 18→₀ℕ)(c:ℝ)
    (i:Fin 18)(hi:i=1∨i=2∨i=16)(he:e i≠0) :
    zeroPairSpecialize (monomial e c)=0 := by
  change MvPolynomial.eval₂ C zeroPairSub (monomial e c)=0
  rw [MvPolynomial.eval₂_monomial,Finsupp.prod_fintype e (fun j n=>(zeroPairSub j)^n) (fun _=>pow_zero _)]
  have Z : (∏ j, (zeroPairSub j)^e j)=0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zeroPairSub,hi,zero_pow he])
  rw [Z,mul_zero]
lemma zeroPairSpecialize_monomial (e:Fin 18→₀ℕ)(c:ℝ):
    zeroPairSpecialize (monomial e c)=if e 1=0∧e 2=0∧e 16=0 then monomial e c else 0 := by
  by_cases h1:e 1=0
  · by_cases h2:e 2=0
    · by_cases h15:e 16=0
      · simp [h1,h2,h15,zeroPairSpecialize_monomial_clean e c h1 h2 h15]
      · simp [h1,h2,h15,zeroPairSpecialize_monomial_dirty e c 16 (by decide) h15]
    · simp [h1,h2,zeroPairSpecialize_monomial_dirty e c 2 (by decide) h2]
  · simp [h1,zeroPairSpecialize_monomial_dirty e c 1 (by decide) h1]
lemma normWeight_zeroSlack_invariant (v:Fin 18→ℝ)(e:Fin 18→₀ℕ)
    (h15:e 16=0)(h12:min (e 1) (e 2)=0) :
    normWeight (zeroSlack v) e=normWeight v e := by
  have E : (∏ i,(zeroSlack v i)^(e i-take e i))=
      ∏ i,v i^(e i-take e i) := by
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h:i=16
    · subst i; simp [h15]
    · simp [zeroSlack,h]
  unfold normWeight
  rw [E]
  simp [zeroSlack,h12]
theorem normLinear_zeroPair_zeroSlack (v:Fin 18→ℝ)(P:MvPolynomial (Fin 18) ℝ):
    normLinear (zeroSlack v) (zeroPairSpecialize P)=normLinear v (zeroPairSpecialize P) := by
  conv_lhs=>rw [P.as_sum]
  conv_rhs=>rw [P.as_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [zeroPairSpecialize_monomial]
  by_cases h:e 1=0∧e 2=0∧e 16=0
  · rw [if_pos h,normLinear_monomial,normLinear_monomial,
      normWeight_zeroSlack_invariant v e h.2.2 (by simp [h.1,h.2.1])]
  · simp [h]
lemma normLinear_zeroPair_single_zeroSlack (v:Fin 18→ℝ)(P:MvPolynomial (Fin 18) ℝ)
    (j:Fin 18)(hj:j=1∨j=2):
    normLinear (zeroSlack v) (zeroPairSpecialize P*X j)=
      normLinear v (zeroPairSpecialize P*X j) := by
  conv_lhs=>rw [P.as_sum]
  conv_rhs=>rw [P.as_sum]
  simp only [map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  rw [zeroPairSpecialize_monomial]
  by_cases h:e 1=0∧e 2=0∧e 16=0
  · rw [if_pos h]
    unfold X
    rw [monomial_mul,mul_one,normLinear_monomial,normLinear_monomial]
    congr 1
    apply normWeight_zeroSlack_invariant
    · rcases hj with rfl|rfl <;> simp [Finsupp.add_apply,Finsupp.single_apply,h.2.2]
    · rcases hj with rfl|rfl <;> simp [Finsupp.add_apply,Finsupp.single_apply,h.1,h.2.1]
  · simp [h]
lemma normLinear_mul_X0pow (v:Fin 18→ℝ)(P:MvPolynomial (Fin 18) ℝ)(n:ℕ) :
    normLinear v (P*(X 0)^n)=normLinear v P*(v 0)^n := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ,←mul_assoc,normLinear_mul_free v _ 0 (by decide) (by decide)
      (by decide) (by decide),ih,pow_succ,mul_assoc]
/-- Exact normalized residual for a mixed diagonal cofactor, whenever the
four entries of the bilinear expansion are free of the selected pair. -/
theorem normLinear_bilinear_cofactor_diffSlack (v:Fin 18→ℝ)(A B C D:MvPolynomial (Fin 18) ℝ) :
    let Q:=zeroPairSpecialize A+
      (zeroPairSpecialize B*X 1)*(X 0)^2+
      (zeroPairSpecialize C*X 2)*(X 0)^2+
      ((zeroPairSpecialize D*(X 0)^4)*X 1)*X 2
    normLinear v Q-normLinear (zeroSlack v) Q=
      normLinear v (zeroPairSpecialize D)*(v 0)^4*v 16 := by
  dsimp only
  simp only [map_add,normLinear_mul_X0pow,normLinear_mul_pair_1_2,
    normLinear_zeroPair_zeroSlack,normLinear_zeroPair_single_zeroSlack _ _ 1 (by decide),
    normLinear_zeroPair_single_zeroSlack _ _ 2 (by decide)]
  have Z0 : zeroSlack v 0=v 0 := rfl
  have Z3 : zeroSlack v 3=v 3 := rfl
  have Z15 : zeroSlack v 16=0 := rfl
  rw [Z0,Z3,Z15]
  ring
def zeroPairVals (v:Fin 18→ℝ)(i:Fin 18):ℝ := if i=1∨i=2∨i=16 then 0 else v i
theorem eval_zeroPairSpecialize (v:Fin 18→ℝ)(P:MvPolynomial (Fin 18) ℝ):
    MvPolynomial.eval v (zeroPairSpecialize P)=MvPolynomial.eval (zeroPairVals v) P := by
  rw [zeroPairSpecialize,MvPolynomial.map_eval₂Hom]
  have C0 : (MvPolynomial.eval v).comp (C : ℝ→+* MvPolynomial (Fin 18) ℝ)=RingHom.id ℝ := by
    ext x; simp
  rw [C0]
  change MvPolynomial.eval (fun i=>MvPolynomial.eval v (zeroPairSub i)) P=_
  have E : (fun i=>MvPolynomial.eval v (zeroPairSub i))=zeroPairVals v := by
    funext i
    by_cases h : i=1∨i=2∨i=16 <;> simp [zeroPairSub,zeroPairVals,h]
  rw [E]
end Astra2.FivePathBOriginalNormalizedPolynomialV1.FirstSlack
end

section
namespace Astra2.FivePathBOriginalNormalizedPolynomialV1.FirstSlack
open Matrix MvPolynomial Astra2.FivePathBOriginalNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
/-- Removing the two selected diagonal summands produces a matrix
independent of the two paired magnitudes and selected determinant sector. -/
theorem baseMatrix_eval_zeroPair (v:Fin 18→ℝ)(θ:Fin 7→ℝ):
    (baseMatrix θ).map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ)))=
      (baseMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ))) := by
  ext i j
  change MvPolynomial.eval (fun k=>(zeroPairVals v k:ℂ)) (baseMatrix θ i j)=
    MvPolynomial.eval (fun k=>(v k:ℂ)) (baseMatrix θ i j)
  simp only [baseMatrix]
  split <;> simp_all [zeroPairVals]
  all_goals split <;> simp_all [zeroPairVals]
  all_goals split <;> simp_all [zeroPairVals]
lemma map_unitRow_cofactor {R S:Type*} [CommRing R] [CommRing S]
    (f:R→+*S){n:ℕ}(A:Matrix (Fin n) (Fin n) R)(i:Fin n):
    (unitRow A i).map f=unitRow (A.map f) i := by
  ext r c
  by_cases hr:r=i
  · subst r
    simp [unitRow,diagUnit,Matrix.map_apply,Matrix.updateRow_apply]
  · simp [unitRow,Matrix.map_apply,Matrix.updateRow_apply,hr]
lemma eval_polyRealPart_det_gap (v:Fin 18→ℝ)
    (A B:Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ)):
    MvPolynomial.eval v (polyRealPart (A.det-B.det))=
      ((A.map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det -
        (B.map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det).re := by
  rw [eval_polyRealPart,map_sub,RingHom.map_det,RingHom.map_det]
  rfl
lemma zeroPairSpecialize_realDetGap (A B:Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ))
    (hA:∀v:Fin 18→ℝ,(A.map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ))))=
      A.map (MvPolynomial.eval (fun i=>(v i:ℂ))))
    (hB:∀v:Fin 18→ℝ,(B.map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ))))=
      B.map (MvPolynomial.eval (fun i=>(v i:ℂ)))) :
    zeroPairSpecialize (polyRealPart (A.det-B.det))=polyRealPart (A.det-B.det) := by
  apply MvPolynomial.funext
  intro v
  rw [eval_zeroPairSpecialize,eval_polyRealPart_det_gap,eval_polyRealPart_det_gap,hA v,hB v]
end Astra2.FivePathBOriginalNormalizedPolynomialV1.FirstSlack
end

section
namespace Astra2.FivePathBOriginalNormalizedPolynomialV1.FirstSlack
open Matrix MvPolynomial Astra2.FivePathBOriginalNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
noncomputable def rowChoice (j:Fin 4)
    (A:Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ)) :=
  if j=0 then A else if j=1 then unitRow A 5 else if j=2 then unitRow A 6
    else unitRow (unitRow A 6) 5
noncomputable def coefficient (θ:Fin 7→ℝ)(j:Fin 4) :
    MvPolynomial (Fin 18) ℝ :=
  polyRealPart ((rowChoice j (baseMatrix 0)).det-
    (rowChoice j (baseMatrix θ)).det)
lemma rowChoice_map_zeroPair (v:Fin 18→ℝ)(θ:Fin 7→ℝ)(j:Fin 4):
    (rowChoice j (baseMatrix θ)).map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ)))=
    (rowChoice j (baseMatrix θ)).map (MvPolynomial.eval (fun i=>(v i:ℂ))) := by
  unfold rowChoice
  split
  · exact baseMatrix_eval_zeroPair v θ
  · split
    · simp only [map_unitRow_cofactor,baseMatrix_eval_zeroPair]
    · split <;> simp only [map_unitRow_cofactor,baseMatrix_eval_zeroPair]
lemma coefficient_specialize (θ:Fin 7→ℝ)(j:Fin 4):
    zeroPairSpecialize (coefficient θ j)=coefficient θ j := by
  exact zeroPairSpecialize_realDetGap _ _ (fun v=>rowChoice_map_zeroPair v 0 j)
    (fun v=>rowChoice_map_zeroPair v θ j)
end Astra2.FivePathBOriginalNormalizedPolynomialV1.FirstSlack
end

section
namespace Astra2.BenzenoidTwoDiagonalCofactor
open Matrix
open scoped BigOperators
variable {R : Type*} [CommRing R]
lemma det_unitRow_minor {n:ℕ}(A:Matrix (Fin (n+1)) (Fin (n+1)) R)(i:Fin (n+1)):
    (unitRow A i).det=(A.submatrix i.succAbove i.succAbove).det := by
  have E : (unitRow A i).submatrix i.succAbove i.succAbove=
      A.submatrix i.succAbove i.succAbove := by
    ext r c
    simp [unitRow,Matrix.submatrix_apply,Matrix.updateRow_apply,Fin.succAbove_ne]
  rw [Matrix.det_succ_row _ i,Finset.sum_eq_single i]
  · have S : (-1:R)^(i.val+i.val)=1 := by
      rw [←two_mul,pow_mul]
      norm_num
    simp [unitRow,diagUnit,S,E]
  · intro j hj hji
    simp [unitRow,diagUnit,hji]
  · simp
theorem det_sector15_unitRows_minor (A:Matrix (Fin 12) (Fin 12) R):
    (unitRow (unitRow A 7) 5).det=
      (A.submatrix ![0,1,2,3,4,6,8,9,10,11] ![0,1,2,3,4,6,8,9,10,11]).det := by
  rw [det_unitRow_minor]
  have E : (unitRow A 7).submatrix (5:Fin 12).succAbove (5:Fin 12).succAbove=
    unitRow (A.submatrix (5:Fin 12).succAbove (5:Fin 12).succAbove) (6:Fin 11) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [E,det_unitRow_minor]
  have F : (A.submatrix (5:Fin 12).succAbove (5:Fin 12).succAbove).submatrix
      (6:Fin 11).succAbove (6:Fin 11).succAbove=
      A.submatrix ![0,1,2,3,4,6,8,9,10,11] ![0,1,2,3,4,6,8,9,10,11] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [F]
end Astra2.BenzenoidTwoDiagonalCofactor
end

section
namespace Astra2.BenzenoidTwoDiagonalCofactor
open Matrix
open scoped BigOperators
variable {R : Type*} [CommRing R]

theorem det_five_paths_first_slack_unitRows_minor (A:Matrix (Fin 12) (Fin 12) R):
    (unitRow (unitRow A 6) 5).det=(A.submatrix ![0,1,2,3,4,7,8,9,10,11] ![0,1,2,3,4,7,8,9,10,11]).det := by
  rw [det_unitRow_minor]
  have E : (unitRow A 6).submatrix (5:Fin 12).succAbove (5:Fin 12).succAbove=
    unitRow (A.submatrix (5:Fin 12).succAbove (5:Fin 12).succAbove) (5:Fin 11) := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [E,det_unitRow_minor]
  have F : (A.submatrix (5:Fin 12).succAbove (5:Fin 12).succAbove).submatrix
      (5:Fin 11).succAbove (5:Fin 11).succAbove=A.submatrix ![0,1,2,3,4,7,8,9,10,11] ![0,1,2,3,4,7,8,9,10,11] := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [F]

theorem det_five_pathA_second_slack_unitRows_minor (A:Matrix (Fin 12) (Fin 12) R):
    (unitRow (unitRow A 10) 7).det=(A.submatrix ![0,1,2,3,4,5,6,8,9,11] ![0,1,2,3,4,5,6,8,9,11]).det := by
  rw [det_unitRow_minor]
  have E : (unitRow A 10).submatrix (7:Fin 12).succAbove (7:Fin 12).succAbove=
    unitRow (A.submatrix (7:Fin 12).succAbove (7:Fin 12).succAbove) (9:Fin 11) := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [E,det_unitRow_minor]
  have F : (A.submatrix (7:Fin 12).succAbove (7:Fin 12).succAbove).submatrix
      (9:Fin 11).succAbove (9:Fin 11).succAbove=A.submatrix ![0,1,2,3,4,5,6,8,9,11] ![0,1,2,3,4,5,6,8,9,11] := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [F]

theorem det_five_pathB_second_slack_unitRows_minor (A:Matrix (Fin 12) (Fin 12) R):
    (unitRow (unitRow A 11) 10).det=(A.submatrix ![0,1,2,3,4,5,6,7,8,9] ![0,1,2,3,4,5,6,7,8,9]).det := by
  rw [det_unitRow_minor]
  have E : (unitRow A 11).submatrix (10:Fin 12).succAbove (10:Fin 12).succAbove=
    unitRow (A.submatrix (10:Fin 12).succAbove (10:Fin 12).succAbove) (10:Fin 11) := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [E,det_unitRow_minor]
  have F : (A.submatrix (10:Fin 12).succAbove (10:Fin 12).succAbove).submatrix
      (10:Fin 11).succAbove (10:Fin 11).succAbove=A.submatrix ![0,1,2,3,4,5,6,7,8,9] ![0,1,2,3,4,5,6,7,8,9] := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [F]

end Astra2.BenzenoidTwoDiagonalCofactor
end

section
namespace Astra2.FivePathBOriginalNormalizedPolynomialV1.FirstSlack
open Matrix MvPolynomial Astra2.FivePathBOriginalNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
theorem coefficient_three_minor (θ:Fin 7→ℝ):
    coefficient θ 3=polyRealPart ((minor 0).det-(minor θ).det) := by
  change polyRealPart ((unitRow (unitRow (baseMatrix 0) 6) 5).det-
    (unitRow (unitRow (baseMatrix θ) 6) 5).det)=_
  rw [det_five_paths_first_slack_unitRows_minor,det_five_paths_first_slack_unitRows_minor,base_minor,base_minor]
end Astra2.FivePathBOriginalNormalizedPolynomialV1.FirstSlack
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
lemma fivePathBOriginalRawAnalyticTerm00 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 1 1093 (0) (1))=((0:ℂ)+(1:ℂ)*Complex.I)*((v 0:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathBOriginalRawAnalyticTerm01 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 34 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 1:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathBOriginalRawAnalyticTerm02 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 1026 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 2:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathBOriginalRawAnalyticTerm03 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 32770 1092 (-1) (0))=((-1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 3:ℝ):ℂ)*phase (-φ 0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathBOriginalRawAnalyticTerm04 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 32770 1094 (-1) (0))=((-1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 3:ℝ):ℂ)*phase (φ 0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathBOriginalRawAnalyticTerm05 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 1048578 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 4:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
lemma fivePathBOriginalRawAnalyticTerm06 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 33554434 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 5:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathBOriginalRawAnalyticTerm07 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 1073741826 1090 (0) (-1))=((0:ℂ)+(-1:ℂ)*Complex.I)*((v 0^2*v 6:ℝ):ℂ)*phase (-φ 1) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathBOriginalRawAnalyticTerm08 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 1073741826 1096 (0) (-1))=((0:ℂ)+(-1:ℂ)*Complex.I)*((v 0^2*v 6:ℝ):ℂ)*phase (φ 1) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathBOriginalRawAnalyticTerm09 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 34359738370 1084 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 7:ℝ):ℂ)*phase (-φ 2) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathBOriginalRawAnalyticTerm10 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 34359738370 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 7:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathBOriginalRawAnalyticTerm11 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 34359738370 1102 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 7:ℝ):ℂ)*phase (φ 2) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
lemma fivePathBOriginalRawAnalyticTerm12 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 1099511627778 1066 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 8:ℝ):ℂ)*phase (-φ 3) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathBOriginalRawAnalyticTerm13 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 1099511627778 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 8:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathBOriginalRawAnalyticTerm14 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 1099511627778 1120 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 8:ℝ):ℂ)*phase (φ 3) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathBOriginalRawAnalyticTerm15 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 35184372088834 1012 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 9:ℝ):ℂ)*phase (-φ 4) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathBOriginalRawAnalyticTerm16 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 35184372088834 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 9:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathBOriginalRawAnalyticTerm17 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 35184372088834 1174 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 9:ℝ):ℂ)*phase (φ 4) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
lemma fivePathBOriginalRawAnalyticTerm18 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 1125899906842626 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 10:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathBOriginalRawAnalyticTerm19 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 36028797018963970 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 11:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathBOriginalRawAnalyticTerm20 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 1152921504606846978 850 (0) (-1))=((0:ℂ)+(-1:ℂ)*Complex.I)*((v 0^2*v 12:ℝ):ℂ)*phase (-φ 5) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathBOriginalRawAnalyticTerm21 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 1152921504606846978 1336 (0) (-1))=((0:ℂ)+(-1:ℂ)*Complex.I)*((v 0^2*v 12:ℝ):ℂ)*phase (φ 5) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathBOriginalRawAnalyticTerm22 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 36893488147419103234 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 13:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathBOriginalRawAnalyticTerm23 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 1180591620717411303426 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 14:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
lemma fivePathBOriginalRawAnalyticTerm24 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 37778931862957161709570 364 (-1) (0))=((-1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 15:ℝ):ℂ)*phase (-φ 6) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathBOriginalRawAnalyticTerm25 (v : Fin 18→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathBRawPacked 37778931862957161709570 1822 (-1) (0))=((-1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 15:ℝ):ℂ)*phase (φ 6) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathBRawPacked,fivePathBUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Matrix Astra2.BenzenoidScalarCertificate
def magnitudeFlip : Equiv.Perm (Fin 18) where
  toFun := ![0,14,13,15,11,10,12,9,8,7,5,4,6,2,1,3,17,16]
  invFun := ![0,14,13,15,11,10,12,9,8,7,5,4,6,2,1,3,17,16]
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide
def vertexFlip : Equiv.Perm (Fin 12) where
  toFun := ![2,4,0,3,1,11,10,9,8,7,6,5]
  invFun := ![2,4,0,3,1,11,10,9,8,7,6,5]
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide
def reflectedVals (v:Fin 18→ℝ):Fin 18→ℝ := v ∘ magnitudeFlip
def reflectedPhase (θ:Fin 7→ℝ):Fin 7→ℝ := fun i=> -θ (![6,5,4,3,2,1,0] i)
lemma magnitudeFlip_symm : magnitudeFlip.symm=magnitudeFlip := by
  ext i; rfl
lemma magnitudeFlip_invol (i:Fin 18):magnitudeFlip (magnitudeFlip i)=i :=
  magnitudeFlip.left_inv i
lemma reflectedPhase_zero : reflectedPhase (0:Fin 7→ℝ)=0 := by
  funext i; simp [reflectedPhase]
lemma reflectedVals_nonneg (v:Fin 18→ℝ)(hn:∀ i,0≤v i):∀ i,0≤reflectedVals v i := fun i=>hn (magnitudeFlip i)
lemma reflectedVals_lower (v:Fin 18→ℝ)(hl:∀ p∈pathBLower,(v p.2)^2≤v p.1):
    ∀ p∈pathBLower,(reflectedVals v p.2)^2≤reflectedVals v p.1 := by
  intro p hp
  have E : (magnitudeFlip p.1,magnitudeFlip p.2)∈pathBLower := by
    simp only [pathBLower,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact hl _ E
lemma reflectedVals_cap (v:Fin 18→ℝ)(hc:∀ i,i≠pathBUnbounded→v i≤(pathBCap i:ℝ)):
    ∀ i, i ≠ pathBUnbounded → reflectedVals v i ≤ (pathBCap i:ℝ) := by
  intro i hi
  have H:magnitudeFlip i≠pathBUnbounded := by
    intro e
    have E:magnitudeFlip pathBUnbounded=pathBUnbounded := by decide
    exact hi (magnitudeFlip.injective (e.trans E.symm))
  have E' : (magnitudeFlip i=3∨magnitudeFlip i=15) ↔ (i=3∨i=15) := by
    fin_cases i <;> decide
  have E:pathBCap (magnitudeFlip i)=pathBCap i := by
    unfold pathBCap
    by_cases h : i=3∨i=15
    · have h' := E'.2 h
      simp [h,h']
    · have h' : ¬(magnitudeFlip i=3∨magnitudeFlip i=15) := fun hn=>h (E'.1 hn)
      simp [h,h']
  exact E ▸ hc _ H
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_0 (v:Fin 18→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 0 j=expRawMatrixEval v φ fivePathBOriginalRaw 0 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathBOriginalRaw,expRawSum,expRawOne_eval,fivePathBOriginalRawAnalyticTerm00,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2

namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Matrix
theorem reflected_matrix_row0 (v:Fin 18→ℝ)(φ:Fin 7→ℝ)(j:Fin 12):
    compactMatrix (reflectedVals v) (reflectedPhase φ) 0 j=compactMatrix v φ (vertexFlip 0) (vertexFlip j) := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,reflectedVals,reflectedPhase,magnitudeFlip,vertexFlip,Function.comp_apply] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_1 (v:Fin 18→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 1 j=expRawMatrixEval v φ fivePathBOriginalRaw 1 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathBOriginalRaw,expRawSum,expRawOne_eval,fivePathBOriginalRawAnalyticTerm00,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2

namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Matrix
theorem reflected_matrix_row1 (v:Fin 18→ℝ)(φ:Fin 7→ℝ)(j:Fin 12):
    compactMatrix (reflectedVals v) (reflectedPhase φ) 1 j=compactMatrix v φ (vertexFlip 1) (vertexFlip j) := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,reflectedVals,reflectedPhase,magnitudeFlip,vertexFlip,Function.comp_apply] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_2 (v:Fin 18→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 2 j=expRawMatrixEval v φ fivePathBOriginalRaw 2 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathBOriginalRaw,expRawSum,expRawOne_eval,fivePathBOriginalRawAnalyticTerm00,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_3 (v:Fin 18→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 3 j=expRawMatrixEval v φ fivePathBOriginalRaw 3 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathBOriginalRaw,expRawSum,expRawOne_eval,fivePathBOriginalRawAnalyticTerm00,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2

namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Matrix
theorem reflected_matrix_row3 (v:Fin 18→ℝ)(φ:Fin 7→ℝ)(j:Fin 12):
    compactMatrix (reflectedVals v) (reflectedPhase φ) 3 j=compactMatrix v φ (vertexFlip 3) (vertexFlip j) := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,reflectedVals,reflectedPhase,magnitudeFlip,vertexFlip,Function.comp_apply] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_4 (v:Fin 18→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 4 j=expRawMatrixEval v φ fivePathBOriginalRaw 4 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathBOriginalRaw,expRawSum,expRawOne_eval,fivePathBOriginalRawAnalyticTerm00,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2

namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Matrix
theorem reflected_matrix_row4 (v:Fin 18→ℝ)(φ:Fin 7→ℝ)(j:Fin 12):
    compactMatrix (reflectedVals v) (reflectedPhase φ) 4 j=compactMatrix v φ (vertexFlip 4) (vertexFlip j) := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,reflectedVals,reflectedPhase,magnitudeFlip,vertexFlip,Function.comp_apply] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_7 (v:Fin 18→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 7 j=expRawMatrixEval v φ fivePathBOriginalRaw 7 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathBOriginalRaw,expRawSum,expRawOne_eval,fivePathBOriginalRawAnalyticTerm00,fivePathBOriginalRawAnalyticTerm06,fivePathBOriginalRawAnalyticTerm07,fivePathBOriginalRawAnalyticTerm13,fivePathBOriginalRawAnalyticTerm14,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2

namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Matrix
theorem reflected_matrix_row7 (v:Fin 18→ℝ)(φ:Fin 7→ℝ)(j:Fin 12):
    compactMatrix (reflectedVals v) (reflectedPhase φ) 7 j=compactMatrix v φ (vertexFlip 7) (vertexFlip j) := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,reflectedVals,reflectedPhase,magnitudeFlip,vertexFlip,Function.comp_apply] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_8 (v:Fin 18→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 8 j=expRawMatrixEval v φ fivePathBOriginalRaw 8 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathBOriginalRaw,expRawSum,expRawOne_eval,fivePathBOriginalRawAnalyticTerm00,fivePathBOriginalRawAnalyticTerm09,fivePathBOriginalRawAnalyticTerm10,fivePathBOriginalRawAnalyticTerm16,fivePathBOriginalRawAnalyticTerm17,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2

namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Matrix
theorem reflected_matrix_row8 (v:Fin 18→ℝ)(φ:Fin 7→ℝ)(j:Fin 12):
    compactMatrix (reflectedVals v) (reflectedPhase φ) 8 j=compactMatrix v φ (vertexFlip 8) (vertexFlip j) := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,reflectedVals,reflectedPhase,magnitudeFlip,vertexFlip,Function.comp_apply] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_9 (v:Fin 18→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 9 j=expRawMatrixEval v φ fivePathBOriginalRaw 9 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathBOriginalRaw,expRawSum,expRawOne_eval,fivePathBOriginalRawAnalyticTerm00,fivePathBOriginalRawAnalyticTerm12,fivePathBOriginalRawAnalyticTerm13,fivePathBOriginalRawAnalyticTerm18,fivePathBOriginalRawAnalyticTerm21,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2

namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Matrix
theorem reflected_matrix_row9 (v:Fin 18→ℝ)(φ:Fin 7→ℝ)(j:Fin 12):
    compactMatrix (reflectedVals v) (reflectedPhase φ) 9 j=compactMatrix v φ (vertexFlip 9) (vertexFlip j) := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,reflectedVals,reflectedPhase,magnitudeFlip,vertexFlip,Function.comp_apply] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_10 (v:Fin 18→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 10 j=expRawMatrixEval v φ fivePathBOriginalRaw 10 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathBOriginalRaw,expRawSum,expRawOne_eval,fivePathBOriginalRawAnalyticTerm00,fivePathBOriginalRawAnalyticTerm15,fivePathBOriginalRawAnalyticTerm16,fivePathBOriginalRawAnalyticTerm22,fivePathBOriginalRawAnalyticTerm25,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2

namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Matrix
theorem reflected_matrix_row10 (v:Fin 18→ℝ)(φ:Fin 7→ℝ)(j:Fin 12):
    compactMatrix (reflectedVals v) (reflectedPhase φ) 10 j=compactMatrix v φ (vertexFlip 10) (vertexFlip j) := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,reflectedVals,reflectedPhase,magnitudeFlip,vertexFlip,Function.comp_apply] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_11 (v:Fin 18→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 11 j=expRawMatrixEval v φ fivePathBOriginalRaw 11 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathBOriginalRaw,expRawSum,expRawOne_eval,fivePathBOriginalRawAnalyticTerm00,fivePathBOriginalRawAnalyticTerm19,fivePathBOriginalRawAnalyticTerm20,fivePathBOriginalRawAnalyticTerm23,fivePathBOriginalRawAnalyticTerm24,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2

namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Matrix
theorem reflected_matrix_row11 (v:Fin 18→ℝ)(φ:Fin 7→ℝ)(j:Fin 12):
    compactMatrix (reflectedVals v) (reflectedPhase φ) 11 j=compactMatrix v φ (vertexFlip 11) (vertexFlip j) := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,reflectedVals,reflectedPhase,magnitudeFlip,vertexFlip,Function.comp_apply] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Matrix Astra2.BenzenoidScalarCertificate
theorem compact_raw_first_minor_eq (v:Fin 18→ℝ)(φ:Fin 7→ℝ):
    (compactMatrix v φ).submatrix ![0,1,2,3,4,7,8,9,10,11] ![0,1,2,3,4,7,8,9,10,11]=
      (expRawMatrixEval v φ fivePathBOriginalRaw).submatrix ![0,1,2,3,4,7,8,9,10,11] ![0,1,2,3,4,7,8,9,10,11] := by
  ext i j
  fin_cases i
  · exact compact_raw_row_0 v φ ((![0,1,2,3,4,7,8,9,10,11]:Fin 10→Fin 12) j)
  · exact compact_raw_row_1 v φ ((![0,1,2,3,4,7,8,9,10,11]:Fin 10→Fin 12) j)
  · exact compact_raw_row_2 v φ ((![0,1,2,3,4,7,8,9,10,11]:Fin 10→Fin 12) j)
  · exact compact_raw_row_3 v φ ((![0,1,2,3,4,7,8,9,10,11]:Fin 10→Fin 12) j)
  · exact compact_raw_row_4 v φ ((![0,1,2,3,4,7,8,9,10,11]:Fin 10→Fin 12) j)
  · exact compact_raw_row_7 v φ ((![0,1,2,3,4,7,8,9,10,11]:Fin 10→Fin 12) j)
  · exact compact_raw_row_8 v φ ((![0,1,2,3,4,7,8,9,10,11]:Fin 10→Fin 12) j)
  · exact compact_raw_row_9 v φ ((![0,1,2,3,4,7,8,9,10,11]:Fin 10→Fin 12) j)
  · exact compact_raw_row_10 v φ ((![0,1,2,3,4,7,8,9,10,11]:Fin 10→Fin 12) j)
  · exact compact_raw_row_11 v φ ((![0,1,2,3,4,7,8,9,10,11]:Fin 10→Fin 12) j)
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
end

section
namespace Astra2.FivePathBOriginalNormalizedPolynomialV1.FirstSlack
open Matrix MvPolynomial Astra2.FivePathBOriginalNormalizedPolynomialV1 Astra2.BenzenoidScalarCertificate
open scoped BigOperators
lemma coefficient_eval_on_psd (v:Fin 18→ℝ)(θ:Fin 7→ℝ)(h0:v 1*v 2=v 16+(v 3)^2)(h1:v 13*v 14=v 17+(v 15)^2):
    MvPolynomial.eval v (coefficient θ 3)=MvPolynomial.eval v (expectedReducedPoly θ) := by
  rw [coefficient_three_minor,eval_polyRealPart,map_sub,RingHom.map_det,RingHom.map_det]
  have E (φ:Fin 7→ℝ):((minor φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det=expRadixSum 10 v φ pathBFirstSlackCofactorPoly := by
    change (((polyMatrix φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).submatrix ![0,1,2,3,4,7,8,9,10,11] ![0,1,2,3,4,7,8,9,10,11]).det=_
    rw [polyMatrix_eval,Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2.compact_raw_first_minor_eq,←pathBFirstSlackCofactorRaw_eval]
  change (((minor 0).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det-
    ((minor θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det).re=_
  rw [E,E,←expRadixGap,←normalizedGap_on_psd v θ h1,expectedReducedPoly_eval]
end Astra2.FivePathBOriginalNormalizedPolynomialV1.FirstSlack
end

section
namespace Astra2.FivePathBOriginalNormalizedPolynomialV1.FirstSlack
open Matrix MvPolynomial Astra2.FivePathBOriginalNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
theorem realGap_bilinear (θ:Fin 7→ℝ):
    realGap θ=zeroPairSpecialize (coefficient θ 0)+
      (zeroPairSpecialize (coefficient θ 1)*X 1)*(X 0)^2+
      (zeroPairSpecialize (coefficient θ 2)*X 2)*(X 0)^2+
      ((zeroPairSpecialize (coefficient θ 3)*(X 0)^4)*X 1)*X 2 := by
  simp only [coefficient_specialize]
  change polyRealPart (gap θ)=_
  rw [gap,polyMatrix_det 0,polyMatrix_det θ]
  have E : (baseMatrix 0).det+X 0^2*X 1*(unitRow (baseMatrix 0) 5).det+
      X 0^2*X 2*(unitRow (baseMatrix 0) 6).det+
      X 0^2*X 1*(X 0^2*X 2)*(unitRow (unitRow (baseMatrix 0) 6) 5).det-
      ((baseMatrix θ).det+X 0^2*X 1*(unitRow (baseMatrix θ) 5).det+
      X 0^2*X 2*(unitRow (baseMatrix θ) 6).det+
      X 0^2*X 1*(X 0^2*X 2)*(unitRow (unitRow (baseMatrix θ) 6) 5).det)=
    (baseMatrix 0).det-(baseMatrix θ).det+
      (((unitRow (baseMatrix 0) 5).det-(unitRow (baseMatrix θ) 5).det)*X 1)*(X 0)^2+
      (((unitRow (baseMatrix 0) 6).det-(unitRow (baseMatrix θ) 6).det)*X 2)*(X 0)^2+
      ((((unitRow (unitRow (baseMatrix 0) 6) 5).det-
      (unitRow (unitRow (baseMatrix θ) 6) 5).det)*(X 0)^4)*X 1)*X 2 := by ring
  rw [E]
  simp only [polyRealPart_add,polyRealPart_mul_X,polyRealPart_mul_Xpow]
  rfl
theorem normalized_actual_cofactor (v:Fin 18→ℝ)(θ:Fin 7→ℝ):
    normLinear v (realGap θ)-normLinear (zeroSlack v) (realGap θ)=
      normLinear v (coefficient θ 3)*(v 0)^4*v 16 := by
  rw [realGap_bilinear]
  exact (normLinear_bilinear_cofactor_diffSlack v (coefficient θ 0)
    (coefficient θ 1) (coefficient θ 2) (coefficient θ 3)).trans
      (by rw [coefficient_specialize])
end Astra2.FivePathBOriginalNormalizedPolynomialV1.FirstSlack
end

section
namespace Astra2.FivePathBOriginalNormalizedPolynomialV1
open MvPolynomial
/-- The actual relation variety is parametrized by arbitrary real
assignments with the two slack coordinates overwritten. -/
noncomputable def subValues (v:Fin 18→ℝ) (i:Fin 18):ℝ :=
  if i=16 then v 1*v 2-(v 3)^2 else if i=17 then v 13*v 14-(v 15)^2 else v i
lemma eval_psdSpecialize (v:Fin 18→ℝ) (P:MvPolynomial (Fin 18) ℝ) :
    MvPolynomial.eval v (psdSpecialize P)=MvPolynomial.eval (subValues v) P := by
  rw [psdSpecialize,MvPolynomial.map_eval₂Hom]
  have C0 : (MvPolynomial.eval v).comp (C : ℝ→+* MvPolynomial (Fin 18) ℝ)=RingHom.id ℝ := by
    ext x
    simp
  rw [C0]
  change MvPolynomial.eval (fun i=>MvPolynomial.eval v (psdSub i)) P=_
  have E : (fun i=>MvPolynomial.eval v (psdSub i))=subValues v := by
    funext i
    by_cases h15:i=16
    · simp [psdSub,subValues,h15]
    by_cases h16:i=17
    · simp [psdSub,subValues,h15,h16]
    · simp [psdSub,subValues,h15,h16]
  rw [E]
lemma subValues_eq0 (v:Fin 18→ℝ) :
    subValues v 1*subValues v 2=subValues v 16+(subValues v 3)^2 := by
  simp [subValues] <;> ring
lemma subValues_eq2 (v:Fin 18→ℝ) :
    subValues v 13*subValues v 14=subValues v 17+(subValues v 15)^2 := by
  simp [subValues] <;> ring
/-- Equality on the entire actual two-PSD relation variety suffices
for equality of the normalized linear evaluation on arbitrary magnitudes.
The normalized functional necessarily annihilates the relation ideal. -/
theorem normLinear_eq_of_psd_eval_eq (v:Fin 18→ℝ) (P Q:MvPolynomial (Fin 18) ℝ)
    (h:∀ w:Fin 18→ℝ,
      w 1*w 2=w 16+(w 3)^2→w 13*w 14=w 17+(w 15)^2→
      MvPolynomial.eval w P=MvPolynomial.eval w Q) :
    normLinear v P=normLinear v Q := by
  have E : psdSpecialize P=psdSpecialize Q := by
    apply MvPolynomial.funext
    intro w
    rw [eval_psdSpecialize,eval_psdSpecialize]
    exact h (subValues w) (subValues_eq0 w) (subValues_eq2 w)
  rw [← normLinear_psdSpecialize v P,← normLinear_psdSpecialize v Q,E]
end Astra2.FivePathBOriginalNormalizedPolynomialV1
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior
noncomputable def pathBFirstSlackExtraValue (v:Fin 18→ℝ)(θ:Fin 7→ℝ)(l:List PathBPackedTerm):ℝ :=
  (l.map fun p=>(p.2.2:ℝ)*expTermValue v θ (pathACofactor10ReducedTerm 0 16 (pathBUnpack p))).sum
lemma pathBFirstSlackExtraValue_nonneg (v:Fin 18→ℝ)(θ:Fin 7→ℝ)(hn:∀ i,0≤v i)
    (l:List PathBPackedTerm):0≤pathBFirstSlackExtraValue v θ l := by
  unfold pathBFirstSlackExtraValue
  apply List.sum_nonneg
  intro a ha
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg _) (expTermValue_nonneg v θ hn _)
lemma pathBFirstSlackExtraRadix_gap (v:Fin 18→ℝ)(θ:Fin 7→ℝ)(l:List PathBPackedTerm)
    (h:∀ p∈l,pathACofactor10ValidTerm (0:Fin 18) 16 (pathBUnpack p)):
    (expRadixGap 10 v θ (l.flatMap fun p=>pathACofactor10PairRadix 0 16 1 p.2.2 (pathBUnpack p))).re=
      2*pathBFirstSlackExtraValue v θ l := by
  induction l with
  | nil=>simp [expRadixGap,expRadixSum,pathBFirstSlackExtraValue]
  | cons p l ih=>
    have H:=h p (by simp)
    have G:=ih (fun q hp=>h q (List.mem_cons_of_mem _ hp))
    rw [List.flatMap_cons,pathACofactor10RadixGap_append,Complex.add_re,
      pathACofactor10PairRadix_gap v θ 0 16 1 p.2.2 _ H.2.2.1 H.2.2.2,G]
    simp only [pathBFirstSlackExtraValue,List.map_cons,List.sum_cons,Int.cast_one,Int.cast_natCast]
    ring
theorem pathBFirstSlackCofactorFullSelected_gap (v:Fin 18→ℝ)(θ:Fin 7→ℝ):
    (expRadixGap 10 v θ pathBFirstSlackCofactorFullNormPhases).re=
      2*expCostsValue (fun i=>expTermValue v θ (pathACofactor10ReducedTerm 0 16 (pathBIndependentSector16PosTerm i))) pathBIndependentSector16PosCapacity-
      2*expCostsValue (fun i=>expTermValue v θ (pathACofactor10ReducedTerm 0 16 (pathBIndependentSector16NegTerm i))) pathBIndependentSector16NegCapacity+
      2*pathBFirstSlackExtraValue v θ pathBFirstSlackRemainingPos := by
  rw [←pathACofactor10RadixGap_normalize v θ pathBFirstSlackCofactorFullNormPhases,
    ←pathBFirstSlackCofactorFullSelected_exact,pathACofactor10RadixGap_normalize]
  rw [pathBFirstSlackCofactorFullSelectedRadix,pathACofactor10RadixGap_append,Complex.add_re,
    pathACofactor10RadixGap_append,Complex.add_re,
    pathACofactor10PairRadix_flatMap_gap _ _ _ _ _ _ _ pathBFirstSlackCofactorFullPos_valid,
    pathACofactor10PairRadix_flatMap_gap _ _ _ _ _ _ _ pathBFirstSlackCofactorFullNeg_valid,
    pathBFirstSlackExtraRadix_gap _ _ _ pathBFirstSlackCofactorRemaining_valid]
  push_cast
  ring
theorem pathBFirstSlackCofactorFullGroundBudget (v:Fin 18→ℝ)(θ:Fin 7→ℝ)
    (hn:∀ i,0≤v i)(hl:∀ p∈pathBLower,(v p.2)^2≤v p.1)
    (hc:∀ i,i≠pathBUnbounded→v i≤(pathBCap i:ℝ)):
    0≤(v 0)^4*v 16*(expRadixGap 10 v θ pathBFirstSlackCofactorFullNormPhases).re := by
  rw [pathBFirstSlackCofactorFullSelected_gap,mul_add,mul_sub]
  have P:=pathACofactor10ReducedCosts_scale v θ 0 16 (by decide)
    pathBIndependentSector16PosCapacity pathBIndependentSector16PosTerm (fun p hp=>(pathBFirstSlackCofactorFullPos_valid p hp).2)
  have N:=pathACofactor10ReducedCosts_scale v θ 0 16 (by decide)
    pathBIndependentSector16NegCapacity pathBIndependentSector16NegTerm (fun p hp=>(pathBFirstSlackCofactorFullNeg_valid p hp).2)
  have H := pathBIndependentSector16_angular_budget v θ hn hl hc
  have E := mul_nonneg (mul_nonneg (pow_nonneg (hn 0) 4) (hn 16))
    (mul_nonneg (by norm_num : (0:ℝ)≤2) (pathBFirstSlackExtraValue_nonneg v θ hn pathBFirstSlackRemainingPos))
  have P2 : (v 0)^4*v 16*(2*expCostsValue
      (fun i=>expTermValue v θ (pathACofactor10ReducedTerm 0 16 (pathBIndependentSector16PosTerm i))) pathBIndependentSector16PosCapacity)=
      2*expCostsValue (fun i=>expTermValue v θ (pathBIndependentSector16PosTerm i)) pathBIndependentSector16PosCapacity := by
    linear_combination 2*P
  have N2 : (v 0)^4*v 16*(2*expCostsValue
      (fun i=>expTermValue v θ (pathACofactor10ReducedTerm 0 16 (pathBIndependentSector16NegTerm i))) pathBIndependentSector16NegCapacity)=
      2*expCostsValue (fun i=>expTermValue v θ (pathBIndependentSector16NegTerm i)) pathBIndependentSector16NegCapacity := by
    linear_combination 2*N
  rw [P2,N2]
  exact add_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left H (by norm_num))) E
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.FivePathBOriginalNormalizedPolynomialV1.FirstSlack
open Matrix MvPolynomial Astra2.FivePathBOriginalNormalizedPolynomialV1 Astra2.BenzenoidScalarCertificate
open scoped BigOperators
theorem normalized_gap_zeroSlack_le (v:Fin 18→ℝ)(θ:Fin 7→ℝ)(hn:∀ i,0≤v i)
    (hl:∀ p∈pathBLower,(v p.2)^2≤v p.1)
    (hc:∀ i,i≠pathBUnbounded→v i≤(pathBCap i:ℝ)):
    normLinear (zeroSlack v) (realGap θ)≤normLinear v (realGap θ) := by
  apply sub_nonneg.mp
  rw [normalized_actual_cofactor,normLinear_eq_of_psd_eval_eq v _ _
    (fun w h0 h1=>coefficient_eval_on_psd w θ h0 h1),expectedReducedPoly_norm,expectedReducedPoly_eval]
  have H := pathBFirstSlackCofactorFullGroundBudget v θ hn hl hc
  simpa only [mul_comm,mul_left_comm,mul_assoc] using H
theorem normalized_gap_zeroSlack_sum_le (v:Fin 18→ℝ)(θ:Fin 7→ℝ)(hn:∀ i,0≤v i)
    (hl:∀ p∈pathBLower,(v p.2)^2≤v p.1)
    (hc:∀ i,i≠pathBUnbounded→v i≤(pathBCap i:ℝ)):
    (∑ e∈(gap θ).support,((gap θ).coeff e).re*normWeight (zeroSlack v) e)≤
      (∑ e∈(gap θ).support,((gap θ).coeff e).re*normWeight v e) := by
  rw [←normLinear_realGap_sum,←normLinear_realGap_sum]
  exact normalized_gap_zeroSlack_le v θ hn hl hc
end Astra2.FivePathBOriginalNormalizedPolynomialV1.FirstSlack
end

section
namespace Astra2.FivePathBOriginalNormalizedPolynomialV1
open MvPolynomial Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open scoped BigOperators
lemma mappedPower_eval (e:Fin 18→₀ℕ)(i:Fin 18):
    Finsupp.mapDomain magnitudeFlip e i=e (magnitudeFlip i) := by
  rw [Finsupp.mapDomain_equiv_apply,magnitudeFlip_symm]
lemma take_reflect (e:Fin 18→₀ℕ)(i:Fin 18):
    take (Finsupp.mapDomain magnitudeFlip e) i=take e (magnitudeFlip i) := by
  unfold take
  simp only [mappedPower_eval]
  fin_cases i <;> simp [magnitudeFlip,min_comm]
lemma reflectedNormWeight (v:Fin 18→ℝ)(e:Fin 18→₀ℕ):
    normWeight v (Finsupp.mapDomain magnitudeFlip e)=normWeight (reflectedVals v) e := by
  have P : (∏ i,v i^((Finsupp.mapDomain magnitudeFlip e) i-take (Finsupp.mapDomain magnitudeFlip e) i))=
      ∏ i,(reflectedVals v) i^(e i-take e i) := by
    apply Fintype.prod_equiv magnitudeFlip
    intro i
    rw [mappedPower_eval,take_reflect]
    simp [reflectedVals,magnitudeFlip_invol]
  unfold normWeight
  rw [P]
  simp only [mappedPower_eval,reflectedVals,Function.comp_apply]
  change (∏ i,v (magnitudeFlip i)^(e i-take e i))*(v 16+(v 3)^2)^(min (e 14) (e 13))*
      (v 17+(v 15)^2)^(min (e 2) (e 1))=
    (∏ i,v (magnitudeFlip i)^(e i-take e i))*(v 17+(v 15)^2)^(min (e 1) (e 2))*
      (v 16+(v 3)^2)^(min (e 13) (e 14))
  rw [min_comm (e 14) (e 13),min_comm (e 2) (e 1)]
  ring
theorem normLinear_reflected_rename (v:Fin 18→ℝ)(p:MvPolynomial (Fin 18) ℝ):
    normLinear v (rename magnitudeFlip p)=normLinear (reflectedVals v) p := by
  conv_lhs=>rw [p.as_sum]
  conv_rhs=>rw [p.as_sum]
  simp only [map_sum,rename_monomial,normLinear_monomial,reflectedNormWeight]
end Astra2.FivePathBOriginalNormalizedPolynomialV1
end

section
namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Matrix
theorem reflected_matrix_row2 (v:Fin 18→ℝ)(φ:Fin 7→ℝ)(j:Fin 12):
    compactMatrix (reflectedVals v) (reflectedPhase φ) 2 j=compactMatrix v φ (vertexFlip 2) (vertexFlip j) := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,reflectedVals,reflectedPhase,magnitudeFlip,vertexFlip,Function.comp_apply] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_5 (v:Fin 18→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 5 j=expRawMatrixEval v φ fivePathBOriginalRaw 5 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathBOriginalRaw,expRawSum,expRawOne_eval,fivePathBOriginalRawAnalyticTerm00,fivePathBOriginalRawAnalyticTerm01,fivePathBOriginalRawAnalyticTerm04,fivePathBOriginalRawAnalyticTerm05,fivePathBOriginalRawAnalyticTerm08,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2

namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Matrix
theorem reflected_matrix_row5 (v:Fin 18→ℝ)(φ:Fin 7→ℝ)(j:Fin 12):
    compactMatrix (reflectedVals v) (reflectedPhase φ) 5 j=compactMatrix v φ (vertexFlip 5) (vertexFlip j) := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,reflectedVals,reflectedPhase,magnitudeFlip,vertexFlip,Function.comp_apply] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_6 (v:Fin 18→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 6 j=expRawMatrixEval v φ fivePathBOriginalRaw 6 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathBOriginalRaw,expRawSum,expRawOne_eval,fivePathBOriginalRawAnalyticTerm00,fivePathBOriginalRawAnalyticTerm02,fivePathBOriginalRawAnalyticTerm03,fivePathBOriginalRawAnalyticTerm10,fivePathBOriginalRawAnalyticTerm11,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2

namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Matrix
theorem reflected_matrix_row6 (v:Fin 18→ℝ)(φ:Fin 7→ℝ)(j:Fin 12):
    compactMatrix (reflectedVals v) (reflectedPhase φ) 6 j=compactMatrix v φ (vertexFlip 6) (vertexFlip j) := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,reflectedVals,reflectedPhase,magnitudeFlip,vertexFlip,Function.comp_apply] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open Matrix
theorem reflected_matrix (v:Fin 18→ℝ)(φ:Fin 7→ℝ):
    compactMatrix (reflectedVals v) (reflectedPhase φ)=
      (compactMatrix v φ).submatrix vertexFlip vertexFlip := by
  ext i j
  fin_cases i
  · exact reflected_matrix_row0 v φ j
  · exact reflected_matrix_row1 v φ j
  · exact reflected_matrix_row2 v φ j
  · exact reflected_matrix_row3 v φ j
  · exact reflected_matrix_row4 v φ j
  · exact reflected_matrix_row5 v φ j
  · exact reflected_matrix_row6 v φ j
  · exact reflected_matrix_row7 v φ j
  · exact reflected_matrix_row8 v φ j
  · exact reflected_matrix_row9 v φ j
  · exact reflected_matrix_row10 v φ j
  · exact reflected_matrix_row11 v φ j
theorem reflected_determinant (v:Fin 18→ℝ)(φ:Fin 7→ℝ):
    (compactMatrix (reflectedVals v) (reflectedPhase φ)).det=(compactMatrix v φ).det := by
  rw [reflected_matrix,Matrix.det_submatrix_equiv_self]
end Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
end

section
namespace Astra2.FivePathBOriginalNormalizedPolynomialV1
open MvPolynomial Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
lemma reflected_realGap_eval (v:Fin 18→ℝ)(θ:Fin 7→ℝ):
    MvPolynomial.eval v (rename magnitudeFlip (realGap (reflectedPhase θ)))=MvPolynomial.eval v (realGap θ) := by
  rw [MvPolynomial.eval_rename]
  change MvPolynomial.eval (reflectedVals v) (realGap (reflectedPhase θ))=MvPolynomial.eval v (realGap θ)
  rw [realGap,eval_polyRealPart,gap_eval,realGap,eval_polyRealPart,gap_eval]
  have Z:=reflected_determinant v 0
  rw [reflectedPhase_zero] at Z
  rw [Z,reflected_determinant]
theorem reflected_normalized_gap (v:Fin 18→ℝ)(θ:Fin 7→ℝ):
    normLinear (reflectedVals v) (realGap (reflectedPhase θ))=normLinear v (realGap θ) := by
  rw [←normLinear_reflected_rename]
  exact normLinear_eq_of_psd_eval_eq v _ _ (fun u h0 h1=>reflected_realGap_eval u θ)
end Astra2.FivePathBOriginalNormalizedPolynomialV1
end

section
namespace Astra2.FivePathBOriginalNormalizedPolynomialV1
open Matrix MvPolynomial Astra2.BenzenoidScalarCertificate Astra2.ExtendedClosedFivePathBCompactScalarPhysicalSplitV2
open scoped BigOperators
def zeroSecondSlack (v:Fin 18→ℝ):Fin 18→ℝ := fun i=>if i=17 then 0 else v i
lemma reflected_zeroSecond (v:Fin 18→ℝ):
    reflectedVals (zeroSecondSlack v)=FirstSlack.zeroSlack (reflectedVals v) := by
  funext i
  fin_cases i <;> simp [reflectedVals,zeroSecondSlack,FirstSlack.zeroSlack,magnitudeFlip,Function.comp_apply]
theorem second_slack_normalized_monotone (v:Fin 18→ℝ)(θ:Fin 7→ℝ)
    (hn:∀ i,0≤v i)(hl:∀ p∈pathBLower,(v p.2)^2≤v p.1)
    (hc:∀ i,i≠pathBUnbounded→v i≤(pathBCap i:ℝ)):
    normLinear (zeroSecondSlack v) (realGap θ)≤normLinear v (realGap θ) := by
  have H := FirstSlack.normalized_gap_zeroSlack_le (reflectedVals v) (reflectedPhase θ)
    (reflectedVals_nonneg v hn) (reflectedVals_lower v hl) (reflectedVals_cap v hc)
  rw [←reflected_zeroSecond,reflected_normalized_gap,reflected_normalized_gap] at H
  exact H
theorem second_slack_normalized_sum_monotone (v:Fin 18→ℝ)(θ:Fin 7→ℝ)
    (hn:∀ i,0≤v i)(hl:∀ p∈pathBLower,(v p.2)^2≤v p.1)
    (hc:∀ i,i≠pathBUnbounded→v i≤(pathBCap i:ℝ)):
    (∑ e∈(gap θ).support,((gap θ).coeff e).re*normWeight (zeroSecondSlack v) e)≤
      (∑ e∈(gap θ).support,((gap θ).coeff e).re*normWeight v e) := by
  rw [←normLinear_realGap_sum,←normLinear_realGap_sum]
  exact second_slack_normalized_monotone v θ hn hl hc
end Astra2.FivePathBOriginalNormalizedPolynomialV1
end

section
namespace Astra2.ExtendedClosedFivePathBCompactNormalizedFourPartSplitV7
open Astra2.FivePathBOriginalNormalizedPolynomialV1 Astra2.BenzenoidScalarCertificate
theorem literal_h4 : H4 := by
  intro v φ hn hl hc
  apply second_slack_normalized_sum_monotone v φ hn hl
  intro i hi
  by_cases h : i=3∨i=15 <;> simpa [pathBCap,pathBUnbounded,h] using hc i hi
end Astra2.ExtendedClosedFivePathBCompactNormalizedFourPartSplitV7
end

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := Astra2.ExtendedClosedFivePathBCompactNormalizedFourPartSplitV7.literal_h4
