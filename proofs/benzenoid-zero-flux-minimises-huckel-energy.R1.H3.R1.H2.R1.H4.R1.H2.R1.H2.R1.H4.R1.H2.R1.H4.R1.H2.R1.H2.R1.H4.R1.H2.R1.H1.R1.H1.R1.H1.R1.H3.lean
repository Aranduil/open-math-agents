import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Matrix
open scoped Matrix ComplexOrder BigOperators
noncomputable def compactMatrix (v:Fin 19→ℝ) (φ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ :=
  fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 19):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*φ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Matrix
open scoped Matrix ComplexOrder BigOperators
def H1 : Prop :=
  ∀ (v:Fin 19→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→(∀ q∈([(1,3),(2,3),(4,6),(5,6),(8,10),(9,10),(11,13),(12,13),(14,16),(15,16)]:List (Fin 19×Fin 19)),(v q.2)^2≤v q.1)→(∀ i,i≠0→v i≤((if i=3∨i=10 then 1/2 else 1:ℚ):ℝ))→v 1*v 2=v 17+(v 3)^2→v 8*v 9=v 18+(v 10)^2→let M (φ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 19):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*φ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0;(M φ).det.re≤(M 0).det.re

def H2 : Prop :=
  (∀ (v:Fin 19→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→(∀ q∈([(1,3),(2,3),(4,6),(5,6),(8,10),(9,10),(11,13),(12,13),(14,16),(15,16)]:List (Fin 19×Fin 19)),(v q.2)^2≤v q.1)→(∀ i,i≠0→v i≤((if i=3∨i=10 then 1/2 else 1:ℚ):ℝ))→v 1*v 2=v 17+(v 3)^2→v 8*v 9=v 18+(v 10)^2→let M (φ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 19):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*φ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0;(M φ).det.re≤(M 0).det.re) → (let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let J (S : ℤ→ℤ→Finset V):Prop:=∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,let A:Finset V:=S a b;((∀ u∈A,cellsOf u⊆H)∧∀ u∈A,∀ z:V,cellsOf z⊆H→z∉A→(cellsOf u∩cellsOf z).card≤1)→(∀ K:Finset (ℤ×ℤ),K⊆H→K.card<H.card→IsBenzenoid K→G K)→G H
  J (fun a b:ℤ=>{(a,b,true),(a,b,false),(a+1,b,true),(a+1,b,false),(a+1,b+1,true)}))

theorem main : H1 → H2 → Astra2.ExtendedClosedFiveNativeSplitV1.H1 := fun a b => b a
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactNormalizedFourPartSplitV4
/-! Exact generic normalized determinant evaluation and independent zero-slack base plus the two original mixed-diagonal cofactor restorations. All actual weights, signs and PSD slack coordinates retained. Credit: @nlhoahiep (problem), merged reduction authors, @damred. -/
open Matrix MvPolynomial
open scoped Matrix BigOperators
private noncomputable def literalP (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
private noncomputable def literalM (v:Fin 19→ℝ) (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 19):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
private lemma literal_matrix_eval (v:Fin 19→ℝ)(φ:Fin 7→ℝ):
    (literalP φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))=literalM v φ := by
  ext i j
  simp only [Matrix.map_apply,literalP,literalM]
  split <;> simp_all
  all_goals split <;> simp_all
  all_goals split <;> simp_all
private lemma literal_gap_eval (v:Fin 19→ℝ)(φ:Fin 7→ℝ):
    (MvPolynomial.eval (fun i=>(v i:ℂ)) ((literalP 0).det-(literalP φ).det)).re=
    (literalM v 0).det.re-(literalM v φ).det.re := by
  rw [map_sub,RingHom.map_det,RingHom.map_det]
  change (((literalP 0).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det-
    ((literalP φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det).re=_
  rw [literal_matrix_eval,literal_matrix_eval,Complex.sub_re]
def H1 : Prop :=
  ∀ (g:MvPolynomial (Fin 19) ℂ)(v:Fin 19→ℝ),
    v 1*v 2=v 17+(v 3)^2→v 8*v 9=v 18+(v 10)^2→
  let k (e:Fin 19→₀ℕ)(i:Fin 19):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=8∨i=9 then min (e 8) (e 9) else 0
  (MvPolynomial.eval (fun i=>(v i:ℂ)) g).re=∑ e∈g.support,(g.coeff e).re*((∏ i,v i^(e i-k e i))*(v 17+(v 3)^2)^(min (e 1) (e 2))*(v 18+(v 10)^2)^(min (e 8) (e 9)))

def H2 : Prop :=
  ∀ (v:Fin 19→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→
    (∀ q∈([(1,3),(2,3),(4,6),(5,6),(8,10),(9,10),(11,13),(12,13),(14,16),(15,16)]:List (Fin 19×Fin 19)),(v q.2)^2≤v q.1)→
    (∀ i,i≠0→v i≤((if i=3∨i=10 then (1:ℚ)/2 else 1):ℝ))→
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
  let g:=(P 0).det-(P φ).det
  let k (e:Fin 19→₀ℕ)(i:Fin 19):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=8∨i=9 then min (e 8) (e 9) else 0
  let F (w:Fin 19→ℝ):ℝ:=∑ e∈g.support,(g.coeff e).re*((∏ i,w i^(e i-k e i))*(w 17+(w 3)^2)^(min (e 1) (e 2))*(w 18+(w 10)^2)^(min (e 8) (e 9)))
  0≤F (fun i=>if i=17∨i=18 then 0 else v i)

def H3 : Prop :=
  ∀ (v:Fin 19→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→
    (∀ q∈([(1,3),(2,3),(4,6),(5,6),(8,10),(9,10),(11,13),(12,13),(14,16),(15,16)]:List (Fin 19×Fin 19)),(v q.2)^2≤v q.1)→
    (∀ i,i≠0→v i≤((if i=3∨i=10 then (1:ℚ)/2 else 1):ℝ))→
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
  let g:=(P 0).det-(P φ).det
  let k (e:Fin 19→₀ℕ)(i:Fin 19):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=8∨i=9 then min (e 8) (e 9) else 0
  let F (w:Fin 19→ℝ):ℝ:=∑ e∈g.support,(g.coeff e).re*((∏ i,w i^(e i-k e i))*(w 17+(w 3)^2)^(min (e 1) (e 2))*(w 18+(w 10)^2)^(min (e 8) (e 9)))
  F (fun i=>if i=17∨i=18 then 0 else v i)≤F (fun i=>if i=18 then 0 else v i)

def H4 : Prop :=
  ∀ (v:Fin 19→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→
    (∀ q∈([(1,3),(2,3),(4,6),(5,6),(8,10),(9,10),(11,13),(12,13),(14,16),(15,16)]:List (Fin 19×Fin 19)),(v q.2)^2≤v q.1)→
    (∀ i,i≠0→v i≤((if i=3∨i=10 then (1:ℚ)/2 else 1):ℝ))→
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
  let g:=(P 0).det-(P φ).det
  let k (e:Fin 19→₀ℕ)(i:Fin 19):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=8∨i=9 then min (e 8) (e 9) else 0
  let F (w:Fin 19→ℝ):ℝ:=∑ e∈g.support,(g.coeff e).re*((∏ i,w i^(e i-k e i))*(w 17+(w 3)^2)^(min (e 1) (e 2))*(w 18+(w 10)^2)^(min (e 8) (e 9)))
  F (fun i=>if i=18 then 0 else v i)≤F v

theorem main : H1 → H2 → H3 → H4 → Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2.H1 := by
  intro hnrm hbase hfirst hsecond v φ hn hl hc h0 h1
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
  let g:=(P 0).det-(P φ).det
  have E := hnrm g v h0 h1
  have A := hbase v φ hn hl (by
    intro i hi
    by_cases h : i=3∨i=10 <;> simpa [h] using hc i hi)
  have B := hfirst v φ hn hl (by
    intro i hi
    by_cases h : i=3∨i=10 <;> simpa [h] using hc i hi)
  have C := hsecond v φ hn hl (by
    intro i hi
    by_cases h : i=3∨i=10 <;> simpa [h] using hc i hi)
  have G := (A.trans B).trans C
  have Q : 0≤(MvPolynomial.eval (fun i=>(v i:ℂ)) g).re := by
    rw [E]
    exact G
  have L := literal_gap_eval v φ
  have L' : (MvPolynomial.eval (fun i=>(v i:ℂ)) g).re=_ := L
  rw [L'] at Q
  exact sub_nonneg.mp Q
end Astra2.ExtendedClosedFivePathACompactNormalizedFourPartSplitV4
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1
open MvPolynomial
open scoped BigOperators
def take (e:Fin 19→₀ ℕ)(i:Fin 19):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=8∨i=9 then min (e 8) (e 9) else 0
noncomputable def normWeight (v:Fin 19→ℝ)(e:Fin 19→₀ ℕ):ℝ:=((∏ i,v i^(e i-take e i))*(v 17+(v 3)^2)^(min (e 1) (e 2))*(v 18+(v 10)^2)^(min (e 8) (e 9)))
lemma take_le (e : Fin 19→₀ ℕ)(i:Fin 19):take e i≤e i := by
  fin_cases i <;> simp [take,min_le_left,min_le_right]
lemma normWeight_eq (v:Fin 19→ℝ)(e:Fin 19→₀ ℕ)
    (h0:v 1*v 2=v 17+(v 3)^2) (h1:v 8*v 9=v 18+(v 10)^2) : (∏ i,v i^(e i))=normWeight v e := by
  have P : (∏ i,v i^(e i))=(∏ i,v i^(e i-take e i))*(∏ i,v i^(take e i)) := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [←pow_add,Nat.sub_add_cancel (take_le e i)]
  have Q : (∏ i,v i^(take e i))=(v 1*v 2)^(min (e 1) (e 2))*(v 8*v 9)^(min (e 8) (e 9)) := by
    simp [Fin.prod_univ_succ,take,mul_pow,mul_assoc]
  rw [P,Q,h0,h1,normWeight]
  ring
theorem normalized_eval_eq (p:MvPolynomial (Fin 19) ℂ)(v:Fin 19→ℝ)
    (h0:v 1*v 2=v 17+(v 3)^2) (h1:v 8*v 9=v 18+(v 10)^2) :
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
end Astra2.FivePathAOriginalNormalizedPolynomialV1
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1
open scoped BigOperators
lemma prod_single_power (v:Fin 19→ℝ) (j:Fin 19) :
    (∏ i, v i^(Finsupp.single j (1:ℕ) i))=v j := by
  rw [←Finsupp.prod_fintype (Finsupp.single j (1:ℕ)) (fun i n=>v i^n) (fun _=>pow_zero _)]
  simp

lemma take_add_free (e:Fin 19→₀ ℕ) (j i:Fin 19)
    (h1:j≠1) (h2:j≠2) (h5:j≠8) (h6:j≠9) :
    take (e+Finsupp.single j 1) i=take e i := by
  simp [take,Finsupp.add_apply,Finsupp.single_apply,h1,h2,h5,h6,
    Ne.symm h1,Ne.symm h2,Ne.symm h5,Ne.symm h6]

theorem normWeight_mul_free (v:Fin 19→ℝ) (e:Fin 19→₀ ℕ) (j:Fin 19)
    (h1:j≠1) (h2:j≠2) (h5:j≠8) (h6:j≠9) :
    normWeight v (e+Finsupp.single j 1)=normWeight v e*v j := by
  let f : Fin 19→₀ℕ := e+Finsupp.single j 1
  have A (i:Fin 19) : f i-take f i=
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
theorem normWeight_mul_pair_1_2 (v:Fin 19→ℝ) (e:Fin 19→₀ ℕ) :
    normWeight v (e+Finsupp.single 1 1+Finsupp.single 2 1)=
      normWeight v e*(v 17+(v 3)^2) := by
  let f := e+Finsupp.single 1 (1:ℕ)+Finsupp.single 2 (1:ℕ)
  have A (i:Fin 19) : f i-take f i=e i-take e i := by
    fin_cases i <;> simp [f,take,Finsupp.add_apply,Finsupp.single_apply] <;> omega
  have P : (∏ i,v i^(f i-take f i))=∏ i,v i^(e i-take e i) := by
    simp_rw [A]
  change normWeight v f=_
  unfold normWeight
  rw [P]
  have M : min (f 1) (f 2)=min (e 1) (e 2)+1 := by
    simp [f,Finsupp.add_apply,Finsupp.single_apply] <;> omega
  rw [M,pow_succ]
  have M5 : min (f 8) (f 9)=min (e 8) (e 9) := by
    simp [f,Finsupp.add_apply,Finsupp.single_apply]
  rw [M5]
  ring

/-- Adding the actual pair of physical PSD variables multiplies the normalized
weight by its substituted polynomial, with no PSD equality assumption. -/
theorem normWeight_mul_pair_8_9 (v:Fin 19→ℝ) (e:Fin 19→₀ ℕ) :
    normWeight v (e+Finsupp.single 8 1+Finsupp.single 9 1)=
      normWeight v e*(v 18+(v 10)^2) := by
  let f := e+Finsupp.single 8 (1:ℕ)+Finsupp.single 9 (1:ℕ)
  have A (i:Fin 19) : f i-take f i=e i-take e i := by
    fin_cases i <;> simp [f,take,Finsupp.add_apply,Finsupp.single_apply] <;> omega
  have P : (∏ i,v i^(f i-take f i))=∏ i,v i^(e i-take e i) := by
    simp_rw [A]
  change normWeight v f=_
  unfold normWeight
  rw [P]
  have M : min (f 8) (f 9)=min (e 8) (e 9)+1 := by
    simp [f,Finsupp.add_apply,Finsupp.single_apply] <;> omega
  rw [M,pow_succ]
  have M1 : min (f 1) (f 2)=min (e 1) (e 2) := by
    simp [f,Finsupp.add_apply,Finsupp.single_apply]
  rw [M1]
  ring

end Astra2.FivePathAOriginalNormalizedPolynomialV1
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1
open MvPolynomial
open scoped BigOperators
noncomputable def normLinear (v:Fin 19→ℝ) : MvPolynomial (Fin 19) ℝ →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (normWeight v)).comp (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

lemma normLinear_apply (v:Fin 19→ℝ) (P:MvPolynomial (Fin 19) ℝ) :
    normLinear v P=∑ e∈P.support,P.coeff e*normWeight v e := by
  change Finsupp.linearCombination ℝ (normWeight v) (AddMonoidAlgebra.coeff P)=_
  rw [Finsupp.linearCombination_apply]
  rfl
lemma normLinear_monomial (v:Fin 19→ℝ) (e:Fin 19→₀ℕ) (c:ℝ) :
    normLinear v (monomial e c)=c*normWeight v e := by
  change Finsupp.linearCombination ℝ (normWeight v) (Finsupp.single e c)=_
  rw [Finsupp.linearCombination_single]
  rfl

lemma normLinear_mul_monomial (v:Fin 19→ℝ) (P:MvPolynomial (Fin 19) ℝ)
    (e:Fin 19→₀ℕ) (c a:ℝ) (h:∀ k,normWeight v (k+e)=normWeight v k*a) :
    normLinear v (P*monomial e c)=normLinear v P*c*a := by
  conv_lhs=>rw [P.as_sum]
  simp only [Finset.sum_mul,map_sum,monomial_mul,normLinear_monomial]
  rw [normLinear_apply,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [h]
  ring

theorem normLinear_mul_free (v:Fin 19→ℝ) (P:MvPolynomial (Fin 19) ℝ) (j:Fin 19)
    (h1:j≠1) (h2:j≠2) (h5:j≠8) (h6:j≠9) :
    normLinear v (P*X j)=normLinear v P*v j := by
  unfold X
  have E := normLinear_mul_monomial v P (Finsupp.single j 1) 1 (v j)
    (fun k=>normWeight_mul_free v k j h1 h2 h5 h6)
  simpa only [mul_one] using E

lemma normLinear_mul_pair_1_2 (v:Fin 19→ℝ) (P:MvPolynomial (Fin 19) ℝ):
    normLinear v (P*X 1*X 2)=normLinear v P*(v 17+(v 3)^2) := by
  rw [mul_assoc]
  unfold X
  rw [monomial_mul,mul_one]
  have E := normLinear_mul_monomial v P (Finsupp.single 1 1+Finsupp.single 2 1) 1 (v 17+(v 3)^2)
    (fun k=>by simpa only [add_assoc] using normWeight_mul_pair_1_2 v k)
  simpa only [mul_one] using E

lemma normLinear_mul_pair_8_9 (v:Fin 19→ℝ) (P:MvPolynomial (Fin 19) ℝ):
    normLinear v (P*X 8*X 9)=normLinear v P*(v 18+(v 10)^2) := by
  rw [mul_assoc]
  unfold X
  rw [monomial_mul,mul_one]
  have E := normLinear_mul_monomial v P (Finsupp.single 8 1+Finsupp.single 9 1) 1 (v 18+(v 10)^2)
    (fun k=>by simpa only [add_assoc] using normWeight_mul_pair_8_9 v k)
  simpa only [mul_one] using E

/-- Original two-sector substitution, preserving the normalized linear
functional despite not preserving ordinary evaluation on arbitrary magnitudes. -/
noncomputable def psdSub (i:Fin 19):MvPolynomial (Fin 19) ℝ :=
  if i=17 then X 1*X 2-X 3^2 else if i=18 then X 8*X 9-X 10^2 else X i
noncomputable def psdSpecialize : MvPolynomial (Fin 19) ℝ →+* MvPolynomial (Fin 19) ℝ :=
  MvPolynomial.eval₂Hom C psdSub

lemma normLinear_mul_sub (v:Fin 19→ℝ) (P:MvPolynomial (Fin 19) ℝ) (i:Fin 19) :
    normLinear v (P*psdSub i)=normLinear v (P*X i) := by
  by_cases h15:i=17
  · subst i
    unfold psdSub
    rw [if_pos rfl,mul_sub,map_sub,pow_two,←mul_assoc,←mul_assoc]
    rw [normLinear_mul_pair_1_2,
      normLinear_mul_free v (P*X 3) 3 (by decide) (by decide) (by decide) (by decide),
      normLinear_mul_free v P 3 (by decide) (by decide) (by decide) (by decide),
      normLinear_mul_free v P 17 (by decide) (by decide) (by decide) (by decide)]
    ring
  by_cases h16:i=18
  · subst i
    unfold psdSub
    rw [if_neg h15,if_pos rfl,mul_sub,map_sub,pow_two,←mul_assoc,←mul_assoc]
    rw [normLinear_mul_pair_8_9,
      normLinear_mul_free v (P*X 10) 10 (by decide) (by decide) (by decide) (by decide),
      normLinear_mul_free v P 10 (by decide) (by decide) (by decide) (by decide),
      normLinear_mul_free v P 18 (by decide) (by decide) (by decide) (by decide)]
    ring
  simp [psdSub,h15,h16]

lemma normLinear_pow_sub (v:Fin 19→ℝ) (P:MvPolynomial (Fin 19) ℝ) (i:Fin 19) (n:ℕ) :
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

lemma normLinear_prod_sub (v:Fin 19→ℝ) (S:Finset (Fin 19)) (e:Fin 19→ℕ)
    (P:MvPolynomial (Fin 19) ℝ) :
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

theorem normLinear_psdSpecialize (v:Fin 19→ℝ) (P:MvPolynomial (Fin 19) ℝ) :
    normLinear v (psdSpecialize P)=normLinear v P := by
  conv_lhs=>rw [P.as_sum]
  conv_rhs=>rw [P.as_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro e he
  change normLinear v (MvPolynomial.eval₂ C psdSub (monomial e (P.coeff e)))=_
  rw [MvPolynomial.eval₂_monomial,monomial_eq]
  rw [Finsupp.prod_fintype e (fun i n=>(psdSub i)^n) (fun _=>pow_zero _),
      Finsupp.prod_fintype e (fun i n=>(X i: MvPolynomial (Fin 19) ℝ)^n) (fun _=>pow_zero _)]
  exact normLinear_prod_sub v Finset.univ e (C (P.coeff e))
end Astra2.FivePathAOriginalNormalizedPolynomialV1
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
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1
open Matrix MvPolynomial Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior
open scoped BigOperators
noncomputable def powerFinsupp (t:ExpTerm 19 7):Fin 19→₀ℕ :=
  (Finsupp.equivFunOnFinite : (Fin 19→₀ℕ) ≃ (Fin 19→ℕ)).symm t.power
lemma powerFinsupp_apply (t:ExpTerm 19 7) (i:Fin 19) : powerFinsupp t i=t.power i := rfl
noncomputable def expectedTerm (θ:Fin 7→ℝ)(c:ℚ)(t:ExpTerm 19 7):MvPolynomial (Fin 19) ℝ :=
  monomial (powerFinsupp t) ((c:ℝ)*rgap (expAngle θ t.phase))
lemma expectedTerm_eval (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(c:ℚ)(t:ExpTerm 19 7):
    MvPolynomial.eval v (expectedTerm θ c t)=(c:ℝ)*expTermValue v θ t := by
  rw [expectedTerm,eval_monomial,Finsupp.prod_fintype (powerFinsupp t) (fun i n=>v i^n) (fun _=>pow_zero _)]
  simp only [powerFinsupp_apply,expTermValue,expMono]
  ring
def cleanTerm (t:ExpTerm 19 7):Prop := min (t.power 1) (t.power 2)=0 ∧ min (t.power 8) (t.power 9)=0
instance (t:ExpTerm 19 7):Decidable (cleanTerm t) := by unfold cleanTerm;infer_instance
lemma normWeight_clean (v:Fin 19→ℝ)(t:ExpTerm 19 7)(h:cleanTerm t):
    normWeight v (powerFinsupp t)=expMono v t.power := by
  rcases h with ⟨h0,h1⟩
  have H (i:Fin 19):take (powerFinsupp t) i=0 := by
    simp [take,powerFinsupp_apply,h0,h1]
  unfold normWeight expMono
  simp only [H,Nat.sub_zero,powerFinsupp_apply,h0,h1,pow_zero,mul_one]
lemma normLinear_expectedTerm_of_clean (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(c:ℚ)(t:ExpTerm 19 7)(h:cleanTerm t):
    normLinear v (expectedTerm θ c t)=(c:ℝ)*expTermValue v θ t := by
  rw [expectedTerm,normLinear_monomial,normWeight_clean v t h,expTermValue]
  ring
end Astra2.FivePathAOriginalNormalizedPolynomialV1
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

abbrev PathAPackedTerm := ℕ×ℕ×ℕ
def pathAUnpack (r : PathAPackedTerm) : ExpTerm 19 7 :=
  ⟨fun i=>r.1 / 32^i.val % 32, fun i=>(Int.ofNat (r.2.1 / 3^i.val % 3))-1⟩
def pathALower : List (Fin 19×Fin 19) := [(1,3),(2,3),(4,6),(5,6),(8,10),(9,10),(11,13),(12,13),(14,16),(15,16)]
def pathACap (i : Fin 19) : ℚ := if i=3∨i=10 then 1/2 else 1
def pathAUnbounded : Fin 19 := 0

def pathACone (v : Fin 19→ℝ) (hn : ∀ i,0≤v i)
    (hl : ∀ p∈pathALower,(v p.2)^2≤v p.1)
    (hc : ∀ i,i≠pathAUnbounded→v i≤(pathACap i:ℝ)) : ExpCone 19 :=
  ⟨v,pathALower,pathACap,pathAUnbounded,hn,hl,hc⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathAFirstSlackRemainingPosPage00 : List PathAPackedTerm := [
  (38685626227668133590597642,1120,1),
  (38685626227668167950336012,1120,1),
  (38685626227703317962686476,1120,1),
  (38685626227703352322424846,1120,1),
  (38685626228794033497440264,1174,1),
  (38685626228794033497440266,1174,6),
  (38685626228794033497440268,1039,1),
  (38685626228794033530994698,1174,1),
  (38685626228794033530994700,1174,5),
  (38685626228794033530994702,1174,5),
  (38685626228794033530994704,1174,1),
  (38685626228794067857178634,1174,1),
  (38685626228794067857178636,1174,5),
  (38685626228794067857178638,1039,1),
  (38685626228794067890733068,1174,1),
  (38685626228794067890733070,1174,4),
  (38685626228794067890733072,1174,3),
  (38685626263696930609561612,1120,1),
  (38685626263732114981650446,1120,1),
  (38685626264822830516404234,1174,1),
  (38685626264822830516404236,1174,5),
  (38685626264822830516404238,1039,1),
  (38685626264822830516404238,1174,5),
  (38685626264822830549958668,1174,1),
  (38685626264822830549958670,1174,4),
  (38685626264822830549958672,1174,3),
  (38685627380589638197444620,1120,1),
  (38685627380589672557182990,1120,1),
  (38685627380624822569533454,1120,1),
  (38685627380624856929271824,1120,1),
  (38685627381715538104287242,1174,1),
  (38685627381715538104287244,1174,5),
  (38685627381715538104287246,1039,1)]
def pathAFirstSlackRemainingPosPage01 : List PathAPackedTerm := [
  (38685627381715538104287246,1174,4),
  (38685627381715538137841676,1174,1),
  (38685627381715538137841678,1174,4),
  (38685627381715538137841680,1174,2),
  (38685627381715572464025612,1174,1),
  (38685627381715572464025614,1174,4),
  (38685627381715572464025616,1039,1),
  (38685627381715572464025616,1174,2),
  (38685627381715572497580046,1174,1),
  (38685627381715572497580048,1174,3),
  (38685627381715572497580050,1174,1),
  (38685627416618435216408590,1120,1),
  (38685627416653619588497424,1120,1),
  (38685627417744335123251212,1174,1),
  (38685627417744335123251214,1174,4),
  (38685627417744335123251216,1039,1),
  (38685627417744335123251216,1174,2),
  (38685627417744335156805646,1174,1),
  (38685627417744335156805648,1174,3),
  (38685627417744335156805650,1174,1),
  (38685663121156281009700873,1336,1),
  (38685663121156281009700875,1336,5),
  (38685663121156281009700877,1336,6),
  (38685663121156281009700879,1336,1),
  (38685663121156281043255307,1336,1),
  (38685663121156281043255309,1336,3),
  (38685663121156281043255311,1336,2),
  (38685663121157380521328651,1336,1),
  (38685663121157380521328653,1336,3),
  (38685663121157380521328655,1336,2),
  (38685663121157380554883085,1336,1),
  (38685663121157380554883087,1336,2),
  (38685663121157380554883089,1336,1)]
def pathAFirstSlackRemainingPosPage02 : List PathAPackedTerm := [
  (38685663121191465381789707,1336,1),
  (38685663121191465381789709,1336,4),
  (38685663121191465381789711,1336,3),
  (38685663121191465381789711,1363,1),
  (38685663121191465415344141,1336,1),
  (38685663121191465415344143,1336,2),
  (38685663121191465415344145,1336,1),
  (38685663122282180916543501,931,1),
  (38685663122282180916543501,1417,1),
  (38685663122282180916543503,931,2),
  (38685663122282180916543503,1282,1),
  (38685663122282180916543503,1417,2),
  (38685663122282180950097935,931,1),
  (38685663122282180950097935,1417,1),
  (38685663122282180950097937,931,1),
  (38685663122282180950097937,1417,1),
  (38685700014679612800892944,1120,1),
  (38685700015770328335646732,1174,1),
  (38685700015770328335646734,1174,4),
  (38685700015770328335646736,1039,1),
  (38685700015770328335646736,1174,2),
  (38685700015770328369201166,1174,1),
  (38685700015770328369201168,1174,3),
  (38685700015770328369201170,1174,1),
  (38686806819288851001901068,1120,1),
  (38686806819288885361639438,1120,1),
  (38686806855317648020865038,1120,1),
  (38686807972210355608748046,1120,1),
  (38686807972210389968486416,1120,1),
  (38686808008239152627712016,1120,1),
  (38686843712776998421004299,1336,1),
  (38686843712776998421004301,1336,4),
  (38686843712776998421004303,1336,3)]
def pathAFirstSlackRemainingPosPage03 : List PathAPackedTerm := [
  (38686843712776998454558733,1336,1),
  (38686843712776998454558735,1336,2),
  (38686843712776998454558737,1336,1),
  (38686843712778097932632077,1336,1),
  (38686843712778097932632079,1336,2),
  (38686843712778097966186511,1336,1),
  (38686843712778097966186513,1336,1),
  (38686880606265145840107536,1120,1),
  (38723405159531090752307212,1120,1),
  (38723405159531125112045582,1120,1),
  (38723405159566275124396046,1120,1),
  (38723405159566309484134416,1120,1),
  (38723405160656990659149834,1174,1),
  (38723405160656990659149836,1174,5),
  (38723405160656990659149838,1039,1),
  (38723405160656990659149838,1174,4),
  (38723405160656990692704268,1174,1),
  (38723405160656990692704270,1174,4),
  (38723405160656990692704272,1174,2),
  (38723405160657025018888204,1174,1),
  (38723405160657025018888206,1174,4),
  (38723405160657025018888208,1039,1),
  (38723405160657025052442638,1174,1),
  (38723405160657025052442640,1174,3),
  (38723405160657025052442642,1174,1),
  (38723405195559887771271182,1120,1),
  (38723405195595072143360016,1120,1),
  (38723405196685787678113804,1174,1),
  (38723405196685787678113806,1174,4),
  (38723405196685787678113808,1039,1),
  (38723405196685787711668238,1174,1),
  (38723405196685787711668240,1174,3),
  (38723405196685787711668242,1174,1)]
def pathAFirstSlackRemainingPosPage04 : List PathAPackedTerm := [
  (38724585751151808163610638,1120,1),
  (38724585751151842523349008,1120,1),
  (38724585787180605182574608,1120,1),
  (39894552047282762765303817,1822,1),
  (39894552047282762765303819,1822,5),
  (39894552047282762765303821,1822,5),
  (39894552047282762798858251,1822,1),
  (39894552047282762798858253,1822,3),
  (39894552047282762798858255,1822,1),
  (39894552047282797125042187,1822,1),
  (39894552047282797125042189,1822,4),
  (39894552047282797125042191,1822,2),
  (39894552047282797158596621,1822,1),
  (39894552047282797158596623,1822,2),
  (39894552047283862276931595,1822,1),
  (39894552047283862276931597,1822,4),
  (39894552047283862276931599,1822,2),
  (39894552047283862310486029,1822,1),
  (39894552047283862310486031,1822,3),
  (39894552047283862310486033,1822,1),
  (39894552047283896636669965,1822,1),
  (39894552047283896636669967,1822,3),
  (39894552047283896670224399,1822,1),
  (39894552047283896670224401,1822,2),
  (39894552048408662672146443,1903,1),
  (39894552048408662672146445,1903,4),
  (39894552048408662672146447,1903,2),
  (39894552048408662705700877,1903,1),
  (39894552048408662705700879,1903,3),
  (39894552048408662705700881,1903,1),
  (39894552048408697031884813,1903,1),
  (39894552048408697031884815,1903,3),
  (39894552048408697065439247,1903,1)]
def pathAFirstSlackRemainingPosPage05 : List PathAPackedTerm := [
  (39894552048408697065439249,1903,2),
  (39894552083311559784267787,1822,1),
  (39894552083311559784267791,1822,2),
  (39894552083311559817822221,1822,1),
  (39894552083311559817822223,1822,2),
  (39894552083312659295895565,1822,1),
  (39894552083312659295895567,1822,3),
  (39894552083312659329449999,1822,1),
  (39894552083312659329450001,1822,2),
  (39894552084437459691110413,1903,1),
  (39894552084437459691110415,1903,3),
  (39894552084437459724664847,1903,1),
  (39894552084437459724664849,1903,2),
  (39894588940770910184407052,607,1),
  (39894588940770910184407056,607,1),
  (39894588940770910217961486,607,1),
  (39894588940770910217961488,607,1),
  (39894588940772009696034830,607,1),
  (39894588940772009696034832,607,2),
  (39894588940772009729589264,607,1),
  (39894588940772009729589266,607,1),
  (39894588941896810091249678,553,1),
  (39894588941896810091249678,1660,1),
  (39894588941896810091249680,553,1),
  (39894588941896810091249680,1660,2),
  (39894588941896810124804112,1660,1),
  (39894588941896810124804114,1660,1),
  (41103477866897426299748368,1120,1),
  (41103477902926188958973968,1120,1),
  (1276625702406536555908825101,1336,1),
  (1276625702406536555908825103,1336,2),
  (1276625702406536555942379535,1336,1),
  (1276625702406536555942379537,1336,1)]
def pathAFirstSlackRemainingPos : List PathAPackedTerm :=
  pathAFirstSlackRemainingPosPage00++pathAFirstSlackRemainingPosPage01++pathAFirstSlackRemainingPosPage02++pathAFirstSlackRemainingPosPage03++pathAFirstSlackRemainingPosPage04++pathAFirstSlackRemainingPosPage05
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
def pathAFirstSlackPureOriginal : PureRadixMatrix 12 := fun i j=>match i.val,j.val with
  | 0,0=>[⟨0,1108378657,1,0⟩]
  | 0,1=>[⟨1,1108378657,0,1⟩]
  | 0,3=>[⟨1,1108378657,0,1⟩]
  | 0,8=>[⟨1,1108378657,0,1⟩]
  | 1,0=>[⟨1,1108378657,0,1⟩]
  | 1,1=>[⟨0,1108378657,1,0⟩]
  | 1,5=>[⟨1,1108378657,0,1⟩]
  | 1,6=>[⟨1,1108378657,0,1⟩]
  | 2,2=>[⟨0,1108378657,1,0⟩]
  | 2,3=>[⟨1,1108378657,0,1⟩]
  | 2,4=>[⟨1,1108378657,0,1⟩]
  | 2,11=>[⟨1,1108378657,0,1⟩]
  | 3,0=>[⟨1,1108378657,0,1⟩]
  | 3,2=>[⟨1,1108378657,0,1⟩]
  | 3,3=>[⟨0,1108378657,1,0⟩]
  | 3,9=>[⟨1,1108378657,0,1⟩]
  | 4,2=>[⟨1,1108378657,0,1⟩]
  | 4,4=>[⟨0,1108378657,1,0⟩]
  | 4,7=>[⟨1,1108378657,0,1⟩]
  | 4,10=>[⟨1,1108378657,0,1⟩]
  | 5,1=>[⟨1,1108378657,0,1⟩]
  | 5,5=>[⟨0,1108378657,1,0⟩,
  ⟨34,1108378657,1,0⟩,
  ⟨1048578,1108378657,1,0⟩]
  | 5,6=>[⟨32770,1108378658,(-1),0⟩]
  | 5,8=>[⟨1073741826,1108378689,0,(-1)⟩]
  | 6,1=>[⟨1,1108378657,0,1⟩]
  | 6,5=>[⟨32770,1108378656,(-1),0⟩]
  | 6,6=>[⟨0,1108378657,1,0⟩,
  ⟨1026,1108378657,1,0⟩,
  ⟨34359738370,1108378657,1,0⟩]
  | 6,9=>[⟨34359738370,1108379681,1,0⟩]
  | 7,4=>[⟨1,1108378657,0,1⟩]
  | 7,7=>[⟨0,1108378657,1,0⟩,
  ⟨1099511627778,1108378657,1,0⟩]
  | 7,8=>[⟨1,1108411425,0,1⟩]
  | 7,10=>[⟨1125899906842626,1109427233,(-1),0⟩]
  | 8,0=>[⟨1,1108378657,0,1⟩]
  | 8,5=>[⟨1073741826,1108378625,0,(-1)⟩]
  | 8,7=>[⟨1,1108345889,0,1⟩]
  | 8,8=>[⟨0,1108378657,1,0⟩,
  ⟨33554434,1108378657,1,0⟩]
  | 9,3=>[⟨1,1108378657,0,1⟩]
  | 9,6=>[⟨34359738370,1108377633,1,0⟩]
  | 9,9=>[⟨0,1108378657,1,0⟩,
  ⟨34359738370,1108378657,1,0⟩,
  ⟨36028797018963970,1108378657,1,0⟩]
  | 9,11=>[⟨36893488147419103234,1141933089,0,(-1)⟩]
  | 10,4=>[⟨1,1108378657,0,1⟩]
  | 10,7=>[⟨1125899906842626,1107330081,(-1),0⟩]
  | 10,10=>[⟨0,1108378657,1,0⟩,
  ⟨35184372088834,1108378657,1,0⟩,
  ⟨1180591620717411303426,1108378657,1,0⟩]
  | 10,11=>[⟨1208925819614629174706178,2182120481,0,(-1)⟩]
  | 11,2=>[⟨1,1108378657,0,1⟩]
  | 11,9=>[⟨36893488147419103234,1074824225,0,(-1)⟩]
  | 11,10=>[⟨1208925819614629174706178,34636833,0,(-1)⟩]
  | 11,11=>[⟨0,1108378657,1,0⟩,
  ⟨1152921504606846978,1108378657,1,0⟩,
  ⟨37778931862957161709570,1108378657,1,0⟩]
  | _,_=>[]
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
def pathAFirstSlackPureMemoNode00 : PureFullMemoNode := ⟨[2, 4, 7, 10, 11],[2, 3, 4, 7, 10],[⟨1208925820740529081548807,4467102885,(-1),0⟩,
  ⟨1208925819614629174706181,4468151461,(-1),0⟩,
  ⟨1208925819615728686333959,4468151461,(-1),0⟩,
  ⟨1125899906842630,5540844709,(-1),0⟩,
  ⟨2,5541893285,(-1),0⟩,
  ⟨4,5541893285,(-2),0⟩,
  ⟨1099511627780,5541893285,(-1),0⟩,
  ⟨1099511627782,5541893285,(-1),0⟩,
  ⟨35184372088836,5541893285,(-1),0⟩,
  ⟨35184372088838,5541893285,(-1),0⟩,
  ⟨36283883716614,5541893285,(-1),0⟩,
  ⟨2251799813685254,5541893285,1,0⟩,
  ⟨1180591620717411303428,5541893285,(-1),0⟩,
  ⟨1180591620717411303430,5541893285,(-1),0⟩,
  ⟨1180591621816922931206,5541893285,(-1),0⟩,
  ⟨1125899906842630,5542941861,(-1),0⟩],[0, 0, 0, 0, 0],true⟩
def pathAFirstSlackPureMemoNode01 : PureFullMemoNode := ⟨[2, 4, 7, 10, 11],[2, 4, 7, 9, 10],[⟨36894614047325945862,5507290277,0,1⟩,
  ⟨36893488147419103234,5508338853,0,1⟩,
  ⟨36893488147419103236,5508338853,0,3⟩,
  ⟨36893489246930731012,5508338853,0,1⟩,
  ⟨36893489246930731014,5508338853,0,2⟩,
  ⟨36893523331791192068,5508338853,0,1⟩,
  ⟨36893523331791192070,5508338853,0,2⟩,
  ⟨36893524431302819846,5508338853,0,1⟩,
  ⟨36893524431302819848,5508338853,0,1⟩,
  ⟨36895739947232788486,5508338853,0,(-1)⟩,
  ⟨36895739947232788488,5508338853,0,(-1)⟩,
  ⟨1217485108864830406660,5508338853,0,1⟩,
  ⟨1217485108864830406662,5508338853,0,2⟩,
  ⟨1217485109964342034438,5508338853,0,1⟩,
  ⟨1217485109964342034440,5508338853,0,1⟩,
  ⟨36894614047325945862,5509387429,0,1⟩],[0, 0, 0, 0, 0],true⟩
def pathAFirstSlackPureMemoNode02 : PureFullMemoNode := ⟨[2, 4, 7, 10, 11],[2, 4, 7, 10, 11],[⟨1208925820740529081548807,4467102885,1,0⟩,
  ⟨1208925819614629174706181,4468151461,1,0⟩,
  ⟨1208925819615728686333959,4468151461,1,0⟩,
  ⟨1125899906842628,5540844709,1,0⟩,
  ⟨1125899906842630,5540844709,1,0⟩,
  ⟨1154047404513689606,5540844709,1,0⟩,
  ⟨37778932988857068552198,5540844709,1,0⟩,
  ⟨0,5541893285,1,0⟩,
  ⟨2,5541893285,4,0⟩,
  ⟨4,5541893285,2,0⟩,
  ⟨1099511627778,5541893285,1,0⟩,
  ⟨1099511627780,5541893285,3,0⟩,
  ⟨1099511627782,5541893285,1,0⟩,
  ⟨35184372088834,5541893285,1,0⟩,
  ⟨35184372088836,5541893285,3,0⟩,
  ⟨35184372088838,5541893285,1,0⟩,
  ⟨36283883716612,5541893285,1,0⟩,
  ⟨36283883716614,5541893285,2,0⟩,
  ⟨2251799813685252,5541893285,(-1),0⟩,
  ⟨2251799813685254,5541893285,(-2),0⟩,
  ⟨1152921504606846978,5541893285,1,0⟩,
  ⟨1152921504606846980,5541893285,3,0⟩,
  ⟨1152922604118474756,5541893285,1,0⟩,
  ⟨1152922604118474758,5541893285,2,0⟩,
  ⟨1152956688978935812,5541893285,1,0⟩,
  ⟨1152956688978935814,5541893285,2,0⟩,
  ⟨1152957788490563590,5541893285,1,0⟩,
  ⟨1152957788490563592,5541893285,1,0⟩,
  ⟨1155173304420532230,5541893285,(-1),0⟩,
  ⟨1155173304420532232,5541893285,(-1),0⟩,
  ⟨1180591620717411303426,5541893285,1,0⟩,
  ⟨1180591620717411303428,5541893285,3,0⟩,
  ⟨1180591620717411303430,5541893285,1,0⟩,
  ⟨1180591621816922931204,5541893285,1,0⟩,
  ⟨1180591621816922931206,5541893285,2,0⟩,
  ⟨1181744542222018150404,5541893285,1,0⟩,
  ⟨1181744542222018150406,5541893285,2,0⟩,
  ⟨1181744543321529778182,5541893285,1,0⟩,
  ⟨1181744543321529778184,5541893285,1,0⟩,
  ⟨37778931862957161709570,5541893285,1,0⟩,
  ⟨37778931862957161709572,5541893285,3,0⟩,
  ⟨37778931864056673337348,5541893285,1,0⟩,
  ⟨37778931864056673337350,5541893285,2,0⟩,
  ⟨37778931898141533798404,5541893285,1,0⟩,
  ⟨37778931898141533798406,5541893285,2,0⟩,
  ⟨37778931899241045426182,5541893285,1,0⟩,
  ⟨37778931899241045426184,5541893285,1,0⟩,
  ⟨37778934114756975394822,5541893285,(-1),0⟩,
  ⟨37778934114756975394824,5541893285,(-1),0⟩,
  ⟨38959523483674573012996,5541893285,1,0⟩,
  ⟨38959523483674573012998,5541893285,2,0⟩,
  ⟨38959523484774084640774,5541893285,1,0⟩,
  ⟨38959523484774084640776,5541893285,1,0⟩,
  ⟨2417851639229258349412356,5541893285,1,0⟩,
  ⟨2417851639229258349412358,5541893285,2,0⟩,
  ⟨2417851639230357861040134,5541893285,1,0⟩,
  ⟨2417851639230357861040136,5541893285,1,0⟩,
  ⟨1125899906842628,5542941861,1,0⟩,
  ⟨1125899906842630,5542941861,1,0⟩,
  ⟨1154047404513689606,5542941861,1,0⟩,
  ⟨37778932988857068552198,5542941861,1,0⟩,
  ⟨1208925819614629174706181,6615635109,1,0⟩,
  ⟨1208925819615728686333959,6615635109,1,0⟩,
  ⟨1208925820740529081548807,6616683685,1,0⟩],[0, 0, 0, 0, 0],true⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathAFirstSlackPureMemoNode03 : PureFullMemoNode := ⟨[2, 4, 7, 10, 11],[2, 4, 8, 10, 11],[⟨1208925819614629174706182,4468184229,0,1⟩,
  ⟨1,5541926053,0,1⟩,
  ⟨3,5541926053,0,3⟩,
  ⟨5,5541926053,0,1⟩,
  ⟨35184372088835,5541926053,0,1⟩,
  ⟨35184372088837,5541926053,0,2⟩,
  ⟨1152921504606846979,5541926053,0,1⟩,
  ⟨1152921504606846981,5541926053,0,2⟩,
  ⟨1152956688978935813,5541926053,0,1⟩,
  ⟨1152956688978935815,5541926053,0,1⟩,
  ⟨1180591620717411303427,5541926053,0,1⟩,
  ⟨1180591620717411303429,5541926053,0,2⟩,
  ⟨1181744542222018150405,5541926053,0,1⟩,
  ⟨1181744542222018150407,5541926053,0,1⟩,
  ⟨37778931862957161709571,5541926053,0,1⟩,
  ⟨37778931862957161709573,5541926053,0,2⟩,
  ⟨37778931898141533798405,5541926053,0,1⟩,
  ⟨37778931898141533798407,5541926053,0,1⟩,
  ⟨38959523483674573012997,5541926053,0,1⟩,
  ⟨38959523483674573012999,5541926053,0,1⟩,
  ⟨2417851639229258349412357,5541926053,0,1⟩,
  ⟨2417851639229258349412359,5541926053,0,1⟩,
  ⟨1208925819614629174706182,6615667877,0,1⟩],[0, 0, 0, 0, 0],true⟩
def pathAFirstSlackPureMemoNode04 : PureFullMemoNode := ⟨[4, 7, 9, 10, 11],[3, 4, 7, 9, 10],[⟨36894614047325945863,5507290277,(-1),0⟩,
  ⟨36893488147419103235,5508338853,(-1),0⟩,
  ⟨36893488147419103237,5508338853,(-2),0⟩,
  ⟨36893489246930731013,5508338853,(-1),0⟩,
  ⟨36893489246930731015,5508338853,(-1),0⟩,
  ⟨36893523331791192069,5508338853,(-1),0⟩,
  ⟨36893523331791192071,5508338853,(-1),0⟩,
  ⟨36893524431302819847,5508338853,(-1),0⟩,
  ⟨36895739947232788487,5508338853,1,0⟩,
  ⟨1217485108864830406661,5508338853,(-1),0⟩,
  ⟨1217485108864830406663,5508338853,(-1),0⟩,
  ⟨1217485109964342034439,5508338853,(-1),0⟩,
  ⟨36894614047325945863,5509387429,(-1),0⟩],[0, 0, 0, 0, 0],true⟩
def pathAFirstSlackPureMemoNode05 : PureFullMemoNode := ⟨[4, 7, 9, 10, 11],[3, 7, 9, 10, 11],[⟨1208962713102776593809414,6582080677,(-1),0⟩,
  ⟨1208962713103876105437192,6582080677,(-1),0⟩,
  ⟨1208962714228676500652040,6583129253,(-1),0⟩],[0, 0, 0, 0, 0],true⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathAFirstSlackPureMemoNode06 : PureFullMemoNode := ⟨[4, 7, 9, 10, 11],[4, 7, 9, 10, 11],[⟨1125899906842628,5540844709,1,0⟩,
  ⟨1125934266580998,5540844709,1,0⟩,
  ⟨37154696925806598,5540844709,1,0⟩,
  ⟨1154047404513689606,5540844709,1,0⟩,
  ⟨1154047438873427976,5540844709,1,0⟩,
  ⟨1190076201532653576,5540844709,1,0⟩,
  ⟨73788102194745049096,5540844709,1,0⟩,
  ⟨37778932988857068552198,5540844709,1,0⟩,
  ⟨37778932988891428290568,5540844709,1,0⟩,
  ⟨37778969017654087516168,5540844709,1,0⟩,
  ⟨0,5541893285,1,0⟩,
  ⟨2,5541893285,2,0⟩,
  ⟨34359738370,5541893285,1,0⟩,
  ⟨34359738372,5541893285,2,0⟩,
  ⟨1099511627778,5541893285,1,0⟩,
  ⟨1099511627780,5541893285,1,0⟩,
  ⟨1133871366148,5541893285,1,0⟩,
  ⟨1133871366150,5541893285,1,0⟩,
  ⟨35184372088834,5541893285,1,0⟩,
  ⟨35184372088836,5541893285,1,0⟩,
  ⟨35218731827204,5541893285,1,0⟩,
  ⟨35218731827206,5541893285,1,0⟩,
  ⟨36283883716612,5541893285,1,0⟩,
  ⟨36318243454982,5541893285,1,0⟩,
  ⟨2251799813685252,5541893285,(-1),0⟩,
  ⟨2251834173423622,5541893285,(-1),0⟩,
  ⟨36028797018963970,5541893285,1,0⟩,
  ⟨36028797018963972,5541893285,2,0⟩,
  ⟨36029896530591748,5541893285,1,0⟩,
  ⟨36029896530591750,5541893285,1,0⟩,
  ⟨36063981391052804,5541893285,1,0⟩,
  ⟨36063981391052806,5541893285,1,0⟩,
  ⟨36065080902680582,5541893285,1,0⟩,
  ⟨38280596832649222,5541893285,(-1),0⟩,
  ⟨1152921504606846978,5541893285,1,0⟩,
  ⟨1152921504606846980,5541893285,2,0⟩,
  ⟨1152921538966585348,5541893285,1,0⟩,
  ⟨1152921538966585350,5541893285,2,0⟩,
  ⟨1152922604118474756,5541893285,1,0⟩,
  ⟨1152922604118474758,5541893285,1,0⟩,
  ⟨1152922638478213126,5541893285,1,0⟩,
  ⟨1152922638478213128,5541893285,1,0⟩,
  ⟨1152956688978935812,5541893285,1,0⟩,
  ⟨1152956688978935814,5541893285,1,0⟩,
  ⟨1152956723338674182,5541893285,1,0⟩,
  ⟨1152956723338674184,5541893285,1,0⟩,
  ⟨1152957788490563590,5541893285,1,0⟩,
  ⟨1152957822850301960,5541893285,1,0⟩,
  ⟨1155173304420532230,5541893285,(-1),0⟩,
  ⟨1155173338780270600,5541893285,(-1),0⟩,
  ⟨1188950301625810948,5541893285,1,0⟩,
  ⟨1188950301625810950,5541893285,2,0⟩,
  ⟨1188951401137438726,5541893285,1,0⟩,
  ⟨1188951401137438728,5541893285,1,0⟩,
  ⟨1188985485997899782,5541893285,1,0⟩,
  ⟨1188985485997899784,5541893285,1,0⟩,
  ⟨1188986585509527560,5541893285,1,0⟩,
  ⟨1191202101439496200,5541893285,(-1),0⟩,
  ⟨73786976294838206468,5541893285,1,0⟩,
  ⟨73786976294838206470,5541893285,2,0⟩,
  ⟨73786977394349834246,5541893285,1,0⟩,
  ⟨73786977394349834248,5541893285,1,0⟩,
  ⟨73787011479210295302,5541893285,1,0⟩,
  ⟨73787011479210295304,5541893285,1,0⟩,
  ⟨73787012578721923080,5541893285,1,0⟩,
  ⟨73789228094651891720,5541893285,(-1),0⟩,
  ⟨1180591620717411303426,5541893285,1,0⟩,
  ⟨1180591620717411303428,5541893285,1,0⟩,
  ⟨1180591620751771041796,5541893285,1,0⟩,
  ⟨1180591620751771041798,5541893285,1,0⟩,
  ⟨1180591621816922931204,5541893285,1,0⟩,
  ⟨1180591621851282669574,5541893285,1,0⟩,
  ⟨1180627649514430267396,5541893285,1,0⟩,
  ⟨1180627649514430267398,5541893285,1,0⟩,
  ⟨1180627650613941895174,5541893285,1,0⟩,
  ⟨1181744542222018150404,5541893285,1,0⟩,
  ⟨1181744542222018150406,5541893285,1,0⟩,
  ⟨1181744542256377888774,5541893285,1,0⟩,
  ⟨1181744542256377888776,5541893285,1,0⟩,
  ⟨1181744543321529778182,5541893285,1,0⟩,
  ⟨1181744543355889516552,5541893285,1,0⟩,
  ⟨1181780571019037114374,5541893285,1,0⟩,
  ⟨1181780571019037114376,5541893285,1,0⟩,
  ⟨1181780572118548742152,5541893285,1,0⟩,
  ⟨1254378597012249509894,5541893285,1,0⟩,
  ⟨1254378597012249509896,5541893285,1,0⟩,
  ⟨1254378598111761137672,5541893285,1,0⟩,
  ⟨37778931862957161709570,5541893285,1,0⟩,
  ⟨37778931862957161709572,5541893285,2,0⟩,
  ⟨37778931862991521447940,5541893285,1,0⟩,
  ⟨37778931862991521447942,5541893285,2,0⟩,
  ⟨37778931864056673337348,5541893285,1,0⟩,
  ⟨37778931864056673337350,5541893285,1,0⟩,
  ⟨37778931864091033075718,5541893285,1,0⟩,
  ⟨37778931864091033075720,5541893285,1,0⟩,
  ⟨37778931898141533798404,5541893285,1,0⟩,
  ⟨37778931898141533798406,5541893285,1,0⟩,
  ⟨37778931898175893536774,5541893285,1,0⟩,
  ⟨37778931898175893536776,5541893285,1,0⟩,
  ⟨37778931899241045426182,5541893285,1,0⟩,
  ⟨37778931899275405164552,5541893285,1,0⟩,
  ⟨37778934114756975394822,5541893285,(-1),0⟩,
  ⟨37778934114791335133192,5541893285,(-1),0⟩,
  ⟨37778967891754180673540,5541893285,1,0⟩,
  ⟨37778967891754180673542,5541893285,2,0⟩,
  ⟨37778967892853692301318,5541893285,1,0⟩,
  ⟨37778967892853692301320,5541893285,1,0⟩,
  ⟨37778967926938552762374,5541893285,1,0⟩,
  ⟨37778967926938552762376,5541893285,1,0⟩,
  ⟨37778967928038064390152,5541893285,1,0⟩,
  ⟨37778970143553994358792,5541893285,(-1),0⟩,
  ⟨38959523483674573012996,5541893285,1,0⟩,
  ⟨38959523483674573012998,5541893285,1,0⟩,
  ⟨38959523483708932751366,5541893285,1,0⟩,
  ⟨38959523483708932751368,5541893285,1,0⟩,
  ⟨38959523484774084640774,5541893285,1,0⟩,
  ⟨38959523484808444379144,5541893285,1,0⟩,
  ⟨38959559512471591976966,5541893285,1,0⟩,
  ⟨38959559512471591976968,5541893285,1,0⟩,
  ⟨38959559513571103604744,5541893285,1,0⟩,
  ⟨2417851639229258349412356,5541893285,1,0⟩,
  ⟨2417851639229258349412358,5541893285,1,0⟩,
  ⟨2417851639229292709150726,5541893285,1,0⟩,
  ⟨2417851639229292709150728,5541893285,1,0⟩,
  ⟨2417851639230357861040134,5541893285,1,0⟩,
  ⟨2417851639230392220778504,5541893285,1,0⟩,
  ⟨2417851675258055368376326,5541893285,1,0⟩,
  ⟨2417851675258055368376328,5541893285,1,0⟩,
  ⟨2417851675259154880004104,5541893285,1,0⟩,
  ⟨1125899906842628,5542941861,1,0⟩,
  ⟨1125934266580998,5542941861,1,0⟩,
  ⟨37154696925806598,5542941861,1,0⟩,
  ⟨1154047404513689606,5542941861,1,0⟩,
  ⟨1154047438873427976,5542941861,1,0⟩,
  ⟨1190076201532653576,5542941861,1,0⟩,
  ⟨73788102194745049096,5542941861,1,0⟩,
  ⟨37778932988857068552198,5542941861,1,0⟩,
  ⟨37778932988891428290568,5542941861,1,0⟩,
  ⟨37778969017654087516168,5542941861,1,0⟩],[0, 0, 0, 0, 0],true⟩
def pathAFirstSlackPureMemoNode07 : PureFullMemoNode := ⟨[2, 4, 7, 8, 10, 11],[0, 4, 7, 8, 10, 11],[⟨1208925820740529081548807,5575514310,1,0⟩,
  ⟨1208925819614629174706183,5576562886,(-1),0⟩,
  ⟨1125899906842630,6649256134,(-1),0⟩,
  ⟨1154047404513689608,6649256134,(-1),0⟩,
  ⟨37778932988857068552200,6649256134,(-1),0⟩,
  ⟨4,6650304710,(-1),0⟩,
  ⟨35184372088838,6650304710,(-1),0⟩,
  ⟨1152921504606846982,6650304710,(-1),0⟩,
  ⟨1152956688978935816,6650304710,(-1),0⟩,
  ⟨1180591620717411303430,6650304710,(-1),0⟩,
  ⟨1181744542222018150408,6650304710,(-1),0⟩,
  ⟨37778931862957161709574,6650304710,(-1),0⟩,
  ⟨37778931898141533798408,6650304710,(-1),0⟩,
  ⟨38959523483674573013000,6650304710,(-1),0⟩,
  ⟨2417851639229258349412360,6650304710,(-1),0⟩],[0, 0, 0, 0, 0, 0],true⟩
def pathAFirstSlackPureMemoNode08 : PureFullMemoNode := ⟨[2, 4, 7, 8, 10, 11],[2, 4, 7, 8, 10, 11],[⟨1208925820740529081548807,5575481542,1,0⟩,
  ⟨1208925820740529115103241,5575481542,1,0⟩,
  ⟨1208925819614629174706181,5576530118,1,0⟩,
  ⟨1208925819614629174706183,5576530118,1,0⟩,
  ⟨1208925819614629208260615,5576530118,1,0⟩,
  ⟨1208925819615728686333959,5576530118,1,0⟩,
  ⟨1208925819615728719888393,5576530118,1,0⟩,
  ⟨1125899906842628,6649223366,1,0⟩,
  ⟨1125899906842630,6649223366,1,0⟩,
  ⟨1125899940397062,6649223366,1,0⟩,
  ⟨1125899940397064,6649223366,1,0⟩,
  ⟨1154047404513689606,6649223366,1,0⟩,
  ⟨1154047404547244040,6649223366,1,0⟩,
  ⟨37778932988857068552198,6649223366,1,0⟩,
  ⟨37778932988857102106632,6649223366,1,0⟩,
  ⟨0,6650271942,1,0⟩,
  ⟨2,6650271942,5,0⟩,
  ⟨4,6650271942,5,0⟩,
  ⟨6,6650271942,1,0⟩,
  ⟨33554434,6650271942,1,0⟩,
  ⟨33554436,6650271942,4,0⟩,
  ⟨33554438,6650271942,2,0⟩,
  ⟨1099511627778,6650271942,1,0⟩,
  ⟨1099511627780,6650271942,3,0⟩,
  ⟨1099511627782,6650271942,1,0⟩,
  ⟨1099545182212,6650271942,1,0⟩,
  ⟨1099545182214,6650271942,3,0⟩,
  ⟨1099545182216,6650271942,1,0⟩,
  ⟨35184372088834,6650271942,1,0⟩,
  ⟨35184372088836,6650271942,4,0⟩,
  ⟨35184372088838,6650271942,3,0⟩,
  ⟨35184405643268,6650271942,1,0⟩,
  ⟨35184405643270,6650271942,3,0⟩,
  ⟨35184405643272,6650271942,1,0⟩,
  ⟨36283883716612,6650271942,1,0⟩,
  ⟨36283883716614,6650271942,2,0⟩,
  ⟨36283917271046,6650271942,1,0⟩,
  ⟨36283917271048,6650271942,2,0⟩,
  ⟨2251799813685252,6650271942,(-1),0⟩,
  ⟨2251799813685254,6650271942,(-2),0⟩,
  ⟨2251799847239686,6650271942,(-1),0⟩,
  ⟨2251799847239688,6650271942,(-2),0⟩,
  ⟨1152921504606846978,6650271942,1,0⟩,
  ⟨1152921504606846980,6650271942,4,0⟩,
  ⟨1152921504606846982,6650271942,2,0⟩,
  ⟨1152921504640401412,6650271942,1,0⟩,
  ⟨1152921504640401414,6650271942,3,0⟩,
  ⟨1152922604118474756,6650271942,1,0⟩,
  ⟨1152922604118474758,6650271942,2,0⟩,
  ⟨1152922604152029190,6650271942,1,0⟩,
  ⟨1152922604152029192,6650271942,2,0⟩,
  ⟨1152956688978935812,6650271942,1,0⟩,
  ⟨1152956688978935814,6650271942,3,0⟩,
  ⟨1152956688978935816,6650271942,1,0⟩,
  ⟨1152956689012490246,6650271942,1,0⟩,
  ⟨1152956689012490248,6650271942,2,0⟩,
  ⟨1152957788490563590,6650271942,1,0⟩,
  ⟨1152957788490563592,6650271942,1,0⟩,
  ⟨1152957788524118024,6650271942,1,0⟩,
  ⟨1152957788524118026,6650271942,1,0⟩,
  ⟨1155173304420532230,6650271942,(-1),0⟩,
  ⟨1155173304420532232,6650271942,(-1),0⟩,
  ⟨1155173304454086664,6650271942,(-1),0⟩,
  ⟨1155173304454086666,6650271942,(-1),0⟩,
  ⟨1180591620717411303426,6650271942,1,0⟩,
  ⟨1180591620717411303428,6650271942,4,0⟩,
  ⟨1180591620717411303430,6650271942,3,0⟩,
  ⟨1180591620717444857860,6650271942,1,0⟩,
  ⟨1180591620717444857862,6650271942,3,0⟩,
  ⟨1180591620717444857864,6650271942,1,0⟩,
  ⟨1180591621816922931204,6650271942,1,0⟩,
  ⟨1180591621816922931206,6650271942,2,0⟩,
  ⟨1180591621816956485638,6650271942,1,0⟩,
  ⟨1180591621816956485640,6650271942,2,0⟩,
  ⟨1181744542222018150404,6650271942,1,0⟩,
  ⟨1181744542222018150406,6650271942,3,0⟩,
  ⟨1181744542222018150408,6650271942,1,0⟩,
  ⟨1181744542222051704838,6650271942,1,0⟩,
  ⟨1181744542222051704840,6650271942,2,0⟩,
  ⟨1181744543321529778182,6650271942,1,0⟩,
  ⟨1181744543321529778184,6650271942,1,0⟩,
  ⟨1181744543321563332616,6650271942,1,0⟩,
  ⟨1181744543321563332618,6650271942,1,0⟩,
  ⟨37778931862957161709570,6650271942,1,0⟩,
  ⟨37778931862957161709572,6650271942,4,0⟩,
  ⟨37778931862957161709574,6650271942,2,0⟩,
  ⟨37778931862957195264004,6650271942,1,0⟩,
  ⟨37778931862957195264006,6650271942,3,0⟩,
  ⟨37778931864056673337348,6650271942,1,0⟩,
  ⟨37778931864056673337350,6650271942,2,0⟩,
  ⟨37778931864056706891782,6650271942,1,0⟩,
  ⟨37778931864056706891784,6650271942,2,0⟩,
  ⟨37778931898141533798404,6650271942,1,0⟩,
  ⟨37778931898141533798406,6650271942,3,0⟩,
  ⟨37778931898141533798408,6650271942,1,0⟩,
  ⟨37778931898141567352838,6650271942,1,0⟩,
  ⟨37778931898141567352840,6650271942,2,0⟩,
  ⟨37778931899241045426182,6650271942,1,0⟩,
  ⟨37778931899241045426184,6650271942,1,0⟩,
  ⟨37778931899241078980616,6650271942,1,0⟩,
  ⟨37778931899241078980618,6650271942,1,0⟩,
  ⟨37778934114756975394822,6650271942,(-1),0⟩,
  ⟨37778934114756975394824,6650271942,(-1),0⟩,
  ⟨37778934114757008949256,6650271942,(-1),0⟩,
  ⟨37778934114757008949258,6650271942,(-1),0⟩,
  ⟨38959523483674573012996,6650271942,1,0⟩,
  ⟨38959523483674573012998,6650271942,3,0⟩,
  ⟨38959523483674573013000,6650271942,1,0⟩,
  ⟨38959523483674606567430,6650271942,1,0⟩,
  ⟨38959523483674606567432,6650271942,2,0⟩,
  ⟨38959523484774084640774,6650271942,1,0⟩,
  ⟨38959523484774084640776,6650271942,1,0⟩,
  ⟨38959523484774118195208,6650271942,1,0⟩,
  ⟨38959523484774118195210,6650271942,1,0⟩,
  ⟨2417851639229258349412356,6650271942,1,0⟩,
  ⟨2417851639229258349412358,6650271942,3,0⟩,
  ⟨2417851639229258349412360,6650271942,1,0⟩,
  ⟨2417851639229258382966790,6650271942,1,0⟩,
  ⟨2417851639229258382966792,6650271942,2,0⟩,
  ⟨2417851639230357861040134,6650271942,1,0⟩,
  ⟨2417851639230357861040136,6650271942,1,0⟩,
  ⟨2417851639230357894594568,6650271942,1,0⟩,
  ⟨2417851639230357894594570,6650271942,1,0⟩,
  ⟨1125899906842628,6651320518,1,0⟩,
  ⟨1125899906842630,6651320518,1,0⟩,
  ⟨1125899940397062,6651320518,1,0⟩,
  ⟨1125899940397064,6651320518,1,0⟩,
  ⟨1154047404513689606,6651320518,1,0⟩,
  ⟨1154047404547244040,6651320518,1,0⟩,
  ⟨37778932988857068552198,6651320518,1,0⟩,
  ⟨37778932988857102106632,6651320518,1,0⟩,
  ⟨1208925819614629174706181,7724013766,1,0⟩,
  ⟨1208925819614629174706183,7724013766,1,0⟩,
  ⟨1208925819614629208260615,7724013766,1,0⟩,
  ⟨1208925819615728686333959,7724013766,1,0⟩,
  ⟨1208925819615728719888393,7724013766,1,0⟩,
  ⟨1208925820740529081548807,7725062342,1,0⟩,
  ⟨1208925820740529115103241,7725062342,1,0⟩],[0, 0, 3, 2, 0, 0],false⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathAFirstSlackPureMemoNode09 : PureFullMemoNode := ⟨[2, 4, 7, 9, 10, 11],[2, 3, 4, 7, 10, 11],[⟨1208925820740529081548808,5575481542,0,1⟩,
  ⟨1208925819614629174706182,5576530118,0,1⟩,
  ⟨1208925819615728686333960,5576530118,0,1⟩,
  ⟨1208962714228676500652041,5609035974,0,1⟩,
  ⟨1208962713102776593809415,5610084550,0,1⟩,
  ⟨1208962713103876105437193,5610084550,0,1⟩,
  ⟨1125899906842629,6649223366,0,1⟩,
  ⟨1125899906842631,6649223366,0,1⟩,
  ⟨1154047404513689607,6649223366,0,1⟩,
  ⟨37778932988857068552199,6649223366,0,1⟩,
  ⟨1,6650271942,0,1⟩,
  ⟨3,6650271942,0,4⟩,
  ⟨5,6650271942,0,2⟩,
  ⟨1099511627779,6650271942,0,1⟩,
  ⟨1099511627781,6650271942,0,3⟩,
  ⟨1099511627783,6650271942,0,1⟩,
  ⟨35184372088835,6650271942,0,1⟩,
  ⟨35184372088837,6650271942,0,3⟩,
  ⟨35184372088839,6650271942,0,1⟩,
  ⟨36283883716613,6650271942,0,1⟩,
  ⟨36283883716615,6650271942,0,2⟩,
  ⟨2251799813685253,6650271942,0,(-1)⟩,
  ⟨2251799813685255,6650271942,0,(-2)⟩,
  ⟨1152921504606846979,6650271942,0,1⟩,
  ⟨1152921504606846981,6650271942,0,3⟩,
  ⟨1152922604118474757,6650271942,0,1⟩,
  ⟨1152922604118474759,6650271942,0,2⟩,
  ⟨1152956688978935813,6650271942,0,1⟩,
  ⟨1152956688978935815,6650271942,0,2⟩,
  ⟨1152957788490563591,6650271942,0,1⟩,
  ⟨1152957788490563593,6650271942,0,1⟩,
  ⟨1155173304420532231,6650271942,0,(-1)⟩,
  ⟨1155173304420532233,6650271942,0,(-1)⟩,
  ⟨1180591620717411303427,6650271942,0,1⟩,
  ⟨1180591620717411303429,6650271942,0,3⟩,
  ⟨1180591620717411303431,6650271942,0,1⟩,
  ⟨1180591621816922931205,6650271942,0,1⟩,
  ⟨1180591621816922931207,6650271942,0,2⟩,
  ⟨1181744542222018150405,6650271942,0,1⟩,
  ⟨1181744542222018150407,6650271942,0,2⟩,
  ⟨1181744543321529778183,6650271942,0,1⟩,
  ⟨1181744543321529778185,6650271942,0,1⟩,
  ⟨37778931862957161709571,6650271942,0,1⟩,
  ⟨37778931862957161709573,6650271942,0,3⟩,
  ⟨37778931864056673337349,6650271942,0,1⟩,
  ⟨37778931864056673337351,6650271942,0,2⟩,
  ⟨37778931898141533798405,6650271942,0,1⟩,
  ⟨37778931898141533798407,6650271942,0,2⟩,
  ⟨37778931899241045426183,6650271942,0,1⟩,
  ⟨37778931899241045426185,6650271942,0,1⟩,
  ⟨37778934114756975394823,6650271942,0,(-1)⟩,
  ⟨37778934114756975394825,6650271942,0,(-1)⟩,
  ⟨38959523483674573012997,6650271942,0,1⟩,
  ⟨38959523483674573012999,6650271942,0,2⟩,
  ⟨38959523484774084640775,6650271942,0,1⟩,
  ⟨38959523484774084640777,6650271942,0,1⟩,
  ⟨2417851639229258349412357,6650271942,0,1⟩,
  ⟨2417851639229258349412359,6650271942,0,2⟩,
  ⟨2417851639230357861040135,6650271942,0,1⟩,
  ⟨2417851639230357861040137,6650271942,0,1⟩,
  ⟨1125899906842629,6651320518,0,1⟩,
  ⟨1125899906842631,6651320518,0,1⟩,
  ⟨1154047404513689607,6651320518,0,1⟩,
  ⟨37778932988857068552199,6651320518,0,1⟩,
  ⟨36894614047325945864,6682777798,0,1⟩,
  ⟨36893488147419103236,6683826374,0,1⟩,
  ⟨36893488147419103238,6683826374,0,2⟩,
  ⟨36893489246930731014,6683826374,0,1⟩,
  ⟨36893489246930731016,6683826374,0,1⟩,
  ⟨36893523331791192070,6683826374,0,1⟩,
  ⟨36893523331791192072,6683826374,0,1⟩,
  ⟨36893524431302819848,6683826374,0,1⟩,
  ⟨36895739947232788488,6683826374,0,(-1)⟩,
  ⟨1217485108864830406662,6683826374,0,1⟩,
  ⟨1217485108864830406664,6683826374,0,1⟩,
  ⟨1217485109964342034440,6683826374,0,1⟩,
  ⟨36894614047325945864,6684874950,0,1⟩,
  ⟨1208925819614629174706182,7724013766,0,1⟩,
  ⟨1208925819615728686333960,7724013766,0,1⟩,
  ⟨1208925820740529081548808,7725062342,0,1⟩],[0, 2, 0, 0, 0, 0],false⟩
def pathAFirstSlackPureMemoNode10 : PureFullMemoNode := ⟨[2, 4, 7, 9, 10, 11],[2, 3, 4, 8, 10, 11],[⟨1208925819614629174706183,5576562886,(-1),0⟩,
  ⟨1208962713102776593809416,5610117318,(-1),0⟩,
  ⟨2,6650304710,(-1),0⟩,
  ⟨4,6650304710,(-3),0⟩,
  ⟨6,6650304710,(-1),0⟩,
  ⟨35184372088836,6650304710,(-1),0⟩,
  ⟨35184372088838,6650304710,(-2),0⟩,
  ⟨1152921504606846980,6650304710,(-1),0⟩,
  ⟨1152921504606846982,6650304710,(-2),0⟩,
  ⟨1152956688978935814,6650304710,(-1),0⟩,
  ⟨1152956688978935816,6650304710,(-1),0⟩,
  ⟨1180591620717411303428,6650304710,(-1),0⟩,
  ⟨1180591620717411303430,6650304710,(-2),0⟩,
  ⟨1181744542222018150406,6650304710,(-1),0⟩,
  ⟨1181744542222018150408,6650304710,(-1),0⟩,
  ⟨37778931862957161709572,6650304710,(-1),0⟩,
  ⟨37778931862957161709574,6650304710,(-2),0⟩,
  ⟨37778931898141533798406,6650304710,(-1),0⟩,
  ⟨37778931898141533798408,6650304710,(-1),0⟩,
  ⟨38959523483674573012998,6650304710,(-1),0⟩,
  ⟨38959523483674573013000,6650304710,(-1),0⟩,
  ⟨2417851639229258349412358,6650304710,(-1),0⟩,
  ⟨2417851639229258349412360,6650304710,(-1),0⟩,
  ⟨36893488147419103237,6683859142,(-1),0⟩,
  ⟨36893488147419103239,6683859142,(-1),0⟩,
  ⟨36893523331791192071,6683859142,(-1),0⟩,
  ⟨1217485108864830406663,6683859142,(-1),0⟩,
  ⟨1208925819614629174706183,7724046534,(-1),0⟩],[0, 0, 0, 0, 0, 0],true⟩
def pathAFirstSlackPureMemoNode11 : PureFullMemoNode := ⟨[2, 4, 7, 9, 10, 11],[2, 4, 7, 9, 10, 11],[⟨1208925820740529081548807,5575481542,1,0⟩,
  ⟨1208925820740563441287177,5575481542,1,0⟩,
  ⟨1208925856769326100512777,5575481542,1,0⟩,
  ⟨1208925819614629174706181,5576530118,1,0⟩,
  ⟨1208925819614663534444551,5576530118,1,0⟩,
  ⟨1208925819615728686333959,5576530118,1,0⟩,
  ⟨1208925819615763046072329,5576530118,1,0⟩,
  ⟨1208925855643426193670151,5576530118,1,0⟩,
  ⟨1208925855644525705297929,5576530118,1,0⟩,
  ⟨1125899906842628,6649223366,1,0⟩,
  ⟨1125899906842630,6649223366,1,0⟩,
  ⟨1125934266580998,6649223366,1,0⟩,
  ⟨1125934266581000,6649223366,1,0⟩,
  ⟨37154696925806598,6649223366,1,0⟩,
  ⟨37154696925806600,6649223366,1,0⟩,
  ⟨1154047404513689606,6649223366,1,0⟩,
  ⟨1154047438873427976,6649223366,1,0⟩,
  ⟨1190076201532653576,6649223366,1,0⟩,
  ⟨73788102194745049096,6649223366,1,0⟩,
  ⟨37778932988857068552198,6649223366,1,0⟩,
  ⟨37778932988891428290568,6649223366,1,0⟩,
  ⟨37778969017654087516168,6649223366,1,0⟩,
  ⟨0,6650271942,1,0⟩,
  ⟨2,6650271942,4,0⟩,
  ⟨4,6650271942,2,0⟩,
  ⟨34359738370,6650271942,1,0⟩,
  ⟨34359738372,6650271942,4,0⟩,
  ⟨34359738374,6650271942,2,0⟩,
  ⟨1099511627778,6650271942,1,0⟩,
  ⟨1099511627780,6650271942,3,0⟩,
  ⟨1099511627782,6650271942,1,0⟩,
  ⟨1133871366148,6650271942,1,0⟩,
  ⟨1133871366150,6650271942,3,0⟩,
  ⟨1133871366152,6650271942,1,0⟩,
  ⟨35184372088834,6650271942,1,0⟩,
  ⟨35184372088836,6650271942,3,0⟩,
  ⟨35184372088838,6650271942,1,0⟩,
  ⟨35218731827204,6650271942,1,0⟩,
  ⟨35218731827206,6650271942,3,0⟩,
  ⟨35218731827208,6650271942,1,0⟩,
  ⟨36283883716612,6650271942,1,0⟩,
  ⟨36283883716614,6650271942,2,0⟩,
  ⟨36318243454982,6650271942,1,0⟩,
  ⟨36318243454984,6650271942,2,0⟩,
  ⟨2251799813685252,6650271942,(-1),0⟩,
  ⟨2251799813685254,6650271942,(-2),0⟩,
  ⟨2251834173423622,6650271942,(-1),0⟩,
  ⟨2251834173423624,6650271942,(-2),0⟩,
  ⟨36028797018963970,6650271942,1,0⟩,
  ⟨36028797018963972,6650271942,4,0⟩,
  ⟨36028797018963974,6650271942,2,0⟩,
  ⟨36029896530591748,6650271942,1,0⟩,
  ⟨36029896530591750,6650271942,3,0⟩,
  ⟨36029896530591752,6650271942,1,0⟩,
  ⟨36063981391052804,6650271942,1,0⟩,
  ⟨36063981391052806,6650271942,3,0⟩,
  ⟨36063981391052808,6650271942,1,0⟩,
  ⟨36065080902680582,6650271942,1,0⟩,
  ⟨36065080902680584,6650271942,2,0⟩,
  ⟨38280596832649222,6650271942,(-1),0⟩,
  ⟨38280596832649224,6650271942,(-2),0⟩,
  ⟨1152921504606846978,6650271942,1,0⟩,
  ⟨1152921504606846980,6650271942,3,0⟩,
  ⟨1152921538966585348,6650271942,1,0⟩,
  ⟨1152921538966585350,6650271942,3,0⟩,
  ⟨1152922604118474756,6650271942,1,0⟩,
  ⟨1152922604118474758,6650271942,2,0⟩,
  ⟨1152922638478213126,6650271942,1,0⟩,
  ⟨1152922638478213128,6650271942,2,0⟩,
  ⟨1152956688978935812,6650271942,1,0⟩,
  ⟨1152956688978935814,6650271942,2,0⟩,
  ⟨1152956723338674182,6650271942,1,0⟩,
  ⟨1152956723338674184,6650271942,2,0⟩,
  ⟨1152957788490563590,6650271942,1,0⟩,
  ⟨1152957788490563592,6650271942,1,0⟩,
  ⟨1152957822850301960,6650271942,1,0⟩,
  ⟨1152957822850301962,6650271942,1,0⟩,
  ⟨1155173304420532230,6650271942,(-1),0⟩,
  ⟨1155173304420532232,6650271942,(-1),0⟩,
  ⟨1155173338780270600,6650271942,(-1),0⟩,
  ⟨1155173338780270602,6650271942,(-1),0⟩,
  ⟨1188950301625810948,6650271942,1,0⟩,
  ⟨1188950301625810950,6650271942,3,0⟩,
  ⟨1188951401137438726,6650271942,1,0⟩,
  ⟨1188951401137438728,6650271942,2,0⟩,
  ⟨1188985485997899782,6650271942,1,0⟩,
  ⟨1188985485997899784,6650271942,2,0⟩,
  ⟨1188986585509527560,6650271942,1,0⟩,
  ⟨1188986585509527562,6650271942,1,0⟩,
  ⟨1191202101439496200,6650271942,(-1),0⟩,
  ⟨1191202101439496202,6650271942,(-1),0⟩,
  ⟨73786976294838206468,6650271942,1,0⟩,
  ⟨73786976294838206470,6650271942,3,0⟩,
  ⟨73786977394349834246,6650271942,1,0⟩,
  ⟨73786977394349834248,6650271942,2,0⟩,
  ⟨73787011479210295302,6650271942,1,0⟩,
  ⟨73787011479210295304,6650271942,2,0⟩,
  ⟨73787012578721923080,6650271942,1,0⟩,
  ⟨73787012578721923082,6650271942,1,0⟩,
  ⟨73789228094651891720,6650271942,(-1),0⟩,
  ⟨73789228094651891722,6650271942,(-1),0⟩,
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
  ⟨1180627649514430267396,6650271942,1,0⟩,
  ⟨1180627649514430267398,6650271942,3,0⟩,
  ⟨1180627649514430267400,6650271942,1,0⟩,
  ⟨1180627650613941895174,6650271942,1,0⟩,
  ⟨1180627650613941895176,6650271942,2,0⟩,
  ⟨1181744542222018150404,6650271942,1,0⟩,
  ⟨1181744542222018150406,6650271942,2,0⟩,
  ⟨1181744542256377888774,6650271942,1,0⟩,
  ⟨1181744542256377888776,6650271942,2,0⟩,
  ⟨1181744543321529778182,6650271942,1,0⟩,
  ⟨1181744543321529778184,6650271942,1,0⟩,
  ⟨1181744543355889516552,6650271942,1,0⟩,
  ⟨1181744543355889516554,6650271942,1,0⟩,
  ⟨1181780571019037114374,6650271942,1,0⟩,
  ⟨1181780571019037114376,6650271942,2,0⟩,
  ⟨1181780572118548742152,6650271942,1,0⟩,
  ⟨1181780572118548742154,6650271942,1,0⟩,
  ⟨1254378597012249509894,6650271942,1,0⟩,
  ⟨1254378597012249509896,6650271942,2,0⟩,
  ⟨1254378598111761137672,6650271942,1,0⟩,
  ⟨1254378598111761137674,6650271942,1,0⟩,
  ⟨37778931862957161709570,6650271942,1,0⟩,
  ⟨37778931862957161709572,6650271942,3,0⟩,
  ⟨37778931862991521447940,6650271942,1,0⟩,
  ⟨37778931862991521447942,6650271942,3,0⟩,
  ⟨37778931864056673337348,6650271942,1,0⟩,
  ⟨37778931864056673337350,6650271942,2,0⟩,
  ⟨37778931864091033075718,6650271942,1,0⟩,
  ⟨37778931864091033075720,6650271942,2,0⟩,
  ⟨37778931898141533798404,6650271942,1,0⟩,
  ⟨37778931898141533798406,6650271942,2,0⟩,
  ⟨37778931898175893536774,6650271942,1,0⟩,
  ⟨37778931898175893536776,6650271942,2,0⟩,
  ⟨37778931899241045426182,6650271942,1,0⟩,
  ⟨37778931899241045426184,6650271942,1,0⟩,
  ⟨37778931899275405164552,6650271942,1,0⟩,
  ⟨37778931899275405164554,6650271942,1,0⟩,
  ⟨37778934114756975394822,6650271942,(-1),0⟩,
  ⟨37778934114756975394824,6650271942,(-1),0⟩,
  ⟨37778934114791335133192,6650271942,(-1),0⟩,
  ⟨37778934114791335133194,6650271942,(-1),0⟩,
  ⟨37778967891754180673540,6650271942,1,0⟩,
  ⟨37778967891754180673542,6650271942,3,0⟩,
  ⟨37778967892853692301318,6650271942,1,0⟩,
  ⟨37778967892853692301320,6650271942,2,0⟩,
  ⟨37778967926938552762374,6650271942,1,0⟩,
  ⟨37778967926938552762376,6650271942,2,0⟩,
  ⟨37778967928038064390152,6650271942,1,0⟩,
  ⟨37778967928038064390154,6650271942,1,0⟩,
  ⟨37778970143553994358792,6650271942,(-1),0⟩,
  ⟨37778970143553994358794,6650271942,(-1),0⟩,
  ⟨38959523483674573012996,6650271942,1,0⟩,
  ⟨38959523483674573012998,6650271942,2,0⟩,
  ⟨38959523483708932751366,6650271942,1,0⟩,
  ⟨38959523483708932751368,6650271942,2,0⟩,
  ⟨38959523484774084640774,6650271942,1,0⟩,
  ⟨38959523484774084640776,6650271942,1,0⟩,
  ⟨38959523484808444379144,6650271942,1,0⟩,
  ⟨38959523484808444379146,6650271942,1,0⟩,
  ⟨38959559512471591976966,6650271942,1,0⟩,
  ⟨38959559512471591976968,6650271942,2,0⟩,
  ⟨38959559513571103604744,6650271942,1,0⟩,
  ⟨38959559513571103604746,6650271942,1,0⟩,
  ⟨2417851639229258349412356,6650271942,1,0⟩,
  ⟨2417851639229258349412358,6650271942,2,0⟩,
  ⟨2417851639229292709150726,6650271942,1,0⟩,
  ⟨2417851639229292709150728,6650271942,2,0⟩,
  ⟨2417851639230357861040134,6650271942,1,0⟩,
  ⟨2417851639230357861040136,6650271942,1,0⟩,
  ⟨2417851639230392220778504,6650271942,1,0⟩,
  ⟨2417851639230392220778506,6650271942,1,0⟩,
  ⟨2417851675258055368376326,6650271942,1,0⟩,
  ⟨2417851675258055368376328,6650271942,2,0⟩,
  ⟨2417851675259154880004104,6650271942,1,0⟩,
  ⟨2417851675259154880004106,6650271942,1,0⟩,
  ⟨1125899906842628,6651320518,1,0⟩,
  ⟨1125899906842630,6651320518,1,0⟩,
  ⟨1125934266580998,6651320518,1,0⟩,
  ⟨1125934266581000,6651320518,1,0⟩,
  ⟨37154696925806598,6651320518,1,0⟩,
  ⟨37154696925806600,6651320518,1,0⟩,
  ⟨1154047404513689606,6651320518,1,0⟩,
  ⟨1154047438873427976,6651320518,1,0⟩,
  ⟨1190076201532653576,6651320518,1,0⟩,
  ⟨73788102194745049096,6651320518,1,0⟩,
  ⟨37778932988857068552198,6651320518,1,0⟩,
  ⟨37778932988891428290568,6651320518,1,0⟩,
  ⟨37778969017654087516168,6651320518,1,0⟩,
  ⟨1208925819614629174706181,7724013766,1,0⟩,
  ⟨1208925819614663534444551,7724013766,1,0⟩,
  ⟨1208925819615728686333959,7724013766,1,0⟩,
  ⟨1208925819615763046072329,7724013766,1,0⟩,
  ⟨1208925855643426193670151,7724013766,1,0⟩,
  ⟨1208925855644525705297929,7724013766,1,0⟩,
  ⟨1208925820740529081548807,7725062342,1,0⟩,
  ⟨1208925820740563441287177,7725062342,1,0⟩,
  ⟨1208925856769326100512777,7725062342,1,0⟩],[0, 0, 0, 2, 0, 1],false⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathAFirstSlackPureMemoNode12 : PureFullMemoNode := ⟨[2, 4, 7, 9, 10, 11],[2, 4, 8, 9, 10, 11],[⟨1208925819614629174706182,5576562886,0,1⟩,
  ⟨1208925819614663534444552,5576562886,0,1⟩,
  ⟨1208925855643426193670152,5576562886,0,1⟩,
  ⟨1,6650304710,0,1⟩,
  ⟨3,6650304710,0,3⟩,
  ⟨5,6650304710,0,1⟩,
  ⟨34359738371,6650304710,0,1⟩,
  ⟨34359738373,6650304710,0,3⟩,
  ⟨34359738375,6650304710,0,1⟩,
  ⟨35184372088835,6650304710,0,1⟩,
  ⟨35184372088837,6650304710,0,2⟩,
  ⟨35218731827205,6650304710,0,1⟩,
  ⟨35218731827207,6650304710,0,2⟩,
  ⟨36028797018963971,6650304710,0,1⟩,
  ⟨36028797018963973,6650304710,0,3⟩,
  ⟨36028797018963975,6650304710,0,1⟩,
  ⟨36063981391052805,6650304710,0,1⟩,
  ⟨36063981391052807,6650304710,0,2⟩,
  ⟨1152921504606846979,6650304710,0,1⟩,
  ⟨1152921504606846981,6650304710,0,2⟩,
  ⟨1152921538966585349,6650304710,0,1⟩,
  ⟨1152921538966585351,6650304710,0,2⟩,
  ⟨1152956688978935813,6650304710,0,1⟩,
  ⟨1152956688978935815,6650304710,0,1⟩,
  ⟨1152956723338674183,6650304710,0,1⟩,
  ⟨1152956723338674185,6650304710,0,1⟩,
  ⟨1188950301625810949,6650304710,0,1⟩,
  ⟨1188950301625810951,6650304710,0,2⟩,
  ⟨1188985485997899783,6650304710,0,1⟩,
  ⟨1188985485997899785,6650304710,0,1⟩,
  ⟨73786976294838206469,6650304710,0,1⟩,
  ⟨73786976294838206471,6650304710,0,2⟩,
  ⟨73787011479210295303,6650304710,0,1⟩,
  ⟨73787011479210295305,6650304710,0,1⟩,
  ⟨1180591620717411303427,6650304710,0,1⟩,
  ⟨1180591620717411303429,6650304710,0,2⟩,
  ⟨1180591620751771041797,6650304710,0,1⟩,
  ⟨1180591620751771041799,6650304710,0,2⟩,
  ⟨1180627649514430267397,6650304710,0,1⟩,
  ⟨1180627649514430267399,6650304710,0,2⟩,
  ⟨1181744542222018150405,6650304710,0,1⟩,
  ⟨1181744542222018150407,6650304710,0,1⟩,
  ⟨1181744542256377888775,6650304710,0,1⟩,
  ⟨1181744542256377888777,6650304710,0,1⟩,
  ⟨1181780571019037114375,6650304710,0,1⟩,
  ⟨1181780571019037114377,6650304710,0,1⟩,
  ⟨1254378597012249509895,6650304710,0,1⟩,
  ⟨1254378597012249509897,6650304710,0,1⟩,
  ⟨37778931862957161709571,6650304710,0,1⟩,
  ⟨37778931862957161709573,6650304710,0,2⟩,
  ⟨37778931862991521447941,6650304710,0,1⟩,
  ⟨37778931862991521447943,6650304710,0,2⟩,
  ⟨37778931898141533798405,6650304710,0,1⟩,
  ⟨37778931898141533798407,6650304710,0,1⟩,
  ⟨37778931898175893536775,6650304710,0,1⟩,
  ⟨37778931898175893536777,6650304710,0,1⟩,
  ⟨37778967891754180673541,6650304710,0,1⟩,
  ⟨37778967891754180673543,6650304710,0,2⟩,
  ⟨37778967926938552762375,6650304710,0,1⟩,
  ⟨37778967926938552762377,6650304710,0,1⟩,
  ⟨38959523483674573012997,6650304710,0,1⟩,
  ⟨38959523483674573012999,6650304710,0,1⟩,
  ⟨38959523483708932751367,6650304710,0,1⟩,
  ⟨38959523483708932751369,6650304710,0,1⟩,
  ⟨38959559512471591976967,6650304710,0,1⟩,
  ⟨38959559512471591976969,6650304710,0,1⟩,
  ⟨2417851639229258349412357,6650304710,0,1⟩,
  ⟨2417851639229258349412359,6650304710,0,1⟩,
  ⟨2417851639229292709150727,6650304710,0,1⟩,
  ⟨2417851639229292709150729,6650304710,0,1⟩,
  ⟨2417851675258055368376327,6650304710,0,1⟩,
  ⟨2417851675258055368376329,6650304710,0,1⟩,
  ⟨1208925819614629174706182,7724046534,0,1⟩,
  ⟨1208925819614663534444552,7724046534,0,1⟩,
  ⟨1208925855643426193670152,7724046534,0,1⟩],[0, 0, 0, 0, 0, 0],true⟩
def pathAFirstSlackPureMemoNode13 : PureFullMemoNode := ⟨[2, 4, 7, 9, 10, 11],[3, 4, 7, 9, 10, 11],[⟨36894614047325945864,6615668934,0,1⟩,
  ⟨36893488147419103236,6616717510,0,1⟩,
  ⟨36893488147419103238,6616717510,0,2⟩,
  ⟨36893489246930731014,6616717510,0,1⟩,
  ⟨36893489246930731016,6616717510,0,1⟩,
  ⟨36893523331791192070,6616717510,0,1⟩,
  ⟨36893523331791192072,6616717510,0,1⟩,
  ⟨36893524431302819848,6616717510,0,1⟩,
  ⟨36895739947232788488,6616717510,0,(-1)⟩,
  ⟨1217485108864830406662,6616717510,0,1⟩,
  ⟨1217485108864830406664,6616717510,0,1⟩,
  ⟨1217485109964342034440,6616717510,0,1⟩,
  ⟨36894614047325945864,6617766086,0,1⟩,
  ⟨1125899906842629,6649223366,0,1⟩,
  ⟨1125934266580999,6649223366,0,1⟩,
  ⟨37154696925806599,6649223366,0,1⟩,
  ⟨1154047404513689607,6649223366,0,1⟩,
  ⟨1154047438873427977,6649223366,0,1⟩,
  ⟨1190076201532653577,6649223366,0,1⟩,
  ⟨73788102194745049097,6649223366,0,1⟩,
  ⟨37778932988857068552199,6649223366,0,1⟩,
  ⟨37778932988891428290569,6649223366,0,1⟩,
  ⟨37778969017654087516169,6649223366,0,1⟩,
  ⟨1,6650271942,0,1⟩,
  ⟨3,6650271942,0,2⟩,
  ⟨34359738371,6650271942,0,1⟩,
  ⟨34359738373,6650271942,0,2⟩,
  ⟨1099511627779,6650271942,0,1⟩,
  ⟨1099511627781,6650271942,0,1⟩,
  ⟨1133871366149,6650271942,0,1⟩,
  ⟨1133871366151,6650271942,0,1⟩,
  ⟨35184372088835,6650271942,0,1⟩,
  ⟨35184372088837,6650271942,0,1⟩,
  ⟨35218731827205,6650271942,0,1⟩,
  ⟨35218731827207,6650271942,0,1⟩,
  ⟨36283883716613,6650271942,0,1⟩,
  ⟨36318243454983,6650271942,0,1⟩,
  ⟨2251799813685253,6650271942,0,(-1)⟩,
  ⟨2251834173423623,6650271942,0,(-1)⟩,
  ⟨36028797018963971,6650271942,0,1⟩,
  ⟨36028797018963973,6650271942,0,2⟩,
  ⟨36029896530591749,6650271942,0,1⟩,
  ⟨36029896530591751,6650271942,0,1⟩,
  ⟨36063981391052805,6650271942,0,1⟩,
  ⟨36063981391052807,6650271942,0,1⟩,
  ⟨36065080902680583,6650271942,0,1⟩,
  ⟨38280596832649223,6650271942,0,(-1)⟩,
  ⟨1152921504606846979,6650271942,0,1⟩,
  ⟨1152921504606846981,6650271942,0,2⟩,
  ⟨1152921538966585349,6650271942,0,1⟩,
  ⟨1152921538966585351,6650271942,0,2⟩,
  ⟨1152922604118474757,6650271942,0,1⟩,
  ⟨1152922604118474759,6650271942,0,1⟩,
  ⟨1152922638478213127,6650271942,0,1⟩,
  ⟨1152922638478213129,6650271942,0,1⟩,
  ⟨1152956688978935813,6650271942,0,1⟩,
  ⟨1152956688978935815,6650271942,0,1⟩,
  ⟨1152956723338674183,6650271942,0,1⟩,
  ⟨1152956723338674185,6650271942,0,1⟩,
  ⟨1152957788490563591,6650271942,0,1⟩,
  ⟨1152957822850301961,6650271942,0,1⟩,
  ⟨1155173304420532231,6650271942,0,(-1)⟩,
  ⟨1155173338780270601,6650271942,0,(-1)⟩,
  ⟨1188950301625810949,6650271942,0,1⟩,
  ⟨1188950301625810951,6650271942,0,2⟩,
  ⟨1188951401137438727,6650271942,0,1⟩,
  ⟨1188951401137438729,6650271942,0,1⟩,
  ⟨1188985485997899783,6650271942,0,1⟩,
  ⟨1188985485997899785,6650271942,0,1⟩,
  ⟨1188986585509527561,6650271942,0,1⟩,
  ⟨1191202101439496201,6650271942,0,(-1)⟩,
  ⟨73786976294838206469,6650271942,0,1⟩,
  ⟨73786976294838206471,6650271942,0,2⟩,
  ⟨73786977394349834247,6650271942,0,1⟩,
  ⟨73786977394349834249,6650271942,0,1⟩,
  ⟨73787011479210295303,6650271942,0,1⟩,
  ⟨73787011479210295305,6650271942,0,1⟩,
  ⟨73787012578721923081,6650271942,0,1⟩,
  ⟨73789228094651891721,6650271942,0,(-1)⟩,
  ⟨1180591620717411303427,6650271942,0,1⟩,
  ⟨1180591620717411303429,6650271942,0,1⟩,
  ⟨1180591620751771041797,6650271942,0,1⟩,
  ⟨1180591620751771041799,6650271942,0,1⟩,
  ⟨1180591621816922931205,6650271942,0,1⟩,
  ⟨1180591621851282669575,6650271942,0,1⟩,
  ⟨1180627649514430267397,6650271942,0,1⟩,
  ⟨1180627649514430267399,6650271942,0,1⟩,
  ⟨1180627650613941895175,6650271942,0,1⟩,
  ⟨1181744542222018150405,6650271942,0,1⟩,
  ⟨1181744542222018150407,6650271942,0,1⟩,
  ⟨1181744542256377888775,6650271942,0,1⟩,
  ⟨1181744542256377888777,6650271942,0,1⟩,
  ⟨1181744543321529778183,6650271942,0,1⟩,
  ⟨1181744543355889516553,6650271942,0,1⟩,
  ⟨1181780571019037114375,6650271942,0,1⟩,
  ⟨1181780571019037114377,6650271942,0,1⟩,
  ⟨1181780572118548742153,6650271942,0,1⟩,
  ⟨1254378597012249509895,6650271942,0,1⟩,
  ⟨1254378597012249509897,6650271942,0,1⟩,
  ⟨1254378598111761137673,6650271942,0,1⟩,
  ⟨37778931862957161709571,6650271942,0,1⟩,
  ⟨37778931862957161709573,6650271942,0,2⟩,
  ⟨37778931862991521447941,6650271942,0,1⟩,
  ⟨37778931862991521447943,6650271942,0,2⟩,
  ⟨37778931864056673337349,6650271942,0,1⟩,
  ⟨37778931864056673337351,6650271942,0,1⟩,
  ⟨37778931864091033075719,6650271942,0,1⟩,
  ⟨37778931864091033075721,6650271942,0,1⟩,
  ⟨37778931898141533798405,6650271942,0,1⟩,
  ⟨37778931898141533798407,6650271942,0,1⟩,
  ⟨37778931898175893536775,6650271942,0,1⟩,
  ⟨37778931898175893536777,6650271942,0,1⟩,
  ⟨37778931899241045426183,6650271942,0,1⟩,
  ⟨37778931899275405164553,6650271942,0,1⟩,
  ⟨37778934114756975394823,6650271942,0,(-1)⟩,
  ⟨37778934114791335133193,6650271942,0,(-1)⟩,
  ⟨37778967891754180673541,6650271942,0,1⟩,
  ⟨37778967891754180673543,6650271942,0,2⟩,
  ⟨37778967892853692301319,6650271942,0,1⟩,
  ⟨37778967892853692301321,6650271942,0,1⟩,
  ⟨37778967926938552762375,6650271942,0,1⟩,
  ⟨37778967926938552762377,6650271942,0,1⟩,
  ⟨37778967928038064390153,6650271942,0,1⟩,
  ⟨37778970143553994358793,6650271942,0,(-1)⟩,
  ⟨38959523483674573012997,6650271942,0,1⟩,
  ⟨38959523483674573012999,6650271942,0,1⟩,
  ⟨38959523483708932751367,6650271942,0,1⟩,
  ⟨38959523483708932751369,6650271942,0,1⟩,
  ⟨38959523484774084640775,6650271942,0,1⟩,
  ⟨38959523484808444379145,6650271942,0,1⟩,
  ⟨38959559512471591976967,6650271942,0,1⟩,
  ⟨38959559512471591976969,6650271942,0,1⟩,
  ⟨38959559513571103604745,6650271942,0,1⟩,
  ⟨2417851639229258349412357,6650271942,0,1⟩,
  ⟨2417851639229258349412359,6650271942,0,1⟩,
  ⟨2417851639229292709150727,6650271942,0,1⟩,
  ⟨2417851639229292709150729,6650271942,0,1⟩,
  ⟨2417851639230357861040135,6650271942,0,1⟩,
  ⟨2417851639230392220778505,6650271942,0,1⟩,
  ⟨2417851675258055368376327,6650271942,0,1⟩,
  ⟨2417851675258055368376329,6650271942,0,1⟩,
  ⟨2417851675259154880004105,6650271942,0,1⟩,
  ⟨1125899906842629,6651320518,0,1⟩,
  ⟨1125934266580999,6651320518,0,1⟩,
  ⟨37154696925806599,6651320518,0,1⟩,
  ⟨1154047404513689607,6651320518,0,1⟩,
  ⟨1154047438873427977,6651320518,0,1⟩,
  ⟨1190076201532653577,6651320518,0,1⟩,
  ⟨73788102194745049097,6651320518,0,1⟩,
  ⟨37778932988857068552199,6651320518,0,1⟩,
  ⟨37778932988891428290569,6651320518,0,1⟩,
  ⟨37778969017654087516169,6651320518,0,1⟩,
  ⟨1208962713102776593809415,7690459334,0,1⟩,
  ⟨1208962713103876105437193,7690459334,0,1⟩,
  ⟨1208962714228676500652041,7691507910,0,1⟩],[6, 5, 0, 0, 0, 4],false⟩
def pathAFirstSlackPureMemoNode14 : PureFullMemoNode := ⟨[2, 4, 7, 9, 10, 11],[3, 4, 8, 9, 10, 11],[⟨36893488147419103237,6616750278,(-1),0⟩,
  ⟨36893488147419103239,6616750278,(-1),0⟩,
  ⟨36893523331791192071,6616750278,(-1),0⟩,
  ⟨1217485108864830406663,6616750278,(-1),0⟩,
  ⟨2,6650304710,(-1),0⟩,
  ⟨4,6650304710,(-1),0⟩,
  ⟨34359738372,6650304710,(-1),0⟩,
  ⟨34359738374,6650304710,(-1),0⟩,
  ⟨35184372088836,6650304710,(-1),0⟩,
  ⟨35218731827206,6650304710,(-1),0⟩,
  ⟨36028797018963972,6650304710,(-1),0⟩,
  ⟨36028797018963974,6650304710,(-1),0⟩,
  ⟨36063981391052806,6650304710,(-1),0⟩,
  ⟨1152921504606846980,6650304710,(-1),0⟩,
  ⟨1152921504606846982,6650304710,(-1),0⟩,
  ⟨1152921538966585350,6650304710,(-1),0⟩,
  ⟨1152921538966585352,6650304710,(-1),0⟩,
  ⟨1152956688978935814,6650304710,(-1),0⟩,
  ⟨1152956723338674184,6650304710,(-1),0⟩,
  ⟨1188950301625810950,6650304710,(-1),0⟩,
  ⟨1188950301625810952,6650304710,(-1),0⟩,
  ⟨1188985485997899784,6650304710,(-1),0⟩,
  ⟨73786976294838206470,6650304710,(-1),0⟩,
  ⟨73786976294838206472,6650304710,(-1),0⟩,
  ⟨73787011479210295304,6650304710,(-1),0⟩,
  ⟨1180591620717411303428,6650304710,(-1),0⟩,
  ⟨1180591620751771041798,6650304710,(-1),0⟩,
  ⟨1180627649514430267398,6650304710,(-1),0⟩,
  ⟨1181744542222018150406,6650304710,(-1),0⟩,
  ⟨1181744542256377888776,6650304710,(-1),0⟩,
  ⟨1181780571019037114376,6650304710,(-1),0⟩,
  ⟨1254378597012249509896,6650304710,(-1),0⟩,
  ⟨37778931862957161709572,6650304710,(-1),0⟩,
  ⟨37778931862957161709574,6650304710,(-1),0⟩,
  ⟨37778931862991521447942,6650304710,(-1),0⟩,
  ⟨37778931862991521447944,6650304710,(-1),0⟩,
  ⟨37778931898141533798406,6650304710,(-1),0⟩,
  ⟨37778931898175893536776,6650304710,(-1),0⟩,
  ⟨37778967891754180673542,6650304710,(-1),0⟩,
  ⟨37778967891754180673544,6650304710,(-1),0⟩,
  ⟨37778967926938552762376,6650304710,(-1),0⟩,
  ⟨38959523483674573012998,6650304710,(-1),0⟩,
  ⟨38959523483708932751368,6650304710,(-1),0⟩,
  ⟨38959559512471591976968,6650304710,(-1),0⟩,
  ⟨2417851639229258349412358,6650304710,(-1),0⟩,
  ⟨2417851639229292709150728,6650304710,(-1),0⟩,
  ⟨2417851675258055368376328,6650304710,(-1),0⟩,
  ⟨1208962713102776593809416,7690492102,(-1),0⟩],[0, 0, 0, 0, 0, 0],true⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathAFirstSlackPureMemoNode15 : PureFullMemoNode := ⟨[2, 3, 4, 7, 8, 10, 11],[0, 2, 4, 7, 8, 9, 10],[⟨1208925820740529081548807,6683892967,1,0⟩,
  ⟨1208925820740529081548809,6683892967,1,0⟩,
  ⟨1208925819614629174706183,6684941543,(-1),0⟩,
  ⟨36894614047325945863,7724047591,1,0⟩,
  ⟨36894614047359500297,7724047591,1,0⟩,
  ⟨36894614047325945865,7724080359,1,0⟩,
  ⟨36893488147419103235,7725096167,1,0⟩,
  ⟨36893488147419103237,7725096167,4,0⟩,
  ⟨36893488147419103239,7725096167,2,0⟩,
  ⟨36893488147452657669,7725096167,1,0⟩,
  ⟨36893488147452657671,7725096167,3,0⟩,
  ⟨36893489246930731013,7725096167,1,0⟩,
  ⟨36893489246930731015,7725096167,2,0⟩,
  ⟨36893489246964285447,7725096167,1,0⟩,
  ⟨36893489246964285449,7725096167,2,0⟩,
  ⟨36893523331791192069,7725096167,1,0⟩,
  ⟨36893523331791192071,7725096167,3,0⟩,
  ⟨36893523331791192073,7725096167,1,0⟩,
  ⟨36893523331824746503,7725096167,1,0⟩,
  ⟨36893523331824746505,7725096167,2,0⟩,
  ⟨36893524431302819847,7725096167,1,0⟩,
  ⟨36893524431302819849,7725096167,1,0⟩,
  ⟨36893524431336374281,7725096167,1,0⟩,
  ⟨36893524431336374283,7725096167,1,0⟩,
  ⟨36895739947232788487,7725096167,(-1),0⟩,
  ⟨36895739947232788489,7725096167,(-1),0⟩,
  ⟨36895739947266342921,7725096167,(-1),0⟩,
  ⟨36895739947266342923,7725096167,(-1),0⟩,
  ⟨1217485108864830406661,7725096167,1,0⟩,
  ⟨1217485108864830406663,7725096167,3,0⟩,
  ⟨1217485108864830406665,7725096167,1,0⟩,
  ⟨1217485108864863961095,7725096167,1,0⟩,
  ⟨1217485108864863961097,7725096167,2,0⟩,
  ⟨1217485109964342034439,7725096167,1,0⟩,
  ⟨1217485109964342034441,7725096167,1,0⟩,
  ⟨1217485109964375588873,7725096167,1,0⟩,
  ⟨1217485109964375588875,7725096167,1,0⟩,
  ⟨36893488147419103239,7725128935,1,0⟩,
  ⟨36893523331791192073,7725128935,1,0⟩,
  ⟨1217485108864830406665,7725128935,1,0⟩,
  ⟨36894614047325945863,7726144743,1,0⟩,
  ⟨36894614047359500297,7726144743,1,0⟩,
  ⟨1125899906842632,7757634791,1,0⟩,
  ⟨6,7758683367,1,0⟩,
  ⟨35184372088840,7758683367,1,0⟩,
  ⟨1180591620717411303432,7758683367,1,0⟩],[0, 0, 0, 0, 0, 0, 0],true⟩
def pathAFirstSlackPureMemoNode16 : PureFullMemoNode := ⟨[2, 3, 4, 7, 8, 10, 11],[0, 2, 4, 7, 8, 10, 11],[⟨1208925820740529081548808,6683860199,0,(-1)⟩,
  ⟨1208925820740529115103242,6683860199,0,(-1)⟩,
  ⟨1208925820740529081548808,6683892967,0,1⟩,
  ⟨1208925819614629174706182,6684908775,0,(-1)⟩,
  ⟨1208925819614629174706184,6684908775,0,(-1)⟩,
  ⟨1208925819614629208260616,6684908775,0,(-1)⟩,
  ⟨1208925819615728686333960,6684908775,0,(-1)⟩,
  ⟨1208925819615728719888394,6684908775,0,(-1)⟩,
  ⟨1208925819614629174706184,6684941543,0,(-1)⟩,
  ⟨1125899906842629,7757602023,0,(-1)⟩,
  ⟨1125899906842631,7757602023,0,(-1)⟩,
  ⟨1125899940397063,7757602023,0,(-1)⟩,
  ⟨1125899940397065,7757602023,0,(-1)⟩,
  ⟨1154047404513689607,7757602023,0,(-1)⟩,
  ⟨1154047404547244041,7757602023,0,(-1)⟩,
  ⟨37778932988857068552199,7757602023,0,(-1)⟩,
  ⟨37778932988857102106633,7757602023,0,(-1)⟩,
  ⟨1125899906842631,7757634791,0,(-1)⟩,
  ⟨1154047404513689609,7757634791,0,(-1)⟩,
  ⟨37778932988857068552201,7757634791,0,(-1)⟩,
  ⟨1,7758650599,0,(-1)⟩,
  ⟨3,7758650599,0,(-5)⟩,
  ⟨5,7758650599,0,(-5)⟩,
  ⟨7,7758650599,0,(-1)⟩,
  ⟨33554435,7758650599,0,(-1)⟩,
  ⟨33554437,7758650599,0,(-4)⟩,
  ⟨33554439,7758650599,0,(-2)⟩,
  ⟨1099511627779,7758650599,0,(-1)⟩,
  ⟨1099511627781,7758650599,0,(-3)⟩,
  ⟨1099511627783,7758650599,0,(-1)⟩,
  ⟨1099545182213,7758650599,0,(-1)⟩,
  ⟨1099545182215,7758650599,0,(-3)⟩,
  ⟨1099545182217,7758650599,0,(-1)⟩,
  ⟨35184372088835,7758650599,0,(-1)⟩,
  ⟨35184372088837,7758650599,0,(-4)⟩,
  ⟨35184372088839,7758650599,0,(-3)⟩,
  ⟨35184405643269,7758650599,0,(-1)⟩,
  ⟨35184405643271,7758650599,0,(-3)⟩,
  ⟨35184405643273,7758650599,0,(-1)⟩,
  ⟨36283883716613,7758650599,0,(-1)⟩,
  ⟨36283883716615,7758650599,0,(-2)⟩,
  ⟨36283917271047,7758650599,0,(-1)⟩,
  ⟨36283917271049,7758650599,0,(-2)⟩,
  ⟨2251799813685253,7758650599,0,1⟩,
  ⟨2251799813685255,7758650599,0,2⟩,
  ⟨2251799847239687,7758650599,0,1⟩,
  ⟨2251799847239689,7758650599,0,2⟩,
  ⟨1152921504606846979,7758650599,0,(-1)⟩,
  ⟨1152921504606846981,7758650599,0,(-4)⟩,
  ⟨1152921504606846983,7758650599,0,(-2)⟩,
  ⟨1152921504640401413,7758650599,0,(-1)⟩,
  ⟨1152921504640401415,7758650599,0,(-3)⟩,
  ⟨1152922604118474757,7758650599,0,(-1)⟩,
  ⟨1152922604118474759,7758650599,0,(-2)⟩,
  ⟨1152922604152029191,7758650599,0,(-1)⟩,
  ⟨1152922604152029193,7758650599,0,(-2)⟩,
  ⟨1152956688978935813,7758650599,0,(-1)⟩,
  ⟨1152956688978935815,7758650599,0,(-3)⟩,
  ⟨1152956688978935817,7758650599,0,(-1)⟩,
  ⟨1152956689012490247,7758650599,0,(-1)⟩,
  ⟨1152956689012490249,7758650599,0,(-2)⟩,
  ⟨1152957788490563591,7758650599,0,(-1)⟩,
  ⟨1152957788490563593,7758650599,0,(-1)⟩,
  ⟨1152957788524118025,7758650599,0,(-1)⟩,
  ⟨1152957788524118027,7758650599,0,(-1)⟩,
  ⟨1155173304420532231,7758650599,0,1⟩,
  ⟨1155173304420532233,7758650599,0,1⟩,
  ⟨1155173304454086665,7758650599,0,1⟩,
  ⟨1155173304454086667,7758650599,0,1⟩,
  ⟨1180591620717411303427,7758650599,0,(-1)⟩,
  ⟨1180591620717411303429,7758650599,0,(-4)⟩,
  ⟨1180591620717411303431,7758650599,0,(-3)⟩,
  ⟨1180591620717444857861,7758650599,0,(-1)⟩,
  ⟨1180591620717444857863,7758650599,0,(-3)⟩,
  ⟨1180591620717444857865,7758650599,0,(-1)⟩,
  ⟨1180591621816922931205,7758650599,0,(-1)⟩,
  ⟨1180591621816922931207,7758650599,0,(-2)⟩,
  ⟨1180591621816956485639,7758650599,0,(-1)⟩,
  ⟨1180591621816956485641,7758650599,0,(-2)⟩,
  ⟨1181744542222018150405,7758650599,0,(-1)⟩,
  ⟨1181744542222018150407,7758650599,0,(-3)⟩,
  ⟨1181744542222018150409,7758650599,0,(-1)⟩,
  ⟨1181744542222051704839,7758650599,0,(-1)⟩,
  ⟨1181744542222051704841,7758650599,0,(-2)⟩,
  ⟨1181744543321529778183,7758650599,0,(-1)⟩,
  ⟨1181744543321529778185,7758650599,0,(-1)⟩,
  ⟨1181744543321563332617,7758650599,0,(-1)⟩,
  ⟨1181744543321563332619,7758650599,0,(-1)⟩,
  ⟨37778931862957161709571,7758650599,0,(-1)⟩,
  ⟨37778931862957161709573,7758650599,0,(-4)⟩,
  ⟨37778931862957161709575,7758650599,0,(-2)⟩,
  ⟨37778931862957195264005,7758650599,0,(-1)⟩,
  ⟨37778931862957195264007,7758650599,0,(-3)⟩,
  ⟨37778931864056673337349,7758650599,0,(-1)⟩,
  ⟨37778931864056673337351,7758650599,0,(-2)⟩,
  ⟨37778931864056706891783,7758650599,0,(-1)⟩,
  ⟨37778931864056706891785,7758650599,0,(-2)⟩,
  ⟨37778931898141533798405,7758650599,0,(-1)⟩,
  ⟨37778931898141533798407,7758650599,0,(-3)⟩,
  ⟨37778931898141533798409,7758650599,0,(-1)⟩,
  ⟨37778931898141567352839,7758650599,0,(-1)⟩,
  ⟨37778931898141567352841,7758650599,0,(-2)⟩,
  ⟨37778931899241045426183,7758650599,0,(-1)⟩,
  ⟨37778931899241045426185,7758650599,0,(-1)⟩,
  ⟨37778931899241078980617,7758650599,0,(-1)⟩,
  ⟨37778931899241078980619,7758650599,0,(-1)⟩,
  ⟨37778934114756975394823,7758650599,0,1⟩,
  ⟨37778934114756975394825,7758650599,0,1⟩,
  ⟨37778934114757008949257,7758650599,0,1⟩,
  ⟨37778934114757008949259,7758650599,0,1⟩,
  ⟨38959523483674573012997,7758650599,0,(-1)⟩,
  ⟨38959523483674573012999,7758650599,0,(-3)⟩,
  ⟨38959523483674573013001,7758650599,0,(-1)⟩,
  ⟨38959523483674606567431,7758650599,0,(-1)⟩,
  ⟨38959523483674606567433,7758650599,0,(-2)⟩,
  ⟨38959523484774084640775,7758650599,0,(-1)⟩,
  ⟨38959523484774084640777,7758650599,0,(-1)⟩,
  ⟨38959523484774118195209,7758650599,0,(-1)⟩,
  ⟨38959523484774118195211,7758650599,0,(-1)⟩,
  ⟨2417851639229258349412357,7758650599,0,(-1)⟩,
  ⟨2417851639229258349412359,7758650599,0,(-3)⟩,
  ⟨2417851639229258349412361,7758650599,0,(-1)⟩,
  ⟨2417851639229258382966791,7758650599,0,(-1)⟩,
  ⟨2417851639229258382966793,7758650599,0,(-2)⟩,
  ⟨2417851639230357861040135,7758650599,0,(-1)⟩,
  ⟨2417851639230357861040137,7758650599,0,(-1)⟩,
  ⟨2417851639230357894594569,7758650599,0,(-1)⟩,
  ⟨2417851639230357894594571,7758650599,0,(-1)⟩,
  ⟨5,7758683367,0,(-1)⟩,
  ⟨35184372088839,7758683367,0,(-1)⟩,
  ⟨1152921504606846983,7758683367,0,(-1)⟩,
  ⟨1152956688978935817,7758683367,0,(-1)⟩,
  ⟨1180591620717411303431,7758683367,0,(-1)⟩,
  ⟨1181744542222018150409,7758683367,0,(-1)⟩,
  ⟨37778931862957161709575,7758683367,0,(-1)⟩,
  ⟨37778931898141533798409,7758683367,0,(-1)⟩,
  ⟨38959523483674573013001,7758683367,0,(-1)⟩,
  ⟨2417851639229258349412361,7758683367,0,(-1)⟩,
  ⟨1125899906842629,7759699175,0,(-1)⟩,
  ⟨1125899906842631,7759699175,0,(-1)⟩,
  ⟨1125899940397063,7759699175,0,(-1)⟩,
  ⟨1125899940397065,7759699175,0,(-1)⟩,
  ⟨1154047404513689607,7759699175,0,(-1)⟩,
  ⟨1154047404547244041,7759699175,0,(-1)⟩,
  ⟨37778932988857068552199,7759699175,0,(-1)⟩,
  ⟨37778932988857102106633,7759699175,0,(-1)⟩,
  ⟨1208925819614629174706182,8832392423,0,(-1)⟩,
  ⟨1208925819614629174706184,8832392423,0,(-1)⟩,
  ⟨1208925819614629208260616,8832392423,0,(-1)⟩,
  ⟨1208925819615728686333960,8832392423,0,(-1)⟩,
  ⟨1208925819615728719888394,8832392423,0,(-1)⟩,
  ⟨1208925820740529081548808,8833440999,0,(-1)⟩,
  ⟨1208925820740529115103242,8833440999,0,(-1)⟩],[8, 7, 0, 0, 0, 0, 0],false⟩
def pathAFirstSlackPureMemoNode17 : PureFullMemoNode := ⟨[2, 3, 4, 7, 9, 10, 11],[0, 2, 3, 4, 9, 10, 11],[⟨36893488147419103239,7725096167,1,0⟩,
  ⟨36893523331791192073,7725096167,1,0⟩,
  ⟨1217485108864830406665,7725096167,1,0⟩,
  ⟨36894614047325945865,7726144743,1,0⟩,
  ⟨4,7758650599,1,0⟩,
  ⟨34359738374,7758650599,1,0⟩,
  ⟨35184372088838,7758650599,1,0⟩,
  ⟨35218731827208,7758650599,1,0⟩,
  ⟨36028797018963974,7758650599,1,0⟩,
  ⟨36063981391052808,7758650599,1,0⟩,
  ⟨1152921504606846982,7758650599,1,0⟩,
  ⟨1152921538966585352,7758650599,1,0⟩,
  ⟨1152956688978935816,7758650599,1,0⟩,
  ⟨1152956723338674186,7758650599,1,0⟩,
  ⟨1188950301625810952,7758650599,1,0⟩,
  ⟨1188985485997899786,7758650599,1,0⟩,
  ⟨73786976294838206472,7758650599,1,0⟩,
  ⟨73787011479210295306,7758650599,1,0⟩,
  ⟨1180591620717411303430,7758650599,1,0⟩,
  ⟨1180591620751771041800,7758650599,1,0⟩,
  ⟨1180627649514430267400,7758650599,1,0⟩,
  ⟨1181744542222018150408,7758650599,1,0⟩,
  ⟨1181744542256377888778,7758650599,1,0⟩,
  ⟨1181780571019037114378,7758650599,1,0⟩,
  ⟨1254378597012249509898,7758650599,1,0⟩,
  ⟨37778931862957161709574,7758650599,1,0⟩,
  ⟨37778931862991521447944,7758650599,1,0⟩,
  ⟨37778931898141533798408,7758650599,1,0⟩,
  ⟨37778931898175893536778,7758650599,1,0⟩,
  ⟨37778967891754180673544,7758650599,1,0⟩,
  ⟨37778967926938552762378,7758650599,1,0⟩,
  ⟨38959523483674573013000,7758650599,1,0⟩,
  ⟨38959523483708932751370,7758650599,1,0⟩,
  ⟨38959559512471591976970,7758650599,1,0⟩,
  ⟨2417851639229258349412360,7758650599,1,0⟩,
  ⟨2417851639229292709150730,7758650599,1,0⟩,
  ⟨2417851675258055368376330,7758650599,1,0⟩,
  ⟨1125899906842630,7759699175,1,0⟩,
  ⟨1125934266581000,7759699175,1,0⟩,
  ⟨37154696925806600,7759699175,1,0⟩,
  ⟨1154047404513689608,7759699175,1,0⟩,
  ⟨1154047438873427978,7759699175,1,0⟩,
  ⟨1190076201532653578,7759699175,1,0⟩,
  ⟨73788102194745049098,7759699175,1,0⟩,
  ⟨37778932988857068552200,7759699175,1,0⟩,
  ⟨37778932988891428290570,7759699175,1,0⟩,
  ⟨37778969017654087516170,7759699175,1,0⟩,
  ⟨1208962713102776593809416,8798837991,(-1),0⟩,
  ⟨1208962714228676500652040,8799886567,1,0⟩,
  ⟨1208962714228676500652042,8799886567,1,0⟩,
  ⟨1208925819614629174706183,8832392423,1,0⟩,
  ⟨1208925819614663534444553,8832392423,1,0⟩,
  ⟨1208925855643426193670153,8832392423,1,0⟩,
  ⟨1208925820740529081548807,8833440999,(-1),0⟩,
  ⟨1208925820740563441287177,8833440999,(-1),0⟩,
  ⟨1208925856769326100512777,8833440999,(-1),0⟩],[0, 0, 0, 0, 0, 0, 0],true⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathAFirstSlackPureMemoNode18 : PureFullMemoNode := ⟨[2, 3, 4, 7, 9, 10, 11],[1, 2, 3, 4, 9, 10, 11],[],[0, 0, 0, 0, 0, 0, 0],true⟩
def pathAFirstSlackPureMemoNode19 : PureFullMemoNode := ⟨[2, 3, 4, 7, 9, 10, 11],[1, 2, 4, 7, 9, 10, 11],[],[0, 0, 0, 0, 0, 0, 0],true⟩
def pathAFirstSlackPureMemoNode20 : PureFullMemoNode := ⟨[2, 3, 4, 7, 9, 10, 11],[1, 2, 4, 8, 9, 10, 11],[],[0, 0, 0, 0, 0, 0, 0],true⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathAFirstSlackPureMemoNode21 : PureFullMemoNode := ⟨[2, 3, 4, 7, 9, 10, 11],[2, 3, 4, 7, 9, 10, 11],[⟨1208925820740529081548807,6683860199,1,0⟩,
  ⟨1208925820740529081548809,6683860199,1,0⟩,
  ⟨1208925820740563441287177,6683860199,1,0⟩,
  ⟨1208925856769326100512777,6683860199,1,0⟩,
  ⟨1208925819614629174706181,6684908775,1,0⟩,
  ⟨1208925819614629174706183,6684908775,1,0⟩,
  ⟨1208925819614663534444551,6684908775,1,0⟩,
  ⟨1208925819615728686333959,6684908775,1,0⟩,
  ⟨1208925819615728686333961,6684908775,1,0⟩,
  ⟨1208925819615763046072329,6684908775,1,0⟩,
  ⟨1208925855643426193670151,6684908775,1,0⟩,
  ⟨1208925855644525705297929,6684908775,1,0⟩,
  ⟨1208962714228676500652042,6717414631,1,0⟩,
  ⟨1208962713102776593809416,6718463207,1,0⟩,
  ⟨1208962713103876105437194,6718463207,1,0⟩,
  ⟨36894614047325945865,7724047591,1,0⟩,
  ⟨36893488147419103237,7725096167,1,0⟩,
  ⟨36893488147419103239,7725096167,2,0⟩,
  ⟨36893489246930731015,7725096167,1,0⟩,
  ⟨36893489246930731017,7725096167,1,0⟩,
  ⟨36893523331791192071,7725096167,1,0⟩,
  ⟨36893523331791192073,7725096167,1,0⟩,
  ⟨36893524431302819849,7725096167,1,0⟩,
  ⟨36895739947232788489,7725096167,(-1),0⟩,
  ⟨1217485108864830406663,7725096167,1,0⟩,
  ⟨1217485108864830406665,7725096167,1,0⟩,
  ⟨1217485109964342034441,7725096167,1,0⟩,
  ⟨36894614047325945865,7726144743,1,0⟩,
  ⟨1125899906842628,7757602023,1,0⟩,
  ⟨1125899906842630,7757602023,3,0⟩,
  ⟨1125899906842632,7757602023,1,0⟩,
  ⟨1125934266580998,7757602023,1,0⟩,
  ⟨1125934266581000,7757602023,2,0⟩,
  ⟨37154696925806598,7757602023,1,0⟩,
  ⟨37154696925806600,7757602023,2,0⟩,
  ⟨1154047404513689606,7757602023,1,0⟩,
  ⟨1154047404513689608,7757602023,2,0⟩,
  ⟨1154047438873427976,7757602023,1,0⟩,
  ⟨1154047438873427978,7757602023,1,0⟩,
  ⟨1190076201532653576,7757602023,1,0⟩,
  ⟨1190076201532653578,7757602023,1,0⟩,
  ⟨73788102194745049096,7757602023,1,0⟩,
  ⟨73788102194745049098,7757602023,1,0⟩,
  ⟨37778932988857068552198,7757602023,1,0⟩,
  ⟨37778932988857068552200,7757602023,2,0⟩,
  ⟨37778932988891428290568,7757602023,1,0⟩,
  ⟨37778932988891428290570,7757602023,1,0⟩,
  ⟨37778969017654087516168,7757602023,1,0⟩,
  ⟨37778969017654087516170,7757602023,1,0⟩,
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
  ⟨1099511627784,7758650599,1,0⟩,
  ⟨1133871366148,7758650599,1,0⟩,
  ⟨1133871366150,7758650599,4,0⟩,
  ⟨1133871366152,7758650599,2,0⟩,
  ⟨35184372088834,7758650599,1,0⟩,
  ⟨35184372088836,7758650599,5,0⟩,
  ⟨35184372088838,7758650599,5,0⟩,
  ⟨35184372088840,7758650599,1,0⟩,
  ⟨35218731827204,7758650599,1,0⟩,
  ⟨35218731827206,7758650599,4,0⟩,
  ⟨35218731827208,7758650599,2,0⟩,
  ⟨36283883716612,7758650599,1,0⟩,
  ⟨36283883716614,7758650599,4,0⟩,
  ⟨36283883716616,7758650599,2,0⟩,
  ⟨36318243454982,7758650599,1,0⟩,
  ⟨36318243454984,7758650599,3,0⟩,
  ⟨2251799813685252,7758650599,(-1),0⟩,
  ⟨2251799813685254,7758650599,(-4),0⟩,
  ⟨2251799813685256,7758650599,(-2),0⟩,
  ⟨2251834173423622,7758650599,(-1),0⟩,
  ⟨2251834173423624,7758650599,(-3),0⟩,
  ⟨36028797018963970,7758650599,1,0⟩,
  ⟨36028797018963972,7758650599,5,0⟩,
  ⟨36028797018963974,7758650599,4,0⟩,
  ⟨36029896530591748,7758650599,1,0⟩,
  ⟨36029896530591750,7758650599,4,0⟩,
  ⟨36029896530591752,7758650599,2,0⟩,
  ⟨36063981391052804,7758650599,1,0⟩,
  ⟨36063981391052806,7758650599,4,0⟩,
  ⟨36063981391052808,7758650599,2,0⟩,
  ⟨36065080902680582,7758650599,1,0⟩,
  ⟨36065080902680584,7758650599,3,0⟩,
  ⟨38280596832649222,7758650599,(-1),0⟩,
  ⟨38280596832649224,7758650599,(-3),0⟩,
  ⟨1152921504606846978,7758650599,1,0⟩,
  ⟨1152921504606846980,7758650599,5,0⟩,
  ⟨1152921504606846982,7758650599,5,0⟩,
  ⟨1152921538966585348,7758650599,1,0⟩,
  ⟨1152921538966585350,7758650599,4,0⟩,
  ⟨1152921538966585352,7758650599,2,0⟩,
  ⟨1152922604118474756,7758650599,1,0⟩,
  ⟨1152922604118474758,7758650599,4,0⟩,
  ⟨1152922604118474760,7758650599,3,0⟩,
  ⟨1152922638478213126,7758650599,1,0⟩,
  ⟨1152922638478213128,7758650599,3,0⟩,
  ⟨1152922638478213130,7758650599,1,0⟩,
  ⟨1152956688978935812,7758650599,1,0⟩,
  ⟨1152956688978935814,7758650599,4,0⟩,
  ⟨1152956688978935816,7758650599,3,0⟩,
  ⟨1152956723338674182,7758650599,1,0⟩,
  ⟨1152956723338674184,7758650599,3,0⟩,
  ⟨1152956723338674186,7758650599,1,0⟩,
  ⟨1152957788490563590,7758650599,1,0⟩,
  ⟨1152957788490563592,7758650599,3,0⟩,
  ⟨1152957788490563594,7758650599,1,0⟩,
  ⟨1152957822850301960,7758650599,1,0⟩,
  ⟨1152957822850301962,7758650599,2,0⟩,
  ⟨1155173304420532230,7758650599,(-1),0⟩,
  ⟨1155173304420532232,7758650599,(-3),0⟩,
  ⟨1155173304420532234,7758650599,(-1),0⟩,
  ⟨1155173338780270600,7758650599,(-1),0⟩,
  ⟨1155173338780270602,7758650599,(-2),0⟩,
  ⟨1188950301625810948,7758650599,1,0⟩,
  ⟨1188950301625810950,7758650599,4,0⟩,
  ⟨1188950301625810952,7758650599,2,0⟩,
  ⟨1188951401137438726,7758650599,1,0⟩,
  ⟨1188951401137438728,7758650599,3,0⟩,
  ⟨1188951401137438730,7758650599,1,0⟩,
  ⟨1188985485997899782,7758650599,1,0⟩,
  ⟨1188985485997899784,7758650599,3,0⟩,
  ⟨1188985485997899786,7758650599,1,0⟩,
  ⟨1188986585509527560,7758650599,1,0⟩,
  ⟨1188986585509527562,7758650599,2,0⟩,
  ⟨1191202101439496200,7758650599,(-1),0⟩,
  ⟨1191202101439496202,7758650599,(-2),0⟩,
  ⟨73786976294838206468,7758650599,1,0⟩,
  ⟨73786976294838206470,7758650599,4,0⟩,
  ⟨73786976294838206472,7758650599,2,0⟩,
  ⟨73786977394349834246,7758650599,1,0⟩,
  ⟨73786977394349834248,7758650599,3,0⟩,
  ⟨73786977394349834250,7758650599,1,0⟩,
  ⟨73787011479210295302,7758650599,1,0⟩,
  ⟨73787011479210295304,7758650599,3,0⟩,
  ⟨73787011479210295306,7758650599,1,0⟩,
  ⟨73787012578721923080,7758650599,1,0⟩,
  ⟨73787012578721923082,7758650599,2,0⟩,
  ⟨73789228094651891720,7758650599,(-1),0⟩,
  ⟨73789228094651891722,7758650599,(-2),0⟩,
  ⟨1180591620717411303426,7758650599,1,0⟩,
  ⟨1180591620717411303428,7758650599,5,0⟩,
  ⟨1180591620717411303430,7758650599,5,0⟩,
  ⟨1180591620717411303432,7758650599,1,0⟩,
  ⟨1180591620751771041796,7758650599,1,0⟩,
  ⟨1180591620751771041798,7758650599,4,0⟩,
  ⟨1180591620751771041800,7758650599,2,0⟩,
  ⟨1180591621816922931204,7758650599,1,0⟩,
  ⟨1180591621816922931206,7758650599,4,0⟩,
  ⟨1180591621816922931208,7758650599,2,0⟩,
  ⟨1180591621851282669574,7758650599,1,0⟩,
  ⟨1180591621851282669576,7758650599,3,0⟩,
  ⟨1180627649514430267396,7758650599,1,0⟩,
  ⟨1180627649514430267398,7758650599,4,0⟩,
  ⟨1180627649514430267400,7758650599,2,0⟩,
  ⟨1180627650613941895174,7758650599,1,0⟩,
  ⟨1180627650613941895176,7758650599,3,0⟩,
  ⟨1181744542222018150404,7758650599,1,0⟩,
  ⟨1181744542222018150406,7758650599,4,0⟩,
  ⟨1181744542222018150408,7758650599,3,0⟩,
  ⟨1181744542256377888774,7758650599,1,0⟩,
  ⟨1181744542256377888776,7758650599,3,0⟩,
  ⟨1181744542256377888778,7758650599,1,0⟩,
  ⟨1181744543321529778182,7758650599,1,0⟩,
  ⟨1181744543321529778184,7758650599,3,0⟩,
  ⟨1181744543321529778186,7758650599,1,0⟩,
  ⟨1181744543355889516552,7758650599,1,0⟩,
  ⟨1181744543355889516554,7758650599,2,0⟩,
  ⟨1181780571019037114374,7758650599,1,0⟩,
  ⟨1181780571019037114376,7758650599,3,0⟩,
  ⟨1181780571019037114378,7758650599,1,0⟩,
  ⟨1181780572118548742152,7758650599,1,0⟩,
  ⟨1181780572118548742154,7758650599,2,0⟩,
  ⟨1254378597012249509894,7758650599,1,0⟩,
  ⟨1254378597012249509896,7758650599,3,0⟩,
  ⟨1254378597012249509898,7758650599,1,0⟩,
  ⟨1254378598111761137672,7758650599,1,0⟩,
  ⟨1254378598111761137674,7758650599,2,0⟩,
  ⟨37778931862957161709570,7758650599,1,0⟩,
  ⟨37778931862957161709572,7758650599,5,0⟩,
  ⟨37778931862957161709574,7758650599,5,0⟩,
  ⟨37778931862991521447940,7758650599,1,0⟩,
  ⟨37778931862991521447942,7758650599,4,0⟩,
  ⟨37778931862991521447944,7758650599,2,0⟩,
  ⟨37778931864056673337348,7758650599,1,0⟩,
  ⟨37778931864056673337350,7758650599,4,0⟩,
  ⟨37778931864056673337352,7758650599,3,0⟩,
  ⟨37778931864091033075718,7758650599,1,0⟩,
  ⟨37778931864091033075720,7758650599,3,0⟩,
  ⟨37778931864091033075722,7758650599,1,0⟩,
  ⟨37778931898141533798404,7758650599,1,0⟩,
  ⟨37778931898141533798406,7758650599,4,0⟩,
  ⟨37778931898141533798408,7758650599,3,0⟩,
  ⟨37778931898175893536774,7758650599,1,0⟩,
  ⟨37778931898175893536776,7758650599,3,0⟩,
  ⟨37778931898175893536778,7758650599,1,0⟩,
  ⟨37778931899241045426182,7758650599,1,0⟩,
  ⟨37778931899241045426184,7758650599,3,0⟩,
  ⟨37778931899241045426186,7758650599,1,0⟩,
  ⟨37778931899275405164552,7758650599,1,0⟩,
  ⟨37778931899275405164554,7758650599,2,0⟩,
  ⟨37778934114756975394822,7758650599,(-1),0⟩,
  ⟨37778934114756975394824,7758650599,(-3),0⟩,
  ⟨37778934114756975394826,7758650599,(-1),0⟩,
  ⟨37778934114791335133192,7758650599,(-1),0⟩,
  ⟨37778934114791335133194,7758650599,(-2),0⟩,
  ⟨37778967891754180673540,7758650599,1,0⟩,
  ⟨37778967891754180673542,7758650599,4,0⟩,
  ⟨37778967891754180673544,7758650599,2,0⟩,
  ⟨37778967892853692301318,7758650599,1,0⟩,
  ⟨37778967892853692301320,7758650599,3,0⟩,
  ⟨37778967892853692301322,7758650599,1,0⟩,
  ⟨37778967926938552762374,7758650599,1,0⟩,
  ⟨37778967926938552762376,7758650599,3,0⟩,
  ⟨37778967926938552762378,7758650599,1,0⟩,
  ⟨37778967928038064390152,7758650599,1,0⟩,
  ⟨37778967928038064390154,7758650599,2,0⟩,
  ⟨37778970143553994358792,7758650599,(-1),0⟩,
  ⟨37778970143553994358794,7758650599,(-2),0⟩,
  ⟨38959523483674573012996,7758650599,1,0⟩,
  ⟨38959523483674573012998,7758650599,4,0⟩,
  ⟨38959523483674573013000,7758650599,3,0⟩,
  ⟨38959523483708932751366,7758650599,1,0⟩,
  ⟨38959523483708932751368,7758650599,3,0⟩,
  ⟨38959523483708932751370,7758650599,1,0⟩,
  ⟨38959523484774084640774,7758650599,1,0⟩,
  ⟨38959523484774084640776,7758650599,3,0⟩,
  ⟨38959523484774084640778,7758650599,1,0⟩,
  ⟨38959523484808444379144,7758650599,1,0⟩,
  ⟨38959523484808444379146,7758650599,2,0⟩,
  ⟨38959559512471591976966,7758650599,1,0⟩,
  ⟨38959559512471591976968,7758650599,3,0⟩,
  ⟨38959559512471591976970,7758650599,1,0⟩,
  ⟨38959559513571103604744,7758650599,1,0⟩,
  ⟨38959559513571103604746,7758650599,2,0⟩,
  ⟨2417851639229258349412356,7758650599,1,0⟩,
  ⟨2417851639229258349412358,7758650599,4,0⟩,
  ⟨2417851639229258349412360,7758650599,3,0⟩,
  ⟨2417851639229292709150726,7758650599,1,0⟩,
  ⟨2417851639229292709150728,7758650599,3,0⟩,
  ⟨2417851639229292709150730,7758650599,1,0⟩,
  ⟨2417851639230357861040134,7758650599,1,0⟩,
  ⟨2417851639230357861040136,7758650599,3,0⟩,
  ⟨2417851639230357861040138,7758650599,1,0⟩,
  ⟨2417851639230392220778504,7758650599,1,0⟩,
  ⟨2417851639230392220778506,7758650599,2,0⟩,
  ⟨2417851675258055368376326,7758650599,1,0⟩,
  ⟨2417851675258055368376328,7758650599,3,0⟩,
  ⟨2417851675258055368376330,7758650599,1,0⟩,
  ⟨2417851675259154880004104,7758650599,1,0⟩,
  ⟨2417851675259154880004106,7758650599,2,0⟩,
  ⟨1125899906842628,7759699175,1,0⟩,
  ⟨1125899906842630,7759699175,3,0⟩,
  ⟨1125899906842632,7759699175,1,0⟩,
  ⟨1125934266580998,7759699175,1,0⟩,
  ⟨1125934266581000,7759699175,2,0⟩,
  ⟨37154696925806598,7759699175,1,0⟩,
  ⟨37154696925806600,7759699175,2,0⟩,
  ⟨1154047404513689606,7759699175,1,0⟩,
  ⟨1154047404513689608,7759699175,2,0⟩,
  ⟨1154047438873427976,7759699175,1,0⟩,
  ⟨1154047438873427978,7759699175,1,0⟩,
  ⟨1190076201532653576,7759699175,1,0⟩,
  ⟨1190076201532653578,7759699175,1,0⟩,
  ⟨73788102194745049096,7759699175,1,0⟩,
  ⟨73788102194745049098,7759699175,1,0⟩,
  ⟨37778932988857068552198,7759699175,1,0⟩,
  ⟨37778932988857068552200,7759699175,2,0⟩,
  ⟨37778932988891428290568,7759699175,1,0⟩,
  ⟨37778932988891428290570,7759699175,1,0⟩,
  ⟨37778969017654087516168,7759699175,1,0⟩,
  ⟨37778969017654087516170,7759699175,1,0⟩,
  ⟨36894614047325945865,7791156455,1,0⟩,
  ⟨36893488147419103237,7792205031,1,0⟩,
  ⟨36893488147419103239,7792205031,2,0⟩,
  ⟨36893489246930731015,7792205031,1,0⟩,
  ⟨36893489246930731017,7792205031,1,0⟩,
  ⟨36893523331791192071,7792205031,1,0⟩,
  ⟨36893523331791192073,7792205031,1,0⟩,
  ⟨36893524431302819849,7792205031,1,0⟩,
  ⟨36895739947232788489,7792205031,(-1),0⟩,
  ⟨1217485108864830406663,7792205031,1,0⟩,
  ⟨1217485108864830406665,7792205031,1,0⟩,
  ⟨1217485109964342034441,7792205031,1,0⟩,
  ⟨36894614047325945865,7793253607,1,0⟩,
  ⟨1208962713102776593809416,8798837991,1,0⟩,
  ⟨1208962713103876105437194,8798837991,1,0⟩,
  ⟨1208962714228676500652042,8799886567,1,0⟩,
  ⟨1208925819614629174706181,8832392423,1,0⟩,
  ⟨1208925819614629174706183,8832392423,1,0⟩,
  ⟨1208925819614663534444551,8832392423,1,0⟩,
  ⟨1208925819615728686333959,8832392423,1,0⟩,
  ⟨1208925819615728686333961,8832392423,1,0⟩,
  ⟨1208925819615763046072329,8832392423,1,0⟩,
  ⟨1208925855643426193670151,8832392423,1,0⟩,
  ⟨1208925855644525705297929,8832392423,1,0⟩,
  ⟨1208925820740529081548807,8833440999,1,0⟩,
  ⟨1208925820740529081548809,8833440999,1,0⟩,
  ⟨1208925820740563441287177,8833440999,1,0⟩,
  ⟨1208925856769326100512777,8833440999,1,0⟩],[13, 11, 0, 0, 9, 0, 0],false⟩
def pathAFirstSlackPureMemoNode22 : PureFullMemoNode := ⟨[2, 3, 4, 7, 9, 10, 11],[2, 3, 4, 8, 9, 10, 11],[⟨1208925819614629174706182,6684941543,0,1⟩,
  ⟨1208925819614629174706184,6684941543,0,1⟩,
  ⟨1208925819614663534444552,6684941543,0,1⟩,
  ⟨1208925855643426193670152,6684941543,0,1⟩,
  ⟨1208962713102776593809417,6718495975,0,1⟩,
  ⟨36893488147419103238,7725128935,0,1⟩,
  ⟨36893488147419103240,7725128935,0,1⟩,
  ⟨36893523331791192072,7725128935,0,1⟩,
  ⟨1217485108864830406664,7725128935,0,1⟩,
  ⟨1,7758683367,0,1⟩,
  ⟨3,7758683367,0,5⟩,
  ⟨5,7758683367,0,5⟩,
  ⟨7,7758683367,0,1⟩,
  ⟨34359738371,7758683367,0,1⟩,
  ⟨34359738373,7758683367,0,4⟩,
  ⟨34359738375,7758683367,0,2⟩,
  ⟨35184372088835,7758683367,0,1⟩,
  ⟨35184372088837,7758683367,0,4⟩,
  ⟨35184372088839,7758683367,0,2⟩,
  ⟨35218731827205,7758683367,0,1⟩,
  ⟨35218731827207,7758683367,0,3⟩,
  ⟨36028797018963971,7758683367,0,1⟩,
  ⟨36028797018963973,7758683367,0,4⟩,
  ⟨36028797018963975,7758683367,0,2⟩,
  ⟨36063981391052805,7758683367,0,1⟩,
  ⟨36063981391052807,7758683367,0,3⟩,
  ⟨1152921504606846979,7758683367,0,1⟩,
  ⟨1152921504606846981,7758683367,0,4⟩,
  ⟨1152921504606846983,7758683367,0,3⟩,
  ⟨1152921538966585349,7758683367,0,1⟩,
  ⟨1152921538966585351,7758683367,0,3⟩,
  ⟨1152921538966585353,7758683367,0,1⟩,
  ⟨1152956688978935813,7758683367,0,1⟩,
  ⟨1152956688978935815,7758683367,0,3⟩,
  ⟨1152956688978935817,7758683367,0,1⟩,
  ⟨1152956723338674183,7758683367,0,1⟩,
  ⟨1152956723338674185,7758683367,0,2⟩,
  ⟨1188950301625810949,7758683367,0,1⟩,
  ⟨1188950301625810951,7758683367,0,3⟩,
  ⟨1188950301625810953,7758683367,0,1⟩,
  ⟨1188985485997899783,7758683367,0,1⟩,
  ⟨1188985485997899785,7758683367,0,2⟩,
  ⟨73786976294838206469,7758683367,0,1⟩,
  ⟨73786976294838206471,7758683367,0,3⟩,
  ⟨73786976294838206473,7758683367,0,1⟩,
  ⟨73787011479210295303,7758683367,0,1⟩,
  ⟨73787011479210295305,7758683367,0,2⟩,
  ⟨1180591620717411303427,7758683367,0,1⟩,
  ⟨1180591620717411303429,7758683367,0,4⟩,
  ⟨1180591620717411303431,7758683367,0,2⟩,
  ⟨1180591620751771041797,7758683367,0,1⟩,
  ⟨1180591620751771041799,7758683367,0,3⟩,
  ⟨1180627649514430267397,7758683367,0,1⟩,
  ⟨1180627649514430267399,7758683367,0,3⟩,
  ⟨1181744542222018150405,7758683367,0,1⟩,
  ⟨1181744542222018150407,7758683367,0,3⟩,
  ⟨1181744542222018150409,7758683367,0,1⟩,
  ⟨1181744542256377888775,7758683367,0,1⟩,
  ⟨1181744542256377888777,7758683367,0,2⟩,
  ⟨1181780571019037114375,7758683367,0,1⟩,
  ⟨1181780571019037114377,7758683367,0,2⟩,
  ⟨1254378597012249509895,7758683367,0,1⟩,
  ⟨1254378597012249509897,7758683367,0,2⟩,
  ⟨37778931862957161709571,7758683367,0,1⟩,
  ⟨37778931862957161709573,7758683367,0,4⟩,
  ⟨37778931862957161709575,7758683367,0,3⟩,
  ⟨37778931862991521447941,7758683367,0,1⟩,
  ⟨37778931862991521447943,7758683367,0,3⟩,
  ⟨37778931862991521447945,7758683367,0,1⟩,
  ⟨37778931898141533798405,7758683367,0,1⟩,
  ⟨37778931898141533798407,7758683367,0,3⟩,
  ⟨37778931898141533798409,7758683367,0,1⟩,
  ⟨37778931898175893536775,7758683367,0,1⟩,
  ⟨37778931898175893536777,7758683367,0,2⟩,
  ⟨37778967891754180673541,7758683367,0,1⟩,
  ⟨37778967891754180673543,7758683367,0,3⟩,
  ⟨37778967891754180673545,7758683367,0,1⟩,
  ⟨37778967926938552762375,7758683367,0,1⟩,
  ⟨37778967926938552762377,7758683367,0,2⟩,
  ⟨38959523483674573012997,7758683367,0,1⟩,
  ⟨38959523483674573012999,7758683367,0,3⟩,
  ⟨38959523483674573013001,7758683367,0,1⟩,
  ⟨38959523483708932751367,7758683367,0,1⟩,
  ⟨38959523483708932751369,7758683367,0,2⟩,
  ⟨38959559512471591976967,7758683367,0,1⟩,
  ⟨38959559512471591976969,7758683367,0,2⟩,
  ⟨2417851639229258349412357,7758683367,0,1⟩,
  ⟨2417851639229258349412359,7758683367,0,3⟩,
  ⟨2417851639229258349412361,7758683367,0,1⟩,
  ⟨2417851639229292709150727,7758683367,0,1⟩,
  ⟨2417851639229292709150729,7758683367,0,2⟩,
  ⟨2417851675258055368376327,7758683367,0,1⟩,
  ⟨2417851675258055368376329,7758683367,0,2⟩,
  ⟨36893488147419103238,7792237799,0,1⟩,
  ⟨36893488147419103240,7792237799,0,1⟩,
  ⟨36893523331791192072,7792237799,0,1⟩,
  ⟨1217485108864830406664,7792237799,0,1⟩,
  ⟨1208962713102776593809417,8798870759,0,1⟩,
  ⟨1208925819614629174706182,8832425191,0,1⟩,
  ⟨1208925819614629174706184,8832425191,0,1⟩,
  ⟨1208925819614663534444552,8832425191,0,1⟩,
  ⟨1208925855643426193670152,8832425191,0,1⟩],[14, 12, 0, 0, 10, 0, 0],false⟩
def pathAFirstSlackPureMemoNode23 : PureFullMemoNode := ⟨[0, 2, 3, 4, 7, 9, 10, 11],[1, 2, 3, 4, 7, 9, 10, 11],[⟨1208925820740529081548808,7792238856,0,1⟩,
  ⟨1208925820740529081548810,7792238856,0,1⟩,
  ⟨1208925820740563441287178,7792238856,0,1⟩,
  ⟨1208925856769326100512778,7792238856,0,1⟩,
  ⟨1208925819614629174706182,7793287432,0,1⟩,
  ⟨1208925819614629174706184,7793287432,0,1⟩,
  ⟨1208925819614663534444552,7793287432,0,1⟩,
  ⟨1208925819615728686333960,7793287432,0,1⟩,
  ⟨1208925819615728686333962,7793287432,0,1⟩,
  ⟨1208925819615763046072330,7793287432,0,1⟩,
  ⟨1208925855643426193670152,7793287432,0,1⟩,
  ⟨1208925855644525705297930,7793287432,0,1⟩,
  ⟨1208962714228676500652043,7825793288,0,1⟩,
  ⟨1208962713102776593809417,7826841864,0,1⟩,
  ⟨1208962713103876105437195,7826841864,0,1⟩,
  ⟨36894614047325945866,8832426248,0,1⟩,
  ⟨36893488147419103238,8833474824,0,1⟩,
  ⟨36893488147419103240,8833474824,0,2⟩,
  ⟨36893489246930731016,8833474824,0,1⟩,
  ⟨36893489246930731018,8833474824,0,1⟩,
  ⟨36893523331791192072,8833474824,0,1⟩,
  ⟨36893523331791192074,8833474824,0,1⟩,
  ⟨36893524431302819850,8833474824,0,1⟩,
  ⟨36895739947232788490,8833474824,0,(-1)⟩,
  ⟨1217485108864830406664,8833474824,0,1⟩,
  ⟨1217485108864830406666,8833474824,0,1⟩,
  ⟨1217485109964342034442,8833474824,0,1⟩,
  ⟨36894614047325945866,8834523400,0,1⟩,
  ⟨1125899906842629,8865980680,0,1⟩,
  ⟨1125899906842631,8865980680,0,3⟩,
  ⟨1125899906842633,8865980680,0,1⟩,
  ⟨1125934266580999,8865980680,0,1⟩,
  ⟨1125934266581001,8865980680,0,2⟩,
  ⟨37154696925806599,8865980680,0,1⟩,
  ⟨37154696925806601,8865980680,0,2⟩,
  ⟨1154047404513689607,8865980680,0,1⟩,
  ⟨1154047404513689609,8865980680,0,2⟩,
  ⟨1154047438873427977,8865980680,0,1⟩,
  ⟨1154047438873427979,8865980680,0,1⟩,
  ⟨1190076201532653577,8865980680,0,1⟩,
  ⟨1190076201532653579,8865980680,0,1⟩,
  ⟨73788102194745049097,8865980680,0,1⟩,
  ⟨73788102194745049099,8865980680,0,1⟩,
  ⟨37778932988857068552199,8865980680,0,1⟩,
  ⟨37778932988857068552201,8865980680,0,2⟩,
  ⟨37778932988891428290569,8865980680,0,1⟩,
  ⟨37778932988891428290571,8865980680,0,1⟩,
  ⟨37778969017654087516169,8865980680,0,1⟩,
  ⟨37778969017654087516171,8865980680,0,1⟩,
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
  ⟨1099511627785,8867029256,0,1⟩,
  ⟨1133871366149,8867029256,0,1⟩,
  ⟨1133871366151,8867029256,0,4⟩,
  ⟨1133871366153,8867029256,0,2⟩,
  ⟨35184372088835,8867029256,0,1⟩,
  ⟨35184372088837,8867029256,0,5⟩,
  ⟨35184372088839,8867029256,0,5⟩,
  ⟨35184372088841,8867029256,0,1⟩,
  ⟨35218731827205,8867029256,0,1⟩,
  ⟨35218731827207,8867029256,0,4⟩,
  ⟨35218731827209,8867029256,0,2⟩,
  ⟨36283883716613,8867029256,0,1⟩,
  ⟨36283883716615,8867029256,0,4⟩,
  ⟨36283883716617,8867029256,0,2⟩,
  ⟨36318243454983,8867029256,0,1⟩,
  ⟨36318243454985,8867029256,0,3⟩,
  ⟨2251799813685253,8867029256,0,(-1)⟩,
  ⟨2251799813685255,8867029256,0,(-4)⟩,
  ⟨2251799813685257,8867029256,0,(-2)⟩,
  ⟨2251834173423623,8867029256,0,(-1)⟩,
  ⟨2251834173423625,8867029256,0,(-3)⟩,
  ⟨36028797018963971,8867029256,0,1⟩,
  ⟨36028797018963973,8867029256,0,5⟩,
  ⟨36028797018963975,8867029256,0,4⟩,
  ⟨36029896530591749,8867029256,0,1⟩,
  ⟨36029896530591751,8867029256,0,4⟩,
  ⟨36029896530591753,8867029256,0,2⟩,
  ⟨36063981391052805,8867029256,0,1⟩,
  ⟨36063981391052807,8867029256,0,4⟩,
  ⟨36063981391052809,8867029256,0,2⟩,
  ⟨36065080902680583,8867029256,0,1⟩,
  ⟨36065080902680585,8867029256,0,3⟩,
  ⟨38280596832649223,8867029256,0,(-1)⟩,
  ⟨38280596832649225,8867029256,0,(-3)⟩,
  ⟨1152921504606846979,8867029256,0,1⟩,
  ⟨1152921504606846981,8867029256,0,5⟩,
  ⟨1152921504606846983,8867029256,0,5⟩,
  ⟨1152921538966585349,8867029256,0,1⟩,
  ⟨1152921538966585351,8867029256,0,4⟩,
  ⟨1152921538966585353,8867029256,0,2⟩,
  ⟨1152922604118474757,8867029256,0,1⟩,
  ⟨1152922604118474759,8867029256,0,4⟩,
  ⟨1152922604118474761,8867029256,0,3⟩,
  ⟨1152922638478213127,8867029256,0,1⟩,
  ⟨1152922638478213129,8867029256,0,3⟩,
  ⟨1152922638478213131,8867029256,0,1⟩,
  ⟨1152956688978935813,8867029256,0,1⟩,
  ⟨1152956688978935815,8867029256,0,4⟩,
  ⟨1152956688978935817,8867029256,0,3⟩,
  ⟨1152956723338674183,8867029256,0,1⟩,
  ⟨1152956723338674185,8867029256,0,3⟩,
  ⟨1152956723338674187,8867029256,0,1⟩,
  ⟨1152957788490563591,8867029256,0,1⟩,
  ⟨1152957788490563593,8867029256,0,3⟩,
  ⟨1152957788490563595,8867029256,0,1⟩,
  ⟨1152957822850301961,8867029256,0,1⟩,
  ⟨1152957822850301963,8867029256,0,2⟩,
  ⟨1155173304420532231,8867029256,0,(-1)⟩,
  ⟨1155173304420532233,8867029256,0,(-3)⟩,
  ⟨1155173304420532235,8867029256,0,(-1)⟩,
  ⟨1155173338780270601,8867029256,0,(-1)⟩,
  ⟨1155173338780270603,8867029256,0,(-2)⟩,
  ⟨1188950301625810949,8867029256,0,1⟩,
  ⟨1188950301625810951,8867029256,0,4⟩,
  ⟨1188950301625810953,8867029256,0,2⟩,
  ⟨1188951401137438727,8867029256,0,1⟩,
  ⟨1188951401137438729,8867029256,0,3⟩,
  ⟨1188951401137438731,8867029256,0,1⟩,
  ⟨1188985485997899783,8867029256,0,1⟩,
  ⟨1188985485997899785,8867029256,0,3⟩,
  ⟨1188985485997899787,8867029256,0,1⟩,
  ⟨1188986585509527561,8867029256,0,1⟩,
  ⟨1188986585509527563,8867029256,0,2⟩,
  ⟨1191202101439496201,8867029256,0,(-1)⟩,
  ⟨1191202101439496203,8867029256,0,(-2)⟩,
  ⟨73786976294838206469,8867029256,0,1⟩,
  ⟨73786976294838206471,8867029256,0,4⟩,
  ⟨73786976294838206473,8867029256,0,2⟩,
  ⟨73786977394349834247,8867029256,0,1⟩,
  ⟨73786977394349834249,8867029256,0,3⟩,
  ⟨73786977394349834251,8867029256,0,1⟩,
  ⟨73787011479210295303,8867029256,0,1⟩,
  ⟨73787011479210295305,8867029256,0,3⟩,
  ⟨73787011479210295307,8867029256,0,1⟩,
  ⟨73787012578721923081,8867029256,0,1⟩,
  ⟨73787012578721923083,8867029256,0,2⟩,
  ⟨73789228094651891721,8867029256,0,(-1)⟩,
  ⟨73789228094651891723,8867029256,0,(-2)⟩,
  ⟨1180591620717411303427,8867029256,0,1⟩,
  ⟨1180591620717411303429,8867029256,0,5⟩,
  ⟨1180591620717411303431,8867029256,0,5⟩,
  ⟨1180591620717411303433,8867029256,0,1⟩,
  ⟨1180591620751771041797,8867029256,0,1⟩,
  ⟨1180591620751771041799,8867029256,0,4⟩,
  ⟨1180591620751771041801,8867029256,0,2⟩,
  ⟨1180591621816922931205,8867029256,0,1⟩,
  ⟨1180591621816922931207,8867029256,0,4⟩,
  ⟨1180591621816922931209,8867029256,0,2⟩,
  ⟨1180591621851282669575,8867029256,0,1⟩,
  ⟨1180591621851282669577,8867029256,0,3⟩,
  ⟨1180627649514430267397,8867029256,0,1⟩,
  ⟨1180627649514430267399,8867029256,0,4⟩,
  ⟨1180627649514430267401,8867029256,0,2⟩,
  ⟨1180627650613941895175,8867029256,0,1⟩,
  ⟨1180627650613941895177,8867029256,0,3⟩,
  ⟨1181744542222018150405,8867029256,0,1⟩,
  ⟨1181744542222018150407,8867029256,0,4⟩,
  ⟨1181744542222018150409,8867029256,0,3⟩,
  ⟨1181744542256377888775,8867029256,0,1⟩,
  ⟨1181744542256377888777,8867029256,0,3⟩,
  ⟨1181744542256377888779,8867029256,0,1⟩,
  ⟨1181744543321529778183,8867029256,0,1⟩,
  ⟨1181744543321529778185,8867029256,0,3⟩,
  ⟨1181744543321529778187,8867029256,0,1⟩,
  ⟨1181744543355889516553,8867029256,0,1⟩,
  ⟨1181744543355889516555,8867029256,0,2⟩,
  ⟨1181780571019037114375,8867029256,0,1⟩,
  ⟨1181780571019037114377,8867029256,0,3⟩,
  ⟨1181780571019037114379,8867029256,0,1⟩,
  ⟨1181780572118548742153,8867029256,0,1⟩,
  ⟨1181780572118548742155,8867029256,0,2⟩,
  ⟨1254378597012249509895,8867029256,0,1⟩,
  ⟨1254378597012249509897,8867029256,0,3⟩,
  ⟨1254378597012249509899,8867029256,0,1⟩,
  ⟨1254378598111761137673,8867029256,0,1⟩,
  ⟨1254378598111761137675,8867029256,0,2⟩,
  ⟨37778931862957161709571,8867029256,0,1⟩,
  ⟨37778931862957161709573,8867029256,0,5⟩,
  ⟨37778931862957161709575,8867029256,0,5⟩,
  ⟨37778931862991521447941,8867029256,0,1⟩,
  ⟨37778931862991521447943,8867029256,0,4⟩,
  ⟨37778931862991521447945,8867029256,0,2⟩,
  ⟨37778931864056673337349,8867029256,0,1⟩,
  ⟨37778931864056673337351,8867029256,0,4⟩,
  ⟨37778931864056673337353,8867029256,0,3⟩,
  ⟨37778931864091033075719,8867029256,0,1⟩,
  ⟨37778931864091033075721,8867029256,0,3⟩,
  ⟨37778931864091033075723,8867029256,0,1⟩,
  ⟨37778931898141533798405,8867029256,0,1⟩,
  ⟨37778931898141533798407,8867029256,0,4⟩,
  ⟨37778931898141533798409,8867029256,0,3⟩,
  ⟨37778931898175893536775,8867029256,0,1⟩,
  ⟨37778931898175893536777,8867029256,0,3⟩,
  ⟨37778931898175893536779,8867029256,0,1⟩,
  ⟨37778931899241045426183,8867029256,0,1⟩,
  ⟨37778931899241045426185,8867029256,0,3⟩,
  ⟨37778931899241045426187,8867029256,0,1⟩,
  ⟨37778931899275405164553,8867029256,0,1⟩,
  ⟨37778931899275405164555,8867029256,0,2⟩,
  ⟨37778934114756975394823,8867029256,0,(-1)⟩,
  ⟨37778934114756975394825,8867029256,0,(-3)⟩,
  ⟨37778934114756975394827,8867029256,0,(-1)⟩,
  ⟨37778934114791335133193,8867029256,0,(-1)⟩,
  ⟨37778934114791335133195,8867029256,0,(-2)⟩,
  ⟨37778967891754180673541,8867029256,0,1⟩,
  ⟨37778967891754180673543,8867029256,0,4⟩,
  ⟨37778967891754180673545,8867029256,0,2⟩,
  ⟨37778967892853692301319,8867029256,0,1⟩,
  ⟨37778967892853692301321,8867029256,0,3⟩,
  ⟨37778967892853692301323,8867029256,0,1⟩,
  ⟨37778967926938552762375,8867029256,0,1⟩,
  ⟨37778967926938552762377,8867029256,0,3⟩,
  ⟨37778967926938552762379,8867029256,0,1⟩,
  ⟨37778967928038064390153,8867029256,0,1⟩,
  ⟨37778967928038064390155,8867029256,0,2⟩,
  ⟨37778970143553994358793,8867029256,0,(-1)⟩,
  ⟨37778970143553994358795,8867029256,0,(-2)⟩,
  ⟨38959523483674573012997,8867029256,0,1⟩,
  ⟨38959523483674573012999,8867029256,0,4⟩,
  ⟨38959523483674573013001,8867029256,0,3⟩,
  ⟨38959523483708932751367,8867029256,0,1⟩,
  ⟨38959523483708932751369,8867029256,0,3⟩,
  ⟨38959523483708932751371,8867029256,0,1⟩,
  ⟨38959523484774084640775,8867029256,0,1⟩,
  ⟨38959523484774084640777,8867029256,0,3⟩,
  ⟨38959523484774084640779,8867029256,0,1⟩,
  ⟨38959523484808444379145,8867029256,0,1⟩,
  ⟨38959523484808444379147,8867029256,0,2⟩,
  ⟨38959559512471591976967,8867029256,0,1⟩,
  ⟨38959559512471591976969,8867029256,0,3⟩,
  ⟨38959559512471591976971,8867029256,0,1⟩,
  ⟨38959559513571103604745,8867029256,0,1⟩,
  ⟨38959559513571103604747,8867029256,0,2⟩,
  ⟨2417851639229258349412357,8867029256,0,1⟩,
  ⟨2417851639229258349412359,8867029256,0,4⟩,
  ⟨2417851639229258349412361,8867029256,0,3⟩,
  ⟨2417851639229292709150727,8867029256,0,1⟩,
  ⟨2417851639229292709150729,8867029256,0,3⟩,
  ⟨2417851639229292709150731,8867029256,0,1⟩,
  ⟨2417851639230357861040135,8867029256,0,1⟩,
  ⟨2417851639230357861040137,8867029256,0,3⟩,
  ⟨2417851639230357861040139,8867029256,0,1⟩,
  ⟨2417851639230392220778505,8867029256,0,1⟩,
  ⟨2417851639230392220778507,8867029256,0,2⟩,
  ⟨2417851675258055368376327,8867029256,0,1⟩,
  ⟨2417851675258055368376329,8867029256,0,3⟩,
  ⟨2417851675258055368376331,8867029256,0,1⟩,
  ⟨2417851675259154880004105,8867029256,0,1⟩,
  ⟨2417851675259154880004107,8867029256,0,2⟩,
  ⟨1125899906842629,8868077832,0,1⟩,
  ⟨1125899906842631,8868077832,0,3⟩,
  ⟨1125899906842633,8868077832,0,1⟩,
  ⟨1125934266580999,8868077832,0,1⟩,
  ⟨1125934266581001,8868077832,0,2⟩,
  ⟨37154696925806599,8868077832,0,1⟩,
  ⟨37154696925806601,8868077832,0,2⟩,
  ⟨1154047404513689607,8868077832,0,1⟩,
  ⟨1154047404513689609,8868077832,0,2⟩,
  ⟨1154047438873427977,8868077832,0,1⟩,
  ⟨1154047438873427979,8868077832,0,1⟩,
  ⟨1190076201532653577,8868077832,0,1⟩,
  ⟨1190076201532653579,8868077832,0,1⟩,
  ⟨73788102194745049097,8868077832,0,1⟩,
  ⟨73788102194745049099,8868077832,0,1⟩,
  ⟨37778932988857068552199,8868077832,0,1⟩,
  ⟨37778932988857068552201,8868077832,0,2⟩,
  ⟨37778932988891428290569,8868077832,0,1⟩,
  ⟨37778932988891428290571,8868077832,0,1⟩,
  ⟨37778969017654087516169,8868077832,0,1⟩,
  ⟨37778969017654087516171,8868077832,0,1⟩,
  ⟨36894614047325945866,8899535112,0,1⟩,
  ⟨36893488147419103238,8900583688,0,1⟩,
  ⟨36893488147419103240,8900583688,0,2⟩,
  ⟨36893489246930731016,8900583688,0,1⟩,
  ⟨36893489246930731018,8900583688,0,1⟩,
  ⟨36893523331791192072,8900583688,0,1⟩,
  ⟨36893523331791192074,8900583688,0,1⟩,
  ⟨36893524431302819850,8900583688,0,1⟩,
  ⟨36895739947232788490,8900583688,0,(-1)⟩,
  ⟨1217485108864830406664,8900583688,0,1⟩,
  ⟨1217485108864830406666,8900583688,0,1⟩,
  ⟨1217485109964342034442,8900583688,0,1⟩,
  ⟨36894614047325945866,8901632264,0,1⟩,
  ⟨1208962713102776593809417,9907216648,0,1⟩,
  ⟨1208962713103876105437195,9907216648,0,1⟩,
  ⟨1208962714228676500652043,9908265224,0,1⟩,
  ⟨1208925819614629174706182,9940771080,0,1⟩,
  ⟨1208925819614629174706184,9940771080,0,1⟩,
  ⟨1208925819614663534444552,9940771080,0,1⟩,
  ⟨1208925819615728686333960,9940771080,0,1⟩,
  ⟨1208925819615728686333962,9940771080,0,1⟩,
  ⟨1208925819615763046072330,9940771080,0,1⟩,
  ⟨1208925855643426193670152,9940771080,0,1⟩,
  ⟨1208925855644525705297930,9940771080,0,1⟩,
  ⟨1208925820740529081548808,9941819656,0,1⟩,
  ⟨1208925820740529081548810,9941819656,0,1⟩,
  ⟨1208925820740563441287178,9941819656,0,1⟩,
  ⟨1208925856769326100512778,9941819656,0,1⟩],[21, 0, 19, 0, 0, 0, 0, 0],false⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathAFirstSlackPureMemoNode24 : PureFullMemoNode := ⟨[0, 2, 3, 4, 7, 9, 10, 11],[1, 2, 3, 4, 8, 9, 10, 11],[⟨1208925819614629174706183,7793320200,(-1),0⟩,
  ⟨1208925819614629174706185,7793320200,(-1),0⟩,
  ⟨1208925819614663534444553,7793320200,(-1),0⟩,
  ⟨1208925855643426193670153,7793320200,(-1),0⟩,
  ⟨1208962713102776593809418,7826874632,(-1),0⟩,
  ⟨36893488147419103239,8833507592,(-1),0⟩,
  ⟨36893488147419103241,8833507592,(-1),0⟩,
  ⟨36893523331791192073,8833507592,(-1),0⟩,
  ⟨1217485108864830406665,8833507592,(-1),0⟩,
  ⟨2,8867062024,(-1),0⟩,
  ⟨4,8867062024,(-5),0⟩,
  ⟨6,8867062024,(-5),0⟩,
  ⟨8,8867062024,(-1),0⟩,
  ⟨34359738372,8867062024,(-1),0⟩,
  ⟨34359738374,8867062024,(-4),0⟩,
  ⟨34359738376,8867062024,(-2),0⟩,
  ⟨35184372088836,8867062024,(-1),0⟩,
  ⟨35184372088838,8867062024,(-4),0⟩,
  ⟨35184372088840,8867062024,(-2),0⟩,
  ⟨35218731827206,8867062024,(-1),0⟩,
  ⟨35218731827208,8867062024,(-3),0⟩,
  ⟨36028797018963972,8867062024,(-1),0⟩,
  ⟨36028797018963974,8867062024,(-4),0⟩,
  ⟨36028797018963976,8867062024,(-2),0⟩,
  ⟨36063981391052806,8867062024,(-1),0⟩,
  ⟨36063981391052808,8867062024,(-3),0⟩,
  ⟨1152921504606846980,8867062024,(-1),0⟩,
  ⟨1152921504606846982,8867062024,(-4),0⟩,
  ⟨1152921504606846984,8867062024,(-3),0⟩,
  ⟨1152921538966585350,8867062024,(-1),0⟩,
  ⟨1152921538966585352,8867062024,(-3),0⟩,
  ⟨1152921538966585354,8867062024,(-1),0⟩,
  ⟨1152956688978935814,8867062024,(-1),0⟩,
  ⟨1152956688978935816,8867062024,(-3),0⟩,
  ⟨1152956688978935818,8867062024,(-1),0⟩,
  ⟨1152956723338674184,8867062024,(-1),0⟩,
  ⟨1152956723338674186,8867062024,(-2),0⟩,
  ⟨1188950301625810950,8867062024,(-1),0⟩,
  ⟨1188950301625810952,8867062024,(-3),0⟩,
  ⟨1188950301625810954,8867062024,(-1),0⟩,
  ⟨1188985485997899784,8867062024,(-1),0⟩,
  ⟨1188985485997899786,8867062024,(-2),0⟩,
  ⟨73786976294838206470,8867062024,(-1),0⟩,
  ⟨73786976294838206472,8867062024,(-3),0⟩,
  ⟨73786976294838206474,8867062024,(-1),0⟩,
  ⟨73787011479210295304,8867062024,(-1),0⟩,
  ⟨73787011479210295306,8867062024,(-2),0⟩,
  ⟨1180591620717411303428,8867062024,(-1),0⟩,
  ⟨1180591620717411303430,8867062024,(-4),0⟩,
  ⟨1180591620717411303432,8867062024,(-2),0⟩,
  ⟨1180591620751771041798,8867062024,(-1),0⟩,
  ⟨1180591620751771041800,8867062024,(-3),0⟩,
  ⟨1180627649514430267398,8867062024,(-1),0⟩,
  ⟨1180627649514430267400,8867062024,(-3),0⟩,
  ⟨1181744542222018150406,8867062024,(-1),0⟩,
  ⟨1181744542222018150408,8867062024,(-3),0⟩,
  ⟨1181744542222018150410,8867062024,(-1),0⟩,
  ⟨1181744542256377888776,8867062024,(-1),0⟩,
  ⟨1181744542256377888778,8867062024,(-2),0⟩,
  ⟨1181780571019037114376,8867062024,(-1),0⟩,
  ⟨1181780571019037114378,8867062024,(-2),0⟩,
  ⟨1254378597012249509896,8867062024,(-1),0⟩,
  ⟨1254378597012249509898,8867062024,(-2),0⟩,
  ⟨37778931862957161709572,8867062024,(-1),0⟩,
  ⟨37778931862957161709574,8867062024,(-4),0⟩,
  ⟨37778931862957161709576,8867062024,(-3),0⟩,
  ⟨37778931862991521447942,8867062024,(-1),0⟩,
  ⟨37778931862991521447944,8867062024,(-3),0⟩,
  ⟨37778931862991521447946,8867062024,(-1),0⟩,
  ⟨37778931898141533798406,8867062024,(-1),0⟩,
  ⟨37778931898141533798408,8867062024,(-3),0⟩,
  ⟨37778931898141533798410,8867062024,(-1),0⟩,
  ⟨37778931898175893536776,8867062024,(-1),0⟩,
  ⟨37778931898175893536778,8867062024,(-2),0⟩,
  ⟨37778967891754180673542,8867062024,(-1),0⟩,
  ⟨37778967891754180673544,8867062024,(-3),0⟩,
  ⟨37778967891754180673546,8867062024,(-1),0⟩,
  ⟨37778967926938552762376,8867062024,(-1),0⟩,
  ⟨37778967926938552762378,8867062024,(-2),0⟩,
  ⟨38959523483674573012998,8867062024,(-1),0⟩,
  ⟨38959523483674573013000,8867062024,(-3),0⟩,
  ⟨38959523483674573013002,8867062024,(-1),0⟩,
  ⟨38959523483708932751368,8867062024,(-1),0⟩,
  ⟨38959523483708932751370,8867062024,(-2),0⟩,
  ⟨38959559512471591976968,8867062024,(-1),0⟩,
  ⟨38959559512471591976970,8867062024,(-2),0⟩,
  ⟨2417851639229258349412358,8867062024,(-1),0⟩,
  ⟨2417851639229258349412360,8867062024,(-3),0⟩,
  ⟨2417851639229258349412362,8867062024,(-1),0⟩,
  ⟨2417851639229292709150728,8867062024,(-1),0⟩,
  ⟨2417851639229292709150730,8867062024,(-2),0⟩,
  ⟨2417851675258055368376328,8867062024,(-1),0⟩,
  ⟨2417851675258055368376330,8867062024,(-2),0⟩,
  ⟨36893488147419103239,8900616456,(-1),0⟩,
  ⟨36893488147419103241,8900616456,(-1),0⟩,
  ⟨36893523331791192073,8900616456,(-1),0⟩,
  ⟨1217485108864830406665,8900616456,(-1),0⟩,
  ⟨1208962713102776593809418,9907249416,(-1),0⟩,
  ⟨1208925819614629174706183,9940803848,(-1),0⟩,
  ⟨1208925819614629174706185,9940803848,(-1),0⟩,
  ⟨1208925819614663534444553,9940803848,(-1),0⟩,
  ⟨1208925855643426193670153,9940803848,(-1),0⟩],[22, 0, 20, 0, 18, 0, 0, 0],false⟩
def pathAFirstSlackPureMemoNode25 : PureFullMemoNode := ⟨[2, 3, 4, 7, 8, 9, 10, 11],[0, 2, 3, 4, 7, 9, 10, 11],[⟨1208925820740529081548808,7792238856,0,1⟩,
  ⟨1208925820740529081548810,7792238856,0,1⟩,
  ⟨1208925820740563441287178,7792238856,0,1⟩,
  ⟨1208925856769326100512778,7792238856,0,1⟩,
  ⟨1208925819614629174706182,7793287432,0,1⟩,
  ⟨1208925819614629174706184,7793287432,0,1⟩,
  ⟨1208925819614663534444552,7793287432,0,1⟩,
  ⟨1208925819615728686333960,7793287432,0,1⟩,
  ⟨1208925819615728686333962,7793287432,0,1⟩,
  ⟨1208925819615763046072330,7793287432,0,1⟩,
  ⟨1208925855643426193670152,7793287432,0,1⟩,
  ⟨1208925855644525705297930,7793287432,0,1⟩,
  ⟨1208962714228676500652043,7825793288,0,1⟩,
  ⟨1208962713102776593809417,7826841864,0,1⟩,
  ⟨1208962713103876105437195,7826841864,0,1⟩,
  ⟨36894614047325945866,8832426248,0,1⟩,
  ⟨36893488147419103240,8833442056,0,1⟩,
  ⟨36893523331791192074,8833442056,0,1⟩,
  ⟨1217485108864830406666,8833442056,0,1⟩,
  ⟨36893488147419103238,8833474824,0,1⟩,
  ⟨36893488147419103240,8833474824,0,2⟩,
  ⟨36893489246930731016,8833474824,0,1⟩,
  ⟨36893489246930731018,8833474824,0,1⟩,
  ⟨36893523331791192072,8833474824,0,1⟩,
  ⟨36893523331791192074,8833474824,0,1⟩,
  ⟨36893524431302819850,8833474824,0,1⟩,
  ⟨36895739947232788490,8833474824,0,(-1)⟩,
  ⟨1217485108864830406664,8833474824,0,1⟩,
  ⟨1217485108864830406666,8833474824,0,1⟩,
  ⟨1217485109964342034442,8833474824,0,1⟩,
  ⟨36894614047325945866,8834490632,0,1⟩,
  ⟨36894614047325945866,8834523400,0,1⟩,
  ⟨1125899906842629,8865980680,0,1⟩,
  ⟨1125899906842631,8865980680,0,3⟩,
  ⟨1125899906842633,8865980680,0,1⟩,
  ⟨1125934266580999,8865980680,0,1⟩,
  ⟨1125934266581001,8865980680,0,2⟩,
  ⟨37154696925806599,8865980680,0,1⟩,
  ⟨37154696925806601,8865980680,0,2⟩,
  ⟨1154047404513689607,8865980680,0,1⟩,
  ⟨1154047404513689609,8865980680,0,2⟩,
  ⟨1154047438873427977,8865980680,0,1⟩,
  ⟨1154047438873427979,8865980680,0,1⟩,
  ⟨1190076201532653577,8865980680,0,1⟩,
  ⟨1190076201532653579,8865980680,0,1⟩,
  ⟨73788102194745049097,8865980680,0,1⟩,
  ⟨73788102194745049099,8865980680,0,1⟩,
  ⟨37778932988857068552199,8865980680,0,1⟩,
  ⟨37778932988857068552201,8865980680,0,2⟩,
  ⟨37778932988891428290569,8865980680,0,1⟩,
  ⟨37778932988891428290571,8865980680,0,1⟩,
  ⟨37778969017654087516169,8865980680,0,1⟩,
  ⟨37778969017654087516171,8865980680,0,1⟩,
  ⟨5,8866996488,0,1⟩,
  ⟨34359738375,8866996488,0,1⟩,
  ⟨35184372088839,8866996488,0,1⟩,
  ⟨35218731827209,8866996488,0,1⟩,
  ⟨36028797018963975,8866996488,0,1⟩,
  ⟨36063981391052809,8866996488,0,1⟩,
  ⟨1152921504606846983,8866996488,0,1⟩,
  ⟨1152921538966585353,8866996488,0,1⟩,
  ⟨1152956688978935817,8866996488,0,1⟩,
  ⟨1152956723338674187,8866996488,0,1⟩,
  ⟨1188950301625810953,8866996488,0,1⟩,
  ⟨1188985485997899787,8866996488,0,1⟩,
  ⟨73786976294838206473,8866996488,0,1⟩,
  ⟨73787011479210295307,8866996488,0,1⟩,
  ⟨1180591620717411303431,8866996488,0,1⟩,
  ⟨1180591620751771041801,8866996488,0,1⟩,
  ⟨1180627649514430267401,8866996488,0,1⟩,
  ⟨1181744542222018150409,8866996488,0,1⟩,
  ⟨1181744542256377888779,8866996488,0,1⟩,
  ⟨1181780571019037114379,8866996488,0,1⟩,
  ⟨1254378597012249509899,8866996488,0,1⟩,
  ⟨37778931862957161709575,8866996488,0,1⟩,
  ⟨37778931862991521447945,8866996488,0,1⟩,
  ⟨37778931898141533798409,8866996488,0,1⟩,
  ⟨37778931898175893536779,8866996488,0,1⟩,
  ⟨37778967891754180673545,8866996488,0,1⟩,
  ⟨37778967926938552762379,8866996488,0,1⟩,
  ⟨38959523483674573013001,8866996488,0,1⟩,
  ⟨38959523483708932751371,8866996488,0,1⟩,
  ⟨38959559512471591976971,8866996488,0,1⟩,
  ⟨2417851639229258349412361,8866996488,0,1⟩,
  ⟨2417851639229292709150731,8866996488,0,1⟩,
  ⟨2417851675258055368376331,8866996488,0,1⟩,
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
  ⟨1099511627785,8867029256,0,1⟩,
  ⟨1133871366149,8867029256,0,1⟩,
  ⟨1133871366151,8867029256,0,4⟩,
  ⟨1133871366153,8867029256,0,2⟩,
  ⟨35184372088835,8867029256,0,1⟩,
  ⟨35184372088837,8867029256,0,5⟩,
  ⟨35184372088839,8867029256,0,5⟩,
  ⟨35184372088841,8867029256,0,1⟩,
  ⟨35218731827205,8867029256,0,1⟩,
  ⟨35218731827207,8867029256,0,4⟩,
  ⟨35218731827209,8867029256,0,2⟩,
  ⟨36283883716613,8867029256,0,1⟩,
  ⟨36283883716615,8867029256,0,4⟩,
  ⟨36283883716617,8867029256,0,2⟩,
  ⟨36318243454983,8867029256,0,1⟩,
  ⟨36318243454985,8867029256,0,3⟩,
  ⟨2251799813685253,8867029256,0,(-1)⟩,
  ⟨2251799813685255,8867029256,0,(-4)⟩,
  ⟨2251799813685257,8867029256,0,(-2)⟩,
  ⟨2251834173423623,8867029256,0,(-1)⟩,
  ⟨2251834173423625,8867029256,0,(-3)⟩,
  ⟨36028797018963971,8867029256,0,1⟩,
  ⟨36028797018963973,8867029256,0,5⟩,
  ⟨36028797018963975,8867029256,0,4⟩,
  ⟨36029896530591749,8867029256,0,1⟩,
  ⟨36029896530591751,8867029256,0,4⟩,
  ⟨36029896530591753,8867029256,0,2⟩,
  ⟨36063981391052805,8867029256,0,1⟩,
  ⟨36063981391052807,8867029256,0,4⟩,
  ⟨36063981391052809,8867029256,0,2⟩,
  ⟨36065080902680583,8867029256,0,1⟩,
  ⟨36065080902680585,8867029256,0,3⟩,
  ⟨38280596832649223,8867029256,0,(-1)⟩,
  ⟨38280596832649225,8867029256,0,(-3)⟩,
  ⟨1152921504606846979,8867029256,0,1⟩,
  ⟨1152921504606846981,8867029256,0,5⟩,
  ⟨1152921504606846983,8867029256,0,5⟩,
  ⟨1152921538966585349,8867029256,0,1⟩,
  ⟨1152921538966585351,8867029256,0,4⟩,
  ⟨1152921538966585353,8867029256,0,2⟩,
  ⟨1152922604118474757,8867029256,0,1⟩,
  ⟨1152922604118474759,8867029256,0,4⟩,
  ⟨1152922604118474761,8867029256,0,3⟩,
  ⟨1152922638478213127,8867029256,0,1⟩,
  ⟨1152922638478213129,8867029256,0,3⟩,
  ⟨1152922638478213131,8867029256,0,1⟩,
  ⟨1152956688978935813,8867029256,0,1⟩,
  ⟨1152956688978935815,8867029256,0,4⟩,
  ⟨1152956688978935817,8867029256,0,3⟩,
  ⟨1152956723338674183,8867029256,0,1⟩,
  ⟨1152956723338674185,8867029256,0,3⟩,
  ⟨1152956723338674187,8867029256,0,1⟩,
  ⟨1152957788490563591,8867029256,0,1⟩,
  ⟨1152957788490563593,8867029256,0,3⟩,
  ⟨1152957788490563595,8867029256,0,1⟩,
  ⟨1152957822850301961,8867029256,0,1⟩,
  ⟨1152957822850301963,8867029256,0,2⟩,
  ⟨1155173304420532231,8867029256,0,(-1)⟩,
  ⟨1155173304420532233,8867029256,0,(-3)⟩,
  ⟨1155173304420532235,8867029256,0,(-1)⟩,
  ⟨1155173338780270601,8867029256,0,(-1)⟩,
  ⟨1155173338780270603,8867029256,0,(-2)⟩,
  ⟨1188950301625810949,8867029256,0,1⟩,
  ⟨1188950301625810951,8867029256,0,4⟩,
  ⟨1188950301625810953,8867029256,0,2⟩,
  ⟨1188951401137438727,8867029256,0,1⟩,
  ⟨1188951401137438729,8867029256,0,3⟩,
  ⟨1188951401137438731,8867029256,0,1⟩,
  ⟨1188985485997899783,8867029256,0,1⟩,
  ⟨1188985485997899785,8867029256,0,3⟩,
  ⟨1188985485997899787,8867029256,0,1⟩,
  ⟨1188986585509527561,8867029256,0,1⟩,
  ⟨1188986585509527563,8867029256,0,2⟩,
  ⟨1191202101439496201,8867029256,0,(-1)⟩,
  ⟨1191202101439496203,8867029256,0,(-2)⟩,
  ⟨73786976294838206469,8867029256,0,1⟩,
  ⟨73786976294838206471,8867029256,0,4⟩,
  ⟨73786976294838206473,8867029256,0,2⟩,
  ⟨73786977394349834247,8867029256,0,1⟩,
  ⟨73786977394349834249,8867029256,0,3⟩,
  ⟨73786977394349834251,8867029256,0,1⟩,
  ⟨73787011479210295303,8867029256,0,1⟩,
  ⟨73787011479210295305,8867029256,0,3⟩,
  ⟨73787011479210295307,8867029256,0,1⟩,
  ⟨73787012578721923081,8867029256,0,1⟩,
  ⟨73787012578721923083,8867029256,0,2⟩,
  ⟨73789228094651891721,8867029256,0,(-1)⟩,
  ⟨73789228094651891723,8867029256,0,(-2)⟩,
  ⟨1180591620717411303427,8867029256,0,1⟩,
  ⟨1180591620717411303429,8867029256,0,5⟩,
  ⟨1180591620717411303431,8867029256,0,5⟩,
  ⟨1180591620717411303433,8867029256,0,1⟩,
  ⟨1180591620751771041797,8867029256,0,1⟩,
  ⟨1180591620751771041799,8867029256,0,4⟩,
  ⟨1180591620751771041801,8867029256,0,2⟩,
  ⟨1180591621816922931205,8867029256,0,1⟩,
  ⟨1180591621816922931207,8867029256,0,4⟩,
  ⟨1180591621816922931209,8867029256,0,2⟩,
  ⟨1180591621851282669575,8867029256,0,1⟩,
  ⟨1180591621851282669577,8867029256,0,3⟩,
  ⟨1180627649514430267397,8867029256,0,1⟩,
  ⟨1180627649514430267399,8867029256,0,4⟩,
  ⟨1180627649514430267401,8867029256,0,2⟩,
  ⟨1180627650613941895175,8867029256,0,1⟩,
  ⟨1180627650613941895177,8867029256,0,3⟩,
  ⟨1181744542222018150405,8867029256,0,1⟩,
  ⟨1181744542222018150407,8867029256,0,4⟩,
  ⟨1181744542222018150409,8867029256,0,3⟩,
  ⟨1181744542256377888775,8867029256,0,1⟩,
  ⟨1181744542256377888777,8867029256,0,3⟩,
  ⟨1181744542256377888779,8867029256,0,1⟩,
  ⟨1181744543321529778183,8867029256,0,1⟩,
  ⟨1181744543321529778185,8867029256,0,3⟩,
  ⟨1181744543321529778187,8867029256,0,1⟩,
  ⟨1181744543355889516553,8867029256,0,1⟩,
  ⟨1181744543355889516555,8867029256,0,2⟩,
  ⟨1181780571019037114375,8867029256,0,1⟩,
  ⟨1181780571019037114377,8867029256,0,3⟩,
  ⟨1181780571019037114379,8867029256,0,1⟩,
  ⟨1181780572118548742153,8867029256,0,1⟩,
  ⟨1181780572118548742155,8867029256,0,2⟩,
  ⟨1254378597012249509895,8867029256,0,1⟩,
  ⟨1254378597012249509897,8867029256,0,3⟩,
  ⟨1254378597012249509899,8867029256,0,1⟩,
  ⟨1254378598111761137673,8867029256,0,1⟩,
  ⟨1254378598111761137675,8867029256,0,2⟩,
  ⟨37778931862957161709571,8867029256,0,1⟩,
  ⟨37778931862957161709573,8867029256,0,5⟩,
  ⟨37778931862957161709575,8867029256,0,5⟩,
  ⟨37778931862991521447941,8867029256,0,1⟩,
  ⟨37778931862991521447943,8867029256,0,4⟩,
  ⟨37778931862991521447945,8867029256,0,2⟩,
  ⟨37778931864056673337349,8867029256,0,1⟩,
  ⟨37778931864056673337351,8867029256,0,4⟩,
  ⟨37778931864056673337353,8867029256,0,3⟩,
  ⟨37778931864091033075719,8867029256,0,1⟩,
  ⟨37778931864091033075721,8867029256,0,3⟩,
  ⟨37778931864091033075723,8867029256,0,1⟩,
  ⟨37778931898141533798405,8867029256,0,1⟩,
  ⟨37778931898141533798407,8867029256,0,4⟩,
  ⟨37778931898141533798409,8867029256,0,3⟩,
  ⟨37778931898175893536775,8867029256,0,1⟩,
  ⟨37778931898175893536777,8867029256,0,3⟩,
  ⟨37778931898175893536779,8867029256,0,1⟩,
  ⟨37778931899241045426183,8867029256,0,1⟩,
  ⟨37778931899241045426185,8867029256,0,3⟩,
  ⟨37778931899241045426187,8867029256,0,1⟩,
  ⟨37778931899275405164553,8867029256,0,1⟩,
  ⟨37778931899275405164555,8867029256,0,2⟩,
  ⟨37778934114756975394823,8867029256,0,(-1)⟩,
  ⟨37778934114756975394825,8867029256,0,(-3)⟩,
  ⟨37778934114756975394827,8867029256,0,(-1)⟩,
  ⟨37778934114791335133193,8867029256,0,(-1)⟩,
  ⟨37778934114791335133195,8867029256,0,(-2)⟩,
  ⟨37778967891754180673541,8867029256,0,1⟩,
  ⟨37778967891754180673543,8867029256,0,4⟩,
  ⟨37778967891754180673545,8867029256,0,2⟩,
  ⟨37778967892853692301319,8867029256,0,1⟩,
  ⟨37778967892853692301321,8867029256,0,3⟩,
  ⟨37778967892853692301323,8867029256,0,1⟩,
  ⟨37778967926938552762375,8867029256,0,1⟩,
  ⟨37778967926938552762377,8867029256,0,3⟩,
  ⟨37778967926938552762379,8867029256,0,1⟩,
  ⟨37778967928038064390153,8867029256,0,1⟩,
  ⟨37778967928038064390155,8867029256,0,2⟩,
  ⟨37778970143553994358793,8867029256,0,(-1)⟩,
  ⟨37778970143553994358795,8867029256,0,(-2)⟩,
  ⟨38959523483674573012997,8867029256,0,1⟩,
  ⟨38959523483674573012999,8867029256,0,4⟩,
  ⟨38959523483674573013001,8867029256,0,3⟩,
  ⟨38959523483708932751367,8867029256,0,1⟩,
  ⟨38959523483708932751369,8867029256,0,3⟩,
  ⟨38959523483708932751371,8867029256,0,1⟩,
  ⟨38959523484774084640775,8867029256,0,1⟩,
  ⟨38959523484774084640777,8867029256,0,3⟩,
  ⟨38959523484774084640779,8867029256,0,1⟩,
  ⟨38959523484808444379145,8867029256,0,1⟩,
  ⟨38959523484808444379147,8867029256,0,2⟩,
  ⟨38959559512471591976967,8867029256,0,1⟩,
  ⟨38959559512471591976969,8867029256,0,3⟩,
  ⟨38959559512471591976971,8867029256,0,1⟩,
  ⟨38959559513571103604745,8867029256,0,1⟩,
  ⟨38959559513571103604747,8867029256,0,2⟩,
  ⟨2417851639229258349412357,8867029256,0,1⟩,
  ⟨2417851639229258349412359,8867029256,0,4⟩,
  ⟨2417851639229258349412361,8867029256,0,3⟩,
  ⟨2417851639229292709150727,8867029256,0,1⟩,
  ⟨2417851639229292709150729,8867029256,0,3⟩,
  ⟨2417851639229292709150731,8867029256,0,1⟩,
  ⟨2417851639230357861040135,8867029256,0,1⟩,
  ⟨2417851639230357861040137,8867029256,0,3⟩,
  ⟨2417851639230357861040139,8867029256,0,1⟩,
  ⟨2417851639230392220778505,8867029256,0,1⟩,
  ⟨2417851639230392220778507,8867029256,0,2⟩,
  ⟨2417851675258055368376327,8867029256,0,1⟩,
  ⟨2417851675258055368376329,8867029256,0,3⟩,
  ⟨2417851675258055368376331,8867029256,0,1⟩,
  ⟨2417851675259154880004105,8867029256,0,1⟩,
  ⟨2417851675259154880004107,8867029256,0,2⟩,
  ⟨1125899906842631,8868045064,0,1⟩,
  ⟨1125934266581001,8868045064,0,1⟩,
  ⟨37154696925806601,8868045064,0,1⟩,
  ⟨1154047404513689609,8868045064,0,1⟩,
  ⟨1154047438873427979,8868045064,0,1⟩,
  ⟨1190076201532653579,8868045064,0,1⟩,
  ⟨73788102194745049099,8868045064,0,1⟩,
  ⟨37778932988857068552201,8868045064,0,1⟩,
  ⟨37778932988891428290571,8868045064,0,1⟩,
  ⟨37778969017654087516171,8868045064,0,1⟩,
  ⟨1125899906842629,8868077832,0,1⟩,
  ⟨1125899906842631,8868077832,0,3⟩,
  ⟨1125899906842633,8868077832,0,1⟩,
  ⟨1125934266580999,8868077832,0,1⟩,
  ⟨1125934266581001,8868077832,0,2⟩,
  ⟨37154696925806599,8868077832,0,1⟩,
  ⟨37154696925806601,8868077832,0,2⟩,
  ⟨1154047404513689607,8868077832,0,1⟩,
  ⟨1154047404513689609,8868077832,0,2⟩,
  ⟨1154047438873427977,8868077832,0,1⟩,
  ⟨1154047438873427979,8868077832,0,1⟩,
  ⟨1190076201532653577,8868077832,0,1⟩,
  ⟨1190076201532653579,8868077832,0,1⟩,
  ⟨73788102194745049097,8868077832,0,1⟩,
  ⟨73788102194745049099,8868077832,0,1⟩,
  ⟨37778932988857068552199,8868077832,0,1⟩,
  ⟨37778932988857068552201,8868077832,0,2⟩,
  ⟨37778932988891428290569,8868077832,0,1⟩,
  ⟨37778932988891428290571,8868077832,0,1⟩,
  ⟨37778969017654087516169,8868077832,0,1⟩,
  ⟨37778969017654087516171,8868077832,0,1⟩,
  ⟨36894614047325945866,8899535112,0,1⟩,
  ⟨36893488147419103238,8900583688,0,1⟩,
  ⟨36893488147419103240,8900583688,0,2⟩,
  ⟨36893489246930731016,8900583688,0,1⟩,
  ⟨36893489246930731018,8900583688,0,1⟩,
  ⟨36893523331791192072,8900583688,0,1⟩,
  ⟨36893523331791192074,8900583688,0,1⟩,
  ⟨36893524431302819850,8900583688,0,1⟩,
  ⟨36895739947232788490,8900583688,0,(-1)⟩,
  ⟨1217485108864830406664,8900583688,0,1⟩,
  ⟨1217485108864830406666,8900583688,0,1⟩,
  ⟨1217485109964342034442,8900583688,0,1⟩,
  ⟨36894614047325945866,8901632264,0,1⟩,
  ⟨1208962713102776593809417,9907183880,0,(-1)⟩,
  ⟨1208962713102776593809417,9907216648,0,1⟩,
  ⟨1208962713103876105437195,9907216648,0,1⟩,
  ⟨1208962714228676500652041,9908232456,0,1⟩,
  ⟨1208962714228676500652043,9908232456,0,1⟩,
  ⟨1208962714228676500652043,9908265224,0,1⟩,
  ⟨1208925819614629174706184,9940738312,0,1⟩,
  ⟨1208925819614663534444554,9940738312,0,1⟩,
  ⟨1208925855643426193670154,9940738312,0,1⟩,
  ⟨1208925819614629174706182,9940771080,0,1⟩,
  ⟨1208925819614629174706184,9940771080,0,1⟩,
  ⟨1208925819614663534444552,9940771080,0,1⟩,
  ⟨1208925819615728686333960,9940771080,0,1⟩,
  ⟨1208925819615728686333962,9940771080,0,1⟩,
  ⟨1208925819615763046072330,9940771080,0,1⟩,
  ⟨1208925855643426193670152,9940771080,0,1⟩,
  ⟨1208925855644525705297930,9940771080,0,1⟩,
  ⟨1208925820740529081548808,9941786888,0,(-1)⟩,
  ⟨1208925820740563441287178,9941786888,0,(-1)⟩,
  ⟨1208925856769326100512778,9941786888,0,(-1)⟩,
  ⟨1208925820740529081548808,9941819656,0,1⟩,
  ⟨1208925820740529081548810,9941819656,0,1⟩,
  ⟨1208925820740563441287178,9941819656,0,1⟩,
  ⟨1208925856769326100512778,9941819656,0,1⟩],[21, 0, 0, 0, 17, 0, 0, 0],false⟩
def pathAFirstSlackPureMemoNode26 : PureFullMemoNode := ⟨[2, 3, 4, 7, 8, 9, 10, 11],[0, 2, 4, 7, 8, 9, 10, 11],[⟨1208925820740529081548808,7792238856,0,(-1)⟩,
  ⟨1208925820740529115103242,7792238856,0,(-1)⟩,
  ⟨1208925820740563441287178,7792238856,0,(-1)⟩,
  ⟨1208925820740563474841612,7792238856,0,(-1)⟩,
  ⟨1208925856769326100512778,7792238856,0,(-1)⟩,
  ⟨1208925856769326134067212,7792238856,0,(-1)⟩,
  ⟨1208925820740529081548808,7792271624,0,1⟩,
  ⟨1208925820740563441287178,7792271624,0,1⟩,
  ⟨1208925856769326100512778,7792271624,0,1⟩,
  ⟨1208925819614629174706182,7793287432,0,(-1)⟩,
  ⟨1208925819614629174706184,7793287432,0,(-1)⟩,
  ⟨1208925819614629208260616,7793287432,0,(-1)⟩,
  ⟨1208925819614663534444552,7793287432,0,(-1)⟩,
  ⟨1208925819614663534444554,7793287432,0,(-1)⟩,
  ⟨1208925819614663567998986,7793287432,0,(-1)⟩,
  ⟨1208925819615728686333960,7793287432,0,(-1)⟩,
  ⟨1208925819615728719888394,7793287432,0,(-1)⟩,
  ⟨1208925819615763046072330,7793287432,0,(-1)⟩,
  ⟨1208925819615763079626764,7793287432,0,(-1)⟩,
  ⟨1208925855643426193670152,7793287432,0,(-1)⟩,
  ⟨1208925855643426193670154,7793287432,0,(-1)⟩,
  ⟨1208925855643426227224586,7793287432,0,(-1)⟩,
  ⟨1208925855644525705297930,7793287432,0,(-1)⟩,
  ⟨1208925855644525738852364,7793287432,0,(-1)⟩,
  ⟨1208925819614629174706184,7793320200,0,(-1)⟩,
  ⟨1208925819614663534444554,7793320200,0,(-1)⟩,
  ⟨1208925855643426193670154,7793320200,0,(-1)⟩,
  ⟨1208962714228676500652041,7825826056,0,(-1)⟩,
  ⟨1208962714228676500652043,7825826056,0,(-1)⟩,
  ⟨1208962713102776593809417,7826874632,0,1⟩,
  ⟨1125899906842629,8865980680,0,(-1)⟩,
  ⟨1125899906842631,8865980680,0,(-1)⟩,
  ⟨1125899940397063,8865980680,0,(-1)⟩,
  ⟨1125899940397065,8865980680,0,(-1)⟩,
  ⟨1125934266580999,8865980680,0,(-1)⟩,
  ⟨1125934266581001,8865980680,0,(-1)⟩,
  ⟨1125934300135433,8865980680,0,(-1)⟩,
  ⟨1125934300135435,8865980680,0,(-1)⟩,
  ⟨37154696925806599,8865980680,0,(-1)⟩,
  ⟨37154696925806601,8865980680,0,(-1)⟩,
  ⟨37154696959361033,8865980680,0,(-1)⟩,
  ⟨37154696959361035,8865980680,0,(-1)⟩,
  ⟨1154047404513689607,8865980680,0,(-1)⟩,
  ⟨1154047404547244041,8865980680,0,(-1)⟩,
  ⟨1154047438873427977,8865980680,0,(-1)⟩,
  ⟨1154047438906982411,8865980680,0,(-1)⟩,
  ⟨1190076201532653577,8865980680,0,(-1)⟩,
  ⟨1190076201566208011,8865980680,0,(-1)⟩,
  ⟨73788102194745049097,8865980680,0,(-1)⟩,
  ⟨73788102194778603531,8865980680,0,(-1)⟩,
  ⟨37778932988857068552199,8865980680,0,(-1)⟩,
  ⟨37778932988857102106633,8865980680,0,(-1)⟩,
  ⟨37778932988891428290569,8865980680,0,(-1)⟩,
  ⟨37778932988891461845003,8865980680,0,(-1)⟩,
  ⟨37778969017654087516169,8865980680,0,(-1)⟩,
  ⟨37778969017654121070603,8865980680,0,(-1)⟩,
  ⟨1125899906842631,8866013448,0,(-1)⟩,
  ⟨1125934266581001,8866013448,0,(-1)⟩,
  ⟨37154696925806601,8866013448,0,(-1)⟩,
  ⟨1154047404513689609,8866013448,0,(-1)⟩,
  ⟨1154047438873427979,8866013448,0,(-1)⟩,
  ⟨1190076201532653579,8866013448,0,(-1)⟩,
  ⟨73788102194745049099,8866013448,0,(-1)⟩,
  ⟨37778932988857068552201,8866013448,0,(-1)⟩,
  ⟨37778932988891428290571,8866013448,0,(-1)⟩,
  ⟨37778969017654087516171,8866013448,0,(-1)⟩,
  ⟨1,8867029256,0,(-1)⟩,
  ⟨3,8867029256,0,(-5)⟩,
  ⟨5,8867029256,0,(-5)⟩,
  ⟨7,8867029256,0,(-1)⟩,
  ⟨33554435,8867029256,0,(-1)⟩,
  ⟨33554437,8867029256,0,(-4)⟩,
  ⟨33554439,8867029256,0,(-2)⟩,
  ⟨34359738371,8867029256,0,(-1)⟩,
  ⟨34359738373,8867029256,0,(-5)⟩,
  ⟨34359738375,8867029256,0,(-5)⟩,
  ⟨34359738377,8867029256,0,(-1)⟩,
  ⟨34393292805,8867029256,0,(-1)⟩,
  ⟨34393292807,8867029256,0,(-4)⟩,
  ⟨34393292809,8867029256,0,(-2)⟩,
  ⟨1099511627779,8867029256,0,(-1)⟩,
  ⟨1099511627781,8867029256,0,(-3)⟩,
  ⟨1099511627783,8867029256,0,(-1)⟩,
  ⟨1099545182213,8867029256,0,(-1)⟩,
  ⟨1099545182215,8867029256,0,(-3)⟩,
  ⟨1099545182217,8867029256,0,(-1)⟩,
  ⟨1133871366149,8867029256,0,(-1)⟩,
  ⟨1133871366151,8867029256,0,(-3)⟩,
  ⟨1133871366153,8867029256,0,(-1)⟩,
  ⟨1133904920583,8867029256,0,(-1)⟩,
  ⟨1133904920585,8867029256,0,(-3)⟩,
  ⟨1133904920587,8867029256,0,(-1)⟩,
  ⟨35184372088835,8867029256,0,(-1)⟩,
  ⟨35184372088837,8867029256,0,(-4)⟩,
  ⟨35184372088839,8867029256,0,(-3)⟩,
  ⟨35184405643269,8867029256,0,(-1)⟩,
  ⟨35184405643271,8867029256,0,(-3)⟩,
  ⟨35184405643273,8867029256,0,(-1)⟩,
  ⟨35218731827205,8867029256,0,(-1)⟩,
  ⟨35218731827207,8867029256,0,(-4)⟩,
  ⟨35218731827209,8867029256,0,(-3)⟩,
  ⟨35218765381639,8867029256,0,(-1)⟩,
  ⟨35218765381641,8867029256,0,(-3)⟩,
  ⟨35218765381643,8867029256,0,(-1)⟩,
  ⟨36283883716613,8867029256,0,(-1)⟩,
  ⟨36283883716615,8867029256,0,(-2)⟩,
  ⟨36283917271047,8867029256,0,(-1)⟩,
  ⟨36283917271049,8867029256,0,(-2)⟩,
  ⟨36318243454983,8867029256,0,(-1)⟩,
  ⟨36318243454985,8867029256,0,(-2)⟩,
  ⟨36318277009417,8867029256,0,(-1)⟩,
  ⟨36318277009419,8867029256,0,(-2)⟩,
  ⟨2251799813685253,8867029256,0,1⟩,
  ⟨2251799813685255,8867029256,0,2⟩,
  ⟨2251799847239687,8867029256,0,1⟩,
  ⟨2251799847239689,8867029256,0,2⟩,
  ⟨2251834173423623,8867029256,0,1⟩,
  ⟨2251834173423625,8867029256,0,2⟩,
  ⟨2251834206978057,8867029256,0,1⟩,
  ⟨2251834206978059,8867029256,0,2⟩,
  ⟨36028797018963971,8867029256,0,(-1)⟩,
  ⟨36028797018963973,8867029256,0,(-5)⟩,
  ⟨36028797018963975,8867029256,0,(-5)⟩,
  ⟨36028797018963977,8867029256,0,(-1)⟩,
  ⟨36028797052518405,8867029256,0,(-1)⟩,
  ⟨36028797052518407,8867029256,0,(-4)⟩,
  ⟨36028797052518409,8867029256,0,(-2)⟩,
  ⟨36029896530591749,8867029256,0,(-1)⟩,
  ⟨36029896530591751,8867029256,0,(-3)⟩,
  ⟨36029896530591753,8867029256,0,(-1)⟩,
  ⟨36029896564146183,8867029256,0,(-1)⟩,
  ⟨36029896564146185,8867029256,0,(-3)⟩,
  ⟨36029896564146187,8867029256,0,(-1)⟩,
  ⟨36063981391052805,8867029256,0,(-1)⟩,
  ⟨36063981391052807,8867029256,0,(-4)⟩,
  ⟨36063981391052809,8867029256,0,(-3)⟩,
  ⟨36063981424607239,8867029256,0,(-1)⟩,
  ⟨36063981424607241,8867029256,0,(-3)⟩,
  ⟨36063981424607243,8867029256,0,(-1)⟩,
  ⟨36065080902680583,8867029256,0,(-1)⟩,
  ⟨36065080902680585,8867029256,0,(-2)⟩,
  ⟨36065080936235017,8867029256,0,(-1)⟩,
  ⟨36065080936235019,8867029256,0,(-2)⟩,
  ⟨38280596832649223,8867029256,0,1⟩,
  ⟨38280596832649225,8867029256,0,2⟩,
  ⟨38280596866203657,8867029256,0,1⟩,
  ⟨38280596866203659,8867029256,0,2⟩,
  ⟨1152921504606846979,8867029256,0,(-1)⟩,
  ⟨1152921504606846981,8867029256,0,(-4)⟩,
  ⟨1152921504606846983,8867029256,0,(-2)⟩,
  ⟨1152921504640401413,8867029256,0,(-1)⟩,
  ⟨1152921504640401415,8867029256,0,(-3)⟩,
  ⟨1152921538966585349,8867029256,0,(-1)⟩,
  ⟨1152921538966585351,8867029256,0,(-4)⟩,
  ⟨1152921538966585353,8867029256,0,(-2)⟩,
  ⟨1152921539000139783,8867029256,0,(-1)⟩,
  ⟨1152921539000139785,8867029256,0,(-3)⟩,
  ⟨1152922604118474757,8867029256,0,(-1)⟩,
  ⟨1152922604118474759,8867029256,0,(-2)⟩,
  ⟨1152922604152029191,8867029256,0,(-1)⟩,
  ⟨1152922604152029193,8867029256,0,(-2)⟩,
  ⟨1152922638478213127,8867029256,0,(-1)⟩,
  ⟨1152922638478213129,8867029256,0,(-2)⟩,
  ⟨1152922638511767561,8867029256,0,(-1)⟩,
  ⟨1152922638511767563,8867029256,0,(-2)⟩,
  ⟨1152956688978935813,8867029256,0,(-1)⟩,
  ⟨1152956688978935815,8867029256,0,(-3)⟩,
  ⟨1152956688978935817,8867029256,0,(-1)⟩,
  ⟨1152956689012490247,8867029256,0,(-1)⟩,
  ⟨1152956689012490249,8867029256,0,(-2)⟩,
  ⟨1152956723338674183,8867029256,0,(-1)⟩,
  ⟨1152956723338674185,8867029256,0,(-3)⟩,
  ⟨1152956723338674187,8867029256,0,(-1)⟩,
  ⟨1152956723372228617,8867029256,0,(-1)⟩,
  ⟨1152956723372228619,8867029256,0,(-2)⟩,
  ⟨1152957788490563591,8867029256,0,(-1)⟩,
  ⟨1152957788490563593,8867029256,0,(-1)⟩,
  ⟨1152957788524118025,8867029256,0,(-1)⟩,
  ⟨1152957788524118027,8867029256,0,(-1)⟩,
  ⟨1152957822850301961,8867029256,0,(-1)⟩,
  ⟨1152957822850301963,8867029256,0,(-1)⟩,
  ⟨1152957822883856395,8867029256,0,(-1)⟩,
  ⟨1152957822883856397,8867029256,0,(-1)⟩,
  ⟨1155173304420532231,8867029256,0,1⟩,
  ⟨1155173304420532233,8867029256,0,1⟩,
  ⟨1155173304454086665,8867029256,0,1⟩,
  ⟨1155173304454086667,8867029256,0,1⟩,
  ⟨1155173338780270601,8867029256,0,1⟩,
  ⟨1155173338780270603,8867029256,0,1⟩,
  ⟨1155173338813825035,8867029256,0,1⟩,
  ⟨1155173338813825037,8867029256,0,1⟩,
  ⟨1188950301625810949,8867029256,0,(-1)⟩,
  ⟨1188950301625810951,8867029256,0,(-4)⟩,
  ⟨1188950301625810953,8867029256,0,(-2)⟩,
  ⟨1188950301659365383,8867029256,0,(-1)⟩,
  ⟨1188950301659365385,8867029256,0,(-3)⟩,
  ⟨1188951401137438727,8867029256,0,(-1)⟩,
  ⟨1188951401137438729,8867029256,0,(-2)⟩,
  ⟨1188951401170993161,8867029256,0,(-1)⟩,
  ⟨1188951401170993163,8867029256,0,(-2)⟩,
  ⟨1188985485997899783,8867029256,0,(-1)⟩,
  ⟨1188985485997899785,8867029256,0,(-3)⟩,
  ⟨1188985485997899787,8867029256,0,(-1)⟩,
  ⟨1188985486031454217,8867029256,0,(-1)⟩,
  ⟨1188985486031454219,8867029256,0,(-2)⟩,
  ⟨1188986585509527561,8867029256,0,(-1)⟩,
  ⟨1188986585509527563,8867029256,0,(-1)⟩,
  ⟨1188986585543081995,8867029256,0,(-1)⟩,
  ⟨1188986585543081997,8867029256,0,(-1)⟩,
  ⟨1191202101439496201,8867029256,0,1⟩,
  ⟨1191202101439496203,8867029256,0,1⟩,
  ⟨1191202101473050635,8867029256,0,1⟩,
  ⟨1191202101473050637,8867029256,0,1⟩,
  ⟨73786976294838206469,8867029256,0,(-1)⟩,
  ⟨73786976294838206471,8867029256,0,(-4)⟩,
  ⟨73786976294838206473,8867029256,0,(-2)⟩,
  ⟨73786976294871760903,8867029256,0,(-1)⟩,
  ⟨73786976294871760905,8867029256,0,(-3)⟩,
  ⟨73786977394349834247,8867029256,0,(-1)⟩,
  ⟨73786977394349834249,8867029256,0,(-2)⟩,
  ⟨73786977394383388681,8867029256,0,(-1)⟩,
  ⟨73786977394383388683,8867029256,0,(-2)⟩,
  ⟨73787011479210295303,8867029256,0,(-1)⟩,
  ⟨73787011479210295305,8867029256,0,(-3)⟩,
  ⟨73787011479210295307,8867029256,0,(-1)⟩,
  ⟨73787011479243849737,8867029256,0,(-1)⟩,
  ⟨73787011479243849739,8867029256,0,(-2)⟩,
  ⟨73787012578721923081,8867029256,0,(-1)⟩,
  ⟨73787012578721923083,8867029256,0,(-1)⟩,
  ⟨73787012578755477515,8867029256,0,(-1)⟩,
  ⟨73787012578755477517,8867029256,0,(-1)⟩,
  ⟨73789228094651891721,8867029256,0,1⟩,
  ⟨73789228094651891723,8867029256,0,1⟩,
  ⟨73789228094685446155,8867029256,0,1⟩,
  ⟨73789228094685446157,8867029256,0,1⟩,
  ⟨1180591620717411303427,8867029256,0,(-1)⟩,
  ⟨1180591620717411303429,8867029256,0,(-4)⟩,
  ⟨1180591620717411303431,8867029256,0,(-3)⟩,
  ⟨1180591620717444857861,8867029256,0,(-1)⟩,
  ⟨1180591620717444857863,8867029256,0,(-3)⟩,
  ⟨1180591620717444857865,8867029256,0,(-1)⟩,
  ⟨1180591620751771041797,8867029256,0,(-1)⟩,
  ⟨1180591620751771041799,8867029256,0,(-4)⟩,
  ⟨1180591620751771041801,8867029256,0,(-3)⟩,
  ⟨1180591620751804596231,8867029256,0,(-1)⟩,
  ⟨1180591620751804596233,8867029256,0,(-3)⟩,
  ⟨1180591620751804596235,8867029256,0,(-1)⟩,
  ⟨1180591621816922931205,8867029256,0,(-1)⟩,
  ⟨1180591621816922931207,8867029256,0,(-2)⟩,
  ⟨1180591621816956485639,8867029256,0,(-1)⟩,
  ⟨1180591621816956485641,8867029256,0,(-2)⟩,
  ⟨1180591621851282669575,8867029256,0,(-1)⟩,
  ⟨1180591621851282669577,8867029256,0,(-2)⟩,
  ⟨1180591621851316224009,8867029256,0,(-1)⟩,
  ⟨1180591621851316224011,8867029256,0,(-2)⟩,
  ⟨1180627649514430267397,8867029256,0,(-1)⟩,
  ⟨1180627649514430267399,8867029256,0,(-4)⟩,
  ⟨1180627649514430267401,8867029256,0,(-3)⟩,
  ⟨1180627649514463821831,8867029256,0,(-1)⟩,
  ⟨1180627649514463821833,8867029256,0,(-3)⟩,
  ⟨1180627649514463821835,8867029256,0,(-1)⟩,
  ⟨1180627650613941895175,8867029256,0,(-1)⟩,
  ⟨1180627650613941895177,8867029256,0,(-2)⟩,
  ⟨1180627650613975449609,8867029256,0,(-1)⟩,
  ⟨1180627650613975449611,8867029256,0,(-2)⟩,
  ⟨1181744542222018150405,8867029256,0,(-1)⟩,
  ⟨1181744542222018150407,8867029256,0,(-3)⟩,
  ⟨1181744542222018150409,8867029256,0,(-1)⟩,
  ⟨1181744542222051704839,8867029256,0,(-1)⟩,
  ⟨1181744542222051704841,8867029256,0,(-2)⟩,
  ⟨1181744542256377888775,8867029256,0,(-1)⟩,
  ⟨1181744542256377888777,8867029256,0,(-3)⟩,
  ⟨1181744542256377888779,8867029256,0,(-1)⟩,
  ⟨1181744542256411443209,8867029256,0,(-1)⟩,
  ⟨1181744542256411443211,8867029256,0,(-2)⟩,
  ⟨1181744543321529778183,8867029256,0,(-1)⟩,
  ⟨1181744543321529778185,8867029256,0,(-1)⟩,
  ⟨1181744543321563332617,8867029256,0,(-1)⟩,
  ⟨1181744543321563332619,8867029256,0,(-1)⟩,
  ⟨1181744543355889516553,8867029256,0,(-1)⟩,
  ⟨1181744543355889516555,8867029256,0,(-1)⟩,
  ⟨1181744543355923070987,8867029256,0,(-1)⟩,
  ⟨1181744543355923070989,8867029256,0,(-1)⟩,
  ⟨1181780571019037114375,8867029256,0,(-1)⟩,
  ⟨1181780571019037114377,8867029256,0,(-3)⟩,
  ⟨1181780571019037114379,8867029256,0,(-1)⟩,
  ⟨1181780571019070668809,8867029256,0,(-1)⟩,
  ⟨1181780571019070668811,8867029256,0,(-2)⟩,
  ⟨1181780572118548742153,8867029256,0,(-1)⟩,
  ⟨1181780572118548742155,8867029256,0,(-1)⟩,
  ⟨1181780572118582296587,8867029256,0,(-1)⟩,
  ⟨1181780572118582296589,8867029256,0,(-1)⟩,
  ⟨1254378597012249509895,8867029256,0,(-1)⟩,
  ⟨1254378597012249509897,8867029256,0,(-3)⟩,
  ⟨1254378597012249509899,8867029256,0,(-1)⟩,
  ⟨1254378597012283064329,8867029256,0,(-1)⟩,
  ⟨1254378597012283064331,8867029256,0,(-2)⟩,
  ⟨1254378598111761137673,8867029256,0,(-1)⟩,
  ⟨1254378598111761137675,8867029256,0,(-1)⟩,
  ⟨1254378598111794692107,8867029256,0,(-1)⟩,
  ⟨1254378598111794692109,8867029256,0,(-1)⟩,
  ⟨37778931862957161709571,8867029256,0,(-1)⟩,
  ⟨37778931862957161709573,8867029256,0,(-4)⟩,
  ⟨37778931862957161709575,8867029256,0,(-2)⟩,
  ⟨37778931862957195264005,8867029256,0,(-1)⟩,
  ⟨37778931862957195264007,8867029256,0,(-3)⟩,
  ⟨37778931862991521447941,8867029256,0,(-1)⟩,
  ⟨37778931862991521447943,8867029256,0,(-4)⟩,
  ⟨37778931862991521447945,8867029256,0,(-2)⟩,
  ⟨37778931862991555002375,8867029256,0,(-1)⟩,
  ⟨37778931862991555002377,8867029256,0,(-3)⟩,
  ⟨37778931864056673337349,8867029256,0,(-1)⟩,
  ⟨37778931864056673337351,8867029256,0,(-2)⟩,
  ⟨37778931864056706891783,8867029256,0,(-1)⟩,
  ⟨37778931864056706891785,8867029256,0,(-2)⟩,
  ⟨37778931864091033075719,8867029256,0,(-1)⟩,
  ⟨37778931864091033075721,8867029256,0,(-2)⟩,
  ⟨37778931864091066630153,8867029256,0,(-1)⟩,
  ⟨37778931864091066630155,8867029256,0,(-2)⟩,
  ⟨37778931898141533798405,8867029256,0,(-1)⟩,
  ⟨37778931898141533798407,8867029256,0,(-3)⟩,
  ⟨37778931898141533798409,8867029256,0,(-1)⟩,
  ⟨37778931898141567352839,8867029256,0,(-1)⟩,
  ⟨37778931898141567352841,8867029256,0,(-2)⟩,
  ⟨37778931898175893536775,8867029256,0,(-1)⟩,
  ⟨37778931898175893536777,8867029256,0,(-3)⟩,
  ⟨37778931898175893536779,8867029256,0,(-1)⟩,
  ⟨37778931898175927091209,8867029256,0,(-1)⟩,
  ⟨37778931898175927091211,8867029256,0,(-2)⟩,
  ⟨37778931899241045426183,8867029256,0,(-1)⟩,
  ⟨37778931899241045426185,8867029256,0,(-1)⟩,
  ⟨37778931899241078980617,8867029256,0,(-1)⟩,
  ⟨37778931899241078980619,8867029256,0,(-1)⟩,
  ⟨37778931899275405164553,8867029256,0,(-1)⟩,
  ⟨37778931899275405164555,8867029256,0,(-1)⟩,
  ⟨37778931899275438718987,8867029256,0,(-1)⟩,
  ⟨37778931899275438718989,8867029256,0,(-1)⟩,
  ⟨37778934114756975394823,8867029256,0,1⟩,
  ⟨37778934114756975394825,8867029256,0,1⟩,
  ⟨37778934114757008949257,8867029256,0,1⟩,
  ⟨37778934114757008949259,8867029256,0,1⟩,
  ⟨37778934114791335133193,8867029256,0,1⟩,
  ⟨37778934114791335133195,8867029256,0,1⟩,
  ⟨37778934114791368687627,8867029256,0,1⟩,
  ⟨37778934114791368687629,8867029256,0,1⟩,
  ⟨37778967891754180673541,8867029256,0,(-1)⟩,
  ⟨37778967891754180673543,8867029256,0,(-4)⟩,
  ⟨37778967891754180673545,8867029256,0,(-2)⟩,
  ⟨37778967891754214227975,8867029256,0,(-1)⟩,
  ⟨37778967891754214227977,8867029256,0,(-3)⟩,
  ⟨37778967892853692301319,8867029256,0,(-1)⟩,
  ⟨37778967892853692301321,8867029256,0,(-2)⟩,
  ⟨37778967892853725855753,8867029256,0,(-1)⟩,
  ⟨37778967892853725855755,8867029256,0,(-2)⟩,
  ⟨37778967926938552762375,8867029256,0,(-1)⟩,
  ⟨37778967926938552762377,8867029256,0,(-3)⟩,
  ⟨37778967926938552762379,8867029256,0,(-1)⟩,
  ⟨37778967926938586316809,8867029256,0,(-1)⟩,
  ⟨37778967926938586316811,8867029256,0,(-2)⟩,
  ⟨37778967928038064390153,8867029256,0,(-1)⟩,
  ⟨37778967928038064390155,8867029256,0,(-1)⟩,
  ⟨37778967928038097944587,8867029256,0,(-1)⟩,
  ⟨37778967928038097944589,8867029256,0,(-1)⟩,
  ⟨37778970143553994358793,8867029256,0,1⟩,
  ⟨37778970143553994358795,8867029256,0,1⟩,
  ⟨37778970143554027913227,8867029256,0,1⟩,
  ⟨37778970143554027913229,8867029256,0,1⟩,
  ⟨38959523483674573012997,8867029256,0,(-1)⟩,
  ⟨38959523483674573012999,8867029256,0,(-3)⟩,
  ⟨38959523483674573013001,8867029256,0,(-1)⟩,
  ⟨38959523483674606567431,8867029256,0,(-1)⟩,
  ⟨38959523483674606567433,8867029256,0,(-2)⟩,
  ⟨38959523483708932751367,8867029256,0,(-1)⟩,
  ⟨38959523483708932751369,8867029256,0,(-3)⟩,
  ⟨38959523483708932751371,8867029256,0,(-1)⟩,
  ⟨38959523483708966305801,8867029256,0,(-1)⟩,
  ⟨38959523483708966305803,8867029256,0,(-2)⟩,
  ⟨38959523484774084640775,8867029256,0,(-1)⟩,
  ⟨38959523484774084640777,8867029256,0,(-1)⟩,
  ⟨38959523484774118195209,8867029256,0,(-1)⟩,
  ⟨38959523484774118195211,8867029256,0,(-1)⟩,
  ⟨38959523484808444379145,8867029256,0,(-1)⟩,
  ⟨38959523484808444379147,8867029256,0,(-1)⟩,
  ⟨38959523484808477933579,8867029256,0,(-1)⟩,
  ⟨38959523484808477933581,8867029256,0,(-1)⟩,
  ⟨38959559512471591976967,8867029256,0,(-1)⟩,
  ⟨38959559512471591976969,8867029256,0,(-3)⟩,
  ⟨38959559512471591976971,8867029256,0,(-1)⟩,
  ⟨38959559512471625531401,8867029256,0,(-1)⟩,
  ⟨38959559512471625531403,8867029256,0,(-2)⟩,
  ⟨38959559513571103604745,8867029256,0,(-1)⟩,
  ⟨38959559513571103604747,8867029256,0,(-1)⟩,
  ⟨38959559513571137159179,8867029256,0,(-1)⟩,
  ⟨38959559513571137159181,8867029256,0,(-1)⟩,
  ⟨2417851639229258349412357,8867029256,0,(-1)⟩,
  ⟨2417851639229258349412359,8867029256,0,(-3)⟩,
  ⟨2417851639229258349412361,8867029256,0,(-1)⟩,
  ⟨2417851639229258382966791,8867029256,0,(-1)⟩,
  ⟨2417851639229258382966793,8867029256,0,(-2)⟩,
  ⟨2417851639229292709150727,8867029256,0,(-1)⟩,
  ⟨2417851639229292709150729,8867029256,0,(-3)⟩,
  ⟨2417851639229292709150731,8867029256,0,(-1)⟩,
  ⟨2417851639229292742705161,8867029256,0,(-1)⟩,
  ⟨2417851639229292742705163,8867029256,0,(-2)⟩,
  ⟨2417851639230357861040135,8867029256,0,(-1)⟩,
  ⟨2417851639230357861040137,8867029256,0,(-1)⟩,
  ⟨2417851639230357894594569,8867029256,0,(-1)⟩,
  ⟨2417851639230357894594571,8867029256,0,(-1)⟩,
  ⟨2417851639230392220778505,8867029256,0,(-1)⟩,
  ⟨2417851639230392220778507,8867029256,0,(-1)⟩,
  ⟨2417851639230392254332939,8867029256,0,(-1)⟩,
  ⟨2417851639230392254332941,8867029256,0,(-1)⟩,
  ⟨2417851675258055368376327,8867029256,0,(-1)⟩,
  ⟨2417851675258055368376329,8867029256,0,(-3)⟩,
  ⟨2417851675258055368376331,8867029256,0,(-1)⟩,
  ⟨2417851675258055401930761,8867029256,0,(-1)⟩,
  ⟨2417851675258055401930763,8867029256,0,(-2)⟩,
  ⟨2417851675259154880004105,8867029256,0,(-1)⟩,
  ⟨2417851675259154880004107,8867029256,0,(-1)⟩,
  ⟨2417851675259154913558539,8867029256,0,(-1)⟩,
  ⟨2417851675259154913558541,8867029256,0,(-1)⟩,
  ⟨5,8867062024,0,(-1)⟩,
  ⟨34359738375,8867062024,0,(-1)⟩,
  ⟨35184372088839,8867062024,0,(-1)⟩,
  ⟨35218731827209,8867062024,0,(-1)⟩,
  ⟨36028797018963975,8867062024,0,(-1)⟩,
  ⟨36063981391052809,8867062024,0,(-1)⟩,
  ⟨1152921504606846983,8867062024,0,(-1)⟩,
  ⟨1152921538966585353,8867062024,0,(-1)⟩,
  ⟨1152956688978935817,8867062024,0,(-1)⟩,
  ⟨1152956723338674187,8867062024,0,(-1)⟩,
  ⟨1188950301625810953,8867062024,0,(-1)⟩,
  ⟨1188985485997899787,8867062024,0,(-1)⟩,
  ⟨73786976294838206473,8867062024,0,(-1)⟩,
  ⟨73787011479210295307,8867062024,0,(-1)⟩,
  ⟨1180591620717411303431,8867062024,0,(-1)⟩,
  ⟨1180591620751771041801,8867062024,0,(-1)⟩,
  ⟨1180627649514430267401,8867062024,0,(-1)⟩,
  ⟨1181744542222018150409,8867062024,0,(-1)⟩,
  ⟨1181744542256377888779,8867062024,0,(-1)⟩,
  ⟨1181780571019037114379,8867062024,0,(-1)⟩,
  ⟨1254378597012249509899,8867062024,0,(-1)⟩,
  ⟨37778931862957161709575,8867062024,0,(-1)⟩,
  ⟨37778931862991521447945,8867062024,0,(-1)⟩,
  ⟨37778931898141533798409,8867062024,0,(-1)⟩,
  ⟨37778931898175893536779,8867062024,0,(-1)⟩,
  ⟨37778967891754180673545,8867062024,0,(-1)⟩,
  ⟨37778967926938552762379,8867062024,0,(-1)⟩,
  ⟨38959523483674573013001,8867062024,0,(-1)⟩,
  ⟨38959523483708932751371,8867062024,0,(-1)⟩,
  ⟨38959559512471591976971,8867062024,0,(-1)⟩,
  ⟨2417851639229258349412361,8867062024,0,(-1)⟩,
  ⟨2417851639229292709150731,8867062024,0,(-1)⟩,
  ⟨2417851675258055368376331,8867062024,0,(-1)⟩,
  ⟨1125899906842629,8868077832,0,(-1)⟩,
  ⟨1125899906842631,8868077832,0,(-1)⟩,
  ⟨1125899940397063,8868077832,0,(-1)⟩,
  ⟨1125899940397065,8868077832,0,(-1)⟩,
  ⟨1125934266580999,8868077832,0,(-1)⟩,
  ⟨1125934266581001,8868077832,0,(-1)⟩,
  ⟨1125934300135433,8868077832,0,(-1)⟩,
  ⟨1125934300135435,8868077832,0,(-1)⟩,
  ⟨37154696925806599,8868077832,0,(-1)⟩,
  ⟨37154696925806601,8868077832,0,(-1)⟩,
  ⟨37154696959361033,8868077832,0,(-1)⟩,
  ⟨37154696959361035,8868077832,0,(-1)⟩,
  ⟨1154047404513689607,8868077832,0,(-1)⟩,
  ⟨1154047404547244041,8868077832,0,(-1)⟩,
  ⟨1154047438873427977,8868077832,0,(-1)⟩,
  ⟨1154047438906982411,8868077832,0,(-1)⟩,
  ⟨1190076201532653577,8868077832,0,(-1)⟩,
  ⟨1190076201566208011,8868077832,0,(-1)⟩,
  ⟨73788102194745049097,8868077832,0,(-1)⟩,
  ⟨73788102194778603531,8868077832,0,(-1)⟩,
  ⟨37778932988857068552199,8868077832,0,(-1)⟩,
  ⟨37778932988857102106633,8868077832,0,(-1)⟩,
  ⟨37778932988891428290569,8868077832,0,(-1)⟩,
  ⟨37778932988891461845003,8868077832,0,(-1)⟩,
  ⟨37778969017654087516169,8868077832,0,(-1)⟩,
  ⟨37778969017654121070603,8868077832,0,(-1)⟩,
  ⟨36894614047325945866,8899567880,0,(-1)⟩,
  ⟨36893488147419103240,8900616456,0,(-1)⟩,
  ⟨36893523331791192074,8900616456,0,(-1)⟩,
  ⟨1217485108864830406666,8900616456,0,(-1)⟩,
  ⟨1208925819614629174706182,9940771080,0,(-1)⟩,
  ⟨1208925819614629174706184,9940771080,0,(-1)⟩,
  ⟨1208925819614629208260616,9940771080,0,(-1)⟩,
  ⟨1208925819614663534444552,9940771080,0,(-1)⟩,
  ⟨1208925819614663534444554,9940771080,0,(-1)⟩,
  ⟨1208925819614663567998986,9940771080,0,(-1)⟩,
  ⟨1208925819615728686333960,9940771080,0,(-1)⟩,
  ⟨1208925819615728719888394,9940771080,0,(-1)⟩,
  ⟨1208925819615763046072330,9940771080,0,(-1)⟩,
  ⟨1208925819615763079626764,9940771080,0,(-1)⟩,
  ⟨1208925855643426193670152,9940771080,0,(-1)⟩,
  ⟨1208925855643426193670154,9940771080,0,(-1)⟩,
  ⟨1208925855643426227224586,9940771080,0,(-1)⟩,
  ⟨1208925855644525705297930,9940771080,0,(-1)⟩,
  ⟨1208925855644525738852364,9940771080,0,(-1)⟩,
  ⟨1208925820740529081548808,9941819656,0,(-1)⟩,
  ⟨1208925820740529115103242,9941819656,0,(-1)⟩,
  ⟨1208925820740563441287178,9941819656,0,(-1)⟩,
  ⟨1208925820740563474841612,9941819656,0,(-1)⟩,
  ⟨1208925856769326100512778,9941819656,0,(-1)⟩,
  ⟨1208925856769326134067212,9941819656,0,(-1)⟩],[0, 0, 0, 0, 0, 16, 0, 15],false⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathAFirstSlackPureMemoNode27 : PureFullMemoNode := ⟨[2, 3, 4, 7, 8, 9, 10, 11],[2, 3, 4, 7, 8, 9, 10, 11],[⟨1208925820740529081548807,7792238856,1,0⟩,
  ⟨1208925820740529081548809,7792238856,1,0⟩,
  ⟨1208925820740529115103241,7792238856,1,0⟩,
  ⟨1208925820740529115103243,7792238856,1,0⟩,
  ⟨1208925820740563441287177,7792238856,1,0⟩,
  ⟨1208925820740563474841611,7792238856,1,0⟩,
  ⟨1208925856769326100512777,7792238856,1,0⟩,
  ⟨1208925856769326134067211,7792238856,1,0⟩,
  ⟨1208925819614629174706181,7793287432,1,0⟩,
  ⟨1208925819614629174706183,7793287432,2,0⟩,
  ⟨1208925819614629174706185,7793287432,1,0⟩,
  ⟨1208925819614629208260615,7793287432,1,0⟩,
  ⟨1208925819614629208260617,7793287432,1,0⟩,
  ⟨1208925819614663534444551,7793287432,1,0⟩,
  ⟨1208925819614663534444553,7793287432,1,0⟩,
  ⟨1208925819614663567998985,7793287432,1,0⟩,
  ⟨1208925819615728686333959,7793287432,1,0⟩,
  ⟨1208925819615728686333961,7793287432,1,0⟩,
  ⟨1208925819615728719888393,7793287432,1,0⟩,
  ⟨1208925819615728719888395,7793287432,1,0⟩,
  ⟨1208925819615763046072329,7793287432,1,0⟩,
  ⟨1208925819615763079626763,7793287432,1,0⟩,
  ⟨1208925855643426193670151,7793287432,1,0⟩,
  ⟨1208925855643426193670153,7793287432,1,0⟩,
  ⟨1208925855643426227224585,7793287432,1,0⟩,
  ⟨1208925855644525705297929,7793287432,1,0⟩,
  ⟨1208925855644525738852363,7793287432,1,0⟩,
  ⟨1208962714228676500652042,7825793288,1,0⟩,
  ⟨1208962714228676534206476,7825793288,1,0⟩,
  ⟨1208962713102776593809416,7826841864,1,0⟩,
  ⟨1208962713102776593809418,7826841864,1,0⟩,
  ⟨1208962713102776627363850,7826841864,1,0⟩,
  ⟨1208962713103876105437194,7826841864,1,0⟩,
  ⟨1208962713103876138991628,7826841864,1,0⟩,
  ⟨36894614047325945865,8832426248,1,0⟩,
  ⟨36894614047359500299,8832426248,1,0⟩,
  ⟨36893488147419103237,8833474824,1,0⟩,
  ⟨36893488147419103239,8833474824,3,0⟩,
  ⟨36893488147419103241,8833474824,1,0⟩,
  ⟨36893488147452657671,8833474824,1,0⟩,
  ⟨36893488147452657673,8833474824,2,0⟩,
  ⟨36893489246930731015,8833474824,1,0⟩,
  ⟨36893489246930731017,8833474824,1,0⟩,
  ⟨36893489246964285449,8833474824,1,0⟩,
  ⟨36893489246964285451,8833474824,1,0⟩,
  ⟨36893523331791192071,8833474824,1,0⟩,
  ⟨36893523331791192073,8833474824,2,0⟩,
  ⟨36893523331824746505,8833474824,1,0⟩,
  ⟨36893523331824746507,8833474824,1,0⟩,
  ⟨36893524431302819849,8833474824,1,0⟩,
  ⟨36893524431336374283,8833474824,1,0⟩,
  ⟨36895739947232788489,8833474824,(-1),0⟩,
  ⟨36895739947266342923,8833474824,(-1),0⟩,
  ⟨1217485108864830406663,8833474824,1,0⟩,
  ⟨1217485108864830406665,8833474824,2,0⟩,
  ⟨1217485108864863961097,8833474824,1,0⟩,
  ⟨1217485108864863961099,8833474824,1,0⟩,
  ⟨1217485109964342034441,8833474824,1,0⟩,
  ⟨1217485109964375588875,8833474824,1,0⟩,
  ⟨36894614047325945865,8834523400,1,0⟩,
  ⟨36894614047359500299,8834523400,1,0⟩,
  ⟨1125899906842628,8865980680,1,0⟩,
  ⟨1125899906842630,8865980680,3,0⟩,
  ⟨1125899906842632,8865980680,1,0⟩,
  ⟨1125899940397062,8865980680,1,0⟩,
  ⟨1125899940397064,8865980680,3,0⟩,
  ⟨1125899940397066,8865980680,1,0⟩,
  ⟨1125934266580998,8865980680,1,0⟩,
  ⟨1125934266581000,8865980680,2,0⟩,
  ⟨1125934300135432,8865980680,1,0⟩,
  ⟨1125934300135434,8865980680,2,0⟩,
  ⟨37154696925806598,8865980680,1,0⟩,
  ⟨37154696925806600,8865980680,2,0⟩,
  ⟨37154696959361032,8865980680,1,0⟩,
  ⟨37154696959361034,8865980680,2,0⟩,
  ⟨1154047404513689606,8865980680,1,0⟩,
  ⟨1154047404513689608,8865980680,2,0⟩,
  ⟨1154047404547244040,8865980680,1,0⟩,
  ⟨1154047404547244042,8865980680,2,0⟩,
  ⟨1154047438873427976,8865980680,1,0⟩,
  ⟨1154047438873427978,8865980680,1,0⟩,
  ⟨1154047438906982410,8865980680,1,0⟩,
  ⟨1154047438906982412,8865980680,1,0⟩,
  ⟨1190076201532653576,8865980680,1,0⟩,
  ⟨1190076201532653578,8865980680,1,0⟩,
  ⟨1190076201566208010,8865980680,1,0⟩,
  ⟨1190076201566208012,8865980680,1,0⟩,
  ⟨73788102194745049096,8865980680,1,0⟩,
  ⟨73788102194745049098,8865980680,1,0⟩,
  ⟨73788102194778603530,8865980680,1,0⟩,
  ⟨73788102194778603532,8865980680,1,0⟩,
  ⟨37778932988857068552198,8865980680,1,0⟩,
  ⟨37778932988857068552200,8865980680,2,0⟩,
  ⟨37778932988857102106632,8865980680,1,0⟩,
  ⟨37778932988857102106634,8865980680,2,0⟩,
  ⟨37778932988891428290568,8865980680,1,0⟩,
  ⟨37778932988891428290570,8865980680,1,0⟩,
  ⟨37778932988891461845002,8865980680,1,0⟩,
  ⟨37778932988891461845004,8865980680,1,0⟩,
  ⟨37778969017654087516168,8865980680,1,0⟩,
  ⟨37778969017654087516170,8865980680,1,0⟩,
  ⟨37778969017654121070602,8865980680,1,0⟩,
  ⟨37778969017654121070604,8865980680,1,0⟩,
  ⟨0,8867029256,1,0⟩,
  ⟨2,8867029256,7,0⟩,
  ⟨4,8867029256,13,0⟩,
  ⟨6,8867029256,7,0⟩,
  ⟨8,8867029256,1,0⟩,
  ⟨33554434,8867029256,1,0⟩,
  ⟨33554436,8867029256,6,0⟩,
  ⟨33554438,8867029256,8,0⟩,
  ⟨33554440,8867029256,2,0⟩,
  ⟨34359738370,8867029256,1,0⟩,
  ⟨34359738372,8867029256,6,0⟩,
  ⟨34359738374,8867029256,8,0⟩,
  ⟨34359738376,8867029256,2,0⟩,
  ⟨34393292804,8867029256,1,0⟩,
  ⟨34393292806,8867029256,5,0⟩,
  ⟨34393292808,8867029256,4,0⟩,
  ⟨1099511627778,8867029256,1,0⟩,
  ⟨1099511627780,8867029256,5,0⟩,
  ⟨1099511627782,8867029256,5,0⟩,
  ⟨1099511627784,8867029256,1,0⟩,
  ⟨1099545182212,8867029256,1,0⟩,
  ⟨1099545182214,8867029256,5,0⟩,
  ⟨1099545182216,8867029256,5,0⟩,
  ⟨1099545182218,8867029256,1,0⟩,
  ⟨1133871366148,8867029256,1,0⟩,
  ⟨1133871366150,8867029256,4,0⟩,
  ⟨1133871366152,8867029256,2,0⟩,
  ⟨1133904920582,8867029256,1,0⟩,
  ⟨1133904920584,8867029256,4,0⟩,
  ⟨1133904920586,8867029256,2,0⟩,
  ⟨35184372088834,8867029256,1,0⟩,
  ⟨35184372088836,8867029256,6,0⟩,
  ⟨35184372088838,8867029256,9,0⟩,
  ⟨35184372088840,8867029256,3,0⟩,
  ⟨35184405643268,8867029256,1,0⟩,
  ⟨35184405643270,8867029256,5,0⟩,
  ⟨35184405643272,8867029256,5,0⟩,
  ⟨35184405643274,8867029256,1,0⟩,
  ⟨35218731827204,8867029256,1,0⟩,
  ⟨35218731827206,8867029256,5,0⟩,
  ⟨35218731827208,8867029256,5,0⟩,
  ⟨35218765381638,8867029256,1,0⟩,
  ⟨35218765381640,8867029256,4,0⟩,
  ⟨35218765381642,8867029256,2,0⟩,
  ⟨36283883716612,8867029256,1,0⟩,
  ⟨36283883716614,8867029256,4,0⟩,
  ⟨36283883716616,8867029256,2,0⟩,
  ⟨36283917271046,8867029256,1,0⟩,
  ⟨36283917271048,8867029256,4,0⟩,
  ⟨36283917271050,8867029256,2,0⟩,
  ⟨36318243454982,8867029256,1,0⟩,
  ⟨36318243454984,8867029256,3,0⟩,
  ⟨36318277009416,8867029256,1,0⟩,
  ⟨36318277009418,8867029256,3,0⟩,
  ⟨2251799813685252,8867029256,(-1),0⟩,
  ⟨2251799813685254,8867029256,(-4),0⟩,
  ⟨2251799813685256,8867029256,(-2),0⟩,
  ⟨2251799847239686,8867029256,(-1),0⟩,
  ⟨2251799847239688,8867029256,(-4),0⟩,
  ⟨2251799847239690,8867029256,(-2),0⟩,
  ⟨2251834173423622,8867029256,(-1),0⟩,
  ⟨2251834173423624,8867029256,(-3),0⟩,
  ⟨2251834206978056,8867029256,(-1),0⟩,
  ⟨2251834206978058,8867029256,(-3),0⟩,
  ⟨36028797018963970,8867029256,1,0⟩,
  ⟨36028797018963972,8867029256,6,0⟩,
  ⟨36028797018963974,8867029256,8,0⟩,
  ⟨36028797018963976,8867029256,2,0⟩,
  ⟨36028797052518404,8867029256,1,0⟩,
  ⟨36028797052518406,8867029256,5,0⟩,
  ⟨36028797052518408,8867029256,4,0⟩,
  ⟨36029896530591748,8867029256,1,0⟩,
  ⟨36029896530591750,8867029256,4,0⟩,
  ⟨36029896530591752,8867029256,2,0⟩,
  ⟨36029896564146182,8867029256,1,0⟩,
  ⟨36029896564146184,8867029256,4,0⟩,
  ⟨36029896564146186,8867029256,2,0⟩,
  ⟨36063981391052804,8867029256,1,0⟩,
  ⟨36063981391052806,8867029256,5,0⟩,
  ⟨36063981391052808,8867029256,5,0⟩,
  ⟨36063981424607238,8867029256,1,0⟩,
  ⟨36063981424607240,8867029256,4,0⟩,
  ⟨36063981424607242,8867029256,2,0⟩,
  ⟨36065080902680582,8867029256,1,0⟩,
  ⟨36065080902680584,8867029256,3,0⟩,
  ⟨36065080936235016,8867029256,1,0⟩,
  ⟨36065080936235018,8867029256,3,0⟩,
  ⟨38280596832649222,8867029256,(-1),0⟩,
  ⟨38280596832649224,8867029256,(-3),0⟩,
  ⟨38280596866203656,8867029256,(-1),0⟩,
  ⟨38280596866203658,8867029256,(-3),0⟩,
  ⟨1152921504606846978,8867029256,1,0⟩,
  ⟨1152921504606846980,8867029256,6,0⟩,
  ⟨1152921504606846982,8867029256,9,0⟩,
  ⟨1152921504606846984,8867029256,3,0⟩,
  ⟨1152921504640401412,8867029256,1,0⟩,
  ⟨1152921504640401414,8867029256,5,0⟩,
  ⟨1152921504640401416,8867029256,5,0⟩,
  ⟨1152921538966585348,8867029256,1,0⟩,
  ⟨1152921538966585350,8867029256,5,0⟩,
  ⟨1152921538966585352,8867029256,5,0⟩,
  ⟨1152921538966585354,8867029256,1,0⟩,
  ⟨1152921539000139782,8867029256,1,0⟩,
  ⟨1152921539000139784,8867029256,4,0⟩,
  ⟨1152921539000139786,8867029256,2,0⟩,
  ⟨1152922604118474756,8867029256,1,0⟩,
  ⟨1152922604118474758,8867029256,4,0⟩,
  ⟨1152922604118474760,8867029256,3,0⟩,
  ⟨1152922604152029190,8867029256,1,0⟩,
  ⟨1152922604152029192,8867029256,4,0⟩,
  ⟨1152922604152029194,8867029256,3,0⟩,
  ⟨1152922638478213126,8867029256,1,0⟩,
  ⟨1152922638478213128,8867029256,3,0⟩,
  ⟨1152922638478213130,8867029256,1,0⟩,
  ⟨1152922638511767560,8867029256,1,0⟩,
  ⟨1152922638511767562,8867029256,3,0⟩,
  ⟨1152922638511767564,8867029256,1,0⟩,
  ⟨1152956688978935812,8867029256,1,0⟩,
  ⟨1152956688978935814,8867029256,5,0⟩,
  ⟨1152956688978935816,8867029256,6,0⟩,
  ⟨1152956688978935818,8867029256,1,0⟩,
  ⟨1152956689012490246,8867029256,1,0⟩,
  ⟨1152956689012490248,8867029256,4,0⟩,
  ⟨1152956689012490250,8867029256,3,0⟩,
  ⟨1152956723338674182,8867029256,1,0⟩,
  ⟨1152956723338674184,8867029256,4,0⟩,
  ⟨1152956723338674186,8867029256,3,0⟩,
  ⟨1152956723372228616,8867029256,1,0⟩,
  ⟨1152956723372228618,8867029256,3,0⟩,
  ⟨1152956723372228620,8867029256,1,0⟩,
  ⟨1152957788490563590,8867029256,1,0⟩,
  ⟨1152957788490563592,8867029256,3,0⟩,
  ⟨1152957788490563594,8867029256,1,0⟩,
  ⟨1152957788524118024,8867029256,1,0⟩,
  ⟨1152957788524118026,8867029256,3,0⟩,
  ⟨1152957788524118028,8867029256,1,0⟩,
  ⟨1152957822850301960,8867029256,1,0⟩,
  ⟨1152957822850301962,8867029256,2,0⟩,
  ⟨1152957822883856394,8867029256,1,0⟩,
  ⟨1152957822883856396,8867029256,2,0⟩,
  ⟨1155173304420532230,8867029256,(-1),0⟩,
  ⟨1155173304420532232,8867029256,(-3),0⟩,
  ⟨1155173304420532234,8867029256,(-1),0⟩,
  ⟨1155173304454086664,8867029256,(-1),0⟩,
  ⟨1155173304454086666,8867029256,(-3),0⟩,
  ⟨1155173304454086668,8867029256,(-1),0⟩,
  ⟨1155173338780270600,8867029256,(-1),0⟩,
  ⟨1155173338780270602,8867029256,(-2),0⟩,
  ⟨1155173338813825034,8867029256,(-1),0⟩,
  ⟨1155173338813825036,8867029256,(-2),0⟩,
  ⟨1188950301625810948,8867029256,1,0⟩,
  ⟨1188950301625810950,8867029256,5,0⟩,
  ⟨1188950301625810952,8867029256,5,0⟩,
  ⟨1188950301625810954,8867029256,1,0⟩,
  ⟨1188950301659365382,8867029256,1,0⟩,
  ⟨1188950301659365384,8867029256,4,0⟩,
  ⟨1188950301659365386,8867029256,2,0⟩,
  ⟨1188951401137438726,8867029256,1,0⟩,
  ⟨1188951401137438728,8867029256,3,0⟩,
  ⟨1188951401137438730,8867029256,1,0⟩,
  ⟨1188951401170993160,8867029256,1,0⟩,
  ⟨1188951401170993162,8867029256,3,0⟩,
  ⟨1188951401170993164,8867029256,1,0⟩,
  ⟨1188985485997899782,8867029256,1,0⟩,
  ⟨1188985485997899784,8867029256,4,0⟩,
  ⟨1188985485997899786,8867029256,3,0⟩,
  ⟨1188985486031454216,8867029256,1,0⟩,
  ⟨1188985486031454218,8867029256,3,0⟩,
  ⟨1188985486031454220,8867029256,1,0⟩,
  ⟨1188986585509527560,8867029256,1,0⟩,
  ⟨1188986585509527562,8867029256,2,0⟩,
  ⟨1188986585543081994,8867029256,1,0⟩,
  ⟨1188986585543081996,8867029256,2,0⟩,
  ⟨1191202101439496200,8867029256,(-1),0⟩,
  ⟨1191202101439496202,8867029256,(-2),0⟩,
  ⟨1191202101473050634,8867029256,(-1),0⟩,
  ⟨1191202101473050636,8867029256,(-2),0⟩,
  ⟨73786976294838206468,8867029256,1,0⟩,
  ⟨73786976294838206470,8867029256,5,0⟩,
  ⟨73786976294838206472,8867029256,5,0⟩,
  ⟨73786976294838206474,8867029256,1,0⟩,
  ⟨73786976294871760902,8867029256,1,0⟩,
  ⟨73786976294871760904,8867029256,4,0⟩,
  ⟨73786976294871760906,8867029256,2,0⟩,
  ⟨73786977394349834246,8867029256,1,0⟩,
  ⟨73786977394349834248,8867029256,3,0⟩,
  ⟨73786977394349834250,8867029256,1,0⟩,
  ⟨73786977394383388680,8867029256,1,0⟩,
  ⟨73786977394383388682,8867029256,3,0⟩,
  ⟨73786977394383388684,8867029256,1,0⟩,
  ⟨73787011479210295302,8867029256,1,0⟩,
  ⟨73787011479210295304,8867029256,4,0⟩,
  ⟨73787011479210295306,8867029256,3,0⟩,
  ⟨73787011479243849736,8867029256,1,0⟩,
  ⟨73787011479243849738,8867029256,3,0⟩,
  ⟨73787011479243849740,8867029256,1,0⟩,
  ⟨73787012578721923080,8867029256,1,0⟩,
  ⟨73787012578721923082,8867029256,2,0⟩,
  ⟨73787012578755477514,8867029256,1,0⟩,
  ⟨73787012578755477516,8867029256,2,0⟩,
  ⟨73789228094651891720,8867029256,(-1),0⟩,
  ⟨73789228094651891722,8867029256,(-2),0⟩,
  ⟨73789228094685446154,8867029256,(-1),0⟩,
  ⟨73789228094685446156,8867029256,(-2),0⟩,
  ⟨1180591620717411303426,8867029256,1,0⟩,
  ⟨1180591620717411303428,8867029256,6,0⟩,
  ⟨1180591620717411303430,8867029256,9,0⟩,
  ⟨1180591620717411303432,8867029256,3,0⟩,
  ⟨1180591620717444857860,8867029256,1,0⟩,
  ⟨1180591620717444857862,8867029256,5,0⟩,
  ⟨1180591620717444857864,8867029256,5,0⟩,
  ⟨1180591620717444857866,8867029256,1,0⟩,
  ⟨1180591620751771041796,8867029256,1,0⟩,
  ⟨1180591620751771041798,8867029256,5,0⟩,
  ⟨1180591620751771041800,8867029256,5,0⟩,
  ⟨1180591620751804596230,8867029256,1,0⟩,
  ⟨1180591620751804596232,8867029256,4,0⟩,
  ⟨1180591620751804596234,8867029256,2,0⟩,
  ⟨1180591621816922931204,8867029256,1,0⟩,
  ⟨1180591621816922931206,8867029256,4,0⟩,
  ⟨1180591621816922931208,8867029256,2,0⟩,
  ⟨1180591621816956485638,8867029256,1,0⟩,
  ⟨1180591621816956485640,8867029256,4,0⟩,
  ⟨1180591621816956485642,8867029256,2,0⟩,
  ⟨1180591621851282669574,8867029256,1,0⟩,
  ⟨1180591621851282669576,8867029256,3,0⟩,
  ⟨1180591621851316224008,8867029256,1,0⟩,
  ⟨1180591621851316224010,8867029256,3,0⟩,
  ⟨1180627649514430267396,8867029256,1,0⟩,
  ⟨1180627649514430267398,8867029256,5,0⟩,
  ⟨1180627649514430267400,8867029256,5,0⟩,
  ⟨1180627649514463821830,8867029256,1,0⟩,
  ⟨1180627649514463821832,8867029256,4,0⟩,
  ⟨1180627649514463821834,8867029256,2,0⟩,
  ⟨1180627650613941895174,8867029256,1,0⟩,
  ⟨1180627650613941895176,8867029256,3,0⟩,
  ⟨1180627650613975449608,8867029256,1,0⟩,
  ⟨1180627650613975449610,8867029256,3,0⟩,
  ⟨1181744542222018150404,8867029256,1,0⟩,
  ⟨1181744542222018150406,8867029256,5,0⟩,
  ⟨1181744542222018150408,8867029256,6,0⟩,
  ⟨1181744542222018150410,8867029256,1,0⟩,
  ⟨1181744542222051704838,8867029256,1,0⟩,
  ⟨1181744542222051704840,8867029256,4,0⟩,
  ⟨1181744542222051704842,8867029256,3,0⟩,
  ⟨1181744542256377888774,8867029256,1,0⟩,
  ⟨1181744542256377888776,8867029256,4,0⟩,
  ⟨1181744542256377888778,8867029256,3,0⟩,
  ⟨1181744542256411443208,8867029256,1,0⟩,
  ⟨1181744542256411443210,8867029256,3,0⟩,
  ⟨1181744542256411443212,8867029256,1,0⟩,
  ⟨1181744543321529778182,8867029256,1,0⟩,
  ⟨1181744543321529778184,8867029256,3,0⟩,
  ⟨1181744543321529778186,8867029256,1,0⟩,
  ⟨1181744543321563332616,8867029256,1,0⟩,
  ⟨1181744543321563332618,8867029256,3,0⟩,
  ⟨1181744543321563332620,8867029256,1,0⟩,
  ⟨1181744543355889516552,8867029256,1,0⟩,
  ⟨1181744543355889516554,8867029256,2,0⟩,
  ⟨1181744543355923070986,8867029256,1,0⟩,
  ⟨1181744543355923070988,8867029256,2,0⟩,
  ⟨1181780571019037114374,8867029256,1,0⟩,
  ⟨1181780571019037114376,8867029256,4,0⟩,
  ⟨1181780571019037114378,8867029256,3,0⟩,
  ⟨1181780571019070668808,8867029256,1,0⟩,
  ⟨1181780571019070668810,8867029256,3,0⟩,
  ⟨1181780571019070668812,8867029256,1,0⟩,
  ⟨1181780572118548742152,8867029256,1,0⟩,
  ⟨1181780572118548742154,8867029256,2,0⟩,
  ⟨1181780572118582296586,8867029256,1,0⟩,
  ⟨1181780572118582296588,8867029256,2,0⟩,
  ⟨1254378597012249509894,8867029256,1,0⟩,
  ⟨1254378597012249509896,8867029256,4,0⟩,
  ⟨1254378597012249509898,8867029256,3,0⟩,
  ⟨1254378597012283064328,8867029256,1,0⟩,
  ⟨1254378597012283064330,8867029256,3,0⟩,
  ⟨1254378597012283064332,8867029256,1,0⟩,
  ⟨1254378598111761137672,8867029256,1,0⟩,
  ⟨1254378598111761137674,8867029256,2,0⟩,
  ⟨1254378598111794692106,8867029256,1,0⟩,
  ⟨1254378598111794692108,8867029256,2,0⟩,
  ⟨37778931862957161709570,8867029256,1,0⟩,
  ⟨37778931862957161709572,8867029256,6,0⟩,
  ⟨37778931862957161709574,8867029256,9,0⟩,
  ⟨37778931862957161709576,8867029256,3,0⟩,
  ⟨37778931862957195264004,8867029256,1,0⟩,
  ⟨37778931862957195264006,8867029256,5,0⟩,
  ⟨37778931862957195264008,8867029256,5,0⟩,
  ⟨37778931862991521447940,8867029256,1,0⟩,
  ⟨37778931862991521447942,8867029256,5,0⟩,
  ⟨37778931862991521447944,8867029256,5,0⟩,
  ⟨37778931862991521447946,8867029256,1,0⟩,
  ⟨37778931862991555002374,8867029256,1,0⟩,
  ⟨37778931862991555002376,8867029256,4,0⟩,
  ⟨37778931862991555002378,8867029256,2,0⟩,
  ⟨37778931864056673337348,8867029256,1,0⟩,
  ⟨37778931864056673337350,8867029256,4,0⟩,
  ⟨37778931864056673337352,8867029256,3,0⟩,
  ⟨37778931864056706891782,8867029256,1,0⟩,
  ⟨37778931864056706891784,8867029256,4,0⟩,
  ⟨37778931864056706891786,8867029256,3,0⟩,
  ⟨37778931864091033075718,8867029256,1,0⟩,
  ⟨37778931864091033075720,8867029256,3,0⟩,
  ⟨37778931864091033075722,8867029256,1,0⟩,
  ⟨37778931864091066630152,8867029256,1,0⟩,
  ⟨37778931864091066630154,8867029256,3,0⟩,
  ⟨37778931864091066630156,8867029256,1,0⟩,
  ⟨37778931898141533798404,8867029256,1,0⟩,
  ⟨37778931898141533798406,8867029256,5,0⟩,
  ⟨37778931898141533798408,8867029256,6,0⟩,
  ⟨37778931898141533798410,8867029256,1,0⟩,
  ⟨37778931898141567352838,8867029256,1,0⟩,
  ⟨37778931898141567352840,8867029256,4,0⟩,
  ⟨37778931898141567352842,8867029256,3,0⟩,
  ⟨37778931898175893536774,8867029256,1,0⟩,
  ⟨37778931898175893536776,8867029256,4,0⟩,
  ⟨37778931898175893536778,8867029256,3,0⟩,
  ⟨37778931898175927091208,8867029256,1,0⟩,
  ⟨37778931898175927091210,8867029256,3,0⟩,
  ⟨37778931898175927091212,8867029256,1,0⟩,
  ⟨37778931899241045426182,8867029256,1,0⟩,
  ⟨37778931899241045426184,8867029256,3,0⟩,
  ⟨37778931899241045426186,8867029256,1,0⟩,
  ⟨37778931899241078980616,8867029256,1,0⟩,
  ⟨37778931899241078980618,8867029256,3,0⟩,
  ⟨37778931899241078980620,8867029256,1,0⟩,
  ⟨37778931899275405164552,8867029256,1,0⟩,
  ⟨37778931899275405164554,8867029256,2,0⟩,
  ⟨37778931899275438718986,8867029256,1,0⟩,
  ⟨37778931899275438718988,8867029256,2,0⟩,
  ⟨37778934114756975394822,8867029256,(-1),0⟩,
  ⟨37778934114756975394824,8867029256,(-3),0⟩,
  ⟨37778934114756975394826,8867029256,(-1),0⟩,
  ⟨37778934114757008949256,8867029256,(-1),0⟩,
  ⟨37778934114757008949258,8867029256,(-3),0⟩,
  ⟨37778934114757008949260,8867029256,(-1),0⟩,
  ⟨37778934114791335133192,8867029256,(-1),0⟩,
  ⟨37778934114791335133194,8867029256,(-2),0⟩,
  ⟨37778934114791368687626,8867029256,(-1),0⟩,
  ⟨37778934114791368687628,8867029256,(-2),0⟩,
  ⟨37778967891754180673540,8867029256,1,0⟩,
  ⟨37778967891754180673542,8867029256,5,0⟩,
  ⟨37778967891754180673544,8867029256,5,0⟩,
  ⟨37778967891754180673546,8867029256,1,0⟩,
  ⟨37778967891754214227974,8867029256,1,0⟩,
  ⟨37778967891754214227976,8867029256,4,0⟩,
  ⟨37778967891754214227978,8867029256,2,0⟩,
  ⟨37778967892853692301318,8867029256,1,0⟩,
  ⟨37778967892853692301320,8867029256,3,0⟩,
  ⟨37778967892853692301322,8867029256,1,0⟩,
  ⟨37778967892853725855752,8867029256,1,0⟩,
  ⟨37778967892853725855754,8867029256,3,0⟩,
  ⟨37778967892853725855756,8867029256,1,0⟩,
  ⟨37778967926938552762374,8867029256,1,0⟩,
  ⟨37778967926938552762376,8867029256,4,0⟩,
  ⟨37778967926938552762378,8867029256,3,0⟩,
  ⟨37778967926938586316808,8867029256,1,0⟩,
  ⟨37778967926938586316810,8867029256,3,0⟩,
  ⟨37778967926938586316812,8867029256,1,0⟩,
  ⟨37778967928038064390152,8867029256,1,0⟩,
  ⟨37778967928038064390154,8867029256,2,0⟩,
  ⟨37778967928038097944586,8867029256,1,0⟩,
  ⟨37778967928038097944588,8867029256,2,0⟩,
  ⟨37778970143553994358792,8867029256,(-1),0⟩,
  ⟨37778970143553994358794,8867029256,(-2),0⟩,
  ⟨37778970143554027913226,8867029256,(-1),0⟩,
  ⟨37778970143554027913228,8867029256,(-2),0⟩,
  ⟨38959523483674573012996,8867029256,1,0⟩,
  ⟨38959523483674573012998,8867029256,5,0⟩,
  ⟨38959523483674573013000,8867029256,6,0⟩,
  ⟨38959523483674573013002,8867029256,1,0⟩,
  ⟨38959523483674606567430,8867029256,1,0⟩,
  ⟨38959523483674606567432,8867029256,4,0⟩,
  ⟨38959523483674606567434,8867029256,3,0⟩,
  ⟨38959523483708932751366,8867029256,1,0⟩,
  ⟨38959523483708932751368,8867029256,4,0⟩,
  ⟨38959523483708932751370,8867029256,3,0⟩,
  ⟨38959523483708966305800,8867029256,1,0⟩,
  ⟨38959523483708966305802,8867029256,3,0⟩,
  ⟨38959523483708966305804,8867029256,1,0⟩,
  ⟨38959523484774084640774,8867029256,1,0⟩,
  ⟨38959523484774084640776,8867029256,3,0⟩,
  ⟨38959523484774084640778,8867029256,1,0⟩,
  ⟨38959523484774118195208,8867029256,1,0⟩,
  ⟨38959523484774118195210,8867029256,3,0⟩,
  ⟨38959523484774118195212,8867029256,1,0⟩,
  ⟨38959523484808444379144,8867029256,1,0⟩,
  ⟨38959523484808444379146,8867029256,2,0⟩,
  ⟨38959523484808477933578,8867029256,1,0⟩,
  ⟨38959523484808477933580,8867029256,2,0⟩,
  ⟨38959559512471591976966,8867029256,1,0⟩,
  ⟨38959559512471591976968,8867029256,4,0⟩,
  ⟨38959559512471591976970,8867029256,3,0⟩,
  ⟨38959559512471625531400,8867029256,1,0⟩,
  ⟨38959559512471625531402,8867029256,3,0⟩,
  ⟨38959559512471625531404,8867029256,1,0⟩,
  ⟨38959559513571103604744,8867029256,1,0⟩,
  ⟨38959559513571103604746,8867029256,2,0⟩,
  ⟨38959559513571137159178,8867029256,1,0⟩,
  ⟨38959559513571137159180,8867029256,2,0⟩,
  ⟨2417851639229258349412356,8867029256,1,0⟩,
  ⟨2417851639229258349412358,8867029256,5,0⟩,
  ⟨2417851639229258349412360,8867029256,6,0⟩,
  ⟨2417851639229258349412362,8867029256,1,0⟩,
  ⟨2417851639229258382966790,8867029256,1,0⟩,
  ⟨2417851639229258382966792,8867029256,4,0⟩,
  ⟨2417851639229258382966794,8867029256,3,0⟩,
  ⟨2417851639229292709150726,8867029256,1,0⟩,
  ⟨2417851639229292709150728,8867029256,4,0⟩,
  ⟨2417851639229292709150730,8867029256,3,0⟩,
  ⟨2417851639229292742705160,8867029256,1,0⟩,
  ⟨2417851639229292742705162,8867029256,3,0⟩,
  ⟨2417851639229292742705164,8867029256,1,0⟩,
  ⟨2417851639230357861040134,8867029256,1,0⟩,
  ⟨2417851639230357861040136,8867029256,3,0⟩,
  ⟨2417851639230357861040138,8867029256,1,0⟩,
  ⟨2417851639230357894594568,8867029256,1,0⟩,
  ⟨2417851639230357894594570,8867029256,3,0⟩,
  ⟨2417851639230357894594572,8867029256,1,0⟩,
  ⟨2417851639230392220778504,8867029256,1,0⟩,
  ⟨2417851639230392220778506,8867029256,2,0⟩,
  ⟨2417851639230392254332938,8867029256,1,0⟩,
  ⟨2417851639230392254332940,8867029256,2,0⟩,
  ⟨2417851675258055368376326,8867029256,1,0⟩,
  ⟨2417851675258055368376328,8867029256,4,0⟩,
  ⟨2417851675258055368376330,8867029256,3,0⟩,
  ⟨2417851675258055401930760,8867029256,1,0⟩,
  ⟨2417851675258055401930762,8867029256,3,0⟩,
  ⟨2417851675258055401930764,8867029256,1,0⟩,
  ⟨2417851675259154880004104,8867029256,1,0⟩,
  ⟨2417851675259154880004106,8867029256,2,0⟩,
  ⟨2417851675259154913558538,8867029256,1,0⟩,
  ⟨2417851675259154913558540,8867029256,2,0⟩,
  ⟨1125899906842628,8868077832,1,0⟩,
  ⟨1125899906842630,8868077832,3,0⟩,
  ⟨1125899906842632,8868077832,1,0⟩,
  ⟨1125899940397062,8868077832,1,0⟩,
  ⟨1125899940397064,8868077832,3,0⟩,
  ⟨1125899940397066,8868077832,1,0⟩,
  ⟨1125934266580998,8868077832,1,0⟩,
  ⟨1125934266581000,8868077832,2,0⟩,
  ⟨1125934300135432,8868077832,1,0⟩,
  ⟨1125934300135434,8868077832,2,0⟩,
  ⟨37154696925806598,8868077832,1,0⟩,
  ⟨37154696925806600,8868077832,2,0⟩,
  ⟨37154696959361032,8868077832,1,0⟩,
  ⟨37154696959361034,8868077832,2,0⟩,
  ⟨1154047404513689606,8868077832,1,0⟩,
  ⟨1154047404513689608,8868077832,2,0⟩,
  ⟨1154047404547244040,8868077832,1,0⟩,
  ⟨1154047404547244042,8868077832,2,0⟩,
  ⟨1154047438873427976,8868077832,1,0⟩,
  ⟨1154047438873427978,8868077832,1,0⟩,
  ⟨1154047438906982410,8868077832,1,0⟩,
  ⟨1154047438906982412,8868077832,1,0⟩,
  ⟨1190076201532653576,8868077832,1,0⟩,
  ⟨1190076201532653578,8868077832,1,0⟩,
  ⟨1190076201566208010,8868077832,1,0⟩,
  ⟨1190076201566208012,8868077832,1,0⟩,
  ⟨73788102194745049096,8868077832,1,0⟩,
  ⟨73788102194745049098,8868077832,1,0⟩,
  ⟨73788102194778603530,8868077832,1,0⟩,
  ⟨73788102194778603532,8868077832,1,0⟩,
  ⟨37778932988857068552198,8868077832,1,0⟩,
  ⟨37778932988857068552200,8868077832,2,0⟩,
  ⟨37778932988857102106632,8868077832,1,0⟩,
  ⟨37778932988857102106634,8868077832,2,0⟩,
  ⟨37778932988891428290568,8868077832,1,0⟩,
  ⟨37778932988891428290570,8868077832,1,0⟩,
  ⟨37778932988891461845002,8868077832,1,0⟩,
  ⟨37778932988891461845004,8868077832,1,0⟩,
  ⟨37778969017654087516168,8868077832,1,0⟩,
  ⟨37778969017654087516170,8868077832,1,0⟩,
  ⟨37778969017654121070602,8868077832,1,0⟩,
  ⟨37778969017654121070604,8868077832,1,0⟩,
  ⟨36894614047325945865,8899535112,1,0⟩,
  ⟨36894614047359500299,8899535112,1,0⟩,
  ⟨36893488147419103237,8900583688,1,0⟩,
  ⟨36893488147419103239,8900583688,3,0⟩,
  ⟨36893488147419103241,8900583688,1,0⟩,
  ⟨36893488147452657671,8900583688,1,0⟩,
  ⟨36893488147452657673,8900583688,2,0⟩,
  ⟨36893489246930731015,8900583688,1,0⟩,
  ⟨36893489246930731017,8900583688,1,0⟩,
  ⟨36893489246964285449,8900583688,1,0⟩,
  ⟨36893489246964285451,8900583688,1,0⟩,
  ⟨36893523331791192071,8900583688,1,0⟩,
  ⟨36893523331791192073,8900583688,2,0⟩,
  ⟨36893523331824746505,8900583688,1,0⟩,
  ⟨36893523331824746507,8900583688,1,0⟩,
  ⟨36893524431302819849,8900583688,1,0⟩,
  ⟨36893524431336374283,8900583688,1,0⟩,
  ⟨36895739947232788489,8900583688,(-1),0⟩,
  ⟨36895739947266342923,8900583688,(-1),0⟩,
  ⟨1217485108864830406663,8900583688,1,0⟩,
  ⟨1217485108864830406665,8900583688,2,0⟩,
  ⟨1217485108864863961097,8900583688,1,0⟩,
  ⟨1217485108864863961099,8900583688,1,0⟩,
  ⟨1217485109964342034441,8900583688,1,0⟩,
  ⟨1217485109964375588875,8900583688,1,0⟩,
  ⟨36894614047325945865,8901632264,1,0⟩,
  ⟨36894614047359500299,8901632264,1,0⟩,
  ⟨1208962713102776593809416,9907216648,1,0⟩,
  ⟨1208962713102776593809418,9907216648,1,0⟩,
  ⟨1208962713102776627363850,9907216648,1,0⟩,
  ⟨1208962713103876105437194,9907216648,1,0⟩,
  ⟨1208962713103876138991628,9907216648,1,0⟩,
  ⟨1208962714228676500652042,9908265224,1,0⟩,
  ⟨1208962714228676534206476,9908265224,1,0⟩,
  ⟨1208925819614629174706181,9940771080,1,0⟩,
  ⟨1208925819614629174706183,9940771080,2,0⟩,
  ⟨1208925819614629174706185,9940771080,1,0⟩,
  ⟨1208925819614629208260615,9940771080,1,0⟩,
  ⟨1208925819614629208260617,9940771080,1,0⟩,
  ⟨1208925819614663534444551,9940771080,1,0⟩,
  ⟨1208925819614663534444553,9940771080,1,0⟩,
  ⟨1208925819614663567998985,9940771080,1,0⟩,
  ⟨1208925819615728686333959,9940771080,1,0⟩,
  ⟨1208925819615728686333961,9940771080,1,0⟩,
  ⟨1208925819615728719888393,9940771080,1,0⟩,
  ⟨1208925819615728719888395,9940771080,1,0⟩,
  ⟨1208925819615763046072329,9940771080,1,0⟩,
  ⟨1208925819615763079626763,9940771080,1,0⟩,
  ⟨1208925855643426193670151,9940771080,1,0⟩,
  ⟨1208925855643426193670153,9940771080,1,0⟩,
  ⟨1208925855643426227224585,9940771080,1,0⟩,
  ⟨1208925855644525705297929,9940771080,1,0⟩,
  ⟨1208925855644525738852363,9940771080,1,0⟩,
  ⟨1208925820740529081548807,9941819656,1,0⟩,
  ⟨1208925820740529081548809,9941819656,1,0⟩,
  ⟨1208925820740529115103241,9941819656,1,0⟩,
  ⟨1208925820740529115103243,9941819656,1,0⟩,
  ⟨1208925820740563441287177,9941819656,1,0⟩,
  ⟨1208925820740563474841611,9941819656,1,0⟩,
  ⟨1208925856769326100512777,9941819656,1,0⟩,
  ⟨1208925856769326134067211,9941819656,1,0⟩],[0, 0, 0, 22, 21, 0, 0, 0],false⟩
def pathAFirstSlackPureMemoNode28 : PureFullMemoNode := ⟨[0, 2, 3, 4, 7, 8, 9, 10, 11],[0, 2, 3, 4, 7, 8, 9, 10, 11],[⟨1208925820740529081548807,8900617513,1,0⟩,
  ⟨1208925820740529081548809,8900617513,3,0⟩,
  ⟨1208925820740529081548811,8900617513,1,0⟩,
  ⟨1208925820740529115103241,8900617513,1,0⟩,
  ⟨1208925820740529115103243,8900617513,2,0⟩,
  ⟨1208925820740563441287177,8900617513,1,0⟩,
  ⟨1208925820740563441287179,8900617513,2,0⟩,
  ⟨1208925820740563474841611,8900617513,1,0⟩,
  ⟨1208925820740563474841613,8900617513,1,0⟩,
  ⟨1208925856769326100512777,8900617513,1,0⟩,
  ⟨1208925856769326100512779,8900617513,2,0⟩,
  ⟨1208925856769326134067211,8900617513,1,0⟩,
  ⟨1208925856769326134067213,8900617513,1,0⟩,
  ⟨1208925820740529081548809,8900650281,(-1),0⟩,
  ⟨1208925820740563441287179,8900650281,(-1),0⟩,
  ⟨1208925856769326100512779,8900650281,(-1),0⟩,
  ⟨1208925819614629174706181,8901666089,1,0⟩,
  ⟨1208925819614629174706183,8901666089,4,0⟩,
  ⟨1208925819614629174706185,8901666089,3,0⟩,
  ⟨1208925819614629208260615,8901666089,1,0⟩,
  ⟨1208925819614629208260617,8901666089,2,0⟩,
  ⟨1208925819614663534444551,8901666089,1,0⟩,
  ⟨1208925819614663534444553,8901666089,3,0⟩,
  ⟨1208925819614663534444555,8901666089,1,0⟩,
  ⟨1208925819614663567998985,8901666089,1,0⟩,
  ⟨1208925819614663567998987,8901666089,1,0⟩,
  ⟨1208925819615728686333959,8901666089,1,0⟩,
  ⟨1208925819615728686333961,8901666089,3,0⟩,
  ⟨1208925819615728686333963,8901666089,1,0⟩,
  ⟨1208925819615728719888393,8901666089,1,0⟩,
  ⟨1208925819615728719888395,8901666089,2,0⟩,
  ⟨1208925819615763046072329,8901666089,1,0⟩,
  ⟨1208925819615763046072331,8901666089,2,0⟩,
  ⟨1208925819615763079626763,8901666089,1,0⟩,
  ⟨1208925819615763079626765,8901666089,1,0⟩,
  ⟨1208925855643426193670151,8901666089,1,0⟩,
  ⟨1208925855643426193670153,8901666089,3,0⟩,
  ⟨1208925855643426193670155,8901666089,1,0⟩,
  ⟨1208925855643426227224585,8901666089,1,0⟩,
  ⟨1208925855643426227224587,8901666089,1,0⟩,
  ⟨1208925855644525705297929,8901666089,1,0⟩,
  ⟨1208925855644525705297931,8901666089,2,0⟩,
  ⟨1208925855644525738852363,8901666089,1,0⟩,
  ⟨1208925855644525738852365,8901666089,1,0⟩,
  ⟨1208925819614629174706185,8901698857,1,0⟩,
  ⟨1208925819614663534444555,8901698857,1,0⟩,
  ⟨1208925855643426193670155,8901698857,1,0⟩,
  ⟨1208962714228676500652042,8934171945,1,0⟩,
  ⟨1208962714228676500652044,8934171945,1,0⟩,
  ⟨1208962714228676534206476,8934171945,1,0⟩,
  ⟨1208962714228676500652042,8934204713,1,0⟩,
  ⟨1208962714228676500652044,8934204713,1,0⟩,
  ⟨1208962713102776593809416,8935220521,1,0⟩,
  ⟨1208962713102776593809418,8935220521,2,0⟩,
  ⟨1208962713102776627363850,8935220521,1,0⟩,
  ⟨1208962713103876105437194,8935220521,1,0⟩,
  ⟨1208962713103876105437196,8935220521,1,0⟩,
  ⟨1208962713103876138991628,8935220521,1,0⟩,
  ⟨1208962713102776593809418,8935253289,(-1),0⟩,
  ⟨36894614047325945865,9940804905,1,0⟩,
  ⟨36894614047325945867,9940804905,1,0⟩,
  ⟨36894614047359500299,9940804905,1,0⟩,
  ⟨36893488147419103241,9941820713,1,0⟩,
  ⟨36893523331791192075,9941820713,1,0⟩,
  ⟨1217485108864830406667,9941820713,1,0⟩,
  ⟨36893488147419103237,9941853481,1,0⟩,
  ⟨36893488147419103239,9941853481,4,0⟩,
  ⟨36893488147419103241,9941853481,3,0⟩,
  ⟨36893488147452657671,9941853481,1,0⟩,
  ⟨36893488147452657673,9941853481,2,0⟩,
  ⟨36893489246930731015,9941853481,1,0⟩,
  ⟨36893489246930731017,9941853481,2,0⟩,
  ⟨36893489246930731019,9941853481,1,0⟩,
  ⟨36893489246964285449,9941853481,1,0⟩,
  ⟨36893489246964285451,9941853481,1,0⟩,
  ⟨36893523331791192071,9941853481,1,0⟩,
  ⟨36893523331791192073,9941853481,3,0⟩,
  ⟨36893523331791192075,9941853481,1,0⟩,
  ⟨36893523331824746505,9941853481,1,0⟩,
  ⟨36893523331824746507,9941853481,1,0⟩,
  ⟨36893524431302819849,9941853481,1,0⟩,
  ⟨36893524431302819851,9941853481,1,0⟩,
  ⟨36893524431336374283,9941853481,1,0⟩,
  ⟨36895739947232788489,9941853481,(-1),0⟩,
  ⟨36895739947232788491,9941853481,(-1),0⟩,
  ⟨36895739947266342923,9941853481,(-1),0⟩,
  ⟨1217485108864830406663,9941853481,1,0⟩,
  ⟨1217485108864830406665,9941853481,3,0⟩,
  ⟨1217485108864830406667,9941853481,1,0⟩,
  ⟨1217485108864863961097,9941853481,1,0⟩,
  ⟨1217485108864863961099,9941853481,1,0⟩,
  ⟨1217485109964342034441,9941853481,1,0⟩,
  ⟨1217485109964342034443,9941853481,1,0⟩,
  ⟨1217485109964375588875,9941853481,1,0⟩,
  ⟨36894614047325945867,9942869289,1,0⟩,
  ⟨36894614047325945865,9942902057,1,0⟩,
  ⟨36894614047325945867,9942902057,1,0⟩,
  ⟨36894614047359500299,9942902057,1,0⟩,
  ⟨1125899906842628,9974359337,1,0⟩,
  ⟨1125899906842630,9974359337,5,0⟩,
  ⟨1125899906842632,9974359337,5,0⟩,
  ⟨1125899906842634,9974359337,1,0⟩,
  ⟨1125899940397062,9974359337,1,0⟩,
  ⟨1125899940397064,9974359337,4,0⟩,
  ⟨1125899940397066,9974359337,2,0⟩,
  ⟨1125934266580998,9974359337,1,0⟩,
  ⟨1125934266581000,9974359337,4,0⟩,
  ⟨1125934266581002,9974359337,3,0⟩,
  ⟨1125934300135432,9974359337,1,0⟩,
  ⟨1125934300135434,9974359337,3,0⟩,
  ⟨1125934300135436,9974359337,1,0⟩,
  ⟨37154696925806598,9974359337,1,0⟩,
  ⟨37154696925806600,9974359337,4,0⟩,
  ⟨37154696925806602,9974359337,3,0⟩,
  ⟨37154696959361032,9974359337,1,0⟩,
  ⟨37154696959361034,9974359337,3,0⟩,
  ⟨37154696959361036,9974359337,1,0⟩,
  ⟨1154047404513689606,9974359337,1,0⟩,
  ⟨1154047404513689608,9974359337,4,0⟩,
  ⟨1154047404513689610,9974359337,2,0⟩,
  ⟨1154047404547244040,9974359337,1,0⟩,
  ⟨1154047404547244042,9974359337,3,0⟩,
  ⟨1154047438873427976,9974359337,1,0⟩,
  ⟨1154047438873427978,9974359337,3,0⟩,
  ⟨1154047438873427980,9974359337,1,0⟩,
  ⟨1154047438906982410,9974359337,1,0⟩,
  ⟨1154047438906982412,9974359337,2,0⟩,
  ⟨1190076201532653576,9974359337,1,0⟩,
  ⟨1190076201532653578,9974359337,3,0⟩,
  ⟨1190076201532653580,9974359337,1,0⟩,
  ⟨1190076201566208010,9974359337,1,0⟩,
  ⟨1190076201566208012,9974359337,2,0⟩,
  ⟨73788102194745049096,9974359337,1,0⟩,
  ⟨73788102194745049098,9974359337,3,0⟩,
  ⟨73788102194745049100,9974359337,1,0⟩,
  ⟨73788102194778603530,9974359337,1,0⟩,
  ⟨73788102194778603532,9974359337,2,0⟩,
  ⟨37778932988857068552198,9974359337,1,0⟩,
  ⟨37778932988857068552200,9974359337,4,0⟩,
  ⟨37778932988857068552202,9974359337,2,0⟩,
  ⟨37778932988857102106632,9974359337,1,0⟩,
  ⟨37778932988857102106634,9974359337,3,0⟩,
  ⟨37778932988891428290568,9974359337,1,0⟩,
  ⟨37778932988891428290570,9974359337,3,0⟩,
  ⟨37778932988891428290572,9974359337,1,0⟩,
  ⟨37778932988891461845002,9974359337,1,0⟩,
  ⟨37778932988891461845004,9974359337,2,0⟩,
  ⟨37778969017654087516168,9974359337,1,0⟩,
  ⟨37778969017654087516170,9974359337,3,0⟩,
  ⟨37778969017654087516172,9974359337,1,0⟩,
  ⟨37778969017654121070602,9974359337,1,0⟩,
  ⟨37778969017654121070604,9974359337,2,0⟩,
  ⟨1125899906842632,9974392105,1,0⟩,
  ⟨1125934266581002,9974392105,1,0⟩,
  ⟨37154696925806602,9974392105,1,0⟩,
  ⟨1154047404513689610,9974392105,1,0⟩,
  ⟨1154047438873427980,9974392105,1,0⟩,
  ⟨1190076201532653580,9974392105,1,0⟩,
  ⟨73788102194745049100,9974392105,1,0⟩,
  ⟨37778932988857068552202,9974392105,1,0⟩,
  ⟨37778932988891428290572,9974392105,1,0⟩,
  ⟨37778969017654087516172,9974392105,1,0⟩,
  ⟨6,9975375145,1,0⟩,
  ⟨34359738376,9975375145,1,0⟩,
  ⟨35184372088840,9975375145,1,0⟩,
  ⟨35218731827210,9975375145,1,0⟩,
  ⟨36028797018963976,9975375145,1,0⟩,
  ⟨36063981391052810,9975375145,1,0⟩,
  ⟨1152921504606846984,9975375145,1,0⟩,
  ⟨1152921538966585354,9975375145,1,0⟩,
  ⟨1152956688978935818,9975375145,1,0⟩,
  ⟨1152956723338674188,9975375145,1,0⟩,
  ⟨1188950301625810954,9975375145,1,0⟩,
  ⟨1188985485997899788,9975375145,1,0⟩,
  ⟨73786976294838206474,9975375145,1,0⟩,
  ⟨73787011479210295308,9975375145,1,0⟩,
  ⟨1180591620717411303432,9975375145,1,0⟩,
  ⟨1180591620751771041802,9975375145,1,0⟩,
  ⟨1180627649514430267402,9975375145,1,0⟩,
  ⟨1181744542222018150410,9975375145,1,0⟩,
  ⟨1181744542256377888780,9975375145,1,0⟩,
  ⟨1181780571019037114380,9975375145,1,0⟩,
  ⟨1254378597012249509900,9975375145,1,0⟩,
  ⟨37778931862957161709576,9975375145,1,0⟩,
  ⟨37778931862991521447946,9975375145,1,0⟩,
  ⟨37778931898141533798410,9975375145,1,0⟩,
  ⟨37778931898175893536780,9975375145,1,0⟩,
  ⟨37778967891754180673546,9975375145,1,0⟩,
  ⟨37778967926938552762380,9975375145,1,0⟩,
  ⟨38959523483674573013002,9975375145,1,0⟩,
  ⟨38959523483708932751372,9975375145,1,0⟩,
  ⟨38959559512471591976972,9975375145,1,0⟩,
  ⟨2417851639229258349412362,9975375145,1,0⟩,
  ⟨2417851639229292709150732,9975375145,1,0⟩,
  ⟨2417851675258055368376332,9975375145,1,0⟩,
  ⟨0,9975407913,1,0⟩,
  ⟨2,9975407913,9,0⟩,
  ⟨4,9975407913,24,0⟩,
  ⟨6,9975407913,20,0⟩,
  ⟨8,9975407913,4,0⟩,
  ⟨33554434,9975407913,1,0⟩,
  ⟨33554436,9975407913,7,0⟩,
  ⟨33554438,9975407913,12,0⟩,
  ⟨33554440,9975407913,4,0⟩,
  ⟨34359738370,9975407913,1,0⟩,
  ⟨34359738372,9975407913,8,0⟩,
  ⟨34359738374,9975407913,18,0⟩,
  ⟨34359738376,9975407913,11,0⟩,
  ⟨34359738378,9975407913,1,0⟩,
  ⟨34393292804,9975407913,1,0⟩,
  ⟨34393292806,9975407913,6,0⟩,
  ⟨34393292808,9975407913,8,0⟩,
  ⟨34393292810,9975407913,2,0⟩,
  ⟨1099511627778,9975407913,1,0⟩,
  ⟨1099511627780,9975407913,7,0⟩,
  ⟨1099511627782,9975407913,13,0⟩,
  ⟨1099511627784,9975407913,7,0⟩,
  ⟨1099511627786,9975407913,1,0⟩,
  ⟨1099545182212,9975407913,1,0⟩,
  ⟨1099545182214,9975407913,6,0⟩,
  ⟨1099545182216,9975407913,8,0⟩,
  ⟨1099545182218,9975407913,2,0⟩,
  ⟨1133871366148,9975407913,1,0⟩,
  ⟨1133871366150,9975407913,6,0⟩,
  ⟨1133871366152,9975407913,9,0⟩,
  ⟨1133871366154,9975407913,3,0⟩,
  ⟨1133904920582,9975407913,1,0⟩,
  ⟨1133904920584,9975407913,5,0⟩,
  ⟨1133904920586,9975407913,5,0⟩,
  ⟨1133904920588,9975407913,1,0⟩,
  ⟨35184372088834,9975407913,1,0⟩,
  ⟨35184372088836,9975407913,8,0⟩,
  ⟨35184372088838,9975407913,18,0⟩,
  ⟨35184372088840,9975407913,11,0⟩,
  ⟨35184372088842,9975407913,1,0⟩,
  ⟨35184405643268,9975407913,1,0⟩,
  ⟨35184405643270,9975407913,6,0⟩,
  ⟨35184405643272,9975407913,8,0⟩,
  ⟨35184405643274,9975407913,2,0⟩,
  ⟨35218731827204,9975407913,1,0⟩,
  ⟨35218731827206,9975407913,7,0⟩,
  ⟨35218731827208,9975407913,13,0⟩,
  ⟨35218731827210,9975407913,5,0⟩,
  ⟨35218765381638,9975407913,1,0⟩,
  ⟨35218765381640,9975407913,5,0⟩,
  ⟨35218765381642,9975407913,5,0⟩,
  ⟨35218765381644,9975407913,1,0⟩,
  ⟨36283883716612,9975407913,1,0⟩,
  ⟨36283883716614,9975407913,6,0⟩,
  ⟨36283883716616,9975407913,8,0⟩,
  ⟨36283883716618,9975407913,2,0⟩,
  ⟨36283917271046,9975407913,1,0⟩,
  ⟨36283917271048,9975407913,5,0⟩,
  ⟨36283917271050,9975407913,4,0⟩,
  ⟨36318243454982,9975407913,1,0⟩,
  ⟨36318243454984,9975407913,5,0⟩,
  ⟨36318243454986,9975407913,5,0⟩,
  ⟨36318277009416,9975407913,1,0⟩,
  ⟨36318277009418,9975407913,4,0⟩,
  ⟨36318277009420,9975407913,2,0⟩,
  ⟨2251799813685252,9975407913,(-1),0⟩,
  ⟨2251799813685254,9975407913,(-6),0⟩,
  ⟨2251799813685256,9975407913,(-8),0⟩,
  ⟨2251799813685258,9975407913,(-2),0⟩,
  ⟨2251799847239686,9975407913,(-1),0⟩,
  ⟨2251799847239688,9975407913,(-5),0⟩,
  ⟨2251799847239690,9975407913,(-4),0⟩,
  ⟨2251834173423622,9975407913,(-1),0⟩,
  ⟨2251834173423624,9975407913,(-5),0⟩,
  ⟨2251834173423626,9975407913,(-5),0⟩,
  ⟨2251834206978056,9975407913,(-1),0⟩,
  ⟨2251834206978058,9975407913,(-4),0⟩,
  ⟨2251834206978060,9975407913,(-2),0⟩,
  ⟨36028797018963970,9975407913,1,0⟩,
  ⟨36028797018963972,9975407913,8,0⟩,
  ⟨36028797018963974,9975407913,18,0⟩,
  ⟨36028797018963976,9975407913,11,0⟩,
  ⟨36028797018963978,9975407913,1,0⟩,
  ⟨36028797052518404,9975407913,1,0⟩,
  ⟨36028797052518406,9975407913,6,0⟩,
  ⟨36028797052518408,9975407913,8,0⟩,
  ⟨36028797052518410,9975407913,2,0⟩,
  ⟨36029896530591748,9975407913,1,0⟩,
  ⟨36029896530591750,9975407913,6,0⟩,
  ⟨36029896530591752,9975407913,9,0⟩,
  ⟨36029896530591754,9975407913,3,0⟩,
  ⟨36029896564146182,9975407913,1,0⟩,
  ⟨36029896564146184,9975407913,5,0⟩,
  ⟨36029896564146186,9975407913,5,0⟩,
  ⟨36029896564146188,9975407913,1,0⟩,
  ⟨36063981391052804,9975407913,1,0⟩,
  ⟨36063981391052806,9975407913,7,0⟩,
  ⟨36063981391052808,9975407913,13,0⟩,
  ⟨36063981391052810,9975407913,5,0⟩,
  ⟨36063981424607238,9975407913,1,0⟩,
  ⟨36063981424607240,9975407913,5,0⟩,
  ⟨36063981424607242,9975407913,5,0⟩,
  ⟨36063981424607244,9975407913,1,0⟩,
  ⟨36065080902680582,9975407913,1,0⟩,
  ⟨36065080902680584,9975407913,5,0⟩,
  ⟨36065080902680586,9975407913,5,0⟩,
  ⟨36065080936235016,9975407913,1,0⟩,
  ⟨36065080936235018,9975407913,4,0⟩,
  ⟨36065080936235020,9975407913,2,0⟩,
  ⟨38280596832649222,9975407913,(-1),0⟩,
  ⟨38280596832649224,9975407913,(-5),0⟩,
  ⟨38280596832649226,9975407913,(-5),0⟩,
  ⟨38280596866203656,9975407913,(-1),0⟩,
  ⟨38280596866203658,9975407913,(-4),0⟩,
  ⟨38280596866203660,9975407913,(-2),0⟩,
  ⟨1152921504606846978,9975407913,1,0⟩,
  ⟨1152921504606846980,9975407913,8,0⟩,
  ⟨1152921504606846982,9975407913,18,0⟩,
  ⟨1152921504606846984,9975407913,10,0⟩,
  ⟨1152921504640401412,9975407913,1,0⟩,
  ⟨1152921504640401414,9975407913,6,0⟩,
  ⟨1152921504640401416,9975407913,8,0⟩,
  ⟨1152921538966585348,9975407913,1,0⟩,
  ⟨1152921538966585350,9975407913,7,0⟩,
  ⟨1152921538966585352,9975407913,13,0⟩,
  ⟨1152921538966585354,9975407913,5,0⟩,
  ⟨1152921539000139782,9975407913,1,0⟩,
  ⟨1152921539000139784,9975407913,5,0⟩,
  ⟨1152921539000139786,9975407913,5,0⟩,
  ⟨1152922604118474756,9975407913,1,0⟩,
  ⟨1152922604118474758,9975407913,6,0⟩,
  ⟨1152922604118474760,9975407913,9,0⟩,
  ⟨1152922604118474762,9975407913,3,0⟩,
  ⟨1152922604152029190,9975407913,1,0⟩,
  ⟨1152922604152029192,9975407913,5,0⟩,
  ⟨1152922604152029194,9975407913,5,0⟩,
  ⟨1152922638478213126,9975407913,1,0⟩,
  ⟨1152922638478213128,9975407913,5,0⟩,
  ⟨1152922638478213130,9975407913,6,0⟩,
  ⟨1152922638478213132,9975407913,1,0⟩,
  ⟨1152922638511767560,9975407913,1,0⟩,
  ⟨1152922638511767562,9975407913,4,0⟩,
  ⟨1152922638511767564,9975407913,3,0⟩,
  ⟨1152956688978935812,9975407913,1,0⟩,
  ⟨1152956688978935814,9975407913,7,0⟩,
  ⟨1152956688978935816,9975407913,13,0⟩,
  ⟨1152956688978935818,9975407913,5,0⟩,
  ⟨1152956689012490246,9975407913,1,0⟩,
  ⟨1152956689012490248,9975407913,5,0⟩,
  ⟨1152956689012490250,9975407913,5,0⟩,
  ⟨1152956723338674182,9975407913,1,0⟩,
  ⟨1152956723338674184,9975407913,6,0⟩,
  ⟨1152956723338674186,9975407913,9,0⟩,
  ⟨1152956723338674188,9975407913,2,0⟩,
  ⟨1152956723372228616,9975407913,1,0⟩,
  ⟨1152956723372228618,9975407913,4,0⟩,
  ⟨1152956723372228620,9975407913,3,0⟩,
  ⟨1152957788490563590,9975407913,1,0⟩,
  ⟨1152957788490563592,9975407913,5,0⟩,
  ⟨1152957788490563594,9975407913,5,0⟩,
  ⟨1152957788490563596,9975407913,1,0⟩,
  ⟨1152957788524118024,9975407913,1,0⟩,
  ⟨1152957788524118026,9975407913,4,0⟩,
  ⟨1152957788524118028,9975407913,2,0⟩,
  ⟨1152957822850301960,9975407913,1,0⟩,
  ⟨1152957822850301962,9975407913,4,0⟩,
  ⟨1152957822850301964,9975407913,3,0⟩,
  ⟨1152957822883856394,9975407913,1,0⟩,
  ⟨1152957822883856396,9975407913,3,0⟩,
  ⟨1152957822883856398,9975407913,1,0⟩,
  ⟨1155173304420532230,9975407913,(-1),0⟩,
  ⟨1155173304420532232,9975407913,(-5),0⟩,
  ⟨1155173304420532234,9975407913,(-5),0⟩,
  ⟨1155173304420532236,9975407913,(-1),0⟩,
  ⟨1155173304454086664,9975407913,(-1),0⟩,
  ⟨1155173304454086666,9975407913,(-4),0⟩,
  ⟨1155173304454086668,9975407913,(-2),0⟩,
  ⟨1155173338780270600,9975407913,(-1),0⟩,
  ⟨1155173338780270602,9975407913,(-4),0⟩,
  ⟨1155173338780270604,9975407913,(-3),0⟩,
  ⟨1155173338813825034,9975407913,(-1),0⟩,
  ⟨1155173338813825036,9975407913,(-3),0⟩,
  ⟨1155173338813825038,9975407913,(-1),0⟩,
  ⟨1188950301625810948,9975407913,1,0⟩,
  ⟨1188950301625810950,9975407913,7,0⟩,
  ⟨1188950301625810952,9975407913,13,0⟩,
  ⟨1188950301625810954,9975407913,5,0⟩,
  ⟨1188950301659365382,9975407913,1,0⟩,
  ⟨1188950301659365384,9975407913,5,0⟩,
  ⟨1188950301659365386,9975407913,5,0⟩,
  ⟨1188951401137438726,9975407913,1,0⟩,
  ⟨1188951401137438728,9975407913,5,0⟩,
  ⟨1188951401137438730,9975407913,6,0⟩,
  ⟨1188951401137438732,9975407913,1,0⟩,
  ⟨1188951401170993160,9975407913,1,0⟩,
  ⟨1188951401170993162,9975407913,4,0⟩,
  ⟨1188951401170993164,9975407913,3,0⟩,
  ⟨1188985485997899782,9975407913,1,0⟩,
  ⟨1188985485997899784,9975407913,6,0⟩,
  ⟨1188985485997899786,9975407913,9,0⟩,
  ⟨1188985485997899788,9975407913,2,0⟩,
  ⟨1188985486031454216,9975407913,1,0⟩,
  ⟨1188985486031454218,9975407913,4,0⟩,
  ⟨1188985486031454220,9975407913,3,0⟩,
  ⟨1188986585509527560,9975407913,1,0⟩,
  ⟨1188986585509527562,9975407913,4,0⟩,
  ⟨1188986585509527564,9975407913,3,0⟩,
  ⟨1188986585543081994,9975407913,1,0⟩,
  ⟨1188986585543081996,9975407913,3,0⟩,
  ⟨1188986585543081998,9975407913,1,0⟩,
  ⟨1191202101439496200,9975407913,(-1),0⟩,
  ⟨1191202101439496202,9975407913,(-4),0⟩,
  ⟨1191202101439496204,9975407913,(-3),0⟩,
  ⟨1191202101473050634,9975407913,(-1),0⟩,
  ⟨1191202101473050636,9975407913,(-3),0⟩,
  ⟨1191202101473050638,9975407913,(-1),0⟩,
  ⟨73786976294838206468,9975407913,1,0⟩,
  ⟨73786976294838206470,9975407913,7,0⟩,
  ⟨73786976294838206472,9975407913,13,0⟩,
  ⟨73786976294838206474,9975407913,5,0⟩,
  ⟨73786976294871760902,9975407913,1,0⟩,
  ⟨73786976294871760904,9975407913,5,0⟩,
  ⟨73786976294871760906,9975407913,5,0⟩,
  ⟨73786977394349834246,9975407913,1,0⟩,
  ⟨73786977394349834248,9975407913,5,0⟩,
  ⟨73786977394349834250,9975407913,6,0⟩,
  ⟨73786977394349834252,9975407913,1,0⟩,
  ⟨73786977394383388680,9975407913,1,0⟩,
  ⟨73786977394383388682,9975407913,4,0⟩,
  ⟨73786977394383388684,9975407913,3,0⟩,
  ⟨73787011479210295302,9975407913,1,0⟩,
  ⟨73787011479210295304,9975407913,6,0⟩,
  ⟨73787011479210295306,9975407913,9,0⟩,
  ⟨73787011479210295308,9975407913,2,0⟩,
  ⟨73787011479243849736,9975407913,1,0⟩,
  ⟨73787011479243849738,9975407913,4,0⟩,
  ⟨73787011479243849740,9975407913,3,0⟩,
  ⟨73787012578721923080,9975407913,1,0⟩,
  ⟨73787012578721923082,9975407913,4,0⟩,
  ⟨73787012578721923084,9975407913,3,0⟩,
  ⟨73787012578755477514,9975407913,1,0⟩,
  ⟨73787012578755477516,9975407913,3,0⟩,
  ⟨73787012578755477518,9975407913,1,0⟩,
  ⟨73789228094651891720,9975407913,(-1),0⟩,
  ⟨73789228094651891722,9975407913,(-4),0⟩,
  ⟨73789228094651891724,9975407913,(-3),0⟩,
  ⟨73789228094685446154,9975407913,(-1),0⟩,
  ⟨73789228094685446156,9975407913,(-3),0⟩,
  ⟨73789228094685446158,9975407913,(-1),0⟩,
  ⟨1180591620717411303426,9975407913,1,0⟩,
  ⟨1180591620717411303428,9975407913,8,0⟩,
  ⟨1180591620717411303430,9975407913,18,0⟩,
  ⟨1180591620717411303432,9975407913,11,0⟩,
  ⟨1180591620717411303434,9975407913,1,0⟩,
  ⟨1180591620717444857860,9975407913,1,0⟩,
  ⟨1180591620717444857862,9975407913,6,0⟩,
  ⟨1180591620717444857864,9975407913,8,0⟩,
  ⟨1180591620717444857866,9975407913,2,0⟩,
  ⟨1180591620751771041796,9975407913,1,0⟩,
  ⟨1180591620751771041798,9975407913,7,0⟩,
  ⟨1180591620751771041800,9975407913,13,0⟩,
  ⟨1180591620751771041802,9975407913,5,0⟩,
  ⟨1180591620751804596230,9975407913,1,0⟩,
  ⟨1180591620751804596232,9975407913,5,0⟩,
  ⟨1180591620751804596234,9975407913,5,0⟩,
  ⟨1180591620751804596236,9975407913,1,0⟩,
  ⟨1180591621816922931204,9975407913,1,0⟩,
  ⟨1180591621816922931206,9975407913,6,0⟩,
  ⟨1180591621816922931208,9975407913,8,0⟩,
  ⟨1180591621816922931210,9975407913,2,0⟩,
  ⟨1180591621816956485638,9975407913,1,0⟩,
  ⟨1180591621816956485640,9975407913,5,0⟩,
  ⟨1180591621816956485642,9975407913,4,0⟩,
  ⟨1180591621851282669574,9975407913,1,0⟩,
  ⟨1180591621851282669576,9975407913,5,0⟩,
  ⟨1180591621851282669578,9975407913,5,0⟩,
  ⟨1180591621851316224008,9975407913,1,0⟩,
  ⟨1180591621851316224010,9975407913,4,0⟩,
  ⟨1180591621851316224012,9975407913,2,0⟩,
  ⟨1180627649514430267396,9975407913,1,0⟩,
  ⟨1180627649514430267398,9975407913,7,0⟩,
  ⟨1180627649514430267400,9975407913,13,0⟩,
  ⟨1180627649514430267402,9975407913,5,0⟩,
  ⟨1180627649514463821830,9975407913,1,0⟩,
  ⟨1180627649514463821832,9975407913,5,0⟩,
  ⟨1180627649514463821834,9975407913,5,0⟩,
  ⟨1180627649514463821836,9975407913,1,0⟩,
  ⟨1180627650613941895174,9975407913,1,0⟩,
  ⟨1180627650613941895176,9975407913,5,0⟩,
  ⟨1180627650613941895178,9975407913,5,0⟩,
  ⟨1180627650613975449608,9975407913,1,0⟩,
  ⟨1180627650613975449610,9975407913,4,0⟩,
  ⟨1180627650613975449612,9975407913,2,0⟩,
  ⟨1181744542222018150404,9975407913,1,0⟩,
  ⟨1181744542222018150406,9975407913,7,0⟩,
  ⟨1181744542222018150408,9975407913,13,0⟩,
  ⟨1181744542222018150410,9975407913,5,0⟩,
  ⟨1181744542222051704838,9975407913,1,0⟩,
  ⟨1181744542222051704840,9975407913,5,0⟩,
  ⟨1181744542222051704842,9975407913,5,0⟩,
  ⟨1181744542256377888774,9975407913,1,0⟩,
  ⟨1181744542256377888776,9975407913,6,0⟩,
  ⟨1181744542256377888778,9975407913,9,0⟩,
  ⟨1181744542256377888780,9975407913,2,0⟩,
  ⟨1181744542256411443208,9975407913,1,0⟩,
  ⟨1181744542256411443210,9975407913,4,0⟩,
  ⟨1181744542256411443212,9975407913,3,0⟩,
  ⟨1181744543321529778182,9975407913,1,0⟩,
  ⟨1181744543321529778184,9975407913,5,0⟩,
  ⟨1181744543321529778186,9975407913,5,0⟩,
  ⟨1181744543321529778188,9975407913,1,0⟩,
  ⟨1181744543321563332616,9975407913,1,0⟩,
  ⟨1181744543321563332618,9975407913,4,0⟩,
  ⟨1181744543321563332620,9975407913,2,0⟩,
  ⟨1181744543355889516552,9975407913,1,0⟩,
  ⟨1181744543355889516554,9975407913,4,0⟩,
  ⟨1181744543355889516556,9975407913,3,0⟩,
  ⟨1181744543355923070986,9975407913,1,0⟩,
  ⟨1181744543355923070988,9975407913,3,0⟩,
  ⟨1181744543355923070990,9975407913,1,0⟩,
  ⟨1181780571019037114374,9975407913,1,0⟩,
  ⟨1181780571019037114376,9975407913,6,0⟩,
  ⟨1181780571019037114378,9975407913,9,0⟩,
  ⟨1181780571019037114380,9975407913,2,0⟩,
  ⟨1181780571019070668808,9975407913,1,0⟩,
  ⟨1181780571019070668810,9975407913,4,0⟩,
  ⟨1181780571019070668812,9975407913,3,0⟩,
  ⟨1181780572118548742152,9975407913,1,0⟩,
  ⟨1181780572118548742154,9975407913,4,0⟩,
  ⟨1181780572118548742156,9975407913,3,0⟩,
  ⟨1181780572118582296586,9975407913,1,0⟩,
  ⟨1181780572118582296588,9975407913,3,0⟩,
  ⟨1181780572118582296590,9975407913,1,0⟩,
  ⟨1254378597012249509894,9975407913,1,0⟩,
  ⟨1254378597012249509896,9975407913,6,0⟩,
  ⟨1254378597012249509898,9975407913,9,0⟩,
  ⟨1254378597012249509900,9975407913,2,0⟩,
  ⟨1254378597012283064328,9975407913,1,0⟩,
  ⟨1254378597012283064330,9975407913,4,0⟩,
  ⟨1254378597012283064332,9975407913,3,0⟩,
  ⟨1254378598111761137672,9975407913,1,0⟩,
  ⟨1254378598111761137674,9975407913,4,0⟩,
  ⟨1254378598111761137676,9975407913,3,0⟩,
  ⟨1254378598111794692106,9975407913,1,0⟩,
  ⟨1254378598111794692108,9975407913,3,0⟩,
  ⟨1254378598111794692110,9975407913,1,0⟩,
  ⟨37778931862957161709570,9975407913,1,0⟩,
  ⟨37778931862957161709572,9975407913,8,0⟩,
  ⟨37778931862957161709574,9975407913,18,0⟩,
  ⟨37778931862957161709576,9975407913,10,0⟩,
  ⟨37778931862957195264004,9975407913,1,0⟩,
  ⟨37778931862957195264006,9975407913,6,0⟩,
  ⟨37778931862957195264008,9975407913,8,0⟩,
  ⟨37778931862991521447940,9975407913,1,0⟩,
  ⟨37778931862991521447942,9975407913,7,0⟩,
  ⟨37778931862991521447944,9975407913,13,0⟩,
  ⟨37778931862991521447946,9975407913,5,0⟩,
  ⟨37778931862991555002374,9975407913,1,0⟩,
  ⟨37778931862991555002376,9975407913,5,0⟩,
  ⟨37778931862991555002378,9975407913,5,0⟩,
  ⟨37778931864056673337348,9975407913,1,0⟩,
  ⟨37778931864056673337350,9975407913,6,0⟩,
  ⟨37778931864056673337352,9975407913,9,0⟩,
  ⟨37778931864056673337354,9975407913,3,0⟩,
  ⟨37778931864056706891782,9975407913,1,0⟩,
  ⟨37778931864056706891784,9975407913,5,0⟩,
  ⟨37778931864056706891786,9975407913,5,0⟩,
  ⟨37778931864091033075718,9975407913,1,0⟩,
  ⟨37778931864091033075720,9975407913,5,0⟩,
  ⟨37778931864091033075722,9975407913,6,0⟩,
  ⟨37778931864091033075724,9975407913,1,0⟩,
  ⟨37778931864091066630152,9975407913,1,0⟩,
  ⟨37778931864091066630154,9975407913,4,0⟩,
  ⟨37778931864091066630156,9975407913,3,0⟩,
  ⟨37778931898141533798404,9975407913,1,0⟩,
  ⟨37778931898141533798406,9975407913,7,0⟩,
  ⟨37778931898141533798408,9975407913,13,0⟩,
  ⟨37778931898141533798410,9975407913,5,0⟩,
  ⟨37778931898141567352838,9975407913,1,0⟩,
  ⟨37778931898141567352840,9975407913,5,0⟩,
  ⟨37778931898141567352842,9975407913,5,0⟩,
  ⟨37778931898175893536774,9975407913,1,0⟩,
  ⟨37778931898175893536776,9975407913,6,0⟩,
  ⟨37778931898175893536778,9975407913,9,0⟩,
  ⟨37778931898175893536780,9975407913,2,0⟩,
  ⟨37778931898175927091208,9975407913,1,0⟩,
  ⟨37778931898175927091210,9975407913,4,0⟩,
  ⟨37778931898175927091212,9975407913,3,0⟩,
  ⟨37778931899241045426182,9975407913,1,0⟩,
  ⟨37778931899241045426184,9975407913,5,0⟩,
  ⟨37778931899241045426186,9975407913,5,0⟩,
  ⟨37778931899241045426188,9975407913,1,0⟩,
  ⟨37778931899241078980616,9975407913,1,0⟩,
  ⟨37778931899241078980618,9975407913,4,0⟩,
  ⟨37778931899241078980620,9975407913,2,0⟩,
  ⟨37778931899275405164552,9975407913,1,0⟩,
  ⟨37778931899275405164554,9975407913,4,0⟩,
  ⟨37778931899275405164556,9975407913,3,0⟩,
  ⟨37778931899275438718986,9975407913,1,0⟩,
  ⟨37778931899275438718988,9975407913,3,0⟩,
  ⟨37778931899275438718990,9975407913,1,0⟩,
  ⟨37778934114756975394822,9975407913,(-1),0⟩,
  ⟨37778934114756975394824,9975407913,(-5),0⟩,
  ⟨37778934114756975394826,9975407913,(-5),0⟩,
  ⟨37778934114756975394828,9975407913,(-1),0⟩,
  ⟨37778934114757008949256,9975407913,(-1),0⟩,
  ⟨37778934114757008949258,9975407913,(-4),0⟩,
  ⟨37778934114757008949260,9975407913,(-2),0⟩,
  ⟨37778934114791335133192,9975407913,(-1),0⟩,
  ⟨37778934114791335133194,9975407913,(-4),0⟩,
  ⟨37778934114791335133196,9975407913,(-3),0⟩,
  ⟨37778934114791368687626,9975407913,(-1),0⟩,
  ⟨37778934114791368687628,9975407913,(-3),0⟩,
  ⟨37778934114791368687630,9975407913,(-1),0⟩,
  ⟨37778967891754180673540,9975407913,1,0⟩,
  ⟨37778967891754180673542,9975407913,7,0⟩,
  ⟨37778967891754180673544,9975407913,13,0⟩,
  ⟨37778967891754180673546,9975407913,5,0⟩,
  ⟨37778967891754214227974,9975407913,1,0⟩,
  ⟨37778967891754214227976,9975407913,5,0⟩,
  ⟨37778967891754214227978,9975407913,5,0⟩,
  ⟨37778967892853692301318,9975407913,1,0⟩,
  ⟨37778967892853692301320,9975407913,5,0⟩,
  ⟨37778967892853692301322,9975407913,6,0⟩,
  ⟨37778967892853692301324,9975407913,1,0⟩,
  ⟨37778967892853725855752,9975407913,1,0⟩,
  ⟨37778967892853725855754,9975407913,4,0⟩,
  ⟨37778967892853725855756,9975407913,3,0⟩,
  ⟨37778967926938552762374,9975407913,1,0⟩,
  ⟨37778967926938552762376,9975407913,6,0⟩,
  ⟨37778967926938552762378,9975407913,9,0⟩,
  ⟨37778967926938552762380,9975407913,2,0⟩,
  ⟨37778967926938586316808,9975407913,1,0⟩,
  ⟨37778967926938586316810,9975407913,4,0⟩,
  ⟨37778967926938586316812,9975407913,3,0⟩,
  ⟨37778967928038064390152,9975407913,1,0⟩,
  ⟨37778967928038064390154,9975407913,4,0⟩,
  ⟨37778967928038064390156,9975407913,3,0⟩,
  ⟨37778967928038097944586,9975407913,1,0⟩,
  ⟨37778967928038097944588,9975407913,3,0⟩,
  ⟨37778967928038097944590,9975407913,1,0⟩,
  ⟨37778970143553994358792,9975407913,(-1),0⟩,
  ⟨37778970143553994358794,9975407913,(-4),0⟩,
  ⟨37778970143553994358796,9975407913,(-3),0⟩,
  ⟨37778970143554027913226,9975407913,(-1),0⟩,
  ⟨37778970143554027913228,9975407913,(-3),0⟩,
  ⟨37778970143554027913230,9975407913,(-1),0⟩,
  ⟨38959523483674573012996,9975407913,1,0⟩,
  ⟨38959523483674573012998,9975407913,7,0⟩,
  ⟨38959523483674573013000,9975407913,13,0⟩,
  ⟨38959523483674573013002,9975407913,5,0⟩,
  ⟨38959523483674606567430,9975407913,1,0⟩,
  ⟨38959523483674606567432,9975407913,5,0⟩,
  ⟨38959523483674606567434,9975407913,5,0⟩,
  ⟨38959523483708932751366,9975407913,1,0⟩,
  ⟨38959523483708932751368,9975407913,6,0⟩,
  ⟨38959523483708932751370,9975407913,9,0⟩,
  ⟨38959523483708932751372,9975407913,2,0⟩,
  ⟨38959523483708966305800,9975407913,1,0⟩,
  ⟨38959523483708966305802,9975407913,4,0⟩,
  ⟨38959523483708966305804,9975407913,3,0⟩,
  ⟨38959523484774084640774,9975407913,1,0⟩,
  ⟨38959523484774084640776,9975407913,5,0⟩,
  ⟨38959523484774084640778,9975407913,5,0⟩,
  ⟨38959523484774084640780,9975407913,1,0⟩,
  ⟨38959523484774118195208,9975407913,1,0⟩,
  ⟨38959523484774118195210,9975407913,4,0⟩,
  ⟨38959523484774118195212,9975407913,2,0⟩,
  ⟨38959523484808444379144,9975407913,1,0⟩,
  ⟨38959523484808444379146,9975407913,4,0⟩,
  ⟨38959523484808444379148,9975407913,3,0⟩,
  ⟨38959523484808477933578,9975407913,1,0⟩,
  ⟨38959523484808477933580,9975407913,3,0⟩,
  ⟨38959523484808477933582,9975407913,1,0⟩,
  ⟨38959559512471591976966,9975407913,1,0⟩,
  ⟨38959559512471591976968,9975407913,6,0⟩,
  ⟨38959559512471591976970,9975407913,9,0⟩,
  ⟨38959559512471591976972,9975407913,2,0⟩,
  ⟨38959559512471625531400,9975407913,1,0⟩,
  ⟨38959559512471625531402,9975407913,4,0⟩,
  ⟨38959559512471625531404,9975407913,3,0⟩,
  ⟨38959559513571103604744,9975407913,1,0⟩,
  ⟨38959559513571103604746,9975407913,4,0⟩,
  ⟨38959559513571103604748,9975407913,3,0⟩,
  ⟨38959559513571137159178,9975407913,1,0⟩,
  ⟨38959559513571137159180,9975407913,3,0⟩,
  ⟨38959559513571137159182,9975407913,1,0⟩,
  ⟨2417851639229258349412356,9975407913,1,0⟩,
  ⟨2417851639229258349412358,9975407913,7,0⟩,
  ⟨2417851639229258349412360,9975407913,13,0⟩,
  ⟨2417851639229258349412362,9975407913,5,0⟩,
  ⟨2417851639229258382966790,9975407913,1,0⟩,
  ⟨2417851639229258382966792,9975407913,5,0⟩,
  ⟨2417851639229258382966794,9975407913,5,0⟩,
  ⟨2417851639229292709150726,9975407913,1,0⟩,
  ⟨2417851639229292709150728,9975407913,6,0⟩,
  ⟨2417851639229292709150730,9975407913,9,0⟩,
  ⟨2417851639229292709150732,9975407913,2,0⟩,
  ⟨2417851639229292742705160,9975407913,1,0⟩,
  ⟨2417851639229292742705162,9975407913,4,0⟩,
  ⟨2417851639229292742705164,9975407913,3,0⟩,
  ⟨2417851639230357861040134,9975407913,1,0⟩,
  ⟨2417851639230357861040136,9975407913,5,0⟩,
  ⟨2417851639230357861040138,9975407913,5,0⟩,
  ⟨2417851639230357861040140,9975407913,1,0⟩,
  ⟨2417851639230357894594568,9975407913,1,0⟩,
  ⟨2417851639230357894594570,9975407913,4,0⟩,
  ⟨2417851639230357894594572,9975407913,2,0⟩,
  ⟨2417851639230392220778504,9975407913,1,0⟩,
  ⟨2417851639230392220778506,9975407913,4,0⟩,
  ⟨2417851639230392220778508,9975407913,3,0⟩,
  ⟨2417851639230392254332938,9975407913,1,0⟩,
  ⟨2417851639230392254332940,9975407913,3,0⟩,
  ⟨2417851639230392254332942,9975407913,1,0⟩,
  ⟨2417851675258055368376326,9975407913,1,0⟩,
  ⟨2417851675258055368376328,9975407913,6,0⟩,
  ⟨2417851675258055368376330,9975407913,9,0⟩,
  ⟨2417851675258055368376332,9975407913,2,0⟩,
  ⟨2417851675258055401930760,9975407913,1,0⟩,
  ⟨2417851675258055401930762,9975407913,4,0⟩,
  ⟨2417851675258055401930764,9975407913,3,0⟩,
  ⟨2417851675259154880004104,9975407913,1,0⟩,
  ⟨2417851675259154880004106,9975407913,4,0⟩,
  ⟨2417851675259154880004108,9975407913,3,0⟩,
  ⟨2417851675259154913558538,9975407913,1,0⟩,
  ⟨2417851675259154913558540,9975407913,3,0⟩,
  ⟨2417851675259154913558542,9975407913,1,0⟩,
  ⟨6,9975440681,1,0⟩,
  ⟨34359738376,9975440681,1,0⟩,
  ⟨35184372088840,9975440681,1,0⟩,
  ⟨35218731827210,9975440681,1,0⟩,
  ⟨36028797018963976,9975440681,1,0⟩,
  ⟨36063981391052810,9975440681,1,0⟩,
  ⟨1152921504606846984,9975440681,1,0⟩,
  ⟨1152921538966585354,9975440681,1,0⟩,
  ⟨1152956688978935818,9975440681,1,0⟩,
  ⟨1152956723338674188,9975440681,1,0⟩,
  ⟨1188950301625810954,9975440681,1,0⟩,
  ⟨1188985485997899788,9975440681,1,0⟩,
  ⟨73786976294838206474,9975440681,1,0⟩,
  ⟨73787011479210295308,9975440681,1,0⟩,
  ⟨1180591620717411303432,9975440681,1,0⟩,
  ⟨1180591620751771041802,9975440681,1,0⟩,
  ⟨1180627649514430267402,9975440681,1,0⟩,
  ⟨1181744542222018150410,9975440681,1,0⟩,
  ⟨1181744542256377888780,9975440681,1,0⟩,
  ⟨1181780571019037114380,9975440681,1,0⟩,
  ⟨1254378597012249509900,9975440681,1,0⟩,
  ⟨37778931862957161709576,9975440681,1,0⟩,
  ⟨37778931862991521447946,9975440681,1,0⟩,
  ⟨37778931898141533798410,9975440681,1,0⟩,
  ⟨37778931898175893536780,9975440681,1,0⟩,
  ⟨37778967891754180673546,9975440681,1,0⟩,
  ⟨37778967926938552762380,9975440681,1,0⟩,
  ⟨38959523483674573013002,9975440681,1,0⟩,
  ⟨38959523483708932751372,9975440681,1,0⟩,
  ⟨38959559512471591976972,9975440681,1,0⟩,
  ⟨2417851639229258349412362,9975440681,1,0⟩,
  ⟨2417851639229292709150732,9975440681,1,0⟩,
  ⟨2417851675258055368376332,9975440681,1,0⟩,
  ⟨1125899906842632,9976423721,1,0⟩,
  ⟨1125934266581002,9976423721,1,0⟩,
  ⟨37154696925806602,9976423721,1,0⟩,
  ⟨1154047404513689610,9976423721,1,0⟩,
  ⟨1154047438873427980,9976423721,1,0⟩,
  ⟨1190076201532653580,9976423721,1,0⟩,
  ⟨73788102194745049100,9976423721,1,0⟩,
  ⟨37778932988857068552202,9976423721,1,0⟩,
  ⟨37778932988891428290572,9976423721,1,0⟩,
  ⟨37778969017654087516172,9976423721,1,0⟩,
  ⟨1125899906842628,9976456489,1,0⟩,
  ⟨1125899906842630,9976456489,5,0⟩,
  ⟨1125899906842632,9976456489,5,0⟩,
  ⟨1125899906842634,9976456489,1,0⟩,
  ⟨1125899940397062,9976456489,1,0⟩,
  ⟨1125899940397064,9976456489,4,0⟩,
  ⟨1125899940397066,9976456489,2,0⟩,
  ⟨1125934266580998,9976456489,1,0⟩,
  ⟨1125934266581000,9976456489,4,0⟩,
  ⟨1125934266581002,9976456489,3,0⟩,
  ⟨1125934300135432,9976456489,1,0⟩,
  ⟨1125934300135434,9976456489,3,0⟩,
  ⟨1125934300135436,9976456489,1,0⟩,
  ⟨37154696925806598,9976456489,1,0⟩,
  ⟨37154696925806600,9976456489,4,0⟩,
  ⟨37154696925806602,9976456489,3,0⟩,
  ⟨37154696959361032,9976456489,1,0⟩,
  ⟨37154696959361034,9976456489,3,0⟩,
  ⟨37154696959361036,9976456489,1,0⟩,
  ⟨1154047404513689606,9976456489,1,0⟩,
  ⟨1154047404513689608,9976456489,4,0⟩,
  ⟨1154047404513689610,9976456489,2,0⟩,
  ⟨1154047404547244040,9976456489,1,0⟩,
  ⟨1154047404547244042,9976456489,3,0⟩,
  ⟨1154047438873427976,9976456489,1,0⟩,
  ⟨1154047438873427978,9976456489,3,0⟩,
  ⟨1154047438873427980,9976456489,1,0⟩,
  ⟨1154047438906982410,9976456489,1,0⟩,
  ⟨1154047438906982412,9976456489,2,0⟩,
  ⟨1190076201532653576,9976456489,1,0⟩,
  ⟨1190076201532653578,9976456489,3,0⟩,
  ⟨1190076201532653580,9976456489,1,0⟩,
  ⟨1190076201566208010,9976456489,1,0⟩,
  ⟨1190076201566208012,9976456489,2,0⟩,
  ⟨73788102194745049096,9976456489,1,0⟩,
  ⟨73788102194745049098,9976456489,3,0⟩,
  ⟨73788102194745049100,9976456489,1,0⟩,
  ⟨73788102194778603530,9976456489,1,0⟩,
  ⟨73788102194778603532,9976456489,2,0⟩,
  ⟨37778932988857068552198,9976456489,1,0⟩,
  ⟨37778932988857068552200,9976456489,4,0⟩,
  ⟨37778932988857068552202,9976456489,2,0⟩,
  ⟨37778932988857102106632,9976456489,1,0⟩,
  ⟨37778932988857102106634,9976456489,3,0⟩,
  ⟨37778932988891428290568,9976456489,1,0⟩,
  ⟨37778932988891428290570,9976456489,3,0⟩,
  ⟨37778932988891428290572,9976456489,1,0⟩,
  ⟨37778932988891461845002,9976456489,1,0⟩,
  ⟨37778932988891461845004,9976456489,2,0⟩,
  ⟨37778969017654087516168,9976456489,1,0⟩,
  ⟨37778969017654087516170,9976456489,3,0⟩,
  ⟨37778969017654087516172,9976456489,1,0⟩,
  ⟨37778969017654121070602,9976456489,1,0⟩,
  ⟨37778969017654121070604,9976456489,2,0⟩,
  ⟨36894614047325945865,10007913769,1,0⟩,
  ⟨36894614047325945867,10007913769,1,0⟩,
  ⟨36894614047359500299,10007913769,1,0⟩,
  ⟨36894614047325945867,10007946537,1,0⟩,
  ⟨36893488147419103237,10008962345,1,0⟩,
  ⟨36893488147419103239,10008962345,4,0⟩,
  ⟨36893488147419103241,10008962345,3,0⟩,
  ⟨36893488147452657671,10008962345,1,0⟩,
  ⟨36893488147452657673,10008962345,2,0⟩,
  ⟨36893489246930731015,10008962345,1,0⟩,
  ⟨36893489246930731017,10008962345,2,0⟩,
  ⟨36893489246930731019,10008962345,1,0⟩,
  ⟨36893489246964285449,10008962345,1,0⟩,
  ⟨36893489246964285451,10008962345,1,0⟩,
  ⟨36893523331791192071,10008962345,1,0⟩,
  ⟨36893523331791192073,10008962345,3,0⟩,
  ⟨36893523331791192075,10008962345,1,0⟩,
  ⟨36893523331824746505,10008962345,1,0⟩,
  ⟨36893523331824746507,10008962345,1,0⟩,
  ⟨36893524431302819849,10008962345,1,0⟩,
  ⟨36893524431302819851,10008962345,1,0⟩,
  ⟨36893524431336374283,10008962345,1,0⟩,
  ⟨36895739947232788489,10008962345,(-1),0⟩,
  ⟨36895739947232788491,10008962345,(-1),0⟩,
  ⟨36895739947266342923,10008962345,(-1),0⟩,
  ⟨1217485108864830406663,10008962345,1,0⟩,
  ⟨1217485108864830406665,10008962345,3,0⟩,
  ⟨1217485108864830406667,10008962345,1,0⟩,
  ⟨1217485108864863961097,10008962345,1,0⟩,
  ⟨1217485108864863961099,10008962345,1,0⟩,
  ⟨1217485109964342034441,10008962345,1,0⟩,
  ⟨1217485109964342034443,10008962345,1,0⟩,
  ⟨1217485109964375588875,10008962345,1,0⟩,
  ⟨36893488147419103241,10008995113,1,0⟩,
  ⟨36893523331791192075,10008995113,1,0⟩,
  ⟨1217485108864830406667,10008995113,1,0⟩,
  ⟨36894614047325945865,10010010921,1,0⟩,
  ⟨36894614047325945867,10010010921,1,0⟩,
  ⟨36894614047359500299,10010010921,1,0⟩,
  ⟨1208962713102776593809418,11015562537,(-1),0⟩,
  ⟨1208962713102776593809416,11015595305,1,0⟩,
  ⟨1208962713102776593809418,11015595305,2,0⟩,
  ⟨1208962713102776627363850,11015595305,1,0⟩,
  ⟨1208962713103876105437194,11015595305,1,0⟩,
  ⟨1208962713103876105437196,11015595305,1,0⟩,
  ⟨1208962713103876138991628,11015595305,1,0⟩,
  ⟨1208962714228676500652042,11016611113,1,0⟩,
  ⟨1208962714228676500652044,11016611113,1,0⟩,
  ⟨1208962714228676500652042,11016643881,1,0⟩,
  ⟨1208962714228676500652044,11016643881,1,0⟩,
  ⟨1208962714228676534206476,11016643881,1,0⟩,
  ⟨1208925819614629174706185,11049116969,1,0⟩,
  ⟨1208925819614663534444555,11049116969,1,0⟩,
  ⟨1208925855643426193670155,11049116969,1,0⟩,
  ⟨1208925819614629174706181,11049149737,1,0⟩,
  ⟨1208925819614629174706183,11049149737,4,0⟩,
  ⟨1208925819614629174706185,11049149737,3,0⟩,
  ⟨1208925819614629208260615,11049149737,1,0⟩,
  ⟨1208925819614629208260617,11049149737,2,0⟩,
  ⟨1208925819614663534444551,11049149737,1,0⟩,
  ⟨1208925819614663534444553,11049149737,3,0⟩,
  ⟨1208925819614663534444555,11049149737,1,0⟩,
  ⟨1208925819614663567998985,11049149737,1,0⟩,
  ⟨1208925819614663567998987,11049149737,1,0⟩,
  ⟨1208925819615728686333959,11049149737,1,0⟩,
  ⟨1208925819615728686333961,11049149737,3,0⟩,
  ⟨1208925819615728686333963,11049149737,1,0⟩,
  ⟨1208925819615728719888393,11049149737,1,0⟩,
  ⟨1208925819615728719888395,11049149737,2,0⟩,
  ⟨1208925819615763046072329,11049149737,1,0⟩,
  ⟨1208925819615763046072331,11049149737,2,0⟩,
  ⟨1208925819615763079626763,11049149737,1,0⟩,
  ⟨1208925819615763079626765,11049149737,1,0⟩,
  ⟨1208925855643426193670151,11049149737,1,0⟩,
  ⟨1208925855643426193670153,11049149737,3,0⟩,
  ⟨1208925855643426193670155,11049149737,1,0⟩,
  ⟨1208925855643426227224585,11049149737,1,0⟩,
  ⟨1208925855643426227224587,11049149737,1,0⟩,
  ⟨1208925855644525705297929,11049149737,1,0⟩,
  ⟨1208925855644525705297931,11049149737,2,0⟩,
  ⟨1208925855644525738852363,11049149737,1,0⟩,
  ⟨1208925855644525738852365,11049149737,1,0⟩,
  ⟨1208925820740529081548809,11050165545,(-1),0⟩,
  ⟨1208925820740563441287179,11050165545,(-1),0⟩,
  ⟨1208925856769326100512779,11050165545,(-1),0⟩,
  ⟨1208925820740529081548807,11050198313,1,0⟩,
  ⟨1208925820740529081548809,11050198313,3,0⟩,
  ⟨1208925820740529081548811,11050198313,1,0⟩,
  ⟨1208925820740529115103241,11050198313,1,0⟩,
  ⟨1208925820740529115103243,11050198313,2,0⟩,
  ⟨1208925820740563441287177,11050198313,1,0⟩,
  ⟨1208925820740563441287179,11050198313,2,0⟩,
  ⟨1208925820740563474841611,11050198313,1,0⟩,
  ⟨1208925820740563474841613,11050198313,1,0⟩,
  ⟨1208925856769326100512777,11050198313,1,0⟩,
  ⟨1208925856769326100512779,11050198313,2,0⟩,
  ⟨1208925856769326134067211,11050198313,1,0⟩,
  ⟨1208925856769326134067213,11050198313,1,0⟩],[27, 0, 26, 0, 0, 25, 0, 0, 0],false⟩
def pathAFirstSlackPureMemoNode29 : PureFullMemoNode := ⟨[0, 2, 3, 4, 7, 8, 9, 10, 11],[1, 2, 3, 4, 7, 8, 9, 10, 11],[⟨1208925820740529081548808,8900617513,0,1⟩,
  ⟨1208925820740529081548810,8900617513,0,1⟩,
  ⟨1208925820740529115103242,8900617513,0,1⟩,
  ⟨1208925820740529115103244,8900617513,0,1⟩,
  ⟨1208925820740563441287178,8900617513,0,1⟩,
  ⟨1208925820740563474841612,8900617513,0,1⟩,
  ⟨1208925856769326100512778,8900617513,0,1⟩,
  ⟨1208925856769326134067212,8900617513,0,1⟩,
  ⟨1208925819614629174706182,8901666089,0,1⟩,
  ⟨1208925819614629174706184,8901666089,0,2⟩,
  ⟨1208925819614629174706186,8901666089,0,1⟩,
  ⟨1208925819614629208260616,8901666089,0,1⟩,
  ⟨1208925819614629208260618,8901666089,0,1⟩,
  ⟨1208925819614663534444552,8901666089,0,1⟩,
  ⟨1208925819614663534444554,8901666089,0,1⟩,
  ⟨1208925819614663567998986,8901666089,0,1⟩,
  ⟨1208925819615728686333960,8901666089,0,1⟩,
  ⟨1208925819615728686333962,8901666089,0,1⟩,
  ⟨1208925819615728719888394,8901666089,0,1⟩,
  ⟨1208925819615728719888396,8901666089,0,1⟩,
  ⟨1208925819615763046072330,8901666089,0,1⟩,
  ⟨1208925819615763079626764,8901666089,0,1⟩,
  ⟨1208925855643426193670152,8901666089,0,1⟩,
  ⟨1208925855643426193670154,8901666089,0,1⟩,
  ⟨1208925855643426227224586,8901666089,0,1⟩,
  ⟨1208925855644525705297930,8901666089,0,1⟩,
  ⟨1208925855644525738852364,8901666089,0,1⟩,
  ⟨1208962714228676500652043,8934171945,0,1⟩,
  ⟨1208962714228676534206477,8934171945,0,1⟩,
  ⟨1208962713102776593809417,8935220521,0,1⟩,
  ⟨1208962713102776593809419,8935220521,0,1⟩,
  ⟨1208962713102776627363851,8935220521,0,1⟩,
  ⟨1208962713103876105437195,8935220521,0,1⟩,
  ⟨1208962713103876138991629,8935220521,0,1⟩,
  ⟨36894614047325945866,9940804905,0,1⟩,
  ⟨36894614047359500300,9940804905,0,1⟩,
  ⟨36893488147419103238,9941853481,0,1⟩,
  ⟨36893488147419103240,9941853481,0,3⟩,
  ⟨36893488147419103242,9941853481,0,1⟩,
  ⟨36893488147452657672,9941853481,0,1⟩,
  ⟨36893488147452657674,9941853481,0,2⟩,
  ⟨36893489246930731016,9941853481,0,1⟩,
  ⟨36893489246930731018,9941853481,0,1⟩,
  ⟨36893489246964285450,9941853481,0,1⟩,
  ⟨36893489246964285452,9941853481,0,1⟩,
  ⟨36893523331791192072,9941853481,0,1⟩,
  ⟨36893523331791192074,9941853481,0,2⟩,
  ⟨36893523331824746506,9941853481,0,1⟩,
  ⟨36893523331824746508,9941853481,0,1⟩,
  ⟨36893524431302819850,9941853481,0,1⟩,
  ⟨36893524431336374284,9941853481,0,1⟩,
  ⟨36895739947232788490,9941853481,0,(-1)⟩,
  ⟨36895739947266342924,9941853481,0,(-1)⟩,
  ⟨1217485108864830406664,9941853481,0,1⟩,
  ⟨1217485108864830406666,9941853481,0,2⟩,
  ⟨1217485108864863961098,9941853481,0,1⟩,
  ⟨1217485108864863961100,9941853481,0,1⟩,
  ⟨1217485109964342034442,9941853481,0,1⟩,
  ⟨1217485109964375588876,9941853481,0,1⟩,
  ⟨36894614047325945866,9942902057,0,1⟩,
  ⟨36894614047359500300,9942902057,0,1⟩,
  ⟨1125899906842629,9974359337,0,1⟩,
  ⟨1125899906842631,9974359337,0,3⟩,
  ⟨1125899906842633,9974359337,0,1⟩,
  ⟨1125899940397063,9974359337,0,1⟩,
  ⟨1125899940397065,9974359337,0,3⟩,
  ⟨1125899940397067,9974359337,0,1⟩,
  ⟨1125934266580999,9974359337,0,1⟩,
  ⟨1125934266581001,9974359337,0,2⟩,
  ⟨1125934300135433,9974359337,0,1⟩,
  ⟨1125934300135435,9974359337,0,2⟩,
  ⟨37154696925806599,9974359337,0,1⟩,
  ⟨37154696925806601,9974359337,0,2⟩,
  ⟨37154696959361033,9974359337,0,1⟩,
  ⟨37154696959361035,9974359337,0,2⟩,
  ⟨1154047404513689607,9974359337,0,1⟩,
  ⟨1154047404513689609,9974359337,0,2⟩,
  ⟨1154047404547244041,9974359337,0,1⟩,
  ⟨1154047404547244043,9974359337,0,2⟩,
  ⟨1154047438873427977,9974359337,0,1⟩,
  ⟨1154047438873427979,9974359337,0,1⟩,
  ⟨1154047438906982411,9974359337,0,1⟩,
  ⟨1154047438906982413,9974359337,0,1⟩,
  ⟨1190076201532653577,9974359337,0,1⟩,
  ⟨1190076201532653579,9974359337,0,1⟩,
  ⟨1190076201566208011,9974359337,0,1⟩,
  ⟨1190076201566208013,9974359337,0,1⟩,
  ⟨73788102194745049097,9974359337,0,1⟩,
  ⟨73788102194745049099,9974359337,0,1⟩,
  ⟨73788102194778603531,9974359337,0,1⟩,
  ⟨73788102194778603533,9974359337,0,1⟩,
  ⟨37778932988857068552199,9974359337,0,1⟩,
  ⟨37778932988857068552201,9974359337,0,2⟩,
  ⟨37778932988857102106633,9974359337,0,1⟩,
  ⟨37778932988857102106635,9974359337,0,2⟩,
  ⟨37778932988891428290569,9974359337,0,1⟩,
  ⟨37778932988891428290571,9974359337,0,1⟩,
  ⟨37778932988891461845003,9974359337,0,1⟩,
  ⟨37778932988891461845005,9974359337,0,1⟩,
  ⟨37778969017654087516169,9974359337,0,1⟩,
  ⟨37778969017654087516171,9974359337,0,1⟩,
  ⟨37778969017654121070603,9974359337,0,1⟩,
  ⟨37778969017654121070605,9974359337,0,1⟩,
  ⟨1,9975407913,0,1⟩,
  ⟨3,9975407913,0,7⟩,
  ⟨5,9975407913,0,13⟩,
  ⟨7,9975407913,0,7⟩,
  ⟨9,9975407913,0,1⟩,
  ⟨33554435,9975407913,0,1⟩,
  ⟨33554437,9975407913,0,6⟩,
  ⟨33554439,9975407913,0,8⟩,
  ⟨33554441,9975407913,0,2⟩,
  ⟨34359738371,9975407913,0,1⟩,
  ⟨34359738373,9975407913,0,6⟩,
  ⟨34359738375,9975407913,0,8⟩,
  ⟨34359738377,9975407913,0,2⟩,
  ⟨34393292805,9975407913,0,1⟩,
  ⟨34393292807,9975407913,0,5⟩,
  ⟨34393292809,9975407913,0,4⟩,
  ⟨1099511627779,9975407913,0,1⟩,
  ⟨1099511627781,9975407913,0,5⟩,
  ⟨1099511627783,9975407913,0,5⟩,
  ⟨1099511627785,9975407913,0,1⟩,
  ⟨1099545182213,9975407913,0,1⟩,
  ⟨1099545182215,9975407913,0,5⟩,
  ⟨1099545182217,9975407913,0,5⟩,
  ⟨1099545182219,9975407913,0,1⟩,
  ⟨1133871366149,9975407913,0,1⟩,
  ⟨1133871366151,9975407913,0,4⟩,
  ⟨1133871366153,9975407913,0,2⟩,
  ⟨1133904920583,9975407913,0,1⟩,
  ⟨1133904920585,9975407913,0,4⟩,
  ⟨1133904920587,9975407913,0,2⟩,
  ⟨35184372088835,9975407913,0,1⟩,
  ⟨35184372088837,9975407913,0,6⟩,
  ⟨35184372088839,9975407913,0,9⟩,
  ⟨35184372088841,9975407913,0,3⟩,
  ⟨35184405643269,9975407913,0,1⟩,
  ⟨35184405643271,9975407913,0,5⟩,
  ⟨35184405643273,9975407913,0,5⟩,
  ⟨35184405643275,9975407913,0,1⟩,
  ⟨35218731827205,9975407913,0,1⟩,
  ⟨35218731827207,9975407913,0,5⟩,
  ⟨35218731827209,9975407913,0,5⟩,
  ⟨35218765381639,9975407913,0,1⟩,
  ⟨35218765381641,9975407913,0,4⟩,
  ⟨35218765381643,9975407913,0,2⟩,
  ⟨36283883716613,9975407913,0,1⟩,
  ⟨36283883716615,9975407913,0,4⟩,
  ⟨36283883716617,9975407913,0,2⟩,
  ⟨36283917271047,9975407913,0,1⟩,
  ⟨36283917271049,9975407913,0,4⟩,
  ⟨36283917271051,9975407913,0,2⟩,
  ⟨36318243454983,9975407913,0,1⟩,
  ⟨36318243454985,9975407913,0,3⟩,
  ⟨36318277009417,9975407913,0,1⟩,
  ⟨36318277009419,9975407913,0,3⟩,
  ⟨2251799813685253,9975407913,0,(-1)⟩,
  ⟨2251799813685255,9975407913,0,(-4)⟩,
  ⟨2251799813685257,9975407913,0,(-2)⟩,
  ⟨2251799847239687,9975407913,0,(-1)⟩,
  ⟨2251799847239689,9975407913,0,(-4)⟩,
  ⟨2251799847239691,9975407913,0,(-2)⟩,
  ⟨2251834173423623,9975407913,0,(-1)⟩,
  ⟨2251834173423625,9975407913,0,(-3)⟩,
  ⟨2251834206978057,9975407913,0,(-1)⟩,
  ⟨2251834206978059,9975407913,0,(-3)⟩,
  ⟨36028797018963971,9975407913,0,1⟩,
  ⟨36028797018963973,9975407913,0,6⟩,
  ⟨36028797018963975,9975407913,0,8⟩,
  ⟨36028797018963977,9975407913,0,2⟩,
  ⟨36028797052518405,9975407913,0,1⟩,
  ⟨36028797052518407,9975407913,0,5⟩,
  ⟨36028797052518409,9975407913,0,4⟩,
  ⟨36029896530591749,9975407913,0,1⟩,
  ⟨36029896530591751,9975407913,0,4⟩,
  ⟨36029896530591753,9975407913,0,2⟩,
  ⟨36029896564146183,9975407913,0,1⟩,
  ⟨36029896564146185,9975407913,0,4⟩,
  ⟨36029896564146187,9975407913,0,2⟩,
  ⟨36063981391052805,9975407913,0,1⟩,
  ⟨36063981391052807,9975407913,0,5⟩,
  ⟨36063981391052809,9975407913,0,5⟩,
  ⟨36063981424607239,9975407913,0,1⟩,
  ⟨36063981424607241,9975407913,0,4⟩,
  ⟨36063981424607243,9975407913,0,2⟩,
  ⟨36065080902680583,9975407913,0,1⟩,
  ⟨36065080902680585,9975407913,0,3⟩,
  ⟨36065080936235017,9975407913,0,1⟩,
  ⟨36065080936235019,9975407913,0,3⟩,
  ⟨38280596832649223,9975407913,0,(-1)⟩,
  ⟨38280596832649225,9975407913,0,(-3)⟩,
  ⟨38280596866203657,9975407913,0,(-1)⟩,
  ⟨38280596866203659,9975407913,0,(-3)⟩,
  ⟨1152921504606846979,9975407913,0,1⟩,
  ⟨1152921504606846981,9975407913,0,6⟩,
  ⟨1152921504606846983,9975407913,0,9⟩,
  ⟨1152921504606846985,9975407913,0,3⟩,
  ⟨1152921504640401413,9975407913,0,1⟩,
  ⟨1152921504640401415,9975407913,0,5⟩,
  ⟨1152921504640401417,9975407913,0,5⟩,
  ⟨1152921538966585349,9975407913,0,1⟩,
  ⟨1152921538966585351,9975407913,0,5⟩,
  ⟨1152921538966585353,9975407913,0,5⟩,
  ⟨1152921538966585355,9975407913,0,1⟩,
  ⟨1152921539000139783,9975407913,0,1⟩,
  ⟨1152921539000139785,9975407913,0,4⟩,
  ⟨1152921539000139787,9975407913,0,2⟩,
  ⟨1152922604118474757,9975407913,0,1⟩,
  ⟨1152922604118474759,9975407913,0,4⟩,
  ⟨1152922604118474761,9975407913,0,3⟩,
  ⟨1152922604152029191,9975407913,0,1⟩,
  ⟨1152922604152029193,9975407913,0,4⟩,
  ⟨1152922604152029195,9975407913,0,3⟩,
  ⟨1152922638478213127,9975407913,0,1⟩,
  ⟨1152922638478213129,9975407913,0,3⟩,
  ⟨1152922638478213131,9975407913,0,1⟩,
  ⟨1152922638511767561,9975407913,0,1⟩,
  ⟨1152922638511767563,9975407913,0,3⟩,
  ⟨1152922638511767565,9975407913,0,1⟩,
  ⟨1152956688978935813,9975407913,0,1⟩,
  ⟨1152956688978935815,9975407913,0,5⟩,
  ⟨1152956688978935817,9975407913,0,6⟩,
  ⟨1152956688978935819,9975407913,0,1⟩,
  ⟨1152956689012490247,9975407913,0,1⟩,
  ⟨1152956689012490249,9975407913,0,4⟩,
  ⟨1152956689012490251,9975407913,0,3⟩,
  ⟨1152956723338674183,9975407913,0,1⟩,
  ⟨1152956723338674185,9975407913,0,4⟩,
  ⟨1152956723338674187,9975407913,0,3⟩,
  ⟨1152956723372228617,9975407913,0,1⟩,
  ⟨1152956723372228619,9975407913,0,3⟩,
  ⟨1152956723372228621,9975407913,0,1⟩,
  ⟨1152957788490563591,9975407913,0,1⟩,
  ⟨1152957788490563593,9975407913,0,3⟩,
  ⟨1152957788490563595,9975407913,0,1⟩,
  ⟨1152957788524118025,9975407913,0,1⟩,
  ⟨1152957788524118027,9975407913,0,3⟩,
  ⟨1152957788524118029,9975407913,0,1⟩,
  ⟨1152957822850301961,9975407913,0,1⟩,
  ⟨1152957822850301963,9975407913,0,2⟩,
  ⟨1152957822883856395,9975407913,0,1⟩,
  ⟨1152957822883856397,9975407913,0,2⟩,
  ⟨1155173304420532231,9975407913,0,(-1)⟩,
  ⟨1155173304420532233,9975407913,0,(-3)⟩,
  ⟨1155173304420532235,9975407913,0,(-1)⟩,
  ⟨1155173304454086665,9975407913,0,(-1)⟩,
  ⟨1155173304454086667,9975407913,0,(-3)⟩,
  ⟨1155173304454086669,9975407913,0,(-1)⟩,
  ⟨1155173338780270601,9975407913,0,(-1)⟩,
  ⟨1155173338780270603,9975407913,0,(-2)⟩,
  ⟨1155173338813825035,9975407913,0,(-1)⟩,
  ⟨1155173338813825037,9975407913,0,(-2)⟩,
  ⟨1188950301625810949,9975407913,0,1⟩,
  ⟨1188950301625810951,9975407913,0,5⟩,
  ⟨1188950301625810953,9975407913,0,5⟩,
  ⟨1188950301625810955,9975407913,0,1⟩,
  ⟨1188950301659365383,9975407913,0,1⟩,
  ⟨1188950301659365385,9975407913,0,4⟩,
  ⟨1188950301659365387,9975407913,0,2⟩,
  ⟨1188951401137438727,9975407913,0,1⟩,
  ⟨1188951401137438729,9975407913,0,3⟩,
  ⟨1188951401137438731,9975407913,0,1⟩,
  ⟨1188951401170993161,9975407913,0,1⟩,
  ⟨1188951401170993163,9975407913,0,3⟩,
  ⟨1188951401170993165,9975407913,0,1⟩,
  ⟨1188985485997899783,9975407913,0,1⟩,
  ⟨1188985485997899785,9975407913,0,4⟩,
  ⟨1188985485997899787,9975407913,0,3⟩,
  ⟨1188985486031454217,9975407913,0,1⟩,
  ⟨1188985486031454219,9975407913,0,3⟩,
  ⟨1188985486031454221,9975407913,0,1⟩,
  ⟨1188986585509527561,9975407913,0,1⟩,
  ⟨1188986585509527563,9975407913,0,2⟩,
  ⟨1188986585543081995,9975407913,0,1⟩,
  ⟨1188986585543081997,9975407913,0,2⟩,
  ⟨1191202101439496201,9975407913,0,(-1)⟩,
  ⟨1191202101439496203,9975407913,0,(-2)⟩,
  ⟨1191202101473050635,9975407913,0,(-1)⟩,
  ⟨1191202101473050637,9975407913,0,(-2)⟩,
  ⟨73786976294838206469,9975407913,0,1⟩,
  ⟨73786976294838206471,9975407913,0,5⟩,
  ⟨73786976294838206473,9975407913,0,5⟩,
  ⟨73786976294838206475,9975407913,0,1⟩,
  ⟨73786976294871760903,9975407913,0,1⟩,
  ⟨73786976294871760905,9975407913,0,4⟩,
  ⟨73786976294871760907,9975407913,0,2⟩,
  ⟨73786977394349834247,9975407913,0,1⟩,
  ⟨73786977394349834249,9975407913,0,3⟩,
  ⟨73786977394349834251,9975407913,0,1⟩,
  ⟨73786977394383388681,9975407913,0,1⟩,
  ⟨73786977394383388683,9975407913,0,3⟩,
  ⟨73786977394383388685,9975407913,0,1⟩,
  ⟨73787011479210295303,9975407913,0,1⟩,
  ⟨73787011479210295305,9975407913,0,4⟩,
  ⟨73787011479210295307,9975407913,0,3⟩,
  ⟨73787011479243849737,9975407913,0,1⟩,
  ⟨73787011479243849739,9975407913,0,3⟩,
  ⟨73787011479243849741,9975407913,0,1⟩,
  ⟨73787012578721923081,9975407913,0,1⟩,
  ⟨73787012578721923083,9975407913,0,2⟩,
  ⟨73787012578755477515,9975407913,0,1⟩,
  ⟨73787012578755477517,9975407913,0,2⟩,
  ⟨73789228094651891721,9975407913,0,(-1)⟩,
  ⟨73789228094651891723,9975407913,0,(-2)⟩,
  ⟨73789228094685446155,9975407913,0,(-1)⟩,
  ⟨73789228094685446157,9975407913,0,(-2)⟩,
  ⟨1180591620717411303427,9975407913,0,1⟩,
  ⟨1180591620717411303429,9975407913,0,6⟩,
  ⟨1180591620717411303431,9975407913,0,9⟩,
  ⟨1180591620717411303433,9975407913,0,3⟩,
  ⟨1180591620717444857861,9975407913,0,1⟩,
  ⟨1180591620717444857863,9975407913,0,5⟩,
  ⟨1180591620717444857865,9975407913,0,5⟩,
  ⟨1180591620717444857867,9975407913,0,1⟩,
  ⟨1180591620751771041797,9975407913,0,1⟩,
  ⟨1180591620751771041799,9975407913,0,5⟩,
  ⟨1180591620751771041801,9975407913,0,5⟩,
  ⟨1180591620751804596231,9975407913,0,1⟩,
  ⟨1180591620751804596233,9975407913,0,4⟩,
  ⟨1180591620751804596235,9975407913,0,2⟩,
  ⟨1180591621816922931205,9975407913,0,1⟩,
  ⟨1180591621816922931207,9975407913,0,4⟩,
  ⟨1180591621816922931209,9975407913,0,2⟩,
  ⟨1180591621816956485639,9975407913,0,1⟩,
  ⟨1180591621816956485641,9975407913,0,4⟩,
  ⟨1180591621816956485643,9975407913,0,2⟩,
  ⟨1180591621851282669575,9975407913,0,1⟩,
  ⟨1180591621851282669577,9975407913,0,3⟩,
  ⟨1180591621851316224009,9975407913,0,1⟩,
  ⟨1180591621851316224011,9975407913,0,3⟩,
  ⟨1180627649514430267397,9975407913,0,1⟩,
  ⟨1180627649514430267399,9975407913,0,5⟩,
  ⟨1180627649514430267401,9975407913,0,5⟩,
  ⟨1180627649514463821831,9975407913,0,1⟩,
  ⟨1180627649514463821833,9975407913,0,4⟩,
  ⟨1180627649514463821835,9975407913,0,2⟩,
  ⟨1180627650613941895175,9975407913,0,1⟩,
  ⟨1180627650613941895177,9975407913,0,3⟩,
  ⟨1180627650613975449609,9975407913,0,1⟩,
  ⟨1180627650613975449611,9975407913,0,3⟩,
  ⟨1181744542222018150405,9975407913,0,1⟩,
  ⟨1181744542222018150407,9975407913,0,5⟩,
  ⟨1181744542222018150409,9975407913,0,6⟩,
  ⟨1181744542222018150411,9975407913,0,1⟩,
  ⟨1181744542222051704839,9975407913,0,1⟩,
  ⟨1181744542222051704841,9975407913,0,4⟩,
  ⟨1181744542222051704843,9975407913,0,3⟩,
  ⟨1181744542256377888775,9975407913,0,1⟩,
  ⟨1181744542256377888777,9975407913,0,4⟩,
  ⟨1181744542256377888779,9975407913,0,3⟩,
  ⟨1181744542256411443209,9975407913,0,1⟩,
  ⟨1181744542256411443211,9975407913,0,3⟩,
  ⟨1181744542256411443213,9975407913,0,1⟩,
  ⟨1181744543321529778183,9975407913,0,1⟩,
  ⟨1181744543321529778185,9975407913,0,3⟩,
  ⟨1181744543321529778187,9975407913,0,1⟩,
  ⟨1181744543321563332617,9975407913,0,1⟩,
  ⟨1181744543321563332619,9975407913,0,3⟩,
  ⟨1181744543321563332621,9975407913,0,1⟩,
  ⟨1181744543355889516553,9975407913,0,1⟩,
  ⟨1181744543355889516555,9975407913,0,2⟩,
  ⟨1181744543355923070987,9975407913,0,1⟩,
  ⟨1181744543355923070989,9975407913,0,2⟩,
  ⟨1181780571019037114375,9975407913,0,1⟩,
  ⟨1181780571019037114377,9975407913,0,4⟩,
  ⟨1181780571019037114379,9975407913,0,3⟩,
  ⟨1181780571019070668809,9975407913,0,1⟩,
  ⟨1181780571019070668811,9975407913,0,3⟩,
  ⟨1181780571019070668813,9975407913,0,1⟩,
  ⟨1181780572118548742153,9975407913,0,1⟩,
  ⟨1181780572118548742155,9975407913,0,2⟩,
  ⟨1181780572118582296587,9975407913,0,1⟩,
  ⟨1181780572118582296589,9975407913,0,2⟩,
  ⟨1254378597012249509895,9975407913,0,1⟩,
  ⟨1254378597012249509897,9975407913,0,4⟩,
  ⟨1254378597012249509899,9975407913,0,3⟩,
  ⟨1254378597012283064329,9975407913,0,1⟩,
  ⟨1254378597012283064331,9975407913,0,3⟩,
  ⟨1254378597012283064333,9975407913,0,1⟩,
  ⟨1254378598111761137673,9975407913,0,1⟩,
  ⟨1254378598111761137675,9975407913,0,2⟩,
  ⟨1254378598111794692107,9975407913,0,1⟩,
  ⟨1254378598111794692109,9975407913,0,2⟩,
  ⟨37778931862957161709571,9975407913,0,1⟩,
  ⟨37778931862957161709573,9975407913,0,6⟩,
  ⟨37778931862957161709575,9975407913,0,9⟩,
  ⟨37778931862957161709577,9975407913,0,3⟩,
  ⟨37778931862957195264005,9975407913,0,1⟩,
  ⟨37778931862957195264007,9975407913,0,5⟩,
  ⟨37778931862957195264009,9975407913,0,5⟩,
  ⟨37778931862991521447941,9975407913,0,1⟩,
  ⟨37778931862991521447943,9975407913,0,5⟩,
  ⟨37778931862991521447945,9975407913,0,5⟩,
  ⟨37778931862991521447947,9975407913,0,1⟩,
  ⟨37778931862991555002375,9975407913,0,1⟩,
  ⟨37778931862991555002377,9975407913,0,4⟩,
  ⟨37778931862991555002379,9975407913,0,2⟩,
  ⟨37778931864056673337349,9975407913,0,1⟩,
  ⟨37778931864056673337351,9975407913,0,4⟩,
  ⟨37778931864056673337353,9975407913,0,3⟩,
  ⟨37778931864056706891783,9975407913,0,1⟩,
  ⟨37778931864056706891785,9975407913,0,4⟩,
  ⟨37778931864056706891787,9975407913,0,3⟩,
  ⟨37778931864091033075719,9975407913,0,1⟩,
  ⟨37778931864091033075721,9975407913,0,3⟩,
  ⟨37778931864091033075723,9975407913,0,1⟩,
  ⟨37778931864091066630153,9975407913,0,1⟩,
  ⟨37778931864091066630155,9975407913,0,3⟩,
  ⟨37778931864091066630157,9975407913,0,1⟩,
  ⟨37778931898141533798405,9975407913,0,1⟩,
  ⟨37778931898141533798407,9975407913,0,5⟩,
  ⟨37778931898141533798409,9975407913,0,6⟩,
  ⟨37778931898141533798411,9975407913,0,1⟩,
  ⟨37778931898141567352839,9975407913,0,1⟩,
  ⟨37778931898141567352841,9975407913,0,4⟩,
  ⟨37778931898141567352843,9975407913,0,3⟩,
  ⟨37778931898175893536775,9975407913,0,1⟩,
  ⟨37778931898175893536777,9975407913,0,4⟩,
  ⟨37778931898175893536779,9975407913,0,3⟩,
  ⟨37778931898175927091209,9975407913,0,1⟩,
  ⟨37778931898175927091211,9975407913,0,3⟩,
  ⟨37778931898175927091213,9975407913,0,1⟩,
  ⟨37778931899241045426183,9975407913,0,1⟩,
  ⟨37778931899241045426185,9975407913,0,3⟩,
  ⟨37778931899241045426187,9975407913,0,1⟩,
  ⟨37778931899241078980617,9975407913,0,1⟩,
  ⟨37778931899241078980619,9975407913,0,3⟩,
  ⟨37778931899241078980621,9975407913,0,1⟩,
  ⟨37778931899275405164553,9975407913,0,1⟩,
  ⟨37778931899275405164555,9975407913,0,2⟩,
  ⟨37778931899275438718987,9975407913,0,1⟩,
  ⟨37778931899275438718989,9975407913,0,2⟩,
  ⟨37778934114756975394823,9975407913,0,(-1)⟩,
  ⟨37778934114756975394825,9975407913,0,(-3)⟩,
  ⟨37778934114756975394827,9975407913,0,(-1)⟩,
  ⟨37778934114757008949257,9975407913,0,(-1)⟩,
  ⟨37778934114757008949259,9975407913,0,(-3)⟩,
  ⟨37778934114757008949261,9975407913,0,(-1)⟩,
  ⟨37778934114791335133193,9975407913,0,(-1)⟩,
  ⟨37778934114791335133195,9975407913,0,(-2)⟩,
  ⟨37778934114791368687627,9975407913,0,(-1)⟩,
  ⟨37778934114791368687629,9975407913,0,(-2)⟩,
  ⟨37778967891754180673541,9975407913,0,1⟩,
  ⟨37778967891754180673543,9975407913,0,5⟩,
  ⟨37778967891754180673545,9975407913,0,5⟩,
  ⟨37778967891754180673547,9975407913,0,1⟩,
  ⟨37778967891754214227975,9975407913,0,1⟩,
  ⟨37778967891754214227977,9975407913,0,4⟩,
  ⟨37778967891754214227979,9975407913,0,2⟩,
  ⟨37778967892853692301319,9975407913,0,1⟩,
  ⟨37778967892853692301321,9975407913,0,3⟩,
  ⟨37778967892853692301323,9975407913,0,1⟩,
  ⟨37778967892853725855753,9975407913,0,1⟩,
  ⟨37778967892853725855755,9975407913,0,3⟩,
  ⟨37778967892853725855757,9975407913,0,1⟩,
  ⟨37778967926938552762375,9975407913,0,1⟩,
  ⟨37778967926938552762377,9975407913,0,4⟩,
  ⟨37778967926938552762379,9975407913,0,3⟩,
  ⟨37778967926938586316809,9975407913,0,1⟩,
  ⟨37778967926938586316811,9975407913,0,3⟩,
  ⟨37778967926938586316813,9975407913,0,1⟩,
  ⟨37778967928038064390153,9975407913,0,1⟩,
  ⟨37778967928038064390155,9975407913,0,2⟩,
  ⟨37778967928038097944587,9975407913,0,1⟩,
  ⟨37778967928038097944589,9975407913,0,2⟩,
  ⟨37778970143553994358793,9975407913,0,(-1)⟩,
  ⟨37778970143553994358795,9975407913,0,(-2)⟩,
  ⟨37778970143554027913227,9975407913,0,(-1)⟩,
  ⟨37778970143554027913229,9975407913,0,(-2)⟩,
  ⟨38959523483674573012997,9975407913,0,1⟩,
  ⟨38959523483674573012999,9975407913,0,5⟩,
  ⟨38959523483674573013001,9975407913,0,6⟩,
  ⟨38959523483674573013003,9975407913,0,1⟩,
  ⟨38959523483674606567431,9975407913,0,1⟩,
  ⟨38959523483674606567433,9975407913,0,4⟩,
  ⟨38959523483674606567435,9975407913,0,3⟩,
  ⟨38959523483708932751367,9975407913,0,1⟩,
  ⟨38959523483708932751369,9975407913,0,4⟩,
  ⟨38959523483708932751371,9975407913,0,3⟩,
  ⟨38959523483708966305801,9975407913,0,1⟩,
  ⟨38959523483708966305803,9975407913,0,3⟩,
  ⟨38959523483708966305805,9975407913,0,1⟩,
  ⟨38959523484774084640775,9975407913,0,1⟩,
  ⟨38959523484774084640777,9975407913,0,3⟩,
  ⟨38959523484774084640779,9975407913,0,1⟩,
  ⟨38959523484774118195209,9975407913,0,1⟩,
  ⟨38959523484774118195211,9975407913,0,3⟩,
  ⟨38959523484774118195213,9975407913,0,1⟩,
  ⟨38959523484808444379145,9975407913,0,1⟩,
  ⟨38959523484808444379147,9975407913,0,2⟩,
  ⟨38959523484808477933579,9975407913,0,1⟩,
  ⟨38959523484808477933581,9975407913,0,2⟩,
  ⟨38959559512471591976967,9975407913,0,1⟩,
  ⟨38959559512471591976969,9975407913,0,4⟩,
  ⟨38959559512471591976971,9975407913,0,3⟩,
  ⟨38959559512471625531401,9975407913,0,1⟩,
  ⟨38959559512471625531403,9975407913,0,3⟩,
  ⟨38959559512471625531405,9975407913,0,1⟩,
  ⟨38959559513571103604745,9975407913,0,1⟩,
  ⟨38959559513571103604747,9975407913,0,2⟩,
  ⟨38959559513571137159179,9975407913,0,1⟩,
  ⟨38959559513571137159181,9975407913,0,2⟩,
  ⟨2417851639229258349412357,9975407913,0,1⟩,
  ⟨2417851639229258349412359,9975407913,0,5⟩,
  ⟨2417851639229258349412361,9975407913,0,6⟩,
  ⟨2417851639229258349412363,9975407913,0,1⟩,
  ⟨2417851639229258382966791,9975407913,0,1⟩,
  ⟨2417851639229258382966793,9975407913,0,4⟩,
  ⟨2417851639229258382966795,9975407913,0,3⟩,
  ⟨2417851639229292709150727,9975407913,0,1⟩,
  ⟨2417851639229292709150729,9975407913,0,4⟩,
  ⟨2417851639229292709150731,9975407913,0,3⟩,
  ⟨2417851639229292742705161,9975407913,0,1⟩,
  ⟨2417851639229292742705163,9975407913,0,3⟩,
  ⟨2417851639229292742705165,9975407913,0,1⟩,
  ⟨2417851639230357861040135,9975407913,0,1⟩,
  ⟨2417851639230357861040137,9975407913,0,3⟩,
  ⟨2417851639230357861040139,9975407913,0,1⟩,
  ⟨2417851639230357894594569,9975407913,0,1⟩,
  ⟨2417851639230357894594571,9975407913,0,3⟩,
  ⟨2417851639230357894594573,9975407913,0,1⟩,
  ⟨2417851639230392220778505,9975407913,0,1⟩,
  ⟨2417851639230392220778507,9975407913,0,2⟩,
  ⟨2417851639230392254332939,9975407913,0,1⟩,
  ⟨2417851639230392254332941,9975407913,0,2⟩,
  ⟨2417851675258055368376327,9975407913,0,1⟩,
  ⟨2417851675258055368376329,9975407913,0,4⟩,
  ⟨2417851675258055368376331,9975407913,0,3⟩,
  ⟨2417851675258055401930761,9975407913,0,1⟩,
  ⟨2417851675258055401930763,9975407913,0,3⟩,
  ⟨2417851675258055401930765,9975407913,0,1⟩,
  ⟨2417851675259154880004105,9975407913,0,1⟩,
  ⟨2417851675259154880004107,9975407913,0,2⟩,
  ⟨2417851675259154913558539,9975407913,0,1⟩,
  ⟨2417851675259154913558541,9975407913,0,2⟩,
  ⟨1125899906842629,9976456489,0,1⟩,
  ⟨1125899906842631,9976456489,0,3⟩,
  ⟨1125899906842633,9976456489,0,1⟩,
  ⟨1125899940397063,9976456489,0,1⟩,
  ⟨1125899940397065,9976456489,0,3⟩,
  ⟨1125899940397067,9976456489,0,1⟩,
  ⟨1125934266580999,9976456489,0,1⟩,
  ⟨1125934266581001,9976456489,0,2⟩,
  ⟨1125934300135433,9976456489,0,1⟩,
  ⟨1125934300135435,9976456489,0,2⟩,
  ⟨37154696925806599,9976456489,0,1⟩,
  ⟨37154696925806601,9976456489,0,2⟩,
  ⟨37154696959361033,9976456489,0,1⟩,
  ⟨37154696959361035,9976456489,0,2⟩,
  ⟨1154047404513689607,9976456489,0,1⟩,
  ⟨1154047404513689609,9976456489,0,2⟩,
  ⟨1154047404547244041,9976456489,0,1⟩,
  ⟨1154047404547244043,9976456489,0,2⟩,
  ⟨1154047438873427977,9976456489,0,1⟩,
  ⟨1154047438873427979,9976456489,0,1⟩,
  ⟨1154047438906982411,9976456489,0,1⟩,
  ⟨1154047438906982413,9976456489,0,1⟩,
  ⟨1190076201532653577,9976456489,0,1⟩,
  ⟨1190076201532653579,9976456489,0,1⟩,
  ⟨1190076201566208011,9976456489,0,1⟩,
  ⟨1190076201566208013,9976456489,0,1⟩,
  ⟨73788102194745049097,9976456489,0,1⟩,
  ⟨73788102194745049099,9976456489,0,1⟩,
  ⟨73788102194778603531,9976456489,0,1⟩,
  ⟨73788102194778603533,9976456489,0,1⟩,
  ⟨37778932988857068552199,9976456489,0,1⟩,
  ⟨37778932988857068552201,9976456489,0,2⟩,
  ⟨37778932988857102106633,9976456489,0,1⟩,
  ⟨37778932988857102106635,9976456489,0,2⟩,
  ⟨37778932988891428290569,9976456489,0,1⟩,
  ⟨37778932988891428290571,9976456489,0,1⟩,
  ⟨37778932988891461845003,9976456489,0,1⟩,
  ⟨37778932988891461845005,9976456489,0,1⟩,
  ⟨37778969017654087516169,9976456489,0,1⟩,
  ⟨37778969017654087516171,9976456489,0,1⟩,
  ⟨37778969017654121070603,9976456489,0,1⟩,
  ⟨37778969017654121070605,9976456489,0,1⟩,
  ⟨36894614047325945866,10007913769,0,1⟩,
  ⟨36894614047359500300,10007913769,0,1⟩,
  ⟨36893488147419103238,10008962345,0,1⟩,
  ⟨36893488147419103240,10008962345,0,3⟩,
  ⟨36893488147419103242,10008962345,0,1⟩,
  ⟨36893488147452657672,10008962345,0,1⟩,
  ⟨36893488147452657674,10008962345,0,2⟩,
  ⟨36893489246930731016,10008962345,0,1⟩,
  ⟨36893489246930731018,10008962345,0,1⟩,
  ⟨36893489246964285450,10008962345,0,1⟩,
  ⟨36893489246964285452,10008962345,0,1⟩,
  ⟨36893523331791192072,10008962345,0,1⟩,
  ⟨36893523331791192074,10008962345,0,2⟩,
  ⟨36893523331824746506,10008962345,0,1⟩,
  ⟨36893523331824746508,10008962345,0,1⟩,
  ⟨36893524431302819850,10008962345,0,1⟩,
  ⟨36893524431336374284,10008962345,0,1⟩,
  ⟨36895739947232788490,10008962345,0,(-1)⟩,
  ⟨36895739947266342924,10008962345,0,(-1)⟩,
  ⟨1217485108864830406664,10008962345,0,1⟩,
  ⟨1217485108864830406666,10008962345,0,2⟩,
  ⟨1217485108864863961098,10008962345,0,1⟩,
  ⟨1217485108864863961100,10008962345,0,1⟩,
  ⟨1217485109964342034442,10008962345,0,1⟩,
  ⟨1217485109964375588876,10008962345,0,1⟩,
  ⟨36894614047325945866,10010010921,0,1⟩,
  ⟨36894614047359500300,10010010921,0,1⟩,
  ⟨1208962713102776593809417,11015595305,0,1⟩,
  ⟨1208962713102776593809419,11015595305,0,1⟩,
  ⟨1208962713102776627363851,11015595305,0,1⟩,
  ⟨1208962713103876105437195,11015595305,0,1⟩,
  ⟨1208962713103876138991629,11015595305,0,1⟩,
  ⟨1208962714228676500652043,11016643881,0,1⟩,
  ⟨1208962714228676534206477,11016643881,0,1⟩,
  ⟨1208925819614629174706182,11049149737,0,1⟩,
  ⟨1208925819614629174706184,11049149737,0,2⟩,
  ⟨1208925819614629174706186,11049149737,0,1⟩,
  ⟨1208925819614629208260616,11049149737,0,1⟩,
  ⟨1208925819614629208260618,11049149737,0,1⟩,
  ⟨1208925819614663534444552,11049149737,0,1⟩,
  ⟨1208925819614663534444554,11049149737,0,1⟩,
  ⟨1208925819614663567998986,11049149737,0,1⟩,
  ⟨1208925819615728686333960,11049149737,0,1⟩,
  ⟨1208925819615728686333962,11049149737,0,1⟩,
  ⟨1208925819615728719888394,11049149737,0,1⟩,
  ⟨1208925819615728719888396,11049149737,0,1⟩,
  ⟨1208925819615763046072330,11049149737,0,1⟩,
  ⟨1208925819615763079626764,11049149737,0,1⟩,
  ⟨1208925855643426193670152,11049149737,0,1⟩,
  ⟨1208925855643426193670154,11049149737,0,1⟩,
  ⟨1208925855643426227224586,11049149737,0,1⟩,
  ⟨1208925855644525705297930,11049149737,0,1⟩,
  ⟨1208925855644525738852364,11049149737,0,1⟩,
  ⟨1208925820740529081548808,11050198313,0,1⟩,
  ⟨1208925820740529081548810,11050198313,0,1⟩,
  ⟨1208925820740529115103242,11050198313,0,1⟩,
  ⟨1208925820740529115103244,11050198313,0,1⟩,
  ⟨1208925820740563441287178,11050198313,0,1⟩,
  ⟨1208925820740563474841612,11050198313,0,1⟩,
  ⟨1208925856769326100512778,11050198313,0,1⟩,
  ⟨1208925856769326134067212,11050198313,0,1⟩],[0, 0, 0, 0, 24, 23, 0, 0, 0],false⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathAFirstSlackPureMemoNode30 : PureFullMemoNode := ⟨[0, 1, 2, 3, 4, 7, 8, 9, 10, 11],[0, 1, 2, 3, 4, 7, 8, 9, 10, 11],[⟨1208925820740529081548807,10008996170,1,0⟩,
  ⟨1208925820740529081548809,10008996170,4,0⟩,
  ⟨1208925820740529081548811,10008996170,2,0⟩,
  ⟨1208925820740529115103241,10008996170,1,0⟩,
  ⟨1208925820740529115103243,10008996170,3,0⟩,
  ⟨1208925820740529115103245,10008996170,1,0⟩,
  ⟨1208925820740563441287177,10008996170,1,0⟩,
  ⟨1208925820740563441287179,10008996170,3,0⟩,
  ⟨1208925820740563474841611,10008996170,1,0⟩,
  ⟨1208925820740563474841613,10008996170,2,0⟩,
  ⟨1208925856769326100512777,10008996170,1,0⟩,
  ⟨1208925856769326100512779,10008996170,3,0⟩,
  ⟨1208925856769326134067211,10008996170,1,0⟩,
  ⟨1208925856769326134067213,10008996170,2,0⟩,
  ⟨1208925820740529081548809,10009028938,(-1),0⟩,
  ⟨1208925820740563441287179,10009028938,(-1),0⟩,
  ⟨1208925856769326100512779,10009028938,(-1),0⟩,
  ⟨1208925819614629174706181,10010044746,1,0⟩,
  ⟨1208925819614629174706183,10010044746,5,0⟩,
  ⟨1208925819614629174706185,10010044746,5,0⟩,
  ⟨1208925819614629174706187,10010044746,1,0⟩,
  ⟨1208925819614629208260615,10010044746,1,0⟩,
  ⟨1208925819614629208260617,10010044746,3,0⟩,
  ⟨1208925819614629208260619,10010044746,1,0⟩,
  ⟨1208925819614663534444551,10010044746,1,0⟩,
  ⟨1208925819614663534444553,10010044746,4,0⟩,
  ⟨1208925819614663534444555,10010044746,2,0⟩,
  ⟨1208925819614663567998985,10010044746,1,0⟩,
  ⟨1208925819614663567998987,10010044746,2,0⟩,
  ⟨1208925819615728686333959,10010044746,1,0⟩,
  ⟨1208925819615728686333961,10010044746,4,0⟩,
  ⟨1208925819615728686333963,10010044746,2,0⟩,
  ⟨1208925819615728719888393,10010044746,1,0⟩,
  ⟨1208925819615728719888395,10010044746,3,0⟩,
  ⟨1208925819615728719888397,10010044746,1,0⟩,
  ⟨1208925819615763046072329,10010044746,1,0⟩,
  ⟨1208925819615763046072331,10010044746,3,0⟩,
  ⟨1208925819615763079626763,10010044746,1,0⟩,
  ⟨1208925819615763079626765,10010044746,2,0⟩,
  ⟨1208925855643426193670151,10010044746,1,0⟩,
  ⟨1208925855643426193670153,10010044746,4,0⟩,
  ⟨1208925855643426193670155,10010044746,2,0⟩,
  ⟨1208925855643426227224585,10010044746,1,0⟩,
  ⟨1208925855643426227224587,10010044746,2,0⟩,
  ⟨1208925855644525705297929,10010044746,1,0⟩,
  ⟨1208925855644525705297931,10010044746,3,0⟩,
  ⟨1208925855644525738852363,10010044746,1,0⟩,
  ⟨1208925855644525738852365,10010044746,2,0⟩,
  ⟨1208925819614629174706185,10010077514,1,0⟩,
  ⟨1208925819614663534444555,10010077514,1,0⟩,
  ⟨1208925855643426193670155,10010077514,1,0⟩,
  ⟨1208962714228676500652042,10042550602,1,0⟩,
  ⟨1208962714228676500652044,10042550602,2,0⟩,
  ⟨1208962714228676534206476,10042550602,1,0⟩,
  ⟨1208962714228676534206478,10042550602,1,0⟩,
  ⟨1208962714228676500652042,10042583370,1,0⟩,
  ⟨1208962714228676500652044,10042583370,1,0⟩,
  ⟨1208962713102776593809416,10043599178,1,0⟩,
  ⟨1208962713102776593809418,10043599178,3,0⟩,
  ⟨1208962713102776593809420,10043599178,1,0⟩,
  ⟨1208962713102776627363850,10043599178,1,0⟩,
  ⟨1208962713102776627363852,10043599178,1,0⟩,
  ⟨1208962713103876105437194,10043599178,1,0⟩,
  ⟨1208962713103876105437196,10043599178,2,0⟩,
  ⟨1208962713103876138991628,10043599178,1,0⟩,
  ⟨1208962713103876138991630,10043599178,1,0⟩,
  ⟨1208962713102776593809418,10043631946,(-1),0⟩,
  ⟨36894614047325945865,11049183562,1,0⟩,
  ⟨36894614047325945867,11049183562,2,0⟩,
  ⟨36894614047359500299,11049183562,1,0⟩,
  ⟨36894614047359500301,11049183562,1,0⟩,
  ⟨36893488147419103241,11050199370,1,0⟩,
  ⟨36893523331791192075,11050199370,1,0⟩,
  ⟨1217485108864830406667,11050199370,1,0⟩,
  ⟨36893488147419103237,11050232138,1,0⟩,
  ⟨36893488147419103239,11050232138,5,0⟩,
  ⟨36893488147419103241,11050232138,6,0⟩,
  ⟨36893488147419103243,11050232138,1,0⟩,
  ⟨36893488147452657671,11050232138,1,0⟩,
  ⟨36893488147452657673,11050232138,3,0⟩,
  ⟨36893488147452657675,11050232138,2,0⟩,
  ⟨36893489246930731015,11050232138,1,0⟩,
  ⟨36893489246930731017,11050232138,3,0⟩,
  ⟨36893489246930731019,11050232138,2,0⟩,
  ⟨36893489246964285449,11050232138,1,0⟩,
  ⟨36893489246964285451,11050232138,2,0⟩,
  ⟨36893489246964285453,11050232138,1,0⟩,
  ⟨36893523331791192071,11050232138,1,0⟩,
  ⟨36893523331791192073,11050232138,4,0⟩,
  ⟨36893523331791192075,11050232138,3,0⟩,
  ⟨36893523331824746505,11050232138,1,0⟩,
  ⟨36893523331824746507,11050232138,2,0⟩,
  ⟨36893523331824746509,11050232138,1,0⟩,
  ⟨36893524431302819849,11050232138,1,0⟩,
  ⟨36893524431302819851,11050232138,2,0⟩,
  ⟨36893524431336374283,11050232138,1,0⟩,
  ⟨36893524431336374285,11050232138,1,0⟩,
  ⟨36895739947232788489,11050232138,(-1),0⟩,
  ⟨36895739947232788491,11050232138,(-2),0⟩,
  ⟨36895739947266342923,11050232138,(-1),0⟩,
  ⟨36895739947266342925,11050232138,(-1),0⟩,
  ⟨1217485108864830406663,11050232138,1,0⟩,
  ⟨1217485108864830406665,11050232138,4,0⟩,
  ⟨1217485108864830406667,11050232138,3,0⟩,
  ⟨1217485108864863961097,11050232138,1,0⟩,
  ⟨1217485108864863961099,11050232138,2,0⟩,
  ⟨1217485108864863961101,11050232138,1,0⟩,
  ⟨1217485109964342034441,11050232138,1,0⟩,
  ⟨1217485109964342034443,11050232138,2,0⟩,
  ⟨1217485109964375588875,11050232138,1,0⟩,
  ⟨1217485109964375588877,11050232138,1,0⟩,
  ⟨36894614047325945867,11051247946,1,0⟩,
  ⟨36894614047325945865,11051280714,1,0⟩,
  ⟨36894614047325945867,11051280714,2,0⟩,
  ⟨36894614047359500299,11051280714,1,0⟩,
  ⟨36894614047359500301,11051280714,1,0⟩,
  ⟨1125899906842628,11082737994,1,0⟩,
  ⟨1125899906842630,11082737994,6,0⟩,
  ⟨1125899906842632,11082737994,8,0⟩,
  ⟨1125899906842634,11082737994,2,0⟩,
  ⟨1125899940397062,11082737994,1,0⟩,
  ⟨1125899940397064,11082737994,5,0⟩,
  ⟨1125899940397066,11082737994,5,0⟩,
  ⟨1125899940397068,11082737994,1,0⟩,
  ⟨1125934266580998,11082737994,1,0⟩,
  ⟨1125934266581000,11082737994,5,0⟩,
  ⟨1125934266581002,11082737994,5,0⟩,
  ⟨1125934300135432,11082737994,1,0⟩,
  ⟨1125934300135434,11082737994,4,0⟩,
  ⟨1125934300135436,11082737994,3,0⟩,
  ⟨37154696925806598,11082737994,1,0⟩,
  ⟨37154696925806600,11082737994,5,0⟩,
  ⟨37154696925806602,11082737994,5,0⟩,
  ⟨37154696959361032,11082737994,1,0⟩,
  ⟨37154696959361034,11082737994,4,0⟩,
  ⟨37154696959361036,11082737994,3,0⟩,
  ⟨1154047404513689606,11082737994,1,0⟩,
  ⟨1154047404513689608,11082737994,5,0⟩,
  ⟨1154047404513689610,11082737994,4,0⟩,
  ⟨1154047404547244040,11082737994,1,0⟩,
  ⟨1154047404547244042,11082737994,4,0⟩,
  ⟨1154047404547244044,11082737994,2,0⟩,
  ⟨1154047438873427976,11082737994,1,0⟩,
  ⟨1154047438873427978,11082737994,4,0⟩,
  ⟨1154047438873427980,11082737994,2,0⟩,
  ⟨1154047438906982410,11082737994,1,0⟩,
  ⟨1154047438906982412,11082737994,3,0⟩,
  ⟨1154047438906982414,11082737994,1,0⟩,
  ⟨1190076201532653576,11082737994,1,0⟩,
  ⟨1190076201532653578,11082737994,4,0⟩,
  ⟨1190076201532653580,11082737994,2,0⟩,
  ⟨1190076201566208010,11082737994,1,0⟩,
  ⟨1190076201566208012,11082737994,3,0⟩,
  ⟨1190076201566208014,11082737994,1,0⟩,
  ⟨73788102194745049096,11082737994,1,0⟩,
  ⟨73788102194745049098,11082737994,4,0⟩,
  ⟨73788102194745049100,11082737994,2,0⟩,
  ⟨73788102194778603530,11082737994,1,0⟩,
  ⟨73788102194778603532,11082737994,3,0⟩,
  ⟨73788102194778603534,11082737994,1,0⟩,
  ⟨37778932988857068552198,11082737994,1,0⟩,
  ⟨37778932988857068552200,11082737994,5,0⟩,
  ⟨37778932988857068552202,11082737994,4,0⟩,
  ⟨37778932988857102106632,11082737994,1,0⟩,
  ⟨37778932988857102106634,11082737994,4,0⟩,
  ⟨37778932988857102106636,11082737994,2,0⟩,
  ⟨37778932988891428290568,11082737994,1,0⟩,
  ⟨37778932988891428290570,11082737994,4,0⟩,
  ⟨37778932988891428290572,11082737994,2,0⟩,
  ⟨37778932988891461845002,11082737994,1,0⟩,
  ⟨37778932988891461845004,11082737994,3,0⟩,
  ⟨37778932988891461845006,11082737994,1,0⟩,
  ⟨37778969017654087516168,11082737994,1,0⟩,
  ⟨37778969017654087516170,11082737994,4,0⟩,
  ⟨37778969017654087516172,11082737994,2,0⟩,
  ⟨37778969017654121070602,11082737994,1,0⟩,
  ⟨37778969017654121070604,11082737994,3,0⟩,
  ⟨37778969017654121070606,11082737994,1,0⟩,
  ⟨1125899906842632,11082770762,1,0⟩,
  ⟨1125934266581002,11082770762,1,0⟩,
  ⟨37154696925806602,11082770762,1,0⟩,
  ⟨1154047404513689610,11082770762,1,0⟩,
  ⟨1154047438873427980,11082770762,1,0⟩,
  ⟨1190076201532653580,11082770762,1,0⟩,
  ⟨73788102194745049100,11082770762,1,0⟩,
  ⟨37778932988857068552202,11082770762,1,0⟩,
  ⟨37778932988891428290572,11082770762,1,0⟩,
  ⟨37778969017654087516172,11082770762,1,0⟩,
  ⟨6,11083753802,1,0⟩,
  ⟨34359738376,11083753802,1,0⟩,
  ⟨35184372088840,11083753802,1,0⟩,
  ⟨35218731827210,11083753802,1,0⟩,
  ⟨36028797018963976,11083753802,1,0⟩,
  ⟨36063981391052810,11083753802,1,0⟩,
  ⟨1152921504606846984,11083753802,1,0⟩,
  ⟨1152921538966585354,11083753802,1,0⟩,
  ⟨1152956688978935818,11083753802,1,0⟩,
  ⟨1152956723338674188,11083753802,1,0⟩,
  ⟨1188950301625810954,11083753802,1,0⟩,
  ⟨1188985485997899788,11083753802,1,0⟩,
  ⟨73786976294838206474,11083753802,1,0⟩,
  ⟨73787011479210295308,11083753802,1,0⟩,
  ⟨1180591620717411303432,11083753802,1,0⟩,
  ⟨1180591620751771041802,11083753802,1,0⟩,
  ⟨1180627649514430267402,11083753802,1,0⟩,
  ⟨1181744542222018150410,11083753802,1,0⟩,
  ⟨1181744542256377888780,11083753802,1,0⟩,
  ⟨1181780571019037114380,11083753802,1,0⟩,
  ⟨1254378597012249509900,11083753802,1,0⟩,
  ⟨37778931862957161709576,11083753802,1,0⟩,
  ⟨37778931862991521447946,11083753802,1,0⟩,
  ⟨37778931898141533798410,11083753802,1,0⟩,
  ⟨37778931898175893536780,11083753802,1,0⟩,
  ⟨37778967891754180673546,11083753802,1,0⟩,
  ⟨37778967926938552762380,11083753802,1,0⟩,
  ⟨38959523483674573013002,11083753802,1,0⟩,
  ⟨38959523483708932751372,11083753802,1,0⟩,
  ⟨38959559512471591976972,11083753802,1,0⟩,
  ⟨2417851639229258349412362,11083753802,1,0⟩,
  ⟨2417851639229292709150732,11083753802,1,0⟩,
  ⟨2417851675258055368376332,11083753802,1,0⟩,
  ⟨0,11083786570,1,0⟩,
  ⟨2,11083786570,10,0⟩,
  ⟨4,11083786570,31,0⟩,
  ⟨6,11083786570,33,0⟩,
  ⟨8,11083786570,11,0⟩,
  ⟨10,11083786570,1,0⟩,
  ⟨33554434,11083786570,1,0⟩,
  ⟨33554436,11083786570,8,0⟩,
  ⟨33554438,11083786570,18,0⟩,
  ⟨33554440,11083786570,12,0⟩,
  ⟨33554442,11083786570,2,0⟩,
  ⟨34359738370,11083786570,1,0⟩,
  ⟨34359738372,11083786570,9,0⟩,
  ⟨34359738374,11083786570,24,0⟩,
  ⟨34359738376,11083786570,19,0⟩,
  ⟨34359738378,11083786570,3,0⟩,
  ⟨34393292804,11083786570,1,0⟩,
  ⟨34393292806,11083786570,7,0⟩,
  ⟨34393292808,11083786570,13,0⟩,
  ⟨34393292810,11083786570,6,0⟩,
  ⟨1099511627778,11083786570,1,0⟩,
  ⟨1099511627780,11083786570,8,0⟩,
  ⟨1099511627782,11083786570,18,0⟩,
  ⟨1099511627784,11083786570,12,0⟩,
  ⟨1099511627786,11083786570,2,0⟩,
  ⟨1099545182212,11083786570,1,0⟩,
  ⟨1099545182214,11083786570,7,0⟩,
  ⟨1099545182216,11083786570,13,0⟩,
  ⟨1099545182218,11083786570,7,0⟩,
  ⟨1099545182220,11083786570,1,0⟩,
  ⟨1133871366148,11083786570,1,0⟩,
  ⟨1133871366150,11083786570,7,0⟩,
  ⟨1133871366152,11083786570,13,0⟩,
  ⟨1133871366154,11083786570,5,0⟩,
  ⟨1133904920582,11083786570,1,0⟩,
  ⟨1133904920584,11083786570,6,0⟩,
  ⟨1133904920586,11083786570,9,0⟩,
  ⟨1133904920588,11083786570,3,0⟩,
  ⟨35184372088834,11083786570,1,0⟩,
  ⟨35184372088836,11083786570,9,0⟩,
  ⟨35184372088838,11083786570,24,0⟩,
  ⟨35184372088840,11083786570,20,0⟩,
  ⟨35184372088842,11083786570,4,0⟩,
  ⟨35184405643268,11083786570,1,0⟩,
  ⟨35184405643270,11083786570,7,0⟩,
  ⟨35184405643272,11083786570,13,0⟩,
  ⟨35184405643274,11083786570,7,0⟩,
  ⟨35184405643276,11083786570,1,0⟩,
  ⟨35218731827204,11083786570,1,0⟩,
  ⟨35218731827206,11083786570,8,0⟩,
  ⟨35218731827208,11083786570,18,0⟩,
  ⟨35218731827210,11083786570,10,0⟩,
  ⟨35218765381638,11083786570,1,0⟩,
  ⟨35218765381640,11083786570,6,0⟩,
  ⟨35218765381642,11083786570,9,0⟩,
  ⟨35218765381644,11083786570,3,0⟩,
  ⟨36283883716612,11083786570,1,0⟩,
  ⟨36283883716614,11083786570,7,0⟩,
  ⟨36283883716616,11083786570,12,0⟩,
  ⟨36283883716618,11083786570,4,0⟩,
  ⟨36283917271046,11083786570,1,0⟩,
  ⟨36283917271048,11083786570,6,0⟩,
  ⟨36283917271050,11083786570,8,0⟩,
  ⟨36283917271052,11083786570,2,0⟩,
  ⟨36318243454982,11083786570,1,0⟩,
  ⟨36318243454984,11083786570,6,0⟩,
  ⟨36318243454986,11083786570,8,0⟩,
  ⟨36318277009416,11083786570,1,0⟩,
  ⟨36318277009418,11083786570,5,0⟩,
  ⟨36318277009420,11083786570,5,0⟩,
  ⟨2251799813685252,11083786570,(-1),0⟩,
  ⟨2251799813685254,11083786570,(-7),0⟩,
  ⟨2251799813685256,11083786570,(-12),0⟩,
  ⟨2251799813685258,11083786570,(-4),0⟩,
  ⟨2251799847239686,11083786570,(-1),0⟩,
  ⟨2251799847239688,11083786570,(-6),0⟩,
  ⟨2251799847239690,11083786570,(-8),0⟩,
  ⟨2251799847239692,11083786570,(-2),0⟩,
  ⟨2251834173423622,11083786570,(-1),0⟩,
  ⟨2251834173423624,11083786570,(-6),0⟩,
  ⟨2251834173423626,11083786570,(-8),0⟩,
  ⟨2251834206978056,11083786570,(-1),0⟩,
  ⟨2251834206978058,11083786570,(-5),0⟩,
  ⟨2251834206978060,11083786570,(-5),0⟩,
  ⟨36028797018963970,11083786570,1,0⟩,
  ⟨36028797018963972,11083786570,9,0⟩,
  ⟨36028797018963974,11083786570,24,0⟩,
  ⟨36028797018963976,11083786570,19,0⟩,
  ⟨36028797018963978,11083786570,3,0⟩,
  ⟨36028797052518404,11083786570,1,0⟩,
  ⟨36028797052518406,11083786570,7,0⟩,
  ⟨36028797052518408,11083786570,13,0⟩,
  ⟨36028797052518410,11083786570,6,0⟩,
  ⟨36029896530591748,11083786570,1,0⟩,
  ⟨36029896530591750,11083786570,7,0⟩,
  ⟨36029896530591752,11083786570,13,0⟩,
  ⟨36029896530591754,11083786570,5,0⟩,
  ⟨36029896564146182,11083786570,1,0⟩,
  ⟨36029896564146184,11083786570,6,0⟩,
  ⟨36029896564146186,11083786570,9,0⟩,
  ⟨36029896564146188,11083786570,3,0⟩,
  ⟨36063981391052804,11083786570,1,0⟩,
  ⟨36063981391052806,11083786570,8,0⟩,
  ⟨36063981391052808,11083786570,18,0⟩,
  ⟨36063981391052810,11083786570,10,0⟩,
  ⟨36063981424607238,11083786570,1,0⟩,
  ⟨36063981424607240,11083786570,6,0⟩,
  ⟨36063981424607242,11083786570,9,0⟩,
  ⟨36063981424607244,11083786570,3,0⟩,
  ⟨36065080902680582,11083786570,1,0⟩,
  ⟨36065080902680584,11083786570,6,0⟩,
  ⟨36065080902680586,11083786570,8,0⟩,
  ⟨36065080936235016,11083786570,1,0⟩,
  ⟨36065080936235018,11083786570,5,0⟩,
  ⟨36065080936235020,11083786570,5,0⟩,
  ⟨38280596832649222,11083786570,(-1),0⟩,
  ⟨38280596832649224,11083786570,(-6),0⟩,
  ⟨38280596832649226,11083786570,(-8),0⟩,
  ⟨38280596866203656,11083786570,(-1),0⟩,
  ⟨38280596866203658,11083786570,(-5),0⟩,
  ⟨38280596866203660,11083786570,(-5),0⟩,
  ⟨1152921504606846978,11083786570,1,0⟩,
  ⟨1152921504606846980,11083786570,9,0⟩,
  ⟨1152921504606846982,11083786570,24,0⟩,
  ⟨1152921504606846984,11083786570,19,0⟩,
  ⟨1152921504606846986,11083786570,3,0⟩,
  ⟨1152921504640401412,11083786570,1,0⟩,
  ⟨1152921504640401414,11083786570,7,0⟩,
  ⟨1152921504640401416,11083786570,13,0⟩,
  ⟨1152921504640401418,11083786570,5,0⟩,
  ⟨1152921538966585348,11083786570,1,0⟩,
  ⟨1152921538966585350,11083786570,8,0⟩,
  ⟨1152921538966585352,11083786570,18,0⟩,
  ⟨1152921538966585354,11083786570,10,0⟩,
  ⟨1152921538966585356,11083786570,1,0⟩,
  ⟨1152921539000139782,11083786570,1,0⟩,
  ⟨1152921539000139784,11083786570,6,0⟩,
  ⟨1152921539000139786,11083786570,9,0⟩,
  ⟨1152921539000139788,11083786570,2,0⟩,
  ⟨1152922604118474756,11083786570,1,0⟩,
  ⟨1152922604118474758,11083786570,7,0⟩,
  ⟨1152922604118474760,11083786570,13,0⟩,
  ⟨1152922604118474762,11083786570,6,0⟩,
  ⟨1152922604152029190,11083786570,1,0⟩,
  ⟨1152922604152029192,11083786570,6,0⟩,
  ⟨1152922604152029194,11083786570,9,0⟩,
  ⟨1152922604152029196,11083786570,3,0⟩,
  ⟨1152922638478213126,11083786570,1,0⟩,
  ⟨1152922638478213128,11083786570,6,0⟩,
  ⟨1152922638478213130,11083786570,9,0⟩,
  ⟨1152922638478213132,11083786570,2,0⟩,
  ⟨1152922638511767560,11083786570,1,0⟩,
  ⟨1152922638511767562,11083786570,5,0⟩,
  ⟨1152922638511767564,11083786570,6,0⟩,
  ⟨1152922638511767566,11083786570,1,0⟩,
  ⟨1152956688978935812,11083786570,1,0⟩,
  ⟨1152956688978935814,11083786570,8,0⟩,
  ⟨1152956688978935816,11083786570,18,0⟩,
  ⟨1152956688978935818,11083786570,11,0⟩,
  ⟨1152956688978935820,11083786570,1,0⟩,
  ⟨1152956689012490246,11083786570,1,0⟩,
  ⟨1152956689012490248,11083786570,6,0⟩,
  ⟨1152956689012490250,11083786570,9,0⟩,
  ⟨1152956689012490252,11083786570,3,0⟩,
  ⟨1152956723338674182,11083786570,1,0⟩,
  ⟨1152956723338674184,11083786570,7,0⟩,
  ⟨1152956723338674186,11083786570,13,0⟩,
  ⟨1152956723338674188,11083786570,5,0⟩,
  ⟨1152956723372228616,11083786570,1,0⟩,
  ⟨1152956723372228618,11083786570,5,0⟩,
  ⟨1152956723372228620,11083786570,6,0⟩,
  ⟨1152956723372228622,11083786570,1,0⟩,
  ⟨1152957788490563590,11083786570,1,0⟩,
  ⟨1152957788490563592,11083786570,6,0⟩,
  ⟨1152957788490563594,11083786570,8,0⟩,
  ⟨1152957788490563596,11083786570,2,0⟩,
  ⟨1152957788524118024,11083786570,1,0⟩,
  ⟨1152957788524118026,11083786570,5,0⟩,
  ⟨1152957788524118028,11083786570,5,0⟩,
  ⟨1152957788524118030,11083786570,1,0⟩,
  ⟨1152957822850301960,11083786570,1,0⟩,
  ⟨1152957822850301962,11083786570,5,0⟩,
  ⟨1152957822850301964,11083786570,5,0⟩,
  ⟨1152957822883856394,11083786570,1,0⟩,
  ⟨1152957822883856396,11083786570,4,0⟩,
  ⟨1152957822883856398,11083786570,3,0⟩,
  ⟨1155173304420532230,11083786570,(-1),0⟩,
  ⟨1155173304420532232,11083786570,(-6),0⟩,
  ⟨1155173304420532234,11083786570,(-8),0⟩,
  ⟨1155173304420532236,11083786570,(-2),0⟩,
  ⟨1155173304454086664,11083786570,(-1),0⟩,
  ⟨1155173304454086666,11083786570,(-5),0⟩,
  ⟨1155173304454086668,11083786570,(-5),0⟩,
  ⟨1155173304454086670,11083786570,(-1),0⟩,
  ⟨1155173338780270600,11083786570,(-1),0⟩,
  ⟨1155173338780270602,11083786570,(-5),0⟩,
  ⟨1155173338780270604,11083786570,(-5),0⟩,
  ⟨1155173338813825034,11083786570,(-1),0⟩,
  ⟨1155173338813825036,11083786570,(-4),0⟩,
  ⟨1155173338813825038,11083786570,(-3),0⟩,
  ⟨1188950301625810948,11083786570,1,0⟩,
  ⟨1188950301625810950,11083786570,8,0⟩,
  ⟨1188950301625810952,11083786570,18,0⟩,
  ⟨1188950301625810954,11083786570,10,0⟩,
  ⟨1188950301625810956,11083786570,1,0⟩,
  ⟨1188950301659365382,11083786570,1,0⟩,
  ⟨1188950301659365384,11083786570,6,0⟩,
  ⟨1188950301659365386,11083786570,9,0⟩,
  ⟨1188950301659365388,11083786570,2,0⟩,
  ⟨1188951401137438726,11083786570,1,0⟩,
  ⟨1188951401137438728,11083786570,6,0⟩,
  ⟨1188951401137438730,11083786570,9,0⟩,
  ⟨1188951401137438732,11083786570,2,0⟩,
  ⟨1188951401170993160,11083786570,1,0⟩,
  ⟨1188951401170993162,11083786570,5,0⟩,
  ⟨1188951401170993164,11083786570,6,0⟩,
  ⟨1188951401170993166,11083786570,1,0⟩,
  ⟨1188985485997899782,11083786570,1,0⟩,
  ⟨1188985485997899784,11083786570,7,0⟩,
  ⟨1188985485997899786,11083786570,13,0⟩,
  ⟨1188985485997899788,11083786570,5,0⟩,
  ⟨1188985486031454216,11083786570,1,0⟩,
  ⟨1188985486031454218,11083786570,5,0⟩,
  ⟨1188985486031454220,11083786570,6,0⟩,
  ⟨1188985486031454222,11083786570,1,0⟩,
  ⟨1188986585509527560,11083786570,1,0⟩,
  ⟨1188986585509527562,11083786570,5,0⟩,
  ⟨1188986585509527564,11083786570,5,0⟩,
  ⟨1188986585543081994,11083786570,1,0⟩,
  ⟨1188986585543081996,11083786570,4,0⟩,
  ⟨1188986585543081998,11083786570,3,0⟩,
  ⟨1191202101439496200,11083786570,(-1),0⟩,
  ⟨1191202101439496202,11083786570,(-5),0⟩,
  ⟨1191202101439496204,11083786570,(-5),0⟩,
  ⟨1191202101473050634,11083786570,(-1),0⟩,
  ⟨1191202101473050636,11083786570,(-4),0⟩,
  ⟨1191202101473050638,11083786570,(-3),0⟩,
  ⟨73786976294838206468,11083786570,1,0⟩,
  ⟨73786976294838206470,11083786570,8,0⟩,
  ⟨73786976294838206472,11083786570,18,0⟩,
  ⟨73786976294838206474,11083786570,10,0⟩,
  ⟨73786976294838206476,11083786570,1,0⟩,
  ⟨73786976294871760902,11083786570,1,0⟩,
  ⟨73786976294871760904,11083786570,6,0⟩,
  ⟨73786976294871760906,11083786570,9,0⟩,
  ⟨73786976294871760908,11083786570,2,0⟩,
  ⟨73786977394349834246,11083786570,1,0⟩,
  ⟨73786977394349834248,11083786570,6,0⟩,
  ⟨73786977394349834250,11083786570,9,0⟩,
  ⟨73786977394349834252,11083786570,2,0⟩,
  ⟨73786977394383388680,11083786570,1,0⟩,
  ⟨73786977394383388682,11083786570,5,0⟩,
  ⟨73786977394383388684,11083786570,6,0⟩,
  ⟨73786977394383388686,11083786570,1,0⟩,
  ⟨73787011479210295302,11083786570,1,0⟩,
  ⟨73787011479210295304,11083786570,7,0⟩,
  ⟨73787011479210295306,11083786570,13,0⟩,
  ⟨73787011479210295308,11083786570,5,0⟩,
  ⟨73787011479243849736,11083786570,1,0⟩,
  ⟨73787011479243849738,11083786570,5,0⟩,
  ⟨73787011479243849740,11083786570,6,0⟩,
  ⟨73787011479243849742,11083786570,1,0⟩,
  ⟨73787012578721923080,11083786570,1,0⟩,
  ⟨73787012578721923082,11083786570,5,0⟩,
  ⟨73787012578721923084,11083786570,5,0⟩,
  ⟨73787012578755477514,11083786570,1,0⟩,
  ⟨73787012578755477516,11083786570,4,0⟩,
  ⟨73787012578755477518,11083786570,3,0⟩,
  ⟨73789228094651891720,11083786570,(-1),0⟩,
  ⟨73789228094651891722,11083786570,(-5),0⟩,
  ⟨73789228094651891724,11083786570,(-5),0⟩,
  ⟨73789228094685446154,11083786570,(-1),0⟩,
  ⟨73789228094685446156,11083786570,(-4),0⟩,
  ⟨73789228094685446158,11083786570,(-3),0⟩,
  ⟨1180591620717411303426,11083786570,1,0⟩,
  ⟨1180591620717411303428,11083786570,9,0⟩,
  ⟨1180591620717411303430,11083786570,24,0⟩,
  ⟨1180591620717411303432,11083786570,20,0⟩,
  ⟨1180591620717411303434,11083786570,4,0⟩,
  ⟨1180591620717444857860,11083786570,1,0⟩,
  ⟨1180591620717444857862,11083786570,7,0⟩,
  ⟨1180591620717444857864,11083786570,13,0⟩,
  ⟨1180591620717444857866,11083786570,7,0⟩,
  ⟨1180591620717444857868,11083786570,1,0⟩,
  ⟨1180591620751771041796,11083786570,1,0⟩,
  ⟨1180591620751771041798,11083786570,8,0⟩,
  ⟨1180591620751771041800,11083786570,18,0⟩,
  ⟨1180591620751771041802,11083786570,10,0⟩,
  ⟨1180591620751804596230,11083786570,1,0⟩,
  ⟨1180591620751804596232,11083786570,6,0⟩,
  ⟨1180591620751804596234,11083786570,9,0⟩,
  ⟨1180591620751804596236,11083786570,3,0⟩,
  ⟨1180591621816922931204,11083786570,1,0⟩,
  ⟨1180591621816922931206,11083786570,7,0⟩,
  ⟨1180591621816922931208,11083786570,12,0⟩,
  ⟨1180591621816922931210,11083786570,4,0⟩,
  ⟨1180591621816956485638,11083786570,1,0⟩,
  ⟨1180591621816956485640,11083786570,6,0⟩,
  ⟨1180591621816956485642,11083786570,8,0⟩,
  ⟨1180591621816956485644,11083786570,2,0⟩,
  ⟨1180591621851282669574,11083786570,1,0⟩,
  ⟨1180591621851282669576,11083786570,6,0⟩,
  ⟨1180591621851282669578,11083786570,8,0⟩,
  ⟨1180591621851316224008,11083786570,1,0⟩,
  ⟨1180591621851316224010,11083786570,5,0⟩,
  ⟨1180591621851316224012,11083786570,5,0⟩,
  ⟨1180627649514430267396,11083786570,1,0⟩,
  ⟨1180627649514430267398,11083786570,8,0⟩,
  ⟨1180627649514430267400,11083786570,18,0⟩,
  ⟨1180627649514430267402,11083786570,10,0⟩,
  ⟨1180627649514463821830,11083786570,1,0⟩,
  ⟨1180627649514463821832,11083786570,6,0⟩,
  ⟨1180627649514463821834,11083786570,9,0⟩,
  ⟨1180627649514463821836,11083786570,3,0⟩,
  ⟨1180627650613941895174,11083786570,1,0⟩,
  ⟨1180627650613941895176,11083786570,6,0⟩,
  ⟨1180627650613941895178,11083786570,8,0⟩,
  ⟨1180627650613975449608,11083786570,1,0⟩,
  ⟨1180627650613975449610,11083786570,5,0⟩,
  ⟨1180627650613975449612,11083786570,5,0⟩,
  ⟨1181744542222018150404,11083786570,1,0⟩,
  ⟨1181744542222018150406,11083786570,8,0⟩,
  ⟨1181744542222018150408,11083786570,18,0⟩,
  ⟨1181744542222018150410,11083786570,11,0⟩,
  ⟨1181744542222018150412,11083786570,1,0⟩,
  ⟨1181744542222051704838,11083786570,1,0⟩,
  ⟨1181744542222051704840,11083786570,6,0⟩,
  ⟨1181744542222051704842,11083786570,9,0⟩,
  ⟨1181744542222051704844,11083786570,3,0⟩,
  ⟨1181744542256377888774,11083786570,1,0⟩,
  ⟨1181744542256377888776,11083786570,7,0⟩,
  ⟨1181744542256377888778,11083786570,13,0⟩,
  ⟨1181744542256377888780,11083786570,5,0⟩,
  ⟨1181744542256411443208,11083786570,1,0⟩,
  ⟨1181744542256411443210,11083786570,5,0⟩,
  ⟨1181744542256411443212,11083786570,6,0⟩,
  ⟨1181744542256411443214,11083786570,1,0⟩,
  ⟨1181744543321529778182,11083786570,1,0⟩,
  ⟨1181744543321529778184,11083786570,6,0⟩,
  ⟨1181744543321529778186,11083786570,8,0⟩,
  ⟨1181744543321529778188,11083786570,2,0⟩,
  ⟨1181744543321563332616,11083786570,1,0⟩,
  ⟨1181744543321563332618,11083786570,5,0⟩,
  ⟨1181744543321563332620,11083786570,5,0⟩,
  ⟨1181744543321563332622,11083786570,1,0⟩,
  ⟨1181744543355889516552,11083786570,1,0⟩,
  ⟨1181744543355889516554,11083786570,5,0⟩,
  ⟨1181744543355889516556,11083786570,5,0⟩,
  ⟨1181744543355923070986,11083786570,1,0⟩,
  ⟨1181744543355923070988,11083786570,4,0⟩,
  ⟨1181744543355923070990,11083786570,3,0⟩,
  ⟨1181780571019037114374,11083786570,1,0⟩,
  ⟨1181780571019037114376,11083786570,7,0⟩,
  ⟨1181780571019037114378,11083786570,13,0⟩,
  ⟨1181780571019037114380,11083786570,5,0⟩,
  ⟨1181780571019070668808,11083786570,1,0⟩,
  ⟨1181780571019070668810,11083786570,5,0⟩,
  ⟨1181780571019070668812,11083786570,6,0⟩,
  ⟨1181780571019070668814,11083786570,1,0⟩,
  ⟨1181780572118548742152,11083786570,1,0⟩,
  ⟨1181780572118548742154,11083786570,5,0⟩,
  ⟨1181780572118548742156,11083786570,5,0⟩,
  ⟨1181780572118582296586,11083786570,1,0⟩,
  ⟨1181780572118582296588,11083786570,4,0⟩,
  ⟨1181780572118582296590,11083786570,3,0⟩,
  ⟨1254378597012249509894,11083786570,1,0⟩,
  ⟨1254378597012249509896,11083786570,7,0⟩,
  ⟨1254378597012249509898,11083786570,13,0⟩,
  ⟨1254378597012249509900,11083786570,5,0⟩,
  ⟨1254378597012283064328,11083786570,1,0⟩,
  ⟨1254378597012283064330,11083786570,5,0⟩,
  ⟨1254378597012283064332,11083786570,6,0⟩,
  ⟨1254378597012283064334,11083786570,1,0⟩,
  ⟨1254378598111761137672,11083786570,1,0⟩,
  ⟨1254378598111761137674,11083786570,5,0⟩,
  ⟨1254378598111761137676,11083786570,5,0⟩,
  ⟨1254378598111794692106,11083786570,1,0⟩,
  ⟨1254378598111794692108,11083786570,4,0⟩,
  ⟨1254378598111794692110,11083786570,3,0⟩,
  ⟨37778931862957161709570,11083786570,1,0⟩,
  ⟨37778931862957161709572,11083786570,9,0⟩,
  ⟨37778931862957161709574,11083786570,24,0⟩,
  ⟨37778931862957161709576,11083786570,19,0⟩,
  ⟨37778931862957161709578,11083786570,3,0⟩,
  ⟨37778931862957195264004,11083786570,1,0⟩,
  ⟨37778931862957195264006,11083786570,7,0⟩,
  ⟨37778931862957195264008,11083786570,13,0⟩,
  ⟨37778931862957195264010,11083786570,5,0⟩,
  ⟨37778931862991521447940,11083786570,1,0⟩,
  ⟨37778931862991521447942,11083786570,8,0⟩,
  ⟨37778931862991521447944,11083786570,18,0⟩,
  ⟨37778931862991521447946,11083786570,10,0⟩,
  ⟨37778931862991521447948,11083786570,1,0⟩,
  ⟨37778931862991555002374,11083786570,1,0⟩,
  ⟨37778931862991555002376,11083786570,6,0⟩,
  ⟨37778931862991555002378,11083786570,9,0⟩,
  ⟨37778931862991555002380,11083786570,2,0⟩,
  ⟨37778931864056673337348,11083786570,1,0⟩,
  ⟨37778931864056673337350,11083786570,7,0⟩,
  ⟨37778931864056673337352,11083786570,13,0⟩,
  ⟨37778931864056673337354,11083786570,6,0⟩,
  ⟨37778931864056706891782,11083786570,1,0⟩,
  ⟨37778931864056706891784,11083786570,6,0⟩,
  ⟨37778931864056706891786,11083786570,9,0⟩,
  ⟨37778931864056706891788,11083786570,3,0⟩,
  ⟨37778931864091033075718,11083786570,1,0⟩,
  ⟨37778931864091033075720,11083786570,6,0⟩,
  ⟨37778931864091033075722,11083786570,9,0⟩,
  ⟨37778931864091033075724,11083786570,2,0⟩,
  ⟨37778931864091066630152,11083786570,1,0⟩,
  ⟨37778931864091066630154,11083786570,5,0⟩,
  ⟨37778931864091066630156,11083786570,6,0⟩,
  ⟨37778931864091066630158,11083786570,1,0⟩,
  ⟨37778931898141533798404,11083786570,1,0⟩,
  ⟨37778931898141533798406,11083786570,8,0⟩,
  ⟨37778931898141533798408,11083786570,18,0⟩,
  ⟨37778931898141533798410,11083786570,11,0⟩,
  ⟨37778931898141533798412,11083786570,1,0⟩,
  ⟨37778931898141567352838,11083786570,1,0⟩,
  ⟨37778931898141567352840,11083786570,6,0⟩,
  ⟨37778931898141567352842,11083786570,9,0⟩,
  ⟨37778931898141567352844,11083786570,3,0⟩,
  ⟨37778931898175893536774,11083786570,1,0⟩,
  ⟨37778931898175893536776,11083786570,7,0⟩,
  ⟨37778931898175893536778,11083786570,13,0⟩,
  ⟨37778931898175893536780,11083786570,5,0⟩,
  ⟨37778931898175927091208,11083786570,1,0⟩,
  ⟨37778931898175927091210,11083786570,5,0⟩,
  ⟨37778931898175927091212,11083786570,6,0⟩,
  ⟨37778931898175927091214,11083786570,1,0⟩,
  ⟨37778931899241045426182,11083786570,1,0⟩,
  ⟨37778931899241045426184,11083786570,6,0⟩,
  ⟨37778931899241045426186,11083786570,8,0⟩,
  ⟨37778931899241045426188,11083786570,2,0⟩,
  ⟨37778931899241078980616,11083786570,1,0⟩,
  ⟨37778931899241078980618,11083786570,5,0⟩,
  ⟨37778931899241078980620,11083786570,5,0⟩,
  ⟨37778931899241078980622,11083786570,1,0⟩,
  ⟨37778931899275405164552,11083786570,1,0⟩,
  ⟨37778931899275405164554,11083786570,5,0⟩,
  ⟨37778931899275405164556,11083786570,5,0⟩,
  ⟨37778931899275438718986,11083786570,1,0⟩,
  ⟨37778931899275438718988,11083786570,4,0⟩,
  ⟨37778931899275438718990,11083786570,3,0⟩,
  ⟨37778934114756975394822,11083786570,(-1),0⟩,
  ⟨37778934114756975394824,11083786570,(-6),0⟩,
  ⟨37778934114756975394826,11083786570,(-8),0⟩,
  ⟨37778934114756975394828,11083786570,(-2),0⟩,
  ⟨37778934114757008949256,11083786570,(-1),0⟩,
  ⟨37778934114757008949258,11083786570,(-5),0⟩,
  ⟨37778934114757008949260,11083786570,(-5),0⟩,
  ⟨37778934114757008949262,11083786570,(-1),0⟩,
  ⟨37778934114791335133192,11083786570,(-1),0⟩,
  ⟨37778934114791335133194,11083786570,(-5),0⟩,
  ⟨37778934114791335133196,11083786570,(-5),0⟩,
  ⟨37778934114791368687626,11083786570,(-1),0⟩,
  ⟨37778934114791368687628,11083786570,(-4),0⟩,
  ⟨37778934114791368687630,11083786570,(-3),0⟩,
  ⟨37778967891754180673540,11083786570,1,0⟩,
  ⟨37778967891754180673542,11083786570,8,0⟩,
  ⟨37778967891754180673544,11083786570,18,0⟩,
  ⟨37778967891754180673546,11083786570,10,0⟩,
  ⟨37778967891754180673548,11083786570,1,0⟩,
  ⟨37778967891754214227974,11083786570,1,0⟩,
  ⟨37778967891754214227976,11083786570,6,0⟩,
  ⟨37778967891754214227978,11083786570,9,0⟩,
  ⟨37778967891754214227980,11083786570,2,0⟩,
  ⟨37778967892853692301318,11083786570,1,0⟩,
  ⟨37778967892853692301320,11083786570,6,0⟩,
  ⟨37778967892853692301322,11083786570,9,0⟩,
  ⟨37778967892853692301324,11083786570,2,0⟩,
  ⟨37778967892853725855752,11083786570,1,0⟩,
  ⟨37778967892853725855754,11083786570,5,0⟩,
  ⟨37778967892853725855756,11083786570,6,0⟩,
  ⟨37778967892853725855758,11083786570,1,0⟩,
  ⟨37778967926938552762374,11083786570,1,0⟩,
  ⟨37778967926938552762376,11083786570,7,0⟩,
  ⟨37778967926938552762378,11083786570,13,0⟩,
  ⟨37778967926938552762380,11083786570,5,0⟩,
  ⟨37778967926938586316808,11083786570,1,0⟩,
  ⟨37778967926938586316810,11083786570,5,0⟩,
  ⟨37778967926938586316812,11083786570,6,0⟩,
  ⟨37778967926938586316814,11083786570,1,0⟩,
  ⟨37778967928038064390152,11083786570,1,0⟩,
  ⟨37778967928038064390154,11083786570,5,0⟩,
  ⟨37778967928038064390156,11083786570,5,0⟩,
  ⟨37778967928038097944586,11083786570,1,0⟩,
  ⟨37778967928038097944588,11083786570,4,0⟩,
  ⟨37778967928038097944590,11083786570,3,0⟩,
  ⟨37778970143553994358792,11083786570,(-1),0⟩,
  ⟨37778970143553994358794,11083786570,(-5),0⟩,
  ⟨37778970143553994358796,11083786570,(-5),0⟩,
  ⟨37778970143554027913226,11083786570,(-1),0⟩,
  ⟨37778970143554027913228,11083786570,(-4),0⟩,
  ⟨37778970143554027913230,11083786570,(-3),0⟩,
  ⟨38959523483674573012996,11083786570,1,0⟩,
  ⟨38959523483674573012998,11083786570,8,0⟩,
  ⟨38959523483674573013000,11083786570,18,0⟩,
  ⟨38959523483674573013002,11083786570,11,0⟩,
  ⟨38959523483674573013004,11083786570,1,0⟩,
  ⟨38959523483674606567430,11083786570,1,0⟩,
  ⟨38959523483674606567432,11083786570,6,0⟩,
  ⟨38959523483674606567434,11083786570,9,0⟩,
  ⟨38959523483674606567436,11083786570,3,0⟩,
  ⟨38959523483708932751366,11083786570,1,0⟩,
  ⟨38959523483708932751368,11083786570,7,0⟩,
  ⟨38959523483708932751370,11083786570,13,0⟩,
  ⟨38959523483708932751372,11083786570,5,0⟩,
  ⟨38959523483708966305800,11083786570,1,0⟩,
  ⟨38959523483708966305802,11083786570,5,0⟩,
  ⟨38959523483708966305804,11083786570,6,0⟩,
  ⟨38959523483708966305806,11083786570,1,0⟩,
  ⟨38959523484774084640774,11083786570,1,0⟩,
  ⟨38959523484774084640776,11083786570,6,0⟩,
  ⟨38959523484774084640778,11083786570,8,0⟩,
  ⟨38959523484774084640780,11083786570,2,0⟩,
  ⟨38959523484774118195208,11083786570,1,0⟩,
  ⟨38959523484774118195210,11083786570,5,0⟩,
  ⟨38959523484774118195212,11083786570,5,0⟩,
  ⟨38959523484774118195214,11083786570,1,0⟩,
  ⟨38959523484808444379144,11083786570,1,0⟩,
  ⟨38959523484808444379146,11083786570,5,0⟩,
  ⟨38959523484808444379148,11083786570,5,0⟩,
  ⟨38959523484808477933578,11083786570,1,0⟩,
  ⟨38959523484808477933580,11083786570,4,0⟩,
  ⟨38959523484808477933582,11083786570,3,0⟩,
  ⟨38959559512471591976966,11083786570,1,0⟩,
  ⟨38959559512471591976968,11083786570,7,0⟩,
  ⟨38959559512471591976970,11083786570,13,0⟩,
  ⟨38959559512471591976972,11083786570,5,0⟩,
  ⟨38959559512471625531400,11083786570,1,0⟩,
  ⟨38959559512471625531402,11083786570,5,0⟩,
  ⟨38959559512471625531404,11083786570,6,0⟩,
  ⟨38959559512471625531406,11083786570,1,0⟩,
  ⟨38959559513571103604744,11083786570,1,0⟩,
  ⟨38959559513571103604746,11083786570,5,0⟩,
  ⟨38959559513571103604748,11083786570,5,0⟩,
  ⟨38959559513571137159178,11083786570,1,0⟩,
  ⟨38959559513571137159180,11083786570,4,0⟩,
  ⟨38959559513571137159182,11083786570,3,0⟩,
  ⟨2417851639229258349412356,11083786570,1,0⟩,
  ⟨2417851639229258349412358,11083786570,8,0⟩,
  ⟨2417851639229258349412360,11083786570,18,0⟩,
  ⟨2417851639229258349412362,11083786570,11,0⟩,
  ⟨2417851639229258349412364,11083786570,1,0⟩,
  ⟨2417851639229258382966790,11083786570,1,0⟩,
  ⟨2417851639229258382966792,11083786570,6,0⟩,
  ⟨2417851639229258382966794,11083786570,9,0⟩,
  ⟨2417851639229258382966796,11083786570,3,0⟩,
  ⟨2417851639229292709150726,11083786570,1,0⟩,
  ⟨2417851639229292709150728,11083786570,7,0⟩,
  ⟨2417851639229292709150730,11083786570,13,0⟩,
  ⟨2417851639229292709150732,11083786570,5,0⟩,
  ⟨2417851639229292742705160,11083786570,1,0⟩,
  ⟨2417851639229292742705162,11083786570,5,0⟩,
  ⟨2417851639229292742705164,11083786570,6,0⟩,
  ⟨2417851639229292742705166,11083786570,1,0⟩,
  ⟨2417851639230357861040134,11083786570,1,0⟩,
  ⟨2417851639230357861040136,11083786570,6,0⟩,
  ⟨2417851639230357861040138,11083786570,8,0⟩,
  ⟨2417851639230357861040140,11083786570,2,0⟩,
  ⟨2417851639230357894594568,11083786570,1,0⟩,
  ⟨2417851639230357894594570,11083786570,5,0⟩,
  ⟨2417851639230357894594572,11083786570,5,0⟩,
  ⟨2417851639230357894594574,11083786570,1,0⟩,
  ⟨2417851639230392220778504,11083786570,1,0⟩,
  ⟨2417851639230392220778506,11083786570,5,0⟩,
  ⟨2417851639230392220778508,11083786570,5,0⟩,
  ⟨2417851639230392254332938,11083786570,1,0⟩,
  ⟨2417851639230392254332940,11083786570,4,0⟩,
  ⟨2417851639230392254332942,11083786570,3,0⟩,
  ⟨2417851675258055368376326,11083786570,1,0⟩,
  ⟨2417851675258055368376328,11083786570,7,0⟩,
  ⟨2417851675258055368376330,11083786570,13,0⟩,
  ⟨2417851675258055368376332,11083786570,5,0⟩,
  ⟨2417851675258055401930760,11083786570,1,0⟩,
  ⟨2417851675258055401930762,11083786570,5,0⟩,
  ⟨2417851675258055401930764,11083786570,6,0⟩,
  ⟨2417851675258055401930766,11083786570,1,0⟩,
  ⟨2417851675259154880004104,11083786570,1,0⟩,
  ⟨2417851675259154880004106,11083786570,5,0⟩,
  ⟨2417851675259154880004108,11083786570,5,0⟩,
  ⟨2417851675259154913558538,11083786570,1,0⟩,
  ⟨2417851675259154913558540,11083786570,4,0⟩,
  ⟨2417851675259154913558542,11083786570,3,0⟩,
  ⟨6,11083819338,1,0⟩,
  ⟨34359738376,11083819338,1,0⟩,
  ⟨35184372088840,11083819338,1,0⟩,
  ⟨35218731827210,11083819338,1,0⟩,
  ⟨36028797018963976,11083819338,1,0⟩,
  ⟨36063981391052810,11083819338,1,0⟩,
  ⟨1152921504606846984,11083819338,1,0⟩,
  ⟨1152921538966585354,11083819338,1,0⟩,
  ⟨1152956688978935818,11083819338,1,0⟩,
  ⟨1152956723338674188,11083819338,1,0⟩,
  ⟨1188950301625810954,11083819338,1,0⟩,
  ⟨1188985485997899788,11083819338,1,0⟩,
  ⟨73786976294838206474,11083819338,1,0⟩,
  ⟨73787011479210295308,11083819338,1,0⟩,
  ⟨1180591620717411303432,11083819338,1,0⟩,
  ⟨1180591620751771041802,11083819338,1,0⟩,
  ⟨1180627649514430267402,11083819338,1,0⟩,
  ⟨1181744542222018150410,11083819338,1,0⟩,
  ⟨1181744542256377888780,11083819338,1,0⟩,
  ⟨1181780571019037114380,11083819338,1,0⟩,
  ⟨1254378597012249509900,11083819338,1,0⟩,
  ⟨37778931862957161709576,11083819338,1,0⟩,
  ⟨37778931862991521447946,11083819338,1,0⟩,
  ⟨37778931898141533798410,11083819338,1,0⟩,
  ⟨37778931898175893536780,11083819338,1,0⟩,
  ⟨37778967891754180673546,11083819338,1,0⟩,
  ⟨37778967926938552762380,11083819338,1,0⟩,
  ⟨38959523483674573013002,11083819338,1,0⟩,
  ⟨38959523483708932751372,11083819338,1,0⟩,
  ⟨38959559512471591976972,11083819338,1,0⟩,
  ⟨2417851639229258349412362,11083819338,1,0⟩,
  ⟨2417851639229292709150732,11083819338,1,0⟩,
  ⟨2417851675258055368376332,11083819338,1,0⟩,
  ⟨1125899906842632,11084802378,1,0⟩,
  ⟨1125934266581002,11084802378,1,0⟩,
  ⟨37154696925806602,11084802378,1,0⟩,
  ⟨1154047404513689610,11084802378,1,0⟩,
  ⟨1154047438873427980,11084802378,1,0⟩,
  ⟨1190076201532653580,11084802378,1,0⟩,
  ⟨73788102194745049100,11084802378,1,0⟩,
  ⟨37778932988857068552202,11084802378,1,0⟩,
  ⟨37778932988891428290572,11084802378,1,0⟩,
  ⟨37778969017654087516172,11084802378,1,0⟩,
  ⟨1125899906842628,11084835146,1,0⟩,
  ⟨1125899906842630,11084835146,6,0⟩,
  ⟨1125899906842632,11084835146,8,0⟩,
  ⟨1125899906842634,11084835146,2,0⟩,
  ⟨1125899940397062,11084835146,1,0⟩,
  ⟨1125899940397064,11084835146,5,0⟩,
  ⟨1125899940397066,11084835146,5,0⟩,
  ⟨1125899940397068,11084835146,1,0⟩,
  ⟨1125934266580998,11084835146,1,0⟩,
  ⟨1125934266581000,11084835146,5,0⟩,
  ⟨1125934266581002,11084835146,5,0⟩,
  ⟨1125934300135432,11084835146,1,0⟩,
  ⟨1125934300135434,11084835146,4,0⟩,
  ⟨1125934300135436,11084835146,3,0⟩,
  ⟨37154696925806598,11084835146,1,0⟩,
  ⟨37154696925806600,11084835146,5,0⟩,
  ⟨37154696925806602,11084835146,5,0⟩,
  ⟨37154696959361032,11084835146,1,0⟩,
  ⟨37154696959361034,11084835146,4,0⟩,
  ⟨37154696959361036,11084835146,3,0⟩,
  ⟨1154047404513689606,11084835146,1,0⟩,
  ⟨1154047404513689608,11084835146,5,0⟩,
  ⟨1154047404513689610,11084835146,4,0⟩,
  ⟨1154047404547244040,11084835146,1,0⟩,
  ⟨1154047404547244042,11084835146,4,0⟩,
  ⟨1154047404547244044,11084835146,2,0⟩,
  ⟨1154047438873427976,11084835146,1,0⟩,
  ⟨1154047438873427978,11084835146,4,0⟩,
  ⟨1154047438873427980,11084835146,2,0⟩,
  ⟨1154047438906982410,11084835146,1,0⟩,
  ⟨1154047438906982412,11084835146,3,0⟩,
  ⟨1154047438906982414,11084835146,1,0⟩,
  ⟨1190076201532653576,11084835146,1,0⟩,
  ⟨1190076201532653578,11084835146,4,0⟩,
  ⟨1190076201532653580,11084835146,2,0⟩,
  ⟨1190076201566208010,11084835146,1,0⟩,
  ⟨1190076201566208012,11084835146,3,0⟩,
  ⟨1190076201566208014,11084835146,1,0⟩,
  ⟨73788102194745049096,11084835146,1,0⟩,
  ⟨73788102194745049098,11084835146,4,0⟩,
  ⟨73788102194745049100,11084835146,2,0⟩,
  ⟨73788102194778603530,11084835146,1,0⟩,
  ⟨73788102194778603532,11084835146,3,0⟩,
  ⟨73788102194778603534,11084835146,1,0⟩,
  ⟨37778932988857068552198,11084835146,1,0⟩,
  ⟨37778932988857068552200,11084835146,5,0⟩,
  ⟨37778932988857068552202,11084835146,4,0⟩,
  ⟨37778932988857102106632,11084835146,1,0⟩,
  ⟨37778932988857102106634,11084835146,4,0⟩,
  ⟨37778932988857102106636,11084835146,2,0⟩,
  ⟨37778932988891428290568,11084835146,1,0⟩,
  ⟨37778932988891428290570,11084835146,4,0⟩,
  ⟨37778932988891428290572,11084835146,2,0⟩,
  ⟨37778932988891461845002,11084835146,1,0⟩,
  ⟨37778932988891461845004,11084835146,3,0⟩,
  ⟨37778932988891461845006,11084835146,1,0⟩,
  ⟨37778969017654087516168,11084835146,1,0⟩,
  ⟨37778969017654087516170,11084835146,4,0⟩,
  ⟨37778969017654087516172,11084835146,2,0⟩,
  ⟨37778969017654121070602,11084835146,1,0⟩,
  ⟨37778969017654121070604,11084835146,3,0⟩,
  ⟨37778969017654121070606,11084835146,1,0⟩,
  ⟨36894614047325945865,11116292426,1,0⟩,
  ⟨36894614047325945867,11116292426,2,0⟩,
  ⟨36894614047359500299,11116292426,1,0⟩,
  ⟨36894614047359500301,11116292426,1,0⟩,
  ⟨36894614047325945867,11116325194,1,0⟩,
  ⟨36893488147419103237,11117341002,1,0⟩,
  ⟨36893488147419103239,11117341002,5,0⟩,
  ⟨36893488147419103241,11117341002,6,0⟩,
  ⟨36893488147419103243,11117341002,1,0⟩,
  ⟨36893488147452657671,11117341002,1,0⟩,
  ⟨36893488147452657673,11117341002,3,0⟩,
  ⟨36893488147452657675,11117341002,2,0⟩,
  ⟨36893489246930731015,11117341002,1,0⟩,
  ⟨36893489246930731017,11117341002,3,0⟩,
  ⟨36893489246930731019,11117341002,2,0⟩,
  ⟨36893489246964285449,11117341002,1,0⟩,
  ⟨36893489246964285451,11117341002,2,0⟩,
  ⟨36893489246964285453,11117341002,1,0⟩,
  ⟨36893523331791192071,11117341002,1,0⟩,
  ⟨36893523331791192073,11117341002,4,0⟩,
  ⟨36893523331791192075,11117341002,3,0⟩,
  ⟨36893523331824746505,11117341002,1,0⟩,
  ⟨36893523331824746507,11117341002,2,0⟩,
  ⟨36893523331824746509,11117341002,1,0⟩,
  ⟨36893524431302819849,11117341002,1,0⟩,
  ⟨36893524431302819851,11117341002,2,0⟩,
  ⟨36893524431336374283,11117341002,1,0⟩,
  ⟨36893524431336374285,11117341002,1,0⟩,
  ⟨36895739947232788489,11117341002,(-1),0⟩,
  ⟨36895739947232788491,11117341002,(-2),0⟩,
  ⟨36895739947266342923,11117341002,(-1),0⟩,
  ⟨36895739947266342925,11117341002,(-1),0⟩,
  ⟨1217485108864830406663,11117341002,1,0⟩,
  ⟨1217485108864830406665,11117341002,4,0⟩,
  ⟨1217485108864830406667,11117341002,3,0⟩,
  ⟨1217485108864863961097,11117341002,1,0⟩,
  ⟨1217485108864863961099,11117341002,2,0⟩,
  ⟨1217485108864863961101,11117341002,1,0⟩,
  ⟨1217485109964342034441,11117341002,1,0⟩,
  ⟨1217485109964342034443,11117341002,2,0⟩,
  ⟨1217485109964375588875,11117341002,1,0⟩,
  ⟨1217485109964375588877,11117341002,1,0⟩,
  ⟨36893488147419103241,11117373770,1,0⟩,
  ⟨36893523331791192075,11117373770,1,0⟩,
  ⟨1217485108864830406667,11117373770,1,0⟩,
  ⟨36894614047325945865,11118389578,1,0⟩,
  ⟨36894614047325945867,11118389578,2,0⟩,
  ⟨36894614047359500299,11118389578,1,0⟩,
  ⟨36894614047359500301,11118389578,1,0⟩,
  ⟨1208962713102776593809418,12123941194,(-1),0⟩,
  ⟨1208962713102776593809416,12123973962,1,0⟩,
  ⟨1208962713102776593809418,12123973962,3,0⟩,
  ⟨1208962713102776593809420,12123973962,1,0⟩,
  ⟨1208962713102776627363850,12123973962,1,0⟩,
  ⟨1208962713102776627363852,12123973962,1,0⟩,
  ⟨1208962713103876105437194,12123973962,1,0⟩,
  ⟨1208962713103876105437196,12123973962,2,0⟩,
  ⟨1208962713103876138991628,12123973962,1,0⟩,
  ⟨1208962713103876138991630,12123973962,1,0⟩,
  ⟨1208962714228676500652042,12124989770,1,0⟩,
  ⟨1208962714228676500652044,12124989770,1,0⟩,
  ⟨1208962714228676500652042,12125022538,1,0⟩,
  ⟨1208962714228676500652044,12125022538,2,0⟩,
  ⟨1208962714228676534206476,12125022538,1,0⟩,
  ⟨1208962714228676534206478,12125022538,1,0⟩,
  ⟨1208925819614629174706185,12157495626,1,0⟩,
  ⟨1208925819614663534444555,12157495626,1,0⟩,
  ⟨1208925855643426193670155,12157495626,1,0⟩,
  ⟨1208925819614629174706181,12157528394,1,0⟩,
  ⟨1208925819614629174706183,12157528394,5,0⟩,
  ⟨1208925819614629174706185,12157528394,5,0⟩,
  ⟨1208925819614629174706187,12157528394,1,0⟩,
  ⟨1208925819614629208260615,12157528394,1,0⟩,
  ⟨1208925819614629208260617,12157528394,3,0⟩,
  ⟨1208925819614629208260619,12157528394,1,0⟩,
  ⟨1208925819614663534444551,12157528394,1,0⟩,
  ⟨1208925819614663534444553,12157528394,4,0⟩,
  ⟨1208925819614663534444555,12157528394,2,0⟩,
  ⟨1208925819614663567998985,12157528394,1,0⟩,
  ⟨1208925819614663567998987,12157528394,2,0⟩,
  ⟨1208925819615728686333959,12157528394,1,0⟩,
  ⟨1208925819615728686333961,12157528394,4,0⟩,
  ⟨1208925819615728686333963,12157528394,2,0⟩,
  ⟨1208925819615728719888393,12157528394,1,0⟩,
  ⟨1208925819615728719888395,12157528394,3,0⟩,
  ⟨1208925819615728719888397,12157528394,1,0⟩,
  ⟨1208925819615763046072329,12157528394,1,0⟩,
  ⟨1208925819615763046072331,12157528394,3,0⟩,
  ⟨1208925819615763079626763,12157528394,1,0⟩,
  ⟨1208925819615763079626765,12157528394,2,0⟩,
  ⟨1208925855643426193670151,12157528394,1,0⟩,
  ⟨1208925855643426193670153,12157528394,4,0⟩,
  ⟨1208925855643426193670155,12157528394,2,0⟩,
  ⟨1208925855643426227224585,12157528394,1,0⟩,
  ⟨1208925855643426227224587,12157528394,2,0⟩,
  ⟨1208925855644525705297929,12157528394,1,0⟩,
  ⟨1208925855644525705297931,12157528394,3,0⟩,
  ⟨1208925855644525738852363,12157528394,1,0⟩,
  ⟨1208925855644525738852365,12157528394,2,0⟩,
  ⟨1208925820740529081548809,12158544202,(-1),0⟩,
  ⟨1208925820740563441287179,12158544202,(-1),0⟩,
  ⟨1208925856769326100512779,12158544202,(-1),0⟩,
  ⟨1208925820740529081548807,12158576970,1,0⟩,
  ⟨1208925820740529081548809,12158576970,4,0⟩,
  ⟨1208925820740529081548811,12158576970,2,0⟩,
  ⟨1208925820740529115103241,12158576970,1,0⟩,
  ⟨1208925820740529115103243,12158576970,3,0⟩,
  ⟨1208925820740529115103245,12158576970,1,0⟩,
  ⟨1208925820740563441287177,12158576970,1,0⟩,
  ⟨1208925820740563441287179,12158576970,3,0⟩,
  ⟨1208925820740563474841611,12158576970,1,0⟩,
  ⟨1208925820740563474841613,12158576970,2,0⟩,
  ⟨1208925856769326100512777,12158576970,1,0⟩,
  ⟨1208925856769326100512779,12158576970,3,0⟩,
  ⟨1208925856769326134067211,12158576970,1,0⟩,
  ⟨1208925856769326134067213,12158576970,2,0⟩],[29, 28, 0, 0, 0, 0, 0, 0, 0, 0],false⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathAFirstSlackPureMemoTable : ℕ→PureFullMemoNode
  | 0=>pathAFirstSlackPureMemoNode00
  | 1=>pathAFirstSlackPureMemoNode01
  | 2=>pathAFirstSlackPureMemoNode02
  | 3=>pathAFirstSlackPureMemoNode03
  | 4=>pathAFirstSlackPureMemoNode04
  | 5=>pathAFirstSlackPureMemoNode05
  | 6=>pathAFirstSlackPureMemoNode06
  | 7=>pathAFirstSlackPureMemoNode07
  | 8=>pathAFirstSlackPureMemoNode08
  | 9=>pathAFirstSlackPureMemoNode09
  | 10=>pathAFirstSlackPureMemoNode10
  | 11=>pathAFirstSlackPureMemoNode11
  | 12=>pathAFirstSlackPureMemoNode12
  | 13=>pathAFirstSlackPureMemoNode13
  | 14=>pathAFirstSlackPureMemoNode14
  | 15=>pathAFirstSlackPureMemoNode15
  | 16=>pathAFirstSlackPureMemoNode16
  | 17=>pathAFirstSlackPureMemoNode17
  | 18=>pathAFirstSlackPureMemoNode18
  | 19=>pathAFirstSlackPureMemoNode19
  | 20=>pathAFirstSlackPureMemoNode20
  | 21=>pathAFirstSlackPureMemoNode21
  | 22=>pathAFirstSlackPureMemoNode22
  | 23=>pathAFirstSlackPureMemoNode23
  | 24=>pathAFirstSlackPureMemoNode24
  | 25=>pathAFirstSlackPureMemoNode25
  | 26=>pathAFirstSlackPureMemoNode26
  | 27=>pathAFirstSlackPureMemoNode27
  | 28=>pathAFirstSlackPureMemoNode28
  | 29=>pathAFirstSlackPureMemoNode29
  | 30=>pathAFirstSlackPureMemoNode30
  | _=>default
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathAFirstSlackPureMemoCheck00 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 0=true := by
  decide +kernel
theorem pathAFirstSlackPureMemoCheck01 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 1=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathAFirstSlackPureMemoCheck02 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 2=true := by
  decide +kernel
theorem pathAFirstSlackPureMemoCheck03 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 3=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathAFirstSlackPureMemoCheck04 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 4=true := by
  decide +kernel
theorem pathAFirstSlackPureMemoCheck05 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 5=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathAFirstSlackPureMemoCheck06 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 6=true := by
  decide +kernel
theorem pathAFirstSlackPureMemoCheck07 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 7=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathAFirstSlackPureMemoCheck08 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 8=true := by
  decide +kernel
theorem pathAFirstSlackPureMemoCheck09 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 9=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathAFirstSlackPureMemoCheck10 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 10=true := by
  decide +kernel
theorem pathAFirstSlackPureMemoCheck11 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 11=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathAFirstSlackPureMemoCheck12 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 12=true := by
  decide +kernel
theorem pathAFirstSlackPureMemoCheck13 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 13=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathAFirstSlackPureMemoCheck14 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 14=true := by
  decide +kernel
theorem pathAFirstSlackPureMemoCheck15 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 15=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathAFirstSlackPureMemoCheck16 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 16=true := by
  decide +kernel
theorem pathAFirstSlackPureMemoCheck17 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 17=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathAFirstSlackPureMemoCheck18 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 18=true := by
  decide +kernel
theorem pathAFirstSlackPureMemoCheck19 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 19=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathAFirstSlackPureMemoCheck20 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 20=true := by
  decide +kernel
theorem pathAFirstSlackPureMemoCheck21 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 21=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathAFirstSlackPureMemoCheck22 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 22=true := by
  decide +kernel
theorem pathAFirstSlackPureMemoCheck23 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 23=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathAFirstSlackPureMemoCheck24 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 24=true := by
  decide +kernel
theorem pathAFirstSlackPureMemoCheck25 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 25=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathAFirstSlackPureMemoCheck26 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 26=true := by
  decide +kernel
theorem pathAFirstSlackPureMemoCheck27 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 27=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathAFirstSlackPureMemoCheck28 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 28=true := by
  decide +kernel
theorem pathAFirstSlackPureMemoCheck29 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 29=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathAFirstSlackPureMemoCheck30 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 30=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathAFirstSlackPureMemo_all : ∀ i,i<31→pureFullMemoNodeCorrect pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 i := by
  intro i hi
  have E : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathAFirstSlackPureMemoTable 31 i=true := by
    by_cases h0:i=0
    · subst i; exact pathAFirstSlackPureMemoCheck00
    by_cases h1:i=1
    · subst i; exact pathAFirstSlackPureMemoCheck01
    by_cases h2:i=2
    · subst i; exact pathAFirstSlackPureMemoCheck02
    by_cases h3:i=3
    · subst i; exact pathAFirstSlackPureMemoCheck03
    by_cases h4:i=4
    · subst i; exact pathAFirstSlackPureMemoCheck04
    by_cases h5:i=5
    · subst i; exact pathAFirstSlackPureMemoCheck05
    by_cases h6:i=6
    · subst i; exact pathAFirstSlackPureMemoCheck06
    by_cases h7:i=7
    · subst i; exact pathAFirstSlackPureMemoCheck07
    by_cases h8:i=8
    · subst i; exact pathAFirstSlackPureMemoCheck08
    by_cases h9:i=9
    · subst i; exact pathAFirstSlackPureMemoCheck09
    by_cases h10:i=10
    · subst i; exact pathAFirstSlackPureMemoCheck10
    by_cases h11:i=11
    · subst i; exact pathAFirstSlackPureMemoCheck11
    by_cases h12:i=12
    · subst i; exact pathAFirstSlackPureMemoCheck12
    by_cases h13:i=13
    · subst i; exact pathAFirstSlackPureMemoCheck13
    by_cases h14:i=14
    · subst i; exact pathAFirstSlackPureMemoCheck14
    by_cases h15:i=15
    · subst i; exact pathAFirstSlackPureMemoCheck15
    by_cases h16:i=16
    · subst i; exact pathAFirstSlackPureMemoCheck16
    by_cases h17:i=17
    · subst i; exact pathAFirstSlackPureMemoCheck17
    by_cases h18:i=18
    · subst i; exact pathAFirstSlackPureMemoCheck18
    by_cases h19:i=19
    · subst i; exact pathAFirstSlackPureMemoCheck19
    by_cases h20:i=20
    · subst i; exact pathAFirstSlackPureMemoCheck20
    by_cases h21:i=21
    · subst i; exact pathAFirstSlackPureMemoCheck21
    by_cases h22:i=22
    · subst i; exact pathAFirstSlackPureMemoCheck22
    by_cases h23:i=23
    · subst i; exact pathAFirstSlackPureMemoCheck23
    by_cases h24:i=24
    · subst i; exact pathAFirstSlackPureMemoCheck24
    by_cases h25:i=25
    · subst i; exact pathAFirstSlackPureMemoCheck25
    by_cases h26:i=26
    · subst i; exact pathAFirstSlackPureMemoCheck26
    by_cases h27:i=27
    · subst i; exact pathAFirstSlackPureMemoCheck27
    by_cases h28:i=28
    · subst i; exact pathAFirstSlackPureMemoCheck28
    by_cases h29:i=29
    · subst i; exact pathAFirstSlackPureMemoCheck29
    have h:i=30:=by omega
    subst i; exact pathAFirstSlackPureMemoCheck30
  exact pureFullMemoNodeCheck_sound _ _ _ _ E
theorem pathAFirstSlackPureMemo_root : pureRadixSparseDet 10 (pureMemoMinor pathAFirstSlackPureOriginal 10 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11] [0, 1, 2, 3, 4, 7, 8, 9, 10, 11])=pathAFirstSlackPureMemoNode30.value := by
  exact pureFullMemoNodeSound _ _ _ pathAFirstSlackPureMemo_all 10 30 (by decide) (by decide)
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
def fivePathAUnpack (k q : ℕ) : ExpTerm 19 7 :=
  ⟨fun i=>k / 32^i.val % 32, fun i=>(Int.ofNat (q / 3^i.val % 3))-1⟩
def fivePathARawPacked (k q : ℕ) (a b : ℤ) : ExpRawTerm 19 7 :=
  ⟨⟨a,b⟩,fivePathAUnpack k q⟩
def fivePathAOriginalRaw (i j : Fin 12) : ExpRawPoly 19 7 :=
  match i.val,j.val with
  | 0,0 => [expRawOne 19 7]
  | 0,1 => [fivePathARawPacked 1 1093 (0) (1)]
  | 0,3 => [fivePathARawPacked 1 1093 (0) (1)]
  | 0,8 => [fivePathARawPacked 1 1093 (0) (1)]
  | 1,0 => [fivePathARawPacked 1 1093 (0) (1)]
  | 1,1 => [expRawOne 19 7]
  | 1,5 => [fivePathARawPacked 1 1093 (0) (1)]
  | 1,6 => [fivePathARawPacked 1 1093 (0) (1)]
  | 2,2 => [expRawOne 19 7]
  | 2,3 => [fivePathARawPacked 1 1093 (0) (1)]
  | 2,4 => [fivePathARawPacked 1 1093 (0) (1)]
  | 2,11 => [fivePathARawPacked 1 1093 (0) (1)]
  | 3,0 => [fivePathARawPacked 1 1093 (0) (1)]
  | 3,2 => [fivePathARawPacked 1 1093 (0) (1)]
  | 3,3 => [expRawOne 19 7]
  | 3,9 => [fivePathARawPacked 1 1093 (0) (1)]
  | 4,2 => [fivePathARawPacked 1 1093 (0) (1)]
  | 4,4 => [expRawOne 19 7]
  | 4,7 => [fivePathARawPacked 1 1093 (0) (1)]
  | 4,10 => [fivePathARawPacked 1 1093 (0) (1)]
  | 5,1 => [fivePathARawPacked 1 1093 (0) (1)]
  | 5,5 => [expRawOne 19 7, fivePathARawPacked 34 1093 (1) (0), fivePathARawPacked 1048578 1093 (1) (0)]
  | 5,6 => [fivePathARawPacked 32770 1094 (-1) (0)]
  | 5,8 => [fivePathARawPacked 1073741826 1096 (0) (-1)]
  | 6,1 => [fivePathARawPacked 1 1093 (0) (1)]
  | 6,5 => [fivePathARawPacked 32770 1092 (-1) (0)]
  | 6,6 => [expRawOne 19 7, fivePathARawPacked 1026 1093 (1) (0), fivePathARawPacked 34359738370 1093 (1) (0)]
  | 6,9 => [fivePathARawPacked 34359738370 1102 (1) (0)]
  | 7,4 => [fivePathARawPacked 1 1093 (0) (1)]
  | 7,7 => [expRawOne 19 7, fivePathARawPacked 1099511627778 1093 (1) (0)]
  | 7,8 => [fivePathARawPacked 1 1120 (0) (1)]
  | 7,10 => [fivePathARawPacked 1125899906842626 1174 (-1) (0)]
  | 8,0 => [fivePathARawPacked 1 1093 (0) (1)]
  | 8,5 => [fivePathARawPacked 1073741826 1090 (0) (-1)]
  | 8,7 => [fivePathARawPacked 1 1066 (0) (1)]
  | 8,8 => [expRawOne 19 7, fivePathARawPacked 33554434 1093 (1) (0)]
  | 9,3 => [fivePathARawPacked 1 1093 (0) (1)]
  | 9,6 => [fivePathARawPacked 34359738370 1084 (1) (0)]
  | 9,9 => [expRawOne 19 7, fivePathARawPacked 34359738370 1093 (1) (0), fivePathARawPacked 36028797018963970 1093 (1) (0)]
  | 9,11 => [fivePathARawPacked 36893488147419103234 1336 (0) (-1)]
  | 10,4 => [fivePathARawPacked 1 1093 (0) (1)]
  | 10,7 => [fivePathARawPacked 1125899906842626 1012 (-1) (0)]
  | 10,10 => [expRawOne 19 7, fivePathARawPacked 35184372088834 1093 (1) (0), fivePathARawPacked 1180591620717411303426 1093 (1) (0)]
  | 10,11 => [fivePathARawPacked 1208925819614629174706178 1822 (0) (-1)]
  | 11,2 => [fivePathARawPacked 1 1093 (0) (1)]
  | 11,9 => [fivePathARawPacked 36893488147419103234 850 (0) (-1)]
  | 11,10 => [fivePathARawPacked 1208925819614629174706178 364 (0) (-1)]
  | 11,11 => [expRawOne 19 7, fivePathARawPacked 1152921504606846978 1093 (1) (0), fivePathARawPacked 37778931862957161709570 1093 (1) (0)]
  | _,_ => []

def fivePathASchurCenter9 : Fin 3→Fin 12 := ![1,3,4]
def fivePathASchurRetained9 : Fin 9→Fin 12 := ![0,5,6,8,2,7,9,10,11]
noncomputable def fivePathASchurCenterRetained9 : Fin 3 ⊕ Fin 9 ≃ Fin 12 :=
  Equiv.ofBijective (Sum.elim fivePathASchurCenter9 fivePathASchurRetained9) (by decide +kernel)
def fivePathASchurSourceRaw9 (i j : Fin 9) : ExpRawPoly 19 7 :=
  expRawNormalize (fivePathAOriginalRaw (fivePathASchurRetained9 i) (fivePathASchurRetained9 j) ++
    (expRawPolyMul (fivePathAOriginalRaw (fivePathASchurRetained9 i) (fivePathASchurCenter9 0))
      (fivePathAOriginalRaw (fivePathASchurCenter9 0) (fivePathASchurRetained9 j))).map (expRawScale (-1)) ++
    (expRawPolyMul (fivePathAOriginalRaw (fivePathASchurRetained9 i) (fivePathASchurCenter9 1))
      (fivePathAOriginalRaw (fivePathASchurCenter9 1) (fivePathASchurRetained9 j))).map (expRawScale (-1)) ++
    (expRawPolyMul (fivePathAOriginalRaw (fivePathASchurRetained9 i) (fivePathASchurCenter9 2))
      (fivePathAOriginalRaw (fivePathASchurCenter9 2) (fivePathASchurRetained9 j))).map (expRawScale (-1)))
def fivePathASchurRaw9 (i j : Fin 9) : ExpRawPoly 19 7 :=
  match i.val,j.val with
  | 0,0 => [expRawOne 19 7, fivePathARawPacked 2 1093 (2) (0)]
  | 0,1 => [fivePathARawPacked 2 1093 (1) (0)]
  | 0,2 => [fivePathARawPacked 2 1093 (1) (0)]
  | 0,3 => [fivePathARawPacked 1 1093 (0) (1)]
  | 0,4 => [fivePathARawPacked 2 1093 (1) (0)]
  | 0,6 => [fivePathARawPacked 2 1093 (1) (0)]
  | 1,0 => [fivePathARawPacked 2 1093 (1) (0)]
  | 1,1 => [expRawOne 19 7, fivePathARawPacked 2 1093 (1) (0), fivePathARawPacked 1048578 1093 (1) (0), fivePathARawPacked 34 1093 (1) (0)]
  | 1,2 => [fivePathARawPacked 2 1093 (1) (0), fivePathARawPacked 32770 1094 (-1) (0)]
  | 1,3 => [fivePathARawPacked 1073741826 1096 (0) (-1)]
  | 2,0 => [fivePathARawPacked 2 1093 (1) (0)]
  | 2,1 => [fivePathARawPacked 2 1093 (1) (0), fivePathARawPacked 32770 1092 (-1) (0)]
  | 2,2 => [expRawOne 19 7, fivePathARawPacked 2 1093 (1) (0), fivePathARawPacked 34359738370 1093 (1) (0), fivePathARawPacked 1026 1093 (1) (0)]
  | 2,6 => [fivePathARawPacked 34359738370 1102 (1) (0)]
  | 3,0 => [fivePathARawPacked 1 1093 (0) (1)]
  | 3,1 => [fivePathARawPacked 1073741826 1090 (0) (-1)]
  | 3,3 => [expRawOne 19 7, fivePathARawPacked 33554434 1093 (1) (0)]
  | 3,5 => [fivePathARawPacked 1 1066 (0) (1)]
  | 4,0 => [fivePathARawPacked 2 1093 (1) (0)]
  | 4,4 => [expRawOne 19 7, fivePathARawPacked 2 1093 (2) (0)]
  | 4,5 => [fivePathARawPacked 2 1093 (1) (0)]
  | 4,6 => [fivePathARawPacked 2 1093 (1) (0)]
  | 4,7 => [fivePathARawPacked 2 1093 (1) (0)]
  | 4,8 => [fivePathARawPacked 1 1093 (0) (1)]
  | 5,3 => [fivePathARawPacked 1 1120 (0) (1)]
  | 5,4 => [fivePathARawPacked 2 1093 (1) (0)]
  | 5,5 => [expRawOne 19 7, fivePathARawPacked 2 1093 (1) (0), fivePathARawPacked 1099511627778 1093 (1) (0)]
  | 5,7 => [fivePathARawPacked 2 1093 (1) (0), fivePathARawPacked 1125899906842626 1174 (-1) (0)]
  | 6,0 => [fivePathARawPacked 2 1093 (1) (0)]
  | 6,2 => [fivePathARawPacked 34359738370 1084 (1) (0)]
  | 6,4 => [fivePathARawPacked 2 1093 (1) (0)]
  | 6,6 => [expRawOne 19 7, fivePathARawPacked 2 1093 (1) (0), fivePathARawPacked 36028797018963970 1093 (1) (0), fivePathARawPacked 34359738370 1093 (1) (0)]
  | 6,8 => [fivePathARawPacked 36893488147419103234 1336 (0) (-1)]
  | 7,4 => [fivePathARawPacked 2 1093 (1) (0)]
  | 7,5 => [fivePathARawPacked 2 1093 (1) (0), fivePathARawPacked 1125899906842626 1012 (-1) (0)]
  | 7,7 => [expRawOne 19 7, fivePathARawPacked 2 1093 (1) (0), fivePathARawPacked 1180591620717411303426 1093 (1) (0), fivePathARawPacked 35184372088834 1093 (1) (0)]
  | 7,8 => [fivePathARawPacked 1208925819614629174706178 1822 (0) (-1)]
  | 8,4 => [fivePathARawPacked 1 1093 (0) (1)]
  | 8,6 => [fivePathARawPacked 36893488147419103234 850 (0) (-1)]
  | 8,7 => [fivePathARawPacked 1208925819614629174706178 364 (0) (-1)]
  | 8,8 => [expRawOne 19 7, fivePathARawPacked 37778931862957161709570 1093 (1) (0), fivePathARawPacked 1152921504606846978 1093 (1) (0)]
  | _,_ => []

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix
local instance (n m d:ℕ)(a:ExpRadixTerm):Decidable (expRadixGood n m d a) := by
  unfold expRadixGood expRadixFits
  infer_instance
def pathAFirstSlackOriginalRadix : Matrix (Fin 12) (Fin 12) ExpRadixPoly :=
  fun i j=>(pathAFirstSlackPureOriginal i j).map pureRadixToExp
theorem pathAFirstSlackOriginalRadix_good : expRadixMatrixGood 19 7 12 pathAFirstSlackOriginalRadix := by
  have H : ∀ i j:Fin 12,(pathAFirstSlackOriginalRadix i j).all (fun a=>decide (expRadixGood 19 7 1 a))=true := by
    decide +kernel
  intro i j a ha
  exact of_decide_eq_true (List.all_eq_true.mp (H i j) a ha)
lemma pathAFirstSlackRadixDigit_div_pow (a i:ℕ): expRadixDigit a i=a/32^i%32 := by
  induction i generalizing a with
  | zero=>simp [expRadixDigit]
  | succ i ih=>
    rw [expRadixDigit,ih,Nat.div_div_eq_div_mul,pow_succ]
    rw [Nat.mul_comm 32]
lemma pathAFirstSlackRadixTerm_raw (p q r:ℕ)(a b:ℤ)
    (h:∀ i:Fin 7,(expRadixDecode 7 r i:ℤ)-1=((q/3^i.val%3:ℕ):ℤ)-1):
    expRadixRaw 19 7 1 ⟨p,r,⟨a,b⟩⟩=fivePathARawPacked p q a b := by
  unfold expRadixRaw fivePathARawPacked fivePathAUnpack
  congr 1
  apply ExpTerm.ext
  · intro i
    exact pathAFirstSlackRadixDigit_div_pow p i.val
  · exact h
lemma pathAFirstSlackRawOne : expRawOne 19 7=fivePathARawPacked 0 1093 1 0 := by
  unfold expRawOne expKeyZero fivePathARawPacked fivePathAUnpack
  congr 1
  apply ExpTerm.ext
  · intro i; simp
  · intro i; fin_cases i <;> rfl
lemma pathAFirstSlackOriginalRadixTerm00_raw : expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 0 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm01_raw : expRadixRaw 19 7 1 ⟨1,1108345889,⟨(0),(1)⟩⟩=fivePathARawPacked 1 1066 (0) (1) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm02_raw : expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩=fivePathARawPacked 1 1093 (0) (1) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm03_raw : expRadixRaw 19 7 1 ⟨1,1108411425,⟨(0),(1)⟩⟩=fivePathARawPacked 1 1120 (0) (1) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm04_raw : expRadixRaw 19 7 1 ⟨34,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 34 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm05_raw : expRadixRaw 19 7 1 ⟨1026,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 1026 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm06_raw : expRadixRaw 19 7 1 ⟨32770,1108378656,⟨(-1),(0)⟩⟩=fivePathARawPacked 32770 1092 (-1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm07_raw : expRadixRaw 19 7 1 ⟨32770,1108378658,⟨(-1),(0)⟩⟩=fivePathARawPacked 32770 1094 (-1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm08_raw : expRadixRaw 19 7 1 ⟨1048578,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 1048578 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm09_raw : expRadixRaw 19 7 1 ⟨33554434,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 33554434 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm10_raw : expRadixRaw 19 7 1 ⟨1073741826,1108378625,⟨(0),(-1)⟩⟩=fivePathARawPacked 1073741826 1090 (0) (-1) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm11_raw : expRadixRaw 19 7 1 ⟨1073741826,1108378689,⟨(0),(-1)⟩⟩=fivePathARawPacked 1073741826 1096 (0) (-1) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm12_raw : expRadixRaw 19 7 1 ⟨34359738370,1108377633,⟨(1),(0)⟩⟩=fivePathARawPacked 34359738370 1084 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm13_raw : expRadixRaw 19 7 1 ⟨34359738370,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 34359738370 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm14_raw : expRadixRaw 19 7 1 ⟨34359738370,1108379681,⟨(1),(0)⟩⟩=fivePathARawPacked 34359738370 1102 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm15_raw : expRadixRaw 19 7 1 ⟨1099511627778,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 1099511627778 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm16_raw : expRadixRaw 19 7 1 ⟨35184372088834,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 35184372088834 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm17_raw : expRadixRaw 19 7 1 ⟨1125899906842626,1107330081,⟨(-1),(0)⟩⟩=fivePathARawPacked 1125899906842626 1012 (-1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm18_raw : expRadixRaw 19 7 1 ⟨1125899906842626,1109427233,⟨(-1),(0)⟩⟩=fivePathARawPacked 1125899906842626 1174 (-1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm19_raw : expRadixRaw 19 7 1 ⟨36028797018963970,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 36028797018963970 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm20_raw : expRadixRaw 19 7 1 ⟨1152921504606846978,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 1152921504606846978 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm21_raw : expRadixRaw 19 7 1 ⟨36893488147419103234,1074824225,⟨(0),(-1)⟩⟩=fivePathARawPacked 36893488147419103234 850 (0) (-1) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm22_raw : expRadixRaw 19 7 1 ⟨36893488147419103234,1141933089,⟨(0),(-1)⟩⟩=fivePathARawPacked 36893488147419103234 1336 (0) (-1) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm23_raw : expRadixRaw 19 7 1 ⟨1180591620717411303426,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 1180591620717411303426 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm24_raw : expRadixRaw 19 7 1 ⟨37778931862957161709570,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 37778931862957161709570 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm25_raw : expRadixRaw 19 7 1 ⟨1208925819614629174706178,34636833,⟨(0),(-1)⟩⟩=fivePathARawPacked 1208925819614629174706178 364 (0) (-1) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm26_raw : expRadixRaw 19 7 1 ⟨1208925819614629174706178,2182120481,⟨(0),(-1)⟩⟩=fivePathARawPacked 1208925819614629174706178 1822 (0) (-1) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
theorem pathAFirstSlackOriginalRadix_erase (i j:Fin 12) :
    (pathAFirstSlackOriginalRadix i j).map (expRadixRaw 19 7 1)=fivePathAOriginalRaw i j := by
  fin_cases i
  · fin_cases j
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackRawOne]
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackRawOne]
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackRawOne]
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
  · fin_cases j
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackRawOne]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackRawOne]
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
  · fin_cases j
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨34,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨1048578,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7, fivePathARawPacked 34 1093 (1) (0), fivePathARawPacked 1048578 1093 (1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackOriginalRadixTerm04_raw,pathAFirstSlackOriginalRadixTerm08_raw,pathAFirstSlackRawOne]
    · change [expRadixRaw 19 7 1 ⟨32770,1108378658,⟨(-1),(0)⟩⟩] = [fivePathARawPacked 32770 1094 (-1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm07_raw]
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1073741826,1108378689,⟨(0),(-1)⟩⟩] = [fivePathARawPacked 1073741826 1096 (0) (-1)]
      simp only [pathAFirstSlackOriginalRadixTerm11_raw]
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨32770,1108378656,⟨(-1),(0)⟩⟩] = [fivePathARawPacked 32770 1092 (-1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm06_raw]
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨1026,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨34359738370,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7, fivePathARawPacked 1026 1093 (1) (0), fivePathARawPacked 34359738370 1093 (1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackOriginalRadixTerm05_raw,pathAFirstSlackOriginalRadixTerm13_raw,pathAFirstSlackRawOne]
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨34359738370,1108379681,⟨(1),(0)⟩⟩] = [fivePathARawPacked 34359738370 1102 (1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm14_raw]
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨1099511627778,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7, fivePathARawPacked 1099511627778 1093 (1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackOriginalRadixTerm15_raw,pathAFirstSlackRawOne]
    · change [expRadixRaw 19 7 1 ⟨1,1108411425,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1120 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm03_raw]
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1125899906842626,1109427233,⟨(-1),(0)⟩⟩] = [fivePathARawPacked 1125899906842626 1174 (-1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm18_raw]
    · rfl
  · fin_cases j
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1073741826,1108378625,⟨(0),(-1)⟩⟩] = [fivePathARawPacked 1073741826 1090 (0) (-1)]
      simp only [pathAFirstSlackOriginalRadixTerm10_raw]
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108345889,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1066 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm01_raw]
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨33554434,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7, fivePathARawPacked 33554434 1093 (1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackOriginalRadixTerm09_raw,pathAFirstSlackRawOne]
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨34359738370,1108377633,⟨(1),(0)⟩⟩] = [fivePathARawPacked 34359738370 1084 (1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm12_raw]
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨34359738370,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨36028797018963970,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7, fivePathARawPacked 34359738370 1093 (1) (0), fivePathARawPacked 36028797018963970 1093 (1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackOriginalRadixTerm13_raw,pathAFirstSlackOriginalRadixTerm19_raw,pathAFirstSlackRawOne]
    · rfl
    · change [expRadixRaw 19 7 1 ⟨36893488147419103234,1141933089,⟨(0),(-1)⟩⟩] = [fivePathARawPacked 36893488147419103234 1336 (0) (-1)]
      simp only [pathAFirstSlackOriginalRadixTerm22_raw]
  · fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1125899906842626,1107330081,⟨(-1),(0)⟩⟩] = [fivePathARawPacked 1125899906842626 1012 (-1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm17_raw]
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨35184372088834,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨1180591620717411303426,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7, fivePathARawPacked 35184372088834 1093 (1) (0), fivePathARawPacked 1180591620717411303426 1093 (1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackOriginalRadixTerm16_raw,pathAFirstSlackOriginalRadixTerm23_raw,pathAFirstSlackRawOne]
    · change [expRadixRaw 19 7 1 ⟨1208925819614629174706178,2182120481,⟨(0),(-1)⟩⟩] = [fivePathARawPacked 1208925819614629174706178 1822 (0) (-1)]
      simp only [pathAFirstSlackOriginalRadixTerm26_raw]
  · fin_cases j
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨36893488147419103234,1074824225,⟨(0),(-1)⟩⟩] = [fivePathARawPacked 36893488147419103234 850 (0) (-1)]
      simp only [pathAFirstSlackOriginalRadixTerm21_raw]
    · change [expRadixRaw 19 7 1 ⟨1208925819614629174706178,34636833,⟨(0),(-1)⟩⟩] = [fivePathARawPacked 1208925819614629174706178 364 (0) (-1)]
      simp only [pathAFirstSlackOriginalRadixTerm25_raw]
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨1152921504606846978,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨37778931862957161709570,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7, fivePathARawPacked 1152921504606846978 1093 (1) (0), fivePathARawPacked 37778931862957161709570 1093 (1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackOriginalRadixTerm20_raw,pathAFirstSlackOriginalRadixTerm24_raw,pathAFirstSlackRawOne]
theorem pathAFirstSlackOriginalRadix_eval (v:Fin 19→ℝ)(φ:Fin 7→ℝ):
    expRadixMatrixEval v φ pathAFirstSlackOriginalRadix=expRawMatrixEval v φ fivePathAOriginalRaw := by
  ext i j
  change expRadixSum 1 v φ (pathAFirstSlackOriginalRadix i j)=expRawSum v φ (fivePathAOriginalRaw i j)
  rw [expRadixSum_erase,pathAFirstSlackOriginalRadix_erase]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix
def pathAFirstSlackCofactorMatrix : Matrix (Fin 10) (Fin 10) ExpRadixPoly :=
  pathAFirstSlackOriginalRadix.submatrix ![0,1,2,3,4,7,8,9,10,11] ![0,1,2,3,4,7,8,9,10,11]
def pathAFirstSlackCofactorPoly : ExpRadixPoly :=
  pathAFirstSlackPureMemoNode30.value.map pureRadixToExp
lemma pathAFirstSlackPureExpInverse (p:PureRadixTerm) : expRadixToPure (pureRadixToExp p)=p := by
  cases p
  rfl
theorem pathAFirstSlackCofactorRadix_exact :
    expRadixSparseDet 10 pathAFirstSlackCofactorMatrix=pathAFirstSlackCofactorPoly := by
  apply expRadixToPure_list_injective
  rw [expRadixSparseDet_map]
  have H : expRadixMatrixToPure pathAFirstSlackCofactorMatrix=pureMemoMinor pathAFirstSlackPureOriginal 10 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11] [0, 1, 2, 3, 4, 7, 8, 9, 10, 11] := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [H,pathAFirstSlackPureMemo_root]
  simp [pathAFirstSlackCofactorPoly,List.map_map,Function.comp_def,pathAFirstSlackPureExpInverse]
theorem pathAFirstSlackCofactorRadix_eval (v:Fin 19→ℝ)(φ:Fin 7→ℝ):
    expRadixSum 10 v φ pathAFirstSlackCofactorPoly=(expRadixMatrixEval v φ pathAFirstSlackCofactorMatrix).det := by
  rw [←pathAFirstSlackCofactorRadix_exact]
  exact (expRadixSparseDet_correct v φ 10 _ (fun i j=>pathAFirstSlackOriginalRadix_good (![0,1,2,3,4,7,8,9,10,11] i) (![0,1,2,3,4,7,8,9,10,11] j)) (by decide)).2
theorem pathAFirstSlackCofactorRaw_eval (v:Fin 19→ℝ)(φ:Fin 7→ℝ):
    expRadixSum 10 v φ pathAFirstSlackCofactorPoly=((expRawMatrixEval v φ fivePathAOriginalRaw).submatrix ![0,1,2,3,4,7,8,9,10,11] ![0,1,2,3,4,7,8,9,10,11]).det := by
  rw [pathAFirstSlackCofactorRadix_eval]
  have E : expRadixMatrixEval v φ pathAFirstSlackCofactorMatrix=
      (expRadixMatrixEval v φ pathAFirstSlackOriginalRadix).submatrix ![0,1,2,3,4,7,8,9,10,11] ![0,1,2,3,4,7,8,9,10,11] := rfl
  rw [E,pathAFirstSlackOriginalRadix_eval]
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
def pathAFirstSlackTinyPosTable : List (ℕ×PathAPackedTerm) := [
  (4,(39894552083311559784267789,1822,4)),
  (14,(39894552047282762765303823,1822,1)),
  (38,(39894588940770910184407054,607,3)),
  (89,(38685626228794033497440268,1174,8)),
  (101,(38685626228794033497440270,1174,2)),
  (104,(38685626228794067857178638,1174,5)),
  (124,(38723405196685787678113808,1174,2)),
  (125,(38723405160657025018888208,1174,2)),
  (203,(39894552047282762765303821,391,1)),
  (212,(39894552083311559784267791,391,1)),
  (213,(39894552047282797125042191,391,1)),
  (241,(41103477866897391940009998,1120,1)),
  (242,(38685700014644428428804110,1120,1)),
  (285,(38685663121156281009700877,1363,1)),
  (294,(38686843712776998421004303,1363,1))]
def pathAFirstSlackTinyPosPacked (i:ℕ):PathAPackedTerm := ((pathAFirstSlackTinyPosTable.find? fun p=>p.1=i).map Prod.snd).getD (0,0,0)
def pathAFirstSlackTinyPosTerm (i:ℕ):ExpTerm 19 7 := pathAUnpack (pathAFirstSlackTinyPosPacked i)
def pathAFirstSlackPosCapacity : ExpCosts := [(4,4), (14,1), (38,3), (89,8), (101,2), (104,5), (124,2), (125,2), (203,1), (212,1), (213,1), (241,1), (242,1), (285,1), (294,1)]
def pathAFirstSlackTinyNegTable : List (ℕ×PathAPackedTerm) := [
  (7,(39894552048408662672146445,310,1)),
  (21,(39894552084437459691110415,310,1)),
  (22,(39894552048408697031884815,310,1)),
  (40,(39894588940770910184407054,634,1))]
def pathAFirstSlackTinyNegPacked (i:ℕ):PathAPackedTerm := ((pathAFirstSlackTinyNegTable.find? fun p=>p.1=i).map Prod.snd).getD (0,0,0)
def pathAFirstSlackTinyNegTerm (i:ℕ):ExpTerm 19 7 := pathAUnpack (pathAFirstSlackTinyNegPacked i)
def pathAFirstSlackNegCapacity : ExpCosts := [(7,1), (21,1), (22,1), (40,1)]
def pathAFirstSlackTinyDebt007 : ExpDebt := ⟨7,[.two 1 (-1) (1) (.amgm 89 101 1 2) (.direct 203 (1/2))]⟩
def pathAFirstSlackTinyDebt021 : ExpDebt := ⟨21,[.two 1 (-1) (1) (.amgm 101 124 1 1) (.direct 212 (1/2))]⟩
def pathAFirstSlackTinyDebt022 : ExpDebt := ⟨22,[.two 1 (-1) (1) (.amgm 104 125 1 (1/2)) (.direct 213 (1/2))]⟩
def pathAFirstSlackTinyDebt040 : ExpDebt := ⟨40,[.two (4/17) (-1) (1) (.amgm 4 14 1 1) (.amgm 285 294 1 (1/4)), .two (4/17) (-1) (1) (.amgm 4 14 1 1) (.amgm 285 294 1 4), .two (1/7) (1) (1) (.direct 38 1) (.amgm 241 242 1 2), .two (132/595) (1) (1) (.direct 38 1) (.amgm 241 242 1 (1/4)), .two (14/85) (1) (1) (.direct 38 1) (.amgm 241 242 1 4)]⟩
def pathAFirstSlackBook : List ExpDebt := [pathAFirstSlackTinyDebt007, pathAFirstSlackTinyDebt021, pathAFirstSlackTinyDebt022, pathAFirstSlackTinyDebt040]
def pathAFirstSlackSpare : ExpCosts := [(4,(60/17)), (14,(9/17)), (38,(33/17)), (89,6), (101,(1/2)), (104,(9/2)), (124,1)]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior
theorem pathAFirstSlackTinyDebt007_valid : ∀ a∈pathAFirstSlackTinyDebt007.charges, expChargeValid pathAFirstSlackTinyPosTerm pathALower pathACap pathAUnbounded (pathAFirstSlackTinyNegTerm 7) a := by
  decide +kernel
theorem pathAFirstSlackTinyDebt021_valid : ∀ a∈pathAFirstSlackTinyDebt021.charges, expChargeValid pathAFirstSlackTinyPosTerm pathALower pathACap pathAUnbounded (pathAFirstSlackTinyNegTerm 21) a := by
  decide +kernel
theorem pathAFirstSlackTinyDebt022_valid : ∀ a∈pathAFirstSlackTinyDebt022.charges, expChargeValid pathAFirstSlackTinyPosTerm pathALower pathACap pathAUnbounded (pathAFirstSlackTinyNegTerm 22) a := by
  decide +kernel
theorem pathAFirstSlackTinyDebt040_valid : ∀ a∈pathAFirstSlackTinyDebt040.charges, expChargeValid pathAFirstSlackTinyPosTerm pathALower pathACap pathAUnbounded (pathAFirstSlackTinyNegTerm 40) a := by
  decide +kernel
theorem pathAFirstSlackBook_valid : ∀ e∈pathAFirstSlackBook,∀ a∈e.charges,
    expChargeValid pathAFirstSlackTinyPosTerm pathALower pathACap pathAUnbounded (pathAFirstSlackTinyNegTerm e.index) a := by
  intro e he
  simp only [pathAFirstSlackBook,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact pathAFirstSlackTinyDebt007_valid
  · exact pathAFirstSlackTinyDebt021_valid
  · exact pathAFirstSlackTinyDebt022_valid
  · exact pathAFirstSlackTinyDebt040_valid

theorem pathAFirstSlackBook_debt : pathAFirstSlackBook.map (fun e=>(e.index,expDebtAmount e))=pathAFirstSlackNegCapacity := by
  decide +kernel
theorem pathAFirstSlackBook_budget : expCostsTransparentCompact (pathAFirstSlackBook.flatMap expDebtCosts++pathAFirstSlackSpare)=pathAFirstSlackPosCapacity := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior
theorem pathAFirstSlack_angular_budget (v:Fin 19→ℝ)(θ:Fin 7→ℝ)
    (hn:∀ i,0≤v i)(hl:∀ p∈pathALower,(v p.2)^2≤v p.1)
    (hc:∀ i,i≠pathAUnbounded→v i≤(pathACap i:ℝ)) :
    expCostsValue (fun i=>expTermValue v θ (pathAFirstSlackTinyNegTerm i)) pathAFirstSlackNegCapacity≤
      expCostsValue (fun i=>expTermValue v θ (pathAFirstSlackTinyPosTerm i)) pathAFirstSlackPosCapacity := by
  have H := expDebtBook_sound (pathACone v hn hl hc) θ pathAFirstSlackTinyPosTerm pathAFirstSlackTinyNegTerm pathAFirstSlackBook pathAFirstSlackBook_valid
  rw [pathAFirstSlackBook_debt] at H
  exact H.trans (expCostsBudget_transparent _ _ _ _ (fun i=>expTermValue_nonneg v θ hn _) (by decide +kernel) pathAFirstSlackBook_budget)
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
def pathAFirstSlackCofactorFullNormPhases : ExpRadixPoly := expRadixNonconstant 7 10 (expRadixNormalize (sepRadixFastPSDPolyStepN 19 8 9 10 18 pathAFirstSlackCofactorPoly))
def pathAFirstSlackCofactorFullSelectedRadix : ExpRadixPoly :=
  (pathAFirstSlackPosCapacity.flatMap fun p=>pathACofactor10PairRadix 0 17 1 p.2.num (pathAFirstSlackTinyPosTerm p.1))++
  (pathAFirstSlackNegCapacity.flatMap fun p=>pathACofactor10PairRadix 0 17 (-1) p.2.num (pathAFirstSlackTinyNegTerm p.1))++
  (pathAFirstSlackRemainingPos.flatMap fun p=>pathACofactor10PairRadix 0 17 1 p.2.2 (pathAUnpack p))
theorem pathAFirstSlackCofactorFullPos_valid : ∀ p∈pathAFirstSlackPosCapacity,p.2.den=1∧pathACofactor10ValidTerm (0:Fin 19) 17 (pathAFirstSlackTinyPosTerm p.1) := by
  decide +kernel
theorem pathAFirstSlackCofactorFullNeg_valid : ∀ p∈pathAFirstSlackNegCapacity,p.2.den=1∧pathACofactor10ValidTerm (0:Fin 19) 17 (pathAFirstSlackTinyNegTerm p.1) := by
  decide +kernel
theorem pathAFirstSlackCofactorRemaining_valid : ∀ p∈pathAFirstSlackRemainingPos,pathACofactor10ValidTerm (0:Fin 19) 17 (pathAUnpack p) := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathAFirstSlackSelectedPure : PureRadixPoly := [
  ⟨1208925855643426193670153,12157528394,4,0⟩,
  ⟨1208925855643426193670153,10010044746,4,0⟩,
  ⟨1208925819614629174706187,12157528394,1,0⟩,
  ⟨1208925819614629174706187,10010044746,1,0⟩,
  ⟨1208962713102776593809418,10043599178,3,0⟩,
  ⟨1208962713102776593809418,12123973962,3,0⟩,
  ⟨1125899906842632,11084835146,8,0⟩,
  ⟨1125899906842632,11082737994,8,0⟩,
  ⟨1125899906842634,11084835146,2,0⟩,
  ⟨1125899906842634,11082737994,2,0⟩,
  ⟨1125934266581002,11084835146,5,0⟩,
  ⟨1125934266581002,11082737994,5,0⟩,
  ⟨37778969017654087516172,11084835146,2,0⟩,
  ⟨37778969017654087516172,11082737994,2,0⟩,
  ⟨37778932988891428290572,11084835146,2,0⟩,
  ⟨37778932988891428290572,11082737994,2,0⟩,
  ⟨1208925819614629174706185,10010077514,1,0⟩,
  ⟨1208925819614629174706185,12157495626,1,0⟩,
  ⟨1208925855643426193670155,10010077514,1,0⟩,
  ⟨1208925855643426193670155,12157495626,1,0⟩,
  ⟨1208925819614663534444555,10010077514,1,0⟩,
  ⟨1208925819614663534444555,12157495626,1,0⟩,
  ⟨2417851639229258349412362,11083819338,1,0⟩,
  ⟨2417851639229258349412362,11083753802,1,0⟩,
  ⟨73786976294838206474,11083819338,1,0⟩,
  ⟨73786976294838206474,11083753802,1,0⟩,
  ⟨36893488147419103241,11117373770,1,0⟩,
  ⟨36893488147419103241,11050199370,1,0⟩,
  ⟨1217485108864830406667,11117373770,1,0⟩,
  ⟨1217485108864830406667,11050199370,1,0⟩,
  ⟨1208925820740529081548809,10009028938,(-1),0⟩,
  ⟨1208925820740529081548809,12158544202,(-1),0⟩,
  ⟨1208925856769326100512779,10009028938,(-1),0⟩,
  ⟨1208925856769326100512779,12158544202,(-1),0⟩,
  ⟨1208925820740563441287179,10009028938,(-1),0⟩,
  ⟨1208925820740563441287179,12158544202,(-1),0⟩,
  ⟨1208962713102776593809418,10043631946,(-1),0⟩,
  ⟨1208962713102776593809418,12123941194,(-1),0⟩,
  ⟨6,11083819338,1,0⟩,
  ⟨6,11083753802,1,0⟩,
  ⟨34359738376,11083819338,1,0⟩,
  ⟨34359738376,11083753802,1,0⟩,
  ⟨35184372088840,11083819338,1,0⟩,
  ⟨35184372088840,11083753802,1,0⟩,
  ⟨35218731827210,11083819338,1,0⟩,
  ⟨35218731827210,11083753802,1,0⟩,
  ⟨1125899906842628,11084835146,1,0⟩,
  ⟨1125899906842628,11082737994,1,0⟩,
  ⟨1125899906842630,11084835146,6,0⟩,
  ⟨1125899906842630,11082737994,6,0⟩,
  ⟨1125899906842632,11082770762,1,0⟩,
  ⟨1125899906842632,11084802378,1,0⟩,
  ⟨1125899940397062,11084835146,1,0⟩,
  ⟨1125899940397062,11082737994,1,0⟩,
  ⟨1125899940397064,11084835146,5,0⟩,
  ⟨1125899940397064,11082737994,5,0⟩,
  ⟨1125899940397066,11084835146,5,0⟩,
  ⟨1125899940397066,11082737994,5,0⟩,
  ⟨1125899940397068,11084835146,1,0⟩,
  ⟨1125899940397068,11082737994,1,0⟩,
  ⟨1125934266580998,11084835146,1,0⟩,
  ⟨1125934266580998,11082737994,1,0⟩,
  ⟨1125934266581000,11084835146,5,0⟩,
  ⟨1125934266581000,11082737994,5,0⟩,
  ⟨1125934266581002,11082770762,1,0⟩,
  ⟨1125934266581002,11084802378,1,0⟩,
  ⟨1125934300135432,11084835146,1,0⟩,
  ⟨1125934300135432,11082737994,1,0⟩,
  ⟨1125934300135434,11084835146,4,0⟩,
  ⟨1125934300135434,11082737994,4,0⟩,
  ⟨1125934300135436,11084835146,3,0⟩,
  ⟨1125934300135436,11082737994,3,0⟩,
  ⟨36028797018963976,11083819338,1,0⟩,
  ⟨36028797018963976,11083753802,1,0⟩,
  ⟨36063981391052810,11083819338,1,0⟩,
  ⟨36063981391052810,11083753802,1,0⟩,
  ⟨37154696925806598,11084835146,1,0⟩,
  ⟨37154696925806598,11082737994,1,0⟩,
  ⟨37154696925806600,11084835146,5,0⟩,
  ⟨37154696925806600,11082737994,5,0⟩,
  ⟨37154696925806602,11082770762,1,0⟩,
  ⟨37154696925806602,11084802378,1,0⟩,
  ⟨37154696925806602,11084835146,5,0⟩,
  ⟨37154696925806602,11082737994,5,0⟩,
  ⟨37154696959361032,11084835146,1,0⟩,
  ⟨37154696959361032,11082737994,1,0⟩,
  ⟨37154696959361034,11084835146,4,0⟩,
  ⟨37154696959361034,11082737994,4,0⟩,
  ⟨37154696959361036,11084835146,3,0⟩,
  ⟨37154696959361036,11082737994,3,0⟩,
  ⟨1152921504606846984,11083819338,1,0⟩,
  ⟨1152921504606846984,11083753802,1,0⟩,
  ⟨1152921538966585354,11083819338,1,0⟩,
  ⟨1152921538966585354,11083753802,1,0⟩,
  ⟨1152956688978935818,11083819338,1,0⟩,
  ⟨1152956688978935818,11083753802,1,0⟩,
  ⟨1152956723338674188,11083819338,1,0⟩,
  ⟨1152956723338674188,11083753802,1,0⟩,
  ⟨1154047404513689606,11084835146,1,0⟩,
  ⟨1154047404513689606,11082737994,1,0⟩,
  ⟨1154047404513689608,11084835146,5,0⟩,
  ⟨1154047404513689608,11082737994,5,0⟩,
  ⟨1154047404513689610,11082770762,1,0⟩,
  ⟨1154047404513689610,11084802378,1,0⟩,
  ⟨1154047404513689610,11084835146,4,0⟩,
  ⟨1154047404513689610,11082737994,4,0⟩,
  ⟨1154047404547244040,11084835146,1,0⟩,
  ⟨1154047404547244040,11082737994,1,0⟩,
  ⟨1154047404547244042,11084835146,4,0⟩,
  ⟨1154047404547244042,11082737994,4,0⟩,
  ⟨1154047404547244044,11084835146,2,0⟩,
  ⟨1154047404547244044,11082737994,2,0⟩,
  ⟨1154047438873427976,11084835146,1,0⟩,
  ⟨1154047438873427976,11082737994,1,0⟩,
  ⟨1154047438873427978,11084835146,4,0⟩,
  ⟨1154047438873427978,11082737994,4,0⟩,
  ⟨1154047438873427980,11082770762,1,0⟩,
  ⟨1154047438873427980,11084802378,1,0⟩,
  ⟨1154047438873427980,11084835146,2,0⟩,
  ⟨1154047438873427980,11082737994,2,0⟩,
  ⟨1154047438906982410,11084835146,1,0⟩,
  ⟨1154047438906982410,11082737994,1,0⟩,
  ⟨1154047438906982412,11084835146,3,0⟩,
  ⟨1154047438906982412,11082737994,3,0⟩,
  ⟨1154047438906982414,11084835146,1,0⟩,
  ⟨1154047438906982414,11082737994,1,0⟩,
  ⟨1188950301625810954,11083819338,1,0⟩,
  ⟨1188950301625810954,11083753802,1,0⟩,
  ⟨1188985485997899788,11083819338,1,0⟩,
  ⟨1188985485997899788,11083753802,1,0⟩,
  ⟨1190076201532653576,11084835146,1,0⟩,
  ⟨1190076201532653576,11082737994,1,0⟩,
  ⟨1190076201532653578,11084835146,4,0⟩,
  ⟨1190076201532653578,11082737994,4,0⟩,
  ⟨1190076201532653580,11082770762,1,0⟩,
  ⟨1190076201532653580,11084802378,1,0⟩,
  ⟨1190076201532653580,11084835146,2,0⟩,
  ⟨1190076201532653580,11082737994,2,0⟩,
  ⟨1190076201566208010,11084835146,1,0⟩,
  ⟨1190076201566208010,11082737994,1,0⟩,
  ⟨1190076201566208012,11084835146,3,0⟩,
  ⟨1190076201566208012,11082737994,3,0⟩,
  ⟨1190076201566208014,11084835146,1,0⟩,
  ⟨1190076201566208014,11082737994,1,0⟩,
  ⟨36893488147419103237,11117341002,1,0⟩,
  ⟨36893488147419103237,11050232138,1,0⟩,
  ⟨36893488147419103239,11117341002,5,0⟩,
  ⟨36893488147419103239,11050232138,5,0⟩,
  ⟨36893488147419103241,11117341002,6,0⟩,
  ⟨36893488147419103241,11050232138,6,0⟩,
  ⟨36893488147419103243,11117341002,1,0⟩,
  ⟨36893488147419103243,11050232138,1,0⟩,
  ⟨36893488147452657671,11117341002,1,0⟩,
  ⟨36893488147452657671,11050232138,1,0⟩,
  ⟨36893488147452657673,11117341002,3,0⟩,
  ⟨36893488147452657673,11050232138,3,0⟩,
  ⟨36893488147452657675,11117341002,2,0⟩,
  ⟨36893488147452657675,11050232138,2,0⟩,
  ⟨36893489246930731015,11117341002,1,0⟩,
  ⟨36893489246930731015,11050232138,1,0⟩,
  ⟨36893489246930731017,11117341002,3,0⟩,
  ⟨36893489246930731017,11050232138,3,0⟩,
  ⟨36893489246930731019,11117341002,2,0⟩,
  ⟨36893489246930731019,11050232138,2,0⟩,
  ⟨36893489246964285449,11117341002,1,0⟩,
  ⟨36893489246964285449,11050232138,1,0⟩,
  ⟨36893489246964285451,11117341002,2,0⟩,
  ⟨36893489246964285451,11050232138,2,0⟩,
  ⟨36893489246964285453,11117341002,1,0⟩,
  ⟨36893489246964285453,11050232138,1,0⟩,
  ⟨36893523331791192071,11117341002,1,0⟩,
  ⟨36893523331791192071,11050232138,1,0⟩,
  ⟨36893523331791192073,11117341002,4,0⟩,
  ⟨36893523331791192073,11050232138,4,0⟩,
  ⟨36893523331791192075,11117341002,3,0⟩,
  ⟨36893523331791192075,11050232138,3,0⟩,
  ⟨36893523331791192075,11117373770,1,0⟩,
  ⟨36893523331791192075,11050199370,1,0⟩,
  ⟨36893523331824746505,11117341002,1,0⟩,
  ⟨36893523331824746505,11050232138,1,0⟩,
  ⟨36893523331824746507,11117341002,2,0⟩,
  ⟨36893523331824746507,11050232138,2,0⟩,
  ⟨36893523331824746509,11117341002,1,0⟩,
  ⟨36893523331824746509,11050232138,1,0⟩,
  ⟨36894614047325945865,11051280714,1,0⟩,
  ⟨36894614047325945865,11116292426,1,0⟩,
  ⟨36894614047325945865,11118389578,1,0⟩,
  ⟨36894614047325945865,11049183562,1,0⟩,
  ⟨36894614047325945867,11051280714,2,0⟩,
  ⟨36894614047325945867,11116292426,2,0⟩,
  ⟨36894614047325945867,11116325194,1,0⟩,
  ⟨36894614047325945867,11051247946,1,0⟩,
  ⟨36894614047325945867,11118389578,2,0⟩,
  ⟨36894614047325945867,11049183562,2,0⟩,
  ⟨36894614047359500299,11051280714,1,0⟩,
  ⟨36894614047359500299,11116292426,1,0⟩,
  ⟨36894614047359500299,11118389578,1,0⟩,
  ⟨36894614047359500299,11049183562,1,0⟩,
  ⟨36894614047359500301,11051280714,1,0⟩,
  ⟨36894614047359500301,11116292426,1,0⟩,
  ⟨36894614047359500301,11118389578,1,0⟩,
  ⟨36894614047359500301,11049183562,1,0⟩,
  ⟨73787011479210295308,11083819338,1,0⟩,
  ⟨73787011479210295308,11083753802,1,0⟩,
  ⟨73788102194745049096,11084835146,1,0⟩,
  ⟨73788102194745049096,11082737994,1,0⟩,
  ⟨73788102194745049098,11084835146,4,0⟩,
  ⟨73788102194745049098,11082737994,4,0⟩,
  ⟨73788102194745049100,11082770762,1,0⟩,
  ⟨73788102194745049100,11084802378,1,0⟩,
  ⟨73788102194745049100,11084835146,2,0⟩,
  ⟨73788102194745049100,11082737994,2,0⟩,
  ⟨73788102194778603530,11084835146,1,0⟩,
  ⟨73788102194778603530,11082737994,1,0⟩,
  ⟨73788102194778603532,11084835146,3,0⟩,
  ⟨73788102194778603532,11082737994,3,0⟩,
  ⟨73788102194778603534,11084835146,1,0⟩,
  ⟨73788102194778603534,11082737994,1,0⟩,
  ⟨1180591620717411303432,11083819338,1,0⟩,
  ⟨1180591620717411303432,11083753802,1,0⟩,
  ⟨1180591620751771041802,11083819338,1,0⟩,
  ⟨1180591620751771041802,11083753802,1,0⟩,
  ⟨1180627649514430267402,11083819338,1,0⟩,
  ⟨1180627649514430267402,11083753802,1,0⟩,
  ⟨1181744542222018150410,11083819338,1,0⟩,
  ⟨1181744542222018150410,11083753802,1,0⟩,
  ⟨1181744542256377888780,11083819338,1,0⟩,
  ⟨1181744542256377888780,11083753802,1,0⟩,
  ⟨1181780571019037114380,11083819338,1,0⟩,
  ⟨1181780571019037114380,11083753802,1,0⟩,
  ⟨1217485108864830406663,11117341002,1,0⟩,
  ⟨1217485108864830406663,11050232138,1,0⟩,
  ⟨1217485108864830406665,11117341002,4,0⟩,
  ⟨1217485108864830406665,11050232138,4,0⟩,
  ⟨1217485108864830406667,11117341002,3,0⟩,
  ⟨1217485108864830406667,11050232138,3,0⟩,
  ⟨1217485108864863961097,11117341002,1,0⟩,
  ⟨1217485108864863961097,11050232138,1,0⟩,
  ⟨1217485108864863961099,11117341002,2,0⟩,
  ⟨1217485108864863961099,11050232138,2,0⟩,
  ⟨1217485108864863961101,11117341002,1,0⟩,
  ⟨1217485108864863961101,11050232138,1,0⟩,
  ⟨1217485109964342034441,11117341002,1,0⟩,
  ⟨1217485109964342034441,11050232138,1,0⟩,
  ⟨1217485109964342034443,11117341002,2,0⟩,
  ⟨1217485109964342034443,11050232138,2,0⟩,
  ⟨1217485109964375588875,11117341002,1,0⟩,
  ⟨1217485109964375588875,11050232138,1,0⟩,
  ⟨1217485109964375588877,11117341002,1,0⟩,
  ⟨1217485109964375588877,11050232138,1,0⟩,
  ⟨1254378597012249509900,11083819338,1,0⟩,
  ⟨1254378597012249509900,11083753802,1,0⟩,
  ⟨37778931862957161709576,11083819338,1,0⟩,
  ⟨37778931862957161709576,11083753802,1,0⟩,
  ⟨37778931862991521447946,11083819338,1,0⟩,
  ⟨37778931862991521447946,11083753802,1,0⟩,
  ⟨37778931898141533798410,11083819338,1,0⟩,
  ⟨37778931898141533798410,11083753802,1,0⟩,
  ⟨37778931898175893536780,11083819338,1,0⟩,
  ⟨37778931898175893536780,11083753802,1,0⟩,
  ⟨37778932988857068552198,11084835146,1,0⟩,
  ⟨37778932988857068552198,11082737994,1,0⟩,
  ⟨37778932988857068552200,11084835146,5,0⟩,
  ⟨37778932988857068552200,11082737994,5,0⟩,
  ⟨37778932988857068552202,11082770762,1,0⟩,
  ⟨37778932988857068552202,11084802378,1,0⟩,
  ⟨37778932988857068552202,11084835146,4,0⟩,
  ⟨37778932988857068552202,11082737994,4,0⟩,
  ⟨37778932988857102106632,11084835146,1,0⟩,
  ⟨37778932988857102106632,11082737994,1,0⟩,
  ⟨37778932988857102106634,11084835146,4,0⟩,
  ⟨37778932988857102106634,11082737994,4,0⟩,
  ⟨37778932988857102106636,11084835146,2,0⟩,
  ⟨37778932988857102106636,11082737994,2,0⟩,
  ⟨37778932988891428290568,11084835146,1,0⟩,
  ⟨37778932988891428290568,11082737994,1,0⟩,
  ⟨37778932988891428290570,11084835146,4,0⟩,
  ⟨37778932988891428290570,11082737994,4,0⟩,
  ⟨37778932988891428290572,11082770762,1,0⟩,
  ⟨37778932988891428290572,11084802378,1,0⟩,
  ⟨37778932988891461845002,11084835146,1,0⟩,
  ⟨37778932988891461845002,11082737994,1,0⟩,
  ⟨37778932988891461845004,11084835146,3,0⟩,
  ⟨37778932988891461845004,11082737994,3,0⟩,
  ⟨37778932988891461845006,11084835146,1,0⟩,
  ⟨37778932988891461845006,11082737994,1,0⟩,
  ⟨37778967891754180673546,11083819338,1,0⟩,
  ⟨37778967891754180673546,11083753802,1,0⟩,
  ⟨37778967926938552762380,11083819338,1,0⟩,
  ⟨37778967926938552762380,11083753802,1,0⟩,
  ⟨37778969017654087516168,11084835146,1,0⟩,
  ⟨37778969017654087516168,11082737994,1,0⟩,
  ⟨37778969017654087516170,11084835146,4,0⟩,
  ⟨37778969017654087516170,11082737994,4,0⟩,
  ⟨37778969017654087516172,11082770762,1,0⟩,
  ⟨37778969017654087516172,11084802378,1,0⟩,
  ⟨37778969017654121070602,11084835146,1,0⟩,
  ⟨37778969017654121070602,11082737994,1,0⟩,
  ⟨37778969017654121070604,11084835146,3,0⟩,
  ⟨37778969017654121070604,11082737994,3,0⟩,
  ⟨37778969017654121070606,11084835146,1,0⟩,
  ⟨37778969017654121070606,11082737994,1,0⟩,
  ⟨38959523483674573013002,11083819338,1,0⟩,
  ⟨38959523483674573013002,11083753802,1,0⟩,
  ⟨38959523483708932751372,11083819338,1,0⟩,
  ⟨38959523483708932751372,11083753802,1,0⟩,
  ⟨38959559512471591976972,11083819338,1,0⟩,
  ⟨38959559512471591976972,11083753802,1,0⟩,
  ⟨1208925819614629174706181,12157528394,1,0⟩,
  ⟨1208925819614629174706181,10010044746,1,0⟩,
  ⟨1208925819614629174706183,12157528394,5,0⟩,
  ⟨1208925819614629174706183,10010044746,5,0⟩,
  ⟨1208925819614629174706185,12157528394,5,0⟩,
  ⟨1208925819614629174706185,10010044746,5,0⟩,
  ⟨1208925819614629208260615,12157528394,1,0⟩,
  ⟨1208925819614629208260615,10010044746,1,0⟩,
  ⟨1208925819614629208260617,12157528394,3,0⟩,
  ⟨1208925819614629208260617,10010044746,3,0⟩,
  ⟨1208925819614629208260619,12157528394,1,0⟩,
  ⟨1208925819614629208260619,10010044746,1,0⟩,
  ⟨1208925819614663534444551,12157528394,1,0⟩,
  ⟨1208925819614663534444551,10010044746,1,0⟩,
  ⟨1208925819614663534444553,12157528394,4,0⟩,
  ⟨1208925819614663534444553,10010044746,4,0⟩,
  ⟨1208925819614663534444555,12157528394,2,0⟩,
  ⟨1208925819614663534444555,10010044746,2,0⟩,
  ⟨1208925819614663567998985,12157528394,1,0⟩,
  ⟨1208925819614663567998985,10010044746,1,0⟩,
  ⟨1208925819614663567998987,12157528394,2,0⟩,
  ⟨1208925819614663567998987,10010044746,2,0⟩,
  ⟨1208925819615728686333959,12157528394,1,0⟩,
  ⟨1208925819615728686333959,10010044746,1,0⟩,
  ⟨1208925819615728686333961,12157528394,4,0⟩,
  ⟨1208925819615728686333961,10010044746,4,0⟩,
  ⟨1208925819615728686333963,12157528394,2,0⟩,
  ⟨1208925819615728686333963,10010044746,2,0⟩,
  ⟨1208925819615728719888393,12157528394,1,0⟩,
  ⟨1208925819615728719888393,10010044746,1,0⟩,
  ⟨1208925819615728719888395,12157528394,3,0⟩,
  ⟨1208925819615728719888395,10010044746,3,0⟩,
  ⟨1208925819615728719888397,12157528394,1,0⟩,
  ⟨1208925819615728719888397,10010044746,1,0⟩,
  ⟨1208925819615763046072329,12157528394,1,0⟩,
  ⟨1208925819615763046072329,10010044746,1,0⟩,
  ⟨1208925819615763046072331,12157528394,3,0⟩,
  ⟨1208925819615763046072331,10010044746,3,0⟩,
  ⟨1208925819615763079626763,12157528394,1,0⟩,
  ⟨1208925819615763079626763,10010044746,1,0⟩,
  ⟨1208925819615763079626765,12157528394,2,0⟩,
  ⟨1208925819615763079626765,10010044746,2,0⟩,
  ⟨1208925820740529081548807,12158576970,1,0⟩,
  ⟨1208925820740529081548807,10008996170,1,0⟩,
  ⟨1208925820740529081548809,12158576970,4,0⟩,
  ⟨1208925820740529081548809,10008996170,4,0⟩,
  ⟨1208925820740529081548811,12158576970,2,0⟩,
  ⟨1208925820740529081548811,10008996170,2,0⟩,
  ⟨1208925820740529115103241,12158576970,1,0⟩,
  ⟨1208925820740529115103241,10008996170,1,0⟩,
  ⟨1208925820740529115103243,12158576970,3,0⟩,
  ⟨1208925820740529115103243,10008996170,3,0⟩,
  ⟨1208925820740529115103245,12158576970,1,0⟩,
  ⟨1208925820740529115103245,10008996170,1,0⟩,
  ⟨1208925820740563441287177,12158576970,1,0⟩,
  ⟨1208925820740563441287177,10008996170,1,0⟩,
  ⟨1208925820740563441287179,12158576970,3,0⟩,
  ⟨1208925820740563441287179,10008996170,3,0⟩,
  ⟨1208925820740563474841611,12158576970,1,0⟩,
  ⟨1208925820740563474841611,10008996170,1,0⟩,
  ⟨1208925820740563474841613,12158576970,2,0⟩,
  ⟨1208925820740563474841613,10008996170,2,0⟩,
  ⟨1208925855643426193670151,12157528394,1,0⟩,
  ⟨1208925855643426193670151,10010044746,1,0⟩,
  ⟨1208925855643426193670155,12157528394,2,0⟩,
  ⟨1208925855643426193670155,10010044746,2,0⟩,
  ⟨1208925855643426227224585,12157528394,1,0⟩,
  ⟨1208925855643426227224585,10010044746,1,0⟩,
  ⟨1208925855643426227224587,12157528394,2,0⟩,
  ⟨1208925855643426227224587,10010044746,2,0⟩,
  ⟨1208925855644525705297929,12157528394,1,0⟩,
  ⟨1208925855644525705297929,10010044746,1,0⟩,
  ⟨1208925855644525705297931,12157528394,3,0⟩,
  ⟨1208925855644525705297931,10010044746,3,0⟩,
  ⟨1208925855644525738852363,12157528394,1,0⟩,
  ⟨1208925855644525738852363,10010044746,1,0⟩,
  ⟨1208925855644525738852365,12157528394,2,0⟩,
  ⟨1208925855644525738852365,10010044746,2,0⟩,
  ⟨1208925856769326100512777,12158576970,1,0⟩,
  ⟨1208925856769326100512777,10008996170,1,0⟩,
  ⟨1208925856769326100512779,12158576970,3,0⟩,
  ⟨1208925856769326100512779,10008996170,3,0⟩,
  ⟨1208925856769326134067211,12158576970,1,0⟩,
  ⟨1208925856769326134067211,10008996170,1,0⟩,
  ⟨1208925856769326134067213,12158576970,2,0⟩,
  ⟨1208925856769326134067213,10008996170,2,0⟩,
  ⟨1208962713102776593809416,10043599178,1,0⟩,
  ⟨1208962713102776593809416,12123973962,1,0⟩,
  ⟨1208962713102776593809420,10043599178,1,0⟩,
  ⟨1208962713102776593809420,12123973962,1,0⟩,
  ⟨1208962713102776627363850,10043599178,1,0⟩,
  ⟨1208962713102776627363850,12123973962,1,0⟩,
  ⟨1208962713102776627363852,10043599178,1,0⟩,
  ⟨1208962713102776627363852,12123973962,1,0⟩,
  ⟨1208962713103876105437194,10043599178,1,0⟩,
  ⟨1208962713103876105437194,12123973962,1,0⟩,
  ⟨1208962713103876105437196,10043599178,2,0⟩,
  ⟨1208962713103876105437196,12123973962,2,0⟩,
  ⟨1208962713103876138991628,10043599178,1,0⟩,
  ⟨1208962713103876138991628,12123973962,1,0⟩,
  ⟨1208962713103876138991630,10043599178,1,0⟩,
  ⟨1208962713103876138991630,12123973962,1,0⟩,
  ⟨1208962714228676500652042,10042583370,1,0⟩,
  ⟨1208962714228676500652042,12124989770,1,0⟩,
  ⟨1208962714228676500652042,12125022538,1,0⟩,
  ⟨1208962714228676500652042,10042550602,1,0⟩,
  ⟨1208962714228676500652044,10042583370,1,0⟩,
  ⟨1208962714228676500652044,12124989770,1,0⟩,
  ⟨1208962714228676500652044,12125022538,2,0⟩,
  ⟨1208962714228676500652044,10042550602,2,0⟩,
  ⟨1208962714228676534206476,12125022538,1,0⟩,
  ⟨1208962714228676534206476,10042550602,1,0⟩,
  ⟨1208962714228676534206478,12125022538,1,0⟩,
  ⟨1208962714228676534206478,10042550602,1,0⟩,
  ⟨2417851639229292709150732,11083819338,1,0⟩,
  ⟨2417851639229292709150732,11083753802,1,0⟩,
  ⟨2417851675258055368376332,11083819338,1,0⟩,
  ⟨2417851675258055368376332,11083753802,1,0⟩,
  ⟨1237940076178868422318227465,11117341002,1,0⟩,
  ⟨1237940076178868422318227465,11050232138,1,0⟩,
  ⟨1237940076178868422318227467,11117341002,2,0⟩,
  ⟨1237940076178868422318227467,11050232138,2,0⟩,
  ⟨1237940076178868422351781899,11117341002,1,0⟩,
  ⟨1237940076178868422351781899,11050232138,1,0⟩,
  ⟨1237940076178868422351781901,11117341002,1,0⟩,
  ⟨1237940076178868422351781901,11050232138,1,0⟩]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathAFirstSlackSelectedPure_map : pathAFirstSlackCofactorFullSelectedRadix.map expRadixToPure=pathAFirstSlackSelectedPure := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathAFirstSlackCofactorPureSelected_exact : pureRadixNormalize pathAFirstSlackSelectedPure=
    pureRadixNormalize (pureRadixNonconstant 7 10 (pureRadixNormalize (sepPureFastPSDPolyStepN 19 8 9 10 18 pathAFirstSlackPureMemoNode30.value))) := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathAFirstSlackCofactorFullSelected_exact : expRadixNormalize pathAFirstSlackCofactorFullSelectedRadix=expRadixNormalize pathAFirstSlackCofactorFullNormPhases := by
  apply expRadixToPure_list_injective
  have F : (expRadixToPure ∘ pureRadixToExp) = (id : PureRadixTerm→PureRadixTerm) := by
    funext p
    exact pathAFirstSlackPureExpInverse p
  have E : (pathAFirstSlackCofactorPoly).map expRadixToPure=pathAFirstSlackPureMemoNode30.value := by
    unfold pathAFirstSlackCofactorPoly
    rw [List.map_map,F,List.map_id]
  rw [expRadixNormalize_map,expRadixNormalize_map,pathAFirstSlackSelectedPure_map]
  unfold pathAFirstSlackCofactorFullNormPhases
  rw [expRadixNonconstant_map,expRadixNormalize_map,sepRadixFastPSDPolyStepN_map,E]
  exact pathAFirstSlackCofactorPureSelected_exact
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1.FirstSlack
open Matrix MvPolynomial Astra2.FivePathAOriginalNormalizedPolynomialV1 Astra2.BenzenoidScalarCertificate
open scoped BigOperators
lemma normalizedGap_on_psd (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(h:v 8*v 9=v 18+(v 10)^2):
    expRadixGap 10 v θ pathAFirstSlackCofactorFullNormPhases=expRadixGap 10 v θ pathAFirstSlackCofactorPoly := by
  rw [pathAFirstSlackCofactorFullNormPhases,expRadixNonconstant_gap _ _ _ _ (by decide)]
  unfold expRadixGap
  rw [expRadixNormalize_eval,expRadixNormalize_eval]
  have E (φ:Fin 7→ℝ):
      expRadixSum 10 v φ (sepRadixFastPSDPolyStepN 19 8 9 10 18 pathAFirstSlackCofactorPoly)=
      expRadixSum 10 v φ pathAFirstSlackCofactorPoly := by
    exact sepRadixFastPSDPolyStepN_eval 10 v φ (8:Fin 19) 9 10 18
      (by decide) (by decide) (by decide) (by decide) (by decide) h pathAFirstSlackCofactorPoly
  rw [E,E]
lemma selectedRadix_real : ∀ r∈pathAFirstSlackCofactorFullSelectedRadix,
    (expRadixRaw 19 7 10 r).coeff.im=0 := by
  decide +kernel
lemma selectedRadix_clean : ∀ r∈pathAFirstSlackCofactorFullSelectedRadix,
    cleanTerm (expRadixRaw 19 7 10 r).key := by
  decide +kernel
noncomputable def expectedReducedPoly (θ:Fin 7→ℝ):MvPolynomial (Fin 19) ℝ :=
  (pathAFirstSlackCofactorFullSelectedRadix.map fun r=>
    let a:=expRadixRaw 19 7 10 r;expectedTerm θ ((a.coeff.re:ℤ):ℚ) a.key).sum
lemma expectedReducedPoly_eval (v:Fin 19→ℝ)(θ:Fin 7→ℝ):
    MvPolynomial.eval v (expectedReducedPoly θ)=(expRadixGap 10 v θ pathAFirstSlackCofactorFullNormPhases).re := by
  rw [←pathACofactor10RadixGap_normalize v θ pathAFirstSlackCofactorFullNormPhases,
    ←pathAFirstSlackCofactorFullSelected_exact,pathACofactor10RadixGap_normalize,pathACofactor10RadixRawGap]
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
lemma expectedReducedPoly_norm (v:Fin 19→ℝ)(θ:Fin 7→ℝ):
    normLinear v (expectedReducedPoly θ)=MvPolynomial.eval v (expectedReducedPoly θ) := by
  unfold expectedReducedPoly
  simp only [map_list_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [Function.comp_apply,Function.comp_apply,
    normLinear_expectedTerm_of_clean v θ _ _ (selectedRadix_clean r hr),expectedTerm_eval]
end Astra2.FivePathAOriginalNormalizedPolynomialV1.FirstSlack
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1
open Matrix MvPolynomial
open scoped BigOperators
noncomputable def polyRealPart (P:MvPolynomial (Fin 19) ℂ):MvPolynomial (Fin 19) ℝ :=
  ∑ e∈P.support,monomial e (P.coeff e).re
theorem eval_polyRealPart (v:Fin 19→ℝ)(P:MvPolynomial (Fin 19) ℂ):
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
lemma polyRealPart_add (P Q:MvPolynomial (Fin 19) ℂ):
    polyRealPart (P+Q)=polyRealPart P+polyRealPart Q := by
  apply MvPolynomial.funext
  intro v
  rw [map_add,eval_polyRealPart,eval_polyRealPart,eval_polyRealPart,map_add,Complex.add_re]
lemma polyRealPart_sub (P Q:MvPolynomial (Fin 19) ℂ):
    polyRealPart (P-Q)=polyRealPart P-polyRealPart Q := by
  apply MvPolynomial.funext
  intro v
  rw [map_sub,eval_polyRealPart,eval_polyRealPart,eval_polyRealPart,map_sub,Complex.sub_re]
lemma polyRealPart_mul_X (P:MvPolynomial (Fin 19) ℂ)(i:Fin 19):
    polyRealPart (P*X i)=polyRealPart P*X i := by
  apply MvPolynomial.funext
  intro v
  rw [map_mul,eval_polyRealPart,eval_polyRealPart,map_mul,MvPolynomial.eval_X,
    MvPolynomial.eval_X,Complex.mul_re]
  simp
lemma polyRealPart_mul_Xpow (P:MvPolynomial (Fin 19) ℂ)(i:Fin 19)(n:ℕ):
    polyRealPart (P*(X i)^n)=polyRealPart P*(X i)^n := by
  induction n with
  | zero=>simp
  | succ n ih=>rw [pow_succ,←mul_assoc,polyRealPart_mul_X,ih,mul_assoc,pow_succ]

noncomputable def polyMatrix (φ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ):=
  fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*φ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
lemma polyMatrix_eval (v:Fin 19→ℝ)(φ:Fin 7→ℝ):
    (polyMatrix φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))=Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2.compactMatrix v φ := by
  ext i j
  simp only [Matrix.map_apply,polyMatrix,Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2.compactMatrix]
  split <;> simp_all
  all_goals split <;> simp_all
  all_goals split <;> simp_all
noncomputable def gap (φ:Fin 7→ℝ):MvPolynomial (Fin 19) ℂ:=(polyMatrix 0).det-(polyMatrix φ).det
noncomputable def realGap (φ:Fin 7→ℝ):MvPolynomial (Fin 19) ℝ := polyRealPart (gap φ)
lemma gap_eval (v:Fin 19→ℝ)(φ:Fin 7→ℝ):
    (MvPolynomial.eval (fun i=>(v i:ℂ)) (gap φ)).re=
    (Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2.compactMatrix v 0).det.re-(Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2.compactMatrix v φ).det.re := by
  rw [gap,map_sub,RingHom.map_det,RingHom.map_det]
  change (((polyMatrix 0).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det-
    ((polyMatrix φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det).re=_
  rw [polyMatrix_eval,polyMatrix_eval,Complex.sub_re]
lemma normLinear_realGap_sum (v:Fin 19→ℝ)(φ:Fin 7→ℝ):
    normLinear v (realGap φ)=∑ e∈(gap φ).support,((gap φ).coeff e).re*normWeight v e := by
  rw [realGap,polyRealPart,map_sum]
  simp only [normLinear_monomial]
def NormalizedGapClaim : Prop :=
  ∀ (v:Fin 19→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→
    (∀ p∈([(1,3),(2,3),(4,6),(5,6),(8,10),(9,10),(11,13),(12,13),(14,16),(15,16)]:List (Fin 19×Fin 19)),(v p.2)^2≤v p.1)→
    (∀ i,i≠0→v i≤((((if i=3∨i=10 then (1:ℚ)/2 else 1):ℚ)):ℝ))→
    0≤normLinear v (realGap φ)
theorem original_scalar_of_normalized_gap (h:NormalizedGapClaim) : Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2.H1 := by
  intro v φ hn hl hc h0 h1
  change (Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2.compactMatrix v φ).det.re≤(Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2.compactMatrix v 0).det.re
  have E := normalized_eval_eq (gap φ) v h0 h1
  rw [gap_eval,←normLinear_realGap_sum] at E
  have G:=h v φ hn hl hc
  linarith only [E,G]
end Astra2.FivePathAOriginalNormalizedPolynomialV1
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
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1.FirstSlack
open Matrix MvPolynomial Astra2.FivePathAOriginalNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
/-- Removing the two exact original diagonal magnitude summands at
rows five and six leaves all other physical entries unchanged. -/
noncomputable def baseMatrix (φ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ) :=
  fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*φ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 4|6=>1+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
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
end Astra2.FivePathAOriginalNormalizedPolynomialV1.FirstSlack
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1.FirstSlack
open Matrix MvPolynomial Astra2.FivePathAOriginalNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
noncomputable def minor (θ:Fin 7→ℝ):
    Matrix (Fin 10) (Fin 10) (MvPolynomial (Fin 19) ℂ) :=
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
end Astra2.FivePathAOriginalNormalizedPolynomialV1.FirstSlack
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1.FirstSlack
open MvPolynomial Astra2.FivePathAOriginalNormalizedPolynomialV1
open scoped BigOperators
def zeroSlack (v:Fin 19→ℝ)(i:Fin 19):ℝ := if i=17 then 0 else v i
noncomputable def zeroPairSub (i:Fin 19):MvPolynomial (Fin 19) ℝ :=
  if i=1∨i=2∨i=17 then 0 else X i
noncomputable def zeroPairSpecialize : MvPolynomial (Fin 19) ℝ→+*MvPolynomial (Fin 19) ℝ :=
  MvPolynomial.eval₂Hom C zeroPairSub
lemma zeroPairSpecialize_monomial_clean (e:Fin 19→₀ℕ)(c:ℝ)
    (h1:e 1=0)(h2:e 2=0)(h15:e 17=0) :
    zeroPairSpecialize (monomial e c)=monomial e c := by
  change MvPolynomial.eval₂ C zeroPairSub (monomial e c)=_
  rw [MvPolynomial.eval₂_monomial,monomial_eq]
  rw [Finsupp.prod_fintype e (fun i n=>(zeroPairSub i)^n) (fun _=>pow_zero _),
      Finsupp.prod_fintype e (fun i n=>(X i:MvPolynomial (Fin 19) ℝ)^n) (fun _=>pow_zero _)]
  refine congrArg (fun z : MvPolynomial (Fin 19) ℝ => C c * z) ?_
  apply Finset.prod_congr rfl
  intro i hi
  by_cases a:i=1
  · subst i; simp [h1]
  by_cases b:i=2
  · subst i; simp [h2]
  by_cases c:i=17
  · subst i; simp [h15]
  · simp [zeroPairSub,a,b,c]
lemma zeroPairSpecialize_monomial_dirty (e:Fin 19→₀ℕ)(c:ℝ)
    (i:Fin 19)(hi:i=1∨i=2∨i=17)(he:e i≠0) :
    zeroPairSpecialize (monomial e c)=0 := by
  change MvPolynomial.eval₂ C zeroPairSub (monomial e c)=0
  rw [MvPolynomial.eval₂_monomial,Finsupp.prod_fintype e (fun j n=>(zeroPairSub j)^n) (fun _=>pow_zero _)]
  have Z : (∏ j, (zeroPairSub j)^e j)=0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zeroPairSub,hi,zero_pow he])
  rw [Z,mul_zero]
lemma zeroPairSpecialize_monomial (e:Fin 19→₀ℕ)(c:ℝ):
    zeroPairSpecialize (monomial e c)=if e 1=0∧e 2=0∧e 17=0 then monomial e c else 0 := by
  by_cases h1:e 1=0
  · by_cases h2:e 2=0
    · by_cases h15:e 17=0
      · simp [h1,h2,h15,zeroPairSpecialize_monomial_clean e c h1 h2 h15]
      · simp [h1,h2,h15,zeroPairSpecialize_monomial_dirty e c 17 (by decide) h15]
    · simp [h1,h2,zeroPairSpecialize_monomial_dirty e c 2 (by decide) h2]
  · simp [h1,zeroPairSpecialize_monomial_dirty e c 1 (by decide) h1]
lemma normWeight_zeroSlack_invariant (v:Fin 19→ℝ)(e:Fin 19→₀ℕ)
    (h15:e 17=0)(h12:min (e 1) (e 2)=0) :
    normWeight (zeroSlack v) e=normWeight v e := by
  have E : (∏ i,(zeroSlack v i)^(e i-take e i))=
      ∏ i,v i^(e i-take e i) := by
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h:i=17
    · subst i; simp [h15]
    · simp [zeroSlack,h]
  unfold normWeight
  rw [E]
  simp [zeroSlack,h12]
theorem normLinear_zeroPair_zeroSlack (v:Fin 19→ℝ)(P:MvPolynomial (Fin 19) ℝ):
    normLinear (zeroSlack v) (zeroPairSpecialize P)=normLinear v (zeroPairSpecialize P) := by
  conv_lhs=>rw [P.as_sum]
  conv_rhs=>rw [P.as_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [zeroPairSpecialize_monomial]
  by_cases h:e 1=0∧e 2=0∧e 17=0
  · rw [if_pos h,normLinear_monomial,normLinear_monomial,
      normWeight_zeroSlack_invariant v e h.2.2 (by simp [h.1,h.2.1])]
  · simp [h]
lemma normLinear_zeroPair_single_zeroSlack (v:Fin 19→ℝ)(P:MvPolynomial (Fin 19) ℝ)
    (j:Fin 19)(hj:j=1∨j=2):
    normLinear (zeroSlack v) (zeroPairSpecialize P*X j)=
      normLinear v (zeroPairSpecialize P*X j) := by
  conv_lhs=>rw [P.as_sum]
  conv_rhs=>rw [P.as_sum]
  simp only [map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  rw [zeroPairSpecialize_monomial]
  by_cases h:e 1=0∧e 2=0∧e 17=0
  · rw [if_pos h]
    unfold X
    rw [monomial_mul,mul_one,normLinear_monomial,normLinear_monomial]
    congr 1
    apply normWeight_zeroSlack_invariant
    · rcases hj with rfl|rfl <;> simp [Finsupp.add_apply,Finsupp.single_apply,h.2.2]
    · rcases hj with rfl|rfl <;> simp [Finsupp.add_apply,Finsupp.single_apply,h.1,h.2.1]
  · simp [h]
lemma normLinear_mul_X0pow (v:Fin 19→ℝ)(P:MvPolynomial (Fin 19) ℝ)(n:ℕ) :
    normLinear v (P*(X 0)^n)=normLinear v P*(v 0)^n := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ,←mul_assoc,normLinear_mul_free v _ 0 (by decide) (by decide)
      (by decide) (by decide),ih,pow_succ,mul_assoc]
/-- Exact normalized residual for a mixed diagonal cofactor, whenever the
four entries of the bilinear expansion are free of the selected pair. -/
theorem normLinear_bilinear_cofactor_diffSlack (v:Fin 19→ℝ)(A B C D:MvPolynomial (Fin 19) ℝ) :
    let Q:=zeroPairSpecialize A+
      (zeroPairSpecialize B*X 1)*(X 0)^2+
      (zeroPairSpecialize C*X 2)*(X 0)^2+
      ((zeroPairSpecialize D*(X 0)^4)*X 1)*X 2
    normLinear v Q-normLinear (zeroSlack v) Q=
      normLinear v (zeroPairSpecialize D)*(v 0)^4*v 17 := by
  dsimp only
  simp only [map_add,normLinear_mul_X0pow,normLinear_mul_pair_1_2,
    normLinear_zeroPair_zeroSlack,normLinear_zeroPair_single_zeroSlack _ _ 1 (by decide),
    normLinear_zeroPair_single_zeroSlack _ _ 2 (by decide)]
  have Z0 : zeroSlack v 0=v 0 := rfl
  have Z3 : zeroSlack v 3=v 3 := rfl
  have Z15 : zeroSlack v 17=0 := rfl
  rw [Z0,Z3,Z15]
  ring
def zeroPairVals (v:Fin 19→ℝ)(i:Fin 19):ℝ := if i=1∨i=2∨i=17 then 0 else v i
theorem eval_zeroPairSpecialize (v:Fin 19→ℝ)(P:MvPolynomial (Fin 19) ℝ):
    MvPolynomial.eval v (zeroPairSpecialize P)=MvPolynomial.eval (zeroPairVals v) P := by
  rw [zeroPairSpecialize,MvPolynomial.map_eval₂Hom]
  have C0 : (MvPolynomial.eval v).comp (C : ℝ→+* MvPolynomial (Fin 19) ℝ)=RingHom.id ℝ := by
    ext x; simp
  rw [C0]
  change MvPolynomial.eval (fun i=>MvPolynomial.eval v (zeroPairSub i)) P=_
  have E : (fun i=>MvPolynomial.eval v (zeroPairSub i))=zeroPairVals v := by
    funext i
    by_cases h : i=1∨i=2∨i=17 <;> simp [zeroPairSub,zeroPairVals,h]
  rw [E]
end Astra2.FivePathAOriginalNormalizedPolynomialV1.FirstSlack
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1.FirstSlack
open Matrix MvPolynomial Astra2.FivePathAOriginalNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
/-- Removing the two selected diagonal summands produces a matrix
independent of the two paired magnitudes and selected determinant sector. -/
theorem baseMatrix_eval_zeroPair (v:Fin 19→ℝ)(θ:Fin 7→ℝ):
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
lemma eval_polyRealPart_det_gap (v:Fin 19→ℝ)
    (A B:Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ)):
    MvPolynomial.eval v (polyRealPart (A.det-B.det))=
      ((A.map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det -
        (B.map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det).re := by
  rw [eval_polyRealPart,map_sub,RingHom.map_det,RingHom.map_det]
  rfl
lemma zeroPairSpecialize_realDetGap (A B:Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ))
    (hA:∀v:Fin 19→ℝ,(A.map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ))))=
      A.map (MvPolynomial.eval (fun i=>(v i:ℂ))))
    (hB:∀v:Fin 19→ℝ,(B.map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ))))=
      B.map (MvPolynomial.eval (fun i=>(v i:ℂ)))) :
    zeroPairSpecialize (polyRealPart (A.det-B.det))=polyRealPart (A.det-B.det) := by
  apply MvPolynomial.funext
  intro v
  rw [eval_zeroPairSpecialize,eval_polyRealPart_det_gap,eval_polyRealPart_det_gap,hA v,hB v]
end Astra2.FivePathAOriginalNormalizedPolynomialV1.FirstSlack
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1.FirstSlack
open Matrix MvPolynomial Astra2.FivePathAOriginalNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
noncomputable def rowChoice (j:Fin 4)
    (A:Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ)) :=
  if j=0 then A else if j=1 then unitRow A 5 else if j=2 then unitRow A 6
    else unitRow (unitRow A 6) 5
noncomputable def coefficient (θ:Fin 7→ℝ)(j:Fin 4) :
    MvPolynomial (Fin 19) ℝ :=
  polyRealPart ((rowChoice j (baseMatrix 0)).det-
    (rowChoice j (baseMatrix θ)).det)
lemma rowChoice_map_zeroPair (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(j:Fin 4):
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
end Astra2.FivePathAOriginalNormalizedPolynomialV1.FirstSlack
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
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1.FirstSlack
open Matrix MvPolynomial Astra2.FivePathAOriginalNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
theorem coefficient_three_minor (θ:Fin 7→ℝ):
    coefficient θ 3=polyRealPart ((minor 0).det-(minor θ).det) := by
  change polyRealPart ((unitRow (unitRow (baseMatrix 0) 6) 5).det-
    (unitRow (unitRow (baseMatrix θ) 6) 5).det)=_
  rw [det_five_paths_first_slack_unitRows_minor,det_five_paths_first_slack_unitRows_minor,base_minor,base_minor]
end Astra2.FivePathAOriginalNormalizedPolynomialV1.FirstSlack
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
lemma fivePathAOriginalRawAnalyticTerm00 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1 1066 (0) (1))=((0:ℂ)+(1:ℂ)*Complex.I)*((v 0:ℝ):ℂ)*phase (-φ 3) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm01 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1 1093 (0) (1))=((0:ℂ)+(1:ℂ)*Complex.I)*((v 0:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm02 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1 1120 (0) (1))=((0:ℂ)+(1:ℂ)*Complex.I)*((v 0:ℝ):ℂ)*phase (φ 3) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm03 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 34 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 1:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm04 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1026 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 2:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm05 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 32770 1092 (-1) (0))=((-1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 3:ℝ):ℂ)*phase (-φ 0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
lemma fivePathAOriginalRawAnalyticTerm06 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 32770 1094 (-1) (0))=((-1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 3:ℝ):ℂ)*phase (φ 0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm07 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1048578 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 4:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm08 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 33554434 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 5:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm09 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1073741826 1090 (0) (-1))=((0:ℂ)+(-1:ℂ)*Complex.I)*((v 0^2*v 6:ℝ):ℂ)*phase (-φ 1) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm10 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1073741826 1096 (0) (-1))=((0:ℂ)+(-1:ℂ)*Complex.I)*((v 0^2*v 6:ℝ):ℂ)*phase (φ 1) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm11 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 34359738370 1084 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 7:ℝ):ℂ)*phase (-φ 2) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
lemma fivePathAOriginalRawAnalyticTerm12 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 34359738370 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 7:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm13 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 34359738370 1102 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 7:ℝ):ℂ)*phase (φ 2) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm14 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1099511627778 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 8:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm15 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 35184372088834 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 9:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm16 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1125899906842626 1012 (-1) (0))=((-1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 10:ℝ):ℂ)*phase (-φ 4) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm17 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1125899906842626 1174 (-1) (0))=((-1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 10:ℝ):ℂ)*phase (φ 4) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
lemma fivePathAOriginalRawAnalyticTerm18 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 36028797018963970 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 11:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm19 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1152921504606846978 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 12:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm20 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 36893488147419103234 850 (0) (-1))=((0:ℂ)+(-1:ℂ)*Complex.I)*((v 0^2*v 13:ℝ):ℂ)*phase (-φ 5) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm21 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 36893488147419103234 1336 (0) (-1))=((0:ℂ)+(-1:ℂ)*Complex.I)*((v 0^2*v 13:ℝ):ℂ)*phase (φ 5) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm22 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1180591620717411303426 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 14:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm23 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 37778931862957161709570 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 15:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
lemma fivePathAOriginalRawAnalyticTerm24 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1208925819614629174706178 364 (0) (-1))=((0:ℂ)+(-1:ℂ)*Complex.I)*((v 0^2*v 16:ℝ):ℂ)*phase (-φ 6) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm25 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1208925819614629174706178 1822 (0) (-1))=((0:ℂ)+(-1:ℂ)*Complex.I)*((v 0^2*v 16:ℝ):ℂ)*phase (φ 6) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_0 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 0 j=expRawMatrixEval v φ fivePathAOriginalRaw 0 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,phase] <;> push_cast <;> simp_all <;> ring
theorem compact_raw_row_1 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 1 j=expRawMatrixEval v φ fivePathAOriginalRaw 1 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,phase] <;> push_cast <;> simp_all <;> ring
theorem compact_raw_row_2 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 2 j=expRawMatrixEval v φ fivePathAOriginalRaw 2 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,phase] <;> push_cast <;> simp_all <;> ring
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_3 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 3 j=expRawMatrixEval v φ fivePathAOriginalRaw 3 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_4 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 4 j=expRawMatrixEval v φ fivePathAOriginalRaw 4 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_5 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 5 j=expRawMatrixEval v φ fivePathAOriginalRaw 5 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,fivePathAOriginalRawAnalyticTerm03,fivePathAOriginalRawAnalyticTerm06,fivePathAOriginalRawAnalyticTerm07,fivePathAOriginalRawAnalyticTerm10,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_6 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 6 j=expRawMatrixEval v φ fivePathAOriginalRaw 6 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,fivePathAOriginalRawAnalyticTerm04,fivePathAOriginalRawAnalyticTerm05,fivePathAOriginalRawAnalyticTerm12,fivePathAOriginalRawAnalyticTerm13,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_7 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 7 j=expRawMatrixEval v φ fivePathAOriginalRaw 7 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,fivePathAOriginalRawAnalyticTerm02,fivePathAOriginalRawAnalyticTerm14,fivePathAOriginalRawAnalyticTerm17,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_8 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 8 j=expRawMatrixEval v φ fivePathAOriginalRaw 8 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm00,fivePathAOriginalRawAnalyticTerm01,fivePathAOriginalRawAnalyticTerm08,fivePathAOriginalRawAnalyticTerm09,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_9 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 9 j=expRawMatrixEval v φ fivePathAOriginalRaw 9 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,fivePathAOriginalRawAnalyticTerm11,fivePathAOriginalRawAnalyticTerm12,fivePathAOriginalRawAnalyticTerm18,fivePathAOriginalRawAnalyticTerm21,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_10 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 10 j=expRawMatrixEval v φ fivePathAOriginalRaw 10 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,fivePathAOriginalRawAnalyticTerm15,fivePathAOriginalRawAnalyticTerm16,fivePathAOriginalRawAnalyticTerm22,fivePathAOriginalRawAnalyticTerm25,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_11 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 11 j=expRawMatrixEval v φ fivePathAOriginalRaw 11 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,fivePathAOriginalRawAnalyticTerm19,fivePathAOriginalRawAnalyticTerm20,fivePathAOriginalRawAnalyticTerm23,fivePathAOriginalRawAnalyticTerm24,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate
open Matrix
theorem compact_raw_matrix_eq (v:Fin 19→ℝ)(φ:Fin 7→ℝ):
    compactMatrix v φ=expRawMatrixEval v φ fivePathAOriginalRaw := by
  ext i j
  fin_cases i
  · exact compact_raw_row_0 v φ j
  · exact compact_raw_row_1 v φ j
  · exact compact_raw_row_2 v φ j
  · exact compact_raw_row_3 v φ j
  · exact compact_raw_row_4 v φ j
  · exact compact_raw_row_5 v φ j
  · exact compact_raw_row_6 v φ j
  · exact compact_raw_row_7 v φ j
  · exact compact_raw_row_8 v φ j
  · exact compact_raw_row_9 v φ j
  · exact compact_raw_row_10 v φ j
  · exact compact_raw_row_11 v φ j
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1.FirstSlack
open Matrix MvPolynomial Astra2.FivePathAOriginalNormalizedPolynomialV1 Astra2.BenzenoidScalarCertificate
open scoped BigOperators
lemma coefficient_eval_on_psd (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(h0:v 1*v 2=v 17+(v 3)^2)(h1:v 8*v 9=v 18+(v 10)^2):
    MvPolynomial.eval v (coefficient θ 3)=MvPolynomial.eval v (expectedReducedPoly θ) := by
  rw [coefficient_three_minor,eval_polyRealPart,map_sub,RingHom.map_det,RingHom.map_det]
  have E (φ:Fin 7→ℝ):((minor φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det=expRadixSum 10 v φ pathAFirstSlackCofactorPoly := by
    change (((polyMatrix φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).submatrix ![0,1,2,3,4,7,8,9,10,11] ![0,1,2,3,4,7,8,9,10,11]).det=_
    rw [polyMatrix_eval,Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2.compact_raw_matrix_eq,←pathAFirstSlackCofactorRaw_eval]
  change (((minor 0).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det-
    ((minor θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det).re=_
  rw [E,E,←expRadixGap,←normalizedGap_on_psd v θ h1,expectedReducedPoly_eval]
end Astra2.FivePathAOriginalNormalizedPolynomialV1.FirstSlack
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1.FirstSlack
open Matrix MvPolynomial Astra2.FivePathAOriginalNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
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
theorem normalized_actual_cofactor (v:Fin 19→ℝ)(θ:Fin 7→ℝ):
    normLinear v (realGap θ)-normLinear (zeroSlack v) (realGap θ)=
      normLinear v (coefficient θ 3)*(v 0)^4*v 17 := by
  rw [realGap_bilinear]
  exact (normLinear_bilinear_cofactor_diffSlack v (coefficient θ 0)
    (coefficient θ 1) (coefficient θ 2) (coefficient θ 3)).trans
      (by rw [coefficient_specialize])
end Astra2.FivePathAOriginalNormalizedPolynomialV1.FirstSlack
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1
open MvPolynomial
/-- The actual relation variety is parametrized by arbitrary real
assignments with the two slack coordinates overwritten. -/
noncomputable def subValues (v:Fin 19→ℝ) (i:Fin 19):ℝ :=
  if i=17 then v 1*v 2-(v 3)^2 else if i=18 then v 8*v 9-(v 10)^2 else v i
lemma eval_psdSpecialize (v:Fin 19→ℝ) (P:MvPolynomial (Fin 19) ℝ) :
    MvPolynomial.eval v (psdSpecialize P)=MvPolynomial.eval (subValues v) P := by
  rw [psdSpecialize,MvPolynomial.map_eval₂Hom]
  have C0 : (MvPolynomial.eval v).comp (C : ℝ→+* MvPolynomial (Fin 19) ℝ)=RingHom.id ℝ := by
    ext x
    simp
  rw [C0]
  change MvPolynomial.eval (fun i=>MvPolynomial.eval v (psdSub i)) P=_
  have E : (fun i=>MvPolynomial.eval v (psdSub i))=subValues v := by
    funext i
    by_cases h15:i=17
    · simp [psdSub,subValues,h15]
    by_cases h16:i=18
    · simp [psdSub,subValues,h15,h16]
    · simp [psdSub,subValues,h15,h16]
  rw [E]
lemma subValues_eq0 (v:Fin 19→ℝ) :
    subValues v 1*subValues v 2=subValues v 17+(subValues v 3)^2 := by
  simp [subValues] <;> ring
lemma subValues_eq2 (v:Fin 19→ℝ) :
    subValues v 8*subValues v 9=subValues v 18+(subValues v 10)^2 := by
  simp [subValues] <;> ring
/-- Equality on the entire actual two-PSD relation variety suffices
for equality of the normalized linear evaluation on arbitrary magnitudes.
The normalized functional necessarily annihilates the relation ideal. -/
theorem normLinear_eq_of_psd_eval_eq (v:Fin 19→ℝ) (P Q:MvPolynomial (Fin 19) ℝ)
    (h:∀ w:Fin 19→ℝ,
      w 1*w 2=w 17+(w 3)^2→w 8*w 9=w 18+(w 10)^2→
      MvPolynomial.eval w P=MvPolynomial.eval w Q) :
    normLinear v P=normLinear v Q := by
  have E : psdSpecialize P=psdSpecialize Q := by
    apply MvPolynomial.funext
    intro w
    rw [eval_psdSpecialize,eval_psdSpecialize]
    exact h (subValues w) (subValues_eq0 w) (subValues_eq2 w)
  rw [← normLinear_psdSpecialize v P,← normLinear_psdSpecialize v Q,E]
end Astra2.FivePathAOriginalNormalizedPolynomialV1
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior
noncomputable def pathAFirstSlackExtraValue (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(l:List PathAPackedTerm):ℝ :=
  (l.map fun p=>(p.2.2:ℝ)*expTermValue v θ (pathACofactor10ReducedTerm 0 17 (pathAUnpack p))).sum
lemma pathAFirstSlackExtraValue_nonneg (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(hn:∀ i,0≤v i)
    (l:List PathAPackedTerm):0≤pathAFirstSlackExtraValue v θ l := by
  unfold pathAFirstSlackExtraValue
  apply List.sum_nonneg
  intro a ha
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg _) (expTermValue_nonneg v θ hn _)
lemma pathAFirstSlackExtraRadix_gap (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(l:List PathAPackedTerm)
    (h:∀ p∈l,pathACofactor10ValidTerm (0:Fin 19) 17 (pathAUnpack p)):
    (expRadixGap 10 v θ (l.flatMap fun p=>pathACofactor10PairRadix 0 17 1 p.2.2 (pathAUnpack p))).re=
      2*pathAFirstSlackExtraValue v θ l := by
  induction l with
  | nil=>simp [expRadixGap,expRadixSum,pathAFirstSlackExtraValue]
  | cons p l ih=>
    have H:=h p (by simp)
    have G:=ih (fun q hp=>h q (List.mem_cons_of_mem _ hp))
    rw [List.flatMap_cons,pathACofactor10RadixGap_append,Complex.add_re,
      pathACofactor10PairRadix_gap v θ 0 17 1 p.2.2 _ H.2.2.1 H.2.2.2,G]
    simp only [pathAFirstSlackExtraValue,List.map_cons,List.sum_cons,Int.cast_one,Int.cast_natCast]
    ring
theorem pathAFirstSlackCofactorFullSelected_gap (v:Fin 19→ℝ)(θ:Fin 7→ℝ):
    (expRadixGap 10 v θ pathAFirstSlackCofactorFullNormPhases).re=
      2*expCostsValue (fun i=>expTermValue v θ (pathACofactor10ReducedTerm 0 17 (pathAFirstSlackTinyPosTerm i))) pathAFirstSlackPosCapacity-
      2*expCostsValue (fun i=>expTermValue v θ (pathACofactor10ReducedTerm 0 17 (pathAFirstSlackTinyNegTerm i))) pathAFirstSlackNegCapacity+
      2*pathAFirstSlackExtraValue v θ pathAFirstSlackRemainingPos := by
  rw [←pathACofactor10RadixGap_normalize v θ pathAFirstSlackCofactorFullNormPhases,
    ←pathAFirstSlackCofactorFullSelected_exact,pathACofactor10RadixGap_normalize]
  rw [pathAFirstSlackCofactorFullSelectedRadix,pathACofactor10RadixGap_append,Complex.add_re,
    pathACofactor10RadixGap_append,Complex.add_re,
    pathACofactor10PairRadix_flatMap_gap _ _ _ _ _ _ _ pathAFirstSlackCofactorFullPos_valid,
    pathACofactor10PairRadix_flatMap_gap _ _ _ _ _ _ _ pathAFirstSlackCofactorFullNeg_valid,
    pathAFirstSlackExtraRadix_gap _ _ _ pathAFirstSlackCofactorRemaining_valid]
  push_cast
  ring
theorem pathAFirstSlackCofactorFullGroundBudget (v:Fin 19→ℝ)(θ:Fin 7→ℝ)
    (hn:∀ i,0≤v i)(hl:∀ p∈pathALower,(v p.2)^2≤v p.1)
    (hc:∀ i,i≠pathAUnbounded→v i≤(pathACap i:ℝ)):
    0≤(v 0)^4*v 17*(expRadixGap 10 v θ pathAFirstSlackCofactorFullNormPhases).re := by
  rw [pathAFirstSlackCofactorFullSelected_gap,mul_add,mul_sub]
  have P:=pathACofactor10ReducedCosts_scale v θ 0 17 (by decide)
    pathAFirstSlackPosCapacity pathAFirstSlackTinyPosTerm (fun p hp=>(pathAFirstSlackCofactorFullPos_valid p hp).2)
  have N:=pathACofactor10ReducedCosts_scale v θ 0 17 (by decide)
    pathAFirstSlackNegCapacity pathAFirstSlackTinyNegTerm (fun p hp=>(pathAFirstSlackCofactorFullNeg_valid p hp).2)
  have H := pathAFirstSlack_angular_budget v θ hn hl hc
  have E := mul_nonneg (mul_nonneg (pow_nonneg (hn 0) 4) (hn 17))
    (mul_nonneg (by norm_num : (0:ℝ)≤2) (pathAFirstSlackExtraValue_nonneg v θ hn pathAFirstSlackRemainingPos))
  have P2 : (v 0)^4*v 17*(2*expCostsValue
      (fun i=>expTermValue v θ (pathACofactor10ReducedTerm 0 17 (pathAFirstSlackTinyPosTerm i))) pathAFirstSlackPosCapacity)=
      2*expCostsValue (fun i=>expTermValue v θ (pathAFirstSlackTinyPosTerm i)) pathAFirstSlackPosCapacity := by
    linear_combination 2*P
  have N2 : (v 0)^4*v 17*(2*expCostsValue
      (fun i=>expTermValue v θ (pathACofactor10ReducedTerm 0 17 (pathAFirstSlackTinyNegTerm i))) pathAFirstSlackNegCapacity)=
      2*expCostsValue (fun i=>expTermValue v θ (pathAFirstSlackTinyNegTerm i)) pathAFirstSlackNegCapacity := by
    linear_combination 2*N
  rw [P2,N2]
  exact add_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left H (by norm_num))) E
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1.FirstSlack
open Matrix MvPolynomial Astra2.FivePathAOriginalNormalizedPolynomialV1 Astra2.BenzenoidScalarCertificate
open scoped BigOperators
theorem normalized_gap_zeroSlack_le (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(hn:∀ i,0≤v i)
    (hl:∀ p∈pathALower,(v p.2)^2≤v p.1)
    (hc:∀ i,i≠pathAUnbounded→v i≤(pathACap i:ℝ)):
    normLinear (zeroSlack v) (realGap θ)≤normLinear v (realGap θ) := by
  apply sub_nonneg.mp
  rw [normalized_actual_cofactor,normLinear_eq_of_psd_eval_eq v _ _
    (fun w h0 h1=>coefficient_eval_on_psd w θ h0 h1),expectedReducedPoly_norm,expectedReducedPoly_eval]
  have H := pathAFirstSlackCofactorFullGroundBudget v θ hn hl hc
  simpa only [mul_comm,mul_left_comm,mul_assoc] using H
theorem normalized_gap_zeroSlack_sum_le (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(hn:∀ i,0≤v i)
    (hl:∀ p∈pathALower,(v p.2)^2≤v p.1)
    (hc:∀ i,i≠pathAUnbounded→v i≤(pathACap i:ℝ)):
    (∑ e∈(gap θ).support,((gap θ).coeff e).re*normWeight (zeroSlack v) e)≤
      (∑ e∈(gap θ).support,((gap θ).coeff e).re*normWeight v e) := by
  rw [←normLinear_realGap_sum,←normLinear_realGap_sum]
  exact normalized_gap_zeroSlack_le v θ hn hl hc
end Astra2.FivePathAOriginalNormalizedPolynomialV1.FirstSlack
end

section
namespace Astra2.BenzenoidScalarCertificate
lemma zero_selected_cone (v:Fin 19→ℝ)(a b:Bool)
    (hn:∀ i,0≤v i)(hl:∀ p∈pathALower,(v p.2)^2≤v p.1)
    (hc:∀ i,i≠pathAUnbounded→v i≤(pathACap i:ℝ)):
    let w:Fin 19→ℝ:=fun i=>if (a=true∧i=17)∨(b=true∧i=18) then 0 else v i
    (∀ i,0≤w i)∧(∀ p∈pathALower,(w p.2)^2≤w p.1)∧
      (∀ i,i≠pathAUnbounded→w i≤(pathACap i:ℝ)) := by
  dsimp only
  constructor
  · intro i;split <;> simp_all
  constructor
  · intro p hp
    simp only [pathALower,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simpa using hl (1,3) (by simp [pathALower])
    · simpa using hl (2,3) (by simp [pathALower])
    · simpa using hl (4,6) (by simp [pathALower])
    · simpa using hl (5,6) (by simp [pathALower])
    · simpa using hl (8,10) (by simp [pathALower])
    · simpa using hl (9,10) (by simp [pathALower])
    · simpa using hl (11,13) (by simp [pathALower])
    · simpa using hl (12,13) (by simp [pathALower])
    · simpa using hl (14,16) (by simp [pathALower])
    · simpa using hl (15,16) (by simp [pathALower])
  · intro i hi
    split
    · unfold pathACap
      split <;> norm_num
    · exact hc i hi
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.ExtendedClosedFivePathACompactNormalizedFourPartSplitV4
open Astra2.FivePathAOriginalNormalizedPolynomialV1 Astra2.BenzenoidScalarCertificate
open scoped BigOperators
theorem literal_h3 : H3 := by
  intro v φ hn hl hc
  have cap : ∀ i,i≠pathAUnbounded→v i≤(pathACap i:ℝ) := by
    intro i hi
    by_cases h : i=3∨i=10 <;> simpa [pathACap,pathAUnbounded,h] using hc i hi
  let w:Fin 19→ℝ:=fun i=>if i=18 then 0 else v i
  have E : (∀ i,0≤w i)∧(∀ p∈pathALower,(w p.2)^2≤w p.1)∧
      (∀ i,i≠pathAUnbounded→w i≤(pathACap i:ℝ)) := by
    simpa [w] using zero_selected_cone v false true hn hl cap
  have H := FirstSlack.normalized_gap_zeroSlack_sum_le w φ E.1 E.2.1 E.2.2
  have W : FirstSlack.zeroSlack w=(fun i=>if i=17∨i=18 then 0 else v i) := by
    funext i
    by_cases h0:i=17 <;> by_cases h1:i=18 <;> simp [FirstSlack.zeroSlack,w,h0,h1]
  rw [W] at H
  exact H
end Astra2.ExtendedClosedFivePathACompactNormalizedFourPartSplitV4
end

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := Astra2.ExtendedClosedFivePathACompactNormalizedFourPartSplitV4.literal_h3
